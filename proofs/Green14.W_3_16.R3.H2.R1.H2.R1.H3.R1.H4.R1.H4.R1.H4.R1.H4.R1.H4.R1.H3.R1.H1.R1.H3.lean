import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 113)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117))) :=
(br 105
(br 98
(br 131
(br 85
(k 10 24 0x4d271271ecc981f54c3191714622ccf94b025d211ca1dd2133e5ec35892a662a649d5b2261211dd836fc56c72abe4bc3f0264a92721f96b1ca2b84944c96512e1c43f2ae0f9174fcb784592113312122c3683e63cb395321c12e1fa9e126284a588ea222229388505a5110c61f85a5116ac2848689ca8a1b43c86b24259c31ae6998e519c0fa9090d11d24e208204935b47286885d9425942846d064a124bc8e850a423c89c8a11a40c21050d1325343e9521320ce8485b06d2a4319263944243e8612149516d12110a4a8e52f4132b688b2668883e83e90d0c29c89194b24e8485d5094442e684851aca8e83e83193f51418c8b1391848503e952a6829649a3a1265e911102535211c42b631e64a4e4ccc09112d626632426686a2297899a7e2a6444c096b21634497a6a27217a214c90774442a86d1a2265650872941dc57d5329e4bd230a92125ac9186324d2514512f4e491897845a724fd3312348472845891a2284a2647884848c92a9e0dab7a660ce28a22e24a4f4b98f29085897312e368b993a24e42a9e2cab784589386d4852f02b659d2721a3c91710ab99094e49309386711e2de116939332162668b90ab286116c1b44cc458999021b4851ca348ae82249d2a663c91a8a10a0868f2a29251c4214b110d185330da06124a4747916222436844871275211ca5e84c933092a7a27a8989ea3a848ac9274bc4bd211ca888de22e17a9782748b24204e9469792124c54d5709c84947125458abe14c518ee12612f274a30a61ed3f49c24e5e8ce25e4851102244f5434441c43683f0b61a4b2a4631e8991757c338934242723c911092a7e12a459792ba908631270c657c45a124785bc6f067087116888792422752f06924216ca308f594ab890a7e1dd3317c494a783449295754cbe90b246284a085b4e40daae9390615a44d47d07d514a9031a5e27a2aa37aa628cbb85f46f04e1112a52f2ee3882950d1e44345954548c4e40fca90bc6944d4d2952228388b62a61534bcbb9232a451af299806d1025491e3e83e93d23a5dc979251840f25047d04d4947107d1022246f0a625e14f1391f55324a2a63ba4e44c27aa99254cc6708f2ba4d48e83c8de27aa0a469089184941e50d07948454d311c5271274bc16c1d89524299824e4bc90aa6388d61591dc1d92127a4bc5322605f4bc1385b0ee5184747d1533445185312521a9784990a9f8998205211234cc9782daae1731e4491c454ca34e49d15715d1dc9397b13128a5d436892a42a982725047148d5b1464f448d4b031a461254f44695754c86a660a294118c3b9392ba9194b058a46988a31454848e93d5dc6fd13424af)
(k 10 28 0x1260de42c25e9092621cb927e1823f814297822c9328e12c3f8de48c2148712355cb952c31c9793a1263d86b0bd843916222859724fc3592e17324c2229787e54809d52c9e8328ba2541dc63a160f4a924c4589723c11e026439522543d86f26c07b22d1107b0409423647f22221c2852f45c5ec57d172ce63c2355748c3654713f10e48c8f2ec0b9284b295752c3589b0f61368b9460c12844bc37831c31d0b1bc2b93f11e17c56ca30c748cab83f3049313d1170bb4bc9c843a468888bb02142b988b8d210eab84a8f299825e4353344449d572a448c9e9572744941fd17364a504d48f18c378bb2165782e62b96b2ee51c53c9f92f1ec9312e57c24d2310945c55c3d90e10924caf0a392727e4e4a69211320fc9309391124c3b923266594638848b590a578de0debd8a790e28c8b8518871ec6b09989290e2be2be979171bd1129e4fc5bc9f8ee0de0de9795e1325084bcaf22e21c4692a4d849851511214ab8a79392bc53c8893d2ae608a90b6a5e0de1f43895e2848ba420de24245c931ec24c8742cb10a594348456d272ee12149c36893a8a9783d8370fec58a583ba4e918a789627e2d854ad624a11e06721c3b89792323d2507610e2b95213a3f84e8de4d82e54f2fe15c9f81bc29437ab6498634bca384f0509360bc2f90e2723f849ad657c479160a91f46886127e49ca596b25e14b28e4997b1ac1b248c4cc91ad62946b0ce28ead8de0a9a4a4cc6726caf054837a722148b25e1252a44e88526d1713928a1390a5916a29269784991e0932bc5488913a2844c87b14b22c9e84991e9089790e8589f94f2661ec26c56c3c8509364f458926a98aaaf652cb587124c4711e378330ce14c2180f03e1ca1784f07e0362b8528498d614c2b0a592619cc187611624c528f607e1ec9b0a5152318b5a2e9789393f07e17c3b87f2a625e4dabe0b604c93aae8b91622147b15b07b4849326252d2309d2460fa09a4946b24c4d95e24225e0fa25e4ca42132548909414e48b92625e4848b08f57d0b31c49404aac2509250b22142f8f6978919322a45789b1231364844c8e505d0be09c4948f2a43f90e10e184458d10e421c2664587b4bd110af0634bd7712f2942bc3f8960771ec478870feaf85289b15225e318ae0f6b583f93f2b244c918d91234cd172ecbd0a794b54c3f83f24612617a909334bcaf86310921c27e1ec9323cbd83d89325c8b83d84786c8f649ad61272864cca7aa618c8b95f12f48c3d89621212653d4722e2d8508a789285e8fa25d210a1424870fe25e3784e8a90fe15247885212498889250fe4cc84a4610a17a92a2e4d823c97a4225e23d3942cc9))
(br 96
(k 10 22 0x14309b8955fc2ec531462b2ab8fe2fe28d6f0c72762f88f0a104d88b2845d90e0bb4443f09a04da1a8b88f1a52f06f4ac14228c4443f28e23c1fc5b21c34a2653c13d0fa574268ea09322c53c6f1394352914f26a50850a8a17e25d5f05fa7688a162662165089494325e4748c9264ec88a4612f24c8887e0bf28c3782165f9431ec48d7f14615c5145f0b9a925f4a996323a50c929194bca7926272515110c72844453345d2708b862d170a8a2e1d56126a56ca592b24c48ca114944d270c718d3f1171172964984a94b2725749ba160ba88847a266c837821c9d843a86a789286928a4cd5f13b2845852713327a8883d89313b494a1a7e918918a326e5ad131372562e689a5e09791e21cc712e53c2524ed2f29e49c9314f16c4dc53c8897e24c47af63650b03da4a0fe5cc51a8618e0f20fe4a8bf5242fc3f87e16b5cca30bf2e627e5196b2729d8274302b99469d90b28a4ad2f24c1545143faba2ba67cbd97e17eb993307f31ca109d9461fc4354909b1163c8d211d0d22fc2693350c9790226e5249284bc9bae65143f85f9029e8554442ecd945d1512104448d0fa0fe2a4bf424998235094944e8848555114851d13326e9e826c4b87726e1fd3327e8c88c91d21293a460fa4bc47859c95a664848702853b1ec5292725e2a44e97e17e17e9d81ed2148c5c92f18c48c10e1ed3b55c7f44c28e2229794f11e2224da462fc4649994a3788e97e23ca393712b5aca9a124ec23a5fa224fc575191360a10fc48c8f0de9389f93a09d48c4587f2945484ad114bc519261391f44845f888a5e1bd271b224e53c49c498a11765f837a6622253d2f1372aa494a4a7229284a8a0951bc17237804c852ec50888936136518774cc31d4f1b248417626c1ecc70fd3f0518fa0c724ca52fc1365d8a126e2a450ca34253d18910a2665d8811335744454d27e05d2ed210c24947f00fd7d10e10a3f8ba0fe4840fd2f24c1443c902232495470d924e18e9794a14d13a9e89990e254908de16b10e45849ca34ec5d85d8fe2745292b2fd1d45c24c254a129a5142a44d11a0d906e4855d0fa0d94dd4d13553c535491454ac8c89483da4e24e53ca6a429e97e1274d42849089389a235454bc2fc478d92941f48c8de0c749c12c49921212549191115b446a4a04f46b11e31c6f04194a5fa4e4648992110e4e84ad5f093935127514429269781cc6f10a25caba9e5ca164c82965250910909352410e49aae4e4bf10a0468732fc54a122129ca2217e27a4617e9d93f13f4cc26691a5e084926918a306f26c88886a764ad27031d3b0562a42d93924c2e69d94621c2ba2d92704f57f26e44d3b1232647b2225544aa4224224c8896f2be14349c6f08ca424dd2f12166cbd8a7a124d8b795d0714e56b1094ac0763785b1462143193f25699a2e0a924e06391a8497e4bd1127606b1371f4c725645c49488a1255c28a45d272d2a791924c2fc5b09294f27a498a597e17eb989ea221264d4950bf25d2142cb1)
(br 136
(br 139
(k 9 21 0x44d394f41858129a51415f1bc85272434518514852e6978bf49c4e42ac4d8a357c4ec5585d1422de588a309b2561369e8a31132de55a724f82e45da7a44c518fe1454f457d0d2925cd2f2429986482269987125e5e88cafaa284caaa26628d4d5fd37514a199114644c5d8b90b0afe908674f428a4f57f25e8685153325e9c8a2a4e24e5458f10d28ab7814d331462629e95528605f26258486a665dd4512f28a17c3f16103f4f49c9555455f09296d29a9085da7a434bf2a410a648991620b109ca7a49ca19562355f1262f85493d0bb1bd6d051abec7831d5f5fc1bc9387e13c1929e92126e4ac4d89b9212862d62d61ed372869e95627a284958c913658867d2b2c6256b7aaa4f80aa5d97224c5189b1fc234284518a92869e89316249cbf42426eaf8a536421427a558bd07e31c294428feaf851852850a7a146294871546c84390210e33e5187e4f84f8de06b2e62784dc95ac6cf93b0870beb789ca7a27609e13eb7a8a0fa4f4a32145cd270a531c5fca1a66978a48c717625e558a686b0af93ec49460a922c4f85509f11a518d914220452a7a29817a24ca906f28a55a5e1462f8508fe33897a4212f2245c97b27248ca682345e86d4bca6a6e4f40a358c36a5e49d6f13714233e519211fc1029b85f0d92f44dc8327c28cb19672461ac93a92085345251ec2f49d8224a31425292b2fc29449428a36ac64cd2f13b5d4a684f843a8616c3dace1374bc6b1432e64dd21055acea48a192f4ac1f46884f86e2944684689e1fca30bd13b2a427c8b1462ecbf1c515)
(k 10 25 0x24c4ec1753d14a4f92b0d604ca760ec3d93e4ac5d8af1422943795328e24cbf24e2c4998871564bc07126e30af24bc4dd332ae5145143e8ab951434908464988bf514991334e41f56d2aa09ba6651c994f4a903094725ebc95728a3d82a54523a9382f53b24a4f4b583687b2569784f5373449988f14949d1509ba8a162be88f0730f62e45589b13223c3f85f895956162b592e2ed1d2ce24a0974956d55c242a28da0b125c07b64c492fc5d91a28693843a2a848e50a90aca8a11a4cd5725ebe8929752cac6884a7225e9388485652526697927454728644939452c4c19331254bc729154744dc14c5d89bad623d3328e9e8345271252a50d2152314604f9450f69d93127210d17f484a92729980ab5bd3d4ad0910d0afa7a8493928a1ec6cad6151181176909394ec9894521210d57d2b21c72aae0c4931176ab98324aa29512824f44952b0e556c9d9772ce91842848c7293e3d9330b61ac156a2822cab13327c27d3d0ab4d5090f60af4cc5fa723956b1452fe4f8e55ac259bf33e156c796f3065ec3f8bf0b622dab05781f9350feafa123649091d246958515570e512b4255f21c5ad770265215e4b58d128a3953b4dc22c0f69d92e28c22c2a4515092fc519670a331c870a517a2789e8a916b17a4753306310931d2114d1974244f54904b4852b0a366c15284ab62665bd3b13b26624265d2b051a76428761392429e91d29a2f49d8f63949f1931571574cc8493e57a8e05f1520a322c8f2561094acaf15f60c279565bc08b1caaf9564dc95b1e51c5fa4e15205cc5ccab694be89dad26048551411aa2ade49cad8bb0c20a918528255a1a10a9e8a4a6a2b28e8b9959376be8bb4e41562a43588b176a28da28a4f49caa299a5e8983089ea822b225e4c87104fa420e624a90a825dd4507109b8ab49ca0919534aa8bd1375144bd0d5a4a90928c219517a2a932bc85a52f13228a8990a2429c82faa2a5e17a939211270f61610c72e4850a0952388a2b3e97856d2711a27c8f49431c27a638c21243685c90abca2a24e18e4f42f4854bca395716268804fabec996115e67d2f514a49232ee58c4f4b696349458d7513d4acb394d13d5656b0bf04ca6e549b22260e258821d8d1272fc16f5ac438af15657d310ce17e3d88f2824d4635575142652b23428a46b3a26a13724e8992b5b47d05589b97eb68af025c3b8931322484b84931c1891a1541545d13e588851521622bc1e8512aa1d44588f17224c9087d10a2a46d49409b92e23d57234b19271571754ac89889a4e9a89c89296d11a22c2fd314dd455f421d150988a3ad623d450d158c4e51309f11eab89baa62ae9a82645786711323c624870d636ecfaae51c5fa5628a8a864d474853d4250b))
(br 146
(k 10 23 0x49d3b09311624e6393a27c2ec2c47913e0de27c484c7274bd09d52424c7f45c28e49d3b0498532d619c63a2e5a4bd2ae5488ca3a232958aba6639404f9625852355c55c3f9266041fd650a491a98891a664dc909274242763784e85897e49869090a7222c5149d2f448420cbd2a417445d3b27c1bc0e646a921a50914721228e424918692a49caae85819d3315255c0c20f64e81c57f11aae9390fa4f9271ca2ecbd12e27e13eab9171fc2961849e86f0f64fc9387f2f4bf44c0f41bc4f9172269885f49f1841e52114a0972944d9a214a5d9b217a18e4ac1452a44e9262fc4f97a5250b0909262324dd174ec91913054a26998938d23952f04a8970970e44e8a91e425c9313e2e41564b8a93242346d04c97207142c5c8aa9920fa564a293927e4552312745cab0792bc364558218f2246578ae9151ca1926c8c2464bd07d09f15d3243d2a56106383c8992f454ac20f24989f0a9324310b097a1bc4e8970848349522e264a6616c939170da5580f4a91613249f6444548483e82123c93f296c488592e0552b221255c9748c93b220f28995638812c5327c23a84915152648991176046c8a221a2162bc4ccab17a0f286a964fc4f8a194f13e5bcac90e18e9791d0ab45c2e44d43795627c55c49d5f15f5acbd09f32457c97ab61322ac8b92f19227d550e548d134c416b51d4501b40fd372bc5742346d1b11255742c2d9432662ca5240c6578be93e54d5748d09028e12a8a11a3685b26684899a1a31d4f09da8a97853c9187d424a59431714742ae84a1a46455c998ab2d28992f4ac42442c7d17a4741924fa264353909d92b292324a1a8a9f8226af92f1063789304f53c2ad3f0792d24e48691d133424469192bd2709345c7296208493922a4f899a5e2341ec9744c4bcaf10e49c4985788486d18e588d942c27c9909f22a1549d13609307727c358952764fcb122a26c04927c8995721aa286b28e4c4bd1320192fa17a1685d4549d1094e52308a8d92f45149f45c21c2f52312345c3187b2ecd12142969d849a2a434559472664bc17aa7877274349a210a4f8a794a5b453d590a5a7e9d89d89da82548388309520da68a12171274424ab14a584549921595045052f149424ab83c89da2ab889793f3442ac54a66868389492641791094354b1265655728e4e4424bf25e988b294714f4cc9793f13a39498a3a918ab93f2764ac5652f4644ed2115f49c2ec3d89194a17a438c90bd08b4c49f0870999324fb0210a22a4ccbd15e9783c8b493125e2d28a9271c4c08992ac24e2a86b1154bcab93128e4e5410a593b0de2acac92719260cbd1b22bd2144c04d09e5e97b14b67c4ba42524578a50c90ac93b2a4c7864b3e25d2116113917a909561452f4d91a20932f4af14a156a0aae4545249d93d1525c41c4848a59a23684254b57425d390bd92607d324a39612f52114124229284a8a28e5bc5b17d1532f41449d14a1e4d9045a424ac644d90d9242aa86cafa2b29194155d4f0ab17a2de5053b0bd3264ed2129215e2f4ca94755c0d44693d2ae265454bc1e42b82b95231c5655f0f62344e8930a91564c82ad7d29424c644ab9563465788d04997a4e8458a92954109d2ae1565e8a294a64824c2a4791922ba1b48514a0faa08d1079234ab19104b8fa5587311a31c9917e07e574c797d1162ba648d92f56949d0b23c1a25244ed410932824fd2113957d1721a4cc4ad2723a09da8e63ca99590ee555210d252442aca24e2764f88f27e4bca4a32424ab8af0e5033aae9d8988d15ac1a54725e03d89d896418872c45c85895626205127cb111d3247107b3448506b14a2344789f2bc4851744ca3)
(k 10 25 0x11d09faca17ca487f4cc474612760bf2a52108527a2842a49313d23a8493b5740be2fc9d92b24c22c5ed3b27c4dcb094d28213a68868b22475491428aa2e2824ad2705591d1a2425132620614b7896898af51ca193d26e9985bc579470fe9984f93b4c49fad654caf83da522764fca995f4ac4992713b44c728a3a6a4f891a4224c3794928649c0bd48d5d27654c9596b2fc05e93e4dc5586f5fc3387f44c93a3a26e44c9e855d232924f4bf0de1fc48cab2a68484ec4cc5493d28628a9894151c9593e2fca987f24eb783e891a3a504a695526a4cc9492b26249c9dabe0934849da9e12153c48453cbd0f65e96b1b2a28a28fa24e485651412745ac9e9520f65297e26e48d552ae25644c9088114548c9f16b53412693ade2929aa161262ac959212463953f2642265594927a50c9589326615eb5a2a0a5aae9da1a0c70bf4846c8f62c21744cc6c94a6a4b6899a12bf89996f1b22129bad61551fc67087242a185289d0be9412a4484ab27c5fc2a49593b27c6c8a3a425e84847f14aa78988aa9622be91891a42256a08de2825fcc389b92750c1425e88b1ec364524795ac0f24e8a51fcbf5145cca497b1b29f82144ea7a2846c9415344dc5b46c9372929e8af96209f4ccc88bf5cc2e64ed474845cc5fa268e816f2156b594af8bf17f09f17e4544853f2de49855a66bd89b0588ab5ec3f94214559442a5601e5155ac2d94a26c17c5fcc9126558a116b2fc50d3f2aaa484c51d2265bc3f9492561514fd0d04293e99850d73454535554eca345c1694acaea16242918d126a474a19330a29324c5090a085047124e54440931212b99673225b4a48a49092ba50464a6aa384c83f30e5044390955c4753f44c7284f91310e4cc959531134242565e89398e85853d4748444ca305756529289a4617d3d13b4348a91e9c8a29190b8a8e55cbe94b15b1395a42e5452664ed3d0859454f49992929aa4863a4650c8ca4e126524a893f1424e5350b99434cc4984f9234651d0bd00fcbb5144ec6f2141692664ec9c8de5d93f2ae4e8ab89d27c274bf05f89d22c9d98e1454cc9a9528988e826a56d7323a2e49317a4ed3126e55c95923137465211ca28a4cc2ac72c0d6429751911c45ad7f67cad855151574bd45450893a9213aab8558a10a083c95e22c544bd14248cab18e0a122c2848527d1508b2944c83e933262294938a115e4ea2622627c2d2898558bd4cc9d94b18e0bb44d272568a8899335251912721a2ba49c638990bd04f0d22f4a095606d2aca10ab21c2953b10d2ed3344c499520492ba89827aaba2613d44cbd15715e2845dae621a55ca98a149c2ac4fa7621aa48579272768ea661162268a92713652c9d98e9c8e50ce92b48c48d191324c521017aa09352768992121a4ac4348c9a253d1505bcaf94753593292cf84eca08869a253d1514d4c4a4a961a250450513256484ae94f262525390af0da9e80d56911a2649893d292a285e85e8a122c1243687d13c09e5286f31c2bd2149c1169392b10a31d5742c8f0325151331155bcae88a8a92149fa762aa57ca092921a4c5451331672669da7221aa485285cc7b4ec4645749c3248c89948424214349c4f95527a8a8b1a8a0594545889f232b7868a724fc98a761ac4582a29ba764f4869212fa464459731152adab24c27d2b45cab8af050842aba5483daa20fc344509272ae4ad4509d03914a23cab2bc0ab26a5145093a998a94fc4d4548d20648872c4348a513513d0fa4348513a5585595e9987b2569c8428af1410e214a6880e4af604ab0478672bc4fae61a21a48713f1ec4582ad1d01f9922bc478bf2742ac6d0ba234a14551328d2f)))))
(br 114
(k 0 0 0x0)
(br 94
(br 138
(br 139
(k 10 26 0x1ad230fa5349598924e4ecaea7a24e05345d8d6688cea8ab4ac61269d8a2af231d2f071564564d91c22ce3443e8559721554f42085104396620c2a87d0822ec1449f0a525e309a20a921c09252837956188529a218e2cc4109e5c83f82e8fa192688b21a2564a481370ac7d27c2cd2f4f4791372248517304da469e94225618e1e46c92b07d614bc9732c2ac93709ba4a5f96712b12f4942a4bf2e4514ac9492844acbf8b49334bcd114126e908e28881b20eb3e1dc5c9832f2524c09590afa7ac487d0e25749781f4851590fe61c6385657b1894ed7f15d2b24949f21c564b1836a4e4cca2863abe9782142152f2e449479136172688a14f40e2928b94845249d92b08b2cc928b91492564f8a92fd1150c36a8692509c83f9a26d44982e42d4446b10b5358d0ab29242c708d11332164bc43125534b594367c27c218b315f13f10cab11a24c4e9436242ec4e82a879254468890790aa079494919330ba5349c92a274294bb1062346b07b27c50caf84fa5613a9789589d2cc13aaf96f2ac99b123789b9b205a1c21e46f18d22463471142ae899868a5e25e2785d0b9544494a88929a24344988d13a4381a25446b2ba364a51920ba4f88d13a2a41f45121a9e8a18d1266154951c24285d94924a2c68585489307e0e22e49d13e3023023089d2540950a47959431a14a92c48a19212724ad9d0548931564bd8944428a9585f555312504a28385b54744853d50c6d4d1071142a68baa924e425e558bb4448689096b2f658c9994d2221c249d3d2920f69b90b21acf82849f97e33eb39215945509982db3e3c8d164430890a5219c1e48d0be1b4ab19f1fc255b504489e21c429761cc222469520e2474cf93d1c21840e2c8a5e2d667c3f19f44424a0fc8e852da89296910e949412942542a48d08912f2547909511259b121520fc9312513d242504b921a24a4a81fa724e8d61632429b81ed7b2d60de4fc909562ed4313f090ac697a4a28688949097ad63853d5744dcd9584b703e8be0832945989d1420fe2842854f1e41e44d9a29e8528b30f22344d8de21a24611c0a69e8b308e2863ea6e4342cc4a4a11c47f1060a18fa1fca51262a4598be28a928a18aea4a1c54f17f0791b22c61fa4a2841c52b0c7142a4ab24381fc4d87713320c5d84d0b21e45fd0d4f42ed490e20f2689254fc514688c703eafe25a4ecb39065cd0d0bf9b70c4c1885a6e9e92b1632ba928b1a9e26659a5e0a926c4fc585372864bca10790fa4989d1371c52104e8de2ea4bc5149d27e4858909e166508bd94a2ec484b713f13d27e216b094d67c4f58303f93f67d8f0c4a66bf8aca9e29e534256ac89594a3f9335d455467d614844cc585215cc4ac90a5e1f83f9232565ec48c5858f2866ad3d13d2f6c189b97b59c26d211214bc27a5083f8612944d8a4ace17550ca0b024bc90b6a1812746488d2aac481bc9d0f624d730cf8fe276909452cc5508709e1bcd9254c1)
(k 10 27 0x2662268c8435135845154f08ca262fe276db83cb3a9985cd0d5144348d15d5a493a820a2464aaaa200bae689822c63a26ae92729e5084fc7105f4f42ce9e8714cc63d5d02fafe8c9a214b5a4898a14ac50499a422ee3448988691315d4ec1f29e5145dc89a7a2345044f4d122651490a4e8589789392f57444c9789d192c48d129e15f5741f4689261c224eae94a24224d4f14124264867d4f0791a22a5271412426487e8585744992953c2943892f14f2b24bd5d5c453d810a9584344548a2505230d10ab1921bc5d8f209fa9e1c52324e44c9093a24624622c528e2548d604fc4153d41242344d903c9591c4a68858822460b6184792b22d61851363c56491aca07908b4658f1265485149d891a7e14956497a9e62413e899524dc9381b52f0fa5d50b1c5710afa9e44c85b020ab19248c549810fc5116967cae89352cd997b2324dc1ac2e49542cc094d00e8a2aba0b35a49f9331ad23232978a7ac64ec4bd8909f27e8984792f0de939a227e2c2859373647090a928246a792f34407d50468a4a169344575250fe5ecc393f48c8f2924cc9b856c68a5e9386ca72a189280f6a297748c97a6e58c5dd330550854bc55ace2469d8345234ac25e495371594cc584a112f4aca48e25bc26e3452315b1232d62acb3a6e52448d431374ac850cfa6e3dabe2d60578fab588b19764cb39732ee3452f25a31ab184f52f0d918e5d45fa4a9d92129215f4952307104f96b0d622c854dd2b42c59c63863ade5544194323c4b49b83c8fa2e4a09231424cc688978d150c95a4e8880bb166928d136453c550be4ac999890fe5cc9f92f4ec04198e4386391e9796b2be4fd1324e1a249c50c9e83ea42a785851d4bc4f497a6625e88821c254b30c6da83b8908f621c4947f1bc26c3791e13f26ca50529a24bca7926126548d612b13f2ec31e4a91925656c9b96648463a5e06b0fea78baa5e31c25e464bd87e59899a6e44d2517924244455087095252a7a86cf824c0d6388de2322e88c90e18e3093a2343c86889b2f64cc464c72940f23893d0934647d12511e08731c478fa5484e8d10469369e9192cc4bc31d3302793f26c7d0a612c4fcd10c623c26cb31762323d942aea460a2a9e2344e96648409557cb307d09353ca114a3f9270450a53443e91e16697822d2f12f09d12f29525142479370fe63a1660827a6889ba220bb67c10c608bb344a0868860a92b09390d124e8883f8c204a98252c88a5e5849c89ea924dd3315417652d4f4942c212ab58d13044dd9f13f17727e68c59ad64aca59374bc27eaf94b4944bc4bd2b24a62c4accfa960cea8a979490fe4dc9293f5ad4f13724a9c8d61371195ac9695b296979750d15241a25ec850fe4843794b0ab53c5ecbb12f505430c114f344b0868a7e604305592f69284bd5b4455d48cc483f8578508c130657c52c369a25047d534c28bf07128215f584c1242344c79332ee5648e82963e9a2514bd94124202e10c6897b10a1f53312b4954d14d60d3f0b5b129c89985089e8faa68998d1282928af8d11b490a4e0fa2540dc5d93f0f60c20dcab2b64ad9d19d152c4835826046248358d12aa5446d09994559c5152b33e2d6c489f6ac31ab38bb1334fc9585227260c550c69371b4248d163d2f44c4f44845bca5a8a928b313d0712420d62baa5a5e9292929a4e41ad2b53c4951312b5dc4f44bd4f28a4b4a5ace24229e5a428a38a4a222c68a5a423ea4e1825c44a885302444938aa857a4a29ebb857893a4a4284f90616163c9292d12f166a7a963e9494dc10c4bc9294952caea82059a9e49cbd921494a08a78aa1251f4b395107d26e4a54f063d612223e9214f4a485528260444aba3085784f497a4e256bb89f12f4dc27a35852a4a5749c8978aaa7ad22964f4a68a7a6e59c4e5131fc296a7af668a162164f42cc899a26c96e0b753c24d3b0a790a282869451422562193b10d634bba5e484df))
(br 146
(br 163
(k 10 27 0x278c716633eab8bd91e9196f15e2fc136918b712c4a94f242969372964e42f608516ecfa9e484598a798e9682dc91a5a64c33e5895917b27690ac64f8bfb0e29e27c26c4f96b31c26c1ec5b93e9089e0f61631945b93e2cc9098f1631765bc9e92353c4f56b51448c4d8bb0b15ad5f14f24262cb589106f12127cc709961cafa7201ed9f5ed211212a44444ed215149c97e8b808727cac89e86f67d172462fc479214b45ed1115e61c07348cbf13eab896a9695857455c1bcb1444a786054b515232564e44a9214cc0ae514638bf09610a9ea2e09e908a993210a584ad94b2dc4853311e26695a7e09b48c48d334bc24c58c9d92b3262565f97f11950c2fc3f06f57c5fd3f13f17e2dc4ed4513d172ae2bc4792f49c1742c49f09f1d49e92305fc9f4cc9f812d330f63c81ed271162fc5793f0644ac9faae26249cc72742c41164f9410f64e89216128228a6893aba8ac927184266588a29310d128a9393ac089399d04f92f4cc3d923514c192211e1f408b5fc9f08723c91aba0964ccb70632762764f9234fc24ea2972548478978e62669f84f13331c919822de9c8478ab84598e2687b09e1bc5d84c96e31ecf83da7e1768b8af0cd98b12cad8cfa5634a8888f3062323d93e0bb2dc5484d22e1ec4e89f5044653b48451427c549162bc5b8bfa724ec3592b182b5a26145464af91129609d17f27d13068a26a28c0a5e22695860a220c113e8c821511296a2a4649d330d126248d3f0bfa965ecaf9371929ca3a37c5ec56c9786094525e2c43696b246a789e29e5ed6f0918de23c5ecb712657825e0d95313c13c1f05790a1e44bc9d16b3049c88f1bc2b8438c616609952c9894f25e2ecaf48c29e18d7b34648cb584b44f2cc3b84b0ae2bd9f03b89d1521b4acade20c25a3595e0ee4785b29e2f65d96e9982dcaf14f1364b46f05b95e296378c10f657c371332a6479220b729612d2d22e44c97a7e1264fd570aba962cc2ec55424d4b4fc5994f67c096cf8bb2bc13a4987b15e21c4d0af0f62eca7849a5e21cb102695e3784792f2a624c54c58c934fc54caf1391ec126578de4da420f622c5c84793a13a5d9be8384697d25e1c253d451922ba5949893b0af55d4b0755045045054b27409d6f545282385a514b07329ea294166423c23ca92de514af8b314513c5794f08f0f65fb0213a4f45fa7218152c2dc8f2ca172254af29e1268c82e42508614555cbd9312c627ab2a961192643287b33620ebe9620f612a24caf09f2965fd5729ec3b3e13d27c104c89452624c8588f630456ca793914b514988e2268578aa9520fa15e4bd9f07d1341948f1191c45c93228a888479826385e4b8b725f49e9650952754148457c2c54504a9629085b8b258429edc90a09a27a3858552c25e53c4892118e61cbea4e1349195f296608514908c934a5f5270329c82fd5f67cb5aea16628a14c4ed5707e28a4c4515751452bc638964bc8506889613e9083125e21cb70b112f09f5d48524e31c7b02344b2bc49a0e2421222a5112fc274c111e2961525b93d25e57c598708979524f820c2a5450921ec1b89d16d55c9c93e41c609621c24445b97e09e94a144a588723c4e9311c225e388b10e127c23c708b12fc5c98e03213a4f88f484654b411e2bcd112a24425a4e94b2421225b97212f164a537d0b)
(br 108
(k 9 23 0x50452827c991c12944109f1364289d1221212cc49a0e22e2645288f10e26c49847a166084296215227c5643096626d6105298220891139159182b0b42144c88b484113ed28a921441c1e447429214b113729a554a193d44422e4fa826043252118109908222254b52152488c08b20ad8e61641050b70541021488b52145692fa164b10a904c9623c82ca825541e521111325610c19135042a5210a92c464af2a282fd6918244c5e4b09622948889b917276908da06134a148911820822d2444609392aa148a5644485790a55f42c464479122b68104393024442c56d054564305213242c4590990b127c164588f2554648b3136b0aba3e855c83aa620e5b93b0750752c42ec4793f214214950da276a58428b33041264a91109f2c44c8f21b12c4515a45f4a98bea161e82fd112ea2542ec94a2e52c55c8b8f22d283b4a06d144258290512145fca98f222e2568e90b5a42c51164452c24c7910713e4a9133244ecb68a293b16e4754b1175642dd13079244564a1a221522223c8be87a5f827c3c86f17eb49622265a49c8c11455f01149316e214888f235a25285afa2221e5691924fd371c452c0d627ea588b24c378378f6a99812be132274c111321c4444c48714f17e588c114b44d3b13b26e444aaa420bb2643e87f0b124c4e8af96e2be264b309fabe4a8b497e2762c53745c23c3f8a58b59624444797e1624a8b2a42858ca14b20c9e810439a2e58827a760fe4389e9222264f4a511616e47849849a2e23caf92a08f5049d08e96222e4e8a50992dcb313713b4749b014a47926a58b742cd1)
(br 53
(k 10 26 0x25624eaf92127e4745ec9783792b0f62bc318c711693a261452dc8e921232c785155f2ac4bc9f89b2f652c8c91d1be4e4a793760c4bd1115726e4e49fad611357c870aca322dc8e92b26ea9893179031654926908b72965953f2de2de4f5392525ac43823c5795629e30a5baf665cb186bd8b16e9385b94b5fc2ad3f2ae16e15e292152a99452dc5954d0914f45884784eb78baa7e55d6b0ab4a421a55a229982a40fc5599b2329397b296a988760c5d44b4ab945272a597b2d621cb18df57c2f65b8872724851302ed2710d5156329e17690853d691555149faa609b49d97058a5a1164884998e6aca98c1a7e5a449c5e49128ac0849c8b65c31cbe92d4854b01f52d11e638cd94b0655acae98f0baa2896a7e60cb4855aa6b785ac26cc728a4fd632a69e9130cf93614b54c9f8bb5fc3183790d28a13a2e8a90c215c9f86327ab584d8675532741bc1b27a0cc438631c2b786054b18221c5ac59b362962b8598c627e5b8bb1c2bc8378c72222ec2cd6b2c427e5ad0d2ad3325297a0e16953c5158f01fd072aabcabe07f57d3d17e0a48fe043a963f941162bc96515e55d0713d53ca9afe27a888a581f8af31e57c52d572cca79112a6978cf8af19f35e14913a67da513d44486ad668d2f2f65d42bc979532faa5afe33eafa8a4c4304bc95513a4f4a5a3a09b25e1dd7f46465caf93155c44426caf4dc2cca9a9e998145305792924cd0d29e5741f51d4fc4b4aba7244d2309918306f16e2ac9eabea296319b17558c9793d5a4272514b74ac4bcc70be849aca2f65b85597b2ca6ad0754c2644bc930991bcac8ab1920de5bac626e53d3d07f44d21097b6a1fc5f8465452425349b9625e49ea221a22c4ac8bf2420c890a3445ed39176a98a7a461532153f0a517e4bcafa224ac62d274f42745d4952b22fc90ac60ea152588e216256490b2e159162b195f27a838514852422be4fd3712f2b2514a4a0e49c504b71412be67c6f13f1fc5f92311110a95af227a0f60b11bc4aad617c54d2f0fe2d2c990a1535d4af9495148398b02a5452145149b0fe2ec2a44398e2ac4dca2a22b182b242aa6bd8162b593733e17c850ce958528ab13a2a44f46d2dd6f4b5170649572f65954b2fe28aa9897a5618e54d630c7ac655d0717e2ae898978bf45c2aab08b125e31ea594153c15c23c41caf14b2a4244c71532c49313911e11eae94a162162a285749328a4e852a722fa2e90a0854bc478bf1ec0fc0ae57965282c79172be4bc4581297e2cc469320a7926528b10a592620d2f16657cc117d09323c1e4a5242093294c1093694390688952bc3b87b1662fc4b14f0c14f4a9852d8f2a69084f54f5146d4b493d50429eb4ade2a69b83baae5b8488af98250426258952282909374452702952757cbd96b2a648c0c43284b16617c2fe57d2719248cb590a2ae5ba962963f96f0af2be49c384588c152c3056f4dc52d9115704aa4e52cbf89eabe478b109e0b290a9391116e2ae9e8a5ade57caf12b1fc91aea0c74f45fcaf86391e16e57857a4ea58afac633e52d5741c58c296cfaae9089b8b712b23cbf05890a41d1715519f5acb79692ae4dc55414a868b10b11cd6b13aa28af96b60418caba462d69e8e10b88a2af2329412d22fe9eac617952c9e9572de93a5e968af8ab09d24c978af37d0b)
(br 152
(k 9 21 0x14aa4a16434df25e1be5f8be91111a2755d2262c45482b2899071c45492330220e43491a72998be86c57d26632489a7252c46818e3c93317d52c53c8d1c49b8c9274a0a4e099133214c086d1332a44896222e24e5283c91a0f286886a464e86fa5213a37d41071324aaa8a24645c45cb88a90854e4b10839622e8ad97e0452c50b05992211a274b11922c8308b10bc8109624285494a3884d86a0c25f842c93a1a2c49d52d2d17d12d45c21696a0e2fa3c85bb2244d210c914aa2848a5a322c08b10dabc83d0620854b4a90450443c83885f8a90852c52d1842c4250a50e25544c88d3022a5290898df4a45889a0c29088222626657c90aca2343088395f12115f44d27099192858a2a2e1369b9232747092d036afa2344291319215f49ca593b3020c45c53f27423c8391110a24641d4b4b452c96a722be4843ca6612d68c9988b91331c868855941324e8c254818e3890b157216a59812fa4dc9193a11318142c9193a5542c8da23444c57d272423856509d21452c42c88afa272899592aa1371e5211c2234610854b5a112d06e26c298858bd91113f55d2d184274790532225484d8a912627493a0e13a2ae38a4210b49c8b88b90b4849193204ea0e9093324618e96a72588434a94a46509696252c9993f0939712c65549493f514ae9572469785bd2d22e55ca99330308914b4b13064bd0714525e4fc42d272465f91d025a4285924e489628889997d28a8986f896a0e25a6489926e22eaa913484b9107222514a193f26e2d648c889754cc2c52705886f94f2754b2464dcb298324e85817b5bd2d565171452728986fa5e4a4d1)
(br 174
(k 10 24 0x2be45ad60a927cab2648889b0ee31c5997b4ec44d1d0abad68c9530a923291856d6d2de62c57d592c62869da5a0b32bebf91313ea28979232264ed3f0874dc9c84cc4f8991262ad192224dd211be53c1bc30458abe4844d965222474498ab2a64ed270a7a5e2c6ac93d17927a3849c96529ea18c198b5a425eb496f4ec54cbf09c9768984bc464ac8ac9811945c962428428b94f4214710c7091953276ac89da5e43832848c9b1f4498712c4c109138425e9d95315f16d5fc97a7a8889d97e968306b48e227658c4e57f3044f84897e1829e838a9e29eb281f49331e44c5a53b1554449912f17e53cb28ab27a5c89e9612ca5ba424a51715b11918222651422ca293e9792d13b4753326e53c9f9391be25e939a20c5ad29d94b0bc8fa55c5a53b1c25152f0a58fa5953d13d31e45c9194929a2daa596f17e6042fd630910910cab19572aa534a48b18ad8ce9da5e0b12f652d8f0b15b45b8bf4dc2ca479c2968328b707d324a28a9aaaa78b488ba5a53c919374e41b4578830a78fa2bc6887095f2225f4da8754bc152608e11a24448f1e414a9789d0ea3882452f5d42444b52f1c2276888b0a96296688ba13d34a35264a962c2be8548931320fac089d07d245694842bebe8b744c18c4982cc638c6978888c71ec55962126122166a596e11e2ca5b8b1684584a505d444bf49c52ca28bca5e6fa160b74b44b5112c23843285589e94f48c3d89325257c48d3927e2a6938f232656cab8559234cc564bd93d2ca57ca9a9637cc190e15f0ba384a29234f452c8742c13d57c8745c123174a5b3e53c21ca684b487174aa94b16e48cc08ab09d53c70a6614f13c5bccb95b4cd6916308b4cc85896a961e4c716b0ba53c70a8a0ba13d2d2968e123ac8a7e12d1742b2c093a0cc174411715e454c2e82756953c5e54b13c4b53d1c2938b1a529789790b22e57c9193944c2aa8b8aaa9e44ca59330b30b927454ca5af264463ce14bc10e514938b954c4e854d3328a4f47907945c899562ca4f45f54b29a152968a692f5150b48507)
(k 10 21 0x9fa8a4ac5155310d097a22a2888aea34a838a2a3223241c9d48c48c888b12964f837a2622e4ac44449a1622645c2650b09a444274a91615e49e88584997e2ecb10b709d45cd109527a70a8a14b41c89889a2e12f5a55308f16e859829382968398307b3249986f16345d2f17b5944f81ec4da864cc9ba2218244493837aca56c9988f296a989393f2ae444a190726e56c9994b2dc9594b192be99b29e6445b9192e25a4958aba7a45c888a593d23227a5ba9a22e53c4eaca8588b94b44d21025668a7a5e44d8e130212634a09e549361262f2b19624ac58cb3305171172dc4789f84cc850a293a594c117e9189195212f25654ca79828ba1a2462dabc9592324ad4b04da2e4bd2113327a12f2be9ea2e4dcada2249c1266389527e57c57852c9182e98e29e59a5e166af85493d45c9b1232dc27ea58961274bc215231ed0706124e2dc0108faa29272c43890a3840b122213c9f15e41c7d11a2fc5b8b913a36820d2f13a31c5b821c9557cc11210fa1262e85ac832c44388897e5486480caa2a7a594a90fe24e4e91e16d52cc09a285a5a216344979be1214bc49c5582b2b49390b49563c858abe93888855a664e4a91bea989f848565272a993352c53c87049d69484a58bb07909924c439521764cc5e54b4b52f41c9b897a5625e898214a7af62743c8a93025d41629691131c0854b4b11a24456912d09b60c9c9292c6a28ac88893925aa994d29e2a69e8acaca2f25943d87f0f21b47d4842fc5987f13e0fe5ba568b8274888bb4b429254ca288d45cb112a4cd2d2562742e53d296428791792665c4b0899a2254913272b58a58a6ad238452c9e85a47d1c296a4e5ec3f8968499690b195324c27c498ba969622d2b0824c8515227d1108538545058a8a3223ea7216549c49d531454bc2754d0bfaa68b838a9e9083c9be858485131692b227a499191c23245492106d152274b71211832a49ea228b810d214bda8a4fd1316e1b4b489d4cc6f85a4908a92aa1f5174e42e45bc8896259470818511152bc84285895259470a1a4ccb89214b429e164708c951410a8885c8b210a588e14b45c5390d137c4bc13ac8a964e4308df24e445210a2b1e3241635acb11c23252d1321525b8a794518f1329792d0b745d211451524dd111be1a29c87e4a50b05ba7e21cb186f8a92962722a4468b7a8a9382dd3310e4f5ab145272a4899a22a99131452322a4af95509d18f49d69145444a4a5e25e0bb152cd89326c2c54b2f69682a4a5a5e594b795f27256c0fd4f2a637c34aa58d2abe2426482c91116e4b56949c4e59114b25e8992942c4b44b424ca94bc898795ac5bc859133064f4a48b5a7e53ca993945d070a589))))))
(br 134
(br 111
(k 6 12 0x35a5a2be95894a9e4e414a969754c452a522544294b28a1a296a5e256514515391454b4a9a2285896a7e4644a533)
(br 150
(k 9 18 0x4289197521c9e97317e254c4842a1627424417648aea1ace28a902c889344224e113d244850852160b9692822a94f38a4cc1946b2b2292b49c22a6a793367c3843f0e149c21410a388a7922cf8a92829191e2ea13e5b8a526652411e4285baea858689660e2a78488a990b21499a2eb98274448611524cc23c83384648b16252f16d153052a2e9895b29655c4bc8b8a95b45cd4f2dc42c45d2f49d391171672964ed7324e13b45c2788712a5148b9061f4254b333e23c498c724e14824cb496316631a514295cc63a1612a12626c8593306f2ec26cc745c3f4bc514689330b642d23042d692aa1944a857ca48de1f4a0a4620c0cf90e5996717691a6631d2f27e3581669788f0b71666894142c3f94f27e4ec9986893348d5730426652aa69e9592be2de2a2b1aaa0834f45556f176a28b5ace2b2514715fc54cba85ecb7afeaab222464ec4c4b7922b6a2e56c514a0aae0b9aae6894512f27a1d5412a628291a160be55d2b0b112f45c5f8a8af293a221a22bea0855a4e2d6c78872c62821bc58c3022ed6353c51541055345b50a08d61f86895b08753d9f16f2d2c485582ed4f282488c71a55aca2ae609322c5e54516e2e667c2b8b72cc5e424c8b31c558b88c756d4b4bc28a08b31c5596f5ac6f14521ca789f94131225eb896e594948b5a224c5330c10b59824c4488de56c29260a825ecab85792f29e99852c998d64c4bd9272bee583044a8b12e229e359111f4a493167c52c10e388d60715b4ada5e0d6b38b126268a4608522c22d631393444e41265ccc122c1ac530c20af1fcd152c515312ae0fa1826888548c52d2742c2945acb117953caf9230439792e65acb28952dea7ace16b514a09674cc0c14cd6528252464d5f2b253d3d033826c7b66c638930aaa8a176a7ad62aa99ac65cc559494bc524b593d1635150b45d07)
(k 10 21 0x20c3d84188f294588bf15e24c3050b2761220855a4a68de31ca995f25e83a46608e15a44bd611695346f08395b1bca688a325452aea785b95208513d2a42c2388268ada7a324c11072c54553c7d12303ea4654c9d8bca9a60aa225e10a51456c6f41c625752629c8b486f049304610bf037a9e3244d8a910724d2f1560de26c5591e4591104989b25425ea993b2565fc8992351444c5346f2443253909501314a48ae629a12a4fc25561256b48b099f5d4c68a6aa20a9a16b983592a9c8534552724bc3593127e464af913246a296e272514a8857c915bc4bd6907b2fd1117f0c11ec3049b31d1709b09257ca889108520e4448c94a27a126464a894a1e4329822aeb28750a98b6a96b486952f1e45fd1903c8e22083cab22469e852d0722e4184bd4b27627848d07272588a595927a3055b079324444578c144d4534424650464a8a0fa514912ea5a4584d109d093922428a913f2d653c938a68a0ac28ba8a28a13d4bd1315f2b6938afa6253d3909798145cb38a91454e417f2ad1749ca5ad214d28207d5cca59552d69ca26ab83446b0aa58498a465b854d492c20af9395fc850a4a8a9781fc8519c59d690ab2dd1725655c5142fea29494bd2705147945c2fe3592249d5109ca5e2a2ba82ce2c29eafe8ba8a56cab92b11749ca90b72d64ec6752f17d14a1955f173272a08b8b2a1d44e4194af90a2dc22c8f30e272a092751414d2ac64a8a2bcbe8a29512d69caea89a222222dc5cc5cd4f296504aa9632ee4c4505114e45a43789ca5e8b824569274b5923035aa62d6888a9857953444ab2b6254988b38c4afe1a24452f16b5544454145c2d252d2f34293815ea58688894bdb5068a96cf94f26291a8a8384588b93607e03f1acb32b631c9d88b4bc8985f11e025afe8b95722606748d0715222eb788b1230bc2f82cd2353c479761660b10a55ad1724e44c3f0b317c1368b8fe23c570b307f48c3c8b114a21419c830ee0d64588f18e0b34bcbb1231764e4b790e1364bc1545b1390fe2eca4852afe1f92b1168b82d612c9b45d7304d8aa31c3f9272be53c479234ec6f12327e20c2552f11623c22c4794a318918870b7aa6444a78a7a464fc94a0e33e2751705f0851fcb314b11757d1307d0532344e84794a21ca907d0de18c9f84f47d2a48b8b34bcb730533)))
(br 142
(k 10 19 0xb74f4304d15a46893116e9c8df14f49c9992f26e5245c8a124617e27a938aaa5e1824cc49c609554bd2326e0a54bd3f1be8c82b690a46242979371a237c998615371be2fc9794a2464dd27048d21554ba8ea12349cb08215234f44f51951451c9b9274ad1114d1470a116e4f56b4e4142a398213e9d89c95609ea72275732a213aaf9550873052f09d28a9f8689b22ba4cc609372724fd2144c0b744c3045ba8e54c55889a5e25e9f94f28622695a664b49392325427413d1bc8984593e4bd331269c84eb1e2d24dd471312864dcaaa420854b417e8c8b09421844bd2d1654c44bce12741562be988a14cc3d8af9764b53907b17b1bc1e4ab176132c68a10b992a29e55ac29096e0d108b5ccb4a726c89784aa8624e2664dd55272b08998a14ac0314cd5544c5744d1271641d4aa8aa92a484588fa0825fc5a5a914314d4cd911335ac8993705f13325490ac224e978b58599162ee508b499126c25499a6e2ed391391b2145255271653d14527e1b42553d28631c8987f52425a5293f28a1e4998ac8a88a54bc6f0871fc49d3d2268c86c93d12d25499827a7e27e898999391fc2729987b256979a260a2e053d5d484a5942464688df1b224e4c49c890a962eaaa8aa9275746f83691717b0fe31d4b1395643592f0a122e90a5a0f237d8508b8933444d93d364651270c14bc9092d02752124eba86d2e4a493d11327a26ca4aaa1be8c8608d91f47512d2723641629683c8b1246a585ca4e4e4898d9614ce8968b91f42ca6ca7a55485041845a5ac284d24203a52d191231945e494aaa44c1c45fc831612aaba8a5a921421e496a5e44cd10508755845ed552323e89c8a10a15e4b08ac8b1272a48410b713c3449c90e13290891a26ad8a495b0831b24847d0be22e899194f414f2c47090a264908a10d127e37c9e9272742425b8c715e279132e54512d03287d564874c4a29612aa4fc918184d1356969270d15243452f52c45c439421424bc791272968c89c8d94f415921d2d12d52c9393f27a0b713d452e41a26ca2652891896891824a962ecc10f22648b8e10d14e453d3d058a5a42a8a25e31e919532e62b69694727e5ac8bad212312352c9f927272a784fcc3aaa8b87114b2e453c9194b58521091ab222e48cc0a423129c8fe1262acdf25507)
(br 150
(br 131
(k 10 20 0x166a08908428b321c214b68ba29e589721332c4388894c44f44f4b9284274449a212225e5c88c8988b92220d158d1921c26d2706889b21c170439a21290a13314f18c124d1176429621721985c81f52f29e1729886090e344850a91c424c488b31761c45089b2c45d03e868a924f49881d471644852da35b0a152224459810821a4508df22e0b1464156588872e44447d13d3042c45d897966688608378859a2588890d61593452f1114f5752142e56d1945644f44cc851a258834424c4da2e588fa162b683882e1722c48c8a5a160fa0c11f53d112344851741c45c8662fe5b41f53d2623446b0751be17ca79311423442ac24c9d2e48708307124e29e90a622624845f0fa11e5bcb6a320be4657f04e962ad85883e85f3053d131284224126439212745597232aca1191560c7a3222c7d112bf88f0b15245f133242ad84488f1692c40da2445f2ac244b3344508a784388f18137c3f88589e2c4a109b152328194b15b437c329121622a4579491912853111107d27a565192142bca588714268906aa82c4a123227a284978bd8e2a3889049a8e5c8a3ae61be2c43e93d0a42168c92f15b55456ca38291729e9411746c8488b6917464919491ac21c15ebc9624bca785ed19091972bcb0a25ea18344b94c40c1164530b11112e47d4f428e9191156c25eb986b262a48174adafe48ca79312922255521422e4389f962215172be51ca092953c27a5888e11753dbd29624e52d2f0b910a0e216d3452f0715d5b1092266888429114f43446b48c1b12c4710fa1624294d2eab2858812c9d2e42c42593110e105810914a4aa8a3917464604548588e250941174550548b953c3794b176296129414844f4464ad82788f0fe5083eb465b444837d6d4c44c45907f13a2bcd120c244464c15245b421c6fa325242c4b69a24847102590e4f4908b125e1a25ec8cba22a45f1141622756d0be50c1625b51724e48ca589fa4298898aaa24216e4190b46453c8ba7a1a249c908710ab16b45d1925e12f49c8ba9e0c1345230498b72aa2a4832257f09b1232c49390b0ba4855b1171be50824c9d21622c5081bc9d2dc3684998e1165592105d2a4b9195450c128e2844191907d42c51c8b2661422e4b719117242d170a10852e4488710b922429699a3226652cd103286f26c5d84796e13628a428f62781bcb92922bc4d837a2e22cc74bc0e2a786514116b5fca38bf87f42c34459a46a58c0b8e061246a589ca62296448a592325245d672b2252aaa922225241954b26213328e37896c883287d0498fa2fa7a3580dea394b5bcaf867d1116652c5d89b21697885a5237ca78508688e2122598599721262cd5715717d230c2ac60be9994724653c2144590b1fc0f6bd88309622c8589e1bc246a485247f0de389368b90e52853c912e25ac5892122e29e634a38ad97b48c2ea91a52272458b192942c24637853d295042250b49d490a7969142484484612ca4fd1711742c0de6091748d5509797b18128244a2e25e25e608ac95e56cb3a460c11492151729648d9114753c1852914f61451cb94cc2de0d693a8248458842c918611accf98214b48cca8fa25ec482ed412de22d6b1452b2998b792345c4bc8b85a5a148cb890a22e9c8d94f46f83f90b1272465787b057a8e4a43f8872ec27458a2e22c45c2150b11652c3f9291b24989790b22e48cab34495)
(k 10 23 0x5a49e93b28a2aea5897a8e12f2dc9d89f4cc21d2b0c14fd190b728e4ed2702fd474644ed2f5344649396b25e62c49d492be4cc2928c8b92ca9485f88ca4295a865d49c8df2222c61632ac6890a20cb98344851c22842be2e922b5842a6610a5d810a52a3253c9b8e210a4f41fcb783ea7a284a516b4bc14a3d97e2624f5654e4232524b993911954c99a5e484284bf15514a214a29334f57f0851211bc979372d64ac25642ab22565fa9a09baa617617c8724e5253d13d4ac9b94f1b4af9452662745984e8a50a50fa2794520c18e419420a5614710a794513d49042a762a61f8bb3452f07f1554bc21d3714f4ad4d16528a0834652f48420c3e8aa8428548ca9e8714bc9c9492c4c10850978529829e92b2622c4d10c12842569c9122625254d5d416f554b918b08501fd59214a52e42e58509dab26140fabdaaabf8548915b44ed7502c8d11212e57f2da2ec39a8a13650a7a1723885b83d9061521ecb90b109994a438e21556444f55f13e20c854c430a4282153b0a54cd2f1671064f55506890a4ac99842871106528b727c27c27c5f106a285c84f8b92de9e820c85564958fe27614a3897e8c868842abe14a28a4f86396f55559042ac6565910ac8b7a769e84f8a55ac7f05d13e27627c871625bd672422be5ac5cd3b2a6978294710f65fa6e88a2e0fa5b43880be9783ea2e9e82fa62262448a09332842662953115b2fca287d1424bc7102ac9890a2a4a392b57c4f4af17e266979272e40e2a38c896755c9394550d1114752427a889821572824cd111175d52148c1391a2428a113d28e554b98bb29a488b98a486887ea693d13951cc10999394f42661f9824ed2f1b28b88f117484ab8df2864a81742f8c4a928c893a7a2544647109e9a2225750c74e424e428aaaba0d14f4515892c610a555194bc25668aea0a52965b53d5049889e9492625bc4f4d12ba0af49c9890a27a58d2f296505392dc2c64dc21c5fa624acb75341fc2ce9794b4f40fa45d2f2de4acb714d25e8c8508ab9392fe529a209c87d4f48c94a0fe5091e0fe2a44656f22c1164789b8fa1163f98e19528a5d52f2de4ac8c9661161412545096623c68abe60858d3d12f0b15b49daba49c31c42a6e2eaa0842a560bf22d3109e94a13b2cc49812c932bc4f48f15b26e4f8498b627a3f90a12f294c11b268a221562fc68c224bf1426446356710a9592925e2ae9094b37d0b))
(br 82
(k 8 17 0xc4a522be5d45452b12b51457d954c42be959722765043092b2a2889072864dc4a81074a51736444c8ba56282988b91424bc859232320d142ca38ad91948cb09171072dea18ab857a0e98866d6720e42d2f0b723245c9b93138420e3254510a5d4b48a92a236445cc153c1823d8379a222e918b6a621428983c8ca22e2443c92a161256609230a12c28b8d11f41f42555f41d3949d3d03ea2e44c9588b897a4e27a83a7222e919412329f844cd95540504a91823852f12f5451928a5d4b088ba86244ae8ab0bb1524385945d2dc709230c14bd192ae634baa0e2261574bc9f1564c4b295f2ee54caf9424bc1f57312a2e6b78488d61566893113e8b8524b74ac1368b92f11e18241c7d12a4c5234e430424a3227c465910a2a323c90a1842157515d544164bb0a12444dc2a23e855a5eb99070790fa91a7222e44c5b847a462bc0964293e0ca9c95288a7a4a533)
(br 162
(k 10 24 0x1421424ad3110a4448382994b2b65b409a93863a264588888b24e9b8a79952f245c9ba420859174e417e9ca4e4bc44d071e42264793725e6093212211645d2704794f4cc49c8b93141d391270fe2ec9911708391122e4c94b1e453c899174e423c5d03fa72188888b724441c9d48445c4444392323c26299a0e0ba909522284855b18724e85893afe2725ad6d10b14c9b8b7a26161484838b38b14e517083a4211e3391622e4e445cbf4443049392309f44415288a5e50c478b291741c98a662a82164c8c12844297109b26e2d64dcaf9174cc6cac2097a4e2dca10a22146c8d09c1244d488a2f24e42e8208af27e142bca0e12421622654d5d55c8b9431232f2142b2a0e1235753915448c8b850aaa22e142839551e46493753d2121653c9d9795eca5a0e13291883a864e52112345c48c9d90b2d69b890a56272164bc94349c53d2f08ba26998ca22e2c2908af9214e4aa8b5ae62aaae85ad3751c44d5715542c838afa5e18f574c99173522fd234447d0949132462428896e156554a78af2149f891a0e1312528390b276938399314bcb94f44a4958e22224ac444852241174cc4cd3124e23c608978a49272da44c9b95528e0a26ca2e9c8898d94a450c6092f1c34449fa469e9070ca68809f42c5bc552225ac68aae50d3d1270949589390a0bb24e51cb589395e9e96f41c20e90a2e22641c959232769f88991724e4fc4843f93f41cb788a16b16541c5788f2864fc13a839562dc22e4fa6e49d3d13d4eca384ddc348d3346408545c45c8985f8c14443383e91e1945ca4207d0bb24e23ca12961e52117b4cd0725e9e8bda92050a2e1bc4584911e9ea521c418223d3d344a088913d12715648c6894122e8391103053d41c13e8ba2249c64888a4627e8985fd3d4eca3a6622e85a323a82ec58450d272be5bca598223c6c9130d924621656c2424c976274b793f2963654f41cb58a796b085a425b8d155c41c708914bc429334f445c29293845a6e4aca589ba2622eaab122d2949471b222e9084bd3d24eb98898a3a2e9185254f13d5b4b096b25648c899372aa85a7250495)
(k 10 27 0x28285aca4ec2ad3326e4bc4a52b27212141d952924c48886092113341c85890972113127093aeac79572a651ca5a0e20e8ba424bc22e5d8a78979070b142c89aea9396f0a7a4241d4b1210b0b2a8ba7e2969998209149c2d2b68995cc1495cd330f644c4789912f2be85907246ca8b4a8e1172a6b99232264cca39574853913b28e2424e51713e6c92a4c48c81828cad20c72662ee9b90745c1569991744c4cd232169c8464999823a88595722e2162eca389fa96838479271ec32a60aea14d1f48b86f1725b85b82dd17262a689894b41c5d14f22645c8384fa324c441cb90b71a541c951224c85b49510722e264a10a12e498ac210728e4c4a12c29ca421070294e4953656508b8a9485114f40ea2ca9493926256507090890942838d12164bc0fa1422443e83aa42838551742c45093213327e508838fa344c11330ea51c9b93f252b5856c8b885a6eca82c8a11f4aca7218241d4359423c3d96d133305114f44654d0988b72320a14e47d4f4a8941162224488e10aa304388222195214f5751310ea5b48c9950aa5c94d29222aba0b2a4e25e5a4af816e8bb2a1f4ae8af97549c9885baca99a720a4a4e9c91348c4e44cc9541c49ca690746412a9c8989a22e50b13713944cd94f420e5c8d9444850d120e4bc0654c425e98a7241c4a9be3645493742ca593f2524648991724628628e50c9527e4bc6d52b0dca16989372222e60fa654bc89ca2ec6830aae444ae854a2e53c20e364292b6d48a990b29ab18548d95047d0290040faca917191082a78f22444442264457721627e91883a9e16e8bb2a22e29e8388b11ed49422a84a8b738442ca7a629e85f8534889170b742c3387b1553d0bf0d4b9151089917085aae41c9b85ba2e106a78fa25470b2a21645c42d4d2864444ab521525c85caea14d44c5ca629e8ca15d0899822aa7a27a5c9a32da8c8988950a10551622260fa4c8832841f441139245950a1141445a90552ea5e4a19172724a85b9c229e988ab848a225ca7a27a0fa83a3226297845c22e53ca91721cca58951553d083a7a3283e9b2a688a28e20e4bca086742ccf91126e4ac8c9122864dc9582550711e0fa608aea321945d4e14f407d256608838f623d3d284978b91d5210ab0aca462728b83c9212b22e513090a26a8890a3222e1768c98232a1174e49094f2325b92319d41c7095917254a7a9984c4ac9be52c8c8c12723648991724626e2b28b95128e4c4918b913d2fe2ae89a32224a489ea9a9990aaa85c845c6886888889cab691931182195156274988b21945488897227260a265a41f5074cc858898478d129244c344794e483a4e9e8888e22241332442ad7b24627d3d13d13d4c4588e11333044487127448c41c5749f2465a45c9274cca9091a4ea58aea9a093a5e41cb5a7a55ca695d5f5192141891394c5112b24dcdf2964a49191922e44c48c16e9e92320e8c889a9a4a53307d3643aaaa0ca2d20d14e48513a22e5645c9314cc4c4428a914330418232a724a4a58998eaae8989b29e83653d5356510b22648c8b81822de99a2e16d5a50b4f445d070b99374f54d2c2554322329b248d3925585))))))))
(br 134
(br 112
(k 8 20 0x2fc12a858295650a54ec930a545c97933304304bb049c51232194a09822bca293a10b1629394515e8389382f2418a34cc2d8a483fa663b98214907755c57a4e52d511195742bcab88b93aa281f49290a12a548b391749c49d492944996e24e12611e2fd3b22e4bc4d893946608af0af22e5d91a24e18f14a24e92a764bc5857d2d654cab9822bc5d89f4fc49411e4bc6d0b2224c48a90b12ec4ac0e258822912428488710921fc2fc438da1312c4595252144d06d16cb72941363282595228c4983092722e2a40a718c45a5e4f44bd171762da5e3196252c26cbb0bb2fc18c271730c41643b0611fc056938611b423c8b1412a44d2945ac25e49c5d89a52c51897294244b71142c431a5a52f27655cb28a796252951214c11530554b121428a5b8e2979751766883d86f12f2c49a88713e23c5785884f94a0a9294c12dc2c4d12752d041c29299a4a18955d2b2dc5f92a27d09)
(br 104
(k 10 23 0x1270deaf8a592b4bc9f9551712aa20ea28de25c53c9314655c9f83023593b45c4f50b4bc854b4096998931e410aa2aa258855c83a460928de589268484992221648c8991127c25cbb08884da4a968b30934249a956468af08484f2224bcb12ca1549a93922a2444291224a14613145c859350fa4e52d0af06512510e28c7708a9684390b215070b593528c5ac91a4a9996210a53896848d65266928a308524642c9f10b55c49c8b8999469d8378df2ac45c5b15e598195515072721ec54d4d2765892b12b1310fa41c5587f4b44f91545c2c50b1224989180ee89956156969461745388f32448c8b8968af0f648c97a0e1be439764e842855caa9252524893510710e45d4511320e8488b99208514e25e499620a3214870aa4a44f8ab08ba7a1c492851aa24a4914b48d057c64a5a46939444b28af22a5b84b48d3041849c85444ec8d2aa4654514541c0a5392144bc3188b12e23c838a322652cab89d89da2e4ac8394f11e25c9190e22645c8896e608469230ea2bc8b88f08f16c55843a0e4e892859a8a1234ec8891a13a8c88896e1562dd5113b19455c52c932762ba2524696510a4d45d09328c89830a22061444653042744f48b9295a448a7212664a4e2a61064e45ad6713b272266b59462ad730b31540b32156b1ac272a98c13225b49596e2a60e22aa598b71822ad7f12720c5956d4445aca713d085445310ac85ba5e4ac6b0aa4c52506b15e10e10e6082d86b18c2dcab4bc4bc57caca969289992f27a888578ad8ae86b4945751112e4289d2c52303587b13eab829c9d94b26a2e8539250710d66098e0c64a44f4bc0fe498b998e27c31c4f21c31d1713d32423cab04ed114bc21d4b27a5982bc6b2625643f91710e214b7057d111254bc21c6b26245c8513a22e5b962858a7810a5990e10e9184e92316655a96156b585b9462668b84990b16e1842148913a22c648a314f2525985995f52c42caf0c91222ccab4bc2144190b26627ea588b98e266598af146252ad84188592628c274872520fc7b14b25cb141d2d0c11464b49d93912d21c9f8b0a2e14622e5b8af27e49c91ace1829e89c88544c42c42c9986390b49d2d28a15e1565bb1e16e8b8a30ae94b31ca282a9469d8585171161b44283898e0be598af5cc5bc5b87d44d2f454a5)
(br 100
(k 10 23 0x50488816225c9108a1522aa4a0b141c519751521c4478ea1b42c454a6a9688b92d24e1d40ea52c9faaa0b72c4889334949112d1b55d093a220fa24c478a32a4a08478e21522a8194b70e21d424ca32454503e83aa8a5a4a4a4a3c81ec5884396e9184fa2628a8b8a34244ec4d4598c20fa96855c222938caa29351490930ee96911494b10654f407d495232921c42dd1303f2c41469d92d2921c5174cc2ba2769694b27e4242454906a588939091949e89a6088b84ec4f9461ec49a5e12f3048f16e11629c9aa921462dc26c45cb30ca60a4a8a85b8a90b7224248750c0a923c86d09c8c109c9828ba662dc8396916c18227a3f8974ec5489f0f62ac1a5250ab054a82349461465ba2a12529a9daca1134ec24a53c6949ca288b55c8480da8a95649c9d9071621622dcc12121825480a948cb7424424c127e2669c899a0e42c2dc6fc47abe9388b55c770b70a742c304a91091528387f10b10b4bd1512522a9f82c50b14e50484a7228c182b99151492dc8490745c930b1083882548504519520b12a4b704a3885c4518e21625b8da16e152588a222e2969784ecb3a2e4ac51442d81605450fc8aa2e97854aaec4855d8949c24c130b71dc5ac4941fcb30fd2304d93b10b0a5175cc16c1fc871ac18c9704f571272208590a0aae8496d2922684bc870a094f1f55f14f2be8491741cc11251545c45b85b16212e398a314e276608978c110e27c5b89a13e2dc7722e154914b49502c895276348ab90b2461468b93b0b75bc0fc8f1dc66c8b8751561821522929196e49424a918a35947713905b304479272469d8558b78ee83a66060a2e1ec479252544586f14d24a45cb120e2ac0ee8b88f28c930348a911728cc10519824983490222e5582728b959126495490a25ba2a04524a5748a98248c5489f1561ec4784955309289f14c9f92f1252ae2247d15d29c8ba465b8928608ab96ebc8a3352464449314ac16e2ac5884d946979312ae9384a9154e402694e4a9821222e85ba822a4988af8d61ec558418950ea58a161822724944a8fa0c2ac8551252442c47508f0b298a0e9693a09c84195238a220d22a6152a29490de1fc224514b38b12be3893127a9ca228b854a4a146ab8a291e05b2222de515491528b9824aca78ab94b29e49427a54a5e9188b8979522ac4453941c34a9792531a574a2825e60a2e494930a941c4d457499897a7660867c5f0de09b4bca90f622e6088f51511117173216498378388c22be4488f4442be85a769ca4e24e24c45c919570f64e418c3d9829d849a0e9f8a084949330424ca30a30c111728d251a418e0935aca30c123c85a7697a2a2de54c0be598449560e254946146998cfa2a16317329e9da5e22c959821492fe67cc10c144498a7a04d90e60821cc11569789893b16249ca2a22156ac8c49112629ea4615614e0de9d89313d18cc10a091e3d89788f2b29293112f12f4ecb389713b49c5589e89e8884f88894e494b142c2cc444988911332ba1847112a4f4a90fe11e368929620c24e84889d12f2c47b0a590e2aca306312f21c859822c626c9190b27a15d26cc145d074b4a5)
(br 91
(k 9 19 0xaf83d897aba969270a6a4e29e5552d4ac4fc13ab08bb2fe2f69f96b5949c92f25a99849c9694a88828d095cc1f42688493304cc296247d67d252124a46b4b4950514852c43f8775242124a91e2922baab9222ae424229261622fc4787f1271ec4954913325a2a48a9272cc4249359421424c2ec1f48507e2d927624a70ab8fa1442bea783595d29eaba5a29e0fd1503f22a9f849839abe1ed2712d26649d1727449d110850de1f4889270fe2f64fc7b1112ec53d2b053d6755c2ce96a5e14e888b617b4b5152952312504aa6648d5722e24e24e95a222ae45d3f12713f55c49d111a449ca5a7203d8a91dd5722e849150afa4a11157cb592f4cc1ed170bb4fc9c9150a74242545389d524850a4a961ecad8bb5cd13021c428a548d5f146968931ac9c84a80952cd5f48c9496f4b56b0534fc8b83b93f2eca983f88b8770a65d86917b04b2462ec8752c88a6628a17657c2ecaf92a274510c64a52709d14a2d84bc998fa25e9f9290a325e9289fa722461d94b24eada0e29a09d12252c9302456922642a9a5cc274524b2a9a2946949c25eb487f2325049c85b0bf0fe49a2e292439111be2ce54c5144790e06c134a296d0b437c8b8a222e1f84bd172a6e580fc6f90e49caeb7214e37da712516b13ab69271622a65151709e945624a75c52d12709794e968df4a50b)
(k 10 21 0x2de55c2be2f8ae96f49448d0703ea464cc83aae9689d891a660b8ac6359532665749d92b51489888896911514408851268b81f49352d2f06508321445d250135492a29697325655d451234ec85a9e08545c1ec49935494839134fc45c9688bb1e2e69d97d14524c898428a29264444442fc934940f65f92e8585f84b8851223793348c4cd3549c10e25221cbf06f52427a4645d09099a2e1510945394922e0971bc3d9221b45554527e2769c90a14f2150910912b24e4e49fa8a498858859234bc9f85fa12ab89786253b2e68b8b62be09757d0707e1ec41c12692a4e85857d0b0b30fca793304d17624d07252978858918a2a5e428a7836a0e5149321c4bc92a761455acbd92512f33e2ec25e378bf27e29e49849a4aa2897ae627e4e57b2661f8912468ba5a4a8246638f620c4b8a69264643b824683abe24a9d8388450fa8588589297643a5a2be28a8c82552f0b58bb27e29e499075143f2465752d12d5cc4b44b525244464b9a3a2049ca2e0a4a2e25e918de4fc2fa664e89389682d0851264383f15b444af8998c64fc26c49a4e97818c18c8721426c93037a4e9d89da7e2ce2669794512f4f51114f2fc2fc24a5f93d4ec49c8392f1bc2c45249297e20e9e8b38e21261ac1ecbb4bc6302a4a492611e42aae33e4ccb6a5e14e88827a0e4388393308729ca593d4a52d0851262662da929274b494831d4b4ed1548c24a4bc53a765ac44431c2da769989da4649d130c70a4957222438478cf8de1fc930ababa5384397e2de4ba5a31a5eca2a9e25e8385fb0637c4bcab8928f611e6389349c29e9388b1be27a0da978df29650445a5a25a49c1b0950931be9690e01217e968791a41169689688b29c654a42922c855ca72a614e58a5a2de9a821d2d4f449c57453aae54c9a8fa12641cabaa212d4f4899512a64d48b096a762225a45ad2d57d4512f13b55d411272fc24d4f0afae69395b2ee60ca984b47d4ed5d12f504b592515f53c53d2b12944d390bf25e59c63832a4e8a8df18d0b1110a4a5e28d9f2722ca4448110b2564988984bc9b44429d0b12f24c51aba4ec42c1465fa762ba31c429694bc26cb48a34e44eca8965445730870e226c4a8a316b081146bf82586cd6f27e2d9454bc5cc694ec4f56504da922ed07083058906134464a74bc8984ad5f25e2f8428a48c22ec518fe88a66051ae64984bc810a3574a79512465253b13b10a9284993b10ab2a2a25e68cbf85ad2f29c2d89fb222fc52458cb59555fc928aaa762a6524519a1051a7649c42d532925889daa217b495156444bc85b3e2769e89192553d5d02da5e4a858d2f26653c292a7b4e2ba4e53b33a10b58d930555192929789da7a53ca899b2f667d7f03e8bf24ebfa22222b59075cd2d45ca5)))))
(br 138
(br 112
(k 0 0 0x0)
(br 108
(k 6 13 0x18223a50c5b93704aa8623a50d3d45c44c3054315231c8f0b71494f54f27e2821f5172162dcc13020ba688898da9289b84dc9593b57d3d444a5)
(br 100
(k 10 22 0x2d205f2244fcb90930772acd128c538a90b91512143296e16e27a3452f2842145d09310e60850c479424642853d17225a97897a4a13d214d148c28c1e4b718225e9183d8ba93824a51a7e13f534b718224a93809e508b911e5189f18e29c5481eca13045b9254bd13096a3215f1952513928468812642a4a5ca16182125624a194e24a28a29cc153c10253a6612d2caa7a1212510a5b9373442dc214494a3344a095124225a1c589156474d12824845b4814e44b49b84f52d49491b1e1461755254d6042ac2acb750c2dc10a5ba5622ca10ab13eb98345254ec2925352b14950c5249b9362e623a9da7a12b0fd2507f22cc145c2861455553b24a2e44ed512423458914227a4084dcab2463044584594222e958aa0d158c918d627a2ac9b8b929eb9a5e0a74bc2dc9da2e2d29593724a28d2708f0849492a2429392dc28d2f090a7e5ac9192f49429c5b98214630429cb721250a260a293b4bcb58a08d12122e52d4f45952b1694dc2754902d8855a42be968fe2d29d860a8a11e908a7aca928968b71b50b254888564a8a5e2b2b985512e11e5096529209da9e594a487f13a92810e63a9e18e9798211e0b8a4a38a9e2245090a14f26e929a21334bd671254e42669788713d26e2e5670fe88a4614f09f34453a46284a086398225e25e96a664e456d111234dd5f00fea79823449e91149497a561732665052f13e5184f4ab12325624cc11a228c296609450a944c3053d1464bd254fc0ea24655a5e9384ed2f06d12f0979723585589e1c44bca111212f2e5252143ca22292ac826650c85344538ba2541a44ec8724e0be498b99814fc17cc709c89793f50c5f2664ac570b912f2ac9289e10a272438931fc1a2444b59664f94614e1bc1e434936142458a30a31644f4650554ac5748892d49452411a92aba154b98e260a2e042ad210aa4a4a544c094114225e0e22553b2922848c9822be29e525255ac25a3192f4e449c978a11512143c89d2ac18e4ec1d56f08b2ac95a5e282938928f288863860a4a1ad1742ca5)
(br 104
(k 9 21 0x1814bd232ac37d0b24e2148b8a3254498c7166304214524558772c22660fe958d624c2eca12ca24a1ad9f07b176a184f53326e50c3f09ca7a4741ac9c8a112f50c929496044f49392f2964cd2d08eb3eb2a461172844281f5174ac5d54926e60ca58a6a5e1464ad2712b2465353d12f2bc8113709e91d45c93935524c78b39751174e4928b4a9ab286562425e3e91d18f23a57cb295e4942242bca15349e89f8af2723b8af8bcb3614d1443d8791f46052f27a42857c9f89f3362254d272a4a2609b8269025bd49424358849651541b4691720fe29e5bd2b0ee4bcaf1391823e8174b697d5c4224bd87d2ac9496563c4dc49d9f1274bd2d42c952dc45c918518870f645cc71263045c93a16613d554a494325e428b5832a869691112d2e49f9394ec2d86b13617227d2b28c4f4a714310a4bc9693d2661024b44f51125e6d52b2dc24c9693a0b624c4e8978da558bd899a220b927e51a766384e8b185ad2f67d2d1434f49da4a1491261ec9394f4f425497a762cabe84089e8aa4ed1d1334b44ec28c63a8627699ae66084f45b89688c92d4f49f89da2e42a4a10e9c8a5ace16e4a8478638a1a7aa7863a7e08f5ed6708f4ccc104b44fa2e9ea2212b444558a28af07d2acb70852564445591e2741366389393f6049698233625a3ea6697a4624a14228c5c9254bc4f8ab1252bc2ca3e96e8984989b89693b1fc4dc9324e2f6a784b45329cc10c723c4f843a222bc14e27a6088522205d4dd3b12515b175270c144cc74bc5584584ec4ecc7494a790a5988884946d06f4bc0b643b2a4f4c1ad20dc4f44904f9115a59f1825ec53c7f06092a4bd1715d4a4b742ca5)
(k 10 26 0x7b22e42c2924ea7a4aca12aa0ee2d68b93308722e4292f25649c2a50b49440891a322661f492a2627212f48ca1a5a5c4c186fa760fe28cbd88b25637d110498fa2fc97a465649992b2c627a9b89993f53c51a5a1232da96b0214b48c57491a6e17e9f9330634ac978551469d89d83583e90e9693d1462c8a7843a764bc5745752d42c21d2b14632826c99a4616d48d37445250aca4652c51896a7ea482a43ea7e6acce98f09793310a5ac918fa9ea2624a24ca493b29e48ca1911049a7aa29331469385152f2762164bc4594b26613b18d1324e9b831a5650c58459042d2f276444939334dc2aa9794948ca783e92f17ea198e2222465241952d06149c2dc9ba6627e89aba0c64cc6391325c1fc6f9331541be85885a5e2166393f24eb9844c8724e4ac499169e94217e58c979492c24cc2764fc978bf92728618e468e22f6a289d89328c515110c70bf1364392f13b22251879194146514bc8e24445949428a9296b14655488a9204bd37292c0942b0aba26e29e5249698eb9897a5607d4449184bc9b0538ba21c3d8bf0be6389d943266bd82d94624e0de4ed330fd731735244b432a4a0b624a1b35c4a09514eca19611f44dca11790c70292a5914441f44dd3b01d4449294e0f2a4aba9e84448d31a4f4584b585d92b18c20d2f087164a1154106888638be17e268a72051705846142c9e93f0bf17f32a9f93d48c18131ca131e274b989da2628d2f09b25e4ed271374b5192942f29593d2965b49794324e246cf82a98911a29e07e1552314493a92041a2e4ac5528425a9292f1ac4fc1e448d5562445d250d62fea7851a6e49d650a0a9221267ca11496241fd2d42c10a10a918775242daa4a161f48119f1335249292f2728981ed2326642c97845d3d26e27697891a562928596105b523216cfa4a1521649d9495945b24e05567c4dc45d431174f5231435cc9d92f13725e858a78b6a4642c3593b25e9285192349c9312544c266b982aa2e1175cc3f0fe48c4bc8b94327a48db51174ac48c971610634cd2708b8fe0521545b42ca1294950348510f629a1425253f25e2bd1307721c11aa4842a5a5045092145c9d02cd4319f1025092525e9189191227e1250de6092948c84891a4eb28428594855ac48d2d1412cabd8959428b82be5054d0deb28a08812429195e4a80da18424a30a4610aa492d22e5b9211421ec24ab285b85f45ca31be4a9112ac10e1092bcab07f1022748514e23494812b5956110a2563592a2ad172dc8892612f13b25e9594937c2ca5d437d490da4e84eb1213a578aa90215e28237861095a9a44d6531e156978df2545044ea5a5b86f860860b3e4b42758136a1c45a5412425b8309496241ec974940854ad5f28a4849d9354450b050d2f2924292b0ab1021c4a094612627ea492f07f2856111d2d621445899a7a27a5d850a5e25e4f53b0a127628d2b25a60818e968b5a7633eb2982505251331432660da9e9252569782f82dc6f5bc1ecc707e13c4cc4492b18e11d2f21c031574408188da59c3590e594448fe26e4bc15d4325657cb288928c1823f83f98e1265197e888928929330408f60b71fc8545d110874bc9f85ac12d5ed171174cd5f444a789992d4bc6b12f2544f41fc204a2a9e31d4302f5ac51463821d592d64ed1717e928998d62862765fa6e12e12a12ab08fe2da2749d8b72fc53a7e13d4dc5fa2214b31d2f3052315f09da7a9780be5f82f88b4bc5086f45c5b85190a26628c9550c50491a2233e92a4e0c727e2243f92326e1bd3b13b0de5ac5fa9259513021c7f03898e979270970fe5fa2253c44c5f89712514f17e4b53712545c7b06f29e2fc2b0438fe2fc93a2208748c5048bb2229c4194f4bcc114108753c93850a2e1414b488a5e1529496e28a0aa25d3d1025f466d2926a5cc929be8594a5c89f)))))
(br 142
(k 10 24 0x4a925085594b925a24c578b3125119574908b28a7845ae6524932d657c5ad2f15e32416cb72e41211f456ca593f07b4bc5da9e22cb91569682c2909271f4a109293b2645190725a4cc24e3d96e1560ab49ca326629c968b9064d2d54c4b499956262bd8bd8b6494b715341cc945c0439723e89941c9c9251654cd2302be51a724bd1724a37c25e8c84994693848cab0791dc4b4978af2cc638b91260962461b4ab176194af8952921254514645d2d07b2eabd896a72146264c72c42ac50c9192f1ec47992272324a141c4b49f34449c24e50d175146892f1be52c9f8325174b490a5605ba5e8b8af29a12611693a0e16e50d2d0af20e6884c9172ec4f4989211a29c8978b74cce10b711732416e9292f047a762725183e96e484c93020c94bca10ab0b64944c9a202ad2f272519a22ec478b72bd332928981f4688f613d2dd5f11e52c2f29e8514d12265253917e29c5b85ba624c82b29383da7e1924f849a9e0dea99172c457c5b9172fa598a7262929b24e824a8b9131070f6c8849c3da2e8c84645a52510a4bd2726a48c8392612525644c99ad224e8383d2542e445c4cd251072e489ad20f41ec4ec9192b11e498df13b4cd1909791346424ca33449905105ca6a0df514999354644d4d1049a4e45c6ca4a4cafa042a3226c3ea2e968a106f12f344498a12261c48d0b117206c8963e923494a483792a1328c8d10b924c0852d0b92345090e0438fa44ca110753c44d330de0b64ac50827a3796221c9b11614263a2e14545ca30a4a2e2be6c93349411e4389e86ca4a20434a2e48ca73242c49e89e92f4649093320e708969491422346042328b88ba0e968a2a4e44c6c90a5b42265c899942465351170a11f45514926e2569e85da4e07e21d0713344c5a4e12542568c8df0c936446933494b7274c1026e889271274bc9f82e49d96549d171be42a8a1844c48ba7214937c508b13021543093941c0de5c88b23204bd5d2e428498a9e18e58a0e428a71be4cc2b2ae81fcb9266919551424dc8ca224ac0a34645094f214839312724ad174b444424e8ba723c88385851725a25a4bc83821517126b08e214b4b5312e420e5589d97291805d90a5c92d45c9ca4e0b94b48ba0e0a32e5332c44093a09d1454bcb912f4e44e44bc8b89d84b27c5b90a588af44c2c49e9370c1a5e8c8929431465cc284378b58bb4bd330a32ca27a9994517e53d3b051a66348584bf2a64bca785fa866ac9345c5ac49c91a3216b45d2f4fc1324cd2752c0a145d3324a9c8df0c885d464a48bb29649cad96d29e37c9c9112869685ec95096aba4649e8fa2ec26d8707d5ac52c2ba5c8949264652d22c136638a32642dc49a4a12554c4952f2be51d3f0a125a495391be45d0709695f17e1fd1711e5ac9794b1be4fc888af8a325a99a562222d25ccaa94b12e2ecafa7651c4793f14b2dd133041264c88f0de4ec10e4bc4bc6312f1264e8b59230af4bcab15b4a5074b495824d1912727241d2d0fe2851711713a4e4888994cc4bc5b95b12f24e49846aa645c4b4a5a321424b53b25612d52c9e9392764fd2308712d48d1109fa2e4ec88a66608ad91726e51c9f8ab13e2dc27caf44cd11392562722760c113e42a2e2642cd072842aa60aa29e8839394c45e51115912744430513262928a38a11661425b86552c0f629c870b489d8ca52d250608854954f1bc1263e8b74fc22e5b9111364e49f29213e509312c44944e49291108f13e508508f29e8509255a42dc92a96116988588b71945909fa2645c2e88f27622c51c9b1132966384793f24c45ca70872cc358498b72c4d1364a5)
(br 96
(k 10 25 0x45c22e97826c7d1e4c70c751425c911620f627a4784ac6d5956925e28ca0a2e27608e0f2b2a1653cc704698e27a595691462d29d94b1c2ba89790b41c20ea7a8a12f53d5715722e2765f92f20e8c9260fa25e23a2617e14945d7d09da165956d04744c69079232146136594b10b169cd6851b3a2147d07d1844dc3e913292504a289a2351106916b14f48caf821c8f27ea3823a26246978574b78e129eac83b12f44ca1a920c69d90a16e51c4f5230bb15948d2f24e25e48cb7a0e88a6627a55c57c0c924c7d0d28b95704998e4ec31d571221a50b49c21c93a269c8df18f0bf13d4cc5659316d55c2e4428bb5152329e4fc143574c70fe54cb78df29e4fc97a764dc2322324988751d2b14731e93827ee49812465eca932629e959270c7091a7a64c9796f2c64ec8713b04f5ec29ebdade0f66385d9225889d8308911ec244bb023ac6bc97e27e24caf8bf2221fca3574106cf83898e04987e53d9f13f12267c6397e588cf8bf26eac82159f27e49d3d07d1060fa538bf10a22c4f03f0f60bb4fcbf25414c5f92333e43829d6b2f628a5d92314f4ad9304f14e21c16316c7b1524fc93b3e24e2fca7a8a5b86393f12651a8e8b8a3891a7652ca18bfa665bc9f8df0bf4aca793724e4b82fd3b25e2922fe9787f2de2a69ba2e10e4781f4b10873724783787509524c31cb790e2f21946d12720c49d492fc2fc4b0654bc6fa8e65432a438458c72ba97832a8e3582c43fade0611eca38532d65f8df25c03e8d663a7a6045054b24656458891b4e4bc15b16ca084d5948897e12a25c9394e11e4ec2d9470fe52c4ad571372feaea722ae1393026396f51c2142686f0d22fc9713d292cf8a3a962aeacaf6af85884786d12e5f87f2ae70a1609b22e4395f2d60ec9f8c70c624c4bcaf9172d618e85849a96ae84d92a25e5881363790e4fc5648f08516242c45c47a7a11e5b89e126a5816c5d89e23c23cb725434e18ca290e4fd2f12f28d47057d4721c2ec4a93f18c970871262be0ea9387f42c5ad2f05babe21c85a960478c6bd89b48c6b41d2d03113f44c9393707927e2d64796e16ea9823d0724c2b2938de27e1762555f2ba1f5170bb2761163d88b926a78378930be2dc53c4383e92a47a166ca4a284a5)
(br 74
(k 7 23 0xa124a2165584bc449564244f8932bc9f9432764dc99821667c245174b44b53907108f1074b4a91461e4c913b44c5d84c89111e344d9494a505494a598bf04516e4c86b2dcaf084abe55a560eea5855a7628a0ba9e8894bc5292526e15e494468a541c9381fcb714a4bca78344a54952d25225a919171263248997215e364b10933842e49d)
(br 70
(k 9 30 0x9592f10b091a2227c4bc25c36aaa12c8584d0e228c4c57111720c852c44880c21350b085a7a8b83d8312c49990a28cb315631a09e90a1b43895925e8b83d8a32c56f171156ae94b2dc11e28c184b12145583912231c122a589a83a5a0c88ba28c644b115653d2d49c0590c20fe0be4889a2c52d1364fc8526623c0309a21462c448d1709a598394b445d3f0b142c53d27214713242224ecd144c0b6146638b71b4649131943c8479520b64b47d2952512b4242bc839c20bf2762c62c6a89454f52b12d12b17439a5e28a448a8a9e52c5a49ea5241c058a0e45c2c50b2142460b2b484915f2462465ed170714bcb12144f4aca9e22e2c43916f21612e092bda2249c1742ed2324e0a72151716e5894f0b10e4348da3845044f420cb112609e8b8ab1245ec10ad89621c4689310c5074b49494a2452502bc2249e9322aaafa5617ea492d15652d0b0b7494a1937424898949525c81720854ccd114f13d1a2184388a317e4bc2e5a708527c488a90d13252d16e8b94a0429728b8d148c4cd5715e9285b89383881c4852c4308914b45594a2844481722cc558b14b49394d494d142c07110e504488b12e42685c9260b906d2c4cc8ab322534989411225a52d17668877494b98af112285071c24e8d9)
(br 154
(k 7 20 0x2649782ad2b1572a25a53d2b2494850990a106d2d25cc992b24296e0faa5a162564e8050aaa27c852822acb74ac4e92534407d41c9d899a262d28882146f11e9390728624c9d344444d94942c468aaa2bea48648d14c424668911464448a10328a137c296509434a48891924644c54846489a4a2a4a4911142544a2a66152939725285f9074b42a4e1)
(br 62
(k 8 24 0x484276242a38b3a5e53cb913a2da0d60312ac870afb764c85549924a204908ba5c8bf4ac83a1624c4f80de2c44e9412f2214b71321642dc1e4b10741e44ad1110413e589520de5048388f31c08f44423d272725489315d13b2ae1269384f95258851533226888ab9271848511323210a9388f2824e8478b8a0e09b2d62f297a2e27253d0711113b4653d10752c850ae9622a50b08887e42d410612752d085364c90215194b4214a920e708af05b1265fa4a042913216ab86928a2a52511315248c8595523224ea2a76384a894102151922e644a89414cc93a2215142c8b86f12e41c27a7a05d2152f0fe062368bf0a325e6c428d0717e3894b07b0d64ec9592706d45c8885b2c41ac25e1fca590a37db10e225d0b088885836872429622fca5b0216e28c838975041b48c9c292a5a5c88112b22427a85942344a5)
(k 10 32 0x17312b5544bd2d2b252c25a5589d859c6452d4aca50ab4bc8709e92e4c94b09690e948aa94b14a25c1425292d21c5d0889563584b97e12f043aaa10e96a562ce2e9592964296e28a14a9693a5ca160b951d1924201528885494b0de14c5384d8a72c44906e2694508516c10a9798e085134970fe28cac852c4d24413e58841c5891124e42da1085634b30b52d1c41e93d0b1274c911112601bc3f9064893f14e5b89b0c226e3229ea220832dd311312224c85b91323cd90c918e2cc3c8b12a44447125a3282dd2d12d0612dc1c55d0f24fc23d274645493909696e58841a0e42ce10859651226349e8b11529697e5284c4b716912625e12318c48c58d5929643927146146978ab41c64c0fc37abe53c5ed310691265f85253127ab789e8b22c6384a093b19f4f52f0bf03f31d4745c28e8b9230fe25cba88ba7a538b8854a2217e7092f20e8c81064382b24e90e2c82cb1a29d3125e12e16453a7a10a0da538888b25880c4bf5942dd4112f3850b11127aa1a5a529130708a4a9e17616c28cb105d8ba5eca798126217122e2e94f2d2588e1214444bd98126253ca08711c2c686653d0f44f4c69520b1214988214b141c21d0b0a75048c93a968df29494a8a042a461460711bc1b88b0fe2dc308e14b4214a913d1b44ec58a228b8a7891a921524644ea7a83883883a5a4ed4b14f5146f94a2ca89aba0c192d2762fd170e14bc9589794122e2a6938a9252838df26e5292314944d3f04b44f51121417454a2622616c2153125649c5b92d274348988979230ba2264bc3928a2a44c89d2144b4690393849e8b113d0a95744ca224a5072953310b2442ad092425c85b84884384293e1ec5583248542c91855a0e50c42c9313b45c9d0898898a4a2e9ca4e5f4a0899a3244427293a8a9e84e89328645c215331b42dc8898d08509d93128e428b742ca793f2c41b44e4a30b75641342a8308418a70daba962146162ac8e24280551241bc9d8e2429621fc488396451713910b48c9d842c2cdc11594ec8513b2b28888596e8b885888ada4dc1c9715744ba7a10e23c5ba962b24f5331911490da69c6115d48c2149d053d6b2c6cfa2e16329e0fc9d90a06b2151715d0c229e4294b1b4b108751d2f0214b127a858a327214f13c2dc1b56b12213e51ade1463fa2e25ca5a561171174bc5748ba764289712b28c5588b05789331c8f10b2dd27123342504b885593928cc8965031aaf96623c4b90e24c21cab19524e2e56515f28d4b14b01f93a23c638b72ca2bd9f1560cd5907b0b58b31ed1710e56c45d0b2c50714713d0b1147276ac83fa7ab7a2e09eb22b593b4bc51d4b06f14727d2b17157428e4393b1474f4ae8b49621625646308f22e35811c6b2ad0b11725e52c9ea4e25d194b414b57c21c7f11e5b89b13a1174f4b310b1ac274b12aa6c94a424d129a9281722268c8bd85a55d44427e91a32a28648d141ca18a7841d5d1921949d0f224442c478ab22241c3684e91310a48917345270b909313a3895237c28c8c941107324c898121602084b166428a32e43247117e888599220712e48895210a15d16621c48cbb20e4288b9465c8888b22bcb109790a1625494b14e4f44d0b11952d0564a4a5a1e4852da4f4838af17e17e488a9384a5242424344d949475))))))))))))
(br 100
(br 108
(k 10 26 0x8985f92106d5e5111462dc5c42da888b6a4e42d5f0ea8489a8be93e99818c9da6a16e90aba2221464448b0fa14b4d5215340a356c9d90b16e9ba2e41cc501c90a09b42c8991f0c745cc10851740c14ec2c49d12a4d86322e13e45d5f0fe2a50708b8ca5184ed131a1183524bf11f48418c4ec5fa6a608524c5b0641c17e859075d41522dcbf23e898a98a30c42fd111133163e860ada0a35d483a6231641cbaa42a0837822e4f91f61c2dcb58de5889d8c3a2e518548b744c087634a6a7656c9588b0fa0c6b69092fc60c849752d624e8992eb48425570a941c55cb728609f41c84a7e47c5acab97f1570a69d91f42d4b05baee10b4ec26c85b060ac8b82093b242c488b93b50cb6b429b83e89b0ea0fa1649d09d2544b8a30551462282147912e28c27d3f29427c6450b4241363e842a122544b82125ba9a54c4250b2264ec4fd175847108584fa6e4cd09157306c3816e8497e4ec58b2244c2764fac6888b181ec3e8a515452c8997510c27c8b0f231a1f54d104b689d5042c442cbf29626c3d9131460f644d3b09b21cc157cad13e9396629c71062144308a99274c42083889a50458433a4212a2c827c166428428f238845a4204420ac219cc88912823e8839211ec2fa9b857c7114abaa220f214e3882f8570dea585649b0e243885a42608608912be1e452c9f0ac8f23897527e274b70b744c5a45b89305b8f222cb313a5f84d87b10e274548908870de638a7127216274548c745c5f81049b2dc4dc1fd071065fc3785b97e4fc9319411741d2103c96e42d4b08b4cc24220a6e182af82dd1f5a41044f97e18245c45d6111741c8992110b22e98aea5697a0bf42c838b713b28c8b8a985f94f24e4dc3da165341e50714617a5b85143916e8b8378b717e89a620fa16e428c20a993542cad20e28ca684f8a313a5b84fa76051926a993b4dc28c5ba2e9085e8b715ab48568a313f5342b4bd13a15a5babe09d2425b9020569165f822cbf2a44289b16e29422c8494628a909750a90fa60cb188516e26c529132425e88492128a2f442895146294b1a6e8898a9285354710941c41ca397f26608708283a9e9d853c8388393e9d95117a54d6b28615a0c12f456a4a21c42547125314a496e1122861f4bd29228410e9d91f27e2762fc28d4729e498538a1a964945f93e5688f89287d14e5e8849255342856b0ad234b709f09f2b427d3b0932fc518a68792dcc55548b84682dcc114e5e8b10bf0bf0fe1ec24c534ec24c5f8de14f4ec899512664d48715127c444b716d26a53417e9da4e234a88b72c4ad14d20e4e45348998a15a5ea8e1395b441c89aaa508439130a7a762f40829d9823152529424e56a2e11630421c6f15d29c368a691a45ca889294aa4ad207b07b2dc598bf13e4444b8a32c445cc109f2f427c7118314a5b4a106f0b12aa07b22d4927c9991309aada5b807d4fd913065d45f8a327c1624f8971c46088b49426d5315d2aa08752d2517e28c1eca586e24aba8452264cd3b08b24a8b95a1832aa50c8896d2b48911120e13a5b84f9461e489892a7624a22d173155f47413b294c109528c304bd09b94e26ea493309c8a10e22128893eaf8959672964845053742cad09509528c484a49392661168f95a4451702fd1115529c57d3328210aa49172b4b713b22e48407156448966104268a707127c5497a13e4456d0bd1645a4a52ba19414d28d9508589628c4389b22e609690690a35b4c58a52668891318b35290885a1256a4a26622c4dd171572125b817e8bae24854d1211914244845ba2ea1852c852aa2552510b22e4845bb0210a40818c57c8b1c45189512b59cb18a793b22e2fd751174851131515)
(br 99
(br 138
(br 94
(k 8 19 0x1645c826c3592522622c8591e54422450a3209a868b94bc08b5045143788b4944955714a29c8f08f28226c9391f14ea688990b23c4da4a22c4f88921a29d712a212f23d431423883785f923494a691f1ec08f1135c4a08a71412943da4a544711125cc9e8af9429c8298358750899421fc6d10b25e5649c8e248421c8522c22c505174cc12f22cb5a2e52c3d93b1bc29428a4a29c2145653d11a21c1059521a0829295256850c9695f0aa22ea8a761ac45cba9360d6b58c49514bc4849991626e4bc3085294e242c08979255150b090a4a24285a4e0b954457cb591649d1f4442942c88506a0b224c3d86f2744352504d1045484d84184390b1274bc9b2269285322e1bc4585294e38857ca48a0a464386f06f28614a1164dd552921c48706f4851709e8ba47d2713b44c4bd0b13b2168c94206b10e4582b84748b21c97a2e1168993b10b48c484066478ea5386f2b4c1)
(br 86
(k 10 27 0x133172484a896d4f4a4828d3d04d8aca4a2e4468974f445ad653d5f2769999f2421a2c18bf05310e97857cb598629a07e1d4438bf95218222d57242618715645b42e4b6abe8e868868a9a30427c27a618fe12c4b85f5ac33a762da344345514bc57c8d52c4cc4d822c46a7a214c193e21c5f8c61510a2688f68f89a93f2a21fd5b07f01b0cd91697845ad625e3d9090c68f83b047d4b27e9795b16c08b47c3d88f10a1824da7a0474d157d4b2f60ecad87b21c47d3f08b13656d2114b4dcc31213564bc9b8431465ec539574ed431210ae9162be4fd4b07f30c99847a7612e2744594e748a314b4bc03f174afa7a28c2b87126cad8bf49c18c4444689b4f4748968e906d1a490890a223d847c8897e5644da120ba22213e53d431334bc8724e68823c16d432d6a793f2ae4bc50c9796649d4b09e8ba14474857c9f52c57c4f51f0d152c871271d252d8b08711225cb309f0f6b58a6099a9e47c9395727e9d852c9b0cdaaa344c08b614b26c3d93b47c47d3721c50c2988f0761ec5c84cc5d4f55f30d2309b9862a48f92711a10e16d2306f2d62a44cc93ab69784782a986494a089a9a211e5488d4ed1312d1250c11275c44bd592822bea894d1d296851a6e05b1d2968d2ad829a06349d2d16cc496d56d8b093a7a64457d7518248474b3a2de4fd8f30627249c9ba8630e4cc66c9b47c0b4a4ea19872dec5a220968b65247493756c2da5094962c5bd1123e14226656d4923e26688916b984e95b11a1369084d90e6ac748bf3264cd230731331420a10371166089d4f49b174a889989f28c378a19d2b58928b911110e11123e43a864b447c47a4626627a7a28651811629d332469e86f5ac47c8897e14d21c5f95114260c51ab622274af62be26c4cd112925b4a88d611e08ea6e19c136c391ebf84ea3e2ee23d4f04b57323d6f12349c49d334f43045ec871274849986b5640babd9515ac0c6a197e266978a34ed1713b14217c3793712e25e25e16c4dc8522215d252ce15f55d4913b48457c5ed3b17b67cc995901fabe13e9d9212961d4478d108b4bd574f48689292f44c6b28649c5644b44b47f0de24a9394916c9b98302aabe424a112d212b8855c1b52f4ec48493986344848d22862be9b94912f55c939214445d049d2f1411ad2d12f4eca494313b485171370b60c11529d89b86b42450d174f449513068a7a2848896f0fe9382e91102a871174528754b423c538d11a4304a122697892a422089b84b4a89552824f44488f57d11054a2297888a9216c26e3187517f11eaf92f28416c5094345c0dc158378b652d3b2fd0b)
(k 10 28 0x8322e2fcc114e0e929c358bf24429c3d89324642c4793608b8932663088b8de6084d8a30d61549114e0e95548b08f946a09092cc2449f0504c1184a904646b292484b92461442790a644b88912822044fa4a1526d8328ba2165389082e94e47c7b10b1529c85394213b089a5e57d1924e5c9171362349c94617227a6885d2822444087b13629cc308b93e08b09345d2f119494a31b61269186727242cbf04ed1944c6190b24645c28a2d8538d22263ba1a09b25e47c8708b24e8985d0de3165250b08990e1bd1911922e5194209e30c3d8931b61ac4d04ec9311642ca109353c23c6f09a4248697e08990e12c8594224c2684692f10e42d0d1b65484ec8b94655ca492d1262145644d11329c2a4bf494c112d1720672e4a107224653cb28aa0a120cc114614e23d1912f2fce92742a453830d4110b2448b8b908c90a21635842842a2e9789791921cd14944f44f485829d2f45c8f4e412321448d3b10e0c25f842a5e22c93a4a3d821d2508f4ec49449092a762e854a7211e31a2612f2cc5ca3e0bf4942fd171a224645c6d8c212653813e21d254bc898db21414b21c5fa4a14e86a720a748c7b0d1544344168aa388a88a913922e12d2a52547c52c532663444588b88fa765981f8224931168ba4e0e249cba83888ba5e55c8524a5c8b581d4932d64dc35a5e4e42b88b08b21d1328c2925f88595729e49c99a5e07b2340e248d2f2f625e8b8592662e52d12d21d2514f2a205d2144792f42c2a4a8a2e9e850c9992f4f48b13b2de4cca30a310e2669787117e8fa2205948c48cc31160bf2760b68591711126c53913091aae3b96504d90e1dc2fc7b22e8fa4a174650c30bf25e85826d3724e8b89793724e42d430c347c48d6d05d29c4f4aba265086d48b89392336a9e88593b2fc899420b49689d24aa484ec5c428d5f296ae97d2da23e29e9dab2062a083591f5243781689789a1260de18c4b89a28c2d97e21614c6b4b408a468ee9285d14e2da508e22ae2fc518db0db494216ab96515748c4dc93a8647d3b10b06324657d5760c0fd2f12509d8c222d5725e1bc8746419491843a2642c1ec4982d0498624386f1169784ed2511f21c21d39028d3b4944388b26c2be1fad6208918c60de13638a2e0f622e9789c88b97e2161ed2f2264653b1232263189a0e242c13a978c2116b583b8ca22e3491916421c31849a7622c6d90b55d0d304a5)))
(br 132
(k 9 22 0x2c51f04d92611a8f88b83da4626c24c9d30441ca32728688384e84698221a51a3e09b11f23493a1a49a4a23e41ca12221a207548c4f89293a24a0ea46a0e2aa8b9394352d21609397e4cca690714644d25123042c5525c60a4a1b4234872c409742cb110e44c752a201e4549633122fcb0a16afa4a1b53d22e0aa1394dc13925d0b0632fc4d8a357c57c51caf936438859611a29e8b10ca5b55f0255544b85527c57d690b10ea0eaaf8ac90e16c4da4692a3e20e57c85a6a5ccba8534a18972c448c9888584785cabe91aea53429c41c5b45c5651f1d49c82c50710e4dd35054abe5c4a689f10e4cc5e5230bf45d1115f0b351ca985d4b10a70f217e28eba87eaf89d1472224c4a18ea08a1d42a5114f434e3aa428589f93341c4845fa9a2f654c8705b0ea08d51d5926626c9f83d84d2fd234952d09a853823c494c4148590aaa8641c4117944438890a6a3a83913a968d22b62b655456d6d2d64dd2d08391d5549a89d26c4d50b22650848c5b27a15f58c4d93347c899270b127aba935434ad)
(br 144
(k 9 22 0x13b28a5948993505948fa768588529a21cb48a193f2a61690ac20a762142c55545c27a85a964dc49c9a92326e8e8172c590b27610499a4a88829eada0e4749d85c50748c6141d4429522a22aa3a88526d1726a1752da3a81e4971522144f47313a2624f94b49416f4ed5712547c83aca24a50cb194b15255c42aaa4d50b4b407e4cc4ec4ed0b16c4ed3513f2962169d95721445d2708b27688a4a8995a1230a145c888b6a822767490b10b2e53d08503285449b2151722244ca598d17510a85889a3215b41ca894f286464464b95753d55408b933554852824ec504899551d53d296a685455515444c246444898aea160fa429822e474a7a50545048855d9520e328b92da4fc8ea7a15426c7513d55429d4d28a2668994f5943a423c6093d1d2a283515526e4cc8b9510c1464988b91d24283e88590715a5088588222441cb91074c44cce91d52d0838fe18c2750b23213a41c8c88510e5c82143c91e5689111728628e2fc4784d42c42cad27c21420e4293e4645389d26c4c441c489371f45d32a1e43a811085122a284d195304b68608ca14f4b4ae8478ca5d4465451053d0b49712ba5b43a94510a9e93172444c4f85fa16b2861131274a9494bd)
(k 10 26 0x47c1624bca5a0e24c09c3783084e9622445484107b3055f03e8f65f8a49574bc3ca1623e24d7113d2e2898ea36c57c1bc25d2d0de184538912c42c4410851e4458429113055f1111825fa165c44991907544c6d8c60930c130c588a30b11223d8499522b29ca0e11e04d57ca591f2c41361ec5d3229781893925e608388c11e50b0c12222823e8a32325f847cababe9ba760b492d4ec4289a2a6cf89b05b12d1059b0ae52411e2d88557c1344d88b44517091a2227613358488a464bc9292d46453c2729d98627292830cc160d070c12762be4292d45c0b92142c4931b628d0725e1628b88b9820c145c34420e5887927261a761a28f94a1655749c9372924644ecbd9432b622c5197d2be8ba4a27624d450bf061a32afa464ea3a0239869d86082c50b4ec4749c92f23e28c5fabe20e96897b065288ea222968994d4d44941368393d30c1a283a4622c1e49ea2e10a8985655f27a4dc1e57542c45c9d87a09d9629295712429cba91713b09b0750972c48542c8b8b689d9372c5114942968385655d0794e50b594c10899824dca8875139594a5a9a12f444525171b44949785748f8bf57d0b0d2284495750a4a4a2168f8a13065c53d10b16220e2586f1251868ea760bf1992150b1d430d4d09da4a8b91327457c8b89717e444899372964bc2a6429390bf47c88a165488382747b2c430d1f0b148c5f89da1644c54a6a18656ca58378f629e9781bc4d1869284584584d49457c479732a65349793619b4f497a768b88395716252c978748a72961ec1fc9f986baa460c341c67d252463a51113b2ea29ca799529a4dca491747427a1ec2764d986276aca0e20e8e9531462fca594759407b41cb11493a4518bf4d48f8304a513d0d141c41c751e441c9c8b312e589110428754f52f07d22e22c9797e12e2e22e25f89a0bf4c45b1a2504344a0a9609a0f2b8a7a09a36e3c846966274b122235e29625c57cb3116ab9990fe4283982da7a4d839a5e05b09a58838a820b15645c88f14a6883ca222e85fa6e9288892f20e9aa169695a0978ea2fc0961f4790e21225196217e368a94b428c550ca06549412d494a70b1194619070454e424cbf0fe26c24ca923c1d46d9464e8498a7216162968751520da25a5494d23438a6a21616283aca11f1261dd250d223e3289293525e1265f8a34ec8b80fa929332ba194b122e27425a3e95222c5191a6089691105889d1861ed2d0da2d8929521a40b6ae9110b12624452d1d427454a6a23e8e82b2859732c64ed2d2d226c8883da3e5d434a7223e29e30d3508d162929825682a48d12d444618c117e0c12a47d12d1252164e87109308322e4e98211a3d892a3a5881e47b1825984bc930f64b49d8771b651a8a23e23c9184e47b41c59d1115a2be51847c4d9231469d847c92a763d8499a24cc2266087b1520f657cb130c6d87e09b4ec6d82c53b30c2d0928a34b40f622c91444308245112c2368348a32744946189d0f2838859523a84d848c790932c50711620e47896a2225aa2847907096abe1a50b10b2fc6d8b4a2660885907169494619523182fd3b08b13618256a5e1113059306925a4444988b12f26c4ed1d23c4b4458a612651a2e52a1a2161d283874a2e464216b291716541c286216ba84da2e9691f2263a8aea329e87491922e2a8608888ea868b2a3a1170c122e24d2d12d41c7911e055c9ca1660a7a46426d0717450c83a3a0fa2b4bf1172162fd110cf9832f225e45c5d0a759da52b252c5f94f1075950d0c144ca513d21a1bc45c48c22c5d2168688b94260897897a2e2fd1d2321164bcb3899a1a888464a73a443513514214478c10ae85b12f42ca508312c3d88f1e424c910a52fc214ad08501053d2b4478f22747491617e5c822c8593713d1ec8e90d2223c83d93a3a48994e09e91e2743b92f29685866c5b08f52c9b9262165f95212f25a4e4ba94b1749b494bd))))
(br 96
(br 132
(k 10 24 0x584928b711f4cc51892a7e1250952851f26a93849d5f19e8389ea2e4b409a4dc4391347c5049ca2e1525b893a1607f14147c3f29c5197357c96a2e0fe5b94f4cc5ad5712d4fca585492e2861231252d13753417428d5727e0a315d4b14b4cc296208a11351f15f25a22e8899d4ac382b991108b91a15226c5b8ba8fa7a28627e5ed1f246246a596b2228eaaa0c31348ba4e09688507329c59aae4b85097512653d2742c4f428cb721608b4f447ca35ec3992344c950e22ca48c13496827e3fa5a25a3ba4623ea692a23e888254918fe44c2547311625c5990a0b7097444950a957c438930ca33c8d042abe5c44e84eaca0a725d1142d2545445c11348d5707f47c8b8870cf22c4995224449c9b026a2a4b83885f8aaa2e4b42a5251268f9460998c624c678a322e0771c53511449c35028d2547c652c429a9389388726657c28cb755c07f55c7726649d23026d7148c52c25d7103baf22aeb8a4a41c458a357c20e91a4e4e52d12d0a32664d8969164aca6a2e0b68b70e428cbda2aa583714716e5f89696319155ca59274f416e51a2612e554b111718626c14b1fd4d14b28cb712e2c53f0b724e26630c4babe45c4d47c9512d1575345345104b43f0f630d5f48c23c164a312e438ad91333c4549692b2668b8148454a31941a87d0b744c1446783f96e28c43a4a10eb08af829a49aa62885ba8e2be9185489396e6191710e4a82964a88717e3f84d85b92a519151651f2750d0938c1a964dc67a4a24a4a84a8755b4a094d0a5aae4ac85a7a216c2841c91aae2aeb68712f29a848cb0aae5e48b93d55441c48c459331260fe59818d0b24624c4387b25d57214ce851b0227a14b33c9b8a9abe21d2514b08715333d256142164b95f09748cbd8a31d40ea4cc8e8cf2be2664fd8d4941d54d09b0bd8828e9622c29eaaa8f893867857d572c649c9ba8e2d233d1f13730c2be9e93542c555234951113d26a50828d892da266152459862564689993950c4ac9babe23e29a9f8b184fc9ba3e4d95b554958328a6a662fcb7a228b847d3d49c2725189aa6649c47d5f15f55d13061a3e928a581ac97296ab97b01fd1f5553311d49d231251a12ea27a50c9c94122652d5f2daaba168a8ab83f8aa84392a548554bd952bf8bd93627e33d2547c23e5cc93246938838cf29a48d3543429a9f8ab98b0cf22e518a38cf0a354d7b47c30ca99174cc47ca9a4e1630cf5b49b2868388385b50728cab93356c49c47c8a92630c41c870cf57c33c2cd1f51c33c61a66a584a91711757c9397526a4952b09b27e0ea0eab383aa962fc908fe07b18c494a9a7e1369994b2424b8136998a75541fc6317e23c8704da0e938aaa2e91832e23c95059aae5889e99e24a5fa4e11e2d62a622c6799f06b11654d3d57c4f44155c1ac5b067aaea589ea424b91742d2d2b412e2a46b13a13c14b5e49ca5a60c3e89d16513a5492109d6744fd8d29a4a8870a944c5f84cc4b89311a0d65b89b2541fc651162fc0fe9689592325c45966aa84cc90a4a2668b8872265388f81c9252dc26d3726624a9584a8f616e938870b245ca304b89b2544b4b323e02a4b72549394747c4985990e16e91a9622e5384597e16e8984989522e454a3434d5)
(br 144
(k 10 23 0x13b5148b8ba134998a180897d2849124a122554b68ea4d40a15556d1136a46a489a7a5154d061a9674826ab21410ac41874a4627ac29370c31d2b68918e90e92445cd7d30a594aca6609129c514a6850922a089ea668c828414a7a564950a914612a46453906106ba889a664dd251b64e823232a3e48c8b84894209a74aba27620e45c45d132740a5551334451d11326a2769e9651f448d2d0509432a2aa82d0222ea12349c0b48b15c53ada1641a4411552b24d41a56d4b42149a8fa10749c4dc96a2e22e9d899a2244d1d0a68d24b4209351351f4e92c214b42c9f862d0b26e93852d0b45449c88a2e08218b45cbaa7621652d2d0b4a4e6851111715da91574cc7648985658b266d48a68aa5944fc7d08a9355642a8a90a938234882054a9ed49c10a4b689f89a95544d6147c42c9396d18714625c8593326c60c4d92721633d4b0551552961a56d64507494ad07910b26c22c928418548691fc4e8b745c0fa5b92515a49822d371064bca5835a3e44ccf4fc464b311922a53cb092b22619e2453d14f04d93b6553d091454ac8fe13d45c959432268e84544555526c8c8a919e18c899161369282748312a4942dd1323d331132560fe9191105497322c1069f9362663f93b45c8594e13a5947051507d04794f10a47c7d42c216208a122c1cd13175246514429411428ba7a2ca1231f448d7329644d3d1252b49bac23a42741f4a2853aca4ed3d25645413d45d2522d1904da0e8ea4e5e809a4a85b8faaa89d2ba08592a48c8b95d514268810ca08ba4e24e3f9662fc4784991129c29c8b0812164b88993a3e80fa538824888b94618654a7a0fa10e4d48fac218c6155d22e1175854d2aa29a2c24e90b1d4554b089d5945344d22a1a90c48faa2915144ae8488630f4624898fa45c5122a0c4ae83d214244650b2089a8a45c49d5d1f42c86510426824e24c998563e849922454b18c689ade80a454b52244691071b644c1345853726c45c53a861075ec9389b2dc116a5a162462fa8b9132165483e8246288fa11e48b96c4b2a9e88b88b923282282a7a7a13d4fcaeaaa216978555a92b28f848a2a2e84f5072164ecaca5a5085392d06b47d2cc254a70d22453d0950ca5183e89a0fa1465b93a27a274a949427a0a24289d0b2b2a508fa1b61068f9750da45d4d0c30ab91649d1321624e8b86d51428c29ca14b40a28fa9e98d145534a10a74b43688224a22ea68a69662a455464d5)
(br 147
(k 10 24 0x12f28623c33c33c868e942c44d2f55c29d17023d57274244d50912944f4bd0376f442aba122126444a730e45d8905486e244810a512d2f65342e9220de6a91d21a26c4e8b315261812285a9e124a1889897a7a4657314f30cc486250b222504ae9190853a46daf6136868af93d45cb2a8a1862fc0dd2f2b444c2cd2f29e36c678af8b32268fa6604d23c4586929e444498db17e47c1ec2950b047a163a48689b166618a724429c2947b1061d2618db0fc53c4789d818d5742c918db186af8a797b11f6fc6d87e1b84d8508a914eab99e142222284be94a21648c6aa7a5342142d19e0830dc2f85090a06e3b93a2928e891a1aa28a7840a16514598ad1b63781bc4d8aba3e4ed5f29e48c6da664b8bd845923053a464da8a66c17a29c951352b455d0d1663a50b1570b757d2b1b60f217a46826a8595a0824a8469aa1dc68cbd29620c6daae17a2891112425eafa2e1d2434a488b8964649b897a4644c48d4b06f4ac6da660ea1d24e89712f07493ab794214e2166188125425c51095214254bf09522e5984955d2f4911cc2542cd0b09e92a27a4bd79042cbd22e25c95094b68e924a4640dd0d51451412a869252325e8690ea4744089210b0dca281baea6a84fca10572a48d07709e22c12a1b9190955245f91351453ce92744dc24a9b88ba46a28a2ab612512461a96cf93a29c4b8e910624c3b87109a2fc1cc4584d1061ec9510b2dc4285b91a14e8685b97a17a2145f91f2cc1e40bc4fc4f10d1e52f09725447837a3e1267493648824913246524ad14927652c9b90d24a4648f8e9226998db19c1945288d13b07913b47d3d2ae05d4b49ba1626e918a695712622c55d0b52cad02948b8a724aa48f2534bca1a2ae8c8a106194f4f415cab8b729e0ba37a3e29c4aca0a2e29a868a794928259442d590ee1868fa4a13623c7313348c45c45c9b2964b4b688b24a25c9b89da3ea188b891a928892a04ed2542c3d92622c45d110b2126a58a10ee4d4a19570512768f9232fc11a2fe45c538634f4a529e534126a59232ae5689d14912a95856a860ba53cc1a3e29e6057d0ae8c314e4f412d57564a88ad32a234c081f8ad1a4208619229684e93b25a2144694d24614253a32748db1fc14c2793f2561841ec978cda2e0f69d8db1dc24abd941256468ad11313a12a3a88b15a3544ed1708f22e4694208f14e4e9411134944ed170a722e5684889d1d4184458b71b646847c7b1b645ca51a415a23e46a4a88812a2b5251168f95b2264ac53845a5e36c2fd1724ca3)
(br 153
(k 9 24 0x7706b2cc479670b336c48d4b5fcc09632d659c5984b2dc7f0a719c0631d2ada462caa599b57c9a8fe50c26c0ec968fe2dd7b07f23d4f0554a5af6a7ade2be2dc18426c9d9863a4294db48c1fca74fc1363f99e2fe2b29d82b29d93d2969189198650c2fe619362bea78fe09518c8f014aab8c230d2313b2ccdb12329e438cf0de4b84d8712ae29c2b53f22c294234ad16e95816e918d616c0d69183b9865ad4b06b29612a9185b08ea966196615f1525996b27e9d81bc9f8870fc9b02cc1593655cc30c313d2ccac93f4ec9712310e17a2b44a84d8de12cb5966338a188ead614abb850c7f1364655922c28425ca915a2dccf08c93d2921869d94a2b42b52d2462dce947c21c23e29a9f88b2ae618630de23e5b8cf4f4ad94b1b64ad3711f0b79a31552cc418372ae45b360872cd4b0bd5acad96727e4ec2cd231b633c478b714e9784fccf12519e19e459b727e11625a3e27eb384b9661162cc888771fc2552f0b32dc6d8458cf2b64945388711f2dd2b0b5a7a9b88f28c25c5b84586712b2dc9d8a34fc22c8713b4bc30cdb17b26e25e9f86325667a26286095564ae95b16e57c2be56cad312574a2a224b421ca12929e8af92d4ac2be2d83f89511e20c5251f0ad2849b05153d5ad371494aca305dd11088abe5049b0b34b4a4a7a27e27a569434dc27e9e8964ac7305188712a9e8c310265c5258909e8a7564958a4aee4dc8e95a2be1454f49510a2bebc93750c8b15928a0bd1748f847c5e9a92553d11a4d81cc8f92a28d2b04aac64f4ac8a30ea2348b05192a9d842a3a11d2542544d88fa7a4747f1894ec2552f13426c5cc959492862f268d1f5642a53b0aa474ad03f18623c5086192f11e458a71465289585693b14a5751f26e05092aac8bda769e8caaa8a18ba936388978af97527a5ccbd14609b0febda762e25052d16e5250d04e55f27a8f8ac93d4b450d493a517)
(k 10 24 0xa923259c17b4ed5f4ac9693726a1fca194f0790fe07711a4a9671d244c5b06124a398a7b3614f16c4f03f5ac10cbf15521a0f217557c9531e44c0b4bf4945383f986bda4633c48c5dd6f04a85f0f2318b313d1664ac3d94e0634f44a8e91fd5f01a59d26a16ca710a2843099e2de27a13d4ac1b16616c6a89d57cc309b92aa7811e9d9354f448d592ce44d4142c30c4f4254cf11a0632222b44a88d16616d5f17c33c16c8f50c5054f42c5f91601b99e4589e88b30c226458b624a19e45af68f81844e8c348cac95d2a2524a694527a4d49b9b621a2763791d12206f06f2cd0b0611526d94d0bf21c67a4a27253d37043a4a9584392544c21c2442be929b121d3b2560c267a3e11f63c4f452a16085a7a4a855c9516cb322636c1fd2b08f94a3b8278a51b64e9860a78cf1b119e48ad66341fc8f09317a2485e94a31a09633c8f16d0b17b4ac5b446467b1a4742457b47c4dd1310b1421045e8ad26e4ac5b51f14144c42c33c9790b10b1fd6b2860ea4792b0e609289ab212a35433cbd244072618858fe47c9788712652aae31e5242f45494355c8c842a6e284b29350c344c8e92b5148b52c8b828a618a286117e9285283d8db18461aae2b44f416c9529d2319e26a14a55cc311915233d2515a05b23c4d47b29d1314f07b55d1f0a18e64bc36d1325653c33c6185d55b0c350c5f96b1d28b8db5ec11f2a4a19864d4978bf11f17a678db55c8b0a721a25430c8b10a2fc30c4648b284254670a11cc234d50c327422c5393622e5e8b72442dc1aa564a9254488a515a1ec4d92b47cbb89587b1d24b85354b4dcc32be07e5dcdf95f4ec6d8a709593524a2be4949b0d69e8931d216e5f85fa822766d852a9614a01694a4a8db4941ec9d1252f45b8a114e2289e8528a909655c5392a2b452d7f15f232ca84a9251e45fc9284ba7a2b42cae261a4614b30c30c830c64dc498bf2be36c8b19e10d1420f2a1a7a073116a18acac62dc049a3e4d92d4f44195f2c633c46af6286ad92a1165ecad9d20955653b02da7611e4597e8b8fe9f8276979390cf0cf2a44ed1913f524194b749419ca10b9a5e45a26092abe4d4a58cf44d6b0a11169b95d05691627e29630a8225ed584950d23a1753b0cf1162dc1029d89312a2b5255ec2dc21ab68a123424a8685d2da4b4a510d3544942dd4b27424a6791647445010e979162e822a4a11c4bc9d9414342b2a591d2ee1ec6c53b088a7622d635ed5d025d3b0ee16c2b86b2ae24c45a4a33c532560962722725253b27e3d8459260614ed4112552c5c4a096e14b22ca089517b55c2848689da829f92b15a6785b94116333c958a6b5a3e0ad04995a548d516e8985093a538ad91d23e23e1269ba8623e4dd4d024d551d2458bda1a5242a4a8ad604714216c5757c27e928a121a524a185690d12a6789b92f47c21a4dca49432e69f815c7f47c4fcb710e4bccdabe4d8a18b72be95ac610d5ec4bc3f90e1529f84b1261814e5511495bd3b45ca3)))))
(br 106
(k 9 17 0xb8a5a48423ea8a9629a8993f1c490a62584519550b2a5a12d29ab289094d634a0aaa08bae296af2165535611915449501ad4b1c4439211465555d115122504a88810c25848d12d27425c18d271460ab8876348a8e228c20898a4a554105214b41fc1ad4b0ce0c61d47909721c4b4a09552424a84f917256254a30a344d1f1512ae0229083a9464cc28d152628895a09148c44d41096a8283849c93302246a092d55c8b8a59330910afa96a092e12ac192722622a22ac8840852184bc9468f86347100947147c2543a926b283919d1849c8ad58428c438aba2624e48d654c50d11316143424c938868b684aa1a4ba4610e8990b55c48c858ba2ba4341dd0722ec084395a24e24642c89aae14649c9988b24245d3f15a11ea7ae61261849d04950d25627ca30954844849d0da15d48426c5592b28d550a989f28d3309b121274868fe2964344990b49c5451547c2740f4710622622890a14616323e23ca31672eaab8da024d6d28c6d44c99921444c5)
(k 10 27 0x13d117246888b8a5a0a355427236aa20449297133a6359102dd3d64496911244494410da96ea08cc8e2274950952340ba4444fc558c34f49524e42c9191311125a22613a8fa7a2348596e5083a98d08b0fe296988a347c81082644b889989998d2b242d1f082908498e213a96815d612e2daa4a2b214b4941c49f9463a821454c752665d49190b17e9289d4c57903aa4a204b084958d484a0aaa54408a4cc34a3e12685931342644c2833c9683aa8e9290b2e64dcc2917484aa8312a25053d16d26e12350c1d5072726344d13a508a18aca4a584aa9211552c29e885254022af8af9464b49895514225ada89eb422ae21616c04498a66332044a31131c5256341d496a4e54511013e2fc51a628f89325a56457d1327a26652d6105853d0812742394f47c9387509d55d21099abe4c511099ad69ba4a1312264f4a193f26e5852565447c444752ae4b49eaaa242ba83a89d12a8ba9a0da11f25a554410d218d10431069674c2a8224e4fc44491aae4cc42b22146534711334944cc1753929a2229b84b9272b223e9f94b29a4b56d0711115b5a92aa505710c5a9abc844445c89b2a296a699111ab693d5441a4328aa8820ca389252044e4c8822d8d2ea8995914156cd89a11915e4388d09575b45b45559150c22e51893ace2fc99a2250a2a56845c4ea7a0da45d5511a1c5451111270888d6ab90b2465cc444a13025689193324e4dc9584ba165e52d4d4262b992724614692848c33c48c954948f0ab1c441c9d02546b48c2d8ab2dc458a314b28248c4fc51a0e24693926ab8d4931115262569810952c52d1910aa9469c9610fa1594e4a69613025684a857c51a828a96e2745358504a8fe28d650b116120e4a89d0b12c25b8ad4951f43423e8a836a7a0b128e54c2844cd1f45d3d0a14d419ea08b128e23e8b92b24e4d4989134340da8faba9c82843896d24e2e95132a0be9e844c0622e83f8d250847ca1584a8a7a296388b6847c4cc8728452d71174a8a2a215391170a144c8a8870ea4986788725653c8695112b50d352b45944c421467aae9383192e12e1fc4298f48c0f28595a2421332149395f246ab89744c2424994615a0a3a965ac55d0b2b41fc7d1562b2868e20e2288694b2a7a574aa96d15a105210ad48c1c4610852c51f49433c19c5195619e358a5a1a27e28c99833d4b5ec9184d52312326692885226558a98cf07e30c52c9349c48ca3ab6ab89a82d8ab2b645c93113285811361360ce5583886743426cbd81b5532aca312322e3fa3e8384388311e1474ac55856a3e15f4f44acb58ad47c6d13d15f55d0711513e47d1728c1ac7d0a30a347c55d1322e338d5889a1635616d075bc2be5190b0fa136839231cc4ac5195b22e3f8be91314645c9e91628a44c92822c22d6b08b23c254a345c928b184788a2b51329e09522c1fd6b14128c8992b47d3d12548d330ab19e4e4a89170935049b92313545527444c5)))))
(br 95
(br 150
(br 108
(k 0 0 0x0)
(br 114
(k 8 19 0x25618f28e6fa3223e498d515a4ec91848a4a27c50c4ed5f09d94330cd514315a91838a72056abe2e29d9226442e5410c29289291e27651a2a2c44646191f27648d2117aaf96292941152544b384a93b49c2a47d11211630c328d5276a9858942063a4a9d95a02297957c548b32fe4c5255542ec4f97117a22ca6891a76474c596b2a6a394f18b12528a4c425abe24a9d85b116a1815a4595637c5ad2528e26231ead96b30c1ec4d48b50c18e25c4fa4a28c5ecc31429da6e28e62cd38bb31e57c4f96b46511)
(br 111
(k 9 21 0x95832ada52c5048893124228a1652b22451d25090a56508294c750c29651ca5030a1a4eace21a29631c892924952f0b297a186274a112a2245788895615e4f52f04595625c8d1472dc4ac2c695abe4bc4e925294b908885791228549272cf84e8a14c4909914ac11298aaa13ab382845ca565fc4ad674f451d4b0ab13a14294a862429784492f434d51510ab063295310891848691914914a2549b94209542d21084aaa036a16508ca1849884c50b4949a817a858ab4c429238ae25289a9550a525429565232a88224b70392549a8bd484b908692a464254711312f42aaa4825d0b5b41c46112a53c9b9421422241424ba16254b914d424285211592a24dc9e9550a5434c8851ca99495b4a124253c848f26aa3e0ab0592f52b1424bcac93d08915125434e8596526a5544a9722851f09711a594c8939282928ac85ea3e90898a121311050d2b44c42e4a11490ac956274988952e4274508ab2244c44c4a11e45e45e9314440ab275311311671fc22caf2842551121a6a8a29255050b04c45c8fe0b24e83fa222bca0a1612942c199aa4dc8e94a2e2284594b9171424a091d2b5270949724646642429297a1472f49a8ab242a184c5250aaa62142b29352e484898ab21729089547c51d410514b94c42352527a938329314350b1194fc425370928e25048691124e4652f1911632125149a972216908a51474948c94121a2128885b85ba8e444a0885aa657d274ac10b47c9397a2549a95a548e9)
(br 132
(k 9 19 0x13549c49c518b72a44d44509f1829f8692dc5681f98221c4988b13e2ac9505193e2166092e09a444c71110633042e49511728c458c7063a222dc3689127c5591a0392b4bb15e1233051d0b711a22a22a679170872b42dd0b304918c311d11a2dc9f1564e857ca312533c2525ba4e45d0d08b0af95a2745591a50c9a82b47b17225ca695f13a2ad2707f17b234a192147c22e26a8e04d45c8710b0671bc2585d2224d4c7842d4b2b653cab93f10b4ac9aad623e49885a8e12a4443892124a4c45682448d2e42452948caf08f91123445d272864d45b9460fe1c4928b90b91171661fc952dc85848c951262dc5c91a21648c9706312616b24e31846a9a4a448a165783884a96e16e8593a609aa06d11a2448889313a32891831836a4624e9a8cf2b48b84b8928710fa15a63a4649c1224ba1615a4e8cf22e328488832920ad244368b7106928710b3274498af26a129820b612e3d8bb1542e51d02ec8b9822444e90b2b42dc8ba1a28a54818c3d98227c858a925c48c8595e4a96225651c94825d4712b55d0d0b749c2b251d2528659d0b23a354e1)
(k 10 30 0x1160914451714627407b2443895b0714ad1711721c22c2a28b92255893a220b29d9aa0791220f68b9250911143695735523142146548db12309da4e48c398f62bc5488b2d617f0f693a1619c2624bc7110b022d0b1c442d172828a91921a1e41e46549445c5490647852825a8e4bc30aa3a82152889430a65ac2964943e90b4552307906b04590b4547b244504369510f23893114222a54a2e5688a88b47c2f425c5e88912223454a2a1743381229183f8a51168b81f4a911647c9f454ad047c91891544379253028a90b1b44e9720d245c4c49e851d0b49442d110ad4dc21692a3222291885a3e5e88ba3a36d2111d04d24415a8b80a90c69389142c8f0f646491a4a07949c3982452742ca196b2468891f2f4b11150a545ca331c0ad27c49a2a2965e88aa46748e11170e12b49f94b05991f15a58c8ba4a8591902449c84142c48885897122569372944d0ee10b29511025c5342c378e22e52528653c53d2323e4644445e418c9d9172c52529648ca7a1a22227a8ba8209da4a0f68b91f29493016d134a591e1ed251254bc15e58a1a5350b0a54dca194f23e4641269288d45c7d1163846d848a4263845d190d542c1252950b2321268b92111621c6d98e4e88b852a324451d11f0632ec6d93b21612514f2bc6d94a2e45b88b15d0de22ca106b0a56c422d0d2345985992e15e3e8a082292e4a822d4b274254164a52b424e3e8970b71669286d8af1bc8bb3e1aa12e528b316e19e2dd1f0ad14a8884b88b1765084b87091615a9f8b714a36c935ec9112714227456852b0e26e4b8a5a3e3468b88b8bb64c384458cf1b61c28b8b74fc2345293f1b65783e9232160fa938872be1b64fd250db216578495271b647c6f12b45d9f13723e49d6f11f21645d63091a7e59ca084fcad1c257c9d89709192657891976a79372161768b9896342b44fd890d60c64593728625c16d2b29642c4fc9da462462dd1f09717645c45d3f284494708cf13b354a191f49c45c85a222960ea3850b1254dca791f05346f49d1724d7b1fc09631ebd88b2562ed1f27611616e292498a50a44ec938238b21f82caba24e568a689faf68f8529768b94613a1174ecb793f29649c2764dc43af615b29e9d99f45c51893a9692824a8598b684a596d08722e4e893a7e28ca7a5e25ea18a5a3e1112763d95b24e4bc12d4b2169194a36c458e131c23e978574418fa0dcac94948c9584ec7d2be5246d92f49cb188f83f82763194b13a528c224c4e4d51c20fa978ad10e2dd2349425e8f83e92548c2763e8c720ca4a9e12f47c0fe2a4438889b6276a18934945b8e148c494388929225248c8591426a857448ca592e4bc93a4a0b26a91f0aca4aa78a113a3088a23e13b0d6928a4a9e36c5ba460e127652c438db16e918af93b49c9baba29856c0fd3b10e49c5b8e148d4115f22d57454c1)))))
(br 140
(k 10 27 0x5f16e0be3b88123e3e84d15e1b40fa5785752724c4f4972c4534a11130a10b91424c89a5e42829e89d89e22c42d250e624a55c9789705547d4d12323e938fa1135346d08b2768b9aa1322dc5080a5aae898fa4990b22e284d50d526e2e51f27411629652aa214a22e16223c932752521a14a244709460bd5151108fa762f2504508aea3a9185290d45c2642648ba8a03d98aa28fa5044349e94a2768e82587b23a1ac45a4a49843462812d3b294930d64e8db3043a40af1f4518a1304c50c22440bd3144c8f228c4f86107d2445ca4a1d21222da388b9162928c126a4ea4263812c9e92712542cb495128a4445297a4fc468b926a30408b3042bc2f44f98e9289293290863946444c521a54831421c628ab2743483a95e15e368a1484468a523a434bb0184a3102123204d505ca5e358e1048a462d926a597b11a2e44387b13a07d24ca317611f4ec5d8af0af48ca509322c810d56d470850ca314244ccf0c725e8598227623e2ae5291313b29621c4eca58632952316107d534b79432ae49ccf11f22c5bd0b3045d92e1272164096ea083597a07714b18e1aca506f2bc35233d7b12f31e2b2af83796d48d4b47c2dc9197b15e4bd131b613d29497a166089784f8b714326a67a3e2aca311f3a42946d97638444cbd57452c3045b25e0ab44c2ac52cc10814bc7704513f3052355c1820ee8990b2946d89f31c2041829f86a93f12e9189198e3b90b5244fc5c8d50c72965bcb18810de44c8598208d305572bc0b744cae8a5a4658c63852d2315e22c59848cd520435863aba2dc67aae13b44d6f13b4bc37857a166092622642cbd0a18639264bc9596327e14aab9822dc518bd4dc29216ec1a264ec5e92f49d251868a807d2ad590c316b2ac8889791a2a86182da508af1342649797227e44aaa29a2eea1a2a0ea2bd472f4256979772dc1214bca3a6e132419490c309896d2652f28e3884bc958a49565984f12f0e23b84d2841c415e38947262b18a49421ec13a38a5650c50c7f2f41125188d15e2843f8970a130cb935474a3e04b47c9391116e2e4a29526f8a98a5ad60d64444e8a148c4f8ab04a4c111f12955c60d1148c4f94a57c1ecbd156a083889f4942f4ae831cbd12215e18a5e87f2a493a4a13ea183087d29416d48d413048f016f4dcae8f62a693a224acab08898b44d471111c44dd4312724c8b0459562044b89f14a1165498615d07b27c7d11624a559461420b1abe5e9470bd50c95a4e2222e53714347c51ca937ce5)
(br 160
(br 114
(k 8 19 0x4793d18d4ecaf93913a5345e83e84fabe2925096109192627cb93544f43152529a4e4ab02a4812869d88b2b22944d4ab28c2e43f86326a61a2a4c416b14a9b9423641f446a6e4949d88d2ac918a52a41f4c10a91341f426e8f8af8fa50aaa1aa47c9184d5242465287d24a524711251745f449cab2861d49d95f16107d5541c48d242b694925423e54931534276a68ab0812342ad6d0459526198a09313b47ca11862ac2ac592b619424a939512ba24a8a93923e3e89d98a0c5285210ab0911ac28e488f69197a8892b)
(br 111
(k 7 22 0x5b85249914909314cd384590e2dcb39392d62854f52c8a92105915b495470b692552c95a4e14b06749c5496e5ac284a516b57c0ce95a2251d610c784995116e3ba9618c5152b2ce9788892703a88d554525754ac28565139242554a492a4558d094a5e494889472421630cd2731cbd42c748d5)
(br 108
(k 8 19 0x14b0de4ec3a92b47d9512c52d3d0b71bc2dd6b21649c5182dd6b54c1bd3b05b8fe1d44386b27622c5185193e8ba4a0a192712742c50c8b2648a8b72be305253165751110b0992861fc93a4a0fe494b724c2dc27c9922a29e4449393742c2c613a194b749452d5f2a6c085bada13e84a6a5682224f8912925691a51427c85975016d4b1f4b71261612a51116628a1bc9d0754c42c8950b193d0aa595a52aa3025b49c94d06224a98aea634ae8888aa93d2440fa92b2a2aac0a2a5683784e93960416853c6513e4e54527a5842a8910b59110de2cd251262dc7d1950858d613e2187f24e595a52aa6342a95d2b4166222ba95d13a328554c499111224bd)
(br 132
(k 9 20 0x24656885844d612226789b89528644c4d48592615a8f9235ec23e9fb1a0952dc56aae6085698e2bc2dc4e84e8cf3044446788593e2dc5095a2bca90859231262dc8fa862c226e8b92303f9634f4b712723eab85551f33cc115e146898c72864849590b15e5453d2de0c22a52734a88891889a4e9c88b9272261352a4ad15e24c608858aba72678ab95b0512ac4988d19e3051106330c42cb7454c502aa235132848b92b0a30a32dc28d1724c988af0918c109f42c5791a8898a2c25ca8a0bb18e8f8932922bc9189482dd2944c2924fcb70b744c31d1711333d1f26a2d615e2dd3f18e2ed2330444c47d4b5350d12728643448d572725349a9c222618a4e8938434771274acb726e12b1324991f44c256a38b623e679461329189190d2cc2aa559471452aa29a8f96f5b4898145274568f205584aa291a91849a8e62821a309324ad3524e24e4d437abe57845a2e15b48c2bd1325645c3049aa4e88855826a3e0b5a7e339a72fe23ca58ab22623eaf9272bc2b28f8b651c47c8713f2424ac4fd130ee58c93a2e26a0b945c9885695d47c45c93a2628a26af65bd112ecd5)
(k 10 29 0x2164ec5287d152485250ae951264548928498bd265210f66289084852544c549460911122842bd272ba28a5497a234494a5444484264264a5494b91c23a40ea222548a5044425485252f44e82f47913e13e2f49395225eae9513144853f2b409942d2715a2260a51528591349427c5e92314517a89a422da555113142f49baba3a444d4d1c29c82ec4f8a50992b49d0aa09f314af8992a4748e14d41324f4678a2a9a8983ea6a3840932745094d22e6283eaaa22e314a89354f41f49d91747cd513523e5949d94309a0b62768b8519262bcc54941f4548b742c22e47c498e111f44c43957494ad07d26a50c4f4c50c529a938bb15a888a491713a28c8988986b10b13a2b4af83f10b4bc3ba4a48c3d86152545ca51c218a38489a4218a2651131cc121a14622e5282a9021568888711a05291a19c51a225c85c85089d1223785c8a61724581e4ab2342bd232b41669783d86f11f2ad2514f06f47c275272ae4fd2306f22257c9d91f0dc2761568fa4a156978a6222292ba95b050d271e5871110dea884ed0d4fc49c434770deb182ad3b274594ae9612be0a61bd7747d171130792bc49d1122cd50af9aa6d80bb8b69d9111421aca515c4b85291105d8a30a31dca52228b8f652cd3a761d49a93725e2dcaf9572de24a55ca68b30965bd4309ca765ccb094d15c5654b47c5788f85b8bb07f4ec5f48d29a23e568f69382be2768f87725e2dca51ed13045d1112327e9d9132de2462ed5716e4bca512322e938af18c2948885b08f2bd0b0062d434ed1f08122224631a2ebd87715e5d8b72949b92f2de15ea590b0a28af2948f823e528febda4e4846f08f81d8bb0de918b725e42c44517294871371614fcab82ca5e50c4ed1f26a12e91822eada7e5b8a893528612e9192f0dea5848c978bda2e52a4e05b2747300568de3faf69394a514c69210b685824e9d92f4fc3195e4988b0ac8c524228c9da962dc2765453f45c9493526e29697822c52d5747c909452c69382dd4b14355c9c90d2c627e9b93511f0b9916a193749d7b0bb95f29a4bc4e4a6a765244ed254fc47d2744c28ab094b0b65bc28650ac64450b33c1fc4b85189da3e6788715e05928c50c629254ec9313f07b44cb711f26a50cb1a5e11f57c4943e99e4bd2712908fa7652c9713b2bc3a83ea4e918bb92f24650c9bab613b1ec9797612948cbd8de0fe4fc28d5b13f5ec5749da4e10d27e49ca294a14a468910c5274bb13f24eb9a2e0889428b8a319e1ac4089715e24c8b354c117a1022760ab8a1aba9d8fa2768691316c1ed9313a52c359820d623c86a5e4440c6859230478a51c457a221223d885a4a5e847c358a10ee6094b15e2ec5e8b313a2225486709e90d3040c55eca54944185ea264791a18a434b793f27250c56c1ecc145ca302d9233045793512327e53ca59371235dc1ed3b2f42965ea4e57c2f52f0812a20f69b84594b2f51f04397a17691a2613b1fc4b8912262f44592742cad0ad056a22045a2e3790b24621c54922284224a52f421c3d87f15a6085293a22e519722220a32e44885754318724a6293524e26e8592312305c91a9da3e4e43724dc439721371c43598a4e90d10b0de199821225e94a4984ecbd94b3149190b0bd4941c4b908b08b2164ecbd44452ca888b1022e41551105542c4e95a15a1463153b11122c2b45e94352d1f27c6d98e38515)))))
(br 170
(br 114
(k 8 23 0x4fa4a08b152618ab11a24c0fe8f902584a88a12b42ad2b1292b25fd4f1232ba30c5094f2c25f543454126494a3aba53cc111508a156bc94d29e5aca391e3544d424cc113b09355c3382acad1ec2922bd230b124c8f13528c2ac518ad3542442c48d15216d48c8f2f41aa28c2f0a312257d4d27d2512313b5753913524a13e5454722c093304bd82f4b13144ad910b7a8ab89610fe928af9293549e8b0a6a544494459514e56b0549021845884fc4994b09e544ad2444b986898314a395144c91a4237c4ec4ec2acb08c551455c62a625e46f855ad253c494c32a69b9392ba5441be55a4224c2343eaae1fc5494d1615a4b586f4eca49351861470bc6185b514a893915d54c51d2126e898558c311656d150928c32623d8928c30d3a2aae93918e24a51a7637c15f55d6b2ee53c989162baa98bb47c28a5743e8d515a2a427c6b22a15e0fa488a92f42c55b4940fe9d8a930c2a42a4912ac254bb48d11)
(br 111
(k 9 21 0x12150c5ec9aa222b41f49a95e1fc54a2225c2647b10e1324685b0991dc22ca113d25e5588898695888a92256988978c692f4e4ae824ca7a5e90897a9615b514959492a2574a5a8e2da4ad4312b22224c90a2a1065b4a494d2a653ca38912c652ca8915434bd11127a2569796912f11151c98aa2262ae94329612f25457c979632844c897a9250ca59314e44444ad2f4d42bc55a1a25625e3e94330215e849590994c52135407512a489712c24c43397a928c89492a212a8e9310912a24c48324228428e23aa48891429595d1474841553926220d111532229b8488a7a56564bda2a10d244909314940c225e4e4a11544442543b12127226850d6d07b2552b1211d4910b1a5e4182ac6536a2853105692292a1616308b12e858ca18d0b18e1ec989091091b45511d54c0aa8585d2542542163ea6a08b4bd5909614246885aa61514756b15703d54d112ac11a29645a162163685dd0b255470ab08b1561b46501b430a8e4c92a22a50884952438419564a85b0d61ec5085349528c4683f9321463982d82d92a051254a10ee21c1dc991092a4910a918cb708901352112e858af264468b70a3a162dc9108927a9895a14301113227e4ac928a2b28fa0992544583f1152844fca953c52c1b0a11cc0da2643e86f06f11c8b07e0a2548908fe1223995a1222a49f86d174c30a8a624744845529250c9b8095525514acae897a424c49ba224fc9289598316e186bba2a5e9720ab10e4e45ad1129a54c4c92f2549a93d0af0952645ba164c410b255091091dc2ac8489744412a558992bc42c234630c442461109242369721660875442bcc89225844c92a868244b91121cc598990af1e43f97a17209142c4b97515e4a898a924fc9b9426aa3e21613225642c5196e1324a8750b72351f10e24c2dd1d2226c8e9)
(br 108
(k 9 21 0x13516e08b122af96b26a1bd250b70a28a8928ea08fad64d44a93e4689b95107f2dc3289126416c56d5f21c27e4f84f86f4953b13b54c4445b8a584ca9e54c4395f26e244bf853c9f444244b749446a16022c9942c9d9571571fc6093f09f50c12c989112a642cb74949e8244b7454932b4284958fe3042246703b28c638bb11629a859321b44b8950a68fe14f13122292a162dcab9325682844c8a30da5ecb583b1065babe06f2ae2ec631469d82687d2a42a45b90213246856831c9b95a1588587e0a12b55712528c0954ad5f15f2651109924a298958b6a9e28c928832961169f91e23a12b545112169d89596e4f98a09915a5150b2ae4ec47450c4ad570a6116b589593b23c9f1431064dc2864dd252724c5872a285a2227eac89d8de13b115244ad10b2862241baa64989286f02b264af96615a4f43149923a0fe9585d52b09309147d0b13158c2453f49418a8595f0ec29655c4b2ce57c55d2b5ac2a45b2dcbd)
(k 10 27 0x16213255c5789309893250d3d1135141849f10b444c5047a2e4fc9b8a3a5e47c8983a95a5b424c45d2f06111e9284c90b444264a910b2b4c5009a498a3896859590de9292329ea594d0790ad2fa9c9510aea1688a7a5e831485952155351134747088b9d222e1462b45889e94227a5845094d2568f88f8ee2b2b28af314125574bca269a91d0a7aae4ac55d2515e8883151311f2aeae89925e48ca789ea2227e8b9aa6089e89186aa2e0f4c10c122e8e822e28499222474c71aa568e12ec3144ec12252a3e1424595a0ce9181525c862895abe4ecab5ec978315172ae91a2208a14c4586f25e52cab91e36c16517f4ed172b61f44ed2b1b69f867a964bc1028b92522e14a9f8529268fa760a145cb72b65bcab94b01dd4b47d2f03e867a3e29430ac64fca5a56518528418bd8c61ec1ec7d25c6d8ac93b45d230de23e25c5c893095284254a315a45810e8f83706310e378db13b143444b081ec7f1464bd1f0770a1106bd8de1221062843b8fe28c5345ca51165d98201bc234db18a9292148cc12bc494284c513b13f52c0c65283d852d2355c5c8a925c5b8498bda764bca313b2ec57a4a22cc11868990b09fa2e748e117a216023c8b2f42f4284ad1f55d4bca69392221424bc5ec8f13925e5282761ac9c90b2b49f9220ad444a11522769797a8b80fe4884094a4784445287511a5e95a9289e8bd0bd0bd2344081bc8d24445ca912544c4950b111294ad2e424c5745c94a5185644945193d56c9786b2262720871ec47ca1926928575134bc08f1fc549395ec2d89e89291114223c97aba3084988f28d1706e13d5ec6f4ec0229374444990d03088f44449a2e1bc18c7d1ec50af62f6c595b29e096a5a4636ca5116608569d2384c74542dc372948858a691147d151265685695e0ab2b4bb08d5142b463a3a2261221fc17147d2b2dc2549f8c745d15246264c111d18207b31c0de2491327a304bb234858a116e5885c8af4d458c32ea396d07f12548451952a585b8f62c66382ba928c10b6116a593f51c6795f12558d7b1292b2558186548c75651511127a95833cc10f62ac95a3a12e2962dc3d982142152284970a92b41fd1d4acad97b11113e2d6272bd8932425898e2ad23028c909328f8a127230448caf89ea8e889760b717b04caf64598e12c2d8aead628a548ab50c12aa197627e2ed2325615208b454c158d17008f52c95a4a4849ba464e4b10ab444338ad146578508a904992a2a45091713e1524c53928c494508c122c13e54a221622d64ac6195219e3d8a325c51c55c9c9321471464c92608893ea38962ae5892331c2be4fd1728e12347d252ec162485250a3444608ad08f0b6a386f2bd1305753927a4c89e94211f4f4485252b425c3384c9621ec56a2218e2acaf0b104793223e4f98e22ca9049a3eb18a2813cab2bd4b16e8598a0b7304524ab94615a578a921670851c579522340772f2ab8fa45c1322c47d22a8f89f854826aae2dc771264d44113f5242cc4d444ca592b2dca316226a4b83b9764a82ec22818c8d2c5231c25783188719e0822545196b22e04128ccf0fe8f965194c109315e44ca48b12b50d0cf0fe16127253449a7e5bca387f09914b31a2e46356b2529b88f14b26261c4c57b256a795f42c24c5594b27e18c5ac42d4b1fc90a3e11a0d6242234ab1393262ad2b48c12d4755c08d255231562b4c52bc8b803093224453c930ad6b2fe23c53cab2bc11e57aae50cb1895a7e09342c9722e458314ab11f11f52ca49352224849f83ba260ee47ca197b27e26470a8e2262965b8994ac44c8f92b57c44431486a3e6798207f47c9f92b45ca306288945cc684689103792309ca2e18c949311ec908fe568a318a21d1f0598a32342d9351c2a389f831a3e5588f80f256a2e11a5593518abda2243411a559111463b88b8ab122b285fd3f15611eaf9472bcbb35509))))
(br 145
(br 114
(k 8 16 0x3dab25b48d11e3144eca94949089eaa213b30c494d5176a18a11512e22855d040a4a9c89e87b2a21022626292a3145696215a3d8b91aa15a4885e8fe0ad2c5350af17a18ca94941ec2be489aa2ac54986898588971522bc508254b12424982594a125355150de60808d1eca18ad18abd8a90a92ac28a468ad2ec50d15055b56032af62ec8d15d1fc548c555cb48bd85daae8aa76928494a48938f24c4912ba2764b9862ba3142ba9d855c8d06398d6045d95d57c62a8a928235452ba5449ca92b5a222220de444c50fe1149a8928fa30d1d)
(k 10 28 0x3141aa89853d2742c88a7a1aa3689d95727417613d585273551713722229e26e8b9112ae6aaca2161321f4d54d48e89e91d2ae2bcad09e855c9944c8b93f3148e88691310d1692f24f45e4652944448d0ea2849915a1b656d4f22e25e4ec23cbb08b90d2947b0979112650b07b09942c8b94f2c42751d3145c8e1090a2e4e44f50b21a21a1ed1123a5ea4e086a9e575272d655c709431d24e409d524b293b49cb09432ae5aca798a9a92531c53c5eca11174ec5751103054f2223781aa37a3e23c50af614ac980912357b21a6088f172384079315751826a8294a12b5172ec1aa2eca113e398498731111e4ad12a304a4a8656caf88f2cebd87725e53cbb17aa88254568bb17a938ce0c145c9786a8c15eca78bd2742865d92f0b28c11bca493b1261843ea9e2f54b0ad24a24a47c509822f4a595209110d0ea3144a83194a6089092f17a568a58a614552c6153c47818d0b0d552c7d14f4449c8514c12d22442947d494af00fc598fa4452724a47c384bb26e2a497018c4391a5f4218a94945c85d077274598ad29e26e8f83c8db0928db2762591a24aa785d15a578a106b0a51ecad93b296284258fa03ea8a4dd5d2864d4a48ada9e52c978db49c0a5114558228632bc304370872743551f08d18a88a4a2b4bb55c08f88a9288f11a2ac4e9aa2b42a4125125772be528ad14b03194a2ba3c8b724c0faae831a4a2965b8ee3f823412cd5494708db2bc4ac6a8b72844bd270318a54944087b2ecc10ad041af60910fe1b4450d620c9c8ad2ec20c9326e5285b8e627c5589d8ab2a44ea2e2f53f07094b276a7852d4f67c29e9393923e4dd932f655c9f80cabd8bd9261bc3195b21611aa598227c304a90ad2e40c515a2e47b176bd90b15e888db1d215a1ec8897a3852514302184888893926e4fd3b1722f57b0ad1263694a2a23149f1663d8528b92ec4ea2e1722160929172341dc651ec1ec530c652c4ec3d8651522744b15e216509825288597a384748fa638c34541b49889901228a9394a4a5846932958258de57c0c55848a8f24d49290d2424c4544b9095244ab09904688355c2791f27e55af61564c452d0d49c57c3189926a13a244510f22969385598a358b58a792719c9094511e0c6bda166a8a284498a1573545697288856850932132888569721569c84fd452f615a2cc7f092a7e1774fc8f92709912a94824956338a287e23caf01595e4882493513a2446924218a2f656a226a97603baae444938af1452acc514224a9a9150ad2224f88d1111152b4b7131434a902162ae318a923d2524249c368993140975a48895e19c3d9432724a8911762dc5689d2c417b47c2eca10ee4c85da2255c2864948889f0c24c88d0ee3d89317b24a12e0e6498929391e4308770da3d96224a4448a9726389c8b71aa15e62810eaba4a549c21622dc574a291f252322b282a463897494578fa24a9a85904692e49c5251f176176b482cd572bc11a578775849503b86355c654342649397228409c94249cb71fc254b10930a142c3f98e1271fc9d15223a0dbad246a5621c24c3dad60f663927216126a589d1424b84683589324e2164b86d10b254889392c418ca91425784c83f9421ecbb3142844fc5491a2ec4b8af12b274328874540a6578a5895a7e49c9508d1264784fc631264b824a5791f2343d83fa1a484bb12210b11a5783192e1fc434bb0ca314990b327449cb70a5846a5642caf1761324b8b72e4d501d0d618c8e9271c22429a8a122a434ad30509))
(br 155
(br 80
(k 8 21 0x2ba06716e9389784ba3e16142d2727eaea2a1114f48e9325ac07f584a697727a5243991f4551711d26a42c50c9791f27242cc511d09d97b3051717219c4e88b06f2f48894f454c711d22e2a431cc508b99e0b65b92b24e116898ab4548896b04e52122e609325186084bd151562c45c8c52d62650b2bc1ecab8b72221464a842c9519e2b4db92607e19c519572862be21c1744693216eae89391333cc113d2a44a5150c118e16eb1895a8a4451710b2869a88895e628264c715e4ac93862a968e850c9c8568b61ccab98e5882bc42c3d9828a9728485b93b22e16e4d50b2dca6a124ec3ea8619c27d5709f4e51516221222c9c85526455c9d88d5142dca3139254264c1117274d90889560f6a982ac8b256b5845a8e0a31ed3b394116a992129a1aa2942585b47ca38b70e51ec9796b25652c9485b8d9454849be22a444c3)
(br 70
(k 9 22 0xa510b314a28bd23a44c22e315175ec4ed1f25e528b308895a4f96123e4948882947f2e6a7852a8a608bd49c42c2169798257831c939822dc5ea268a849d1558c44c9288a98eab829255cc103552f304568ab2bc27660a3e2f51552c0c147c5e8b72268aa7e0bd94b47c39824a9da3e13c2f92f304a531c14a6095a22e6a92b0c749c305130c12bd1528c11f14f294c11aa8a8bd15e44c9d0928ad29e45c338bd1112dc51a2a54847cad11531c47c25c8aa162644d4cf304445170b109708927c4442695a6386912b28c3055703d8b73042595b0d62aca592b24e1828592612b304af0ab98e3044454522a8998a05b98a23e9f913304578a916216e5c93a11552c31cada2e4ac57a3a1660b3256378338fe20ca58ab2ae5782de319572bc55a2615e4a412a608ab13e8994619e9f88587f13e28c9105150b2bc4f91603195e8592e1133148f88fa4a27c4493a45cd54241aa8f9510bb95947d2f2524940a596b2f56116e29474a3e8e85ca124acdf0ab14f0ab495110308a917b49d252a244cb194b4ec24a9da3e02986f534a8a764d4102928c1574a48a19168a84949f51ce501110de4f98157c49851122568c14544c81168b95d4f46f97a4c44d45e8b70b72742dca308b22215a08b6051150c5b85baae4f98a394d9)
(br 180
(k 9 23 0x5e8ad14a15a938859821822c4549212d653cc531c6a81828e8b913d355212d630d130c711544caf016262a3e6389298218a8e89291122a6a8314c115a15e444d549c49d2b0a395e4444f8b716231426a6a9828991742422c152889863549594f24a2c490888a3a13e172568a32222ac62a2a304e512122a444df0a595305ba56af95a45c9d9450ea22247cbd0bd4544ece505196e1aca58c109f17a9d9533142c4494bd42cd91d210b24263893a3a23a08b42c3691d13a18289a4e628939aa15e5cca4a162b48b9aa182a293d1254d4588c70c70310e613aa791f304c501ccc147c63a3a848929272f41c45ca2a08a98656827c7114a1862acad0ad2c5110ab16228c7b1252226a8c1394454888e937c146264b710e1468b86b0ad88ba223949f2ee459530b752c3145e89f2ba3949e92929e45c8aa7618a2dc444bd42cd90a413d24a36c8894f49c8e91731c6a8444a894925251c6293d23a2c4af4244748897a454444df04f8b72ca4f4ad12a524a283a98a16e8a8264ad10b1264a95127a314bd36450c2acc50ad149444c30c351c22a1bd250ad22c6193e728e91e445426a8a8c12b4484c508f98e42c8a8bd49c2f4495272bc45c315250568568aa9287109298a2441a8fa4d4a486d28a4c8b10b722215462888a2a5e9b20c710b24a47cc12226294d17224a8e8d942410927ebd96522645cc113e4e43051d1722f48a92a05ac1c44a8ce57a1655c8889f14645d093543a48a8d937c50c2ae52c25d214ec9f92923a2768a96b494444a29292422228a91d30c3154f1be728a22124ec444445093148e91517a22223a4449ca2e0c54851325e15a294629114542652731c1ec4d4949210b1494ad0c5474444a317222223e4949f4546083d89f35418c444a92ac5e9ca132274528bd24c17a23e608b749c6a91542c4f4729be27a16e45c9da4a4547284c85196e6282dcc542cd90c73a465)
(br 190
(k 9 22 0x8a8e2274d907b31c518e91152e4848419821829a83f88b9828e814d42c8b9572a64fc2654b494a49b20d4ad0c10889828485e860a128b8498bba9616e859b210b4948bad61114246c91544cc5044caf23e15e51a124845e9aa1562dc4988897a2b4749be2ae49c9c9432c636cad94b0df22e8a92b22642c950888898c52b4c30bf956a786193e0c344c92ad651c6f9ca0933542166389297a938488c71aa44c44caf1862f51505ba2a2f6628ad17a444a4a2e11731ca910b11110b16e4998213a5c84b9aa10224c42cab2bc4945795229224d17424132578c707131488891494588ab9aa475091465442e5151d22f490a3e17a2948a90924e2b4959be0b59564945ea224848f850d1127c15a6195d15d28c30c4f9aa3051328e7284445ea162c424a568bd1462644e94922a09d132ad98a4f4b70244b721637c518b6af88f90b54c27ca58bd1acd90f418a45d2505188b062aba858594b727a28c1755352c6052149426462a8a6c8a51251b2608859652ae44c6c9111112f45489d4542a45795d0af162568d928a0d9314b70d945488a120ab4248b8608a517a2745191f22e8a9aa22a2bd1d0d91aa6f86f95d12a24e30cad0c34944456b0a927c62947394748f224a4542129292114a22e5e91531c748d50b1a2a474df17b17a728c11252ae15a49c9098e1528a8951273545e8af86292530c55ca2ad67288f9be8884745e84f98e42d1f11545c6a8e918a305651090bd31c9392b22642c7488a98a18a4546f94649816e2f44b34e5c437887306a59170a599b05945cb710222c5b0d60b745c4c9535ec15a1065ba4a4d462a1615313257c9e95a394b136465)
(k 10 23 0x8b8a32268a830449cc531c45d630c755d8106318e5488aaa222aa581828f92b15a44d1507b35454a7e1aa53caf054d17088a7a899824744e87495a2bd2105784a454ac231a9c91547d252625240cf2744a8993053d12516e5888a89d2e4494444d524e55d350b922e8ea120934544e9512165e88894917a182628992120859321323795a2042b4c78da2dc2a4518c145427cc78b71c552cc52b2928a693a6c85c96b1aa1562dc6caee1b2a98ad11149caf92b1d26f8564c311622630d6b1114944454711347430d150a937ce51150cf1630cf52d150d249c22e6a95d222908ab92714a29689a766089317a27a4848888994327223e6091145474836ca549444484a3a12557d2711716227c4c91124e568bd31c1634551f17a424889272566f835460a2623a2e255c5598a495111112be8a9ca024a8a939294c73044446a89d26a455090c524c5ea162122228b9312ba09309326445cb72b44a84991716e5e8812b2445250ad454729b209d18a8f88b82dca322642c8b87f1168f9270ad2ae888628d26096258a221d4b293f2ae23e9092703187e3e88aa760b64e8db11726427a8891f2ba5288e8d26383d8629463a4931212225e85c8e928e2225b89912649c958bd37c30c30d3b17a4849289d89d9862ac2f66191624ab58df44444450ca89354ed1539417a9e84984d4ad42c8ba4a4547284e4993142646f95b22e42cb7365a51944e4ae94522636c117494b297a2ca2966398a90856a2a22e16ea285b9150ea194588a3182276444af89daba5689501e96e28c4589712a204608ad3152536417a8b9274742725784a4ac8ba6c88f95215a5891123a848424425392ca578a317a22a8f9170c1484d50d525e444989be18e7489c9110a1a229291d0c32228a888ad62263055d0a4a226f9ca0c515a29e2229285795a14667c97a2e8a98222e3052127a15a24e8992f2225e82dd3115a4f427c4c8811262a64a4af97a13e2645696e29616e5693a17a1460965b9322b4c50b713142c30515102b2a4a6c847d1522622e3052117a8e84a4d915215a5891506398a9e91123a84892842d25109454af0c14849e88fa2e6a88f8b71562b4af92f15249cb58889aa4acdf0afa3a4a455c314a30f61bca18889029d86a91154ca38515115ac474df39431ce96e414f2945689fa2e8a89909285795a36c5ba2aae88fa3a14f4f48b81f515494a49aa0ad1b69398e15d27a21ca515a484a91252c44e8bd01468baba2b4b686923a6095725e2745788aa260c73050b05b18e14631c4e9260f65e8af484c51290a390b4940af5b5254a49092722645cc516e2b48a863a3a44509111049d811b42222dcad584ce85e88596eae84f8a31261065bada17a15a54d652742f44f92a5642f442cb7315250bd27a24c424488a32dc628c1454d919516554c5191127a16e6c8a92562b4939be0c515c618df8f608b445a711f2223798f0949252ac89abe16b4449f11145444454a8e728e964479)))))
(br 165
(br 80
(k 8 20 0x9d04d513304116354a698a07d3549942d210d52bc548bd23a2ec27a4bc3993b25625c6384f4cf1564ec5ba3e21657855976a791302949093f07d4ecc127a182a4a3e12e49c9ea1619e4ecbb95f2ea55c37a261aa57897976aea2a1350a4a164fc528b706f2ecb3a2a2bd4f18e2f48996b4e433c4745b8992d651d1f15a28e2868e8bda7244c44d5713d57428e55d1f49c4e4304cf2528a98a13951d450c54d42861329c8af3145b8ad29a858b111f21622a13a5196e264b91c284847457d1522c0e224c4e50b0c21fc3c98a4c84998228c45413249846946628610de5b8498fa21628c9508496e4e9b21570ab2d645a267288a98612a6844a8a52e43a9452724d427a5148b12693861430ea2a4e47cbd4c41565c91f26a254a906724ca38891274f48b0f20f2a19391494d41e41dc7f12e19d1f131274d50b935647d2f0bd0a39165f4b926a908639652b50b1ca1ca9588f9b23a4df)
(br 70
(k 9 21 0x10d06288b42c528ad10b47cc12a217a5491d12f18e03f3045586086089a9286f1160c131c1e4cf24c354af47c08b2bc63982858458c72562bc9390b1dc5ea2a10d4bc26a8592f16e33c6d8c724cc12ae1dd1510b22a5e92b23aa2822c9309d812d3b15e9291d26a4ac67825a4e42cc1455131130c10cf47c089a769291f3061466788b18e36cc125e498bd4553f0438488d52ad1f1154744bcc128e5149f8db0af9568997610b14723e14f20c598931168585bc6f27e4d55f2566a95e38442c49c8a91d27e4ad490aca924fca696b28e89844d2b10e50c9a85b8cf49d5709289524e2546295f256518965b83599e19e4b8d793f1663f88b0de21c5a46aa168f84a4930932c4708992be03f42c6f2bcc10438a347c2b86f15e5da1228a2e417a2e49110b184d50a51c45453f0869aa84828a48a162c25ca4a4d44945150d0b93549aa5e21a9585847124a8e8e937c0ad22c988c101c56b24c4c5470de2622049f04918e4785798292a261828e8a49be7289e813e948a350c50d3d0de21cac9352a6af88a95723a37c8593f2dc1092dc9344c02598a8483b2dca7a564ecd9)
(br 60
(k 10 25 0x5582acaf0d542c4e4126628b728d1f28623e54a122c421a2b52530e574c1044c9916548443939314b598e384748908a489393b2b25ad13494a18e923a434bd16105ea421aa48a161c45250923a4c4749be2562266352523e474638a91be7285688f844ad616c6f96e11f2dd8305ea3e85847d0b54c2ae9490926259c9091d1be4ac931574ecd90748c51c23953b0d92ae5c4b719e0485132722586b21a37c9596e49d530c71be24e29e6f96e5bc9da1615618e8582625bd0b2f4749be27c37ce508991f1468a8e11b22126a8549ca3a4810c327a89a4247c8491514f10949c6f9770df54d0b13e10b37cab08f9be8e89595360c44c858d91c23953b19e3a49317722672c8f99b29e49c59493a160e937c484d954c24e858d960c3646fabe5bb4228a05b9b28594947c9d86ca264fc6a89e86c8c5252385254248689c8525514a4625312126f8899cab58639151764342dcdf0859beb5a5e125454a288fa424c4494494c50cf3045ba26424a184c50922a51427a548848d5314364b744ca1a522c256c585252ee514455492e29588aa5e05b9b2af85bcb72ea66cb997118624c24d8319e8f93b13f44c24a8fa5e3851d1312420bd57c979812ea25d2515d0df494588c521a8f93b0df23e9e8a915e30449447d5d36453d4502b54f1c229e869824f4b786cabe8a86a8df4250b63c2949085492111f2ec126938a510b2649c96b31cc5090a4a0a911e4bd2530e8596b23a434bd13113142c9586113149cbf96737c27ce51c23a5471b6dc8898a79252766a8ad2162c4708e917a15a18a2650b1b653c8e8bb1d23846aa420bd44d3f10b1c250c74856a2a548315152163a424cbd4e40978faae84ed3d53c2bcad454434564a52924845953d1491153544d0da21656a4a22a0fa4f51f2d644c4c8709150e11323e8ad4948698a15a47c8996b13249486a3a2920e114a859134948e93931cc1024ab5952564a1a3e1322acd515d12a4f51521a4741566a97616e588ad1c2848ae96d1434f46085682be5e896096948aba565b862a7604b1265e8ad13b5fc3b95f42d250162928960ac8a8ad2dc3153b1828e9b20244bd494b392f2a28590d04bc55a4a194a88890914341c44b2f451a3e4f42f421a48848a7a584b687147c979aa07113a9288921a9888fa422624e49f92f2b25486c8a52b423aa98a915a354afa56216485271d26f86f8c30c52ac24d1528e1aa4f9cac88474d91be53c11d364b70b74255f15630c678db2a651c3853b0cd8e25c4564d91ca16eaf8c51591468a8cf27651c474628e54251f0494a4a3e8e8d518a2ec9f94518e978848df49c424184df1b63550d2420af4246c8c123a10e47c5dcb714a49c3782dcd957c424ab13e9286c91d5ac4553918618272a2604954f304a392f2da274d514a252a290d052a4a384b5860a5e50cc712512549cbd0c14e41c4a8925152484df1254542644a8c53650b1d2b4823e6295636c15633c49a3e2265782bd1f3545ba121152ed210cf304484c712f37c484b109792b66c5891527a4c49c87d13a484579132f4090a4a5e8a52d66385284953115a2249085521a24a32b3614ab38b392a21a6a9be05698e929620bd494c50929aa37d090af17a1826aa2a8588a9d222672837d5306509d0e227c2f47d0b32b52510923e629150c1abe37c498b65b898847d312f4b28c5212484a291509f4a50b3657d)
(br 50
(k 9 21 0xdb22a04a8ad494ab8a52ca8a84c8d26088f9760c12169291d05d8a921692a3e31c574c50d51dd210988d521a2451f37c2746f9151aa4986085498a49c6a8558a32ec51c6a9be8488993b2ae454e50928a89ca3551310d42c23e9086121a3a4df1c25e8096274b755caf8df28624a5ac8aa3e1269d86fa166c89f862860a2a30caf95744c4bc3fa162164992b060a7644d270ab2ec1dd0910b24e6f857d5739415a728d52160d54c4929be4ac2a50d2f46298231c455131390a3455090c127a5c863a3a27a5b8ba96537c14a609212262ca8483ea5205ba2a5c92abc85c91d272484899094c44546fa1a2120b90fe4e42949742c9e895091434df10944c13b28cc121a4251535435450c5489f96e8a833cc149c304bb26227a4545494d2da908c71be928608c52c447454490a62242548d524a1be9c8c527a31e9f8c9a26132868b12f427ce547c4749e95906292620454c9fad6c788f8de0bd12c4c82daca3148a92b2165b85b84b1023944c88ead62542dcad2a62529e85b8deaf849a760df2dc8736591031c60aae0c355ce505b3145b85c8e524d1325e1320b6609091be85837c37c9ea428593f2564747297a252474928849762f45493908998a17a928b74842a25c93d0b9484df04595624c24c9293e33c618b72128a8898c324a50c6f9ca8f85b84995a16e6286f10e25424d3b11542cd91d2b481273949316e899430931ca958938e52522a46f97a27e9789085e84949481b489184a897a4842f4ad4c44c50d1215946a8911d26f90922a3050b1751aa5748e8a90df24228c9fa4a2a25d93927a1be4e50d22610d15a2a44e9be2ec3ea121728a8424a33142b46f89931c31c8590d1524e4b11211510485252a28589966ca69be5e8629153951f11f27e12544c948df28653c930de24a16e8fa1618a12512c8f8df2dd5f11329e47c873657d)
(k 10 23 0x5488592a1aa578891722b442c8f8d526a2dd4f1860e25e829e6292515a6944c86d3046a98d49c125304568e117236d151522f491024d1502989f96e8a86f1168f90b2d6264c115e6349d17616e23e2b53f11e44c5d8bd14630c63813260a4e2dc7496b4355104d4b2a4a42cc505b88b304a909d22a6388995a474748e1054a2654ca192f2165e842c1465ba26608ad17a6aa4210b125454c115a2c45d92b2265ac748bd1869c88f93d13d5ac4e95916e4d42dcac935182898608af42c19e608bb12542cd510b2ca4a4aca2a11f092a3e5b9821826a8951352c47088f95286833cc12728ea1212a18342c4e4bd2ae4fc42d093543552f26a262908b2a4a1729389a95221a958ad23a3a4df14322a5343151d09f060ad6859c50455640e6569152dc2644f89da422d654cb70b7304af8aca1662a4a6c830c1c49315624a47a264aca794324e3548f88f8c34544acdf3942ca0731661aa57ae628c24d654544555709a9aa2268a92f18a5947730260855a3e5245e8a9042c9d4946d921182242a291d21a18211e978a31d28a85e885a2a53d3931c03f13257842caf12e5c9aa3845882bd0b0d544cad09389d1324fcc125644cc50af2a42bc5ecab98a53451cd521a4748a8b747c2acbb42409547c3ba160a94c4b09212ce4fca892b29a5e8a50951726a91d1d26f83e8908bd07126a4f93d2b415a4f92a2162dcc51621264fc37d1f16628c119326c8b09511821868a8b139444c8582bc4e9823543ba2a2265e82c44389931ca923e2265d88a8899153048e8bb09526461a421252ae47c5798a23e5485b9623845c9390c15342e4a681c4af18a8588910b47cd50c54742264e8af0af3547d11f4350905e922132448ad1520b94942544395213a5b85c9561225689342c2f52109d424ab86aa56474749be2262269389298a2a4a79153944546284947106b31423d0b27c28c5704fa163784550b21c37d530858c54948e9130bd4fc909152ae4986f80e6568bd494544c522a2590b2dcd91457d06a9264bcb293b22a18a0e28aa3e18247ca4a3a0a3a262ac4c94f4848f95e24a1aacc96d42c868bd05ea1624a18a2ae529821c2908a315a36d2723a0c142c5691d47c26424c26452a4e21cc11722b4265392d689842ca517a36c70a2a638408b11c22922263854723e0a335442d252dc678274a315e628b109396e8e98224a24a6290d26a4546a95a1565da121571529291511e304a18d50934ace50484b921a5950b292354728e937c30424a304712a221c9aabe226a993b0bd0498fe5696e0972b4b104f97a2c46136418a18aaba2653cb28939764e44546292927e4e4578b147c8e84b88b42c314a921a2f425e14a14a628b912f2f4a2a4a8591d15a2168f849cc1090a4a62a2624236d3f14f4e447c629132163851531c1626284d4a390d2524acaf354a183996e19e2bcad16b15e5da1212a1f44985e8990ea1f51f14a2b4524d51d26f83885688f27c608bd13b454558b125672824cad2a644c8593b28a1d48e88597a2768a8379ca1535849d90b099304c53643d10d1133052125e47c42c42c3056d27a90a4a4748698a18e5688697a2164a8a79352ca4acab9aa21a5d88f88f916494859131868a825e85a4e18e89a8a0c54946194f2564bc5e8898c725e93a7e22a1aa928c74e42ac24a6aa1628e1c249c274c52928694526a18a4ad2514d47449cb591333c524d50c50d52bd0b3045da122a247c474c516e16e31445a2642c495152126c81c44953518a2d647a26474609ca1721324951f1ca2a4544d92423a4df14569)))))
(br 80
(k 9 23 0x47c1324452731c6c821663a4e2865d4d92b45288b86397b2de58c2da95a4e574ab91105b9115849c8b7222a4a7a1342da9ea8657438a3e4c41634e5315149aa122de0c74f488a128584f45d927444ae85da6a8989c811e568964f8c114623a0c64c91322e5b816e25a5622c8b91a4ec859b262827a958425432924ad292ba4444ad3925e17230c54832916275310a52b46ca164d4749be04ad3913928ebd89389ca628885cb022724f5692de2fa27295ac627aae89393d5149484593d2569784592b50cdf1828591f22645cd511314315615637d3144422d1d29e7282e42dc2b4304a5146354424b74a51750cab93b0bb18e37d2f13b4d4938a1a525244e9112728492f15a37c4b8c317249c16e519272f68b86f97d14a4445791724e0d937c4452723c49d4d2b215a3d93b25e858a78df24e2e4a4a6a95833d391392acbd8b904b982474a68af17616e6c8b1a2e9595d14f4bc2f6a79630ab50d350ae92f2723ea7630d1f0b722e2f4b981b88b8a22dd5b2c630c67863a162f64ac27e37c97ab61565d8a242c2f68594f27e3948f8d96f44246190b58c4bc47d2b5bc3b03b1869d87293e10b354638df08b982568a905696e1f4d90ad2f4728e113422e6084797637c07b294c142c728d91c22f4950d512f19e42c29517304618889be23e5188f96e5ca7a1455842dc3050955c2164acc15349d8c325e89851860a2e2bce94555f)
(br 180
(k 10 28 0x25228e24a17b44d151b21b288a7637c8685ed2521a394395351be2f53f27228e8585d8c10589654243793b2261468a9b2226a393921a22a8585e8d90b0a92594b91d26fa560c122a8484c89e9821d45498a4d49c8928ad3642e4a51d21b25e854871081444a894f2a6304528b111330ce50c74351f06a8a322272a76304a994744c22a9d89f3644ec928c717a50c55cd928e4fd291be25244c8a94f28e84854a1a22249539050d4f49489a160af22684939062aae26a848aba264545e9b21253650b0bb26aa385c8e937d2b063a2a36427a608859b24d488840a2a6285b94a3a416e6c97a2d64eca89131822c45295329e454619ca18286a3e1489a8a389e860a4a4ac2a8ad0af2546c8b947c18e92a164d44a4d54244ec2e4bb2262566c92910924a04b95a2e457a1295895a264ed572168a9451254fc0bcaae514b6a7622d132a659cad9472865248a85749f2528f94f394172172848e94acdf2344449d9150c102ac5b15e929ca4446ca2637c4449fa720af49489a161aa4549c82a24f94f2762f4c515a6c8565094fc8690b04c8de2aca393516e444749be95855c57a7a3a4568bd29a4449493b18e15931d252724d442c314b715a6c86184f93b494a78c13943050d47c5157c23e226226929ca4ac848a889da22204468c11621165e88f8de54c5b9b2af8df47410b31ca78389beaf842cdf54458d45092a2a47d571821be9c93f4bc1252ec2528f8bb286172929354242ed3b109544a28a3a264fc9c82c488a4a1dc2ae1f49f47c62c4f51328e4594f0a6a3e4eca193923a619ca12555d2f0e52f46f85e92b0df4448fa1615a17a256544ad2dc4a858a16314d957c6515748408598a354579822ac618b74249d8bd1762a408f29221a2f49924a24a88a160deb184f57b2c2a388a92f17a5e48eab614aa982f5252222b45191d4eca78db31c15e36e978db29e8a8691824ec8e9112ec09e94d21a9292910d5744594f23a2b4c11862e47b16e2f51f0bb24a444ad8558a493f3551328e2264444447723e608b189fa26678c30559aa15e62a1622263a121591c4888d537c15a2652b21654c4a93b3655f49c18724e22a5c8b11c2638a315244474834982182848a88c11623a49c91d17a8f823c22c992f423c0de92ad6444ad0ad2dcd9048a2207749d0927e1a45e9aaaf92145c1160a395e6a9114242ed1f27222a8b82dc52a2a3548691111545cad1522c4708bd18204598a45c56852982444848db49ca183150b1112f46d96b4348e842c7b29e4248ea3e384c708887112a5e83789496e2d6889532762228e95a15a629b20a493d42c9493f544524610e21b2928ad37c2228f91d27a24a8a95327e51c4fc2a49f44c3548895653c6f88f98672abe3a479)
(br 50
(k 10 25 0x1170c1425a92126040a53923a3948a814a8a342ae9112a2674c282fe9c91d2522c437c6ca221ca3655b3523853d0a31be868b208a982868e11b23945e91d18a208868df2123640a5451ca4548e9115b437c8a9091ca2f46c98904550d304ae88244470a4a3123846f8d52224a46286fa3a2e26c8e50e52721cab89090b7272b58a5222a29511c417a6f93b23e36472838a3a2124a91222e444848629ca37c70a623a415747c5188f92b28a4d5091152da4351127e6084452726a4c4a891710b17b4551f0b5a8656c4550b1c284886917212a289d8d24fcc71130849aa31c4bcc52262ae60a3e5d8bd0888558f65ad132860519164fa3e7285e92527a2225c8e937c2f45b9b208495d444c108f982ab847d1507729a4248ba4e212127514849820c645a2222a9f95731c2121828a95125e55d1f2ec5e8888898a34eca184fa3e7282e53d21a3a4df0a1a2e13a9d90b365cd2342166391713b0bd98227c6291711663a3e17b1568f88b2ec3041392a2474a518a3d82dc679828aa3e29e13b2728591731c3c889972888a893d29a6a89d976938a394325644d9f09e92512547c63a2a22a9c9512d626461aae04951324e8aa769f89391f0a3286444c526a21ab2827d4327e4ac9a8c755c55c9a8c12e42ecd54240f628688a3e54c5d95b27e49c559ca1113949c97a0bd4ac574712a24d45b97325e1aa9396527e3a44895737c4442729ead64fc408bd11716b494b110b23a4553b11711d22a37d2b2d65b9b2c889788a93931c12531d0922a0b94245ecd50b1304979762c622c18a4f8bb19e2c6558a6a4e8496f18e51a3e1432ec49cc70b744c34aae13527250ca9a3e1574948a83d9869d88fa4e474e509d216394bd10b37c01825895a93a160e2628a531c518639574544eca98ab93b44ce5086a4e4bc5e92b14644cab93224e42517044a624349e87137d1104ca2e2f423c6f8de24a4449d95922a858859113142864e52b1be45cb591f2dcd96942128988997631455c42422a8b94725e55cd50d52b428c991625d8e947c21221692a3e4bca293f22a6382a28994316254c5da3e72845c18c45a1644d272f40928614c44c52924e0e213a989295c50b2f4b289137c15a3150928a28c31c6aa2a1564c4df11f55c8986289f395111170914944948711a2042ec18c8b10e4c82b50b2c4d95f55f)
(br 175
(br 70
(k 10 25 0x2162448885793e2b45d8b726a1764e8a31352bcc523a43445c8f90b3542ece142418e5c83197a3a4a90888f624e2450912724a4eca892f26a8f84951111142489a8a292958af1d260850c50d752624aca686093d1728999526a84884aa21824d4d51095145e8bb55c29245d092ae4ec5ea7e12b49c31d0b2ae0de2b4848911462dc5ec5ed3b444748268b30bb4ac8b88b304304c747c9f824a6a9171c25d85491e2dc748434970de5744bcbb21245c25d6f10d4fc2a48b304384c71dc4248989392f42c354ab1b6384af093a22274ad97a8a821a9394327a3a50b0714949a91d27e14f4445ea5e6f84ec9f2ae1462943f862cb5aae4f89144c4952715d13f494ab1be7282b42562598a2223593e1762b85689ea2e378872a62c421cb5a7642c28cb73642bca888a94a28614a445272aec989d93a1c2a288a8555ec3847908aa2e9f88f89731a24422a29297b2647c9a88f94f4ecc708aaf6ab81fc488972ae8aaa219349cab864d0b2bd4515715e27a5249794f22e2168f8978c5544ab98e09398e85a8ad583b8c71c29f98211115b0d263a2e2568f91315e3984c88a95a23e454b588f8a650cc10c755c9f9160a498e8f93f15e1a4a30225171171126a95d29e093a4a9d8ab22e8f81dc50d112ac978c11b6458e1454bb03f9760c149c6927e1764fc7715210b47cc707f24e22e6a85b9822165149a91731d111131133055708f946226ab83307e12c23c558c611ea386f2bd09051cbd2b22ac52853d2b152224868a524e888959111114bc2952935474a166f855856a4e37ca796b11354c24a8885193e9d94322a09d4ed1f3941352768a8a1a3a2868f93e2563784ca2e42c588569152c25e813e8898a37d3d16d2925b9b2e684351f15d0888f69293d1115d50b22e4d4132b18e12264ac23e42c57a8e45cc10c52dc0a347c5da4aa185795a24e8e855cc54442bc5d9aa15e9aa120b0a2645d092ae5d49d8bd4fc26a4250d5440fe23e628911522e45682e4628fe888e12ec3546d8e92163147095e15e2ec2ed1f11f22c23e2ed572762484891767c8881dd1321645c9d91123e3f849c9da3e4d413488aae4fd7b30423e45cbb1c23a46d024a6087e2b284a3e1824251122e22ca317a14347c64c5d8e92f6929171592f4445091c263a2a1432226288892b23e305152a615d2524fa7642c5b9b208aa9243429e5c92714a9e8ad2863645ea164749a92516e3a4df055a4a5ac378df29e50c4451f28e72b220c722e9385883ba2a8f8a88791171164544c98288824a2ac458a547c49d111c28a97608b45c89a7e1c21453549a8a51b68a8992bc0bb122a48a4b02609452f624e5183146091547cc70a32a41223b9455cc514a1828c60a569390b08aa1649cc74444fc4ac5588b42c8f95e848176518518af354638569c2848b90da24a4d42dd2711728c369752a2608e90710af15a9293d1d21d452922182549571a422eac88aa22274bd0938d51d2858748d5244ab82450b079444bd0e26f889855a4a47c2ae2deae8c72c628e9fa4a1bc93a7637ce514922e08b08b2b49f11e2ed4312b1bc438b1127264a98aea7642c6081ccc52dc6f9b2d28ae8e111145c8f844d57053d0b11655cc11c236c5595e25e44c6d9761aa8fa2a22a24a899174fc156244a29aa1aa3b8629454444945c98e2a47084fd4929e2228b88991721658c693042a44e8a32524d44b91f09293e63aae156384434bd94f2166a9472bd0903ca4a22a4e93f0aa314bd0ad117116628b712a42cd910d1aa2563554910b50c2f5251d26f82449f94f22a55d252a650c8f9473957d)
(br 60
(k 10 25 0x22247c42c45452899304458911aa93863c3b89f8b61a4c128c272a39112f42f49d08aaae5149d8b127a4445e9520c117a858ab226578888c114323a4bc62a3e22aab88f86aa7a4a48e93154458d4527e05698222e6aa2a265390c144c58976025a3e19e5182ad1f2ec31c6f314354af1022dc255114242f421cad22a0e24f888a162166282584e8b65ecb596e6c82944e49ea2225e5e8ad22a51c149434bd49c585291954c4295251523650b37c2bce10d50529aa618939561272ad110710a32a49f1be728519d2146156425512725b42688a93a4f4d511f2a4569762c4708e9016d3f1769d8958bb1168f8aca4e67cc10ad1aa34845c5ecc1454588e94440ee60892a3e3a4708c30951622745691342557026509354568b11824bc6d8e91091aa304c52bc47c26424a8583794a474c51b69393f05958352488a2e3847498e2f431404a5e89507f21649c18cb72b42dcc549413d27c518c122e8882d96e8a9b20a512a25649d3d0d524e86895a622a4928a995a3650b13d2626189596e3a4df08aa864fc938ab0ab54ca39cac888f85289c91711724a2f6ac97a3168e885a221326088587d14a8f8db31c6a8c349c1aa2ac2ac1fd1747c3548b1b68a8992d6574bb028cbb47c2ec4451728a2543e92521a6a8c704c95e8588f96215e54a1228e11224e86a9250c5693d24a4c4df02ed2515e848c123a2f5131c23a413e49ca195b1769288b0a92225589391523a50c8f98615747d6b1be7284548e851a5247c93a2e4ac45d490994ec24a4ec958e24f43588ba164f82584452716ca891723e256a197b2a624ab59452dcd9694048a4a24a22cc521a2950b18617a2a4568771468ba4e11f494d512544c1325782ec5189ea5631d1f2b618e8591316e6291142436c1dc57a2a14a8b9820ab2548a9292864c4928970ab2444e8a915a0714c4868951aa2b4a537c7481be5ea4e4448f9ca22e31454c888b0a16544bd2261322b51f09f4fc8e851a4e12742cb104b0c650cb73657d)
(k 10 22 0x2f42f4ad1c249c4e844428c7715e9389ab3e10d22a36c8893549c5698e11149ccc9352a25ac4cade23e5bd8d1171aa5ac56a721134555711322e9f98211545c3551f13a22e9f9392265d88a82ed130c11768f91d21662844cc11574ad0d11d26a5c8549c20a310d2dc9a98223e4e91135442c708d513251caf42452449cc50c795a6045e85b98a4446085acad16e58a4a13949443915474d909e93129ac791d4acac9252bc5e86aaa62dc9a94f22250c2625ca4e55c9f8d937c15608b47c9a9135ac9f11530c2acdf3942bc1820ee628354ab2bc88a4e58d0904adc34249783153d2928f9a555c14915e89a129f88491108a95636c9788aa2e6a89515a5d842cc11d2384588ad23e2ed3917a11f45451424a47a2a5e88b91542427460a3a1a53150d0c12b44249731c15e26233a379592ac4944a9522b418cd28690ee618e942c4b9be1be26a4f88998650c22c61a3e72892823e9a95a4585ea1627e2928598a2ec10e9291d28a4d49e9622dcd90488628ee2bc85a122a41dcbb0d51768f86088a97612a9390d15a8888b91f31c5e85c92b1430b24448a9772f49f9be10b222929b224a47c4549f28e72b0e18228c274bb1152bc18a608fa11516e628e149c8693908889128c8f9271662ac4488f93a212579aa09d424c70889525e8ad03052521253c438b156c4585ea166c87092a0ad0bd2446c8a942ca385e8f61564386a9862dc749be222156899ca2d835442ca51b62acaf2ca50c49d1f0bb5ec5e842c5ea4a4d48891d1b62728a9430ae847a2a5ea2e1528f98e18a304b188f95ea884f5132a22a49c8928c71528faae21618e44527088a2a8b91351444c2268a98245c454bd4fc44c5b8c10b942c27a5785b92547c4951328a13d44517314315151454d44ad1d11f15e868579c2055a4e4889723e1764448f89f5eca287f2ae1394acab93128a4fc9a94723e579aa848354af2ae1dc8889385152924a9895122a2448882e454889122859112ce9593f2f4df11113e14d2245c8b10d530d131827285690b10221ca9885a2e1be5acbd0b62dc5149a8e518a28c4a91510221c45c8597a27d5b1322ecd90f57d)))
(k 6 18 0x15749d252ca3544a9450b62dc2564694649a8e4fc678519272a43c8af12542c49422e13f45c7921255cc1314548bd028982bea420ab424bb))))))))))))
(br 140
(br 114
(br 94
(k 10 23 0x26c4954b2642642a24c90727c6fa8e04e27c3684ead63782a2a593e448930b30fa0359135bc8a8e22149f0df164910b31ec24c24c538bb44553037c478855ac548d60ecaf82cc6b2a20d6a0a961222d8538f613e8883887b13e29c549370991946285b0de45828871143166888a92ed2f07b05987f0e63e92621c2bc4393660852c27d111252149106715e15e3f88513a2665a471129244990990fa5482bc2cc932663e8928af2ec2ec6507d264549829184f87b1ad09f1ed11037916478671112642e649aa625610ea398228e52c9985b25629c5d89337c29623c889162cc27cdf0761ec13722c998991be4f8a913ab5858d5d29c1c45aca7063ad2ae8df2ec37d2b4bc5044c85da226741ec264839364ac5d9133042fe23c9b13299a46508c30b30a3a6e14311e3791624c222b191f20e26e9984dd3327e41c6b13326e89ad60de0f86f8662d622c9981f62c9f025859a4a0563593e50c28e459be0e64784f92630423c4998ea592b0608a724c29d1154c23c379760df52c37c6f87d1c454ad613d5ac9927c3180e2b58df1152843e93e4595316315f2cca98f613e2664948b09f1ed8b0b61371be3da5613e1ec9590e116478358a08a522c9298e11d5742755f2e64ac0ac9587e16c9994e05b1ec5746f06f5049581b46f5ac49443a965da5e0962f62947b0b64ac2424c8a914a5d89292618e24a41c888c11222947b10e1fc52c931520d61ec9f5042745306b1f410e4c8630fa24c3f83e93e5984f892a9631d3348c1662586b122484296498a705f2ccc10a714a3d84f9162824842748f8a91c4df06090a5d84f85488515547c939122ec6fa22618f207510a2264b42153722454854ca726e52455d2528a9982c8ce888691250f62a54108f48406a3e88f12510a888429864884881bc916ac5383f186574b09721160871348f28428422c24a4e48457891127494584a906713323d111211165d81ac9122242a0e0de296b6837ab22525443924a29c88844437ad657d3715f15f58d2720e26e4bccd97723a0ae8883791157c23d414cc2849791d4ac2e4c337cab)
(k 10 21 0x9e8889060324e842845a223e888a8615f5b43e88337c4946f9760f24484592e618445651264b4db0db2341660ae8f28f89f30c4b48e8892ec2ec8314724627c8d0fa888538a89411160de444992ed2f0bb0832641e441a820791c4b32661bc3ea0e23ca50df15711a0966f8a52ec2a56509f0a5135224a2976888889222ae44430cdf264224528772745994912655848c639290ba23c4c8a32946d893099152558912bc4445a4918db2ec438889452ac3e88f15207114e528db15627cb302649794a5d8b32261bc3e9330a52bca4a0e28c6f94205526406d2653d22a5742651d25a558cd8db13d2ad4115d1463883f88507723a1f4428bb20c4f81f43692110a4b95e13e518db07d0552ae574c09320fa51837926474475492ac2429992b4b52511d1692ba27a8e9324b44f5410991c44e94211f12e5192550c13225c1bc8722c4985194725e528458560ec918458b604b2464f90604b9431063193222cbb042aa62a69f82148b266574b09254bc4749787d2641bc9789fad64b4a0abe13324a9095e27c54ca32ac4bc9293d25a6da0e11609f20427d592eea596b2560af1bc4cca5ab25241225449e84b4bc959311862faaf837a3a428ab87d20423a428ca5589e8a493d2aca114b05089d22c3593e2ec61a8e6f9720312145084b89785c90a1a448ca1083444bb08326c25e439460a321ca90831361ec4e91d0de2345093e4c8458a3136578bc96b2464cca0844c9f55c23aa492106d2852f03e9331332929a84b13e979460c209913d10e4290227d572429282151313eb282664f9235f4939532de0ca22c5449f4744744f09bad649c99a5e88824a4693d0408694949d0a34743e90a2fa1f4518a9444a095e26624a5244684d31e4852f179242494495571411326154948c8981491327e54d07088a6a4ac2a422a4a4fc9789286d63c1154909ab591e5581fd110792ba2749e94355c8f9866284bc9590e54c1f49799525225e9e92611e10eb683e8c64f45792948c146c181f58318c2ae3ea5228e48c5045da0e4383d8a093628c5dabe03798e3ea5eae84ad2f176538438919364ad330df04ba8e50ca38fa37c478350de1646b09620c584a124c12ea392510631c538b326e3d95f06f2ec2ae5995358c8e92b18e23c7b0b352c578af9762561763c8c71bc1bc9315329641a5e26c31c478a52d644c9286b1520911ec9707b23e5985095e0d65c89288d12e4752b08324a2e489833a3a484bb48c9913f23e2443f9251be5ac29c7b07d26c37d1109117625c1f4990f60bb4fc3f94e14a4d9060f61065d89b083444650af94a12ea583193621c294751320e223e2c8df2cc47c428ca0498fe4d94b2a4484bb1e4c3094a7a5e4468b5ada20e544a4945145266a1899a7e26a9e9290a115e9baba31e4545151110a20c9e8934941fcc336cc1))
(br 111
(k 10 24 0x87058cc34ec12e9d90e13c4190a2bc1029d9462be286ac859a9610a9d96b2ac10e558da1862849d0ac977215210992341a452c9d93d146328468aa4849f0ab11625a2454b2764f8c30f62ed470a48f2296aa85d35a514928de2dec785dafa25a4eca392628e1654ecaf827d7f51d4b1474946b028e989252662ac9f52d9f03c8b29415ad4b6442ac3c85d14257c4396b60c2142fea09851e4164b2a4a2c61562cc9fa9617f1d4792444c4b956452d212f42ac7111e4e8990930ee598670da22c3f84e9062144b8bb18e159494564ab04292527624c2455927c4ecaf0932b255851d6559cbd18e3c84588314259c52cb315e2e45d0bd1ec0c188352cbd14b4ec4b93e284264bb04fa761bcab126438578ab0852b24097d132176a389328cd10c328e0508ba4f84398620c558a1894a76498a3a425e8812a42ac067274ab2f441812d2aca194714727c235332f5590d22843e8f21565485595e0a917a939860548c2b69494f452cbb0612e40974ecb911626c2e49d94213e6894b0b92ac52c1064f98312622d4712d262ac97a11a12c559764386184c5472662acb9484d504491a28c28c4fc8311a21c850a91271acb28ae1bcc79770a34f42048724214621cb70d19129790a34e1ac9084096528c5504fc890d09121c9a72144444f4af1164b565090aaa2a8da16b5ec44844a5e4695623a5dc4453b5d45949d0b717714b5ac4859b5543d8b5b2a16b2a2b2a762de59450ca32425582dc8508751c4acaaa7614b2ac518aa3e8544890ce17422495ac61125789d94b69d2f04bd6f4445baea10a4e93218352cd38ab0ab11c1941946b0871062224583eaa210eac89593b4842845d0a14b4855942149d2ea6181023589d94621c5acb72ac21c8d09d1421429084fcab1162cc6b30c2ae2a22da44a566b4ab1421cc4ea5e8a8548ab09595651d850712340e28e88eaaa4a45553b1e41e45d0792763a8aa8b7276438a3a420b92241c4126b194b15241826244a222e42243921a558548ab5e44e90a10a4448d0b91541e4418ea2c650a5e09a1065582ac489312225242a45e445956c2858d1124c890ea4285493aac82c25588e94724e4ec79142156e282e59128651da1079174c78b707121c90a96276bb8b5b062c22f2c290d0911d4aa89da42acaca16e30ca8848a76106143545911514dd2f2c20ab244618b7166908979428a97a0932ca5548510e2bc3a822a9ba5e5e8ac85ea5e3884dd6522a554a48af14b2f4ab0c70a32ad7f0a317aa389b84ad490bd0f69b8a4aaa428a4a2a5b852ca88610979468a8358aa51c7d10a1b54f415442aca4bcba9322744bcbd2e4d10b9025cb90b952c0b31e4c794327eac97a2b251956b589e94710618c3d9760ab2e44dcb35dc27e0771ec970da2a431888854ab2559722740fe5c8a9142468438509564fc4e9a21e42ec548991421dc3f8872f44d826e3d8ae0fcbb84f47963cb30572ee578889310598d606cd10ba21c908a324d3b08908d15e1564c8a10ba1ccb90ee2746884394626c21c9588886f1114acab08d18c21c772ec234274ab1762e4548a3073284b303e966234508a91362ac4186314649a5e08d1ac5d87b12f26cdb81ad2f0c2a6e5d44e96d52c4d85092f524b30a32e62045e94d4fc2da258730b61ed470c8a7e1dc4d9375dc5645e8870ab4bd330a918c29a1125c951292979472429596e1650a94a46443eab20a95645d0e63c827877142444319a321c25cb902f9662a42a4b91310b9284771060e69fa7a10612e1e5472ee2eec8a42619aa8f8e9)
(br 99
(br 138
(k 8 18 0x11f4ec9b9272ee10b242242a593f266ab8aca462469e8db0a51a22f47091e04890a11e234712de1bcbd0b92826284e8973451312329634441a6e13f4ec9b94649d250c51132a42f45384984cd132f422ca72842844f92312636ca592720c8f23e276294a308d08328cb90a114a68a5e0fe2341069289f89b15e3e87b14e9191f053b120fab9a7610e378509230418fac18c191a126928a70de9782be2f52f12f21c2f51348c55c25c55c998ba495134ed570ba1acb6a524ed2f12e25e0a155c62ade4389797a12f2842342342b90e2d8ca10e1ac4babe8584bc4bca124a25d0b26637813691a5e9389794b1422ba5b49d95f2c222c9793321c22cbd47ca50a71a22e48f81dc3997a5085385393a08b174a11f447d0d113294294650de09344c5fc9194a21caf93324e43448443a3e4b821c8f42cc31c236cc109d25e09d24ca926630ce9)
(k 10 23 0x1724749182c5074b4972a22a43c81f56508b8f247c689330792669188bb4a8e863cb687b1292849ba3aae89283ca0e9681f8ca06b52c9288f9462c447491a8a20e969131b64b852c4b91322e92937142174918b1943296969794f4c104ba7657c9791709e98228c9784c9720ca13f2e45d90a083194d12c405898283a762bc3ca4a12625a589d218220e1f9171a252a3a4e88b88b98224c26c7b15f1175ecb911744c0da23c4bc459250d61724e8b113d4dcc10d128c48c7929426614e9288b2e4854741bc6893210a7491a14e44420e4694a0af234598a714b20e59c4f52307914b4b48ba5e22e5194a6083598612f41c4b42745292341c2152f4ec12e4295d07b194b189194a18635897a6608d12c61a966084289d2ecb10c3099a7646952868e10948f241c3043e8e110726497a7a23c22e44a220f2182574978ba44c709231125083053d20e444bb0f24dc5e4470b61bc468988ca6345c820d2f0833a4889074b42469e9521591cca381ac9b14b1e45da5a27a56452d535ec7088912f48d5d10718229622551226a6b0a4280e96148522e968e11420b12144e8e911a28494982182a8a3a052917305851112c4a6852a5e14a4b507052858a2210a97b0ada99543412d30c9193a4ec21410a418d6083ac69e93716d52c4b55714b5847912d17f5a4a8a1a0850f29e95121a10a50c83a5a58982b288882fecda2ea194d13254cab860a460afa7a91832a9eabe4fc3da762764995341c54c08f444b12864f52329ac184f4bc8992ba50ca093341ca9ace24663caf8c352c10a588429821e454820ca74b4e910744d45027641d7b2c42a4e915f51c9788b8e617b515131c24696501c49d09d2c4888e157415f2c4a58a09d24e93f27aa2883ac609d2145495e13b2c41752f12f45c2c4e926e54c6854b1c29682c4479330fe6195328e27e8b883a5e296899824183885d8a38f658860496a2e5a565051cc344c838a50fe2bc9d95f52c51d2f089986998e90851821829693713a2444b5710b12e2ae9411c29e8f29297a0e11628b841cb12264982a87927e9184ec9914a41ca284785ca0e3d85e8288f69282e49912525e5e92607b294418a11c25193a2261069282c48345c4b8a12a448c0fe4586f11e26d1703c9324942648b91625e4f53b04b13722ca30a093220c9b08f44c359260379268b89915d47c7b0991171269d89711f5740b23da4a0ac44c92a964cc35962384c131453453507032a1653452d075942c483aaa28e41d2f10750c554a2865116748065555132da4dca19951d22aa5388983e92341c41d7f2862165393715d3a5451e42a451cc11d20915541f5071d24ec988bb2142a683883b1e2467493f51454c918126578fa608e9154831721071075949194315452c9d971194748bb2853d01291728251c5744d0a704789f20ea5827a163e82bc8f14e2644990a29624c652c451c45c4ed4720e58b0e4dc1bc5385391e14e5d84281e88523c9f15ed08c09d23c82ba55cb2a8e5a4b684994713e2a58f13709342c5d94e2c6504a99650debe8f22e53d2f21330ca2647127462c4dc9f15e05889f2144d8991222a58f15e0fa1284f93abc8bb89f0c124e2bd4720e4dc4ec93a2ebf85884e93b44ca58bb20e9f84f93b2b299852c99a0e3368ba5e22645c708a991711724c9d8a5a8e3e8a28ae8fa2744d1333a441c9d9729e9069288f93505484f54d286a0932132c69232f24cc132a294329a28e8f889a1645d5d13f28a4e85c92310644d353047084993e02c50b265130a2a164f4b914d45c15e2ed132aa4d52341c2e422c1e54b13e2ed132f427627e1bc9905489d1e4bd44c9b9270f62ca8383c8bd0de11e26c930b12a65dcb182ea7e41a2e12e0f2548b942c1461469d91720c4b93e2ae20e42cbd1c21464f95e9289a8a10a590b0f24caba0de42c8397a5352f31521))
(br 150
(k 9 21 0x17a5645ca3e30caf861a4e1a24bcd51b64ec4792549cae8e126a4ec4393325e1c24d45b846a5e49d0d10a30c9f9371aa2f45286185bac628c2dcb59a32f65249f92b13d1a752c9f8a683ca962ed6b30c2f42aea59164accf56456474a6a29a6880b755cbd2f628c5cab233c7488714b57cb29814cc1f4434574a510d5ac8b31e0a32344e8d52cc68a5e8f8a581e4a4ab238633c33d6d1a23849da9613b6344ecaf0e152d3d55c2bc29491063d572bc5b08b1cd2f42c07f284838e12caac8e916d0fa388ac84d8458fa2855515d5b46507089359426c554a59372a6b2ab242852cc32564dc41d175145d420d0b041a2e15e859724cc17245d6341c23ea38a3a664bc55d0b2fe29d593542ec172539593543e89f9864cc70a769080d64692f0548ea90a1641c8b86d067a8e4fca1883a5e4dc9593b01c4932bd0b1471bc5fc9f96f0f28b9152f45641c42d12e1f4488b90974544693a0c788b18f2bd0b55c978bb1464cc9f92b29493a4a6091d)
(br 96
(br 142
(k 0 0 0x0)
(br 138
(br 143
(k 10 21 0x2bc1349b13d4fc1366796b17230c9192e266266458de27e2e4bd9421724fc99a561334f54904baba6345e8379465344399e10e5552327aa484e8fa1426181d24e89714a468e2c893d1424844d08d17c3542f643a4610e5b94d11613a2aa4386b33c10e4b9865c8bc8468b9292ae84e9421721f54d1912f5a313f0cf22c0ba5955d246508ae88d2bc5d8a1891a9617b33d3f25c282a58a592e14b48c5b9763785094b30d7f56450c99a6e13f1a2678a516e15f5647d09726e618afa662b22dc33c6b24212e61a829384f45c92105e90e484a10e91422e57f30c388ae8b907330cb70a14dc6f4ac97b21a5344982dd4d26aae91a2d6346998b91423449ba5eb184fca69461bc2f4912862865d4438bb0debd84ba421429785c8772922ec5989727e99829603aaeabda7a48c9710d194d50de2f44f54325e6884853d26643425c9d17a61a762964bc1f421d2f16e15922c9a99eae85748b17637848d5d26a5344e94943409e458870872424b98609755cd55b45244685d30227a3e84f595045aee15e9da6e0feac8a92f42ba5e822ca11529b88d0ca1dc5249b1348685b830c7d2a430c9708d28c5f0a49374f4ae817d590fa6782aa1a6281f41fc5d94224e4bc459661264cca92f45759d0ca0459265e90a17a2448d151292868e21370fc0fd491160762348683e8be22cc792b21c3a82bc5b8fa284bd13313b5043283b9222347129410e5287519e3549dada3c84d84b90e24c938a30e94ec2f428c4e9021bccf07f10214614a2d651902284578fa14619eab87f184244bd9271bc48413b21c7d5ec97952123584a692f2ae5e89e2764cc5db460f61420534eca58b92045e99e1264f52305355d26626628ccf1f4308bb2dc2941fc6b0f216c55c971760e6909869f82f452d571761769098617a488a31b717617a61a66176176908de3b85342f45b56b4bc61a962b25352714127e4dc9aaf616b2f45dc9799e0cf5645e8c326eaf82952f6541e474b0249d3316b15730d6322c83)
(br 147
(k 9 20 0x1c233c4eca1186126ab92b1fc7088f27e4a42b22e8e12bc6d8a5a5e504384bd92f24a4a4a09514eca52925946a90d18a2f450cb085ba5e27e538b306f26625e1f897a4236cbb16125e2f49fabe2424bc930a127e4849d96512655c9716108d07131eab9371360b21f5611e4585430bda762ae5e96d2c2908a1a7a266748db1fc4bc4e90d18a3524dcab9332921fcbd2be398266b09571e45442ccbd4bc5d53d03783c8fa4bcbd4846d95e013c5d89b5fcbd13a315212da1aa15e5e9b50d55b4538f20a763d491570291062743892127abf899a5e5b46b23d2312f12e0af90a5b8a714613a6182565288b0beaf92e1835fc932de4bd57068a4607f2746a98624cb78db09733c51a921164ac14cbb1b65783446787b16e418af2562a44584594e14a2bc458fa5e85e8b711e2444bc4b92611e24c5295228c14a618db17628c7712f2464ac5d8db2bc2f48d08d27a2145e8389526a8678933147907f11e1ec4fd230a71761766194b5ec57caf0c517a67853a5e18633c33c974ac30c8b28513)
(k 10 26 0x11633c5e8af16f15e5b49a94d0af5944b8fe17a2bc91276a584ec578bda66266678a0b4e13a39ad61355856f06196b31e2dd4b5351316b2669583ca8628a5ad2315f58c0c32562cc5babe2845e8874cc2793708d0c31421889714611c4cc4b8ba2be5b84798f1cc4ed6f1268986188f061abe087294598a72145092e19c25c7309e2dc49a1604b92b5eccf98f44c29c790539769086a8bd16e2954b03d92eb393348c5ac18699a765fd590d54847494b33e2f4618a586b2dc2844948d2ed230bd2665988b2de12e2662ba525231262fec5891a763b85b89e24613b25d2504f2ed7b12359c52c8b13b5bd131132ce5ec498a495f2ee2dccf93348c8f1130438930ee4b8bd09730cafa462cc1748b16ec78294498b7302ae97d27a2f4cd98b14614e30cbb1164ecb7a8609192e898c317a2dc459332de9b852844cb708d48c50abe5bc708bd09194a21cb78e167c12e3c986958214418214a508530d5f14224c972fe1865ea163f85e84889311a9188103c86b48c1e446a262ecb713b2664acb282c2898c65ac9986b2962dc5da46528e1052d235ac2be918b603192148c5b0d612c51a762ec2842dc8d15f25c99a5622cd50a729a1061d24588f2941f8b312b2f470822c688e12464ed8f06b22695891b7e69c4192606aa264852b14a3a49e93734e2cc6312b2dd0b2bc0af09e92e509aa11a3e8958a11fc1ec9d05b15e6287309708108d3543e90d2bc4e9162965ea160e622d3313328ccf55c55cc1840a5618613d30cbe89d8ba5294d18a2da30ca6820cc360caf93a1764685657711a57cbd04ecbf9464ac399aa63cc08a6a92292b08998932f4cf5ec6d8928a70d1046a96a689da4a5849599e60c1464189613b354570c602da76518f60a320ca518f08d2ec3d92b2dc0d520c548854ec4e8a516e3282e4cf15e214318c525c13a548bb1722765386505d3545b82e93b26a5d49294a618db16124a256ac8f2c884e98313d15e2da9d929174106515212765e84996d0c352cb39590bd48432841aae35824c6b23420c164bb0c30c31fd6113b17a5785d8ca0bdaae3e8b08af9864e93d25c574c50a08fa46852961161214468c55d424c4ec7f0a530c24c274c32965fc970af92e3d8a596e1525da4a08d0ea5d8af05298629cbd8b619455c468c34ec508c68f611a959aa8983e8a588d1fc494a595e2ec4953d0a115e176998d11131269285791a29c9e97a1422fa3e86509b6742b23eada1512f4495494f4d507d2762dc0fc524632b24ed5f252628f2133155494ae95e6da463841aa4f5234353f0c7a160484bd4fcaca465ccb7963141159244b1a165789f9761590af26c2bc5e93f2ec57db9356918ac9b652c459634cc21a0624850b2bc5093f4ec28426e63c2352b16648450a1617a18c49a4657835a7e13b2bc59cb74cc234b68b92ed571460a322c276419330f2578468539160834ec46946049922419570b63545284183708b11a48b6e28c5bc2dd3314a9a8174171e4af64415e4cc8d11e29c5db4e2562eca10b70bb116146998a71426a89108d26616e5093a3065e8e625636c4fc9596b55d2344d2f)))
(k 10 20 0x27e1e4938755141a88991f03c97622c598750bb27454a0e0ea48d9519415d22ebf93714ea294211304d84283a8a11315d41d45093654d48fa1bc850a084191644c284bb41d550bd8b9a4658c1955528e4cc3a94ea18a28a290a284e91a11362c49993f15e0c626453843a660e630c13aac9169383a8fe17f0e49f97619e57851d2720e25e578de22e2a629685842a2649caf1c21fc9320c2c430c2509912c2c42692609a1621c84b19424415e47842926594b11c42a4751e424e368850fe1a927e2443f8fa5153d0652caae8710a71221949e872274b749451c89852c8342cb78b715722eb28a38de1c222e47c9f8fa1175545d1250ea268579263a4a3a7a17649ca15341f45c83c845d4d20c45cb909711720c45cb90f22e8ab8a0a9a899370b116e3ea8a2762c4708b726a369551450a3aca28e204938a91769d8ac91355c134975343845b8af14725c7d0f2928494992ae28a5081e4b112e49841d5733c33c535572bc15e418b926e5348991724a1ec5d90b2dc2144bcaf13a708bd88b2ee4dc4d8bb47d5d08109391314d2bc7d26e588299721725085c84b96237848c8322e284858bb2dc2848b0bb1472149183e9262763b824cb919547c4ec7720c0c63e8f217f1064dc3d284990ae92544c25d0722ea286793f15e70a7a628a088598609a8b82688b0e4439691325c82c9260720c824d9510445d4504d0e65145785a0e62149396f10b2bc9b86f23e3ea7a17210e22c7d22e2e8998af24e594ab844c7b26e17b44c8b1b642d3d5f441c538a588b44c51537097b1a9997a107061916898c5514538438fa4cc9d01341f4c326a5651f1574954d1071632e49b8d6a1619e47c99a765153d061a9a29cac97d266494a28db49c2ca23c57a7a55c5953b48c2ae2aa8f90727e9e8ba0c548c679331321ac5150707d47c4393a4b85141d5132f45151717f4cc45c6d2ea2820c361cb2a8a6a444c91b2a0fa9ba7a17a2262f45191716e3e86d276928f224a5342844cc2844ed3313451a7a2bc105596542e86d09294d5645097a10a5349283213d25c2a49d2c607b2753f08513f2845d11728c4fc4e88f2ec504af09d10a3682ec2684ea4a388cf19d2bcbd5142161b6c98ab91352d3d0da0da5481b54d2ec4f44b85d0b4b90a589fa3e58c7f2ae4bc17aa5a6617a4584388f0f64bc8b89728c1cca08972bc7d20cd5)))
(k 9 20 0x6041c21fd59057ab23848f1b64f42f52f4952305489d1c23148f14a36d2729a28c0de2ac1bc0de5e88d2ac8923c9189194e36c5c8a50a508f314244ab92f1595049f9212f42b2628f617251a4a0c3274d144c4bc68a3e09089084d1c450891ac25340dc3c9212aa535415741452141baba0e69392b2429281c4ab13629c509a2037a5e9983ca4a3446b11f29a22697895ad61229288f9a2485892f430c30d492822926885192320c21caca9a15f55c3452f28230d13159226485253147096e0e118613a1566883c9861bd4b0a71331bc68a5e17230d21068a7e4847094b0af5b49da7a14b524b087106f29213a6193d0be2ea2bd3314b344790a0afe9782f57f4841e56d13d11a5c8a749c4bcdb48c2a44e8618a71164783455f2ac14a4d4ab16e1a216e4093557c6d85393d0b949468a462dcb094b274b18c4ab20a32755f0891b49e8f29f855d3d0da1525e8fe0ab956af8db2bc494584409411b62bca71164682c2468871b613a558af29c1569f9a2b38468a72464cc458d10791232f4c31b69382ac4788d1722955f14e2bc6d8de276494578aba8215e998ac85ba665e8ab9a297a2618627a1fc791235ec3685b85588313f2dc7913f30d330c321c978a313b4841a4ca8429722f4559a21715456d47cd5))))))
(br 85
(br 114
(k 10 26 0x52d072542c94926244c262888a0a0e44ca108892a4848a9aa2265884a95711150444cb14942ae10a478d50811b64aa96296454a1194254528a90a510623c5493220e4ec650de1322c4549429181bd4b099354af82a9162a4aa9111be29c89023a4e1424c455252234958afa2613241d23242444ad12f13d1b64ec5394915a54c3ca4e0ca2545ecad4944953f2520ad14a888a14543541bd2548c41c23d2f246454891270c21bcae9511524d4b11514ac9091d4b44ec22620e24d3f2669292926e4ac9786aa460a11aa9684d4546f9522be2ba09129e37a9628aa093312d2bd072fe27636c41c6f19c454524ad91514e9695d14510752c4096306750525266978d3a6e10a4cc4ccaf48c2829293224a4cca9a2612d5642855337d2706aa4653415e988a7a5a1aaa089949c5192b25212d3543e8850de29c56a2a37d5114114141c899692aa4b5210af2fa24e838850a54ec5ac651262842560a72953125e262909be28cb58934b45752322a44d1d2e44b48a93315349c4dc49c47933244ad0ea888888c210a5485d96252d250b115a328525110fa22c998a914922a93912222a0826c1e42ecad44454a4a505230458a924e24eb0a2208b4454926627491942091494b90a992328293a421214dc525112462851d097a2a2a29b92128248c569274ac1332a4d52222b449456ada1ec57d270ad2ba24a54a461272b55144c22625e938bda826a85491e172a889295a24e4d897848a4a4cd231154848ea7a24a172244c89711422c45ad412722954b12744457437d5b2924442442ecb1152122358548ca15a5c95d4952d0b0a4e29658a3a4842351308f12511ab689b0439524f8938631bc11a4295e1115755f48d072f424e2462be938a92c250440a4a1529c827c9115724a1364fa4617249c61135246909aa8a93126624e13b27ca997f05916b58cadade9b84f09b48c6fa2215a27e48d2715217a494888224a92145693e8998614d4dc1b5132624cc15f52c959150fa89aae1022852f055d132c2102bd9332145888a842a6e338408f69280aca9a2649c4ad2f23c5342152526430c264548c30a92b23622d95133e4281bd592b51330a1f49992f48c4c44c94625e26a44ca695a908518519234949c9375040851424ca2628cb092f4744e448d4113e157504379632ce54c458a32bc2bd3b2de15e132a2935262176898a357c4c4429254cc10e928484995052f09953c2a20ad2849f1122655b29e0bc3793315f44c5ac8988705687d17a0fa1f93e1244684729e21c2b44f55c13c4752f484484978de0fa13927d3109e2846d0b64284c848c9f4842b430cb11b457c5b25c05c2b89929e13c438970ce548224474991624f94622a11a2f48e87d146428b58de504af4dd1115708547427c1bd1d4ec998248409334952f0a297a4ec3693349c0bd4949a843a22a293112516c444a31274cc2852150423c52c9ca4a11e1f55d077504cf93312531e54c888634bc1763b8575fc2a457c9727d2309190a266ae88b12344c938b7aa653c484a5a5e12563c979215a425450899952a08a5a7628caf41cc5)
(br 111
(br 116
(k 0 0 0x0)
(br 131
(k 9 22 0x13316693ab212ab39290c6aa69093d14613b4944fc284a48672ae93892a7621cb959499939125514a69410822be49c6b0794c44397a0bd96757d272ecb585b4b905ca764c4650d12ec498a9852a765ac988b5ade5ea3a09c84594a9297a8583c8b917a6a82b29390b10e54c9997a4d4b58bb4345f4a893f13128408522d0b5dc2b29297a2625849e9aa2ed210ad09504aa7e5ec69c909165e852946276358ae2d65986712e2864f49d96b0a98f20a12753b122484bd1bc2f4b58b93444ec9e89daa24242fa4e885aea564bd21c0d69895930650c8593d2764fcd51768fa9614b4941252724996b2624cc24c2549fbae19c3588747c4c57d52c08b47d4b2ce3797a17a6a8af27a28c47cbb05b48f9330de5d4a1aa64fcbd15e2cd2155412a93856a424f48689e9424a4c3015c8b10e27cafa9610eb384c53b1bc4755924210e57cc792726610e07e90ab210e5284aa7614a4eca308712a9a97206b4ec508a32425782625ea765980ed671165d847d31098a3a3c951282284848a59594349493d5ac30c4a8cf8951525e88f94217a186a08f22525c898a426a82753b04ea7623a4356b26a0d64d44986712e468a10792b420850916a58af1762e45acaf89391f1bc9a89aa724a8af90e09352c4f9670de07aac89d42c4eca33452d)
(k 10 22 0x2244f4ac86517a21cb794313a59cd11422945492109502d2f4318a911627d2f0bd2b4102ab8bd1610ca2f52509343414a5c8932764953112f142564a893b17a90810a8489d55cb70a52b217a9298613d55c2dcab8c34a4869aa0932f4d1054cb92422f5571aa4c56f14559c2f6358d525e1e44a8ad0b90954954911254c142644b90f2988a4a1a2761e4d1052893494126328a531e989492f52752c0a9aae9293d1252f424a5ca422866a8abade59d4b2560b927a59c2f48b13a3626a8b0a1aa592b49c17b254b73456910d27a54c95943084aae13e2ae2788b2de9285ea1a54d4b0b727a5784093530c424d52ceaa85e84a8408be89da523429892f21cc795924e254b91a215213a439672860a16252925e5ea9631a8884a95e25630cd093d2b2aaabe14216e9e9310e22242dd0d0894bc26a2156706f256214b28959429e89ea9226aa194b13d26a57d2913d49c928438d394a9885649aaae2a4b3885484b908d0ba912494a192a68810e459592e4b79272ce4bc3384a92e10a358a89124845b8a10f2274ad038a5e26288886897ad2c68b3b2210d5a57512b14ad19210a8931194a1845a4a10d2863293124d4b2f52d0792b2212488970a88aaab224e9081f8908aec1a2250c0314f515111254455214ecbb8278b314604f4548b4bc26622c6d47460c54d11424b913d17b12a116518970d6889332765483451d22a2769e92111d4bcad04cc189391e445ab2454bb8a8921044ac64ec59a2a4e52f0531434bcb08952224ec99a3a5e85189f92a1464686ad092222b24853315358cb914a2744fca90ac844aa6d59152666a8358951522421e4b589d2126a8d12cc2844a93115313f28cb91532226889aad64757b0851a25688e888ac6111565332f65e96e0851e4d286511a5a455438aa2b8929272524d08892a225615a1c52f2a2cd961266868868614952aaa4925122308448a524a112aaa6212254821c4498f22c684492762dcbd824aa6126a6a160654c44a93928430e20c934842f630817a308ca10e4bcca90a255512522ea694545552241126444a9162eabd8295752aaa8a1614a5841ac852525d4bc94924a4f490aca14a4a4428b2a7a495631d74fc146c7842d6529a4a48701f89508512ac8aa61ac2051d25231e54d0b03292b2157d1bc1b460c4c881166428950a9b062cca92dc1bc21cb70a35ac2152512d092e40be21c8105ad1d2f44a92b0bd21a4ad2f1bc4744a92611d54c98825553286564bb25ed083289517a4957d08497625492b1e23a22d8315523a534ac93d037a6e3a8a4a5e2ca4bd252cc54c9296516b2ca1124aa3a564b90952ea494b289589588728d1d159434b71af1721665e93f4ec2625c8950f22f50b34418f12a2cc4e8a9afa8487917a37886ab20961221e46f30c2ed2f27604b8de5c8d117a858858a91462744b93f212498618951661e4a50b684a53f60cab83b2562925d4b342430648a1a04aaa6858ca4bcb73554b08b19101b50b11c871911ac644a312a08e909720e23c89a95214b1311e56b2ea1315acb91554bcc08a894d26224c5ba1628489046b22224ba89542424213521d530d628cb927a2745289097527a508ac9212b45451d2d6b28a190b4e4296a897525e2b244a1a12a044b3a4a89347433a4e49542c42d65021cbd52c5185c5554bc2e4b708b42c6512f2c6594aca6a056aa6bf92f4342f48592f13a929a20d128c344b195126228c99ab22841c41c454a1a16e6884c4688ca85832942a585085caa69e885884aca9083190d4bcd54b51f)))
(br 132
(br 93
(k 10 21 0x222918a311f16b4948a883852d1f50c90a4611f48d552824d447c9193507e0de2da5a093a9e91a225684e8234548552c68889d14f2b422e5091320e15a3c96e15a37a7a2229c8a193325615f41d2715a9a85789f91a4ad4511f20e86811eb28af41c41c8eb02266b592b31e5243782d849483ad23c8870a192557c8381dd5f2dd33012d5f56419cb728c0ec0791255f22d9b17b63c50cc304f2daa992147d4b10d0478bdad24fc5b0af27ea28cf91d4cc548bd8a1a7e27853d071ac41ca0a1aac837892ad24cc15f1dd1f41c4954552c092a3ea591d222564a7a664389f94544c2f64ad1d22e4fd2107124223c3591110e142a58b4a2656a466285b893a2e4944695909e9752dc4e488a2e49c9a95a22e8681465895a50c2b6b59172864ea0e2a62d618a5b8c78c516e5685ba2a8f817b4751547c4b4ad57c5ad4f04ba8649493a5623c25a9f81dc5b28a8e88718a5dc2449696e23e86a0ea58bd84789996e0f24687b0712748998a2f69688e92545415e2c50723e11a5ba1a09531453c8d2ba4b489a2229641c0b64b89991a2964888e92a8f8ac96223eb9883b220af96247c16d590d24557b1256342c5692669681d9422668885253f222c189f891222435132b523344266444ae9152de8f8569112ca5749a835a2aac98304cd1f2b49f87715e535210a3434484ac93549c0ee9382dd1f4fc16e9f93514d49caf20e4451312504b0de12cdb9465b85b0c54851f046a3eaf93516b53ca185642dd7d47cbb8a9abe22d3308fad627eafa0e15347d2b0a6aca11241cb2abe2b2146a9826625aa65ba3e2a66198349c03587e0b237aa616cafa3e56a9612744c9f92107724244c86a3e8b84cd4f05b47c13ab493310725629ea5a8a18a194309810c511a6891149416d551e414b4fc244af20e49c7960c52d7509106b11f1225484f11f3454b0ee8689985ed4b12234a47d33434a289583b831922868a490a2a28fab205b14b5148d23e2456d09fa4a5148f83894b5249d145444950792aa45441c93a225d445c9f8235330f6bd8378378e252c5b9228f95a16128a2b53f14b244838b493549d130af4852311f2662f69192715f25651435823e9993f48c6713312a2be0951f05b92a48ad6ac8b5841c4aad62b633ab2c882a68f84f1164ad3327e0dc19d2705b41c23e1e56b042ad61ad072445bd4552c0674cd1f21c12c0672dd6b564a30a906647c23e548ce4d52104796e48c8894f0de17290a2e969aa09d2dc5685544295a9688e8ad4944950d12d354e1)
(br 86
(k 0 0 0x0)
(br 87
(br 98
(k 10 22 0x33c9326621a959272a62849a84dc9344c27a284448955844680d26a0f2284aa9230774541dc9d262072ae83c91a428858a583d0635652303d44c44d8f282a284695d26a2169eaea10a2750d0b2a2647c8a90d2164d444c1855d262a083688d1151449a95921a9186a2da1f442c95a6a1131b57d2625944acac9132424c49d11309313a38450a460f228c8d12b42d4503c92a234368854347101ac8694523a3c94111f28c8907d0eeaa8a589ea6e428e103d01513d1148e84e8d21b4868f206b1141ea824a83787713620c36885285392dc24625244c869310ee11a1f49a895a2a12686a46ab84a8710c2a082a2aba46b096e47855c47a163453510b24cb593352caf86f2562269f8b584b8588c7aba4cc68ad616b5746b089ad698aae11e2743ea7e13a2969fa3a0a931e9f93691857d1328c21608f42ca9a6a60cafa9612c52c6f49c1e40e2918e12ae3588d0e16241acd11612e453c91a625b854c859261bc9884b13d07142c689312dc0aeaae428e291a6e0974cc60c932161a25b85645893f214565611a244d2303792e162ae8a313d4842ba9096e11668a9616e48c5185b8a989642c2152329e36a628fa4a22655cb692108591a1f5250a324aaa817d25d570fa4684957d44c4a8a2ada48493a4628a4dd1515515f14689a6a2a61332c49088f25691a3a13542c6253308512e4cc33a263125ba7a08d2241f4a9505110a28858d628286a9612325485ab22462749392b28290852d5710d4cc368a08c69394cca890d09f95d5845055752d2308d08d47c48c6d5d452c36ea893948ca0a4e29e272a585147148c5755542c47c4dd234847914b282518a292508d13a13a54a8213a9089aa6244429655c7948c34a261131b49a83c9370918f24c4ae91f12aa583e9ab1060fac99331332aea5a26079564a327448d5521a6884f84284f87d2341c48b44c1b4a31274844a81b4989412ba2354b5b4b935415d1bc27ad393926a49cb2ada4fc44c9f0aca3e4fd8352cab8b587e09891d242a5aa653cad9571534cc4d498a4e6784844cd135145183e89d2d69a8a9a1a4f5410a9830a66a0860c9087249c5050d09d4d49291d2f615347454d270952d68fadaa58898465b84292724a4c44fd1319ec784f51f24a474aaaee0d61dc2aaa5b5e5fcb984fa3e63c1624849f1210ee1f58f12108612cd509f2140ea158b62965ac6b12631e47aae0be8983888911a21437af60b15f54f14149c47c4c49093513152d5713549c55d7b0bbaae998a29335048989a927092aae9c8909932f6a28a5a824cc2754c23411abb86d13e16c5b49516d48486aae44c6348d07)
(k 9 24 0x14614b12d12d48cba9a214b47d4d27a14d47c88a3a2749519f13a508a08512a453448cd127213a508851528996e33d1511a22625248c5b5130790fa5492d345654b47914b14b4b4711b455454aa20a20c63e92d1843443459f0f2544a087a3592a09c839252b694d14d14b5545552d1b4956241e455416ca9624a491a12124e48c2a42ae68a5a8f8a688d44c955cc24d5d12d21425a688a92825540ae1151e47d34451885242ae88d2442a5310d399106f2224d420ca31163689544c07aae854d131f42dd0b13525420e3e8688912548f97d082a6a9611f5b541015c9f1260c5132340a41e8a591aba8ae89312a09113e1574ac8f93124e5056d07d10aae8d61054b0952fa4693348c23e4a92324e42c98835816ca948c9a80ba1628c83a962352d1350968da1f45342952c54d3714b12b2624fd2d1551f493a46505212e42aaa589507a234208a6846aba898a32641220b2388fa091a4a3c93926a52ca692d2a20a2a08912549893a079036abaa586b0b728c42c938930f2216968a3274d1242214468469322a4a0838a6202da2641c6d1411f41ac24cb702e094208a909e0d63a921083a425ac898b71b54b09f1266448d2e4cf354020ea8a4e214a08a89412a4688e24c4518919332262a415d5d1130f249931244b70a92344c9aa86804624a51a3a26c8591111e689621391073449d11a494e1))
(k 9 19 0x13704b1f496a3e45ca324653c42852c8b27a13554c2429a8a113d13a499168384f14b14149c5dd3316c2aeb581444347949c10a8f90b594672aa9280f427916888a78888751131c41e49922d3724622607223e4984f818a3e91838a22838a581b92647c8893207148c505111324792e14157c6785555925224c52d1503ead624d3d47c322888838aa89aa72142838daa5a2631e27c9f89e8c0855c4b5acac8935f4a187547c4e52b4dc2728f8bca4e44c55c8f8988f292a1a28247c368499414f48692745ca331448c8d08b11113c36842c91aae8b88b2be55491aca0da8f911141514c508f10d25a45a6610b49caf8b609d22c57c4fa5a6184b4459724344487906d26e6299e29e04f22ccf2cc0c29086b08f9210b6275233141dccf10e1a4314438908f233c930b944447c49911242ac85652d12d1e407e4a896a42918870908da8898612347c868618b65992e1292545c8851312744896e15715524c6d222126a08c08971720c55754b26616e868aa85b972a68438755051f0b90891721151f4b40a6a3e4991212a4191a519aa21a33ce1))))
(k 10 24 0x56c9285b92224e8896b27647849c5b08727a58d4f1bc49c6d0aaa22c78518c7a7a6a828c3796e1272dd3d3444f53306f27a5c8ac8938a9434aa88697a2e412c37a7a4cd2f143037ab65ed5f04aa8657d270b9175444968a1ace49c35a9e2be4856305854339e4342b53d13b19d4f26661c4f0a78b90c52244f24e2669e8a194f19c222b1a4a4e458d0d4bd41062aea23c9085b52f1025650d10d554af850a7a50d3f0afb6e15a332db975346544c38b5a76ac98f22e061d3321d4317568c68d733960ee485bb2d62be9daee0de9d8c55649e8873025ccc797704a8a495aac8a310e5dd4324206728c5654313b49419d7745c076bb96e266af9575ec4ccb58ba8a4a766ed772429f85b89f9432229d95725ea7828d1117b494a694f2ae50d2713316e16e3783ba4a2f607122cc512a4fc4fc6b5ac22d8f12526618a5685692b5b52f27615a2549983c93b27e0f24089da429290a2564945b93f28c25e5696b08a28cb90ad2d6618519490a316e8e80e2519022be5b92a29e4bc9393b49449cb934421c2f6af8a62d637857d4127668890b1e242618378b68ee978a19330f228c3452f292958b5a7e6aa962ea172258688de4f4938a8ab2294468978928e22349997a24a16b2f54b0bd4f40d66892a63c43868a5e27e2f5170871bcb70910a2254244b90f2284850da96e4bc8b885135274548a528c29ea08998b5922ac8929462966882756b1a29e8a1836ad6c78ac98614655d2f0a8ac68b9aa96a3e08d08f3152f0bd05318a36d3313f29cb70c52a447c5a52f4e45188f85688f9571225b96324e9794d0a311f4ccc38b9a4ecd93f34447c978528b727e5ea4a2ca5c85b8a511a23e1dc891722442dca9018a5e1bc8f93f1b6af897a6a25e23c578910a34fc458c323e36d2735424a9f8928a68c78625e893a920d11dc2ea47a56ababe27e4d4c79a713523d3b0ab9a23543788b17524e6bc9fa4a4e4af0d117a2e44593f31e8fa9689827444892a865549e852cb70b75ecad12f43413ca11670e222ebdaa222650d2712712d2946d97237822e04f1bca12dc4a8ae891494bd05ca4a5488a15a23c9a91130c484478af056a4e22ebd94527e0dd4312f14347ca496e26615a4849da2e9c9570428f213413a2286f15e408a94942661b49095a2a42885694b09e4f44a92150cc311f2be242ab92725e4cc57a2262892857d5726a978b7046933095abe5b86d12f2e5572b48b8afaf625e2f65b91149c2dc2ae3c89ea422044895a4946da7e5385e89ea224d493823c9a9391549289111d2da204a292514e12a448969222e4710ea43423ca19513152f0bc94211e2f25097a044c6b514bd312204c092f2ae5949a93f5148b98d0bd5f450c89b022a8c397905b1c4998874744f56d02ab6a4cd2d11125a07115eb68871443491d1b49508109522649cbd2442f50d2dc4e89d80c65ec9f9271e45b10e11c9a83c98a1c46913a24a0f244d6517ac092a1576043690e10e1284a8921c43a8c092e28421c9d05b13a10e3681792505b17c8f142ca8a489fa864bc88957142b68aa27e6053313f29e49c979434740aa4a8872e42d245cb712f27aa189d27e29e1a8b914349c4ccb3927226b2922569a21110a24483888d2449d9590914f444ca905c8e22b445c892220da6881d4d122e2242252b0514e44293a23449c4bc939a24cc1b92518618c8b8a911a488d60c892211e9289794f24e0d6489435045a4bdaa237848a2e0aa314c31332ae49c8b92f44416ea591117a4f4a28a582296e49ca19222264ac3d93a18c15452c692266283184e8e24b9a23c86289114e2a45ca4227e2443c9251a26d9aa918e1))))
(br 80
(br 150
(br 114
(k 7 19 0x88a764748a91f1525d8b90aa8aa8f64f46d94a27a3a8a91152e52f02e50710a2b44794a918598a715237c870b924c4bc838b911a2b421c4c4a7266889271361845d9621b616b2b45c91623c2b49b0f62cc6f93e25e28e9382da4647c9592135425e4548b2ba4f8874dc4dc8a93f29c4dd3d09349c9092b2461c45e4b92660e283893a9229e8f81c549474bd)
(br 108
(k 0 0 0x0)
(br 111
(k 8 22 0x8f8c766cc096728a4c44c48f90e4acbd27a09552c21d3d14a5b85ea5e27a5783295223e0e647d2f12a10eb393b24e2da9580ca2223e9882e89510a2522548d14a2222949890e4ec174af887222294949869e9722aa12a1949794710a5349a9721729da422ca2143a85e90e4ac9e9212b421c524418572dc498c789b52c4589711f2620a959ca489514a9e98616e21cd112917a978959311632929e89eb2210ea584396e4bcb90d3a6247cb792f2ae9089e93b0ea1e49095e6aa160c316721d2b29a10e9088d29613e638af1262dc05130cb947c9b85ba4e11a9484f84a9865488f95a1d5090a916612a28e6a84aabe4ec5297227c49c79093a965e86a88708730c5d8bd4a45181aa61a622f5210a5a925684f9a2838e9)
(k 10 28 0x1760bd50c474b70832a49aa0e0b7136514bd13d2ec2f49545c42841c38ab65b49a854a6e5686d93725633c8f89525c5b45e89523a4cd1102969e94326a4587116e0b63f84189f9864da0e4ac17299a2e6a8644d50bd13d3554b42c23e3c84a891a7a8b92f095186748918ad2ba1224bc9b9352565ec8b0a49221fd0b52c23e4bc4bcaca164593b246ab84fc858d522c618e613d48c33ce912325430c23e575972dc53c8b92b57c7312b26a0fe7493d62c0ba52c2d92b2dc6711f0a74f4ad94f26e10e52c9788d1aa2953522c04290e8894d1175e4a79550c34ac274619d2ac9375ec4a45ca8613616e9592926e5c488a3a10e23e4a88fa5e48c254459d2c081f8458e925e4ac05e459868f85cc8b22e67ac62ba9da66091a9613b57461963116282a19574f421622cc3254910d126e4f48591f1fc42c29c7311655d2f056949106498a712a13a5b85698674a4e17a06f50c9ca461590bd4f442a462464ccad1163c86092a12a04da225ea7a5351711f22e2462469391f4f422ead95a14ab6a5e24e52445c9f92713324e8f82dd1f24e23d57304c309392f0f69189192a0f222e49c910b715ab6a7a16e30ca589d1828f9a225e18261972384bb021c55c998710630de21c7f13326ca50a92752315a0c30f64452349c5bc618a58de85848d491231230de2ea7a42c274873540fc3f891a3e49893826d6b24e4dc9a89547c10e8583192249c99aae1fccf037a6621456831986749824ba2a1c222a49c484d184e57b27657d3724e8b88f13d4bca186789709e4fc478d54ac1c30ca2e69a92b33c13aae96e25c33cad4551f04da2a88907304a30b706aa1610b1232dc3f0678baae8970cf216063574b70951fc6f06f2b426628c459aa1aa8588f90b33c5691a8a8216379aa0ba5ba0e36cc116227c18c0a74aca795513d5244f571305230634dc3a91f2523845994a274af14902e94a0c620e9e8c620e9791f07e47488917294c10792149a89a9d208f1e4750608ba468a303986f12e23cd10e25895a182498568b11463a49d1b61075a460972384296a481bd074bc41ca48a722ebc88ba621495d456829d5d29e9c91f26e0790792950b0a74bc9198213b4bc5ca2e50d3d06190b22e4448f15a588e92f442c262a18baa2e222b68c59550b941d0b2f42f48b9d210b22e5e8b91d24e850ce921448c7482ed112f48b885474222568c14d5210919270fe5691f13d0de9b89e94e5242b54d10b4e4388858aa91f09b9362aaad88b12745c9d897a169e8ba272a489995722e4dc5b4ac8c342c2f452a3e4398207f14e5288d13a42830e45cc14f44ed3724e060a5e9e95524e85a2217d29401f4633041f855174a501bc5d2948f4bc8f8609260c1294c303f9822146190e11626e4388f10b2524dc2768588521c21d1711d47ca509190ea482465248b91f21c50d4b27a2a93e569a2222050d232165289322e6090e5c84e8608de1b45487d10a1d44388d13e748a31c28a98e04504545c3485d2dc458972160319760ee9996e1d44b80de48986858a58fe6085b90e10b3046192628c5781366189514b14b095454c332233c2dca314359d4915905142c42c3f8ea49c8ba7a484c120e05b87f2548392130441ca32e49d0d127c28c176388b71368396209e8b910e5b8a32868a89f1762c46381664a8551462ec9596e27ca92623448d1c20ca4543d8450ea2140ec1490e23c1368b8a4a3e28c13507090a16b699e11633c1b4a308a4d4930a30c6468e11621621491746853d32a286a6a2a0b628c2c4c718207631c874d41342148aa925b5750a491727a1daaa11f1942229e92929a59d152b208742d3510a9b9a21c2524712b509))))
(br 155
(br 114
(k 8 17 0x1431ec49d1114631cb08d50c1444568b117a3d898a86af847c992ba21c538c714655d6f15e53c6fa760c70319825287b1468a89a9aa0f68f92116226428c1ed4114e51422c6f07b4ec2cd4f14126a2d8df4452f05789d9111f4444b312e5ac4c92b18c07d18d1526c26c5051125e3788988e859a2a2224d9823d84da66918458c50a1abe454bd2ae37c56c4cc31d1515b2268eabeb5815e88ab697837888a8691845a962ba31c568c513237d3b16209c8ad3151122a2146a8a716237c7b16623a5c93e08d304db)
(br 111
(k 5 16 0x5993b3543aa2a51c6c8a915a8f8af18e22a9381466ca2a444b71152f49589f1d210a26509)
(br 108
(k 7 16 0x9da6a4f4c5115534ad0af88729490a8622662a2a2343155702e98a1f5450a5aae4553d0875345349d2dc1172dc468a5a3e4ec3a8a29326288715a518b106295a4e44e98e29613c47d1506296e3794d14f27e9a89306f264c1)
(k 10 24 0x17a09c8c52b69fa2e9e8b0a8a4bc18a5149d8af4f48ea4617aa192b17747cb692708faae4745784cc459274f49d97a89844c47d6315e9e91d44444c27e8ea2e568888505133153515915e1b65b89b24631428a2dd7b16328a518a2ab64ed1725e22ea184f56149c27689a6a27a5bc47d6317a4cc93a226a82785192708eb069f85b93f0974ed3d04e0fe27ab191d24e52d7b28cc78af13cd118316f4f541051a76484af96612e484c313d13603c8feb091149c30c4d8b655c4382c25e8d549c49d7b1862ae4753f18a9085b93f0de49caf48c07f4f461abe1675acd599b0c21bc908b748c14a3f86321c678c329abd89e94d49c5194326ca5a661a230caba560c60b328d1f256978518af8ab95e9d84d4b096307f49c9c96b2ae2f45289fa4624e5b8f6bd85481fc62a76688b727ea58b589c94655c1eca70ad4ec97868b3e2dd2b067a5699849ccf27e52c2d8b730d13058c4b8b5a964845ad3333c528ad14b30d1f2b64ac8b01fcbb87e05b584a6ab69982dc9b14e30c6707f5ac26c21c49af6518b58f60769593b16117b19e242ae91119d2b4a30e618699ac613628c4853f18606f4f55f22c9782b4be93f17ab19216944742b63face22c4fcbb91d48433d2f276a1a2e19e1229783e8528fe256678c30cf0ae97322cc78834bc398b316e57853aceab89782797b1663f8a292f2525748b09495e2ba459220a29362b48b12f15e5289312925cb38b706f30c5b52c1bc578cf0cf14a19e3d85282a92a5b822d133542b4a0b263f83c8bda262aecf8a79aabf8226418ad27a57c7f53453425c578cf44c0d114abcaae9e87924488a4e85a2a15714b44d2722e4bc749110a28c113b4bcab927246909312964fc9493911124e89888a6a53415eaba16628c49274cc1823a49792326a49d2112723e88862a264e51d05e91661c908851a221645c444b592f24e42c42d232f457822d2f344116314689232764fa2610b22c4bc9da2627a9f84f0c51224384591325e1f4bd29421c2443797a22642c6730cad09b13521c9d0852e40de2d69184d93b294aba7a2469784391649c24c9384cc872d652a3e14aa585289da5e89843889ade45c5e8c52be17421c6f09a94b15e4e4a505b48c39a5e8581234fc3f26a55c9390b17f1bd3d11f44ca798609b2f4a593b484c11c228d1531c12a8f85393f45c33d550d12bc2c4888991461a28f92731c21c2dc2b50b2462264f91110b25427cb92bc42ca188730c23e5b946085234a904e8a310e67833d2728645c859261463e89390a1164684992a29623e21ccf1bc4f485867a2e59c46a2248c0a692a30d2742cae96b0f64ac4d96e60a2a09f8f60cf25c9391113e12a5786787f0da2dc4f95a28663a160ab96eb3a468aa6a15a7082153d23a384a28ab929242454b093523a2ae8f894a4608355d0b2dc21c4f44584f48b0ce6182d0c36542295a514429521392165b89310e45c21cc31c24e822c9f10e6381fc790ce55ca28a32640c34d4a912312716d42d3522e454638da0b74ac4587b2b609731216c5695e85857946266b1822c2b4991628f98e18e22c3d8b71468ba7a13e15e13eaf87f116a28c1a6a45c8a9271262dc4c8a323449c6386790a8ea220c74448e822c8589f31ca595a2964451513a28c5ba862424f41ec4fc5bc9fa7a8b9324cc60c88a8a29631ca293351c2dd2b11d11d18e4ca461234752712b07f2565b85b116898939134d422227a37932858898214ae82e92e2a6a5845a728f8aba4e56c4cd2b03195e16c4ba169e889a8a14528d171532b61ec939332564e51d33c16e444cf2564d40f62dc5b12a26aa2a1619e42c9305b8c1ac6518c745c21d23454c131509))))
(br 106
(k 9 22 0xdb25627c5e88f1262a424422aa188aa4e4ac988a1a425c84548b4444549e95217a0b915e8aa7a268888b90a926d0750422c8a91a2b4e5072845463504e51524d457a7a42c8885d2e4a68ad1a233c598c525c4549d11528c0c64a47d03aa7a998bd0af0974ac998488a595e2b627657a669e8ba0f2216578a493b55c1447313c0944bc4ba860f2999571229381f53d17a3f89f83195e15e29c9c8fa5ac15e4889313a47cd11868982a8a704f0fe27463d3d09d4fc9717a29e3789a99d17f45444d3f1722c2be8c504d9861869f8b28fe13607b5947f45c2b6b28db2eaa783fa769ea4e0e69784f57f17f49c53c9fa6a4bc6251115b26a8aa661321271364d47d09a9e97d15d0c65b83e8994cc574a70991274a4958de57a4208316c998db13d22a4d88f126115574a29392224841e96b25c41cbd39415ebda7a8988998a26c9d94f25e266a18aba4e22e52d1f25628655d2313d23ec2813a44d8b24e4589eab651414b2e53d3145549e93683845d3d12b5142749ea6a27a5eaf22ba4f433c45d7b26a9983e95e2f493a2224212149d4b07955c9f83789709730ca68184a320c2f4712420a34f4b947c1a2a58a521c2cc9f89f84396618d3b15950cab96711f49cad88b4cc15e4ed1f14622d2f051a761ecab92f0b99261ec918b70cf16e2aa7e0f69389d95e30c24c8b44c49c21c97a6648426c4ecbbaba53c49d734f44ed1f13d30c9fa2e8a83e8918a489eaba9d88d2c28a907123155444af93b22a4d92b395413041668384f52130cdf)
(br 138
(br 149
(k 7 16 0xa79725394a55c4e8af890aae6192e2345e8b70a52bc8b84a8568c512a5b8c31c28488b8bc9a230c3b8c1061a7a29c368ad2d25286188b98234429d5744433e8b909102468619720ad34452c6f22629c6197a384bb1ca918d9)
(br 116
(k 5 10 0x14f52c9367c5985b91749c5387318e6089992e1825489f)
(br 145
(k 10 26 0xc544428647822419c8f1e48992f13a0730ce224ad30cbd08f15c244388c618618a4446f49c9c95712a4bc9f88b86f1141fca71e42f49d2123d85689d20444c4a91a15a06f03895a5e8a750c9c93f1e489837a5e5282a8ad21450c1ec888bd4f44a89fa5e44cd11725d8af05d41549fa5e5e89d23c3891f0579094448f98a27e8982be4bc245490faa18712f49f91f0bd44c5789d2120a191f274872264bc4fca5344ad172638e108f8bd12f18a085314951c429c88a7a18629c848a4a7a47d790a72a44fc5e9092b42c24a88518a56c568830aaa5e55c5b49ea7e2bdbb09fa86a482bc9547cd103c87112a5e8c315e29d212ec2ec688bca5e89845d7b02f51710aa1a4e55c2f53f0c54cc5687f1392bc4393a10e5c8e12dc554ad88ba922beb990b04b85e9764853f0de63c45cc70ad1fca582da4ea7e21c5990b524514ad93315f2424cc1ec4d91eb98c790b5246384a8bd1362b4908fe9385295eb094f1330ac9760b6638872945ba5e4ec57c57c9b2762ee57c379764bc4b8c715e18ea796d2168885755b2fe08f56cafa2e10ea485d9a21764a8bd95d27e18e548bb0fe53821c970a731c50421c9b27e25c5d89513d29c7f0c715f21c2154b2f63784748715a12e9e91e2969794a0aa2b627a4849b0fe9390b08486f1543c91d27a4841543791714e484bd2525d96e13d2423394b0ee21c4a82425d89e0dc8f0bb11e3989f8b608f4ec439291774fc972be05b136a793f31c49c5d8de61a860f205d2ec5b94a1761762a9730e62cc4b92a0f2258598ae12e2ec7b03a92e49812e0ee4da96528731664ec3d90e27613a21c31cad26c2745b4952a42669f96e618498529769785b82949b1fc9d87b13d12a12a998d11865d83889ea926397a8f824d2f052a968f855cd121649ca08a08fe4b88f10b2bc848ab8bd04baf69f85e92f1269388595e21ca70bd2ec5fc9795f0aea16ab91f2962525d8b38bb1545796e1814fc4b82a49d19c42cc70ab9528f98689982286276888530ce2e43889e9550711825ea8218a4f86093d2141848f1132b4e5)
(k 10 24 0x1be18e608bd1ca31457d350529591a2978bd1863644b92a0df18e978c31b22f4830294c14bc5d94d0ce2dc519720c742ca7a4252430a424908c7276ab94d52c37d330c50bb5ec1735ecc12124ec5fc3048f0ad31c9d847976888a317f2225b84455f4bd332168b8e10998c74bc728b91b109525e998c72c652c53497a162163f84ba426081e45285292a1822e92f29a1ed0b0cf4245daae28c534ad1be93a7a12f23c6093b15a28c6f95727218a9092912f49c4393318613d18e5287b13e0458aa5686109a568672ea1c4912f41734bc5515a1272f4790712448f13d0c32ecd105e89323c9d0c30e227c4a9522e427d0915b36413d31c5726652424e26c9d93953ca50c71764786ed590a54f49cabe1272f417431ca50e699a5e30cc11468b824e26cb097625e1769094958c848ad99b4cc2665d85dab662d5f07f28c584a91b28b94b2dc7084ed212665cc5199e05712955cc12be2b28b863a5e09f4d48ba1214a6c8b70bd18e6fa16a1818a42468d774cc9393f2f617aa59762a45842763ca922924e8a90bb2bc525092b450c4a8c73447282ee56a926c82355d01bb226d49d8a6ad617f4cc9aa5e9e94301fcbb0c35ac5112f0dc4bd6f58414d2aec8a7a614329b55e4584ad08368c6886653b2d6aa84d4970bb14b2dc551b205b2a44f4b7159484c30b72344f4ac89d94a1fc6cb5a2762ec6197a1764eca68b709da7a6183f97ac692a0a917652c951361b220c9caf61594cc9d8a684a96e2f6528a1b1e9e82e93aaf85da4e2ba628ad0a50fa6887113449c4cd6129a0b0a7aa585e8f25b83c8c350c50c7b0b721c2dc9313f1354cccf13345c4f53b524c10a90972961166188d0c324c5284a96e1865d82a4c34ecc10a516e978278e22f4b90266acad631633d0926a458c5a9e266266678b70b6bd84a8bba660de50d2f13530c50c4cd5f25e45cb72ec4cd2719116b286a48728e24d8ae8ac8c15242ece50953443945495518262890a9a0c331cb78afa662bc33a7a29256a76888a489d1a22cc57881043a961f4408b31523444196e3647281744096e1d48b93b2545cc5493524e1825b8971492b4688c71ca498a597251a3e1762dc336186ac9764885b93a11e8582f4c714a1865b8978f2184c50c54e411f2dc4789319e5acbd2a433c8589f2725782a8639222dc4987b0f2688b905797231c479394244bc15eae87b116858574c721c1fc47d9b10960c9c92f0c61ec5756b08315e8596e2160bb2952f5cc42c97897a4e498528af2b44ec9717712757c49c632d611c4ecaf9520950ee5d8a52dc4e50b30c24c9a87f2160b75ec499750bd1ec23a4e5ac9992f15e6798214a47cd90d113513525e4992709614b12cae96e608c71b22e4a344d41))))
(k 10 26 0x8891723e1d241c11a514c11072269e98a9387d03a50b37cad12227422e0373048b93a1353056d11726abc8ae89a22eaa9110c75340b4ad0990b92661c8a622c378b22e4a393519e4c85118511722641c671741323a83201e9322aada12e1725b4991291742d30444c8895a9e81bcc115d45c9e8c32ec304af31474a42a0849c2eaa192b13908d27293a26056d8d6152117225454d3113344c4c48d22283a8208b89490b2bc5c96e44c5251f1175ccb708ba4e49894aae13ab58ab88733c5ed13049cb7484b096b42cc104c85bcb7484bb09f186548569462665784b93355c4cd6315742d1150413e16e264bb15a2d625cae8ad19e6086789f2a42ec4f91731e89a8283885a729e8234174445471260ba6083091a047cb93049942d3d0792b44ea82085a7a22e56a2227a8393e2c4c712b2fa4a44ac8b9132744ad5505ba6288943272226a58989295b44a48baba08d4c53f2265b4b290b26652cab9434a49092b16545c4c48992106f30c6793a2e86d27aa298a5350915526a6c809aa1641c8b94517244c708898a74e46da8263a4e1b4428912aa22e6c94a25e24c2945ca4e2764394709785298224c638a91453148d0fa8886293e15b2e5211b64ace50bb24e8e81cd2717655c9f84ca2e0a2578870428ba1e48886d11a11715d264898ad49cc10ad5544848592f10b24247d39117226838a1a7e4453d1172a44e98e1720a5a428391731ca286397699812a5d89d41c25441d731364acc10934fcb586384a95d2eca5a865242745baae0ad27c4e8c12a42dc709392bc2c25789d02e96e384bb0da2a42dc2ec952266082bca5aae50c9c8a912e31c31c995b4888a49570bb2dc2dd3f26631c55c21cc74448d515090a589a86886d9823a45ca4e6389515b0ad98e9098a0ca52a0e0a52422cc9d98e1c44a94b4e431cbb0638c549d1127e1824fc4fd4744c998132a191f2b44e8a71722c413f23e4ac992962349c8ac8af8c6484b7314484ad15f2c441cb92ec57ca29590bb2dc21c9909908f4ac9fa4210e5698213e256888c109598a274b7132578e14251d09c94524e4c8c118a5e4aa82656d27654cbc95547c959352624f43148f95526a2749e8ad4cc176a48ad0c15541ec488a91829e89d0ab955304998fa266628b92628389984c93d41d210bb1723049a92127a4e41829e86091a31c304b909f3150713aa08838b918a4f49892b1314cd1d01ec638fa49c5489f1622e55d18a2f25da2672a461110ada862752125614b14b2ce989272563a4df0df2745b44e8e919550cb1a428591f22e44c9e821d6520e4449e9551313149988385d51111128e628ad4f455462aca27a6e4ba8c798a5b54d11126c50ce94849f93909c85e51329e5b4a693928e90897a621554851126662a8a6388f9070a390b254568838e92da51d652b29088baaa1574851313d2aa8883a890a2e222839552264a53305d48b8a1aaa9e90b2ba2b44f5651d290a9a4fc9c94530424e839572664e42925551147ca38bc883a229093d25672a8208f5ec26d1706f21614e56c7f29e08f63d07226938898bb4fc0e22650722e1273047489f090ab6525073264bc49d132f647ca5827ca1a4247c97a169e8a2a220afa7a9389f23e9c845d214fcc7067c7f18e8b95d3260ea8890729642c1e49f8ad21662aaa09394f2aa27c62a424fd3d4cc5046283154111f038a8a4ca920e23e88fa668892b04d4f441c9e92b4845c888a2672a461071272eca58182136908ea554528c50c15142757b14361c9ca0e6391327e18e99841d491725b49e92b26644ce548c45917474bd)))))
(br 145
(br 114
(k 10 21 0x444ad0c64ac9915e24c6d84e4888fa1648e89112a1c41fcad2945986296222241c308db14a514ae8528b65d84a82947d12a6084493a27c548ad354176838a1831a0e15d4556b2be6a89908f9328e9132e42e44acad08a9726a89d9b62cc4443f860962176898935144d48888e92d5a46d85890e24c3f8409aa2e45b0b48e218c3f8379361621e4c51b450c5491113648a4a0528b91526a83f96b0b3244c107f1ec5a539454a292123a1821fc528a944c0ee8993214a0ee9d88713e8898602653918a619791721bc0fe619353542aa608d527a3e90a1943c8811221624c88f98235427cb91572bc2724e84ead21823e9521523fa4a899332824bc2e42a5250288752524ecd530c638c501fc3f5fc298294578fa5b557304294294d51ec3543e892a829789e862a4a47a2a11f30c30497033a3e57c5d9361864c4a509b27c1526a8b12bc6385789b09b132494549552c4c544424e2a4278d52ec3549d0bb2942ec8f1260de13c3f9360a08769d8db27c27a126929822242ecb92bc17655d250da4b4378c12c4162378870a52e447a660af13e9a89d0fa1fc4d83f8b12e4c741c830638bd4546292d28a4a42b5110d50a528a31c3789d152114bb0c1454628bd504524aa8c54cc4cc98a3a0bb51436ea29331455748fa925046a92926a4c86d8bd0a62c46383e9822826284444aa92304554c5262998354579762f48e8652822a43e8c109f0e26289992a16256932838628514ae89f0a2889350fa2a4948d51112b4990c555498a260c713f3045d8ab95931455d5d26a12e1aa5d89d8bb25657a8a18e2f49a93f2be27c1bcc515f21c4ac9708f0de5da96898b30d50af304498a913e1263f83e8710da5a4a097a15a4880a64895a5b44e8a92cc304c718a8a80e2488bc9322b48a97a25c4089517615f16c368249312b21762daae2442763884792e554184955141765688f8ad4ecc715b4ccb104889b1765e8953544dca90aea2a5a4a394129213211e3eaae0976a54514528655cb69150de4a857515266569821022c4b489713b2b699915315110a08a59225e895035a824e88126a2ae17a3685ea8a4d4488af93b176639330439764d9620c22ec579aa12a36ca90a595e26a8f89aaf657c5252f14b2be5754517b18e514bf8ae95e4d85d93b2a418c59a666082bcb112e2ec4f89903593e25c51315074948d)
(br 132
(br 70
(k 10 28 0x9694b24a27e4f89384cc6b1fc859aa0b613616e26cd526245451039aae2526a87e628204d52b45748a90b18c3a8f215a4f81e45113e1d48391213116ca909529615a049574bea266a86a8aea2654972578628710fe1ac4086a8a92e48509f0d52bc3c92e26643812a6a91d2e499024cad28a0d51fc5792d12e27ca92665c87910e5649112923e1525c96618a09589321a5b98a25d5725a024d4b0fa6297b0c6264af25a147042b261f42155d42cad94b3155704acc50512dc4c95e9f84da3a2cd252862be1b5110ab8930fa4a483899a222dc548992bc951222b4b1057cc51e45488112229c358b305796e264b916221c9d056926708d103b82493247c5c86309b09b0b65b8710ee4a82c92e0ee1849d0892bcc51432c448858842a4a314348af22a4b42e5112b45482c52d20e23e5eca498d4948886bcad4cc41c9d04d8b64444a98a292a28869226883c8d10ee23c2dc0752664e8de08116c388d12b45489103f15c7957c2889291f4a41e4990d106f0e25683f9662a46322e15a18c7b17512708395e9992528a28a9f88b9292be968a2a222663028683fabe67c49d4f5d40995d4b692925650c9faaa4b51f18c29c568f60d24442a52d23e0fe578b3a525b8968d152c950b728e57ca2847c7b4fc8b8af84895e9390717b2be88a266a821cad1aa70976042d2503da4a8f95a1dc5797526a5140d14d43a88f50ca285ca4a969624548688981dc222aba164fc9985b25c18caf24e07b21cad2b65898a18a4449304e8c52b620c2ec772c42747906f24c53cb315e2a44d83d8992e50709b0b9136075564898e6314ad20e4f8e131c2a447c45d332ec47c2663895f22220c3d87f2ecb70bb1dc2665b8ad22a16eb386f2165782a46a9451155c5610ea15e3183aa5a45c4b4ac91d15aa19254fc4549487522e1cc930499292bc2bcac90b0d61ec5996e0c64b8ad55c1b43f9330af13642c9996e2b48ea4e14523a21aba95e7083f819c6aaea5781d4af0f65d85da224c811f26c9524a1c48689d1a22644cd672ecab89710d31c5690e1322b216e938ac8929aa9f94506a95e25d571573844348893224e2ae42c939072bc4991f29e1aa4baea4ab060d623e4b4ab8ab95e2cc94a2a12e4c8252548991360b61cc670951323144d90e12d1fd3f2dc2cc97061043a2a5b9812524b4bb15f2bd0d0b742c15724a26835972314b70871bc9d15a0a7899a3e598de57c9f89d15223c4a4af9761362e957057147252378812bc32e4a84a5a92560564aabe524b735422a4a82bcc1ada274ae8ea15e12a6a8ad4a416c9724d4b0af1522ae252858ab95213525657a964fc2bd2722e1ec4949d35463815e86a526345546113224a4e84c89d314b712703983190b16cd52bc5142297631c4ba2a2b51308f89550c09a4cc950ea143254638b6097176aa8c720ebc8850e21665f424c9552450c9fb6a0b6d2a5a11d2ec63a221762aa47c4b86b2ae2d88fa662b61ecc706311e47c438622ae4cc63a221762049990a24d2509726655c63a6a11f0934fc1cc5150b26a21442d5d0928b6574b755c4fd1d2665789f8930a4a7e318444498af18d5706f126a592e22247cad8af14306f1ec5b0510515150b0c88b69a98e2664d52731452c4fc5c5475ec2bd4515f28a4b89685131c4b457843a3e23d3308f03591e4b84986389323c7b11f2cc47cb709319318ca284d4958c64cca2ab652c4c95e33e25c8755c2f6a5832a6623e1dca295f12649c57922296ab8c741d0d096831c99ae292a1a4d49d2c4c1)
(br 75
(k 10 21 0x13e1865d88715f2141fcb906526449d392745491124e4cc9a93f1452d2af852d2d4345492a1528992125225a4a42964dae21ec4384284a90d5c4254870ee4e962071494938d110e1647510d24c3e8438b12264845c932608304548b914b21cac825aaf97126e25aab8afa3e60896a524a91130d1502925892a2bc4998230c8e92d1a2708438438d631c3a8a59661ec1c4939252162ae24a5554311126c4b5273042b26395124e55431d1d126688638498c74b5290b904f95f2e44ccd14b449a6a1273050d2c44945d93526455c18c37933176344b1384ad0b484e8ad1521dd0727c95817d2a4494ad55c8e93e8888513623c3d84e97601ac7710e54a9644ca4886a3e27242889a224c8839c223e27e06b52d0710d0da21a83aae57823c7723e4c87b2222b4b102b44789315f444b10fa2e44e8f6484438a90aba3e13e888495112b493a164cc4445b17626cc701649f88ea2218c52c772e4478889522264751f2644a89b15a2bc26460c6c4a5ad24845acc724e4cd1d0ca29224c9392b23a4a49a95d28a8682d818c8557416d0d031a1a998c715210e4cafa09e569626098a02e84c89f52c9998a10d30c1d52d2164a84989f2bc254b314b2b4a904907912a628913442bc27c2521322449f0360cc9390b0992d637a96578631ac3d9720ae952629290af42c25a5ca561ec2a49b16630d2104a9521ac23e4c98a4e8264488770fea58c30912042e8630f618609b24e3aa1a52c2685d0c357c1d49d15a12251427eaf93a3d9832541869992b09552c93a425d8344264575291c24cc7d1acba812930d4b0c6968baabe1ec908e11024a89692128238430d5f18a1ec4c93a1522be4aa1a1262758312d12909d14e3d87d1271bc70896a160af434632542523a835abe2654b59c25a1ed5f0858ca95f494b09412aa49c951a2314751c2ac89692131a4342863a90b12b1bc3d90d0fa3849514b5f44101d4950a92e529292274708176968a915e4a8b957c254538e14345d304d5)
(k 10 22 0xaf86886087f525270bb2429f89312d1752eca906f25a9984e8b124a4b41268382d92d2c50d0c55642dcad127484af0428b724c4793f1a229c6a8c315a27e6084ac93152058aaa51495133484c11862d89693549d5708990724a4e83996210b21a4c96e23e162485270fe4d821c9d27e53847c9f98612a5c8b70c113252c1ac3e96e2e42e521025435ad661824c9692a5b8609369f8e11fc26c3542644f90a24c24cc11fc8888f31425424a6a93f0bc871242968fe0993549d06a8fe21c4e89f4341624848893e62a66ab870883a5a4c430cc549ca902b1261823122d8630d64dc304305795ad1515248455cb113e42c182ab89f12512552cb0860a724989b13913709b4e46324a52c9084789f13725486aae1392824d88f16c2da4a831962485292dc1f48e85b16e8882225892127c4a89315d54c252574b71353054b11f13515f515575ec2dd2742cc506b2a43f2ee1e52d26d0d24254c9312a628498fa9488512209b216609a212a27e49b062421d4811571024fd5f15f18a2046f11312a4849f06295f1ac9089112126c12952c5b0631149b921254122ae92d42cb73540d66250d09357496881384434354c527459c8884f89504a85148a96d55c4a83ea4ab58d607d4a50b2dcc50af82393e4855727e12c44d0b00e2af8d64f885122a589535456c25435a9642c655310d549458a5a1114551d13a5c95e09904d9864b48a93a484c10c309d4545486324242843421a2e93502b41c8881ca4a2d9821144c92123a5b847c86890aba23cb71521ec1ec9911f444c508a925274494c52e41321bc4787b0e24e9111725884e9c214e27e53c2146f13347c9d0d213a3145c8952bc8883c8318c314108a5b93525416e2e87526c41c578b74845389d0de1ed2d1672961360c64a8991fc52c9111f05b23e4d4264855fca484a93629c204488b72bd7b1752962641d4af14e99a1a6a97641818a3049290e1523849c812523c33ab62d8628f6609072222ecb120c10662a4218a2644f91f44c30488a2a2b4c7)))
(br 99
(k 10 26 0x5d91315e474ab84cd3d444c520e4b474826688a7a27e9c8a8a3a226ab8e925e27a8387493d4b4bd1c24186294b2ae42d3515a06084ecc113258a1a0ba5c8db272384749170a913d272474651823a41f51322215220eb2a1a0e921aba8991542a286858847a5e4452d23a25e9c88e9d221a222968b924244c2e53d13d3049c883a6223a74aea12d2729e8969694342e557594851072524e49784bc7d4b4449110839728e888a6203daea9684f507694274539334bc1e49912d18620e4bc650aa608a584f0f6b4888a26868a09d2a297a09d2ec478c10992e4079264932a4578e104985b0791ec8f15e5898a418a515a0a710a2a4608d113c1d4ad26a13528a869320ba2b4c50628b0831a5e6095722e50c18d1115a27a3051d174a50968e123a2e8a292f31456cbd5641742650b1262f54b14b27a0994344bc8527a1f42a8868ea23a5688e84ea1a6297a15e1525e982063077282499173043d8a7152214304ad294708f20c615b5144297a182628a594a0bd4bc5295720e1fc9f9768982644bc2d91e2669d89786355c2b4bb07d05f264538f68683045792d5e44b417a3e982ae85995a13268a1611e8b82144cc9da8a42c4b4d14345686094a2e4304c5137475110c12221a296a863123845e88e8aa10a21a4e9690aa68868a622041cc5c89114f304ad0af12662a0e5889688388397aa5841c8f27e9d9d246a4e0e9594888ab88593e2222da85b1e6284f88e9072b52d0a51a22221ed0d1d2384474344888c31e427a8e83d86f434b11b615a74abe0de1624847b31452c3565d94b0f283921037962888931b6a7a4e14a314898e92d650c8ea7e041c8598220e688db1d2afa4e27d3915f20e47436c8f25a27c9fa664948f92e24a13e10a8887b11e628c10226549824192117261849c2beab82aa5e09b554548590874bc4893913a15d1f52d4f4c1112444444c50872e41591c46087b21c3f8b918a4bc70913494832f4528ad029c6323e1dc3e8c507b1bc4889f2949288111e17b0d114c85933296568a912501c47d3044f4d11ec0615655744447c3049b06118a1f427cd11ec16d0b1760c526d4b50ca521c47c4788744c29e1741f44f54313b2145b13d5ac8594a1ec9303f8a91430f69e88f08f44cc12226182b49f4847092e092aae5e853a4e4cc2f4c503797213a5e8224bd0aa5687d14f03f11e5280f60fd592ae52ca547c2943e90b18a9786f30408e91e1252149b0311f4c10aa5286713a224488b31848712617a10a4393e12512509606903f18d5716c2b92f06342c439825281fcc1172568154ad08a06325e10e858fa1844989d3045d86f2f424a5e8a529d1304b55d1f4a0a7a27a898650268fa3b84b5712763894902d86312f1347d0ca2823b83e9366284b8af2b49981ec871268b9822144789f24a13a448a91747091a0308c32949b92f0de2bcc10832e4db09109785b24c5387b25a29e6085c9b64e8ad3a515)
(br 96
(br 144
(k 9 19 0xada7a838838aa97a4546293925e1b62f457862a760fe44d4b4fc52c4fc8b907594ce9731074b4888e62765948888595e15e30c5ba2a1072c2a595128e514ba861a0ebe84d17d194a08e91652c23a5694f4bd49c830db09d49c5989a98a35403eaaaae9352c228a4556d14e418992bc96852d552f456aae08a972444578bd09e98631e8a9412220febf8af25e186a790720e44cab93b2221754526a474978b9264950d522a29c5889b15e2f47113d09945c6a81ba26629062b4bb0ac8b0a2a12a17ab291517231445d732769e845c954b44dc4f50716753c97a223a48326a2b426e4448327e4bc74a3a998ab861a760951729d870aae5947493a24e888588e1222568af11129e2a4838b121613c1bc4c91e23a5788e9c22ae9f91531441c53c9f8b92b488a5a18a2745c84d10b12724c9d9114f4276264b307f2744788594e63c7d13d20e5552d0b914b26636c7d2ae276454838ba2169695e22a4f53f35497)
(br 75
(k 10 23 0x16b01e0e61ac6daee0b321c67d8f34e1261cc548db16b67d7752c1b639a3e2945695d03307ecf88d21621c378db52c53abe1b61cc52436ca5abecf8af8872864ac3da3e2924edc361c4fc4ac36d3f086a9247c439110decf94a2cc478ad14e5d81eca71b62bacface1664fc4fcd52ea0a518f5fc6a88f09aafe598ad52c31492976c686192b2ce2cc9f8d550c0dea188736269cce9250a65fc3d8bb2c2c39111c2a79370ad14a0e6c7844ca527626c6d8b627e2868f82d9863546d89ea1626c5c8b352c2a242d771c22163795f23e578af829c8fa869f88f0f6384bb1431b644c57d8f4dc9114f1675fc50caf89d8db2962ec166d884526e3fafe4884891123c29463c7f04e122afa7e1aa57a4e29208998629d492ca9f89f81293f354af14b15f2cc57c9eb1e3a527127113296afa761491615cc9c9552769ea6e445450c78584888b091159c654594ac8db4ed435fc7f49c439771270f624e4b4619251fca296b16123c88abe16c30ebf8bb08129619726cb58ad286087294bb1fc958b31a22446f09294a3d821c3b2d62cc9347c1524a8bb11329c628ad0a91264b429c6304da4a9d86183a9261ac3194111ebb891089a4a30c0f0968f62a45ad3b12d18c4b42d986af94a0afa4a244bb94a4681154b0794f4d51c20928c25288d36d3f5ec254294a5afe4fd7f26e1369f94a6ec0fe61b4e2fe5d92a2725d4ac8c62d64083791a1f8530ce23c23c1c4631ac4dc618b313718c79129035a7a52d5f2761521e4c335447c9f9d204ed1f2ce20c3f294318b321c7084789dafe6da662762f625a2a45b254254832662ec2f63e83e8763455f21663c1ec3362da968a915a4a89d494095494a08c62746126642d75024a4692a42c99aeabb84452523e1f418d1307f07d44c5d89e4383f8bb52c47c1d44ad5f10e3d82682b49529c632660fe5844285f49692a3184f0f221c52431a9e2f68f8af0af42d2556409daee89a7e67c859a729663ca786b23e21c579260fe2742a8a90fa0ee12a88a4a3441f44e9720fa2e81fc9513b2a485a2629e2ec8f8b313a49c4792b216a598615e15230c5990b1761ec688af1e4319aa2d6748e10b09592341d416c3f0c60bb1fc2d88d02d89a31937494a510e2762ee9a8afab21522ec3f0ea21d330308868fa4687b57418f1fc7d166274c336d57)
(br 70
(k 10 23 0x6b2f42d64dcad86f2f47f1364d41fca907336cb34cc3384f10623c5289305e88126cc381f1b622e0452565493730252445c7b1b69f9110294bd8fa969292945e92a35a7e56c294db2161ed5712224c18a1dc532742549a96b23e14c254a294f1ac4889d2cc7f07f05c8d64ac858db2a42792f1363383984a8d636c6f09d1361ac0fa9f84953f2ae2946b0ac821c9513a5994f4cc28a3e1671ac8f87624a9590b1fd4b2dc1b6598b709d14a24c598de4fc1ac6d836d332821bc3e8968bd254b30b329e2163e92626e4193f0db2942f4ad1fc27e5b829eabaf242c7f0fc2165b93323c13a1410a91f46b1b61ecb715a23c8b8fe20c2dc9b0359362b45992202549b53c3596e3389e93870857d9f2161bc8891f1372164445987353c9524e0a0a7e3029286f4bc4944fd2f4f412a24c29e27a16c793b52d4506311f26e4d4b59252544d46aa7e1aa26a5b8bd4bc2544d9669982ee57c7d16c494bd2163840faa790b2825b89da6605c89a12a498b716c0c65289697aae16620c14c598ad1749114b0a78fa505450911bc4bc1c4910910ee6d54b1669280fa3144aa7e498631fc254b08730b315f16c0934947f634a090b52c52545222c381bdd116e3849b87f0bd2cd3304b10d5148889b49c16c3e84f18a1dc298b30960fa42d0d15a0958fa2d83ea161dc56a4a4cc05a4a8c6ab8f20632568593b05e89d8c69f90b04ad612ba2829d8c60c68585329647d5716d1303f85224a2a89faba12a266269372a20eacf97355cdb2bc17d2549684a866c8892a5285989a4b429497895195250b744c24a9984916626c4a8e2125254bd05ba4a4bc2952d17a868999723846d88a2f61c40a51ac5e8fe244525450b349d4b14945c14a3f88113a1241ac910771663c8a79171722da7a14f2f43f8a521c53c1dc9698f1022cd4b4bc21c5b8af17a18a21c9b0af97a5685e9271aa4e81dc8fb6e97818d7913a4084d8af8afa5e5e966998db1bc06517221a4a85b89a19c574bd1c2228524951542dc811b6928ad55cbb)
(k 10 25 0x13a23e4dcb38bd13b07906f13d30c9526c748c545ca786311e09d96b0ee529262f44f4e907504a91724a4ec3f16c9bafe1dc2555701f8a95e43bad6528549aa0ea2943593a2fe55c1f55f09b2a4bd30c1ac8f1b69f80ca528310b21a53f0a524c48857d3f2748b8772e47f027a9f85b2946b0ee24427a26e8babe53d5b0a536c4990b13311f314488db21621c73023c4a8a783e98614c8f94a0b91f5652929f8fe26c97a961b62ce3a4ac96b2be52c8f92f27e1ad33126ab84a8ce5b80ba15f30c9f97a49427a7a2745c95705b44c748fe5cc4094e11e17a5b8a705e949294858ab84f27e4dcc311329c628db1d217a3a49b1374447f0d129229c4f4c3226434708db10206f26cb709d2e43844e8bd2a46749c2be69416c712f457d930bd0ac938488d62ee44c978750d613d5dc9397a4984eca5aae24481068d7f55c3887727a13c9f9272d652ca505b05b24c18ca50954cc4b031aae4cc4fd3d057d3329438a7656c0868c6529132beab8bba7e1ac5b13f52c4b49b13327e12f44c9eaa252c4cd272f57906b04bd674cc4f5275e46f06293533e55c358914fca283f8dec7805292a4d448881126b584fca50ac6a8d63195b099a4e4da6e3842ce55c5b25e44cb5855d6714513d10a344968bd5e43883e94a1cd3f1ac1384bc93ab63b82947d15707d12512d23e3e8fe3453f05d1dc5b52c49c9694112918a2f421a9f91f2545b0e22ce4fd3726cb70910c655d0b2bc16e0592950d2445483545d26c26cd11b625e1ac8988b8b71743d87523a36c408e211329c8f09b1526281bca521c0771fc398a910e47442986134578439a24a825e8691727a0e2688c32444784294e05d4bc9b10e0e25485288715e4a97a05492a272186929360951021dc9b34448a7e14e16e04b4955fc3a8db0fca50d23544b55717a19cc31fc354528a897a97831a2ee99887122bf87b2ae618c547c1ec8f03b8abace4fcb714a29c3a95e2d845c4384f14e528850b651410e4d9272f4ab8e103aa7e23c3791f30c1546a8bd0e23147b13f36c9d2ec83))))
(k 9 25 0xc529447a4a4e4908349a210a344948632044842949544429c17253a420ea3588913d344484c30a50890a51bc9d15f0bc275591661a2318ab850d5f1bc7113d1ec5fd211e4d512515a2742b4c51a24383b9252224fcdb1c24b8bd25e2dc10a4d830c9b0ce9288109c9170914949b0bd1bcb70f623c4b8868488de079575250b70de2243c98a12225e2443892d444370c530ca508929c4949d04953f25e5b85d55c69272214388891225b8750791224095e25c3d8ae94e21c21c9d09b16e61853d3d444274db34408722e3149693d13a1952512a228ae94e30c6d95205290a1c5110a53144e9723841225e8344bd0e1294204c5174114114a512e16c6b04f17a25e358e225e4f43a83592f3443147b2740af1c49fa4a524a791f0c517a435a52ce4bc4bcd113f4f42958f03d98a0fc9d1e43443453515217a5b9670d12bc55c57cb729c1452f14b1bd130b948429c57ca51572749d9b604d8794340f24d98a3444784894e29e1bc9d17214a53c4e8d64853d15b21a4e4a894f292b3a2e6a90608b83113a5ba4a11f24a5ba864bc8884e97a1364882f49d12e29423c929022442951105045a4978b48e22d8388631669987f1e41361d8712264897a0e263c4394a5688b89291f1252522cc6b13a2223a82bc710d63142b4412f412557d1f624314850b310a275171e41065785e8d61943b81acbd0f24d89714a0b752d290ea0835e5170592749102d8528d60d6599891e44e9126a8de2a445c14a16c6b12521c338af13a226488de36cb904955d2f40f20e22241ec428a22d842a661fcbd0512a4ad05652b55c9e892a668888109d36c48816cad11310d4f491112274444898b313a4bd250af2e421a4fc19caf4ec979b66a94e3848d)))))
(br 150
(br 82
(k 9 30 0x43abe16e8b93b25e23c076bd8870d212b47c23c9b45ca31b624c858b68870aea4a2b53b0ad43457c4948707d4ec5397205b46f4ed1109b0ba13a2148722260a2e28c026c4b4bc871261ecc147c1348b88723e06c9d8a30ee48811e1ec6f4bc5986303d9665c8a31360ad4bc56c56d732f658d0d06b2b6588b909b0853045ec459724ed2545c5cc8b8182b9860aba1fca3a76444d1117182444b926e14b41d1d0c14549323e04f57b2e5251222a43c82524587d10a23c9298229c8b88908b1e4ad0ad126434b108f15a15a174c102d0c64a50708f10a5883046344416c24a458a725eaf8499624a4a5aae68a169398e11622e519aa03189d897a1a8a8979168591f053d0731c4aa5236cc107e2cc5b95e13d17410d13b2b4d513b266978891462551703da2e4ec5195721c1bc29892a2e5b83588912a88829e0f64392f4444cc4bd113544aa2e2ae6097236d1509d2c48397617108521c0ba21d3d444928952e43c85c9522b45b9410c26f83d91525621c31c9b84389f12698a224a44c51f0bb474e502ce22221c9488b4f50b04152c4a9be4fc5893324e2220df444a0a7a2165893331c519724348e84c49d9be10e18d252523086f95210427642cdf11f5447118e504b915a1e48889116210b2c5271b68385688590e28d1502e48392a1e4df0bda0e5887522a618af02c51f2226195328e36c959760b1015a4585317c4e48f57c6307547d0b07e3763794b1462164991d0b782861e45f1390f23f8c602352b6355713650c9557c4994b14b2bd0b07e1bc0c64dd0b5ac51a2a0de4ec1ac94863136afa0e00fc5c89b47d5f26e4fc0fd330c6a164cc3aa5611e1fc6386f4ec42c2ea4e8a91120e06542cb130c2164dd6f31e22c9582f60fe95aae26e4586f42c42d4107eaf94f266438db1be6089389f28e1be2765b50712a4e51d1522448f9532222c46d8af15306fa229d91f30ce50afa2a6892e3846c8bd)
(br 70
(br 108
(k 0 0 0x0)
(br 114
(k 7 19 0x1074bc4ecb1126378978932825388b0fa638569222224a92b25249c8f91d22a131444d512536c2ec54429c24463907494999621a4ad09b0851d4064168412c4349510b6a7649d791c4136928a391141caa88f2a23e92b2522b21c4a084dcad1264ac50c4fa5e48a2a0fa1a4a88712242b51f12f10747d4923a5e84c4d51112f4a9)
(br 111
(k 8 19 0x95a125b92a6890b051216568b318e2961a22965655147c928126ac9a28686893b5042aa2bc5693b42c525812b24746891221a8897a12b24a1e4bd03c875252544448a70e2638952b45789727c42c208869aa5480651aa59ca58855c4958e24f427c929593445451f1512565b8a88538590de9e80c42893b13b5153d27c4f4b717a88a160e28e9720d135413a26c59ae28f88f95a2a41666897a0bd42c42cd11463885ea82938514bd0d5125504a88f206151d2523a5ea9624a9d93e17a8585e9262544b8a309d2b218cb597613e6a89d966688494bd2a410e5e88eaa23549e972838e9)
(br 132
(k 10 28 0x2a65b95a12907f21c3195a83883a4e4acbb12611f2b49f19e0ba95a5d93314610aa6832a228b827a434959625689e84aca92b419e8682aa86a8e24d572c42a69296e16e1272dc56aae4a9170a9abe49d4d08750d1f04594652c1665689a8e21f42ed4509b33cb10a315f15a58a2e08b434d10bb22e4a852c6797b0cf24c99a8e928278912825ba0e60857c8b93d25652c93833d7110e3451f3044f9352740b114d254c113e2145b88fa861e48895a2251d025cc113e254578c711f2dc31d1717610e31c538b71265895a5c84451713d25633e1ac2e85ec9528c2bea597212a9e88712533c8691747c28c358872b4c109595a1c45793e8a80ca4949a92e2a4a588b2b40398a1a4a2449391f31c49c47a4a47c9e94931c4292e26cb10fe568318e218e3e94b1162a41ccb305d2e4c11262621c49f0a92dc16f25cc11164a83c89d2bc49c0ba9621a45526a4a46098e3988b12a214a58913450b09509592a20c378308309468f89891f2a4489762e40c2176959292862e451c8f94926a868970b949c1fc932544ac25251a3e689822662ec44460a2e3444f85496e49d0706092a2ec839312bc18212b21c9b93f15e5ac5ad4d2dd1f13e24a4cc8f85d93656c9b92b51c18c47d5f49c08fa823c95e1466099eac801495eab927252608590d2184388791a2224950d62444e8305592a45648742c534868a390e10e112a69a731e2ae9484cd5357c144a981d976cd85d8608bb2dc4ba8e8f85b88f8a33049305b81b4b915a2446b47c9f0a91662b4304a333c27c5b9530a933d2b06092a4d4af82ae9492a4acb709128c47ccf2bc26216e12c534949266083a94d19e578bb47c2ae8fabe9382545c8ea0d68a92915a27425c890af18455cb88e20d64887909d3450b52c21a5d8518868519a22e4c114f2c60de2f2afa665d86bd333365cc9bade8b89992e1822ed3f2ae14929a8ba4e0b743460a9615218293a162224a4938ac99e63caf59cd50958cf26621c4fa1a4f48e8126588821c44294b1522bc4f887146354ad1a22ece1)
(k 10 23 0x8591f1b117a16636c67c8f95e1d2458b957426c6b2f61662dc9d0af1b615e5e8b71721164ea961b62cc970bd16617a0c6749265681165795a4948b8b916e3558d24411636c9d88f16614b0b75ec42a4a4d42554d22285a4e08b42d6331a33e578578b72c629693a6e33e5ed1f0791d28b825c74a4e24e42cad0e945c4e842d4b4ddb11fc49c978ad0569362dd1712f07f45d8d12e0b596e3e94112533c45845a2e8fa7e04b9162142da16216216b693b2b23845caba049a5e5793f0cf12a958b91065249b92716625d4f02dd272b653c9790d52cd193550452c126a58fe2dc6d92f27e2969382cd4b125250b30b757c3d88712e49412eac8ad33c9a8a5a820b757c9a8b64bd1f022ce92bc858cf1b627453cb314b2dc428458b316e8f922ab857c2be4a82ccb715e928b915aac88b47c4b85ac9599b2f6ac99e0ad26c598b745c2e4a79aa12b1368b88b1aa17a2a49784d9660b31fc6b09b16c1bc8b47c26cad92b2bc4b857825d1f5649a84d96e67ac609547c7498513a2e51d0974ec55cdb1c299847c37825cad2a6568b30fa378b692652457a1692883a9e0732b51704b2748e89297229c0c611710a9783aa4a3c897a960f609d4ec932be0890fa3ca16838214a282582d9264dc29d114950b29e1bc24c9d84984e91e3d90b45cb122a9388584ed1713b10724c5c84295a3784985f26e1fd0b0fa06f2b48391693824a499150fa229521121f49b1ac22e8a85889342c83a3e1552228b86f13a42c872f447406f1ed7b17b1168893f08b41ca597a4d48a8548713025450d3a40451c414e2cc498f2929351172162e249849aae3a420ca721417c9793a13a8e962688444550e22742448890b06b1bc2b51f2f47493e384c7011d21ab5a3e1a41941750d33c938679262746da2a16b47cd522223e1f4ad3048388f96211724cd111112643416e4346da2a2b447c67926608d53a4708458d518e2548889d20e3845895e5180de2764452f26216257d591254f4bd45c5c8a31c20e22441c445c9112f434aa9111174f4bd1250d5434889522224a88684fc2996e25c4586f4945644355d45c1bd3b3041ec22e97ad64449d8b708f886a5e55d6323a52ca1847c92ab218c5056b222998a8a76088abe2bc9f9575649d9672969585651716e52c4a8a749cbd2b408729c1bc8895a8b9723851520e36cbb)))))
(k 10 31 0x25e9f93d2161474340c11d42a4b712b28c458631621ec5b1a221c12b21c51a8e5d89f13724e6185d92719e30c6f08ea6e50ca3957146b595a0bb2a421a5496e29c5685490e22c608a313a6a8578cf13e2246889e9862c44ea168482828b93f494b693d1252bc8e97a3640a71bc3a88727423e18e03a84790aaf98e3186387e21c8f85b42c26643a425691d10d30cb10fa20e05b18c17491242858a595f47c5d9352862be999372568492722242c3a92110b01752b2869e84d83a9528f87710b49d5f11e2ed150df20e49caa8b1474c309ea2a2bc9f94f26e4cc9391d1be9d92a10d05383a91f12a84837a4256a164fc8e96210d30cbb1463d8849292764fc318c30b14348e82b4b141c8a8750fa4985484e426a2c96d2aaa982c91f495092f6212b393f10915e1d89c89e24a4a8358b124250c6313515e4851121a5691d04d24e24a5489a95e15e8f8a30790d62a45646313721c8f8a31254fc1ec4f0488de21c95266568859674351533c41cdb0848afa2211127ca91211a4938af12a568851860872425680728a8af33c953041744ec5453d12b4c43893e252a589e9310e24ec7b13b29a4a52104a8908691949f13b4442d88521cdf04e93e4989b9470ca494908a710a49cb10a922a0afa2a608989be4849d0c124c5189486512a31c505152b402942c9995a58852cad2561526087b21667a3e0654749284a9520ba1252964ec9887103b2622ea1612112a8585628c474908f60ca459be12122c4aa124f88e90a2122125696218631c9341cb90a584d4df4ec4ed6b1624f92922209537c598c1176a382766f8bb1821c86f1264384fa3e454a992b0c133c0930c626cad12a18e58a3e9386388521a09d47486982618db344055c53a4e47c518518a74cc9515a1ec438db053a4e4998226657a2a2c468833cad484e9027a3a95513733c9a88583f9262bc24c7b4944f89d15228d0917221c688bb2b4e11b223e06541c5c8cf2761728a9491071c44d50d25649c2a4172aba4207509a548a70398ea5783893a0ca5ca4a17293848ada13aa48488854350b1a26080b5843926a597226c504a589305d0ec9885b30d1f067a4a2b5592ce2869095215f12729621c30d21494988ad2a42548909304388f9294855726210e4d54b19e2bca90f65ca1602e4a924c37a3e2b4b30ac91624a9087b13326c4394b41c23ea59a224a2cc569491a24e85241591cc7506f2a6a48888f64a50b0c32e41ec4daaa1368392a1724985c99e10b252bc8cf1435552109543447c9589d12542c9990e0f621cd130416b18257c6887b13ea389b19e8f8b328c31a286998b914e59c9098609b09b57c9a98652d0711f1ec959272ed0902e91f0a08712544c44ad212e4c321a0872e51108724c4f9522223c88510d16b2768396612a448a714612a4e8af1a26f9aa1722c48f89b8a7a8652c5c91f0a9454c31071b20f26a8f628e2c4619261be4dc568af12123e30c8b0d61ec588b327c30cdb39497)))
(br 155
(br 151
(k 0 0 0x0)
(br 75
(k 10 28 0x55c45aa6444a291d24c55d3b3142e4cf1d2254618db44c5684a4b7a164cc9d8a59275fc9f87b30c4588d1265ecab85284f2da4ec3faae5dc9395d2c25353542d3d09309e5185bc7f59c4ed210b58c34f52b15715730c2ae28c46a9216f2fe52a763f861a3e14a5fc859262969f8af44c47c57ca910b2bc538a32422962745eca3242938b58d1157286a5849946484c50939468985ecab94b1272c652c7d47c1d90b2b444cab8c621610aae86f13658ca58a32d60b66882995e05b55ca759c5dcc78a5ad69f88992713d4453313327e49cd39212962665185ad3d55d2b33c7089a8af36d15052c950a5af61fd3b044442abe31427aae1bc0dea78c552c57a1611642c47d4b27e4accf0cf1260930ed7b28c4fd211c236d1523a9280ad44490a4a4f431456a3a5452713a13b3044e4ac95a36ca58e101f8f62223798a8593327e09da421bcb589f314998a544c29426d2513a48452d0b060a7659c0fca3187216439212e427c0ae94b47cc113e55c2e94a274a7a76484c526623e4f527021cc1022d25294b5a164cd3d2ceaf89da2603294a608528b944c494d130c6d8e1454c71912aa14b1414fc21c498688a933c5ad4b5ec59a3e166af847d3d30c1169485794a24a3c8b316b24e26a4941944694a1e5574f50b0cf2beb383ca4236d150c88a52d6ab9674ac1668588aa7a534959332ba49d3935455c55c15aab98a51c61a4a28ca485784f93e4f42655313d33c618319522bcc50791824584f8d6b58608b593d09f51c22cabaa62ba6198a544a1a9614b2e460a9a8f8608c32542d62b433c618b10b1304314b94951f2744cc52caf9430ad2e416c4589918627c3d98a2d66359b47c0a318651d6b47c2d8690a324cc74744954506295e4753514b0f613d5ac2bd8f33c29631267a3ec182d699a7aaf84cca18952968f93e59d1509b19e0ad0cf3151f2a64549a86f52cafa4e15731430c15e8884c8a34f463915093304c5051ac69aad628e2d8678f6898938444b59829e8af0c355ca29154ac19e18c26650c1586d26cc3067936518679262bcd596b13e1820562a633cb90a99526084f966a58d61463da3e4acd504e9721112bc43855d672966083051124e17257a4a152498b311111a588ab8a1a3e454c713256833cc112528a0fc4f8ad16b444af0f61622224c857a4a222162388921ec222548cf1625688f8af16c2bc2bc1b8958b6679130b14a421d1f0b124cc155c4ac2bc589111242b45b49c2220fc214b109f0c230c58952ab8672862743d8da02e858a228faae49c21c8fade0f617c5b07b13c5bc6f01944ea7a8f92628213459c9e91344447d491264f98e628ab8c11572b4e106295e256618a71661260f219c59807aae0fcaf186a585492a08709a524b591552c31852c88ad64a846a52608b78a9296b39aa85a1209f09f42c499472b426a50c3fa2a03e9829294f42ca389f92627ca50444a19250ce9d879116bf93f06b13f28c4593e13ea384fa1615a378c1314182929662264549588b10e57ca39a26c84ed1f18e6f8438b58548568af1ac5c8df4ec0ad50cc515237c8b0f64f862aa61324680de3d888932628a72c4528db12512521c47c439251724c85191136c2546d91328e4745c89d91121ca530428c5c86f2a651c07d494a3444538a915e2b44f9aa1b650c3196b2562e4b308f89d91f16c3549145436860a6a5149888aa5223e89842a7222a4e489a421728e83d91f10a4752509ca264c82c4438de29c5985891f5345487f31e5fc58d4f0db27c354528991f51130ce5)
(k 7 23 0x133095575572dc468cf1122424942349ca3a4295e1256049f08e982a48499320de2bc9d31433c5b85b24215eab99d08524ac089286d4d455c468c08de194c50c5274ad0b710a2c49109d09c841a4a5b93f28651cc515f55ca30871290ea4f4af146234a94244ed171171826c88b97a14652849d573543041821362b52525227caf314488a91576042bd4913a3550b)))
(k 9 22 0x5e84ec5792f2b44f4c5256939432ce53c0a716e5ea4e10a5d8a1ae62c64eca980ca568bd4953f2ce0ad4955529eb2a2e092204be81e4ac95d2bc618970792052555c062a4e49a4a59c9794f2b2a68ac82bca092a2a4bd16e5545ca8a12750c9c84998a8e85e88e98a4e8b28b282550b25e5797a0bd4f59d10a2e44fc938a31272bc998a0a5e928a990b0cf2a625cad55c0e24aa8a24eb985e93a27e19e42c8b8b75942bc4d372126aa857b3a14b42c67aae1322754518f13a4291d09315eb998a8390d49c4b93f24242c4386193f12e4987d11a0fe093aca869864286199e12e588bb23a31418a4849e90d594ab93a2ae23c3f87b27e27ca308515f28c9e8b112721a4e88d14721d490a306f49c4945681447f2549090a0bb1ac518ad2423485393d11e2dc33d2124eab8938f613a12751ca294127a4a49589d4345695730c121495571aa5250b05252b28c22c494a312125d3f2524741bc5189711612e9f87f29e2dd270d542c9330418aab8790c50814944ac9d167256494ad0c55acbb8a6aa60b63144e8852a65acb38a31254cc20d2755cb70cda661bcb5a0e18a9f89990724a4fc9f0b124227a9f84353f4a44949e92b24227454cad4cc8e99e18227210aa28aba7a27a9398a264478d129a2750b2bd0902952945c4d9332564844e4bb13e2b44844a9610fa27a628c12f43154d2aa09f2a69ea124d4d9))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3.result
