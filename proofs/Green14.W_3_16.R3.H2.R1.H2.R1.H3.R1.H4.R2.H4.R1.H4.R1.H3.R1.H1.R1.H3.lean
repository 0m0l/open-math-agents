import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H1.R1.H3`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
(br 87
(k 8 16 0x12529e0d124a55d532fa42c918a128216d39036aba4e4185691351f41f5452a40c69789e8aa8dea98a32ee17d1bc138444a94bcbb8e20a54347910d1655152313903f2a42f1a513534a5488a0e22d8a9854d2f2ee48ca9146bca6601b440952478fa0fa4f48e97725e4946103c9411f4135251c41f4408891bc29897853c4e47d54c928a98ee9391309eaa64953319c23cae93523a0f23789ea8291a422461250794341e5211534c47149c49d2f05b07625490a6609392f242a98e2358564770764849e92f14c89817d2f04e16c3b94611d1f454cd114614c49486a5e12642a7e26608148448d3325e0b6ab85cc791247115328d3927455c5747724e5ec4c4a29750da24a90aa609c9411c52356c5193d12352c0c69184953d11a55d5321a99828a504630ee4e4aea4652c16291a6228c5152123a4f5771bf44d09)
(br 47
(k 7 15 0x22e17a9782748b24204e9469792124c54d5709c84947125458abe14c518ee12612f274a30a61ed3f49c24e5e8ce25e4851102244f5434441c43683f0b61a4b2a4631e8991757c338934242723c911092a7e12a459792ba908631270c657c45a124785bc6f067087116888792422752f06924216ca308f594ab890a7e1dd33)
(br 55
(k 7 17 0x10909192553c1b56f4cc19c51445c4949e9731e5210b12e625c6d17327449c8553c5956f08b1270da90a5e056cb3a4e4347922e215732129c9261270ce23c5bc22d2726642c4cd17215650c22d83689988b1332043690a3946915d04493a54cc792351421410d1e54524a3884296221a30a661b40c24948e8f22c44486d0890e24ea42394bd0992661254f44f51313d4750915924e97897a4239511)
(br 71
(k 8 17 0x7d4848688e92710410249ada3943442eca12ca1423683250925e474285211e44e4508d20610828689929a1f4a90990674242d83695218c931ca2121f43090a4a8b68908852547297a0995b4459334441f41f4868614e448ca59274242ea84a2217342428d654741f418c9fa8a0c64589c8c24281f4a953414b24d1d0932f48888129a908e215b18f325272666048896b133192133435114bc4cd3f153222604b590b1a24bd351390bd10a6483ba22154368d1132b284394a0ee2bea994f25e918549092d648c31926928a2897a7248c4bc22d3927e99891a4239422c48d1142513)
(k 7 21 0x4d271271ecc981f54c3191714622ccf94b025d211ca077484cf97b0d624a998a992756c8984847760dbf15b1caaf92f0fc0992a49c87e5ac728ae1251325944b8710fcab83e45d3f2de1164844cc4848b0da0f98f2ce54c8704b87ea78498a129623a88888a4e2141694443187e169445ab0a121a272a286d0f21ac909670c6b9a6639467)))))
(br 100
(k 7 19 0x29e52d530fe0fc9184985ea424cd2f2be18c4248709f87b24c8f2f60f624c9722e0f611e1b23d926b5849ca193329ea986322e57c4bd230f62588484994f51c8b8b614229e24a17a3e8974842850921c3f8978de13a2a43f85491e214849262224943f9332129184285ea4a8b93608f25e9089788f4e50b)
(br 94
(br 93
(k 7 23 0x49404aac2509250b22142f8f6978919322a45789b1231364844c8e505d0be09c4948f2a43f90e10e184458d10e421c2664587b4bd110af0634bd7712f2942bc3f8960771ec478870feaf85289b15225e318ae0f6b583f93f2b244c918d91234cd17)
(k 8 26 0x29650d2115b49cbb8485270da24ea2a5e0f60dc3fb162960ee93a4629e2589f8b6152b5892847819c870ee25e48c8f4941d8438ae5484e8fe13a379360b953cbf85727e06f0a50dead92618d2f28e13c1424d82f0be4389c8fe126b595f11e4582a47d1a21849f9272965ac97852ca39265ec6b06c923133246b58a51ac338a3ab63782a69293319c9b2bc1520de9c88522c978494a913a2149b45c4e4a284e429645a8a49a5e12647824caf1522244e8a11321ec52c8b27a12647a4225e43a1627e53c9987b09b15b0f21424d93d16249aa62aabd94b2d607109311c478de0cc3385308603c0f87285e13c1f80d8ae14a126358530ac296498673061d84589314a3d81f87b26c294548c62d68ba5e24e4fc1f85f0ee1fca9897936af82d81324eaba2e4588851ec56c1ed2124c9894b48c2749183e8269251ac931365789089783e8979329084c9522425053922e4989792122c23d5f42cc7))
(br 88
(k 7 18 0xb98ae5acbb94714f27e4bc7b24c4b95f09348c425171570f6438424932bc28e49c9f93929a4844c83f24c24e444930ee48c9996518e2122d64295e37837af629e438a322e14621c7b1ac26624a438af8afa5e45c6f444a793f16f27e3b837837a5e5784c94212f2bc8b88711a4a936126145444852ae29e4e4af14f2224f4ab9822a42da9783787d0e2578a122e9083789091724c7b09321d0b)
(k 8 22 0x24c1bc8584bd2124c439724fc3047f02852f04592651c2587f1bc9184290e246ab972a586392f27424c7b0d617b08722c4450b2e49f86b25c2e64984452f0fca9013aa593d0651744a83b8c742c1e9524988b12e47823c04c872a44a87b0de4d80f645a220f60812846c8fe44443850a5e8b8bd8afa2e59cc7846aae9186ca8e27e21c9191e5d8172509652aea586b1361ec26d1728c1825089786f063863a163785727e23c2f8ad94618e9195707e6092627a22e1769793908748d11117604285731171a421d570951e53304bc86a6688893aae5489193d2ae4e89283fa2e6c94a09a91e3186f17642caf)))))
(br 96
(br 88
(k 8 17 0xa594942442424d49043926ab9392fc42811a1ccbf15284884a728885f89e9185fa764fc4fd33099a4697821249a4628c1bc9b22221a9d92b49c0c74ec158a90b64e4930b9a76518870ae8b649c13d5fc9b9134ec48c991ec8895512a908908932225bcaf850d271bc232909374bc4859b2f629e849362de5741c5395ac4252b01d8de16c518850c64fc95a668b82a493818e46a125f92f4449d81ac4dc7d31c95917125222849570a291749cb4a9e464930bf16c24a53c9e9262965f85fae627a888499352542fc974850b)
(br 76
(br 133
(k 7 18 0x4984a942534a285489a2341b20dc90aba1f41b29ba9a26aa78a6a9228a9591912907b49c49ca794d4853d2fc24e9a85092112713446a8a9785f88f1b25283e9191bc18e93825893242424a9232222b688d49409e8d623c638de083294bf49c8c91324221c9d095abe12726a24ea288524d2f0398de2144b95753cb9)
(k 8 20 0x12104448d0fa0fe2a4bf424998235094944e8848555114851d13326e9e826c4b87726e1fd3327e8c88c91d21293a460fa4bc47859c95a664848702853b1ec5292725e2a44e97e17e17e9d81ed2148c5c92f18c48c10e1ed3b55c7f44c28e2229794f11e2224da462fc4649994a3788e85f88f28e4dc4ad6b2a68493b08e97e8893f15d4644d82843f12323c37a4e27e4e8275231161fca515212b4452f1464984e47d12117e2229786f49c6c89394f1271262845d97e0de9988894f4bc4dcaa9252929c8a4a12a282546f05c8de013214bb1422224d84d9461dd330c753c6c92105d89b07b31c3f4fc1463e831c93294bf04d9762849b8a914328d094f4624428999762044cd5d1115349f8174bb484309251fc03f5f4438428fe2e83f92103f4bc930510f24088c92551c36493863a5e5285344ea7a266438952423785ac4391612728d3b1761763f89d14a4acbf47517))
(br 138
(k 8 15 0xde08727610ea1a9e24a1a4a293357c4eca116149c4cc9ea220f624c4ed252869fa4624628c9b96b44c4dc958b9a2697825e4788731c4b94f09493b4bca792724c53c5b13714f2225f89311ebd8d942c0f69283f973146a186383c83f92a2fd490bf0fe1f85ad7328c2fcb989f9465ac9ca7609d0c0ae651a7642ca292b4bc930551450feae8ae99f2f65f85fae64cc1fcc72842765187f10d52426c458f2348474348bf09a4cd4325e4089b94924a12f26eb99450fe17e40a7a155110bb36517)
(k 8 19 0x28613712abf85d8a628c565571fc5fc51ade18e4ec5f11e14209b116508bb21c1768887e13409b4351711e34a5e0de9582845188887e51c4783f8b64386944ca7827a1f4ae84d1d4126458a78de27286a5229e4d4a10a15142fc4babe0bf4ed1142c4cc42ca11292864bc8e91924c9d91148c25e499110fc17e5186f042cbf2863d891afe28c2b8a28be173524be9532c6474a19252329794f24c4e4a2a2218e50888a668ba4e1170c5a2e15145c3aac24d4ad94b2564989194229289a4e18e31a7e22e22e52c930952964e4ae93742c1751108f44cd9))))
(br 136
(br 139
(br 138
(k 8 18 0x8509e9562f41f8c70a510a3fabe14614a1429e8518a521c551b210e408438cf9461f93e13e3781acb989e137256b1b3e4ec21c2fade2729e89d82784fadea283e93d28c8517349c294c717f28699a5e29231c5d89795629a1ac2be4fb125182a48b13e15427c469463645088114a9e8a605e8932a41bca2956978518be1423f8ce25e9084bc891725ec9c92329a08d17a1b52f29a9b93d028d630da979275bc4dc508cf9464847f040a6e17c364bd13720c9f0a32c659c9186b24ea48214d14947b0bd27608928c5094a4acbf0a51250a28dab19334bc4ed7529a13e10ea185b0f6b384dd2f1ac50cb9937484156b3a922864bd2b07d1a213e1b8a511a11a2787f28c2f44eca909f22c518bb2fc71)
(k 8 21 0x1134e53d061604a6945057c6f2149c90d146145214b9a5e2fd271390ab13628d5f13b156174508b796228c26c9584da7a28c44cb79569c93e0b91769e9131463f85153d15f434a49734bc90a66192089a661c49797a232bea8a132aa8998a35345fc4dd45286644519131762e42c2bfa4219d3d0a293d5fc97a1a1454cc97a7228a9389395163c434a2ade0534cc51898a7a554a1817c9896121a999775144bca285f0fc5840fd3d2725555157c24a5b4a6a421769e90d2fca90429922645882c42729e9272865588d57c498be1524f42ec6f5b4146afb1e0c757d7f06f24e1f84f064a7a4849b92b13626e484a18b58b587b4dca1a7a5589e8a12563244d96219f4acb1895adeaa93e02a9765c89314626c7f08d0a11462a4a1a7a24c589272fd0909babe294d9))
(br 133
(br 132
(k 8 22 0x2260e258821d8d1272fc16f5ac438af15657d310ce17e3d88f2824d4635575142652b23428a46b3a26a13724e8992b5b47d05589b97eb68af025c3b8931322484b84931c1891a1541545d13e588851521622bc1e8512aa1d44588f17224c9087d10a2a46d49409b92e23d57234b19271571754ac89889a4e9a89c89296d11a22c2fd314dd455f421d150988a3ad623d450d158c4e51309f11eab89baa62ae9a82645786711323c624870d636ecfaae51c5fa5628a8a864d474853d)
(k 7 20 0x1844f54115912f26438827d21073125485412eea283884dc55a4e5048ca9a5545e89ba8a25e86ad2548494610ca8bd154995e42d29789914544c851214e417d5152f0bd49c9089387b0b0863972428504a91c45159f4bc2b69388d13e47a4a18e13d31c610921b42e4855e5151270c727a17a42a5e51cab8b1344027d5f64cb08af33e97a8a524919772c627a5b4b1a4a2c6ba89ea5659ca689eab2b585f8265372a4d9))
(br 137
(br 151
(k 6 17 0x2a40b98b9956d297d13b5a4c090aa28235455bc9395b17618415230a504ab4342153d1494d45651d1732b26ed7d1769c82ac5486b1162ed451b45149e93954533)
(k 8 23 0x9f28a1ed3b2624e421a2fe909524e5330156b7a7a95a1221a15f4f5092725143d8d95ac2a23022ed212729d93128a42421aafa56438e555c1892622ed57306495452a25049e892a561caad93b2ee59d230850918e527c7b26616c3582ad450459562664f84fa7a1569aa121ec15e998bf4e472ad628a17f27c72ad612cdf99f0ab63cb79832f61fc5f85b116d582bc0fc9a87f57d091b24848e9234ac28aab872895a12af90e2d6bb813290af25ac689451ca9da6e11607b4ec9714611615228a8497e28cb385198e438528bd13c4f4548b58bd23a9983188498e908a68cba1227aa4825a4295851b360a94255b1332de9d89d93312132e95828d3b2143b09c9214f48e94d17a4ec7b1ca4f8c98ab8aba664249f2bd4702f8a90519164792b084a56578afb0613cab2de0458e557cab26e4ad8f28e2fd27))
(k 8 23 0x1262760ba9e8a527c9586b02653b0761ec9f2562ec578a114a1bca99471265f9271624cc438ab25e0389371857925e26e9995728a28a1f455ca8a1a4842324c45fa8a4c899a720fab695504dd3328e4ca7a548184a392f5e4ab9451ec152a291d49c17a9d92527a5ac1b43d92b4bc27a9b9a24cc478a4a4e8a84dd450b15f44783987b1722ac4d89911e1fc2fc4acab0b15ac971768e96712504ba4ab6aae1215146d05892e03db262497e2ec8d14349c21d154247285485654508d266ab92f5f4494ba9656344253912f49c4242b2929334bc93a2a39432249ca296260c99892a5e3948aa3a26e0a62ec4dd6b11e999474f41a2938929528690a918a3))))
(br 146
(br 81
(k 7 17 0x6894913b50424ca093f4844e55f45c8693312b49c8e8276a398f2a65643b9554843494910ab289389d93e23c9f92f2928c9092ae2bc3940ceaba762623456b06951c9780f62762590621cb11721625589881449f2c4474c91c41ecd12141ac5288d11e27caf12145d13)
(br 71
(br 133
(k 8 18 0x1342797a5ec52d9f12e9094915e2943242b24eca931e192cf8974845844e45ea42558514bd36468824cbd2bc52855a82ab9151492764f454971071212296688da10952d5d0974e42f64981f4c928e584bd484504908a4a12a28a396f16c5f454cbd051274528793641169092b19136436490aaa1b2be8aca465055753c2ac5e8b79414ec2f4c993b484a48578bd32a51d5703511a4f4ab8995152f0790ae0ae548c715957c3d88d13a24c2a4559320ab5f4a50931912ae558d195e2341265e93a1162a4a5504274ab85597a28a529920930a91e4648ae86d2145283ea823441e48d2ac64412e3e9561cc468c72645f81f95d31e5f4458ae992364bd5a527)
(k 8 21 0x2969d849a2a434559472664bc17aa781dc9d0d26884293e29e5296d14f5642969fa76276276a09520e20c2548369a28485c49d1092ac52961152648565411414bc525092ae0f22768aae225e4fcd10ab15299a1a0e25249905e44250d52c4995955ca39391092fc97a622ca51c53d3325e4fc4e8e52628ea462ae4fc9d92b1594bd1913b48457d270bb0f62465285e90e3242f422d3127c21c2664c93ec084288a9332f457a5e0f22d24c4978b4a2a49c71302264ab0938aa1ac4552f2ae4c4a39395042964ec378ab2b249c649832f46c8af48513))
(br 66
(br 104
(k 7 19 0x2124e48a93e2669788d07b25d1312f2bc4392712615e2121b4639623650b09f26427c8a8552744d824c1dc9f0d62549d93f2c48a89b01249f22655c86a8a1aca39312f44c8064be85e85a175152744253948c22a364bd14527d170870bd48c48d170c61ecbb)
(br 88
(k 7 18 0x2d6a3a8a03681fa6e578ae8468da36224aae8585b2864cc594a4818caf17d27ca9aae91a12051c255142346d0b64cd0913343463a9e13b5152f0a79230fa8494b2862e28e855d094348c8ab9331565a51325e958848858fa2f48e83249f44c86a7213b256524649435153f044d5f25e20c6f12609ea7855a7e0f25a49c90d23a2668488d23257a4e1268b8e5)
(k 8 17 0x12a25c25c3913a2a47909724c4f8b905592e2a4c908d1b41325c81c50b1722aa6483e95928a4e49f91548c49d172ac1e4af0d91560863c89195e2ba454728649b2309192f41f427c574c90f4a958418e0f2264bd152b083c92627c2a4c90c42c25e86f13a25c2120d2548b89929985b24e45c3695603d2a4584c927d911152120fa0848f24fca5b122164b8154ac88495725d2324ec883ca26558e204b14c9f08ea124545499226445d811b2288868858af1332ac5e83ca1aa593f13e28653c4f96f2b243863a5e4742ad170b91350de5589f15712757c57d6b2f427cc915f25ead84c8ab22e4bc6489f5543952344d31)))
(k 8 19 0x49d3b09311624e6393a27c2ec2c47913e0de27c484c7274bd09d52424c7f45c28e49d3b0498532d619c63a2e5a4bd2ae5488ca3a232958aba6639404f9625852355c55c3f9266041fd650a491a98891a664dc909274242763784e85897e49869090a7222c5149d2f448420cbd2a417445d3b27c1bc0e646a921a50914721228e424918692a49caae85819d3315255c0c20f64e81c57f11aae9390fa4f9271ca2ecbd12e27e13eab9171fc2961849e86f0f64fc9387f2f4bf44c0f41bc4f9172269885f49f1841e52114a0972944d9a214a5d9b217a18e4ac1452a44e9262fc4f97a5250b0909262324dd174ec91913054a26998938d23952f))))
(br 151
(br 81
(k 8 21 0x325151331155bcae88a8a92149fa762aa57ca092921a4c5451331672669da7221aa485285cc7b4ec4645749c3248c89948424214349c4f95527a8a8b1a8a0594545889f232b7868a724fc98a761ac4582a29ba764f4869212fa464459731152adab24c27d2b45cab8af050842aba5483daa20fc344509272ae4ad4509d03914a23cab2bc0ab26a5145093a998a94fc4d4548d20648872c4348a513513d0fa4348513a5585595e9987b2569c8428af1410e214a6880e4af604ab0478672bc4fae61a21a48713f1ec4582ad1d01f9922bc478bf2742ac6d0ba234a145513)
(br 71
(k 8 21 0xa29330ab1cb03590a5d46447116b5fd9f2b61545455d2f51514224ea484eaae1562842820f25788b1512f4509232ac6382848b0a12149f45422ca51320fa4cc988a524e2845793a8988989f0b4a261562f53327652c6382ed1349c95a2a2264cd4946449c868ae92718e2642f413c348bd2825581b4ab2842ac870a54ec434bb4cd13126548124aea2609eaae8984f5132f455c578a1176b98869572a6285270ab13e9d886a9215e49c9da3a99845889a2a49c4d94b27663a7239433a4ad231234644c93148405ea824d49da264848692b10d2326894f45416f2be51d4d64ca4b3e13b28221a6894f45453531292a586894114144c959212ba53c989494e42bc36a7a0355a4468992624f4a4a8a17a17a2848b0490da1f44f02794a1bcc70af48527045a4e4ac428c755d0b)
(k 7 16 0x5148c85c5472ae5f4a58ad89cad2172a29332769e842ca2a7a4cc9494d52431d23286465270932925449f8a12729a85cca1a6624c27c91a328e85e807e5da8a2763790a0b49332764e46f2ec9f95727455c4e93e13a5f82fc4e9164ecc70a2a664d4a944c4741352b6b991d172498bd276989372ae4ac9189ba32908e5)))
(br 156
(br 71
(k 7 21 0x2d29595d42c485231a24d48e94326614526498a121410a08e249ca8881262425732ce644b6949149212574a08c94d54709907e61ca0887212ab88ea7e898e509f22621c9992b2a62268484acbd12731d0b0a7a8e908899460aeaca5251348c2fa7a27686915)
(br 139
(k 8 15 0xc70bf4846c8f62c21744cc6c94a6a4b6899a12bf89996f1b22129bad61551fc67087242a185289d0be9412a4484ab27c5fc2a49593b27c6c8a3a425e84847f14aa78988aa9622be91891a42256a08de2825fcc389b92750c1425e88b1ec364524795ac0f24e8a51fcbf5145cca497b1b29f82144ea7a2846c9415344dc5b46c9372929e8af96209f4ccc88bf5cc2e64ed474845cc5fa268e816f2156b594af8bf17f09f17e4544853f2de49855a66bd89b0588ab5ec3f94214559442a5601e5155ac2d94a26c17c5fcc9126558a116b2fc50d3f2aaa484c51d2265bc3f9492561514fd0d04293e99850d73454535554eca3)
(k 8 22 0x2ac8e8d121289931030a5bc4b44c57a8e50c9e9374cc2de2bca387f4cc27c9da624fd6b2a657c1ed2913b27e54cafa5624c938276898e51474d49f1234844986f29250c93817a91aba4eca992b2d65f80bd27c9b8ab0debf8670fe899274744dc8993d0aba465249e97e1bc3f89195654d0909d8998a927a50c51531282a392b27c5f9530fe49d6f07d123474a094d2aa4d4999292564c49393b57c1269093b53c242a78908a797a07b2f4b58d95145147d127242b28a093a2d64f4a907b294bf137246aa95712b226484408a2a464f8b5a9a09349d6f1494d50b0931564ac909231ca9f9321132aca493d2864ac499330af5ad15052d574ed0d)))
(k 6 13 0x11d09faca17ca487f4cc474612760bf2a52108527a2842a49313d23a8493b5740be2fc9d92b24c22c5ed3b27c4dcb094d28213a68868b22475491428aa2e2824ad27)))))))
(br 114
(k 1 0 0x0)
(br 94
(br 138
(br 139
(br 96
(k 8 19 0xfa2f820ca51662745083f8a10a153c7907913668a7a14a2cc3c88d13637886891847029a7a2cc238a18fa9b90d0b3129284711fc4182863e87f294498a91662f8a2a4a2862ba9287153c5fc1e46c8b187e928a10714ac31c50a92ac90e07f1361dc4cc831761342c87917f4353d0bb5243883c9a24953f1451a231c0fabf89693b2ce419734342fe6dc313062169ba7a4ac58caea4a2c6a78999669782a49b13f1614dca192f2841e43e9262744dc7148413a378ba92f1452749f921624278599422f6528bb1212dc4fc4f49f885ac25359f13d60c0fe4fd9f63c31299afe2b2a78a794d095ab2256528fe4cd7515519f585211331614857312b2429787e0fe48c9597b12316163ca19ab4f44f4bdb0626e5ed6709b4844852f09e9420fe184a5136292b385d543282c092f242da86049d192234aab1206f2743d8935cc33e3f89da42514b315421c2786f36495)
(br 91
(br 176
(k 8 24 0x176524928b1a1615224c1f8388b92744f8c08c08c2274950254291e5650c6852a4b122864849c92b67415224c5592f625110a2a5617d554c494128a0e16d51d1214f5431b53441c450a9a2eaa49390979562ed1121a2425acbd963266534888709274f4a483da6e42c86b3e0a127e5f8cface4856515426602db3e3c8d164430890a5219c1e48d0be1b4ab19f1fc255b504489e21c429761cc222469520e2474cf93d1c21840e2c8a5e2d667c3f19f44424a0fc8e852da89296910e949412942542a48d08912f2547909511259b121520fc9312513d242504b921a24a4a81fa724e8d61632429b81ed7b2d60de4fc909562ed4313f090ac697a4a28688949097ad63853d5744dcd9)
(k 8 19 0x6d50d24a13907f344da89305c85a888d6216a6b1a156524858e11a226642c9788624aa696b286cf84f8431662be27e219562344989d286c485d89d0550f24a88d1120f21540f292923266174a69392544e85297620c468d60f64f8a195f09f4ac2752f12b13a5982755f2de559336246f1373640b43843c8de31a448c68e22855d1330d14bc4bc4f0ba172a88929511253448689311a274870344a88d65746c94a3241749f11a2745483e8a24353d1431a24cc2a92a38485))
(k 8 19 0x6b48c3e94d2566249393b2ba9e893814d176359a233aa2ad2b1849a7628abc8c74bc1c559159364708b38d10fa1565c85553d08214410e598830aa1f4208bb05127c294978c26882a48702494a0de5586214a688638b3104279720fe0ba3e8649a22c86895929204dc2b1f49f0b34bd3d1e44dc892145cc13691a7a508958638791b24ac1f5852f25ccb0ab24dc26e9297e59c4ac4bd250a92fcb91452b2524a112b2fe2d24cd2f3445049ba4238a2206c83acf87717260cbc9493025642be9eb121f43895d25e07d2145643f98718e1595ec6253b5fc574ac92527c871592c60da9393328a18eafa5e0850854bcb91251e44d85c9a22853d038a4a2e5211492764ac22cb324a2e45249593e2a4bf44543)))
(br 111
(k 5 11 0x2dd4f0934ec29e428a0a1a514508958864ec4358d2ee97921)
(br 91
(br 108
(k 3 3 0x10b27a16644cd1)
(br 133
(k 8 17 0x9e8908b794b5152516627a0e24841ac5754b4bd252525349c835a56a7892a26256bb89e897a9e5149694b59c48453cb48514714944458d14b4847d49c304b889510a604889271550af49453d770af1274948509f20c2c2c792525a25e2cd4f52c7d2929b821897925292a595d5040b353c9397b2429294114f15424a3e9672a20fa4dc94a9e0c7ac24447d2429e9490aa504c0889574610af09e92f49c4ad7713e25e9b84f46b0a5494ae93912f1554f5a452c9e94d14f4dcb389ca263f852d4f5ecd1)
(k 8 18 0x9e9a226e8882ed9f0431822ecd12821a2182a4ac24e434493a220fe30812a6094b2229796127227aa49374cc5505d94b53d250b084aad6344c113767c4fc5dc9f9a3166b592b2964dd2f09fabe52d2512f12f4ac9298b12b33ea5833aa2a5e5243f93724a4fd6b53c4dc92a723584dc4656b25a56ca5a5e5d43454906897b2143f9210de52c2ad4f17b2ec4bd4150c30453cd12c21a29f9810c1564bda4a12f56d11575233120fe15e142304c195f14b0da689411f54d30a2fc1c4a0857d61304908d131e4ccbb95923a0a58fa689452f65049080b8431a25ec4287d4cc4ad25534535834fc2d6c4a7226614227a3ea9a266344a0a4a2be3446d2429383e8950371764fc3d8308372acad92b67467454b120d6098118920d6344aa9511b4266515671454accf8b5b1227dab0c6ace2ec4cd3f2561489c98315431a4dc6d0923458f4bd13)))
(br 96
(k 8 19 0x5d8b3494689b229e2a85f2564ccc487f2e64fc97a76020cc721c31c8f4bcb595f27e899270d124e2864f41f52153c2c28ea5e27a4bd3312f44410e12a598636d41dc4847b10e24a3f8de1361bc8f09f936528294d125e53c930932a46b09589f97618f2548c92b2b64dcb324231d2f03587f53c5d52f18e12f2325ec3f2cc4cd37226928bc9212222a84384a92953d4367c12606b1c46f119174464870c71849d11a1e43444d97b2662326394a0791c49e849a323e89288f04398e23c7d2a42746882349b4f48c96625e18e99813c9f9363e85309627e6886311e136598bb1191eca15752305154f11a274b324204aabe5983e849a9e508a51fc938228529a21f48f0b34bc1169789784e89794a928a123c9b87f31d0b)
(br 136
(k 7 20 0x49407b514bba464bd372c62ee9982a842a5e2ad671234ec1a291a5612f24a9b8aca662c250897a56524712de1371a2918ad89196b15659d37292246a189ba5642867d371ed5f16b02bc7d5ac458cbb2659cb99771a29792d18d58c27a9786c8c72ea2fd254ec909490afa4a91838827cb586b11642a6e95a162ce31c31d6f2aa20ca191e25a4dc1e47d172504918a12663444bc68a864ad27)
(br 161
(k 5 14 0x12353c979a203ea82345250b49a22ba9287f2f661c9fa46479492664dc2b63452f49c36539)
(br 146
(k 8 22 0x12f12725eae88992f13a325891a253c2beae83e8d124c38449d5d29448449a9e282484c90cfa9e0f234454a4e282484c90fd0b0ae893252a785287125e29e56497abab88a7b02152b08688a9144a0a461a2156324378bb1e413f53c38a4649c8992127448c48c458a51c4a91ac09f882a7a82484689b20792b23894d10b10448c16c308f25645ac30a26c78ac9235940f21168cb1e24ca90a293b1234fc292ac92f53cc4827d132a49b927036a5e1f4baa1638ae215f53c8990b604156324918a93021f8a20b4b3e57449a966ccbd91926e0d61724aa16604a680745155d059ad24fc998d6919194bc53d6327625ec484f93f44c23c9786f49cd113f16142c9b9b238485)
(k 7 15 0x4cc44d19086a26b08a2a9e11944c5fc4edb7079675330b9a1aa288691a2bab49275041448c9555440175cd130458c744d5d24e53ca109f8e20be9e859d3d0e2998c7aba05f5fd19344296b4913142958a09334845dc6891310d2262ba9d83e53ca28bb9134f4468a089e9a244ca292149d0b))))))))
(br 146
(br 163
(br 133
(br 111
(k 4 7 0x11e2bcd112a24425a4e94b2421225b97212f164a5)
(br 150
(k 7 17 0x16628a14c4ed5707e28a4c4515751452bc638964bc8506889613e9083125e21cb70b112f09f5d48524e31c7b02344b2bc49a0e2421222a5112fc274c111e2961525b93d25e57c598708979524f820c2a5450921ec1b89d16d55c9c93e41c609621c24445b97e09e94a144a588723c4e9311c225e388b10e127c23c708b12fc5c98e03213a4f88f48465)
(k 8 17 0x234be92f0e129ea28c915d2ca4c49d857aaea583aa82282282a593a04eb7aa29411c2d28a583994f514a0b3211e11e5496f28a57c598a289e2bca784787b2fd8109d27a2fd390c0a9616e479650b912a5794f093464172128430a2aae5ec9896313d5954b08c9321943d99b1075f4b107b0951265784f94b2feab94f61d9f09e93e082644a29312642c47b1822b653c9c8a5a8a4c4711342bc554a907d0af25ecf83e89a0ca4788c8e22e49914544423cc131c2f25c5b92fa4f4b284a93aa0a422be162a28254b14842dc592c214f6e48504d13d1c2c2a9612f29e244908c730e5f52709a48caf94b30428a484649a52fa938194e417eafb3e5ad75)))
(br 131
(k 8 19 0x2f62b64bc304a292f1621b4b592353c4f14f2f6b7848c6f11e2f65b8932bc12f06ca989e09e0f82bc850f225e4e8b59824e4478de15c21c630b304ca964c4a792f17657a4614f0c6bd9a32465ac25a279661dc2585715ecf81dc4e8a90da5656f10612d1acaf07723c2d94f17b2ecb74cc16e578a789b25a3782dcaf14b1bc6087b2be1b89995323c9105b94b096969172264bd3f09327eab855d4b1661762aa126a5a7e2cca7b3e04b67c5d95e09d24c3d8af10e2685787b17653c24d2f10e588134af1bc23c979531262a62c649a7e2a65789c8f60932bc6f26d2107b1162e423c9d09d2ecdf)
(br 111
(k 1 0 0x0)
(br 142
(k 6 12 0x28a8c95f22252c13a2fe4fa260d144d451814bc44d2b0c144418227d19042a2252d4548c93a661a24c491a7e17f52cbd95f26e32539)
(br 137
(k 8 20 0x2e85893e13e3a93d2460bf93e9993f025a661ec7903da4e22c5f8af27e0c89593f55c4c49398e4e858822c9f2821ec9d1242c2504514d12757515924e3084ccb11452621a2515272758112733a09f25e9987b246a298324423c3e8116bf93e10e4792357412c9996e0c64ec4ec9f2469f849d452e4a908f12f1cc4cd3f09e266639233045bd3908f15708b31c4d0f613c378bb0992dc63d9f07b4fc2ed1715e19b3162595b19f4ac6951111e60c4647b27c1765b8a909a45c3d89d13ea088ca76908a284f8a922c578b717f4e49d86b2563056b)
(k 8 23 0x9e31c598cfaae2f647a465bc578bf04da462dc4b12a53c90a5a4dca59390bd82145bb3ea792116629e63a5a0b7246969930cf9625645ec9da42b193e2fec38a789f09b13e5acc709b07b16e4fa422783d858c6516e4f8b324263c58c5d96f27a48d4f13d5ad451231362ec2c56b57c53c9098b2d62441bc4849f31c265872be9c807b67d7b484484a911113b485452725fa2e021c9f2b227a1bd9f45c918bf11e4852d17b4445798701cd232fc4faae25aa5a5615d15706f2c51129e18152d4548c9593912a4853302b94518e2fc25842a7a8b827a422a64c8429612b652cb71214cc47899a569f826d231234cd2f0931632764acc989597e5fc465430bf0fc1bd5f17f4fc4fc5f8b713b5144f45cab8af11e4bd27))))))
(br 108
(br 104
(k 6 15 0x52c8327a0410e68b96209e9d83f90e27a4888993d2944585b91e1261268b88f2be4a823d4127423a5888b93a294264b72cc4dc4ed1d26c05291e49a962dd0b)
(br 50
(k 7 15 0xa581ac4fd4b1164986f06f1ed5330257c2644e9822264388889890e29e2fcb118229689a762764dc889554841764c87d0fe1624989d15f2dc57c4c96613f57c951692fc4ec58a6e8b84787f14b16b2c48888f2fc2c4951654850b)
(br 56
(k 7 17 0x55c83aa620e5b93b0750752c42ec4793f214214950da276a58428b33041264a91109f2c44c8f21b12c4515a45f4a98bea161e82fd112ea2542ec94a2e52c55c8b8f22d283b4a06d144258290512145fca98f222e2568e90b5a42c51164452c24c7910713e4a9133244ecb68a293b16e4754b1175642dd13079244564a1a221522223c8be87a5f827c3c86f17eb49622265a49c8c11455f01149316e214888f235a25285afa2221e5691924fd37)
(k 8 21 0x28229413e4c8e094a2084f89b2144e89109096624d071171322944788713624c23d0b304214b10a913e2b20612cc4dac20a5304411222722b2305616842899116908227da51524288383c88e8524296226e534aa94327a88845c9f504c0864a42302132104444a96a42a49118116415b1cc2c820a16e0a820429116a428ad25f42c9621520992c479059504aa83ca4222264ac2183226a0854a42152588c95e54505fad2304898bc9612c45291113722e4ed211b40c2694291223041045a4888c12725542914ac8890af214abe8588c88f22456d02087260488858ada0a8ac860a42648588b21321624f82c8b11e4aa8c916626d615747d))))
(br 53
(br 133
(br 111
(k 3 5 0xaf8ab09d24c978af)
(br 150
(k 8 19 0x14a93abe5ecb5953246062194258b30be17f2be938c92465ac851572dd4b14b1fcb785795f24e1c22c460a96182b7a6e296c88ab8255272965fc4f55f23c5884f05948549c888b71574f452d6f2be578958fe48d75063a7a2fe57c31c8f0b72bc2bd2752c57d6319f296aba0e2c614b67d574844dc5b89591e5f82c48520e8b8aa8cfad65bcb495726e2aa0a5434588588e6b589d51457cb5b020c655d2316b4f47085c451579194a096917f4f5630bca964f4ab96f49d2f)
(k 8 19 0x649572f65954b2fe28aa9897a5618e54d630c7ac655d0717e2ae898978bf45c2aab08b125e31ea594153c15c23c41caf14b2a4244c71532c49313911e11eae94a162162a285749328a4e852a722fa2e90a0854bc478bf1ec0fc0ae57965282c79172be4bc4581297e2cc469320a7926528b10a592620d2f16657cc117d09323c1e4a5242093294c1093694390688952bc3b87b1662fc4b14f0c14f4a9852d8f2a69084f54f5146d4b493d50429eb4ade2a69b83baae5b8488af982504262589522829093744527)))
(br 139
(k 8 19 0x26460c1bc5b8ab27aafa8a58c66c5d56325e4f56909c9452dd2b12f31c2fa126b28bd96e1565ecb29ab41d5309912f24c2646f2b22ac6483796eb189b94f4f41fd1348425eda87f17e1195149094d26e5897927a888688b12b22fc908322428d117b4e45daa629e91854c854fc2945f92f2be8892b18b49d3d09d175254ac8bf242b183a85496238858959242cb856458ac657c9ea0e145214908af93f4dc4bcac945292839271412dc504af99f1bc4fc7f17e48c44442a56bc89e83d82c46f12ab585f1534bc3f8b4b2642854d752be5254520e62c0a95148514526c3f8bb0a910e638ab13728a88ac60ac90aa9af6058ad64dccf85f21433a5614a2ac4e8a913d1b4b75bd2d)
(br 145
(k 7 24 0x16953c5158f01fd072aabcabe07f57d3d17e0a48fe043a963f941162bc96515e55d0713d53ca9afe27a888a581f8af31e57c52d572cca79112a6978cf8af19f35e14904e99f6944f51121ab59a34bcbd9750af25e54cbea96bf8cfabea29310c12f25544e93d2968e826c978775fd191972be4c55711109b2bd370b32a6a7a660514c15e4a4933434a795d07d4753f12d2ae9c913)
(br 131
(k 8 19 0x2f2062ca924d2116e52cb2a7e5bc5bc9ea724a4b58870478af2ac53c614b75eccb9630d7b162dd270b7296bf855a7e55c2dc2bc5242a55328a5b8b2a9a1229e8b108f09d6f1754fcabad6156948434ab4453305481f8ab336465272f652d5310ec18ba89695728a4e54b2f65ac439631beaf85ecb710e4e490a2605da4e21aa2ac653c2ed210a7ad22aaa293f54c13693b2e0b14b422c9109331cd59531834fcb48938bc92251581093916cb86397d25a90a9603ea5a23cc719b2960cab595d31e1754512d4fcc19690ab54d6f0b584d98e5149fac654d3d22619f26c296a993f176bf86306f21a5142745d1521842b93f0c64f56b09b0ceaa64e8378364f4198870c63856f0c0a96304438b58b366c52c570b318c4fcb71763857906f18e4445d859ad65884fcb5a1a55a664a52f)
(k 6 17 0x25624eaf92127e4745ec9783792b0f62bc318c711693a261452dc8e921232c785155f2ac4bc9f89b2f652c8c91d1be4e4a793760c4bd1115726e4e49fad611357c870aca322dc8e92b26ea9893)))))
(br 152
(br 104
(k 6 14 0x41c889452864fc9b8b59232225d5330b149c1621be53c9d52c919372ca60c93a1605ed6f4b55945c5149ca261be97929)
(br 92
(k 6 17 0x25a5894b2664fc24e5c4b19552524fd452ba55c91a5e16f4b48b9572a64cc0c22452d2c4c192f41c5149793f10b49c9197e47409690a1649392258a222665f4a2a261be25a838969922649b88baaa44d21)
(br 50
(k 8 18 0x8989995f242b288d0c220e57c48457d1349c26464a1628a8b84da6e48c9d1c24b40dabe88d10a44c64857d272964ecc08311714fc9d08f20e4444289190752d2d14b25a9c8af9210f29984b5a326622e44cc721a2156504c93a309520638e242c55c85a96604be9372464e844c6050b2464e9550b23688d11315f49c908e15942748514b10b222be89ca26564aa84dc794847088d1842152d6844b41b89b0a62162f64444fd574b46109d1e414c889521362a44989d24e8384e8ab8e290842d2722e22e42d212464c813a83a424cc91863a5a9c96210d2a529)
(k 8 19 0x2954942c869be4bc37cbf17d2222344eaba44c588a905651320e388a924660441c869234e53317d0d8afa4cc649134e4a588d031c792662faa58a791a389371924e94149c132266429810da266548912c445c49ca50792341e50d10d48c9d0df4a42746fa820e26495551448c8b88b97115210a9c9621072c45d15b2fc08a58a160b32442344e962324590611621790212c4850a92947109b0d4184bf0859274345893aa5a5a2fa25a8b842d2d41c5f4790b764489a420648a55142452d1916045886d5e41e831042a5a548228221e41c42fc54842962968c2162128528712aa2644698115294844c6fa522c44d06148441))))
(br 174
(br 131
(k 8 21 0x2dd2d12d444b08e10ca15627a53d230f624c9495f1234e49f8a9a4e3c8c995b2ae15648d331592f64f4b295f2a6a58df30643857c2e8e128a48d3d14b21d0b04f55f21d17048c5d296cf94f08729a12d21c5d2aa52c5b9233022ac2754f1c299853c4f16f32e56d335a458c22d3321625aa587931c5ac2e94f1c2a282e84f4b4a5a3848eb229f84b45d0acb024e83305d1045c5791530ba09d5a54f17952c4f12d4f470a4e2c694a5e25e42c8b95f2464e5130aaa2e2aaa79132964cc2cc2e49d153296bc99118f3852f04394524e2e55313a1534cca293d1e41e517226558b293d17d52ca6854a5a29a4bd4542d21)
(br 133
(k 8 19 0x18b5a53b2961791f4ab8b4a76384a2a5e14b1f4b2a7a27a63c8b9232925345b54b2de2fcc085fac6122122195632ae554a694916315b19d3b4bc1625eca5b1e162b68b717e9b85948f3852d06516e0fa649451535554f1691174b4a792326e9c8368af10614f1f4578d10e12be444be9b50ea9782a4c11c23448891e3c82952f13a1d471048a5eba848896a5e3844ed1116152c52cd117427a6946a4c952c5857d0a91262641f58113a0fa48ad290857d7d16e898318930598c718d2f11118e3d8ab2c424c2442cd4b2dc23c594b7162d08b094a0ba8897e938a59451794bcdf)
(k 8 23 0x57c8b5ac1524f9561324444d87718e2ccbda762268e855d6b464a985491948c2b6b696f3162beac9631434ed2d05995f5fc8989f5144bc919132769f843a6e4e426627c4c8931568c91126e908df29e0de1822c55f24226cb291123a24c5595327693853d2f1635649e8bc93d1c24e4b294f50c60cc5ad212f5a4b7a762a65f84e4bb44c25e232564564c08ca2e4b12142145ca7a10a38863848ca993b5644ed2f21c1942464d8fa24c38962608489c212f4eca98af8b6afe4bd3d4444ecbf4b41835a47113b2c6272bf98227c244bf0c14f41c54f14f5940fa4998f2262d29d8aaa224c8978bf29e5945593d2e44f4b09652dd212528b8ad88c8c111328a1165149f4bc9689da3a9993729e4fc9c8df12f49cd1)))
(br 196
(br 20
(k 8 19 0x485131692b227a499191c23245492106d152274b71211832a49ea228b810d214bda8a4fd1316e1b4b489d4cc6f85a4908a92aa1f5174e42e45bc8896259470818511152bc84285895259470a1a4ccb89214b429e164708c951410a8885c8b210a588e14b45c5390d137c4bc13ac8a964e4308df24e445210a2b1e3241635acb11c23252d1321525b8a794518f1329792d0b745d211451524dd111be1a29c87e4a50b05ba7e21cb186f8a92962722a4468b7a8a9382dd3310e4f5ab145272a4899a22a99131452322a4af95509d18f49d69145444a4a5e25e0bb152cd89326c2c54b2f69682a4a5a5e594b795f27256c0fd4f2a637c34aa58d2abe2426482c91116e4b56949c4e59114b25e8992942c4b44b424ca94bc898795ac5bc859133064f4a48b5a7e53ca993945d07)
(k 8 20 0x90a5e24e2ac1595a49c85a4ab1e42c55f49c4442ad33272548df54c4fc242b293954c99a9629e43824eb4a4252c5d83c84c92621ca90bb2662f2a5a5a97a0e4dc4bd2b12f44c10a53d7b13a1e4549812ea0b14b48898e042a5a588d1222b489684db064e4949635145644449c92d54ca694f1534f4565651792ca1ec3f8790da3ea4217e2cc3f89f07f2dd2b45c13a4445da5a0524a994511a8b96225499a5a4ac4e85ca7a52c850f22f24ccb8961133444a92264e56b14b14d5a4708a593d0b48fa3852d49cbd87f12d0932d21632a64984f8931752d2c45a56104990a2a44fa2210a70a8a0b15146447d4e42ca93893aa628a9784ea9a17f54d1707153d2107937d0b))
(br 111
(k 2 3 0x42c6892f)
(br 150
(k 8 18 0x4acd14f4bc89b1c260424c69413ca926c24c5e5632c4958b196660a2e22e5b88f13f09990a145274b29822fd231232a425e4aca994f3051743448c5b5792b246495a9609b45c97a422664f425e57d3d45c9b95b44493824cc712a4fcaf8af0a592305d31c53cb34bc2cd5f0a927a8b9362465b84fd4b12c24e97842a463da0e0c249c5b80211f54524e588712147081624442793e2bc838fa2345f8b71722746d041a5e274638b704392aaf9822421f424c5d0b5906588871112fca90c90195454f4b29521fc49c9d23c2daa59813450b)
(k 8 19 0x27ea292b14554c43425e88a8a222ba8d2a0e28a8c88c907275231232222c4a593e0de8988b92b1111268588991709942c2691109d2a45857927a2161265f8bb2c42dc275173442549e9c2a2852d072262268b84bd6954c23c5ba1660a4e0a5a0e60c1ecc92661bc58d174bc5ed6513e07b136a193326e8886091124e0deb295b26623ca5aa624e4fcab91128641c9b95b26652cb725614b192be99b29e6445b9192e25a4958aba7a45c888a593d23227a5ba9a22e53c4eaca8588b94b44d21)))))))))
(br 134
(br 111
(k 6 13 0xd6968afa56252a7939052a5a5d531052a522544294b28a1a296a5e256514515391454b4a9a2285896a7e4644a533)
(br 150
(br 131
(k 8 17 0x688afa82156938b5b1e21cb18a086f1630c08bb58d4f145504154d16d42823587e1a256c21d4f67c5bcb4b121560bb53ca092231c6956b28ab9824c8b1795145b8b999f0ae2dcb317909322cc71562e231d5b52d2f0a2822cc71565bd6b1bc5148729e27e504c4897ae25b9652522d6889314cc3042d6609311223795b0a4982a097b2ae15e4bca7a6614b266359312f649cafb960c112a2c4b88a78d64447d2924c59f14b0438e23581c56d2b697835ace2c4989a29182148b08b58c4e4d11390499733048b06b14c3082bc7f3454b1454c4ab83e8609a22152314b49d0b0a516b2c45e54f2be48c10e5e4b996b2ca254b7a9eb385ad4528259d33030533594a094919357cac94f4f40ce09b1ed9b18e24c2aaa285da9eb58aaa66b19731565252f1492d64f458d4542d17)
(br 136
(k 6 17 0x4cc29454d3d2b257c5bc545635541069e8aaade2ed4516b59c564a28e2bf8a99750bd96f5fd5564448c9d89896f2456d45cad8a294155c17355cd128a25e4f43aa8254c5052342c17caba5616225e8b8bf1515e527)
(k 8 17 0x4289197521c9e97317e254c4842a1627424417648aea1ace28a902c889344224e113d2448508521602e5a4a08aa53ce293301946b2b2292b49c22a6a793367c3843f0e149c21410a388a7922cf8a92829191e2ea13e5b8a526652411e4285baea858689660e2a78488a990b21499a2eb98274448611524cc23c83384648b16252f16d153052a2e9895b29655c4bc8b8a95b45cd4f2dc42c45d2f49d391171672964ed7324e13b45c2788712a51422e4187d0952cccf88f12631c938520932d258c598c69450a57318e8584a84989b2164cc1bcbb09b31d170fd2f1451a24cc2d90b48c10b5a4aa86512a15f2923787d28291883033e4396659c5da46998c74bc9f8d6059a5e23c2dc599a25050b0fe53c9f93b2661a24cd2355cc1)))
(br 153
(br 96
(k 8 19 0x4588b93607e03f1acb32b631c9d88b4bc8985f11e025afe8b95722606748d0715222eb788b1230bc2f82cd2353c479761660b10a55ad1724e44c3f0b317c1368b8fe23c570b307f48c3c8b114a21419c830ee0d64588f18e0b34bcbb1231764e4b790e1364bc1545b1390fe2eca4852afe1f92b1168b82d612c9b45d7304d8aa31c3f9272be53c479234ec6f12327e20c2552f11623c22c4794a318918870b7aa6444a78a7a464fc94a0e33e2751705f0851fcb314b11757d1307d0532344e84794a21ca907d0de18c9f84f47d2a48b8b34bcb7)
(k 8 17 0x48ca08c95141f4a29225d4b48b09a213a1272448515227e5aca792714d1415851751451427a97a262be56d2715f4c4a7a7212f3028b96715228a9c82fe55a2e9394b5a429a5040fab994b2aa5ad3944d570688d6154b093148cb70a9a9258415f272bf90a1495152f03f90a338b3ad21565ba2e4acab8a285fd4529297a4e0a28f28b85fc6b24493aa21394bc54575059c5853d5fd17514ad95725622e9395216e5ac9d8cea5e2fa29432abe2e64e5411716543a89c83295f2145b84591e61c4e54124ea2829a558c95145797d1452a25ad395d5134444445b8b98b9a9e52ca09552c65dc988a0a229c8b486f1394bd17048ad24e96b24606b54c5ad111530af2a68895656c4a9311671895fc34488a5e2d6aa888a828b85a4a5a5e6852702bd4b0d111297b6a0d152d9f29e4c52351507))
(k 8 21 0x20c3d84188f294588bf15e24c3050b2761220855a4a68de31c2a657c978838919823856912f5845a54d1bc20e56c6f29a228c9514aba9e16e5482144f4a90b08e209a2b69e8c930441cb15154f1f448c0fa919532762f2a6982a889784294515b1bd071895d498a722d21bc124c11842fc0dea78c91362a441c934bc5583789b1564791644412626c95097aa64ec9597f22648d4511314d1bc910c94e425404c52922b98a684a93f09558495ad22c267d7531a29aa882a685ae60d64aa7214d1549c92f0d64c49f9192be44c91a8a5b89c9452a215f2456f12f5a41ecbf4445fc3047b0c126cc745c26c2495f2a2244214839112325289e8499192a2528790ca608abaca1d42a62daa5ad21a54bc7917f4640f2388820f2ac891a7a14b41c8b90612f52c9d89e12341c9c9622965649e8c156c1e4c911115e30513514d1))))
(br 142
(br 131
(br 74
(k 6 16 0x91896891824a962ecc10f22648b8e10d14e453d3d058a5a42a8a25e31e919532e62b69694727e5ac8bad212312352c9f927272a784fcc3aaa8b87114b2e453c9194b58521091ab222e48cc0a423129c8fe1262acdf)
(k 8 18 0x29eaea4252ca12323446f8d91272624e44854b17555455493aba37c1b48b8bd87f18ea589cab21ac978509174852d0791bec2845c499a226c9e9b232893860a5e48496813a909275d4369725249e88993d136525550df4643046c8fa3a8969391b20b14b41e45892352c2e52727244c6cb0a6744b45c8fa1653653d2aa42820c22d2d6142692101d2968c8918ca2f24a5552260e22fe418b09555d452d490a10f24b52f2266882843aac22f6aa9191f44e450850af2584564589395242085b89e1a24e48709948448d1356c524ad8418d92423e85f11744c8ca7a0a7962384851324845086893f1be4f49393a1212dc638af13c89972a289681943eab2438989452c25549f9230309a26ad2d24e1a2a4868a5ea588b887284284978f224e52d191391b29e82b243a5a25aa592727e4f416e27a8a5c8344d944ca5))
(br 139
(k 8 16 0x4e827a3791308b27c97a6624d3909d63c5a49ba8e26250c9b95548410a9682fd1916128430897a5a2ca988979c24e82ac57d311429987b15f2ec96a720f62f63783c9562ec2658d14217325453cab585212dc1a2116b99694e4d912f09550c49c4cc9baaa4e56113314295806299aaa898ae89a24e2c83a955155254908b11f4104bf8b4b5228629a99b22266b591326e0be2664a92158449d2f16b0b322c5dca11693224d84a9334dc5da7227236428a4aa4e2ca7a28a4fc3684aa7a50c639130fea484b4a527e5143c93315915114a978de10e3f893a7a44d190d927a25a4a93304f4fc4fd131332723f84e5330f64ad2f344c1)
(k 8 18 0xb74f4304d11691a24c45ba7237c53d272664bc9b9491722849185f89ea4e2aa978609331271825552f48c9b82952f4fc6fa320ada4291890a5e4dc688df2661854dc6f8bf25e5289193749c123485552ea3a848d272c208548d3d13d4654514726e49d2b44453451c2845b93d5ad39050a8e6084fa7627255827a9c89d5cca884eabe55421cc14bc274a2a7e1a26c8ae9331824dc9c93f4851302dd130c116ea395315622697897a7e53ca1889a569992d24e48c95)))
(br 150
(br 131
(br 74
(k 8 17 0x14f244b896b1624848b8a798d28e2b65ed230baa469489c9162c64a50b0918de14f4a54108942d2752429e5a450921121184b293f45c45d0b03798245d2355425e5ec604a09128b8978979822b25795b2ce9183045248545ca592364451d4f0614a453d851472e5330b7835a4ea092116210b2461846b33e60852d2332a3e897b120bb504b788b5ac514aca662de48d1712f22e169685232e24288ba723653d1be0fe42c49c9195e1ec15ea39290fe21cbb09d1628b88b11708542c4594b0fe4a46c92625e42c8b9232acd1)
(br 82
(k 8 14 0x6094714220c8c83ea1628e459330a11725b8c88b92168b8508429722443885c91214b4cd19133296688194379362ec23cb709b1452147b13c0de5c94915e26c1bd1711663a5e07153c328a08b5afe51c5fc3fa161a22cd2352c605c703092352c4e53114b22452c9192922eb3959129555491112920caa59310999471bc4b6441943e824c7d17d3d1ac06f51ca5ade57c33e888b32962ec4d90b4bc42d291be53c284344710912cc2ccb9093166ab8ab8be9186156305f4cca392329e10a22c858fe07b5ec4184b11642c4f0de1235242923f86f1c49b45c87)
(br 162
(br 50
(k 7 15 0x1622756d0be50c1625b51724e48ca589fa4298898aaa24216e4190b46453c8ba7a1a249c908710ab16b45d1925e12f49c8ba9e0c1345230498b72aa2a4832257f09b1232c49390b0ba4855b1171be50824c9d21622c5081bc9d2dc3684998e1165592105d2a4b9)
(k 8 17 0x2c4a123227a284978bd8e2a3889049a8e5c8a3ae61be2c43e93d0a42168c92f15b55456ca38291729e9411746c8488b6917464919491ac21c15ebc9624bca785ed19091972bcb0a25ea18344b94c40c1164530b11112e47d4f428e9191156c25eb986b262a48174adafe48ca79312922255521422e4389f96208545caf9472824a54f09e96223845d4f6f4a589394b4bc2e44283885b4d14bc1c5756c424899a2210a4453d0d11ad2306c4b11c43e85890a534baaca16204b274b90b10964c443841604245292aa28e45d19181152162389425045d1541522e54f0de52c5d8a584a5052113d1192b609e23c3f9420fad196d1120df5b5311311641fc4e8af344830911193054916d0871be8c9490b12da689211c40964393d2422c49786897b232e88a917c45))
(br 170
(k 7 14 0x8c8ab063d191163e8895fc47858a922f89992156c224478b496206d1222f956122599a228453c21c478c09be1fc42c4f1625084d8a91940ca58ada1be194890b11522bca48c89429888883e93d2b28c90a15e52c438a134483)
(k 8 16 0xb35044842145990e10a5b45d14f2c4b90999621c444a6227a27a5c94213a224d109112f2e44644c45c911068ac68c90e1369383444d90e0b821cd1094850998a78c6092688bb214b10b90cc2e40fa9794f0b94c4304871a2428548e2126244598bb0e22844d9622e81f43454927a4c40ea38b224296d1ad850a911222cc08410d22846f917058a320ab2c4439722223e89e9821622ec4bcb33443041bc42cd12c44486b0ac9a297888a7aba90a172b68ca2b227a266428d12c41a212626d172c47d0b15b41c4170b916246452d0b07d0608fa9e8891a2428ba0e22e43317f2da0fa9e9311a23583a8df0be53c988a11a21561264e9724384183892714f485311312422f87d08f2de5b51905f232bf8274b156c2c41f42f9829e89894211209321c9093a2acb919565)))))
(br 133
(k 8 16 0x5d0be312a4a3224e9e8951191c427a688895d431d3909390a2aaae83453d145624b18429554652f0959a2ba8294a596d4f54126227a5249896f13d344ae82bd272624289e9634bca59414e4b70b193708717e9892b2dd4d07f0b3a5e52d3d03e9174bcb792b2dc53497a321422ae4e4bf94a6882721f53d2325283f9424783f8a91195bc8b04591e26e3e8458fe638654a29754bcb792b232598458504951425988f1a2af9821634f44bc2c56d276ae9270c710a9b8baa8210a9582fc8b4c427a5284ecb312604b24caf13d23c56c9b93e1262d89e8fe4284bca53046c9a2888558bf1a30892fc5099118d59c42a564a4978aba4252cdf)
(br 74
(k 6 16 0x9c8d12145089e9472aa5cc5d94d2445cc5243443f5349e89ca8e6084cc9ca7a1330fcc1276978d945c4788ba4255c6f943)
(br 145
(k 6 17 0xfa5b43880be9783ea2e9e82fa62262448a09332842662953115b2fca287d1424bc7102ac9890a2a4a392b57c4f4af17e266979272e40e2a38c896755c9394550d1114752427a889821572824cd111175d521)
(br 139
(br 136
(k 8 16 0xb7aaa5c8c584280feac90a52972172c284ed5930a07d5ed555fc2a448ada276ba816468890972bf96d1761cd4509b2853d0b91c42dc1ec830a90f65c85884cca521c710aab2227aaf89f10642a6218521410a9d852a66978b388327aaa8344852564cc214388832945b93e13e13e2f8835142e427c5c96f4f410642ab24ac7f13b0a51c4bf4643442155f0a514527c31cb7aaaac8215632b2c885645bd3b4f427c52ad63f82e89f13b13e438b12deb392115f2d62e69d9534bc14a3887b2fd37)
(k 8 19 0x2c61632ac6890a20cb98344851c22842be2e922b5842a6610a5d810a52a3253c9b8e210a4f41fcb783ea7a284a516b4bc14a3d97e2624f5654e4232524b993911954c99a5e484284bf15514a214a29334f57f0851211bc979372d64ac25642ab22565fa9a09baa617617c8724e5253d13d4ac26e53c6d2be5149989d16613a2942943e89e51483063906508295851c429e5144f52410a9d8a987e2ecd14bc1fc5552f0874dc53d2b534594a2820d194bd210830fa2aa10a15232a7a1c52f272524b130421425e14a60a7a4ac988b1344304a1095a724489894953575))
(k 6 17 0x2d24f49d94515752c4bd4709796e4ec4fa6610e95860a7e8c85b94727693817ea3a3227697a9a23249cb592f31624ea495f2661494645c9654a42fc465214ad432ea4e46f911))))))
(br 82
(k 8 18 0x312948af9751514ac4ad4515f655310afa565c89d9410c24aca8a2241ca193712a041d2945cd911322e958a0a622e45092f21648c8c83450b28e2b6465232c245c41cb7a862ae15e83a6219b59c8390b4bc2dc8c91726e4c4e10838c9514429752d22a4a88d91173054f0608f60de6888ba462da98850a260f23288b8910f24a85849598248c284b0a2e3447d07d09557d074e5274f40fa8b91325622e25e9389ea0e9c88ba465048ca7e1133655501412a4608e14bc4bd51464a29752c222ea18244ae8ab0bb1524385945d2dc709230c14bd192ae634baa0e2261574bc9f1564c4b295f2ee54c2be5092f07d5cc4a8b9ade122358559a24c44fa2e1492dd2b04da2e4bc478609071f44a93148d39030424a3227c465910a2a323c90a1842157515d544164bb0a12444dc2a23e855a5eb99070790fa91a7222e44c5b847a462bc0964293e0ca9c95288a7a4a533)
(br 162
(br 74
(k 7 18 0xbb16114349caf96f2966088f1b244c3649188595b0909325d89d2de4fca58d953d072d629e5ac2169096e345571071c22452f10a4cd3d1170a4a4e1169b92b29626e8988baaac48b4a5251c6c88ba4212f4f493ae622628e8ba4614953c4f56d2c25ac959232264dcaaa169c941)
(br 58
(k 7 18 0x42a2e22e44c2fc60a2219c1f48f0ca2e52103e85d92711e5094b0f2908bda668392f4f45ed490285170de22c2488f4f5290e20c111e9e9a25044489e8938ab246344a091741c8881829ea0e09f45d1124e3244452313f44c2fe9ea7651d3311742d19)
(br 140
(k 7 17 0x9f42c5bc552225ac68aae50d3d1270949589390a0bb24e51cb589395e9e96f41c20e90a2e22641c959232769f88991724e4fc4843f93f41cb788a16b16541c5788f2864fc13a839562dc22e4fa6e49d3d13d4eca384ddc348d33)
(br 104
(k 6 15 0x8ba662669892711e3044bc5249396d2264dcaa947051365174e444c6ca52286304978e1a224fd234f483865)
(br 68
(k 3 3 0x2224ac44485)
(br 56
(k 2 2 0x9492b)
(br 158
(br 92
(k 5 10 0x25244c91890a225b85595529e2bc8527e2468384c494a0e42c9da4e0e64c52f)
(br 62
(k 8 16 0x85932304a110a5c426c9b8b59372be45d331b2b0825e938b7284288851b234270491352228bc9390ba0822bc9f850af2838490858899535755722e50c48cbc850aca83848d5d4e45512322e142aa88b850a0e554791924dd4f48421653c9d85e57b2968384ca4620ea193948448d1712327642cb5a6e2429589c8592f250d2714f4bc22e89a663288b8b0a422be485392aa2d6b98aaaba16b4dd4711355c5550b20e2be97863d5d32645cd48bf48d11)
(k 8 15 0x5329656cb68135270c744c8b11111649d3714f32a5e48b93748410b22e9c82fd3949c97889a0e3c844c8f26e4bcc126424422c8ba4e08f29e9989391726283a7224e1fc5d93222e10722245c992963c8a791322e9c8478ba07f4e43111116e4888393a9088b8888872464784c53341c175212a445090ab630e49d0b1275fc4e4b5ada2162993716f44c2c2909071671629ca2e10748423c6722c45c9c88b97e8886092724613e8882a5114bca188f16522e839314cc55)))
(k 3 6 0x28428495a6221488907))))))))
(br 194
(k 8 23 0x1721171a21a2222272ada464c46086545589d2622c8651522225c89c9828996907d41d3321622611e344a49130d11e53920e93a7a2223888904cc910ab5ec9189f4f44f44f5311623844ccc11121c49d12310715d27c9196917249d332a424693a962baa6824e979072d69e95729a5757d4648506244e531444ac93737ca59292464648b91312305ba7a48c83a32226a69294cc1f4d90eaaa8328b48345392144e88b9591724c53313110a2a450cc10608ca9c9292962663aaba2626ca7a0d94f54d59442c8992322e0608b7a668b85b56942d3d11741c2e64dd3d534b09550c88ca6c9234e495)
(br 170
(br 66
(k 5 12 0x9895937ca59191824e46c91322e48c4dc565172a251c9892317227a5fc55d134644494913d53533)
(br 153
(k 6 13 0x5585652313945c1e49095917289848513544485191170bb464c119508ba72484a79192dc918cea0e384ac8b92a53d)
(k 8 24 0x3448392f019531097a629c90712a6f8d91524dd0b2964fc9491922645c918a18a39432549f92f1b54ac37285a624dc888b983e9952f22728bb1a0c22ae444ae854a2e53c20e364292b6d48a990b29ab18548d95047d0290040faca917191082a78f22444442264457721627e91883a9e16e8bb2a22e29e8388b11ed49422a84a8b738442ca7a629e85f8534889170b742c3387b1553d0bf0d4b9151089917085aae41c9b85ba2e106a78fa25470b2a21645c42d4d2864444ab521525c85caea14d44c5ca629e8ca15d0899822aa7a27a5c9a32da8c8988950a10551622260fa4c8832841f441139245950a1141445a90552ea5e4a19172724a85b9c229e988ab848a225ca7a27a0fa83a3226297845c22e53ca91721cca58951553d083a7a3283e9b2a688a28e20e4bca086742ccf91126e4ac8c9122864dc9582550711e0fa608aea321945d4e14f407d256608838f623d3d284978b91d521)))
(br 66
(k 6 17 0x2ca938979692be05ba2eca87d2ba2be5d52726216eb2a669c829293a7244d231391332550712729a41d1904aa72262688b942c4dc4e5133653d08397236511)
(br 174
(k 7 19 0x1d4595292724c4aca0e121121285071a242c9781f42844887d075485070aa2e8588a12642664fca11071f4689822661d4a393727e4a56b0ad91710b4dd950591423e9594e430483a86b284787b2da26660a229e88ca9a13116e4641429c8fa9e9512822c4448911c215460871044432a429eaea2621d4b691932a154b929a52445)
(k 8 21 0xa0a16b293b0ab4cc9b92f1294ac9c848507654a49312221824844cd072162425c844c49c24ebab1e55ca994729683883a2e9092f08b97629e25e41c2c50b226baa4e5bc29e9090752c4842c2caa2e9f8a5a66608245270b4ada265730525734cc3d91311e2644bcafa1641c91b2a2d2a3845ca9ae648c8993328e55d214e44eca389093945c4f9b24a931232060a32b4831c998bba6e41d17055a6645d1313348c85a72119266608ea21655c8b8858bb28e27ea5a0e11e49c7b0ca982ba85347d22e1bc5c96e16e0b745c98a9a26252d0717453c8991720e13e8c9311072e42dc695072544893216d25441c8b899284284b9262b0841ca3931284b0a7290841c0a539254d959422e2a5214453d))))))))))))
(br 134
(br 112
(k 8 21 0x2fc12a858295650a54ec930a545c97933304304bb049c51232194a09822bca293a10b1629394515e8389382f2418a34cc2d8a483fa663b98214907755c57a4e52d511195742bcab88b93aa281f49290a12a548b391749c49d492944996e24e12611e2fd3b22e4bc4d893946608af0af22e5d91a24e18f14a24e92a764bc5857d2d654cab9822bc5d89f4fc49411e4bc6d0b2224c48a90b12ec4ac0e258822912428488710921fc2fc438da1312c4595252144d06d16cb72941363282595228c4983092722e2a40a718c45a5e4f44bd171762d89783196252c26cbb0bb2fc18c271730c41643b0611fc056938611b423c8b1412a44d2945ac25e49c5d89a52c51897294244b71142c431a5a52f27655cb28a796252951214c11530554b121428a5b8e2979751766883d86f12f2c49a88713e23c5785884f94a0a9294c12dc2c4d12752d041c29299a4a18955d2b2dc5f92a27d09)
(br 104
(br 82
(br 138
(k 6 12 0xc11464b49d93912d21c9f8b0a2e14622e5b8af27e49c91ace1829e89c88544c42c42c9986390b49d2d28a15e1565bb1e16e8b8a30ae94b31ca282a9469d8585171161b44283898e0be598af5cc5bc5b87d44d2f)
(br 150
(k 8 17 0xa984193916b59c4ec9c899ad6518ab5cc2cc5502cc855ac6b09caa6304c896d2565b8a98388aa9662dc608ab5fc49c831655b51116b29c4f4215114c42b216e9792b1ac2a9314941ac578438439820b61ac630b72ad2f12f15f2b2a5a4a2664bc9ea2215e2b62ba1ad2515d4444b90a274b148c0d61ec4faae0a727652c9a8ba14e4941c4359826383192913d2f03f9262e66389f0c713c870c745c4f4c908f2ac13b4452f08752c9e9660af1ac989590fe45c438852dc15f4444952f0871ac989172144e88b96e58a1629e04296643843a4613a48c59956a5855ad616e51899a2e12642c5b8610852244e88b19228c53c9496616657d4b10b2bc324488b32ad2f08510642c9989fa9622e638999662bc51894ab6106216498a309d21c9483f1ec52c972c507)
(k 7 15 0xc24e42a227646955232a28a2a0e0529c90a25e18c4589711e41c5191329655c4ec4ed1725641ca788f12e48c8711322e444b73042349187515e45c478478b62ac21d072744942cd45091a764448d09d464444b70ab16ea889d8ca2ae2964993b15d129234b288526a2e84994644c18511030a223298213a27a45c94ad22453909332527)))
(k 8 23 0x1270deaf8a592b4bc9f9551712aa20ea283789714f24c5195727e0c08d64ed1713d42d2f2152d025a6624c79042a8aa896215720e91824a3796249a12126488859232264449f0972ec22213692a5a2cc24d0926a5591a2bc21213c8892f2c4b285526a4e48a89110a4489285184c5172164d43e9394b42bc194494438a31dc22a5a10e42c8541c2d64d4a316b24692a665884294e25a12359499a4a28c2149190b27c42d5712722e26651a760de37cab11716c5796606554541c9c87b1535349d9624ac4ac4c43e9071561fd2d13e455170b142c4892624603ba2655855a5a5185d14e23cc912322e25a2bc3d92325e8386f90e5d93a10a1572aa494949224d441c4391751444c83a1222e6482145389792658828c8521c2a92913e2ac22e9e87124a146a89292452d23415f1929691a4e5112ca2bc8a96e12d234c1))
(br 100
(br 82
(br 150
(k 7 16 0x2de54c0be598449560e254946146998cfa2a16317329e9da5e22c959821492fe67cc10c144498a7a04d90e60821cc11569789893b16249ca2a22156ac8c49112629ea4615614e0de9d89313d18cc10a091e3d89788f2b29293112f12f4ecb389713b49c5589e89e8884f88894e494b142c2cc444988911332ba1847112a4f4a90fe11e368929620c24e84889d12f2c47b0a590e2aca306312f21c859822c626c9190b27a15d26cc145d07)
(k 8 21 0x4e420ca91c5110691530a9514a486f0fe11228a59c5895f1c49893d4e51145c2a5250a355c5148f02d91116f28aa48a945cc125653c55ca594f24a13d2a52f48c45c4bca91562229ca0e1a54bc9298d2ba51412f3051724a49854a0e26a2ba4cc4bd3b30433e2f86f04da5e5487b11730447a8a8888b8b990b24c1bc1c46115f22447a2215f42d3b4e52712712622e48cab87b2720c61ecc14ec24d074fc50424a499821265185186088b946928d20c7049ad65186091e42d3b4bd15))
(br 78
(k 8 18 0x5912a4ec6915721648c28d1727616eb781f91e3b8cd9170ea2ac3042a4525232dc92849523146b28ee2720b66088f24e48d3b0ab16f1dd074cc0c145c3d88f24a4a88b0de29a4948b96241c5581dd1711e5192606915222e519820a33049306920445cab04e5172b224c92a92144b745408a494ae915304918a913e2ac3d88f092aa612513e2993f25e24a55c448fa2ba5391748cb71250c11572dd791466a48c8892629582dc558b109b28d2f26255d2709522a9c804d29c953042445d0b75045493115f1ac3d8ab08312a1d4b142c3044e4928951f4185590aa24a488588ea11e1653141d2d)
(br 74
(k 8 21 0x16e2a42dc890921d4302a48f21b427230427260a2e998b720e5a45b06089e8fe25d3b15227c3d8ab0694942ac152a08d25185196e8a8494a6a76b2844d3b09294f1a52728a22d57212036a2a5592727641c588588b73048486095202a5232dd091093049f899a722668390b0b71bf11eafa4e22d571dc2dc29d0b0c12a442454a0e1fc42c42d2f4544948aa7e0b142c539412129c8a3060ae6454524b721241d1724c2c420e209521411465482c4a92dc128e21711463885896e3685b8549622888b8a5a5e13b2ce8b92b14510b1811815143f22a8ba5e152abb121576252709304c2dc7716b12507f2cc3f48c1364ec42c2945d7305b07f21c6b06325c13d5c49c882164282aba125b4a489a12f21c28253c7d57c53cafa1245d073044945517116e16c5884b8e628c5389d98225e3044389f16e2684f8b71dc8b8552452d)
(k 8 17 0xa091102c44b9221142a455494162838a32ea2a43888f1d4368588a94d52d11725a49c3a81d4a593f55416e589112669292225a36aba1274441f44988f1465494108f1c42a45503296e1c43a84994648a8a07d075514b49494947903d8b10872dd2309f44c515171468489d89a8b31841f52d0ab8445271954526a2921261dd2d222929620ca9e80fa92a465243885ba2607e58828d3b25a52438a2e9985744ed2d2964fc84848a920d4b11272123293d134c111709d89f28c3d8934bc25e6091e2dc22c5393552428c5b84d88b966194c149515))))
(br 91
(br 133
(k 7 14 0xa682744894b24c0915a48990aa697309d1492caa68a51a527097ad21fc8c94127216c2fc3f9268b8a490e4446f8b395314511e4381b04d28a5b42d0df22e2888b87e12f45ca9b9603f1be439272badc8538df69c4945ac4eada49c588a994545c27a5158929d714b449c25e53a5a37d29)
(br 131
(k 7 18 0x10e08514a91abe28d2d12635939095012a59abe919292de96ad60a69f91707727e5d95307f1170ee14cbb0d22f609648c5d90ea59114cc5142ecaf85d95f2544e8a218c94a4e13a2945b0979331f44bd3f2521464bd2513f4e448c3b29649d5b)
(k 8 18 0xaf83d897aba969270a6a4e29e5552d4ac4fc13ab08bb2fe2f69f96b5949c92f25a99849c9694a88828d095cc1f42688493304cc296241f467d252124a46b4b4950514852c43f8775242124a91e2922baab9222ae424229261622fc4787f1271ec4954913325a2a48a9272cc4249359421424c2ec1f48507e2d927624a70ab8fa1442bea783595d29eaba5a29e0fd1503f22a9f849839abe1ed2712d26649d1727449d110850de1f4889270fe2f64fc7b1112ec53d2b053d6755c2ce96a5e14e888b617b4b5152952312504aa6648d5722e24e24e95a222ae45d3f12713f55c49d111a449ca5a7203d8a91dd5722e849150afa4a11157cb592f4cc1ed170bb4fc9c9150a74242545389d524850a4a961ecad8bb5cd13)))
(br 82
(br 139
(k 8 16 0x1110a4a5e28d9f2722ca4448110b2564988984bc9b44429d0b12f24c51aba4ec42c1465fa762ba31c429694bc26cb48a34e44eca8965445730870e226c4a8a316b081146bf82586cd6f27e2d9454bc5cc694ec4f56504da922ed07083058906134464a74bc8984ad5f25e2f8428a48c22ec518fe88a66051ae64984bc810a3574a79512465253b13b10a9284993b10ab2a2a25e68cbf85ad2f29c2d89fb222fc52458cb59555fc928aaa762a6524519a1051a7649c42d532925889daa217b495156444bc85b3e2769e89192553d5d02da5e4a858d2f26653c292a7b4e2ba4e53b33a10b58d930555192929789da7a53ca899b2f667d7f03e8bf24ebfa22222b59075cd2d)
(br 133
(k 8 19 0xc70a4957222438478cf8de1fc930ababa5384397e2de4ba5a31a5eca2a9e25e8385fb0637c4bcab8928f611e6389349c29e9388b1be27a0da978df29650445a5a25a49c1b0950931be9690e01217e968791a41169689688b29c654a42922c855ca72a614e58a5a2de9a821d2d4f449c57453aae54c9a8fa12641cabaa212d4f4899512a64d48b096a762225a45ad2d57d4512f13b55d411272fc24d4f02beb9a4e56cbb9832a612d1f53b5744bd412d649457d4f14f4ac4a5134e42fc9796718e0ca93a2a37c63)
(k 7 14 0x9389682d0851264383f15b444af8998c64fc26c49a4e97818c18c8721426c93037a4e9d89da7e2ce2669794512f4f51114f2fc2fc24a5f93d4ec49c8392f1bc2c45249297e20e9e8b38e21261ac1ecbb4bc6302a4a492611e42aae33e4ccb6a5e14e88827a0e4388393308729ca593d4a52d0851262662da929274b494831d4b4ed1548c24a4bc53a765ac44431c2da769989da4649d13)))
(br 78
(k 6 17 0x12331c7b10625c534932321dc12341d5f1254ec1c42287d42c42c494bb21d2d15f14546412a9785ac5d93f14f24c83a8a1f9232ba96896ae625a25a929222325cd1d1024e51705251712f48c6f27e17d33)
(k 8 18 0x5bcab857c5f15d2de92891a0e07d48c9990755d2d13b1234cc17158c6b2a64ccae93b256a291311112d222a288110a24d1703e926a5a5e0ca1064288ba4a026a925452d2e64acaba8a2469d90b53c10a8b83d89326a929072269f88b92d11763c5cd3b2fa28a4991308514524c8888885f9269281ecbf25d0b0bf09710a2446f26691899a6a93821c4a44397e0dea484f48c8ba1213345c2a2128a729245c12e3787b244368aaa8a4fc4ed3921429e42a1221225649c9c93f5149310b10b2469793f0bf4255712f0c4a765cd1716c57c12eafa0e0fc3d883824d2549d0b0afa161661f94f26609a2ec49a0e4a52f10b1231454bc8514f06d41ca2926438979254ec28ab597b24a25e67c5d84bc6f17e4fc53c930934954512f5cc4fc9caf64cc3f12248d174b495)))))))
(br 138
(br 112
(k 1 0 0x0)
(br 108
(k 6 14 0x6088e94316e4dc12aa188e9434f5171130c150c548c723c2dc1494f54f27e2821f5172162dcc13020ba688898da9289b84dc9593b57d3d444a5)
(br 100
(br 82
(k 8 21 0x1592a2978acae61544b847942594a48276a79652921fc4ea4a04398ea7863a5e6084782e2928e2a788914242853c9ba4a6884cd2f59c49539099a5e21c4f49b8b959c3fa2291853c27cd114e918a128218e60897897a5a9993915b44448d3757c03fa9e608d127a4452525e9585cc999414bc4f94613d2ac48c95893304688a30a59825142a5130c14f45192f4953f03a89195697a4e13b4bc1b44bc25e5c8d61562787112f2844484bcb9494850f2888a4ab2099943214d114e2e89506913b21c9382f9262e66053f05f31c27225e4fd4317c9992b15c2e44bcab24a2784289c90e24c7f0689112d65993e5185386f0790d24d85091628c28c5913d1941552b15d2224b525149046a4aae8552e6389828b810ab4842a9292951302504508978388954eca48a1232608af8a79494956b0968c64bd3912725e284544850f2274ab06393b0755bc22cab256978a0a4e24a3ca2218e1829286b45d0b)
(br 136
(k 1 0 0x0)
(br 74
(k 8 20 0x60849589286538928a28a73054f04094e9984b4b2a9e8484944296e4dcd10b708512528cd128254490896871189156474d12824845b4814e44b49b84f52d49491b1e1461755254d6042ac2acb750c2dc10a5ba5622ca10ab13eb98345254ec2925352b14950c5249b9362e623a9da7a12b0fd2507f22cc145c2861455553b24a2e44ed512423458914227a4084dcab2463044584594222e958aa0d158c918d627a2ac9b8b929eb9a5e0a74bc2dc9da2e2d29593724a28d2708f0849492a2429392dc28d2f090a7e5ac9192f49429c5b98214630429cb721250a260a293b4bcb58a08d12122e52d4f45952b1694dc2754902d8855a42be968fe2d29d860a8a11e908a7aca928968b71b50b)
(k 7 15 0x16902f91227e5c84983b9566894629c5485c8a890a194b70b713d1a29794210a2e84988730428623ca12321429e8b912d4bc4bd2509e90a68a461460f25b8c112f48c1ec5d49c12528d3f09fa9a5b8c112549c04f2845c88f28c4f8c714e2a40f6509822dc92a5e8984b5190af8ca9289c942344093215252e50b))))
(br 104
(br 82
(k 8 21 0x16613d554a494325e428b5832a8625a4444b4b927e4e53b0b61ac4d85c89f4aca313d29c50c4292f25a4f49984092d13d444979b54acb709325a4e82d89313a25e369562f62668882e49f9469d98e13a2c616b4bd9f4b450d3d2769285244987b24e53d3d09525e9d8b2afa10227a2a93b4744cd2d13b0a318ea189da66b998213d16e25a2324b53d27e2768b90a92843a72296b385b92a11e18e2869ea9e18e9f823d7b59c23d3330412d13e8ba7a8884ad1115628a2bc1f4ab2dc214959111564789d04d98e24e4fd8125a608cd8968fa99a5e918928508a31724952f13e2ac494af0b28fa5ba2612626e25a4ec7f13724c938bda9e12d14ca730431c8f13e10e888af05389e982214888175374ec49456c5d49c3051331d2f15611613b13b31d2529e429662221251b41bd2f02d90eca93d306b483713d12413e4456967c6097b14f1fc1824a92f45c575292dd0b)
(k 8 19 0xc0a5e919561be8592710a45c5192a24c638b318210a2922ac3b96113307f4ac6b126176509651250d6cf83d8bb50c27a999372861f84e53d23a0d64e450897a86494a4b0227a49c9794b2669684759f5952308b9422140fa8ba562eaa493730652c5352f0a32569389592329a9e89795e4089b84f48ea2e49c9aa9263c59cba88ba724945a54d59432b1212f1f48e8c791d2be594af24a11215e50a9a4f44fc579391dc57c5e59b0a68a21ec3c8fa3029793d2142be4fc4f99b112a69395251304dc134812dea4a121ac424b28aa0da348b907f14f2de9587725e5789c8c11f40ba5b4beae21125ec3e9564a4b2b1e26e24ecf893a5e96a164a96e22e48c28c4387b22e638931822e49d))
(br 79
(k 1 0 0x0)
(br 92
(br 82
(br 133
(k 7 12 0x10e3f81c4c74bc9384b87f2fd1129e2262fc4b8928a78bf25a9b892a2e3d83794f17e15821c7f17e49d11043a4628245d9114e20ca7a5e608a0843a9e49c285170a0a5a4452f0a94a4b714505512e9e8812fa336949352e6494df)
(k 8 16 0x50d2f2924292b0ab1021c4a094612627ea492f07f2856111d2d621445899a7a27a5d850a5e25e4f53b0a127628d2b25a60818e968b5a7633eb2982505251331432660da9e9252569782f82dc6f5bc1ecc707e13c4cc4492b18e11d2f21c031574408188da59c3590e594448fe26e4bc15d4325657cb288928c1823f83f98e1265197e888928929330408f60b71fc8545d110874bc9f85ac12d5ed171174cd5f444a789992d4bc6b12f2544f41fc204a2a9e31d4302f5ac51463821d592d64ed1717e928998d62862765fa6e12e12a12ab08fe2da2749d8b72fc53a7e13d4dc5fa2214b31d2f3052315f09da7a9780be5f82f88b4bc5086f45c5b85190a26628c9550c50491a2233e92a4e0c727e2243f92326e1bd3b13b0de5ac5fa9259513))
(k 8 17 0x348510f629a1425253f25e2bd1307721c11aa4842a5a5045092145c9d02cd4319f1025092525e9189191227e1250de6092948c84891a4eb28428594855ac48d2d1412cabd8959428b82be5054d0deb28a08812429195e4a80da18424a30a4610aa492d22e5b9211421ec24ab285b85f45ca31be4a9112ac10e1092bcab07f1022748514e23494812b5956110a2563592a2ad172dc8892612f13b25e9594937c2ca5d437d490da4e84eb1213a578aa90215e28237861095a9a44d6531e156978df2545044ea5a5b86f860860b3e4b42758136a1c45a5412425b8309496241ec974940854ad5f28a4849d9354450b))
(br 74
(k 8 17 0xbca564f4a596d25e50c93891b3e0aa624468a781f85548c5124ea481068b92b154a1096a4a4bc6b13f07912355589117494358bfa9e1469b927594282a488499f2845258907f4b50b042842a461dd490b6a928587d20467c4cd4924a4bc9ca2607b48c9990b25e1174f49b89da5e246958a4a1658416d48c85b3e928548592765256516c9381559f13711750c45d3d48c50d732764bc4dc97a1629e2da9190b0d64ec97a4a14648d2724c49513099ae60aa8b845d730fc3f92312f22e50c9e9236d445d2b12325c58418d3349c22e3f81485516d0b284a5)
(br 82
(br 140
(k 5 11 0x1611850b27a4fc2fc5fccaa7e4f5230604c7284c789d2e6276898a34bc26c9793b49c4dd2d)
(br 139
(k 8 19 0x5f96325e524b093309d93f25e2fe49ca186391a388bda8a27624ca314544431c2fc4d90e4bc4ec889461e4650519452f238911165250a2a4a5ac51955222a4812f4dca4b0250ac2ae89b8a794925a63ae625e9581f51124612f26c14e2e8870f62fc2f98e27650c99af60b65189383793b4cc3f5cc5cd4912d0ca9282d89286cd712825453b2865847d1372845e431c0a4a96451107d1374ec0751124a5383ca92aea7a111234c693d1612d61764ac630834bc21c5928455041a2218e2f85f89a29c81)
(k 8 21 0x4e425e919434b4b89830df4ec1fc5197b1164ac6fa220931f417e4bd232b24cc9596313d4dc4cc9fa9e28d2d09196d4b5810a5a462ba48d370bf4fc99831a564bc2a8a34ec4ec1ac1f4874b49e8a316453c21d3b25e2ba2ba96a1610e958a31941364cd230b6a469ba229285652329628c4b53f5241521f53f356674c784bc998852d648c7d4f5131251265249d94f24650c88824d3d514998a349c28a9793b10b25e22ca593309d8c6899274dc18d2b2862c22c82169793b22249c99a6e1554bca4a4653c1f4978bf50cc71111232920ca96830a4e16e4dd3313f44d5d06326631c8992e0fe37c998aa0df42c42d2f10b31c9f9275cc2264392725624c8b4f4a1)))
(k 5 12 0x3d9172161492753d2565095507716b45c998439172149792b24e15285a4a20448d191330fa49513)))))))))
(br 142
(br 82
(br 108
(k 7 16 0x1392562722760c113e42a2e2642cd072842aa60aa29e8839394c45e51115912744430513262928a38a11661425b86552c0f629c870b489d8ca52d250608854954f1bc1263e8b74fc22e5b9111364e49f29213e509312c44944e49291108f13e508508f29e8509255a42dc92a96116988588b71945909fa2645c2e88f27622c51c9b1132966384793f24c45ca70872cc358498b72c4d1)
(br 104
(k 7 14 0x4993223c3793b04392f12f18c4bc4993a2d648c2bd2f2ac56d2941d2d25609346449c9c9074b43f8a145c45c4e9392222653312f16e56c4bc9392611aa991712d2968c85092d4ec9584b54b27a4e49d93f48c21c4b52344427e8b93b222999822b645c9b94727e2ac4f8b709f2bd13)
(br 96
(k 8 18 0x2c49e9370c1a5e8c8929431465cc284378b58bb4bd330a32ca27a9994517e53d3b051a66348584bf2a64bca785fa866ac9345c5ac49c91a3216b45d2f4fc1324cd2752c0a145d3324a9c8df0c885d464a48bb29649cad96d29e37c9c9112869685ec95096aba4649e8fa2ec26d8707d5ac52c2ba5c8949264652d22c136638a32642dc49a4a12554c4952f2be51d3f0a125a495391be45d0709695f17e1fd1711e5ac9794b1be4fc888af8a325a99a562222d25ccaa94b12e2ecafa7651c4793f14b2dd13)
(k 7 17 0x9ba2249c49d2f27e0b92765952745c6f90aa286113122e9c8524df1422c4c08550c24e50703797222c8c812f574b90a1262a78639628390a29c6f9330acaba07f2e499a46554509372328892b028d1914253c8520e4c49c92b45d2d111093a2e9c8f220e16145c9689692f20e08545c49ac238852d2d4c4b90839562765ca460176429724b5172729382e52d22e83828cb94ccb11024e82745152f2e44bd3913912f22e27612c9f16e429622bd13))))
(br 96
(k 8 20 0x92a2e44c41c3db221270f68ba321191694944292f49c9a92320e49849495913266b4893a0e0f4950b911713349441cb9226b483d07b13b2464ac4792637c4ed3346425e44d1909328cd12641441729a837d452664d519135344126939171b292932be810a8c89b0fa8ba5a2841bc4bcd1126284898712342c45c81b2258fa48d252920de4a84ca323442e4930214b42e48d14243810e3e91328441d4f1134cc3782d92b14209e8de5888726c4585098e8b85151728c2928b8af9b24cd2504790e27a1b2928810d28b92329cc90b127a27a4bd192424cc839c225a5245088d18108ca2e22e83a5a28a939131b24296d089972266509194d445c2847d1545249b895a7a1769381f88741c4cd1316938495095a3237c324d911a4cd252dc9d)
(br 78
(br 108
(k 6 12 0x3e8d11ec27a5babe23ca585e53d0a29a244ca4a722fc538b70b74c49905652707b4fc3249f09353c1bd5322e588af8b722e5f4b314e4c525)
(k 8 21 0x9288caba48459453c22d732924996b2be2d6978af1920b65b9720908fa2b652c9f83da5e2ed4f1165c8ab4b4161484938fa5084949d93228c8392d2661271ecb70ab055a4e5193314e4b45c832696aa625a4ccab1315ec5ec5b24a5b8a9a0e64a2e021cb91f44ca0e4e4928b2a6691815f28d3925e8b9251be12f46424ca349c2465583c8ee25a4bc5796631c5c89304b1230da558bb03295f12a52424a8a28c8ba5a0f65d57b12d4e428c4c98e588558a192325e3d88f3244e4649428389693e68893849ca1a2ea28d125e37ca593f064a2e969214ac0b74bd1715e53424c22d2741c2dca1a5a15e41cd109922e5d89e9312423453912f16e999c216e22e6482dd2525e08f4ec4e4a307d2dc909926041929794215616c92899344055a5e4e4a33445d88f16e57a6652513))
(k 4 8 0x4a925085594b925a24c578b3))))
(br 96
(br 82
(br 80
(k 1 0 0x0)
(br 146
(br 108
(k 6 11 0x1889fa2649c9b83c93f16b23cb70b754c11e8392615949c6f13f0bb12aaf95d0fa8b85d93b08b1ec45c9353c1bc4985f16e29e21c1f49523d0b)
(br 150
(br 131
(k 7 16 0x9b22e4395f2d60ec9f8c70c624c4bcaf9172d618e85849a96ae84d92a25e5881363790e4fc5648f08516242c45c47a7a11e5b89e126a5816c5d89e23c23cb725434e18ca290e4fd2f12f28d47057d4721c2ec4a93f18c970871262be0ea9387f42c5ad2f05babe21c85a960478c6bd89b48c6b)
(br 133
(k 7 17 0x5fa764bc5245fd2f0fe5bc54d3745c21c8f03e96210e6e48f06f0ea12a4986396f21c5e4328da24e41893a925f85f8960ca978df51cca86548708b18e5752f06551c6b05887f5bc0c23d9470a65acbf1be4b807d1acc74f4c08a0a9648cac8b112369c9782b62d94109ab29112fc2544b92729c23c9d85b28e1fca5895aae26e5fd5d4e455c272604c72dea384284d0de1a45f92e27a5259f14752c55d595ed5f0b108f0da25cbf0fe55ce1)
(k 8 17 0x31e17e27a998acb262daab85c885176a2a4653c9f8286ae98e1fca996f1be53c9f92f4ec9b84644649310ea3a5628e63d2704fdc930248cbd95264c53d2b24e18e1234f4c992f2de58c9d90e27609ebd853d7b5bc1ecc70bb244b113b0611223d84897604758d792fc4fc4995f17e4443f946ae820d9f07131c0930fca7b3e27e244cf8c72fcb119f17e4dd59042b3e4fc93a7a0fa20c1f4a717e2144589e07e1ec1769f97e4a8298bf24667c87053ad65ec514bb24629e95b2609e29c4382c62d8f62a49f92767c49c5f94f514b70c727e24ca351d171471234eca594317f4ccb793f1be17e9594f26e49c97)))
(k 8 21 0x11708ba5e09b1f47931c31d450972445883d89e91e04ac6d5956925e28ca0a2e27608e0f2b2a1653cc704698e27a595691462d29d94b1c2ba89790b41c20ea7a8a12f53d5715722e2765f92f20e8c9260fa25e23a2617e14945d7d09da165956d04744c69079232146136594b10b169cd6851b3a2147d07d1844dc3e913292504a289a2351106916b14f48caf821c8f27ea3823a26246978574b78e129eac83b12f44ca1a920c69d90a16e51c4f5230bb15948d2f24e25e48cb7a0e88a6627a55c57c0c924c7d0d28b95704998e4ec31d571221a50b49c21c93a269c8df)))
(k 1 0 0x0)))
(k 1 0 0x0))
(br 74
(k 7 24 0xa124a2165584bc449564244f8932bc9f9432764dc99821667c245174b44b53907108f1074b4a91461e4c913b44c5d84c89111e344d9494a505494a598bf04505b93206b2dcaf084abe55a560eea5855a7628a0ba9e8894bc5292526e15e494468a541c9381fcb714a4bca78344a54952d25225a919171263248997215e364b10933842e49d)
(br 70
(br 108
(k 1 0 0x0)
(br 78
(k 7 23 0xb9042a66688a789e8d10c21c4518bf25e172d384293e24454868992968b745ca50214b945c68a46266ab8af4942dc49c1c40e24296218448a5a2aca51422240b91662ac58a5a49ca6a4a68a16038887282244589721342e49305c8369626645599129a4c4a08912d2968bb3443ba4a5cc57889142838e1)
(k 8 29 0x4ac97885848d1113e25e12e06d5542590b09a1c451898ae222e4190a58891018426a1610b4f51707b06258933214519662ac63413d214368712b24bd1707b14658ade2e22ad5d2965b823c51830962428ab0722446382454b135074b4191174518c89622aca7a5a9380b21841fc17c9113458a5a26c9f90a4cc47806134428c58891a2e134b30729688ba7e162858a7a4e428e26484449d9a289816c28cc716e368c92263287908f2a416c968fa52a4a2568485790738417e4ec58c58d5128a9ea5625a2562e8734bc5148915153ca58b493d4a48380b141c8b858a1642848c165690922be48c48cbda2e0e2979624289e95953c45c588722de42c25c1257b4449382e85da4649c14e42a2e2dcb129e1621c8691b4708a089e84196224c13d17156248bd8215b12c4388d126218a0e9692929448a4a05784493d2645555f4ac2fd4925a2aca5a1616e9294326e849131292a4b9)))
(br 154
(k 7 21 0x9925e0ab4ac55ca89694f4ac9252142642841b4b4973264ac90a5b83ea968589593a0142aa89f214a08ab2dd2b13a494d101f507276266898b4a2202146f11e9390728624c9d344444d94942c468aaa2bea48648d14c424668911464448a10328a137c296509434a48891924644c54846489a4a2a4a4911142544a2a66152939725285f9074b42a4e1)
(br 62
(k 8 25 0x12109d890a8e2ce9794f2e44e8b683580c4ab21c2bedd932155264928812422e9722fd2b20e8589313e0378b113a504bc8852dc4c8590b70792c41d07912b4444104f9625483794120e23cc7023d1108f49c9c95224c5744ecab849a4e13e549621454cc89a222ae49c6121444c8c842a4e23ca093a11e2e283826cb58bca5e8b89c94f41c4444ed194f441d4b2142ba588a942c2221f90b5041849d4b4214d93240854652d0852a4839c22bc16c4997e92810a44c85aae1a4a28a949444c549232165548c893a8a9d8e12a25040854648b9912a25053324e8885450b08b86f12e41c27a7a05d2152f0fe062368bf0a325e6c428d0717e3894b07b0d64ec9592706d45c8885b2c41ac25e1fca590a37db10e225d0b088885836872429622fca5b0216e28c838975041b48c9c292a5a5c88112b22427a85942344a5)
(br 58
(k 7 21 0x5c889a322f61695751109fa468ca8a1923450728629e107574648652743c89110b11e2ac889070da13a44c4292245cd149c2e424c4e8e2548df0a323250441cc932260485808212c5990a28cb90c91c45fa221664881c4b9222548428574598871232ec8390a22e519722222c8af2c425e4285895252c5393d1342c4654b415929296879214b693d20e2bc5f85f9222a4e1294909090d136525)
(br 146
(br 166
(k 1 0 0x0)
(br 104
(br 132
(k 1 0 0x0)
(br 82
(br 108
(k 5 11 0xa5abe10e3f88f2dc4d89d08ba7a598858d613a58955)
(br 150
(k 8 18 0x2dc8898d08509d93128e428b742ca793f2c41b44e4a30b75641342a8308418a70daba962146162ac8e24280551241bc9d8e2429621fc488396451713910b48c9d842c2cdc11594ec8513b2b28888596e8b885888ada4dc1c9715744ba7a10e23c5ba962b24f5331911490da69c6115d48c2149d053d6b2c6cfa2e16329e0fc9d90a06b2151715d0c229e4294b1b4b108751d2f0214b127a858a327214f13c2dc1b56b12213e51ade1463fa2e25ca5a561171174bc5748ba764289712b28c5588b05789331c8f10b2dd27123342504b885593928cc8965031aaf96623c4b90e24c21cab19524e2e56515f28d4b14b01f93a23c638b72ca2bd9f1560cd5907b0b58b31ed1710e56c45d0b2c50714713d0b1147276ac83fa7ab7a2e09eb22b593b4bc51d4b06f14727d2b17157428e4393b1474f4ae8b49621625646308f22e35811c6b2ad0b11725e52c9ea4e25d19)
(k 6 13 0x12210e10a4f87b1560c92150b2461568394310b24c4ed172742262262928ba729397d2822668c91109ca4ea2a7a13a24ca19170854cc6d)))
(k 1 1 0xb7)))
(br 92
(br 144
(k 1 0 0x0)
(br 132
(k 1 1 0xab)
(br 72
(k 1 1 0x10b)
(br 153
(k 6 17 0x12d13d4448505d1528988985b0854c49592716e4b49d0d226225e48c2e88992f0e4a28a91322748512d1a40e4e127a2c44f42a55d1328892941ca5)
(k 8 21 0x4c4b716912625e12318c48c58d5929643927146146978ab41c64c0fc37abe53c5ed310691265f85253127ab789e8b22c6384a093b19f4f52f0bf03f31d4745c28e8b9230fe25cba88ba7a538b8854a2217e7092f20e8c81064382b24e90e2c82cb1a29d3125e12e16453a7a10a0da538888b25880c4bf5942dd4112f3850b11127aa1a5a529130708a4a9e17616c28cb105d8ba5eca798126217122e2e94f2d2588e1214444bd98126253ca08711c2c686653d0f44f4c69520b1214988214b141c21d0b0a75048c93a968df29494a8a042a461460711bc1b88b0fe2dc308e14b4214a913d1b44ec58a228b8a7891a921524644ea7a83883883a5a4ed4b14f5146f94a2ca89aba0c192d2762fd170e14bc9589794122e2a6938a9252838df26e5292314944d3f)))))
(k 7 28 0xa94440a92961bc298a709b14e588920dc4d28a10a2d82152f31c10a2692e1fc519590a589a48827cb10838b122249c85b4210ac696616a5a3883d27a1624e99222224c03787f20c9127e29cb71361844dc6453d4441065ba62262444990b7226479b219231c59879162548888e24b46505ba5a25a0c25b838aba1e49f847a4e8c8a927212d2dcb108341c859c210b2ca244c693d1622a52d2fca5))))
(k 6 18 0xb9895aaa25e9695929612d2ac4ec2ce32296a5652855a5e4384f497264a584b4874a4554a58a512e0a12949690e2e8444ab1ac25cbf097821d550874b52b167174ac94b214b71450a54b49d2e50b05ca8e8c921))))))))))))))
(br 100
(br 108
(br 138
(k 8 18 0x4eca5304254a30c12f426e5389ba924cc27228438884a224fabe25659ca59211414dd0b2b4254254a31212924e499845a3e5691145c0bf444554a715f4cca0842a9245cad2dc4ec8b92101c5591225984109a29c1c49f1525e84f9115b42f459169294ae8650534a3654216258a310e26c8b9825a41a428d6d31629499a2244c62cd4a422168495a9289988b13745c55c8496e05fa2eb89215344846450912116e8ba8614b214aa89549442c8b92116ec084290206315f22c711462544ad672c629e4ec8b8bf5d445d21444c5)
(br 142
(br 175
(k 7 18 0x1ec1ecb71662fc4f91112e28cb111730427cbd09f1c460c5296d2841bc2c4aa81ec8b5249f26644c26ab696e01f53f644c197517e28c9f05893e25c7118222d2509b54c574aa821d4b4945f8a307b2961b892aea114899334ec22c92a2e56860caa9432225b4ad2244448384e96e13e5187922624a9d89288b45cc5)
(k 8 17 0x29aa3884a0e20e51cbf93304384141d4f4ec29e41c41c9f4eca88bd2a6b59430ad06097a2b52510e212a389298a524b70891430fa5e9491420874ec8f93f13b17e146a394f24c29c50d4b24a2fc9f2b447c4943e8a72f442492a9a142b585691a5b84f84f95a13e9d84997e28c5343c96e62aaa45c23416e608a72f45885f85f87f0f612629a761262fc6f0a7a7644ca893326a438a893e2225b8b693529a0bf4ed2711a5445b962568a690727229a44cc50ad2f54709cada20e44d5528421c89853d3b17a0414ecc118a9294a1272b51708b18210e378ae94e1b45348d22e544494a552569))
(br 146
(br 98
(k 7 19 0x17e8590716e276519171530bf29e49c9b87b42ca683ca0e28c2f4b70a28722dd1706f16e2fd134c41f42dc8518415326a8595a41c5194d09f146274b709f4ec0a324d532769b8518b745d210bd16e2b5690ad14627ea685697a2742b4b757c13a484b72040ad22cbf04597e548851362dc5284590928c515212ea1521f4c196310a2dc4d8a5226484bd1092425145e88512a28c529634dd11)
(br 94
(k 8 22 0x9f1272cc538e20c42886115324e98841071134a08b08674842545904f82cc850851e47108b48408841584339911225047d1072423d85f5370af8e2295754441e429c7105f0ae1bd4b0ac9361c48710b484c10c112257c3c8a593e1591e4712ea4fc4e96e16e898b48b71260b71e445966274bf09b0f621c4e8a912110e1bcc714e24e42c4e8a918e8b8bf0209365b89b83fa0e20cbf86f0b72fc9f92632822e83a420792dc85a96116998484414dc3055f05ba3eb482089f2fc3048b88bac222e8391324221645d315d4ad)
(k 8 18 0x1c90a09b42c8991f0c745cc10851740c14ec2c49d12a4d86322e13e45d5f0fe2a50708b8ca5184ed131a1183524bf11f48418c4ec5fa6a608524c5b0641c17e859075d41522dcbf23e898a98a30c42fd111133163e860ada0a35d483a6231641cbaa42a0837822e4f91f61c2dcb58de5889d8c3a2e518548b744c087634a6a7656c9588b0fa0c6b69092fc60c849752d624e8992eb48425570a941c55cb728609f41c84a7e47c5acab97f1570a69d91f42d4b05baee10b4ec26c85b060ac8b82093b242c488b93b50cb6b429b83e89b0ea0fa1649d09d2544b8a30551462282147912e28c27d3f29427c6450b4241363e842a122544b82125ba9a54c4250b2264ec4fd175847108584fa6e4cd09157306c3816e8497e4ec58b2244c2764fac6888b181ec3e8a515452c8997510c27c8b0f231a1f54d104b689d5042c442cbf29626c3d9131460f644d3b09b21cc157cad)))
(k 6 13 0x8985f92106d5e5111462dc5c42da888b6a4e42d5f0ea8489a8be93e99818c9da6a16e90aba2221464448b0fa14b4d5215340a356c9d90b16e9ba2e41cc5))))
(br 99
(br 138
(br 94
(k 8 20 0x5917209b0d64948988b216479510891428c826a1a2e52f022d411450de22d2512555c528a723c23ca089b24e47c53a9a08990b23c4da4a22c4f88921a29d712a212f23d431423883785f923494a691f1ec08f1135c4a08a71412943da4a544711125cc9e8af9429c8298358750899421fc6d10b25e5649c8e248421c8522c22c505174cc12f22cb5a2e52c3d93b1bc29428a4a29c2145653d11a21c1059521a0829295256850c9695f0aa22ea8a761ac45cba9360d6b58c49514bc4849991626e4bc3085294e242c08979255150b090a4a24285a4e0b954457cb591649d1f4442942c88506a0b224c3d86f2744352504d1045484d84184390b1274bc9b2269285322e1bc4585294e38857ca48a0a464386f06f28614a1164dd552921c48706f4851709e8ba47d2713b44c4bd0b13b2168c94206b10e4582b84748b21c97a2e1168993b10b48c484066478ea5386f2b4c1)
(br 86
(br 133
(k 8 20 0x4ec5085f0de4dc4b89789785b13721488857494b3857d575244ed2115f17b4ec5ed9f32656407eaf84fa76484a587511e34422d2f55d3d21a24a4bd131aca192715912d12d1fc37892a4e5245b26e60c0aaaf9092844b484ae215706d4bd3b12124e618d1212348a18afa6e5244bd5724e485111741274bc5046b4b44bd3b29250c4ed2145c4dc2d830454a7626e1ad0914345d3d12544c1a29e8a12225bc3fa4e0ba4440aa1c45d14a1d52d08f14e344690c128489a5e24a9088226e12d2a2554a093d11223d5f44415288a5e222a485b09b8c61d45fc47abe4bca105b14250d170370560de2d94b4ecbf)
(br 139
(k 8 24 0x4b449430449d7112f564a08afaa253474a5a1469b816c74a5a34ab60a6818d274b45b3125b55b62c24e9e99115f5d4609211d2ce8b793f63cc189c92726ea18c393319b26d1f02d293a8661cb7b1688825a2d9491d24dd5b0b69425258b16f4448f85089995b5248f899a2245ae613a56c4684da42136439ab1d22fcc993348c1cc4cc5082840dc459822753d26c5d2a226627ca30de28674ad624a2e44444384448f90ea192d11f11e9189989e9e8a19460458a74cc91a7a1bd6b11f2225f85348717e54450983146ad8889d2bd8af89b133444a496d2a235847823a9b86704db0e47afe13a8f8bb88f53c12d5cc8f5bc48d271274cd3d0c117b21c49d212661ad5902eaf65456b031a865f899a5e28d3b)
(br 137
(k 5 9 0x26e618a923e49c4684385b48c1bcb58a913324eada5e11e0aa6192528226a688479522353b)
(br 145
(k 7 12 0x6311111a26d3d1d225a3a41b469242242888f611f2225f9591368482e88884f94f50c4cd2f21c939a208f05b50cb5a9e4fcab92f14325e5992752c27a2e8511d215f27d4b15f13d47c3454b21c49c7494b62c21c448972cc27c3dad6298266a791f24e55c9fa7614b26c336aa8d13022d852c9b0f64ed1f11f4dc871430a623c1d87b1721331753d57cc3)
(k 8 24 0x133172484a896d4f4a4828d3d04d82b2928b911a25d3d116b594f57c9da6667c90868b062fc14c43a5e15f2d6618a681f87510e2fe5486088b55c909861c55916d0b92daafa3a1a21a2a68c109f09e9863f84b12e17d6b0ce9d8b68d10d15452f15f2354b13313608b11a9e8853064f88717e318544289a23da3e26a4fca887f56c1fc06c33645a5e116b58978f642431a3e0ec11f52c9fa5e56c5b022d1f0f623c428609369e811d3455f52cbd83b2b61ec8711f4fc22c4d95b48452d3730c484d592f26e10c5197b14e55d3b50c4842ba458af93f52c1fcc326611e9d84b89d116539d228c52d2f00fc5d2be9e8a30ae1c49b2b62fd27)))))
(br 82
(br 96
(k 8 19 0x5948c48cc31160bf2760b68591711126c53913091aae3b96504d90e1dc2fc7b22e8fa4a174650c30bf25e85826d3724e8b89793724e42d430c347c48d6d05d29c4f4aba265086d48b89392336a9e88593b2fc899420b49689d24aa484ec5c428d5f296ae97d2da23e29e9dab2062a083591f5243781689789a1260de18c4b89a28c2d97e21614c6b4b408a468ee9285d14e2da508e22ae2fc518db0db494216ab96515748c4dc93a8647d3b10b06324657d5760c0fd2f12509d8c222d5725e1bc8746419491843a2642c1ec4982d0498624386f1169784ed2511f21c21d39028d3b4944388b26c2be1fad6208918c60de13638a2e0f622e9789c88b97e2161ed2f2264653b1232263189a0e242c13a978c2116b583b8ca22e3491916421c31849a7622c6d90b55d0d)
(k 8 16 0x15229c186a088592245c5c84648510b1ac214215174bc4bc8c90e68a4a27a27a42c14e97a2e47a7209190a2469d8870612fc2152f11649d251ec10e92847a7624a2484953b1742a53908f18d130979662e51f05fa4a17e8b8d112322e36c6109329c09f10e92a5e44c6d90a0a590e2fd250a743539053a463d868aa21a20b4551c45445489c91709695292a3e296299331a222c45c47d3b2cc0fc1124988b45d2707124e5d41c445d2f2ae429252e45ac0ea4996b26e1ad2f27215c4584590e899461492fc42cab94f24e4cd2f03d91a0712469797b12f45c2c9331729689690e928a795102e90a23c97a16152545174f42864cc97a7a4589d96f266518518871334bc388bf47d11))
(k 8 28 0x8322e2fcc114e0e929c358bf24429c3d89324642c4793608b8932663088b8de6084d8a30d61549114e0e95548b08f946a09092cc2449f0504c1184a901191aca49212e49185109e429912e2244a088113e928549b60ca2e88594e2420ba5391f1ec42c54a7214e5084ec2269795f4649397245c4d88d2725185c89e9a2174a08911021ec4d8a730c22e4f822c24d174bc4652528c6d849a4619c9c90b2fc13b4651318642c919170a28b614e348898ee86826c9791f21c22c93a26174378c594942c2264386f4644648b946508278c30f624c6d86b13413b24c4590b28424d4f08f1bc2690921a5f82264384b2165089309a11a4bc4390b4346d95213b22e519572924b44988515913444ca70a92fd253044b45c819cb92841c89194f2ca2a8284833045185388f4644bcbf3a49d))))
(br 132
(br 86
(k 8 22 0x9397e4cca690714644d25123042c5525c60a4a1b4234872c409742cb110e44c752a201e4549633122fcb0a16afa4a1b53d22e0aa1394dc13925d0b0632fc4d8a357c57c51caf93643885858468a7a2c43296d57c0955512e1549f15f5a42c43a83aabe2b24385b13691a4a8f88395f2169a9732ea14d28625cb112326221611e172afa46ba94d0a710716d1715947c752720b141c439374d4152af97129a27c4393317948c2fd1744457c2cd472a61752c429c3c85f8a3aea1fabe27451c889312863a8228750a94453d0d38ea90a1627e4cd0712117ea68bd95321c16c3a8235475649989b27e0f6134bf48d254b426a14e08f125310521642aaa19071045e5110e22429a8ea0e44ea5a348ad8ad95515b5b4b59374b420e4755526a2749b13542c8994212316c9e857d631364cd1f22649c2c49eaea4d50d)
(k 6 13 0x1628f826c9308d47c45c1ed231361264e98220e5193943441c274234c110d28d1f04d88f91a49d0d24d2511f20e509110d103aa4627c4949d1250752350715545c9ca1a9690b))
(br 144
(br 94
(k 8 22 0x1230a145c888b6a822767490b10b2e53d08503285449b2151722244ca598d17510a85889a3215b41ca894f286464464b95753d55408b933554852824ec504899551d53d296a685455515444c246444898aea160fa429822e474a7a50545048855d9520e328b92da4fc8ea7a15426c7513d55429d4d28a2668994f5943a423c6093d1d2a283515526e4cc8b9510c1464988b91d24283e88590715a5088588222441cb91074c44cce91d52d0838fe18c2750b23213a41c8c88510e5c82143c91e5689111728628e2fc4784d42c42cad27c21420e4293e4645389d26c4c41071224dc7d174ca8790ea04421448a8a134654c12da18232853d2d2ba11e32975119514414f42d25c4ae96d0ea51442a7a4c5c911313e17e85aca1844c49d2a525)
(k 7 16 0x9d9452ca44c9a82ca47d3b42c4294d10e5a450c9f9530b48561053b10a162aaa2e13d42d4b26e24e4d4919374740b962c8593b0824cd2544414f56d0723a4ec2e283a4630a0ea214a91511551d4429368b9350ba96d1d40f24b8a910a27a3989d13127ca5a4a0b7a76ab892a3e41d6512528658ca58a92ae2155526a85a5a03f266276276858b62769a89f94b10b4ecab90a22e9384593b4452544cad))
(br 94
(k 8 17 0x85874a0e1d28b919085aca45c595070a1885aea1368ba5a47c898ea2ba8ca7a1d24648b8aa1822223aa1a2ca8e845c3048b8934b44b5071e4478157272859829e91909b41c5d14320e8e83e8ad2fc45c858bf44433e60cbc89791717429d67694ac94b17e53c41d65434305132944f48686f11712308b17485a1a22e5098225e25e8b8bf4748c84592f2ce26686a2211929ce910d44d4508511e3042ba16c4bd0b29420c4b0f623c79093244294bf0852b42140414f4ad11e3c89d1d24585f97208b2164dc4f47b23a434888f20f64e8e922653827a4789d0ee4bca5a1619b16c23d4b26e4988597e5484bc969392ea52c5d26d25)
(br 134
(br 82
(k 7 15 0x11f11e48c2723da0e2ce888ad15f28c23e26c918a34ec23e4953b1ec24cd12661133043d8a907b2be5898636c3f04da7636c1629d98616849451a5a07b11648a22184122889611b41a45193a24a30c4e87941c42ca91d426c2463c8499628388b10723c4b51112d51423c8384b55f0d28588597e36c5a51330442c838b4a4a30ca918c17e9d84589b0c12b52f088982c983492d22224c458979362768e91e25a22c5309328d17)
(k 8 19 0x4bc7517e04b0fa3c87109128cb10bf1b454a5a1462a865032a4a096a4a538588ca30c83822a721265f87f1361265491e0ea36ca327424c5390b0b14b43a8a906d12d2a4a691a1c53510b0b141d6508f8930ee9286911f1944949a92f0932fc51a7645c07d4949995d0ca5891713a12d1f4a911628c8d3044b48882c44e8c30f69686d16c494a90d205b57488858931222968ea13a2a53511f47415942cb9963276969691364441ed1f2ea1a53911f14f1869a8468b1494c12b415246896a2230c608bf0609523e89689290b27438849841917274c108d1ec4951d2c40f23d8c12cc25e4987b25a4ec3b8db28d45))
(br 86
(br 150
(k 8 18 0xc32b652c1bc7b14f4bc0de268c349422c22c26a4a2be23cb995329a4bc9b0cda7a4bd3b45c41cab8b12964bc3a45394b0f60fe4fcc35d523061a0e33e929231d28889d97514e53cca94d26e5248ba3a13d0f613b26cc313b56507107474a98a317e52ca3aca03da0e588a49d228c5fa6a47c1825289e868a0e20e3a8f220e4e4598972c48882143aa7a9783e9171164bcbf0971711712fc4d05fa622d8d12821a25054b04d0795c53d04d1b71e4234b313a589111af14b12e2be5988b55ccc87f2141cc16d3d26c1cd2f02d84d2c41c541058ab22e4478a53441e5111742fd37494444979074d50b)
(k 8 17 0x24a09b41c9e9860d141d231160f24f51708544c2b2af93d26e0f2baa1622e4ec3d04ecb1494ab89214e5d48b89d84d83a84b96242a1645c5b44ec9b96288a4a14b41c2b2ae83ca7285aca60844cc126e5443a89caca52d4d097a222928b8da24a4bc2ba47c5fabe8586914224aba85252510b47c509832e29e8858b110712c378928c34753b05f8cc90a858ea186a684ed2545c8993a2be45c4b8bf22244c9b94b25e1532149c85fa3e4450b2a441c13a3d9621868f858a462fc4ed0b2262a535))
(k 8 24 0x47c1624bca5a0e24c09c3783084e9622445484107b3055f03e8f65f8a49574bc3ca1623e24d7113d2e2898ea36c57c1bc0974b43786114e244b10b11042147911610a444c157c4446097e859711264641d5131b631824c304c316228c2c4488f6126548aca728384781355f29647cb104d87b174c8a5e0624e4979820e23047942c304888a08fa28c8c97e11f2aeafa6e9d82d24b53b10a268a9b3e26c16c4b44166c2b9490478b62155f04d13622d1145c2468889d84cd612229192f24a4b51914f09ca766189ca4a0c33058341c3049d8af90a4b51702e4850b124c6d8a341c97858a2e22e608305170d10839621e49c9869d868a3e5285955d2724dca491913b2f650cad88b1465f4afa2e9289d8935142fc1868cabe9193a8e808e61a761820b142d3b11d2724bc8f8a317eaf883a5a25ec194a23a888a5a2653535)))))))
(br 96
(br 132
(br 106
(k 7 20 0x4b8a91ac4e84f052d79272969830fa2745944e9524842759d13f634a692a21c2a51317e13312e24c4683596e26c9507f194458bf03fa5a25648c9711659aaa13324292899a2e21c8994e23e072494b709b4dc99892a5612a3d85ba4e21c2c91728c12e26c9512d2cc8f80a92dc9524e51d1f1261664385ba46a588b94e1165f85ba261262548b91528d0d)
(br 86
(br 150
(k 8 14 0xa6a7e2ae62c33c8b94628e33c28d535ed1f0c32a645d3311f2a693858c33d6d26ca1a0e20e16d41ca32ae4cd5b12711f22a498c310721c33d5f0cf0b347d470cf18699a9612a45c45d5f24e5d49a9254ac26c9f83a83aace0eaa58bf2423f81ec631252a69f84da6652c9092e04da6629d5507f18c5f88f21c13683a4e2aa8ba460cb88f254166ab96227a6789297e938478b58a988b19e67c1ac459534f55f13d1055706b16c19eaba9627a9092e45d0b)
(k 8 21 0x24e306a593719e9289292a12a1d56d282534296ab92b2169e885b0a107246ab8abada1c4bca6a1232c2ab97922e4f5551071231164cc4983f96606342c9189310e1ec9755c8533a146c089e852ccf26e2a6af88749452c21c54ccf4958508592e57c25d232f628c7503a93323a33caf89993f6352507553426c2f620a3a588b0a7aaaa3e24e19e15f55cb192726ea38b48cf47c4dcc30afa7a4d50b15548d254444f49a9420a3624b68998549166189591a2664e54312b26eaf88f8a6a7e2c613f26e8f93656d552560ca29a998bf2de88a2e11f4f52709c94626a9992711f57c57d5744c1868fa4a29606b25ca5aae5ec07f47d554cc4752748c494684ba89e9432725048994b57cb6aae85a2a2ae0fe2aa10e4a9521552f654afe2f64d89f8cf4951f08f97324c91a4e20e33ca69234d50d))
(br 134
(k 8 16 0x117044d2355c1fd1f22e21c33c8b1265489112726c09a8a92e0e217e2aa8b92d0a949449a3e5182663189319e28c8b81dc714d4451270d40a34951f194b10a6a4e24e21c9995f0a32dd5701fd571dc9992748c09b5c52314b0975c40eebc8abae29290711628d5f083a46939394b44b428c9993625a4592b29a8b82da2dc390a32f68aa960dc51c5b97e25a58c6455729649d3d05b9468984b9552c445c6189b052c7f53452ca32dc4b8b14fc2dc938998c312eaf9171351f2544b455d4d14d14412d0fc3d8c357d2308f05928c4b90e2b644ccf11525a4ac99a2e05211528c6506a1f42dd1305119e0fe5b8a310e92843ac22be0a6926a98a216ea38afa4615224e5b98645c4392a0a592a21c5f8fe13616e4a9464545947c9d)
(k 8 22 0x16124a2dc47d3314624a9f8494254a147c9aa4e12757c67a0e27a8b92d02693710e44d1f1412728b85496e24e8581fc50447c0fca71465cd5f25a8b83f96e53d3316b55c4b53f2961524b8a1848c494b44dd4d05d0a355c9f828c5752c52d330a58822844d47c57c9688ba226752b0e0ae644422e4685489b16e2ea3e9e8a189f97b47c91891a965ac88a3aaa830c4d22e93825a2141cca7166ab92e1425d44994f49d0b13d0a32dc85822d3d11f28d7b0e648d13254388b292304d25a09f8fe968968ee9188fa9a4a88fa220952463f9130951cc458971664282dc25d112542a55f10e24c328cf23410aaf97113a13ab2829c974450b49515))))
(br 144
(br 106
(k 8 23 0x9a4a85b8faaa89d2ba08592a48c8b95d514268810ca08ba4e24e3f9662fc4784991129c29c8b0812164b88993a3e80fa538824888b94618654a7a0fa10e4d48fac218c6155d22e1175854d2aa29a2c24e90b1d4554b089d5945344d22a1a90c48faa2915144ae8488630f41892263e9171448a8312ba0f4850911942c8226a29171275747d0b21944109a093893266158fa126489152c631a26b7a029152d48911a441c6d91304d1614dc9b11714ea1841d7b24e26cb7045a96858918bea2e44c859520fa0918a23e847922e5b12caa7a22e22e48ca08a0a9e9e84f53f2baaa885a5e1556a4aca3e1228a8ba13d41c8593b2b29694214e4b41ad1f4b309529c348914f4254329460fa2683e85196e4e89e89d2a52509e82890a2742caca9423e86d841a3e5d43691753430c2ae4592744c85893a2e1b5450a30a72852d028a3ea7a6345154d28429d2d0da2089288ba9a29a598a915519)
(br 94
(k 8 15 0x3c88593611649420c2a4348fe2745ba2e07d2dc928ad24c1169b88325e52c1ad1f22667a7e2325988c91529e584959130cf1229e8a7826c9db2a9e848a2a5647f09ea2e4aca191347422a22aaa936464548cf0c644c8b09b49413a4189524a16e8991e9988992b07f48c8882a4b99160834fc9b1331fc9da2e42ca709d2ca3828a83e823ca788523e3ea1610b104509160e6898ba92328a214a08a145d3d1650918fa246b994b2269e89295a4dd611d213a0fa51429d652769e92b22a09ea2e929168c826d0747527)
(k 8 19 0x13b5148b8ba134998a180897d2849124a122554b68ea4d40a15556d1136a46a489a7a5154d061a9674826ab21410ac41874a4627ac29370c31d2b68918e90e92445cd7d30a594aca6609129c514a6850922a089ea668c828414a7a564950a914612a46453906106ba889a664dd251b64e823232a3e48c8b84894209a74aba27620e45c45d132740a5551334451d11326a2769e9651f448d2d0509432a2aa82d0222ea12349c0b48b15c53ada1641a4411552b24d41a56d4b42149a8fa10749c4dc96a2e22e9d899a2244d1d0a68d24b4209351351f4e92c214b42c9f862d0b26e93852d0b45449c88a2e08218b45cbaa7621652d2d0b4a4e6851111715da91574cc7648985658b266d48a68aa5944fc7d08a9355642a8a90a938234882054a9ed49c10a4b689f89a95544d6147c42c9396d18714625c8593326c60c4d92721633d4b0551552961a56d64507494ad)))
(br 147
(br 81
(k 7 13 0x5309e4fc9586107b25e3368b83da7636c77092af65049591a2b444c4e84a8ea22c568d513b45c23c8b91a50823c5393a50444d2513b45c29c8b95a122274750611162dc6d91a11f1ec6d9172946905688f91a92a2204a8ad49445a3e56c8992b14e116978db0bf45c93)
(br 63
(k 8 19 0x1945288d13b07913b47d3d2ae05d4b49ba1626e918a695712622c55d0b52cad02948b8a724aa48f2534bca1a2ae8c8a106194f4f415cab8b729e0ba37a3e29c4aca0a2e29a868a794928259442d590ee1868fa4a13623c7313348c45c45c9b2964b4b688b24a25c9b89da3ea188b891a928892a04ed2542c3d92622c45d110b2126a58a10ee4d4a19570512768f9232fc11a2fe45c538634f4a529e534126a59232ae5689d14912a95856a860ba53cc1a3e29e6057d0ae8c314e4f412d57564a88ad32a234c081f8ad1a4208619229684e93b25a2144694d24614253a32748db)
(br 51
(k 8 22 0x950b342c27a4a89e92f5e410b2f48b897254252da3a4929190374354514504aa1a4948c97a1a43a91d10224842c3728a06eba9aa13f28415ca92341dc2788b04a86e4642554917e44d4514f3a49d137092a6e22e91a8a28aad849449186a5b3e13a29c4b8e910624c3b87109a2fc1cc4584d1061ec9510b2dc4285b91a14e8685b97a17a2145f91f2cc1e40bc4fc4f10d1e52f09725447837a3e1267493648824913246524ad14927652c9b90d24a4648f8e9226998db)
(br 57
(k 7 17 0xbd845923053a464da8a66c17a29c951352b455d0d1663a50b1570b757d2b1b60f217a46826a8595a0824a8469aa1dc68cbd29620c6daae17a2891112425eafa2e1d2434a488b8964649b897a4644c48d4b06f4ac6da660ea1d24e89712f07493ab794214e2166188125425c51095214254bf09522e5984955d2f491)
(k 8 18 0x25e50c4786786790d1d285889a5eab853a2e047aae4e8489aa1225289e97a06ede88557424424c8894e61c8bb120a90dc4890214a25a5eca685d2441bcd523a4344d89d1662a4c302450b53c2494311312f4f48cae629e619890c4a16444a095d23210a748db5ec26d0d15f27a8b96551430c5f81ba5e56889859a5e53c6d8cf15f16644d1f4cc09a4788b0d253c888931b62fc8f83d852a1608f42c7490d1362ccc314e488538528f620c3a4c31b61f8a788f13b031aae859231b630d5f14f2f623edf8db0fc3709b0a115229d5733c2844445097d29442c918d54f4a684285a33c1061b85f0a12140dc772745251d1234354514f08142ca28b315a36c6f03789b15747c9dabe53c918db4cc97)))))
(br 153
(br 139
(k 8 19 0xa18255592ba56c5b95f0af95b2b4c495d28a8892d087284a4a7a2be4b52b0af8b60fe2544788314947c2b4a126c1454f56b4dc5252b28c177444222af94126c2cd2d2929e89f89e95a50d3709fa7a2592b1cc14621c4aa7a30c4099714962427a29d59256292bb93723a568af85153d254428afaf24dd4322c564a282f45d23e11f17a6a4954f44693607323e4a8a34ac12ab193d2b228c3a88d22c1464aa7610a8e84749509513623e9e91d1fc6253b0954bc4d09b173256524a18bc9a347d590a94ec2a91d2b40fc6188f1421864bc4791629c5194a25615a4ec5295d47c9b81424aab22f69da7a32aaa2862ea4d8e225e2be5d49e9732f451826c3faf69d8b89414b45b94943413957c9ea3e2b24f52d143524e9)
(br 137
(k 5 10 0x4b8b708b0ce2565b93b1469f84590e276978619b62f64dc4bd3f0c64accf)
(br 81
(k 6 16 0x4fccf12519e19e459b727e11625a3e27eb384b9661162cc888771fc2552f0b32dc6d8458cf2b64945388711f2dd2b0b5a7a9b88f)
(k 8 22 0xee0d65988f2ce1666d8246a5afe604b196b2ce2cc2596e3f8538ce00c63a55b48c5954b336af9351fca184d81d92d1fc5baf60fe47a9e0aa94b5ed4f5bc57c5b83084d93b30c748529b69183f94e9f826c7f33c5fc5653b05653b27a52d2312330ca185fcc326c57d4f1fc12a3191e02955718461a46276599b624653c8719e1bc9709b0e255c53856a7e4585284695a2dd2b02dd231ac2d81ad2307730cb5a960d652c255230b611d52cc32cc2be2a4b32d64fd3b03793f10e1f93605982b26cab98618627a5995927e9d92e24621c2f45689509b1bc2596b2cc6714311d5ac295770a18fe26c8cab24585084b9522b45b99e11927a52430d3b29456856a5a48c5b9d28f843847c5353f11655cc30c61bc47cb719e9e95b29636c95a6e23e16f3462aa5988306e55c8b66c10e59a9617ab595b2ce4fc9d859a4636c6788f16e29d2f))))
(br 81
(k 8 18 0x9da5e4e433c33ca913b4644fd490652dd250672842e69791689824aaf93529633d135ac28445a6e57415a4589f8a58c2a0897b561254348e85d4ec33c458b7040a7624c4a8ad4957b0b7086ada2848d092a1a174b692d294434d51250b752c9d09299e4591d114043a5e458ba08a9284712f2765050d0aca96474bb87b1b14ec2229d88b58d7b5740974ec3b85b0ae1acab893116928cf14c9582589c89c9494ec9f8f61164981853b5044954b1712825b852c8b2822545ed570a121a276a0a7e4ac5699e16e50458ccf25629ad68f82b4126569523545ba261424e94e2b64748f88f849a6ea188f937534093554749162f6869490a92a2b5811c5085b15d5f09fa4a2848694928615a4344a99e26e4bd1f08693729250cb9a7e0571fd1f13f2dc4392f336af9362862dcafa56b184357b12f0fe43854a7e12c498605395445256f4ed17)
(br 159
(k 8 23 0x514c31450c22fd250a507b1b6308c355c5689e82d92a53a4633c4d4294ab9862322a467a4a2b40b64789a8f653a2629e0f6aba3e1431cc9786da264aca78678c30baab6186a18bf2d63a5171b6bd823e5494330c9a92f17e23e2f4cf1b6ab91614e4344a8619162145f86188c9165084a8ce142398469aa1864e8458a726c45cbd16e4885b83542b25492a244528ad0f626c95a3e5dc4ac3d8e925c29aa5a6e6195f03f2ee6fcafa7636c5384ac9a92515f24a4d86b4f4498e90b72fc2fd4113b36c2954b0a500b4a52546da4a0f64e89297a2dc508a71144f42945484b2ae29c9515a296bf8af919654254928f22fe49425d3d15a1657130d230a59861864186326e24c5f95f1b6458cf0868a107950d3d03988b50c5656316e024d1f26c96a7a20caf96319e2357b14356c9508b2f656ce904aab29d816d3b08f22cbf45c7f)
(br 139
(k 1 0 0x0)
(br 165
(k 8 16 0x21a2763791d12206f06f2cd0b0611526d94d0bf21c67a4a27253d37043a4a9584392544c21c2442be929b121d3b2560c267a3e11f63c4f452a16085a7a4a855c9516cb322636c1fd2b08f94a3b8278a51b64e9860a78cf1b119e48ad66341fc8f09317a2485e94a31a09633c8f16d0b17b4ac5b446467b1a4742457b47c4dd1310b1421045e8ad26e4ac5b51f14144c42c33c9790b10b1fd6b2860ea4792b0e609289ab212a35433cbd244072618858fe47c9788712652aae31e5242f45494355c8c842a6e284b29350c344c8e92b5148b)
(k 8 19 0x549192ce0bda76afa564b49b9350fe50ca783c87f03b88d254b38e92262d8309251cc53d9b0a78b62781fad60865f8aa90d0790baabe4a98f22605a5fa4a29c1fcc35ed2319e2462eeb782542f87918c5989e8b32561eca7031a7a254748feaf80d2ce9350b653885142184cf16f13d09ea560d8b30b63544eabe6184dc9553c08f4ec9aa7a246ac967226a0a1618627a12a6788d03191115a254468b30b6af8be19e0b647a86282a7a162fc8b00dccf22c4f44598611322c5b1250cf22d7b47c0c227461a46564ae951292534a293d26a4dcdb)))))))))
(br 106
(br 98
(k 7 16 0x44c5850d09324e21a2da12a8692e91843a2642d571232162e8ae90d07741c8bb0210e5689389190b226ab85192726622c909174fc56847a9eb98498612741254349589f28c255211212743685752109b1564aca35542a627ca34cc26c4849d21a3f8a590d12642d271514551f09d03d1c4188988a242851858c8f88f28c59cbaaae3680935b4a31b51326648511)
(k 8 17 0x2e296921023ea8a9629a8993f1c490a62584519550b2a5a12d29ab289094d634a0aaa08bae296af2165535611915449501ad4b1c4439211465555d115122504a88810c25848d12d27425c18d271460ab8876348a8e228c20898a4a554105214b41fc1ad4b0ce0c61d47909721c4b4a09552424a84f917256254a30a344d1f1512ae0229083a9464cc28d152628895a09148c44d41096a8283849c93302246a092d55c8b8a59330910afa96a092e12ac192722622a22ac8840852184bc9468f86347100947147c2543a926b283919d1849c8ad58428c438aba2624e48d654c50d))
(br 98
(br 136
(k 7 16 0x4388311e1474ac55856a3e15f4f44acb58ad47c6d13d15f55d0711513e47d1728c1ac7d0a30a347c55d1322e338d5889a1635616d075bc2be5190b0fa136839231cc4ac5195b22e3f8be91314645c9e91628a44c92822c22d6b08b23c254a345c928b184788a2b51329e09522c1fd6b14128c8992b47d3d12548d330ab19e4e4a89170935049b92313545527)
(k 8 17 0x47d1506d4f416251ca9850899a3e8ba7a1429a833d4116251c47d1725649c9a9312268681b51f575390508712da49c5d2a265417d3d08980c45d07f1a4a108f942b09514f452c7116d08f89990e508a5ae22e95145442a7222e1428991510e1d4930cf10e4aca790d2a2256a1a6a568b28988428cf55d2706325c25c3f88531e9181e50b2b4484266429272be48d5712e8984849328c2b414752cb58aba165683f8fa2ac5650d1c41c4510d29654f4ae9552da2b420a4215a918388c210a58a3e928678338a32ac33c6b14b4344fc51933067a96bd92309aa462464cd2510a44cab15319e0fc618a59269389194756d5713505b15656c8b92622650b0226c26c19cab0710ce8684d97b036aa65594624645c7f47d07))
(br 134
(k 7 13 0x262b992724614692848c33c48c954948f0ab1c441c9d02546b48c2d8ab2dc458a314b28248c4fc51a0e24693926ab8d4931115262569810952c52d1910aa9469c9610fa1594e4a69613025684a857c51a828a96e2745358504a8fe28d650b116120e4a89d0b12c25b8ad4951f)
(br 154
(k 5 10 0x1111270888d6ab90b2465cc444a13025689193324e4dc9584ba165e52d)
(br 162
(k 4 6 0x11713a9e83691755446871)
(br 86
(br 138
(k 7 17 0x1b423e4b4aa8821a431a208620d2ce98550449c9f88892355c9988564428ca68e22669289982ea725344453709724e56447d3f29653496ada0e2222b6b52554a0ae218b5357908888b91365452d4d3222356d27aa88348651551041947124a4089c991045b1a5d5132b2282ad9b1342322bc8711a12aeb68b68aab22a1845ca312759c5f933444a1)
(k 8 22 0x7531a04587f14b4c451a3e408413225c44cc4ccc69592168f84148424c7109d4b40aeb09716d5251590a5a4a0e24fca31d410a2a63a9332ea48c858bf4944ea62bc81d52510258424ac6a42505552a20452661a51f09342c989a132261419e4b41d5474948597326e6148ba42554189512829e8b6937091a860ea8393931a2689d28450c565252c2554908aa9614f44292a01157c57ca325a4c4aa8a112d6d44f5a115710b0b60224c533199022518898e292b1a0ea4b5272a288809f17e28d3147c4992d2b22be8993d133296b082c29e84093a11ca7a3e49c3a84eaae9084cd5f2628884cd6b4dd2509891327a50c9f9372c292b2a23e2223a95725a4f5551215d41d44e89545d4d))
(k 6 17 0x27a22e48d111714b4146aa84e46d544089252e2674c6b2205ba7ac892d222488928821b52dd411991c44e92a12a4681748889f8ab1869e92a49c859232262224b444c2751f4f44690b2dca1))))))))))
(br 95
(br 150
(br 108
(k 1 0 0x0)
(br 114
(k 8 20 0x25618f28e6fa3223e498d515a4ec91848a4a27c50c4ed5f09d94330cd514315a91838a72056abe2e29d9226442e5410c29289291e27651a2a2c44646191f27648d2105e8af96292941152544b384a93b49c2a47d11211630c328d5276a9858942063a4a9d95a02297957c548b32fe4c5255542ec4f97117a22ca6891a76474c596b2a6a394f18b12528a4c425abe24a9d85b116a1815a4595637c5ad2528e26231ead96b30c1ec4d48b50c18e25c4fa4a28c5ecc31429da6e28e62cd38bb31e57c4f96b46511)
(br 111
(br 116
(k 1 0 0x0)
(br 84
(k 7 19 0x4a4b9232332121494bd0a397a4d45592150c262928555310a15949a9724244c5590b94844aa3e28ea0828a5ca6211a9293d49c19498a1a8588ca7e2129b84947128243488927232978c88b190928a4d4b910b484528a3a4a464a090d1094442dc2dd4722250442d532be93a56085a3e49cbd12a4d4ad)
(br 147
(k 7 14 0x1310b92845242b25589d262254b909d1422ac891311312847917917a4c51102ac9d4c44c459c7f08b2bca1095444869aa28a4954142c1311723f82c93a0fe888af2828584a50b0666a93723a528b88a11652e45c509282474ad)
(k 8 19 0x95832ada52c5048893124228a1652b22451d25090a56508294c750c29651ca5030a1a4eace21a29631c892924952f0b297a186274a112a2245788895615e4f52f04595625c8d1472dc4ac2c695abe4bc4e925294b90888578448a15249cb3e13a285312426452b044a62aa84eace0a11729597f12b59d3d14752c2ac4e850a52a1890a5e1124bd0d3545442ac18ca54c42246121a4645245289526e5082550b484212aa80da859423286126213142d2526a05ea162ad310a48e2b894a26a554294950a55948caa20892dc0e49526a2f5212e421a4a9190951c44c4bd0aaa9209742d6d0711844a94f26e5085088905092e858952e4535090a1484564a893727a5542950d3221472a65256d2849094f2123c9aa8f82ac164bd4ac5092f2b24f4224544950d3a165949a95512a5c8a147c25c469653224e4a0a4a2b217a8fa422628484c441434ad))))
(br 132
(br 112
(k 5 8 0x9594725209751c4ad574342dd270ac947494a196742c8e8d5)
(br 88
(k 7 16 0xda234489111262746512306306d48c49d3519e569170971250e21f42b4c748c9382449742c2b49d19e45c6509110652415a4886d16e20d250e21664e89315e4d42530416c25c7b1762a85ca3a05d9173044889d2165685b917434514a903187b3044f90b1524b89190b2bc95)
(k 8 18 0x26a938938a316e5489a88a13e3053f0d216e2b40fcc110e24c4589f1564a828c9f10b3049704d222638888319821724a88b94622c63831d1116e1b44893e2ac8d01c95a5d8af0919828e85b88d11511533c8b84395a16e8598248c6188e88d16e4f8ab2742be5189299e1292dd2722e86845857cad13a2ac8d2864d415a3d8b912e534af89d1569383f8bd91a50c90a3e11713547026a2e438858338de12c2e91126a63c216a595b29e55c9f885a564d56b11f24c42d470952221c4909252622b41224697212294a4657847c8891a22e9394326a2dca307f0e24945c85c88b8b30fe4a96e42c2464a89316e2e48d10b2464b8318930b592718c2354d2522450b2bc1c4254b70b742c9d304d5)))
(br 96
(br 138
(br 171
(k 7 20 0x8fa5e15d1063e8372b25252325613b1f4af9491b64bd272c623e0fe09d8c652c4e94a308931393547083ea5e2b4438b748d25097a3e0fa4952309d8fa31c83292a784bd1f03f8a910e2226d89da8624d2516e385231250e224a48949232164509aa15d1232964b92f24e9282c9aa47c2b292a9e2844e8c22288f84ec35a4a292a78db16e9183849d94b10e36c5ba462be4ed2726eae8a615b03f4ec4392716e3852350457c8b)
(br 99
(k 6 18 0x13a1174ecb793f29649c2764dc43af615b29e9d99f45c51893a9692824a8598b684a596d08722e4e893a7e28ca7a5e25ea18a5a3e1112763d95b24e4bc12d4b2169194a36c458e1)
(k 8 20 0x8f83197636c9d90b0928a795e36ca51722dc458ae86f11650835852b621168691a2cc2cc970af1f450411497254116a593a12a0b25295a1271f44b85b8b349436c578de45d9f0d5097294598b70cf16e8f8568a544425c458bb28425c3848b0ad4fc5b8a51b649af6488938a113a2b42958713725c52d1f1a345c45c5db261c222c678db0e145c5ba7e11a2949f8db2bc1f49190b07d49c4395f0db27e9286d90b2bc24a938db23e37895a2ecf89b91f24eb788f90b22eb1848d3f2ce50427e568e12be4ec4b848c932bc48cbb53c9b90b0bb45cc4b1a15a27ec486b06322c9b94312e0b69594b21627e4ed2312316e8f84b8bb22e22e9f94224a3846789d9aa50c8fa4e22e42d1114b0751c285892a6e53c8f829a37a4e8b926bd8fe04b18f5ec4592b1768f93b08b0b714924c5285227649c11c590fc1655d1272b45344fd7b47c294bb45ca3)))
(k 7 29 0x45c384ad27e52c16647c5696322e92a1646409109c84142c48885897122569372944d0ee10b29511025c5342c378e22e52528653c53d2323e4644445e418c9d9172c52529648ca7a1a22227a8ba8209da4a0f68b91f29493016d134a591e1ed251254bc15e58a1a5350b0a54dca194f23e4641269288d45c7d1163846d848a4263845d190d542c1252950b2321268b92111621c6d98e4e88b852a324451d))
(k 8 22 0x1160914451714627407b2443895b0714ad1711721c22c2a28b92255893a220b29d9aa0791220f68b9250911143695735523142146548db12309da4e48c398f62bc5488b2d617f0f693a1619c2624bc7110b022d0b1c442d172828a91921a1e41e46549445c5490647852825a8e4bc30aa3a82152889430a65ac2964943e90b4552307906b04590b4547b244504369510f23893114222a54a2e5688a88b47c2f425c5e88912223454a2a1743381229183f8a51168b81f4a911647c9f454ad047c91891544379253028a90b1b44e9720d245c4c49e851d0b49442d110ad4dc21692a3222291885a3e5e88ba3a36d2111d04d24415a8b80a90c69389142c8f0f646491a4a07949c3982452742ca196b2468891f2f4b11150a545ca331c0ad27c49a2a2965e88aa46748e1))))))
(br 140
(br 114
(k 7 16 0x2a6296b583591113a2852313e2ac12930447c4a5571834452313e5295f07b2f455a820e227d250bd2ba0c72f44885786297a1fca924e9284fa860c21f4a505b523504c123c05bd372ba3d8a9a4e8892b2ac22262d1351c4447113750c49c9322c1165588112e27c528459526185741ec9f1f4458929565185082c6af97a51c2f543256938888b94dc50d1f1472a4df)
(br 111
(k 7 16 0x3e956ac8618b59564444bc8d15430c16d2845789a1324bcb913f2255514d17750d1507515ea397a12b4bcbb96e090a5e51d3709920ca486184c4b6932979471c425e4ac524ab2cc278978711dc269420e20af1c4a393158c524a10f609d1c52b2862863f97a08928c468af1421fc4b8509865c9aa3a51f025a3e49c888b7172514a9)
(br 138
(k 8 25 0xc2518810919026a82e52f1ac7082452305b09352cbd88d17221c3d89d03e926518bb08fa762ec57857a46528499164086ab6a384286518a12266786392f42cc113b11f1572948989d94b10e27652c3194a918b083ea9a5bca195724e6788f9162de859822ec9709390b204b75041acbd03b8a58c70d65283795e1a919ebd89798f15957c1bcb6a46a5a3e16e48cbd8af25e898db09e94a4bd0b3044bc27c5b8a193533d1f1565188f9d214a36cbb1c22265eaba2961822d92f055a2615629660840a5e3b82289f98291aae0c107744c8594a36c4f98e1020c14fc3549f89748c48cc71dc85a9227e2e46a86394b2de58c4086f22642cc1046982ab95e05ba2657452d232c631c296918af1162cc2466a9021ac31d5d16e33d5709da26b789da5e1bc2bd0b304931132165e850c31c9325e4acb193f0a555cc116e28c5ea6e1490b760d132762f497a4e928c3)
(k 8 19 0x5f16e0be3b88123e3e84d15e1b40fa5785752724c4f4972c4534a11130a10b91424c89a5e42829e89d89e22c42d250e624a55c9789705547d4d12323e938fa1135346d08b2768b9aa1322dc5080a5aae898fa4990b22e284d50d526e2e51f27411629652aa214a22e16223c932752521a14a244709460bd5151108fa762f2504508aea3a9185290d45c2642648ba8a03d98aa28fa5044349e94a2768e82587b23a1ac45a4a49843462812d3b294930d64e8db3043a40af1f4518a1304c50c22440bd3144c8f228c4f86107d2445ca4a1d21222da388b9162928c126a4ea4263812c9e92712542cb495128a4445297a4fc468b926a30408b3042bc2f44f98e9289293290863946444c521a54831421c628ab2743483a95e15e368a1484468a523a434bb))))
(br 160
(br 114
(k 8 20 0x11e4f46353b2be4e44e94d17a0fa13eaf8a49425842464989f2e4d513d0c5494a69392ac0a9204a1a7622cac8a51352aca30b90fe18c9a9868a93105ac52a6e508d907d11a26e4949d88d2ac918a52a41f4c10a91341f426e8f8af8fa50aaa1aa47c9184d5242465287d24a524711251745f449cab2861d49d95f16107d5541c48d242b694925423e54931534276a68ab0812342ad6d0459526198a09313b47ca11862ac2ac592b619424a939512ba24a8a93923e3e89d98a0c5285210ab0911ac28e488f69197a8892b)
(br 111
(k 7 23 0x16e14926452409314cd384590e2dcb39392d62854f52c8a92105915b495470b692552c95a4e14b06749c5496e5ac284a516b57c0ce95a2251d610c784995116e3ba9618c5152b2ce9788892703a88d554525754ac28565139242554a492a4558d094a5e494889472421630cd2731cbd42c748d5)
(br 108
(k 8 20 0x14b0de4ec3a84ac47d9512c52d3d0b71bc2dd6b21649c5182dd6b54c1bd3b05b8fe1d44386b27622c5185193e8ba4a0a192712742c50c8b2648a8b72be305253165751110b0992861fc93a4a0fe494b724c2dc27c9922a29e4449393742c2c613a194b749452d5f2a6c085bada13e84a6a5682224f8912925691a51427c85975016d4b1f4b71261612a51116628a1bc9d0754c42c8950b193d0aa595a52aa3025b49c94d06224a98aea634ae8888aa93d2440fa92b2a2aac0a2a5683784e93960416853c6513e4e54527a5842a8910b59110de2cd251262dc7d1950858d613e2187f24e595a52aa6342a95d2b4166222ba95d13a328554c499111224bd)
(br 132
(br 106
(k 7 18 0x8986293a24e10d1dc49d2b2dc9b84ac4c92647d13095a8e2d88f99e5184ca46246434b30aa95651c514aa8a6a3e5bd6d22605149d15a3c815612a8a46a46126a398a0868c24c92b4d4938939350deaf95e1168b856d230af44c959170c126a93a2215609a8f82d69f8ce69cbf88f2962ac8988fabe49caf0aca3e2d94711f21c4fc9092b13f44c3b96324e8b89a82e51726215a5751f11724e898a289abd96f444bb)
(k 8 20 0x48cad10b089ac2444cf13712a50c8989a90b24c2b51f246bd847d3f63412a5b8ad55cc10ad31c5785b89d09d19e608888cf10b27c5b8a12b45795210b24624c5b91f50c5844dd1724607f2c69e96e24e47d570aaa3e679822bc0a344c639432424ac858af2a29e96f061152939a544448c44d274e445c9391309a952568af12630442c55d3933c55cad82895624c468cf182888319862165ba2a62815511a8994245c9585185196e1468b9264c457848c6084fa162bc8d444c51612e54505d8c747c4994915e48c4a416e94a2614927e5b85ba2618e8b88999e8f93516b0af16e9f8c71769198222623ea5a9a8689394321a246ab93929a4d4e1))
(br 138
(br 112
(k 1 0 0x0)
(br 99
(k 8 22 0x2044ec1571435753b1f44ed0d2262d83db26274a586b3041ac4790d4bc88818d0b24608f14a388af4442447b10b494bd08f86b1421dcc12962bc5d8bd166274444a90ce13d21a60818abd94a928830bd44c8f2343148696f27e4e4a18ad83d9828b94605b246608af26a2464fca794b26e246bb83da765e852cbd49caf85ea5e1025441ed3708b2965ea3e0872f42ed2344c2763f89712244c5e88b24e8595a15a0ad44408b45c6f21648c438a92445084494a5e84387b0fe2b4c10a527445ca32e44441465c8910aea8630e494c526a49c4dd0b2462460b92353b47c9c86e49b8872e426e3886b3149d21a2161bc33304244bd2949309d97b2966292321617a9283897211611642c9d97a888a59511162045c82aa220aa8589d2b42b428c62a76222458568bd286a5a3e4f8db)
(br 94
(k 1 0 0x0)
(br 96
(br 106
(k 7 15 0x1fc4b85189da3e6788715e05928c50c629254ec9313f07b44cb711f26a50cb1a5e11f57c4943e99e4bd2712908fa7652c9713b2bc3a83ea4e918bb92f24650c9bab613b1ec9797612948cbd8de0fe4fc28d5b13f5ec5749da4e10d27e49ca294a14a468910c5274bb13f24eb9a2e0889428b8a319e1ac4089715e24c8b)
(k 8 24 0xbb8b69d9111421aca515c4b85291105d8a30a31dca52228b8f652c34e9d87526a4dc978b72be55cb789295729a2cc2596f50c2729d9732c25345715952d1f15e23e16e2ec1fd3b17d234a688f95a3da4e0af89da3e1dc978b72947b44c11744448c9fa7644cb78918bb55c5b92f29448c8ba4e2bc630a522216c23caf42c018b50d3b47c204888918c68baf61dc579762dca526e4bcb7857a9642c28a2bca523e08f94a3faf6939211bc23e0762ec37a462dc9790b11145ca521c4dc5853f2ae0b29794313b47c9a84ba4608bab69f96e2a24d4a184ba464bc37a9612325e2f68b94a93816c9d1cc015a378febda4e5294531a4842da16093a764bd3f0c65792622c2b2314908a3276a58b709d9514fd172524d49b8a5a5e08b14b55d1f242514b1a4e0b752c50d57272434b189fa6e4d447c2e645a864dd275ec2ee57ca692f13929a9d94913b4953f11f49d130a2ac252c2d96f0a1942b191142ccf))
(k 7 13 0x28c45ca50552042ad1110e2340a5234338a3444b90b90a113a2446f0b914c2e48b03c95646857a465682cd2f07b0de23e55a4a29e0de8f84ea4e55c9fa460de444af93b23e1b84ec2ad1f4942ad2f14c444525752b60a1a4e3cb0e2221bd5109da1a9f8938868ee1bd63055a764e8b295d2c257c14c37aee8fa2e2260f257893a22459aa15f354db)))))
(k 8 18 0x10b2762943e8a9242928574a89322a449424c5e9329087b31448424292a262a4a304888914215e9395d1452a4bd11a24a52a2224213213252a4a5c8e11d20751112a452822212a429297a27417a3c89f09f17a49ca912f574a898a2429f95a04ca16938ad1130528a942c89a4a13e2f4918a28bd44d2116d2aa8898a17a4dd5d1d2226a68e14e417627c5284c95a4e85504f98a57c4c9523a470a6a09927a33c5154d44c1f5351c204993a284a69173141f55511718a5449aa7a0fa4ec8ba3e6a89a91f2ca4eca184d05b13b45c28c9315e62a4a0fa2a45ba1611723e24c7088fa2621caba4a5683e93528627a6286294d49c5d8ad4445248b89d14644c44c3588589d15a57c1f885a5e1dd252461ec30a92a2e528e10c51c244d210c51328898e6090d))))))
(br 170
(br 114
(k 8 24 0x13e92822c549862ac4689303fa3e409612a2284ad0ab4ac4a4ac97f53c48cae8c314253cb097d50d1504992528eae94f30445422855af2534a796b28e478d51350933044ec24d570ce0ab2b47b0a48af48c2c49323c4d4a30ab1462b4d50910b12345485b52323cbd06a8a30bc28c4895f5349f49448c4ed5d4e44d49284f95151c8b024cc12f60bd2c4c512b6442dea2ae25843fa4a2be4a4d527a2c29a951125116545395ac1524086116213f12652c279512b49112e61a260c528e54513246908df13b13b0ab2c23154515718a989791be156b494f12530ca9a6e4e4ae95106f9569089302343eaae1fc5494d1615a4b586f4eca49351861470bc6185b514a893915d54c51d2126e898558c311656d150928c32623d8928c30d3a2aae93918e24a51a7637c15f55d6b2ee53c989162baa98bb47c28a5743e8d515a2a427c6b22a15e0fa488a92f42c55b4940fe9d8a930c2a42a4912ac254bb48d11)
(br 111
(br 116
(k 1 0 0x0)
(br 108
(k 5 12 0x10b09912b21628cb70992543a85b91a8f88712616e8e911)
(br 143
(br 106
(k 7 17 0x558872722d68894d2a62649792a4d49e85784a9322dd0b26208592a848848ee1564244ba220952ac4c95e21611a31862212308849211b4b90b3043aa215e644912c2264954341225c8890e62cc4c8578f21fcbd0b9048a1625cba8af2544c54927e4dca1)
(k 8 18 0x644a4951095474988489512624192114214711d524448a14acae8a3a420aa9c931106888a99114dc24453d2b2b25ed1508692248498a4a06112f272508aa22212a1d890939134286b683d92a958908ea48858d2f20c156329b51429882b4914950b0b184589742c65031a1631c3d931212212368aa23aa981550b0ba4a84a842c7d4d411697ab212c2848d10b54c2a28ead62ae07aa9a2255823452c8b42c42c6d0bba164aa8e1561162ac368ca03686151c99254454a11092a487020cab2542d86b0f628429a4a9462341fc990a31cc16c16c9502892a5087710e0ee4c884952488548c65b844809a9089742c579322345b851d0b16e4884493d4c4ad0a180889913f256494515947d04c92a22c1f88a94227e54a9e2960d8508e606d1321f43783788e4583f0512a44847f0911ccad0911524fc368ba6185453123a2422a9492864dc04aa92a8a565744bd212624dd1127e4944acc18b70c35dd152f4b9))
(k 8 19 0x90a862f64d51115a0fa4d42bc3f8a94444b84c8f621c2648d0b61323b84594227a4bcab11130d2b1115244ad3112f18d25e9c95d04994f4bd2112f52c2b6a292b292544ae94b51c5b495a862564444992145420cb694929a54ca794712258ca595122a8697a2224f44ad2f2d225e222a39315444c55d28652c25e4a8af92f2c65089912f524a194b2629c888895a5e9a8578ab4344ac4bc7d2866042bd092b213298a426a80ea254912e2584988672f525))))
(br 108
(br 94
(k 7 14 0x2645694542cab93b11d14312b55c29845ad62564ec8f27c50c419370a19374949c93161ca8a168889fab22763784ec454912b442ca188906ea992624a1bc0ac992be5985693d0c52648e83fa561754ac24c2451f42c4c5630914fd25062a1657c3b0a595712cb395f1574ad6b0a916cb7)
(k 8 21 0x26a2dc1162455f2d64d437a4a16e145151251d411f5ac9a89527c8d1372a20fe5b8651224c82d8adabe4384fc9f09f0de92a76276a98888b714b09953ca98872be4dc4897f0a793e8884896e9288d42c0459328593b2ae2ae3f8c127e13ea182593122254c8596e9293d04896e8a9265685084ac7f1821123381d94631c5d88b14d42c990da25c4a85347f0a78989114950b16e55c992b41422645186d2f65ac1d8832dd5f037957176318a34ec1343e9521522dc810992342b418e4dcad0ac42c3f05095aab89294604aa56af8af9328884c92514c4ac5b54f1464944194b08b4fc8f11d095aa28890b4ec4acb727cc5))
(br 132
(br 106
(k 8 21 0xcf0fe16127253449a7e5bca387f09914b31a2e46356b2529b88f14b26261c4c57b256a795f42c24c5594b27e18c5ac42d4b1fc90a3e11a0d6242234ab1393262ad2b48c12d4755c08d255231562b4c52bc8b803093224453c930ad6b2fe23c53cab2bc11e57aae50cb1895a7e09342c9722e458314ab11f11f52ca49352224849f83ba260ee47ca197b27e26470a8e2262965b8994ac44c8f92b57c44431486a3e6798207f47c9f92b45ca306288945cc684689103792309ca2e18c949311ec908fe568a318a21d1f0598a32342d9351c2a389f831a3e5588f80f256a2e11a5593518abda2243411a559111463b88b8ab122b285fd3f15611eaf9472bcbb)
(br 134
(k 7 13 0x14715e5488d01dcbcaae3e91704c8b11f48aa3e27e15209aab8b71dc499351044fd490b31351132964acb728c5889a92e0ee5d92a0bb08a063234b148c7095e0c621c678208951465ac8b8104a333c3fa3e5946530424c579132922c4ad)
(br 112
(k 4 6 0x5b98229255ca30ad2bc5490b)
(br 98
(k 8 21 0xb1865d472da0fe24a908a32a54b0b71ec58cc705752518216c22d4b27ea38cf2be24ab1af6252564ab030ca918eaca2a2224f52b0679821ec5592b47425c52c5b87b3042842a45092e1525683fa3a9595b2f622227c5ac4e57b126484b131c55a460519212651f1424e46089195f13d51d112ec16e2f60995ec8b31c2585b15d5ac514a9156a18255432ec4fc5da464ac2a41168a982b1a2e011ea592b4949093748c9c9621568886715a28caf0a1152093254548a122e27c2a498a72518928a118245827ca94442c45ac958c32a433c7b1464b8a38ab93926428e28c9924c11127d4712c55cb124663857c9fa2e51c2468fa4a5d82c490a4a146888c115a11e16d470de57a260aea724f49913d28423e9e890a4a5684b8670992c43d8ad44431c5595e16208f26447c9f31c4595209347d6314502795657a962dd0b)
(k 6 13 0xb70dca5221629a4451f4544995a15a5782acad2ec235450ad18e8e88984887f05c51f4acb709527e31d17454918993044746081ecc703789244c9e8c12ec8d2162845b9621722bd35)))))
(br 138
(br 99
(k 8 22 0x85808f22cbd0bd0a12b47d5752f29a4e48885092f17b23c4e49794a09d86b27242cad27e4882b5112845489da5e5ea2e03f9221025291e11114a1d44697a56a4a27a2f42f42f48d10206f234911172a44951312542c444a52b4b909315d172529461591251464f55b25e1ac8989c821c7b11f28649a4a15d44d2f023c7f1524e57b0b627a24a4445088f25eae8c212623ca345c1b84f57b1bd3b008a4dd111264340c223d111268b86f0631f47b142bd8bdb1656ca7825a96918db2944598215a748e1)
(k 8 25 0x6289d8244a547c2848b2b419d2302a4b90c512b57c9d956bd92f062a2e55d234441142988b0de4bca595723c6d82ca2fe9da2e56c3e89da5636d3f0cf52c978205170929170a54fc2949347d3b050a2e5b95b2de55ca580eea5a3e9781f433d1f14a1856327e52d2b28c29420c5ec630f60f63e92e36c5649da2e9186f11f12e2e44984a94212a518ad22c08747c1b8318871bc6d89d8a1a225840f63f8a325e8f83b8508835ec6f0910831421dc7f14629a2e5288b2ecc100de11a6d8c549490a466095e24a1426289d89fa960632941ec29691aae2e45492e2dc24c5ed3b25e5189d9762bd25116608c344c8584fd173a4708bd))
(k 8 20 0x5884c95715e24c2624c9434f444d4506127c42d1131411e8b93f26e28e9791f2260ea5696d0931174bc18447a4a13242d110992a442cad31402692628e25a1656437a4a48ca7a965341e42b4bea725442ba85a229e97a0c5216548554d444d1d1c222e7488b8518ad16227a5089e96114253495a3e23e3b8acaca2bcc504955d2f289a6a47429eab92b15749457a220c544c47cababa2649792329e27a8889fa2e6a98227a2461aa8b83d3043048ba3a08b8a12648891d31c6a95a384bb))))))
(br 145
(br 114
(k 8 17 0x3d8ac96d234478c513b2a52524227aa884ecc31253545da86284544b88a157410292a7227a1eca884089898a12a3145696215a3d8b91aa15a4885e8fe0ad2c5350af17a18ca94941ec2be489aa2ac54986898588971522bc508254b12424982594a125355150de60808d1eca18ad18abd8a90a92ac28a468ad2ec50d15055b56032af62ec8d15d1fc548c555cb48bd85daae8aa76928494a48938f24c4912ba2764b9862ba3142ba9d855c8d06398d6045d95d57c62a8a928235452ba5449ca92b5a222220de444c50fe1149a8928fa30d1d)
(br 132
(br 96
(k 8 19 0x1622dc574a291f252322b282a463897494578fa24a9a85904692e49c5251f176176b482cd572bc11a578775849503b86355c654342649397228409c94249cb71fc254b10930a142c3f98e1271fc9d15223a0dbad246a5621c24c3dad60f663927216126a589d1424b84683589324e2164b86d10b254889392c418ca91425784c83f9421ecbb3142844fc5491a2ec4b8af12b274328874540a6578a5895a7e49c9508d1264784fc631264b824a5791f2343d83fa1a484bb12210b11a5783192e1fc434bb0ca314990b327449cb70a5846a5642caf1761324b8b72e4d501d0d618c8e9271c22429a8a122a434ad)
(k 8 23 0xda4c44c80914549ca5252c234994ac12c6f2be062ac24547926a494869212622a25c84a9225584c823441aae13c8f93f2ad7b0ab26229686a4e2be18c4c93509d1222887914b49c2acc51ac5ac53c938ce484a288f0635ed0b354514224c50ab9aa2b4b94442b4284990994442b4b90ab4e427ea297b0ad1663f84953f0bba7e47c9384c8954a4124ab19c5143f11e5780acaf2441249a89d122349210c517b2b511354bb01dd5722249c578a2956628a11254d48a85691127c4688888a95a5b898a1a54810b15718c5491e9292124e1b44c98a04bad2444af0ce1eca1939254488bb16e2b44e9620bda3e176508772642ed112ae14324a4444f861264468771ec498bd92509707324c4949c8f21843b86d1ecb1125222454b931c4e45b8d50af31408755d252a4e1))
(br 138
(br 97
(k 1 0 0x0)
(br 99
(k 7 20 0x384a593b53c296a7b3e14f49c9c91f26ec997b2ae4fc0655ec5ec930de18cad90b08d52cc113e182548569720628ad1723d8bb5ec858af4446d8e90ad0f6444bd1c2928a1810c2444449c93727e9d8b917abd8568931b4a515118a4f8b31ec2945c976275170b910b04948b91a0ee328f60f6298632962761ec328a913a258af10b284c129442cbd1c23a47d)
(br 159
(k 7 19 0x23e22a4a23c468ab13a6a8ad0a90494495dcaf94a2b452c0c6528ae8f22dc9303eaba0c6928a596e3b8fe08d04b355251c236caf12b1aa2dca112f49c0c6295251021ecbb3042b4106bd82443f86d114358832722b4bb08324c9b94a16e3989f1562762aca913a8b8bd)
(k 8 24 0x14f17b28445d3b15d4440c153c888de06a8de8f88f142bd852b2602448d5ec8698223c5c8e101e4c55d4609aa0a5284ad45cbb06a8bb2844f8e61261cc1110792b44a8c1292a195b2be23cb3af61dc9794f2ec5eaa209515a2ec5ea4e3383051725e1aa3057b29e2f49d0a19764bc2ca3046f2924ec498610faa78bd52c2b49289291f142608bd2965482444343a8c512a0c6529822424bc5e95a2962985154b1854f11e06342c3554b1f453d11272145304b48910a51f5252bc03f1663e91149c9291f0e12ec9b8a925c06310e4697d0862a5251721741dc9d1662b4a789ba3e0f236c24a36c9d89646892a9e1745695e2841ac2947b2b64eca58a10963e80faa2937574a19352922b6a794b25e36d2702944515608a18caf0c10dc21c9d0d547c23462a22928ad2ed57))))
(k 7 20 0xc506aa2614f49d0b2229e86a8da27655c9d05d84f56149cd545c4dc888a789ba2e444ab9aab288584c87d3553523a27a474ab8af2b427a1572651322e4fcc523a21a44c4345a4bc93d179194a51112343a8a12645686d95b53c8b89793b08f2ec22e434a51ec25e4449942c1ec2650b22e53cb109d474c51723842428b93913d42c8688687b4448e97a93821aa795d49cb59571c250c749390275492ca4ed272c250cab96b29e62a6a494c7))))
(br 155
(br 80
(k 8 22 0x2ba06716e9389784ba3e16142d2727eaea2a1114f48e9325ac07f584a697727a5243991f4551711d26a42c50c9791f27242cc511d09d97b3051717219c4e88b06f2f48894f454c711d22e2a431cc508b99e0b65b92b24e116898ab4548896b04e52122e609325186084bd151562c45c8c52d62650b2bc1ecab8b72221464a842c9519e2b4db92607e19c519572862be21c1744693216eae89391333cc113d2a44a5150c118e16eb1895a8a4451710b2869a88895e628264c715e4ac93862a968e850c9c8568b61ccab98e5882bc42c3d9828a9728485b93b22e16e13510b2dca6a124ec3ea8619c27d5709f4e51516221222c9c85526455c9d88d5142dca3139254264c1117274d90889560f6a982ac8b256b5845a8e0a31ed3b394116a992129a1aa2942585b47ca38b70e51ec9796b25652c9485b8d9454849be22a444c3)
(br 70
(br 108
(k 6 16 0x4443793e6055f1261444895a30515132045a2e5753d1be5e93113517a2dc2dc9d0b728c22c88856822d814454316e16eab93e628e5)
(br 114
(k 6 12 0x2ac53c2ad254440c22a45ed27494a89132c652d3b092a768f80a61bd4d2a29d935040a4a3055d29228645a2a12527d47)
(br 111
(k 5 11 0x6aa3e5442ee5651f4bc9492502965acbd5845b8a51d28fa3a1728492b)
(k 8 20 0xa510b314a28bd23a44c22e0c545d7b13b47c9794a2cc2225693e16123e4948882947f2e6a7852a8a608bd49c42c2169798257831c939822dc5ea268a849d1558c44c9288a98eab829255cc103552f304568ab2bc27660a3e2f51552c0c147c5e8b72268aa7e0bd94b47c398092a768f84f0be4bcc1294c70529825688b9aa4ac31d270c144c304af454a3047c53ca53046aa2a2f45791327424a2b4a79170ce2f4444b71468a95211f2b4454c711f09722a8589913533cc111145c2c425c2249f11109a5698e1a44aca30c155c0f62dcc109656c358ab2964ac93860a164984acc12bc2ae638c11115148aa2662816e6288fa7e44cc115e2a45885b9724e84554b0c72b68b92b15e8e85982cc958de0ce3f8832962acab95e0b78c655caf1568985792904a9822ac4fa2651867a7e2161fc4f8a324414542caf13e4580c657a164b844cc523e23e9289f1124e91735509))))
(br 180
(br 50
(k 7 19 0x8493b111111424c523a4545e88888e9112728b83152144c978568a518a4451509949cc707b1352524842c5252b43151d11128c5c88888f92527d151820f627cd50631112a4ab17a7284c89d14a2f49305e88f9822dd271aa4550b13d1ca6f89e85b917276929151ca1321465b98a0b73150b36431ce9)
(br 40
(k 7 18 0x8a84d5151825689098a11f31c8591517a9385e892a4e5788b862a4a0ad0ad155250e2125314488351f49a9490da5149916216e4442a8c5111454bd36418e2164948f982444c529a2e44951d1b28482124fd7b2ca44c8b98227c9c860a3a2e45e9152540b583889519caf42cab91113e28c8ba126a8749151b26f8a1855ca584ba429d93f2524744ed152d6928889452524844451523a61862a9e37ce5)
(br 60
(k 7 17 0x13d24a36c8894f49c8e91731c6a8444a894925251c6293d23a2c4af4244748897a454444df04f8b72ca4f4ad12a524a283a98a16e8a8264ad10b1264a95127a314bd36450c2acc50ad149444c30c351c22a1bd250ad22c6193e728e9)
(k 8 21 0x5e8ad14a15a938859821822c4549212d653cc531c6a81828e8b913d355212d630d130c711544caf016262a3e6389298218a8e89291122a6a8314c115a15e444d549c49d2b0a395e4444f8b716231426a6a9828991742422c152889863549594f24a2c490888a3a13e172568a32222ac62a2a304e512122a444df0a595305ba56af95a45c9d9450ea22247cbd0bd4544ece505196e1aca58c109f17a9d9533142c4494bd42cd91d210b24263893a3a23a08b42c3691d13a18289a4e628939aa057973292858ad22e6a860a8a4f44953516231c31c0c43984ea9e47cc13140733051f18e8ea1224a49cbd0711728a822a6195a09f1c4528618ab2b42b4b14442ac588a31ec494889aa304e51152223a4df0518992dc43851a2e1ac2b622e888e527cbb91654c2dd4b0c517a27cae8e527a4a4a791722a9d8628b71112f50b36429))))
(br 190
(br 50
(k 7 16 0x92915084a4a4845288b97a454c71d23542c68a91d37c5ec5e9ca304494ab85692724263854a2a25449cd517a2be18a494c315728ab59ca23e6fa2211d17a13e6390b47c455171aa3a4628c15944242f4c724e4ac8990b1d222a628629151be5192605b8bd12cd39710de21cc1a9645c29666c165172dc4088b16c3582dd1713254d7b05684196e9293518a85854c4c95f27a568e52c4d9)
(br 60
(k 7 19 0x3148ba4a0a31160c55750b0b296e4f45182eaa6a58c0a429284c8c5514d914a24a364c110b2ca55c898d92222225e8a913a8a8548af2ba15e2c4ad1b25141b26296e1b28a911424156849170c114a2f44e8a323e45d1535445457a3a1b2354df0df2ba25449c6195a18692888ad61524f8c528e728e9)
(k 8 21 0x8a8e2274d907b31c518e91152e4848419821829a83f88b9828e814d42c8b9572a64fc2654b494a49b20d4ad0c10889828485e860a128b8498bba9616e859b210b4948bad61114246c91544cc5044caf23e15e51a124845e9aa1562dc4988897a2b4749be2ae49c9c9432c636cad94b0df22e8a92b22642c950888898c52b4c30bf956a786193e0c344c92ad651c6f9ca0933542166389297a938488c71aa44c44caf1862f51505ba2a2f6628ad17a444a4a2e11731ca910b11110b16e4998213a5c84b9aa10224c42cab2bc4945795229224d1742413215e31c1c4c5222245251622ae6a91d424519510b9454748bd2428f85e8a522a424938ad2566f82d65592517a8892123e1434449f056986574574a30c313e6a8c144ca39ca11117a858b109295a2f45189913a5248a82744cab66293d2dc0912dc858df1462dabe23e42d5309f2962f46b3643d)))
(br 60
(br 200
(k 8 21 0x14f2945689fa2e8a89909285795a36c5ba2aae88fa3a14f4f48b81f515494a49aa0ad1b69398e15d27a21ca515a484a91252c44e8bd01468baba2b4b686923a6095725e2745788aa260c73050b05b18e14631c4e9260f65e8af484c51290a390b4940af5b5254a49092722645cc516e2b48a863a3a44509111049d811b42222dcad584ce85e88596eae84f8a31261065bada17a15a54d652742f44f92a5642f442cb7315250bd27a24c424488a32dc628c1454d919516554c5191127a16e6c8a92562b4939be0c515c618df8f608b445a711f2223798f0949252ac89abe16b4449f11145444454a8e728e9)
(k 8 19 0x1392ba514898db045d252ca5e8b28a598e62a4215a8a88b85ba8a16e4543a86516228c6089d9112be276ae95a25407a5b8a311625c4a8811822b4c5494d905ea2e49d1d09c95e1292b22e9b223e548569624448ea121091094e4b295e28c5e88aa3e45c30521354354979112626f8639d227244428688a4a47430c88a2a222b58898c1574292889be728314568a7888a4a15e5685199f25e8ba2a6088b8c14849e856893a264bc8897a0b74c45693d09f132204498a99292be5e84f89915a5b8a585b95a4e85e85182596e4c8ad3142dc4c50b0c145440aca929b211f4548988b8c14845ea3a1293645485696245418e62a7a4448ea1224a10b494425152bc3052127a23e8b9aa23e2dc558ad2be4bc549272d62226a92b37c2be8e9291570c528c3d86f28622240a761aa4455328e1454456b11d37ce50c73a5b9))
(br 50
(k 8 22 0x1150cf1630cf52d150d249c22e6a95d222908ab92714a29689a766089317a27a4848888994327223e6091145474836ca549444484a3a12557d2711716227c4c91124e568bd31c1634551f17a424889272566f835460a2623a2e255c5598a495111112be8a9ca024a8a939294c73044446a89d26a455090c524c5ea162122228b9312ba09309326445cb72b44a84991716e5e8812b2445250ad454729b209d18a8f88b82dca322642c8b87f1168f9270ad2ae888628d260858858a221d4b293f2ae23e9092703187e3e88aa760b64e8db11726427a8891f2ba5288e8d26383d8629463a4931212225e85c8e928e2225b89912649c958bd37c30c30d3b17a4849289d89d9862ac2f66191624ab58df44444450ca89354ed1539417a9e84984d4ad42c8ba4a4547284e4993142646f95b22e42cb7365a5)
(k 8 19 0x8b8a32268a830449cc531c45d630c755d8106318e5488aaa222aa581828f92b15a44d1507b35454a7e1aa53caf054d17088a7a899824744e87495a2bd2105784a454ac231a9c91547d252625240cf2744a8993053d12516e5888a89d2e4494444d524e55d350b922e8ea120934544e9512165e88894917a182628992120859321323795a2042b4c78da2dc2a4518c145427cc78b71c552cc52b2928a693a6c85c96b1aa1562dc6caee1b2a98ad11149caf92b1d26f8564c311622630d6b1114944454711347430d150a937ce5)))))))
(br 165
(br 80
(k 8 21 0x9d04d513304116354a698a07d3549942d210d52bc548bd23a2ec27a4bc3993b25625c6384f4cf1564ec5ba3e21657855976a791302949093f07d4ecc127a182a4a3e12e49c9ea1619e4ecbb95f2ea55c37a261aa57897976aea2a1350a4a164fc528b706f2ecb3a2a2bd4f18e2f48996b4e433c4745b8992d651d1f15a28e2868e8bda7244c44d5713d57428e55d1f49c4e4304cf2528a98a13951d450c54d42861329c8af3145b8ad29a858b111f21622a13a5196e264b91c284847457d1522c0e224c4e50b0c21fc3c98a4c84998228c45413249846946628610de5b8498fa21628c9508496e4e9b21570ab2d645a267288a98612a1a112a294b90ea5149c93509e94522c49a4e1850c3a8a9391f2f53105597247c9a8952a419c24ca38891274f48b0f20f2a19391494d41e41dc7f12e19d1f131274d50b935647d2f0bd0a39165f4b926a908639652b50b1ca1ca9588f9b23a4df)
(br 70
(br 108
(k 6 15 0x27a04fa5228d431434f4378872b24d4a9abe22a55c8e8df2164fcb70424b724d13009662a120ecb729e9593b)
(br 114
(k 5 12 0x569164c46080e2b5926262a386f1311024f8248c723c2bcc1495130c1474524df)
(k 8 20 0x43418a22d0b14a2b442d1f304a885e9524744bc6380fcc115618218226a4a1bc458304c707933c930d52bd1f022caf18e60a1611631c958af24e42c7717a8a84352f09a88592f16e33c6d8c724cc12ae1dd1510b22a5e92b23aa2822c9309d812d3b15e9291d26a4ac67825a4e42cc1455131130c10cf47c089a769291f3061466788b18e36cc125e498bd4553f0438488d52ad1f1154744bcc128e5149f8db0af9568997610b14723e14f20c598931168585bc6f27e4d55f2566a95e38442c49c8a91d27e4ad490aca924fca696b28e89844d2b10e50c9a85b8cf49d5709289524e09518a57c959462596e0d66786792e35e4fc598fe22c378871691aa85a3e12924c24cb11c2264af80fd0b1bcaf30410e28d1f0ae1bc57976848a28b905e8b924442c61354294711514fc21a6aa120a2922858b0972929351251454342e4d526a97886a561611c492a3a3a4df)))
(br 60
(br 190
(k 7 21 0x8f98a558db0558cf1268f88995e0af47cd516e848454bb48433cc112131c4bcdf1212c425e4ad9b1624549e9312721f44e92115e44cbd02429297a294b598e14a1254c456889242154868928cacd852ace2ce4a8869aa6f815a63a4a5882f52531424a6a8df4242bc5e8609aa8aa1622a748899ca0df54c1942743889f0bd1f42ccad4944248f98a454306af8df1262d96e26211f4c4bd2ca3148492128a45427d2942cd9)
(br 180
(k 7 20 0x23a6c8df29e08e9b25b85ba12af8ab18633c6d95328e1c29d866c712e22b26c8e50b757c628ac8a34546793b28e23a31472a128f824a5251f4746a8c51764fca28c74bc4246fa4e2120c26f8db1aa86921057a123646091d08723e2ee5b8a524e1bc16e6cabe2125589f4943648ead622a9c8c30c139513024aa798251c9796d13a6a8a5129514868295251c25ac3052f28663892892a4e5e860a720e2544928a92426f892a2a132254629b2858e9)
(br 200
(k 8 22 0x44c53c9293b3545690b162384748bd0ad0c5132858db29e4745d8e91c23552105ea269f8858e12863a42b5152a418a8a90b1d21265ea7204bc7d5742769ea9e15e56a2a21a2b2529492422ca9e8a488a9aa2686d10b2b52511507d27a8f96b2262643848a8708991f456a4a434c50ad23e44cb589924a4351d1490708a542c89a4a4749c98e6081255aca92b250d1f0991566a8ae89527a8a90d23a0ab354bb0b72c4568e1424574b68a1a7a3042b415f2f44b04b4a455d2b2dc3153b0258932f45689dafe1dcafa169280b14944b0564545696e18a9d8c1474d901225ea4a59c9795142c86825e2ad250ca54444848a1a0e22597a28d1f27a17a10d2442453d2c25b438a3e4bcd503889d4944490d4c447d211312724fc979592a43645295a11d54c548ad1aa57d2b10b242938e937c37c618629561268a9470d527ce5)
(br 220
(br 109
(k 1 0 0x0)
(br 163
(k 6 14 0xa524215248447cbb049a4e29442c992725acc73142429282a44792f494c3a165ac8e90d2f44c44c50b2561844c5272fe59cdf09f394708e9)
(br 199
(k 7 18 0x125454a288fa424c4494494c50cf3045ba26424a184c50922a51427a548848d5314364b744ca1a522c256c585252ee514455492e29588aa5e05b9b2af85bcb72ea66cb997118624c24d8319e8f93b13f44c24a8fa5e3851d1312420bd57c979812ea25d2515d0df494588c521a8f93b0df23e9e8a915e30449447d5d36453d4502b54f1c229e869824f4b786cabe8a86a8df4250b)
(k 8 19 0xe918a38472a761b255cb896e33c090a264e44b0d64346f92b2dc93aa618e37c49c53cdf2dcb793b42c2ac31d0b04c4b7a165e8e937c4f86f9ca11323e28d151c2364424d50a93947490218613d44d2123e4248a8a7884a4e37cbb86faa68589f0859be55847cdf4744aca9b0622642c6c8e11ca9d8cf1d2498bb91339647ccd94f24e2ca49d0b0749be2426caa612742c6cb061b237d5f2dda114502dcd942ca4a3e4ec3651327e3544f4364629291c292a124344e4292a8a523129890937c44ce55ac31c8a8bb21a16e6f842cdf5ad2f))))
(k 7 17 0x5582acaf0d542c4e4126628b728d1f28623e54a122c421a2b52530e574c1044c9916548443939314b598e384748908a489393b2b25ad13494a18e923a434bd16105ea421aa48a161c45250923a4c4749be2562266352523e474638a91be7285688f844ad616c6f96e11f2dd8305ea3e85847d0b54c2ae9490926259c9091d1be4ac931574ecd9)))))
(br 50
(br 190
(k 7 20 0x49ce524c5ba2650c24c72a5624e394948a91be5e89fa5e24217a12525206d224612a25e9210bd2b531131434485651aa244749be4248a8c142c5d46a95d23a2a437c908a327e928a89764e49e86f939434898434568a913a6f8bb0fa8485ca2a10928cc50ad1be264c70c7216434549392c4484544121494a8a162659b29a6f97a18a454e547c47c9f84951325237ca194f24c3789285ba3e8586284944b23e37cb757c44ca791f21cd9)
(br 180
(k 7 14 0x18e30557061aae7282d98a2dc2e4729268992f09905b304848df42c1be1be4f52142c9f92b23a394bd12923a494424bb17a2a49c844cc50bd4945ba421512e49e85ca426f822cab1261264949f19e30c5b90945444c6192528637ce547c2dc24cad0b73143788712a1269d88aa166c8e9)
(br 200
(k 8 19 0x9f862860a2a30caf95744c4bc3fa162164992b060a7644d270ab2ec1dd0910b24e6f857d5739415a728d52160d54c4929be4ac2a50d2f418a608c711544c4e428d154243049e97218e8e89e96e2ea594df052982484898b2a120fa94816e8a9724aaf21724749c921226425311151be8688482e43f9390a525d0b27a2542450d37c4251304eca330486909454d50d514315227e5ba2a0cf305270c12ec9889e915152534b6a4231c6fa4a182314b111d151242988909523549286fa723149e8c7a7e3268984ca1a2c4bd09f3951f11d27a56418a4988115327eb5b1e23e3782f44b1320b6b28c522a4ac8596e16e12c408e513223ab58950b72b4a9894a7a16e37abe1269d837cb721cd9)
(k 7 17 0x1b645409515a9295714a595150991a4c111f2ec18242d2523a0bb15242d2547c638ae98a1aa3ba421311aa43448a3e6f84e8df22a354930c10a9314938d50ab1465d8a38d537d0911327655c8a9ca1251513946aa2621a85847d210c2434749be384bd012c4e96eab95f1be50c494b591547c24d3b0df42cd9))))
(br 180
(br 40
(k 7 22 0x4341133052125e47c42c42c3056d27a90a4a4748698a18e5688697a2164a8a79352ca4acab9aa21a5d88f88f916494859131868a825e85a4e18e89a8a0c54946194f2564bc5e8898c725e93a7e22a1aa928c74e42ac24a6aa1628e1c249c274c52928694526a18a4ad2514d47449cb591333c524d50c50d52bd0b3045da122a247c474c516e16e31445a2642c495152126c81c44953518a2d647a26474609ca1721324951f1ca2a4544d92423a4df)
(br 30
(k 7 19 0x62862aae8994f2ca24e5d93911518a4a49f93915e2c51f23a12e22d0b0c52a4868bd09785285298a2e44bcbd28a92a1647456885a3e1273042429298a898908db4fc53d3911f18a44c858e1454c705898a13528e4349492b2bcd52860e65b8678af2b45ac579768484a87d12617a2643a87d47c528ad149354749be0e215a23c9f1822f44ed151562c4959ca0932b4a99132164eca287523a2165e89da2a0de72854d6127642c264c1314d9)
(k 8 17 0x1aa4992f2ca4ec8a862838a2a8f86091f2928e828e898ab13253d2123e5789286ab325b50b21a2f417a858928628ab94a60870a4228c568db49c8e83050b15a4751f09909309914a938873045c8ad0994e4b5a2610b2945e8db1c28a98e1022c4708a48898e151c8f828cd510b494b719e09d28c5798a2c424e5ba3a6089289298a4349a9151aa5685597684855c54a4a454478c128635424d2b3941212e48696542ca48d51ca3a4df0c10928c11c4a888726aaf889aa64ec2f41263f95a5b825cad2c413e5e8b1184d9)))
(br 190
(br 40
(k 8 19 0x44c8582bc4e9823543ba2a2265e82c44389931ca923e2265d88a8899153048e8bb09526461a421252ae47c5798a23e5485b9623845c9390c15342e4a681c4af18a8588910b47cd50c54742264e8af0af3547d11f4350905e922132448ad1520b94942544395213a5b85c9561225689342c2f52109d424ab86aa56474749be2262269389298a2a4a79153944546284947106b31423d0b27c28c5704fa163784550b21c37d530858c54948e9130bd4fc909152ae4986f80e6568bd494544c522a2590b2dcd9)
(k 8 20 0xb281cc5986a95eb98a30935951511555c26a6a889a2a4bc629651dcc09821568f94917a2a410b275251b648460890a8a47486860847a5e28c74a2a17a2168a94f4e4c700fc4c95e10b2bc4b9726a8e11620af42c355132b424e2744c93f304959133142bca90af17b2ae6294d1473548691d22a2dd1f0ab2ed0902551f0ee8582a5312c2484b393f2a24aca697a2942545c9aa474749be0fa2422f41c49a93e4f4ad05693e4a8858b73145884993f0df47c598a30464c9b22c254460861a2a2c4e5))
(k 8 21 0x1522164a86a95e2245c8ad10b23e3549a8b753c6183897a0a798a494569a51321b4c11aa635270494c115a3845c8db454548bd2440934540a627e5ba2a1bc45a3e42cb58993045798d2745d85b88f8ad4fc479131762f4518c318e04c982938b71d25ad0d5441352ca9290b31416e22cc12a42748a98e2265691d1d2384152899532864bc8597a10b05196e899822b45e9aa90842c49515304568b11764ac8996b1d22f461a7223e4f44f56b13a5645b9350b72b24d460a261822bd0b0679822ec4950b35442cb29292b28a847c24a8f96e608609aa2544d4b11c223e54a1a0cf3049ca3a8484a860d0b1392f4ab93f10b424d50d54bc9a898a422ca9285ca4e26a54886a562b48e8e937c50c8a94d0c547427c182b5a167141155903995a454b709913e276908b59532dc2dcc12be2b28598a929b20c307124c5589291e8992b29e50c938d523e23e30d1512b37ce5)))))))
(br 80
(br 175
(br 138
(k 8 22 0xb90b70ad0c1294518d51092dd2945d432ae4ec2ec638df4bc4ed3524e0a1a525244e9112728492f15a37c4b8c317249c16e519272f68b86f97d14a4445791724e0d937c4452723c49d4d2b215a3d93b25e858a78df24e2e4a4a6a95833d391392acbd8b904b982474a68af17616e6c8b1a2e9595d14f4bc2f6a79630ab50d350ae92f2723ea7630d1f0b722e2f4b981b88b8a22dd5b2c630c67863a162f64ac27e37c97ab61565d8a242c2f68594f27e3948f8d96f44246190b58c4bc47d2b5bc3b03b1869d87293e10b354638df08b982568a905696e1f4d90ad2f4728e113422e6084797637c07b294c142c728d91c22f4950d512f19e42c29517304618889be23e5188f96e5ca7a1455842dc3050955c2164acc15349d8c325e89851860a2e2bce9)
(k 8 22 0x23e0992229398e36410b31d271432ea6c95a29445c31cbd96f2c616d4ad272ba55c8882dc888b093916e445494f42685b53d50cae87147c9882c69ca62a29354245bc18e9e9114250b09e8bb24e8895d0bb4d513139023cad12c9f18228c47418c9922645cb702dc4b4ac459172349d90b364c504f52b084a8652495a5257488895a724bc2e4618a906522c4ea6214a568d942c9a8e937c095a7227251d7b1271394c5110b96044e49ead25bc5f44e52b58c4f55d12727aa292908b27a4ad2f08b256a19be3050b23e44c8b9aa2262862ac2ac6fa6288845a3a53ce5))
(k 1 0 0x0))
(br 180
(br 60
(k 7 20 0x45828e579aa445090bb47c9c88aa2e0b714a8a8d521a444455172b4548b11c22f46081166291715a14a6091121236d272860c542c444bd1b65ad0d23a10b1eca790923a8f8e131c2221c44a97a0de2525b8b5a2254c9d888a3a5685698a6c82924f50b2524fd511491843886ca4a2b4df088a3e4749e892a2a54c9f94713f0a927d130d52225594f1be23e619caaf8e9)
(br 139
(k 6 17 0x18724e22a5c8b11c2638a315244474834982182848a88c11623a49c91d17a8f823c22c992f423c0de92ad6444ad0ad2dcd9048a2207749d0927e1a45e9aaaf921)
(br 147
(k 7 21 0x8598a354579822ac618b74249d8bd1762a408f29221a2f49924a24a88a160deb184f57b2c2a388a92f17a5e48eab614aa982f5252222b45191d4eca78db31c15e36e978db29e8a8691824ec8e9112ec09e94d21a9292910d5744594f23a2b4c11862e47b16e2f51f0bb24a444ad8558a493f3551328e2264444447723e608b189fa26678c30559aa15e62a1622263a121591c4888d537c15a2652b21654c4a93b3655f)
(br 144
(k 1 1 0x157)
(br 50
(k 7 20 0x494bb094a3e2eca185ca4a4d5090bb4ec4255128a28e8993f2720b1222928770ab87d27d1f18b13d44ca391653c29a8f93b2864e48e986728495574bc394bd1be17a4ac37d1123e8585685e8959512b4b712a162858c53655f)
(br 151
(k 5 11 0x10b31ca78389beaf842cdf54458d45092a2a47d571821be9c93f)
(br 142
(k 5 13 0x23e226226929ca4ac848a889da22204468c11621165e88f8de54c5b9b2af8df)
(br 175
(br 40
(k 7 18 0x1112764543040ab16c57a4a729111b2898df11127e9c82bd252268586a9152720a893e53c9d8bd314569b21594253f21a42c132378ab28e4d45b9111d26fa5615715e9e8e915a2f4a69112524ec638564c74949c93510b0c52dc569b218613e4ed2529e304e50c14351f)
(k 8 20 0x28e24a17b44d151b21b288a7637c8685ed2521a394395351be2f53f27228e8585d8c10589654243793b2261468a9b2226a393921a22a8585e8d90b0a92594b91d26fa560c122a8484c89e9821d45498a4d49c8928ad3642e4a51d21b25e854871081444a894f2a6304528b111330ce50c74351f01aa28c889ca9d8c12a651d1308aa7627cd913b24a31c5e943157364a393f4a46f89491322a53ca3a12152868889254e414353d252268582bc89a124e418aab89aa122ae8991517a6c8494d942c2ec9aa8e1723a4df4ac18e8a8d909e9822166c9352221028a98a16e528e905b9b25e8b593b2a244c608b114a54ca791518672860a1a8f85226a28e27a1829292b0aa2b42bc951b22e51f063a4a859351293550913b0b92ec898959b24a442492812e568b915e84a562568993b55c85a2a5144953f02f2ab9452da9d88b44ca99672b651ca194922a15d27c94a3e53ce505c85ca123a52b37c8d))
(k 1 1 0x129)))))))))
(br 50
(br 175
(br 190
(k 7 18 0x2128988997631455c42422a8b94725e55cd50d52b428c991625d8e947c21221692a3e4bca293f22a6382a28994316254c5da3e72845c18c45a1644d272f40928614c44c52924e0e213a989295c50b2f4b289137c15a3150928a28c31c6aa2a1564c4df11f55c8986289f395111170914944948711a2042ec18c8b10e4c82b50b2c4d9)
(br 210
(k 7 17 0x9788a93931c12531d0922a0b94245ecd50b1304979762c622c18a4f8bb19e2c6558a6a4e8496f18e51a3e1432ec49cc70b744c34aae13527250ca9a3e1574948a83d9869d88fa4e474e509d216394bd10b37c01825895a93a160e2628a531c518639574544eca98ab93b44ce5086a4e4bc5e92b14644cab93224e42517044a624349e87137d1104ca2e2f423c6f8de24a4449d95922a858859113142864e52b1be45cb591f2dcd9)
(br 200
(k 8 20 0x10b31c8b89d85ecc113e3148b88b31d1f0bd8ab47c4597618209c95123a528c51ec16e33cc14551f14f09d93942c8b98e1e444cb94445449e94d3544ecbb49c51ca192b226cf84f492892a3e31d151154e4a896b13230d57024a899274553b4fc49c8f8519432226293510d59413ea193f2564d463aae2ae4d4609721766aa1207b1434451f2a62ecad93f24e2ace50889ca4e4bd05ea562ba3895126a2dcb992f0d549cb293f1d2244ab9be2221394f56b27e2045e88b8b5a4a5888591d22a9d88b88e9151be9596b2dcd9)
(k 8 22 0x6a4849810294e48e8e522a052a28d0aba444a899d30a0bfa72474948b10df1b2888728d956cd48e14f428c6fa1a2c822a60a1a3846c8e517a4746288221a37c848d90295147291523a4456d0df22a424728bd1b2624115434c12ba209111c2928c48e11be3548892918a1be8e8b89b23943949c872ae24242dc9cad629488a8a5447105e9be4ec8f8d91ca0e28e88492a4488b91121218a728df1c2988e9055d1f14623e4aca2935424454b690d4449f98211149c9a9312a245c42c5ed1547c2d6a195b11542c70a1221a45c84a8a2763493f31c44c2126a8c712f314898ab9828f9762f42221563d96b44ca181464593e8f9ca17a4949e8889723a4df0bd16e6c82125751130423e60aae11f4541dca690922e93884849d45212608319168888aa7e55cc7084860a2a5449795747cbb17a22222628d3b28613e8f9ca0b94f4868e937c2868b84ea7642cd97348d))))
(k 2 2 0x45c30509))
(br 175
(br 70
(br 190
(k 7 18 0x2ba3844451723e11355c14f42c45957304708db156578979131b65d86aa3e8a88a892a2645d3f05589128a6a86a8ee18a51511125172638a91c213f524a7888a2e22645c859631a4c10a913a28c9493512e47c24a4f98eab8558e110d2f653c859aa51caf4240f29288a93a4fc2a8c52f42b445c4598a2dc4a90b3644346a8958d552442d430bd494749be09127e53c8a957494a994323e51ce5)
(br 210
(k 8 19 0x6391749c2c41dd1547c5443c88b88b22a264c144412515622c52a3e24e888e1454bb045a2e44d3f0e10a29aa4d4528db4544c95e05d89152452581304a297b12728c18a3048aa3e638519520911dca2ae628a50c1463052b49c8584550b24e63a2227e2562ac45a1647caf4240bb28c28c579aa31c2b4e14245c86d12526a16e9388b9461b4ba951304748388578ad4949e8e90ea294910c12a4ab8d21175644551113a5e849c6a8e942c3a46a92255c1228583ca225e87137c44c2ad2523e15716f574639631474fd250de49d3b1be728a491704584595a4f88f176a18958de21c5889393254c5753b2163040e66296e37cd9)
(br 200
(k 8 20 0x86a3e2ba1111ed2527a222baa1645c9a8265631c244c95847c858af51c8b98218a5b81468f8bb495430af2b449d1d0ab98a888578bb3542bd3542416144c8ba1255cba93b17a9f84d484a1aa881fc47cc51222a45c8ad05c8c51fd111c25d86a8db1d242c628e12bc2bc5d85da3e23e45847c5daae4ec4909122ecf91103ba2642c8b93b22247c7f09393b47c9a82691155c9faf660847c8b976384748da0494c10fc5650947c30484a2245c459462f42868f8c98bb1d25ed2522e2b25e888a12384c7454286444c511125647c60a2a54c2ba4a49f4ec858b736411552486853cb924e2953d15a50c6c8bd42c8e93524a2dc749be0ab494b586f1be53ca1888a3e51ce5)
(br 230
(k 8 21 0x15e544454a51430a52229395764c4ec9d0e15144542aaf61c23c8455174fc47c4b98d1221151494bd9323e4d447ca7a766384557b55c0fe2444b957455510c9a4e55c3268595ea28ab8af13d2924bca791710b47c4bc62aa255cc7049cc742d456ac1dc638e14fcc10888ad86931d1712b47c898af1cc264454ad11f22a5ac47c5328660863aae4fc8b0524c747c9f8af0d25181128b88b889354ae94f049d254ec5591747c0ee286889564bc608db22c70a2a5d81fcbb060a4e3493f0bb27e3b8a9085a3e6383f9271173542dcc110b28a4d48b98e88889889982ab847ca311355c1983f09611e2ac6308f51c3795e84828e5e95915629429e958a9112434529274444ac88888a5e14a949aa3a50b37c2ac2b5271be53cb5889aa612544428c9f4eca191504ea768f9ca09a93b45450d1d14347c9f12b1bc265172162c42b48a9612f409f444c51be9e8b69492dcd9)
(k 8 22 0x2162448885784f8ad1762dc9a85d93a28c4d4af3148e90d11723e42cd50bb385090639720c65e8e92a42223d89389142449c9293b2a24bc9aa3e12544444509226a28a4a562bc749821431435d49892b29a1824f45ca266549aa12212a88609353544254517a2ed570a4917424ab93b17a9f84ad270c742cab8378ad212244518b717b17b4ed111d209a2cc2ed2b22e22cc10c131d1f27e0929aa45c70976152478b71d210d25c3795d12f2ec849170975bc4353f0a922cc10e131c7710922624e4bd0b0d52ac6d8e12bc24e8889d2b65ea2a086a4e50c9e8e942c1c52526a4749f853d1117a979be13b27cab8518a50fe18b2d6ab93e2451312549c5744fd252ac6f9ca0ad095896628888d64f85d8ae15a27a8b8de21ca98b10872d69d90b0a32dcd9)))))
(br 60
(br 190
(k 7 17 0x1229289288b314868a542c6185e8a915a1dc51a2e93847d253544951304c95e0bb14627a958c747cad863a1644c5b98a445090db07715e8a852a2e6082ac9522a4a4a193124a25c2ac9113a2a45681c53121a2546a8ad294df1d206f97a9391123e7288b8c51532222c2859512f48984c8ad47c27d3f23a14693849d0b2c412c319432dcd9)
(br 210
(k 8 21 0x8f85289c91711724a2f6ac97a3168e885a221326088587d14a8f8db31c6a8c349c1aa2ac2ac1fd1747c3548b1b68a8992d6574bb028cbb47c2ec4451728a2543e92521a6a8c704c95e8588f96215e54a1228e11224e86a9250c5693d24a4c4df02ed2515e848c123a2f5131c23a413e49ca195b1769288b0a92225589391523a50c8f98615747d6b1be7284548e851a5247c93a2e4ac45d490994ec24a4ec958e24f43588ba164f82584452716ca891723e256a197b2a624ab59452dcd9)
(br 200
(k 8 23 0x28c2ac848a89392da1344549d27a6a88f9522b4bb1623847480b69f8bb4ec4ac5d88b47c5652733e608568d51a422e2f660a2a2c474a220773044951f1d23846184a8b113a2b489a12ab8132849aa2b4588c125e36c748848d51826295e23e13212542c1bca523a628db49c9f82cac1a92445171c23a4c717a18a0252f44a83f90b24e0c65b95a16e62a4a09e93e28c6091744416cb7454d905289512b24e9e86a9274344ad3115249454cad1b28589e93130c4acb71d26f84554327e49c55855aa651ce5)
(k 8 20 0x11123e21622a2944c98222c488d549c31e1dc4fc5b0d26094613951c8897a17a4e84555728a4ec5893d2222f4a90608bd42c559132bc444608a191d25e3151f11555c47c3553d25247498aa22c6a293f02b4c1117355151329c860a262c4bb012d1f0cf28c1568f97618e3798a1aa5788116e12a88a1217a10e5691507127c4450b10b31412c2745b2f65acb736414a2724f51112f2f45691528e0a4a1a5ea4e2c2948caa6214a928a91b2859be15e7086a8294d530c49cab093956888388519524f8df39428ce9))))
(br 190
(br 30
(k 8 20 0x35442ca51b62acaf2ca50c49d1f0bb5ec5e842c5ea4a4d48891d1b62728a9430ae847a2a5ea2e1528f98e18a304b188f95ea884f5132a22a49c8928c71528faae21618e44527088a2a8b91351444c2268a98245c454bd4fc44c5b8c10b942c27a5785b92547c4951328a13d44517314315151454d44ad1d11f15e868579c2055a4e4889723e1764448f89f5eca287f2ae1394acab93128a4fc9a94723e579aa848354af2ae1dc8889385152924a9895122a2448882e454889122859112ce9593f2f4df11113e14d2245c8b10d530d131827285690b10221ca9885a2e1be5acbd0b62dc5149a8e518a28c4a91510221c45c8597a27d5b1322ecd9)
(k 8 19 0x5783041dcc506a9565791149cb1a12095b868492f062a7a5251f34aab82922bd134253f1092221152ac6d92f11545cd512a2b4bb0859823a4708b115a47c5da722f423e8a8a284948f454bd11722a8484e8c147434a62a1a1825688492e6382bc4c46746f2b2558928952a4568319a50d21dcc31d28589737c37c4d49f11330ca18458c347ce5125047d352b48b0bd42c4fc5250b3145d821d2523a5149a93d2c45b9b20910c51dc5790b4245483b9761aa2ed1f0c11152ec2552721a2b51111723e638bd0b9256286164889152ee5e93f37c216445253644948f88a93e51ce561c3045184e97622a578314c11f422a2dcc51c29390d2721111225191f24e2cc5588911f274424af35413a8498e1112a4bd15a060a4a424a7887162ad88b0bd42cd90e125415a17a488d9152859470bd1ec2ac870d530c5b8e937c4442ad133945b))
(k 8 22 0x2f42f4ad1c249c4e844428c7715e9389ab3e10d22a36c8893549c5698e11149ccc9352a25ac4cade23e5bd8d1171aa5ac56a721134555711322e9f98211545c3551f13a22e9f9392265d88a82ed130c11768f91d21662844cc11574ad0d11d26a5c8549c20a310d2dc9a98223e4e91135442c708d513251caf42452449cc50c795a6045e85b98a4446085acad16e58a4a13949443915474d9027a4c4a6b1e4752b2b2494af17a1aaa98b726a53c889430989729395727e364df055822d1f26a44d6b27c454c30ab37ce5))))
(k 6 19 0x55c49d252ca3544a9450b62dc2564694649a8e4fc678519272a43c8af12542c49422e13f45c7921255cc1314548bd028982bea420ab424bb))))))))))))
(br 140
(br 114
(br 94
(br 85
(k 7 17 0x1d44288992d0854dc8915215329c9b949157494a2a660b233a221a44943d8a950423d2101a8fa23c49442a2210a6192212206f245ab14e0fc6195d2c25c845821c4d23ca10a108b0929392115e24449d251612a419c4cc8f4444844597606b2448890a838378a5ada0deac8949510e4928a72221110deb595f4dc57c57d6349c8389b92f3365dc8e82ba220de4455f08f505330a125e4752b0b930cdf)
(br 60
(k 8 22 0x59851d370a188f1bc8b12611158c8f9071374cc26e9993f20e3589993744d6b06f07c37c3316b1164cc0fb164f812c2cd2502b1ac9f28614722cdf07323c27c9318211e24cc752c9583045392614e88aa611e1bcbb06fa961be0df0fa388a95ac27ab59324f86301c56b1be22a5087d27c8b2a62c62be599531ec27c4cc9291613e3db1616c26e37c7b4ac27c3d92b21c22c8f06b14114a4592531c23aae84eabe5cc9581592b0fc2d93329c0b63d8ae8de0dea092b0368deb589288752cbb4bc12c5ec528f616c95848499152294bb12524c31c49483911182244528f621c3f8a59262a41ac3d93ea084e8a60d63e821c990c61f44987f07d27cb309f12552c63a669182cc4b0d624490852c9314e0be5998214e2947b09f22c5049084e91f152389be0c1214bb09f0a910a2aa8f9272245d8df444c3)
(k 8 19 0x26c4954b2642642a24c90727c6fa8e04e27c3684ead63782a2a593e448930b30fa0359135bc8a8e22149f0df164910b31ec24c24c538bb44553037c478855ac548d60ecaf82cc6b2a20d6a0a961222d8538f613e8883887b13e29c549370991946285b0de45828871143166888a92ed2f07b05987f0e63e92621c2bc4393660852c27d111252149106715e15e3f88513a2665a471129244990990fa5482bc2cc932663e8928af2ec2ec6507d264549829184f87b1ad09f1ed11037916478671112642e649aa625610ea398228e52c9985b25629c5d89337c29623c889162cc27cdf0761ec13722c998991be4f8a913ab5858d5d29c1c45aca7063ad2ae8df2ec37d2b4bc5044c85da226741ec264839364ac5d9133042fe23c9b13299a46508c3)))
(br 96
(k 8 21 0x12f2564395307d25e65494897a7a49847843ada0fa3193d15e4a523051b0607d60c630ab8fa948a39231411768390e0f62824d8a3176af80de638fa97aba12b4bc5d94e10e2464d92b4cc37c12ea39430a38fa37c478350de1646b09620c584a124c12ea392510631c538b326e3d95f06f2ec0ab96654d6323a4ac6388f1ec2cd4b15e2be5d89585d8f231c6f06f24c54ca59069789b0c711e294b591324a1ac5482447b25c1ec8f9661425783597224a2344b91d4ac20c928b92260ce8e9212ed232644fc8f8910fe4946f96b0a71ec1f49b0df4442445d89707d2643d82ed3f0fe538529364183d84197626c20d111942be5284ba960c64d8870a51d44c83888f8b237cb311f10a3281263f93652ca91212ec7930c2529e97911a2d6b688395129251451499a862669f89aa7a4a428457a6eae8c79151454444288327a24d2507f30cdb)
(br 98
(k 8 15 0x1890a28425c4bc2e4850d224650841a225d84193612f21ca305190e5484189b0f62748e86f11a2849f26422c5189b2bc5e4b59232665042264faae11d524908369429781f4998999494d42589f4bca306104c89e8872148113eab92149410a8989f59413327c91afa49ca996f0651162a24fa3a23a2784dd6b24e4cd2f4441252349e820434a4a4e851a3a1f48517d0fa28c54a22504af1331252922342698f242978bc92124a24aab8a089930aa4a4644c0a48993f2a6838445352561521152527e4bc49436b1e08aa484d5ac8f2ac0fe8883c95d13a4f4a1aae47cc3)
(br 92
(k 8 17 0xaa4c80da4ca7a454ae84ca3a4b4ab19b1b627a55a822ba28c7107f10a0ee4743e8851764189f03e86d242214972bc27ca31b60fa0aa55cae9812641f4a306f24c8e88ea925584853325696a4a23a2d25744f51d2649689ea821323889d28423e25ca324aa182644b83790e458930a328e4bca508b0ac1d92308b16c09648c9f20c09728620c632644597608554c54d3f0429164ccae96124a9788e92f0fa4c83792f13f5ac9694157c266495212bc4f8a99465589792527a4b4db41c22c13e4084fab25dd4b2d64ac15e3789994b564a48244a893d0969792b26230c5f55f06f474851570fa40847485194ab13d14927a559422960a113a4586b27c5d8c351cdf)
(k 8 17 0x4f44448301927421422d111f4445430afada1f4419be24a37cbb07922422c9730c222b289325a6d86d91a0b305747947c4f98625a47444976176418a392313e4687d44429c544a088b06f2224c9769785d8419320f220d4103c8e2599330de1f50711e5286f8ab88d04b37c52976152b284f85289a912514bb444444911572221866f9321122943b93a2cca48932ac24631c9485d11e2645194a36c4984c8a92ac4895e2222d248c6d97621c444a29561f4478a90388a72946d8ab13e5981324bca52ec599130de1f49985295e5250714637ca1)))))
(br 111
(br 116
(k 1 0 0x0)
(br 143
(br 106
(k 8 21 0x17204b972172a581663c98f2864fd592f4564a32ad6b13d28e20c3187b2ec1565c89b966bb84fc0ee3d92e1b4548631110a9564ab2e44e81fcb91522848d0870a12ac9f89d3443c85d8a91322843b87f10e5e89b04dc7b15c1f97709e8f2c79660ae5dcaf1112620b31ac0d9a21744392114649a7611211a2bc2ac99142174399721dc4e8d108728c4d84392b1110de2229595611a318438ee5d84684e9562ec5c8a91460e65096607d2cc468a115226c558830c628c934bc11a358bb0f625e4d9b7035a5e1854dcba89d2daa589b0a125ea49661465cc408bd29a9f85b44b0e616c3da8e1914fc3b89b26ebb8ac8bd10e15697a66152318534224b92a25252f28e4852b2dc2ca152948c887d564152ac8ba1cc7904f0ee284888633464384b97205f2cc54854972262172508ee20c1cd3f4f420c25c3ca8e5dc5dd91484c3)
(br 104
(k 7 14 0x24cb2955214438af0ea08aa6e9797a2b217a978e21375948a9552922bc52cbd2ac31c28cab5fc28c5ea8e26e12b5242f43da6e292aa90a2928a96e14b2a218425e51a2a0d62a9471f44286d53d05510ab292f2ea4c89d12f2f4b9)
(br 94
(k 8 19 0xa915612b2aca3b0a0e24681c51d11d554948aaa763c83c8ba0f24ec7515516e4ec8714748417244838824d632962a48304c4894445c844872434ab0a9156bc89d2142148891a1722a83c8831d458ca14bc13420cab055891262444a48548bc88b2ad850b1a22499121d4850a9275590584ab11d28e49c9d8f22842adc505cb2250ca3b420f22e98f16e0e24392152c4ed7716b60c5845e58521a1223a95513b485595942dc619510914ec20c286a8b222a29ba5e584156488c316e2cd2112f28515)
(k 8 20 0x2248d14614627e4188d10e428548938d616515c3798f2ee1469e84090e48428c4396e1a32252f21469c359210812ca518aa09f9121a12243934e4288889e95e22c96aca121554551b42d6bd8890894bc8d2ac474bb888a76ba8b293a16e2ee296b5890b36aa87b16b6542d6545654ec5bcb28a1946484ab05b90a10ea38959554ec296558a31547d0a891219c2e84492b58c224af13b296d3a5e097ade888b75d42149d264306a59a7156156238328328d610e20c4448b07d54421d5912b276908508ba1429690ab284293a5d4c302046b13b28c438b596e5584391a13a2842852109f95622c598d661855c5445b4894acd69562843989d4bd15))))
(br 106
(k 7 20 0xab019c9d2acbd10604b4ab28651c51c9f08d4ccbd564348a10fa3c8559521565782a45ea4e61815230ada5253d14b2ec184b9025d3b2e44589b0b92765084f9a252c2e4ab14b04193e60c4988b51c4b498ab25e84684b1565d90e18613151c998ab2e521)
(k 8 22 0x21c16330d3b04ba764384f106428af040a76518af8a1ab2166a5842a765acab043956368618a12742b25dc854842648d06914b2764f4518ca11a2a92127c2ac45825a2454b2764f8c30f62ed470a48f2296aa85d35a514928de2dec785dafa25a4eca392628e1654ecaf827d7f51d4b1474946b028e989252662ac9f52d9f03c8b29415ad4b6442ac3c85d14257c4396b60c2142fea09851e4164b2a4a2c61562cc9fa9617f1d4792444c4b956452d212f40ab1c44793a26424c3b96619c3688b0fe13a4188512e2ec638565251592ac10a4949d8930915649f13b2bc24cac956147595672f4638f211620c5096714b2cc578b91742f47b030620d4b2f452d3b12e4f8a10992ec13e9d86f2ac4990e15e2ac214ac9025f44c85da8e24ca334430ca381422e93e10e618831562862529d92628e9097a204a9))))
(br 99
(br 138
(k 8 19 0x11f4ec9b9272ee10b242242a593f266ab8aca462469e8db0a51a22f47091e04890a11e234712de1bcbd0b92826284e8973451312329634441a6e13f4ec9b94649d250c51132a42f45384984cd132f422ca72842844f92312636ca592720c8f23e276294a308d08328cb90a114a68a5e0fe2341069289f89b15e3e87b14e9191f053b120fab9a7610e378509230418fac18c191a126928a70de9782be2f52f12f21c2f51348c55c25c55c998ba495134ec55c2e86b0b6a524ed2f12e25e0a155c62ade4389797a12f2842342342b90e2d8ca10e1ac4babe8584bc4bca124a25d0b26637813691a5e9389794b1422ba5b49d95f2c222c9793321c22cbd47ca50a71a22e48f81dc3997a5085385393a08b174a11f447d0d113294294650de09344c5fc9194a21caf93324e43448443a3e4b821c8f42cc31c236cc109d25e09d24ca926630ce9)
(br 144
(br 98
(k 7 19 0x8f93505484f54d286a0932132c69232f24cc132a294329a28e8f889a1645d5d13f28a4e85c92310644d353047084993e02c50b265130a2a164f4b914d45c15e2ed132aa4d52341c2e422c1e54b13e2ed132f427627e1bc9905489d1e4bd44c9b9270f62ca8383c8bd0de11e26c930b12a65dcb182ea7e41a2e12e0f2548b942c1461469d91720c4b93e2ae20e42cbd1c21464f95e9289a8a10a590b0f24caba0de42c8397a5352f)
(k 8 19 0xa68a6a0e06542ca68a5a0eb285890755451c83a5e20ea18aa9450ca22ce900caaaa265b49b94332a3a4554a711307d24683883afe50c42ca726e2ba74a8a3c8548a39823a4122aa83ea0e3a49d93117642854d0710763c48ce927ea28a9923024caf1f4c11d22a9062e420e20eb29232862a8a593b2e2328e917650a7a02522e504a38ae89a14e08f13e41d4b04f42c7d05791e29c4c89321452c498ca588a388b89da8e41cb161c9b8378a70a723c29cbb08503d10a4793e2bda11813a4790574ab96551cb496d09328e27c54b1e26e126858bb29c58ca09532ca1bd7d1e45ca7a5e42661944c8e24e8c589b93e2bc0b113e4289b13224454b1e2bc1f42509f2757917713e18249c57a8e41c9b89d92745d7f0b109d2768994b17641d3f09f276565330a593341c66d174bc44c8b8e115322e22e4993b14b51c7d14515d1f44e89a2667488393b2e53d20d25))
(br 98
(k 7 14 0xe11628b841cb12264982a87927e9184ec9914a41ca284785ca0e3d85e8288f69282e49912525e5e92607b294418a11c25193a2261069282c48345c4b8a12a448c0fe4586f11e26d1703c9324942648b91625e4f53b04b13722ca30a093220c9b08f44c359260379268b89915d47c7b0991171269d89711f5740b23da4a0ac44c92a964cc35962384c1)
(br 94
(br 146
(k 7 15 0x13b20ebd962152748afa8e4bc45c730bda8a898e1234b280e24e84e96244470aba0af96252c504e92749f93d51441d6304e90a2a4af09d9620ba97897a2e162749372a6342a58e14b416223c9987f30ca994713f45c41d2f14b44cc120c1c42ec51c7b2c43024b5172d2b2828e61a2641c5287f15e4ecafa9628e97844cc34cc748428c10c14b49b89d12225ab8858971574a08e14f479)
(k 8 20 0x2523c9070c10fa38441c9925e9e88f08b9128883c86095d25e2e9131c248c449420c14f4839110bb0f24dc5e4470b61bc468988ca6345c820d2f0833a4889074b42469e9521591cca381ac9b14b1e45da5a27a56452d535ec7088912f48d5d10718229622551226a6b0a4280e96148522e968e11420b12144e8e911a28494982182a8a3a052917305851112c4a6852a5e14a4b507052858a2210a97b0ada99543412d30c9193a4ec21410a418d6083ac69e93716d52c4b55714b5847912d17f5a4a8a1a0850f29e95121a10a50c83a5a58982b288882fecda2ea194d13254cab860a460afa7a91832a9eabe4fc3da762764995341c54c08f444b12864f52329ac184f4bc8992ba50ca093341ca9ace24663caf8c352c10a588429821e454820ca74b4e910744d45))
(k 8 18 0x1724749182c5074b4972a22a43c81f56508b8f247c689330792669188bb4a8e863cb687b1292849ba3aae89283ca0e9681f8ca06b52c9288f9462c447491a8a20e969131b64b852c4b91322e92937142174918b1943296969794f4c104ba7657c9791709e98228c9784c9720ca13f2e45d90a083194d12c405898283a762bc3ca4a12625a589d218220e1f9171a252a3a4e88b88b98224c26c7b15f1175ecb911744c0da23c4bc459250d61724e8b113d4dcc10d128c48c7929426614e9288b2e4854741bc6893210a7491a14e44420e4694a0af234598a714b20e59c4f52307914b4b48ba5e22e5194a6083598612f41c4b42745292341c2152f4ec12e4295d07b194b189194a18635897a6608d12c61a966084289d2ecb10c3099a7646952868e1)))))
(br 150
(br 142
(k 1 0 0x0)
(br 96
(k 8 20 0x24e5747093527621c9992f0e126a2dc2352f24e868851864fc9b8d517a29430c2dd6314616e5acd197b2924fc9589e8d3a964fc5341e54b176b598617a15752c8b25667ab22b23a53514d34405baae5e97b1462e55919e3a4438a5abe594c0a660fa21a2ba52886ad64598f05191a2746a9663452f47c52c0f2525591c319e19eb68d11c24ed4b09db1a27657870a969eaae15e14a48831eab95e2d8458e697a1603f94241c70965564748b687d1c456426c22c7d142aa8aeada32838449aca1362aa52c9b953595592142966192b26e20e8ba8a2ea10685820d170af42cb92660b922eb1a0e11f51c51d3325e2ae8597f14eac9aa1760b929cac9aa1f44fcc32663853b48406b2349782a4754850b20e45c36833d4727e50c41d2f26e4ac9d80e24995e858a38de2fe4fcb787945c8a97a2b20e2168970fa2445c84ba2a2349d063c458c795e85aae4bc5d8a32664fc9594a49d25)
(k 4 12 0x17a5645ca3e30caf861a4e1a24bcd51b64ec47925)))
(br 96
(br 142
(k 1 0 0x0)
(br 138
(br 143
(br 65
(k 8 15 0x13612e4389324e28c3a53b0bd0a313a4086f33c1fc408518528b5946408a115e3e851867aae1fc610912f649c6f12104ec871f57b25e54848d6129a4bcab97a2789d933176d183d850814d3b2962e48117a6784993d48c14d574998998a333c7d0c22ecb70a507f1ac3c85b15725c5d839a4261a7e0bd14b55c5d85da426185e92228c6dc5d85e9869985d85da42378ee14d0bd16d5ad2f186a58ac94d49c5049f93726abd85acbd17725e67833d5917a30c9babe0a54bd950791d2c09274cc5ac55cc358c8b)
(br 60
(k 7 15 0x2922342e98113d1f427aca822d770af4ed3707f5645497a15d2f4116508a94dc468650ee2924d89a4342dc1863e9521864b8469462f85249ba7a5740beac87d33c1550d3140fa0fe2eca112725e22cb30932665497a2bace865022c932f4850bd122468a89494347109b87e07ea488b03b11a4341f45f11663c9590e1d415e2dc7d1425e89989da821941dc9111a3894a0872943a8cf1aa4ed6d)
(br 182
(k 6 9 0x2964bc1f421d2f16e15922c9a99eae85748b17637848d5d26a5344e94943409e458870872424b98609755cd5)
(k 8 19 0x15e09a4d89ea7e09b33cb58b918648c9713313322c6f13f1725eca10b927e4cd2b099a7aa4825d5d31a2f41bc28ca688733c21caaa464f54909d1f4284c303a42744b8a5234716449e8a1242268468be1aa17b21d230872dca688b09d15521c3599e08725cc32e45e42345c949574274a10b90faa68c897ad189f86791605d2caae9232845744695e2ec50c48d4b0bd99e9f92e14152c52c970a5a462dcbb1bc284a5986bfab22864cd3709f8d133c528b70afab23e84b93730c57d3315916e19e3592109730d4149c27a2e49082f487242508748a1172bf9861c45745c8399865b850a6e37a564bd90d29a24c16ea69355748d16b1a34cc5c8a11a24dd2f58c27e534a30de17a489431432ea21c5d86f5ec25d210a14bc2e43b9491762cc4b93f4cc14b01d5755ed3d2464b8868ca6a86f17a27aa192f3442429e93321a12e4e8bd30d3b))))
(br 147
(br 137
(k 7 16 0x4bc4b82be4296e29c5184e98609594a22c2fabe4b860d7f24cb792f55c1a29181fc9d1aa618932de36c25ccf146a484592b0532ec6d95e0d119e1ec5b9062bc958a9116116538528af1163e97a17a2dc4789112f12e4984789314a548a305298636c5d8a31dc4bc9192b17636caf0bd2342349e88517a0e2549aa19e24cc51e41fc4787b13f48c29c5d85d98652d7b15f2bc3145e99e14e978618cf0cf25d2b0c322ca1)
(k 8 20 0x708cf13b284618498ab92b1fc7088f27e4a42b22e8e12bc6d8a5a5e504384bd92f24a4a4a09514eca52925946a90d18a2f450cb085ba5e27e538b306f26625e1f897a4236cbb16125e2f49fabe2424bc930a127e4849d96512655c9716108d07131eab9371360b21f5611e4585430bda762ae5e96d2c2908a1a7a266748db1fc4bc4e90d18a3524dcab9332921fcbd2be398266b09571e45442ccbd4bc5d53d03783c8fa4bcbd4846d95e013c5d89b5fcbd13a315212da1aa15e5e9b50d55b4538f20a763d491570291062743892127abf899a5e5b46b23d23))
(br 151
(k 8 18 0x31e8581212f53f2b2919732de58c504564912c68595e27e5d85642bc9b0af17a4fcbb15f6e4d5a462b26d94b11658d3308681892142caf1424fd3b0a109b98f08d4ac599211428585e8631269195e0d69f84ecaf1672dd3308d2da2e4bb55c51828c8b09d9064cc3c95e11a14e45820d3b11a5181264890655c2d8d514a1060dc22c46922db8a316f0b74cc52a6a05d05c792bd91057933234478a7176d38958bb2842dc2ec45851a6629c509aa2442349985b9424e8c197a398958db13f2565ad5748d13)
(br 159
(br 134
(k 2 3 0x1aa4f523)
(br 112
(k 1 0 0x0)
(br 145
(k 8 14 0x9d30627a2bc5b53b2522e820ca2a424ecbd0932da186a59672b217a9086508355c6b0498d64684182c9761861863fac22762f4af0bb19417b55c7d16115f30c9d27a4b8ae98a1411f48d0a52c22c24288d18aba84989d8fe14a6184984e98652cbf92e15f25c7b14b2dc2a4bb49411a1d4bb15e0a530c5397b16c328ab88d1869d8a118d1ec2352b3551307d14b11a3f89294b2bc5d892a7a1422bc2ed331a222624d250af2345393d2f42845f47d0ca136ce85647d5b42a25e892a929e9aa0fa4ec5b81f8a48c65649dabe4a4c51e42662aa9295d2bcdb)
(k 7 20 0xab9830814ac30c27a6197d13b174a529a3145b46194d041986c195f2742ec8d0acaee234af97a09d97f28c95873354c798114d524525611331265e99ebd8db12514e1a208d52d4d13b494b092b33cc1828c8312c2766a8ae18c05b4eca31ec1464194a31e11a5d87b2565b81aa418a910a9d89d14a2dc6505c99e2bc4286318a4b8274a91762e44eca70ca0ba6a8b705d2764d4ba925294c31b62c24944ad591e591))))
(br 171
(br 103
(k 6 14 0x2bc27a4b9426a8468fa2562847f07b27416c5798a1cc25c204234d50fa434af13a458a597a8583988b4cc4cca3)
(br 87
(k 7 14 0x5e84889311a9188103c86b48c1e446a262ecb713b2664acb282c2898c65ac9986b2962dc5da46528e1052d235ac2be918b603192148c5b0d612c51a762ec2842dc8d15f25c99a5622cd50a729a1061d24588f2941f8b312b2f470822c688e12464ed8f06b22695891b7e69c4192606aa264852b14a3a49e93734e2cc6312b2dd0b)
(k 8 22 0x6192b1662dd5f1422f443a6613c9b8468618a10c44b8a308e26625c5d15f2dc23cc78e6276b789344c30c47830d5f04394a2cc5390a284970ce12e3984f16e24d0b025c95af667cc7a2614e3c829cbb4843545e8b714aa581ec9759c99a462d60c34cd3b0bfab21aa908e929667c5e8c314b0d65b85089291a5da4617a4ccb31165bc25c4cc574a4a4624c5fd8b1234ec770b713c48c2764ba4a09e5daf6246b38a5916276b7a2622659cbd8931492be5dc5b99f2669191e2260871261dc9717a12e6195f48c5982e9162dd8f05289316e6055d2fa4f45e99b31628c29c6197622c9d96f50c12325d131862f45b88b2665bd370a508996e11a918a157cb78e117a1232944396f1c2cf825c7930d2b04288304294a10a61abe2844992e5fc30cbd42c7f)))
(k 6 16 0x458cf17a2bc5bc5796d26a5342bd6512e3f85e8af2449da9613b15e2f69989999e282d384e8e6b584d5615bc1865acc78b752d4d44c5ac99a560f2a18a296b48c57d63))))))
(br 106
(br 65
(k 7 15 0x24a5342844cc2844ed3313451a7a2bc105596542e86d09294d5645097a10a5349283213d25c2a49d2c607b2753f08513f2845d11728c4fc4e88f2ec504af09d10a3682ec2684ea4a388cf19d2bcbd5142161b6c98ab91352d3d0da0da5481b54d2ec4f44b85d0b4b90a589fa3e58c7f2ae4bc17aa5a6617a4584388f0f64bc8b89728c1cca08972bc7d)
(k 8 19 0x14110b30c1351704d04587221cb48992e416493039064126ca88222ea282687328a2bc2d07310a49cb788595e4dc3791f1f53d0b90871163e9171744cc579272ca55c2263d9370bda26458db2169eafa20e29c52c45a2628a9b84bd8d4ccbd083830c8b44c62a8a29c21c7d2664e809a0fa619352b28f8aba4aa68838b19724dc6b50b0cf23e4cd3b28a9e830d4d14e564be93324a5146da4e16511e2bd3d2ae2ca9da4615715547c8393f4f45d062a4633c998990d628a8383ea3e21c9d25c28a0ea8997a28a8b8bfa6622e36975141061b0e5954535222648d9507d4dd3d0bd11317a28c8b8b71f43693b49479))
(br 98
(k 8 16 0xfa2e41e422ea690622e5c84b88b90622e5c87917455c5054d44c9b8588b71f54513b1623845b9351b4aa8a2851d6514710249c548bb4ec56489aae09a4ba9a1c22dc578a392e3e87949424a4c9571452840f25889724c20eab99e19e29aab95e0af20c5c93729a44c8b9250f62ec8596e10a25e5789d3845ec4597726e26c5da3eae840849c898a695e3e9372c414cb90b92842e425cb11bc2464191714242c5d96e1424585d8a390a48c1f49313b1dc1265c8caa3e2763b9060631f4790bf88326e1e9424c857492a2612e8391751433c9f8af3853d)
(k 8 17 0x9f87924e1d54506a22647c0f25d88b1661d42ec9d1528383a9236546505748bafe4dc53a8a50844c13610a0ea2844c5750751424d953523e86f214282106459130a12ed075542f62e691963065554a39330ea53a8628a28a428a13a46844d8b12664fc5783189914e10e998398c304eab245a4e0ea3f85fc3927e5d86795e14749c8389795e3788b8a98a5a1610a899272bc7087f24c830b10c30942644b0b109a4982685887212c6509105791e10a499652c4710a91d4790938da2143f86a49f8910fe3e9454f4194b2aba1c429c4886527a1c89d2dd2514722614b20d0b2de2dc55c8baca28e3787088b91f27e3e845d551744943a89a15e498e928e9e85d9272854d)))))
(br 106
(k 8 20 0xe118613a1566883c9861bd4b0a71331bc68a5e17230d21068a7e4847094b0af5b49da7a14b524b087106f29213a6193d0be2ea2bd3314b344790a0afe9782f57f4841e56d13d11a5c8a749c4bcdb48c2a44e8618a71164783455f2ac14a4d4ab16e1a216e4093557c6d85393d0b949468a460b72c252c9d2c6312ac828c9d57c2246d27a3ca7e1574f43685497a3f82ae55abe36caf1251611025046d8af29c4591a0b091a21c6d84e9562bca7055a7e68ace11a29c919331163441e448cbd30c6da4e0ab11e2345c8a557c538af1b63789d92515e2aea0857a662b216e9997a2ae68a5e8986189e87f1e448d7b0da16e15620c4fcb71e44fcc34cc30c8725e28c4ed2106932a10a5c8bd1566885c5515b51f)
(k 8 16 0x3020e10feac82bd591c2478db27a17a97a4a9182a44e8e118a478a51b69394d14606f1560de06f2f4469564491e48c48ca71b62e45285284798a12255c978aca824fc9097a1593147b0b928d2506193a68a2625e3451f0484484268e228448d6129a06e1e49095529aa0aba0a290a0dd5d07349c959214940e25589b14e284d101bd2f4cc1e5251a23588f94d1134bc4ad6b09149447cd1242c497a186186a494114934428c9190610e5654d0afaae1a297941186898ac9132429298a384b7)))))))
(br 85
(br 114
(br 98
(br 131
(k 7 14 0x15708547427c1bd1d4ec998248409334952f0a297a4ec3693349c0bd4949a843a22a293112516c444a31274cc2852150423c52c9ca4a11e1f55d077504cf93312531e54c888634bc1763b8575fc2a457c9727d2309190a266ae88b12344c938b7aa653c484a5a5e12563c979215a425450899952a08a5a7628caf)
(k 8 23 0x14d4dc1b5132624cc15f52c959150fa89aae1022852f055d132c2102bd9332145888a842a6e338408f69280aca9a2649c4ad2f23c5342152526430c264548c30a92b23622d95133e4281bd592b51330a1f49992f48c4c44c94625e26a44ca695a908518519234949c9375040851424ca2628cb092f4744e448d4113e157504379632ce54c458a32bc2bd3b2de15e132a2935262176898a357c4c4429254cc10e928484995052f09953c2a20ad2849f1122655b29e0bc3793315f44c5ac8988705687d17a0fa1f93e1244684729e21c2b44f55c13c4752f484484978de0fa13927d3109e2846d0b64284c848c9f4842b430cb11b457c5b25c05c2b89929e13c438970ce548224474991624f94622a11a2f48e87d146428b58de504af4dd11))
(br 97
(k 6 14 0x49c48c57d27152584a08814942a53904f9222ae49426c9f48c2e4938c226a48d21355152624cc49c2764f9532fe0b22d6b195b5bd3709e136918df4442b44fc91a4e2a42f492911044952428ad27d13)
(br 94
(k 8 24 0x12d22a4cc54d27137049c47933244ad0ea888888c210a5485d96252d250b115a328525110fa22c998a914922a93912222a0826c1e42ecad44454a4a505230458a924e24eb0a2208b4454926627491942091494b90a992328293a421214dc525112462851d097a2a2a29b92128248c569274ac1332a4d52222b449456ada1ec57d270ad2ba24a54a461272b55144c22625e938bda826a85491e172a889295a24e4d897848a4a4cd231154848ea7a24a172244c89711422c45ad412722954b12744457437d5b2924442442ecb1152122358548ca15a5c95d4952d0b0a4e29658a3a4842351308f12511ab689b0439524f8938631bc11a4295e1115755f48d07)
(br 92
(k 8 20 0x4ec22620e24d3f2669292926e4ac9786aa460a11aa9684d4546f9522be2ba09129e37a9628aa093312d2bd072fe27636c41c6f19c454524ad91514e9695d14510752c4096306750525266978d3a6e10a4cc4ccaf48c2829293224a4cca9a2612d5642855337d2706aa4653415e988a7a5a1aaa089949c5192b25212d3543e8850de29c56a2a37d5114114141c899692aa4b5210af2fa24e838850a54ec5ac651262842560a72953125e262909be28cb58934b45752322a44d1d)
(k 8 20 0x14b41c950b252498913098a22282839132842224a92122a6a88996212a55c445411132c5250ab84291e3542046d92aa58a59152846509514a2a42944188f1524c88393b1943784c8b115250a4606f52c264d52be0aa458a92aa4446f8a722408e938509311549488d2562be8984c90748c909112b44bc4f46d93b14e524569530f29383289517b2b5251254fc9482b452a22285150d506f4952310708f4bc9191522449c3086f2ba544549352c45452b2424752d)))))
(br 111
(br 116
(k 1 0 0x0)
(br 131
(br 150
(k 7 19 0x5722c4389f2bea5843ace1314ec6f11d5649084395f31e49c9984381fa42ac84394a12a9d85293b28c21c4aa6a5c81ad3b14228c9095e09897a9d96603b59c4597611f4c42628e8f2544a08a12122965650d2524f56b0c312a33e2545497a23e5085e861a823c894972262909aa09d4ec13a9d88e90d5ac9a83593512619c4b91a2841e4ad08214245a962bc5d8b916b2be24e47c6f26a26a9c92a2be43824d4b13e59c3781eab22750b13b28cd1)
(k 8 22 0x4cc59a4eac84aace4a431aa9a424f45184ed2513f0a129219caba4e24a9d8872e459499939125514a69410822be49c6b0794c44397a0bd96757d272ecb585b4b905ca764c4650d12ec498a9852a765ac988b5ade5ea3a09c84594a9297a8583c8b917a6a82b29390b10e54c9997a4d4b58bb4345f4a893f13128408522d0b5dc2b29297a2625849e9aa2ed210ad09504aa7e5ec69c909165e852946276358ae2d65986712e2864f49d96b0a98f20a12753b122484bd1bc2f4b58b93444ec9e89daa24242fa4e885aea564bd21c0d69895930650c8593d2764fcd51768fa9614b4941252724996b2624cc24c2549fbae19c3588747c4c57d52c08b47d4b2ce3797a17a6a8af27a28c47cbb05b48f9330de5d4a1aa64fcbd15e2cd2155412a93856a424f48689e9424a4c3))
(br 143
(br 150
(k 8 18 0x8b19101b50b11c871911ac644a312a08e909720e23c89a95214b1311e56b2ea1315acb91554bcc08a894d26224c5ba1628489046b22224ba89542424213521d530d628cb927a2745289097527a508ac9212b45451d2d6b28a190b4e4296a897525e2b244a1a12a044b3a4a89347433a4e49542c42d65021cbd52c5185c5554bc2e4b708b42c6512f2c6594aca6a056aa6bf92f4342f48592f13a929a20d128c344b195126228c99ab22841c41c454a1a16e6884c4688ca85832942a585085caa69e885884aca9083190d4bcd5)
(br 165
(br 106
(k 6 17 0x18f12a2cc4e8a9afa8487917a37886ab20961221e46f30c2ed2f27604b8de5c8d117a858858a91462744b93f212498618951661e4a50b684a53f60cab83b2562925d4b342430648a1a04aaa6858ca4bcb7)
(k 8 19 0x851e4d286511a5a455438aa22e24a49c949342224a88958568714bca8b3658499a1a21a185254aaa92494488c211229492844aaa9884895208711263c8b1a11249d8b72f6092a9849a9a8581953112a4e4a10c388324d210bd8c205e8c23284392f32a42895544948ba9a51515548904499112a458baaf60a55d4aaaa28585296106b214949752f25249293d242b285292910a2ca9e92558c75d3f051b1e10b594a692921c07e2542144ab22a986b081474948c795342c0ca4ac855f46f06d1831322045990a2542a6c18b32a4b706f0872dc28d6b0854944b424b902f88720416b474bd12a4ac2f48692b4bc6f11d12a4984755326209554ca19592ec97b420ca2545e9255f42125d89524ac788e88b60c5548e94d2b24f40de9b8ea292978b292f494b315324a5945acb284492a8e9592e4254ba9252ca25625621ca34745650d2dc6bc5c85997a4fd3b0989722543c8bd42cd1))
(k 8 16 0x3c9591092444b8544555591274840fc4845760d11286018a7a8a88892a22a90a765dc13c598a3027a2a45a5e13311636a3a3062a688a125c89e8bd89508b28c4b86b4449993b2a41a28e91513b4f49088ea5e5682660c49c8f222d5922a5dc544908225632762cd15272978298a1a5e5844a9112764cd1d2f428c4fc950a323435684911159242998a9ac65c8a513a27e548564225536ac8a9333541ac4a8a91210f25ac4e90935468966142254988a989f9465c8a99113444d56b23abd8428d12b447444563088ab29997b2f4b7)))
(br 150
(k 7 19 0x5085ba7a4c4388890b74342252f09a88559c1bc958852ca25650a7a27aa489aa8652c4f49a95f4a44f52724a10e34e52a6215926aab8a92ce215212e42342ea449252864a9a2043916564b92de49cb392f0ce12a4b8428d62a24492116e2843c89d2b40e297898a2221a25eb4b1a2cec88435695d44ac52b464842a24c465286116928434a18ca4c49352cbd)
(k 8 20 0x11227a564328bd10e5bca189d2ce688a114a2a49084a81697a18c5488b13e9785e95a08155c5e8b086517a92849a1a0a52e44993b24a988978a12b25449d8bd4840854244eaae5b8529590bd494c309eaae16e55c61a52434d504997a6882a65c92117aab8d5262b78a2ace17b1ac6a92f0f22545685c84aa4aa48892a60a13225c8794c45250d13b0f268829449a4a0931945298f4c4a497a93a96054d574949e89297a1252e52114335455d6f2cea592b05c93d2ce17a4589d1b13545850d52c95a4e0bd92a5b9a2b488693d2a64aca184255709f15713c4596f4942f50d2a6a585b93d2bc2049a9862126a9675542f42542045f44ed291a14c49790e63cac92712a5c8d10a909d21cb3943050b129492f2f54b18d444254af12b1866849e9595555f)))))
(br 132
(br 93
(br 112
(k 4 7 0x274b715a15510a56a5a23a2b5251254344b4d5)
(br 106
(br 150
(k 7 17 0x8f93317b48c938af92b28a1ac11f4cc9fa463389989515f04a8f82dc952456b5645ac20e2556b15b19d5964415347c2788b2569993f06e0ce9382da0e11f0f2b582156b0d6839222dea2a96033a668f90e09603396eb5ab25185483323e11f2a46726a90823cb7246444a786f0b948517)
(k 8 19 0x999112ba454b7a3e15a444b295d26a0d68aab260c13347cad27e1dc5794d48428d0d1212b24d52703ba4e0b747d3f05ba7e4d4535272bc8391144c49412c37812cdb9465b85b0c54851f046a3eaf93516b53ca185642dd7d47cbb8a9abe22d3308fad627eafa0e15347d2b0a6aca11241cb2abe2b2146a9826625aa65ba3e2a66198349c03587e0b237aa616cafa3e56a9612744c9f92107724244c86a3e8b84cd4f05b47c13ab493310725629ea5a8a18a194309810c511a6891149416d551e414b4fc244af20e49c7960c52d7509106b11f1225484f11f3454b0ee8689985ed4b12234a47d33434a289583b831922868a490a2a28fab205b14b5148d23e2456d09fa4a5148f83894b5249d145444950792aa45441c93a225d445c9f8235330f6bd8378378e252c5b9228f95a16128a2b53f14b244838b493549d130af48523))
(br 104
(k 8 17 0x5b893a2e4944695909e9752dc4e488a2e49c9a95a22e8681465895a50c2b6b59172864ea0e2a62d618a5b8c78c516e5685ba2a8f817b4751547c4b4ad57c5ad4f04ba8649493a5623c25a9f81dc5b28a8e88718a5dc2449696e23e86a0ea58bd84789996e0f24687b0712748998a2f69688e92545415e2c50723e11a5ba1a09531453c8d2ba4b489a2229641c0b64b89991a2964888e92a8f8ac96223eb9883b220af96247c16d590d24557b1256342c5692669681d9422668885253f222c189f891222435132b523)
(k 8 18 0x4452314623e2d6929151070a5a3ea192148c23e91aaa5049a88f92326a0fc1bc5b4b412753d23444ad09d0468a90aa58d1113a29e56845ca122641c2b4792dc2b46f4f4445391432664ac2be83a4e2b5350af13f23495a8a23e41d0d023d6515e8388391d6044cd6b25663ca486f05b0929075a47910e14324aaf90703babe5ba66025abeac83396e5181d80f224abe45b362f6c78a198609e5b5532428fa9621a08f17b5a49f8b615e4fd4519f23a998a917b1434fc4f0a7a0e358839414355906f1255a49982be3ba3e83892a8aa5812547d4b23a444ac94f4cc8713f28a8985ec95a3a45c9fa420e24844786b22221c2854b16944cad48cc5))))
(br 86
(k 1 0 0x0)
(br 87
(br 98
(br 131
(k 8 19 0x5746f09eb4e4e49a9272cab693f11327c2b28f93f60d4b2ae2d61f826247490a96a994f2b655c54d331352629399e12113344d451460fa274b5a6a2a68693d5042a60c299a821832421c9271414342753524a474bd854d1d15349c254b5a3eb6a962261196e10a49c9293113f44c67b1e13d47c9291d2aabb8358770aaa96d797f2e613e8f98f05892127c4843b87d63c4842184b35427c8503a8562d8a596b1ac498c791eab82fa260e2224468850debd82c57d53c5052711f1312424d44c54b55c4d5271575ec2eeaba6628a4cd4122626a49c24aaba7224264cbda8a296a093309d5308d046aee1b44f85b16d2545b52121aab91318d23)
(br 106
(k 8 16 0xa28858d628286a9612325485ab22462749392b28290852d5710d4cc368a08c69394cca890d09f95d5845055752d2308d08d47c48c6d5d452c36ea893948ca0a4e29e272a585147148c5755542c47c4dd234847914b282518a292508d13a13a54a8213a9089aa6244429655c7948c34a261131b49a83c9370918f24c4ae91f12aa583e9ab1060fac99331332aea5a26079564a327448d5521a6884f84284f87d2341c48b44c1b4a31274844a81b4989412ba2354b5b4b9)
(br 136
(k 6 16 0x899572da4842164687d49428c92aaa05f49755c3e91a1255f51312a28ab692124e918a293745455457c51a269a8a984ccb124223c95a468e84d50b1894cc2144b9330ce898c496e9e82348907d2a541)
(br 146
(k 8 19 0xab88f42c68a6a2164996b266a595f0de4ac44d3f16b0970b118f574998d15ac2d6ae8d61135ad3155c23c4e87d4fc27452d3f47415263d3f26d230afa2651842c11e859534d4c195f52c258a58de9383c81c5231c255c6b11a1c2c48359a22c25c8a79234c4b70a990b24c3793109627a0e2858d12625b815d55c851c5234dc12e998c192642c344b70ac8b127e428acac234489a4606f25c2c55d14627a908575212dc22cd152c2dc918a30b715312c85842a4653c6d4c51f)
(k 8 18 0x679264cc4352b24e54c5093509b9268984f45088912ab088d01a4d41e4509552460ee8a83b93a4c40e55d0792348510b14b07a0c6aca4607a89889b1e5054508d2ba4d442d3d5d42144ea1a16544c8f91521a42c9a889830aba4c54106d11a22a289352b2435230d45b43e88592b4d422636afa4c4b28959592264849893a226126274708a148c1e45191a25685a8a0792544686d10a868e203590d28a4747928223e519120fa1dd5514b13d4dc851c207a02a27a2291d09d1a43690d1e40d62283d5049506f0ee26c4186d10a50a725b848c4a48990d2621dc2343e93512b45424d0d48d570950e21854105455748d612dc8f)))))
(br 112
(k 3 5 0x4e441cd127446925)
(br 88
(k 4 8 0x8c494a34744d90b22223cd1)
(br 134
(k 5 15 0x1075452710a504544a09523447126228c48c999131520aeae88987924c989225b85491a264d5)
(br 106
(br 103
(k 6 16 0x1e40daaea961ac2dca310b24e24c3c885a5a28c9d3449088511a11a4c8a92820e29880b6899071b45047d06b0932dc0b8250822a4278358ea48420e9096b2262dc6d52c27c49991234b9)
(k 8 20 0x44c4a4918b6a260f21f42a4968688b2a5a3c8a58a5a5a388da2aa2a5510510631f4968c21a21a2cf8792a25043d1ac9504e41c9295b4a68a68a5aaa2aa968da4ab120f22aa0b654b125248d0909272461521573452d47c53446a264aae6126ae89690a12d344549412aa05708a8f23e9a228c429215744692215298869cc883791126a1065188b1b44aa2603d5742a6898fa16e8589a92a1071f43444892a47cbe8415354b08fadaa080ae4f8930628991a0520f452c8d5d45744989504889f0aba5647c98927282b683e8855746b082a584a97d23499a4611f254919272164c41ac0b654a464d405d0b14641d4b11a9689a84b46d0fa29a14a962a69b8a589593127e968aa8fa49d232829097215552c4a83d11a1045342355d44c519320910591c47d048d251e49c935296534969510515044892a4c49d))
(k 6 16 0xa30a5896896a465d4d10a5a3ea693d0a6a3e4451d13a4a8cf89d2845042895229a2466893909d284428a944cb719e8a88d))))))
(br 112
(k 2 2 0x868cf)
(br 106
(k 8 18 0x4588889e1b421648d5711711657caa9235941b51f222282a298a11e21a4b48b4cc2169395f16c13a458af89f4b4c309688b2e4868890f20da4dcc533c53c09e4599e598185210d611f24216c4ea466283b99e21c348628871211e4679261728888f893222485590aca5a25a3c80fc9512d4852310e1211b51130c2468f90d0c316cb325c2524a8b910a2624e8912dc2ae2aa498da44424d4118112e2e418aaea964cc2dd0d1550b72e54d0870eaa0a3e1721122e422a3e96814d47c9322425483234a3)
(k 8 16 0x13704b1f496a3e45ca324653c42852c8b27a13554c2429a8a113d13a499168384f14b14149c5dd3316c2aeb581444347949c10a8f90b594672aa9280f427916888a78888751131c41e49922d3724622607223e4984f818a3e91838a22838a581b92647c8893207148c505111324792e14157c6785555925224c52d1503ead624d3d47c322888838aa89aa72142838daa5a2631e27c9f89e8c0855c4b5acac8935f4a187547c4e52b4dc2728f8bca4e44c55c8f8988f292a1a28247c368499414f48692745ca331448c8d))))))
(br 112
(k 1 0 0x0)
(br 145
(br 106
(k 7 16 0x2221448907111a4893b2b21229e8899520b91c45688b9124441b4d103a9a245c44844a560a29c885274468938979273449983724a30c31917152234911ac19124423d2512f29e49c1ac91286a08b497b5446f09145c1546298626655c9391725e8882dd4b2222f49e94514b0452dc9394324444c9587b2743182a8a58d244cc506309d1c497344790c512229c548b94844fc4887924a344db)
(br 104
(k 8 21 0xbd13d4449a9270479352722a92512223a5b44094524a29c2548912d2445c8e21d4868479432a262a5e17928423c5e4a12f40898d6a297a624409810979572ca4d49fa8a45cc685eafa28644d8115461cbc82d8e24cc43a3a27ab68155b52669688892d0388af5b4438a21a48e8da4a84084a91324e5e92217a8696e2744ec0632f64fc938f22d88708e4d41e4c50e23489d125079089aca2f5812542aec086d21c21c250951243887518125c5084393a0b627421c6d02f24a0b62f91e2859514913f50c979112ae2856d1544fcc0a6627e53c9392f2868e81549510e5c85a48b96e25e4f54313a4fc53c351722869389996724e44d65244ad)
(k 8 16 0x4e88912550caa93d0a596e16ebd95a25e868279422ce1c445d7b54444ca1a4e24e25a528db2e46f045c09e379425b89515d1229297a0b9494a91142b4479352226189088f15e0ad49c45d7b28a4fc1ba8625e2868f9492dc4cc2b49093b45d392ae0851e4268274450de2bc811529284cc369212b4548510ad29613c9e895242a198623e57c4855724e4bc998af444c51250afaae4d52f16e08d26612b57cb70da25e5caae5691715f5ec4bc5ecb72229385b855c7913d484408912b4928db4fca7)))
(br 137
(k 7 15 0x4684798a9785e8298c51b69989f94e5b86295223e2d297a7228c47c2b447cab8912dcb19274bca685188fa6661c5cd2766c9f9a223e4bc2945b93f2f5251652e42dc5288d11f0ee448b912216e5480c52f0de47c9f8db57c4bd3512f11e2bc48851a7e22c6191f1b6939aa1254fc49453463c312f449d490688ee17523d2b55d5f13f26a63cd389a91e9d855cd11aa1bc458ba92735e4fd25272578688bd17222c9f98f47d4b)
(br 143
(br 150
(k 7 14 0x1750b912c3446f27a49c5455914a2344bc4947111a4ccbd1250b597aa585ea7a06b3449531e21c3452f13f17a8b8438de5b84885112a1225c8791424286d4b725e45c4289a93a2a45294614f5044cc5ac91564494a314b34413ab58d14f450c1b56b63c564c30a32ae9785456345cd5)
(k 8 20 0x15f6dc2b4665b72ea68ca898716b4ed5931e45c0c3a6643a862ead18d1ae672c1dc90b765ac57d3b5dc1bc4ec62ab24f4439812e663cbb8254524ad564518872eea19210339462b2a189da4a0cebba2e03b5dcb713357cabaf62665ac5d45253b376bb9214fc2dc4fca19114ecab92f53c146888bda4a534a7957286938998b70b71bc1dd2517b0389166289527e27e35ad6116c78929330c52b42b495ada9793b0ad12a4cc1e49d93f0792044ed214948512b24a2dc9f94612f2b4b58451465c85696b30c28ca48518b747407128c8115f2dc9514f25e49c9da4a24e5c9a210e17b57c5316b1bc2bea093b3444858f12130c1bc5b4774bc50c998791461a2979494ac5ad3f3554b))
(k 7 17 0x56c9285b92224e8896b27647849c5b08727a58d4f1bc49c6d0aaa22c78518c7a7a6a828c3796e1272dd3d3444f53306f27a5c8ac8938a9434aa88697a2e412c37a7a4cd2f143037ab65ed5f04aa8657d270b9175444968a1ace49c35a9e2be4856305854339e4342b53d13b19d4f26661c4f0a78b90c52244f24e2669e8a194f19c222b1a4a4e458d0d4bd41062aea23c9085b52f1025650d10d554af850a7a50d3f))))))))
(br 80
(br 150
(br 114
(k 7 20 0x2229d91d22a47c549762e42aa2aa3d93d1b65289e8ea2a4454b94bc0b941c428ad11e52a4616629c548df21c2e49312f20e2e4468ad08713129c99a2249c4d8611765886d85acad1724588f0ad26c3d8b31be4f8978a3a4e0b69191f256484d509784548b2ba4f8874dc4dc8a93f29c4dd3d09349c9092b2461c45e4b92660e283893a9229e8f81c549474bd)
(br 108
(k 1 0 0x0)
(br 111
(k 8 23 0x8f8c766cc096728a4c44c48f90e4acbd27a09552c21d3d14a5b85ea5e27a5783295223e0e647d2f12a10eb393b24e2da9580ca2223e9882e89510a2522548d14a2222949890e4ec174af887222294949869e9722aa12a1949794710a5349a9721729da422ca2143a85e90e4ac9e9212b421c524418572dc498c789b52c4589711f2620a959ca489514a9e98616e21cd112917a978959311632929e89eb2210ea584396e4bcb90d3a6247cb792f2ae9089e93b0ea1e49095e6aa160c316721d2b29a10e9088d29613e638af1262dc05130cb947c9b85ba4e11a9484f84a9865488f95a1d5090a916612a28e6a84aabe4ec5297227c49c79093a965e86a88708730c5d8bd4a45181aa61a622f5210a5a925684f9a2838e9)
(br 132
(k 8 19 0x114115170d2174b711625c8580c65d83ba665b87512e03792261a162963f98216e43842cc1186498a315e04d98625452c52c2551530cc88cf0b728c50d675245641450b10b0fe3a92722e9e92130483816e1fc9520e484c110728cb92743449f0a305d8e22dc4da0e58827a2e44396e28ca1a2a27c5d8b118e05992a154518bb2565b89f2a4988d1234708329150f61143a88503b0524388f04da2e2928f8a304d41c24285ada678458cf06d28c2293524c28c3191a3845885885245d1a14f4ca8a1a9a8a82d8a30b131c6081d8c721d3504d08522aa496d5d429245c9e876aa847c65088a7a4a4a6967454ac821d0b4d442a6e688709491c4ad)
(br 99
(br 138
(k 8 19 0x48c9387f2b48f89e86f4dc4f4a729215aa6885a721c442c5548f84dc9b15556c45893a2e4ec4bd0b4f45d1395244ccab91726e2da56461a1617a2951f21cc103f8a72944689d21418722e60a7a2769b92703052f4f4aa92742d110be94a00fa319820fc2a8ba5280de2e94a47a5e47c3049306094a6181fcc110a30c8708b13721c4788592926e13b42c4290e10e8b88ea3e52848c8752412329245c8f90e286a593d1549f2b4d111102869190b29449917304872e42743046f0da2a43e8850ea21c4689f3a4518e1)
(k 8 26 0x5240ba52831820e9e8c620e9791f07e47488917294c10792149a89a9d208f1e4750608ba468a303986f12e23cd10e25895a182498568b11463a49d1b61075a460972384296a481bd074bc41ca48a722ebc88ba621495d456829d5d29e9c91f26e0790792950b0a74bc9198213b4bc5ca2e50d3d06190b22e4448f15a588e92f442c262a18baa2e222b68c59550b941d0b2f42f48b9d210b22e5e8b91d24e850ce921448c7482ed112f48b885474222568c14d521))
(br 87
(k 6 16 0x2dc1aa85842c48cb70fc19e2eaba25c33c85818d5d2dc2547f1bc1bcad0998a31166a86aa1623e42ccf15a46a2a0858de6a82e96e838db3045889f063029d2b29e5544f54913d5c4c148c18d370ea47c948e11665289d)
(br 81
(k 6 15 0x7088a9271213461395ec9d95f4dc93a2e23c4f52f28619e25c2793f11e3552b070c328b9a6a4accf04eaba5b8970cf2b51547c1368aa2241cc1)
(br 138
(br 75
(k 7 16 0x10e2ae4cc3883186f10e3f8999365285493a918ad06187b22291a4e2de30c52c6f42c246a489189186f1753d21613a439aa07e1fc48d1f24c49c136b592726e4d44aa3e08742c18c9124e4cd570fe6781bd3310a2b418cc33a4c1)
(k 8 20 0x23e3c84a891a7a8b92f095186748918ad2ba1224bc9b9352565ec8b0a49221fd0b52c23e4bc4bcaca164593b246ab84fc858d522c618e613d48c33ce912325430c23e575972dc53c8b92b57c7312b26a0fe7493d62c0ba52c2d92b2dc6711f0a74f4ad94f26e10e52c9788d1aa2953522c04290e8894d1175e4a79550c34ac274619d2ac9375ec4a45ca8613616e9592926e5c488a3a10e23e4a88fa5e48c254459d2c081f8458e925e4ac05e459868f85cc8b22e67ac62ba9da66091a9613b57461963116282a19574f421622cc3254910d126e4f48591f1fc42c29c7311655d2f056949106498a712a13a5b85698674a4e17a06f50c9ca461590bd4f442a462464ccad1163c86092a12a04da225ea7a5351711f22e2462469391f4f422ead95a14ab6a5e24e52445c9f92713324e8f82dd1f24e23d57304c309392f0f69189192a0f222e49c910b715ab6a7a16e30ca589d1828f9a225e18261972384bb))
(k 7 14 0x5d82f54311d2dc20ca926a8382dc4d9452f44f4bb0bd2551710a1070e2ad96d26a1529b95a1b64dc958cf23e2549716d17a2548e9334440a5a7a50c9a9161c45b82d8fe10627e619368392b05ca668b9aa1913542f44f4d552d0b)))))))))
(br 155
(br 114
(k 8 18 0x50c7b127444518c70b08d50c1444568b117a3d898a86af847c992ba21c538c714655d6f15e53c6fa760c70319825287b1468a89a9aa0f68f92116226428c1ed4114e51422c6f07b4ec2cd4f14126a2d8df4452f05789d9111f4444b312e5ac4c92b18c07d18d1526c26c5051125e3788988e859a2a2224d9823d84da66918458c50a1abe454bd2ae37c56c4cc31d1515b2268eabeb5815e88ab697837888a8691845a962ba31c568c513237d3b16209c8ad3151122a2146a8a716237c7b16623a5c93e08d304db)
(br 111
(k 5 17 0x1664ec3543aa2a51c6c8a915a8f8af18e22a9381466ca2a444b71152f49589f1d210a26509)
(br 108
(k 7 17 0x2769a93d3144554d2b42be08729490a8622662a2a2343155702e98a1f5450a5aae4553d0875345349d2dc1172dc468a5a3e4ec3a8a29326288715a518b106295a4e44e98e29613c47d1506296e3794d14f27e9a89306f264c1)
(br 132
(br 98
(k 8 18 0x2153d23a384a28ab929242454b093523a2ae8f894a4608355d0b2dc21c4f44584f48b0ce6182d0c36542295a514429521392165b89310e45c21cc31c24e822c9f10e6381fc790ce55ca28a32640c34d4a912312716d42d3522e454638da0b74ac4587b2b609731216c5695e85857946266b1822c2b4991628f98e18e22c3d8b71468ba7a13e15e13eaf87f116a28c1a6a45c8a9271262dc4c8a323449c6386790a8ea220c74448e822c8589f31ca595a2964451513a28c5ba862424f41ec4fc5bc9fa7a8b9324cc60c88a8a29631ca293351c2dd2b11d11d18e4ca461234752712b07f2565b85b116898939134d422227a37932858898214ae82e92e2a6a5845a728f8aba4e56c4cd2b03195e16c4ba169e889a8a14528d171532b61ec939332564e51d33c16e444cf2564d40f62dc5b12a26aa2a1619e42c9305b8c1ac6518c745c21d23454c1)
(k 7 18 0x2551f0a727e8b867aaa1a25785891113228c3451f24e6384385b856a1648c44c9f2222164a84f9725788594310e61847cb728c10a4695209d14621ccf067a4e50c8b90b24c28c7d12721422c8d09325452c47c4399e3789e90b0cf45cb388d44491814d25461a4e8595d2d61ec9589b2dcc145413f1ec19e4b92722227c254af0cf0fe1b45b89f2b450cc742c1572dd6748d154d42b4e1))
(br 99
(k 8 20 0x15714b44d2722e4bc749110a28c113b4bcab927246909312964fc9493911124e89888a6a53415eaba16628c49274cc1823a49792326a49d2112723e88862a264e51d05e91661c908851a221645c444b592f24e42c42d232f457822d2f344116314689232764fa2610b22c4bc9da2627a9f84f0c51224384591325e1f4bd29421c2443797a22642c6730cad09b13521c9d0852e40de2d69184d93b294aba7a2469784391649c24c9384cc872d652a3e14aa585289da5e89843889ade45c5e8c52be17421c6f09a94b15e4e4a505b48c39a5e8581234fc3f26a55c9390b17f1bd3d11f44ca798609b2f4a593b484c11c228d15)
(br 138
(br 133
(k 7 14 0xcf0914bc1f42947f12b33c618678574b991663c41a5e1cc598b72bc29d6755c4bc13cbd8b31fc514979292ba4584a4af15d22c9105149b15a458978af2944989492e59c5b8379862da960de2bc678678a50cf1ec294154952dc116899aa15a505931fc1e45ed1315767c53cd55fc11320c5693d2be3fa9a29a12e2bc67a260688a55e5574f43c92244527)
(k 8 21 0x13c28c938475834fc2dc9f84ba769e82707f04f56323a49ca5af65198f15e279a23062de9ea820a34ec9095f2cc25c9098627a26c0791fd612229386189b16cab8870584bd1aa93893af630c55c8ea7e315210b727e1bc9395e9180fe9e8c357c2ceb59ab3360610de4845ba460a51fc3190e33c6194d5ec4f4a6a4e28ca193652d330d118655d2b0630599468f92b4bc28c57c55caf4ec26a584b183fa4e4e4b595717a2944fd231272dc7b5ec2a40fe3153b3445b93f52c5ac4e4a32ae0f653856a764bc3459f16e95833d2b4cc24e6793f29616c5b9868982c625c5ad4b2422d69999e294568a59868f95b2564580fe5dc3f02dac25355b4cc16e4d8a71863383fad613610e24d7b28c5ac7b03b4ac9d8b08bd8cf121574888ce95a518730c34cd6309b1462429f8c3037a7aaf9164bc15a5f49f8bd58c90b4a23a15b1fd6711627e5dc8ea4219e9793b50d17))
(k 7 19 0x2f413918a56d3f45d3d161514978314a293b15e9e91d48c2f5432562ee8f96d24e11f55c8e8af09988b24e9e93b2f51308988fac62bd3d23a8888984fd1d45cad1110a0a2662a6a2b22bc36cb713648c6285145baf62c6514a314556c9da2e4bc45d4309eac29384ed134d44f4b788fac62f499927444d5)))))))
(br 106
(br 111
(k 3 3 0x59a0e13d484c3)
(br 96
(br 160
(k 8 20 0x57af69ea262266289b27653c97899a862ae9388b94b47c958a195748c4f48fb0a04e91362c9391627aad945052cb94f4c515527a4da0e1174f44ad4509d27a9a89e97abc8ae93d0cf1175ec9aa660fa578bd24e8889084852752c1e55727e0de25c25cc329a06128c830bd1c490828d3d2e51f068a96294870b327e27e10e598634ec565432ae59c47d272b622d3305793b47c5188b4bc1469d87b2ae4bc2e64987b2462dc33c5b8aa9f83da4e276578c309322d1312708725e9992109b13b2eeae94f1275cd3d13b47c4f4c327e8ba2a0fa24629227aaea76234b0a2a41c48c555112be4ec8a9364ace5)
(k 8 14 0x319291f40ea9ea662f42bc25d2b266122296578ad89d95e99a7a2e83c88595e2924ed570511cc4f02512f12ea183ca6655c48a4e07d4f45e8fe27e0c6578578a72723e96b05792224c4e91f34461a260aa29c13c3f89d18f4f42753f25c5e8a78de26a6745fd151134fc5c8b0afa31413661861a7e2ca3f84d81ed651fd170adaca36cbaa9e0fe9da7a93839a5e13d5fc5fd2714f27e9a92f18944456c9aa2a9984c849c4d9351f426a7a5f45743196e0fa2653315d29c26449d292563795e90820c5b26636c4f48a93623c4984555d28a4e48892107a5ac971072f4e5))
(k 7 21 0xdb25627c5e88f1262a424422aa188aa4e4ac988a1a425c84548b4444549e95217a0b915e8aa7a268888b90a926d0750422c8a91a2b4e5072811518d413945493515e9e90b222174b929a2b4688cf16631497115274454a3)))
(br 138
(br 149
(k 7 17 0x29e1725394a55c4e8af890aae6192e2345e8b70a52bc8b84a8568c512a5b8c31c28488b8bc9a230c3b8c1061a7a29c368ad2d25286188b98234429d5744433e8b909102468619720ad34452c6f22629c6197a384bb1ca918d9)
(br 116
(k 5 11 0x14f14b09367c5985b91749c5387318e6089992e1825489f)
(br 145
(br 114
(k 5 11 0xa189da2214c338b90e227a5541c46097aa086293e1824f48506123c44cad)
(br 96
(br 137
(k 6 14 0x1269782954b47c2ae6890b24e5045047f25c4788595e42455c5e825d7b4fc2f49789349c42caf10e5385e9762fe4bcaf85750b55c8f94b1292ec59c5d8aa2bcb70c0a7e25c1524e8ce21663855ca947cc3)
(br 143
(k 7 15 0x7902e9762dca50bb0bb154b987316625c9507912c2cc570971763d81d49724c09707726d4b294398b32761ec8713b09d10e18e5693613a2da4a9521334fcb730c24c294bb4bc2dc14a4d8fe4ec3d89e8950954cc688c32ec1c44f54931cbd)
(k 8 18 0x2aa56c45d4915f5cc85825c2f4bb2429f86f31e22e638568fe52c16d2753f10e2cc85a9228a56c998af9212660f626c8f5cc63c85a9231c2545e89b15a4847f49c294af584a78998564bb05b31c4394a2dd2f2762be2be4d93b1772be1bcbb25e25c638af0c753cb690b4442baad97f047ab657d170875242ecd10bb2545ecae93f0c72a45d87f29c10e4b85398e28210e4d93f12e2ec4a89e94e3f8638af90e10aa597b1bc23a438ad0974f48f14b4bca505515b13d2424d87f49c858424378aa1e48e93d2420aa1bc8b8a72425e9292ecb709e92119ca587710e2541212ec4f06e4785d88f1cc4fc5b047a7621c948bba7e4b95f02d89b53c9f98e24e2ec6f30d43)))
(k 8 25 0xc544428647822419c8f1e48992f13a0730ce224ad30cbd08f15c244388c618618a1111bd2727255c4a92f27e22e1bc4507f29c790bd274848f615a2748111312a4685681bc0e25697a29d432724fc792260de9794a0aa2b48514307b2222f53d12a27e979133445c9762bc17505527e9797a2748f0e247c15e4251123e6289fa260af92f0915243ea861c4bd27e47c2f51315e27484828647c9d21c8992f13f294d12b45c98e38423e2f44bc628214c5254710a72229e8618a72122929e91f5e429ca913f17a424ad0b092a2146295b15a20c2aa9795716d27a9f8af6ec27ea1a920af2551f3440f21c44a97a30c578a7484bb0bb1a22f297a261175ec0bd45c42a86939570bd4fc3153315a1fc4e4af10e4e843972384b7)))
(br 160
(br 137
(k 8 19 0x1762dc336186ac9764885b93a11e8582f4c714a1865b8978f2184c50c54e411f2dc4789319e5acbd2a433c8589f2725782a8639222dc4987b0f2688b905797231c479394244bc15eae87b116858574c721c1fc47d9b10960c9c92f0c61ec5756b08315e8596e2160bb2952f5cc42c97897a4e498528af2b44ec9717712757c49c632d611c4ecaf9520950ee5d8a52dc4e50b30c24c9a87f2160b75ec499750bd1ec23a4e5ac9992f15e6798214a47cd90d113513525e4992709614b12cae96e608c71b22e4a3)
(br 143
(br 81
(k 6 14 0x5244e8d11662bc40821d4b0fa204598a91a220cb71b23940ba204b70ea45c9d92a2e62a49a9270c12dc4b8a495a344638e524c52cb9)
(br 136
(k 7 12 0x1335656b18b19e8493522c62d4f13313333c5b85b5ec2545dd3306f2869789a986286266af92f22e5b976266938c88b59435243947126c57456460a921767284a9a21ca2a4aa8c13144854d06198e5bc57d3315e19d3d1492b53b)
(k 8 19 0x18a42468d774cc9393f2f617aa59762a45842763ca922924e8a90bb2bc525092b450c4a8c73447282ee56a926c82355d01bb226d49d8a6ad617f4cc9aa5e9e94301fcbb0c35ac5112f0dc4bd6f58414d2aec8a7a614329b55e4584ad08368c6886653b2d6aa84d4970bb14b2dc551b205b2a44f4b7159484c30b72344f4ac89d94a1fc6cb5a2762ec6197a1764eca68b709da7a6183f97ac692a0a917652c951361b220c9caf61594cc9d8a684a96e2f6528a1b1e9e82e93aaf85da4e2ba628ad0a50fa6887113449c4cd6129a0b0a7aa585e8f25b83c8c350c50c7b0b721c2dc9313f1354cccf13345c4f53b524c10a90972961166188d0c324c5284a96e1865d82a4c34ecc10a516e978278e22f4b9)))
(br 161
(k 8 21 0x25e478c12762b4518df2ae4e43152125225e9388726630c27a31ca50f627c08b154ad0c204d2b4339750e24897a0b9a5e2a8ad09397a3c8389224789e8619766882f44991e4e86187113e254a917213e848ad9b209e98e2b9332921271364ec9ca9e528638bb23c376ac852a7a4e55f09397a0ba18e528734cd2f186608a345c127136584bb12f0bb484a4ac642456ccda661332ec2ed5b316af83f9462c2548d945ca596e384276909332e628ccf02b894aae6095f15945c31d2f04fa6a45d090a53645b85e8c737d0b)
(k 7 19 0xdf0c73045e8e518a2be9a8294ac8d14bc5e8c31b225c9506f8c74bc618d917a41814a60a5e2eca686716e28cb9063a1653d212921852124846393b55ca6a961be9986285daf60b9af6609092762fe1824785698e4ec23cbb444518bf9112dc222afa5e9990b45c7084cc63a5e3945c8d884a92f4cc6396329629a4bd0b10b1fc25d213040f2294294950c11749794d0f685867a122ed5714629a568df49d3d))))
(k 1 0 0x0)))))
(br 94
(br 142
(k 6 19 0x1071272eca58182136908ea554528c50c15142757b14361c9ca0e6391327e18e99841d491725b49e92b26644ce548c45917)
(k 8 21 0x88856d4313a9092b0a58a59674c49392b1d26f86f93a2da274748caa8658d2142c8f9172264f410eb29072224f4aa89898a4cc41c2ea8888894731456a7a2aa3156513d3725d463cc52daa688893628674a424fc9c84e42f28994f2da5349c9474844bd310aaa42889333154531c47c83851c8592a2b441c7496d28eb295948445d550aba428989e9554441d44851711141caa9132529982ea45c50d554f48595d15a27ab28e94854d27e4e4a298212741cab9332721492aa88a3e51c5e441d114849e92b39541047af61368b83790b0a72b63f94f047b1e8391349c44c5da7e071132839170939823a44f84855b2928399325e24e8997b23e52c13e50d2123e4bd0b4f451511057d3d49c4f91f4e422e90a7e63833e3f8c745cae9930754448394b2160f24fc5690b31555049ca795513e3152127e9ea6628231418aa088f81c545265490711f447d3344495826a7a20e4f495a422e44451339523))
(br 145
(br 114
(k 7 19 0x4e4a2927264608c52f2554132b693b2a65e4aaa3e4ac9a93127a18a47caa93513a4f456a660bb52456860aaa0f6244548c14f44e855caa9824cc7d1333145c93141c4cc2649ea0e9085d8b91824d49093d2720c14f43048d18e1825c84f98a8389d50441c5c8c527a4c495898a668e80f631c7d24e2a44f8b1172ae8c51792ed13)
(k 8 18 0x1cd2717655c9f84ca2e0a2578870428ba1e48886d11a11715d264898ad49cc10ad5544848592f10b24247d39117226838a1a7e4453d1172a44e98e1720a5a428391731ca286397699812a5d89d41c25441d731364acc10934fcb586384a95d2eca5a865242745baae0ad27c4e8c12a42dc709392bc2c25789d02e96e384bb0da2a42dc2ec952266082bca5aae50c9c8a912e31c31c995b4888a49570bb2dc2dd3f26631c55c21cc74448d515090a589a86886d9823a45ca4e6389515b0ad98e9098a0ca52a0e0a52422cc9d98e1c44a94b4e431cbb0638c549d1127e1824fc4fd4744c998132a191f2b44e8a71722c413f23e4ac992962349c8ac8af8c6484b7314484ad15f2c441cb92ec57ca29590bb2dc21c9909908f4ac9fa4210e5698213e256888c109598a274b7132578e14251d))
(br 142
(k 2 2 0x5d927)
(br 114
(k 5 13 0x978930a51729389d90e51c25e14a6089318e2a4514c52343ea2218a4f856cb94846d92b)
(br 82
(k 5 18 0x13542c8391728a2e4898e111314e9c8db504c749c3688512255445cd9)
(br 108
(k 2 2 0xaa935)
(br 132
(k 8 20 0x1270baa864ac4e42349ca4e89815b635854845c8951534c44cd1313123488a0ea0822e25242caf1725b91305251f1175ccb708ba4e49894aae13ab58ab88733c5ed13049cb7484b096b42cc104c85bcb7484bb09f186548569462665784b93355c4cd6315742d1150413e16e264bb15a2d625cae8ad19e6086789f2a42ec4f91731e89a8283885a729e8234174445471260ba6083091a047cb93049942d3d0792b44ea82085a7a22e56a2227a8393e2c4c712b2fa4a44ac8b9132744ad5505ba6288943272226a58989295b44a48baba08d4c44fc8996d2ca42c9994b2ae50d292424ac595171312264841bcc319e4e8ba1b49ea8a6294d)
(k 7 20 0x11122e47c3a4838234a298220e44d3d315270fa074a166f95a2444e845c06e6091727426a60ada22e4d57915d13445d5522218ea681695a1321721330e4531161bc1645c94726a33c990a230a22e44c838ce2e82647506403d264555b425c2e4b69322522e85a608899112b53d0379822ba8b93d1865d86095e628e948541))))))))))))
(br 145
(br 114
(br 70
(br 146
(k 8 17 0xc713f3045d8ab95931455d5d26a12e1aa5d89d8bb25657a8a18e2f49a93f2be27c1bcc515f21c4ac9708f0de5da96898b30d50af304498a913e1263f83e8710da5a4a097a15a4880a64895a5b44e8a92cc304c718a8a80e2488bc9322b48a97a25c4089517615f16c368249312b21762daae2442763884792e554184955141765688f8ad4ecc715b4ccb104889b1765e8953544dca90aea2a5a4a394129213211e3eaae0976a54514528655cb69150de4a857515266569821022c4b489713b2b699915315110a08a59225e895035a824e88126a2ae17a3685ea8a4d4488af93b176639330439764d9620c22ec579aa12a36ca90a595e26a8f89aaf657c5252f14b2be5754517b18e514bf8ae95e4d85d93b2a418c59a666082bcb112e2ec4f89903593e25c5131507)
(k 7 17 0x31c5ea2a3149694525215a8886a85294518e1bc4e8a908a5d860a2a3145ea8229255462a662664c51d05da8a1b7514998a2aba47d492823549493526436c5e85316231c1f4c1141314222255491822aa629314cc1aa2bcbb17a474329411521f46084f8713144cc950b12b49941c31428a5744f8514449a87d1524a46a88895a4c862aaa4c513))
(br 65
(k 8 20 0x2653918a619791721bc0fe619353542aa608d527a3e8428650f22044885893223e608d509f2e455caf09c93a13ab48608fa548548fe92a264cca092f0b90a94940a21d49493b354c318e31407f0fd7f0a60a515e3e96d55cc10a50a53547b0d50fa24aa0a5e27a18a9291e8a847cc30c125c0ce8f95f1764d86193129426c9f0549aa2c4af18e15e26c26c4c925152554b1315110938a909e354bb0d52742eca50bb23c4983784f0fe4d82821da7636c9f09e849a4a608890bb2e4af05d9574943692d0de304b10588de21c294b911e9982bc4fa6a2743e87f1360fe2c4b931d07)
(k 8 17 0x222568632564c8af12636c2724447d0b2474488950e20fe5694a2cc314b111120e1846d8a528a5742945b2ec25414a3e8953042249d13e2a4569aa0bb41c50c18d070aea2ab595f3544c847c9947489972172256568454b93544ecdb1662221fc304b10bb44c49a8a26a44447496ad236c2c4871261fc204d51722d85a4710c61fc1bc9b0b10f2628da2862a48889b2452502945c8a93541fcb58599226083f8f62d29ca2a5149091d0c10fe29454a2607744c990a50774ec4389f444c3)))
(br 132
(br 70
(br 96
(br 88
(k 8 18 0x8f89550c09a4cc950ea143254638b6097176aa8c720ebc8850e21665f424c9552450c9fb6a0b6d2a5a11d2ec63a221762aa47c4b86b2ae2d88fa662b61ecc706311e47c438622ae4cc63a221762049990a24d2509726655c63a6a11f0934fc1cc5150b26a21442d5d0928b6574b755c4fd1d2665789f8930a4a7e318444498af18d5706f126a592e22247cad8af14306f1ec5b0510515150b0c88b69a98e2664d52731452c4fc5c5475ec2bd4515f28a4b89685131c4b457843a3e23d3308f03591e4b84986389323c7b11f2cc47cb709319318ca284d4958c64cca2ab652c4c95e33e25c8755c2f6a5832a6623e1dca295f12649c57922296ab8c741d0d096831c99ae292a1a4d49d)
(br 137
(k 6 14 0x2bc548ab894a162ae5484d49595ea593f0af49c8b87b125274d518e057a1a9498d1551844c89293a132274c52dc49c0e60c642c5b354af14508a5d8c712e8a8ad)
(k 8 20 0x2a447c45d332ec47c2663895f22220c3d87f2ecb70bb1dc2665b8ad22a16eb386f2165782a46a9451155c5610ea15e3183aa5a45c4b4ac91d15aa19254fc4549487522e1cc930499292bc2bcac90b0d61ec5996e0c64b8ad55c1b43f9330af13642c9996e2b48ea4e14523a21aba95e7083f819c6aaea5781d4af0f65d85da224c811f26c9524a1c48689d1a22644cd672ecab89710d31c5690e1322b216e938ac8929aa9f94506a95e25d571573844348893224e2ae42c939072bc4991f29e1aa4baea4ab060d623e4b4ab8ab95e2cc94a2a12e4c8252548991360b61cc670951323144d90e12d1fd3f2dc2cc97061043a2a5b9812524b4bb15f2bd0d0b742c15724a26835972314b70871bc9d15a0a7899a3e598de57c9f89d15223c4a4af9761362e957057147252378812bc32e4a84a5a92560564aabe524b735422a4a82bcc1ada274ae8ea15e12a6a8ad4a416c9724d4b)))
(br 99
(k 7 18 0x42d2503da4a8f95a1dc5797526a5140d14d43a88f50ca285ca4a969624548688981dc222aba164fc9985b25c18caf24e07b21cad2b65898a18a4449304e8c52b620c2ec772c42747906f24c53cb315e2a44d83d8992e50709b0b9136075564898e6314ad20e4f8e1)
(br 93
(k 8 20 0x770492648f8b90c613613616cb70e21dc9505925c1dc3093a1125798a286588910b10854946286915e4549685ca22568a9058a5a41c47cbd94931a929110d795a9988393a09b16c888953145254510d244d10791a21dc4785b80ea4cc9d1bc1022d8711a2568a912207e2b8f2af85112523e9483c9321a20de1c4ad07f2cc548c645c2b4318f62ea24e1072bd3324a5145153f11725257d2d1454444cc6050d07f57ccf893a9eba8132ba96d2524aca193f55496a3e318538ad1ec1a488854a5a47c1fcaf1674a4b712d1a2a592a16e51caf94508f8f69f91715f0912bd2720e2f657d1144cd504395a354e1)
(k 8 26 0x25a52c9289f93e24e1331ac7f2166a82d84d85b826cd526245451039aae2526a87e628204d52b45748a90b18c3a8f215a4f81e45113e1d48391213116ca909529615a049574bea266a86a8aea2654972578628710fe1ac4086a8a92e48509f0d52bc3c92e26643812a6a91d2e499024cad28a0d51fc5792d12e27ca92665c87910e5649112923e1525c96618a09589321a5b98a25d5725a024d4b0fa6297b0c6264af25a147042b261f42155d42cad94b3155704acc50512dc4c95e9f84da3a2cd252862be1b5110ab8930fa4a483899a222dc548992bc951222b4b1057cc51e45488112229c358b305796e264b916221c9d056926708d1))))
(br 75
(br 106
(k 8 19 0xba13227d4b266628434c30754b48592a12627caf0952cc52cad2a41241e44a98a244d10af09f09484c89127c0d83324e42c264b58dea595e18c6b0f65c82ba5498a4a42bd0b0969729587b0a926c598c348412a5486b08f9326293a0991221dc3fa9630c244810ba18c3d861826c938ea8694b09a17430d5f0752745684894509fabe4e8f660c95061a664ac2554b24e909760d109915d4a4709331f46b2ea04a4c352c31a5a2eaaf87b2423844092a25a484a08e10c357c6287b1324e8548af92a8684989d60c4b44a4274538f61f449c6f1c225a8582bd0d18c950948ea0d6af89952d6709687b57c21632a57d252c2504aa927254688c51d470ab225a484c690d0a18ea42c4ac6f0f64343e8e125452d7d1040752542a4b94a4a489d1c205da5a2a45792a2e55f09514e3850d174c1)
(br 98
(k 8 19 0x16909d15a2a43ba0e4f92b02fa5489295aab91d27d1110a26c4787b09d2ec0358ee21ca952c8994910d47c4e4851134449910738447c4fc0d6a5a0e21a1b44350755caf0478ee47c990f64445696205688f1262be889621f45c89d1ec9088715215747c27d11092a225692742c998888b62ec4d98e02c93f11d444318a58ee5c88f1112a444c8ea3e4c8951362b45784c8c18d894b5a4908b598e49c99a3a19452449927256474949352ba5150d05b03190aae82da1a0634353318e2a421c995f413cad2c4c1)
(k 8 20 0x4f86197621c57c8507f2e4194991274e49d15244424e4cc9a93f1452d2af852d2d4345492a1528992125225a4a42964dae21ec4384284a90d5c4254870ee4e962071494938d110e1647510d24c3e8438b12264845c932608304548b914b21cac825aaf97126e25aab8afa3e60896a524a91130d1502925892a2bc4998230c8e92d1a2708438438d631c3a8a59661ec1c4939252162ae24a5554311126c4b5273042b26395124e55431d1d126688638498c74b5290b904f95f2e44ccd14b449a6a1273050d2c44945d93526455c18c37933176344b1384ad)))
(br 99
(k 6 16 0x628c124a438548e127204948f0cead8b618a3d98241c888bb2c48304198a9086289913e47d130c12228a8ad)
(br 65
(br 93
(k 8 18 0x13209b30c969152749098218613a8a8a90c64848508684345d26a056839110394945b30422899242474b708f90d1215744796e2a43d83d93223e8898a11524a4e89298a5c82643788f0f61c49d2222e4b109d38429c4fca78428de2668f93a1a4274628b912a57911079063186282114b726a4a82dc5d0ea4d8838af16e908a713a1bc3da5a2ce52c26c18c951323f8a592223e0b647c9a84c90abf94909526c5384089116e57af62ea52c4c83a95e29d33434d5)
(br 87
(k 8 19 0x5624c3046245b0c61ac9b860860af2b5a2a2a4908ab96227c8583055713e24a24aa59610c14e49313627226e1369c8c6494a592108f13e26e4a90d55c2725049b11e2d85b4950632c490a525b83e91d0b62dd110444b12424f8951262baa984a4ae96e26a60a9623e26a2bea2aaebd85ba4e8598a0359521f9770f225a136869210a9926254c50931f52910a24413642cc13442544fc9360c4843a9022ae2049fabe2be314408de2262549093e0c52be359211222424d8252a58b60c6229372424a82455d25a8596e6a81acc4a1a126ae92d1027088686a98a4e8b391109f12a0950a29152daab89507d4956b1ac0fa94a165b98a15f04727c90aae4fc25889a1601c55f1ac9f10a2454b12a6a8ad84a86b52c858caa621aa928b14b42228aa3a274b9)
(k 7 13 0x8990724a4e83996210b21a4c96e23e162485270fe4d821c9d27e53847c9f98612a5c8b70c113252c1ac3e96e2e42e521025435ad661824c9692a5b8609369f8e11fc26c3542644f90a24c24cc11fc8888f31425424a6a93f0bc871242968fe0993549d06a8fe21c4e89f4341624848893e62a66ab870883a5a4c430cc549ca9)))
(k 6 14 0xaf86886087f525270bb2429f89312d1752eca906f25a9984e8b124a4b41268382d92d2c50d0c55642dcad127484af0428b724c4793f1a229c6a8c315a27e6084ac93152058aaa51495133484c11862d89693549d57)))))
(br 99
(br 138
(br 116
(k 4 10 0x9109785b24c5387b25a29e6085c9b64e8ad)
(br 109
(k 4 9 0xc230ca526e4bc378af30420cb9)
(br 70
(k 8 23 0x495572f429d2726617a6281bcb909d2f41125e8552b43e8a781f88f29407b07eac95729652a3e14a1f4858c54bc3798204748f09290a4d8188fa608552943389d112244598c2438930bd08521c9f09289284b03481f8c6ab8b615c97831a1621cc12940fe608b92b40aa5684503192f08742c7d0c224c4e9822ec3797a1252f45294e898096aba3e9414f44f5130ca04d1f477096ae24ec7129205b0c625e268fa1945047707d26cc509715e5693303d90e24d173044288f13e494274891522e8e1)
(k 8 21 0x12509f0854443d88f3146081132a4c120c908b930c24e15f55c1552f04daaa2a42c843a5e2449c89d0ae8fa96a7a60889222222628439720ac8e23043d90e1fc5c8c525e38489a4a4197a29456814e3191f0ee1f46283d8de2444f94a4944088f0bd8688a642c9994b2b45489280e23e98227a688f6030ab2aba2223e1824d8308c50fa13e688f60b6858bb062936a5a865290e23e23c43a2614f0ba0fa27aa189d90a2d89ead642ca50f64981fc548a187b4f447847a266091130c15a4fa4238497))))
(br 75
(k 7 16 0x1d2b291115710b27c4445b50b63cc509f11d20e56a5a14a3444443da1a3a47088e8689111863c84f51d07b0de8696236c2b4e957c1bc2c4908f6628a586acbb2961e50724206f2c51112636d4f49c294629131d25aca191d4fc08390b30441cd11b63a55f49c4fa722be41c8e86d91e4b44f93f4cc9291f)
(br 147
(br 70
(k 8 17 0x538851523046889e0ea5693509a9454349905d15a62831458418d2f304ab9172860c6888ad13d1828e8ba5284b47091d1745149798a2b65eab20ba1328589317aa58a593d04ca1a25e4293d0fa1544347511d2b44742750d314bd0af0a92f4c103183b94124c8b9821ec538a910a1825694a384790630ada8a214bd0c131452ca505ea5e294ab9070fe4fcbb44c13225e16c8f1334ec4bc31aae15a5d83e82f93229c7b4341822bc96af225a0bd1f4c15742ccad0993450b08f45c10a2664ed4521625a68a1a2b4304a51721826289ba3a888609110d14b5431891c22f44745508510d274b4855344345311020e62e4488a798256857893315072c44b441c41cbd52c20e4793f4ece9)
(k 8 19 0x304276608992c50d05d2e46d9391c23a48b85489e93923a328c11d20fa899110a91075950d07490d5d44c8aa1514342c423d2f2229691d12f4e4474e910d1114b45c9212261729e89e9824e441d3111d3a5750969394f44b4b4a1a172abaca428839292724bc25e3ea5a22488841cb94744453101ed754b427a83b4a13a29c99a5e0f24c8968c310725e3285530452c2787b5a444513434504e9514bd04e97623c6084c97203c932499522bc70824c2d83c8f6478af2c4c520c528ad))
(k 6 15 0x2ec898af23a55c2669ea226290725a3a41334453d13f4e45451d11355c7492f13d41c3a49ea5a5e8e120c314a59572169a8ad))))
(br 96
(br 144
(br 75
(k 7 15 0x2ae1869d82545ca761c2ab9651d24e893a221623848895a2bc444a78a920e2c48584f06f1324788e95e23a708aba7e454c510714f27e2e4ad2229686289d17213442c49c932764453d09d8992cc1fc9d11e2165398f1f44f4839554b42e452c998db1f4ab89d91520e2e885a5a5788a93d4fcd5)
(k 8 19 0x15b4f5071071552f48a8c52724bc36c5e8af0c54ec1fc89a969f8a589f91720eb299d2e620e969111cc4ecb291110b2bc2bc618b745420e58452ca894728a5d430d075f4268be8ca504748b29611d2b4a7a5ea4e4186d84ea4e2cc4d4c51aa01f5555749a96114522ab68a720c4c95e4b4296aa97a2b5570454b92222bc5e84f4c318f454a091107f5fc5792f0c353c83841c899572764442ea8a4d48e92f1724c92a1aa454538b11362bc5e8e227a1328b8d503744cc520c569761591614542542f56522a2e46288bae64ed3d08b92a9689b89ea0e2cea792f444749064d45684dc889064fc978e947533))
(br 75
(br 171
(k 8 21 0x9d8bd8968a916c9509520c998bb0bd8fa0fa1d8d157c8598f07b0cd8b6a5a2a45692a275250255252823189d1849990b5d409291a4a90b266baaee1114948f87d06344c1fc1f5131762790e0fe2ed4b11f07512b57c438f609a0ad254a718c9983f96110a17d25a4a8c613c3c8871490c6a78bda3e2bc2bd0b495590276bba269f99f21669ca598f29e1ac8f88715e4983f89d0aa2a43e83b84aa22928d107d13a5c83e8ba07f2544eca9216898a78bb23e2cc4e92711e4ac85a96618578548c316642c5d87b1a22bc790c66a8b59d23842c25648d07505b0fc3182ec7f0b62340b6268c64dd252944389d8bba6a2beac8548bb0fc3a8874cc0c221a3e91a1ed5d063c7f1f45989d30cdb)
(br 153
(k 7 22 0x4a852852d7f27e2fe4dc26d3f294dd81fcc369c5fcbb2544e4ba95918c5ac8106f2343f0a619c478478388c63589b8c316626e318f225206b4f4a5abe4ec2a43c9866a88f93f3a409da3e59c4187e52863166438e108f13b5fcdb)
(br 189
(k 7 16 0xc78584888b091159c654594ac8db4ed435fc7f49c439771270f624e4b4619251fca296b16123c88abe16c30ebf8bb08129619726cb58ad286087294bb1fc958b31a22446f09294a3d821c3b2d62cc9347c1524a8bb11329c628ad0a91264b429c6304da4a9d86183a9261ac3194111ebb891089a4a30c0f0968f62a45ad3b12d18c4b42d986af94a0afa4a244bb94a4681154b0794f4d51c20928c25288d36d3f)
(k 8 21 0x5ac0783986b1b6bb82cc8719f63cd384987315236c5ad9f5dd4b06d8e623e2945695d03307ecf88d21621c378db52c53abe1b61cc52436ca5abecf8af8872864ac3da3e2924edc361c4fc4ac36d3f086a9247c439110decf94a2cc478ad14e5d81eca71b62bacface1664fc4fcd52ea0a518f5fc6a88f09aafe598ad52c31492976c686192b2ce2cc9f8d550c0dea188736269cce9250a65fc3d8bb2c2c39111c2a79370ad14a0e6c7844ca527626c6d8b627e2868f82d9863546d89ea1626c5c8b352c2a242d771c22163795f23e578af829c8fa869f88f0f6384bb1431b644c57d8f4dc9114f1675fc50caf89d8db2962ec166d884526e3fafe4884891123c29463c7f04e122afa7e1aa57a4e29208998629d492ca9f89f81293f354af14b15f2cc57c9eb1e3a527127113296afa761491615cc9c9552769ea6e44545))))
(br 70
(br 93
(k 8 18 0x5f49525a12a19b2224a94a1662692d0a525e254654942dd13092a661245989b12a388494952f416e9292f0a54b45ea1a2665c8e11b6228bd87102946b17a3f8911495142cd2752c525170528fe2044e84906b2441dc598f229e45c5c8b69e853cbd0fe2948714f07725a63c408b352d2f08716e2bc5e86288726c2be5e95a17a49c6a93a07723edba5e0635e44e9021362be2be9797a59a6636c6f01945c88692a16e2686715d2f47088a149254550b72046da4a2b557)
(br 87
(k 8 17 0x70857d9f2161bc8891f1372164445987353c9524e0a0a7e3029286f4bc4944fd2f4f412a24c29e27a16c793b52d4506311f26e4d4b59252544d46aa7e1aa26a5b8bd4bc2544d9669982ee57c7d16c494bd2163840faa790b2825b89da6605c89a12a498b716c0c65289697aae16620c14c598ad1749114b0a78fa505450911bc4bc1c4910910ee6d54b1669280fa3144aa7e498631fc254b08730b315f16c0934947f634a090b52c52545222c381bdd116e3849b87f0bd2cd3304b10d5148889b49c16c3e84f18a1dc298b30960fa42d0d15a0958fa2d83ea161dc56a4a4cc05a4a8c6ab8f20632568593b05e89d8c69f90b04ad612ba2829d8c60c68585329647d5716d1303f85224a2a89faba12a266269372a20eacf97355cdb)
(k 8 22 0xd65e85ac9b95b0de5e8fe26c9a83f9520e66d9669986709e20c478a51260bd1024d98703e36c45c08a4aca926e604a488b8f636d3f22205285ec7d12d252528bd2546b4fcad8529b642c3daae2444983143b8a64e84a9352d647c2984a94529e3589113a598fe0fe0b91ac9590b1b65484f25e26c670730951ac6d8de13a26c3581f53f092a7e55c528d615904392a274b329e9985147c2ce3591f0ec4952b2163fa965b836cb316e13a294498b31bc9f8358db06da665043787d12d17a4a96616653c42c7d24c4dc8327e1b65285e95a3f84fcb7053d575e4858fe1f842cb72664782742821523e8d636c3d96e2b4479171fc4185b93606b26c568b324404a936a786b2dc6713d27)))
(br 65
(br 93
(k 8 20 0x16e0592950d2445483545d26c26cd11b625e1ac8988b8b71743d87523a36c408e211329c8f09b1526281bca521c0771fc398a910e47442986134578439a24a825e8691727a0e2688c32444784294e05d4bc9b10e0e25485288715e4a97a05492a272186929360951021dc9b34448a7e14e16e04b4955fc3a8db0fca50d23544b55717a19cc31fc354528a897a97831a2ee99887122bf87b2ae618c547c1ec8f03b8abace4fcb714a29c3a95e2d845c4384f14e528850b651410e4d9272f4ab8e103aa7e23c3791f30c1546a8bd0e23147b13f36c9d)
(br 87
(k 8 20 0x2be69416c712f457d930bd0ac938488d62ee44c978750d613d5dc9397a4984eca5aae24481068d7f55c3887727a13c9f9272d652ca505b05b24c18ca50954cc4b031aae4cc4fd3d057d3329438a7656c0868c6529132beab8bba7e1ac5b13f52c4b49b13327e12f44c9eaa252c4cd272f57906b04bd674cc4f5275e46f06293533e55c358914fca283f8dec7805292a4d448881126b584fca50ac6a8d63195b099a4e4da6e3842ce55c5b25e44cb5855d6714513d10a344968bd5e43883e94a1cd3f1ac1384bc93ab63b82947d15707d12512d23e3e8fe3453f05d1dc5b52c49c9694112918a2f421a9f91f2545b0e22ce4fd3726cb70910c655d0b)
(k 8 23 0x13a23e4dcb38bd13b07906f13d30c9526c748c545ca786311e09d96b0ee529262f44f4e907504a845c9293b0fc5b26ebf87709555c07e2a5790eeb594a1526a83a8a50d64e8bf95707d57c26ca92f4c306b23c6da7e03294a0c42c8694fc2949312215f4fc9d22e1dcb91fc09ea7e16ca51ac3b89109e89ba2eaf94f56c294db12642c4cc47cc512236c858871cc08f12a29e0fa6185323e5282e47d594a4a7e3f89b25ea586d8b38e92b25acaf94b23e4bc9f86b4cc49aae12a3396e02e857cc327e5e92509e9e89d17255c16d131d23f9731025384785e96e29c17a524a52162ae13c9f93730c44ca718a36c7485e8e926c4dd111fc344a48a713d30c8990d1c236c4081bc9b2dc274b90e113a2f4a919d27)))
(k 1 0 0x0)))))
(br 70
(k 8 20 0x22e0c44e96e92847c9296ea192f22213a5e84d9220bd2744b8a508f24a408910a544414116925e2d2388b60e218c59a661fc7904d8761c4899225e83898f10e5295a22e24a47c494948b31ac4e8888ea0af1c4358c50ad104bd04955f47d890c52142cc4289d45c7904195e17a358650ee06b2f43c93625c5282dd4b4a43a820d7945c1649d2440b614a358359666247913a449aa378a911705285b1ac494870ce2bc4e889922378db2e4125574bd03c83888907b10a288b610a9987f2f4144a92b41594ad5727a24a99a22204274db12205b2b444c4353d2444489d1112262cc4e92f4942bcb908693f0672bd3b25e6d9aa538e1)
(br 65
(k 8 24 0x2149b06193619d2510213922e1229293617a3796e1ec4789710d0911bc0f2aea4a16e1bc448793142444bc4887125a8886e18a6194a1125389293a092a7e4bcb702e8ab8d24e442871112244b70ea0f2244812bc4b87b15d29c4384393a1362dcc30a7a7a8884e9b668810e45c6292d27a27432a4a2544515d29c618db2a40a521438a2214a6289d2e4708244bd06897a1c25284098a2e82282294a25c2d8d609e2f44bc6b1c44bc9e87506b25e688628f64e815e3893f494a494f23e18a2f486b4a59c978979a227e9e852b1e07b3141f93a3c868868a6a2a42f4b72ce1a2578ab8af96e53828a5e29637a26172908538af94a2ae4e93b36c09b0f28681e49b3146888f09129c53c3793a2e4294a789d1ac90a7a2b64349c95129e5256745cd5)
(k 7 19 0x314a511e929392420d2688428d125218c811210a5255110a705c94e9083a8d62244f4d112130c2942242946f27457c2f09d564598688c62ae14357c6f1c44f47b17f484793544945689d0ad3146890e0ee4948893f36c7092e2f4978b7)))))))
(br 150
(br 82
(br 94
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 112
(k 1 0 0x0)
(br 75
(k 8 27 0x16711110e4a445a7a85820a96254df27e2c49992711106fa225053d10b2c49998e28cb921a47409893b37c21c31a4a4a4610df2a42084ec859be23ea88e231ca09722b43c9111222c421658a4e36d070ad10b21c51a2a05c9072543c9be17b41cb10ea454c315e058a3e444c32a651c6d92b2ec16202b48b0a62f89c91eaf8c60ea8fa160fc6ec6f29628c42c9323a16f050c3c8be2721e47f18c046a56c6aae26ca192aaf89329629657a160fc37818c9ba16b58a34541bc9d8359290c626d5f41c01f8b91368fabe4dc9f81fa6618d42c998754ac23c3f8c70de9d88585d49d1522241c0ca8596261842c9bade63c4592b05ec1fd2b55c4dc8b0de85885a820fd5f29e4cc871b637cc112713e51c37c4ecb6a0e2549ca3a2a44891f2a6444588db15e2a60df4453b23e619ca15f454d1)
(br 114
(k 5 8 0xf6454958870c726e10e27c49a628892913147c2ed1d)
(br 111
(k 5 13 0xb884290e05d10e9ea224944a9721e42e4a915a2dca0861)
(k 8 20 0x21d5f0b745c9d92f11e03b5ec43869095a3e11e4da2e518db12642c5b44385752515a9d856a1a2be24a4383ea7629cb902da37a768884d85d09d10a4391130517146013625a5e438930f660a3e09a45c4391f0364ec5187724408f0f637a5e2cc3181ecb32e45189b056a5e2b62b6b997b2c68683595b2c45c84d8429822f622cb927692a2e2e645c0c15cc3055d0fe51d3b2226888b8c12225c9370a5a0e8e860a2a4991f027abd972928911521e412922c3e88511e494c114e45c448458f25685689321a588478ad0ad0ba60816863252838478852c418231a220b612522c5392f57c24cb125252d573450b49cc708b11728cd5018c4ec4bd0d4544bc8b42c8f829e8398e255291b66083f1662dcaf09e8ba08689d95a6a89d9334bc448a312a8b81ed1727628cab90e0de14c495172dc1ac4489544414f07b21c97a2226625e889aa25517157304b91b68a84e96241cbb)))))))
(br 70
(br 108
(k 1 0 0x0)
(br 114
(k 7 20 0x41d2f04ecb1126378978932825388b0fa638569222224a92b25249c8f91d22a131444d512536c2ec54429c24463907494999621a4ad09b0851d4064168412c4349510b6a7649d791c4136928a391141caa88f2a23e92b2522b21c4a084dcad1264ac50c4fa5e48a2a0fa1a4a88712242b51f12f10747d4923a5e84c4d51112f4a9)
(br 111
(k 8 20 0x95a125b92a6890b051216568b318e2961a22965655147c928126ac9a28686893b5042aa2bc5693b42c525812b24746891221a8897a12b24a1e4bd03c875252544448a70e2638952b45789727c42c208869aa5480651aa59ca58855c4958e24f427c929593445451f1512565b8a88538590de9e80c42893b13b5153d27c4f4b717a88a160e28e9720d135413a26c59ae28f88f95a2a41666897a0bd42c42cd11463885ea82938514bd0d5125504a88f2018451d2523a5ea9624a9d93e17a8585e9262544b8a309d2b218cb597613e6a89d966688494bd2a410e5e88eaa23549e972838e9)
(br 132
(br 112
(k 5 15 0x25633c9988713e8693d23a0499622087110a52c548af13e21c518d52b4688bb)
(br 106
(br 179
(k 6 14 0x21a5d8518868519a22e4c114f2c60de2f2afa665d86bd333365cc9bade8b89992e1822ed3f2ae14929a8ba4e0b743460a9615218293a162224a4938ac99e63caf)
(k 8 21 0x2542564a8830de0c20c251a3e26247ca91225d8b903085da564a4a18b914723e5249aa1a25c2e52707f24c9512b0949468f9a2608998bb1111828b8d113e1525b92741c1824a8bb20e4c4af06084ac8726e4fc5796b16b534b747c4f89293323e1764d95b26e4ad4706311f57d27023ea08f25785198267ab2005257aae49c94982164348610e21e4688892543589113a0c1564a915921d0b14d21a28e43843844a9a69cc78aba5213354d5f0512a60765db361761822ecb712ea3a3e16e23e28cc124c16e06d2e4568911ad1f27c2a4598ad0c128ccf09f16e54c2a4cf4ac1824a9352be0aba524a92b2dc244a311f33caf09885b84b14d252499820ea5346795e2ed1f0aba3eafa4e0951723a835a2a4a45689d0972242bc611572e2388359221e4274d142d4b))
(k 8 27 0xa996e5684a41fc870c656a0e20e9392b2ec49847cad27c6782ea569764cc51842a9a0ca88a2e09e90d2565895a27a12b2a4ad067a1a0aaa1aa389355cb10a9a4a5b85b849cb715aab92a45c2a6af92753421d4347c1165194b05995a26a3887d0bb51426ccf2c428c57c569628b822d0d3442ec8b92a14b19e5ec33c93266a3a4a09e244a096e8398215f22e4f49594b24e0cf5c4438d147cc113e4d49d02c4534953044f88516e23ea1879222568894740973044f89515e31c47cb70c745c5d8438c714e2dc499625697211145c4f4958cf86b0ba17b254a30afa965c84aa7a21c494cf21a45d1f0a30d621cad3042565687115e4fa2a03292526a4b8a929622cad00e62869289124e47cc7127047a4a47c9e94931c4292e26cb10fe568318e218e3e94b1162a41ccb305d2e4c11262621c49f0a92dc16f25cc11164a83c89d2bc49c0ba9621a45526a4a46098e3988b12a214a58913450b)))
(br 93
(k 7 18 0x3789d9114bc9885895f5644953d2f51717228c708388910711172444bd0d2aa44445d3d2f44943550d2225488892a21a13f0a65b8971161bd2515910d5751706f4ecc107b08ba5eb59112762dc23e21a9795758c8e94b28611f24aac8631415ac88a662a29d8222af8af27e55d5927659ca5a5615945c5b94b12a29d272f4ad021ca706f22256a2e5c8e1454838db)
(br 81
(k 6 21 0x8e90d5ad1f0d20ca0ba8699e49c33c9313a36d150b5a3e6a91111f0fa5698241c47cb108b9266888889321a0b721a36d1515a23e33c933046a9d238422c6a8c712a4444e9071c22c4af)
(br 99
(k 8 21 0x47c37825cad0a995a2cc3e8de2da4994915e85a4a20ea781ccad45c12c9d23a24a5c8a7031845c42a5e0ea928f225ea583d82753b24caf82243e8f285a0e08528a0960b6499370a74452542ca786f09327612613a478f642d172c48aa4e21613b45c4ec41c9317210a568de12617c9b87f42c3e81bcad20e45a4e0929264543e88a5484487d26c6b08ba2a16224d0b20e8f855488a2e1bc4e90b21cbd11d01bc7b5ec5ec45a224fc22d072965e93522a1521c4c0951434e90114710538b31263ca4a4d445c858b8926126ab8e908329c8505f25e4e84ea3a589a21111543889d09122242c1ac6f0ad47cbd1d24f8e1)
(br 153
(k 7 18 0x2be15f2541665b8af4945c8ad56445a3e25c2d64accd97b564cf0569362cc5ba2e17253cd509589b45c458d50bd1524bc26cb30598fe3584d8b60de45a3e13656c9595e25c2bc12e8fab24d426cb733d6304aa3e3a4c289d1728e84ba762ae6d8e1)
(k 8 19 0x10b23e3622f42cc6d8cf91f2bc3a48b172ae84d8d65ec2cc5b93a15e36c2bcbd16e2e422c9d52c36c5992e17a2cc2f418ce924cad022caf2b4929171722dc6ab1a48822c6d93b11e2cc29616ebd8854949a84aa9a4450b49c11685ac663467caf0af16e58c52d274dc67cbda3e0f23a51704b8e949c49c8595a1d28b89d085a969bb623f89392f15a0ad26c5ba2e25e0fe8bb1a25c16b2dc7d28224a6788b08b45d1f4fc09722c4285b42c42c42d6d276564708b95740934bcaf27e19e2552b17220ca493724e2cc4ba9e05ba4e56ca792f21aa59a326aa08a5824d4b1fc5b8db25e4fc52d27059a9624a4a16616eaf87b10e25c92825d5915a6793514b50416eaf93516c97a3e0459d25790b19e36c4e8a79662965b88508b1662dd1f24557)))))))))
(br 75
(br 114
(k 6 11 0x1722c48f89b8a7a8652c5c91f0a9454c31071b20f26a8f628e2c4619261be4dc568af12123e30c8b0d61ec588b327c30cdb)
(br 106
(k 8 22 0x47c0ca838b919e4ec2e51529220e3889aa1a4ac9385482e5574840ea134a914e0731d4af071274194b94942e5270915b42754909110a86a16344c1016b08724d4b2e44d8a094b1260ba1d9310b661a3e0cf49456ab259c50d212a42be24e52c43861a429293115a5484a91212608711f25290aae4c421c9aa9633c579521ecb942c05c9524986f47c5696615922c495210f62664d88729683847d4b344494598ad2923449d0a482b2398ea0de54d491111ec94a161865c83d89b55426d072542e4930b933c2164a57919e286aaa4212a8688f92b13a24a8593321c1ec439a26082d6304af8d10f627d4713633d1f16651863450d3317229cb392130c136136af93530ca5a0e23e3d92b24e5da1205d23e1410e24a898895a425c98643410e5ca2210e4989f2a44447910a21a2d64ed072cc2548914e28c2549d15e344df)
(br 108
(k 1 0 0x0)
(br 112
(k 5 16 0x9e8ea5544dccf26a2160fe498af0931ed2513e274548a34245c8871a22ecad)
(br 116
(k 5 18 0x15714e9391f14614629d332545687b10e36c14e939266089995e8a8b11a20cf2b521)
(br 104
(k 6 18 0xa584d4df4ec4ed6b1624f92922209537c598c1176a382766f8bb1821c86f1264384fa3e454a992b0c133c0930c626cad12a18e58a3e9386388521a09d47486982618db)
(br 92
(k 8 18 0x2122be8884449f2a44846924e2bc4a95a21461821c9095a01ca2a2bccf254c105d13b1514f44ad310e24f894a9627a4c43893b1ec4eca692948412a2421a46527c4ed110b62148737c13a4f92626e51c3292524229c429272c42a48a82be8a9822626f921274304931462521944a8c7141454ad00a50b2665696214b2b4958549821ec8599e8f81951d24a12a5482e8494a593b2621c40ec988ba8584844aa16158a311d2423d8329166f84848b12a8493e23a4288488495a588618c724d07)
(k 8 24 0x29c6f0ea21c9d08f86380ea11e42abe638c618e1f88723e16d0b09990e9095a474434c32c43e883816c6305d24490a160a595f47c5d9352862be999372568492722242c3a92110b01752b2869e84d83a9528f87710b49d5f11e2ed150df20e49caa8b1474c309ea2a2bc9f94f26e4cc9391d1be9d92a10d05383a91f12a84837a4256a164fc8e96210d30cbb1463d8849292764fc318c30b14348e82b4b141c8a8750fa4985484e426a2c96d2aaa982c91f495092f6212b393f10915e1d89c89e24a4a8358b124250c6313515e4851121a5691d04d24e24a5489a95e15e8f8a30790d62a45646313721c8f8a31254fc1ec4f0488de21c95266568859674351533c41cdb))))))))
(k 7 22 0x97a7e4f485851d0d0304750a92dc4aca311618c5887b16c6888704ac87146a397627c4dc9398617649c678c31bc23a9b94328e55c51ad65682eca90869525b8a715a1524388b18228c4e9aa15e33c4f8891a227a618b113a85a120a0a2e4fd252da4f4494af23a5e8d9))))
(br 155
(br 151
(k 1 0 0x0)
(br 75
(br 114
(k 8 18 0x10e2d615215a2bc6b17237d3b02b543314548df22c3d93e18aa984c91a0378f62224c98a29cb114a36c4944948711f10e4945c932146444db0951b644ca391d17227644487294c10a31721bca994701f52528d1114e2a4578ad13e6a86d9430c65ac958b92cc23e27647c5b0d5245150da1829a94526222a9488fa2610a9c88a9392269085ca3a0f647c4291d494272899320b110e378a716616247d4d1521fcc797f16353c36c9f0d514a2647d444c3)
(br 111
(k 2 3 0x2768f8c7)
(br 108
(k 6 17 0x4f84fa1624ca395a1352861fd1501f4c1494a7a1651c4fc9313e52822250c928674ec3c88b5fc9f83589f94622c9f09f51c27d0b0ad1bc6098a0c1494b311322a4ac458872be51cd1)
(br 132
(br 133
(k 8 16 0x274b908895e21c2aeb394b304182889270b92bd250a924c5988888d2c455c50d1f22a638992b419e6089294507e27c568b5a225787b0b11112642bd251110b11c4490f61112a4678b12b447c578b615e15e0dc4ac5b33c89858a5210e8f85892660aae25615e2c48889215a2da4e11107e10a5884f8611862c4a955c3394313a1ec6d01742c51147d5724e10e47d6f07b0be2d83d89e2de3780ca2753d47c9314109a2ce4f489a2223ea489327cc731455c608ab95a708314af12b30c538b30930790ce2cc03d5707e578c352c2a49504384d2925ac8aa9618c2964456b254235293045bc5494b59cd5)
(k 8 24 0x157157056aae62947186928a329215e13e13e4f42655313d33c618319522bcc50791824584f8d6b58608b593d09f51c22cabaa62ba6198a544a1a9614b2e460a9a8f8608c32542d62b433c618b10b1304314b94951f2744cc52caf9430ad2e416c4589918627c3d98a2d66359b47c0a318651d6b47c2d8690a324cc74744954506295e4753514b0f613d5ac2bd8f33c29631267a3ec182d699a7aaf84cca18952968f93e59d1509b19e0ad0cf3151f2a64549a86f52cafa4e15731430c15e8884c8a34f463915093304c5051ac69aad628e2d8678f6898938444b59829e8af0c355ca29154ac19e18c26650c1586d26cc3067936518679262bcd596b13e1820562a633cb90a99526084f966a58d61463da3e4acd5))
(br 106
(k 6 16 0x1912aa14b1414fc21c498688a933c5ad4b5ec59a3e166af847d3d30c1169485794a24a3c8b316b24e26a4941944694a1e5574f50b0cf2beb383ca4236d150c88a52d6ab9674ac1668588aa7a534959332ba49d39)
(br 99
(k 7 21 0x2b5112429293d0c515a8e95149c4e84ecc11392b2568db29638407e3d8888de62a164cc9f82769086f2d627cc5266295130a509b4944e92114b42c1829d96703f28c61c8590e484b909f02ba52d1f3044f9570ba5289d29e9d9213149988f93d49c08730408b494a52d6859334f4b3abe2768980ca5298214a2e513125344c31b638515)
(k 8 23 0xab88b54c8894523a498aba766285c99e3a44a8c31b6898ad09496f42c9993b052c93afe4fc3d98622c468932f655c29409e5b49d87f55cbb9272ba584a6a6a85a7a12613ca30b78feb389da4216b1869ea562ae2ae61855c5188d5242de5fca54ec7f0c347c294bf90b24c52d3f15e8988f8af952216578a714648452c4e8bd9464852716b1a22ae50d4b09328c9098a12728d130bd95729624e58ca58fa8f83b2165688995718c42c2155d0de26cb194b1465ac16cd10532bc0b6ab94eb38bb98f14b5ad3f11324e27a88a662664fc939a724252c4cca30b5a7aaba56678e113515e6da2a0a592a14b5ec3fa7608888557c6284f55c3781bd4f18aa58af42c22c8588fa964fc9599e19e24c1261daf65189fa423846da2a47525)))))))
(k 7 24 0x1330254575572dc468cf1122424942349ca3a4295e1256049f08e982a48499320de2bc9d31433c5b85b24215eab99d08524ac089286d4d455c468c08de194c50c5274ad0b710a2c49109d09c841a4a5b93f28651cc515f55ca30871290ea4f4af146234a94244ed171171826c88b97a14652849d573543041821362b52525227caf314488a91576042bd4913a3550b)))
(br 108
(k 5 15 0xa54a5171364cc959211392ec4f8ad12112a5843e89e98a304bd0c5534aa827ca9a7a84935)
(br 132
(k 8 21 0x4352712e4fc9090b10e1864fc4b9261f44683f824eb2a1a6190a1866784b9622ec8e8c506292127a435652ae4e8ab88f0fe1ec9f89f28c21457ca327a2c449c8693a23451c8752428c1bd2712515a0511fc952424282ec6b1462b4908d214e4f4478b70cf48493aae24e3d84e849d4728a5049e9292562750d15a55cc304852555c6a94942c1494aca308b12528c484974fc9491d06f14625c4584ba7e1fca78b749c3550b24cc1062aae1e43142052512b27459c959252b43156b2ee29aa982d8c513a214a996b2ce28c4953308349d572dc3369986f2d683862a7e26641c9293f27c2c49089ea7e10d4fd2912527a4ac9089d1532b53323a6786089c842a8a2ae9e89ea4e6289911e344a689d42caf)
(k 8 17 0xbd09d8af25e5689e98a4ad2728659ca7814e2dcbd49c214bb1435cc58c9d9530194ad17a92a7e59c15a92aaa53d6545c1244097d03c9592ba578c312e0f240a4aab80c549c93494b392f29e5654d1590579412545497a2dcaa8b951424ea19390933151d0bd11d3149d16516504aa164bcaf2f417a9eb3a2145c89f92714624e579331414bd2515321619e54c4b95aab81c49551449d730bd2744fc33c8591716eb285789a6e424d550af674296858cf55c2644ea8a31e2748523a1262bd7331507))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H3.result
