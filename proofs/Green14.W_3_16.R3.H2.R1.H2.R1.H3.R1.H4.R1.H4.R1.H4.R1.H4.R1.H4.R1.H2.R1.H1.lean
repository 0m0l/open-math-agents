import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 116)), (Nat.shiftLeft 1 131)) :=
(br 114
(br 133
(k 10 25 0xbd1564ec2e48f4dc4dd4f12950c52c8a8ab8c2898528b89514549f853abe15e44d6912922a4782956b2ce90893a6e6488988f2d41a463c9317a4d82144f0ee27e1c44895714a3b85f2762051d0b493f1dd0d11a0891dc0ee4097a234ad8d1276928928d612e10a8e9069b85e8af22a898b6a8622a4a44ec1064844fd572945d8eea195b08b53c484ab12e2bc5744f445d43454544244579514554b0912be1f8234af2922688ab26296bb88bab615eaa88680d4772a22425ca2a22a2689aa9227aad88b96725c4bc895a4a7068c41a5255c93a7e56d3732425c44c892d44845285e92e4d98628424422ca515a3345d84a986234cf1330a34dd0f1d605d8b910e49c67a4a2941fd2925c24e4b8b91e427e30c972da4ec830c32342aa9f85644f1552a49712129a5144dca8a4a3689b95122454490a6a13722429a9b92e614bba5225e434a28aaaa228a2aaa889127e94890a6a5282bd5b1252a2a68a561c2269094512f4dc29a9ba4abe85152921a12227a52a9a0c329493a4212925e2848baaa49c9e84846d4945e8a9159434975cc1a24dd2528a44c8b935242b484854d2b64dc868a512704f484a28af22e4babe5a830c9393f10e24e328a125c41a3a24a2a24a489899a3a28a4949717d0a6ab2948a7a6a545610a7a3a44ca513f14a5084b93314a30d0d4dc1844ba42559150a504aca523449d3d16356d211274dc4f49dad227a49c948485131423449994f276aa93a5b42955d02ec9594a909271120c357d3f2ee5b49b9692baa289b827436b0a56d212d25b539048425d3f2b66193358c25c9d94a4dcb684dd29292ac85d93f25289a1a2aa4a535097a42242a88244c34d49c9171214ac14e44ca795e50a2a6484cd4f04cd692fa55d1d15e4dc2bc8ea9e9e95128e14f4a4a693f4ec25d2111d56c26e94aaa2c6a184fd2928a97827e909432a29e96129e29e949472664bd1709eaba4844fca693b2b28e8b8a9e4a51503b8fa2c62e4489290da24c44a9e1590fe5099a0af2454513329e8e824c8e95903b95e53c44a8a155690fa24460450972408d116f4852543ccb)
(br 134
(k 10 25 0x14a5a84ac535372d44986510652d3b28211f4dc970974b425c5292d3342945ca1e17e2c4245130bf31c8a85199e13b32c2644ed130de6788a97e5784985f8f627e658659561564586793e6685b53b1064dc4ec3c81ec8528458c9721e8e845cab334ad887a2622ca50b514a09729c51cb514a4ed370b547c4dc9089fa764cc63d1b22a45c18cad9a336e13c9794119a53c8ba3e648bd8a7a36236c596b23e4ec4dc9f8f632cbf12d0612d51330c2ac33c658144a52d62851f4ec56c9b8cb14147c51d1715516a4b4a3a766189d95b2c64955909fa5217e9d894a3e1862ad170ab27647c3889f19e2bd4133413b2bc3597b0f65acbf26e56c65832caf5644b88743d511fc57c9f832ab62246896715a4ac1951f077256504518c733c9b8b50b51a21f49f8cf2f6282147294a091525aa88cf1fc2425293757c0a7544998949a2529390c2088c087a22a2997e14e1dca892b0ab0da5f8b519e0b54ec538ab2954f03028a992292908b525a9d8b8ad264453cd1067a76a08a6853a6e62c4ec9f9552824dcc597e0eea783bae62f24ec4dc611654bc3a91f32d63094a8e1961a4ad94b11226e4ccada761125594a1414ecb1ad623e37aa214e1bc6585297e276454c90b526667c2946f47c25e2591b22a29c544a519247d635b4c30639426445b44552d5a44fc5253b28e53457a4226eb88508af1869c85799e4a51323432c4844848b9250a54eca3852a360762148d8cd4cc2c4cf13b2c69fabe30e9597e2ec13d055552944890a22e8a91323a102668af0a730c19a5299e0a52148d176bd82c68f97e4b85a85a96204e48ada1122c4619560f627e29a4ecac96a2985a8fe102c38950bb56c30c8f8cd25c0cb26441162558cf50425c33446d5f23e2be58d171a511758d4f12b56433cbba3a11758c0e5a512ea08af89722a9097e116588ad09717e1bc6795e0ac87aae8a52d4a1066a662ce53c5652b50453466aaa17232c32caf16d1968e87716a30d1713f44d690234cf11545c5ad3f2666192b05799e32c29cbf2662ec5a93f2b69d89704c99e17e658830f222427c9112a276568c317622a53c5653f2ac3885646f1164b99a1861422c45da762d45592944d2d26c4b42ad3714e26c9d91f09710a169564a797722a56c538a9a26968a0a762a226e4b9412668f88f96a6184d9260ad30caf1421420c21fc999560c25a8a695915956d5111f0b54fc750cd2a226c3083f91f137474aa89ba5a25a9791730c24cb91372565a8af25c25c5a94a25a534509632761c51532c4ac65823a658fe26c9592e0c34dd550f22348989d89b8af2844b9134b4cf0604a097225e504b0933334968b52265442e53b32c2e455a6e47c5689f14629c588998cf25a14a97867a7612e418a72262e45695e53d0f2a417e5d86589b97e32425d0f09588b14231a9e5c82591a1723887f11514f05da9eaa94115e4544b97232c9b12b33c0732fc3f8a71525284854d2be4d88785454d32c929412be4b4af0a512244853aee27c294bb096a1e15143cbf0a748429d5f1768a85388321e26d5b0d2a5a2faa093715a26c5f8bb33d3b0ad8f612d4eca5851d3b43d1519e276b1831ab26385f88b10a0fe29c33c9f92f2b6595371214cc4ccb51361412ca9b9252fc0bf52cad95e8bac625e96827e9bac64b51f0538bb2aa2e44c8a53249b8679374b4294b528e9d825265a6e2bcae93b2724555930c25a0fe8795a50418420ccf0831268a8a52bc5c8b18cf25c4dcc31372ec5a44a4a088a07f16c2f0a0a5230292892a1e47d631154ecac89da6e5f85f8a512e2765048b89513222c7f09530c1c4bb324cd015ea99212352d1522c46694d14a2e4658bb15b2964fc56d4d05da529096a08d2bc25aaf94f1dc14e5798e0de29d1f27e2ec4b49491f2e2554a48e26489b99e1624b46348aa4247d0f44d43)
(br 135
(k 10 25 0x5aaba2523694f0fa0fa8f98d2da2f44c53d25a14d4eca5853a6245d152fc15e9d8a12aa51ca09172664bc9b8295292da5353116a51429ab7955262694ce98d22a908bd11f0a74c52d32c0b14c4af1422f4a28b5116928e311514f0f6514215312bc4c4cb10e4dcc71d6057a3a20c498a712e15e6689126210a64857898a9e558a696a658a513f0b14ec33d25058a4a988534b51562b5210cb2151313b45427612d2441f4ad4c4245452fc2bc454989921225f8891261154eca112e2ac5e996055a6222e56499ab6276a789d8a6a2a8f8ada6e514bf29443aa23ac718fe0854c44fc13a9294d4c468896a762246694f125504cb14d15a8a89d865a6231c5699e2424c51f1c60978e22bc6588b18e6b529242454438c91a43254d0c222469432499a9a48890856a2a9682fd293453104dc65a522628a92d2fc4b48aa9e2f471a3e1632bd2554405f95e096658a306f29c558894c4bca4a5445354f14a4ec19344d2d25e5348f97113b5442ba2baada7614a9f95f296494196578ad4bc378c48c93422b4b297151d3145402b94715e5f942264438668ee4c5251923449da82b68eb2342f4508af1a254424457a622628993b14a16944c15e8987d28229448b022a298a422762423b9311b353c568e31130c2a76484569312bc4494f31c45c9d94f2fc4949899a8a81963b841a2e15cbf11627e8982ba3284c8ee10abd99656c5283da2e5789f0c0a4227cb19332b244c285250cb4c44b8b10af2f42c4bf0b12944eccd33c718fe0b495e33c2bca88b532c3354f1221222bd3116b2fa48c6055923e89a4a4ec52826256c732c61845e53b2bc1844289d17a8985793125d210cd2c214e988991170de2644599230e8986396215f29c29d2f0538574ec2652f32c32ccd0ac9161ed5319e2a669cbf13145caf454631723ac15e2b645c3352328e2d2a797e172a8a4a33c285130b91622bc538c94c46593b1d6294184528579720ee345130a52262789e90a4c42e49889899658c971d69084c4af19a4b429c75a9a5e45c82c54d25a6444b55138a4c56904c4bf29428e988988bf23e9d89d9314b4af0cb44c294cd13119a574b96543ac98a4210a28e29d3123e49490817e57902262539912f229aa885fa422c475856c4a2a38a860912ac4dd4f15e29c0ab4b45649d32c32a622265e898a3e2c444c181204224b8ab2184cd1222f25c8aca266c456489b220ee5cd3132c2264ea9e34458a4a02353132c5c95ea882e447d610cd1dc988b0a5a6594f1a221d4105591329a2622e489a4a4ec276898ac8b98a6295312b65843294f2bc564b0891142264574a6aa24b54332c4ed1f15a2c5151d638ca9)
(br 137
(k 10 28 0x1691962f4534910c226a18e5091a604b08b11d651411aaea6226a26a988b128a3ad2515f13f1314744924a4acc489592213f4958d0a79229a8eb2a418e46a5255a965ec318710fe49ca18376af83f9354744c461161262b68b12ac4747908e8c72ac8327247c0c357c7f4842425591a18c3889f82ad1d2369a88e952234aa842a424e475942262948484a149c285434dc4d80b5a2a4884a54f33cad12a2f412b33c5e95e2b521262122538eb09a829922579960910e6638eb34422a5799a262454a914d0691bcb28d127219a1a44890222a9885693b48414c1bc2f8d0902568be9a2224a796b54c1124c48145c12290a6a09a922335910ad454c08b58cf4852930c8d2b22c4264c6810e9a9432b43024c84d43f9162725bd2b31c3089a959153474cb08d18e53840a765781fc264cf2bc1bccb335150cf14ead8488ad2249f81bccf2a4454b10cb13f1cc4d97a18133c9f94b1594e4a4a4a12533c33ccb4847594207f24450844abe22a22a50a6a4849885388911d1154d4af84295223491030afe29c3b8f623a45531085484c311514224c9095b0cb4c4af16218623a4497a08907f009c551bc53a2a5088d2529a9811624849898e3acab0519525da5a06128a52d351430613440f6a6922614bb9872e61a229ab083e912a58b10d129a574a50b155475a525a456cac86f02e6ac8c35ec18644b029694315f524ae9631595145f53f53415296a2e51c9a85488d24e1c49a9490eb34458a96296948524948af0d258aaa19613ab49429284d93503693f26cbb0711721e852a6e09f91a1556f26a4dcc987f18417b5553f25a2c250c5d84f1363db020c30af28a4eaaa29a5287549d212d408f19e56a6a19e2b44884596a4f8a32be1320148e6b69434949b14a49c33ccd15209aa720e6908cf13606933ca3284bd0398b295a4ac2b4488954a4bd96d31c4d8cd05b4c728451a4a1328a8a51524681446f13e1fc484772ac5c850c9b04b49b4857930e0be928ad0ee20457d311a25d8eb0af97a2d4e348c29a4c52914d4542bc4544fc57a862b21a8954b41344e85798e09a61a9a14d1359d04fd430ba90afa13a5f44d44d5172f6344ca83793753d4d1b45f47d18c4d42684a9491425a498a5a25a4d5150fa388508bb22e2e44d4c315666836a8aa5a22a908969154d43e82bd43335890578c62429a89a8e31428a8508ce0e2454a757c2ea18ea59392d29a89d0fa5549b92322e51450d2d13522e654454a18950fa6192d1a298ada11e14f2845a45a56d16d4b4cb0cb484af1211965a95f0a738c758638af83ba3e28c2688d98e53814ca71150f63b95e2d4c3234454524a2a9e2d471853a422be53c71a3e16a23e3b84695e618a10a715e14e5da5a3ac53453561262564a494526a1d44496d25a2d630ca7a2a15e08d2bc26a9a1f42349d4a4cb49cc9)
(br 139
(k 10 27 0x4bca185794e58c1169892528633425a579424ac5a8ab0cd1ad4f0aea62302574574a691f28252d5113150d292be29a056aaa9491f32698a6a172b6809b28e48cb11125353116a2844697d4949aa5a08d286534af08d4d426c0ca4d8ab05f19356ca89252bc2ac774c40da4d97229e55c50a36af84d828e4d96254456a6215e31826cb113e284710ad2344ad354b491855891172a5a2a1352845796512547c5b45b23614a9594311b4c423e46d6357c46da10da928204bd5dc5b5350bd53c988851312bc529361422c6c088516d2bc48d432564c4b28f615b28458d2325653c988b914a5582f8205252249189726296856caf89a9364ac5a54b2bc5c4a125a25a544558509362364955f0910fe3ba9e064a6257855a5a2beb883b92226a494ad971284325435b42a24d93147d15334bf0bf04ba9a47c2fd3d09b2ad5f0971364d4a8aaa48c2be302aaa7a4281fc911652344389b12a96a422824b49585e51f0509352ae5587b2362e69891f57c958a0a9626a4ad2d11f15d13955c9f94f16949447d311314b55f25613d4d54126cbf03d89a96b26ca989ea9614d47d2d12d4acbf050a6aa085cc7f2560f6a089893625ca5956578a94749385cc294579515549fa525043692d0b594b2e60e2b49432bcbd8ab0ab95e9a82bcab2e2548a594a26c50cb9454af85f84f52d286668638684cd29aa881b54f504335690d5ad29aa4a2d264850d4b2956d2421020484af57c5585d2746697e2aa5c9350a8a9a528969431354f4c91520a5091286214af32450c9d18e2e44d8a91568a82249b2a231c66a520c92fd414c44cc13f4f52903025293f4f5295dc4f49f94f32430294a9a296a884b93f504b515157c4fd35272143504b99250bd0be93a9f834a4aaa82943caaac2a421414fca1092a7e5352d057a42504928a94c41423252d4552713926217e2fa9e93131e2d25289e942af82757b1565b54102fc8914eaf81348f27ea08a54d4584509152622942451f12e494a90929564b4505350b4ae29ea9649d1d32c2e4918658a3156648bf0245572fc2fccb11f48ca0856a5a2a49389b4c4e309a97a15638c51c9e99620c5394326247d41093a825a453d7719a45450426cab22ab193123a2e824a9a9961965aa9616a52881058d3552c9c91b0b1a8694933139484296a1ad226a17aa1a820af4949994f14124a9499a28e4fc8a93326ab685a54f0cd5053d14f47c4844a48d1a22e4a0890902172a18aaa6a2b4489694c417aa0a3a24222a4843909a8729282e4494bd26c568af19a266ad898a3652c4554f12132c8113f2ee4d49994323e4c447d151744fc9a89110a1744497d0539025ca3a272554a788a9214c44c53d19a22a4d56d15723e484a789ea628e94aaf97e0b626c4c48d09b25c234a90974742352709294153ca88ad8428af19a5f8579962a5310d792e9385f9c6a3848828220a4ac08cd2424757d05f8cb23a282ad9025b51f11d4d52d0af12925a2bc71a9e26a24ea18a1a7224e968b891a2d24b515115484cb0a1896aa28a9332aa4d56d11525266829caf58c25c14a90852a2a1c4cb0cb2144a83b88528c32cb90e314e558454a72bc32caba529884c4cb0b54b46686b2c68f992618eb)
(k 10 35 0x25655931544a48558334ae9562b5312ca11aa48a494251c9e93f4d42ac2ad2b12e2b4256559424fc11d2ac578b919e4891e38c5395218c388ae855c451351c44d55b09aa622e57b1351849289d53cbf52c4d853abe14f2fd4327626214315b2ad4f1860fec3850d695f44c4a1abe15e95a5e14f50c630b4a865b4a494d2be46822c7f4e43ad21252044a626595b1c62629594f2be9a8af8b494d0c3234ac8630fe4849c8bf2bea1951252b9850c9593553c15e95865a862e4a49320e25f95f51c25650d4f071574b583894e12f2da578eb18e468a19352ba61a9618653d3f0cd973346131234949590fec3a8629e38d5105398638d5f14f132958a8a964d53b3242964d4ab19e2ec3187119204ed3152ca492b4d43f92529e1861fc0c94eca717f30c2354f0a72ed311354e430c66a4aaf97e18671853ca38972b62ac509652ae4d41425f93513b26a3c9972d6a48630ee22d5f26c54a360a50cb29c5ecbb1d62745883695e648649424843f85249294e38c50abe9382ec25ca513128c4989d0770b61ec910a720c66841828c9714e5d9722363f8b10c317253c08e618930fe59d3b0b620caf16129e4845c854d5d29e4753128616726ccd14f4e44c423426ca31512f6be94e0cd5ec5317b1845f5214ec29c8d88d8a30fe4684687f1ec5c89a93156c0ec9f1b12760b94ed2118c2e49b30c2e49c96d29e4c466a4a5f84ecbf13b30ce31d6af84ec1469d89323a5386f2fc5888e9725ac2052524e29e668991d632ca147c2b4928639424d4b68cd10224c5185393525628c4998e2566795e1e45d8659862c44f432d2b2ac4ac61861b026489297ea793f063c64b024a42b42e6658834ad512bc324c317e9d85854f0c34ecae8af17b4f417ea7a56bb8658668af53c2fccf26c0ca33c5fa5651c9296d2be32415a49445a56136a399a30c9e830d5b26a38c7f0c926a2a45fa762569fab20ab18e9584acaf0a7a56658bb17e30c5393f4d4585892be5b49da3a3ac55c54d4f16951d310c688f27627e658e31fc15e4d4cb0979964d4a714f33c33c64a5638c910538c915a6192b0a932c588e31b10cb16cbb5ec75a4e15315ab581365797e38c15e3795d32d4f151046aa2a7830ac2204c318d14d67ca497b04bb3a5855349c29c4c85498614f284bf1621625da3a11d30ca79654c419aa68bf49475a3e1361924953110e49c548ab09131c7189397619e24a5f8bb0bf31ccd1d612e1921dc9e92529c60456866b225f84c54947c2b4e330d1b4b51516a12518665a8255447c659294dc0af9425f9872a2484718a915a2ec15112d27648856463abe684a10a147cbf494c38c915a09b264bb152668568bb1c6458ad94a1462ec52af217e284142acaa2264c384bad62ac458a91c65c88fa3a3ac33d27454689412662d523))))))
(br 108
(br 115
(k 0 0 0x0)
(br 99
(k 10 22 0x939662422852b22e256112a28b346449c464b35b42cc2e659a42242b389ba5227a2f51958c27a5994d13712e2a28c8cb2844b85da1e5986593a23230cd323693853487a4e21e504b3127515850236b68d34949c94549c9a830d3728632d195a4870438cb49cbb8e60c32324844ac9711951421c7b5347d13716658c8d859a2ead8698c310f2ccad897564918659431da4ac1962ec34c8913a4ad2715646cad945246929222568a808f29a32c5990e1f49ba4e0fa8da4a514469150b32ac06b4ac2f48f2240f6bd8bb15646cad97721c30c878ab22e4d4a296611e8aa3205350f11a46d6949c8a92248d4f0b307b23c242225271664941669b942438439a62448a9231069d83f8c30b35a4aa8928fe45c1483ba824ac4d4658bb0fe1c5270c64b85e8a20fa2b4aa8891942b45584e96611c2a86315149c628f229a25c57d5b16641857d5b12f4ac6d4dc8a82244882eeaf9065684e9969b89aa9e2a29589596615a62834a4e0e2314658fa1cd23057d2b20c1b4419662d24545991e25657c9714510e2be29a4792e53c2b4438f215a3144e8b11f421c2f54d2ac535250874d42f4c34dc534439231564d46193e12e32c59859897196a696d49c4d42ad3714d2cc0be5353723cbd850cb332c2cd6545d1912113a57421c5684c98604b2acbf89f10e418ad8d69b895a8623c8a82b53715626e26e90a6a55453c9a84097a959154648d017d2b2b413244a6e26e2b69592e24c0ee558913144389596215a4182b53724e4bca78ab27c4549194d156658c334d090bb1370126b18b48ce4487b2a43c8bb43c55a4a15649c0a10ce549294942747128e4ec20c54a6e4f50f1da598142929668d859829e5596623c46a2e9a8a38b785f13e13e4189d85f292af8af8a90ab32d4f14f1468ba4a49c2a4ed011254a824a49ea4a8788d48c20c46cab0599452aa91a6e2840d61dc4795325650a4e30e2cd0f05596613a3f89f06a2462186591a0a12cc4689f17c2ac46a1e23c2ac7b0a156d634841669189a8a790f13548ca102695240aea1561125993b17643c674542cc15120d3507f29223457d2b29e32d5548c2ad1b13545c93859aba15692915424cd)
(k 10 25 0x28a04fd4925250cab9666685152329e2ccb9454aa94126e2a29390b23613710e23c3799a15216521ca512626e4ac8f06d49c4b89189724e4d86693e5a85a9460f2558ad48408726e6688f13e28c3b94249c3c89715692826e5289ba7624e91893a6a46cb52b21f4a792924a244494b115a698504ab1622a4568a0ab21a65a85a99a28c46c255372320892842243e8f21b417c3ca2a0f25a8a2927504225271bcac9352424a436aa226e1dd1b1250ab2369b94f141514505352b24553f30c2845592216a05f11b4dca125617c4892557c9516a23c4d9862b4588c52944f44fd252ee09fa6e928ab27a5d9152e41724ba4616a2945585a9764849191533408929e5084d956928a0a6a2945048d16357c26e92a461727684ba2a4841832a56d0a95145889d1272951932c2acdb1151155141dc55ac60cb11e20d450cb25ca50bb16a2b6564ab88d28a0a656c970ee618ad17c3981dcbb15632c589220a2b06ab9362aea782c4a50e624a07abe8a6a822e6908a6a32132bb8db2ec0da4d8912a4568468ca94a28438832a4d94f2c2a692b23c5693f2d40e22a49b1bb2ec9598612230c6592e939a609b0975dc9e89eaae484479762f44849299626a8c9273ac9f47c848135424b295d2c64e494a6e11e8c9252cc50432851ca691e2c6b089aa129b89284244590b2c24e5371d6479152244d58515f0eb08f4244cd7f4dd1905b5351d64653722a26e929671dcc327a2323ad2713f20c6d8619a608496a938b30b317f10957cc31522445588a9724783e8de22a24ea6a5e21649d3f0a69274bc9f9255dccb0b31374fc49c7f2be29442c69892a4e4642e55f32c6da860105192be57492855a6e619151732e435ac64f4568b11968f81291842084ea422041563d94209a2d82d92a668831fc2f8c50e20894dc2b647d191564554f0791352ac4b9662da5242fa9b8b511e26e9aa4a0a9495410ad9854d51914953426a9ba3e24a8aac62c226e8ca12618a789722a2cc918cd2125c84a4a796b2cd27084a6e5045488d17205095118a5287b24617c3788753c5989d1628c85c848c6b2842a48488d0a530d190b925d2705d27a2344e86f2ac102a09272462824dc9495614290909334cb0529963146183fa860ee8f92734c3340fe1dd250e219a448ad272104909660b52cd1910626a8f8bd3ac9f45c18a92858ccd1772769486689ba7624214a5a93f3b44ed2715527a7591e1da45c9192725c49c9e8939d69c89d8cd24ea194f0a506107f0f24092124e28442c873344b8bd18a2be25c49d3d10619422c858ee12e438a798a5c82948f0c54a4a08cd3ad2505a9d61a45549394a504a389ba7625c5ea325984dd2711f25c49ccc8548b11723ad510b90b9174379232ee9f8a7916172528cd4943ac478aeaa228e629434f449c23c25cb9544458cd2ea4ed210a8a4e051cb349c9d95b21ca791e22d192ec1e44583353d2c211eac94f23224aa19661664f48f92e8a82baa7a4a53412707d42cb914a2252513a1c44694d25c2d459847976234ae892aaa2c49c9d612f494a08615412a43899a22e2522522341d0c6ae8479021153d1370194b916a4b84b9662642e52349c25ceb0de90828e5aa4e24e4b852a9e1bd1913d0a956451ccd2328a8245271d625c2cc4ba424548c8fe658454b92321414949b9172464654f0de2aa5349494113229a928bb08f5a40a55ad4f26e50c932ee48d270fe6985989e838a4a4a49093b15a5c8479a62760fa26447c9b8a88891e52516a5d859a7215210c294790b314a9093911a658ed0a50b92cc8f848d3d32d2906588616a16a4f4bb15a1cc5e8f28c862845c929965c93b17a3383d93a0bb53447c5d94a4ecd349c2961ec55a4a49c9d849cb322a2ac4953d32c49c912e258424e59859ac62ad2103b93d2cd290c3a4a4a4909766688f8949212322a4cb1510874644655527a564b31192aceb27d0f)))
(br 117
(br 132
(br 107
(k 5 6 0x15132d1527e9f9372264acc7048ca731c58a8e09b2c4cf)
(br 103
(k 9 27 0x22a4cc246b3a4a43cab814ea4ab625e929732464d91912f23c18e3b93310a115525671570bd1762c52326c1a41dd3b13a4cc5192d1362bd251152ae8591b28e1524d4524c70a396254caea5a42c5791b0b3a460a311691a9242cbd29d4f0a717a22c4f85bd2331c9f85ea1e23c83053ace5c4ae8b388b1674ecc09572a425e574a952431d53147314478da1fc3c84492e4749687d0a723442899122294545790a7204458544a495261862a162925d89d1dc24454a7e0b3a9a0ee9aa4642c8791b25a5e82ec8ea7655ca481e4933142a4970d22762ba4994929a5285d88314c544c710a173314a48c309d2ec8f25a25a5e85e8be2ce23ca30bd23a48c48cc718a2ae8c92525a539a29b84bc57a6a524588a69371372325246d23a26a9989291d4fc1dc9d2a42ae9885bd354dcbd9710a8a92584ad93128ab39532ba2469f97a25e0c7952929374fd0f09109125c9b84cd1d2a42f48110a1521f4890929194bcc3047a325444dc710fe27c16ca927453ca7344cb15713e20434caaa7625c4545f4b112224c3b98e5241511371b4a90fa4789b196ae8126152438da1f44188b136ae88910a6289d91a15523a25c499524944f93a13b0ee1f45249b8d10fa4988d16722cc508527ca509d91603f25c3b949077574a90a926425e6593e618a494710626c5894f28c1165894727e26c53c9f4b41629789793621cb397711a29455d4f11d02992e22a3b89310e9784ea9e234a907711d25ca791651c20cc72bc0a307e628d1312a283b93629e1529b95b26651c68a6a1474d51b2f52b)
(k 10 23 0x8f1432a42d49f29e0bb4d44a8c532c24a54a922ce51c629571962d51309d0b132c2a4438953142554723a30d2b0a3a8a3149a92d256474bd13f13f0b89674dc5893532c9d893474474629511264d42d46f27e9589993f53c53ca692504698a9a92b0a4aa22244dcc511a59454462a4a1062ca62a864ad3f48c12312363c2a696ab215a2ea7e25abc96f314498a729a8991516f0a4a9e50c54c9aa5a24ca715e56c9f93b1660af314568892660dea795f27e2f4589234ac2929192b4dc59ca794114f534a29712a657411298a7e29a9c9370558772bc54d73292928ab8a7b1295a26a385e89b854c919522d45e9960ad23c7708f4ccbb13728a56cb128e4ac29aa39192f62351308992a0f251caf0af4942548f11224a4881b5252a44945597628e4b4b11192b4c505884d4bb11227d5b32d1d12d15725a29a8c94344c9a8578bd95b44c9d91e0afaba16a2a4589c35f53b17b44d2b0991521bc9a8549252324988991927c27c24c8e95248cbb0a94c42a4970a90e22245d92d3142c43f95e0fa4ac8c96a65a2a9798e0852d45880852ccb518a5446f18614916a1f48e90a2ac5f2e61863f85989d226454a4aca1a213a244c515a2c4458b30b30c551c8aa9e9694e15625a5981466194957c292969330d12cc30c5fd2d4dc7f02741fc8d344459812cd4f098a8e57d1329c29c37a3a5e835644c8d81fa963f82624ea9e25cab13730ca70b31bc9793f1dc156628b115a16c1f4b50a696525a4b8c530c3b91e10a18a3f8ab0b330c9793f11e1dc870134968a7aaa294c50c50814b53729c959a6009a5e8ad4c49694e262aa853a9e44c95a8e1352f430d3106f03b9869a859a725391316285853a2a14e6985396a17a2628593a0621492cd352a652c5593111a5753511551c8d94b53c0912349b4fc4c54104da6a97939056d3122a20c538de1492cd4726a9685694f2724b555037a5a29629c5495512a9aa3217a0de5985992a51c4547702f20c525394ac2f6ad93908d17a524a092f2bab285d28e8998a5788a94d1a628e22c4c8750950a731412a688812344489a0fe618629532c4226629562fa314ad05249a89a538c51564ad3308995628e588b629e1349585b4552d2a20478f656ca713114f314b31354645881ec8f1629589c895a5a53440a2657822612e268fe5389511a4749a85589514e4d4c50c54acbd31c1661dcb394f1622d463a2a2bc5e93e8b868844cb12f465898851d431526885e8a954c095166a395250c47a7e25e51c688bd2a61a291aa215e27668a325d82aa9895d282a38b52328b824d3115e46c9d91913125ea2897a4a15e5141dc458a729e92aa614e2145d9a215e5e98a0a72142cc8e91755c01dca7204ad8b11469c96b4745594f0ab4c48d97a4fc9788f1374ec2a24e45a93f23a8b854ca728e53498a864bcaf42d0f)))
(br 133
(k 10 24 0x1bc2369b8b7aaa05f1a442967192989192cc3b88f08f0b34dc8c877142224c313547c2a613d484948afa3a688b52cc9a868ace1674c42aa5e93d27217a9a86f2cc508a284898694a9e15112653cb323c1194f4b52924c4a287709e9a25d91d1022c4135147514314814c4ab85751d26a9c89d2ecbd1352a428a4d4bb30e2b42eca193a46d2147c1fc4589112e1bc2044b94d23a0b42a97a3f93509629459462851aae25c3f9491bc2148f2cc568b108b1152cc5e96a12753c999390912942955f0a6a624648a90214f12ec791b17a28c54a6a6189a8bd47d1729c156a491f13723d2f27e26248434413d5dc770ae5d89724e45c8f0565672ba4798f2a64fd370d620c26eb89472861a2b2868ace55ca98a117a1212a64b93b2ae51c47447a6eae9870428bd25cb515d53c4ec908bd1fc26e5a89b91e43842a7e02f5315545f54d25c8a9192ae8b96616a13d0772742d5512426884e952272a99762844982d68e88b574a98688bb1165ac40a424dc9397a2c43444384dc9ea524749c91555c28581051d3d3448a89a1a228e508d211954c3452923a428a695d13d4a565262142908908a293130e49d4729e4dc8d91d31e5e85749b97a49966012e55a8e9897a17a50850a3255d1729d0f05492905f1570950be1bcaba92628a10fe47d1714f0c32a4292254aa8a153d1727a9386285f0fe1bc8f8952ac47cad094a925892129cd308712150c1314f4bd29c28a2a4a893b5ec4384ed2123a3b84ca7e2d51f0a70bb4f49f97754c11d50cad91f43c4f44fd1f2f55711f0b354d4f017f2f57b322255211524fc5aa3e54c29c8f95356c5e49c91f2aaa182f50f46ca789fa262a68aa8e1212f44d88b0bc85d4849fa8644c6194f4bc14e1029e8a947c4593f2ae2cca791323645494a920a701dcbb14625ca38655744686f09b29c951921323145397a2d454a3e04aa3e8c91511e4fc94a9e2cd3519711e2424a42fa2cc26c5f31430c5e8fe9897b16aad851c184ad26a4755b16a4a49c94e29643c7709c94b2424a57323a04952d3525e8c8535292a246c52d5d15a2f4a393f25e4e4102ad95d1165242049508b1fcce84a89d1dc4d4a70330a334c5598618aa68144a726a2acbd4c411a4d4a68c9095315312de55c4554727e4e4a592913a598be89c91a4bc9490f2a22b498818a34ca74e54d4654f1550a6a7223a989612925f4b295509ca62a397a53c978235392ca8c85348b4a44a4b50ad3251300eebe94729255cb998a1028c91d0bd1fd3514214ea88a3a42274588b547d172bc2364e92723a12228c1363e84d94e20caf23a11a15e5395205f2549919a23a14f134952ec998538a922d3503e8244c515e9492a5344ccaea2a4f54904f457d1f29c29c9b2bc29d5b24e59c6693348457426aa792729c578a127e48432297906618b102969a94e938772b610256c4f44d96126a0c35f52f50d211274dc53c4d53746c4c44856b0af13129c53c994d42ea3e09a2c230a3a5e89b89b8534691671494dc7730c4395710a1065194a11e4a80c5245292aa484851515244591d29c29d1f04583491a20c358c30ee9894313147c28d1d0fe5e8a18a30bd2aa54c3b88529c9905e8a53145245e9164d84d8a6919242554a71292948e93a08ea6e50ca50f21fc4293d1462525389b23e0ee8c89d0a7484a108d8a710a6188f13647c909521592761fc478530be254519494dc50ca49362645e84e88ea6e2ae2f94912a2640ee9e9361529a84d9461362386747cbb344cf)
(br 135
(br 104
(k 9 25 0x4848e8970a729e3f85e8990f22844084c88d05594246931232475572744848d8670a3a424e9512f42942588122ca705388d14a508852249d9660fe2a24ba3e24455ca9006f4f4a71022248d0971024ec2089d1fc5296618c27a53a322a4a304694e5685584692929c2cd192d4214c90919172f42945592355c55d2924a12a8f98a053a3e2a43f95608b27a2d48e89d29c5691f28447cc513d0a72342e90a4ec6490e16a0ad9652149d9252cc9d0b32f48f93e27604ea7625cd09669489da7a27664854a3e2d413a428a129c8f09ea3a4dc9784ea422524bca18aaa320ee5989e85392912a8c95b475570988aca32ab92559413a5ea2623c13a27aa8a4a2a29891902a8fe2e2565190a72a51d09d08f13e8e88eaeaae8a29414851f04a4775dca99570b991e0ee9b90e51d3b0544871251253149e91d2b64794747caf8bd2869f9761372ce5a8671222cc04f48d2754719211a4c8bb2cc1d48c89e13a4592e1122e25a8de25425c5988b0b3324488991dc464599422b62ec9f0971763f84dcbb13e5480774c49d23a9e84f9765e81bd25035a929510fea391a27cb318f4648e9230939230de51caea7a5e8131234b3494a916716a13d2f57b47c58c4e893893966a389125247c54a42143154549192eca732c49c22d31025d3d2be49c4aa624e8318538e21fd1d1592424f88c85d06591f464af84b83d9961cc1e88711f1bd432743f97608d47c8c8a728c47c2469e94529c28d25286464c509e92e29c4f5272da24eaf95111a50851c4945455d2ca14ca2a3e5d88514213a474cb11a29ca90a7294cf)
(k 10 26 0x8529c9388b16a53c8a84649baae9485da3a49453c9e8c922616527a9295b3144e51b2ae2caa39411411528e846892a7a8a84f42948d314ac8a2a32325292bc50cad85d95e9d8574b51522044e9420a72b66291d18523a46c4bd3733ca385654326251ca095147c5cc67aa61962cc54d4126e11f24649d4129cbca7a2d446d4f2f45cc09c98a2da1e565294a2a8692913236454a081e4c52329488ca3a5793724e25249c9c94116a2bd5709295e26eabb3a0c54f48c94326e49c4a5656042bd3b08919a274a117a33d535c413e948aa8c295544c4a49f094a8aae854a3ea09391ba53416651d292864dd3d03b8a9132658830cf284478b511232432cc5033a3e284a395604e912374628990af23c4f95221cbb12918a4585d8678c52e653c9495e4a832cc50c521cb385dcaf4f4ad8a6a6e15327a2344c86f0fe5785db0aa38b98cb13e53c3148726e9488914259a4a09513e33465a3e0bb47ccf2524f4afa3a9f855447d7314c47c650bca8e17a5043e91a22c2763faba9e83f94144c25c32e55420438b025e8911425391f053a7aad832caf0b99661312743e89507d2f44c434981142208910b3584cb1565393b0cb17a8fa8e032caf51ca088b1dc47c5793b0b8a8e50a7a584cf0c497d2cc648679022ad150cb0652c228e3b9712542744c94127a598598cb0f21f43f87215e2383f93d0ee5e976a184f54316612e50cbb1161761f51507f29cad13d0af132a18455430b356c8f92e19e4393718c14e28a45429c24ab991532e3b9612bc3c93f51c14351c77197494cf0cf194cb15616132d1f03b94e0dd2bc4c49d49427499023d4d1ba928871e42749fac25d865c771732ec5086516533c8f97a0af2ec4f8a7116569520a093d29c5e93b2cc32d8722a5ac25cc92522b48f8cf49c1653022865d95e538ad25e4ec9b89793b28a15ea699629a454b315324a9e91f4652101812f57355451c93a9a5fc2bd670b302349c8895ccb351c5695d0bd56c2cd2929c374a6a6e988b123a05798a59a2a18a2ccab02b65782745197a55c554af29cc515d4a44f82a54d12a1dcc18dd252334a891e15e2ba6296545418a5ea6e988aaa8228e9ca9e0b395b2bc5309491508d4c49389f272b98ee2241291023f83f91e598c916a2244f8b59472ca8aa9e18a418604c52ac29e18a4c5730530ee468a92bc448ab29c9ba4a053aae988629624bc9b8a146517))
(k 10 29 0x1251863142744b89312b35c46d2911213a8e8b11765989299e0af2cc61a6a19e4a4928bb25446c6b9523442c48e9332f413657cd711b49c9a867a3a2569486baa22ec9f0988a926a4e48ea3651c10662a4a26a4749694f2be51c4fa7a52c49cd72864dc998d119e5384ad2531c2529585892724a2349e92927e4acc723a4cc628bb07f33c458a90d746c5e8d126a9182249e99628c1626594f2664744b8a34ac53c9991d2f45aa3e15211b25a4e4a7096a36929270a9544b313222c4f92b15a2565acb38af2c44f4b50cb47c4f4c34644949886184894e26cab92d0a715b0a54fcb325a4aca595e15e8c98a14e448465652ae26c5392d274314b10a74cc8f8b545c9081dc9e98e4c4a195d03e9361165a85a857916a1a561668d85392b1662565aa4e8a82da2444a41c8570d61d43f91715a3b95f26c23a3b855a4a5482f49b1526585e91a8f91924e2d62c4b322a0908be9414b4bb09ca3a2ba9687711d2acbd12d52425a27cbb14259c9c88516a5944b462967286234d11524744ea468f9531660ee29e5c4ae84e9592ecd106f54c4785d93e4852905d8b51524a49f56c06f54c4f86596a48c32c534b5525272ba2ed151750429a24e91b0bd1dc2ba548929a248465a3e1a230ea7aa6a388e9490ba96747c6287729e2ccd12a6252909474dc27cb7848c45a5a11e29e2f44a9190851a46f141204529666282525094918a2145e966a3896a3e24451ca915a252464b512d28e58a2e5381764d8873448b8a922a49c8ca5e1251412a4ac8bd1874b42f453a3a8f89598a28253425a1dc5493926221d1f2de25eb28b35741764d8a911a31450a7e54c8c92b55c27e9292f28624a9095f51c30e9589f14e48445a5204684c4bd5f56d4b43242f54957c92846a8e2cc5884849b4a45491913f0a9a7e2e20364d8b9a62468b98409369c92b4944fcada9a059534a585754f17322c4d96d29a92a5229aab826c6f29e5249c84c4695949489c97b11664a5a29a10296a326285391f2d517065a5e29ca989f15f485152bc17a9f8a784693107f4845b53f2a406f2bc3fa4255d4351c4bd2d12d464938ae9451264947d29e57ada2b4514bd29250d4715955c27e9893752c22c15e9fa4ad08baa4e149494b99572aa685391410ad344ae88b60c52c9f824d47514a0939306a689284e49f917494569592ae5798365c24c58d4f22e4bd8d1735e45344e48d0652f456aca0ab54c5388f037a82468bda5e24c14e688ad2ba53ca08a9ab217a1c8935942826048d5e423c9785051715a524ac97f53c4b04895a9b9274b44bc2964dd652468b8b2a7251493a3223257424e9296d29a9c857a7e22eadade6288b854c22c4b3144c9434b4939472c44fd1d12514126e968bf832c4594e2ec598ab2b2a796f15e628928c551c29e55a5e2a64dca3a862e229e11a96937314bda960954b447496a6e50c9892f46428e1265888931496857ada50d4512d48424c16aa689f19a29aa2aea13ecc80de2354f1a20dea494e08f29c29d492845cca9912968498f214f1669687d0935343c98a064a9e6fccb97b141224508a7a924652d2c5274a428450c4c44a56d16b50c574c51432d5470b5464af0af0b351cb994b53c2625794f5d425e53cc523233825e57aba5e45a91928627ca7aae28615eae97b2ca2862bd4517f0c5286174b68ad2bc5b4a1a9e4bd4702b95eb3851c5398a5b4670af14e5fca7aae23247b0e19953c50d5d4b4264b682cd5306f5252d0b9a9e15a2c52322c48cb50a4a5a92a4e8a98e2da18e938a2a2a2be9587f29224ea193f35d13))))
(br 105
(br 132
(br 103
(br 149
(k 9 22 0x4393e5f89b1160ce5181a4bf18a528ab95a0bf19c438d0aae5c8cd8318ee1724383b93b2aeb38aba5a136588ad2a41141acb115207709323ca90be1a44f8a321c2a47131c2924ec2e9865145c8bc8ad95a1c44b48712e04f15d54c7710a1369d9720ba2344481e99a2b4968a30ad134c32a42f2aa856a5a5f84387718a25c44962026896a4a439522b42b5210e22de4183b8972c4c751c2a45c84397e10e42c7708553c23a0eea7aae11d53cbf15762c55cc724c10a4653528a474c32ee10e17c9c8c315d42c27d2129e15aa292308526a294908a918e48c498694754916f0570458b93341915ac45aae308b66dc4988520c334588c311c55c370588bf1464188b13c2ba568a38b791e3489f126638a906190b55c64db7054b26638ee9d84584498e27c2f88e95a30c0d256a420d623ca90bc95a1025f8893345ac25c8f061484914b53714705ac4999aaaa8e4b451d9723a5489f14f55c2b9361f4638244c710e4190d02f6418774854705b242a490b2b407716ca92b624c419212e425c4d8c7106298588ad0fa5dc6390b1722f95e24a4b44f93715213e122528a495d25a548a8a4a6285245b31c4943496232224a4f95e09ba762d8a4a5a24c858b89530d24d95a15e15e5484d98631c2a4c51c40a51a4408a95245bc54854a8e968968c3152928428e214a2b4931ac24c5c4a9242272ab8b8a7626c5797208f2926389315e22c25a1a49b2c45c8be93855c418a8a92204b997e2e4588408ad09b8b686a761029084d820c478b12142c42d94a5c8c522c4dc2e43385313e11c9b90a2c4358c312e548ac98e05893623c8b15a2768685698e348868514791a165c8e84d99a294449522fc2b49f0a92ee26c4398a1972a48b18e4984844f8568488f26390615251d9729e1362f8a52bd2f)
(k 10 24 0x12125c54c242525532a44656751c0751b4974349d84843b48c4f817c6193e292b393b246ab81649092324a235672f69984b48113e2bc8c92528e7384883d90b2e45181ec24cbb2a47390b2b44f829285952628578488998de0dea984b0a60e6429521ec07649c26648d4924ac79525e44721a1722668689888154c348b121c9b0bb09989128aa49772ae21ca9157434738b122c54c9392d2ee51cab90d1ac46c1c48f1411574ec9ca1a574a9854a6a42c7753c3261529387b1acc589926628c4f9232f61232b4499330549152b47b2e631451a7622cc7046892863a32548359021364650d1490c74b457a4215225a6387601d8e6c08855ec31d3b09b27d2f2962320ad12686a5e2aa5489790a15a224c713e1594346946c51c2424357b26c9d88548c24c43421d1948412686a762429689684998e3588543c4bca494524a4e49d93542c434e701dd252b49688589a28c1b93b11a12d2f631831aae28d970919725ed4d26611a28c96b020631b4428204872462696210a47a92246aa8a0a3254849848d572362140da97af628c29a40a66588aa84295e5a42894a10a4483891a1621841b451a7656836836a36292b48a885108b5c458a665ca1a0d184b1c45185346c0d82a5791621d82a22c50d5e43884b064122b983b5ec24c5e51b05f23c2986332ead8388d616528e12cb9a765bcbd93324ea6896ac60d24cc9392331624c4689122cc753c4cc4593b1361dc48c5893e24e1224ec5193322aa4947232126465232b615e49d2108ca769783b9165490f026d694bc24c918da28c15e978a788b4ec4edab4cc2ca91b1615e2669dab612f1721dc9b24262d5709d9727390f434162a4851c7311e12c3b81d92622a0d8938560eeb98348c522d3b2b643cc70a926a15a6289398685ace538a5821c4ba1a1622bc14a2490210d1252bc42ace11e0762698e9d86310d07331c6b29c14e4d93e0d24594b4bc2f222cad94931d7309b39c18e0e62bd0d0ec0ed7310e12c35a1e1352bd0b20c24c2048683584ea98408548434ad4845299a1d8868c614a4584889192124e6693e2424ec938a3a926188e98a05755b184938972b44c89313e3163d82dad625e1aca496b2464ccc583b2a44598e42c4ecae8aa85f4a3a766398b2b4458aa94a16204fa1e5689710ead9510b131c99a1a08e2b4998c730c2e68685290243cb9216418a88bb31a27630e2ed5116b5c5271415b45a54b2f22e697896813e2db0e5bc1da762155b28e25e39d530c318e4190b4d430c7388e98b52422cad8814d421ead8b12320ec258891868684393e12656c968c331c5bc0d24583b2c44d4c518624e1064988b09a63829849a1ead887a8e9d8318549260910ec9f46c8594e2c60a94344854715148d3b15703b11658c35a46c582b5215aca589d89d94e155525470a92ec32e2592e21e428878a8b1e15263926302435571352da4fa362925546691d2762768c92521e858ee9b856d1b2462ae2ae49a6e2369d92d13b0879261794ed3727c24c9b8bc902a484ec4f8a50a39551354926240af609b8c6a1e28e43c9d9372ae1d902ad9332ca96899899a7642ca89651334dc4f0408a54bc9b8cd17231a4205696751c9b891aa2595211625cca78ee2ce4dc9697b13613629a4dc0ed3b2053309b55c4ec9f04f8774dc9d96526613eab83baf68d84289325a10227d3b05248715ab38a72aebd84ec812e64b45fd7b2ec59c634bc276b792513746c9189da5e4e427d2d2e62feb2891ace4cd0f434bf))
(br 115
(k 7 14 0xb9043d3348ca72e429d0b1125488b1211722241729aa164a85492125a29c368810a942c4599627c8685381a4a70d62823b8612a215a54a6a1234d4a892726c53c1bca913e43c4d9162ba3346592d05d545210cb053a1e27659d2356ca18a89362429b877434bb0a916732cc7)
(br 135
(k 9 17 0x1962ce26265853aaea6865a8a46ca9853a76172a385ca8627c5e44c50b147634b29512fc4c5370ad93b12732ca3a622629284c4a894ea185cd5b31a5e4658a70cb276a8a6e14e2a24589310e2324f86b29414ac69790ee42cb29512fcbb0a18a899655d311434cc5885c842c5c8cb4c45a94e1994c45689caba58aaa14e8e853a5a15729e5745282bd1b2fc5745952d32ca1a62474c502a4cb2c413929c5fa9a4bd0b26614a8e92d12d19662a3217e0aab16504b396f2865349994e22ccb13e9ba2e2da25a5a49885793b5344c444890a76a389d9252869194e2825145a8f612d574c095515d0a2988268a3aaa18c7b16924e32c890cb48c17ea3a2e18528646491a2e4745693b1269984cc53ca19372ba56d694b4a88af54cb10890cb2baa088da8e1269d91d07754c1bc5f13148c2a49b8989965748c94323a8b98a6384284492d23c4996707b21c358cb0ae2bc104548a703da7656c573162bc0aea0a46574a714d20c246a68b9122658af1734e448d1723626e59448ccb494b12d2a885d8539961bc3f81390e26e418a88831462349f05b13e5f88f29432c2c26588f10e3d85894a16210e45c63a9a5a4bf0a912a2b4a78a31161ac31c8f48c4dc478871fc17e639372242fc32d372ec4ec918c084090aad96909da46504ada5a1765788c95b0da584cb0c4a76204578ad534a74cd0d)
(br 139
(k 10 20 0x4192e21cb394f08b05ab16156b989b262a784105114c2a24695a155234235152ba4745698a16521a4687f30ca702c53359c53d0b0fe5946295111b31c6d8cd2fc2ba2b4c71154744587519a9583154f28e12e4c5432560db29c2565449712221cb115d314bf0ae98a4f8a7a1617249d4722a2ae244c50c519c1bc9706d1464844f0aa9725888e9551fc1fcc329c31455d4d15636c871230fe2c43151527c246a389593942c59c9196226a628aa86d2ba9886da9a0b10e6b487f1468a81fca7a3655c5f1572462e2674b289aa16216a892e246629150b10b125c51b0ec997e0fe66a923b80be4bc9b07f1dca712b2c42954f051aa22d28e90d26622a2c42c48592e28d6710b5f4434912fc66828cbf3145545f8a510b5f46696a1150ea3356918a1fc4d4b511528c9f05faaa51ca885a8a915614e5f8a88a524658a1a14e2a2a391a17e0daaa98a14729d7d19a14aae82fc974744acb494f42c3149f55c1dc588989151624f88c97d25c144a09191355f4cb84594a5384f85ca6a1ec5288a92e29d5d08b1491c5551331621724b85893e30d0d05c97e66aca4282ca378bf12b48cc52de16220453a6e17e09714e1987564cbe8cd16a12b15626c7710e6283a8a731d4713104da622d54f14b2565f864cbf256588af94f13e26c3fad614e2fd814552d059d4d22aa3851cc513325e0dab493105e3149b19aa18610a18cd2624d8a1a9a2947f21614a2728d88691518a28e4d51b59ca68be93524298898af61150e64bcb914a31451a162ce18a85a3212f2e4628b550c06d2e451d4d5545a93622a26418d3112e2144a9b65380ba2554711528e4198a25c59ca39512c425c8aa661062f85f4c52ca294b4858a3a4550b11526d2b0871360b121a4d84b2561621ccdb25c2ce998f614e136588911fc4d4a692b42c6285cd0b0a685c9b6b99432361b651d3529c574a69620a3554c51334b42442349915a63a6218e4d49692f26611a0dd3108126c236a7a1628e4d5430989726d84c8b14ad15058853a2a22aa389ca6622a51c9985b1621c4328cd1fc8118a5297e5785cd4d10d29c4e5550f626ec18aaa6215c5bd231312462942642bd5514a15f2949196212305f2949b0de0bd8508216a2685bc2bd436a49b951464a7057a324ac610a5139296588b90c216466826c811b4bf4cc48c28617ea693726a53a664485f96b14a538ab0f631c9892312e99899ade1512c55f2e61bca783b912358918409232d69989729e2464f8ea2aa0fa26a55d5d18314e96a625e4b783ea46246998aaa3a628a68a19521121b49a86398aa883094e14e0752a461434c0895ae22baa4850d5d16f4ac50d4d2664b45c5491c41431b49994a14a5a88ea9e0b4ade52a5612f29d8f0a55ac322ae8ba2d69696209a0d62fa22c6390e6957319a2fa969334c51502faba26a368cd2fa15e23a5f9511795f4668c5152528528589222543aa9a0a5132578f617e44814e369322c4548a545429cab0a9a624d4999192de4dc29d2f11259c29cbf2561d49742ccb)
(br 99
(k 10 23 0x15b2d24c4302868a90d291891a8a54c27691a9a2469284b853d23524604464a717e29a4485acb12444c49904f2ac1325392e272624a796a6588e92108f54d2d08f2a53313515a60454891a662deb495d0569524e4ae92d56cc504695e2d45590e25a548950b790e25c929152c41528aaba2b40872342bcb14545695d12d464c54ac112ad8975e4c7963095a4a9b8a729a48445422a5347b2bc9d85a8d222a9592115a0fa22a56a3222a2569294d0e1256a493b26a4852d4cc5dc5a5150a4a9e5dc930ab94f24c890ae8ad4553b0bf0c51b45a8a915a29caf05a8ad2bc5555b26e0dc2fc791ed1b13b2b64643b82362a29d88f524a72b636c96a9e50c2764794f4dc0e6a791511e4b4aba5611e36d6f06907309cb165f5672b69d8a4a3655c6d8519794ac26456a42126488959214b4bf48d470c519614d584a89210c325ca72620cb59c9a90d0cb4c51508aade95895853a2aa38a885c53b21a2a254d314544ec5b0a91ac0d68a91610d1c462a3615a9b814f2fd153565453b0d604c94e8a8b514f2a25944096248c3153909f1265499615e4348ea361629bb861262428d9a311b53c4586b4ccad8c60d2246628cb15e28a9884693324c26a98898a4a5355112e08d0e621ca912e18a4485c4712d42baa89250715c49913b2b40fe2d902093264538469522b53145416a23456a5629c2bc3492d31499a8e4783788112625a14e1f4931161526592e24a9881cd5b2ce50c9b8bf07d32d230b292d10d4ec65a66266a991215f49491919544224c5050d2d5ec4b4bf10d17e2eeb3896973286a795b4ec4ec17e8c95e4351b0932ac266968d613216c3588b16a2765691e1434b42d50d2a218498896a3265a2ac0832c930da2fc4f8ad15e18a2a5231e52f0a3962314043962958db51cb39434c49b89d94e17c3d98512e48ca698319615a25c4d5310fa5b426a9b94f2ae50c6596d48c3664bcce94916298aba2d2575250af15d32ca994711a2b447a9aa8848c2a51d2ee162a69962c24ac5354f5245353b13b2bc4ac53ccb4c423c9586b2b53308f15a0b153c5493b0a91bc4f89295e5243e8a495a18a0b6a484f8a91c45691e9584b48b29e13b11e1bd8b25a50d49126126578db0aea7651d1b29c4b4544b51c24c43d89f18a0e6464a910e2bc21c4f8c089f24c53d6b0ac932579232c4cb45527)
(k 10 21 0x918b910b32c48caa885a9a2b4b510b55c5453109f0ea5449101445a822b892328c48c5054d2aa9984c448cc51331344492a12a4596f28e08d245511724545a853d0b1962625d92313128e6289726625e14d152a53505291623a2d42a265a9a6353307524a2a298a162a23b85293e51d2114f14d42c4544544891926255d4f15750c4545b09aa9e50d332a44d49f1151152ec31a55d492d24ccc5102184294409332c4cb0871521332624b4a91360ee23c4da2a6285490209da3a6585f25a51c4d84955d0ee26c9698a1849512e15245423d3112e49a560cb14ec689b2562d41f45c8ad11e29c49aa20ee26d471511496350b484244196528234a529c4da4212129c6589b16236852a3218d5c42b48c8cb053a66a189b0a52ec1968ca16908b12042954f11905356568455c2ec85aca9a92a196368b10ae90e629514c409131451c3e962184952a226a98a5645425c4a8c52562568a8b10c520c9f13b23651c4d8cb06d31423c464568c69511963146d29d0b0514ac29c6288f1364ac3348ca62498998c512e5884d97612b3145f45d8c532ca512b03cae652d452668a95212112e538a916727c2049b11e14325c368ad29e20c4d852849ac253c484ad24a26ca70631fc53cb10b50931b54d4cc1362a5330da2c45a87f0b91621723885896a2a4a74550d4bcaf0334a49764b465a6a2ca8a95716217b2ce0c625c535672ec1845ed311495e50b13e908891624548108509724c4086b21622a58a562d214f63d3313509c89a4d58d13b45445461133224244b159c21c2bc338a759cabaf627c15e524659732fe55c815bc1ad2b0cb2ae2922669d88a8454b109c9b09714e65ace2ae16cb3824d3b10e5844b86b4546598d18c4ec9f12526a95853865a2ac18da5950d0cb2ba5bca5891a762ecc78a74d4968b4996256a48bf96227647496a424f865a660cb0cb50444a6624a4654d06586596246d332562665389f17613e9da468690b4dc04283097686a4657485aa221a9a92b123314770a71190ec14a1d9762aa9b92b04729285a8e5f8db))))))
(br 135
(br 134
(k 10 24 0x25a29c9d95147c9c8a91965d88b02d45fa6e13d17e8a8ad13d574564368551125a85d8b5484a705a94e76836845a2a998e74ec8b94a02d53719e26e5f94a3b53b0c25642b5410e645c99aee1922a408f2d429a46cb529c648e74ec22d150e72ec5494a31d4f0a7029c9488f2d44186d0b54842d445a2a17e678a919214e5d94a9d82522fc4794a45462d3925a9d9a12eaa790e07f1ecbf1125a8851ce9d9390b54546794a2426489511e2b4638ab10e3482b421c16aab90a34e326ac95f272224a703690e32c2e64390abb890890aa29b85a83697e19e338f239d3b2947d0bb0458ed26639c09c205331211b44195f29c27a5a8a9272c984ccb51761b54d2942a429d5148d3b15b4b4b485f8ed2b20ad39cbb4fc32c5f8b52b25d4b492d29eb192214150c5d88f0bf024cbf31cb513f16a6585312f15d4842c4b52363e8a099e0be5051f03d90e13d1212b55b12a126a698e55c4e5192362428f8a53b42b6638cf22a47c52977196998c98ad9b70961dccb84984b50c8fa2a15754c2997618e658368ad890a328a93926647d4d11f46c55c2358723629447c4b33ca74ec53412c8d97e1da2847b0ed2363b849a2a15aad89501ecb689531ca092534619c4396724c8f0952ac2542ac7747c2947388a8fa0f61dc8a91e2b4bb064854da74553b2d214a244bb22e5041525da9a53a9e5789c89788a86d29c29c48c8520445436a4a5541ed415643c8738af28622e22a4e4772fc1dc1dc59caf454534ad88f2451f11513c2c43b840a2a2c88a82ed151225048129c15e3b8751e42c4455511b54f0a311f29c579412d455c29cb509321c0ee53a2a32cb99162542b2454a713f22aa78ac91532c9b81dc4991e2bc5389fa464551f2665484dc7725e09490a538af2869c857a2a03b91529d5958c12a2724286d5648aa3e102454bf0f26788a8ac94e5c414f1968a93d48c9792922c2c821c2a94f5348128217e11f29cb98348fa3b8949162e69783ba369c810ec397745428632d155ac99832559252ae87908d214b89552823682942b93d29c5f89e90e0da9b8932d41dc9508f94d266a88a8a7220415a8a8b564445499840a72bc81dc2b4a747c97a8254a760c3a2a0f29497319627aada7619e454a689d9268f8ab8e71712fcb39372ec2761f51f26e22d77035a25a86539932b60e61848a9261ac29a538ea2a563484b91612d20ee9f82d2a09612ec7b048a66918a51332825842bd8133c27e579da14e33c1dd412c428c2ac578408af2fca518e14a348610539425c850a8229e4a88b9371ce31c14cbf1da3d829ca50a223e29c588ed6445dc7693d5f423e3b57d0f424c5394206953f2c45f194910408bb294550950f6144488a51723c83d863ac20bb185410ea14422cb11da284539520d61421e44dd411dc10a578429724185491b29c2c4564a12fccf4e429c0a71726795a2ec6587d0ca5cd5b0cf22c29c5da7a15e2a44fcbf3b5214742fc379251410ab48c2b415aa093e324890ab5745292547c224b5054d4108fa82bc96512226eb58378bf0772c28fa9e29e9ea7e27e928254af1560fa2549f1374955b09f2d421ca514f48cbb14f0b52242824f85596a112569763a8ab96716710e55c7384dc8f2860c28f84899628c9f56c3b96905d88356d3d13d25226e9294a498ac8448bf4944f4812c24844949f93b102584610518af1268f8418564ad2368f8569762bc0d6ada8630840847c9f09621c508b915e308a617646da103093e24cbf09d8774dca18a95ac55c73a461122fd255045043b8de67917137087126478cb0a115a28cbf15e1414dca7ace1422529b8ae45d330438a78ee4cca1043a9e1dc8108717e47c23d5b1961dd610bf45c2d521454cd)
(br 99
(k 10 23 0x49c2325489d32c399430a920c9b8419374945f8a716b3b413121d271f449d210b14a42861172d6908a125a9193712933d2727e56c32c9491b2e259c8b9432463b49d93d27ea780f629c9e84b32c1dab5947225273161626797b15646cad93f2469285488d11e274518ab27a2b42352903b8aea9e6149488932c9e8c909c91a4f4932765389292329a196ae93f27a2b54317d077574948852762b49fa6e1375742c49f93d32c9193b4b44b456896aa224c4f824ccf2a433c5693a2ac9ea422d62ba5cc9f96515d4b490a4a4ec9e8aea52214bf046a4a5a451d390a74b41f93327a27a9086945d3124453d1507693d1dc2c45090622e29e4c8ed2fc4c46798a06d1ac3d91e17e1164093e08f314a31372ac276a1824d4358425aa195a2fc4782155b133534498cf4dc4cc0a26286290a33d2d2529882fc628cf1334c52d2d2614568796044ec679431dc9282b4ed4f41dc548ad15b48c2ad3f2849114339c14ead82d2488a14f4948be24c4a424cb11ec368ae83689894e17e58865142488694cc4cd2322a6589d832cbda664c44eccf2464e89989d96248c1dccf4e44fced050a7e534988cf4f4274769310ed56d2115b0c793b2465ac559424fcbe86550c142a195b4f45ad4f14313a3145581bd4329c4c54f0614f4cb4547d4742325896724214c2f8ad13d12108f464a393912d2fc1551d4ec2a54f3b41325f885122132768b11212b5290ed50c24c8309132c15353c9e92115d0f48f28626641859d3d29e464cb10a4e8314cb1251ec3b86593924a4cd3d06d2fc1962c2a78f65ac62a5209d93a3d83103da764083e8615ecb59da1da32c3d8a218a1969489d9da0811da3da662f80ee6587b0be928659274644f4ada3a1da9d9622ad4d0ad85f0da4e8928b10ee51c28a2751d1474a4309214f4cb09e92924a5acb110251c9086d2fc2520da929962fc8d93b31423a4b4bda7a494a78ab27676a7e07632c9294e2662660774949e96228e8c8aea421bccb1251591024e9472fc24a4cca391932c46cbf3145140f60e4d095132cb586d27464a52252324574b592956c4a490a8e3145f83e9024789693913a0e259c9291e48453c7d28631423895106498b5851c3692f12c2346f27ab38810b985159c8ea3628e53cc59631925ac5f94345c13265a421394853b29d310ad16211e4c8b52fc9891d2a64fc2a24c55d27ea789485d102588f618150c21d4f11e768a11253145385383492623c53428ead94d32208f24c4f4632525387607641aba54c4cd3f0b61471264853123250c15d594409322d8b514e5fa7614318aad8999251da2d4bf22e29dab0a716d53c8c97f12c13b0f69e87683b3468c81355b50c45d8b2fc2985f15a3143b8a194ecd84ec8324a1dca78a711eb589f83e84e8691b4288ad820c4793a038f6a38041b3e3d89294f1dc9d51c53c51d6b2b2c189f10c1ec23c1142c90617c9d0ce9980e54708d09d11a3d8a10ce2587313e2b8a381dd472343187d11e538258b13141dc478c508f13b28a4193a12523c7b13e2e82648d10a50c628b50f620c4f8de65810a5884647b0fa4e86f32ca983da6624cab45408348423a9e8a2a328d97329c4847b27e15929c7709659c2d99e578e1)
(br 139
(k 10 21 0x12d0ee05729e589270a55bc558a932c9f15a2d4708c909f09d32ccd04dcc527c508c919a5188e8cd1fc5c88c84590b0812465c8ab192508215574744a53104a51553c628858c590b55d27157474771312a24e42e612a529814c4324b14948c89c8a50912c51d0c502a962214a54549083b8be8085812453114a5588e952112294b532c2545487d0773156508a94d1623b4448c90951654c49153c3153709532c5591d4b417c52889384a701cc4f93a0cb24242c7714a27c9492225a4391511513a4e44092d232428ab972988409421432e655c76aba2ba42d8104c48132c508ed15709e93e6594a1963da722e614a65a2a1961ec7691523696a3a23625a3b83d83d91b20426e8e96329e55412d292424950b2843687692d0ae4f835aae052b064e88925e6599a26251c4a53f14a204e12fc294951525396d2ee5a429d1d27e2d42a4b90549394c48e9471723b89890604fd252fa989211dc2051d26651c5297e17e6684c4bf02fccd1064cc8e8ad5eced042a725c8f61621730da5f8a919a8d96328649c5b22a1472622d87b0a3a62408b88205312fc1847b16b17129c5c481252c09b318146414e8ab3a0bf4c494aca55c4c4204bf1b54f08d14d27a4090613918ca90a52550b0952ac1022958303b92727e4b4928f6a3860c8117c1c4b98a799711a989312356b1315b45ad2d27e1e44b52751c28e3d93f17410a989923b82b93e8a812151c8aa624749f8ee042a628a85f0fa2848ea9e11a5f89097320428e555311475349295725e2728ea322550b02f8ee11a3d864a162944aa520fa3160dc834cc04ea62504772143e891098a2a5482fa288ee1bc02a86d51d711dc3792f0a9175152344543692d1226480ee368950a2468735341b4254369334648100f429869274274812861cc2446f4c44546d2662be8e8be11d204379150da5294e27a5349493f2ee28e2949ea621315ad2d03b8348590fa1b45a93aa38a714227c52a2a14a106a6a320854c45399212d274810b993d2864096b25a272999290a5454266a1b1e8e96229e0c91254e49693317c4a95105592a54a620830de9292d1b42745494a028871234588831523b8a5454454086204774c49394f27cc532caf)
(br 144
(br 84
(k 8 19 0x28e9d95b2bc3a91b0d62d4aa931334858cf03b89f1ce28ccd0cd23c3b4a511b2c654c938a299e19e51d3b0cf42c3d95e8f824c4ed1f3348e8871da9b824a8d885a624ec0ed432bc42c49a9a1ac4582bcad0ee48885a2a04b0d6438771164c4488ad49c50d1d2465386695615d08f494a08b547cad86b23a21c12ab58810812b42442fa28e42d6b4c4a091d68421d8d1312743a8da03690e57a2a1229194e19e0ee16c939229b8a52ec29c9888d1422d54326222c439254544547726e4fc918a50f61615348e91532e554b380969d94ea185391d4dc26e3b916494454ad967614cf1ce26e47c2828f88fa4a22c7b16b42c8f2e42c21bc910bb2765051f047a4e4c48ea2a42c558b90b91dc4e8ad9252f259449d510ee04d03b882285252743091945437836a821192751f09293a55c9f86f42caf07726e17647c9bb6e4646b1ce12a11a45411a28830902455312bc22a578e6286918b529ccb)
(k 10 20 0x284514af0528a10772724f4af07b4dc8c97e12648a760f616a9d93723c0874ec508af2948a891a364e4a703b8f646cad0bf09b97ead85fa7a8e8529560611ec4fc4e8911b44fca115a2ac9199219a09d94a5394d22a28c478ad2d52701dccb25a2845191d12d2ac8f28614a5a88717208723228a0969d9371965296a4c43b89d8a513d32c969762b44f41a49109891549c771450a526e9d96a2ac568a13244b465a3a2520be9e85313d284368ab82aa76494b98ee4dcb929c1769e9ce1260a5284498abace5389d146679160ad2645088714a494cd1166784c91e06f09924ccd13a0de4948599e578264ad4dc13a858e711624ccb0e721655813b33c4794d1844e89d8cb1b40ad276498710ee678a11cc23d27129294af24653847cad13129c4e87f324132668a53b432c2e4578530d62385f11f15e11e929231dc1dd430771fc458ae94133c22c33c7714a49d3708c91e4388f8cf39c174a38c90c9294262a39292b6252528da2623249d13148ca72ec950bb049a2a8f93714a15a9886b17942c56c858a322a28457c934f4294438c927473819e5c82395e2f2c88bb47c19e23a6e0b915e23a76514aa88aa7a20c9baba2ce4ed3123a5f82b45c99e20c7314348c49c2b65d95e1dc498aea1647ccb09d93a24c678625f88311e17ebd87305732c4fd0b2464556b26454c55ca39674fca19372d214504ea8a5ecbf47cb191d56c59cad91f4f44f52309da3e0c2578a317659c2995b066a76514bf11f15a3783224c99a2e53733d410aa8c24dc8f95b23a0fe19e4b48e9229e86789127aa6891856d23244578a227623a5acaa85f56b59c2b6b5b462eaca867a5a15b5342450b23a1c41caba155a14c4234a50b5ab642c2ec1cc9395e09e0e61399652817cbb48c4f48c90b23e5682948f94509e8de98893aa65d88627649c272378e659c4b4bf33c2162f9924e85353114516b49d8d0d09311855b0d09191850b08e9315355d0b91321c81929883999e29427aba47432d2706f08c8531bc9dab642c8f857aba5d93a15a48c751b42ec54c85a4e58c8e851c9c97698863d5b29a5acae85c89c95e09e5d8a50a554d434ec0ec30e9da32508ae85ed5d4ed3d0c91852f29d93d2b64e49898747c47c6b454a70cb19221c9689314239c41828424d3d29c6597214e67849a164585285096328a4f4cd07b28647c2fc8a83d8bf3355b236464af0bf28c4a8454bf29c17e5795a15e939da40867876a361413b4679421270810fa9b89e95b22a4c99a3b4ad0508cf2761bc3e95e5285091e28a1069d8af07b49cb508322c2d4ab11509d24e1bcaf14a24ccb08714a2b48d93129c4c4494cd04dc1b9326793123a23e539152040675753710e1022445094e0a62d87b2944ec33d1b2a247465ad614e4c52307b3b4bf165048ab6478a50cd0771410fa2992a24e4c8b514a8f8988a522a2625348a84c4a562d1f2b65385382464e94e4fc679151dd4308e8fa25a16c990932d452843a4a1151dca72fc62412329c9104d3349289183ba823e93a1e42045448aa4e4c8378992bc4ec329190ee49c9509d94d28a1bc7915d20429d3d294cb2ec9f))
(k 10 26 0x15127454a5a4a4a296b23e4945591523610e1425f91507b59cab8a718a09d1b45589d95229e8aa9aad8514c52b22c451ca923228a8a94a276284aa94f28648c9e93715e4b4b512d09e9393153b0d62ea15ea696a25a9188ca2a15e3da4e145252214a08918a95a4c527214e9686d13b0ee3d8a9a2a8e8252a694248c8a84f82853728e3d93b0d6ad82594613a4ec22a285470a12fc47d672ae1f55b14d12c4a95e1372765ec7b0d61c44894a0478f69692512a294a90bf2d64ecb512946c0b23d92d112494c93341568e83b93d28646c1929d91b18a2ad1f34e4cc47d9708e19a1ed1d22a494af12d32e4ccbf1650bf4b53714f23a25ea192905fa7a23a4e44ed4116d5846588ea7a46c9496b13948c772aa11f1f44a88311d264ac85fa5e50465852a5298aee1964a45a856d1d47c7085751d2944f51b4dc5049489110e29e2e8b50cd23a9b9230de9688e85f99a16b0dccb13d5f45d852a3e4b4578335371dc379234940c2a991b24a3ba3e60ca887f05f56c4c53d19e5cc262a796350c508a305d9965288315e7393e0a28cd1062e47091d1dc409312aa2524c49e90b2fc4f498a5abb94324a11d27c27d2d0988b956464a529b85f81dc9f5dc708b9454738ae13e14d27cc093925e3352514a2e470897a6209f06f1960e47733470847c9f2945c8998cf17632caf4a446c919ce11f27c8159c47c27c7728614f4f427d1f47447c950a7866a524fa6e27a0ba9490e2822649e92914a1f53109199673aae2d22c26693b2d62ad4705d95126e33c4793e13e2b8e11722544387722c23c172295771412bd1f0de56c9994315f07313914d5146695ea393713753d2511d14128e578e10af1bd2d07755c2c69b847c91a4a3347727c2ca51c9b8a12165cc9d92f23c4952d112584870a315e14723e5785cd47246928e11dc2ec9f28615b2764790e23e0ee578ae8a82bca523a1471eccd3b43140da989761068f9ce23a2b257967286454cf2a53f)))))
(br 134
(br 138
(br 102
(k 8 15 0x25c4d92611e2ec871421fc658909511421670974fd3320430c770a11262e43693f2a20fe3ba9e5fa6627cb38a9a4a1922769284f96a3389db220bb2e430b0e12e4845aafa27625c9a88e2b257c4b8c32662b83e83f98625c59d2526a3b85fa5a08125d2347c61c42d4f1774cc5cc9708717e96923256256af82fc57a5ecb88d92b1dc4b4918a1b2e2c6b98aca56266a7a7e2ee48458d330ce4eca7a3e0a9246928bb16924a5c85c91629eb58ad1694cd6733c1363b92b292b1a7253ca11721b4a891f08912e3b97e0fe5c41fca127c65808a4089f284a895e0772da1aca119685832c5f897544a48711d517)
(k 10 28 0x1365d98b29252c3b8ad28623c8592b047a5e4389990b4fc26ccf0bb2e61dc9287f2b68f88d96716261ca8963142031a3285818d3333c46442a3ed189791f56c1b45313362ca185883696a2a49b031a5ea58204a52eca708d8a12b62b4b094311e97867a561ec5598e1671422c4af2422a61334e45ab425cca88578c68a329c2d451ae61dd59167097ab22d4a748d1f015e11e266248752a4bd942d085084bc810299021b9595a5812a21dd4f11f16c5a4ac9511b49099e14615e9788b25c1463b8c38875649783baee0fa4ba7e5c85cc872ee48c9982948714e1365787f0bdae69f82faa7ace5c84b4578b92e6a79215dc29c53cb915e4847733c52c9598e07f31c4ccbb8a7ace2e4908c733d5f04097e484484cf0bf2ba9984083697e13f6fca7820c294af29e36b0eb9836afa2a44585293e08315eb999e15e9690e0a14e4648b124a5b4ae96529a4a4548a68da15e5ec7f15f2d44e4a195f48437620c6597e4854b0bf0a9102578a14b4a7010ca727e4ac5f96211e1fca12422b42c45399215a2fc3517d33cc74bc2e42425a8cb0ee28c2944f8a30e617428d7b0ee2424d97e08d96a4ccaf8afa42ca85d0ee578999250ee15c3083b95e26ccf59c26c518648a54cc544b504d9922e4154a110a1532bc5c96a0762ce484af0c936c3f8c616a2bc999211344f48f1210c95ec3f933121204a557c5442f628c3b2422ce484af1b616a2946488114621454936afafa04daa2604b697946c2943f15a29a4e4810b1036ace5785296a32c4d8771a4192c085297614a908ad1522a84084d8a51b43b8fa8c94e8fa76151674578124a7604438ab0a50811465087924a2967683b9722e2584448ad0c23697e0da2e4b101547f0f25786d11222c29c8714a6489f08717e2e4b88b113615e52858a3e2e23888f89b1525096a06494e8d98e8b81fccf06d31e5acbe84e4af90228d7115f1445488c8c2102c885099e1772be27cc3a3e2a45ad434844d5512964b4a70398a92de1fcbd8a30da27ca72962380febe9351463b8ae23233850833ca11724096b26a32487053a86242959512d66385a85795205495e9792b053afa1dd1f2042bc8fae212f33c2d8b514610e9f851a3e5084ac9788d9432565c48912b33ca131c2563085183094e8f89598ea8ab245c2422321cc3fa421b44499b26656c5d98d5dcac86553b2662ec51a9a538a992e14e57d351775cc96a3e21c29c2669d97e2768f83252d14257c8f88fa661762acaf09b14218c4592ebb8c397319d2f143276296484bb95129217ea194e2864cccf0ad2a2524b9abe1dda704f92e2fc6794b25229d97097aee4cca5a7e15b2765397330e4fd0b05a5812842956515e2666351f19b31696885afe1360af42c3f94927e47c9297eb9a2eb181850b1774fc29d1f2560af23e30ac225226a1a46145c0d2568b96046488fae20fe1dc4f8851521b4339871176045c82947f1691b496845c553245c8a929c2e28b96113b47c8592b28c25a2a6b8a765ecb0a66112439021121a41512e634877184ad1926389789f0f619c9589b02a8a945c6794622c46c9592d13f23e5185184a3b8519432764fc8b92f15e4384bc6487310a53847a564fc29646ca745c3b98e14e1022a65390a0a7684a914622c23c6789794e63a6613531c8f87b13622c4f8af2d4a153cc3))
(br 141
(k 10 24 0x59c8f8a51122726492329c25e25e13f65c9b33c7391726e1ce4985f8d619e3b8831412b62829f9532ae0a61a55147c5c49a8a88a22d50b5b49599a17115f54d3925a48c9f84d8e712f17d5045a8c914a8f91733495aee2722722cea8a6a26aaf8c313750439d230969192424e49e95747d7722ec5829c858a096a634c09252924f42a55d15d23e1924889794e0ea548b51ce9c84dccf11f29c4889295d2ae5048f97e11f2fcb51cea89724b40bf25a294b294252537031d2d33c85a5e25e0a125e5fa164888584e44e5372a26794929c4d89ba5620cb39522722bcbb15f26e2be272bb93f24426ea895d2a422431abb92e67c28ccf4b51f11f2d4c30a112f33c55c5dc4dd3f2b61764b83095e8f8bda560fa48cbf11f1145ec5308faae37a8227a8585d8a317e29228ccf12b5ec579862f62fd250bf15123e24c9f2d4cd5641723d88f91211231ca918124a5096517224c5d957504638a086193314631c3f9429c89e971302ae8b10b695926654aa21863699e099952678f210a2a44e45087f0da47cc32a25282925f8bb13631c3b8a123e6187b10b4fc910b914e27c6393f1125a847c56cc72ce55d3f21645c9789c98116225427c5a8ed28414e2fd3924454853aa25281249c8852a24942a4c72664f4a70be1512a52b15110a4d89c8f26795e13347c9b8c715e1590af06e55c8729c50461a562fc9b8284c326c11426c8726e3699e45d2d0af14224cab92d29247c47c5dc9b83eaae1bccf5042fc2fc9595b21c17d192a0aae8fa5e45ccd0bf19a33c36c6696a07714e5c95219a33c588a7294968c748d4f05396715a5a89fa5e1732ce9f89faae0725397e13ec9852852a5e1dc4faee0a890e5f8f614a3344f91205cd392422fea894ac282be53a7214ea893d5dc5f4a795d5051f027d21574aa9194dc0b529c9b17627c5c848a6e2a46692d2ae9181b4ed31c3249193f39c4dc2fc4dc14ca930c5cb7614e1026188fa7229424a9b88f9864f52162c6bcbba5a5cc14ebb9572e657823e909251dcb98a326653cab89295714621d373342e45884b46d29caf9730ae4fc0daa78ee48419ac39212fc18629d7747c3b43eaae4d99e9d8578bb853ab65cc4994f2843b45fa7e2ec56c2157105390a509412e42e4638950d26788b84298e2bc56ca71360fe31cbf03eab2678508cf09729c612c40524084093d634bc9810a12c44a8650aa5284b8b109742c5d8ed0c314129c5e52b0ee3b4564b133c3b4a52a4605231411412d2679331da36831c5da8219e216408c71da2ec2e49505db02548a54e44e450aea2447901fc7692e9b93b0da48c4f8a51374fc3b52f136152678679865cc26663a562ec33c29d2f2bc738af84f4a714a4cd6927e2666792f2165fa422660934ccbf050a7e4dca78369212fc3b99e19e859173351d)
(br 144
(k 9 23 0x2548f8a919a2826792b25e0a748ca99512be4bc0de1b54114a1851f2e46386684f847c6690267aa623e5acbe8c913330c63a7e13e33c1b4a718e3b54d0bf0c347d290a9a3e31c684285330ad9862e51f20429cc90bf24c76a5e12e12e928930ce32aa98b511623e25c47ca713752467867067a6e5244dd2925e14233a666194a1964bc1f4970ce918948cf0a747ce717f19604097e6195327e8f95b09ea3e4cca594e55d0b58c14e42c8f9861862ec76a7e25e15a2046d97657c5f95727e3b44992e03694e4b82ecc319cab84790e528c7061a3e678e70bf0fa47c3792516a29cb91414acaf0af12f0bb534668b913f504adaee57c27c768cd252b3a3e21cab8da18613e9f8a21734fcad81193b447a66ad93f59c4f87f2be61c858f60f61dc958a710b1b424c53a3e5f93704f573256338a68a71da978bba961da15e47c5f94e4e4ad8a919aaf87681b4b29294bca72e62385f8999daab8bb96723255c8709f17621c5388f97e4ad3727e5288c93f31c294e715f0cd14e2a5372ae61c9f85d9ce31d230af0810a315a15a5c92a27c4684994215e638bf18422c9b0bf15d0bb1d4b91b41b4172309026181cc6d186176459252942e42e49b0b96744cd950ca5445295211f09fa3e40854a5e6184b17d24c4dca512f1761dc8b08b42c61d2508b48c55d333341166183994a2a44bcc73b4cf4ec186af95713e3345c89b19627e579290cb24c5d89f97e29c9585784b8a715e99891aae6786784ac2fcafaae6046192e2aa52853aee4fc126ab99e998ab8ee14133d3b2920cb0a52fc4892e2e4294a915b2ec33ccd48cb9a6e0c756c176578c7252538948de1f42948b0c709b29c14e57996286678639432fd3309ba76246638cb3b52f12917673833d2b42d1d)
(k 10 29 0x26e5f89b9863683d9420a26d88b137246638a7ad245c3b45ac4eced3421da50a3a594555791175249285389dabe59c9b9571724fc8baa22f223a47cc30c32445288e95e0a7126ae8ad15e5c923232c68aa8918678874d55112329ac08aa9511426049a92331c5951953c4ec2e53515130ca496323aba81546051d256524c305394224c4388ea82544c70409864ac910552ae24c8e93629429c8e97613665829e5391d2566797223a3b42bccb45d692a414e6785f8af0cf47ca4986112152679360a72165092e1420a15c4b095153c288b12944f42fc2144091f33c574610f6a7853a2e5c8448ad94f15f47ca494b0a1256b49864885788f94918e678f2085152ad8b394a08133cae8b695d4bc5558553c928ad95f0a529c33d4147c14ead9225353b04785097e1692321429e8378aa4088c8b218ca712a5286118e17229479282117294a916904297e2c40f25fb0229a9ea6e2bca18a1b0a4bc534a093747c4dc14e8b99622e8f8afa5ebb92e25e29c25c2c4a124a30ca78af0be6393b0af14e8f8214a726e52ab60a918d4d4a128215276854b1e2945899e8ea7215d4bc48c252ae9512953b17212b21d3f13b24614d2944ed231b653891aae8f836a6e0bf21c9b84395e619170c327e224c72d414219e8f8c91124b82f8a311726c0fa4494216417c631865f84a4cf0488da2849297e438204bf2be47c4a48f8c92469b91e23e45c5288589325caf14323eb089f84085da6e5f84399617e9289484ba469789493f2bc4dc5949a93925e30c970cf57d1f04b8ab47c5f94126e4a51758c2ec8f825c47d3720448d572fc4acab89b17e47c47cb094109b1bc4592e6785f8af23e8ba3a1962822bc874ec2a25d8a909b26e5c8ad1654ac102439232fc2fcaf23ea799a09f845af63697655c51a82584a88ad85da3e488ab1524ec659ce4ac998b117e4bc0a794e1dc7392b4ec5f9361542b4611422a4cf26e19e638508bf1ce31c8716a45c29c1251dc26ca733c5a8bf0cf31c48a9e25e7391713317e4ac8b91f0bb0559628b93353d3f14125caf0bf0bf15a2a48f99e23e4fca78c92d621d290cf04a92e8f9762b625e6793b09709b33c64aee6dc53cb78ad8bb0bb1332a6b192ebba3e538ad85bd2b1525accf26627e4ccb587753c9d8998c916a948648ad16a5d88f92211f25c6794e9b80d65486d25e678998cf12f4eca731c2fc58ca713f47d1730c15a27e5f8be1442b68f8958ee266439121ec4cc1864fa3e24c4592e0bb25c9f92b17e1fcaf021c5f85f92b2853323ebb85f88b08b1bd57095aa255c99a6e0bf087205330812669b95123e0fe28d97246c08a184097e1dcab94f24626695853d5747d4133c23c2563091f5044588f9762ac549ce13e2ac47c17c929332fc8915e5a5173352d))))
(br 150
(k 6 21 0x256162988ad0f628c4497e21c458b510223e4f89d08529c08151ca72a2b482eaee8b91509726256c8f9152924d4918cf46c29c1628e91547c7688f15e33c8c95231c4a921)
(br 133
(br 84
(k 9 22 0x4fc979370cd47c5088f9862c44c419636a4225c2762851514547c0e68f86d5349b84684b8ee929722241314d428a4e0ad47c0c611a2693b4c4a69495cc57d5b48426257c97a428b8890a4a4e8a9861172b450a32050a2aa49191494c4ad847a6e47d1d11d384a708a89304754d524aa8892ae1270b4ae22d515524aba2e4654f29cad8a7a6e20c18c8f2de4ac9f90e2322ca989512925e4928c6232658cd27612e32d8f0a713ca2a422625254f12129e5142648f4ac0ee115315251624c52b14e11e2ba2348e95114228a8aa9ea481452752b0a7525150a393553c4b8a70a71dc95a4a26230996025ca71dc4c93312519415d2b32d2149c53c6193322a9f89880da1794ea783795a2622e64c4a732e4fc29c8a93f1311228ea9e2c47704ea428c82748e94926a4e4929191dd2b1312724fc8c93322a6284857325641a2e0515275248b939494464464bc85daba53852a2e12a2e612ea28a6a325392b14a618988c28ca92a4214a8e93f47caf14522a18a24e428439421dc8f11d08f2843b8a31acc383b92e14527649cbfa42ab808f2452549c4ac1ac47a420d611e4ba4aaf84ed214651f0b994f49429e93a564fc619192661862328fa42b381ad1f56c11e11e47d2549c49c531274c4a4892a7224a3b93f266465371a324e1cc8a89395527222a4e49a88aa622354953c9789aa3e1120915248fa9e46c29ea48ee9284554f26a9988aa32068caf18cb388b4bc2e48c873122232568232a2afa2b69a98623d1f484a733c46c9f92b23e0de31445a4e15e4d4cd1352ec4ac13247a4e4fccb12b464e7)
(br 139
(k 10 25 0x1271dc62a2a2944a8a4a6613227a2be22ac5851c2fa42454a7a6224228e2347b2ae22aa6ae63b89885f4ac484a5077131494a791d098ad28a88aa7e4bc6d2320be4ad33274162368cd14a4a89f86d1024ccc532c3f86683fa624651f1350a39491b52714d4cc429392361732bc648b907712112729e319964a49111606d14c1395cc9130a53c7715a4cd4903086d18cc0a3e0a24288f86d2d22149996502fa422ac9c9964e847d212524649c91b266a888d912988b508b12118632c5792215429e5096a232428939211424644748520432c9d09d10a4851b2942be0da19c12436ad23161b42fa4e1863f8b5524524368618fe24e5aae62e214a3247f1511b4398b52bd4f14906bd4f16a5c54902f4bd27262385670278ee2bd6502bd691b47092132d1529c494292af83254949d2b05ca563785945f05c9422452f12f30ca70fe4fc5dc4093325e1b445a6e15a57829d310c31722e630c5693d57cab98519a15f4f57727e3b829cc34651f0cd048a421b4a891502be9092954c8a893ae62bea395727e3b91923e4ac9d2bc5c853a666582bc5697719230cb184a43f87530c658ad1728fa424dc958e1095a729388c90a15649c8f8e11924e847d7311f32c9b92b0af4cccd13746c9525c23a9e84dca14cc2424e51d26a5b429c18417c4b83494a4e92f484448b14c44853f29e6584744bd315cc9ba3609b94f46caa94d2669c935262a48b38bf84753d25eb985187f53ca11494ac70931050a7a27aa78bea62142958b195f17c4accd10657a2a15e27265a3229a09d196a68b9a7a5253127e8f82968e92523e4b861a362fa06589d32d475ecaf32646ccb97f2c659c545491530c090251d5f47c3353548413a90a3a2153109891d4847b11229e4844e9512ba24266a7e29e4fc4757729a94898a3211d1fc1023fa922ce4ac971811c24281e8618fe385650708fe13c30d4910eb981e99619a24a53d691314844c4908da28c6592b2bc4d42bd312421fc9f94b61c53c27aa3a4a4a495866a6225629ec7a3a28e9a8668b695e15e92865a62be93f13f252a58e15c5151dcbf)
(k 10 21 0xda4b97239c9d8b28e713f4548f13a11e5186b05093123c23c53d1530c5245f49c1ac4e82ea2a5887733c23cad1562d419a8e92505091f33c25c61a3a334568af33c9a88951473a5618d26aa2a7e24a9881929894d29c6585146f39caa9374a45cc475370644a74a48ca8a8d84dc73a5646c8e92f24e53c4ac6b196256494588e12622627391951453a6612b4944ac49c8fa4a6789394e524988a7a3a46447d1b27e9c85346795e4bc8f93f2724c49491915639c9d2544749384542845789123c4749727a93939262464a392f26e27e8fa560af4c48d93d23a4644e93939c8117e1420c30508d21425c94a958bb33c49867afe11e1a57301b43797f2bea4893262938234a70ad294a68a111a2757314c178928ca1ec2b43089d1762bc9747c49c8f99614e14e5e51f31a515190cb4fc12247cc32322ec5c8af12520c9f99e0cd24c5548f88f97214a508ad0832bccf0af19c24d474ac9500c439a3e2e49525611905da3e5389d2544187f10e132478369964ad3105d851caf92730c8e94e23c3588325632c9525c3d91527e01bd1f5f49a8bea4a2be5392a262b599e3b8bf14d25e18613130c772f654c4c4991a34651f01dcc30c28f8935e42656b26625e4c429a4f4510244c34f4c28914f45154d2f627498ae613a8c92e8f85349aa3e55447d492323684c52709713d12f465310971dcaf0bb27ab499608d4f42bc8f93a5e4a50b9454a70c323e14d0c323e5249da5e5385399631eab8c654cb3ab623e9f84b89d22a4cc5c93f0cd26461a5604ed7b22a554a71154ad3123252426253853abe1d429c3aa8a2e69e91947c4ec2ce53a5e4e44548faba6181d49ea3e12b2ba8fa8a4ed4714909a98629457c3c8b98a2a287b2328f91d68c026a8a4b8bba7a14a8c95f47c3d91d22abc96b0618fe59c5d898afe28a95895b0e47c4ea7e2624ec8e9394ccbf04ed3f04ca924ecbf13b57d7713f61c2fa4fc9e9354ec4aca159c28458caf29c4c42bc9da569389d9272324fd5714514530c8c8be89ca9a4fd8727a4d45157947ccf20521)))
(k 10 31 0x26c4cc57a7e45c3d897484a793718e39c6784ec3982bd451ec2e690a7e1369188929e6d8e719e25c1b47713e4f51f25e04ba425f95e5242fd391213b465a2e52ca7845d334fc678e71214dc1472728b8b92ca9093f29239ca79374949d88b93f4ac5cd4503ba2e9192f0494bb02e46d176539372aeaea4226e48426d252744853f02eebe9374849f9412ceaea8a1cc4b83b49091a194be8c94e51f10a3353112b23e4949193727258cb695929e4c48ba520bf0f648c2448b95a18e578288da2965c955176908aa90a0bf45c26e31d4529a998284ed23e24c558bb1862e49724633c528f208b8ad1da29e999b627cbf09711656c485332621429193b0da638e719e4bd691432ae4ec45d3305f92e5353729e39c9791f0c0949484b795f29e47c9d95b1ce3d89ba7e29467aba22e18e25c9b85da3e45c5082ea429985fa461763d85f14a33c9d19a4e51d15217e23a6d92111f0909451e44289f0515331326d9221b64b97e17e3ba7e17253848c9897e5249a848cbf4742451f0a891f36c854dc4749f89f8e115ea28a2aa21c29c93b1866385fa5e39c2ba9e83b8a115e908485314e42c4e11392151705f97315a578c703997e9f93712623a2fc971422828f843898a3e9d8469450f2488e10c918a2847b13617c4495b0ab922918a527436c9a9210e145cb519a23e548cf46c2d427cbf14e8c82ed3f09726a252528cb15e8b88ba62474b4895a32534679232429382565c96518a27627618145d47266578771265f84acbf1164cc9193b47414614e479332e43987d02b4469394ec9891b29c9982fd3b266b383b83188d272604a70a717d192bb88d2be4cae614e1dc17653ae64cd3512119224a29a29d215cc1b4909735f5472bc61cbba3a10a13323d3b0774752308e87f5cc5394326648d1747cdb04d8e147c9f89714a3346188715e2fc8b93e53c9392f19e05f95e9593324623a8b8e125e49ca78c3276638cb1422a515))))))
(br 102
(br 135
(br 147
(k 10 27 0x50a964ec24c8f12a2421231c49d0bd54c5ccab91f2e4504890af2b4424478af09727c952ec2546b0aea3e4844986b2861dc899ce132282264348908e25047704c91a2a45b0fa4cd1715528a494a783ea7a4cc8f9021023c82047b284102468fe254af0ea22427a4b92922a2547392609d22a908a527c28a4c4771124cca388f0fe2ba9e8ae93139c4f8988a095d22e2e53d21227d210a6a428f97a22e4b43f89097a2bcae96a0971094849491525a1e4770c61fc4845743b1722048f15e0974849f2eccb0e715e2844485d92123c4f8a928c2ec42c3585e8a32962ed134844853733c7181470c29292d1592845a97a50450430a12ae91d22a4a4b086781dc4548495d23a4e5735c4c78b52ae4b4949372eca589292d252c8892894a8e38d411154ec1152bc5aae65849da160b9a169292d22a53c224b527650aa612567451c51c5a4c935a1692bda122a22a2be4e93d5c52513eb9814c37a7a38c2852950427a4e830a5233c71915216ab89490930a5ccb0a7622a27c32c4f53b2bc2a8494af42c848bb1c65aa42065942196a090b097484484710fe5fc5ca7a09721651c5293a4b48aa4a0d64a54f03592e29a85a6227a3d812e6596f25a1fc71a7a47887013a85ae64b429a4a59ca188585cd252964ea7a27a9489e90b32caf45cb302e61ecb324c96844a769485981541c5092a45a84a9664849313e2bccb0166b889529e4989f14644c98a522b4549091ac2249b859a62262102584989662244f8599422625e8a08b8941495670348a117a39c2cc9732c9ba422ba9da7a2462525994607b5bc1546b28e568a908f24618c3e8892862849d85482a48f03d2347b07b2bccb1461ac56a664e82666593b474665250cb4242d28493951c44d5315d0b09315745dd715d44a9530556652909727a5a440838a8e384919314b40cb4f4739291924ea425d84c941049a268492506b51c4953d13b2d6a193333c0b324caf02ed6127a6591711224a48c899662b4a7851ccb0b345c3247b0b328c5684b9761252cc9316728a89ae615ea993a2869d86754f2a696a2a276282968af3b4c7)
(br 112
(k 6 14 0x23a11228c24ca1054d092ec9891e45cbd04749d42c99aba284bd0fe2945f99614f11242c4e97a9f88b92a04e92e4249997a548e3)
(br 133
(br 144
(k 9 28 0x7727a5cc9f86d45c24a2f9762d4274a92c66592e12e4282ac972540a6b993d0ca2e43e97a1251dc6596347c2f48327613a5082e43585c91f1dc970fa284424ab0ce20c4a92609e82647751ccb23e4b86592a20c7f10e2b4518262928b50de3b433898897b1684876a7e4b87f04613f45c1d531131574a2865a1228a4c52517c236594568a125c3b95721c9d96619607d0972765090224c5da7a2f44240419daa28872d4388c9102284378988cb45c2d5254f4b305da7a5c89504eced2cc425310b30c39269887d56c3b45f1471da25c2f87d14210e16cb18ab0e61f47f50c25c4eced20c4ed1f1090be5d85089732c6513d1434248b8b914715620c329090fa00e5095543897d25c2648d0fa4e84e8ae1612ac378c26584eccb5fc274658cb89d4944a97612a8f8509da3b82d48312a47cad8a92621dcad2bc24a3984b88fa4a2b48317614a59859d31424cf1c616345c8e8b9a8a0ed4753928e07758c21c5b1769d851d5d15313f51d790579024e5171da28e2e4ad85a9da32d4517914757476a769e8b18b2a7e274c395d2523b48b825d634bc50cc8a3a29a84ace22a2e25943aaaa4f417a28c7f09793f32c5c8ee38c359150811d5171650a310e5ac32caf45c610bd0cb204b58fa097594b30cb0598e2b29a117284a622f229a1c4ad840a8aae85e96a8f82bc2bc9d09d2aaa291b0989962f9810c0ae228e658ed29ab190209d2d254c8d92e5343685356507727458d674c45accf2f42722848121c27428a3095e594509662e22f41024ea9a2d6b284e834aca326989668484c89d1311664f4559432bc6591b2a65dd17494bf)
(k 10 24 0x29e26e32d3f15e4f43b53b474a125e51414d45ca996329e11750ca7a9629e2bd3d057a9e548aea664bca1495691171172cc39c9f97a2d44942d65e84487545d1d1dac88c89254541665488201fcbd474a12661372cc2f4b98a30fa5f8af2da8b8ed205391150a91da4cd1d25e1532cc0cf54ca10e2d0915102514aea4aac823a34254cb2a4a4bca15a42f42851705e4395dca395f2aa2342aa5095d28ec88a91da595254e4a280b34dc9ca4a4ec9991f25e2a68a942acb624241423b42f4598af45d1d0599429e91f28a4bc16b2f4a10bd574294498e2133285594941429281b49145d1521229e2cc9c8548b309ba7227265a2e574aa8bb15a5651d14d0a7b824e5172aa6b4cc9672b257454a4a15203f9422cc3aa3a24a9c8bb1262989293217e3087d2f45a426e8eaaa4bc5a5254248160427a5f89523e03095e24ca68830976846052514f644b303d8b345cc88cf1dc8f94294853c102508cb15627a114448372fc32caf45c24cbd15529e24cae89fa7a4c853ca9564284112509390b94f5691461c4489da8e92f059465a6655d4f13d2b64bd172768a808a8a8895a465824d1d29e598cf0930cf5acbd1690b31468b9392a65989e9b93b4264284ed604af1722725d85092633c5a4cb1ce14f15e58c268895a4739472ce2a63e97a4085082cca1192ae82851505099259a2e0a12a4790c42bc2725095d2cd590a9a2a208599171172bcb284e92639c54cbd1c432c914940cb4dc9d89309ba7e4cc811372f49ca3a4bc2d24e473aa632c5f9654950908b97e26e12e27a57a2e16653c41a7e32c6794224d295c40a11662a42ae9d95e2e447c9714676a3a27253d150fa4fc2945945354312e8a93926e4f44aa661669789ca124a56102ca204b5a4a5f823aae8b32fc4699e09d4944f49925c5945f54d424739472f411d554a79a12649793b23e5944753d0de254a28a90cb4549487d2122ca53cb31ce9f83d8408218a90a30fe0e23793a5995e0a6264548b905f2bc5192e0be53c3da6e17a2d82bc949664745c8970b32f48504b82285a5250e24e95e09d2da578bd5943a8610bd224b31dc3985e8a5166324488a915a2e44a9561ac14c5981dc990fa2544084c8530e21f41b8730816142245f1474f4970398af212408a395608448ad205a477264af17a2444487d1565f93a1021125f8c21bc2ac5986f0e653c7502f97525cbb94f0e6359962aa17e5790e156738e345d31))
(br 84
(k 10 24 0x4692e53d3f22e2c28681964491e2ac578388af0de284438ab53c32e9b92e12e2bd4308311d4dca28a7aba23aa192d03288932c9b836aba92926017ac26588f2468698e167494194af16d53c2421bcaf12e55c24cb552c24c4b95710ebd93b0710d615e12f2bc41a262bc59ab62d94f0af1ec358c8a5a9284996a2869d98e16a12e4793227699828424a9091d24cb32ae2e45795624a11a9885853112f27292a7e12d4c5330af09d15b4fcc750c2249f96626228e16558c6528a9296148444c25d3f12127e6396a15e0b524d2d2722c6998908934944cc754344fc4fc4faf6a7996044a724848e90d0891732bd311311d4cb1390a798952d252e211a988ab16d312968578a112e224cb2cd1745423427e5a97b1325048eac215e2989890d59c928bd13723a2d48910d57411a9f8b912623ca3a9e132494a0a428f8908999267382bd130990f22768f8a10de1ac639370992121bc971dc2e43792509086f1dd1303790d14256a6e07726e89837a3e298af08f8ee22424a3b942264bd1470790a64948488d8de89889835877474a131c9303798e4944c9460c20ee378b9a360875cd5b12d1732be509120872364dc9311d28e3c88ea9623415e968568774844b55912d48c9b93115b25a55d1d10e37861489495411232b29d8c48869264b44353b08d21a3285791332eb2856c932620f689889acebd88982b5472b62ce498872bc5ed2d1bd092cc9999e05e05753d1510e11c2d89510615e0611fc3886b07b19c2245790e5089684691221c832cc1ec7903f85b284ab8de05b25a47d610f22843591e06f0812241fc43942234b30ae4988f9671061e49b896a2e2982bc50841474b90a113b24c8d96a05b08d08953c9315e2b64788314f112282389212cd2d14b2b646d730b314f11b494b591524c23caf59458458453d41122969214ecc713b17b4b48d93f1150c20c22b8830fe1cc4a95e2944ec8f1723b88e8c72421262bc224b34948f92e1724f846c56c8d94216cb308f24c8f946768e3)
(br 161
(br 56
(k 10 27 0x10e4b5412d226612615e67867ac64b5414344fc7d0bd4c427633c3e82e5ab12d2ccbb5045051f4842f48f96a2aa50498a2e38c294a089d1422d4ed01daae9421228a8d08913321429fa1a20433292ae216a22ab193f23e47476b02ac87925a21a1a12669294245c71832cc29428a84f52d19e32c9d90251445433d2527e4b421a92976c0892892a7a4cd715a458c99838d2f18e4cc9195322eb488b93347415e9e8bf22e61c718ed5744748b93a16a16a5d87195621a578a397a96a8209d09d2bcc711d4fc2ca8aa2e38d310196328772bc2a94d25a1d54727e0bb1963b93a2bcaf25c378830c21ac3f9962f49288712615e6785d9722cc5aa7a11d2a648c992d650431c3e8cf2ec48c6124a2d48b97e14a176678a3ab64fd1f09e9455f41a4928815344c51709ea2e8ea2a1631fc4385998e768e3485cf0ab11521a4b8e313b33c2ac5f8ee2ca8b85e9ce12124c8a88921a2542fccb17a2cc7182cc971225d892a6212a38c454c7176558e74b439c658c717a0750c47195615650825ca114a2ac5e8e709931c430cf22e598718bb17a3b459a5a12e2ac32ca51422aa7e1421ce474a991711d574928738bf4b54122a1ce3b467979244790bb0408b32ec8692e24c3f8254cb03b9761ecb309347c494cf51c0ec33c5d8eec38bc8bb28a438e70bf19e639172bc2b09111d2843b48a88926239c4a8769212cc868e30bf32d2d09692128455055a5a25a5097a23e38d991153325d8a09722d433ca512d1c63b4448cf1171da598499722d421ca513313331c8b87d1da2d4790b31560f23e8b525c5ec638b30e345c494770ab39c31c598cb25c31cb510d630bf18e112379251252cc5a49994f28431c7d0e345c564ed1452d53f024ab292d1bc4691f57c20933106242284cf0fe2947188b97a32c738658b322a38c218639761fcab0448be20c508a50658bb17cb325c0dc2ac7714f24c4cc970960829d8832fc9d065865a8e1662548baca564c888ba9e2669885ea3a4e90d0bd47c2048685994a0c24a886a9e1723e87397a4ccbb07b1251254f498892a4259892a2647c9d99e5789222a1762ad3f1c639c4fccf05e9320faa094f07f12e14a55a2e1bc1323b89733c504e727430ea08f21963245e8a1040a425f8b30b353c5aa5a14a33c9f91309947c4ecb30fa4c4504ad91f4748a82ed4123e8689f90d53c5a84f41793a8b95e29676aae29e13a5f82625995e166868992be0af2cc5cab64dc484cb12f10e0ee2bd472ca4fcbf0c74ccbb0cb1662fc5e55d13a1dc2ed3f22e3f8598408b3274498a522509)
(k 10 24 0x28410c5289917210e9980ee4e47b51c8fa76254af1260a12bc9f14713c4ec10c4995e598598bf15b27c4883d84395e20ca111d2e42fc4cc5794227c7313724c5b057a76b589b91552c06d1cc870de45c3b821c7327c6b02548113a599410bf264454b51226382c22d698ace54c36891604408a145d1512633c4a91f2ba2f4b894100dea0a7a4e81bc6b0991eccf0fa0fa8a8454639265a8ad91545d21098a2a10e8ba6628e262a6853cb483ca829e93113f4849d0ada422bca58ad97a31c9f99e1332fc5985e99e448b8933282484988b6179484919532828f813a90a9a4b49c9312ca45d154947189f85797e2942fcb51721ac52c4dc5b2cc49844c5b27c5544a8890992fc5a98e7685f8934248d17617e434534769662429d85fa3e38c58c658ab05fac632c71a7e12ac589085f8e358d7b0e327c17cb325c17638c8f9592464c48ea821555048691523e4b457490898a8221d1d10d2429d92326421c8e94153c21c6f11525a48cb51da4255712d1252cc5a8bd12e0f68a9310ad97e33c6587694d19656c498bb19e454af13b23e27676a5a0cf1dd1307719e2cc9d0ab1664b80c2a6a4a98a422422fd0903c96629e0925997e2ac658678379664b83d85b2bc0472bc659661d85d86597e5a467865b1e0c2599091dd0d51c2fc33cad0bf262ae8ab2e22f25d86796623a19e9083b97e5e890a120a092d33cb3067966b48cb1691dc8f85997e8686788ea3e3b53f1c69b8928408b32e68e8508a59652cc5cc4e4bf484284578ee0af2cd314541ec5e86d4cc4a9370b30a6a4a474af3b471a2e17a09527c5697628420ccf0832bc8b9ce3f8ab87b04ca4249424a2bd670cb474bb0cb4353d30e1762742653f29e54c59d0d4544751f1da38c38c19e1ac1cced12638d7923ead83b47b09c259571312f211f5e471ab630ed38bc891242928599250991262450d2421384755b55c55c55d211c647c5f12a5d8578b312647c3f9652ae1c62cc55c5f0b55b459d2512a5da8a12123e254bb2f220d6b08a96647c2ec8aa1a3b455da74ec2ec04097692a1a1769089095313e2255b1154ec4c48aaae5f8e316c871850ac91d2da4c44945a8a65d85b4f452c4c4bb4542825d8d60274848be5991556c06f4245a9665787724a1cd970f61761fc2ec86892a2a4c82045e93f2655b044a2a2f4b52125f82fd674cc05b434909768f84186f266678e325c07f16c52c6b2cc16d3308a86b4941cc0e62da7aad8359da15e9997e5ac0a127435a9615e5f8ed0ee3d8578bf32c71a2e17e1664942cd1d07b2bc20cbd06b05f32c9d97e4cc4f4ae8595949d059a4a32c2425984b97e5a84846f27c1020de4e8931322452d0cf8bf2764f87332c4f44487b13a5eab609a2cc9d95a24a32c568ee0908be6594f2e6c68989411222da86aca102505332ec8984e88b94224c13a59a4a2644f88993b29e56865a7e4cc32c25c8109927c488275252ccbb0a12d42743d9332bd1508312d24a3587d2666784c811d16c934ec3d94b2cced31c434ad8adac24ec5853f24220c4ecc704eca79764f9961065089e95e13e2bd1339c63))
(br 175
(k 9 20 0x4e95d2f4a384b96a17a9999628c8a87399e1022b647d211411e42a97611332c44cab4fc8b8fe08316c23c2628f9964fc4e8e71fc1fd1504b97220c9d87f11e4984199e5785798e16123a9d91707f4fc9793914122651d2d1410fe30a9089f9429293115d13b48498845ca78fe8e8cb17607f147274810621443089f94213aa0a4a9e8929212b6678a0a1a023d4712e5a85a452caf56cbf84b9312c62fa2e20c7f12116a604b28892622629689693d272564909420b652cbd8bb18d25454b305f2762d4528b922619639c4849f9761764fcae90d13a8993307b1132eccf09722633c658a3a1a5dc73ab605f454b9a2e3f8598ae88aa2e3f8e7176a781dc7f21a2bd1f1c41ec52c24ca78fe57ab62ac5a86d14b484b193b173092ab69e8bdac65749d82049da2aa79611175049d2cc998e715d0c70a09214945c51702f8a6988908392653d274cb07744c13e2bd2122a1dca9a3e07749439c2bc7b2362cc22a2ca928891ec9d91b51d130578de58c9d98e0a344c6b0bd1728f99e12e31c2cca791323e2544787713e284928d6454528af17212d0af4ecb32262d9da468e3)
(k 10 34 0x46c64d730b63284108ea4a3b84bac214289846c8aa3e5c84cd3f53c20c12ca54ec296ac82b6328771a11020eec092964ca0894826a5abc896929104a153c4a48a94527656c7d1152524b5610a612951d1307720c5849d8b0ab65dc8ea423d88ea7a27612e328770408f608d1ec5852922e2955b03da7690a7a23aaa82d94228e4ed1311d4948f2bc4481fd4716308996151c8b94f2bc358908908ca5549b892ac6282a7942a589316318153c504047204af14a90a7a0932f64198b142254aa8baa9e13d24c485472bd2d09316151d131291754f4a7a4628e9c89b85090e31d1d4ec27a0d2b19a1316909592aa28e8988993b0ce62c9f9152aa56465272224a782bd4f14f4eca29552264dc44c5ccaf61c2bc9d1615d52912145c1022ba9baea12a5087128229e29e15b1648489955042aea9e82d53d14208d1ec4e94112aa795e9688b9570638de1124ba6e5545851327615e9ea3aad89084853b2b654c55cad9595053d2721724f51d159272aa89689c981504b8a9e1412b25155b2e211a2953d4a424c9da2615e58d250528be24c438890674ec508969214dc8985dd712b6a78d622e5dc23a408449424f94f14f21c9dade8d9660d096153c909855744ed4505b121514ac94f057a429d87126e9e80ed5b554514b189ea9ea089da6609dac69e8a148c2aa94a2e13d2b640857a425042764cd6928424c1ec58db34ec9fa6e242504504a131e4ccc09732aac5835849a6eb5a3a0b947490a7224218f485610a10f69d818475c652845759108d604a089984ec89166504a6af656c8153c0594ed4f17b2043895b5541642d2c08a0ac24084ca4227625c4496a9ea5a0c22b62b6969021c44cc94ae252d150a59211ec4688913a29e2049996323a2962d9422e6cd8a08a15ac498484a112635a4a5f89c93324a12a948b505a4af26e2fcb8a4a4ec29e2cc53cc08a52bd5d13e0ee4aa522e2181574b891f4a49bac25089492531c53c9b89b92a47c25c598bf4946045f8c9112408309724f42bd3916a24a63a822442f23b44cb422ba9291502d6d48c928e2841d0cf31c9fb421f431c09574c699911215631ab092a1922cc448b29486d17a03abc94d059454611611da494810e20968a6a7a574a11c63b4a3b422c24f515276b485745852d6849d9372f22c29eb6212a205390678ab5849c8b53624944545f8a131c8b92209f19e1dd2922e31c108b317a3b4aa844d2d042264a69372aa574928ed5a44949e95d0579029687d0e34a46109286395646c910912e45a8af1662f4410c70a7a9a4cc9e8c227a8a8811dab082054d1da6144a8bd2ca494665294e4454488e21da34216624c8ba523b49514d1da4088ba2a12533cbd2858105848129a494cf42449413a92942045ca10b29eaba6942891331a4e4b28598af0b21b52522a555291155844cc4549f94f06f56d251da5548114d14709d4cd2522e848678e2b88614604bd0bf5952527632c54d2d2c25743025eaaa53c18e9489d17a898a99173024a53d1851714a496894a7a4993312512d2f51f1c608925453c598bf494494c73b444c9694f4254108a8454bf4ccc72822cca693d25a2045e85592934a664b48cf22a29ac285e84785f882a3877282554a582099e9fa4a0894a42bc4085b25a1963ba2a11b2fc6d12a2f51702fc67a7e17e8f9331264e4a5a4a0b29e93b2822f496aba17e2f44a85e8929552829f99e575091c69891a4356d)))))))
(br 132
(br 103
(k 10 28 0xb91512f4518a50618810fe484a39522ec5285c90b0890f60a261952274bd1635247710624e29a5e846a4a4745844352b4842a47123c0eeab890a925689f94726e4c413b31d1312f4dc29e5ea662f61a52b23414708126c8d0d62b55b0974dcc484da2615259a4208d2bc4bcb30b091a4c49097a2b43f9064d42264dc81046a8e5353149d2d01123b87b2a4a486b1492b4aba6e1c426a1c52b56c18e2be909274b4595352aa1f43891a0775449597229e44c9b13311326a9687108926c835042b4b985d8bd1dc498870a3a664dc9a94124225c29e102a491a2de8993749c4dcad4b4418de1020b911b2162ec8e89d1dc5683892b23c4748325a9b89b047a6e4092e24e308f21662a24dc0f24f8b612c3588b1fc1fc6397a18c5c8528e226c46c48414756cb98ada6e478b646c3898e0fe9d98e4b45e831c934d44289d24252c9f81fd3b23653d2707f27c359660bda2655ca7926958958a922c3e827c22cb331c8314726c1471472f49bab62148f063ab65948a95113b2a4b314726ca305105b204a508b26e19c8d95b2e42cc454969551264fd610a21c455521256264528aa925292a88d246856c9b27e16711a2ae1f93658d2f12b04b58d3724e4ba4608e90a4ed2b1762ce5245252f2160e627d25026c92abea39514ac27c6d48427d3702ec9b92b27d2f07351c858ee1464ad4f09f12146c2e4a495523a1c44190a216268908622564dc690468d236a7e12b0d25183fa162ae2d8518ce14a48c4e89b13742cbb13505b26c85a360d20692169b85728c438930ee46966136262494730ee0618734d424d3727c269330aa2364e818c9d2a22249b25c2343986313a3384944e93725d0b09d1374847f0a08b69252ca5e44e8972355b07d09c57c6913f18c2355113f2661ac7f14709d2049b09aa6e859465e84754113b0bd8fe1acb5a46a88b587b57c5042ec7f4bc25d2b236016c4710a408b351cab855c8507e2b88d9472ce5e8408a525c9b434bf13714611e5687713b26e11e4586b0bd20cad98e15a15a63a260812621c485925226ad89f24249c9b0972e41ec0e444c9d2a24d94b1164cca784da1617caf09b2ec2be4d4a892f14b42c4d5212f45c87715a4344f8bb2fce7)
(k 10 25 0x5e865855a6e28e29a9b91e5489794f2d457825a9792b2be6592e2e45689b0970abab659c4d8c62ce1d886b1e4dc27886af64ac1c44bc8d13228e558890994dc17a2642128cc72fc48c25ccb136938558af0a924248c484ab32c0c26397e22ce706582f91b2bc25cbd85281f32c91a42184bf29e224484ad2a613145ca304694a1172fcaf0a34dc569254ac2042ac256ada2e22ea892f0351123f825a4945f06325c0f8a32049b2fc28c1fccb4dcbd04ba2e4a88b04fcab45ca91124bc9294f2560be5f98f0715644099612e2688d14604497e9284dd4d6e4205a51251e45a51d097a9a254c2a825e85f93112e498ad04c4ab2fc9588f1961ecaf1310bf0c64087f16524632d2112a11a50c448e202592e658ad11a23c919523852d31c1fc23c8b9250fe5e95515a24c9d8a513628c5788d49c2a42a44b98e28c5e8af0c72245688f17e48ce72746182e65843fa6e4cc8d8a325c25a9791b2b42742cc891462b4a7a460e10e24ec1c4cb2641c4650fa11e44870a2624c4843889329e59831889a5a5696a14744c708930fe5584d42f49b4b44d54b2a21fcaf007c7f25c5a93e12e26c13c0e699a7e27ea3843af6908e104da824dc0e43098d4853514925a2b430886886a5a448a387f2042b651c850d224c5794a1362469093a1262744bc9194ab296610e25c274b321a1414bc56d2363419c59af212eaf85e53353c4ec91aca10e25d5118c14713a908b324a4752f0519668d8ee121135136ad8b54bc9b91b27c12d2d52f2ce4ec91897838a5a25e91a6a38417c4fcbba66af89093b23a48c9d12f26aa78484cb2921dc2469fabe26a57486a9e4ec8daa210215a5e42b5511261dc24cb31563f89d043a861324944eaa207b2d5351c53704cc6909325a918771fc1fd2509d92d2644ec9693a3882747146c70a8e6397e05a966276568a313a6385aa5a0992d5330a48bd13217a19644879132a8895031ac24e87715a2cc4bc9325a038a922244a966a398e4b85a92327d2702ce91936ad84da865441dc4841129b9432f45caa228ea7a4e09b27cbf09d17e2f53339cbb0ab10243425c29698aae4b4bb857d2b59c2d29a89b302102a1a1a0a590225a59a5e15e8d859a461669584693e13e65a7e135098a9654495a5e50cb309348caf8e151cbf12d22c2ae96952038abe52457c9d15b026ae6296ad8fe5a4af2fc348a89960659520af5f48129298a5a14b25a1d4712d403892e6589d0fea8a468b89684b8a49312e25444b4932bc9196629648ccb1769381261024e82d9120ee13a578932640f43295a0e21ed172fc1dc970e11260e25796aaf9271470235490c2b0846aa22649304091a2ac568d21062accb16a069544448a205b0a7a5627e8699623426446a921664989d544711c29183122ec1bc9d08a6b499112594498208710972649d83f91a196289529882fc46a8625eaf8a908d49c226b0aa624e53d3109fac29585f94f15a4ad1720414444871644869351c29698e8a859828ccf96b2f6928494b30bd0b32b68da6e236aaa6a2965553f09c94f112174709021c4b0a3a0af4fd15133057aaa9fa560814bc4c5350b3aca32d551554ac1552bc9d94d4fd4703888152d2509aa4a51c988a1a7e4acbd484bf0aa8af2265a8a593f15a4ad3704b8a3166b28b48e18a31fcbd93309913aa58a5a9e578989352f42625e851a6a2a2a59732369b92b2fd17030c6595e4dc7096a9384d85589b2f45ec830bd46c46c3f97e26e458988ab2a42bc5f85f8ee4dc2fccb45c2ad1339d0b))
(br 138
(br 133
(k 9 22 0x61812757ca58c355cc916a16655a2e24c718bb27609926c15a90853c90926b992b49c204bb1271363385c88d1dc9f9920909265a85a4c926aa78c327e3b55705699226d1713a05f24c4e8bb25cb3032aa595723a4bc3b864a8e4fc938fe25cb31da508ab1c6578cb05d8a323651c9984849590d27a9f88b8b0a424f49590d4cc4951b2855f0772ce4c49e92515b0772ce38c41a1a0fea18595954b0c0840a2e19c58ca31665082cd170eeb28bb5a45a43f94703b8b32854b5cc09d132b186145c4c49f94f0b31211dd2f09faee49497aca09d21aa88b92b66445b5710b348453ced45c49427ea394f4bc67090aee9da9629645c5d8e325c3b44fc768ee15b28c999210c0ab63f8b4931242a192b0773b423a408ed26c13a0fe92ac63b57345c4c4ad94f2e646c9d95327a4ac8692f19c1363b4810f64343b8769661b4971c624a5dabe5784cc2ec99abe46c25c86a960b352d474bc931965f8870bb2ce16c604b992e21ccf)
(br 137
(k 9 22 0x938892a4a127c418448fe1468f88f8ee9691b1920a32369696623e478ab1c632c5d84f92719638c5d8b330e9f84991f59c46c4c51f4bc2ae1362b4a7a4e52c5096630c2046127e27412132ea58e349c3892f2d42922b828c9594255c5a8204b48fe3b45da6a1daa98309614a438a4e2d216a53d574bc989814b453c4c8c30c209a9da2ec98a4e968e31dc4b4ab0cb1762c24fca29393021929892155cb3a3e5789a82cd572925cc61a4e46c495231272469f92f15632c2048697615e8fa8e0af93515226ca348c2cc0d25982cc6f2c21a129ab48338a3584c312b32a928990379669494216698a5a2e5270ee246418bb33c1921665089f0fe2a45789791a08d4956712f15eab89788d53c142cc89319623457a4e135324ab16a33d69044a8e1424ec57986192312a3a4a1351fc1969f91b29227ca916150cb50a955c70824caf0a127c2848f2ea274468bf9922929fa4e0bb4d49396b1c2494a29652d25849491d53c67a961162e6b58b50b399e5242c29aaea51c70a9e29227d570b512521ab68e12f64d46705aac24e453c5a94211665a5e24a16d5254f27248470a7e9189f8a19222a49a860444922a79570b549c26a5a8a924e08f53c4891a2ad611692f24a42da93a9229a252a9a5e24e9590d1492a6ab85247f2a65b4b289d4fc50c61d4f2ae54c4d4468a94fc2d63fa4e25ead89594916a4986b14f2740d64acc333d610c39274d4ad852527056a9e9ab421164949a95b14f524204c316a9f830d3f2564e4510458b54fc224c31a426a49d4f4a45249f93b55c86b2209329e33ca4a86c09420c34fca491d2ca988e14b4c7)
(k 10 23 0x13f16325c24caf06331c31c4bd7b02da5e644a89494ec7f0a129e5242acaf2568b81f84f85b1262bc9b46c2da4949b15757c2bca7a6a1424d4a4a7e1422c6b488d89b2fc4d45f96d0eaa48b4a9e05f902b485595b284af45c142b489784f52f169494a4abe2be8b8fe11729e4bc9fabe9a83fa42639920cb27e9a95125614f1715b45e5594d4929292c216690a5e2c2142ac9631a12c23b84bcc753c4d52b29259caba8607f2cc06127cb30a18fe64877256508599561391952ca929570815247f1725f8cb0911d5170b319615e4852f0910ab54425c449424ec9098e54a9615e12615e3f855c7f07f26ca31632b22bc9709b125604ab9911255451b2fd1f11f27e0b49394bc3ba6a4ccaf93f12f53cc70c20fe35863a364ada11120ee8f942063a5e47ca127c19625e63b4253c8f93b2bc31c31c09131cb503096a57b0e1364d57904084b98eb6a6697831c5584f97e9794953c32c1464f9861025f85f8ee8f88fa56b085dc4b93220c548286b0a9213920430869136b681389da5e67434afe2da565250a785fac2998fe50850ca123ec899e0a7949684a101fc5d244284711320bf284810c88711fc4c88136226c6b0711d444ada8b863853cad98e58c284af0bf2052f2a615e9d8978e21424cccf0bda9e4cc14f2764e4a131c4b9174bd5f23614953cac96d47c14205f45c8125c45d1f0ee27c204af08133c4cc598bb22e27c564cf2c22b45a90e15e38936c085ccb2a2e09f15eb9ac65dc658e31172da5f851859a362ec45c9a95e0c6494bf30e5dc4994753cac8578771862d438d170772fc15256c5589b0feab93e0ee144bb47c1562d45fa9e32cac8cf31c2ed4313514f51cc58ad94f18661c8ba3e9589587116a32c45a76a8a5a17e29e17628c3fa3eab89985f85d8cb58c6487147c5992e16325c2242f6408892a227ca12fc2ccab08f97e1a4751c61c62fccb45c45ca592b19638c45cb307f2ec18125d171762b9870bf176b3838d1719c6555927653c2fc5d93e4784488b8a894f0a12968b8fe50c5597e2a54703f855d8124a4d8a7ac22c29a97e4852f0b1a6649447c5b49b2864ac9709792e2cca3ab22d69d8c082cc8b2854f08d9422fc5d9872ce25c6733c19617eb694f276a1848a6a2a41c49a85856d2e623c1854f13f4ec658fe0fe258a30a79666788b94f1665482d9611664494209fab238845d770e662c7f0b307f23d4f08317e16c891874ec53cbb12616620ccf544524998b5484c748d0d)))
(br 141
(k 10 24 0x9689a94f1c22a4c712123a9f86393e0af4a52726e11205b30c9aaca4754125a4bc2a54f24e0b35b430c5ad4149c4b52f28e949421f459454c19c3e98113f1dca785192b29e5ccc750451d2712250a4a04a9425c4a293549c4d51d27e57ca39371e4cf1c68988712e23a5f804d99e9aa424c46489ba5a2ac136909761760ee67854d274b52544c4d52910e25c494bf47c7391712f08917e8f89f92326c59825e27e8f97e3249b26e31c73856c89a7e54417eb69511222951f2e20aa9b82cd412662825f93923e978e74d4bb09318e548618892ae4f42da58c47557504504958c321c55d5509b4cd352ee2e628e4bd1312f4ac9993d31c5cc4cd4f14147ccdaa207e22c55c544c71c4998a34dc0e2458870711343c826e28aa21bcac8a0b42133684ad9263088114126a24cc09892925649515704f89314ca38a0a5e6393300b28c892a44b464c0e29a851d210992ca639523ba6e1424d8484142a3a824d843a6ead8c597315126c1724d937564142ac8d62724dcacaee13625e2f6a0ae625a55ca8b2e6156d47c970c399155c26c54a8e0de53cc712e9184382428f94f10e2ed4712d55c3985726c338ab8ee2822562e49b25c9b97e678e343453c19c2cc33926ab8ab96a2b6c397713149c2bc2a62e4b319c9393616a4b4a30aba5a2d49f0a11dc679da23e4bcb69270af0235312744494723e0ee51c8b97a5f8b50b349d2512512e7688ba3a2724bc5453f12547d0d013f2ccb525d1710d12f2d4558bb22e578e311d13f266484a885ca9e86894897a429884f45797a1214fc97935266b293925217a8e96d29e2844e50d45c4854709897a53c9ca4a5f84a49896612e8ba4eaa8618768c913a578bb0ee2ac5b430d5b2fe5cc578c288ea7ea793b061ace24531159272a38ad97f4bcbf057a4a938e352c14547c61abe2aa9f89f94f1664394b33c4e4ac8b3a4a13f2fd1d2ee13528a45cbf4c4135284bf10d22e4b8a89465145c45093b4742f48ea6255cb31c60b3434bb09ca1a979270a8a1a30c2fd2547c24a284ab8bb0f24347714612e9f8e30219165989283693f434434872fc26a9291a67a6e23e2a28688f97a20c5489b95645c47c55caf56c1dc1329897a434bf39d0b)
(br 144
(k 10 26 0x7f31c9704dc4a95b58cc7136918a51162bc48c2fd3713e2bd291632521331332fcc2ac648d434bc48ce713b03f93358c9f94a0cb1fc971ce8f82bc31d374cc3389b91613731d5b27a8e85f89f9361367385fa5e12f0ce48cbf23e1331163f91f15e2e55111f39d631370bf26c26ce711c27c12e9f97e31c5ece718c39c4dc5993f54497873a763891d05dc598598fe1c42d4a54bc21c9b58c2cd3b1334fc91825e4b98558c9fa3e24673a865d82bce714317e27ea08bd9ce4ac5ed23096a3e15e73abe4d82e51f0e24d8e758cad93f11f4dc1c5231574ad5104cc9b2b650c2054158c9192b0508e717eb18a516348c39c7134a65c26c529232b6afa5e31822c26d3350c31d510bf48c26ca8ab63f84b8969362cc0f656a6e48ca91430c328256d1f1334dc266b1a5215b5047381864bac622d4334a65c12526d6357c52a5e26622d236044cc4b52f27a47c4ad3709b28e0fe9ba461462eca8810a865f84d87f39c4ac9b899a4647ca988127254a7613f28497899a4627e5fa3a67a1a2349a9271da2742d42bc4dc3699624c1725a8c92ec52a3e17659849c9189397616150c525233269b891a6a94857ab64c449ca1a7e2a4c70c707718e2bcc304d4c727e58c9587f4dc4e8af13526ea09421428f89f9552965342caa0a6aa38a391f49c0578c7146a38a3a56a09272852509f8bb14949c9b92b5052333c15e8f8b345c14b4fca114b0ca5984fc59881504af09d94b27e30cb992b55c9887b09b1dd2d1470ca4b49589f1361dc51caf20c16626c8b89324e45820d3107724e3d85844d86151c8b9662962ccb9a7e579920a3284cf0a313f19e0a10ca5992d28c670a345c6492748ced0b184d8810a2194468711421bc419250f65783ba962de49ca59726788b0af31c8f8a9156738e344c59c718a382e42e5271324993f06591349c9f8aa91351c7f1da57967049a4e4b86588321c554658af45cb523e33c166097265630b32ec618d19674cd2f1460cb0cb58cc31795dc30d870de17a32d1d0b3ac69989a8c22662665e8c395e735310bd28e5aa7e0b909fac65cc2dab627e38a622846591d16326251c970409352f53305fd314fd3d12f495170234a995ec3863cbf95e27a5e4a690d12e9f89794231e30c76ae625eb291d0775157712f4ec4c4b193f2c256c0c34fc770ae2753d17625caa856d252c6978b9a1aa38262b990d4bc9d8978bb65c56cbca7e3382cd2527e5dcaa95b18150d6f09f8960dc929332ca1469d820d3f30d6713f15b30c9293333c17a30c5185eaca1729fac607b58c4b8b31723b4af27a8ba9647c2b69f8cf25e58ca593b2ee47c3387718127e1312ee9993662c27e4dac613f1669896f23a1b8408a530c60461963142a597323e4b85988b93f2f48e8a115b15b51d3b0a117a4ed6309724c494528bb89a8f94615630e5e4b593332e4ad3f056d31274c59632e68b88b9472b68f8205470ee28e419da0409da1f49d0861345e8b50ed2944c9471861ec970b1a3e5ec5993b2964cc2cd2f24caf12f19625e5984ca3e2669f976af97e2964cc3b85aaae45c9d8a315624c7191f17625e12f2be5993314aa385a4b325c135284a29da4cc4ea7e2628b84ba3e25eaa87698617226cbb2bc0b49da58caf2ce0da97840942262b992e12f13115c4b8b58ed4fc868769665782569795eb989f942a3851c9f8ce9d84bc4b8b952cb38928b32ec51825ced2aa58c508c32769f8ee2c62c65293147c2aa52c2396963c555812e68b97e02ee2852516a5a5732ae5985f27e5789522659c7184da3e30d273250b)
(k 10 30 0xfe4d8325251ce4c49a92925c0268b4a6a17c38813692ae6bf93f1fc5d966648cb0e74acaf0e715e43822e32c5e8911fc3092b1262242bc8b1672a445cc3176928aaa525a82544d9ce8f8658bd4dc0d67396b13526c598c30af8bd2844b8738af4ad25137166948598e7554a599e2564fc8b91f4750b2460fe15b15b12e3f99b09b16d55c5b09faf624caba760b316c2845991663828249a862d431c684cf28448a520388b64b84b8409665f84b95b4d425c3b8bf1414d4c7092936679769795104d94f09b56ccf04b9662a263a2e1369d82ccc724c2446797639c0812ed2f19e2be9d9512fc252c08a94dc083276a184c976978388e726c9b9514f48904b9361acbb8e706b09513f1872f4d89572bead86b17e5eca333c658ab064aae12e12a39ccf17b091102b68b52a2449361ce29e6784f8cf504488b505a94155cbda7e9a8712ec2c60cb204bf25c0d6448c31962849f0a317c4fce71fc25c2841a86155c9f8a316a1fcaf47c1ce5845f8b094116f27e4dd5926a26ea7863284cf4ad0d017e3f97618e2da4d4bb1529f95f0bb27a284930bb27c19626cbb04f92e1124097e8f88f93d4bc5b425d630bf2ec2feb1aae256638b59414ec2ae598bf0c096626c959162eca3a9e678518a391f2ec4792b29e1166585d97e2a4e704097e2962a25fc4a9414d4af89e9361c454969225174352323a274938e31da9682e409931c338719352bc612925a89a8a48ed27251541324324585232442cc18e4d44899ea4831cbaa6a4589a88b08931c9f0d0a6ae0857b322aa9c8585352545d5170af3b44dc29a59a82ae942052aba3c9b131a5b4cc93912219e9a9455c418e648514492bcaea629483b49d0c931c4689f19e47c15e27c639a5166534b4a8215e7696f0ed324ae94223e5a85791742d250b0892a7217a8599e1d433c8908919e9489aa4647ce704e8a121a56d2914305752710d50c289352cc4889a9411492d5234a41c53f2622869298e0c31fc5186595e12727cbb47c0994d4c702f95e8f81126394259a2e13a224e704d527127504488958ce24ebb91a4c49f95f05ecb34d4a48951022a45e98325614912aa58de16c4ca524ec958b1a1a4944ac9d31c22429635a52bf894af22deb28638b79025f49a91d4fc26a9493b03f96d1ad5b16f0a7a6a54cb33064fc5ea4ec38a186195249d772be5082d811a2dab69a94324e1029da5e1424a51f12912210d31c9781bd4f4a4a12be2ec8f8ee14609aa3a6056f2ca49c0fe5989330218e51a52508bb2629b8a0927296264958c7122494e733c2968b89791728215e146ab8ab9164fca12cc22e3f89f5dc55c770a149c52c2f89b1e428c2848926211e578b330c252a5a4609b15716caf28a244c91061860a319c5793f2ccbb9272d414652caf9a730e11a2d8570f22de338b31066199e76a5a89839c98a1604b9761061760bf5a49e9964b85a54748cc725616d31d370cb8a9aee4ba3e0894bcb095156c2d20712ed6325c9d94f28e31c3f95e17e22412eb0981032d35122b089b2825f9769f85b4ad8af1fd1704781e4a926c9b92b12b2fca10bb15e4f49b92b1612fc2eed098127a4dca4942408a18af91f0bb2fc63ada12ead92b5044fca79472a29d84b8c715e5dc102578bd2845690667a1a4c47189d4b47680c333c9b94313f32c7189f8912465f85a8bb17e2bc9b4352d2164c492a5247533))))))
(br 99
(br 132
(br 138
(br 150
(k 9 23 0xb31252fd430bf57c2ba4fd432564e84c90628656812f7048304189ad6aa62fd1926a2da2245f83489d2760b692b0215e3685523450c8992b17654902044952ac9a506d314bfab235c4783696953c958bf11215e25c77032ab21dc24d2b744713420833146915a0ee2a45786b9260632b4479431a42fc8998a438234a192b5749d1272562fa54843a1a4cc4fc2052f50c22caca92b08af84e8ad22cd487515215a2a4a32faa692209a58448807b234a71192cc810af2665848b97e1024b8409224e82348121a50cd493b2b49a8c51192a421a488a92d4410958ea2342241dd610449961dc6b88321c910d205f20499044a6a584469196c4388c514417f56d2b143654b2ad26042057512b2fa549392da286a4a8e35c594a9a7e5741c15f4afada53c29c3a95232c2ac29d5b15f4ac6592e0b6234bf15d1526b4a49a1315170752be50cd49252ca22cae9262ea654c48a912b594112594409394ac832a65753b067aa65f4409492d64ed1311729215aa994f23257c28ebd8b6a3223254cbea5635c8d49d3105fc4ad730ab53c6515d1fc4ad5b2da12b22d436444099d02ec9749ca18a95244aca19271025349793f2a61562fd5d2be9282a450d7312e2fc568acadac89651916250d06508a2925f95d152628ae8b48928eea19170a4a4a25d271bf2765689f8a4a4e8984bd4343424ca498ac0856d3b29e51ca192b10254d1917d21a674624938ea37eb688697d57c5685f553464a185692722c20c5498a2861492d459a4e1dc5583f97e4ac54d1901d3152568420c4ac6b81a55314e5752725c28e9595644c205171432fc266a392617e9da62588e1)
(k 10 24 0x24e6b88918a2b44c8ca0ee2bc6f1061262bd5f09315e468ab92e09357c86935132b28ab1515242bc46d4926a5a8b994912b2922e60faa392616c2364949989a13146c3715b0f68b81b95613a6d8a8a5608d1ec3f85a92636c5191e2b6318488810912c4a1856c7f18a3d8a4b360f63152b09918a11a4e95613a518db4fcaf1c22566babe5f809a4fc518911760b614657a563024982d8a896916a204989262628d8498d61544fc911252ed2f1314cc7097eaf8cf24e9d89593f17e6586293525627ea894316649c468c882996a23433c2a21791a24e29a9e4ac2c4628ca091234ad056856a1a468650a7244d8841b2229a2d4b14ec69025d493224ac4c8b0a2623c3782595634816a348c5256a48a25f4b48d717e1881a48d0692d414421aa88e22a4568815240d2224b51f45f8d713423a0a2c888d4fcaf8488c891aa3823646b46938a3846a4eb489f89f94307a5f85b1511623281ea9e1225348d08d6042cc548b133c93a763221526441eaca2ca328978cf24eb48be8bf12b5a44189381ea7ec4841a7614e2fca68a23089f94f2562868992711d570b135c7714709114711e868ca1226248d09133c23451cb11f4234628b11a4234a4a4e13a2c41ed272d44acd724c24418ab78489134fc6ad8b07d53c7053b5cc27eb98b4a9e8b8558be13a2645a89f86117e2745a9221223b9952d2c4829a5487f07117c9125c244524b549c2ac26a525272d4ca8610ee12ec88629063484b8a90b1122558b497e2a8d732c70a4629a4cc286af8bf1870bf2268d838913132204b28b14ac29cc786e2563d8899565782da9c8b3a664c4a191315657b020c51872752b22639eb792731e6048f176a389183169191e16a16f6bcb98b2abe47a56106ab8bdb022ac17ec0a362665d9271671652e2929570fe89a8e4984ac0b31b59520c9a82fe29d515949aa1a21a548868712d42e286840b2a46859c545716744693aa3889a9a2a211a59c61caf053ace4c4bd9712fc2e25f8b309291a2fe5f8a92b6479134ac4ad0d0af1712fc1b98122618716c8f12b2e6b785f84796f4ac9320d475f53b14d16512b2b6478af84948f2fc3299729a384544690268d25aa760774ecbb156276384b0a260c695146c4d16623cad823cbf1514ed2b24e5cc898ab2bc2ceb89311254ecb2b02a395753c1162ac29c4d1dc2645c49d98531a4d5571a40eeac91e14d0835f53b1f413e22c538e62cc2346912e2ad8f0bf21a5d8a893b29a4349ab3a0d22040e6234812fa9d85593b1f486b022ae2044ec408fa2261069d9625857317d0ab8d22c47716a2a44ec4eca916a3993559435a106be94d09d12c3288d16a9d8690de17ea390d26a43811a89a561249284e839886a56b79a313eb384694d04196286a761621b45653b24a5449888115b1764354d0ba2564e92721c594ab9314d42d40c512cb114e27c5aace49c1dc86a56234224538c24d47d24c44c9d857c534834ec8116a618b992b0549262d853a3608f0b646c9357c89ace59a365cc869352861663152b04326647823d2b2860934ec409662d90608746c2d846a5628823cb11321262343f8c5236548ca24a2cc8d8a71bc46c235732ae2de55d9b56c314478510ca16c5986f1322b48b0b2840840a56498b32746284ec9d26423cb12fc2c459c18d1b5c41b49325629a869352c25a86295657a5e2562e68d84e4205355c45cca3a6254415a4095166d3b0990a91756505f14eab8548548730fa2d92613b2bc3b88f14d2b55f16726a4acb0a461672a615e544a396634630d2b4ec2bc62926256ab861c5193305657c5355759ca71470d224c6b047a563d85389d2564590615225646d570269134ac4ad27116578de25ccf01629da1a5352f13329aa985b5590b54ec7094d2464e826697aa6a78a69314d4cb12b04093a13a9587f1565784e88b24c4e4cb35d19))
(br 103
(br 135
(k 9 20 0x4ed1920c30225d192a6268370a20e654826848d0d2a6574989256048d08d8930f61cd811bc2bc3d8c627608d9524e4af4642b55d04695a1c951c9da328689755412e464693441125e97312221cb185e91a2a41dcc524e11a16f2a2568b10613148315249d3b07718a49825d630628d21215bc54a329d92708b17c25c9115b4b456c6f29c5ac29d5b0184831123146917649c548438ee9d85492635a6e14156c9c88ca42a39631471a29289092554cb998b26e5393f13349c29c418a995e4588c8a397b2e6aa8d10ee14e458c598a2585b2d62ed6711916218a10d1c4629262c417f1bc135374b421a9b92124cb39522364690e12d3143898b21a03b51c9d9531972ce418a394e46d192fe2fe29c268589061c44b4c55cc29d2708308324c4689c902232ac8968de9b8d20de2760e756c9da8e21c8da322b2c58a8afe1c4574b898a48c9396717c1412a64bc9d9595445542b446b028c83898aad81bd1951c29c7b08d46c9f99708d434c285392f58446c4992f19492ab64eca911625e51c51d2d2a22764b51912f4344fc8da4ab99272bcb316b1250e64b42aa2da820c2a688da721ad5b2de2a64dc2b63991a65c32859c870ee3c8b69222b613a568a72bc5945e83b95ea385991b27621c1bc731651dc4885794e345892a425a24d5b2de2b6a993728e4bc4ed230a98b62f457a4a0ba24ca2a366289089094d24aad95528215b5145954d2da46caa94124aa39391214dcac92f2f60561026149b8b646c29a2f6be8a906b1cc8106b1bc1cc5d28e5b45b51b56c21c4f8772ca51c9d976a985e8928224b30e6a38bb25e3024183789661c53ab6b3a321461374b4bb49d13)
(k 10 24 0x14902ea7624a44c0f52b30eb791a11325646b0607f07f29ab7869234b695f2aebc8039afa899254fc11c6b12e5348d1354ec4fd5f2aead8928770be8694acc38b58fe46859ab62ec4ad3b51c5ec4953b06b0b6898bb4bc24a548974cc0692e657d3b28e49c8d1271bca701ac9aa2629c3d88b1354ecab95f234a39330b79332349aa5641855d2f29a6243d92712b2b62a5351162be49c56ca94ec435470a74cc22c618911271a438851d1b23a6882f4bb14622c588a91511542f45b1221dc6191e17aab81229591249849c8f1861dc438d14b421c619060449491a2619572b65cc3587d1461524984348d1a51b0348f6998a4a4e1264592d29c974dc15a3e83e94e11659d270772449580c25691e2a44888b03b8d122c8989dab6236318ad86924c24e4591b2264894e0458d211e9392b28c3b86317c8d0472ec2f428c548d103b2b43ba762c45d84b0a622c538e613b13b21ab793f26a9b92b2260bd1a4314b14e444c2f53904d56f4ec89a6e0e22b52b1f417a1dd3725e44c4f12e16211e458a3a763990627249c2b42794521aa884348d18449c2356f3145d966918b784e4958871bc4796f6bc46d13276153152605130f65bc26a9d91b3164b4869732ccbdb0e11e9989998111b4e43b85491eaf824c3785f2cc3b8bd13b28c54a460b6484b79231cc2ce5cd6f06948c2bd2b02d8932f62aa0b68995eb789d92b4cc12b2bd6f246256898b364c61099a7662c4951325ac0844d3956c70c5fcb792313b2bd872ce4b4ab97b266399062ec2bc20c2b53b4d4a09532c2276aa851892c3a2659c96841a5622656c2a441af64b49c8bb276b98c88a957c4e444d210b34ac39a464cc7915b236272139234a2a364c4969571bc6248da762b614e4685315e05354c9a8de9981bc8d0bb08d1ad131131dc47854d1b29ca3889866b9856c9c9352344e51b1522ec3587757c2ca4e46f03895e57ca94ac44c276468d22ce176869132ae29c7348d4f0469522ec20c5bc458871132ec8d8b316d3b07e09e11e5d931102234bd08714746c7705d93310646c7918a0551e41e46d2cc519310fa2f45388d24c4cc2746285d88d0de568a71621765eade11ac082b44c88d2dab791d0b14343b9060bd2344e8b14e46909d9352b62f51b1764b455d870bd0f29988330d370b3aee2ec6189a92b56c9182a4c30ee2de5dc5398717614e0f630c5191e22c918bb4cc1a42ae6194e8d97a0fa12c934dc2569b90e1cc9712b0af24c318ad92b15a1b46b0692763024ecaf10e5986889b94e4585794f1cc29c4e8498c2086ab230830b021322f4934ec2b25bd6716f4dc4f19330256c731412764d44e44b1371aca3896b0e8989a84f8ad3444e48f13544d2b20c1622b45982d95eb78398af2a4651411574d51b04984195e1512bc5f53b16c4ac3d0b31ac45ade4b41a2204b34e46185697a11e2ae23d2b0934ec31843838a765989aa362763595215a398f22b630c0dd2b2ae12c55c7310e4b49705447715f26644c8f016926598f25da5e29e14f5bd5324208d5ec9d8a7176b389d9252e22ce8e92d2a69b88e9254ac234a691d17ac1846c4952b23449429d552dab992329aa38a692d12d4ad1314112d23c388a728e4b862c8f27699a4e8c815a51ca88b5a6e9396723c29e4949d127234464ad173524bf9671274ecb30935942de9b98b20c0b641ab609d126c392f2de0a32b456cbd232358b787326a28d3b059a721cc93ada2322de2d9275ed1313b08f22c5d95b4cce7))
(br 153
(br 75
(k 9 24 0x1765384bcad94e398bf04097e22487119286958d701d47d2d4aa8910da2b41fc9784bcd12d45f94e1462b50d10d07f2b4a69271c25889786f11e2fc8d0a710d56c6b94326a4ac2fdbf1372864ac6b8bf0a357c24887baa6fcb10ea3843842ac468d76fc7f4b46905889595b1a51911a0d20d295a8635c688a91c24e83022a42f1a29789103e06e12c3f2be0db4bc4f26e2862aaa48b288756c24aada5a2c6af81194355c1ac13a3590e2ec3da6e1b63997e3169385591b1672fc9386b26e8782325f90f2c44dd1b0961fc5487b14e2362fc3f87b62c830d797e5449a8a924e57d2b1ae4983e8dd8a356c4d44683dac62c651a322345588956c1fc4bcb190f0fead8348892c2c58fa3169394e018ca98d247a322a43f8a607f10d23c3ea6e4bc448d612d1192c48f4ac2320fe5594e21e4784ac8f0fe298e60108e64644685d8fa17621e3988b13446492a4e53a8609618b12c3994e24c1cd2b13a4181ec538891cc8c98b14623425e36c731ac3e96b25646c2c45389d1b61b97e0b506b2fc4789ba5649cb111a2745d88c8fa01b9194dc589560aa464bb0bb66c398db08c9764d43995722ead8bf29c5f02ec1347b464224ab25a538830ca4acc31c235cbd09d0892f45d8514bd17610f274950e635d1907d13a5449a9270da2f4990932442ecbf0449264d48c89d086a4234851049a4e688938a49430754dc9293f1fc878bb92d11c225192ec29a5d89093a1b44650d1354b4712d47088c80e2b38e68784889e1263f97f2be1bc4793f1ae5489789bac624221a97ac21674bc4bd572be5dcbf0be0a92245f8e143c4d41c48912223cb08388be8b857c9b8aaa1e44870ad224a2f4b51611052710f0a9a5e2b663d17286398a29534dc45c5f15524a48d271c28c82d54d21a0694349114d13424434a3a4b44e9a235ca732c13513a6589511e46ca917613a558ad1462c4e7)
(br 145
(k 8 18 0x1c220c4588f15a2fc524868a753c14f29c524bf21e9d85faf62ac176495472365249a8a38b293b53d6721edd82fd4f0a74bd8b09120c4bc9d8810a7a5e8d8b3b124c55b0bf2de1f49388f4dc9316716568c939b51195556726253c9f9351a3434435b54ec232b38a7a1ab689793b56c20d3713f2b2534a7847a4e2369a89a97629a4d4ad13751451d0d5241cc45d5b4b469027a6e2ec4d5271270b52ed4f13956c504610a60612ac5684094e2641ec4f1625f893858853a9e5a8938ca2ac4687909309a912538a311a5f8e60555bc518468790a32c4610bf1cc830bb0c54dc5889d16a2ac4dc5309096a16a2883096f24e4d48d1494b4a713913959ca78468e611a274dc9452623097e348e12f412d244a89352326acc08969523562446162443d3107f1524084d4b549c4645248c9762aa2ac2887f14d1e4611954e49a8aa93549c691c2658d7)
(k 10 24 0x2fc12c518bb0991ae2546297a1621c448b3a5b432c879431aea68bf0fa2356b14d29c2645487d276534468c52561562ec9da5aa382bc1d4bd29251c9d92d29c811b60e20a317a30c274ab184568b50a39511fca192d2c58109591a2c4a1ade4d47083981bd891b625aa3a4a45c8d98a10f23c2b52115624a28cbf12d5246182fd254ec4b50d04097e8e91b0bf39cbb11719611b2bc569c520413a1bc8124e06f63c9691b2345594e2722ec1cc830ca5888b98a09617e39c8793725635c6f34e17665873a4e17649c7309d17a9cad608c9761ac92a8664c9d8bf85d93f6046057b0b11ccb397e24a4b4a4a9e1769b8a7a4e156465391ae4ad471b6988be24c21e4984d47329c39c911812b429cb50732865889d04f07f16239857c7f21e6593b1b64d470ade0a71fc29d3507f2c47087a22e9c8538689962b432d0f1ce35d2704ac46aaa39857c9b97e43d2516d4e449487a8a0e64e4a8a9a11a43d271ce22e96a6228e5ac9589c93a13a6584190f24c14e6592b1bc328e704089115e658a8a761fc2d4b113a14e468e71aea688c8c4a5a494c52a416a244b13261965488f1463849a88d125056aaac092d1472a42356f3142fc20ce7152152658e116a4ea7e3689692527620428a495672922a69685fa4225aa1890a6e28a958c78d143d47054a5a8b8a39b611d2729b8968b3a5a3855313a8792b33a1c2b2859d0f29e659495642041c265a6ea0846443cbf474494a1a5a17e658acaca2a615a578bf196af86ed1d53ca4b1e2b29d8968bf14121a53d0f2764986583982a5552624b4b79490e6c794e2c462a2e2de9a8db56c31e43d5549c32c4789d39c14e23c54c32a1e11a3ea9e0b51945253722e658549060ab19447ac226a0d2a38933442f434896a1e28e9d843498a1e5795a1767381965d8610e69285a9514842ed1d1ce43c2c420ca745c235392fd4d02fd512c41812fc991222b2558e7146309351c22343025f8494bf1cc1cd4126e24a9698a0ab6047093a15e39c1024e93532c629520ad18a5f8439625044a8a926e0fc2c44d13a0ad2fc8f09a8d22b26596a0a92d4bd15639cbb4fc7b073aa65144992d11924a39c6b55551c24d3b08c92d51ca991724e22e73b2a1372f4738bf12d24c6da8221e45c4682888b90f204489511c2c788bae210232db32d616a2ac7394f1c25d8b10bf34411a8b92d51c16a2c4b09412f50d0a31251844948d25a49c931275644945f8689ce45c96a6a28257cdb53411e32c8d9672562d63ca6e24c5a8a79372565f84353725632d41087554b293b18f1654bc474cb2564349d84952f24c23535464156385531462044993b12f2a4494732564d52d08eace31e5ad0d25636c9aaae1562a4aa8bf03797a2fcaa8e62aa34854a5a8b8268bd12d13163c6f07b1761765e9712ce4085e8968d22e84bc6f2aa1ad6518f2b29d8379670615ac3855932c2ce3092d3562623489110e4ec434a324d0f0a9054aa645ccb0c273ab609d11a28c5a8b125a3858108d5bc4b412551c7315a5e8cb31428c468e71963846195209d2fc978978d24c41f88791e24a65896a3a30c4953b21a46c739769f8a385f96711653c43487acab79a50a094d21aab8b56044d4911761352ec498959350bb2c28c8c511a3985885f9762f89118638424c9f9172a630c70b029689a93124a5c49f9674ec1b41764e8b11ac4b5310bf13a408e132c16a65a4e0a7046a82308990da262204ad16a0c6588e64dc43c2d4ab2ec0de39a4e2747097a08313c3988f1262ece75a489)))
(br 98
(br 173
(k 10 20 0x2bc568b112b22e4c4979370690b64d52d11718cbf05d0de87817c691ac0f69684797e2744a8989322c41e4871c2598326b59471a4be92526a0d213a988b12bcab1b61622bc08a3c89292a0fe4c9566584b469162384bd0469851e4ae8ae8da208bd5044c4690a3344708369192c409d17a3c91a4c4588469a21e81ecaf2446342cd0f43cbd9131411bc9a92b1464bd2d11b2b263c35a3a28ea484b5354ec64ccb1311192c4bd54c12d10469069254a082fc6d2c47082c4518da4746884e8fa1248906909328c538af2442b4e42ac5693512544c958aa81fd134b451c24aa391287889a6a9f8a0a3222643c431354741564492508912687858a329782ac57a265045f444a1e25a4fc8993b51c3851917c0da4b4122aea1e2253f0db154358244bf22622453a8e2885794118f15d504a39492a69692b12d28a8c88ca6a27e44d2525e9888e8ab155165465472863d856947147525231cc2562d88c83492b48c87ade332d288793f6044d53910f57416c5695d2fc4c4a28ab25e4ac928928aea3645c9797e09f43c9510f47411a4948b97e2444aa6a0f62cd192bc09aa6e4fca399d16d3b058a76348990b32322bc951340e6a292313949445c4d42fa6e49428a98a1eae89fa3a13f4941fd2306b4bc8983d92345c48d0f5bc494a89390f22b2a0b025e89b9252a64c44952f25621e8b88ba4623a8c999095abaaa996308a390f08307924ca48499354b48709690e20cac8aa1940ec11e878cb1cc3d8de1471261ac1f84990e4487b16655887821e43a62418ab10f2325989611720c24c598ad0931e49f86f1968789c9171ec254ab2bc1b44492221e12b4bc730958e651a465482464d4790b625e25e4385f22657ca79871bc2249693b246a3a3213748c7b2624fc0731411c25e9550d29fa261ec91898a5e4dc2f4a71265581f49312f4748d89892f5249684749a9322b44d0694fc2d97e087224a389114711e4dca78bf4fc5040e69895114e378e12f42f44b1312cc4744647093123a968d22329d88e8ba2fa4c45993b32c23c4493b096a7e134c29712ce5f898996b588ea4608959c9343cbb)
(k 10 26 0x15ea09261bc8b8ab9490cb1bc9da6224e9f846c959175f48c96b1740a74c4a485d45c9c93763c6daa254cac846c54454a6255815e2c68baba0c297873272a884c51b1762cd8307927ebc92b2fc8996924e465351391390bb5d43688d54456470aaa1761e813e5d93b1963444d5572daa88c20af8d21662b5351960fe5e8270a64bd512325b487a4e23215aa48bd27225e988e612b1cca948c05cd3f4ec498cb17a246524ab1234bc22491a1e5d82ad232a41528796612f2a64d45117e5553109fa469589ba32a89392baa289185453f2b2b986b15a17a06905d94f5cc4197a24c4dd2b2aa32c93a46a896d31a4653513527eae8a8ad217a3ea7e30a6a3c9412ae584aa9431c153c879850ad5dc0e6918ad5a4b682b5234bc196919352cd51056a568c95d226a2ade09d2fc959172828e813f2ad3704d53f2eec89592fc5241ccbd48c2ce91a1e13a246468522ba9882ba9a92f246c88c497a25eb88a231a246ce96d5a42bd551712a68caa24ed2525a1132242249297e1252251909aa3259821c44ad296803d2345da6a3e89d0aa17a928a902a97a398468d207e968b348c4d446d3b2860b3aba9aa6254c46c59a5e1452fd2b0a492529e8d89aa62282979532ac28a53d4125620c5988d2aa54c9d92544c13523468a261531c236a625591411c29aa262a6989564ac5f96b4b453c9d84e48d0fc2a8598ee18315ca30732a4156519760bd1cd690bf46d234fc2e69f84e429c2794129e2ba1e8de2a52d1b69889f8988bf2725bd3557c544a09312926544b53948c32c0d29ca5a2925faaa2624b51945c226262a18a1aa653c0cb2252f24a4c4226be94f60d3f15357cb589894f25ea085ad2d45c6f27625e574928ba22653cb384892a122b9850d3f34450d8f30a0aa4eca0af646c9891748c11a2cd6724d0f5941dc3852d12d6042c52709b8ee5d8969260e117cbd00f6959132ad4122e49c9289293b43c4952d10f23c1a21cc95a4a15f4acaaaba2aab78bb0bb4d4a093912b4b44ad2f16743c525172fd3f089a324ecaa8898bd2822752b22e49c17a4645f9764e45795527627656a1e11a9282a4a2a322ec51449a1e232c093924e1132ad255f41564e51717611a9392b4b53109f8a8ade3494110f49c2fd391c22a43e8b792d0710e163c2d9655241a4969612729f8db2ce58c730278a915628d2b02d82f0e2959191cc9c8bb5142de468a312d4e44b56d13a13a5d8368bea922544e96d1f41cc2c46d0f22745d97a28a1629696d13a548e14952302595e0f221c688b14b40f22f646a5a378468b617b21c469060de12a2a45693125a578439260ee2fa3210f1dc43c931540612b41c49d2bc2d92d1261629c8969765f82a4932ba2b4ab24613943c9b85fa6a1452b49a89d46449ca294948c4c4ae9491a249c9aa5a348e12cd47))
(br 93
(br 173
(k 9 22 0x5f82cc9314e8d9431435249d81a4992f629e5e94926a4788dafe4fc53d2d1191532d44981263790e2322d4692cc0db14c34a7e24cab09aa5a3848c93b17c4fd3116724291a2611b29c4794329e4b49dabe07f2f44993536e6bc8696716616ca7a462f5632be64c0fa184ca9691c29191d2320fab9ade0bb96329e5e89aa765552332613548d871a49f83f853a9e1ac2f98f27e2cc53cbf46c96a6e09192e2d4af9191632fc4393f4dccb0bf024a5f95124c2d8861a45e85a45aac653ccb48c9f8464cb14e2ac2ca5aaa60f29d85f9262264344995f23216a2d9231532ac5f9354b41268c8cb0a72ac612244ec4748689d464434b52825240ea494b52764dc5fa5a48cb30929965244892d16f29223296849b3e4383091b2febb827cbf09ba6a1c414e9a91d48c1a51932c184184692f44d450d254b5630348892324b4a730c2fcafa7e4ba5e1261265f85f8be29c1e4484bf4ec1265f843a5a2d84483c97e17e4e81a96a65834889a5a2864989d8aa99617e6552d14f434990cb276c488697329ebd851d5d24a1f4268aea761668689db120d2bdb162a232c6552d5b47113b1431c55f07b1532245984c4389230f629d2d0ca32c550658f621c3584996657c79024da11324383d9965a82244747b32c9112d2aca903c8479130908de53857132548e61f4bd1612424ec4b48e96563c61559040a5a689712ce16921cb394f2262749309691e2fc2b2968688de25c498d22681a52111310ea996721a2d816c31a5a1a260490854ca3a5a634b6aca59c6917c4349d8bf05a97e23d65040912898e623a1124989714e3e82689d0f22c444c3e89d0f24dcb488f224204908d20a313a3797b2e29880722044494e18d9f25cbd097937484869968c8e143c2cc5745495f21a969252364dce7)
(k 10 25 0xe229cab17e0b9a422f51904396621a44859af69681f54921a34627653ace2cc21a484a72ce17c9d95f0412fd4348c4645e94924a9a8b989889950c264bd2922ce434a1a469b89885aa4616a598a72a42fd3f0bd2761e42d4b329a10d58c90a4626a4ed3f44c4b4ae83aad21dca982264ec890692cc48531264a6a320690714c42a92d4658b14d166d08d093f09948c0b690ed088212c8993b2cc29c910771661acb593b14e1582a89162c144572a42ce48caea9e4ed5f2ea878e151c352a19194bcb583fac659c2f89a91964c144a7af625ecf8a492d2e650d870ea59cc9a5e62c53d7b63cbf853abe2269f8919192fc0b32a52d1774dc89889a1a1194b4898a71520fa5e93235644c57145302634ae87162cba88cabe87a8e384b2b0614e2fcaa85352f10d2f65984b57b2c623286a463169093b0a696631e91a263423853f13b2424fc9babe02ba4610e5982b29a5496b0e24ec4ed5f19362cba8e143d475e42ba4fcbb8349660692cd19024cbf4652351c3162465f93f12ea385a54714ce989b8d65cd5f1c28d82d21250bf4b54314d4649704d4874b4a08b4a3259a5e17c3d93f27625e4645548c9664fd1309929a1932641a58b28615c3894d464af8a69520872f659aee3850f51c09912c308af8bf24c29c4648f14f2fc514b34ec2f449952a38caa5a27650cafad23846593548d6f00b521e4644990e15343c691c2b985f2ccae82cc9896d0ba2745eae69294d0b496a464878a6a4629a7393153c29a1eca72622a64493b02f94ebb8a4a462461491bc87a5a484ae8a487f152264ad0692ba4e966a189f8b3246554a4a26a3a4e143137153464989960a69628c97a50459c5129216316332ca19492ca4ba420d259a5e232a793f14d4ecaa8e7026a4b97a495371662e6504a996b13750cb094f32caa8274bd15932d190a992ea493b1370a6a6e5a4afa6a286a08658b346427e9daaa5a865857c774fc4b82f9492cce714d15a554a196b28e54c978552322753149c8684994921a1f42b424d311494fcb497e29c26a568928fa5948c8a493f4342fc488a74ec4ec9d1dc1691dc25ca703ba6a98856a7e9b97a28e27e2fca3a6e25ce746c4340e2a39372a61669da4213b5a5190e14e42cca997749c24e4b8b32d2928b385cd45484aea6228a5dc9f9312ba9785393b05e94eba95f16723c5f8b306f11909715d5932c05750ccb2e62cc929262629ba9a878654ad2fa2868680791f48f0fe0715dcbf5cc398b990d53c4944356550c26e86b0210d1f4b6a92498a282d87707f2fc26a569491a57329a292a1a761551223494d13a5945490d29c232478ad28611e0695cc971560c22a44e9122d470a6e04b0c649c2d5190aa3e89d08916a3984b932262548e129cbd13b1492b49a92529a434b314d11917a5a8b984892e4943c9310aa14949cb51f41c4464692ca554938bd0913445493a2c627e2593b2ce43c2fa1a384cb48d51))
(br 88
(br 163
(k 9 19 0x6912512b4c4d70975c444ce712543c978279390ba1ec2043d92e0cba7213c8315325c5f8da0d724c4ec6913b1dc1a43d3442fc4ba1a0690991cc3e97a13c9c927049c931f4d12d42f425ca689694d2042563d92d1b56f1ad54c5bc95ae215b2563984ad4529a0da9292e54d930973444b495a4e07d53456c6945c550a98a696d1cc1b50d1ce1c8b3083083534598688552aa348ab15e39d6f06549c55c2a92e30a320e6224a68ab0868e6478369261b4930ce2bc558498aa2d4538560da1755d0b527424c4acd11320da4e90d13f21a5355d184174868958da4b83085795639c87895aba10e1a4970a712621e4b8e716a3981ec4eada16aa695d15d434246868b50da274970972a6574b4a5a248a684390f25c5a854c971cc504ae8c22a621e4b8aead29689196929a52496897aa6b785621a5455750c1b417d2b2c646c1b41b50d06112e4ed4d0aac984b8af2d40dc6b93a0f60e6918ab2a62240d22796612d4ac975bd1914d023d2d4acb98a728646c9712612e598bda4643c23ce71b6938e210d2f627250d4948c184b496f4bc17a4b457abe29a9ca2e03d6051b092a864ec8d97729a4fd5d1491564ec8b8a492546c989b71255742463b9174e452492a5ea8848caaa1a2de56cc597b45c8da3223246ca191312d5ac9d8e749c2464793f25e44cdb1fc1dc4ec3b89310f12e2ac890939265a90e10e4784992b07e4fc478e724420c4fd2b0d648c8d8a31561ecd116f2761a29590f29e12d07725c5ea5643c7391e0e716a54c939124c45e8498da898e612704b2625fcaf87f20d3b0f60e64b91b29c1ce1b4510f62acaf1ae12b10d11e2564b9260963b87b0932ac870ca16c73966548e1)
(k 10 25 0x14f15e5f80e44fd3925e49c4fd450b349551097887a4a49c9b8e12f4869551ce52423249cbd1cea092d23a4b85a8e729253c9d8729293921a49c1e8b3a3244c8e95525aa6ab204650d29a0d29f9494ec0c234aca2d23841847f14649ca489ba2e12e958bd94960c1f45d1690c62a4538a351415230a1a5e8464a4a4e24e1a9812de13a1f43683e8832f4610e15a45bc54b0624e3f814a1a4e4cb54410643c3289c97e0fe0ba3846b9060ba5392b1161c235c1557c2fc17c9394e3d817ca7a7e35c8795611e4fc95a5e23667c55d2f1964ec6054f1ae27e8792715d511dc96a4617e0a743c54d1915d49c8d886835646c7727632d3f0b2ad249c70a9221a00c9d92f5ec32c2717b45c7f1170cb5241445597a5ec9d84ba1a53a4614d434ae8d611925c9f82756521a4ed231755163c28227e2a6a289da725251b11b4bc46d6909f8ba25d271694644654d1664c432c4fc0ae3ba92c188c97a4ec0c2a28915bca68388a9434514524d707743453c7312f5ec7f0bf10d1dc434bd29d235457d08b97e13927645d3f05d49c5bca2a5625649c92ad224e598b4a9a4c42d2b788791760c6b8e106949c29e3b86b97a4ec6592722e3fa46a8ad613111b4ec9b92f09ba365bc9d95324e49497a7e0975644fc4ba4eb48368bb96925c4ad532762e8a081cc975641fd3b2623d89b836a5e4c493a9a25629a9793107114e928478972324bc87a4e5985e85dd6f24e218911522321634dcbf0a4a6e1f48695763c5a54f24e3169787317735c7f0cb2924ac270a49962ac5dd1b27621ebd8a49a226e63ca78cb434a7056a924948c90d2562ba46a88e112c0ab26e4b90f27625e1a5495430a1a6e39d2707b08b59d1909724a86a9a2d28d92b10f11b4bc9d893a924ad311190aa2324343292f12721ea683289a438aa93a35cb30b7a1a21a4885350d1a4c28a1af62369783ea9225e9588792b1cc17ab3a4e2926ba46a892609d9531ce4fc9c8a693749559073ace2b2a991b27e5049c9492ba9793105a873a325f4a09395349d9690738b549459d192d25252f14625e8d92629a46ca0ad604389da6e86a825149285f53b464a988ca5e9591707f03e90d0dab78bd184244a48bd2a41844bd57276398a29251aeb48504505372be45dab6044ec879462929ca46a88e156c50c81))
(k 10 29 0x1961dc4d43f97a1cca789f0f20ee0a7996919432362921cca794144c7f0a71968b95613a28d550952bc0f49a8368bd29c2bc811222ac4f8a893a15e274488e25f84e8ab0b513a0e68c95126a23454843c54a1e20c4791a0d2264bf12c08f20c691ec234b508f44c61a7625a4ec5a86203e8810f61c46912e2a52322e4bc3f090896152988928b28aeaf6aa854a5a1cc9c83888d0a22d42624e57b21a484610e647890a763d84c54f15d242ad94345c979132bc21e1b81ba3209611a3d88123c0f62350f25e4dc9186f16a25c6b8c32a411a918a965c2d5132f42643888985512a1cc418991225244c41dd211a22443085f90646825cb51322442beaa93a2de8984baa2388d25584ecb32ee5a408306f43cb32345f93515d2764d4712bc2929ca4613925ec085790f5949b93b2925dc9183116a0fca91511351dc5491913a4b8928485810f64d4372265ea361566d94e3840348ab21a5ed235bc5989c95e0664eca911b1dc2a49d8468ee4b55507b344a708d8a91a236ca7054a429d93f2740692cc3d94e4fd5d03689d8f61235555113b1b62ac23c7b53411a549665388712a17a2481065494e15259853ade14e9c8279391c22486895d5449d6040a8a92688abaaa3529688f11b2f4a709d16c36c3325c2aa4ec4ed1b0bd4e453d1315f2bca7036d2324258c274a88bd45c898aaa362361ccaf29d8127e11717a36ca72762cc4e8479554b49f8af0b6b78be05454960446c898db1561ecbd15e0af46d5525a2c64788d9a25384b9235bc9fa4a3f85e85514d242494aa95709d16a2f413a3d8578c22d46891a9c848c8baf6b784f07b1cc106348bd0689062cd3903da725f83853925ac08c30b313c5a8478e69d8578ad8965484082cd8106948c610495192aac087a166278a795230d1b29c0730604bf29c878d758cc393f1ec25a5393aad8a925e05eab617c388adac65a4bb98129c438d7166274ab8e746c2d92b2d64b89a0e209629a0aa95e274ae87d17a4e50f56c688f610f1349716607b29e57d3b04187b4ec968769191325e09a9132f4604af56c53c8c96625e91859a762463ba360e611a4b40ee278e234896a3212e5e9561566d94e3842fc7f15c0c090f2aa4b8612acc99390e15bc548348f60f62d43684f0c225c5489a09c87630c8d03b2fc5a8348b51ec969354ec25c4ed8146c44c1391fd133025586186d4641d93b06191a3d88d952384bd15536ca70ab09c94e3496f17a0d2968e11524e85e8b639c89008ca62b992318646813a1bd4f13150c7b1121cd0f0892d57b11924a53448c44a869d89723636ca711b35c95a4ea385f8910bd0b318646c56c1dd3123446c7b1562721b64ed3109d5745352705a87a3d89d931184398198af92d22e55855a1e2921fc7b25c6908311a2a49386927613a558938f624a8d8a692d05f134cb88f1524b8e12f4a751c448d61561c4b68a311e13905592e56c9c8d2184262348348fe5bc56cbda5a55c2725bd234ed5f04c48d12eaf8468c20febd87b2f43985e8618ee54a8e10f07b24630c8d0de25a4b8b79631632f4488732ac6da8e25e45a8632ca7029d550ee2748792529aa392d2de2aa9d8a394d60c658e749c056a920aa1dc9910d2f46d84348d4eca751c0a492e3487306949c3894e2642d96a0ee5484849d96f3024e54717a1e4228d11524eaa205e8348b525a144938834ec2445e95636ca71cea3912384751410408950610612f42ac892340d24696a09d8da469a209693b1b4d12442763693210d17a4c9350ea2324489dad212e9382911a4b46b83488f2d444c911541dc938731562fc4488d1a20da24825c919a24c4898af21e224911c42768c82723685d43c46d3b24e3d92d0e648c4485516a1ac234919220f64b8d72a4a70fea384bcbf27493)))))))
(br 135
(br 112
(k 0 0 0x0)
(br 87
(br 103
(k 9 21 0xc18651592548b15a56c4cca09191ec17422c4c48d21abd84c567019c8123ab38932b241a965ac126468851524755b08e1160e4408a20f6554ad8b488305d56c498a3234575734ec2d249c8b23a56ca10a59225849e983316544459335148e92f20c21a3884c5214643dab6059d4552c83276b98a924e25849a3614624214756ca0959286aa893a5254c0a0952605674657b1ecb591b11b2ce2b624e9491b1eca183b91b0712363daaa2c2b5a8a43451449cad8f60c2a191b25a8e8de5382822628ca963784c454a821329e9791511412765348eb22282b292d4642e837a722762648d95d1412422151d4355b1652725ec8b0a08a593a282569450bfabe5155d1670e2548f628224eae88d1263144a916a181064e8991ec2588e93b26250d4b0c522c0969d94246c1c42ca9e87752c8d90d093a8247459d794646f29c544545192f25fc4652922a5946142a51921a1024c429a72ad91b14524e4553d04aa9645a4a04a4a754d1924e4f4ae8aea622329689e89913127653a2a0aa989274ae8a2a2a0b6a9a9622a4591b4941424ca1ab99661325045189316628e2f83b8a089915b48428e909428c88c95a0931321dc1dd252cca90710c22329293f3144a52709c88126249c9489ca5aa0af61153147d061051d79464994ec204438530e61261bc9298a1523148d24eae8548a092531493ad62d815a504a90ca5e44998515312150519119494b30a6147464a308d3151b0a329d13)
(br 118
(k 8 20 0x23426821a8e9d81cd3b5dc2756d13b5648f0ad4741654f0a291e118234611921cc9c88517c1544f54529e298a29211f413a6494e2424b4651561262424c8b115a5f82424ea762c44a92d16d2a415a3d8f207b4ec4a8be2d448492a8a23217e3da9e2ad4d056c7b1069d82fa360f6b297315550c47545047545163485812ca9e83d8a20a9474a28da4b45152506d13b2b60a6cb8f63465dc439bf08655843b06a7a7e0a91eca082a5812043494b12110a2a4484484418c225436881604132908a90b44f486890a320f4690a6955085544408d223254a7216a2724e8a95b437653c439268d89e869069654a082aa424fd2d4ec1064e8b51523254515116a5055908315210690a3a5984c82b459a9e514204a888c9625f8b556cb585591629ea584b48d49d15)
(br 98
(k 9 20 0x9482da8e2054d14f12c8d8a799613a4b447465d134fc4652917c4b45141dd3f065a9a53d512525746d11d16b53d390938a2a7ea892d1452505597e2364ec6d14715b1b4cb5dc22646c9781c46f15b2052512523a53d3328e9f8a8a32b484684188991632c810720cb4cc2b91308d29cad85b1563789ca8e28e12520c968632045586f24e4e828aada4a27eb49a114d282cb91712554451c939514b4c1933065a8e25a998a697d5451917d125534c19332765055d0914a46d1450911bc1672154551c408ae8488de2ba409474b42045ad3304b0772544f8871bc0e6a28ab25aa3841a2e548a29888d88b0710f24981452d0e21848d15a11a1e4234712740791c4932a44f41964f51952c9684b42ba308955154723610c32ca74944e51d1194ec52c29ca909d1412a48b8b62326580da360ac29c4391d12632c8556c2148b204b3037a6246a962c56729cc180cca750c5f814d1b4a18b352c97ace4994714f16623c8985753122e22cb594514b53c4b0a70c8a621454b13e41ae624a53c9e86f17322d9d08d0af91a4658b126c089891d56c4a4296a68ae95b51ca9a4a0fac0814d255ac27d17043126458b614f1335ac8b14f4fc8ba5a2621bc534910721748989f08d262388a91472c4cb0ad27a4644f9331260ad29e2e25453d2261f55d022d8f2055323422c5b08b08b184998ca129102ae87d2864fc9997e9d86583893a2140d4a90cb1dc234bf2ad15)
(br 88
(k 8 15 0x65829c6321a3d8968da29aa3853d25053c9fa4a5a90d15d4b4434851c41ec1b53f10a4a45554452c3088510629aa596a3d92d14714f14f18c8e8f644d390851172756907b1441ec20451c6d4e4428be8c846429c9d8f60ca8e91320c7395216a1923da4e24a10a27471028a4a5493d06347432d290851521028b854aa231ea5899a722729682aaa388ead28b89ca5a27264af626622c2a5175c5190e728e29d274c432cad8178ba0ba538398a13243245f9264cc24a0c2988820c24eca9a8a0cb5148b8bf5a45a45b15d2863529d82fc6d0fa9882e95d4f4574c91250dab88a7a1aa88538410be1dc22c8f57c7108b22627ab380e850882658388459428b8770f62262d81a86919423c2755d1424ecc90a111ea9a4e14e252ad93129e62c558538ad8ada9ea38adae68682fd5b08f29c17e4cc7b14e22c6315b20c56d4354c16c5381894289861d5932d19027c832326584c8ee53c8988f2a515)
(br 78
(k 10 23 0x32c9c91922e4ec20c32c7b28616711e2b4a5840a2e3d94f17e32d1956c4c525098a9e2b45754327254d4d14d12559c9681412cc96953514505271454ed1907b2a250c2cc8d24e9283791944c22e8c9391255149d8a28a924e909135342cc50cb395b2423d89ca762322fc5492d15511e8b84e51717e1e9969894ea38478bf07b13117d254fc141215452f62d424a30aba4842cc22921125032ca7aaa98aba0c422919242534a28c2a883d14d4e42ba14f5cd19226a592d13123265865ad64ed274a432c45ca194108132c8e8f64a4ae8a191748445c24e8b95d32c6493b15621818d392fc57454ca09172ba09a4e43e95d15d1c46114b2b413b4848e929141464a7122242659060928c24691923c32ca892d1064e41884506410248441853464ae8464810d21e46481d17c3187d2147b1210c60c23899315a2ba988a9a3221ab6129574a992717b16a9394f26228ab291d29d4b08106c51c2f06116c2344b44bd734651b1412ba9d85a8a70ee16c5147907120c2041a52123420c8cab26589092914b51c19653af6c18a784c44091a6586f10c106bf84854b2ba4e52512124a096938e22fe9d9261424c48e89da42262a889ca3229e50ca891913123a8b90a0e20e2504611420c85c5252824c4389172965743d56cb30598409969383d29e4c4c984c57308ca9e3d9654e54d098864a9e468998ada72a1a7e9e82d6658afaca1968b93d13e9889e93b196a783789328e5acad92d15b0da0748d1315642624697153d510a107715632ca791a515251390ab584b8a260f659497898824d4b63d5b14d5ccc584325a5ac16c16c8d4ec55816d4709918ccb07b4cc1964ec430da204215330b638a8605448d08d6ac4313e2d4cb266674c78b312628c28e46845c9492f29cc1832c8d51c4949315344d730a31291ec6594722616c4f89363c5cc7152c968484cb4ed2717909db5644c5194b4842d8515214945953329e127276538bf286266a78b08bb87b4ed5b0b613e8994754c2fc949532ac65a3214b12129c8ba720ee2e89f0835949694f0b30f637841ad608329d3b02594720c3b85d32c4bc2842cc3d86d4c4308822620c82d0978ee1264bc411540ba9d8cb2628c91a13f1ecab2a515)
(k 10 22 0x28608ca525f8f644c574a08712cc1ec4a8368bf5742644aa5244c59a620e22725985996a244b49430b55342cd314f42522a28c8a91842cc711334f448a1a0b622c29ead90d3241bca90b31320daa788511a4787d01345526456c6d0c92145450d2fc264910b306920c939130fa23cb545428e0561322d85a9452264ed4b23a5989d8fa1324ec5a97e276458ab2d68a89548428a5749c8831262a52514327a9688c9512e2564868b3a829989992d4ec5e4a88548b5286545454844851d0a902b4a94cc48921184464938a3a8aa88999195e42768c92514153d650464a79252d42a8fa204484938e29ea9a14708d2d47b0b54e4968a6ad211a4289114d12299816aad8f629a9089128e5a55117c5441ed6727a4e49683d84a8a915508d2a47b27aa38c913d2441541ed4506591a4649da7a30a4212d5446d1650cb19252c46aa29282ce8c9522449695d4cc15248461475310c907b2623885446d2624848d06928a4b45089524e0a896a36a9a8ca5216a0594f41425aa722542154546498850a3a49428405aa7a4693128a4294d51c8691d15b0de09ea9a9d865a26a39450954c48e8c290823519023499142428810e29e89e8aa0f4938951311b52d0938b512a4283491a1429c8c911921a9689ea4294820c37a8653cac93928a0771bc46a4a2368983094b04d54458d2d276988378812841bc50a1a5496616a1221c45a89310a2844c83b03993213d18c3d86495a45853c730ed3b0bf12624450ab61455348e92f52d430989921ec4b0ad08e252a5856c288f650ca5a9e13122d6b07714f4f44849794f5444f4bf1ab14f0d24592f50c0aa64a629d85687744c8d0a695a132be93d4ec61c9292f1540c256a6244d210c96144857133622653c9da96049a7651c898a38e2908a12d44c4a78a3b0236853cc92b60388b34ec9915a2d4b0945092ab69094b1ec53cad942296564c79161424bc428b511a89aa615a58456d2115b50c4eca394229e998a7a9686a321920f63989db220a1b22648a122c0f64693b1422441f45089114b59c569165a852d1728ea78a588d44c0774948b2864ec89ad69380823191a07b52c4cc9291921a418408732844b03d84c51920c50896479131255ac0c64185107b0c646849ad62643b04754b21a0823189671c2321ec4b6e4645ab33a296b292d2263795218f049c4b51c37952096b5837a624687d2b222c1134842892925a37837846a423b8469425641b42f08524e1ec530a2a428c9320a38964c97e0b58e20da3791a244458a12d4cb454a7))))))
(br 137
(k 10 21 0x4b53910a10a29a488688932d52909c8cf4342d525262a382ba538cf2444c48727425a21a9c8812d24c44356129c17855912142598b08892d4204ae95a8a81549153c9f2d4418484a72644b446ac2538458ee50848c772ac5984592d2b44b465a7e8a82a69688d0ad244c884693925a204c89422ce98a2a4484f86b08d10a59852c910c22143994e2f4cf0488cb0d20fa22ca70b61961048d0ad21d1519e22a1c93a13a1426593b25a116a984593943465d3f19e5e4b11760a716613a5d9151169096314f4fc30a8aa5e4dc13a1f51517a9884c54709d4542248b19e928b48ae99727e32e86a2a1a2a09214b47150c176969390678439662f4244a726249411624c59a524e91a2b65dada0b62cc6589304b29c1224bc4b58750c27e97a6225e948a18be12250c692e23884594315a3e8bc93f11a0b494e388b12c29683a95a39a2a12d25e2b44bc448ad2a64e93f45429c5691614ca586788b044916538d25c42b25a92909697514f11a2b4b487724422c7d4542591b29c1a59714b33d6d08710d22a29e9491aad8c6bd824c19e46c9351c0da49ab623c0ad46ccf0cf1ac58d4311b5ec28cbd82b2c62596620c55810a378379260965a9660da2245b1431ac3b88d96d24aa39760b515696896a760de2d54f05329e284558aa1324e85949d25a92a2a438a70a68bb51c498a38da2c64fd23162236112214688d62ec3b99e10a062508518ab19c4982ad3f13f5eccb05da7e21a9d89296d4e44fd3114696829c5ed4f4b49292113b14732ca58ab29e4fc4c8ce2a821ab4821c2b58498a5a52d434549103103783a8da2252d27624c24a2a96a51d5b0a719c53c142204a7162264489911614c52d0cb494564b518516d584a7896b2e5ec14444a7e33a2a08929d6306b2766783444aa4251c978b5a3a49450d2308919ebd8f23995224a09d29c588b18d617a5d97514d1666593917317a98a8e1769688b00eebaa9a6595d1212845cd5505646d5342ba2c464a9a1c4b9976344154cf15d19e3456b24632d2d4a427406d53c14cb0a869693128a52ca3aba2ba12f57496942614bdb321470ca65ae219550c348a109153cac947296514b8aa629a275210448cb514a992d050a52a58b495351d730cb0cb57428ea5ae62a69694f5d51549c4e432a0b6b0296885204565b11ab3325d5710815841cc1f48114d2c45a8ab15250a2a27217aa2853c929769685a86d1525884b4649765d4a09395342b2a79252e26ac4b5750d882db0296b0e8aab622a2ac5d94b0f258c8da8e13b0a90d62c52d3444b42a45b17a9281dcd12ec49ca59295041f4a72366785d91511533c534b123a22a11553cbb11622a588d106d4a45aa5a29c33c9d2cd530bd0b12620891f44393a13927454976a39752d217a15325e2ec5493a2823cab619c29d4b33c2c45349c9765d4b5026249ae6a2a521161265d498aca062204558a9147604a118716522c73455670a70ad4544b5250733444545f16a07d0a75f51527456c43a8225a2744ec7d2ec1654951553414ea394d17698821ccf2cd2146456cb491924a39c4949483456516217440b1e5f4bb81bc2e8ab0872ec8902f4bb0e62142e912be89282f9a2c7ab6232a388e8594be90e50439da14641bd2525251cb30871462cc5ac9491d24a3582d840afa9d91b33d5314f102969392e6624b892f0811522451d2ca1a442840a7663d5b09148c0b69299e196a3a7e08108116296aa65c4658932628a84dca695327e4bc938b68b690a94a8a252488a2a3a1192f47388daca2ca9494f2e6282274ba93f29aa38b2a629c8a384e573232499651192f4b4a4a30e2ea22ccb0cb2749fa2ab3825a12d17c5ea7e27267867926ad96b474368b4a4a09d474568bd10a24d3112d12f4c56514d09699eb59310969a29d8cb12653d2912951c5a425eb99260ad4c4e098930229cbc97129e9d8558988de658968534a515574c5)
(br 142
(k 9 21 0x27a15d58c39a8618aa78770ad95d3142753332c5c52113d1969389ca32126106314551661dca90499522cc9091e162276538a312e1430ca588bb14227c9b83784b94f284b489d9065389d91e28c6313727639c25ca706b27611e459421374b47397605509f284a732c58a4e2ac0de39cbb0bb0cf4b4509122c40ce1264492d32c224a708933c128224a70cb1561ec530d63a8658892c53309693f4c51509ba5a769522fc1dc3a896879204429231da0988a31a4bb0bb1dc458de19e1068a8892ce4981442baa785526603a459762544c8de25a5389d162658659ce6292208b16356c8d8c617645413a5f89110a17e2589331427a4dcc51e42cd27127162242599da13749ca14ec20c3c8a133a8c8274ac9423b4284224ed15d33c8a876a9e4987710a548418bfab606a998cf0ee1432b6504cf04d4542f6ad91e20c20ca1a665489ba4e15915925268894962205531268c81069b94f2042f6478de29e4dc408ee05d8de1e55b2520de8a9661a212c8a93322e5f859926628908b323215b3443454f2a4a18a7a7e18a5f9150c5166519da968ad8ad8c52cc9e854a6618aa78a1ace1dc4cc8f39c8713913b28aa18a113e4c4274d114324432c9d96228c5ea723182f8a08792ec3d83c9da25d210a19061da0e74f451a7233c998c65755f02744f46f2c65ac49a4233c998ed09d27eaea86c4852ca28c657455018c1bccb4e5435ec04e8499424c8658623184ca6253c4ec659b7306c889d8a119543454085122508ad17a274635b41424ec9d09d4dc9294f17a39c2759911519422a29ca11ce4584b9231da194588bd19e39d6309191e2f47949c33c4f46797d0329c85049d0ca98865a8a1674e49896148c08f2142149f0c22744dc791469c91217e1bc4ec65454514513142ea1ce4ea725f4769594647d)
(k 10 25 0xc58870871563587b0872429d82a857d454648b93f27a4ec868a786885d8dea1a5a04e99e8ca720bb4652112513d050d3d17d250d24649d12653c8b91a116102968ad126628378d12a4b31510a92722cca587b53c24a5985f0f62f44b94d4f44653323c16696891162162388344b12a42753905f434505210b14642baa788b24a50453c71121464bb14d11945c9d92f27a1229c967314cb15d15d0ab314852e2156b386109da5a1bca923625a3143248945c2a40daae9174b42248f2522525682d13a2ba3148d08d4f414eae83695d1430f451c4991a1563785132c2741e8c914f27e2a55d33a1956515a22e0a96ecb29a532c11a8b8712ca5f9432b29681dc47846996ae85129e2e218424c9494e27e4697e22c0e25f8ca0a7234a19929da2a48804b8a2548318a90f4cb0ca59464845c588d113a658a31762ac5f8711260655343baba96832ca915d0a3ac653412c9d32c5759d25a538a309d12629cab234234e72445ea4a22e8c85d824c574a391529d8b32e24c32d7f2e628c548ad019668b469e94d0ca4944997756d5f12d33c51d372345f84c92d1252ba33c4989d0a74544549e97e468968cb2ec2ec2d0a72a44ecad5443442729d91a1c44f89505393214e9d8732c66583288d2fc29c8a86593a5584684694e5484ec7706122a4695aa19224652115122a50c9c92109d27e22c4948a98a5457d0aa1940a732c739222fc63029d5111e489925045748a8309154845e91a464438fa9884e854996162152b894117b08d32c5f0d25994d08f2da1526598a15229a5982a4b351cbd97109554cbb14133c53465a6605dae69b822a96ae64cca6822a4c5734b4b19675ec29eb9ad61315cc5b23c4a48a87693322a8ca760a6a5a2853714d0ee9da8613b23cb3943089077306a693126633c50a6e2f8988a617617623d4f05aa9e2b45d8e626ea18468b51ec6b0b10589310ba9b8ee2846791516a4585881c4b122c10c24d3b314a388909ba762764b54113b28a2a55d24a678448cf1ec4ec58836a521eca78c51ac25a1d48b28e25a3589315d4ed15037a9e14315225d2d2768a84c54f2641c4b51195042a44a8b51ce24cbda4a0f20ee4a45a5194b4b89a21322b454a4259cbb2cc8714e1ce24a4b4b112659c48d3b12115d4b53713e28422aa79312ce24c48537276548768b115aa188a96a0688d20a6a529694527a5a4772625c4499214dcb397611229a27a3b53b29627622c5749325a265151152ed43028a8a91649ace27a51476939176a78b38cf29e9484b54d0772ecb98cf2769b896929176988978454a88a68d63b93919e4c48ba5a29a2e64b4a186b454344cf11250a4a53822c930f63444a8810a72642648a85d2524dca687527425c4e87a1321ec630715a425c538a2116328e70630892d47913d25224c7391527c25c38824c9722a27c4494e50826e534972d44f52326213208924ca116a53850a2a2a833a9092d24a0964b85ac20a424e42055d036a8e9292d4c427c1dd71454a70ea2465085389724c8d02594e24c4a899112274919670ca1e4c50a89630554cd2518a4844b5152a41ec1ed6724616a8b9292c4cb24527)))))
(br 138
(br 112
(k 0 0 0x0)
(br 134
(k 9 24 0xb389ca5e29a544cf9594644cd9312f12f32ccb9432ceb78aeafa15961d730350b398b5c490a662da5995152c464999432de6044cd5f0154c94bcc8935152509514b4484a88910a6a3250c54962958269513028d899859a5e32ca192b55c2665f8cb08d4b4958a94fc50c9599e0b146cc393b16117e17e588ca8e22a42fc9152c296599422e214946c97abe4aca1895ad225e9a9921322841fcc90e255845c7f28e2b49a8a90b1284a185096613d1fd510b30a123454a360710e6978a926a52c3d9512c22a2588a5864a362c51729c23d2b1810ab2c49311b14e4accf4b4162a38710b30a746ca38ad3022fc2365394717e23c5887328455a5e116b08a3aa2037a365399e19e56d2b4654f096864a760b9a76598b0ab650c18c8b28457ca5a421422de52d3b2bd2f2a212d0c25455933c4ac244464a152caf94927606794295a5a4841fcc951c4bc4ac9da962b22cd2d4fc27e232ad85992b4bd5946c999170ab0af1922344784796a488538324a74b4b8b0246414e9684d23216a2ac8c92b2bd610959175444889d96a3245104a4894bc45896a5a2bd2f27218c3596b2964a4a69351471922248da6625e3253b29c46c464b59350de5999e2be52c4b4b32a222d4327e14e2bc2f86b45c1342f8771714952b02151957c2be309920234ac6f2e60a2a591e50a9e61923092a8e4849495729e19224aa187f152b48c89790a3b0eb496b29e585350ac96111211a2b69a9434bc2d58125228664922033c65ac29aa7e2769489a9520910aab088da9e0de9f849a764e4ac8c882ad59684685950a254861d4f4d52f16d129584a1aae50812c558a1192978cf25258a5a09150c5e44d4b51229f85d99e30e1224953f19eb6897855292484569520a150c242c3922a38979b514e0a7a7ea195a16a1f89093f0a919d4713f0b12a5891610a14fd3508333c7348d13)
(br 139
(k 4 10 0xc927a274418971561f55f18a50d31)
(br 137
(br 147
(k 9 22 0x29a54c9a94327e1622d42649594230d2d1532ce196a2a321121922244d4a12fa5751b35662c5a85b0d62f62ae8da321195a52b08f0a127e9591b057ab2122a49191a453c5ec5352b12b524a1232d0846c958a989d464a120446ca193f604232a9a6296825e969922b455d192ec6d8236b48892562ecc911b25613a549350a4846a5648b2215e388ac846b224085254f2865349fb021922245697696b363784d4a48a114e53d6927e2922922d69a8285351925a49112f192c08b153c9fa5a0d4a5a53ca491a0cb53c9f96b2ae524a12ce484a2aba1495a5250b5834aa6968a4a3614f25296a5e2749f94528e162649212d4484ca9672562d29292d0c18b12e2a992931a51d2f2628cae6161286c797f2d4a4b566646185505a93e8d97506f5211625a8b6b5e16a508c32bc5b4a19612624aca4a5a1314b42e6578569bd25a1476ad6163c13a908a3ac2bf848a365a813a2b47f16d27d2d05895e15e4f96a2da47942ae83f82e88d1a4cf05a95e22c6645aa5a8c8a485a849ad6579922da4d4a49314fc0cb51caf1592842d54d27e2a6968909924c4a489891a92819e508b10679423f961564b891953d4b12111619626a9693f040a5a4fcbb09f9224e85654b22c2459b53c25a9a9732b2584bd9573025a44e94514517332d215ad23)
(k 10 23 0x474a105494311a5094b11b61da10b31223f8a48c51a44c82a46f26a1cc5115909d2448107f2863158108ea964ad611620d609615e4b4cd9874eca10a354c2346f0c39868d8a58a591a95a322562de30e48942918bb16d08d29c15e9a986494a78b78ae98906595e9aa9653cab16d08d0af484534a119215aaea6a53cb50338a9242c3a462de53cb3830aad91a1c4c9057992aba8606f29e46cab3144ac152589812e22fa90a4a1a406d14b484b519664d9515629ed182c86d1022ca2843ea422fa59d9312b5c470c558cb6052506f2962ac5a85a95a4c83794b29caf05b30c2da5a8c9a9e2425cc56c4ecc31212d45b03b0b69586f1612e205b2352152c1bcc68b508d5b4cb2bc16c6586289d4ac5854b176a98b697114b284ce85daa648449453d532742debe94f4ac28490857a56c68cec3864c9d8c315657aae0af5b45a97d2a64ec2bd450af4a453d2b0a133c9a9570fe8da32a384c4b297129a5754723a262ac8812f65f41125a88d26211265a6a11a4845a85a855986549422b2474a79252f226a9c921292534b0a8608d1422bd3532408d2fa4ca861612925154f2a432c196a79424ed3507311a2b4234911351521cc2347f1842b54f2d452ca4a4a9180fea582895e558524429564ec833145dc50c62a9a2fe3225b453c29e3fb429a83faae508c556430c92b12152494a196214d50d810b6ae66045e44745b491644c088d19212262a9e2c45a9254e41522da2fb7e0ad53c2ad3514f5e44ac81135574a114316d1769aafa15929e2ed352a62464d4a6a86458468b506055b2246794261ac2149234ae8a906f5942ecab2b20de8ea6296a7e0584911924a4989672349fa865cc53c584b493123454ada0c38cb2b6a18205435a4ac88daf62f6a9a9e50c9d8acb22494a92521869c830ca92869fa5a4acb89420a79252a450c0d47714eaea5a558c386d29a187031264538c3236214a102aab23882856116d1245a5792722148b05a4a78aa56c9c942d8818d1d64404515e5088d29a5382f637942a788d88b30c46c5595a14e4c8c92452d4d40c626a3f97b1122b42b22653504ca6ad082e8d250815e5a5352459111a1424d49488911a389810509815849f92950c53c4fca19252a4b14b4b50a28c626a389572720b7ae69a8ad13a50c2e62a9471022b4318539521525a8cf61c9292230e4fcab97b30a1562d4911b63f861d3516d26abc8488b54e48d0a927e4d45b55702aa6a204568bb4b47348c2f248829cb148c48cab31420411a9ca3651cb496f2b62722729daae50c5e45a94f06d07d2251b28e50d5908b27603d2057917b53d4d07d0b695b2cab79735645c54d2f69289c9574c44946498708315a5b4564b6a5a5348107d2ca5348d16a2acb08510c093929a408c210206f1f446caf16d144a70c213262c8908f14e6846b05d1026780735656d24ab297129a15eca9525085784957d13a4b5871592d46485495630ea79620449861f430c8d61d3154c5842bcb6ade53c61853ca12e203d284cb61c5b4b8a3619698a6a1ad1250ab1f57d564948b7ac22b29a8b49955345f53918d15a5346926295a3297830d5732a61c2d5470ad16a1024889d234d7))
(k 9 26 0x2f2979471292724eca5a9e25e236a793a24d1959cae840a922323fa8ea38de274649772964bcbe94d1194f4ac9391492ae17ea39594b45242e6a483e97e61d4f2b224caba76a888cabe6b84d48d8fe09da3255c97a36574d7186a285440dea88c9524979ae4949104eca39395b4a295907f53c62a9256c9e9352be4bc928929924b53f28613b232232276ada9e564564cb35c619454ac4ac61d190fa256a584c8a71da4ecae97e2ba6492d12b21c618a9a36988558a12be4b51d0a788d13b0ad2349f89688d27e46c3896a32a2b43e8b128a2443883e88d08d28e1fcca96a08d0e251cb385e2522994eb684693f1229eaa2a492b055d791ad53d670a7196c382d5675ed1935c458991da495230d705797eaf86b9921ae8e88ea464645092d29e4ec61a660b8a561b4234a70af2be12627a57c9d9732c25392b59d6b1611675c519029d1b29a4f4b59312462e63d92b296b397f25a2e24accb53c1c42f9314fc6d82d9ad11e0b529ea899d2522080deac850b1e5a4274b34f44f4c90a72c42c4b50742d44e8499422cc57cb114c2345acb1194274588ee27ab081c5690715652b57429cc335c27ab395f2965844f54f28652496a3a21d27)))))
(br 141
(br 134
(k 9 21 0x9f8891263b425ca7076a7e578bb0bb30c2845e84b94915e39c910792e639c9d91214629c588af1b41fc5888e9da9f88999e27e0fe0971fc7727a28d5130a2a2ad87691a14e2fc50a6a2b630d190a12266790a0f254422630c504af33c4653d0d224c5894259a720af10e1b4468bd19234429c914e42be244af0e24654f029d51244a08c92326186788d44c544d75a42ecb193d2a20d135d7717e16616650a9e068942b693d1512bec0ab61269d81bca12bc8994e16635cb106887730c8997642811aa790a1424ac5998613529c9709dada8991933c0c93446b94e1a25d88c99e12e44cb11b427a13d30c970974cca71512265d8b12442c4a3a469682bd3b0919da2ed1d19e21c3889d9861864ec6791a0b32bc2cca38cf30d1913b19e37aa092354489a422460fe27c48962162358ad35c1ae588e2a88b311a2b62b66b8a892e12e3e8a7a4612e4894e57c9a88914724c2b44195b14e2449a9da2ec14951d3544c6196a0b50b52ec2092128212d1309d837942142ac82252f154488ac8d125ca71474fcc30b321c8e8269132bc037a6e59c57c9751c489232b65392b5441a2154c098621c9591314113b2ca5448713725a56cae8ada7226ea89862b625e4b427296ab6254c30ae9865545b5935955915b27618612c30c25489a9e2bc6f15b24d41604a10a8a9e2825083b88706f26a469861e519043a6e8e804b62c772324acc325c9199e14744c8e8cf2c44741a2b694f1224fcc096b17626e8e98621c9d92b2461ad3308d16a25c919da35ca9)
(k 10 28 0xd71c209390a234d71da9f83245f89392e3849a90a2b5450538e118a9cab62244e41495148535d231691c257c769291271c23143e81c4d718aa88ad11a3b48ea7e0a48771a23e88d35c938e148c0e23855117657c628ed23aad88926a4884fc17c918ae92e9e8ed2529395b2da57c6280a14f41ec389629f9691571424b92303fa4625c4f45511a5e9ae4a468aa22247093a1271622345692935cb495ea895935cbc892aca24c35d5b13d0aeaa24e52551c5d86b9254a42566ba8a3147693a4d41ae4ea3a184b3091252234aa93524a3b46191d4c425293814e2c448a4a55c2c4ad8972d6a28a3a9213a949ae30c98aa257c628e11da1c28e9351b409d2ae9e92903f93a2cc17d2949c2384a49d1c43196d0710f624e284b312748ca703e87114b272919731a24f493aa212727aa88635ac49cc92c454448ca39291472f45794e469ae57c9a8c31c25a829ea89ae04dc7f2b66b8a4a5e5a5510d749caf92e0750a72522c55135c9d86ba4e2bc2a26b85f15e3143f95f24ebb8ed23a21c619660d712f0d714e4bd4f54435c9117631493a9257c2b66b89d26624c5db1e4ec8ea46166959351124c52d0b49ae16a59d511860bf35d45029d7717e6ba720a72fe2fcd72bec98284d7614544a28579690a15445d88512610a9d93a09d1374f4d72da3b53910e30cb3014e5e93935c499572762ca2f435d690a749c9d8ed1262ec9c96ab393548c4495b2624b51915233c0ad4c492ab65e4b29470369523848c9624b4494b291908eab62f86d1ce51c9698a1ce51cb289a8ada3228e5488751439c910b69694bc56d3129e18a9f873a3a9c84394526a2769296a2a625e62a5a44897897897a5aad95d16a94849d190c51572768c8a595e2d547015261a8e8c94f2622c4a71194b48e84c51916d13a475392ea10a2bd5d09d1c24d57f18d141574688e12d4186978af1ae96a5218a9f8968379921c25a97659829e96a524bc17448935594555471295749f85b53914112b494a918728e9794927e24a9388c92d4d42755d12221425aa794b28e0854b430c9149c8ca52508b292d28253d3728a1194e42852d26a25a4d4a912225a4689a8a3a329393f12d4dc4d55d1e41874b4aaab64fd1d33d1308c8bb1653121251521e49a85551cca9454645152d2526785d8679529f8e744c44d312be1ec4b9232a290836c0f6b98fe28cbf30651c2445f94e48c9997f0d620c9b92b2b62cd17))
(k 10 24 0x2ba4e8b489da7e224c297729aa292d1ce24412d29e53a8e16a53c1ec96aa22a2358b5ade16a6593b2c49585887b05e8cb5a4970cb5349d8508d125a4e44096d2cc2cc794f48e9454946789c85ed3d1a24e49f96a2a253c4f4b528e36c9d28a4b49a9491c2918a9058aa22bc7688905892935c9292b1da3444393a1c21764a4a99661c215ea68851963d8a68e15a4bb8384508624ac9715148c54cbd053aa2688892d42522d5672a21aca39532561fc998bb18a3b4678f22a496a3245c04ad252b2b599e19ea288513a2a4918a2a322ec5aade08ba3222eb1867854a9a5ac6d95e2dacc97527eb48912924c419654c330bb17cb887512b39c6d93f246a28a0aba1ce9a8ac8a918d29a604b516d464a493149460424a8cae648ca48629ce36d3951c33e2bca993a27248822cb11c219239c469220da4e8488922841b4d14b432c7394b45c1623846d2ae25a6886894232cb50969161922d4bb524324469390e10e65a8af1ce0bb1163852d117604a28cb1ce448be0c3234568b10a25043c96708f1a25aaba14d224568738b58851cea08d10f23841fc378af2852d0b1514534368e74e42bc9d0af296674c093913a09d5749c996272274e761417b284b19ab196d78a4a6e2bc7385a89d52d932cc5ccb18ce8c515a1969a83f8e60ad2442451722c2449509116a11e458d21225d8e11ae968b78b9847a5a55c658b345c2854915725a4d59f0bb16a2b49f5d416aa692d2743242d54951523025e2bd81122649232baa288d4c45ac0a31864888510e968af13a50850a464645d9451ce67a52898274af2461374d4559234740b7966bba525a4a593f4dcada8606b0a130c5da6e16f4b49284dca92845d8830bb4a4adb126784a491a86ab8b092945c50ce70b3034aaa4dcb48679cea1859a9a4c42eaa18cf32e2deaaa4629a9fa8e1292b6a188e850a7e26e0d6b7a866789face12927ea1aae2868b8e769423498850ad264c9189d8c32f2494a08a0ab6324558b54fc15b17c59a7e33cbb0a5a6215e598cf51c26e308a723a1ac98a2e22e26e48cde9852b65345bd17244599454a42bc28e6786b2cce74d45bc61cc31760ce0a11fc264bb58c51411e619392822ecb797a19ca699e0a933cb78a2a462cc9d0770c30a5942514296c093b2cc5b0535bc5399e17c3e93115657a8e0c273a328988b9230914c43992515e978678c32b62749f8e725e1232a42f44956f32648d1951ca19292a24f48e8ed4ac50c9192b26e54418448abe99894894856cb594b51c76897976618678bb4fc3dac62bc3b49f8bb05395e6783b434a5e33c4fd6b28e6183d9229d88c8ed2b628656ccf0fa1769989127e1ed37030cca91a678a3a322a49985453b4a43e891067a7625c934ac91828d3302eabe3f89f94904babe62cad8fe0fa39a4615d2523b52f15e2469d8cf2ae25e999411330b356c9f83ea461dc678c34dd430cf26652c918bb2a473873a568e81a29ba8612626e50ca124667819e3494150c155231222c23e93f51c33ce744d0d011e918db29c3c850459a8e5d88b067cb7a9a23cba945069555234a413a73afe0ad4a4af12b0e705d28491a8e0a339c9d14915e39d2917667a265440cb2ec4e9371922851312b33ca891727a4a476a7e14711a4dd1319e4f4a8a621ec4b91d49d21)))))
(br 132
(br 93
(br 115
(k 9 23 0x15a44a364344f893972a89234dc57d6721e0a927e15213a5ea4e9b89face43c8ca1633cbc9651dc999730af95327c294a915a27451cbd05a49f12eb389aade1fd231674ed5b0908d7891afe4d89549cbc95b0baa46b796521e1361368ca164cd4312713e22c57c8d94f2f233c879651dc998d60bd232a888928254ca689aa9e2a6232a7a8e29e918545375cc8788c93508b46d0b12112109b48cbd14f42c53c9190b22c4650f09091b4c4bb887a465488d93eb38b490f2462a253ca6a6e86846c5493729e4ed3513e46427d2321e21e4d44d42449546c2a53710f4b50d061112232a8898861504bd56ca70a509148c33c9a826d5146ca193e2b63190b2665f89f83f85e85d13aa897b15124527027d5149c49cbd2ce9084e9522548688689aa92ad89d93f119434286a89311514fc5452748450d2343c4d42760fea884eae24c48c93e9389528a21aad94b3069b84b4909525244b5351355b424e4c88c9622a4bd4cc2a41e49a96b2f48ca166584fc255475ecb694f08218412aa3a322a498935169121282286a6aa22422242f85b51c2bc67af619e51851a9e938a296913a28c988a38c2ad890890a8e50c4852729e04da4667a8228e988a4ab69d8c79230a9aa251c5bd2149c25a31947154332308a9a8225a5049d95148498a32096ac22a68c96f2ca309272e2232a884e90d484a943c4945e8990ad24e43d3112710428a1624e51c528aea625149d90b13146427e3a8892f421e25a5a24c33d2308c88743d0d0750a349c4945525a2a5492c4b3)
(br 135
(br 134
(k 9 21 0x4ec5cc56c14a3f8cf13d3b1a25ac51d3f3425944dc6ec71276a09534844842647148c2b63f9235342bc3883fa8e9289da720ee12e30a53caf2cc12ead9960ee344a70762d4a714a1ac2793f1960de1e4b30a3966166208990b2204bf0ae25a29c770a71514ed3715b0a7184b293e1661dc971fc21ca896715b4dc2a29b99617a1122fc4893b09c2447515b25ca70972ce71c9d92d34eb28c62a217a32c18d2d1565bc56d65091aa23894e2824b5470208571323f97e2aa8617a14e1615052d12629a5e9650bd59c5ed470bd4dc4b46b50c38868862c971fccb0af17a47a660224871e4b306e15c35833d131dc51d4f0b350c4f808244a8e2cc4cc59d4714744c7914716c1cc650ee478a899602bb2e27c4384491e50c7912219537096a6627c438658ae2f4a711d0d614c21c773161cc5c824d6502bab61264c9232669691e11e5e811cb310e578478af32c4f82243b84389a968c797a32c5794e3784f853cada5a44c5e91e294ab2a4184166969615a43a8b10af534398969120af25d330fa2665285a452ae6684b68bf29a62ca793319659d6502fd3b1962bd4d14a4cd511670e232c4cc5294ec28b289911227c968ad0732a417c224a88c0a423446f2f4438439562ca5285e96a1129d848451c972824bca798710e544af08729415e2f46f2762945a94e0b14b4498bd4dcb309f0a512e5999606f21c48410421caf2cc2648951c2b8a9a6e1664b9970bd1335956708727c8f56c1e410e9d86f25a2f428ead87714a5b42f95e5989713b2fc2765fafe26e6596733d19)
(br 104
(k 9 20 0x2469889189f44ca185aa6e0a71a4a7a3a26247844c730692d444c794941028e85a5255741663496a4849c931604514e107928a23a3b8cf2ba44c7d15b07915b12e2594311929c315135149395d0a729e49c47913494708cf5cc56ccf16651cac9512329b8a71121122cc5f95f5149f92308e9232fd4310b28651cac95127223a8c8ca17a464b51752be50c62a264c53b0b313a31451d0b099969464465312e24fcae8539772ce4c52103ea264ec709332c2544af8b3a869792351442c5d0e10e64ec929215556505f8b527e2e8b597a5144dd3b0bfab23e839839a665d4af86955427c3783094e2cc9992715b27e5dc9747459c8ea466585993b1772b633d4716b13b554a79594742dad093913a8c8e116649c5d56f5645d46788c8e10e15d4a1b423424e82a22433c0d25985e94e3855b0ac2a41c421cb31c25a54734eb28a1abe16617329d4f0e60e14dd8b27633cd39272ee8eaa64c404294ea988b13a27c5f96611e4498a48c314a38438c50bf15c97913276ad889abe2868ea7e1594fc4593102faee21caf94325c21d7b19e1c25f89b94e48d3307310e51c50c690a38a75949b97d46433c2cd4726e50c514852d)
(k 10 22 0x8c92e49c678c5031902061204792b2314870264a90d2408510e2286a08de27251d2523656ca89611435357322624e53492a322a29794112f60460493a3a06f61c21ca9056a82a38a399e2b662a5a5784b8850b0952574a18714b42bd4d594214b504084090e23c7914e5653b14d02055b1bc558a6aa25382a4470512e2356a094e30e56d851373844dd770a75a453489a4e4489f15e33c1bc1a4a703c95ea385b06f4dc11c6516a598378af0f233c328204af2cc224a39563b82cc8595e29c9b89b85993749c535431a4ad89c84b58b11e49c4b5372c453857b021f429a58aa25051904b096b521f45f29a29a3b88f30a5cc569c24b8a690b2ca32e4c46585f09729c49498aa22a23d8a896632e62850d2d24aa39131dcad84dc93a16384a884b89b93142ca890a0691956f276b98a88409661023c85f4ab4c54f07d1472cccf09b8a0a8649c6118a4ecb790b0cf2c4708a0aa256aba5e8658b321610a438658b31c242c9726e24aa3851c2696612e1dc12e4fae24cccb0b3214b286216632c9b85790e2c84395b28e48c998850ae08e9b88a05f25c2ccaf28e5cc810cb0c52cc67857a164cc9b9161661664b8772542d53b11d05f48f1bc4f937314af84b9c222c679334b414a4e82b4b315953ca191332e9682cd2d33c1e53b11d13e6585584391d15a53c4c46f2cc56c4c45cd25282a3a2623a6595e07915128e33c774942b88507932c9885954744c10a4396abb8262479131c29696703796605d44d4711e578a3a762a26588e04785b21ca68cb2ee3852d0ae10e6790b0ee44ca8a6e548a183b8898de6290b28e12d13e449c21371f4398558ee3f81c2478be2b8a78a19665783f8579526784dc7f07f14742c5f1432bc7092e5ea7e28217eb2818d970a54644a8bd0fe18f2ca32c50d2d464274bd2e6232568de0e20de4c496a3248c9d84f8feaf81bcb302e8de3d9232a45594e25a0be5e8514b54ec5f82e53b32d37059b1616659caf26e2a615ea68beace8c89b8b31fc4dc8725c4c49b8bf12ebb8286b48b5274ce9312464ec2b4bd28228a295190a75f429698865945282ad9532e648c9f85e8b39965cd430b54ec5ac342b395e14ed98874941dc5384b8ad4645999d1434ec9293149c27659aeea6853531065a9aa1aba15b5f45152f2ea574d09534dc5cc62ccb15e1749b95d555510c794e23c1329682692a1743e8008b32b41dc9d13b0e6174810972f5430438a695e1fc5543b95a254254bd50c47af62aa2d629aaaa8628692856ae69385388f0b9a4a24aa68bd2cc5552754454c2551301c8d22bc0723494d0972d4bd29c52813a4aa62294b48ee2fc27624c4a872079534a283c92a494af0250ea9685a8fe21c5285781a4af11ca68a52b4b304e89312e1d44396615caf814ab293a4c84d14d1f45a8e20624b45352512a56c0de1eca715a2543c8a50fe0391bd131cc4b9028c84981bc470fe23c175132bc2bc910e60309664790e12a1a86b0b311323c7709891e4dc5115f48c4c42f4274af1ec1a84292d2cca705d294a951c4ec0fe3b9272de898294a915b0f215a2751351c0f234a6e0c2464870898f29389b89b8f2a89660f24747109d8f25c81bca88ee4644dd2732c32c5452717a2b49705719728e59c598ad4643f88caf65f99e17355432d670a697d555650ad1945e8ab13b14d2bcbaa861965949d8b3a86ae8c594317a1914c4658b52aab98ad51451c5cc27657966a68a69962ce166a3a8a8c8bf8aa84bc9d93a6584ea8a4087d2fc4fd1d0538b383ba4e4b9961968c83b99e12f32c8f0bd09717a09d1dc3295e21c2755d29ab99852cc16a32c9d2fd2542d21)))
(br 103
(k 9 19 0x11305921cbf85f167089acea791e1ac2262d86926c2ccb38a91a22b45e88e08121c57042d450b6b38ee29e2bc2785ed1319d5f17b09b2465bd4f0650bea3616c9d98714548d5b2cc9989a85697a15a4089a96614d4ec1dcbd3442bd5344d4709d32c266a985355322a899910a3a2690889ace938645451132962d8b7a8a24c6913a4d48698b1861dd2108f28c27c294b3196152294771fc6448d82c92d44c1247709d32c8715149c998514909351265e8a913a2948684a9b82f52f027d1b524544bd24642c1542f47f24a48c86824e2a92513a5e9a21c48f0938348552f48691e17a6195b10e23a6e04eb281dc61a6e49cb283f4645784fd2526e4cc93a5a08f1192f53724e358b38a292d23a4554901544087f48cada7e4852512d22a1fd191910d15cc5357f2824fc4952d2c22469885dc9f56c4956709b25aa4a5e12314a545692324850d05e89d15e294459770fc938c796f2fe8ca6642c0fe2049a9211a22f52730628a1c44d47f58c21a5256348c545791270d12aa51486aa2bb8c897756c345332169b9964b83081752f0fa47413d2313a3892d12f26c8c8464710a38cb4644dcad0ad4d4811371474647709d2ce4d821471545210ad12e8584753f25a0a31328592d5244dc5508717c2749ba324d45249a887085a9248c852a226a4984991d464a508726cb3056a8214a24c4c96754419691a320b11323f849a328d89f11918c25a8c8cb4cc21c588971664da1a0a3a3221c2a93a2141c4891190ba1bc40a161fc27497085922524a316610e08ea382049d4bc2b9362324cc1cc9b16712f25c9b8b60fa4750b0851fcb1344bf)
(k 10 24 0x5e9332b45e9432aa166a38a3a4a17a2249786f14a858548bd2464ec52a6626a428a9a5a26a8a96a36c1dc9a83e848cd12f4428a52d4aa95d23a4545682143a96a96a922bca70b69386502545989789bafa5e857d3750429a4591d26a0a092f4d4bd2aaa8a460b32be9ba161a22f492a8e0851662b47514a1a21493447092126a3497a5a8af29c4bc57a2a36d2703b9274bc56c22d3326c49ca18912b64cd471492ba4748696512750cad92122a26a344b795d1fca70ad9332bd5f2464dd2d13e4b8489471663c82421ec5285e9665a91549c29a9390d0908495734bcb351c26a59ace14b10a5988723659d5b12728e8a8f21661245cc2d2c997d56d0d169133434c6ace07722ab8a6a13a63432d4d15a2b65952d0854352112104ea42204af0908b51461fc9691d29cbd0af4cc8aa4e13632cb981354bd532f413a4b52f4841214cd2f216474cb2bc46cb79a251d5f25c2ce2bead8ad89682f52f2cc8da421f414c9522a514972bc5a93e26a2cc9390d1a21a25aa9e23a534344b525a9ba3222a44c4b8a52ac0274bd1164d87711e32c56d3525d2d2ce28e899272aa9f88684b525344a08968d125c50d5105784da3a5649a8d113e4b827c6db0eb2a3612e4850b0a88d236d2311b1a236c85a7624642c7708aa865046282741fd0d15a9194d15ea884ba16042a9232cb7a464e49894d23a494969155f45cc4b8ce21649487062a46246a890b4ed771210a6a924ecb28ee4946d89f21a4544744cd3b04eaaab28a4a961734ed5f09d8ee3483b95e8d86748a87a9189d88e94d2cc6d9730b61665786daca32c2c47709d34413a174214c546c9f09b434670690d14cc8582d44ca925989f10d46c434af13336c9759c534484a48ad2ccae96d2e64e49692512505696618a96a92919352b613b2cd1b0b31364b49aa1a2822bc968e126a9989d92514d10a1f54912524209b49533262434ada5a68a8e11d2ceb181fd634340ee3f8c546c4389a89a9662428e94d13529a688d1b2604f5bc42a1a13e246688b9a1a0fe65c4d5232cc4853146d3b27e10d58c21a27621a9aa8eb48a890d2fe9193f46c27d4b05f5355453100ee86aa2be941484a691d5244644d48caa263c56d670910d26894921a1fc18c8127e6592d09192d1255348e9a21964b50d2ce998568a688da76689492664fc2449d84e44396652c2ccc55242ccb4a6a8e89f92532c534274b34650b4dc5149f89aa4a0931f44d55d232535650cb0264cb2baa89252745941b136475210cb0cb494a887760426c4d4a5923594929194542629fa760d616a9aa5a2a24d406cb68e22d22e49b0ee385491651652442489d2764b4c51790c22745e44d87105389750c5c459c9b4949b93a1791344c8fe2f29a81455b18432ea692d464494988a512e26225d1951c13a32c268be4d4a586594a27e4ba16908b111245481099850ca0a66245672de51cdb8968a704c94e32d195ec464a5891a82245351434fc162294131724d89f204b28b4811e25cb151c244a51fc4648a8aa15e318a1a423ba1a2762bc2ca2325857b484708b118a9689b95118aa2896a2a3164ecad889162294484af26ea685792d29ab68384265214b4264af14a9a85344d04d4846291b28aa489685949d48450d3518a5255d01a5214b49f8772760d2a48e10772940c4af2b40fe4b97726e484a2a3a12e14a2645a8b151c5ed190874dd0d2cc1c25447113621c3b843832c8125c4484393e2429186f09712226c932744b42049d05121c3494e13f13f51c4e89326e4887d29255827448c931362f82491213e2884cd2d04d5a44e92e5883f85b28a4749096608904e88a58a7e16421c4d8c612e12e3192625a598438de29c0e24b85f1364ec3593e5a8a492504fa7e968968914d44955d23a629a212629252d3529a57c4ec9d09d544db4bcbf))))
(br 87
(br 103
(br 115
(k 7 15 0x21a28e8c9210bd22d672e643c12e97a1a5390b13e49c1ec8585c8b10bd2de4e96526ca5a2605696f2baad8b621a13e8993642c9f88b266418296929192f4978469162b49f92713ea7849cbd2166b84280b6a394f27e12697ab626aa59022969384e84ea4e4d88b09aa5e2a2868a4a4e23213693a26226465211e452cad89b264102928a888149c9893f42cb3)
(br 135
(k 9 21 0x1522662728da325855b11b1c49d82a55b28e42c0612355b2b452c4ec5f49694d554a5852c6365c52ab68c846c378548c620d5b1671ed0d4844648b16706312d18aada6213a48419752c6311b27686ab68c97a29623228e9892f2f69090d1dc2ce3184d5cc4640de8ca4a24a18a59c54cb395223a8e55ca5a325855b0ad867464c28be1534649282960de54aaa132868a54655b29c52c0a95544358129629519106ad9276bc1471842ce08e46a3261453952ad88524ed180f21bc52a322b6a995d1194345546519c53b162324947700a916ca994b56c8d95d51c8588e55c4344090e49cc595a2b646c4590b046d412624b5214649d853b1649c3bb2e0810a5544535610f24b414a8cab6276c0892879302aaaa60ee9f851c4732e1dc4fca38de8681bd3f4c44e40deb089314a8c88681c92713a8c90221a495510634c42fa9283ba1a9f91ab9826243ab64943b8ae90d1514fcd3852b0e55d735fcb30b32d625c408418972169895b0ca2ae0ee418494a92324b89f91d28237a4210614b1dd2505d4649f16115b46426458ae65445f45283b9069d8ad8c60ee3fa1a6580ad50450547484868b0a5a25a9c854a6204751cb3a7e4bd5b03b83b8f62da5985c88e315470b365c4e44694ea584689291951cb9a3616621a485470868b6cba7617a04ea8e9085492d6245357b0a95b4438c52cc54ca588ca363149d94e17a06f484b30b365c499a903b0a71ed6118a5cc8d5945345399649d13)
(k 10 22 0x20ca09310de4e8858ad09d51c4ad5d0c24542753f2924089102348b0910c2938ad4acb904193a24e8a8ad08b04eabe5052b2364685cada0814ac8daf25944d95127c26cb1092842c9d4c4a2949204bc8bcade226c6885898a4e474a4ac214749d411310f2b284184ba165ac26c652c449c92aa25e85e8b10a5a8e61c5f44584da769f8a594e2b6ab822ca7136136b584da2a52c9d8b7a56938a489135c8d13b1ae51c2f95b08d14b05f204b328e938cb1e41368995b08d17a54d251624852f00d29095a29c598d708144c8d12f1fc20535162314830418a9a4a35c5b49aab64d87714e097a7e5484da4e6592e10e15224aad865a564b94f14f26a538d74cd2d095a7e1dc5384d84dae6978136ad93b116978b0a9e15226c56a562c28a85392144c8d1628684384d84daa6b398711d2ca5649daae11b1bc5e94e0a72260f22690250452d314d404087129c37a66468772e62cc56d2b4342742962390244c1cc418ee9a8f69595110e296389392ae4b42f89c895ade11c831af2ce2caa593929e434bd9574ec52c52c4710e8d9660791dc399392de24220d1326c1eca70434a717a14e628a959c4ac9b29e9985548a92152d3524a4e5130a3236a997b02f5134d4a0ade4b4166275134ec242afa1a55c13ca989b14b4853305a4b331ab792d23652c5449892d2963b83094b4844b4bd10e1212cc8995219d2b2354709094a2c42c44d88a8b32425e4ad0932f4810868a89664846d1c413b2561dcad22642c6588b204610968b7a9a454899024ac4f8b12741476442deb9ab62b68d83ba96598ada9e1f4bf861c870c310215d5732c17c2b8598ee5684c87715a3144e83726c29aa993544c791210b98869069d90b2962968d94e0770a25283b9020ee238869261e414e9a8ae21c52c958a7236a396625a6284358113a1e49b0b31314d5132352f08301f88d17a958ada1a20c9b13329c0afaa653ab630229d6712b1dca58a5841a56568c682056f14a90895aae2ae868388a522a9a83b80e8e25449917f4cccb4bc4ad0b25c2cc458b108a93a2c44f9572044acab8a9a5e5e9ae08d2045895109d06f29616c8a8c519910230851aa2469572cc4b8cb08113e1626b852ca091a8988b16f11a5e82f49b25c274cb4ac0974cd2b2ae53454c6b91316c4397b16613a544929151254ac6b91a1fca909d91525a6452b15525659c166a392f29ab7a262f47915531a4cc929471254ac13a959312ce5d4a592544d2149d19)))
(br 98
(k 9 20 0x25622ea3898915052a2e4c4a390644c2fa8ba8222e256a0a7e2622b64c48aa9628255d3f32c32c988b128e9695622e28238812d311a4b3115166505271511475045e8a52622622f46913124a08d454612824b52f0a988d2cc859332d245452a6a25a4d44b5311510b5aae9891d282272a38ab94b4d4b314a8b8b146427c2ac4fc9f17c45ca902e91d0f24651729413e295171b456c218a71962628584944b22e989252ba4e4a092d2349d91b51c51c2703891a31851c98a1663c9d91b21c2343917d27c2344c47122e11e27416c8d5445691d294504932cd0f13f25a50c4b48d96b26a988a1ace0a4a7eb988daae52ca1aaa15752453943146a782baaaa62474286a591b4545550f29420d191572969589789d8f21392368b8be10e2de4793f09327452c1b49d115474a51c44fd0f03490a2943108504f0fe1b45443886d0f44291a10a8e8a213a2340e44e8da2a223251845c8d25a34a6a26a388c25981f446865232a892d0a305108d2b45049d06923c499660a23688b88b8c23d8f210a274468a3a5a4646442755b14e8ba6212623cb12f4bf)
(br 133
(k 10 23 0x599470ee29c51c658772ae2d430c52d310b515a908cb29c2dea68772745449a9260214a712627440966909312f45882b29296624a65a568c89aaa24ecb09452ca0ada8e5981fcb34d42cc9a92e9285dd255244d4d09431845289d12e908b12048a82f2595212f49d85eb3a5b51952c9585994b09a8b14644094d2e6574a492151c43ade22a4c4a4a361154c452c2f551276908598aaa42a481c4c795b2cd2b1629f88e8a5a4a17b18c3b93f31e5ac378bd926102a3a4227e2f499a56af82f54b2364fc9588753cbf14b16614a25c5354b29c29cad135474484274a693514b484b32625e898a6609d24211a2881c51929cb31225a8554d4a8626a8d97311b53c2aa2868a93554440848499aaa5344903fa924754f14d1844849d52c5545ad7328e26aad94305f555274a1a7e535312561554cca6a325f81571b497097475191225ec4749f8a889993929a5443d88725e4b817d1d262528b78a8aaa3c8bf4642720f2b7a324ac9893f1575557d2745a9960a1a7e0ee8d81dd4952cbf1722d4658a90a911630c5a8bd4644a95602fa6629e51c9793329aaf95127e2a2a589897a5f8204cb3268c8b511658a2e1a14c414753c20c1ec8153531081474204ada3229e518a79568b84e8974941e4174a71061ec29e0ba92aba3b8a7a8e0c0a8e0be1eca710a989195ec2721ed3123a2aca78a3143465171434fcbd1612aa988a912ea69172da2aa17e90aca2aa2a450d2f5145353913b46c4c54f2a606145c9888b97a04b96aa68a94842fc4c4bd5151904e9a14c4a996113117aa294f08ba62aaaba0bd4649fa3a27204e9025eaba2a64c5511470930652f46117325c25c9d09361c548a7485252cc0814bc4ed57262a6824255d73534ad8a1a6653c53c57d2f2862aab6a6228653d5d45c0e69d92f5145cca193347415723a3b84732e0bc3284b97ea1814a8ea2e5897f29e9f85383ba5e9299687845ca6a622d49585444848993aaa8aa92605a8ca2baa789d4946591743c8a9662c432cc349c49c9885a49894714962ca192e1ec46492931236a994f04baa693849c97ad253c5a97b08b55d2b2f4274134494c093a24e4ac92aa6408b8a925941c493aa22969896605252b22cc29722d432c9d1628a84e549534d705493126649d170fe22c4a8525332264642c5252724d42c46b89b36a1b5312ca26aa884c93121e55c998ad8be5a456c970a5a6a4cc3ea9a5397a24a4c4b30a89522cc9302052516251425d1b2f48c917274e7)
(br 138
(k 9 22 0xb9a8629c99a2e4d43f92708b156c48ababa4c42743b92e658ad1722341c49594301349d21a388a794e535511262b4b096615d5443f8930b0a5e8684bd5136c2623f86daa259c9da6a4cc53453c0c653ace9a89ab122ba5348e8e213552459d0d5b401ca8a8610d29e5389d08d21a3fafa8b97e15145c4589f22632c204b324e22e538a912e22e5a98622614b09d4fc9713321ab387713155ca484da9e21a4fc9aa3651c10251ca4a9e52c21aa595b2e69a91d1314bc59d872862c20fe28c56db14c45a90d2869f85457329646cc9aae27236c86a668b84d8309b624c36c9d4acbf24eaf83f81623f84da8629d0d143152659350712d432c9a89316a4f84585f90259a5e4ac9882b4bf15f53c458b32562d44c49d07f2c465865865afa5483fa6a8b85982a51308d2cca789b1fc4d4cb1262c5274b42e25a859aa616a538811861fc589670b50bf19d2744f8a90a932d2b0b529c589330fe27632cb292d27224c55c5396258429c204b106d264208368fa2cc3b88d0b12142c8792fc2ce2665897e2ccc08c28680feb896632c5482ccb529d350598fe4cc4f88b07f434b08b52a24aca998697a320b34fc2ba5c85cb22524568611962d52b14e2c4d7)
(br 153
(k 9 24 0x9d46ca594114f5345549b26a05a93a9f84ba96504bd0814b41366da3a4644746d9434ac1cc1cc2949f8972929790211c25cb509d2f66d817d3f26ab2a421265350d10d0a513a1c56743c11a5345e93a4643f94305048eab60be4756d07325c5dd3909b53426d2d27486902525172fc25e4997249c23c27e4e97e73831e29493931484704232504a692d04d92e9587d204204a56349885f8768b817d3116421e4081997e9f887817e9fa4254c9591907949c8782a52d12b4745048ea32535172045a8da1252ce1f4810879028b8872544ad590aa8e26d93a658d71860878f645cbf09613609917a8b863d1739c2f4a911e4347b0bf4bc5aab6046ab6181464a4ace51c378f64ec9791b30c458d714d16a1222546f32c29250c9294b117434bf12a43c938e711635c26446443c9504d2748107122ccb03da3217a464e708b8f68d8b517e13a5649b031e4e90225454a2e6584b51743c1814bcaa8b532d5356c49c6594723623686863ccb45c25aa49471ec35c8b126bb82868b8cb24a5f90f12d30c738d75349702865f9491968b9352049384689ca1a5149293521e49cb28512a28c86592a23a534a894905123297927484234e716a22ca50a52fe59cdb09d9671522f45694f0f654c939021ce32c54c53496a2e40b420beb29490e754435c9314d29430c5f93b51c6da6253813926ca592d0fe1ec8109c936a38a194a5f8ab0398cb2047106109c9412048e97e5442f50d4641b425c2964ba1a29a1364b84db822ac2051b17a8b97e97826d7f2b61592f4aba8645c21a4099621aa785ea569f825a4088ca1a5f95309da323195f0bf17218d21a2f4bf25a408408bd4fd4343c2949524e14a1069f9ce23225c8692b136458d705f0ab8e6214bf28652c2fc9736c14a8c9270cb2ac4b8d72a4b1)
(k 10 24 0x970a583885450f23441961041a321dca7a1e5841ec274812a28c887a765043091a5e843cbd26a49c24d1b2860ac9708f4b4b31360b956ca093913926a8c85c4810e224490a4a4b42cd2f29a73849cb305ecb349c8791712e3d93b13639d311b6a38a500962085b486a964b42343d93a46c4393b1c5191720870f64ec7111b49c4ed4f0b204f4846b8a8a4e348a6276226a5ac25989b1b6244b529c13a8b99613507f4fd551575345ec0995447f14e24d1b06d4d45e8c5a9a9881729a89d45d4b0a5898aaa2b69fa2e9094521a26a8e92513924a08d5ec4991d05eb4a14e368a893a9089a95f55ca2a962beb782cd7f2b62fa5bc5993f5cc7f0408ab93157ca88a892ea59735a425cc99362be8d82f51714d23438899037274a2a82978a692527e26c4395729e4d48ea762be2829a8aba2e9589889ca9a4340ada32544a752d350a0ab68d8d71314fc4e41515548c96555d312744c4c0a5a2aa29d2515550c4d49fa562424988da7626a4944956d0931362f425d1b14b43452cdb29c4352b28697a8e0f62f411912d4b4849d82454d4344951b1311c45e44c450d211ec1ed0d0774ec4951b2050f2fc2d6a884ec8b92f12f5655124e6582a292a6229a8b91925643417a1b48baa22364348b93650d3f0959364097e0872fc5386da2e35c938f617a738464878a896932a8b97e22eb784355156c7388c95249ca5052886a1e658464a6aa25f845d511ce534549192f4968a692515244c958aaa2e464a092d1ae39d312b6b28136435512322a260d172fc938e71ae4b822e24e14aa243c97822d5121e1f99646c6b843c8ba1a0d75448791725a464a697a5f81174644d97a5f88f25a49c6b92e5a85543b89791723686886a86136435190a7a5a3883888121a9597e49c0fa5f83d9362ac4289328623c45d312fc29c9705fa6222b1e1361362da4e17ebc826c6ba4a50c8990f22e49c3d93a28643d4d11b2564c443cb397e435192f44ac4d92a1364348c92725a2fc988a539c1365f8b925e6d87390f2a5472c408d0f62f24b859a5e51519096a2e554bf07b1665845fa1a4c54b07612f5a454cb3a328d9432260b352c8da4e4ecc3))))))
(br 84
(br 107
(k 0 0 0x0)
(br 115
(k 8 20 0x13112329c568890fe25a688a588f51c25c91a1e26425c8d29c9388b27e23643c26cb1224bd12727c172a392617a12ea38b927e27d5b1462624b4ab0484bd51c6593a0972f43d84d4bd1cc29c1cc4596225ccb13124452887025a2e5249a94f11e112a99560af97a43caa94e518909352ce498ad09188d29cb94cc17229429c5c8ab25c33a8e49c434cb1465984cc9893f16b43ca397a22e2344e93b2725988b9621312c412e274cb2cc51a4e1368d8258a693745c4c5351668c8ad051a4e26a8b91b2e50b)
(br 103
(k 10 22 0x1a22cc1c411c9b0d61545188b24c188ad07e1343b88689d23a3144094a2263982644589a26c8d827cad25a44c8e8ee4cc44d2730c3142ce898e61dcbd052a6629a9388f08b11e3986193625a2f47732c11607746d1912d28c5d45b2cc1ac2cc0fe59a5a2d8bd10a4ac46c4b4b31dc46420456d2d28ca730c06f53c8f1cc488b915708b4845353308b49cad89381dd3711249c4fa365283b94724e3f81094627624e8987723622c688e625e48a460ab91517a8d859a4e4cc5188ca5625a5398624c44c732462441ccb92b48d03c8cb1514dc329270b1a6e19c9892755c458a304e90d2725447924c2741b50d226234448c54ecb313e2c45442664999656c46849c2422790d06ea392656c32c868ce1263da2614a30a584932cc19c2b52129c24e6588d07729c8b2e41e40ee3c97a21a4597f2b61fc5189f14e3982242e65989a11b4344588924c0ee599a22b4790b60792cc5cc932e4358b114e4383a922026e4e4988ad1dd5717324cb325a43826eab8aba1a494872e446cbd04347755c1ccbd62c065112a593f14e398b332c28c21c659661965c846c6588929c3b87f2f5130bd09325a59a4e37a1e0b12924d8ad15715f4fc15760447a5e5397a24c32e5e8b943c4f821e4645c8a5ab60c6928519862324d88cb0209a8697a2960c6ad92653829cbd2d61dca5a9212306356cbd27e47ace12726c162ab91b11e3b8b912625aa48ad0a8a7e2be9698b09d4bc2a896a8252c8c92714923252c859865ea5607155c5396308b4ac42d4b1492a28d8869a2618544b91ec3454725a3b83d91e2c45685383d81dcb38961eca70b614e2e5731571942363b8a6618a287b4ac4ac6191609a478ad2f4438236224c329c528ad28c2f49390f12222c528871ac2360ee2444b13321e2c6ab86e14e939720ee528870ea2746888924d3714b0372c6bb92315d2464ad572be25e2c6545371129f80ca309152e43f84b49c54d1925a10b0a88ee0a68697249d97262172574aa85ea1ac288693f0e2b988914b24e8c8d143c1a51e4409721b41e50f25a0ea8c8aa123036a469f886a662669291926242c2469fa561734b43f90b2a29397a4d85446d2ba4740ee86a1e454a506123a17491089026a5e45485a9a25e8e90d28a12b14b0fc0fd271554cc89052a9abb84721a05b0ea1f95108622c07e99a1a2dac881fa9a3882252714c17ac894b1dc18432aba26654ca74dc3442de44a6e4fc9585312b49c4cc9393612f454774b4c332c97)
(k 9 22 0x17212e08b12e5c94f49c5187f29c628a508c8a6a4e1bc8d93312e2f54709724e8c8fe0fe262a383f4dc25c8d85ea2e4ecb28465275444284648156c98a5e29a2c2a9859a2e4651529c52d3f04ba6e0972f44dc25c5ea6a4552f1374fc5aa2e2149da16314c302d41bd1b23a4294e4ec22a2c43b8c549d2d12608b8fe539862ac9f90e22a2e48589d1623446291e24e0245274b48696a465152b63148581fc91a4e99893a6e19f2d43f9232329781d4454a75bc1e463d811a25445286045a9150b365ca71a21e45289d12693a5e0bd11949c528ab1729991e0c34cc3d8fe05457d23a1bd1945d0b10b10d24627498a2a3453f0e10c3172294a589d25e8ba6e4b99621610b10b2141dd3b29c2d9725949688908d2161b45691d21a49842c42885896538973444e8418972c40961bc1463794e4388b0fe16c9189331442c10b344834ec4994a1772b648c3f93714a2ac5ca1a5c49f85aa2e0ada2e8e88ea7e54490919262594a282e4971c25e82f4972b62248e8d1166295250bd07b2e4b18b314e32e2ca4c4732ae49c9da420e69f87f5350b0a507f17a4745985ea9a23a24ca542c06e5588114a24c891c224a4ccb923c0179972ac50c8c8ee398969211549392e24e4bc968a5384598a727445c2242d49104fc834dc8b94a49c2d87711d3848f137112384599565889191705b1060ba5594a1cc4983997a29c3f98a65a1e0a54fc0912e4c512e26c16a8a98622a25c4596b21e48cab1468b89d12621e384b108d24622c588b529c9f))))
(k 10 26 0x1230895545ad2d26a43412745c68a9a25a2468b9a226d4933e1553444648b5fcab8bf8fe24eaf8a9a9e0dea184794f2be2f44892149426c8c81a2a6a9229692a4e51496a5e24e0aa1c4d12325149092d4dd3306887f0e625d2742c232a88a89a21d458a1a538258259620a522e99a4e24c5c83444f012d1929a1fd33246bf814a8ca66ca89991749c9094e24a15b25e4ec9b9a2479450935349fa161233444b4aaa2e2e429d0d0694849743c2a22745248694e45a2a09397a2ae5dc0d2aa90f49d1707126c971a20da1fca51c20850da4b8cb15a4ec8709392e2e4930a512714a43c49c871c44652110f1351a44e94d06912f11ab68bd29a275273442924b44993b49c49c8710b1b448c7f121085344a31a44e81fcd122413c7143c226938712ca4ec5bca5a1e24d1b04f127214670ab12649c8592e11224c9089d10f23225e6892725c19c7110e23c12108e32e46a1e349462582782f4a486f1272de25c8d12753c4b52f3442345113a106388d2282498aa14609e4d4a1868a4e23649c87aa212e388d212721e1fc38843d3b1b4694645f0a7a1652c23249c8513a53449a1e21e8d94aa383a893276494a694f042a428790d22e5c8349c25389189b0a497149ca71c24b4b0a2a5980da428e25244993b27c0b69f86b26e45c4984fc969371265892e22a5390f1460da0348a25393f07f45448aa222425c12e4b5192364546549b07d1fc4b119246998ca93f2662324b97f0d44f9628690b0448a212e1cc52c8d9171470fa26c91a7ebf8a391b6540e68d84fc9591b5449712c28e1061ed3f12c25c7322e6550f2c4545610730216043da4216270824a3489194e5ac379350621452112f3842c94112600fa32bf87f09d0d4b484fc3493a24c539390f645c9b03d91726c7d2c424c7908d0a1937256a093f09b2744110d24a588268b10beb4912998a292b13f22e4ac12c9b2c425c4bc9f949256a389948417712d2125626d25025a8a2e89f9c21c24989f89fa425a53542cbd02709e26c3984d43d8852924b92d12d43d1712f23612e1fc8ba7e17a5249d8cb4dc46c4fc8506910a26c1892e08b9124d84b93a5ea8e2322f451c8ca1a28e9292d43cb10448349372351728c2ae46ca788da8e1ccb124c2f652c9da8e24408951c4b45d2f46593a11214625a4d87b0e60d24493b2341e42344d94e384bd48c1fc29634873112245174d44d48708d10f32c5a48513b12e6349d14652853425d234dc8d87324c32614e4296f5fc9793729626e2968bad20e62d89f86a4e421496896a3206a8b90d03490a5e92e14a4ac918ce1555249d89297a4351b17f14a8796299846d1714b53445c8d9334dc46d3f042a2e52c4e442a7eaa8294cb27687832d0f14646d2542cd10a68e24b411ab68bd21e22452452cad0da296a688910a0d628c3f97a3485e89b2750b12511b21e9795714f4dc709265997e025cb31fc518484bd4fc8aa164ac10a8593722486852885a6a216059a164847f25c96a8e22a449411221ac2f42f4bf4cd1713e618db0a897a11934449ca090b2ce1a28d97a4b5470bd1a24584bcd10d11370e250c9c837a5e2b4b312255d0b29a28e8992d15748d4910b2749f84b52723226c2147d05189721493aa242c5945ec5ed6948c8595305727e2363f88f14e27eab84b90b52c54c9fa4e27e55a8e5e96224e0269621624492e17a8d8a313a2cd474ac5a49f16d12b5245852d09b2c42cccb454d7))))
(br 135
(br 93
(br 134
(k 10 24 0x821b42d413433c5f0a529d8b1969d844aea15c4ed33056852962a787927610a5e95e1960ea368bd13e4c8d104955929e196919722cc448dd0b91e427e919470be972ac92d45468853caf2f4374a50a72524cc3f89f25a2f4478a7a3e5a85397748414a658d111223c5a84f8a529e45427cb52e414c5294e116738dd4ec7113914f4b49993724a1322bc92a8216c9092314a4bc39c1ad2325a4bc21d870412bc4a8a70ad96a4b5c70af16c9ba7610a4cc0e4790d1484ae8429622429ea3a1ce1e4428cf17e4dc4b8a722a2d4488ea31671c53453c598825041392125e5788f8b62d42a24543694a5d429caf1214bc9b8538414b44b5234ec61c584378d11474e490b5a1e40ae2388716c0de438b2a6e51c558820825aa2622629c21c550be1f44888b1d41944581c8a51e4a08a096b4841e533139282428208b15744853d4747f17209da4227a8e8e716c2a8c390a22a1d4ae892ab25c4910c5a2a4ec9989722c1cc578a729e4ed2d1590b91323a92109f1ce9d9335445442bc90a82344b688a92d53c4fd1d14122a8988991d30e155711151a2215591042262949f12d29cb51c543051cab87723e2b44a8ab53c7195e1c6488cb02b4af2362246f0a22d4a7040b023745a9591229d9370a69250871471ec9194d47c8aa9e32c2725454f5cc2981bd6909c93f47c9788fa4632d410558578daa8a4a0deaa9150cb14e5a8dd5640c2574408f256446d3914e4542a2a78a8a2a5aa7615a909721160914fcc389f8aa37926204cf54d155b463c510b548c1bdb34b44bc498cf1652451b04b49148c43848926d2846ca707726e4fc4493ecb8488b61163284488f2ac5c83b8cb11e0de19e3b83095a2c41bd1550c51c3b891194244a72bc6e82e541242246c084393e3c84792d1ba0791541ba1263790e24421c770f29684897236856c8a8734b467b1622c2d421c6f2ae484679320ee2b6538e32bd7b12527623ea0847c4790e29d2d02b453a3ea094729a2829296916257829d2d454184b09654845a447cb4a825cb128989294f089a2a584a79511123793309910e1dd3b1ba2ac5a94a1394fc4e47913f0890aa535390224774e47947c11f19e9c9811bcc4af208715e5cc48b0215eb08655a46e81ec449612463b9561a250cc4a421874dc10e67aae2f48f8a75bc2728f8af19629d334740f62244ed2329c9f943057a5a144a68a1a42474b30a725a8f9ce548538d12824cca788b2b21ba484c091b4ec565510aa4e426428e7394e29e45896ad6344a09332a43e9150a3937043a72a784c94e22a99a7652825a538c25442647116209ca2a10e96947204b28538c94ec23c30aa22a29494d09d8e24f49c8955c42fcb153c254192408a929ca39510cf1841f4b112e9983c85993b2a464959504264a0a42578b08504611412bcb88bd05e90a21c2bca92044f4a505595258858aea1525ac589a29ca3a03c97e53c3894a0e25397525a15c478972d519)
(br 104
(k 10 24 0x1713250b1521fc1965c49d2862a49092f09d2a2be93b5743287d15a0cb2b24fca189f1fc2a89d27648c54a5a13a4b4c509d0fa2b414e859430f40fe90a5a3153d07d04c98a4e9b90c54f456a5204e898ad25387916a4dd3d15a2425155d13e5b40cb324a713e4ec5451f26e1952909b93248c409432d24c52d13d1966789485b5294c44a53d0cf55427c47d5311e1dc538e329e5a4989434b43c83b91f1660a8ae6b48ad2cca194f25247c4a93712ea9a5a0d267853d2d26259d5546426e988cf1669089b9212d233d3b21c33a5749d2d21e427c9709732a4c52d09d25a0d64b90e09125ccf17707916ab997b282598bd4952705983b8bd90b23d3f2a4458812ea2625149f89c89c8c550426225a32264ae90b139262574679528f8ad89897e9d93a10b1dd210771a42d64b8a90c52fc1b45d05d1e41e53f15b14e1dc2e82e8f2bd8a18610f2464939021292b647dc706b25cae94f08949c134a71bc166ad97b4852d15d04fccb12e2ba3b87a09faba2acba93a4c44b8a947d7d1294e42da50d5b19e11e558c592e29eaf89d0cf49c94847d3f2ba6283153f2fd2d034a423149c8f24886283c85b2442629b837a521370f43154124e29e8c856d190f22de9ba728f8409234ec9d0d22b61129b98f13e5e85049d32c49c10eada8642d211f51d05aa5211d25aab8ae1272442f9192523b844a6e0732740bd112398852741cc8ca36378658bd4743489482a63d97b2aead92115d4c46f2462cd2d06290a2a45115b12d08956c732d448c1fc62a62224489565388c87724e3e84081025743b9412424c52d24a25abe91f1bc4585f55b2d4a711d15615b29d2d56409a9699251c13a13a3791d15a2d455893a3e5380deadaa6324569932629693f0f2a290e1690ad0be1a5451bc4852d12d4a40de4ea3223251c379251cc1e4488ca1f406b21c5e8de04395217c348b30fa378ee48d1d33d1302b545056a7e2241bc9392e15a274ab4b4274cb4a41b44b9310fa9c881094aba05f25c4388956c13725d5d2ea5157747415b1675145f16a25a9c8cb25d190558991029687d0974749897e23a4dc89898a9e1cc4c5271552a6409590938de21c448812a64fd2d27ce1)
(br 144
(br 146
(k 9 18 0x464489470fe544374a52be23212aa195e286389771724bca690b15223250c50c2aac68bb93a24ca50c21d432d151b4196a687d27a5c85c95123219f32ca517e4c8ca9ab09d27aa888b33246c5f4b90b950496b160371cebb89e8b925a47c7385c8e75dc5f57c54c166299892a46ac3b8feb985ea7a30a5345995542d4715b0af823ab6a39665fd1917f25ea18464711711410c28c8812cd4d13a2f4ad8ab1ba5485055147c1dccb0cb077534c0a86b388583f91e254216325732b662425d5f2cc0ee3c8dd2a57714716647c9f95b04c8c61c5670b35dca897e39caf5142f656c64a9a14d25a374715441472bd431965952f06e92247c122bba9a1ba2454717317e17b4b499184575151fc25e2e2a384e9152044c8de166328dd2a423e28ecb8ee4bca59430a932c0292bc324a527450cb3aba1775f54d5cc2cc2bc9d2fc0ee4b97a85a6205295211e08eaf8caa38872860de59c15e1e5472a42a4ab1475042bc558fe324a98ee1962bca0851d45286a68192a294d5cd531ba2821a451d450fa5e92d4651313d2ba22a2ce42cb49472aa185990b3a9aa88cc9515cc6255d1ba6588997a2a67385e93d16b17a295513562045489547c4642942e6a88c64f44b9b933a658bd0479263888c94139c28a4dc5aaa60faa094719623d1f11f11f166b987117a858529524e82d25354329c5353d1ba33c858738b3b0217a11951c9d09d14a324aeaa22a25753d1bab99660b313a4f427429cb894a2445d13e2e43eae62ba54d6729a8a8a38c914753459caf97b4bc2d63c94d42c11c11d7325c6e9961531665c54744c052ad6a394112e3b82546329aaf8bb93e27abd8c597b27ab384b91554d1f2bd27)
(br 160
(k 9 19 0x47c2bc3e83e93a56c568b5132be9231929e89d9725555126e0ee8991d0af0f215a3f8ad93715b2b4918bd12a27a2bc9913d1324dc7f09b8bf1e4cf4745a83e91d44c648b90a995756c9d4744399f31647c2bd3b16923a29c5ea5a0af4745c93b604474678e313a458b504e8ee899511c54306784ea8e8993715616744caa88fab625aa193716a5dc15f51d130872cca19371e4ad01e5452b53b03bb2e4dc2751330a2ad1d03ba264dc56d1d11e328e32a42cc04a97a13a6786d0fabe99d1476342cc6787d192c28ad8c9535452bc2bc678b329a438514af4ec5548d88b15a27409a5e8578da2d45687194727451c7307b1f4274c95151327a8c817c21c4f8bd0e6ba8cb12a17a8991d15112a3e8f209f0ee2864280d82e87127c5a8a31e45686795226ea9aa25c8dd91313d6048e8622329c8545430ad4dc8c8d0a7a3424dd2922638c8b17f26e29c718cb08b1c41c47307147447caa9370e45483b9191c68993a2322cc2cea591932c53415aa988e93a5993950c52d291552525a5131c60b8972172498ad534a38c90c95151f2bd27)
(br 181
(k 9 19 0xa183089d252a695122a1c42544e87123d5d038a3e5c91915d4dc6e8fa22a5445e85147926e374630fe1c449c465151ce59caa8299191ce98849d435bc4c56526e4a48b14326e39ca905493750c2a53123237996073aca4a4952e25449395d22a1154c49395523a478a38530b0a629382f32e14749c652ae2529b91f09f2162f51909713e2a4b29ce6584dc2bd1923cad2642164e82746589f19e47c3f9232044c57b13123e8593212e265510859023b97e23e28a52827d512aa4644b9431ba2b52713f32c9686591922c5e96a38c14a2d4514ad95e24ea89810c922a2d53b0972f42bcb913b15b17e57a3a151324658bd23a2ac8b13b23a96a8609d1a32bcab9675342b44f93b4548d92d47c24e4b91d22a858534578fe22c49c6844c93e0e25eaa20bf2bc4b5510ab22c71a8617a22d0b09d85ea8ea897b5945446e8752ca0871222c21dc204ad2bc6f144718a89ce22ca90578ad2d2378859162ac64a2a23e1c4658528722f4b48a38658af0e68591d10e56d550af1691c4488870a41c52d09115e648ab1523749d4c41925d4a89372b6438649162b48d82a64ec8128e42c9d2ca2b44a88b08b544a517a3749683f943236a890b23e5148a9652ae0ee29a0e24e9451bc1dd1551d31047c3310e98a5a25a5348a94334ea98a19152a251d27085a621f45294318d4e4bf1ce1026488aa76374af464a7)
(k 10 24 0x9d8cb0fa2a42cc8b0458e216650c8fa165c82fcb90b34f4790b30a707d32c48916137196478f29381c4b313e0a99235442cd0b4f4a50da8d85284b8e242c4893a3745e8439271520cb5345e9163743751b13a8992d01e455cb54f48ea1615e4581325c97f42d552b644c9b8578b091d0b515a375452a58909da3e28e8994b25e4e44589da7aaf84c8fa1722a48f845a164b4ba847caf2460b52e53b265510a92164dc42d1d18c26e4c84c91d44c47415d130ee2ccad84ca3eaf847c995442bd0b1fc2e42b6a292f2bd7d26e67cd995f1261269d8a285fab6584c793d4744ec5a9726840e74ed5748c2bc5ca8e0872a5132641c4658b526e1dc7191322c2fc5791d42d4305e95e0b32bd2d02053b514ad26e4bc5fd3d11528a5a8578951163749e8fa8c83f93723e17e9d84bc9d8e26049184e86f18d4313d0972461fc56c7113d2cc13a6657d455432528e82b6968fe8982cc5a90e0512bc731222e49d8e71ba5488e8568b4a7a51c8f95e4ed0b0204ad95e15e56d47514455130814ec6ea3253af206d13b0991e49d1694f5bd17317a1bca6aea2d45148b057ab613a97a6209d94e122a6b2e69c4b9671cea88a99952f26341c86119e8e8578a6a6214e8e8b54b41472bc538a50b3116a885797a9d89eab659c4f57726e55413a5448d8dd4bc6795b23e052b42a8a9a5c47193d2ca2a29da620924f4aba8a0ee8983c8652b65bd1d1c43249484087d17a2548507d4542152d0348812f46111f07d44c8d84faa24882be9891d2262be2f4af29c6f04b9151964f55f13e3747914722629c6595113e4c89b9291292e69e9131c645857c5994a4b44ed132d45340c253a625c49784b4538425cc5ea765141851d11d6345fc5393116a22ca29514f44ec22c9d8c929c5d47912e51c5aa2aa18fe0871321310b329c6128e96857aa2378989ce4ec6e88996a0308e726ec091d4b48a9511723c82b88726e1dca8851d511ba538e346c0e65386e90e2943c8e71564e8578a1aa25bc545371515544c49daca276898e322ca907108711e254be8f209f2949b91f2265a843ad20a51c48eaaa10e294a913b3246e84ed3d1554dcbf93129a4bc2f48f8a6a7615a4555313b4bd4354450ca98a193b2a6a88b89b31e42766749f17a5ed1f13d4e42cc2e69daa2226bd8771a45dcb992929a5c45348ea862e2a98dd18c29c5c85552932ace8dd0e411c478dd25432c4dc6583794e374693760bd5451f08fa9a51d130612769c8feba82b45e88e38c4789508aa8647c9e894931554b494e1963c88a8a744c44c4a8fe39c2ccc91ba39e3226f4a70a7544718dd1c45cc29d4322613e8a93127a3246e8fa05d0a714c6f0a72b421c771c6194738dd2a42e6979532766340f21923fa2a094c68711152a4584cf072185432aa1969e8528c92aa948e322caf49c0b315a2fca695e17eb2857996988ab931053a625fa760c94c4baac20b9a6251caf13132c399295542fc658989151315a45a94e9e85dc6f531514a18a68b54ec4c53d19e8f8578bf1962e69d95728e29a13a2d29ea7628ea8a865dc4bc22a324a74f498a8a0b994e5989e8b532d2708d9028f85792a5281c44e4a7276a18329965a4aa87917346d1d42d5d))))
(br 159
(k 10 27 0xb92261f42a4e110a4dc8f0c622c2f89497329e1349f0b933c3481c2548b90e32c28993d23c6788b14a27c2f9962629d89994115a1724c88f0fa578a392a2fc4944a4af26227a42857a2a2269d85045893b51d2d23a59844c9f2761cc57859a2aab82e620470ab6314b0977131454a385cc6126e494474911c20da89a3e5949d87084544d53c2a6379871568f90b53d1d0e15944758506f2e62d84545121447d611474ec494af1044549288a93b16d4746ea9e1ec204af08ea3e4ed850af5848585e4780de8e81bd1d0f63752d16a479652ae4ec5795a0b6374628968dd21411ea79430b659c9bae614323aab8308e1204bf12d22ab285fa760a51c2a99252765044945d0309568e8628e14a51f15e4f8899161524a869cb3855c6f4749b885a361854f08b25a9485484ed2f4544552d0a7b0e98896a5225a3493217e4a496a82151454549412d418a3c82fd2d1b4b288aaa21ba224a916a929664382bc898a3a62554a78a39c29295713e1431f51d2f44741baa790e2b4398b91154ec6795704897e2e44b461c2fd5720444d3b21c4b416d294dc9f0d207923c4551325257821ca92544954708f23a5e8e315c2367088b1660c953d3d27644c32294a625541c294a5a2540e127d1f102254459551664dc439135045e8a909896602f98a23c598bd28642c6f027d311bc948c20de2628f84fa520de8595e2d24a4488f22c54f0cb8792a410ea78af18a3787f25222c1bccf5045fa3a054c6f06f2accb957057a3ea287f0a648d4f08e92d2625791633ca917e0af22c479661672e648c8e929262a792d10e4f80af2aca919e45aee51d1513717a1511295742ba488894549f0f2324c50b95042a85e8fe42c7083849113a4088b11d2547d08f0b30438f2479511965491f09d1521fc3e97a25467811e489132a43e8b914a5944584748f32c10e5487d1722448f8cb2bc2bcbd06d3846f0448872a4ab1690fe14aa88a91c20912ce6289ba8615e54857b2e152898a7b0e384968de15e2e4898e12ac9f0af3242946291d1c232c5797e928ee10e12922a1c64a49baee1dc92aa213e504928631025788fa3a4b4438e21c6458438af25438d5f0aa1fc4544544c49e8e246c9c92d26eae929143494515410fe59823e9488b2aa4dd772ae204928cb09624a439c22621fc17ce12f422a23aae9668592e12d1512a65148ea4a4c5431515b4af87d15a2e4858a88e209f4e447d310ae93e9698a2624b48b0b115b2ccb68910e242c95131071474459332a42742751d1525e85484e49993d474a097353c42cad93d67c5fca7a7615250c7313d48c50d2532ce7)
(k 10 22 0xaca32b092726e4bc8d91525247489862823c6f1cea789693206d4b47394e2322a48a96a4388d8aba3a5c92511d14f4e4ae84ea5229e252ae93d4b42864e8a7a2a13a8c85749d173264648954944941bd150ac93a0de8aa324eca91c4af05c92716a3893912d4dc5753d085013257a5a2745a94e2b46eb0e8c82bc55d154bc9c9375e42d4ae8990428a929c5aa5a4f44e5791445ed2d1923149c95e1524e8b51122b20ca5790e2e428e968890b93242e6578b9564514938ee389650b939d255442144e4448ad51c4c82649eaba9695913a28e4b45795225a648b504390a4b42ae4b4874742142552d06f24a548c92bc7114715e1ceac8b90de2d450c6292723a4a55d09287925a57821c791dc55cb916a4eca909910a648c228e4b45c9372724a41751d145410ae9292322a429e8ca2a28aa88b9a4a14e1524393215d1b42e89d09a5a8e2584a513d2ae4dca091b03b90e49c4eca54642149d885aba53c4f5414744f44544f9874bc4f53914553c23aa1a4e2168d94111514f5140da2e24e94e9c89ca828c95e03028ca26c3861d151c6938ada3a438b091d5742b6628a964422a2323158153c718a795b44c9e88aaba579414b427203a8a89f18d5a4649412bc2bdc104e9150a5314af07922a54b620b98aa1a45c91323a6acaf6845a44f92d645252044744752d04b90a39c8b08b27421c898e749419245a2a0ae90a4b8bf2645496259aa6040838815e4c4a725c6318a4e8368c544c204794941e4588730691021e4589130775044c559274505454742c43c85391313d25c8112d255390fa09f29e29d1d24a1f4569c214d2bc29d1d03b83894e4dc85a3a988e706a0de15e9283f9ce3689288114e708cf1ba54862965089a3a9883b93729ec083ba821f4588a7877384a893d214226928e12d55d2320af2a2071216315452ba0972bc478c512d49d5103c8e28993a2824b4899021ba504b8a7215e1f42f88f2c45346e8cf0a72bc9b8772a429c9396a30a5cc548ac93e29c5347738525056d131cc3b89702b52d5049e89ea8a2e2505392bc5649c8fa1ba588674af216b485396b3851d038aa20f20dd214144429320a756c67952a895e4e45a91d22628e1521525788513a3785785792549c9daa228e5aa8207744c13a9c8a925a14e09a4bb025787d20456c2bc938e753c1f53715147c22c8116658812eada5a5344f9693851954cbd)))))
(br 87
(br 101
(br 134
(k 9 22 0x23e9f9252822da1528a9292be8997b51c51c2e8c91164947723a4cc1471ec3b8c91fc1fc8114a07750cb08a912c3d82587723e29a760774ecbf0b08b322a9d94110222a3bada4948d0771c44f44ec692a24cc9482aab60c94ec40b020b34eca509d881154509415b48fa320b327a16d574a1a2a31e4bd874ec1a48115247c6313d13b4b44b89d93d51c465291024948fab21bc4cc4cca90a14f4ae9291434851d14714313914a4548d1dc1dc598b50bc9491f44ca71130aca7614ea38538de3251526647c5c83da3a2ce45d5b0a13744649715c4b4929332724a4bd8534a381955d14d625152e65ed13252ac847d1357c51d5117e4f40c25fc47d3d54455c3b92d50c4cca94ec2d42d4375795645293328245d1917205e24454a3a588295390770aeae696846a7a4289c8b11b410a508aa23a4b46312e0f2505190e2113234c293d050abaa889da3225d2108d2324cc4ed4316d08d1dd1345419c5b4a7266082121234551dc1dd810772942863bab22261dc929850a54ec998ca0612a22c49927222d7313b14a272b6941302276aca320ee504b907725c13456c3f8771844e51f1628e952678e3)
(br 144
(br 113
(k 0 0 0x0)
(br 103
(k 8 17 0x8ea82276276a191a13a988971ba5388984689d4c56b07f286a08ee216474992b60a722a1fc52ca391565ca890b1dc9395b49415f29c459516149782264e854b2e3ba4a4ec9395b14c8f82945048126416611c46aba14a2a9151225393f13b28a2648eaf210231849c814944ec9f15d01dca51553b14d494a09169e8468a3a7a11a3289e90211550c5753d12949c8b04caba308a3882151574af845a4e29844c9893251c6f02e8a1a8e3b84ca4e2624b8a391314c9cad612e11d2623b896882549271872ba4e493894a2614a8a91f2aa468bca7a3741844b84b95225445891284a758417b4ec8592f14a4c49934e1325e55714729a938a296b24ec384b4991bc254379551315342651508d29a22c2353b5ac51c8aa4e4f425a9daf229aa28dd1472624b94e2be50c8592f11361c49c374a587351d8b2b692830a4086f5141bc8d50519)
(k 10 24 0x1942a4672f62fcaf93d12a9fa8e27c1528a8b528e938929661924584f83248b454a38bf15c11aa38c91dc9484a8910b349c495312764744f55708f2d43ea1624e51457422a4692d1ba245470a52553111544c44c51c9893b2729397b2be28e14d5115f554adac209a534ae94525a1f5431310fa5150b0a694725a9894505344d25d8d095184096aca98a8e378a2af214323424e4687b0ba474a90de2fa11a614b087b2a41bd1d04891a52a628a8b5814c8d51c4588a94a2551303e932294244494aa9520825291a15d29a24454a6252ca092d1bd5106d020985235153246e8ee29a4552904c88b820932468a394242822e528e22841fc3791a5a8099161142d4630458b514712c3886f0995f4b30ce114318c2045c8d12e22cb3604184692622944c87d3241c4910a513126424e8b91d1ba4884909118477085056c8d214a528a1fc2345525a5042ba1a49685d4c4c915b1323080d94240a7a031a7a408529310da14d7b12a8f88588593b23a408294408994c49d91a102319512fc24e2e64c53d2822f29d91331a4292528a17327a988a3ab696846a9a0be90a9894542c4f51f050c8fa9a4682548d1324f53108d4ec2e8a6a4a23e4ed2d08d44c2fd4518414a598c291a45c2354d2d42cc529311474f454826a9a8a822c494b34542623492d28a2aa63492a16308a694124a5155b0a51255349688b54418d1f1b46ea325389884b8b98ce92e4b53128a374648ee2541ec1341254c4a2b16aa8ee5987304b8ee4ed970c915525ca1945584234598731425cc5aa2614b28e5149d99749cbf8a385387f0a907f17d49ccc8eea3a624e4a681523b9514945aa8a1929dae622ead81348d5848e8c287d0c582952f5f48d12f1e44c4c91dc5f545064b0a9d864a9a4754312713e5acb293b192474132b09525cd134545142a53115128a554a684e55f12511abe8a9554b488a992a395d1635353114d65c49c64afe55c9f822e8aafa574a28a71171cc51d6332e55d431852c22543087d19220d3b1554747742c2a45388125a2551f10b12e0b9a9a56d0b514b48dd0b5a9a17312e23c4a94345c5348ba162cc5558751c29d451ba19296a6213e5ed1f1250a692e538dd23e5282cd4519d192988a50a54944fa2a8c892885a8646447c12e98a860971069885b2768591d204a5842d31454455512fc49c599514a4504167294a6849d5f14713f3254336208ab989394333e60caf9671564fc48afa9885289752c770a547517050c97474474a50464a72943e94149c5042ce93a2e22edb9395341f4a2a7e22e15545ca70a70a195b45c5f0e24688bb2a2fc17e3888d16c4fc2689729a648229061f5310a68f6294bca76408dd02d21a5471dc1dca50c693855ca195b45c319194c48e93b4540b51a91a4a294e28a92a8e25ca091706e963296264a69152d232a4557351ca0a4e15d1452d492917282a38b4932d9811a18b49da951c408991a5a113e0f65e492afa17d14e40856c8f51c6ea6208120d1d07108322e11e349194544081a5171021e4850792640c525294b34f49d)))
(k 10 23 0x8d27c0da2348599e8a92e2048e92509712523a3289694523e44d611c653ca90b092e28e4953d28219e1fc6529e5989c851d73264a786f116314858ab9472cd154c4a084f85490b454a0a3a23aaa82648e93933c25d0b16622a96a8616522a5494110235652d130b310c2ee6789722a20597031467a62504a911565c5fa8e19222a33ca91020992a455a8e2fc44cbbb2e113174408c961ca18fe17313253ca910222c4a9432c525059846a524749909f12e51c6ed5d1472052508e9255f4a38c91f40992cccf22d3d1dc3141bd4103f8b398a37a3a0e638d1509d07707733cad8530652a2cb91f29e54853c32ace19e3b92a18a0c24687f27c2a46792e9284c4a928e2ce8e92924a4f53303888d0631ba2acc52824f88107913a4a95f2163e8274b32d4674fc2b8a724e0a896129aae8a0a864645cd390bda72a38948a12c28a89ea5aa792f26613d5845ccb3ae2216928b8848a4a50c454a91662e69689f544a0851d712822a5390aea9642d292662662a29ea329385482ba2354328e3b95b15d1566654f4949f97509cafaa693d125054a4a5cc6d5440dc20c132258ee27c430771cc14a1cc1cd691dc0bf42d732ce55ca795b64c4f87a04104112c9e91a27c2a45d03491a528a897e2d828e9e8ee1b40eea3b3a2ccd284c885ae20e459846952be85228e0628583492264a2a08d27a9395f2f622a3255b3069688a94714a17c6498527a2fc184814cc0c942c7728e4541dc2c93328e4684690b2cca091912a94a6212e4645f46114f216216a189c92d465310a1a625f94114227e50c8c93327a10a1f44fa724b4814744f4a6941122232949430a792214f4f58918946494854a821a15a42a50b23222a9494114453d5549413d5f49289153cb09652825446cd1510b29a9489ea5a9c92f26631252d3d2ce5445c4a38aeac2b989ea9e8a96b11553499854454a2a255430508a25446ea72216aa89ea8230a5a42944e95116a9e8a3a9a27a99a321852cc8c94d4a4232b5840a7a5ed2d49c51c9d1dd8917e08d264850733262883b85532499a2a14a4588a86d4b44082052d02689793a56c479029e95146427495019242c4e8820c6c9a2a22c7710256c4792d12a4883d86f17106f5b4b092d29a0c64e91a2040a24696d464464dd2a417e4e91915151c2fd2d0b995b2053d266aa8325152a294a622522a42324b941274ad89cad24b41444ba2a232998294971424553d1ba25a50c8597e8e94e27255c9f94b2aa56cae88c93f22a2a210b454630814649f88a952535250714b54f11508508b24aa8881063294c92aa24a9696127250427d29052a7a5a85a8a54644e4dd49c4a44a5272e4454548a78c924a544b2933282204aaaba53433a4ea3205f6642295d12a2a493849d254552d15d08a93a244c92a24b53d04e8ab106ae864aa2948dd4c42728c898a9e21692893a7a0a54e42955d0bf15240a868e9622a245410d3f16292895102214549612820854a492a5a0a8a4a5ed732ae4b49f90b29a9c89c89ea2a27a969162721932cd3d1395351911550d4f25e4cc4e4bb8dd09d064aa24948d07729422cb14542cd411254b494813aa68d24b4998a54643749f49c0954b46d147464ba93327a08112a49441a724e8a78272a6afa55519266548b99652b6ae8aa92d1ba2a48505f1525b4be83130a4cc9e95d544664ae836b422c4c48b68a7aba64812cc18c49471a4558ee11a51cb329e27d850c90c95753d042842c430a529c911dc9995b0712cc2349f162b88d59930b98ee2d81dca7922b8933144548ada5a8a832412246a2a01d1dc9d5744a84888a94a6204f87a144911022542cc1bca52a445494813e2457d1bd39214214144a92ac204204a52742b698a5a3751d31517)))
(br 113
(k 0 0 0x0)
(br 115
(k 8 17 0x13e22e15b20ca90a723cc50b14349088cace9890d29c25cb92a46289f96217c07128253ab63149d0a91474c44a97727e1fd211312b6a7854898a9e434a9836a424797a22e045a2e4894e6484749c97a59c9688b08b48429d0d33c2349382352514b49c2345b33c49c9ca322a413eae89311d52cc516718a24c8b054a963149688b19e0f68c8de2a44988f0be18c438833365ecad8a38f6a88a584e9212353d29c53c9284c97a45d0b2cc46427456d5321a0f69099e2c45585e98a22d13)
(br 103
(k 10 26 0x10b0710c614c8c916242a0831a6617a3e88c92d2ae197574b59312769089da8227c7714113359d0d05e90d282ab87b61c2f44b90d30e238b389f21c1dc9da8e1524742b52d2b64f413b20c0ed4306f2763d88b08b59c545274649e837a3aa989e90a07712c2a6ad89e8a0a8656cab89ea62a584180ed4323493a7628a025b1ea28a2aae54d4b2760a111a9d83dace0f69387622a0ee9d93d4c5192040ee4b89510a03b5ec5942321dab6aa850c5d102318f606f0ec319260e6b58a1a7654861c1dc8352cab9812c64bc988e65ec50da320493852c52c31a8640b2e039b1e6054327649cbdb161974c454d432c64757f07b06323a4ed430731dc468a12a451a1632e4f4594ab97b2628ca3623a08d50c5f51b2160de369652b45043bace0c65741ba7a24e0f6234858314f48d82b55b2d698aaa14b1dc9795323656c93a4a152274a19810a306d13aa58a1a1646d4509d1529d850c7b49d192f422aa184685154d4542044a8c2276859794641424542356b50c42c8a88d1ba988ee5949489382e8bd0a50aa1c48511aa19194f48b48424260c4ec992c62e418c4b50c272a193b0f6ac88ca3a0184589528e93b1ec9e88525aad88ea36868116a1a4a2762323d91b1464f456d25116a98a988b59c42ae65384e84187b2729292d23a59c1843e82e499282494770832548588e97a28d3f15d2822828c9712d659ca71450969323b82547715d56cad0774941dc1dc8d0771e42583d8b624cb909508d92a2f95b0b618c9289314c5082b5452624188d8a9a1649c0a2858ee2b6b196b0a6b46988a388d4ec4ed7b15b59ca74842a407b1dc992720775dd410a54cc61c64cc3af653a760ad0ee54850a328ea1a8f84fd5b10627c0eea39152324a42a4464bd56c93853af63d8950a3a7e54d3b03ba8e1320a918ca708d14b4641dc2e9390e65494351c29d3b0810ee59c94af606f29c264771062e4bd0a721c4f8f62969383b82b519276a389db2e57c282495191192f41ec3b952b392716d2109907724a142b6858cbda424555f1ec4b45b0a1a8e3f8142539210fe3d92512612a10e568a7125284532a50d12104eaa68c8a995a4a417a08ea3aa6255a7056a8e43857d215744f8c2a7e28e8681392a47715a07b14e54a424a48c8a351c49b2e8da262525cc4348984b49da322869892921a2155b12759cb98f612108d54449ca150c408a8a62316b391608b50cb986f24e8584f4aa91525a4fcac943226b28b38ee25a44d9111d14728690890aee454b388e0f24f89d8a991d5549493d32e62cbf8276908f658c8594b50c2143097a139286a992d25e07b65d3b11d29a4b440af60a38f69dae28982523da96b394e0811a1484a72521520ba908790a75cc5ea325fc9f8bdace45858513272152204a8ab645438851d5b48445a1abc85449e8a2afe5942a55b14313298a422429c92d1292868e84c52112127662ca390b50cb9850c8b28ea9a2a116242ab91d08e56c077184a927a4385853b51d0d1532c21454f449c2953b0a39391dc83052a7649ca10531bc51d2d50c4f5671ba9088a92123a27aad91b434594ad93d0a14a57329c08e59465147236046ada57c62d431eca72ce1522d8ee89aba1134bc969672864f49d92726227a8e851d452728c821c57c6f44ca192727a9084f48ca8e11d15a4f58154c9d89ca1a1c88688d97b2964354724c232a388ca1a4f445931204464a18a1a4e4c457c126b2ace4a44391b24e898554c0a264c496a8ed084655b2aa4e449c899392ca5b44e54d10450cb91274f4ae93f0b943410489a5a21aac93112d2765e493a3abea8215b1512ca2ee858ee1e8a289fa6230897a3249c46c5445cd912822e2b2aa60a88f6a98b2a96575672a457493a7a145544c59653024c4b88a5aba8a8548b9a3656d0d04ea7a24e8ca5a0348c2899772865144e91514749c5288aa7a13a2868a86d61521494b3)
(br 95
(k 10 24 0x28a4a485055a5250c9d12e042a3a9ca7a14b274a7a4a1922744b91d14a8c82a2928a18f624a9c93f514cd98b1564a4ad91914326630ec593f3364e4b995713956c2ad290a752d4f14f0b14e51d45425c42d152d44742a21046d4ec5648e85085094e25d5b28a3d89d94f22ac584555d2ad2d0a2a7e4b4a69410a70b29e9570a552c29d470590592965285f2ae4fd3b10b13f4ec7713914a8c821412cb550c514c923a2864c8da13942d2504ca7a27a1cc14756d154954313b5eca08a597928254cbd96b25e27a51d3b13d2a61cca3869c69d2f11a4e4a39534540e6a29392629e848a3a25a8628a8d94e2d656c56c4c8a52765acb1a322765c9311315ec92a3e1531ec13a3e8528b907746c5147b18f28c4994e1465751d4e44c8a58a311c9f89f93116b554275255ed0b14523a276a691512e4fc2763994b2729e84ea4a7690227e0f2a2956908016c8150d390814850b12d56c07f56c8c8b639a3a53c27a4949093925a2351516222a2669697b2964e4ed0810b11721c450a2a0aaa3a409332142646125210aa892116a538f62ba53c62a360610f61fc9123211920d2d1a14843981cd210834e446d2d10a4e85c4be96d11a4b4538f6314274734553102290248418c4648152c102a7a160814948cac61da5c8768b629e29e85a622168d9462c2474ab0858ab0f61834953f094a4a1569e93933662caba2a1252751b09d4641da3d91b22a96a9e20d2d464b125208653d1512d14c2b88589625a2d8c50fe0851ec6313a28c398428b11672864e92d2ac2725592d5ac5749294f46d31042ca194e1842d96706ea8e3d8ab4c49489c943083454b38ab1ba52c9d1da9089489793d2628a850c98a2a2a650cae90a18a3c853aae9c8418c51464888591553c20c20d4b0e646c20cab27496a3a3ba2e1252624751714f2d44f53b23203719214f0da2294a14a9c92145c28ea78870834ecb542c1534654711b234a185a8fe10a54411a9e92e50c45c5b1190b68a82585b19d5b1210fe1dc9fa762422ca031ababb8ee25c59490a4a4c829e33a8e5a8455311652525556d23248405251d312869284c98f24250c9ca3a8ba164e896856c811172349d11d2144951509d12c22e25a964ec0a7a72274370c21394c4a5ac208f0dd1d45ca2a166283f93911d11d4e421d4542c4fc9714f14f42d4b09d1322d81ec418874b41852123a65c9c9574eced094a7612e4f42164b96a0ad96a8592921c8e843a6213aa089d9193b52104b97b14521cb1a4221651d4b0f646d2529e11b11a50c2592e21ca787b59c932cc16a47c2d4a7126a789108d4b45c92114107b4a4a393d286252b1894ab24cc978a78b34642348a9592e490a9616c4f51d0b10870fe1514fd471b420cb301d8da252598ab8ae4983f94708347c771390a10a11265984294a3029fa427684880ed191191b463c77077544a1a2a3262d42145a8f6528dd29d3b03b8b114ea889312e2cc2cd1946c16229e4e4ed1dc9089312255a1a0932742154328a2868f84089c9455a50b039a66968288544a728227e8f8810712c43c81264688f1b4c54b48588b93f06316c11a558be07a8589fa960da42ca5a9a0b646c8592e07a28e3095115142c18c972b25982349724c9d49425c53842a2e24c2043888b9624c49d1311172157b0a716206e29d17132968428b10a0a8a2c49893927449ace10a275714645448588d90b0f68c8598b1126166ae8aea9a4fd4f1574ecb511f0dd29c374b14344649d94513128654c8b83d9452624082aa8c8b5a62a593b51c4eca38dd46ca70a28f657468ca993f34a9d89747c12c4284e8c209621449420c972753102589e89d20451c7b4c409d20c51a62a696929c2045154758c514b90830a71ec2ba9e9029d84289c93a8e81842eed392e3187b166166a38b524d0b484bd)
(br 89
(br 98
(k 9 20 0x929474e45388e8ad8c390b28e205252742628590a3b55d09890a9491915d04ea7e1e46108127e54485098941574bd4b424a9f9472ae1dc539192a40ee92823c8b53d1511d14f42ca093b49c11d274bd2722a456d3f59c1bc28ea897149451ced3060c60c6a08a888a9514654b0c0acead96129c06f12c4f48552c4309491504087653c648a546469d1d12d46c4a52729c2da7622a2042f44283491a294a722c4e48e84e5452ae63c9f8515194ec29e8cb021da8d8b4a4e408549271444947125285aa628214a8e92708cac21e49d28e1153225955b0f21029c8b3a4e2d8949812ae4bc93abe5c44c53d2a64a46456116152c4c4714541c47922c28e9c856c794544395213a4e4464458b62be0c6a59274541168a93966d51064a9e232ad99b23a27d2d151092a9e9688525e4e44089f8ada9e9889ca521414e51d46c2e21254e54f0b09435cca694f2ba55c29454b028e9752049484585490624a4685753928e4284649d5d42aa53492a72c08c94c4594928e21395c42041745689d0c45493917353d3113908d29e988c229e5c4c894d1c51542d17)
(k 10 22 0x49c1c51733651c21d5b2762760ce1921ec11d210ed4714755c938a38938f6a58242df90e458348a514f22d172d4234458b60b51734c51723247424aae91715a5848c945028e9ea4a50cbf8a394324e9dae62b4b512a4c428a19c4396a4c48bab64752112902694a8b8989290b54948c9925144a8a953c24e4eca794520451cb5098a2e8c91d2f50b02348c8a39251168a8c2046ae28a8e217240a1a2a44b92713142c24a478a5afe172ad89e8ae898a4a2969397a08d494c942c2fe858928c39430ad5150b12e58c4f45ca4e375730be025a7646c8712e14b42c4694351d5b2d41729385153d56d2918710e4a44a52744ca0a420b517327a9292723a22c4f52911566d210bba4ebd91b59c9309ca322b651445c514994853d05cd471dc1e54f12624e5441a5212825653d4942ba909274b44f40ee85a62484a0a3a06f19c51d170a38a791956d1712719c19d7b1ec20c9714525223233a362324f4a789eaba50ca9a7608f29e03a494a1ae2388a8a3224e28ea2a4224e568a142cb527427424a28aa20a51ba9e89d10b2340b29ea7613a058a28dd46489a42050d4721627a37451aba9d8a695d27aa58a2a3644d211042a22f83689a16452c8595b485170428c2868242242a394f5ccac941115434532164a40f628e4684289da2a10e9383dabe528a592723637a4253c49c90a2e43449c85a522a2ac82aa829e8a292d10d45421aa8b020dab389295124eb8829ab995b2829d945226908a892145d191c44341272162694a0722f8610858c2168f61042a8528a210b1ec208551742b2458a50a520c4b8d214a3183f86310a0aa3890b02745428e2a82a8e218d3d0821432168a91908c84e86ab210a5290e07b23221a2990a25c4189390e10e208de5084e4a88aa2d498854c8d1b450c4c489a2a1312041851d4f4850a9a7a51c989395744549386d22642d2915329e44ca90544a916ab98a988ba2aa78455174f52513d08b27aa188d94324a4e54f15129e54a1a0a2a86939792262ce949152b6226af8a914b55c50ca588b22645425929045af6ab8ee11357d1b0aba7a85850c7708d4f53b0a895f49412d7b27646cad89d91d42c4548e88e89a30a0ea8609a20898ac211a2be276ae90a28a5a8aaaa22765154312549d3d1274a573484b902a8b92163087102a91b27a29a4b4b290d226c08b948450490a524c40c249c98a42594a7939252a890b2341840aaa3a4242c9e93209690d1553b24a4f429621a9d90b1554f2260aa2284089a13b4348ca76184929021c429eb88da286a891710d2324f52114f49c204b888ca4289890a62468484408869422a93d14f1b4b90a790d1b454c4ed2d14f5748b8509194345526515069c6d22e22c8684590b2840da26850a1a9085087a8a84927a5284682a23891a8c88a93b5744ed4f12745c4b54112d286b081a41fc3da762945c94f2341885115128238a7a16d052308468e28696a6481fc5313124a0a6a791a10a869270391551392963d83d86e44c9d1412428d838927296a888694f4ed1904692d1ec1c50d26208d1ed211191ba9d8ee22e574a88a893a51454d2d0c20630fe3089906e8c24691b2b659422ca18dd21456ca0a320baa892711d262bda4217224223c9d4942150d1190851c41a48d2d53d117030ae62622ba9d842a2e22e93a7a10626246a329084e4614744f5251191b411aad83ba4a28e8c91d15d0824644645f5554845748bab6408bea864e8a892553c54456d212d50b2f4a7046c468469323097104991323658c8b8d20531a41a51927e194289390992ae30a769094103492d4ec529422e4b50a12a444c276468ad16a4e46909910aa784ed2107b0da208908d22b4428a1604b68b906d5644b5453241324b46110a5145488313a4544b91d204ed))
(k 9 21 0x790810795cc2995525c3694114229e0611ec2353f2ba488a14a415643aa20611e4508ad92e5494d047c7b12e5491d0974a49e88ead21560f23d86d14f23423a2992e9ca1a25251452d69079544ad93f2c22964fc604ab21650d4f1274742b650d814cc4cd3915915652cb188b226868a293924e2e65855947d1512704588c9421644193f0ca1222848f2945149709724e568858a71b521266242a0823c93a429c822ca384c8da21d3f14e04294e9d89991e528974342668588b13946422d27121266ad91f08f2ad1509f8da45450a5a5a8a7929093a8a1695452510258458892a7a529390a7a722f88514f4b41944b45f14a24d5b0ab10a29420ca925a8e81dca7a4a28a96a9a628274538da52c49c972162ee14ea28a2a9a2e41b53b06d44c8b03e8b91b44bab60b615a458a0a3642c9310d13f53c9095b042a8e8984e43d27e21c9e8534ecc598718451d5b2261cc8f1212a223d6709d11e9384792128ab482994525c27e9489d93d28a53c93a725c8ae849c790fa24ea283b93a27e56c974844ed0d2b44844b4509510972265a5212524e94e3d89f88b29e56c4b9450b221a5c8c52acc9)))))))
(k 10 29 0x10d147085126126126358da1260da868e628ca51470e25e80ce36a1a4383993e09620c519a29d82944dc439a214a4f9430a72353b22e2f47b08d21a23e3f91717a8d823e23ea191927c27a4ec8f89d4644a52124a6884853b23e4e427a8ca52494692942c49325a2325ea8a0da0e247c24c8d27c8b97212928aa889d28627c24cb92442ee344a693f4ec5089f8a31ec4ec9312953c929150a1a42a289122e2f50b0589a210b3447b0bd06896294a7e12e35851cb10f64a5171461515dc9338406d294278612722e4ed22a49c224948a9a3214411a5284386714c13d234a50da2751913d2e4465131ba90814c3891620c308a30fe21c44a1a1274f40fe22ca508b5743091b234ce8465275b4868a2a266894e1da4a44e83d8ce21cbf050d3d2b22a48c88d29e27a8694e04b9161aca395d29c3fa4e17212922a9ea4e858908869a28988691227a76808b49c8722a2348694e01c50d14c23493a7a539721fc34513090813c8c8a38ce9088b0a2b985551909a2e204f165214f4d11452ea4e48a95d5640e2af807434a71464fca507f08c91b54cb885446057d4f52113d49ca727e0711a23597e858868bf2241194f424638b024fc449452944fd71272504ed4ec44c6893d1210625212e2538ed27e1e49ca7a53cac8908389da0413b44d2a25b4688dd5144486895d28a9491522652aca4288684a487054a1a5c8c2029ca511e19c4fa761fc42d2707694a8984225ca28185271321da4a513079294871452760422862361857357c4c810a162989e85e24e515570dd194b90ed14e19c85849c9d21608d1a4a70671371a4ed0b294e27676a26528971730794ec4b91b13b10c434672e441484544a0844c3493d15a1e48710b264af8104a713e21c4788b0ca08508e3487b13e23c328b22fc29cc91271fc3c94a0ba49cb94843124c51c4389d91523648c979252724dc9389d08b29c2a893a528980854ec9288727658c3189319c8d89a07b57c8b0aa9e9131ba15f0674648590a18c2a8ba0fe27a42a1a1a22768691227a3894e27a0ba1aca707b24c4f51b27c1fcbf13f03d4eced29411521c8688923221a8994e2fca304589d0d662d272b652c8d92e11514d28214a4553b2269095d0831745d529049a9e8694e0d624c9709e90d19c9f12327676972508b08534a996508928453d412b655c2248c94e3444348ca5211a9ba26514a893d28e08b0a74ed5327a0891b4688994a43f89322e9390e9688d97a5988691908f2a48b8b3054a3253814e4a4484d129e4b523045a2e8a8932445989297a938488de27a2349714708a93329c9f90d244378971a22f47d10d22e5f84ec9096623417b13ab89190ae93a90923344498499669381cd272164844584c92645567068966a389e87b018d5f4f49b89e50c9283392623415528a909291121cc4f11a2525749184f48528a2743d88d2fa9094f19c19c39a4a68815f1552113b574978909234953d1194a43688c9294cc8a9165381126895d5146f068a4213a48c14e4589d21690a4e4b88c89490b13cbf1212763453f08582349319c3c88b4845889da7e5489e822d190b9a325394f08c91e9491515f2424548584594e2652508aa4a36845a860e61ac4592e1625485389d11659a4e2fd1713b17e2320ce22d5f0da2662584591a53897434a50a38938b124a329372e627428e28e329525ec515274544954f1252245351923c4352904a4a53448c88c8b34843450d10d1164a5231471664351529d1302524dc8fa4e24e858469521bc89926909170ea4345f972658e3)))
(br 138
(br 90
(br 107
(k 7 20 0x4f83f9421d42784e9232442246311b15104d4b47515a5096609748c91056966898aca3e1424a50b05095146c2354b2c2538a88d6a48a489116410b2849f85ca4e5984eac21661084d9224583f8a219609d245912922923a8a4ac20fa11657c9d0ea27c579492852b02cd2b1715242348b1c46d06d2563084287f0b6588db)
(br 139
(k 8 21 0x34818c539662fcaf4b42bc13230cb30e6208cbada29d350b15ac3786b1a465a960b12bc87057a5a4d896b0217e3e85f922061a9638c4da1609b0be4b8096a6aa78fe5995e38c2c41f42253530cbf14b3b4b5a1a36d630bf23e38c236578524209392cc1c45885993d2850d196a5a9e5282ae5384297e0ed544af14b64432c912c2a78a7b021862fc6daee25cb914b1164342164356330c2bcb93241bc1a46192d324a58af053cc90508d206914f242a5a7a5788729c9585cd4b13621c25e5395e4ac9742c9696650c658db13e93871838d4911e3b4a714627c9e8cb05196646c719270fe2ac65a9e2c21c69394a918e1)
(br 143
(k 8 20 0x13e8c94f11a578a315c4d8a50af2e42bc30cbf25c4653b1c211b2bc958579861b44d8cb17627d2704b9c648c8c8cb2a4a388714e1a72be30c8d8a90da186558bb0564b99532ed2715e2844183095a14229a93aee4f81a4bb1c25385d9969685385d93e918c944c2768ca422362261765389712b2fc1129a8910de51c549869686194a14e9185d85f91b564898c315e5c815f2c418458a8e3697e21c2eca912327d3b06d32409f21c20c1b45790e5f8588a11965385f91b51d3b12e09f25c54825ca146ca393317661a32868db)
(k 10 31 0x12109f91b2bd4b09b4cc958a591315e4fcc319614b14b0992c233a269a88c8b11222e5392864ac464a79454cd4714b0af4d4a7054d5719d2d0484c3172998216b18b6a26a38c3a865789aa7e4ac8d90e0a1434b32561c42cd45226578890fa244558b90c926c26cc31b615e4b412124c468a1226274af27e4b4b31b6a381721b4af19c6d86e18624c8b053d0b30c9f8931721663249591921618642c498b144caf13613b2268c93f25a658ab21c12b21c4d9472bc2bcc31b6bb838c9d9331568c8db19626646c9fa8eb3826cae93d02cd2d192aea1a2de52d7328e2b46d95e10d2bc968509c68d836caf2e42bd450b323657c284b0a3258c55a2653821a51cb09872ce484b311651457d131c630caf23c5da5e14f26646c346544c096153c5088cac64847185390d09338d3b13b32c166a799236d2f055ce34bd2d2bc12f52c6d92b2bc4d887276465450af1929f823caf14f29221d332864fc9592d30c708ae0af44c55c38c4ac2cc388ad1062e50d226ab8db18657a5e2324bc871761134b44da7e29c9f0b908595e9791925a30c7092e11308589d10a3491911244cb3152121324e30b32924cc4841bce33243854b0b36acb1871a36292398a324c0a54f44e92f52c708e3284a7059a32438c3022c4d837848aa234861142464e31665396116238461a5a14b44c166968599922a68c93f61c2d9960b3119276428709c614a508708338e64994e16c52c1668c94b2561e4a893f11c2d99630c8f0b313538c5485b0e3216274518bb24c29ca10e11369692b18632c970b905095a1266052d1451454916d464464c09611844ad2113b232684b694925a294ac9812e2928b68a58a9922a481652d49490ad223218f26a4645094916cc5846d4b4ace31366043d84d52125e15a378871215f438871b5e2c48b14b1c64ad690a59da1570fea596923671986296658ae8be8a5aae90890b025a421c294439491fca12cc13f1bc5394224458a5a0909722b4e314e1ec4d8b130232c09d2d66c07f28a4a58f34e2c44d493256a5849a5a51c97ae68980f650966256122285491352645289b09b494e30e329c56452913464498604b348458abe0464935344ea422c4c905386115a2be4f5210538a10c2142b68b928a9e8a886503a53ca68e213d4852552cb3136166524b897329e15a509c60ad11e15a5985092111c53a9660458a26116958539968595e1611491624285b0b324c104a114626419c498284b33025ac958914b48c95e8987686b30c9d93e36d27031e2449089d10a718a8a5a284a71432a4598a31969388f13e51c8693f032c38c8b0e62425d8db49ccc84313a176968a48432ce4bc868731b6a394e28c9fa263852302be9d95e4b4c0a7e5b4b192313629c4393328e30c28e2ceaf8972ae5dcc0a7e5a453d2d13f276b1861a324ac1fd2343427613b2daafa1aa389714e5a44389aa3215f4ec8c8a88a130d631228581da868ce27eab89714e0958daa8891142a389d88742c6d97203195e5449f8b11224f49ca164a4ab93b24a4b429e86a362b63b52b09728e91ab208592eaf8858ae5f4b988714e51cb492b296464a7a8a18615eab94712e21c21c579470af25c24d572cc4889f8af26c57cb913e36c1cc2be2368c94a25a9f8b94ec2849d986053d1915f29cb11b43c84dac22845b4419662445c8c31b657821d3b232484bb00ea50966618af1b61b44892e86a5e384bf))))
(k 10 24 0x296719132ac538908999250fa2d94f2be29ea58c308f1c6558908de29c4ba3221606d42d352a61742cd1325a2444e8a5844c910dc9d87928614326cb92321195c4b49a11724c8b14342969293323223286a4264824215a4095e5ecb389294f196a9853caf23c32a3225a52425a238da0da4b5132761224e889a4232c102b69871224944e92d2bc59c9e83682087f1490b4a62ae8da27a9095e598b393a4fc1b42965995e9aa1664844cc929e4bcc79850810debd864ace4649a8512429185245252d57c598afb3e12d1c49984891e1fd8f12d4d46592115e15e85859a5e25a9f92e1212bca91b69382a69794f26a16686a324b449c9712f4fc9193e09c992544709310bd95628c30d5719626c4d4a70ab1bc9393e2c627c7092e969210c31c249c908528974351909b172264528b12420de2328688c88e3c886892992b98c0a2621a4643e9132ac44d5f0a710d4646492e578649632a22a49a855cab14e4f85391e11d55ccf94525c1928693b28a47412264a26bd886a661452aca7a7e9185382243babe649b68f8574a72321b6bc818a6da7692933062a7648ca191920429c9f1252cc9a9210b342c42d4f056a3250c488552365cd0d1250a716350ca59251194ed0d10d2969a8a59576dc4ed194349a9611621c4b98912beb3821a40a9e264b313348429c296464812c22c490a1a276ac88ca6a858859215142a29d93536caf09a90d18ca88318911454850b09f27a389720c0a5a2e4b89190cb172494488972c4919614349094526c2be166a593a17752d5d32a46cc394f2ae27d3114b47424a9d8a795e32c53d1d0914344ec429cd30e2bc1dc858e157c434cb0a78ee25c379251c251d4b1e41c24348e8f22141e47d10b53c53c43525195910aca1a2ca859251312469d8978a5a1657afa14b1b64c92125e1324352514f13226ca2a460b39b6af8cb4ccc90af25e3852d4fc4b40d51909191953c5157924ab387089f55c4944c92e27627c7713b5743e93328e29c276564b92861fc2051925a08113324454525172a79731334ecaf0790a70bd9029d9611628c8b9192244b994a86829d5f0c526215f5ed251221cc378ee4745c8918af4d4439b615f4ec9895727e58c86a428f97e2861131614d444d210fa3c832d1f29e1bcb695918686a3218642ca795d12754cab91f57ca493f049ca787d4645c8f25249fa9610225d2d08704644d9629d961119204908a7ad21252c52d434a284ea6213646421d0b2cc4891d2fccf))
(k 10 25 0x21653c86a32226232869211b66482cd0d296375471560908852ccc929e1dc55a7e2767195e4dc14f2be5dcb496a4c4514af12e59c9b87742c29d1d09ca163c8a59292e6324325570ee2bc3c93744c969231250b5192a28969452bc51d5527a8c84b93e3752702ac528d14644886f42c0f6858b992e224244d126a4f4485193245494125a12112d4946da622a51312d2823249a8a90de4650d10d1b65a8a0864aa615689896ae60f6af8a526e0ec485192621194356756c26c1dc968972452d12e61d6d4d49395d1294f58d05ea6aaf8b192d12959cad894aee25a9395f5142d49686daee61d4114e28cab92114128a484504b68a74d45043e9561c24e95d1354b51305dd2d14e618b50b52e44d93b14a8682950d04b9c226cc395756c5393124e8c8ab93f0909566893d0f24b4ad8a50ada6a4b85390d1725a8b8a760be8ca6e4f84f43c88693f1a25a84dce12ac46486a5a1564853127c4dcc909e87d27c9f8bd24226e504648b523251d0d1364b89e91942c6d8fe04855b4351927e4c40be868b92aca281fd4144c484988bd21a8582be8590236cc92bc6ea3e13d21a18a8e88e90d2445c93509321a0f64c51d17285890a329b813542d454dc4dd391a226e4e8b5242348af0b4a76077216a48db21a131276594774e49109a10b0ee5149ba929084750b27427aa49212d44ec4347755c294859311c212142d1d09b1724d44dc90a162ba8ea1a4281fc86aae51c9a8a3a1657a7e4b4252a487712d2ca4f95526215e4b44ea320ee27d5327e4840ee4e8970dd1c44895f1674e4909b6242475371312524dc4851942c47485957276484d113b13f0b34ed0b2422d24ec96a324d48ea1a97815b2d4e125a2daa288526210e488a74d425c9987728e54c6e95d28a4b427d3f14e27525242272858225252b6689370af27630a2d4ac8b11225cc9f8b92950d0dd09d2429887136d1f2fc4640b94849689d1dc439272329b95b13621609a8a2acaa395525e4b451cd144c8f94f181226b882f54754c1f4578b312e868b792949d191e425d23042a6e0852c4a8a1a2744883690b0ee2cd2110b3444655713e5f8dd33c1510a726c910f21c45887d4342a286a5a4c42a24489b28e4343b89aa3e16b544a71354cca928a0a8aba2a4be8b495a4f53521a1f4929334fc4d45490d18a29c8b03689b21a5497a25a4a89d0a894a48c9fa4221a56c4349bad22f49a89092e48c9889d4642ba14e4fc7f2be0bc378868be9b97313626a14eae854a1a17a4c92547c244bf42ce7))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.result
