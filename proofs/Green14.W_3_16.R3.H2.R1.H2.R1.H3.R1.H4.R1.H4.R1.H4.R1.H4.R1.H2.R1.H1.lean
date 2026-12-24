import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1`: the innermost unequal reflection pair
is p = 104, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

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
theorem closed103 : ClosedState 104 238 ((Nat.lor (Nat.shiftLeft 1 103) (Nat.shiftLeft 1 113)), (Nat.shiftLeft 1 134)) :=
(br 117
(br 94
(k 10 27 0x51c2c487254328b714e25e23631d1d12220c3f93916225e2c45193926d5506553c26ebd898a3a3a9610b72d4a109790a388aa92f4ac35a26c5893f0fe47450a6e55c5549c89b2a2b092a16e2149886524ea48254359212dc958a6a625c84ad2d1515845c9390a14c54515125a5b51f45c7693d12114f0579be4849c96b116574a79472be50c3e8a92828f850d2d4ac8b8ed5541da22c538a8a864a8ae895286152509475541bd212764749684d89f4cc2aa4a90a12a30c539471425d52b4f44f54509e9552554902dabaa4e4ecca9550aaa868d93325e45d2d2c25242d65793b47c47c61d2111f5d49d92f1216549693330a9e9451da5ca222fa0952aa5ad1f4b43053708d8df286968aa8ba9885f45d5342144c56b24e23ebea7a6889b81060fa0de58d2b0ce96528eb1a6e9c83396e262a88bdb0e518a945c9e9435148f8ed19646cc51111114bc15e26d1114e2a4a294d5441468fa8649c2dc8b89b93207f57c0fe4caa29584749916a8f8518b750c28c0c6a196a6489d8518af4dc1fd2b16e16ea188f94316e3b59124447c49c8bab224e22e958d66a41ad8128a22e9b86f9272564cd4308311b324a18939434ac291275cd4911f2661acb992b4f495017e2e88b0aa4889b13a124c2864aea2928896127a1e45392a23a4c89b9521c44d1551464dc4c8549962344d895a662dc50c4bd3723a8d8458a31da1c48e84592b2668882a9328f8888aa96e8b82a46397b13732c5d4a31114cd1f16e9e89b828c49a9232e889794ac65c8325e2645b91d49c4f49b92711b07d2a4a28550c31464bc358af93e47c339160d24ea5611f4449386f2364dc4bc9311f32d1d1432365bac25085551f26e15513769c1889b9961ccbf8bc9929784589b14ea189e0af555851275842aa27a7a03e88b47c6591b13c9f1274aca488f8ab8ce1329591b12b0dc4cc768ee2f65451724e2865b8658b709b46c8b89f3249509f12f2ce4ec909370b61bd551060c355ca1a560de20d1712f0934dd1b24e2dc22cc91ac29c4e84e88b26431845996122222aa8ed2a449cb72fcb90a324e45c53d2b12f2560fa505270ee45c0b93252f4dd1b04da2e5b8958c32825249e93329e07d2765182747c939066281928da6e20c4bd3d13d252be89f34515)
(br 118
(k 0 0 0x0)
(br 98
(k 9 21 0x5f4b295715911a60a8a2744e54d03b96e1461f4469575153145c01f5795342c451a2e4cd2b2e6574c146449ca6a860aba8aae97d0a2a2ec08bea56274256ab9495342752115e4ec939194bc1b49997d32c8f91b0a31434ac133464c12da28d1f14d21416f4dd2b23e1434ac671374fc5dd3913758c4bd471928d846d392dc4ac9b91f0b5234cb13949d35055c8d946a389527e5344e93324215e6b94f24e0951465f4a58cb15e29aab9292a64d52b2ba31a5353746416a32c518c09492fa324a392152d2b2665149395d4bc8f8ab88d29a11a5249d8ee15211e3b8c14bc06e9d94d1524e4469460955d4a286b0b70953052f23609d1644e47d0825b49894515625ca308f182378aa98e4985b0aba9a25e4a9470da1ac2ac7d14d13a5185191a4e48517527e8f85c8479521522ac9d0752728d8648a923e5184e96e90a2e9288f8b18a308547d250a123c1f4b195d32c938478b914614f2bc5188d32c2fc1e4970e20af53ccb0a791725ea688d91a5082bc852742fc8f0b528c670a691e17e29a548b91268d832cb51724a84395e17e2d46d02e91e53c3d93a0fa27411e9d9522bc65a4a14209322e2e8876f43784711b1b465946258284af10e1f44a8790952e425ea68bf46c5352513a24a29a5a9462ca562dc5a8a316e4684690a2da0682d48d33a0e8468b76041464685a11aae85a88d89ab985b87a29a5541dd6d2ba2e82b25a8b95354914313746c28d2b1434bc534ae96d25e2e52527446ca785352b4bccb0ac8690aa2e48d8852742e48d1890ba65a3e2861452d52f2362fc5c8979560cb5b51f09393a46cb71b4c912b35d1512f0a347c90832422ca3256978d745411e27695963455250689461bd4ac8fa4a23e9c947214106a6a3205090a254409271562c539266494aa92b28e2668c9820792568f85651f32422d1927251ccb1272dd3d)
(br 90
(k 10 24 0x244aaaaaa593327e5941229f94b4ed192a22669aa3e32412ab895149cb194708fab21b4b692f2624dcaea7224e3454d13550425e4893517e4e5291374ac095a92584951121d4988c92aa9a8d11625045092909f89d26e9a8aaa5e1355554d3365fcb88914644bc9396328e5193946c8b809aa363669597e2553f1465541dc4bd5727631c5ba9625e99a3237c2fd4729e0c7a765352b1924e4a38bf25e2152709307d49c4282753f12920c518b91129785752f13c60c6b17509d49c9f92a1469ca2e07d2fc9994324e52cbaa3e92824a9589f4649c92f0ab8e1232ae97512a8b88b92725650d7d055d2b464588b725e1260c923d3b45c55c6911721429627d25604b98af1964689b917049a329393116234450a9aa28a5847c894bc2e2aa9672b24e4a58aaa662aa9793737e12ec592a46c4c4a325607092725447aea1f43252f1672b22c4a887d29a4bd5523e37e1c2d29594c51717e26e1c255495a2e49c9891f28428a95829c32d3712549c6f1be1828bb1e04ab1e378b3a661be32d3f24e52d1f0a312f1465086911a10637c9109b9426582e86925416c508cb14e5b44a84ba5645cb10970a1196978a894632897897a6e57ab212563c9b8a59671255d413a9291e4a8a595123e5189b860946a688f9962b228cdf30e5c4b79672c216cb48ab06b2ce93a762bca994b2b24dc9a8daa3e57465a5e49823c54c6b1420d6a1a4e4cc285170954bc284a59331dc658af2dd19474474474939be11a6592b11f09ba5649d251272dd4b11646c09146c524939532a253ca19be1be468c92aa2c245d1d254a6ab223e5244a49ba32494545270af1374952b12722c49d1b15945c11949c5b93a32c2869392526a5049d91d2ae27c25d1746c465511162bd8328c46c4ec8ba6e04eab22649aa322e52b1553442ac93a862562bc8ba4a0578b71169ba3650c929962b2474a08beaaa126126359722329a8c911b26a26a8c8a91924a9251028fa5e1522329591f02e8f627c40afa1bc32a8ca6a1529b8e104a996204928c629e4dcb708f93b4ac23ca323a2dd272fd15)
(k 10 29 0x65a223ea3e9e9114f49747c2acaf47d3b14732c27a8f90a0b1a228f9164a495088a3e4e94503ea3e29c6595b2da50c8ca6a4dc1228f89d2c29988f9372c29788fa5a4ac8d9172922842aa3e85589b12e22c25c658b7464554991632bc5392a19423e4449526e30ea387d26a2dc469124f49591714246c2544ad3d22e1332548ba3e0ca0ca8f88892a0ca1224aaea12a95897a2e23e9aa324ea3a010495554328338a392e2ac58c9b17515e12a52c3e963554459652451147c6b88fa5a2343a823ea396337c9889916e23e9792d2321d49093a27c2540b2a693a8b92b2365c81312dc8545c9087d2ae50c47c8b88e96e4e927236234c90910c9274b68649354ac9d93322213a8e83249593a9382fd1147c8c864a36265251170a146ce111127e1949384b26a27447c1228fa324c47513e4948d9172563846495201860fcae8ea8c825519594254450fa232b089e8aa119594959171175848d96d2842ca5090a12f44447d1923649d350c89265942764793d29658cae93325e8891f4951d274a49551726082ae21caf0ab1f44689d1468f89e92726a4b4b934404e98123a8fa2213e9792b12745c9523632c1564a94631c1dc4dc5b4a1a4a13a50d271254f4952dc0cb0862e879159274952f245cae94d2aa27a368494951d42543694d214a902b2a1842a6a5244ad2553c9527a4844d48d9332429b80fabe8b71924b4954bc46c751210d61061523d84895624c29e508af4ac1b49925418c4d9921324f857865a7a3aa3e12a0971372fc53a9e9585b8bf2442546f93e042a3e4a8b73249d11124213a9294d23613a97895ab28b8d70352a18558b2a78a112619213a2c83613a3987d25421441018c852754b0c92442dd3d09d4bc16e4e97e25a35a4e5c89a84bd3d2549b8a3037caf4f49b93a2aaa18a70812ac638c30a3324d108f97232c5191914204b9962dc6485d24a268578c64a4478ab1be1e45192a29c63811624a9e99235c952a44e91a38515)))))
(br 111
(k 10 23 0x850b55545789b13a1024b837850c99ab24b9572965c4912d20de0e4ad28e0c78fab387713f2661855928e2dcab2b2a9a4e1dcc78c728e2744ec5594f1164b858b0612246a964bc43a3a15650c4ec5a813c8344458ac64c4177245112b250d5528e12e12ac883e87a0da2664bace15666d590ca27622c4ea961564185a4951564684a96a2c62752f4753704f0a38379621849532c60d4b10a26a184650588de2dcc195631e5a858a62968988950a881345b87a4b89d95e2749507d5951d057aaa2a8ab09623a2aa474475752ca2345949d06531d4b20c2a22a83d84d4ec558ce2862a88b0ee20c5792a2b22a2a1a8e12a2c41545d11a5c4d291d05d1947d1595942549d24425c4087b0a389d30c830a3a960de204a38b313a2bd3b13712e11aa38ab13b2cd5924e4882449db1e51c978ab474b50999212451546424424a2b28fa4e2ac20caf4b4aa943047026d1f2b4a18929069697224a24e55a82172222aa8af25a1943aa6253c47c2de47ca89670fa988979720af4eca1a5aaa82b51f1394c52715719b2b29392d5040b94949695627c51a9624a8a96a6885ad3125a4eca18871724440ce488928589512e2aa96114730d1d0cb4c4554d10ca4b406590e2b25ca5a49490aaa4ec8a8912342aa17296a3a3456902dc9112ac88712c212298893a2a2b45ca6e4440de5a8aa8b51d412a9382bcb551c545551960cb2d49ba624885a8a58488de2c44c92a1c4329862e45545791a24e4cc52c6588b30c454b915e4182c84a9222dc1e41224996a2dd950ca12230cd98a59165dc578a58934ec254b90b532d550750af13a24c518652d45c871694122444aa8f232d8503c9221c5650a5946274578b519641a3a8ca3e5e815e5652d28a469312825542ad1f05e93e1bc55851c40a66579550a18b95645649f23e6183c8c35b42bc26e5784ccaf26c7909f2ac234b94ec554a39214c5191412440baa62a397f2aa9096d2c64ec3c96a2e2939aa0911329095534c49404a9651d4b1266888b909da22338c31522d54710628652c2c49f96a276929512ca2545144454b1374b49282783b30e5453b0c1a4a9f85b5a528a22c9ea62a38989068c89b92558c44434488a922229b92504c55b32e296c593b464a994351c18b464a1a8e54d9b49c4c42c52724a9c84ec564a58671165d47506726442a222544453511109b83aa7a88a76342a59534b44194327e4cc688b55544f49295526a50cad04194510a4d5471464e456a526e8e9)
(br 105
(br 106
(k 8 16 0x2254912d4c43e89496d25a0c2aca4a3742e449490a621f4358791823755d12d0b2444439362625384da265c84596a1362d4359132a425a5496e2cd6305c8ab0acae25385594b2361ac6e95e11b5c453afe488ce14e1562bc4487d24459815e3e9225c85a9ba3a8c50ac91b2ba9b91728210a99892a5a1122bc830af4c45741748915e2623e8792440754b4418ca9085a9baaa84985c95d1822368995929c1225c87d2261ac8d95e29606d44c9089089110e134592e49b11b06b2bcb71660e244c5b4b90712bc6e9523142661814b5672e44ccc5065282555210a2aba11a908a6a6614b1363281b9729682aa96859aba90b060a73055912d24225a5c9591741dd1349452cdd1d4214222368dd25a5488d0873044888d824d2d4842e9722422cc4c96a44c2cc5c859a360b22a4598770fa6295e05b4841751b2f64c4a719d47)
(br 118
(k 9 21 0x2b22724eca5a6e8d888a2627a9585090a33a2768d91e1550f43c9212c21449908da22264b308882aa3e869444498a14ac9995212b57c939572628d9462aa2a4a093b08b8aa1fc24e45c8e955154a30be1241547d1661cc49c2652b2a5112fc25644c9391d444264792ac15520c46946152628850419464c8c703b9113149697e27a48820c7d0a33144292e1023148b8ab91a17d4909596121c4ac5903d90e3a844c8758c1ac8755d9125c21c8307a0b64394653c9d8ce2564588f12b2fc1d45955451c518469061d40eac892125c1464183d0b22e890a9e12eb1851446a565f8d212726655d4b0f6146b593b23611121c428750fa9594f12c55444c908a32c64b922508628a4a4e44c2264894255853451d6128454936012c7d21c488ab08716144c5051b11b4d49d8ab2423a94249c9c8429172ce23c4387126a4849491324e9e94e608548971225344d88985549aa265b44cc5551b10a45d6124e4b4c1087314ab862a42508564a94e426c8ba7a0629424e4a927c988428c511e5989095664822c419821424aca310a23c2f8910991cc988584690731824288f1132364c98a13244826e6098a4ac8d8810bf22e4487312252d392d42d4dd)
(br 110
(k 7 13 0x4f51d137056d3d285271534b43029b8b547449ca94e49d84ec4797e489524cc4f46295e2ac2a4599462dc2dc4297227628cb54941065b95945c45c2ccb727a1d5552cc2e9429b88905546290a25a44a6e264af0851664882e96518a988bf0c526e4744c54b27a45c999721722fc5189149511)
(br 98
(k 10 25 0xa389e95e52461c0852bc228692da31c46aaa15d5553b0af276a584695d52547042a8e4ec57abe1a32564292e928a4a6e1472624ec5d1924ac8a935284484a89790909452b23129987b2e6b58bbb064ed3d0115552c652ca28a310a4e53d5554b514c393b26a544b193926e5cc5d09a15b2c69e98718e988909352ca5b46d266a383684f8c94f525135312264aa95128e52cb993114728a31d6d14b4956f0a313151d670959371f432427d470b1a6e958a28a623cc39774f55f0a30f631a4cc25ca30f69e82aa4f98f0fca587318232436a8a2564f56d5f5110a908b2844749d850a7a519490692fc9085cd37226554a487d1130b10fa10a4c85f5cca4a7a23a34a7211327c4ccc928e226226b68b6a8e0bf20d7d0b59594f53351450499aca2722722d64ed3d5144f52116b16b5157d13b51d550aa9511415bc7d1592a299a5688811159d372765248e88d0aeace4ad6128ca789993909b304a48aa977276518b90c61e53d12b2fd1545c2aa17260a7a4acb985fd552e69caae05451115e234608a487d2ca36afa0b29ca260b385946d4ac8b8c744d112722356d125574182928c722e24c9da7a4548e9612ae9389b89da2626eaa9270735144d49f1373244d5311352aa49c4ec26c908ee24c57890a6ea38c94940960964f931214215730304694aca0aae15e4984f94b1374c51101320d98d27d372ae24a2bc4941b51c49d394d4444a08690c21c43c895885304590348af51c4d45093e10a24c60828cb12bc98a4a0854d4a08990e22c91a24a24a5944dd111f4445550da0b159413d372ae28d35126284c95f427c30227c27d554dc9288ba5615ea783ea4ebe828488afa368c945414f4ac9324e22e2e89a857a564dc4fa8e13e28e2bd572e692826a888a298d13551c9f2725cd3729e08f1dcac9112265952b09893e0ee3aa4a0a3a262e5110e24c4a792522e33831c4f9371261d4a329e578fa2720a94449f08d19d1513509ba6a9580ee5894b0ada26519450b93053551c19d18289a6a11127c518c14dc52d4f22eaa82c4af2561a4478c112b24c90a4a12927c8ba2a36ada0c895551c11aa3a76514b10c11843047115558411a9d9352ca564b4a4226a5557f02bcce95b1829a96510a49431d3b292a3a2622651caf9494e415f51d2549c8b8554c11475144d455ca290a2643896128228a908d09bb4ec9f29228e0852bc9f2be08d4853b182929394dc16216242a4a2429a85c939284c90555374d445d45272988508a9137324939174555d0908afa2238838af255452c9089a2225c84844d15e215810ac8855954f05f4aa95e2be9d85a93b3054749451c63d3b61c51c17b565474ad49060b226380f22fc5910eb48b114911e4eca313b31d2709d966b982c4990554444285f9821ac1ac5242496217e3f83196aa58264b11e410a888c10fe5bc5f8ad9626343d85b2f631c9990e0aaa9627c9328e57c5884d8f611552d3b28c1722bc770a12fc5189caf615e03d604b127c15e5555f2c2302ad98e09f2c4304a118d83042a922bc524710f23244983cac213631c498148712bc5f94212615e588aaa2206e508b528c302518970852c44d8b5305590ac94213e5f8c116a126574b91792223983c8710e62d44b95e90a6e00b234946508b309b14258a6e2765f9211372e5174751b)
(k 9 24 0xc9064a262262ac851668888f12124a4c82de2d69e95d44cb92425549894228c9c85c92115628c25c478aa86d2ac268ad94e28d130a306318e0ce5186d12622ca114e2e85ca5a6089b8639131160ee4b8932844789ea5a4945389b13e0ea24e9c9562cc578fa26611e305130b117e44d25252226908ca2b2182898fa093494a49372dc98927112091304b91464e54d11326e49d6d0c912129a214649721c232493851cbf22628c62d3b15e49c7d0da1644482bd6d2e52506517214e5888953c13e928a9058a4a4dc6096d1f41f43d060a9a2249a89aa2895955272091264648b111e3843257d4945d46c26e2fd2518213930452c9b9721cc2965ca4e122172608b14951b47427289921165242609ce0b108b29c5988f24e2fc958b91129292113928d2d2d43048e88d9728b84846843e96d4d45b92d2d444cc102fc8d96a988610b316a648bc85c9ce90889952242958710b9304304b10b94752511d45c1d4e12342362fc5b9392d49e83e91b17e0fa9588d90a21c3253d3040a3304a145c2d420c9d96b2720418fa5088f0a1134a48732d4c1236132928a914d2e5130c11134ac51838a4a2a46491727a2dc5091a38515)))))
(br 99
(br 138
(br 90
(k 10 22 0x13b26e1452e42e46927217c3e89f1352bc2bc5d1c28d846c9149c38492a3e29e18a26e5c9432b22369391d1863f9711ce1728f95a11a1d447ca111b11b28446c50a9e47d1d11f4e4708939861425c422d552720c546c3e91924c41870a3e578c909b9352b250d1b11a4744788ea3e0de5c49295726a938c3106324ad3044e418a60a3a15ea2873192384b70ad15e12c3045989f15a2b2578674ec2cc4f8f62dc1340c146caf1222f5371064942cc5788d94227c11f4ec8b91b27cad2e42764f8f62dc2448f0ad232938d60aa972a589fa76096b1a9ba368e826e5692229c474a106931429c46c8b09a3e8a1a4e3448c849c689225852507d23226e5080b622cc120c9b91947c4c8bd24a49c4ecd11ce578ba978508c90a14744f9552722b425c2095a04116cc152c9a9332865ac4cc7b049d2513c2e4c92864e53b0ed22c2b48f0bd1da4c82d96e8f8a882b4b928aa5933286244b58568f647445892a4e9785ac7b041127494384c14ec9f89b88112e30c8b45c0c322c9a94f27615a93a3e23e9791d13b2d68b88f91925e49447c8516e2b4af1c22e84b8af0b918a2f52523a11e978ab89f91e8b812260ae223a42a4e1823d820464a3e304ad0af2dc6b48414d2b448a6e49c5b92509b85545e9822929caf6b58418ce0915acaf1ce2728f92524e4fc6b0c1142344478b98e723e1988f96b13c344b71371794a4a08a0a3e39c938d65142dd190aa9822e4a891924e27d610a495a292628d10c539c3051f4e43144fc6d14f0e4c585497a27ea489ca3e39c2b5274954b0b58d69781fc314a68d114d20c61afe2fedd8534af5ac20d872b41ac4d49cafe2fea08bfa3e39c9b8c915527212c3f8c95ac325193041ac4fcaa8c3ada5a4b7afe5644fdbb13f324b586294153c73a4a16d20c2325046498916c8e88515ac382822db0ed582db3e0b6b78c3883151232a096f12c1184fc3d2823588ca6697a7609c9420a15548e982494539222b41224755513e082569272e42bc2e4933140fe608930a616c2f8690ad3145d1c309b8c524c2d8ad08c98216c3d1044758f0bd5047d0ad2320825c91f24e618938504bf9552e49713e24e1829a95e4645e8b70a923c23a3e88f15227c2b481172628d608523c5c8aa95a64a36898db)
(br 115
(k 8 23 0x1ec49c1b52f22619c19c5f41eced4bc910911844bc4bd6b11e584ab88b1c42449d08727c5ad2504888b2a2b586f2b29c97a0b61ec8112f2142451114f3a42f4c311311149caf0e9122598468712821262724095e27c2044d94144c2765ac6f25e1844d88b28422cbd093902598458b347c285173142662b48d0552662cc4288b1262445049b137285270a3051a7656869d2f54c9ea2e23e136978ad0a89374bc92a2e1421464891e1369c97a0ce5451332449c48845a3224e44ca13243795913b24e8c841aa25acbd0ca3b449c14b155270b622c3893928c750bd1da3d8aa9392a20f67690208727623d272141c42f47f028491276b8a4e14627650a3a2668c93a07523aa596b1061ec4295124c4641164ed270fe5092e08e9169395e04e48b2849d90e1ec4086f22e1f4c50ed22e24e0b6768c352ca991315106f49d3b03e941276938d60f65456b0a093a25c299171426295a608e1)
(br 112
(k 0 0 0x0)
(br 100
(k 9 18 0xc25b8a906529c0875252722608b226a493623a8e8de43a9226c8b96e27ab68898304870d24ed4113622d190872a449ca7284146174184b726c4184d94e1272dc2a87f2861dc5489b21d2508716e748d111b0428319164651b1331844881aa824392105ba2692847493a3e888429911131a2b2889af62362985b8ce27c4f022d2f24244492a3e3d850ca892124a44caf94b236318b73a4b911b0438a119d4d49fa262761d228d1b49c6f0ac91316647d274941c4a714312e20c9b01889d4ec538c110a1543f89b8d220c8ea2e1374bc9e82a93a44cd109d12e2368b93b0a61a48513a0d63f8751021cc3d8831bc2149b13d2266884e94e10a8f972568438c125e5091946c2e9251130a153ce90b92dc4f86091e08990e609462a422c9d91d0939425188f0b61eca70a792717208521d131bc3991f22e56823a328591845c853c9d1729284e94e4d91a09b1c45045551712f09b28c90a3a23a9e88d89ea3e27a45c9b49c11648a325088d849c49c9111b1ac711395149b49426c7304287f45cad119045d3d26c9788893e2846b1434cc45c45d1116e2788f8459171ac92a3607313d272e449c28421426cb72e45688f52c49c53cb95649784d8b9093a221725b8c613426d551250c15553b0a623c56a3e2924f45089e8b94cd1d21c50446cb709153c9e96b2720228d646c714940a12dc6f2e42145ec2dd1b11b1412dca324e4bca10b91c416e38a4a308509272b41524651b14c26c26cad09b1cca744cbd)
(k 10 26 0xbf84fa3e44cb90ba2365b84f9520c11bc1fc4745fd13305351b62920d28f96e06f17229d1b1368895a0ba1721115ac5ca76568c30d68b83588724e1328d84d94611d47cb70c144c088a3a2355513a6089b5c40e25ba722225488991f13b5ac4c8a9127444ad3146885b8c32424bcae95f05ba9a2dd132da14c704c146c9088d8c150c1552f05ca3688a3a08b4748994612255c29871146418b79a210e46ca19271861220f41bd8f11b0872dc88a4e6884d51b47421c6191147c44c9aa9e2369984393229e8b95a1820f4408b722663d5509d0c326c6888ea9e47c5784da269c84293e0af8fa1a499917127444ad2a42dc15544c7d11353c93899a3e10e458990ad45cc113e4684fd130a78d605691d5849c9113049993f26d7b060a76a192f14316e1ad1709b23a53c8b09da2e274a90ad27218f1f49d85b926898a90a6a264eca314b2baa192f46c60c5251f0b711b245131724f52702e95d2d64cd1b24eaf97a0d611a2663225ec2654b1468d8ad21c37a3a2421846893b2262649f22e17111d265272aa2224584593e4d84c88889f4bcb393d0c148422d1f24e0de8997222626c9992722e418a78998af0f44748f91615e38a726282969aa264ec8d8ac89ba2626a419861bc8b92715513704d8b75ec555490b76951b11b5d43056704196e9f8b08b0a3693a2624e9e92f04453b32a62c5254f26c24d7b09144c5c527113272554b747c2dc5157b24e8b97a2262261362dd550a91271bcad2f44f8af23406a8d93918624e19d4e49d9792fe2b21d47d44c9e826c44cc329ebf9170de49c9c95a6093a2261394dc93834a9213944d81286568a73441322768f913089a3650c33889a3e45d5524e5e8c12e411628d1f09f057a9a56856a3617d5553944c2d632a889594ec27c569391a28993609927c9ca8a18d11c46d4f49c47c44c36aaa45c8d97262a825084686b0ac8fa4742aa8e94230c0d65b9725e85692e15912e20c9a98616d2b4b90ad49c2745c84bd592b499a3a608174a111a5b49384b91d13b49ca30ad2e42e4474bd1424cd2f45c0a492518cc12b24bc5490e24a11a5c821c6f24a2be4ec14f1bc8d494c12d630d4b14b0af2358314109290e46aea0de21ca103d97214c5391d24e9795a36c13749cac91f2b4929460438de5688f14e0d65c81bcad30447c52d371552e45394226e4752f2f51b020cc149c5788e85248da9e0fa608370a60871348d98629d2713b4cc14e9390614e9789392e569d205189395e26d371864f4ad3452d0c108d95a2428e92e7689d933097aba1ac928c327655c1f45654d2be4cc44d6128655c0e69d87b11652d2f554495271592aa2dd1b0ce0aa2444c93e5e8146488c314e19cbd2a412f23eaa97a5c8b88ca3444bc12f5542053b44c4e89f0e9081304af15547c27e8986b24e5c97120cc513f23e49c5c89292f2f45486093a2d803da36b889924410627c53a2647d552f454837a97a2627c9398a24e27424c4e9827482451323627c4e97246829cc102851b0a149c912be50c3397a3441264189fa26628284688c1245371bc46c27d1f04f98a898c31a2244971553b519)))))
(br 141
(br 118
(k 6 11 0x2b4872325d4629352e4972e4978a924e1ac2754b2426489396a514192488c5048ae25c82454b10a53c672c61d49ca621723151d)
(br 98
(k 9 21 0x14b2bca38972be3849384e5131c24c43e8a3889a725aa8226c439592622e4578a1554a892103a8b544ca891a5f4a681d51316a56d4713a9b82bc5c8ce4c470a320fa2225c885036aba5084b91a5449c810a3ea262e4b51c24f804ca8e898608ea0c25ea824c4a494328412611e3a84987d4e51328645c7096a22649c2ba0fa578b506116a2a4b9266a38472e63846746414628455c5953926a4c55d16d1c25a85a888a8e21c51d690ca5044ba9a1523e89093516a4688897a3a8aea329b85085e86d111274b90be1a42f49b0fa384174af0bd1724682c44d9421444e87d1461945e8971524285783d972384b527d450b50b503f96a5789b0a62651314121c4cd112b43049382425692e4d88c97213e29a3a8af2d470810a498498851823e96a16a5c86089721c4da269280871fc3842ca26430a425c87a1dc264264b90c226d1113b0a34845888714944c2e51115a6082144e9723842144387722658875182a2a6e09944c60a964b822e1e4b715a49c4589904da424d41fd5925e4285185ea6688826d833041fc26c9912618c3582344d3704cd112f25753757c2ca8986113a22d4b2842764c4588a395e142a7827e4989f194c19724bc1822b56d04baca5b49c89ca9263d8307d1953744c3d85940c69b92650d210fa385172d51d)
(k 10 25 0x9a8585352225b4a124a1ec2929b8a496114e899850b91f457d31139494c9028cc92ca4bc2dcb12da4953745c4842a24293525c6489b8b145ca4a5a1c126a292a189aada9b88ba5a22e929823a470822e429252aa8e91f2263a4688928909725942724d9214ec475130908de888b292509d12e3041944f2724946f23e438ab893a3e2264953b1f4c90e90594ab90a47c3fa4a266889929a8af0444909391bd4f1864cc4c8594c145cba9350c944ca106da4e5656527632832aaa234a491f0a145c2c4590b14c48b9430fab294906a0de26e2c5175548f97215f25c8b84447b4cc5789b1862a975035aea2749c8a89462c4545553444445c9171d409b3453723e17246a6a14e1f4619333a41b45c85c9552222b268897aea49c8514e1335d4751112aa1f5650909729a888898a6643992192162688871862bd254b449c17288850c3794923e5c8ca1a2928c34b4aa93715e2ca50896a6aa095a4640a1a428baaa1824ec0fa4bc5c8b145d374749394115e52c24a49c2b458d2752cc10554b908c23575292a88c495224a554b70b74dd132be0979724c51729649d2d025a48982aa9270910245274b436c9097224e2849d8b26091307b19d471211274b57112d27d1907503d09d1412e41ad2511e1947530429ca08ce0a72bc478a10c11f4ad09707d23a494c12722b4c32321211ec9f4d4152898b70fe5143d848a925cc8f82ca93a265248f92655c5ec5ca764b44ec23ca89271529682c42c55b17248a4a4bd17053a5a24c5985b12d2e519090a5a4bca5853a2634816c5c8a711e1391f45b86b24d1311317c3ca6a6483c83ca4e15e35939064a3e15a1354e44e8322147913b4bc15e3589f2e52d09f2c42c5253447096a26251c2a464b1228e1925959b0b56bc5955b2e69380c6488b72243eada0b71865a85b8549923187f17126d55064a4e16a0588deae9221b4574b29822a42d45b16566462c5a8af484c0a8e06f51d331474a5190b715d1522ba4fa322322382a547122ab94f14749c23c5796a4681984f8c911d1f0aa9921f4b98b1186192a0a2e19217249c61a86172aa93123e3a5370938c32665d4a11d204d8762c40ed21052988d0a7629c2244d87d494494939868b8938c321c5789794924213132432a22494b9055465147514c32921d29992515e2e4ae8aaa621524c4b512507925e2bca396a195274652d0d2a26292ae88993160444c514292aa95b57460d851135953728450c494b74e428aa78b2a6e30d4b09baaa5142dc852a29682345b91211e3e8a709114952c1855518650846a5a5a92709096e5242856d2a249d691470c3b069b850a4e10ac6842a662aaa8a221924dd5f474bd)))
(br 147
(k 10 25 0x4f424a2dcc925e12e60a322864951111952caf92d09ca229b8495193a41a247497024432a6e4f4d10b94944192f2861d48e89b92530436c9d9d21394dd1f4b4344534750d159405d08128d1722647c9b03e87b1b64d90a0b71361ec9d2e445cc149410a8985ca3e9a82148fa4a4388ba3a6495a09ea3a8b9732be52ca091f26a1222e45784946886886f2440c48729e2bc8e95a15a5390a1923a8428c10f28f87d26a22ca2a5a091514968c14648991a125272574a694566c24a4c44789c93d2852d096a7a08b4f444c4292d26d7509112f089ae66089da5a4d88b12156d2532517028a488a92c69287d061304a89924a54b2be1425153702e28f91327445d2d06530428c8b49450a2209cad24951723e57ca59374742246181824848328692a2e284494478a111145d2d05ba2ec681e51717221c6515729a284244792c250d6509d09ea4a1e4b08cda864bd1747427571048851a4a16c20c5757326d1710e1468e8552ca6481362422e88951cb883054b27e64a4a1450f2a58d60c94955b2f61214956544c3248ea3e8c97a09a842a7250c5c942544a29214dc4dc54c6889e8999414e49a94223c2a52f26cc5856851d1128a50a9656d131472722b517051ca122e9e9352340898bd1724e9175142845791f304831475c454a32089a425d4b49410a3a262ba8b94f2e2a29061d41ccc110a2a4b184d95a4e525047c58aba45c1ec9922230650a3226e9294f0308a10a13044cd1f11f445190aea32b4847cb0aba654a292529ea593a12e429392428e98a26e4e48f92d0b115aab9611b61ec1b652d354bc2968993931452d210c11062729a92f242584ab92d514a18179286a38b9304baa5a8c82452f0f230c909432268b809151d1f2e24bc57a325e817a17a60a2611e499431724bcaba9617a9087b1164ec2c52d096858d2d4bc8985ea82488429728b86481063244b292a5a261924ec458b6172b892d46404b2f54b16345c9d9862262dcaf01ad4b44d1f1b6928b4824c2da5e05b9822454b04891e58a3e16252c9d92f50c2e4990b14951924236d1d2d44941ec3c88f25e28c4652d2868889299256ced0c591e136928ad09b01711e304a1b3651851af614623c324ad16c2742744d8ad2ea928a5aa20b92452908f3044942d96a13623d3944c51cb898b15a296a88b522e4b4bd9392864746b0518ad17458c810598a311e9797b24cc793d1ec1462b6968b516264a760e918228d4b09120c3d9431364749c93b4843b409118264aa618299874b1a4589693b5c4182648761621823148b0e913318c2591e4597a4fc968b916625c1d89315e5ed470c928e2d8b88598af2f6a38d62763a51d04e9d22cc4b85e9822e47b05e9460c111d2f1da51c9291356c1922bca292d242519368c899829a260c952d252868f858d8b1464941923158b0a22bc5989330645822c60b164cd7303191624c5c8af15a15822c598e90252c422cc962c568960ec26c5b0d61163a57b22628211666c22c9353c23c45a661821d8588ad242275250509822447482898a2c4610b926e4954303b0a276a961d22c64d89998222c7b444e7)
(k 10 23 0x23e4ec55d5911f4d49792511f18b4bce70b73b4a2a3204584ecbd10a5543493664860a6a17213d53ca13151f28a0b11862744d8b30c32e51f11f5f42756d0b9266ae9ce1ce7692d05e8e7132b695d1da5543145ca6a514968af4bd111c2474464464bd05cac66288ca6605a8de5c91d50c1922b460a3a2dcb799f0a2b0e30e8e97230c5fd4f0c5097a6e8e92518639c51ac62c650c738979430e61ceb1b0e0e75fd6f62c12d23a9b8c366c738a18c912539d8727ed582f5430c94f4629193169993617225a4745e8cd91a4d862d63266738f61262da2841bd435544d93d06054328a509650b74953709b95a3049e92513127a2e4bd0c12852d0b914525a11e9297a8c85e8b90a105ba6250c13d870ba20c4f4a32f49b0912d4c907b1612864649b0c12d4c556c11449455d2d2f4284b509f15a628a19110b69552ae5aa4a2da9e85699227a49413642aaa5e818b47c4c98150d255a44c42b48316e4cd2d2e428c22d551062222223d841982b183892d11a488aa89f1ace75ac46428449425a9295a4dca29920c92b4a2a8210a1e49712525a544c10970a1504c50c50893251926c494b50bd23261850d3719254451cc527a5a51d0568b598215a4e93d4dc5e91d2a224a9f84299215a968628c1464b90830c117a4749113e73a763851713514739c6488d1525d439d510e754c1823142aa5e8b915e9291d2de59c8bb0e10a1cc2826252523ac3892a329f8b629a16a9a93d1253242d5411252f40cea794756cdd85549b9175ace1b561412d43255b0b6ad6aa89ea6e4759b13f62c73ac64cc29e4dc4689709aad64dcb506f26e6491937662c9fade1512d42a4c9064a4a3a51961c1824958712c998561ce4d46282d449462a3245ca7b0e2d8738964cc3b04796a26439d2514f30c11e508e71fc1fc4ca6e3244dd190b519c8311a6ec30da70b55fc1f8338de2a42645a8bd07e11a39caf0671322e4648bd69c61926152398bf92e0e64786493713239ca30ac08d3a46f0711424983795a152448770e71fc24c5a90611d3a4548c210a4382853517a0fc3f9511526186085513a4b8608ad07315a2a89d0e721c3086923c6306297a14f2f42dca08a33146f09a9824fc3f9512822f4419864944946186098a8c8b583fa4a51424c508e723e6085791f0a1314b72d46b0494c905b93f63c5087926e8c9512f49a84e5813142f4b513718a4644e5471d216a9289299227aa7aca1324cc92941062a8223a15a929925ad4f44418650a3e0509823a48f1352c4284b916a11e629ce25a9626a0914951926e137284a098a1928e823cbd13e2e48c8c539c2a2b58670933042a4628c923239c8f2d40fc0fd1d0832b45a8c50418c12a247ca7a9624a6488fa8239c494628628ad2a220c9709296a579ab61d6b0732fe998509190832d47384b13e33820d1911f39c6484c8c528426489073119245171172b4a30ec39cc311916b0e915e3053711e2fecd89713770c5a4a35bca085a8e924a0c1494ad23a2a2464bd0b50a8906b591e18227e51d250a1444c511d15e23839c628af49430946a58d612e13a738629460a30a3464a78e629e5c9920a11921929eb0e465410a8946146b08e916a9b81724987f05c96a418875fc4b8bd14639c4d4c907f18a8c87493911c3247394f10e1825a87f23d4b16d3b05e9392aa5088d1724d40bd171554454942dd1d13d5444946105ead653892a6a6489998a0c52f49c93514d12e5684ea4aa08325250b7315190c324a7393636d13))))
(br 96
(br 138
(br 141
(br 90
(k 10 23 0x11910a03991e4a83589fa5661c9752c126a588b2323c8a589325214e3cac60498a15645ba92204459252325f822c9512e15f2548f97914eac9924bc6d8254a791714ea18b726e5c4b69270378c38bd22ec583b8f64a8acae211c254b75241fc4dc6315949c58c1bcbf15552d432844680ba3f86324c97831ab20f64a8db2b414b12ca1049ac2628b68b703a6ac658ce8c613732ca12e623424cb998a4ec6daaa2aa4a52d12b12f18c18d371b6568fa8e81dc9305fa929388c8939195348f8ed11a126234ad25c29a3249723c1fc1261dc9f95f524238c65b81fc970974649b88d08d2b45b06324e5382c88f92e5e53f3148c88d13b204c78c7a562845e895a4e36c1fc6313511a14b4fc95a3257c9786323e3b83194e0a78965e96e3e85385f89515a0cb2548d11929c6d8538c62924948c8ee0bdaee4bcb5a721262929ba3a6285e23e5b847c9524a3148c92f14607f5ec254c519263c8ca6e126318a70912dc6db3611e0c653829d1918a238a496e258164c917a9383b8db58c7344c53c53cb709f8aca56a7a9625a4647914636c4652f14b25e284a4897a8a3b825463d4b14636c3b92f4ad1d04b94b65c18c49a9e898555131132329a94e11a3148993b47c47c4fcb18318a592aa687922636c18d354ac15a3454b14b47d710a5a4a28462afa16d5e46291f14e285192e62968e94149c18a2551d0b8a3a1e8aa8a124a4645b8932444bc8e8a2b069c84bd4d2c652c9a8508b5922315451834752b04a8d118a978590a6a56938a32722da584af9352928e88eb0618a9db220b212a8e85b94246423a508ea8985344d51d52c9d89a85d2be0c6b588127663d130731269795a36d372bc24c5684988c88d0c62649a89d8de3b49752c1323b89706f2568e8ad2bc256164408731161d48ea96938ac8275592444093509609d23a1ec9722e2c895a5e12b4bc4ac1bd175649303784b8fe4d4ab89324eac88126e0fe21439a965692a04647715e16c9304e11c0e4814dc15a9a85553f15a4988f8ee3b44092b25c14d4ac9349d1306329c2644688fabe4b428252c9692620445c93ab2b188b88e0fa4b446aaa2b21d4af8391322344dc6f13749d1d11325650c8f88d27e9a83a8650d61ec4b88d10212e3985b05911c5395a0ea4ad192fc6d9722aa45c96937047a5a4dd2709b8a8aaa09d25d590de2ae2592a1d444c7915724e568fe0ee2ae11e93849c5704e8b24b8a1aae3183f8ee4a8a48c79491fd1352c24e8991711c1e426e899350bd0a492a93ab247c3ca561551968987d1723aa32618e1)
(br 100
(k 8 20 0x48a9661c495170a756406f47c9f917232acaf64bc21ce90bf17a11f14e31a5a2741bc7b11607122cbd2442f8ac8bd1cc9503d9222dc5e8730ea2a44688209d2445e8aa1a408b2846514118f53c9524a08b17a29d4906349447aae12a748db21c24a26c748fe45c5395a0b719d21c3c92f2f4ae82551924a28629e5090e4bc9d1d2a284793f2b217a2b4a712526c2f48b04385e8a12442b46952423d25116a085388b24a514494bd12236d5d0730915251728d27025c2545954b2f6564a1136a79435242f55d17b2b42dcac94e4cc29e568245871464a91713726c185335551d13b0af90e47c938a627e4d8399270569361372f4954fc4fc9d09305b2f4658c62842aa9b8a127628c9390e4aca70e914b2f43a45e8b64742854f0bd23442925039abe25cc4935232998c209d17a228a124513)
(k 10 23 0x9992a8e855495292494499170ca3a8e911e0e92bd2709b8a34742523e843aaa10e8f95e45cad1f4318db06f2f449d2522e3a4328450ee22c5b8ed2444e84bcad10e24e4582aa4395e24c9385322eab8439222dc7689d2e44942e23e95a21c4a8e926c70a5a46812b0c8a3a504b5a265c8af2722c852caf1d40b924a4a8b752c538d111a4884ac7d127226222a792523a3454b15f23a29caa8c5292bd9332b409a8fa568812568989104d98ac18568cb494689451131964a86289912a52d1d28d3718f1a24ac55c1a29b9224a85ba3e23a2d84d8c1a3a344a31da1864e9334b430224a554578a315229e5caf25548fa564e49511a968928b914f10e5548fa5645c9d95a4744e45c9632aaa085c9da315590a73a424a50d37116264db25c0af8ad5e4b5a22a79392923a42e51f0a48a4adaa7852c48a9258d2727229e45d55136048a4ea486048724e2564aaf24e42e55547c2922dd2b27216eaa95e14e0c6939d2ac853caf9171d24d52b2668e88b91f28c9d8a596315753c9da8614f47d2f057a7223e3b55511f272a589d8a4a4e5181fd4f4bc4d4af8b7051aee2f453895076aee2593912617a5baaa49c49d4918a8988f83e816ced12e24d5544c578a798655c44ca4a4e45c50c938ed1864895aa088b94524e474498b7056895a9e5785909b49c57453c568fe8e84a9720b661a960c352c22c30d4b524bc96d10a3b45b42f4a32b449c9509392a2dcb913b344910c327629a4ed5513b0dc30ca78c62aa28c9c8a70c6122619334745e5810a79552ba30d4b2f660499b222aa53c9521c15e1d42c85b136a784aa722ae568c6945474474a314f4ed2f053a5657426d3f09517a0b62f51d0629262829a8b209328c21cc32b57b1351524e4aaa8a0fa2ba9a85e9320e47f09314e30c910afa9a315330a315517a4896e89a6e50814e06b174b287306e578958ee25665830d2b1722dcaaa3e4b8535134dc5e92a4bc2d83983a8aa91f244bd05b922b692d0bd2da9d86192b49c2e95d1c23c81753f17a06f4fc6594d1572f491025ca59869f8af9135e499a560370c32445e8b715e4ec5192a8f8a5852d4d26689a6e02bda330d2b2825742396549ca102e55926e49c2e5354ac3a42563aa260874ac5925c9793a09713a3a84592216e2549b03992a1d44891319657895a4e3848d0578cb4acbe8579421e4ae88d3151913712212b12626845824d63244a2b022569f82888d0ea399723a48c8bc845c932848f87d2c24948c8c192522e95a4e1492848e9460114731dc539224ac2c91d14228c8ca260732444989593916e244a309103e88b244a11269385085094626416eaa8fa8e8524a155c1523a85923a2443997222e2560b232c12c8b53c3d85091d24e2742a5171d4b90a11962049107d1749c88e8e62761225082e49932d131fc2840fe5083911d252388a92224581744e8b71fc2e55714e498730911dc2849721c9502aa498a5a4e4b453d372e4658a11fc4785494e1723e836d2721c53c45c3ea4e172548db25c1524b88714e2d814c970b949c29c730fa26e2d8871b69d8ac91124a5182c82aa8b88767c7f12728c2455d1b629d1d047c970594d4498811f49292710e2f61464953f10e29c6d8a6245132b411728d1d02c82d8812b47d10e4ac50a2622e21c93911514ab98a384bf)))
(br 147
(br 57
(k 9 21 0x1f4e92c2444ab8f622257c73a6650c1ec913a620d7b0e716a494b991f1a91ce488578409ce15eb391f27e8c95f26e9d82d4911722bc8b13b1ac04aa86a0913324af8c505397a4b49d8af23e8c93726c1d21f443864a2647c6192a2445f87391e116358d117215e4189b52c50c14126620da945c899922d4a595f26e56848853a5a24a5a8d118a25a52c24d3711f2265f84d9da12d52c99a225685e8a5946264578751061268993b39c4ecb388f08f2b411e9d89d9368b8e93257102e4b512e3b44a8bd2443c85a91a4991f2922fc8b9572661ec50d7b11f17e9d95a16a12166c61a965ec9d9062262fd7d13613d28647d7b27652c11a519a170c47cbf0bf0bf52c3d89b1fc20c3d93b55d2d14b2ae4b45ed1f17eaf857cad15720c9d9134dc44c495432da4f47499209622e5185f8f62f45a9ceb18534a193327a2be5f8a18bf2ea5348888f1462769b8b752d1f11f0952d45e863234be8234459d24ed2d15d13729a5a8bf0b5274888bd08b2bc9d9ce32439c9ea2e8e8db)
(br 81
(k 9 22 0x2b4388bd0ad39c7687491a2324a84457323e534b08951d24649b18a1111924d94d1d23148987e08ea3e969110d207e9b9192262fc738fa1ce2824884893229c8b92617a25c29cc912622c688c52324381a4ad12a24c5e8af1412c64ec2a9ce1225f9190e71361ce4899223e8e8968494ad17a2551f04aa3e2f44ea6e474494bf0550ca5c4e709292d15a8f8950e74cc5399225a4ad1901411e928d12c2284a18e745d650284bd13a2ac688a95c42f48d1da31412c8f9252f64dc0651646f1062343e8ed2ac23e34454ae235829c8baf63d8af14b2224d9432b41f48f94d2864dca483e83e89e494908a712545c284d109292276b221563b45689b1a245ca4b4e1ce998a1244538ed0be8f8e712617c4695a1a23e8568d644c548bd0a6a821bc548a08e713c8b8f621c2ba9b8a728245c9b5ed630a492514e47c688ed4b447d190a144c44c8b97e09924c929114dc2f4af4ac164998e722e8e815a494874ac5e89991314e494525173164d8ab3246d88e226057a6e3e89d17a1424caba12e99899899a268c84e88ca666485087d29a968969da116116648991da2b44cd1d0d61329d9ce0a117e32497a261534ac97a3222c9d92d29c4f4738c52c250c26cc945c22c2545e89d4b4d117420c52d2b05e92b1f52525e55cb882968f91326e505631192c222699889a4a4b52b11f55c9784ed1f2564bca0ae239caf0a7142194b88ea149256495630a592b1a23e89595e89857aae4bc31e57ae217c6d95a50c0e74dd612926246d92b2864bc8ba3a324b5)
(br 51
(k 9 20 0x488b895a08f5c4b517217929ec196147cb50b554c524534b544c9a83ca229582868f8ed29e9f9290f218f2d51358c0c1a865a85cac24451f47443844cab2f2618898ed0b914204f274ab0ab49426655c3c956484bd868a7a4193b296b18c7a3e17a3b41bcb523e52c750292279562f68993358c58d3b11f52cad50412b22658ca1122a591d2760508b752c8892221c9284ed4b2ae5dd9122623a5c89db0e296b996347cbf045a3e23e9d8488f645c52d1315636cc901197e23e0625c85d08753d5723a156618af14f03e9d24e92509545c2551f08b9421bc8f97a23e1428b8d11862e4538ab2142748f91a25e7688f81bab227a4951712924c888db2b49111f02349147ca18b191d2e461a925b49293b22e4bc4acd11b65aa5a23e0912543244cc9547ca10998a7255131132e4284c309509147c898fa0ba5784b447d4d2764952b1925a82452b0fa5e824d1312b2bcc546408f22c284bf1262bc558c513315656a9613d484ab93358c0c6568c91061d8458f60792ac4588f1921565f86496a2f444cad5ec4fc2845a91614c16aa592620c5588f8f65251d04bd1d24c259111da2048988e956358c796d52cc89752664f4bd94f2c60baabafa5242c62854b4441dab69491536ec52dad1534845f5915944ccb2a322ea968a592d16a8e89ea2e958558c94ece7)
(br 87
(k 8 18 0x912b41328c93347c9b89dab25f4888b7232488358fe23e9088f91a514a10832f44ac5098a14f2424a93328a2b447d572324b8ab09b8aba32232b08b0895aaea584a95764c9da3e11f52d251b64bcb509eac6a089593717a484488ad2e258ca094b06896a06b4aca10d12ac2565aa3211920ca09373144ac2d46b0f2234b889b2f4b70b3ac64652f44c07d27a4b45eaae64c928b54ac266a58de11155c3187d03eafa6843f34e64d8b0830ac2eac98b52ae12a888a62564984095612211641845a3a4fc358ad4bce7)
(br 75
(k 10 25 0x7f09991925a4d87f0aa0fc29839d331da43b7612a0de4d96e0b715a998e92223e84c93322ea184dcb751421ca592b1b63b55711f0834649698629618618643aae04732444d371564647394b4cc55c73a42d38ab85f49515a3d88d11e3b46d8991562dc9102f0430ed52d5718626c458ab8aba9607f55cb38832be0ad2d4ac39cc591312b2ac5311725a39d6309b15621cc9026ad39670fe9695f26e4852b11f324b993322622e2ae73ac63d84082849691f2444849b1412fa4b4649064a88d0a1274b714b26609147cb74742da648a9a5a58d4353c16e50c8893b52c6491908f39c0ca39ca10362e45588f16e4944683d94311e39cad12d1cea78ed0a081592d53d1f276505ab14f52c7392a0c7a965b8ab14e0d88d08ba563446d95a08663cbe88119236c5b88d0c476b624896311614f18a5c88d0ea1a25697119223e39c6890e0ad53c1b09692a6185b8a71742e44ad4f12521c6884a9863f87683587b18a188ab0360eaa787693512656873b461568b82e52b29e1d4538ab22c116439921b85f45392a2dc558ad11a3b4911b6ab845c911da238749370c9136a593b11350432495a3212b2225094b2767384ad132ac45c6488fa564645588e998488568a150426cc90ed5f45f88fa324dc9a91d14322e9d85592b27673a42c881c42545ca6612a428164912b423c8ca422661ec358ab09522d5747c3f94503fa562fd17050a962743e8ad39c55c1ecad11e76810627e3d86b25454a3e474255172dd6508f08f23211e1fa563243259b23a24c9d96314f11e7382925cc7b44c4751f1260f673ac201064aa9a89942474648691264b44b51713347c4686493a5b87384ccb747c2fc531352825247b141484a288e94125aa782828f96e9ba220914b44b4c3296302998e73a414b25a4892147c47c95899464539411862c28ba8613a0628b23b4b912a1d52b03449d02d254b914e4188d0a71a2568db0d122e2097119203493a5c8950a5972569190ea5c464aca0aa2e84a4568e91a25c97107b1746d8fa22e618648361925744c92b29e18c948509ce30c6890e256132358568b71ce2647b1171a22dc8f8812ac4685c9da3246d922abaf60c62acb09710d63248e87384951f08fa56a68c91cedd8a995f1ce4944ad61266898284912dc7b04086b1162349a9212965c89597e1d4b88569491a24942dca58934ac3d835ac64cc39c9b9194841ecbf244244c955c0d6134648ed15a09a324378ac95a1f440a9a488a4a3a4783f8ab88f48452d1330c23e4649104aa964dd1d0ea09347cad16330c64a8636cb5)
(k 10 24 0x1930ad2ac2ac64c1725f956d3b3e25690855a9617aa2839d2b1569985e8ad30c2fc1ce9095670d631a708345c9b1431671b12cee1a5628230d6307b4cc50c8989d26c39c76a96345911b60f624cd388bb2612630e4dc7b1862ad8f0ab22ea183d8bf11e73af61572ca4454b1415ecbe9932662ac5f88310e22e3d8c3296a089b05fa82908bdb0e5f499ac62ae2dcb18c54dc8e844c44d4b2ac4789b97e26ebea561170de4dd2b0bf12c41895ac630c4ac6b09596ecd8a19362ac23a9596352d2d02dca163c55abe0ad26c55992a784b54f12d0e912d2fc5596128644cc5a9ec98a7abe2aeb1889a6626612158d4f5041134acb191d53d4b1173248c8479ce14258c3b4bf1ce172908444e716e4b57123a464648db5942b4768c531644ca09191ce0479a210e768e7232959431b6c983e9131433b4618d152c45c688ab9da31473ac61422ac5b93b11726c408a91d299b2212112b44d3717e17abe8558e91172fd2d11357c17e8991723424c50d630d1245410bd464648478c91da73af618845c738ed13a5f8b70b72645e8c31362e850cad08f32452d2b10636c2767397e0912f4348e712658d1312f47409da2e3d8532be4dca588358c5091d0934ac3597212f244479590e748424a1ad632425c83d8e744c1229092f5c48e8c91b65584a847a266188b84947d2c28996e5a84bc998e71d24e8a70bf3b43b5b11573143524749d172142738ed4841224747493a11d4b49b97229c2e4ed17a14e08d2452d06c284628bd26eaf85c8d15043c86188f14e2fc830748622f4409921372845c8c3132036548a74644840d8d10d230c2e4ed0b9314ab0bd0312fce75ec3244ad171da39c0ac738bf12b2a46491909d1da47429c871521da5c8e21924d80a2c22e46892523239c5c4a18b907147c8e8ed2fc274c91b618aca2ae1734b5632e2122a093715611f574284e932420cc50bf22e8e85c88fa3a1f88b84aa3e5e8244bf1112ace711f0c539c468bf1362a46b0871ce324810811ce958274a126e2f4c353c29c4ac4cc9b09b1bc3e9452ae28621c3d85724415c3f11f13620c4f08729ca1012ca118aa28910489424746293a1243f97e0bf4ac6495214f32e5088ca6e3b4c31744946884dc73a422fc2994b0f6b196111750c22e5f85fa324dc3c84a986484738478e752d2b0b92861f473a5e11a2fa7384aa5e45d1d04692a648db2d48b))))))
(br 87
(k 10 23 0x4b42dc4ec0a92553f4ac3aa5a50870a320fa55856896a9e264928ab282468a58a32b24846d8772ce4fcb514f1c24ac54c7092f13b15a959452aaab99314b1c24bd6f12b1c29f88d23a58d3712d0a72b45594116a4dc97a6616e2723389f89da821022fe2feaa8629969f92e26a3b8568b6aaa9785053f57c538468a7855a7e36d552dc59c5b85ba82998468b398a5b56f2d425c5b8a30628b71975e4aa8bfb0e53d3f01f4b74fd5f0b0a9e534b5ace5a85a8ee21d4b09596e09aa9eb598724232c1969fab24ec4d5335042dc5d2de32e16ab38c505ab1e5b8a0abe21d4b14114b2dcab284126569790d62dc2a4a28b71223e828c584b71746589b1451062de8e85b8ad1f5350b723a20c5684aac24cc8516b16e9c94205d4d41c93b16e978535a513514c1fd1d0911b6344b708ea6a0a21f4b72840c69a8812aa1fcad2d42e42dc9512228c2a851ae62042d49704b8fa2d4ad23426a5c8d12ac1463e818da51020722c8a12d42d4ad15f4cc6898a9b8658336b3ade4dc5b8aab0e9794b0831331414bcb518a4dc31e57c9796a9585389596e4f5254fd1944c53c14b1ac951322444dcd10930631224a8591fc4ad670ee29c2d427e9594e52c4cc5ac934dc2669596e8c82dd192351325a5e8a69861b9252424e45582da9e5049b8e10c529e1c2564384a7a56167535392ba14256a424754b0ab95506e1f48e92a2b45582da5acf82dc952a24640e22dc9555c558e111a4884dc912ae5e85c94f1672d653c8e8c185ca9e4749798a0d1b06a6ab22ce8c857d592daaba9629e9a8e1113097a96a78afa3a5b96a25609153c6191352c11a8e8a5a9e4d4b51c24659313b23a2262785aa56226c992d116464a305b4258e123a53caface55c21d59167196db8ab95968c2acaba22a5b0e09520c9c870a7a12a5ad2b13d214384a9aae2765191d0a125a56816e9692a544559191c2234910832f431411c474b72d64ecb3a966cc5045b8c554412b2dc9d8475342dd252c229e4748992b05b4ecc5139544abaaa146969350cb23a9b8b5a32384b54fc1212ac5087d122a5812a1d49a92e5544291d4f43e88d1565745184a8c32853715704986731455d5f534ae8234810a7a565b88b5b44bc9daa210213f44c8e96e2a6b384bb0e5ad4b0c525eb989d8b913b31424d1d4dc20d351c25a8ae8ac86292e55c2553726a5a8a11525683597a2b254459cb538621c54826c959224742d96e2b25e4a9aae2ba519371863852d58c4d42964aa9e29e568c323a14915f2e4568c52345b96a2265649689f95aa0846b122be5ad370a09372966289bb125582e49daaa4ad191c299a3e0c313295844c7f14ea88ab11613329a4fd2b46416a498ab0de2044598a384e7)
(br 112
(k 0 0 0x0)
(br 81
(k 10 23 0x29647ca588733eaa95727e978a58408439168f9674cc9281baa61960ad5554b0f62acbd8fe2c623ea58c69394cc3f96d1c4a48a29490e68b93d26e4ec554a591f12202da829f8a71da484b79572c258c712920fe9baa213b3526dccd98d27e4bcaaa668c88f82222044692e59ca1a2e54c978a191f1324bca14dc6d896a6624a9f857d1f2662864dcbd96f27a4945ed3345cc904393f1328fa3233e4dc47c5688fa6e4b9332ee4bd4b26c95860c58cbf27a1960274595f4a126c2c62c9264ed3709bac64f52b2921424f4388952926489b85093327aa19228b89ba5a57c4394b1170a496145c9e89f9329b88894316e13632c9597b45d55137050a2eaa96a13757425d77256af84c88b16e2554b09b2be1362c89b98a4445b82dc9fa6e4b4648a10962649504da2e459354cd1f0aaaa273a3a01f56b23a244cb292a9ac616b58d3931e08eaa65e5610ad6249998f1635fc4d45d0ea4d4649962f42443a961192ce84d891524c7ad6bd94d4dc16a3254d2724849295926a2fca9ade4641560fea6a6e54ca4abe0a98fa0fab5a6e1422d53302854d2a29babe1354dd6f1924652b13715f1569993924a464e71674ec16a32c9b8c91ce0ce55a666dca989a93724a4e4130b58b54dc4f1354ec4ed9f14164d1f04713b06112a2d4cb32e5fc1d4a1068a6e3483b47d1368f88fabe4b81a24b9424948c84e9924cc870cb92e5fcd395f31e2f44d5372dc59c47c6526a69caf8b396ecf852450863cb58b26588c97a4e5371492dcaf8fe1da16e1a42dca127632c7d1671cc47c8719c4dcc78cb10e2ce9d95309b92e63c9596710e68d970ce69cafade09b89125c43aa60b512e12e474994dc4dc1f0ec4dd2b0362d6999b733e26eb78672bebb83b47f2664dce752c16a2e6a095f19b4dc559190ceb38465671921d8559192a27382d51f16732c20ce754c2c673b3e2820558ceb388714e998e764c57cb39374ad2f02d84986497a3982396a0e66594e284164bf0aa2aca58234730494734ec2e953156658811da0752d4409261368f8a125c52c2049b0731da4b8a1156348204ad26a1263a963192474958b7afe2829ca6e1a22b24d85649b2324745a9371525e8ab2565b8928d11252f4568ed24452c2fc65b2e29c498164b512552cc7aaa2f44942ac5095a314688538ed5554111d093106be868a6a2049ca6e0a15045f91f17755467065933504a58ae8b51a23b49c876a824cc9717a1da4cc344cb17a47c470b529d6713728247c47cab17e1bf47d4b12b24caf96e17a52c2f53b4647d4fd13)
(br 75
(k 10 21 0x15904ad2d25415aa79452fd1710e57c03757cb5ab25545654147c8c937054a322d4a08850b51528b88c9172424e88fa6e6188f8b523230ca29371112aa4b450cc30951862ac56ac62aaa2a2e3b4910ac93d45c6287310e53c9091939c2fc95855492a2e968c915139c438db0ad484949352be4649ba760e70c94745b8a9286198889574ed3d0bd9434f4c317209d4b49594307f25a5a88e99219d474bba6e39c9509b5ed2d16e5240f2acb12314a18ab04daaa648e767c2861375ec9b2541188e89b1749589e8bfaf69dace155474a195913b4f473a428b8870958b3a5a4dcb912d47459ce70e730c26c15a4b5591594ecb914d2863251d0c323ad68564b9096ab29aad61531869691d5d430c4891e39c95137142464136aca762a45b8ab0a930c790959722448c88c9860c51165088e92a2349b0c52322344d89d2723b845cc926e4b4a795a12a4084dc952dc2b4ab0c917254a7a18639c2e46189b5548c8c926e90a3e05baf69b93514d32c648ab2921562f63d8cb055a8226464856a6a5356b47c13719250abea7861d4f2be9d91905d29a1fc8c8282508f6768ab19232ce744c39c649d29982e42dc872c649453d371869589b23a4ec2dc4746483a96326a16a4ccad23a4ac649961352d69d8562d60b5174cb584186498a14e40b25ac999963249aa922725ba6e0cb04c9961d8632e6b585683eaaa5849e850a9207318cc54e4928a4a56a78a7abe18a2664ac3face57c5aced19273a2612565c95848b6e16e534489531da2651318f2a66dc9b8b626e15666d8716e8e84a8b5ace4ac4593353c196cc87711e0a91228891929ab388cb2e17244d6b04a9229ba7625646426c9130c23c4cca139c276628269720c5265130a930c254752ba05b4e45492b16e0d2648b59724e8898c523423c5c95a3b52104898653c43aae2262b25c94129e282a893b16147444c47abe132a1889862d131f45c92b06f474c513b4640e4c316e5aa3ea58ac8ad0ce484418c31221cc4d8a7a6647426eb18ab0aa1062ad190968732962fc8cab25c86d52d12b2fc64a9e03588d232ac88317e1ccb929e5a82e45b8390aa284389192544c88d11911a5a8ed2441f4b918a564c52549a8b72fe4e4b509526c4c85b143122ae8c30e94cd1d47c4cd450c516a18a9595f0ad5448c9ce0558a124414d474c50725a9250929362b45fcb94851f1554cc314e70a0aaa2747393346429e8fa5636caba7626e23a25a9d94326e3c839d3d30c47ca193d0a1aaa8e8e70c34dc9513708f96a4ed550ad504b9145159186aa8bda823249d91d1ce9083d8cb08d47447c8eb164ecbf45c26add9332761cf26a192929591b661d3b23c49493016d870d65a89b2823242965ed3b266aa8322a6a768c8a0ace0a12c23da6ebf9a716e1394ec508c30730a16ac8c92213716c7f0a12beb1859d3b0b52764643f942c689593b51415a3b41da95a9a324a13124ec4dd392824647491d5ec15f4ad4d2fe4ed336042aaa695f2764749994126e4944d84dcaa967534a093b2721da928ddac6122464474349252d44d87369c998f629a4dc649192965048e95f2dc4ec6d9591da47416cbd9330e61a44ed67534b091e16a24cc35244cc2fe5a8b658c398bf0b528258474af61535ed3709b32468cc388f13959c9b8b752d1f0d11412545055523212a4688511d4dc24a4a992095099464a8a9a23a9a9391a2494b50a911d1612322c96a4984d84aaa22723a53507b46468afa23a2b49c8b90932a49298a36ccb44d3f)
(k 9 19 0x2ae97aee30c2325549c8ab95261a3eac82b8ab10e16a61a9e23e9b8488ab93725e53d2b51425e5a8bd1562a28f85b4a692b47cc539c4dc4393610e39c4dcb51864acaf96f0fe5dd1d09587730c2ac4da2e0ce2563b85084da424bc5ecbf45c9d9720b522e5f93718620c959ce27650c6598b1b652c95a3a17a0ad4d426ab197b24ccb10212a2ac658bd0a5a329593926e4bc9daaa0ab24cafa4a5a82d4bd2842f49595f3164ed811dc2a257c8c8ed1dd4904ac8f1564bc1dd815dc25652c7729edb855b2e18b1dc3d92f61c26e2acb51362fc6299613a3388e17a2ee508ae29e2444ac58c57d7b604a111914b1225a97a17e3996e17f0ab13697855a9a9d8af96e4dc4ec675372965e8338a6b064bc9d94b32c16a8ea92b3a2605dcbf15615c4aca70e65cab226c1555657747c2d53705051f2965c8a753c48425eaa9494745cc8e92f58c505590b52044b56b45c16a8b9412be09145d3719226c8ca8a2564dc4dc54a3e1064dc5aa2e0f25591930c28462862a3e45c5e89594e464e722d3f08b89ba5a4649b152023c9517a2aa5694e1194fd253242a48d44c2ce1eca591e55c9b91f22e5a8628a5a324b4b711916e5c85398614e2f4e70a125a13516a2a55930c2f45ca3232420c26cc316a1369b86591a16aa28c958c5585391716a1436ec4394b4dc254c91568e847cb928a0c661a9e18a186508ab12b464e722c45c2567391e2a42d4ab10e32c10e958ab2dc4dc649360ab1ce52c4394f292bd9352be4948c8c34ec4ac5a97216e26c2dc9a95616e57c5547714f52c9b8cb1865a83b54121c4fc97a3208f5849d94d27220c5092f1961024e4ab39d131fd33)))))))
(br 144
(br 141
(k 9 24 0x28445c4b45ea325a8550be1a44b5192a24e4648b717a5a8e60f22d4950a107f12d4641194cd2d2e4b50e22dc9112d0ea468871170c322e928874ec08d4645489751c9b91f08c8a3a962dc234972d45fd1f4b4a79112bc3249b0b51192e412d2e45096a48887064a4a4d9112742d4b685793b0b1159684c6a8e0952f49d2f28ca2612e2225f8b50a69362d53b12d30c4b4af11f44c4b4bd2b42e40972b42dd5509d4dd131390ea6192f13758ca280c625cb944d471925a9114d424a9589492f095ab226ea594316d4fc2bc5e54155d2513f25e53d4d2b44954513a464e11250e1145226a6a565745156d12b0f4468057acaa3a322ca95a8a4e4b193b29e45c4dc18ca296a2769288744c2bcaa92b0974956d08d38475055c9716d26c4dcaf17e51ca7a4a5544384dd5924a8995a6284b8a10af6145f84a8b94b4648e92c20b552d13018ca711630d472662f4187675132d5551114bc5b419689aaa50c74a7e0975551709511750c2babd88d16e2e49b30a2740ad45d6528632c578bd0b744d6102ca8bac22dca1624585351352aa50d6d096aca70845c665555943993b15e21c899111170975559d1115b45a459453d11284b691622e4684597e2265b4b50509362b56131474a6e8e850c53af228451418696af24947518a15e1868c8c513644d550aaa5a2c9aa0c90a147d1326e276a283996a4b4ed)
(br 137
(k 10 23 0x2325a93713b59c4dc4dcb532c2b88ca2e0e65b832c9d8b92d451cc31361562fc8c92b0c532c0e69d97d1725a8958c9275250c50b528261d3b26ea293d13b0b92d51d0573160832e4b6959314a291d0bc91f4949a89123a5a89a91d30c62c4e8450a1474474c5075264929cea583985b8e702ea59da4b85053b2322dc548658314cb504a992b1b614531411a6289d494568ed23a9d817262b3a36c958c35541ec0912d4cb17e2859d0d65f48c92b0c62ac618db64c0e49a85f8a11561565c83996a62821d251424f48895a47461892899256544e70871ce76a964b812ea099663c6488f8e70e72d476a96b18ce19217aa5852c733145688b8e747413262a82155474a70a627e27e244ad17a0cea8e5ea322ac73a4a354296569473b447c17e6291117a3252513f26e298a715d18a8e8d51113b4264e70649512f48f8e745d630a589d91a1964ed3516d4945b84fccb27623ea598a22e51d191cc5096a5189c830c8b9ce558bd15a2dc39c63c7395b52c9c8b72d41ce15a821965485a84da7a26aaa8aaa3a26a27245d3d0508aa3155d1352724444892b47432c7f39c7684d4e74949709b16e0c525c2f4b75ec1fd511aa9b8538ed26e504aa89116a6484b88d18a3549e8bd0974aca58c94643b42042c82c95a3b49715511912e4884899623a4daba11e1fc154628ad1da4b8d513b2d612c3d87f5bc2de4886292eae8561362f83b54b24a3484b94b3364ec7390e14128445caa91d4dc558e72569c8ac91932a4dc494c9156548b528c1da474b513547c5b8a72822144d851d252f4276a591923e45cc39960bd12a478478ca1644ec4b99613b4d5673245eca89194dc495110bd17228e488cb0fe21c5388305eac28e84194658c4d53939c734cc26a6285ba4a05b947494c50a598a29cb394f2525a431541534a88a78a5a8e25c51d3b06b2dc5051f14e9a832d354dc584a58c7aaa29e544b693f5351d2d453406732cc50c50c5494beb1ea3862ace16a9b93d464474bd18f0a917a2d8ab05d444d507118a09c52c3b13523a5586293518c52c7f0c54ac5bd1939caf1470b54652515a4d46a832895a323a45693d2f4464a11b6c7852cb55a416aa595613620c2bc2569296a46458d4763d410ab17a31e41b8e0e91ccc912e2fc2f49ca6e16a1cc12b52cb518f4646a9372bdab13505a8c92f4568b94946a8ed6e405195692a8257449449547186a58c597b4d42aced26e8f82ac5f98a2e4bc83b5630a7a56a5a4a073494c926e88851ca0a7a45c5a89e8b51fc54c2d52b2224d48b93a1171ecb8947296ae8588e624a768bd0ab0d6578558b19060ec3597b2721eca339d27)
(k 10 27 0x2ac29e378a713730c1ac951355041d4c525e47ca117a1865a95e2b2135284af13a3b45a92525e3148f91607f018d2d116bc91a4f42bc2448b152266a18a5a6a508ab35416e8f8952aa928c513a2b4b925626e0c5b1e2ad3d28aa0a4e28c9d8e71c225c28e4dd6523e514958a39452ea93851c9d0ea2f651d272feae8958b0a3e628ab9275b44cc8faaa234a6828e4897a2e4538c30bd27470a7a2664dc9591f17a12a57a5a0bd1868f8b928a2ca938e152c11f39d334d417a4e8af15608eb6a4e25cb792d2ba05ea8e9395d25a99828eb2a4e256ab96f2bacd9ce28cc697f192554a59374941593852f0b951c52d2b11f5345e92726a494b51330c302d4c685ea5aa5845ab62a54526630d472bc939aa8c89e82e4d52564d493a6e0519da4f457942628bd12749418a9e8a0a6a3b424a568a11724d45ac284cba826288f25c3ca3e02b49149ced1334f4a28b926a15a628af1aa5581426a92b2bc29e629722f55502f630d3d2f256409b564a7af25c9aa28ca124a4ec5e8ad12e4ad2d021d2528a4d5272de10eab8a31225f82844b94f52cb196f2ce51c9b94314f1630a0a9e959395b40934ac9cada5749b87b1560b118aa793722c9d0ab0ab274b8a4a13a2c44d13716d52c5d037895a4a26e4593abe8a38c511e2fc52ca33b52727a55416215620c97314398b4a6a26a51813ac9a9e5449b8732ba28c12b53cb1ada3162ad5d50c45895a661161427692552d2747ce709297a64a2205655547c47ce726e2b2979451928c847cb518a4949ea561ce938ad1da9f80de7384dca122c5688d08b2ac22d5d15d2645f8a71863252717a2d49fa3a17f031af61b8ab1464b8a78b617c258730971ec2b4a38832e453ccb0b530c27270916186a986284b82f6a792e629c226c968cb1562f625c4194725a5c89c8b51862f48b0e10c32ac64c9292e29e658bb8ab16c5ec4b8929724d8618a912d2e47089b1224e464916a981964ba8626e9ea3a1b32ee8e8ab28d3f0a793f2525349793919251d571251fc25c9c94719226d4528612d18a9f95508b50cb9146b5853c708b898617aac8a1a3a9f8618aaa3a2a4709165755b0971da23255c61a8e0b29c250d251da4f44295d0e125a4b9372b44b4c90c527e28464a724753b0c525a28692828237a4a15a629c22869c85c91f24a2f69f8e4a7612e6189695515a494e114d4e55717b4744ec12d26c62a6e8e88f9792764e456922494a358c464c996f2762b455cb09392866185e85caaaac94d0569222dc8c9552864e53d163314554d51da28e2c2aa92f0bd9ce2ba65a8618a9c89b9434f4254569924b51d4cc3242b42b5431725e417a4896a9284897e0aca8e5ea3215715b16a92a322e5450b913b464a193d314494ed23a11d05c92255a8620c50d331410ab50d630ed4ece749d17)))
(br 118
(k 7 15 0xa2972888db14625e55491194628194429229d875032a5a958ad26a50826d2d18a4952709b09b1728b9352344b42e43a8ad25650a8222e5a82b53b0ad129554b0811c7d2c22e44da6a2aa514cda56222a59424951302d9425844894525a01cd7729e9d91f44c96939494c9)
(br 106
(k 6 12 0x4ec2d525515472ba3a9710b5142aa813a0ee3a90e5083a87f564a1286164950438ea4647916a96892a2628294935)
(br 98
(k 9 21 0x23e4fc5944d391721195754511a5b444d4d0ceaf22e412c265275148b94f0a117e2e4578970991392d41f5330b52e45944c4e4e10a10a14456d11a958264a685e4b50932fc31aba0b5574ac9492725ac998ba16a368369428983e97222638417e2d5131420fa2e8b94d44e4a0a9aa28328514a12aaa68548a12fd110a3a2617e04f51cc38d1575452762ba938e14640b909e13a8e296498a3aaa49c2e44ad45009c6d0c6c6a2649d351271422fc5cada28e4cc1262fc3ea26565352c63855d234750bf185256322575371375b4468e92d62da0fa4b8b9a4e2daa481f4972bcb514228299a265682b49b095a2638444d3915a14627e18c5ba262c4102a692a2b4af2d42d4232938a322e29a898e11d40951f519272113162204af1725a8b20ad44c9d25c3845692b05685b89724d3f10e4ac1d53b44cbf09717e14515e45c3029fa26a385f9194d47517f14544c2b4e1172ae85691758c049a7e899171d44daaa15ab485c91915e3852b2352514725e04ba7e60c958508cb4cc27a260a144c631a51dc92a6e12e4582b850a6e28a44c958a125c44c7f146a580b2518b71629b8499422e497a2e14f18f2da4ec2d22c94560d3716e89823c5c87a56d4919652d132b22f6a784b9651421fc57aee318509374bc12b5544ad4929663d130f6a385791625e3b92709726e162564508b18a14dc7b07226e95a2e5a825ce104e459384a581654924a53c95a264981653f26e1dd3b10e284bf0b4a565ec44d330aaa6e1dca14451d)
(br 94
(k 8 15 0x2549d1392d407d16aa2a4e3a85ba52898b10de22649c11e274751865a84a927192664aa922604b48c32d45787d10e44cb78a930295a3223228664a6e16228d171171a23a4928495272d424a4ac9114e10e24e488488a10a1564950a5916958e907d0f25898610e494c94642844288c92a53c8b864aaa4946186526c24e515192aa57a5a2aa2aa898a88872ca64813d372dd1305526c146aca86272b69272842525b8648b724e8b8710b616237a4a14e4dcb29252b44dd2d0938551551d44e89692a508ad44474a3a1922aa3248b88509b4b474a3a50493857cc916249d2525211d254b5012a1f4751228982749124e4da4a8c81d5192bc8d)
(k 10 23 0x2964dc9685f84b88b97e2266492d2549aa9211150c29664a262e41468b8b0ab24d41354b32232ec29af25e38289a6e4b4186574a491334a88ada5086489393745d251d2014474aca3a88994223444cae8b697b5a458aaa36d370cb15e5444e8932541e45a48892a28c574b4aaa14e63d350508aa274539225f85a4971272846bd35117554cf86daf65448502c450c508c34446559414f5b42852723eb288d1d4748d12922928b850c95af208f2864bada524468e923e2f28b92a2562564b92f04ec9726c618b945c4ac8b97e26e4694923e16252d43554344aa94129247c2e52b23a4cc619594d453c3e9b696812b554a4a220fa26d13149574214a8850c9b2c51715529c44d35474c90b122e47c4984b8245172c5372d25541c24b89315e9684b4b12344fca38378930c64b8358b12349596924ea5860c5894b25ca310e44c45c2e54323e63c2aa9a853ada5e4a1836a4e9f88708f12625ce11551172aa2888d474bf0b11460be8cb31ab4a7e53c49d5f13f47d133242fc8e89b95e6da4a569190af04b92714b51d3f18d5244dd7b14b1dcb182dd372da2bca2a5632a524c944c03b47d2728a1d46494725653c2e4959c24ec2e470a2e16261a5a03e9424aca485756d2b428456ab29a89107f15e4a4458a71a125cb92861925b94f13745ca2aaa05a44e95a524bc81d47d2845a5592a28988992b5153522e2562baaa847d130a8a26594a48d62fc5395a5b49694d22e5c929122a0812e0fa2e42e48b1b696857a760fa6189f9490af63d131d41f43d097385470a3a5a2c85bc2dc7316f0ac9993b1b6a38578e163455c970975fc9113503aaf244cc32ba29656545172694a6aaa2ca2442be9388f2aaac893b3e5b4b584b9570bc92a9396b30c9a83ea263845b44b85f8594ab9131d54b16e9a92727ea2851d271c244d6f4ac0fa489928c85b4acaee30c254a74fc458aa8ee13f554b70ad51ca29492864ad35044d414fc4595b29257c9592d49c3486192245c5ece14e408e5c9490e12da674a1a9e57c3b8a70632b41e4cba6e4bc51c8f24e4fc509550aca6e1a55542aaae8951594e53750c2b4a30851551cc3b9624bc12eaa8a12861652925855925e5b896a4e95a2e12a27e0ee468db0af18c5093525c56d2f05694b234508318ae84fcb915a2d8c9234a6aaaa38234afaaa15f2aa285696749ca6e0b9554a703da9224c348aa8b69425783e9461ccb744d1d08b1470e118653c970ae1dc93a961222742565c84885786d4b4b492a2769b8a295d5554b1928c89d95d4fc49c09d62ca2aeea18e145c2c64b4e11191c2d98398b19c245d450774eca78a38ad095245271172aa8e97e1452d2a189687d4642443420ae8bb5e5e52d23e9385b039a5a25c9c9c2232254093a9a2349546453a564749c95e5883b895023a3216c8f065a8e27e51c6491d1b94e5350931d4488ee254648ad234971351fc11ca714707d12247d3f2dc06957f2824baee69c465874fcaf89f96e1d81648e91e08e408ad12a1fc16ea391d1dd8f0b7276a78d484e47351d2706584d47f49d690b6196a794727295812616cbb8975cd3f2d624eaf94f08c8935754704705b29ccb18c23e2048d1262b2505270594d4235551472568c84d4972b4464a70932dcaf44c55416e8e94b2723e85b48e88e8fa0da1d54515e9fa26518db494b5)))))))
(br 141
(k 10 23 0xb707a324c50bf514348b1a4ea885689f18a349391272b4a48a68c2274c90691441648118729226a2348cb1a49cae9b12fa4955950425c64a3a1dcb0847d553b42642884c8c22829297a2aa4e42e8508a482858b44d4d3121664ca325b411e5045e86b12e1dd131665c45fa4a4746d80c6a596e25e5343d8a1a3a648525272fc6d83f9431432f41a44788523a24a504bd149285271191165444647f1961cab21252f449c464a19923fa761492865e86b1424643251d5141492dc9b9272f44ba2610a44ca92542b22b28c8ba4e4429da1274bcad2440cb2840672844892a5b88d2f45682dc5041424896e0e653a9a1224945b0489192dd8f2f48f823a3c8244b7284505192f428ca906d2042f45b4dc33824c8125d130958b8922614a897a17a3c881024ab89225ea3212647cad49c139204c5139504b884a92229a8c889942171495270812b53b1f46882569382cc8d2b43089f31452d271a225e44d592ee254ad0de4085683487d1166882829798a0d289902475370ee25c0ad1e42c2ac937204c525a428a70c50614ac568a783192a44c2f8772048e96e1663449795922647c5146893b23a5648f9135545051924a5e81f4428c60fe358b312f3445389b95a4883149f07f0813143795a464205130ad1d423a29260ca5a566283595a244b7284137254c511a1dc518a70a125c458910de658aa91f166474489325784785b51f0f22542545f89d5648115932c2fca90a491f2fc9906903d24e8983b0810f23084f91d2545b49d88ea920fa8f97e296465595440f425c9b84fa3a899190bf514204690971161641851d13a4a8ac82c8498ced08690cb4ac5799115a3c9420fa49ca2824cad2fc508991371a415a2659528a3c84c92aa082381595047f554348a213230845d5908f01dd4d564951962651918912a2647908f1f40a88b2be9591fc2389b8c6aa84792744c911520bf46432ca90c617e32d59063254899420b891908cae29391726e0511fcbf254910d2584898a9494bd30c4dc5ac599321162649313727c13b245370c953c958284a08da234a78ed264544bb848b225851d52c53c13e9b92b4bc5046892e474ad1370db93f232499351da3254b32c24abb92f1420ee51447d2f215590ad0374ac5988b0ed1514ac99050d5d26aa5a3a938938f618d4dd1715115a10228849b124941ec598812140a2c89962be308474615845e412e23e42a9aaa9611616c4a10bc95515e27464a3e2048b961056b5a92a8223a126939610ad13e1bc670671da4d49907693227c7708503f90a4888125c11a4b82a4ad12e339452c612e48a8229e544a088e94f2564fc9727606f25cc313724c12e3795e1da3b996a584892b0ad12b0ad27d6112209f0dc658ad276c89514dc11f55d4119c5449594145c93a5e2966892a08d26409a4655907b24c9a81fc994a496a561222a24ca3a0f64fc8c93e159584a89410996841ed1955423ea084082864897b0763f83fa562c84dc591cc4f9261551fc5b0488b65495a13726a3f81fc991dc238a922e2822442444995a30c2349925c1fc6f2326597e09924c8f866d4d12258c3251d23229232d2b04687f2b430847cad5446849110229a50876820ad64d4409322157705915a4646484a8f64e8244209632b48e88e92a15a64b0e11d102c38932fc970a09329781fc370d621410a3583d35213ea092e1262084a849a9a474082499866582996b26a578248aaa9a5f8aa94d256474990af93b5548f83ea6a2a4ad4dc53409125d8d2b43f8a1063d4924d2b12b30c2b4bf0958c6578958a4ac2505631612ba5048f8a11da4ca4e15a16c5783d8ce21408510446812646922214590fa568498f64655529d131b65c8e1)
(br 81
(k 9 20 0x3c83e85095125e5041fd634dc32c5bcd12760a10f29b820cb7344928fa9f8648399391a23c94e08d29c688861321b9191023453714205c4dc9788e4941ccb727413b141324a983e5853f0c2264408a11a24b8bb8c50a0919534b0ace12159d1f13b106978a08fa2844fcd119d130508861e49c89d24a0658ab44d6327e52c9b9254bc1512048d27e1cc929211420d29ca3e0fe3e9ce13e1371372f5131f4538be272ab84e88f852c7325e2ac58c7d0d14ad1353444c7914d4b444d612ae22c3146483253f39c6888b1414b52507d17c39d1d0c550d270a6a9610612f59c6713f344b795f05098a4e4498628f29b85053f0a14dc8113f29d13139113344b0889a9a494bd081296ab826ea689b96e52cd10f255c9796123a9389d91324e49450849c568f2234408ce55c5ba3e15649ce70591ce4c95e11a25e50c7d0c915a2844e4628fa524a1ac60fe2763e9491964ac4b14318a9992513b2a2ab8255552924cc548b7286494568e6292938568be34517)
(br 87
(k 9 19 0x10224c509722329b92712b39c5988ca3e3162642b1ce52c9b93f5ac12e8f913042a56938da0a744c2151f24e978174d123e48470ae210a132899270fc6da4a02e4aea5e2851311d49c9923e29829e9790a49c499350f259cac92104ca5e3147092b47c6d849c9939d570d11c29c811a12d49d2b0d64d51f2e41029098a1e40b68f86714e49d2f1b608d5548f93729649c9a8979a22ce5040ceb3a9624e8f8a12aaa68504938975349b8531274bcc544c4ac2b93716b3443449714e9c89592711a55c9292f39cad0b1a5e16352d27050856883204c50a78a78b62ac3b98aac8910d68f862a3a36ca280ec6b2d610649c284568d640895a5e3169289c9562723c8bd1322446d8568c51221cc20ca592b2324dca1345131c25b8428a594112b5acb091906f11a2853724a5c84296e29c4649a84d4955040ce4a94208d08b26e3795d2e5211191ac4845d0832dd1f0ab1132352f05691a11a4a88b1e41131b6468512aea89192444d48f8db264464b192f2de554ab93b344cb)
(br 147
(k 9 22 0x7325610a2f46892247418a2e468a9e9780baa48690e6a68d125c2265b8d1172c4817a3e96eb0812e488731422f4b750c1cea78498e744c25c2a23b43fab24a497a96504484c90a48c950450a2ea18b98e72762d89d8e76245245051f11f584898e625e2564dc5051f2e43c89b986ab8a1a5a25e1728988997e4bc505132965b452d6118a30c810c3284738ce0fa5041f08107d44ca08c923a2e49d11301f2e424c8985c8cea483105fa924e8a5ada48852d6d14b44c4894148468a9a1424bc4dd5723e584a1852513314b72b4464b89160e74749a93b0504b90672045095a27411f2e4ad2fa4888b5346d839d63039ac625e1cc488cea688f44c44cc3056a2e47c95a862dc9912b0a58ab2823151319236c9da7e13a739330628fa09d256344ad2e46181887b28648864a664b88b8ad1ce44c52c4e8db25d8708322627e44cad15747c5e8b715f215630912c625e9f84e9922dc358648f644c23c68a9625ec68db1cc324598979ce25e558c8a9614152d1f0953446da5a2960e74ac47c6897a488b90bd58c5641ac8121424425d213246d9160908a592a1ec911726488ba5623e122968c358c18a958a59925043da2612268845c9fa560b917aa0ac64c863d4b14b48430c152c697215664a8224295844cb918f52c911a2568db048a261f4b719d25)
(k 10 25 0x8f8bf0c317e6589128623e24208d3248cab22428b88f92112d10645d594ac24c4a48d2fccb0ed264b911f0c324a45d211a21ac4a8730fa245390b901ba3e4b5590e62aa909370fa0512e4688a10952442a5210fa8b8ac93518a4dd3b2b45b8e11b60e118644c1f84c95f5356b0959723854311f1c25b847c9d97244ccb1ce11f2764e42b23a4dc44c8f87e4ac372aa30c9a9392de5dcb385ca6e4a45551d046a9a5ac5ad4f2722a41b4c544c244e732c244324cb1ce4785c92b11e50c9c8e10c51da89932068a9a5849ca26384b75442e64ec6597744c4ac58ccb0ad1968e8b7151282898e147c47ce713b2264ac61a4a55c23c4c8ad09924a898b71b613b2e4a796107d4e4ab94518639ca1996c38ce0a09728f8e118623a30c7393b32c5b8db4b44643146895a23ca184188f1421a4344ad1c29c83e89e1864a87096e4e8a785c9432724289123a0ed4bc5c9771525148e93238423c3148e9326181064b89586292e6189147c2e53712b51425d1d18b39c4ac4baee65916a58244c3062a261395ac4795a0b925639d5132c32d2d28605c99623c4c87d2769585ca2e2749c8c31c2ab92e05c92113a4b8e71b64dd5709d44c70a4a1c25b92f1fc10a978659864744c92509d98a13b494b925e2422fd431374751712f1421322442c29b89ba9a4992f0488c31dcbf32c2f49c91e26a534ad03eace1492b4c397230c5f8ce17292a2612b32c9294b27627ce70a58910a11223443497a52439a263146496e11f2e422e5c8ac99258c6d94b32c3168b88b89132ca598609923e65a560c516322e4d4c326465845c99196a78db2b21963e8659229c8aa96123250cd98a72ee45c92a5e17b45c2ee979492c64dccb1b60bf32d1f0cb52c4bd2b4744bc92823aa1aaa4b4398a945c8f22c08f8ba4744d4bf13944c8c87f30c6d8ed264348a19221f417e4c864a2647cb9029a8f8ce14d47c7b2e447d1d11f256b088f8911a21f4494909352a2344b91772be1f450ac289831468a269c824490a9a4e4a5ad614f09aa9eb193b2e46d93955c1228f8a12424dc4752b12117e1f5171b6a195a11322e6287d1253246891e18646461d4126e0830c33147688c9922aa3591d25a8f89da82ac8e712d14f2760da61a4217254a2e11d26eb185ca7650c4b52b59c163186ac865cb92729d85d0a91ac30c5496b53c4ec61b6e152b3a3e5dc9b862a3a39d4b1210c92fe6287d0852425c85108e9722a49105cab2508324324c5535410a9075324348a10fa2453915358468a260b94ac4651f14328444d1d07f30c5487d08d45cbf1b66586588f9223b4959170fa344b725c70a7e17219630c478ad15523217261a422dc255670c347414d4ec6197223c5b91d52c2b2908ba8f8659ce23e4949c847ccb1372be39c7b0e72ad6306758439c2c29b95f156b1a821964ec5b91914d4953f0ad1354e45b93a898618ad16e96856830d2132c5ba2e1ce26439d2f0c307532c485250fa2b2488a0830ccb2ba909720cb58d2f0cb25e8ea3e15930c978a912150c4753945c8b05ad2f16e2b46588e92a8f9450cb16e2a4a494545c9d822c3d88110a2cc9524a52c9d84949523a22c4f88e9668f97227615a8f8f2282196ac91d27645c4749b8e752c19cad30c2a45688d16e4640f424a3db1e16e488408b611a65b0231e3c8408cb1842726595f15d4bc4e49795a196a6826e57d4d5553f5044e4474c51724642f4b724a4fc4fd4d48415aa089a9190b75ec908f6204a5ac2898e63842b432cb911739c5b9250e729e11e65a5e4ec1964949ba7e1324e8ad06594d4fcb589d07d4e49712f1e42ac670671392745047939c1963e96e898e11fd33))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 104 ≤ p := hlo
  have h2 : p ≤ 104 := hhi
  have hc : p = 103 + 1 := by omega
  subst hc
  exact one_case (by decide) closed103 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.result
