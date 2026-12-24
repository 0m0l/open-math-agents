import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 7 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 139)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 135))) :=
(br 118
(br 111
(k 10 30 0x698fa172888c5052cab2e44d9020bd5546a8c94642ac2e5192921643a8d51522746993d1213144a9115842268c8a58909762ac5193325e3285e8ee26c2e4978cd1924a52b08897a26c51884996324324ab176699423a42f42ec5348c97a508d50af334050a965586f26e14c4682ed5b1cd2b2e44ac52c4182dd2d2422bca1534232314a11725d824d19176b485c91a28a69a260bd10e56c668b9256509960e61aa559223a47b16a09316e8985a8e9172519371361d21d25192112650c9d9560873244b509122284908909260e6889962965845c9190c919a1e45192f1a12968c8b0a125082dd191a6325131d209f3245a8990d32ac5488c99a2dc34c66a52908524d30d33142852d2322265ca22a681a6648cd524b29191a12d474828d4915a2a4ca9751722549c8e92321393247496a4a5610b51494e4b089528a4081566992f2d44285a9432ea594cb0e9254548b716144d2105a9a6888a59aab491205a4b9ac21a6276a18d4aee9b8831374cc32d5b48450d2525644ca128a4749e8909134b454893854cc534c0632e48d18a1aa558a14ec28469a261562c29b92d0632e48996a888998252cd9272764dca3a422da41894a665144852d24a4ac899424f454a963a4a504ecbb24a57ca10d523e28cb51422444f85d12613a5b8ad17a13624ccd4cc334a94642ec5e850a965c82e5334e4a988ca5212f58d110651850652ed1917a44454a5a133485432122ac119252668951465084e9562225a89dab657caa92d09ca86174948a354c4240d646a322844a49b99a294908ad0ab2d54b04fa322da909394cccb096a7a4ecb091f09993d2ecb583f9510de9da32041aa28c85da664b5492421721492422f52d26650c9294526a2b4a1152a582325ea5a4f446935425130849322d4204a987b137264a10991425584c93a2d214544d090ba254bd0ad29429290a520ba1ac5187d23228a89a220d4a6e509291372664ec39a325149e99a698e92cc2662665d9252d658cad84dd2932c959425549c82ad2b1374cc949723a515)
(br 132
(br 105
(br 110
(k 5 8 0x8109913e5e8a1584bd5cc499491425685685693e1328d83a9565a84a86b1ec5bcc5)
(br 138
(k 9 21 0x3c95a15a4454912b2369885a89f1592ac1850d14e24c4690e0ac8f24f849cb39594444bcad2d408b32cad0f62cd4b1262345d832c308b50da1761aac225e3c87d0a1a22514b0a920f21fcad2f4a10632660ab2348d86508d204b519627c4d49328c2b44687925a14447c5e902604176659422ce988388a11565a9552541961c4a10a109f32d1b33452c17a4988d13e1f44490d4bc358870da2545188511112f2b45188912a4341128891a21a5596a2cc669522564bc328a495a53455511050ada658bb12626c9995a15a958888ca051d492b49992b15c7d0a18cb2844449b0ad1958509c9112ba534b89962223c9120ad524525111241f4959392e61762866594d524322d68792244ad110c895a4d4888cab686592a0a59664444e4bb5242b5552040ae5da5e13332d314dc2143c9272562ea47c50d3729a6585e8a4996555390cb0a115a322a292750d110ad28c4dc65a625582545aca16a428c9b9452ca12a1c432d374c54f09b29ecb85944c51112aaa8439962152b0658999424e4888409464c5555b453c95a961916644a8fa28a4485749a8bb32c5e95a0a72b45552b26e2aa2bc429910c64a8cb912b9a3629610a2e64dcb546c4d8bb09b28a5349384cc9b24ea592f04d8c29b85ad4b61417ca594926224c7732c1368d8b31963d83c8aa8a88f26592f1332aa8d88f91a5685688fa96b1a1a5885584ac2bd0d2c42c4ab0851c42accb25a5842aca3a225a93114f26650ca49422225685799a204e9)
(br 152
(k 10 23 0x65aa62344f92b28646c8688d84f56f32c870ab26e2aa8d82293317621c349962349516760c2ca65a4244c26422c4f85d90a4090d28a4dc5951b11a326a48a716347d2f044ca127c2852f0ce226448cb1492ce44c9908d2ac6153d44428a284450c89561424091b21410a4489b2aa2a895855aa64cc5551b254cb2be4e4a28af8e210a27a4dd3922432c9ca9a236a184d93726646c32d4d30250c6d0cb17cb509919624d2f0cb16546cbb0429962a655939024ad2224a69391321c51b071272aa96619609532c42aa615e8d9192263d8a286526e142a192b06596a28a9e9552ac142b4a3615f2ac8d85aa6e2cc5d80be1eb0a428e2888a996727a06d4cc9b92f57c8d949434b102cd3d54c589632864ac2729b84a93d11240858b2202b9129e9562863989b96743450c1cc3d16b435830c892957c8c8a14accb09912a4d42ec0e62093632c4f90d2d42652b28a9784c87b165166b484d82b97627d2f12f29e16d810599322d642a7a8d8a28558cb50c5151b25a2844c92b1270cb284b54442144c91944cbd099054d27224ab13921c5089f0868a25548d844838956226868a110e554278b3a4e46cb50cb5a41c4b30a127221a978ab23e8c96251814650a361424ac9e8438b546c9691932c0ca8dafa2be46c8902d438aa64080712d44a8da2bd1b55446c8526a4c82d48d94325e5a553029a4c96a2cd5332c730c2a36236aa95325a33ea68a9a7229a2d52f16d29aa1865a6a9b8a191f4a4cd0429627484c89984f49554c4cc8d962142959961670b12cccb2c616295828a36335390cb16246c5993750c13e2145085996a0b124caa849a7a55996142434af17a47c6d05e9362c447c9f0cb2cc8d8a74bc24e0da498b512b2865589b15e2cc29a589894cccb25a54c4311921a196388b511a4bc4a8be648af8939564a44bd7d16543421c3da364b414529254ca191210a589564a48da2216f25e585114dc15c1929e9561652a6afa1a1372c4584c91422251b1370572364498750c2a255a560ae4ad2d32c50c65894851956448aeafa2223d889a5a2a6aa91b264c5)
(br 89
(k 10 18 0x9e92a0ea569654844f4568b128c09092a9eaea2645184f4b15945692226e15ad892d10d28c851131569b8a30bec386e07c244518ce5bcb10651425e854cad226be8519521432a6659921132f52d5141534bcb0b3e6c4c69212268c82544dd2f1129e835a1a176a185acc4a7211a9b92f146a585193d4642b4a1ac64b42b8cb0de3589f0cb2ac2ad112863348d8ad146a98a5a265a852c814bc4e4a9a6e484a18a32524c8162a596b28c7b1562a612a8f9025256107f17658857aa20b644c9494223ea289ea422965195a2a64f489a2215a1b4908bd11228c1464c89525e25e4496a07310a43899a4228ca109b97a6682149994655454ccd15350c558a2976589962a65849919a2a4810bd2c4908658e20992d4428a916250c9b9122a64bc5e98f2b41929e87117a43427c5895aca8a113926e888214889622a4a346d4d09c8f62ec2eccb0cb1ac2ec65a223341aca30a98bb1454f4309961fc2d46595a25251865b3e4854b05684697629d4b056a960f65db0e192458cb1562d652c1f0a594647c9b96b1762549095ea185da5e2868985784a9222ec2bd512d43f87b14616f15ecf9811761fc7d0b12aa5854507b4853d15316f32c9b8588f62723892f434224aaa221554dca10888fe2bcb792f12a484ad46d770b114b0bb136146a592d0c94a4a290d26e33a5e14217a4dd8f14654c55428a58a6ea48296ca88b1fcb7ae604b52c588a3042a6e3d88b1368f82f49b8a5a9233a5e5689085ad4358c96890a7a16250d93226888c19873022c53d28a27a908a32c213d67c6152c1bd2f2e60ce0ce1ac9109912a5a84a95e0c65181ed4b6ac2ed8754c5149e9532c2b78b78ad0612c45e86dc3d25e5a83a84d2141322b9769985884fa6e26e5e873334cb02d5110891912543289924448448591324245794f44f450aaa0991562f4951465685e8c915a14644a1a17a66a36c285a84c89f05a89bad644ccd99308512aa98b12524c84a99233a5e0a18bb2c5491462bc4bc86a262541fd4b50ca993308522c4d8ab2deb98a5b1e01346752d2f2e258455a3e12a28c31e429622268f82b2420562a8408898c9a964bca988239a9a5682d4af33a434254ad1463024285085796a2ac4392f0ad3258f0ab2c44f56504dc978f69e886945584948648292b4584a12f51b0378ab2541765ac978c61849e8ce54c438f612a378570852ac18ca32c46a42c57521a15c9f16123a54c968a9a362ac4892f2d426421ca102b2442546116209f084850b1142254bb2f42c42c55509f0852c42b92f15a9e8aa9421612450d0a1184c932c0caa6eb594332c32d2f0954a4cd08516a15aa989b897a86b18a1b0e26e5551b44569)
(k 9 23 0x8514626e4840b7942a596254c99927252b591b05aa362364289128a242ba899ad69e8bbac26584f499127127524b10995844f8b0a3224c5390d4bc25e4dcac92125a5aa220ae4bc88855a42234438b13a41b146c9b9814f42f9611164849692921a4a8444ab09096a1ec488790aa2aca989f32c1562a9372c42d458865a6a4a8148c211b2c42c4ab12658c8890a568398b507926e244408a2ac22851b28610a8883c89526a5689789a84d94b2d45705aa96255750912145d4a29355e450d2732cbd07497954cc89711372c452d3527a0ae9096f0af4a4cd04295a46c888a312a132514cb01e4a11fc2bc4d4a1124c69452f42ec4442b45f2149789916b1768d88685b32c908a313d21a24851881334b11d21972b42422ca8d9432ac348a99434bc438559625a81625a8ae1ec438588b89811615acb5226484ab0febb86054326649c9f161292ae8b0a522862c49788714653858856a864982bc658a12ac4a93521a2044f8933a42ee5c53714e44cc0840a364849499a0ab1d220c4588725e2043384394629cb526624c5794513e2b4a90569422c45151113526446ccd1452a41ac4d96a0ee1ec2c49f0b15148687313324c124ab14544c44d61136428999450ab21419a254438791cca196a6597a448c90518b12d454caf0850992ca668a146c28c4f8932865488d9562aa464c90a48af1264c97a0b523650890a7a1f51103b8ae3348d93250caf12a1bc418bb9161ec264870a127c5181143d9512f65ac8d8d61321f4908ae284ab0a313e0fd3312724c19a508ab11924c4f850a225e8978930934f49b88d94514b4dd6f15325e8f80fd0d4cc5554315310d4cd492c4cb05896a4dc3d88119a24ce91b54d)))))
(br 93
(k 10 25 0x8a8a7a2252418d2b0b124ca993d24205796163c2b656a2253d1b29232c24222232cb119a8d96654c0ad50c44490ac224ccb29e20d7b11158c2b45e856a92998a2a56065a5e2e42aab49628d832cb102d9454ad2f0cb10c41841a16bd858a6623666899a928a9422362921432c4ad4545b81ecaf5342928a97a17a524418c28ad5341665e81ecbd0b32c44d8b732cb195310652426d330b09660e62dccb10658c99a2a4ad37066d612aa3982f58525e584b303db6e559632564cca491312925651ab650a961634ac2925691115e5593357c11132d4311a0652844cc9b42c2854f2c609b3561454bd110ca50a369882a66591b17a2a69989790604f4bd1111a9b99e1134446585c9612724bca58ad8c519a8994d1ec4bc898cd2cc19a65911454314b7131089a5e5099e1452e428c48a56454a590b272558958cf11a548265491335344a852ca79492565086122633c23ca91662656127a0cd22650a624e444d112f408f26253c5b97a26c889424f48989911a41a5a26e1cc1712caaa9322c44689ca922f5332224bc2ca8dac627a4cd2d0ab15f2c23193304688e8d92f28ca189e95516e898254bd0ce28c388911721390cb2a6b08ad22250c978968ce2442964aa362b89991b48435e51c9542c17a0d6a5955584a3832a5a3789790b44c519325982f45a52119a26caa8de13728e4a92110d0cd4dccb1495543891115a2b85092f22253d2d0fe29c2369b92d2c65bc3f85b04c9674dc555af1375f413238a5a98898859a6e4b58713d2ac50c9e9132c44cc8592d57c0ae4c85e8de28d4b1454d04bc588889222e531156226968810b32f45129621823cb72844a89d11e11e5b86521a418548e60d25184d8b714656c6308f26e408b908329618c306aa8a789b4dc8696e2965188d902218565110b9524ab10d0862924440d561284bd04a96228ca591a1110d4979430ad42c2dd4b57c2dca493108628c254ab11a11a5ca5a2160b75541953750c1985e8b14cc2847313319686846cb71622aca308d2e45105c91a42cb34544442d65854b15a54ccb14b2225c85685087727a16628c4795aa4a6625e9882a6518632845c9314ac46d0d13919628c28c9591d2841dca5a3619635895a220b9122658ad4f42645b99aaa81a51125e898194284b929e44d612564f4988b727225688a5a6796a2a6272594214b2a5e988ad05b90a2ca2dcba8f65549a9471492b51309a8b944d4b057d2f5949aa5608d595330434668bd2142c55526a9894b32c5a88585692f121266244cb2c426a4c84c94b2d4548b90f6196244b111a58c6b08b3345184bc9944cb30ab04881f94623c20c599325a83c97a2e4cb028c32d392d4548b90cb2b432cb729a3341965aa5ea5aa60164a14bc2cc9b9325a83c9522e42d45e95a19b2d52115317a16a51841a5e1425c81bd65484cb139335330bd26a16e3369796a8999e8c8dd)
(br 102
(k 9 24 0x1311d229e2f49784e9333a42f42049b4cca9873132484af2563a497832c8f29a266aa89b19e2aa5996b46c1332bc2aa329356a4a7996b487f4dc3a41cc2249895e65abe1d2b18525332a65194217326e1b4af0e912d0af1622f51511b4c467942998f22922349593149c0455332bca98b30e628ccb2560ce9790b22626e7494246d4b0b5a622622aa42d4d28422cb30de24e1729a8a34bc2d24296e2aa9c889858a7246a321162cc4dccb226196518a68aa82bca110229c5b9121fd5304cd0b54cc192b25e50c4cc8b4c426d1519e44c5982854b28c54c59ac639927018ccb22649c23a65897a62458672643f84f90e2621328994629c8a88d08d2cc679720951729e8b11422426b44d0cf3141cc791d20cf28d6b06d19618732c37a622cc67aaa1962dc4f84f89916e57a6e1d25ea362620e61968d89b4dc236aa8cb4540de5cd3324eb482aa65a66af85249ea664c45d52b2c649d2d09896251899899a628c851a2633c8f2d4264284458a590a23d1b12644c42c1ccb31312bc2bd1b2dcc9)
(br 90
(br 141
(k 9 20 0x10d0b792a26c5692f32c33c9885997a5cc851722622e4af10d26293922254588c522a2cc748224b5a9a2cc8a95e0854f49a9662c4950e92c2449ad2f410b594672e649ca114f1b330654c9ca7a54c589832422a6cd92725e1bb2e658a794526aad82a2cb99e1d28aa561662a62eea88a9b222c59703f96619c41ad686859a861391063a4a1a2a284ad88aa5e4ac9093d13d1a15a44f5212e2448658a3256678f2a59111310a58a9594b311a2ac1420432849b5944590b1565b8c918a2564cc9a93133c2c449c5bd2b4c4a59832e606b4f4a58a333ca184d54b27a4c4488a110e13312ad6ade5984cc50c999624a97109996260c55a622b44e50d19e2e51532c29a36898a2a17cc195b2a20b3a9e8aa8a24ea18a18a79964c4ada560a75353d1831965cccf13919633cb344555044ae608f26c5b97a27c6785ac9897a4847496616e166c79551163145a5731732e4679420e6224418bd16618a2cc5b19e558478870b322c5cd3308f2bc5cc5550b1555dc4c48a8f20d647823d0b35a0c659b1e10e5551d25e39836889166418d68caa863382247315b22aa18858648ab27a218a18c6a68c19554c442c9e9c332650cc193120c2accf1930ad6b4b3674cb1830cb5540b145454b061fcad9935149e94d28616b4e44295b1525981acb333c2cc9891519e2bcab445370bd1422acdd)
(k 10 27 0x25a23e2a64ad2d44c44c95a322569c9151732cca1816912d09e5c82856f5dc9932c5391515c2ccbb9832b69b88932c8a8c52ca3242723b93a292868d216b15b1921b87732c338a71669789e93e2343a513156089145156429491225b95b166090a9a5ba5a314166268e92e427ca142c16e3a5151362045091311532d2b1ba0b5ae61325989793a658ab2c66784552d27a2428f93925e1729588f8cf2861535342248d13e898b12ac5981b85890e0e60ec1a4205531724349922a18754cab0ab2c44f0c3ab660c770b113954c6732ca352c26a53ca994527a4e49b8ab1b48a81d29a8a6a42172968da4e49b83589513a54c3a88512228c4186480e6598ae4c8559622de5b8a18b31628fa9a6582c41a8a332c4089f11a2f4968b308d2e51552c1d22dc8a8cb4b42c53926e25a4d4a189a8b72a6242968b132c465390434dc4dc55a2a12115c46966a59120e612a20cad9932d660c8916644c554e90b71622845c8598b58b764d390a12427495b1372b6a189a8e92864dd6952c2865b8e94550b13929a44d312bc1d2525532c6142232658a5a9e4f45c91233c2a66594d11a27ca321a29a54cab14b21a555152b6139222aa94b1d22728ca564c42ac62ccb50c2f450c579561162869888914b33c2ad1921a51a269385b8d591656c09a3249917a5988f09927c6787f24e1d22dc4e4a6a961ac53459ad61924584dab61d22c5152625784345989f52c4d9310418ce1fccf18a518aa9190ad2cc2b428d43116a5a2616e112398b30ee49c3f88f08328c4391d1020824688b15a27c254c92263141469793911e2dccf16c22a74a562624bc224e915a0e62d223c54d1922422d31073155534459314dc1124593112416d22c74a9a1169893a5b84593e1395247493108b2e5150ad17a59a160ae1066785b89b8ae0a14bc9e87902fa5e4c99e21c296b592f53422433d0d26e348484694c433d1d22c13a348198479124dc1dc4310a20cb10891d41b4c90892042dc0cc26d4b22498937264af16f05b9625542b8772bc3a48b0771d41d52d19e1bc438bd45406b16521c8b17a0fc97ad633c378430b619c2590b2a6598204448a2850902a58419552964c99e2e414d5550d23258842abe09d33d2d28c1025188ca4229a7484484bc895ccaf8228cf2de9b82b28592f12a2e52d53454c174cf324434908954c48f22a1692244b49b86933c438570ac91257c4a8811324650b22a24e33d2f098a9a42c97943324790a32cc544388464bd312509310b3324908749195942f52f19e26840842c992cc2f8b710b45412a284be932b283c99e272534c88a14c45851d5547332d33))
(k 9 27 0xcf3144b4b92ac468b11660b7051972314ab52c444cf22c28c7f0b912d2ad2705b8b91d45e85b90a8c8598a124e156a699205b9d213644cbd284284b318a0935345688693615aad88f25642cc912b1466789c8cf4653304aa6615aa69ba0912f41423988b13633c284b30e918a41a6e2224689b8b33242f4dd14b6045ac2d655a9613447aca22214259858a2a52cc08772caaaa3616f2dc0ca2d96f0f658843222484599430e6584a11333149e8ad32c19650af624215b3145c8b750c4d8530ad18a4c45ca662cd1b05c99606d32d3318a16e8d85a4a2ab64e4535532de4dc162b9856d29272c98572de47c5345a4b154ccb0cb2dc0e60869e961146ada861152dd0b12914d2dd130b13a4244748b12a41ecb090b1b746cc52ac104b352c42c54c54d6946c9889322649cbd028c8998a2b609e4551b11249c98972558b32340b493146c7497a29a899552ac02ac8918a534a14dc5353d21a5889baaa2364cd311d2658b320c0e6266b79964544e42e42dc65865a523a49c91242d4b22a55498956af85989ca961612f4e918a0c69722f513142938a59531462cc938e9106658a68b71d299a5a0bd3a42142f4b70bd0a3285350652e493a9a0b12241b42de47c5094f26ea696242c999551942dc851732a62e654d0b1ec28cad32c11a5c9661d217a1067490a26432c7911a284aa8b926a9885682ccb932c998ea8c85885ac0fcb1096998588a110aa999607919453a860ca4589312113650c16946d0b2ac31413c488da2322f858ace1332be6290d4f4cb4c42e44c88d84c89132d4b0991221b42b4611529088d90a598166a5a864c513324af)))))
(k 10 34 0x2ba9792528a2744bd7954cb194313916a5881b4b113a0ca5aa424f41064f492b0628a08a9e82ba5e12520c3fa961251e4b754c20c9893d29e9083c95350c32cb129454ca59431114f40cc3194348423c4da5e6784b4998b32fa5a42ac529312d458a4226e2b21664dc99a7a9694b2e44849b88d15926e1ec2b2a9858c6d242de82ad594e5314b4d142c33c318ac899152418731592d42b28892526a5345153158c0c65a9622cc11a59a724cc4cc579721870954dc1ac5290619e2947944458aaa1593854b14b137444ab4346e84cc2bc999d248d0d142296588a88a790d1664bcac8cb25a988e946c1565792f29210d5ac53d1b0b74cc6592f2567483a53357c545370af26e59c3f88b2c62aa29eb395946caf92f4c44c52d42c292858a19d232d212223842a40a7a6e58569099a16a48ab08f57caca6252cb125a0b525e2c4af94b42c55858a922b4b92523747082965085b8a5a36484ab2f68592d02dd0b52c5a52d26e4bd63063ca48ad0c6494a12c624d3760c999a2444bb4542143a4b52be5ecb78a4a72176aa88d95e1969081b4691454bc9195f2aa2ac4c50d2422bd110868b99d23451523e2849192152c149454b52964c5330b19762aca59334b48c91328c58c4a4a5032d1129226cb52b6534689311424f49a91d24a4a4a2939122275551114b4a59231560535112765ccb50a53844eca915e4e51b26648d0d2424646491349c15e49cb992b0af4a45b9925543f85985cc4493116c939532bd2d1310b65441ec5a8b328423850a425185f5311425343d8d1166294262648a510e29cb18b70b304d284ad94d14a4d8cb1731422948b3542cc57a8a02a48b4649e8e93544088c9925a8d095f18a5d44644594d2ea99859a721aa515250b70b70c952c8b272b185a83547b112908b912532414539119344af0b796e25e99839a961ec9912114d14d13126448899af639a324e4339962ea12124a3d95e0f64c9a72fe4cc7f4b40a12642442849916e688b928a4852d0b92d4999760b29aa4b45da6249416a5c92d32c548959d234490a2a2422c4929372aa1e44742ce142599631bc2d9534b44ecb105096610499979272264298891369ba62266262909a222a27227a4dc999592e69694b2e4928d12340af2d54b3a425a2f4589371720734b4b714e13657a621311752dd2d13119c4c51d09ea96908428a1262578e92ccc946d0b0b32429199a02cd971765a9965546294d1121e456a7228ca88850851220b34e4c68812d4ba9690ac953244b492354426e215392d244a220a505d9965a9654c49d054537272389691512144a94b25e2f6214919694f454ca32a50d0b54d416a4c5394744c82f4b295114698a4a2840ba94b27665a3213d57c8c94b2aa3753915a1231124e84a86f15a2c432d2f13e46cb532427265810a91931272658ad4648daa20b34649c952868a1132998cd05189c9923020c99229b93b2aa31a5553907927691a222764c4c92968d8919315242721665692312328d1b29254a1a21a3252523a2854513b2969688d90d25a334489110cb325290a7a1a21a54a2a14d14d09b5b4b516922456a664e4bb8ae85a4559372d52d15a8887b0a494d2c62b4bb94f434a593925a9180af2965cc9791f1962950d5845c48d89d29e3896a24c5085644fa2232c518a12ac58caf94b29e4744cd2324a51ca185aa5e286959624a440a2a266534ae992334989d216a46c46410a5756b13b534989752725149a9964945e51b15a29a15534a5a553514b1855545292978534b528a988564ba95d1524e4a294d2c45152f4ed111114a409d1b4a59961310772d4cb48c8d8911524e4449253250d22a93828a5a49497326652d271334bc445251333250d2324b4a1a26344096ac646cb5444938bb2664eca5913484d3)))
(br 103
(k 10 29 0x2ca11e4ed6f0ca4dc7f1729284ec7f18aa28594ad1cc4e82a47f05495a4945c8a74446592f4b4494204ae89ea4a4586195a1163986294913aa1a9618a25eaea3a25e14515a328930ad26e3984a9022ba5c8528a995a96a4a25227a50c27aa1aba58c830a62b4918931234fc13c575532c62b56f07925a26c298830ca4948531425e2e4c51530cb50cad474af12f0e212d5045051d0da6641bd8317d2442a4652b44949494a13a4582bc4f204bb0a914507d2d45ca3a2e625a5a85f4f417e1322bcb55942b52d3029281325a8af494a29812e64f4950c306322c39891524064a3a3992325a57996098aca2e52125e1864a8979215142d53d07311e6593a2860b522d532465284e857a860c60ee0c69691610a4b45b15e15ea1a4214a2bc2d99625a9198a28e1bc5b8a5a5a30cd5098a5a2461aa619432922944a89198a9ea220f62fc18c7f1962a61962a454caf4f42e4790b993e2b49e97e1af25ea994767c7307f06f1ccb107b07f0c918c8b2ca2bd831370b111632239aa613631ac627a06518a2953d1aa17ea089eb0611a4b4579624da460ba25416cb130d0d0525250911b328268a4632c318658ee5688b06515a92a5a4746ea420b51ba908861ba494530594a48c64746ea42c186592111d59452423c458968ee909652d4514114b523432c2e8a496e6a8a396b1024e82bcad16a2dc1ccd50cc2d496921142274430d10ee918968c3a8e494ac96b1022985a9450b54f4a51baa989684796a15a9089d12d354c30659490af2922e8b10f21f42748517e23461cb547452822d493554301f4c11492a4d52ea2465292125a2465695907958c9780ba5a95a26cc31ba888a282c59f1fc5f89d0792b20852fca0895ab24f5450732f20e6228a295e0cc304711fc1fc4b54512d6042a4cb29231aa60732fc58d5927ab484683287f26e282b48a98da9e858ca8a9231e08aa38a54b49e97e07f182c68af19658a4610a0fe46986869768d8319432222749e9611214e450c88a322c44c9b27093324e45466909)
(br 116
(br 133
(br 108
(k 8 16 0xb72d54108f0c12824843054914a47c234a08c1464b508f4c446ccd0a195a4844dd192841825a9194a5351b4d1334344750fa1772948514f2543346513a1dccb9850a68f25b45f45945754d286418a11374a4285352951914d17a166162528ca4dc2a6908b12822ccb4a3211e53c4654d0ca5044104e87b294d12d429446c5ca9e14a4e99332e1dc14aa69a22962329c9692be5058534c53d314944e4928b728e4a42e427d1b252262929a64cc27d4313357d15)
(br 105
(br 138
(k 10 17 0x2de17228eb7a565844ad0d086a9a4e5331654c449d3d0af2de256558a3a42242584559392de4087f21aa4894892a9e4f42986b13559c11a20d2926a32e5a8498a78bf2d46b11d35e90830c6b0863f8b7a66a4a962422044c4c787f0c92d4af0af474262a794759448453caf2cea5afa13157c949352665842bcbb9514ac4d50d31ec38cb17b17b4f42e49ea662d412f4a4849612a2368b92048693d29e21ac689e93ec084698f2563f88e92b31ace89ea42578499162d52b262d5a5213abf8908ee2e246885142256a6898a3a435650ad13e2de2bc5a97215e5f87f0bf0bf5fd1b11d15a558af8bf43549097a662664aca78a796a51d6f0499724a5270af1dc4f84f836a9ebd8b3a4265aaa172256588a390664459c9f284a794714f4c42e52b16122c2742742e52b2bc7760452c9e88d08d962c08c94944ac2ac5f8b12c215e5c8a56044a92614a11a544c08a68e25c52b0b94c42851d0a7a628daca181234529350815c4b29614340da5882343c8a90b91b54d2948d85c8af1862fd352e2162172528528b12a412b27ab096215e5c90212b316a795f2ad1d0a89728689a90d3244945f92b27a434b552413a1ccaf05792a5585491d11a2d4234cd1923785f02e9621625b8c90ab2944f14f18c4bc2c45295e1bc6d14705589e05d274af53c77161156334b793e2c24bd0d32d690750254a153d690da49c2fc9ca4209549d470b6852972b487f29e9a827c5354f4a49a8ab2b42bc51c9793a116484b0ad29399f2e43f89c85793e13a584570fe63ca7a962425585089f0a55245a47746d3d0a7ada5fc5c8771961fca3af61592c42949088d2e44bca7a6a474648ac9824749d1866346489397213a3f8979472ad7d1650c92bc6696746c1fca48cb2b2545294c41c4538bf0a715a63c5fa5214922c4f9562bc6582b4ab2543281ad4914e5c89d2d42acb092716728e4bccb31613a169254ab5bc15ebe89d3161fc711695245243f8b54a42de475690872fc368af2e52b17d0c90b619a578498c91b52f2a21065b4b0a6a2722bd5f0b94f4b2853d355241b4a785885895e5a99f0b896a97a52172594d198115f2c2594ae94d6452b16716f4bccb43573)
(k 9 21 0xae82e41d4a913a528428cb17f0a94ac9d05494a32d374cc4ccc285887513a26e57c2fd1b594a52ea2369a810aa48a11269ba962364a98214b2e69c94126a1d44a81525793a5043aaa690a3a0c28af15f595330b946caa81266893a08b2e48d9821b446c5789f04fa36608ab13a4294a8ea7a0b11722bc4292b172369022bc4e92b1492a5690af292908c0a665284aca52551d1124c5270ae91b1490a5aca4d4529752669ea4229293a3a544ad02ba9993a23660a3a4f414f2d54949c15e2fc63d492668ea4294811d3042fc932624bc5784e8ee2256508132d3329a8c8b997b13e5349984f49f11a2bc4c955060a9232d3717229a5596a84852414e4e89532ca505ca9a54cb50a48c0a965289107909a965294595810a9474855a43b8c595e2542bc9d46c13a2a49884e8a134422cb9236529410a9a3e32c578773241725292a90a4a0da1229e8b511f2ce5294724e9e8be83257d4c53514126ac593a98a9a504a38c916a49d5309ea9a9485353125eaaa4215527a4a52111a564a08c926a9c94f2564dc15ea984ad4d0bf4dd294cc09f484bf9374f51b0659691312e5350c11d41375ccc096524c4dc7513e11aa9a9a0b2a62a69352ac08932c5ca6a4ca120ea0ea9e8116999272849094a2662662046894a5c4a09094ac26649849a5622c4dc528851165cc2fd2b29e46c90aca32c32c9b93e0be5b98213e534908659372947b05789b95f24d331962a62bd214c48fa3a1311729385f8ab2944c51b0fe9299a19230410652c539252ca57857a5e4f49b94a23a2ca0fe60ad21a5490ee19624ca48535492da32415e27a5233424468854a92b2845935302428498854745bc1bcaf15f474cb29423a1fc9a89e99a498a894926a4285b16b19261cb792f32c5256330415eb28b29695b4594b490a304894cd0d))
(br 132
(k 9 22 0x15f13e23c13247825eb497a67d371229a8950c35542acb90954742d4ad0bd0bda3a6089116a5dca905aa922f42d54d3542444d49e96a8a88a8978a6ade26a458bf1371fcb506593a4545ea3a4c42346583f885284978bf16a4d48a98214d2925a93122a32cd54cc26c5588a8379661662dcb552c4bccb0ab0499562aa4cc4fa6e1cd4b08b2d422d632845f99a17a00ba9e94d504899495f4b797a13e264b92be172aa85542c54d524d5149454b503f94224c6599a938548304bd4dc2cc1a2978a128e182a4a6e29226e5a45241fd7f33e4bd3d0c153cbd5f45f4c6ae226ab28a48c129e0fe2cd372fc4dd591622965a4d513d454b513713e26c988bf3341420855a42b55b22aa496a53c4e93113d334335375540b318222c8ea929a8cd13a09f02e98256c49d352f42969a9661824d5732d456850a3a4c42f43b84f94226c2acbf3353d0b313122460952a0a3616e2ac608b10988a0a265596b23626a0a21745128e8d8a991b484588399824e4b50a08892ac854f44c55d13316aaf89aa3a5e8ad055a9a4749a87f1266685a83f99a29c4e8b10cd2aca10a18b51962e4ab0b72362e48e9628a82865aa9613a5982c4b52be4bd132564c4d516526a5542f5611514546698b16a0cd24c5a89797abe8a581ec7f50c4e92b0814c4599aa1811022f5332b64ad8704093325ea5b2608108516a5ea7a53c6a9315ec2fa4d46694352d411350b303d88f56cbd1362ac2f4830b35245ca7a3046a89ea2a040ab69e94f55417aa09332d698a365f89c93513516f1794d57315332cb2a9a1564493d09ca964d51d2662a660931464af)
(k 10 21 0x23c8d8939164cc49ccb2ca284127266184d50599228689d3243d8b11560b30a7166224a513a648ab16e09122d0d08b2e21924891a2c56912a27caf09984fa361924298f2be24e9588d97ea484587f1722dc4e84f962508bf833a4e658b7864aa2484508b4962142308564a79395bcb7133286c38234b758c9e84e8a6a5227d2714f46c434bf0a72e4af5540b3916af8b892724a5649a92909eae62724a4711662448b53c16f46c692665684f8b32fd4903386a8fea48152a79aa30d732aa56c46d2508b1865245f8b713e2c45ca865081aa568ac8a511a2bea7b1e07f0bd7329a5983d9621122d8648e606f32429e3f8652942b820ca723420cb911245850c8b2dc558434b714a4f85b42948b35453cb916e2ac4faca16e2c4952bd4b025215a5785297ec68648b967cbda9613d52d33454989692824dc4cc1fc578ad0bd16917a3f8295372ba3694915e5085789d14927d8d2f64cc2f54146d1d08d929325270172236a4a7a50c1712b5494a44a49552c958bf13a8a96926e5045e96a11d30aa5849ca58b94f44aabe2965688eaba236b28474a512a508a5a9a2d22e5350bd11b4d541052d1b17e5045c9294f48996a16a4c456d2907f2fd1548415e9984a5490a4a525dc2d52f27a579332caa5829d350bf26aa097715b22a53c2f448ad215ec08a5aee282604528d26485e8c94dc162a4a3a5951b43454c5aa32608af8bf0afa66266b28afb1e2beb983f8b7816d2f256c0ad2172554c8a662c6302afb3a0558e22dae6648aa838933324b52bc6242ac508ad9922524e4a396a578558b521a16d2b62547f2d21425a95eb98b6a7a0434bf1923f95e928a1a66a58cb0ab2de4c40bd2e613d24c6f2ac5b84993e0528af966499562244f9424582848b13a3fa96089b0225eb991626cc923e1562b649489865155294ab274458b352c3545289f1325044d93d2d4252294b522452c9e89b24c14a6a8494810fe4c5152822e626249a6a22a274890b324a2e4afa7a648a198b4ccaf052c9d1311dc3183fac61023d82047b22462c2e499a722242944516318c3692924c2d2ad84eada5995e5fa4222a1365e84845e9aa5cc449531725784f45a9555cc95925262a082545a9134a442898a422dc2cc3885f0b32e48989b08a9aa9295e1665f4a997a6485a996939370af0aeaf6988b309d0504428b663d5b25e51d211151369985986b1b4bf0554558b65f855a663c847541266468910908bd25e53c8a8af2ac3c88d52c0bf215650da9b890852921151242ad97a2dab283da4a4a48a96a17a15e9e85ea9e4a4429151214c4929373242448a8578bf017d5b22a578672242fcac92f5545057f1724953d09d4dca146ccd))))
(br 108
(k 10 20 0x23ca52321a646c2e45995b4849f14d0754644f52930c4854129e18246899065a7e8882965696d14a9491114b14e8c8b69210ad4453712915a5c89094946d6308d9a6938284aea7aac88c94d13d1328d93f29e50c15a5b83298627e5353d15b51d3708d0752b49e89ea2250cb942457c908b70850a52741ecc702f8a72da42aca14a9b85297b2d617c65464242504588c1464274b72224fc6355924e16e2324dd212b650c2dc8891a4fc27e5ba660f693a120b35b51b2d42e6282132908a54f4b52c226ea789ba2250c8f8b5a6229e4dc8487129611e908c12622d6b084796120463a329a97a21211e11a2a45693e29e4a84f932166529421e44d42825993748c568b717a4c42dd095344a49ea2226e46c24e9e893a4216668a5213227a2dcbd4244f55d0aca7a29aa794324e5751109f8ae26e4848f1211214f51b1212e412a91a5235213f4dd4f445352d4cd02dccb054c8b2dc4e88c9962da2da65a7a0b74643f9a24183298606530c4c4b70b12748d8a793d13a5f4b90a7186689a60b7464698de529410a730c652a6698d109112930ccb19a2b24a4b30c35dc3347b09e9a65c827cd32c4a5137052a6e4f8698f648453d191370ca4aa6a0932cc9484f972a081093a5081955916e5dc1064581e54d52c1ed2311116227a1e46d5ac1e4409668c848c5b9066897a2b2484888ac9a649ca097716f0c326a0f65e8b313aa08a10d32942229b83fabe5042f5232c54f1392522baac8bd14b5049a8a0a4e06d6045894214a4dc69935282265212229e823c94a9613ea1927088aee32c9e94d4dc274948f630a4f4b684faeea982f4a527ab4894a468c85386d27e23c14a4796e1624a51b0a31ec2748d97a177294b3344b54942349a86683b94d11b2b466a9259c26a5688931e51d5b48c46c2c48d96a9e8525350b5162a5a9e26a20452a3e4c429c2b69fa52a185c8c313e1725b8948b718615aa5847d8b2548b08b07b29494b5609e94a4585b66c1824989f08b2625bad62520872e4a516227cb503d972bd847c5386f11227ca532c27e5a8572462e6a58c328e2962f22b443a7a59ca394e8d85689f2de29e2b49e8a15cc919472be46c2c45694d252a598e69a2a13150cb18b5a6646c56c5e8a715a2e46688b09ba9e4cca1b1646d3505aa6a6595f08103aad64f97b0a552c27cb518b244548ad08b24c4e8b109f3042b47b0c12d62964594e11114e23c62c91296618b515d2c4cb464dd)
(br 132
(br 138
(br 105
(k 9 21 0x1430c1142c097317f24613693a922929e886a7231e97860a5a2d624c63d2f1654ac52ca4a464b42caa49690da6042e5435252b0655344498e46d6b2622aa8685552b15550d890cb0cb292aa967095aaa5bae211b5244cd4d0852e46325414212a558559524f54718b48c1751b042a36b88b70cb25a25a91a1a5a868549086a924c4558c75c4c492d2b4b10811825c4a899a10d5cd7d05713e16d594868d22564f5890210d24345c96b312318498390b51a4b589699a16a28896b121b86191b15a334144b91342b4292869892362e424c3930424dc105fc695ad5116b11b2924f85c96e2925585b8cd1523085c8632845111b0c15ad710610512844d2345ac318af2ca9884982ad73292b59029a85a8b5a362ac18c9509529250c21c388c9a9250cc70c75744085449598e56895a360a898e368750fa214524771029e9625f4b0829ea48a48b552c8d9672560ee9c89792b4f4b10b5544b0a1a16250c18c1969e9622044a98e5f425e58955434b0a9a0b51d45099aac8534b11733044cc194959495542698e07518431cc11620da4cd8b2e40b9182a48b12b24cc32ea4aaa2c2a5a5626d6f14929e4d4a597346c24c2dcaf0a792b16c4ad7929a28c2053528652d490930a3524c1063a9252c60a5a568a498117250cc58750fe3048d99a8e8538ab0fe22c29c5f861a3616a558234ab2dcad04f89316e5685aade2aca10bf13e57cb796227a4ac6189a95606f2ac1785b0691124f83f8632044ac1796219750caa845a92a695a28e57ca19526382f8b70ab1165a8fa13d2d4be84f97e4283a8b12fe48c5ec5a89357c24cbf2e415e1465c9261fc8d89f33511)
(k 10 22 0x2542bc658811aa5253309228c598509512e4b48ad097a6a093284388b4a9250d1d09d1843589aaa20b63a8289aa668548d51962844e8ad24428c2a2658a32bcb116d03489aadaa792b0912b49ea925342242dcb10b72745395903f9221c4538b1354af09f86a2e49e88b0b74d4cb09f1622a45b9422e25244f42de578c74449994b4ac26c5bafa162b282dd0d53418e9e94d13a13e5351111129ab897d49c534304292a69625797d11b31aa48952b62e4a89434aca793f2c2534be93d444304588c6a22b291a16e53539554b518118132e9983dae6222358579461fc2e40b91c44e9262acc713328d2b13611d5a4998b499a19a5c9670c7354a88a68d527abe98b56c4c4ad89ea66525930669561fc2b25096156c334d5088a62be8cda1a10a4457b4fc1363fac611a11e498468812841fc8e8b5236a4844847926578478a908d2e25645ba1a2b46085796a588588890af274518a499a6aa961520b95948e9492b22cab0a66312256b88a4a3a63899a7a296518434b14fc5b48e93d2a28d88da6225611a4f51b4445653913321a2c4a19111334f54d554bf05181a4c7234342cc94d23a3a94213315e2543b8a323c5684692731cb11352d64cc9398232a162af92726a6a828454a3a3056104583f98e2ccb50b5234164cd1829e89d02355b2c25749c8b58ba1bc152bea9e11aa48ae86595253ca49566a8638584ab2545f88508f2b458a22988b082a4b519a2be45a6613122cd516f1164e8c109329e2968e89d0a395d2dcb10934d46a95e1160952c49a9494cc7f0d5266182be94615a1fc458911862222c4b51463342c4d513a9382a43fabe0acb22584a944423454a3a066d1153cb99692ba56c489590baadea4b220935acc12729a89a95f6240de9a949059ae6a38a4abe9398e9585243a8b10b12345a4b72aac898902a5472ba56ca593512a31d9119ab2858b823123882d4b16c43262965b962ac8322bc949312469c12be6845a98226631cc98d560416a3785d15ab0a1a96832c5598e0ab31e63af613e445651834fc4fcd529626622232c5acad98e304acac211ecc8ad89f33431c3f863a4e52d8b09f9274445897205b48d4445b55131c444b90ad2a4608cd46c5845a9810ad5444084189696a588cd3554902059931cc584099b069235491aa19aa885bae214649c1d51b59c664a1863a4ea7a6a1720cc8b670c16cd58f6af87309cabe1728885fa86bd99329e6386394930e6aa561823346389992b04691e17c4f94917e1e4a324c2d53f03aa6a274594609623b8b584cc638a7a7e5894b19ab28609221793057d07518e335592c2968348932042e427cc1054a7e4cc51962162ac90a1622a22c4b52ca2a45f8b90b5214668773544cccb43523))
(br 88
(k 10 24 0xaa854a3216f24ea6941152a48aa8ee0af5356509d2145487f29623c49cb727e5a8851822545785f8c397b05f4ac9f96a1525581fc938af17c9516edf817c344b524edf8a916e4e8368a916e6982d93f26e57c3548f0a79530be57cb50a923ca317e1565788c88d16e2a49d64c2243447b27e48ca14b455496aba08d09198e2844e8ab2baaa8bf2965d45544a87f34c284851aa9695a26e4642d42de2f95e15f2322f96b256638398b52844d8a94b44654b149149262136419191aa9686394293817c5995b1364fd2d23264c5d46a89259c54aba46cbd04b59317e6081d52d56ca6896a6e0a923d2311925ab785e8ad8b58a58ea6fd6d15b5552d4fc2ca2bca92728d85495f0a948c0be46a5a17a4b51931d0d1392622324dcad9312f46584dca3a9a46431d4114634c2465d4bd46c95852434d4148d650b9a46658af00e54d51d3943415252427547354508d31492d4624ca8da05a90a9191a0a393a5c4d5312c78b690d5acae86a95aaa8246b2a822ea9b93924c29a5796e4455123a0ba1495345553151c8c85a8959191191954442ac9ba565a9122742d53f06d2324ac5f85f35410a5e8a912631c3a8b74c52d02a5313545f96527e16a24ea6a9213a8ca4613a13a398c73040ea698c70c72844b44d97a444ad1752ca10a4986096530a4e82348918234c9502349517a204c12b44b48c9aa26e9fa3a0da1652249699351c1b49fad62962d69f92b14d32cb70815dc4989f817d65214a69490bf25aaa89516716b17cd316e15e51c968cb2d4c1081126ad85e8b295232c2a25f8d515a5c54917f1962f5190c9aca9682daa4a3617e5594b2b632d410ab2ca2f4969372d626c65a7e91a1a9984fcb494151c2de1b4b52dc9b8344d69951b456d492ca2ca3e85a8d12741a2174b5214aeab2141214930b71a688849828465aaa2bc9d2925951d0c132a34ca6975056d592bc2bd470d316e6588503aa7e554c29772b69696a2aa126baa3a08d232428b7594182ad92d12d236bf84e8af32c534d31944b4ba94d29256a1a0ba1ec4482ac9d2bc42831d19136608508578579564684297eba8464af18e15e428750c72fd8511104dd51444732be50c8c8545372be0e651d190e41fc850af52c4fc1c8a3a9a9385793f07f26c8d89fa4e13e26cc1174b52f53d)
(k 10 25 0xaf2b42bc234612f41565084497e4b42f413650d65284234ab1944c8353340c70bd3344c8cb232b28b915a3288105caaa8e88a14117e66840942102568d108d2325e90a26e4b4554a123228c7512718e1192f4a11022964644645b8b95046891a4dc2824dc658854746689f25aaa8428652fcc102dd412642a28d89b2320fe968b69372369c8a18b71160a11cc8dada32d4b06b0bf1a226c7f13c4e432d1931c26caf2f428e5ac9582848316e104a6a8217c57c5bd7f464a58a3a4214d2d216ea09422cc2cada2366897a17a4c8b949c15f136609592725e8ac9a22bc5c8cb12216e24499434b501828e9a62824452d2b4508a591b08d26e4d4c710a10a5797a08d214508ab16e4e8a48638d10adade2caa58c71664f8448c12dc5784fa4e9a888a5a0a1112b78850851ec1ec48435916a58b301b54d52c3d9731669384e9a20b71596241f89a26c688730aa2bc9a98211a11230459a6a1355052707f5648889b46cbd2d407b31c558af23211a5aa5a46c26a2369b98e52c28263a4e2b6429231372366088d95217b31c9b8ab18252d2d11b0b52342d47925a20c4d95e5e849c2e69394b0b546c104af0a6a4e304428ea9e97a254408ad1325549d04b52326e57d630b514148d1b11b5bc0c157ca352c4645a95e8682ac2acb52463052d12d4f48d9a614d1066385e8c70a35246ad1b2d43026388315226c51a3205f0de6395614b2d40de67c7b31cb789b0b549c31c831552ad2d12d09a9272c24b54b22650d4d0834c42d49b0b556c5251b2bcd551ca70ab10a2864f5112ee434508af0b52a4ad8b918230c4c89b8548548ea2148915611211257c5792f2824b53d2924640fd0d2d4284534b526a4b4c12f432c459651a64645588d04497a4b5354741822345b8ab29a969492b417a2dd2d4c42d42341565e92d2254d2ee112ad919262204d515b1362ac17a86abe2aa0b51fd5f18e52431ccb35411e59c65b4a6dcafa6a9184dc28655863a6e4f4428af0852fc215192249888c8baa6e6097a48caa8608730bf18e18e5bca90c212a9b8852f42622bc9789892a4d4bd24655a5a03097a578c70568daa685e83a956544488a3196ad8a69a22e415a5f82a55f2f52305951d25e6988117a12d235350af20c23426c834641fd2312b2fcc14341523f88f056a6e14696abe4bc5784498e16f34cb90a4a6e26c428c59725f8474c10ea2645e8608da1949b92d0f256d0d09aa1a234a48c748c282869492ac2bea6a62669264fc2d6da95f32a9e89bab259c5ad852b65a868a5648cb6854a621948c8cd10a25448c8e848cd55545a82dc8c97a204988c14f44dc9199a6580731a24e4534c493f304bd0e25a8771260bd2d4af2e22159d23a86818e5e89353417caa8892561122bd1d2ac5345e95916e2644991d2564dcbf1851aa8c8254bd0b72bc46a1a0a68235232d620a1a21a6897a10d2f56d10d2bca39212b2264aa96a0bd2825646896a1dc8e8cd1262bc182c28ab2153d0950890953051d27a12a2566096e2145a84f4c10ca96aa691911248c5498519a5e942c089e851d410d10652be5e8b72fc890892425a9190bf92f27e5e8bf2aa07546424c552368e8418bf0d25350d304335311470cb19a46d7f11b59cad93116a918988af0cb554d55944fc5f95f0579362a426c6908b2ac4389b96e1424695513753422c6692b3548c91219a16d594aa8d51a24685e96e0af4c51917c2aa2dc892568e83548d16a48c498b70b51525e85ba3a0ea2d55930a2546d0b7050aca4642be4bd1911a4183996a262c297a2b40a324c4d8b70fc5688d17e2151d3052d27533)))
(br 134
(br 138
(br 105
(k 10 20 0x22429c8d12f2664e4a48a7112528cd09589f295592d426c29c890692d45b48d06d294c91590968d2948348a70b38c48c34b4694d4578cb0a71125596a09f2d47912627e20cb58a71265482d469275610ac94d1c41632b46914a3345ca5214e6483247111a2a4569262c65649a96d096a7e548ea605910234b508914a648e20e29487514916a20d350cd1444111f14e2b215e6558f12a648bf13d15a0c2214c317ea484988315e5485dca492f24ccd01924e95e235710952b430ca517e0c315e41952b98b90c91261861d46684d94e8f8bf0a725257c325892fa564a695e0932ac324a30da0da539721f447c334b695e2dc5f93a214534428af295812042e428c5c8450fe18e4ea5212b27c3186d0f22242b2949865a8919350de0e44d5892fa5944e8932342346695202bc4da525592b177564b51c44a43d89f294584b289488fa6a1654a452d355254f1290c327259cb55b416a2a4cb53448c2525ac750932353529a26a5944d5492956317311f2ee594a52522529685a996ac8a2a885182949a91652c8d04994a4d85d08b08d4d44d84d94a2523d8d211a1fc2dd3519a2d652d291fccd91b5244e894972224294a703da6abfa9e14924cc58a50a547c810336a792b544998a4a7e94b021495ac5258b0f62e657d1f2f64aca58cb5344b4295490c310618646d492342759b1736244b48fa5e32cc912912d25248cafa665f4a8899b3e13331a3faca1754ccaf9612a25f49e89214919699a9a1922caa6af614a14a4d8bf0c930c9188f93e5a8469492a248c325290b5a529684f996214c75dcc11492722ca17ea4a66156978b594d1734a49ca7e1562d47b1395ec2d4368a517212632a9693928d4b0931251654ac8d95e0694a54909310a91824d295cc4fc2ad7329a8f8b08d1a5296a9e0cb48cb588f8b094d0b748d492be9995d18354452c91a4a2e6978c796b0b55c42d5954e44cc5c5393242d6a58a7a7e574aa9952925452d0cd9363264fc99ad60d691857b1629e3d85c8b52ad295b4554a593f25a2c647c9f94b12d4cd490528cb2d4a48c72f623e99865a96a688f92d5442929f8a8a5a4bc99aca35625431cb932a2565b45c91a12a3f85c95a05a5a84ac8d19652a52bb8a48cb17313947cb2af614a2feaa8fe19111f1b4a5173274a3048c0a93a1963a949554568948ad144c715113a0ca4a93d0f41dc27e52c7705f4f452ccb2741dca904993a30c610c314e6ad8d0bf993254850bf13a0da5b95a27a494c703496e30ca34b424c4b43f91f13623e4180a83688a4993a634318890e211f18417c9d2042744998e0da5fc9507f15e28c9c94a6486ad2307219248c53afe2d6a68618c925eca81a96e23e52896848cc710a6588913627c47c4da9224653a7a15e1a44294b14a0b6918ae93e5cc2a51f28cb5564b1)
(k 10 23 0x4fccb0b12e25b485099aee4985b48d0b691a58a5a0d54b448d352f657cb8a9e16212d14d5b5511512464881a52d252b09712354b04f846d4f15246a463789f93d26aac82b453d5f0895b44e91a11a6a9590914d412f2c48d0a890a16c27ccb15e6a848a6a162ac9525585882746048d2c48529a4a45c82343d962578122a585530262cc485cada5ec8d0c64d4930b1354bf14b11a302162969735dc24458ab213a12246846962b6824c57ae253d3532452413646cbfa9e2c647ca493d09b4fc29eb298b52c2151b26632d2323458c524bf0a4ac694aaa0bf58c658ca07f13348c24699926468f217e17e638de20c18e9793325608d5452311b17e2bc4594a17e14948cc74a57702c2e89225246556302fac6de91a6a4c09770f214f296a889b16e29e525b133e654c593317e2542dea7b0211656c5395158d290b120d2d08f97315558cca89d57c9a9892e253c5b8618afac62c4c09770afb2ac48234b12dd49324c1151028a6a4989d2522a26a8295511335241dc4d92247cbf1511292b2a5aaa2aa2458109b13e2dc2ca499560e23482ad1f2943c84d8ab2525a4d519691822c0ae548912364fc30a6a4cc5446a97e3a855b023023c848a52968529820af17e2e463891156af8ac93533624469026d735c460a5e1360812bd713545b992668a58b193f0c31a57131a564548b116ea58919355b54f0b70821ac418b695952c5389558426aa59920b711a9a94d0913546495a2d60d246c5ba9e4cc9b14b2462c426d3f1352143253913f4955f14f5a41d4568b15544cc6a89fab22a29a97e1122944f8d517714a0914d54b1fcb08b12aa0911626485cd6d52c244a5a6a12b57cbb9821924ad8123414e648b115b2664ad5f18c57c3188d0f627c948b11aa4d829ea589fab626c2586f4a452d2527a564b492b14f4d44acacabea882c54b1814cc52c99a565b8ac83f9aa274528449665f95e2661362c22a4b8a66161144369811732c4b49592e2304a309f9624a85ac4da7e4fa4622c12b5a4a493d4cc4ac6d27e64811a488c1162648b72a24fcaf47c4d40e22dc61ab2a58ac8a5962654c598131c99858857992b6829d772da9199635a29e5dc28e468c909b0b753cb132a266488bf5b52906489f86107228ca90a326c06d4fc5494652cb715f16e46d3d2c409c638af08909526cc90de27e5b92203931c51aa22a22c25456d4a5590a7a52252bb9822be304d09693125b40c2b68638e22dc6485b9829482b8c911a62caf8a2be83496308d05847530c6917e308668e204e1bc30cb70b723491195122608c94d415f33419a38b424d44f5895442daa889b26a33458d91038ac65dd891a4ca8105616041fc348511234a4136b6a6a246b194713d3242146582111a654a92444a45452327a252ca8c92c4d54b4b5))
(br 141
(k 9 21 0xbd1a625a26c5ea7a5b4ad86093d54410a9e9590bd266a88c931c4f4698a90e2204af0b19394cd4702bd3326a6096d0c12a431d6516903f53c22452aca0c94f52d0a52bcd313313d26a60ab60c11332b269afe18e5654f1332965789aadea885fd690b516f15a2bd511526994f1512ccada2229e0af2d44dd4f18248cc71922acb7a8e538999110888bf0611fc53c8d07263c4f8f620c8509128c11a428c69195d2720bd48cac9111112b2ae98108d0ab2149d2729f85f88892d172469661812745b4852722d410a5589196aac8b918144471544112a38969663264fd11042aa2222418cb95656c5e89691117aa3a46548548919550b1a925292d08508d295655446491d3042149c949149304968609772224b4b512d1d42b2504469552462e53f09193ab28445772b24949c94b2465294f13f5244fcaf1654b42eeb2982a88bf97714a54cb79411512829f91d2723053334cb102a4a8a66564bd13d5942a5470c94b4cd)
(k 10 19 0x9b0c2a8224627e5e956305332fa5643042b4ab4d42fd111aa1353040919264a8d54cc9fa82444599922d456c4f83187b1892d5350f226c4d4c914117e4fc608199925b8519332ac26c6493a9485b89aa52252a59473742dc0fe51899956505232de16a136448cb32215668a7e1bc2ac790892fc26c504a33241929f91616a3249f95e13532458d3327e608b29ba8f84d4ac97b1494a4b2955149545630c5ac6a088f832d494a4bd92b64c222af8b5a9e9e82c4bf12953caf81252fcb12be52465b2e2b465ca71594ac9a93d5454b032cc92d648d29312192ac8948fe2b2524a796d0c096d1d56f15915964ca7a7a2d63f8ac894b0ae99252c427ccb84a8c293a948d102b962568cd152b2852c52d3d4dcbd99716f5fcb69121975dca79630fe29ecdb7e0d61ec4587f37604aaf6559121b466c649362f65252315915313d2c2ac93a65a3e9f8302a89625f40fa5aa822549a84693727e29e274538b12d42c4a78ca2922458112a192668cb4a45242524d48b19114e4d84d962b18cb2568f82348f8fa1a4488cd2fa5440b1244954a432816a34a52aa88504a865b2658acabb9822b25d4aa98509e86d13712aca9b524a648468cd48c4fca0a6a282282649910c96044d4911d4504c147c4d56513554488ad219617cb294109f99252ca8965162204890a48753254d08b0b118429d5d1525944284484da7e618cd444224534950be498a489baa22a2b59670ab3345449eabe52d2312d186524b58cb10211a4bc3f92623e3284d96212ab28c28b29625d46190a6088888f99a32ea49610b15343344a44f2742ba978cd22254c46ad2252534c116919a5244651121422cbf96b2c2344a68a6a96a88978af2521fc5f82797130a8f9494e429a8f9a1232524ca813cbf15e888932a4a5047c4db1634226d7b2d6608ab14d13604e1862f92f15e52ad20bf8d662c5fd6b5a415e539363025fcb0a9a448554a51822fe9a85289b112a894d6141532922bcab29410a3589b224e588b06b2d25356b16b304544b3af6bb81ad6b15e26ca48cda3e9f84d8ab23e13754447d492826682a4b51920da3a85599a2ca505b513f72c3043351f2058105293627e558559625048548d630b5a520ee6497b2824d42de544b48da15ea5a9a14b1b4430b106d1112a54d272288a89262bcb29112a25dca91353025a89a94112a2d52d10a28223ea693a26a5ad3f1551814e4812242ac5449491227ebb91133454ca585454b0cb57cb78c95342a4b89392966046492926a8c868aaa0912c2978468a2302388c91a2544619115a45c45552957452426ccb4fca508515210a2d25485493a468a50ab2d61fc26cbf5442aa52442b02282548cb2d42d6a893f28232ccd29691ada2aa29a584a919a4d44284e8669962144fcb114e24c5f27205793a47c3a87f204214b107123e6685791f4e4334d12942fe8f9370ae94d2aa54c8b62c24d6b09e94124c5546109eaca42a5613a4dd4b05493522c4294e23e214b104e94a29c5889aa3e17221c9f93518e29c5f093334cb3051d4ccd3)))
(br 96
(k 6 19 0x2bc4fc2f52d26e3246ea2626d2109aa429c91947c6392705b8508aa8954b4cd0618c914aa58458af19266a6a13e25a3249199a4bd2705aca5a4e9698e375131432de49c529194749fa522c46985ba6646c9e915)
(br 141
(k 8 27 0x4dc27c639311272622aa544a39a648cb1127254ad9294b4528649491725b45b4b1a9227d232e6324968a38c596b27a63aaa24e58c5f9732ce5195b1511232daa4a9e13e31ca7a561e44ac8b0b125a488619521a65795a14712d5646995126a959731492aab395b12d4cc5cd3f0ab292a785655126a26669a7a05ca7a51d510ad49c698a948c4fc5cd4f266bb86495558cb50bf0b49024ccb125632425669858d4955427d232d45245a95214908b29c9a8b12d4af29429e6489582fa7e4ccbe8528c95ccd313f25449c69a5a98a2a054a6e48c4cd314b45a53527e5e8dd4440c908d56ca39330a48d32ac468ad93e31264a4614a53c64a568a8d12822da9888517a3a955242474929373342a49d)
(br 138
(k 10 22 0x27e5999257c3249313e12b2622352d2ac2ad23022a46192b68ab0b9a6211a30c508ab4ac53ca74b4b10b108b324b90a791a4f49992b0c39311ac16c619162acc90ab25a9f8ac96d15650855a4656827a96ada27ea48b92fc2ac4d4a492324a13e4d4468c92e422c47c892ac58a7e17e57c58cc907348c29cb94cc2deb193d2464ac998bf1fc11e172959690b957d6f13f5f4a1832cb932450ca4ac228691a4e29215128d3f26a50cae9870cb18762cb5a4e28eb793325a948af828e9594f266549490a94fc45ab260424a9689fa92a88b59331164ad3d1872e65a43395f2ba53c55491af622c5393350c4b53515112b4b4918a4a7e468a89431234fc9989294f2a29684f94327e4cc90abe06922c8d17b30c50ca792325657cc95dc22c10658a5a2be9f865a4606922cc912b30d2731cb50b109691a2845395a12a15a564a895d25a9485388308d0fe2443196211a3787b07f0f64f98e11a5c96a1160b74b4952ac2aca505896a5f95e1422b44f97322c258458b623c3187317b48c3587b31c5b8a510205a9362b5492864c448d5b1164ad2905596f4cc5dc5199223e2529991627c594348478439565097707e28c5c87b12d27c19c7f1920fe5998e2d656c998b79334ac9e8ad26a15a624c92bc4b4166b998e2045c92908d48c3d9bf1429392608d12225a558b90f215e3f92924c4cca327e5f85c92d17b17b0bf57d2b17b2ac9f94331c9482dcb92522f6234a793f13d24cc70bf5b5230c712ab785591612328c5596f116b189689eade4a431c8f87f14626c94a462953306658931653c690a34a44a57717708b16a4692b31cc90a4923286c482352d27d271d4cd01541881894e1d435abe554278498de5c93f16e2246187f0a70b906d1fc429622ac4490227c5a4524ab11627e16d5a49f955156408b7a52618c9afe2662425b94e23e2da948850c61b4b79921694acbf17b14d25a51d332b21569193f24e08d22c4f89f95629d430af2de9584ad934c4c70a315e1e43b85191611a22d3319910a498bd87948422c6d2e4ad0c317b2565c8b12d614a4d82299615e5592d2fa25663952095962638b71292564f8b986198e4b45682b4458654a4bd96f24a47c1fc9aa564f8d224e13e16c58ad64ac2bccb1041681949f2ba5287d0a71366041a414e1893eac8539120d26386b05747d524b105a1125295606d22c528a117e0349162c252abe2bca71865c8224ab18e0892ac6189686d0fa588b9564529525a85186245289b08d2a51f0de5586055f0f2234b797303488d22c62c7715e5586d24c2e42e4931cc4f85dcc59265a44699b13e4087f14303f96b4fc5b44fade2e649a9232c1fd3124a4b52901ec712ac65822ca314324c989721fd7d334d3)
(k 9 23 0x48429d4d2925749193127e08931ea59af2e6568cb0a6a965ccd50c7a9691a4e246a19314a44656514356c0daac82cd270ad48d2910a4bd511271512c4bd0ab1211270892bca496a948930a716a29648cbf9372b65bc9c912968bd0ab4649fa6a0da1961969096b1564acada8e48c9f8a5a5a92889844d354a4a49431521fc4992512505aa82464648468b9a3208c96a65aa214d2d52b0a397a9284acb5254bc89595a9696225a9a829a89a5a94a4e888b6a7a054a5a2869aa422c53314b4740c74b51124e2bc9c8ad8b709f15e2dc3129089f11a15ea88d152c324c74b435413e2954b1fc3184f84fa426388d28650818c8b15e658aa8c903fa9a9694126248cb9a4e0b72b6a58c714b49cbb8a526216e9b8638a348c1fc2ccc724e2bd2112f15e558dd24d1327e13728212916e62d4d19654ca09370568af129484c5ac65ec931ba96a2614a88856cb51922845f97b12d2bc9589b1fc055a5a89ac69c83fa7e8f88fa7a2561230b7a7a4ac9b94d0a096e6e9514b43746d0dd4d41941a577294295274449785ba3a498894cc2e65742dc4889398e53c8f88d4b44d93f4a44a4408ab1923743258511f3548ea4206aa42a69312ca4b5470898908dd1dca78bf1a226d1f18e52c93a4a4cc9e93a6682424482441b54749c94a4a564bb9232d49e85485486598e0cb4aca9895a6ea68a69371ec9e84d89e9969f92309b8d622431c7b136568568548ad1429f8af2acb108913322c4d8ab14d26e1524495a1164285493d2344cd3129c28e0ad5bd372d4b69550cb4f491a5214724654c9f89f9a22c6b29624f5254b4574938b915224e9288115a5289b88f93705fa462e41525594a4c494a6613753490aa22669a9260fe92894a5a14a9393f334d3))))))))
(br 112
(br 108
(k 9 18 0x8c82d887232a28a295a0378f63c88b2541f4b544446cc116252c31a2bea29514446085a96252d4305d5a956c56c8d95f634a58b118d2b6a183793b4c491a420ca4c45aac214f56cac84c8ad2942365186f15a9e86154332c3253903dada14a48c90b0a11b1ec57ca52460dea78c293e9e81648d12abba2211b31a909822425144455b112b285389f14b2a6304a515a14f51523145444b0890aca25248d7746429ccb1269184fa6e1e4a4865a720b24f48c9462548994b2ca09515a5dd114a4b6a7e6289081314a511059254a28c51192b44e97a4dc314a0a4228cb0a7a2429c8ba94b24250cb0996ae8478c313127c4f4484ad93d0b50a546498a525691b132a185dcb285395a8c89911b56c9198a2861869f9772b646ccb032d3f28c4386d17a16a89ac20c50c35e4b2923464a89294e40bd2ba4aa7a1c4b0919023cbd29c52a2617a5c82e84492a44c4f4a53142d4194c513e5684a88d98a2e4b683d95a294448c928c15aad93d0c56152144535)
(br 105
(br 144
(k 9 17 0x2362e45e89ba4a1264493f1371722748e92f2362dc9a9272b4494125594654c4494931162744095a5242b4a2a3a6085c8c110c194b69491441965e931135194892ec0a24b4ad12a5381271b4994c4574969451722b52522223a6085894e5a84b42f2528c0a7e9ba4a50c2929685aa4a4741bcbd13160d1b04a9450a516e1f450cad27c4e496977262a991d19432c2b5430cb4dc730b5204a725a2d48d9492d2368549820b1494a51022628e88891209b13c5146f0934945155f22216e57857a6e5e9761315949889f46c46ca527e5e89911b2b446d1d1654e42f44982f49350c9d852a5a6084a82f89f2f4528ad14f46c3053915e6593a9e829d3f2222dc2ea4446886595a2dd3d2aa1734d4c091113d13a1c44f5752945a8ba86187b2229aa7ea185689e9494fcb19555149797a22229646c5d4bd36227a8894a2ea5a8345114fd2d0a19371265e95a2745151b2729e83aa921c45a8b912a608b98c28a5a5e61d550b52e42554909546c6a5394752902a6b295a25432d5f2761722fc0de2f49f1ccc11450f65a8194afa8a2bc1265c89f614a549424e0e6a9a4a4a44eaea26214a5c82b2244ad494ae98227440860a52978568b90954c41626096a8e856912858dd)
(k 10 24 0x5142cab489f93117e594a3a8a5e8b596915d4a44f42dc2a5291762f427ccb216b48854bc4f4948f64941221225e89507b3124e9961221b4448a3214564449292d2568b7544a28978948cb1355449d04f4cb292b488528a226585510be8da9285894654a6209f32c13e65a5e09f1269e88529c4f4b1048a5e292192b0a8a8582a817ab48aa4883b92a1b4b2a52296254538b12a2514a315d2a2515253050d1252d40fab08a582aa4f56b275450755852909d146538b08a72d45f8aa8b5252434b109d2ec1260f6b096b0792f465a8a2c50b1471961969789784a52f1d41d53d0ad2c42f4b510a4e89784599610a868b91291c42f1293242d50b05399624c8592a16a2142e4954e5694744f44954510b2520c14f428a9e9695844c4a48c142ccb060ac2428b08b0a7a51824d292162bc584912b427a6596e113584a496514615e13a52c48996ae8b08b5a16a28ad0539962c4a29712ca1b49d82c4cb4f451837976608568c12152f1315fc614525314950d13d4d49c85c96a5289e8b9045a5e0931b485929125584730ca0ba25e3a88515d5949d0a32e4a28aa8a514542c4e54724acc8a3a6a5682753d1764a44944a49f2942522688592913a5149f12516c13d6130413a608ee4c430415a3045bd0b11442d49274b08859721649aa725a85a94709e93a24ca516e51416a42ca54a4d108509fa52594a393d28a6081bd4f09d1624f89489d4fc52c9f945584cb060a16bf892852a525b85949d09e98229e528c88cb52c53d494a44a44ea7e0da5ca5e5e88988988c9512264c4aa95a0a92b4275132141b42e96a51cc109d2622b4b70b12f41624f91309d2a228ca3a622bccb0ad0b95ac8c8b74bd1d09e8a296a3285a8c3196214731721a21821454f4a89372b43045f9135a44f4b51134c47314a2a25c97628a14a27a449221ec4fc6d05e85f922528650e64fc5c89f9525689b89314515a448b93042945494e16e2b43d8c12d529444224dd0650bb52426c5886096e1624194a26e448c35bccb82d8b72ec5a45195e146468b48c12f52f05893713a9795a1161761629f8b64dcb488709794a4e8584a910e49824a926582fc584a49624f4c126aa884c4608a54f4b19690cb4645ca2211a09d4fc568488b7294445310b714a60a7a5382c4c1146182aa8ce8ad14b15216260ac20cb24ca30da1fca5091182ba86083d94a5b82aa16f554c11942f44e86d1d56905b82e9824e8b48d61b413a2b86b28c634488c105727c1aca92c432c5ac5b2ec21ca72952f0ae94a2dea99372c61221fc5196317e4dcac83aaea9f85cca9adeaa8b4aa2888555114d529058982162568931591ecc28a74944a42a65f8ad24e4dc3d89d95332ca2a622442bc2766587b11629d2f17ebb8b39372a6b485d8ad1522ea494b112507b27c4956b44c1953d04689127ccb04584b52492852a6e31a9d85fa822d6a2a5e6084bcb2969214115450aa1d4aa8a52250b4352d0951494a425e5d43293a2142ea4a856897983275510ba58a6211127e17e949652f44ea6a0cd9654c4255491310af0951a2a48a12dcb106d2ed1d0b151ca296a28a0cb15e4e8a12543048884dd3f262a297a176475350a129412a2c494a62524c296926e17a6093f2d53d010e5292f17e8883991227a4743f9825d82dd3126a51cb10c12752d1ba17a27c2a258a629284ac5b31a4d46346d13a1529f8a312209f8da5484695a1622dc9893a1fc2243c8b7244bb05b84689563cb130a5144e8a330432c5885184ea6e5495913f1824c4c91592221ac8916909d2f4608359964a8988956444b47f0a50b4b065bc52961274ba93f222a484e93f2620ca6084e91108a21c9b94a13632cad2ed3d4351b))
(br 141
(br 93
(br 134
(k 10 22 0x8b1b5454fcc287f25a08328c28c7917e608ac87f0a788f10c1387f0a32fd6906f186d78a49274fc2fea796726e494b08b1a8263c23c2da3f88f17e368e19692a5491412742c4b49672f44fccb48c574518cb2ca17ea2828c5fa9249ca294b4b45e85ba2260a8e0ad0f25185288b04f30e49c57b622a62c8d1246488850294916c47956423ca91725252d0a32746c48894925a6085884388f0892441fc614a5ac637860972968a792f28c5055d04c8891720fe51a5a444988bd2ba214478969223c8b188714130448d99312328a49595d45244889798228cb39752758d0969722b42752317a12f0fc20d5d2940a520c525534bc3f96716352c20ca315914659d472a42946a8792ce48cb18a3305690938875fc53cbf92528cb38af14f52d4556c60421d492224dc24630c41a8a28c28a3c9962b432c992744441324694112228c9a8ad1aa918bd1962ba9f8a2a623620caa294a1462f4398379961aa26ed4a4630d692a406a906a48c6ad2ad8a304e98919721cbba9e15a23c6ab1e91891b222de65861a6e9684886185e14926ec08cb5e448c618c4a6e2fd450d514a2b44dd235a426e8892d196518c6aa60cb194628a51231bc9d3053d04e8bf28c3c8ba80de21c6b2454f28a0911e53f03c8bd0795649117517a04c28cd513a548a21721aaa497e1462fc3715e91865823c790cb2922e4510bd14f63c6f1112fd2315e2483c85490a4445c8c51fc2a63544689d4c44884187917e444a313f2221949698610a1722444d8cb21c5b8a30ae344234518cb3144b4b1057aee5689f86530c59c214bf355231b42fc4e82791a1323541463ba924186aafe1069b84897a0969aa11a3a86526a1f45e9522bc4e8991222685181bd2d2c43c8bf21452c48cbf16230c438a312d444b9224136a48790851624c8a92d226ea28ad13a11e222468791965189e8830912c4af01aa1144f18aa4a46132a983694612d15d7f1232e4bf30551)
(k 10 21 0x1062f221c3542144920c204735a4152b498650c5a49e84ea8a3158d0a91fc21c618631a216e549462de514578bf0fe28c5241dc5eab6619774b42e49687911215e30632cd52ca4b42b4a311a25a5a85088910ca91514e40cb124a9ad22c4399430408a24b45b9464e8bd169085142292388d10ca5a8224852b4578cb05a8c34bcbd043b0611e619430a889e2dca327432c196b493a2f42b65096a9e89ea722a65d52d1b53103c9860524d510a3143154560c5b9069781bcd52c44bc730978e225e2dc9d0f2a983c8b150c3143c9460572b4524d52fcc108314a07f2945c8d10d29693509914a2dc9195e26215e5292d2a265865d5b2620ca5c8bf1a2428494af0a52622a430cb90a517e928989231bc144989a224a1bd3d4b44941bd2d32cad04f465a5a0b25295a2e4bc8d126a5252913d17215b5bc4d83997e4dca18a529e988a48a54bc1942691e26a27a2b4328914b45105693512242a7e06d07f2fc47a5a4fd232d417510a4b4891960ca56a621f456492ada29ea48449a226a9f8568c8a6a9186892d2a4a2857a9e2d406a969352744d4a29a22953106f152c887d12d23a56454ada0331bcad13f0f252432a4aad83449fa8a304b28a516a1a29aa521530a29824c46f20c688ad060906479b30a9906c9843a7e09659cad92904195ec18a7aa6a184d44f16e14a37854cb72bc2b53f1829184489a90661a7a5e83b820c3b89ea799f0ce5bc0f22798213648c7f07f29405d20c8e92d13a5b8532bc2641369195a274528174830ae14caf23a2a6978ca1532949195926a5053f036a7e5a8438812fcc5484544b68bf08d0812442b4c112f5b458ca118d2d4c50bf0ac90e1a2518c13157d098a5251d5d0988c54bcbd0bd48415230d8f0b515a2ba244569526a85ad4925e2925e95951448c98a721124c45e90e0a314513221d2314a1429c8b51124898a19614535426cc54dc5298215a3146243ca462a5a504486d0469026098a1225295d0f2bc8628b515a0da9f8bf14a1bc3ca429e84bc5293124268c830e608960cbf062a5e2fca312158c4fc4fd2f112484c34d420c54c20cc515a15e9e8b917e4aca50c53041214f44845a4712c651d4f112a98a61123547313d4c4242b194614a18a21c6891a2a4244b5047aa62bc3797a0fe2fcbf9aa9186a87f18a1525e8a7a62246bf89eade0fe4492f18261a5a888dd))
(k 10 25 0x1532e69785e8324892d6a286352d3554909693a3f8cd96a16a3e84e8b51965c84eac214512a4e95a8e97916925a888dd051a1a23426c9b0de4488f1862dc1dccb0c928c9c8a925412a25e4c5450a2965224b4a425e8ca12a3a8378bd1465283b95a07d474b5169051912a487d16a6a83989d04f8b70892825e85e9924aa3a2ca32865a6212a3e82824a94517a6595a17a5a8a51693552915b0a524228c3a87d27413e4e9472b45a8d54b44744a848d5b2f4af04a82a4a5242968d505b16a1f51d274578fe1215149696f32a59456cd54453d24a1592f407f1bd511512dd2512d48c2b4a50275310d51cc6f0b71493553d06f05e60c3fad62b42543896a16a1c4658a917a2b5251252c217e2dc3789596a494ada922b5470951124c4568851962bc5d4740f612a1aaa08792d25b86f28e2b450ca397a8e8909962c22d52d14a948dd0bc9890a512a658d517a9e91d24a264968ae84694107f12228d2d4f49296552432cada6233e2926a8a90969aa2346d3621524b57b0a925406f20c4d8c33423f85b07f51cbb93f5943543e88d15a51aa28696227a09e48c588bc94a15aac9961235dd8f0af0af4f5251395cc52cae93913a564a2a9228a04d96a92923574851ba16e162418b19462ca4a5590b287a5289e8b9a9291a5a2860b520c5b17e2bc3f857ad60fe1ec1491dc5d2ca1ec578ae0a24f92d28c52456d432dc60c2bc5764c09d28c3fafa27c6140eeada922145789b2dc658815cc26c4583f96e13e5f8cb0832bd5347412a4849cade5144dc9b09ea7214f4e490a5a28a54c4190ac289c8615e453c4f5452c6a486453d09ba7a308309394b442b023751103189b15e10c7f19609525e318bf22c0fe53c1fd3d14556c938f632d230b107f2543c84f13632c2dc5285883624e3c95e282979060b714a27c524b1112419730c193615e5ba462fc5b17d0f25445c827d7d11613ea084f55d2de49c7705d23448c0f4b714a579455244bc4f9962c6112c094544428aa496314748c525a90b72465c9114b4a3434c5))
(k 10 22 0x24e16a94894a9619f52d452a6173152bba2212649ca5893a8a4dc1ec39ade5789494514a252514650af54c1d43ea22524b2976189282a595f1294fca99112ea28a378a98a52ec589960bb29649c6354950c5048cab20834bc9496512656cbfaba11915a4dc3cb4240aca50c518990d0aca498a48ba2ca5248c94a9c89484ea5e56c2b64ea865b865a463228884e53f3260a313c444519765d44e4af16eb7857aba4ec4e42ec6f32c54c2ed4550c252578cb1491531a1594a4a8a13f54d134e49da9612950d274f4c508596a2de4fc5d841aa63128898a16a2bc628449769e8a9a324c44bc2de88a523529e8165116145145ab120e628c4f8932165784f87b2e44bc9fafe0de444cb12f14648c498a5092274c50a2aaaba91926256a5a2920274934f495057a7a5a8b91713154b0a791e1629ea4e2ec0fa9e82e541315850af4c463cad8aa822d2926e628628bf5cc5749504e9451724595a2d4252aa97a13d2aa94894a6e57a960951721962bc5f8bb2b457d4952c52caf8bf3142bcb528c514c289ea9e252a48b9941554ae95b49d4309d151272628a1a5225258afe24e12928a56c6585949c5aa7a28698854d3d5bd750af0bb2865e8c5024e2ed55275290952f45684286597614e1ecaf2e654cc520418a1694a54b204bd8b4a4e0d28bb24eaa9021162bc5198a30da1174524629af3322865e86294e18a5d8b92dc12aa58ad14949cc917b16e254648b54c52f4746e85e82bc5142bd5322c0b63a87f2725195a28a9385048c94a5882948b24e2c45792a15e2ba232579b754c93839a6e15ee28b12f53d07125a17e51454c812b42b47d0ad2142a55113d2ba6744f56525a9b89e8328811792a656952524515192f424c88826ca90651e44995d2922ca8c8c31192b43897a032aa2cb8ad2148f0ad0792140de50452aca4b48b2e4bb027cc90c928a9f8dba324e4588294b149d3d1725a8dd02ba6e2543b93d0ad0ae97649c9faca10626c4e4ad4f454c7d1ba408b93142a63a8932c60daa18134730792042862de3c9022a650c732bc204a52260e654c2a64589f0af5bc751262c46191ea58b783995e3f86285795a5c84c4194ad54ca1856a8a1025285688b2e45945c98a5d814a5c8c9196204a295a13b2b4ce94515e3293d18a2f52742d25))))
(br 145
(k 0 0 0x0)
(br 111
(br 100
(br 110
(k 6 14 0x7913e2440f24c8d632c32d1304a54b20c8995221c05b2dd3315252c9d92b26cc51162ac294292409861863c865a2614a488619421860911ad3d2ac9d03c9968a822d371392a4d9)
(br 138
(k 10 26 0x58c34c59c54559282658a0ab6252524639361262b2a395b2ee558c7a5e29234c558a4aaa61a862861bb30c2e4d32b428269a7a172282698ab32c30c504cb14134c274c51721c448b52172186558569a6aa89095d141186ddafa0cd5249c9216144e4275413453b0908509a634430d5b50cbdabe0c88d157c5b465a42a193d0c32c69389e86ca86b484d8b497e948c7a5e3166986697d2722aaaca762922ac24c8f08f1492ac659361362e266a8a3762decb8d10ab4845f93d21424e62cab634948c989d2a22b25d4a8a8663a828580825ec9a8bd99a2e4102c593659c2b56b1812922423c95616b1422923488522cc189b0fe519a6a186284445b8fe51c1e45692630eb38096a18fe51c45855ae628617cb9926519a613e4d86b0ad055ae63546388f524928b93353b14156c12611224cab04f86d6acc596b1e424c518d60d62accd34cada660a515e0ae32a865ac2395b0a626c9d94624c08e5195a4589d89e049a762748b1ac998428c50a517228654415631a764489d8a6494498498572b4a313613c2ce0e8ad2429984ecad13a24c4188d08d59cb59331ac9f0531414ec5456d0894440b92249f484791730d34ecbd32c03b15a524a093e2e53b19312615a378a889d26a2ba4d45094a266284458632bc534831262da514ad27c20c15e4fa762e4d332c24c4ec5794113a698b50de2dc318a326c02b90a659121cc4186b15a4945c88b2ac4ecd109356c63a7a03385f4ec39883136498d583388b4ecb19561562b89ead61ad2f15b2fd3709c95504895156431d2161cdd82b462a76d599b17e20cc30909729982e53b1361e45792f13a58d8b2f65ac22cab032986136408af13a0c522cb90c328c6a84e9564cd4309d1a22764093f2c609b24a272dd8519a29d866a9225ecda8a292a184e8bd95658d8b1251a21554ec99a5e33490afa0c795622c38ada20d7309d037ae6628ab11a224b485586f11a66c5793b186a18668af156c58aaa661acb934c19a25e3353b0a49555dcc4a4223a5683f8ab3449e9a627a9985c8d61264d96b2b69b820c30d3d172292a19162f45555924265a3e0bd0c0ac630d5b50417ea4a8e28e49d3d14128a5a497a4a3026882c6c0a5e5fc346b196d2be5c4a0ae64f46594924a9c89ca5216728a5f49a96b27a102af840a9a2ee4d438937525810aaa92b8815ec88a32fe56c49ac630c58d49135515411372929485f49102955d4f44f5675045052932c42c5141a657a825358116d6e434dab23e56cd14cd0d04388e89d2be518274a358cab16f04483595e97a8a27a28cb91371a428e578aaa8ab395f23a26eba9a614250c428bd0e65f862925172284b881a64f96d54428a1a45c8a327cad9a23546250b16930c5c493abe2be4cc914f43444dd51322244a695510e5a45a5710285811221c45694649d355d422c558488a10ba69cc3169156354730858a6a3a5591228e9b97e0fe1728e99aa48b784e899a6e14269a7a2de1424d53717ac199613a2be6a8b7a5e1694f49798611250c284c35541cc618d612f13e30cab26c4f4c51691fc163554a28e61364d455a8652415e3197e2be9985f9862be9ea160c727647c89045881284928af8d2618aa98a1fca313507159cd684e8890205552a2b795e57c2e4c54bc9294914d4f4d31671554f4cb09b0d50892e6b79562f4638cb4dd391470a499d284525712a2af82756d18a06f5b49a89b2bc56cbd2a22c6a4b021832f4224b91860c32858151459cba99609b5b44bcab1969b834d514752913d12f17e4f49d89f051c8b2143185793e172d186a9a22aa8f94644815e4fada998c485ca9234405197244aaa9785ca7a10a1129787714d292688cd5b4d318615527a0ae4f53734cc50aa9123152705549b98a1e45e862a7a4f88d0ea30ccb4452b)
(br 82
(br 108
(k 5 7 0x151195112521dcc506528231525142092946126a08ca31cad)
(br 133
(k 9 19 0x568c312729628a49d2926aa489293d54452c94935484a3890aba0f24a423447d291426185b4c3484285474b426aa489693544c8f84f54952d730bf4b4852ba434214792de33452d3510d4a430cb19733022e6b69134bca18284854f412d61d134ec31c15a2ca4a908638c398625e4d96f2a695a8205597e95851c2eafa4d4958cd0935cca111f0c7504949594f432d1315124212622ca10e2618a38bf2e605922452465a8e30c28ea28ca11a3892950419a38aba0e228a1a2a2161185350c34e41fc712522841168f947484869720ea17ea89291352925085f85fac22fa909595743089d0411261fc3c8bf2421c496929505255a432257c9112d47c2b29689da3eb088f93b2d252d2506121a0f24e93d12537e224978b52ea27213c97a6a4f46aaa215957c9a8d32454909b10d2fc2e8cd286585811130fe31444d490752c2292a8a4a3349e8d52846448f8cb1255746686994b1545682fc6998624a56a7a2c215456a1a948225610ad2c28f8c5129186a484d5134f44d81857d2a23149aa4a08b47cd34857717d12d6849e96926a0af2fc5745d4a466808e30a5a13ab4827c6109f13910d226569250aa51c611aa3ca9659c1fc4944e47121a498831365f8498c30c34aca15844ac58c2e95f17e4f52919a435810892d6069a724cc47d2952c6156444c4b4bf12d4942e41164493512656894a561394a45f8cb25a44c9aa4a2989aa7a1724f4929590614a42263083e27a2889e2566a81dc5e8892662ac618af2fca11253355112d12615631d1f08324a4cca39732be328568458ca24c61a2624a2e44489e296628b992518a44cd348585)
(br 98
(k 10 23 0x28213e24c8f21a0715cc3a86d10e1484984b67c13eb98260da2f43f04485322c4389095a15e27c56d0d24c2f4bf0630ae958aa22247ccf92d09091627ccdae62bc52c9307e4185145b2c226c24c3545b0da2265049083694224a47ca94e42845d1430a68ca2446a93b47c998ee1334ecc0af627a4a4a39331366041fd3b1264fa9629622c4da1a13b56c02ca4a9614244c4887161488a5627221a2a54b09d11c2a49293627245822d134ec4cc1dd2b2264fa5a0a0a9a4b42a2a4b0a958930b65cc4ad0d14929621aad92d25689abe61823e499160ca25831a7a2fc1f84589d86d28c5095a0b2544a5a569b82ba9f88ea4259cac84f95d4f53710e27e869251211732a21865cd4d0652b58d0afa66d18328de23a8fa2625a4fc44c92a829d84cd131334f49b8432ce186a391f4ac09328c618618ba44c30c7909f13a43a7e0a21c49086f0ae548910c310d504c988991f4849488f9294746552c50419c1f86f0863c84f06917417ca308366c24c2869b92d24e514a3121504570770772560ee8694611e2e5210672a43698609b242a090ead826e5c91128c4b53b13b1dc4e4bd0aca524450d1111741429594321c23e2a8ad44c11627a1c55128c28d211214ec10c2853725a146a589ba76958444a3434146a883ea7a0caa586f0ba898458d78a5b269591321c9f0af93b11f2420c295a964583290608b52caf92910686852d2b1dcc3062d371461dd210e28eb0a27a504328898ae8865bcad8de4cc21ca5a1a125186a591316c44d1f099aba50c0fc9994606328ca18522baa58a58aa17322c1549317328c60c8f44c1165195a9baee6583892912b4444444fcae8d213aa092933607910e49a5e23e8e88f91114224c9598617328c2a249828d4b22262d1f5345689f84b59f23a8f92b30c23e2a9962b86188fa7e4dca0a8e1464445244bc28c9344415ccb0d232252488a3e0911a56113d22213c43aa2a9825aa39732b2a98ad6b4256889862a221a8885b18421c6194225e18694a422521468892166c18b4dd214758512f06913d32d371424ec89832d0d65c28c3c93b2e650ca48284868ad54c9d92f2869e88724c0f2c5973336222bd89b05732c4dd7d0de172618b197344c96a3ebb916222196308914f44187d0e2284928518ca4bc276a3a4227a4eca0ade2b2899330654353713321c4f452533021d33195115140ca4589113d1251c4a30ec1161fc0f4a31229b887544434a39330da2422e8af12224851c8b0da0fa4387f10624c9d0418908fe9b90d13a244388418cb21c4ac3886d28c92a524f8bb80ae4e5530d2504cb04e0fc544a08961bc7908f89352d0d0ba0f2978870ad49421d1314d4ac1224452926e26e909130651064e93e11224caf2f4d3)
(k 10 25 0x2b24d56128212d58422644a82098930b8891089504cb14134c3f044a8234c488a09564ed4700fa8992b5c446ac21649294d28213b52c868ca0faac8489714e4c305248927415aa58cb2e62848f1aa0cb2b45a8508ad2f44da6e4ac34cb915207932c888978548549862f5411d422630c7564c34c1555b59c505490308bf50448afa2c22c2274274615dca6a720bd34c9c9111364ac8919a86a6617217132c6983c8faa4865139224a08c292208a0c70b210a23c4988327c92ae2a4865282244c30d31961490fa4594118e6182b8ee2264484e49aa2650c4894126e24d7367c0a095a4993e06515e274932962d4418b90a10bf2b45c8832f5131362ac334899a6226318658ee1062c2499860252e49e8c34ad3309d1d5510329262b45c8af0ad21a1263084f849c4357752c3e9262b4790488a14953d1594dc1544f0ba484cb032d2552cb19432224cc5093612234c0ee9290d24c24c568d31849994614132c52c774ac0932a43199634c34ca11721a65695604f47917752c2e8af15c379964cc18c1165689d15e194cb19a1165c93e23c5f82925e8ad34c4792613a0f26995626c638b096d0b218c888c713e1dc4d8cb1422ba51488a7a1565742dac29a64cca2a92156ada560f21569580cb25665ca1a7a0e42d8ae3c9a60e215e0f222cb94dc9f18e0b63b9461a62a616a69a22604a0869b2a3550d224112698224578770c628c4f5114ac41886856a82284cb0a09962ad2515c498ea21a09121a4999628488849a664acc34a404f8bd12d4b4dc9d82453d0825048693a2240569164ac9f2f45c92518612686869946275291fc0ce16d13079226868524ad0d30909a6568820ae3c87721a21c8b12156c4dc24a9c9561dc63a7626e2a2a58a925a9982fd2506d0ee5694626c56c2268689c8a94a41e4c752c22c3c9a626c9d9860f221c1e42142b48b15d530d210e8e88d05730c0ca929520d3434459466589e813c8b1f45e8584b913d2d42f4cb0770c70ee22d3d082615390594345a49a90d19417a658d30ee948cf85ea8e11669a4a308459224e82845750d24c928ad2b21a62862d49598632d291d414c6145191621c2b45c8bd13d5dc469964848689b0ab0be1bcab0ce2a6658836144e8b905f19619c5786f1264846697a13d444b0a1a17a2e4868a306f2ac4d89e1163349091115e2b46911a6985189b0a322221c909962c84ac7909baa6474a31962e46692118c0c2a6e4592118518c2585b15c3285197217322d0d44c20cb51212265742e45697a4cc27a2b8558bd48489822c9e887484b913aa98a9b362a68688d654226518671261c4cd889b2a2269788d16a156a289b31c10e559aa26624c258ee44825a272a88d313aa586a8b617e8698621c444549462f4638484485250a8a425c84e4ad4f4869861862e86f07924c4385699a12b52c86911276494444d311220ca3090986186534a34b42b4c58831120d25ca6e4588692127a5dc3e8a116a1d83890d24a2ee6992b0de21c9b1fd1f))))
(br 68
(br 180
(k 9 19 0x2343445248534c345450ca1a20d28989b35411a518518ad16e2e46990a2262e53b1432961852420fa88aaa2e51323a3282145c8ad11a89b2a2966041944344596e6991d06522632a762fc5689b8bf28ca5846ab6498688eaa28102438b744cb5136286614a294b27a1ac1ac6905aa6e1d44f45aada2e4a48854bcab09ca5e54c515490c8a725588695118e88851a3a95a3e113544a395d2aa514c48be9213123445f5434e44e5590d12aa0d14b4851615151f08509344c44d215242422d4574a5a8a355490d54e51d032a72354909494f43446a893116584329492b25143aa1a12b4342bc4e8b52c2484caada5fc2d513286214434d114221a9ea828582bc40a265d4b39590a889cac24848896a2424582aa2b94d1424848b2151f15528a2341751f16a9e87532c50c5e83a90d222ba832a8a0770712d4af10e27c2d42e49ea8a5582bc50a8a458269360c622c558771424444689f28c2e51d4ac2d423a4088d2e4a293d32c2825848f89b2ba32d2b1420e25d50d42c4acd54a42b4d9)
(br 166
(k 9 22 0xa984f56b1ac2594b06b4ec276aa85453b4dc4346887710e5b448a962bc5fa3e12f0af15d1f1aa27c8b01a4b710d1d41e4631424589d89586b23e20cb734420c8709593b4cc4185713365c9e835ade52c9f08b22221c4f932628624870c627c47caf16c4448c8a59194a44a54916d28e49d3d08511d47c5b57527a9985e82696a5244ecd513d5544442f94947c505450a40631f51f17a2d43489f096a3e6a9722da2da949112e64b4a293b4dcab0579162844684293e1465a85c97a23e55889891102284315752742744849f4f42745086f11a18c4288708f2f4214ab1ab0c54cc9f0a31565a82e08b28c43894a4211e22c22d1f0c618a51a264f406f244578458da2849d98a2345e8850551752444692110abe8790bd2749f1942262de9baa2232a192b14356c2924e8831562841424e8c528c90a660c513a4fa7a1468f89665831c4f8689aa214ab1064ec2866888516a2fc218b710622c9d0b53145193600d6688ca22c28d0d0e65b8a118e1335544281acd1232a289ba765781ac9b88f2761bcaf0af1462d8cb0962645081948b1371acad90d2dcc506b0c522c16c45a1a54c478c74f431c28c258c552c4597e8992913617a5592611a2222e5453561fc4a4869494cc226868b925a4c8870de2dc558bd11a17a97a5218c58421c88a32485511a226cb513921aaa8344a88a12753d04f9a242894a8e2a62c6a4886a9610a9e93b28628a8c9262b24f427a5584097728c5b89b2d4545890a319a3a82b82baee108bb94b55427222c36899a922d490aaa5445e8850b510a688754bc2045b95917a1d45c8b52a2272544d11554448d12d21a2daa59195151f03c9262269588b09d32c4389b12f1211742bd130af6dc4393e1fc274990d12d41a4579210ee22c4aca5a1a518488a313232c28c692e4c534c17e6283148b2dc314551191d4d9)
(k 10 21 0xab10e8f82e4c548414b204bba3e51852c60cc52da8c9590a151460d7524294849d475cc2aaa5aa618a9d85f44745549f1952f4ab0d5ab2af89dae68c87909da3250c8e89f4853309305093e17d27d590b535640a662de0fc55a960ce8fa6e1392421943aa3e26ea2849aea47d212ee4ec4695128e27c97939282aa8242ac8cd11a52d1f28aa185a84686596a9ba520d24dc28c578ae1464f92f10e628a5897856a8628a4f9414a4315471210d28f8a8a7614510a10e6282da424f86b0ab17a204564b52423485b8518ee228518ae0d62e44d93b4bc15ccd4cd1934c296a982e58913654d7728a444ac82da661722742b4a99450d24587516a18c2347732c15147c9491119652c47d3334c3492f2ac464544cb50c6aa7a18910221c6991d32c24ca105191e2d8d10a4b3624c1aa6289d5cc2bc51a6e2fc32c629a620d330cb1424ec8b00d6658930932b48b1a26296118e3545449d4f4264b9849a7a12d4b05553b296c4815ca317ebb84699666c22c6594510615a2049354c28c65a3a3551f44c22c2dc518872724e88313724c314518ae232408cb36458458553222514344444489591a29ea26504a3825e55855afa25e4d89ba7a1565b91334c66a668682f44a5412922da9691128e2529e84a4d551493a563144b48692924226d1f0ab4ec4189328612954c28d773125645dc96a3e1a46c89ba8215659d1111f05e8569269b98a52434a4215128254c46a569e9960869265052d1411cc24ca5a5232c52c4bd1f0b0a1aa48cb20c9d8c0a4e25e9589595910d5045b5511969e84b5852aa908bea868582aa58ca89410a8b029682058118a614554ad4844845b8fa8581b50b15a2164e8a111e4456722c438a588f8b091f6dcc18a0945334102868ca578419320d623c57c5b8e64288887311e5f82144091f25a578ad314244a115531c93049a662668688fa225044349d12d4ac1ac1a235a66444908a4a1a222368c74f41aa434d1282484c50b5a22484a8941102458af85ba96b38a086894131223cc508f44490b36364a344d5b)))
(br 133
(k 0 0 0x0)
(br 54
(k 10 25 0x6993d1270618caa5937226508cb1134f5392d223e8495912d2664f5710a10a10914f4b49712b651c656841948cac212b4e452d3320444c978a590d2c20a12c25f496a92898b94cc35296ab651c4cd3d09121aac865a129a84ac0c35b4869728fa72204ac861ac2465450ab1a66893a1861a25592135434c9e90a161047d192755510a5d49a94726644490942344750a109992b4d41a6c0a8a4e8d54a434c9694b0a10a1274ac961242aa84884dc52c27465a269caaa21a888ca9e94510a2423a89b89d0ea51c559a21a68c82845249d10a326359963443e89995514552d0d10d10d52c2f4cb26a6989e8b59552763451313b27a61a728f82b661a6a5152924c4ec4b51f06b4cc95812d3952c44490ab615b4bc1549093954c3482d86b1164f92614b4ac2422044b256564b092947c52d3b2920958964e54957c8881168f840a56574868ca584ac949242b9895a5a6188989e9212222e44849e94215251aa603c92620c379522e4af8962261725184b2963483488993d0c6a995e2b623e52d5366c23e4cdb70571942ba34a324858912b14b11128c6509312cc308990d1394dd3329624e4592d09346464d471534849f32c1168f89d21a3f819412c4193a24caf0cb22c4342ba51c872e41acd128c24c518af284222519210ae22c4993d12151c9f0909723f828d332ba52c9689d242146949866998a2c246488862a3e4d42fc9b9426c8328cb1551148e8690ad30c4346589a0651965cca5a26156a18bb94534d3d10d1542ac2a82a9964e426b920ad34c6185699642861a6a17b08d52c5589eaa6475550cb1a6474a9a8a28a44c888ea27256d355e4524b08968898aa9a68c8c20a15e44d09ba265e51110d4d428a8c95526a3a830c7548426e5b4d30a132c44d2111130cac832cada8aa4a7a998514a4ac23549a93315515532c5f8698ab0baac265a663551908ca8a232aa865a124d4ad9472842c29a96b1562c26594b1aa9c80c2a4ac214d58434c99ae24e4651552323a9354f4266bd94b23e434515131aa6893a0930a126e3a9a61944dd3514547c6aa520948b952c8b0d52522d90d0d609f23e0ad4f4932765e4cb845b0616c418aa986bd824c24c5fa3e459790ad1ac41b1666cb7824430d1f13e1862b8bd22c2d86b0655e41949e8bd5bd4b1554cc4844594904848b54c9992f186aa890a964b43eab68984385194b27620c3b98620428cad08b284434524949210ee5688724c284bd0459462f49f05b2bcd3099a264f45dca333602852119c104ad0762422f926434348318b94443b824d3d4e55307e069242568b921c4841f4248851212bc5c8a12ba9e89e95a1dc2b2be82e9421734f4aaa261a6a58aaa768c849c18d3b4654727c12620c2048747c478a5a1a13e4343b972619966285b89c8a122c314c319627c429353653f)
(k 10 21 0x8315e21a5683596e276519770514312b49d8cb15e434d30a30a315a1acd32ac44d1d1533222968698627227216352d25125434d314312552c9099611a9aa5211f34c28c494a913b0cb21444d5523a8fa96b782fc491494345593d08fa966593b2824dd5b05dca98c32768f8620872b4418ab10a23e519960ae15e5ec68902898b691f30a226aa93b4e415e459451569e873544296659532524354708b11d2325ec2726191d5543a90d0569021dcb51614954b04f10256856ac220c4885697254ccb08b17a698a5a1a1463bab224a2ee30ca988b1aa534acac2272868a5a1208b4e45a94d0ad32d5144c26a6990d14b173545431435844dc32d1f54c1a650850839aa2458b09510ee65a2609322c559229e81251312527665ab613d34c4f4ab2b66894106188c996a193712212f50c9b902504358475250ba24a868518c32d49aa9694847c8e865986a59752a64f45fa8e4e8b992514523e151034aa25faf622213724d5132e51824d3747c0a930d3d62c8b44c2a21512f2459261868f90d2de16d1325251c21a899411222f4949471acc1a960c315e4ecb983f0af15c5b8618fa21a96a265049b8a356c52cbb91d1aa3162322aa5cc898a317e5253930c2e894ab645824c2d95a20c61af6a196b03c8ad0bd24c5cc5691317305d21aa5986519160619165185192621d3b13d2264a45e8d603b4ecaf34c4ec152a9828cb9aa69088324c09350d19296348116519265fc51d7315956c4653b50424cad87e081114a09510d217a2a43307e898348810a99264e8b51532e42f43ba3a04ea3a212a08498d2a595a4384188684393a11611d22c3c86b2f6568832042da2742c90e4343597223c5a860c0f91624c8688f0e21d4a352c2964a4a29524345a8869462d86308b0b928c7717303e9d9866598a16144c1accb28a4dc418458949392a44997e2f4272458cb26e5684e49d8962722d96e0c614b2741a53722ca284ea7656c514cb28cd9)))))))
(br 110
(k 8 19 0x711e54315620ccb2c62cc4b5330a534c314c30a92652912219630c2d4334a94a4186628912e4252a0a7a8c834c95a5218644c9d12650899a2a13b4b45b84985b8b51660f22b6509869e8baa1a2b213262a26225330911a656434c4dccb4ec284c345444d2b1131560d6958b31165c895a52888508514cb0a11d529129196628142b29454f49c94725a4dcb195334d091370891154f48c8295412b427a5298a4f89918e30a4f4b3847ae6584a491930cd9)
(br 106
(br 137
(k 9 23 0x4093d0d10a4911224b50891112962941dc8896e4841dc610d1264488f6334bf09b81ecb7224d11722b688942152264848ea16a4ea3e27a8c8509331334ec9586b16e2662660f69589eab626e9d8aa2042929689ea322964f54113d56c6b3444ac968812a4848bf1fc4293513728c578991520bf5ad111720ce9086b0a50632a41eca1088a72296689125a8448d14243448485354b1fc2f5212b60892346b4b4112888ea05ac7b4b4d11b92d4408a594229611a84ab62969d9551524ea3e5982422d51f14b4247f22250450826533464c31161112844441ed49282484a687513214d2244c8a68a95245c85ba7229a9094216e8c84b5110bf29a2449bad6bb9460d1444998c315b2dc4e89908309b85d28c7b0c1a2245868912508a588b464464814fc2822445f8a930ca53141722122244a8b71ec5297e2a40fe31c619162e4a10b92d468a1621222235868a9a29ac48c313d1412cc99841afa152888b705729a3682e53d225190999661d577068a32b48a081bcd1112358b70a30892a511186ad88894a2b61525346707b14b2e49b8911324656311110d504a592129427a8c921222234104a50b928cb304b0892a44747b14a2e4292ad94d11e464550a930c484994b42324d4d12d21021a444a72272488a5274b50628a490927252c1ec491491b4d107b4858f10d10906f2cc1662d55b624cf89aa9a68afa27a8c8b28488b293213252490ab63d83d92a2d41eca32e4344848ba10e099274968de0de5c87509d4648903d88b12a2d459ab61bc43868ad2888a52fcbb)
(br 133
(k 8 17 0xb497e4542255514d2b6176a894d2b658c999562665fa5a0892fd3922a6881cc16e5588e936449a2454528992d42ac4b48912d172a48a504d2924d8b5186508969521430ab4b489186848c796b4a442430cb91a225215684820d395b49e8c51a2a685081cd4d344908a6a12aa8448544a51124845d9720e20991ed2142451cad8a9ac64bc9e94b17664cd14b51f0830418b55544e54b3440bb344529129694915122a2c616347d4b2ec3c8af08914a968ad84c97e458535390b525a449291762a2aa89c951524ab2e50d)
(k 10 25 0x4494325a12212d2724f4a294b534d121229a4e49d30a4442251947c28e2dcad91244533173286b482d29b8c78a12cab691247ca4848972084a2216e8f94654c39ab6948688949110a89469b8b5008651b224cd373444dc889292ba509122a24ea2a08b22217e47d2914231c892944dc2e42e4688a4a5a5544085ca728f8a485c84c90229654a3e4dd19142132a089496326e5049c92d24e255110a0a524ed3d06b2b61462b62928894217a5c86b4dc94a2a25a0a947c6f11f1a25b88126e444a0a124482d64d48ab0622ab78b68d61c48c9a21494f44096312d5b55b16d2a4156071524bf464b985fa5a56c548514b692d1524e452a9256c5ba964f51f16d5046252901a23897e4e4b6a3e0735245f838b0a8c8ab26e848952741361028c8d12844680ca889423348c9122f4558a504fc889632243fa6e1112855f4542d46b12a13727a4bc66a323440fe8ca9605ba3244a5a0de5584dd774e4a906f2642ee8f919484152154890a95746250d12d1ac4ca5216d23a0aa559a21e44c82e8a588314916d464234ab23a2e9a217e378215190d12f4995ac20c3446b0b51064f86f204528a8895932584a093f2729a84d96e0ba52c20d2f2a4146c4a522549d0aea2215627a8885a88d1fd1f11f2f48a8af1425ca66598c512111252c8a8a51152429c9110b50b50b54f51129606b2a488a520b9166bba420b3444bf0b28a08aa2e82a8ab44456cb729a396292c9a8e204d14dc2725c94117527a122a0a221665f818888a5a2b65a82e9662fc4e46d139454d143414b47d6b09626c318af27a28c908a097e445190998b59668c91128225427aa98b31a250c1a24c9465053711916c534908688891725ac56c5514a2c62445ca2205734490a8e242a1a6e0f62820da6891128c99a321374f55d2ac0f611ca18890a92acb905b1671ec44859a7a11f2cd4b282a48a522a2eaad811c909663885c851c690a32964844eb1214623c813444c868a821362248a868966888888a8966102319432428ca6e5aa7612f2968c884a222861322a4a3088a32439411472549494b0b34f5690d129226e1665ca322554d12d091172a68da112c28598424a3344a88688e6212548689724cc2e51156c8a8a50ad92a18eb3acec994923e444d18448fa688a923212956c888da5185b88f0de4f4530ad912a989e8c60a916d3314750c28a968a8a324cc4d4b90a59465d4a493d51ca99430b9154ae848a521a257541534152888a395d2e4a50c89a2146b1a2a558388b190d4443e8294812962cc19ca91514a4969722524c82e4891372cc5b91114d2d251c969528c8398a308727a14151ca691d172204889460a35a46322428d150448d69783d84693628c2b8a92ccd12d45942e4a0a924b44d42e494ada58ca281115443b97d1ecb39468493356c2454d1510c628c1729a86f1ec990711223684a55f26628c88a2a09ca92444b925a504a503888fa324c8b512a4d4529112cc28e8c834837a5a28e8f91207356c28d4d2c62bc318f625a266ad8ba2c69a83d85149691f0fa4749909d1c45a8de06f2bc39139174b317d0395451515b21245459a226897e959760889561568492a4a45a85a82d490a9629a4452d2ec4ad292e46285c888a565f8a092d28412a8493a08b5ec4ec7b0549474fc17c81028533174b313f1665b93a0a12ee3d9722222e44c8fe13b2e4bb4644e427a528b90a5256949762fc3a855a123140b92ed4d27e8ca1a454c3)))
(br 94
(br 140
(k 10 25 0x60c595430bea86959111932e658d3b16a019499595512c2284c295532a079594750856245a884ab2444d30b525616a2ca959a62860a1194d315920545222948b28b28699114bc4f0a90831a65a90e27623450d2f5541d54510a09934c6b2ec27c2853b17e0ca6289316a1fca113231c5b8bf15e5ad1f0cd4a4284126514a12aa214488d152c5a8af13e2922e4888a58a2896508af3143149934c32c69956087134a492f26e12134c832ec0a118aa58b930c17661a5e2fc66a560650fe5bc5d89116e628284c524c334af16a0b518aa88619725e4991511a22a25c93a898b9824d930a2a8659529121296628a1ae64accb039a3eb1847c934ec2d42864ecb5284284ab1111144f88f93a24c2fca58cd5144bc88aaa0a1244418af16542475151222428508911212e48898a698508a889124c3582fe4eb2e4dcd30b285915d6f1111fd1304f1522ba09e8981d509205510815bc1285955d21a484bc9892de0ea4088204f4844392b47c21d2904d2422224193751c52c4b40f65b891595132763597644865921106284358b1890a76065a428984e49bb2a57497961276508a29a2b2852c9b95d2d6899772764bc90a8628e2ba69a566289d88993b3156f0b29a6172628bb22294852ccb1632760b95845549494528462a96242578d893a698958b092b2de4ec2253718e3154b5cc34c8306b19621cb58932765d85f85092619a55850a5e484334cb276a1a3e36a9a0bf22c1b43349b9124f84487b274544ad3649985a85089495917c5f92147c2753316d23a0a1495290498ab05f30d1f28eac8a2ad65cc52d3b05a9222a5330548a09422869492628a3a8b50a1222504ab3342aa8f9432764952132c2844442eeb5a8a2d4aa8d61a22244e956121172558a2916a184ca9624a3d8888bd8c31964755504ea9632cb50ab16a99866a8a8f8aa9250935145c89d4ecd302a4509266585b17e2d4698831860b62e6658be89845834c931a112975cc30b95ac58c8eb56196a388e94128eca8a39733065ad2716ea584985854b30c172a69212853b03ba962e450cc314b049906549961a6b5835ac628230d3b56456427c909962b261a6611134c9d9334bc116a19332fc32c698830c307917b1ec930790ca94240996574a58418d313e32cb919d2764455916ea8a266285f85049f0932fd4b14b4ec2b424c7909d1262b45c88f2fc669160be619b29f8328810468f66887f06890220820a220de28a4245688b2044491116516a2ca2d49d2aa444869452646b046b0a49816f5f5936b4444a6882508595374845444283c93210632819545284444750a8a962b42d6868d6122559a21322855519327e096a8844c652fa1542e95914b06b24c9590a688429020715146897217e488c2849ca2a925b4d10b70d15acac972aa849d6d2aa5dc1ac95a263a80cb5dc9fa262fc5711a2dc15c978910ea1e45fafa5093a1321bc8884c9111ac499212ec1ab274571862bc868939562142ec8d15927c2ec409222242745445092112c9390d2648896a998668450d61fc4985a8aa1810775b56519a0cb28440a8a328564b52445b4a28ea122515110a5a8a5c8a58a5945284a18cd49426697976948cd83d92f13a63cca842a124a43451d0ab13aaca96172132428c78328854bc9d09d1d463c1eda11fc4a4bf19a958930698a49371bc9096b1063597625e256a59862b21422ca84a963349599612b25e5249094b59466955155071615592222a213ab0a3a998688284991a2b283cb2a10a2e832a422b224475099afa5841d5595542e4cd4ec68468852c4e9a630cbf19a2b29983346b5bc9f9770469651bcbb8cb10230c4985d176a185bcc39832ee35a76a289d86b1962ec4882e8f603c8de2fd512422849909930c5649da222acb547c1024a47928a2fc5c89115a0b952c494bf28a20c9d364b3)
(br 105
(br 104
(k 9 20 0x484a18248a3a4228e84884a225651f09ca6e48589139222408be94b1ac28a5950914550442ca0a724452b0a0a1647c558b50b92750d13b2962ac5447b093494ac91116e5591328654c9d8571491212b2558f6156398bf0b99422745686b2864cc1243c9564985f8952b21cc5ed132864cc1723589d2acaf0b992662a3e1452b28f81ed1f4eca4a8e9f89c8c513b14b2ac9d0b909c9764e94518a4fc2765da6e216a49551531214ec4854b14b42452cbf0950ea4dc5c95622629235976102274558a68f82556108d07e9b96d2aa52439a8e10b4bc9b91f15618a5da1a3d94325625616e1722dd131392050b07f4dc498205332120d6a89760274cc9d8692561cc8492151c5cd4313912d165514a9af22f24e50917930aac85cd2d5844ad55159212a485fa22156254898b94851f091065514349433142fe44c5792b47c5d85784293a2ec4989f5442444f98a12212234a16869121724dc4b462a9244c44c32a4213b47d112562746d5344bc1b44085d52c2969c90d24aac9352561cc13237813a8f8f62b45084c95e898358ae26e9085d2ec0cc5080cca10a59423d8bb15a13a3592b47c7f0174811322451f0770fe1cc37ae61321328f90d12215c6b16e448358a88bb2764e94326e52c9587f03b96e8fa6606f06f2245087316e19d1f2ac4ac9d93e5983491d0b48ab33490a7615624ccd444558f2a485917603fa929d8d22aa20d7b09dafa286a39112242b579066a8e515394dc2cc4989f2aa2722921a54313a286449561021263d8731564745b0d6b985254314928666ad626e5c8aa9490ab19a9ba661374ec515414942e4b5a1a21a4cd0b01acb91892fab492a2924e89f1495145156105ca5e4ec1accd16559d3914947427d114ad15)
(k 10 23 0x754fc5f45a42a2b4a7654c8593313b0c54fd4b58454d55204292568be852aca0e23a89526a4556116d554ab1770b690b296b0ad251d2913b2965549989f8555772ec4e414d4925e2fc5842056d2b44fd5547d7d28e13f5958918a27e5dcb494b4a450c9da2a4d53713f052adab49154944dc2ec4dc584bb26a52aee112a6840a7e42c62a261592664ec3151306295e2ac8926a1123fa9a0a13142057d16e4d4a3a7e2c2224bc8bb84494722c3693325e4fc2247926a8f85956110e224c52940e41b4650fe112529352cc5544ecc523a5f45f5790fe4cca393550c0b30a52244905732c62a3e0fe9994726a9b85dc628cb50c3f8b2a7642d15052a3e3148aa4a27e14a45525266292534b394719a2bab6a5656417e4552b50c22cbc91f11d165256a6ac223a9f8564a528aa4852a1a085ac2c29513022452503c93a14a448ae8cd2848696614abba9609d28414aa2852ada95830ca128e4554314327e59ca5ac20958fe21ca515a1ac274b312f45485a4a14a256b090214a13f1e5514356916918a42d21090862aa611297817832a9a5fa3e296b39334b4224978a393a13a0fe22c6594a11235822c5f94a8f8a58f6b28544a511429455095ac632cbb943454116529561592741fca522a9289094b4d422c3d87f30a62a6e9488f85f85321a1dd0b1550ab14721c42d8b25424422a8a449250c5b2a252b289111f07b284d08cb2753f14d0a10a15347b07b27e4e8993142fc1fc8b10220c5dc890b497e2849088110e45887242284408991065b82fc9d10222443aee2a24854d42c07f20d85151274439774cc11227440830d8524a6947910ea588f88922c1fc908bf42c47ca14a40f68f89d32c07919451c8992b11347ccb2424589d3141471e52921a26e8f8812aca50bf09d5642fc5645f49d14c439555440a65848d2b419a4696120411a145510b9ab259d612542e6288792c24944bd371615a4a50ab08950c9287f27642d2108597e4ac409428a8b992b1122ac6586b03f8418d62b8b71569984895124247c508814a427452895081285150a522a2264e84509d4745847b0912ad8b2cd392e41352ec5f52922a3153708652c92a821422262561454dc8928e11238a92089525332ec4ac5b42da58ca14dca2935126a4a5219a4ad1509097611289aaa14215945428e9b94a2bc4889928a4b4aa91244cb9051c912e62da5288d2244996906b1725a4998772565ccb693211202d5856926658c5b57317e4ac4accd044a92898b99725085e45c98516a51417d692844c8ca2a6584614285610892e41ecbf4dc1125cae62668a8e213b0f2244891260b926e8996f2c651c619532845cc2249d9664552f1532fc5b49d9534ad5547c2e49f8b9a3e276b0840890972a982bcb9524948898b9a7e112c285da5e142a685ed5314a44cbf11315e5ca6e0b921c5351317e9585092b12627c428af454c5048a521228f9331562cc294bb0910ab4cc890c511f2245da5686a2221a524284a4a1626e948a59291b42ec2c256895147524b290b1292e40ea94a1a44ad21725941424444988515e328991452d22856d04b5612844c8969124a97530aa689b84e4892c2a6a1a088ad2284895245d45b4952b51f10d16d2c2959850358ad4dc94856a1a1024a97621a11294aca29632c244bb0a492a558558ea1223f8255610ae2ac889421764c8244b0912484ad47c12a5448908a6942a86514b2ce44d451211221fd6526a5c96631509))
(br 95
(k 9 21 0xa10572744c92908a9490911ad3744435e10c4a54714156c2929492d4cc4a4a5073274890d10cc4e48e8a11c4b6a3e4a44a8ad06510a25494937424b30a18b49452cc50c59947554555330ab4e4d10b34440e65ca528aa560b09161bc21d6d2b4a18d13644dc159345371b2424b30f622c8308b2da15a13a2ac888688ada224e44e8888d116e55868a96265370d150c56cd94ccb321249856c931166281b54b1412742744a96914156c8e9662a45952b2f62ac90a4a13a25245414aa58d591f50c9693308a84b29a1752b27e9c93a5c8750a53144ad411260ab47c4c83d9729086291f4440949112845498a18a3689d56c5994d1268481c4b31522e4d930c0b94a4689092242245c8a51332cd1f0688b5a66599291722a49d11f0b94cd4b09d2524184a52b2225043a852952424c309922a6281a234ab58d65994b14a49a1a28e55434493106504244628931394ac2865c91250447c1fcb92844acd10559a250c54929212484a0a92a6824ca988491211241890986242aa93547c2254311f144a085f56c07f15147c298ab10a618870c320cb92821562964195225a4994a04489114255a3e28a54c931a23d821a2a18614718652a422441292945086b30c294830a59531fd211565c8498f622a688d9494544534244ab141454d113226a458a91152829485494a0b92944898686a1607b16e5850912107b12a27444a9a5c8ae84788fa2250863a162dc5689d1510a69422b51f14518aad89d056912122a6a16848a689d09d42cd124c2f6629630a116c31d0b13952ca506d0a2ab63d94d1a2398478859a256c88a6621656c8f8a6a122124e93f16e2d44c8b9152294830368a289d15262a122e49a847d212940f62948698a2e5110b94cc31413a9c83f91e2424c89114224ca5161424a0a166188483d87f0651a24ea960891ed2d09d04b52c8b0d156caa8ada222969089ca664acb304949ca9616d3f06893a4dcb336513)
(br 90
(k 9 17 0x2ec899475248922a30c8584cd612262dc2c23392d2ec858c347c0a59768fac23b84dc89b52265550a897626610b1dd4b47caab2e186b984a4a4a6e1125d92d2aa08faaa12b555152549488a84493b1769b847a2657ca0a924884ec225332265d8652524ca22176112226908224bb47c2ed110671fc22494a161614848892b26e55855a7e30d492a4096a26889761292244a52b152488888ac8a8a2652cbb2644e91519742d0d0bb03f8a892d2ed21584859852562752505593a1560e64cc27c979668aa5622aa389290d1128580de224b316942c335152ac33e1ca6e2dd1f1152164dc2cc4a92f58c2568faa6564a593b1ec52cac89c92542c8313b2561ecad95107b2851305991d5241c85349d2b222616816ab623c489692242249b8d209e13a8985d11e0d24a9421660875b4ac8b322444c5512a09d2cc910b32265644a9696153907310d0874ac89276242a19332ac167245392921a44ed3713b485152ecd1)
(k 10 29 0x5d88f972b084a86528e4c9332a209d132898564999662243d89524c9d856a5651c2cc264ad126254478272899321642889d8da0d64493a5d85ba160932765993e6885ca522aa176688b94444244a484a1a2e4929523645a46388f095a964bc9f833eb296b58485a26254a388992b315090b6acaa88a3aaa23e0c5425132662954903791f44c9316e14547c9d1768493314a3144c969322614a89492aa4ad4d0958ad28e84a6a23e9c8b38629450bb5851318e8882a261a3e59c97830c9d1963144250b14a4fd1326613290845883444b91890c31a45d9a11215452504e8b9a3e13a5da264ec2750b11e27e9285da5668841861842d0924d4b14b54c5d8b34a41765293f0a48c52a23d8d128617c2250b272534548a54ac212ad96625e88888a6629656c32c5daa206398aa8a2218aa28929452923149f9a2112b08688548895853303d98a0962ed3327456c205611121260f62255b145594c542456c18a2f25298e9092526a1455345b93514a3d93904097668a16898b0921454256224a28a552c42c8712b4bc669494a54103fa3e2749988914a0d152c9c89d1722222424589d07b3441fcb90d12761ec5c8968f84aa122b621295a52058c7f2e52b276224569411a250c90a2a5986298e12d5841a42244103d9128989948444d2f0ba6141752b1111330a52652b2542b42552b4e44cc97849a762cc4ed2112d2724449a94d44cd1048a22548909774a40955449495b0825985d0bdac25254d177484a1827912315092ec2ec0ea8f88898a274154bb1114b49a899a8289888ace18aa58545452b64d424c5d92a10662a120ad94324c2d2be9892ec9a89f19b595610bb0ad64da907b4fc24d470bb4cc584c50c528eb9a42173485150d4899ac2909852569484499a65a6e50816725ead8e6534528b318695895a664ec4ad390a3a124e459a8649417692a2a28a94859c8927e548a489d9a290847c892664ac0ca11f595612e44ac29489166868ad4a44354109a9525089581228f91223e4e96651c47cc31492ec4a497a1625e5344e4cb04496695ada13918f4ac8929a1869f8bb50c24c44a1a8482a44e87b1662ed294942cc5242552b2749d94709126a5250b19a25650c5251f2b65d92527e68808932ca12668f8b92521422c29297729a23e5ca161422245ca8624a689094854b10b047d4d4ac23e9c8bb05d0f2a09594342ed2534423e4495245430e4949f93352d215545248694710d17699a220b34ac4bc4ccbb05d933254a5a564949f89996668842d612665a4a89392ea0953452b24a5088f952152424688bb8ada4a4243448915285a420b2a12a5a521128888f84851f25232c9d933166449252e40652ecd12722c294885972254ac865a1286a5a21a176254669a21211125d9422925482b9720a4aea4751521217615b22452ac62cc0e65ca2a5cd2f0b352c2ec8aa663352b0730b312a999092742cc6889c9112b2474aa8d1484549260449a24ac568224344935a4525152b69086b12a0ccbb0d12cc5ca7612915a0de4a4b912a1590e6a19730a6848b30b92428a9122862525088f28e2424a4a90a14cc4cc6690d4442851524c50c52d29274cb4dcab)))))
(br 91
(k 10 20 0x559130d311908689ba325989912a99899a2649a2211d11924c899665481cd29166448116518224811224fc4d5212222ccd347c5597229a08915e4a54d34c4d95b14a2d4a081ecb92ac49a1627a0888d2518ab2165c9552828a85d85908697626c224bf14a4c82244f820c814444ea264cd1911909123286881242274c30f226e0b0a22a084ad4d46424244cbb2324fc52a6e4083d93a5088c88c8c3285290990948f66188b26e454529722262e50b3145342924c894912699191563144e8bb05c84492934ca099a4b4a492b1562850b11f1729fa120e61942bc968268d65054d05aa6e8a847d5b11f52c9e89b05f23e55888a2a598224b50951661768aa6e408b90504ab2642cd1111a2824452d13949c5aa1a13f14b2823285994121423e9f8ea498b58fe3145ca320ab46429aa591515e05308e5189b0de14626c6307f24d3713704d2ad192ec455251729d88884b48d25e4f49b9411152fc559660b19562a2a5a9a1568a826e51a2a4cc5aa225048918a12d15610a15652c55122a08348811492d28896a4491d09b92d28a5181464486d2ac6b21a2960891acab4cca9844902a6858cb51468a9769589b95f08512607b52cbf16a4b51f0764ac05ca9646a3e4646b09b848a968f8fe11f1cc8885f9729e8464930e61ec7513f20c4dc22488a9a264ad84c86b0ea86850902628a68ad8652243990d05a9372041541549909b89e88912508a68da0468d6448398f696854565464bb44c5641563d9530a34ed1108552c959121fd1f13d5049993523a0d621a47c5cd3b13354ca382b45f52c5653d4fc2e69d8f62ec9304fd732ac9d8830d69c97f29218b1953709d8f64483d97228a3590d0e607317c12a4c88d0e64487b2ac26488a561121325c8950b62763d8910952d42ca9d8a58ca16ca11fd1f1490d60952344c9112242241305d09e1ac1ac951ec2543f07b4f42968f84aa6e29295895a661cd472ed4d088a762c20ea2851112f2ec2e51d2d69b92521a0d24bc4f897942474568954ac176256b4a7625e4ed631262be99a6a8a81fc2e53547c214990ad1ac47d1d06b22a2644f8ab4442342351123a2ac6108d1329e88a8469423a9666985582d4234ab092a08b91594344e4810ab614890ab4d45a46d01d5352ac47d5317211a86896a561392054103986526407947c8d2ac2d4810994342042d50d08d2ac48a824484a884a3e0ca2929593244c4847310a1563a90d1023146d5344eca0a2a0812549588329210289834c952e48a9254750b34429227d3514b2764f54127214a5149b93d15a27444d3549459c5193d4a452d1f0690a15045142849d26e0ec1424ea7e5342488913f2e54b1135ac5044c91d11a44418a8891215b5051522c8597e24a0a55054529a4d4b183d83da6a8989905149f94b2cc8b0a0a6e1a48e8b653422c891374542224593923ac589baf65acbf13526e46abe2c223a04fac694a7e6154b14b66c18a949335ac5148d08159444813aa5a7e225410b34444e41ecb3a524f49b846841a52a5a9a08d474a085088d08d474811374453b464d9)
(k 10 24 0x1290bf0328ea204b32744a49905b444c4a9664089fa52a08bf27a2824c9420bf504b988ca964681acb50889964a42225148112a2d94210d22cbf02b48b1424c8834241324e84189094240889a1a23250435a5214214288841a524745a99654852c8134c5644c911364c511d1431b22049a91d24244450cad4fcaa8889a636829616a8e9022f92d0a1264af82f9a613b47c8693d2264cc5a95b196888409b22cc9a89485f2fcb909291f1325082529fa2215b23c4852913f4344351913a4c85090209fa1a20494a221fc910a111120cbb04b4255410ba5089d21a20d5b08f21a275131a6848a59b26288c82391952cb309f919044d5521a1428c92d4fc4a8472568885a82054b34c95a521a64842ea3a628b311a2fcb914112a1721f4b3132b48f60a32645a8044b508f285110831764085a93a1324a88c9134842c28c8f208b444096a591334c8e8898d313b51c154812642652b2e42741a65d8a316a4c8a12446c8548bf2821a61554447b1b24a41ed2d11f52434d432822265f888832932584a084e8479323d852c5f19694a3203da264c84ca322a2444654f4c511326686a7e09695534c4a89125257ca58a917e364c50c51d42848126a4744c88d1b412a5f9412cd4d06c84293d0f26c8bb5052523e584504ad18e1323652916115a4f44a89b13e494d32849590d17e2922443892113a4e4a904b52b14544c0812852b5042fc8308147cc52d28882540f48b095916095534d312d4a44f94211f0ee509060d347c1e4a69291461fc5489f4f4658774846c82264ac8b21a69a226289d17e5c88d16a5280914ad551b2494c521a0d227612f34d2b4446c8aaa4257c86ae65a41024eca188311a2b4698b5495414541092425054d0c29552642349082e92b15911228e959324a81b49959447c908ea2d4a0a9a1655448f9772722a25054d43492852569454224a1822496aa2958a6a922cec9849aee4951d05c9a65248ea6a688499154a42e42825a489051ca593b2b6b9a3e524c9896a561350d45050d11f14734c8d58c5f48687554d4d0af20c4d51515b494d11ec47c958509414945694a85937232444ab))))))
(k 0 0 0x0)))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w6)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1.result
