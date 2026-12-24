import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 115)), (Nat.shiftLeft 1 130)) :=
(br 117
(br 135
(br 138
(k 8 19 0xb309ea225346496a2464bcb11310b14ac4ad3b246a4819e4a9190953252b57419210e598bb4ac6d01365aa22958ee12e2cc678b72042769592f0b32d48b18a2b229e15a888b51122b457a6215e49a5e648a715619e58888ac2222598448979925245898a2225d824e544ba94624c52c9195e648b317692a2e2624ac589270a748c8b8ad05698a2c54d0ac96a65a1a2620c9444a7a5629c4e87d21a12b2224ec988950ad256979922ac40a2e2224bca505aa5629c5d8b721a4691d05791128a918b523247c97829c4454f16a659074ac2ed1713a5895211125e58888a9e22c8b93b12f29444541058a9e8392523a9082252f1661665292510713d28c5996d32433c28cb5474d1)
(br 143
(k 8 19 0x46c8c9310b1484294908c116ab28529a2102294304d11391f4b59aa2ba648668c50c5434458599433445690918224e988545432b692a822a49892118a4643f88b37633c33a761ecb591b2869f8b8868a12435230d10aca86324548bb0448a7344b328c2d4344b31769283253f2b4324538a319e2b45d9aa08b2a4464b313f14e24c3daf660a3a27a16a2552b11616613d564a93044acc90959664f4256c892a5883d8d50a930467b0616627e4a8c15d45185399a0bda7e5da42888ae94f246146254304539663446446799228658ab229e17629e6492a5b446ca708b50429cd14f41f45754f68c2c450cc50d54ec8d8d14842ec9ca4a1252ec588c933535)
(br 103
(k 9 20 0x8b14e1822945789d49433489066a4a5acc916309792a4985d92332c24c7b2ae29632c1264aac626ab9aa20b54bc4f495132a984bc9d99b2ee9e849ae62982bcb526a2929289950d2b0810a712a588bb095334354c50264bb2546d0cb1dc2826291690822d632ae1254bc65926ad8519111f45087712f2bc53845ab252cc104448b304a519a4942226697616a0fa5799226a628b10c124a1325a8a895d1225b44989b324588ad9114ac950c112a12a264a31191125284a956334628b112b2ec464558bb1b422c918ee6a89a8c914904d4a3274c116a2346285199213128ccd4bc494850f624a3048c93224a2a28c8b118a6a84955b28a5649f919119594a896d4448145c16a1461024d8bb2c48e85a932658a519a8680832144f43e95912a6aa8612a22535165154388204649464d89291d0f624a9e90d544af0c91410e20c61c51d0a192a6489891707150c2a264a4a4348491a5196a12526c648594af50c5388d24e5bc9905289795311c3488b8f6264a32461541026a8c60c61c43f90e1461fc3e86320c28c9a86322c13518d3d0634744d49f9532565048b87d1fc474928e2579821390f252c4e5213544e4908691121c4429894bca48c9314d1)
(k 10 24 0x22e5248c88b90222e379350ad50445c5a92a2821272d4cb4342244a94915a5048b90d1668485a92b09b16e928a095324a888549174742cc21c1e495304849412963043553b0d52b4a30872cc959530a51aabf8958f68b82b288a5612a92832cb3474b554445c2aead93512a8890923248cb109592a6685b8a31322c42dcad26a4648b8cd246869212ec2cc2542dcc154410e9a92b22248ca91232b4869210b3222304a08ad16e5886090213f14623a98939282a88812d46694e15b3064ed5113b64cb988b95b54ca182553525e4ec8c9411025882c5512b250464a9208b8a1a4aa8892a6a2c4bb135524b305cd4b2ae54c22e98ab6504bb1514e4a711b26a4648b94123a4c49c89395a3350d242b78a185aa3a4d45488ea621668c8cd2460aa94942551232264a09621311194949a9112a62c49197609a91a574bb0da2b4d503d9820ce598b5274494cd45c12a2a42544d4a35ac1468bab65d9231025384245d9232c453a1a485651a222c26aa589aa3613b21d3916722e9897523225654cab895b0650c689414bc2969888d14a25e6493956c504cd029d35434a092322e10d2a5192c4908236538d121c8c92722e1494d4345311171265495b0c92d45254119697829ca915a58893a720a74d4cd058d191a21cc658932a65249aa5e45841c4194a2ba1e49c9aa5042a59d09d5b42947519a2c5210ad16e32c46ca50cd2969a81165690e2c454a9a41d0d594c503a93b1124acc11662828e87915e28454887156344468a7941127344bc87904d49522ca90d14741e52535404a8871a22a94d4d4204ab9611354449188d94b474a904a83aa462cd3529a5b9822342dc4745b91124654821cb334421c8909096e3447515e0b32a4a69964e4d50b721a6685b9565385b5232be304518a910e1561a49d276444434b7111504b519222214e32c9a8c15246483053505ba4650c398c92d49394f2424a821c5ed5f254c18ab29a84849849ab62e6212a194b2a6236c8a6a25ea4860a5612b444b527626a144ae9792769194f24e0a746c6594f24e4ec3e90943419653a4212620c9396128637952066a2290a8225625632d4106f12e4d54f0b729c505272125996224a4c49d92111124a9a8349621828488896a29e29e5e4c111d256484d512b27e5a9092a42a448cc12724c49285aa3a4846d0b118225654858a424942351d1361965a96624248c5b8cd434bb12b11b053aa624c9893b0d158d872861612a55d4d4a7845a8208312654ca49521aa68a5e26a9386885484d94e53c574812829aa461612a44ecd50f2344a099916e10214e58af2525210d14e4204a68a68b511253c5b9412925889a91a4e50d3153d))))
(br 131
(br 98
(k 9 18 0x9a92912b504a7895a661165a8358bf0a5434468548af25c559a20b110e6ac932fe2524ad530ab4cd170cd02e8cd47c3c86b15e2fcd10852a4102294d12b22fd1509316218d0d13525608b34c19cab17e688504d343434d530669a2a187609a0fc24ca59350932c4af1564cc334bb45d5b14126a4a49c8a548422c52cb195308b08c5892616228e558971761a2498e60ec23e979a645c23e23e8ba6650c2669492626a6988b8948b124c69a2a4f44a5390ab0933452d09326a26a69a1aad82fc998d14d464899a725043552d0d14a48a80f2b995654d171330810f62151716e90ada2f8458458da04f534a90c922e8d93906d11a8a8a98558a54d44a517167454d10c4a5a9089a917242156669021a24a42ad2f2961a2968528c912b2a51502e95e1263c8bb0d654d1713510266ab622e23e3c88f9162d434c34d4b56c669214344ad4d1a2ac8a92422720bf46cd115210290a6a2d44cc294a91532351709995f4846691210d2722b4810f208b8f2528eea0969053d534843c94d057a9a4e5594a445c45d5917e4e49a91f32434421d352526aada12934454d1b2b634c2426896b16a1cd1f1211168a858c9fa8254c9d94d43424249a2ebf8e216216a8d87d0de53c9992f0b74d427418caf9522ed2108b4b422c24ca94a42c42350d454cb)
(br 88
(k 10 23 0x4847d1211063046593a27a2e84eada2a21f4a393b27a0a31fd2906313650ca9a6a5ac32d3316a2dccd07f2b4334418428be2b48d0378b55b4ad93318232d2b1210a347c424b716a32c2d52b4342b44fc1f493146659330e61aa32c9b16d12d23e4ac479832c6a8856a660fe32d5f0ec25a3344b50d5449090617c1822187f01ac7d3543a88f10a318a98e617e17e3187f5b408f1cc5f8894cda309d0de424cb13322e4982a82f8fa32d73022e3f9822744ba6641845c7d18232ca30cd26d3514715318cb1865a9e2a68d88d87f29e51c7327628cb727c4845cd3516e2424c893256236608bb1564a44889d4d49588dada1354f49694547c8a83189a8fe22521095a7a17e1fd1b12b47d510bb26423e46d352353304c9765ad0d0670551112b44991a26c60860af623e304b995357c2ecd509696d11a99a6a15a64a2e1295b4ba96729645445c3ea8a0fe2dd2d11754c9e896a9251ca192f16d0ea2dca888d8c14f42751711a4bc4cd2d13d445350b1a5a4d50d42447ca391127a50c9989f08d434098b72d49504489921c488730f222e6482053553c4d4bf0631bc6082fc2ec8718c49821c44976238338bf26c4f86f10a17e4e89992e27a1f4c9063304950950a34a49096e15f2860c25ba825ac9a831a6626a848608bb45d4909b12a1928b9210bf16ea493b5fc1325d93307316e8482792a1bc2145193f3248d09702e97625c1129a88553c4689e1bc4f84c97e274518c120c05521c4448d4fc1f49985527c379965985249fa521468d91f2c222e354645111115241928d96729622e998fa252a288b93f42445d2f276a688d90922e4e832d1b2560fa8f85192f42410a8d9472a24a495a9a176275171111090bb275176342664e92923e44451ada2362a68487d07d13a8b83ea3eb584e83e93e22ebd8849962c2b68659121e82752925e47d4f4d42521f49922e47c22299afa90853c4e96b2be3e8b521245d150b70b74d44fc99a222222dc8d91f25228c5a8bca121f4c911f16e55c9593551429e9499610632d152345142249a9512ce5d46094d29284884af252cb5854427a7e194a19354bc9d84fd2f13f4a4b511101f49f112428490a61924789312e3045d8cb4d459a660fa1bc5a9711465ec84a3e19f23e99a5645432c99a429e89d93529a2fa909150cb4ac0fd17434a9)
(k 10 26 0x1472764bd492564b43054124223450879125149354cd0494593543caf218254959135424868b52fc598c114a19ab482aa7a4bc96859a124ac2355913545c4c8234b33543f892859a6a0ab4d51b0b523452aa20304731aa32d1b2562ac59a6a549410bf48413e598889824d4264a90c11668b921156498978ad11653c508cd1562cc24c6892b166609a6156a1a6615e344698a309989716d4d4a18871262cc4c9a226c3f85a91a34c658cd02652133422d352dc1cc4192b22e27c59822cb713e658d13549d04c97e196499520af2cc4249f8d122e548424a934c4bc9912225e5b8549466482d4a30ba96a11a5199211a1fcaf27a13628ccb1a64d44d4b713d1a25486892f1926a8264b533426412a4c99a20521225290a89464f425a8b94620c999436cc458518a524a9d8a933614650d833041ac294a08c111a2a4889461ec33463286568518418a32a49b06334c324518548a34d40a368c9987d27e648c622c344cd0af99a2952115a15a8697e0a31a26492e12a2446880f24f9925485651727a0a58fe4d51728c4c8b33042545689b146484508d10512a43192934c13e608be49852c668bf1112644ad412123f92914b08b9411fca79462f65f83047f4fc1fd2b32412a9a82f952334869a6126334d507f093304d11d4558b509f07530452817e4089914a519291fc2a8971352ac508b31512d44d88d051982434305352526989e88d2a41352fc90ab24a4cd0469666a8409250f22a43a8d52b49d0b30668a94a48889b14a5a85191113521c2a44f51127c12a599aa1a64c98212b296598710a31664c49e8998b54ac950cd27c21460a6a344c92251f08910e2ac2526885699220c698ab17e38827cc91543246311716a4d8166a896727a2bc998cb151294891a64348d16e2225483889582784684f2a44388f15e8b8174af344344bf324524cb1562dc751470428369092a4a3052d2d24a4c49489da365189114b2bd170e61892a5330734acc91a632c5b8fe0d10d14ac11d170429a2579650a515e4f851c851525999232c558b724d150a50a545cac84cd2b1251494ad1713d4d5111252dc4ac54932222a084c84c95259812a2cd7d1744f42cc5f94327a438398f611a518999328884f4b391a52c5fa8e166a088f9562dc19c8b8a921a5296a4841fc23423451c634ac4444b08d2229a92a03ba668b95622221d0d10d2dc4cc9590d2640994fc5b84ca5a2749521a9099a10612b4944cd350a4a224a4af91f1f4294991294242a2998af08d20c39a2e4a8ac89922e22eba89aa964849e95204f14a09e1f48d4fcaf818c4f26445c132438a91364a8528a920c15a4389919c45c418ee13b52d2547c25c93093152294608992bcb3354bb)))
(br 132
(k 10 26 0x16e18214e4f45193e4a457818c952dc5fa6a2d46489983f83f83f8e61823a92a0fe9483915609532c9b23213e318cca9a13d254c911a153286204631465ba6a588524b39029e93729cad8a32e29a8b725e51cc115a264468519aa3244f427e2ad3d4bca185252f534305551334dc8c8658a329a11a4385254d1346549d15d14656ca38fa14650d711569a96226a13f2f25898750c6a858aaa325292a411a54c9a87f15e948751aa25e4f4c11926881d4949a28a84f4a689aa8e5888d1322b45aa1a16226a949671350f22356d26e5897b2e22b25d4a5aa64bcb39611354649895216216232d191466795d02c535119274a688d1922d4cf25226a534b093113f50ca95944d44fc5d852d35286588589922d5292ba4a860ca08d5162152a68d319e2d53352417b2a45fc1f46a8b893a5496250c144bb19ea48d3296a3858a2a145282588cb0b74b42e6ab827cb75354726a2324d4cf4342bc2da4d49890d26d6528651c69833d4d25e224a191a2a46084d4c14cc2144a4b515264826c549928a9a212f12e5742dd570b75343e96227c1f52508f2a44bc16ec19625184a93a29c508bb1a24e4db48c5982cc538ab0f62d45f91b2fa948850a348c3255d1820a912550c4689295a2c64f97d4442a42a49f5b4222205434a4162948a18b3445510a92869189185fa52688aca329f8b689f2a2a08608ae9929786486495216d50c4e8bf2c4db11b4351f01d45d11a5189d0a9a5e2bc09357d150fe29a2355114f04f4bca926a12f2b4b112d4a42043699e519920a347c67ac208d33cb512f2645985a9761762fa979410a7ace9a92315a15153c9796a4cc4cc2c464899ab2a28a7a5e0b53254116d33d1f0cf16aa4a22171071534aa9594549f9352522a298a36044a5e5a9350755342d424cc92bc599a2051a5e27c5994d12f0c6588950a746c5da6a14929a998999624449795226227e5551125a8f8594b126a4cd1930447ca882628f97617d2ed2d28214654d515d448d8315159c14e2cd6729a99847c9995106f2cc274a926a534bb52c47cb39513445d48894b4a43052f14b14b2744588c9822ac26a072a89021824587711e2ad2f09a87959c4f85f3261023a8b5a321462047f135544b1176678518369522b46088b1661665355115e4ccc935517)
(br 134
(k 10 24 0xa7564a3a3e24e19e959960bb474ad0439964f4ab8ad132a08bf08ea462649c96e13a23a53a36060ca349ccf16e24612a8f8b72ec2564fc8baa246c9184caf2ac88bace11a32c46cb719e9e8bf44421c2de439231465d8a899e2fc2fd3d5345054d4fd2314d53c48d3714d14c9d96e49c3e8a6a4635a4639a3657c4f5532dc48d371461469d9412d45142dd2d159534a0932152264b30549328f85b95a2ae5d92b22e33c51c4fc1bd51056c994fca787951d270a345cb189f91750449ca3a6a27e48c9aa3627e16e5a9354f4146919761765149e93524e2d4a889e93528c264a095d2a25f84ca3617656a3e19e95a221114ac1521fd2b12b454a4a8e4848c8548b50a916a918246ac91151c9096f2648c9654fc57d2d1194d41195fd234ec27ab58b54dc4f49096125a4eca49372f65c49a8fa06f4ec4ec9a8b74f49f854c5b89d1fc41a8e12a4c84c93e27a4b42d55d5451b09aa4626a5b937166a085182cc2f87316e1223f89351c990534a913e13c995ac9aa4e6596224609893d12351ca72724dd4d09ea469a9962dc9d89ea4e47c1565f91f11e29a14d4f53514d2fe2bc54a4648429a26c659522acb129c9da3614e10a2bc5f8b14d46109196e17e2c54d53c232588a91165849c858a9a16e9daba1531374ac9c94e49c8f94f1bc224468469021965356327229a4e456aa62b2a3832cb15c4b50771162a42942bca68a95645649182053727eb29620852c53546c5e54b45c2b69c97f2d65842c5570ab9024dc989350d24549688b272484cb23e45d413144ac48c658bb264205350c549c2b26549908128c2245d0994ec3493547c8b83148fa6a15a1226294e2d4b2a362820ba20445c8546c10a8d8a35ac1e48cac20fe4c84c89192732c8c95a2464b42651b2a2204b703e89922e8d820c9932c9a8b2588544ad09f14ea2856a7228c9a848cb716aa381794e4ad47cab17e12751c5447924647c12b1e54128a51c9a8a39235248112726411f5cca99234fd192c416b27ca886711e589832b658c4988c8b10e624cab0939624e44594629c2469396a2c69599e2464ac8f97911b2463c93912a9e83b92b12b45c9189516a0288b51b4a09362dc9909915145c48d191e4589768899a23e5049a89119a2fc47c0918f25389115e2fd4d15229a4d4a53146680d646a9a5a8ac8a74751b08f99e4c8528af9272564ec992ccd1)
(br 136
(br 139
(k 9 22 0x1365a949254cf12629c4c87f2be1aa5d9352322a426a2323e88c94928cb11160952926a959142464bb0524a31aa5895f0f41f44d1932a4a88b55742ec2ecd55b42845287b1464d4254a91aa4689085196a3681d450893aea5895909a1b43b85886b1465d9675344fc484284a89625651f15e0de5a8852cc15212a564b10aa2bcbb0f260c2c4a325e5682664fd3513f1494cc51a3246c5d15214f47c4cd6f2b62ec1fc8fa7e266a689f93333c5bd1b1f453499a4e0f2a883c85749587929c67a663125d8a2a3e28c28d2f16725e3e8da23e23e28c9311207f24d6725e13e28c599621521fc519762669395a60848c33d27236c192b26a4fc20c53ca294614a679534bc2cc679515d459c2a52f0a926a4a9262fa28c5f52f26a0fa57a5219e9982ea2696753427c7d0a79664682e96d25428cad2c41522c64bd4528c5892b0a8ab648d411514d44bd3327e8f99204a94e48cc102651929c4687f4cc26a6094626c1fc26c53aa213e2ba5151f29a4951908549cad2520ad16b1561ac8d92f4cc26ca319718d49011a661fca09212465384fa56256a785194f266ad82f84084089b0fe47a92102ad84fa56948b58ab26a28c4d80ad6b29c24c51ab68f9622522344cc4d88511a5896a09f07323c24e9193613e544a32c43688b0e2136244c90ee1464c84d5272544943f860ab62543886094e26ca11750a30e227d5127e29cb509b16a266939191265599e0a14a4544ada4a4d44d4b193f14f54c951354ac26d230774844ad332eccd)
(br 149
(k 10 22 0x10a9e8ac83a9422bc21ca508723e494ad0a75d4c10a732c29c33caf3545a82ce0c6658fa4896d0930c25693d12e2365789396a5883a86592333214e5746111b24e26c8c8fa264b10f611a5a83d99e11e2b43b9251421a62b4508991260c24787b07b1fca73042a246c11d332c4928990b13243da521a64cd1f3341a69789f2b229c47cd39263391b09f32c6492f11e4a4cd034d1f2b48a8a728449ccf27a26a54c5a95e25e2d4a506795e6a84bc9e9a627e28e6994e23e8c8538508a51fc9a96333c33d27033c5f24c268cb1323198245823ccd112494244999961365387124e0ae9221fccb2362bc9f0a7284528d30da1dc45a422ec27a47c9799253c448a708729e5d84993d23e1510865395923e2665d89921c55c9fb4613e29d5d0a713c9794f3042924396a16a19626d4d0732143041fc8a98f0bb5d45d53f24e65832c6356c428fa31a13627e29a999963555d10a1965a857a9e1e826ac482c83a65885234b109f8d532d212a41525d8a109f93d4cca38498f247c21cbb30425224d3d32429c5d96a0c21763e8438489262a4cb13212e378b690a2be2a4a788c932608b68c934e6451f0cb07d55c8a95111a5382e86095a29c3e89b0c92449f2c42c4488a723a224368a514234c1b4a910a9096625208727c9482be359294cc4daae03fa66494a78b52ec6703f93e4fd1b25e1ec3303882c4cb2a43f87b136198ea12708b4d43f86658c3589b25e23c3d99e24a2bc589bb17615127a33b4e22c2ec5892532c3047d092b162b4458f61822a45792523c2a45888f29c9314f13f24a53c6585a97655d2350c2ae5d88f8aba7e43858a8613e3552909b19cb317911f4844cd2924a49c990a91660fa2cd4f15d2bc574548792ec4fca79821355746115a2ba3248b19a16215a6a87716655c1848719e27c0ac6b0b31bc34e5d9260933048f23615245a6615e544508cb19a2b45983c9823248aa4a056a3e1ecbb1921ac4f88f99e286378850970d6588588bb26c2c5270cb1925496a2da176928aea3a49c909323181826a94e32c4d86a9662da948234bb2d42a4c906a8bb1823a96d10e5883a88111a3244f8a116a66833447cbb4cc2a42a55d0f2266649291f44cc9e88523a4a48f9152d424c8b0bb49463133242474991cc95)
(k 10 21 0x264b10b14cc62d6b0f611a5b84495a8c9650cb51c2dd3d0cf5ec162c183a8b14fc5349faca50c2c4a496d28e55cb88b6a6654d29053a7e2d44fd3328e266a7a7a16a8a82c53f4bc4f4a32a419e4a53f1332ec8a8ee1150a1a7e2865aa7a2da999524a84cd5d051d632dc9f99a34c5089fa860a09625b8a797633c9f8d34f42ec3e95e2944fc2dc2553d0752a58309527a9483799e4ccd548429e4bc3354926a2fd2924219a0cca524ccc6a925b4469520bfa9e2d52915a4d4a0a7e19a11a54aa20b54fca09330cd27e9a90214329aa38a3a9e282a885fa663229a9662ea544a98ad0c14d44d56d2544a499a42588b587b0c905aca32fc2fcc93345283e94d2c43252f4d4a184ccbf162908b533c14d0b11f4a915aa497b282494aa8648a4962599712d68aa4e15a2a415a5885a9521aa16a54a7a10e554bb0fc4f47b07b24e4a8948a619c2ed4307b0a196a4cc2c5832a49297e1a62c64cc2f87303f26c46ad611915ab582e4a4cd13d2b24645f8a0b2a34c0875c56b14c2c44757517e34c9e9956e434d830c62b24f5431434a4b31510bb4fc4fc69c51b22588304a94bc30428ca91512c4bf0a705f952589021922a24fcb113d3045f96614e324cd0b1946062173644999822ccb195127ab593e9a89a8979522cc558bf0cf2d42fc4bca916a2b43349f1666491617627a6a8588a304cac629c953344f88b0d50b126cb315d29417e9e95290a3e1820691f49483e91f0de49c9488c8cb2a619a27e8ca925343044287f1569e831ada998aa9322b49f2c44582c49f2524489486689a8b120c558ad1962dc5a89f8459822543e8ab0cd2c45a8711cc1b41326099a2b4559a64f94e4545742bc4fa6614c991364a53f2fc468a32c4448d304653f21c5891f29c28c4596e051c815747d1162644cca711a2dccb1492b4162538539166a85891509f2ce1fd333244a49f8ad9674cc4cd5d54c1628f94d0b10b59065f8d311610a558cb4cc2c5290438a359c9494711a47c4f8af0418a31f4b129d350a48bf16e0fa5349f996234b123e29cb52a451c9e95d14a1f44c8af2662fc8f89483e99a28699865932266264bf0a72dcb14851b)))
(k 10 27 0xa092525251c489662a4538aea721ec264bf47c978b111e2422349b97609d264b71214cc2dc5393317e8c85a83893a0e2528948f20c54bc5d91b0af96d2d416a45a9a2745d83c94a9586793e2cc6d91a23632c4f8b716648489055897916628bb06291e958a324a254598b72425089785352f13a528bf1462145b88d196549650ea1334a408f4a4c546c23525046a4a46ca30b52dcb288520408b9024798a4946d8b3196a088d8a68d22a415262a5e2825e48d9020812d462897a361d45f8b34a4d10b708126629214a48c791128b8a917e628752b413b2523e83e83154d48c999962465191711a1244295205a91a26c8c81f56303ea9e2d4aea4624c99952658ad4ac17e54a4211b15a4f4ab8a9314484cf12928c810a79965984bd232825b8234b736cb104cc9ea36548b524a10a0f623cab8b12b44952325211e15e928b54bc4cc97a360932b44f88f18a26c5883c8a7a662545a95229e5985a99e65a565044bd1f05691233c498832ba1264d8a896211a578298b39162d49782b42c9462c57b53427ca884b4294a596b5440fec1936518af246568a59512d459a4a25e0af2041361c52f2b43189f0fe51abe12620c3993313609308b1fc5783a8f2568b1534a909193625e5798a083534568bd9362c620c2ba654ad2b24a44dd4d2fa2b61fd2d28d510af11662a368b86992301752f22e5789712a27c5a8a917e4785a9230fe2a4a30c508f2a45f8da054a7a4b4a347c18a91aae1361fc1ec9e98a09f2ce579a612a23ca913b17e2d45355115d2464c497b1234ca346cd1051a3e6d9928a88f8c924a29e5b9194d450c574c911629c5592f10a1529183f8978a92f6518a892a5649894d14d4dca3266568448a92662bd2f45cab89785192a688bf324344d30a336c908b34544c83f99633c5d8b700e247c8d946a896d08b936af94d0cf236468a90c92b423c679968a8b72864fcb51aa3048ca3a14d0b0823d4916ea78b52d66591b2c4928568a917e2c45182d54d116166929965ac2d4b712546cc925e03c9964bc8d9526282962d4a094d15651a4a0aa8968ea5199264c558a918a18a499334bc5985696209b54425a64a9253428d231568da2e18a908db05294746c27c14627d1b11e1d4a932428c48c8ba5e5349996a14622c558951422741a4b510292823d1b2e2504c509d2ccd145424a0c9494a318a2c45491d2c21ec56ae236c95a3e1492428a92b22e8c93f2a64d527))))))
(br 102
(br 141
(br 93
(k 10 28 0x5342bc8794322e464254938da50d7910f6641a84314317c9c919095525311171ec5cc5b8c51a61956054322e4e53f0af25c91a221334650b20e02bc5aade2fd3127e25c4183693f0de2fc28a4621618c3988322c1e57d12728c22c51d234651109e92a43c519655846aa1a1171160ea48c5586d1352545b85591a27e2552b52410e3c8ab23e2d50d04fd0d22c99039a3e2a213462a1a48c87a7237447c27e47c6d1561324c48b4344347b11f5344b8dd2468ca222a6769222ba2d41329f8972b23749509935451c889161dc769354844cc4e8989da2169197a1730af4cc5382657325450c515212d4265871194d42347714905909926c9a92a12abe87745d1117a94839855849c9903091a8b8910f24a91926a8884ac9923298812a8b899444838ad4a49c87680da57855a2a25c2f84ca7e2445a8998512522324ca3e2c63da562b22ac4c95345c41a224581614fd110ba252564c51a643c9926a1bc7691948448c9584f0de4841ed0f22e04b1eca991f2464d50b1151da45c37a525e94204c84cc9943cbd2a22f2908869165349493510d4ac3b891464891170bd4fc5453326a4343545689e12a0ee9894617c42c94a3e2bc14345c4f53521a98a1e02f52928ece85e96e2e8b512a4d442a4226622e3885b8ed11910c2e83b45e96a1ec8b0b527e4a8ab4c42d50d15d25211a4a94628e16a8393105ba8e4cd2304f4b55b5170951da51c928ab50c136b6aaa28e07d2f45195323e5b53f4652113f09545d11264354224bd0ed17a544b505ea46878490bd584888f224213224642d0f31a1325a8a9a660f648c37b5a27e8397a17a45c2f87b2541ec7711717a5582548a9532ad1105d2522f53509714617a2d451a621ecbc9153b41464cc9533222419cbd234a14244248688a90d464a48868a326655ca29494d44352b11513508aa7e41d090de43c234891dc918af45c2dc16a8691523e22e878ee2624c8b227626286887a2e41c6e9234844fd2912309742444891a0e1c44250d1a91744249e9490e25146726a454a881cc5111a21c0ec9710d22447c2bd0b41c48a6228e06f12ea3917264425352a290815c9910903b4c48a85720e4d89d10f4842123b851c3f26d3f0264894fc8732c4cc2350912345c47c56491a120ce57a8622e9a95124e46419d150cb12e3784ca169484c90b08924a9891712152445d2901843c8c641841a6620e3e84b89b22509354bd097444b107313a1222562742851924e42c5550926444416e84a424cc752762168b83988c90b4441cc6313243842c9916e0991cd115348b0710911322744cc5ba1242c8b35424614288927216424990ea4eca6814a2e21643826e1dc511242c8390522846e92d073224aca6a11226a96843a92292889090a21e4d52541bc4e96226a22a09d4652324e2668f9432a24d498a7e27e9088fade03aa6a9f92312326a9996f4244851704f11954c84a1608b1f4448951312644c51703ea662664a8289328495e26605ba4234d0904b95e8c98f2fe47d47153534485232762668b9452ae1b4488de2a6135564b2945272232a994329a9988fa622129e834d3348c4c55b07145c54c4cca6a122a65949e94b31e9c8a9ae245d0b1094850f2f4c1)
(br 105
(br 133
(k 9 26 0x122514a98b52f60a61f44e9311332323a93e2ac54c0e6a99122a4949192bc49411a2dc8319623e538ab10ea98254c914e2ac438c6084952464749111071843595e494438a75ec25d670a907d47c77097182514489191d23140ea272ad887304d492329c2b6848c12244f465a662662326093a21298829d294949f0508c126284865a664941f51f13a5ea6a0910fa16727c8f89729d111115644484b88f94e1125799216a748bd4342325b8232438b715e549770ee204a69314d45585c5352624aa1e0ab4445b95910a2a45096a1bc1b4a725a132ae85b21a4d41dc9109aa72bd84c9123051f0f620c11130499091a224d43996e1dc3d8989561325ea1e07b2ac2646f0c120c5eafe2f62446090f0f620c5f08926613d23e849291d4488c50889825480f4889822649493329c55848820c752a25644c9291091ed57157224b712917a14e2896a4f81ec9f06b0f64c85b899a0e27c3da5213c24a5eaf613d1ac628b51428890d04493e16ca69310ab41c99a6a1292224c8851022f4632bcd1)
(br 118
(k 7 19 0x8a9554e4b095926a119454c49422a4bd2620612f5291321426484694610f2bca71962d42652105096a102448455290895344a8852bc26ccb05097a4b82042f5312246592116a3249f06d02ba625085108f1c43a8534af4a4ac8a68a15dc53420ab648426223cb54bc99089131534408a68990d65a93528c29a57857a7a5649c93525e53829cb091e25c5ad1524256c51952848c5)
(k 10 26 0x26e15620457a664345c4bd0549494cc5e8953044a4a294929a1e43e8a90c116e889a211a4244d992064a7e434a928c2125b8548b52f44d50f1070992f49b0b743441c869921924d49f0b50a31525b89b09514623c5493311a5785b92215e508ad04e46713132c2e89cae21ecbd14632e09f20c50d67081254d12dc5f42bc5f4d413e548952b490a120ad2d4c9047cd127e23c4da0e32c648425212625a8a115a27c992329485a87494914246827c5a8af4cc948a12f43056b05249f4cc23c4b89f0a6959922663e85e89c8b52050906488fa763a4b52a286826c1c48f0b52dc4b9332f45189f3451522408aa7222aa49291325e896ab2234d126a21e2e243cd13047488f9354843444cd3522a09995e2acd111f2646595115a2dc468911425954701cc992a44884b87b1562a4479a230e92a5212127232c5b97a25a4c9828384a5334644e49aa1a4e89480f5092b2584a88a10e24c4ba992264a493f08f0910910c91cd3f13f1a456c790398da4c8baa4615a8aa222245080ec23c6a53f0251124629a1e93b304245350ad1562b6609a94249f06090927e47c4f5314d50f07513227c88a4213123213d27e1bd333250f2a20f2a39212560c1424658af26610ea48952aa20cc112e4fc4c53d075464c905127c28c3aab60ea27c6903aa9a2b551050992a3a6a1320c92462dd352628492b23426490895ab227c4684c5353251f03089998227e51c710c148c4e4a114b4bc2769fa6208d5352b325150b0a924d44253125621250891132485290b3a7a1928c8511191d42bc8d10f2dc1c4a683e8649829e8654c913448c848c2167514750b789ea7267cab8b3aea998c62ea18284a8e0ea16a4e4baacad1860aa214d5bd2952451cad94d272292a893102653310ea48b729a5448cace16e5841e4c11424c53d08754d5d15347c1311b5491353049f0c10872845a89748455c2622b42f93527c6089ab0ecf89706089e51cc3a3e2625784d899a6287a562de47c9786316f14927c9791f4cca28a34546ccc19472ba53456d2922a3062bad9a3e28e2ba8f96f464246dc89f2ca32c132b09454a4a6a660914a419699aca1468a81d87d12221db329ad185b88713e1cd5105344b21cb502928e146b08570e6b584f8218e62c217c9716120c5842d16121c132ba87d0e221d7765428c658990912d45693616e3244f88703e8b73253d0ad4a5354fd112a44f4a389e89785346d06d1342aa7a04d9374f4792bc4cc5349b95e2893209ba7a4c809ac6932918a951c0c10da4c8f21947523e0da194b70918da46a2204da4610609b654bea7a889324ec5f4a98de1a41329e8ea47c4448d43c1230f48793f27647c9696e1824f9590721141d4510ba1092dc6909f44457a6a131246224b714219f2344fa2216e4c92d4a44bc9895608f444054a62948691564fc3ca222143884448f0be4ac9189f23e4fd4d08f2248d2d43044443a96e8a9a204ba225490913d11f11e25c989524ec4a831a2a0da0da389115c44f48893e648ab0ab22a68a1a53850832d350998991964d42655b41c418690ea29d29099304a92320754850f011e4fc299330a11c4a70ce4387d09b029d4561c27e99aea5ad191194ac909320ab1421f5330ca4095213211529a4782445126c1c4a72a4204a12d51111a09d1292344c9312764bcab08d08f2ac11a5392e26c3e8308972842348508d0d2214b504796a25c810419426083495207b284af44407717c4789d0f6559114d420494853942275153442345687b08f156152538ad10a14e5089488106d1a423ca92d465432ca91842045a8fa02d47b0ec4b8a91a529d3f0a716a959212640a40723d8ab2d44285915215229c993451100f6349421d40da548a214e4381ec37147484478912924ca221524093b30414e13f5d5510fa14ea391f1752564fd334449a9212ba8c93e05390e16a548ab444444d1434c5)))
(br 101
(br 96
(k 9 21 0x14629c554969072324f85383a84649129c25cad27c4a8a30a90ea1f44a89114649d152168885483298a42d590ad86295222c42c9d27c478a320449c18a1849891921eac8a714625a27490a7a1d44f462a225490b264494425330554d4a18b681cd3f25e8a9354641942a51545ca8845c9ab225f4329554f42a2a4a8e28e2749193541c2322649704324656c3194e8782464d45b27c8b9530e68597a06f09650ca905e8224a929c88a420f223c4906e2144e8911cc23c2f227a8491723c23c7310950c1bc8786612ca697b25647a665486b15a2744888516c2a28b82223e9090c2b789903e5492707313c77015c632a4a986f20c18c5e88594e4389e82a47d2122143c88b88a1845b20422ea8845c811069a840a4e46426a448530c20ca0f4a70fa0fa15c45c4510618429a9ea124782b9325494613515253491953216848bd33e4aca495103c8b68885351905b5543c92d02411767c4d4465112a231431ade29ca391513542c5b0f21e841a7e1069398f27cb1)
(k 10 25 0x1110b50c54f50d22e22e2229f92f21e255331612744350b1da11704596a628ad05b8c51568693308b27c8b8958494541e49529c4350b4446a8ed13a48826412253a2e0a722d2b0f22e622d150511ba4a90b4452913121e5e85a8dd0b720e28c22cb5264274bd1da9085a8246869324ac8b8ad1362ac4f86d13122e27c488a2234c50ea28c8110b21e4481cca717a4cc2f44f95542c8c855cb7242768a695325e42cb509728c26c41cb722a5344b8a309916a16a989da4d41cc9d07529c568999aa155204538990a24844b93127c25c4d8792321441449f06f26a4cc8594e16a2048c96e10f464ab8a88a72d499899afa1164c89508125c3c8208970c21443698d27d310992669097a448988a721a55a1221e2124f89909f1368b826a9892922e5ed0b02569c9029488591a5a840a8e13141c27c5ea164fc9790f4cc38845cbd2448902f4d52161022dc8595a5844ca523085f5094440712629a81d49f2f50b22226430a3216e908545090bd2629491109f1a345c848bd2ac1d4b71292625a8949332324446111742d1514509722a4fc22c5bc5b27c47a6643c10d212a605b91626d3f05b454731330c221e558838ab05b25c8aa124188587d11918423cb71329193a09f09f22c878972b44c9530e61290ea444b992318c4c847a1e1314a44494d1ba51c4a5152163996e2464449990f11125c8c91a0de15727d2312325c9f89192143c4ec8b04b1314cc9494722a42c7304fc7305113c94a1242d530309212468490b2324a4632f42b4a329c1074cc9f88b16a23c539154a48784b89f0970218ca25c1444bade4f8b54cc53a2213e11245a3201224b88111618d3f25e5a8a70a4a668c91744485894a0e0531c52304ba221cc8c90743c99314a9088847896548771061ac0831dc5f2ac5b89788911717c4791508ba1223c9a91912212f2641d49111a16a448978a216a859334c45fcaa845c448631bcab84f5bc18c55a5e2628692b45418a50c85a621172569886f26a2625385123299a1e5484182665391208929c998be0bc3c9212222f93111218a8782f24410c3f13a1dc0fc9b11a548874fc11910cbe841a8e8a837915224332455092964a48b9315348585342591242d0f0a994e26a278834fcbd11727e1dc87a0e16a6e8e625e13c5585f011a2f9569889b43c4388f02dc7310d3f2b6222918dd2042868792922a65c1172a56f0178b9886b7a2a1ac45c358ed48c2f8dd23c43d0b08356c42c1bc23c379212244ecab8834556f0a948c48d5b0a941c9f88589a90b4249091118a878858ee4d83b83987d216234379092a48686b15a2744d96e3389f0b1a322869e9832565248b84253543cc989a919256bb92d1174a49088489e8ada160288c6d09352928490d22214e2f88795712223c8358c4d47685aa2e16a88a869889a842c4493e36647885a1e9884fab62ac57443d174444bc56d351da51c9591924228a6610d1069789293e1110a951d490bd0d49311774dc969652525556f14e54a2e22246494a5622297a660ed212524a391158c6345442c47845c8f2cebf86b09b1172a50f08121c43c831570c4a663148586343c1e454a5e538a39672dc2328590917f45488851453afe4dcc1a2e494625330549194cc8b90b1dacf93e918949ba2d88a9350998834fca99491194d49f091a6612f2524d48909fa464a515424a905544bd3d2244dd154244f5a111526aa885a854a2a9889908a9512de4fc97aaa4b4468c78774a49aa928b84d49884cd092a48c91287899822e38a7e0e29191243d21048d170a94bc9d9314550d034847a465484549f95211e4f92724250c652324343b90f4442a448d0915b45c0ca54a7e2662ac1ea6a2d44d88d41c29cdd28cb1))
(br 81
(br 118
(k 7 12 0x555292dcac8b113213222a4d4b1464a6933454a194527a29a949392a426454a4222a8b89192f29a5449c96a16ab88e22d4990a42e91a9889f8d2584a88389152a4194aa8991842249c92926a5544c90214313f29caf1151848f84313a2a4a10a90874bc409210874d425d7114d2644f4908a6a62265172c509)
(br 88
(k 10 25 0x8a81c42682704d0611c45d15922a49ca1a4a4783f0aa89e9f82254343d1705d4644651113f20e56c8895322a5b82245ba9220c222998e25744d897898aa211e4bc9ba6a48c20d2942427a84a1e37437525026c5d4544552306b22499808647a2a21244a5e18248d1116d09aade50d491354cd070d0a5e4543f03589e0e2448c125e22a4da7e004626d0916c4788a8d62b87d0359434253322488835a0e578449430e20ceada1e8b83245ba624848887d0a8821a4e8b89725e4d418c42a7a47d094348111712715b67cc791f42445d1124a26a3253f2422220992468891724e2683e84d4d424ea486503e94915614ab68484c891a121928387624e928c626a2d48487d1125b84d4baa6648519020c3296e2d49983924e45d3f0b718d150a8a6a0ee888b712148c8c9154349f13f21e08343c6255b4c46485c52141c4d483ab224212129d0d52443c2dc9a94e564a48c930445c4f88b8a73044b88d1328884081494d10f23535060b1297897aea2645d44c88d12115d114246e89389909fa22ad83b83e8865a8278ae5bc5b48491e04ba225b53f29c978398a716a6e841c8f2de21227827a2256c5bc9f25e8ba52013c5a95d5f53f11e1853b06a85aa924a49e94d0894649b9213129789f8c911a9aa1213542440a2e26a08f1c5170a691e2dcb541c11e5394d143425111113042d4dd54409da7e58c5c52f246b594e4442d4324551824c42d5110eaa48a4a52089464c195b086434948fa2b604311126c0da7e0bc5255b60c4bca70a725eb885cd3f22265c2b66753f222c1ace2ac1c49fa1a14e479294241dc07d29c98ade0a71943e822898ade5a8e2478baab614e1f84d8a74fc4fa2e8a822e6251725222ea6a2a554b69432a607145d071294d4ae91e46420e4791726e4c5215bc2ce0455a318cb5adea495323d5707e26a18948c47a924b427660a323748a9554bc45c20c5ed754545255d16754c52441a1241c20cb7a6a4849f0a70ee2624444f23255413d091092221f8444328ee21c06c1957b20c448570e229c20c06c970c90e6838dd1122785d490a220a7444c11125549d8608894243f5f420c20e4193e3742b81ccb686327c1f8710ec5388a0dd0ec419732b64f4aaa5e0baaf6a481d99b444b0931252083325194544a444515046a22a689785707d6a438a122329d8969f82d58926226a8893f0a48a74d509149464a18cb90601ead8dd43d33056c244a71068890f17b136b5a7e4bc9d887a6a26a4fcba93325e4ec89044a6256c8486a27e4ed0d0c92124d507087a6a4449f9821115ac8492f4546ea3e548a182648327cbf8c792923c4f52f21a0a74d50f0ba9530af09f4a499a9a2b225ea6b06041a52a6a4684825284ab6b889089ea629d89908d33a4b4909312ea264c494d0ba48c4249092d262ac8a6a7a4a5171312528f898829d172625c5352ee4fc50d5b23e8791226a262ac933131524a89290c7aee26a97894a464fc4f8854242929891f296a684d88f14229c3288512947c2a4830e203215298a662651125c2a417416aa6a46a492f1492044dc205172664949e95132a17497a1210604b2a4892dc2d6b884bd4d2dc2e85554d48cb0afa22e98825d490432a45344193119450a220295242dc9f9062a42a4a70b7495294542462349294312d027115515645b82b29996d2ac23450a2e9a8878af2642a29a92d24a5fd3b12d24a2ae9aae224a8f85ba2a01e0a8a4a4684696f2a48f0c189e2a53f03293e20cb708911e4946315b5fc0ec928832bc2dc4493547d2941cd1)
(k 10 23 0x30445c49c848a92ca97a6222ebd8a6a7e2ca535511094647482bd2321a0bf45ca95245248488494945c6132424e648e90bf13e2de9f95219224e459095251105688d0a932457a2e9484682f65f8972122229f99227cb69191560913248d16122245d292a5330990992dc5684dc7d10d22c748d14d44d42bc8485e499134d109f2124844b4992544881f89695e8b8e914220e2d4a91272b46e9194a44fca491711f2b4869aa0c141c578b721e2d48c88b21a64824e3044389e23c4d8b532449caf13f5ecb686493e15e8c8b709513e0af45cc92342b44a4b71825484089f3446544c56b12745d0d4548908b09109791f2225b83695a4f50d10d2d44699248426a8b9822123046a8b51925089093d2642624453524208921a3743891532421e9a9825b85b89a98226c3088916a8484895124216e888d22843048a89a90f3247b05b9924c8224af16a26245c889924692a10d25e21a9aa3e06311e8790930422e264c144425e47cd511e22cac9354cc1aa8f86aa124f41f5111115448711f1aa25c25d112b48a82dd15222425291292124448d048d2921c08643a225a89e86254944429a8788f2ca15d4453d4d443c5fd354244bc26a848c4a1e9eab6135554989492724641cd0f4fc4bc9a9331371734f51154429a4444ba6a2644d53b47c1b44f4974346e9372622aa918a4a764cc2f69d96e246d2a7e1230fc8bafe2a2b79973122ae5bc8f13f4bc29a1369d9334fc4bd7111e8c8bd91947c2450d45421c26a888650ea45c8f9151194fd6f14926aaa83aa76949925484bc9182e86b4a50921e22247c0d25491f2de4b52921a27e4c84f49943cb712f07e3d88898211a9a8af344a7086a320c105f9a2224608dd10e99a6a3a4509020848894cc8c8b74d48d2e208491721e9a8dd2044690d1d2b28848ea26653813e21ca4a6a212938dd2044d46916e1a2468754f48a8055554812bc4c80910d1204bf15626c2741c1a87b112454508a7234554ad2422aa5b8e923294830491895424a8890a7a1ec8b9293549d)))
(br 85
(k 10 20 0x1161222dc5543c97a689332320d122e525111024248c88d2520c64ac468910e65b9521527485cc8f90f1172bcd104c9a243c630992524d45e85e92241a2e2fc5a89f26a2145689717a2453308791a26443c7b12e8484ca3213345c8f9d20b742426a54a222324c91713509516e9481ed2923427c4a92210f2dd110f210f20c998532a42447103ca22222949326884f8999312fce91d50b0b717d2446e8c61ba2987310621484a222341a45b82dd1109526c910691c411e3191a5a843c8f0318f6144952f43452110d22e4841ccd126426a4590d17a8c94e1351ec3c91511523ca10a909742c0cc56a6608ca185109710c15a4b8be12b4a5152a61092bc2f51521e3544c9061d215e688e616e3544249913511f4a4a10a91291aa4d44f88b4242a47d22e16e20c994844882664a47310212c2164a4734d45e95e2344f91f0731322163397e68a0e2526e93a2422425244195323217c9f21e16a1ed1720e08126a13ed8895af245834a662049889993145c6d4442221c52b4548390f02fe9a8be8392923220c87883a2e29d212844645aa1a2563c815b47c9a87d2048a92129a09b1152d4a39025849a94d23c1945a8a21163aa220b54442425242ca2242c972642669a87541c23c4c832a2222e4cc45c992922f84448f05c11e9990694844499464a904a4b71312649aa1623c4b885819d2954c9984c9335b45b54d12956c2aea993308d1c535135242a1843c9912e2744089a838a29354341cc419334541312053904094224875131144148590d21c42841a48f16a116234710a21d54d04925c0a71eca189721e1c46310623499ab629a0a24b88f2a41443d818c8d25c908a926511344c502e92109f215590854d410a9aa122b41a2478c6578770632d44389108791e3545b04f08c3549787115e298478d113227c830868d12424186b19c21a216689191112a49907927c6a9351022447317c25e42d5910908527d3509f16a1c443a2217a8788110f23c09f4cc5f16c4310b14912b5349aa2243426438ab60e2484a4a1222268844439935344a705384c51114e2f48492121a2224255b0d12056318d73068ade5fc908bfa1e47c928ab92129284821ab642d430aba121321021c50924a04e538c6bb84443455b0af152a6a92152ae91f0a928687868a6a21e95898a4211e5e84947727c445192169992e1450b61a20b625e8889895e5146323e3889158c2842a42bd4917a0c52bc488a945c2bd2b1592568c91e47d330256b1a2247c7119c22e9995a04915e2448f20d1513324a1aa51c50c972164f86283e242524b782d4071cc418860ee5259f08314754d7f06e2a45e87313e9988b8e22144844f90d264b59250bd2d44d42d47107d081484a921a13520cbd4242744183886332a478a983926411e9a8c52162e8b9afe6888b94925225241841a164949e97f4c4af1531211c44849aa8656c999251068f86890926287854c3588693547c7311e08f1171a21dc4d11f1c41364784da3e3585f54c54d0b25629857838a3e49463057a6a0fc2f95b2164ec4951f0ee418a991f256524ad8c51a2878ce8381cc99374b1)
(br 77
(br 57
(br 172
(k 9 24 0xde4c85b98a242444b10372748b89f89743c2650d0a721e4fc46884a8e1844e8f62121dc9e9da08c8da23cbd16215e2d8979534344fc768e92524b4b50a390654d210630de23497023d3d4247492113a324535291da8b8868c561429a1ed3d43c8906d21216e448a10992a4628449621528c836a228588884c91113f3144450d1112c42c4c91d29e8628a71212862fd092329488c9531a24dc15eb381aace5b4a72329f9252724dca18bf2bcbd98713e55c6895524a2a6a19391552f65b45f9394fd7f4244693d0a723250d1115d1392426898731432a8693a05fa864fd092323152951c27c2dc5782dc3d27cd115205ab3e4fa1a85a4614e10f2bc43ca742c42d652ae21aa8885a5213f43d1f0d114e204508e90a74442a5290ee3682bd0b10b25a8785488646442d5123e4a48914d1112925a8132b2a22ab929314464ed151485311210c19232520a21950922e2252109223e9883589f55c8796228e648aba1610f2c45b93a2525f8c541c2c474847a323b4888508b108b8da32458b063a58d092af645c53b3e17f23252d230a7256b19ab3065bc3590b24a3b557085aae1c573117222494748ed51423c28876a122a4508868648e25882249497a27c508951ec2851110907132423cb123eb98e92d515)
(br 202
(k 9 22 0x2f5092244e45fafa8485b23e8494910b51cb51da12523c970b545c2c57b3444249909f0d147c9109711e54825ced3245ec48a3218a0e2314b706d2644b8c916288851c892a6112979352222e662888a8610917a6a92e15351c8891f18a8c8445831ec27444a2e9f8a38c50b542c4b84c8a6a3e8489d07b3b416a8591245d850891aa4bc2249912e4448b87b434212344a69352321226494e45c3553d0af1213142a53d0b514e4653f062a8e68917444314849174a414729c9fa124648b93d2242528493a2ae13e4e49484fa22cf83524f88d2ce68afe15e2f58f1351a237a163b5230b3836ac64fcb985ea46bd83693f1a2a39610bf99f51c9593727e4a48ba9252c224688b196214748c8f0891923d84fd095cc2c5111d2ab822422445cb158c29c7b344468ed2521a22c5110478a758c5486b162648859090d1444444c907b4a5731d25a85b8e92321522fc4089f324468ed0b5117324549192f45883447b07b4a41c51111a2c5732451511105397a21645d1148cbc844523594c9888b0a2164b84c98a14e1c54d0d1274588849532c655ced0c55bc26a36a3e878448b71322fc488c911709f08624ab886b23e59521027c995e48b8b52da494408894a42a46480d6a48834a49690923e4fa9a089424a1a6a58858909272106224c945462845d2942d07)
(br 232
(k 9 24 0x27e27e55c949471975345357b424830f626e8591708323e86b0627ed9820ca69111da45c4fd290ed4bd8311159c2c46490b2222f4d99175ad1512904194d51cab98525e2229892109490617a3445aa2a9f88aa2e10686b06d1827e1b48f90b05ba6e4bc8f957454534971114848360c3d9b362c4d52b29622228e10c5390d11544423e19a9a22a1b56b20cb394b21e11945488a5242d931291571128494716f1454c44495742c4e84ea2e21607b4c53527e45c6291f43d431430ab943424b110912120d2922e1ac6290b41c1442a4c68c692f27e55ca391226abd897889485090a967c4884fd572f6485812da1214c4b699f1228c94509090b0a5a62ab88f17ecb8452924bca3853a7e3146d04ca8a1b4488c69212f68493f45c2c49f8ed14d47d0f0858831124ad310da47d0d131216888468c923e24a28e909171170b761d291490b54c4892c44a50b0bca52b68c541d531190b74a4554a194923e35e9e88d12f62cc984792e25e3da1216e42c58a2218a50c8c9511714d41129e9622228b8a296d22e4649aa5217a2dc4bc7b43c4d44ba3e9f8324a70432c42c436a221744dd1f09aa3e8781ed113145450d05aa6e27cbf95328626e65c6d21e85a62b98bf883b2e4442da242c1821a22589294f41125e86b1924442dc359112c5150a916b22a27e9490f344c395d31427c9085e9a2464849110b74a4444648b7454a715d2222228c89d252454454b520e27e4846a929149184a68a1a2243446a1249453425c1ec9f4445b8511022644248d21a68a8e13943ced15728e5ccb594b26e4441d851caf54cb388682e29b9475fc2e88d0d1445b12fa214838d797d2dc9f1090f216ebe91143c59d9709f2ce4351542d23)
(k 10 22 0x27c831115cca184b85116c15288844a2a3a4508da1194dc5cc9aaae4550b0a8a2a3448682a4c514e2c51108950c7496a18a44521062a964bc5253f23242d0f1110860b74446d11926a50c969391432d50b05aa1a42c7b10b29a4483b85252325647d1121a4b81c455cb716c0864796a1ec2246d1d28a86289d2523b48ba420974446891924287ac61491290b53244306f15c8591f58c4a858906495070a711f15128eb5854aba888a6962274768538a8a228b891858b2e53462a1e1022c4a692922285862894962838589291295248c8c916b22e8885b983222418769115cc74a2aa281a255cb7142368a916217e24810d8d0ee1284dc4aa2241c214a706f2248690b1da5a885853488949344b530e16a8686291155c928ed10b45c1b488876aae8a85895741d9f0b148429c628b18b19a245d0b14d47d0f0c4a2a22a62894aa24f48f9190991b42649e95143476888a2e0a14a46291f0da838548c90f644437a1623e9085388905b94e9186898a2168fa1ed484c85397a22a54820492a0e1062895d1a24544b86a94e5885b95105893e85885a4650cb517e10b5acc384d09920c5257904c93e5398a21676a8a98823297a1226ab98a9a2231431e54d094a44bc8f9472e259494b0627a11294a2e22222462a8617a2dc3d91f43c4444353f22e21248509306588969a22244449ba1a23414e88a7a1626a84850924a212b888d2724f4bd51c17a588d127a4e845ca70862750f0b693d444c5029d5342416d5fd092869f8a1a2e4652904c9a204a93e5eaa643c2153509f4350b1632a676a4616e264355211472124d4485171355442d4ab9211491dd29123494b1094a124d51f2722a24a4c918a19285a0e11e4a411eb99922c42c56b16e0f6768b9a1611f5cca493722e8894716505aac29f84253f5548b92f1654dc65caaae627ea58604aa97a324525290bd23488aae918a48bfa6e52c22ea492b234ab94709ba2e4e4948bea5647d111111075c53d58d1504894e10f2a4c90b7454908a112f25247c9e92121e132224a72f414e4884897a43d0b0a72ae2f429c5b2ba6348489ea422ae6886a92145c4444893227a87962252464848c90b648c909da0994445088111a13e224b716b4dc344539624d4c509498a5f84a4bd13742c4dd1f0bd29c42d1110f50c1bc838710a93245b88aa222869182249942cb10a4a22152b29373141b4424993b4b54c5b3))))
(br 87
(k 9 18 0x378da21435858a0e29229c7691251d5305893a649470da224224d11625382faa3a12948b18a73147690610d2f43794e12951d090b64186b0830cc8b90f20ead862a860a9962448c51da1ecad94713a29c2f01095248924a60c22442844a52538c51313b45354cad87b15c14218a11629c76a8a9888494d22449ca383aaae3d812c8b25c8315750c4a50714d43c8b8b542c60c748252924190d2ce4ac538ed514106515832ce52cd19932561b83450b14e1ad570858e920d730d121a59c1992b16c58c5322e2d51504a8ea1b41d44d0ae0ea309530418711d41ac5ea1e9888b8d115a534510324389aa4b8bd0711ec1b41b5112424fc2545e8a24c815c369322544588312e6894e0ea838c183a888af245d6316a1ad15023d470d129c3592e2645b83caa610d25d3f1252162a68b8878d6838444d12124948b9730a22dc83a2a5888c8a91072c44088d31421636898a122c64b9150f6768c616224a949072221622c627c9fa8a17a369574540a29490709f0b121a3182b5af45d150aba524542d8a922445c9d56c3065882f1422a44dc268ae6288310714516a3244fa2a24a12e888144408c611e1391513e20d0910941cae9621622420b658a1220c6891516a448888b5162574c551c04e4c50910954c8c811a42848868a94fc264d111a1a24651151c1aa5483d8c9434264d118c424868892c48b8144991922a43457b4f418c3d9110992150f18a15a1a23da2a538ad890a724c48c9da27a43c139291624444a9091352a44244c4948ed0ab9aa8497a2d44a8c610f22221e989292ae4c85b16a2c45b9a217a0f6408b527c4c4464b88995750d42d23)
(br 45
(k 9 20 0x112ad8972aa8594904f81b5835ac27c8fade10d60d5b4c45342c49f2245349720cbb885866224b513a314538bd1621a25b8c18c60892d4671112b447a2a13e21854a0e22a22a36847d31183454830b118a23c891832164b90764c87844856a6252422241c3b17b43c42c771162fc21a2890b0a917a4490727c8309f0cc20c2fcd121a4ac8b88f0662b45aa2a21a324e92f45888318a449170971d236ab62ee888bba1e14e8c8628588bd25c648511da2226888494910a354895340ae2d4649122c40fc8308325c16e6891714e62858889252a48aa8c516a1a25b8da0ae76a622de212aa823d6f0c55f5170b116e3a453a5a2220fa4b4be9092dcd1064a128c91f1173b5150c90894250718d630a70834545a8ad1621111aa4194d3165256318a0de1d24f8da09f20cb19121064b845a0e2983a9110d105115a2a4c54c4314971110974242164ba1e45c4f9620de2226285b9622fc6110f2742c4479122ba21e848c941d4302d4568c91020bd52484893b4649468a92319620b115d170d13141623458315d18aa3a22bf91e56c16a5888a88b8438755244188b9aa2b4b110c2d46898a3b49f036afe3782f09f2ae51c8396709f23c4e8c516e2b48b8d62522528893d26e6dc8a90d22e25ca713d2220468bd1a24b94e212444b159c3451511104244ba8ea48832c41bc425570bd454a718c76a5e0ad88315a122b394767c3185327c1786f0ad5fd0b12522e08945d5b0d618a53842a1622e1d444842a16318ed43d23)
(k 10 22 0x2b45a88a81a8ed18a0d142c8682dcd14542d453a223a4264538a14646d0b72623b52718c3152105a9da4544f87517e2745158c9f862a0e05e8991150b5424b70b72444c44893e2846308f14c18d7b2ae06f2d4a90634856314e3148902f4a710e2992f18a27429c89044862a6214ea48a656c8393e2163780de8f92f16e4fc6d0378ad96e8f85ea1627ca486894e449071493143148f18c314bf54c3a46a8484489123b43691109922a22aab89142c1128aa7e5b89d17d41c224a103797a5486a8d11222a43892f10a5383691513a5f84f899314830a901350908929c29cb12f2162688459923b56310941c630448a11222a48587e0c93546889129c1da13f4848591f424d524a344484538d1444b108743c8304388f24a318b10630e2244952b420cc508906311a28e43cb10f631476ac65a8448b509488647ca3a124642c49da1e21e6281c42c48f2a45689521e4651113515285a8606fd672c5494545e8a4a124944847b51d7f0a61ac8f0de0bc28e324568086a487118c3796209a628ed23c35b1e56c5382c5110a7274628889a24547685388a86d59d094bc59c594631da87829cc92520ca4e8a496a3142b46288914e2c42f06328e0f86b21e9f83785e8c685a464b81c4b5044a3e2529f8bf0a9194224610993142dc3b11e218858d60751a22187b11a354628ad16e4e8ed0a92224fc23cd121645cad9620d150c85892841c510d50e24486d1073151f143524768b684c8e22fc6292542c314588bd216494688ed10d5305a8448a88b541cb11074a44c4ed17e2b4524c554c10ca69072e6858ae0912c40ae4684797a20e588989da5a85890e358a60892d5150b50dd8dd8928584c925292588ad98a0bd2c46288891e43a8667c2d52f0ae10f05b8924351f11e2c48909918421256c87912a4845cb111f43d0708920e2dc22484907116112ac8c947c4252910f42c888ae03c962839110da2dc224c91d41b42354911241cc510f1095342d50b16276aa611567c3782165e83e2dc9491505e2160bc6f22429241d9f22e2163796209943cc511f0fc4348491722a315bb02c410c7105c5eade0c91c5bb23c0ea8a89e8ada3e45c9485b85b8ae47d1521e44856d1f3152f0b722a23cdd9210a6a1242c8a96a24258890884a32979dab18c60248a25b81164c915122424b72241124c8ba1da4687b2223544381da454b7244ab99227425c225310ee12e689151631528396228412e41d1f22a1b41bc4c8910ae448b5a7e10c4d50f05ba1e858989da5e8264b70da5f9060ad1628788f09d036a1e22483a162169488f10724e13a97887a162baa61620b13446491115d7b12f12f21a31a2a12a3585a890a1e464ed09e8ae3b42c476a1e8b93f48c67))))
(k 10 27 0x9f95256c2663544ca122a49393a4449485489f16a2bcac889093a2e2d5294542244f4988ad93a578870c61d42bc9889b9823984dc731ac10d5758f25c454ad8c15bc21a4193110e2b4688b526a54d1f0811074d4418c508f92a538b98832dc0b197b47c5b4d42de9a92203746f4d46292e9985b96a54854883a3e27462825c6f2d458cad33e5fc2f8a74342642a48302d69aa3ecf98716a55ca7266a982e620c991cc54c13c7329c20c6f0be4ccd109d06e2d453827aa62e65b8912f48b81ccab9476ec29c838b715a3593702f93208609129c6b30459cad4cc41d6305696d4cca685f14e26698835a9a17d371375bc8b8971cc4cd1513158c1929a9192521a28a90d55c55d070730be8f89ba7609a9383989a94d26247ca7112a9ae60be29c464888489a20be9a982434568328d64946306082f8f62a4209071955b0a710d2b48a856a662441b43d9920d629c4497a41c2240a29a8c90652f413d1723e5382f49a94e2b444ada2644d4648be0892f44d1352043144d4b7a6641c3b0bd22e9298208529c5e86b29a41c7696a29858c60d7b16c1574d4b71d2265450891b441d330c12844c48a855c9b89d4d4c10d14cca70b9a8a60cb183056316c2242d9a228a41d0d01b9311421f54554c1943e8da26a575332f48327c0128e951458c408b69a89aaba06ea981749f1b4204bd06093e688369452ae2a613c5ec5b0c1514bd1941353047497a6a86497114e2f50d20c26456d1715316f5cc419070bdae6515272323685ed6328a2d84646d0a716d470a919524a5e8a39a21a286aae06d54c54c6b1da11155d4506b51c20ca718a1b8c615a1c43e8a12c6314538892d45cc22a32a9b8c51375bc839175cc55d6328e3684d492aae5141b54720e0da9b90613d173654a989f1b4888d61571734dc8b8a9a8e3689720ebd84dd4d22a45ca38a98d641cb51cc1822e69893d45c184609951ac19245c6b54cd188322210754cd10a3aaa644969190c120eb9a6a1824c47493d222aea66579160ea26a2f4869070a9094aa609eb98bd24a2640dd0d20c4951713516d4506289f14c5b8ad1422749109f1322dc508af1b45a82e68b8661ac5a841d3527c45c13c6b2de284531061925e86e8bd2a44449b98a14712959c9b93e0ccd14cc8b1171ec9197e85943)))))))
(br 132
(br 113
(k 0 0 0x0)
(br 133
(br 104
(k 9 23 0xab0ab2f4498a717e1d4ac881135214579290a9094aaaa680af5344911694ad221434c2ac2d4510e2224b49a61fd531275ec48d675340ae93a6a156ab8918a6956a590f23434c938930fe15cb391a948610e21f44288915e43c248ba0a91cc2a48d0a915c54c469352ac878d2094a624690203b9a6254579561848788b10f22443c5f44595e1dcb39361fc1fca70d327cbd2dc15c9391704493e2544dca715e5e814e4597a4e8548bd1a4409593042463990f10a1941cc2dc9324e4cc41a6e09f12657a52274559621422bc5b80fe5b90214d2dca91310d626c1b4a72d417cb10a10399a62881cc9f194c154c29e409335f44c440a6a03f54c989750c20c29280fc988ea1842352516ab89591954e451c22caf24e55c99a2a22a4cd3d09315e588a6860a4e55d354dc1444dc27a5aa9a3682dd315a41d55b1275ec12a5b93916a8a95d26a14e3d8b12ac55c3265b95e16c3985b8fe17349c8b0af63c2bd351231522d45093534cb39334a511)
(br 139
(k 7 15 0x1bcbb5ac878ab32c32c30465a669b853c7321e2662d649854cbb2665fc7313732cc1049a1e5596313750c2c4c597d28254c5ac992b54d15308149c9a9373a42b449c5d8af1325a425465a661ed4d4a42c4608a7196998998da2a63f94321e988be8ba12d4cca894f2865a5a11690e64b48794b63c4c45ad3329e2a69b837a868c92914d2621362ec89266204588a793333c2ec539829a84d8a7324d5)
(br 154
(k 9 22 0xa753cd31a6b792324e20c5bc632a618f49c3787324627aae1921963794d14e9989996726e14ea987e2de1b57f0ab5ec136ab84f1d229c8c9231fc2f82a650c6d6347484f0b63469988b14e0d522c448ab0ab25cad84da46ab8b88ab0d5534919115ecaf09d2fca90a15a4246939430938da15eab87354c5344c4205232324b53713751c5c52734c4b89884e5232042dd25139222494a195a5a465a520a73044a4814cc4946089497110e25ccb19e4e83685b2662a4749564f82ac58d3131e34629c698c61262ad7b13126648c7310259c354888ab54ca90608ad1d4438ab24a4e8cf43c13755d231aa5bc534748c114d2a2204d5192928b88b8a4a48d0f17124a5045093a12e142989561aa1aa8888113a2ac44a660888ae9b824c9d1d23a863171246408319aa2844c4ab089535271412ce52c558a9a6e968325110a5992988890c9204968ab9429492a2a64dc26e408d53a432cab0249563a53d0cf9062dc9d050cd512e588749422663222855313d4dc698813042a634cc13252506095e26c508c88c120c27cb70c134c2743550f1674c4cb09b19640a4609b982a690f266097304b88d313a2ad57045982a094306a96f305390c14942c41124e9824c4cb089285190354b15a432c3d0f64e45b8c90d5184408a14a4bd)
(k 10 28 0x1322245089726650c5915d32c4dc658a18b1a724f4919235ec13c7f14e55c658509a607f2ec13cd363c4da6e2de3b83c8448ca4e4d51432722745094143d5d03b43ea6e09250aba23423248d5d24a2ba3b89b8cb5ec9d266b0843d2517650448d3113724658cab8d54646993322ab39291270fe19726c9393324620caf1430872d45ad33044a6248ccb0af1621dc4e89b35420ca10578834ccc10449362844c8b728657c7f2ec48c6a86709d304304b743c20c2845b8fe2bc439a6a9851cb11d25597a2ba49c8786aafa34cb78aeac22ba2c9852e21dc9997b0590a110f26c1ccaf0cb29c1369184d9326a97a0879365e8ee24d5305d2ac048c604d8cb4dcb19331330a250c246419272664b8af0e64e92916f03f96ea992934c284ab2f49f0508b24cc2ae43c4f1aa26c998b50b516214e5b83e8a72bc21e5d94232e2d49b54c4dc9484e0990821d4438b50992342b8d513319653aa610621c2b94221e3544d8ab942ae8971574a43b2f44a4224d312e4f874956039aa65d85b0d543c4b85d90f13e13269abab386a80fa5e95e21c658ad10629c55d2916aa984cc7327c558c61dc31026c55c995744b8be9aa43c998b50c12844697a4a426224a47ca68e613291867a521765085098207948c608b7354bd156a988a0a71aa544648ad0bd28488aba4a424e43c26caf19607527cd32f456aa616e4984f89717e2b4948ee2ac6d1190992dc3045ad4d2ca5045345aa3e49c0e6495372620e68f8b2a4eae88c93323e49d7d05a93228454ca7153274570370734cc2b85b58413a9389293746571099a322a69288d0f2264d52f414251c2bd6b1373a4bd0de17a3d8871260a63a49f0bd23454cc910a444464d5194225290a3892a6628e6a94b0c94a4bd22a44496ace2ac8b11502c5290d323e19693a62a98a6af6246b385855326250d1906a8730d321e8caa62ac4eb0a08c9aa3a460aa64a57d0c11624c42c5235d4182a9a7a454bd0918d31272462ac6aa6243c30469a32127305570b74f4bd2224b55d2a40918c62863b9372c652cbd91f0b734c5048b08b0c611641841af62c6ad865a4621e698bd8ee93aba24a34d6722a5e9332520a907713320c65a62274918a1065a464d8a1867196ad8578579d2304cf2f55313e40865825c5089293d2744f44c45b09396f5047f13d494495574dc286929693543550f5749486084ccc126e50c4084cdbd4c4c4a4a5d41923faba0b193a60a8254430435476a62a683c85aa62282a681cd4d65c879512246bc43d254f42ec3f87306722c4cd230d543c698be0290ee448c94a55322a5e8749562a495))))
(br 105
(k 9 22 0x24e1128f89a8ad23e24ca4ab6136bd83d9da5ac49c9499610726a265291351ccbb50c2050f11f1a2126949490ae1ac8a8a72ac8684586590d1355c4908af97609932ced49cbd868893a1a1fca4a2a29c45425e5ea6e504b782f48b434af85e8992ac17a868d1242304a18ee156a68a690d4a51f14921a4d451cbb41c4556752c53494826c8f14d17a6585112f20426e9890d2ec2ac5f05f264a34bc7695b0c21ac3a9571314446d05ba9a4349894325e29aad8868a92b4505392242d4bb24294a4e30453828c27c4696a6889b0d10572dca712f2640e2689523242242964496e5e8ad1764841cc29cbb09094129a3991619424c812b608b444d130429c29d312422f4ab21a8f8116979252f48894d0bd08d17a4488f16e9484d95e32c55a0e23e56c4e4ed15641d0f54c52c25c8b11517a4848f8989dab0876ab621e23c28290a3e2f476aa629c2a410f4bd492822425a93513e4787697a2b4cb04c8af11a2b49328e564648bd0cb3b4111484a32968fa6e12f15b2d29a85e93532c68865a42455272ce0bd22428cd10cb485074a432c9494926a15a8397610f2a622c9314d4c48391f13e4541325da422f42f4d110f29cab4cc324478578a7a961264bc23d6132d3309956c26c1ad3326a9b8bd0bd28244423c5e9a226e328b08d1204bea2a16e2f440a3e0bd15e43c2651f1cc9a85e8ca18cbb0750649022a5152922925d4bd2624d45da1a2422b69a85d8508bb4d4a5825ccb0952ed210cb08f54ca913527d4f0ada9e688a7a1a20e0932842b4894d441c579a232c32c4784f932494bd05e89e26a5797626e86b1e1074843f85b9a24d42dc931532425d883a1a1762ce55c88ab654c318ab93e0274949b2bd9f0bb21a27d1f4a523)
(br 101
(k 10 22 0x4a427a4a49f9ab17621a4844fd3512923c1dd4f0b14bc9352c76a4e27e8389ea1e0bd107274358750ab24c4a4a752c2757b0a35ac0ee2048918241cb117643c24c51ab614676a2e09e876a6e4489fa5e25e3b5310ed1b460858a0ea5aa60909612624b5412229e9352a6544262a995b29643c939351568b85a4a68ab27e878bb2a60bb4f517093282445512c412a5da6e0449212c4a312e2de87a5e13f224518568a90bb2f40ba448974848885d4671322ed1749d2903f8a312a4a44e89f16a938bb3b5430b125212905891e51a962f45da2e252b184a4a695952c2c51756c4bd0728216e769114544c4162a68af84e9162ecbd0949125484c4bd25c2aa448a8ad26445554d22250455a6a11236a4e13a4dc888ab2ce4a5150949355a4748a70e92f4408b11524bd2104584f8a912f2f49d0a90fe2f45daa6282b0888a6e15228c55ca192f2c42c44ca222ed2149cc10b11529f89889f89d0ab5844a85e8a33052f28201498229c3e8730a723c5ccb12f45048112613a354950972ad3543c4a44b41629493a9a84fa4a2ec8a826a9798310e4e8990a9162948548712245da4234e26aa989a93e60ccf90f1fc4845a49f12a2ed111531352529089aa4a16288aa28385489f22221c26a539aa2044c8b51da20e2249d09d24c444568bd14e4fc8c84ea6a6084a43b4b5224224ad153274112588861628a86d047102194c111915223d3702d9622a49f847354a31072ac304aa89f9aa27e948d7aa629255827b4e36e378518a74dc54c8f1b765cb38a98ab61c17c9f8a991e2aca192926eaf84c8479521b44649a82a93a204c10bd2624441c4c10da25e8c89529c29c23ca90de4585488f2d4454ab5bc7302d4514c428cb109f8771c450d1917a67c939124546095f2ec3542640cca923c2c84792a1b4408770d50da518bb1412de4983048f1022ed8b1312ad0f45d330bd11743c1fc5247f2a6b692526e14e25d194fc47853a9e1952752f0ca93e29ca31170d54d50f08c97a5d8182b295526a2b45d93a45d274cc1aa2f44dc4e9522053360c11110256a6626a9f9172ca4842645d8409524444798229c5b9261170bd0bd29a4b55327c1fc8f1532a42a43f95307f2f44f8938a928c45c2f49f4645d9aa9982da9fa662f44d8b72864d41fc9f9272a5372c443d0d0504bd21a5d89d14625c2f4810bb45c12a2dd211430fe2664785389753cbd08145c8905397a45c7909a844a7e3f844a4224e998bd07f16c498a71464f8225170824c418c908409211fc3089d2620411fd350a333e2d87927c4fc908ce016c9f1fd572422d4a58a320e868bb10d17653c1fd3f14319c9980a4d524a9a97a5889081952125c5a85893126a4842da9f8654b084f27ca995b12663d2758c33e938260ac49c24eab93e2d850d3f06f25d4b2663f81549f88125a4c4b10892d4a32a52909397a0ab97a4e8954fc2ea5e8ad1d21c50d093982b085890d2c29489b93f4444349489ba222f51745523)
(k 10 26 0x12122a8b89f93d2e22344c9172a63545e94d49c24e9eaa24d45648aa8e4dc16c8aa5e13711750416e51d212623449fa4e9e88b91a5346a93508b8ad1524349d2425349a94754449912167090ace4986aa2e54d4b028645c4095e4986b0ee4dd4b16c24c3597e0b60d12fc6b28c4189a86aa2e2255b0bd0fe1aa22e1d95e4448b12111724cab024caf95688a2a9985089d1aa2664944b93f2621424949997328252c46a5e4dc112b69531394944fc9d29e08126d491354dd272f4484770bd2fc284c1022d33204a315a27e2d66a89d0a7a4ea99372b64f896897a428699e0888ee8b90702ad112921d4771c43c8c11aa264284524608a649c8388ba6a20e9091607325216d41c991aa8b9150be25c22ea0a6a11213283a420ab41c6a92515a3c84c84ca0e20e2889710a5088b94326a49c4e8a194126a6a9824a81cc5bcab24a50c1265589d146c58ee5f46a9372525889494122e26226a45c9396b2c445c9928e6a8a39422861fc9aa0e2a64d48b89a9174642847f32641c35463304bd2ec2f44f84bab652c4cc6b11145431227e8f9292a44bc9fa4e152376b6a2e11f5b55b13f04e23e8b8938d114e2c45491f19e1daf6292266354811252ae948948a72ca4a8949a24353516114106545d2950c4542dc5490d11eb3899a2e3168f8cf28633e494bf91f4a426e49d1730a22ebd887ace1172ce43c4f89d3446484095e4686aaba1a22a54917b2da15294a1a2522c433e9495e252a792f04fa5213e20cd50e229ccf0cf2ae5ec97a6e1d20ad14e6790755c578a90d549ca5a1a9a887a86ad8b624e0d55ad1724243426a4e89a9622a632e8ba4e24e2d64e492a6abd8a994e9984fcb693e45c86a2a0ea52c4f94d2dc04c93e5bad633c3894d1a218c3f93322e8f8254b724a9485f8a491220c409aa2744d48d22a4f91f15e52c19e9aa2e43c2520826a93e25213e6aa2e4dd2709393545c9b91f1c44544e91f14e2b46084f88d4d49506789513a49cc797b55c5394b21e47c5a838ada8681b44e88111a29c8ba6a4444a96d1fd5b10d22e2a64351f4646b09f9a221c4c8a11922d4568a90af27e53841c929021fca08a7152588cb89d23c5f8bd8c191129a4349498b2d62553f07f16a2c45690712a1b41b4bf45c224538c61528782b8888da68a3e0a12045ec6894d0d14fc4fd291492a4b1086a6e6489f8c91628b89b91a8a845c41c5252f10745c5ad0f2c455caf27252c52cbf088a2e9381aab2a824e49392924a4d488a7e13a292554b10712849b8bf4848133c9b28c10252c12150c9293129e5854b2544f81d50d22e4a515040a2e4344f886a2a5255b05aa5229cd128c102948951a2264608bd274a38f60a20a745cd51291aa16d49d210d5129485431292da9f8b69312825ac83a1a17f29e9491f2dc9901ed5b11750cd510e2dccc9610b74dc60c9d304444b891a18229a6a9294d44dc4449a91720e9489d28416a5b8a711953422422423e448e6a98650f616322a50c999129b84da1a288878b71432d49984cc512ba9ca6214e0a73549a96e3085b935135435070610fe082a0ac20e6139504991a41328383549950d210990995047904c9071066a847c6720e54c39833a524dc9b02b4641322b64d91f35494a862343549d2c40a9b46a19624a41f88f8ce162838bdae21ec5b93f2c29289289aa0e29c4187f1292a63989d2844dc2a64847326e58c8a933464318a99374d42744ba4e15e0e68f9152dc1f44a91926a25c20c9d10713a448b714714f2dca703a8fe8f8419074ccd5304bd2ed23)))))
(br 135
(br 113
(k 0 0 0x0)
(br 105
(k 9 22 0x9a8a70a31314ed1f282152628494bd45476822447c9d24a5e84ca423144c5330ea1429a892a2a0bd494ed4642422ac9c90b1325485ea622844688112a146769220c526415a99848c7329c5151506594e47854c730cb23c408409321965a98a0a491e1c44c8a313124d3323e574ab06d12326229d2b22a859528881764648a93a4cc6f0c21f49293112a28423227a989524849f8464bb2164949897a4c8a48a909d2664943087d216284bd06b24c2e88f8d29a88a826a4e96e9088715a12642c9895208f92b505210f642c9904493a54cbd204093132549022a6b7a2206f2745b88729a1d4518a710216e548ca60890a1a0af264a097d2de08f4ac29c4cd4123e9a90b1614c4399150ca4a81cc24d3327627285aa613240821639aa63a8ed2a413647d5310b2bcbd02dcbd10e4cc4790b15e28c7f0ae1d42849311f4d41cca70750e612326c9d90b2565384990222a4795217a76a8a26205a8a34e53b14e48d152c2272ab88a92616e8f907434c915b5043788905d13d2bc9d0e607b2750b10213a8f9322a4304c516a14e1028f9152dc264629072ac24229c272224af2628591f0891565b8c51024c8a20b7264928d20a72dc7508f23421a5b91f26614e4388388f146494539569a899856ca71368f84c891aa629d0b060a564788592b1368a81ed0b11529cab0a11452645488d0a11362d44686d08d4c4ab0b5292408515391521d44d95e62a221392bc929da13615e275150990ea5b84c9da42c42cab2f4d1)
(br 133
(k 9 19 0x1171170a985ea725b88b95a5849b324418a29151693548b9610ea564bb13922e658304952721925e9612642bc5e85e9825084ac64926126968cb2a416e102608994949689d2c455813d5043a8bd1ccb1aa65f5230f616e58c4e8b12045584eab64d855a2a304d103980c258877102498589326a89b4ac050982539aa49535099932558328d50a91631aa55849832c735ac2a4d5282286c7935514b145c4e4929a21712ac9a94b1711274d5a32ceb089a81326a93924d2b09345cb0992988a98659251aa33d1716e04ca4a225172ae32c5b83b9aa58858c7732422e3b8a11b46082564c54d16b514b0895a6a4cc29e95a7250c9322e1324d82ad2b14d27253c468958c64ec9994e2623546088945c2c55d0489260ee4b86f16e4c9962561da5b89b09329c6e8ab54c4d4658b7132419520833044c85354526a5f43291732c1cc5b9362ac4ac29c3ea6a13a558a11326a84d4c10bb2dc4c8cf136a997a8c832c5d9325f4b484c95d3320fa4895635416e408d53048a93509b3242ae29e53ac60fa3388ca660ab54cad97d12e14e6aa562864e46aa461268a895982548282b1aa65f4b78538c796e4acbe95617c2dc7b1692728a8c134511)
(k 10 23 0x13511f02da2e50c86ab69893931608d14128658ab612c9a8ad9da6889e9311da3d845c6aab663ca993f26a04aaca9a8d613525493a824e4c906b1891aa33c51481033a8a3588f28654c3da2e62c9fa22484c48fa909312722424a8ca952608911423b45b88d1321531aa8b89c853a625490d3244848b90d182161484a90354c4b106089616256454a2e2d4578b7132688648408951a29e8ed1ec2dc2bd3514d3043685b93f4849c8608b7344988d6a58a19490ab93d524d10b148445c4a86d33c345390d147c7683454514922e8685893aad88686312545c4791f4c429c9f89fa3e2b66789fa2a8893621a16ea08a92c221aa488fa7222e9088b9a29d8588132988a929220497962b189788b94312a2dc6a8a74c49311f17a2a51905891933ca6aa622e46492a661522324ca72143244b189314e19e3148f8a71524c824ccf26625c3145a9523b84548395229cb10b1133142264cf06715e14d4315241d8b0b11526a831413ca75345355b16216240aa688812eb195331447d070c511141c9684ea7213a445254cc5a412ab19434c53d12f22254d5b1311ec2c6a49572764bc839252728a9a2558464a10b71aa41d3b2960d52653304889920e5e883a920ee2b4928bd45c17a9d9174840ee45d312425250d2c42c43553148c2663b4990da4c46a90d26a1dc91a720a104c8f2132579352ac6a855922958a9a464fc1cc2b4790f60af2ac9515348c29cd545c2642a64aa7e908b144404b9121e4d5159264952324e4a48a093307516e0e42892a4e88b8ca1652b25049a889254588650952752111122e174348990ca368a18959531235048c93a5bc2464642322a9064e9314ec2d6a18a092351429907092998465350a1a329994527a2669288ca421414d5230b123214e44a621322743b87d09d2442a93113525c3c89195e9c9aa07b27422e999aa52c572f4c12ec3541c51516a2ac4996118a024c5f45d4908316427a2f891a660b56251511721a288d52a42ac10c8a91e2ec1e4830a929cbd14909b5645848b8ce2d49f9174541456525a22e4e95217a5d83891721a26c2c98a215212c40ab1262f86912141c2a47913327a07f31499a46a48dd2c48101c4bd1e41dca49231468688507920490849d151a5410152909352822f43e93323c9f92b1333542623548f3168b9621024e91216f4543483155b0d54cc5e89995222e2625e890952535152c4910bd12b22e52c2254326610627a56473107314ad89989b1fc13c99a92262519520de0be86a820ba4344cc448de27a9185dab6274bd2c49905ea760ab12f11e4d4559522625e8be13a27e6a86aa624489892e13f4ed151311b533020cb14ed0d4644f448c99a2a505391610ab12a5649c8794f4b78bb2b64543553326a09349c2f89927e1ec1e52b2460ee4883b96f1b4246998c52de4085d9aa8b848c8a88a8932aca78a715f1230e6a4ace56caeb0e12e2461e42f6d1956a495b242b1817cb122a9f85885b533242b1a8613207c15627e98ac648424d2322e2a98a27a1262c5430fe338588d51151aab183ab324fc3f8a71873152b2a51108f12e0810a2a664895b10a264b10a322428d1515a1461274f48123248c9d0519024987b003e499624e9768b8a70408a296f10262a6256c11723ca6a629989e96f0b14d44c9594848c85149318309886624c51a66286b195b2464acb144422e29a2d8388c64ac19c931331fc3e96220c4c4890a22424e87512e8a95214e3145d8da2562824e84c94e4545d92a13a13a998972b626211e25d1904b1fc1bccfa7a56ca70a29622742a4a74542744c8a72ec4cc4e95b204bd304cb))))
(br 138
(br 113
(k 0 0 0x0)
(br 133
(k 9 26 0x9492503487934d1120e116ab822c4996e5cc9193352d670ce2f26093909ba521a418322c8312724c58d4b09b24e9196e24e9282753930452d070948b714e5a89524a2740e4c1139224839a6b89a256419c5ba323a464827a4e4ab8ed29a2c4b71825ec22224cb71625589d12941cd126613316e68894a962c44bace234408c917a5481a25885a858c712bd8b29e32cafa6627c345253321a629e99a625442bd474444c4bd2ac4cc9d8659568c8c90d113316e988e91924093908c9a61825d8a6a6627268834445af633e9986995b2bc6795129e0591623253355c0e6b48459565da220578c69a629e49a9a324a8a2293a6e0814e44e44d93324a6497d2a2342325192b25342a4a688c97a204b88c92c4254e91daa28a685ba6e1d24cc1a69c9253561ec65869b3e25c4f0d358c32d1153c838c785654f1969989b55c33e69865a662f81cd572e62aead845aee04daae9c97558c9893309515b3449893324a8385ba6e578568731361ec55caf266af82bd6326648ccf133067a22508b12ed294ac1a229e9895e15a458a5a4a32c4a4a589d3a4494658949d29389b9412525da2e2722620ad4c4d314f4ac1365aa0e49c4e5293244e5611511713255704c4ad1522f5394642dc839221174c4558932c413e3f9961164a48b94b3a40411029c895162648912c232d410d30831a683841a4e2ae589413450d)
(br 105
(k 10 23 0x909292b6938a08928c12f4b58939a229c25293ab62352f083a5229ca09920939a2a5a9a3b417127a2aa4f52149c20494a7e5ec92a9659c1a24840e2908e92a24f496b2a5654b252494a78c941ca4a8e1da9b848420e2ecc10c12dcbd152a58c90ad4342425e85e88b0bd344b1af613c3188d4bca68ed47c192434908a493f25e494908cb2f4628bb49c3446086093921a5e8e90b715a4fc928bd26e6494d47c3248d04592127e97a529d84987544420e2ac49952464609411922925e811683939232548bd1569782ac8f2525041565aa2229c21ca318224cd113e0b08c111e5493b52498919112504204bd1925ac978e91421da4a42d5113452707494123256428d6113a2f45da7e41d1f13f1272faa386549397a9793b0524814449d88393ac5888a822c27682ec65a0e152938e915552428cd14a423e88a6e90a6608f2f4499590ca2041d44cd2708f5249ea2249448468a0e4649db164bc468568a10d62045a9d25581423688d2764bcab6641112a4ab093534988890cb46447cd118215674afa07549c8f8b526629cc90928d151c9d93a27241c658389d2868888204670d11922896319b22c1d45a952838748c94944fd5914553c51c930e927e33e4789329e3444f95f4cc53a522665ac154688ad5349288908d28423cc11022226491917a9b8509da9582f52f1d24641ec1d4889a2234204a929a484344bd0bd242282689191d24eac228e4bc584a3196768c916108f142648a498250423c7511a15288846892a223283a9414842f4549a203b3449d0bd3b42344cca9182504768c91d240a8a0b72f41469c9825a48c8608ad2845c4a90a91d42dc478c110e494a08b514210e2d4811212564fc43851cd127e9c8a28885b85490e11e16a3993e2f4c4854a3225433e5ea82a68494bd16a32ced12b2342d62d52b24a13e9f88112a24a5e89fa824ccc94dc25653c4092114d4fcb70a92b44aca116116e15923c338a32852504781696e28c5094e4949988112b344358568f61022a55b1768889f9212226585a9d29482f52f0812a4484e943523)
(br 101
(k 9 23 0x234958ad15628c4cc9f09f25693829c9f48c12748c8392f5849593b22e2662d52714e3152349d4f08417a91a665e56104941c9585a86a29e4cc18469122568139232a22f493aea2964cc93a2e948378b724638841d29256266919652629c88b82b51713341c9192214b2456153425c41c1a5174a4485235640b51fc4ba4607f0e649a661d40e649cb52342664b9510ce55855946889520ad4cc25cbd13349c48d3b13123495893a9a8c82c291a425447690707706707f4848ba461254853b2569384a5274c4252918918fe2d84f848c8b94f49c41952888928e607f24254845c9f95248d1107311e2ac4f08f1642a5270870932464aca4a524449f07f13a2ac4f97a22e12693a629984ac494ab8cfa663b523054a7ea68fe4bc55c1251947f21a9fa761271fc4cc9594d58c9790d16c39a3224224e9d869d333325454925a24e9f849d6b2228b84c44fa668382324f827d19524aca7e18cb389d8634842522a95213f2a5110ba89d49c9989fa6e8ba4624645c83a1a1521529190703ba522421fa2e5045050d52ca310d13f45c9984fd0d4ec27e868c61361cc4e97a444919765885188b01fd212c48b92b26623c4e93e24e4a83a88b85557148427e5183ca668896209d29a5886924c4445114522e1172c48f0a2275592a427c7b1110fe1468c90e11e24e9d9372964ac48493a2e27e4ac2752748c298630e6296a897a608938959162a44b9172662221443496a304e9)
(k 10 27 0x53cb581cd872d54511e2ad11266564978b681a4b54852911109b09312a5b4af13e13e5f8b6ab6948102578b52344e89b2ad17024c8b242266559174444489d2a42dc45c9b43416a434468869361dd1712a24e22e4d94b1174fca88b74a4a299215a2e28697d2b22044e822cab892ab6a8a5215b545110750589111cc8b91914eb986312924cab029a4c440a22514af15a8b93916eb184848c8d116e55937147057c2d08f26ca782f96233c8f9565f51114d5144e8ed1924990d49c02d2bea69596348382191e0a12bc9e8b218a8fa224842bd250d112e45c20e8b83c91e25c928e2588bd10714923d471114c49c8578b68cf41d29232142568e92ad334ac5ac908889524348308696a0c922c4d8a115a2fc92a5213e484a3145534558949064cca08bd16225d3b05b93e4cc93827e4d94b4a5171112a425d0d09996b2a44a4a0a7e434204d122e252768978e92340c90ec948ed2a48b8af0e92344bc74a4e03b3b49090d24ee98939371274a48680f9290c913c2249f2a43a445cc92355b12914f5244f8bda1a4842996e2d9192e62b61d286917292484b9846892a324a53f13327e56d8b0b10b1434a08a08e94846891709f2da28a434a90812dcbd9274fc3b4ec12745d112423a416e8898225264876b161d28685b8254b716a949733447b10d0a5a52689392423a42423448130456d111290b144448491040ac26085a9d29385b8c11fc344ed10d3244a422e4b56d3245891a13f27c4486d21a4844fcc14646b0a92424bc8695715b18c368868d12d6b18670ed5d40ed584408b08fe21a8fac625ea281da6e21a968a08b12741fc434cf25e1b5575ec0b14a5672424e4888632322846495e24225e68a4e15a26e47d111d28b85ec93b06162444a717b6fc4348bb2a13a4349ca8249415e589a221a344368bf2dc4e41ad111d28f9194fc9b28c08d2d62a43f8cf15e1da9391f13b4cc434a085c5373455b27c4bc9b1111821823b52116327668854aea4b42c47693a2d616ea0a1abd8608af2c6c786084956d1a24846b09611a3f89da4e21a10e689362763449994f2a42a4948b111a435190c915e2fc7b06b3b53f28c499060b54fd2b48c15a4c52b04952b41d2116e0f22c4908af142107284a4ab24e4518ad0954fc45c5082c88b89158cab0734dc3153307309c916116116ac942558e208d2ac33ca12523c8a496295a220bd2c4890545312c45b8545074a53b04a4a12545b8792722245890d48c2f51912709d03d8670a114e39a464ed192be5448392712345c2752b12715cbd12122e8884dd3b0bd4cc8b304bb)))))
(br 144
(k 10 31 0x2ac588d502654332c54cd306d0d32ed371254bc9ea7e01969396f2fa558d525c49c58a5629c5dad29997701fcb718a2a42f9a61654fd2b0d314e3149b12b2ac58835445a7e5da3e1620b132d331768b85d8d5022c9913e57c9588128a8f9a6256162658bb1aa99824ea988722c9e89b9622eca30b111f2ed431271530cb4dca184a9aa9989bae62bab1a2e608a189fa522569b9771653043152f27a29c2ed171ec1024a4af129266c591f26e09b14224e628911272c449c458931324a4972ad2b25e45c2544d53304e4499494acab10628c5854328a2669b92949c4ac7f13618950c51a2e2563b976678bd89b89b89b9835ecb093626e659710ca96a959a6282a294f22e6289b97629ea98d5594be85daba28e58859428d1726ca792b286314cf0cb081051282152409a61d4c50a72bc1eca30cb09f946a49892c428ccf04ca92624509431aa5da7a0912ec2c6a79322c45388115268c1462bc5d9368b8d30a329e27e5a85a92e27e5d8d332c22e34c9b62c13d2d4a197d6545d96d4ac34d8705b9a60da628750fa254418698b616e2bc938d61a63d8b114668a520b193e16a314a9a9e34c4dc698a31aa5f53f176658d1b365ed3348c6ea2252c9d8958a989d14111f444a89a614b1d269a5223ea38c54fc4ac6292e1ec2fc2bd4133c0bfafa448cf2ae52c519d29d825d2b0f64dcab1621a62c49fa4e06789724e26e254910f695a225d8938938b14fc9b8958b12d4ae94132c08b13267936344588a918a4ec6594b1461469385e9a6978a5a6214b28c9f9270a916e1d29f92712624ea592b4a42ae538931124f4749a613f5044fc6989d222c395d32c162444938d332c32c58a524bcc513f14e14e2f49712725a5b86589716e4d87315e5ed47051a226784a815eb4932a393d0954a4628d31292d4588892ed2343433c2753308b2ac4ccb10bd19e054a8e50cab0b14bc15250cab4445b87f4ac9a88309510658c8b2bc33c890b50d52648b89595625ea59362ca9f89a94614712b4ccab0d61fcb789a9162dc3d96309925645c9b13328c4ad3f4a416a157296b299e09b2c53d28ca385185199e9992b48c2862a6999564d4448832de58c3f8bf16e28c4a49a87f4fc58c9592526d1f12f3142864c85089c86913f1aa48a6628c4cc990992661ec3b91719e3556305095e918246948d50312445592aa1a221434ccbd08322413a21cd508b2643b850d232f42f5350c8a668b98212926648c9a8ab13a2c64d97a544868b72c4bb0bd05ea724fc1cc1cc5584faa6999232740e29984fd59038b2a99932628a32a44ac5592313f1365a8b71828882dd112465d8565471362aca79350a94bc5e91715748c25245ca310e1469a85f0de1524f81e93f10221c9a96f1fc0ca3f98a2f53313f19c24a26d3f4ac28c919332ecb132c18215e284814cc5b822c9596e2ad1f11f1d408a6588f1364d4b28af16a0659529a8d128e5598a28a4d4bb0971462a61329596e1ec2dce91421363143d95e1964384588f12a2448f8b50c5344509560f65da520cb2a44d8a304587f2643486f0871ec518812d457813262a664bca185da561acab08b1765ba2221a01bc9711e22ca915e264890ea26d2911f2845589988127a4e49292905d2724486f08126447c5488f0cb2644d122156508459364e8548b08cb0cb5f4a98cf96e4e98228a2749a9290a393a609765e9a683809fa468687312ea3953146544cb23e4bc434282aba465d848d0d4ac508c1047c95932869351da48d3924a50c6993322e8c8e3)
(br 147
(br 133
(k 10 21 0x8909924c999aa0ee5d845cd55fc5b883045844a722d44c93322e5494d272a787d25a22c64d171325682653919e4c48ba1a15222c244932666a87b4a41aa3f88115f16a3389f07d0b50b52c4bd1322544c491a1a29a8ba52658569390d52c4a109491732d410994942249c8b094508117a5052b26e45834c498cb4e49f12b1332565c4499411334d53949450426a5d8b71965e89a8498cb13e2754108b3552b54c4d44d481254354a90355394ac4aa5a0999160652e245a8a2ba4c85490232c9597a1160cf22d2b35433c408b49aa9aa621021766a89313a8b98215318224c3d89726a929692461825b92d08b08b30615e4c89b16b4ac8b9333544d48305eaa64cc6a8b109345d254c445d2913134c26c26d410f60c122c83045a526992b55c53c26c8f8458fe1266aa562620af56d3527c22434cb71365e83042052b22ccf0b504490217e4886aa6249844894926a985b9060d5224ae84496a25c9b09933c24c5a9a686a72648a784595b182409792d233c4e4c88c89332a4ab0c89526a82acae952d685cd7119f354ca99233e4ccb493104aa9e2044cca922cbc9bb1316b5290548da33c608d30a91322ba305391854dc24c4c44d88b54d5b0f625c679025a430424d372542049894d19e2482541e49c89f09318a2c4a919698aa61222a4971390862a6458658a650492b32266678272a68991b44d8b126a2044a8a94dc3d9561525e46496909b8913322d254a9a3683199ec584cc634998b515b22d3154cbe834cad4dc6787b15c3042bc569422c42bcc908b2a4d54ac53c988244568634c48b07d20422ca907d1762bc126a796b2a49707d1314a52319e29e588a395d28a4c44c5230635f4a996a2be5ac30e988af3265ad472c619957457aae1632d698aa61655a4a28ad96b51cab85788b5fcb6a9e15b53d2b14511618d4c4794dc2622b61caf21764b8cf18a9c858d392d45e4b68c1a9e9493286a220af2041414ac2b553205311314dc33c988409312f4d50bd27c2f45355d2a42b45e89f16e0ad1b4811312bc53497151224535a10d507f2bd690508a9354a2b0a0a11aa5e94517b12e1d44494f2544f93715a6784c461545204c14d418d19e40a6a5a4a68970ca8882f4cf274266568af4a44a457857aa61aa9289d1828b9d209595e9c87526e316a384dc4dd89266a99a14a4a888527a15e4345340fe4180be6993d4e44dae22aea988f89f24d2905f1268696e29a4291212916aa69d22d21acc493d1d29284e4ab28e624749792a22244e85ba1a26a40b0a0d315308b17c9b8fe16ca78b5a662d42a657886a8e3145a8da2a64dd414442dc891371374441fc5589118d18d4dd5525a504b70952d44dd330b713242a9a133033962559992649c84990a1945949c902928264a917a26c409d29888886996e26c06b53cc794b13e4984f9361323195e9189a84faa617a4e84995e0b7204d31111940992dc9313e2665782044196e1944e9161520ea888889426985b8af2f537304d1)
(k 10 26 0x1471473549aa564bc2ec65a7611916a2ec09e9889f0fa45ccb25e58a4634c45c24c5a9232a23548b95222e55c126289232766596216a6985a8d322e2c4a79194bd29094a769c80ea9782d5292725b9a609d34cbd1312c44c92b3440b54bc16a94aa648c9d8610ea4f4d30972c46792b3242d6498cf11f26c2b41169a95322ec5a5219e3d84fc8684ccaf0ce1320d68b99e0b51a235867a2e5889782d99e258c156c434589365187b28e918c51560a6a6626610a4ba6256c3382dcada3e57c14caf1630b717c6706d23c1acb124c5242d2a495b25c2147109326654d311311449b98a1ec4cc26caf0c5284568b503918c10a5a92226645cb109f12e19ca8a86679561fd2b14f2b69193909a2caa487b0a60fe2f8a98d629e388ad9231f41f5291464c8830ee1310ab02f95649a564fca29372646a84c9694a418ca10934cc47c6a94950c9516230427e644d692a3053503e9324fca495316a28c1ec2d24c90a26c48ca11334d4950ab1dc588c145c4d42a64c8368a984995e4c85f0b7244ab4aca2815e4982ba664352b26a9b89a92b3544ccc11064a48b2ec27c2c49a830474a9212e959520a24a84f9161468ba6603f9269f9761354cd2903f95a3044bc8b8672c4748bb50c29e9f85d85daba27ca794151c23c518b51768b8589170fe99a4612e13e95867116256608999914d42052312b12911654ca94fc24c4a52343422c608bb45c4cc9596214f1329f849a2e2ec9587f50cc532c1165b89913508f67c5186f2de12b1164fa92292978ad95e1165584792b345330d14fc2a45594316e11626c959a228c4fa3e0ae2a64acab05089927cc115e1024acb505a93e4884c85a549182292a68478974ac525312469989a88b13250c91ad61162653f2a42345a8478ab2a42ac9589b1424c85a93f48c428509826898a12e27268895a3e48c2d5294342dc6084c4ab1323045798a11e3b868a3e0ad47c5b8b522c6b045a1a5d9a6888e3))
(k 10 29 0x54a7e2bc6888f13f1ad231162acb795f022cc1344548608d62aca1a3e38c5da22055a3e2eca68c14446588f2a6495350ab4ac4e815a9f99656c4a8d124a22c9d94b1564ad2917a0a6aae1354648898226a6593e1bc46413a8ca6a0cb1bc2f49f262949112a42f417a6593e3f827d353465ecb595e252af82148caae0ab1d2ab9412622ee9484ead6af825d2924a504888e902ca2228a98898a524d48c93e65832d3114d2ae4f8a9982a78a383f29e4a49b89f05595227c358bd102ab95e95819492a9a5045e8b5a6216a40840a462564949d1112ac22491a5268a160994446885b2f649456d1f1564eca589517a9785584088f95652446865a461068589d2a426a7493d24a1232a52925423cc910b2523244a4af1452ec4bd1f1565e82464b8a914625e4c93a5349882bc894a46284ca2228a18a8f951252254a493124a5584c85795620c4687710e22d0b345070a984d85b89b1414bcc948c8b828e91a821444bcd35045b8b54a42dc9126e45ca8816abd88b09b2b4548b74fc2b6a08a916a69833c755451f05b8c9504549511c4e9064d413a4a8a560930e27495611715294996056d4b0a74acc91568f8cb13225254a7223e14b196224a325e948ab2c432c698ab4c447c47ce92624e4a892b2e24d4558d30749231a42c5572721469789b0919464c8ab07f45d293450d18249432c4f89b15647c8b92b46445c658d328622c4a9231325d93304c933133027ccb09f4ec8696245c5b946919430f6948949160a948c5794326c558949761331d44689934c9584cc8b89d94650c2a48ba46588d34c433c8f93b2a222e34d290d322e4fd332566483f8c91aa1aa4e853c911512d4998a8a2e9494912916e2d4648c109d1c4a495911f266b09312542bc9199e10d1fc4e8d52a4e90a68d326a8f8c5846834c6b1165b8af1520b728d3b2244ea522ac2762dca197b23e58ca594651c98899aa25889593322e2c49196d314d141c7185a4bc91712b274b08959164c84489915e0d52641cd594ac27d6f13d5041cc56caf10726632d170a925c32cbb2c46994b4c41571d4894d413e3f9992962ec4b845cd508baa2244ad16a50c25c698b532c5b8992a4a0a52057952cf9450a717916eab89da0e1aa8ba5213e34ccb28286824491a525ac5a95d1323b4389412620449164c89f26a5052b4e4266a091721a13645d2927213e25645cb790d2864d845c4dac60e2ab95213e9995e0774344349495e45c4a93352c2c6578f61294d455d0d266418b784c4932a630492a960af54c9a92b55c318a9906095aaeb192e22e4953322c55c29c86a724dc989290b52528389ba4a6999214e43476895851ca91da28e45ac62a29b8930399aa8b95e10d2dcabade1aa20cac8182ab9161dabd8830890914c460ac630aa29321dc224868cf2c4bb097152a1827ccb045aae15265a6a26aa192522e177286584305352a42c91717d4c4679aa9984c4a909a89d27c4d4a92b2609290c132432d0d34d1911f1572bca184a55748c24c7f1310891da4c4a192b15748c5a95e2353909c9570fe4c8aba4613aa190a0852bc28648d4b265250b141c2fc48ca6a4a9984e89b95e6085488904c4731251822dd4154cb785b93115226260a6e262559321323484ca0e33e6d41ac8390d2ce5ba5212629c5589f15e3053534cd142d2d)))))))
(br 105
(br 132
(br 104
(br 133
(k 9 19 0x918a49120ba24e748236538da1ec47c8907f23e46c951b44482ac1453d2d46b0b78da2ac9a9313a4b75342dc8da46468749020892627485942691a1d25654d14d26647cad853a629e96a8883a8204a7174438a90fa4b42ce4f4a7054cb54f49f152888284288e91d4a59590d226a4092d2dcc10950b70f28895e2f64c4c78a1116234608112288ba54c9f06516e0b4248810e613eb384f91e22c2365b96a13d23caf2544f48714d03a87f23c4491b2a65789111a22c60887142a58a393509289ea3ea69310a1454b710e26226a8d92512726a29a4488da2a26698a9611b22492aea479565e8608a98c107b21d1117a2dcb30bd08f0b70af2f54b4942dd570b71024a8398af16624c5b89e8ea4285e8a113e17a27c5492a2e253a360a215231875166889920af23c312b389193724e52d4d13d5d4b084a88f2ce2bca796f15223e8d8b32b2a9898ae25b896844a6e2ce2a53d55c0b752c6b4e44549a8a693552c13e2965389325459ace1669ea4a21c59cb793d0ea2bc648b744529)
(k 10 24 0x478af9862bc5585b8ab0752bc02954c919312dc4ba4e15b41cc3093a2230c5e8a5855a8648c12aa59672b2a69112dc9c827d6f26228d1b11126224e5b85196697856c579332ac23d1b0832b65e82bc51ab62d8978f62cc4cc4791683912948648488b50ab20e368e21249284489a4a8a9a962b643921024d27534bea5e10e24e468ae15e4bc90a361842042d4a591b1222cc6191a3246b0b72722868d9372f441c1b4892422f47505194b49d0d4a55108d94b08d92ab784fa664dd291fc4cc0bd12f2ce5a4b715323c90a369494926e4490f4f426241d2905490730c32429a29a4a94320e36a5248cb724c598c102ac5a91a3249509e11a17d4a4919922ac8d84990251ae20a109b1165a8ab54c5485592f0f24f48d4442841acb72f40ba204930952f41522154d25e88b0a17a41c59923156bd83f82f51b2545583f90248c24d1125e1ad5d02a48d53406b2dd534a424cc91822cc2dcbd1d415630c930ad926838bd2368689b850a225644dc9325e2ac94a4211116e2144d89313e1e42ea6e2445487510d22254c296a996e46888986222598a698213e26c3c8608be13e2697a2b648c608a30bd41c4f511088aa64689697d1c5910268ba13e2f8608b5444468710ab28d7f02f5531243888509f3044a54d0a697ab885e8ea1462dc33a948e21748d2548947c47c4c44f91f098a365a8b32343a9370b709784dc97a96a996e2cc3890d1d45189282ad4b47c1d4948519124c44a41b54723e27c9896e8d85492e1565991aa688d897a524844991f4cc4341569e85f05082d9529e84889f1562e90d11a54430c971d42346903f9869985ba528d8af1669a81954b21a16e28d2911f16cbd89b0b71829a899a362bd2308d8b74c44d49713330459894a462369b84a48d0c14f4368b34bc4e45ba3e1234a50d2044f44f51b43c27a4282dd8b1021024f4a6ab65a84695611a5084689494d2722e28796a0b554c9e897ace5b8a693e272408ab048d2f234a115e8d82a51b1162cc7508d02ac51a629e8a6a466149096a2e82143a89f09a8d8a994d47c9992309ea1e46d5b305110af85b8daa5828c5a8da1443c89746c46d3304b9463884692f24a46d2311b0a347c46c9796e8881464692f60caf89990e878988548a588b2dc6d1024940fe8d8be1cc4b92a02ea3e5b93321e48c7504f5315bc1b44faa224aa38c591b0b69197b26e27a1734c4a5a52978a69234cc4590f23cc929c25e8d92d06094b5c49884aa3e4e41f53d20e0da2252f0b714741c93abe20eb283a8894a4bd012a83a8e4bd671862ac49a6617a3042925e94526e8d9390754bd231232360690925b92a07925e8d84585a92a5b852d0756c918288a116f1e45a8b98ae4785a9820570e61ec4797325241cb195b51c7f2f499a9a1291372528d97a49c4bc94aca2529182d4bd5c46090213728a2d52f06d0b74dc2f45ba1a28a92a460fe8393303a83a97ac48a70975ac5ec59c5a53d51d4d0578ea9190d0a69521ec408851461fc5a8bd5c51b04a8a346c4e48da464352932459c4bcae8ae8fa2525154d48c0fa224538a68da4bca309f17428c7907528eaea360c929a2044face58cae8b3a5e57d3d44515))
(br 116
(k 7 17 0x15d049a2226646cac94e54846c9892124622ca714215214926e618ea6089f16e11b27c4c48896e2544087d29a6088d95a494ad8ea1120da9891a2ac2a48899613e57a1608527c9992f24e9ea6a14e5a90d12f08891a2223a9592ba224a914230515)
(br 118
(k 9 24 0x4bc10d47d4b1564485192f2cc8c93503fa3e9b897aa611516697a6623e879272361212ac5094b0892420389112ac890d21bd4d11a0be4f89e9024bd1b03b95623446c4290e27c0ce438a1204224b328c222504ab25e1bc5088891a27c2368a9432045995a09ea36558c32662044452f11b5dc9692111a0f22ba3662caf94f29251c9391f25a4cd150559122f84451511b13ea689e889242558da12f444b32a4b512f08946c5592216a156938204ab46c488a12bc1365a8a313e08949cac92112752c29a5a92a16a9b856902558b30ad4cc2b4518b34bccb1272361568888d12632cbb12f0cb2364442156721e2849092f16714d4f4a589892a5644b54724211628c56d1b4bc8908da62204a492d023d315352721e4840da8d92124e8885349b4bc511111560d643d532ccb50559665481528d89727aa69112ec1e52926452c49c4a95a21c46494937141434a28c34bc8782847b099112988a903a9421ed2f14b18425c811312441692eec2a624e42653d15a5c52906b27a06b1ec2b0a14bd3546c0a146d4d02b93606726c6b4bc2249795aa98558a683d9311e42653d13d4d51b11b4cc27c8711b43c46c2b54b0ad27c4f4989769392f50c1314f49a8511222845357508a9424a55946c5681ac8d9369784493343c8f13d14152c26a198912c2544309591028d90d11b4bc4bd19141454236205752ce2ea57d4b14b4ccac84da5e94859c8ca5e49c535930b31249932cbd0b514b2b45351f0d621c56c2a6568872cc2b49992e1b454c8f0cb4c52f13911f27a4dc4f426d2954c93a5e27a252939960f649d43054cb34bca6a324c90f04d96a0ae93d59c9794b4c54d12e4d425c544792b44bca69312841b4a7027a47a9a56c6d10a5484b89ea620a113298a9a4d4af46cc9)
(br 100
(k 9 23 0x27a5191112f0da6089791f1654e44c9022dc2dc47ca34a44a4cb0e614e47c252bb95b2622a53d2e20d63a8948a70cb1cc4f47525449457840a3ea5a1608da965b8ba87324e0d60c12549196e16e59a962962cc751521823081f49296e27c59a7a85883ab221c978594baa16504216baa4649c91a4a4dca895b2ca50c9394d28226e41cafa8ea581f48112e46d1f12526eac89190e2f65152f0a107f2160fe5b86b10b2ccc11150fe3c8a925e9e89e83c8ea11b4f44dd591fc4392f1855d2f449815e4cd2359ca8937050a525446144a5232b616f4a4368af46c9bace5384a48f236a58a5a8e24646c50d4d28e2f52f012f5cd4d284988a324a444284c154d1b10211e4595f29c9489f1662f53d09513323d0715314b4a527046c9528e4cc9e94e266879071162f47f09715e2525988b07f0a5a6e2b459cbd29e17a2cd3d1d449426eb397a4c5a718b26eb8892a524a8a58955650b4d406f2cc999821524b89b13e29c16b5c5232dc48d1109b28ce301272b4a7a9a9189196e4bc9ca5241c0bd18625d07166a0824c282499468393748c52c41c932f65b93908b0b0a9aa98974bc0ad54d2f12f0ae9193929d1f0c1a7a4d51b0326126a08e22a54d236918b890209b8e29188132246d4524e5649693d27241c534a094517b24c5a8a70a695b2965745aae24b45994509516a2cd4117a91816729c715c51b4bc2f5311234a51512338d0d)
(br 96
(k 10 19 0x4a8b708f49c438a308f04983e895216a68bb524992a4152a490723e4bc8b0a31192a4810a49521b45a93d1464bd1103e8839192464bc7354c5d8ab87d27a14e21e49d3d13d0b6ae91520456a8212342d4d025e0ea9185396ea6aa60e6a093d2654510f027a40a1e5384c90b47c5daa6888266a79451bce32cc2223a848c9690e49c8f9661022823a92a4f80fa8faba14312f2a6176a1a828f8a3a362362ed2326415249c8d86d26533096a9e29e3a89991e7188391f11f264be91b2ca9e812f1963eaa623d5d15d46cbe94347ca095f21e23cbe9072c64dc1168f91b20ea9a7a2929184b8bb236998b51c688a421671c6ca84983a8e36545b93749c24c8715313eaf85ec931968784a8a941c8d84589e8c28444890ca548ea0ea4a8ad0152cf89f4f4755342b5a746c10e40a4657c7194e186b8845897087214488a29661f43d8a10a92dc29e10e878ea46c3e8b72545684a9265d8092926a592a1ac458ea2cc5341d5371524f88d91126652c54d0f2de53c870d22964085980da928ada364a84a93e26e968ad1d41523e90212a2e846c7514b5353d08d92a21c408d612a5b45692d5c5672b285a6a25e29625ea991b11f48c439672240d68f839aa659c8791b1fc504b795f20e4dc93a922a62824dcb296128aa591b4841fc2844484a8fa23652c75152ae835a2a52452c4591b54c2a646c8911e18493a5ea383f81cc7f54c54d1b25e454b38a6a920fe505214f427c9784aa9209f48ca3ace21c90a664d416f27c514b3152b38524b726a11e4b8d60b712e359455d421c5d0878872845a823cb75244f8a94f410e134b5106634308b314227c568a90a90ce0d68fa7aa98a2892ade52c27a9391b07f1841852313d24e8a83f88d96e2044d11b1020f4755242041486102a1cc47c3d23613e5bc6508f12250aba0e6448a088910f59c1d4730fe282ae93d08f166a5aa64aa1614726a43c28a42574a151495106166a98918fa22448c9913d2422e844952328329231ac12a2b2508a0a428f91527a1662852714f0fe2dd0b1523985091f15a25c47cb70c795d22a4a94915a28e4cd211fc2a46f0d68d8398a908796646d0b2824dc872ecbd)
(k 10 20 0x5692a4bc51959072264c09610e24f54d22a2041e44395b2be4cc839272160a68c68d88111603191e43a162dca709ea1e5da220a74442164450f2acb084a813c4d12a20426c874a4558989124e41944d15a4c84a902234565110ae8589e94725247c21d0b1112aca754c8a821c494888e60ae6584c8caa99765987f14b04d0da1021071b47104f27a02d1cd2d265292243e82363692f27a9494e0b350412320e4ca5a46d292ec2528389b8a72a246c94afa1fc1f4bb24688a4211a09084790e548a129c9391f444948b31324f8a885b8a5887204234a71411a41152f649c5387d5c48d48c891372ec48ca908115729a919150fe2962dc0d28fa9a23cab8eaa72448468449310890bb4c5531225b96317d56c2dd2313e2728f829a44a962051549c2ec54d1f25e83a5286855d352422b632d231535d44d4658b750c48d3913113126ab3898ab605bade32c6f11e1fc57a8628690a3614b49c9b8ab96e868be8b728646c90a5e2ea2a65053d135236438b3a46142ac89ca5e2a61528da422824bcb79391162ad0d41c25450cae8a12424c850a0e19c52c458918d64e4b70812b4868398950ba092484b70f227c9115320e50d5323627c2b85646d1020be488972acad1534f42a64d89713e2524584589f4dc4193226e46c3f8f6092106358458ab25454c5aa5e5b82dc4ca0e14b2651b1531669784cb6220e54c49c5485d2dc25eb693225eb1aea908838a5a5e296296569595044bca6a462b68da1a44a3e0ad8a199648c4c92f4a49b890a3612a569852f627214741d7513517523e8395a26aa696b11f4bc59c9ea36a99125253304085aa821fc8924e4a45a44c49b9691b4a594502b4792847f0a38eaa68a2a82ae84654d1964a49c8a90308da1fca148c9985053309546c2824489548d49454574132a48878b75049489485b922a6825ccb17146c512240ea2dc8f0910fe2243090f46c204ad0b72641521d51b1024382788712e1224f821c8916e4c8a932d670b51750b32041442d481224504b8967252308568cb2442bcae8a4ace23691b0611b2dc598a888112223c2dc8f966baaa64a84aa6a3585788d84ca4a524579531e42a4409562cc2ccb707f0948f25683f96e448a4a7213223c8709111b2ce4c84888f9662bc4c95a09523c224bd95e53c17c1849547cb70489662ac264690991845ba4a35a9622a57459d1b2a61325047d26a0ce4d4a69532840ba4d4a122a32d2514d262131282ba8252ba1b4254409312d4891151125096e26a54a7a858568a495326e26c52c2552343439a8215a1ec1e4ab4c4086aea33a0e2ac4d8b54842a24844915326c3999614121a08b254ab11a484492dc1442b28d92318424652c9ea622c2948a288622553044a5215332c9c8e6515411411411fca2aba083a8a12e1845b8b546d4710711f46d291471662b8a392920e4941453d1244a4659455052126448c4844c91613122cad11a0ce2b48913620e4395207f0ba43c791072364a52111b24291848d1b25228e48c2489ea52265072542642642b51f23617c6754c2b4a790f15f21e4e4568f69a89189093505d2422344d47b4a44912115c1ecab0891ccb728416e4948da420734845d04112910e4d42ea865bc2889216715e47d1b26e1cc6b0a3a3624294894a461cc79065907236a59210a92dd0d07b29655851c2acb75d446d2311b4d45d494a1a0f615e838ad1961fd4b0b715632d210ab2464dc8783b8cb0ba21c3589746c8685595a0f873254912ecbd))))))
(br 138
(br 104
(br 151
(k 9 23 0x8d9672fa554b195f2662aaae8bd8c69193d24e01e1023e9274ec2ac5756f4cc29475222a089193b266a685188391b2d48786d5445053114d594445210b097d4f4aa92b1312da8d89e89e8ab1671e48117b4b4a287513b0a51741e4852c28691150450444aca282a6af212d544989210c21372fa44a221820c15044a96d14abc902348a888da62484a6a3a18a27a51ca72a226662a3a434a2b1214ecc8892ca27424c558c30a12dc4a8ea0b51a4a295d27a595310b791b444cc84125a0654745a8855444a898946528475315e41a42895b26223a8d83ea46b08c486e434ac26251d2222969b94521a908b893d10e24c538c50ea23a36945534a908915276847c58523204878a593748499823aa5a0e21e2c243a464ec8694a13b4344344354b10f4b4919332944ec8390f2464cc5d26ea092b13b1565ed1b11d0a38a34dcaa9451562ce4acaaa3657c9993f4f51105fc9e95f12328c28d1b1b12462d91224ca5282314999455341464e9da9c84783d9072744f4c10fa13a4ec8dafe3b408b23d7f32a2f62d51b15b2fe8391224611b23c224c14f483b3205109b2d5712aa594768711842844e85453d10f504909123c890a4e2fa1da20e4ea721823c8ab095a7a4785bc9d91e26c55a4ebc82d4609121846903591222c348184892944a96e5e84ccca895963484a2a0e20e5189b24e0bd28e9384a96e56c989370f649495a964ec2f4112254b52dc2dca31862ce99a362aa51476a2294828d3b11e48c9e899a4e07546c2f68da7649c8392b21ea881b485189362b894d24a18a5ea8a0a28a36046288916a8d827a760769192b4dc08941c9da1a25687891a6e4cc4354511d2668d8a28a2a3641cc511b16e23c3c93328a2de9e97a9c81468d88d94e5a849a8a41c46d2708f25687a621552ba46c6d0a2a6e0ea8d95f4f48ea2212729ea59632764cc8692b04b41c2a5114a4c9)
(br 144
(k 7 15 0x14b59452d1d11f11f1372dcbd0bd48c4dc87a3a9c8868519562922824e4a4a665e8c5a562568ea0e17a4e5251da51d3312b4e4c989c93362431295ac62561bca396316eba8a3ac226c9b94b2464ec93a520bba5660c49d5f4dc1d49590751c4dca3a6657450491afa11d4ccaf891a7a4fd610b55142c651d2327e5f4998b54a511)
(br 158
(k 9 22 0x8728e0c142c9f923474518a391d11d47cb393f15b43c9988e85054b0a5a824fd2326626642cbd08123a126858f24b49ca9223a2c85eaf260828952b0847891893a6ea481ac54a925b8a88a90891ac2e95616e47c3c96f23a9c89c82ea828684485d05d304a35345242d24a96e284a516e10644895123174509610bd1d4518a91491e54d04496a16a9c90214b2f53b17f2921e5510890f24e4528812fe8584e5512c217a544294492722dc4fca352427e3c9422722c8a92aa8e89dafa2764753146c11e0f6504790b23045b97a4e4bea4a13b0752a292b125f416e8d93325647cbc88516f23c91a9a29210a1d44eca48da51c276a885a2f435a362a292ae211b24aa697506a5142768daa25f5691371672e2a393310e16e8e95f11b5344dd1f25643c2a50b28a9c90d0b7a4aa0852c9593f2a25748ea3656c4e50d28a9899205ba725757b2c61494dd3308f0b8ac609b524aaa7e2c6479334dc11e5aa8e5f45c460d3f28ea2a460ea18a4094543cb788795626e57c4d9711568f842c4cc9fad69b8b723e43d2b0a696e1122e8bd8513240ba578ea1862d4224c93063c81e49f1020ea6498316e5c46306b07d0ea3c91f2ac3246095211e2bc4f91f02e8c65b454a9a2942942d0a52aca346d11)
(k 10 22 0xc6892a48369922669882f51b2fa4c4b28c14ec46cb0a162a214e8da9a3122e84eca72163486496111b4c49d90211b22422c691520da6494a3b42a2548c111b3251d125025982b090709398299a822ee1471bd691365843f8a4a66948584bd14925219219412d4d1522150b1025b85ea1e25217a11e648478921744d8048f6b48144bd1dc4289da621512da4b4988a55c4be8ed5fd1b1290770ab5a4478972f442c9593f1022165e9412dc5284ac8d96e6485bafe8385e8a50f217a448a93042dc2dc6097a3b46113713f29e9589b89ca565156b2b62f69d891a660b6a6e4ac315332d6888b317a17a29488982858324628b310a8895b29e11e53c5ea1622291891a723050f10f08f42cb592b2b65fca695f1294fc25299a9e838919112b629e8593721e3d90eb38a493723e8d88f29253c9388d94925a4e4648c63b4a890d534a096305ba364dca785291b47c47c810a543d3b12520e5848894d23eaf869c4353b43c8708891224c999562363b48389d4a429a8885fd3b26e6486b16b156ad89d08f27653c5249f1890c657a462369984e5410ab2de1f51143c08729ed3a66838ed01a42d2dc29a4b48915229cb51024347685a93a94ace06347443447d3911b2924342de1d992a681644da368ea762665ecb183eab622d1107b1168792910e2368382ac6913707d4345594a21a0faa09020d24452905d111204948956145343688da1a649120252241b48e844a528d81dab60e291814a8d8fe3e8d625210f41c9c81da364089c8fa01d9023049f48c4ec4747d246292cd94a4e8328712a409f3055b0f613e4588720e2ac9308b3b58328c11241cb509d1362364a4550c25e8930932bc428a49292464cc9589591e6182958f2d648c5394516a2245498210230453caf8ed17a4e94d10b23c868a0a7e4eca29372564a429ea489291e9190e0c90c123a5ea3623aa088e88e97a9c85e8c90f65054d14d2145942f49f8ad93f51d412a25244e51d2d6142498b789c94d434c941c5a4a08c926213a9c86114e24d251da3c851d1f23a53cad8812165041254912d41c41d311234ac3252514d24e9483d861a7e2ac95a365b89589692b11b41c918a2ae24cc5350d32420ea08a0a4a4ac8dad22826084344fd07266a08ed14142d790a71411252dc8dad2b088388399251cb88c12363b48ea6226603a9825853f1568d90b0713240f2b2a4a3b448cb4927266a085056910b6550752448c246a28b71dc7691d14a13624a2948eb56324b510b0b52c25251d21a3b46108e90d17a308ed28221ca68fe0bd46cb090d08f90d5c48d82dd714745c50b29a21c959232d5950a096e13a11e64a0e28e8d8b3a4623676ad29c848cbd0a6a165b849a7e4cc938b387b0389124789d0af2d42dd3f13f11eb7a36948d6094a7e8e88da4e57cb293312948c27291a824941fc4dd1d5344e42ac2ea3a8f821c8141c2762cc3f29a2ac9389c91b224438d989d2fa838b090d48c4994a25226e435390bf91f0f64b53b13f4a51b14512946d2511b11623c92a4e21c21d0732448ced28d4b))))
(br 116
(k 8 19 0xc10750b713a2366191a3044c4608c32c24445790259c4741d53f13a5284e8a5574a925222207f2464449f28a5341fd294fcb519209892aa295122232c294c11422bc42cb511b27c30c5a95628a14a4491111116a8d95216e08b0fabd9453045a93a09332422cb712e27c4d8af1561925089d07113a2b4889512d5294ac5842a44acb0aba296998979864fd1d15e16e558b08a92d41fc54a22152a2833a529081b49491ac09450c31fc234890f26484a4ad1d43e8851292544e84685a4a693922422ca70fe5a8514ac949252b892a27471047c6495d1862b53b29a4bc9eae2594a50ca96ab08308bd87f12b4a44ac8da161041c41c52b13e4a54d0c25a8755444bd2104ad4d544dc9953125f4ac8564b51c4908812a50d)
(br 100
(k 10 21 0x13113123c5494d2b22622844c53b21656d6f2a218423d1914b1462ce5152f12506f56d4d18d58c4bd6b12f24e5ac4f8a34cc4bc93a222ce9c85192549cb329e534478a727227cbd9674ece309188b04a91e5e8b34bc8390229a42c2165ea4a4449c8a5aea24642c9f15228c2d52f11947d371252b24f442c4496a54430a364a414e6084ed4b2b22d60a723d4d2543048113d2962b8888c214e43841c730ae52c7505fc564a393b5bca759cc797b46c2b42b44394d2228d98a5486b0538a5a364a41f8752a42a48d90724e53c358751122787f15e51823621ca72a44a50b24e28c4a93e25231e9189f29e1822dc658e651c3053b16b4cc5150f0ad204839660612344085691220c9e89995212e5284796a24a2d452996216458719661c611b23c8927c494998cb11b2d48390f1164382dc5293d42c598af2be51c42d3713623611e2bc5995f52d070ad1022dc4d8af48c0f2839411c657ca794b14f48d5909721c6b03f8a887129a5a9330ea8d85a91e20426e42c8f0e617b4f51b13d49cc1073236448550c138c952f54906525e4dc2cc9b89bad62a410e548888e62cc5e93628a1ec5eb160a94dc8111922265a4625e4dd7d11f5bcad93b29614653428d1111624e6597327624a9c95b0cb4cc978b68b341d2914d0da1365683692f1114f45682eabb8bb92e444a323451c9529c20c658853142344f45688d13653a8a10210e0763c85b83b2544087329c304a327c15a4f47f07f4a4a68874941e44a829c871c45683191a2145b89195107f4f426c871491824c4951113142b4a327c27c66cb38fe29c810d6224b504a9250922047f13124a5148caba15eb584ba6613d18475152314bd46c62c9795b27648c16e91a4a276539c69f84cca2a7a52c2344dcad17a4c45153d4bc21c9517709b98241d3d26252d49133292534ae8c15644f4a289eae226eb389da5e16b535592d2cc8acb1612f5149caa210e8c8b487f1864cc358874442229b90710228a9794b2b2be8838bd13324a24a3892a14c23c8706f2dc4cccb1594e42d54d050a4a919110bd52c97a520889524c4d38811e430c4fa525c452441d2908f1674fd1121c30d4b0b894e21c3aa5e1ac4a427a3f96724e29c9f2621292d4b89251864f53f0b52f69791f25427a4a49f2962662a29295e32a21c9ea7e12aae96b1295344ccae96b0de8e91f25e5ea361694944954511629c3687f26671a5615f27a9591b11b42c94897a4613b2522544a5592b44bc23e5a8552cea58872564dc2bc51a1e25e56d1b21621694a722aa0ad1d4a310e4e51908712a272518459230de2d52f056a5e2f6518c241c296276ac9292d483b2a0aa2466590725e1464ac4ad1b4e441ca698d1b421c51a32b589392927219643b0e38ae20a2a9a62c5b8ad882564a30ea2546289ca969d93d47c6582d4a2829859ae2518bd47c9e82d51f2dc478cb10f296ada5e58c4bd6b1c6087a5e0408ea979463098918625429c5512f2d42d4b705a8cea6a462968583b8cfa7e42c978c308f8bd52c9796a4a50750429d3946ca71960a743d2f04094eae8a489b1124589e9592b66285649e89f94e8d8fe9d85aa6e14e2349c8978935ac2d51b4ac27695836a366194f095a5e29d5f1712b2a5897a8213f4bc32d2b41c93859d3b2ca5742f56b2be53ca083195f17a83856916859294c50d)
(br 96
(k 10 25 0xa58bb03b9272822896e0b6978a094657c9d93304e49da824f4275072c29090208390251c4bd3b4848591610e2b4b796127c0764bd2304a8a72724bd2300b4ad25a9d92727a4dca095f27c13b2b49e93e4bc359020f22882052321c4ec8b4fc594c6848ca3ab2be93b2822822548fa6e4f52129457c978918aca4208748498aba07d4843f0a25285b84589c9191f49b8939c652852a7a9f84e8968faa484fc9094a3a81860ea5194a18c7d04647d0e25290e1e4810484464a32943caca268ad2a412525e43a462660878b7a66a48b899d4fd6114941c2dd3915a40a82598438e30be9371c6528c218c2cabe9454ec1841f1a70d44bc52a7a26e38c8d8ba2363484647194a3a82fa528c212127246dab12a4e85d15a07c1a93d2042365296b49c3ba5608f27e1521529ca365289f91618c3b871a8214a4a84f48d8952952b0952cd4d127282544c48a90ac848c9d93ebd8a94fca589f92320e51846cb5152c690f2669c89f96627eae848c8d94643c4f8b512a0fa1d4599914f4aa95916121652d4152428c2660d25aa3657d3f1665853117b16a9584e8b88a7a4662c1d5472ee5ecb98a7a6656452d5f5849c853c9c93d16ab0a0e4ec41d2b12f27e49c9c9c61c687a428e813e1e4aea7a38d2b3065d42e29595d08b1f4a48ad59c22c6b1460a4a3623a4384395f1749f02d51b2e257c9f0fa2b48105928c3b8afa8a9f83e8750c303c8fa57d330a11248783ca8a4384f94d2be1f44d15a14a0651d5331261954fca713f30c458e328ca9030d1b2625549192b2a4af88f26e38d2f1231c632c0faafa5613e22c65a8a90838c538439521c6508b55144f8ad2cd11091a8a4cca685282d45ba969889188eafe49c216b7a964dc71a822de4e933504504b787d2945489f48d231fc9989f2be26e4cd0b2de4a8b0a4e43ca291b4f423d5552432c4952329a41c8d91f56428aa494f1490fa3b91f4645843f8ba16f1234942fe9196f31a47442d1958428285a9a13e5bd1b2be216505075244950f21c282b095121614148cb78a0a4e514aaa9227a8392523e46c276be88ea924f4b889995223eac9414c446c24638d332824c5594655d14b1594cc24e99a3223ea88e32621c6a290f4bc52454851491a9207d2663c8b312ec683caf62cab382cc918f259ca38d65345094116aa58a486589709a2cc4f8f2224b39551429e81acb5142b885d25e565390970f622c9789e89dade4e89e90725ea2891a6e38c1fc292c396b1524953d28a4cc8ca360fe2fa16ab793a14a0814cc9713e2751b11d13d48d3721e38d95020c570e62049b8f22b248c5d90e24623a8d92a07e97898a0e43c4e45648392321c47c1c52325448ca9274254e35fc27aa294b49d3f04ec918ee4bd4514b5245c5370c211e2cce311f25e8d89ea4e0fe98a561865144952b08fa96a084ea765d48e9230be8a59235fc9d4bc1524e923092ab23f87d4e432c5248e93f28ea597b2e614f48d630bb56449c8ea6647c474aca0e1250e22554b17f32d2f58432c5ed6124a4bca591f2764ad3712725e1dc9f87f10622c508bb11e2a4e3484bd)
(k 10 27 0x2ce4ac49c3794d272224bd1272dc51810e10e62a7e0fe3c8ab17630c5b9422469783caba07f0b529c284a50a12ac314af1962dc9f0d64bc4dc71879252458894ac518a296610ea4a220518b72d24dc107474814e40fe5b94a20e9496a5d40e2558a509530c3150716e479420a09292845287112a2cd2f1462dc8924a04e53b1c64ac9496e58424a30ca7ab2362a09391471474e54523a139495612c615699899a528383ca4e48ca108917f07316a5b85b8b5266388b092323c276aca4a5081e4a111293a5e5e8cb09e8e331418a2ec21c9b284a492948c23a1b4a10a11f4aea561424f4890ea0512d4a54452109f18a5684bcb3844a425a8bd11b2624945e92f2824a49994b564ed092a4e25646c769751660c516111e15a28e929312c28d97aac8b31e413323cbd2362143152b16623626ced4bc2564dcbd484494b7284204a34644843e84ac8f4bc58424690a5e5b83c95a41c2c2109890de0838fa1a8ad23246c4f0f20f2a6aba2421211f48f21c1069789089191b2164f41c479176b09962c22b24a45d8811e4ad0790bb12932c4783895690894a6224251ca4a7242ca6a0e26e25e9090e99821c43ccb2728c8b72ea1912fe8c8cb2621e52f2964f483ad612f15a20c9ba522748c9861070e288890840a5227841c4f2342ac8389d96e2466597a0ab23c4844f23eac832d2120e21c46a9622222243a7a08b1368882b94a1944788688891a5584a4cb2f47911105648d5344084fa524ec988f20cc13d11d4f485654a69294fc46c3886f59caf8a2a1e23d1129613d2568890d24697827a57d3f2ba5251121a9890e08748c9d92948443c48d2f2dca710d14e208378a50ab21c44446c9490e5383ca968585284fc9b839a3623a1f5594443486721c208484339565148689fa36222348cb15a3c834a5227e43c8f83c89e1048d0b712941c8d88d1365e9765a8a7861a225fc23c06f2f44f32c9c90f23eb082f4cb1260cb08b2ac9f96b2b648d272361bc2f461096266888a718627a5e02091d2f49492b4844ad1141c32c11e318c309991e55832d212f4a689e9e88c8349864348508125656840832d330cb22c308b092f2b44c51b0fa5e89792614e6188511b15a8e85e94a0ee23a908812fe1845293d41c790b3a364c45290f09b92f27e43d6129a8c9210a517a474859294e41c426e28829d6716a38a9a4bc1f4388a15f44fc97a3a2469089fa7a236484670538a496a36897a3a1f4aa8a124247a2213f256388948be4c452d2112b214bfa0e4398a04214924229cb715621c4fc584a725e5344485b8b0a9e61d512352925422c388832222cc266618bd2963c8b492a25e478b392f21c9082aca284fc9ca3643d6711b5651110a13f2be8888529a9783c95a4cca58952d4ed0a59862c215611e2ac458b32342351b0ab5744cd2116116e34a224342344089fa364bc83840a4e27d2908894d5248693f29452c24e4bd1b444ed2d446d1928ca9)))))
(br 135
(br 144
(k 9 26 0x46d1d1d4a081864ea3a9d85496a4aca9826aa991b304448a112a2cc868ab2945049a861a760c12766195d46c574cb0c1494bd11d4441128d8498a732c57454ca941c23a548a09766081b43e83e9a25289a8c113240850853cc11073442a48caba528574a528a9785d274256a29832f658c91a82236132aa9492be2e61529fa761028394f16162c4589d9568e8528cb1073450d59412b41c8d860cc30fe4c8bb0bb2a5650a92466597a0a130c688524a8a362ad1d444c5060a462769389c92732e574b29672c657c958cb8305972a53b2a62b89d8d11fc54c93a824d419653cae8b548c9a8d61615e53512a8d88b2566088f13232c345112a448d3906129410e5496a5044fc444b08205794d4c10a95a4a08fa26aae92d29c2c25492728a4982c22d4a9654a78ab046d3b654a794a1062766582464eaf253cc11361065088da3a5e846c6191d14a5a4c12ba9a9250a9899274598ab21a2f5410730b546c59875444bb063c4eca52645ea364d4a0846d230ba88854ca50be3384c841a36a18474a926a25649852976504c108b41c444305610295614749a8932a445888956514a090d14f2f4cb3153d1410aea3641cbd2c20a74348396114150c928a193b5f42f51b34420e3986124a49c24aac85b97a50aa61326281764e4bd4ec538a34642722cc519322dca913b0a514324a5eaa62dab085ea3627a549820c111b16d30468ab23144e4bc8d112a544ae97a5053b0bd57ca79630bfa36a98afa0e4956500ad1b28417654c9d0bd46c2f48105ea76126a1851a36548a9a4e6082949d17a12a4489c8c129cd105f093304c54d42943a8174a707520c515251569e85a850aba304314a905f3447d125053a7a688c118a368958a99a22ba8db1a27a0ea6881f4b52a57d0c50c52a56d4451f04c8bb13f2d426d2326a8d8b3046ca53142369f96a2ccb18a494348c46c9fa568887b08ea3648ca324a768e3)
(br 158
(k 10 26 0x3149929a4c4be842d4908514a265532cc2cc890992569f96a14a654266a288f21c4c8538aa90e9c85388111a5384d2b619c4c94921c21c610a742c21c8591204690a538f214eae91f017c5390e2ad1b06613ca48399962dcbb2d421c8f94654852826c2a4790d691826c3c93230c408a710e2ad2b0559125188da3a2f650c2651b0992ad1f2d4ed4445e89d25a10a5bc54c50d3515954413295a5a4e855d5320424aa9a7215f276474a99322049f8a912a4d5610545355853113151471853829c5aa3a4cca69230a74d53f0c3524969531354ac92a36152694929390359664d42cc919021594e422c8f24a95aa60852564d4a746c10e5397626a6556f1c688982012a548c314a9a92546cc12ea49cae8254c14b40999821ea6a3b4ba92d2ba49432ac0aa6b089a92d5042a25486d0f22145088d8538254a72a42550b4d4958bd304256a0826654971525614b48f12508f23660a8a12d5042e9452ea1752d4812e25350d0b793f29e2d49992b2ba548b485bca72ba5aa1a0c54352d01e4a71ccae8d60a72d47f12b1964282d43ca1a4484b50d2de4985bd351664acc109fa368f832cae95f17a27e8da5ea290b4c42d40e626653aa22665254508daa2ca84c92326224c3aaba2368f8a4a165482ba32a8a59a220a4a564593f01bca71ccb31452f44b42cd452a41cc3048f196b783988f58414347485ac2514810978ed146214a92864fc3b52b0a71fc998a514229a444509831326286297a2248f854cbd42d1b0ad94e25e8e9711da5350d4e471992161274b79531560ad93a3252f15742c11224e574b79432649d09d25648d252a62dc2d4629770993044491e13a3982d48f32541099ac25d48592523476a5a123495450b895d2deac8ab1812de54d252762f51b11b0bd16f2748d881304ae93f4d40aba924fcb7b0260a3a14625e5ba1a051966ad8c08f623cb489790a2362b297864a76092a08ed4b407917ac094f2f25a4611775bc4292d0752a4c111b14a448a0a1a08312a52453ca30a929cc11661429282a53325649c5ed255a5350548b0a3e9a9832b64cc9592528621a8ea7ea88418b085d0c95d42a4a08f226446c8512f51448d2d29c2a45b91b10a4b4a2ab62465749da6611b29c9a853a764ac5e9453042568da3e14a15b29d1b16e8589f88350d3108d8ea3b41cc3152326210e4d8b32be56d451022acba8c48a98aea36648858cd94e3c844ab214ea294912b23642c558892a4b50979992e250d312924948f8a92ee5156f0ba98115b5bc30949152538538b742c264c530511091ac223e57c8582f9252ac4948710b23632e4e8539862161f47915213a6089689d4bc995642a456448d530fa2a4b8a162241325c50b23e9683ca5e2466299225e5dc3153f2be14264456ca1a362365a8c50c116e85ae2236478ac8a52625585dd715bd1d04749d09d4bd1b125514a988915342cbd08515228c8e9da12306b06b23c4ac875c4af93f26660c5752f04da4639aa62a6559450b70ac90a234a70b72d4e584bd832eeca828c8d0512d48e87d5c429d1f1da099174c515b18a55a36888b88c50518b756c9888d94e978c92be54d0d4e4d1)
(br 151
(k 9 21 0x52447456c8715b15627ad627e6181269f92732579088aa2b7824d3f232ae8968ada92a984c44f4d423c9891104ca461525290712323660a3a26248d410c2a9246d3534454c60535060ab68d82ad5b4c42354508b13a8ca56186324ad8a89a2514bd13119213930422d194ac8e91111915d4c4a28d6a2227e48c52a720874d42b44e91d28a4d56b304a90548791311529c891a3a23a8888920e4795b17d13f474710a93045bcbe95328a30499345650a9a0e4c414e488968a9aba15a15a5aa721968d90756c618d1139504c90c94650d0c946c4093914a12d324ad054a225a941156a491d0ab4944e8a689d0ea236649111569a89c9112244e4bd0a515f4d4648bd08da6a48d451593462149a8a49922923aa4a20e5253904eaa24951d12d2b64e4bd93b5044e442a2268822c8719254c558a50438c929ca996630a5ea3212210710e1b51123a4b42089f887464464792a415646d3522226a445072b611ea191d3441524e48c94e6098a196274524950c122c5584e8ab19662926998e3)
(k 10 24 0xa51413444c43051f2f43452d0c14742b41829296a294598ae94e2368e92d0ae94e49d3315322442c933244c4a497638c2b4ed21a2164d45bc09342d6f5044298229a5489595324624a48d6508f0e624d4129a12642c42d494d442c32ab61522b653c929312ba858bd29aa89920bd2744d51b2ec718a09da4341329c8ed16a08f42c494991333b4d109908f4ccad9431c61ecc9047aa24cc08f29c4d8752a5232162545d86490b2f426ced0ed2d51b09198a136648549262ed0713909291a2a69c9a2131345452a218a488a282362f94e272514b55344996d1312da5a43e899216368539a2216ae85596611e2648d2a4236919da28a28a9995d16a5442a53509994e2d52b1da61862826cbea36234a90ee22c5999238d1112d068a82528bb1522cc22c6882745052d52413a5488b24a8c96d0a957d3309ca660be62aa29a88d88da5a6482364944a97654c9195b2745997a1764d54d0998548fa152a694e2cd1108f12a0fa408409522f423c9d0b35bc3d84e976135176548bd46d0b1c66090eb38989192721965a91d13112646c9c99211927418c8f94e5982d48d8812469f89d12a232a0ace0b54449191b156a486091b0c921c32d5f13a2ad3500ed391262a4c90a947491a1a08ea3e6093122232411d2229989d0c95143040b4c9194869662b4a7126ba8ad8504215111ac459320a722c8709d1829d84395f2242d48e95612d5042649ca3a514868a0aa615656d1114546d1f14508d4c4a195327643423698a3a12309d4cd1d2a62d688a720b52764348e8c31828f89d1fc4742742753b1852763fa3e23e23e55a861f5410a7192a885050d11f0fa20cb6a225448960cd112509d4e42a42868d96723e5a84caea8885595e2b454cb3232768e328c15264919023cc92a4c10fe0992864e49d09d46c2648d9122c21b4631566882ad3524c29c264a98c916a224a913a2ac2769c91943446c9d8648b70ec4446081a5112d4a708e9324e8ada4a0ee2d4ab3451f139282444ed1c609d1112563026884282b2cca7304558344a7146234618930c12742de28cc12941511025389c8c228a4e84994a224c1166548ab4cc1524ac60888a8a1566049c9451526894e1a24e90d2d413a264888b5156548b321a5d80bb5049d3022d44cc990712a4478b330427539142182988d12f414e4791b09c84aa29253244e42d51123276842c5089924a5a885885262598c310b14e688bd0992ec4e919126398e321c22442c25699a3658455a622744b42148e89d4cc2ccb50479829293150451426a40931236608a947c868ae864a62524bd0b511223e16a8585390a968859821324d48e95214a2f4448c11523084493a688988652a2524bb1c62a27692a0722362a28885396a5e435a224c4394cc29cad23211b15c2040fa4c8c3594a88a529cc111b0c111d3444c8bb166998c208d344378bb1fc2a4688c1224868609391195145590d2f44985bca0885344196999524e85e82f53f2565484ad4d11924a5e8b323a6085a853952ae898846d114e45e888a4a2ba8e9a220e86a3e13129c48d1f13321aa0899a3a648c982ac4eaba166a2854982a48888ab272534a29192623052b05991a2724c88d99213257819cb311e5585398268a1638c08944454d2b0a5284a49412d48693b2663448c9250a5274ed1e559))))
(br 131
(br 144
(k 10 25 0x9d2641c4c31662540da1bca909d1e44a84c90209d264b896526a309414f411659c1957d2749e93528259413a1949911e46c4089a13a2ac5709588b2365049911e30a6654420c9d2641864e80e0442741b0992661282f0a493a32c38872132218264619520de4b8731341524e49934a2b84e88307932c6112a9483f9221ac3a89c99114312a1c51f15949425c4d8fe16e4c84e8992529e84e52909509d17a38a3e1329296a11f2f42f4c315e2cd330812941c4b48ea16e549421222222464a89d2823485594a11d2dc529420ae0734a44f12947c2a51b1562749904f08332c3a87d1560e24e83890e0b722c438ee26c2544cd1b08d8ca4aca79414941c49289b16e4e85494f2869484e9562521868d94524a47ca094f20c4fc9984a8e225c419252fe48c5f09712913a8f92511f2862f89b106af9421331521e4a128226447c50a524897a22212a0963c8948ae5e85092221c4aca521a3f84195e5d80452a48fa7a554ae97d4444f44e91129632c5291f20434834922594a082a6bf8be0ab4cc1bc710554772a699846d5530cb48a113628e26cb54a451c579232ec20cbf8971364d4b686747c25251c7117647c9e88f0bb19c792a4bd09ea2232c9912a4489308f0a9a6619f4cc5fcafa8ea58978a9a8e6584f49aaa6474ac8a9acac58998a52825648eaa20ac89797a5043a8be1961fa6614b3265453f51c378458fe33e47845b1e0febf892abebe89e95f4ac11e9185e9352fea39590a94751b274a2839839a560951fc3e8752042551b09726a5e8ac8a517a0832644e4bd22c5657b1534ac9a82f53546c9d0c30971165e89311b26413d412222a61f473025aa657c9d2251f11b0a3a365e94116903f236a38beb061864d44c9515644d51d12b50488a7e13a46d451410770832dd4734e48c7314709ea7e8d85eaf222ca08a291b4ac91b1e092a7e8d9632225049189d5fc0be4ac9d296af82794528252c998a3a46a780ae5089594a4d48ea361cc459411fcbb3046bc22c55a9e50488849afa0c1897294ac93a5045e91111e9785ea7e27e8d848c65d9309d51d2b1932ac15e4ba360990ea1449a92e4b45ab4a0e64982ac57d2b30c1d48915e1065991b16a5484ac8d93a1111c4b512620d394a42963053f11e57c578b71fc1fc4985596e1e459430d4116a5644351115f304644bd1c44a42dc891861324a52d0a31824e85e96a4a81e41ec99274398ab09d4cc132aca3623652d394951f3441a230c5a8a50b52751f15e11f274c111f24c2745a855a3e9e8256c989d2d40e64cb022bc498974a4e915302ad5952c22ca91821763d8aea6a444b1a3e2a62ad1b24604c8d69332f42649313320452b225645658d21a474a928214a27e25a4cafe174156bf94317f46cb2a3a1569484c8ea19152c5fd392f4d10459292868e8ac9390ce50cbd0930ea4cca928450ca992b444710a994a2d421c16a4091e304a911d08b4a4990a909a132948f209a2a49112918244830c2d44749921c3c8ac94a0994a4bd07947ca92823884e49994a0ab274969321529481e44b4742ac17c971221124e44cc792bc264a52f414a8e9292c2a89a22722864d44588111f4cc6d0ba5048e8439222646093d4456d0971222ec5145284cc13c218ca1dc2b8512f43c9024a4318bb13624c4bcab2222524f4a291d28e2aca993f04991125d2f2642d55f2a42047f03b8870fe4c8459532942a49308b2ecc132cc5)
(k 10 20 0x16a1660992164e8274519691d452a6a2d24f4d395f4ad41087146549822468684985050d14b4e51f2a207d0512d49c9294349289942c42c2554b29e4bca192b24a4785492f0d66299221a48c558c52562ec8f96127e5153115b21a18a11e3588f9561fd4b0ab1662d45d052cab564cc8c925411f0af2ac6b52c4a93a23a48c5a90e2560af2be2ac1d8d622c2ac7710d2cd4b04987f23cb092a11e2bc9a8950c12644393a8588596725e246a1a5206b4a409e4c93a0a5a3ea1ade0ab52d511291fc2b61787f15e52c60926519a209aa524489d1162b250413a9f8ad94f16e8f88b15627e3f98b2469484e8ea8689a95216e434958c924c274948ab26a5bca4a8e1824a4578c34749e9d212a2b2648478968b395294898aba0af324a0a6a918a48b517ab78a9a5e08f5245986f13a26a9687f2726093f04486914624c52a6a2049c9511924c51f0c90a29828fa561262de2c22744e56f42c8f8bb2f49f92b0bd2cc5654515621694a4a06b3046195b11647c4082d4892ac156a295d4bcc6a9212e2ac5ad391126097a2a53513547c10e9aaa21b92a2aca5a27e4bd412742464996b4c44d44e523262628929474ac13a4e56f246948578578a597a2cc17a579569284aa5a12a959290b791e43a1668854c8928a24c9889d25242ce91531d210e18a9e85aa5e0932044798216a5689e992182518e92a4135272ad92547c478c928a1fc578750933045650b0bea5e628628aca9a18646a526884fc97a522ac609451761128f96688a6626611d3044488114213a1869490b0fe182a490e1121334a53f2d64944755d0c15247909d28aa597a28c4a88e8918b391f11e54c951614f451a525a82d52912a2524787f15e95844811e5ea164ac24a8ea7e26a8f9820a30de9491f14a1ac8e87f0bd42cb54c40390ada5217c81246294a90a94c47926a1ac1346090e52cc521a2920b711f25c4c4b542cac84f50b4e4bd0bd0bd2d529042d392625a87518686859cbd1224b4c509984cd3f136438af3143154b04d8f232c478834f425d1f1465244a9526484e49890d1064b4929490c548c314895649a84b93916f27454a5204e8e24d43f94651d1f0ab42c06b0fe4b56f03b2bd0b16f2164fd5b16f1390f26297f51c5448593a25a4e498a3e28d4b12323a17513a16a3fade15e4b84495251529089192089244224b51529489d23aa8813a94ace3a82a65796a3246089885495e23c2ad511511d48f89892d4a4b742c953451b))
(br 134
(k 10 24 0x9b814b3250b1524647189d2dc5d82466896e2465496a21d5705d28215b57c559464d456a3e193064abea08a952c2dca98a58c92cd292464649e8e34bc25416a4ecbfa165bca589ea7e4dc97992658324618ad12929d5b094ab64fd232565443242748d15306150430c5b89f0f622c55a5211a325232d42dc7547c548448549864a447cc9246505353a424652c979922a49591923e4e4c50cb09483a89332c791224b4c92724645b8429a210b2d4345390f22448c8cb1ac8882d4344b70b53245e8bab024494f068a769c8751290791221266584796a6485aa2225216a889a26285485aa22768948ed2744a4649392629e852d4f09d2dce34bc56c9a93b0834e49e94b0106449a24ec4591a2b4488b791112f4b4488930894e4549920b72246b4a43a89c93a16a7683a9c6518216a49922b4a893106f0ad0b53254d0a79922f52f4a46596b2ba1527692a938938ed12b48c053a5654a4647c1c55315308f15711e26ca948c8f98a14e3b4a30b51ed1104a8892a44e42451147cb723209496e2955718a25227a16a15262a5291a225440a354c54ca50f214654a2252c9d84dd111222752947c0a7444bf93747ca59292a64753934444414e5498a3b48c99616a23e8889313a1d44091d0972a4594a50b54f4e90891234bc3f8bb27232c8f97a90813f2d4ed11d2ac578cb17630c5b82ecb523e528690ea908ad29a2349a822427e439da07121c448a68a23b44487121c5b89e9375445fd0b29c1127695614a27e17c9090e2dc559765485485d95b2ce4393d25e1fc1fd0b0cc53449cab47c1e45d8890ee2083c8630ed4bc6b0a710e0da09b21c893b43b4a51565196a13912e5145d92121ca6833082023d1913f2a251490871144a71693b4872a4214439560690b091e26e9884c54d2462049f0714fca921c654c189b0d223455a5e1ec358492d42a42ac4088d2d44293d1864498a8886187690e1e4bd0b09391126549d97129c27c2a54d32c51146246409452d4475390514b4a71595753103a8971712049d94e22461021c5196916e255310fa5487f112b284f852c9192f32c4b47529c5ac2d653891b2a5a853aba9e85b8de1023e88956c2541757f04784aade27d310731acb505d0632b55d14b4e50b06d18a2d4c314d122564308951961b41534c41c5592c224426d2f12a4796a1392f47b0a72a4569da0245453149f96f272538369da8c8b084894d4e44e58116a1221b451ae28f84bca913e13e29a15228cb51672fa534318f22945b94e16e3a85a9129e84e456c2d4a959c5290e47c5153d0d662854a1688992069276529350ad8a9a5e5349d96a5fc21454986448548ea1860d24e44084695211a619461ac2721846b29427a5b8ba22211d2353d1563c94e2e2488af1110b50b50b52243e8c603c96a539695353d13d4ec3a99216a2dcbd06b042842a6e2d2888f24ecb50b52a42952d14b079276aca720af1e4528660f21d44105e8f22784289ca962ea1611e096ab63591f4bca885a8911525443a84b10201fa7220c488f6648244af2f412c648e23c89a90a06b4f5110792762e8ac92f24614a8ea426289192f0ab1123d87506b5c41ac5647915123e388545594842e97a23a5188512f4d49d3440c922427c246649a29e95113d15927ca512a5a8a90b52b4204af0ea0d116a1522225a89a9a2448c947cc30c909f2945589715e8589d3a51b)
(br 150
(k 9 27 0x12b0fe5bc4f9962b44acb72364e454c224952cc2525989513923c8d8d62529a8494949662a54b324438534a48750c94f48e8e62745c4324a0ae22958f2762749b837aae132a692a1373255f02559f27d3123e958a68c923aa58a9828a4cace55d2b21c26454d2b046cc9254225590c952c5c4afa7a27d492a421c07552c8d96110e53549254ac93723e9a84389f0b34f454a7260815f21c98a562725498252c6498a24a156b093726232a8d97d11b4a416e4c88f91a085264c91534a42655f09489493a4c84798a11e5a84c9295342944c94915629236855ab65b88f8a9b1e1dd1b52c57cb897d0a508f24c5b95b0a746d4b30449424aaf9574f4a6846a522beac853a36b38d609d06b1242c8891525286911a1522fe538c507f27cb79320a73043491d2d4948ab0991825990e1524a43d8a513e2fe5bc528a6892992288b7a76152214991122de948a581d97b13e8da3e23a2469485295255c55c9924a3296e15227a27aa494123a4c85d3044e829c3596e2a44989d2ac1322922d448951534b723a2a49495e4a9a213512b29c9f1562ec122628294c12649c8bb2a4514b34650b1d228c97921)
(br 136
(br 141
(k 10 23 0x9f132448102908ea1f44fd5b13f15c0d22e87d13d1b49794a0fa27c630a50da1f42ba6a5389ea1609927c7717604c84c8fa27c7902b8ea6a5210998c20fa9e87521ca7090a7e10a27a4847d21c3b8a10908f28f9760a9a3ead83ea7a51828ca70bb07910223ca721c28c9f10a30c892a41849093d1862dc518ae811e43a924842accb23e27e0bca32a4890891ac17c0b64384f48704d2353114654854a4227e27e438a328e27a9789b93f2852307923a4394d25247c21d3d11a2dca91b452823c51146574908b710211a26c7922427c2a52111a4884f890a7a47c9594d304a706f14e0da1f44fca882b8be4283ea92484124990ce43853a3e5d8378bb42cb50528ab47444859c994f44e4a112208f0dab38a51564d44cd210872044a53d0852245345651d32a1d45345a861266b3844a7a6087d05389096a8e88d0fa29a9f80ecb52ea2b65388d0fa9e8ab2649f0ab0ab0a52653d16d1234bcc31455f41322ad2107d5a42d885474a6854ca725614e4cc9926e2ac908c14cc40aae03e4c4b50e609aa9a3687d29d9f13516a858ac85aa7ab793e0a227c4c8c363c0ae0d8a697d2ec27ac396b0fa30c850573041f4990b520499a7e0fa0fa5a85aa3a16a9088eada244136538c31b52f21ca911d1933046b3141820a708127cb5132548751e49a8234a928c25cc50d65685389111a214448a52720b24c8528156a28e22444f8c191e0da5386721c484992a41425381e4a10da5c44093d2724f81c44d88f05719c4f90e5484bc59d3d1232a4909364c89887906d5644382256f1592ce3c9212a4ab2d41216a4508da0da559390824741b4b38a126411e52aa25181b45085f099224b5242242488a92bc2ac02d5bcae99324e26e4d96a242be875264cb052a4227e25c1b4792645493d2ec1325a95128a21454891146569da05396d28a15236a3e618770c32b49e9290ea1fc14e4dc7f2464f90b15e74847d3d18218216a8f82d53d314518894fc21c9ea6a1491f44fca328e4ac27a4c9331314a495a5e2ce4bd350be9326284fc4fc5f33e2a24fa9a2a2b795b08f5f42d416a47899314315454f42d55d0a713d4fc29d67053b3e4f8974cc2deb393f0b38da1c44c93f3149788d4a410ca321c21c21c25ca32fe17c5144d53f4bc4bcaf29c75026cc187d08d20d3f13e5392f0794ad1f0a742ca93242ac2248d0c22bca28991da156618538af08f9863c8579333145b8428a50e6534558428ba18a2ce2e8bb8b710a5383c9429c8448ab574b50790538f24c85a8c087513e294508b529c5d15b0a7554508b519542d5d0b55c4c105a86b27e5384c98a3b42d4ab252a2a7a08d14d2d45094e145304558ea3b4a90b5023d392d45b89713228a4294e28a1563c8332a416e538ea14e0994f4a92ae2d42d45d31427a0f217456d5d55c4f53316a53851c6b5c429d1f3042725a85d2fa948ed4bc2dc1525b8c9224a285b8a2897234a708d16e01791227c9f87f2dc224491428f96a14e11a448a4a9a2a44ba5214e264449823b4a311f0a52ba538aea162acc0864ad2192a2842986748ae937052a3a13e5a84d23e1f5472da14e2d429cc103694e448ab4f4304558538ea2bd33091a7a9482658311226c618af13e132ca84c8752a49486d16a2d25598a0da2a4ed484d1)
(k 10 20 0x4485247b1822ad4308d08947cd10b31824a5750b31ac32cada461d42d40cea99322bc508d13b4718182ae92556c6884d8cb3b454c76a5227e0ea76935166b5a5e0224d1132544a296b42ca915e1e4428c9044a165a85aa527485788f9321929b89930c514c51562ec95897a4e1a28590a1450a9a7a2a6a2a162ac8517650842cc91c62ec558c523e52847cb3126123252ad9921266592b17631405b24cd126a4ac718c549c11e57a1613d42c68891ace28c618b31924fc9790e54848c5488fa5e1664d52725642cc9059a464386290b146b39220549466488705498a9792b216a889788f08b314ad0af0d10d12be1fc870a910a4f8578d613e59a1608f48c2ac4f95e57d3d14347c14e4dc55a3e23c57c7f13e518c58a92d627c1324598347c68a7e13d13d2ac8f1660d11569e95e0a71e44393e19f23caeace47c9fa5615347c47ca727e4a52f044a5e9396a09494d5bc938a695227e9e9512565a84fcb55743254513f2b4408548a711e4a4c3053952658af3a429c91827e4c95f47c54c9fad64084fc2d86b47d37040a7e65856c9785f0fe57cd127e4d41165396632c571762ce15f21c811672929b8a99374f50b02a49f054c5f0cb27cb5abe69c8142c9fa5604fa562de054aae14d9f1355bc9f21c2d418c8e90e1f4d142c57c6b1464bc8f12f11e938439c660a6603aaba5151f0548b32464dc732ec29ccb26626e32d2f1370408ea8fa5624a07d28a2051f11e5455d2fa4742ec3ea669389b85488b24c54d1f1765289785391e7181863daf6182658bb0a72a454d1f11d23e30d6d065a7a99825d1d152978538a90fa26e8ea56182504474a949c488a98b492323e9997908f952618aa8fa3698a16616e918304578a948c45860aa62ca4a49e8ab4acc50fe2561369e95d23a5386092b4cc54c1cc54cab57450c388fa156998a198a25295a3e6889f969141094a565153f0f62242a56912e6284aca948c2ecaf12332c599da1524aca89332522bc658948ea7489189ca7e26e2be398ab2ec5ec152bd89b4f4ae89b9564ac4945b87b2ec2047147c15f47cac8a954c9984ac5793327e9e89e93628e4ad5d1769194e0a917632d231822ac4c98a0272509933153748c51c5d94e4cd1d1231522ec5756123e50c32d4512b2aced2d521))
(k 10 23 0x1164db3697aba5a4a28b724a9384bd273049595d2a211a988b493a2a4544a512e2248f18a15d2544c452822cb552c52c9716692894952648192a8a4a4285a8bd284166928a128a0b50af11627ca2a6292894ac224aab99223aa094d26413a514a094d5642d49524a568324a994529aa48b58649612d65348f4c453c24a584a6a9ea4a6a0d129a92898ab24f55f16126a2751d12b27a14d4ad5f26a52d410192b4a92928b49313449a89ba82b79821692a623cc12c2182b5832a6095358415360c9a982ab843a4a166568c956457a32097304af8d111e2566583a95611257c9596f1525a8af3a44aca28bd156132b08cb1611a24c4488990a098252a4a18254854a3a28a2a22f260a9a2a216613268aa6928a6952145255710c147449409d124c11222d45595350498a9226e14f55d412629aa961494944c4305250c11d4951254d44944f0ba648b084d44d45d561266a49822c291895a9a5754128a0ea5482d4cb4c430429260935584988ab3440b513555cc12baa09311351512a45a9252626896e9e84a83249532c2a41ac9e9a219205d2d4d15d4b74a41b44d4a92ba51412b2749311d13a1226893e60846a620ea3045489d29451497196182648615351352dcad09f11e1825345296e3254909d2bc5349496a74a4e15d1452ba52c9ea925489494506d52c3589132423e5492a0ea29a529311521bc9e86b29614e474950fa4cc07559d3513221ca691d0ae94d2a51908caba51464ab226627c3fa7aa498215123a4f52914a21cb504a84aa6ab386085d94526625c25c5bd4b10e4785a8c110e4face98864a3a1312d575171023c7d63cc12629e83c83f932224649420c94c4a909ea4a2de99a5226613e5445495d5bd192f40a290a20427d5d12e52c438c929c9293311e2ac57a6a748b894d1511829a89aab22b25251d266067152275511232d413a9a89a97a27cc113d4743244c96723aae84d55124a2755903da4aba92a17402a53d304aea3a29abe975524b388e8b5564224c91e41328f82ad5d0a752c7904f8f2b38b38b71595bc23a6093e2ac5797505eaea11aa691d2d4950b393e1825657f15e49d3d053a9a47429d3d11254a620810954744e9252622249f11e2344c8c9156748ba835a960b75bc23d270f62a659c2dcab06b31e478b995ea596a2464e84489d2a474a5268a3685893a7e0b714116e12226423c9d4944bd430b74fd272f451811e53a464dca192526624e9592f3052109981dd1f3444594f1254d4a4846cb713258432446cd119c12e928fa14549cb312654c4952b4f48c8af94f23626234428e8d868a4ea49531254ac94a7a3c81f46097a31254c949a2252958af97f52c8c9351744c42942a481304538ab15e2525a84f8b546c344c93a41bc2d43454b53c5bdaf13e57c24aaf91d2529e97f21c16a0794acc94cc4cce92622666095d11f19324a9b87d11a13a46d6f13710e5fc4693d474b09292566889a8e95c44ac4e96f14f2b4a39450fe2bcab93d098b1a2b44393d6bcc797f54d5942cb392f14648539))))))))
(br 132
(br 93
(br 118
(k 8 23 0x2849092d266254652be444a9a622ac5189b12e2cca39320952649c8cb1668588895236c2225991a11716628499222678c3011a3617c8a96e19613f4851b28e42c6d92212615214648a3630c28ccb216097244950a68f25248c8a1264ad09119625ca688d8d614b2665d51b0b30e60ad49c7b16e4892a0fe1ec4c4358b3142a59320a1a36509415641fc5aa7a36c5497a1272b426652c9d13709990b4dca0ad68a94327a4fc4cd3124226e9390d32c5b842cab44415ea68509322662669a91125c05f4d53f24e244445213262ca25c65ad227ebb93720c10aa184192a19c5349a91125c5e9174c427a8b99d21a5542a648a6a28a2d499a9a29a2653f09990a27e4194525c5113129a25c430ab0c651818c8594d4dc5353f296262519591174cd1546cb1)
(br 106
(br 109
(k 8 17 0x123124a188d0b714148c8588d2545049d0b5a6641ca688397a42d350d68fe47d390610a72f5310a0aea534b68554a40951914145c2dd2912342c9d07218c3f82751721648d5d0ab53427e8b9232341062793f23e2ac3187f21625c4cca195e5e848cb7286909221551232529a93323e2aa90844afa4949d29a3882449d2ba5347912324a26604e10490a462f519046a664955f20e24631e47c5f2622ba8b891ace2828392550c1fd290999392cc9892316b13a4885797a15511a538fe8593213a252a18a1a6a0915b4ae85195d26aa688383fa865e8519329184fd2957c4a4afa6628603f8ee9a8a359c16c711432c620d5f3268b8a689709fa4645c558bd1f449a322864d4998a691213a948a192e4c4286919312fa2e850c7f1321cc4e88316625cbd42cb1)
(br 133
(k 9 20 0x13a5342555904f21c539311220650515a49692a33c1435c45ed4d19e878a2a6eaca6a0af13ca98bda661dc05149c952bea4a9614d134468ad11121c60aea12360c790c113125a589a92a20be9187b2fc4b4588872665bc5bd1b54cbb92312e1dc3d848a9e0a9524568be10e37a6a0571224a9530ee62d0f2be2522e8cf0c11225f8918f2b38a489a8c113143c26694a9e14d2a4af2543049997e1e48b0a191f030926235592545d51126252c0dc464949255bc9385f19e06ebd8490955a42a4651251435fc4aa1e588a78a78922fa8f84b54343c5ec87a2243859c5f8ac99e48c579110cb53d3313349c4cc28a8aa485894f13343c5346792956429a60889162b389483e88d514bf4d4b304d0c22a2304b88652ba449290b311205130492989028982b89290d25844692a12aa884a84e8a225cbe88d245670ba9292ba919320b6548255671492ce488f211a26223468d9148c4954710e2e2be8b71492662bc21cc14d41235a49a9292624a832851644be8ba2a4246a98a905d24412a48a923ca9607313120c938b326624ab3ad617d28a464372664dca185353706752ca793319650da30af2ea28a46286b889294957c24ab388da4620cbd8b351c9488f85d05d49c948948a2afa2ea5343d0771e428a4607a8c8ae9251235d493a8e2ea28abe8a2ad6c7aa632226eb48998ca266878a4828a464cd6707d1128ca6a5897a0de46c29632c6f21ca18951611221122666092a1893045d0b326620c875ac1742bc4e8771362b43c8de2d61bc3b94331e4897e09b2cc4e863059a5a274a91450bd112ca8770de0ee2743199e4a45d1890832f4b894d0c62a459982588a18a18e620c514b319f4cc15c9984aac62cc6786097eb39914d517)
(br 145
(k 10 25 0x9128c47cc117e1465687911a1464d8308bf43460c24e5191904326d1714d51c29a41d0d4a447c51cae943292a6a7e083ace8b90f4d426c1f50710a2da4888912e19c2444e9250ce25d3533cb113512d4a449d0d0cf51d210af03ab0618d272f62f68f83c91a28e534b70b105f49c5b94b4a44dc9394b2c4b38791121a4a7898a1ead93323e2642bc5f91f09c2248d0468b15b507094a4e3da2e21a058a1a4dca2a522881d10a1328f9331475ed3f1691691ec1fc8915b144574650891e44681f5612641d487aca0ea8fa861621242242886525a41d290b4b02998ada9a50446a6a15b1435749693545c5b93f28e26a9998213a13a163274b74a4595830c6252869170488a193a94894a1a58857aba2523c8a3893a1a4c85b98226a99a424a82550d1432649a84d49517e1328ba621a4b09110e21e416e5186f12623416e4aa9612a5f8cf13a14928c6313248810f45d5b1322dc9693f23e51c953044b46089d0f61e44890d34e083a5a434954a467860a2e908b20de24e4a8931272329888d1272320a30a72668c8825b4b49435044cc8d13624e4cc49ca323298898851a4e878a093151428e594a2a322ca9395d09a434bf92d0415d494894a869093215a8888b97b27e5242f62651f1464d85199e4845b4435634a4998ad90f24a50c4b54d09b4a45957b4d4a382fd170bf5342243289913a6785193350428d831360be32d2928e9389989d29a2669a8ad23e484a1865a1a51d192c42fa28c9096513a2423a88ba1e938589174d450c43d274b453499a8e13f4cc5783e97e8c91f304b314109b12504cadab092725232c1ac65a82489310a793a608a4a86136448b752c34a2346113a282ba8ba87b08918c0e81d5412eab093502756d03aa084ea6ab38a09754c40ba4d493a821ec56c630d24a4505756945ec56d352eac883d96513759c59d292965b83e9271e4912b207f1842493209a95e43c9993f14e318baa4e27e5b91f3049514302f93249d4726a12e5e44c83b9823f89392926a9f89aa9e17f49ccb91926ab28265194cc8785fc8393226c6099e9080c62fad25244854123e51c27eb497d2861a928e0feb189d2924d86327ea084d8ca4cd6d07f19e50c87921266cb8046a18fe2860ac9987f18cb59075ec23e4d83e8fe2925157b13a2a83981fc8393756c20ead8972d6594cf2425656909519441c41d5b6445ad410a485f2faad93321ea284c4a6ad294a6a28a4a4a092128e1544e899052524790af0249475fc5f4cf27e2d983079092d685f09110428e33d4914b4cccf8ea266878a1a429389991b28627ea38af14726c8fa325897a26228e4c499a5a4a428e968caa6258494b22322c1844851145234b0aea2ea574a293525a304611190c109a9695d21a4a45688d1490c111743d5b0b347c235294c4a30951291072649a8bd1855903a8ca2663128f83aa6251d2d1c428c4a41e899ace968ad17a2349105991a5d4ae95944441c2188d0a24442f8750330be1d4b392a2f4624a31e42642753f12653c4889514609d20c5b8770fe2444d8951262ca5544a8eaa3820c9d126245ad0bd322195291630baa9e9982552929e2dd474b417a5792d57416e52d4720e2fe8d93f43487a4209e46428e2cc9911945c9a93a22e4d4650795742744a87a244534489211323122a9310a9a62999474b46342252d4a42ba378a5a6246c0d89a8521845358313125a4c8ba94d20ea38a39310ea1755554d25a94a1a13643c5789d0f21123f821ebd93f20c9917d244bd2c4a9)
(k 10 19 0x24e56cac8b715241c41c87aa20afaa29392d2424dc49c570b345c33d074d41fc144b719e56437a520994fc5e95b1310ad1512c51110f4d443c6f45c13d3750c0e2b582449550caa91123226aa99410baa922fca098349c2a45f48895349cb394d08714d5ed350bf51c968c1a525982d6878b4a869a9612ea5349894909aa4ea99472525e8938a9a322a65e94d2862a51f1271635f4a39352224b52111f1514a4a085497a129444a08bd23e51d4305052d28ea188b17a286bd854aa2445210948b1182b492d0612cc52c5f99e0520c6bc871484468a90bf4453541c1e44fc870cf28c33c7324e2bc418a5916b58bf137196908a48a917a6b458a9a10e10e1522f4b15ac5f896a42ba84b45f8bd5ac32d67242d0857a863782fa939162e8468c49522b49392a19e32eb58839a73122d667ace2d65248cb3e0c152d4d0aface29687a862ce50d214d4146548448b12b51145d330ab24e2fc8f93f2724c451d4d04192214b17e48a6a4c44d4c10518ab22422529048a1a288c12c5171174844844c89710a22e2dc4385ba6a6094d09d2343c84895a22451ca98892622a6a88a9a6a869161914d44e89a8a89471462d68bb228688687a4cc4d44ea420c14444446083d8562795a9f860a1e14860a9a9a8948bca6a575210b71294d43054d17c43cae9121220f50d11706313a9a851c91434510832656911121a21a908f22a245c88935234950fe43d0d23e4a44691126612241b3e43ca293311a2da43a0e28c2ea468588a34cc51d0d23e0774d50f1224495d08c89114623428c79224224952b49080de438952b4ae8910ad59c47cb1041c9151d0d10d43c908be15e4d437850c9aa422253f21e4e85888b8a3a4228e4cd35274ae87f146609520b122448899aa64c447c11258899a420913055311f58c5305898239839a9611a1ec9505b53f0fc5596b04e27ea98b195347c4fcaf14317422c6f20d471470b4a0e3052107f22451d4d2dc0fa5888c82784e50ca9a7e0e6b786f1210b1514465332a65783d84f1a456c5bd333044cc890c111210e83890a66548ac8988895450f4d450c2a49b88711a49d6b12a266be899a6a0e6a58145514842425a5434a5172f51b))))
(br 96
(br 113
(k 7 15 0x152438594ad94750cc31322465489716c286b894b48420ca31220a921c5088308757c7f1328f8588c608a95250d1f11f30c50cb14cc4f4266889452a44cd4311f4fc50c56a46286908438b14b51709513a05114d1749513a10a4ca3e5b84394f4d4534a184b4395a414c91123065122bf82e8ea2742cd432641d4a303f93d2542152105d28c4e96e0ba2747b0912b527)
(br 141
(k 10 18 0x1621c4122588c61ec8588745c2de449170a142c889320a71d43e84eae20710652c4458ee15b2c49115e28428c5689d30c53a2e9a89383a83a84e90e288c317e9a8b485210e328b5828a86444244144b68975a4cc9a54d4534274b891729a9a84d1942d29a89a93a09aa1a420830279068b87116e4856913525c654870f4b103a8318ba8889d28450c3e85653d05d50c8889ea4e8b9324a8be8a3a425741453d29a28c144950a31d40cad28acaaa5f43a83ea32b282751709d28aa381309fa8e4f5211171125f44ea1e28c5f41dd331191fcae83f94627e878ae9334844642fc9d5b5232c45b4cc8871460ca4a84390629c3993a2bccc87f14609e3e84e97130c3283e83093a28cb11d428c438d29a8224508990523e81d48b1121f43d0751421f49544426a3a95a54816227a908de5480a23990628458d2713923e4f553058a7a4fc9c8a2ada49ca913d1626193316517f1fc484af23e49c9c8be8a2a429f94d465470a38a3a6e54c8f8b796e43c9f9855a413751c93ad22ddb9159464254a150c59ca18a193f24e58883a9621c2bd2107f14351c9383f8660fc51c5d01188351caf14325443afe28628657ab615e99852454ab64850f48c4f4144b114b5bc51c5753d2de49c4f5171222d2a595e1425bd6709994359ca597d09d4f44f4b743c2fe918b28ba0bac490e2ba2e258a3e858b783292a2844e89b890ad256c2ba4a8a11fc274589222922848c8b39171bc4ea660fe2449089563c750a71312321443f8955bc0d09d14e13858826ea3a422c499ade548a695b07f24224414931232158159332425a4c306c5210aca104f0b72743f89112e0d250afa04a27a4cd212a4284ad4fc2b20feb394b56c1fd330871bc85a8a0ca116194751375744b85896928ea28ad1492442923a8911674cc3d09707abe853a321125495e17754cb282a54904354c5a53d59c42d230b39532e65ad331532caa2899a4658899a9a1195245a53d15aac854d3d15941d3f085acea189e8a112a0f691a962a6634a189d4850f4d4bd)
(k 10 22 0x2f628632d1729633c909472de4f413250c952da4653312149c22e44465a6624ea183e8588ea0ea5688c9324d5232a44cc17437a2e2dca594726a5e854826450a7a50c4897a1234d48b84197a0bcaf85e95e2be2f92a2fc4d51142c2c44a859c750548ea1662468b92a58a5a28e9e84c84ca160992c4a91163e84c858a162e858a4212a21c1f40ee4aa2e2a4b105d0741864a8a90b41d4cf4d42964cc8b9314d4154578918c6a18991592420ce25cb146426a4381ec879662bca092a10e5383d9420992c4cf17d4f50b1472425497a1215c42fd4d26a0874d450c3a92717448d210832a4508a71461ec2c4c311705d48ca390b264950549212b24c8cb22c06f2c5172424d4a087b19e21c7d08324630c3186b16b0ac4c84a9961bc42c9a90e1ec3e88593312148ca713322c1ec2553d0fa22c37889242508224379622845388b2a4bd4dc6509511922249caf93f24614d48c4fca328ea7a6612d2a42852317a57c4b51947c1fcb6899a324d4c30a32924d49096e05ea3e2bd7b11f30cc39832ce45c9396f27aa18b39432be12a93893a966582e8588a4952998a112622c57ca796f0cb1fca192a17a0ce2d65e89332650c50c371964a84a8feb485885896633c9116f23e2a46787f21d0b1171122a4308a693d2168888b8a6a8607f26626696a9a4f4be8a324232c8895211f00c338cb174b108b91104d524b110e142504589112542ba91a423a815e3a917222858cf28e9a81d48b8c34d44cc2e8cb2648b08ba661624cd4319624632d2716e4d42dd470b115330664ca18b122ac489e8b14cc4382bc956f44cc588a228e4d449d495bd0b2f5370b102089e4c9172c45093512224ca085122204c8c6588910f642cb31163e822d1717432c42c7f048a2e4b54310b2cc0ca58965142444a91231674b53525429ca18125172c4254a90911465989a2862ce9a8b3a165241fd3f13f0fa2c4a909522c42c549474f42a44d02c4a948c8fa420952c451c8c93242cb31d44d44d42c519152999470a70fa2a45b875122255230419621f448848d4126a51c950a21329e843a328583f90b0aa0ba9e92122a5097aa28e615d45c17e17e4589305f21c6587d08329c0fd0f2a55908791924e41c1c525107484458cf4d450c518951075051713322e20e5492368412143c9386595241c92a6a2de8b96165450c21ca908b152838952c2c482d6679965044cd2121658492afa04aa1647d4324a58571050c33d0745c92a6a12a45c8b0d39892fe9a91915258521594750126939075045484986f45c2668c90f2b647ca18909529185054928a859325984d49509aa662e226a3a893a2e21c9550c17d0b028d352464dca991907750d172166589188fa8618322ab5a2e1173329aa0e246a9899a8e2868595204d46120c4d47748c1065644f5652a42a53550c4b8b714320e286418b725421e2a42551750d0b13c26e25c41a6a10b4d56949426a9391f07542c28a4854326a918928a2a46b883a83f21643ccb10f19642d1708ba6a8396658813f41c9ba668b8a48a9282485432724549291f1350418aa4d4a59214cd2702c51728e504198b590e998a3a3e1ad1915b19e1254fc25ccf2d64e432cb14642c527067ac24e46f0838aa8794313f16213c4850f2a48fa460c4ac29e92512a4e410e3984595328a418a7966b582791f51c14952c9548c0ba10e3a8a1925194830d210e24a418ce25cb142c12a3b9532960f61993d11610cb72f49d)))
(br 90
(k 10 24 0x4b9220e2262918ac9230a224683a2e4a88b10d2cc0a6225310ce1664882cd312b45b9521172b4598b742c1bc2743ea4227e24421d2111a2ac41c5108d2dca90cb24a45c23471091a2e17e469223b83882362ea9191a44a2e4844892525405a4388d02548719e9195a59883a1a9484a83d95a2dca108b84596e23529292594318a11742ac0e25582b4691332a223643c4933a4f48d2544f5211270d245a2e2a611a2496627e23421c511372162524684528a0430be438a346c234388a22b83b8e229c4a88921c9e82b238a9a41c468a21f4731491bc1341447315a0854f4568a315c1cc8d30c116a485188d08d4f4570e65b8c19152ac20e48c69484a90ad1212dc6794208b30c859531741345242344a8e60e65997e17e248cf16e484559228884a8be84aa468b8a196e4fc21cb308b13d05fa9a4f53309548d1715a2cd1121aa08db1531234849984583d93f0fe4a9070828d8db051242092838412722846d8a6820a462469c8a0a162846d96e44822e509072423d8f212941c2dd1b2a429a1ac9192910e50432839a420f29c89d224cb09399607332c4c4b707348c99a42196438658f211b28e42c630e64cc29e6589d09f8928d8732429184b83f8f61cc2f8ba4a84e8ab1432dd071b64897a1075ac6780e24a8cf0e444ab208d27a1749515a8882244f444a222849518c49c6f0b72661274a48b2b244446c9d4841291754d33a5ec9682ca422b411a389276342f89091291812a4493d0de4d84a91b49c22c5192905191f28244a465ba1a0ba32c8da16032809a1224da3658439a46b28a20ae2fa9a2b2969071232b49090d02dd3f057444ad06588724291851a0e8682dc95235290b70de0be26d114f4a90390de15a09d29085a824e85490b32c13a2084d94924227431a8a122468489212a52310b0891cc5253d2422b51114124e8696612314448c49c48cb728e989590e64a849c6f16e9e849c6b0fe2741ac7317448c2e94221a2861fca1139196a095909192a12aa08a23c88690e29621c2108728228245893966208108a189d05f2dc89166252659330510421122080a2852109d1294843c89196621c912f46d932026c4896ea6a1a21e09b24e9f91f1274f498a1a4a51b09d50c21a4a52341c2443e88d4441bc13a658c3434a48a8a22c284349b1222744c49494916e8d848d1b28c234c3123146a190b051a4621a4d9964fd71117067a0e918b6a364452124a2be2465b8a680feaca8e47c9490f46c9990b19550c6591122422515043446c9912341c8710a2223f8ab22426c5d45c214909290ba32c434b701271fc8796ea689910e86887a3650d2312311b2464289945c2dc434c341c5112d2da4f40ee46cada461ccb588720e868839562f84348890a1c49725427a16e9b891a3617e839451340e83f83ca1e1bc5f85711b1dc8d09193324e319071f451ca184cc50d235344c8e64f409ea924493320e17c7344411a39a5216e50c50d0721e147134388a18fa4f51b15d3f0428fa51c6503d2ac23421e91891b265454d27a1963784688aa7a1f487a228b8b288891b27abe96d26290829a28d4322a3986512332c48d0714d4a455a5a13751c4544cab228c9484fcbd9271634c54d0b39732f2a697f17e43c909312b68d896a0e91a1a5488384d833839136838970948b6a1a8387305424a3f9270ee8da4624a138919251bc51c838a62422581e4991742363181ac990ca3f8449521dc1fc9513a2b221e48c8922a4942190726c45c8792724a4cc91ad66597a36cb1)
(br 101
(k 9 21 0x4d90eba936308510822dc5984892e15429645c912b41224d86516e15418cad174252448b306321c288fa1d42b42e8d201e95a464909222dc538d612129c124439369e890939011d2149cb38438aa42c4d5190892dc9110f5641753d2741270c64895a274539192163c8124890910490a44d444a820495a47f4fc16112444a7e534510a716e15425d0b0731fc4f07712e2dc1244e912878244290ae1cc125411a448c2e8ca049244a184b143564792541945ac42d2316ea091906f09190b21c87ace3c89187924e1fc5b92a35228637849c512dd3d1292822824cd235640a1a3299b1a0de9e82fac6ac2105290cf06528a94842286a0850c89123584989195c521052c794a44a4b323226c20c9d16e4893224616148c515072ea9088922a22ea88919214c448898a9a2429e90b26a5488383e8ba106918548918fe4483d0aa1122481f47f1171bc1fd1b246434910630a65683e850c492447706511b21a2892a0632244c91921620e6784886a43842c9182ea4e0529a90705f2a4830d604e4a93a08593a434399221f44188909627e12318c4f25425559039264379660de4541cc249121672247f13f41c9189f94d22e49ccf07f26a85856d2309d33c8388911b1bc2b9730e64350f26cb1)
(k 10 23 0x2421231062353f24459cac88327a4842749543c0fc9094e24e3788b831a923f89708fa4243ca892717510443c8fb160828b93502892162d3f13f0fe12a318c315c4d49e92120ca115e0399362a607543232232b28ad93a91891a5236c594ba89d0b35145bd711b64a50b1531311668593749c10e07950c5091a2524d83c9524652307926285885a7a1452529193347c2869489892354cdb10f49d3921a08ca4204e588a151c42d4d089121175291222423d84ea2e21614493a620912628b89723224e50c50c8923e286c78832a6a38a91bc162448722ea28e2494512218f514618fe07f5c4b3831a9a858a2856c9b02185d2c44d1495654315b5b45492143c46487a66026a32285470d620c9397324a4dca1a7e15e45c9f9314a52346c99050cab47c43c4542aca18a62cd3345c50d2706314764c3387b25229a9a8b312926ea19392d68590d0b11522d24cc9390d26e4e40c2245291422c41d0d623247d6b1252312316f0892de508aca461428a84b83a2463d8a58d63c88793f2525449a8570f652c871431860352a44888921c55a6209111a1fc4913615c1d8ab14310e21e2789fa660894d4a390d246378a49450771d47f25c076494a28fe5a44881bac64cd1510d47cb103f89989a827a7e1fc631590ce5443325cb1055912488991311e42447b2551b2b426a948ab2f626a9090f061286242495470484a0ab21fc2994750c4b094a42524a291713a154b58ba12a12566c29ead89524a569670b32742ad1721e588928a11529e82aa82485354cc2b6508f62da0ce9a97f135174a1856a8e1ec2c46189984e890a4abe8644b12b41fc891229a85b4909862b4a289126c0e4485352a4306cd98f0248a15658750d3f09916f50c3d8892fa0a3a86b48a620c548999295ccaf1471294fc99a3e266524ae8832ca50d0f46c36e9980cd331669a94728258c4d44352c484b38792822444c88d2e212a8b9431454d4989712ba484308ce1e45089932e21ea18ca132548a596d22e06322e2c449152578248a913c11a589652420769aa1e8d8a596d252b080a2962a5ab65a42b4914d43c8a926247c949471328685883392119143443490ac224a508915157b0264b12c22848d2420ee548588ba1422c49b275230a111a5bcb083f9622a4274991432acdb41c0632249521621a2822489d06b14d2249884687650d4b48c1122550b4f420c07a4a51b2865046316903b8924c4858a2b394b24443ca28a2aa61350f648d1b2a61068592a12aa59422a42f6a1827e949632245f494a0e27ea98a2a6a4c451d2346c4d494b122862de4fc4fd9f26254493a8eb089185394928217c7352c1ed254842743993f09faa613a1fca18af61cbe92109d4a4b1a4629e13aa1a0e15c4a4ab36cb7))))))
(br 96
(br 113
(k 9 22 0x2b4a928c4cd3f16e50c26626e15ab689528c4e57b0a354ca39212a4928a6828a7e264b70b708756463c99a9a264afa86a585b89fa863d81dc5994d2824f4a314d2dc4786b1a30fe58c58d3d2fc1fc5188a95aba8a796116e9084458329e51c9e88f07f1465f8a093d28e90a86bd8a6833d350c916e24c9b9435344f4908a696e33d8f09aac6d9af61635ed9b19c4b8f6166259332a62a6266a6849857d2564c9a8d651c49428c57aa65eca494f23cd385a4750a212cd395f17d33c54cc916d51d6112129a06d0fe2892114635850451264b72fe3460bf0ec279471ac5ec7312e30659aae31ea1a960a20fa28c3a80a4508e21461583927a4e49293a6784287511c11c11c9d12a4c85f9212a409a4c8a99263185693d12a12a598378512fc17e568a118c2fccf3248b49c25c578932d62864dcb0a4256c1524b8a596e55c1d4af0a4a969396b0b4a9616d5b01fc7b5ec635c413a4fc7f12e2bca5b0621c29c9902887512a27e2c293ada49443a964d449c7b1ad2304f55b49c5ed3f2662d224e12d2a4a35ec49c47d3362423c3d92162c15299a224589f8ada4e4cd5f01265194224e5f8871663d84b266a184593f5ad17)
(br 133
(br 89
(k 9 18 0x48849d150ea55c51d331a722e87a82464505590bd3241ac498a583589314e0be2990e4588fa4e27c52caf09307d15a5785797a4a89a9413a421e4982f92a244b10af081102c997a4444b5590ea4f45bd671333249511f14e1322ae4091f2542646f266a5824a998495bc2eab493353c2f97f14d47ca596223e13e53d3321c7354c18c3a4bd25c2440ce8791f17e1ec2fcb71523a48b04cd3d12a358a917e3a4af1490552f4970b7a660fc5895712e17c2865ad3327c2644f8368ea56426635a7a29caf1172a68f8e61712f43692d1914d44d45790f12d16230845a2ed58494bd2b29e91111f1228790e5f42f8a594e20c3986f10f4cc43d4f13e55c24a4444089f22e4a9432bd5319545052c5f9321269a91629e5885885896f1cc2051f13e2fc47c8b0a09622fc9949c1bc4f91f04ca9247c510ea4b8588970970a5b0a3a5272322785f08b24e5bd1f2f41542c410658858aa64c8d126a1a22c4750832f46706b12e218a98bd16e1ec52c5896117a3a8a58b12644f16145c2824d4498d645a1e4e8514b1053cb10d610c45aae3788717109294f22c6f52c254938b15fc53c14c33aa64d48ba6612e1f85b44952d13a25aa6ab213553c98b222fac185897a2864954b02b26a4c4bd8999162864bace10e6884394b45d0f1450b111ca196512e4e4ac8be10f0cea995d22e21ea589747c12a27427427932459172fc5a49689309986d49c0ac5e4954948b8a9a1ea584a88b9325f81cc3e87526445c1d49917a2a54b6445243d8919250fca191760c22c4b89314e52d592bcd5)
(k 10 24 0x2045794b4d44e825c7511b254830b12a420c6b11b3441942bc9519e2a44e8a108315e5384192e2363584f8af08325d1916e5e864d59093a6a2dc750b1204142939a20a2548678a18972bca7820ca90832fa4d4a18ba2bc9f0af13e5b97a398a994d0a6aa6354af07f2fc4385790f18c3989986329cb3811e878af12e53843ca721c4d4e912d454a909e9272e225d350812bc9f16524e27c3982baa092a12a17cb12fa27c2825f8830a22c48c9022fa9a8c90a1a7a3a95e19227aa189d29a21d0f45c2845387d25a2745f8670478c62deac9530ea5d45353d29645caf1112962fc348578a935527088abe409a24988d94d22212a2b421c4b90f0872a4a70c91ec1ecbf1020ea5b81d4952bc15e4a8bf0951cc9319e1693a415a4395b1d220c5356326e8d89715e0ea14e6794d28e49ca788f4cc19e409335644cc4e8932fc9f4d425a4a82a48708953421c6b19e9a85d17e6a8b193304f94111e232a794721e99830ac6b38398ad9252824dc87ace4648faa61150cd37236086a994f02b33c236b9b260955cd8309747c2d6a4a2a29e998e611ed186790e56c2a6438358e62a65b8a612eb1a9616e4184e94916b4dc13a5852728a43c988c4825549144c7a3647d730c9282b38a69412664944f819c3eae69a83b23e398282358faae88f8938a4a3643c8314918c5053305ba92b3b060fa1cc2988312a09f12a8d91f28a28ac60a594e21c3594f1f49988d90f2bc6789f26247d531529e80a24d49f102939331272bc08927c3e8970a4aae57a6a1a4b885789614e40a3612a274b73a4bd0ad01d44e88929a9e89ba664f94b1262e88f09990e21e26e27cb38beaa610a27c479151152bd334f4a5a36538879aa1732bc318438e656c1d48311b3244992a24e52c99827d3726652ca78934d414e4095e7484f99e19e2824994d13a0fe8d93517f0fe5acc91aa5fa2e11b0b4a365f53d153494438539d23a8a104a8a71cc509630c60af2d64aa6620c1612a64e8af29a2889c8952d450a7a3a44384389e9313a43a45127cbd05d0932544f88119e2ce54c8744413e6789313a5f84449ea3652c9989d09ea2292ab24b424a538398a5a664a92d07321c29d7510606b2bc9314b27421ccf152126254b708729a46d590af2665f9aa6891613507d4b48f23214423c6513a1d44c8c913524c43c0fe162b7a3653c13a46cb127a87a6a2043d8990b7a364389a83fa1e498968928ad4d52725412ab388725c2de9a88c84a8b126e0f45489ba7a9aa361352c5270a927a1628daa607f1274d4b114e2785692e4f809e9629389d2b259c9523c3681d46f11e13ca915a16c2de24cb10f62b440849a7a8785890e21e5385bc2c50f23c438990a99271524797f0be2047346c60ca193e8b89293312522e0b51cc4f8ae96f10e3fa36b384cc2de57ca792a3992359c9384f25c4d49c8c7a4a33c9b95f29e26a9991507345c23c58c3593e93a7a1272364aa1e1022a416c5241fd7d5fc9a84f1355bc2d58f46c46c46d351cc48c23d3d49c5ac9193519c23cb592326a8796209749ce92f4cb))
(br 101
(k 10 22 0x22e5045057d0fe5e89349cac9530872360692f43f98654c4f83fa861371fc409469a817a9789e264aa92d0bd484a9045d0f242a29350a691717a8791e41c56d27024d351464c50f24e4fd4b15714b49ca691113541c97afa22e9b88baa60fe11e11e3f89f08128d351354bc22e54c8308627ead84193e0ee23ca314d1fca904457b24e14616d172a42a56d0e626e3f84085488f30c1f4a313e9a84a86489a5a45a8bd50c6346cb114d05197d17d6252f46c9885ea4224252d0f1172928892d2be5042a614954c751532f42051729a2a6b181cd2f27e43c5dc205735bc554a4aa61021925e95212a518c634221e8b8bd089102c594929a61a363a53529c1fc09a1843a95a24e9e8598fa4084fa6e18345c08c8126e10a908e92a421445c4092a1f445d372422cc5704cada47827ca309511724e518b393e0971fc8c90e9a85189f56428813e519023488ba421165a82a9192cc10f49c8b92311c5943284f8fe18146445d271414844728c2a81fd272d4990618ea5f4265650d254825c8107f464b59592a608b18648c7f4d41cd2f07326a8b819c199854d4af88da8620449d6b06724e91893a2e24224eb28e9464551352a4bd2741390fe8d88b9394bc4983305548c4582a8c917a87853c952be484555171c474a6a07543c2b51b07e23c3e88d92308d9924b4751264a8878a9ade2751724224619228c991045f4bd1d25485655311712354c74a6a29eb289f89a9d23a85f4bd2b2b489192f0572f49909d1842b41fc9d50425ea99920ea1b42a44b95a51a32538a589b84794f18527c1b88ba5ea9a4e5141c56f1172140dc0aa1c5171272548f07d2045988c8de4fc30c49cb314e5f44788ca7e2f8e60be0be0be0992126a44424c04c8f49c4fc2fa0e20e1d46f1cc04b23c7d25e0ea9694627ca913711e08f5bc9f9351cc50d2124a15291845cb78e68c86716c0b797a479522324885493a30c514a70b78a9514274c309d0811521525eade47841a7e3380771d4a9232a294687853543040837ade39a6a6a49f17c4c8950fa2f427c3f4fcb78570de0b69788ba1e2de43cab8bd132478a687d07a2f4a714528ca946c0a711e3e89a93a548ad12128a524a986111e52c9396f2be18624c43a6a4a89193509d2a49f08f13f2a41dcc310e2823089f0e62469397a3f9629982b43e92f11e27caea3611107f07f2749f16623cb111b27a64a4e24ecb989046c2363aaf623ca324e5488dade51428cb7899a4e48c48d1b09d514b12820fa5345684f83a847962548a746c91a228b8a284195749c918918fe0c94bd7b13f4ccbd0bd11b534b294112714d0ca25e2c49d4fd2303a962162a694152448cb34642c40ea4e8ad2a4458b3222b6a2a24241c27412e4e85a91e2a65897a2b422d17126054d17205410ad3243194d2221b4a349c26645c3a41fc9d48c28c8f49c9f02751709d02d946a589709d29c56afa266a29370a354c43c12eb2a4254d232040ca51891a4e5bc9e8274568fe45d3311e25c9f0a709d4844f86322c25c274c311e2464cc9f15a29c29c54d2322e4dc938ad13e2a8588c65ea6a17a17a9f92f11654c909172de1022c448c8b88ba4e4e44387492e22e5397a1624f83989091729c6d1230733028b9464b53307f2b227e45ca325e25cad09d28a2f50f464cf)
(br 97
(k 10 21 0x28c5e9191662dc13550c4fca48302a1a2e59c7f16f4d53312f20eab8a18549175145153528c48c19c8f8afa7e5bd171434d53716d5b08f92f2469f88fad627a23e45d4328c7b14316f1a24645e8a9286b5a1e13f24233c9e92523e45c8789657c28a4bccf21e45c9ea6a28228245c388f613a4fca695b24a9e8b111f5bc9ba8621e47c598bd26e4bcaf88f9463583f8a28c92a448c50d174d450c45d0f23c21e3f8a9166b085e93521ea9845c51ab6af89a82aa461c48f8d69988b88a899923274bd29a286588a18bd4dc20422e5893a584710919625b88b99208b93a4fcafafa22e8794709d24ab7a6a13548c47d4309a8aa8c950d1711f2cc3ba6616628e9a87f25d4516d4b045c5493724ca6842a2223c5e82b49694d24d350a590f1c45aca0a321022f4a90b321e4c93a20e1468ba2a1112a49f8a5a2e8fa662dc8b12117d2a45542ae5490e1941f83d86545c5b5b913351d3513d04393213ca912ab29711691472a49792307f12a0951129e8ca0fe238109422721e8284872a53510f25e8c97a1332aa3a89d0ba534b89a214222411c3290227a318428da8b8ad1331024a840a8e9a919056848c752742044a8a14f5352e203aa669a9190a2b2813d351d21443488151ca913d056ca92643493a2542a54d15aac84d53d09ba7a97825c4a89ea38cb8b78a393d18c2a45533e25ebface3784b91e24219f4f53543c0ca5f53d2d23f897a325e94e08109f92a3685489a9e85d15a46425425445ca29395ec555352a48ca666484284389e89fa6e4a8811b426a4a8814cc1125489a26a56a2212a2464dc20d2111e32a9a93a27ea68a485aa864dc50d2508f15d1fc54841a5e8c97a04ea8a44498943119524909520e29a85d15325e1524646f05723c4650f09aade3f9432f5331350c92a44d4bd25e8b88788b8fe28cad0b493345c2544e82a89d2f46484489b8c61ea6a02d92a9a8bd222908448ae8bd1d42248514d2664a8a38a226a2ca1cc652fa4e85384fc752241d49717b2543d0bd92a6495209d2a44084a87528ec1854a9a5ba7a588a99190a9a22222a18a3b1e22c2c4b714b4bc8ca420fe2ca4854317a4653f05ba8668a3e19213f33a5f49e856a9a5489eaba28ea488f5ec4bc4cc514b129a11ea4a3221ca593d12a5e8458a14440ea4a89d2aa4658908c8652c56d0751625b8d14551b)
(k 10 26 0x2c42c5230a7162a982668c95b27a55535204b086785ba7e22e99a6e1172c43d8ca1624844dc5ba6a5141026793ea082a45b9274fc2c422d3d0814cd4127427a3984b8af14e464b113522a4f89e9161ed1b0a58a289d12e9989f19e39833d272324cc2a69992129c4d51722c5249e93516f16f4649b83fa7a4bca713e8d826e9ea6a50c938f613d46c2a49715ead84bc224af0fe16c3587b46c26aa589aa360fe8c84195b2a446c46ca92863192e2965ba8e5e81f41d40c6ae93916c43d2756c8b8689210b6a4256c2746a9a20febc9530da9aa9646523121095152102688aaa2e1534bcab96715e22e2a4a6a1e1aaa78962f62f62a43556716ca991756c45ca9a4e1022a47f48c56d5f12f1a218c12aa68754d449c9f2be359194cc093858a9a4f91125e4cd6b4fc325170a2a464dd5b1a28a84dd3522c1929196b11652c688992b6354909351ec1fc9384dc754d53d07522e2b214b12f5ed172924849f95210212a649630752dc74a6a5b4a712113e45c990a71522648924e06d43c0c24389f0320da5489713d325350a91aa27c4bada0d50ad4d44e94e3244fa329989e98915527e3e94924e0eab685493e2dc8c8a691705d29a2668ba7a2b53509ea6a25c4f4a92322d5212c42b49394d0445552a450a7e152cb858ace162c4895075020ca92623aa2e2442e89f16a11714e548950a927cac95a6496d0a6a462aa0fe3e9525b84c49b870cc949ca6a2e5b458aba16a1628b8a6952a489789fa92325190b73451546c1d48b933087898afe27cb19254f4a98ad29222e1529aa7e15252d212c49196b0f624d4302c43d9192364f88b2b649d3f050cad97b26e355114fca925e13f25e49d1b286a98b59431528b8388a1952484b695f16e49c45a962362466a9a214b2a446d3f1a213ea195f24e99a3e5188c814625e13aad88ea98a98c62f454cd1023ad69a92149c2c51f11f24a24e97a3241d3315b09d4544545509d13f28ac18bd14513a8a88a8728c8588c617a49d3528e29c4fd1f48c4549396e181464494a4a2a5bca390727a47c204354a285e94d06345d434cc2a56d23e22e5142c5432da91858a6a0a493548ca92755b04ea2a47cb716c2c447c0d629287a821aaa68132be9472748a87d15a5345e95b29e978a949c3249792745c325434cc27a8b90723e43c5b0138750d60d543c0ea9793a13a3595b29e938498d529a2d88ba8a075274a29532a5334d45b85784aa4e0ea1ac2c43546b0568d62388b85f8d64e80aaa494f17a4e8bf0ed2710f14921e97952998878a147c6654311f2dc2c210235a4e2a51508b83a91728a5489aa9e12a579614cc14e90a8e22e8f84aa8622a5146a94d21e5b8b691a9609d14e16b47d1948ca388c95e56c9a89fa8626a9e90f1ec14943c1ac8b93a13a05f86f146a992109c2093a45c9909d4f4568a08ad1d447192444a68bd49c12f49c8b94d11d3504745483841a3e23e5389786a8931bc2745f0992bc274411462fca94cc4f4b722cb3)))))
(br 87
(br 113
(k 0 0 0x0)
(br 109
(k 9 21 0x4a4468549192864e40652a464d4323213a46ac2242949325e84790a2525189289d2c45ec28d431294d4548853444e4be98b11a1432f44e87f1ab5ecc1ac22842f4a91625b83083689c902bd936282a19690c25e84a8f20f250cb116d62406d2f53329a8c93526cbd52c3192934a1d452d431322869f83db1214b2f56d0bd4cc5a4a19624882f49104a97a4e87112929a5896e081232184bd26a50cb305a5570e62aebd85243cad29f8a326c1f450cbd2dc5f429d4d4d4215333440daa684cd4d69cca929099b0a4c95d324d548c12246811a4897e0a226c2588115b2864cd9508b1849a84891a464bd0bd0e64c9aa2844cca90a6a6648c5a5432c427a27a23c6d2624553313f50c1626aa966480732cc9891a48c269153244e8a196251a2e2ae514949190b345c4949311e05e9aaab94748c57c48cd52fc22e338dd88bb46478a4aae99811a4649497a1cc599aa0912f4b794527a4c8a1152a6845c91ad2494524324a2a4aab9332dea1823c4e93229a5bc132929192f455cb3354a28a925a4a4428ed1429c8b0829a245232d2ab8a4a6657c24529354429170b35bc968ab94f2be4a44096f25a9c9a207b0861aca18949124f4968a1a4aab85ccc994355ca2a8e2e6bd9312dd0b)
(br 133
(k 10 23 0x272a9949149494a19112cc4a8b115645c8d84f4732dcb526a2a449c15b2049945c4a9351172c45b9531312465482ca4c4b31222742e93552c5899e6a8a988b1432ba2a450c4195d12661c939392aeb99332f61324945baa69e88d917246a5821e9e8a5ad62220d69291955c4f54354c50d170f659859a6a13e45c888d52c41ac46c8aa2e2863f8a90812c4bf3244c45085f8939aa29e4e9172cc4d4a90d524e5888b13e2541b4449312a65b8b53a40f24948f08f4f41ac224990811747308912e4a95b0a991e354568c60928e635553135112a181cd1b0b12622624c8891744549896e9e845c7306a962a98ad52c22e3988909707e49467a962b422cb70732369e81cd5322e218d60244d50734944f90f18c4c94b2c418cbaaa69184484b8895d45b93d29645418d4315a1323992a4d82a48f12a0919524d86d0c21ac3c9aa41823c830534390cc46c7f26a999432fc22c4c86b106244918bf1ec1442449711a1f44e8791430a99da22c40a62478418da1628a86a875102548b703596e16e2e91206b2247b2ac35450c4a5251231026a81ac929324aa962240d60d694a961023c8ba9aa5683d84c9362449489d26a0f65697e2729e96614754cae95b28a29254d3915d13e54d3d18750c52ca9a62081495330812622253514527219e99892ae24d498a3224a4e44d56908949cc28a3aee4c51b13108918428844ad62c44c49990226a59a2e7497a27a56422491943044553534a189f252998b72c448c8886d2fc2dd4b03aa2224692af629a48c25458aa62be49c5f0ea6a91712927a0f208523d3d14224c6d092a962dd1503a8d54c4145150e624c9511156423c9a82f4318fe418932fc30a354bd13e214498bf17c20c11c9311e27c2dcbd2240accf22c1e4498bf28620c7b07d29a24619eab9622a448d59122255530950c69886d3543244f4cf12642891843d2368c54d311124548f0f61122543a8bd0ba2ae918a6a7a1acb703392619e27a928d50f62fc4303198348c9e86d0d6254448cf1cc4c4b763c1d41122553d1471acb729623c319160f610242855d3d0732c4b727c162938bf07352d170b497a162162a993d21e1068ba620daad85e89f1ec1022c43996e1ec4f84797a4489e94d06b162988c604f88b0e62758328e45c834542f41aa588c663c24ec8aa652c5fa468d93614b1d413d2dcac8ba9a81d55326a9281ad3d0f616e4484e53d5d452c5b92a2365f89d2f422454d25133454499620fa4542a64c48f2c42046d19e22a5f8369590954f4b70f688826244575254a58bd13a0ab9365899e0daac87b09326222c4e97e6a95617e12607b2742f52529a4b4792ea0f2ac88519222c538a93542a69e8bf4442fc4f024c4584e9361f54b10a5d464959354888b51122446b2ccd1)
(br 141
(k 9 24 0xfa4a93a4f4246a392e0e448c8922258838a2a0a24f885344121254b128e589350c60e6a39624d5230da0e648c59d154a4d10b120c568d50d5274b70869aa538e90434569028a80ea91a2a1449487d3441aa24e455231444b84ba1a5889f06b22a22a3fa0e6482a6648b11522895b22a1b44b864ae6769364cc27420c4c4918a241c354950be5897e21a192688990892dc6a89d17e3b47b0832621021069387f2b29e9351471062249887329c3441ec34461152264b88418be9d21cc919711a24093109fa8e1f44c82e9122a498a42538a993d10648c9889120e4a89eaa20990e60f66895129c6b09d0329122e82ea424bc2246b06b1354f4a74a44f4bf09126a27a3a49891226a2255b1730e920ca1847a6a4b8478c1953224ad9471aa20d4d08308f2252908904785b09c124548c61bc1bc909322b2a989f08f2254748c29248c7f06720c3189e8d6839620f623c24645c41a4eb99252ce25e8c95120e0d65ba2a2c21ac58895106769360962d2588b493a9997a0831aa1eca70b98e926cbd129224224b709a97a998ed17e4585e8418116a98912dd2922420e5e93a13a0449a294aa6252a18532d423c5aa66266748999aa0e6454bf0d515227c5442a50728e08123c4f92e1d244847a2a5e825c6309d2a48a803d4d44b8e656c8694b22a3884cc9d2524d4a6aa22da5348690f2a50706349c4549b13122a35511344b107302a5530e61ec572f44e45b85f1acad8833b4ab04f85aa1a6486b12a21a4889d1320c922e1a96221a4484f416a978a893d45d1509a22a3e88b93a11716aa8a0e5884e8b70892c52908a8ba8885884345ba2a4a4b5324d114d10a3245a9391122348a9194cc13d2048695d0f24e48c8da1171b5151a22c44a88929c56429d1726a4cc8389f2b41511b4c913a264bf1d213329c688b706a2c4d50b13b4a3)
(k 10 22 0x29624a484bd0f62845699e17a58817ab799e1eca5ae628e09922d2513a2244889926ca585eaa2153524ad1422a65899e2d45ba4e059a1a678bd56c1165ac9797a2b652cb116e9e8a68869628a82c4bf16f2424c4598a126a2d493a7a3551712d19e20426c9922e3545e9392624d48885e89d485070d50ab2a42588b14b0b2a4a58855a322963f88c8c61564955b2f411929c4c9161c44288d2d616c4489113a2c4508ad2b6678978468d50c92a527132052c9935494a4e18c8c8d60a9354979110c68b88b92f0ce444428991aa25e9a84456106b26a9489d1aa938a906aa5e2144c83789319c5186b52d5b016cd5234bd86341c11a4a4264d51524543544c8a912a49a4e1264bc4495a25e464594d522217e54a2e05f33c4c8239463b43542392614e39a1e12149ca984c9aaab86aa0e4596699845c4e97e4f441c45d3309b4f42668bab60faa584e9331fcbd09b1ec54c559121565b827c4cc6a91a464a387b2744d96602fd5b1922d82b1365987b24c2324e94614676a8626605b0790cf1ad274bc4a89397ead89786326a5ec7b0bf50c17a8a93314e17aa3a32192548324d506a8c916c8d025493354670549aa238324d50ac2546790a0b692846a0e2641e4648bf1ec2f46b52c102568359321326a83c88a8bd26a2746aa96928264cf1a21326aa920794952904ca92908951151325f9360b313e93888a2e1d43549b8b50b62cc6314b1fc3542c54b23445d19135024c6d3254b06b0b6688a596a28659cb72da0b734416e498c91b4598599129386886896227253936948688488ad14b24e11a949921661c4319a22d87f0811074a49f96526e1026a8b12420d52045689d10a8686d0810fa5348888bab6244368204733542452908118c428c93449b1171928c83c8d104d4d41d4c911209b35456d270328fa6886890a58816cc90f25684d4ad0993552909b4646b04a45889913e3594b49cb533c2fc26cd10a73247b0cf0b696627cc4888a2e6482da589363244f87b3442d414d4fd4b0c615cb59a227cb710d4651528d23)))))
(br 84
(br 104
(k 10 22 0x1d44b4db14d09d0908954a46da0e25236cb71d25c47530c2521b65b8ea5582dc6d8791d47496610b4a4aa8e959424d5907f2fc41cb505b816eba94641c3511e06a48c4596a42c4aa5208941d2923e4bc9189496e22ca30f223c2d4ab21636d3911b14636c851d20db11e3a44293a28c8f90b2625f89c90d21e47c5b97510a4bc4a5071d25985b96b26a8d89a897912948b5a6622ca314b2364cd230b51d220d0b11f16e5589483290d29c859662660b73a50b1d407f42c999d249848cb736c46c9793725a1fc4491f22e0e69484487520e3a46d8ca07f28c4287324c1fc4494512648c94a1a2acc30a318636cbf5348d0ab2361492ca4a98612a10e3a448c8d8d20d25b8ab2d41b4558ea0da6185a97ea682dcb51d22fc42afa10b1d55d1150b72d427c5ba1624c5988d97e0a70fe21c4587312650c8505114c454671462acc34f448c09549cb742c14d4f43091728c4187528e4a422d0b46c4a449d0b2ac29c9489496642c5587512699827a5392946c458ab30c17c6197e46846c8908942c3a4750a345442cb31f51109491f21e23e28ca488331629cbd96b2a22d821e4489d2344981388b90f23e2589352d3310f2524583c88710f4cc93a1615742c9b2cc155535290ea8d89992721e47c49c99859a1e858a310b46cab35422225c49a66126a8899a4e09d28a4a4498a688794651c4ea9625a224ab09d41d332cc16c2dd1f20e25a8788788b94b23e43c5b0ae0ec21e468e92ac9ea664344e98607a4343e94b26c50ca48e904783895b16e2789f28c318519262d88313315b0be47c378b65984bca595d14f55cb193f16d6b0b31464d84d8948b616e51a4e20e25a99a1e2962dc8889b30d230ab12d0e221426c8f49c5a8538d51368784b50f50c26c7f1313a443c43d570764dc2d9290fe23c4996e8583f8ab81d1430cca30b3946478398949464bcab90b2dc47d3336c4cc5f41543c8fa9193107a478971d228e6a89526c1f42d0e909b3549d088a2a0f4bb90f0d556c1f44aa0e087a0e4187d0b63a49d1354c441c8692e5589b887a460b54dc9493345498a1615622a3e87513a2153d0a891f16c12e4d96a4f40e24d93142c9093321e2dc4d08f1112627488314e2145b91a262a8967296a69352aa29a5549a90f2344cd2335a6742663e8bd95126a554b683284d1291547491a44afa10a21e23c8d14d0b74a47d15647d0707908889aa68d525c47d5d046a6a25d0d0269121f41e43e88310a46a7a2fa2faa68b3a1a0b65b95127a8a94607a1541e44d14d25c10629c448b605f2147f0a743c5591a073234a30b6863214234e90e211a5184287f22225c2344d1461d54d0a6a1aae8ca26c02745c8a90a25c4d8352743224292a61a365884ccb30b31cc3a8999261fc194399862dc29c26659cad94615c28d0f0a318459c6310f1cd230ea1fc52c29cc324c4185885382fd1756d331332b624d2921a30cb316c29a518c31aa4349b0a30fe4548b0d521a214be886aba09a8a83aa7a1f45346a8950da16246818c4d1170695345b95d2523692329c11729d3d1628681a46d12911708a368fe18458a2a51810a3f8be468971461c44d9621842c47514d57426c3d0751b46443893947c2dd0d06d16e0de1fc91883234a730c4c45391522d1b07316626c3f859a1e1aa25a4a9162668a85a86d22a48cbea368584b88f1451614a4a336cc9)
(br 116
(k 8 22 0x5e8e68d856d1b30c5b84b91b28609746c48d3f2964c52f1454dc48d070bd49c434b71665882cc970bd2c46a8b724e4481175341fcbd49c2f498a36434b154429a9394614e2424b891a7e49c9d1161860a72f51b08314e23616cc325c2f48b9560fe5184b9aa25e4589888b813c9759ca712349c4587f27e6585e9172424e8b39592224d46187f26216c508ab1465fa664fd1b10e1443186f13e204518ab11130c444444c345c4b45596a17d2c42c4b38a322e5f91a17e5450d0ea17e2a286a9a162444b3058a46444b7099a5a4e41fd2305b91e9390d25e65a2a0cb49c2753324c4c426a9b9610bc836953111225352dd4d1322925889d1aa2d42249887f2f42f49709d2cd271331968c8a494b4540da5fc4494712e5e97722a8d8535332fd0b)
(br 100
(br 109
(k 6 12 0x4a49984ca5e50c478a988f1965546d286a2896a52454a314b1464585b5290e64bc9708a8948da4b42053328d1f09992e85840858c7f0da2c2519750a34b425d6f1531cd290a323d07)
(k 10 29 0x9794f2ce27c8785386d18b21a8f82588641c45c47c4b4cc43494a2aa585389ca2a41c4356513556c4352f17e43c0ad4fc6a84ca5e3a95320e10d10d1721e8f93622a49c24d291152b64a445ca5a3e2d8a5a1e25226a2d8d501f9a728c56d0f1071cd171294fc35487833946a984bc930de4a48f83991f13c8a8bf1da45a6608fada162ad94651c938a11261268793659856c49c4cd1723e598b61fc16c5882528b9672ba2ccb2a4623e9f93728d4b1daa18ab88ba9613f47c838ae2c28783b08b08b1431944c83f95a4bc2648145c4b84c48143c83a660fe25c569360b60b6a18e643422e5184d845ca352d1f28e2fcbd95716716e09b454949465ac4ba7e25e99847d6121a87a4661827a554535891b4a709fa9a91853a5225e8684348341c1d41b47f13e12a1d4538360ea2d83f95a11a3069e81b12e48c7f07f0bc2190710715c2685216e5a83a8c213768caa8dea465389484b0ea4c44bca72b4565330429551d43fa329f859456a628684648687f0824188b94d222538478418ea3889f2ba58a2a26627e0963f8a71b45888a86a4a4988949832e25749792e41d1f08f0e248c8684bcb18da2aa9994e0ad272bf94d31e2fc4fa529a89f93d05194e8f89e8ad0511fc48c1342b45753428d3d4fc08656aba32a2450d17a8a823ea3a2a8388a883a7e47c21cbd26a9488888382550711e25c9f89a20d4d1890a69463a89b91e0e24a8d543445447aba0ce20e388fa589360a34fc2b4a88a70c58fe51c98919098aa28b89ba469f88ca5e25e28c838b714b2b4a39231d515051a7eb3828d1728ea984a8c59469a85085bcad097264554a329d3309a8fe14e9f9072864f52909906d28c5687122a8684690708510f41d351072dc2dc2548513628d3f0975742143d051a9a26a83a1a2662145a8e2588a684a5511834448c90d4fd1f30c26c0a728cad0750a721a27853a2e23c5f86a1445ea2a22a2f89722c76a360a348c16e918510be3f92f22e41c4fc1cd1710f1171cc6a88f102b684b82892a9789e88210f5b43f88f28c28c25511166cc80ea88ada9a827a88a9a0de1cc5189f1168b8ca9983a9332440de27d3314608f27e27e99946918535332469784c436a2e4d427a4b8a88da17d2f13f48c4fc9aa528d84b83693f26a998a893746c13146c5112e52d3d0970e61bcb32544bc5848886193314651496a7e9e88b897a369889988da5eb188b9b30a346d5b13352c91a1e53845d112620ea0754443893910a5753f1112b423c3a8da2222446146c1e4bd0998a31331a4308b89511d5172622f54b0910570ca3a89348c11128c9995927a58cada7e2368394b0a32221e5231fc2ca988a6a2e48d0d4544cc0fe9988791b266252838b30829e87a20e28a598244b3236948478be3e8838b3262a884cc41c99a7e574a99195344cd2d08525e4442fa7a0850a726625e48a9a8b94b2fa574918aa93d4b53118d0a305120e63531286a688d8d52522543e89f4cc9196d2ba4b5350398ce28c408519294444284a92710a24cd513343cb3134091a4e388b320e9485aa3616a1089489496a1a81451b5bc1f565093a524fc87ab62466aa1a12a051254068354340e2a689127a444b510a4cd152c4cb05991f26e56c9891525408d94e20c6d1752cca592a8b89717a1112b43687d17157450d2d4d42549184a96645d590cb1610bd09910a49ccb272575310cb2cc790a8a6a8885996e10a445154f42664a44cccb131354b30be26649d350fe46c2a62cc9e9965dc50d5b0fe46d1706aa6a9189e92e454b108b2664d4369231665fa161460518e65154d13128653c8f898a1a454998b655c16d3913348d4b0a345c53c51a225ac1fc8888711e2f611c8693910e23ca326c1f410a8f91a12726647d4d1111d4ad2ae2222b53922ce3))
(br 118
(k 6 15 0x2c28a92929a56851a8643c8898626c2f4ab11b02d4a32724dd1b25a4bc49a9a5b85e9b625c2f44b95b2662c50b0879862d4b3)
(br 106
(k 9 22 0xab49c4187f24221c4f84a4b11fc3690f12244858a7e4841221fd5126a2328592911a2eabea6223e4a50706f21691814c20c7f0e64d89d27d1b10b10b086a7e4184d90b50c0ee268e609a50d4b2c420d2325c07f097112419621b431820cb10962d8484531cd1b29c42cac85d4892c5331331564588596e1164983394521e08324e859292c49792127e5989483a897a3e11a94a362ac5988b28c4fc2245585f26a112b98c7a2e8d8931462cc0c68d8a31669382242fa3629697aa625e1668794d236a189aa0e4444d40aa5894b0a30f2112aa85104a95a2f49759c63c3a90d0bd25d9307917c5ba4622c3229184b4c893148cb112307f2dd4b49c0934b5274bc242aa8bd15a4c51b12329e28aa98aba4258c9f89325e83a520a897a2cc9d1224c420e5549192727424cab04f17a2b84ea5224696a4244413c24c7911e254610792b452c1515141c440a924e92d29a2452f2224a4750bd0bd23622d2104f45c48c332220de5690f0b31324a94e0ca24c9494d25a2aca307915a28c949111fc4a414e408714bc544a30792549892d0bd2448891225a0be25a59a1e49c8d8ca92d41c29259896a0e13a9195f5f406e4eada22445d31043d232b25f4498aaa6a25e9f89a5254d08794e4c48c8ab15320c4f97a58a660de1332542549724ea4837a2e4d45e8a685aca6a2e8795713156c265230bd2663f8a495d17d2f52715309b2f51b12910f4b4939661352468791b274b142ccb)
(k 10 24 0x17e11f2dd1110e2524f51528e5b4a48545110b75254d2ce252a990d2428d82a217d151361c433a228b90f11b13f17c4ba866185188a8ad30c4f818b4451b454b748c2ce8899636c16e1f48124610722232ca692d0f227e1b49e946618408ab2dc86a5218621c16e8d8cb1562890d45423694828855a22204c3166468db22413f46c88886a9a6182051b41c4b85fa4632c990a48992521cc7f07f32c6da1609695611a4c84684695651825a960b691843c4d1564d883a1a12a5b9860fe5f8224a311708618c2f8891f418d0d11a0ee26c3e8e625c5585189720e4c49792911145c41c5b8851320ce5f8952343885156d2ae2ae468230854542aa9faa61360ca88a2e1374fc4a9a92929ea9a27a234838b70f4444b2a421590b76c5471594544fd9117d484988a6aa22468ba1a61a3629222213f4cc46d1552494899a0e3e85b89a266968a693f09a4b523038a5213327ebe88533a3e846d1124e9ea4229a27e4c52925e41c8793d15914634291a365450d10f0734440e64c48aa664780de2053323c5b08f21e4fca18c648c6182b83789ea22a884326c4449e96d22a41c96853d6721e9188104793f48d0d28d1732c2924d81f42b247812c8891e1987f2a22dc55a9a4484cd1745429a3ea466588d12e858db2c40890ae8d89490222ca309b93f5351524254c9690f27a4cc5351111b21e858a5abe05651b266a690f25a44837a2a48d172c404489a4355910d2dc9187f2c4408a224629a99845d6f46c4b8a6a7e57c85a526589f10e12328c8d1b62cca7022e4e8b14cca990f1210fe26c5393228ea5825a4614cc304d13614e14429c3292e13a4183a05120c330a723e48d0f09d22c20c2c50f13251c8a86f14247c5f8770751420cc47d0f17e16c9b09b26a4b89f04d49d11261916838588a485255a360878810e69188b26d0b15308b30cac808126d2922a1d436a3608152c509860918a726c4f89746c20ab20b64490e0989868a97e14e4cc3b89b03a9864592721e25d2f2b413224229a0b50d4be8224b50f443d1952428633a6e09a4dc731325888a83e9624a47f46c9b1060830831444488b12e5851b10b4e48395627425ca723c2fc9796e05ba2a50c9188aa662fa30844a7a4844f16113208da669789ea6a52c8a899a4625e9489e0734cc989152461989793929a4cc91a1e5388c961132232585212740da4c42645f52f1595353d22a1029494e22a3f84b090a5250c9393148c5f4ac94d2d648c890408821fc4783984d264a88949614e49d1e42044fa1618d56421647a4609f48d2702d91220c4787d08f232328514d42a6338de04884086a48c8f15626c2f8ceba85348d86ac489901328d9331bc8a84b21649c9aa9a14e4cd3f13f17c534211cc48c20411ebf90f2964cc9f89f93630d230d42059d0de6244f8478422520c6859322524ccac93d0ca9a8fe5899611926423c4e885a724b891a7e25ea191f12301949925d5704c8ca4d4a6a7e2ac22c5314225252c8f41c48c2ad4d24245c1392865352326a4b83aa5e1cc4591713929a9984ba163280d4811561489990b464cb153246464b736cbd))))))
(br 141
(br 118
(k 8 13 0x15c6711622214d1ac9b1cc13236819c9ca9a44946153132318284991ccbd09b45c18c4f4988e68585b89ca2242d432662b627a25c265530865cc9b32428c4e82664497521c97136266458a189e9311cc224970892044849c9465589894d42ca692f4cc25e988398daa9943023c7f4c4398c608125c989469093d2962049c8aba622144c497224991632864f4399210d61571ac992dc1432653112a4cc5349716542c8b84bc4da62a9829aab8bd13325d311b4c905b0ab11e26ca993f0ab1362dc8a912264631154cc22ab888128c2ac5f2c4cb)
(k 10 24 0x47c9989f2a60398a25e9330368e64f493a2e98898ab60bf1928b8459a226c0bd26d731cd1508f0e643c5fa461ec51c4c8e925c45416c1424da8a4a4bd222214648b1a2a15c9b102234d109197a4382e91e13f19221c9b0d10ec3189f25c1225e8a12524444091f10e264bf0a5a3e18c8b16e1a145c4f894a3e524908bf1d229a29a319532a211a4543e93d2da27d2909f45cd110d264a30a34cc14b325312921928a88a8888f60e26488111a1b4479a228622cbf14948c4b8b742c27a859531164fc869960954545e8e92424cc2dd2930c7f03988f12e68828d1f1372dc3458513d5244388f92a88851a7e24e1568590209b09e96e49cd12162b4d288d149545111115944455945430c4bd1f2a648c988a343450d210b708f0b72b229a344492544392126c47cc31212842dc478cb2ac51ce92f40b751ca190b47c4bd4d2925949e93122e2625e8a122217a25ccb2664c84d92111704fd952deb68a5a2e2b49c986a18408c9ab244490aa21961e44a84b84c92a3184a91a2acbd0cb2a68585e89b15628d2709502ac95040b2a51aa212a2f91a20e5e84aa16688a98cb1432540f52318612a1348a87d28cb74a4890b714345c2ac8b8619160812844c97e08b2644d8ab1dc21c1c4509864a859c4bccb1ccb74a417e9490b27c27cd1059c24e3694625c8393321668a522ac28c8b9160bf4a49f2ca5245b8c32342dd0d04fc838914e44b9362ac4e55313d1ac938909164544553304486d12e13758d151155249b12947c4c93311505d26c4088942c4bc4a9563989497b10e25c41d6d13e50c1acb70a142c9093348c50c4a473123454998b8a161121cd5132c0f641c909365c4a88950821e4408918fe6197a4e81ec9f83d848aa26886d0970f6459921924088b86495908b0f625c2892326cd123429a12f22eac94646ada11616c399112ac3a425c4bc9188b3a4988c926c2d8448e91fc2ac8f2f406910e2ac40a2e1123f90d07f2f55109b5eccb11509518c22c9b06b1cc1922345e9362e8222319a24a43e92128c45443c732acb714b14b43c8a88513d14b45c730b60bd2244a88113e2454914d22a26e2c68a8c643c918a39292225649194d1ccd104a9532724f4d147c4ba165385b8a48255294853d07313e1dc8a89727448c288950be4cc4ba9a0cb10a9094913d52d5309512125c9391512152444851a9a1f46306189494b32d210c318c9390b07d2ac8111a14b49c3784eada4f4d0822495246ac83e8950be4851112713a408bf11a09e92a8884555917445499a460fe4e84287322a2748130c23c2553d08f30c41c9b13d28cc909b1924fa2e0b728c27e919311862144382656d25c2465b95128c770ac902558bf08a9230fe49c772a26584549b0e61365f8a715649c144cb0214c31443187f2dc2dc918ce2465449725448c4c4b727c32c4552309530c398970b727c25ca33250d04d8de42c6580272647309619c9b21629c5581c84b0fe2de3190b32c26c658658ce4fc3d1d244823c5ec5f50b07a2f6b2b2656c42d270434a49b14730c99885996918cc81cd493a423c93a1a50c27474a16136908908998ee5580ecc32649712309b52c154c319683845ca89630ba4d84d91a19693893a464cc1cc65a1641d152f42345c52701cd152621588903889507309c1cd1726204e3191256c4bc398530ba2743fa2a0ce60cad9470e6918918862b82342b25c0e65b9230cc917535152620ce4b88a8e903d4f56d2b629aa1874aa2a493608908aa6e22a29a918e60e6a39251274f423d315249b05610499a1628623c1cd4d06a12e2184b8a20e62f84448f23e1756908692e1e84cc8f45425d31143073235071072a6a5888a4e5584490a088a8645c3ea4e222a484089fa5224e8890d25c564468b72861f48b90a14325c4314b41c4cd230b707f1f44a49b05724e8b8a493a2fa4a551454a3344b1))
(br 109
(k 0 0 0x0)
(br 133
(k 9 20 0xb34942f52323e4a42921152f4b70b70478da225530f625c428a608908f1cc678bf12e5e932067aa64c94929a5985995a45c16e9b9d2a59160648a72be9291111133c689171171c4478e91cc19e558b62fc26268868a2a4b42ce8a94d19e11e888b30c9214534a99329285995a45c7484a4d111e2644549494d2f48b97e458538ab9322441ac29c790cf224489663a416f23cab84f33ca786f1025884549497a494748951fc2620da5e8a719e2a64a4489663990e17a444ab32c14932c7497a48c9691125217a4a4b325d3301ccb724626cbe8cf1252fc5985b89991e5597a44433c0cea5823ccb11652d750732dc9c97a08f2f4e954c2cc5b8e91162fc9f16317b4cc918918cf0b72ac7309b1fc3a45f9312b64549b8cf22c5987493a0969124c47309b0fe4589d09891e5589f2b648c678b354c2c452c58aa64f459a5268874874ade54c54cc91024a455a2e17a3a42cccb2224ba4e0ac94d54c5589d0f25980ca1cd532cc4b88b3245881ac76889156274b32542666584d13a2345696629c7913622c4394b0ab25432c91162a488f12d2dc09d27293a9247c2644794d2a6196918b30b12ac5f47b494254b72f4047ade9995b14550c939968b8588b30f60e62a62c4ab12a8885bcab2464789d3450f)
(br 145
(k 9 19 0x16222e6182492520e2ccc928c13a33a1e51c1022c4a321a52ca314d3445ac8113a2f4146514d117a588d608913a518589155aca38964a445451459a1a2f403a4a416d2521e5184b344a9ab612234422a519663d89492512520e588358e21923d96130c1864b847d3f2cc2cd4b0c322e2fc50849529344454b32425181cc5196687936b682c44d854d3321a2664e92912f454d128c28c7f04d9466181368a8cf06b4cc514a0a9630c87ada8b92106792922a264a312e274b36244a4484bd16265815d3f0c347c12152c588ae0d127458a3e1423f83faae518b084e96687845c448bd2fe59ca487f25ea590f2a6ad94750c2860b13451511521a3188113a1624c852d1f0fe1a29fa520f64f85fa4251811227e589793125ed4d25e869650a3454c3086986a38879965b8264344909652dc9994651c2525b8fe3245e82349d0a3132445292cc14b4cca32b60b7434a489526e8a9472c44bc5c426458afa344878a113e1bc3f8bf12ead9210810a32cc94a966784a57d16e17a14b26625cb8b2e4852921a4784ea5e6ac8793f05ea522fe8695327e3f89489721aad84fcb10fe2cc74a2a15a52c4b92f0da10244494a420fe18cbd0632cccf32d27)
(k 10 24 0xa122e12e2b63f96227a9084d9121365397a44445c51c9994e49c4fc1562592725c86896a2e1748396214e28e93a226889b8505272229e8a72dc8a84684c8ad0994e41a2459311171da4091123425e2f4ed14e35883a5204e932978c910a272b584e95a47c8892522a0c911a4848b29216c9499e93a660938bd252a589391699845c889072922b533234081235330e64348a9215ed510c603c88d265331a2558468f6040a5e2b4429510c92524e4a311513a514ed153504ab85588ba52a68948a713a928524cf4453356c15a998ed0134d1132999121ed43136598254b104d94b47c25cbd12143c2ac5e9472b68385589d2525984f4222a8a3e9f9291560409424e8bd912444428c90892c4a345c112559daa184a4409461fc0ee2fd1710e23c4b96729228690a9624245c2b2d612e23c878872f452cb311f1492962a21cc9545c4bd6b07f10e5e921166166878d609d0d6ad8588e61d8968631431432c4678518a1a22468a6a1e8b8398972f4234b32ad330448b0a2e15a509312220852968b94911a3a5510a1112598a897a07125ea88e917a1fc8889948533056d17192235332f62ae3faa62dc4d9166185b9430589214f44f41664bc5b8598ae9485e962b795b0a33b416948529282534649111da3fa861ac6791549c838224810da0894bced15132420537166252a184d88b8979574849b9153b433c8a9174fc2052922c16204588ed5902358cb94d3b42f4769494541022c4a32521ec45d6b0ed1931da51876937484ab0890cc478948b1129292204911745e82a62397a28c949666784c87115a3b45889b3245f4868b30a33255b49c1c419e978a33b42422a90d1669494313629c970b10b13250710722a2a6948ed14e5b817d4a45b97a2042dd0d49c4f49892d22a434a1a82564768fea58a18a8883a42a08a1a9a04f4bd5448ba862cc22e3899e9789e833d212624fc9795952ca6ac60cf49c13aa18cf4bc28d0d56c88a1e1154bca48978449da2424594d2221212044594d12154ca1932325271431029f89092f22a4449492a0ce8390f1530990ab19e40a4e0993b488847093902588c928c3784792a05519e4789788120e4fc649463b8c30478e6438448b58a33b4488ad0ed25433d1512128221c9d0cf5449f9160893b49fa8629c274558cf04446d06d4c48a91e2444a84a98604f274811cc33c33c891321da4384491e1628a859054c893b44c4b120e0ba9f8ee0ed224951925185f499066204cf2aa244379da25456867af62d6b695127e1da6484798621c8b14b0811cca71c424e888c9132156224c58c314e28ca296250d0f45c45c0ed23c7319208f1cd6b1390e625c330cf22d270b12ac53907047a2e2aca29672824fd0f2f42a68b86712e28c4394525a25e9394d10f5048884ea521da8a85184f17d2d617a6491129222255a4e21c8799e29cb34cccb)))))))))
(br 135
(br 96
(br 113
(k 0 0 0x0)
(br 101
(br 141
(k 9 23 0x1fc954449782c414e279924445289d21610a9992a9a93923210229c5444094b099214b117627a45822c9914a62a4203baa25d83183192d0634f48f15129cad84d53d2961dca30a326a254bb2c40952ec428e25bc88a6614e2641065291611e5898a08f254ad8c914e85a2e11e28c8583185886f4845194d594969392648c8752b218a5443aa7e4ac28d351191324086291627a27a51885a464aca1992bc8a513b2464bc22d350a314d4d5112720a74fc48c4cace1dc4589ca76a489aa5699812123a254bb2648588905d9324e8328ea2048309d13d2624cd830c64585286328c08f514cc95934a889352922d254495a9a11e9680ae1bd834f52107d0a310a9e898a5a5d83e93a5889182d8a34f41311bd231464c94e0a18c612c8f09528c459928b86540eab38de1fca712120c8b83789d4cc4fc2b9170c65185391205720c1f47f0c190619440820c95102a889e2424e8a89465889e916619520c393529ca888308345c928a516a9e94314356c2a4a1a66286186a888314318422e4795256c9988b9332ecb10a913d14e61923274544c90a1a422762465d9431e539058a6625c9c8999768c82d4999174c48c85da7a4e44f49742cbd)
(br 162
(k 9 24 0x1223186f2f485911042c7517a2a48f08591e3f83a82f48f18d153245d8c50b613c64a9618c4c5231bc2f4430d612a0c6548960ce3a91e08f29c7f10611e20cc317616a518b32c467842cc926a2f45d8cf1ec4d425a1346745c3b83e8921628886319e1d45988b24c1171312325483a89529a268dd23cb108b91e9a98f1160b39494cc9e9152160a745ca916a4798f1166482548f2f45710b1741625e8832b61629989319e3144584794e11e20c458972a45d8a31664fc990a914e0fe4c93b0b59112861d57d45c24c4447f2429e89e97a2622629e88ba220921e5210c91ba9a8518dd12654854885464b10589264e49a94123227a4c98a266192254185494c4ac9392820c28c8258dd2829a84ca228585e84d10a20c488930972824e4359111f43684cc8b94e22c9918d1174f4a304a94606745c932b4244b133c8114111926490848428d1927a4089533c1664c89695237415c5b05d90b45c5488106157c67899464484af93b05da321543e9325c549117121204b52c459448495a829c89093d2165448a9352921322e9391621431c5190418770fe5893916448441141254bd04ecb122e8c9352924b47527414309731485a460b118a8ba6649d1113d286648bd1430fe92893a561922f495aa2186564c4a5a25659caca6a11713a4ac42ab21ac62c4ccbd2fe53cb996311750c4cc5e8cf4d429d0b15917695962146baa320f226a9793d1469c8264624bd27253c48d652be4942c5171234453d0519632c40de5e87f13a315432824449aaa232618c28d432560a74f52333c45c9593b1411bd1548465)
(k 10 24 0xa922a0952a4b110b0a0a4a4741929396f0fa52ca48a095124692864b0223a15abea328b824cc52a2282a4ace22e544315814fc29d3913d04f474a9584810a58fe22cbd07d27e5bc968bd1944f4c9266314bc8852b24644cd39584c69691495444f56f0679335845d8c531a5a54313d4ec204650498a55844b84cd512550b2964b53506289914a1234f4b194b2c44746eaa223aa1ac227a2f56f19e2ec8aa421352c453c4549e93359c282588499522f6216b393929c2ce1e8dd0fa4e4814d423a14e42a6228c5cc24c588a74c445485a824a8648fa1252a26488ea6240858933465170a9131294628b50648fa589151dd6108a81d4a70c94d533132b08890793148b02945aa2a2642647d1ba50c4ec30c2a53548c28c930b52642625a5172953d585211492165e856426ab996259d4f1551414f49c94f0a0a2ea68990a90c362c2448b8da265491411414542c5192624e4bd4cc53c59d3558c4d43152f038a828ba9615218a4b99310b2f5430bd09aad29e91522e9084c48a90b2665846293d24e2e69aa2e5ec9c94305ea2a584a19391174d497a920bd2c49a86b12d4bc45ca3464186a88aca2a4f43b861b6e18a4f5174853b5bc8f0b310b29d2b09785eafa17a348aca5a9a834ac22644f41c410285ac2ac8a1a4e5e428c42d2525a4c81c543224264c545c2f5390998cf04cd6913345d351c44cd150b4a6a8588127e2161c4bd0c312324e9a8474bd25c9f9151fc62a821352ee56d7d022d4124c24e9c93230d61135272b7966a489e95225e2fa2eaa08b78855642ec42a3a0cf28d4345c9f88ba6a2a40cf4ec4f2f43590b0b2ac24b445cc68dd25a5f5490c316f45d590bea7650d3f13f2f430d352c51905a4950bb1665899931a16224a4aaea2b2465515f442d15041c7f4954b0a89355f48aa5e4e52b09a844820551524c333c4986194e2ec1464d47f4f45251508b92664cb193524a4bd2709716130c475152a42fa24a8b9414f4ac9152cc504c50b12c660c539732725b4ab8bb139159292146b7a32678594b79792b2679355844644c88126a584b30b11594554f05d314166ab88126a9ea762821329e95125e47424cb12b24d417d5a53d14b03893513c4995f25e4ed6f33c4d53f1666189e9515844d47d0970fa5d81c45d8b49512e6939935f458a2e28262a860a519e10214e549712725253d1551874f51d2b222e8aac22f4564a482824754352cdb96307f724cc8a1b12296505271615fcba94920e9e854a2abea46052ccf30c50c54a7a162498b30934542a5235f52b4849d)))
(br 97
(br 141
(k 10 23 0x16c1fca912e2f45184304a8892fa548dd04b2f4464435941625487908e564a5832912146348528b703611c20e54a6a26a4485e8892c45a42a595474294a34841495953b2ce4ac23a3225622423a225d84953525e4eca98dd1355242f5193024457b04b92a5a821c2197a4453905e8963742b45b20e408d1096a920a1106264a90a14d420cbd0570f4312525952f2494970419524d455484ac82b8a18fe9c8a496e1121a2b484843792f13d970b641890ace12e2993f05312e16148c4488727e2d88309190e08513c835ec246438812f68bb1607614ca32a41a29a84fd3507ac58b3ade4e4a98c63165b85494b26a9582794a1a22dc9a8a91023f94e117246b29250c59929682a2539529a820ca92862dc50d3f0a922e9a92b4c4254255351af0835eca9292544958a4a42888a88d289d2a49286326a5e96202796d2548b8bd272a19bb0951f49294911617f18f54d4313f6bc4599f15361c838bfb2e26ab793b20c2fe4194e286152a593f62c08729c20d3f25a549431212845b8a312e14e2644b8a124a318548790ea28c2f89705d18c5b92a12a4d52b22e23a2a65b854a6a458760a72a49c92525645c4ac9aa922542a93a17a2b24a8a705444d0fe9886f14629ca92da22e96925194bb4f444428c4a93d4d4928308379524ad4926217a4fc4184ba562149caa21524ed1908b0a721c5bcbb90716f65c272ddace10e959521740eca3023aa24d4952ec2224a91717aa184c41353d1451f45ed2d2a45e94324a1115a4b09512b2292408649529a86445e95229c92a32588a19671394bc9e8d10d128c4d49508317a50c959624749d4cc3460a95bd531514fd2128627e9c82a5590bd485191922862a417aa989fa7612ab185e93b5bc22543484648d196b2c6515310bd2429ca6a13f2f45289925a2a2a989aae26889c96d0bd6452b13f1592725444aa6a4c54d1af05d14e22d2b2da2a62c69593f4841815353d2da485350993444d4ad4451f)
(k 10 23 0x1331161070a92324bc8b1391171662b25ea324549ea761a24d420eb294f4fd6b0a926aa585e9391664b46891150c6551425c25ca710a4e43d88b1261351354cc8f892a8215317497a7225e4d426653962325511954522a1174c53d4ac1524b44ad3d2665048a8a28d14e44e55322232a4613d1312f42f53b0c645cb10951624ed331333442763453d2663584d52d2f615352c2662f545604b11533452b0b08fe3d85891222c292276908fe4649992b22e8a828d4b2f64ac9323c3440a51d49a8991623591f19ea58a906b1524642b4548239172cc54c891062968f8b6a2a23c8b4cc4542cc54854a2a4587605494e47c67a961fc33c22aa5a2e2725e854abe152b583f8d6998518b128a8c89622a3d85e84789991724c448a0a3e2c267a962c21ecb7af61510b15848fa962245b07654d4312103fa7aba899aa24e41611fd3f2de2cc2b48b47c28c4b91f2961ac458ea09eac2989530a4a7a9091909513d25c4797a588890a50fe4d4b0856a622728c99e17b4845e8b6a8a2925491922e8aa761a114b33c3023596247c2b44c8930ec548c0ac610747c8b54c2c48383395252c9294308623c4ba664542c69e8a5a86464549510b6a3e458465af4544d4a092511e35e83a660974cc2b4d2aa247c8a93d10d451195ed2b2042569e8a49612ae9ead29a85ba8a0fe6796f06b454af8beaa213548d531690fe5d48a92d2a29982dd1525a9d89784c91d1ac5e85ea6a07f07f0e4919592f44c90e28d390474b35042dc9c95913352445a6a0bd4e47f11c2a65e85241fc154bd4d4524b75a4408a4aea2ea8e93925aa0a8608128a8b847499a92b492d14909523a4ad3322c5bc92858976474a297a1334bd391c42242f417a38912a884bc9d887099a5e5e89da3a9a84b5352953903d9391c49ea860892f49c88a9461d4528fe0d64c84ed6f11212e99899a721549e8a0a2a2664ca926884f4a708b09da5e47c95a722649689ca2a438a492a2c4a902a4224bd544bb0fe27a5b45d95925e23a9a871292a589c87b02594624c4749e8f6a599e1773429e97525e26a6793915127a2cc5491750c292b0b4615265ca89750b14bc9caca1355457315113d1554f4ec296b795f2b216e2cc5bca32869d8aca8a282a990724a8f85b93b13d52c3d82685e92aa1a460bb3165482257d0a94e53b0a95cc52c9dac6152a8a2a10a1252dcaf9892ae5153d0b72ec4bc9d9524e454d1f17d4541495057d0bb2869d92328a67a56908ac8564bd33c64c9c8bb01bcbd2825daa29086b1462fa2f49ca5e2fa24233c92aca2cc2a52b2c419e90953054976a18a32568f89789d97a0a9176c89252c42f52b0ba1768b8589660a94bc8b0b31ac51a6628202f52f2e653d7d4fc51a761465252117d4ad154649d))
(br 133
(br 93
(k 8 22 0x11d2cc9d17a0b26a93523628a504499532868b895895a6615708946c6324624c4188da7223650ca4a7a26624d4b13d444a913507e4c4c980d2429aa3d892a862644e41554354c8b8264a89aa3294129259814a5ad332860ca5992359c2953d059a9648c418654e42244d4528caa093b2f48712b0652f48b91101f8970a9966b3a324442f53d29645cd506d1522725e9112328d88e93d036a3659ca18832460ecbd28a444a097511b5648b8492562cd491e411b20c4e8b314a49449a2e2a65e85e8a1a2e2cd35059a4a3752b041a6216610624ca91324e889092a488b84d44b8a98be5992b0e21f45b9171264ea82152889622d225a9580653c939152d259c2566a9430eca585714b4d5310b71314d4a192522ea88989432ceb78286b99aaa988bac20652649a9530f256545117041a2ea195729622eb392317a54d1b0459592d64cc4cd1122e8da9227416e2242248e8aa4e82f49d25c2653150495)
(k 10 24 0x131256444444951310f22c22a4bd92b2a6444950a992a3695e10c2b47f23c11e14c9c87b4ac358538952bcd513a0a78890ba54d170d62d695819895296a18588a72a41747b2bc4390229a2a49285390252c27a52d7129a2c53503b06b204992dc0de4f430a562645392e26612b0a545c5e8a61ec6789592e296578f20f227859d2b11b27655ca792b22a16a152b291529eb388ba961ec4b8a643823d3310c54c15253d530810a995243ab24543d94e2ce4b88f18c21c1024aca714c3387b16e45c930a6b0200a548d1296b185290604442953314ca71e43188306913918c5aca990a454a587b12e10c870a694e49852c8d92b17a3c95e2dc5d05289926652d1b0f615245c534a517a17a4189d03cace9987b1aa5385385e8a720c4ac6308358c18c431530f22991e0d62f43d83a814c8f2944187b0c92f4a70892644e8820b08c614a418f227853c315331e45143c87b2ae2752b25c0831aca2aae19c9989d1aa5fccf13b0ea2245a8af1322729596e0d794d25aa98a61ac9897313a22e8d87b12b25c2190e1522b65b8408f24989588311125aa985386a9491024184c8d518c4e9a213146ca694145c26a30268a364ac5ccaf4cc204931753d13125619c1596723614a12e478a91122742b86f1323548300e47523ca71530f66782a51b10e1ec2d48f05e92e2c28a94e1aa678c62b227a354d117a5d4b704385ba626a89d24c9522c1923c8870ea2f4c195326a2b22784b962116b3810e5894151488a2264a8a2a496858a324e5530b1282254972f616221d3513552c0baa99394f429c4b9350861ec45ace1310ce959192f468858a2e3284b419c5ba4a3284bb265fc51459cc194b28258a86058a32a99592622b29a9495349cade1620c94954908b92d4c4652a65049c8d15842643d84c8ea2f4af08704944723e1744949592755c55ca922c1f89e96e2a25d4ab9271594d42142f5274945653917f52c672860fa16e458338b71ac4f4af26a2b4488b110d5305325c16e078439222545884892e0af8634446704995e9c8b714e0dd18c8894b25c1aca5aae27a2925b94b22c5d0174b125c19c931221ac25c8b06b2dc435144649a824d170fa2823a89a92a12a93a3a045a2aa08c90358fa2f2a09322a452497054c535fcab88b8f653a7a1a223a9a9535b421c0be3389524c5795a0970de0c22e87d14e9e91915a588a49bab09020d604716e4ac6b2641544482a8459264a84f13212d017154992ce4ac9a84c8f63584c83a0e44f4968b7a2a4948e8254751323e96e12e22aa4883067132238b72c49ca8204b5570f6359324d4d1041ab22648b8bd16f5045b83393524d19274256ac8b788513a09e5884092e25a14e959528c97113329e49c458a74c450c9889d2765344454524a4b48e92a12d13a95a720408d60a2b8a4a2a4968959254445e53111160493a7a24e0f29c9192f4a5853c25ca724a958a79162869989597a52d6704ea4a1bc5389503690e458bd82b59c5453d12513924aa7a962b2445334d42862ea4a9674c44e87929625658a2e0d611229c8713a2962742781446b0a165d3d4e4264791430894f43c86b444d1354b3))
(br 93
(k 10 23 0x2ce8b93b2962862dc264b294d0fa548908f25444cc90a325884c9195645653904b48b2642c5171192cd4105d0a92c46ea6a04e53d48c4e53b4848b93313550412e3ba4a152a8850c958ba4d43b8a94c40a4ac8b14640ba1e49908b26a50833d2125c1dcb110cbd19488a8a0a4a3a43854a764ac0c229ca79521f492a6a22c5986b14612712528cb10f647452850c495272c455c6b146598438b10e42c47113322c628b7020d272c4388872f5410830475144ec9285ea864ac50c99a2e58858aea22c4cc4cd4359c292495432cc2cc6b13316651a3206b0b117a3882c8aa2dc4957513d4b45a51d52417443953224951230a517a4d48eae6246a088b01fa8214f13254a4622d8916145c928458d616e14f2822dc2924622c598a362450d170548a7aae2dc3d85893523a2dc772825d5890a94e45187e29eb9a760e24ba424e851812a9a8a728ca904751928c21d3524e5984649fad65e88e88e92d24a46488a6a22298a860ba2949a81e53d44429c53059531112adad63468ca2e12d50488a0e1592a44b49aa622325e87713122c4cd7b13d2cab885e8519529c89a86255926a598bd54c4fc9692a2622a659a820ba294968c524e162a8935135464a5a2e0964f42cc2cca753c2ae2ae3594ea984f553166a085489528c47d430a50c553c991432ea175171ba90a76058a86a085391626450d4f0954948b81989895245c41c8b2860662f4971072bc2f4a74cc17aa18860c52d6458a18ee2dc5888913113122c9287d1321e4951112829092616e2f43c89322e0f25488ba86298538dd15b34e55d2715107b55d351190fc29c5326624ac98889522825b460d331324ec8b89a9114954316d24a2da54a0e59a560f213b4d4b30970cf4d445c2253524e2dd310f24a84c8891b44d44b8551351122d2938b74c44d51d0f25e89f92b16e3149aa720968772c45e89306f4ad31037a7a2756106f5643c91d2a41172a4a0a7a1b48ea2207d12a15213153c9524e4c8b718950453c5b8de9e85498a27a538678e23752148cd513d183125222a98c5111265212622a24d5330c508ea42292629161425248e85290649462a860b1594710d5151165294508ee26462a621460fe1c4a5071116438991b450c5252313d4cd3545c20c5187b10e27a4c46360ca489145c8f88ea66162294889334d45a4a48aa12514e6a88b845aca224539251fc2aaa213345c919351c424288ada13f4448e88924608929d3514d5acb711113d26631888a429592a2b24f49086aaa21c45b8834e45641aa9da428c848d3123227a908530a323eb592b0a985ac4720c258ada464385313f05f4d43a9aa0fe5b83face4aca706249e93250c95a924d42463553d2a24d5211bc3b804d4f5232a65348c8c52640f43aa6a318564992422d64f443aa61aa5391613f2caac88909f885444872720794f52b14927a9a8d389aa464756711125a2b29a89f93227e6a94614910a2deaca2259c9504eaca2249189da5a58a6606f4f49a8295835444f5431210954f41bcb113d4d4ac89194a2b41d4b2a3a9889a853a3a33252a9227a50c50c91a425246255b123314990a71621620da288a112410e50c958fabe8a29aa2b51145ca9014545d332a58924627eb695324a266494a293912527654d3d50c8f8918b39491ba275392969a8928b58a4a662c44f4471129893516b5cca9aa22a60894d4b108213c3c94d1514ec4ed8314926aac89a89aab250d1f46454c4954309288354cc592b08950c24a4d4d1aa645814d1726a4eca7544b98b2a4647d212f51b)
(k 10 20 0x9d08b9522d98b15b16e6886b2a64fc24e2c46b2669a9210c589605516cd10fe2dc292998438908ea4c4a723e3444c95209aa82dda2e127524688b756c13545c479022c42d921152a18a78539a233cc783a8e259c3f93529a35824a6793d29a9a8b723e45c534a906b22e4845b06b56c4854315341c9513d1a22868b95b0d14547b52c4d425a989152b28b850d1722aa4852d3d2e653ca195712e4549ca4211f4d48aa7e9d8308474c395323e5392d29254814e989892a4b7939292464a1a6606d25a5492504c48123a262bc9691312a24fcb394b45ca704ab025454924a9e88883a86486d06d24622c8725a539522924a85494a99a6a0da2945a91112e1f41022dc246438b547426a549aa1872a51127225ca70bca22272539322953d484184a889192d06106915312c30a5a3a8888891f41d4311952661334f47d59456c4644195b055444a48991d429cd528aa6845c7d2946e9521234849d87f262c491707d50c3a8550c6bf9910ba494525174d4a88b54f48c8ad1ba4096206aa665388e84ecb72722648f9aa1b45a87d14a9e9a223e11645c4a95b23e2654b0544a196f14b2928b9254853d2b62428f89e14952c4c939344998688c20a747d192751b049d8329e54c4d4162a094d2224d52512a5253d0952246b05f454d254f49c93a1412c44652529e374d524c4bc49cc080f8b664cab8972c49c853cb12a55b0bd25a1265b8a98549aa296694c0a6a9e94e126093545910ba53c5a9391510b1254b6aca16e544a713d56d4508b1aa2424444d0a907b0b65b92a0b7504839431215b48c935514514204b707b16e6a94e8f84644092f51488a2a12a09c9465354b2c22a831a7622c11c2042b46a86a9174f49327608905c630b11946711504b2c4a314126a454205252724ea4e0a4a965544b27a1ac54c23a2389d56c8a8b115318c5054b49c2745b276978a982c240832539354a34ec54c4e52b1253544ed4519c5846aaf62c214e6aa5e058b429d92f05502a8ba97afa25eac89d8d624c2392527460cc58bd09912f0e49d15312f62c8b9aa4ac106519154ec2989785645a321462f42c4631162749da0e282222524428891a24e48b81942b4ac6330649c18c4395f26a24a2929a93152c45c9391f13a4fd5b12c45ca0a32a189a8194b12221d49c887132a284f4b109ca764ac21c8b29c4e42591105b2965888b23e23a4449ca2a5190204b28c5891105322d530af08216c5889505690e4592622429e518791120a316d5b23e06c24c2d85612602f2b65182b0a6538960a74d54b067093254518838f23748b02da2252c9a8dd232589aa18b2c49d2a53303db022f654d4b24224216240841c484855f4b093a11d2753909d16252d530a5926272ad93b14b1acd506a8a71ac3d92b604b7016c932dc31a860d614f1ac418972743553b2b693820ea0897a722a8a59412224c52711d56d331310588b6ad84e4a4a66a585188b88bab62d8205212729d94e14e9589093a54814116cb713295943131272a288e925222bd896ae224ab086a9a227613a95a6a2564b44e93554d1f1451a2146408a28d10c922254b1217a5049d09d14956d270be92b1a25baf629209552493945504ac94d15209d56cb10f6b084395b2561949d94d13a28a444c95b51548cb3))))))
(br 93
(br 136
(k 9 22 0x9589903b48b264a192b2469098a21cac8a312a1e4061a36aa89589f83894a2151b071132558af1969098a254ac8a32a428414212e45a420da132458874aca48908a345c2947746c1e44ca8a15a558509122362dc45c3c8c39754ac9088b1214fc2244851b54c99045c995648a951332a292a14254c9f83591a33c449512cc4549599916112b2148f9561332aca315722a4ac17c5714522c5b84a88716e28cab0c36ac10767c8510e32c51aa29e8998b0a7a32c4f4aba8664495a7e0634f451841d3d10e28a4c8b70b32a65189595639b0627e0e6a992b48448c988890a74f421d390a111a3b44c8a528c4f5570ed23e55c57456c874f52b12b18350c448959da4a88f8b995b4ac1121b4851969e84486928c3065194aa889e88b85dd512b2595951da47d3f14a2ad2146ca92d446c958548448548ee12e958992165582f8189564a84489f9522542f9450ae295530909494f4ad91f13f4c48b93304c8b75742a49504aab245d5113f48452a56152224534950e51b2d45996206d3529c91d0854ada95442cc95acaac93513145c15a51aba0a32b5910529464a8ae85389989a6452b27e099a3eb0aa2352255174f4134aa9625497503121ea7a548950ba0b31e47d18a2c28ea420b32462b412a9890711757441d3f4f448d591172c4a913d4e49a85888518a254ac87d484146564a926a8ca8a0872b48e88d2ea3880aa9e82a88d1e42aa9ea3a5a421cad0da05a1b55d09f85214e10e14a2e2ac3b94627e4ac5193d254589525d4893542a21e4b11210a95351b0588fa2422e84c966ba83e9aa12a3696d11a12a56858895a427681275441b4569528b9752726a8b304a8a93552128c3b4c5244718dd)
(k 10 28 0x17a246a68a694128c5690712352c48c659352a224d2b0999525748681124895255c2dc48ca94341752b0990ba1126597a5aa3602f50b2a21d54921a4fc9593546c28c4184189332c92a2e3984349b0a8a1a504a188dab23b886a7e1523992558452448c869172a4a08488399964d48691515226a838ad2f5450bd20e5e89727e2a42d52b0ad2449685496e17aa89351068d96109196e24c419274345792a20e20e0b74eca922e09943412a8b8aea46548a1a5642d1b03c9325e89fa4a5a8ca0992d4428a3126558b31c631212d45c1bc891352f4910b212a4c886ab210aa28488931064fc9a90d0cba2e22e2690b2b24d46f11709aa684b5170dc32e8b9352662665793f53c21627691a5a24625acba2e4fc4355d15e4c84c8892f4a9354b101ccb52f45b8a31562445494237462a624e416e314475590c52949186295928228d171450e65988ba6a1d44e4574a88b522e4d51b0b71591e4a8935236a2818620d5146c7b11b41c0e65b88311b24e3d93a28614e8d8b72ac0348f69aa362dd252f42dc928993b47194232c6a88684f4a546c0e25296e1a44ec41c9e86194a8d852aca089544ab22a8e84751b0b34eced0a554c14b4751b28a4b52313f11611f20d1b13a29c4d8a78e238c8a951041a76236a192b09948c46d3926a5b81e47311b1364d5432de48c48c9d2724545e4a8a1a6597a0a548c48c14a9189e8ae8be2951d2de47d1b11b22c969322a246d4305851d14a9185311b1c40e348c5951b2645097a9c84b0cb1bc4750708e996196a192b2a6498618919969a82363a84148c3783aa6a42846d3f3b4c50bca46574434aaa3645c46c1468b93f0de59c5cd572969889316608b94a9d8d1a6ab0845aa641c1bd43256a889d817c1949684f20c9912a9193513b13245820ca528623650d2306f2cc2943293f32c48cbd45c45c46ca58af13a32d2327e2629a8b715753ca7045d6926a5ddb926267d5d01ba4650caf93529e83a7a27e27e9a94f2568f9aa5488b84fc918972544ecbf95245d1b2921232dc4e8a8a36ab845d432f41469d84184e93f50c8d97a1652362f4a0a7a918a291b09b1665ea2e24627ab0a2a6584a9232ca13d48cbd2be8385e9530264bd5054323624c528b749447ca8a6a22e24c32e1e5170791bc0a48b8fa5942543899e22e0f2598b2b484943e92a5455904d16657447c7d0fe49c4e9322a249d0d11709907f5e5410939410f29ea4613a9a97a22e50c32d1b1324ac3122cd1748c1329eaca16120e9184e92d1668baf22762948baba47ca93544ecab88da8614a2f91516676962375210244b11bc2453514a196ac8909424e446cb718a06f2c487017cb109d236378b394a5e8504bd4e4498b704e93f16e1432de4ea822bc8d97a2768b8e34841225e9592b421d2d26446c46c62852a2e4d5211212144348d95a1964842b51b5641c4449622dca9086839ab22748728a16614a9d92d23645d21079117484bd10b11f07922ea8a425342941c452aa20ad5653f0932b26453111f4845b4b321ca913b09881bd67236a89522b24e89321c9c886aea5048904186112e10b1bc99274498890d1a423e85995a5342748504996653c928598c62652d08d8ee19659a1a0cba628b84ea661664c952589aa266314658b715a46c4ec6291b23e38c9aa420cb2cc8b9623580834fd1b13255c599152c4a687b0ad0ad24a534b1152ac89091529a67cc897515a5643596e4e4ed04c8529960993064853b2a410d4ec9933cd50564a922e5049c9672a64d4d528a2ac3ba6614d1124d4529522c51b1222847194637519))
(br 113
(k 0 0 0x0)
(br 87
(br 133
(k 9 22 0x13116a0854c54525a4544e43552b26a1ec07352d2513d354b3059aa6514478b7256a089291b45c4f5311ac16a989410cf22a2cc9a87b25a358911522089c89881acb349445892a7aa281ccb0a7228a9291e14a4c4a19232ba22e1cca90f62f51b125125075204b319152d530b3354790d509e90a23c168634e42152d22a12228a585390a923c584d51e4931251170631522551b4c4428831593545b89889528245c4c9265881660854e52b2a25049aa7a104488a9324a1059a4a2dc4e4489aa54c8d8a995617a0a98ed5653926420c4b4274678a917a9c9666a898852d311cc998832468d8f212d09927464a4a2ac3251b16a1332949191e1064c49196e0991024744788b4e40f5313544e5150ab2720732cc448928bd48d532fa1122f48e95326248d1b09d23a1329688f3547903255311eac8bd2ca474994e4a09310852dc2dcb516908356c2f52310a26a98a3612b25a428bd35424a4cd390b5474a089b26a4e8bea2a2ea7a1561522acb710a25a4c8488a9354950ab2a620c6a86aa862a415647a362624c88516e589a213633c3542ac6899e4a8354d116a324b30b71da5493512b12b19219e6aa722722664587308520c918a985596a4d9a2256a89350c90d104292b33cb888d1926aa7262cbe9612cc2dc9509906b0f264a8a2565251505399223c768c51152dca94f42a49a92b19233c4a8b50b5344584246319a2515152c51102a49592633c4d89297a45cb116622d19)
(k 10 26 0xf269c670515151aa08c8f2bd92733c8b13a05d3545b1191ad2f1350d6838951410c9a4e4bc648aa26a3181e52f23429ca90d50f28c8951271524f5210464bd18a2d4b12a64e41cc67826a2728399e2a4c187327a31aa64540863889a9aa20e4548f13245d333442dc6a8bd0a5292628a914c18c3984bc6333d212ac434928a8a0e194509192425989d17a1925689533c2f44bcc945453873153314589360548b15f4539a2324162a99213142a633cd119231453b160c560c8f0c519e4e43984a9666a807d2c48a939344ab27a1a22d49516b22c3442c4c527222c53aa699a2295819225a9603c820b165247b2a6678950d116525c478588861cc24a67a7a0864488385899e4e9560494853446499e4d833d493143f8588399a22224e5251172222a4628888ba3256d117514a4a6695a8610a56c54906054d2f20e29c3d9151aa1aa19c2d92b1191ac83a6624aa19921744a9212cc768b718a2c49309ca6a22c9886311a0552046a8538c61ac33c733248c94604890d10aa28a196a649390cf48421a648da4442d4950c922a5b86793513f15b0d68ba960d624e678b601fa2e938712645b8408b116e3182824e95b11109eada9f9322c4cf09509fada9e95b29c102678c62da8a8ed16e4d85b8f66889a89a8245251354e424468a622b45e8b52043452108d0c926c5e8e61353450d0a124e23448499354cf1522861024e49b1128888888d111111624c915219eb0a2a19e0b64d8d524e60c3584dab624e8a89911a2a49d0c907b1ac519213b44e4839590d511516c3599226450864a822a49882da22999661151155ac8b95b28c4787b16e3b433c5b9aa2f46297b1524184542f64d8268d524a50c792ccc913a25e434ad1432228b89516e484548b118a192769269180852949186326a68868a0e589390a1a6241c4b84c4b19534f415c62aa23983186b14cad89d0b528cab036aa25381a91114613218a444444b10b12622d43697718a56c52a2e0c69795629cd10bd464344c94cc2dc538f601626289145c4aa664941cc449a21acab0891fc2b6464ab2745390605d2426291905d444314b516e1ac3f8a59353248b0b10890b12ac3d9a20d6629330ab20c2ac8b0b70b128cb517a464649da16a2a42a42d4288752422a4d12c41311129e89720e5897a0bd2b628cd12741622682b8558d61fc1d8cb91ea48830bd29cc50c92223444b84f4c916a2f523123484ed26d1b))
(br 104
(k 9 24 0x33c5488f11f54c4548e93a13611f56c9d149224102a599ea189d89d14345c96a4e2628689d9532dc2946491112329c588730a71572c4631431628b88f95114315954421aa89315c48ea762a2ad8919528891d2764c4a718cc78a50ee47c4e84e87e4fd3d0a91514f45445492d1490a950ca52c43d96d14b2751728c0c6b885385248ea622a4ac9074ec4e8a5222519160f647c479512f4324c546c25c18ca1a2245c62a562224ec5dd711312b21ec9d9774f44451f0a72942dc29d3b2f42c51707b0a528c9d0a3474444589532ee41cc512f06707127a998ada3688888aa6262a187314311a33c9988a952315070539154f4678f616329c254890d65ba56558888891562749d821c8d08118c5489b0a583588b2348a88920424e5293a50c54a662664e4a19110f6398a0a1a518678538cf4452b12b0cf4cc8a91f41cb306311b0c6398872de14aa9823d251170c622c2f4732a6162528574632b24e52346c1cc4795f0f221d110732221634c48f0734556f08713b17a8d9152749b19e2662661591629991e14ca1a2254c29c88a720a94c51b1431cc31646ca892d58c279152724947b0530e65b95603388b4447b0ab4f4a59392de1111cd532cd0b)
(br 100
(k 10 22 0x1310938a35244ec4c5732168b996216b18a68bd27a3b483a860198a31dc45ca90c522c2c495111272c2896af659c5344451714aae81997a18a4c48893924a50c3f88665a661111628b88b98a50cc303389ea5a15254428ca512331453a2e6587b1163b44742de54448cc545ca499605d4cb08b31433cb145c839394c53313f22e929021621168b8ed26c09898a408a545c4a8b323e3b4c358430c13b23a494a199648d170c34c44c50b272478b30b34fc5e8ca4ac30c2cd2b2d614e4589b076a4626c4591e16e2469284c9662b416639a2285822e51a4614e59823d1130c650538ad0c25983988b2a26786794647c588c32055312d22a42c989391432a45e830d2b1da14c538632a6458858f60b11dc18c9195222a2c429d1725422d390318fe4f4bd32c45c21d1518651864ca099648c8f89e92314e5c49fa7a2b452cbd2ba2464ad6532c4aca194b5f418aaea82988538b311e2dc3587b12522d0b1490c545ca08b323e618468bd2623144c48b4e4292518ad2ae266988a592f17a28cb39994e430cb74548108b861a5e2dc48ca34c4b088aab210a2645b939262a081f49e951494cb1940a32860fa23d2345cb193f32c4585488b30c29cb30b316285a2213325422d11099830895222859432cc9587b0fe4c84c8b325c53831453916478988c32dc30c549460b122e2550b14d4543d8bd2b20d6599362622164b4af93327a56458899a5e52d4929a5045445889999e282858214cf50d170c52669f88a8a594e28258a56658e6a28a085ac22c4fd414ed1f20e4bc5889c9da1394ed1530c4554905fd15292619274c420e454a3051a0ea095715a136978a694123e282839861462dc61a6291857d4914b314246629621174bc9191d1755c452d4d1570a74c56114d5653d13d152575830b111d13d2764b58915d57c48d274c5791231464f426c29c62a7a2c55d50422c6292b0791469ea7214913d4c53b0a327a9383998ab784b54911655c9e9071895349f891a5e246a589ea4e25e9c828c59a769889d92325e2544c49798a95a2a65a1a05eaa23b425d6123e24441c869624d84d94e14e42c7b1730c524a919432a24cc2542e9334742c45348b943584a8a5a6585393913d0352c4a195247ca31490a94b44492521a45cc315105489b32c388e648c544a30950a693d6845453334a41c45d4525a266a49521529590d2c44f4979232dc1021cd17272244868bd2244ec26d170658b12a5491021b455c5fc652926189e861b121364b4aea468684d8c34acc5051aba5c51f0244950ba5e8b10ac8a732c4da2e85a620fa27a8f8a719612e62829c2f92a3151708b98a3680732c4cb4f49984d8b114e32cc513d22c1869fa3e5481c4a50c610c3d86d12a2dc8f88928c2550b4451b)
(k 10 22 0x50c4c8a886e94950cad91f08f3151b1174cc9289ea4609b1521e4bd0bd08d97aa489512e4c92b42c428a191b41c4accf0952dc13f46ca90d60a8a365ba1a26c5593328c4cc19c45c6306748c9508f10c0858baac96b45c4d8a716e3988d8fe14a5189591b4fc23414961c8d45c9f842c62a2e55c9eaba374810ac851aa2409731322540ee4c95919e91a1a0a289a4f4468dd1cc12c5b8c622e918a18a524616e5345391aa48455172a25746e88ba9a518a295915946d3f11514d5450d06ea562b28b9232664f4a4aca548338c190b1cc218398fe1224f533055912234a706f14e918558958e65c4204858c62a242d430891520f24ca7a2165152323cbd32c276af8c52a201f2364a8593129589691b156434990f21432346595d27a5849289508117450d2313226d17040a2e21a45d4d22a1025594514548c43491a5a2369795214d5444bc1cc712243486114341c3c8a905d07950c4695d1524c97a6184f48a89da8247ca31da2944f4bd18a17a4585291517a24622a5e8c4ac628ca189908b3145299647c474629563b4a905e8a723e548549323b4a0a56246629021848b895152524359590fe1524488f84ea2a5e83f8a10d6274a50a913d2462dca095323e629320811c4cf115246769861151965489b2442f44ec25e45d3127e3184d8e614e9186b23e3b4594c546c2362b88da922649290728657ca30ab33c25e25aa194114a41c6eaa22820b75c452a869e813d504aca865593b0fe6784bc73163564a093b45445c1c43190227a2b2374b0aa25944c9520a54ed271312a2a18869410894eccf28c14a9e9790a95944f52728227a16e1fd653140fea197a16eac8a199e9199616511e3b40b2174cb1baac85248f5e423c790fa314374a107d1da449022641da4285507f112236478b241c1fc2e93228634833c591322a2bc89e1151fca18cf2a2a484792e4a826d1520e264678a0a3e0dd23d512f446c204868731566595720e22a9791f2a4c32c432c768ac99e59a4207b12a4acb71170c54acc32162cc1212054533c14932cab10229a37476aea2925b832c5456133c28655af22344d8a8a2a2dc13cc54bc9c88590e14e33ca195123e46c628891ba16e76a424886184ad2112130c2149512115633ca6996062a7ab28ed1852344da2e44840b320f208a26c61a2e12530c1cccb1ba40854c349862dc3748d99612132ca992310e26c4491b11e2dc672555904488d0c65cc2663991e48c33c4494626ca9a2e18a8d8454aea2e25c4d91b12a6190b06195629a30c712161864d8b704aa36659534ac12b24628c771868b91b122186408f227a4ac4d86795646d21524b117503b4b72ac42c8b12e06719e4598a2fa6582c49518a33cc34ac08f4ac8b1962aca192f1461da8d96f4e413630d1b2c254c51a7e0ab33cb308599ea285d52708d24e5889b2be29222c5bd45302628ed45c47c272628b312a5c45b88912547d3d0cf09b1fc6d14324633c59a3a2ba5885b9da909321491494ac9091d15b13cc50f225476818cb114a14a3b51f28c918a89392424ac918a726c2ac314292254ab16e58a563b43f96f07f58422d450398ac96727aa68a314a559310b119c9fa860672ac9b09b48c1123223f92a27abf860c9c92f22ebf98a22e4cccb96f1452bacca928d98613911b22c5149b314ac89542c47cb315f0b718c8b89195102a25291eb0831852a2e2651b4f45bcb091a12317d452c42045344d962628488458a7a2e478732568a825d45236236514b11668584d8a89071074c41e419d2b454b10279628583384f12e628988c5584455212accb2a511)))))))
(br 138
(br 90
(br 116
(k 9 20 0x9143442c478d61160fe0714349d2346183f8a31b44a93a244308a10b6a7e4f9272425ba5216e2749f8a90911fd6509515609a548b302bd0d1165b91716626665a525f45456522426ca885188b2dd5905b89f09116e468a14a4be9591744ac4ac2a51b0711868692113e3f8b302f98632c8908b15255832c608e24e85b84793e4ac27d1b11b2a41c4ab09d2cd652941a4468c12422cc5489f1292dca714b0c34fc939330c345c45d1b15e25660886917065a1a1f53f25a065a6649c4b91e4fc5951b28a4354911715629230d1b07d4fc10a21d3f32a868a48b728c4bab25481acb722e236958579361365f8ab27cb11331514a4ae93d3321331fc49d175bc49d3f13d24ebe88bac223e2fc5252b46c4cd450a92362250b11729c2bc3e84ac8f236514a909f96e4f85d0b74f4b14441fc43447d1b0d64882b94927aa88c12220ae9f82b8af15a9581c50d2245a4524afa7e46c5188d13327e46c23d271468b84a48d962236488b4a4e9589585ba5288849d2b3049512b08d1162945388692a4fc11a9491b45d7109389545d110a7111254868a21846d12910d2224488690b29c4a5452ccc9)
(br 153
(k 10 26 0x524948479922ce9493d3444a52b129284aca4a1a246d3928238408f5649ba5629e9e84a97e3741a2479770de24454a928885e8578949111025f9a23848b92b27a83a164849788384aa2245c9781644449e95b2a51b13105496288a56574234162a6a22a498a2229085751111a488e105892a21621631416c42caf2c51b24e479212960a492942c9591e9288891f2969c8949114bc51c0732c57d42c4bc670a4962d0858ad62a45281f47144470a0e68815258b125eca09392423449295f04aa0e46c9c93d092838a3647962858e125e5e95648c11133c979250ed4848513a4a414b27494a1660cb392127a57c9786322225c939a25984acc914252c224678bf1425991b0c918a548ab2b4236988256389174a4a08b314a3149c8852428384ac732ae0a919d2130e46c1ccbca7e11629855895a16315070288a523a2be559523746788d2420de508256338a9254b11c4244b34442220574a44451b21c76952224a089d14233c5595a384bb0112459a24e426e116a597a19eb785ad3728e26e888a513a62cd10bf46c58a9208ea6e9e931162564564b394d162a2a560a5524294ac96b4c51742c7098211a18a3249793923c2b49c90a11e908b68c924283864a2226e2728d96d2be4bc9290715a50846c810fe18445c9783f8c546d11272236988c911125e2fc568589924c44aa0e2521cc559372361f8978ad17e254988c91240ad9692c25751b5ec17ebda2e625110b13244455713f4bc10288a0e4e48512f06741d212a42c28b982618db0c122211757c649492c445c5985998212352c45a422ac2c4bb49c2924bcb10af9928893923413a2766787f162938ab2366885884580f20e9760fe45af622eaf9272ce8884111b184224810c328446c5d95f27e9893911114a2844f8812fc5bcad91f25e68c3093f27218946c9c94e11b445490ad30c599920c90890435249894a8d88d94e27e43856ca48fa58847c892ac4a4b33442f6272b19072ec979ab27652c58c769169095236c7094619213a46c4a41863256d45c5197b2345e8db2c4888c106d92208d0ce23cab0fe4a4528bb1465886d8b322e4a4c90331561fc298b30c436cab99d15a494b592f2f24a49d0b30a523c4ac7f3043040726787f3246d9169385acb127653c8b90724a2569488d9295242c491060ade33c8ba822cc9c8ac8598a494145c23d592564a9921672cd110cf0c1504959391174c488a7a8584acc90d212929d172422ac117236b792f29e4fc9587f1dcb13142c225633921276c38be8492ca5356317b0db1e48ba5e14a4bc4688f14e458525294b43f88885352d42c979871b64844c411a2f48f0de3c84785e8de45845b0e8b8479170fe9385250b16622c524a6a0e36d635bc1462c49489d89108d444618ab14a16d0fa47962a485897a22e97ade4ad1b0bd17b2341fc519622da25ca50693153f2a4cb)
(br 145
(k 10 23 0x1664d8ad11e2dc0fe478a924a2220d65b92915a15a6285b9295b53f0c912e338c11c26186089b42c294338162908910dab685498a5049ca7e1290bd23c97162648c1097444cb0c30c311e4343892e2dc858b31cc6d811727486b326884e91727633d213562a4468b70d121a9682dd2d0f2948949453243449c8588ad9a2494bd87910d3249ca92444285211b6ab84ed213044e4282648b117e2a46782c50d1525b8a09391375248e83596e204d10d113e6083d82a47f12a2249b19e88af64a416e0e265a92344929610b09966752125e242608908c109f1ec6594b2764a4b0a72b68db4fc252548222bd8920cc5094b1394ec468cb15c29a4e4575b412f624409a22529089f2dc2944e52929a1864dc4dc9b0e623c94a223685b890a7632c46890952208548492ce2c42a4b699629a9d8b0a722c2444d107b0b662c4d96e24260a9236d631c25189292f0b32b4888c10b6ace484a5894a1a5b8c504f96e1a2928aba223050b08d0b6a9a4a4679463153f1c236caf05ea522848e8a504ad2927ea495d14932cd0962252a096b2721ec4285fc4a94f0a532ca90f22742f4a10a928c2dc9b054a92588db8b18b6a521ec594a35242751d58462a4211a284ad0b74946246288b89f82f8a116e53ca91b64a4c490b4dc5ec858f22b89fb0e11d0ae26e9f9522cc368db18a15226c3b88631242d291cd111c25d8648948770588d1534909463243d96e1a22ec9b09496e858b3033d4b2b62f49d94d26ea48891173248598217a29446861c066b093a4fc518c5484b10b36b4485410a2a92608a5b3e23a24258a7a3244349ea9a5accb1b60c15e4548db192978e11370c1a7e13e9086495e4d94f0d128a2fc4790a242378c189b92158c9fac222e57460d7d094a924dd4d15d32c769624bc6da2293823a13d28c8918aa685ec9b312474c90892042f6358bf2f4859a231249ca927e5c4578bd12a2b49b09f1365b85492216285857833a7e448912dc2f86f0a327c858518912fc29a588928bf0de2f4528b393e0e24e48e89f192bf9360a698a0bd10c9296213e3593607927d0b14e3991e688388a3027d3f26c5f82e98a11e27e5b8c5216649a222e408f6a485b90b0952c4cb05e8955244f8d10d12dc6298209b0a905894d23c1a4b717f52c9b0bd1ec408c18bf13a8ea92688cb58405fd2d22e4ec9f8e21625187b10216265a9230497992285590a9102304c305897f13e688689921492c4a905489f3444686896e324a3149058a92b3a160d128c7b05fa2e61842c5b962928938d114942cbd16117a49445cb132c16549c60cb0ada24e64a929fa521622ce15a28c58afe2fd49142494bb0a90d127a4fd6732e15b2a459d175ec4697d17d49c50829ca49521ac1ac588a7344b705ec528b12a44aace5f43244914206329a2bcb114e1624f9a208559c23d1725e4fc2a44f95a62819c3e88f344ac8bf0348891f4b10d1574b726c18c4a8b708f45c9399613d17e564ae93621c9482ce344aeafe64c5b93663c578bf5250b04d8fe29c4488112a42c1cc4b8671461e48589509b2fc979a23d84f445cbf07f51ca92ae5742f654a7e4bcc30938ee18f2ba3f8ac93d26e9f9525da223851b)
(br 97
(k 9 21 0x45c5492f13f13724a2a445cb1484a695713f41c04db0654a7e2cd294ec2c422c08947ca343459858c4494621a9f8c545c4348b8fe55d3b32488823e41d212ae152949161da41c4dd110b7296949761112ec8389b2965348889d0ce4944da7e52cab91f2dc978cb11e5888f93f3240c922246a0e20e32cc50c61625487f17652c974ac4fc254588b696115a4945ea7e9497b0b112b262ac97d14a8b8acaba22e0b7962378408b11fc4785494d4fc534bd15945d295241624a8c505ba3e4746287f151352a6aa2cc895b0e9e9b925e11d5f48f98756426e32d832e2d29294fca911f17d4fcb497b5740a34dc9e8bf13d3149892b05698a979520a918abd94218a2c55145c32c1a4588b796e545370a94a42c53105496295a92888b088543421c08919554462a6e5549794b4fc05f1fcd1a225f93114b25e4dc9891f4ac5e9524353919702a49b1592525698a28c5b8950c5225312f610211647ca912e0811e41e4a91fc5185b92a29225e5b939225510569023082dc9525205a548a4a1a5883f8569522c44f48b84f45f12e28ca925e4a84598a889928d88d86849589d45c294bd16e1492225b9412549088d9963f89591b5b42f48b89ca429d95f304708db)
(br 109
(k 0 0 0x0)
(br 89
(k 7 13 0x988a9136869294ac49c549029390d0cb4a48396152ca09211212ec22e9485d9228889592928441cd1057886a0e6492712521425ccb14214909d4954b27a49cd11274444a45097685812e35857916224b792742c13e8593a32cc1)
(br 81
(k 10 29 0x16327e5492115a4e4a68c91824944088b13e3453b2d667cbd95b26e5bca5890a3e090aae204b58d11923053b49c1769da2e117116204ae89f2924353b222344ab25e23a0528ed4851715922e5494d2c452c8395b0c6a093925221a24a8b893ae62769b844b0629a55d63093a2e97854a0e6481923ba2e14a45982444cb1310b145c868989da0712c42b6695174c4b28b3951276b884dd174448f88ba5e276a69922229c82c4a90953245b89f2f2948949421555e4a484dcbeb2a318a5111252a684b4c9149534be91115b27c528888f68b8295175ac2dc8f8a50b1444ab0c914916e588b6b7631294a7668816244449c6356d172da14e5b98209f8870632dca91025251103f94a5f84699627c86898876a1a1492945b9522bc4083b93e2922bc524a9444b109f9525ad390b7272444939822a222e4449489549c5889488885311643863162262868474ad93f10d1716e0328fe9f87e27e8f92f0568658da136528b71fc8f92f117434570712722b48b90d184a9093a1a0d24a91f13b2dc89038a2e32c3f8b11362546b05553f22e3f85311e32a8693e6484087f023d3b2224e47f25e434c907d4a41122549295b312524a89924bc5589fa52a683249f1120fe408ab4744fc8f8a888e84da924e53b1fc225310af4bc2248e95b07e24e8b92f1ac29a3fa2215e5594a0fe5449c92911d27c9d129222534b68b712903b26c5d08943416ea48fa2d21f45a4ada2e25d2710d2225496268b0626216e5242dc58a62548951310e28b85884fca94c4cb0812fc11a4084c47f0e223c1c41fc810c24fc1fa2e27e9791f2a42bc3f89b1ac2bc4789b22445c4a52d2c415a9f92911e45c9f32445c5244c49f94d25e47d3b32476951434252306a494d2d6434448bb1da2aca912d26eb89614e44a4a111723a13e1fc8f95d11653427d27324b686496e4e4c100da548bf15e4753f4dc1529baaa29ab88ab25e4a4555310545372a53905b9522fd490c127d110b116923a11f5348ea762c22244ec8b8bf5341842093a0fa274b15245e52f26215627e9da72528584318ab4749c9020fe4745d00e2beaa24949c85d0fa684811362a5290a4a7604f95249d49474979691274c42bc8b8a68fe22e2249d94d4744ecae94d0c653831962a88a68a6aa24e492a52648588589521ac4bd2714e88847ca5a9a4741fc9dace0a91fca5a522fc1f4a4962036912a691d0894a52f06b23e0bcb78a59671fc2a52f29c23e4486d23a2729792914e8896e68b460bb2d623e8888b1561628b8bf0a48bb444a51da548810445292c49c8811164490d13e08d23c0fe0e20ae5394911723c4303f94e1491f54453429c47a2ec488b83fa92bd95211e4e48f84791f136538af22c5ec578d611e49c8889b2f6448a88a92544c44ed274341172a445d49624bd88baa24a48885d2c41fc9f324508565510952a227cc9031a4e8893908ea225257b2da608a48b78bf064a9a8b8538348c91c51d09ba2e4083889b2c40712057d29a94aa222e888a887b1561624089f25e3181c45891e2fc9793f25211e4083593e18c2947f0a56b4a2ada25e276b8808b4ec7f2b62925894a22e5f89f23e4bd4d0b15ac2244f96b12a8e9290691171c494863162254c906929ca908ea2e27e3068ea760ba474b59924c4978544711929485093744527345731c28d80a941cbb4ec38517222324609270949172825885ac5492725224ea6a2e2528399214a3b5210529166091132c688a6a3e4bd93)
(k 10 26 0x1874acbb15f49c8b93f19647c1574452b5ac1762ac23e5596227c2ac974ac8b96f17e8389fa5e0ab4acaf0468b119249ccb036214e58649075ac5782c43320e5d84b0939963847b058a4e256485072aca693952c1fc628bf17613d17e5d85496245c4f8810951526482a4c52ad1108891a21c4fc9589392b5242a52921a5889497a2229c84d90d12f25417c8b324cb0711622acd1038ace45c6588b1924fc5da0e1363249388d12f4440f24d98a21c5f8889162845d8f63851b05ac3445d11a1624f86f02eb062246326c2547b11131422cbf14e8d82f51b0315312c49394729647451c8d2725483188da5612746d170ce5ac46d4b07b22c4b9924841625492b12a22c3d96b444cb20e4782426594918aa591b11b14e2749b8af4ac29a6592715e1fd171023444f9821371114ad572de0c12c5270589572569399628e1769ea722ae1955252922e434989392d61513442224a96b0b145d4916b162988a6a729b85ad3722243894ab28d85bc29d1b0c1534305391c22a44b9160a22f4a69292721a23d9362ac5da9617f52c4a51b0bb4ac22d3941d0b04354d49c8f9172c24449784dc408b713623c4dd212ce23e9e898ab2888ad1821564eccb14d5149c90d0bea2e2b465a5208895e55a5e95825295a222224e47f094a5659c8b09523c2bc4a95a2525349693b2724b8345112de4a4868ad49c5f88b9573050b09b1a22228583484f8c94ac5e89da1a06f11147cb71922bc4f9a21a2858538af0fe8b81fcd11ec7692a18218222cbd09b27220422cc112a13e5bd3d0ce47c42caf32421a65a5e3c82a51122e2221744448915e252629a23b4ab05ba225d8e10ed11a0b628e2928883e98a4d84d92e1a2204af0fe4788502b90a5d81a4d1092224ae88109b254548ed2dc5248896f2ba3b4cb07915229a8692b10d0f22351710a648e10bd304b146c16b32c524a09924a41965d87b1429089395634417a6598247c8ba9613d31649d5f29e9b8c914e2dc3f89f07f26c4093f11e25d1119630483865846a2294852458a2223c60a2e2ae97a560e116e4bcab2bc2542f4a90658f20cb5bc4789f0fe06c9518a648ab05e82ac5d1522dd114f40f64d893a224a92934418cc10209525d8e10948fe07115e45c6491e2222e847ad62d68385bc8b92b13e3891f20e1988889f0894a4b726c444850851a24c4ab18217a4a44a92f256434cb1c25884d8bd045cb12724d8661ec7097e8d89c92d083a9653c46d6711b25a9e896a2e2ec790444af2ae9e8974ac22c41c2bd112363c8dd1962088da5225223655cc912b3047082152b44495052c8b2bc558b70fe12a5d84acaf2969e8cb13c2523251b13d3047091149c0a5a2e3893d07159cb68c546c1c50712a29c20e3f9762362ecb710a12b444a495604f49c9696715d46c53d2b32c49cc12c50b1cd63))))))))
(br 96
(br 141
(k 10 24 0xbe9275ac24e5344e916444b6aba48c2722748b246324b715913a8c82b53b4cca305d04594648c3b106274cb1470fe494589191674cc4cc295255b44ccc514c314a71c22ae21651422d572461372ae59ca728d6b17625a5356f4ec7f246374464750fa2245891128c2e6464831ba4b49187342c29c889760a314e648519622ed455740ea106538a53249194d0fa2ed790c91462544e91d0568f22944aaba1f461c3e88313a589961921674eca314a2ec3250b0ae95a2169693d5643254d08729a2945896d27a15a64a22998ab88b18f1a322c20c4dccb0835fcadaf60c651c8894d0e62755713704c56c9d987296278bf8ee3f90730c46455c24e5194a45851af613e48ca728a2a222c116555510fa5197b44429c889311ba5888e8ada2252428d191964c5330b9aba3742eeb991f1ba539930568fec19230375492224757b4cc5899214927a5dcc90bfaca564ae94d2fa4dd5112f4643e89d03a57b4744c53d13a2323e8bb2945f4aa83faf628c27a9b9315dc12a4296e27a8fa2209a4756d14d2fe27a554b29612e24eca488ca9abd8e934a544b68c9262589863853f2a41924f50b2a229a098916b589ea665758909e94b42cc9045ad6495510bb2dc3249ea4ea4811d29ac49591fd4930c708ae863ccb18f0ee5d8a71a331e618bf92767c525592c463c8704954932c9f0a3a92458515476142ba5ccbb2c64cc2ec8b0b142d671574bd1904a9964f44dc9989992532c45861a762fa85899a5e49cb3a322ce9c8e15ec2c627241a162925d83855d32c192a4a462726192f5c413930c55c3f9452ba548715449986185f4aea461869d9335641dd4d0cb22c30d2f2ce8c821c28a322662669188fa764c55912a52c5653927a5d85da4e2dc70a7e5e812a5793f11e2042ec7309f9764588f8735cc4f83998f13e65a2216b29cae9af0af27e9998f4744cc658659111c29f98f23ea3832c88aba9785385492e27a4584bab63465d89e8b10a51923844c51d1554445ea7e27a445371fc62d1f08f51455c2a474a3a4652f04fd1123a5488fada23d3330d2b13315e2c4ad8998fe5149b84f8e652c05fa963a9461bc5888128a42ca904a8a528c9e94517a60c8e8474a95ac85aa21551714eca696f16251851a8a58c85a4e0ea0732a49f91d544c307f1495bca2820cbd2b23248e9735441d4a281928e8b221c27e2bc419921d5770168fe1c43a83a9965288eac231258aa212d5459728c176588beaca58c5e8a49969381fc4f54520c5d8a494533e0c25f8b79969984592717ab1a1614628a1462c53f2665484191e4bcc34c4bd85189b95a18928c2f63121f4a315ebb8b396214a5f4854f4266518895341f4a68268ea294cb0b12ec4dc28ac195920cae92b292a881862baa25244795a5485187d29a1515244595a29a65a4e8885890b27e5ec56d3d17b27a14a3faa20a31fd2710b15149cc93a432c27c4cc8b05490e5da2210b27d1d102628e145c16e9e84cc289522244e9390fa2845b85d4742dc4a9460a32dc8108892a4f81fc8316e59ca5963266858a492f04d11729aa493114d44435946146474889a51429c90b2941e42924cca5a164e427d6722c978b72f4d1)
(br 113
(k 10 24 0xe113d1fc62825cc314922c2a470a6659c5394f4ac8c85193d29231428d1912e53c5da762769081c299abe524b394f2da4eca88c54748894124a4dc3142bc52cbb59c554968b329e67c959492724ec314578e125c21c9d8b3867242254bb16e30c578270972ce4794f166bf8618b718aa585d97eab8a78e14cc4cc908bf4dc25652c2dcc31062428c8fe12a46414e8c97a1865b85ba4a5d82d93b2324b83e97e2bc5c4c51c29fa4617f1263f87316e276494a30619511163f89f9222cc1fc670a0a9a4e40feafa4a2a4a352c4849d92514b22c3584954128c970929462cc62c8b18a4fd33090a763d88c82a56327623aa583e96e07e929463144fc59a66b58b594b0770a92d64aa66958545410a95ac5b867496a820a322c548c516e1856b4fc5ad5d12b116b1843852c3f10e5185199e10e5983c98a4dd330a596e92af611613b30c30d3320c6449d96b0c54cc6f13309ead6418be11610e61921146bf85493b2be16ea693325422c1fc1fca916e618a32f6b684cd5f494bb47c53c2dd23266296a895f18a46451499ad61ec9d82f523296958a305691610e1069992b29e24c9095214128d1908b3145ba3e978518b1a6e53c5d92b15b039a5626651abe5bc45857c749252fead9634fc9193b1fc4fc4ec57cbb11624c7f11e284598c60e94fc9794f2464cc6244cd6f14669424c518bf312b199709ba7ea89160a3116ad89614e95828d4d4ec13a5e87510e444529765489d9332c64bcb788f19e20449822cbf19e9f98a3851712515b2762825f54b0de2dc6493b15a4a8a5b062fa5fa9a29aea8a593b70c910f222eb08b993b16528257c6497d52c24a5054b17a17ecfa9aa2856ca297e4ad11085048d4122e3f91f2fc9d856cbf4944dd1116116ea281fd6109316ea695f23a66c9d92352d7b12324a0c89492fe5d5415ec428ad86f45c5049da4a2c2a28fe9e83e92b23a4ec8b9d2022d792454b0458a29251ad4b08b56d4f2324f4166a2a4658c2453b4bc2a24f4a4856a9a584a583ea465954f0a592d53c8c93b13b4dc4ed3d292ae852d371162549e9492564447f0a48a48d62ed830966cc3d82dc97ac2b182f54925e9193b0ae93b2fd191a315e9ba822825d452d3b14b4bc192a69414f45ecbf0815852555c4ac18c3f1922cc2cc5d8970b3324678ce2941522bc59a7a2982bc950a59426791e12b2bc5986364c2cc6794b276978528c93a53303792b2bc4588f19e12313a4bcbd5f41bc6796d12e05d33d7d26e508bf18b18752c508772f623a4b89d22e15e494bf12f48c2bd2b24c2ba67a22126548498851222543e897276274679020bd2543184988b2221ec408ea45c9d9660d62cc378830e658c3d8bb0b34949596e908968308ba4745691711615a3481c44583f1745856513b4941fd1707d2a4a504e80a4083123d86b316528bb296534470409161163d91712505945d3b11711ccf03e8f612c5d8e63845047083ea9a5b82549b96333c928770bda9622c5045d1d47091711d25e444a694b56c9328d27)
(br 155
(k 10 29 0x308f629c708951a20f6ada462d6a48aba762f61671c2474d4aae9d89f24a3452113b45c4fca49214cca329622c9585393b26624e1f48e8c4a669094f2a2524a38a7ac64fc52565584b594d0792aa284b184a8a10e63e8ad4442c68893f56c59d4b1214ec709521521172a48f890a4e9991624e142255110ca3852b0458a916e888c49492225894122e3841941d4a953489029453a4653ca924a504958e14e40a4a9a2749d9332c4a92565051909993a464ad892a7613a13a8ca460ae9c94b256057a42338938de0af19c6312360c48d632965ac2992b149174a38578f61224ac9e8832dc732f4bb08ca7e524116999512921eca5a2e22e9d88ba5613b1c22924a8a91fd2308ba7638447c4cd3f0fe548294a934423e5488ba76459462922f62fe47d172965493b1114ac318549162424ad3906325648cbd2a23844842c49595222d192ecc3093864a7e2465188b27c1334649f19e1a4b891d1c2445211234e406548d3f25623c938ad1162ec6312b1272769092352417652cc51c28b824e90a9227e48cc91c24a84cc9f94627e9e8b124e0c69095b0a324e9d893a964bc49cae9334ac464c31c22423122b4a6a224c4629a52564ec7095108b1c2a58279768b9521861fcb189da4e292504a387f4cc958e12321331fc93a465e9961270d155cb5a9245c4641cc9381ccae9765aca908b27d490bf27a688b5a5645d7303f9452ba4ac8b89122c5f8b11765784a8b115ec98648bb52c5bc3452713e1273444894b2bc64c5254b45c5cd2b08b22e4acbb24c17a9385e91927212a959763452316115714132ca6858ac22c2988649523855d2721522fc578c919e2c4a094d0c923c3582eccf13d2bcbd08b067916538af1cc3265d8a72d6bd85ec45a9a59c4392616b4f423d7b346418b399608b23c345570af5ac5e8cb27d4913911613d1a24988b444658688afa7a2ec4458925470919119176b3a5609ea9a32d410614c5174cd0b)
(br 162
(k 9 27 0x4644855904ed3f2c28c8c548c4853921616623e0cb2744645f5272cc6ea824ad3f31213a54859ace0bf2b24cd192be2b29592f276ae89513b2460b32ec48d3b46495a4206595748c9298924e8c9552be4ec6ea922b235aa0a2e0e61860b34647d2669f88f2a22b48ba9a14132cad94b2162a5310548ca254599492327496205746e9176a47d292548b0ab242c5694109d3a4a69395c424635aa082ca4e9528c8e92c4688a22722549e82ae8588ca564b8af16e246524be9552322dc4ea4e59822c811492724e8f627e4ea4660cb996324e1663787d10622ca691728214c318571194cc4649ca165d8a08a5a7246421c4cc8b0a72744cc9192a5d833d0b0ee4645755958c49c48d3d12358c254b125e27e9990626649c2929392548caf84953142c465390475642f285963232a889c96e598e609d2ec9385d8b12ce8c84e95223c4650b4ec4e48c87f2b625e958978418bb2922ca99a32918548bb2ae4ad89131292a581fd1757c4bcabaa220e319861232564ed212165042465494d2f620e4ad892b2152858f22b2a4885891a429c89089fa6649c4fc959335651932cbd045ca92d649c62a4622c1f45989507d1d4bb07d08b2045b95130c032a46548c51f4cb0aea4e57c5d07b08122c1528b9490a25555b17632cad03e8b31e4afa1688830c9507512a3980b2444c28ae9029f8ea42c245491272565b4af845a164a96612a4f8958cb1161c42929394630c85a2e16624a2166584f50b24e564b31cc1ccaf8921272165984a99647c572f4116859631064bc91885a2e47813ea4a164ac45cc30cf15e4ec979230952cc6198b12313b49c2cd0b524544a4a2e4083a96528248c53817ca930d3f11713e2e861a9a1665e95a2462469f851a6642c619ba648e1)
(k 10 30 0x5ea9624651855ca32cc2925ea660b69669d822cb30e656c4a9961fc998e1296146292998e12a42ccbd0b730d3f05e94b32cab8b312e5245253318617f27632c88a928582224c47095132cb187f15e8b84cca4899a2e4bcb599660c4cd6308b9961965ea7693907021cbd22e18c588bf4cc35825422ca952458c99a2e27c438bf20c51cb18525174cc4594b1cc2668b89f24d0b0e130c8f5bc4cc08b8fa998975bc49d3b12758c4cd5727e22e49d4b32c4cc811662ec91a4205487942c4b4bf27a4848b25e45c15e9992628cd10bd1664cc708262be8e12f4a08588b32168c8a32725c4ac8e910b14b12707549d7f2c6ae8aca7a2be8e85b0fe4cd0b18628c62a823a447429448c4b96628d410a514483859858d4142d331866889190b4644ccdd52405f8ea31452a9285824ea09195245251d10a5982d95a3749f1490a21f4575191ba2cca90122a0a921495053342caa8c30e148c53c4cd4114a48c618e12a2555791312a42fa49c3c899b228e8b13a5172041461272ccbd1192c52317624665848c811a23a46297d4cc1275ec1ed191969188ca663145da82384a6a7e0b11ba9f95d0e603ea4642cbe9025c4aea82344a68e119459408b2aebd8dd20491a3a58c2464097a2c407932241c5f52318a8e8ac962374810c32f54b17632d2101172da3744b4848c89f48c359461ec458bd06293145c7091d06319e21c1f42951d45c6ea4211625c1c43c87f08b2a48ca4e5e9960e148c9998614d0d616c5e87b48cd10a78815048e867a2e3849c86885b0d11fc93232127524689571c25488e9271264f8398a4a4e25ccb0a0893a9245ccb0cb25c1e49506b0811e48b08b2bc2664585ba922a491a965ea1647ac24ac030ca92f4a4a463a42c45b521149097b7a99890a8e292a597a24652422ce94fd650e91628b8b29491d216d4851927a4b58908ca7e2f49088c96245c48c8ba5aac8b28b297a8589e9331590b73a4174a10a148cc89390e90f5211552f4266aa9a203eab2909891214e4510d124ea489ca5a8eac22a20125230b30e208e2c996122166999761665ba4e30c83ac20923f95f117315490bd0bd49cb3830c51ac22cc2f58315d10267a464851901a2998830e624c2fc25d5f2cc4f852c910494cd17585492328584653f4ec232575610e41874f40cf4cd172be1668585b90b1330ea5993e2468ea920b3196a48c32f5611615e4908d20b748c85a7222541052a420548bb45ca508142c59ab22b2958751a92aa24257d592c425e4849eab22a5511210589529992b11730c32c61a4606749cb32165e805896690a4e59caea8206f4ccbd1654ac6195913b09d9629f8205210a32ccae9a75040c258a560cb27ccf1330a92b24b8619761763783b96649cbd48c19e51d2b27685a3212356455457d592765049e9990cb41c13b2255712b41cb08a96252147429c256a591722c4eca32c607522c5b87d03d2053f09ea4253d2716274830c85aa25c4b08a50a5484bc9a2be890854a2e27e133554969522dc45d5b4745884753316e5983aa8211948406f484b123a22c8b9669d829d192f41168394b2a247c5b9861192c426693893962276a08a748431449d49093aba2c52145c45c4f44cd212b62cd272f445c548bd1d23a99610724a8b9190bd1415fc67a9204f9621628ba8256c4b52517e2a5270bf16617e939a285ade3849d)))))
(k 9 22 0xa54848690b1161c4618872668f94d07f59c939171232fc8c95a2322dd571212448383881bc1c9191224c4872b44291d133294a9051cbfa524f45f91d2a51b117057a5657c9f844a2e5c4a4a7a14a5484f49491d22e50854a46152718174a12143ea421ac5540d2aa82b8369860e2538618e3214378a2548529160f4a088d21c1528b921256488489b68884644849d236434a510e234cb04b08c8ac88e16c46952544a093111f24a1448b8439512a498830c9193325647d59464790891272446b1252542363c83c82aa4e42d2911f2461568d88d8ae8c892855a6648c912c4ad24213a15714e9091f284488349291f4459250719228c90b2361272ba38c95a425496e0b34ac4acc317d2522853b0ab0a94a5330b142c1894cc8595f2ac2a56316615661a620b72a51b0b124286a0e0d21292344d8469525894127215222d190679624e86d04195229c4b89513a3c89084a4a92c44849d2241cc8b87d0de09e2c4a91254644e9226597a28c2325085645495a3c8912925049c93122248442c26e859252b24fc9989593351c46d271468c85a4cb45c24ea69521454ac4dd33296a48958cb48419455a822ae1522b84dca92624fd1b0a923658559444b13b46e8e1)))
(br 141
(br 93
(br 112
(k 10 24 0xb2852aa652cb3959133474245290a526222c56d3d26e52c2b658959296484246b68654f40869183b9129486088924631a7e27a2d61d44394659c1fd59116136178da15b20c6f09f8f221d7f13d2b62621b48b1460f2528c7a865f83993d13256c294832bd1728e1122742944849d22c45d2d2720a545cc88a32962c49111718d350079156a99270ae5784c8fe0cc5322c218304af2421bc3f8e650c618871594fc2ee51cc19632a64598f18c58a560da0c524690836a8a2464ea7e0da9685284da7e25c558ad13a1cc8b0428b72466295b27a2745889915a57856891962122278c613a10e18c61a7e0a52bc4e916354588578fe2f820c90973186b78de14610e28c588fe2bc1b56f2ca4444dd2124651d7f09885f14ca38988e61474b44894a0ee4f5232fd0d1330da2d48b82ac5b89922e5792919626c3ea4215e1e53d0790cc2bc4f0ee15e1e4428c31fc1963f8448852660825b8a8a2e09913c4f4a5444948dd4856f1172221bc9c92915e4857f04c8fe0fa2464d84d88d22ca18c30e6284790791362343a8ee14a5786188d15e27a7e0a392320c630fa3041dafe10a25a6aa2e1824c92b1fc278b70ee22e08345c7f2662dc56c98a5233e868a48dd51d6f022551214948990832dcaf07d07f224608d513a2653f1560fe112b78dd15e4d9622b62b44d92927a4cc3b8888469125b44282f8399231861f8ee1aa4d8224512b46ea7e1331fc618de20c870ac8b08634447f10e48c9a82947f06356c1fd6f5fc3b811a368aba7a3051116b2945953309ea42445230472424f53506d4a46ea7e0ee20cb728c26a4448e9295b421455923146ad827a2c8a88b3a7a26ada4c52111112126a918ad1828b8a38ac9515b50d0438910fa4c8ab0870ec4588d0ee27239852982a497e5482444b96206587e4d48ca42529451562840d190e1fa7e548ad2de0374ad2a4a286d0d69f89724215a15cc10a9162b78831562844f16e125262474868a592223a90890a5215b58d175bc439451bc07316e2ad21224a2871041a424cc8b1222344d8ad2bc1bc4f52114a4348c92926a48c1bcb7196065a4627935232584388c11869f93a2d4bd)
(br 136
(br 84
(k 10 26 0x1b4a889089917c448a98892c4264a50a98fe0a2318990b113d0492246f52454ca89272660ae326398fe8b886a4208b55ca55bc2862249b0c60cb5447f0be0e617c4317d0864c88d1432dc8e87d14a2f88915a26c518a107324227aa991d06d15a0b469544868438448ca92a27a58a8622c224a3124146a18731165baae18350c5690d11a4881fcb114a1e5270890891fc9184c8be2ba61cb718349c3906d0a32dc4694e9f8458b104fc8717c9911a10d55c2f817c9911a918a21575445355322e2343e87729415c2947113213f21cad244bf0a890e2c4bb8588a19861e450c50db718c48468ca19735458f06649c2dd471515ac252b49395dc5f4ac1b40e22d64cc46912a894324e2c52b14d0e40e41b45352b252a8894b4a49d3f13f4c42645f92227e9084894a8f82146d12a30c4c87d0a32dc0fe3e96215b1fc0bed18ad858aa24644f26a2153f13f5fc09e1fd6f5b44d4428b10e41214d53f29c5701fc528c1a664187318321c908a3ada27a518ae22cbf099b2a27a2b429a2deae93d16453890a6a106588a88b1215950b11836540f4fc116ca8a11bc0fe9e8b128a4857f23e2420fa5349ea3e2184584fc4d264bf05fa6a2562424f56d47c254b124e3b8760b71443e8a505f91f1121e9191d40a12544647517e1a4470289191d47309530c65aa203aaaa9e9622498218248c448a10994fc3187515613227aaa97d14a2aa22e47486a422881282a1694843d23221a1169e8992d445c10a5a8a88a250c419214fcb78528511120be41b0214a4fd0d08b2c22147309fb0e54c2d56b14d4cc90a3eac8389564388b851049058416ad24f4ab90d20c909430531fc1f41da662f8458860e28b93224617c7503487d264c115607a2324f575294bf31414a08b2955d14e28a8b8908b117e4f49904c92a3683e91d2dcc10a52ac468ad2bc4ac12a2793d24627a4d48b1692324a49a9469f85f0f22c49083a828b0e3f83a83048b14aae95e14529cac96b1224843c8de2864aca48ba92127a9f82b44c5771491e48c89e91a29458a7e24254c6f08d0ad11a3a9392bd8315d27a292b7935256d388ea8e14a55890843a564fd1f0ad4a53306f0a526248c608a491a1514fd454f4234af2ba11a28c28d3f0de3682ad691621354fca34344fcad45cd512107107129a529622545185109b132254468da06d2645588d1cced)
(k 10 24 0x991312c4a281fcc117e294578ab14e26c468c50619825082b43d8ee5a8990234b108d1bc3f8948248b15244197e3b935245170244448629423b4146609aa18258a2e1129a8ee2c82843c93d11a2acb50851172d4949192921424486b1172447710e4d46d0ad4e431410a286588b54dca287b2524e42653d3b42c48909925c2c5231aa1491fcc10588ee26e5a46093d23a628b51aa48c2646d12e47c631ba9084b84c81323cab24f4631620f23b94925247cb51120fa45c9112127a54c56a7221c60a560ee15a4c83189593f24216a4894513f48c770b52648c8468b2588908772b21c48c88931407926c518ad09e1744893248428c890ea5444387698a3682fc588a7242489aa868a28a10c309b25651428a85a7a45c5b83598a49c992d4568dd1aa03fab227a8b8f222e6290b16e4d4c104aca714a608b521c0a127a0d66292710e4c96a3746aaea2440f62650d106304305332fc16e2855131213225c30605d2c2215a522e224b51364c9290ea2dd3f0c31b44fc910a11225298a14a6a84484896e30c2dc3c94a10a5089713222e4ccc53046ea424584fc8b92147cac886aea27e90af2352a289191f2d5431361368585bada9e9321d4264a52a216d0ba5443a8909325641742b8a2b493d1644ac90a5202489196e49cb52fa242b4836851216309452642c83d2a2428143295171fc3183f92711d2d499216234869291563c8909291c41862480b75a47f2d42ea9592947c50d2126417c90956544578a522417e1745250d2d43c83694a4881cc286a69292424f51f10d1fc8908922e9892307d30420c4f0832bc1f4bf11f27e286938d49325445f8be11217c2247f23e2fc224a48bf3043d10b294b107f03aa4245c9e93242c4842c96e23e618484b70f61e41741846d264b512b05d47d290972c49a94207f15e8b93521a244448ab1625682dd210a4a421e8691511e41d45285dc752bc438a496e6082c82c92922e1821496d5a4429622525388688b982288609751624488d3540da2b25d45d45f05f484289322c44b96a294569da37495))
(br 134
(k 8 17 0x5b4b50aeaa2ac8a709d96a4ac3a98659415351d7927a0fe15d2fd6507f474085475a54fc5751f3149905744ed3120ec493229c5653f04c98a2f22bd8948cd508709930c8f9512f42d4ed0a91390993148705493f1fcc32ba4c8b70a548c42ab22f4c5484053aa254ab24e44e432a58c5a483264265230eea3a426a85642946aa42534b8820cc54c4990fa5f8a89463b5190909861231fc55c1595453b2463f82942306f1950b15917d31085a4619c48c852fc2b290a7e2e25651f2d420e2ae1fd3123e549aa1060a32d4a98af106515313b41232a49907f0a5484ed2ba8c962048d4d0992f448c57ab69887d2c42a29090b26a29c8b9aa46459423e14a5f9328c93531417a8ca7209090654cb10e628c859353b491)
(k 10 23 0x1455a44c95d2b22dca496a0b5254768a545c2645a8f21da17a5a8ee0b52548514524a9a857a5a07a2bc5a83087f2f43543544d1bc2bc5f17e47c6e9520dd45c4a9230f24cc589aa2dca908f9523749d09504a91217c9196212a538bf18a47c9111749415a0735247f0872fc5b95247c3d854a2e5a848c5a837a620e4a90ba2dc4c4c517a4ca521310f2214b12849c83065fad247ccf94505883f8af5641853509929517099b465cca70c7a6e0bf2656724e23a1bc1fcb10af354258328cb2951708b932a286a8b714a2fc58a6a54817e8b89994a2dc83052932299a30b49525157316713220c8b84197ea49169889e822d3d11f54c99a621534949996216965c9b8870a55fd1703fa4a29c4c99f2664f41fd7f28ab397a60861cae9252663f84cd4907f2f56f0ee16f4cc4c8ed05457f1fc9984c95e2748f8ed2f43b4772c44cc304992fc1332c4b3a923757509997321c8b06043054516f575492e254951262284292306998652a4b10a688755cb6a6aaca328593f25648403916e4a84c97e2ac1fca310e5a82ceb8a5a604a28c348cac8a398a3741229f97a28e56430cb74ac1566a822c87186628bd4d40bd48c711aa32c264951460571fcb545c42c5e8a190b45c8f8b727e56495935048a2e4d44cc48c992a4929aa050cbd24ab4a7e63c2f42a53f0a95a427e54989216a296a28a2dc2646195295819d3306a93aa29254d45a42a52309b0af514bd0911742fcb545c1f42665497a318515490a396a12a5ba7e28a9a83fa2e12345cd51dc2468b8b513317f2d4c78bf2a48f8c31ba96a5212b15247d3324a09696e9496a1694cd351baa89621172c409196a58a525e85e98a374a10d1a462c44753f0c311d27a418a3246494a1a6a13d5c52b13d26a28c5454318a162294919332564d4a185653f6fccf8fe13d2c4528992bc2665791616b4fc5a50b26ab78322549064946ec4cc4f5432c64192a5fa2e28627a578bf94b286296b7a1607a4f4bf9aa47c0fe8b9350992b2ae8ca18627aa1a7e5e8574ac93324a5e8a39254fc2945e92529630d352569c98205595151cb10952921c4928ea574a285bd1f30d350a114950d4709513f2c4991332bc4cc9aada16a5b97a17a9185fa3a1350615453335426a4ccbd09497a63c9ea8614aa88509512d51703d97a458dd0a39651fc9197911d30c9281dd5115928621c2e8992462f47f45c132ac9471472f4918c615925491ada0fe18c8b0bf23e27e1434fc8923e2fc5783a8be2e2acad226623e448a50a3a3e6195d6242f4529591fc12a5888b8ea2945908b14abc84589d1869ca6a1162464c841af2116288458c318c28d2502492a3b8a197a5b98209d25a3891d1aa2943057f0bf26422c3b08b1342845f2da62868c95b1227aa184a56d196628b71350990a60c628623e319324d5a309913c2f41cc9923ec785e8ee4ad472a2ae8918969432649f97314660c59d6f2a218a94b7e058b2a4e4ab9434a44c95d10e3062aca50530e6a38bd05b567286948bd2ba4741fd3d48cb505eaba2a2b98b196a458116948832b25b8cf93f51c474a508323e9a92330c0bd51d7d09917a2ea9f96f23eac8ca8918872f4658bf12a2c421c618bd3041c4611ba35417ab49569a81d53528c25a1c8b106aa7e9a83095e2fc2fd23146375290bd08b2ce52891aee60c95a7a99832aaa99f27a545332ce52c525232861232f450c2f5352da588ab09b264af1331332c6948ab2fc14650d831354cc06c4f1862fc5585fa4617a48caf29408955432d7d2f4a8857a462664fc6597f2de6094b0c52fd5945ca948507))))
(br 133
(k 10 24 0x5e82f48317e106b2a2e14e3d85e9a217e9981e8851225acbc8a915a27a2fe53aba18d2f624456aa2525171611614f4b28fa4cc0da4f81fc3b2946489715e0ea4a8a902a47327c5782492e5ead29a856ca994e2bc9984fa625249ea8a1352a4284bd1a29c8106ab87f2624e4938d12b64ec9f05e87f2724ec9f0dc344430d60e629c4f13d0e64e49d94b24e3d93317e0e62fc0ea4f827d4945c8316c4b829ca52663265e95e8e813e47d3515e538538af17e1bc4f86117d17a3e90617a3da3213d0de56d6b24a2d22d2ab847498a9217e2f8794dc4dca4ab26882b65fa62042ab6514bba629ea2e23a5fcc7957232564b793b5748f818d2c25bcaba924c44f8e68e91f05354955c41d31574a88bf27a534b4a6e26e2ae41a2247c20d271594ec5dc1ad710e618c5c55927652d393448c84f825c832541953454924e5e4ae91f2622ba525114f463cb7ace23e438a696f0912f54b4d417e1888914e2fa2742fd5d1fc4f5452ae13b2549aab22f429aa48bf17a3c8578e612a2f4398c6548b48b526a0850bf5a55b2de49c9d89116a2d21cd592ce98a2eb983c84f5570b7a6aa5ae60a751cab9271710752fc9d9594d41114f5355745fc5253524e41c98911344344bd20c56c56d3117f49c839672968b82bcd107927c12e969312542d2aca2e2f42bc5753d4d48c8c6b183984dc98ae6a584a91727617345c688e61ad5916760c4dc8717ec984b48305641fc831222557f0795bca6a6213d0d7aee419274c43256f2bc2641f4c92fd1704f4af3544f4bf16d4442fd4d0bea7a529a216d2fc1069e8bf4ec4f54d0a721d351311525248f93924a5e83089516a13e54ace52c3241315cd4b1734f4af0af1321d8870871351524b53d27c1a24f84f1522f4b704f8f25641e44912a244831cc6889f22e292648811aa2845290610a5b85f8d629a9a8bd2ce0bd1ac6049c867d174c48883f9a241a7a21c2f4438c60d6a58860368910fe5f84f95a52d351a21524c8a516a09f4d43c8529a2538b981e41fcbf67c535452d29896f45c27a539191492724397a29aa61171a229c7917a07f5cc318a49110b3a329a8398b4ae68b90e292418af021d9f59cd793715e3593e2ce1fc2948895e4a829d3126a3026891104fa220a7605310c6b0259c969a2cf84dd811a159c839176dc525392ba25d3d05951716a5bc4f8b3aba2153124a4e44e5350a94645cd110265831674ec888525375349f1390cc6a9a25fa6610e26a5494b0de17c27845d731571535cd3513149cd189887657829d5d0bd4ec4d5531a28f898852aa22629e81d9312a64ec4093d5242953928a2fa5242a47506b1cc0ed1d0752b416c3f8a1083194a517d2053509c81caba28a56a6a8c93e7491613126e27c8c94e23229d252664e448c539330e61020fe4c93b1830ea5349d94e2622625393d14a4d441af24cc29c2c47f27ca910ea484d56f01cd355bc4f92a4b863c4a96f49423ca989f27a1cc2c44f83996a184604a703c94e54ace27a4ba6214e264999354649c97a0e63321224795909f2dec184797a9883242d91e278a745ccb)
(br 131
(k 9 22 0x11715210e5687d2c4358d11352748e89093218c7089288b8a92baa88e11d4a313b22c1353246893923aa8ab60fa24628c9f85185717e8b9c24ec2465196e24a525350a326a06528d170e64ec6315322c4d51f4f4054a6a45cb11215246889aa721622a49c9920e24e49d1c251a6613aa386884fd351394f4a1a422dc7097f0de2421212a4bd1922426893b0bd184a8812e9aa422f4648ea1322f53147c12a3793d12121c2a44f1461354f53f13f2dc70816e4489914a9098308956498a3eb7817a99a6a3848f08ba621545b847946292548bd051ca91cc21c41ade041a7e5490a26a28c8f04aa86152205352464b89196e908a39c258986092a6a324c18b51a213e8b8dd13aa88b51521f4b10c62645449c8d125a9d8e128c22e51ab64749180a945c409252c4a88e128c4593b07d4d49c91d0a9813c329468b8a1a464e41588515225d212764ea7a0a9276344c184393a063484b113229245cc91c251a6651c7f18a11618c3f8b508b133152298430c64f854ade07120c21c2b93328c2a47f17a2b60a52a4a327cb10a91c231417a9a89985f45c30d1d15331427d230459325446193551d21274cb)
(k 10 30 0x28c98835e5b49b9529095913e2f53d2564bc0fa4f4ac8998974b4a917a27c8ba921af1bf45d3d56c54d65384a69450302918652f255c9594d17a9e9c25b49396916e928c9045cb788baa6419331230ba4fc6e8952ca4ac4f93252445d5929a0f2979c2989350bd07f042906ac95338445cc304f5490974b45192b3844b5174bca693b0b71529a854992a88e904b8a95442c87713218c418a313e205192c44586184644c87092e232418a715e5e84648327ca28958834f454802d18632c7f2661062d951384a912a9685ea6a3247496234490a8e27a0a545ca193312e5345ba5a48ca391d2722668c85b89714a2b44cc9f20413e90a7e14727d2b31451c9e935020cad9c296897a624e4a693523a3548c9522ba29c5445393d0da6189916a5e84f4b117a4d48c88f15e9987b1161162b4c512127c11e4f49a91918a21cb114e1352c453939242a385893e2d49989732c0e148474962264648d52ca5649893b29a54c9c88b2324749a89f12a518d1032d2d186588a304a9622b2618bd0b148445820cb12bd3d23a8b9121864644645397a0b130c730d61ec45a3e0d196d31213d5bd174cc2a24bd6f0a905d211ba0a95240da1f4a90369924a84aaf25253d054a7a90a6a2922fac49372da22e03d0fabd8a707513ec495213e1529ba421523f83cada2d53d09f93e1529e899a2e2de90a860fa8c9270a715d2a4b709e95b0f43985489a49c2a41521e8a54f53314d15b2aa8baba152538b51baa89620b54f44c9a226a22c22d210a513d1122b49b8ea3061946d162548224a9184162162999523e8b515d2422b63f88902a44d1d49f1ba4c83f83e95215222d351321328c94e15a07550ca8a4216e2944c9520891d53525427c1fc3e932184264893451f28ca389e8ad16510627a45a4223a9789b89ca929585fa2e6285b84383f9323452107f4d48c82f8b71121711fd512a410a4a89e94d22e4e5350448954d52116f0954843996e04f1461ccb70631742dca53442429e84f55b4bc102ad8fe2ca9f89583eaca8f85089b8512555107f29251cad1125483e82b95a8c94e14616e22e9a92a14707d4f4a70a72b4529520a929cd11842b4958908a9ade15d45c568971fc2549929a11e95a860890c91fc4b8550c90c90f48714d5249508922e40a6a0954845283fa6a28cb72320448b6266518830652647d12e045c5b1543083d0fe3e8651324a811729c5731e3982d90628c4c89713423e1fc830de25c5194a5496227210e5485108718428cb72322324c9166189092b13d1465145c5214d425e9aa6629211639a2e0fe25c34867d3d2de4bc2de3aa666488113e23a4c95228e27d19051d6f1211fd4311727c21c538a486328c13c9f117266488398fe9a8a3a4e1328c8518c489e9452d2ea9bd13357423c53a8e3e81464cd3d0f4a50398ae20c4f84194626427e13e95aba9989a5496207f07f29c810830be0d2464a709923c484b50991fc8b1172b4484a904f4a69192a41e91e5889c89708712e0b92109910c4845901ea7a2b4b127cc532d11025a3749ca929796128656c9e89f25628625e4ac5dc9b9674853d0c356c48d3314b4e406f5a44f92f4f4969528e84f8c554c2964b45488b12132d3d08f30c2042e86f4751714b05d12a9ea8e2a64845e890a4613e4b461a2e19620d472c4e1051a4251c23cbd18a27ca88a92b28c91f24a4d49d))))
(br 131
(k 9 30 0x4f49990612f2662c48e89d20ccf23e314c580b154d6f28a578c513a16c9786293d4fca391f2bc4f9351622945099b31615c248a993d2fa2c48112e23c3849d2c2355332c60ac9313d0a8a7e3149310647c11113a499c216c47a66258548b111e318a5870893152314b088f1aa4d5330a5a5e4e94f1114f4081262b796317e27c4987d17aa99351525cc4e93345c24c24c9d27a9f94713516e8f91612f31427e2fc4f86312e5845288f1aa4987093a222cd82744d0e26288331618abd9354cc24ccf28e47cab8d60e113f50cac95326a4bc4593a47c52c5bc409112b270a6633ca3051a9613529ea58dd10699828d4b0b62664186b33ca38c548c2742f424c23c9d62c4d4cf0c62dc8b16261817e4c8d52a4266549262dc8f8b10b71acb30b10a993e2bc6a9474cc25e54899962598478528a12c64999e12a3543f8dd0e28f85889326647c679862a662a562460a922c4f8a512f48cc50a998a18a4ac974fc52c2944b98a49848c45a7a27c48cb51fc1324a8a913e1c4b109aa7a27e8b84fa464bca303f8a5a6a5192b33c14633c54902384152a998a05498a18a4487d54c6517a04987f166a9a7a27c1f4a325a2f4b10c322e2d4438850aca6a588408fe27c5289908b13e204c504b4589324d55912a5485493908b0f42a97a27e5bc979c24ea666580ca9584f45e8cf19453d4748c53d43222a296f18628e2642c53d1171110c64a98652c6588b0774ac8e8e64cc09545cb114a52c5e89a9164ac51c9a830c8ba6a2924c8448872f43ba6632c21d4b23a3069585891723a4995209aa2e21cbf13250ca789a99e9184acc32465b84587723a6293a0952dc4fc5c4b722c2a4990b749462814918c5ea822628ba86594a381a5511c445c53d472a45642f4a94d40d29aa4a37462a6616e2f4318991660952bca91835949993508328653d1719e31523354bb)
(k 10 32 0x5049195f015e4190232d3313b2ba5048b04f8e65e845976a989da8a13f4bc958bb2ba4dc56455d7d24a2b29593726a99827eb09764cc29c47829d794fc5f87095e27e99aae25697899a6e919c627e342a997d2b26798b1465cc2745b4a517a1c6ac89faf624cbea6658d2f17b2c614a565330e354c9fa8253c27c71a8609d4bcce98a4d425c2947194117ad095916e4d433ca1afa3153b16613a5d9375bc176bd92b0bb4ecae92f24a4dc45897a66a384eaa217b4fc26ac8a664ac4ccb695d282134369762c69ba3e2ae4bc4bce126e1c29d95f28e4ac1c297925276584a39355645989f0bb2642669794a3552d03e895953494a885b8a3933494a19452f4bf8b0a6e2f25156d03daba2645d93348c5b52f09297a9d83a87d3422f4bc9652a2a09c614135a4bc8b0238ea5d92b2762dc70837b422ba48c9795f27651ca0b120b273cb0aca0599323855d276504b10919c654cb08708a11662e82ec5493233c709551d44944cdb9125504918cb2725856567448ca38b312e06d38cb71025e89994a02848b33c5e8bb0fa0d62445d932384e35f49d1aa938dd4649e91d02ed431264fd5125e04199e3149f8c34bc28cbb2e658d6f0b149c5eca193f2d26245489f96f32c93a7a10224c50c3848b019e3391628d530b658c919430cf10a3daf69f8bdb360e128ca19254ec037b16458a31615ed7d1624ec15d4ecb296128c4785197e2f6be88b1522c48102fca35eca79ab316116508b116649859a46938378a183f2ba67d23161564346ac92330c5648c859a4e9297671845959081464aa84aafa50c564b79764dc91a668b8318cb3420238ea599aa33c524a996f45c0c354c7f47c1aa33d2748c50d4508b0832da5d8a7286718718cb154256999c20b4aa639991099aa64ad1f11f20432c4cc9aaa617695a4e0a949c8f1a524e47d450d50b29aa32c49c399911429997623c5386a91733c58c6a85a9694cd1f11f5155d13707314e33d5d27e28c32c5d8b6a921c2c6a669189385956d2a21d4bb0751275b48b0856341d52b0bb314e31b412b09547c2ed491d450c919c6ae89384a23e44850c8faba24e47d2b1c6588578b79764fd8d02924a9766a8e10a08a13547513f1751c223d492ba5049a94309397648cd50d54ad7d01664c9371aa5d8be996938bea2e1271665dd5d29e2a49c96757c53c9b87f24ace8524a9634204e111f4d5531c6998c51f417b38c4cd5311f58cbe8a99551aa1aaa7871a86b788fabe514bb13313354c6a87b11e2dcb391651c1ed3f05d9462c645a6e1332ba459430998d528c7184fd2550c5397f2ec38c7b45c5049f96309fa2e999960bb47c6aa5615245c9593f1461f445cbb166578a789b8a90a953c54d171632cc7197628a5dcaaa861171c65d8f61ac28e57a561c24b828d7b28638495a7e1c64ad87058a7e6585189b99638c28ce14cd2313355d3d1570572f63542ec9ba8e918384ac8c52be22c959434dd332a20c551c1412be9b9352ed3349c49c91855d3729c8113726647849d432aa4f4b393725e4cc959c611e28c50d3312e22c5d8ab95f49c618d51c6b7a3a37511092953177524658a93125a53d25e13750c6293d26224aa088ba7e13ac49350cf4bc9d97f1aa3a4b0aa213a939332562cc9194723e38d4b)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.result
