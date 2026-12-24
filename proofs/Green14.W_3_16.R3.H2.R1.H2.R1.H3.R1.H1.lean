import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H1`: the first unequal reflection pair
has its left end x in [99, 115]. The x - 1 outer pairs are folded and all cells between are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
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
theorem closed98 : ClosedState 98 238 (Nat.shiftLeft 1 98, Nat.shiftLeft 1 139) :=
(br 94
(br 88
(k 8 20 0xf110940c1c43383390e23d150873f421c849d60a731c849033943f431d091e2374728eb1e643c7f1090e610e3acf11864548508f1862fc78909166166444a737cb319e1fa758e11f240c3f44921a37418e888ad0f63cc7c90d1fa7885c8eb10e234699091868a8418ad1a631c819091e431c6d10910e454851151662fc539ca458228870bf37c788f50bf2cc638459ce27c1ea7e91e11e7b8ef1111c227c848c3454910b308926c7f87b11624c3ac870b32162b4730b320c42c5997218e7483d8f11a28188795611537cc325c1c4478459e6354848799be0ce23d0b14e26c425072bc244118379722163985c90e2342847893638c3ac5c8db43c444809ba2ac14c1d95e0e21bc658a71ba25c48a1a2122bcd109730ca304d0a619c0fc458828a67387c8a320e3c85787923c28c8707b1567e8618a337ca9)
(br 84
(k 9 22 0xc91f2308bb20a8485d95e20a7486e8fb1ce7585d8e2212414910d31222124d9721222ecc30f93fc3e42444b0e239c74a260e25f83249b0f639c618f517e43c810c31f221a30cd30cf17e20c61a060de728869d60ca848618691025c9161362e43f4799ae3e4828ff1862fcd90910ed1723647b1aa39c6184d87b17e408ff25c34c5389717e19e398799463fc44c4b8ff24c13cc30ed1ee4249f1760f623c538973242fc4f8bb35c29c6491307a2fcdb0cf1ae2fc5389722c1445f89731c3dc838a70e619c63883415110cf0c719e4986f14e39c29c8707b1f626c9f09d2ec20cf30f90fb17cff10d19e424698ad1e6459e208f1bc424b91ae3e45f85f8f514a28c5c8fb1e2798438c744c2fc8a9ce17e618399fe808538a31052ec33cf110e24c1a4398871d63bc5c8f60421148486922c19c2088720a33c9f0f921236c8287b8c712e3946ba222ec9b0cb08f26c7c8ad2128083985f1be6185386f2025f94208f15e748a30bb27c3fc9710721c21c4b8ff44c38c4389f4143746b97e0f335c438a31966d84d87a9f22fd0105308b3cc6a8fd08a30c838ff39cab)
(br 72
(k 9 26 0x3dcd51ae2bc7785984c8e6768868d513a758678cb2162846a89d21a7e85689d3947f86d8a31ca1ea5f87e9f61fa828ff0839ca699150ed1ea44c728bf1a66387d8d309226c2c9093dd1106a93e28cdd07b2220f6378f720a1ae4f88588714a4485f9052dc3dcdb0870f67585f8d70de3ec888831c420cff3642dc4d91539d031f636c778fd1da4448282b9661fa47881905274444678971de4c8498db20437c7e8b71fc1ee718479023e8678a13ac1dc3d8518b72cc2989942c34c599ce2227f9920f635c4b86f1fe2844685187ea124147f8ee41c3b5110888be448729360f63ac4d9ea0f21ea5190f1ae6a8768e527c22cf70eb39cb90f522a116818ed1d614c389091363fc12c4d92a16e2cc4d8d544c1e42c8712643983b44912e27ca307b0e67782f8fd0e619c3a9266886588b17e216578fd0af2b44388a88b26420cb30ef0f51d44387a91e5187e8af20e1fc439110ce1bc7b88f27420c848733fc20c288a129421c899051b63945f926808298710f61a61da578cf1de518b30a309f31c439961967b8519fa0fd28c4389b41c434519be0d526ce70a320626c738932b4f106e8c21cc368db1022b4444d50970da1cd0b0530e623c389fe099184868490ee1cc7fa0a5d82fcdf0a11ba6a8e51ee25c27c598df1b624c37a220de22c6891e1362cc6a9ce14a444479fe2222cc7d0b322a5b82fcb7214364349092062cc5f95a0f626d0738437c1a43fcd72b4284571461d443c2c8b312e1d4659fa2023fc8288f444c3)
(br 78
(k 9 24 0x718f315624c5f8d31326d8bf1d61ec4f8af0f32ac3cc9b0bc5191306542c09c4d97629c04e4d91510e2bc5d8a713e12a29d113ec3acb305f14a2bd0302f13e21c0bc5d8f629c5b8a33dc43c698bb0ee19c398eb1be3f43a4348992121945f9161d6558799151762ac6990a1166c85d8d31be29cf10f10eb29c4f91340c2544f90117e598408a71722946f95e2084d90f1b22bc6f8fd0d91f23f48b21614a818bb23c35c498f521228c35c579a22041ec4994215e29ce103d11a2846b8e717e1d23646fa0a14a3d47d9a64585c8a50a6888578e11b659852976248898ab0bf42c44cef1d226c5d8598d341c2ec4f87b10e44c6f9f60f61cc649ee14a384458d72268192e0e636c25c7b09b3ac3f4f320634c598bf050936519130e10a65d85b8df1366b8898271c223c5f92621e26d110d71d626c698bb20644c8139426c7d8e512a1367b89f17e20a858a30f92ac5d9860b92547488311134c718458fb1d237ce707b40c3a4990eb12a7983ec439c22945c89b42c3a4788e11e41943c96612a5386f9090e1394db0612125583f86d0f22ad130ef0ef444a30a330c39c4d8a53dccb)
(br 66
(k 8 21 0x538c70c7172438448b91927b845a2621e1f24591e1e2598458ab1663c8db40c458b320e2dc3ec7895a1164d8569ee1663cc9f364688858b342444c5c8689861ec42c9b1c636ca30d915a7e8768539f611a5c8c91e2354619091661ec4d8708b942c3ecd11011a226c858b31568995e0e940c768ef1f643c43c4595e2263447f88715e2cc6c8c73c43b4749fa4b83747d07b1bc4b8ab0dd40c2b47c9f61ee4d8c32ec42c375130d1204448ab1721e22ac688fb1e4254559fa17e36c3b8d111641cb334c2ac0e2538ed28c84849a261071e48987717e38c950b326c3c48704394e2b4fb1fa1462bcd1056a26344518ab1723f424cb310e4b9d61722bc688c321244c438768b914e4b91104192e33cad0a72ec2b4b30b72123443f8d31664985d85c94e33c8f37c27c518bb10e38c7c8b90ff172405090972062ecb30970ce1e45da161867e8df10f34499)
(br 60
(k 9 23 0xe228c12cd90b308b28cf90d92e4618ed0578e27483087c91620851a121461667e99614e25c57a160f31862fc65a061fa579151460c244cd304f0e625c658d3104ab0711fa3a46f87494e156848ed08b2e42ac308ed1de649d608f40c6990f12e3dc30d151be11a7583da121be658a215622a5c88b18e1d230c259b23ac7790212e7d85385f956294768df0e910330c8a8bf21a42caf0d512e4a859a12708558eb14e12e5b8f71be34c1ec6195a1d62bc3e4ad21a29c8b0e32260e4a31f6688578b308b29c2bc7b1061164085397221222c7c82b9465685187b0a722ca504b16639c5c87c91a1dc5395615a3bc538df21c254578ed1021f45c92678828c9711e1ec1ecad126728528a71f2234578d520e14e478b30eb1e2414930a528c0e620cff2163e4ad0ff15a408758a515e1cc898e325428cc32ec2e420c51869424042848c325c8a8558fe1f61fcf907314a5d88a87f1be28c7c8bb34431c788df1ca7085f8ad0933f45d916508308bb20613c7683b9a21052b4518f322c424ef0671765986388b2dc99)
(br 54
(k 9 20 0x2cc538b71e640c6388f1a6216578808c92ac618898ff0e62dc23c4b8ff2bc6b89b1f222a7a87289f42422c2dcaf18e558c322420425cb31132bc7988994e1c45585b93e5c83ac9709f31c6984f9720f61c46d8c31e62dc5591613e22cb3097176478638799052dcaf0578f117ca703309e23c798a716e21c931f42e4838d11861a4a33ec458d32121cc7b84492e12e8983d8fb1765784fa0621226c758db0e2638408c929c26c4989734425cdf1460c928c4ba1630cad146858eb0671a64d8fb1d223c8289f0e322c3ec8310513e818759761a64984b8a31be23c498bb11639d13089a2a6d85188b3cc6194a17615e2ec7394e2cc3dc971561924f8d30e731c3d50505f1c226c7b8b71723a50f0738bb29c55a0206e39cd70b91b2222898d12164048705c94e212559b60d21c4a31864683f45d1090ad27cc7202066728889be18e43d051d636c424808a71363c422cb90f63e4f709b09b224649760e326c788b91fa42c8994630ca1)
(br 108
(k 8 18 0x8493220c20c9709922c264710990e21ec418d2308711ca3dc878e318636c898fb21c478b90731321c64183f93627c2645790e0821b62ac690924594a0bb2945689f0972cc25c7b0971cc27caf0490e24585f8af0d21c4a310b13e5c84d9f61fe25cc31f43ac1c8410971647d81cc670fe2ec37c8b40c37c5d88718425c34a1632438d130ab12e68826c832641541e87d1f6384712542b43aca715e28c4f8ab1861d6858568a310b30c828a709921630cbb1ae818568a71462bcc90ab22a1365184f95e384f30738a73ac578f91ba8983887b2225c84c8530e62ec4d90b18636c23cab43c8d02e94e2dc30c8b17220c2bc8f04716620c950c32941ec5f9321862bc5c91a0e625c788bb2164d90207f1843986f92e1761fcd30e10fe1cc4b8ce18e2ed0f03a4bb184399151be578398848f67b82e8690de0743ec9f17619c20c888ca1ae388b922c89)
(br 48
(k 8 22 0xf70f940c4c8831a61022bc7c8ab224528418ab3e4298a11723248b10e1ec8184c84ca02384528d119c1b83e43d8f531c494541ec698558ad22c818af3ac1f68a84596e34c7987f2063ac568459323a4578e614a2845687494e2e4818d318e6f8648832161763546790b1da818b925c2346e87d12e518508284891723a47c9161066985d93217655845887156638459467e8398832061d243c7d9363ac558528732bc18e268a522c7e81cd1537c254468748ea2e45587d28c264868a513627c7f8ab2ed0907d07122c444404ad10b2065389b23428cb907f2941cc2ec9b2042ec2e4af1164b8678b90e2234830c91a21a4838df1fa1cc6a88321c2bc5d8a70d128c7c87c8e24445289f10e1167092a1a627c4b88b1460e422d111f23dc6a94278829c970971761ec3494214e4385d88b1a62249f0788a656821cc712e2ec9b0df13225cb90b91362ec4495e728bf)
(br 42
(k 8 16 0xe2648510ca0c74246da123447f0e62ec1c48b284424388ba15a3ec68a2a14222c7e9091a42e42ac690971442c84b942172284349034243884587f4545d94a12627c4389b12e2e4479031d272822cf10e22e43ccaf09b0e2729030d128c5d82c8b94547d07315e22c454458af1e6788509be0fe34d090c725c3bc7c90d28c3f42c8b90e2425031764a84590307f116398df0d125c39c4b87f142424e509f19c19c4b8f728c5d84b8b30bf1667590914642c5d9fa4c88a88a8e616634c398971fc3c4898bf1d257826caf3941a45c8c30f640c478cb13215e729162ec81)
(br 36
(k 8 19 0x11e578ad12a2841dc990a517e4982fc8b3ac2cc49a1e116818578408d122c9737c2b8b71ae19c22c4f0ad1ae2fc5d8b71cc1cc9f0ad14a2fc1cc9f16e7b83384f43c1ccaf0458ce2bd0310b15a1f42ccc90ca234444991721763bc89942254974241cc5c8ad0fa2fc478711762dc3d89f14e8a85b88b07b0b924c5ba120e64f90314e6382e4509163f8888a10ea5183384694642409534cc91024b86390924c19c24c712ec2ec7f0bb3dc254598ad216294408fd1f627c1fc9312e57846831c7d1a4528ad05f12a5c88122c1fc4985292a204349091de509e21f64046986b87315a30cbb05c94224c748bf03e7e8398d33c41c6398a7172278568a71de27d150ff1022cceb20617e878458a113e3f86988494224c5c87b16e1424f98e2022e4708df1e25784c8a10524442224c87e3bc618ad28ce5)
(k 9 22 0x14239c8987d15e3c45d8c725c3f8eb0bb11240c8a8eb08925c671a60e640c3d87f0d231cdf21220623ca30698fe0348a8c70d31cc6f88717612e31c3f8a33dc37c43021c710a225ceb1022843491518e37c670ad146204a31fe3245f8fb1723c415a32c888e6638518873acf70f11fc3ac518c725c28d090810e6818399a61ee2ecdf3941fc21a7587f13e37c7110234c5c8a122c578622060d22e4749163dc158431a62bc2e40ba1f4e520e1bc328d525c394eb1a611636cdf18e4545784a2263c46a86715e848bb0670b22e45089728c0a71021887c8ea1c4f11be0ac1b82ac768811be7888631c69878a2a1dc848bb15e1fc1943c2bc408348b91f24585b8b92122cc5783f93243c498a308b1464b9ca0730c447897186819fa08b1d24246381c4952bc234ad3ac31c730751da518bb0ef0fe24c5d8b306931c284a337c13c51a0607d8bf1fe4048598e3988b07d8e61fc7489719c1ec4486709422c370972bc264849d61122844c8972ec2b44b8b917e284a30bb0d722c4b9a612e2650339424c4582cc8d097284e50cb3ac1122648b424294a320634c578bb43c1c444c7b85928442c22c859724c8508d20f6818b30711463a85083497e142328f50a11dc5c94a0de2648189714a20c288692b42164b84b8508e62e463843a221fc599be1ce284558c91a61fcbb0af40c893f43d))))))))))))
(br 84
(br 88
(k 9 25 0x388db1be4da224f8678eb434444691ca1d636c7789f1bc0fce91110e6808630cf1ec35c1f91106927c3d89742c438518bf11e7983d86f9e63b87b8658b6134348e91ca374ab0c916a0fc788d70de1f24390d0db1924f8438849d61d25f8b533c1f23c9152ac21c41a16428538ab16626cff0471562fc2ac8f0e50fc3782186733c1fe338aa25c1d47c8cd156848668338aa4f8799161e622ceb40c1fc43c8f1ae2167786f0893fc648768ff3744248293e1de4592609f35c7b8db1fe1b64b86d94e3ac598878930cd0fa7f88f31c424798ff20a778599be7a8828e51d238c7984b8bf3fc3ec7f90b156838858870452acf707da22404df07705a1d4528d514e6795e0d53fc4388889e1667e85391123c3ac6688714a3c4cf1111bc3747f01c95629c428fa19a1823548387a3747e8f927c2cc398530ce20c4f84f90f1f437a2a08914c1cc24c8923c23c832022167b8a72bc2222d86315e1dc818fb1e634c599be22a778889053b4e710f17e29c6b887946444658df08733cc3)
(br 82
(k 9 23 0x26c89454cd1fa3745586f36421c7f8f321a2ad070ab0c621ce30f61b63cc3f0d90f63b835c6f9962d8829860be4543387705f31c778df0de23d0310b1b62ac2accb1071ec1fcc30d91bc7f8d221a4244d88905f3fc7790320a344335150ff44c4b822a1e35c6192609342c768db18e2ec414ab21e1467991310f30c2ecff3d4091354648f31de4149308216c4484998638c43c768c31e63b84da1641ccf09719a1fa8a87e8ce12e7683cc6a8ce3dc6f10f1164783b4d122a3a4718c320e42ccf0df0b61bc4588f4340de3488f186828459768888887f8ab1ec6786918618633d071821966a87da0a5781ed151fa126578f910e20c4448a8992ac36c55a0a22a1dc418e320e3e43d8ab32c4448b09d15e6184c91120a41c7f88b2ece70510ed0fc3a86310e41419288860a0a3fcf508a8be1d50b1053e41d482a1a1ea3fd0f1051ce3fc8591144c1444387533419c519861a625c778dd1721ae648c333c3f4518c11da3750927c4343b8730c12bc2bc890e928c444df1b61464f8398c31ee27c4791339cbf)
(br 76
(k 8 19 0x3e43d88293e21c7b11127c768851ba40cc909f18c27cd50d51da4981b84b0e612627d1310e1ae4d87c90d18e668649d61b25fa1609325c888650d71bc24cd310d3243b47497e07b2446596a0f92145a9d66784450b13e3e4809051aa18c27c810de1aa498c13d435c0188f0652261bc4b93e1de7184f98e0661e46985b0de1c64b8ba3dc4248991120a5a9b6071a2a8490d1d63d46b871a222fcf31111030fb27d1514e0be4d84da162065f83587343c4445b0d717e7a83189b1068985f84b9ea5985982f97e4288a85f24c1747b8970e61fcc13fc2266b8970d341c40c770d313e6381996a1ba5f87c8f308a42c6a89f17e1e66ca1e0ee19c6ea0a55a0a39a221822f903073334438911d613e7f8f30c143c6e8688f915a3d46ca261ca808758ab1765f83b9660ab44c879112d4444f739c3d4758df1b638c194848831a6106398513dc738598ab44c8084086f90a8383f49510622c808a73ccc3)
(br 97
(k 8 20 0x32c8886a8d212a3b8751921ae2746b0df0d7274830cf0a22224ba261ae39c7c97208e3ac358f322a3247c87720435c5c9da21a8283dc879964044091326c3ac2f90f0fe42c8a8d50e72bc4b8870d533cb314e07b1444490d0812ccbf05085121e6586a90a216748bf0f714e2fc5995a0a220c409e617e32ca31cc19c6b87490513e39c849960ba4286b9aa10a5f8738bf1ec43c5f8d73cc214b32ac2e4748df22235427c6fa2610e7586f9e625c284cf09d39c3dcaf11343c33c2f8d51be36c8990f254e30ed05f17417c6722a4146487695e25c2142547b4448084386912e408b90850b21cc3293e1d65385385399a2ac5c8972cd07)
(br 85
(k 8 20 0x1d23b89b19e2bc7486791227ccb0694042bcf51011961967489f1aa8784d8f520c1f4ff1a20fe27c0ea8299e36c5790f04f8de7f823c9b1fe7ca262263d4478dd1163fc2287d1a27388784b9fe444828f307fa26444f70972bc3cc888a31ea43c770af21c40c5d8d5222739c60cb324858478e3444444d50c73cc0de428af34c3fcf508515e3d4719d20ea22c4a8894141bc7f8f33ac254e741c324324f31463f41a443d0b1ea1ea4f8e54443f4398798ca21e7a8eb1e26a866866a2644443c4b08a404458f33e4354888431fe374798b539cd70c11d24443cc738ff20444c7a8fa0ba6887e9ae0be33c4a8c10f63a88594607b1fe609031fa28c691925f81d47f888a0241cc721e3943fce311e11e3fce719e1fe39cdb0c12fcb3)
(br 79
(k 8 20 0x788691f63d428a2221a43c8586b8fb1de8a9f205a12c1c91108a15a24c511a2898889760721d435cfd07519e43d1111137ce70358ad212288888d21743f42d1de7f82e90f04f14467a228984ba1610b2b44110b19e7b835c511ac18ca30af2227387188a91e0b4db06b1b63bc37c633fc28c5690e0fe21cbb32444c7d90b20e3d4778e51ce60821cad06d93a888789922224346e91e1ae658659721f2444d90cb2ec444c12044542f87313621c26cfd1720a22266787513a8887f8e71ee3bc438dd2bc3fc898b93e4284898b943410e1e8a119244c5789d3d4d503f21a06c489111ae424222899091f26786b8b51d41d4af02d2e41d4f50f515e4385d9fe7686f88495a22a44cfd1093fc1f24447ea264782451341c51889a162122bc7d9822268687f8db1de5c8519111fe23c3e883992274f50a3116424b541428c898828e51b6608ff11e2b444c711de374bf)
(br 73
(k 8 18 0x1be32c26ceb04a99e788759b61ae768678ed1b65988687b3cc4345694e16a7385a9a21be2bc878ff1ce35c449ba102354768ff0cb194828d115a748578ed18e4141a4db19e18212e7e8b31d620c5795a1da3ac6d9361423c4518d13543443acad39d130e719e11c3787392e0a63f87390e1aa1a4d714e1fe33c648f31ae3b84147f2162d4649be19e35c4386514e1e6578b926c1a43b89b43cfb0f10f61da449051053441ae448ad3542b48121e0d714c7f90905e2b4828e71a42ec878ee1ae06a5790510e648568d13ccef34c7d90b1ce35c5387695e10e6f860a1e45443c47a222227f83a8c62022b432d0f21636d050eb18216a889153cc43c8290d1da454798c11fe1da3d9021ce1e6778ad1ae25c538af10e3fcd50b31d643c8a88f324f5)
(k 9 24 0x9b3545084da2244c15a1b4478f544c839151e6354c90c90ca3d4728bb1da31c6b9b60f333c638e91b65f87f88311441c22d111e2738828a11163bc83a0211144c748678891663787a9720de768318f517e3a46aa161467988b216284758510d126c848f133c798d90a72e433c788c614e25cf909b11628c378bb2167684a8913250d0bb12e1725985399e2fce70b320e8085988b14e6d8ea0963fc44c6a8649be35c758e31de41c458c11e221613622c4b172284751a2374cf0cf0678af14e28d13324630cf17e2cc6a9ce0a711689a02116354db1a42bc25d0b19a1667f8f309b19a2bc4b8b30ef1ba5f85694e1924a84d9463c4cf0910489fe5d8a31e63b46683bca312a6786a9ee838578b93a4434858ff13a3ccf509112a4447c84a992738db05d0f33ec3e4750e72cc7686d97e3bd011ec11e2fc458971666d8d521a08f0c66d84b96629c18cd50db0fc2cc4b9da7f86a8db17e224568748db3d46f0599b611623c4e8ed12e8081aa1a3547b0bf0d723c539e605d1111ac3c8f708b4145d9aa1163485389b1163b4f90c91763d8cd41c29c57897166738568db06f1b64d84d8ea1b6828f70f518c36c6907f14e23cf90b312e2bced17e11625ce744c3e4335110ea4146d86695a24426cc90c13bc3dcf11073a42bc5091115a8999e408224d51c63dc8485f9fa14e688899da15e2fc8a8a33bc285050259921dcd71133a41cc5186142c2146a9f60f944c6b8f71823a46891521e4245d8b91ca2d47690b3d48086a9072022fc7d9e610537c454f51de2cc6b84497e1ea2fce90bf2842e4e30a143c26c5f8691aa899b621243c8a8b91d23447188495e44c3e4849423bc8299e0814545f90510f20e364a70610e91cc238f716a3c513079a2a44c5c8d520e7d84787320e8088384495a5983a8c91f2354bb39c87))))))))
(br 88
(br 90
(k 9 22 0x1133cc3c87991e21c1e47138c638f7206434395012dc3c4809821161cc5589311e888888f141c1268887118221c789120e51068888f1c24042c8658b71e50b1110c12243c9ea1262ac479070f238c8684496e164d109122a1b46783988b2844688a8b72542dc9f12613e32cab0873050907b10f2142fc8f1e630c40c7b8e51c25b8c13e41224684995e20e4447c8ed1864784b9ba1fc25cff0af4143fc9f0970f112e49a1613e3a9d211223c6189114e27cdf08504723c6f87b0de20a5b8398af3cc06637a0e1564343d89308e8899210e27c38c730952bc30c579423e4558748f91863bc7689f0d62ac8f3f43846181ccb73e4378ed1961da6d86093e3a43b5010c73cc434e70ed17e30cff0b70ed21c5f8fd0c31de47a2211e8287f88aa2236c769052ac6f9320e73fc4f8369e223c0b4d112a2123c48b0e916e4b8499824d8458e31561c67790508b0da768c120216442c2c8a736c3bc7e90120a3b838c7740c1f4708cd3e41a4618af1f229d0d10b1824b84790d27ca3)
(br 72
(k 9 25 0x3ccfd0e73b439c6088120e82861a1e1ae3849f06d10227cf10813d427c2dc61a067d8618cd1de888368ef21e2dc6183689f1362b4cf04d13e3f44d8c30f23ba121ce1a68390f0f5222374619be3343347a9fa136384c11110fb3d4af22c4f94e35c1385715e1bc438e711124c27cb710933c29c4b88f13e81822986898578a312629c43cc309e1641d46d4041464590f12e204848f11d62bc1c2458f31ea2e44088f13e81a2a1be34c28c6096e29c40cf109b3f47589708f39c4f87d8e71d630c71a1e5986189310e26c4b8df06727c608af3fc29c4589b0812dc44caf21e7b841cd3136414889151ae42423c4f9821ae424af0d33bc618f71c219635c618dd1ce6f8ff0b33ac95033909182658570eb24c6b8a710f39c27c478c314e8888488522229d071113d429cf70848923ec4b8c119a4451536c4142cc8d093294224f520e2e42e4d720223c3a4458b31a623c708e63fc4547b9d611a194789011fe0d66f8a70a68988085b8db1fe659051ce14e234931e40ea788d52023d47495e6382b5090e715a8787e9fe16e26ced09b1fe2351111116e29c678ad41c384789011e63fc838418679ce888d31012e44499a2226e8378dd1fa23d130b714e21c5988f4543cc478e116e579ca222214748c307b1d23f4c90fd206424d5115374454e10ff24c23c708f32bc3f43a8b3404bf0ff1090f716e304630ae578971fa1fe3f826c459ce3fc51a1e14e2dc8f0b71bc116798f610f3b47d8af1164f8738b918e2dc5993214626c4f88f0de29cdb0852fc164448b70c65684591115e618598631fa0c67d88f21228c4c8769e61ec1ec5188f1d46686f4050d)
(br 96
(k 8 22 0x768b63943f86511e21424c790369f235c8691129c21c3f90f1ae194729320cd1be6988521e1845f883424d31f4bf07a29c328791062ac6e89916e11e1fce71cc20c879130f21a45283c8ab17e4391611e0da22c5fa2210e43c8516e0e64991a22221c5982085929c3d9010a7116869e21a62cc2cd111ea14e65843c9f1323b84f8f60f647a0a0da16e4988b0e90c624d0f0fe4d8408930da11224c9509340c3a4458fb31c444a70a7434af07f10a3d4708690fa19a21c8890539c838a707f35c498a515e3542fc528fb0f60b6578308a61542c85d0d21948298e8a8398739a6104404af21a3b4878848f91da2ac871ae15e528579364b84387196e2bc21ccf0591ca638970e316e6b86da0e16e7b8678ef1ee40c3894e518448809322944b89b02f2bc1fc5f8af2543943a89f23cfd)
(br 81
(k 9 22 0x6b9727d86f0df2cc438cb0df34c558c30df36c21c53a1617237c4b90121a29ceb093216578788e11d614e6f8e91f21be6491111335c6d99e11337c678db3cc35c3ccdf38c31c40cdf1aa4147c96e07e04c758dd1f22ac2ac8f0b92263f88a8f92162accf11521240c3b92e2b41fc3489707f26c4783495a3e50d08d1321b453a0a7b87188b15640c15e7ba1a21a3446d9ae22236c7698e21a538638db2e421c6e90321a10e2b8cf1b66a8335090cf22c6186321a7883dc9918637c6392e08521c6d9660b21b4648852dd0f0f12261f63c90f1563cc226889033741f4438f12344544251106929c759130932dd0510f1ee5c9de18e24c689011ee434578688c342c3dc771661a26d8499f21862dc7e8031728194a0de3746b867a2a3f44388f1111964046e9be11e2a88486f3b4444af0991da8286d92e0d61cc5c96e0d625c338b71ca3245694e15e384508971d222276a161923b4689562263acef41c424708cd172294828730a520a1ba8795e0aa20e578a535c9f)
(br 87
(k 8 23 0x1122346d0c218e2287714e16431881186508ab1d214e1548f0b724c2dc9704f0c23c49b0b72223ec3090914e18e2c8c30c6668df08d10225c839111fa1021dc8f0da2ac2344994a10220c3c89711e50833c8d0c61dc4b907425030869aa214898fd1ce2dc8387e90716e878e91861422ac499e610229c6386d4441fc789110b6669161120491cd090550da888748ee1d6468758c22123f4850d311a1dd010e933c4448590914e78842cc722a5c83f9864a81c4f31fe42c808fd1073ec22c8f0f12026f84590f3a42ac23c8b0d326c66a222221e6648b90ff3a4b711129ce51070851a631ce70590e6294e30613ac25c528c937c1cce50fb11e434748a520a16e898eb2242dc739c212e2844589b43c3ac719132163a44d8479067b9a210b1f66f8f30f333c6b8650b61ea194ff0df10a738798f11fc1e2739091fe294c70fd41c39c7f907111295030d116e214cd0b719a1243088543c9f)
(br 75
(k 8 19 0x37c22ca13ac778e7284c722c49a2a1ce1dc849be2a8568320fd4545b0a10eb2b45b8e91aa41c3ac931b40ce36a1e0fd3dc16ca108624c22cc71d61281b4931ce43c7b83d0c4818398a51ae1944984994240c368848a1172698dd1242ac3a4838459fa7584195a1dc818c221e2121ce6995a1ec478dd10941c5b8f71e41728780acfd17e1b4568e621615a848bf1542b46502dcb90ac790b715a46828473156154dd02b0f24d85089321ce508398e1728490321e30c2e4208871da759012143e44347f8f93447687ea021ba2b44d94e1322e4df1861ce214b7334216848c90873b4738cd1fe1aa6788493e3e422cfd0f526c354569ae19233c7c90b1268a86f94e13621c4f909087214499032cc3fc3fcfd30cf1)
(br 69
(k 9 25 0x1cc6d21e0da0ad17e1f4551a62343698e40c6e8154a11f64245390d17e374469d60ad1550f1868a84f06d0f418e5088713630c31d0f0c70ac26c4f09f17e43c818e67e87e823439c468e62847998e37464a2a26c2846489b16c284438d31fc618638d1212434618a717e7588a8fd15611a638731aa38d0f0eb0c71d6508c31b4610e70eb1841927ea261546e8f505c9fa424569132843549b0e31aa3dc878250624383091a1422e4849862121f6508e72223dc3d37c308fb10e30d1507a0040984f0aa3f40aa638fe29c354849130fa1fc339be16c31c8988718636825446996294478c313614a4246195a24c41c8494e7587c90914e21c18e43a22778758cf2261fc8489f0b6124778778da81837c5b1ce30c39c4704710e39c7694214e6488891a87832c7a8fb454539ee78847878a0e2645b88498e11e29c5f87716e4243fa061ce1da638bf16e7e8759130762b438cd50fa2fc4c9be3c82e4a118e2223843ed151ce2fc7c86d07943c730fd3241cc8d1071f23847382fcc74548790e1a6324468b93dc2e47190930c850b7059a1244c8a9070fa6f8849de1ce284848c311a2ac7d8b91ee38d0321a1ee678339e20ef186428da21a3f4619032263f8598a70fd30c678870cf434eb0788b620c21a424f11e43ec868b92225083f91a2acc7334154708888ad1d629c4990e0aa21cf10c710e3242a8449023c4a10878ad1c21b4c70ad29c2b4b311e2fc3ccb71cc31c498b316e5c85091126ce5)
(br 66
(k 7 18 0x14e2fc67a12226878670ad2847a8e106745421cf709910d2847908717243c398e123427cc91861ee23443c8f21a224424618872021727b942212404698ed24c2b4509d63f43cc5c90d2643b44347e9111da3bcd327ccd02cc2da124f88f1ee4547d8858410f62e4a71867882e4a718e30c38cb70f61e25986990e23c2641f4a710e23c7911527cdf0990991a4254f108f0b44685b9421562344107f21e23cb908d1422ac5389321ce5)
(br 63
(k 8 20 0x2e41a65086796e01a4c8598ce848699d61ce2ac5f8a10a11ee3bc5f9a67e8699090b92847384a87291e2644fa066f8338ef1d244c6f850a12142728f73c42644d8709132843fc639ea24c738568ef3942ac5689f14a4244190d13224d03086909186819e221a34c7b9d6668124e915a2dc4c85b8993cc2dce105b8ad284778d74246d83d8a116e1321ecf307336c598c337c39c7980703a0cc618db1d2414d3454404b715a4347d8d11862647699a3bc21c5b8619ce7e87e8b71da394568b3424394658b71ba3084d87e9567b8849d21b639c748ad45427c4d88f22a404618b337c394538cf18619c7e9e20508323c4698ce454848e53ad0f)
(k 9 17 0x5b14224c2b44089b11a2247e8b720e21d0f06711a8184689b10e6f87e8f73ac1dc448871261261267884788732c414610932341ae3683691a888529ce19a124f506d07d2344383396e2d8448990e720c5c9428a819a1246704916c308a10aa8a8fd1e28198e1be3ec5984688f394308550e50672844c8f71062fc7d8728f729c1327291a2265ba2a0a710e6f8eb06d1262787b91e16e2a86f93e10e2844c9f229c7d8c324c37c2a90226c19c7d0f93dc3e47b8e523c30c598b722437cb943ccd02dccd31c7e8e50b32cc498a710e2dccd43c2948793e19a27c36a0613e29c4d8b3186234df08d10624cad0ad1fa758c90e52fd0911224c4388d43c41c6e9031b4638898cd11a31ce511519a568559fa22224c21c331bc234569e219a44c9f10f0df2244a83e93e0de498830f710624cad0d71be2b48d4244547e8e52fcd31cc1d61d643873284528559121d64d88d0a73d42dc368eb24c36c7786d07328423ce70ab3d41cc930f716d150990b7284789fa12610e24c4c8d50b68a87e88d16e10e19d151cc4d88f07107714e568fd0ad21c598930b318e47859a0e1665b99a13629c498e53c426c639151862dc599be878538a110f1fe31c4547d0aa2dc990832041f48d0b724c24ca540c79))))))))))
(br 82
(br 92
(k 8 18 0x3547e8c218e40c5d8e60c22dc6d0ea399091ae3646383da2a2ecc104f9761e635c5d9820e6848920a113624c419823643dc848cf1cc5d8aa1ba31c6088a9b21667e8bb1e44543047317622a308798831927888a86d13e2ec550eb40c1b4d907c9ee3a45d89f3f48b0c90e71d63ec254df1fe5d8458c11fe4f83ecc11d43dc5d8753642646b87544c0f25386f20c7f07e91527c8187920216627c808873a431c59a0a11e26cf704c8c339c6f9061825d83645935c9d0d71ee40c6383f97641c274498bb186354818d927c32cb705b9f21ee4f89521a40c8325c1ba24cc71b61f66583fa060e137ce91d630c17c448c335c6986f9662dca3)
(br 120
(k 9 24 0x769765b8c30c116e53a061ee30cf91be2067d83b8bb0bb414809fe16e1466185b976838cf1011ee848768b710330c8290919e2248b1011ce858478a713620c2787c9461465687a8ba1ee6b879a0a2124047d10e6885d871a0a3e47f90b3bc3fc819070d23e4809092164a83f4bb0f30f228c7c90941c7b8fb0d229c6990b31c1d4c910308b1365b84e9761767f90b19e212718f91868784b87195e34c34cbb12627433ca30a742c458c30e72162dc508ff1260c6204c340c2dcf90a7116798818a71263d4c144420e738cf18623c7c8398a31f25b90b0bb093194518fb0911ac278f313656818cb725408424cad3050d0870bb24c5784590131c39cf70de3cc858ff0ff18c114459861764aa2621616e7c90d21e12e89856a1240438c910f52021ec690e30c63c86a83996e4487b89d0f25d84586312a6485b8f51ce38ce91130ba4344d8ff0e62249308390238c3e48b30d1511310331c3449314e1266f8af0af30c7784a8a31073347488333c1ac3ec912dc224228b71f21e48590e3fcb3)
(br 96
(k 9 29 0x6a399ce1047187b20e19439c1f0f236c8a87397e25c344809091fa434a10ab06a3cc1cd0b3b42fcb70991093b4738c203e25c76841a162fc509aa14e2fc3f8971963bc1fcc70732dc1fd150bf184f90bb12e32c748e71012fc2ec4c8f31967e8e31b22ac18d07047956818ee1ae15a3cce71761e4e102d86a1162ac770874241dcbb11e25d0f0870bf20c3d88f1168282848721a344284b70f642c42ccb1262ec9b080a163b417e8090617e7c8349221767088188316e8283e4931c6878499e61e63e4828e12165683c90d1a63ccd7234164848498f340465884a1e384196848e91265687488b20248839901264264d733c0ea2b89920a3cc15c4d8b218c26c9309312245495041873126859421e6808318739263cc5090e102254778d720a678819011ea1dc408ef18e454ab09319a22c509054351109b06d0f31fc831131ea3f4930e92ec3f47a8ed1c23cc5f8e61d228423cf519639cd30399e636c5089b17624cd920e11620418c478e620c3ba064f85d88312e2dc3d83c95e26c33c4f8af24c33cf33ec1a27c8eb1ee3d4418f321e22c194418bf4242fc3c93240c24c234f320e2dc578793ec3a4798f72ac43422cf515e106888db2063dc47a0a1f224c658f534ca3)
(br 78
(k 8 19 0x591020d64f8630d91dc688f91d22cc2dcbb0f936c2ac578eb0ab424538848b314e2f8f91c61fe61a160d620c7c8cd0bf3cc398a31ea17c32ce31a2146618d93dc578c62ac698e11b20fe5190b0f938c444848e72168a8889d2146324c30592cc444599151ce80818c8115630cbb41c32c32d0b1d636c718379662024447c8bb1846983587c8862ec990731f22cca70eb15626c6d9a21963648b08b1321c4930f91161e4599868784f87b8d63ac318d11161d67c8c7049a2a6d8e90db1a230c458f92ac24c31c7c95627c61a1622279a261a60f6399130c624c5181e8c913e8584f96636c798f91c67d8558ff18641c2bc6193e40429c688fb18622d0f0c335c30cf90a736c2ccf30c339c25c3c8ab2dd03)
(br 108
(k 9 25 0x40c8385d8fb41471820283a062bc698d13ac2dcef1ee0fe414808839d638c41cf70f727c579862dc6b8ab1aa1a64786194e18680a0613e7b8c71be1ee758ef1f6798829ea338bb02e0ac6983f11e32c6a89915a37c8090715e3bcff0fb1de38c578ff20e3cc808f73843ec8390516e3bc284e11563cc27c709052cc354598ad325090670c32bc424c71a63dc7a82c88112a4ba1621242c569f221242c508af1923d47f9fa1d23546b88f1ea116568991ba1561e4b70ab13624c4a9c21aa2dc56a020d63cc5982f93e16e2cc731c615a4d8569268483390711e2dc7a98620a0fe598811fe24c6a8af12a7e86a8610da1fcf943c3d42b5011d22168486d9e6384738dd07f3e4424cd0ad0611b4a708b20631cfd08b2bc28d0508714e2bcb344c2ec4f85d90540c59863a162dc7f85b9033441643fcbb1aa39c5b90b1a2778598d13cc42c738708d72dc798ff20444c778b31a24a834cef17621e5b89f1e636818cff16e39c7994e21e22cf90a30ce29c43c6d0d12bc34c972ac43c4f89715e2cc6898688810b2b45588d222254670db16c8284993e6384d8ab103424598ef1f63f83f82cc7f19ceb06f08d20a2d8b71052848797611e204438891762a8878d72122dc39c6707344c779070671a6858848b337c204551f63ac6d04388907398e378fb19c19cdf06710e3685b9020ce758bb3341a6068fd0fa2049702b24431c2f8cd16e37ca308d08634c398a31be3ec254eb08112a3ad0f0c91aa2847f8e127c5995e15a7c8318450b22545985d0b30ba6f8568951de2cc670b33f429c254598fe2481d9321663e4b70b711a3f4811e515)
(br 126
(k 8 22 0x808f50ee39c888dd244244778db20231c4a9e60ff244838ed2123ac808e21262bc4a87121244432457a1a31d130c91663bc791110cd36c690488df1fe25cc940c254459031264444b9f222236c598bb18e3b43b47790f22622c8682495e3542bcb34242ed0309333428c49903116444f92245586931c778fb1d616c24cbb0bb22c6d88599241c36cf50ee39c11688a061de40c6d9221222ed0107f926599321a60da888b32063545d8af2041fc1321e9762065184090325c3bc7910522c1ec498bb21622cb307127c25c389f213233c0d8cb1121d48288f1ee27c43cff12a374899220e220437909122369d22222ec8a8952263fc8589f18e39c6a90107936c2ecc910943420e64a0638c4245d90f264264f91e62dca1)
(br 60
(k 8 19 0x1032ec20e5d9923cc40c7d93237c2dc818df1e641ce11011c2638708bb202518434f520631c4b8a13dc3fc509a616e3bc5f8cf1fe2063bcf72264146f9d236c538ed1f6434eb18617680824ceb3fc7985ba0619e39c7f8f344c374708c937c7b922202324758f31323a47b88b1a637d0f0490a11743d8b70e20e65689905ba06204878ef3a4cd0990c21f47d8ed04999a898d518621e7b8b71de22c24c973e421c36c890c612a6484a8da2064048b0d5434414ef0410e25981f8a312e21cf90f515e37c810450cd22c8186f1864884089521a3e4a105691618c6d8b308b33c7d90326437c3787d13229ce10e11f22845796e8a8d331c758639c625c438a71c2324518499be2fc244668d317637c468a31ea8388a99e19624c678b32068983bc31a2a44c818c33dc284819f618e1567c8e9122284778b31c2878618a105924c21c450249de318b33fd09)
(br 72
(k 8 19 0x11620e5d86d8649be35c619a6176768699c624caf1a62dcaf1a68685093e44c6d8c340c2bc5d8819a6778578bb39c1863d5033cc2546d9071463a46ea161861aa5d9fe798e9222374898e120211322c6d8e137c40d070ef10c7f8fb21619ccd05b8ce1862b47d8ed1aa434838b72bc24c5099a19a24ce90d11c2404338b313234c6d8e9154eb0a30ce30c18e459263242dc4588617e5985ba061262847a9133ad0f0df0fb334768eb1ba3d468861a0236c778619322063bce918e1b6709ee1aa3d42b5010af28c22c57a2215e708579921f63bc6490343c3ace90e914e2bc618972067b85091120624c32c311de4347099a15e2fcb30899165da2a0d616e22c51a061462b4d11de15e5983687191619e598d14142cc2bc7f1da4382eced3a438476851a0a3dc748a727c186508838d51465792a20627c868c32163bcdd1112fd09)
(br 54
(k 8 19 0x42c898d11d612e508458b71841cc690691423f8698c91c42544b9be2264445689f1da404c7097384fb18e3547c9052020ad1ccf711125c25c4994238434c810d31be3f840d091a63382c8f9192222509168a8658fb21638c1be2dd0313e434a10e22042b4b30a131c1867b856a1a38c708fb344af1150e21162bcc928c40424903093284408c32ec2168a8970b21ee389090d219245849946748165110a20ce848310a11040487387209f1de5090b1f644c490591c434501071206748248c20e27c8798e3166408849051d62048790108b1028a8478813a4204f91a4216338611f22047b8a1384cd)
(br 48
(k 8 16 0x4a95e2fc28c9f13614643838cd31da3ac7f0d51960fe818eb3dc1fc5f8670f528c7098e37c2223e48922c21c2dcc71462fc6f93207795a21e248bf34c344370df16c708848891ea2fc808e10b73e4384809326385687a8a1226458df17e758848f51f222c708671f65182840d1c201a818c71be28c9745420a3246191234c18c778769164c84a8e113222c50a121421be45a26222224811462fcbb012912398c31c62ac9911134441c5b8d11be2b45117e1767584247317e8a8398891c430d010a122222c7588491231c808d209b1c61cd09384264810cb3e4cd)
(k 9 22 0x1c48889911240cd315e14624c579a23843ecdf097284284659161462d824cd104a284459d60d317e19c731468a83989515622c4f87a94640c1e8673dc2ac2c8c31fe3a4388a11122dcbb0730ce32c50893089142459031050ca5198e17619c6f8970e915a3ac5d8cb13237c6389716e3847343c0b30c71cc2cc5b19d1509328c3f88a8ef1e634c8891604937caf0538af0cb1f66f8671242d88b0fe8484c8a12ec284459110620dc248c70ad13e18e3385b1168a8284448690b639a121423f8248c70fe579ee1de1420d2568e90ee2dc2544088f444731ae0ad24c408771425d8888c325c3e46986922242c689460ce1a44c88132c18e3e4348db13e4047312e28477843889196849ee0892843b8fe1423444f8b31111663b8812bd0f0768ce0dc3a4df09e10c7c8491a643c7d8798190e920a3b4670a122c7f2123dc212444188dd1da4046717663811e158df1ee129091cc32c5b8a11be2b44595e8199a0888934249707a13c8aa1222a779051da3ec7990731c454250264689a64b86e0fb34c5b04f10e12e2b486a2a7b824c971966f819c80825454838ff1ae3dc1b8491be16d030a10399a26395e10e1b638c698e90fb1367b8699d68a8df43c19c7b8df00d0ce3546f8e90e118e49a121dc1ccaf1fc2b43589f14245888893206518bb0990994244245d1090c43a8508822227c8848ca10e176448651d61d451111206749010670df2bc5d8a30fe1d4e1050a22404448d2132284328508fe1d42645b8e9224519a215e16e26426469142124731d628d0b0858e61d437c8b0751bc2844a8af1fd130829262846f8eb0934547b8af1763885783a4799a23b4458991f6398bb0af1fc8133455)))))))))))
(br 92
(br 79
(k 8 21 0x8a8f31fa1ae768d90879da7882aced3bc22c368971562ed1105d2263a4419aa1261968a9111766483a4c112244c5d9112cc444778e91153cc769b6222234748ff0d220c598b506916641ced40c25c87865903126458419151aa3f84c9767c8749131aa324858728dd2267b8f109740c7e8f91fe5b88a8fd0fd2bc888579761da3ccc13d4304768691fe1363b4559ca2bc25c8b16a15e2d4459063cd0d0c91d21b61b6648f31ca39c3e9961766e83fc692cc7b8f51ae3e4454878cf38c21a888cb1c63fc7c8d72649d09d22a13a3289b0b7222264769221365a8bb30c2743988990321a41c8b0fe2ec24cc129c0f64449d10d12a5785389930413a538c320e284598f53643647b87f1862bcb54143943047890b3bc198db18e3743b4489161be3881e9ea364818818f606f244559e620e244c307d13a7483bce92d4a3)
(br 74
(k 8 23 0x519da2ac4c8888a3104ef16a3e42648310d1321dccb0b513274844473a023cc7b9361d642c728f91aa0c23047e9ce136878f72dc39c878878c13e4105052063ccb307b07b1dc69839477264768809224544550d1151bcd70818af0de6b8e90af26c7ba120a611a8687b37c26c15d0f1fa23c33c531de1fd1306f13621c235150df1fc4b8fd14641425cb73ece716e36c7691120a42437837a163ac818df07f32c578488fb35c7b8578a33bc2dc4da1e1b224c4291144c2647c9a6448414b30c928c234971560de2443d96e21a2346793611a2dc4d909156578658ab16626c579da0be1bc6f8973ed0707f08517c479151da1be4882d21a20e4d90919e618708fd1da3541bcf91b6414304488612dc3b4458bb2cc24caf0af3bce3)
(br 64
(k 8 23 0x10f18e0cc7e88b22608444c638961ae4383b88b1de488879d206b2443f47920a5983a4fd1be6483c88b20c3245589b3dc2cc868c71d21cc7b8ea1c618629c7f9f63dc7e8a10c32acbb11518e3647e8f71667985a842a2a3347488a9b22cc558bb36c2ec4d9151423b437c478ef12e35d0d0fd18643cab07f93637c6b8e320e5b9ca0c14147b8db06094e488b70fa37424ccd1fa1fe5da061de0ea879030e13247a83586f9ea44cb30c910643d0d0ab1925d8214c91ea1c4768fd394af10f0da2141bcbb1fa1367287b8c12d41fa2ec649031ee394619a6176608fe10a26c61087093156879167c84d8e522a3f44550d1152646185096e11657850976176334f90729165a8479de1862ed030992cc39c418429323ec5a90531c26c328f32ad01)
(br 76
(k 8 17 0x5d87f10b29c678e31da3dc24c7e86d91e7284543b3e51510e36c5189713624c538539da2c8538498b27783e4538b23cc778621821466f89d11e3fc3044e8ff3e42ac539de146394ed18c36c7282ca2a1cc3f8cf1de3b44ba1a1463dc28cdb1d21b68485188f1367289711121a4e87789d1e67c8ee20e25c7c84ba1e24c1dc509ee1be3dc7f0df21c5b84388f1fa43ccf09307b4447c90d15644cef22c2d44545a89734c2d47e8e61de5183bc619226f86f9821265d8ff2cc868be39c6d87711e176468384419ca2ec750dd35c404a708f10d3bc5da220fe35c3889d10e11a5d9f20a210a6e89711e858868b51ce24ced04d883404cf08b0a62243a8e705524c5d89b0fa21a3345d8fd1cd0f0f70b51a47e9152121da2a8d73ccc7)
(br 85
(k 7 14 0xd73dcaf19e24c33c8b13629c5b84584293687842966109186428cb2062bc5389b07090a2cc899051b626c4496a8383c8728c92241946e8f31f4538728ee1ecef0889b640c2d44521e42c2226d8da1de43cf91072ec1b45a8d32cc8d08714e2bc6b8579ee116678bb08b13641d0f2841d4368498fa214468438fe2ccff)
(k 9 22 0x8706944c4890321a1761827691a20a23cb708d22c6a8358b320a678713cd0116e4687d0872142350d10d23c1ac778c12444043c90d10a298fb08d1942dc57a260f22142ece91e61d2438c13d416a324878bb2343ea0e30ca703487911e6d9131133542243b853a0e1d4b70e11aa3785b85b99221e3a8ef1da42c14ce121c1dc6d88b30ca30e108732407e889072163e432cc91c23048d0e10f620e7c86691a5b84388d1166785b8b31de234d50e50ee6192e07da0238c778f60be22c6190e116116808c60c6324444871c2414478478b33cc60847836966748c3234116438db1d23f421d1120a3fc858519e61e67c8c344c3ec468de116444648799012cc718c71ca2263ccf92dc44c738b719a1bc61a1a1e21ae5b8c122244c3848890e30ccf27421c7c85d91a1b46786d8d21961e2318733bc36c6f0d920e3d83e48711a3b8898fb19629c4b90743436cc31071074346184690e1ec8b0838af2346189708b1ed031071b6728468869070ee6d8cf31c2343b835a1a3948187b1865b9420af32429c39ccb0c71663e488a260fe7d88991e4383a8db41c39c878ff0ea3846f21a0b31b43b88391631c41c769b64684688f0b33a44b911196304cf0c115e33c7f8f73543fc4791511633c599860b220e6490d222234384db1aa10a598c31113e436ca708d1961b488a1e5b93618e2dc3cccf2063ec164728630ee6b88a8d914e1dc818b308516e639fe1fe33c414f315e13a6b8b70bb1743cc7c99a868649110553cc668d50af13a6b83a94621a454e53bc38c7685d9661fc1e49714e0f221c9d19a7383a8691de11a598e7112212718cf1b21d27684686919e8a85993616e228f543c4543b89720a29c3184b8912cc3045995e1de3eca342c93))))))
(br 80
(br 118
(k 8 20 0x41c659e2424f31865a9e2344718c3156578719a62ecdb1563946a8af1a233c7c9d60b517e838bb1a62acf70b712e1067b8bb1228685f9ce1ca1e65a88696e3f47886195e7d8889be1ca1e25d8619221de4783b8ef1122ac4085b9ca5785b92e1c25a85d8b52fd0b0ab0ef1ba33c438e52bc5b8619be1aa5382e8bf25c24cbb44c2bc1ec1397615e5585d9f21222bca721213233cb53fc2ac39cbf0fd2ec798a71aa37c2ec3996e3842347d87b106212558b717e5789140c41c428991e63fc3fcaf1aa1fe354a70973f46f8bb43c25c0f24b9e23f440c9116a3e43ac1649739425d090930bf1fc890791ca22c4ba0e21225c3f99e10622c5d8f93dcad0778d51b64387b11a2ec21c790838f25b8419561ca4488287c9ce34c990af3cc22c4d89943cc1)
(br 112
(k 8 17 0x868f30849f640451a2227c3948590d1b23ac7b8f12ac43c3c4669463ac2749715e6184590307329c51a261aa23c3d83888f4444c82648499a18629c378e67986a8ab1c625ca34346d8c71b222c5388793230c75909214bf0148d1444738f521e44cdf0a722237c759091ea43cff0fb0c725c31ca322609a27c369ee3fc3ec518f71fe4287795e1d644cdf2dc21e7991315e42c2642dcd1116558638559ca5184c8a311e818838951462dcc31f20ca2ac688c317e27ca745443c758878ef24422c731b23c4518558b73944f8394711de405030850fe7c838c370519f2394671ce2dd131091b28695a0f633c444519b61464448a9324045b83d9e613a23c930931e640c8a93e13e36cc304190224d0b07339cb5)
(br 97
(k 7 15 0x10d1f21027d8f30c641c668df14e2c8a320a3347393a334538d718c578df40c43439c40a064582bc811f238c538bb44c3e48588989340d0f10706e2d44b90910143c25cdf1c66d84e84ea1a23c558e315e05f3ac1d8af10624c738f93c439c838bf25c42d0f20a688818f1156434688bb1b61767c8b51c64f85a8fd0c93646a8d310337c808478df20e6d87e8bb3e495)
(br 85
(k 8 21 0x43c991ee30439c4d96e20443c6f22a1b645887a0a11a7888290f4244246d8d31031bd11099061116808f10de424cf0991de38c848e51e222c38d0544c1a42344a9054244c8849b21ca608af0de2ecff05d93213e608f108d1846984d8e34250b0730c213634cc122a1de4e88522213e789aa1321547286d13a1ca2648b17621a849920ca2341c887886444168738f60f64c8878de34c454729921aa454f11360da2ec57a0a0923244c8bb20a7f8838ef11a849a2212444899010692641a46f0d11462145d89935c4d9f20c120e7a8439de35c42d092023fc1a4f90870791cc669ee2063045d9ba414a7)
(br 83
(k 8 17 0x8720a17e8490110917c6e882909334424fb09f17e32c468c91aa20e7d9221aa5787d8f92026b880851a0e3fc7d9092167a8578d11821b6848f519a3e47f8e743427c8488d10e1824986b887264738c92021325da1e0c741c4989913e354868669b635c2d4dd0253d4264bb1f688827c859be1822644f9ca2163e4d70ff3644983984e9826a8db0f939d130578913946a9071ce1466890d05fa266c827c690be2bc3dcd137c194348bf40427c7d9ae0d93fc648d715e0e64c9ba8a8364910e53245f8fb1ce3fc34841d091cc6e82984135cb7)
(br 100
(k 7 16 0xbf06a97e6c9010bf4247c8e51ee899071ea41441d151fa8885f9031a236c6e8e328c26c68899434354729f62127f88983da063ac274498e642c364868e51d6408fb11e15e6a84b8613fcb71130bf434228519263fc73a1e0b21143690d0ee20425c1bca33443448513e1467c86789d16e42c398ff42420e8084ea22434519b6568488398f920241475a2a17e37c9309f3dc2dcaf0af40cbb)
(k 9 22 0x26c6b84697e32c7187c88d3bc1e65f88d222838fb1124245191515e2b45d91a14485a2613639c48a1a0c123421cbf1a41ce468448871d65f8ef1f64346f0f91be16a778fd1d638c2fd130b510f2fc778dd3cc7d8568bf42c18e609fe414930ef0932fc7b8df1ea1b64385aa0e44c24cff093414304e71d422237c5f88f1e632cdb21639c8a88707311624c5d8872b4579022221ce5f8f62224343cc4290715a1a65197e15a878468934546f8f10932123bc738f122210e24cf909312a3d9820ea126348831ae32c1ec424751ae404288f9444b50f9204444af33c3bc3acbf0bf146878df1f6374828ff1ce20a43cbb06f8ff305150853cc2ec519051ce3d47d9b61963746d879a0e3ec7a8cd21a2fc4447c99e19e808608731e67396a1b63e47d85da1e0f25f90521242c1fc7b8611a67384ba221a66795a4c85690911a1026d86090d1b688848a0a42c3747e8751b2414af1110f11cc4b8af1a27f83dc891325d8609ce1f626c838cf1ae204b507317625c699f21e63447a8e70e7364828069f25f93e1110e620a498eb20e2c84190221281880882897304849110c1344569321323c4f304d90215a4c8fb09d1ba26c4520e2163d8f21823c4848db1fa2224c8eb12244827d051363bc838828820f627c1ca859362bc8110724426c41915122799093640da4684a9220fe4c8fd1d634825c6d8d121a4d9091261ca3d97e13218e7984e8634146d8f128cb705190d1fe3ecb710d2bc24457a223744446c8a31261a44ca2a08b364f50d93f427c828a315e3d42dc7da2242c8788b1a27887d84d96e8087887891213a7d84ea0222c4347908b0723ec8785136425c9911520a1a48889d344ad11114626414c8b0bf24c222414d122a2644e88b20c3fc7b90d12e4d9821a626c7d8a33e4d5)))))))
(br 76
(br 86
(k 9 20 0x16a458610e61b63ec2692e0e61181a0c71cc458bb0c41341899a19e4884e88b1dcfb1920e64b8b51e63fc424ab18e0e20e6899a61a63fcbf03f81a488444bf1562d4cd0d311638c5d87343d030c316a1765f90f2160ee7d8819561166487da120ee268688f91768289b3f41cc2ac7f13a2445a8809fa348868970b518625cdb17e2ac36c491f24242d44b9661667782ad01226819ea0f718e2344448790b1dc31ced10e41433c9f0459ca3e45d9ae0c721e17a2a3fc13c274488cd0c4a708b06f2ec3f87718e27cef0343ac4049d12e4245d8c71a6192448b31c66f99612e1165a89d21e0628187e88196a334488e51cc1de8890f34c29c37859122248618ab1aa3b4bb07b1563fc8690b2023950924c16a4883392e1fc6987d88092e2d44907e92e2d4190811c2124688f93342cc498830f67283089b0c41fc728972262d4668e31ee3c9ce226126868e51113442ac87a161266989b0498f67c8859e61c68a9090b320e21c4789f2221a67f82f97e358858bf31c32c8991517e31c5b8fe1c23e4888b71b65d88889f21e23c5b9ee0973247d87b17622a698bf29cd9)
(br 135
(k 8 20 0xa32fc6085587c9821644098e1468686088897e4d85585198268845a0639425c4f8c71ce35c518e50a33047a90311e8983c88b1ca4343389b19624c7c88f07925c438f74543cc2fc849132ac305051fe182858e72744347c9011ea24c72986269824a8c70d23bc8a85320e27c27c6189b444454609a21e6404771da22a1aa618df202428799151863b477926041454868530ee818638790f93046989d1b2354bf29c33c40cff08b2ac7189f0931ce27c799de1052ac4890117e8684d8498ee17cc70f91c65196a13a0c640c4f89b3fc2345f95622c4a82e8771ae4146e8e112a394559021127788f0671366385387717e26c6588543431c8689d20a51842893304b709f0c6214559031ae11a27cb71111bc658558c113a738388e710e2146c88f17e40c4da161567a81c4bf1364981748b2d4354498f530cbb)
(br 131
(k 7 15 0x2fd0b2ec853d4bb27c3485da063fc798518bb27426c428bf2063ec3496a0e11ba0cc66a2a2fc8294e13e29c7706990a2fc349050d340cab060956274e70772063642fcc91de10a3446f0691c44549508529c7696610b29c558770df2cc348a316a3746790130c2fc5583cc9d11625ccd04e9092fc868e31a6518639663642023586d9025a85a89d226728638cf3dc3dc5198620a324738712ed11)
(br 129
(k 8 21 0x2023eca71fa518cf1e642c7e8f922227c448e337464860a1a19e27c6b8ff2fc3fc6083294e36d130c908d2fc2f8ff1d64e8e70478fa5d8328e71fe25c808329a61d63987f893096898898bf2123c87f8e732415c4b9ea5987f8e71820e6898bb07334c23c4f8d322a29ccd17e3ac7a8538e71fe828398ff324334398e11ea344648eb33cab0ab14644c5d84299224c4f8bf09f17e698889b61ba8483d47b1d28284f9e620a2fcfb2d44143c8fb19e20c3ac970e73bc298609fe19a558229921f6448558c11023e4538912fc3fc429a20a24145a8d13dcb7)
(k 9 21 0xbf3ac689150b511134cf91ca3a436c759fa1d633cf50b314e2dc558c922230d0103d45990132c4d8e32d45f8b718621a759ce1d61b66f82fcb313a2ace713e344538e341438c3045d9ce37c769112023e4d70558c91b6384454f90ab39cb51661ce5d8a716e16a2ad010ab17e39c48a1a1d632d053bc38c808b30cf4444e835c9d13e8484ea0a798414b50b50fd30d111aa16a7c8ed13e16a738f318e1ce5b8a314e7b836c7c87397e5a8bb1112747989b07c97e3bcb719e29cfb0c10d31ee8884984d8ab1f64296e1ba3a44484f9de1067d8448ef0ca6587496640415c3f9361362cc889ea1be3ece32d4274598f320235c5b9861562ccbf0b71052cc6189f17e26c414ab4346a8434cb1ca414608bf12e3644994e7f82fc4e94e0f2558c31153ac214f705f956404c10eb1820ea738bf18e33cb311512225c12e7f8c31ae404848732142144988f304b70758cf2fc4b8b31822ac3dcc90d530ca30bf37c1f47090d04b334438599363ac364ab0ab35c1d4558ed12a37ce920210a2acf909f1de5b8c32ed0b29c6785398619e558b30f72ec828538c11667f88886798e5a8b709f1aa0c4558d11866b85584484499e5a85a8c12dce708a8c12125984d85b2d4618bb37c889ca1e44e83f0fb2ec39c910fe3ac6691509f2d46f9de1462ec26cb53f4454618b71ce3047e8ab09b28c298538e71fa2d4651a22ec4d0bb2fc2ac5b85593a37c3dc4e94e13a3947b8d33fc1f4b309b2d4d909f1a6136558fb0ab2ec2dcf71861822cce70ab16e42c6194618627c7089d37c27c6196a12a2243f8bb0b230cbf0ab16e2fc5d8c31ee42cd72142ac30cb512e2dc859050b73fc19c6f94e31c1be2ec639a22d4ef077946384608459125f85b8bb1566b85a9ce498698e719e1a64b8d514627c2d4c10e72fc2d49d18617e5d84f8bb3dc27cff3d513)))))
(br 74
(br 131
(k 8 18 0xd10d13cc45888a12116769561b640cc30ab26c2264f88718639c30d0b0d934c558eb0ab40cbb09d304444428cb0ed04a4448098615634c7590b2fc414709b219e6094622a43c2c8bb1f230436ca30a32266484388d1921a2558fb34c34c8990342434c519e60e7274c329cf31d240c809050de4344086699e36433cff2160e25583a8811567385193e0f21e66c8e930caf089a2232439cf91861161e47c8c332c608af08295e1a4a32dc2ec558db1f60f27587d9b219e2ad0308d1e61651309d08734c214819d64545d8af1c428c214739d6334890851366088090315e61826cd31fe384758709462ec3e8c3324b3)
(br 135
(k 8 21 0x3ac5d9130c127c29c4fa2a0eb3049d3b4468871d62260e88891222c104fb1c6404b309d16638c749011f67f8608e338413e10e4296624c74846946848598c11e611a5185da223849b1fa1de3a4678749824446883a4e7404af0f90f128c6983ba024243ccb30719c2478469961f24d8bb09322c3bd112d41e628c7e9de32c424e91a210927d1309f2cc32c288811b62149b2ac44c578cb1133a433c448d13cc1444490d1dc3ac1789b112498758891362ac4089f18c22a1648d136598798771664796e1fa28c7688f1aa0e53ec851ba38c375110e310a77830493434558388691122442d8c12dc304889f23445797e0b532c248df1761f65990d08913a434a30a32222bc3a8873cc1e41f5132ac11a44c349ba454324b312e3e48f1152dcc3)
(br 133
(k 7 14 0x14e4347d89b04991129d13186304808bf0fb0bf4343cd131151bc808799865186f91109d2fc448f90a330c7e8c127c1da4f8870a730caf0fb21a44c3e46f10d234668870971824f96a5394e74889a2226c3fc5a8bb23414cef1111ec274578d93cc334a31fa18e1461ecef19629c4f86595e398384649963544787b14e6b85388d2fcab0b512e3e4478d50973dc1eceb0eb2bc44cbb14611e6085d89718e3245195630cb7)
(k 9 24 0x3f4eb0f124cb53e42d4db0af41464875a2a3b429c6d85a9c67387395644436cb30e72ec39c718eb32c36c718eb3a4618738eb0db404d31010cb3f4848e914611a719113bc13616623c4d91a32c448ef1ba38c2ccc32d4414658ef1da1a4408d52bc5590d3cc32c718dd1ae2ac5f851a021c628c618ab1da3cd0d1d63bcf70a317e4344e89719e16a1dcb713616e5985a8a316e4f8434bf29c2cd110b730cfb0b514e16a718b31e63042cc5d9d21362d5011ae1aa5f88889d13e26c6a8c314e7d85a89f2027786d8799d6559fe1264348888894e182235150a730c4549709311a1d46a88b2123b47595e1865d8578c127c32c418ef2ac2bc3ecc30a63bc648e32cd0305f9461e66387b9761ee6185f8c33fc27cd709f0bb2fc6d92e39c39cef0c31f230428cbf20a3846d8f327426c26c690690313244093e1a20c4848ed224344bf1860e62248b09b404ab0e711628c448fb0e93b422467996424245110ef40c6c86c9865987384991223c28c678de26c0be4495621c32c3dce903a444869011de34c768bb0d921c8d039c498be6093e0d26196a0c139c39d111461467785f9c236c7688485318274840c499d228c608ce1092343990d1a23b4f30bb0c3444498d51824783e467936136888e11223044f8c332ca707b9462747e8810931e4448709f22ec3a4429221de2ecc90459263dcd10f91768887789f166234f10499f23ac4891510a2cd0904792620c39c7d0f223418c7389a1d4c12dd13))))
(br 72
(br 135
(k 8 21 0x10d26c6185b8771c632c8893e20a778428e71b26d85fa0613e43425cb508b30c27cdb2064984d8931c63cc6d8cb304304768d117e17e868458d64148184590d30c444ef0bf454a30b70b744422cd91ea16e6590322a16e618499ae1267393a789091c216c778d11b20d2384848e60d14546b11518c394398ef4444544f8d944c8081a41d9e61825b8cf1113ec8b0b726c182798ed10e1825b90128c374729861be3c4274b709d28c4788518e8194e2061a480872902434518819261261a4db0631a222cc32b413e4682888892e16c3c8bf2dc27c4b08521c7390104e9026d87987511a4148690108739c930b71b60a2888ed30c1e45a8c31f62fccf0eb14616e848c30b72fc7799210a126186428cb19c4048f0ed304748819468996613a44c718891131c6848b31da39c1dc49875102414738b710e608738930e72248a873966458499ea30cbb)
(br 133
(k 8 20 0xaf1f61f62b42bd074542bd0109311a41c3a98207529c8188710236cbf09314611257a261921bc7984da2624c4384b8ea1266396a08d444428df1fa22a3384998240c4547d11328c304af27c21c444b508d2fc768e708132431c4990341427c468d51de304539031d4b705f08d3d43e8b51fa1de248638a310e324fb0cf2fc1f45a8fb38c3d44f99a1062fc5aa0218e39c5f8ea1f62fc758e72dc2224f8af17e1c45188f1c289966081182828204b336cdf16e25c5f9151ba4447e82d3247f8608b338420a538df15e20a5a93e0f116a829da1662dc5784995a29c6e9e60a72cc6084f95e318568af2223847e9aa16e27c5f8ea868248930932dc6684d8b314e44c778ea3b44281995e5d82482499e4347587516e38c1d46797e1ae2ecdd0cf2ccc3)
(br 137
(k 8 23 0x41c478d729c41caf39c2bc6f1da14e41c41caf33c2bcd50df20e4549f0a71664385786914e166468dd0af1ee738579aa798428d52224d84b8af30c41c4388893e24c6193a12627c598e10ef1a66789b13a608fd06f19e15e24c9f06939c39ce10678e62cc7888898e38c7291a11a3cc750e72040ea6789f21c092729865a8608cf14e2cc618df11141ca308d0c927c29c9d1022bc39cb310e30cbf09314e1e663845a1a33c20cef09f3dc33c799020f733c799153441a4c30af0eb29c4d9ce17e0ea19cdf1de5996e12630c5b8af1ea4046a97607d2bc4989d03a95e7d8df1a214e618fd0a72fc11a5392e14e2fc4b8af30417c718af26cff)
(k 9 26 0x6986f9361be538bf1461ce598599fa10e8487497621a39c809051ba6d8c310135c3f4749c622a788454cb2d4e720a15a598a315e23c538d517e434679090e721a1c4888df1aa4248288738c21c39c931922bc678db17e6986d9ae7a821d110b311a73846a1a11a378751111663d8569aa3242d47a99e1664547e91127c1b6888bb41432cb73bc3bc2d50121a3c47a8d520a2bc848d922a7586c88292614e2cc5190a13e304af0b53d42d4598811868084786196638d110fd18629c4e8af16e27ccb0a715a2125989f16e2227397e15e29c2cc8488f0f624cad04930c5b8c9434f308f09d30c638a70a716e20c788658a730c35c8f12e5686d9360ad30c7190d1de3ccaf10d2fc3cc9f0a713e30cd33dc4044383d8ed2dc8685b8c310e36c690871862b8618b718c378434599c229c6b8cf24c24c304af16e4f9150af1862dc39cfd05f4344b8ed1ae29c2dd151b227c6e9020813cc6189319e27c378db1ba4685189f1b61ce3bcb31863ac678ea1021ba468b70ea1bc4f8d910e30c6d8934143c4748a3354434368db14e37c598f313e39c63a2214e649f60b511a4e83a95e434274c30a724c24c618a721a34c970c310520430cdb0c31e64684990e0926a8368971121ece12b42d45f8af27cff04e9e6166738ff1b608b2344995a0f61bc3b8570ea518970bf15e4f8c309f06f33c3fc8112630ca70790961cc768af0d91e27585f9860c14147987935cb70af16e64a061051ce5b86797e36c7f8a70f11a23841bd111020e65b85ba1a10e4495a14e19e4496a16e2d45392e1b228c9f0b70b73cc7f86c9ce27c6795e1aa39c4f9112ec384444d511117e2ec7996e3fc33c7b0ea13a4382d45f93a6d85a8bf2224fa1211a2d4568af20229c3d8538af13e274813a42245a89b14e1e6578bf32507))))
(br 68
(br 135
(k 8 25 0x354848e121a0525f80a50d23c7c8d11ea3a4718848f919e3acc30bf0d67982187f222344678a341c05c14a060b70a4fb1ee17e2dc2fcad06195a298638b715a598618f90f92ec608e123c24c4796a12639c608af09315e5985d9860f21ccbf1ea09e1fc2a96a4d86f8759163f4619461263d4818a31762bc848d117e4fa2605200a5a89d15e3d4718fb42c26cd305792e15e4f85f8fb2745183c9361362bc4e8578d216e3e49703792e8185794615a4f8569b28984d8a315a7187d86c89b204709261c63ec83a221d82b440926274608bb16a42c4d8a335c26c4787895a2265190b09315e608518ad16a21cbf0ad12630c5792e15a4e8898ad20e28c9f17c28c44cc10e12b474860a1a2747d84e8e72ec8384685f93a28c5696e11328c5696a388578608a316e4e85191a2fc728428af16e2049711311e41c5f90527c3b47c96a146499ba1ce24c424888d12dc7a8d716a21611e4095e1462bcc10c1384ef)
(br 137
(k 9 22 0x6d8ab1e61c64685109b14630c468ea126116558b7166274569c2102444fd06d97630cf504e95628c28d1113e2cc7e9aa13e28d0519e2062ac4b8e50ad12e2cceb09d1662bc5b0ad1862ac6d09f05b2acf70b72ec1b47285f8e522c59946116216728ef13e204708db09f2ec5690737c3d4408829b226c7296a0e517c3a8810b715e2fc8b176354fd324214708728af16c26cb50fe3f4888cd3b4204fb11636c6798e1265a8d70cf1fe4b8870b5116558499b21fe5d83d4571263a87e8ff1de2ec678ed2dc1da559ce15628cf707390221c4989f166394328ff1768898212631c5685b92e30c3249f06b12630c4d95e13e6a84f9c211116e7f90b1ae30cbb1461c242c434729e616e379561fa2ac4d8c316e2bced057a060fe4f89b1468282bc9311a2ac3f89f1462ecb33c4274578638db3cc3dc739072ac3a8778af13a2ac7692e13a2ac8306d1ce30c7696a08f1b44095a216518778838b60c442c8519639c888b51765986187f8b325c4e86195a2ace53a42b45d84e88d2dc5186b9563b43b45995e156444288d91b64b86b9031b62cc33a0a16e414dd0b71da24c4d9052d431c5a88d1aa3945b8bb1c212e2acb342c40c6d88b1ca61a121760ff26cb71ae41c8288888520e598e713a13a25c828b72d4324678b720a5787889316e5187785d16e41c304e71e6559a21031365b830c8f2d41d4850b732c7a8bf08711e5685f89724c2dc3a8970b62fca309339c24c5189718e0de788e70fe11e13c851360fe4e832a16558428729263d4568a32ccf9)
(k 9 23 0x8488f1fa1be658b30eb2fc21a759ae38c20a759ea21a888444b51fa3a45d8c31c64346a8869e23b4758558b31ba829ce15e24c8a8849561ea4f8b70699562b47189f16e8882d4db0b534c444c12122bc598eb434ef0ae5996a2ac6aa121921b4fd09b0cb15c4f8b215621826d091ac5f8518f538c454810f51de27d0505a9ea2dc5589f4441c4778dd16e2bd0d0a3156434d13cc1f4759150b5444618bb0eb2dc2b4830e726c3acb317e146658d73e42ac7a8cb1de10611a394f51d222c8688f1de568558c71a23bc7595e1de434578e31f230c9713e13e5f9ee0e12bc458c3111182468c71f24543bcbf12626c1264b966374234499761de5b9f605b9763d46193a1ca578ef0b727c3ccfb1ae15e2dcc110d2fc2dc4b88715e3d46188893e17e354718d91f24795a12e2bc5d9267f823caf0bb11e2dc4587797e32c748739f6568618ff15e4f84b9ae13e1965b8ef1ea2b46885b8ad17e16c45a1a16a608fb27423c20caf0fa1826b8bf17630c7587a8c332ca30e11050ca578418cb1a43e4eb0831cc5f8c32ad030db13e304698cb20a30c3045f9463d4214818e72ac1462ad111922dc28c3dcab3e430d051fe1ee798719361ea214cf2d438c6990305a4342f8e51b616a17cf30ab1a6388828ab21212e888de0e232cc70cb1463ccef2b41c43a8ad13e1a4258c91da2dc7a8e722259a0e09b16615e5aa1a12e83815d0d1ea21ca30b524c2ec5f8af27c17c2e8cb09f3bc3790512620c5a8c91ae2ecab0af13628c5585197e5b85d9f613628c558bb16e3ec6b8ef3e50b)))
(br 78
(br 96
(k 7 17 0x1c2558d51262044249f0f319e2c85f8d241410239c7a9d240c68882a1224cad10d1261b62c8f32022ac2ac4944427c6d8ff1c20ae799661661a2558438e71f6498e31026c8469f208d3cc4988888121c6e90d0d91066b8ab2025a8858ff1ce3e46794e1de0ca2348989b31c2ec4990e2fc04e2e9ae41c21ca728c3fc7c8b51ae1f25f881a0a4544f8829ce404b7)
(br 137
(k 9 22 0x2144546d8a71ee4784290613e17c5b9031c63bc728f71f423c6d0db40436c7f8d51e63a42e8f91861ee5b8798c307e46846a0a1764f84f82e96e3188199e2c81f43785590a0fa2885d18623c1bc8d0ff18c2ec833245b8921649708730c288658c63bc868cf0852b4578f320a3c40c63e87a35c21c618d710a1bce109715a41431a021922b4e918427c4389320a0af20a3e89b11e28c3948721a1ccc90b52343dc4f96e18e3bca70a70a70fa5583695a31c2b4b53841f45389b08d24c479f214e2ac5b91615626c6a8db2fc690390f31b64688588a126288858ba1b6318798db1e23485d90b15a378439c21b62ecb70af33c3945a8cf06929c324328ba3a42d5051e220a709563c826cdf0d517e2b4b70b727c5d85b9560c64585696a07316a5b86715a27c7d0ad3842b4fb07d13620c5698615e0b2888d929c8105105110a3fc5593e3542e8e119e23427cf302ca061e425caf1b21e64287091a3782bc6120e174559862222b4518ff19e3e4468d51c2498538ab0a718e5690707d2d4798bf204d1)
(br 133
(k 8 20 0x1863090709a2cc1448d0511664182497e0927786194e688308689de2cc468bf0613c47c8cb1ba848308308870ee2f849104828688931563e50102d4719c24f9051de434808778e12343dcf120e1a27c8e20fa2bc3846a8a230c558410f621cd907b1561de30cf91aa1566585d8b523432ca706f1b629cfb05d11a5f8468c341c790bf16a2cc2487b0612ace9111107186688dd0d13c47186120a09b2347921a40433cf90cb16638c839d211a3884386191a4f8b216622a2bc4f9a23ec838df0f730c538e50670ee21c538c720e568748492fc2bc5f9b20df124838ad0e25a9021052bc4d8db1072ec7d83cc492d4454e307d8ee3dc5390712e56824cbb15a38cef09b14e20ca30a32fcc9)
(k 9 21 0x2b4444cb20e26c1ccb70d72ec3544b97e1ea08e7f8ef2cc32c6e8e71b23d47490615624c6190f11a35424d0516e1767f81dc749fe4143dc8a9053e43fcd91e215a2d4e708b15e2acef2042042bd0541c43c2b4ff384e301cc6a9568790d0e32dc3d8558b718c1c255a0e1a61e28787339c4181e50f24c1a68390f36c3545b85da0e59887845a0e618498408e620c1e4408bb2cc6987c98615e2d4558b71f2718388df1fa3e45ba1a7f9d61ba26c658b310238c20d0d17e21a77855840966136578f51462fc1f4788c917e5ba1e16617e408af1ea4351110d17e2ac5b88d2228085784095621e1dcb316a19627c35c8115e5b8414b315e2dd0d3fc26c5a88888119239cb717e11a5989f1461ec0be3d89b2bc214579560f22b45a8b311a38455996839e60e71ec618568e713e334749022343785a9b621c498569e615a10e5d8af1e60ee5a830ce122a3c44f87129c15a3496683865861102678568d519245479863a222ec7c83c87129c1e4b30f328c6da1e10e3cc698e31f22cc33c598e31e6408db0cf2342cc439ce354648409860ad1aa4088d27c499fe7d87588d18632c2348b0b744411a888708c319e6585587b11e33c5d08d3fc2346f0a71564587f9d620a374db08895627ce90539e22d4b71a42d46e8c320214e7885b8e92bc7c8708fa08d1ca788be3c825cab1f6444d12fc698af1fe3ec8a8e9202344708f11ba1c25a87c87ca2a468468419563ec2dc931ba8283487b93e29c678ab0fb24d110fb0a72343c4b71a28782a8478d217446a1a3885b86ba0a2fc5985999a14e2cc708dd27c2dc5f89f1fa5a86695e202434830e115e7484f8b736c1f42bcb71a27990215a25c4591517e1161ecb70bf30c1a4838ef17e3acab08317e4145595e21a17ca332503))))
(br 90
(br 64
(k 7 18 0x1562ec659030f2468888ab2cc234830bb324214c30e1156578888af10a3fca70c1166438d90831c62dc235130af30c2143588315e56861a063648f1130ea1e23ec7e8d33241d50322a192868598db1c23e45f90622640d110db43c36c2c8e731c364bb0770eb2cc44cc720636d0b24c1c23d88f0e120a3dc728ed2b40b2248e53048382dc5930c9f0ab0df42c44c8d1f640c6ea0216624c6085916e1ce17e5b9b20592dcc30c341c97)
(br 60
(k 7 14 0x23c2ac830e72cc44c468690de1825594e11e5b8c310b1f23045f8608ab39c3ccd30af43c619262e86f08f324768cf1b60de42c3494e156418b718656a0224c5d8c315634c6d9070a711a36c49a260ca858fb21c3cc404c70ab0be1d42dcf30a21ec17cb338c2ac4998210e68837a164d8599090fb36c558ef0b31cc2cc7c8db126608bb0d137c3bc6090b23c22c599052168694611e2bcff)
(k 9 20 0x608818f91a4404e109311623c41a264143ec4f8db21640c4599214622c22cb309f1ee25c7f21215e418e210620a4f8f313623c3d8c230c28c5690b15e4440a22ac43a163247d9a232c1a22885791e1645188b10e0ba4da261f61366c8af0af40c6105b8ad24c4f87b11322c6c8538fe13e22c499061f242c758bf26c818d21a619c7b8831132bc8487991627c710e11562dc34cff09f15622c6e90536c2bc97304750e912623c518f308f1247d828a06568f30fe20c5382c92621c4787c9161267d8858bb27c1032b47da26209921ca384188550ce14e7d9031032bc6108a8b324c55887136166518d2216444828ff1e636c5b8ab1ce13e749010e714e23ce11c42bc328731fe38c0349b0af28c3e4f136433c708f722641c6d8808a31a65586d8b321c384b707b3e4c11f42ac4d8708fd1e2388eb0713ec808f90eb2264447c8e31f66885686904d8d238c2c8ce0d2358e112e1c257a161062bc618f118421c5f8b31b63a42cc5f9072261a49f1f2404c10699b61e6498849f22ec1c48b0933ac1c6688d23ecc908709b3043d88592630c4f8c936434c6089f14613e348c912e8190a0c72022c82c9e2192708434c942c15c868e306a1b441d13344176538e31d64047d8ef10b1d63ec659b2288324e504f42c3bcf70d91d2818788c90ce188af0558ce2bc7291520231ce118428c5688f07325c15c592121c23cc789b220a21239a1a15a598699563887489b1961e2598719a2146838cf0e13ac384788e2136398d90714342dc388e12ac33c798871c238cc91a43945f8f721a414438799da1ec26c9f1562dc3b4cf07d10e6d84d8830da2cc5fa160923e4973048d)))
(br 86
(br 100
(k 8 14 0x308fe7e84da126983f9e242c455031031267582ad030613ac7d8b33645712c933ac3ec6d21e185130788c24548122c4f1d22fc6d8fd1d63dc26d150931164246889b43c851091e211a29d1537c2065386792621c4786890d27caf11a458d910d26c5786c8823bc7b8578d923c33cdf0479b237c4549b29c2bc7b90e3c8eb1fa454db2060a740c5f8ee0a24985586d42c2c844cd114e24c8b0db27c1a2579661133ac658db2167792e719c63a8eb1b61fa878f720e1d61c48d0d20f61d6389f60de3682cc81a263ec850b321a36c790f91c61b42487942ca3)
(br 108
(k 8 22 0x898bf1e21a4184cb1362ec458a31262cc1a44f89334c37ce31130da41c4b9f611a3eceb0971468584788595622c4f8b71262488990b0871bc7f87b10f2dc234e70e724c4f8b211a1d42c84d8871a44f9a211a2ac4d8a71ce1564988713e6084584695625c7f87f90a1f25b83b8d30ab1d67392628c2fc9f0a30f61fc5388713e25ce10971aa2cc538a31ce7d87d8e721e22cdb0971262dd0b1c42142148d08d3042a88b0e60ba3046d1aa1aa26c6108511a7086088b1d4f30af1360fe7384d8bf2ac2acb71ee1aa42c7f8e71ee4b8468ab1e6438798d511a478558bf29c79)
(k 9 22 0x9f226214434c30de2dc558138cf12e1ca2891a12613e29c59113082468468778fb11a428248da1762147508d44d0b0a311a20c25c4f8a344c214c30853cc42446a061d21dc889032123a8c26886885995e21a7b90f22210a808308af3a441cfd0d14543a44989b424384518d13e46908714620a4989f11a11a69889841ced3ac288871152ac418438934142dc2dcab13e7184989f1f2859e213e25c468a710e7d8518ab1660ce718af0972ec214468ab21e41473a0605d28ceb384234db0930af1a246878916808e220a14e3bc870e70e73e4888a724c144348bf1de2147693e17e2cc7895610e1ce898db0bf27c39c78956414708ea212384788ab1a63b425cd11f217e8291a111234828f310a3e41fcff14620c458e73ec3ec8988715614e499366081242c9e24442bc2bc733a42bc4689b1fa3082acf11fa3343a48f3dc2bc788cd0b24448b0cd1e222ce10c31663a44d8932ec9313e33c7b8f120a444738ed1c632c6b8e11f63d4868749de6085788d17608519c93116808164e115610e5390f11e22ce50f11ca1ca3981fcd114e3ecc10e720e10a32cc721e24c2cccd1ee458718852ecf920444c2e8a71de1bc3a47b0eb1a238c8586915e3a842ca71a21c43c5130e936c3c4e3234454578f11fa43c668838af22c1a2428af20e4d8459ea4083a8c31e22ac2bc7a8851de3947b9020f12145791a808214ab1ce3b4828af0a73d4c106d9363c4304ab0d528c618a732c2ac234559d23c453a061ea40c678cb1561a50900d10a2bc718b31de40c4b8d12125b8398cd1ce1023d48b17620c414a30a31a42ac870e721429d033e479)))
(k 9 20 0x4b84396e1fe444848bf2ac2ac7b0ab1662fc930f30692dc44cab16641c9b09b1d23d40ea1a4792ac2dc871aa41c4994e1e233c7b82fc691963a4e71da17e4b8ab0e734c2cd0705f05f3b45b89343c9f0bf0bf26c6f87790e1641564d8f23fc828559160f23fc8f0af17e4444d92e13e5d84987915e25cb70b70bb26cd90e70e71e44185592e1fe5f8798ef1a46785d8ef1f427d0729c21c4d88f12620c878bb3e427c1367f9e637c5f9051762dc41966408a311113642c598ff17e10a5b8af0ff1031e67b885946334444db1062ec3fcd317e558808f316e2bccf0c712e19a5b8a315e498798ef216206838d716e36c5f93e2ec4293e30c6083e8eb1062fcb70b713425c238c913e32cb30b308527c5b0b71a41d6599ea19627c7a83ca16186678b728c3e45fa0614630cd909f1d63dc818bf39c2cc608678e71b237cbf1761821822396e424719260f2176186424972064346a99231c828638ff1a43245d9021d2668618873641a4738d920a6894e19229c404cf10e16e6086391e3b422ce7101101176408c124c24cd907d9ce24c434b725c2046093e1963ec5d98657a2613e1d27f84f96628c3244d9e611e6d8d7202166222518ff3043746089b1f2192598671ae498599ce2222cc738ff0db26c9709f1262062046a90d16618e609e65780c2649ce3c428c388d13cc1e2798c72123447910d24c4389f0f33642cc5d9fe538813cc6c90b0f3182278888e61a6758f90c635c32ce307d116414930c12cc03c7f9e214e818298cb28cab0e910d26c498a3156102324b30ab1e2848bb22242c28c799a21563acdb0eb146808498b3304b71030d21a219d0b0b2206156688db1e4375130bb15e708478ff324c343c8d))))))))))))))

set_option maxHeartbeats 0 in
theorem closed99 : ClosedState 99 238 (Nat.shiftLeft 1 99, Nat.shiftLeft 1 138) :=
(br 93
(br 95
(k 9 21 0x1d44c8b91421fa448779022062846e8f51f43b48d0751aa2c41ba1dd031f439c8d1126c8598891722648190a1462b473821c5c95a818629f63a417d0111318a7c862a0e18a2b4468d53fc354518fb42c3bc3547195a5a8f21e21f45c88911a3d4dd1aa38c3b8e11d21de738931e43d4889030b625c3d0b911a4444487515a37cd919a2d4430a51723f4718df1da1fa37cc50890f25a83f4b518a37c950b51be3ec5c962162294509d6728444899c60de778d70ef39c35c739f62223547e9fe13e1ec6b8931562c41da0e0ff214264cb0ee3d4739061be1e50b0df0f268885a0a4584c8b91621325689b0ad23440cc50932546f8329d60ca1e4a50f30dd3bc7d8fd1d23945a8931161166f8e705f3ac7d142848728a10ef0fd234769923846a84d98a14a3ec5c9627b82e4cd1462643a8971b22d44884487512a1343289122d0f0671ba234528950a31ec3a47f88d0f632c0d21223c628250250ce428df15a0f21d4990892128882b4792d4a90b50c641c4c8d51da13241c48926214284c511a1aa4d8768f332c2843c9ea12a7384f8b1126224438e9132888224492a49d)
(br 89
(k 8 25 0xff2161dc828729050ee588858ff1a43fc759e63e47683c87114a24444c7712a2244688133c234769ea1fe10e828ed1f242ccb07a9ba1d45a8771927083c8c91ba2d421d130eb20c859aa1362b45486f19e29c5187d91e14629c830791ea20c851090f27ba060792a44888b136738444f11ce2d4778e90ef434408fd15a4c835c5d1071f4568cd1ea19e4188f09b3bc2b50908b37cd904911a4343a8f70f51ca3e8fd0fd21a1021a48d22c3244d88d3b422cdd0ff1ae40c7599a498868ef1ba174424df1fe1f44686e95a26422cfd2840b620c62a122d43747490d1aa458f11220950f13c7f9111d2354799070fe3344783fc2b22c568011b208f1fe4590a10a234251da18a488eb08540c77840a1e0a120a3247d88d1e4708d919a43c5a8864249705f11a3fc8589b1f61da5285a9e61fe6b82f9d6092374469521265083d4a12c49d)
(br 83
(k 8 21 0x1c243c30ce31fe0f27985496a0a238c8307b20e6d8878b50b61bc418ad3e430ca10e31526e83747d1c23cc418b5222448809070c3284628772e41b6839011862640565a9ca1862e44d87d1e48492e0f225c8485c8ce0ce1b8cd20a0f26184b87926c7b90f40c404668ff0de0790143492e10a5c90905e8f261a161ba3c441d110ee42c419030832f4378973ac27c749011ea30c6a8c51ca2f42e4fd44c13e6484f9f21e6318648ea4142150b03493e5e8ff0a31e62144c9867d84e8e11e63b43b8c320a214274a106a9d23b48290119a458769ea4883e8db20230c628619aa0a135c628b91f64c862a22122265070358ce1e47b9011b6788248d513230c3d9921862e450a0a5284c87110a0fa7487995a1326a87f9be21e8584c9fa3ac2243e84911a1c4db10311a2244c9e21922f44e8a53ec215051420f228491103374ab)
(br 78
(k 9 25 0x1c4558ee3b4d11b64041a2778fa1463283e9fe2223586591120c1c4dd1ae38c444f90e70cd2145291116a2f46e86ea1644824cdd0ee38d050c91b61ba7c84ba1635c3b4c30850ca394649c218633c889f61265a833cef1ba3ec85a0a3cc8f0890b1344344588e21de648e91860893a47196e4a883875a163dc688729fe1226a85e9f2122828518cb3849b08f0dd2dc798f90d144444ce90b71e63a4b50eb1363cc748c3434a10ef1360c65b85b9c6136858588de142618992b412e1e8859ca1a48283496a3746b89510530c2643195a5c832c6e8e920e3cc4b9162342946e9de1222c4b70891bc0f45b88b06216c718f92d41f46b8973ec2dcc309b1c22c5050378ce20c3e9427a81c23750d0a51c2444748db1ce3fc7c8920d2254619ea09b106249aa1f65e82488d1c2768ad09b09311e21c494143c80219ca90eb12e1ea879071561c226c6b90737439ce308744c004a90e70bd104a10f91fe414b50bd1fe7d8519721f639c7a905294c5)
(br 69
(k 9 25 0xfd0be4446d8648e52242e4cf06f99e7487296a1b62d4f508940433cf30891be2441a49916238c6b9f616a5685c89f15a42c7e8b111a3d47b1da19e8284285a8cf3cc33d011ea22633cff20a10c3c92e1422c44b87d96a2b4ef0ef1012b47991317235437cc510135ca504a9de35c568828cf20c2b4890ff3a42b4a118a558468fb16226c3fd0501b16e4147a8d115a5a8569ae15a2448302e48096a414288b10ac970ad10a558488831566fa0e083186224950df284748fb2021ec3fc4899614a628e339c2ac478c50c527c2d44c90b26c6f86f88d2442d4ad05690a5c9f21361de5a85a88925c5e88994a24c24c529721de3a4688fd2842845a8fd1be4a8498c32acdd08987b0a1294448f90cf39c6b85c8ad1f2224830a51428286791a21636c7991313e558588b941c35c4d8ab3ec1f640853156254dd124f70648e12d424ced10d2f45288491135438cc509511a4345e8d53d44250507c96a27c529091922e4509ba3650f)
(br 135
(k 7 27 0x5b89517a2e45888921a2d83cc2b294508ad01a6684304484791116e2d8b115a21a5082693212a4f8a518a668ed1250904a05c8a51623545e8a115a2640ac952b45b8991aa3446b8e11fe3a4738f320e36c3d49309940476892196628e34245b0861e8f114625c5a891)
(br 60
(k 9 19 0xb506b3ac528889f23899638c42cdd0dd122329051ae0be32c17ca31e63a425cff0cb0743fcb71f42a4498b51561624b8689324186e8b50b50d913e5e96e28c528708559f27a8f3224d9192204428d10cf41c5490b10b44c4487392221a3b48d0ef0fe5a93620617a3c50b103414548559de2167b84ca262162dd111e61de26ccf09f3fc2dc798cf2225a92a1461ba7a8b70971d68287c90a3cc2545e8b54441c65e9321e239cb104c9d62444da1a1de3747a94a509f63cc6a8db06611c8885e8b52447684f8dd1423cc690893842445a99e1ae3dc5a8de1aa19e7691120c3cc749111de44c4d9091d63847692e2122446b8971ec8f0ed18625c428bd075986728619422ac19e7687196e26c6aa0a1d23946a96a20e2166188d0833bc5a86f2026e8778ed1322ac8488094a8687686f0dd1da419525687f8478fa3a45684486510a1d4dd12a1d23fc478ad3942b48d0e11e63a47296a5c87d87d0a320c3c48916a1ec6e8428a325c28c910f51325084146f16e26c5094a10635cab17239cc5)
(br 72
(k 0 0 0x0)
(br 75
(k 5 22 0x8090b17a1928691120a0ee898528ea2c43cced2d4008c51b2334128b613ce503e21421903)
(br 51
(br 66
(k 6 12 0xab44c5687d1f612a27c4c834a261e81e9c215a4444494a10b144448a526c3e42b4e51ba5c82883519e36c3d9fe1861bc7d8e3152264508831566b873)
(k 9 23 0x2dc4c8b115a27c828fb1962944d8648993b43144984689926c40cad0bd27c5c85587d1ea5084c8c308e5884c8dd20e324898b929424c52a0211e24c348d14142b44d8a513e24ced3c4310bd1722dc5685b9421725887694a15a42c628fb14a4349909918644c148470ca20c509361ca0fa508b918644c20c4787b1da4c8508dd1e22e4839361321eca502d8530de7293e2ac2ac224a51327d84a05b89f1a22b458899136188c30fb2e47081b94a14a3e4ed3940d2067b8508c917a2e42f4b10a12b4558628b91c25288989918a2f42e4629422b45883245f1425287d8df2ace503a9721be508c517a2b44a9ba0be30c3a9aa14a2b4648993b426c52a0a14a2f47d8468a50ea5c86188d17a294a11c242c2ac4f893142254710c31723dcb10e50f73148090b1623a48909514a2acc90933444345e93212632ced3c43d02e4e527c3b89b11e5087e8a2194808d70de41c284831a214a344fb0fb2ac0fa508811c22e4dd0ed0ee1ee5099211e26d050f481a1217219e5088394a34430cab0b91423144d8ef39c30c4da0a202314298d11866e8658bd3ec1de314a10f621c858b70b91124d8728eb1aa3145e8ed2946887b88127c27cab1052c42244f9c216e4c84f85693280a120c32e4708690b93242b4c50ed2942944990218a5e83a9320a53143e8c3132508298ed2c41f44f8ad22417a4c871112809e22482f4828dd0dd2b40948d0dd2943745293e1091366e92a09517a314568991563cc5284a068528950fa234868ad17a0650726e8bd16e2b44144aa1a3a4838f30dc490e71d22b4d50b1142254f505f1fe3e44d9da819b211a3d41d4ed08d2543545d0ed1f42344aa1a2b42acbd0bd0fa205050ab314234528d71263d423483136254dd0dd17a434828c5284a9))
(br 114
(k 9 22 0xdd1363846890119e3ac3987396216e4984a9560b62f44489927c124ad0658b71e6264869d6414a109913e2b47f9720b62643d9110925284f14609a224808c5162196768129071622dc5e86194a0e2508ad02b2264c8190991622e45b8a10f6142498a51567e8b61ea2845e8ff2261bc3ec651922ac068e327c2182ac1322e42b39c5290719226c7d85b90737423c4aa0a5b8830f624c659071e6294898ab13213644c9f11e132234589f6128b62783ecb114a2845589b04c8691cc9f0c514a768430f4518314469462846888693211a4344f06f2241dc9516e1122547b0b11562e45092622232c498bd09e2944a90e1422f49f0bd23c3fc5187526c493dc1320ee3e89f1fe0ec6a8738ab24c3b49b0a5404628e60d230c23cb91960be449130931364c8c52d4518518ab15a3b4830870ee20c4788d20e2243d9c66f8588c917a1f4224a513220c33c6e9262542948395620a1f4a10dd1862943e95a0c3294679361fe37c478fb13226cb90b91ba2ac5089b31485)
(k 9 29 0xb118a2845c89521a2f4568709012946a8839ea112284568fb18a558768c51722247a90721a404dd0a30fa23c4a8d51262ac4d8a1106828708a51924145c86b9326d90a13c2b44c8b909927c39c6e8c92845284a8a51424d85589914224c2849f1962944d862398f105b8ab2023546590716c3f4a504a88f2d49f0b511e3cc748cb2841c67e87b14a2f4868d52645687f8fd05b174678ad11a1f49b1be0341297a3b47a8ad18a4347d88d0e72945585e94212a3d46a8a521a6e8de27c7c88f15a2f4354ed1f638c62838a1a3fc5b02512a23d0509315626c4a8b91924044f8e11623ec4c8a53f427c5e87d1e62b4828d720e23c444ed0874344d9d637c7b81742687d15a2344d8bd1ea314b50cf15676823cb512a828ff40c2ac4c89518a3b45890113e26c7d8a50c4371b23340fb1562846486520e235031012d46a8a518a2f4568224b518a404529ba11a2c456a1a1262644d9da158558a51622b440a0a3dc3d0e91aa3cc5b8ad0ef2ac4f87994a1aa6283cc7d0d52646d88312631424c4d94a6f84989941c26c5889f12a2ac568a53ac4904c8b121a2343f4951ea192528ad0a52f43d4ed0a53542847198a1628283244188d1da3a4738e30f641c7c87a9563740d0e93ed030f46685b1fc0b116e2b45c89f06512a5084c94a7e89216227c499051562945c8ad0771f2508952d4628e68481f238c528e91ce3bc7a8ab1ba0682b45281a768529f610d1ba174498479aa1f4468ad17a1627a858a0a19e3e4ed2d4628990c91262f4628b916e112508b113e2ac568438b7254254a51ee7e8d919a2d85089f1da2ac6a8ad1072944d8f72063644f424518a907c0bd0e62b42b44d0723144f8ab1da2c426c528931322c46289f0e12ac3d4dd0a1324f70933cc2c4559aa132809fa364234508a51322547f89f0953b44790140c4901a0f41284f1462d443))))))))))))
(br 83
(br 97
(k 8 23 0x1327f87d0db254424ef1ee44c3b45c91a1ea4e84890a13a304e50e5226254a51248289f1070d72947990d0fa2544e8898b113a33cc10c912a749c62e90a4e88d09a1f41f5051091a41f4770812bc6e870a063c428cb915220a44c6d8ff12a274548608af324f50c12c41524a8b90af264529094345f0c1152274274f709d27c304e50f71824144f94a13a899f21b62a44290715e444ad08292e3fc2b47915620cbd055a121365485498227448839891126304e50d1132788789622f43cd0310725c2542291311a1a45e8b128d0f10b0ce20c4f830a0e1aa1325590b43c214910e91d636c859ca2c43a46a88f0f612c434671ca3245484899e2c46da2220e2bc428b12b413a488db16242ca333443c6c8879ea2343d4a51561d22267a9821b684886a0619210c384891b642c1f50d0852cc4b8a533420c2346f0fa828708ef2f4a1)
(br 89
(k 8 20 0x7e90b2bc7a8f61bc789111b2314728858810b51ea3d8c53cc1ece10814147f8f90f11ae4246e90f12a434898cd2023ec6490b35418c394f321a3241f889a161ba378d510b1723d8d30f33149907884b0974145c9fe1c2508d319242c1f50f2c42d47c8f11ca3f47a8cd0b937443c789fe0f62d44a8690b53e4e111342c245051051e242c87962172768298b13143c46e90b2266a9260aa14c588589020ba7784c87ca0689844c8128c1ec299d21223eced0911623fc8788096a1ea3a4a11ba3582988920a2445892a6780fcf30d61e4378cd16237c14c24cf333c2c4c513207e7e82d51320a8384c87b1e64a867889962142668f318a374d51ee5282142ba22234588889be3f4648254768924147a8fd10a40c7b1112242c4448e21624c8588f73043347b8b1132838358cd3543c46e8fb20a7483a86d44cab)
(br 85
(k 9 27 0x6a8eb20224c991d237c6e9091b224ced09332c648689621be24d0f0748b11f4759de20e264648d91ea434878b13847c8758850e620c6e89333c3b4648e11f24343590f19a2c4d709504f8d2264731f23343548907312631437c778c63c8b142c224488831623f47089d14a7b84589d20220d050d710b43c758e91621d63c8828e93bc414748b141c2245890f1223c4f71071f23dca534c2644a86b1062c47b9fe1be20c7b8931e2414698fd0c61e42443c8993ac5e84c94a6d8389091aa3f4418ff1320c610a39a22414264588eb1ca43d071d27d8878730f51242f8dd20a2d46982485f42417c670ad12a3743f88520a24c4699a2127f85a8bd1f27084a8ad16a2245e9361627b83c92215a3dc828672120fe7e8852941243c8913050310f1222941b8888e615a258ff1d635c17c26481a1e3e43d09121e4686283c9825f8fb08d3c482856992798878878953bc809031e60f2658448c53dc1a64245a9f26d8889011a67584482694a244e50388f33645a84487f32ce1071192334e91114142944a8b518a3547487ea1a3cc6092613a2645a8e912a7d8708cb1825ea2604e893122394cb444698851060928187e9111f22fc428ce1221251307f0ce3bc4285e9fa8386c8df21e3e4710d9206424668c51ba4c84988322610a7e89d107132878f93543743d4729222947f909304a1)
(br 79
(k 8 24 0x3f4c121e1ae6c8b90c1284284498bd3243f4294c13947d9fa3244e8a91b2394838e920636c7d8ed102104489ba1727887e9c21d63048987319224c69850a061ae3fc498e11e66c8898c12443c4b11c61c23647895213a5ca0a0f22843f4e11d21f63884e99220e2c4f10b51e21c4910a5122608608711c2548388ad1623446084d2e4284284b922619a688b114a0aa608748c1172294588c9244364e11250d0b1206384384a91e241c41cc91e637c7e8629d220a1421e4d91d2609ea0f233c4888b1031e244c798da1e24486694a1ea428f70db27433c6695208533478a0e1526f8374693f43cc6f879304304548891a23745f9d688843cf11521525a85a9d21524c87888b2446c84e972395010ad2062a4334f519624c5088510f3f42a4f11ca364f90a517e4344e8368a519e5a8eb06595a2d5130551b22b4658a143c41c4e90b3141e63a8508fe3b45a86f30509)
(br 82
(k 8 22 0x1f48085245a021c4488b11b21364c9b60ca3cc568d90fa304888c61e62b4890db1322245690f2224a8319420c66883e4630c92b479a161f23cc708a12021245687a9b62587c88895a4346a8569b21ac758f11c2378809072162f48290f06f4446c9ba09526418cad0f20c636c890e310c444730c116a3c47d9e63d8858889e23f4798e11f215e808df1133642fc858f120a2c48390143c304238af38c434d708917e5e9262022843c4f50f511e1942385f8fa1ac930f7435090f308a2346a90b1d615a668468d51b23347d90b1245888886c8e61e449883936898798ad224444398931e63ec990b1414224414ad0ba1e4508fb1620ca2b46b19a8499e1093cc344eb19a126788991f611a3ec6d8ad364c50210ea2b4199090e11e436c629052c44243997e1624985e8a11a224c6290144cb9)
(br 103
(k 9 21 0x1010898971d42e8478de2f4468b62261d41d5010fb204468bd2223187d85b1622443ec588b912c3ece90e5162758488b110912d0111320a4347d9e60c61d4468fd1622b4828f936c8308916234434cf50d110271869a0241c34c71895234799161c217c6487d1420fa1ea4885b1a640c4495e15e6e8488af20c1bc4199a0f52446e92e1422f45890315a2bd0f0809628294615e08d2443320a21a3e8f921e20a5c9260aa1b6708199d61ea7d86e89515a6686088121e578f60c61241a23c8e11ba1ea6a9463ec2c4db0f63ac2bd090d520c28c299d21a643c9308d2267982495a08d1544885f40c116488a12123846685f3646b04c8879468583a8d91123b47b1061c6458459a61722f47c8951321ec6a9f61f644c7a922226394359d6314730cc6f8851521c64b9111e23ec2b44c8bd4041f4a30ef1f618a8992215a1ec2e47518a24d0f05112644c2b8488ad2044f08d09738c7d92a0ad38c898551b2216298910ef2541ecfb1d63b4cd0eb1c6314e510b21e2344b8eb1f6358788fd20e44c37c83909216264c90ed20c888fb0f625cdb0af2223d46c8df37436444c8112212618ca94141d4408990961fa498f534c9b)
(br 109
(k 8 23 0x25c5e8808f61da4c86c98a2225092e1f44a8a1206394798fb1ea1ecc91622227083ca1a12e44d0909917c7485e844a22264848e90c917a264630b524c7e86996215a2f47e8b140432482a268385a9e2212234588991b23345e84e98a2063b4e10793c4284458911322150d09111a275052e42c4808650de1e4548831e634c8989720e21a5a86998a16a31480a0a0ea2f4bf0df2e4eb0788423f4348911520424c9050212e42b44c8b912e2d4488a918c16cc50992743f4658a315a2224c8f26e841c4e8f73243d8b90cb1ae41c6f8ff1b23b47b91a2643cc4c95a7c88090d2262c45c8588e93b440cf10af364235051133f42165ca12162708f91131f62c4628d34448f)
(br 73
(k 9 22 0xd5434768dd1e23e47182d82d8a338428cf11f2116284e9134314f50b9414808b6264858e31d23d43a9051f205b41ce117a3cc37222878b11aa41c7491118a1f44048897a182868469da15e1f85087ca1e414ef0eb15e378e220642c40426932146698819d2354608579e64445a9920c2414799011fe1d6269be2121ea518cd18a768f919238c6b8df1ca354e90bf40424446a1a2023585ca0a1828886696a1827b88597a318858e92020ea264c91ea4447f8508779463a44a86998a2d47b9e61422e4718f518a588658c12225e8f210522c668f31923b47f85a8911ea25c2d8c92fc6f88390920a46841c80932284dd0dd17e889a21e24448282a8c11d6588828fa1e2334b917a1052c4e11aa1c235c5ca1a1c2355090d707b2bd010c13e48f09916a12e2d4c11421062fc7097a414415113f443c6090d0c925c5a870a121ea4484ba0211a888eb06d1d611a4ba0a1823ac5a9362167c87c88912a3146097e19a2f4858b52e513)
(k 9 24 0x3e428c4d9323cc2650b0bd1d41161ac8135428c409921a25884043acd507322231441932798f50892f4588dd0cc3cc2645d19215a0fc708ea1225883591a868408690ea3e415a408b920211e25cb11ba3141d50d42c7486a91a21a2c4ed0b13841462e4628dd42cbd050a263548385d08b06d3248d3cc4b1073246c9ea26420ce10fa0826e838a1a1922a48488d1aa2c4708961922f47e95a22442ca11720f27483244c86942c718d934442c468bd132424ed0ad1927c86e834a161d5010b108932c518750cb2642649b08b13646846899162418bd3fc4442650d18a3d48390114644c708d511a1da3583d48918a40846916798ae1722263fc23d0b0b93ec629021e638c4d8cb20a3fc424c5234324858ea0b9325010fb1ea15e35487a0e314809da11a3cc76a1a1f221e688e518228456872a022e4216579fa13632cc50ff1e6315112642028586b10b32c4189b2f4631091923ac409031c61133250b20a3e47f84691315a3145c8ef3cc1d28390f3b4808899f61921c46aa1a1e63fc869c21023cc7f88d1d434c718b9192222318f30a60c5444748f11cc284830e11013fc608f91725187990b3ac991071032b46a83c946304404711ea1c2478fb109053224369961727583848f1924196237820a5c94620a758589c23e4409110e122c2f49b0ed32c1ee658831363ac9907aa0635c778f7136648414c90bf264468e138c11e5e9051da3346b8809623d48790d2223e4658993ec3245886695e4145e84b8b11726b8eb0b93e42f44a8a93d50b10b1f63345789b1f22d4708831d66a82d85f8d518c268e11fa2044686a9be1aa8583a89920a588868f91f6234790b11b2688709ea7f85f90b1723d44b8df16a23c408689011f62e4c90b91e4434fd0993842244c88f41c1545f87d17223c8d3cc7b)))))))))
(br 89
(br 81
(k 8 20 0x4699a7987a9ce20441c4d99e2645b837a162221dc6c90313652a0e5fa162167b86d0f238c7d85fa0643caf18216e5c8528f50f642c5c8738770ea4d85f2060f65785799a13a60a121ce3bc39d0122240c7a90b09d11a26c5290341ce10dd172206708ad19a314658e90790da3350108d3ec3350d1ea2123d50b21c43c1ec438d129483841cf32346a89935c3dc41c7510e1162b9012161ac4e88590733c254609327f8409021bc858d62542048910e10a254b709515a3a83cc953142944aa021527b87f9ae13642c4093212a10e729820ba1ee25a0612a5ca261a61e4444c921e3ec204f11fa40c40d050f1364b10f32262263a90f1fe2747d90b0fb38c8387c881206354850e3254275050689ea4247096e1a643c7d8ff15a35c8296213a5c94213239c438608e53b43b4b71fe3e43f4572061823b47e8c21ac2250b02f91a2dcc50849e237c729620c26e80dcd33641f4628951de2dc429c633497)
(br 75
(k 9 22 0x4243cc888ff40421cdd1b238c21ce90873bc3545f9f61023eced02ea02709822b43a87f1fe3447c89d1c213a7d8d51123148d0cd11a0de828bf1d23cc70a0e0a64043ac4ea220fc428711822163bc5f9aa172304e91051d23b4708bf41c930e711a2047ca260ed19a158ff2060fc39cad0ad37c7e86298215a428e91e620a1ac608a91f643c66a0e558174ad1a23ec408f520e3ac1d456a2610f44c3d4912342342e8e1216204cd08d38cb70dd15a41c3946e88d44c7e88397e2ac24cd50ad13a3f46e8cb3a4990f51ce2d47689311a0fe21e7687526c24c7e8f31d23b8398549da568728829da6883bc851ae3cc1f4770fd2848908f0ee2fc569b21da42cb90c110a23c4c88596e374829c66486b90520e3345a88f12a126878498852344149d1fa3a4c30a10f12144a84e9ea1ea1ca738ff2341bc60a0a11e3f45f9aa0fe2347e90116e41c8790b2b420c498d51522fcd90c316e3f4cd05510e2e4488fd314b1)
(br 120
(k 8 17 0x26c3148d0fa42c878890853242bc2bcc5126334558ed03e8ce879220fa1861548299a2dc70824d072062345b9aa3f46e86aa1e509aa43c488d72021f41e4f51ba3b416e6e87d3dc224c517e5491621c7d8e52263dc224688c51423950f1a61422dc3148d24412c338eb1228083f903324444619ae1e65f94a08f404748a120e414628479ea20a20a7a91a19637c7d0cb3f4b10509162ac478899522447284593606f22c932d43d43d4cb16e43c798848af21e0fe8988d22421c4589338c2247b8e914c2343e9622fc950529ca2026a87c96a3b47e86e8ef3a4224778dd1fa8885a8f92fc3e5070a50e93547e87d12a2d5030e52c499)
(br 114
(k 9 25 0xe924c493442b1f2112808710d142416c192d43a4ad13a0ad18644c778a513611e858529d62785696e43c910951226c82781c51317e5a9c2026c558fb1246596a2b424c569fa2944f1e413c4888499622c4d90b2640e23ec808930623acb50922746c8848cb16c0922345689e43c369222164448783f1263fc848e71d42b47901c244748fd2e42347e9090322e4649627989b13a2645b86b1aa1ce7e8ab09313a2d8358e91aa3b83a4b532c6c8898f71da11a2d49110e88843a121ee23c8489b14a3f87905b16a1e45892a1323745a8d91621e4ad17e308799131c22dc6183d9c626c44ceb1fe1e62dcb90e12c42450b3343645884695623c8589913607f2d4278b12262345f89124cc10878912263acab1a62646e8889920ab294449050992b4414b111c254568b11320645b07fa26226488889621368791a16e2bcb903e89220c4c8418993f47917e398888e30ff3ac7687f9e63543fcf91961de30c5789944c344898990d53a46c8b94343e430d133d43dcb106e89918689a1613221c5789b21644d010ad2162e4589fa1da5f90a1f619626c558a543c4e8e11fe44c1064695a11626c9908986b24cc10a52e42fc4c88d2c4df)
(br 74
(k 8 27 0x11a7b96e30c6b8ed1aa3fc808f51ee2ac5f8dd226324508eb334828fb1131fe404d306110a172878f720a4e8489c206126c214c318a34c488fb40c2bc5084ea1e38c468790669567b8819c213a1e4eb08d34ca910f1e60ed19c3ca061c630c4d9f606740cf50d71ea8284c8c31ba21a87a260f216c828f51861051e4898ab02cf70e3314d908b1362ac2487b1d63ec3888f0eb21c7f83f8793cc3cc819322dc21e128ad13a3351109b1d65785b94211e2dcb94242c4828d51e632c7088516e152244c530433c648e31d63ec798739d230433d050cf314444568e9186668619c22fcb5)
(br 98
(k 7 15 0x790ab1363388089b0853a44b11a1e5011162244288d0bc44c5911321c27443c93132294558559ce3ecf307910e2348306911a2645285a9c2344808239da21e669221ce2ac6986a8738ba3c90711a26c528528d52bc888cb2b43042d8911161ac4d9130f538c858fb1562a4bf0bf0898f2798ab2223ec2bc910af374418ad36421c6688491a214b1)
(br 88
(k 7 17 0xd31c2508f71b223c284ab0a10fe295030f724c3547a90a1a24c8424a51a6264eb0429b2334759011be488428cd08f17e2ac469be42c698469ee2128293a19e1fe758469c6354364df1ce16e41ce12a413a6a8ad3042b438ccd0b74347d8a51aa15a6fa1e1161fc2147a8e9204558204a52246186a93223c186444df17e23c9d0850ae2fc4c8751ea4684e873414fd)
(br 95
(k 7 13 0x11a749423046a84693a142448568a11823e8478731823a4810d107f3046686f93a102304a91d42a4608c915a2749107711a2a4868352643d43b48d132404438359aa24c850870ad39c6a8ff2d42bc404851422444e8a916a1093ccd10a1354a5)
(br 65
(k 8 19 0x374274468c3414414cd0df2b4659522ac498d908d28424cc10931744c8618af274d50ef1be3dc414250d539c708fa1521f44690d1b23ac6e83b4a90c26a89d0f71e6404779071d6668499be2a86a8509861863d86c9ce1dc334d11122284e8991822b4fd07b15a274769051052a42a47d8ed0f63f4798df1d26a8798ad334750469d6186708ad1d23cc37c891f65a82dc618e93dc2750120e3547984c8d53f42246796a4288988885f2a42dc759423f4f50990852844147e8f62d4668f50d21723b86692223d03)
(br 102
(k 8 18 0xb50aa4243383cc7932c32c891920e132ca50a52bc23cad08f1262d4568a90d123424d130a915e359021262d4568a51c645822464901222384848851ba5284596a11d0b0a92262942dc8911a16e5c90b0d12d49b0850a51e635c871262a41f49b11a5587186a8ad414355111c21a26e833a120ce22c4d90710a86821d032122acf508120e294469fa508818ff1261162acb50792a41bc498c310e2dca53ac374284ad11a1ba37824c6110228485a1e20a808878f32123a4769072ac9d07b8ce40c758f508e13a5088d0f722c22cb50618ce3843e86d1ee364818eb1e491)
(k 9 22 0x4596a364309091de1cc548df05d136818739e61c616a738d50e31ce6c8df0813cc7f8739ba3c8225090992d43f885089132548658e31e635ca511a23c4f054a1240c7e9da156214c10469112b4434b50b51be40c7918216a708469da4881f2528479aa5688d13a2d4778dd12609e3550d0ff3b435a1e11a29442cad1821826e8868f91228787a8dd4243cc7d8f52d41ea5a8d54043d4468879227687a8dd0892b47d88d2123b4ab21c3245a8a93ac0ba6c8d10ea3ac39c7c96a21a5c87994a304434e10250871545786d10a1528588696a11e2024d88d1fcdd10d0b71fc19e4d86795a4388d0b52242346e90d2144048f3542a44089111a212448848a9284444b53d5130348ab294388890ba1f42948d3b46b8e11723fc878dd1b244c6d06a08d2a4f506d1e4294324732062e42aca91b2488c10a91b24e82acad0e23cc2e4b70f2264488499822a8274f5192374798c10dd2dc528ea08909e5289b1262743ac990ad3d4fd0ad0f33644885b0f21ba3b4c91012742e44c8a53f43b4c1214f706490a10a488839be13a3a8434839b269876a062062b4d50851227586b84c9012143a9fa0ea214c10871263d44e864932374264499fa0d26a8c30d5186358649125a8488dd156284568d513a2d457a1e7484382950324c3548b10326c3cc9d08b0da5684e98218226c67901142204b50758e30d66b86f9e61647b87515a468528b511a3043649d15a1585c88d0da2d44f0930fe21c5a85593613621ca510f15a469521522b42a49b1923985b8769921d6748529b22e42e49d0e915a3ac6f96a0762bcc124505)))))))))))
(br 95
(br 85
(k 8 26 0x790a244c818db182224c52221a24d9011923c4758799be1be6c8254d1192206498449221923d86488a1e42243c87537c28c44901192408888771e63fa161827087b85e90b1d4364df11227428cc52a43444e9de103344438912c42a44a8a51fa41c6886f8a51ba858428749524e8448d11fc2743c9de206394c515a3784e8449e23947b8e909314a838df0892a47c87b98a3fc5884a9fa3e8858d1196202408e51d636c818e11b22c4789da1620a68387595a1ec338c10892143151311328c8b09514a0bc2b87f1923e47482b8b13b45682bc751be3f43a4852742545291214a1dc6690f24c122429b214643c6f8fd35443c3c87b0fa1943798a0ea1aa768ff3c49907e85f2242186f0d636c3bd010db2025882a489254394ff0b13b4fb)
(br 88
(k 8 16 0x8714a84834ce908715e41c56a121e43a4891b2358528e91123644799606f0ea224cb13e0b62e48720e888658a10b54045c8ad10916a1487d9d211e25c529be1723e8c51ccdf16a10c7690b1a21da21c689521527d82f9920e63c8649c61d2384b90b91d2444779323d86988493a21c3785a91e3243fc8d0873b4838439de0ea1c66c8fa10e8984387518a354d120c2846a90d18241c3846c97222412c8495a1da3ec5c93e1922e47b09734444c5c8733fc629160b541c4285d11e1ee798cb1324242d5110871427483689740c3a48090316a1bc7b8e530493)
(br 82
(k 7 17 0x9126cc9344649262046982d5011e4508799520f33c4990932e43445486b19634c4d98219642c3cced0ed26454842c7b0e66984489d26d110930f63cc658d33e432c26d11182324809ee216132888c916a15a8090510b1f4244759be7184e90b10b24c26cf71c6518498e31da3dc1ec811e20b21cd110e3404202858eb2bc24c3597a0fe38ca142426c518f905d11a28cc11b6404c5)
(br 79
(k 7 17 0x5e8cd1324243ac9d42c488c10931165087305097a1e64e8991f63b4d30c112a344769133843ec3cc668a31d287888a063846091a0eb3846989921611665842a222066086e9011ac9b0d51092026087b1325a85088d1d62045a8c1202568808429ba2f4304f52161966c85e93a28411c7d8750ba828c90a3244898b52a42046c8f90f92845489b0f3384859090e1304c5)
(k 9 24 0xc50fd22c444629be212234cd1c23649310921c1923e936212858858de1b28986c8931ee458458649367a85e90b3ec3646489334441c6098a508508871aa3e47087098a1bc4d8e71e64c8ff0f63b423c33833a0e12e428e91e62546f8c11fa1922f44687e90a4042f4751263049d085182254769021fa2346f0c11ec3043f8668e125c3a8852648297209339c3f4bd12e12e6a873a021b66285c9da12636c5e8f125438c1827192634c358ef1d61d4e110110141c3d84497a234609361f23547e83798218a7084aa223c4992d43593a2d44288d1361ec5c86a9162248882e48d32c1e44092a1127883146c926404468953042f44e8899723cc608b536c21c8394212a2244e8a13ac2845e9f61a238c6c8f31ee1f444c839163ec5e85e8d51c26292219a40c448888aa24c41c850fb1d4444950e12d4992bc4046289d18239c648f50813ec36c448628e63b45a8c90e93848722210121c3588918a1c2408f61b63b44e9130ed3ec8d0e11e63250d0831961d23d863136314991131b62123dccb13a34c888ff132314bd2a422c196758ef1163a47f0d92742f4d30d91be41c2a50136c32c3f4db1321ec458eb224404f310308737c3788889521e2f4991e64045a8db38c21c45888a0e1328690111a204ed08713236c808bd314ad1131c210a1da628951724c8f31133543843589913a2061ac4e9aa1ca354892041523144d932868768e3102384750d9099324708f313a1da6291a13222c444708f9192688879be1be7983dc9d424444649c61e63247088d132768768e1314931030f51ee699131fa14c858e310b37c364429320f6548c52f4a3)))))
(br 85
(br 98
(k 8 20 0x4b0d237443a2622619c5689f3542b44f8cd1b6395070f90d62244a88a13e21c3d907414878448cb20441ced0811f243c358d51a24348291a20e1422344f8970e92545486f1266588390a1963da221523cc24c2f14614c8386da265886585f20e4c87f8871ce3ac14caf1ea5e8578f51ce2047c8304e72c45e8748b54143cceb0ad1e67889920c3e47a9051ba196738ed29421c658519061463c88b1130e24483c48720222cd510f15288844a0e2d421c5290f1e242cad1021463fc7b1326b87c9010e734c44c438850f2304e91013543a4db10f3c46b8859ea3ac3c45a909182568658d33949b)
(br 86
(k 8 18 0xea829110c23cc264771fc8083aa0630c698c10d64d88587544c44c89036a021ac7489b41c28c4d8731a640c36c3390144c44c530573ac26c83932678878d521644c3687490121a3947a8ee07f26443c6d06d132889966c84490708e1dc6588d0d61d43f8f320c2641b48787a8ce3c4868f3364838db35c36426c658ea1dc26d0b20a13623887a0e35c9d0828ea0e234cd70db44c30c7707141c3948310d234b10c31ae3746586188b1a64688196e7b83d4748fe14c5887e9be3644586f9ae20a2dd0110730cbd)
(br 77
(k 9 25 0x889b209942c2f4d91d47b87e9424341d4f51de1ba354828f11fa10e7f8ef0ff3dc7a90d20c2743e4448af1be4346d8ff0fe419f6106678418bd3b4184898fd1ea1ac3bcf70fe0e4868898ea0fe7d8cf0793b44b0ef086996418671421066884a9f642c7a8b21961ba3d466a221a25b8889aa0f232cc11133c4910951ba3dc748f51da32c5a87f91136432c4a97a4f833c390dd1f23ec6a93a40c374750d52247887c92610b3ecd91d23b42dcbd0ed216364f50c110d3b4678f12122d4858953bcc9044c911b64147d8d627c74a0e2160833bc42caf03d27d1110b43442cdf0fb14242cc309f41c24c3a8ed13a7f9ae19e21a3fcf71a630c30cfb0ea1426c87d8cf27434d071e27283587522612a8590d1fa3c47f8e91d4898a5182384729960ea44c9309336c126658c2126698bd08495244c7e8d3274244344951de274528e50fd2845e8f536420c2951317a3dc468993ec1d4528911422d43588d17a4343a49320e8184c88d14a2f4c343c12a898b517a196828a509d1ce2944a89944405e388671967e84ca161968682944aa2240c858992126f842c791321f4b70a50d6274858a9226414488f741d01)
(br 80
(k 8 17 0x21e44c1d4951de20e528839823350b1ba1061fe1d5130e541c668a504d13e7d99e2220da448888fe7a82f8a51de2243fc7532c24cd70e11ea1c2778db1f611a384e70f53fc344992123e4d90b71de184324fb1a63fc6b87da220ee8988588913e3e46f0c91b2848849167b83bc7721e2242385f1a233417c388773ec4187b9ae05e65851a0e4e8728d70e53bc40cf520a22220c670fd28c20c4c9a20e13f4868d510517ccb0778e120a3890b1fa8396221220a6f8b71093d441c450d516e3e86091630c8984e8b13ec22cd7146374bd)
(br 74
(k 8 24 0x2c427d130cb0d93bd0f0891625e87ea060ee8487787d94632c4f87510237c6b8e10e13f432c6e8f51465e86f87b1f6588578e113e4ca161c22c4658a31fa2043a88d0a31fa3d4bd113264ff0830a2384658d70513ec348751021aa46844cd521a4c88994a1c235cf710d09217cb13cc3d48090d2163ac5a83650b2bc3687e93236c434f108b21621666a122164345b8f13dc2c45788340ced05b9ea2025e83ba262943cc7d84590a42c6f87b1466b8549061a23c4419de1a22a4708e916225ccb0771a26ea0a8790b0de3fc75854a2637c184d71ba1ba848848af3bc42ced0a51524347685299a2a8710ef202424899fa19a374828ed1de708249862163b4b50668ee7d8448d11ea434b70e90723fc3d91a1de35c759131f65e86b8308ea1dc7d8ef2c41bc3b90d1923744f8b726511)
(k 9 21 0x16a3443cca913e21c16a8593a2940de2d4348d913e4887a8f21b23d84996216a0ea4f8fe388344e10713bc8d1328899616242c798a92221e6468859321fe5182d4ed17a6d85e8ff30c2161320ea1e4f5444590ff1622344e8990d4132858a91344444689d1da7482a43fa2224c7f8e2132415010ef1327c99633c1b4334990f22743e4750970f22342948711324d1120a13a5a9a23b8588334a51f23b44e89916a3fcd11940a63d4cb1260be4087719241c7d8359ba10e528488670530ca8083b8cb04c838c91ca3448784c8a32c4ff060a162c4258793bc3a442cb13cc7d0b51522f44e8839f641c7b8ee2344149f16209a7384e8b11ee41cef0b13d45b85a99e1322a4778cf16416a679a213a61a2215240c7b86883e97a658ef0e1122898c31b63acf91051d636c2347b8931b28884e8c31ee898d135c44c688c11322c435c9d3cc2f4759031e641c868d10d144c878618d7274658298651a230c911072c43f4990dd2d4ff20c1ea3c85294621c2f42f1132c435cf70f51a24f82c4ed1d21a63046c9aa1da4285794a2741d4fd1011de5a87a97a1ae0d33b4b51071547388d1f63dc3b4468b53d4234288b53542345794a658528b51923d4588d11d272a2220e1ea6a8751ce3dc3d4688fa0d62a4850f52343b47e94a0d13b47b8b1394f30a32262f4468871ee2262745e90615244c5e9d215217a52903216344898b50cb394793e489))))))
(br 81
(br 119
(k 8 25 0xdd16e2641d45c9c22145896e2bc7d87519a16e878992162c41946884530c548709721866b87c90a76821c5c88d1943a8c14442dc5c8cd0ea7e81a8c310a568698dd10a39c5c8c32f43b45e8b71862b47f8dd19e3f4950d70f33e42f5011012b47f9031da17a2dd0f0e14447e84c8790f9204348368f9244af0d31e233cb111120242cc13541fa26470972202444ad1072dc3fcbd16218644cfb03e97a2b4668df424264589061623cc7d88923444c5c98211a2645e9ba72843ce704e90e898e120241c6789311a44426c859860e31f4b70c112226c408a913a5e9ea13a33444c3e4e32f43c4f51ae122618488991b28884e8990d257885879152244ad0f315a42cc143424c8085c986172488f521a3746a88d0b92bc2c4b708f1ba2e4a90809522045895a16e2b4f90b71024aa0a1522c41e4bd031a26699111f60f23945896e3842f458a1e21643c34ca91ca1c26e8d52223ec809073042b47e8cd2e497)
(br 98
(k 8 17 0x15a2a46920a43c1ec3c4bd26c1361a482a12608fb0872c426c498bd1f43a4798ed2443543cca915a3f443ced0993e42c47d35c25c8396e16216e67841982444e14145b8cf21a3f46a901093226798db11312e6c84b9c2126222898e31f642c22cd9136384f10971f61bd030972f4a50691da3844d8b10819065e85b9420de25d090b113e829722121b2828679423ec3ec6f0f11da468971d220e5b8768b712e2c4b9152668468b10f61e6608d721a33c4345b9361827d8898b7172838899092f435c698fb294af)
(br 86
(k 8 20 0x149050522f4fd0d61dc6b9be3541627e8fa41c37c284d110f1f4888ff0e43d40ea7e88b1aa40c8290137c610f50f542c7f9da0e211e858cb1ae8487a8a10a11c4578478fd4242e4ed0df1cc6b88e10d32c6e8f51ae212838c611e14a839131ae2c42f50130c21a6c88920622220cfd1113b4394768fd2c48d06b13a3b47f876a1641c6b8768c31fa6d8dd0db21639ccf08b1ea434688ed38c434879031f26f9361b23b45e90d09d42c41cb10869ce2148790b1fa36c838dd12a678868b11b23f44e8c33dc3b4e30953442f4588d11aa4344347d19e1ba509ca0ea2149734c21a41c479da1126b84d9b63642f50109b1ae6e86786b4141e48090d37c35c8890538c20a3e9f2334a9)
(br 84
(k 8 20 0x6883b5093743b4829820dd414e11051ba1fe769b211a194e90a540426c750dd25414a899ea0c11f44246092a37452a1a14a1946f87d0ea7c838cf51da25511095067a264684d21a1ea478cb113374d509b1d23d46d8e31722948097a2123747b9011747190114a2e43ea0a3d47c8478830ea89846a221ba4a88289b1623548888f12a8686c8f71ea1ce718b12025e85288d11e7981f50d42c30c4d8d71be17a7f8d120e3dc8785c8ea3544688892a7684a05e8f5226404619051e4df0793e437d0d1b43fc61913172254414a50d33741bc4f8f320e23c678f20f25e86b87914a8682f8cf11e4044f8bd1da8187b9ea428678888ea2c4448a521a3e4cd)
(br 137
(k 8 18 0x4044489532c3846f89538c2f4459d211e7a8d71ba21e6887090b20a22ca50a126404a21c2b9071fe274d306122c728318e1264c109511e1c26890b2023d43b8679ba6186089d0ea3dcfb06d0cb2346090721e1d24e8449ea1d45e87a8831a630c7d9fe11252827cfb414af0869421ee41c5ea16142304e70a13fc384419ba1ba224f90954147d96e1fa20a6e89513e20a4787d8ea13a4286e89f1f637ca510516235c478753343f4668dd13a414af0952f4b904e88a3fc438839ee1ee678718754344085ba164044449510b2e45284c87e9026184e9f21ce0ea418af10142c4c9032f49b)
(k 9 23 0xb741c609ca1c26e8e31621c22c47d8db3f441ccd0972f41e27b8e12122c46c99221230c3750f0fd2025e8e30fb14a579ce1c21c65e9073d5070ea27441ce51c615e24d0f0e52c4102849821ee5b84d84b97230c7197a21443c40cbd16e4a81f4bd3d4ed0e70ed2f4608c31628687684aa1e1b66084d9ce40c58876986678768c11621b65e9aa08f1c6878b11821ca3f4878d71013b4b90c114a7a8478c3434f304e8911366089909b2f43eccd0c1294294d73e432c404c11f62542dc831862122bc8684d986838264304b711a30cdd2f424c7b9ae11235cb10931b21142c4590da2f42f4c32e4ff08f18621e528830b12bc43c9b0fb11630c4689b19e6086d8af1da3f48692a37c3d47188312a3a45896e1620fd204ed1f608a619728283888903950934482962112528770af23c3450d12a19a5b85290f26c21e578913d41963e89519238cbd0d120e3d45298611e2544244c89532c449070d126cc10fb2022c47085288541c37c4789f30c30cbd0771363ecff0fb1fe204414e1162658448bd1da2c4cd2e50b1011620d66889b12e2244a8709c612e4048497a07e25435909103384528cd20a6e84a8f335c244f508d1361367f84695e3b42390b10b1368486e9c23d41ea4e8e31c22c4488d714a6998219e26c4a82f89b3443b8df1ea2022c4769ae6184e87510a20a6687e94a1865e8618da254374e110325cb94441820ea7ba1a3d4498df0f713a13641cd91f65b90907720e5c857a1e0752bc7a89313a3845ca2213a25c7a8cd21e3045c88912a61841ce909b2dc6188f1ea6784c89b2222bc7d9c61ee354869112161ac204cf20619e618971ae2227182889719e6c87d8c311a8296219a3e4838911360ee6e85886912a5c84089720e37c7c8db3d43d4c30b142c37ce32f4a1))))))
(br 77
(br 87
(k 9 28 0x1b61ac818751263148f10f22423c344b538c1f4d30a93742b43c8a93042f45b89f1b63751307d99a3c43988518a679c624c678719de3dc738751b63ec4145a8e527c808718e738433c6d8bd1ce1d51305b911196364cd10518a54a1e12243d03107182374d70e534c1907d1c22e418a678f21a23145e832394609d619633c7b9fe1f24145b8c112a1f6628768f91b436cd70b722480860a2610a6785a9fe0ea2dcdd02e9967283a8c517a7585e15a405091111f60f2679132063fc3fc5b8c541c3145e91219e708769113742a45a8bd3e41b218c911ae60847a122285a8790aa304728c50730f41e4f10791126683ec012121cd0f02b3dc5b0931f238424cd50f72dc7d88090917a3846b09f1263a8899ce13e1e25b8db12a394e30bd2243dc3a9fe3885b8c50d32f4708cf1520e10f4669b20e319d0f2123f49d0ed1821cc41c7e8ed214898699b21d27286c9b64242149d20243c3bccd10140c3e4a90d91da434d509d17a5a9921fe0963ec428cf2747290309f1f25a8c90c513a8788290d25433c5a95a7a81324287d17a274c90a23dc8487aa1e15a2444e8bd4144a8e518a06d2dc4a89d1fa314e709f1262dcb505c96e27c5e9f61022dc38d132850b)
(br 84
(k 8 20 0x7c9d23dcd5182324688a50c31a625c818c93b43b4d90ed42c7f8749e205ea227695a12e6283c96a3846e82946a8973b4294dd0752e44a8c50dd27423c529130f23546296a2262b44a8b5142274628fb17266a120c61ba1f85289331444c87132226708569862f501049a1e3dc4e850982216214509f619e6e83a9a614224c7fa1214a7884a88514a3fcb90a11fe2142647f31443c288d7202324bd4341c24e8c319a1544f90f19619e3e4758c31e47b8568c51fe384f110f0ea698d90971e234cbd08321e6086a96a0ea2545689d13e374628fb42505)
(br 98
(k 7 18 0x1724444249911a13233cf913e172608609c215a1ba4f8e720212e858e112a12638c8899a21e6d94a5092a3c9011e236c409111063444883198234c74a0a21a284ff07a95a44cd509713a3940dc5290b424394eb2f43dc5c8f91221ca4e8e30e937c244eb21e24c2145098214a204fd0e31267896e11139c5b8f92164143e48d1ae38cb5)
(br 134
(k 7 15 0xa113e3a46a8912f42947c9091c23b4c10bd13e182438db1ce254294c3444808659110e93049d0c119e39c4a8db101295131fe0ea214728469da10a8084f9072942149510f2124c82549f304b906d04ca263c8570ea19a718678fe12e858879093b41e4911010df33c6193a07d3b474982569d63ec858c11f23244887310624c7f8428c10f12e5131421821d4990c140cb7)
(br 130
(k 7 16 0x2128494225c898f12062065297a17a858951a217a27c618a51d66087191314234c81a1e3fc3b430cc11e22163047a922216508d12d4234608bd1d21827c86716a2742163c8ea13a808e309d1b23045e90f2443a4950931226196e0ea0ea769030c11841d46b13a1ba3a4669c61023a4348c34044a83b5032f4ad)
(k 9 23 0x30cb73bc32d071f6216509ca40c2e4bd07b96e4e85e8b91b6274729071827485e94a2b43bcb50f718244c6b8e11f63a4819ba0609327289d1b22d4ff0569d2344678c11d63dc738e51c26a8618eb1d21ce24c70a1e35c7f90715a1825e8b51727681166489514a2845a89d1ca364b70d9206569ea172274898bd0c91ca5a84689d16a2f4c10c119c5087513e35c2d50f19a21e27c6c8751ae334a515a7c82b4c31d6274294618cb1c23ad130a110e10e8590f0c621e678768ea294708648a141c40cc10a53ecb70c10ed38c858992d4fd08985c9ee3943e50715a3ec7e8648e143c2b4ed1fe33cb72162f4f107d94a22613a7481b12a43c6b8858ea1b24c95a3dc1d4878c915a15a6687292a5c87489f0ed3d44a84a97226443ca518211e3b47395a354bd0ed1c6224388ff13a42c4c8d515a0ea2844e90b3f46096a848364848f112e274b909913e6685c9423047e8678fd1de41c3046990914a6e8529c606a164ed2b418c4389d13e2847e8f709f304d508b1da3e44e861186224488d11ee27cf50f119a11c24c2891e1ba4c8a12dc2644a9070c32944e8d3394284478b70873b44c96a1f62844187a96a3c43d47d8db19638d0f1092b43c444cb52943ac4492e1aa224568e534c18cc30768970e2878c90c65c97a88856843cad2267a8dd1fe2647d8d50a53b42f47ba22206618e505688f3b44289d2e430c899fa0662b46e8fb1a620c9f0fb0d61f44290b12a324748f70ad2e443c9d07d15a4188193210a5e96e0bd2dc2265e9ce3b48890b0bd24c2dca50a52124c85293e2263b48890e0fa7f8b92d501))))))
(br 75
(br 132
(k 9 22 0x4e85c94a28421641c868ea0e6314a11e622cad0e92047090f1860ba107174a10f62e46a8498fb20e1ce158432743a49908b2b48797a0648f2888e11c61d25c88888b2744c8498e23441d23c9b25b85e89d0cb2846b85e9061065685092616e718569da3144144f94a3cc3a4b93042b46089d14a44c628c34042b4508b71821824985697a17a8385c93217a628d92c4438530d518c4186b1da42c3d4508e20931c47b0a13ec444e90ac408c108114a21c859053840ac628c136c126768e1404404c30932c4a905b90e414414bd1d23cc4c8731da12a5285b93e3141ecb9082996568db0c30a61acb10b71621d25c8d715a459be1421260c4b10b72948890f0b12022346e88914a24c678e316e3c8589860562542c4f514a4143e8dd15a548589da0792b44a8a11322c4bd07f19e3b44484c9622a4b90b115a22cc53c416e314808bd162384618db0b916e2b47985b8c637c418299961ec384bd1f6216618db3643d1e20bd0343c4a51c215a888990bd27c508b900d3146184c8b71a2588068b1172414628dd00d1968985897a3ec034c31b66c8622a503)
(br 134
(k 8 19 0x7ea22056274618f304ea266f9521525086b88f0fa2546e8a118a13e30ca52f4e714a3b48287893e2f4648729221168584591a0f322c7708b3e4414c30a9142699720ca344748e309d44c8388d1b61ca4896e222364548991922224181f4628f22a45c83c93201a729e22167988987b3a4ad0d32021161844e9fa24422c74901394264468c318a7887a88b1fa1e4479d62a4b10991923443485b172184489010c31c6414769011a22e48b071916748458c3206414859012c41e24446b9011d2458611520f84597a1167c81b43a8d70349d2d436c24ca50a118a4f8871e62e44a8769d22b4245010f31112b47c86d91e8986d8e930c0f6288d315230d050749166b8829012c4c1)
(br 130
(k 7 20 0xd91da334888db1d633c808f31c644c858c31131861f4758f12943046c8e92021f47f8e119a2949d0a543c344468cd2162747d8ed093294284eb2e4344789011725681c5131c641c6588093e2344048111124c6184449329444c3c9e21d25e8619b240ca91011d634c49874972172618a12c420c7c8c3172186678750591ac3990b1620a522c398c31062c51315240cb5)
(k 9 26 0xeb30c478ad17235c6f8e118a38c658e71de1d67687083c9d281874a262068782e44e91315a41ce91da798838f31c2314768d922635ce505b9d2264528ed3ec15a8388b1b639c678ef172196878c51622f443cfb1921ba818768c515430c7f90734c38c6e8c544c324629ca7884e85b9fe2d46a90f1822a43fcbd1c21b27690715a314f50a91c2294588b90f33c4568c50d73543d4548b11c23c4628ad364768cb1de858718a91ea3ec8589f1a2106214818d11962247f89310333c6c8ed09f31432c47a163a4b71ae284284a50c52e4f908589513a5b8469da16e6286498216e6185b94235c6a85b8e92f42f4509321ae364a50832b43a415cc31323146a90b0ed3c4818eb1825885b90f17a40c859c27e85b8c1126364348a515210a568770b53d42a4e70a918a2d4608d72266583ca061c635c5a8dd1ea2a458986808688891863143147a8628d13043f4c30c338ca10a51a2314cd1b63a43a44a8d114a3642f4c50bd30c8193e20618a3a47a86b9da698db0db3243150f0ed18a264779e21ae20cd109942c3b434c459fa214669d65687a87a97a3a47d85ea2617a528ad0793b41ecc50ad1921e4f10e23cc2164e9b240ca906114234c548e71132447d8488708f28788794a0e923c5689519e284f10ed15a818878d9314224419325b84e87b0f20f65e8c51c634c6184e9fa13a314528bd15a3bc8b0cd17a4983c8f31523ec5285693a768629825c8808ed0cf1de18a328e91fe24c8b0c12343d46097a17a2b46d8ed20230c629ca1521a47c8b91961724986d982858608a517230c9d2d511))))
(br 73
(br 136
(k 8 21 0x192508368cf3346990f1da5481ea6594a3045098a182718718a130c2a44f84598a6b8548ed264778658688ee254418749da2242247690b23c23cc52d50510e1dc7a8592022546b9070eb3a43d88909d19a394224b523c2845a8cd264354c1109182629621522c43b88319a112478f919e10e3343b4d33441d4f51de1424e84790f2543e4c51c61164c96e1da344808f50c12746b8e31de27c619053f422484844986334758ff07588920a658b118638ca10e31128986584c9c68682d49141c3c436d0f226414e90eb2263fc74a021fa424c506a94227c6290514a6b8284529fa3a47f8eb254bd0cd1e210a52878942212628d10a12747e9031826e85e9030a93c44f8ef1092742a43389d43c2f44e8a92443c48510f2d420a7590f1a23dc43cf309d3e4678dd20638ccd0dd304b9)
(br 132
(k 8 20 0x17a5e91a44c858609f23cc7689918a4144e8e71aa30c42c4790718a30442cd50990f6668f32a443c448c508942c41ca120a5886889511e3a4344e318a41c7e95e0fe3548790510509c4a8c11be40c8984a9860991623f8953cc2344e9ce1623cce30bd13a7c8548a122626458a165b87690b1e6196478234f31b42886d9f211e6a8cf1d207a254b70811963d8c30e7304b50e50b74147989909917a2bc4e9f21d241ced0e91e62dcb12e41ce478d508742c76876972182618879f21823f4bd06b41c3ccef0c50d6284b10739963f4478c34141ec698b138ca5)
(k 9 28 0x2dc838f71aa36c738c9182478779e60368a943c8f20e1f4f510735c7f82c48f1c635c951421e65c842cb717a2a4508b91826e85b870a0e1727985c98215e2dc839ea3fce50c30c32dc7f8cd0ed3ac2dd031e637c6085b8c13d43d4b53442dc478688592161ac7f8b90b91c4af1121726b85b8b92642e4a51427c82e5071422945890b1be2065a85ba1e172798bd3c4224478f10d9254344ff0e32842dc5a9f21867285b9722f46ba2613e23c1c47a8dd1fe42c4487d2bc4c84692a186508708832f42f4d70bd1c63bc6e8cd294fd0af2261ba608b51fe15e4a89d08f1c25484197a18241c779628085e87297240c528689aa17223c3445c96e22c3e95e0b72e42e4dd1b65481c25c96e5882745496e2943d8dd2543bc78845a0e23c4e90f1ca334a10af13e294618d13f42dc2e4a914240444c5c8a12c4529e616e3443e88f1ae254529be828878bd0bd2bc6885b93217a3ac7a9522d40da3ad052c433d130ff304102579f216283820caf1623fc5c9da12a23d013a41d24785ba0a3f43846ca261063747390f14c4144710f38c16e828fd1ba2946b0fd3c4264f90fd35c6d9013143a42d4579c61947990b1fe14a2a4579ba11e3585e8c318242c798fa14a2a4710af11e6b85b8a91c63046b8ee1522bc6085e9c62dc5a92a1f22dc6c8f116a2a4808c13143a4858eb16e3046c8858e71d6234e10c130cb90990fa3545e88596a294304dd0c13141825c9861e6354609522dca143418a4f8f71421225c87b93a081384749521522e437cbd1da7884f8b73e427cfd07ba0a5885c96a1725287e8d91ca608838b113a37c758c116a2948990b344274588a914a7a87f8bd404cb)))
(br 69
(br 136
(k 9 31 0x2546b8ad0345892a2845e8af13e13e17a588fe1e65286a9122b42c45c8a11e636c3749f11e2b50b1ae788678bd3044885c85c8992c46e8528b933c2b4893f423c5090b12a1fc658d717a2b4449ca0da25448a021222bc5283f9421ea30ccf0ff1a64f8ad08f182588fd0ac3c46a8ad1722547286a9622dc2dc569321ba404778b9294d903c4a530c5e8b71722bc7e9ee0a112a158588a511e2644f8d73c456a121722946b8d51862bc5889f00e3d42640ca4c8b112a1596a0990ea4140d2b42c44f8a521e2b4c13b442c568b12023b4678591ea2f43690f0798d529457820cb115e3245c93e23c1fc418e51de1a456932788579ae0c84a85b94a28424458986162294254bd1425a8d702b2bc16a2940d2b42b4579f23984a8c117a364758b71622e4508c30b942c4047a8dd1720c8fb15a34c7e90f2124e85289918611e578c10f101a304ad0ad27c3c4529727185b88d12a3b46a8910a127c5287889d30c2f4c10069d62946087a9fa274398912b42540487e9421ca418f504c92a1381391e2b44f87a97a13a2844a8a515a84962308508f317244c448c304394a27c7789942c1ac9d06d2c43f4950e91fa5e8508ad16e2f4589ca1ba2e47f9071b63a4569b21323b4568b91862dcf707b94a2f4588af38c2e42e4c115e7d90a0b144c5e90b0eb18637444cb12842844f972106284b50b1142488728af1ba2d4950cb142254868b72941d43f4990f7284808b120a5684a86a9623e4414ad17a2946c93a6680ea4a9131d233c879071da334b11223748090d18627c5b8718cb2946b8589821862dc5c8a52f42f4198528ca36c2388d06b0b233c3a8a24046a88320e4e9be2123c4234b11ae3047086f8c10fb2c4a10851e25684c8a11626685084699a3c4429012e421cb70698d633cb50b914a41c678f12bcc5)
(br 134
(k 8 18 0x2c45b8658b710a2f46193235c2d43ccb11d2414c10b710a2f47a8d7196314a50f10c31e24a8d11d221636c738ff1ba2945c8f32442e4f91c25785a85c95e2f42d4b10b13f40accb0653042bc5a8c12142345c8b53c49f182404688d301c6c81908d1d27e8f91131ea3f42b0b7334708428cd3148486121e4e8678348c32c46c8af0af0ac42c850b118442cb520a15e2d47f0993dc2d49d1091e26284e8cf18a214c10f116a414628611ee5e9421821724f8bd1f62dcdf)
(k 9 23 0xdd2162e4508b1061847a16729a213a186689aa2267987186190a16e578cb3b43b4c10f31623b42bd0f1be15e2744f8a11be658d31b638c759d221e3ac648ff2263046b90b3ec2142944895e2843b4e91322c5070e510f3a4738ef1fe3ec3a4dd0b90b11ae619da6c85b85c90b18a6c8a115e1ce5a8769622f4649e21ee3cc7584f9fe13e899071c642ce11131ee1ce788f30b142c488ff0c31623045b8ad3643048794213a2444f8a13a411a749f61b235c5a8b10d923c508c11d28388597a12a2847f9c221e3ec7598a16e44c2dd0b182689ea1221125288d17a44c4c84793e14a5c84295a0d643c9d18a7c9323547f86196241c5787696e1d2608e10b70c23046a8d742c528768c311a19a6a8e113242cd90850c2334bd0c31322f4528e144c2dc428429623b42c49d19e0cd27d0b14a162398bd3242e45e8af3e41864fa1e15a344588b91a643c4e8c11b2384648f90ac6496e648ad2c433c8d0c32f47d90721e1624f86c92a1d239c568bd1b63fca10e317a2b4798db1da4c90b064962688d510b3e4708a537c15a61885856a26578cf21e3145c84f96e254264bd10b226529e27e832c429321e25285299a10a056214cd1e23cc748ff132578264af2d46f83ac5795a2265a8899fe15e5c85a94a15e7c93e0dd2f4708c51aa3b4658e71ea2bc910c311e14a5b8bd1a620c7d85a93235c758ff09944c3fcd51c24a8648b916a4ea020ee1f46786194a16a478dd0b52dc2dc8793a15e2dc8308f32c274c506b113314618c115e18215e5a9061e2304bd07d42c9f0a52542f47b8c51ba274a10c91de1e23a89d1ca2267c83198a226718379d256a0a1ea13a5e8ff11213e588738ad17a5288d0ad1624a85693210620e5688911e2542f46693a17a4c96e15a2f46e8951ca508264bd21612a7a8e714232cb50d917a5c8899f2196628588f538d09)))
(br 79
(br 97
(k 6 13 0x23c418b515211e528479122f442c75a0e17a7d86088f1c6344e90d10fb3642945e9c640c33489284112508af0a944428447a262f4ad06c9421f41f4a511e2d4569ae072284868911b23fc8188897a3acb9)
(br 136
(k 8 26 0x17217c388910232e45e9050be3190f0dd40c508e30631721983f8760c642c4c8872b440c3f85f12c18c588a915a2f47108d08d2e44c8861c22649532c1b4548718c640c5b9070a942c808eb23c196708bd19e43c828c914c18c47831972284f30578bd152658650962844a9f604b1223844489932c5688711e284219b604496e578bd1821aa4145290b0893eca906696e2bc569b615e7e8788fd3cc6b0478870cd2442350f18212254996214c5052912152224c50c51c63883896223c1d65892a1e63ac6b9721b2424bd0cb2163ac6d8c52b47b05e91a3842e4b70b72bc2bc8513a17a4141c5091aa364a90a90612dc4c8cf095384cd0b90e12a4f10c11320aa5c9fa15e2a47a87d98238c2bc718f3424c520c1c462889099374314650eb2c43644196e1d621443c831ae154ad04b07f20ca104295e2dcf90630a120c628ad304344154711b22245694a0f12dc528a923cd3)
(k 9 22 0x16e5e9b22442c8690b7224384990e120a648708ed2a41ec758fb3448585ea1e1ca8987096217a5c85a8b93f43f45783ccc512a708b93040fd1a6588df15a6c8bd1ee2a460a1a0833cc838ed0831ac3d8879963dc162829d61823ac838430d618c399fa083414879a60410d2244af0733acfb0fd0b12bc3c8829822147ba061822c45a8b717a7a8698530be1c4608cb172868758b916e1ae588e119a142579c6748798f71be2a47d8d51ba41c3b47196e2d421a4a88516a3545ba0616e7f83d8831c644d0f0a11fe2b47688919e2e45a9fa1fa1b25b8af16a7a8508d91132b444caf19e11e2545096e152588b50b92f50508917a2bc6e8b91522d50b3c441c898569e22e4508d118a33c44c35a16364668df0a917a2443647114a14a5c8a118a868708f140c314434a11e28785b8b90712bc1849d1321a26285c942294709fa10f3dc4284295e44c1ec418f21425489d0b91064086992217237ce5414f908995e3d435d0b1fe15e7d8739d640c79844c5c8ad1bc194af0b93cc7a8ff1cc1ccb50859123447988e1072bc6e8e711e40c3fcfb0f33d43ec3596a38c7b10b12a23cd30879fe384758b91ea1528986e8e120a198e71a6658324749122544383990a08e434758f612a698d711315a2e45b91e0d2294fb16c304568cb17239c2147f96e3d46c90680836c2d84a99229414cb11da0be318bd1f2698649051f27d90702d96a18c608a90d344c5e8eb23c0d71fc439a611c2f90712c2a45b8af1627183c4ad1421d63ec8f07d36c23c6b92a20e0fa5b9c6314730a516a35c5783e4fb41c1847097a1053eceb1c63d84c9070bd3046f8e50952b43647d96e1f63b4b50b540440c758fb2c441c5b8b138c2c4628e50e52b4304b516e7984e8a10e92d46f8c11ae6d90618a264548ad0a941435c708f12f43acb10b12041e4579da1622a45e98211223c608a107b204a532d09)))
(br 91
(br 65
(k 7 20 0x669031a643c6ca26829523b4618cd1ca1f25692204d2bc3c8e52d433458a121223b48298239c7a8db0b5152304779092542a47c891186468254b11523e43a87c98a15e3d4d9091394255091b62b48f0e516a2a439c829b21526486c8f71922a48290312a8486c9720f736c658f5152708c11865082d4678ef255010c3182404878d90e534c799032121c24481d99e112659321c22b4fd)
(br 61
(k 7 14 0x2247f844a221123b87d0cd2e42947f0af2043ec3acb92442c43a8689224685a88d162364c505c996202628c31ea4e86985c88d14a7184689d1de4345e90910e658910c32023b95a818b50962e44886d952294568e50ba1f63c86c9111c22e4b102b1f66691e1a23d47187d11121438cbd1960d678854a1a31495)
(k 9 22 0x8885891a192428811f24046286284c8a532c264fb0fa23471862a0e3786592a0d63e49d08982f10f19c1e89d0ea324890ed0a933c4e91a1922748509d10b30c6595a0f28082e45b109182294898a91ac12d110b532c424c32542b44a89d142404811112024243cc7321e0e66985898632c609323b83e412c6898632c771c20c61a63983b95e30c7da224887487d1f60db1dc294e320e3ec22238c771f62b4839a62d83544b20a2f4708f11f2404cb07d0ee264618a50772b42b4890772a4508c6172274688dd18a2b4274e310912a2b4cb09520430ca5111224244a90c30c31dc5e863264531112022147d8f10ad294588848eb19644c9507d14a548568d11ba3a4858fb11a618749423583dc5891a1d4284c90f12247289918a404488e63f829860962798d3206294679131de3ec758e344416cf111136c1dc430911967c822450a223cc32cad1b6112848e521e318384cb1d23e47d8db1e23ac254488ad38c4b0e92123247c8a113a1f2548d6222222568b1112284284e90db1427885c8f12a40ec298d90b93e4911cc1f65889d1da42c758ef0993e4878c130c1d22e47718a0e64484c98632c7f89d404870f90819b6162718e91e62645b10f1ce1d63847a9f23544484295a3182b4631922f474a1205615a3ece310c39c448d515a15a3cc5b19213a18d0102b0763c4889b21b220a8499610515a3dc728c6304430548c67485489d3e4d30711f2334334c90e33c415a848723cc3ac378a52a43e4888ad224424790ad16218c528cd1092a4448791e68084e8a11922c4e91ac1e2318e119a0d33450900d1f27483f8af09d0fe3847a8fb18c30a020b90ac358b6298548790754246487a90936412cf10a13a47c8258af38c34c7289920e758578a13cc730f31922b4878529b215e294699054043043c8ef15a43c669623b41fc9d30c8f)))
(br 87
(br 65
(k 8 18 0x872063d48682c4cb3dc2c4869ce35c39cef06a9967f85e8869963185489d11e2447b0ff1da38d070e317a2c5130888fd38c8387b33c4348985496233c628778fa2d4769073cd0321a1967e8319e2414768f91de10279867a0e18a1bc439fe1d23cc838711fa2b44b06b12a738659ea15217c3a8e91ecd30a10b138c3e4cf21a41c41c4d1ca3bc134588d611a23c448fe0cd3e47393a3fc7b8ed30c314708378f91924684e88d3f4778370a620e768768ef18a3c8838ff30c6087889511e44c888f71fa849d616223c284c315218a5e84388d39cfb)
(br 61
(k 7 16 0x3cc4488f0913146d8b905891a414cb03591119e488db34c618be3742941cc5491e0e62a48190d2643648d13a878ff0791922a4588b90b91b63ed111821b6172658f53840ac278731526c8ea0b918a2145f12233c568891ba294f10218811da3447293213a1e48f09916c4445c90d1622b4730db2946182022240d1e48486f2a430c768b916233c8d33417c23d0b05f3b4808f7091214eb)
(k 9 24 0x7c87c94a234479c619e2344c8bd1aa3248990f21c33cf309d0f5244568898f523c38c870911bc509b611a284404cb1d6848c615a0991fc4888791a2942c4528c52162444c8de224cb06314a47818c6f0ee23ce308d08d16a40c298f1212658eb1ce43c284879b63ec7990e888508d115a2244a87182997a42c8f1521e61f4298651fe2247289515a3f84a85f0eb1ea1623c89d23c428778ca1bc568960e32844788912a4388385090e204528891f615a4e8408890ce3648f0b12023dc279d62198608919c1990715a0661bc3b899112245110eb23c30c4785604b30c3b040a0230c36c6a8bd23c30ca107f29415a758911424684784699643c258db21c630f910e2944a86d0de2743c48512214a1bd1102c8f92445289513a2646c8fe299a620244c2f4589c614c219031c21f6548659123241e4449111f6404eb0a50d11424388911e27433cbd3e419a478850d112a6a8a912210a838ad30c13a548a50a513c3f87e92a13a23ceb4241961dc910c323c409010fe13c0c84786f0fa7883a8859f2428568b54241d4950772a41bc4a8b122432c2944a9aa3f43e485152439a63581d4d31ae3247990711e2b5090813e4295010a130cb51ee43c2a89d1d60043c8c107a1860cb1fc1dcad0cb21c83841c3d294eb03a901162758871aa4c83c8951ac34c4c8de03a204688791f2478190468ce28443895067264478cb1fa128f71ca7883e48f11238c508c315a18652865932668b61d21fa408fb1f21343e50b0e11c40727c9421423a8508e921a384d90448f53a4838a52c423c6a8e920e3cc5683a9322342d4a10b514a2246692a16a2945688d12a2c4508010da818294b11a2004668e1365090b11f621c428a515a32c408ff4042642a8cd11a2c40ea7b9421425683789910a224a910b11e7089519e1621ac30c431a638c8688919e52a2231473)))
(k 9 19 0x7e88521e2124e82489521e3344296a06b254468992b43cc275052a4254609071aa214469051ae2a4448991ba2e45697a17a33c5a89d20a5092a214859724e8cd0a12f43d8609f23c4448608b9142489010a135410a5c8b12643bc7487b2d417c38ccf1f22243e45c8f62642f4c12a43dc2c4c12162243587b1323c4ad0419422647d8b12027590e2942743445c96a3c43843f50116a3c4359621f24043cc73196548588bd16a608748c11e25086986b29420c1cd1314a2545c8d9202568738b91423dc5e8db1b2304304ad42419a4e9050ea3947a8950f519a21471895182414a10b93143cc264ed1d610e8586798a5a86c87398242c7d8f317a12a5c9070c51ec8094a06f2342747b132294698830cf2f4a91e22f83f9d61d6548c91121d63982f9b6364838a5095206678449c61523d83d98a1b236cc12c5110a119a2246a8db0b52e4106508b91d25e85a9da4043344290f1422f4ad07e93a13a5a8892161428183da1e1c6609621626c8848ed13a3045a8789094343b480a0a0ce3accd09d354a530c8f))))))))))))))

set_option maxHeartbeats 0 in
theorem closed100 : ClosedState 100 238 (Nat.shiftLeft 1 100, Nat.shiftLeft 1 137) :=
(br 98
(br 90
(k 8 18 0xdb1c66b8f5434758d25388a27c858b11d630cab09f1d67f8bb0eb0b12ac7f8c315e478b922c49885103444518bb11e3cc748eb1862e46d0eb1564d8498ab12a1e25b8e91fa116568878fd21a5184889514682855a221762ac4593212a4d9121ea13623cfd14e21c618ff0738ce4f834c5b13642caf2cc11e558bb1260fe6184a95216e5187a8e726c5c9f221a16e17ccb1c627c2b48f0fe1d226caf1111a2519051c214632ca70198da2544f8db35c29c82916146264568f33ec28c5b9764e836ccb1323dc4785b92a16e388469de18640d1110b2cc2cc818ef2b44047794e2c419c759462e497)
(br 84
(k 9 24 0x10d0990e24f84f91e2144e93e2944b81b06236c819be21a36cf30259be13e3f47109240c12c6d9e61364288e13e2ac5386d12e23c3c9aa13e1fc818d341c1bc479051091de3e49f08b3d412ca712e13e618af32c1143f8ab1162fc4389721a1361584d8f223c5d10709727c7c95a18627c444ab3dc21c7c9070f240c1f24b8bb17e41c438a74241ac3193a1ba30cf7063222868258972224d8259162bc0909f08309d25cfd0df3dc768f50c314a7387ba0a12e8684b9de14a26c788bb1224784f83c9be34cd709b1ae5382c95e1a88384d89f3e422c5789f0fe5285788714229c418a20f2478970972b425c5f8f915e7f825c8b0fa8881149b1f22ec5f9ba3084d9091fa32c559111161a226c930670fe5699e1364242b4971961bc3f8f73ac3cc659111863448687c9112ac7885587933c32ceb0d315e3d4538cb1d619655a0e728488c30fe2fc3e85d10e3fc4d8af0fd3acb31091031fa5288f0a5434828bf0a543c3b4910a51f24d84b9862cca3)
(br 72
(k 8 25 0x448f312626c518bf0df41c24c51a1613a6d84e9f61a235444a061464b84e98612626c618bf0d527c5e9ba0fd35c84897186698478b733c274448ed1ba3bc2125393e434650af21a26c7a8db0fd30c5f8d5204224618811de41c318450c31462b84993e39c4687a9d226cb90c313e136578bf3fc19642c79a1220c499051b63a4518fb09343c11688a063d425c508bf1d23fc7a9113f4364c329417a2048587a9da5785196e14a618618ca0d624c4d97239ceb0768749ca698738493ac4247f0a343c7e8f71be588438d309329c1b45e89528c24c7f11e15e28c42c5f20c234b70bd26cf105b9c23c422cdf1aa1aa6983c9fe3b43b47e9ba11e42c5f8650de29cdb0bd39c264ef2ec4243eceb0fe4343acfd0f143c2bc8b0571868187586b1b2518778d315e43c970ef2ec25c5d8af2fcb3)
(br 93
(k 7 15 0x2dc8d1462546711e2ac5b8f211a6d86190a11a254e30a318634c7193a4f89d1fa12a818ab20236c5986d92640841c8d10a274619f67f89b1be3742dc6f9c21ba5788f14614638ceb0af2ac1b25b9864487e9112023944b8329c2424778ed1662ac990e5107374658df13a3f44b8a715e1464f9720920926583fa0e3f46d9011161166f8619461d4558bf29408a578a517230c7e8768fd24ca1)
(br 81
(k 8 18 0xf21044986b95636c6192a619f636c558ad14a3485299614a2bd0b05e8f242c1e4ad1960d22f48594a11a42c953ac23441ca510a2550304594a16c6191106510a5590b1362bc294618af1d6659121d61265285597a23c578329ae1ae5b8529c22165f8529f638842c9d10d41c6786d29c1c48391121a2fc678e313632c6d8fb21640cb30f11fa4246d8e90ca414768f70d727c27cbd14e5c8698c31b63648291120e3ec719030df3842e44b8cf1c6728274c31727b8ab2642bc2085794a15434845a12196598394872e408cdb0af3f48587193e0da1e4d70af26c3f4c32c44147b8fb1f223c868e3089106858728af1b4354859fa1f226cbd1031ee3f45e9072e4a1)
(br 75
(k 7 17 0x7595e434ad13215a27a121841ac850ff274728698eb1aa264728e316e3c8fd0b31a63ac848a70eb2ac6f8e536c1de294ad14e2cc558e33c43f4698eb0b93e42ace51092bc3acf52021367f8568893c42ccdb21c2ac708d31d63fc5787a97230c29c5c9061d62e48f0c338cf71010bd3c4818ff14e23c6585c9f21160ad111ee4a84090321610a1fcc310b1f438c710ff26c5997e10a0567e88f02b15e6f8738f51d6568930af2dcb1)
(br 87
(k 7 19 0x394184eb0e523c5089d14a0cb3ac528f7142678429560c2204c31261ee3950309310e698ff1ee2c8eb0d71de788e71ea0b63085f8ef1ce428698fe30c1843c8ab1e28182dc7f10a24d0f22422c678d944413a698ab12630c8393e0f73ac4584299613a61845a061d622ca50cb41c8d0eb1fa102588559ee4144f9721113cc758d91723c4b3)
(k 9 21 0xfd3c43dc568b715624c29c5f8611568788f364278df03c87ea0624c3d1421b62c45089b04327cdf0921fa23c5f8a71567b81ac6d9be40c4f1ea1ee14e2fc598b720236d0306b1b66f8618f72acd90568d54245f8b718426c5b8ab21237cf10b31563f42acd31263944d8f711e75819c508ab36424c3fc6b8a51c26c8f20e140c6f8921863082b461142848254d912678a1e3f9110b313e20e558e91d637c6188f0b314e2ac791ca3683f8b315621c7688f0ad0f24250f1363c42844c8b110e3c4f709b12630c6c90f34c0be8493e16627c498f11d61ee478849367e8284ab1321e23f48593617e4f9ca4288787f2062cccb1120941888f07a2e41590f089057092528848a12e45f88f37c19e6f8eb07a7b85c8a51f2309fa2ac34c2485985b92639c5e9d616e35c53a061a67b9e20eb2ac4d8b314e2065b8f221e21e2acf118632c8884f88f18643c611b43f4438df1ea30c5c8e121440c2b4ab16623c789110eb2dc4a9051321864f87094e22214e5094a1262ac618bf16e2545389e15a2945f8f137cd90c317e2c4558b714e1d6479ca4582b4d91860de5f89319e17e5b88303d0c340c7386a8a21b2408930512f43ac5b94240403450a1201a284d31fc27c618bf1721e41b8d31ca6f8818e50fe2ac618eb0d937c5c8da2064445689b1fe27c618a10a12e42fc818f31965b9fa0fe2fc2fc828e122c364a713e26c7588f1ee206728ab1a24250f0eb1ca1722f45b8c33f42d8bf21e3086e89f0fd2e4618b706b2b440c5597e2226a90a15635c678a716e1a68885c9263dc38c8f3c49d))))))))
(br 92
(br 90
(k 8 23 0x728f222c7b8fe1b46f8cf0ed2341fd0d21220a26c9d1070ed4143e88d1aa4244250d19c1f63f90d1667a87498e0b22ac368b311a37c3947d1dc25c25cef0fe3e46d90921a0fe6395a07b25c444518bb1051e4458fe37c4250d18e6683b8a31767e84588919a1e63ec8498e2747684d9de3943a46f8f309a5d8448ad3dc8f0e92023b43f4ef1b64447a8e507513a8483a909434871070f52cc6d8e51f2122868809de31c42c9b2bc2bc3d8e31b63ec438d51d219a4987d8ef23c6f85990317636cf309328ca70598b21a4748bb11e29c4d89320e1dc3ace71ea28c9f)
(br 82
(k 8 18 0x7f17e318b31fa4283b8f725c184429be1e4284bb0ad1fa2f4538bb0bb374424888bb1b629cdf22c424728fd176414eb0459ee1245f8d728c2f41dce51ea414868869763a84583f48b1fc2cca308b2ec890fd0ee0f25f82595a1ee37c428cf15a3f8f50bb43422c8f0d320e539620ea22c7c8971364245187b9ca2165f86e9c62ec618a720a4e87587e9768084e8e50bd3dc2cc792021363f4619764f8568568f133c858c312621c598698931163ec598bb4443ac7b8872162fc990eb36c36c6b8e128cc7)
(br 78
(k 8 20 0xc73ec264dd1da2fc8684f89717e7e8699ae18e35c1f8951321ed0110d0fd2fc579de18e718788831262ec4d9ca769d68188521638c26468a1e3fc1fd090ed25c434fb20210e3948488692e3ecfd32c3f44447d212828698612163bc868bf13e1ee3e49705512e4c8818691f67e84f8fb1f4434ed20a7488686589b25c25c830a110a6384d9761f62c44689b23cf309b10534c658f920236c4f84298e2fc434af0d11e23e46990913e6f8418bf1f627cfd2b43cc728df20618c4888187299623ceb06b0f639834c572c440c3fccb11e3ac8b0cb2fc374228e318e4d87e90119e40c639425b84590915a2646684597e344828b70773742dcd707f1fa42cfb0ad136709461ba3bc7d8db13234c5d8569c615a4790d13628c22c4d96e5386b89f2221ee5f89b19623c7787508b0fe31cb10ad1be32c508e73b424c8d17629c29c5f89742cc3)
(br 93
(k 7 14 0x7520e1f63e8fe0ba39d093343e9a61be8583a9363841427b90719a39cfd08490733430c7543441c8486f9a638c24cfb09742c4f86390726c619ca0890d27e8d118615e3f90b08b3343ec748cd26c853e47d8e71d632c688690e71d6205010cb21a358970d538c22cc32343ec539071091fc878e118620e40c758791f64248d0a726c1ac4d83f09f1fc619ce6e86989b11a2fc658e31d22128683485b30c95)
(br 66
(k 8 18 0x40c40c7b8d11d4264308753947c91e1dc40ccf1f21d26d8678721846b0f70fb1843a8fe04d3dc950750c21467b86d99e16e8197a17a1d4858cf24c37c2fc7d9ee0a140ccf1d21d23dcdb0f73e48b06311625c3a9c61a241c22cf708b24c4a8f91c607d9167b8fd2167284c9b60612bc5689b12e334bd2241a25784a95a1ea354124cd26c2f4990af15a45a022b8e51fa3d439c8720a2dc3a4971061ca3b8bf0d341c6b87e9ee1ca7187ea165887b90f1aa1ea3dce51ce3742dc3fa0625c2f47f9030fe5186e8689ea3fc7295e08a7e8c32cc186518a11362c4828af2021365685691a1463fcbd0992fc798569fa17e3ec798f11d635c858bd25422c7c8e325cc7)
(br 81
(k 8 20 0x1d4728db0829fe35c4389718e41c728ed2c44a8af394748f521e3b44a8a10dd2c4255030fd35430c751a67b8589031ee3343dcaf0b33d41d47b90f39c891071661ec738b11073fc3850f0b31b41ee3c8ea1664a8fe21e18e3a86392a498688c71b640c7d86ea0e538308ff0c61c47a8e51ee10e1ecfd1111ac6887ba061ee3a89318e1be31cb70e71366985787929cbd0598ca43c8289714e12e29cd509f0da838329ee1262fc6692a0c21b43c8e513229c388811b65ea1611e1365e85e9a61a65585e94e17a858c70c73343348720a3841123ac8b3f4ad)
(br 75
(k 8 19 0x8783688a18e668368cd39c5f8d73bc632c4438bf20631c354d71c21368691a0aa729050b106d11a778b7061162424e71741fc27c9310d39c438f307e8f31d23b8871063bc3c99e1421e4ed08716e4486f90d29cbd0e50d143c228f521213e21cbd0e7354f710908940c32c6b8bd16e788ef06890b3c4df06b10629c5f9fa0e72c45e9a621e3f47a91120a6685e98e568778df0bd3b420a778f91543bcd51ca1de37cf70ef2fc33c5e9a21da37ce916e156538728f72cc1a245a123e8638e11ca2cc4d8b106342c3dc3f8d31f43dc6591621a3d4598c717e8492a0f543c4885f9ca1ca7c83ea0a0f53b50918e7187290911a31cc3)
(br 99
(k 7 19 0x2846e8cd1da3947b90f0ee1421fc9509511a3b46690f1d4568234a716e26d0307f16e1c4348610aa2b4bd0950e327c508849362b466a220ad2643387596e1e2888469a61e2478689ca578568b10ad2f438c5f94215a5785f90929c4043fc8b20c2164c9f63684a85b867284579112cc284c30539d2264264619ee42c2f48796e49840cb72163dc5f88f1ae3cc2346ba1e3fc91)
(k 9 21 0x7290d1cc23449a0614e2b4fd07311e7887e85f87194e1425583387927c29c3c8d60a740c739361da16e3084324d0f1031be1b426c85886932404558b114e2cc24c9f43c0ac499423988489911e27c819ee0ab136878f716e3f4eb33427c5f8991c23f4598c30ad1fa12a498e10620f42b46d0a73c4619a610f3dc1e8550da3f4433c4808e314e21e7686e9ee0324a8669be3f41e82a86212436c7c8d31fa0c4eb0311b46710f1da2dc3e8fb0fd3dc1e8df1c23c843c931c63b47b8719be1de588509fa7285583c9a61623b4ad1c60ce7883c9ca3dc7584a9be1fa43856932285091fc0fe3accd206444878f10f119a1882f4f112434c788b719a1e8758aa0ee01c698371fe43c4247f1e43ac668da14e2f43dca11662c432c9f0892b42dceb3f43fc478f71e61866f8498bd2dc7e85e89327c3f4873948b0264f5162414868559ba29d090df3dc2fc538b313e284fd0eb1fa2f47b8f514e4150f0598f24349510308732c508f517a768878890da1da42c7910b1666989f0612f41e4950b70f27585b91639c0e4389ee668538ed1363dc8885e9562dc4a88f0950ca4149f3c41fa3ac8293e39c27cdf1fe13e3dc5b8e720a878588fd2fc34c8f09321ce52443c97a3348287d1ee20a5685b8ce17a36c2a8ee1da244350df21c1565ea0e1be0ba838cb10e7285b8eb2343682f4f10bd3ac41cef1f23941e4b10e543c7b8ed1d440c858cb0ee3ac6f90d16236c24c568ff3dc6b89f1a62dcd502a85d19a23d070ae0ea5b8ad13e2344246d0ce21cf510321e1067e8569a624c488db29c11a8089b10624c40ccf06d42c7685688d3ac36c9f39c1c43085d11e4444c8e50f73f4658912ccaf)))))))))
(br 86
(br 90
(k 8 19 0x214cb0cb10a6d8a934ca336c36ca909d27c619ae0e614cc71f221e3ac2ad0723c1f44b8350b23a4498ab40c11e838933cc298fa31c4f88b0ee384618e90be2ad010d121a4185489320e1d27c8658fe4d87b863a164046587c9563846d9031e61d236c4d8ab1c28394e1ea3847383788521a26cdb0db3a4196819e60ee22c498e90fe1d237a1621a43c1d4db1e644966222424458831263d4829010cb1b6868449867788083d4931468688094e21a5988190f26c34c878b31e28588396e1013d4c738c274458b316e3bc254a708b2342048f13e0f341c8710d1f23bc539067d88187708b2a4434b313e3bc6d86188f13e2bc598f141c0b5110808b340c9b0af31c99)
(br 84
(k 9 22 0x3e4db1a67f8f11be414818198e70b620ce31053cc424889ee1ba7e82dd0920a354ef0ef42c42c888a3344284718d743c20a7790b21e598778cb1061f25b85b96613e4d84d89f1092dcdd0e30f6538599a221cfb0cd1d62bc478d710231c1ba849360e327ca110e0b21ac509fe2127882746f10e3cc858a138416c4988310e68a0e1c20b60ce3d9a61e23984ba2242c1ecf907b40c35c930d30d31c4708ff12a40c3c4cb1de4449b0a709514e3547f9363e434d1138c1be6686ba125186685b2cc1dc4449f07b29c518b710e7da1a1b22f4758c71b615c5386d88b40c134a11be1de1f6758cb1fc4349d1465f86f8a708113a578778e624c668eb0fb21e25cb709715e7f8c70bd21a1ecbf09915e284b303e8cd36c498e31d6478538c712e4da02146234458930f612c2350116641c31d0b1e218e8785f8b33ec12c2a8c71dc31c60a221822cc879031f431c77a1222210e41c8290b28c579f21ae31c29cd31de2cc4a8cb07b3cc2cc698af24d0d08897e31c499d67a8288ef1ee3d4738db22220e218438c73ac808868f622231c3b96610e1fc59905304c3)
(br 78
(k 8 24 0xbf18618e30c30cdf1d63345783a31cc312622c748f11e626435c659a23e4718619f6186374869fa1a230cef04598617c42ca31ba768721111fa1ec558930e42bc1d0fd3ec3f431c3919a37cc30040e4778450ca1fa3bc8518e41c3bc951aa8486f86f9de3fc888d11072bc2c46398621a1dcfb0c712e2ad09154154618cb1c62126c82aa061866b881a162bc36c858fb3f4a70bf0f117e6686907d29c3bcdd0a73e43aced1094342fc758e621a444870f320642caf06a9327f85798e1ba3ac769863f842cdd10f2227e8f908b12a848678831962550d09714e808519aa116618e30839862ac8098e4d88690f0ee3b4828879f615e4784da0e20e518ef10329c22c658af13e1b6558d11468884089f12a6184150f38ce1077a1a3dc24d0520e35c414850ed2541f4888d529c414f10a131c26442cd120a30c6f95e6983b83b9d6206458f90cf2c4808759020fe718951a60d335c4c93e1c6638458eb30cb7)
(br 76
(k 8 18 0xb31de2066684a8673640a74247ea063c442c6706733468881839a1a3450f039a1e6f8f20a71e47090b1fa0a73350f17a3446d0ed12a444868bd0ef2061be5ea1214a434fd0b71be2fcf10950b71d62247ba061644089f1de668fe0d33f4759091e240c4f87596e2065f85e9be16e27c848f143c8b22236c798cb1ba404689ee43c7590910b1d65e86f8611d6818668f71e42cc1a8bd16e3ac6d8df3643645e90b1e67892e0c21e42cc29d0d1b46c8811161a640cbd08b33432c9f0d53ac234889b60c26187e9a220e2f46c8db11a404f10a719642c4d8d717e6f95e1360e64344d8a54247486c9091e63a4cd08b21c16c378f72bc26d0f09b166344ff0a130c2024590925c40cbf09b186294668e92acc7)
(br 117
(k 8 23 0x5e8ed1ee1f4404df05197e40cfd0fd2067c88f11a34c34cff0ff20620c698fd14627cfb0698a32f428cf90e6156818f34242bc51a0e2023fc849031ba4d87d88b1da8284f8f91ea1dc3d5030d736c7790542c1fe25c528dd1c65e8ed20223c559a235413e24c579e23745f90505fa06328d51a23fc1f4ab0d310a26c4688b12a848429091a21e27e8a61ce2844b8ab17e518458d313e12a519f61f240c4a9071f6424698e613e2027d8dd2061ae5f9051a271a22097344344a520a3d45590b0ee24c4a84d90b3e425c558a31ce41c578bf40c3e48589b27d0f0f719a1fa778851623b4c30771164248090b0f22044a89f1c630c6996e2121ac3989b2223a46e9011f220c21ce320622434c8d0ed3f41ae7b8831c642c7991611620c7190b10b19cdf1031c65b84790730cc7)
(br 87
(k 8 21 0x7e8bd1463d4828cb1053cc7b8ff1a64448383b88b1668787f8f720e1f46f93e1f236c5989342c2cc50a122dc36c5398611a30c3cca713633c7890916e1ae8598e1be4041367a87520a2946f8fa1011e66f8f521e414e10f33f48385189b42c1d4528cb30c1843b8db18e5383985390242c838c324c43cb708113e2947886b14626d0943436c3c4528cf18e2cd0b20e39cd110114e26c6e88910e3447a8868c132c508e908b1d226cb31012fc2cc5f926136285070cb2dd03)
(br 111
(k 8 20 0x1e2828e1304424f71053f46d85ba061828086b8c121c35c7d07ea0a5287c9093344d8829fe0d31f61b478a121568187d1053844d83b9fe182718930fd20d0b10909f12e2f44989b1b221cc14342946b8209361b426cdb0db1163984d9063fcc70b715632c404338d31e64d86993e0da1f4a707719626c3e8d724c24c5589f1fe71a1e10e40c3c4608fa2ac6b90f0fd21e7d84597a36c7097e0d731c6e8bf1de1b63b9860cf43c7b8fb20642c43c9b1c21a68281d87d8ae20c668a11ae848c30e12fca3)
(br 105
(k 9 25 0x20a5182b8fe13e6a8848f240c6d87318e1d8424d520a1560ea2149b15c3ec4144112a4784a12a4b84d8ab20a3a40fe6a9f68383f86a83b26c478ab0ef25cf10849aa31c6b8e11b62061c4709ea3f48285717a3783ecb30a61843ec6f0530de41c6a91e1ae4f8da17a31c2f4638da212878ef2061f626c779b64581d90510a1467a88692e254ed0d5212384768e31de3f47d90521632c838f508b43c8894e12a12e17c3b0fd384838db1e21e21281d936294429a200d12e208791e222c4285703b3f4b704f8fe25c33ce707f3d41e48f0e123440c8b0a51ae3d4890410d24084789513e21a738971b431c1c50d0ed204779420d1424368db20a428ce21221a708e71fe3b41b4bd0f2214718d11aa17a434428db1123fcf50a121a7b8e90bd3c44244d83489b1d23cc789ea1ccc708517a1ea7d89b1d2344fd20c156788d90973f423c3b49711629c55829cf71de4fa1220a294539c216239c4f84294240ccd11117a2acf50bd2dc7d06718e18e418fd1822148890730c22c6690714e35c688ed09719a8283a87f12a2146a936182334c3039222354368ef1da7a88190f2dc93)
(k 9 22 0x1043c83c8fa24c5f8fe1540c85f87f2140863c9e21ee254878610862f44f8b34240fa3c89b03fa0e29d090848fe308871ae384034709ee3c45b07d1aa2144989e0851e44a8d521a3c47b87f1cc14e8185f8fe24cfd07f14e3ec3990f10a368278850f11cc19e36d0f2122fc24c5ba1a1c25987f8bf1cd031ee338708f51f2404798a513635c7d90b0ab1362dc5f8d71668786ba221563dc59a12458458c316641c1e6598c34240e71ed0d0e32ac5986ba163cc3ccf909b0f26d8339260ce61a1e1362ac5f8b72127886789b15621c5b8e71b60ce1444394e16e24cbf40ccd0f113642c40cab0ab12620cf70d910a42cb306d8bf40c2a8e70da3c4429961e22ccf304d9163dc3690917e2dc598fd43c2163cc791ee22ccd25c214658e31ae1b442c7907e9168788189b0db42c7e8e13c422cd905511a2cc7e8cf0291fe6d8e31ae16640ce11091c2539ee1fa40cbf18614e0ce7d8c309f3f4788d9116669461ea3b4668bf1b63fc5989f1ae1ae38c5f87d15636c598ff1c435cef08512e072858711fa8485f8d71e636c658a522c36c499860f53bc3f48b10929c6189317e16639c7d1fc2cc3e89514622c5290518640ce10bf1ae2546e8ff1864248d05f9ea2543f83994a7d83bca510e29c5582b92e3fc7e83e96630c788d71064d98213e0de3347f8e23cc41c41c6730c22c61a1211630ced07318635ca70e710e3d4398ff0ff30c7f08b1663cc618529aa1aa818cf234404818a30ed2cc6d880986206689fa21638c19d0318629c808d526c19c7190915622c618f12dcc7)))))))))
(br 90
(br 89
(k 8 17 0x1a241c8685390d0a73a441893154414499ea1a23d43d45f10629c3892e21a3d44988510d23c224990a338c810970971dc408f520e41429c2a8972244da0279a16269d23dc650e21f67f90d0e936c194cf0cf09a1c50106f1b633c7d0e32247f0f51c64443e8771366c85d8811f64143947f27c224224cb21242c3544485d44441c9b0cd2141e4990a727cab07106513e7487d08f11644871936608498af0e23fc1f47f0af1e6404890ca1268789f30c0f68688d06f21a2f48908930c194618fb1fc43461a0611a538449761ce3d46393617a828404c127c95)
(br 83
(k 8 23 0x1f8859ae2c45788d14a678914347086d90b19428c6f0971ae3ec378db2a46a85886540435c4d8a51c23ec7b0731c63543d8631123e8528630de2f4e906511e1346d8fb0b217a6885e9d21d23e8d51c2404859261b638441c892023b47d8e921c3a4528d51011da38d070d11241de748d11cc1a47c8fa304444879091f24783b4e92024384998e384f30cb0fa196888859be1ec1f44908b0cb1e47d8e221e414888e11f24246791e20e609561ca20a789011fa38c1f4f91d207d38c459e60f67096e19e24c5e8b718241c2f4d10db17a7493e1de3ec3491111121c3987d21e3043b49b0e317626cf307d0ee48860a121261ae288c142c40c798fb2a433c4d87d3e42dc4f8cf38495)
(br 77
(k 8 17 0x10b2bc788eb2c4808ed20e2543d4808ed2f46a88587919a16e588951862f4930c72a421c578c31b6112558b10588b236c7f111254ef1011da2a46c84d04d2f43087513a0e6274638971823f9ae1aa5d8858d108b1da3f9012120fa548a30ed2541f4bb1091ca5e8af32c1844990b0bd2164e8498bd3b4404838d12164487287692a42cb10ed0c230c728db16224c630951b624c870bd1d413a5e9072ec2ec993a436c1e47d17a174749010d51e66681c92a156778859461ea405091071072065b8c32ece3)
(br 74
(k 8 19 0x8f3d4b12dcfb08f0bc238798f920a6887d90b14c1f65b8ee1f65187d93211e6090d08f1d28887f90321a42c8488f1f64184b83f897154304558cf24439840ce51b23ec7690e1da5e84788b16e21c7d1d6658698771f68088687d10d3d47588699a38428c5da12212809c610d3dc758fb1c6234404e71c21ce798a90ab112858868db1a28483d8ab2c422458a221e62c45589d31c404688f540cd70cb1f638c32c819e63b480986196162558bb19a3a47986d98627cef)
(br 71
(k 8 19 0xf50f7222748588e72244448d0f627c558749860ab444589a215e364d50fb1522c4519c61d63a47b8cd069a1a30c7d8cf20e4884b9ea1625787a9461093bc419a22a4f93a47b87b9122dc788339e64347188d0f61e633cfd1f64246a8c332c2346887b18627ce10b121a3e45b8d50699125587b08527c2ecc31d2828728ef1a21465e86c93a20e5d8cf0a315e3ec559f21ea32c7b09d27c32c749862a4ff06b93e30c718f30d73d438ce90c32c4186558c1224224619962122c4868f139ced)
(k 9 29 0x1961965189f33c778c31562dc10e8889939c12e658c118e3bcf310b0fe2f46889f12e7f8e11da16e2ad071d23ec1c41bc6b84987113443c9f0b2859110ed3bc718870ab216658294d140438c6596e109344238991de38c768591ae738518e720a7c8388d730c2ac4f89718612e275111de28c719fe3b88083b99607732cf51ca434748f91c62f8518ab1c23b42f8fb0a314a3b47f8ef10e22c4e8911323b8689c63a44f8ca10b21a4445b8971866b8498c341c4446a8b712e39c5f0bb15630c7a8b71823ac749f612e7f83a4b71762ac2ec4594a39c5490505f25c2ec4ba1612e39c7991a0f62c4758e70b734c798df24ccb0973e432c859c63e85b8d11fa3c4808618db2163c4d71d63e432c5b8c70b70fe27cd71f27d836c5e90335ce10b120a32cf307121a404ed0ab13a28c548fb1ca2644f8973fc1c47e8f31823e4ef0f918610d35d0b1623fce90f313a2ac468cd1091ae6787f89112e3a50d0f921a3fc798c712e3a86187c96e3e87690d2f41ece138c830738bd1862bc559ee2ec588d9395111062046385e9a233c3dcd50e51fa31c678cd36c404ed0cb42c17a749011a214c239fe17a7c90f10b1dc344618e72228683a4a312626455a0e1fa1d2578cd21a30cef0af0a532c518bb15630c66a0a1562dc868d10cf24c32ca308e1463b8799de31cf50ab0af1063ac8183792e22c6d8818db28c3ea0a04e888e710717a798c335c32c5e8f310f2647385ba163d43ccb11262941ec428db1325584e8cd28c2ac434a3186334ed38c89))))))
(br 94
(br 77
(k 8 18 0x8521240c28cbb08531c31c5190f17623c498eb304688608a317641c8190121a21e7a8c734cd319a2145d8a318e18e608d10de29c19431c8794211e749ca1d25f8fe1121823c4709d2254508419ea1d2758638892fc848448c71d68082f9a2458808c71f24246890d08328c304e91e23941bc8190b2fc5d8eb2743941b8d710d1465b8558a11d66386392a16e478bb0ef1e23ac770a139c6885b8a11562fcf52443b4094ef16640c208e91463c42dc3e8f119635c889e61e639c8307d1a27585b97e4b85090d10e24c558e10e53cc6d843a021d65f8a32a412e4047c9073a41d42c8e943412e7496e1d24342ecb717e448598c71ca4f85b885344af)
(br 87
(k 7 12 0x8f08f3cc8286988935c23cff0591124047f87142c8f0be1ac6b8d11d642c7d08907d4147083f8a320e7f88f0b2234830db19e2245d8d12165382244f95616e3d8eb07b36c2250b08329cef0cf1b6234449032165986d90b0fa224bf)
(br 84
(k 7 19 0xe21226e8608b70f93747e88f20c23cf31f64043045d8b71f436c719de1f23accb07d0ca38c758ff20e3ec359011ea1c5110f31ce21a3e8ff0ee6b86e8ff21a404778cb10e8286c90307f32c518ab13a4347d97e7388f1c238c3b8ff1e618e2dc43877234384848f61463f4438f73e43e46e99e1c24f8518c122c7685185311e2ec43a1a0ee27d050c716e25c82a221465f9421b622c51843a0624c3e87a9e61b66b83e9962eca7)
(br 78
(k 8 20 0x2594229ccd0a71542f8fd0fb33c384ed1f24245f84b90f1566b8424a112a4042acd70e129c22c6d8a33345f8d212a2fc709e21423445f8fb4441fa22c4989f35c4c8bf0fd29c7d8e52122dc88a0a17e2ac3c4cb1763ec708931464387b8a122232c7d867a12384778558cb35c284db0a117e3bc6b9ce17e689221561fa5f8ed1ca2eceb10d0833a48488720214e6b8eb0a72fc404788eb2123ec8190d344a50ab08227c5f9110bf25c538538772950b)
(br 81
(k 7 19 0x1e24794e509ea17c438912123ac4f9030eb12e598598f512686823cf51d24185392a1062844a8b738c154818f11d6206348719421168797e10d21c1c49132c196458991ea1ea8494a0889162f8f91ce3d41c43b9071d6234910971541ee4690e294848878991fc768a716e6e87a8f121e424429111ee12225ceb0bf1542067a90e0be24c6790d294d1)
(k 9 21 0x13225c8587109f0e34144c8fa13e3fc890848f127c4b84b8d61c5110d116e4344391112e20c9109f1c6638658fb1d640cbf0fb0d61ec6589923c0f2758c10fe25c1de849a622c818e925427c7085b9fe3acbb0610f223c6b8fd1be254f31b61961ae405031c20f63d4419e6334204fb1b610223cbb0cf31ca70a713e35c6386b92221c4c84f99a1163eceb1b61c25d9261ee1c65d8d307b9fa0ea848550d333c1ece525c3fc2ec8f18e3ec758db1261a224c759012123d4811063cc8b09711631c5b88293e1b438c8f09718e4398212e31c5d8e51a618e438409d61ca31c6921e18e848848fa1a63ac8488119438ccd0cd23c7f0e12221767f86321a176718499d61d64185b98e1a62ec7f90721a3b4828f7424910e31265f942708a70fd224688f50e24348184f88592e3047d0c111a224810c128419e4f8a12ec174508c105d2dc389160fa19a508891ea33c5f8eb24436c3049f12247860a0212216e668c11ae0e2214eb24c36c25c9109740c42c6d8bf3ac2444b9033dc22c5f90a2ec9910f1d62ec2a89108925c334788bb12e4f83d90a1d65f85b9ce4a96621a3c4698fd10d0f65d88290d1c6344931ea1768088091e09e1fc428bb2cc15c244788851ec5d84ba16888798db11e25c5d8d22161a45d87b1ce3d5091f21c632c424c11763ec9f07d9423d48498e0f22448597e5283f8608a71c23344f0c1214304970971d619a3f8f11a2364d306f94e1dc4288716e35c6c844a062063ac970b710e3ac819823c86f86f8eb304255031ae1b24b86d10f21435c910c112235c7f96e4583347f1b21b26d8f92068486e87196e34c2dc4f9a229c2dcfb0692167097611634c27cc131cab))))))
(br 82
(br 121
(k 7 19 0xe30f63547f2cc3f43f8ee2124387792621e478d30d125c41c4350f29c404df1ce0d91fc848159224043ac7b90522c1ee2f92e1b25198604543c224f7146234cf03f98642c8695219e38c7d84b9a635c434c30c328c559820df1142f88f05f30c42c930b30a64384992e588264ef10729c889090f72841ecb31963ec4487d87737cbb)
(br 133
(k 8 19 0xb140ca11cc4995e1964489509f2a43b85786b9823f86c8911d63f4548c1132418888579824248b09915e5186d8d71464d86b8ef109107284498a315e3547f22232c28c3b8571ee818398cd1de1844293e2226c96615e19a8782a96621e3f857a221161fcb113a5386b8e313628c7487494e1d2434b10cb2543344a8e9132888dd25c29c7f8609ee0991c43ba2211125c3dce509f304e90a712e2bcd50af07740ccb09f41c344a330c25c5784f2123d42e8448e91ea374f709143425c950af4142246890d1c6519560c12840765084a8ee1464d9a21a2284d71c61323c4718db0ca254a704d09910a379092cc2ac588d51d62bc519126396618c3dd0d1c624c4b90113e36c3d8ef0c11463348d09b2744044e8c32122642bcb313e418338af21a2747709d1223c489162056304548fa13e13233c9129cbf)
(br 127
(k 7 18 0x27c818589161ec2c50f13621e7d9011b6162758d31c622254857a0e15238c3ecd920241c849052ac20a3d8b10b14248390d11a2023dc9f2cc33c2b8b119619c4490f15e4047b8fd2fc206206429b21fc1ee6c89528c8084f88f12a2cc8199a056578658a313e8489130c32c508df0fa3a47d8509362ac3ec890a94042a45597e30cbb)
(br 129
(k 7 17 0x539ce0dd4444a8a1196414bb06330439c8885788d3046b85798e3bc87374828f514e31c878df1de35c7185d95e3449307395e26c538508a218c828a3196588638af09539ca910f1a24248289b04e912888f92ac15c6a8b115e5986b86f1de1961f5050a3222879070f720e578e708531c3ac7a8ab1dc1dca70851fcc3)
(br 135
(k 8 22 0x5f99e17e6d8a915223c68909414690db2c42a4678e223407e778fd1ea5086d84592638c7d8459662a47b0689b6698778a91a624c5707b9426a83d8a138433c4986797e2a4608af07d9265da221b63ec458d31527c81ec4696619e5d8d51f23785084a90118e38c758f924c28cb30a134436c508f63d42546f26c38c4989b1c23e47d87c9a63543786788f1aa598bb29c34c6c81387733c638bb11636c1ed0511138c2a47786f2cc7c82fc93166509561b2274458f908b2c42ed010f931c1bc5f95220e3bc868dd2021bcb330c36c284c1089146424b11522ec3bcbf0a130c71829c951863ecb30f51663045f8e33a41fa889051663445487f33c9f)
(k 9 20 0xfd43437c739d231c2fd010f134c31c538bf1e238430ce71d27182f87f0da3f45590521a14e32c9f15e2fcf5067a0a1fa4148097e39c7a8e116615e2fcf93ac4046d8a922230c2a4e7166434558d11f26b8679091f21824f878909404868609ce36c578a915638425d050a12ec444c3166778889091ea4148683d4951c61be4d98236c1ce609ae29c444339091765584a88f13e29c658ab2cc26c2a49f10e2ec538b31b610e2243f956639f61c619a4148531c5f8bb1361ec4fa222bc498cb0cd10e558718eb30c30c718868da1dc5489b202344e70a710628c234c30831f430c950631fc39c9b0e71b24383f8c71462bc4a93e18626c5795624831c4910e2ac4f8932027a8428e71ea344db1051861dc1865d8df39c7a8829261862fca30c734c2fcaf17c3044d8a31562fc3f8af1867c83f84f18619c2ac678c331c30c5995e0fe31cdf2850711110507d2fc888c7162678a70bb354424888bb1ec3045486b1064345788b19634c638a30de7c85385396238c708a918e2ecdb06b2221fa808358d215260835912182748dd1a21d21d25f8fe1761fd0d1b217622c698e11c64a9ce11a444688424851ae1b6578d31f62644a8d92226787b2cc4447d8c717e22c36ca915e2ec9f0bb0fe06d32c5d8db29c518e31a62bc3e42248314638c699be0fa36ca9116424ab10513a10a7c8ef0ef4442acaf0912224048397e15e2fc3e966182244848af29c414bb0e920e3049f30cf7))))))
(br 78
(br 87
(k 8 18 0x33c758834344d83b94223cff18e136739050d90773cc449de0ee32c7788f18e748d10971de39c3b90518e8583bc81196538869ae216284bf06e8d133c32c6ea2242c1dcef0a12fc7483e86b1368086b8bf1963a48d0a722451832c8490b3bced40c36439d0d202284689050f610a4387f8a12ac4987394e1565d85085087e40429c6f42c156508dd1ce5b8438a711e2fcc30d727d0706ea22284838509de1466b9050be1863cc6d8c716e47865a1608a1d45d88518e4d84d90b1962eca70ed1de31c4089f2164486884d2fd0f)
(br 83
(k 8 18 0xfb4443ec384cb1864247ea0e2222fcdb0ab1dc778888d30e62225590521230d0b1ae20e20e3e8cd2161ac6b8c31c23dc7d9ce1ee778db1c68390521634c2fc28d072443bcc30c33e47e9010e73846b8558c33eca10bf0fb37c728ef12e334789011b63dc3dca936430c2543e8f144432c8f061a2223c4c8ce1562845f8570de838548d539c7e84b8c31a6608658791ce5b8768f71c61dc5b90b1ce444a343c2fc4346589b2dc28c7b0cf17e4043bc8396e30c1eca91468885b9322227e8848d720a2fc668c330503)
(br 81
(k 7 14 0x2123ec41cdd1a2284cb0e5224768be354d120a2066e98614241c30cdd31c20e42cbb3a431ce30448d113e619ae12a23c3a4fb1aa42c254e31361c641876996608438354cb10b26cff19a424718d70d7344374c32c41a6284619ae2247196e11a2dc748f71fa15633d0b0a1112618748df26cbf)
(br 136
(k 8 18 0x5d90d2021568384a8cb0cb43cf7107216508858f31427f84798e21a354828c71423f4699f60ee26c4c8d140c404559821f64f88386b30c26c838868e532c4042ecff3bc26d03103284b708f0ee08e558870f322c5d84590b24c26d0313e19a424b718e0ca33c508cd34c619624a93e868b71ce3dc618ff18e4046684d8953ec8282dccb1ac478328d118e3dc7d9420b725447a0e54817cab1422dc27cff1860ef284c10ab18e838fd22411e2848b1ee3a4839091be2ac688a91fa12685840ccb09124c218fd0e62a4748fa0fa10a3b8651764c84f88730cbf)
(k 9 24 0x2843bcdb1c63844d98206d97e3847e8e3285070bf3ac284f71a63cc2fc86a1e3ec7f8718fb1a66384989721a27c3ec9b19640c3dc8697e0872fcd12a43b47c90510f20e5f88293e3847d8ff30c7797e3446b8689d638c698a90cf40c41cdb1361ee708609fe41431cfb1030993fc335071aa304c304c9fe4150904c97e30438cd520a8783d88520e7c8429e65583b5071d63dc7d9031fa27c36ccf1ba18e23cf31073e4738798e91a61b2608fd4343f4698ef4142846d8ed19639c4da1e1561d2869fe0bf3f44288f1ba3047c87b0c141465986588498bf20e3ac6887599610a24ce10799da196708ee1da2fc6e8eb1c2738778c11aa848748fb1f231c4250726c3fc26cc11e65083bcff1ce224304a12341ba608991de6183788f20e1dc6a8e713e1427f87f88f31c5f9525d8778849c6196284f30e31de488849ce26c3e4c30718bf2a4779d608b35c7783e8cf16234c76a0a26c26d011d215626ce307d32c22c8689b18639c8940c35c404eb21234c5589b1862023b4731ba1ce6684a9521ce24cbb18e838758dd1e60fa778e90f32244a8cb065112254bf0bf30c4d8499ce878508328fa11e668891361421de5d9d2136718508f306630c719620ee4f85088513e829fe5b8838df1fa31c798e90639c626c778bf1d227cc10bf0c33543d8cb2021aa608790c11426683d8c143c798e9050986829560fd25c848bf1ee39c25cff18631cb10ef09f2546e8609421c23344da1a1a63b4e91f61425586098613e25c5fa02156304892ed0b)))))
(br 76
(br 131
(k 8 17 0x5f89b0c742429d0d13e4145598e24c418ab12a1564d85094e3bc404558a727c29c6397e6084a8a72a4304668a910a1aa2346698e6187788510140c3087518e36c3bd050c324cbb0429362848290b0e21da3b88d05511a5388197e578ef15e3a4d51093d45f87d1092ec3043e8bb4141c4f70af4341ee368a321a30c9511a3b42fc30c8d10a6396610e26c5080694e2a46b8c31ba142214668d7166579e61a22ec4d88f1ae4043acdd11215e508578dd28c1f4bf12a15e6188296615e558668b33d511)
(br 135
(k 8 20 0x618c10dd0d71366087729c2acd10a9394818558e32021464d8ff15230cc70e715277853a0a779011a232c6b89708519a25d050cf29c6386590b18623c639ee21a2ac6386b19a2a83bc7a99a31c7907b1ba3d47b8c31d41e67b8a72343dc669093544344f8c728caf10d09b204758f109b33c24c8912e0ee3448595612a4786e98e5b87f8ab1de204788e31aa1ae508718cb434639d21ae2065b90d12a27c42c5b9de1564985594e23c2bc4587731cbf0590e73344684b8da1b24246092a05f3b49f09522c2542fc5f14e234d50f731cbb)
(k 9 22 0x8085b876a0216e8686a9b6778bf0f539c0ca2247a9de26c5f9fa19e638548e71863b4848af14e34c3d4848c32cc5d9ee1523bc618b317e2ac5b8c721275830c478ef15e7b8eb41432c808ef0ee26c6b8c31c62fc738eb1a26f8e906f95216e6382dd0d18e3bc4798210a618738f718e33cbb0df1ae2ec35c851de3a4ab3ec4045b857a221de194448e51f63d44d98230c5f8ab0a912e3dd0d0c11522cc6190d2022fcc70ab1662dcd13fc2ac678a71f631c6b835ca930c26c538e72bc424638d91e23344b8eb1fe5b8549ee2ccf30e51ae2541a257a1a26c38c418af31c2bd050f51de38c214ab2fc2bc5f8d71ee39ca106992a2ac5f94e1ea2fc578df1fe3bc254a70a72acc10f50ea1fe2fced18e3947384d87d334b70438e133c5789714e2dc2bcf706731cbb07692a2bc3684a9ce0ce2bc6386d434428d509b1ea7e8328ff10a5f8768af1ce7b9668194227c7a8e31b61dc548bf2221526b8a30bf20633cab0bf2bc434729032dc5982fcb31462842fcc10a91824f84f8bf2dc1ea4d8bf2bce70b71be5385985718207b35caf08b12a3d47193e2ac3b86c8651d25f8578df182538304791265b9de1be2ac598dd1826187d8bf13638c598af19e6385784b90d2cc28ca11763a42bcc308310a2cc9f1f631c234a73dc17e638c10ab1161de5f8971065481ce2e8cb0ea398852dc25c609421a231c5b9860b73947790321a31c3a96610a1de5f87a96626caf3fd0b)))
(br 74
(br 135
(k 8 19 0x1f25186d89f304284970a1394689031de31cc122230c519090bf3c4828619a637c808d920612628c7998e5386387d97e1866586b0ee4042fc8f1c63bc839521c23cc234379f614e4f8838ea1f4749361361da4f8bf1963746a89720a434518a72ec4346089f12e1d6518d310730c1ec4b91e19e24ca90fb31cb70798cf1262dc6d99a3ac738809fe0de29c7793e2240cc8198620a444394c11ce1d6234d516e3e87586511238c619220fa1e6818d910124c9b0c316e5f9660da29c1d50710727c27c8f1b614e27cb30bb16629c2f9aa0e626c7f90d32c3bc8387530c30c458b32fc1b44288b1ea31c548e5057354fb08894e186478ef364ab)
(k 9 22 0xdd186334708768eb4247a8b719e1d62fc5ba0a08b3ac688ed1be3bc7a8f935c4448498e508b116e2244f8cf0609ea7585b860962788849762cc748ed1de7386f8a917e2dc304cf1ae31c73a026f8d907a334788910e61e433860a1228c548bb18e39d0d0679522ac33ca716e16e848678de23c5d880858a22424828db21a6f8808d718229c598bb31c30c598ab0e6334889de798444a908f304598639a6384304c30a928c2cc5f88b1d23b46195627c34cbb0b33bcf706e9522c47b8b30c139c3342cc5b98237c51860952244bf0a92125587b87b8c12a45186c9be39d0d04596e142698cd0b72a435cc10a928c2dcab0c12fc19c4794e26cc70a921a2cc699de0e73046c8c71562dc4247584598e18e608ab21a5886788f1ba5986093e3bd110a30c71ce609867d826cc72121768886589f2125985488b07b2ec779621625f8598549622845d8a33042ec519867f86187a8d5186598f91a20b33bc638ff0ef33c808df2a4444599561ba1a222d1121a1868487990a1a66a8639be21a6584d9da5887d8b321a1be538b130414e7785f0fe33c29ccd2ed030cb0ab1366186398235c778e70cb1ae31c7795221230c6093e21a4047a88195630c7794e1d63744b8c71b63ec4d88693e224304a708914e5597e0e625c39cc70f71ec5491111612e2a4428e53543c4e90a932cb10eb0ef2a4428a30869823f89718e1c631c9f2dc29c3fcef1061f44d86e89b4346585090d1963bcbf0ed0ea32ce92ed0b0b7079212334a915616c338731b21522dd110a919a6f90d10d3dc2ad030791562a4a30910f71125184199a5f843442a063ac828819090fe3dca901aa12234d3088912284a32cc29c2fc539662848584d93e13e708589521522443d4d32dc424538b70f25198210a1526083dca310c688549a61de29c54a126184d90913e28c5987f95234c5b8498852ac2aca709f14e2accd0f71462a4c32ed07))
(br 70
(br 135
(k 8 24 0xbf0bf2bc2d1ba3bc728f517e24c639421427d89702d2c423c5d8cb216538618639424d83784485a2c47d8091da5183dc589422dc5f8c13a4788748499021ce45849a160cc21a6a93e0e61543e8912dc1ec5d9fe12e3bc728b726c1946a90d0661265b85a19a0cc358f730c3dc498bb1865f96605a25c608db17e1664f8a914e718638810af3547fa0613e38c7288b0b11f439c83885196354b30e5116388599a210d2cc518be04b9261fcb33742ec4990d1ca16e588ee1ea354598b713e779030fc394578c10cb3542044d96615e7a8588b31824b86d8b1166518588b329c42c598498a7284bf0dd14e14e618f517e3044b8e727c38c618e70a32ccc70a91422ccff18c2bc4989b10b2a45d8dd1460d11d24d8dd2cc2ec6190b166538ea1860e2518a90af39c2fc639421827f9c21de3ec7a8d11ba0e2518c312238c2cc930c72a430c9b1821d631c4490b2dc3dc598c71c626c5794e36cf3)
(k 9 21 0x8733c37cdb0b11762a4599de868cd19634c849012225b8c30931862dc394db2fc33c2dcef3ac4048890d1c63ac36d091da3e4d70eb1f26387c90139c1d6888c73d4444778cf0c728428cc111e1ae4d83bca930c33c6b90d16e31caf0871b6538698b718e2bce70b11ce599e6212284548bf17629c434808ef1aa578799661622a46b8af24c36cf50a9166434e70b330cf70678e32fc6088f1261ce3bc7b96615228c508889263d41422f98e58873976182284c30b316231c9b0bb1822cc4393e7d8548b71666e88328c38854a1a224214889a23a4d716631c7c8cb22221a5d8f71c65081fcbb1667785f8b13d42847a8c11d24785b8b11c64d8548bb1aa3050104787d1a65490d1122ec9702f1766185f86327cff1111b63fc798c31262220ee3e8bf2c431c608e302fc6731ca910617e77831c471fe33cb10d71de404af1765088892e1ae12e5888703531c9b0f310d1ba39c7194230c1f88690e53a0616e30436c870a124c7c8778d11263d48696616647859a221962dca7088a123fc669761523045d8b30f24f87e8b316e2ec6d90122229c9b0670a93045d8a71ee618798404f31da509110cb29c378d310139c7a95e8385083bca12ec498d71f622c7185b8549ea5f8548b725c2ec5080d8e90ea3ccb71b62fc9b0bb16e3047093e1522ec788e329c28c1fcb707e90238ca70e719e4b9621d63bc658e50b71ae6087797e434518488a933c424609761222a4518971ba304f70830da698488810cb25c428bb1de738668549ea344f10c141c0ea3f9f619a3a4d508526cb30c11ae3743dcef1761ee25cdf0f73ac3050730d0b))
(br 68
(k 9 21 0x32c4044b90d0d92dc7c9050bf16e7e9de14e1943a87690a3d48299e1de37cd718e20a4343e8f30439627e8539a63843d48b22213e618508b137cf70ef1ee434e31110a73d4162889fa38c7b89b07d30c668619de384869ce0b7444618bf0c12ac2dca118e1ce5d87896629c3bc9f08f07797e5089f11129c599ee7d88084d97628c828ed1de30c638b70db1ca3bc2444b96231cc10d910a5f92225c4788520a3e45089f21a3b47284d9ea2fc638ef2bc25c509c67f87b8af0f72ac498970a12dc7387b9460a12dcff0ff2ec15e7b94e818518b717e2cc0fa3f8c10a317e3b4b71be2c4a10a317e2cc5893618e28cc30f71de2cc5b91e0c12843e8df2222fc588b705d1be3fcc727c28c1de7a8bf3041b4c729c146728c70e51223b4758768bf1623a49b1863d4c12ad0707a8d72c45984293e28c33caf15629c2cc3a96e1ce2c4c70972fc2ac6087496e4045884293e24c538fb3bc2c44b8ab1221266087d97610a5787a9461f64f86688b2cc539ee1f62bc2ec518510ea5889106327cff0bf0a1304728f91b61ca888518c126c26cb30669465886083c9622ac5b8dd27c31ca741d0b033c599227683a9820da2fc579b21627e8e10434c11b42e8df4141d4550a10b7154868319ea16e678e10b73cc6f876a0a14e0d44f90d1ea1bc7d8c31b44147d8a71421f6638e70a716429cd71d20fd2c4f51341d25b8519822fc5d8b320a328498b11be364818af1d4cd0b114e3d45d84b9821826187787a94e3a4598fd2dc2dc3b4c12bc7d0768df116588779861627d8bb09b2dc126779661423a4bf0bf1821cc59a0e12228c7990738c850930a12c4748970a14344785f93e14e598c315e72831c22cc129c678bf15e12628cb10931d228cb70530da2145b93e14e719ba16e28c6b8eb1fe1d4799050a14443acb30b314e284c10a7122638778912fc7c8638851c625cc33550f)
(br 88
(br 66
(k 7 16 0xfa1c41f4d51e6284354af1e23a41f4c307d17e11e31cc33f417e424af4044242fc7d87d3f454877986758578a91d625c3acfd0a91fa848c334422c23cd121215e438e31227283e8d71052ac508b71e639c1a2549d618e2acc3122768718238e217c3b830cef1423c48f0e34043dc8396620e4199a2222ac1f4a910527c2bc8b12e42c38c6187d1b6508618b72cc2a4578a119e41c830d512e22c3bca9344f5)
(k 9 19 0x4d26c2dc9309b2843f89743c478910930aa3cc479ce13638c478a13bc244ff041c4995e2447386f09137c24c489de1e67f8aa6a8408a112210626c478770aa668738e317e37c678ef2dc354389ca13e2444189b12e6e85098e21e23cf704b9422ac5189f0dd1024d87590610d25c6695213e25c7909b1aa3d4913fc5d0508911a60f80f89f1067f82441f1521fce70d31aa26c728dd0dd2a428c3f96e42c618d143c43c5f909182334c70ef21617e498a110e1ce4785f94e7b8ca12e1aa838a70d535c344388a73dc25c489be12e7e87f9421ae25c498911963a46888b1868787e8c33bc1ee20c4b8df18e508790ef17e3ec7110e2cc538913941d2498a310e29c17c4395627c414a9186244ed0af1ae29c7d8439be1de25cff0a71fc27c4b9fa1063bca909712685849a0e0562227792230cdd1b429c748839ea35441c8f1be1be21c5b8c73f43546d0db1863cc678df106404cd0b715e33c6b9ba20e2cc6b8a110d1fa4385796e08b28c832027f857835ccf25c558a91221b62445594e0e2479ee11e1fc26c8b1663443f46694e1aa4346687c90b14e288871764b8459ba116548268a91d6354434668ca3a41dcdd2441fe72942738ea398d70ba15c6786a93e3cc3a876a0a11c3b4770eb1524386a96e0aa2ec5487f1ae30c579ce0bf3050d09107f16e21cc11420fe5d85b8539be39caf0912a4dd0758f21fe5787c881304304479527a9664447c90b1fe1a47587791614e6e8d70d51de3049b07f20c37c578ff21c39c609260ee21c6a9420f51f6404791162bc799070fe47834c9112623d0533422c182738c323c3ad070f51d630c911fe0d50aca13f47d))
(br 84
(br 135
(k 8 19 0x134c12cccd14e19647859105404768828e51da32ca11a208f166328c13740e511441d050b31dc6511e3c4769fa1021ec1ac971461fc6884b9360c723c650f722c4884888f3945d02e942196328329a223c598a735442429cc11aa244618da0ab23c1fca10ee29cf503d9ee3345183d8b324c28c3d8db1b4550cd1ae116658d10932cc4446192210d334329360c329c4d9463a86d86687925c22d050b72442dc9f0a720a478558b33dc23cf509716e39c7b98214227c609863e83bc570721421e4cf0813b41947f09718e3686694e3d4bf)
(k 9 23 0x478ef12e1ee334bf15e1ee1f6668e31da21c4b8a733c5b87b8cd35c6387b9111861ee7e87b8bf14e668ed37c3dc17e7b9ea4043dc7d901374e71867b8fb08e15c578488a11f66f9010f73343dc6710e1547689716e31c6b8ba0df39c2cc5087a98232c689de31c5b8868f52bc26ccf06f19e1fa578539be1fa4189b39432c6f9111822dcd71d43bc2dc670df40c5f8778ee2064b87194e1de374d71ea1de29c6b8f51362bc35cc319e7984b8d73ac37c3a8ab13e85848853a2222c30cdf1961c65088718234cf701590e3ec4b88893e3744888f39c7d10920231c888b72162cc3ecbf19e1f21267d8ed2163f4d710b41433c5f8df40c3b47d8e51fa40c3c5051e62fcef0810bf20a558e31ba344858488a32cc222489e21ce2ac7c91e11e7e9ee42877877a164443ece711e27c5b8a70af31c284579ee11e3dd0d35426c40c335110fa6b8738d7284444d10b738c1dc3290b13639cb305ba063bc5d97e1361dc6d87291138c598bf0b33bc1a4d11aa4048510d07d1fc2b8610b338cf508b1022144d8a121a2443549f3ecff0cb07f284438b31051f6418679261947e8438831b420ccd08328c194308a32223348f06b0cf21c5190126c4447790119e3ec518fd21420c3888f1427a84388308715e2aca111126c479ca11119431c711ca08f3550d1ce4042842ea0a3d47686199a4f86a8df0da3d47294e1f22dc858cf14e13e388470b2136868408551265088f37507))
(br 80
(k 9 18 0x1ae32cdf0b73ec37c608b314e2bd0317e43413e5b8c31823947c832cc129c1fcbf0974342fc7190d1965d9ce1ce10a368af17e37c678cd31c34c558831e624c3ecb317e30c3d4e305d8ee2bc4b8a716e8584b9ea2fcb7186186738e10d61ce2dce910135c39ccd14e0ea43a0621615e424910fe16e608619763ed0d3bc37c35c27c3e90329cc11de2ec0f6344ef2bc7d827c4d0721fc2ec9310a5f9ee21633c638a31f2364558888638ce22c6b085996578358cb1f2608579ee1ca7187e90d196214136719ca4043f50519a5d9fe12224c3f9fa5f9ca3d47687b9b23341cd091821de1de2dd031c63cc91194244244c11742044d8fd06b1747695e0ca5182a8b73740a32bcb71013f428cb30af0fe37cc11863a8598cd0278b3184498450631ccc10b70e3304911f430c30c439822ac2ace11b63bc30cbf1fa1de344658ed1fa31cb3215070bb09b24c28c32c932065f8779ea14e24d0709f0de25c5f8d70451f6408c70c70ca499660f624cc108113e2147795e0851fa598d50d224c608f54044144d8a70fa3447786b9aa3d4728778d734cab0ed1221946a88b06b214518bb30d0f)
(k 9 22 0x4d8c317e3ec1666688f1c625cb70e93b47a84589b17e17e6387109340c5995641422c618cf1da26c838932bc3a45985b8e51aa778f51ae2fc9f0bb15e414658578470d21ea848bf29c2bc5f90614e3d45b8931f42dc8f0a314e2dc9708b21631c3a95618e35c7796619e26c5790b1262dc558974342ac7390b16e1ea434cd1aa30c9f2044142b8698cf29c5f841cab37c3bc971071567f8778db1c61946790e1f6638558db1fe7b83e8ef10a2bc7a96e18e1966f9861062ccf30f710a41c7f9ae1da28c838fb16e14e3e85b92e7386d87698614e3ac5d8bf27c2cc678db26c7a81f5110e21ca7c88698636c6a9052ac41c7786187529c318fd1c2798599ce093394868c71de3442ac7f1aa0fa4b89f0573b430cbb07d29cb70729567f833cbf0a7304718ab0db2ec7e8538ed30c3b471875424214b328d0f35c5d90921e30c6f8fd22225c608fb1d22dc518e30d72ac19a558d52fc0ea6683590a1823e8e526c19e3287519a5386187521e0f63047d0c31fa3d4852cc0ea354a70932ac709031c63ccdd42c91)))))))))))))))

set_option maxHeartbeats 0 in
theorem closed101 : ClosedState 101 238 (Nat.shiftLeft 1 101, Nat.shiftLeft 1 136) :=
(br 91
(br 93
(k 8 20 0x429621ca468911c23646a84288d33441c7f9921c23248788d08d204488649426288388d2a4136448c92121e45484d8d71225084b8a9214bd0bd0a12c43243487926c3fc810e72343cca92d5031122c4488fb1ce20a838f31fe162398a91ee284374728e91c2408fa1b22a4348548f23ac448932123fc3b4778eb18e3c48294220e2f4629011e2468972b435433c749020ed1a4b11124241dcc90a118a3d4678ed1924687397a2a49d10d136234828c50fa2b4478891c6274638f11d64c87e8f91923b425d0b1d21aa878358670c68687c86a8fa33c75a0a20e7a8c72543841924e83511a3483d9071f43cc910690fa164890691f64284886921e3683c8b520442c990d1112374a129c1e427d091b2204284830a11a436440a060e1204891091cc3bc7f8fd1ea39c348892c426c9915231ca5)
(br 99
(k 7 16 0x1a2449aa42c2cc9111a1663a4a114a2f42842b45e89f224798e94242247da0218a244798e51d22f4f90a117a2144a8e31223e45990f1d27085284487f2b42bc91067214d90879c22f45990b1a23fc2f47088d21c21ca114a2b466972254851062447f89d20221c748f313e3345690f2642b44e90f17a404798951321e643c4a9c21f2528668eb2cca901b4af142698db1da3d473870a1e21e1b4b511a3bcb1)
(br 87
(k 8 19 0x414a90e9284488829e22e43543086a9c627c229a21d423428a02458ab1023445489713e23c4e9b222441c2850b18a274ed0d50ea2444fa121aa364488d11723747f88089f2b4f910910b3645a90d1ba314204cd10715a43c869a25285a87f844a1240c879d2404414fd1013343f4c51722163e48288b11e6c86a8f91866e8879071162944a90113e689622121f65684f9fe3bc2e4c50ef30c2a4f30f31fe33cb108f0d92950f384214708b11ee3647690326418a8189f1161ac4788d152648758ff0a13cc3cce90e6344878878f23e47183ca0a0ae38c3a89d1da8188693222433cc904286e1e46289542c9b)
(br 75
(k 8 23 0x1e6799b23a4234f50d93e438d0d10327434d0109d1422943a4bd3f44047e9f60f22850b18a1ce34c274b902a2443448d132109274a10f91e4344dd3943f44e92a08d3943ca1e07311a7a90917a264264a110e314f703c8f34245690121a17a338d904e97e3cc838953f487874a06548f743c4889313a2247a8ed1f63845490b08d1528087b9b213e2cc7788b14a7e8708bd13a8687098a668868d30cd41c878569ee404818730d515a848399ea788568a114a2044f8951f221a3e4a90ad40c4050f0e11f2284ef0f931443c6296614a314ed3ac3dc688d91d242c3e455a061ca8083c99a3c48788189d18a5c9360a943c4c8d520e3e438c4492a40c428a518a1ce394718f5274c30d91d61044f8e72122444a8d318628434cd10bf3c42444ea1e6486c8858ea4044088d06930c364a51e6202748a91322f422c5490b324b5)
(br 90
(k 8 19 0x2f4728911ba20a4346e8e51ce688809ea4e8a507e2f40a4b10a114a8286a91214a2246b15a20255a120f34246e8eb1ca1ce3746a9423d46918a112112848930d223c738ff11a3cc829e2162112184489aa0e6374bd20a162529d2089404488d103f3a45889526c3f43b8a912a2f4458f132423440869162324828478f21b68385f912294c3109192404788e526411e205030aa33c0349d0d5132728828a70d22c4568993dc1d61697e3245488587913a3b90f0149a2404558631921dc549a61ee1e4538ad1562646489d1fcd9)
(br 84
(k 8 24 0x1e27d90709e2fc4788393a798f90d53ecd30e61166d827445a0e3e4848fb1b6404e50d32127187d9de1f635c6d8f31d22fc678ef09e85835c58a0e42c5f9b21e64045881e4cd3bc7884999e0aa334d90da1163646986b2021ece50f31f63848394e0f10348087b1b22e48484f1164ea1e1ca3bc3990b0a54246709d3f4424838fb2843bc878a520a3f4749070a53cc338e31f26186784aa0e42c749050e53e42ac2ad0f19e3e4fb09d1ca798839c609d41c5f8fb21e414458fd3c47f0dd1f22cc55825a1217c2cc5689d17e618588cd42c3444892a2841cc718f90f92ac7d3dc21a2b44e9e23f4c90e10e11b26a84ea1a30c435010fb3e43a4498f71422fc4c8911168485f8371fa38c868b9414478838f713a7988396610235c4894a1c633c4e9927583445e97e20c858a51ae2c41cccd0b1172828ab09d0fa6482d88b0e6568c30ab17e2748590513223cf30479ca27c1885b0aa2644e90b43d03)
(br 78
(k 8 25 0xc90eb3a42c442a1e21e8087685b0e63bc4a8d30ef16636c80806a1e6a84a9d21ba3cce5172324f10eb0eb1de2cc4c9e212610c8787a3943247690a13c6d9b21d6204f111e2143d8c30f239411a3c8911863384f1321cc698bd08140419cb91628785289917a2c46ca1a04303439a0e66838cf119e284808d91623345ea121ba39c848db07289f35459a0e38c7f8789a61aa2544f8b3212758668d91fe798c90d32c43347297a3f8498649d6424798db1d24041587890119234c848852b42c4628731921845e8853f48b10f1d61f4214d91221da2b4f10eb21c3a4f50f52c4314789fe1661e41e4e9162364cd0d517a2c430a122126183f9327b83483c891354768bf0bf404528c517a1ea2023c8f12e42f45f9121d63fc3c9021e24c8404793a40fe3345c9e28487f8511325586196217a0f6868a732503)
(br 72
(k 8 24 0x1563c9b243ccf18a4347184f1e63b47d9071f204c0f8e739410a1e50310c13cfd0878f23f88186490a848728e30b914e38c791121fc498ed3c43144c8cd1a2284588c30c33e440c5690f3c430c5e90718a01a8785999a219093dc3f42345e8e114a2c462a1e3d4868fb1923b4778e31f2424670069ee284284671d240c394791f2424588c510917e0563c8f736433cc90fe398878bf0e630c01a5689339443c2b4831da3f4650fd1723c8849ce3ec2e48d19245884858a0e2f47987990739410e35d071923ccfd0f93ec3e47990717e234f70730371723347907a2c4788871ae3250334c3e4868bf1a62842b4f10788ef1e5030c31aa39c628b90933a50f0c51da8386c86a9e238d0909532419e314869f621224d071ce2fc648629e61de3150f384eb)
(k 9 21 0x2242943144d8e624c5690908d1f44f88f12a11a23c7b8951ca30a1e26425410b24c4388f1b444847a06156468991cc4f8878ce15a789a61722b47b88f1d63c45289904d8a515a2544c99a136788bd0b31622f4930fd1e2538779d616281a1e0a5334808991422c47c8c91cc24c6689f02b23c448569e211e3ad031328488183dc9515a2f50f0da3f4e509f21e21c588931a623c398eb0a52247b8f1192284034ad1326c8f20a740c4f89f1e4b312613e589051c229ccd0ab23c56a1e2842e47092a264324e304088d334448991423986c8673ac2545c8c9142264569e2162172508ab09f2b48188f1321321847d8b124c284eb0338bf2345690311e2650f0671427887e92a698fe13224c808c31662e436c768f11728187a86b8670d714a23cf51de818ed1ba0ce788399fa6c8878e10733647185b0d91ae788ef1fe14a2e4788ad17a3f5091e4344588991020c26c88199e3e4f71011323dc508ad1fa3145c8c92127586287b9321c23444ca1e1e28187a8e12122343850f1d65688797a2841d4819727283e4611b221e21c7b8cd1ca3b47c9a23ec648818b91ee7885c89f4043947c89504e18c3b9c21e25087690f1ee39cb107910e224808dd11a24c3fc9f109284788c93f4d3214334408991122e47487906142443c828f711a0943446d10e0dc2e46e9fa13cd30b113e01a568991fc43c2645890134c730b915a264f109517227c4687b95a264eb19217229c588c910734c2c48f1052942b44fa12172788729328182187719e2e4779070fa17e56852902172448378bf1ba34c679620592b4f11ee08e1dc990a7324324c53648b)))))))))
(br 97
(br 87
(k 8 25 0x14a41c778db19a2d4879c6364768b32064045689d10b1ac2944e90311a244448ed33c3e4f70a11de056528911ee264588ad04289910e8593a0872843dcad13a359a2122628818308c52342150b10b2647188599215a388598f92063ec7189f224e504ea0e10a4386516a2943545f8a52b421ce110b17e4b8779073cc40c859b62063ec8909d1221d6508f31d2768438ab1e6264f70d91c22c45298a4083c83c86b38c6d8b31b2224729030792747b90d19e2c41bc0e44294219474903112264608f31032c440c910ac344ad18a4a85887196a33c6d8e11fe3e4394ed0c112a8585a93a132384ad1923f84090f14a25419c79202202568408e122443ca11821fe2944a8db2c430450922142204c50910aa274c929c1e4288991624345590919e1664345090b1622ac5f1e631411a728d52b4a9)
(br 83
(k 9 21 0x5b12213c7f9091e241c7c848a0638c1ca1249120e27ceb1420de284488690b11c42343891e1ed0f0ff20e1662c50f14208f43c5518a35c214f10cd10339462a123983c50315a09f0ce26c528f73342544d166878db089424808788f7244790850f13dc1e42199a28421e428671ee16c6b8ad1cc3d47b88f102278c90731d6488648911d68193a1e23944e84884e90a339010b113a758fe1d65f8890e21e44a8a51623246da0617e206878891fe1e47b99a13a2d8468b13c419c749051ee3145f8cf1ae394732020b143c6489510f2fc808fe17e3c46d8a1244d90d710a2745683ca1e1fc488c9304294304bd21e2745087b9221122cccd18a0ba8086292a36c6484c8cf1421c44a97e4b81a48d0f71e42350f08d324274f512e11a7386785f2fc3a4609421aa224588991023343c90f4243c4729225486d88f0e5274364c10c12041024e8b1434434448c512230458a063ac39c708eb12a878770db19e274449011ba6a8448730ee1e4ff08d3c4a3)
(br 81
(k 8 25 0x2f8ed10a3d47d92e2fc6b8890873bc628cf39437c3c9fa2d4404858c540c33cd90e1202294409d60be25c448a50e2204559ee24415a429e20be434768ff20e1946e8b514a338e70ed20a2061fc318771b63bc859ca3fc6290d1ba2f44886e8ed17a8485a8c51fe2443287f94a3387b8ff17a3c8920ca2145296215a3740e8e712a2945a8f517a6084288d1b6434778e712a2943246b926192344f70b93b41acad0cf2d42e45690e1ee4c8569074042447e8951ca5e86f8cf2c4172648b53148b06b08b24c818cf1620ce3982f8971563c4758fe3150f0fd1ea394628628f537c7b87a9fe10e5584596a122264588c512a8684f88f2943d4399824e8568a512a274628890ff2c46f84e8c526441c2ac9d14a8585588b2a43f4778ed1c23c47f922304cd0a905491a2b4db0c642c2fc810e92544e87e8db1262c4569a21ce5e87d8e71023ac6289d434a1)
(br 84
(k 8 18 0x4c8d53d47c84a84a8d23550d0d51bc408868f91744343b8972941bc1bcd52b43c4668e92024686a8f92f4798a22941bd0d0d74245c8810ab3541fc851f221e5e87c8d514a2745e8d71ace50ad324234498f90d526c5e84895618a41836cb339c2441bc8311a6b85e88d106204970469663f8214f91dc3e4c93f43f4b103788b10d1dce50b91063f85988339c4b83f88312e798468a517267845842926568c9162828408429e24342c4a50f51064e82f9560be4d85592a25c25c778f51ce5c84a89716a5097e1f220a404818bf21e72881a1218a214568d52063349b1b21bc6d8ef0d71de5e8214f93c42f4878cd18a4884287c9aa304a50a13ac9f)
(br 75
(k 7 19 0x1be3f438c4990113a608609ca3647b9031d63c42646d89b1aa35c748691e62f433d050e51d63c48d09d324b50d121a40c4e8648950f2458508871324f86f97a0ca62972498df21e42c6d8b512a2242b9030c219a4e84e9b212a2747e8bd3dc8083298a324b30c505615c4a8b31a22f42646a8d13c419a6a86741c7c95621e33c6289313a3dca5)
(br 78
(k 8 19 0x3ac878df14a2d4778f709f162254528d533c7386a8628be2c4529ae21a27c6a8a516a1f8869da10626cf509f0ff354738d70d63d4678f71922c43d4ed0ed434670e50991c2568671661624a8ab08b2d4648fe09e214838d50ce27c4a8f509f294bf1be3f46a95617c3d8a11ce4343dcad08b12a5c87e88b0fe3dcbd07b0ed41cb508920e1ecf116216a24c7b9d605922c8490300e074198a12163ec7b99e19e6090e1ae294488791622fc2f46890d1f640c870871824a8508bd16622cb50953248f)
(k 9 26 0x870de2fc8186c8528250d917d031031242543703716c498eb09e11e15c7e8d71ea878528df3dc790d917a20639ccd12a15a2c46fa1e21e788eb08d1722ac569ca3f82c50f14a21e788c51ca1ba234629be1127b8558c513e2950319c2cd0f0de3b45f8870ef27ccd09208f17e3084f0921e43708f1cc3648f0e620d0f13e04c2485b0ee21c5507b89f1e42d9fa35c314254688810d66c8529ee1247ea0613e2fc430a511e13e40c588bd3341b2879fa8487b8ad1622e4598fe09f1663f4cd1ee4245c8ad3ac26c0de43ca52ac6289917a13e39c878fd132598b90f72b4e50ad142224768e31720cd284569d63dc4c9e20991c6558ff07918a394b90f91ca7887296615a7b9be4283946c8cf2943f4eb0b12547885993214a4d8bf09927c2945897a1d6334429421e25c85c87794218a254b120a2cc4984c97e26cdf015903294498c91e22fc4c9ee0b643c8487b90a5691610f2843982d95a0ca3944a8732cc5c8669620f222c3994a1ea394569e216627c678b12028187f89f1ae2242ccf71621ba6c84fa064283f4b30459265689913e38c7f0e517a294ab3040a11162b85d09e314468ad21a8285089311a2b45e8950ae678569051dc1167b8d9206334878d71de3f833d0d10a254468930ed20a3b8a137c24c4a8a13f4284778ad2063ec7b88d13226c838768952ac8705890e2841cc7e8712f44c90d2065f83f4a11fe0cc718c107922c849030c51fe878339e621a828229ae47843c459266496a0ff1dc2a90d06e11c2e8ad17a3341dc8504595a7b85f8f71064a8288831262027b9091323c45f90e0a22024389540c304458f719c214568ff1ee758708e50f719c588d743c2c4868bf0892f4608c90b33344345f9ba10e434ed0b11662647710d1624796a1f24341dced1320ee5f8930c12062fc9f2941fa598459023fc508a513e1d65c8bd31491)))))))
(br 85
(br 95
(k 8 19 0x8d1221422447f8b11927b87d8d143c1f67b95208d1fc1bc750a921e4f87d07d2c4538ce728d91da41c518ef10a1ee3f8cd14e3f48784d8a914e234c71cc19c468891723bc19cd11ca2a4214469f63b456a061520ea364638ce28c398588733dcdf10b0fa1527a90d1ca41c8784d8fb1ea428cd15a18e39ce110b23436ca5304254378428813bc31ca905f1f4124fd08d3ec708768a50ea214709be5783b8c708518e2545495e244718e714e2b49907799e04e17c668af42c838fd0d119229c950f120e4347e8fa0fa4349907d11a4f8858fd2063cc870f32b49d)
(br 87
(k 8 21 0x1985d0f31c24f84f9f6136288e320e2023a84499210a2645a8751ee3246289515c3244e8cf20a3147b8f61c23cc629021c63a47a8871e6314648838c712223c3ea023747b8ff2c49b20e10c438f70d61ee1fc8383a33c408199071643d84098a3442e4950c120e3fc3d98e38ced0628f71523d94a1721de608c51ca3a4588f118e36c878f5095162828829521c2414879e6468848ed0c2314378f714a21c3b46286f0c2158869c23c42445087131c13a878c719e4c86396a6a85c8b121e4041d47d11a3647688702b3dc529f221e0f24a8ff0971ee3e85896a21a2125a93a0da2844aa0e31416435c6d16a638838b53041bc4345918e19c6b8c92950b)
(br 122
(k 8 22 0x468f10a9364768569023a4688769222646a8be394518528359092165a87698a1be548539ba1fc490c51aa3c4688ea16a11a548ad1aa41c788d110725448899334244548f11e64148090b38c3145a8a909920a668e514a1d4718f14342b4869f221a254e10a90a9204528468d93e431c9108296a3e4788a31a627c99099354748e11a287819e878f21cc7b8d910f2443347f0868f219c6796a10f1e45a9be11a2d47689131c19c41c9121c2d4dd2c429c6290b07d10e374ed1f613224c749fe384548588438921d43c8e608f18a768a90f429cf10931325a83c8b5294c1)
(br 118
(k 8 22 0x1e433c7f9b241c1550b17a3fcd30854142f4731aa314528398850fe325030c9206788428a5365090cf20e1e4788d71ce37c6a88d394192158930c91cc3c4793dc2f4698b907f2c40f28190a3dcfd0528f239410e158ff14a698730fe3dc6a85f2440ee21c7f9a623c5385c87937c2e4789093f41d4838fd3dc1924244920e3985c8c91b23dc7f2d421c3b90921a1224d8434791364f90b05713e8087287710e4684d9920aa4044288318a5898210e17a2d4c91722942c85a8793944248680f20e488d70b93cc7d8e10791a64346f9071ca344930f71ca6a8648b5122808808f71b63150325c1fc3943f0ee25c5386a99e2167f89508d21c2547b0b54341dc2f9624e83183121a21a4f8f72161ee3046d8da0622784fa060da3b8608b92042e4e51f21724a8678e73444245a8298ea2144a8c52f4a307712235c838e50e7344448f310514e5886b87542c3949b0f7087274728a7254c7)
(br 130
(k 8 21 0xff0d32f434cad14a0b913cfd202314538e619a3084c88f08f1b4498c542426c468e339423c369e211e2d89f0791ae3c4478e51be338cf43c18a398791423947d8df3dc1cc1e47789f19e87a061321a61bcb114e3ec728cf0a737c7b90a21213e4c8531ca3f4309071f637ca30931ca1ca5385c8c91aa8585c90b33424ca308916627cd310f38c325010ad3dc9708f172384679030e11cc648878cf25c424728971724f8338d341c43c599ee37ca90cd1523c4688690e63245c8a510b18a4d88503129c23c588c542417c4b89514e5e96a1c219c848dd0930ce688849d236c808f31ca15a788fb1091c229c688b328419c4d9092a4c7)
(br 126
(k 8 18 0x2e8a109f1125c869212448cd2064346e9072942a4751c621e6884a8a521243c4894e1124083a89110f1ae548a514e7c8548b921228c334f30e311221cf91fe1071c666a161a22246b8ff0661ec43cf93a41fc448e339cbd08710f1ce338f72121c23fc3988729c29c438dd0ea1f45189d0ec335011521461122f9aa25443cc72c41b429c818f91d243c7512a2949b08707d29c155091f63443949b09b294c10db1ce3fc1e4b115219e448a312a1fe5c87f97a1e21aa29cd11362947b8a918218e588b942cb5)
(br 134
(k 8 19 0x1426a8e51ba1222088594a1463346e90a39c28cc50f708240c6f8c721629c9507d1021ec31c830c724c3148514c25c2644f0f63fc254851a63342a44c8ff31c77083a161ae3d8791460ee6493a1462a443c791221fe5c8d71e21ca3c4c927c4243e85f1c2244669c60a543c25cc50e22146f84a98e18e6a8429ee4d86883c8a143c42d0119213236c699b20c62ccf90c91f2788e50e51a66281324ea1e7083e4791e23247d8a327c1e4699032e4ad0f707d36c858910f73248084d9321022143c93e6083a8d50fe28c6089d10f2147389518a31c649620933544e8a712e2544783a8d5192488699721627f8ef07f8822c499075294b5)
(k 9 24 0x18e798c73a4858a71be39c5a8cf13635d0f0e93bc334688e918240c679f63243a42e4ef3941ae7d8f314a6e8628c11523646790b1922b44d9ee067344244c116234c8786e9b22b45a8b91462f4528cf192314ff0f31528383f8bd10f354548c11b2214528a710b18225c518a91e63ecdd19a394568cf3847185483ecc9394215030a91b443c8d08d29456829cb11ca24c2b4f71f66686a9461ee34c3c85514a858ff10b0c914a549ba21e3dc4b887897152338ad0a528c5989902b0be24c438f71fe6998a1460f224c858a5334bd3e425c3e4e51ee136568871323cc7f88594e3747384c8f31fe2b4c70c714e5e8468ad14e3746b8e72163fc5e85698e1a83e88d13211a264ff0df21c264e707d2e442c5c8a12a435ca70dd324750778b3354354cf1021b27f86e97a2e46496a1821ca5a8518c240c4e84c98e11e5486088725c364c91032e4c540427c214cd1661665a8ef0db1f2568ff07510e25c4997a17a19cc70e11aa2f46492a19a8181d25e8ce3dc679030873047c9ba09233436c8d1c21aa448cf0cf2847184696a1aa3a8709021727c87b992728728ad10e3745a8bd2743343dc19d0b19e36c6c96a1d21e4bd13219a26cc11ae539e214a0d4878ff19e36c588c90569f22a4738b3354334818cf16639c7f8a91ba324850971ae3fc838e714a5e84047d13a2f46e8ad2d427428c6913221c528b11d26384b8f71ce2b45990314a2746389f1fe214f30b53bc3e428821cd33545489b1de174348810ad2d421c4e9261ba23c4e8a1324e509d0622a427c4e9d22845686d1ba15227ce310f1462a4f917a162778e531509))))))))
(br 87
(br 88
(k 8 22 0x41c2a4868dd07e3a4d70d71523d82e9e614a20a26c4487e4f81ae0e86d04e27c3f36c3e4ff1c2688ff1e61b4828f90fd11a41c2246fa161e8b514e1012645398e2a45505505520e2645090d3fc7989f1b233c8b05521631c8690721c21c1489f0db0fc6b9071f24145487b9051b28687990531c5305c9be4047a8839e23a442d0f1071723dc438e919e14a509f21e241c9f1d617e799021e243c374f71d61d23e88d0ff4145a83288d16a2046e8c93cc3a433cf31924285a8dd1e223c4487f972324f51fc41c6a8298f53cc3550f0f31fc31ce107f1aa2945aa161167f9060294247f8e902623c858cd0c90a314c7f87e1923a455102628838e31aa1d66c8f51063cc678591521428688916a3743e4e9172314950e120a3e41ae3e93e2645f86f09d13225441a163242121ed0d13e1f45c9fe09222c7c9d21d235c868991167984a91e8181f86f10e27c0d8c9103192318e30ff3e46d87f97e20cc1)
(br 82
(k 8 17 0x1051523b427c6a89915a1322a50542420a2cccf1c6274448ed344424768d542c166508ed1327f868868902518688a336c284718ff1da0ed34c870a10f25387f9120891c6688ed42c42c768611a24f9f24390921e20e378fd1073fc828a90fb1fe6282a46f1c63b4848c71de2449f1b618a858b504aa0a3b47c9a26c8568490b33fc6d856a161123a8f51f2212509051c610542cc704c8f91dc6c8a943c40c518a1314e101995a18c7e87690e36c5483e4db3441850b0873d41423c8a927c3645198a608848f71ca4148689f1fe0e22846c9fa116344f50eb304c9)
(br 79
(k 8 21 0x6b08a33c414678ea2243d43907511228868899174414c513a2ec144e31071323147790218a264265051a6858828c519a1727e91a31c264628d711a4146e9e615a2545484d8410e25c89109534474841c5d11a42c5c8d12842a4688a115a1a6438bb1ca3a4810b91222a4c73e42b43a8e51ba3f47c9091de1327f88d0ff4145084e98e0910de7d9091fe25c828a13142043ecc50aa3bd0b38441c8283f8a943c748cf1c609925c6990f1fa3ac7f97618a1bc4c9052e410a878c7344166508411222ec698531a2869aa0613143e50721242c4c85c8890f26686288d3846e8d907e8911944d98212a689da21a1be6b8b921e3fc8389d09d35425cf510e08a2cc468ad314c9)
(br 76
(k 8 18 0x2b50f2061ca172878a743c758a34345a99e0e5404828cd17e858f710b3bc2fcdd10b0e11142b8ad17e7f83645d85d99e42c35cb906f424518568b921ce118e3fcfb10f3a42841ec859723d46e86690e12215cff0ff3a421c3d8ff2fc40ccf3b43c4858cf1d20ae33cf510b19e7b84687b216374ed0a72fc3dcff08b166439921423247f82f9721c44a8d70f72b421e25ccf0c6424378a304921cf510f0ed324dd08799e21c4b8bf212749aa0454343948d1da3bc828dd18e172434778e91ec1ec869ea17228d091030de3dc778b912e6a8248970973d4124728331b231cf11922b50b0430fe4146c86126cdb0c90c92b443cdd09b1e2324d50649d6828459520f543c7d8db18e15448897364152818ed15a3744b8d73841d65087b12e848818ef13a2ecbf0329221bc4a90d2ccf3)
(br 70
(k 8 18 0xc62844389506f10e3ac7895a19e40c7ca021720973e50f17e37c568f736c3e4729031d63dc679d215a314748cf3cc1ca25c3ba1e7083d82b87b19e3ccc50f340433c8710136c1ec6d8850de3e4838d718e33cb90e10763c47985717236cad3ec2025c8e110e0ee2e4db0fa2241f2879033a42e4951761422e46c8e51c221cc50e90d943c808a118a799de10e43c6783690110218cb90c53cc668b50b525412e5c8b512a768799521b2414db3d4bf21e3ac838f71aa3b4379031ca1b6438f519e3cc598768b33142ecb90a92b4c9)
(k 9 25 0x2a4678c510a374868911d63c42b4448a92ccc90a1384324d51c60913244aa0e15a38c6a9b61427d86a9f21425f8c719a7a8e51d62747e90d1421b2828729721926d8c11e22fc325070611722446b8dd1421ee6486d891424789aa21a718868ad142304f9018a6e89741c728db354ed0b913a70838c631b67784b88f152152428911f28084e9f63a8828db0a23bc43468891091314344ef1e22d41e4b913a3a4d510540441c41c9113a7684b8b515a19e488eb1e21225986b8b31e24584d8a12244345693a0f25c87f91e648858cf20a7d829c5c8b32b4638ff18a20229c3b8c518e4e8869d221a7a8549aa35c2745c9de708f60c6166434434971723d45a87797e3a4db0db1f237c6f06f1421e285a0e1ca3d4748a71ee3b47b1d620e628868c520218a569e61b210a7c8ed13a3dcfb0879061bc38c7d9721c63ec7910d1aa5a8f10fb1e6758868d51f23b4628fb1665085c8a118a3547492e1422b4768b51d28099e10a2e47483ba0209c238751ea21e214378df25c5688693a3542b4a706b1d243c5d98a709021ca3046884a87c9092443649d1e231425c5f9426a8db09d1fe3dc5a8f34043dc41cf91be2127990214230456881172404e30f93a42e442ca11ba3a4628d33b44045f82d4d91e2838509f21aa799de2163fc608c515a224458a31223e4538d309d18a6a88f3d429c2e49d1222b4629f62162742e4c521213a31423cb93d4718e90611222e50d05c93a809c20f63545f87115a1aa628d332487))))))
(br 89
(br 79
(k 8 22 0x1071822063046f84b4142ec429fe12a1f4798cd3ac1d4e73f45289121a404588b91fe364258e52122b50f10521e2f84689721c304305070c543c34ce51ea12241c729f21223ed0d0871f643c56a121022c4e70c1162828ca1a619428c5d8c10fe37cfb0c1234838748c51bc425050cd10a7a8829ae2122ece71443fc5e8b11aa43c234cf046a1e34cf910f3cc2946687521e838589ce0fa5c9051823c851851897394394850793043ec758e12ecc90d31d60d3404708fd0e24b8848848d92744b8fd0f2668405091b643c668d928c414879be19234c858b10f21a4bb3744146b8829ce424234cf0e23641f26b8fe37c7787d8d50fa274124bd20a3e47aa0e3f43bc7e8a72128783843e91a21d0b04e9023245e8951be1be589fe7887583c8911a68784c86725c34c4888512e42c430ff0a543c569050e721e4ba121d6608498cf37c0f2538971ce3c45c8952eca1)
(br 86
(k 7 16 0x3b89e2d4d74147a85e8de3141dc379aa1ae3d4dd0458c11bc308911ee3944e9da1c20fa5e86e99a2448489909311a7a92e0ee0ee2f8a112a0be498a34342842f90516a678508e711a3d47f86a96a374c70cf1c211a1ccfb21e1f6254879fe244384a90fa24c354b51fc1cc3ec8b08b13c6083996a0d52d47f08b1322d47921c40c4b8739a63fc6090f0e7214c9)
(br 59
(k 8 18 0x17c3c43c8b5274d911a2063ac698c71bc33c8f10537c3cc678d743c162294499be1228787589d1ea066848470fc244439b219e27443a061460fc6f14c14624c1c43f14cff08d14a2e4434529224045184699211a4c8dd1522746b0a910f2c44c84993a0ce628468d324431c4794a091314eb0792e4274528b1172314699fe1aa5a8d21ea3144686293a3c42c44e9ba11a2645296a16a8286f8b110e3ac698f11c242c6b99a40835cff1b641c808b913260972394788f921634436d0d1e63ac33ce11d23ec1f43a86516a4985aa0e13a6a8668b111241c5c91a3247f06f20a0ea6a82e50718a3cc709261226d848a0208d384811d213a1f4809321ba234498b932497)
(br 61
(k 8 19 0x2ec8790b1a25294a1bc3f8ed11e31c33c87424264548811de738438be1f431c4388f0c537c40ced2e42a4529ca0bd2d46c8ed0c5424688769ca18a868b12443948186d8e620e3f83a89e1b65488718e7083786f90f3f4868dd0699ee3f85a91e0d51c23f8a541c384c70932161bca707f11e19c3e90121ccd0529a60f220c7988b2026684598e1722547f0cf14a2c4739761b62944c96a7f8098528a721e2d8509161da1fcbb06c96a31c7b8bb202394790891162e48689d20224cdf0b513a8184a8e61ba1cc4e93209921c3e8fd1be48832a126b81945a93a13a4888d18e2644386f1a623c1e4468b52a4264dd0c70a2244950f321640ca70b512a828798a71527d9ea079394254a912211a5d8448d72d443c6b0d9214c9)
(br 122
(k 7 19 0xa311625c4b8be3e45187c8e64341accf26429c4c8c61322e44a8c51bc374828ea0ea7d84e9011ba7083788f19e6a85189112e1fe4c90e0b9152868fd1e23746a9011ae1de27447a161fa7f85a92a1528292614e172498b50f127443a0e1ce3c46784b9a224c41c8b10b264798ed10b18a274e10f32042d505122468738738f213a7884190216c3787f8ca25442c8d2061d66c833a0a13a6e96212e3b43e90709e19e3784a91e3fcc9)
(br 131
(k 7 16 0x2345184497a11a348608de1d45488693a1122844e84e94e8085e8b12544343b4951425c8868c11462d48083e8831ce5090e07d3c41f67590e35c2ec638a94141f50f0851827f8609721725a9261261de4386f0872f43448d06f2541bcb925c33410e24c4b12a8688d13a3f42e5030873b4a50a308521c4b89d3143b4c9)
(k 9 20 0x1ae1ae29ce91f631c738a51021924b8379de1923c47d8c11de4a8378a50ae25cb90a718e3c4398974143a4768a711e6283cc879d23b4488c90c7384374749fa142354ef059394304768f92542a421ce9172828358911821bcc50bcf714a15c4a8ff0f721c3cc8790b212638e710d2023343f8dd29c29c468711e66b86b89d20a254990a11ae21e748bd1ba6f8438db30421c7f9091ba6283c90d0de818c92c41e63f8f72348685c9ce3ec768e124c35c5c90933c434338a72050511a33c8190921a404538809423e4870f120a3f4bd0b90e74348285c91a3742f43494e13a8486e98a5885086990e16a4989d42c2a421ccf14e31c7789521e21e4687f3543ec314ef17a11a6e92e20a3f43a4a71be31c424870ff3e48588d294530d5216414848872062648787b8799fe43c4e84096a102528408a511e2a4694341ce3fc8590a43c24c548fa274274b509d21e6aa021ca3c47690512e43c8d06f96a3fc5088194a2748783f88712e4148d0874342745a8cf14a409f610d2d4828b91c23fc24501105424768414e734c234970a13e4bd0dd142274738d30a14241fc6f15220a469032c429c4b992689fe24c858879d242423cf308b12e335050a53f4334498de1c23a4e70829f63247d10b2840eb285050e142c33d03212438768971262f48589d2e4334488c91f6374748fd31435c438e908d2e4679091923f8748950811224c8a921619a508729262f4708c943435c7f8669ee3cc738f11d23846e89d2c41d44186709743c868911f621a7287b8eb1ce5885c9321ee498ff07b90e23c24c7f12e79849992688ca18e14a39c63a161f6848859de1f63f4459721f631c778e93e439c2950b2127b8848fd35c1bc4790b17a6485e8b118212e688b91de1da74867992828428f7072a164146a8fa2744245097a0ea204b50bd1ca4145a9321c264a0210e2345a8c931489)))))))
(br 83
(br 100
(k 8 19 0x5186d1072a441c491be1ec5a871976152868990bb29410e1e50d1b22d4cf10317641c890e30cf1be3b47b8fd17634c7d122294628d725c1b26f8bb12e33c518a9112354838548a520e718ae206224718e51ee2a4404b51f228c8682a4718f219ccf1942b43c89114a2d4749091ea15a5886c97e394206569da17e7e84a9763147305888b096284870fd24c2783948740c294458ea0ca4f87a905224c10c107d2a43983b4448f91166087117a4046d0c125c488c502f1125d8828c12d4404b123c384628d121636433cfd1aa09521c679da1764f83845f9fa354db09f2160f6769c61a225ce50c53dc9d)
(br 88
(k 8 20 0x7f8f917a21e31c6291a2946b86b8eb1b23b4651011f2378e11aa1121e47c847982404e708b1fa19a7c90110f28c414d909b304dd07d0b61a2328ed19a3547e8a521a848aa3fc2d8758d2334708cf12223c848848fa08e7a8d71b207b2a4858cd2128686b8bd11e434434e70790b63e87f91a879e221633c8282a97a0873c47d1ae23c62852982364b50e107d1c27383f0e741439c8708724c1d4528d710e8583b5093141e46f89f2064c9a61c20df34d0919a2123f87c8ed20239c8505922c6c828c6943c6394212237c3dcd30891264290b18e20210e6996a21a27c699521b271867a062643f4c10c13e4bf)
(br 98
(k 7 16 0x384e14145a8d30f524c394591521ea1c2459d21b23a4910973b42a4294bb2848386a87098e35ca30d91163dc518a91a68687f8cf1ce608234911c21dc5089715a41c7a8a90a91324d84996a808698c114a14a878a120e14a4b89d0932d509)
(br 135
(k 7 14 0xf646a0e3ec3790d0d53e48283d8bf33c708608ad20a31c931091823e4808f31c23ec752fc848c70c73e42fcf114217e688c117635c3fc63a024c96a2b42b8c11421ea258799a20ad1d4638bb1bc1a2458c71ec1d43b8c742c4e8568c11423844599e5284c8a90821012a4858a514c5f8d10f25e85686e9fe0931e67f98e13a2145697e1d6284cf0f92a4738c10a91325e8848f51d68287c8a93549f)
(k 9 23 0x3ec528d11f2384718f717a33c7383a4fd13e2f4c115a0c73ecf30d1142264748498bd1da3f49f1822b47c828c671f22ec458c12fc719fe17e2346a8cf15a3dc7c8fb1c2294f50bd0bf2747985e96a23c718ff15a3e411a768d513221c5e9761fe2b45a85f97a63a021fe36c678a91f61f65e8ad0e140419c608fb12e638529011825a8f506090e33c4088d0fb2645e97e818568a51422a4608cf0a53a4344b50b54041cc224a512617625c8093221c5497a0d9304529ea8286088912a0932fc609a216a788a91f63e4708ad09331c1a47c8811525d86389d09d224318bb1e640c384669525e8808ad1762fc1c8449823e49f0d11f2384568bb2950709d15a18e508508e71ea52821cf513e294718ff0a541c27c5d9426087e899152274568cf1427d83d4769823ec489e214a33427c6394236c328d513a13a204d10d5404404ad2fc21c798569263b42a4cf0d54043a4db1ae5aa1217e1fa5e8a50d117e7488111226450840cbd41434474a121d25485a95a3e44245084f9a241cc70990991a46984f8ad3ec17c3489b25c8497612627c334bd1091263e4a53043044b8cd1f2206528a93d42fc848ff0551ae5a86b97a3d50142c2a9da384808d71ee3e43050521634c7f8608cd3745088595239c7986995a17a216798d7152424568f91b63648092e3ec17a3cc6885f0e6549030a928440c4c8ff3642062a4cf2166097e1a22644e8c11a62845687d8a1294c71071ee1e2799030bf3fc768c11ce2a4910751fe304318d91aa24c19c6b9021a22fcbd08721235ced093244424a52d50d)))))
(br 79
(br 98
(k 8 19 0x1064347d8a116243c434b91a6324e51022b4508851621ce8790d0bb14a214698419522b4c719e11a819f217676870870a1a608708c937435c7f86394a1822ece11ba3ccd90d91461821f2708b931c284a91923fd050c10e14147a89b1fe748768548bb3e421ce916228c26cc10f935c35c528911826c80fcdf12e3ec728f50a12a4768b91623e4c93f42a41da4389b2c47f8bd20e2746e8378dd2ec0f4768911462ec608a91ba40c4e90f29421c5289917a1c2509031ea4b817ce310a2448689d32509)
(br 86
(k 8 24 0xbd1ba3b4818c11a23246c9012147d8bf3c44e8d118237c6c8cd2061ba8090f1093245c92e1f64a8788e11dc424879ca21237c608a31ca3b46c90329421443c8b0571e23ad0912a2a4728b92027c8728f111a26cd71090e140c2844b8df21e324790a5146214d307510a5487d8d31c2608708b93950d10d1461527c89713a404d50e11361b42649707590a22c4b8c142422c868df28c7d83048b0b128c3047890a318518c12340dc3c8d1136214a91ca828374ff17a40c718719f21be5286a9053942e4699d60ea8083f9093ccc703c9090f131c828b90a93e46481a0e14245490d1da3eca304e81a2a4858a340507)
(br 100
(k 7 18 0x6990f1ba33c838a10ce22c4b8eb08b2e44248290d39441cfd0bd2943c4589be0a141415c78a162167389b2a422c728971522348587593a5f84a8d52163f44c883936424728d31522947d8e12ec3f44046790912a828ed14239cc1)
(br 80
(k 7 17 0x43c608a51ce31c6e8528e72ec36c679ae1ae294638e137c7185d9d61b62945fa0e17631cf310f20a0a6428879162ec6387e92a1fa2547f1b635cb110d21e31cff0c711a3f4528953ec43c1f50d0fe2a47190110141c3e4379fa18e6b863a0a0673e4589e25c81550910914c7488b1f22543847c98e1fc0cc4b97618e41c4690f0fe5488590721a358638a9414414c10e935cbd)
(k 9 20 0x42c39c8586d95221a70876885a0a5289504aa0a4d98221a7c8f31fe1fe21e31cf90ff3c45487fa0a26c40c668a918e34cd704a87d3e4748c13ac31c748f91ca2a4e10868fa42c4188918e20a294868ca05d224ff13a18247a125e87e873a1a4243c8f910943c2f4ff03d10610626d0f0e71bc80a160ca3d47c8ff1120fa3d44d88f1068588692a7887e9013741a68486b9463fc528f50851463c8849d62123b4c106f12639c448d12a463a0a5887d8ff1da1aa4b83c8d11622a4878cd1ca274f109710e3d4d30ff21e23424cb11da264718950b13e42644a9aa2a4609ce21623c878950c720e669ba0ed124838cf1ba25c7d88b21e3cca52ec1b24885508b2ec2ecf110740c2642d98e42c22c638891b211a5d90319c22c48a1e1ce25485875304404758d92063c43190920e1032122f8e24e8609010cf4242650d1d2206378ed20e10d17cb10a51623e87497a428608d10e23bc8787999a294264488bd182848ed1d64b878840932384838c10ff424758fb10b14a31c708e7344769461ce3ec39cef21e2f46789709d1748684d94a5497e1ae1d2738914041e50d3b439c5110d1ea678329fa1da4083287911a33cd50791828282194a0ea4047884ba0a2ec6f0829da22c3a8d12c43fc3050531c1d41ea3699e31c9b0bf1ce2944689b2163f43f4b10534146390e1520713c50d18e28cbd0df0ce22c4388797a25c638bb20a7c83c88b08b3bc4e87892e1fa388bb08b26c639e621e2ec638ed0bb1ca42c739f21de608d708d10680905264b9)))))
(br 75
(br 98
(k 7 19 0x3e49910e1aa11a7c9f636c4085d9261c25285d8f941c7787d9ba1262646a8e14042344c85da027287c9013246785c8e12f42023dca33f42f4528f52023647b89113221c28cb90e317233cc90a3192548679821926da1215a10e528a31022f4324b91ea2d4ed0a50c92b4518a90c94045a8d91f20ee6085a8c92e50d)
(br 100
(k 6 15 0x3a8a34344e8a114a30434cf90f33f44350102d15a2842b4751ea2645e9520d127426d0d2e43b4b50ad0a937c608d31ae1e25e82f4d72d45ca0a16a1728589b21e5d84584391a2a47e88f1322f4bf)
(k 9 25 0x6e8c11b239c7998237c718d91b635c2550b18e3ac3ed070cf40c739c217a39c568a117236cef1ee1ee1ba344508cf1325d8bd0cf2166090339426433c28cbb13a7d82e50f2f426cf70bf2942645290b2d443ceb0a540ce90fb15a1b22ed0b0c71f65c85d8a33dc31c6c8b916a838bd1827685e86c97e2165a85fa0626c42ca308b2a42b5070bd1da5c9e216a26c518ad1527a8878c717e2847789b0bf41c3b4638b92942e4a93e42946c8d10a32e42fc9d0873046e8f113617e2f4a90b9284fd0ad14a28c0a6548a115a6084d8e91e25e8d9093099182528a31d22a4bf0bd1da3ec384a51a21f6569760d93ec518ed0d9294508992e43cc678b90993d41f47b0d12b4b541431c688438931522044c8829ce3445296a1b2708f907694a2d45484995a35cc105a8d22944984a9f2216748499460ee568a92fc3841326794a2447985d1020de3d84c9ce10b3ec5a92604a1fc258c12167697614218e7087593242c5a8e70a13e4828810639c26c831c933b43844088726cb90a917e39c4d8d115a1422a4a30a9244384858a91e4174359722164c97a868568a91c23b46a8549322747985087095a3b44997e15224cc70cf20a132204d50933cc22c818e53b4b510b20e3bc5682e8ed1025a8608fe10e469768085689310e2444c89d14a42c2b46794610e33c5290d0cf132508ad1266088789b0cf2944c8d709d14a7b90715a5d824ced0d5264548779c215a6787690e1e6274638fd2165297e1e62644490318e2742fc6f8c73b43b43b9031166784e9ce5c85683ec8933c15d030f60f22ec528d124c2643907b22c6383b4a11263a8379c21ae26c5688942c0ea568e10e926c4589915231c5c9ce09a204bf04d19e2fc688932163549d2f42fc2a49d21e28c2fcc736d09)))
(br 71
(br 132
(k 7 18 0x6b9320fc3f9ce37c639723bc7f8f72061423dc338a50a126c4048918e5e83d5011c629454a1e3641dc518a510e1da418c719e10e3b5010fb41428cd73042a44289d0ee2e45088718e18e5297e1ae274829761aa1425e89b08114243c818448525285d0470ba4c87704c8ee174608d739c1742690b0ee4144c95210e33c318f32442ec868bd1ec35c6098e5a87285c8c1434548db176414c9)
(k 9 24 0x678e11ca3a42d44e8a11ba2942fcdb3ec42ce7192216304648d910e36c688c53dc39c3950b1aa314678db3bc2d442cb91822846e8b10b93a46490318a76818e858fb19c2fd030bf43c649e616a324608d90ed384778db18a7f82eca114619a588c11722d4768dd3c41e6588fb19230442c649463b47f8c513226c3047f8e92d41d4b93d41ce5e8c91822a42f4ef1ea2642ec608ef1c25085e97e17e5884a9f67c85c97e518c51422ec3a4b51ae3c46c8509de18a4d8db0b917e314a510b21e2fca90bd14a6082548d1ee3bc3c87996a3c4508e720643c608c52c428c7485197e33c6c8bb3ec384518a918a2c45c9ea0d62e4628c1324182649ba7e85f85c9363142f4bb1261362345f8409723b4b10799e23e44684597e548878bf374274fb0bf0fd26ce70c121e33c5c8879621728588595239c1a25c97a314a30bb1822f42fc8709b314589420d51acc940426c22446946146778bb0b914a4985da0217e2d43c8c1176508668eb0c54044048d19e294a90b91de2fc99050976718548b51de3cc4d86d972314f50789461e4508d11ee1423790316a19e0f633c7926c2ec4295226439cc10e125431c5494a1321f4689031525f962152304878991f61525d9ba1523147d89916a404768d318264a0a1ae2fc5d8850344a32f4214bb2843fc739321762f4950708c21d4768c72942fc40c708bd1ba678508bf42c2ecf31fe4e84d8c71ae24c31c991ce41422ca510f1765f85292a18231ca12e433c7c8d514a31c4c8bf1053243d85f97a5483a4d50e91943d4a520a152414d10a50ca5e84c8e717a294bf1921ecb50bb0b53c43cceb09d26c324428b91522ec3d8fe20a3b45287b1e68185490b31c10a3f90538431c788c921e3e4818813f442c7c8a11da31c6d87b21e6c81587598e2d47c9321762d443982588284a9172324728b51b21422d4c13150d))
(br 81
(br 95
(k 8 17 0x3184a8a51da3e4ff06338434885a0e14a3b47c9021c24684e8f721615cbd07d9fe6485e8a520a18c304751921ba4c8638d53ec7085e89d1de568a10bd0ea3045297217a29464a1a7383acfb1ce4344690714a1327c86a8a53fc264c90ad2f46f1071f62ec7190f1ee1fa3a4bd07d42c828e118214a434609ce0911946e8f71426a8424911827f87b89917a4343b992498b618c858ad1ea3445e8689263fc46849912112648ed08b2641da7386727419c4589d1825a84e875294cf)
(k 9 23 0x1762a43ad01374588c10c917a5685d9c217a354548c13a45c8878df1f2668950e92941ba8096a0c1374648ad0ff2d5090bb20242c214b9206324848809520388de22d012125e9ca1ca3846c8e905090e7c90919e2b46698a0e74043c4b112a17a6e86e87d2b4394fb1ae1d62547b8d72ec38cc508717a4246296a17a0fe788fb1c25c9da1821827c8a90f92b4848db0c142c3b46789914a5a821d0110f14a848ef1be5c8569927a8274c50be1f23bcbd1ae1623f86790b21c42ce70b10a53a4ff1ea0e738c6a8cf1fe3c46e8eb14a5a82f86f0fe5d8588bd20e3ec7a8e1192294b93f4931e243c6e8d509e38c6d86b9fe42c35c7fa0e0ce2c4ef0c51627b88086e962204468c533c2c42b97221e738878589092e424cbb11a3247f0b11021ba424930b12e46d8589923fc770dd15a3142390b19e1ba7e8e90ad13c5c8e72943142047c9621925c862a1236c3143687d19e3dca511a18a768569ba4384383f8ff1b6324d715242c1fce70ff2c43146da1e15a2546290f33c374438f53dcc1414314648648be19c378568fe3b420e2148299e10a3f8a518a1e2378c92c415a42ccf1fe264528db1be438ef1ce21241c6e87f8d72c43fc569aa2942c505109116314850b1324b50790b11ae4289d192204338950f524c488df0fe0e22b4528c921cbb0c514a2d46a8d321e19c838ff162136294339ce3dc204870f11367781e4872b4bd0a509e2123f8c912614a3bc6f0c52c4414324a11b635c6990e60a1a16215a7c8ed1094141bce10fb17c7786e8fb1424c85d8ad0ea7f83eca5162414d506f1fe3e47790524c3842f8ff1ea1825691a0a52e45d8b137c15a458a50e61d44d84c90614a4a83fce12350f0b906b4247f88d2f4c7))
(br 77
(k 9 22 0x852143e8dd3d44687a93a1ce668ad14a1ce5a8bd18a09e2f4378cf1de3d4e50e542c3d46b8e90fa7f84387f8e1294748f90ff19e6482c91a142589fa0fa2843f8e71d235ced0ef1ea3a45286890307342cb10e10a919a6098a3541744a8ed18a284719070870ee568609a21ce1f46787f3743d4689de5d81fccd0e6142334e510a2a47897a0ce3ac608a52d505107216324414e710e152628d71fe13a38c878ff2843147288719a5c8589031922f439ce50ff41440c5e8df0ee768769ae5a83b8e719e56a021762d44e8e507f1da2d46689d2e4274c903f0d26286d8811da6e85c94210e3bc6f8cf2941bc6a8c52b4548439820a116a5886297613a648e30c5304529fa0ed39c628cf16a5e8508f517a3a46e85d95a0c2628568a53042f4851b60ef1dca90c12d5054241822a479a1e3ac788569052f4698ff0a90de20cc5101374404848bd39c1fc4888b1091dc5486e8f133c18cc12c43f45686087a244589921822b434cc910e0c11fa34c8709e588bd27418421e6099e1823794218a284768db1ce3544e9ca1ae1021aa414379ee1ee2b87e9166781f9ce1ca2f8950e71324284a8d710a3f86e88290634c7390e16214c6f88b41c41c568c113a2c4528c91dcbb0eb1823c4838911ca34c6683c8bb21236c4e8ed39c818458ed3bc1b439c8521c41c4a9525ca1a10e0c6284bd12642c828709fe30442c9d0c13b46a88589339c1325c9b60d5224768e30d22e44c90b1b63d4b50b914220a7c9091a23646094a1161b65c9091aa1f2284688dd21a43c7f93242c818849a63644e85e982568858bd0374246089d0d3294a931c2743bcd31623c4224fd0bd31c364f70499ee34c639421fe7585c8639a22650f0b130436cdf0f507d254748749ee31c1f50703190a869761320fe3489517a3b4818c12d42c4638648812ec688b50c73044e94a1ee3ac788fd1d238436cbd20240c294810d32c44c8c910d09d19cf32a4bf)
(br 93
(br 73
(k 8 22 0x7a8671ae3b4284799073f4df21e3cc7d8a50fb2e48690719e8287a9071e619c4709e21e2b46b87093a2c45a8ee0be2163f4d73fc354828ed1fe41c428b51923f835ca52162e45887695a1ea3f8de2160ee6a8ed1fe3cc678eb3dc1ba3c4699622747d8991920d533cb51be4384c8a10b11da1ccb507729442c7293a5f85285c92a14a3b4b51621aa1aa3688d13a549ce14a43c2b47307b2047a8eb10d41c7b8e516a17e2947a8b52742c4f13bc39c708ad1022344c8529da1ba5e8c9314116828d52163b422cbf08d3dc7f8e50a113221c9d0ff2f4c7)
(k 9 18 0x4695a18e304991f6314748748491325284c9a219e8484a8c10c1294688ad18e3c4354792440d67d88d1a23146793a17a2c4648d911a29431c408bd264668952d42b4508a90ef089162429070b1254509821c23fc798e31721725088719c285090951425a8c91fc0d32547a9522e4254588cd20a424b51da3dc1624a91a1d22e4648a917a3148794a1da72833c811c63a4868ef11a3241e4b118a5085e8f70f221c798e510b33c3b48494a2a4ad0ad0fe17c792123bc2f8529ee39c3ea0a3248688490e2fc1e48199e31c9907888d1dc868c90e718a42c5690e4e8f606310e5888489d2f47084a8e11225483ac7095a2e44e84910b1725490f19a4685e96a0f61fc3788d0c13b44094221a21c5888915a344858e520a0c11bc3f8c73b43547390f2fc2b47390b19a7087597a4c82f8491f221a5090307d8f25c85a8992747e99e1721ea438438a211a198ad08d1cc2344a8ad3ac13c7918a2d487822505284a520c234408869321a45284c8cf1422d47c867962318678810cf3e4348b11c21f8678b10c520a568679422946f06f19e5e8468bf1ba33c8288294a20a2947c97a3d84245295a2d47089d1627681fc679322947b8bd3cc26441cb11ae19e4e8f712a2f46e87b96a1aa33ca51e64148709d14213a468224a118241ca510d2c4294870e11522c4d51d27385c8428a511a508f520a18e4a8e10c721a4e8fb3fc2fc294fd1c2314548b53248b))
(br 95
(k 9 19 0xc72644e83989d14a748819021024883992a2f46485c9c216a1724e8671b23a4d109109519c1ccc11fa7c84e8d11be1725aa021a22a45e84ea1a1325a84c9ba3d42d45497212237d010992023fc890d916a2a48d0329092743a8891822e45890d29427417d09172304ad10f15a7c8768b513a2a46a8b91a23f49520c274274d309d09d4246c98e1a62d47086f9b23f41b8e521414a6f8cd21e2d4638860432145a8d31822787e9091ee2f4668e521e31c910450b52947a8ed1f637c4a83e4c12b4388fd0fd274648e11cc930d112a4342547790d1f6324838b52e41c24a8848d92e42d44e9a21fe254932c42e4a90ed1522d46a8931fe33d011070ed1ec438891d633c34d0d0851aa4e83dc5f3c424cc70f73241ace71825083e505172384608d91921dc21d0321e18e848449f601a8395a12a16a4c8a91ce24cdd08713a234868b51aa33c498ff3d48b063972254708668f11823844695a3442247089313215a848b92c424c488b919e3e47da0211a244e9244788991da2e44e87b8bd1c631d091820ed3ec609d218e588588ed13a3a50d0b90522447c90940439c438c7182688678c142ca11012d42f41d65ea021027a90d16233c3f43890b1eca90ad1423ac205070ce0962844693a10b20e508990ce4384e9ee13a5a9b23247f)
(k 8 23 0x3ac4c8b51fe39c6d8f71ca424608749723845e8911f21621065c8bd2746c83cc9916250862909132528418c118a3c4ad0bd40436c3b4d31e243c5e8468cd2125684a9ce35c608219f64146e83a90115a3448288d2d436cf520e17a384344b110e4146a9420e10b25c8bd15a304375010b1354264264873449d0a117a3e44a8f51622b4910ed0291a6234f91b6414a522c548668b907ca1e568e500695a6a8829ba172768589823f42b482882962284548fd13a5e85489d15a1fa5098a2163045e8a921e3f4338df294284588ad13229433cf50739da338bd2d4284648a503794a2e44298a3dc275071072f43e45e8ff20a39c879c610b324424708ee1ec6a8bd2a43b4738d517a18a3d85c8c114a8596a192192878768732d42d4c118a1aa324a90d90fe6995a868738b520a1125e88d1822e42f4f909d3b43bc3f87790e39c8788d17a2024e9621623e437cc117a424a531c93))))))))))))))

set_option maxHeartbeats 0 in
theorem closed102 : ClosedState 102 238 (Nat.shiftLeft 1 102, Nat.shiftLeft 1 135) :=
(br 100
(br 86
(k 8 23 0xd9156228cf05218431cc30eb3bc33d0b0e31d6364818fa0e24347c8a71265a8539a60f90fa4589d18624c798aa0fa30c5a8f33f42d46190d3842d4b30ef14e25c4f88b16a1bc618458678ee39c4f8811f4434e115631c3e440457926478338c72cc9b0a712e22c5a84d98e18e6189d26409726c60899434828e117e1d25388198e30c4344c93e28cdf09310537c37c6d1c61643f45790230ca10a7051a1a3d4d920223c40ccf3ec18629c8b0e619e3d85395628c33c810b31b231c8090326c4e89f0c713e5781ed0d2844044e90a14e17cb142424c204cf20a10a708869621624784d9322ac7896e0f62045089d0578f64d84d8ee22c3ac458d31464b8408a124c22cd702f0b609e779661422043091e12a3d4828a7304a9)
(br 92
(k 7 17 0x1260b624caf18e37c1cca31fa1d228c6f9160ae35c6b0d71ce3bc6f8f912a11c7e8f616626c578df1fa2ac518ce17a31c5987b2dcdb0da22c728d718e2545b8bd05b92a3b4b30c73f42bc599de05a5a91e1ea434558991be39c1f44e8e52bc508bd27c20a5a8fd0794247c8d313a2123e48298e2ac2acbb29c3946a8ef20e3f45b90d1be5f82f4b71da1663bcf30b7274274c714e2d4394a30e337c97)
(br 80
(k 8 21 0x5192677986538bd1ba1461dd090a71cc808518f6186528808bd1864b8698a31862a46e8f322c254549091de294808db0692f48f06397a4d86a8df14a30c5e93e14630c8689b09320230c9713e6086384d98228c838c32fc424518a718e23c4989f0a318e6a851a0e5884a8ed0f31fa28c7712e31c619761823845f90b18e35c7d9050e528c23c4f9aa558638d30ce116819070a34244289709f14e609660c129c6f8ff0b30b6838bf1031ca638818ab3dc41cd70e5294af)
(br 89
(k 7 16 0x2165a9d2748c32343e8478852545e86191211a4090508d0db2947688916a15e53a0e07b11e8395211e5886188d24441c3d4950912147f8b108512641c8d17a5b8214f720a2f44986b95e2fc838a73042d44a8749da41442c469ea21680852a123748685a93618e5b8ab3cc3cc5b87a96a29c23c579d20c73cc788eb1bc1bc9f0a93fca3)
(br 83
(k 7 18 0x7e86c9f2424828d61ec4e8991aa1364a87c9822450d0a320e1266088b0de17e2bc7b2245d8578bd42c1c46f9b612a1821ec858db2a45e8cf3d42543e8549ce41c234f517a4f86a8571f62444e8bf1c223c828ef08d31cc30df18220a434bd16a2343549d10341cb70c719e36c5b8d31ae1d2718c109141cab0d71c61647c8828d72243e50d10d3d43a8c31072acb1)
(k 9 25 0x156244652dc22c518931c4808e710d1ba2ec1ecb71ea354708e71da27c558fa15617a2a45a9071fa3547a8ee7c85b83e49716e28c529ba27c2f45b8af42c5d9fe0af1563e9d20fa1ae5589f17628c499c65b8bb1863547b9031b60cf28c619fe4045a8708994343745b90d39c2dd0b0b741c7786a8df16a30c839c616e7d85189917a4347d9ea15e7685d9f217a1e63b4af1aa2d4274f911a2442bc6794621a529d24496e31c6988b18642471879a1a2a4808798c73846a89f1b610a6e83b8c33ec7a827cbd1562dc5a8bb1c231d0b0849522dc5e9ce09f3d4618fb1ae7c85b88b3bc2745e8b51162a440cab3b4950db0f319e3dcdd1a637c6a8eb1c21ba3e4518db0c230c758fb182384839ce3c42ec5a8fd1c234c7b8ab0bb2f4678d51fe1a67283e90711a7c8c31be748254bb3b433d0516215224c5b8b51622bcd7034976264408f913e13a588b519e3dc3aca90b71762bc7492616a2ec9517a778618b50b139c608ff1052a45d87a97a7191e17a3e47e8a917630c55839cb71523f4558db212264818d51c23e4c70798e733d0d0d54044346d8d51a63b48195e16e6f82bd0d16e2d47e9011d62ac6985aa1640c6a8e118617a738738973e46f9d20e731c4f8b11763cc264df15236c39cf915e6e8434bb2161825e8f31ce34c6f8db0bd18239caf15221a7c8549fa1765a83e9621e2305091867785485197a2945d8ab13e31ce326c254808ed0ed3f412a499321de868528af2026f83190b1c23bcdd08f0ca4044a9521462ac858a91de3885e8a91263bc2550d0651124e96e0b23ec4c88f30cbf))))))
(br 88
(br 92
(k 9 20 0xf91462cc458e61fc438d71fe2cc5187b0af22c510f10b3374198cb1ae2ec29c6e9d614810e7f9f63dc1ee488af39c828b307521a414dd10a35c5b07d1da27c1f47f0e213e7790b0ef26c6508715e29c3f9a609314e698f10869e24d8869073743c4fb0f11668287d89d1363f5010f1314791051fa2bc638cf0fe0ae628f50339161fd0d0bd27c27c7a91e08f315010fd21ca10f914e1324d8e31960a23fcb72021e63e84782896e6884d87f1f24045b9f60be29c4fa16418458670ad24c678cb0812cc5d831c930ce5183996e26c09c4095e20a2046b90e1ca3d4768bd0a72847d8508da3c47f4240a141cfd15e1d4328478a71fa428871ae3dc21d0b0d119e23c57a0a3943ec7b8fe15e214339052164c83687f3143947b8f326cab0f91fa1fc414d12123c46e8c503d3d426ced0b71be3588495619e2ec6890b1da31c73a0618a80831cf319649835ccb1fa6c86f9de4687b8ad0eb434798ed14622c6a8868a31322b50b0e337c39c5587b1da1da2b89f41c4346896e1ca2dc7c89f31497)
(br 86
(k 8 19 0x1f2759ce718d13f4678f71aa20c7f8fb0a71fe32d0312e14e14a628ff12614e65a0a17628c4584f99629c7ba0e1e63846287e93613e508ff1e23547a8598a74147da121be1e26289b2121a22ecfd1c28083f8ab1463f44c87a9031764d8e71ee1324b86993e1fa40c7b8d929c0e45290e20a264539fe8687790119e2ec868a730c3f430cef1be40c424619f639c34c738fb3dc32c5d9091f620cff2dc21c1f9030ef1fc14a508c30bb26c2f99e0f9204df0a10be37c6d89b27c25c5d9ae0a332c508d917625cff0fb18640c698d52125ba160a12945b8831ce1426184b94e27cc7)
(br 98
(k 7 17 0x22c7886986094e848829c636c80854853982558c30af21230ccb10914e30c31ccb1161f2779321821ae478c71de1fc304af0a116a4f926434a71fa27c808ef0f123c658df07d10e7187d98e11a344618df29430c9709711a4894621a23c408c318e5b8758529461e46f89911214a6783695614e32c529820561e4970fd1264081d96e0ae849360933c4428f515634c27cdd0dd32cb3)
(br 89
(k 7 14 0x10b16e3f453a0a36c2dc931967f81b4933dc28ccf1be6e83c91212e33c8329c5b87099e21c1949f1be3ac204398d11366d8dd34c35c3cd051d637c4b8831961fe37cdd0eb1fa699422122127a8dd10932c4250707aa1250884a02788c73dc4b89f11e29c6e9050ee21c29cd719e31c36d072ac2dc11a5b9be29437cc710e33cc3)
(br 80
(k 7 18 0x3bc27cd918c5a8e141c26449a0a20e478ed1073d42ac3d9a221a78833a1213220e848890b2364638639767e885839a0e07120c69a1a4148490a03f95e868c71ae1ae6c8678c71ae2bd0b07e9a6689e61e6354354b509f3f447a022026185788709a29c688dd0eb41c6387f8b514e6b82bcb5404a30a713213e848d91031b2424711de2168086d986374529be0b51ec3386515627c3686b8af29427cd508b41c3acc70ab29ccb)
(br 77
(k 7 14 0x5ba0a4046e8d11563c47a8fd05f1d627c368c114a1b66f9961ee28c7e8b711239c3dc9943424c39c8916e3bc8189f2ec2bc7386e9963f4264f71de21a5183dcab2023bc7d8cf1126f88696e14632ca50f719e39c9d42c14a4487d19e28c608cb10115638853a1a8482f4e70bd33c548529de37cc3)
(k 9 21 0x4988141424d0918613a578a90c7102518409561de4f88696e2942650542cd11aa1091263b46d8c71aa3c47d35c41424c5788712e689f20f51a62dc8686510d1f4778dd0f333cd71c640477028d0d186404499090d71c24047396e2ec7d21625c2dcd113e7f8688a310b0e28386e9073fc3cc2bd071ec25c7b8e710b434e30689e64284b9aa1463cc990dd21a41c808fb1de354738f52dc6085b9071f23c45a8f31ea7690610b27c498778bb16e2bc3b4829ae15e39c6b06b2d424c738b51762bc830af3ec39cc73443d45d87f95e4048285b92641c3bcc337425c578bb1860dd2bcf338c8905b9f620a7b8e71fa4044045ba0e3c4344829ea16a20c30c8296e36c30ce71e214630ccf0e725c4f9de206384808ab1e27984f8e715e37c618f719e3cce30f5202344618e53e48f0391051dc3387f0be2ec2d48f08f06939c8598e27c3447508f2162d46514a0e21947f8da0931c468a121ce3d47f90d2dc2d47f8df20e2ec2ec719ce07f3d46993e1563a83690d2dc7d07d0ee2444f88b35439c1dc739fe0f65b88f0791e222c5793e11e5286c98e30c8332c43432cff21ce33fc738960b22b86310b1ec49834cd136c2087d1821961ee20685932384828870cb39c39cc11266e88688712640c7d8c11c40d63044b8a54346c86ca126787c90b1aa37c39cc1196364f50f51321ae8688f1aa1da608e118e18234486a12448868e71123441f4869a621632cdd0d11f23743f8d93d49f07399636c6790d09941c6b8f709921a859090839be39cd11ca1a263956206212344ff1823642345a91e16a6a90d2dc1ce0e85190e1ac428d32123bc7687f96e25c638a530ca7)))))))
(br 94
(br 92
(k 8 18 0x788a31b642c25c42c9d1fa1e4cb0cb34c28d0909f18e224309262021e4698cb12625c8290b24424c6590210e32cd111a5b8e921628c6f8711c611a1a47189f1f6688859f22162dc910869a24c8468bf2047310907632c7e8ef18e36c808a70c728ca10910ca1be5f8891031964f8439c617e728469b609721c53a1611a798638af196254f922c12c8088b11a20c424a1196598848e721a1e67b9030d92142bc5192a21c40c7d89521a184b70e31d6424468bf31c42c8686f25c2645b94e4d8768d510e2dc6b9050871e67c8930bf29c25c539a21a2718db05b8ce4245789726cab)
(br 84
(k 7 15 0x284fd3bc3ec9b17e142848a311e2127a85b8bf15626c22ca309b394e90a121237c838fd1222acd70839c226c6194e1e61c2868f71f6414728fd212608758db1c626c558f31f61e6829071fa6c87489b1ae1ea558fb3e44344e84d09d1426188b0ea31c6d84d8c313a31c930db1f4274b713e658378870b535c478ab0d72bc6387e8cb2fc41c638c11461fcb707f12631c578a33fd01)
(br 80
(k 8 21 0x9f11625c36c4b9823a43046710116a848730d712236cdf0930e625c25c608f5244e50e717e212678f720e344f10931f6404eb1051073dc41c4b9e23d422d010f337c224e51563a437d091fc2cc7a90912e39c438ab1d230cfd0c11d63f46f8609661be618973bc32c839091820ce488598c33f430c6892e869d62fc738e90eb434398d31ea4146f84912e1fc26c498cb3dc4144d9ca30c8493a12e39c388fd1d2136798379961fc4786593e5d8658e51823a436cf70b33f45d8c329c20e618829964247d8ab31c274438570fe1aa6f8bf1ca13a38d0704539c24ca706d0ff3ac6089d1dc134970e3186638758df2cca3)
(br 68
(k 8 21 0x7e89720a3645f8b308b3e4848832061f248885a0221639c8190117e2cc731260b742c488f520216e1ee459663bcd30e11d242c599c611661885815a0638c678b318e30c69885a124d8434345051d24b8698ff10624c7b8f520a1b86d1ca1268486891a122738fd30434c6b8f91ca18e7a90116638c384e905b9165a9760be1ca2ed0909d4044688310124c6384245f39c488639b21266084e9c26d8708c10bb12e748e31de3e4799090e92946884d92224c2945392a3943bc7489b14e57852a021223cc808bb15e4e84b8a72fcfb)
(br 76
(k 7 16 0x17e0f2868e91c61863e43c4bf1ea3a4950951f440c758f11c631c528368712fc9b0bb0952fc8f0f13bc10b3a45f9e230ca72ec7688111e274828e30da25c7f8b714e0f28384d873126529a21362542546b8a7164688868d20e71dc7d3043dc274a71ae31c29cbf16e27c698798eb2d4cb)
(br 72
(k 8 16 0x26c26cf504114c3e47889b1dc26c351963fc134bf0c320c32c8f08f21a2fc36cb30ee39c7a8609ae2c8eb2ac32ce30833fc3b90b0bf23c7d9051ea3bc6b8658ef1ae09271936388598bf0ed32c758db2162026b8788ee166608619f617e838618a319637c6087138c1cc599ea4a8598cb0b328c388e310727c41c718f216e32c598971564a8599ea1032cc6591e0c13d4e70b32ec2dcd71f63e8828b312e24c7e839c6312e5181050b2dc618db1fe21a3e8298973041f2518bb41cd1)
(br 64
(k 7 14 0x3cc2dc7d0a31c434c738d10fa42cd7274528a31da3bc3e8831dc7f8518af16a2ac8f0c116e234056518d742cb30b31e61466a8b51f639c558558a316e858599760c63c4cb2541ce4044e8ed3a43bcb30e74248290b0e940c344819b24d8af116424698561e47b85b93a1d47d8e11ca1e64997e1f63acc7)
(k 9 21 0x38c2cc518e73ac618819b609d38c519030e64684905f21c1dc5990a0b21dca51168582888d17e274529d61de3a4658fa1e2294758d31c63e49534408d10a2547c8a21463e897116859e610e1a226c53a160b27482c8927d88184a8d117e36cb310624c354859c63e442cf30739a27484a87d0b726c5d8719b620a799b20bf14e37d0b1f2364eb0951260ee528af14e2fc2dc9b1091d24e8f53ec611030bb3442dc6f8fd1d22fc848f91b225c80a1614a6d8538b30e628c3a4bb3c43a47982fa161a242cf91b61a2758c70a31e67891612e2cc578db13a23c539c208f3a45f8618b7116404951a27d8d2116404718458731a41cce10bf18c6a90709d20c4986185d8933a4309011e23e42ec831011fa399f61266584d85a9162bc8383f4852ac1fe5792a2024145f88319e4349d09d1de3f45a9051ca529e614618c4e8731f6294809070a31ca0be458af3cc348c30e9384294469f28585784e90611e518a70fa1463cc838c325421c4aa166c84788d0af2d45d905216394458b708f1a22fc4193a16e3a47094e818e21da37c748748c33ec3ece307342c30c759a216e2164e8eb14a2cc4b08512a3d42e86f96e3a44f88f22c434688f91267987588b16a11624c6194e294710f30b317e29c71a061f27d86d0e32d43cceb09514e8588190b2dc30c7d91e31cab06393e3ec618d10ab0eb254479e6156719963c84a8ab16e39c184a70f23ec2cc4189325c828af0951c41644f8a70fb1e429c691f23bc5b8d32122cc850831f63444a8cb1c61e2598fa11e29c658d70fd25429ceb29406e428970da156308eb0611e616e5d8fa092424a526c1bc2b8771d624c104749161263e4848c214e23c690931d6388871064e825c450d32544685913a1a45389328cc1))))))))
(br 82
(br 90
(k 8 19 0x738a10d132c344a31b22247b9a21b47c84e0673ac4d8cb1dc41ce30e70ee3ac931860d11f2278593cc106859050e94347c8ab0ff30c24ceb1051f2798e3196458718c31fa3a46f8fb1e635cef0778f320e32c8b1b25d83788590e37c374cf0f319e808cb0f91ec498809561d6618858593fcb310d1ce364718278ff42c3646e8a141c2ec771261ae579b609122c718c31f64046b88095e63811e248371b47788490a1842a8790de101184af1e23f41d4798fe3fc5d8eb40c34c7985b8a342c34cbb0a136c39d0d0a130c2ed031be20642caf0c331c9f)
(br 84
(k 7 16 0x698cb1e63ec7b9070932cc32d0b16e16e2162dc6295635c6e89f1fa818458c501a1547f8df09716e4e8f73642ac679ce12e234758ab07513e8498e16632c5587b1c636c1ed0b0cb1ca3b4808b31b62c8769a63e41546b98e424af0cb0fe2bc638b720e16e4f8752021ce519862160b42c8ed13a2164f87c98a1964d8438a342424d010933cc728f7304274608af21227c868cb0af1062ac4f9ee1de638b320226cbf)
(br 96
(k 8 23 0x870ee24c1248d0931a42fcf10ca12629c76942628a71aa3845f8d71de3b4838fb1e4828f909f1ca4d8809c614e0ac388458ed3f438ce10f923438c7c936176778b720c14e748f910a2ac3a4a10c513e499a609b314688628f11fa6b8e30771c65f8ef264164628fd1ae1ae348ef202478558931ce3e44f8d732c1da4046d1de3143a8df10109327c2043709f10c29c751846589d0f31de5da121262fc738d719626ca307d89320c3c85b1f24047188594640c6295e0ea2bc7389d16e33cc3)
(br 80
(k 7 16 0xaf3ec558931ae6388595a08b32c848eb4348084989f1ae4045698a202314f10338d531c7590715a6c8f3081a0e35c41cc71be2127f8848d11fe36c3450d2b43cc8599659822d0b21a29c729011be3dc849d215a33c35cff1d232c738c71e61322b479a063acbb0d30c7424434f718a29c3cd072fc424858d912a2bc638bb0d540c2b50110327cc3)
(k 9 23 0x598e70b321435c5689b1de29c5f8b324c8481f249899212628b71666986f9562bc34cbb0c730c10524d010b33bc698eb10a0934050d1e230c7c8af1ca6d8699961ae24c6385b1ce1dc428d51fa32c778af38c32c798659a61e6434659661665386c9d6196568db04e9962b4778b31d636c6c89f202618618cb31c32c6d95e7b8718d31091466288503d90a618af0c51c66585788512232cab0c30ab3cc659661662148687706c9e6628c715a7588488518634c578cb1663acbb41c314498a310138c364cb10d2b432cb70cb22c39c6c8f71c632cc30bf1a23bc62845986254729d609713e619b61ee1d6618df21238c38ccb1ca22ca70d31c6578204db1963acb30db1263cc6c88515e32cbb3fc3143b8851b2424658569be3dc558e50ad1ae394808e32bc31457a0a1b21ca4c98e1b213a1fcc51fe2b47e8628c7126578d31c65187288108134c204eb0771ca308911b20ee204ef08126439c6d09d31cbb3ec3c4234ab1ce36c838659012b420a6c87493a15c8086c8fe2248696e16e2cca70e916e0f2558991f22244987c9661d656824cdd27cc510116e31432c6295626c7d90d1268483aca711e18a6590716e1d43e50130c194408fb13221219c610e11cc21cab09f2344898e1561fc3588b1960941b9052bc0b6205090811123a42787f22c12635476901102848c2112204e108b1de3ac9908913222caf2ed031664147689b12e2647e8a33643ac5196e16c3bc770b32b44f90d04698610e3f4f120a39c7d89721a35c850a31861a48498a146274bf08916627c5f8911323e43487718625c2cce131c27c728f31ae39c619a60f725c3985b8da1c65188d32c20a34c6a8fd2cc4d8ab1051a62acb70f714e568991963142acc740c0dc6887f0cb1cc448569b216630c490cb16c4145598e15a35c6193218e2ac828f11865184a88710635c448370fe16c519a60e62ac458832028185187f1ae404bf2bd0b)))))
(br 90
(br 87
(k 8 17 0x1b64388d2023544987da0a0e124c3a48d202355090ed1de838508fb30c224408ad1ce1c45098e2847c89b1f6404408931842ccb906115a3a4658fb08d41c1bc738bf1721a4418fe414792128184086a94242c5c859a0231c204e127c3e48283e481142678828d221c7486b8ad354284c31ce27d0d0811c24048686f13e32c8386920a6887c8e10e226c3d90311e3546f8cb18e5586a88d0d22047d8e12dc1ec5c8779da1d44b88912636424d0d18e33c99)
(br 60
(k 8 20 0x659031c642c6d88912220e1664087b2841a44092a16639c9b18e18e7a8508c73ec3544a8379b632c438c7434434a70fd1be31c3d83a9093dc8188f1ce3d4658778e318e798718b307532ce90549aa32c73a1a4984982e91e3543689b11231cb704587f1ae5c8f90cb41c338598b720433c9104a8d73a47a9071f64785b94e31c8d04587b4246190b20e20642c68a1a31c9f0fb0db2b45b88692642c4045b8ad36442c6c8ed32c2b4e709108b36c688d935c1d4718cf2122b473a061a22b49f18e5587690715227c4983fa063a4778dd0df0f66c8c519e15624c4d9f231c99)
(br 132
(k 8 23 0x389ee204550ac3cc24cfb0f5196859a631c5d8408f312632c8b0710db1c62cc8121632ca30538da23c4089313e0dc5da06518ab1fe1447690509333c599030a31562cc838cb34c7c8dd07a0cb126434a3154368c72a409510227c6d14e24c4f1766c8738cb20631c5d8930db28c5484989508f28c5686721a4045d8aa072204659165c8638a714624c568bb22434c5190d0691647c8628a71c624cd10499a228c808d520a5c8d90bf21a2cc3388d1262ac24c9520627c810b318636c8589322427c6e9d2428288b9202374214b31f218e558428a9176818f10b91e22243d8951c46c9361261d42fcef13e126868d90bf13e2dd0318a17e28cf918e1d2658ab0932ec9909319e1ec4388908739c33cdb0349266190d08f2642649f0892165d84389f29ca1)
(br 129
(k 6 19 0x16630c5f8b713227c4d85f94217234493071112414a71565f8a71662ac748cb0cb20c5b8990ea2b432c828b33cc6b9b23c4f706221454855)
(br 69
(k 8 20 0x5988f12a3b4f507a9027c8e90a91c41a44d0e91663e4349220e23b8869122e40d24088d13e2acd10f907c9a22050b0e914436c710bf1d25c8748f9224850810b7224488e91721f254a0230c214779051fe4347b86e9f231c7893221a15a7c8f51c22cc3e4f31ee0ed20448a021ee3eca724c1de6a8f11da3d4315050e93843a48396613e6b84c9ba17e3d46390b3ec24c409a221a2047d8bf20e8086290120e3b4c32842dc638bb1da36c7a87487f17e374e71fe30c30cb30c323ccb)
(br 42
(k 8 27 0x12a184268890ac5690106127c1f8309360c23b86914e1863cc7d92614e6586290d284671d60040c8491b22a403199e3e4778931b63b48084993e1265384f96620a4d874a16338373acf10388812162e43485c996166508ce518bb0708610b92ac23c991a22b44d85613624ca10ff09e26c9f02b29c0c8491523640f8f10598f33c42c86d1024347c89513e1e2688ef062364370fe7b87c8890d235471841ca32a4748b9132384498518931524345ca0212621c478bf13e35c4c94212623c4c8a932cd3)
(br 24
(k 8 20 0xb230c3489917222424c869660f421a3bc598659b63cc434829a24892e0f324c558ad2021dc859f23ac548490da3643a8952a43488d102264448499c22e45083a8d73443a49f1f21021f438889404758d913c7882ac811361027c86d0ee25438c4496616e38cd10b31862dc778d11e64984a8891f2858678ab0cf2cc718c320a35cc50911ae126568951726d85f89b12621ced0831122b45c8f929c344628a712642c9f0868d12445c84b9121024a83b93e1222ac7589509222440926808ce12229c498b3136254244a10a127c3545c8e31fe4c8491521b4d3)
(br 15
(k 6 22 0x40449126098a1196278678a11da1a2448750b33147190d284738c50ea136448418d20ed18a3e4eb1dcf104932c172224eb04926c3ac6f24c3ac6594e19685865893404670022143f8191b234c5d8a9)
(k 9 31 0x122134388b910234424c690ee3d4244cb142094fd0320f42783d83da0e16e434dd11233c30c679661b635c8695609b284498f51961c236cb310d2acfd1f22441e95220224c508cb1b41c4408a11c22ac6889f1fe29c7489b1f20dc489d607c95626c5689908a1643b8811a23bc5085094e1664f9fa30807790736c718c31963ec5584da16098811b44f3641322546b8bf07523c7f8ad0b926c2fca109b27c284a7184278490ac38c558b312630c348a1196126798fb0da244f112e04d0ee1a4858811ce284658f313c2ac5c8f926c4c8190560dc248868cb1c23ec434d11ae21a6e8869d21a277821481196838408d50f93b46b8934043fcb70a11266188588127c36cab28c3689134c20c214b318613e798e11f6186388e717232c1045c88124c314499421c642c9b0931d63cc7d8590e22e404c29c4d92641c859120bf04c7f9961d62cc628a7284490449d638c7689f18a3cc74932136202558e91f624c798808932cc36c5999606b14c3d8830c63cc5089319617e18c6788f1965980e1243bc598cb1b66192209f2444c8bf14e1223b8e7142122498cb0e71e63b46a8e326c5b87b90130c2ccab34c20e67844a162843a85098a1423b8cb0cb24c42c499f212632ca710b0e22044f8e11321bc799da19624d0128c2cc868b711e264828bf10526c38cc3196196558598cb1e638c930f9126538718c31662e4a118467035966658ef1064143d89b1563442ccc30ef3ec858799b63380e0b20a24c8691a20ea314b91d214e448508cb2cc2cd0b0e941cd30671267c8250768f50be13e798f91f61bc6a88f17e21a7783d9fe3390721419e508e91722cc2ccd107b166709070b9072414688dd20e3a5010933e43386e4881902631c758491b23c4548a3042c1f8691421dc8085192632c6706e0ac1325c0d)))))))))
(br 84
(br 119
(k 8 19 0xbf13e424182738bf28c39c8589f18a3b85ca061ea234b308717e3a44794217e2cc7d85f93a6c86d8cf1aa27c9b39c6089f1aa3846d90b1fe3e46e9052120f64d8992bc2bc828ad166498518b31ae24c2e48286b9aa2fc6099e1aa3a8579f22442fc578912642bc5989712641ce105b12e4fa1a1d241c4a88393a0930a10ed0d21c0de4a8891426a8808ad09e244688a31cc8488389d0a1354570a126c41ce309d39cc30619051ba5789d0d23ac3b8d912640c3789117e3ecb70f512635c3089d04089b034af12e1c22046b891234c7)
(br 131
(k 7 16 0x1564042ad0508b28c8486aa1a29c3e48b102868710ab284689011da424af1011f242438c509461aa5598211a3647690314e5b8254c13843d45087b1564047f9031da2dc708cf2cc2844e86b8f3202274af31c2b420c951be33c2e8a30ad1a23a89f0f91668085796e61839c9f10313e2cc638b935425c4f86f0f66186983912231c849561012ac738c53e40fe1bcab0f67983f846a0227c6c89d2dc2343d89f29ccb)
(br 127
(k 6 16 0x35c8d0813d4709052163142dd010f91ac2348321a15e31c518848a31ae608ad06908924cb71227d8498349032dc7a88d2cc2dcbf05f95a37c5b8a31c236c9f0b918a2bce306b982314384c71ce20c28c8697e38c99)
(br 115
(k 7 17 0xcb06513e34c489c6196828a70cb2fc638578ab106204568ed1ae38c4c8f917e284e906b8a74248287c8fd314df12627c4e8a31aa18a5c87f11a38c538ad32c13a6598e7a8608819561ea5c8af18a31d0b0658d7304578a11ca1965c8910cb2b431c3f97e08d1d44994610e2ac518e542c539f614e38c658bf18e3b4c3)
(br 99
(k 6 17 0xf31422cc688e31262dc7090b1ea3b4618f912e4e85f85f8aa3d42acdd1863b47082a9b638c13ccf1462743086d424798f51da26c5b8c31f21422fd0b03406e069963747084d99e1ba718db1f6274af)
(k 9 27 0xaf13e34c6a8e110d29c7c84da16216142718e90e31668699e09b4344b8ab21620cf30f31b66586086794e4144f8ad1862cc659013ac29cb710b02bce11aa56a1a3ac698db16e28c658ab3ec284798d90e52bc7e8799961567d97e0cf2cc618758fd1da3ecbf0fd2dc1f62ac5f8d520a248b71065788d40c3b4238c313e33c7590d0db3f47084e8af17e818f91031da384770bf0af264f30bf15e7d8d50fd1ea17e808f92060de868fb21c2fc3ec7713e2e46a8831968585f8ae1c613a7d87d95a30c7582d89f1c62646a8ed20a3744d8ad3043048f09115a5987697e15e1c62fcc11727992e21a32c5c8b317e5387d8d517e204b710107b1ba6090b0ed2fc5984b98617e5b91a6f85c86595e33c26cc31f61725b83c9661360f67188f1f62cc2c8c32ac32cdf1963042f86f26c32c8f1ba08e1dca10c12347d82accb1f63d47195e136678e110b1965b84590d1361c655966728238f916e284708d51f6538598359363b4238fb0af2e4750731162846e89316630cad07499642c32cd50c32165589911e2b46e8e10cb1b218cb70b93e42dc71a0619638c6e9e6418618e31722cc2accb00d14e2ac6788f22c7d83ec4986e32cb7244186418ab0de1dc538a127c30c798df18232c7d8691023b43746596e1ca7086093e5f85c87d9262847c8478bf1be659a61e630c6584797e29c4c85f90619624cb70cf1d41e6158e31062645f88f1423d4659162bc3cc7e95a1c62649f0b715e6aa127b84b8e521a4247a8fd1f2172354658fd1321aa609f62123ec4d89f19e3f47c8f21724185c8ad15e508869a61b62644f8f5374768769012cc2344c89f2fc434434bf18a2647e8b30f511a27ccb2ac32c6c87d926274235010933f4769032dcd7))))))
(br 80
(br 97
(k 6 12 0xe33eccf1d62164584f9be36c1d67d9ce12a638b30a73bc39c538e11aa2cc828bf40c27c3888192a1d625c5790636c6384a9461062fc4f9962063045986515e80a0e0c742c6290119e24cad)
(k 9 23 0x8d1da384738d508d18e18e6a8d11c236c33c708a710e20c29cd5434354799de19e8095e0933bc628e90408ef18e314e141c35449a0243441c8710d0f6738838951c629c40cc50f331c990639f640c8d09320e3cc5189533cbf09311a40c798c71ce1e64c873a16206679763ec8d0de3f4838f51ca3fc1cc6588b1ca7690508b0e7314778c72642fc79a1a1de22cd50570d239c6a85d8f5234db05fa1a3d4870e314e2ec7b0ed1e63dc8286990231c93077907234348f710e2fc7f8378f510e314cf1fa1ee6aa025c8768159091da3bc2291a17638c6a93211a202424518e521ccf01148d1de808991bc3cc7b0bf196498808539da748f509b1aa29c6886f2163cc6d879a0a8684390739cc108d11e264858e71761465f88489b17e2646e8f53042e4fd10b1fa4086b9be17e29c28d054342bc434c117e6a8e10e11b22647e8df1aa63831cd11b612235ca7109394629965586a86a92633c6d8fb0de384174658d517e384ab077a163fc2fce11ce37c628870bb18a6d8629261aa314cf1ea4082ec810e23647b8cf0f7156498e70c536c3bcd51fe20c2accb1ba4c95a20231c5387b1a240c404e10770ce31c538d54340f23847b21a33d070ff18e414778ed15a438254639e635426c778bf4047090d24c20e40ccf1d621c658839ae2165f88198e558779091da3f46f8d513629cdb2cc33c568c5172304558bf1ce37c838578b91a63045d85d9e61725f8cb2642fc6f8e710635c349071fa32c510cb15a7f832d090fa37c839660d21327f8cf1ce5383d4b90cb2ec628c10cb2ac23d070fd1e66385c8bb39c4043cd091b25f91a0a712a598af17e12e5685f98a18a2fce53841d2578ab0990fa29cb91e213629cbf0cf14e598df053a0e264c13549f))
(br 76
(br 86
(k 7 19 0xab1c21b25b8c31e63fc20d0b0bb3e46a85d97e1f21b5050bf1a42fc6289b21230c719ce1ce2fc788749ea3b85d8f921a424434848e61be4d8f71861227f9265583909122c5d84f0f634c2dc9b1d23dc708f52121cc7f8c70bf375030618759ae2fc4f8e703438cc718a2eccb0d91b624c4589b1e632c29cd30cf40c364bb0f731caf)
(k 9 23 0xab35c2e4df17e105196354b91c22ac679c615637cc30db2dc7e97e468658be4344347309f26cb910528c618ab16e7387a8e713a1ce7e8f91da2ec829d61266388286094e2fc638b717677831c3f4bf19635c6989b0c71be628499de5c88696e414f30c513e29c658c73dc0ed274bb09d186374a321238c7485d93637c2fc469051de31432c5f8a31762f8558bb1cc17e1c9ae13a3d89b2e41366089113a7b87b94e31cfb08512613a6585f9821f21da204639263c4b90c119638c429461863046289f3d4ff0c50c71962ac7194e2ec758d517e6c87a88509f10a4245197230c11a3d4b90e220439c831d65d8738bf1ea1fc7b93a0950de2e47c90a5583b4679723742ecbf18a30c7b8d209d1345f94e1463b8d918e8384144d8a31092dc3c8c11e230c30c5c8df19e304a70c331430cdd2145f8ab0ab13e3046e89b0ef21a1d44489d2e42ed050bb314134448ed2dce718e14e12a638e50e525c6b8f716e6582acbf18a2046d85f99617e3bcb71fe6c85182296e26c304ab0c14346185b9ee314f542c12a1c4a713a4343744f84d13a33c868d11aa224bf1d23d439c559051223d47d8fd3141de758ed2162ac628f70ab33c35c4f8371226096e0be35c39c8716e26c7597617e29c7d8f716e3cc488bb31d0305f8cb1ae858ff21a29c36c6087f1e234c459091267787f86ba167d84b8a719e728e90930fe16cf30e12164245f98e18e3cc7d8d31be2dc738cf0ce19e3f8a71ca35c5f83740c2fc6b8ef1963a439c859f61f64387794e136214b71e65d8638971f63847f9091d237479863a0627c6b9ee18e4347d8db0ea27c7b8f31766c8518751ae27c7285198e18e818d310b17e3bc388c31a223c828a72ec254f341caf))
(br 72
(k 9 24 0x4d8a71661b66186f8f532c3946f9a62dc638bf0ed1ea6b8f10c31ae2fc639c60ab0fd314cb11e35c70886a0a2fc32cf11c6738658ad06726c538b31c6384698338b90f238c59a0a0b94148693a3945f9d61663ac6b9f20d92e47085995a1ce2027698a13e5385ca0a31c3acb70852ec619de0932e431c5f95a23c4a8971de1c62fc629461822e49f0ef2ec3f4458c51c22ac789661ce3d4b70c732cf305b89f2e46185f9562023f486966182658d708b1a63845b85b996196618c52b4186608d70db374638ab1d63c45994e7b87386296e16e4d8eb2043986f1ae26c2e8f521a1ea438d51962dcad077a0238c7698611653839cc512615a658ed27430cd90c336c28cc73ec17e518b90c10c11724393a25c126538d21f629c7095a1f6126568f613a3b432ca308f2b4c305f9f6408106518b91c64e91a21a314698538ef146618bf27cff0b916e16e5590d12a1f6234a720a14e3dccb0a730c70823c7894e3ec808b931471816e5f87497232c7d85c98a38422cc30cb2ac2dc538b91963bc7f3641722dc658d11f6314708c3156218e307a7593a1961ec558e30e133c2ad01126314ad0b70933d433cab186156658e31de20a2dcd71c21962dcf10bf20c414558c33acb318e8186b8bf1663cc568869ce29c728599de146628598ee11a35c4096e16e3485b98e14e2ac828c31663cc568538fd3046a8568a71ae5b84f98a31d030690a65d8538bf15a2dcfb0b30df30c34cb71fe3542ccb91c20d92dc708ff186568538b71727b8bb08d136374618d51ce3fcc12143145988d14e3b4738598fb11a5b8d518215a29c4d8e32acf542c3e427cbf0c11dc7a8d919638c27c5197217e478708a31ea3646596e09f3047b8e51b629c970a71f633c4f97614e2dc8298e1b6354768e113e40c1e4b705196e6c8e30f53049d0e70e72dc6c9010731fe374519960e621c6f2b40ec0ecb910614c7a86b1c631c29ccb2ad07)
(br 92
(k 9 23 0x15e14e35c578bf18e3fc3c4ed1d20fb274569de3d88389d12a25c5389b1bc2b4e709b43429c4d84d9aa1743488f0754047689733c19e868bf1ea13657876a0e2cc7d8578fb19647820c699b639ca312e408578ad10615a828679361b65387397e2cc36ce310d19e3ec7690509540c579de1462cc5790b1d23f44da024380c24a93638c728b30fa31c2fc8b1a21665384d9da12a1367498a07f22c6889b3ec31c2049b0751ec7d8eb1ee114788798a315a4586a9667792615e25c40cbf14612625c6b8cb2cc1a46593a21632c9b0bf1aa53828c8513a1f50507f9061064d88197e39c6a856a0a4096e0cb3c4858d10868ea538d50d50a311e21ced1e6738df0d51e25b87c8b708b354678598d537c1d46a94e4187c8859da33c6a85996e1fc971030f32dcbf0f70e31ac868578c71d4478739962cc9b0409ea0be4b89b1ae3fcc527c12a5786a996065314750d71ec1964a8da196568579361ee3b47d8f212e8287103289b3548290a1d23cc6b8fb1c64142285793e3f46f876a161ec810ad10a21c758d712e26cf908b0ea27cbf0458f9166428791da1f44994e5586e2ec33cdb0bb3e43e4dd17e06e6b81b9be38c354e90c51f21764f8fb2062485586099e2dc5b0490f537ced0850b622cf306a95e24cef0bb1e217626c8512e32c6d0e315e37c37c8511e3bc788b71963f84f9fe0b62ec5b89d14e1242ec6d0bb424e706a91642c829090a70c532c8293a2544d8ab0cb1be22caf0ab1e24b8428cb2ecd90a70a71d28184f92e2ec808950e72dc7d9fa13e2dc808d70f529c4b8951032ac29c6589b15641865976758818cb1fe3e4828ed0af136778bb09b3ec2eccf31c8d)
(br 86
(k 9 20 0x344e3146424618f31a64143e45909f0cb2ac618ea20a788d50d51f274a160dd1d45f9051aa1aa32c828e30927885fa020c28584589f10e184510d53a433c5589320227cf940c1863a9050ab1d67c86d8c316e788858e31ee3ec688ba1f6186859aa1e21963e48693a344538870f924d031c4216689051d217e798689f639c6d8799051d23d8808e21b212e7d9960f621c6889313e7c8d21f217e799030eb2168384f8c312e34c738ab32c30c799033bc2ac689c61f2828688f90d932c690511f22167f9d215627423cc319e25c4588710b2dc5d0f11963d48090d1f230cd51e413632cab0b620a328559ba3a41e635c7b907344d30793542ac748f31aa4187e8d520a7386584d8ab1de374e942434c7197e1d2424689f61e6212828b71aa1aa838759961567d86aa160926d8848fb374f1065a162ec42c830bb18a7d87d8e624c598758c71763f4729e637c3ccf73e4810499b63e48288299e17e7387f9023bc29c828a33d4204fb10530c20425c3a9962fcab0f31ee29c6d8cf1863f43493e6084f8870590fa0e4458970da1b64289508285827c478b2248868ab0952026184a8db20c798b713e1ba598bf18421a30c4a8ff16e7d8bb0b31768184b99612a858d20fe2ac38c699363dc2dc5592e16e1aa6192a1d620c5190e1768185198a3887490d17e3bc658c50ea38c7f9820833ec3987c9561be42ca31de434838ff0af27c2fc6592a15e7382c8f93ac1aa578c53a4813843cc1c44099e19e828ff08139c3acc316e1ba6d8848d91f21c4d51091f61f65b8971ba3f438a021b64146a8b73c43bc4989f0fb30c6d98220a2dc3985b90a17e438539ce30c434618b710227caf38489)
(br 96
(k 9 23 0x13e14e758e11262fc598fd0c325c5d8fb1360fa1d4af09328c39c578d319e37c718d70c52dc7c87c97613e778578eb41c24c578b717633c4389b20a35ca309f17e3bc438d72cc8108716e23c6588b1260bf2ecaf0891e47e8448af16e1943e92e2ccff0d7136578d718a3447292e28c6e90309724c24c6d0af32c7e8678a31ae5f84b9fe1561b45f9ee15e5b828c4d95e7784984d95e2fcdf1d64684f84996e3a47c87c8cb1363c46e8e717e578eb0af1f232c3e493206538e10eb17e1125786d1965987885f9962bc3788312e1866e90728c1e6629f64a83144f8d51da3cc6d9ee33c5d8e71fe1767790719638c3bc678289aa3b45b8c329c40c3ec7921a1642fd0721232cab0cf1de7c8498c30b21d44f8830252fc7981290133c18cef0c21761f64990d13e4048290b1b63e46586318641c3a4e30fb20c372bc2ac5789713e29c3c5071361aa27cef0932ec27c419a6136354bf0f71de5b96608729c748bf16e1e4d72143ec3a8831e62ac3ccdf0e11f64789f04d976678e30cf28c26c870f51466b86b9d618a27c498cf2fc1762cc5f8d71a6428dd1c628c81a0e0fb214ef061a0e24c4f8bf18a3bc759ce0bf24c599032dc17c7187398620c228b31461866590329c9d)
(br 98
(k 8 17 0x27c6106113e3650b10b0bf24c5388f1a42bc0acab0bf24c2fcb71f23884b8b31d63f47b8e317613e819020bf29c3ac9b1fa25c578f208f0d327c8520639c27c5992641417c388b728c42c26cf31463ec5b8752bc8924cc72fc2ac8512e23c4250719618e1d4b30af27c538388cb2ec31c6d8eb2dc42c698fb0ab3ac6394620223c8289f17e2bc5da0646859851986146214b71ce34c1ba3bc8916e578468d31ce4f8768f91e232c6895629c7d0519f63745785f9761f638c4f8a325c38c8196615e2dcf30599fe6986c8d110215e31c5190b3ccab033ca33b4598fd1f2788558598f93c46f8fd1f610a5b8bb3ac95103216114348eb0692cc6d8519c21e63a4fb0fb32c2acd71c60a317c7f8a71261b65b85190332c8d0b715e04227c339661e65f8e71f616e788599c21125d85d9f24084988d1561b25b8814149d)
(k 9 24 0x5b8c31761762dc6c92e3dc3ccab0bb40c2fc5d8ab27c22421d0318625c234f31562fcb3053976344658c319e1ac458ab16e2fcaf0738f12bc618dd0a31862dc9704490710e578bb27c3a87698e16e15e2ec8729c30cbf0a33842bc638bb10634c838c308128c819568588087388d1865d8e118e36c2ec9f0f91c255834c8128c3ac658f32fc30c6d8bb1a62acb30791125b833c3ccef0ef2cc851ee166658df10d1c27383a8871022cc678891d61e4bf1ea196638124df18e3ac788f919e558248851be41c214d10f21123f8408bf32c63827c619a236c828d51f2404709461023895e858688a71e610a0942495e0dc2eccb0af1fc3cc659d61e61c45798e10e2044f9d2216196408789e630c829661121e4698d721219634c4b8d73ccb70bb18615e289467f8798ab19e1466189f1ae0d12acbf0f71d620a799661465382296e6c8618788e92dc7c8a71123ec1c45b9560b330c33cab0378ce2acb71e432c21cbf0cb2ac7f8ed1c217e4685b9ce3e47a85b89f1c63d4418d729c7d17e36c858890ea20c718d511e30c79a0a17e2dc7987b1962ac6889b216424b30c33747d9b20b313e1d65b81f22c1e8791a600830c33c618d12fc378831ce3747d8ab19c6f8011ca0c4186658d71de41c6a8e91e60bf0e44d8ed1de37c409092cc24c3c8bf2dcd91a60984581f14e30c114b71ba3ec698ab09443429cc31ce27c5f8d316e248448f10f2204688b30ab0cf2dc768e91ae27c7a9071fe39c718ef0cb29c7c8dd1f66c82fc8296630c2044986f1125b9d63f8af40c9d))))))))))))))

set_option maxHeartbeats 0 in
theorem closed103 : ClosedState 103 238 (Nat.shiftLeft 1 103, Nat.shiftLeft 1 134) :=
(br 99
(br 83
(k 7 22 0x5288d1322a4e10f6186468b90ea20c3ac8f0fa338568a53944b89106728c5a83e8710ee608338b91823e4728729c21824d8a32141d246a121d22cc488a31a64248b10713e1d44c8c91c62cc8185589b1722948d0c11ec304759863e4930a31ca4e83a95e1921de4a8b90752b42e4c508d30c7f8dd2f41d21666f8e33ec27c618b93cc7087f8e9424194858c3162818578c33e4a1)
(br 89
(k 7 14 0x30c4d8ff09b4246695a244618951263fcab1092bc43843867162334264af1bc18a588579323ec5487f9761765c91a1162445c8d31322ac5d86196218a244fb15e4184884a95a2ec6696a0d60de3ec950e240c668b50da1a2568ab3249d1d24e88d3d42dcad1fe1a2648f90d524c324dd0c91ba5c87499a20e264b50f50ba334bb0bb294a1)
(br 77
(k 7 21 0x18a3045c8558ff2642645c9062344e8a10ea15a488808fb414858628f71be2dc609ca1ca618508c109f3e4569091b2122618d3202358568719823f42e4b721c22c5c8ad12213c7589d1ca3dc3597615a2eca90b70ff264548b91821567b8429c23d49507195a2dc6299a0a9384699090e32842850b0ef18a608859a214a3bcc30e513a3d4bb099404a302b4478ea848f91a21064e89912616e488c10e72bcc9)
(k 9 24 0x548f11a2264414d51051861dced13e2c4708519ce3e83bc7d162324650d11ac2c4e90bd38c7c8548438a313e14a28d071f20fa294389c61ea7d8528712643e4ff0c3206264b116e324d142c7986c8cd16a202264759092f42444c9da39c7a8f909911a39cc90c93cc748b120c192798618933a438d0110516a68838d051d2364429c213e2d4f509f0992d4518bb0db2a4749f21a239c698fb1ea2d4718b71b68591e1de0eb3bc991e62a43fd011ce16e7d8b1192162384274f31da2bc5b9ea1f63fc40ce7344608518d1182828618eb11a28c578c916e2642bca90f515e4e8798c915e6d8549c2334769d24a86488f0e73c4718708d141c5e8719d617a41cff0e517a1c47f8833e442c5b8a31fe1465e88f071946324e71f27a86c8c1192334f30b10d623cd50b11d628c3cce7107192344af12638c548c31763e4609d20b73cc858eb1f24242d8e310b1f2698418ab17a4583785d30cfb28421c588bb16e25c2bcc91161422c43c4852024787e8b72f4324808b10e62ec3247f0b7254618719822023a4992063b87186991e30c9308d1623245e93e1c6324808d917a13a3b8e10c91622b88d0c93745d8fb186418458931867685e8933bcb90a90b111e518a50b1424424bd0a320223cf904f9c62f4930e32e428c698931564c822d010f61acfb0f51012e4758e115e1ce2e4b10b1244833141c4414518973bc528b70609462dc5d8eb3b4558358a516e36c5e9621de1fcd50bd26427c528db1da415070e918612e284bb1b62dc344839563b8778151323e45086d20e314808e316e17a5c8db23c17a508f92021c4404911321623b4848dd1aa3f4839861ea41cab0a32ec2645e9724185b85ba122a46884796a2645590b324ad))))
(br 93
(br 91
(k 8 19 0x558f13447686535c648d323c64899344489011022248308f3ec7a8798859122c4528e11da414dd0891ae3582748f1a220c7705e9ba3ec7a8e220a3bc7a8cd2541f64087d8a617c7789d16235c2c48f0d6162418859325685590b0d615c7c8529ba354768ef12a35c2748f3a42f4648d11462c4408f313209524c6890b0e422485089192264410f11063ec528b21463b4709050fb3cc4c8ea2b442c838ff12a38936202106848c91da14a7f9031e25085488108f1e23dc7f89d0a52046484192a42c59206264cb)
(br 85
(k 7 16 0x6a8dd20e3fc6f8529fa264830d60a94146e8c31d22448f10b20a448478739ba3882343a95e2d4528930df1d2374852e4374729051ea354668468652943449d2fc20a345072061ee768bf1d632422c2c8b12e40fd22c5f3fc30ccd2543944289911e1d4688951ae3d430ca31be2a46e90b28441c41cb518619a7d89920220a8583a8933f4ad)
(br 75
(k 8 23 0x749121ea778370c21bc20ced0cb3cc6a8568e124c818828c91e2688b909317218c799161922e4458b113e8587086e94a21c5c87da16334710459822e47a8f11aa23c8d1091c207c384c10c11bc7f0e91921622f4649a21724a8a10d53742e4ad0cb20c2c4f526c3bc7f8259f61064385297e1d24d8749ea4040d41d88317a42c2f4fb2442c46f0f31d25787a97269827ccd13a36c688f70c12345286d95a15a808529ca2f4990c11ee1c4344e10c63cc7f8ed06126c3c4ef20a0de2024ca165184c88b146116658b903e1723388293a2b4b50a118226c418671f6182478159e610623c9909b28cc3)
(br 90
(k 7 19 0xe5394bf122202828809722027e8619f2384768408d510723c598b93740ea839013442b45c9961321325c8ff1963b4828b13d40b223c509fe778598bf1ae32c5087f14622ca50448b33d432c599fa354688598d123cbd0a109132c6b8f512a1ce7c8bd1a642c828698f64e8598bf1422f4858b912a4f8658e51da648cd)
(br 74
(k 7 18 0x3bc799ea3f46188d1d61da30cff0ff2843fc30c264f541cd310718639c759ee1ea0cc6b8f109b1a64188d0839ea738eb1321227e9f21ea41c6e99a1fa3b4568dd2a434c34caf19a30c73a061ce2946984189106e4d8df1d63b454a0a14a334c9061a0e15e274569063dc798eb1d235c1847920a22c668a11925c822cfd1da1a2778d30598da4d87308719c3f48d0ff1ba548458ed18cbf)
(k 9 25 0x8241a0a16c759091aa1227887290520c468c93443443444109d3ec648d323c354588af1522944f89b194658588a9122274658e710a294bf0af13e1664687895226c5886b93a294770a51323582bc42857906688e70d11943584e8ee0be6a87d9ae32c668a516434426cff14a424708e71a6334658b31c4162488650d51da3c43e5031f62f4990991cc7f8828ff0bd1da4d8770fe36c798bf2943cc658ef1da4e8cd3d426c7f8d71ce19a598489a632c478488bd19a2a4f10b3294264498c11964043bc6094a5f83b8e514a649d20799a27d8d70f33d42944393617a3947a8b337c5f8689821363445f94607e19a358c119215e2f4813a428c6688514a235012241745288d1e21aa2a4529fa0a9215051053344143cc749aa334468ea1261fc4d8cd14a7a84590b27c1828293a5c84887389f2e4498b31460da2346c9521362347a8a313e244850cb3242cc518a91e25e873883972414414e10f53cc768d70ed2fc22ccb2941223a8bd10a24c548a52bc2bc7a8829463cc6593a1e6669ba0f51943044c8bf334728ff07f1032348587a8bf39442c770ff19c274ef2142bc3b49b1a6274468b93dc11a7a97a0fe32c609091a60d322c4887f1ea278891061365e881294274668bd1ca0fe5283f9da6b87c903212264204df0e542c204bd1d41d442952508408788dd39c5c8ff0a31824e83a8e91fa394ef0a31aa468609ee1722642e48d41c41ccd060a0a404728f720e3344c8af294c308314a3348183b44910e264528768ea14a669f60ca214438a51ae093425053741724288720e1da3a8a5234234418a91de2647906e94a16c6690317a5085785c9aa42c8187d8fd19c7b8579074142bce934c30c17c5094a34ce509921210e548d32fcad))))))
(br 87
(br 89
(k 8 25 0x212648cd05f0be7aa12334811ae1326e84c9ca41428cfd07b1fa3fce91f238c3348b1051f238c728f708d424569030c93cc1ac851522649106f0811225a8471921e45c85b40416c4c8f31fe1be3588b3c4116818c51ca3fce10911e62b4548e11323a47e9b61163e5070791fa2b4438568ba3a4799f61163e4d5106324910f6224788850c916a1bca311619a4e8a70ad2947f8649321122b4d30d917a3e50718a122294e10519024147b9fa14e20cd50a72a441cb942c42c5a9011d23c4848db1fe1f67687499a2e43e4dd0a5324a1073a1241c728f71ae42c35c5e99a1aa508509fe3745c8c926c204204910ad18c378a30ad25422c5090e18a3444a86527c3b4689320f63444f8ad274cb)
(br 97
(k 7 20 0x588c514240c4c81d0910ba6884c9ca10e4484888d09e40c7c8e51125387e8872f42b0f91a22f4fb06598a2244c8a51f21a25e8c116212a668be17a132688e51021ca2f4818be122334f927c314538e50ee234768a1196344e10799062247c8588fa3ec3747718a3f8688c51d232ca90f91da3dc7f8831123743f4c50c13ec930a917a34434ca51ba1e6318709ce37c7a8fd2b421c354ad12a37c284cb0cb2c40ff0f4a728c9d)
(br 120
(k 8 24 0x4489113227435cb912a364588274ff1426e8819aa3440f27d87d96229c3ecff3143ecf50b1394305010c51fe5298a3d46c8d31e63a4808cb18229c5889f0cb36c7c8629a21a2718254c51a238ca50fa16e4e8e541420c5085198a0b2344b90d32c43947c9361d2314a713218a52a0e1ae31468846972404798b11f22044fa12182354628f51063647d8cb09d2e50b1031061228384a9c63ec8580c9721f429d010d31322e4dd09d26c27c518912021944d8dd3443145c89b42430451883294bd)
(br 124
(k 7 15 0x15a4488312e4045396a254154838fb1c22346994210e1e4a90509c629c6b8fb1624e8558b14142145a87d0d12846a89b0a1244284a90b52b42ac9d42c738809070972543b90b0e31d23e8a114e32c589821d63f424c7e87913a468ff1a23748584a8832d4bd0ad14e2047a8dd16235c83860a022accd)
(br 122
(k 8 22 0x6287b9031c62c44f04f4047f83acd114e3145689b206858418819621fe838569c6234648c611a2c4318688c21d8a320e404708ab1f6858ed15a0d620c5598a0a342c9b1a615a6d8e31e64083ac649031f6688ed0df20641c4d98a374718f31fe1563fcdb0c92b4590910b7344314fb0ad36c36ca7136368648e114a2c42649b0ad14e3144d902136558e33940a542cb12022d46691613632442c3549b2c43548198a4f86c90725415a37c4a9b61b48384d9a220e4f8931061a253858a061b67d88398a3fcb9)
(br 128
(k 7 20 0xd11b226428c658659321a4e50c11fa364398f21827481e45a9a25c858a121a2648649261ca24c5199a718790b7334758fd1ee3ec32c408a51f639851a1614a32c468a136408685932216698829e60b7414768b119626443972182498568a51ba334829921723b47ea126d8204718c11ba658659623cc768648ad1dc558488d31625c89540c2b43248112a4147f86d9722c4bd0871f63fc2b4b92162944a85297a324a7)
(k 9 29 0x838a9156234538e31fe728eb1d23ec2acc51be34c818b517a2063a4488a93742b47b8ff1d63a48589313634ce10e93343a4c11721d23948599204c9ca1428399626c4e8ab14e2e4458931ae36c718c10cb3a4758e11f66882ac458dd32c748db0db3fc5487494e27c5e8d112634c758b90ff41c708fb19a6c8e70d115a1ba5c8d90e91525887b9031e62c4770e92042a4c913e0c91c241c6a8ad196818f32d43746c8e136c1dc8390b0da3a45489f31436c7d89f1523cc748d53343447d9070df2e4748ff2f42f4628fb15227c838e71fe52a120bd3ac418c91c236c5589b1161c22646484f8c92e46c8a542c7986887f99216438ca51c20b25c996216314658659723a42e4658753244110b1922f4548d91f629c628629961c2748e70c92e41d4448c52b432c4d8ab1b64a8659e6408748e11d636c7f8ab09f2d4438f30f33243a4c5304fd07b0e92043349b122284558eb04c9f67087d9a236c41d030d11b23846f8fd2e441c818870e728c7e8f309b1724f9821d635c538e91e613e71883972848264570f627c688a10f73145186889f25428c4c9ca3a436c9b32c2045c8ff1d21d66883d8991ca558548d126c609927683cc8915a2a44a90703093628c558d31d6748749c61d23ecc50fb1d229c718e53841046c8e12e4122208a70c22b4c91070fa2e45b8e51d2254b10224a335c838d91920db17c4a88b3a45c9820ca1cc4f89309b354558e30ab106384b91ca1562e4c90c929c24c418951522b4728c941c2ac4d96216e3045594a688818c11e615a648e90952c4254b907f116254a932d05)))))))
(br 91
(br 75
(k 8 22 0x6a1f442c9b1142fc471d23140882b09b2b426c778a623c2c44d8409923444a8b93d42b45889916a3c45c8d608a2fc358b10562546d8c51d21342d9c61092b4348ff16a38c819062023c46e8f93ec7087c8c11e222422d090f91de314630ef3641b49909528c5c8810ff18a6887f8870ca2d440a064286d8fb2021ac42c830bf28c28c9b0a91a26484e8d92e4a10424a11825f87a8eb1e63a4c90b90b92fce10818fb2fcd507d97e314f90b91063b4628e938c930fb1e22d44c8b91c62a43cc339b23243bc729d610e3247d8f11722450332c1464d8729224246e8ff08b344344c1109182394a10d13146586e8932d4bd)
(br 90
(k 7 21 0x2a4588f917a40c629011b610a5185e9121522f48d0bd1824a8758e51be3d48085f8cb3c4a10bd2945f09111e0d6538bf20a28c244d308f284204448b137428479903146438468fd32436c458fd202224a50ac3dc7f8f51423ac314e31927087088197e1227c8f303938c788c524c0b46589118a2047c8e3156206478c914a4c84a8931ea40c5e99a0db1a2212498a119c818819ee3946295a17e32c23cad14e3146b8bd1fe2949d)
(br 102
(k 7 16 0x1566d9061ba598d3182424850813d479848a0609140c808db1363dc728e90893d4730558ce6c87a9461ae15a428dd1d23d49d0e513a324568729322e4608728c51ea4a90924c1a642455926274609520e63d43949b103404bd)
(br 81
(k 7 13 0x1090de3d4ff1ea254d30f51a4234bd0e31d63d46e92640c3fc3d46f212364468dd1327887585298218246848a162a4828dd2fc3946a87d10211a7f8951ba2025e87898a5087e8eb17e35c7f8a10e31f43042a8f710a34c8d1ba558848ab1ae1a6508608a11365f8dd2742f44686e93a1fe3a87e98a2c4c9)
(br 96
(k 6 14 0x10117e244589052aced2a43182d97222434c52a124283d891156265030b93f4394bd0eb3242ac3148284b2145e8c91cc3ec788709222c48291613636c36cab20a34c274b90e5202509b219212a384bf1ca3c493)
(k 9 24 0x7a10937ce51fa254528fe0d12844c89507f394659031540ca2b46f8c91ba3c41ec409262ac7e8a51fc128551320a115a3bc828ed17a818fd12629c6736414a2844a8eb1323c47f1b42e45e8629e21328184c9ee07a69909095132728b10891322f4529b22060c5034f12122c46d22c1ca2b4528d91a22f5090d90b61fe6987e9723ecf710917e254728f73c43dc6d89518a344728ff1c63ec6b8fe1f22f46c8e60731022ac284b91e2414d918a3f434ce540c284708891622045c8819b21ca788568e615a759be1054046b8bf1621ba7285c9561627d9164283188316626c658930ad16c5589e37c7e8310aa3b4528d10863cc568c917a6c8788bd18a32473078a063f8d70f31a67587c8df1e21dc1d4d11ae20a2b5031033ac2b4ef1032f40373bcd91e23cc528688da3a4758e61422b4589ee84842c599be254768731e23145e8ce0e637c27903156206508629e27280ac731f63f42ac4b07334c2f48d1362066b8ef0bf0ab40ce522c910930bf2145088d15a0f72fc7f8a111a3387d8e91ba6987e9e21ba2e48b0459e22b4950e115a12243834cad3ac5c8ff3541d4ab08b1b23f4569ae1ba3f4c906597e3743e8a11a620632c498a10ea8487110e1d6858df3944142b8089163e4498e31aa76819c488e31da3bc7c86e116818fd1be5e822cf11ba394558828cb1de5f8339923984594a5481225e8cb1421221e8829e22143f8798e51927f8798b93dc1f43c4658ca2f4324c517234c5086495681881905192394b11142443a4bf12a3142c8891021b25887a8fd20a3c4b90871626e84d83b87b4247f9420f626c6f8e31fe1ccc90c91722ac288a11626986984d9562fc589ca1586589117e2cc718ab10318a2f4778b31522fd050eb1be38c950fd3242fc6e9a64986a8659093645c8699ba1fa648508cb2a4728c52b49d))))))
(br 89
(br 102
(k 7 18 0x2144d8449e61743247b0d92ac27c528d93a408638c7b9fa0f236cdf0dd3cc930c52543a4a11521c6538c30f91fe588538ab1423cc2849f1e215258a0e152112508ab14a1d24f8729626a8748b91e629c9d05290a204498a12061743f4728f936c548404b52546495a1d241c5e89118a2c46e8a90ad284a3)
(br 81
(k 7 22 0x1fe7aa123541fe69a0232c838ef1e63a41927a9b21b2768698ed0fa8288295220a14c4c9010fa32c769ee192818858ff14a35c708c50c52d4f11246f8788b51ce24439c9b1fe20e698dd1ae2fcf905288514e2d4828872068485e9fe384314691ae3a45f8858bf1a23a46b9b216a2b4629962f87484e9ea36434cbd2062542f4c507132c8b0f51fe35c848dd20a1225f9c61ea2fc468ad1a63245e87a8a7424548538e937c1a6438d9374a1)
(br 84
(k 6 13 0x19cd71921ec4288f1322c46f88590910a23c4a8d1142414910e50922544589d20e314648a132c21c588ed3545f9ce3642d8fd0fa18a488e509b42436cbf10534c6f8509f638cad)
(br 90
(k 8 22 0x1223f46a9050910c4670f209119c5289f16c7f87e8e63642ac7b8ad42419c3310540c4e8569a617a364658db37c37c358fd1ba1fa202358dd20e3c8950fd1ec7f86e89f36c27c478f112a818479ee0de2b44a9ea09129ccb0670e613a3d8ff0de255051241b67e8dd20a3f8558650dd1343e85312a36c828488ab1322547b0d21b44f86587999235c6e8e32b439cbd1093e438c6291a2f88390b0be5f83386c89e202698df09f3d437c7f1ba508728cb1aa314718e10911e46e8659063c44389517e34c8b)
(k 9 20 0x4247e8a51e22f46d8e513229c2b49b0528ad1b63e44f9fa1fa728f70b90be2125e8f71cc5082f84914236837d093c44242e45f1f2284d934c12a8186c89b17c3647705f0923e4e51e238c294fd0c91724982f9961aa1e4699423f82b462a121ee5f8569362123642785b0e638c808f32943a4b91fe1033d45c8a5136314df0d917a2b417cc505f2e4fd0dd1da3cc6a8ab1422fc33862a061fa5c8fe0f53c47b83f8e71a6858698ad4243d47f9be7290a17212a2c46b88f40c728730c21e44c85c9fa1b28482550320e7883548310319c7e8e51d21ea3f4f734c424729053cc19ccb0b11ca17a338e90811561ac74906414df22c2f45c87d8c514a2f4828f71626f8718c509b2f47790b1a25685e87e9722c4688c92641867e90b20a3444a9d235c1e6768fd0fd2946f8428769e6848bd10b212569b211640c39d091ee2ac648a115a65830cad1de4145588294a37c5f8d30ad42415a85a0620a40c7c88b0e66c85f85fa0622cbd1032c432cc93943445e90b1a637c7087b94a1be5088198a0ce3f9e2488911963cc3d4b11fe458e915a116368850c21b26f8828df13e3a4414b11b6216568278619be368848c31ae3bc2d8672164886f8ad18437c8190a2486c8f30c23fc8588521250842cd910b2b45c8b11fe6986b8e62062446e8d71d23fc398851fc19c6b8df1fa1d2508bf0e6116698458a11fc6d8913c41a615a30cdf05635c414671242d8248fe1cce503fd0b2120ac4147f1a6248953dc9d)))))
(br 85
(br 102
(k 7 16 0x1024f85b103244518324a725414e4a89f1d26c85f8d71ca4149d0991c64b8a505b2a440c5484092e28c4c89f0ad20c4a8e939c26c5f8c50e329c5c88392a12a7d8629f235c850c517e2022646495a354394c10c12a413a56a062947707720a3f4db0ad1ca38c394028f90d6424770ad0ad3e4810e52fc5c85c8f11ea4a8a924c3ac30cbf1ce3146b8a71f61621fc488a33d4a1)
(k 9 22 0x2b46f8fd1d6324d90c9154308fd1621a67586d9be17278a1217240c648cb2441941f4a707f1d6628a50ed2446f982808911ba2b46b8451b21ae6d8b10fd0fa2b4810791ea13c9f0ad254b517c7289d09d15a25c314bf09d30c6486c96219642c648d52442b4498f11b21266a8df1861b64c8e72d4374698fb20a32c853e4364758fd1e20ed1be428429d616c39a0620a40c30c629ca1be7587910a3f47892e0f525c6f8eb1e22fc468fd2162e43a4c32442b43b4cb14a15a618729fe41c628b91923f8658d921641c8085c8ce0ad32c790839967b88190a15a32c9313e5a8ea0b1394788df09d162698db10b1862fc2e4eb1ce34c6b8c91b64887887893a2e46187597e3247f0c91863146592e1261ac3c90b102212428f51b640c244e71623c4b538c2740dc851073c42b4429b21e21e45f8ad13e274428c930440c6f8628f542432c9d0bf3c427c768e51923acc11fc42438cbf1723747c8848e5324788f5186489421ae394588fb132404818fd1fe17283881a161ca2444e8eb2fc2c4df09d1223f46f89920e618838691265a85f8628ed1aa8086186927c748e11022c4c122c3f44f84e9ae12a5a85a96237441c6b87e92a5c8659923040fa254cb14235c6e8c303a996748ff162304e509f09a1747490920a1ca788dd1ae2d4c50cb1fa384788d71f610a828c51d2374bf2a4394528f520a192568d52163043fced03f9ca12a35c5289d1ba688859de1ba5487a8992164144e8ad40c2543fc7520e378839da5f82c8f50ad13a848ed0de3f47f87c8f615a32c8190a374b50859de3646b9071ea32c509861de32c3acc909530c4c9011ae294c50b50db424608e91b237c7b8e52c4a3))
(br 81
(k 9 25 0x4d8eb1c2274234ad0a72847a87b9ce3747f8808f91fe34c8284787e9de2746a8ff4248586d8d31b2284818cb41c3f4799031aa20e659ba2121326e8e738cb53ac7a8f31523a46c9032162d41a46ea0225c488789ce1ea3bc858c51522d4739f211e69838c7516a34c7f8479ea25cfd09707d1423d4f111e3fc4e87590b39d090459e227423c789a63649b2f442c39ca11d214e7a82d9ba2163d4538859d23147192210b144709de13a2a4348911c640c7b99617a3bc9b0f11a242c5a90515a23c398ff3ac17a7fa0e5f89226c8583a92e3ac658248de2fc508dd0eb17a5a84c87515c2b45a90314237c7990b136408568bd39c2d5070d50ad4245a8bd0bd3fc2f47f8c52448f09510b0cb19ca91be2d4488c51cc2a4568733dc1fa628911ee3d46e8e51323b4f101ec409b2818e10ff264858cb1424e9860d317c828e90e922c254bf0bf2840c222d073e427ccb0d72b42b47c8e93bc354729071da424e309512632c508ad0ed2f5010930b527c4689913662982152374808951c613a2fce510b3cc7f854a0e1a2394c11be08b344b515a36c1e4618f113642cc50f50e715a7e9011e615a3150b1fe36cbd2943e45a8c51361265287c97e29c284c30d714224c719521f21824e86093e36cbd3344246e82050521217d030d942c38c2fa0e17e7b8849ce3cc2b45e9ea18a2b47a8ea3a417c689030ea2044e89f3f40b6568bf1d23046984796a3142a4608bd26cf908497a3d439cbf0f7314a104497e304828df3fc29c5a8f5212414748fd334c90dd0a11ba314f11a61863ac4d8c514a808788c340c1ae6e9b21427084f99a3dc7486a85099a13e628bd42434c5e8ad14a35c6e9ca0e54249d0f3206364748dd3242f42f4cd08f2d4629f215a1ba658851121963745693e404748c5414b1)
(br 77
(k 9 22 0x364608e11ba1c26f8528ef17e3fc5e8b11a61ee839ca0bf304fb06597e2e4eb2fc5c9d63949d0a91cc8387b8eb22c22ca70c51e4394d30a737c314850c5304e90bf13e36c588c9182394cd0cb19a29c6f8910cd30c548bd192304ed074962264838fb19a1f6548ed14a1965e8c1172314f10e51fe1967b84e9a61866f85f8f23248385e8c520e2c4f10df17e6c8628cb2142c46490b1723dc5e922334f50c10a914a5f86094e334658608a917e334c509f0f1274548cd2f442c2f44920e32c124c1186334b14142e45e8c50f734c588588eb1321727b8cb24429cdf0c318a3245292e335010a70e918a548a50a914a658cd0cd1aa126628cb1da3bc3bca53042846299212e3ac35c6299634c35cc10c13348397a1b621423cbd08f2a4248cd05499623c530e217e6a8c10f513a354f32e430cdf0d51821423d4628d71be6583a88d3a425cbd0728c2324239e6334b14244142a4c30cd14e4f8dd0bd3242f4c50bd0bd394618dd1ea364809427c8629091963e4778f31ee17e3eca90f741c668538c532429c9f06289f24c254cb0c5294c10f713a41c608991f623c408ff11a3d4c33f44146c8a90d51022146f8970d53645486491e3345ca1218a194719fa0a134c7587c905334808628a91a23bc850cd2441cc848f9364324fd1e44148487d9f23f4354c327424c50862a12414424bd1c63bc658b90778ae29ced0ed14e334f9304ad)
(br 73
(k 9 24 0x6e8e10c32a46f87b96a15a6085f98a1ee6487099a1fe3ec6f8db36407d1922a4838d732c6d8dd3dc7f9ca20e334548f73a43545a8ff1d637c668ad18a1be6e8729de38c64a0620e1ee3eccb1be3ac69856a063145e8c91fe334ed30c778a91ba384738fb1ae186838659723dc7f90314a17a608cd18a7883c4b51de214838f71523fc818d319a3046c8df1f6798728568c91325a8b90b916a6c8539e20a50952d47f8c532c9d0ad14e6185399a7a85a8ed10a3347a8dd15a19a2b4618c129c2fc6093a1422344e8c50cd2b49f0b517e3ac428cd2f4f90c504a93a5e8c91323d48385297e186568e90c115a3247c8e31aa384788c327c1d26086097e32c3c4d10a517e334bd1ea374a706588f13e2485f1c612a2b4a70f13344c96a7e83b4a10bf1865683c98a1b24c8f10c51865384897a17a2b4850619823ac708ef2943ec5e99a12e2b43045697e1cc2b49f0e738c38c4092a10e5385e8c33c43043c8992946696a808658ff20613a628b9182404669071d23cc1825f8f91c63cc6f8cb27c0f732cbf19a3a45c8c51be1c4314c10c130ca107917e17e5e8b9186304798d51a221c6694a0491023f46a96a314658eb1863343a44f8cd3046f94e1863045a8628f31ac748cd17e1d6304bd0cd3e45c8488a1172304cb08d1de41d032b4172278568c5196748db1ee14a1a4b51861864385699a19a608e12a5090f114e2946c8eb0c52748390319a17a648f70cb18a33447895192548538e912e35423c6aa1232c6689d2e42947d97e1d60f63588107b1863ac910409723146689717e848cb2b505)
(br 83
(k 9 27 0x19a3643f4b515a314344b10b10f3365050d12847d8ef3f4708db1ea4143649d1c63ac859071071d6688b519a5c83d9321165487e9053043d48299220a2b4858f31821c27e9a60e63ac5e8ed1ea22c4b86089715a3246e8913f43f41d49718a1824888b3943042f4731a6549d217a3a43e87f90b08e3444f97e41c7085ea0a33438c4196a0f6448b10d917a3444f9721728185e90337437c41c748530d65c8bf3d43546098a788648648cd2b4264608609ce5f8669ea1ea17c259621824286e96a18242c439427c82e50317a2c4628e51be1d622c568df1ca31491021c7940c3388b1be4285f9031fa3648286998a324970851161243d8df0851fa8386c8e20d62c4d51032b46296a8085f85c9a220e6085c94a1824e88395215a3648088b2d42e46888d20a16c608ad0ee364b108f10a354838e915a2747e9ea0a60e65686711e304c90eb08534c418db3143145c89f33411e2e45f91616c418c50a93a4294c1285090c10c91ca5a8f31d638c788628ad1d63444a9071421924e8912a42f45f8a9095304568f518a3984e8c52642f45a8bf142244808c118a3d45692e12a1c6568a91823fc5887d98a819961b214232c910ad33420a398bd304334698489822345b0c1196338668c140c19c32c859ca20a608cd2123e458952105304304cd0c11ec304ad2062a44c8509964e82f5050752fc6287f8fa2066e88d089182668b125cc3)
(br 79
(k 8 20 0x3e4748911063c47d8951422e4688749823b4254e114a19a6485a8a91f642c628e910b1225e84082f9d2254c11621821827494a1ea648488bd1625ca0a1e240c4285c9d236440ce115a334628f9152324fd0b507492e3645a97e3343542485d11e264748b12e4728798db10a284414428b519a3b48b08f1623b4eb1f66082e4c119a2d4ad0f514264a02162394838589e6334294c509d2d43e47b0a523c3eca91fa14a6f87e9921065e86f8eb05090623c319a61cc6c9030a111e3cc818f62f4ad08915a15a7685297a14a5f85f99a206508c53050909707b162818459fa2f4364388fd122384eb0b91fc424528b90fa1f25e8ad2a44246c8eb1c237c6e8fd18a0926493a0ca17c5888b212284254c51a21165e881304cb1030972945c88597e2d47d8ad0911823346897a17a2a4788c11032d4669421423e47b87697e758748431822f43389d32cc3)
(br 95
(k 9 18 0x9d10a13a698bd20613a5c89510105f32c6896a12a264858f50670de2d45893a132304659424584a8fd2b4304a919a08b26422c951521cc848a1182334568f615a1f6548b920e28422c658b51a62b42d4e31724c90100acf11ca4e8d118a588568a918a2e4848d1186528c91fcad1b222cb92a4244cd0a93042b4990ca1f67885c8c115a334a10a917232c5697a196254609070e62b4548489725a85086695a718284ef15a2f47d90935434c488ce789071821b422c851ba34441c7596a2a46496213a334608b517a2a4a50a50892d46c8cd2067f90e4a8cb20e2842145497a3d4196688f51425a858a0212a568548d12e420c2d47915a8185c9fe17242cdd0d116a08a728a917a34ca509d15a2a4529b618622c80885314314549924786c8b91f240c2e4bd1b61e6264344792c42f4a90bd0d12c45c9d2162162748a118a4e82284593a2a47d9fa1865a86d8950db3844890317a2125895a1161ec3586d90a1ccc10c31c62f45c8e90990ac848ed14a3ec548e11012b41ecef32c97)
(k 9 20 0x478f520220c7d85a8c117a2e49910e0b922c7a8dd1ee2d4728d129422c7a84796a4e81eced1aa3e48594216a116478d520a588ad0d517a374718fb1fa37c748c114a16a5885a8d917a548748778fb4045495a0d120cb90c10a118a568e90c52946c8f50ad3ec2a45288114222c749720a5142204609a63c44585689d20cbd0df0d32f4608d51e62b43145e9061064e9628483145c94a2641ec9d1d20c5284688b92f4284608752b4808f50c51ea1a41d4c91522e4b532c970c106994a488df206334244a10f70bd21c668e514a4e8418d910e3f821ca119a0564187b8832545296a0cb274609091a621c669623bca51ba2d44e90318a3e45e85aa0a3043145289d2c44c85c8953f40f13cca513232c6f9033946691608a2c44c8111ee4146688318a3a4334588e920a528478e31ea2646884193a32c2c4b914a1584e9f63843d4669424b84a82f9ee3a45890519a25c354254ed12e084718990fe3e4658560560567685f1eca908308f4246f90510e1d6548fd0cb2d4608cd2b4c3)))))))))))))

set_option maxHeartbeats 0 in
theorem closed104 : ClosedState 104 238 (Nat.shiftLeft 1 104, Nat.shiftLeft 1 133) :=
(br 100
(br 84
(k 7 17 0xce338ea35c7b88b1de284738f50cf15a638678c51625f8568cb19e1967e87e9ea1fa498a30bf284970619fa3745f84b99e2ac5184e9c614632cbb1dc214658f51ee24c508ab17631432ccf18e2c49f0598cf10525c6e95a3d4838bf3b40fa248ab16624c4189b0c72845688b2bc38c768ef17e37c7e8348913c4b70970af2cc398e319e31ca7)
(br 90
(k 7 15 0x378de7a8cf204458692b46f8378ad1dc3cc568e91be3e84d9fa16e4f84d89727429c7a89f1fa31c27cb70b737c9306f20a2124f8c51ea1ea4686b96e3f47190a0e936c31c8b16e2ac4d95e0ee20a318f31be3f45b97a0f7274568af16e33c5e99616e23432c9d0b727c368bd16633cbb)
(br 99
(k 7 19 0x3992a3f44b86d1f60df284738f715e13a838ff09d12e528ad1dc3744f8f716e1545783793a3fc890ad142264498fd0f92742845f1ea13a4f8bf0f72bc3d4ff0952dc8b15a1bce720613c2f8f51ca37c57837a0e3ec4a8bf073116224ff09b1f62bc4993a13e3fcf720439c3745c9fe30c22c5193a1863fc6f1051be1bc930a11324f85086b1665690a0e226c708818ff2643fd0716e33c91)
(k 9 25 0x9f1cc4c89b1fa0ad27c7e85998624c6589b0932dc27c5b8b33c485085126368618ab1662f45f86f96e1a6166354559ca5384f8b914e7e8cf24432c768cf0cb29c244bf13612626c5c8a717a2fcfd2743f43a85b9da1fa44837cfd24c428b114e14e7b8798b71d63f436a120f73cc778fd1be2fce50f716629c848728fd3cc5b92215627c6e8bd1e62fc7493a458eb17e2e43acbd3f40562a8953cc188588a51b4748b30fd1013ac7f95a17a424b70cf32c12630cfd0b63ac2946d0622cc659ee17a294618ab16e2cc1245e8e311a698bf1ee8185e8c52061726f8b31d22ac5b8bf2440fa5c8b71622f4368cb1d62cc5f8a51842dc528ad1092cc7f8cb1fa17a5c90a1962b45b8bf1e42b4798db1fe2646190119634c7c8e91da2fc33c5c8cb17e314618bd1d27e93a1fe2c4558cf17e1867e85f9be2646287e9727284288d15a2544c8df20216e718a51721661566297a1d27b8bf3c4970df0f11967b8bf16e186768f519e3742e4e70cf20a24cad05c9da77849a0e10a2c47b9aa212404354ed19e4e84e8ef1ee2b4a70f113a3544f8b319e41cc50b71da36c8086da0a3145987e94e5e8508778db25c34c9d18a20c448629660e64988191630c6d0cb20e2dc629560e5124758f10d31b4388c51ce2ac7a94a20a29c59899212314156248a1354314b719e4895e13a1dc5f8dd1723fc29c9b09b14e6f83e9621da374628bf28432c728fb1da3546293e1862f4af0dd2dc5985e8ef1962fc628b725c0fc4b8b733c2643d85e9d2354678b71f65597607739437c9711a1765b8d713a2fc1fa30cf72bc3dcf515a16e7187289d1aa2fc5d8e312a2b4a70a716e37c578579662b47198a1763c4848b718a2c4314f90c51c27e8f527c1242fc579e216e7c85d9ba0c67e8cb1ea5e87a87e9ca35c4b8b718a0be5289b33ca3))))
(br 94
(br 92
(k 8 17 0x558b11ec439b22645389b13a0562742dc910b740c214430e67e89313e12627c4d89d0b71cc7e9ee13a2b4538b704897e6f89f22c3dc6f8ad07d36422cbf0ad1e4384850930be22c9d13e10534c4d8cf12630c9125c25c458d90cf19624d093ac1c2698eb0973ec384dd08b122364bf0fb1e4414838fd2acaf10920e3dc7a8e70af25c6f8cf14e0f64f9e210e2dc2dc9b1fa2ac6599a12e2bc404a717e22c22c2f8971b64a8538b13545288190e0921acf50931625589f0f510e25ccd0d92dca3)
(br 82
(k 8 18 0x608af1b23c46e9030b33ac708cd04792a07a1ecad0661ba80a12808ad1ae27c828c31c2334738658eb4247f8a207d9b6578e920a40c21ccd07330434c6e90519a458568930f63347f19410e2b5032123043e46189b334ab07f0e61824583f873334758f128419e1ccf313624c4c8eb1a61d26587998612a8492e12e23c848e316626c658f528c32c518eb2fc0ec598ab0cb28c6d8110631e67d85f9264143ec5993e0f9202228e31264d8599091262ace11ae22cb5)
(br 102
(k 6 15 0x1053847893a2dc658bf0da05f254ab0ab1f4274718ab1022dc9b0ab19619636942156538c10ab16e30c5089f1c6598578b714e27c8089d20e304718f9166448408ab1ce13e5b85d89d2542dcb314e30c97)
(br 95
(k 7 15 0x789b21e21563c86b93a6f87d8db2065788184e91626c598f31a67584e84e9be1b6578eb116368cb0259be3ac3b8cb15e39c1ce1e93a3c4448fe698df12a1fa75875902364788ff2061166e84e94e1fa5b92e12623c6f8fd16e2126596a1b6354498ff1fa1343f5010c3254408b719e488538b31562bc6187592a1c4818cb16e26ca3)
(br 72
(k 8 19 0x7184b18637c3fcbb0ff0ec2b45f1fa35c25c559de4042d47f8a11562b4db0e31fa212808f928cd327cff1aa3ec258971ea1867085a9b61fe5584d9ce3e48092a10511c7f9ce1fc4d8c31de40c838d50ff1d4ab0af05f2ac7f8661ce21c479420fa1f244875076354478f21663c4838fd1aa38cb51741ea598fd13630c6e85a8af25c7f87f95640841d050fd3dc4f88718636c304750fb1c24b8828972142ec4f8ab3fc3f4808fb1fe628609012d4930ad1823d42aca31031a62cc970c1136509013b43e4508409ea2bc7085790320e5587a91e0e65a8818fd25c34c708d52062cc51a125b8cf)
(br 62
(k 8 16 0x2ac7f8f53c425c758d90e63c445a121161e24b8791961ccf709b1663c50339c678ab1ba32c698558cb42420633c719e24389b1865188487a9a61f6758838ff3c4034129ee364254248cb0c24b83f9ba5d8788970f21420ce4b8d72025d8e31f21861ea789461d24584d9b236867881a0a3ec658dd10e1ee6189b1662ec708ff2141fc3a8f319e404569820f719c3b87f0a11466e8658f525c3ccd70971368289f19e5a8628970ad4145a90108133c2b5091862acaf)
(br 52
(k 8 16 0x5d9090c1142568578b72544c8508b33d45389f0f126c2dc2b44c95e11a5385d93e1824d8539e220a1fca10a72d44722c828b313616a3b86c8b50f26b85690e14e4c8cf16e1f6478c308f13226c7595e1983985b8b31365a84d8da40422cd91863842850939c1e4398819160dd2ed090bb2063f47f058a121cc6e87a8fe2ecd30ff1fa37c8396a3043847c95e30cab0818960e47585d8ab16630c30cd53fc678538f71624084a8a219e5783aca73b42ec338d51362cc5689f2dc424788af3bc3cc5d8b71de4246d0ff26497)
(k 9 22 0x8f13e2ec6f8cb0df17613e7a8fd1da708619de212314828b52bc1c27e8bb1fe3c46c8b521c3d45b83993e1826e84ca0a13a2f8eb0db3c42ec551b228c2ec314931661d632c6093e1b624cb51621fe414b70f128d090ed089414af0f120a4d8c334c22c608b70a112a414b50b526c7086082dcb51cc368c310427c2647493a304551b20f127c568cf186848849071d618c4389b16e30ca339c27c2545b89308527c4c8a304b3c427d0534c3cc6d8e306d2dc518e11f67387585d9f64385188b0fe618828a10f539c7884126c3ec7c89b05a57822cad07b18227c5792a12a588538791d23e48d0da16a34ca305398632c5d8ea1c634c9d0d726432c6e8730ea2343b87f2121ba4a94212a2d4508f926c5511c3cc698568b14244e8b510529c34c6e8b51f63ac7393e20a21c4f8539ae5987a8fd2125184987989f374748b505f10e264f10933ecbb0d32062cc708fb1023b4af0f311628c3ccdd33c12c7688126c3d4849071fe3844386995e5b84f90914212a758cf16e2d48289b13265827c571ee3141d4629020f21d42b0f72644984c8933743dccb0652bcc325c8b0f22745d89f21228c6988390321c1e4699ea0f2364b50870f22d4e70fd1de7d8d70971760891941f8a71e240cfd16a8285d90305d37c1ecfd05d2b4518d520e0f2538cb1541127e8bb1a6374e10d90fe20e4e9861d66082cc65a123847f87f9e61668185da0a30c628e618240c4e8d726c1942c8fb1d61c2588f90fe204608dd2bcab))))))))
(br 98
(br 88
(k 7 17 0x10a3f4548c712e2943487aa122123d4cd1361ce3ec3587b1a638c558f216a334a30c74146183eca31c230c828ab18e13e28c41a1215a28ccd28434c7c8769d631c7f9051523ec930a315620c698c319a2dcaf06190a24cb3)
(br 82
(k 7 16 0x33c6d09e1f62498e338279b210c25c5b0ab12e309e63ec6c8598d33ac6d90520631c9110518e4246789f1be3aca90671062cc498991a65182b4671422a8848673341ec4f8831261265183d8a31263689708491a33c4f9426087c9011ce1f26c9030fb1b27a8669e233c28cc327430c708ed09e2fc7a8fb10e2dc3b4cd0fb41428ccf2bc31c738a11463d49b)
(br 83
(k 7 12 0x9b41c679d64142d4548eb36c3647595611a13c214671462fcf321c428d71564146c89b2ec771561324b8d520a3fc274b319e6184f8db0f32643c4c315631cd30971fe2cc6090514631c930c70232ec698c31465086789b1462ec1a4c30c334caf)
(k 9 23 0x4046190515633c2a46191e146768559123d8ab1860be2e837892146508b70c3384698448a91862dd0541c2dc618891524d8618bb1a63cc638ed1d6498305050d22ac798ed1d633c830d31d630c5b8c116a7c8828498c31a6508a90ad15227cd516a1d640c798ed2ac34c7593620c708559f23a8608b51c235428cc309f20233c6195a1c25d9f619e1aa5b85b93e16e618379560c1354750b720a3886790613a4983a89309b2dc3e8329052ac1f45690e1f64f8c33e43c4558fb0972847f8e120a39c669da71830c9f070926354890751345a90119e2a42a44890119e2d4830d31822ec2686f28415e838c72022ac9509318233cb72fc41c3d8ab1123ec608970ab1422a42ac9f0a31122845492e1fa498ad3b41b423ced1563045d0891462bc548e93547087a8ab3ac2b4254a310a334608b53e4ef0ab13627c668c712e13a5f9031b215a50838cc1156334798c310540cb709313e20c618b719e35420c9b1b2578498db1d62ac7196a408558d308725c364768e128c25c950819465f849936244304cd0c121233c9f0558931ea39c5f09a1c47090127420c498d3057304748f31465a827c829822fc569420a223c8389f1c235423cc30f126cbb0e30c12844996e4683c8728c125c7e8618bb3343045d8cd1542ec9b0971fa3546795a0f25b85d85d8d925c678fd182338334b72142dc558c313617e27cc119e5182488115a194838ff19e488518ad1762dc5598e11a30c419011762b4438ff2742ac4e88f1aa1de4f8f71ca3b48284b98231c838cf2a499021c9716a33c4f8ce31c5187f883099404d30559a63c50909b1b2234758ab206424cd0ad1a6364bb0911f63c43e49b09f2d4668eb3043cc6d87391a3844245a93e33c5489918641c6a93a10215a248cd2bcb3))))
(br 88
(br 90
(k 7 17 0x558ff2ec559aa19c6d8851ce33c2ed051b20ce3f44fa120ab424f90ff20a7486a8ff0e736c7186b1164144d82d8db2ecb709f3cc3ac698db02d1e6499011052ec3fc539568385b8709b633c818871563cc4f94608e33c4387492a1f447867942142668738ff1de20cab08716e33cbb0cf404cb)
(br 102
(k 7 19 0x5391a10e20c9f1071565482694215651871865214fb32ce30ab1b4578f71763b4838eb1ca4c84f88d1323dc7297214e16e7f8b90a727c599121424147d98e13e1967a8c710e4e8778a31ce2b439cb715216e578fd25c2bc828751662846594a0cb2742ac5b932235030e71b61ce4b8c31c2224384a50f7274394b31da4d8578728ed20a6988d0b31fc7f8519fa1fa4b8c70b32dc81)
(br 84
(k 7 16 0x40c8388712620e7387e96e17e618739b619e7b8ef04f17e2746787391e3d46a8df3cc20c4b8870fe23c5f9da1da4f85f8fb1ce7f84a8bf16620e6588396e1ee3d48f07f11e5283688d1e63745b9261fe4fa0a15e30c678cb26c34c7f8bf1ce3dca7)
(br 78
(k 7 17 0x7187a9f63ac558f31fe1c21fe5da0e7d8a51b63cc5c8ff202374ef1011fe394528e11ae3dc7f0fd2343f47b9361562bc6a8f540c7c85289718e618778e10f23f4468971563e4384af1421fa61a1212630c6b8eb10e36c0ac2f9e614a21c378db1ca8389f2fc21c528f32061e67d87095e26c7b85189b23421c638af2e4cf)
(k 9 22 0x15624c2e4b714e27c478848f537c2ac3944a8838fa2b452a1269a0a2fc728f516e36c678ed0cf3ec37c23cbf3f4424ef05ba063c81d4d91ae2cc679011da2dcff0b739c2dc679ee3f88385f8b70fe3d4364cf1a638c6aa060920f46f8ad20e7585b87f1f233c1e8da1842fc2fc9320630c3a4569428486c8839be3c85f8c30d2354508f53f48b04515a1d6508f512639c14a20c4c88a234234930a517224cad3642dc568f21862846d03ccbf41c7f8e320217e8485b9a62062fd051ce206679ca4b86587789935c4789f0d737c37c8708f1ae27c3f8df0ce758658df2fc3545699e20a3746996e15a7d82b48492608f1a4990d32844d85b8cf172819ee105172354759261267f8f51fa33c1e5031968397609922c3ac818b91422cc6b9a6142619070ed1ce3383f90341419cab0ed0ce3548297e0e14146188b2ec264478fd20e3dc4f8e613e33c414ef1ce37c8192e0e71f41867e92a41c529f610e0de4989911625c5b8a10a138425ccf1863698e1b24042ac6e88d14a818db1e63e434c52a120fa294c319e09b3dc758dd1f641ca10d514a29ccb28c404739051ba33c2e8f90dd19e12e1b44985f9762ac659aa8387d0bb1a635c6d85d9c61fc38c36a0631c31ce70b936432c7e8991aa7592a19e30c658db083196818e31b23dc7d94a57833c468873ec7585108725c3ec6520611a7b87b8fb12e3c8728fb12e2ec22cc70c73dc6b9421ca3b4d305b8f72e4fd0c70e940c458f91f6404698ed1de32c6d90739c25c5b8c71e632c2e424ce11fa1fc678b72ed0510920a3b4598f91fa38c4b9860a12ec718fb1f21c63eccf1ce34c33ceb18619e6d8cb2bc85)))))
(br 90
(br 103
(k 7 17 0x14e2fc8288a17228ccb09f2ac124b310622c114658b313e20c3f8b72847184488711628c4189f36c2ac6d8a71f227c40ca30a3206418bf0a732c3dc819661b6718561964142c88321229c738b92b4548538cb09d2ac32c8f1162fc4f8a31e41967f8f72ec2cc528e71f238cc7)
(k 9 21 0x1b21be808e31013d47e8ff14e1022fc20439c5132c7482e4e112e1446d8d93ec174288a73cc870658f321c690fd10321c21cff1e639475043902378598458cd1c6738568de16636453a0a1967987a8a71ee2ec718e91826d91a11a087214408cb40432cdd1522ec1bc6d8fb38c748af35415c468751fa38c709051f22bc21c428a119617e53821c9717e29c6f15e6a87987990e2a4508af1a436c658d314629c709051e23e4810cb1c634c6d8bb16614e379fe839ea39c1b4690ea20426c8d1de11e234e508d3841d4708fa19631c9d0c119625c7c8a71a641cbf0e720e568789fa1ce40c5f8691ee3f43850920e578538e315e39c4d875a0628c3a50918e10e2e4cb1f62025f83a9766a8848cb14e26c5786c97e2125d87e8bf15e819b64984d8fb17e35c29ce90f31660d5050518f33ed090b9176424ef0e91f6354808f51b660826cad1462ec6d8d517e3ccdd27c29c718d91ee3947484b8b31c629cf30bf4043cc809fe1b6234114bf1f61fc578e118c28c5786688a2fc6f0d51b60f3364890e929c3f87f9f639c1149d0f73843cc51a02438438a315e3d4808bf24c20a424f30f32cc518609b616628c6e9f61e66693e1ae39c3ec9f19a21c7198e5285287887da126a8cd0ea3847e86a9761c24086d94e103384950bb1b239cff0ad20e3347f9f217629d050ff1b6354738ef19a364cb2ac3a43a4a71361ce294799ae37429c5d8d92063e47195614a26c8707f91214a8188132c1c2174e31032044685394a32c8f04f94a11e658e12022062c8770d61826b87b9363a8478d72fc35c364a517e32c424e71ee508568cb1221dc578a514e156498a30cb1e63fc6c90e1c4334478ff2243cc658a32845fa0e1ee1a432c47a0e3e4708478af38c2b49b08f15a3a8658f9234364bf25cb7))
(br 86
(k 9 21 0x5785d8828bb334659c215e07921ccb18e1de5c9aa19619a70a0210309732c608bb1fa808d71d23542050736c32c518a70b91013b47097635c829090df0e53bcc11d2468659090ff2ec4d8eb1ae38c808c115e1ce749261f2334498d71361727e8af1f6404829724144d8e31de3647d8a11da384669761726d8578ed19a3bc638dd32c9906a9da3fc3fcf71822bc3fc438d519a374738af2743ac608fe20a3b48f07719639c57a02105304408b91da354a70ed0ee2ec508d515e24c21cf73c41d6428af142639861b6404638ff2123843fc2bd011ba6587f9f61462743dceb1821f6578579ba31c5098619619629cff0cb30c7999a4f86c8a71aa01a364364a332c2e49318230c0ee38d051aa2347097613230c738d531cab0b921229c6c8848f1146414cd0d924c29c6da021a629c7195e1b27683b5052020fe579091566087b8a707a1a62bc458851843f88099a28cc30e31363ac658829da28c6a8d30af142618509ce2acc729418e35cab0871ce3dc729f61f426d0113e1ce838728fb1ce3e4af0ed1e63ec819012443fc6b94a156294728f71fe41c414d3152668528e53843044286e8e531c548cd30c1027089f11a2a5092cc0ae738738fe18e7186b0ea29c5d85d8c70ee29c659fe1fe2ec619da16636c6b94210e2cc2cd0919a2e4618e108f29c40c63932284f70dd12e294618db1f238c659de0e532c618438993dc7c8e31663642ec2ea060ce37c3095649840c558e31722a47c8d90ed0ee2c83ba0a0ee6b8819161424981a206152828f91c22e4fd0cd15259a0e5b850863a0e18e618ab0c739c4d8a510916e3f4618a93dc14a508e7206798848c319610a184848a52bc294c109925c35cd90c316638c7993a2a4fb0ed0f33046f8539fa12e818c72e4cf)
(br 82
(k 9 24 0x2ac82956354c71d615e31d070e14247b8cd202156334a90cb27c3ec5492620615e548d71d241ce7073152798ff1b620e1da798610fe15e718838ed10142466830a0a28d030ed3fc40c548ff19a658849011fe3a96e1fe3643fc769e60e91fc5189511a1466e8af19a8184c92604d3cc6690541c1b6818ff1d6334518994040e62dcd91c624c750cb1464e83184a93227c6b8799460fe748828ea7b8638eb19a5098611e1861c441a0a1b224c638af254284cd10112a398639ee1ca3b49b0f928c2847690513630c518f313a4f8738e50e727c768ab32cc1021ccb15e3544d8f11d64e8b71da122618931b641480876a0e1527f8808a91fe4497e1d21867b8788f72bc3dceb0e92ac6d8e70c33cc7a86696e2124147b8eb1e241c174e519a3e43e4f313a608668c72fc2dc61a0209330c658b71ca7f94e1be2a4658749051462fc65982146578c70619962bc508db152374639ee10e35c799f6678848f920a24c7188703b45f2dd031d62064787c94e1426386d95e3ec6785797e0a320c748bf0a70fe668669b61e280a0e1054247993e13a0e66686688493e3f8f11523acff08d19e3c43ec831a63646d87093e0e9132419867b96611636c3984f8cf20a6086e87f9da8186e9a60ba40c4a9be19e36c8493a1ca2a46f97e19e3846b8df17e6384a8f33ac1ce6089708540c7a8df1aa7b86a8dd0611124786f13e2fc5589328cb9)
(br 80
(k 9 21 0x1da354829de30c708af19616e33c848af1a6384f716613a1f44a8d51da3d4828ef2fc1de608b317636c7b8811c22acd709b31c2ec79846a12384658ef37c304618cf1de2ace30bf3ac3045b8c318e2cce70b704f996638d71da17631d0509738c748828c71da598f50c71663bc6b9521ca3cccf05d0f51565d8f7196254828e9304ff0c715e32c768f71523cc3cccf0f32cc3b4638cf2fcfb04195e36c364b70ea146598d71220ab1ac828a319e6384686d9563ac598cf0f928cc10a31527985387e93a10e7590905f20a3bca918e28c578cf0a33ccc30e509530414e3f93a2446397e8387e8a31523847c8ab1aa21c598e71ae1668386a8990d93bc4797e19e4146a8ef12a618df0cf17e2bc4289511e424828559ea608618d50c32044986b9fe2544c8bb31c39426ced18e2bc6f8f70e715431cff0e51be3690506d1da4284d9053f435c728bf0ba3f4f52dd030f30af1762cc709da1324384e9561d24f8578829563ec4f9b6132738418cb14e3b4778bb30ccd)
(br 78
(k 9 21 0x28c7c8db0db3046a8c30f931c5f8cb394c1334cd14e658d51d231c3d4af1664040cb304f51d2404bf39c36c808a91462bc748ab212384df04f84d99a609091aa1f2618bf10e3a4559d61c637ccf0e119e36cfd07383a9965c84c95e11a264bf0cb30c5d8931567785d8f91561ea5f8548bb1de6586099e2cc16621cf50a33bc4f8d70bf10e1e4cf12e5c9e618618e36ccb1d23cc678bb09928c6a9ee126126608cf1ee27c5186798e36c33caf0db2cc3b4c30af39c1ce519f21e638431c678ea3b47c8db2e4fb0578ab0e537ccb1ea16630ccf1f218633c8084686519e264a90872acbf1c61ce30c6599a11a39c7085f8ea0ea678659861c2499721ea2ac5c982818234619963a4254c11c6404334a90ab1ce394669011b61962047a93e598468f313e4044389b19a3047d97211a36c32c9f10e33c61861897354559767f86195e2ac488e919a31c1f8570de1eced1b610e30ca90af39c30cf90bf3042acf30c73fc2646d8ab11e538808f30f33545f8c30a718e668799ea59836cd511a3fc3fcc32ed07)
(br 84
(k 9 20 0xe10bf3cc728ed0c130c424818af1da6a8468e124cfb1033544c88713e2dc414e315617e2ec609e66f86f8a70bb3cc708ed17e30ceb0d71f66382e4618d515e35c71a061162062f87515e8486f8c141423c4687d32c38c598b917e36421cc715e7d829cc118e4f9ce1ce0d5146819052e46d90917611a2643a98218e6188296e1822dc5f8c33ccef0ed0b32e46b87115e2dc658a733c2dc234cb0872121d44f9721667585c8469666187584f9f635c5b8c3172608658b733cf70691c236c6a88299e2fc7d8771b2077374ab0b32027385d8fb2027a83f4bb17e3a46085d96e468414bb1563ec4c8b320211a2ccc118e4985d8bf18e4f9fe20a1123d8c11663b47089918e0d62ec4a9561da3f4750ab21c1fe3b4799051724988295e5b8738af32c2145386c91e264cf0930932ec24cc108f3cc24c728f52ac2ac598d72dc6c9031ce32c8d08d0eb3b48285c9fa0ea679861c21fc1b4e708d30c6f88f19e51a0e11a2cc558598ab18e304c31ba3fc2ac469011fe7082cc7512a384db0af196056598c71fe3845596e17e1d4658ab27c36c5589b16e245050c11fe25c2bcc7264cd)
(br 102
(k 8 18 0x5c8870b90b932c5f8e31f24f9ea2147c8d71d21e43a8fb1864d827cb91f42cc738b71b6448539561822ec358c30fe29c7c8e328c70838cab186083214b308530440cbf1c209f304bb073982538fb0c128c910bf0cb29c2dc29c673647b8559c60c63dcc30e71862acaf02b02b27c448452e419c818cb0a7206578bb31c990e70bb26c3b427d011763a4b71f24242ecbf0bb30c7085f8bb28c3ac718b929c41c658c30ee59883829ccb166718f5176304518b72ac8d0cb1011da264b71d23643b4799760812dc5d8871f24f8c70cb2fc8184c81590e3e46588198e5784f87996e1823a8639325c86086194631c27cb91c23e86c8cb0eb29c5d9091b6558558c13ec95)
(br 92
(k 9 18 0x1be1463545b95e14613225c5d8579221e4d5099093122578791121ba244ef195070539221545d82644d9032022044f9222e8793fc1c42fc838912045b8b30bf1124d85d95604a04a7786a9761749909115e26c558df18e39c678f216e22c7387a9327f8da16e20441cab0f718e3c8638ed0aa538638ff1ea32c7393e1ca126458c70932ec3d4f12647508727c579ca37c3dc579fa15e828750df3543f4818c320a424970972fc36c7b8e3196364808b341c264708c331c27ccf0911de34c4f8990ed2bcd70931327f8fa16e2cc6f8a714625c30c7f89314e4144b91e1ee37c4b89314e378d70c705f3dc828df1fe3e8498e11b62dc2dcd718e1092cc7b9ce5784c8db20a21c738810ea2dc4d99e4287a8dd1aa25c6c8fd19e116424df04ba123f45988b214768808cf1da3f4828cb1b2608348791a6424608ab12e5d85387f90a35c848e715625ceb09b20a33c4ba06468424af1ca3e4415030ea12240c26c4895e3aced08495e3587387e95e2dc6b9122024284f8af2127188392e09938c4f9be15e214930bf15e35cbb09b1461ce5789f1863ac8485b8c320a27c973dc196708b731c95)
(k 9 18 0x4b96e2ec3aca717e2ac1be558cf1f22fc3dce70752dc598598bb0af33c33ced0cf36c394a718e12a1763685511a55a0e4c815e6588397e4c84c9762ac7d036cb71568384a9962fc6f8b31021327b9e61e62ec618cb0a71964a8b72142dc41c578bb16e4c8cf0953dc264e705d9324691220e2fc7988d1462062bc778952ac4f8b33ec2dc658c71861322ccbf11a4244f8a71122ecff05d8b71c640476a0e3bc41cf71f62cc678c71861327f92220e738ef20e558d70ef1ec1ce3a96e3dc6189f19e15612630ca73fc29c24cd516e0ca4b89b0cf2bc41c7b8bf1f42dc7516618e29c498cf2ac34c7793e409563bc5190714e2cc2449f1360fa578cf10735c2dcff09f1fa3bcf722439c5b8d71ee0d71227f86591e33c578ca0833544d10515628c7b8f51ca2dc36cef1b42443fcab1ae3d45d83993e3ac39cc31d431c598ff18626c124af1f4990718599fe3dc931da414658ef19e40c6c8d723441c264b717627c8484f9ae3d4758618828c71ee4f8b719e5386d8e718e30c838cf2bc850428c30d33d4b71fe3ac74830c9f1fe13e7e8bf29c8184f8b712630c5f8c72bc7986d8d51e63e4a3254c1)))))))))))))

set_option maxHeartbeats 0 in
theorem closed105 : ClosedState 105 238 (Nat.shiftLeft 1 105, Nat.shiftLeft 1 132) :=
(br 97
(br 83
(k 8 19 0x5b8ed3dc8915619440862a0e102578838a31e62b4c709d18e2b4b90b118e324559de0f51ba568a316e6685084a98e2e4738f51da404558d923c204758f90e62546e97e2bd070af3cc768891724047a8579f220e5f8728c73bc3e44499a1766e8838c5152759aa20e13a5c8a916215e628ed17e788478af0a917e8386f1ee1fc3449d1464b87387c93a2647889f1263ac6a87a99a2dc58881a0e6082ac4c9f23cc508e71ee364274498cd15e3947b89f40c2fc579e20767a8739725285089718e20e549031b2334124518c1274cf)
(br 95
(k 7 17 0x9f264284d915206b2a44c93a1425c8d10850b72742a8f12c42a46887b132284a50a115215e27ca50fe264568708d52542e4b10a90e627c3f88b12a23c6893a3893a41c5e8629a23e424d011de38426cf71f61aa274ed0bd20e3ec5a8ad1ac25c5c9621d23c4508b12942c43d84a9722947c8fb1fc7905a9261266c8528b91ac3f8a913214228c9d0a53a45888395a4082645e97218a4b8eb08b23c4e8f114a1d63ec7b8f32dc2947d94233c91)
(br 92
(k 7 18 0xb137c4a8bb1ee3bc809762047b84da020ee1386b86222c778951fc2548f1a21ba638a90b11522ec7b8d118e4e841c851263d44e8de1ca3746a8fd1ea23c6395a0fe23c7e81dcdf11e4047b8ff22c1fcf50d52ac3947a9361624b8488ad1568297a10e2c4cf)
(k 9 24 0x5e8f116216a3242745597a2c4768a914a6b82bc529fe358418a51de15283841a023d47d8ff1327c8738428ee748589d228d0519e3fc608819aa3845b8db0c11322dc7b9011fe7383a4ef14a7c86ba0e1ee3fc5e8cf15e3bc5b8d53d42bcfb19a20613e33cf31d636c33ced10514a35c3047a97a334ff0ed16227c5e9de6e91214a2746c87797631c3b4db0c71f2708488a53a43a4cf0b51ba0fe4e8d919e2ecff0ef39c2ec839e62023044c8fb1ce5e91e1ea3cc238419322f4808ab0bd126404578871ac2bc7f8ee1c2304459011562ec8f0579e61e6528b13742ec748f941c324588d520227c3b8871012bc2bca908b31cef0ef1f23d4fb2542c43dcb50bb3a47f8cf13e10a3a4ab2023ec214a30f92a423c4e97a20e304a50953342645e90119a3a4649ea0851265a87e9922ec668cf17a2c4529de4d8418ed0cf2c419c691d63546b9070b124c3b47290a1264c8828ed18e33ca90d711e33c5497619a414709ee1da33c35ca927c3d4608639523944f8ab0a93547097a15233c204fb0e12f4528c92bcad05d0b53b4404bd1aa3ac5b8c70fd1f24e85e8f927c2d45e89d3ec3eccf0cf2bc39c5a8d51f631c528cf3a41ae7d85298e3c42f4fd16e2ec4995a1b625421d0115a294cd0bb1012a42946796a1d6294cd0d5156274c90fd2c4334bd3bca105d15a36c7c8bd1422448084d9320ba6b8809f615e2ac5e85e9364a8b10990fb2f4588f924c1f24389715a20a45891324264568f11923e4798e920c41c4185f1d23cc4f8d71365298a1923fc6e8fb1f23dc728f10dd15e3c4548cd1ca28c5594a15a3a4729072043b47288f15a4e8479d614a35c7d87709d41c5b8dd31c3cc7c8bd304d1))))
(br 91
(br 95
(k 8 20 0x16a828c119e3cc9d0f12b45282e8ad14a234b90910d25887b95216615a818ff0d123c798f21664a8818e91622e42c47c8c11d26c8fa1522b45a9c211a35c548790e22d4a31030ff2a4588549f61fe1147d8e13042c41d86b2e44890a0fa2a4709011725e8348438fa1525a8d11723fccb0d91a21c26085a9f21f23c8e915a0c6344b909132c3dc7d905206254689624987c8cb1f61267f8950ff3ac3acad1d23cc5c932097182808730fb132598e9146294244cb0c1344a1)
(br 83
(k 7 19 0xf31ee658e31da3c47e8db3645686b96a334648b316228449a061c61f2528b33ec3847aa023747583245a93e38c374ad0e32ac7384c91a0a938cb11e28286487099a28c7289d1761ee488709e219654a0e1da3e44f8d71923642250320a2d4c10ad2022062cd0520e3343e4c92e424c608b12060aa40c891921825087095a364cf07e9c6304528f71be18266833889126144ab0c114a3d4548c91664885595a19a2a4458a52e4d1)
(br 104
(k 7 17 0xff17a10632c7f8bd29427cb119228c3d4648a131c8287989112a414f90951222b45189f0fd4146e9c6448d27a8e91ba1d2828a91fe2947c8c908932c22cad0c931cab052906254448f930438c24c458730ee5e8a5196116648751ca3dc21c579625c86588d16a3e45e8b90bb2ac3fc9f0f92442345c8e920638c6c8a94143a44f8c112a1fca50ed2b48f09f0e52345e8588a51ee3687499a1ca56866a022a4b3)
(br 101
(k 7 18 0x89274668a918e1f65e89f1ae1ea2acf70fb2065281a364548ab1662f4708c920a35c4595a14a13a788cd16a3e4649fe2643b4719621ee394668a91f22d44c8bd09d2c4f30c71e63344f8f90cd2c46489939c3344e8c71ce3e47a8bd10e2944c9721e62f4274a910e31c728f709f1ca3d87b8fb1da2f45d8791c23247295a2c4a1)
(br 89
(k 8 19 0x3044e8a1152354568e1112334a314227c4189d0ff25c3048d03c9fa4887509d1522350537c8d1d636c3884694227c2c49108f11a3a8488f6254668a6156254478a912e838818a121cbd1da2b47a9031222947f8a90ff1ee2a47e9ba20e758e90e933440c668bd404611071722144048297a3a4334cf2063d46f0f520633cc9091172384528cd08d1527f87f88521c2a4d70b13243d4eb22c17a304729c2324828649221ee2f8839d617a41c5894a21cfb056a0a2945e90117232499)
(k 9 23 0x6093a1c476901116192718f11562f427cff0e3105384738c919e35433c548c91d27d8db09d12e404ed0639fe3a4f50ff3cc1ae324e31824047b87fa0e7c8fa20a1327f87c8b11b26e84c9ce36c3fccf0cf20e1f27f87c9f616a608c92023e86b8f911a7a87f8f93cc39c4c8a53a4830ff1aa3a4528e11da2f44f8cd1b62c4798668ff20c3d4758ff3ec3847f8419f227c588c117614a669ba1c63fc5e8eb20e334e7224134808c72062027f8290f91ce3fc265050f9324838e21f241c808e71fe3b4294fb09f3d47d08333c448db0d70892ec7289f19a6e87087c8d9152224dd20279827cb51222a47b90313a01a668a53a48f0f109d3043248f0e72ad0714a264728a91be2d4588f71fa2f43550107720e609c636c2f4f318e202414648d51fa3dc224cd14a15e759d20ee24c748db18e2f4fb0910b5304448609322945788d0993c4414e91927a92a1064043a48f1ea1ba528fd1013ec6b84045d12a1fa6b8ed0f236c6f8f70f73747d8cf2f43ec5890319e2ecc928407608c4a88d1ae8383d9c220e3b81d8a31032ac384231165e8838f73e408ca506790341c7c87712e294828a62023dc528f920a3585e9321b60d6548c714a1ea5e8e11ca2446b89923c41c0ec4c89d4145284897a394748c738c3e4678e71aa3d4839921ee39c7990307741c6b8e32c4b906c8be1b27090719227c3248b0851c2478394b91ac20e459521527d8708c91724c8838ab103414708819921924787090511623c6e9327887f9070f22a4649061fe2e4829071521aa789260cf294708c92c4ad))))))
(br 103
(br 83
(k 7 14 0x20e334334a505d274628f30df0f13cc7e97213e3cc890bf19a3cca109b32437c4685795241c5289f17e7482a433a0e58870857903324448d91523cc184e91de568508509923cc628f1162334768ad28c428be18c7e85b192124718cd20637c508798811f2334930c923cc1)
(k 9 26 0x788c10c1294668ff1071f23c8af0db2c42947f912146648294fd2cc3a8609621ea182779052b428c808c12f49b0429362b4af050912214578d92ac2b4bb0c11662b48f0c115a498c21822cc870e910e25c7e8c115a5c9030cd1722f4608ad3cc3244b89d0931ea5286497a4042b4a306094a3249f0c12ac7c8408f31f24045d95e1ea3847c9032cc2344789710e274b937c3fc5297e19a13627c598a52ec638e318a10a5885987b0b13cc6f95e0852c4a109b1062047782c4892946486c982568508db1fe5f9f618a23c668df1762fc5c8c10c1172498891f62ac1c66f8fb11e4b8578b91763245e8fd089334154c126c38c748b90b93047784397e1927d87898a1fa598558b315e2e4df2746f0ad14a1425c90115620e172639032c441ccd0a51361e66e8ad1b22e4af05c9e2404bd0b90d92b4c909b0772fc558db11223c808ef0c7136568b93042b4528ab0c923c839be13e18e588bf3ec7d0f31aa314518c90c9176294519820932ec2149b1922747b8f518e3145187097e568528ff1923d4bd3b441c41ca30ae1dc1dc9b09b3dc2b44d8f727c1ec568dd31c41cab0af1d63fc6498a1f23b4798ff1b23c4748e11d64b8508eb1c22bc588c920a438798719922b4728dd1d2478628891e623c578ff29441c3a87f94a5d841c9b1fe3bc758f11565c8214af1b2284294768853543648f2cc314528608be334bf2a42ac3f4bb18e18a838809722f43144d8712c4284758ff14a2a47a8f918e798cd0c520e1ec5497e1de3ac1aa2c4771be5c8ed1ea294669d218a3bc838c70c5294558f516617a7f85097e334a322c1f26f8b90df2ec388a10e517e20c354549766c827cd91f220c5090a1c6588598a11622bd010dd16623c418598eb284284d90d91c4224598a140438cb10eb31422cbf28c2ccc90c91562a45c8ed1422ecad0399563e421ca3304b5))
(br 95
(br 94
(k 6 14 0x3589215a5889d0fe3142c4708f138c2d5010ad0fd2e4628ff13e1ec809161622e4930e51be3ec5a89932c3d47b879a02314a10b113a18a508df14a5484f99a0b923c3f4a31ba3cc528ff20e32cd1)
(k 9 21 0x10e404688e50e51ec37843a0e15a5984398e20e254508ad0d92e4182508b90de3fd01087314d50af1422a4598ad16a5c8d51823144b8bb1661da578779521ea5a8f90c118a5090e0a13b4568b520e3143f8a73ec2bc548b515a3d9b60ad1823fc688dd18a6d8e31461b62ec728c72063bc7f8c53ec7b86d8ad0711ec7f8a11a215e3d4a33b43e43f87f9da35c638c514e3dcf3234a11823a4568d71963d45c8c70db41c828458951073947d8c71b66a82d4b913a2b47c8c518e7785089d172688569fe1a2206568ff19a374374c50f92d4ed0d518e304628ff12e26c838b91762bc569e6498458459aa20e6c8569fe2a43fcc70d527421cb30bb1b2828498bb18e708438ff19a26c74891152304c50f11961ba364ff1f63842ec7d92a1427a8e90eb18e2ccad3b42ec7c8cd1ba2a43e4c53cc990b31da0fa5c8a11f6254568578568fe24441897136748991160e11f45c8b320a35c4d8459322547b8de20236cdd0dd20e1943e8fb0e23b4748ef1e6284871031ee2063cc711f61ee385070fb30429c7d9b61722544590a1e66586095a498498db2d44047c89b1422bcc509d1d22cc638f334422ca92c416a818d10e11e6608dd1f21f2518ad0ad32c264508f529c628568c51ca4047c8f73a41a2629031e22a4304bb0a12cc758a71f232cfb0a91a2264cd07498a284708911ee274669c618a2d4748cd1f22a4808f13bc36c2145395a20a4e895202314274c71221825a8639a25893e1620f72845c94e3cc788fd04d0633f44e89318e27c7d0f336c3e4568a116236c7e8eb1e21e46e9da0fa3b4ff0f90b91967789d1e63fc990db1422d4b30b111e264798b337c0a33e4c11aa36c488b10933f4838ff15e6283a45193a2cc6385712636c628b51ba29c588ff172688578cb2a4a5))
(br 99
(k 9 23 0x758d70d11073144e8274a532cab0fd1963547c8f31d25088f06a94a3ac6d8f30a11d2628ef20e1ae6886593a5387983389f2ac748eb10e4c84685594228cc90dd1121424684c9fa3b41b4a50d123c41cef0ff1ca26c6b93a598529051da3547087498a224688950c5142324828db0eb2944a87a1422946489506d344629ca0da2547490720a3146d8c91e20c86d89513212a3a4a1032324250c51420b2688d71f2404264e11924e9032bc931c238c348e91012ac7a8871062cc5089b0fb3246b84c8fb18a3544d93e1ae538768ef0e73244f8db294c10871ae264658d520e0ea2347d8d714a41c688c528c344c905f14636c649560ea3ece90cb1de35c5386a91e3fc629e604f1d41d4c11fe23c1d4a32543ec5589313e1823a4799ce13e62942548528579461527f880926394384a11ee35c2a5050a11fe648608f11ca1324a8a31ee3249f06e9b627c4a8c92acbd09f1d21f6438950e91f6418f905389d13227c4a8e1142748509f21427d8438932a43e4c13cc224608ab17a4147083e9523d440a020d1274539925a8388eb166324378d107f1a432c468fb21c3449d06485d27c4e94208332c4a8891ce7783a4d72023447d0b31423445390720236ce10931a241c6589d0fe3bca505f1e63a44c8d50ea32c3eca11d61f6788c52065786b97a588234ed0f52f44c8db192354688468a139c36cdd0cb152828264e91ea3744f8e720a2c4648649563443e8ef3ac284608b11a212e788689923ac4c94a0ea2846889d2065782cc579323b4518ab1a27f83d8bd1051fe4f8db1921927386c8a12ac2ccc526c3d4748249822841d450952344b52b4404498ef0f7146528ad0f71d6384538d12c421c4b8eb11a1ec4988f1f212679a0a1366d8658a32062b4bd0f920a36c6e96a0a32f4ff0af10e23c4c8e916a2546d8ad324b9)
(br 87
(br 94
(k 7 21 0x75a022b424c688ab1c23ec3445d95a3fc124993f46e87e9da0be0be6c8b10890cc4c8a93cc3f42cc68a022146f8b109b2e4649461b2324489a23247f94637c2344d9723843443e8e1172568488bb1c26e84088d12a5983189329400e26c588924b82c4fd27441c688b91c225c328a51ec204819aa0df124819e60922e47f932788729013342c4788c909d1665c8db0b91f427cd10d14042b4428f32022649541423c6f8a3122354b5)
(k 9 23 0xd50f621cc51263e47683acd51ba3ec808ff1da598e11b61f641c629a21664149f0b32643146b827cad3847c8e320e1723fcd50d73a4768ef0ed20a8087f8ef264cb10115241c40887056a0e3f47791a314508688ff12a4f818475264196628468c515a838f510741437501086488628b91fe3bc568d140c3ec808db10221c7788d12635c4c93a5da0e21c3a4991723146587c9ae10e718ff1ba1c62a45389b3d42647c9f63443b4548d11ce7085c9b61f2384549261fe384478b911a32c83a021024047c8f5132102778e31521966893e6683b4e91ca1d45384d98a1da3585389f1fe7a87a8839666c8568cd1425486d8a71ce3fc214b313e36454a021054047684d98a394f10b913e314a30b90c5274508429226886282f8c5274768d91421423a8738ad29c8305f20e1ec6889f12e5d82842b21cc90739e23247687d8991da2a4688d7192658438d11fe708539ea15a32c7e8f520e5d84f8d13e43947c8ed0ef27c6499a52833501172264498e31b21ea688ed1ba0b91a22a505192628769e637c7e8368448ed2946b8e10fa658034cd1ba3146c8ed1e23943343e85d1843146893a1e68184991a2447e976559ca3c46d8fb11a364708d5055a0e5c86a8b93243449d1d21a23ec74a0a3746586494a3ac2ec648a31d232cd7107107344648e939c3ac7e8f1314404404a31966686a9e65887f8689ea3bc344fb20e2643a8ab0d120635c4193a32420e7c8e32c47989f18a18a2542b4d10b129d050b915612a5889f1ce14e648ff1e6126162688e11723249d404284808f919236c709da1d239c588db1f200e1b4404e91f2248838c91f27a89f041c9d0646a8b911e29d0505619239c798f92023a48289f28c414738a51022ac6d8b1058a0e7c84099227c4f0751ae2ac528831623245689f1cc768e1364162414808f5192384498d11f241c7180e2141e6538db1fe254358fb1263447c858a0e38c25244b5))
(br 83
(k 9 22 0xab0ab3347d9011a21aa0cd3e4ab10738432d050d53cc3447994a20e6d89f1da5a8458cb1263446d8f31f6364529ea1ee7e8f110119216a65a0619a354708991da3248286f1b637c1522686d13a3b47e8df39c39c8392a1ce8186c9de5989d39c4c8ab0fa254838d504d8be6684f94a37439c6889f3f4156738f91aa32427ca51b21964d8e30e741c2b0e71fa354838cd24c39c0acd91c6778749052d41e2136778e30ac598f91a2769821aa20e738fb0ea3243848105726439c6f0c12062d46d85a9d22946e81592a35c6690e0f540c808658fa1326682f9824f87b8df20e35c6690513a2d44695612232c669a25d8768549aa3443ac559d2364728468758d72acf10970b52ac6b9071a23c459a020e7304264ab414c50ef1a236c6a8e520e2d40967a86f1f62646a89d13e344558d93245d86a8fb1ee39c689961767686498a099192658659763a4688c51828295a1fa1de354cd1ae2d47d8499e23146487e9a236c728648d13b42d4658991d6334609f21a23b4ad07d1072542acc50b3196448ad0fd345050cd0dd414e10b512238475a0258839cfd20211e5a8dd0de2a4758d10d135c1e4ef08508517c6ea0e10a40cf106a8be3c4c50d1334214818e72b4404688d94143cc738d51a24984289319a2a424cd50bb1e63bcfd1ce2841fc4e8df384f90e106c84a1b437ca921c6a9010b341c648a53d4b9)
(br 81
(k 9 22 0x7597a3b46a8ef1b6314669071071d63fce532c588a112a2943fcdd0ed1c622c6f95a1fe59872a0e3245c8c51a27882cccb1922a4498d11b62d4588c51ca7d8548ed15641cf70d1172334768a50ed2d4568e51b63243447297a1a2608304ed1c63647b90715236c5e9de1963bc6d8ff1ca384788d9182354344cd2acf504d11a27c778d519a3146e87d0c53b4e90c5172334f30b90e502b3d41fe768ee1724e82f8fe5e89f0873446f8fb07a97a3546f8a91ba3b4b30a91da1525e8b91c2344cd0ed12e2f4c50930b22a45e8d112a27c628dd2d43343bcd516a27c798ed1a22f4c10eb12e334708f716a27c798d12c5010738739da2d44b8950ef354c10ff2ac7b8d70b529436c4c8931c62547b8f11828385a9ba0cd1a2769623941741fc768fa3944e89f19a6283445899a5984e8cd18a649f220e16a2a4b91c62b46c8b31ce1722a47d8db1f24989f09d1b26486c8ad0ef1623c8b5099394548cd32c3e47a8cb3041266685f0931fc2d8c913a41c4f8d91ee1de3dccb1be62a0a1ee1ee1ca334ab1da3447d99641c568689923cc274404e51e6196588659de1a26c85092a5c8528b91de3344f90707f35c1fc971266285c87387f3ac528f51fe1be2c4cd1321fe194970df18a6485688b234334d12f4fd)
(br 79
(k 9 30 0x5d8670ee708d918a2c44a8d51c6324fb16a35c7397a18a7485a9de196344cd0fb1de758528bd1562cc5a8a91322b46b9fe2061962d4a5074a0666889106384758bd15235c688ff1927685e8cd1821827d8d11622b46b8c51567985d8b517a324628ab1d6284548d93dc2ec628c93942f43b41fcbd176658649a212e2f46d8850ce3cc6f8d11ee254728b12b4354c10fb1fe32c7b8df2ccf10a114a2cc5a8d92061e63fcbd0658952ec688ef1b235c5a982324f50818cd2ec6f8749a23cc6485585899a284758c91e218a5d9967c83a4cd16a1662d4c90a919a658658b512e818d908911e344599761de09a1422b99a2445a8d11ae60a02196274788a51923a4808d90f90a5324488d11d26282943a8d532c8087c9921f2628fb1323a44a8d11b2384b10528e11fe1bc7f05e15c4b8eb1ce3dc718f51ae3944c8fb18a5984986d1323d42b8a12022cc558b10ad1624a84c8a11fc35cd1304304628fb1ea1ea778629fe1fe688809ee142649767e840cb11fe2b45982ac5690a32cc90ef2d46c82449d156628748ad16636c548df18a344808f5192608599ee1e215a6b8cb1a23d46087a9921f4304912f505)
(br 85
(k 9 25 0xf732c404c5182344708f10c53cc314c90e91c25d83245d8df354a50e12024a8598cb1a25683c4d52f46b8818568c11967f8629013dc3dcbb0cb35c25c7b8951aa2ecdf0b917632c6a91e12a689ba0954043545d9d23e44c8c51a266822d011f2334b5101176314668628bb2c459835ce918a284438ad32c25cc908b1963e4b53940ae21c9117a3c46d90118a2d4758688e92067386f92a3946b8808c11ca25cb10c13fc2c46b9ee142254478d12ec25c609927686a87ba0e1322d4cb0bb1d2608749b61b2568609a20f2224838a92f438c788b50d63946c966206344318d51f22ec5a8f7132669ea1c62ec5e8839030ff2f48b0bb1f441c991032cc40ced0b110e3dccb0d51ce3d4528598bd25cc10df1c64043e8b11326687a8b117a32cd13f424c8385f2246889513613a4082f8930e2488398449262544d8f223415c6310a0be03c4c83f1ecd70bb17a314598cd1ba458459fe1f27b83c87b1021663148b10a2e46587f8ad18a3dc5c87e9ce4987f861234670490df17c4986b91626cef02f8811fe4589d15226c2644089b19c1848d12a2785a8df17232c264cd0cd314688498bd2ec6f0710951ec224d51322145c8ff0cd1363fccb1d21162745d9de3b86f8a917a22c2f4ed1a236c4e92e15a1ac4b89d1da12a6299215234440ccd16a36c24cbb1da3248f05c8c524c429030d12ec7a86a96610a6487e9da12a6f8cb21d05)
(br 89
(k 9 23 0x2943d8911022144185e9ea23439c2f47c8df1a222c4d8ad16232439c9112a2350535c37c6d8f50990831165e88295a738284df0fd1ae5e8d118a414414ad1ec670951922b4324d708137c588458809da26ca90bd0ad39c8d0ad1fe37c39c9b0ad35c5c93220e2f4778951aa12a768c51ba3349d1bc2741024e8cb122132469ce3346e8ff1520b12743fc8d17a3346e9ee1fa5084d8f50e52745483545e9ea335051ae13a7f8669426f8ee19ca107b15c3b8d7112254839050fd2e45686d9ba1621ed010573147b8d10ed1f61be6d8610c93146890518c2546f8ad1bc3845e87594a324ff0ad1b635c689ca3f87a8fd1761ea4a84a9da1d66a87f9ca1223944a8e939c344a50ed1ea568768a520632c5e99a12a3b4569924783784698a3742e42e46f1d620a259621623acd50b111a264751fe1ea7683a9c21ea3742b4ff18a0de5c8d12f43bc3444e9ce2c46e8ff2043fc408b136c32c7688d0732b4c925c1ae658e91fe1fe608414c116a3ec7b91a0852350703450718a378ef1ba3fc214c10c120e478da1ba254528428da234628fe10a254548a133487)
(br 93
(k 9 24 0x9514217a4d8991261da468768c109b0ed2642f4ad16213a26c4f35c24c1d49b1161ecdf12a8282c45086f9072945f07b17a2944a87a1844c8db1623842e4ad37c22c589ce1ba4d9030a114a40c931823383385f15a419fa16a3d43d49b0b13f426cc508917211a7a9ca1161364c8ad1628286e8e71fe2745c8c124c2a44e8ad1be3d8de0d1274748e117228441c9309335c1264e8d71723d87a89317222cdf02f4f541c608b926c126828e718a5484e88d1922c44d8e33bc770650e639c2b8e31021ae284f11aa1423d4708b137c37c4c97218a1f4ff0e11fe5686a8ed19a1de41cf50d931441c668c9172458608dd2f44094a3f8528528dd1fc468fd0e9112254648b90b9234609361ba5a8468e72c4234a904c9ce3a47984c9821bc314ff0f50ee394cb1a24e86e8931ea6690e0829be5a8ef1b614235c5a8ee1364384d9ee1f67f87fa0e1de41c7f8b91b63046b9520ff1de7283b99a354609052742e419cb51ae41cad0e91c6152838ad18217a688669ba1e65c92a478648e518a3d4468bd1323841fcb911e1bc828449fe3ec1f47f88f1de3b43b4811922345e9360e9112254490f5182838a114a2e43b4c90a12f43947c8b931424c509ba0768f50accb1fe41c6a84304c9d05d0e52f4234ed112384658b91ee254ad1050de2648096234497)
(k 9 20 0xc91072d45e8b90b115a3446285c8ad3043047b0ad18a5a85c8d1202334bd0c517a41a0a17a18a4d8c91721727c882906294568fe0b51923145c9362c48704b97a1d25a8c91421fc41887182136568a914a7a82f4a91b2284669031a23e4528ad0f91e239cc116a4783249b1a220e324b514a3345c8828bd19a3e45a91e2c48b1070e31325c8e71a23e46f8b50ad314404cd1824985889b1a2314414c10ad2f44184d916136498f511e294fd0dd1d23d4718e11f6404344a90d12f4648344b51525086889d2e41425e86498a1bc314e700d1323145495a1222b46b901192608f31a24b85e86f97221c648fe1e61523bce70d12e46a8e11fe3742d4408a91fe344ad1fa30413a2b4eb1fe384668b52f47c8548c11fa334a524c3b4829621621aa5a9030ef2b440c7b8f52942b4588a1204354e519213a2244c84d172294478c92f43046a8a53e41e6728971aa5483bcb515a7f9361be628b916239c808931367e8f1152152728dd0b13b42024e8bd20e35c7288f2d466866a0a3d47f8ad22ccb)))))))))))))

set_option maxHeartbeats 0 in
theorem closed106 : ClosedState 106 238 (Nat.shiftLeft 1 106, Nat.shiftLeft 1 131) :=
(br 104
(br 96
(k 6 13 0x7387f16631c6184297612235caf0cf0b92bc618a31662ec8b0df1ce498284b714630c599060d60d6519561fe2d4518c513a2944a94e1be39c788f31b61322849317615e558b307915e28c832fc2bc5989315629cbd)
(k 9 22 0x19e172538b7244244218550ce10a788bf40c14e338b737c2dc790911cc2cc538bf1963f46f8730b12ac7b93a1622fc2b4b71663e43c88513a3c47588189d30c8b09102f93a5f8cb1922dc7b8851fc1d65c8c90cf2443d49d0912ac5985ca061665f85388717e3dc628db19e7e8648b31722dce50cf13a1e4c30b317e37c3c88b15a30c1e4c51ee789462e4f70e139422d050f23f4264414933243d4f918613a5f8728f717e3e4a10a31be3f4cf0f71925281e861122274ab1661c6146618b90952ac284b317a1663b4c93ac3844187c8b94144e84187c9225085c8e719e2847904aa0a3783bc9113a7a8cb18610e39cbf40c192628ad12a1222ac538b32f42947797e0ee24c3f8ed13a6d82acbd18a6f8f73c4af0c915e3fc324349861fe3e8e11ae1fa384598c341435c5b8cf15e274ab09315e32c6797e0ad374598f11564683acd70c93dc678ff17e32c5987e94e404b909d15e22c5b8cf244bb0f10e1224758dd15e30c558529921d4828528b31ae30c7f87524c3ac6b91e2b4394578dd15a224478a50a51ba3e8931e22fca1089146628778649ee2b4324bb16215e5f8c52643dc778f91f630c7f8619923749d0ef19217e498b70bf1de33c5195610a5d8fb244c70639c239c488871ae3ac2ccf50bb41433c4895e1223acc90ef1ae324518fb1962245b0bb1052dc518fb15e32c41456966418678419d63cc3b45b30c3dc738af186324a50eb18e294648bb1e63d4748b72ac3bc7d8d719e3d4578e71962cc3f4a72e42ec648c31de31c7b9e25487487190114e3c4798eb22429cb30fb2341b65994a11618e39922166404ad1010d622cf90df0e31be2fca71963dc5d8c716e498828fd16e29cc90c719e23c6b8dd14a39c658e11663eca905f9262cc539721663e4718fd196578808e11721b45987e99e3a41f4f10f929433ceb16e2eca303a9fa414678bb1923c4738b714a16e638cb2acb5))
(br 98
(br 84
(k 8 22 0x4911638c778d708914e174670ea0a73ccb903a912438f70c31ae1d4950f733c3d4749961661d46b88716426c788e9196488768791ba3f4598cf1362bc6596216233c7a8c315613638c75196165050ab1962bc379920ab0fe29c6117223c4385d1365d8284df0cf3e4368f309b14e32c7197a1be818539d23b47794617a1be3bca31ce3d4990e31762ac618cb19e15e6b86b9821423d5031de1767f8c727c29c3788b10239c698710ef24430cf119e0d61ee519962ecad)
(br 93
(k 7 17 0xf22fc738f507a8f228c6c8c31f2758972bc5982c8b32945f86c8c327c364a31f28187c99620a204719b60f24887c9a61ae26c5f8a31663e46998218625c828bf1ce294990d7182558368a71fa23c4b8af13e5c85388f10e40c598819b627c1f45c8bf204c9)
(k 9 27 0x3c8b30b316e458bf1966ca062ac4d84d84596e2ac679d61422fc5c8ab162428a70a717e2ac3c8eb19e32c4d9ee0f722c5f8429662c433c619d61363686b9e27e81ecb71163f44f8bf08b32c679221722fc7388d0bf3f4618619be15a758598c33c42e4338aa0ce3685f8b105f27c2a8860ce186789032142042245c92a1627e88509f3e45386d22c32c5c8992442c4569010bd2dc488489362fc7925c972850310e3cc8090508635c5b89f17e29c7686d10a37c7e82e4fd1f62fc2e49b08d1b4648871e27b8910a10923645f82503137c5387e9ee1961e8808b11c23dc550df184294910da1ee1b47c90a458788fd1e617e7b85b1de1e230cbd1da1ee3e4851e437c7e99e518758a50f6224718f91da37c598dd0b11568285297e07b2f46c9031c630c8084d9622645c8910e22946592e1ee14e1fc851be2fc870bf3fc224588b933cd30df1e63ac748f91fe25c808c917e1463e44c8911c2324569ee1662945f8eb06713e618ff1926c82f8a3116186598ff1d63e42cc9f1427e8818f316630cf10eb07f1e27b8a312e264ab0599463aca71a64e87986c89b32430ca10e12c4748ab0c31e61dc469e21ae65814a519e23846c8e91e62b4648679862cceb0789623cc748f50ab324678cb17e7b85c8b11923fc2f4911da3a4799a61ae2fc648c309f1ac598489461021b48b0d7192508358810da6587489f1864aa06578828fb0b71662fd011d61e6264598852ac2fc5b8af1fe3dc818f31d6708599e212e7185b9f210a69821c690ca2064488d16627c2bc778ab13e3ec770a115e3c8718bf1de3e4750da1f45889728c3dc7c8651fa1fa508ff12e2043687d0812bc589366082646994e2845b8690d32ac5688f1d61a65785690117e5286d8659124d8509621b611679903196488d70f91d23cc6f86b9b61f65b8cb0cb224478468de294a30a31362fc6e8af2cc224748f90b63c44589b204c7)))
(br 92
(br 94
(k 7 18 0x7295228c28c4b8b31061ed0312a33c758df1220c60c64d8b31061ecd919a18629c284a33f43f4758d90d72a42a4e50b31966683ac7f1f45189b0fd166538ce7a8a319e2dc5f89306f114478df0c62cc548808bf1ec558cb0f71be589a61de1fc5186c902206708f71261ee508eb19e1de3843e8fb2c43bc7d9963c82acf90e538c34c7097e29c7e8829de33caf)
(br 103
(k 7 14 0xb73643689b08b15e364a913213e1524a9fa03940c548ff20226c7f08b15e3cc7e90a12a22c3c9be0af37c458bf08d40c5590518635cbb0b11562ec8099a16614e294f309b2b48185d1623345f9a6176254828bf19a6080a4bf1a61bc538cd1d6414b5)
(br 89
(k 7 19 0x1ae2bc7e90107e1013346f20634c1bcb73348189b1b6214698af1b23f4538fe1d236c769961a6478698d91762bc6e86f39c0f632c5d9a67a8539f616228c6b86ba06334df0e90cd2c45b8f51963ec970e9146404828c11011426684692e32cef08f1de37cc3)
(k 9 25 0x1f6404404cd1d61f6404ed0b73dc3647b9a626c3dc6e8d91da0b6718c91be1a63dcf50df3ec7f0f712a5287386b9ee1ee7a83dc8f34c7d9121ee17e27d010af20425c95086184204830e10fa448808d30b72fc7f09b1ee3b88089f35c384cb0d31ae49839cd31860ea5b9050750a13d4bf0bf32cd940c3cc5b8930fe2064f8ad16a12e768c91fe2bc244d720215e3b4cd3e42ac5b8ed18637c5f8af0af1be7c85b8e11866b85f90109f35c478c91d413e23c69a0244820cd71f62fc4d8ad1fc2ac6b8d316e49a0a3246c8ab15a27c798829d63a47c8fd09339c2dd010ee1f626cdb0b737c5787d8931223a4808318df2acd73dc24c508498a12fc2acd72021be6189b0a112626c9f05f19a428af07d2dc2fc2d8a519237c8938ce50a3202142558d707b94622c558f927c4785f8ab25c4049b0b51be26c818ff2bc364829260ab3f44b8eb0de2bc499961462ac7490113640c1ec508ab20236cbf1ae15e0c6818b51ea24ccb3b40c27e9861562bc4f8930f615e2d47f09116a3986f9b21564585f92e304669c6778718751d22fc1d4579322d4618df0a336c1fc2f8bf1842fd010631be30c4a9ae0c3184970d70d72b4578fd1dc3dc6f8972062bc7f87d1963a48b0728ea22c7490123c4f9761f616e2ad051b21f6818719861866b8798a13b430c9b1a61c6658828c31963cc698579564986b8df15e27cbb09b20a479522022ec6b8a31e61767f8f50bb3a40ba5d9fa1de27c5a8c12fc364fb0af1a66485489f1b22accd29c10c8288090a1ee394a310519c3ec808a31cc2fc778951ce7e87d9be1f64588292e20232c6b89b16e0fa2848090527c35caf1c2818808df1365d83887d1da37c5399a0fa37c4c901156334578f334cb1))))
(br 96
(k 9 28 0xdd34c7b8e51e236c8096e2bc6383e8a5146618e10b71867d8294b73d47389f19e1ba2dc4f8cf1b67685b8cf2027787a8ef3cc3247a8932023f4698c322414627c589121c4708e716e2ec579ae0b717a2ec5884c95e0ee488618971c4d71521ee20c7385f0ca1ac35c8915e33c589011b2518518b70ca1c4419f68283dc5e8d63cc2dc5f0af1862dc798ee20c1622644197640c578db09327c6c9ce1862dc519f6394678419011ce2a4708f30af28c649ae15e25c3b9f220230c40c5e95e35c738e119e12e518739a67192a2ac3846b86b99e2dc7f8ab0dd3c46385b8ab1b23f4ed0b70c93fc558449e633cef0ff34c124124991162dc4b8a91b220c3947f98634d0510318616e648f318e34c678f120a3fcf907b8b724c618d718e25c2ac8503713a5e8819467d9360df2ac36cb713e17c2ac6f8b7404638e30c726c31caf1011161e636cc316e3fc578a919220a31c818e528c1fc4e9e239cd70c91b21fa559011ea25c7c9de19a38ccf2843b4778f714230c7f8509fa22428c488ed3742f47288b162498679561b22c4648b712613a548c306b2543bca10b11de3e8459562f4f50fd1ea17c4993e16e19a2ecf51862d4498cf3e4374c729c404414414b71fa404458e51866b8ed1c2126718f909540c274f31a63647d8798669fa3ec818a11f2404ef0c914e25c3bccd1763e83b8bd15e2022e8a11563b4404db12629cdf0ef1ae6383ec9f0dd36c638a71925a9661ae2dc07a2d464903166499f62845385b94a1ce7186b9fa0b13ec3945096e3cc7e8f11f40e724cfb2ac214d30d316a1a66389f0df1c645a0209f22c5384a9fa3ec4c8e10fe7a8458530de2646f8d30db2dc5a86394e6e8278b11c635c6c84fa0613e7088b33cbf)
(br 100
(k 9 23 0x7f8f7146334698fd18e30c156718852d41de34cab09f30c214478912065f9ca2cc20213a7c8db1de3b4598da1562cce50c316a2b45b9c617e2bc728ab1666c85e1ca1ca5a8d313658836caf19628c7c8c30a32dc4f85b93615e10e5689916a11e5b84d8ad20230c9f0c710a3d466901284590a116a4046c8b12cc430ab0bf18459837cd32c47687f8b71b630c36a060f27790a30c8289f1de3b4348771b21b45693a14a27c6d9c61627b83f4bf11e32ce50a51463dc428911867c8ae15631c21c5095a10e58841946162478598c7202394a50d311a30c6d0af27c30c598af2642144c8b11ae768368af24421419cc70850b7334eb0c71b4818912243bc5883c96e30ce30a13dc6b0fb1c63b47285197e1c63685a885404578588af17e7b85b87e9ae7c8209031ee1fa508f10e22c4ef0f708d28c578b51fa2849f0af16a5985a8b720235c5f98e498274b718e28c13a5b912234698c31320db35cb50e92bc28c4f8ef18e2bc6995a16e27c668c30db2bc23c579463e45694215e3345184c98e3dcbf0af1862fce52043bc26cbf0d717e4c86991a1a6334b70b70b734c518d72cc34c519864a83dc9d0cb0e33dcb5081166578518af1663bc5a8e62542d4569011463dcd30a31563e45999a0a11ec518910db294df0e91564043ec5091216a4987d9222343ec8093e6394e09530c6f8d311a20c214e31fa26c3e4dd07f92a6586d8c72cc37cbf2ec30c828769663743348f19629c20cf509b10523cff07a96623c658d739c3bc388ff2dc28c7b8df19a374578ff0dd1f24f87f93631c738f5196508618e719a1745b86f1ae3dc35ca30a329c658dd254164358810871ae788b31ba1a620c9b08319a3d4a12b4a9)
(br 88
(k 9 19 0x1051053742b48311e12a6b9762245093240c7f8b51f637c698a30ab0fa37c4c8fb3cc404a12f41261c46d9d22ac448294fb28423d011da1ae34cad31c156478ef0d71ea404768ef28434cad3341b25a8a306c9c27d8749521527986315a34ccf0770fa10e1f4ed1062b44a8768f119a31ca10d915231c668e234c27c6790540ccb0ab1a61a6334558d933c3ec699fa19e808808e115634c24ca531c2245186316a2a469996538809030f735c6f8d30f31ce374368ab33c40cef0f33fc7d8fd09f08720a7f8b51a620a578459de2845e8cf156659362063ec3d4df1ce10e5d8a519631c28c548df18e6b812e6fa024147899a0fa254448a11f634c748c71b67586f9e65987496a1bc508fb0610da1cc8312e1963483d8cd0da25c790cf34c334639123742b1031b22bc6595219a3d4b32ec5486312638c334890af33c2bc6d12e19e698818791c634c9d06514259867a0a37436c698cb1ba2cc730342ec718e116634c508dd37c4143dd0319a384768818bb3fc334ef28cb70b51f61b6404df0fb34c6384a95e2747687f83696e284394cf18e3f50307695620c4d8fb1763a469825c7111e2ec933dc14a698c712218e7085e9fa18e3f47d3cc2064b89d1ba2d4638a53bcbf)
(br 84
(k 9 20 0x2065b9ba3ec8189b14a7b8e705b9f6678659a61050db2ac4f99639c7a8a1334798508cd1a67f8788e11b2294669de1ae17cfd0cf126284558758cf32c4f8fd1c23c432d051b240cb50d315a32c508ef1ae1363ec7787d9fe294670f31a62ac6593a638658e319a21c738931461ae3347a9b61c619c6f8e72ac7981eccb1ba3d4eb0b71b631c519fe1361ec518f140c26ccf0b711e31c678e734cbd0e91b633c7a8950a135c1ea7795a206274cb0cd38c3bc508ad1e2768509033ac5383f4e312e40c468891da31c38c6b99e17a538638eb2b4f330c40c618508e333423cbd13629c2f4ad0fd35c6e85089b0f62accf0e31d26981a8d711a3bc4d89f19e638294f714e33c2d87913a3f4699961162ac699ea57877946414788830f6294668b540c284ab1a619e4d8779b620a3c4cb0ef39c20ceb1ba2067a86583399e394639f6598719051ce35c244748dd14a34c9b1ea1ae28c830af0b61a4418d32b43fc6994e32c15a828418ed374788b51ce8182bd032ccbb)
(br 82
(k 8 24 0x30cef2cc568a714635ccd0ef31c5f8dd0619de808cf15617e30ce31761c6698cb0cd1a631c578bb14232cfd04b8bb17e748ef1ba35c3bcb50cf404619e61763cc718d3196738f50bf15e2d43bcf31b62dc7587c8dd34c4047499e1d6334778a719e1464e8d330c34c678c31d63ccbb3fc19a718ab0c627c4d8a31d63cc788cf17636c2b5010e9196284bf16a146638678bb18e699ee1d234c568b71ce15a5089316619a34c778f70ab142639961a61e4cf3ec2b41f45a8ad32c6d8fd03f96e448af08d1363c47e8d32542bca10ef15a638dd0b5166808931ea18e1e6518e51de3345785092a3a43644a8e913a409860e91642547f8ad1e418c690d91d2408f30e9264599012ed03)
(br 80
(k 8 19 0xc30e93346e866a022dc3acc717e33c3b4678cd1b66588284a9be39c6c90138c1c65a8df0b530c33c8b0cf1012f4e50c33f46c87297e0eb166274c3334579de19a3bc7a8c319e2fc6e85a89b13230c6f8eb2f4539e61463343ccc719e2bc5a8b717e38c14c758c71f21cc578a310638c748cf19a254cb0e32acf70b71662025e87897e1c65a8df10515629c768eb1e22b45b9ca1667e85185b9d629cc31b213e13a618ab1963746c8e716e6382fc891563ac798778f62b4cd07918e2cc5b99e7d87d8f51c61e225c4897a3a4808638cb2dc768d90b733c6687c85319e38c658732d438c658df1da3bc5b95e7f98e274468e51462b4768dd15e33c2cce10ef2d4719011fa15e2b47d99a1663943f8851ae274668a306b3c438c8092e1b225c5f05d16e678c70b72445797e1f67c8478fb16e13a404238932fc7c8af1de1262dcb330d03)
(br 86
(k 9 25 0x5f8831463bc224bd1012642ec5e8bf0db3342d45d9ba33ce30bf19e2f45d9261c64d83c4e71ee2ec708669325583bd0519a112638d91da7581ee334910dd3e438cd90f124c112718308ed1e43b4d9106758234f71fe3bc5e9b6068768d91c6404708b50ed2446d8ab28ccb07b8489d65e8679ea37c3d44891e26c538990833a45f8cd34c3d4718d90db264768e11de5988283c8893fc768e91d63bc659861d62ec308bf0bf36c0344a89f11a4044d8a332c1966c8bf202788789f222c2344f8f52023c4234f90f91962cc8b13a1a6498e21361765f8b30eb38c3c4778cf1c6374cb0f513e22cf90bb2f46d8f2196374808e11ea334758ef17a4484382c9961363e89311a1ac678358b72f4910bf1164046789b18e3b4758db0e32025d93215e31c668b51a674a060ce14e2f4d31161b651838a0217a728b50bd19a7c84f8c31f24e82c8659b234c5e9e21be3345a8d31ca33c5e90212e1962f4d30c3274668468bd364890c317e364738bd3a4206668c32643348288f1a617a4d8a314e2025f86692e3745a8cf244fb0cd17a3d4828f917633c769012060ef3e45a8d31e4931f60e43ec258921de2d85d8d61f62c85e8c21444d8e52023c4818db0d32ac35ceb0539763345f8d70cd39c5e8db1de4087790122ce90d317e14e38cbb20235c2bcc316636c2ecbd0709763944e8d316a3ec778bf19a6f93216616a738bd1d644824cbb0f53346792219a3ec404bd1ea244768d33642cc778a71062046b8af31cf3)
(br 90
(k 8 19 0x5e88511a2743bc5f8bb1f628c5989f3643848d10a3745940c3746b8bf2061c24e8f302d8fa32c4e9d234832ce92021d640cb30a71362ccf31011e2618d319e1d229c808cb17e6c8e21d226c1bcb30bb30c6d8cb1a61668085f9f61d2718a30ff13e2dce10c316e1dc678ff0fa3ec6e9f23c87085b9f63745d85f9861ba7185f90340428ccb0a734c374659b60fb29cf92043847e9050b212e808f10933a4374f907b15669827ca711e798cf2442fc6b85f9863cc6d85f0f726c24d010db1265986f8b31c41c480a0a12617c7d86b1de3b4618713a4404388ee4c86c86c97e1fa28c438b320a788e30ce3e424c719221866b8779e60a722c21c7b1362fc488ab0ab10e28c829968084046733432c308538f638c31c5e9861c65b8f71227487988293628c6d8711222cc39cab34c89)
(k 9 26 0xbf1663a4808e30c31fe828db10332c5d8c71a64e8cf1560bf1764c8b718e34c659ce06c97e31c1e45f9864e8bb15632c6d8d31f432c5d8a71663d4274c31ae214558c719e13a739d60b70d730c698cf1ce818c71562cc890ff19e2dc6588918636cef05d8c720a34c598cb2748d05b8bf1d62bc538dd1de1ce658d315631c9d19e4884789b19613a32c698cf15e7f8c70812fc4482fd03244559ee20633c6587f9864046d8d30cf2cc778699ee2ac5b8bf2542cc538ab1a633c6184a9767983fcc31327d85b88199636c7c84c8bf16e6385390a34c618bb0f519e3a4af0991e42dc8909916e4085b8fb1c636c2bcef0af1f23ac7d9320ab34c5794e4a8244cb1a61965794616e32c5d841895196578890ef30c34c4489129c8d0ab2021e4578bb1960f2819660e3264538ef1961567d85d9ea14e38c578ff1b232c2ac952062fc5d986404404748a72cc01a8183c9d62fc488ab1465b8d3274cd09513a34c20cf30fa14e12a26c5909b17e38c7d0a723430c9d0b3061254eb06114e799b20b740c2bc950b3234156708bf1d24e86c8618af13a7482494e798d21ee206254671c63cc3acaf08518e7d8668c72068087b86715e7c86f89b16e30c9d06d0a721437c818f32743748195e31ce10851032742ac6709b2bc638bb0ab3ac8d1c41c64e89f0d61864b859976166274cb09734c79832c418f30b31bc9f3ac30c799261d62ec7995e1f23c4a31e43644a90119625c5d8d71ba12a25ce10d92024d87096e2bc1bc3cca709b2747d88196e206404a33a48104b9fa13636c5ba0609b3647f09d31c25c7a89f3dc25c559a613a27c5999a4483785f9be40c40cb717640426cdb1031b63e4758fa3fc27c5b9f615628c5b9a616e3744a8a313634c4b843956658cf2442cc7c8e70eb3644887893624c3d4db09d38c1ece90ff40426c809860af13e2f8f919a7987a8dd34c1d2539051a623c24cb31f238cbb264bd))))))))))))

set_option maxHeartbeats 0 in
theorem closed107 : ClosedState 107 238 (Nat.shiftLeft 1 107, Nat.shiftLeft 1 130) :=
(br 105
(k 9 23 0x798d10c32a4628b91623243cc991661c23fc618c9304344629be14e30cad0f515a2065a96e3f4c11321da558811762fc5c876962132538b309f0fa254808873843b45f8b130c2c4f90ab15a264b709110e2dc808c318a649b21862b47c9461f26682b4c916a16628c568b9394608769862ec3447f10e1fe7e8778778892d44384f98230c5d8f93d42ec688b915a2dccd0bb1e63fc548d11f2334ab39c30427cad1c23a45b8b50ad32425cb90b921c3fc628dd1c2394648b516e0de29cad0c53b49906d18a29c548bb16a1fc669626586886c95a1ca588549da162204688ab2d42b4c91961ea0be538ad11a608588a72e4324fd1011a23bccd0a90d640cbf103156384728f916e6e90a19a3bc638f1206202728951b214e688ed1c21762e4910a31c23e4798bb1962dc6196219a6e86686e9722c4768bb18631ca90f31561567c8991762e46e86e8ed32c618df1fa628748c31ce3445c8cd11a1965b85b8cd2c4798c50c52fcad24c0f71fe3995a16a3fccb07a95a3447f902162758b70cb0951ea568df1ba4045b8d12cc1fc7587297e3744b9720952dc4b89b13e2c43f9820be2b4458b510a32c5b8cd0ff2ec2dca918a558608451926397a13e234498f91c62c45a82249512e344629011cc384dd1010a327cb309915a3b4bd16e08525c2b8f13243643bcb515a16e688c923c2c45b8a91f23745e97211a32c518ad13e2f4c70b71a22c47c8dd1fa2f4264ed0ef18a648c72acaf)
(br 97
(br 99
(k 7 16 0x3b88b15a21c3d87f05d10e2f4708ff0a91f63587f2740ca3d94a1aa2f45c8ad14a2a41f65093a17a5a8dd09d25c7d2749d394528f91e61427a8fd0ab2f42f4dd0a73b42a4ad0c12d42946e8a71264d90a1c210624c851722c42e4528fa2b46a84e96a4787289d09d1ba1dcc10fa23c5a8479e62f43fcad2443ec708ed0f73cc6e8a514e2e48d)
(k 9 29 0x5aa022444b8778ce22c4e8e90b33fc3cc459f2274a12021aa3c8e91f216c33824c9d1f23a42b855932458648c5244146508861d2398284df214274971c62023bcb519e17e122284df15a3a4808b52f41366a8b31de1424e8ab19e28ca907796a2f44b8fb1923f9fa1163bc7f8308b11322e4489be10c428b514a3ec4b87913a5d8d114e1760f25a8ed13a3d41dc5d9fe1922f4678b31e67e85a8c53ec3ccd136411e172508bb0d526c354970bd2942947e93e3c8a71462a4294548589ba11e628549aa1526784d8a13f467010cd91523e4a512233c598f518a3546883d97a3f4314a31be1aa508528c53248b0bb0fe0c44b8cf11e5a8738a91222e4628f914e384778bd1622cc678fb0bf1f64f87796a4ea060679221643189710a2cc314778cf2d46704f8c528c2c45986714a6c86e92e3c84c9031422d4679160a340c458fe1f240c4f8e319e16e3f8ef1f64e822ccf1de2cc438930d6264528db2061fc1ac9d08b2ac488659621e61e4972a428c4e94e0ee3bc678a91c6274768df2ecf106f97a1527a8a3172344648fb0f11f22f47a93a36c4c8cb07d1b21fe4e8b51763ec274c91b67e8748b514a32c798db1c22e45e8bb1a2768648bd13a538548f10bd1262488b1562d4ad3dc2f413632c598bf3dc32ccf0832743f4ab16e5486595a1f232c8094a15273827c6d8bd12e2d4708ad3dc294e72643dc6786e9f2214748b72442b4ef0ab16a7d85b85e9be28c569721f624439c7b1e225c628244b72e4678658b72d42d46791a1965287487799644a060b72e4678e3344e50d908b3d4364b11e217a4f8799663dc1fcb50f717a27ce505717a3dc3f9fa1667187e97608d394fb0f311a2cc7f84197a1e652a020ae2f45d9aa0a23ec46857112354cf05e9fa3d4528e710a2746a8b10cb33c64952206404798ff11e354d10b92b4c1))
(br 93
(br 90
(k 6 12 0x132399ce0f26d8689621326a86a8b10db3dc7b1031ee5e8768f72ac3dccf0a52dc1a4204891c61d25c86789917a5985089912a26c793941c6748831961e4548730992cc3a4d522c2e47a8fb1ee33c9d)
(br 95
(k 6 16 0x708e709b18c558d51f236c508ed0c11aa3e4668fe40424c4d9be12a294fd0769f614a7f8b119e3ac819520fb2b46f8c11aa384c50ed12a354668b934417c2543117224c528f51da2a417c408b93844186089d28c99)
(br 85
(k 6 14 0x8b1321c26886897a0d13f4d52bc738f92023fc5e89d14222ca90a112a3441e47195a374b70b11a238c509da1ca3b4528e71ea2f46a8c71ba628768c51f61f64c88107b2947c8771627786d8eb1ea3dc448d117238ca7)
(br 80
(k 7 14 0xf12448f0b73fc7184c9b62cc24c690cd18a3747f87b39c6383045b8e30ce7389b2f4374374b717a1da6690218a29c6f8ed1de1d4408789327c8688ed19a2bc6d8e31f239cb13fc2b8b12063346e8eb08339c39d011821122b47398a31c3145b9b6528808a51262c4b9)
(br 75
(k 6 19 0x15a5295a22c870332045e87b1621363787f8fa3541ec5e94e4044986a8cd14e0e42393236c39c4d8c11f6264538f91fc354588a514e264498db2bc2b4598a312640c5889d3bc32c3ecad162768d1)
(br 104
(k 5 14 0x76972244668c51fe3b4fb15a2a43c89317a2dc53895)
(br 110
(k 7 18 0x9d19e384808751de1a47d8708a31be32c3d94a1361ec528d91124984d8a71be4383d95a15a20cb70768fe2dcb105308f3842f8498c21c2184528fe33c3548b0b11aa3dc7d0f93bc7687795a3c8528ed18a15a3a4d509b2c4548ef0cd2dceb10315229c7b8e118a33c5b97a206354438cd0df2f460836c7f10e588768db1ec5b9ea1962c4548bd1be2e42a44d9d21b66084389317a568458569264286d8cf23c6f)
(k 9 23 0x2b4206628de3fcfb0a520c384930a51e41b4608650ad3e44e96e0cd152364b715a24c7b9da2f46a87d84d8663b4228ad0ae20c6a99e1b22a47c8bd1aa18a7085499638c1e5031d21f624c9116c1c64c8d51263a45287d99e5c87d84d8b218c5687d8ff15a2e46512a224578932c4294319010e32f45b84d9324c8890663ac2e86909633c5e85214a4042e8e10fd3ac1f4cb21c224c50b11b23348192610e2bc21ca70e624c196539fe16626c771445c8578b91522443849d2062d83385d0a5304428b108b1366a85294614a28cb70a31364c8ca1823fc4e82c9264046288089d0ae5285299e1825e84c97238c3646090e418728678a92943fced0632145c86099a1622444c8a92f432cc51bc3046c8e50d53143549913a18a1fcbd0d93b4818f27385e87c9321326a84c972204528738f21dc568cf1da2c41e4629262dc29caf36c354549030e71aa33c408991b61de588498af244510e719e384818f71033fca517215a2e46c8a908f1525883389d2042444989d3842c45490e2d85285492a11e28cc519e36c5c906152354628b110e33c2c44c8b710e33ce715a2042b4578cf10e6c8ca1aa23c354c50952dc568629da1721da628e915a148568b91622941d0ed2a418a498628e12245307a8923e8658f71c23ec9918e3c8768748b729432cb10b72a44c8de13a39c3286f334f10cb1aa3e44c8a315a3b47e8808334e7264588d514a2f43c8c61da2c45e9be33c1e4818911022c4b70af07895e3783d08e22c3c8c11fc7b))))))))
(br 101
(k 9 21 0x4c99a1d25a8ab097103334db0cd2842d4fd0cd0972d46d14615628cdf0f11ce2d4758d50f1284a90ab0ab3345e85994a1b23f4c90cd1b41ec6d8ab19e5a8068b319a2d4ad0a91922946a89b28cf703f9b2142334628b928c5e8528678c940c5e8f52a42f42c4a91da21c789be0b1334818891ce394438c9146368558a93f4294668b31923c4f70a515619a5c8a91b6324970891ee404668789d21d25985489b14e518b91921aa2945b9421923a45c91e5a8ce12e3fc6a8fb0ab166668c90a32e4334729b213e2cc4ca061ba354669622f42945e9fa099334758931e2384798f91de1fc7d8ed2dc14c254770ca3543ccf50bd27c568788fb224334679721e25b8668f50ca8089b0d51d62f4b12a41fc40c8f16e1525885b9061b62245596633c2dcbd1465a8f21d62a46a8f92b4f71e637c7f9030ad2946e8a70ad0fb2a4b70f13247e86f98a1be3946e97a1ba19e2b4f117a31433c6d8a912a2b4e50f1324b519a4582e4ed0ad0952ac6a9ee40c354b104531432456903065314588819aa368748b713e2e46a8fe15615c3587f1728082d44519a354768d91ca5984b89b1161e23ac7b8fd1d23cc95192678368ed1923dc678b10b13e4a50eb1ee40c40c7b96a3ec284fd1e2334a70e508d12a5589916e2c4314cf0c527c3ec328b12942ccad0cf354a92bc0cd4048d17a3744389f0bd16a2b4c9172314528f509f1723d43787f384294728c512a2d45699e10e27ce70b509f3d46c8a52063bcb10cf17a2846693660819ca91f614a6086e97a3cc2acb107991626cb50e11822a4568e91ee3b42a4b91aa1725e85c9263743ec799564687d8c13fc2bc608931ca22c304459c21ee798bd2541262ccff1e62c424c419aa1d27c8588f31c23547f09b25c21cad284c7)
(br 99
(k 9 19 0x708b315a36cf50b90fd10e12e518439826da022d43f4fb0d11c23d4ed0b90f53cc5084e9c22b45a87e9f61e2779021c21f6798669723e4284930e938c628eb05a9e640c7d8eb15a7a91a1b6172568c11460689c63dc5195a40c6f8b91527c94a1160ca5387717e14e3c47495a14a29ce10dd15a3ac788932a42b4d10770d21e65796a6487d16a798ff0a12cc5689b1f63042b4dd1b61522ccd10b51ec629013542e44083c48d3cc6c8c11a22bc1a4518e91823c47f9c21462e4a50c51721c2518fd1d21423c4ad3e42b46095216a2bc498a91826a8318a11a221c709924f825ca319210e789031a21927583dce91463d8798a11a2354669261a21f44e8cd15a234798f52cc354fb2c41925687b1722c42bcd91c21fe609010eb3f4324930e1354bd0e91021b63cc691b21e65886689517a3c49314a284284349f614e2d4709921aa324d10489e63ac688b52cc3247d8b11de5187a8d51d22d4788eb2a43c46a8ad314ab)
(br 89
(k 8 19 0x6499e578e31d61d6798f50c93fc809030cf354354f10ab1e2374508eb1e63fcfd1be0de1f47683e9aa3a42bca309b2b424cef0ff1562c48d0cf15653824ce50ce354df1031fe3546d8c92dccd0799fa1e63547ea062547f8819ca1627587290313a518458fd3dc2c4518d92023f44e8af1ee37c5695216e6697e0fe3ac2fcdf1223fc4b87c8710f22447090140c3f4404d516e668668ad324bd0671522b440c5e8eb19a458f71ca2bc6a9a219e3f42b4e71a238433cbd1be26427c668bf1b66a86d8f53cc29c788cf324b50ed1ca1fc37ca91aa1aa3b4970970e92dc1e4d53342dc768d51cc1da6a95e14e3b4a30f7206394b505099a1228185e8e629c688af1528097220632436ccd1c22dc588789013546c85088096e3645393a1fe3dcad1ca1ca3dcbd0b71e63845e8d53f4c1)
(br 85
(k 8 16 0xf92e43acd115a2c47f8df0ff3dc33cf120215e1da0f6518951b67580c4eb15e3c8a70a71162bc9d1fe6287f8d50af344fd08b0853f43dc7593a6f8e51d6364428f31b65787f9e21ca22c4e8c528c36c4e8b118a3ac7305b99e3f46d89d0db1d63dc6fa02314a92fc548c509e788a314a1a21cc6d8f12bc364344629d63c8578629d6344670fb3dc3b46892e18a16e3a4ed15e2947b8dd22c53992748f911a1bc404b719239c588990f729c2c4649b215a3e4808789462dc5798a16e37c718d51623d4738c5146548284fd1f22bcd1334fb1a21fa528ed1ee2643c4d51de3843c4c90e715e26d0106495e6d8324d92743d4b10b715a5396a1523641b2339d608d1be5489116a36caf0579521fa6f87e96a4e8ff07e9be2a45a9161d62d47e8df1cc3f4688a713a354588db3341527e8cd25cbd)
(br 83
(k 8 17 0x1b23ec64864a0638440caf1fe16e6f8d10a11b26686789714239c7f8dd19a608748679822e4768cd1323fc7d84c8a31d22e4234a92dc6f9e21e2304668d114a728689ee2061d65e8dd1da1727884384d94636cc50a316e728f71a2206648df4042f46d8ad15e2d47f83488119e17a3285f15a1b633ca50db27c4b99217a324cd0e31e633c6489b1326085a8c919a689fa1b22246287495238c5183a4e71fe2f4519821a23c4cd16e1e22dc609627a83ac5699a3cc7489f09d2dc808b90cd40c274818cd1a23dc458b1324f9)
(br 81
(k 7 21 0x14a0a5314c90e12bc768628f92dc7f8e91ee1ba314a90b72d43945b9621e2295011ea1921ce5a8ad1f23a47f8649032dc26ca90b520614a57962678d50cf0b54045b8af1d23245499a0d93ac3e478a063ec3e4a10a12a4408f30a91021c4628a13247483e4fd3846a97e709e2628579f616c648cd1ba36433ce50b53a436c36cb71dc274e715225c3cca11033d47b8ff1aa11a355013043a4808b70b7294295030bf38464876962354b9)
(br 87
(k 9 21 0x30410cb71d23245e9f23045c8711923647489f0cd1923647b8d52845885f8c914227cd10f91923144f8cf3c425447a060bd404648d9182798c60bd172808d50b9112788b10b930427cd10e32026c880992122224479c23587c8e1060a0637c7e8d93cc3045b1da0bd2547089713e23c64a0216e27c588d61627d87188f132688e60fd384808f10f31dc4f8e50b9192818cf0730c12642f4b91011e4648f11ee33cdb0ed1b24047b8bd1a233ceb1ec354344bd16a12a6785e94a17a7c8ed0f90e32f44c8d52fc3c4688d91d25b82b86d8d11cc478f13246691617e344608f910133c548dd0b1202364688f92543045d19a12a2746897a1aa304689011e23e4710f13bc2f4668d13b46284a8f91323a4788cf2dc9b0bd0e93346a89915240c3a4b71b211e648718d92e42e4e11011fa3d47d9a21ea334b10458ed3246a9e212a324708b119a628808e91321b670881962364364d12fc930a50a5304498f91d217e304689aa1aa798688709523e4384b91e63a4b70730f10fc608e93241367c8ed1c2324488c119a5e87e8f11c2354748b733c83)
(br 91
(k 9 18 0x40c19ca904e8719520c66087493e334db0b51dc274728791f63646686d98247a02668f90f22a41e2429923447d8f31c23a47a86097a358728df19a2d46484c9b2304bd1b23d4818e71c61dc2fc9f16a8084886093a264749d61523e45a8dd1923a48f0b513e1822748f13213a568ff18a788e62022747c8cf17a2c4708758f91e46c8ed0d93242c43247893a3045a8e138c7b1031221fa3645a8ed29440ce519a1c63043ed032a43042fc7d8c50fe8187d96a4f83b4791825085a8d91f2799060910cd2b44c8ce1725482145f867922818e11be334e507f19a2446c8df2063e47e840cf127c4c8a11ba3c83bccd0b63d47f8a10bf1922150317a1fa3e4678f51ce4885f8e738c324b12749307193a17a818758df214264399820f93ac3c4c111a1cc7910314a2f44c8c11d233ccd0591a22f46a96a4d8738db0ff3cc648549a202293a294f11fe818688e71c218c628d90e616a374788f2324c10dd24c17a344c92063d8818831262545a8d114a6781c9013548b)
(k 9 20 0x1b2738b90fd324284c519a2f50126c608b11722b4628d53843f44d9d2192404dd03c93e768808c919a314f10a918a0cd4045a9367a86485e8b94047890e202324688e925c3145e8d112e2b426c708dd304314c919a4583f4548c51d22e4568b10b5344404c927c4b91e1aa1721fa548f51622f49f3e40a53f49f24c2a46487d8c91a2568548ad314314568c12943b4548c522c304b50c916a40c738e90b51925e8f127c24c4089f1e2304689012e417a1e49b1f25885c8f31ce3a46a8dd1923f4568e51b21526287196a16a4591e6784b8588ce1fa2a45a8e51c20c6789b611217a548719d22e418a4e9f21fa2062f4a91f26d8d60c92744b84b9c23e41fc950f52342d4748a923c3c4608f30b22e47493e0a919c2a4c118a3f44ea023984c83f9c23dc4b8c91ca3441fce91f21f225cfd0f93347b0a51a21fc2349f18a1d25487e9e21e24c86096a418818fd19a2143f42c4d91924e84e8c51cc689260e62a4818b50a90db3a47d8b11c23646887d9033944905a9aa5085098219e6693617a3ac508f71ca30440cf11ba18a2349f1a21823f4758df1e24d8cd0731062f4b50f12023246886716a394818f71b2264768cd0fb2b4a922cbf))))))))))))

set_option maxHeartbeats 0 in
theorem closed108 : ClosedState 108 238 (Nat.shiftLeft 1 108, Nat.shiftLeft 1 129) :=
(br 104
(k 9 20 0x334748658bb11e2bc638d73b4798578b31b67383f4db11e35c21caf1fe3e479a021da3f4608f31f27a8778ed17216a578769fe35c6385f8b91ba31c598c139c28c799ea498578d7196334628c70fb1e65d87a8cb1be2447f8c51ae3a4bf26431c4e85d0ff13a328468c733437c4795a6588719a31c598e31e61f2264df0b911a778ea0be20c4998a15e2ec568c519a3d42bcc71a64a8628609ba2546688d39c32c7a8af2d4ab0e51ea2cc5f8c509b334568ef05d95631c428cd1ee2b4ed0f91662bcd70e71ee3b4778a90af13638cb50ed2b48f0ad1726582accd15e2fc598c719638c6b87b91e2b46d9325b8598749ae1461ae608c515a5787a9563fc658659ba15a768568ed1ba668508569563d432ccd14635cc707f16a08f34cf31ae1ae579011ba2b46d8224e91de668a32dc2b42f8b71fe5c94a10e2fc4c8a520234c598a31363145d8cd1da2022e421cbf0ab2547d8a516a34c6695e0ed1f2558bf1a628cb70d316a26c598a51766b97a1822946e8bf14215e6285296e16e668468af3941a45298e0c7294598bf35c1ca658c1274c30b70bb2ac5c85a9522047d8f909932c5e85d9662bc808304b516e116428c318e518158451463e4478b31ee3ec20c5f8f24e8478b31967285795a35ccf0cf09519e3d4670e53bc738bf1ae0e638c498ef04f2945f8cf1725b8618e51fe3f43d8f5156186678e70f719e6b83692a14624c568ff1de528fe14a32c598ab19e3f46f8bf1f238c6191e0b93dc3d47b88f2d45f8bd12a19c738d70cb1263eca52bc1ea338af1ae2fc778d331cb1)
(br 98
(br 102
(k 7 17 0x30c658ad1423ac30c7c9663ec808db1c215a2644f96e2ec36c618e11f235c5f8fb1763f8498b7186122598638c31e45d94a10223c23c6b176284af0b718611e658ad1ea538528cb20230c7a8eb1e23e4ab08f0ab32c5a8af0ab24c538c31762fc8d)
(br 82
(k 8 20 0xfb20237c37c808ee1463fcfd1c61567a88f1f21962ec539ae0d228caf0419f23f45096e5786f0d63eccb1722ec7d8ee38c2bcf50ce1f26b88f0a31f21fe658ab15c699121963f45b8a325c3cc5b87f9966184498e18e2542c8fb0de11e36c911d23cc649aa1ae324808a718e3a4798e31863e4559ce0961be648479d60ab24cf50eb1de698318e3126508108d525cad0bb14e2ac6388094634c304831f21826b8418a31e66585589738c28c7a8af1fe374c92341467d85f16e1ae458f514213a718639f230c598519e6142698798831ea34c509821e63bc718df2b49f)
(k 9 32 0x192354db17e29c4f8e51c61e4468ab0659121522f8bd0f636cf71766183e8f740430c6496a192778558c90f22d4378833cc28c5a8b73e437ca10b314e3cc6489f1563e4f50bf1823248084692e3544e8a138430c558c90c337c30ca916a3046909d14e2ac608b51c2284ff0a71923fceb03acf730c658c114224c32c608a11467e8e10c91562a46586596a24c608649fa7987286a9e63ac649ea578468718db2fc5098e1e638c598578bf3243e83d96e1fe5e8bb1d60b53cc758bb30c1f4659f26e8448a10aa31c6e8991c6304598f90bf14e20c29c99166166458d215e1fceb0711963747b92e1aa36c5e8b51f227c7d34c1e6618f920227c538ab1d62ec3ccc70fd1aa384af39c28c2bc359922ac808ff18616629c5187b156112254af11679820cc90af354718ab1263845986a92e2dc2dc518953e46e86194e3d4eb07711a28c568a9142224718f92ecf10a71ea1c28089f0db28c65824c1bc9f3847a8371ce29c7f8dd1922f4bb05993e3dc808ff1963e83249d16a2cc5e8bb30c29cc707493e1ac568790cb2ec2ecb308d28c2245a926579f61e21de798e716625c2a4598a11de3ac7b8a336c6e86a9961c218e658539b615e7f8eb0e139c5e8659aa7d83dc658fb25c2dcb31e21ee4e8891ba11a798eb1fe6187f8599b630c5e8d534c2fc7a8f10bf1864e88912e3fc6a992488618b71663fc578ef04a9c2498ab09307f15e3cc7f9c21867e90227c2745987d902538618e91461463288316e39c4b86f91227cbd07a9762446d8f32022dcd509f1e61fc3b8a712a2bc63901234b90a31862dc4a8f51ce2f41ce408c712a2f4a70649263d45c8fb11a15c2bc499c23fc738bd1a630c9d0e71862dc7c89518e508518b514e2dc990f916a29c698dd1862dc5e8ff1fa37c7a8e727cd7)))
(br 94
(br 92
(k 7 20 0x8529ce93cc6f9520a737c7108b0ac1c4428df0fc22c808921d22e87f1011e67787493638426c758fb1163cc5595a15a37c7b079a023dcb70e510a5987b8b734c1c6458910891de2c44b8ed2ac2bcfb0f62cc39cd33f41622fc539fe1061950112e3cca30fd0512fc428fb03f1043d8db0fa29cc30d313638c798b31f630cd5)
(k 9 22 0xab2021c631c6a8991fa3a45d8d33fc678db0c30c33a43a4ed0ed3243a4cf1b63546685b9c218e2ecf9224224618d319e36c788eb06e8d6384588c31f2132719fe35422441a021f27d84f8b13b416e718718f31126e9013bc7d0ab19e3ec748679861a633c7e8e91562ecff07b186808698ff36c404d50dd1862d47b8ef18e2dc30ce738c13e768fd3841fe6e8b51c22ac669f24784e86b0972245d8b10b738c244711010e2619ae1aa1aa20cf30dd23c3a479a0235c698799f615e2ec7e8a31ba3c4e30a31e67786b8ef3242bc778e736c21c4f8cf1763ecf91c21223c4588e13b43f48087f9de34c648e12ac9516e7c8f31a6394758f71aa2c47d8668fb1d634c9f0b71942944a9861de3cc428fb12a558f10ab0fb2ec2289d16e7485b8e91aa808798b7182404408a518e6b9365d8534047d91e0d4374670eb112388808f62144c83ad011da1a4739463043dcb70739f67e8cd0f115e14a618f70a5112808fd1be2dc4d9d20aa404cf1620f31fe158c717630c668b135c1a4124e116e3344d9de538438c30c337c30cfd1ce27c518758df1a639c6d8fd35430c648d333c3843287d1ee3344b8db1ca34c6796e5982dcfd20226c598db1fe3544c84d9d21fa354c30911864f86e8b71fa3a4558b31865187b9a633c33c7f89f0e23847c8d316a2647287f9467586a8e9186204538dd2c4bf0dd14a1da29cff0a73ec678df1663f4194439c21467385d8af1b62cc6a8df1ce378b70af2022547f8e71d63748d0399fe2ec758f215e33c6388b1664b86f8a512e2cc788ff1c628c6399209a3ac7685f1de1de3d8cf16e18e648af1ba698458b714e36c788eb0630e68097e1be2fc2eca71362dc4b89f18e14e7f8d32acad))
(br 102
(br 78
(k 8 21 0xa61147187d05336c7c86f12a2cc39c9b11a384778598ab196538539da0952b4fb0cf1662c45c8ed1de2fc2cc4f8cb2dc708658e329c2acfb19c254c30b315a2c4648bf18607c5b8b91e27b8678ab0812646d8b90a61bc768ef14e29424c3cc9f1de3b4b70a71da2dcb30196339e2234791223ec388e114a2c4508ab30ceb0538431563bc598bf16e30c13172278718ab1d23cc6a87999610e2944a9b60ce5b86a9860f92c4808cb27c2848086b1c2778798ef2ccaf)
(k 9 27 0x1f23cc558e317e0fe27c4999e1f66184d8cb15633cdb1d20f92d44d8a717e30c789661b4a71964044983b0cb1e67c8811861aa3cc749661f2378528d516a3b4db0c313e3e48702a9622d4770fb19638c8309f2245f9be09b2cc2ccf90b32543b4468c317e2b49f0c61664086d00acb31562fc568b903e7882617e33c538c31661b45b0b915a6d9d608114e5990109b36c4c96e0fd2cc588f935c1aa5b8b517239c798fb1b6404ef18e3c81062cc1a8710c60ec4a86f1013bc3b4db0831ce1943a84192a3542b4618bf1a437837883294fd0b92243bcb737c6b8f23c40983718e2ec2786208d3e4324cf1962fc768b90bf3bc2647796e1f63bca10ab2946187d8cb0fa204468a517e2e44784d8ab2b4294c30c31f63cca131c38c2ac568e311a648bf14227c7585597214a6585b986538658739c633c6384189317238cdb0cb234619620da17e35ca10ca13e3488f09310623cb10b91d430c851de1e62c4b705896e23c810d53243bc5c8cf1f47c8658d5254569663387c8b717e29c648c30f9254778398cb1de2fc738f90a7324569521b62dc499720b72a46d8cf2c42dc4d8790fa21436cb91921d24a8b103711e548ad19629cb33dc18e658a71ba0ea4789516a3d42a4e90a91ce36c4f8ab1c2798c90c7284588b919e0b31ec658e317630cd509f0a924c3888712a14e26cbb0db32c27c43942568618ff1b64045694a0f61c2658931561de7983097615a2fc1d89b176254210bb1a49909b0cf3ec568e31261ac6183b8f51d25d91235c3cc5c8cb112176224779361624c8d72dcaf))
(br 92
(k 9 28 0x951863cc7f8fd0d50b2214214830d63742b4a70a71dc658bf33c29c7188d12a738539011fe15a4d8d51964f8538bf1f632c798fd3b47b87a8679aa1aa7d8f30cf32c32cfd2023dca909f1aa254374a91963b47e94a15233c6f8e72dc17e15a698af1fa2dcd51c23b47d88715630c2dc4f8f31f621c558c338c34c5f8b71ea3cc618ed1c215e354fb20430c738ff1a6529ca17e38c528529ee37c2ec5f8d31be30c5b9aa17e538e11da3ec2d46a9961d6679b63188111a3744386599e1364f87b12638c558679d6394518f51e614e1565f8cf11a3acff0751ea3ec679123dc17e558f50f63ec7988111a11a658cf1aa7e84d8650a321c7a8951ca3543e8558a11ca458a74043f4558931ce3ac7f8dd294404f13bc15e778768cb33c6d86194e3dc32c7993e19636c7994a1962dd011ca20238c7385b9fa30c6797e34c9d0d31e63ac538e30fd1e66584a9e21767a8ff1ba156284c31f60fe3847389718634c538b733cb10df1862dc6a86a8fe0bb3546193e2d4538498fb2bc2ec748e51ba2d4799ce1be2d4f5085162678619ee15e699661f63ac3387109f1622d4538c328c33ce909532c29cf30e538c2fcb70f32ccd70678c33ec808e51c234c6d8f312611a3cc9f0af13e5886d94a2dc374528d738c1363fc871ca404788931462c47085897e33c6e8973bcc7)
(br 90
(br 84
(k 0 0 0x0)
(br 93
(k 7 17 0x21c7388912a698c314e3d4708dd0d51f47d8a5062156294408b71aa0951a44d9f21422dc9f19e3c8798fb1be39c7a8cf1065983a8b71aa32c568478b72643744d9f240423c4c8ad3ec23c4d8bf1867183a91210238c529421bc349a6324449011ba3843e8fb0ad21c5b8c31ce3c89739433cd7)
(k 9 32 0x15e608e11e23d4558f9102182808b709b3243bcd51861011de5099e0d53e47a8631d237434c33c579823246a9de1923b91214a2ac408f706533c648b11863545b8dd32c33c698c10508f915e608df1e2384ef1d232ca704b9d66b83cc224c938c6a8fb1ba32c6b8e91f43043ac77992156678cb0631366995a1f218c408a30a33bc0da679d626c33ccb1ae30cbf0b719238c6a86a9d2112164538ad1ce3e4789da3d47d85089b1fe2ac539a6196324538ad17e3c4cf0ed0753fc788f71f6619b619e3d418cbf1c63e4618fb0c34046b8370630ab14e26c371322fc3e85391a17e4182d91e0b6324873ac2243885b142264498ad3b416c618711322747a87d15a24c7707f90621c3d8a720416e2fc658cf1ae30c6d86e1244e83545f88114a2d8dd11e33c0f84913a1b4190c60f4228c31ae29c5588116c39c7705b36c188490aa1b40f9d618439c678e916e19e6d8c31421867981f01c0bf11e1b8631de33c3b8aa0c42486d0f21840f8260da2dc468d719630c2e8ed0e7156678378fa1de5f85f9ba1585f9fe14e32cad0799962dc738db19e2b46e8f51f2404718ff1c21965f8c31ae196284798f91fe29c4d8d71ce3745f8c23ecaf3dc3545f8f916e3fc7a9011ce2ac2744999e35c3ccc31f614e6489e09b3546589916e17e21c8f1ce35c23c558a72b43a50134c0ac678cb1c239c558d71e630c7d8c91fc1aa35c4d8e31e632c7d82d8bf30c0981a1966492e7286190119229c39cd70a11ea35c6e8c333c3244d9de1c6304478608f91b6538ab1fe698248789623dc648d71ca2b4cb2543cc5386b87a95e394539821365f8ab1b63747f8368e116236c3bc538f5304528dd1021ecd303d9d629c698b1099284558d533c36c509864f87487915e3dc728c11ae1e2648dd1ea39c5f8f90d51f2394d30d71b630ccf0570eb1e66186e8ee354698ad32cb3)))
(br 86
(k 9 22 0x7b9a62bc518f91ce3543d46e8a31de588ab1b637c12a374439667d8498a93ac2bd011c63fc3bc718eb0eb1a67f84595228c2a47e9662acbf0698f70eb25c5987909716634caf0eb1a64e83083222c13e698b313c71816e35471916318af3c42fc57952068528d520227c588cf1562a4a332c16e498ab0ab1ac5385b9f233c1c64584590a33c7312a1163681f21b48b3ac678971e433c36c9314e578b30679be1f6398b31ea2bc7385f9d638c2bcd51ba1167c9521523e44a8cf0c22bc5994616633c558d534cc90df14e2bc588f71523946a89f3cc1b626c7f8ce39439cd31d22c4394cb0a33bc4886f9421a63d8738d3192598338d31be5582846715e3f47a9c60b1142698af3ccc70ef1d628c294a10d53cc6382fcd51da3cc578e119633c6392e17e718759561de6e86a8a5136384578ff1da14a5b9e21fe14a808cf10e7d83d8871ba24c6788b16e354788eb2a4bb0729c233c7a8ff15e21c6389b0c73243c8499ba116558bf1ce13e1c6638850c23844589514a394768729f64683b8ef19e21c468598e73dc638e20da3d4558bf29c26c498fb1222342bc7d1da22cfd07d0da39c5f8bb34cc1)
(br 84
(k 8 16 0x3dc7a8ef1623ec2cc618f335430c394eb1f61f6558b70b715e799960c312e2dc758fb32d010a737cdb1862543d439cb314e32c6f0f9374136254d53bc5582ac508b33dc6f99e09d3546796e6485887695e2ac4f9013fc29430cd51d6384354f51de1567f87f9da0de3745599e5d82a8ff0347d80694a1fe6d8e31ce10e3a4ef06e2443995e1e63ec678539fe15e33cab0a33d4718469de39c3d4658b32943fcdd19cc7065877966224f70e917628cff0cb1fe37c739d618605f19cf72024e87f8f70ea2ec2f99e5f8d7)
(br 82
(k 8 18 0x1763fc8084a8b33547e8f73fc6f8bb1da3bc6b8e90bb3ec3b4ab05791234c3e9ee1de5887b8bb3cc3ccb332c3ec5d88715624c778e71c62cc24cb131c2ec29cc713a3747a8698c72ac37c7a96215e599921ce1fa7c8ef11e3b4558cb0c71ae154768638c63f4a10a10fd3cc7394e19623c284799de29c6a9a61be2844f8ef26cc10ff1463dc1dced15e304394d704e9ee6587398e18e2ecd507593a599861a61367188909732c538b30f3374748fd0a1404788eb08b35cb7)
(br 88
(k 8 20 0xbf16e25c638779be35c7a8cf0d719e1fa5b86f88b0ca648d33dc658bf1f62846194e1863944d8ca0ee186539da186738678c91864b8728dd35c35c29ce51422a8618cf1427a85f8cb10635c7a85d9423a9fe0ee2cc478fb17e17e5b8651d6182738cf07e96e7687e8ef31c6b8fa0fd1dc408ef0c91de728e707d31c31ced0c73d41ce508af33c2bc7a8c319e26ca70c10d331c678f935c2fc5188f25c8d0db1fa3fc7d8f31de16e35c758ef1ce6086e87d1063c44d8d73243cc768eb1de3c4cb1a64e84c8728f719e35c41982182648df13e3bc3745389f186324678d71de2accb0609fe3bc758df2ec3f4609a60d732c619da1a61227d8b318632c6b8ef1922ecc72543f47d8ef14e14e3a4ed1d61a639ce50fb1be7a86f8ef2dc324f707b9fa5f87a87d1f6678648798cf1ee30ca31822dcd71964284f84b96e3fc698710c91a63bc951d21a612e5b97e1be31c758fb1e222c5794232c2cc698bb33cd5)
(br 106
(k 7 16 0x1223ac618933047d8e328431c8d0b71864b8bb1323cc17e608eb1e23cc7d8e31962345d93e19636c718f91923ec2fc4d9823a4698f327439c508c31921866087596e33c6585b8cf1c63cc4c8bf1822ec9f2cc2ec3a4d318230c3c4a11de166658912021766492a1321c44188d0c31ea34c788ef2541c4749c6132478c91960b327c7c8e9274304bf0718aa2fc5b9421c6304648bf12a32c698cf244af)
(k 9 23 0x14e618bb1ca35c32ccf0af264699fe2cc5f87d87f99e35cc716e14231c4c8b317e33c698b739c1fa509de15e3fc778d30ed2ec658ab16e264f30a13dc2842ac508cf18636c4c8538bf16e33c891be1de738f53bc698b31f2394798f51ba32c5d8fb19e37ced1b42ac4c82e8729326e84d091154374728ca30c24c4c90236cff0ef18e36c5d8284ed2bc498619ca17e2bcb30ff1da3ec6194615e408558ef16e1ba739323a8778bf176142738718bf1365b87d8df2cc39c708b718633ca31f43947c8db18e39c4c8cf0a73bc7f85b93624c3dc678e71de4f834cef1ee20c6595618e5984c9f64283b8cf08f19e1dc5f9ee0fd36c7189f1f22ec578cf17e4386e9be13e6b87789f15638c578f919e6391a1963e4708639ae1ae3d49f1661f21ae599360fa5d8408cb1ae264a70d718e33cfb06b94e3fc5d9a64a839c769462fc6d8ef1ba33c6f8678e713e3ac698df29c2fc7796608b3f45f8cf1be3ecab0df1d638c6d8f92025b885274c10df14614631c990bf2743048b0a31826187e8f718637c33c7b8951866087298e5384c8a718e4b8254a71823e4779363c43bc6e90118e33cbb03c8991822742ec2c94222c539de35c638e72dc3dc768a70ed3bc3dcdd1b61da1f24e8ef2fc5b85f98e1421d46e89d33cab0a11361123d4751962fc678c707114e204808dd1ea3b4508ef3dc3bc728990992fc6584489b284ff10117e3b47a8cf23425c408cb0cb36c3b8b72746b95e0214c116e768e53bc3b4e712a1bc638bf07d12a678d72ccc9))))))))))))

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 109 238 (Nat.shiftLeft 1 109, Nat.shiftLeft 1 128) :=
(br 107
(k 8 25 0x2e45b8fb1920fe19c768cf14e5a89b2d45e8b71f22fc618c90e624c368c217a428728cf1aa30ca30e51f6578618b515e3c8618cb19e3446492e17a30c678a3244628708ef1ba38c798ff13a354628c9089344fd0ed1e6172538a516624c678d5192192629d60651865185099635430cf91c233c689ee11a1126189d17a2bc2f4b70cb22c6284a8c318a5285a8711c228c378b718a6785e85b8af39cd13042345a89d19e2dc628629821e2768658b326c688579f2324cd0cd18a21438ce10f72647c8509722f45783f8c318a608618b91ba24cd50991823ac7a8d51c63c47c96e1822d4448911c23bcd12ec38c748d50930e2648bd0c9294628648e9146608649f630c304708f917230c5e8fb244c7)
(br 101
(k 9 26 0xe513a788ad1463742a4fd18211a152558c315e284768d91fe304f70bf0f716237c518b93d42fc33c6e95e30c870bf19e568aa468af1ea394588bf19e11c7f8609ee1ca3dc570e519c1b2468f51dc3c4dd0b91b23046e8e51423dc9d05f1ee568ca0a30f7394872f43dc5087715e27ccd0649fa21c7a8e71462f44585685c9221da33caf3c43247385b10e2443f8bd0673c419ca32743b45e8739ba608558ad1326c8338cf3943d4559ee1923dc578a11d22e45f8bd1e62b4a905889f1f4568d11522e4cd1d423c7d8a11562e4598cf1ba3fc3fc7e9821ce3d46e93a3643f47d8e5334c50498a305f224598c13f46e82f9da1ee2b4738ed1de3442cc3d8a31362ac459ea3346e8ee1da3d43b49d0f72346c8d10c10f6224689fa0fa5e87e9fe1ea3a4dd21c3347387e9ee344648d90fd3bc5c87b88b1727a8fe1ee3446c8b12bc2b44c87b11624ccf06b17a3645c8c119e284bf2d4284364c91822fc798ef19e3dc364608f72b43bc738f707b33cb519a19a10e7b986152264508fb192364708cd0b311a23cc33146892e0a12747a8dd02b3fc5a8cf15a2f4628688f93dc274558fd12e38ce50b11fe2d47b8f512e2bc619e20c33145a8df1fa33cd90e51be3dc5e8c5078912344b52cca709713a1e4668c31a23245c8b11660871227b96a15a2e4438c53647f9aa16a264548830a1152264f71723840342bcf713a26c5c95a1de0567b8f21e23147b8d11626685c8bf1863344c9b21b22bc798991663d4708a11de4f8578b51e213a19cd91c24396e18a2b4748890bd3042b4b90b90b92446f8f519a3f47515e15e588488e10a326c578e91722249d09b1723d4748c516e3643890e1e62c426c798cd24c568b92d43046c8f107f2d4628931c62f47c8ad1ca3dc990910b52f46c8e119a1fa588c51cc3ec6c8f91ea1ea3145f15626c5a8f12a4c7)
(br 95
(k 9 21 0xbd1f63d46c88919213a688a537c2cc3d8a518e628798c52ac4f8384b5192192528778b52243c47092a112588648a91b26287a8eb344fd0ff1626e8688d911e3747a8f91a627cb914218e1a613a778c52c4448ff1761a22744f8af156384911ca3743ac688bb2945e87d88d0e60e2374492a4508b93a42c434ce91561fa688a11922e413630ca116a2f4d908b1ce24c6c9766a8458dd16a38c798f90d51bc6f8d30f318a548294c51be34c509d21d2689820fe3044b8204d517a314d90f5214364a91e21b2758738eb1ea1e47c96a3cc254628e91ea344fd0328d52d46f8a91727d96e11625c4e8b90fd2bc1f26f8eb2443f4a914207690a2bcfd1f23cc7f9e21fe314c10a51aa3e4788dd1725d86a8c91e22dc4f8b917a6c8788749fa38c76891116314c70891f231c4b8d91ba1b26a8ff1663043ec6c93e5a95a1d634c344e90b13cc5d8ab1b21b2568788a51e63841dc369a62b45c8c9304172698c11ea3647d8f123ccf)
(br 103
(k 9 21 0x1926897629c7d8c71562546c8cd16631412e31c5d8eb384a50cd0bb112254c911a2943ac699621761e2468cd1de5c9e619a5e85a8bd0f92cc4d8c51920d21dc468a72e43645a89b19a3e46493e1761725389b18a689be1e23345c8f30f334c314e50e12c42e4730a12ec7c85d9a2364b70f30bb2e4628b11f2224689821762bc638d312e38434c639621626e8759be38c778284a5162608538c71722ec598b13246884589b0ff2bc5d8c92f4e907c8b72d4778d118a1de60860932079192578cd2c42bc698b5192364bd0589663a4689763d84284298e2ec558930c93145885894218e5e8d90bd1a63dc728d92dc34c27cb91c6324c123c3e4264ff1421f27585e9e617a748f70bd1e2688e51b215e1a4748eb16a344b10ef1c66086098a05f2cc6299a1a23c4608ab294a30c71ee364608ab0c918a668f50971b27d86c8f91ee3b4538ef0e65a85d8ab2e41f2668c726c334559ca0a73247c8b50613d4264fb1ee3643ecd117214a2dca12bcad)
(br 99
(k 8 22 0x6088113a3a4224c91aa2c4224359c21127d8a50b13d4264e31be17a7385a9da1c63d4698649f6478648718a92d47b8991be2946685288f3ec7f9f21922f4548eb1e237c5b8fd11e3cc588749f62941867d9da3dc2f42245a8e11262dc619621c2528dd1523647f8c93d4950d917a25427cb51921023fc6c8c91227a85b9562a43245b8c31522f4fb26c2647e8698c93546f8f30a338c1b27d8e20af2d46c8a93a4a70e70853f4798f71e21ce7c87893623c6c8798589922ac7c8a3136364f50e71922f44c8cd0ca2ac5389f12e304a50a509b3243d4af16a264e32b410a3dc8317a3ac5a8c919a10a798d90dd19229cd32e41943847b0ab2f43d4b11ce1322f4589061222ecd50e11ea3f49b0e71aa26c8f0a516a3045889b2b4c5)
(br 91
(k 8 21 0x16a7c895304758b31b23cc698cd0dd2b44d8a114e1b234cf50a11823e4718719b26a8374d30d32bc30c990d321c34cb30b11666683e47a8d65a9a20cd2c42ccc11ea35430c7a9a210a7087e9422ac4c8f33bc37c688d30fd14a5a8e5166374758699e6274778f93a43347b8d516a224548a71be11e354d30d538cfb0d51823cc264589a62947c8dd15233434c6f8d90c13e4d113a3c47181f4d91426184e8e53a4708fb2e41c2668d515a2646c8d10a31762d4689ea0b9364e92f4334304a10ee2f4798ed1a23642e4e90d1162304599fa1ee364ab0811d22cc5c9f6354c5)
(br 87
(k 8 18 0xff28c5c8bb1f22b43fcfb1be3a47a8fd07491e16229ca30a711e3e8b30b337c1d67b8bb2b438c778a7284c31b212a374508b514e2a4588b91b26985987997629c3a44f9fa16a27cf50bb2c46c99217a758953c44e8e31f22d42d4b91661fa478a50649e230c5d8d91665682b44d9c26683c9da0a52d4f50f10a33d4768fd1b24c9a20ea1624a8ad19a3e47e87e9da3441bc748911a2384558ef1723b4b50f11a23f4588ca1fe3e47e895162166768d125c3f46894a364c1)
(br 85
(k 7 20 0xf31ca3043fcc909317639c7f89d0ff2f4e90e91822ecef0d53dcc11d2294758dd18a3cc5c8f71ca38c142608e92eced0e31d26c86299a16a3344a8f71ca3b4e10dd02eca13bc6e9822b45a8e319a364fd0fd3ec2ec08924cb5176284d51b22c45985999a2e4f93a46f8e71c23e4728b91ee3b4568fb1b2304718fd1763241d47b8e7334304648cd2d4f10a90bb0bb354d316a3642d44d8e7314f5)
(br 83
(k 7 14 0x7f9762d46a8fb0d53e4598fd1621b23ecb90b51e22f45c8df1fa1725d9a224cb512e2745d85d9421be6c8e717a3d4599921aa1da598d10d52e47785996a698748ed1fe3dc4c8bd15a354c30eb0f33643ccd31ba3dc2ccff1760ca3fc4d92e1a62ec7a9aa1aa4e86a8c32b415a6c89d294c5)
(br 89
(k 8 17 0x922b47189d1f237c668670fa738750fd17a5a8a512a1fa728cd17c6e8338669aa2d46485a98a0c53f45a8689462ec2ec779a67a87e9ba378d334cdf3d47c8fd0df17a3787a9fe17a3f47d05a9be628698e53743f45d9aa334770c10c1394374769463a4798cd0fb37c2d46198a1f630cfd093354648fe17a3143d4d31da354798628d11aa4185c8d13ec344f10d3176648c30c518230cfd0770b915a4285e92a3543746194a1da6299a4787b8bb0a3344608728dd1423245a99a3b42846489b16a6a8334b51221cc509864f83147f9463947986885093e6685e9ee17a3bc668ed05f27cc10bb1a63d4748fb16a6a90e0c11aa2c4d316a1823546f8fd30c374c90c3066182268a91023cc338ad0ef26c6f8b5334174428619ce0ba7a8a316a3847d98a34497)
(k 9 19 0x588d93f46085a8c93441fa2d4a31b23b4648769826686c98a2e43f46a9d22f42e4648d918a3a47689b394192192689fa39c7b8ed0ad162668b917a394f10b518a2f4f50b90d93546f8fd16227c27ca911e1d22c4c106091e1fc4597a07f3744485e9ea1125c8c11d23447d8729623147e8d528cd30d50e92c47e8c91ea1827c84f95a3ec5a87899a26c6892e1fe3543546706f1d228c698ff1b27a86a8ed0b920c354a30d526cdf0e310624c5185e9fe1fa4d8d51ba15a17a518d918238ce70a51fa26c7a87e91628cef1dc519ca2f47f8f916a2c46e8589d238c2c4c10b107b2d4fd06b1da324a91fc1d2448e31821ea2f4769721826a90e1463043b4b91ba1b25e87394a244628ff1aa18a3645e8e333428c488c119a5691e0fd1ea38c7d98a334608a916a35438cf90e31622d4ff0a53dc6892e1da3ec7b8d91d2344224dd0a138c9f30c07a9fe719123b47787a9061dc1fc428a50f51dc5e8cd0f53944f84f8c338c304970fd1ea3b4dd2842d46e8ef19a3b43b49f3442943bca31c614a608c90f5354c50e31ee3346f8d50c91aa4f83f87293e3a4772e43bc6f8c50de374314e519a3543bc768c51a24b95a10a3f47f8971ee17a688668971863fcef0ed1ca628648cd17234c17c93354314d923cbb)))))))))))

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 110 238 (Nat.shiftLeft 1 110, Nat.shiftLeft 1 127) :=
(br 106
(k 8 19 0xc31522ec5a9c625cf916234418a5c9ce1ce6485a9f61f22e42c4d11c2186648d71b6314a90412e4588cf12224c6d8499a235cbb0c325cfd1d215e2d4688a518a30c2d4f31f62dc779e20a73ec2f45c9c633c748f31ae2fc6484984d9723cc3c89d1e2324468b71a22d45397614a6d9ee15e15229cb71de2c42f4e118a3a47e8c91a214e0c51e4419e23a4588a90bd344bb0cb2d438c628ed0a53444c9861fa3cc498b51da38c4488b1322a49b3ac0d2658b515a30c4c8a91f635c688bf08932424c688c91525d82b4e936c35c9d31c2d45e85298a2e4254a90cb1ee3ec4d8c32b42b43898e15222c3d89519e25c718b7186314bb1b6698688c316e2fc2dc508b1152498871922bc2c4f10b717224c618bf26c2c45f94e0af3f42a4399ce14e7b8459721ee4689b2ecc1)
(br 100
(k 9 28 0x16633c7a8d71b615e3ec4f8cb19e578cf1822b44e8cb16235c4b8e13cc6d9fa0a537c598ad17a2fc588de0b132c5d8ab12e2fc738fa3b41c25d8af1563d4598c719635c6d8d91da2fc718e722c36c5986f1162f45f8af0fa37c631f206512a3647c9da3846b85d8d91f24b8e719e3d45f825cc12ccef03a8ef22c598b108b18e7485189f3f47d8cf0ef3b428c559b21563647d0d919a3ec7e9f215e364cb0fd18e294669b618228ce11c41ce658659f231c32c458b12fc31c25cf72cc31c458bb3843cc748df33c2ec7c8e11d2768508cb17e244678971f42f4738cf36c8d0bb1be32c19ce70df17639c6395e1025f83f4c733c364f90f90c72b4558cf1b62e4e30c717e36c6792a4d87c8e118236c7e8cf0cf37c28c9f0638df284478ed1f62ccad0c10de33c3e95635ca909713a3cc588fd19e3343849f17a1021ac718ab17a2a4678fb31c3b422c5e9e65d8668eb2cc7c8cb2dc274728a30853043b8cb1fa1726f84e8db1d425437ccb2c4768798df16e31cbb0a50f60d6518ab1766c8af30c214284429fa2cc3f46f8f717e5d8658bb12e488659b216227c364df2a436427ccb13630c558b32bcc507295e1ca5989b14632c6b8ab16e2fc35c598e51de1d47b8891da7584e8db1ee2fcc10d717e33c4d9be19e3dc598ab1b66384e8e933436c6389d15e618678bf1da2b45585f99631c7b8f5364990df17e2cc5b87e9163dc558428ef16e254559761ce1ca6f9220ef2ec4e8a914a244558e615a2dc5f89131cd1)
(br 94
(k 9 25 0x2fc618ef1b233c7c8559ae2ec738f70559723dc7c8d71ea1221ea4c8d917261848889142698eb1f66f8e10e10fe15e5d8f71ae3d46185f9d61764b8619ca2d430c4b8ab1763e4d91f6798718ed0b934c7b8f30ed3ac5d8a10f339c588f507310e14e758911620ae578c336c2fcf928c3643a4c31ce3c4768f30e73dc588bb1f23847d8478c71d63c4db2b41a65d8c71be394778e919e3b4798e71ea3e46b85597e5b9d631c4888f1c62fc5b8cf1be2243ec638eb34c21c538cf18e518e51561be748638d33b4244f91862d46d8d70bb3cccb0f30af38412e6189912234cd709331c23c6b8e21e62cc559da1da2ac6b90e15e31c699b61c25b85d8ab1ae30c518f71d6264e73042ec6f8f91ca1866d8e10f93dc7d8ab0f71462b45f8df1c62e4eb0489ae2ac3ecbb1e23ac769b217665832c9f15a1a45f8b91ea2ac5b8cf1866994a1761ce2dcc10c12d42b45b9a62c41322e45a8a115a2ecf11122c47d8ef1f26f8678bf364d1)
(br 104
(k 8 21 0x11e27c778599e63b4528f51f23ac7184d8cd1263acdf1ce1be14a668bb15a65827cad1be69839c870813844c98e1be2a4788eb1a62cc5a8c11ce1ce2d4cb08715a24c768910991f63bc9531c37cbb2ac162778c11e632cc3095176166798ef1323e4768559d62c43aca50f93343bcf50cb1823b4e70932e432cc329c2b4658d31822ec478a736c2e43d439cab3043ccef0c71de37c588f61822d48f14a30c3045a9965f82cc438a918e7b8d30b937c5d87a9363cc1824d8df284618a50cb0f72cc4c99a14a3d4718f910e5a82d4f715230c5d8ed1824785a8ad2ac3b4bf0c110e30c668b11523e4529de5b85d8751361765c8548ce174358b10b53947986c97e30c5285b9ee36ccf)
(br 96
(k 8 22 0x15e29c5f85d8c73b43ec779021da7187989311e1ee5f8af1ae0f3214579de31ce11ea1fa24c990d91c2132176658bf0e329c931de7384c8931763dc748d71e234c314778f73cc172768f72348709b17e18a7388f0c52cc6587988117e5386293218a3ac3e83ec7b2bc4c877136769560f721c738c532c768ef1163ec890873a4558738ab2a439ce30e7364518b319a1962ec789261ec2d47a89517e35c769c21fa2cc6b8bf1da799621661361e2598ab3147a8e709b14638ce51160e11e4448a32ec24c508af2a428ced0e131c31cd32dc16e22cb113a29c29cd908b35c3844d8d72ec39c7198e6186b8c30a12344c84399631c5f8ab08d1ae7b85f9622bc18e6195a3b4db)
(br 92
(k 8 23 0x5583e48530c66821cab34c7d8c70cd1766790a3147d8e710e3dc538af1763346c8c71a62943345d99e0873e4ab3f439c6c8b11f234c618d71323d8679c21b23d45d8cd0f72cc6285d9f2176558e117e35cf30cf18e3346b8eb1761ae3ac5d93e2fc33c7e8c71da3b89b1a617e558fb04f9ae39cd90d90bb33c558d717e34c639267485f8b10c313e6b8699ee3f430c669ce1ee30c2acbf3b4708fb0d718663946176364738f91c23f46186198e3ec6995a1661d6618c71422ac698fb1ae1ae1be7999e0f71d63f8df18e1dc508af314b7)
(br 88
(k 7 18 0x3cc768ad13227c7c9b22cc7b8758f716627c4c9ae36c5b8788a509b0fe3c4af1ae30c5a8bb1b2384cf30c4a8f91662dc5a88714a27c538f71123843dcdb3f42246f85a9ce12a39c3d44a93a14e5a84e95e7585d9ae2dc6d9961f233c5b8df0a132c5d85b93e17638c659ce30c2b4619b61b61c64c8fb15230c9d3342d46d8df1ee1962b47b9b23bcbf0df0753cc7d8490e218635c678df1ec4c8e30e32dc3ccdb0cd32c558548df2ccc5)
(br 86
(k 7 14 0x7087a9ce3e46b85d8579962cc699f61ce638759863b41967d8eb36c1c25d8e315e36c5b86d98e39c5a9ee3b4bb16a3d47d8598a108f2ec639a61a6618e307b2fc788e11f27785f86d9763f46b8c33cc34c5d8bf1f22ac528cd1963ccd9)
(k 9 25 0x5d8528d316631c3dc639ae1762243c88d0ce3e46b99e7d8bf18614a33c779c61f632cdb05299e32c5f9e61f632c6993a14a2cc618db1de274799d60639962eca115e2fc798c325415e7d8cf2443dc3eccf16631c5f9321a62ac528eb17e1a63ace50b71ee7e8a70e90a13ac6b8e11a64e83ec7596e142698db25c2947c8e11563dc788e51a616e428729ce29c7f0b71c2196558db1ae2fc5998e1fa0892dca119634c2dc508f21c23c4fb1b65d827c931862ec508a70c31a6659220b71d27d8cb1a61964887089f14a2ac699425798a1863e4798d71a612632cbf0e313e4e85f9ee17e6786198e36c1a65f9461c2294a10e10a136c7c8c31ee3d4738e30cb1f67995e1f23844288f11230c6d8cf0fb3a430c7d94614a7997618634c0bf204788eb314f31c618a32cdb2cc0d2788a31ce09d146598bf1de294f31c2126448fb07314632c7593213a5d82cceb30c264d32dccd0a719618a5589b1ea294c519614a7385292a3d4498971361966686593a13a294ab1be6186693234c7686b99e19a638658c704f986529461461c4468d313625c4f8c314e32c6297e2843cc518529ae3145f8cf19a5d9b21d227c34ced17e32c718488e12ac364798de0f327c750a70f30d929c9f0e12ac7b1121a67c82ac579f2112698d9196618698d91be17e6599e1c23ec478bf14e1e6658710a7284b70ed1d634c7d8f70f3364738fd0bb32c6794a1f614a33ce30a120c5585096616e758429861ce3accb0cf364699021c213e768558cd3e4738b31d61a65f8f30fd1f2618cf0a336419a798e716e33ccb2646d96a0f72cc7c8bb1d6176738ed1c23646b8c71a61565f8738c511a3946b8bf19a3e4679d21d22ecdb0e117e36c6c8538bf15e6284c96a156468d73cc33c6b8fd1f2384598d30e73ec33cf70a133433cf31b60ce2946d8cf12226c6b976518294f90e13cc5d8ed1d62fc638d72dca9)))))))))

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 111 238 (Nat.shiftLeft 1 111, Nat.shiftLeft 1 126) :=
(br 105
(k 9 29 0x76394408630fe14a2848b0862b4394318ad15c38c528ab3bc38c508e70fe4a8568b71342e4568d616e2ac569261423b8618b71f23a85c8ad2243746a8cb16e7b85087b99635c3186f1ce25c7a87a95a1ae1ccb70a52fc6186a88917e32cb90891aa2e4779565e8264c10ad2e4648568771ca508dd0b935438c5096e1ea3ec648ad1ba4d85b8e107f3b4728c91ba2fca52ec2ac5e8a119a3745f9a20bb284618d116e1424b85b99a16e30c5c8ee1da2dc688c1156334ad0cd17e5e8559aa32cb10bb1da38c558cd0c1344294e50a53742dcc90ef30c25432ced2c43946895a4f8768e3192073394668e31ee5287a9aa1aa5f8658c920432c5b9e20f51c61589514a3446a85f19a2b427c9330419a3b4308733048f02f9c6344b90ed1622fc5c8c91a24b94e1da3bc4f8b709935c7b8f91c61ca5c8fb0f93045887d8bd3842acd51ba1da3e46e99a2fcb302e4e31623b46485897a1f22b4d11863a4778921ae2fc568c90b12542b4d113e2cc748ef186368354f91da1dc408c915a27c6887697a17a4989b0d129c324ef1660dc3d2bc2f45885f94a093294ad0e314a3749f13613e2c45e9661de7985c99217a6a8768c91622e42f4f11d23ccaf1a2628538ed1c62cc738619de3441624b8d114a5e82f4688aa7b83d9920ca204648f11a2224ad0e31623dc7695612e3dc7998a16229c3e8f717e3a4668f318a2bcb90af1723dc284b33746a9461e613e2ec598791ea3c4fb1ba3542ccc51c621c478224cd1762b4c108b2f42f47d99215a1ea5d8cd1925c99e0b3214628931323040d2608e11f6234728c52846a84299239c334d115e3d4db)
(br 97
(k 9 25 0xf31aa3a47a82f44e9c60f23dc3b96a2a41522ac4c89716a194e335415e718d51323e8cd08312227c4c8ef3a43d4749627c87a8f90f51565e8ed16e17a33c7a8b113e2dce31ee1622d4478bd3cc2f4588cd3bc304548d91c26a92a06c9ea5885a8499de2a43d4c13e43d47697a07913e3a9aa1d2648cd284264558a316e18e648358950a617c4b8772c4dd0f30b1374778bd19e3dcad0f70bd1ea3b4e31d220c2a4ad0f33747787c8cf3343d46e8712c42d4668c11b24f8388679061d4769aa598678f91521ea588990509f27187a9e61ea56823cf919a31cef06f0e9204334e31622344c8b50ef1c4b30b1031364638930c72547186c93e3e4679ba0e328431cef1ba6a9360e211a7b8ef1ca3b44a8c91c6264588488b119a264758e71567c86c8fa3a4568f51e63c46a97e11a598bf15e2ac518e1394718f91da1ca3b47092a13a758ef09d364304dd0dd3243644b99a0a31663e4769ee25cbd013c493dc788cf1de5a86694265808b3649d28c5b8b315a26438ca11de1de5a8e51f21421424589115a1ac6c97a1425d86c8bd13a2ec5685e9ca608508e32ac284cb35c1fc6e8739da31c5d8870dd23c32c3c48f10e4e8429ee10e6c87c8d91f42146c9aa16a3b46a8c9284274638d51b25e822c9f15a2eccf0831ba1ba4f8911de3b43b45e9ca354b32e417215e4084d93a17a65843176196384328f62b4f71e616a2bc6c9ba3ac7886e8f133c364d70eb1e22645989b17e6a8338791ea394cd3142a4568c11b23242843a89510e6686689717e1ec8d0cd3b42045688f3143b4d50ad31cdb)
(br 109
(k 8 22 0x2d8ad08e3bcc519631c6c8d53d4344628c115a3282ecf52441ce32cf515a378678c71963c8628b7182418658c719e3446092e176304a10d119e394438cb1aa468314b11662dc688cf18e4d8fb0d138425c3acc70a1304468b31e20e52b4608831ce5d8fb0931f66794a1b22b45b8f713a1625d8ef16632c43876942196548d506a8cb1ca488ad304ab0e71de3cc468ed1a2314748f1097304568429623842c4688d515a162628e12440ea628789de2345b88f2942c4cb07a90e3c4528c5122384a91f65f8608d116e1323a46899e0f3166508851ce2544e8bf14a768284bb3946c86c9ea5785689d14e36424cc70ad2fc2bc6c8bf22c264c10751e631c850ad2c45d8a90cf3142bca103e8cf2b49f1aa6485683996e23c508cb10e234086568b70aa162284b31964d85b8488a92cc4a8c91fc24c7698a1821e4ef1a228ccd)
(br 103
(k 9 22 0x2344a8e71ee294590d93d432c6c8e9374344f307295e2947592e1ee3447596a2ac5c8e11f60f321c2f4628b91aa3a4708a91b21aa558c10609c63547b0c50b922ccb2546704d8cb2bc364ab152394294c51d23cc364798e52dc38c2bcbd1523146a8d928c1e25196a3a84e8c50658af344b514a17a3145a8a5196788b31f62642f4d90791e23644e8c72e42946a8ed11a394358d9384394689d21a22e4f307d972364748811c21ce5587199616e3d89b09b3146a92a418608971f6364418639363b4748658c524c3b4749c61a2798748659ba364629466485284095e1b2648d109b1823246c8e51667087c8f52d45c8364e114a2e4ab2b42b43ec4a8f315a608d10ab29c2946c8d132c2bc739661ee6286289914a354738f51e62ac599720ea2ccb50491da6493e1ea29408314a5795a32c478e51d23b47a8e71a27086895611a2b4788a51aa3ccb90f31da648688af3ac39c7a8b92d46e9761f6324798a917a1263e45e9822e4106558b91022245e8b715227cd90548f626c5596628ccd)
(br 101
(k 9 26 0x19a3143042345d8eb2d42d4a90c73342cc5498a7a8d10b32e419a7d8d705d9f621c53893182314f51a2708e30c51267685c85c8a121c688f918a1bc498fb3bc274549d67a86f1f23647683ac4689d1d2739221ec1163e89d12a364748b33747787694214e3d49b0f5334374d10cd10e3d4b90cd31429c3c88d13a578318ef1461de758af18a2a4b50d12fcb10cd18a091374b112e3046c8e50c5384768b917e1ba2d45f8249727a82a4b91ba7c8f70a70ea2e44d8e11f623c628dd39ca50930f23b45c8a907b284778f70871f6448468a93e43e4d10cd1d26b8c52f421c5c8d90c13340fa738e910e16cb1142152234488e91363e45c8e10c13b4f11a21ea3c4ef0459ce25c718b1142334c507c94a7d8af0c51826b85084e98a136578b311a344639ba4f831c6c9f639c7a8ef03f8911e4ed0a717a3b4778d11b2608528fb2742a45c8d12d42444a8b116a294dd0d91ba1e4668f528c1e4334670b129c529f21ba2d4af0f5152284748e31f2728738a91122cc778ed1b21f25089d16a7b84d8e135cab012e628a93dc608a53943d8e70bd18a748e11723447d8629ba3ac6b86b93e364c9)
(br 93
(k 8 21 0x3e4bd0e51f62f47c9ea14238c768f922c578f7126728f917a3bc4a8e30e13a4468f5156284769821c230424cbd16e1f6778498c13145a8528ed3acd70c117a26c75891132254788a114a3b45a8f73cc6e8558bf0f11522fc598e539c29c5993e1e23e87898a3e46e9aa1ae2fc7d8891e2122558ef1823cc2f4e908f0b52ace10bd15e758384e515a2d414239916638dd34415a7c8a51ce3dc2fcfb1823d4628dd0f515e2347287d11e27c6e9aa5c8498a11da3d45e8c70b9314738dd1aa244548b528c09f314689ee304708bf0f6354354eb17a16e798689de10a7d8e90810d214c3396a1d2528609da374c9)
(br 89
(k 8 23 0xfa6c8c10d93d47b96e2ac798ed1623c43d4b91ca3843dc7697a1123c4748b915a2947a9f61c23e4b51ce1ae1e45e8b91626a8748b91f228c588a513e214478833743b47c89f1563a4568589ba1da5086c8bd1ae5b8608f93cc5199a1623ac5c8a50a51cc468e516a2b44d8558931b26b85690637413a508d928c19c558a11626698e1ce3bc4c8bd0e21f4588f307a8be1bc388ef1f65684994a0f924c6c8bd1e235c738448e726c548609c2558548c11ea39c748f6162244448fb2dcbf08319a39c6c8e10b13d4778339aa1b23b46093e2f4c5)
(br 87
(k 8 20 0xc50bd3bc738e31720c92fc6b9ca16e7d85e98219238c558fb3a42e4d50c11aa7a87a9ba3641ba3a4c91ca28c27cb91c2364ed0254c513e2c45e9d63ec3ac4189f1426887d8c92e4344e31326889d1de132538f513e24c5b8c51ca3dc718e11f63583b4eb1ae3145c8e91ee38c3acfb0c1324798dd22c3bc628c90c9344729361ca3445e9561921926b85e8793446a86897e3d47d8dd28cf109518227c5b8a51563b47280e2729722d4d51e63d47485e8d11e62844d8a31f63acd71ce1a2254538a51ca3a47a8b92c46e87d97e364f9)
(br 85
(k 7 17 0x933546b8dd0b72b4284b91b21223a45a8f10f93546b97a1b2588538bd1421f2498798ea38c3e4f50e32c44f87a9b26687484e9a21ee708729723bc5885b8f53642e4748f93b4344f12fc951f635c7286b10e2fc448f319a28c748798fb0fe3bc5a8a72c4284498d719a2b4519a22942dc538e1136374528ef1f66c98e15a1ce6a8d11d23343ec778d511e284539ea126264589ba1ba768b908b18e1ee498b12fc162368991a22f44e8bf364c1)
(br 95
(k 8 17 0x3a4718ed0e214e5b8b911e358588588c93c43a4e10f9304730f10e7304244e10f72a4314f3192152688f61223d4264c11de17a7487b1e2324304f30f1344830ad1f21b2738c50892dc3ecb90d917a7187099217a788788e71b2689161523cc2d4d11823243d4d91624d9f23a45c8e114a3c4274911922dc2d8378c916e4585c8c91ec3a4789a215a3443c9d61927d8d528c1127d89d0f21de3ec6a9162dc3e49109938c7985b8ad1ca648e90f91f63a4648e116a6086a8b716a274d10f31923446c8b526c93)
(k 9 21 0x931b23bc6e8a128c478b51363a4728d51a23343cc688f508b364c117a19a354608b93e42f42f4c918227c588d118a2e4970c91ba3b4568b11d22d47387a99a1ea24c7489b3046a86a8bd3c42d4608609b23a46b9f213227c648bd1e2354738e51d26894e0e306110e29c3e4d919a398438e71a23149b0b917a3d8778d517a324748f50de3cc739261361d22f4a712641839962338a30e30ef11a3442e4539c23142d94613e0be518c6344a31ba3d47487b0d123c568708fe1c2234870a127c628e60f6418688f324c4d9ca0a736423cf90870fa3545e8dd24c35c768dd1de3847d9361f23844d8b11a24b98218238c498a51e61d24f86894e14e5186889f1325686497a2c42f47c9720a11ce519c24e8628bd1a21a2648f30d53ec3244d8d71c23ecc10e714e3bc4c8fb1a228c649623743e4508dd17a3bc769723348b31c314718c90e13a438cc116228417a7c9a210a788428274851ac488e11d2284eb0f918235c708c91a23347b03d8970f72446089f1a2418eb1426c8608448c931c748f718a334182418eb1426c8509a2398638f31ea35c4e8c11da3ac35c538830f23244b8e71a22e4d91e2458628dd1a22d4728e71f211a608fb1da31c5e87699a12e3347d8f31ce3a4638d1182648608653849304e9ae39c7d8b91ba2f4788284dd16a2f4c90f31923dcc50c51163b4eb0c9344669460a1364294d71a23dc344e50dd3e4708f10c91a22947098a142364468ed19a374448c93043747a8d91a23e47187898a394c726cb7)))))))))))

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 112 238 (Nat.shiftLeft 1 112, Nat.shiftLeft 1 125) :=
(br 110
(k 8 19 0x2dc2bcf33dc3145b9d61d2558a309d15e658629b61966a8d70f312a2ac2c4599e23d4738569962dc6b98218217a314cb1f236c6b92210a28c4e992344678ab2dc788830f625c578a71d61aa4f86490e2546b82189f0ab132418731ae6586496612a156368a90d629c2c8cb13e354a30cb17a28cdb31c16631c578bd1a24189b0b727c6d8950af16e3b46589318e518658cf24428cc10891962dc428b515e28c4d87f1da2ccad1ae6982b4db19e1d65b86d88325c788c714e3042bc638db1a2658c90db23ccd)
(br 104
(k 8 22 0x3b45f9d633c28c5b0eb184368ab1122141b44287595a5782d4a31cc162578fe17e33c579521aa2bc790d515e2d4738cf1ea4e8338f718a35c559761421ee6a8951ce1c45c8518853245a98e18e13a738cf1aa2f431caf1422b4cb06488d2ec588bd15e3542f4468d52fc5a84389518e2a46a8b52e4116498af1962747989b15a15e2d4bd2acdf037cd71ea32c618c918a1965986191a2f8790b3186122214c91022bc628599620c90f2518b13d4568922d4196598bb16a2e4628811863a8648b319e2c45c8b51ea4585287795e2a4568d716a509ca1ae37c5e85897e1665d82c48914a394931c616a2f4568d72bc619a60a33bc658df0b12ac7b85597e39c32c6f8f731c3bce50c738ccd)
(br 100
(k 9 26 0x1662ac31c5b8d71de37816a498a73d48f0e71141a46299e1426f8298ab14e38cbd0a31661045587194e37c571da2745098e1be538cf0a732c29ce30a114e478438a72dc22c539ce14e36c659ea18a36c678e61be29c5b8cf24c2945390612a29c548a12cc0ae538630de1cc29c691062285c8e519e558ca1ce1a4508a733439c39c4e94e3b439c8f1061ce658538a50c72644e8ae16e2ac528a92846b85e8a114a2d4b308514205b254c713a35c3d4b50b516e4584a97a2ec65840966228ee0b931c304b30b92542cca51ae1826786793a16e5d85d8d91d631c7b9561962dc5d94e4485b8a70df0eb32ca909323c4c8a50b73042dcb90d32d42dc678cd1d235c7b9561ca5187b8d31b2304519663d8628d716a274768f709d11e2e8cd0b73bc274a330c3043348f14e274528789ea11e2744a98e2e434c7a99e36c182779661526f8c526c1bc4386099e19e3b88f0bb0ed2cc478d33dc3a43b99a1b63a46789b37c2e4678f51d614630ce931c8d0b31da22c4c8e31363d45187796e284538db1be19e3d45b8bd156658638c11be2d4d718a4f829c619ee3ac548bb1c62f4638cd1da32c6d8538b71b62a4df0f533c31cd70cd3bc6297e1de3343bc6b93a2cc698778e73642846c8e71ea20ccf0db1b25a8788d9314364a30cf19a37c6988914a5386f9721be364608d32f4ad)
(br 102
(k 8 27 0x1b62946a8971b2508bd18e3946789516e30c758f11ce19e1dc6c8db11e26c7495a1d236c4d9f215e24c4d84989b2a45e8e51b2284f30e916e7685689b3043a42f45b8a51e2364768c726c4797619e31c618d314226c498ed1462eca70b705789914a2d4518931ce748b71763e4f30c11e228c7485495e16e5d8c726c274759860bd30ca70b71b630c950db284ef0db1da254618cf0a90ea2544b8a315e2949b0f331c28c5694e718364951ca2a45e8c70c316e31cdb04e8ad1426d95e0652dcf31be13a31c5d8bd1d6749960393dc538284cf152268e30cb12638cbd0f71263cc568cf1d43dc719de12e3aced0569d6284498679362a4798df224204768cb1f23bcbb04c9962545098e5f8788538cf15e498639f21c65d87b8e312a6185b9b613228c3e4c31e638c38cc726c2dc798e732cc5)
(br 98
(k 9 24 0xc118e3ac728d91662f44287b94e1b64e8ad0eb28c394951da0873ac354c31662ec274ad09d14e1dc810912142cc8b0c71122cc678f926c2dc7c86b25438c618d71de2b4a33c417c568cf0b61bc779321d62445d8d9146304379261b24f83189310e33c31c2886393a3dc32cc10cb2ecf513213e3a4618b30c12c4368bb0c12bc5e8b61162bc2bcc10e331c17cd917a0ee5d8ca0d93547b8af18e3a4658991763785285c9362ec458a718e3c9ce17a2bc31cf10813dc678679b611633c578de1462bc679ae18277839465162364618fa0fa35c990f73b43c46795a0c13649f0f10bb30435caf0b131c6c9ce418658f315e35c35cd91de3b43b46b9821da7587599e13a2b4e50af3dc3a4a30798c12bc5187a96633c5d9e209f364728f71766186c9b64685c83688d28c778a715a2dc7687199e2bc2e44c8c13dc3d42c8751222b4b30f51b265832cbb0f1354608af0b31b2568bd39c2647a8cb1ce38c234eb19e6182b4d936c9707796e29c638e313e1462bcc30ad22c4989b0e7394658729b615a354d928410a6089319e1467289715e2cc618bb1b65f87984e85f15a28c304bf3e4588ed14e36c3c4ef0af17636c618bf3dc2ec6c8c335cb5)
(br 94
(k 7 20 0x2dc4188d38c558951427c8b31e23ac568254f93046f82b4b31c66c8609d21be5087515a2d4739663d4728f91e63a47b8b7186186638e33542b4619a61ca34c758f918e1d2116224ab16e244598931a66f8e32fc8b15231c5b8b91ca2b4558890ab14217e5c9be304224d303d9be7687689d3cc3c4e30d32ec618e91de658458a91ca3646384897e34cdb)
(br 90
(k 7 18 0x638a717639c618b31d6748598ad14e39c699f237c3e4598f30873a4698c31722b4d50b93645f8f71d2698af1722cc458a914e3646a82344c9d23ac788bf31c568ed38c1866c89f1a612a2dcb11d23b4538c71be6b83c4639aa3044a8f71b217630cd73bc12a798ef16638c5d8bf13228c7b8ad1ca3046f8d91727a8db)
(k 9 29 0x1162a4659ea2645389731c5f8bb1da3c47c8c309534c1a62cc4d8a71f2588bf3dc2c4799be33c6b86388d1ee6d8588f71ae3c46f8cf1a630c6593a1ae162739c619e2744a836cb137c659d602acf52c44b86193a264c71e216e33c659ca7787a8ef1ae33c698559961a64e87a8cb30c18e518df2c4d90b71b61766586d8e31de27421c8d08d3e4c70ef1960ce638a713a39cd90931ee2ac3dcc31b638c6c8b735c32c6c8e918e2dccf0e71761626c84e9962fc7b8e537cb9038ccb13a3cc748b939c3949f0a916227c950d32dc3b4f715e2fc19422c5f0589ce6188d15611a5f8d30d926c3d45f95e638778b91a62fc2c4e333c6f813e7b98622c748cf16e37cd73042dc698cb1863644e8798eb1a62fc5b98e0f237c6385d1c634c27c7589d0ea4a84a8b23a41e26c9063cc5f9660a731c34cbf19e364738f51ae38c990f11961d2638749a633c6f8e71ae3d4a90bf1e23e4738ef1ea122718d730434c37cc118e33c7a824cbf2ac7387396e17e3c4a109b35cb107b90a304778b31b21166786c96229c2845f8cf14e2ccdf0378df19e4a8d72a4749726a834cd50df1e6658d71ee36c3ac4a87b96629c6b8d31c632c25cdb31c2ac658db1d6678354b316e31c3bcd70d538c748f50e92ec3646f99616236c5d8df1ce354cf2e42e43d4cb1de3b4798f90f53a41e65182f96e7183985f11a4787b9e217238c6789f26c32caf0e71be6b982528538e51962bc6c8f90d936c34c6d9be1b637c34ce71c6678b70df35c3646d8b718634c509ee0d939c508f31e23ac5b8bb0cb35c7b8f91b60b7394789860cb3c4bf3bc3645b8d31621c6488f106c91634c224b314e33ccb0d31562c45093a13a618bf354ad))))))))

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 113 238 (Nat.shiftLeft 1 113, Nat.shiftLeft 1 124) :=
(br 109
(k 8 21 0xf71ba3a4244d516e30c1ec6a8e71de3cc748b1172374cb1a2324678bf0ad16e3245f8ef186344679e214a28423cc30509da578c90b72fc3dc5295a17e67982578950d21747685794621c468439821824b85789a1ec3bc4d8c324c23c4f8548d10ce3a85532c6b8569aa15e10e608d529415a578c91662ec5c8d11822343f8d5196428558b11822ec708ee668608a91ea14e6483895a192668668c926c6187a96e2647098e1922dc5f8e10bf3d43d4c70c915666866976344d9)
(br 103
(k 8 20 0xd51562bc508449ba0ea5487993e15e5687999a1422ac5a8e72645e8bf0578bd3345b8bf06f9021ec5095a1863345e9523ace90f319a2fc538ab1ca30c37cb51da2dc5484d8b7314f108d07291a3344c9363ac5a8d30e51e25f8c31aa608698c10af0af204368a9334e10a915e152758c117e3746f8e732c384568e70f1314798f516a28c5b8579ca3742b4608b3334384748af34c3cc738a719a374972c416c1f4e91ce3747a83e99a3946287a96a2a43044b8673bc3b4d33243cc314eb10e2347387596a10e6e8c30af15a6085a98e324709a21ca16e758cd1c2324d7)
(br 107
(k 8 18 0x689b234c648cd18e1d25f87884e98e34c668af0fe5c8c318a3dcbf18631c788a713e2cc668d11d63cc7b9be1be5d85f8cd1ce2f42f4bb0cd1a25884e8af1a25c8758cd18e628689921921a2668df1ee2eca72b4176569c21e6116648d319a1be5d8e10c9142364708b1314a30e91862ec628d11c2324d50f104993a314528633645984e87d28c698df15e13a1a6588e11e62e46293e13a37cbd0d90f234c6f9a21d61d6698df0d11e4598911763845192a354b7)
(br 91
(k 8 18 0x3442e4cb1827b8df13a618a50cb3d43c4e70579e617a7a8df1a2468768df18e2b4628bd14a234790689be3dc518a93742a42f4d918e2746e876982648638df1ba314324728c532c324739b2344970639e614a688d91d6136628a9186374374a70e51a2374ad2d41926c8e50c93c4324b917a37c1126f9a23d43646e88d2ecab0c90c93647986c97a264374b91d21ee364b10d91ca6597e1723444a86896a3945f8549ba1ba5984a9be698488d30d3394324b91a22cc34cd90bb39c364478890c918c438bd20c324ed0d91ca609aa18213e214c51da2a4528ad17a3746a84f8b334ce1)
(br 99
(k 7 20 0x3a4264cd152798799e2196669d23c4548d91a62bc4d8a51a24f8499de08d1222a4789ce3bc7285799a24c6c87398217e2447b8f1294f50e917e334568bb0ea264b51d615e3cc738798e724c304499ea0f624c5c91219a2e4a50439ce1cc328eb16a3cc7888d196568d13b437c7b8b519a294c30569e23345f8e71da2e461876982364bd05691a1867985d96a15a788569362a4538eb0e734c2b4d91a2648e1)
(br 97
(k 8 17 0x9912e2a4bf1de3d4cb1aa3b43dcaf0f72d46e88f0b513e16627c97122394688628b522c3b4a93ac324658d11da2bc6e8e10f71e4488b51fc4e996264254d116a26c7b8ef1da2246a8e1192244cd0e117a2cc334e516a19a648f31d23446a9820b33dc32ccd15e27c4e8a91a23bcf10709823bc6a8dd2ec2c45e87295e15e4a8439521ba3346a8a925c32c9b08517a4c8488778f22f44b8e928416a5c8d51623cc408dd2cc3349f0b117a3b46e89f1aa26c9d0b51423b47892616a354798dd2ecdf)
(br 95
(k 7 17 0xd932ccb28cad14a2e47b8e5374608729a6122668df16a31439407724c791ce2747298a374334cb3cc24c12e6f9962d4568dd09534c3a4c50c5284738f53b428c2b4f11e61566f8951262947a8c50af3a42d4cd17228424428ce51e2334cb2f41f41c44f88d3946686318a146234dd1de3c4769921822b45a86296621c4f8f11d6334698a717a2ace1)
(k 9 27 0x628648569ce2e45286497a668d11de1ea304758e929c39c628bd3643d4e11aa3743aced0669923145e8ed1aa518628a71da728548729561924b82f4c928c3d4eb1ce3745c8738ef08b12a1ec548e51ee5e8a73c412628cf511e2a4538eb0548ef3d4b111a284648739ee3941427b97a344c10ab1ee2f42f44b9ca3c46a86a94e1ea314b11a20ce6e99a0ad374628d515211e588c1364cb0a71da354192778a711a24c6a8334ef2a4354953041962aced14e304748951ee588e11a20973947a9721722a4dd0c91aa192548a11461d27684b8f72c4354c10ed1823a44c87f1ba354a5314146304ed11e3946a87b1ee384354dd0910c13d4e72d4d308717a2e42844989712a27c5e8871362a4d51b23b42ac688e91da26c5199a1566981bca5156156768559a21424f8a70ee0d31d45388b08a3d428c4f94a10e4885c8ee254b11523dccb37c1ce658f70ed3245a86597a3843d4d90e70f3384538ed1de25c34c9f33425c468811322ac7a8bd0cb27c768ef0d313a384cd3142f4df1ba1723945686685e96a1e4758c93a42544f8749723d85e8e72ac2acdf18a374d52ec39c1d213e5c8eb1565d8d135434c5589f1ee3d4788e91722ecb10bb3cc708dd0d509f3a45584497615a708d11626686a8d30ed37c788cd1d23dc548f307512a588ad095374cb1b212a1da7a8ad1962d4688d51be364c10ab16a26c4188d152224748ad1da38416a7499a2e4728f71aa3646e97a578c50de2e4448910e92d43e8a71de668a11522c4758bd1323d4738f71a61726f8d90469e6608748a715e364728dd34419c4f8bb0b9176334e91de0e92ece71e6344d50f31d217a608d11a63746a9c20c10c12e4788811223ac5499a3846e8e71ea14228c6f8af1ea39cd33b4b3))))))))

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 114 238 (Nat.shiftLeft 1 114, Nat.shiftLeft 1 123) :=
(br 112
(k 8 19 0x619b25c8b11e22cc5f853992162274c50d736c69946224488778e70b53445e8c50c52bc30cbf1a6798688951522d46b8db1a625c528a10bb2e42e4bd0891422e45f9926f8558c50c53bccd0d737c7789714e2bcbb0a134c5e8d90d936c788f507895e36c4f98a0fe2ac4e8951de27c3287b1720927898604930c6d88b1a2598508af334ad0bd14e36c3b4cd09723c29c498eb34c2cc699e217a408569562ec0fa5c85792e3c45e98a5b8284bd0832c44e85a8f116e34c4c94e16e4784e92a2342dc9b1ae1422f4ad0b12e46c8d13543ac6185c9ae3c45f8c509b11e224568b91e6768df0c50ab3bc738ad17e37c6b8b92ec3bc5b8df2ccc1)
(br 104
(k 8 21 0x18e738b71ba31ca709f1ce598698e724c2cc5b8598b739c6906990261830c5b94e778668c7106284759da1422d4cf0b514e19e4d8bb08f176698759860b73d4748f1186334b30eb3bc2dced23433c4d8438a31de2dce71da33433c66986659662dc608cd14e2b4638f10c715a304dd17619e31c538bb19650839cb72e43acc31da4c84c8779da30c678b50f52cc3b4cb2bc15e2e4a30a333c618679963b4748ef1ba31cc90e70b32d46e8669de1b257828c8310e3a4598dd15a678698e731c2bc6786913e30cc90c318e334ed2941e6678f51663745c8cd14e2bc778ed17634c3b4c72c42d4788579de1d67988d1ce15e678739962dc5c9aa08117233c4899237433ce90dd0b53249f08d2dc24c5787b29c14e14c4a9766a8679966f858849986264264650c327c2c4d30b91b224c5d8af20c27ca10c12d42cc6191a2242b4ed1ce15a2945799e0ad0952bcbb16a224678e9354d7)
(br 108
(k 8 23 0x2f45889716a29ce31922e4628e91da3cc778608b917a598e70bd36c6a85a8db13e2f45688b0b52ac2acc50d524c5885694e2cc649a61de2c4698a10a127c758e311e3046e8b30c12ac628f515213639c7184d87d3746a9465f82ccb91de3ac39c5c97e1724184d8e71f43bcf51321e639cb50b51d64385885588f2d4738ad34c3bc3bcbf13228c5685c9b634c798e91ea5085c98a5b8778d30a11925f8eb1ea36c2cc588f510e568518bf374cf05b97e3142745589b12e2dc6d8c91ce294629461ea3d8b312a3cc29c528b33a439c5e98233cc305b8e92d46d86995a2a417c4d92216a468eb14632410e36cb529c2dcc30b515630c478a72941e421cc911e22c4199e16a15233cb71822345597e6587489d16a20448895162264698cb0cb33c5f8a117217a1ce4f85389b30c598539462fcc10a31d222c698cb23cd7)
(br 106
(k 8 19 0x1da29c638768a71261a49119e15a2d4792bcaf31c31cab14a3b431ccf0e93345a9e619e2dc6b95215229c4f8d718e2bc558a53ac0f12bc538eb1362f45a9e635c992f4678b71e62d43c8870b53a44d85694e2fc4a9a60b52bc5e8579ae2842dccb1a615a2d4ab0ad294e30bd0ab31c668b71a66d8798d31be2f42bccf1ce36c5b86999a3ac6b8f12c416a2941dcd33cc558bf1ae39c35cdb1e232c758698bf2c4bb05a9c635c3c8ef17e39c748d30df1ae5885b9b61c6798498e715e37c558b51ae27cbb04991612a558ed2a4b90b71be35c5489b0a13b431ca70b9106778509c61c624c6d8ab2d439cf11d66082bca711232c5f89f0b51a62a4ab09539c27c5f8ab1c639c6594217637c758d319638c38cb51f43b47189f2e4c9)
(br 100
(k 8 16 0x18e15e758ef19e3c42bc7889308d0af3b45a9661ce31c3d94e38c3b4ab0ed33c0ae1ecef2ec29c628e718e619e618e1ba468990f53ac5d85f8f333c39ca718a14e7187998617a33c639a6518518e30e3374a92e4973146187b14a1464e8528d30b21ec8f0c52241e49f0c324c6785089329c2ece90af374df0ef18633c29ce31e213e7a87a93212e38c7396a37429c678a32a46f982528f318a1be2a4cf0c51a4468c312a3d4558d31c63c45f8eb0598a718a12a679ea34c758f139ccb)
(br 96
(k 8 23 0xdb35cbd19633c3e8c516e638a718a2f44f8b116e7a8f31c63bc4d87a9e23b43c48d1be1e626c718e718a33c3b43096219e4c8658e32543bc4c93e1ae30c6597a2a430cad08f07a38ca70ef1663cc5e8d71c632c568758e329c4f33409936c5b9660de2dc3e94626c798df0a939cdd0e913e1e6678b11c635c6f97e0e9334788c30cf3cc7a8e30ef31c35c5e9b637ca50cf1de39c7a8bf0b73746b84f8cf16e6d87998e1d635c6d99619e35c5f8f51ba5d8638bf38c6f9420b731c7987587d0a331c538c51226e8c30c532c5d8cf0a916e314db0cb3b46f95616e3a44d8bf1ba314618e71da3cc778f50ad17e718df2e41666e8f11862c4798629c633c6b8db0c519e3b47a8e31b62c4799d637cb5)
(br 92
(k 8 21 0x6e8798ab3347187198e36c6b86d97a39c768c30bf18e35c2c4ed1861527380acbd15e31c6b8739866d87698a518638c31ea3cc3a836c9b1d22ccbd1a61ba5f82fca110a2bc7a8e72c47886e8d318e36ce31d65b85f86197a314528b11d20d6598579562846e85f8b31022f4254b11d2314d337c8314a26c478af1622dc748ed1d63bc798bd1e216e6687198e1c617a628e916e1fc6387d19a23cd30bb17a34c578911d23146389f1c66d8698cd1be2bc518b318e6e8768a517a27c618e335c990bd16e3d46d8e71be3cc38c6b9ba1522dccd06b08b2f4d30d71c6558388d32ecad)
(br 90
(k 7 19 0xad1ce2dc508993bc788679ea314538b732c748bd0ad3740ce2a45d8bf1ba738d32cc0a939ccb17a33c4c8c51422c4df0ad196284588cf35c3bc678c51a625cc30dd0b7314538d315a718db0579662ec29cef16e1762dc9d0cb30c32cc5162186718bd0bd37c6e9e616e2fc7a8b31de30c5e85e9ba35c588db18a38ceb)
(k 9 22 0x1ae508931866989f0f33a47a8ab16e2bcad0d70ef30c4e8bf15e29ca50d3142264558f113615a528699862fc3cc528bb15e658d733c34c798bf18e13a2944b9961e64c856942738568c319e6f8db0ad19e35c4a8991da294eb09b17632c5f9c61520e92fccf13a39c508af1b631c29cad1ae6e8578b317e29c4c8d71ce3b4758204bf34c3cc4d8bf048926598f11ce3b4b70b71ea618db1e65b8ab17e284548d31d639c6b8a514e3d42a45787d1664a8c31e2658618f11b61e62a4b30618d3034758f132c538d72b47199a17639c2dc1de7395a23c4d9a63a46687a97e1265984c8cd3ac15a698a31663c47583d9be768668bf15a3acf304b99a17e528f118e28c768911a618e758c310e1426f85195a1de37cd732c31c37c6197e1d25789f0c71161be488610df2845d89b35c2bcf116e7184484c8a938c34ca112229c5983a9e23a42fcf33743ac28c8118614a548890a90a93acad1221360be6e8d714e4c8b70c732c224b336cbd0c30f326c38854922224778798c716e3bc518df3a47684d9d62ec214538bf34c29c5f942122204549b60579d2798a31122ac548eb1764786d86f9a628c7586f9ea3ccbd0910df2a45786d9423b4778e9146224204558c719a798bb1a66584b84d9be32c638a119a3bc748ed1ba1ba698699460fa30cbb2642ec478c71e234c6e8638d32fc548ad38cc50b30ef34c5f8558bf35c6f8e31b63740833a46e8a9112254568bf0bf3c45988f3cc6d8e733c34c1ae498ab16e768c719e2fc6d8e71be38cbb0eb1363b4738e318e2fc7786d9a637c7997a1322dc6d8e33342fc33cd31561567385b99a1a64387995e3c43c4e3314b1)))))))))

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

private theorem one_case {q : ℕ} (hq : q < 119)
    (hcl : ClosedState q 238 (Nat.shiftLeft 1 q, Nat.shiftLeft 1 (237 - q)))
    {c : ℕ → Fin 2} (hr : c (q + 1) = 0) (hb : c (239 - (q + 1)) = 1)
    (hs : ∀ z : ℕ, 1 ≤ z → z < q + 1 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal q 238 (cells c) := by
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
      refine ⟨rfl, by omega, fun x hx => ?_⟩
      have h := hs (x + 1) (by omega) (by omega)
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega, h]
  refine hcl _ hn (single_fact (decide_eq_true hr)) (single_fact (decide_eq_false ?_))
  rw [show 237 - q + 1 = 239 - (q + 1) by omega, hb]
  exact h01

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs h3 h16
  have h1 : 99 ≤ x := hlo
  have h2 : x ≤ 115 := hhi
  have hc : x = 98 + 1 ∨ x = 99 + 1 ∨ x = 100 + 1 ∨ x = 101 + 1 ∨ x = 102 + 1 ∨ x = 103 + 1 ∨ x = 104 + 1 ∨ x = 105 + 1 ∨ x = 106 + 1 ∨ x = 107 + 1 ∨ x = 108 + 1 ∨ x = 109 + 1 ∨ x = 110 + 1 ∨ x = 111 + 1 ∨ x = 112 + 1 ∨ x = 113 + 1 ∨ x = 114 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed98 hr hb hs h3 h16
  · exact one_case (by decide) closed99 hr hb hs h3 h16
  · exact one_case (by decide) closed100 hr hb hs h3 h16
  · exact one_case (by decide) closed101 hr hb hs h3 h16
  · exact one_case (by decide) closed102 hr hb hs h3 h16
  · exact one_case (by decide) closed103 hr hb hs h3 h16
  · exact one_case (by decide) closed104 hr hb hs h3 h16
  · exact one_case (by decide) closed105 hr hb hs h3 h16
  · exact one_case (by decide) closed106 hr hb hs h3 h16
  · exact one_case (by decide) closed107 hr hb hs h3 h16
  · exact one_case (by decide) closed108 hr hb hs h3 h16
  · exact one_case (by decide) closed109 hr hb hs h3 h16
  · exact one_case (by decide) closed110 hr hb hs h3 h16
  · exact one_case (by decide) closed111 hr hb hs h3 h16
  · exact one_case (by decide) closed112 hr hb hs h3 h16
  · exact one_case (by decide) closed113 hr hb hs h3 h16
  · exact one_case (by decide) closed114 hr hb hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H1.result
