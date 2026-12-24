import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H2`: the first unequal reflection pair
has its left end x in [91, 91]. The x - 1 outer pairs are folded and all cells between are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H2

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
theorem closed90 : ClosedState 90 238 (Nat.shiftLeft 1 90, Nat.shiftLeft 1 147) :=
(br 116
(br 88
(br 80
(k 8 21 0x961745710e4e885a1e1be454ed1151c23c48492a39424a3949d0da398188fa15e2743988a9166e823d0b1c212a40c731de5e86b86b27c494849151da27cf50578623c45286d17a8c81888b09642c1ed1f1ca10e4a89f3f41cc444c71e20e65e86397622a6a8ed1c64c82f89f15e28c499b613a2bc42c7d1b23bc3485d9da1da28c49a122944f8ca16e10e2645708e16e34c618ce1164785297e11e26c650870b65789f43435c2f88f1b63b48683393a2947f04ea2a3fc7887aa4a1f471845a1a3e4828a539c2bc4d8a310624c4149f09517c768788fe29501)
(br 82
(k 7 15 0x21a27c870fe388f90be1944344f87f20c1f4828d6087434891da11a274770a33f43548c9111923046b88190b30c518931ee478499111126e820a428be212498fd21a4447586b88b887424708730f63f475a2a464bf0870bf13c4150f1fe37c928d709323ccb)
(br 122
(k 8 19 0x1f43b88f03f91e1dd1313227444c9b1ae1521562a48f11a2744c8971c435c850a91762642f89b2245f0d630c6b8ed06d8ee2443ea0e0f117cc70af13625c4787f14426c8908c9ee648d90631c63c4398849266084b9d612625cf9097214950888be3044d89508f10c22c399120872bc8788f1162a471049116348298fa0ce9184388915e43c3e9d60ee1f4769f211621c8532c3b48685d13a1ac8784e90e1524787d0972143dc8b88710a579061062144e8711ae4f82f8cb1fa454878578931164687e89508923c2d08f1061067c8ba1f2454448a911e26c7d03591e4b84d83592e212449232f42644293e12a1fc7c87312e2444688b27525)
(br 66
(k 7 18 0x1dc6b8ab13e1b6579ae3ac578f912e27c6309f3f435cbb09739c25c398af1c41a4578d713e688608710ca31c7884530c17c444af0fe45c638970b6898314971221f44f8eb022a361fc8095e3f44699204538c2d8ab0e20e26a8c73842bc25c3f95627cdf0c50be1ac8b8d50951dc24cbf06932c254e10951967c90e12e35c8987f13e3850b)
(br 112
(k 7 22 0x3886a344328e31172fc6b8dd09b0ee8487e8fa2126288490635438c6ea3222e1520e2579fe92841d1709b4047e9da1fa4945592a12a47c57a2a1060ca7f89292a1f48a9f213a21c498e30e327c8a90323e85826cfd0639269291520691828c769232344a89b10b24c4888989b12a4ea0a20a4944948d1fa1fa4a84889513a8a8ed12515e4546a9071c48f)
(br 72
(k 7 22 0x1da2e9131142f86b8fe4343e88d1ba1567e8bf08f08a11e63869a2e1e2778bf30c4f8799111ce44c4f9172bc3244f8fd08323ceb05315e3545f8ef03a0be1dc578bf1443589f0643243dc8f13e2fc8785f08a35c759760be44c3b8e73fc44c6b8bf15e434788789de1e24f8eb0ab1ac5d8b61de44d070af13e35c41a120d64241884d1b63fc3487f8ee3b44244aa2247c7384f95e0fe89889a0e4e84789713e0d62543e9563acdf)
(br 70
(k 8 19 0x4e9152268b8952bc2f85788e0aa424e5057a2e424858473f43fc4a85720a1547f031ccb414444af19c4541d50519236c88887a2e3b83e8498a342461a4a1fa4248a8424f32bc870550c74242b8ff2321ca4e8168fa0b64787f2dc1b65e8d920621257a1a13621ced08da0a4448c90b05a3c43884122a10e42d090950d642c4d1154943c4718ff2461ec7d07d434d70550bd4244587695624cf707d22621c7f8ab17e7c8478af10e3fc4585795615e4988891522e4948692330ce7)
(k 9 21 0x7526c1d44b98607344c550a312e27c498c20c31d426d132a426c1d4c317c44c24c971b416e8993a0e239c888db0aa0c2898650da30caf07398644c7788f12537c1b44195e3c49509718e37c8a8e71362bc990af09a3b45f86d21a374478ef21e3c425c478f721e2bd132241ee32c49a262fc3bcc31132223e4af11109513a1c46587544c5511311230c5489913a738619131112bc20a0e4386d20c628bf1360e24b83987f1364c8388ab1dc25c5592a0aa3d825c711362544c88321c2644d9520e52ac2a8ea0aa02b2bc3b92e3bc8d9120fe1ec44a0a7f8388750af21c4a89911b15245c4a98610e10d1144e93617c3b9fe0af1544a91924a4348a9127e82883891925c2b86d0f649425c750952744f842c3888939c888a916e4646590e0da1545b89f1fc1962a9171e2494990789de4444d8b7232479ae0832744a8a313625c4988b91e2323d8209160da5484393211e4645502d0aa4482a9fa0f61d447a0a758929172461ba3a83691211b375110b61127684c9e213225c4f9254341249507113e2bc3fa2a2221ec4f8950fe6f87684da1a2bc5589313e254c903d92a26c9d0759161fe2ac890fe254fd0950ea1c42ac890fe8284b9151261fc26c8b12a858d213228c4d8970711cc1c47709709720e459052741064b89f1323284b82b9322745d86b1ee42c870871065483692608327421caf0871b47e8578e247c498730ed1067192a0872745189f13225c828ea17a1148a8178323b432c868e216c1c4af06d1fa438888bd42c8942446c818578be0ee2363f88a91e1265791744c24c8a9b20e26384e89b12a23cd71153f4274478e73c4254df07f0ab22c51883136224ff06f95e22c8d9150af254454a914627ceb0891162a44a8ab13624c8589f4247d))))))))
(br 76
(br 110
(k 9 25 0x1bc388590c28ba2e92832a362361fc9b1be2244543fd1718646cbf15a2221ed1311b13a708be0be194448ad3bc2b50f09d2163e5072320da2cc1fcf718a274448d90369664a84188924a8586c952168388708c63f48989d1ce3e4498df2168f8494cd0e2404209091c22447904115613a22c879fa42c348cd1e213e848439c210e449190950722a455a2a07120c558691fc43cb70e50fe7c8394b92128688a0930ce928ab23246c7e8f90fd2364647c89322272892a1a3a8329172220db2fcd706540c0da43c5b97e3484b9f20ca179011112ac20c35a3225421c4288321246c6b9010ea4d8ad1744348d9091ee3c43a82f90f1161d4508ab3f427c4d91b126728e10931162ac4389f19a928498b31160ba4389f16e8aa461421be598bf0e23841d44e87f2e44648929415a25cf70d61341225c8ad24612c929261fc1ad0106b126494fb04b1f64e84387f1844644b8ef24a4488f8890fe1d48a90115226c48a366a839891091434878871a63643fca515e0b21b4e10b917e2bc70a2a0b33fc489f20ad1fd130d90621fcd70a10e220c5686b156848458b715627d0b0af0a51c22bc9347c2ac438af25424ca91127681fca52362142bc8d8d210421478a120823089709b1065484b89b13e2bd030af2464a82f8a137cbd)
(br 117
(k 8 26 0x6d1ca2261ea9191b2f412e5ea3e17a4a8728ba0da3fc829f21232f4c70e50da778c50950e51b47c8bb1e2929763648881d1fe2247082d21638c2d83d09a1b46287540c39492872a1615e81872a0e22230d0522615e8f8778c71ae37d2323444419d251ca414558d70ea3dc9d11f1251361c47797a2bc4943791a11a7180693a6a888871a4a234a906d095234818f94542bd190730de1ca35c8b09b20c26c8708323e3bcbb07f9666188195e1523e4ab3f440c4b8559ea3645086d87b0f2578ef10e01a36c548f909739477a2215e8c95a1de2547a9111231567c87795210e8c89297a0ee8199a1f225c7f8e30b90348288d0439e612c2b90b1013fc5ba2208d31ce504b9766d8df0b312e22c3d8af10721cc309713622c750cb1fe25cd905f10e2bcd50952a50d)
(br 82
(k 7 19 0xee1863f8ab02f97e4b8444bf0ee4385f8971427185f91912e3dc8307710e4483b467067224b70c31ee5987a84187f434379be32c871ca38c499071ee3fc434971c20de3fcc909737c37cb315634c619720d632c388771fe126918ab20a15644843942738384bf11220c508b33f423e908db05f0f25e9031de4442cc6d152394d7)
(br 68
(k 8 23 0x1ae41c7389d1be24a6284d08d24a7186b87a9c62f8719fe17e4944189b15e8f87185f20620c6f96e04d334618f510e2bc2fa2a3641f69288342c2aced0f52422bc8c9ee0c225c8a9251ee1345da220622ec8a84512140c72891a1612e7b835a3e1b4869251c41bc4649298e236578b70f137c334d71ee3fc9502f86f31c738df0bb25c8184a9031368f84d9fe13a2cc5b92335c6c8ed0c31f62cc4d95e17637c59a1610d22c378973dc2bcab44c25c0564b8450be6b8798d715e638858df1dc37c5085f1f24388a8df19a8b8828b3156738558750f620ced16e12e2bc5b8e70f67b8668af2fc494918f93fc42c3d88706d1bc5b9766582087b8c32222f4208ed35c84837a42186928178ff26c1be868d521c30c7e85f4550107715e1bc7f8cd1760e2419011423c4ef)
(br 131
(k 9 23 0x9524631c7183597e26c9517e3bc8a91718a2f8779151dc11624cef1ea01a0bc952b403442a3e05e25caf0952cc4844a80502e0a41d85f17640cd705f12a7f871042c499e63a8af17635c8784110b1762cc2d90a18e6185989b15e4343f89f3dc214972e40348f88522e48426cb312a1fe5e8c51da0ed47c90a121164252306b0ee1845d8710fe55842a1612a2b5154044244587f21e2bc7f88528427c6b8af18e2ec3c9ca6c9010ee3dc859170ca3b43885592a01a909150af1fe598b90ad2842bc850a115a214cd06f10a274c50970de31c5b87748d131011662844989b17e0ee2bc3f8f712e5c82cc8b8e71dc4d8de16626cc90e51fe43c9505f8a145cef10d08227c7b8e50c525d2346c1728d8930e638c10d2115610e414f90f94340de7b90321e46c869050ea3945f13a1362ac289e221a2ac579fe1564049085f9c224d150d71ea154468b922a599fa09636c4f8870e31b62cc858de32412c7287724c868910c31927885989b1ca3dc4a8af1f69083dc9710e2cd230b30b62bc7d9fe126254599566f85689b0b710e2bc950552cc4b8a117e3f519)
(br 124
(k 8 18 0x23e46c9191509b44d0d08fa2a7a8368ba314879563fc918d50754347b91f123454cd4348786d1863846a8c51a645481a0a394454868e11fe22a668e50b71567a91a04990e068f520a1151e4df101434ad09521e47c5088c8ce2cc104590f52b43a887887404464559fe1162cc2f922769721bc6d83b09a0de2f91312a3bc2cd0d23e1162cd1506f0fe2ac59a420aa439193f433439c638cd26c618ef1fe0ed48cbf0cd2542fcb30c337cbd0870e53fc17c8d0ff1fc2343f8ba0fe3688087f17e5e84a877115234488de0bf24c4da3e17e1fc498ab3bd2508b8d61dc25cbf15a2ac9d)
(br 89
(k 7 22 0xff0d345c789251763fc768ab1e239c69a2226c3a92522e818a10ab15a7e83dc7e8c345d210ad4041e24582b09315a5d88509113a81a1621640c728df0f11fe3644ba224350506aa2e3fc6488b90b27c5786b98636c4a8499568d84e8cb0ea38c5083c89d11a92a3213e3dc8b8df1fe0ee7283b9e22164848d05f1ae4047f93a2322ac829213f430d0d48c37c42c49a463dd130899031c66382bc618ae44c699ee0de2fd170bb37d15)
(k 9 26 0x2460a27a8f11230d44e88f9924643244e8da0da70810d233342b44e82d12a1b4468cd152196908751ec274284f507b3c448ce31fe0641a86f911144bd1230a21b4d502d92322232c3a8a909d3dc7b02215616832c3a8691ec4e8320f67f8368ca0d424c558651441ecd53b410c48d212220d48c86d3941d44248887b1e2465230f128448c350da2a50502ac828a21da90a462748c9fa2223ec44489a463fc315010bb13e254428bd43c1c2918f53dc3b4919be246444cd0fb2466a83147f12638c7b9012422545e91f40c2227a9e208a48c4f8bd12a82818d232424447f8cb1ec116275211563fc579fa1763c46f9422461ea909110f67285c8d51c23346d17c12627c898870cb045394878be37c10c1909311621c5109f13621c6d0ed0827fa460fe3d83da322a50d0e122e05910c188951ca43523123324434d513a1f63850b05f0f10b235d2312a2a5052222461c4848a9206144889212f417ca10670ea16c548852223684ea329299a1ec2891b23e4944f90b1562bc808f10328a22ac4e8f104a86a8da220a21ecc303b8ad12a1a992242254e10871262bc4f8ab11142c484e10e12542bc4389f324190234649e646cc71ee27c558e11be13e1dc43a1609f1947d87745c4303a85d3cc618ed28421c378458bb3b46491110d13c10c498c91dc4fa460832b47b81a8de27c0d4568ae0a25083ba2e1ecd507b09f10c4a8a915e8287688888a1561fd1720a1da8685910d48c2bc908ab2545f095242434274558e321a2344f89510cb703d98e3dc9088b12627c5b88297e10e2dc4f8e21c2414a11b51510b05932c314651111c432c8f8ee0bf444419c21067f8e30c717e1566f8fb176384ad05d0ab1e639c85877444b91112f43842c86d216394908bd35c2b49291f22a46c5e8ff35435c3891923647c47c8317e8284f8e509d4841746d20a2422fcbd09d1066d86f9051ae4549095a13e6690d48c97))))))))
(br 70
(br 84
(k 8 22 0x22a28c3b23cb91fe8587d8530fb48cab0fb16c31c5b8fb21e3346b05122c42d0d0d936c48c708ab1aa4151b1150a711e919c61f609624c39863144384e30431261346c8d60c8444b912a23c454a71ec4442ac80a4a25436ca71f63bc8912314e206478da16e42c738ff1be35c6d8d51c210110c6ba4611e8894a22a2b4888892467682784987640c31cb910b23c5688b091172538359de8381a88a8f620e8d88b1f636d130510ea0b45e84787f216558a509311e798529b622a2245285141429c5591111523d2312322ccb08f1a22448088c8f619a13c8b12530c7086688f2aceb08b10e29c29cb90b708b32c6b12a1ce5685591123cf9)
(br 118
(k 9 21 0x14e86a0e294708ab1f614a908278a2384e306b3cc8d88d9963ec47d2131c15c578892323143852120242c451051c22ac7704f94e3dc31c932220f6484868cb47c1ac3b91b2422248683a12134c7d83d9e638c498a321a42c4545c45410d0713a1362f8859564343f47b112294590ad44c14e2bc498fb1366389f0c71ec448a518c931a61ac4d8cb0be22e5590f0ad3ec10d1905921a29c8911729415a2190d0ff1568591313a908638f722e2ac1d90b0d31dc4fa3618624c858a719626c55a4677827c538bf1120e90d0ee13e2288d8fb12419a3ba421367f8838b20ae6583b82491257a0613a46c3d4af1263542bcc30a32368386290744c3d4d30d31229184987f0b27d8308712fcb30cb11f26c224fb22a1368887d89b48c14c294591ec48c4da161361cc5987f0f6908da0e229c1ad170c11dc888590a71b428c145172222f8218ad156908488611ea41c7b0ab14629c891052163f4a506d2324245388d9560e690a466d84d88722e29c308ab16602a404890b91ea56856917156405110b315e489f21be1843cc43caf0ce2b484a2207745c7105915a9088399215e21e5c855212808309b620e15c718ab38495)
(br 133
(k 9 19 0x1660f88d8eb0ec0ed1507196646d230889d637c01a0e0430fe19ce30b30b67f85989518a8a8220d214459859a3619a1c8538ad1e42087115c104288611221c4730410fa2942950f04340c1050912121243ce323c05910c790ce22c10c8f9a63dc8d89b212244ab08a87923c398a31be146254598c315a7f87f92203e14a278398ee5585f8559ae8d85a20614e6d89f14a14a2182c87f94e44c479d604322c278f70ee8b81d46691b454829de06e1544896611e3680984325412a4389b11e29cf92e46b20a44c26d1f1c64543f8ef06b1368c8ff1ee0d63bc6ca422cc1c44da3622a5593a16623c4e8668ee1f44986c86c8b25283085129c294710a7156334b90a514e4888187f2b4d506989b2142745391b1841ac4d8e61fe5183d49109f166428613ac2cc478ef1ae2944d9ca1466c87a85b1ce1a44987317a26c2cc4d8a7214fd0910853046c8590c214412661a428a8898a71de36c5c88a8ea1b627c8a96e4942746d37c4943a86d14a13e8aa0616e3e4918e72550d02b07143c518518a513e7d83942b4041dd1b0770f729c4787111429c558a54542ac538b324429c5187f13623d0307f2265684587393e29c4797217a4844789b14e28cdf0ab1464a9e21ae29c5b87710e23c8a8f716617e23c5993a2541cca505b11e5184e9be2ac89)
(br 123
(k 8 19 0x1ac55a4247956718530c6242494ff22222e499190870ab23c32ca70a610e2d8528fe2bc1ac9340c2941dc709566188c8fd1a6598358499032ac8c8c31668385b8a715e30c298b312689845d0322620630c5f20e2cc9b11322a294558d920e4584a88790726c8f8838952bc44c4d94e166458459220b326c45c8b2124546090724c1fc32cb31b223ca5084926569e610f26c5983095e2442cca51862744a84595a0ce22c479567585687aa222745585992a1664985994a7d8578609360fb254b323e15e488ab0f909515a5991520e2ac9309306f1fe45c618c526c55a4a2951b)
(br 128
(k 8 21 0x798d714e2943fc7712114e3185e8f61e6414878899fe3787f90320a7085390e226226539261d617a898fb21e5b8538a51362acf91fa23e182898e31f63e4819ce1071131dc77a0a3ccc306b0fe24c798a709d47c22a8f90f495110f304311f17c29d1540c28cd708b1ec26c538da11b1163594a1567c84f8ab3ec156358fe14e8983b9828b815cbf09f274488888771f240c9b12632c1e42148b206538818c312626cc5048a1e55a460e322c4d8578f62ac3e4eb0e544c45d1b2b419a5b83ad0f2f46188d9a62e4738ab1f614e848518ab3842ad232540cb48c9b14609e5386b9562b489)
(br 108
(k 8 18 0x6d9462bc818d31ce43c3cc3c4ff2261fe868c31ce8f82f51921a8d87887121e3ccd50db060a2640c559fe1c621e8191339c3551b0ff3ed210710a244c8686a87205a1088389d0b630469029cd51a46697a8b86a8e50d514e16d190ea0d28687d48c34443c511e2394608e329429486828a2e7a8248691121443e8b90c10fa3445c8e21825289182b3c420e2485b232308754142424f91f11e23e5585594e07540cad07d1725786694a2061ac7287f2742dc3a90f14a44a220f22743686711643c758af0e61a21445782b0e6225110559ae3943a90f1c4414c111b13a43c3d09315e22c558fb19a1cc4f1110ea1c4854240f290822a221c41868893e184608f10ab0cb444798c11e277861861a224a827cd543515)
(br 113
(k 8 21 0x242459ce30d2126d0313a8b88989b41c3251f15610335c5b9d613a7f88f9212123a85989b46c192538a51562752311b0c2192758ce13a7d85789188f27446c9b1e21e2538a53cc3ac27445a4615e798849b60d68183588b4843cc9193607a166358bf1b626d1b0f33ec5593e21215627d232443fc47d0321a45c79923091454192638d746c0aa7c9d620a7886d91b44c2bcfb2b440c1c51f1961e6578ad09d44c2b4599260eb44ca714a24640c3c95672822c7d90927c46c9b0bf3fc2cc911ce18a39c8393a19640c499561265787894a13a26c578a536d0f06b0c321e35c9b1661ec538a50a72b435cab22443c424758db2bc70862a3624a7883388f48495)
(br 138
(k 8 19 0x11b1170c94845998a3546b1e22ac30c910a218a908b20ae7782c8b315a3bc892261842944e9f21222cc4789f13a2ac528fe15a1ec558cb2360bc488eb05910c849131f23a83c84599a2b4798d72261468486495e34c2ccab29c14e2cc5792244429c410c923e3e4c108f14e3083b95649830c778b21ac2ac7f08b156909c20710d6658ef0ef3ac598389a61ce27c779f644c1c51b0f61f620a1e4779e65b83592607f23cc306b14a29c878c30d2918359123686b8f91d62dc184389a630c3e4df19215a8d81ac2c9221c4448613550d0448e2192908611e21722bcc10224af3cd110eb2b4314e111b35c95)
(k 9 25 0x890c21fc41427d031660da2cc2bceb1ea2ad0f0953e4c50c73bc893152104a10c268610d61d43f8932067d892862a421cc458a32067f87f8fb20a09e24266a1e40c86a4619a0ab31c4a8932bc5fa2e1367f82b93e1f22cc7f314324ef1ae2943590d46c464242579030af46491844a223d4c521a18a308930931d50703f9661665788914a3ac81a261d60ae818818d6444638f9057a060647c84f0c28791307346c45c479112263f90d0c51f631c30a423949d0730ea1fc8190d0c256836c62a422bc34cb31e618a7285789114a3e51312148c1ca819d611e3fc6a94653848cc507f41c41ca70a73ac8990d0c53e446cff1f63d4828d707940c8507f8792421c45c8ab3142682193a19a40c568d521a688818c524c2064a92117a434c111b22e48c56913126398498a724424c750a71264287a8af13a44a121462cc619231f61268191b0fe44c3a8893f41ac1de23ccb0b61a43ac618ee091226879ce6285b8e7224868638eb29c3ec918eb2261846d90d13a7a8638a71fc27c538d540c17c4e8c71ca44c8797a14e429e20c548c48cfb0b71193149293a1d41ec4d84319a1d449a3603d8926286b12617c3a92540c29d130c50c515c4e8a50b210c8909506b27c5187543c46c314fb20644c6d8fe1c27c9be1721263b8ad11e2364d849849a063cc738db1ac26c6107fa0e538499031fa918608ab21e37c41c9b1d40fc358ab1be758308750e248c568a31567d83592335c40c849230721be3587f25446c3a87f2063ac309960a73e4608568c248c22ceb44c26c4146195e1b656857a361ae5590f2242fc1ac4da4a1dc478711172e41c83989b1c246455a2213e23c5f8eb1ce3783589b1b61347d85f0e2136899191969193a1263ac3c48b23228c5587b02f87a2b45c8a71564649b1131467d81e8c10a74143f8ab32c13e394c70ee41d1b09b0f916c953151f)))))))))
(br 82
(br 124
(k 8 21 0x2fc4b8770770be3f46098645c438821d653a3609d1a22c88340c8888d8a705920c21d1112408220c7f87d0720d620c4930424c649a219253a4611b3041649190120ce105914e0824183e85910624a260d324c2dc689162744287d14e34821ca716e1fc3b48b13a4147907910129c3e9ba0fe274768931963ec888751ba222358498831dc8388c87736c829220bf24c438e52cc12e3849089d3cc7e84b8df10e41c3fa1e08b13a9099213a43420a020fe25c439ca5c843879926244418c30792cc7294216e16e718488a13f44385f94e1fa2dc2d84f47c21e2aa160c317c438a734c20cef2243346e90521a4542787f1721226588a92e21ca9)
(br 110
(k 8 19 0x1130ea1261c9263f97e41c8c87d93e438530d63846fa463c83c93a0ca2488c9010f63e83e86b0ee4284988b1072143e91916428c9187722e1f441c3b90e1ee478970e7274710710fe2743a87d42c1dc3c810a3210a4f88ca166c83b82291e384498972a446c1dd1120e44c8c8ed0f60a74048f8ed45c1d50b24448c8691f22214e1bd190ed14e3652112145c21d251de4487284f90924c46ca721a3dc9088924a47c41d0b2842ac4f8970f61d64983b8a72441dca10a722469)
(br 106
(k 8 21 0x4f8711fc7f2a4388550b216640c8533420c89a1a0ee2842a48f0b42066689f0f443c7f85d8a727c4992221e3487f90f0fe3c84287f083244164770e71c43487907f24c344f110f2845d0548d113c24cb30eb23642c2e91610e23d03202368858ff14e0f4368e31b26d8358932163dc3685986d1fc36c244d31c25d8488ff21248ca709f434bf07f0690ee4990b0da3dc8c8479b22acef0690a22123883490a10a0c4a106716422c4906d0d26c8478852a43c8508d7244ed04d0cd3bc6d8ff1ca34422c1ac8f14e21c77a1a1225f8818a93b4890b90a725c2148b04d20c1e49310323c2e4d919610624c3f94214e4350109f1de1ca3b90d22e1fcbf0393441fc728a71b645c759c610a13c889031e2494891f44046c871089344888590d11964446d1111068f87f9ce23e3b5210913849d)
(br 115
(k 8 23 0x2f46f8518a703a0c4228933f47b9fa1ac768c922211c8d8a31ee908238db4342f50308f1162c87d8a105611c5d91b27c23c6d0f723e14e4590311e1641643c93e6988b8a12062e4868fb0cd1423b47f93e3f88088b20627c484470511da3fc7f07f324485110c936c3f5171dc13e4287d1221ee478379fa15630c771c434c22cd71b23dc3f91f1031a4404ed07f3243652309f44447c1cc9f17e1fc6ba3611655a1613e1fe3f86591623c334931567783bc4e8d923e44cf313e19c21c799130fa3d44e8ff304488c90d306722c3d8a335c126288910d23f86b8912acd107506724c3c86d03693e3f82fc7521427c4393a244e1047a2647c6b8ed23648470847a2e1c29185f88f444a9)
(br 79
(k 8 18 0x10b384a71c228429c509066987197a0e3284445230ca20ccd0c112243c6691e1865983342b3fc5c8618e316629c398871fe648509210c9244808c139438c6985b90624c4244b8e51923bc8a8ff1cc7d8a310e2ccd107f11634c4e87b07f38c598971da20c3684287f2061b41b51513a13a91a3628cd708b0d32ec358509c63b422c7f0f746c0a5191de3ec3b9b220646c7d88b97a48c5d8ed1922dc29c5088f1f620c731fe17646cc337c1de30c3f99237c5085098216e1dcd917e838879150914646f8598a71da9089091940c384508a746c35c7a8a148c274688a7494db)
(br 61
(k 7 19 0x232708ff142599230b345c48d010771ca8f84e9ea23e2cd050bd3b445c6d0758e535c2ccc922e1266591623e29c7b9053444143b8e11661b5150fb0aa3fc918359761224b88f9560da65a4217a1dc688931563948ba3614621c4e8890bb24441453a364843c46b12e6d81cd230d145c708ff0650fa889521163948b86d1b61523dc808f51da5e82f51918c23cd30fe2ccc3)
(k 9 22 0xd11f61567b89714e21e35c4491e47c29c4b9c61c67f8659de40419a8aa221162cc5590141c21c5b85d0de1de14c8b0870de2190109d112558221d643c3687d1562a5191192223ac848bb1e22844897e2321a23f87709e2fc7188a8ba0ee13c778c90fe2accd10d3d41b47f8ef1922246f0428a11924448199a1650f0d11ca3e81d4911127e88c92320e36c1c85122276856152226688f514243c4890119238c23ca724c164548d111e0fe3b43a97e0b31bc8b8da12623c7d04997e7e85f8b314223cbd1171de2ac6da0e11e2e49d38418c4584788b1342e8a90fe2323c45499a2325985f87f11237c6c8c91b648477105192404324771f425c6d0792f42e43c92603a20c868410a60d45d9010ca3ec3b9da1ee24c8689706b1ee448499da12e5da0e11e1bc4287f10920c2e8608648a21748b0770ba508479267a8258910ba25c458728c61bc37cb3126719861763d45b8830f23341dc8b1ca1162dd15085434434769221ee3b48f1011da438858ff29c29c478b31fe2847f03b9da1fcd910b21a0f27293a17a1a67690d1c61de688d91072747888699213a434db2241dc3790b12629c3f87913a08f1dc6521a7e88a47c3e9093941a83d1724841fd050c31741f50b07d1de8a9111152320f250891222484ed07722a1da4b8ca0ce2164647f22a444f507f07d0ac758488f2928494f103e022839150d112422c788831263299a2162f42491119a216718ed1b442c1dcdb12529c498ab05591229c3fa0a1127f84988b3b4fd0831170de49824d0b1fc2dc750452250d07706b1f41148b0ef1fc3789727469)))))))
(br 58
(br 72
(k 8 24 0x1663dc638eb1e23bc451ca39c6f8ef1fa3ed1b05993e8b8559fe15624d0310511735c7f8fd1c23acd10ab2227c88da1223612e208b722e344628f112689849876a26838498d143c46d0d0931f23946890921a2841a47693e25d1f0e316620a2cc451fa0747290d0a71266487290d32c43449a2213e2cd1709d14e2cd131c214e848559f207b324108f916668a4609f28427d1117630c498c914e1aa3b46389f2ac2acf904993e7084996617618644c70886154868d721241c9748427c498e30ef226228e103110a9087b9fa1563ac45c4e9b61f4499a21fa7c8448971f6116898db2462cc7ca161262844f8974351508f0c127c3d8971922745587086938c7c8b309d12e2ac7891744c29cdd46424c538eb1a213e598971560b434c2b93a3e4194298fa236344fd03493e2acdd0a71a24483b8531f629c598f14641aa4f89d12e2cc6b97e13a29d0d4940a24448a96e30c498829563e4a9)
(br 78
(k 8 19 0x11924644c808fb1c23dc3dc10c9f49426c4448f1061ece51231ce1a43b84317a1642f0f7232454929a20ed10c8c9251ee86841a361da1567b8fb3e413625c789ee2ac8da4210613e5c8691ce1162ac419032324d8e108325d1f08c90610e4d8fb0fa22a458248f62ac22cdb0a11cc0c64587d46c26c9708f13627c648ab1d620cf715c0fa47c6907e16c2c8479920b66884389f2e447c46ce71dc2f43d9421a21a2848a11d60c43c8f140c22c478971c41544d8d31de46ccb2ec20c4784397e32c3849b10325c20c5c88b47c32c4d99209b4244b8d31d65b8419032ac2e4b342c1f43ac4d87320c3d88d9ae4840ee1bc830d21f46da264041368f92e1e41f4e109b2e4e3)
(br 128
(k 7 15 0x22a568851fa17e5387b1071f446c548ab19230c97049952126538650ee1ec24cab47c23e4b8711722ac831231524384b8ef1862ac7e91b0851063947e8a748ca31051823849f0bf15227d2504193e1524387724210e5182a9be3dc3c87d0f717e3bc932842ac1045597a3e48285b9da0fa73829cbd42417a509fe12e284d50a33343bc4b8a31526182149732489)
(br 112
(k 7 14 0x4645393622ca945c4d88328c4f83b49b1151ee419422421ba2cd1724c1a4839252164b8418b311624c2b49713e8d8928a114e10b25c8393643c4fa3e1161ce518768e726c81853a3e14e56911083284444908dd1aa4948292691854834521152458831be3e89187d15a27cc109b12e1f4710c71461d62cc9b12625cc9)
(br 107
(k 7 18 0x10e29c888dd2425087d01694e20c890a11ec5981ec3950d48c448b326c26d07107136458908929364785089b14e13623d0d2b422c4289b1525582b4a920e26c46c710ad3bc1ec61a1a0568c92525c2245585595a26c838908a748c44c1e52323cc9042a3638c7f907042a364249084f42c46c9710b3dc285171da0831842787348c9f)
(br 102
(k 8 15 0x8f44c549aa1aa61822cd5146868348f31f239c9311924243c87056a263dc8587ba1e5583c93e226484ed1130df4844450f2f42142a49314e1e2518498fa1162a48911e27d1710d22e2b4558a71261f422c9720e6486186190e14e2cc9f0a73241e43486124c5584b8f923234c7e90924204c459520e251a3624225c2a48b12128c484f10ad0eb2f4a709714622c549561923e42092611e3c85e8a73442144583492e23c418f34441a4858b91da1e49f47c4d8c210e5388b1f62a426cd509344426c558ad23c30c3c93e0a2104388ab28c1f442ca713620c478b32065e8538889262ac4f88f0f621ced0a91132f4598f10e329c5691211623e538479561211848890d22a498a332523)
(br 62
(k 7 18 0x46cad4647b9251f61428188ca1e24a284b90859423c4648d143412e22cd54547e8478973e423c4b8a721e22d21075a3e3746c87ba323c425d2524243c9b11b24647c8b90b1264545685189b3544f8fd4244943aca121226c1d6458971365b84b8593544f8c921e11e5ca0a0a74344b8df0e737437c8f17212e6484b8df27c43cad4442ac22c3b84f2b425d0f1421262852524615a5485385f126908548a712e72a2608f112518df14226cff)
(br 97
(k 8 25 0x3b8a111e2fc418b31c6364388dd4647d90318e0f91ba424ef06f16e7987ca0e908e709f3dc7284f8ef1be928508a907e90e568f311e25c5186086737c7b8e544c2b44d9fe2262147d8930f740c858fd32439492892a1a3742a4fd11e15a5086294617a2849f45c2842ccad18e17c458a31563fc6f8970e320e2cc9f46c2a44987c9361dc7e89091e1524b8e51460d242c4b91b27c2b4fb0bb0e63f4304f91aa2a4769428f85085089f0e2828f710514247c7b9171e21c4d51051a48485684a22e3285698239c2e427d053b420c5186913627cbd0ad3242f4908a90e6558278852cd23)
(k 9 18 0x8939c8b88f10922e5688d855a3e2b4a711315a4b85393e14228c539be15a19247a0e2fca31662ac5488992628437ca711315a3648f11332c4f8bf0508ad2462ac63a267790e14e126568b31162ac424a323e2844f8bf1be34837ca13b4778dd17e174931922ac3d8830a71464344990a14e11634c93242424ad0ad0bb18a42c5190f24c44cc91ee2ac6f91e1060e6858870e23149f2e423e508478a12e48d86292613e4285c8ef1a637c8791b2265188912e20e424769150ed34c29cb71093bc870a71ee7e8be24614e1b2399123244389f16643c2424783990e5684f8b321429c8b02d0891542091b2121de5c946116559fe0b93543545b9fe1aa8c87b07c9aa1165b90f172868155210ed2e49310f0ad3547f83b9ce3bc86a1221a0f43cced0da2b44849321e1da35487a128f88490716648c2b4ff27c1527e89f15a374ab06711634c728fd32419c31c6a8cb4247297a107069284270478c23d83d95631c1ecff1e215a2ac768be10f4244586722419c970d51265985e8f73751326c10e2dc5486594e8685b9fa25c47cab06909a17c1691f24c4344985b90e37c7f8f91b6284608da1fa2e85199211e25c464b710e3147e8888bb24c4546a8fd2ac2e47e9b65681dca11152b4538ab37446c1fa8f9a22dc7d87906948c424a10388ef21636d232e46083c88c94230469a0a4f84d8a923e28c5088f8a725c47c9305f08312e8f97623e718448930d525c86a0e08225c3489b3dc1a44b8ab2124f83c91b13e154419be11226d0f2f4eb)))))))))
(br 72
(br 100
(k 8 23 0x2221ee5788c99639cef22a05c2bc739ae09f3bc6b0ef17c3bc7711e126464e31231ae7a81d8cb10638c2f88f43432c4f8719ae112778fd0ef2741967797624d251172465384f88f0fe2bc8b9661152ac4e92522e1a42745da2221a858e70ef206538f51261fe24caf07d22e24c578fd48429cdf44c29c3ac9f0692743d8539263d4fb097232918e320a4f8af12a334498ff09f2ac2acf91c20c10fd0b06b87e1ecdb0cb45c2e44f8579f21a26a8928e330c7f0af1fa0fc3f85f13e8d8929f60c11f44787712a1824b89348473a3e1da3f4868570ba1bc3485593a48c4f83d95e22a49a0e0fa2ac35c5993e0fa3b4d507d3e42ac4f8ed1662e84f8b32363e4cd0578fe909230d33f485)
(br 52
(k 8 17 0x3b4868f61068f86d8ff2ac1dc419f215e43c2ad1f2161747391544c2ac2da0a12e1ec8f9c2156384638e723636c8a87b21a4146f08fa0e2244b8dd0c22742ec7b097454d510d21e2b41fcfd09e1bc3141b9be3ac898839172bc930ef14e1dc388ed0a72cc174769ba4f84147c8c51c28fa0a094338eb2062cd19071a3e7d87c95632c788195111c2415171051da7f8788788921947f88f956858318bb19645c3c9aa07f2ad1330c3e45b88b89d3547386f0b73cc29ce1117414878888b327c45c878d521a2bc738bf24d25)
(k 9 25 0x4786f13e2bc7f91117e20c20ca710735c4e8cb1de3ec0572dd250de41c3d841c509c24f8889561083d89f03593e0c61087089f1bc27c3795622a4985b8f60ae27c093551f07b0fd2228f8330ed15c15d250fb0572dc6d90521644c619110fc0425b8f90ed2ac6f11f22642c6d9232021ec1ec85871a4a6a86a8de3188f88f8c63bc839130611bce111f0f244c838fd15e45c878b31be414930b4499f232c6b8db22647c618e72123bc4544489d21a47cd523209315e3e4ab0120846f1074444147e8a917e32c8f9071ec2ac2ac6f20e3e48891f3b423e24c830e31267c87b0a12cc5707b23e354e107b9862bc538b322623e498ef18c1e62ac8b8ef3e43bc38c559da35c8320e04d0e241a0a0423e4558df20a8986591f1da41c869130241ec499074441ae3d8e314e3bce12dc2cc9f07b13e0f6224ed20a1aa2584287793e47c571f27d88a07d3541148388f14e2cc718479aa3bcab0878951de5596e4144841fc398672ac6f8c31ea898768d5434242618829ea23c6a8de0f92ac6aa4a15647c6a9251fe4142ac9088f1bc570b70f615ce11111da3846a88f8f51bc658a71663ec3d83790f44c8082dcf9222928c61563b46a8e10de4143d90d06f30c7d9b60fd1143b8a70f92cc7d8799c204547d0507715e1f51324c29c8f8598fe35c318fd0fd38c6282ed1f22e7093e28839d1111530c318828889864f8619fe09f3cc738d30832ac6d8c342c2324185793e41c738db0a22a4ed03b1063348987fa1630c658e72dc15a618ed0b739c8389f1523d84985b90644c47c7d0b736c20c49a4a1e44290120e18e2dc8d8970de8c9f20e32dc7d8a71da4044e871a261862747c86347c6d83186d8f629c4e8614641861a8de1f641c8f8c31ce49859a167085b8931161bc5587b1110a24149f0a720a42c388f936c1242ac850e61ec388c210b2423e47d0ca1c478a020e22b49d3545d)))
(br 68
(br 52
(k 8 23 0x6a9070e22b45ea0e354878f122214e6e96e18c4d86ea1631432c6e99a196254418a70721c47c86318a8a8699ca1fe32d050dd3f47782cc2b0a115625cfb09d2fc5386c8c514629c7d89d3bc1dc77a2a9285e84724a7a8719050c729c3bd151fa17615e43ce31be3bc4e91b2f46e83bc5397a26c569153647b8388ef35415e8298a0773f42dc3387b19a43c6f15a374f90909ba3dd110f71de37c558fd42d1311321e2bc4d84d9de2267c8cd07b28425cfb1aa3d4619da0de0bc4b90f15e21e0bc6124a15e5086b94e21e284209171dc0bd4846f14283845caf20a36c711210f626c3b85b12e1c4ff0713bc3dc568ed4441ba6a9e28c8618b710622c2dca104d9192f4970af4143b4e714e1f24148895614e2745586536c25c4e89b14e39c6d915156928578a708525c7e91115a41c4a89d3242744b8ab35421e898630b63da3e16e1668a82290e08a274bd057a2a649050ef12a5688a9aa4950d)
(br 130
(k 8 18 0x44c3d816a0e0852ac3d82a1ce3e43e8af0663d455a3e0c60fa2ac8397a10829c630e4429562fc858f31fe18c5e8af1ce47c6d88a066114258f50eb1ea558af23e6483e86f956156778319f643415e559091ea8f88f9b62b8658418c61562b84d06317c388319de404c30848f547c6191320e404510759561824046a8ab0b40144281932430c9b0ab2bc144648fa1362a4f50af21e11c779031be1be388fd1525e82f51f1862ad091bc1562bcc90a705f39c5f86715e45cbd0e735525)
(br 85
(k 7 20 0x210b246c7a91322e12c6b8833b435cd51763941346b8ed23c20c2895e08a0b42bced1764e8289011f439c6b8df22e3e43e50321607d2ec8196e152418ed0731522ed012f430c738db2b42f41ec3e976354418ed02d1aa6b8ad4443b42786f1be23c3e4af07b1da4e8405131f423d231151da1f45788f45c1546f95a196254f509d10a1550706f42cc9)
(k 9 21 0xfcd523e21245ced06b89b3b4f304d9da288206169da14445a261da1145d90d01c9e68f825d1f14472854897354c310b05a13a14e4a85791f25c29c35a0e798ad01b21e7784a8ad1de8b8568af144c904e8af464308a11a206144c9b1522263887c9fa0c20c24d9191de104288a10411c411521152868ed26c1886b1f222c5d8610a22842364d86714e135211520cd4847102b0731151947c3244e8b309d2264da022422844e8a91927a97a0aa1da2bc8f909222288289b60a236c4251111130c3b51f0b40b4144551142fc8386e94232c43d130453641f51f3543fc8882895e40c8f99213a2542383e8cd26c1f46f9525e8f62461360e43344b8858cb424bd1f28f85e9c623e334fb0eb17a2288f88f9963bc7d8ad30c3345b9112122883b44521643c7c83fc8c97a1443c4d522a1da84a3e3788f91b2466484191f1f6254f50552123347d8f6106186338649f23ac7e8428971d65e8508a71f429c8f8a216628c4d8a7355130bd23612e9184ba1604ba425e8a73cc228619f20c326c8491b3b429ce708f14e39cd505f08a3782749b12a20c8985d8f61ac4448b2dd0d18c25c6f8c91fe0663543e879a121aa6696e12a2125e9ce0ce4244ba1617a7a87f91f12a6185e8a13e412e2848f8af0b417c2108f92e284548950d544c390e31363d438d13015a268c8479a223e5f97a21614e648f51aa288de11f12a5b8c94440a2344388a11e234cf320243c4183d45111e888858df1c6434758ff2462747e87d3242747e90d21612e2fc878831ca37cbd1f212a888c612e2844e8f11f27d88f8af13631c538649962cc5f8ef0951447c8de2ba4a20e26c6a8648ee05a4783904da0e5f88494e20e2f4579660a72f4cb087966084848f735c20231437cbb324738f70971fa26cbd05529c1550b10b05a6a888a12898404d71071043d42d15e3e441d110aa4244505785a4047e90d07915e668550823d42b51114487))))
(br 78
(br 94
(k 8 20 0x8191926c24a261045086106f09b1dc4588343c3cc508fe232388518f31ce3dc809de156858068971363c44187f0e209c20a36113284308f344435c4d84a85f3d4254e106725c44c8f1191363d4389061ca7584188f2261fcaf47c3ac8988989b20c26c759e20ef20cd70db38417c419ea9181a44a90e1aa4d88f0e222c2ec9748422c1a43788a23c2c8730e220d0d09b1b62543882f8fe23c45a4a0de1dc7087b0e637c4a8209060a11748f0690ba1644187140c7b9fa0eb1043d8778d21fc1c44a9c22327a8f21e21ec4783492e1cc1945091620c2c86d86d1e509)
(k 9 27 0x3ec3c9923d85c89f0af12a32cc921a2282d1de0c920e798ef05a3b48290b1fe0f6708724f8db1fe3e4888ed03d85e1dd131662fc22cef1ea2267d90907b41c690fb1b64147e82293e0e427c1dcc90e23bc4a8d20f21a4f907b3b51f1131213244b11f1c23bc6d82d20a0f23d8ed15c1c23d89f4640ee348394940d33cc578d71fa4649f0d238427c3144f97212e3ac3b8d2384818af324858ba13e13e31c578f705525cc9101174768c606927c6e9010694947c84fa0a3bc1684b0721b67684f9c24342b84f85d1da36c6339c0f63086d0e207b184631de4942b85d0c91a48490b3540c22bc819923048d89f0d548c2bc5d89f1663bc5914215e388bf07b0fe27c5f87d212354690248f625427c8b39c354899da3787c83d4391251a43e51f1da6083485d2843b4710478773b4d90691f23c84787f8fa23e50822c771a41a4f90e26a81bd130f22460ee7f8d20d26b8818af3ac3ad0b32412a3751912144c44d01050a26918349de09f23c48c8b12a8f9c20f61dc2f8f521a23c8090717e1161ec2f8730c61843c90b47c1a46a9054944049f444b70490451f60b42e8c246c6c9111421426a8084e10720b42e8f21ce2221243c9c21849297224646448c36a2227c7390d1e2116909250e71b68d8509aa3484188f0ef1a4738af0f332c1fc9b06da263bc309ae0cb3dc5d8f20821ce70a0e18e172658e73ecc921c2222bc759921b28d8c10c21c43fc2bcd31d638c598d20f93bc8c8fd3ec3ec8d8e315e7086a87e8ba3e50b08315e1062bc951168287d8d71c60f6658b31f27686486d8af1e4608710970fe21c6940cab))
(br 66
(br 94
(k 8 22 0xc320644c4d83c9761fe658f312536c494fb03ea0e8c82e90f2321fa318309361c4146878d212618c5f0710c23dc6f0973fd230f91361fc21ca713e0f2424a312324c48c8991612a2bcfb05713e38c499091b275a2e13e3848491312e35c9087f1be126918919fe858d920227c0381d06625c769821366e84d89722c29c6b8fb2263684b9d60ca14cb30b341c1fe1e45d0b2918f103c9d61445986912e668494971561fcf907f13e1a47091338d1b0818499de1fc799920d2344898839369084a8931e43542ac4193e1e641c758ed1a42ad131c4222798f918c37441ca314e6d83f9c613e22c5589b0ab32c5d86346418c4b8a314e0c649a460ed2acfd05393e08a4d85392a13e5185389f24c7ea1621625c4988319218cfb0790c92bc539be8f89188b10b3747c8eb20e44422c9b10724ca9)
(k 9 21 0x7085d8d20d23391720a1ae418ed0bb3e41744d84512a878828ed28c47c484a31366a87c8b322e4144595a1361162b46a8d72ac50835cab28c31c818b31f24b84b9f607c8a22a438a3e3182a45d8950fe558a31420d24b84b89515a2cc3b8a31bc1bc338830ba2b822cf91463c46a8eb11f25c598c68c8348888692ec338d705d1bc2542d0671452530c2842a450a4a254568a320e6d82e8db0ff1b6172344738ba7c8450390a30727f8c722615225c51873144e11b20c73ec889131b232c169560ba20e878fb0a13fc5786886f2fc26d133543848887f1f22bc8785d8d72263fcd50ce14e568d2438304e115615a769050e11a224a43c578ba41c569f215a668dd21a26c579093cc7d9130ad3b426d231072463ad051560df164e11a43ac2ec568d21c67085d0691062b4b942c22c1fcf91fa1a28290b1be222778d90cd156768569131066d88a1da15a828e10ba0ba4186730c3cc578bf1de46c6384b1072ec7b9110f320c809aa49841c5108f8a26a8531da12547c9b1660a27184d9de22e47c4150b1741446a86a9360ba538ef09b41c59a3613635429850871156288778f22cd1104988e1847e86a94e114284608ba142718721de35c8a860a3e45c455050b342c414eb0ef0a747c56a223493e1962228f91911f38c3bc4991f14689821d1319622655a4214625480911119484464b318e20e779e60de4945187f93e2cd0b031a3e2acf90ab12e2161e49b146818568ab12a126598559c61264584da161c64f88385f28d170ab12a1ce519f615e2b44d8f11054946b88a8ba46418cc30d725418c5993e1aa3b48b8b30f23e4ab05d21d1b0570ce11f3b4971fa1dc3f48748cc9))
(br 80
(k 9 21 0x11f20c2bc7b0690f6434899161069287c8fa0c63f48290d24a4d834845a0a2067084a8fa1067c8de0d70de7691524a42c41cbb23cc307685d20c434690e21cc254e10951da3b84a8f20e1254888fa1823f88c856a3e41c8692507a4448f2dc1da358d90c21b6348599151fc3e4a70c71727b87c9fe0950c21acc31a229d110950ca1a4639151e2434b721c3b4708288ed0aa1f43c8ae1da3d8184511c27c8708950fa1e41503087d1443ca0a0fa8382e476907226384f315a30c4185a0da41443c7920e1f22a85c8a221e4a8768ca2281c2098c71f2798ad2424045d9051062e85d90b1de38c334f70bb384538709be21e8a8b70053b46924c47c42d070f73fc2168396e2067382b87f35c3342e94e2cc1f4fb0450da1441fc711151f4e10730f21b47592338c47c6b882a463dc718a70a74546e8829c220a608d24f847c8b1dc598ef1fe41c3e9761e429c9f07590947c8789f0ae1ac8b9060c245c870671ae184638df1ee4a85d8658f22543691e1ee3fc538950c2858878f71133948288705329c484c711f18e43c6f92a12a8b83c8a918e30484a0e3bc9312120a1cc4451b0a7216609071072cc7f0378c23fc6f87c8fe13448c9f0612545984989541c1348f38c0fe1bd1b23e3ec5f859a1e20c47c838fd21e478418c10f2718458830b321cff061222869da1062543f9210ca1cc4f89b0bf24c1264187f10e1064f89546c1e43f91e12686a4a0f7184368439fe4344a8650ff1f4424459c213e22c2e89507d24c194870873751b03f9261f4e3404bd0668c20ca3f88b06521c334710b71543dc9307f126708828f610e1ec4f8931e423e418930f62e81ee4387b3347892112620e24c568fe4546910f07947c8b8510aa0c23484f9861c4194870ba5c8809151c646418c831b222a3748b1051ec4849f09f29c454e71f4d5)
(br 145
(k 9 21 0x5923cb324c24c9510e3c83c83c92a24c651111041664a88313627c6108f0fa146268650791841844389325426c4b89312a184378b27083e85e8f227c6d0870e61ec2284b8fa1c82b89f10e3883695a254790d928c1e4a707d27c3284f8e225c4d88884b97a1bc6d11112a568388368f24381e51f0fa27c1e4590e11941f51715a454931442544b89b09b12a888a708f1261944a8792b42b49092527c2545389f13643c328710950be38c6689b48429c970da5e8ba1a209326c558e11162f42aca30fa3c84d95a1a20c27187923e164868ef25418624c7e8ef0ee4a87d1565c84849b0da28c21c498f225c1f4a7304f903e95622c5390d07d27c20cad0ef17e47c9b02b0ba044539151f63845690d25c2547c82e99a41c868e105d1f45692611628c4b88710610e4a8da222388d206d28c4783c88b2ac3e8a70ab20c3845692e1161e49f05592a27c690a31c41a23e8168f20fa348348954341e45d0692b4709268281dcb718a3d88f254318928e629c1eca313e0f21849089711e4d88a86d1ca3dc830858f71e4418d211e15a4b9012362547d0bb1ee2b45390e14626c478971c429c20a29c2d9011f44189b47c2b51107d1dc26ccb07d1941e48b8e24583e86f97a2541f48f0d20d24f83c87711e22c3d89b43c37cad24cc903c93e13e29c8f0d22cc1a49308f1265184988f2b41e49b0f71760e25389311b1ce3092e14e15a4b8a31b226c6d3541e415c950de21c4584386f0f62889711f24c24c4a8aa0df1cc668e321e12a9083889e0f22a8ba0f21c44988712e38c610a313627c4a88b12e3284f89b12e47c6d0459360ca4f8ad0de1dc4b8710f6349da1060ba438770ca1e43e82e92a12a8281c4d523c08a3887922c1745e8fb24c174458951261ce3348f4441b44a86f12647c434713b4a9)
(br 118
(k 7 16 0xda13642c8f1de3dc7f85d0313843c8a21a4384a910b0f22a5110793e4384558c21561ec6490b45c44443c6143421c548548f61e50105910d1a4308a9484950b90fe1843c87c8dd0de3488591e0d24189f12625c23c6d47c44c548ab14e0fe2a49b13e20c4588b91f1e44b8558a941c7111708b1441a52107b2a4254610b33848095a13e21cc1)
(br 74
(k 9 24 0xfd15a0ba8f9132324343d85b8a20f631854871206378838513fc404f323621a1ec29cab2367382ba4a24a43431a160f64943787219a0ba2490f0c32dc166558ae16e1c8288c616e22a220ba434568dd21e22a41c2e8eb1092ac1445490d1ea5ba0a3343ecc324c1448706105122646c3d47b3041ea288418c2498439112e4908889520772dc379ce2360b4108291062e45485c8ba0a21c82e845222404610b26183d8451e4f90b70ad444344db0ee16e3782888330c344618c21267887e8b32ac40c8a90b02d43c7d913212438828e218612e5b893156908d21de36c8d8b30db3ec8985d206226318898ab1bc1828187121c2ac618ad10e3481f4b911e31c5383f9664982f88716e6b84988d8de4049284789330c8191938c2ac8786f1fe38c8490312e0be26cb72360e625c8189330d1f38420641c610928e27982509a2cc46ce311b20e38cd910f0e230414831232424fb06721246d0b1071823d4390a30ef3cc1c8fb3441cc1ac39a360c6388920a3305130770fa236308671011ac4786f0f611e388a20c20fa1ecd916416c2390f1f639c364599561be3d9071e429c8987ca3e3649291706b38c2ed0f0793dc43c7f8af1be9086f8791de43d0b1a4bd0878ad3ac34c8f9170bb13687901101126759e621e1a4728bd3ec454879e21e63ecf70ef1769088b8e30fe304498c50ab3dc3347d8db21e2b4d307d0da72a0614e454808e512e3ac8788a90321e26c93053a3e3bc7f90f2ec1b443c908fa628629ee8981e44d1071fc7b82ad0f4041e439a2a1561a52118a85866892a0210e6290d0872b45e91546cc9)
(k 9 23 0x1ac9f13624a41d0510130c2e4930510840a28a8c612e378288611ec36c618930e429c4b85a30434cab11112e26c6905d9563d48288393e1564784f09f11e8a841a0608f454a738422220c9f1052164449712111e53868936172499aa4d8f27d8cb1b638c384eb09342c1351307916441c6e8eb1c40e4970f109e60842c9f18226d0304d46c2dc4d8930ce1ec3191711720c7f8c211624c5389b12e8881c45f22626c8d90b0f23ecd9071126809052f43ac558af08b29c418799032364b92504b8c2404c104f22625c8f32420c1648f08b324184638929c24d8e509b404f911b12e20664834a0e236718d70c93ac22cfb06899285824c6130446c459c20d22068da2210326cf90db1071dc458ab09720e3ac858d51824986aa2a8988f89713e22c41c8f10b0d24d88384b8d234c4f8c91b65983f90b11e404e310b35c1c647c9313e21c6ba3608a1747c8d523223225ca711e34c37c7f1c28984049f3ec6d03d93618c41c8723e1fe1fc6e8b914e4f84585d10e2cc6b95604b0ba248d523c792b41dc7d8930289163c90107918421e2888b05d23c4b87d0932ad1108f0871e4450368eb20e5e84590626c4b9151c429c4d88f1f610e369150c228c1b4970fb1a24988f8793fc22c49a226a8398b90de26c618970c218c3882e8fa12523c458791265b82e9568288088716e47c308550fa0fa1e4438ba4941f4570bd18c0f25e8ca0a2559f211624a3e91509b0fa4547f06f20c43893384a9))))))))))))))
(br 120
(br 78
(br 86
(k 8 22 0x4da0a3bc688e51da1367e8445051da218590390ed1ec488991f24444da1a1226e8869e609b434708ef1941965590f2227f88691320a918888c91724f88689f4040e4488f50b71c28984f9e640421c4f8ca0ca778438831322ac4fa1a8e85586c96e3bc1fc8b0d916e4388f0391225f89b089132096168411725d85fa021c67e8c50b91924fa4a0ba11e2846c8ce122164bf0f91a23589510e1264f8659568c8398ef10e07c7b8328b610c3bc1048e96e21c709761423648f0bb1e65fa420860864587b86e10e6f87f0b639c3e4a104d0b68c8375111367aa2a0f50be0690d1a227c8a91d11e08b0e65b8bf13e8d85f89f30509)
(br 88
(k 7 13 0x378ba2647f0ae1ec6f87e8df11c4348f07b27c23c778e70df2546789f1362fc6707f09f0fe33c6718237c4c9ba2321de6489b1422fc7d86f9ea1828487a9321326e90e1c24244c89b2326b84a89b0e637c6b87b09b21c4f83e90d23d07)
(br 80
(k 8 15 0x2263e4778d91f641c7290112312a8c818cb323212643849a2a22a5d88c8f62dd1f11f08f44c8a919434c312633c1268697e23224c730bf1fc24cb31050ee17c37976087464b70df16e35c5d87f4546da361de3f41fc7d05f126454808d72443151108398a5c83f4934642ccf54941669291911e24a17e47a361e6404c110e8488091323e30c59870a322225d86c9192125b84391e19622d0d24a8e86286291e2cc30c7b0e222e8c85d88f1263dcb70933f521)
(br 146
(k 9 25 0x3cc16e7c9070ee8988f1041989b1722946197621e7a86a9fe2ac2fc798cf1f23a843d1311a4f8528812266b8348210a21d446841132204e51ae468a51362dc7c8ef1fa4643a8444f344c24ccf11126455817d1311e8b8ba11f0ee27c5c8e344c174fb126454c90bf404294539110ea26418cc91f245c6b0d713e1fc2dc370ae19c2dd1707504445c9311a2941eca736c33c368ff0bf18c729170d136c89826c898822e46b90947c3fcc52021b63bc7f8d1454870d704d8b637c5f12645440c6b83e1024644c8a511a7a87785b1021b87f0d50be36c4249322a43c4c97612655833cd70621b48789f20207c339b27b82262d9ee21c4889b14a30c6b8fd0ff0d717c49a3610c44c618d722e0be8886b9fe36c739191111ce35c8c8910b68a8932ec2ec4d9ea908408f91b61fe0be209921662e849a2232c798fd21a4a81f4931ea2542cc388c517c2543d4931ec3aca707d3f44447a89916626cff09f1071fa4997212a26c538f321e35d0d202828174688be1ac17c7186d05f204088cf14e47cbf0448be438db03f8fa7b90505f14e2ac479f21fe4a90d2024651d)
(br 144
(k 8 26 0x1ae478b61ec4c81f3dc710e620c499230f62cc898ed23a30c868dd1f2034108109e60d44786188f2651b10f0be2dc068210e2264cb024c6483f1321343b86917a1d46d8aa1265b8f905f126738ce7e8374f70a71061dc59a362363883385b1f40f9aa0b7434244c521e21e4483187723a4347b86d03e5c8d511b37417c0f90f0b919cf50733b43fc7c8732551108612641c0346a97a01a8f8fb0811721ec24d071123386a8e21ae2168991d081354cb0d520e7380e5131c230c739e60f90b21a4174810f4174b90bd0a21643485c91f0d21ec6a87a24c730658a21645c8771263688901a47c9aa1ec478f31de1e9220d23882f8931aa73a360e20ba5c8391da0cc2f8f905ca266e90d0db1ba44a220ba0d2338e10394444484a9191c4f511d0ce1bc4448f0db21c598ab264bb)
(br 145
(k 8 17 0x828c10f62646a8cb1fa136799131a24641aa7b8cb1a24351d08313e2cc4d8a70fa1f67a9b60ce1fc7da020ce0ce108868a62327b82f86a0c2388828d723c7e83b86288f2dc6b8db1fa8986b88f2323bc678e714e658df10411e8e87092626c6d8b30750fd38c468b70e2076628628be2cc9f17439c4f8b709b186264809ee1be598478df35c39ccb05d11e8486d94e0b637c3f8eb0ce22c3998213e404404c51ea1f444a0a35844c2f91d21a3bcb709333c6b81a47b23a3ec9f0cb0ce5d8709663cc95)
(br 143
(k 8 18 0x3519c3d83d85589337c5f9c610259806a060f68981747189337c8396e0be3ec6b8e10f64148a9e609c5d1b624c858bf08213e2cc5f8413cc174209be1190d4b70ea3751b0e11f62542f85d17e13642c598830c62551b1c44042ac41a2640c8c8418c620a498709361ba599aa0b70b68e843a322cc6d9051ee4c8228bd1661943d8a713615627c5985994e708cb0670f62cc81840a0e4988c9ea1c60bf16cf305b44c38c4186b1561ec1e86146c1d4719be10e49a2a1ea1e64f87f3ecc10398f321c3cc830ef18a374828f52324348b13e0c620c5d84a97a2444487b44c5386290d2164d84a8c524c1c4628f50ba194269668888e81793e23a5b8449562cc5384582735c2fc6309f46429c8999611240c4c8ef21c16e4985b93e29c464ab113112658f3254fd)
(k 9 23 0x6622a7b8f310b21c2085d0d60330ea2dd152163cc6c8f536c0cd032cc7b8db1a2224538ef1ba21c358f543c17c42d151b21d64245b8cb1e63d50f2fc1a28384c9fe10e4da262263f4608498b3454848f32164a8314539660a712a59903374838c91de44d1104ca2a4150d0592262646c90938c454f91721ba40437ce320e1041c5052222242e8b90fb3146888785d3d44145386b9ea35829cdb1ee444870711663f4950c910637c888911fa3cc808bb21235d130991fa4442084a94e21d0d07106a23c4c97e8b8888db1c62fc38c2c97a1968085e90e2228990510b1862cc899261c624c9507b11e3545f8b713244436a060722248788b16e38c2c8b92127a8689152127386a9051123445e8ed12a3743ccf91ea404d904510e1044985fa264150d46c39443cbf0f714e198879760e52ec4890d0942fd1513e3647e81fd0335c2ac5f90f10414e888351323f46b07597e8084188f2368985e9031a2438559112162e8708871fa1cc5c9092264a8458b73d51908f0b332c164d90ee0b28186f8cb2e435c8c901196194828e21b24486b8350ca21c599033443842f9ce06b46453a2211e3f429d11196414739011f446c7e9111664a87188d9162dc6584c8be464f50450a74444787113232c738f54351d))))))))
(br 72
(br 123
(k 9 27 0x218b70934441c85f0921362ca461a44c82e82d11a1f424c514941651d0f523a17c888cb1a26482289311e8c8270a90be2e4348c92323ec3504f8ce1dc358830ab23c7a83588341423cb70bf1ce23d1d0691524385f926678678a924623c508649ae2325f9170c947c7d8809323d88b91f0931442fa1a19e23ca511310e3cc1b68e913214388388f311e46ce11ae20c17c8d0cb11e16c7999a0e27696612623c5595a14e1663e87b1561562cd1d21a2b48908992627c32ce311e29c2264789f10e24cbb08912a164548c70d223cab09326d070f3126136929070929e60c87b11923c1fe8c9960f624c5485219a1c853a363540e50109210624c5908f2642ecad1191523b4ab0932242642c8751a224cb937424c3ccb315623c2cc479521fe2accb08f2dc194ad0ab2343849b0851567785993215a6a8a10b30ee1564789b1269283b88715a23c49a221f4f90678c90b319e6588f123344718d72146e8990b31863ec4787b15624d251111c243476a0e2222643d88f24a798769aa1de568168e117a374385070dd1744947d125234828388b32162951d0691c2254468e744441c869ae19641ced11123c4c86488f24a2cc858c511a7985595a0c61d4808b10ee2f44d9113546717684842833c8513c2dc7b04a04c6e8190851245d86391e0c623e5b85b89e3144d87111a3bccb0298922e48f82e9260f62ac6141c8d82c4dd0dd1341d47d0772352512511e26c990bd1de1f4468ed20e1de41c92895385110830f62ac20c478c21acad0248ab42c178a50f9114424710321da3748e88d15a22450871094344c935515)
(br 132
(k 9 26 0x7a90505a13433cbd11a11a5b8838c523245d0d1113b444421a3a1966e88391e0c62cc4f8db22e798990a713e24c558b34950f0dd202494d515a11723e0744051d21a0b44c8bd2143e88d1ba3b46f0ee27c1bc8ca4a15c20ca70cb14a2c4648ed21c48c598db1a26b82352539c1f45e8ed14c2ac3d8831743888a8a72164786193245c2b0cf226494778fb1323fc8f9171cc3bc898cb1ea19621e678890f536c4c8561b633c7312513e6ea221ae32c888c91a21567f8399ce00e8ba0e0c529c2289f1ae1c46484196623cf30ef2b4086688ed15215a8b85d20a36c589aa19e3bc3bcdb1ce3843d8678ed2dc718991ae14e1a24684d21a35d250ed3744348f0891da5688f8ad166628538ab41c2cc509960cb21c529620b133c769aa339d609b38c4f86b16619e8b84fa1a166434c509f24c1bc8907d29c3fc4f8a73b42943196212626c8589f15629459a3e1a24646e90113e4347791310e1744a8618cb2c421c418712fc27c599b68781747687d15a2f47a90d09336c4045f9171266884da0a474054238c52166e8769ce3543b48e9c210624c4f89b1562cc538478ff162658448e33bc2ac5399e1624942f8f92fc1d42f8e3136808ce218e68d817e14e2accf0a719e658658b738c33c629c20be6b8e61231ccdb1aa09a2947a88f10e6e80d2141e81303aa0a4342845690d3b47a88ca4a24c234268ed29c3b43b8d737435c891aa226628070a713e5884a8b110e14c2e8710f6264568d514e80886818478bd1320340e82d07a1342e88d24a07b1324950f43439c8f8a1474284ed0c911e21d070cf1c236d111ba2b4bb)
(br 51
(k 9 23 0x1121067d8ab0d63ac3f4b347c2ac598c7136384930498fe0e48686b32c384f319230c1fc1fc3909b2247788504327c225071230832cc448d6858eb0d610c6f93e23a10c391ce4141dc350be3e46b88c90b0ee2686b88f13e37c738fb12a5988e86922423c5588941ce31231c617224c348fd27c4c91709329424ca109b22424d251d425436cab12620e3cc8591127c464269424142845589f474394688951de264254f911a4748b9054944647e92520a32438cab1323a84a9126784986919613435c7e87d2cc1a4798cb1923a8828b31ae33c3e912538598758fb1e6538e30b31fa4350b23e2360fe8f85fa4a4f847d052844147095a1251f4668fd1ba4a98a1021745e89922e4341648292629c24cc50a71323a8890a711226cd50a712652a0223232c6188c91e4943d89290e14e4989f09f26cb11231ae434418c919e0ee539190b730c8985090e1132e44293e17a21c4f9172cc2cc4d9ce0ee29c810b3294ed)
(br 42
(k 8 24 0xbf0d113e7d8b32161fe45cf30bd33c20cef1070ee47ce30ff1de6d85091f35c3b43b8f3162224e7021a408408b218c2b03b0c645c449a21264f8899661627c87c92a0ff0ad051ca09f16621c2b36c5da363f4df2063ac2180718e0cb0f936c41cd11ba142678d71ce4444045f9172247f0d11b6384ad0693541fc9903a8991f23f9720d51fc2cc5d06a2dc3d8993240f62ac5b8fe7a9b62ac4d8cb0d220c2e9071ea24c599131c62248c8710f31c69288f95a264226348cb10e29c528b91f21dc44d1f1ae4747f86b8b72841dc8f913216738718ab16e7a8448b91f2888fe6f80708640d21)
(br 6
(k 8 23 0x4787b0ba3bc4c8888e20ba21d250a72345685391d3844744788742c1bc3b86b464398b313e218390bd15c8180e8711c2374851fa1f23985d89f16633c6b0770df27c1dd0338c16e1c44329c1c25d8b71fa40c4287324c42c3b89a0270a22e4499230be5d8718658992ec431d40e68f91d19e1be858fd22427c379620710ca095210931cc24c3ba1e0e631820a063f4c502f86a8891323b85713e218df11d21a4942f87a8084d8a713e20c39c35d0122e354430b11b61ac419be3f445c6a8e676a361241585b)
(br 33
(k 8 21 0x478ad43c0ca1442686943c768a72dc3746893614e4644d8e22342c433ced3841dc448b11da7382dc8f10626ce30f316206a879250f61c4c50930d64142b4770de27c4790742c26c718833bc1dc5b88711e3548b8fb1e627c5382389b35c33c8fa161428385685f3fc164e705d3bc1da5b8b33e47327c5f89b14e2acad17238c888bd30c38cb323e3bc8687f85ea3a648f50ef0f61c4c507790d1723885d0f6264db04d13223c6a8771da284d70f90512dc5984714e41ccb12504e41c6b9a21131a48f8db1a26e847c7509a3b4798c5162738fe8d84f)
(k 9 28 0x27cb70c645c8391305312a3b4e10f942c4d87118a126348ef11223e494b90951c62ac88a322643b4ad07b0d50be1ac3516e3cc0b85311e2226e83d8420fa1d45d0352468685389b1122cc918e212a174438750de1a440a4a0e24948d05f0ea4c8498ab2b44f0cb1260b23e4c31f644c24c690f92cc23c499e624a7181ec67992164388dd2324942546e9191427c80e2243e4b90891da56847932908404888899fe434859070710ee1ad2309b45c26c49a3e1f44a83a8a114e2ad191c61565684988f0c62c44da4a2792106424861033c26c6b0ae23e4987514e12a448b110715a808920950d62488f0f62b47d8b1314c71cc8190f05e8ef14e47c229010b10d62c8778c62547984a8634944f8b30ff0be1bc259131ae6893e2cc771665f8c50b70cc678c32023242e84f8b321c3d49507713e254d709f17a254598f519e828899fe1ce33c6b8ef2c41a4598c91ea708fe13e24c558a71666d83f90f0ab41c2545709508a438599ae29d1905f8ae12a2fcb70ee21c6d8a70db45c29c439173fc45c538c339c1dc4a89f1666b83e8ad2323d44a9c20822c4dd40c2b2420940858d238c479070b21b627cb91f20be568d50b92641144c92515a374838f546424ce10e310677848c7104220a374ad0ba0be24d251321f2264d50b71ce3e4439171de889be0f623c3286b22e29cc94843d2ec248850658d114e41c7f86490b2026a86d9da1fe6284a8f93842e46285314e738318db16627cc309f12a1748899e0822c47091323e6e8fe07713e3f8b70ea2cc719ae2ec098491cd1b)))))))
(br 80
(br 114
(k 8 19 0x11f236438ff4444445e8439ba2b50905f0e60fa21d094043549f1a21f20fa6aa4a0d21f44b9091123e460a0a0c10fa27c4ca268686a8bd2221be7686a9110f62f46790e8c87d90b07344c0c85f0b61151d0450b62ec2b4ef111123114c50a341c858db0bf0b66786d8931463ec2ecef37c1ec298ef1c4e111108a1ec4f8e70711021843497a1b4708b124a13e146458b1474264ad1111c23e8589127a85184b8a33d43b8930f60f624c518e627d2103e8f62dc3b4871ba10e3483f889204224751620694747688b15a154990cf10e5483493e6b8858991aa1ec588e71212240e64ba3a12e7c94a0951ec3848b24a36c518830d214a438750f91ba4987093e13e374528ed3fcb9)
(br 96
(k 8 22 0x1c8750861840e5010c68c86b12621a448f70752326d87b33c8f89f0d145c344891172543dc71a0613e868848d524c434374868e72f5012dc4741c86315a074ed0430a333c7181ca1a2547b8e221a3b42dd111ce27c10d053141ac498c50930c68d87107122c5985e90d15a8ca2a2324447c8fa12638c798db13e314398b311628c38c6d91f0d732c7a87698a294798b30951f51b11516e314c71fc3748e90d1da1bc4f83446f1121a441a0a0ad23a43c9723622d150a51fc17a21a4c96e3fc888a53d50b12318a47c8d90d083464928751c60d54950115a7788d88b13e2cc6390508b16613d150931663ec458ef1fc6d83f9c60ba31c4c92a40cfd)
(br 123
(k 8 16 0x47c2649716235415a4b86d4146781dd052129184f90546c11624d230f642c1fca91322248da222227c88294a10e3e425d110ee27c444449162543d83aa120fe5e8448c70fe54a3a10e2e41ac6592e0fe7d8c707f2fc3b83d93e0b61f2439261021f44c9769285299e3e4918d51ba418e22b43385b0f640c970ef474215250b71fc2064b8bb24a1bcbf08312e1ec771261522e49f02992e27c3d8fa9084187712e18a438bb10b24c3148b0931c622c7f0bb10622ce109f1323883e8872b515)
(br 69
(k 8 21 0x10712e36c33cfb1e612e4388f0cf20e4f8569072fc1b4839de1de41cd70ad4544446383d95a3f48391545c23e7988f21242c6a9071fa738a304d11f2c4434588478b22b44f9011b63b4430d11071ce2cc8106f1de4a84f90722e348598fa1fa6d8d60e631c228cf2162cc9310717e39c8b867a16449d6678c722e162758b319623a868709de1667688e90d22e2ccd90e72242f43bcc31c26a83788134421cdb04d12e21c79907226224dd0f30d1354388599fa23c568cb1ce8a8449171526ba1e0e2114518cf10f0bb45c8f0a30c71c51f0ee0e28384996691833833a0e22e2a4770a922e6b80f8370fa4347a8db2462e47e8fe21221a8e9ce07224c3f90e1ce41c9f0e71ae3f51546c0848090f09e1ac4386b8c744c678b10fd36c1dcef2942f4ff)
(k 9 21 0x24a124334ad11e28c3d92634419e758a309e21c47843a1e0e23cc878a32dc5d915093162638861da17c3d85691e4144147d16226838c4309e106628399262c45d85506e31c2518e758991ce38c588e10c73743849f04f90a628478ef30c21c4b89333c21c7989f36c2b43997611e5185d8a33fc750ef0a315a7c90121e47417cb119a3b4828b3224134678438ea434448931622eca509311e0562191d20228c22a8c91d21a798878a90941f24789320a268990a312e5897a1be1ec2fceb0e620c4f8b310a0ee0fc2a80f8771cc4f86f07989f10c499d6254254499be5b84787319e818879460ee2541dc3a8831b437c418e61be45c519261f44282e0b70ee1cc8f16622e2dc819261f44484f87320c1dc9510f10627c5990a11e5186e1be1ea5b88f13e0ee224bf16616e6787d0bf294658fe0428d638c8f0432063d8370b713e2546d8c31963984f97612a23c798a513e3f83f88f28ce709306b17e428ef0f537c6783a8b310627c6106b10636c5989343c1cca90cf1963547f10b0fe5190e03da4228c8f23e224598770bb146418a910e1661949189f0f64547f09f1ce1ec6e92a6b83b8a316617a28c5990e1544f8a90b313e428708a31664346585e9ea2943e8fe83a3608911e5181c24f86338c8b90f04511e30cf30cf196598719de11e27c3d91718628ce711735d1b0448cf1260992125c1ec1ec7713e1946b8928930f61bd1709f17e5997606346ca50849de43c7691b0ee2cc07423a778ba354268ed15a7c89f09f08e46d0d0470aa1dc8c85945c27c4a8e2126236778cf2f4146718951b212a7689f2dc1dc828769f22542550d1026288f89f1ae254599fa758719091c23746783e5093ac8798e06b2ec5c9110861cc7588b8899762b46b9054848c90f1170ee27c1f4b346c27c7c8f61f249476921254df0bb0cf1467c88d92114643c3911f2c42c4953fc67)))))
(br 76
(br 86
(k 7 21 0x22c4b8c71ee3b4868772463d439d0912540c22c84a3a1b20f64b8ab10613673a2e08b12e068e51ee494cb05588716e65a321f20ce22d1d1c641c8582fa0241425d0d0833dc21c7fa3217e8187388326d1f06737c22c424558861064d8630ff1ca3b47b20687821c828e71de3d4868971ba40c0d0373dc7f90944423e31c8b3f41127b8e5202908849110b90e6458871ea36515)
(br 110
(k 8 18 0x7a8483f9061463a8d71e6112146718719da1fc67915086878179c63e4430ae13431c7f11f22431c750bf3bc8b1090753b436ce30623cc67a0608b25c3a8730fe4545190321e6c82686b91636c8b85e98e11e3a8ce12a21c2183137c28c3a8b312a45c12c3644487a1643a97e1d623e4599a09b12a6c8f523e338559230892fc2c87536d1b08592a224358a510e2cc1c6519368084a8390c241c8987509b12a8084b9127283f4670950ce47c8712e09a21c8b1ca58847897136454428d91960fe21445a4a1ae1ac2b88942422c4296616625c3588347cf7)
(br 92
(k 8 19 0x23a164779211211b44a88b11d31c3b44a9b623a7c85192112a1a4174f50ee32ce506d1113b48ea3e1c6224808db0e53b4444951ee47d0510523446c3388b3f439c2325d91f36c7284a8f72026f8c719e202908278cb222464ed43447c8292145445c1988b0c33bc254cb0951de1284aa1a3e435d210ef0c238c3a9211743e4728ef414254868252423b4c709099630c6b01c9151fc17c8d1151bcdb06b12a6784d8ed3dd230390771167b886a022241d480a3a1161fc6d8a538c38c8088f23422c558891923fc679fa18e38c658878be0be7a82f8d2384889760be10e18cc71ae36c6782f8e20f9474e111a8f84a921455250878ce42c6d8928a346c48d171ee18e47c6d843a1a4583b40d0f63fcf90f740c23cef08f484cd)
(k 9 24 0x1050ee10641491917434778e310126c26cd70bf11d21a1cc899152423fc829960bb4647e9131de2fc8324a1231dc9290d09615435a0223e4943f8d717e4d8b20aa26c7f88a8591fe2691e0224343f49b0bf0a4484590ef40426c10e5fa3a394769ae10e35c9089b17e41839d252421648f08f23e20c91a32328418871ca4848c87c903194b3040d1935c0be928c71aa37cbf11f26c7391517a40420cfb20e08d47c8190117a718809de1368688c88718e39c8686513601a808459462fc6f99638a4a65a3a42c389130c71344948d1fa334768f70cd1da1348e88d0763f4389252268c88f8850ab39d0d0cb0eb494424e31ca7d88f90d17e8381ce65a4a4349b03ba32444428e72426b88e863a4a598718a316e2acef06d07e1dc528639ce2cc268519fa1fa428728b318e2c4ed0e3435010ef0ef434929b223243431d250ab1368d8e51ee819120ef17e2f841c5f90322239d0d1961b2928b33ac444928bd1548c8758778b322c7b8e52323485588b38419e5f8b7192162658b31fa464839211be44c6d87d9c20fe7f90e14622c3d9c60b346c908928ef22c39ce51ee6b8449250d62c4718bd23210e3250d4241fe928c717a40c8691f01a4447c8f711124a9192133421c21d1d0aa364518ab404950bb1091c682840cc119e494829460fe2e88705f2541b4469b615425c419623642c42550540442444a264841764392505e1dc378369460893ac908be1d61b45991721a494908a30dc28d030b3112398474d71963f83f8b7146718328eb2061cc8f0830e62244387f1566fa361be21a2f48e8fb2263f4eb03b88914626a360ba1483b8451122cc650bd43c1463290217e494558b32543bc4a8db1c46708f1460ee33871119224778950db494909030891628499a0ba43c5d8d705920c26c9299a0ca1b5010cb1363883891a1664a8893dc174658b305d1dc478478da1664a88d21a1c428c89394f5))))
(br 74
(br 132
(k 8 22 0x2cc3bc358799c66384394e18e498798ad1d65d88ea1a11a5c8569110f67287085b91a38c5589310d27cc50b318e5e86284d0861ac7687710a4445e81cc6b39c28c5689f1667087394e648493ac288a90e23d45c8870d21e64145391a20a3e8f924a1f236853a3a23a5688934429c214ef21a1347f87f91210a76851a3e0f62dc9f36c1342342dce71ac21870a063bc134c50c50de21c408ef22445ca735c18c3487b10e27c5582190222e5e85e8f915a499ba17a2fc6385d0873043388889f12614c8f91b18c5d96216e16e838f311b28c464691191ec6e87c8490d26883e4b712621c890e12b42b4810891c4cd)
(br 114
(k 7 14 0x2cc798427c85a1447988d1bc6b88d8a31be4846390f47c8683fcf937417c63a3a0c63d45c8679ae102708871943dc5990f1162ac4945692615a8189e1721fe7c87d1ea152888d70e323e35c888cb1128e85ba0a3d8398f51c221c3048b11324cb1)
(br 123
(k 7 16 0x5988c82983b9c22a8b944c2cc27d131722c4371130aa0dc191130ee2085b8ab12e27c498d21ec738599968991d2363046f91120a3e82acb91c224c6690d16625844cf511b1823e8e10931ea3587098a334598be0933842cccd3cc0ee70863a263bc6d88e91332c44cb30ab19e37d071a20e12b4599253348707b1660fe658db0ee226558659167f83f85111a3149187d9031e648c3b0513bc1ec468fa18a3bd0108b10e2b45f8b12a4d7)
(br 141
(k 8 20 0x1131723e8b938c66841a3e3ec6e8b10cd1fe7c876a020820643243899a1543e8b10552241f4a9172868869ea23e3e4e111f07093e898f30652065188907f11654a2210e2e43e8bb0932a417c7f1ea15a1fc8b1c28a86684510e08a5c85e8ff174408768f9234588898713842350d0bd3d5190fb0621ba7a85388921422454a2204a818458fa13e808548df1ea324419628e81f4ff081a3a438731c60aa6b87c97214624ce109f10e1ec358931ce6685889f3d43e45b9171ae1b4519069084987b10622c33ca305e8de33c628fb27d2305d1c20f62c46d02c9c27e90d10e1623e82c4e11f64344387d44c324b90c933447c8d0eb1462ec5c9f2196214458a3475250669f2384308c911927c808710db22424ca91ea10a8e8449010e26b8378f3234b3)
(k 9 30 0x1a4e111a44c3184691214e2247104f1463cc6e8a7314eb0eb3fc12e8b8e723e5b8518ab17e38c6d8ad0a33cc7387599639a4644c408859123645c85507c8c93acc50e2112468db1c2878878a73bc3f83d8ff2ec588c71be3380cc3185315620c498e32261cc2d8bb18e3383e10c8182ec4485b0d23e4758ce7e8d722a4141f243ce120a10e818829721c2518499be0be38c4990f2067a82f4970e140c7a8871cc384448b90b217a808b11923e429c59a0a3d4eb07d91305f31c9714640cd70b312e40c40ca31ea7f86783094e10e4445991219e70844a1614e8a82f8fe1c640d01081a26588538b339d1d08108114624c5988743c3ad110a34147c85191a2c42cc8990f12e8aa4a0bd1fc879fa6083342aa1e464258fd01a0c919c730d221c548d71723840f843062414819153b441c568cb0fe15a2265c8370fa2cc38834477a4a2acf521612c1a43890e878878cb1467f8838a72222dc648838e23046d8b30ef11d29ca30b71fa28ccf0b309328d0f10f1de3fc8388323a658348b919244c718ab1b623a51a3e19e2dc7e8ab48c2028691d11a3252510509e3b4708590ca3bcad3ac3ac888fd1821de568a335c3d46490f0c91266584516642c5e8858e23f421c8591f2b4bb07d892a264448091d3ac7f834a3e42c3ac51a461c2444ad3341ec3b4cb0c9154298ef0671fc858928cb216388e11252dc224588b90e27e8558872b4c722c2e43845c9031cc4380d1fe07c0be43c670c46691308635d21)))))
(br 68
(br 86
(k 7 25 0xd52dc238550c63d46e8e50fe2348282c88518e394c515224a234fd055916494498dd3e4768315051ea8483246d9263e4828a918621c46a1a2369085483911a20443a3a12e16e498874441fc558871528a81c8a315636c7988708b455190a90cd3dc438d70cb2342acc71ec28c4b8873fc24c5d86d92e2040c64b96e1fcef)
(br 123
(k 6 13 0x3bc930f621c7f88d2466b8b70f63cc1f51d1262cc3cc5990e21e8494e1110fa4748b1be31c9086a8fe2cc499520fe1163387b2062146f94a236454538850f6484ab)
(br 114
(k 7 17 0xa710e39ca90fe44c559210e728c4988f89325c2ec3d90712e28d090a33d424c7f8769ce07d39c4994e47c8b88d0ab12621c3f87b2a51b09716229c528ab24263842ca31622344384395224c24c888ff25c8d83d9566f8538a91ce24c7a8498a72c445c9743c4949189315225c8984b94629503)
(k 9 27 0x43c8b91f0fe2344d8a710f25c414b31be21c638498a336c0824ba2a126146878a740c21e4b8a32c44140d5131012140ac5d91d21e6d89288512421421cb72223884391311326cf30751da4044686b21e435071051ec20a8b9231b610a8990312e13ca30851461461a8f3222494b142444c8688d0fe20a44c28d0d0a32350f09312e3585189736c434870529023bcb10518871ea2fa3a1de5d824c539d6234528974242c4c71be3387d85f0c712628c6f8eb30428d030a31262184ba2a5f843c671f27e85483e9263fc888d91ce3d422e2f9130972c417c8742429d030a714a2a50f0a53f45519e4986f1251dc3d8bf10e47c3f80992525c598338eb29c25c8d0719d625c85936146424a506706a212388860340f82f8a705b8cf19c8b926294218620934241897615421e2a98e0ce7e83da066680cc878a343421a198f3202024434a31b4024889ba0f547c52886a0a2083cd051b644c5d91f3f443c548eb08245c51a3a22617c3f8ff23e33c6589720a19e28c8b9133ac36cbb13c2dc45c9714633c6b06ea262945598e1ba33c3f8a71ce5888f86591323e7f90714612647d0f0a935c1f459a2e5f831c738d70de4047d90723a44ceb0fb3fc5f88b8e72ec8f99a45837c730aa234548ab12625c518cd1da10c818dd21e90829cbb1921ac6583496e1fe2a4bf19a14e848c30872c43bc454630d52a46893610e29c868b105f26c484588873ed1d0a908a3248b0a92cc444409ea0b321c459212ac22c2187f16644458a2622e2dc5591a1de0dc2f86717e2ac879461de1f42ec6f19e21a3350910945c19286a0e1d616e89a1e21e1bcf506f37c1bcfd051a12354dd24d1b))))
(br 86
(br 96
(k 7 19 0x3a8fd0c21c8590f93143e4290922e41d44fa320b23e47191d236358384b910244437d1918a3e47f0b921a3942c8f9102214ed09f1f221c4b9ee1da3dc234f940c3dc768c511a2ad0908110b3b43689b1fa1f4930f72163b43b46d9c21e66b8868ed24a6f8268ed0ea434e332425c5589f1268084688513e16c2e4971c643c1a23e50f22d15)
(k 9 21 0x1c21c2428438853e4424ed0851f224c7691d0ca2e4591aa1262a4888e718e36c5d0439f26882ac4589313e2c84389213e24c918ca10a22c27d1b14427c4982e90e54855a16648344510870a20a25b87f3242dd1d0511b26a88ba220ba1928589b2e426c4989f2a41ec558b7083324549c236834442c672221b61448b2063ecc911d0928d8e123224222c454510aa196848778510828d84d9e62367d90308b42cb905588b12627d1b09f42422cd11251268184f89306d22d2316424c4b8870731b646c919163f4718df2423e4a91d42142fc5584293e26c6f87346c4b87d09f0da5184f9ca1fa2a84286d24c6108a90e18c2dc7b1560a23244391127c5485491713e28c559160a345c830751564d83f83f88325c4849b0a3214e11c4d13448b1463bc28c5908f3e41cc338e720e8687f06725c2e47597611346cdf0972367b87c86b87746c868f72a415648d1b1ee36d210770fe8182c84f3942465c903083222388a931c41c8d880a461362c8c509209a1d4708f71c50903f95222c8484f1723dc389214548d03a8571c4468e108511a3dc5589f0ed0fa24d091ca5c88a8f70e23085c88d3e422c2148f0c51de498611fa1263e8a30971c44f99210a0bf10d1b1ca25c1443e9161363895282819ca310f3ac638fd0518861642783e85f43c8b06737c1952128c7a9130921648c8730fa30c6b9230be23236a3611e20e4689f3dc2341fc8b10627c479521262ac4f8e51ea6e822c22d1715236c7791d11d0ca8d9d63cc22d231ee1d6474929f211636849a0e6486b8e708f2ec558cb0ef0d62ecbf0e719663a121062ac4f88f45420c3f89f09f2142148f3fc81))
(br 70
(br 98
(k 8 15 0x10316230c47c859460ce908559ee206838b30ab1367184f9f614626c859e6156216518c30a325c5982acf7242718518c31f239c599e62164d8fb11f1ea39cb145ce31c4f31861e68c8631f22cc30c598e5146858599f61663dd210a32c428d0343c1fc21e4f91626c23cb10b125c6f9210ab3952310d22a47c4d8f908f48c22cb307f27c26cb107d136404918a313e2cd2108f1662c4e544cd12262cc8b8e51f24349088f20a117184919360fe7b84f8cf1ae5187b0fb2c51b)
(k 9 23 0x479090a920c3b8b304192324a71829c6b35c1accb0cb17c47847a1a1523b8f9136208418ab04140453a2e13617c38c4d8a92322c48309b24a4642a4e323c26c770a929c2a4b31341924187a8d72a41047a91e45c23ce308115259855a1a0d62324783f9669286584f8ee80815820901114a71011b24d8b22063bc8c851a0231c2cc539160a72ac671030da848809ca1667b84789b14e14e6d84d9ee868778e30ea36459a2611e29c8d8b3136908538b30e320235d1f1ce40c7a8ef4947123e41d250a743429d010a614e718ef22623e4d8869b21c63bcbd0158711c26ba0605631d1906723c4044f9f60d633441d051460fe899212cc25c4f88491e7a85387a9522025590f1f61ea51854a2626c3d4b132c28c5989b46c44c5888b1be48439c7a85d3dc888598b13046ca2a3e81ad2306fa4643c718bb1e63f46706b1e64585489f46c22c37c9f15629c4d9b6236294fb1051de1766d88b42c27c27d1b40c11d3646b0d70e48b8c110f15245ced09a2e83d47b12521442c79a221c448c8f0f941c43435905305090630ee27c1ac4f8ce4552108f2161864d8e30ab40c40d251e611623ca93dc2ec4788693625c4fa260fe27c608e721622c848528a93dc1fc4fa268097222e4643f4798df1cc29c718ab47c27cfb11f18c4187990b1f645cb30f318222c728bb1be5184d88b94647c424ab40c2cc2cc4f9e63ac2acdb1ea0a51368594614a28c3dcb33ec1fa3a9061e618e388b349428d0343c19c518f710140c72a4213e28c479031c632c598f91560e24d8f746c3e42184b89b36c558cd0ab14e8483d85f0e23047d91615623c4d8ba0e69084b9be12e72a4609a2943f8808d925c4f85189f14a308928ea8984787b2423cc2ccf705f41c17d2511b1e6428fd2a4d1))
(br 66
(br 123
(k 7 15 0xb318c4988d9061ec3e8db27c29d1724613e55821c9f0872ac48cb923c23cb10c307d27c4392118e5484188711e29c7794a07a2e43a85906a156418770d91521a49f08f48c19c3643743c2950126c1de4f8a909f21c618cb11e14e5584788348c334848a926cd7)
(br 51
(k 7 15 0xa7494688ef1665281dc89a1e4f849a2e13e55871855a2e3848f0a548c2268b92326ceb24216216e2fc7794a21c598438932ac1c4888b90ee4d8878678d22cc8c8ed1564fa36204618b116638c47c691f61c42c8b9042c9345c2fd191623e45c862062134588ed48ceb0b64b8c7)
(br 24
(k 8 21 0x12e12e798fb2161862cc49a2e12e9186287509a2c4498ed44c7e91b08605f08f17e7389f19e13e8fa360b10be8d86f45c27cff0ab2261ac298631c630cef22a4b8ef0be1bc2c5071da3745f86491e16221d1f0ef27c4145f9fe0ea2fc8289f1c2738528cb16626d1d424639d60f91d42c88313e2268088ea461ea648431d62785389f11923e3bc9711b29427c529526b82c45389f14a26c45c930b144c45cfb3ac1622ac8090b12675a463f48a91b43c6f921)
(k 9 23 0x1f23247a9250db1f44051d0724346e81c8d21de3e4b905d10e2c51909b1962ac498b30b138c6d8828b148c2fcfb05d10e2c486a322785b11d0a549447849a2e48c5984996210e5588993e818758b31620b117e7594e126528dd13e12626c9188f22e2ac5889f0dc4ba1e1e61d4418d713e474809131ba10e8f87a99216c6f90f45410726c8987b196294158ab0db13e85a0616e32c839111ae43427d190f31b6374778ff2161d51d11d45444c7302f93624d1711720a44c2b3ac2061c5171de36c8691121644c8e9462260db17e2e4888da44ceb1464b8518db23a2161291312e1b50f0bf1b644cfb0430b641c8982f8932028182b0e628c87a4a0ee1ac3d88310e4145986493e2ac5484190122e498778a91c21de3851726c3ac7d8cf21628c9747c4145289b0b917a34470871102518528e61ae898db08b9463e48689314e1b44da1e0da44c9748c27c20c629462a421ca704d40c05641c6a8da4b87a94a58a120ab14e226528db1364f8931560be4d86b1b62941748709f20245cb110c7319a02f9362ac5388994a21c6d8868486d0c20a916e32c4183888729c598ab10526c23c5389b2fc24c9f10ceb04786b93630c588931561864f88690820a4d84d90522e758db0db29c5582f93e20227c9311313e36c8708f12627cb110c23c35c9b1862c4498ab0c327d2107a0391521e24a17c1cc9f11313e4984191d07d23a878e720e5388b8931ce35c8989b13e558b10750a720c6b9032942944d89f3bc370404432941b8cb166196588ab3d418a1849b13e13e1b8db3fd1b))))
(br 64
(k 9 28 0x7f8d516e3f46b8459de36c4f8930931fe478809460ce6f87399643427c548a714624cf30df1de7186088b3ec9087f89f11628c25ce70dd36c658e31de4647d9ca24a27c7992114e23c8a8ab14a25c7d9ee12e1fe4784b94a304518931fa8184588f24225c8c84594a28c4249341c40c4446292e27c498a316e1d68a84b9ce41c6fa1608b3fc19c4448b3ac2c4550eb42424c7d0758ce668478d11663d4858461161b8558a535c464e108b45423c4f8eb1468e92108f1d62fa1e13e23c598df0478c21d49710724c51a26083916548538d10c323c7194a14a348770973d4294e71662ac30489926484305031ee8b88385291e1ee538a312140c7a90f08f1b63d47e9212a42f44946d0371747685199a1ae3e85f22222240c730c516661861a1a4b843cf50d71ea7b8bb18e1ae33472a061ba23c639864449f05f0df0ce23cc324c30c22c9f09f31c778769be1067b8478972c47e84995616637ca344c1ea4447c8833dc528930973047e87b91616224cdf4552308311e2a41a2458722cc28c6524a2c408a618d12022ec3988b2948a84587d1ee1ac35c8f162294a70290b21f45885894e43c9308f0ba2ac589fe05f0741743a8e71647b8291070d4454378a71c422a888ca4fa3614e2c42c4538ce1668488c8833dc5584987d1821a46b88328c548638e12941cc5191318a464e50dd0ff146688c51ae22a24c65083166314f50d144c44cbf1071fa28cb122d1f)
(br 84
(k 9 24 0x21c398710340347b04f20c8a83d09216c1d4528931fc4b83891e498a510e23c3880702643c8189e27c4d8a510e23c114710260650ea0688331cf712e4542485b0c41062783a90e31c3d8df04f194478228f71c42d87f10c0d20923887501c818eb0650e25d90f18e25c5505d07f1ec8b8bd23e11721a2f8e229420e388931ee2fc7d8e12dc1ee3548396e1c4751070553dc528ff0d62c4f322c1260e24d8498ea29c3289f1fc2944d8933ac5d84906a87a1743d86505f1c43f84322c0fe4983893e0fe4d8651cc1fc2a9150d61645891e8d81ec5b8d21d48087109314a27c4d88b11e2780344f89b11623c4f0c42183a8a508f13e24ceb18e2a8970b684829444c8f13e26c8789e10c2d897033c1a8b921c23c3f93e14a6d849962218bb46c6d0871961be8d88991e25c4448f91324a10e7d8ff1c23cc479163e87b87b92623c23d090930ba26c5b88991e1cc3887d46c4443888f0d24583a87d0fe1a438a4a0e21b422d2535505039c9f12623cf708987d14e3d4618a51fe3687f93e26cbb00e04c0c87307b10e23c3e8cb1546385b4840fe24c690e21d44787d2423acfd)
(br 82
(k 9 18 0x87344268e304d1845c82e48b0fe21c4182692613668a360f620cfb11b12623c3fa0617242c8c90d2020ee1845897e38c688b344c0a20e4c90458a2484b901a97223c410c93ec1050305109236cc10498a223d0b0670ef4448d8d91ce40cb111b11321c611941722c4bf13610671880a261131849284d0b912458a320e146c248b13743cc8d92511e6885b8a31fa26c4b88f1ba1c223ce50c13dd031d47f0ea29c8f8650d620a3dc6687a8d62488f8db17426c37c3597223c1945d0e423c3f87511624c5106511e58823c9b14625c498c20ea25c3d87f3ec0c4d716691838cc908b1ea39c499031c65888a892232236249a20922c41d45142c34426c4b98222258a261f246c808630f7202464498ea0c41d44311b38c25ce51b23084984f0da3dc8081892e0a2458819c65c8fa06b8f63bc858751fa4d8770a31fc4348307f3d41f5190450d14346b8b30fa4940e43fa2a4583050d14e38c6e86b0b9464688b324c6905990e2f45184389b1fc2d8418d210e20cf510924235c3f84d9463e843843946739191111ee3ac1cce714616c878f523c4345391525c71)
(k 8 18 0x438830871164d91922a24a26c8f05d14e324971251ba4f84ba020f527c3d4a30b63e434847a22146659031b20e630c7b85f14e21e7591724c1ae1fc9f44c3048c9070e21c65390b1133bc36c89a1a192628d720a4b829c8d90b1b640c870f61a2384334b3212498518ff10e55871a2617e21e518f72262463d8929e631c1748290940c9708718e07114e459d6454849130a31aa17c4391343c3850307b0e20e2838f33dc9f073a362261c4d52160e240d07113444184928d932c0d2929e628c9b47c43c20a49a3623c1b45e90d1b64049b1f223621ca70672124fa3e24c538e32020646485b1ea10e4243393e1c627c8f3ac24c6ba0613e6f8458a711e43cc70dd11e364538f9454b105189b46c46c6711b24c4783392e16624c4b9ee1ba25c8388f1be46d130b945419c498a345c25c1ec9f16229c7e8a30ce2364784b9b29185388f1362c4f94847d)))))))))))))
(br 118
(br 86
(br 80
(k 8 19 0x26cf918c8284d8fd2cc8b82c90521a37cef0631f220a49a0211b3bc8b0ee1ea4748690235c364848f512c818471b2058fd20a08e8e85ba0219e7c952212728608679f24245b8439b247c4ca2a04a394418f321e4743c85d0d221c6f83b9361221bd014642647a8cf12226c4986b87930c20c4589b1262082c8991123748a9030fb0ee318a92dd210931b22124c8909023e4f705b89e2ec7287b0bb18c5988b92622c45481045a3a21c86986166204994444248291d17e22c8191704f086548e5232264e11191fa1ea8891d1ca2321dc878fb23a25d210931062050d06f3e4db)
(br 72
(k 8 19 0x1de4b9ea38c5389b0699ea5984c82a0fb39c3f09910e2689091d16c2cc8684c90e31c17c97136888598ef0be36c2cc9b0b338c53a0611617c4189b16638c2cce714e2461cc75a06224c504d9ce3d477121099424d70ef14e26c598d70eb4541e4891ba8c85d89b0e622d070ef07b434838f50b3264798c10b91ea35d170994240344591b46417c3b90722e25c27a021827582f88313635c618e322e3acdf32c4841ae3d92a1043787c89e3dc850870cf0fe41c43890883464b70cb25c4149b08e90e30c419092cd1f)
(br 76
(k 7 21 0x152308c91ee3f47c8d908222c7d87f9193848587c9d60f628875a12232474808e11c411616c7f9521265d8df20440440a1a23a24c24c3f9ea385210399024851506984e8f631c8f81a4543980697201a868069ba166454fd4440f223a45845a2a22a398930340350112137ccb)
(br 68
(k 7 14 0x12612c8d8ff3d48c85b21a17e618fb4841e6909b62e424c2d8fb4041152fcb91ee28c1d4db10107125451986146848f62260ea618371011cc1cc5f1fe4087c91d1467587d87b1b625c5c87135c45c6984ba0a2e48e9151153e511)
(br 112
(k 7 17 0x3a90e4643fc753641d4650ee0ea124710571fe468839131661a49d0a90ee4081948b16c236519ba13a12a4590f242234479ea22e1dc72a022361064b83a9528f8549c611a21c21c710871d421c9d0c51fc38c9511e8184084d8a33fc25c458ca116398909c614e25d1f06323c85)
(k 9 23 0x33c413d461a2235c4450710147422cc51b63c839417c6307922c3b9722261e49510a2883e428a022483d8e210e0e2434728951f20848097224c42a3207b0e43c84922284813e33d011f219e888888ba1ae3297221438a4612a1ee1e4248e31f61c48590f2323e4b91ca42469242172144388b20ea1ca3d8c222a20e288438b913635c8b8eb4444346104f8eb44443a3a1aa36c46a420c248493049a42444254cf10e209b20ae104759030750824983086210e7c8468713548e88d8790d51262ca4207922c598850ee254388a220628d0712145c11a255030b3136428678c537c4ba026487a844cb34447788f0bb10f1850d088a2641c778638e2288dd07b0e216d1f07138c7f8438750e24449b0820e621c679f61ba6f8678ff23a3d5210c90a20db15c4b936798388719e61d50109313625c3888f12a2343246f8eb1f6315010d31c61c490916828388ef2121041485f2424641c5131ba2e4d72a416c459111fe0b92365da1221e278d30933247b88b9092143f4848c91ca34c7f8e618447422c411862fc8491911141c6da2a2123d4628c31ae9084245f0ee1c47e8f31ca43c48c678d713c7f8dd08f45424c4688b4841ecf709f31ca90c30e648c7d90f1ea2e50109320222c8a88294623ceb07592128c598a737c81109236404718731090e6658468831c628c42c932e412c1c4873d43d45c8871ec2e48b0733ec21c3d84297e484808813fc234db0e710229c29cc91a6126598478e50b2404cf0790e234c9f07136c1c43a86920c27c598930f646a2622a24c5983a93e21c20c8f07322a458851b66181e4918ce144499361264741e4a308b1c44e882a221f24d84d91a07940cfd3acc1))))))
(br 74
(br 126
(k 8 19 0x8491735c488bf14e122778709021ae9085396232c264a10570ca1cc4e8812367c8709c62a4184388cf0d210e5487915631c33c2f932132408913141322ac7d8cf122628a90ab13658912206444639171ca0ca41cf91070992ac888c717e7782451144c244e30c709f18e818a13840be559121021ec8d0d70ab39c728e315e285092e41ec3c85c9421b65887112226445c57902132558488811422c44c9fe20e0f2578bf18e264e30a315626c5791214254a321722442ac5b20e2f47188f9120722442c88940c5785c855922738558a30924084489f214588578b919e24444a3209238ca90a3156064448872642dc5388728501)
(br 136
(k 8 23 0xaf464859b20f620438a1a1de8489b18a23a17a4388118a1eca10c31421ec4385097a1c44ea022ac37c3f8619130a2438af13e2ac910690f23e45596e36475a1a374579090dd46c7288d99635c3748f0dd4546687b07b2ac0ac8698a4c8848410c21a4265191ea4742890109f1e43898e10e2644090b0d227c8e8918b331c1168990548427459a3e2ace10991763348188115627c5991721a3e4454eb12210219c4787b1328797216e122559011362e48687f0b742c1ec5598a17a7c9190af21e39c5b9131f24c8e523a44889855232414258639ae4244886b9092364385593610e759620721ae8a8b11f244c0e47c91722a6c8eb0eb1be35c7b0b139c0e48e9ca3848d1131152648088a91a1ea434b10df19e364468b1464a9)
(br 121
(k 8 17 0x57202438b71ba4d82285741c15c629013848484c8663ec2048fa1a08a2651309906f26c43a321421bc3189b1a42f44044d8eb324848409b22a42cc991b6244464a11ec2641a44c8e2184408709421c2488408994842044ca0215e29c5189b2f50b0510510d2908b90c215e4085790d2441c41c52110a5084086114244d0705306a28c2e86390a70870891142214fb08f8fe22643a0261848c2a8691229087090e2364d9620b62042e4d909a136348b115e15e808819963d48d)
(br 111
(k 8 19 0x1c4818e321646c23e3c8b91040c4990c9144918a90d9184324b110f20448830871152152209230d92041b4990dd24458a320d61eca10670b218421c539423243d4b123a20c434913e417c7a8f723626c85855a0e43c40c7a972334628a10f521e285191190eb31cbf10729ce102f9c21c26684c96e1c28784c8710cb3251b10b19226440a3219235c4d8af1863d46e9c621a4482f96222e4887f84189b3d4489f21b22648c94223619ca94841c426c388a347c2e8310e70e245c4383f40c174249ea09a21c42c3f2643d47386716c1342da320cd1e45f88720a5784c9420e61fc2d87b21501)
(br 131
(k 8 23 0xc928cab0c91ec2445d07b1641223d8672e4348288f2184314849021922cc558c30f22047104112222412471232184b70511563248487123c1e4dd11921221c3bc859025082f88b0f22bc7b847479112315090711426e932216204778610e226cd90c91022fc848710fe0be3249b0a32065b8599421366c855a160e216c9947c2042148594208420891073122335190512dc2449b0a1184f90818a3156678ff1ba39c7584e91b32445cd70c90e21ae629191de8485989f38c17c3c9322122e4489ca8087290909122c265032023ac339620e62ec309192122023c84ca2a3647d91a0c2404388911ce2843ecf50a340c1c4308a1122868738791428a88a9625483891b0fe1743983522a162458eb0c90c34645590a2a427c429461c61c44796e0ce20443c7111e28c7b8b313a8482ac8516623c51a0613e2dc5f8a3264e1)
(k 9 23 0x6786798e0a931cdd1f207b4848e8e515e718588849ae21c668af0c21c67091e18e15e719d61f22c47093a1762421447599242430889106244808e52ac284578f712210a3dcc90f92243dccd11923e3945793210a1c44ca060923945088b19a42c8f83fa2a22e7b91915e2ecd90e522a465230f71ae21c4d8551225884c9032e4204464b131c1a41583f90a15461834a0626c214af0e61b22c4474a11328a83c9ca0ab3644c99a0e24884898e908628319322345b8c920a1c40e28a8af364eb32c1ba288288dd23c2150106a142214a91d6152298668910a623c2a889314284589062022c4490850a66d84d8531f62c4458a10e28e85b89f13629c5984f91f4042cc908713d47d83788110e2c48f19c1ae3791f1741c4548490b10da4785d1b68c88f8e11025c89236415891232484588eb2020648f8489011b63982a95240c2c448a2a1ae152464818aa22648844a3a2f4710d723e2e4629151ba38c8186ba02464548ba23e166378d71d6428f616639c879230e34742eca10c72e423c599ea3747d86786e966808479f213e23c758e111682838d1d2dc3e423c6d0f6224598dd4641cc2f8cf10e3ac5ca1a0b738458a2a4c82cc991f23648c8418d723caf02ea42264484810830de464b1087132204cd0f910a4648b8892441ca718cf23a5083788111a26c4c97265a361c21566288109938c2ac708c32065c8778e3224214c91961de42cd90c51727d827c993747c87d95222e42c7d88590a3fc4850f09088e81a1a09923a428b915233c5e8d908790257a320a219a4086116e3743883887f8b6374991f28f81042a932424618cd0ab1865c84291210a708a9404a3))))))
(br 80
(br 88
(k 7 18 0x8a9c63cc6e8a518a908718ff3d42dd0508b41c36479a1a10a3cc2e8e31322dc62a122422ec3f90d1161ee3ac1f0961846c99611e21479915384424658f514a7c8909093f426c7c8991fa295011211326f83681689b0d221c790eb1fa484528ce1f61dc8b0b72751908a90624c4587f0cd23c2dc9d10e37d11)
(br 128
(k 8 17 0x1e61262945d1e634c8720a484c10421961744e8890ea7e90d16638c358830ee0ee438618ca224c10af3f51b08711903521c358cd46c1d43988b1742ccf309d1069082cc270b67e8839026a841cd512610e44c48905174868810932267e89216629c4d88490e22c3f843902388458af0f22329088726412c2b8668c1294738319aa132678448ea1323784c919226434b7214174498872a413c2f4cd1260f24d85d0f51ac355190651222468c89b21c1ac8907315e0ca608a9116214bf09b0b72245fa1a0ae0c61b4c341421c868971122bc5c90527511)
(br 107
(k 8 23 0x893d50b16645c72a221ec8e8fd1aa39c208650889ea3dcdd0ee26c3d43c8891322a46a8fd0ca23c4ea420ca5c89091338c2e50707b19e2dc618ef17a36c3487903c97a6e8599ea1ba54899384194598bf20e2dc2ec4b9ca1ca5487a9de0f64489b364264264892461e48f8eb1fa41c37c888e32e45498a10626c2bc4d8a710e728918eb18c26c419b60bb3948b08310a2644588f0f6908484451ca3b822d2130c274275051861fa4583787711637d1b2f4114b312145420c5988b2a519)
(br 114
(k 8 21 0xcb4143890b13235447c8b9f63bc41449873206838e31fa22e7c853a3620a918a90e131414e7e8211131c4248994242468991715e2466283993646c3bc6284d90e8fa22222364848f907902420a3a18a48c879050be3ec2086915e2444da422422648482107910e444711aa10e6084d97217221cd90b722254a1a0873ac5790f0494244442115248421d1b1be10205c358871ec32c5d8df18a36c579fa1361ec458a71c42e44386108247426ca914a6a8578df26519)
(br 93
(k 8 17 0xb91de1c66290b21a1260e27987b1be2144797e1864344344ea1238c6c8e10992e46511721a888719ba07b434484991be236478b33d43bc869111fa38c7a93623637c7706722223c7c90f0ff0b343c868f621426c719fa2641ec619e608b09e328e31210d44d8378f717c3b89d4742dc4b85ba4245c5387742d130bf09e1bc46c678ce3f419c8b91e1dc484828d918647433cef18a434548db2dc33c26cb709345cdf08529d193d4628dd23a1dc264f921a2e445c7c91d4441fa349111f21a8d90ef0ce4744d8991262a44f0ef2743746290d19e47449899152364b709311e7587c88b222858274bf11e29c3b8cf18a2221dcbd46507)
(br 72
(k 8 21 0x26c458af4645e8464bd444599030b344c1162bc75a3240d0708716641cb90b34741fa8c88ea226d88d8b91154648ea1a1be22c8895223a37c8390b10a3f4549c20b210e8691320a2f4888a94241fa46c868a930c838eb16e2321dc7d88336c6f8a710d0ca59a1e1961193f4670211ea4448e8fd30426d0707937c1d4853e43e45c8e311226c8e86535408b3bc8e8df4645986a94e232579e60ff20c2b8fb23a45c578a918a15e2146fa321f214e8991916637d0f0df0f625c6991b47d21)
(k 9 30 0x4989e4248a9031b61a659859a363ac2cc5f9072a42c8c52361ac7e8133bc444208f93ec3c82c8fb3346e82c9ea0a71651910e1de3ec7a91936c3dc538421261161fc538b28688d88891b1042e90d19a8984b8b70d31a43789d48432c2cd1b1d625c4642e95e08226cf71d41741e44d8b310e3a82ea261261ac13c130f41ac4989b09b1648d8820b266a0e11645c3f8e70678fe8d845a0e2264b83f89720e8186e8872bc4b0bf1ee074738350af3744247907c9ee37884a2e3341bc8707313a908ce0cd12e7b8d31fa12e3f81ea2a0f63ac7547c214464599aa3f48f85ba2254a3a0d22948897a41423e438cf054a3e3bcb70ff25c2dd1710329c464af1110823d4f720c34c3342590b08f34c759260bf12c7b07b126908259b607a4546d8a922c1ec22c6b11e618484ef0d34340f4f52321b6839360c23344b8a91167b87d9072cc22c3ec6698617a22c5388934c3ec359260c61dc458ff17a4d8b309d0de908ce096246338d511e2640f4b71be3f422d1922a096538af0491321c4428fd1aa2a48ca3a11216619c7b10e214c10a720623229c8a87a708478890ce2046a89d0de90a260962cc618c51c236d0503793612e2a48a9161663f8598df1321ee888f61084788c8a91ec3648b1820c61ed090af12e29cf91190c322c698a70f69086f9072cc5911916e11e7a8778f90b7225110d52645786a8ee0920ee4b9033043bc9b20d0f09b1260ea23c528990991fc37c9314e1ec6d0538e60fe428c61de17e4988315e23c3bc9b14e819070af22223c21c29d0940c21cdb0a748419c932043bc8790715e21c26cdb1ee4344851514e4588788395e38426c7097e1c2818fd05737c37ca71fe5984d8448671321367b8ff4847091b0f542445439a3241c384a707b48cbd0c311612621cb711e26c26cdb08f10e1fcbf2a4f3)))))))
(br 68
(br 88
(k 7 19 0x464c30e317cab0e239cd714a1ae898528c31ae26855a0e1267d86191919a35c8f0cd1ae5388385ba324d843cd71365f81bd193ac3343585f8e330c758669f6156488a522680826c3da3e264ff0909ae1ae8b8498e71ac608759326e82a90f2262264247e85a3ec4891923a12139c32cc323e0c44289135c30c690771ce7f8499d626cc509115226c7585492615624c993d411e2ac518be46428c690c926c41c879222950d)
(br 72
(k 7 21 0x36c2487b1aa0f21c47e8558823cd090b31561e4898e50973dc209820e51e47b882a326490d20e3f4c91ee474728f309b1e43f4db1ea3146a8dd13c26c718cb0c946483845c678f63bc7390b424798d51ac3245399a11926c5991521a3d4a90868e31048b91919210d3046b19a2a52105590a21e6a8869923948e8558b916620c4d9fa7c8318690ea20a5587b03f2f46a88ca2e1e65ba220f21d413c572423342cca509b1ed01)
(br 128
(k 8 21 0x3a8cd1ea32c4b8818a74843345b12124c3b84d97a206334528d612e24c7a95215615232c4e8934844d8a71041cc4d90a0fe29c599ce22e8883c8d51ae86833427966242498ab14e09a4ba0a09a0d4868468ab1b44084c9ea19e598408ca5188d8a91466e8878b914a1f614a3d9ca2463ec8c99a23e818829be15226d1d09b1f647cfd03d9ae30c528c148426c4b9d61264083ac618a51144996611a1d63d86b2162944da1a5f88782da061be136818fe2063983c90a2067588883525c09e8190f0f28485289d136204fd0971361e51b09b33513)
(br 136
(k 8 20 0x2261ae44c4f0b91ac4244d8dd1ea518898f2278991e62dc898ab07246c8c9b614621e35cbf226328478933dc13c7d90b1ee40c6c89921e3cc83023c598ea518519061ba5f8798753dd1506518a35c204dd13245428c598931367aa4209e3d48a899099194484f31520ca8c85589b434264579ba15e2647e8f31d51d06709e32c5591b21240c798eb0d64748a8338b713a6d8f72263d8e50c30f235c758758d2294146419ea0d63d46d91f42420c498ab1e67b83e42f9ea424528af484d30499ee464294bf04f20c3d51305f9b2358498ab13a2a47904c9ae43c4b9b6152464e52f420c13d0f20e21e8a84b8ea2f48c87b0d323e0b44b8b935c34ce502707e1ec8a9e620e39c3a9360be4348c87521505)
(br 96
(k 8 20 0x4745784104223a1e90711d1f641c3a8db04c3ec4b1de44c48d0d11718a4346717a1f606a315131de41c3651f0e746c17a099170ca3fc33a46434e507509242441a0a132106518bd226414f504ca3a45c2c9ba14e1964847b8be2423ac819c61ea4342f94615e3a9921362bc4249d14e25c3ec8f9ba31409744cdd36441ca33cc246474a31b21669088f12e3f47f8a706110a5783d46311f23c9b09d16617c5786292e29d1302f9464141583d2422147e9134250f09b09b126234ab20e0c2454a321e1268f88991f29c79)
(k 9 26 0x10a12c828394cb1e42644f2ac5184d906394538bf18a3d4828164ab4246e855a3a1566b88993220a5c87c9f62a411e7b8a317e4145c8dd3643f4518d91322a45c9b6208868c543c1d45488e9b221e7c87c9fa26412c3c8a3246648d708f09228ce50d720a21e518791ee44c72a122888f9130fd2a4f30899f2146558c50af47c234899920ce28d0d0a32641cc668a34642fc6489919a1ac8d89b156188108b31f61468c90d13235c6e9b606710a474211fa2650903791e1fa4988d14a1f25184da1a18a22a1693221a2ac4c8dd0e68486b8dd2744108199637c1d4d910d28c668c51fa10a40c4ba12288798df0e336c7e84988226c1d51b2a5210b72263348c9ee164418cd22619c8782c9367c84da1a1568383597e3ec1968c93214659826d1935c3e4779133146e8528933d41368788322e1dc6b8e50db1ee6390b0da5c8394d93cc23c358b31ea3ec6b85ba3e5487c859a263dc44d2323e28cc90649963ec718718f92646b89b1660b21b43b98a10a7a86b919156434434bf3643e4dd0e316e54a42308628f50a928c1dc26ca9464324f70852cc5f8558a71366d855a2609b324bd1130f66e8799031fe4148a8fb20e3bc349130ca4246e8f53641ec7f8bd26416c658228a73bc6386d1661dc5485588321e818228d21fa738f52e41ec8f8a70d240c738bd39440c6d81950913c648e50da2cc5e88989d14e6c87f9322a50d0991b226c538bf16621e628529ba14a54a423885f882a123648c883833a1246c6c90f152518668328e728cc911b1e617e35ca31191463cc648c532c2a4518af2e46e8d60d619a3d9191527b8628629724347a8dd232365130e50f60ee5189736c12c23cf70f743c19ca304b2fc12cdb3e43cc3887b1321f217c668d732c43ca30a31323e46e9be1e628ca90a9232314fd48481))))))
(br 110
(br 72
(k 7 14 0x19627cc522a8c85f0590c51ac2fa120b232c7710926c1dc88921136348458af1e426c8390b092264428d53e41c43b9521821322c8bd21a22e888889f23cc6f86f9170f69090f0f32a4830790cb464a709f19e13e4c8c30f620423e8889b0f6918a90811327c87c90e0ba1ac438f72ac21c8889f1f2265171113ccb9)
(k 9 22 0x408ba28c9092627c558a71363aa460ba5885884f897116409ee1621624f91b14625d0f0b104b94e24c8113e8b8498b114625c4d8c21fe1168d917079116918ca1022c5130539621e4418af1561021d44191e0f25185893e8f8908329112041e4b111f424205010b138448c589b21020ee4388312626cc108144c10e24c8145c6d03f93e1624b84f90e23c8f84f8f22324d8751c425c588870f20f24f89b1a425c3145993e1362ad1b20212126ce11f21e41e45989311e28d1f0c115628c478790ab205232143e48c8790d244413c2083a8d621c348793642cc5f89b48421446c810f27081e44097625c348851c28483b89b1be3ecb112110a2e4848971c41765f8df12e40c5989b1628094a1be25c6a88306d10a4d89f0f31021e48b10924244c3c91e1be3544d96217225c6b946162204709011011622f91509711e454710e10da4da0e1ae2fc1c46b11e4347d96e548348419b2124194750771643c85186d0ea1a48c8df11e5c83b86091e25c3c8c218221c3c8d540420c5c9f20ee2cc539020a31fc408f711e11e908791063884185f9e61448c8e12c41c2539110ea3cc4448f41c9d03f8a60a34744f8f919424d111150bc1d85e9ae16e6581ccb945c23822c5ca462690106f2461cc4398a1722bc8e8cb096206438439f2196858730870e68b8a90a92067087587310e628d607b48c609172362c4558549ae404474cb07b10a22c6517c1d4518871e618a8988a8ba3dc38ca90d722240423a3227cb305497e21c7b84093e3e48f06509a45c3ec398b240c878bd0c71742c46a9191e42c46915241832d1d08221c7b8a51721a428ce71c2152364f50559b28181e4a94242043d8691c22c5151150e728d111c499))
(br 56
(br 122
(k 8 21 0xb231c528bd1032644f82c91614a188528991b4264818c5172408588994644885189f48c5895628c4889f045294294590a51445f883a3a44c27c1644548c2445897a0b24c8528e111a2146c8c91323684b89f15628c813bc2c48f8419032465588594a2e48c891067265170b113e28c48cd910644427cb90b126c304a50ab24422a4788317228c889328685183593627c5288113214a2644088b13625cbf0b10592644098a19648a420f62e44588e88b35c1ae3c8c720c9d0bf18a434478a32021ae888124bb1168b862a421d66d84390d1de244b90a340ca9)
(br 128
(k 7 17 0x991221dc6b89b09b1e426c528599322222cc912f4444538bf1363fc8787e226548548991222d8598a714a9084f89914e14e488871522cd0309142413629c8d152182528629222cc408638b32651f0a51562443c8c918a2424c89b09b28c26ca739c24448c908b31d64c89b0a3132588459921464099614a1e46b838c792447093a14626c5289f14e136598548b131485)
(br 134
(k 8 20 0x691065288d11f2042050308d13432c8f8b608147d1911f2063c86583491a6484e8a52f423c648d322a4843c8a339c1e48508d12e27c55834855274d91051b212e898412320d944c6490e10e1e5090d90f290a461021e44289b444186628690c520c2f88714e1964d87d94a5888f8ef1ae0f63249b1c6136428bd0973641368aa261b2214b32a42ac23ca50aa43c1eceb1c61be3483a8b71de43c830eb3143fcb9264166648649ce3cc294c10cb23e1f847d091a426c8f8e716c34c628b7216355030b326439c65a421665e85c8559962951905f22a5486090a1de26c548b30f24641d419063294418c544491)
(k 9 24 0x1f6384791071822c82c87940c32d090609de35c838cb2447382490920e24459a222124087d9230b13fc779090bd41cc90b304d32c738d726448c478a71666c923134598db26c48a224741368887e2221185b1b2222328205111b23488182308e23c6c8ee2225f8888e31228b84251135c2cc5388d13e2944d86b92223c2049944c1ec8884c97e16c348348bf2224384e899222328ff1227d827d1110b1341a8650d236454a0e14e2265589b1f623c5f8559461f628c9913a1461527e91135c25c4d8a338c26c55a0e146829ce0821b42cc36a4609a09a778b21de2283c9ca2060e8918b344c2646505317e194729f641c40c519026585189f0cf2a44147b0ea1fa5288109b23427c538a342c20c2ac8d1027084887f1c24549906523a4ea3e5c85884d992244848d9214444134b115210e1823b9fa1524888499215248d1d0c10ab134070770541dcfb0d31222645b8c10c44443f0329222d8518f721229c424910fd1465899622228c54a1e1113942c88114e2a4690a30b125c548991112124888f21e8185584093222c488a94143f4549ce102206488269821dc588cb081162618e71232a5211230692c4888e10c9244548e721e3ec853142a427c538b31521fc4588f364384548f22941942c93215210e5183093e11e5285289935c598549360f253a3e0f63648a84d0d21f6218a52c42943dc9911e23426c66a421d6518468920f2459961061dc538491962e43acab0a51949103506d3fc5380523638c6a84f94a10c7d90708d1162442b89f152268eb1660961dc7d8b313e3290a14626c4f8870a922c4085c91a1621e48509f3ec27c519c20f24c84d8ab2451104589132c5e8811aa2c4349111b211e7d8e127519))))
(br 98
(br 66
(k 7 17 0x23a5d9130f21f23dc899020fd2045907c8f290840879144205111a4878670a21047985910f1e47c9820b31a4918790e146c43cf91fa465090c118424c70881404164408859f24342124f8db20235c518f71942cc91a4219a3ac6b2641046b84b8ab30c44c692c444c28d2113e26c598848d615627cf71f20d25899207617c8481485932c778a722610458877a2216680853819464910b30d626c34c910d205a848f522623ca9)
(br 72
(k 8 18 0x5ca2e1de37c1e5173051719e27c4b8b718e3d8728eb0cb222848920f66b821d09202164348679521e464a0e18219c649210f60f630483a2e0a73ac67996196779ce2263848190b2460a944464a2e0672e5073dc2cc919031d64244f8919de0ee48d0709f3dc99054972484328811c67e821a3da460928e8a908345c4c8fd2427f83b9210808ee17c598b71963d8719062224d87189b41d1f1110923d4348791921828485396e2a427cf32420d64ca1e0f5124578fd0b132c4047083123e1fa818708d21cc3b9091ea608808b32647382c879132194398fd4844344349f1622bc4da228d8108298fd0642bc4907b26519)
(k 9 20 0xa30e726c26c5195e10e28c6f88f29c32c518df24c26c1ec41a2222c38c369460f64783a8933cc1d4310f20f623c3ca4210e22c410870ea809520650e311e8791f092434791e60691e41a46510e32d1708f41c7f96211b19c0be8889315e4784388f12625cc105c93e0ec4b9012421ae538931ec12e578ab1b621c4999616229c5489337c29c478db21645c23cb144c25c0847b1161161a8548ba1be12e2e90e0754443d9261c22264f87b16230c8f48c43c5783292e16424c770972c424c4b94e1263983b9528f822caf0932a4fd204818cd45c8785c9261c2838771ce172384328be0b924c8d90e2223988190f3ac34c7591b0a21ecd711b0b22263082a9021e41e4651090f21fd071a67a8839172062e4298268ee43c1947591b17c4184f9663481ae519212263d443860a128b87f1d6658898832061a47385f1112e43b8cb3dc17c3984385f16c898931962cc3cceb07b46c1468b8b336c1b6608cf2dc19441a1614691a3e1560de47c8f17e0f2328b33fc990971561be2483995e15e668d31c62161cc7d9130734342466f9c6908728eb1323ccff0ab3dc394908f731c3ac7b97220e3cc3c8a31624847b8992228483cc7b0ab15e6088b9460ee29d0709942c29d1307b1623052307b445031231233042481c8b14445b8a30eb2647c88089b14e3850743c2c44d8531661322f8a30f60993fc349061062643c8f342d1b07b10b14e6f8f321e14e8383ba360d62ccc12048d)))
(br 122
(br 50
(k 7 16 0x4b8a50f308b1028389109f22e8d8589066092248c418bf1021364f8b110935c59a2223e21c598ff28c1ec3688b0b9182488a31242cc24d23093204899170cb2c45d1190832c48f06087b1b628cb911f20c8682e85ca225f85f8b9122384770708ba6b8519664e88488f1923643649b08f4642acf90d32cc8505f9022143d8648911dc204368f92e44342f8b7236484831090f94548f0bd2426b8698f92cc99)
(k 9 21 0x1111820a41886d0d22021a4a507211a2886102d0ba0f62a87f8da4c88583087920c599230d64e83b83690623c28c692a428c4445f0420aa4c85d05d0da298ff2042cc2222fa463cc238ff2162a42e89b0a64888e841982202216419320832dc4f8e70be8889110a0ee0da418a611a1442a8911c61b642c851063586089945c2643b8408ba2443588535c2143c86d1523cc8f0cd21e17c17cbf0bf38c8684c88523d2302988f8ee2485d132214ff083077304519230771e6244992120be1dc530991ac4797220817c4593a1244c85b8c2658549c63b88508d1a6384274ff232598599e61328586b85f0a61bc7990910a2083c88b9020ee4c9051fe2cc2ccf309942c5c97e11a2fc408851722cc3c8690c22385f8759321445985c91a0931ae21c598922e44590217a2c4551ac47c4685513a13a3086d0f32a43c8348792c4830811662ec648ef07b0de5c8669e62c41ac348a610e24c4121e0d66b82f84394a28c3c89d2fd2306c923192428429521528f83c9320c25285d23c2464284294a4d86a1220bf17c8d0b91ac4d8358c20a223230891214244770851b448c790791923645c8f923c092598598c617a209170911ae3b85c86b166888518b30d66583c86123c9909111e2144d8478f25883ec77166222478f32a42643e4611621a4548c109945c8788f8c71ae3c8a508da2a3fc6d20c4d09312246426c4188f29448c8107b07b125170811228f8408d210224c6103489f3046d0b312226c478690da2e83d9520ba1bc8385f0ee1ac419090832dc8582e9e64688d86b1ae2cc918a91c216623c7097e1f21ad0b12323e244709190c24d859a2e4288d8830c11748393a22e17e2e44fa4622a8e88396620c20cb70c11667b82fa420ee2e45987f38c17c709ae0f946c708af23c384809520ee20cb126459))
(br 92
(br 76
(k 8 21 0x27c7b20e1dc4fa4640c27d050e11d63487090915c36c779031e6468598873e419a7c89f44433424c4387e28c4fa3a1ae27cab03f1c61ac418278ee27c35c871228581dc4113e23c7b84fa2631c105011f611e40c49a0e1051ed190750b23342f9c68b81ac912224543d84f0ef1f6464f70a51666d87c83544c31c4790e67821d010461ec0883d85903a608399c61041645107b18413c3d90244421c558b3244e70f912319640c5f11e20c3e45908f204ff03109a41c818930ff1a48983a8f723488a1a08711627c418f320a11e235093041b48a88b3841ad1910d44423c8e90322e1dc35902116454578a31d63d97e092104238751f20e43bc1c8b61023e5110091b44748c9ca22a3e428c608f711d0b11910242c5508b10246c2c8bb0da454e11130ee1cc7b8873f465)
(br 72
(k 8 19 0x4d8f7414559de196678eb1c62222d8fb06544c3ec26a1e12e2a4f311141c3b8838f319631c2e8f71230c32acef1aa1aa4d87b1b61ee54a061de4346a835a221dc79a160b211c868d71f67f848ccb0f93546086ba3642caf0e324635c20e32a36136878b30b33ec13632a261368685995273820232a362a479877a222226f86f8cb3f442c548a7355170ab11b1be4d88d22e2a41dd0b2320e726c8b87b41c4644d9960ee4644d8a94441f2558a93f51f)
(k 9 21 0xb63a8590f210e364510820c4144932021b224c610751261e45d0871dc3950306d39c24c21ca311123c37cab20e2063dc5586119222223d0f10d41c2acaf0c339c9b09b0c20c41951127c26c478971161c2498438f61167f826c75184a948c46c7e8869be2326a88889b1e426c6109b0ea1ed1f0a73046947c739171b628c32cc31be14e2a44f8973cc47c8c9d638c29c3da2612681851847a328585489314e44d070ab3dc2acff0b310e4142c86b11922240c5790d27c41c15513146414a708720a38c7746c2164986491127c2bc6309f46438471919222558fd06b1665181c87b11e2cc868ff2a422c3a90312e5382983b94620a3d8df07923c7f8f74552320425c4d9190ce1823682c9aa0423847b0530ee1ac41a2211744c918fb2164783a88f1841ec43c8f12e6f83b87b41c116368a90f6384f310108f0d4424c12221ae3d83d90b3848104da4645c8891509e41c798f21161e443c8f0d226cff012511226438bf0871c2464f311b1063c85fa0e1aa6d8ca1062041e49311e7e94a1021028b83d9aa0f6608671be22e4f85d86a8c122e3f4811f6738778fd32c0e5111072ac2ac3da3613e2a4598eb1074344750322246cc30779be21e8383da2232c0e51b36c10417683a022043acc11be1de8884446f8f644ce106f06a8a87791532c42433a3215227cfd06f16626d1b48c3f48d83d97613c548df0a939c46c7ea067f88791b22232c8f8fb21a1361a83f42c21c43c9f1662a4404a709b1668d9e64688083c8691167e8391b60a23f8329010ee4141943b88f2028890723e778888fd2340ca8885288d11680a160a54050d0808872267788d1e63ac33cfd0ef40c24c3786542cc11010f20f618a321d614e10e329b642c3c88f20e0ca8d8fd08b11e8981a8db28c829c208f384464b30b21dc419011849d)))
(br 128
(k 8 20 0x7511a0a222e588a92fc234770990cd28ccb0909322445f9ae1521843c8851ae26448a460e1152298c9122152358832cc41c9185d0f21b4528489520d635c8526c0ba4349b26c6390d13246c888d621a2984d87738c244298c90ee264d707739c2fd1709910a7d85589b10a2445189932c3fc588911324184091b2462c4528a90832643cc4d92217e3a8be2086a85110a1b4a706b06a4848687f90632c9d0588790a51628e8a92fc2accb0bf14a35c4fa460b120a3c8a910d1b49b08110a5984348d10a5385e8b111a4185885f86a4345993a1ae09a598a92644145387907916229c830833347d8419c62cc911641621624297e3241824e842962538770c11c2418418872942c4429360ee26c91035877424888791f24647d8e3192408518c913a2445388314a6b8439131fa484394d726465)
(k 9 20 0x1842752108513614e23c4da421864e9b206a084690a510a2344e84f9362081ec6124254837c8d08f2143a9c21b24546f86c86a4086589b1523ec718b31c24881e4353e41e64189b06f1be3cc8f03a29c23cfd1aa5887088d0e1294348911f213e648a909b11e234459622682943d89a0a51dc1d08489a1a8b32640c2598cb0991ae889210b338423c7906b204166658af2441f24c8fb24223c7708513a1e47c8a50a53641dcd71227787089909935c599c614a2224888f8d7264830cb10e2ac878fb07c8c2478759c628cb10e10f9214588709020f23a8429225387c8c90ef214588750cb2442c448a260ea44ca709138c599363284e86594a106558bf0c127c32c990811921442744298235c488b129c548588912423ec718cb0bf48c5f055029cd9154eb0a935c618b114a478324790ea3e46088f9222340f64f8912149b2cc4c8611222a48c9211623bc8885989132c858548b311a2444f89712691835917164244a70910691222944298214654848a2206a2345990f0c27c83d88d2c49b0649211622448d0670672651f0da1d4264a50d513235c7920c214214c11520f2264610852c4618588992943a91e2683e4909321923e4810d51822646d0991d4304a509088109211e609de48c324d3424484208a512113240a3217e20c4846090b1d64648f136124790b30732646ba2214a35c658484bf2744d8a72c4274558b314e20441c9312e6c86589916639c4644da22196249220e63ac7f8a709f35c4883f96626c851950d)))))))))))
(br 122
(br 88
(br 76
(k 7 18 0x2124488320a4744aa3633c27c578ca0971cd190c10cb1bc708fd0721749191e14246c479b222e23c839051c23f45707713e0e64789311232ce30830bd4644b8d91f27f8629011361744186192a35c20cdd1965587183292e05a10cab22a3dc838570ab2363990f4841ee4193a11e10a5586509e33c43cff13a8884d88899639c36d21095394668d91c62ad0d)
(br 66
(k 8 18 0xf31c21acd11111f420c892462ac2ac4b89f1526287086b1122a51705488b3151d11d0ca2243e9de1522ac929f21a2444458d71561162acc503130c8f0af13e2ec25cd1156828528f7156156478d921622c8084788b1b63cc868832a4cb08199237c7c90d1d635c22ca90af36c7091908f3642ac86a120e68084188f0de22c758971192bc4f90346c9507921a0fe4484b9f220c334869b2186848d707936ca10d90af09746c818731167c8fd1232ac15e2ac631168489f0ab13e3f4799522042543988b1422ac4fa4205d1924788b20a2044b8d7156295190a1404e3)
(br 126
(k 7 16 0x8b122424908458a14943f86494a17632c5b92a1922944a91e12a23caf08f1121248487f8e62743bceb26c3248483c8d24f86384d87121c3b92108c8ce3f87d0892324783c93e888578f31862ec5087f09d26c4fa020791cc1e523186374719030c74647f82f87d1a4ab0790fa7083f89f10e23ca9)
(br 96
(k 8 24 0x7985611e399d622c9115e35c7580709319630c6b9191cc45cab14a2744fa360560c841ceb13c35c57a1236422e45a1e20e7b84891920e3e4348711b227484838a1e4b824c8ca3626c8789d1d63083e4e70cf4046e9192123244642ac8338446cd91ae8a831d1503e494408651363fc4e8ab1c646c454970910f41fc734840ca1dc910fa3fc4088688f13e3fc9513a20e0fa478f726c1f64a89b18a49a0607d12a21d190d20ce1f448a4240423cf908f136449be0561fc3e48c9be13c2dc8c87f1cc244c509f18a3090b04f1ca87863a121561f44189345511)
(br 136
(k 7 19 0x3f87703503435c490b720c4a83546c6b8a902e2552108aa421581584926c3ec6ba4a09121c4988b24a1dc4d8ce0be1fc7f8b70ef31c678a60fe1cc8a8cd28432c3f8ba03a1e4438672ac26c3b84d9560e64383346722c548e216e0e2848f327c4243985310d3ac6290f0ba1c44847590f19c2444998e11627ca941c3945588aa363ac8c89f0672a48f017c8919c3f8e513a1363c8691521362a48a95627cdf)
(k 9 27 0x385190d23641f51d1f22245487f8af0ba154124671be0ab19cc51151ee8586284221a5483e9c28383144186b124828a113627c909152063848c9e60ca0924a89111a1f44487ca1e1f26f8a90f201a2543c9b21ca1082340d15618c4386f1262951905096e144474f30b74643c8ab13e2e8068b721e1bc248d73241f48689316e2948985f12a838cb23c232474758ce13e3c88e91e1e6458479010a67b823c8b41c37d031192742742499613e4048e8f320e2e845a2a21a234658cd13a26d090890fa20c628a120e9086a00f8c723c7b89723e0ee77841a1e11e5789f13a068ff202374338338771062248386a0f92548b847a3a224df08f05320c2e8db1be2ec3e47304b2dc55890a0e1082f48f23a43412a2248f2bc8090920e36c31c4789708d2bc671ae11723cab08f37c2e8920e7174248db1fe2ac24c8703547419d1732d1b08f08181a358af26c448d11fe3744e8a201a4a83740d1f40342100b81a7d85b8fb09311636c688351446ea360a21f23648787d19e2448f1363fc2b025c0d236288590562e846c7f8729083e89086b254108dd0970d6158d106a1164489b3cc1022544e96e31c9f0b70e714a638ef19e123254f71fe2983348f18e2ec6d8fb1241f46708a8910de2343f8951025b88f35c2542546b0fa374248d70ce26c2ea0e07d0ee358a91120fa9089b1ae19e25c6ea32404df0d70d72444d89311623c4699613e454818f318626c19c7f12e1ee4188f285250b711a1f425cdf07d1e64f8ab12520c4388b06ba4a37c9b0f31be4485589f2a427cc521a12a2745288915622c45c9712520c2bd0546c0d68c8e51a212e6c868a2a0f2364729c21b25491e21e2dc849211de314254c92163843249b0794043346f91215614c4595283822ca911e4347b86106ca1a5d8cd21e40c8a89d32c71))))))
(br 70
(br 72
(k 8 18 0xe47186b19e0f74940a4930d644489966072086408ab1ee38ccb031cb324c1accf0eb3dc388c20c21261c69191121a599760221262bce713236c414cf0930e4b90bd14a3845c9663247092647c7c84b89338c2e46b8cf1a22f5050b3184888678d61fa5d835a1a2688e9111f238c38c5f08b1c642c498d61ce2dd2307735c4645791d111264b3274242658ad11d15e598ab1323348c8a9172424474778eb1092f4528b333c2cc359923842a4649ae8a824c4b89919a888eb19e4645b8d70b74246d82645f2261c4779073842ccc90e113a2b42cc9090f22a3bc8493213a888eb48c214d13141dc4143ba460ee314688fa09d464848d11c424c458ab2b501)
(br 112
(k 8 19 0x218fd0a92b4338a30b337c48c9908195a0687121e1244f06134c2544789737c3e46707145c3fc698e32224ca3e23cdf20e15e22cad0790d42988794615e2e86790711e15e8f8e215e1dc2f9a615e394991642067c8d10c612e8b85691637c45cb304ba3618a6f8d71a63f4db1523d88f8f912e2cc165071071026992314a9094a2644a8bd0f740c838a322627c5984ca421fa45c4c9211462c8909520b277a2a12e1ee568409462a428cbb03ca064784b8af0ce43c5486ba063d8de23e1ec518710de41c778d70f934444c5f1664e82ec40c7b3f43f51111e0d61241a88f0ba3bd1b07fa3634c558a90c23388991b0f23247131c2cc2cca310129487851a2a2a44a84595a24a4c856856a2e21c6b95e0a31ac9d3cc1c41d8d708e242298c70ab0c24048a8d118e4646b90617c3fc8f08f23617c5682f9ee34d030973bc85)
(br 66
(k 7 17 0x1a209f23c598ef0e25d83dc699064c8184d10e2204c92120ef1f221864872134909230c2264818648b9454cf03897e1ae418ad4041642cc99099104044690c21c4404810a3202689151acc90e21446f8c70b21466887ca1a4649087ca024742bc5589f2045c8358b31de17c99314484808790c22025c8648e2156192459021664c9c60a61641d84709a2642f84c8d615a7c8a50610e22a4830830e28285297223c23c7c90b344d9)
(br 104
(k 8 21 0x5f1ed1703a3388f14622c5ba221745b88f19625c5199a34c6c87c9be1162a51d1173dc28c8ba0614a1965584494644c6fa1e069294710bf1ae2dc2dc9f0e537c3cc2d1ee08613e23c829a61c84e92e11623cff02e8ce23c3898e103474598de10335c474df1d63644e8711ed1b11d3f427c3889d1f22dc5590114615225c51a262551f0888ba1e625c888cb23a3d88882f8f643cdf10f2dc1743d89746c25c2244999a4782dc9f1c4274fd48c27c6789d1660ba558a54841ac5d8698790be8f83c8c713a6b8829ee0d647d110cb0f628cb30c71567784f9fa10b2ac599520e62a46f8790e51844b8c923d25)
(k 9 24 0xfa2b40b21f44191312a908692dc919092161446d836c9d4143bcab11f33c474f31c4484a50858e241c568df0f91e42752120a144484a50c4d91251047e83e5210e21bc6383888f1b638d091e619a7e838852a42928ff224484218f92321ec9283d8f22f4638f31841848486c8cd21e38d211ce3fc464bd1e64744642c86f1e6474848e20c21ec6c91f0de3cd0504b8871669086124a7c9321762427189323a15a32c890f70e31124a88292629451051364859191e60841763e87c925484728d7184a91092321b4528590310f636c109250f92b41642b46f2121ec990fd0ce4948f8220974147110d295210f91e60e26c882a12289720e24244589504227c5e8b30872a41c48698e0e272838a2e0ff11e3ac71464779231253e41848c8a520e3e431109104c90f320a4744152108d8f641c798ad3e43e4ef0eb4643e4668a536c728d710522a28c424a50a33cc294f936424c5986f1152bc3b8ab19a1665191220a3647988915624c838f92a438cbd0890d6112598859ae4546284a8b318a31c9192515a498569ee38c1467990b22e474d90ad3e43650932436443c419f21f2484a917a6f9020cd2e48a88f8cd3e410c7c8f311235c10ca90e425c2191526447c6b8f308317e5497a22a2f4598cb19a3bc758d70ff36cc911323645430871077976648908b9224274bd0932a4c71150f7324668c508935c2f4db4242e46485d9ce3144e8991153ac6b8f68883b83b902294728bd0f2264548c91f222e48c8e8771566583b9251323e4ef04c8d67183892317c294558a91f43f43d8a30451c46484e8ab2648309910e2ac668931464488f8712123cc7e87b0e31564c92a1021b2388c912313a4c98a1fa2f454899112254648cd11f1126b8e5444102618991b22fc2b8c51561ca3e4ff0811c66495a09747c47cc30ba4146484b8d623e2c89f18a2424c8a52e501)))))
(br 82
(br 80
(k 7 14 0x908570430ae5d85da0213e818219031068b84649b0e6344611f221e21e5d863a363ec759030493dc8a8f91ac454678791722647b88f1fcd71a637c728eb10d43c8190b1ee21a8a85d89b0ae42cfd0f9474890d10c33dc2786b06121c898db23248427c8c88b13682830a3a3e4d90b909b404608f9212464e3)
(br 107
(k 8 19 0xd120c2f8418e2648419020e2708274831162045908313a454791211c2358908eb2161a428cd11923e84f8832a44884e8a310e22c3c864936204548914041a44f89d13621c4087b1222bc384548f25f88a87f9ee42c8f0519921067b89d1762445b99613a4044d9320df404659111461527b91f12226447c808e3324859121162a4408ef1a21e64146908345c4388284e8dd48c8b86d15c7084188f27c3dc2f91520a38c5189f1028e82ac328811f64189b42cd903390a1bc4787f1061c24e83c9162240f64e93206922c3d9221de22cd90832a519)
(br 113
(k 7 18 0x6da3a5b87f9465591719e738df07d414378408fe23a2ac739090de7b8808832bc3dcc709b09b1f48591709b414e10592fc26d1328c3c8bf0623dc8b8411321466d8419560e28283f83c932214448c210626c4e9c210622c4495e8f8858bf23e4888e87b11628c499e61260ee24c89093081224833ec26c5f8b90a31b28f9091024049f)
(br 124
(k 7 17 0x2c89d1922fc2744b1151fc7084989d226879051063cc24c4e9223946e82648909a454758ef0d64645486113638426c2647315e28c3d8832751f0831923847586e9b624a1fcf31ca0bf28c4c8dd27424c448c2858908810c23041e67d887344358658af20c7084e8dd26cd9121226136688af0d63bc4184e97e2e501)
(k 9 24 0xf7224224bb19e0e4708930f70932fc4d88e91e32440ca32268a823a2ca2a1b46b0890de1ec4385d0ab1261de43a2a2684d88723e136358af0d11ec678f71064e8728ef1ba26c548518f71de689b217e2ac3787b15e112418dd204679063242b86f0cf24c4789b0f611e2646789b0fe2a4c310e2ac8186589b1a233c7d8eb2062ac64a2e0f615c6c8cf38423c7d8870d328c8f851956858184809be1526c8e11368285c88313e1b24784f9a213e23cbf11d1064849d09311e659e61c24442ec7b202132558a907746427c549467fa1e36c26c2244184e9362f4869be4244348f8ef3f41ee8e9212126e84489b1fa374851151be4788b91d20a4046f97e0a636c7d91724640c404930932a41928a8f734c45d0941c20c688e10d61c424c428fa0fa8288291e8d8678d913a2ec4488190e1fc4988f3cc5f07791e344419050e726c23c434831363248fa1608342d1b06e9724344649b44420c39c6d9368b87b8d90ef33c5d8738d61ce698a932c8b034ccf04d1fc40461119274889092fc3843f86123c23cd909909a1843889d32c1323b88f2441ba84911122404890c72120d66c8e11821123649d10d13240cbb26c22228c899052368588aa121fc0d43e88f3644f8868d24041cc3f89b1128f8388e1184d12dc0f63e81e4cb22430464889202358e109d2fc0f65f8d906b28c3648947c1f4449061de22c3dc6b0da20a28c5f8f71c25e93617e1f49f10313a0743688fa420441a83d8a31644848b11f31c47c9f1525c84f88b1061fc4e89b1b2224088f73443643085d112454474f70f71ac40c6893e478558830f61dc518910fe23c8189d08f13a5c89f3ed25)))))
(br 76
(br 84
(k 8 21 0x2ec5f2224748b84d1111c224915061494668f91e61ce2048b8ef0ad3846e9c61461f25d8ab1c64546d8fe1211667390d22a3bc7991708f444930d71b63946e85d9223bc70a160bf41c2fce71f22224792113e35c7b8df1de2321ed1f156628388811220e2889031ee384ff0671021a66e91b0671a6908e51ee15a709b20de27c518d3126254648dd0974643f8874043fc888ad2022025e85e92215a708478f91d68e8185113350507905a17c384f71ca4248985510e24422e38a0240d0f)
(br 128
(k 8 30 0x36a2a124368b31ae044838bd1ba07c1d92a12a1682bd1b12e40c650168fd254368bd1964084a882172278918ba1b2438f913a16e184838bb13e20e728579ce2545988522e13e2ccdf0a10dd2cc970b31d643c658af0cf19646cdf40d130418c2214818970823e44e8cb09e12e35a4a10316646c5e90e1962a9190a118a7089b15e1c230c7f9725184f8dd17a2cc818ef0bd0da4082049f0fe3ac5d0b33f44e8368fd1663bc4e9727b83b87f1361c43d83fa460fe3587b9262244a82e90a24a3c83ca3a7182ccbb13a1f26587c8bd0bd1944ea3613a3d82e84517a0c68e90213e13a7c91d07b30c474812e52112110613c484791461469195612a1de8e82e8f91348888e8ee3fc1751706127c27c578ff2cc18426c7f07b1065d97a0aa2bc5c93a8285589316e0f24d8af2421ec2ac4d8af4542ac5789b3ac1ec972b41dc4b8af13623a24c439661a67083889b2f45585c8f917a2cc3b8ef33c91)
(br 123
(k 8 24 0x7f9191fa41c5688117643c1886c8b31de41c4092530c2085109b2440f63099e1225b87e9ce0770f64897a12221a1a8570420444086d112454188410a2364c90c90ae2ec28925246274498db1123145b8648b72450906b0e31ec4d8e221250882891a163bc8191f21a1251fa274c345c4348493e2326784d9fe22e7385e90d13e8d845d19212649820c218c3f51718a27c3b84d8da23e8184195a15a4e8499de708708eb13e1a67390d0ef32433cb30e732c25c2ccfd2b427420d250ad24c4789b1122cce50e713e6684191b1221b43c8850ee1c44d88909b1fcdb12512510c4188521226c598ef35d1100a92a1144f90f09f1b420c6c8c50b41fc5d0930de224418970f67283685d41419c1a4bb06725c9d02f8f61e43f97a15e24c4b8b32b521)
(br 131
(k 8 22 0x518f923a4085120a15e8587b1d60b22249b1761026d82c87b1843f47105f1ba254898ef28413c28d150fe39443c610e61ae4b8899051ae5d88e91f13a75a220a33047c86fa0a4243051307f36c5d8a146c2e47c871079444cd123182274648f924434c178c509f364678d709f13a2050f09518a3e41d06f8be7282f85b2e428c2d96e18a1c4970439022e4399153352112118a1ec8a862a221de3587c92133c4d90b1260ee164509467081e4c51fa26c8a90b0d646c3f85c95e2243ac4d8d33047090904112e384d90b912a26c2688941485115112314ab)
(br 139
(k 8 16 0x1863f883136172858ab1960ce0ac3c90a878730e30e62140b2308851fc1cc9d0733651b0b610f33c4e87b1c61c64143da320b27c8718878f63f86c96610f254ab2ec1e46e90f1824244e87d8b61cd150dd3943984fa2a4245d93a1b62cc3b89a4345683845d06da464849d09a3751b0738db4250510b2321ba3f9152f410ccd08f13a2ec738e31ca8792e0b61c28c91d19619616cc11760d624c599221c23888a9421823f49b0bb1c62042184b90f2323387306f20a8d91548426c909152acdf0771253941749f06b0c48a8c911f0ec3944f88a3e427c358f90f6226498cb2040ee4f8d71923cc9508ca4a274bd08c902244b304f92e1043c8c148503)
(br 107
(k 7 21 0x2544e91d0da6c91940c5e98236c5d86c86d232254374db13e2f4408c2144394648e21b6204729222321fe254d917a36ca10e51061028189f09f3749285912a7082051f13a39430489424474849de102284b303f8bb0ca6d83097a17a8289513e18a1fc5d9de2cd1111b0ae12e28c4d9c62464f86c91d212444650e61b233cb306305f1cc18c652242242c93a1968c82f8cf10277a420810ae7789f1663fcab)
(br 135
(k 8 22 0x691365b8cd1033742dcdf1c609b40c2388f0be6c8888a13bc2dce10448ef2548c89f10a338518930fe23cf906716e2224089d48419c5b88f05c274779220ce27c434498ef13e5b8eb1360ce3d8e30dc46c5c88121613c18d0321a16e5e88d9de27c8704796e33c4e90306713c449ca17a40c7089d25c18c40867847254438e512e1364f95e11e0dc9085f1de27c339560eb334718971c217c4d8871dc28c729210c338c7f8810e524c4a87797633c33c224c921218427a1a0ee2ec184cf1fe7c830d1f0f610e5d8eb1964e80dc439de858509091822244e8c92f4e7)
(br 127
(k 7 16 0x8522a5b87292e11c3387790e42cdb1022f4888819f21567789198a39421cb333c2dc4449510623c23c971fc1143689509536c4084a9f223a7287c8a3434d906696e2bc518e510e44817cb727421c3f8570ce3944e9fa1fa1128d83f8509a64346f98a16642c9d0e138ce7)
(k 9 21 0x7083f8818ee28ccf0cf42c42c3395e0470ee678559d642c828f30dc1dc3393e1232fc44ccf2164b82fc9715c2f46d88f13e2bc6e86d92e438ad0e21dc449131964e88889d33c15a32c6793a2486789d15c244678ca19e7d8730c104940c8f09715e2ec668e51b628c75a1a13633cab2dc19c81923036505232718810f32068691313a3842b4ab2dc2747088f1724388185690d11e7c8c310e2b84f8c31f223c5e92e16e3b9be033a46244439be25c37c9f0df36c8591115e2ac648fd46c434648e111d4847c84e89714624675a2241427c28c698fd38d1b0b313a27d090c51122f4848a319e8985c89f16615e4a8bd14209f36c4aa1217a608e10b33950b07189546c254254f92221fc17cbd48c27c4ea3a21242cb31565d9ce09f15a438af05690e85857992206698484454eb146324b748c13a324b71dc37443a3612a4845709086f2222ac4196e15d050b722642c3b88690e2128d8ce2423f484839a362ac278a311b2ec24caf39c27c558af1464285d8871562bc913bc1a6338df09b11c5189f11e0ae6788282e0ce6e833a4621a0e6448810631fc2249d11e5b8848170ce36c1bcb71c2578698274b748c475051dc1462bc4d96e0fe3b9920fe2fc40c46c7f2dc1dcb30bf26c2e48f0b72bd1908f1362cc3b9220bb13a5f88d89d37c4f82495e23236c6c88f33c2b45c9de10220c889821e63ac6f8ef166628248b73242748d89137419c8d8af33423c4e9c243844c44ca3394668629f24142244ea121468d88d92a21246c9f0d317628cef0a312546c489b61d63343984e94637c5da1a12a2444486690e90823c88a363f4908fe73844cbb18619e858b30a31666f87290d38c394eb05d1223850325d1f)))))))))
(br 64
(br 130
(k 8 21 0xf41685ca1a1b42e81b93a2b4668fb154508711062b4878cd0551c28c84a8591063484b89512620c2d44c08c27cd30722085987724425c4e89113e28c6391d06e3e8499121424744889f0ba2743088910d1092845989f44c304970971f4668be0f61c24f8cf1262ac6d83d8460f6798558a315a32c4f0930e44b0b708b2744b8679660c91b6434e32023bc679461253042783e9464f843c488d645cab0808cf28c5991214627c3c91d192429ae03213c2245099a4242544e89340c34d1b03909e308569521466f88d89d1166385590a24a2cc559221264b9d616e1164e8950fe0f64b8ab05d10a4f85588b244449fe1562746088592e3cc1a86f94241c0d43e9460ce20e519521a642c3f8ba15617c710a9444bd)
(br 142
(k 8 18 0x628429151ac568af15618a548e30c51522ac9106b0bc2464f91b1522b4610832543643651b21a38ca30a12022bc0f48b15a244314ab08b146548428a93dc1f248a2a15e4a88b9b23f88187f21e15a5789f1460c14345596e0f6638569de21a8382482492240c8a86346c28cd924ca11a2164908c71224047f8518ad3e410679a220ba28c7908b10628d1f07f9820f4d91152cc3ac368c70c23fc59a3217e41c7191f1ae2cc7ea4a1f228c5991919646c1fc5189f4950327421e4e8ad1521b6418b315e1de4a84548b2ac31c930f30b2518498a332489)
(br 94
(k 8 18 0x21c22c419422ac4b880946106404930a31842543b8fe3c9092323cc508838a128c10e8c8d72dc254c10ab166255230951c50b10b09d28c4b87f0841ac1acab12a25c22c518872743f9ce0df0ce1c51f19641c88850a161228d84e90107928448a4a0aa21c8c9462b84a89d12e0d65186099e16648825ccf34417c7f1a42746887f1ee22e20d150cf424375210f324c4642acd124445c6105715688892851a4660851a023d819ca124a2cc4a9231563bc499121222cc558919260ee4a8893240fe219110ee3ec38ca309718422c5591224ca9)
(br 112
(k 8 18 0xa13f43e8f309f3041b67e8f60fa5183d84902a12a609012741ac6d01513a254ad0fd48c1f44989d2421061ec7c8bf2dc4a84e98214c48c3e94613a2544595a1685683e45f274910491fa3043d92315a484dd0a10a12b41ad1b1fa21c9186092a12a4888a12a2ac5089718a1fc308ad0a12741eca31743f425d2313e2545082e87a1463e84b88b47c1f4579220f6548418da11625c4889f374174ad49417c2bc558a912a918ad05d2848509d02a0d62292509d45c4a8519a21fa1ac4e92539425c4f8ab10628d2102f17471)
(br 124
(k 7 23 0x22a7d8c319e3cc6d93a2ac6683b87a154328418fa1e621ca30458a3334a90891b40be498a913a28c5b91f43422c1f43b8831864e85190e1165585a15e2b45485182a8382f90a15e1565685694607a448ff0892a448c6d11449434c9312240c548853741143b88306f2bc950a30db21c3f88304521a6194223e1064e84e9f621c3e8439462cc484c51ba2845d)
(k 9 22 0x7983508086b17e2547b33c6b846c808f66188b8d32161867984e8cf0d433c17d2532c1dc2119c24c334c31fe39c32c9512433c7e8ba21c2544b8c321417c7f8cf2ac22630d0111634c7f86994221c558739525684b8df24a35c798ad36c21c2e84528c1468593e1a28b9152a43088b8fe1a21ec9309342425ccf0d12747f86d8a11862dc34ccf1fe0a92625c8d90d1fe3cc5b87f8f61a40a8ab2442447fa1612233c50a3205f0aa3c8b71de1868c8390793fc464910350fa1ec1e86d13a3744901513e548f310a8086f8cf1e636c3f42a89510a668ef21a3743682f925116569192165c856836946494598ff10d3442a4ab10d25c1fc8c8ef2541fca10d12024e83449d12a1fc559ba1682b49314622c4a88692e27c27cab1fe1860b519304404858ef0a13149088b875a1a5985b8ef45425c518ee1ee4845493e13e33c4987295a1fcdb1141662b8430fd12e37c9d09512e27c610909221ec9307917235c7e8fe166284559191262324e8ad3145d0db1be394688d71162cc6188a9ba47c0b4288dd08a698439e605a328ab1fe44a220be1667382fa1e40c6b9192162160f23047b95a3b8859de46c2b4548a33cc1c40a90f1de2b48ca2e0cf1568586d01d0da305170a3152254f310915222c5195a2288d8f310a3f4608ad3fc254558ad1ca0547e8a91468f8608859462b44a84490b1fe5585195216620c970b42dc228fd15a0cc404cd22e918578a312e2544f87e95a4643f471152928568569262a433ca310e3fd0711715612e4f8a312215e28d03083146308ef174c9))))))
(br 112
(k 9 22 0x8f2160da4b84789321e26c4f8fa15a1c5030518fa8d8568c215a22a4d8971168f84849b13e22c4992344c47c56a2e0931f45189f1163489091b13e3284185191e2ac4589f1e41fc1fc8b0c219420c930ad25c3e95215e2023e4ad0ef04d22cab06f45c8985590e24a2b447a462461de7b86da261fc31c9198a2422ac4952336430c64a164d86991521e40ca307f1765490a0be0be558b31160be7990b04986b13655a1e2fc2ac859de20e8d8f91c611e3ec59a3207d1fc7f8e311e31c5985999e89827c26a0645c27c6108c9c62b88090b1ac404598df22a1ad1b47c34c3c8611b231c4b8558970b7454429ee37c27c598429b67d8478859167285c8793f43cd210b306b25c82a361262aca94941ac308e24a89087195e42c3f8bb0c223e4a8cf0af2cc88836d151664b8439192b43bcc50ad41c16618c3787b26d1309b0872cc930ad0bd2fc3e9520c61f41ed1f1ae19e3785990e0f61bd254049103907f1a47c91711730c1b25b8dd0fa2b47e88c9051a4838ae12c15c318a222e1765e8ba12e1b48a8dd0793e45988c880a4a2cc7197a0861fd131bc2dc688bd1663d88b8391151fc6d93e0ff43c7b9151861741b419d251be3783c93e6781fc3da260de23d1920e13e598ef0bd13e3dcfb02ea3280a065083941c2489b1421ac598470421dc18243c8091d24c2d1ae1267783d82d0928984a87b10e2451f02485f2e4308a104922c488711741fc3b86d12a0fe5087d11f1c4d909305d21c35c6b12a0fa3688a8fe1c43744d8e60ce8f87b0631264888e87b13e828d20d209a404b30722543897a0d61ec5091f0fe2444a8ad07b1dc3e9f20954743f87d0e217a3d87795a0d71fc3e85a23e1ed054644844451907b47c3cc9f1e49d)
(br 52
(br 130
(k 7 16 0x8595621e339124987d0fe1124188508d9c65183c909254254d90a31362ac6691615628c7787f10a9188d92312a4f84482f9b21e46d89117a0f622cf90f924c2543f8711125c87f93e4e84d8a30f60a32f48b0fe27ca105c93e17c388ad0fa2844a84588324c2ac499221fca9)
(br 142
(k 7 16 0x21436a462442448b0912cc3883c871236518428fa17c7f8df1de4d8cf24a2cc519120ab3447c8c92542ac44ca32b41566c84d8f22545c93e1161165d8f70c21fc438950b31564895210e22c518b30e31ec4488b9112323448696e21e3dc5199e0c14549f28433c798e718227c17cb70c12f42cc910bd3e49d0b912a1f48b8ad0c115a4884890e1225b84a8ad3244484489534493)
(k 9 22 0x216918309523fc33cd10d127c0b47d0612b43448904710f45c6890b1fe17c304ef056a2e33c738f321643c8d88a05a254568cd15205468a4a09f12e22a466484f89707126c494c111222c558a31528f82893a21621622445284212568dd13a2dc798ff216488428499a23045687107b9a21c49510923222c518931823c89d0ab244908a11742d1462a4ad24c459190a90540aa419251ba1ba7294205a2a46d04d85a1e48508485a0549d2160fa214368153240b4950151423882f84990e4948c90b1de3cc5b8c915641c91061942236518870a127c2cc9315a1924a83d8c91261cc569222284f89d1222cc3e8ad0dd254484a11742743c88686d18a4188b05d24c1de4649d21c1747119212e1fc6790a0c91e44592a11536c7795a0c545ca92e42dc20c3e87927c284871562a41f45492e1524983f45d254d10a110e26c518951262ac894442b41f45488e12e878ff02e21a7791f12205a4e8568569221f4338970ad21447c9d1822f8378db284054168ad1421f485a0e10e4346d09310a4441ecad146668458508951ec4e89117642c6784ea3e142438932fc244448a906d28421c448a32b44343690a2281a8ad0921148890b0ef2148c9ba13a1462747d0aa2a45089b2164640a86d15a92817c9d19a14640c4a8912b42b4a11ba2e9f21821e641c8d9120ce22c7b8fd2543447108912a28d091211f24e91908b13a344790448832dc20c8a87f3cc3ccf910941c36c4194607f39c678d722e41c7b09d13e224df07f1367e84589d1ee3894211625c4d889146648288bf1ba17e1b68f8dd15c858249d645c36cf72443fc508f90fd45c858f72a4bd)))
(br 46
(k 9 19 0x2e5011823444f86c9161721248716e4e84e8e215a26c4949d10130c4f891956246608f2246126688fa2322e46c8ab1464286891906118213e809212e43892a0d122c4e8859664888b89d242254a109193e0951ecc30c20f63883d89f1e44884e83c93e2b44b8c133c1ec9089f1e63bc6d9420da3443e8711212445090e0f2244ab0b912209d12490996122599070911e4779268883c8818888f2508508b246418e3ca121428d838c2b9421846d1192121e4650e32323882063bc3099e5087d0fe24c7b9820fa345010410b20b284850a020f61dc490a11842888c8e21e49d05912309260851111424108610e24a83c8a11e63fc42d1904910e1e44b907444275091091e62b8738791ec912f409312a164d11f41bc4f97212a3884988f22e26c790712b43446d0bd1662dc849220fb24c2547b18627c2ccbd27420c3d87115a0be2dc95122608689190f22025c88097638c28cd912242826cbd1b218c599171171bc3d83d8570da8185e93e2546886087b166909428288d88d90b13e2884a88d839a2e3cc7d90a2c83e89b184216428a31f63284f9132163688b8158fa3bd2311b12a3888f84d8db10a45d231e425c558a311e0b23e8952b438c838d71f62e4308ef2442444a84b95620c51a060911f4244ef21e45c8983f89147c25c488c212232848a0612a2447111d1b447c4f8911e4e53243045682f8490a21ec7d93a12a2084e8ca12a12e2c8fa0c12744a83e895164d909d1264945e8b30fa47c7907d12a12a4d88f0da308338630971f4458438ca1e423c6f2441ec3047f0ee1bc3689110121cb90b307d30c4d88f0f217a4187f9ce0f63fc678831bc6d83090e5084a89b1461e426c913242dc4384395e47c2cc7b07fa4640ca3214f9)
(br 40
(k 9 19 0x47c5090118227c26c2749f112848488f212a1e45099e16e3044f88930c2745090e11d2442487121e1123c9560fa0f24a8ad0638ee4886f91223c2b4ef24c24c2ccc321e35c398f310723e23cab1225481f41e4953444249b0252843084587f0f219c9d0e20de424498ff0e254884a020ab126778558ee35c478e320e44c22c4d8ab0e223d1f2241ac1f4509014244e8390c26084d84593a12624495089284388791522497a10e23c4d8a906524c3bc950671de1ac32922126858439fe09224ce709310e7982cc7711e9288993e5c8d907d17a739224742449307d27c8a89112e928c10424a83e8c11b42cc2443c91e5484a89307922cad0ab0f712a5487d13e3046508f0ce3f46890f2242b44489118425c4a87791e22c448e21b2474898db1031c4488c1103424228610ef3448504293e13e5488709f24c478599162242a44995a12277a2207f22a4a88b11211656897404c907b1b22a47d8379921863183da021a22a47391113a47d1306f0f6868458b333c2b46587717e3bc1248f04937c4351124c1ec8991f0de13624c4287119e7984da0e6d82846f202324499232f41bc4e8a11de17a24c9b0950de2846487b17a318679031c424c479529284d8ad0fa4443889d0c2284284d107240424c4b90d32421a318930ee6c96e10a1924a8a11720f240c9b0a131440488a461be5493e8283d88710523c4983d8f21364588092e20e3bc4988712315a5b8fb24423c48877956428438ad12e1ec5b8779268984989b21a3bc859212544443d90727433443d130ab21c8295222246c4446307b41c2a43f07b1246f85b87b2b41ecab0bd0de2ac8f0ab2151f1130de2dc3584286d0fa8289d0e51ec26d210af05a568829b62ac2ac498ef1528e85489520a26c1244e9221e4bd494f9)
(br 34
(k 9 20 0x790932244f835cad23e558448c609718c5589f2142241b4ad45c850e24643d9231963cc424ad18246c950850da4744a9521072ac8b8f32442544841c922182808650830c12542c9921072ac8907b122224610891b41e4488891c435c388cb11223ca92f42141dc9515a0c624c890da0f63889f0972a4d911f13e2544489120e4342585c8ae122485190dd2acfb07913e0fe254c915a2424888511212a214448ae12e24c2b8851128c84649510a2b4448c612a214488892dd110889223446090e22223c5188313611e46cd716611e5f8479f6146718479de36c1228c889236424b708f9ce31c6b8ff1de43c4f9e61524250728448c5c83c892104124519121112544486d15432420901049254591212222e43d95a1122546105591e19c568971161fc378952a41e4618b70aa10618c611b6224a11210ad0e46491115648841c7b0c92ac808448970de8c844a260f622c4d8891523651f1c41c42447b0f228441c950c21b437c890952dc2243c89518c8898219240c868618648c68c8e71b633c48c6d8cf1868f86788f27c254ab215050831111de4888b9121362251f08f3fc2450f0c12464849507f0891bc318670d6568498448c61ec610a30f223c8989312e3685e86d90e1eca908f0478de618a30871ec1bccf15a36ca108708090e8f8a90db34c37c43a322ac2acef214f9)
(br 100
(k 9 23 0xf21de40c8592a12e38ca90ef0499de8b91b2240c61bc559de42c8d8d121438c9287b10e388778a910a308448952f424c26c5689515225cef13e1ec3b88748c1123184a91915a434308ae16e5186790e10e54887889152498478f612a4f9f622e42c9191b21e488568569261263c8568fa236428498b3254488778549269185789b1465b87f86f1661f52507790e22a4989b12a216489560b707e4a8a927c46c428a90612447b41c0541342a4611ec6284b0c527c1ed0d0478c63bc8390d0240c62f83d91e3cc828721861688d90d1030e41ec5689f184488b70fc48d1707d12a13e3c8911125e87c8ad1de33c7b8448bb1ee868bd1ca24423c599524384a8a915a2242248f1223781f8488de3ec2147c8ff0bd1523e89518d2506d0c22063c82581506642c378632241843908231448c448e34041b4a910724423c448b3136254bd0438c27785987e8fa68926898c61ec4a917112184778911821c426d0109f0cc18c2e4418f612e8084a8911822b42709f0cc7782a0c2048618c1152244828a30e41683184d87f1ec388609de3f41c8a91465e84b89f136194124950da10a3888912228c5696e0f618c3f88918a45c809560c60b2428611461564885592a1b42b4478f320e244428f2156388559110d6152828f71b628cc3091083042928851ec570f709f09f2f44588939c818af18e1dc18c970122062544b8c10841ca3d8f921a1388087b30c1684b88514622c488890e25b84f8970cc25517072898304248711f4448b912221425d010832025490e10a0e244841202244244a91bd1f)
(k 9 22 0x23c2744785685a9290107b41c8691906347c0c6619193cc28cdb0630f62a45088f1228e811e4496e136274c312c2dc168c309147c8c8ae0be112568db21c48c3785f8af36c28c4e8912dc8fa0a0872845785f93a6782c83092a1b43c87191215a4792609f10d2741e4953bc0fa2acef12623c908b32241de4a89d35c40488952089274608a90a91f42ac2ac8912e2a436a4609f3042ac892542745489f1e4fb0478b73ec6b84b2020b7494ef21a0724f8870dd1eca106f1261262dcfb0fb43c778db1523fc9108708924c2252306f2a42589514210e488868b31e446c2a49315c434224872dc1e4548a11223d83e8a10c2126488790b31bc54825912928448a9122558848a927d070390f23443eca111241c548e21fa21c1e4a307e1464985091e0f21f436a220ca1b4c108719e38843823ca912c4243f0de4f8438890fa23c7d8259420b24f96e0b711e7d89f1420fd250650fa244508a913a3d84e88909a1e420cc10791f413a508891b42843e8891843f4479520fa488c689828cff07b0c127c1c8491fa3fc9507b4041ecdb07b1c4a313e37c2f8711063f48c87c9de1e63047e92a0f68086f87241d2301c9421e41e4c11221c45488907115228d010631be28c4b9de13e28cdd444232424a10f60c227c951120c64e8912dc4441c89f1111240c61223d8a90f2888ce3045181c8e212223c3f8a11121f2778712163f454a460a318cff07b36c474448911a23044247b0633e4b74943bc4a89108f224809560c21f42848913a2a4488489b61c41f4ab0f20792842ac7d1461c454a221fa23c838711822ac950a913a254254a10f23d8ae1421c48986e9121f27784493a2262cc910a31421c8448832a4870910950ca17ca113a134284890da1823883bcf91e40ac2fa022a46f47cbd))))))))))))
(br 124
(br 86
(br 76
(k 8 19 0xd51ee4247e87d99e22a6288a9b622a244848cb1427588a9131fe4247588498a1e8489ce18a36c509c23740be5d8b70d23ac0c8b31223fce50b31960c51e4c71ba1f6678e61ce3ac7b8730fe6c85b8cb18a36c678c708711e739521162443ad150a624c2e49b07f22a548ab43c24c4d87900d1ec3982a90e1fd030dd21a4642ed150ea22a888f71561224988a9723ec22c43a160ce3f84899e0f6434558ff22262824c81224cd0790e61fc9089310e121364448b319c7b89d121394df)
(br 80
(k 6 13 0xf724c83126244cf07d1ec708579fe3f4378499e60933dcdb0831b633cc70cf1aa26c578ff122474870ef13636ce7)
(br 72
(k 8 20 0x1ba718931342342695e3545d8391193ac2e48899e1a28e83f4b923a448558893fc26c7f9de0ff0e42690342c4342985f1061ac8c85b9362fc478ef1f64e8498498721347f8cf0871de3fc891d66684686f1560b71cc930d5224578818371d61e8854244947b8390871343591904d1663f8cf0dd274e11031760c68f8cf112444374e70b732ca90d116e1de6a9191e636c4945c9111de4081ccb716636c4199e8a83e8931f6434598af136216558498ab1bd01)
(br 68
(k 7 18 0x12103c409b6474778963741b84092117c474510fb24a3bceb0eb1724389095e07d13c849030871722082f91d206758851ba898738511ba364758ef3343ac29cd918e14e658dd07d395110510a9444408cd2066a8908eb37c44447c811c63bc8c857a1a36c89a2a1d611c2e4ef11a2a42a8548933346ea02222484ff)
(br 84
(k 6 12 0x7b32c678851c222a384678c547c235011fe7190f09a354348df206648758cf44422c518951366d8518871c2254479ce11a21c4d84d9d614e458ff12123cd9)
(br 66
(k 7 16 0x418b32122bc558e10871563ec8c9160b34748490324c384ff07319c458fb0ef46c6f9723848488c90d2023246595e40c8d0af126758778fb02146c8f0870832342dc930fe09624c8f44c0e42384598a3243f9460b72347988f1c20b723ccf14615e2e4930951463fc63992858468e312611a558ef16606241841a2615620c5791e19e4a84a88d1663bce70953ed25)
(k 9 25 0x22c3d8750a313a3489505923421c4988d0eb2321f446c874743ac9b10d07b11a67a120ea7f8438c509310623c4a90b33c6383a9b608246a2660816c592462ac798fb0af19a85846895146274692329083ac934041de3e8592123fc8983d93a10e0c47511a2541ec4988d30411e21c898da0ea2c88d10423c2c87d12412a368d20a31b42c89d1061d43488d48cd11010b24d8d112628c7d921062444808ea2366088d8df1f41e62c93a03e8e68988d8da2883d8871361f5030931463fc4d82c86b1f64ea4604948c8d90323421c4e86d0f724c3442791a3483988713623c7f9092541d44187d0fe858404750951641447d0d26699206a90e1fd132024844590915e04f2bc0c8db1011cc1ccbb1031824548084f44c6f91a23611a458eb4741fc4599a0fe21c8990116622cab04f10e418dd0b30da22ca307d20639c398af0fe4e85b8cf1091ac5992a10e2cc418953fc7911310e3342d8419d612a16e898870871ee3acff09511e3dccd47c1f4758cd0e632d0911f0732345185190e3482787b14e498758a30eb27429c930fa2343349539c4246d880a3a38c7288a9d629caf0af12a24c538870eb28cdf2041cc0887f1ee0941d44d21e0641d44f04d0f41346588791b1d4888e72ec22c758190ea1c85384d136254df0cf1ce48c4a8ab13680821d0b14e818538c911636c21c950db26c47a2a23648c8c8630cf21640c930f60fa3493a0879165387f0c727431c8f04d22a4383a89d202338809ce899720c10eb09621c811722cce711f1722684a88711a348438df42c39c7b8df1d62d84048111e1a44e88d2bc39c458439d628c43c6913a8982c843a26494478a713a24a4a90136423c3e8870fe1fe4683e9b6254808a740ce1)))))))
(br 80
(br 82
(k 7 19 0x3d1e625c2fce503d1ca3f87289e2220f41ccf347c1ca1ecbf1ce2c9ca21c798dd0fd47c6c84d9ce09331c798d329c29c4b9ee23a8b8ea0ea394af0f723e418418d510a25cef0e522a26c4b85924241cff0210f30f636c618d91d42585922a6f83f90d23a2bc1746f0973fc3dcdf11b47c7e92209e40c428af0411fc4b8df18610e3444d9b213610c35a2a22a88a1e1823646f8d540421cb1)
(br 88
(k 7 18 0x2a8791a63dc6e8e50e13f44147393a13a1cc47a261462587ea120e623c4ba3a12e438438bb14625cff08c8fd23a338871ee1464b8e73ac0b42084b90e86823a699ba38421c2c9a2464808e52bc21c578a71f41028688f13a38515)
(br 109
(k 7 15 0x1868987e87f22643821cfd4643786a82290e4751f4448f83f9fa29c6982e9de2221751909d37c931d4c3474518a70b23944184b97613a29c3ec6524d2505d27459921494438438830841bc2e87e17e24c44c9715e60843d0728c21c8533c1dc438298fe2bc1c29290a20c38ca30730fe28ccb20424c5186f0a330c3485990223e4383e8871226082b8812150d02b0ba21c1f8a326c136868ef2323f42e8838ef3741bd1f0753fc990fd232374a9)
(br 94
(k 8 21 0x6a8ba73a268884f1be2fc4448f34c23821d112327783bc8316628c478dd2261c830d191de424176889a63185187709925c47a1610e3f88885d10e404a91091227e86a8889a6222778b30963446e8e31ce4d8888fd22a12c8b9210c61fa448d313a0fa3f8778722a51d11f0df23a395190873f47b87f0e326c808de1aa23c3d8fd0722323791d0ee394518b30b33ec839c220a24447ceb09142c3187f11d1228c87988c9c6898798e5122374209360f21cc3f9de0fd1550905d1221ac7b895146709260de19c2ec8a8ee48419c3b9661ce5187e84f21a4d8830f713a3bc838d525c1f44889b1fc1dc838dd21a13c4c84d9ee808638f70fe46c47c8085b21a3290e9185f87718e17e4382ed2523647843a321462ec971194842fc4c8972ccff)
(br 76
(k 7 17 0xef09b23e498b3434ff0f2204438951ee47cdd11b0da2587f843cff4348a8de18e25447c6d1fe3744d10d1ba8888691b4641b414cdd20a4645d04d16621c2e8df10d375230931021dc1ac8f12a21c38ca31667e8369231021bc2e9094840fe918dd12611e848870ef30c23c5f8eb242888d90933851d)
(br 97
(k 8 22 0x22e47c833046c8b30bf1be378c52420547b92a1fa3145c9de1466e82547791d16637a1a06f46c6e8cb1fa3048e8a31668982e9f60ba8082e8631fa1148687520a23e638b323a1c87e87b14618a1547089b1a68d82e8fb47447cef166498348150a2084169010721ce18e3a8772062cc6f06f2fc8e81dd1f22e31c4d8d31be39c6e8499de2ea4a10e2cc384a312620c478cb204254898779263dc2e8c120a8388689313a2a47e90f3541fa6a86a9ee44c1a4ef0fd18a4044e90d2e48e81948389b21c4e89330414c4489b3751107509d2447b90705f9468f85f89312e8e824c9137c38c8695e07a26c54a1e15e24c4389b40426c3b97612626cd30930c721a439de18e25c3b8af20d23)
(k 9 19 0x1f9071de45c858ff0b34948c90108512c28c3e8ae1222e4348fd1c20ce20c878b90fa3d83a88321643c3f05f90241c638a73cc1d48086910229c87840a0e25823c4b8693fc51a2e6a83d83d8ae1013547e8bb122474798ea1028b847a162e81d4f30d514e1ec479021fe8d8798d23185187f0c67382e87d18a1ce3bc4d9ba2468e8918ff41c35441d1d4043748ea26464226639fa0ef3fc4a87790231c91a1a4384384507547c2747b07518c53831a02454548538a32051111d047a3270870a261ce8090d1bc21c4084b83f95e29ccb02e8831bc6b087102428378832122048e83e8b929c7b08e8de204418fb0832448f06923243cbb10f23a3841a51311321c29caf20e484a30950de28c9085d23a59829ccb0f60f6368368b634c5d89d08d90e3ec8f0870f6518909667f84391b1ee44c0d63a8874941ec9523a10680848a4210a5981bce118a2a4a33743ac2fcd30d32048f8818d320c17e3a94613a8988687b18e1a44086393a7985d8d10f66e85d8833bd1133c3cc43c8f90711f354779fa13628c5f8911723ac9d073136244439ba0aa1a43989b2223684789d22a48c53a121e611e638a714634c438b307332d1d0c70ba28c778bf23a8b8244e321232c8b90f18234c6e8ef1b2868348699d6104778608e546422a628ef21c3f8910d9146244e133c93)))))))
(br 74
(br 128
(k 8 18 0x1dc22630d1b0c52326786f8a93ac738f615ce319e2bc708c30af0ee8c8a71660ee7d8ef0c90eb1ed1f18c3844188c92e0ee5f88594e5888681f877474578cd09d19a6492608a15e2883296e122144e109116644c7799e21a334c921c44c19d1d1de21c5784951d0fa3ec2a903122334599d60c621cff2160ce1dc4e887384bd05316e16e5791d19a0a68384b8cd23a2f47b0af3047088e8d91748d0a316621c334af0b315e3e88511d4944886c9ba39428ce11724088e8e11ce3143b90509a1749286d1b239438cbd1ba43499)
(br 146
(k 9 26 0x23a2c4579823243c9231120dc1f4b11020fa579860fa16230c2b1f61e42591d07d1f6234428a33042d0c10af2c40b51306e2ec39c4b04b3ec82861a42848868fb17a45c91905232184908b110444c578aa07d46c364af1b63bc5d91d0c23ec1843e9622f84b86595e2ed11042851986408bd0c20848e8af0a2186888d21b225c578df0fd4747788d9b62366990e11f2bc8c85f11e1024391d3440f2208c12222bc308628a23449b0ef19e1823246789738c39c26ce31926986591b1a67286195e12e26cdf11f344910204c506a274d110d0d62351109d3ec1ca288c913a2fc469822cc16459922758888448f61bc438d111a0be678449ce0f24087187922a32c77992192304fb05f2c4ff0758be34c1fe4345f1264d90b0c511334c4d86f91a8a84b9f63f4b906f0ce1a48a86b1221dc6282d8df1fe3e88f8f212e3286d05b47434c8709b23428c799662362cc4b90b23c46c428931fa5c85990270814485162394308e11b243423d112a43947e842a36444548b11e61c223d210931462cc7388f17e849150550b14743489b2ec0ee429152e499)
(br 134
(k 8 19 0x1b636d1311a2e51b2162464c83e8f21be30485812c110fa20c619b23dd110c123648c888c90db4744102a84d0a61ac318fd1323dd112ec38c304bf0c1234449d60d248c4c9f60e63045786da3a182758b910a0825d8cd22a108498518fb304348b904da3e1a44b87e1343f45199639c304850872464c87ea2223e48cc91441441e5112a411e4c8870870e4364438de1125e83dc889e60f4510d223a24688926222468c221e47437c6f2461062e5111093ec738cd20430c3f46f0a20ce2dc690e720437c8720a23e6483052336c910c117e32c648d908744436d071f61b25384e9ba314b1)
(br 140
(k 7 19 0x1a21648b8dd1ca0b29192110a11a2266e8cd31448d1106f9862bc668911721c634c6fa424784789198a8e823caf162358718ef1b61e47d08f17a0d42f45d0d224c429c222a2149191d3ec2747191b1363fc7284e8dd4842ec8e9fa11b20c4895e0e64447f99a0de126578772e51f0870ee23c7f91d2643ec429112a439436d1d11a2f4668dd0f3384b3)
(k 9 25 0x1d621c4890915e7e8b715e42c468651c21fa2bd1b47c47cff10923a0d48891515e4e88f8cb13a1ce71a2617e2bc4851326c21c8288f95e384738911fe47871871a3e358658fa13618c5488d2cc2248988899642c908913342040b25fa361947f839936274104e308b9092fc8f0e31ac3e8b30cb3350704390b2fc21d232224546584d0e32f43e88d11f3347f844966274fb066a3e2264787d0c93ec598599c210b23c599c65388984d8fd22a3fd1f1132cc44c7b90e25c38caf05f1f444c8f057a3e6f8908931664444b8af08892647a0e22616437c578bb2364844ea3e1161ed070fa23cbf07d152234828cd23e4444e9f65c8578e30614747f8a711e2ec6c8b11121728a9050b92044e9de0e62047f89d1171de34c8f0cd3ec4548292315e3fc4d8a746c414479231091723fd071f645ce31070af2c4448db1ce24c538bb13a3ed1d0eb1fe3ec234778b710e848849ce246348798fa0ce708498b91fe6689147c3ec29c4ea3e899a20c1082184859c648c1723085f88721e1f441859136608918820b60ac5106720a20c2c8cd3851f0ff246274719a208518221d1d2221f46885d0da274469f610e0921a4d120a2e447c43882334618444bf1ee334688a210e264610ff2362344c85917270a0e23a1cc1048d2360843687f99a3f43fc1a49334424c9d04123c23c1e4c114436472a228988e88e93a2346690f1ee3947e91124640841cfd1ca47421cef08933441cd911f20e70846a262752111d2123ac7088f0fb1f423c8e8eb0e62a84787321c20c4b9fe5898a09d1a4248510fd2245984486944c274ef0b21841eca912216e2bc378930d121c6184986f1e41e4428d138448a3e1c647c37cff10e2747d87d8ca5883091112321c6f8b111e4c8709131fe47442909246334214b3204dd)))))
(br 78
(br 83
(k 7 16 0x1b640c364928fd2ac8a90d0eb1b68f90b0ea899fe558df0ba46c1d4db17e28c2ad0b2068881e47d17247c8199e19e1f63a88f20e5783a8af1b237c3d83f48c18c46ccf1162ec7d87b20648c6d9ce172404608e7112324404869b22bd050c512309a7f8651011f4e1)
(br 98
(k 7 18 0x33c3490348cb706e16e2388f10325c46c6712323a7b8c708f10548c6389724c3dc8d882a463b83f88f0ce25c818f74643650711d1b23bc7d9192029081ec7e8dd1f6908bf39c0c117d030691e42045d0ce0ce2ec770eb1b61dc678ef24c40c970e531c24c758c31363fc8a9ce1fe1dd2105d1021ec3b8730fa0951149421244c9b1d60ca28c828be1363b88a88a9367082a91e1864183dc9b11e22c4197219e384609130c1424758fd1cd1f)
(k 9 21 0x364738d3194838df0d94046d8329ca21a8c8d50671462948c9011d62bc890eb232434c10a315e25c2bd191114347d0869264448e9030f31b68a848a4a17e8085d9ce1f6244cf1251ce4048c87b4840672fc839b60ee39ccf19237c1ac4188b0932fcc747c37caf2e44041951d15e0fe25c4584951d19249873a421be5797215e0812fd251f4172498591aa07b2e51f17a2bc83a3203a0b21a90111f1342bc7d1e6194519061061a4738af0b11225e8c10fa8692247c928d924224a4b8558c217a1a472a321161be5f9721223b8810eb40414414c911028183b9ce10140ca3125172579127185888985e8ca9292106547c1f4fb20e0fa134bf11113218458a1a125484868af2241928f8e119e174445250e11ca909724789288c9ca454578db11f11f4948c835a0216431c898ca5f82c8911824946c9011128385f85c90137d0d0910fd1944043289a23e2450d05930448cd90d90ca465251012bc6d8488bb14644c419192024348907b1e6304578df2e4e310107949490907232444868fa4d86f9251fa09246c339111ac2e86f8b222e5185198241c798268653ec3ecd50cf0b1494518ff1de3ec8f11909123cf70531623044787b11128c6a8f71f41ac3e8af17631c3b8fb12e9182fcf31ce212518e30e344c494f70e72c46c83395e8684789311511e42c8c97633c558af1462fc3f48c9251563284da1a1123c8b147cd10af21e06720c919111361324488f30c1622244d98652869a021865184d9ee07728c2648f08f1322ad1f0d23642444d8d919c1ccb709925d130f70f739420cdb0d9132518488831a23c83e8d12c4ff09118626c47976132354878bb1462064847908f34440a121361ac5189909123c4088c8fa48ce105311e19c498db14a24a094992e4dd)))
(br 68
(br 119
(k 8 21 0x20a898821e43583c9aa0f234c8da022266c83c8a214a23c7e8b915229c579ee2322e42899a15651819c1fa020d4248511465f86c8451923ec859b60826e8699051ce6286a85290a23c43d070af494334659d63cc25c4288f42443d1510f3f4334a307e95629c5190f14a8e9a20bf4942dcd5097214798548ce15617a8a92532c1247995e4883cce31fa2ac5190b0a923c528659fe1fe8f9620d642c3c8db0912ac3249314e236898538ab2ec3748a9460f228d011152c43f4528a71628f8468a512625c2bca73dc25c42ca324a62a2214a28c558519621462d8a90518a723c559764041628d992408338f715e14a8884f1023244d8408829922086899a1563cc9107e9561563f8f31e40f2529251a280855976136878928c314a3acb10658f22bca337c28c8791d0ab2c43f8670b11542c5011ee3cc99)
(br 111
(k 8 21 0x488a513224c4b84c8ab15e8f848a3e2447b90f22a5f8889f61e482a1a17242c698b7152808528a915e25c5188e12e42c530b10b7404578ff1dc28c498971568382fc6d24a434579360932fc2bc4d1fe17c2fd0d0bf26c8f2e4859051fa24a8a8549f61a6838551b21362c46719a1222948e9ca1ca19c498ab47c10e558971fe2ecf70a51fe3ac3fc7f19a3c84d87d22a1d646833a3a3350106783f4944695e658338929ca1ca5788f9920b9104f70e508d15e908bf1e6128578559ee2464889e15629457a3a09a2ec52a020fa2ac8591f1172a44349b15e3c85e8ab2c447424c7915e519c624a28c3fca51360b25788883d0aa18c818cb1228e8990972c43fc813742fc3c83688326c588a51ee09257841c791a643ca334443426c519a224c919211763943ac910930de8091d11f2acb3)
(br 115
(k 8 19 0x3a97a26c1f8ab2dc678e507587e79806a0e3348282943f1e607e4d9253f4122068434a51567e83f952334530a51362a43f4ab09b3cc578068a61a888872a3641c7990321e4144948d8a615624c5789b21e21cfd09b3344907597633419491152234670cb24a314618af19a43c6e8588de0de2acb90a70fe898578612262ac9310f3fc6491e1112ac548898ab22c454c51662021fca72142bc619131ba3348785790f42421c479fe5183ac468cd2ec16c751e643c868dd0a33944048d90f242308b30ab21499)
(br 109
(k 7 17 0x14e918a71bcf70ee25c1f9131f623212e3e85510e3accf09317c24c8197e475030c213c4b90d04f23426c4b899126378378cb33433c7b8a31262f826cc92362643b8fe215070c70fe17d110931322a42ac4516642c5284c8b31561ca818a544c19c54833a42438819368f826c43a3e19e47d072440f633ca712e2145484393226c33ca33fc474908912222424d92310d28c214b311b1464983a9620b341c6491325d0f)
(br 117
(k 7 15 0x29c6499e1bc588a30c72bc888658a512625c1ec9919e1fa578a93dc2bc850cf15e4883785c8d12bc6383788e1dc2dc408771266787b90e2cd170314453dc7d8c924a1963ed170a721c5f1fa1f89b09b2fc668990972c42c42b079494264531171ec404a30f7214489fe2261764d8b92463143450b16629d0f)
(k 9 21 0x5f897202344518af0d123c2bc5f9364b9a25190f14a2a45587f84697e5d88487f9a2698688bf2bc0a4888c91fe1348791e23e196838ff26c11e47423cd1494f33641462ac47caf15243cd912234c28cbf33c364808971fa454579191a22fcf70528f336432c6a8a53dc638688d5202878439fe20a6686c8d505a17c6687d33c44d0729c294b30269aa4443e9130d247c4690319a474b908f0c321a0ab2dd1f22e4145f8649f63cc3fcd30a943c2a4f7364638cf3141fc34c4b88f05f154678528f28b81e4cd1322448e88e94a1f647a1e07916425cf31fa21c5c828d1d12c474751112450707e82c996838bb21e24a678fb20645d13051a1e23c4c86f42445c6795e0a348c928519964745784c92531c294a70bf19628c2c8751322947d9b217e4948e8790866188898a1223448099e21e2bcb10a5152409fe2223542dc7994a23c17ca916219a4c892a268f823ca914a14a5384288f4744b8124cb2bc244bb3dcdd0bf18e294488529f617e28c234c521c2ec7b8c518631c8792e3fc1866289123c242528ab12224a4b8269265c8378c910223c5f83792218a498ff33c25c4c88d122294264bd4043f4478b9146578528cf18a43c859231a63ccb30f30a532c2ac52a063fc3fcd915e15e49857a160fa2bc7f99e538678a5132206518bb12525c5488895e13228cb108f244dd3944845f8af18e17e898b106b09931c26d1314a23c57852a0a0a25f8579628f8578c748c2fc698528fa22663886a1218e4249b0b723c17c6192e0dd424cf08992e2fc33d252e5170d309709e63889a061e434d0507d28c40d1f41c0f2484b70ce14c2bc8507f19e42cfd1e622647c4da0e4885f8a50c31bc2589189e15430c8286194a3f8558a51a40fe5289716e29c7d0a514e25c4c8be23c3f47995e15e2fc479227b8898f709b3f47284b9aa1a6839250a914e3c85791e24a1ec4797e1ee4c84b87b1325885289b0fa23ca33fce3))))))
(br 62
(br 72
(k 7 19 0x1663bc6d8e11ce3951b136434589820db0c63ac728b9242658bf4441fc718e11624782bd1b20e2e48288f1a22e84788c95e25c689e605747c5590a0fe25c718cf22a6a82a50312e1ce578739a61c6798699de1e66a873a4212e2c455a122421e458a2a0ea184e511515e2a47387710b25c599ee13670a4a11e25c688b30cb0561e4ab37c216158791c24543b90d1527e82c42c95e2a44b8589011ca444ab0a9204dd)
(br 66
(k 7 17 0x12514e14a8e85396231c2e44598614a578b30b12ac4941e4dd16229c628b328c2bc51a1e21e12c8710f10d1565891d06146420c58a3e1b22c91e21a3f4828af11621c479a20af14e20c5994a8085288715e2ac6299214a20c458cb24a2cc1fcab44c48c7189198210e858f320619210e5c830a2a8d85288719e6883ac5f36497)
(k 9 22 0x519fe196858cf0a31a625cd915e2167584d88d3dc2bc7b9fa538cf1fe3446e8bf1de34c518fb4442944d89721619e888691b245426c8c9113bc579e611a3ec7b8832161065188711e6f87f88f24a3ec4b84d9ee73810e5194a0fb2948d07fa4a3cc9b02e8f329466a0223d030db11140c25cf31f61fa34d0b41c3ec468b3222464908799361e65788894e40c434a343c22c2a51107e94a222538888fe4685288741c2a5250a53cc22cab11e1820ac2f90f25d130a30971ec2948309744425cdf0973046a87f102222438fd09741c22241ca51fa2bc8d06590b1564691311325d250791521a2518629824d88190b226478519f68b832ca90f23f4688bf1662bc538a305794e4381cc248ea18451868a2a3647e88108a95e3bc8b2942044ba060c5424639031b22bc798348791bc8d04110e25c578a714641c8f06f20220c2586303c99623d0b0bf30c5b8ff21e3cc57936115294838e31b23146886493623ce746c0ea29c7b90e464719010a715e0d65e9161166c88e90315e394538539463248090f1e64086c9031662f45785794e4685b8870ee28c539521722fc308b322a21e688309921921926598a192538889521063cc869b24ba4607b1b632c5f90b15e2ac8090e204688648831023f48a9192025283fa0e3cc3341eca922a2ac519160f32a42c8750b72bc28cab0ab152344c923c1965484917e2cc728728db29c2acd51824683488a8590e60ad1b19a2360b26090f18e3083499220218692880a2681860a161c2549368f8528438a522c28ccf1ce37c5f85195e15e4684394e1462bc37487206234878df2042bc8c8c521a47853a0210f28c57853887946658df2acb1)))
(br 50
(k 9 20 0xfe21c4991d28c28c459564991b16645c418cd21e45422a8f91623e24c8b95610e2ac5990721e519021ee20c14e1fc8b204a90518ab1524091e0ef12646c348f241c7f91f1231ee3fc8f8dd1723a9360ea146538930931b4549620f721e3a8b925c1724348708f8f29287f0ba0f20fe799261aa21e439062362dc9708310d1728891624a1a23f91d12e5182090d1064546d8b10ba6084d8b30c229c408753f41ba3c8d337ca50dd05b0621ac3cc831828188f04612e2acb90b726c19c6a8c111e3b82fcfd222374868d2092116298350f320e37c671aa1362cc5d0f749441ccf0df45c930470d67784987194a11e4d85999e2a42a50108f1ba434609626584789b12334423c5d19a4445988a8b1166868559b61562a4434b34741dd010a9136494b939c910ff24614e1b649a3e1565990b09343c24d130869168b8204ab23c2cc9110d1261de558bd2c42446f87f05f23c588a71b6404a907923a3348088b0931566e9461be3bc878e30871568b82f8871825886f87f0ee9192e4283b83b97e2cc8a8455250d63688e87b8ff0eb4448f8e74948f06d17a4d81bd1d09187a2086b1ca1747f8db1ee44c928d509a5c85e8559728081a42a8a30de8e84d23e07a164809194547b98a0ef146628931561669289b1150ee8c87790723e4388591e7e8798889ca10a9288f1021468e83a861244244b111d404dd0b323a36c3a9151b2314204488db17a26cbb20212e2acb143499)
(br 110
(k 8 19 0x22c21c70a4640a3a588751c23f45c90924c24caf0752ac12622c868f25185391e26c4b8589210b14742ad131074943fd0b058a0e1dd230fd15e26c6a84091e8b841a1e4883589102c9223b83c87f11653842c911a4244810810b25989b107126484739112e4a50771162442446b0d52cc1acb103592222cab07528c20422cab146418558a715e384488409622e41d45194a1b4930ab23d1f0368f647c528b10830fe4888b06b0fe3c88111e548299191624043cc3dc590a6599110e30b314d231960b2444598811222c45c97e23a31423a3a87f24a22cc30849864389291e0a2404b307514a398d60ce1c2808910911d444cf326c9903651f1224186120e106628d120214c20c3a8d10a61842685198a405230a51261262f8ab12e2a4b30208f24247782f1720f27184c8a60c26c84ca0e2025484192216625c779a23585c8791521441e4810a92442a4c505d25c770878b244c3085592242c41ca923c85)
(br 44
(k 9 21 0x1920421d490831a161842a83a03a7286d2147b92122a132408a511a1fa19e4c8ff075234bb11d11a6d8e54942ec4688319224c5989b15617e5286a11a204308850ea334f301d06a87817446a4a3fc8e90f2442644841891a324878e514a2444d09b11a23a20ca50a524c0d4269321965886592e1961fc234ef44c26c92a0e1322acfb0a513225c48c2b9365f84c89715626c8f0fd23a334235252cc234348a50793348e94e8c8d90970fe24a1ee4b91a11a408af11d2ac2f46691d1fa0744b94624a4789b08d1e44648b08d11e26c518bb0d41fc3090f0d64884884695629c4b8598af2143cc214cd11a5289a0a34944696268823493059a4a5285e94611a4d88e88d25c4588e88d2042f48e84287b2340508d12e26c458da14625ccd0b117615c7f8d519a2349108b08b28c22c5592224c474b30d4474990790ea1b44284888b3344c89a8082347f116474598598a724c3685999a1667e83991b28c3f43f93614e264b10bf0fe16e468469de2322687399a1fe31c5ca1e10b234878611ee3bd230a31963692e6288e89315e2c4518a50930fe918345231462946b06b42c464528a31a28b84689916223c5197e16228cc508d16223c214a314a1466f8579de14a499061e6192468790a50f2918838bb24424455a024d8428810af2342f86d18247c36ca50cd0f42151929d0d)
(br 38
(k 9 21 0xcf1c632c5491117c2349b1762166483087920c1524d8ea2c421e5986099625c1d49b1322c46b0c91522c4a7048a2a2c48f08f14e25c278a91666c8ea44c1784b152188c123612c2090a0ea2e86108524647c4d88b43c1b4a506d22a1d49903a87e91a5d87b1a41525d8751661dc2ec6b0f42145489910d20a3587511e7984c87510a234608548c243c670753942a4278b311636c21c770fd3942a83ba16136878499e64887283b94a3f44784895e0da539925c85588508529c24c588ea14e478174b125c1cc9b03a8ee4848f91507548c599320da2ac31c991844343f8fd1e64444188b11e0ab23c7e90a5483944b83c9764590b08b11425cb32063bc2ac918a71ee63844ca71328a91a0f2234798c90f620c4385d92319a498d26285983c95e47c4588694e10a3a8ab0d212321a4292e1764d82485d10d0ba608850b323e175251fa488798bb14e20c40cc90a742443420d252442c4fd2342944989b1b4d10888e526c26c910990ba244770e52a42445f94a10d264b90991223a86690a0fe1bc8d049887244378ff12e2944c8852cc214528610a51ec2ac790fe21c4582e93610a2344d95209b294648da2424c8d611a2c4528850853342c47920d01)
(br 104
(k 8 17 0x182498971d41d50f07d8f22e83aa3e0ea1684d8aa0f409b22c498f23684d86a2e41064984795e11e598588a6106518478ee16647c24c7507a5390212612622c7921e25c6908f9461461f85199e39c29c398af22c3ac5991f1464382e4931068b82c4518af42c8f0ef44c7f843caf2263bc3ec89a2e40c2bc66a3610e7f92e4282463592e21a5882f9561fe236558f323c40c589063f448c798410f311c4794e2362ec46c9723e37c7b8398df23e928fd10140c9b23411e9281fcc11b65784b96620e4942cc3524c43c6788391a36c7395612e7983a9233fc9108307f08329d0d05f0442e51f0490d22442f8868822e44708314e8e8918811dc1dc4886a0f717c1a97e0d23049b0530ee2449185f2cca5)
(br 98
(k 9 19 0xba4394e14e156478368cd1fa4548790e11e5987391645c11653a464083b87e9ca1cc9b09328c4b83f8a31de31c5385591e3fc4444799e11e7388487525ca90418ea3f42986b0830d62e86d1230e60f2438ff1dcb10fd07533c26c5507523c7783a9fe1ce3fc7990b43c0bc7986a17c4da2e23c5f8ef23e36c1a8f31fe6683b87a1c69292139c46ce11ca3646d8cf1253dc36cd30d30d6778878f31668a84d9fe2e88b8548d62cc888209fe47c298888ee17e4650f4741cc3488b8d61d4408531661fa4747748c4342f9131de4041e8358771668ea0e4c83590f08e3bc8f841cf317c42c8310b1dc41c7191923c4745982f8d623c4350f09709723d1911920d1708b12629c1262fa3e28c1b49748c2cc4c8a93fc851071e63fc2ac7986f43c3dd250e733c2cc17cab12e2224d88345c7d87b90f1a44944449294e2c4598831328989289319236c6c9110cd1a441a36156264598830d92362ac9b47c11e5589914e8183044706d172478419022cc23c3ac630f22cc6b42c2ac4d9131ce1362f86088214c25cb108726417c5594e20a44cb30a721620d2148c8d)
(br 92
(k 9 20 0x73897474f7097324418739221ce878578ea1c61bc1fc599ce1d51f02cc9939cbb0611c61ce494db23a3dc930471c223c7194e0be294578b314e1ac4da0223a26c53a2a2ac39c548af12e1dc418a70e72021d52533c26c136294b3234888830a51067e86d0a51662a51d0a923c3f44084591a4344294e06d29c358cd16620c1050d10326d013cc17c2ac8f08f2a4418770b3294488af0e30911fc2b8898ea11a5d93611a22c4794e7f83347504b9be428539de10a478e515e0ea1ac418911921a624c6f03f29c8d0750c21bc478fd43c2144c89b14e2943a85391a8f81d479a222224d8c91b412222c9b06f23c3b8c908520cff085106204838531221dc2346d1362650108d12526c598a71f62223fc8f03a0ee26c5286b20c204351750b14a1dc5981a91e1751922a2fc1042ec771660511d46b494294478c20ba1a44786144c1ac598830ea454fb04117e1dc5f07714a4544184b8ff14a32441a3a3350111103546c4285d1323047991311e778758418750c2305190a52fc2fce74343ec8688f0f323a6685d17e44c59a0e05d2643a8550751b43083486d11a404a502d19a234889224d82346b2264147281aca51668e88e88d20c1a43689926ce345c2ac1cc4688715e598bf2220a914a458408fe25c3346d91a13224c5d07f17e488869252142044686921c5f0851268c84044288b91621a3787f10e2f875104174868488991041d42f0a21222f81fc991840ec868d24d84386911a1e64282a4578c747d051012ac1741842ea3e435171051c63cc438e51c23a9061b62944389b0351f69084c9ee0fe299130411d444ca71b41667e8a906141418d251ca0721851d0854043348e8da23a1bc7515e14a2444c8530df4644da1a3584745d8c908c2b8871250de358ff0bb0c11751706b0225589296612222c528af17629cfd1dd23)
(k 6 11 0xbd23a1967f8529e61fe2f4830a519620d0b09107312265a2e1460d65fa4619620c2fc43a463fc2fc771ce0ee8b8be10a1e46a88d1561b4a70528d61c634c830ab3bc4689915286828c1f8f22644884886d3fc9b))))))))))))))
(br 114
(br 84
(br 82
(k 7 18 0x224d92445e89f4648586c8ee3847e81f4d94043544d08784f47d0905f97a08a3887d20e34846484a3e1343b9a223a4647e90144417d0d0d92e44641acdd1723f43e8d3079434114d110d41ccb0a315622c808730fe156828398ab36464855a127381622180e42c308912323dc888d51323ac879091761cd03)
(br 132
(k 8 20 0x6a87b15a42c58871089126658718753cc24c50a4a11224d1109315a4a81a26489404b72161d46290d23e24c4a86917c1987d11a2643a8711365d849a4a176718e108728442c538e319e24c598891328784c9ba2c4fd13c8ca0a44c6d89f12a4044389b08724c5881ec8793221c4689511f26c5882288721a4983d88f2244f07f8ab2323544f24a5e817c478b315424c53a4a11e2acb71c62eceb20628c5088b08603823d2320e11e3891d19e11e38c808710bc33c870569aa8585f0f611a36c4342f0e21268589522442c409ba11e4c8659660ef114738cf32467)
(br 80
(k 7 18 0x4948d89f0a2414244384bd41c3f4b91071723d8708fa2265685e86f9c226c4387b17c1445e87b3fc0a21c4814742dc43a1a10e29c3f8b742c21c839121260b724c459ee21c5f82793e12621c8e9113f4eb09117a1c23e8ff1c643422d1d33c2f4dd)
(k 9 25 0x1ce10532c7e87121a2883f84f0c42087390213223c738c239c349233dc8291720e33c538771c642c91028a3a8f86590d20a2e49b09b21e30c4348590721e488898fd1848f8314910c2649261322b45b8f320e37c468d510228c878c90e68183ac650fa5e83fc81081434434410422541883390d1e641c5d8c242c04522c47a3a434038ad1c4255051131fe0be8e90543c1843e90721e4d9b213e35c2f86b14e20c5f88e8fa26c254b30b947c8384a84a9262f4538bf4942e4ef0b32b42165c8ad414e109b12608f24ceb0932e46b892a3e09511a4991738424a2accb4742ac718ee1fa7f86491f2463fc26a1a0e11561cc4340c21e8e9b2122254458670fe7386791d08d2cc8384995626d0534438c40868a364742650d10e16e6a8ab09115a6787587e9362f4688469ae38c898ab41c1363088118a21c474911ec3542e4558811aa38c4311d33c35d070ad13686a4619637c878758b924c678bf20659a320ab0f61546787d1368c8569d64741f44d89515a2fc5988f4344647b87512633c53922384434699fe07122c488244559ee29cb31321ae4789549435c4948c8714743ea3e0ee3447f8ad10635c5f8678473ac13cb317a0f62cca711e1fd130e10aa2b45e83892226c4786295683a2222213e828829ce0aa1f4b709b08617c3fceb11a7083e8709d64342e8870ea4447b0991c25987189b2222ccab09b1c614e708810cb2acbd07d1026ea0207330c3886184623e2e4410aa41c232388813ac2f8868b921c1be408fa2322ac739ae1e629d110c320a21637c268ea2f46a8ef21e488468eb23a2acd105588139c5c88291130d0110721a2e4778fb1a217a809fe4484890d0e6494224c310d21c23e7f9360f62ace10d935c4047e84f3ac40c6ca3a1a241c2f4d714e3146991d444b1))))
(br 72
(br 132
(k 8 30 0x2fc648d52222dc8b86299e19e7786b0b71d43bc8911f41c3ac930eb29c3542dc6a8dd19c5c91b42c07d09a1744c8ce354eb15a1d6928569161aa33c6da0e0384949d0ef2243a8cf14e41ce720613a41c2e8952064645e8ad3cc19e29c568ce224ff06706733c4a8b31a2828338a51aa1f4829c60e22b46291a0e714c3491920625462a3a1ce19c718931aa40d0d0811c21c46a8ad11a2950111d2c47302fc44c5f8db19e458679de1de858ce48c8b86790b3cc19e29c8b41c0662546740419e339fe0ce719031cc7e8071621b90f0498269c615c35889089216778a70798ea45c568ff0dd134808ef33c3105719e41c7f8e709a29c21c9320a23e24d011191de1c48919c3984f8931aa224559010e72cc24ccb11f1c66b8bf0cb216358a7043926384778ad09a3fccf10c2f44689b2c410c3447d09a2346e8ad31497)
(br 76
(k 8 21 0x26c598b118206a3083f4c1202628494c12025c8708e2081404dd04f166868808d743c18a299920d21ac3088390241438a2248445c31c351fa1944082793a3742bd0d11f38c878a54642e42cd0106e314184628ef08140444d11125384f70b918a63871057a226e833c6b8eb10d0f2420c91b1172322e438871a1a3142cc3891a3fc2350117a3749705d1e63ec7788c9d621a828b11c221a908e623a23e598830cb26c588c911d38425d1917a106499be216194354b91ce216194c90c545c7f88d882073464710bd23a6e8b11de0cf2cc7789b1ba88826d193843548b89b1c642d0140c4347e9252421c225d011c62025c8df1ba06a22c5b925464ad)
(br 86
(k 6 11 0x1ed01156304690f624c41cab4441a439a320d2354d10d50a20e4b90ab09721c4991916e2e8435191724041cd052044448c90115633c6a8d10d135c444ff23427436c45966164e1)
(br 88
(k 6 18 0x839051aa23c5b8950d22243551d1fa49479862847c733748088f12a2251104f4340863bc974843084048937c22223cc521a26c538399123ecc9125202254e1)
(br 100
(k 8 19 0x9b11e1d42168691d10b24c7e9721212e4411191364e88594e05f106498a70829284e84d1962cc479c633c1848340c8b8150ee14e7383389a1063487d8919aa0d4930410f624d1f1252bc1dc47a0e6887389d1361366581f86720e49883a2213e26c538b30c28c8ca0b924c65827cf743432ccf1f612e858e310b26c4644da3e2363046596616633c7587b20e3f4799a23e87b91911e474888cb06b2cc2b9250a533c2368f89714a718464c114a538e20af14e8591f1fa09e2bc478fb2cc23c599c621a4445e8e206340c7e8338c28c88c9de448839110fd14c2328889215e1e44f8a711b2dc43a4a0a7494598ce0a6478598e20d240c908e60ce0d44787125c41c8f8b31ecc503390d39c819110e71963e881a2e0fa8284e8ee196444eb0510c51f47591747c95)
(br 92
(k 7 17 0x1d44541c7524c02a3aa4a0ea08a242499aa1c8498963fc2b8630451aa3d8498a20a736c4e8ff0c62e84985d1de144618d53cc174870751054749083907536c808ff1050af126689013543145127c474869010c61bc108391de1142cc6b8c71824050502ea0a6185112136c4848739c27c578d11ce4048103a9ce41c36d0f057a0e828499aa3fcab)
(br 68
(k 7 19 0x464598dd21635c23c2fd1915e608859be3fc42c499a21193dc688e2126284d30ab3bc3dc779192164e86a8ab14a538858610e637d210f310e30cc5042cd53447f92107d414288a517a678689191aa21e498ff1420c22852114a718474bd1863bc185190ef23a3fd1119e2225290308714a688d547c22237c1d1861fa25c278721a62951706a9262945508b14e3884b8ab3bd01)
(k 9 28 0xe10d130429436c4a8f7384291253cc255050293f42f41c8629fa8088390510146c798d104f3f4384254c14947f88390137c8b88589d4744908d09209260a1a1821844ba42374384609420b33dc7786511b23e0942e83722e8091d21a1ee0dcd110148419e5f8d51863fc398251560cc2fce134c4045788236c4346a8b71e63f4388ef1a28281c839a42608279031be2883ba0e20e294808e123a2fca112a2c8404b302909a1c48e8d50725f895082194858248ee29c8385f9423bc4d8dd444474344fb20e3bc47488a1a1a2222499071f6928888ab44c1c51f04992e1cc6f89d484344fd09d45c3445994a0ee1c4329aa2f4222598ef1061644aa0a12a2cc929c20931cc308e11be508d2039d1324624c8591120e3fc8f9d616c7e91704919628449a3e48c3151d0a623c5b8fb2163747f98223e474888b7384444f31a20d5304778c51a238485a4a22226d0722e7b87313c6991b21e0468c521a1c44d90b1fe3bc7090530443062154098d30b60dc7ea0622240c48d131fe42c2951f22e41c718a111f10b24c5085389b1ba8881249339c778599f63fc828928ab40426d0722e278618ff1ae474508c11a23848d98e6f9211e42f448ce318e2ac45cef1d60ba7986288a2062bc6f91f20441c818e64342cc4d8ab0e2468a508e93a2345e8dd1020d22350d09b46c25441cc72ac1ac2694a888434d7166828408798f731c4e862a360bd44c819664145388d8833bc2cca538400c8686e9562947191b3f43f46088f86a226658af0fd0cf3041a8829c2498899ba15e5586094a6882f47ea3627446c6098e43429ca507e97a1a4529c65083051d13e0e611a4091b13a70843cb312e6d8305051c25083d8b307d14232cc12f4fb02d0ba1c2228708ea20441c444c329427d050a52341c435ccb15e41c7085d0871ecbd40519))))))))
(br 82
(br 80
(k 7 16 0x4748590d1b2344364399824848086591911d304868dd2644842ec7b0e6474718eb21e7984648092e6a84c8b740c2ec3989710d40c2f5010873cc1fc4b8e212e6a827d051e63da3623226c848819ba1a43d8d50f747458a220d626c4587b41c1c68c8bb216384889011ee0e6909091627e8809210b61ecdf)
(br 68
(k 7 19 0x1961cc3f84f21222c1e86d98e2c4434af0559fa7b87e8d917a39c518cb1562c4bb07e8e628c868af09e7585d8c214623e3d8af1961c44c86148413d0721e11e35451a0624247c8090f10140c5887795e2f4df0858ea206538f323e1ec90855a122025886991643d11)
(k 9 29 0x2089b1846c8052024248f90310327c1c8028f634c4248703aa2e1843490b134b903933c474db03a88f1fa5c87723a7388b84d0ee10423c2923a2ccff09908f9363548591d07f13641ce711f0d6208fd2e46585c86b1323b82686b2cc1ac2901c9724181dc6fa3e47a4604e8c213a8d972204104790409728594e13213a13a3c8cb1211dc7e91d1325c82e89a1b240c658da2341d08309b09b1744185f1025c86909d2022686a0821e45389944426c20c1049b08e47c39c8f0bb1acb908f1062344d4343648188109d0d490865a1a106188bd06d21a3644d079102464468b610246469083a324747708291d32c86932077464e110d0f20f28c8478991ed1f07b0b923ce704093a2644586d21a235010a72bc5910114e21a4d9621720fc2685b0d20d22492115e43c47d0d09b14e124e710f2f48883f88f1023a83c8990e31fc4b88d0b72bc8883b8811d487a323882c89b1c2444538290920e42887089b1c426c808f21a4848839191ae6c820d0110929c8112110629c7d9920e21e46c9660973dc869961c64444097e10620440c9d12122c1ec3188147c4388193e109274e72e47d042cef32c268fb1fe3dc13447c8c8b6868658b91923843b9210c41be4b90f10b3dd051620ee8082484b992464878b74441d4444cf0fe182718b11a428c438ab0e127c38c970971a4af0730cf28c648ab39c09a1a47320a0f432c971628481f4759460d31cd0920a48413d0f1ee1028d88d88f18419c518af1d64b9b208723c2e90116e16626c419aa44c5184796213620d050a320a3dc308ff0ea60a066888c82da1240c4647e9030ee2368e9721a2424518db1fa1e425d1d32c26cbd0e71028083895e23228c858690f244c4ca220c21c4348e71fa4443c8839729082e88f1324442744c94612e28d2136425c458872c4dd)))
(br 48
(br 76
(k 8 19 0xc91363dd0d22612a8e8d72e43dceb05b0f67f8ef0ad18a708fb04d9c28283c94241c3ec818d309f136878af0f71a68983289b43425ceb0c1136828358791ec1943da0e0a146d2346440c4d8f70972bc8384da1e2068d84d86520a708ff36418c388bb12e0e2818919071ba2d88d90f37c48c498ff2cc2b44e9251e42cc46ce125426c7f8dd17a1545d4043144a8dd20e434b1064a0619e47857a1a47c6391b18a2744b84b9660925d8778c52c5110db0e11ac7589b1622ec8d9fa1961fa4744a86f0f2224d708127c0be5d8f612e5b88891e0db2e4931661262b4449231662f44f87390f1ecc3041a464d82842b2bd21)
(br 68
(k 7 17 0x3da0a4987d0932bc1ecd704518c4386787b20210815e379928e83d84530c5587589d12e40c738a13542bc7586f18230c8e8f318e4683d88d3fc21c558648f61e646a221561943d8a721e0c1464af1ce11a25cd91fe1e6889021a6254498a107f3fc6e8d209621c208a10be1262ac4b9031f4618638d209d14e9299214e6c8498972bcbd)
(k 9 24 0x4d8831232363f49091309b20c558ff20e45c40c8f23e3c817a9188f1e45786d21c46c438b90d348c21caf1f41ba4d83e89b47ca707b06d23cad02c8691fe2f4838e148c6c82e42f8fa568751924643cc4d8631c62cc8c9230ca384588691be8f83e8da4b88c892a46444829211561a61949f0b110e25caf08d9b239c578e129c0f64b8b12228f8ad2042dc478df10324a44c888fd24243c7d15a0971f456a360fa348e10e11822b46c8da1ba589260790ee708d11920fc3846924216c588344670e123c9285d0f61fa5c8b708f2c45692612e07b2e4df0e21e4348810814042e4438691362dc408eb1ae404bb32c2321c81911944c464484c946c324490e21c2484648f20f2808810d31a434c4d8c32421a4388791c25d8b14444043897a4e81c86f8d232c26d1d11941434c8e9023ac1a4409ae1027181c91941c27c408871d68f81ca221c2474650870d92047186f1867f88280e49338440911144124348930d61b4438770fe2045b8ba0925892a0c10a42c8ef09b31460a2634429d0b3248283248d8db0e453a321a21a28c8593cc304fb0c140c3043f51b12434440c9b1fe3484d8c324247c898d314e3fc4747f9923ac790c1136344888af242388888c120424a6891323e26c7d8ef232708408ff136385010c92023cc494712f41043f4590793144d87112a5888c8c11191e4408b135c13a64a0e11125c47d0d20a4645d90f10d1562b46a90740c0d68f90b136808568b146c19c7b86d12e2b48d90f484d92344749083e89f13624d190972367588c90e0a41363a8b11aa3ac439b21ae21c7591d2063f4490750e30ac248692bc26c3a8cf17a354354af2262321ecd716426cff0809360fa6c9190dd4840acbb0f721c21cff1d63f46f8f203927c6a8510d51a4378ff09093e3d8872e4a1)))
(br 88
(k 9 26 0x7d9071fe3cc828e124a15e808829b234c17c3b90b0de21c478a7064a318e3dc4448292546c21a348e11a6494579011560391d05f1051543484e9364348e8618691fe1fe41c829361fe1fcfb46c236708d73dc3446e91121c202519113acbb10524628c4584a93621a4388695629c284888f323a16c6991b03e31c1e8328486b89924a44480826578f318219c3f8c70934241586389d15638c6a9a623c2d88b1113ac42424c5096e13a6a8d91094443d8eb11e5d89e20e3546088b08b3cc928579462ec474c70770d14147f8e723e8d86e8c523e7585d8af18e34c738eb0ff17647d1b095415110ff0f32344951d1321e65ea122362743f8af18e425011cc05f48c738fb0d71fe2ac691253843fc730e721c2549b09b1ae2246486a92521cf72ec6280c8bb0ee21c3984e9ae01c1a46728c5782545f0d21cc468ef18a6381e89915e31c338f30e669826c2f8dd21a1368e97623c4387f8b717e39c7346d2111321a4748290b18212524cc91323643cc1c4c7116325090994843446c92121a578a307ba4a28c8287b1aa2648397623e23e39cbb1268d86189b1ce2645790940441c848a32022646c91b3ac970ab14e2fc8e85b1161aa38caf0ce1fc23e3998e1c2158509ee0a71cceb0f71461e847c730732841ea1246c1cc2ad1b1ee21c4d8449ba3acbb3f40dd2dc434c113c558d511e4848391b2223f46483d43c20c25c68a1a164778779361061e47e88d13428c508e21dc1c48f0830e223c618a11112bc42c9b4944944d94e1364443d84c8e223e518fd09b132609ba1ba34424ca111e38c950a712625c4089911e1ec1cc831c23dcc509d0af186858739c23ac1e4cf09d1c29182aa228084a81d09d41c699568186484789514690857936136225010891921e52512135c47c80895136484e10a30e626c7092121e5082bc9b1128e8154a313619e5589d1422551109515612a4d862946348818e717a2bc508dd264df)
(br 80
(br 111
(k 7 15 0xea2bc24cd50a335c13e6a8e6226438579324087f0f23f44e85f1122643f4870e65e824d131121ec34a220e60de5187b1a2484348993fc2044f875119264b9051a0e27431c4e9262645783449314639c9707e93a919c205a1d441d05242444348c11323749b)
(br 129
(k 8 19 0x1d46aa0a3542ba3218c3783987d24c114870d527c05a0e4d91ce1263a8872e424c5107515a8486ca1e3bc4f8af4646e85191d434464fd1fe34448c51a0a20a849020831266a9820d7364698731722bc84932081132848398974644384b8bf2244e8f72f42121c4bd1462b44c8518831266aa0209a2744487315e102628eb2120793dd1d08c9062b50b04184a2fc3ca0220a4aa220f624c4049713e1ac27cfb0973bc41828d191269184087e8ca3fca703f8e2578ad384246494219ee1ac5183595e34c35c8704336c828bf0b73bc9b)
(br 57
(k 8 21 0x1fa638ef1ce1442b9170ea5e86f08c97a34845c2b91d2f4810f618e39c990bd1b67f842cbd21c1321a47e98e3ac5e93e0fa4244387f12e0d23f4c71092227585111d204364849320ff1fa404639769087795e5b85191121616e8e86389d14e42c7591f3cc31c4e8a72162b50709d3f41d45ea027087585f921274538d92022bcd505d8f21c45f87e93a16e8589507b246438498873ac909a62421a43a9071c206e2f42ec932744f8518790a32f44aa161fa2f4698dd2264c85e8691c44448709d10e25c3b89f3551b)
(k 9 23 0x7da4a48d011253ac4948fa1a1c289815a3a02b3ad190eb232474869b22468288595e19e1fe579a6518459ee1c2264869110eb4746991920a8d8c70991c22027b91109b4348b84ea3a1de8c9050d711d1e45c8e146c4446b8e10e22645c98e11d1142d8713640e242c1b94624c4f9d65d820e3f8d328c42cbb08587a16c3c9ee374608eb236274fd07f8ef17e13a70976146678778a324c19c1e89b1ec28c4985193a5b85d9322364f84c8e12b443a120848374948583c83747c3ec438e744c21d2323214e435050370de29c8ba3a5185b18e2bc7b85b8871de29c4f8131820c4248430b63ac7b8c715e0f4fd0a319e3ac698dd06e07c1883d0b91c24e91d2121242a8fd46c190b715a264609051130a7444928ad1321c4bb10e19c3f81c42d8872167b91922c1c4218ef2163fcaf08931c2645d8b91123fc6e9193f410238c638b94246a8871fa7589e0451d621c5c89e09e2e47102b2046385c83246c7f89d04f42d0f02b12311d24626cb709539cbb07d1fe2bc5c8f61023f49f07d0b93744d9260cb0f65e9121764c8c10808ff21e6b99e355210498cb2227b8909164643dc9b11146c26d012122e439ca30a70cf17a444d70d21ae2747ba3a26c5c97620e24c5192313a7085688d9de38c3889931c35c264e121a47434919212116638a33ec4244c88391228c2251b3fc5785d85b09a3448881c8e22e4738872367587b88923246c348870f72e42f4ff18e2bc759aa0568ce458eb43c97))))
(br 76
(br 111
(k 7 16 0x41cc12063ec5787d99212a2b428c8c98a708ef1fe1727e8568dd2042b44da0a09b464648814342888c8879c21664d8e223235c7089b22e3041443688918237487a3e3fc2044695e46d0106991a1d46d83490615e408bd1011ce24c578bd22521)
(br 129
(k 7 22 0x3d89e8b8f6708578ca236698ff05686512a709d632c314569b61aa8681cc3b9c21fc32879112088168431122083c9090c42885b97a3744243751b2320aa57917095475110af16e144f30970ea444808e121e47c5b8e21723848f87095e23e80887a223fc8b90208095e168ff08647c27c5b0f720c7990f3041f66b82a9d613c79839a1234c2251d0c11a4578409012e411e609fe9284a8579723741e436a024441e5251013849b)
(k 9 23 0x1d648c7d8411d6518d90eb2046088b1cc7b851a0211f46403456a223046b88c9723643ad0111128c97119182172518ff09b43428d050974043985606b42c4147d8ef2243f8931b24047b95e1ce3bc174731f64642090102e92e758950f23dcc706c8e63fc158f30733ec1cceb02b404d307d8238d21bc418e70560fe0f5233040e634a2207a8e85c91d1ce408598934042228c90125d1b08c9020691cc1685523a888399720e62221e8e20e66082aa0246cfd0404670623049743c05746c7311619c8e8f718e17246c971362bc6990f15a0d725c6987a908116388e646c8788892e0c444439cb918a2546e90f14425c28a4a11212e6c90f0d7274719020e69083d202848808d70eb1fe4b8808a20e625cc915e26c0e64097203728c578973643144a8ad21a2e46382106212e4091b24a17a80a12097424809110ea3886b87313631c57a420691ae4b98243c1908785193a3dcb911e11e388cf1b21ae9284e95a15a8085c92a1727789b05193a474468ad21e629c22324448e91721a42c3f88b0af25c174c71de116808399fa1fa26c708fb0e63c87092a112364808fd1161fd050c31fa1166b8b91f60b930c6b88b25c4444b95e08625c8c9c22164d9ee11224c6c8c512e4048589b12a36c45a120f725c25d0b0e67583f89f12e23a3d8831261267d88589748c3ec389a63ac4949b43c4f0348fb20a154678964049185c92312e15a448478f638c5e9861862368486e05b2e4498bd1b241d1302f52330c7386920e4745f10110115a8284b87f14673891a4a11628c479f619644447c888e28c9ae232204718ad16632c464d721612a39c210411025c8484c51722b4510f31fa388e60da166848c322e35c9b0d70c523c5684b88611e2b47b1de33c23c888be08d444831367087082d8cb40439c8110514418844895444444691091121ecd90892f4424fd3acbb)))
(br 68
(k 9 22 0xa740c7f8d511947c578e71261ce354409560d21c4408621ce3544108b11b28c398519260a72049d06f11e558398b313a28c53832081274498ab0f44148e92a156274568950622342745390212a3889e43c22c3888114624c8f91b04986746cbb25c10e25c7107b2048889540d090930538d31ccb911a4645e91107a17233c28cdb15624c24c4e97a17a24d192ec1ee5d8a3038a128d92e18a87a4210223e6a9be0ce1562742b10e19ca714623c4a88c8872cc7184091117d130ab12a3bc5191f22238c691051c63dc7d9111de2ccc30a33fc25c438ff1c414681834867484474cb1265c8498a311e29c32cb31113bc22d0b21e5783f4811461ec2cc71222759921b608f4945124214e5182891a1ec2ac539aa2328283d86207b29c8590f23e10c8b92311a2bc28c8f04525c25cc520429c9088b9461a4468972464244e8e20dd28c4e85198a25c55a222224a8888878d2234ad3644948e8fb1de232828378950e4474279020de0e48d02799638c5999215e28c7788b3fc2b457a221fe254578971941023186a90e24a3a8931072aca707f94631c7b90f1be3d88d88d92e3dc4148795e0c6234932f413c5388d89509e19c638bd1cceb0af12a24cfd12523e45c918ad11e0ea5185387b24c3249540cc10d510e1922547b0c610e5386f0ea1923f4859090fd354538d32224984b8b31a429d050e7192414698a71ae4686b83d8e64142a8af09729c48c8707b1f43499e2421e47390522e21c22c952ac4448f8d91ce254ff34439c35c1042a99e1f45ca0a20a7f84e8a70f641cbd0751262348192517a6185e8ab204212538ff23644c4984351b28c28d1709d48c1bc4695a1261bc828fd246559aa0eb29c6e8df12a17a7f87b44501)
(br 64
(k 9 18 0x1ac3f8a70ea11e22c4a8b22423c89098a072888398920af25c48c8b11a27c4388e91130d19035a3a0e448c750ab1fc4750b07194625cd507529c0e43aa3e1b62acc52e41e48f8550fa2346a835456a221dc89a323fc1ec7f8d34242ac590d513e5c8af4042345184692e15a828ab0ea15639cff07d1fe2ac9d07513a79817c5399e39c871e4208550e6124438692020f27f91915e5b85393e12e0725189d13e1ce538af07f92e23c4ea3e1ecd53441ee4b869821a464f851a3e13e8b84b8a322c29c8f444538471c642c20d171091ec7f83ea0a48423e818a71fe4b93a11e25caf0cf09217c718db254464278a71fe469b211e1251743691b25c22cad0af2ac40c9f11b1de176568a728c27c28cad23e8084b8ff1564684b84f1461cc698ab18e3fc2f92a12a1134248c9a21fe7788887b31443cad274e10cb106232688b91c613e2ac4ea121b2464951190af34cf30231e66288f8af31c2ac4f89d0af12e40c4ea4a3f44f07d1032e48e8731c20fa5794e23a47c618ff22646c3543ea0623a1f4e715e3d86591f12a40c6c8ca6484388f88fa4a4b92311e234464538e32365186e95611a80820d01274bd)
(br 74
(k 9 20 0x791030411bc318930b43cc3907942c2e41649307930c1e4b713e21cfb0590de21c4fa2623e1b29289f1268d84143921e389de899a626c598db1d622671889a0e0928f83f87d07d1243da360b2344909e60b27d90b0630c124c4f8870ca9182387711e17c6089b16632c32c8f96e1a2304e311d49415cfb1e444c2387720e3bc39d251c4c908489e0f4384b90321726f81e89309d37c3b9090560ee37c4f3242e4708c925c1de9088291b1fa8e90b0e2192849760ca1ed111440a21c860892424888248e71961a219639d13144819921828088d9c22262023d870a062c86882498234d231091164941ed0522210e708e2182444828e11262acd90e107d0be0be7088719291864a3623a8982d8d91262bd250c90fa404e32e45d1031251c2344424709b23883fa461fe344344d322213c708f22223442cc688e248c390e118a3242c87189a2082088ea22248708791a28086f86889e4045107909240c8584f22648c444d10490e28c8249b21448086b8af2263fc808726091a15623a42c1e4df344414d91191043445107e8ad3448d2121be48484891a0e25c8290312128c344f3324344494c923a40c710df24243c0c84e92e21e818733840e46c8ff0e620a8190f1c20e63746544469)
(br 70
(k 9 21 0xc509d1363c82ac5935c4646289218a28851a0212e2cc578a31363883895a09a4642d92110d1f48582891921a21a108b2113384ad11f0b21bc7990521229c8e8568fa146868e214615e1f47122246d0108c94e2ac568731e4d918a134918310924d8510521045687109731c2067fa3e1b28c90104d0e225c2088189237838caf1562b415481919062144208458921263ca4a4142ad0113c144208491e626c3484d8e25e8388ad0bd2cc3149b0e4c106290d124134628d20d231523125125104790e11254843c83ea263ec8190d1642cc3fc9710d26c41ca71c4c90a310b2cc42c4d8ad1a42aceb06921246c759e60a23cc279f610e1a4758930e428c2b4519b21d6658bf16445c0e51b0ff1648791f40c26c4e897111414164ad48c15a275231c63ec38c348cb42c4451b1042fc3dc5d11f28c2ad2120a1c6568739963c83c84ba421a4519920ab3fc3cc5593615a28ceb3041f439c539ae1a44749b1d613a708739aa1466484844ba4a1d5110a310e8188e9963885f89316628c4e8a744cd1)
(k 9 19 0x8f1663647091120242437c5992611e24d0309f1192cc7090e20623c730bd13e39c2f48f0c511e6983f926518404bb1ee45c7783b8bf40c27881a1e20632cab1171cc9b09b05c8b3494971fa4242ec53a4221225c9f09f13625c8b15e1761763c88592e4985785b92524c8489f0b33850309313e25c8d87111b0e24d8791cc1f624cc11a244425c6ba42518498c1212324809111162cc9288310117223a6893e0ba1fe6a90517a18247c3b9924241947f9a20d28892e1be28ce109312122c8089f17a32c5986a86925c71956918fa11322c618ab0c10d50d525c7121c25c7f0870fe48c2e90527c21c2dc971a43144f8a71e4222608e120c4246c8791821948f0c11b24982126a8eb344145112021a23c8c304b9aa1a4b909330428c4448b106708fa5688f834841444434510fa0c42c86a91d0fa0923a8fd0e219624d190ab082125113441f4598a723e2b42cc690c50d223d1d1071c424838a0a0fe29c4991309b15a2cc69464e10710930a50109285f092414c905f384348718e243c144708711d48097223a24a888eb1ae3fc1fc358ad1112acd10d10ea8c8888e241434488a0223e4448190f0ea708bd1e40a20f423e288d20822c88e8ff0fa3885ca025181f0ce01c278858513cc569250f65c91b21a16421d010514443c82d8719460ba3f8791a40a241c6e8fe23c7140c1d45589f3441aa1448287f8e2164808d12468192e6c8708708c524a3c90d0658fa29c444c50cb1a4719922160d2708a22b420c59111374808b907d1361c2479112023883a87b09f20c40c970792ac3846a92617e439a28481f642c7190d222404444d11fe3cca317a324698e609316432c4981e9925c8628a215a1f46917a4440be5185d11e314888ad3841e42c8cb1ce4445ea16404bb07b11e3880690ea338711a22d9761b4974849d))))))))))))
(br 112
(br 86
(br 144
(k 8 17 0x3f51b1de558830c33bc518689a62cd0b11148c46d1911f1663f491a0e20e4647788f8fd22c2e52521e6d846d1f1ee364579c62461764e8c310610a5189190e2464b83a88b0d92e48f91a0b2424990712ccfb1071661b46e8770e32148895211b3ec719110c12bc6a83151f3bc9107511636c918d908b21c408af13a12e4c8b30b341cf304093a2223187510710a68892895102368770952cc2cca93fc2dc5588d10e43c25c468ea10e4c85492a37503)
(k 9 23 0x23e1dc8581d08a4648d8810a9444508fd040a2220c3d88d8d60e620c3d9520752e46c8ee1ee275190c120e3ac7189f28c3f4848c11c6274928b92323249b45c2124f8771023fc8c8ab1643f47389d2223188b91316e1345c8831ba15284888902494918bf07f93e8c84f8a94746d088a2e3dc848a715222e92829c92a2e8281b44b8b71ee32517404144fd22c45c45d0924a07f45c40a2238c37d011521062a4889ee11a27c409fa3fc5596613e2a422d110ee39c5991f254a113e1843b84fa2641c4684fa4a0ee82831a0213e13e338ea23e2bc508a94741dc37c9f1226288e84fa324148084e202124648970b2414549160ea10a458a115e176478ff13e8484396617644c41ca31a61224d85796638d17043a3a10e28caf2262849d0a307534c44c9d09d48c27ca907f2cc53a226886898a4744a88314e334fb099374204248b94944950f1560e689822cf712e838399c637c8d83d9e60d2324898991522544086ea362acfd0650e62e4838fd13a2ac4d9d61fa1d49288d1a22a4539fe1022ac5d90f09f12a2851d14e4951936c27c344971220d6468269361f64383693223c1c42bd0112e21d1f048a021488084384d3443687f11e83826c691a21644c9ba0fe27c4389720e0ea3b89b2e426c1b47f16627c4789910e8988086313e244a70d51fe38ca906d1522646d853a3a4245992a818444eb1fe3cc6d89b176304518c52360ea284dd1194941327d8f723228d1d08da3266848d191826f8264bb07528d030f338c3dc25c8b1be40c4649d414464830a322230c3b8e72062846c8990e32540d4a940427c244ff0a123c44c9d132254468a908b13e408c3424ef))
(br 80
(br 81
(k 8 20 0x5da26798899be2cc5f9171ba38c8590919e0d1464eb20a0d144ce711112a43c8e840a3209d43cdb1ce13a43c75a2e13a8485f9667d82e4fd20a1ce6a91b0e73cc848cf4944544587197a2cc4a8a93fc13a919152224745991b11d13a8c81bc9d18637473841a362cd130d11025785789910a4da0612a1dc26c8b05b2161c4bd09b2165487f96614e35c9d40413a22d1708a07a164d108b2041d62c8a71be5e8198272a435c738bf19e4046fa1e0b627458a061be274db0cf2cd07)
(br 84
(k 6 12 0x7b0ce2147983d9fa2266f86f84d1a213e1147544411488a2a1aa3f4b305106a3746c9151668387e91123a39c4f85310a8086f84fa220b68490106d2fc27c318f64543fc839669281fc4b8cf37c13cd510a1dd0b)
(br 89
(k 6 16 0xcd1ce3fc3a8d520e20c41cf3083a064f879a2620e3fc898f335c44c6685340413c3ca3a1071e48089b22a3446c91d1743fc8a9091d65f8928df2224243cc5d8d71fe299b60e640c8a88d8f31c495)
(br 132
(k 7 17 0x8d87d13216e6e8cd09f1ec37495099474214810b70752144f85b216474d107b2f41f4710898f64e8418b711b27c878538ce1f64449117e4788e87b2460e23a853a2e2c4808808b12944e9fa11623c5389f09f0b26183d97a20631c4e91d16c2744785b24c24c2285918a2749b10a8384f8bf11d4047782b89f3448c88e98a0da2f5150812bc4a88e94e7985e84992e17a4884b92a334194850899de4784b88515e4048122a1de1dc678d146d25)
(k 9 21 0x2463c83ca3a45c6e824d1d41c3dcdf1aa8b88b1b63bc4a87110a0f6629b209f3649186c86a1dc7d83c8d94741745909b37cb710f0f213e6c8fb3cc294919070f22743b84e8d947467a361d643c13a6a90b1e68e8ff1a44743dc791e60f2758df03ca0a47c67a3620a46cd94944746a86aa061aa3888d90a3ac236828d34941ccf31be5c88e88e9de0da205031b62549905c91e35444cdd08b41c23cd90dd2dc2e84d8e32146f88b8c74943488188112a2fc8e9320f268a2a069374758430a217c47c5c8f613e23e49a0a16247c790b92941d52309d1a21ec3a8b14743744d8a51c68a834a4a1ae3ec5c8ff264fd00e9721a41049912523e29c0e8f23bc1262484f8f21d63dc668d211e17c9924a0e68aa0e1721243c83c8b927c2745309d17c4c9150b90d241cc511e116264248bd35c7788a8631269282e4a71322f51319413e1fc268f21248a89d3442644886715e454458b92fd11048a2e3bc2488791b364578368d712a3c8779320b22e46c89127c24c9d0971064944989f20445c778851324582ec4f86a92e7186515e20c214a709144424c4f8d714e838428fd1324da0613a5ea020f219c20c718c32bc3ec7f8cd34c25d0720a09f1e442c4f95e8187589f1ae2ec1d4ef09740d1b07913e44c8288d8af13e66a021c646c8797a2362c49d10b10738c6f91f09f46c7788593a0a51c5012441fe7587b20e47c5290f3cc1361e44ba062e43b89f18e24431caf0269253ac6989b3444ea2a0da06a8a88a88643c6784e92e4a8368930a744c828cd1621f62046309714e4a88b93e0ba1c4db36519)))))
(br 74
(br 129
(k 8 20 0x37c28c8e9192024e8fd2222648587909d14618e3fc7943c48c1e4ab1e64847f8b33341e6368879fe2ccd31668e9151723ec838ef2164448c90f09b4849191f3043fc79a1202f8ab41c8998a31c8f8fb0ab18e7789b1ae29cb70c50be47c909231361326e89199a13e334b31728d8849520ae274478fd2c433c8e834c9927c414831661ae214a711d0aa4845986ea3642c24c378450ae42cc11525185188525c12c398830b217c879131ba3fc4749123ce3)
(br 108
(k 7 21 0x478e70ca3bc408ab1c69289711a0f3494558971fe5e92308b33412c928f712543c28c7b93e06d16625d253cd191d619a45c538b90b922c106908a7494494ef44410243c5c91b4944ba0220254848ccd0e646c428974243fc739232262cc518d30d310c2cc478ab1e4404798ff11e39d1b2128a84791112e37c9d07d1022743488d13224a28c9f1622a505)
(br 136
(k 7 18 0xc61dc2acff0a60ee22d070ff4641568a8393444f8478392123fc2e8c713a7788a92324a3346506913e46c759212468289192524430c6886517e2263349f2f424446c6381523225cc31fe8b87d8d71fa5487f8ab1e627ca70eb0fe22c6e8a919a28cb303f9fe1268f9091212023bc3fa2a468494610fe4244988d93a18622c8c89f10e1c831c931942aca71192451d)
(br 115
(k 7 19 0x43c498c31de42c7e8ff10f44c8d824cfd0ce304388ef47c3bd231e61721d664a4a2a43bc990510da2ac27c67a3631c41cff0691722f9231ba17224cc1067226548494e31ae304628b909f1b49912e1fa4ea420fd21e5c91316e1c41c87910a10a494c91522650109f1a213e0ca49a423bc7f8458eb12e5386093a8484944d9921a4538dd1de1645f88d15224a275094541166082e9e6494b3)
(k 9 22 0x10902dc6312e9287e1c63882691e3fc758639091921745c8339be23c8c8b61be0fc4b9e61e61c45b90512137c849191a40f2538b113a4048a8310b613a5c866a127e81f85b22a0a4135091921062c85b8e3464c113e42c7f13a0ff1fd192121ac5383496224a41c779c611931c8d84791b38d1d07ba2a4245389d16224a689193cc19a7b853a1e14e275093ec22a9285d23628c16c711822c4eb0fb236274274f31fe242718608713ad1f07f8f21a41e4349a241c8d8588b2424fd0b723619c464711fa0b6518338710e664a025e89086390f4548d8919be4c8a911511d1de11945c5731447471a020ae2190511733c30467905117474858d30993dc1e43352123634d1917a31c26cdb09b404688c218a45c808e319e3446d89a0c530c858671821b67b8fe15638c7994e14e22c418730bd38c5588f2c4851091462143042a50919a7b86489f46449484a1e2323446291314623c4ca0a13e17a3351905b11e344598871be8e87b88516223e84a0a21e424a73ec1b4668b9182374599e610a4748284f8c328c4ca0223a26c828bf0f73745889d16638c62a422363746788f0cd19e214e31e6404408909251d6638c10a90d25589d3f49309308f18e1368d90a2648b843c9b30423c2150718214e519fe14e45c3244ea0e2e42144ca1621e7f9d60c53ac2650921e10a2a44b9ee718212484d71c63ac8511547c68a0a16e1e45187b99246c2dc6910f2642646499a132324eb0e32a424c5387310223c4b91b13a849f611e3042648990a10a8388c88528c4642646490a7b85195277834c71a4a10a4c82d94610a1e4618a313246c7140477)))))
(br 62
(br 78
(k 7 18 0x45c45cfd2322cc9318a11b24c7b8fd0c29085b0691de26c6b8a741423c3b89b14e2cc838499d63f46b9014748a8f315614cd10d117c6288a9ba4043ec6b0a31567783fa0e1824783b87b13e5383688113e8c85d9012cd111c604f1d63cc80a3a09e4f8db20a424909b223222e3b84f0da36c1b46da461ee598599020fe8d84d9231a22cc344a3475030312361b44087794e23668853a3a31428c6c8c50bb42c8aa421464746b9012cce7)
(br 72
(k 7 18 0x7e9662a42048993e26c838d714e3bc2cc2dc1138c29c710b116629c4fa322362ccd1103162204538d124246c8f0811c646c5889b14e45501081a3241c908f307e344628599261622a4850bb10a24d250a912526ce731c2a4408b114e6e85890913e29cd509095229cff)
(br 145
(k 7 16 0x2ac8b1a21565e8b1474928bf2324145890924c6c88a85890a1644094a44424c4596611647c8888514e5485486a95624a528eb1fa4548d0b114a16290915212232424a723c34421c498fd11e2cca518a8187d87d8d13545f9070ef186348688813cc2c4ff061a2a424598f610e41d0b08507b22d1d0693f4a3)
(br 141
(k 7 12 0x4988e9164046d87b91a17623c459664144248b8f328c39c15c46a220ea858d524a1ba3f48aa2e5286288b1e618a478479463748e8ff156588688bf146172778e312522c47cdd166549aa40481919077414548829a20d26e9090711fe20252a2a1073251d11f2cc9b)
(k 9 24 0x928d11ba928c51ba3bd112022cc61880a3a2228c87ba0a1113dcdb1091e610a7b9c620a3dce710511d464889d611a1be929210a50f62c5051862427987e8f710a24d1d0ef3ac628548888d129447a122428c9f60b32341fc4290511e528ab10926c62847885464ff10909b3fc3048490a10a7b873a221de6c8f34544249091505916629ca30a71cc34c7f0a722c2148a98e1466fa0e14a26c9087190a22c1c46f8771d64f84592619e1be438e71de41ca30a5136485090671164248f23a12662a1613e10e3c8b311e26c4986094618e5485488d1541e68c9ee2226985989b41c2a44da3a81842c8d11623c829111260921949b0a305f2344595216e2ac7f94e8785287e95213e8c91d24a11a5885294e1524585888721429c8192123c4847588b1ee4987b84f952558538b13cc1ec1cd072062143fc8f0d53bc22d251ce1c65b8f326c2c4558a71263cd0f44c125454a32421d64f8dd05c8a3454425051fa3749284048d364a5107146234364a513e8c84da3a1360fd34ca51024986090718e3dc7e8a31052e4464518732264847b9aa172778f31023fca70851fa28ca91070f622c8c8c10ce5985288d09f28c1a4934451706890a4245289b1820e21ba3387311e41c458c110a90827c558ff136858e71de166214608d34846d98e1366c8478ab2320ac3887b1aa304798611091cc429d610a19a484ab1132164da1e10e20c4989f09f22c468909661b210a349367b84f8b12022cc418609361364288d07b8c11fa9092643d0307f87b1c64148b14a23a4388e91a26ca909b10e1c44648f20613e3c84f96236423d0909b2341e4a90731c640ca54551f)))))
(br 56
(br 64
(k 8 22 0x8d2e440c57a4a27cfb0e33fd2116635c2062bc5d87da365c8eb11b4951d0c141c2e42e5153bc28c579a209f14a29d2111e324689ee24611e8f91b15628c4f8a50af24a3dc8d0af265191251ee26446a0a10a2bc5387b1fe1fe0d4430a715429d1f2361b229c65444264558b31467e84b8a513e264dd04288d166928ab10e4145389f1326288d8ab13221415e81946808438909322344f84f91e35c1d4d11212cc2650334c0e43bc6e88635c28cd119e1462646b8d61a22cc6e8ea848598519a236c23a4549f21e404c51ae4149d)
(br 54
(k 7 16 0x5995626c8d0fe15e4444e9461362686503f93a2fc3d83f9364f8492349190f16e35c444a31aa4142c51520c14a7788d06a06a8189d0791343291e0f624a478b70f21dc838d72022324d93213e26c4e9ba11e18c3d8a30a320c4849f0fe11a5898a13a27c598ef0ff45c970829562bc6d91322e2c43cc5894a1566290114637485)
(br 104
(k 7 16 0xea27c0fe3348710a464a50851e462a3a294598f31fa1aa2cc6e93648c629072441e44891914a5382f46694a26c4f9061362948391a08a47c0a87f91f1d64243504a474328068ba04e4690323c1fc4188f21e214469460cf2943a911059a0e46846a464148a88a8f733429c88a3a4b828c6a8fe20639d1b04125c19c578d62026b84f98a1222351f0dd3bc9d)
(k 9 21 0x4f84f0af45444cd906347c0e82781d11f18cef11509d18c1225393e8180e8630818c65c88fa4a424c706303a27c1a4ef0246e90b04e0ec10a47c4e98e23e4948a88a98e278234ef18e40c428c611e18e4d88c94e4745f88898a1a68b90927c27d0b0c43124a31c738189de0628a8f72163748c81d1fe24a0c46191103a35cfd2124147708893a2fc929090120348f91d0ba062268fd03a234b30ef1c631c538638ef18c5f84f8ef2e42c447c633741ba8c8b913e3b9090c70c61de31c5ca2a4448491b0ee3fc8f98a13e2444c88d0ee8b89196613e234628b91ba214db11438c1b25393e2146284e8c609d29cc70a51dc26c4e966808638db0db3148486d9ba22e8e86e9fa1368082ad1d202424828c71dc1b26d86d94e8c85288d2cc36c5786d90a10a318e74942063c8d3202364404af08d39c758ff2124f8428a512e244808831320f24688e98a1622ac4f89937420d093bc59018cc70762123b87d93a164c50188821142c81d05e1b68383a9070be3b9721251948394e1de3143bc3d13a13a538fd27c1de3b86305f27c9b3bc4889b11e0d42691718e08518cc506349418c9285c8af14e638620c62283bc4ba4a2c86785f14e1fe4b93e1061fc4284193627c488a736ce305898e18c18c6d8773144941d8918c63bcb903d11a3149f2fc36c488a521626c5889d10318c2443c88f27cdd0650ef14e3187711e1ba6a83a9720ee8b85288d12e4f85793a8c81fcaf1b21ba2986920659a420ab23c41ca51c628c29c9f0a3234444bf0c923a4d85288d2cc48c26cb120e45c3a8a537441c418af24427c4188e94e26c23c4695e11a6d8b30a711a8384d89f2442bc908ef2951908d11e26c9d09b14611722a2c90632431ca50a529c27cd90912cc26c9d4042944689d1221921249b3f4bd))))
(br 50
(br 128
(k 6 12 0x588f6162264830991e426c9d354888fd1922644e92613a1444c90e07b26c8887989b274274931329184d8932a42bc5589289925c4f8a917a15e499020ea2fc3c8810e626c419221b23bc494971ae14e8188d9522c485)
(br 140
(k 8 17 0x1221e43d88309d12e919fe4743fc9086d2649b1262944783193a27c274b312316420c478da25c2e4993ac1b224d0722e48c5e8888d93fc8f9021ae1ae908929d629c5890a122264478bd0c721c23c9d0831b420c6f0591323d84389713e15e4c9020b23443688117a29c8508313646c5987b17a24c2444c897126888ea7b84389192e2c43c89913e0ba2cc8e92222629c9d1253342166f87310a25c668d123cfb09d10a30c1dc9311513a2c48f0a520c4f8910791172143689126cef0991362bc37c9f0af24448cb314a13e5e85889123cf3)
(br 110
(k 8 17 0x548889221ee4ca4a36c4991142c445030a9099475070af43c2ac4f89b11e89845ca91322451b0478934744c8a918246c20442a2a8f835c9912226c498a748c40c3094a1b61e49d0ab11d25c5389b13e0b23688988f92e408549221224788d8ea0d24e8488a713a23c7907912252a421022742749312212224ca90a9214274408852e411454881264fd0a915e27c4b8858ff23c528b30ea09315e4793a10a2747709920e46cc542424c4c91511520cb1)
(k 9 24 0x54a424b97e7d9151fa46c7585f9ce0d514a7d94e15224c2a4a741c4748f90f1b6454909c6126798539fe08b1265f92142c1326d88b18e14e54a4612626424ca745c27c3cc3dcd706a3343fd210d65f84f8f738c31ceb071a427d8a720c204538970f22a45296614e22290852879192798b31d63fc8f0f70d91841a87703c8c21dce32260f21a44b8d92fc599360da214528910f235c47c458b11e61e65291e10a3cc7f8790824549b0851fe539de1112742428fa2a3541b4a506d2a43543d04d0971b444c9d264324851150b414a368a94942142ac9b0ee25c4387b0852064983d8ea05a3c8444f32751d04449f1b46a82983690a0ac4849906a1ed1d2042143c8a914a2744c88e87513a41c54a222e86384990a1e44544289d22c5989f0792945485389314a21c813f4b90810f21e62051d09d1e643c7f8bf1ee3bc6b9074443dc668691b641c2c87946c2048e9112420f247a3e182848898690f2124848d70b23bc8391d2444744796208a1de22c7b903484174591021349903b88b4747f91b08b1c6335211171641f6498c31922e4ef0cd42429cdb09312e8183dd211c64242ca2a4284889313625c4c8ea1024447990920e43c26c851091e4588da6284b8b31152144244294e12e3a8b10f21025583548b2a41dc399151021ec8d88307b1e64b94a12325c4585890a2a4528da19a47c7b87916212e9091e1be0ea24d111e64e88490321e3fc6f8f31c60f4839131253344e8838fb474910a713a23c498bf0ea214488a93f4d1))))
(br 110
(k 9 20 0x1092063a8810b143c1e50b0b10ea7783aa261562c4f70b11368b858a0e1623483589b14e20c478185232167f86389743c3048390b1e635433a2e48a121e4688b10b21743090f0298f20e4838492124388f12e11e4884789b0f22451929425c478750f210f23c911368d85384b90624243c8492616e458911621222dc7913e1022443c94a12e2045291e8f84f89194624c4b89b1b425c2cc930a320c4589b0a31dc24c45a3e2940e62e87b24420c3f8a31663c83da0654840c8f04f90222c778d62061042489109a1263a87920c236359b622e2c8809150b2368498bf2a421c8883a8be23c40a3a18e17c1ac8a9de26c204db11e919320fb4843148a89317645c488f326c1ec7d91f19e484878f318610f48422a460c34551720c1fe4d89742c20c8585f1641ec7390b44426c22a2f85309326c6297e1851d0878c2244288308b21241c84d0f24248f10322e47491a0211b17a31c778d13fc6191d21645c134a91dc850770490914248c9360ee8884d877146484b90f3216264484638c24783588f1a24041fc9b48c14c3b88f0f25983590220e2325188f29c9d)
(br 104
(k 9 20 0x3688311e474798878359ce408409ee41c4d88f42c204db16e2163a83aa2211e21c4f8813cc1843f881226424e707511e44c8488310e2e94a2361b46907517a46c3685b2221dc348793fc12e408930ee1024184090e26c7e8b109b1e42046945c2121ee1dc972044d88711e1e41e4b110b22c19a4b8d28f84383089091e858308ea0c21d4eb0752c4798798770d645c29c8f1e40ee3f8629368985c8519131b6288b10c28d853851a161ac8b8c51e62cc6d9024e814e1aa2f88325c810831e45882e83c8da2948f0fd1d41d4930a712e2424793a0830ea52829caf1e49b0550da1aa4088f1462748b0a712617e4b8b30b926c6948c20c4d83692621c2e84385b93e3482e86d19a3f8499fa1ce3c8878790ea459528888f1111dc3787b10e1fe5591d06f8b61352307723e6d84b8a30df27c5588389748c1367e9b65e81f8888f617451a2e07b44c9290133c42c8391710231c45cfd0c220e45cf707b33c9305f06a0f2424548f60ac4243f0fd1742223d8fd474144648791728d82f9468184d91117a23e478a90b910923c5b0a520e2049192679840cd51be28c79859a2e1669183ba02126494478671468e82685f0d6889ce1561262a4d51360ee24c888ce3491a09337c136498831ec3cc6f8fd14c1e64991d19c26c4996e1668f88e91e11e578294df11e134e71010a63cc8c92108d19c4798a2120b25388f10120c0d52335414c26c3ccb317c6a85914e14a2bc8311e9282748f0d6839220d529c5c84b91b20a4942c8469ae4d8468590ec7d84d86a0eb22a4d85920e0d4470cd14c47c26cbd10345c4b826d25234164cd1dc1e43083f8b211c5890622a18c3b90920a3bc45903092a3e12830a360f25891e14e24a4d92315e204589fa15e26c3ac830d729c3b8234d73bc2947f10711c4d03c91931c3990b09738c3dc8191e15e4085389b36c29c649ce2467f8f331485)
(br 98
(k 9 23 0x5793623e558df20e15e518638ab1c613e7f96244423c40c9312e126475190bf11e1b42088b14e8f9070a744c810db216109484cd1e611691838ccd2428b8668b20d608a478770752e48f8ab4747f83a82d2064846f85f8ba4093222e25c8c84193213e838409171329184ba1e0f63a84c89f3fc45c9b08311e8f8478770ea58a366390509318c39c770c716444c3b85940c44c638da0eb36c8b123206125092021328882c9233fc2ac810c72468a8928af11b0f64b88d93228d1711718e36c47cff11539c7d93e1d64442bd15212598798830d6125404591231bc849de24639c4789b0ee36c7f96211e26c588530ba0ea1e4990991bc889090af0fe1e44b88b30430464907126444671469091a11a05a858479862dc234e71b63cc39c908ef03a3dc7f83d20644430a460592344d82d16629c35a2e1368782f8591361cc90911102232358a711e8e8458638b3222468ff23e18c778db1341243cc672420be20c9908314e9287b8ff1ec4799a13629d072441b49090b1b243c29cfb12122c31cf30c71322444788b22229cf70593ac2dc7f90b08d45d1903688f455031230be1dc818a72042344d91514e1b4db07711f23c1e85d11a7787188d4242349189b14e8084088b18e0ee4c8790d214e23d191b614e77853a063cc40d0933446c18c458f30b24d8539211324084091e1365582c8a711e20222c9b2325c84c83994e2ac4787da423ba3a428808f30fb3dc619052320ee26c8086b14e8b83ad051ee2ad0710522e8791b08b89f3eca31171368985387191e6787b9052264544888f136858318ab1362cc8d9133fc474104a716646cdb06b08f22c6387b9362066d83d94e2cd2308891e46c4888a8913044c8a34849d)
(br 78
(k 7 18 0x14e1348a8f70fd4148998e13c48cef2061c61d4630a722a4f828d1522c41c27ca736c1ac3b88f1b421c38c2989b48c7989f22e13602a3a5c81846b879202454265210da5c86b07b29c8c83a0751165c9661fa484829010a61f63bc5f21220229c6b0b938c8e847a322325985211d22a5c89b16e18e2f8b32121dc35)
(br 128
(k 9 18 0x7f91a1b4494a923a2f8119361361dc2f0d30491dc3b1170ee2382a52312340c6b0368d60621b47742c2048190601110b1ac9b02491b1acbf09b1068f8819173ec2451106d0d6114549720fd1724d83597e31d2303b97a1b448c6b09117cd713440c54842a2e5381ecb90a32fc48845c8111a2445f0b91de2f4719061a87f88591112e5f8638ef206264549ae12e8b83b8934742c44289914a22e3c93609935c548548d60f31b49b17c2941ee6b9362a45189948c2bc4c8a314a0da4f827c8108a818359525c8528850a217c4b9071522aca710423e4181dc5ea226b81346b1111dc7f97e1068b83ba3a1069182f4830b11dc8e86a18e172888ff23a48c530c70f62fc2044c9e62c4488be11d1e4a70a429414c9109b2a440c812cc28c898f71623341dc46a0a3f47984b88d102214bf12214a2dc558971d6454649361de45cff05f0a34541349b17a3346a855a4a35c82a4606a15626c458de214928409921923b89347426c26c9323e23e6b8498b62e431c8520c1b43c87510625c5196614a1e4428ab29c59)
(k 9 23 0x9f20620e16c36d03106474929221841ec3f8831b4166819020792943f9233640c21e4a51dc3ec409261023484b89b1263a8478519ae26c5f8cd0f329c8e90a11e10a778fb0751ac41847a4a22a5991a0e347c4993208f47c1342ac538a33f48c91d48c47c3d0fd2940c2364790930c23fc4b88711e408390791345d041c932044f84f90611d48c8590e23a4d8ea01ea3a3a8fd11d2043c82d0fd1341a87e8f61023643a8ba1363f5072a43f422c0e83131c1dc1348b4843f4450c713c22c5911d18c45c15e639173f428c44cfd074810499fa5481688f83a1fc878ff09a8187d8e31fe3acdb11d09a7783b82fa3a1e8278630b248c8b8559520b223c638ef2046d903174850c12266090a02e45d150420d4338738f31ec0d4fb0ba23c36c89a0e0f745cd50a511d26c4b89f1072a447a0a0f640c6b8429b64543acc711f1f65f88ea263bc79a2221e2043aa322363fc6d86d9022a49181ad173ac3fc6da160ea8283a9ce22a79a4a15e40c4544f94a2043dca93f41bc8f89b0898591dc4d90a0592145489719c1d4df04d1744948f4848d0fd2064144f838cfd0f70bb3f48b0fd39c7d84fa064152111113e44c41c359fa4151706388a164770ba1fa45c5f91913e4841e85d20410211664a421d41743a92611691a3a105234db04088511a2f86b1151647f9de4c82686a88b89914a39c798419029284d48444c9f12511e26c4fa322a45981e52136c24a7b8f31d639c7798e09f3dc718519de2a45987f98e2222227fa1e21e324eb08891a23c429e61362944c89f36d1509911a2324fa0613641c7b8798be3ec1bc3bd2316426d030351ac1bc7715222e92a3a369721211de478830a338c3bc9b0d529cb1))))))))))))
(br 110
(br 88
(k 9 20 0x5491b2845e87923e7b88d86a9ee2a5210d13fc73854a06136758929071466c86c9322741fe518d93043ec6fa423488906934448444a3624238834892126354790bd20654854a4a0e31de3dc8b15626c4b89336421c99474344274d9242879f642c3c88e9a215689838860a168187d8b619641c618c11b27383c8fb132438910d127423a42cfb37c1026c9e61a27b822cf321e182738ab1de27442c8e9aa0e66f8f74842a4518df1e62642d9d68a83488b152254488790ea0f24388790724247c890893042549922e7e82bcfd23a7ea1e388b70792bc5191b3fc21a1fc713cc90843cff42c3f49d1ae0f21142050b2422742544d8e23f44c9ee1e61d4a507712a2bc6a8a90c525c5189d0952644d9be1171566b8bd3bc3fc2bcab12e1fe4889319a35c1dca30ff1e6398858794751f0f71fa40c7989912e12e264df13a75a3208ea361ce8188d9467984d9de42c40cd50af1ce26c4491b10e42c0f2819de7f87fa1e23225428c4a89f1367f84aa360f2739be0fa37c7d176438990d23342bd0d07947429c6fa0616c3bc79903454eb08308b29c4f8539b211220c9911b24c46c953ec1f641c751d62264389918612a5093a1e63bc498a11b23ec8594a1f62647784f8d33648c9561fe0f67d9030893cc1ce3f8f21ce4c9190891327783c9be4884591f09e42c6d8310451dc2ac8113e2444a84591f0ee8c8a73f51103c92626c24ca911b0aa2a4798cd28c1b49911b17a4883f8548d64f84485b0a91c4950451521641f44a91b1c4539212ac2641dc4a87b1226f8f32424b8908591be1c454902097152398931862644da160831d4798ab1324e87187f98a1ac3e91f1d62263443a9e61e645cfd46427c5490d1021d45091929501)
(br 76
(br 136
(k 8 23 0x40c628ad13e7f8af1e62368b88596622e12a45ccf40c45cdb0890fe204d73f48388184099e45d0f10722e2dc6393a2066c86383693e36c4089523a20e818b34541045589123a295010ab0d730c204db4242544f903103474558638af36c1c4858fd43421c8e95a7d820889a3a46c488a510b42412a8a8ff14680881a325e85f9150d21a64f8498ca41c31cad1131cc6c84788711624c55a12079475030952bc1951b07f93e2ac8691b112519de21e0d622c6d97e1de4f89b1e62b48ca4a20643c2b4790e62bc40c1cd0927426c558c336435c48a360fe33c4091f21242c4aa262cc1d46690f0da2cca339c17a858610ea20e40828cd915c4a87790b20e2b46b04aa2a0ef45457a122e44e901224eb)
(k 9 23 0xeb21e3ec488f31171668e83ac799362250d20e7991d18e43426cdf24a3ec8d90f0fb41c136868b313a7588d8ab23e818629ce6088e8c13bc136609ee0b307427c450b91642cc3121a43c79891102112509fa2b43ec798ef2063dc878411ce3f4950e723a434a90f312323e2a45691b22e7f886a1e4941be418f324a43d0b20e0d22f4ef1ce09e20e4584088b156778519ce116798458611463187795227c598878ff20e8b82185e8ff3043887915681a3a17a13e928691563cc738ad3ec20cf70a321e41c8994a1824e9b220635440d1722643c86889a0e48c33d1d0fd0fd27c214951ae32c40d0f0d22b45784a90f46c3684aa3a7f8b70858854345490305712e6a8db15e758475032f413a33c579fe47c2bd1321e1fe8588b97a0c72ac1d51d1d645d0311d14640c75a0e6f8698ff07537c4891d12e12a2a4868a543c214eb0751828188e95e7988b88ba4a2dc6d91f0f32bc1845ca4616e5688188515e2f49f0db0ae528548910c220ccf3dd1908b04a9d62447b9fe1ee8b8a916622e4f851a0609d3fc7b8851222a4fd0c323a7d8758759061d44882d1463ec2e9b60e2284274b7236144608911b6778254db0db10436c810c748c54849923474304498a919647c7f96e136288488fb196364710b721e50a16182474498810d726c54871112274489ce1021021b45990d30448860a32182244fd0a32a4454718f726c2a47135423a48847a1e0ea508b70e25280883bd0b1042c91914223a35c890911ee4997a1264546289f1de35c4e95684861816a321862f8eb10e1041ae9191208217ce309f2bc21ca51092263dc418378822ac529360a51ee4da0e1d626cad0df08b0f234cc72362bc2f42250d3ac24c7984b0ba2050309538c40ca947415a20d1d11726c9108702528426c448821e45987b89e10e3584f9031665184b95a2263dca535501))
(br 82
(k 9 20 0xb917e4844849b112242688449171021c490a1e1363a9462144d8f707d10a548871120d23c8810fb1ee2dc0eca91b217283a42126344548711468786c8908d91844092e8e8838fb1fe3cc474d11ee40c6f9252840d94851d0ce35c928710f227c364892bc2845492524444c4d8908710a25c8908d2204668eb15e126508891227e85c82c8c21e49088f9031b21e44f9020e6214711211021086b8fd2261cc819071e63ac36c812a44749110b22621e3ccff1de12e2bd1d20e40c518878b33dc24c9b345190ff0871e4668439023f4334690d94741ae3c840a3a9083a90f1c421c8911d2365f8458751b28985788709d3fc42d13344224498fb0532323bc818f248827c599e63fc6790d11242c818d113641c154fb0733bca144443c812220bc6b04213c434cd0f724225d1d02fa423c8af08921e4385c9211023348e8d12fc51825c4397689828c8910a43c4088b12e2c88e890a4a11e868d110f21c7e8af05b976508ea23e0bb484d922e18e3bd0b0d124c14ca1152338888b71f628c7e88fa321667b8e708140c9f0d323a13e8887115245c2ad190673bc1748ea1648a122421164490908b0fa2c829903136688f708911c1aa448aa0c231846c591e63ac44a321b222c7908510e3886f89b10a2f43184396e1c4a10890cd42c818470aa18c3891920435c24c849421e4638cf17e46cfd0530724243c919102144910bd07110a8e9072a501)
(br 64
(k 9 22 0x1a20b73ac46cf30933bd191ee21a27c7b9b21828183fc9f43cc31ae3fc4f88716e224488b91a218255a2a2321b279a4212545468942242464a90a70a724c738489211825589513a12654868942464898893f40fd20d0b08734c558a94244241cc9d1a227c4b8a11526d83f49312a25c4f8ad404126598a715621241ca11d60fa12c3bd090aa3cc8c8418e621cd10759a2488479211092cc9189536439c16d09242548508a9404bd08f12525c4588f8bd29c5988705e9965087791921242c918ff254484ad0ff07310642459a2e40c9f115236484808d10ff2a4ab0790ef42c848429252f44f90324c12e929070932b42b4a11de1ee284b709095a5487b8c712e40c5f88732cdb0c71091cc2dd1b11f22c3ac84976126698569de1de1de27cfb4848183092e61824d2323e21c4488f236284598ad1012a43dc5388925c126508b312e29c45c9f484f310b12327c7f8799b62a45e8538e31b627cab2440e4388c509113e3582f0c212547c8d92315a49830c932dc22ca710314e549ce8e89086094e464344ad12142417290885a124649709140436c1d43e87910e6892110b304404f32743f48a8398b91643c8d111250808890a2a0e4308892a4d508b887a4634c7593e2548d91f075926334848b91225686288b93e24447a4a1222b448c932122548088493e0926995613e2e48b11d11b254d90f311f0ce8e88a8bf3fc818908732064881249517e7594e0911a41ad1917e344909132021d63fcd90c30ff244348f210e3f44f9254249d09515a2123545393a44883845912124348248ce1124e86a85320e36c778f21fa334759a213e23c66a121de1ccad28511)
(br 58
(br 136
(k 8 22 0x15627cb916e4643883907117a0e23544d8ab13e5c9de15614e2744d89f2e44906123e6f819e578552162745997211e309ce1b2274f309b12627c690b90933ac5e86d89f16e2f4ef4240e24e8a313e184fb1fa11b1048c83909315640c27c6a8f3144b906213e1fa4e8851a422c47a2612627461092608458d90c228c49a0213a3fc8488b92327c24cad09d2ac5389184393a4d91323a6884789f1a229c4349d0438cd2129190122c23c539e6364790a310124c4d8a722647c5691212133c24c4e8621265e9130ab1368589098a19e4645589329c24c919131568f84e8a723e868449194049110d17a41c6a88b9262cc37c799a236c6787b08fa0e404484894742dc538a31044049f0ef26c3bc7e90b2b4a1)
(k 9 28 0x23222630c6122636d19304084290c10e4304691171641b68c8620f2208608a21829082b5151be3dc8d92120e214d11150c13dc838eb1f64852508b14624c4f8854041b6345191c41e50d060a32404890c313e36c8992121a508559b218639d091210c14648092240c4244f8d921a1c441c5189f4043488489f34448c404a7224304448f210624c4386185534c3890b1de23c4549b28426c77847a1237c609012441c43c8349222247984489140436c23cef20e40c7b8911e660a325e83889b0c53047d85b8f21728390b1073641e5190ad44c27d0112511e242568a720226c890b313e26c51a120ef4848791b3442ac538890850ba0fc838f315a4983885128c15a4790b3644249f47c2ac464ad08c97a36c7794623228c6094e0e24f86c93618229c8490315622a569a29184047189f3047b88f18e2e48484488f15a908d90af2464d8849213bc38c639a22424244d9010d28684288f1c4a101ca1646437c8391526c4648490131442cdb1191863cc712451d079212244808d109f284818892327e848c8d8490b24948e9821823c8858b9244244691151842e48485917a38830842c2113a0e4c10d28c8fd0a31568684885993a1e4868ad40448c569122120e620c9d10a13a458890690f2224930391124d842a262461a4913443048584487713e2cd011a226c7794217240c8f9250308690e21e51d3bc26c81826cf72851521a21a42d191131363dc7e9a21362b44e8d141c1663444f94245c4d8ad13a1a622c6b89b126919e615a26c4ea120a11cc6188740448c91484d5))
(br 52
(k 9 20 0x1824647188c9d623279860a1a1e63dcd90f71fe5486091b15a7d88694221a9081ecfb0ee33c55a1213610e1f45c93a20c2749309334426c8507915a1264e87790b1f63cc899824f84e8248f21ce8492a0d6434738c523e3cc928ab2441364289f15a13e3cc598f23643649517436c3bccf16e4342dc4110d30c5688a8ef1f64344510b26ca14443644a8ab13613691887982156388a711927c254790d30f726c7790924445c4d89f2a41c69090d14e5097a10925c558a70ab2748c841952152428418911823cc9307b97625c569720a920c4b8499225088886109a27487354454fb22e40c2dcef0ff39c758f312a8886097a3dc6785ca3217a12e5b889a4a38c668cf36443c799213444942dc2b0f6354388d715a84837c912363042285e8453cc2c8d721e3550d0951361ecfd22426c918b315e3440be928af2248f84392329c224ad08323e558428c127c29c418f217224636c2e517214214890ef1a23c9261fe19c248650f24248692a0c20be4d9211f63543ac9709739c25d0309b3bca902f89b18a43cdb12a27c484a91c61562a469919136689221de1b45c8598d10da224f309e39c7d8a91ee0d517c538ef484485092851d)
(br 106
(k 9 22 0xe30f23fc368fb20610a8d8379231c48390b08743c1c488909126484ad0a312629c898971f418c378930ad21c1e49f47c791e51b07947c2142106b0a42a82c8791f4164310590e448c5107d12428c4d89f1941f4428c20611f44289b226368428428fe42c713042150111f1ce40c4986110e4e8878850971262144fa3e0fa13627c8514e4945d0931161c46509708f2146111309b48c4b8da0e225c4988f2b448c4d87d0f62ac4f8a745c2124385793e24c9d34421c3d92314e24a4e87b92e1363785d9260c621c4ba3e2225691221a4444944346313e5c85c9110c21983ca1e1252e4290b90d741c6091615627c4909f1262c82c8794043f4318bd10e1ec890931b6164618772061365e91705d21d0924427c558930710aa22424c793ac168344b91048988a9220c2244689fe0e22acd70d11cc40c2ad091264d88e8391fa0e68a9090c29081088312e24c3083d91220e44c9b4643f4b32a42a4359252160f62e8618ae3bc3dc889212dc434174ef24c1223449341c3ac44cf31be40c778fd1ee4383b8b322e808778d1222222879152023fc8b97a2024848b89314e2149f04b9152423e8719061661ac808f222e3447e85124a3b84893e16e2a47147ca1)
(br 46
(k 9 19 0x18a36c315212060728f85b94e1b63182183911729c3593e15227c22cdb14e3782845b8d648427ca73cc27c5386283c94e3d9ce122314688a92ac18a29cb91224244047921c15a214488a11ac4a9861421e4909190a12b4428951190a2488908a13bc2851704a891144a933c22c27c5590a2423e8819861864b8919066c89185c9220b2428688ef20e38c790d10f28088d87d3645686d05925427c6788b1b62dc3c9424984b83bc9320e5083e92a12a388498c31e42e4509360f2124870d90420bc3c8a121424c8a9223085587b11e1e44288b12514e4048f8db28423c6c8791ce2ac8c8b907922a9193e1de29c4a88da424885c87d0f21b6508910c32541cc5994e4382e491123304508290b913e2cc7915649a22049284285090ca23e444608f24641f468a0212e6c8689190a11e471049232424444d908f1644046125438c7f8ab0e210b21c498fa23247a460f21de6c9152164045b89b0791a28c90a1ae4541ad091fe22a27c6c8a25480c9130b21e419e88a0639c24885a122a43ec73a4222280861244bd)
(k 9 21 0x12a1f4428791163045c8a11121b63ac2ac739720fa2f89b24c35c49a4a17222419c569262acc320e11217e6190715a8986c8551071e42ac7107d2242b428c550fa2ec839a217e8086b8db14e092739724387d8c312636c558e71d641c2ec448a1424808f613a3fc274790e711e3fcd915623e2b4388a12e49f1170931f4668650da1e42844f88f1369188512a7984389288930c8f8838fb27c18ccf07b4240f2659261de424ab244434478578a311d29cc10d103946428c918921a22c8688932163c8fa0f20f21651f4240b249a0212611625c4989b1f63e853a1e0fa8391322e1b4d91e638a463ec8790b09744c26d1b09f1362884936430448cab16444c2ca1213e808578f214626c164971fe1de4f9a24288c8388390a2104c10c112414449a1221623a4989f0f63c8719030721168d90b07d48c898918711248487936417c8484921e404592542bc8884ba422420f65f94e22e4d88f873a423ec9512142425cdb07d12e424f706f12a1ed130c10ef20e4d90912a918889234048908f0ab32c3d871a0e1f621465a021566f8f30890e2112424928b21121487787210e2483e8730f61dd1930433c358930c22251107b0ff1c64f8931e49111d05993e8890109f0e421a5b8b216e44814d112023186093620620e49889136848449130f23dd0b109136778608292062223186b21a46c254d308713e2a8849de24a4d9a21c6224398389224247b8d7136909421d63bc8c92120e1de0e5090c238c4848091915627cd72261b20e4ff0a10f61082f90f04fa426b8a22263bc838a326c1c49092522a404912a4bd)))))))))
(br 126
(br 104
(br 88
(k 7 15 0x4547d1a43c8c918a75875a0e759171c6354828f72bc26c349fe1461a44d83e8aa4485d8df2063ec798e30d28e8509112061c63c86933448c2eceb13628c57a3220e3ac8f85b10a40ca908b0de254398a914e27c28c9d42419a3fc8e87f37c538ef2365584245792a2848385e8a11ee4484a89f2142a4518a723419c7b915274db)
(br 70
(k 8 20 0x19e8d81904e0d42885f21e2a4e30549c67b91109f3042a47b05c8850b27190915234c6491922240d230db1ee448818e32741226791d1ae43c1e5071fe19e24c838ce19e7b8d308395244c4a8d31364488e881274274908bb1c6919be09f0ea404459031026784585f48c4343d903222204db12310c1ecd312309f33c668a21464484093a0854243e8910a226c3481eca72e4d5103136274c13cc23a2e46b2261f41f4ff11220e2c8fb0cf35c29c810c714e24c9d3bc4648091117642439848c9f21a21a929061763d83c9460e64586994e0ea3343351b23ceb)
(br 64
(k 8 20 0x4e8a32f45c9090a333c8186795e11e2ac9338c2bc5191f354649170ff0c92b45383a8911ae5585195e14e349de22224c4e8af0e328cdb11d0db41438c6b97a325250a311d2dc6a8db17635c7b9421561566b8b919e24428c5ca2613a2c849a0a15e2490103e873172899011ae648ff0578ae1fe284d54642bc538ab1a42ac80888946449be1822845388913a7988c8cf09d146244d50db156254928a73fc668799111b6698fb0ad13a244c909315e2ac518a71425e9d615a2125388494232485)
(br 106
(k 7 12 0x4295627c9112622e46ca70ab1f45924c491921e48490327424c1c49d15e21453a3e1564484889193e2bc4e84e94e4784388b93a09a20c778fa29ca311f11910a5c8ab0820ce4882485f24c464868d2126439032a42dc4383a8fa14e3d8691260a724c9105527ca1)
(k 9 23 0x4648f90311713a1f4930872bc2dca107f8f612a3fc4589b1125b88391724c5c8d20539c63fc690690c26f88f9de10e289560a243414e8d851172172678c713a498ff0868d20d28f9190725b844cdb11f24c8088719e3d82f88f1de0b42e8a70df2dc6b8db2ad1111505133c7f833c9190708a0f2858498922e84988b15c47c7191923c3989291946cb705499e41c608ff1a436c2dcdf0a138c798cf1ec2543088b1222246d8fb089093334451de55a0a0ba40434848c6919a3fc558a144c3cd1f1f615e4244d8ff22e0d28f8a717e0ba38d1311714443c2e8df36c42c6d91705e37c210953ed0501a8d2152214433bc1a62490f10d36c668ef1143cc6f8ef0e42e47f8ab19e114608a713a7593e23e1522ac2a44e99e13a3b8559d62062a48c90e15a29c54a3e8e85388b36c29c5587f16e2a44248f1122164da2211e29c6d90a16e1528e8eb28420c304a724a47c444ef0f335c718771424f8548ad08926c20c888a71de4f82a4b7285051d4244e320e43c8b8ab21a46c790791841e4711fe10b19e38c7b86b2063c8492024e8508ea2141e4488a11a41e4290af0ff3ac478559be12677838c9b454798f71111ee4e84e99e404890348ab2363fc4492a284498518ab0ea41ccd10a2451f09b1d60240c8291fe29c8b84188921e348488831e41e4871ee0e483a461222745087f23e1e4478a709d28c5911b0d2194478ab22e3fc6789d0951422751d06909a20d0d46436c224ef1d63dc1a4449761d44883993a215092f410629c478b923e224499233dc1127da2649411e42c3499e23e3d87d91348c449e626c5785689b20e27cff0911fe22443c9b11535c35c8f0ad15e3fc6b93a6f82447f89b37c48cd31ae23c8d89d474244538a91362bc6389d08f1447f84e89310e8383fc9d17c26c893bc24c26c4f90a2243dc9d0fa2323a84e9221765488b08928c2368c83d91b1ac8f3acc9)))))
(br 100
(br 86
(k 7 21 0x8215237c29cdb1f648c838b348418e678b91fe2248aa1a16c918fb18e2244e85f1fe6f8b320e40822c8110b11646c7d885152908413dc46c274931162244d9de0458a3464929023fceb08b1d64844851d1fe2882f84321a2cc474511fe2247105992514e4084921a0e28488498e1465c8ff39c1d65c8fb11529c8984287320677a221061f64f88d90b24c458b30e726c53a0205f3dc778eb1ce35c1e85521e40c29c468fa1b63ac7da3a424c1)
(br 98
(k 8 16 0x20420e4e92510727c348891627784ea3a24a27c274519e6434265031026b8779520ee2a4658b113a28c818779260ff1ec348b13cc4d9b6619466b89f12224c20505222123274588a31528984e9360ee3bc2e49f2bc2444989d1528e85489b1122744c9fe0f21242f91e6f8435111361363c8d720224a23a45a4215227c7d11d13a24cb91031ee578b139c166818db0c21668b8ef1011c4124b10b316224c5789d2044548b3ac23c4d83f9662bc484869462a475)
(k 9 22 0xfb0810b2849111f4093164678a53bc3ac659be36c23c329f613483a322420e74248f0b23347f90b1090fa9185f0d68685188b10e3884249d4041ac8090b18e3547f87108f1f68c8494529963e8ee21a2320b2308911020a4928608821f4cb0af1c48090619e0e2808529961ac4e84f89d1022a47d08710120c578821322742149f0e22c83b8a907d27c388a31942945188893e2750d07d2420fa3dd1923a17a2c91e6b8454650d71c41ac858710828081528b8bd4341fcd70850ea2388f32c2743f88697636c3cc9310d2c41ce86a161de35d011649b01943ea122bc8e9ce07344c2f891136454639072024746683d9ae21a404a537c1c4328a50fa454db12521a0fa218712022ecef08689b0bc299e65387d10e2dc698ff1aa658f3121102898cd23213a6b824ccb3ac24d0708fa4a7384d91f43424c4e923102434f711d19a35c52a023ec1a68c8679ae479120fa1d6328db0650a7154409ce0fa3cd010db1e626847d1920234c8e8eb1c40e20e8388eb41c7382f0db2323b85910d1d639c8e8ca7b82a8829d61fc408fb1ce4496618e1164e8a321a40c33cb30d72044981784129c1666b89f15e274f70d733440448880873274404a717611e22c8094a1764f9de111274528819211de5384c90224245c5d9461864f9be09314481828a221161142c85124a40c3104213a115010cd1042247109d24424c518ef204eb0638be1322bc8d92314a2744f8334842490f0a71211844499a21e5187b90214627c710771662049139cb9)))
(br 106
(br 80
(k 8 20 0x8c90124c918839025c85f0a31ec1728c9d61192044991f454204498872a448c455190ea208b106b9192e47d8ef1d68885383290224c691191521844551113e1c61ecb11154841ec5107740427d0711f1265999a0a30a348c431fe4448585892323e35ceb24208e1a88386914422c7b8f60ea24cb31f41d41450106a1265984da2a2c51d0bd1fe204498a90d24448911d0891263e84789912642c459721123498223a23a4847d2742a4808590f22225c8891de48824d212224048b825072184448718934642e4a71623dca5)
(k 9 22 0x20c3c89b0a20ca2f4388831de26d1109d484829171011011641250d0592023c8398521661c83c8ca14a2343987587327430a32608888d22c8750e22942687d13a1a43c8b303213c8c8468e633442a1217e21a608609ae3bc26c2690b1de1c50109b1dc184608ef23c23a3891b09a4845290904d404b3264246434832223048c88f1de202658a72044342cc418a7232388351091042c83884da323ad1b0e30ca106388b31e429c889ee5484c8a522a24c57845ca314e23c404991dc0be908c61191848aa1a0ee278518991643cc264e32323ec889230bf2328688b9d64585587914a4145188293259875875a2229c29cf315e24c8088f90739c126539c6222294809ee0aa22d2127c1326786b14e2024284c8851fc4848d10129415e7b9021568c84f8a515e28c7b87f14e8f8458a715627c51a2a1222ac5190123a718408f313e499de1d613c3ec7907937c338499ee21a424f31c63bc22a2f89f146909032a4b910d17e1328c8fb07d3bc28d010b217c358a9048a024349b05910d0b23e91e0e22ac8094e588319031663cc638458c7166808db232126608808b21721648c93242427459842c872ac3bc990ab122498f32f4294778a31012ac22c992061568d8590ab2f48f81491f0aa59a1a0b215626cbd2c444c9191f0a31b65285193a24c589021ee2222ad091663bc4d8828779363c84da36156589032a489))
(br 102
(k 9 30 0x808ab2044a82ad012444044091a0f24347d86787b11a21a4f8ab2e43085989117227c46a0220a06e48892888809120891568097a0b3244518ab1362e8488ea0552360a42c879222204598418933bd0129414e2b5110c241c2b48124a474528bd1123480ba2346b99e444798469ce27cb90a21d45e8a50a31222e452a0236c454690b91ce448398861050d227c8e87517a444528db34c550b90d22448b4840ea174468ff14a488fb10d3ac48c8e9c60ba5c82951d20a7785e9b615a34a32202172558449360d24a8810b928c244a51c443435c8691744439d211ee36c798ef0ff38c448bd11f2223fc5e888a1a918778e31be2245e90d1b68a8558f317a75855a4a10d37c8d88d9c61726b8eb4645293224614a738d70e741c13e10a71a421ce8b8f721a0a24c97209f2e4ef07797a2950110736c144808f715a3ec24c8f91b204204e70a312a388738e30e6215210a51367791284837c6ba228890d19e24c6b8ab17a7b9071f63cc13ce711112639c5597211113cdb0b938c778618db14a33c778bd16e41c4389f46426c4a89911e234448931de0388e84fa221c626cbd4043cc444b92324051507d10e2246b87f0a21c4408ef09b14a27c49a021841301a4845187b8ab1e624c518558b336c32c518db202484e30711462ace74241885b2365481742246914e4982707e1022586189315c858408de111204511fe39c2047b05d246212408511663ac838848d21ecbd1190eb2f48704791248c6b9071d6464990990514447593e11f32c599071ee38c29c27ce742477849a323ac6d901294a104c8e226c3b90109f1164448e8871365083387f2461042c83389b23a3885f15218a3b9961ce464758591e62a47191e1564447187721a0fe1dccb11123c7d0591024344d8868fe39c1542d863484890e31de4941e4ab29cb1)
(br 96
(br 57
(k 7 22 0x33c6d82c9ce27c8098e1b66b85c8a523a799161233cc7f98e47c8b90b0c73ec839130f336c5885e8ea23e24ce31051b6739a619d092421fc45c778cb1e62162c4db19e5782bce32163fc5588e9e62f45888599641438cdb1a615e7387f46c2026386719627442c8909d30c2dcc510935c4988489533c44c4a9c618a6d8b12367581a6202738eb1b611e7d8690f320c26ccb31c1066389b2323fce310c8d86109e2bd03)
(br 129
(k 7 17 0x1562445789d21c4f89317e434358cb1192cc538349361a64842d8af47c24c6d94a2c4f30cf2021ae27d111e617213e8c9a62244c8248af13a4184c9561624d9de20230c3fc6313216c24c6b0691ec2644f88f1263fcb309f1261ec439567385c85799620c30c5ea021ae3585e8f62227389911936c1ec8913618e264b305399e498538c72aceb0990ee29c4787b1061262649b0793fc2bc4d86d90624d190bd1de558568ab2cce3)
(br 48
(k 6 11 0x3dc839b61e631d190db3ec2e5010bf17a31c808b338d1910616c3b8692361068f9113bc2e49289b2326b88089339d15)
(br 30
(k 6 23 0x2223bc5b91720a42c32cd718a3cc3ace70439de45ccf0931121d4588e336c8491510f1b618a4943b9c61c6798778bd1b667916488431a60dc638f70b11de36c889051fe39c8a8431d60dc638f746c90867)
(k 9 24 0x1ae2227d92324a41c8f9131724042cc7d8fe1161ee3f8d73bc2227b8cf2023bcc715e43c112888fb113404d3111202122558a50d32e4444ff15e1666b90f2127386186511e15c15d01172314678ab3ac0a2488a50d21d4468b110d264848091121125e89521e7982f4449221f41483a8f21745c82291a494528b10d22548790938c24c4c8b920421c4d8a52264042cc9117e32c3fccf13a09b38cc704d98e4585b09b1e644c638299230b20e4528a118e264449c63f82cc5098619e3e8c71fe2948d8871127381e49319633c3491f1420f2739011e627448a1e0fa21c6189b11f1f631430d013cc38d130e7294d30bd0794848f8a11ce404d70810d2264529052021ee38c528ab166699720d21e4448b30fb18626c7f9e618a6d81e5210b622c6d9ae8881a4790d318632c5597238c1e4db1111724c87f9112242443c97a1fe294e73bd1508f9961962685b04d9b63b84c9231967186b8870fa26c658913cc498a10f31b633c758ef0ea1022349305097a4344a88121e494e30879de4344c8499b631d150e322a5889e8c814a30c5e9d63bccb08914e24c588e31fe6988b87f9de678698cf1c62e4828ff2266282c48b90732d0f0ef22e43c599ce21a3bc8d8d30c446c46ce70e330c39cf31fc19c798808fe3ac7189517a0ba599ae0a51623bc5b8c51863cc222778bd1c6678ce1963fc2c89917238c679ce1ce21a33cf70ef21a404718e735c7f2122bc638d321e278469c62e4678ef0d23ec888cb08b0a135c3cccb244588fe0c41de2e42c8891321a47f10c0f820e719221226b8b1086878e706e13c698f70b68a82bc4997a1228287515a2844a82f8951de44c990fa2044688294a0ab464848812428e87787d23219435d0d15a28489a2222a38cb136c2b)))))
(br 94
(k 9 19 0x1c635c474b31f60ca18c3991221a6f8448449c612a4085191332d131a61c6858cb1e62065f84a98675851899166678448448b32644d8ab0811124a852889902454738871c4d710b22e17e7987f09939c3dc870f33bc2ac4c98608b294cf245010a51a42b1324344484892a1940c8808e60e62786b89b1962cc0f61dc911de1ac51a025d82b8891ae2446790a1f609d244d717e3bc69090a0235c4c88f1252548142453810e448d34044c82cc5f9122650d09113236c6fa3223226459869a0235c5389a1323284c8912542244a8d716629c32902425110892121dc538bf0992543290724238c1c44ca32164164849023c83ec929ce44c8386d88689332cf30db29c36cb30f346430c7d9be12a464ef0ef0ee31ceb03b0ce3ac5989935c47c5d8db22a29c5982a9ae14a6f8eb44413a1a84314a2cc3d88c8931ae2448e8ff484759c6136224425072323ac1fc778c338d0128416c46419444a126b87b8ce0ce718719ce119142849b623a6f88c8e3102284738eb1e42248c8b71361f66d8559ae29c5f875a028888491133c3dc658c319e40419cf31ce0ce3c833a361ae26c488f72367187ba120d72248a8a136d212a4196758f312a284424c72322461ec759c6242424778ab0af4648910d12a22e8c8410bf0d42c8839423ac26c559126d81ec71a32222508558ef2263fc92912142539be1122645789b20e3ac808a939cb1)
(k 9 21 0xab04888912a848790c24841d46d8512a51d0ab2e42a50105c8cf1212ac508b71268e8ba2320a2174144672a4245091de6b87b10e3ec778930df1fe4247791333c558778871567b83491334c3dc8e89139c90972404144598ea0d22444a9210ea2a48905c91d1443a84986934c17c5d09535ca14442ac2cc2c92215633c49972484445190691e4126464910770f2184378691122ac38972228389211742447502ca32246908750bb424a106f0ea05a124930b927c2cc7395654a0a11624c4650509324434c438ab1be33d010e72dc1e4db1052022dd2111d10524c7390128434c30c7f9be1be24ca90fb36c3cc8f0df1fe598448f344c1dc448693bc2a4569ae8890210117c4f81908607930c5f8d320a598f71f63ac888444511be778c709f35c44844843a3212621463966112889e61122425c9111661112ccff0873ace712322a424838b30912128c8509d62a4db10710139c6388c9b635c889560df244898fb1ee3cc44d111c636c7388d84b1e639c3588b15638d1d1193ac444808ab35c1ee889fe22247ca333c990638ff3ac2ad2311f38c8781a8d30ee7b8759de4441c63ad2310c3ad1507f9c63d875a0e10927c758a31362acdb07b11508118e3da320f67190137c3ec7792502c867122909be1e63bd090db464414eb059132719120fa494438812460f27f9011222bc888eb39cb1)))))))
(br 128
(br 106
(br 78
(k 7 16 0x35c658871421de6f8911661ee7d86586987e1342d8a10d73dcff0ad1ee8987f8ef2266c86f9361368486b8ff1ee5284d81e47d40c27c558890fa6b8268a31367f87d9b2102528730ad24c18c3a881162509c612132c7f8711323645f8b314e22a448ad04d95a3644b8814242dc438811625088e893294e7063906106818e711f26c26c7d09b2cc2cc449421466c81f8670fe2cc3249732c1cc4d89f2b4f3)
(br 86
(k 7 17 0x818be7791921e29c40ce70a73ec235130e713284832cef1262cc24ce7212236898fa1de1bc638e611a2645089330c2ac418a7126224910bb1b224c9b0d91de242508779327f88d88d88940c3c88b14e13227cc710514e488539ee79839d1721a24228cd108b132368519021368189f0990be224930992cc46c7b8a3284e3)
(br 119
(k 8 18 0xc31062ac4495627c538a1136134439a624226c498850a11cc3f89110c37c4d87f1e421c3c8438318f25088d04f2944c84393e8187192e14a37c4b8ce09720c698730fe48c2943352311224458936162498438b12ac2946b8498e33444d8ab10e4f82e52126418c4b8bd2851b0c7079454668528cd4641421dc88a365c8639920924b87986710a6c8d322c22c2149f12e23448848c509724d86c92516426c438b111a294790a11624985091213e45c5c8a526435ca70b1112364468a52acf70c315623431c45932334588738d127c42ca510325d0f0e3087134208791a22fc224588be17a1b4448cd1942e4a707910e3448311f26ca3)
(k 9 21 0xfb14a26440c9f0a53445f86994e26c294b314613e334a1089204838630ee2f4a10b927c498918ff2644689109724632c6994e2c422c4694a11a5586c8791422648b93609340c828ab2421f64f84f9fe17226d1708d1366884f94e20645c4c84f0b2509be7b844c9b11a24a4b88b94612e5885e95622a43c6f92112e5388189927c27c91861932112558a313629cd908107d1dc8192219a13e8194a2465981ccb114e1f444c9f0cd294424b321417e918df23a0e626d070c342c42c8e94a186599260ee46c0b28d8992f4528790c61be41c9096612620c810ff28ca138c27c9084da3e37c484931150f24285388517a24c8b0990d324c428891be488318671164b88f8df28419e4f8a11be47c2149712623e4688f91d14252a361362c42e49f089192538a508293e2f4449427b88b46c4b8df22a2047b91f11a13c29c4fa2e1643186d13614e5e9b213625c4382f0a71bc498528930fc2785f0a51664642d89333c26c26cb1166264cb085234494538bd3650909923e244468d11361364f841a461365884d92610617ca509b097264529660cf20c1a942818268a10a11be6686d10a22e5e81ea322342844294e519e60aa14e2ac26c930a7244204489be10a4f8449233fc24c2b94a2850d10341c4b8848970cf31c33cd31b20c717e0ea2a1fe204f709b40c454678ff27c1e4489be12e2cc8aa3e14216a3a0b934c224b712e1fc859070828788a8f7242474225090ab364408a11465e86b8a11021428e87f0a126c2e49110b2941943f8f2122388ba14e27c498539221a24b88189f18e3447f09709743c670b31e42e42848b9c6224689ee17a1923f88a93e4d8fa1463dc3f83f8794348189f0b337c21c6ba1e0794344d26425c21c990990f24d855a262464588791528c22ca51b43445391723e25c518869322ac2ac4593e14e2e52105f156244bd234e7))))
(br 108
(br 82
(k 6 13 0x8b14668868879112418fa2244691d10e25c8a9ae1064f8928779be13a88915083414838a310a5c8ef2ec6b8c314638c838df0b72ac4c9360ca5784f840a3a414a109f09f13a928df08b344214bd089444a7)
(br 76
(k 6 14 0xee1744e90d3143144108d21a6588e89d194212389c61c645c6b88d0872f47790d22438c38cc321224c5592a1fe20a448e324a5082f95a09f4745e9362162b48e8a10ee26caf)
(k 9 27 0x24a27c51887444cf27c908af11637c879131122548f8a313a13e4390242c5482e8799027f815e43845a3a408450ae1742046311d1bc4d8408f67384b8a31d40f31d44ea3a27c9307507522c494568651c64b8a311d0ea22c9d0721444745783c93a2b44544495229d1108e9024f84b90626cb711122e1f439cd7066a222888a9f60e74448d90e16e45c438f348c21c79a1616e4748787d1f61e646c368950e2439fe1ae23a444f30a34347f83891b21c7d93e19a18a798fb24c4647392323e2bc3e8811ae3ec8599e1d639c858f319e3a91a0894444a85191b22226c5491a11a22815a3286f474878ea55837d1d09f45c4489292e2bc3a86f9560ca4343d92a24c2ad2111110238ca910326cc30bf0e22424291f0e328c1f49b07129c2bc7507b2363ec8990b1820e446d1107d1c4950a32ac4940bc43936448358711c622226c8911d29c4444d8fa54846895123106519020aa13c2081148921c4d92504f2bc9d2f410205d204b70c124c22ccf13e8e9422262745592122a24c8684e95e2b42f43bc9d07918ca709d15e368538ee13629c4e87715a1b48d10d136136538c325418c4a8850bb2243bc7725c29c4d8ad12e12e4a89d22c2344a92315a2463e89190e274274ab27c25c3ec9f12613e25cad11a29c3fc9d45c4948f8af0832749190212627c5584d8f641c8a8a711d1d64544092e549921c648c26c8d08b25c8f83d89325437c9f10209f15e1f4e31724e88691f20e3eca909514e2741e88519a26c4b8319527b84084f91a1024484f8632a4214950f213e4e9d60b927c4d84f9a225c26c6889d22c22ca90cf0de4944691215238ca70392461b4953cc2a44b89d1d413a908d110a1dc8e89f1112543dc4ea3e2043ad2508912e454a939c1444f84f88a1d44a89328505)))
(br 104
(br 88
(k 7 15 0x6687d14a1367786f852a3a7d9131cc5920c5389524a1ac3e9c61f65787d8ef08e7b87187d43432c889fe1e626c6987f9de6283784f9e626c5388d92641c19cff0f348c434cb0f328ceb11d09313628ceb242146848df09b1e624c868ff1d618ccd0eb2bc3cc6f90915e7ba3e15e29c41c930af1545289b24a1524b8398bd3fce7)
(br 82
(k 7 17 0x15224c5b87311628c598ff13642c37c5190b1527d99a27c3b89b1463ec4b91b206474498af1667182a91b10a40c498af12e10a25c2a8df11a28ccf3ac20c818eb13638c458af20e24c1cc7f8eb212429de20e494519111e62066b82dc7737c3fc679d64083d88298222c6b89b10228ce7)
(br 115
(k 8 19 0x136918490b24e86492a0fa424710870fa1c84a85d1112064e843a4622a568711442b44aa0a12a10e4e97a0fa548438a912a3688482d035a465e9052141ec6783e9263c83d84a89f214438791262282a47d92e2164f92309f2143c838d0b24c35c398a91fe458ea24a21c3a8932242544e85787d2124987993e28c4747f8d72dc254bd20417a12d0919244c2f8871090c6214549fe13e29cb910d1cc2745c91d1fe88839a0a13e3e91a0839125e82e926126414811fe19e1fe438bd22a2a51d0bd23491)
(k 9 17 0xff09546c4083da4a2343043d93e0f664867a0e19a15e649051ae234438579262264f86789f0cf2bc518488cd15e499f615229c2a44b90a12e4f8cf09d2cc659fe6f82148d2327f89d0de2241ed2511a5e8538ea12a2344b8751466782443e89519a5e87511a2e85181ec752145788d27c2cc4749f1122745188d2042bc6689b166499022f44692513e24646c928d72dc40c7b0a71668384b8b61963b84595a0fa2e44b90a24cc938c2545189342c2c88908921c27c539fe0d61548d9111469197a2b43fc499022a44b84b8a90a944c7b8950af24c2bcad0ad152234388b310a4f9921923fc888930c93144a8bd09f1c42f48d1111be2346589729c29ca333ceb0cf0750b747c3188d15e8e82e8750ee19a428af4141d44748d13a2e42ea22146408418a713a28cbd08111d2f42b5050d3206428ff1bc2dc6785e9fe2745c90e16e146428e315e4f83e87320a17a6689b02f2bc38c9f24c21c4e85692e1dc34ca717a27c4985392513e48d110569d625c9b08122257841c7d10325c448b9214c93bc08529c4e97a17a26c828a723429c7509b1140b432c8d21c4243c8b91663ac5d0b720426c538bd13a254628539254442a50511f16632c7592e214c909112e28c9188d0b312e5699e0ad4748288d0e61023e8599364983acbd09a2048291d0cd1223ec4d87d24c20c498b62364641ca220721242ca46246274b927cf3))))
(br 102
(k 9 26 0x26c7b09733c5286993e22248c5288920e4287f8ba136338ab19612209135d230e61422c50d1521ae3fc8108117c2043c8b11923685187f942254cf0a91023d87f8a941c26c518a119e4485798e1925c84896613627c971232364988594a798ad04a9ae1a6548a10ff4542f4c717220e28c56902093324508a333c4942ecd71464488d96215a28c188f719641c458af25c214448931361365b94a7781ec812042b9072324948e8598f6324cf0931743184b8b320e33c6f0ea10277877882912204649860cf25c508a33fc46c858751421445488121c25424d0315233c8d0751de3cc9f09709f1ae6489b1525b87789b1fe284678b3294324548b92ac25c4485194226cb109f1022c4838b30d32ac529226f82a4818770423fc7b12e2845789310d0bd2bc4b89309127c4344b8af13e3bd1b214214598a50e24548e8388a141c350a507b10a8d8ba2c45585790514215e5884b9563fccb07f9962fc8d89f12e1625789212a2c43d83d9262bc2bc3249f16232c8519c26c498cf1421025789f156152528509626f88689f10519c214f712e1523f85b12137c8e8cb07928424c4f89b15225446a12152285150a513627c46a4a1622f4af3cc2f43a820902142548b128c2845488119224c5589f136569c621a1120ec2244f2f42e8c90270763a85488a1062c88d11f0894341d9072042f424ca914231852897152368448ee12626c26cb714a1428385c9467785190b1de1265b85b95221a3d852a0e1127984da2245822d0d1de2a4468b32224a8498a11de4949f0bd0b62e4408770f63cc6583d9260f222c4aa2214a24c8909f11232c4991121a8d98e0ab3248284f8ee2848895a12647c2e91114228cb10a309119c778b30b31e46389f0d32541e4868621222c51d09b0ef294508b110227cf72364282d83c91110c5683bc7907c2a89f40ceb)
(br 100
(br 115
(k 8 16 0x93226454ad25c4247909714e9084b96612e4a8598770fe5e8628ad05a1545291622a4d94e2944e8990992423f8889261165684c96614e2cc2f83d95a2549707926d1d0a712625c29c4909d12e1a87109744425c9b0b313624cad4341fc5392113215a4b88a936295250a70e617c528eb13643426c990f713a3acb909b2cc9f0538b344c13c2095a26c2b47911335c7783588b4845295e08944c27cb91ee2cc1aca71de1de628538df2a417c45925112908819364388689b14a3ac314af24a3fcb1)
(k 9 21 0xc307b2368188d89a19c5588b0a913a22c5399612e4c83a88d1162d85589f1dc25c5989f11a29c55a22132234af09d10e22c5489194e14e34c8d0a733c2cc438a717a4a88194a0f64b84695e2c435c5893624cf307107d3cc4c91b2344e89721a414cb0991942750708891a2643298a10e16e6b94e14e588414cb0970f26b9121064f834ccb0ab35c41c6b88926421cf32e434c589361361cc698a9222494953bc13e40c859ae45c4d8b318a1ae7d92508909f1ae3e8a517226c579de1e624232c829de454879fe4288e8bd1e621c8a9252160fa828b108719e25c859061262344e88b15262824d1d2543bc928819724489f0bd18a2c49b1032cc10a8289f0c225c314a90974748a889887222818819e6206448b335ceb09717212625c8e8af13e7589b1523fcad04f89715e13e5589b2e43ec7f90615613221d1d19e1dc408ff32c3bc4d8868da31c4fa2e0da1dc2c4ef1364484086d1de7988f90310a0b640c4289b3bc4992a13e14a47c3ba2245c7f888a2a0d64d8204870a54852511f2223dc951210cb2743f8ab474d704ea3e214498cb15e2950509508e9d64b8831261dc4c86513662821d0712e26c528eb2a424c20cb705b2bc4f90f0410d62549709926c26cab09f3ecad1051260fa888af0b73dc8185689b3cc17d1d0fb42ca737c2a432c9d11a1964585e8834542a49b0cb29c2a49712a12a22c3dc991dc2644d85b1122344b8954341f48391b27c0dc42c6b8961d616825cd71042a8468be12a25c7d0e615a4da062061dc4c8972cc40c3b89716237ca509912e2b42cca507d15a4f90921422a528350e61d65689b24ce3))
(br 96
(br 111
(k 7 14 0x4651d1ac9f2e48c90e122618b7214418ab0f2245051d425c5b88c93e0ea438631568889089097227c8d09712a29cb11050ea2c45c8b321a44827c5124c122498b71862ac2dc3a91322a4f84e89112a8288d0a72c45d07907929c4989f16e5288e9050ee072434379663fc1128e8da1064a83b96229499)
(br 113
(k 7 19 0x2687d2247b8a32f42ac9107f15e498ad009274244454091741125e8421562f4450894342f45111a12622424ca71065889290d11a4a8434b11161744692e0ee2e44a90d0ff2c49909720e116498ad2061ec928ab0bd234868990a709e588578511262844c9032542641f4370f23b8508950ab2744c88b1b44942f47d06a52a3a12a12a618931322acb3)
(k 9 22 0x24c8e8b10a12645185f93e25418ca708b0e60f234c7f09f09921c53a060f2264af0a50fe4b8415190ff2f48e859454294a309f13a264578a34241866989293229c2126989927c20c4c94a7b87988b22e1dc4f85ea06469ae0a309535c8e84c91631c234931622ccf3156628ad05189735c5786b98610b09a6b93e2c4558468b132c414c508716230c4b8b731c28422ca712e1122c4a310d2ac5685887517a4f85c8850ff2c48491a6784e8ff1722bc6384e9ae2249906b98620a418ab294ef0f32dc868870ba234435030ef294598578b321622c3997a6b89304e9ae4745290516e6387d88d08e1547793e14e28cff08d0c64344e9621fe21a6b98a2b421a778af30c5585189f0610e6468a10fa1053bc4f8bd244206848830b227c850a324a21c8908723a4948c93218e27c5e9260c22148187311a1c49507322ccf05997a2343cc868e62c416c46c734144c83c85d0fa1b43989d4444341910d0f44347d8731842cc27c4b0451664882090e2e43e88d2141fe428732361628485d13213c30a3a699d616618c369210751dc21cef20a0ee2fc2e8ad11227cc70771124c87791a142424778c312a2645997a095264449622462c45185c93a1967787d09d17a44851a2a16e4a88e94206f1fe5e89d2cc2ac5894e1423bc9f34c18e3a85087f15e27c4b97213e254458590f231c511211de4c84c8751944444c8452ac1bc398ab234224b117a678508a716e5285c87b18627c5b841d21264168438ae3bc3bc8e9fe0f226465103234264bd0951fe25c5e8e611a4485194a14a4749d35ce7)))
(k 9 20 0x2a46f0c320a0de799ae1e64685c8cf1ec30c2bcf32041527990e1861a633cf33fc22a7990521a4843ccc32642348b89b18e498918c72c45584096e11d33c21c4b90517628cb916220e1726788130c578638971767f84c8b12ac2048496e156284488a91326b9de17e3bc5389720a1de4988711a3fc3bcb721616e638549ae21a2e45085688a1441e45d20a204cf099152558868810e61527f9130b61e648cd307931cb13ac2544883a9224448140c308568f21745d9051130b941c2448516e8787110f20a4c84444d9720641c8490b21c43c9ee0672e4254990c74945ba4209747433c409222344c9d60909728e9052844745695220e444234991525885487920e2b488925454e70931660ee2648391d33c31c67a0a1327f8928f615220487086a0a20441c8a9323bcc308105f24c388a10811e42b4991441dc24cef12a2048d08121a2343087922a474389050b32649084c9520f72425ca4a102509ce0591264084d9322428e87b2dc1d62048aa3222a4c88e95228cb10b11522048285c91a2444c8b31d4df)))))))
(br 108
(br 130
(br 80
(k 8 19 0x1ed0338c38cd50df27c1ed1f24a1c65284fa3a1be294990d513e35cfb0519f66188e91f1960ea718d120e13627c538a543c1d483020cc113232ca535c2bcfb12a7b88188c8932dc9290713630c7d8a32c41d42891323e07d28c8113e24a4d8458d11028383d89f1025989089b1664c83449b116528529627384f9ae26d031032cc0cc4b14622c14a4f8af09628cdb0db1aa308459fe2065c8579f62162c4951231a222c6091512a36c5283f89b2cd210d11b64488193a10723ca907b0ba2bca73cc2944c88690217e6d8b30b70be4344b8bf40c39c9513e1165485b96216e2fc57819274eb)
(br 74
(k 7 20 0x11f3fce327c8591924a13e42c7d212648b913644c5784f9d6192798689261e6468234fb21a27c7b9130853ac234f30a742427caf36c2fc1f64f8bb35c7f92123e4648386b9e60a73ccd110d2424247f8af3dc5989282f9ae29cdf0690f626c7f89f11a42ce32f411422c8d0d24442347b0fb27ccf10d166166898899e6126908349323ec31446c7d13237d1f0bb0c22146f8931329285d9527382647318241c888492420923487d1362bcb1)
(br 68
(k 7 16 0xa706f0b21824291f136494df2121be29c29cbb08f1922ec4b8a73fc29c6fa1e1366b8498a528c35c5192512643d0738c25c464a513224c324a71527b85391714e8689721e4584089e16444c7710d22e13a3b9722463186d10d14e5e84d8af14e2fd250712a4eb10721a424688bf0b23ec294518991366b87d94e18a434bb10d1463148f90f44c12687a4a7384e8a50cf2f46d8d11320ce33ca912e1a22344794e2bcf3)
(br 62
(k 8 15 0x4e87f84b8e2206408b10711e4e309b15227cd11661c61e50d08b0c327c588b312628c334a93ec7f16647c4988511623422c6189b23a4f88d95e1aa1743892e11d17ca93dc22c5e89b07940c6289f1b62cc23c889521be26c0c83d18a4e9d613e3442047194a28c5788304f88f35d250e326c44c8489f27427427cdb1a2628498a512e658a93cc9d2421a47f87b0f32944685998638c8887b9aa0f64f85d89f1e66d885871222759720fe23c3ac5c93e1022c49312528c29492936146598588a323a494898e316647d0d08f2a427c5189b2140766890d25ce7)
(k 9 17 0x20c2c44b99629c2941f66d90d2141148891a27423c0e8ee0ee3a88582f8750f64e96610a23c3488d12e43ca910f11a1d42f8cd0ba21a47835204b908584f9525c891854972104bf23a1523b9190292cc1744e90d29c4d84189b0d52510b1151d6548750c220e21a8791723e23a8493213e368898f31161d66d86da4242c4091a13226c7909091a26c3c8993fc1ec36827c69132608510f22324084d8c13fc20c8887a4849d05d1321b43a8468d2104444510c21265487908e93229c4588d205233148d25c81126494598409620a242c5891e0b927c468d21623c86d0ea2bc11a609151664d820c5985624c4745f02247c7383509323c24c9b1f65284b8930ba1b44788990a0ee20c9190d234a934421a4986293e212234a712e11e25c3488d0792743a8852e442ca509d10a1d4309362c427c2dca51621d42949b0852348384690323c27d170da1e4d108d10a2cc5c87f8a719a26c45a42314a909b1c619638c8f0f331423c4d97e11e0a4770a51361dcf70793fc11a6689329c1dc588a914e7d8b34642144e88b08513a28c7713623a13a474b90814248692613e2dc5389317633c618e31ce3ec2a4eb23d251642e41f6628df27420497097214214469a206a15e6884e98a4786888c9161164b9520811ec9908512e26429cb10eb2a42a48f0b90f24ea1a11e1fc538a913228c4288b49471)))))
(br 132
(br 138
(k 8 27 0x5639c4741ec9f0c944c6683690e254588399f609f1b4918a736c56a0604c2180703e0dc0d713e819c6444568950688a1156818ad1f67389913c13e7392319233c8b8db15a2548fa063fc628da01c1ccfb0860dc42a360b10b135c4f8991b43a80710a14a29c4da3a2b40981f06e10cef0f211e354658b724638c5089915a1ce3fc258591c6474528a11061d4568b140c5b0068e71fe284d32bc5d836c438fb11723a2849f40c2ccad12a2c4098731764b892842a222243a87d06d2b41f44287515a6884493215621a4b89f11a3884c8af14e27c810bd192264434492545284c8a52843444a8a12c4eb02b0e220e4944fa222840381303e1e42323c86e10c132888950e227827d111022841b8b62ec284af18222e3bc718fb2321cc5d91312a3049711b2c4f3)
(br 102
(k 7 17 0x33c838fb0739f619e799168d8578fb0d122e7984f176878648b72ac1c49919e42c4d8a139c23cf31fe23e3cc85a468184c88f0fa2b44285892614e23c678ab22c1f49b13e22e4342192a284f709b1c61a44a8a12cc0e24c8bd0ad1322bd211233dc26c511a2284890a11362342dc818ab344285190ca5285084f91a4945284709514a2bd0b0c640827d0714e22456871142125224991620862bca50a526cef)
(br 75
(k 8 25 0x15a35c6789f1b645c8387597e1fe8c8759921d6464ef0ad13e36c719f629426cb10eb1a21c45889b1de798558c316e26c388ef39c0987f8fb0e239c6787b19217217d1111e1ce3ecd50eb23a6582296e1d6568718530c632c2945892620cef0ad0ba44cf322c1063ccef1f639caf0e63dcc91361ec8c88720e24c4f8bd1323ec558c30fb19e6d8d505691f2fc6491310e25447d0d1aa36c539d6192465170d52c42dc344ad16241d230b113e52845c3244f1111c48384995a068068f601a6a81f065a221c42990711a2f42e4d50f6192568b30c426c8f13210cf711113217e568d51ae7f8498a10711ac8889188d1ec398b315630c44c9b39c3bc568b112a3448c8d73cd030344568b323e174778cb1ae1b65f85f8d623a438558b921a1751316238c17a888d13ec4940cbb)
(br 129
(k 8 25 0xbd13e2e51109d48c5990b1569289b1262844a8888993143548d09913e24c4d95a38c1aa1f479919102265250f7224508ad12a4786488c8952f46589d11e234568898469922ec5f89f15a8884a88924a444810a5284a709f12638c7f8951a22844d8ab0a129c4696220e1a6498cb16e0dc284731062ed1b3bc609191b622424c4f8c314e4649d1aa3242b44c91f1822c46d9fe2cc494479071122cc64921132718498a748c10c9b0408831264e86294e23c4d88922e2645089195a758418a71262244688f13e2b4508b107d26cf70b313e0c630c358b32164e89b1212842849939d1d0ff2422ac688510d22844085588f9fe7187d9322c45e8d518648c1a46d87797a3fc3d88f132234838c31aa7582348713e12c3587b1262ac8c8fb11f36c588d51327b84849f1662b4688a709928427cab39d0d)
(k 9 26 0x1cc6d214592164442752305e86d2143989d044214398bd2320e8688850e61d44e85209e1a83988513a2086888513448c468e20e63cc8d88b10a32899073224214448b90f41ccad06d0c921441c3989f23448c5d0ea264c50398da3144287515a274a10c90732345683d2222044c8b117a4a8294d310a3fc758070320ac3fc732362341e8fa09e1d60ea398db4645986d9210e65c8ad35441c2142950b16e2c4618909ce7b8af236056264859c63546487389f1922b4730344d33dc8791b1f61e8db0d10e61a22cc2187315a36c853ac23c46c851562747184294a2c4254c90850f46d9de2261e47b89516636c9087d162274568bd0320f4f349435c1728c91f1b64291b1660d716639c8541c284731963141cce31a205c9ee36c508ff09e3685b0f4232284448d10e62784646b8da429d60e62326b87d19620e428ad16638c1e8c524a344f307315a27c388a11a20f458921136294ef47420c498e312a3544c85b10e06917235c439ee4284748511e29c559fe2bc8d87f8e610a24a23c569ee24c558ff0af1cc2148d0f721e46c3d39c26440873162284eb0810852643a8ab11a09e648bd3bd0d008a21c5516e234388b32163144c8c9136758a519c1c64345e9fe6992105b9d641c698e309b4849289915a3ece70a516641c29cd518a1968e8678e749441ceb22613e719e60d31fe21a759251c626441c8f242294448ce07c12134c528ce2f4370d314a279de20e35c6790d21645c568bd23a10719c7d8869162b4e70539fe39c599173cc24c478830aa26c4482f8f21565285291677a3643cbb)))))
(br 134
(br 119
(k 8 21 0x4ca2e18c738db05a0e467a3a1822bc4c881324288738991924986488a0810c633c4ca3a348408b919e3ec208991d43045187115223a408af2266a84c8c11841262651d09311620cd51ce5082644f8e225435cc11265e8438af0874646091a19a1467f8668fa1a44f864a261265c84f90215a28c4988b0ff27c47c8735427c4b8cf0ea204d708523425c6f95e10a4ca421162b4204a30a325421c4a88129c41c8f07d12a2049f0bd23428c5385e86327c850971062544f8219725781cc6510a2bc9944411a1d4d722611a224b908d17c194468891cc05caf085264ab)
(br 123
(k 7 16 0x32c758fb09549424a87932119254b30870cd1ec4c88d2b422c419422f8631661bc3d8c91be10c478672a42b44b8d5111234688a12bc2143051f12a2f43893e0eb166304550d70ad21c2f91714225d1d089334a70c10c11f42884c85117c1448707d3ac3ac474c31723084c9422bc1d4cd24c2b44589f21e1e41a43a90a13e4e89511a558878419d62847d8a711d35c468418992bcb1)
(k 9 25 0x2244a8d11b612a8392307520c478811232226588995a29c1fe36cbd2462dc3fcab18646c838931021d41027f8538a320e5b91b13e2ac498db47423220c478a33fc35c550ff17c8d8cd1071cc4647d3243fc28d1d15624d0b38c1fe2b4548ab0a723a4f8c312644ce315e6a843ce32641f4304718d10561462d84189542c458ab1b62b4ff0ff41c5791a119334918af2840823345384b3fc578d72c41d4468d511e29c409721162368e85da1e15e27c4c89d484224478ad28c2e4a105ca165985084f8f2142478ad13a22636c588cd29c4b84e94619a4ca060c23544c88d10716629c810a24985c87912655828d1d15610e2ac2f89f4442ac990a33542ac8f102284444b10b1222458888ab29cff39c11c898459fe1be11a838ce1462b867a2e30c444bf0bd21e5782544e97a6b89f1071ae2c86f8bf13e6a84a8688812226f90e0df0868892e23c2544c84ba222ac4791b21435c27c55a2e13e25c4790b30c27cd51b612a2ac4b8831467f86b95e7183488117a1266489f0751fc508859aa146388388bd13e324990712164782c885172469ce0f624c2881c4e72f44f8889fe2e4228429aa2bc308879421c64094e12a19a4186ba4a2bc539627d88f10622c9291d1268588f9661428d90f0831ae5788b91a2224a8a70cd23a4c84988b0df2bc9708d10a47c9f0970d52bd2316212a45c10c57a2a29c4552312343c16cb10cd22c1149711f24614e87a3a7f84688512a558388389aa1d45e82b08e10a4686309f14e6984f94214e5889918a2ccfb058a4643c558b30a747c234950b72841e50b0fb264156344508b11e4310aa23e29c468b11232ac20c9f10b21e4a834479454498868183c83a90e1ce45cd713e2268786f92a1ae0c8b127444c4f91719a25c7f91d12a2ec588df2a4eb)))
(br 136
(br 86
(k 7 15 0x2462cc6790b2064541a67ba0e2742344f9720d11f427c469722ec4d85b9ae7786786aa0e1364e91539c3ec7308a86d1446a95609b0da1145f9b63543288d88b2a440c7312a3bc3549d3ac144439fe05a1de7f9250e627499)
(br 74
(k 7 14 0x40c1ec6889739c599170e719a2488b1f6539212462cc5f91f15e41d0f07908b3ec2e51505611c47d0b0c62a4eb0ab0922c4898ff13a2f4459de19a454248af2327988c866a0e232248fb08522c779131527b85782b1ee2e43c86f90f1ee7d8ab1173ac7784b87927525)
(br 119
(k 8 22 0x15e27c5390226c5883c94a05f2041a8d20f21484d84da46174750871561ac8d0a51022081a8d523a428468851aa2685888111e1d4528852f4474558b10f29280e9250770d49d05e9462749289290610e4d8a71941a24f8b908129c44c970a735429c4b8a32ac4645c88723c2ac75a4a1724e8e226426c26d1522622a3289d10a3547982648fa2636c878a549424a5e8ab1e626447832a2a8e83a88111a294799724484b8af17228c6a8478d51724f8208d126c344478bf16222c4b8af11b28c4d89d10f4951d01d2242944f89713a1e626c21c791ee22d1d1f628c40a323e84f88d12e44c45c8f94e28c9282e487274558909321a64547f91207d27c538ab214c5)
(k 9 20 0xfa1368c8478830ee2326687d22a6886b86b962388478ab29c27465068a162a44da0e22644834cd10973341c4bd09a2cc2e4d511e19a3e86887d1522e51504f9ae13a5ca4a1be25c650bf0a947c429121b627c3294e7d8898c304b93a7d83ecdb41c4c86f91a0fb275030df27c5585396e6286288f20e1520ea8591b2e43148b87d1663444d8be1565387f92122e2a425cd11162cd1311523a9285c8d11942e43146d89f1528388b9ae344538e20db2e4928d721645c538d143c47426c5289711a274d110713a628468b90fa898899aa1a20868d8bf3345388991d13a92a0614a23c4687d05f27c42c9d07d1fc27c3893215e4584c88b0ce549f61aa45462925224e709d0b942c6b84e96629c6587d25c4e8a923648c679130a94948789f08f2ac589a21a2494890b31960f26885389f17e2a8658d12164e8388449822e42a9ae818688b923e204418a70ca2244c8cb3fc1144083687d13e23c46a062a411e6791f20e2345889f34423c3388b2366685590313a29d0f0d110226c538651121023e9fe8c88a89715e34c4f89912527427c8994e1165486b8a7224fb3ac20c5c8c50ce2a45e8a717e1c48391909b09d36c214810da22c23ca90c54845e8a74741c43b87d1f62f4538b30a7194c90d314e448419a211a112528599562744c82cc8529c494a943c26c25c6694a246578b313210b494a914e2acd709b09d18a1b51f09a1ec1ec7d05f23a5e82f86b8fa134d308129c2cc688e71ae1347f90a24a29c5c8e24f9ee10235c4792115218a8c86b1131344189b08f22a6584288d8e25386296611e14e4f8a315226c14e40d1d16623c4ba3213e4e85494a5c88e89722a26c36c5498a2cc650c51722bc890cd042a3e3ec9f0fe20c448b31620fa4749b02f94626c5290323c114a905f1ee3ec9708712e4e9a2097204598c50811664f88f1122bc23cb10a529c2e42e48926c37c8187f27454899494f3))))
(br 138
(br 87
(k 7 18 0x1e44da163fc3f84f05610c51877849a0e0ac518838811cc59a36006a0e368ff34c4948d9b62843fc408ff1b450a3607c0982505620e1827f8e31423c8a308613cdf1620f62264d90b1422c4839e611720c3a8b11320d2798859192cc2c4d31b61064f9f60f241c5f89508236c1e4d107916e41c4c9de0f2508b10791a22ac408b144c1423c9e63fc1584f3ac03c9de3ec679231b642c7f8f31422641f04c1282b1d610d0f)
(br 60
(k 8 20 0x2844747f83b88120e8589f0992f4688a738c44d2319e1aa5982ac5289938c838b12464851709b12648c438a536c4a8818c10c51ec40c710732148591f11e1363442cc9341c284d509b2b4e70c228936314658438e22fc1c4d740c42c629b60e28384388217a6886892a1a2408539621a27f84791916627c568ff284eb11d0373ac5589310607c474838558b1132859be04c0b91aa1b88f40c0f90716c0dc408d10263986a9a609b42cbb0bd1562c41c44792520e2188182634c738d543c42c8381f0b69080f8373fc1c4588c119e39c7f89b1fcef0bb08637c918218df2e42ec6f8d21be3984f8b62326982187d01f26c1f5210b31a50f060a3a1f47f0810e2284cd3cc29c4f87d2163146886892a28420c8f0ab14e66829521264fb)
(br 24
(k 7 22 0xe3344388f31021ce508b11b42f417d1d1fe778eb34c1b81f0922a46f827c6b90b04d3cc718e71621743591d10e2c46d83e44c0fa699f641c7f8e71843d06e124162344fb2261266d8309de2cc8b8309190d53bc5887f9362543bc8c9251422c44d9e60c9184fb1ce8187992324a2850b09b1668382e8ad0fa132254bd09f41c469171ce0f9be2a51b0862ec27897)
(br 105
(k 8 19 0x4f8d113cff14a26c6191d12144c13e15a2785d0d6718b110e4850312a14a21c8f8c31ae3fc9080f90726ce704391716e7f8c314e11e29c9097209540c5892135cf3344838a312a2b4798a916627c7d88d0fb16e3fc6789f45c58827a2629ceb0fb1d644c8e923136294146278ab1067f8608ff24632c568419aa1fe26cf30478da41d1940c909de2060d516c468ad39c39c5892322e2f46d8ff3bc16cfb05b3cc8d8490e613c3706a89229c859071f62845889509b3cc738eb1de18490a1e1fe0ea7791d1c639c7f)
(k 9 28 0x23a1fe798469f63083725c10b3cc2d8fb13c0982b1fc2cd071ce43c908a308515644c648719fe32c28ccf1f609e6b91d18636c18a2d86b8ff186279e643c464778f323a48c7d9be0a335c618ff14a2ac6290f1be254e724212430a060be38c3a8e71d63bc47811042144208d112541c6183a91d3fc1f45c8a52848586d89f1de34418447cf30ee33c7d8db0a529d0322e0a7464ff12a39c3246d9924d9e6284688ab1f633c618db40c8b829d193fc4a84d9ce1e84386b06b1b63985d10244c7d82112a1c63ac710a210424c4a8eb3443fca11b41b479a1616626d070ac1a21ac6d8950811cc668409d60e2838f31f6084208511b4508a901c098bb14602b4d1082368813ac26c608813bc898711423cc5d8a310718a29c6b8294408d11ae399c64648f88c9e61563044d8993bd030731462ac918e73fc1cc518410e2304fb0dd1b0ef1ae47444cdf1863ac32cf312139c5096205990b2328388b9fe38c2168d91d15a778588a13cc23c4f88714e7d85633412835c4f1193bc7388c9071c6284589131f67987a1240381324243c6f8971762a45181a03e91d46c464ff21641c8182047fa2641c5f8fb08997a2948e90b0fa2b442c8d1fe15a4d8e70b341d1b37c6106e2ec8792115213c3f848c26c354b92262946191d1b68187992e0db40d0b23620e3f8558951e63bc8b87f1b67f82387117e3143f9f6608e72142d83e11320e3bc8588c84989b3bc898ff15636c2ace740c7586f9f601c24a362a41b8970fe43c43)))))
(br 123
(k 8 17 0xf309d1be3d85c8e214e5b84b98a0933cc7f8cf2162c48f0c526c234918a541c1ec3890714a1fe47847962668ab14e578a512a26c8592307a19a818a946c1b44e8bd0ba1f44698219a3247990a19a22625cb107217425c2bc8f14e26c5497a0b91e4810798f2528589269286487d91e234ad04795617a1c49d15e22c1d4469231724d8539021824b8649260862cca912508b1c4b108f08f3cc838b32951d060a3a22e648ff11b2f42f42e47113a8388e9520fa5288e9023ec9f)
(br 121
(k 7 19 0x14e5e89b09f2942948f10e17a4a85e94624a2851308f1d41ae5e86d3244947d10321e46c8d08f2c45689187d0ef23c2c8650e23ec23c890e32263eca711311e658ad1426a837d21182284588970fa5784683e93e4943a98a15e44c538a509b13e6d85d94248c27c87917142818448a524640c7f9460d25684d96221e5489747419e3ac5c8af1862950f21648c4b843c6d46c2bcfb08740cb3)
(k 9 20 0x5896e19a5e8c90db27c3e84489d35452835d1d23642c5393610b35c6689323c24c970a31560e24f89509536c508b107f10e2346a8db1465383c91e14e2bc5192322417a5194a06d0ac9b0452064b9fe22e22e6b88f13e36c4b8930c131427cb349419c6a8432b437c538cd19208144c8711e11e7f8c30bd35c29cab08117a578479252c433423c710fa15e5586a97224c4a92538c3548d07517635c9705905930c538af27cfb1b42c87b11a3243b8871262364944b9b61b6408529a223a36c38cd516646c6684d88f1a22cc52a4a23436c9742c1dc25cd10c61b4458a1136204ff1250e235c918d114e4f8538a12c40ee324408b345c588d13ec23c23c4d8a312e28432a3a0f22a84d0810f24f86a8791f41e48d0a31131e43687d192234c50a71362243d87d10a24ccd0791921a48740c22681863162204344358191022e41e93e13e5993a20e2b48591d1be2c4819527586499a2fc659131a68e85713e36c2048723622e36ca10d51561aa34ceb13a1b63548e9c646c325070d522e36c891528785c8a123a9188991d1426785e8d507511e21c26cbd19e226558a307927d1d04e9aa5082dc79335030690eb2c44387512e27c4088d17a15a2362acc90ea204468b148c579f624a26c2e4d50450f224c494a14744748f06b97a3244995e23628cab07523a3346b8711462fc6d9130d119c5690e8588e8c90c62ac234648ba11e3a88e9021920e44093e10e33c8b8d215a4749b0972c4254518ab13e25cbd095112284af3fc43c6d91707d1428585e9fe12647850a0e11e474b1294ef))))))))
(br 130
(br 106
(br 80
(k 7 16 0x2b87f07f3047586113a2244983bcb921a7187b9212a43043ea2a1263ac60a1613228cb10719ae224898ff1361268a8499522bcd10570e718c3f8a92165983c88991d2a4444b90b22645993e12638c7791f0573fc798498ea1c64483c8c112627463a061fe20c7987515a2244e8eb4540ee5ba161d64548f8c72c519)
(k 9 23 0x1230990f2478b312620c468792341d4c10790a41888f8821240fe6093211a2884c883184114909110f23480e84d19e4548b83108f3bc1fe268ee13c8508311e3bc3b92224224c4b86b1464083dc9f11e3bc444e710d4844b9525c80f64989111e27c28c4988f4644649b2e4242434409724c8b149448c2283509b154348488690f24689184113427c3c89b1742444908d1441e4610971b424c8108f1365881067b95e0f21249b2464284284891e17c3583f8ba20c3fc6d08f234a93442148e87505a0c22685d1a21323486d11a13e28c7908f1212644d89311a8c8234d113620c26c90a32072479521a20770e65ca2a1849107f917464b10b913e28c810608b126c9188c8b10ea4788309332426c559a224620c4d8b111e9088f9231625fa1a2c87789b1664e82343bc899225584684692257845a462cc26c558869162cc47952192464b10b92223ec6892e1de42447519274166869323882cc9324228c4288b0eb23447871212146408910913240c4908bd10239c7f9091a2244970710f2464798eb24a4249b064a4a4e8658931c628c7989b0593bcb11f41f4408409262324f871090a2a4689d07122c1c49709f11e28c4b83792611e22c3c8721c4c903b97223e4990d2443cc848e31ce37c8c8eb1de4c84988b1661c41c4970431223ac8991e26c3ed112a4ad0fb1fe35c46cf30ff37c8c8918d140c4642b515264334e7061102144208713ac8784e86ba1633c1243a92547c2cceb10a146819821d63cc738498ab1363785f0ad1ce3447d8ce17a2b43e92e1e63448f4242ac4b8ad2442e4568bd21a344f706889a1bc1dd2512e1f40e47795a274c90df1a60ab34ce712526c8c8568bb3ac24cef0ab3dd110ef06a46c798e70ef1346687d1d643c44d0d109494b10fb23e38c8681a90d19e38c56972464778869a22c424d252a489))
(br 102
(br 88
(k 7 16 0xd11073dc9292630c7d91131c35c810e62ac8d823d251121f4678778d1314f30f334c35c5189b14e8682acc50fa224928a121a738798a31ce7f8478a31e641c738bd1322143e90d1420fa285113ac294464629462844689107b24c2bc499e60fa19c5791e1ce558738ff264e3)
(k 9 21 0xea092468248f68883a87d1121f646a4215a126519022061744843a9152344295624a1c4628f315a11a24c1c44d9b60e25585989b3ccb91110e27b85682cc819726990b204224ef42424c4d8c2156234458b31251124d88115a2945e8f20ef08d36cb90822422e4710b91e46fa3207190a5181a8890fa4b8598712942e4779190fa2cc5b92611240c6f8ef29c102478a311724c4b87d9251566f95a2222222e4569261c440844946869926d90711e4945b8ad1113cc6b8fb1fe1f622c88a4217a31c5988b0b28c85691111136c799a61721dc598c522a7586b8892322cc6289b15a6f85c86939c26cef24416e5389708926c29c8d0f71ec4086b9231fe1ec12d1d16e5285b91715a3ec7b92612e26c4688112637c818ff0b31ae2dc8a94a3ecdb1031be5584685691e26c528971262242ac494569261f49139c2948388f24625c2cc9b15a799a21124341ae1fcdb0ee2041127da4a5c87386d90d444908ff314324ef0c50b21b45e8810e28487f8919253dc4950310d3ac6fa322424348b9191163ac2e4ef2b49901d47937c6489121e2b4324e30e32123246f846a221125e84d926798878d111222c9088f9213cc4891d0d122244c4995a739030711161a622d2121e1166886992223224c8699201a3c8529367785e8e722224c6985511629ceb0928688ab1244f23a23a3f9191220fa648ad2127b9521191741746f1122cc38c5997a1441c6618b31a4224ff1b60df17e38cc348c3ac5e8f61b67383487b41c24c24ca90fe3148590222230c908ef1fe3cc848909ce4c83cc31d0f22a474d11d64341de44a3221246490a4a3ec3cd11294a1))
(br 104
(br 119
(k 8 21 0x9311e152698a1182908908fe0ab484df11244c4d8a512e0fa2044486f9360f24983c8df1a64789745437c699152442ac1e4831121dc8a83a8b110234c558a51824783c8fe1362945c83c9be2b49309b1544ba060f237c3f89718231c1881e4ff13625c52a421fe338d321414a278ad11145431c9708f1cc3cc34c8f15a25cbb08f12620c5286b0de1cc3b8889568188c8ab24424c3985592228454a4a10625c711250d61826985b0e642a1210a1b44b865a2a41c9284b95a18e2b4408692ec2b4c10c91021b4d322c2942dc5689f1268488907d25c488e320e12627cb911526c2dc5686d23cf710710220c5289b0792125583c8a9156485150a51022ac83916878528890d22f44749322212a294419152ac4f89108b214af)
(br 115
(k 8 19 0x1022165c827d1f1f42b46d0e20b92bc8a8f721e3fc950972346b17243c3e86706714c7f87b8d245c9104893622c590579262e44549b08b43c7f849a222362b51f1ee3c83e8298932441b441c692542551b48426c26cb915e428468931365888994a136508428879be2067988f0ce32c2ac409821562c47f9a61727b8898ff14a8a83391a4486985389312e5b90b0910e62145b885885112155034942bcfb069102174ab0971c411c3894a0a71268a89727c0ea6790f2421ac1c90310313425ca711246a121e60e28e91505a11a27c588fa41c368818e61e65283495a244a9)
(k 9 23 0x7b40c698578e20af35c6490a1a6838638852f46089f35c3383e8f214e2845523e15224c2a89f4743fc8e89f1a42267f8be11b3ec908b31824884f8e60e62a4858891225585b8a91825284f8a516e2ec9b041a16579be17e2bc499072e41368d9211421428184d912928b108587b19e2ccd70832342546907d10637c91095152234d307b2c44d8599722dc49835cd31363ec488a92122e49f0c921220c588b71265787d9031964244d8b329426c5c8a512329c5d8b31262dc29c59a1220416e2685d1fe37c9f1092bc3fc599231024b9b67b84f84a88d36c40c498bd24421a5c89615429c690d313e3e8698e62c42f4498bf23e4843e87314e6f841cff25c0d27f9420e625c8f84b89511a29cdb2162c484a2608f9b6608b326c29c8e8890f62a48588d1625287b9110a540c5983f8d247c41c8b07f2061844889704ba3e45a3613e2944b8891666f8819420f640c5e8a116e19e528399629088c92103b0d65389704322c8508c9822cc9b35cf30df14a1e4294af16614c224490cf2322cc5d12e15e2cc7106d936284498971ec27c5489505f19c568a11191e4ff07b1fe1269288d42412133c8aa06424698af2142bc588a50712cc4f8ab07923634c7b11b1221f4388af12a294b71212b4475093ec21e41c4f9fe19c5691609535c2b48b08b294488b915e26c2bc931660fa2dd0911525cf710f13e13e25c8b0bd37c4d8b309716e26c6f91b0cb4748997613e2948991d21e638a111d142235090c71be294838f7136499e622a3dc8185f0414244242f8731567f84590947448c4f8b11f41d4228812442acaf23ce3)))
(br 100
(br 117
(k 7 20 0x8912a494d7196102718c50d309f3047795a15a3042251918a2086284aa12288204ad13a5c87d14a13e2045e9171de1f440d19182308408950951028491917a388048bd0c52044a85e9324649104798a32c4a8ad2a42323e8950ef224b10310da274388891621725d84246d0e22e4f7099236228bd0992543eca94442242bcad0a213a4a87d09d0842247109315e6281e8733048b10f18a1f4719191fe27cb3)
(br 113
(k 8 27 0x5a189151f63cc638df0320441091b30c259090bd3fc254164448930f21724287730c1b50917a908484848b912e61861144254448aa10a1122641085690a29c214b90892f43ca422060888f885184d703a8ab126908820a20a27f8f31f640c8d84a8222421444488535c8990905d12a274428412e40da448c22f8108c321217a4588513e20c0886f9261123084a8823483a8908c22425c8ad10a254730612944247d0891162ac5b85593228c4786192e31c2688a90f1be3dc818ee0fa1a48b91d4242ac4b8b9214710932061262b4b917a206484d7037a3a6584a8b92144645ca121963e9021e637c558429262cc4849907723c1cc9096e23a464898ab41c910930424948484914611e47c7107d214b1)
(k 9 17 0x1964647d8d31fe30c434b31071f41fe888811664482f92a1664344a8c52ac4242493e1963148b0990f646c24c558a713e8388e8bd13a448c10459964444c90713e8c825cc10f6264388c514e27d0d0f707b4849291518240c22c5289332c5488509f26429c4f9467d9b60714544b88518a5683e91d12a12a12a629fe20e2f86b0ff13e1048304e98a32c770929963148907713e3ec5491e15618a7f95a0f642ca70951ae07535d190d7444244c514a18a5782688f17629465a4215e539ee6f85ca3e314858578a3224d71522324a844885a3241ccf0869121ec8494e2325981ed1f0a633c9187d12a12a4648920e6583a86f12e1ec488a52121f4579b60a30ea22cd709333c274b9089254294cb1a4304549131f62121c8b319e314ad0929ae1ec4848912a126569be12a1fe6288f2c4f30b720e3043cc950ab12e24ccb0952322e48512326422c4b8e21e64182b9071074748487ba3232c5891e15e3dc8c9121e623c5b94e19622c1ccfb12e42cad1fc5785892e31c628d310b1222c45308f27c0ea8c89f1327b84c84b996214478b71dc074908530ee4583b8ab43c1d487881122304890850973dc8b95a6b8398af17625c429071a621e1dc671323cc254389820be43c8936c1f4618831962422c88f12131444c770ab1c44a84995a0e24444a8ad18a244409132241851d37cef)))
(k 9 20 0x1e615e8b8952421dc254fb0f31967b8559de0a31c4718518c2444738758718e2444ab08d13624c619e60e21262ac46875444ef11111e28c9f08d2322083ec8d08d12a224659ce1143a8659de23c174a309b11a23cf748429c3e91d11a23c454ab13e40972849191ec819b64443a8679f61b6408409de11e7b86b8ef2221dc578ff1f63dcb70419b65583bd0908d1de5c89b07789d1741dc510ea2044446935c5793e14e2bc28c5589d40c212678f320e2dc731a61566d9d60e61ae8187f9363ac6585b95e6f84f8ab22e16e4e8a70fe0e64548b07923c1e444a42739821863dc35d090d715e34cf31091826d8579de39c0ff3ccdb07f9e66988988d39d11079a127184651f22224c7f8c337c494224e71de21e1d4b921238d212444441cce70e7484848b71030f7242424ef11139cd70d74642224e88d21a2468d84e88b48448446a126d80fe5ca42126849030e22044846107da42488799091cc519c620618273859a32424eb09b122484619be4c840ceb0838d71363acb71322045c9c616e7b8848eb3bc38c6b877116618818f72124449f0ef11124c4f89937c2042428e8891368685d0932744f89091937cdb0c122a7394211e116678db1be3fc1cc8a8c71fe41cfb0ef1b64086d9321de4f88386311e7b88991d222738739072ac2044c8ab0da2b44f903212718658cf1b639c6f8ab3aca90559ce2bc30c6791d15e9089b087912264d714623a848618879967f87f8b721e46c848991467184c8a31de7d88ea3213628c28c451ce16c479d62122ac7589115e1524d9ee1de42c2285b07b216108518e21123dce310d134478e73ccb1)))))
(br 106
(br 138
(br 80
(k 7 15 0xd71111a6929d61ae2a4d112524226c608b339c484348689d63dcff13215227c909721a2868a33444c8b310d4847f88195a3ac388a90b32e43ec9f38c484408c717224c4d85c9661ee4586b9622a44f9e60d31d67f8ae27c5f8a70a71a44784095e2e4f310f1fe41c4ba060ba44cfb0632743fcad14a8c85c92516e0e4238eb01d1268589b07994e1dc9084091e26c35a3213e26c878ad1ae3ac888b31c4df)
(br 86
(k 7 16 0x7388190d3bc2e5071a643c8c8ea29c8599219213e8184588f13e689c623220c479fe1fe444868ef1ce4083448b9d611a81a121d642c8184d9de39ca90c90df4844589f3cc3243248b13e2744188f3dc38c1a8510922a49092221230c5c8488b93ac6f8f71e63fc77873a1a1d68c8a9224136798c70c73ac8b8e31de3dc99)
(br 68
(k 7 16 0x649fe2c88305942c3a9c644438d0709b2062ec6084d8d13fce70418a322671813ca32264745ca068484344e8cd39c910a317213229d0f0a921244c8890f2ec4948e84d11a648913acdb0b2222178831761ac898548f2222488849ce09d23a6d8cd0f26483c8913acfb10f0b2264548b910f244ef12514e28c214b912226429c738853248f828d192a4f30ff14e2e48b9231a22742745ca3a43c799ee19a4247989114a1be3cc730d13acb1)
(br 62
(k 8 15 0x778e705946c4584f9071f63c88d88b3ac26cff08b21e13c344908f221e6d97213e2944d87914e2044e9ee14e236408513cc25c464a3102172528ab08b99a5389d1a42e4208690b92043c8f34241466b88c8f31041051d11d0f416c3b8610d64740907ba421e44ea1e0b22e8718559ee1ae464ef09b3cc8311307f4747f8d71d4c11210f240c484818793044085597a10a848918fb10234c4d9090f2888e71c42e42e47111642c908490f22121e49093a4888988c9d6232539092062fc44cf30b71de42cd708f39cb1)
(k 9 22 0x1662424788314e0db3ec37c7193223413e718f20da0c4235110c27583a92319e24c4644d91e1dc539de1de2163a91721222e7584c9b6408699b63fc9911a24c859231d64441dc8105f3ec264ef40c26429c4290623c3c86091a0f21449b3cc0ee4c89314a27c1d43c9360c21444091e7b82145721644c478750cf11e3cc538c61de29861244b90908912222227f81e44f12e7590304f12e84972136244ef1ce5484086d0b311e5289b1231d41368c90b0fe4e83c8529161d4690bb1ae1e41343d19228c1dc4d9b644c3a84793e428478a7102464358928ee0a24d87f47c14e4350b22e48c174319363ec1843c91e4884f87b09b1e44988f122549a20be14c3588694e588488850c914a8c87513a2422448d0ef0fe46c8485118226c7911b0f23044e8c21b61827d8eb1ee3bc990931ae1fe3b86b10623c810859032e43586491e45c598799363bc73a4a13e1022948f10915248854936688484778719363ac688fb48c20d0b09b41c26cf709b39c2e441a1211e464519fe21230491a2e86847879a32588b20b924c1b4a312327c27d110ab29c174910369722a4889361062a45f843c912465c8b13342044289113e8b83688b24645c4883d0ab134d11091251b4668a91221348f06d11e0f49908f1621526b86b1de3045f8648f326c4244d9ce3442a4678eb1563fc7794e1a24251743411e45c8113608b2ec8508f2442e47506d26434c4c89b1e4588799528e8ca1521924d8648f210c5783c913424214db11922c7b92104693627c4b84794a29cc105d27422c478a72c423c5382f4a7464810c906da1a84921152488848bb1e61827b91908b0973dd210b31563cc4da2627c36c759031ee648348af10a8e84684d1e429c4b9f65c85483c84f9ee4846d97224a488811628884d82f4ff1fc8483c91e25c4648107922c26c4f8ba15e35c6b10923a58833c9f44c33c478d71b63ec4e90d22e2f4913442045892126471)))))
(br 134
(br 88
(k 7 12 0x2422ac608d711f46c475031192042ec8d9b61f68487390b23a34422d2114226cf721c4591b10223c4f86994614646c425031a6358a91367984447b14e27c4188b14626cff04799641c23cd70af17a39c8f94e0fa29cc10292362051106b3443449b08b2a4eb)
(br 68
(k 8 18 0x759d651a26215090439ce838db0f337c8f8c92221d639d0b0d31d61e45f8c11b6324889f6182778d70ce2b4cf22e156388c920e1a62fc6b8a71568586797614e6d879a3e15626cdf46c24c6791f2162a46685188746426d110e305244c5691f425030c10810aa848871920718528487940c1e4bf0e744c26cdf15a7f86d8e707f9c6848719e63ac2acef10b1522b4df24415a888a515214a2848b132082558889a27b846c850d210644c6d94247c6488c9de2267b90308b142738609be212144778c92450f)
(br 58
(k 7 13 0x12623c2e444cf726c5185c8f72ac26c9f0ab13e22c7109e3fccf0f21b4858e30f68c83c89093e46c8488b1566888890904e3449187b8f642c910f712348433d030f641c8d8eb0a25082f88892326c85817c9b45c27ca10632b4a91210b933c3cc758db46438d091921b499)
(k 9 24 0x991e44088d09f22c5190b1ee1764c85995a2944885e28421433c990fa2223bc7b9421325c85d91a244430b91ce6899e4248f90b1ee2b42e4991020f2718819921ee33ca10f7244570648a53cc3cc9f0b32067384f9b609f3ccdf1de1322f4f71f614a488258c938c6b0590cb062204791222843fc7d8ef2e4164c108d1a44c8fe0ca0c4608590a5284348990ef1ee6490924c2444742c8b946c3450f1ee424a70518bb12110a40c9f0bc6f8a10cd10a1925d9031be47c858ae08b3cc71879a061e684864a163ec6b0bb21633c33cc1132284eb08b212264f70b9166194648591424987d8ff2063dc6f8991e632c7f0cd29c33c3589314229cef10906b2e49104427c234858d60359a2428ad0f26782c8fe19644c779251c6294a106b20433c5289f1025c8688a11728f8469ee2122e4a70a50b2172428ad1212043290924c38c8590904f3dc911111a25d83c89110242c3488d0e2464c909414e4f84f8df192294318933dc858088913cc34c3dc8b3ac3acc70bd1423243f8933bc599032a41224d8af1e628415c9f11943c858ad0af10a23a214a10f32344848f0af35c23cad33c2b44f9921062324f86f47c22c599762060c67b8ff1f6136798ef216548798a11922e426cf70a12a4818ff0a13ec778fe0fa46c4288891a1ae488ad1022227794e1920f24083107d244464a124c2846f8c12423dc3f8932643903991a42c42842c8d46c348368692162142ed0308346ca511b24243c538e20fa0e64688d90a43d230f71c63bc348f32841c48591f1c61b49908d10e3bc758f321e5483049314620c4787191b26c38c909322365d84ca16176468f22684284c88f1467d87f14247c284578ff1ae45ce314e11e23452899142738468991ae43c418db1761e44386d942236669d60d1102214549462bc5685493213221ca13cc23c8c8a3156778889213dc3442a51124461))))
(br 136
(br 117
(k 8 21 0x1e44286903a2a43283c99a19a408668b90f4334910bb14e468468a70bb174668e219a268668da0f22cc848a91225e83889b16629c9d09f14640c648b109329c27cb30a744c3351b24614e4e85e982212488fa17a34425cf70c124c8588599a2064e8a928421629cd113a3bc508b9232448328a109e2e45d89b15210e7f90911234c4895a0539726692307123427ca10cd24424489089122848648910b74249d05490321e2440d21225c438ab2b419e42cd12bd25025cd11f41485f0488fa5383e996136928488d60824948312510b1f4558871ee448678890c1112498b113a2a48d94213e26c7b8c9152244658a10bd29c7108b1a22ec7f8a9102224488712b51d)
(k 9 21 0x10e43c41c21d0f4744f8a712e12e41c9d0a1089424c722e06a3988717e2e4269253ec3285e91717e4487d91b24a4845c8fa13e5089b0fb19e27c548bf21641c6894e172598518b911f0c629c5d9212462ac519a21465f8c3166879be0bb3ec3a8549623342c50f0df41c8491f19e0df12e7d8ab20e859ae1f61422cc5199e32c4689b1122ec6b90b1528183885c9ae16e688698be1ae268688b91dc2e49b09d12e27c4d8fa0fa538549961ae2a43e8d11941525c91217237c344a912113e3c89d11d224a10890f2424648b91521a65589295e1a6538494cb1122ec1fcb909b34493054942144438ab27cdb3dc3ec4641c865034698a7136244848a32b442c40c470cf24a44c7d0d626c568a721e20644d091662261f4cb09714a8f81f455a26192688bf24609310e26cd11728f8890a92b4459ee0d220627cc90bb4244d8689091941923e89a1e41344d89f2e4548918b119247c5490b0d31143c8e211a274890af2cc4248192315256a0e2161ee3f8859a21942cca909d2241fcad0c71a2388848a923481827c3a8fa2b4318ab2dcfb39c1fe8f84899e31c6f86994e1fe5884e8911422c4358a743c43d0709d08615c268610fe1d44986b10a2846489b1628188d0ad14229448c9707229c498309460c21d52109a0fa28441871274474b142c3243c8ad1421241d4b90648ea4984d0ad1841e4608911022e49f3dc42c7b85594e2746990f0a34643dd030934945891209e2144b87314624c2143998e0a13dcd322cef))
(k 9 22 0x558b113229c304ff11a24c4e89703288f15a29d2512115a5c89097e1b62ec8f8fb34412e688ab224f710b17624c5887b94e33c5691723e2cc54a260a71a21a6919ee46436d1f15a33c5991711a26c548ff41c2461b66891d13611a25c4788712627444a1645cf72322cc56a0610234420c3d89b40c16e928d213622c65a0e23a3fc4687d25c53827525132334770cd1461ac8f10a12e4984289319a234478811522cc475033ec89847cd12461fe388b32bc3fc3a87d15645c4952310a2e42e4af08b4742ac8905ba3a499ee7182cd0312627438c3885997232c448910ff11a689134944946b9320ea8f8ad0b911e0972e51f13624a3a86493222455829cd112626c558bf44c569ee19e1c42684d8ea1ac4984595a15a5d8358b315a5388f93a12615a40c8d0772444e8b723e2052504d8ea29c4e8fa0d62b45589b0bd15247c911ae44a0e112075474d109a112245250b2166294650d12e45684487d15a4688e8ad17a5488e85596e388569250e2474993ece70710710ca9289b0d722448c858fa0c622e40840a3a26c9186d1162a4e30891024645887132c1f46d8910892a42f4b129c224288712cc2cc3a8539b640c3e86d9021264584885d0ea5497224c2b1461d43e84ea3a2163585d9ee1544948d0c61c436c7b92e13a4782bc358db42c9111d1e405d11d0b0c61d44e90e0aa18cb108f23e234a93441c4274d10d11464088b00d2a4ad3ac46419e54a3a23c3e8b312229c1967184ba0e2428c9131f616c20e8e9210fa38c8c91319a428268db206499721fe5889d09d14e23a528911f6206244710fb39c1f4850fb2324982447141c29c5504894e4688e8cb11e5491334432c9084b9a22cc2d847a062a4518548912f417c21ccb2c448c488811624989d1329283895e08b13a6892123644c18891112112274899021a27d8b32b4f3))))
(br 104
(br 132
(br 88
(k 7 15 0x45c4f9114445389f46c4e91d3ac38827c8510b0bd29ca319614a8e9de2221c4ff051a1a3245e911111474498c507327cf30710871ae518852367d8798c90e22f4f707d842a46718399b63bc3ed150853dcb70fb1e62f49089d1ee14a2544e9920ce8e8798ab07d24c4ea2212e28c5589d35d0704f9e606a3246290e1d45e90d1c61c6358428af35c24c418af40d25)
(br 82
(k 6 13 0x9f14e3dc9f23a304e30f344c9082a90e2fc5186087f93e21c7b84388b20414ca3087324559ce10b1523dce71c6818438799062f46484393e45423c43a3a2acef02502e0a73cc4f22a236204a307d47446c2a8ba21ceb)
(br 70
(k 8 20 0x304eb28c568b71922ec8f88543434c5991b226838738c93ec818568eb3dc28c569de13e2ac7b98a1461465e9b620e40c5b91f103314e309f08529c568a920624cf30558d729c3d8db17a48c7d8538a93ad110429d6444498889b61267986d96e10a40c888ff2424348f89d3243ac48cff1e640ce309714e28c4e8931562244a86d1b640c40d1139c27425c4e9922ac569de0be0f2349191ae13a25c818ab1cc2cc912f52504f05b9de38c3d8ad2ec7384794612339c7d8b31464b8928a315a255030ef1b654a3a1c616e156839ce28c8d84f8b33cc474ef2063eccd)
(br 100
(k 8 17 0x2b87b15628c3cc549b614e3dcf717640c3d81e6983cc7f8f61981ecf71b61084888a13a8586d84a9ee7d86d89d14e4f881a3a1fe09d32d0310a13e4784aa3620e214fb1460f6799c611f1ac27c4946b38c27ccf09112a268750752a415a3a90712a1e4a713a7388b848a1640c34d1d13a15621c2cc6f1e66288f9072f41226289d2169284e8ea11e27ca93ac23c1cd2510a40c27c5692e2e427c910971f4494870a920648453a3a1b42444e95e7782ac9114e3cc5683ad150ea29c7191d25c69)
(k 9 26 0x73a1a07a4f94e2a423ccd0fa2744b86795a1ec3cc569261b43cc7790e0e20eb33c3ece742c8c87f9a63bc8a8738d320e3bc6790e1e64983a9b6408928811ee454608ef23241c5d054a1a1346687d15a4642e8b71261d4690cf15a23ccf0db21c21d0723e11e8586308a28c3783a9267589f16e0ea33c7189313e42c698d71d67d85b8db12e24c2a4568951a50306902d07233c229b62dc4f9fe0ea1c446ccf0752b43188f1461123789f11f24cef0b70b70da77843a0e24221cfb1fe1a48d8778e7236378719ae1467585b8f6116196438b71466d82993e2e83a8a11460ea2848396e075494869ce1ec1a4548a3075284db10b0da4985093e7987786d9261b68c86d8c613a3884f82e9e62bc6ba161e64944f90e13a29c448f33fc810e70a91ec25ccf0d223c24a3487d19e498a28e83ac812ac1ee5b8d708713e14e27c81112274e70858ea7584f8b70f60ea758f71e6204ff08708e88f32c15c831d41669290213a1068e87b18a7999e1de11229ceb2ac39c27cf30811ec4e8cf10b1a618c3a9d61027784f8ef2ac5108e9420e224a7793a29c548a30812242742292e6d86285116e13e1d4409071f62dc549ce18a228f707d1027984e9de498548971ee254498439ce1f4204ad0a912e678539e62ac6944442c798fb16e1ee14e494f32166d85088110a1ee46c5791e25c29c9f0aa14e3cc8192a0d61d48b922274e710b23e0730ad250aa43442cf306328c3d8cb1f641ceb08f0ea3ec2844a8fb2245d89310d3dc3dcf30fb24245c5590d2262ec9f34c47c5187385d0d234c5087517e23e87a4a3ec43cab06f0ee28c8d88344c4984a93e115114913bc33c23e4b8a322a778229ee11e858fb13e0aa4e87f9a60a71ae79a1a1de55811e859de27d1b464bd)))))
(br 136
(br 119
(k 8 18 0x4789d03ac3920458925039052308308e21d5190539022345288e8d31d44849322628c2744f9e65c83085789d2368185689f12a26c1dc9d1568984b92148c798289232e4274b111b0eb0ca308e2648528b12841724a8c912e1724288e9021cc2e45594623a2747b92623a18a8f8f310a15c4f8fa2482b8558c632429c8d0bf0c5235250c923a4985e91d0923a8929152c45291221623c9291510c7989b24a21d1d0752262ecab0328ad46ca711d14e224c70ab11518e4393a0c721c6b9621f64747387333c29c4788313e7f835d0f1f624c8c8730aa0be43a3e16e144248ff16213a27c5f0ba2347d1151d62e4f71190fa508f223a2363e8d307f1743046d08aa425688d91a0cf474550eb0ff4547909b12e8185091f49427c529253dc69)
(br 117
(k 8 18 0xaa2b4508810ea678a746413e388970aa184f707518c2265391a2241fe5388926c26c234791ee43cbb1191e640c2a85391a26c839621368a85089f21a3ec588639263cc4544d8853dc27c408b129cd30bd11b1364f83a90621a5585590229c2ac44ca32240f23a91e1025088188710227c27cc92541d44792514e41c898f72341f44548f23a2b49342c14e3c92506222442c3ec791568a88a84f34c3cc9709f1622a8f72a40743988c8339822e41c44689b1e4df07a0e630858a0634c9d)
(k 9 22 0x4b8d32064348a8af0b128c34c930972744f9422244188f12a234438bd08f3244549d15e13a33ca51150f65589f08e8e22a42685f2c4494468b313a21e5383d8db16e5084a95615210c3493e0fe27c4387314e5882a88112e529fe1213fc3c86999a4545790a23a2946489f10e4982dd0311236c5888ba262a49b37c2e41ec4f8af44c8f84f99a13e438698418bb464599fe26c12e5987f93e3ec6784b8a72ec25c831366b84d9262322cc468a913a10e4549314e0a93fc418fb27c47c099362322ccaf36c35c59883236166648cf294f709b23643446d1d11d21c638ff1253245c83fd0d126474a509b0921e49f10729c46c90867946284818a904f1525389b12a0a734c678f70f21ec4d91e14e398908529521e52535c3dc3d87311d28d1307b13e26c970a321a0b948ca911d29c474b10c717223c7f93e26c3dc4f8a323e24ca50672cc2e48e8a52242cc538a114a43c4a9033041d42f48914e4b87f91d12e1a69293a6f866851a3a13a2144087f27c2748d03f0fe4d88e9261125481f519136274970cf29cdb3cc2a4518970ff10747434cab43c2ccc73fc6d8b31561f4498a30e66f83c8449a642c4e9234543fc3389d23a438484df43434c34c498b337c518ab44c1ec598ab2bc23c34c2aca9162838a33342ac4789d46c1e427c5589346c5189d1152bc19c648a30ea2cc5489f37c1265b86b8af42c2ccc510a234c13ec1a44487d26c47446c9f07329c474a908f26c41d0f16613e26c698a914e5c89d0cf13a29c973cc314498891462ac858499662346987d93a13a4d85f8932c454a062260972e45499a0fa0fa599fe11524c4b8d221a4383c9362bcf71030a61a48a9071f623a408f71fe112454ab294e7)))
(br 117
(k 7 20 0xde26d1b0ae14446cbd06f1ac1ac6309b1ec1ac5290e0e24f83f0aa11e1224f8a70a72f429ccf16207e5785898a4084f8e318a33c528891622846907110a23c464f320e3a87f8db13a29c678a51032c47391a1e63fc7384917a1a48e89b1121540c46715e4b823c518863042c45291d0a43dc4f06f11a204c50691ec46c7315e2363ec2e4c725c8b06f216146738811072bc7d8ff2ac142678b12322aca9)
(k 9 22 0x2ac4788d12216c4b89f1122a4274a510313a4d865865a4226c6906ba424643c90a09d2f49190323a23a34824a162bc42828469192216284bd36c474750bd0bd40c8d060a4228ca53ec28cb1057022a063d8818c61fe3789f09199227c8388b10342c690bd09d3245108f20632c5691b20e3a832cbd0b61a48f82249b13a28c4ba062851d028a2a40c8390220612226d210d61e48d0ff1ae588388b1106284428af3ece30cf10b0df3fc8d88922e5e8678c10df3fc879071965284d96e11b35c8f8af3245882f4d70df324528b115a9088c85386496e27c568813fc668b115e7185784394a2b43fc9f08325c5085985ea2a4d9b67ba266ba0e114318838de16e288818d22e41bd0b19a17a3244889d474136818891d4224ab13e0d7172838bf14e31c6f9131254848d0c91465288191d192224811072c42945584393623c338b10ad2742dc8b08b1e4ff0518c710a8589d1c60f2668b10c71c44848d0b740c2ccc53ec17a4488d0ea2c4528810df236648ad3dce70e70a723439cc910a1d42342343f0b62149b16210a47c4b8c12941624d9ee1363344b9031ee5e88191b21e348478e31a6658488a512e27c3fc5c90a206468338794743045189b2f42345188f2062948d89747d1911f09b464a90589465085185191221c2e49f09f23c294910c91122c49707517a2c49b0b114a548528b913627d1910b23e2944b8e71364e8324752b5210430d22c44387514a14a0ece70349ee31cd70e30b339c508520421a4469221623dcd308d1626285e8691522c47b22cf3))))
(br 132
(br 100
(br 115
(k 7 15 0xa71f48889094e13e888fa475252460fa42c6b07d082478518a710d23c27453996328659251c41f42c936121194b30410ee1443c87d11a0da1461ed0312e47c41c3d99a24292a220ea4282290d0c32cc4e9220ee27c368e20d61d45388d23a409721de11d38c35a424540a4a720604d22a359214341f47587b1f64e92a11718e3bcc10751c48689d10d0f629c810a7444ad)
(k 9 19 0x474858859662a41d4c711613e40c2b49748440c4693a11e538429620e20e28e85c8558d67d82ac519f69188885f45c4742e4713fc3ec2c4cb0ca23a628ee1f641c658c52363e84f8f71964183dcd713e4a85186729c1dc1c49f2cc4d9b62942cc3e8951721ae628ad14e12129c4c87b1366986d8d713a21a5389709d1165688f32c35ccd07d10d35c274ad18a57840890a06134348c50e2244578579629285c88f13a1366683d8d311e26c7d08f1944aa221b619e25c4d8f722a2542689d35c41ca72f42c4908fb16645c628629b6429e619e35a1a6998a0cf3151721609d494cb1112161623e9fe0ff234858c313e5c832d2116229d1d04b99629c389061564a85399a0cf27c8e8f31864788f8851965685893609742c628a70be27432c798a711e2b44f8ab33c2acaf04f1528b85588f0ad1cc4689b09e25d1108b3341c48885889d484408a71368e9ae12e2ac799190838fa7f917054a4a25c3899613e2bcb90710ee8e84e8bd20c2149513629cdb3bc45c8e87714e22e13225d1d3bc3dc8f09d42c9187f83da3a42c5b8cb1de1ee152254ff23c3fc3487723a41c91a4a12e8d84b9468f84e91523a23cfb0a90b12745288d1071964889b10d23a3bc990991222545588d30422e4e9468187b890a4a24a7d8c522a40c8510d0d219e4e84d0b623c5188d19a799c607a1b4598ef1152065c82d09a2344e85c8468e240c4ea4a0e227432a3a0da1647d045051164368911526283a86b0ef31428d030ef3dc4e95a22e2c44e84e8d223a8184e90336c8892a0fa2cc274952f4eb))
(k 9 22 0x4c858a0e2b4559111965c8539f64848387b94233c398538f72c44545887b19e7f84c9562cc1467d8a11662c48100d0ff28ca912516e2143d8a31324491b36c528508b11121722a458a1a22222c6915a0c62c48112a27c1c458a2e0ea27c5890d03e2bc8791b4842a45e8428af2244f8b91251624c9ae1322c462a2618a2a444827d1126427c518932c42c49b1666d9e61320f2132798811f6224539b61e6678a90f328426cb10f3214528ad0a719e27c8d8b722e20e264509e64648f8b116644c2c45c8fb35c3cc658a523e464ff34d030b105d0a7142588b90ea2343899e17a408678b14542fca50990ff2f415e5e90219e2e483a3a2c433c162219e63fca534c2c44484598e15c32873102264528b942c1122e4285070ea8e8bd1321fe58890889162409b6778224508c314a408cf121102294428791d42045d15614a47c5095223a11d284cf0a130c498d2156214798a911e4683ec7999e48c224cb1252943cd1b2c41e68e90b2062067f8db1622ac529327181f44788712a24cb90a91464089091212a5e83d8812842846907111d1365090d2225285289f17a4748f8ad2222ec2944d10d15a3a8209264c84a81c9211025c8711112422fc99234e7))
(k 9 20 0x33c558ea11241c810a327c1e64985687d27c55827c568d22e43a9220d73ec42ce709337c32ceb0b918c5b87f2041a4610cf1c51105ca2209f2e4558cf1d45b889186485190791663ecbd03d9364aa3e4d8909c624c34c4d95a7985694e2cc1c4ef0b717239c568ef2044544449713e204ff03c92a29c77a0e12a2ac568893ec4544f87508ca224a8891027b83383fd1137c7d87d8f61ee389150df1e424c909112063ec8aa363cc913244843889b17e19426c790b2166448ef2323ac4094a19e47c908c9045a3a759171e6176888679ee1962b4648c50c90671143a91d1fe5c8bd39c44c818e71fe3cc7d90714a2f41d48388912a648454c9222569b615a26c908bf1d64948e8cb09b2f4e30c93bc9910b23245c539070eb3fc3ac2bcdb3ec36c528bf4842f43fc7b132204e309f0db1a47597214e13e5c8993dc17a8e9de11228ce728434c464698c537c1e5111961e61883c92610e2a8a111f38c45852899232126648bd3bc38c508f31be7f90303887b1324647922a34c2a88b3ac126888b314a0e2458a107109e2e4eb1c6464779ee5482a4d70e347c8b90f0e31b6648f70a70a532d190e30c53cd030a9132838204e31ee29cff07b10a0d4248418ce41c5189b1327584c8c939cb1))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs h3 h16
  have h1 : 91 ≤ x := hlo
  have h2 : x ≤ 91 := hhi
  have hc : x = 90 + 1 := by omega
  rcases hc with rfl
  · exact one_case (by decide) closed90 hr hb hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H2.result
