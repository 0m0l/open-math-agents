import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H3`: the first unequal reflection pair
has its left end x in [90, 90]. The x - 1 outer pairs are folded and all cells between are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H3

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
theorem closed89 : ClosedState 89 238 (Nat.shiftLeft 1 89, Nat.shiftLeft 1 148) :=
(br 85
(br 79
(br 108
(k 8 22 0xeb1ee30c25424a2e2427088b97a09226c23242a1e385110ef474124ed069a2e43c778fb12e2f84c85f39c45c4c8b11a22f47082585d39c61a4e1ce3ac378ed14e46cdb0db21e39c538f12363b43ad170894647b9e610a2544e84a89d1da2f8bf12e45c7b8fd47c21c3b45f0f346c7288089526c7b91d08912a61a460be4747b91b22e43c588c5112374b905510a3dc7284ea1e4888e85111f3b43acbd1c23146e9011922fccd11704d3245382b5174447284e9e63dc7091d08539c155231b67184b83c8ad1da428910488aa474bd3e433c8d86a9f634c718eb1c236c354e70e137ca111b1ce2847983685742480923232132888228991c67e84488345c47c2e8ad3dcd7)
(br 102
(k 8 20 0x424811da1da8c8cf10b244204a10ed2c4244508b112e888465110eb1e2618b11e42843b4b145c1e28c8791fa394768f722e91843c78a121644691f246374f30ed0ed3f4868dd1ca3c4204f70509b642ceb093962235031112f4b903aa22274588bd0b23750103e8f30ea234939132e4589aa18a444568d54741273f4608f2164859071ee444768971e6404909c207f0f247c750ca3d48e8c50792144743f95a1228384791a23e2f4e11aa7c84788509b3043e4ad20e142215190ad1aa29c7f11b48c46c831011427083c8850fa4546ea2215a3050b3241bc488b910222e13d23085122538408ed20c444bf1aa13a7084889d4042044899213a2143b903374e9)
(br 111
(k 7 22 0x16a2b4888b9454728b513a3a4708a72125e85ea4617a8284e9e21a62c4f50d31721ea808a743c7d82447f1124044e8b115a29ccb0b936c2c4658fb16a3d48b8730f940c7091b33c0ea448991726a86b85e8f241c788dd1c236c7d8ad20a5081d5051da0cc818e11f63cc2491121e1ee43c8aa2e2b429ca10a136c2852330413a938cb19e4444b8419ae07a5388b9426883c8c107d46440c970b134c284e11ee49ce7)
(br 114
(k 7 21 0x324c51fe324bd202374214d720617a8282487520a658648ff34c688719ea1fe508828a10ea6d8224c112a1cc4b8b513a6a86a9051da678448b91a23044b8b51e649ce70491132844e9c215a25c489f21da2447f8dd16a1746089d1c63a439c7f9a23ed1d0d119e1a46e8771ea1d4719031420ea2f4818a130523)
(k 9 24 0x274e317e37441cef09d3fc274cf1b612e41d1f1ae10a3cc4ba4e0fe6a84290f46c7a88d94239c244224d51b638c7484ea0a14e6b8f90f9214768e70d512a2b46e92e1e23548a9c21121fcc91ea758568f12123a4424851094440f275a2a22a13a848f124644c8692e1d649ce705f3d449d210751fc464748911c22e45e8c340c4448488491347c429230cf40c5ea361d2192344e30d539c3d46498636c3546d91f18648d1111b33c81a1e5aa163cc4189918a1da5f89724630d2116a4148787aa4e454918b117e6a9030d124e7385889d1da7d8739d216a808448d11ce78840d1710f39c8f90724e658818818da3ac1cc83132242538d505b0fe25c53a2a1de7d881a3a1de7883a8eb47c509ba0f143c9389b1273ac39d1121a196489151426d8658eb1b647c36ca10b510a484d532449c40d0717e39c8f9c260842c8189217c3bd270853ac17cbd1174441e4448c947c6d8e10b139c7a83c8550662144e87f1226788592119e2c43f89d22221a0f48d92329c3a4438eb45d0f09919247c8087f3fc1ce8a89708d4242f5211191d24e8911e27188584a90114e7a9031e20fe708dd1fe508248658be38c808f514e39c3c4a1115444d70ef10a3ac8591721e49c7f9f269840c658921d4224d50ed1aa718659f214e7588190714e7083f8cf0ae3e44b90d1f638453a2220e508538e321628425d1135c2843447517e1e4588509c21426e9091f28f86991f1423c47589724e7383c889089284788eb16a25cf50450da0c42d91114e36c8383a9ce1227c84b996285053f41a6428ef0249a68882487a9de43483927236628c303a9825f8f30c118a6d8758dd4141d51f1112e41250304e892708648c51ba23e5c8ad38c47c42895172274569ae1b61d4cf11723e49ce70913e4f7)))))
(br 121
(br 99
(k 9 26 0x8d0792544b88b10d24c5289393a1262c44ea0a0d615c499222322243c9251264144e92737c9d12237c9291721a122468414c52fc2dcc91c226425c4289112a44d194544944891d1261dc8a8c936408d3b44891b1b22c49308b1b21dc5709349d2303b8f24544b8911168784983c97e2446f90f11a364f108b08b2c42c49112e364e701b04e9b24343b9111962b84149d1ac22ce71ec15c4c8a50d6102454933f421c2c43e92a41c458930772749189119c3fc769150854447c85291912245492a3a45c788810ed18a2c5231fc02c2444d0f23fc688a524e43c6f8e523a0d513515117364898529fa5388e8a514e46c918871221fc7f83c8990c22247d15a41c1263e8ff1b22b45299212249c4e9151be8283b907112474f14042c44a88513a1163f84e90210a8e9010570fe8884494e1162544e8a749c41c970d939cfb0610d229c608ef20e3848c8991d62248688c887132658f11221de1f4e70ed0ee4985f8910ee818649194450b07c91a13a6283b4851f4225090832dc274ff08913a8584690e3f41f47f9261ce1fc8b1b213a24c4888b07709e46a1e1921f4a70470cb2345390b45cf7)
(br 117
(k 8 23 0xb71162024b85721a1be3b4930ee1264783386f0ee22cc5101116434e711721e15c4a9b20d12362b48c9be1bc8389b35c22c4087938436426c8e96e4e837c971161dc8383f18a13c728e72242143390f11e11215c9b0ee5f83c85692e2fc6088f1363544a83b87e92e4289d47c23c3b91a1e21546c86719a0ea1f44a92e2244e89142c1e4748ff06725423c8f8951aa898489b61222241ca0a538308910ae19c8b88311723c1e43092e12e908469162242544888b30c2b44489b3641dc9d09129cf70ff0e22742149b2322b47e8d109331424c8b08942c1dc4988b3dc5384e89112e37c568a711645d0f04ea1e2b4d511e10b1dc4791a8484e9271fa4448c8e511a484858d91be11a2451512e1be6a84888d29c244ed04088d00c908ed47c244f51fc2548e87f2323f43c8f51a235c49c3b87f2b46d9091da22487)
(br 78
(k 8 24 0x7b90a16c3486f1c2404858970e10fe658b707f12e1e4bd0971ee448749de10a4c85e9fa0972f46586a8fe14a8d8f72028484c85ea129384c9091ee6f8424f71ae1ee5290b22e43c778529ba3b42146a9e26c83f8c11ee4946888990920a3b8912422548586711715a42c4aa1e3f46f97e0ce0ce6f89719641c7f9f607925c1e4f70fe2fc2351b21a0ce6e83c9be12e8283c8dd3f41dc5b912888748911621a43c8f72121e26c8cb1a225c3a4419fe076778339c22164c8358f737c3744da02818608e11623443c90f08512a31452877a4a12e6a9b22fd1f)
(br 111
(k 8 26 0x6c86e329da35d2310a224194769263fc214bf0e33ec7382896209340c7e9ba1da22d1b0e31e4445270ed1161e460a321da254a70cd1b23044b82596e3fc25cc31ae16e9386691e116708a73dc13476875132224938d5414244608791b22e47d8e708b1226e8e10f529c25cff0972c5010d90c225c428ed1a24d881825a2e0fb1e445a4e12e8d88909512e22d191274141bc4b95a8a845d0d01b21a8a8a70ba14e9191b43c4745889515a1165286a9121825f92711d15c22c429060f28d8931b68f8718d91ee404869150f7444162294f7394768fe12e126428951221c64c8d11120ba2546888536430422c4b9728f8429361fcf1)
(br 108
(k 7 22 0x9743cf71de46c8b86f214294778850be3c8690ef10a3a88f09311e25cad0971de448878850fb2b48588939c1e4448e211e2244b87f36c43c939230fe7884796211639c23cf71b616e878a72320d668887a2a14e7687b24416c488f112e4a823c790a52144b825d272245683c8672546d8428953c42b44493612e58a3e16e1167793209747c788ef1062248b899085474d7)
(k 9 25 0x4f1a240c3391523e8788b1c63847906e0771e43388791e3b47e8b635438c374648e93dc818b11da21a4586f214116428458f26b8878f710a93842a4221e40c33a0e1261267b90b1963d42048522236c2fcbd0f947c14a1c9921c2589011093b46a8f11fc23418a8791608b43d1507910a3dc4f0b71ee2d8214f704f07916cbf20a4d868a4e22e24e498850429264048b9ee22c538fe1166a84288b10210a498ce1261d43c83f91a19cdb0850c222c3fa0e21e21c338ed17e2365387f0853dc44a4210222443c85242404738a70ce848878610f241c7f85b1164046d93210a0f28786104921e29c8b1361262d84c8753f50305f8b611a2150313649c3f9de6086687e9162c423ce31e214e8783bc8b21e0fe78a2a11684830ccd1ce818738cb1263f45390911240c789a21861fa668db212404f707f1e23dced244484f73747190f17a3d4809ba4148783f9d260874a2a16e15a7b9962643dc669fa17a838668f70f71fc479da15a708568fd17a739090e323e43c849a21266b88c8498ca3d4828952123f4db09310f47c858951ce3f43f9093541f44c92519235c6d9071fa254ff0d524e126428892021124a87f0953dc769e21ce41c6a8fb1fe47c709233bc324688c340c97045a0e468ad17223cf711212e3dca70a73f438cbf0ad39c224e108b0fe14e38c4589343c22d2331422c7b962116778428913b41f4928ed14e3ec778b146c22c4388907d126434448e12340dc914542144592708d2c4568973fc49c488b117e3384888a91a3b45888915a39d090428fa0b6468ed2462e47e8b126c19c23d0f12e3b4d50890f248c24c8515a10a5882a9228981d84891619c5f87d1b63ec768d1212354708e729443c428671aa1124b8ed254e5))))))
(br 131
(br 75
(k 9 25 0x1822c4690b142444c2b50916a448424e71da4890a2f47a903126162738e3122749124045b8612121a4488c10611223050b44439424434a4a10e458629c635c58a461621d4489131ae548568d72024c8248910de47c244751c234c918488c1152928b732c4044a8992262f4f106b05e12c908f12462c4c704a8f14045888703347c3c4f7246618548911623c44799a0709111ce6f87f17a1e8808b1244898939de122254e52e41d2224668b9226728d71fe2dc33443a022c4779f21da424588e71263e481888952264264f11fe2e491a2e1e239c4891523e1126b85a95a45c6189290e2e4589a210e3dc7690b15a47c549171a239c6191518e7d858828a120965c8c30914445485886b2641bc338633e47da1e2221dc388b115242c48849a2e3bc2c4868ad39c1bc389720d62dc6d91148c4a8488a718e3bcf508908631c549961128f84a9f615a2a4668ed1fe1da748f91de4387c8892f50509510e39c47cb70e532c29c4a9b6112488729de2647f8888e743d19)
(br 71
(k 8 22 0x3dc3dc9b14a15a489ca678e71271166a8489d612278867a060611725a9110e533ce10cf404104198ff12a40c7584a96a6f85b8b942437cbd04109121c938444413942147a91f17a4a8ad34c34c4a8e922e10a254748f12d4314a9162056489920c22644887395221c58a1e10e076208549063b4589a20ce22c759861163dc548548da152758888911fc3246a90a45c23a329052323c4879be5f83084490d1ee184719111d6489b61032a46488d20230c3247723a11d2142d8772e47483151d34438d111110ee2f48f9c2085184768391ea43c649f60c2568458a92c4cd)
(br 67
(k 8 21 0x3bc43c779160e68d9110fe32c1fc549f61226d82a47f49c16a488a908b334608f118618a659271f6338768c91863a48783f9a22dc5f8539f624c3b4e740cf91c2324488851520fe668b10b722c2a4c321e1127486690f35c3bd0b08b0b133454a0a0891fcf10b126cf7089126314378a70590d232493a3e24e778429d21f68787491f1fc474709ee0de8286aa2210a3049b2120de1fced3ac1b43f88191619c4288f8ef2442448c8fb43c47ca90c3067444708ad216938488890fa214749e2718314451c2224888888ef4547a90b1ae2c473854a1e6984288b0a712647c45a361fc1a6429271f642c3f8833acff)
(br 95
(k 9 23 0x37274219272263dc818918ce1cc1ee2c4df2363447d9ca122848284429ca244858fe0da0ea414fd1ea434a90ad12147447c498ad1ea3ecfd0f51f672850a1a2260ea8e90d3dc24d0531c37c488a913a2f48283f96e1fa868ff0913e4508993c50b1da1da389011063c4939090833d420c651ce1267085089d3bc828778a14347f88e932608618608a147437c9123e4147f8e11ea44c30c419a220a19cd706739c8b07f09d20c8089912a3ec434930f90a635c829163bd0f0910fa1841ed091da22620c7f07d2127b8589be09b2251712a226878339863ec39c4e90d2a42325089b106818488c33a4224488a11624583bc748f12247a90f206434994543141551f0894543087f8c940449d0b06918a7b82e95222e4e83f89d36c2550909d07f17456861444246449da0fe274bd07b8a93946490f23a30cfb0913e52509b23a0ed274638f1236398670954344c86498613670874a161122146f0c115242ce70c71da4584488b10a47c4d9ee1128288291d2163947391120c4843a88b3fceb04292220c4e841857186818f51192843a48e916122358494f51423d84886b1422743f97a1167090507f3e4cd)
(br 107
(k 8 19 0x3f4758731be0f63393a48c19c37d0522a4884e87349c8881d46f1ce3e47f91f19e4283787ca1a5484488512a2444690d23e5a8809270d60d66f850a3e11224cb10f61323790d31c47c6f9091a63a47c9010698de4a8cf15249c8b0688ed24416c8b2220f11bc9508b2a447c8d3342368e91509547c7f8cf07316a3b8b709323e33c8b08934cf50549262444c89d0911065b8d311a0de45a1e126284358cd12a26c2a48d091424245011a6126244549c61527c8db0a92744141991d21e45a4a07e47c4191b22643c4d87092649c2344d99e1362347706742c19c8b12337cf7)
(br 111
(k 8 29 0x39c950fe20c6591f01e08c888a50452144888913a0fe508e307313a29c3f86f1c6295010730d62843a88910625837845264254768f7106244259e211d33c1cced23e404c70508d32361485087a294778f113a414748b51c622420d191328a8828832022447491d1ce4989181304989d394671321122444b0f120c274db162938474830ce49c3a845a021da788e730c19c378d123647c848f10893ec8b8a111f4647387f3ac19c3f8379a64348a92518633c3a4c726c072404638c121246c539222845283792a12a6188c9051d23e48b1ce0ce588809261422644d9250fe8aa1e10619c348f91123a4274c32321fc24444a4e1123a4932f42144a87486f22c5e8db08524c36c7f07f1f21ec808e720cff)
(br 119
(k 7 17 0x2d8730ae10a3785393a3e4454679a613a1bc86a4e1822144e8d33dc4047b9d617a26c4687b1fa4348e83f43c15c29c41a0673836c730db1b4878609d60de24c9d1f25b82651d1da244648358833dc91835a1e1121f448a021ec0bc2590f06d24c1731c20a358db1ee718808911ca44c8e8e91ee20267824c5d48c4350f06b1ee7183590f4547f11b0cf2442549d06b31c908e742c1244c8e909940c7391d0a12068c8429a63d4395091f238c8b)
(br 115
(k 6 13 0x1162b8672b4769223ec8c99e30444445a3e0ce758678731163ec7594e2dc2dcff0770a119c488c309316e4583396a12244ca743c43ca9)
(br 123
(k 8 20 0x2b88311a22c4984988d1dccf0e14343b9ca4541dcf508b3b43952511b44c404f10fc11a63a1e1e20ce1dc4699e69812a3399e6d83b93613a2947a9091b6246498f12021b64d86da1e21e748939161b62b47890f19226cd31fc1fc1fcc710a26c8d89321e7584e8d30673846584e9b68f87a8951160e64e85b0cb1a48f8928fb12c1cd0312623a2551308d23a8a82247311a464eb07f49c47c9b2dc2446789d0ee254448930cf26c2448b4140fc3f9011720ee4990f38c3943f8b112211a7c90f0893247590908d1125b8932163a4a7)
(k 9 23 0x7e0ce3785b8e616e9385b8ee0f515a488548359228189b0db0ea2dc548e60ce46c5499a2363345a8a916ccf07314e7f88986b19a236909011f60a913a3d47f99638cb71033a438ca7067a364048a8cd36c3fc9b0db0db19d271fc44992274498991d2294468234e51d21fc9392216219a80a460663a4919fe0898d6728729d22b5190ed0cf0ccfb06b12213a8288d89d33458a3a13a2948289931424c3389d122858748cd1227888983589648c339366383984896e11a2447f13a0f64c84c8de13a3b84e87f3fc4949b0468961222248089d2461783a49119c244b131c1fc38c8509911a2750321611a7a94e0f533c9534c0cc4d83b83f2dc3fc630c71cc3386f11105e19a638ff1fc31c46a0a26449c3f90136c1bcc303f84ca02434768f531c830e513a1fe8e88d13224c4894e12619c953ac3e410a699ca3d4748ed0679ca818678fe1a6474ff0ed23a638728d33ac31cad0e51da3a4758ff18a2a42a4e107734d010c720261848cc72c4162638199d648c548ad3ec3fce322c2068e8db0732c4404d30933c4334eb09d4844844989b32433c7686d96e488758e12b41fc818670d333ce30cd1623c47190522c29c9547c2743f8931251e22a48d88b2123f44c872a0215222c689f2678338730fe6d8214cf0b91fcd308b3ec16a24449899116678d33d410a24c4189133c818db1f62f4589d209113a6685b8d61f6588899d216e4986f31c1bcc30e50911622548d99e236789050f1344394d318648ca70671231fc6d8fb20a2a4459c614e1bc3f91d06f2544d8833ad0f))))))))))
(br 119
(br 71
(k 7 23 0x8b8790ba8089b1721ec8c9091a63e4878529923ac419ee0ba7390b0258f226c818ff1d634d1d11711f1e4c310b3541b2425190f73d4951271191ea5a8f121c4847590b1aa1c687872875112938608b60b63d48b12e828465231d645c449d21ee3ac8f8458f738426cdd0ed34c6a8c521633d1307911b25c264f119e12e8484ca421fcdb)
(br 75
(k 7 17 0xdf15cbd3e4fd10a494214c91053fc7084290f1be8b8244b736c21e8b8ff20a3c4808d91c22026d9820a611a2e8c91821c46ba461f2234638ff22640c7087a90115c224c508d39482a221232248c9d20e22145b88ba263a4e705311730482a1624246c828449b643c918e935422e449231f23ec3dc7691723481844a1647c42ce706d464cb)
(br 111
(k 8 25 0x48a0a8f8d90c11d4878e31f61fa4350110f12a8a83c89b12a454f51aa1ae498808c10fd43c4897e122254528fb0e624d211011f41121bd0124e1f4498751226d83649513a244244891d236c49a4a16e14a5f9ee22e236404ed1f24584a8f71d236c3a891202538448769012445388b1ee3f87683c88924e488f11aa1e2608e90952e426cfb3943644886b9da14e8f8459ee38c244448e93946d86b9263ed230a517e1f25e8e51aa3046e91912330c758608991167a8488891ec819060f21d23949d1820f2458eb0f52d420d211013e41b49b06f1fce10448f72743f8dd10a1f64d87490f232384950429365c8d309540c0f249a4612a5384e9160612943e8d718632c7a8b92651d)
(br 63
(k 7 20 0x3d85d1ca5f91319e2d43645d0cf46c851e20f67087b87910e46cd32023ac215211b619220c8888b88d36cc10850f91b64448917a10a1747d9192d47f9fa09d364448e11d60928d8879f203d0bcb90eb24c1748b08331cd5041a063646d9152223dc87842a2e13a858c11031ec474bd09d404e90791061747890322214a7b90f1260ba6a8e548c15c43846a321227a9961f20ba20c710f632c43c729aa26c1068da023fd27)
(br 69
(k 7 16 0xe710a32471839cc115c2dc9906398261842a3a10a8c83d91923a0f7474e317e1ce4185f8990f6919fa16e3f4f50c101f2650b1231321c4429f21b21946783d9ae2326491d0c91f25f87c81f3d51b0990f63043e89d1ca38ce10a51b23b4428931ce22a8b89d3a41947a8c11723645a8e51f63ac3ec8591b464454d311b49c2852312338cd5)
(br 105
(k 7 15 0x571361122784d8be1ce3548b94e298c723a1222b85f1ae41415c4ca363582745f08f8ae17c449ae3e47b121117414758f90f63547190e1361946283d99e1224244e8b546453a2614e49c3989d21e6d81ec870ae10a638cf3dc1ec13c6b0ae4147b82790e6588789b20a17c1ed251f2484438439c632c6f)
(k 9 23 0x13c1ec72a3e2445098235c35c991fa26c8e8e61841cd1511d0e67886b8c91224282d8369b235c788871221825384c8911cc0e66c8c122a14e489ca87820865112384828439363d4b50cb10921450887a2224c43d1f0733ec16cd91fe4e84387b38c0b510e26c5f85b8833051b20a44c8f8e68b821873073214214bf0b70ae42c8f84c8f609e6492210e2442fc9911a608278850e66184284318a3a47183c8e68784a85b9221ec5a8b616e29c6193a0e621c379960f63044290126d030790e23040923990a1ec40ce51aa0be658f9017cb51ccd71031964e85f89123e404818f906d8f22445b1068da4e0c944c8e88e8f239444c4642f46c1e4359221821124c8711864182b8630c320c399f60f21c42844996e47d230e710647c468c321610a8ea061322fc388b71368087282786f1f65b91b43c1ac3fc4a9063f48691d1261bccb04e92a182358c523a3e4708f60f20f29183ca3612146c6b06523e8988992642c4d9ae09146c919110e14547384891540c4549311543c26d013a4364848c3123236768d52261424988998a11b2fd010a512a3d8399f60da858399d24388188c9961cc5a9132023ec4e8889222462447b14e42d0531c18e3d91d19e0f67491f04f2142162785732c192488e10fa5b83588b9062265ba3613a7e8488850831d24488d29c24444a460ae13c5a9360fa26c4e9261153b45a8c10513748b87d21e4042d51d0913f44990e1820e54447b23a3e47e8cb4141ec438a713624ce30438f22dc214888e924426cc12e42dc15c910fd122438438cb2d44e8a736c03c7e83b09d3a488874a022144988d8b510a5c9ae7b885873085314418fd08929c8c88ca0618a438509ca11b202399ea1ca4985e83c96a3146d8e11aa8a8428f509d46d1f11b22229c2d86310a10a498833dc24c45cf711242c8093617e0ba4485e9221b46e91f0dd4642149b03990a26472a3a2324e9b20f22fc4389b38ceb)))))))
(br 117
(br 71
(k 8 19 0x11b0e343c30cf9069a1e858209aa36c708fd38c5488b0fe42c808831b62064b9fe2163fc6d94e21e8885f8ff21634c3389710b29c6a8e11b68f8628d910d0ea858ff12629c2445490947c484e11163ece70ad04995a2fce72328985f8e31b247cdf0e318a07a5687f8669f264836a3e1ea5387191f1222a48708741413c438a942c19a879aa37d27042a3e768309090810ea6d89119220c3e4b524e1c214ce70e722c7684694e21c7d8708d344c2444390f42cf711d192424324f715a39c6d87b9d21092b4469271c6878939be1926181d45d10e7f88e8f51d22b4830df12e324d108321e5388e90f35410287a1a3b517)
(br 83
(k 7 17 0x25443a4e1ae4045f1220de35d131271fc8e84e9f624e44cf706f1d24443387f21235c5c8f745c3d42351740c2025ba160673547c90b0a635c8283b9192dc6891b0d11828ba1e1c6232879090fe344709031b66f82150f1be3f4709ce1be354354f922236c808d91c22e47e9131a28f8828db07521c7489912a47cff)
(br 67
(k 8 23 0x6e96e568e721215a7f8628ee40444822c2287d1d43087f1125f88087f1064245f9ea46440c8b9a21b625c5f91921234c4aa1e12a76843cd910f24c7f8ed3ec3fc8b88938c3fc639c221e3ec7690b1fa38cd50d918a1dc688f515a2444485f8fe1ce354709053ec19ce321e4652710b1ce45c26c71a1e6b88586e8d52b47f90920217a7e8db1f20e2768569c22543ec474852164047e9091f236c6a8ed494404858fd1f23fc8487944426c7f89718e8da3e222174648f90ee15a21448a3e3b48290b11b3fc6b9ee23e2dc638e51ae34c848770de42c448448fe0fe2244297e3dc1645e85124e3550f1da24513)
(br 63
(k 7 16 0x174178f51924743dc8346c3880fcc14943fc3e4f722e2fc509092b444c3252119a36c0bcbf18e3fc2223e9ee49cb70bf0bf4943887b8e12b44751f19c19c8d85ba223dd0f06d85d21e44cb718e474d509d0ba2e4348711172a44888d3a42248091d1da3fc868d523e7e886844a3a43cdf)
(br 65
(k 7 18 0x8f8db2fc568f50d742c31d0307721a31cf705f8de3dc8f8d749c35cd112746c13a638570de8c86387709a2744985f0de7f88291912736c7f8d11ea35cdf0df18620a7c8ff216234414f745c3dc498ed1fe7d8789192363a48590511f3247d8ad1ca6a83b8d711a24c8b9272063fc464df43c1342b8ff1fa13222cc50853dc6b83c8a924ce7)
(br 107
(k 8 23 0x1271ce4645088b9161cc24c6f95224e4d8e51221f2428459aa20a4c85692a23a23a8291225c20415a3b89549c488e510a224b5082a4e36c4892510a3f45f91143424c26d011aa38c8f9271224645ca1e23e12a264749b225c3a90f08523e0fc878db0ce4e83b8ad1a24989144c2042b8a92222844d8970db47c4ca360be12e2048ba1e47c1749315225426cbf1f224e4490d42c1f28f838c4f49c8683a8891c65f89522e43c8d11b10a1f2324ad1b63b4f7)
(k 9 23 0x11b2b4718851f20672b46a88d1ba0be8a8429ca7381646e8ee828ed0774342b4fd11b1d22b48b9fe1aa46c46cc90d112643c40c499ce569010e33fc7688d88f95a3fd2111710a47ccd10f15a6d86e9ca2322146e9d22027e83ecad3dc97049a1e3948d8db22645c6f11910a6290b1c63ecad1271ce3fc2743aa423350105f254404db0c912648838c4c8db1c23e48c8811f6568913a410a17cad12239c1fa2609d3fd0d07d95a3b4548e30ea3fc489fa1f61d22b44d9fe4343983f3941fe2244f1823646483f2267b83b9171bc0ee628d90c23547b83091a3ed0f2dc3fc4e8d11f613a8189b0ff42c3fd170f744c26c991aa1362743b8be1c639d1f0b725436c6f07705d1323ecb723e25471a1e8e84a88923e15a628fd13a3b48688f8850ea4144d8b74741dc304ff11647c4ea021d2488344ff24c0ac2991d23e4341f84e90a2842344f3340bc93817a0221656a3609e3fc8d8771263247683f3940fc8f84293a3a4278951263384689b0ce22c11a56a3e23e499131127b83c89509e3798e1011e44a90922e4641bc488933647186c84b9c61843a8719162749299a10f23a7184a893102808bd1c2748338ad12211c5708b1c2434448931368a84988b24e1d44d891212225050811261f43a8891229088187513a464224d91a23985689521e1161bd1d0e126d1f10120a254489da1aa1cc8d8ff16e24e37849c6724c1bc970ae6d9be1c223a3944e8e63f48a87387389e2f4749160e622c3690b0c65b815c6c8e61d46709b0e68d83088c93a1363a8d949c26c2847323642c939120fa1e44489b43437c6c9030d92069391f1bc15a2c84e9ba1323790923e3b83b8ad0fb0ee40d1d19239c8690a136184378771522023b48b3fc2dc3b90b11a26c1d48fa4e878398494732dc3391b1161167e8770893a4f707707d1bc22cff11a43c2b8f738cbf)))))))
(br 123
(br 71
(k 9 24 0x233045f8963e41c29288b31403ccf0691722943703712243c6d8a51728287084b1b69186f8c519e36c48a220851625ca2e172858494db07533c8590f1ce18a5b8628b10ea5f858a2e14a384589b23e49b11916e3f44b8728db1c63a47a98a2a40dce109b364458429626682589b0ea254ed10f1222b44da121720dc488a51c2424549921f240c9285ca420a68f87191b4442063d89148c86856a160f626d170ad19284a4e0c23647385b98a0c26686e9c61b218471a4a112848ed21c23e6d83724e0768685691a254818f9091374769a60a9244588dd21a4242c44089126d010890c219e1d46690d2d492854a2e37c1dc58a4e1ce69843a1610e848ed32c2a44184597e3048c91f22e10331430a3a2b422e348a53243250f0b521c658d30a936c4744390f42c185090754044b9fe0aa2447390914a19232c6990e43c32d0b0813fc6691729c39c7291704185624ced02b3747085c8e712242c8691605e698448ed42425c3f90111222c879f621a3345b8d329d13)
(br 111
(k 8 19 0x4f24d1d22a15a38d2511b09e4d8278f616e3983fcb722c3e4528ae19e11c5892314a9382b49112a1224d86089d4543e4b11263382791d07e15c5288b0e3334618b947c2a4428a50cf26c5888b2323f88d8a91ce2449188311224c2c45492a11220ca50dd1f239c768fa22cbf0f920a19c465231da2c47f9ae1fa3343f8b72323fc3f4d707f18c7385b89b304464cb25c0d61ed0509b47426c4e8e60ae528769161365888186b13625cf909723a2144887d4442244b88b1fcd30e70ca2b44981708b12a24c768863fc4947b0952c41fc3d93612a26ca53842445888b14a274a7)
(br 141
(k 8 20 0x47c8d4448e88e89e2942347f0f916e234cf05ba3a5485687f42c4447c90b15233c8091223e13c3f83251d33c7691623a0fe44843a167884289108b1fd230870fa4443390b12222c4494e11635c538a519e36c0c6418cf2450f091116234314890b614a8997e0fa2fc31c589162a4539fe16e36c7d9030ae15a3392e11a37436cb519a16e6c92715225c1fc8914e8b8808e91ea36c8590f10e3fc7e8f11f647c1a4339ba2a449c549620cf49cd91c2112899260f92dc14a7299e30c8588091d3fc204404ff126748348b73841a4d716216e8b86ba3e3b49b)
(br 126
(k 8 20 0x11633c19c9b14a21c294c708335c26c7f0911620fa5297e25c22c4890d16220cf509110a29421ce71da25c89048885474408f50db2c42dced16c26c4289717222c419fe1fe2147394e15249c2691d22a25c588b527429c528971121fc7f88732c2744d8910b62fc4585f8cb22491a0a1f22443b4b10b13fc708970b529c1fc878bf14e3847f94a2751f0c30912a41d49b0a50ea4e8970bf1362e84ea121ea5385285d4141f4489da12e224668bf1fe708449728882e89b1f245474885a2211438d1d14e3b42fc4489b44c93)
(br 136
(k 8 23 0x10a234488892444e863a162b440923112112428939f26184d92310a2440fe6d91a11a8a90b10e3084486115a214930268754949709d02b175130a51222347390d10b2b47f89d09113a42c810ad25c26d1307f0f947c892d445424c9190a274418913b42244e8e111a24c4b85690e136858ed0bf0ce488fa11a0ce4d89107d21c21c3f91221a4b89338c0ea8e90d15a3344688ea1e4a83fc9b12324c8a8a509d2444386195a07e2b48d03f15a2349507b15a2dc469c213a2444b9a638d0304699a434738499d212e5689d0973644a8ed45c43c434a5087226498828ad2741f4b711a0ba4b87683f254fb03d13a18a568a522615a4a8910933b464a120f5244438d711a1fc8b91324e4347f87da3e1126d83c91324ca7)
(k 9 27 0x891ca5b9fe45cdd1ce3648520249c52842895324244f90dd10e2349389113a294254ff0a542ccb0dd0dd2dc808cd0cb39473a2a19658865a0a0b7214e31171fe3e45892613a708414b51866b85a8910fa2c4648e112a4045286104a9c2324c3095364182468a53ec30cd72b4196408569f224c648374ad2945888d4242d48b8fb0ee3fc499b60f92341e4408f926c335050c14843e4a513a0752344e9521ca3e4828ad1524988784ea3a21c499e215a1ec429ae1823c48e9ea1222a45289b40414a91a120852944e9171266c8788a915a42446856a0a364528bf2542dc4a8ad385250a50a5474488830f923a4384696e14a3d5231f645c8a8b10670f60f62e8b726c244c90b7117234588ad152498334c904f0a63fc568b105730d1d2541d44088e94a2c49d0a923234c8590908d4544e9121261868191d22a2944e9c27484688e9252741449521216e13c42cc71ea488db04890a8f8124e92c42450508548c214c908f8f648c2e88535c47c9290e10a2549288745c3a44385893648c828db24c24c4187710e3e9da1ba48c9291f10a1ce4951d0e723a364938819c2424ad056a3a8b83d8dd08d0672b4e521249cf907b0a91d2429fe14a2145b9da19a4948787f23e8982a48524e4046b8e31622947ca1a0ce474668a91ba3fc868ed4148b07d8c1162568c91860e12dd2519610b2dc659171f6768659f24b81fcc10810fb494c31ae18609e7390322e6592707f48c6481f4850927c83b49d182324738fb2dc43d0507f42c32cff09d24a70871a020fe1827f9d236ca7))))))
(br 115
(br 69
(k 8 21 0x8b8ad093474588749f61d28987d98e33c08e6c8b51523c47d91e434206388b51e23847d8c749423c678c73f42c4549fe08220c4992523a1627f8ad21a45c789be15a15a8992508f45c970a922a3c44b8c70710566f92521235c56a3e16225c848e31526a85885511a162628d51c62a42a48f43c40c6786a92638c588f91fe37d2711311323c8f8ff0a73ec628dd10d31c6a8d71be12693854a1e3b4b705687214e8f91318a0da448d512115a938899da21e1a517091226588ff34c4547e89708f40c878d70a92fc6a92708f22419cc719e1121e2538571fe698338832c50b)
(br 75
(k 7 20 0x60a1e868cb40445d1f0ea1ba589150910ea43d2508f40c32c929091f25e8699093b447cd710f1fe7488f9b221240c709272b42340f48f1b22b45e8850ea3b4d510f11e3fc7c8e115a34c848719192e4fd0a71623b46c91523e4643a8ad37c1824687d21a3f4848ed0e90ea8588692a45c23426a4a355110ad12629cfb0b10b1314538e11fa1fa6c8b71f63b4e5)
(br 105
(k 7 17 0xd62548d13223c5698a15c1ac890891fa4d8638cf3b425422491044a3e43c7f91e1ac40a020f62242b48521a3b42a442922254d90951b64443e8a914220444a2a19e23c8784888f0fa3b4928d144c7f8a93941ec3385711226cd709b073454678e509b4346b8f91da5884489910f1ca4948d0e523c1ad1d1fe3b843c5f0a522238c7e8ed23c8b8ff21c23c2f87921638437c8f8950fa399151111dca7)
(k 9 22 0x4043f44a8e522a338339152142148689e10a304f110d216488278792d410a338b54242d42d42d501101216424910fb3943051507296a6291909348431485206196588ce16a6c8ff49c206418339ca0ce6e91f23a0ce808d51ae3fc589520be3f44d91d21a45419cf10bf40c10c338c13642fce502fa4e1da5fa120aa13240c7e89b17c3a9191ca678938851527f8e608a91d364791aa214548fd12719c2443c9e21721ccc11033fc49c568c322a32c6d8b11aa206339ca2d8f221c6709e808912321962448a84c96a7a8369fe16a7c8439d21221ca608cf1f242848a120f22445b8338ba214fd07907d23a338e50a7244f10ad11d0c42e8fd36420c3b88f10e364a903c88519c728d90864d83c8d916e4642d819c2b0b642a1a0a11e413c338da434428b5152818609aa0da2447e91d125394474a91cd0f1150fb1524987b0b743c3ec9b0d613633c4291545c5e9190cf1d436c45467142304879b210626c20c930fb1ec3587540c204488831121ac19c3c92626d1f0933fc10a15c8f8f23fc608e61b6284488ff1aa304a710322e47ced0910ce304428a71023fc5496210a244768a711539487860a0210a3984d8b72250937c37c2326f9ba1f43ed270dd44c37c6d0432b43143ec792342b4b10df04a8f224d2712245d0d0a11267e8729da1272542a4a11252343d85488d244244938fd2264989b47c21449c73152434499fe0fb19e338b12223f493a161be234938ad10b3043c85f8a53141e4750ad2c45b84c9fe1327684387b10633cfd07910e19c9340c2063387924e32c1cc3e8fd2c4728b610e2547e88d09b2b476a121223f44a8a110e1dc0bcad12619e2550d09515a8885889310e2dc8d43cc7))))
(br 127
(br 69
(k 7 20 0x4c8618991d26e87199246c264d146c4290d13245487909216162548f91fa3c4bf0bd1322a4b70531ca1ec428549321528d8b51fa6785f8b11d226484901123162498429061e28f90503f2365098e0920fe3885d24a3448287b13213a5b8fb14e45d130324c71524287e88ba363887b0fd2dc16e549ca6b8808c919e3947d8e321e4785e8930b140c509150b138c8688312a3841ed050b748cdf1130821747a92712a414d3)
(k 9 24 0x2a489863a422f46d89709740c878508973f428433c851267887490e0ba3a44b9131b61b64c96a12e2d41e94e0e3374768909da4983fa2e7484c83498e25d0b09337c43d150993c438c8a9b60d28f82350f2a41d24685693621c4ba320fe0fe4397215a5085489909925d0108112625c4394e15a708719152423ec708ed24e3c42687f1623a4c930437c265150df2a44044a9e21e2908569f643c3c468a3a1325386fa06111264b50ad21e474788a717a7e8808591e27688794a1622a4e30f11da37c938951c238c58a32106314708fb21610a548ad1114044a854a4212e819d24e8529051c61e26d8a121a1b69084e96a12c5f88712a0d61fcc90e92b42367691117249c868c91f636c678f90c538cb110318e236878b12a412c2145487b35c438a515a7e82584e88535c569be08a2a4508a51622544c8ad4050903085b30423a404c11fc23e608ed1be4288791b2a4314648ad25c8f0c90b22b44c83f8f91be3b4970db23c878909ae1b6808314678c73243f85922a27442cd72022b487a2612e1bc33c8f25444c1852110f1fc870a9097104439111327184b89511a27445c548ee40440c8f10e829a60e6274324909091e24287195a2126f83d9620d2324e11091627e8499150b2324c10853e412638c851a65c84289513a74837c7f12a0f66796a0cf1da3048516a34c8f07c96e2545f91b1ea0e63b84e9ae34c35cdb18a20a36d2706924c589521361424187d12a21c6088f404294468a113a5384e8ed16238c4a88f25ce5))
(br 111
(br 125
(k 7 17 0xe522211e6a8e12022225f897088919172394d52540f6889d219e35483052a02448888e11521b4b10d912629c608971c64845f8e50a72c5230e50a74044191522243c3f88092e12a589b61124047283d8f91525292741412e3984aa4e294ad08f10a0f252891a362a45885491521e4647292a2b51d05b99a2542dccf06716e25cdb08792a74872895232829271622b49b)
(br 129
(k 7 18 0x1050f623e7c8244f93b420ca50831da15c4b09519e5c84190f45c3e42387b0ba4348b11e1f2889150f9122294348d32122e50104b8965882dc9104645c4289d06e0be4988f12a0d22450547415c2386709131c2a5170e525cc305708b30c5887b0950f28e8e6062222414b50e64342943a9da2c44048ba3a23c9b11f15226c258e510640426ca512e2b4e1)
(k 9 25 0x20a6b8670d745419d0d0fe3044a89319c608ed21227465a021121ccad0e315a4585b9274943a4768ad21a4147c9a618638c414a9212255111090f5454549620d915227465a021fc5a8ad36c3d4718b115a4b82a43fa024786588910a3d45e86c8891ea23ce311524c6d8b14742444285892a2243f8448d91aa3a48e9261c67888b8fd2427685891d22c45c8f11725d2311521a404659231f23b45e8db20c49ca71010a912225c4d899126718cb0a92424645b8b921249c5e92336c30c2a51716e36c25448a466c81388486e106338c71aa0ce4c84d8a92324a82e96e6783f92320a33c7a89312e4042e916116404659a611122e718db19619682a2a13248c36cd92023986b85d17a414a10f92464746a89529c25c4c87a94226c5688f2022a4b143c7081265e91914a354708a14545c89b0f5434888a711e43c7c88e8e114e43449cf922a3a43d4a92226c8848489f2454568e533c36c284d512e24c1f4f909b2941f4529c21c23e4810e120c1fc709161363d4508932dc2244d88a95a6783a91e1364ca0221a1d2448449f2464788f511e1ea8089b3b419c3d5171d2102638ed1ae25c539628d8384254479a6808cb0791522f4489091ae828dd1a222c2451909325c53848a4649c8786c8db0d142436c890892363c8c307f21e9188d906246244588a14648e8699191c22844b9527a81b4890912c4618589052a44b88b0b11aa0ac5488948c30cad09110a31c5384494a23c76a3a1122a4830bf16229c938b51224249d0a124cfd06592226c5691b1da1fc8e88487f36c4748f0b929c07c6a8ad22e5a88509112622476a462322147a9161b62a48b8a12c4f90d70f92448784490f4148b89b15a3d43d4b50ad08243c3694a0da768244459fa26c7a88f1ba8e8122449fa43c9338c16a6b91b12222e418730cb2548787f0b517e7c84490f12a9087c97212a6d86d94e1f2225270e31b64d8973c51f)))
(br 107
(k 9 20 0x20a4451f23a0fd47c1d86716249c538870de6989920243411a1fa4885b1328d8339526d8c710514e49431cf10c72362a4f506711b1b639a1a1ea1e23d88d1262d826c671d22742da020e62364e9da202718549f21b23d4718749523b47c8c722c1bc1bced1d23e4469a68b88d8ed20247c7c92e19a0da6382b45b8da6992313226c1a645927132338338d918e34c9392218e46c6c9271fa398338c71b2264508d34840da4889511a2244ca122360da6986732c1ea3688da3e4b83388b24c3a47e8cb1623e43f4cf2a50b1272c43687e93a2d45398e1624282fcc73c431ca90a92443c4638bf13a2a44f21613a39436ce91da13a788a91cc2fc39a020a92545089316c0fc2786f0be4044888714e284d30ed0892fc708a91ba3a4728f922c1bc3a4ad1e24b84048b9a62a43389311b31c5682d9161e2938970ad37449cdb0c714e244f947d130fd09d1c6728a703d9fa13238cad33c4150d0c3404648589011c625c549aa1211fa404498833a453a16106264498668ad20274a460a13f45690b2464351d09323a13680a2e11925c4189113234c7e83a91611620d0d1360991d48686b4742646595212225c728a923a31c930b129cf50fd1b225c7a8b10b92a44684694e26421454a3a1ca5686c8b12022a50d3e42844c8851f21326a89b0da19a8b84d892a2e1cc9d03f234174873c41226788712625c14a4da0219e5a88891b47c718b136d0f)
(br 113
(k 9 22 0x338338b622e81891152394425010a90548ce938939e224e6c90907f3948280d84e9c22a482837216444478471054348ba065b82f9160430672143ca061864e84388924442c4391d20a3b48b12712140d171051165484c8ed22e2a43d83387722c6188916c7e9262945b8c91aa36c769110f642c9386721a3847f0671322445292523e0ce54a461231dc939191e20fe19c7890e4743d8990b124a1ec5690114a8ba1e5f83f86b1033a4264c90e92443b8e520203e9388091e1bc4149390e2c4d308f8d32d4818939221222d84886713a9086995220249c338f23ec34c275031528b8c307710319c6a8e922e24a9187e9f64281542f8ce3ec858e52063f86a89908d13a748b11fa4584988b13a464488f12164148e8db13624a2047b43ccf11124a304494f510d1225b85c9d2384768479f610d43c748ed1c223d010b93f42c4dd1ca4b88e92316211e938939ca206438298cf21619c4789923a2750f16e36c43c4ea0a3a423c5b8990853a44e90534ca7)
(br 125
(k 9 19 0x22e3f8b11da2748e88920a0ce1c23c87f1e221e4b90513a0ee3d4e529c7490b1c23f45091b364448ed13a1fc4391d07f23e274878e5085464a71526583f8a912e15a808891da5b83c50f09e21e4b85393a2841368796e1cc1fca936c40c284499b22268a88f9da08944c8b1130e21d85f0ad2741b4950c923a4084585b8fe8587281d8fe2c446c729261826da1e1b61923e47e89b142444d91d238444845a161ca76a4a24e27422d171fa40c6083f8c12dc82a0223e214224b71b246c888e92a4bf21e3390b0a11fc43c689164142545088b10a818529fa0a543c9d0670ee4644751b1fa43ca910f14e2c50903f9924243450f2dc40c4191a2062143f8a111a5684e87336c274789121b20964e8a920a42c9b0cd09e12a3385a8fe2c482a02679110f26688896246c7484588d14221c830851064a83d8834143643e4d520a3b4748952fc20c749fa1e246d0f12e079152679270fe224b710f14a21c4e89519c2345089510e6588d858a4629c878f93942244d869071364274e909540c254bf08932c588e54043745387e8f13545884688b3b41f4cb0a73a41e46592a3941850f474c7)
(br 109
(k 8 16 0x1e20894047f12226486a3e33c6c8a11122443f9a61a6478679171e247ca711725c1013c45f8ed45d230e514e3c48b87ea1247d2712712e1e4f503f89717e47d273e41f26c91514e14e7a85ba3e23e2750111d23e7885f8ad23c47c4e9da25c3b4808539ea19c4ba2e07f45ce908d12223c3f8729011222b49312726449c8907f284cf46c3a48c87497e1d24d88b88d4244049710143423c244d912e404549f20ee3444d88d12e0ee284f94141b247a3e14223c4384da2e254468973c419c3e9172c50f)
(br 129
(k 9 21 0x4447487b39449cfd1f245c43cf51820ee3e51f10f0e53f47a8e922e4385f9173c43e48f9171ca3a4a70a53b41b25f8e50d24143c8429f23a4848970d91a28b91e3e47a909226454809171d25387a83c9d23e48491f1e24748f1a20de2b4e50f11fc45c871173b4cb10f20247c8e91b1170853e48f8ed3643a49d0d13c43652710124649ce51fa02b44ca92dc3c4a1099095132294a7152284e10ad0f212e8b87104294e938b508529429c951f21ca468a113623e4882793216e12a264e91ca8788e84ca1e1ba8f8ed202478878b712e439a618a11b3247c8ad12a29c528991fa236619113643e4428ad0e21ec418990830992b4fd0f93c4dd04697e748468d90f53e47887a8d93142649314e1b261a1e09511a788e921e21e7c9a621e49c8f90b2c425446c9110a1bc8691113223e2651714a7685291f0f646ce131c3d42547312612a489131521fa8c89d18646c23c8f8fd24e264468951164342644888d1428d89d1526e87e8851321a4658b712a404b9093932254508a911a274e10399322547e8a92222748c8929161ea488b943c334284bf1321e44048f20a1f22fcfd12732c4a8274cb13224c5091b384f103b90a1ec488a71e22028d8a10a121e5b88f06716e4a83b9152b4e508510146c888e51163f44749d3b4cf)
(k 9 25 0x6390110f18e788e91f23d41cc8908d13a3b84e8ce1da31d170f121e2552707aa02324568fd25c46c1548491b31c871270fe13a8d90f21a538848c124e45c5391e19a244548399e21e26587e8f918e938808f91e226c7f0673d43d4a10a11ea40448927192458f5284cd19612c42c5f0ad4248c8fd0e61f2488a515224a4d9b22e43647e8bf22a274549a21aa45c8592309d0f22e4d90d528430ccd0b72544d9e209b09513226cf51222e4d91628086a8ad44c355050991222a44587a9262324a87e905274474858fd2024d8b107718e569d214a2548086392626c8a88994222c26c6296212a2448d8931362c4a90cb3c4e543c7699e2223f47a86ea4e1ea254c70f538433cf109d12a8087e88f14a7c8424e910933c2dc679ea1ea394fd0c51aa454a70e91ea2744a9b224e17c8f08f1ca2c49b04d9322c50143c294ed04248089b162879d231c768a712e3c51710b0fd37476867922384254f113a22419c878ad46c588509274045485ca2e26d1f0cf20217c3790523e3b43b8bd24e1da8b86392e18e788648f10939e24888f9fa1425686792a404b70cf3e4384689191d25383f4cf43c2443f88099e2544b8bd1e2728729011da29c6791e8987e8e916e21e3e4d91ba38478872a4e1e28b88b8a718e43d0b10f3d445ced21cd3)))))))))))))))
(br 71
(br 117
(br 121
(k 9 25 0x176638930bb44437d151b23d46589f15e15e438898932062c44f9ce11a19c768631361dc5d88743c28c5789d0b632c5d9fe11a7891d0f120439c749a2628f50f14641f28c92232c2b5130672c42344d9154444552145c3848c88d1ea27c3b8af07743c8088716221e6484843c8ee21c5897e14673a3e15a2c47092e0813b4314c71ce24c4686fa2a0ea808489762262048d9151ce27c58a3e09119c9087933446c3b8873fc4b9fa0c22ec2b515040a361c28f88d22292890a1207a2051305b1ce4d848448a328788c8fd45c4449289b1fa27c3f48722e6684687910221c530a315e274274cd3fc2b4973dc3d48d87b94645c6388f95e14a6c86c8a543c244e709f2741ce6c8c745428c4e91a13a2bc878f53542049742c9713a2bc888f71b217c17cd10d537c5d8cb0572fc43c2f98616243d1f05f08143c8d0e50be7e87e8528ce2344e99a11a7c84e8a50c22346591149418c618e50c24448b88d12e638fe18a18c8c90f1e21fc465250b62bc1d46298e4840c53c4cd23e40c0e9c218a86828c7526c034519fe1624b8454751221fc4fa168388d85f93a1e44145f9ee3fc33446a2e22a3783c9ce25c25c3f91d3746484886593a908668911f24442752110e3244ba1e5b8568a50d247c378738832c4888f70a51625b83e8a50610ee569151fe494708e516e6491609d1466c8f518e24c8f89f0932326f8499fe1262c4519ce08b464c90c913e234bb08d12639c7f88b0e27b80f84f8720b2368ff20c40d0f1070b120c8f8bb0b6374468fe14a1d48787121c47c7a8ad44c3dc7e8c91b23fccb08d1622748da220fa2b49749c41c2dc8da322346d8a522214a6184692702e638cb11914a6c8489ea1224849f11f0fd1d4468ed344a7)
(br 109
(k 9 25 0x8389705745c6f87f9020ae6182b88c91d0be6292511110915c751250571d51716215a7c8c339c42c73a1e2168d843cb712e21c338ed1250f92b486a162122ec54a2e10261864a0e46c850c513a0fc2b84f97616cef092a0e3bc42c570f12ec325050ed0ae5282b9be21c408428b145c0f2404889a23bc90a321322c50d10b46c2c45d8a513a8784c89d1de3448ba126c8f9454788ef21226c4f8df20a152888bf16e2362a44ca4a1523e82b86d4642a436a2e4342a48ca3a7a82b869a1639442d1b21e4348b8b90852162ed2510f3e4365210e50f24249091b44c770d91da3942ed131fe43c8d8528318c22750b2bc3bc3045c88323a46d010bf0ee15c739f20ea888488390ae2c50d057242858648648ea8485189937c21ce10ef06e4e87c92113a5783b84d0ae7f8878bf2223bc7f8c915e5d809891176265070379ba16c4688499241c314ff45d1f05d1ce1ce4f8c923641470887a0e0f23b84087745c49452a1a498909050b14546e8871de214455090ad0f23f4468f90ad39c4fa320a64251d0b944425c424d31ea14c428c910e838488b91f24445d89913a8f89087524a21c8e91106e3e47708d12e4146ea361ce214828530794645d91b11f20c46c5b09d44447c9912e7f8488991622950d0e724c3246895e24a122275090813b45286706e21c8da1e21a3d47792112644473841a3e1064687715e1da2d8ff12e8b9ee21e45c464e91aa3748692511744c5f8878833fc4b88fa0e3bc13a878971a641cf707b9627a83d5252421dcb709130c7f11914a1d22948a95e3647a86f9621068987a9de10a838579c20c2498234af47c4649f07b8f22446c89d444a7)
(br 73
(k 9 24 0x5886e8fb1825b9270f13e43045b92716a6a85b9c237c3848e9051be3b50705b31c68a0e40c3b5010dd0cd3ed1d0ad4847e92507946c2c456a0a16e8a88d9f21c2938df0d9162879861f6374638bb22a3444f9ee13e2dc638df1ee43ccb0a918231461a1a0de27c928cd10f20e5b9131ee49cb908796e1865891b24e3047b8b5152888778e120e38c928f913e3f45386ea3e30429d270d9102454938e91f28784386f24244cc70830de29c928e53547b8b742c1ba2385d8de4348e8cb2364543c8f707916c19a78887206434709060f22048a8a71be49d0f05b0de2950508114a19a609f67f84f88d96e3841c68e9de41c2c4e515e15e395050c32e42c4c71521e41f5110b73dcc90a50cd2c45b8e313e1821e4549924242c48590936446c444a717617621cb124e878af09d1b23e4588d11fa4545790947420454a4219a2bc5d95a37c3347da268b824824a2e01c648d521a4747f91f15a41c3a83aa260ea8a852a4e3e42c43c90915e87893a1616244c5696e494e7)
(br 133
(k 9 22 0x768929321fc2647524e689051ca1ca739da4140886f36443cd30852b4404569fe528c106c932888294ed1b2414811de1ce53839cd11322fc8b90f1762b48d0c538c344638d91021b2438d324e45cf906f0c72224043b9322bc8184c9ce34c232818ef294294d90e73042751d0a31223747f91324a2b493902708709d209e226438438ea12e5d90f0a511a5184c89090e6c8258872b40fc3a89090e44c3b9ce09645437881414204819211a238434877226749aa20a1dc5c856a4e25c1a25f9fe4347784ba4214a748748bf15a8382798e1222b5170e929c174808e94442944b8de14e3b45690e6186c83f12e1a43b90f1fa24442827a220e226c870ad22a3e4408910ee3f4349113a447449d0f3043947a9051bc21456a2623a2123b8691ea5f84294e23a43c2fc471de31c6a88792e1bc538e540c3fc2e853a1e44c5f89739c3f43b8bf09d38c7a8ad10a152698429368096e1a22e44e86198246c8984087723e699071c218281860a0a1c2738ef0852b49f)
(br 97
(k 9 22 0xd92741951b04d49c349170e32c47682b8ed162658778939b21b43498a0973e48d871a1241c7e84e92744410d1d2143b44e95e24232c364430b9444578f943c236464628fd1de264e30ae7a88d92722e3647711705e10c768b140c3140d28b8ef38c768e50d9484818b14543b42185713a44424e888af0de71881a1e7f87f90721e15e5685716240c88a02086364768c522a73845c83a321da90870a360911da8c9213f43ecef11940c1948a9174244850f12513225d110a51bc3b45282795a484939ce0ed2fc21cb14343ec768b90de445011171627c8668ed18a1e45c856a427f821d190f23e4304ff2124445c9211dc15c8387724e4fa3e13a22240cb11de49c8d8579c61da4741f8f947c20cff11d1628b84b89d15e3a4729b223a19c81a1e162808fe22e27c3b50f1ca1323547690e08631448a0a0fd1944b9f220a484af10f454294e907d14a8088b8ed23e1b4879ce04d1e4ff09f0f2454729011fe8484e885444a7)
(br 49
(k 8 24 0x11711d1467881e8e2244474b12dc8b8f10e22bc488df22a8c8bf0d91023c4578df4143250108121e2fc364b10de2b46f9f222e3550910520c21449442a2e1dc4186f0ad414658af1be608152648e31968b8dd1822fc4c8589aa6883e517162888888f939445c2b87f23e3ec3886d22622e9290d1062d47b8e53b4244304ad0d5214748d915e1ee6586a9a210644c878bf47c45d1d0d94448709396e344418df2227087c8b11b23b43946f22212e414b91963743947ca4a15244d170a90573947c90612e2326c8ad49c2444ba1a73838cd9236236569051de44c2b51f0ed3dc3ece71ca4f88089d0573b414cf70fe43c2bce307d132438274cb3ec4085a87b95228c4b8af47cff)
(br 37
(k 8 23 0x8720a3646f8ed22e1171a4468f94945c85b8d522e204dd0790ea21c468c93a42dd1d0b73d41928b88ca0a354748f910e2b840c428cb2dce50a70d921cd111522e15d0d0ed08745c908ee1da23a82a021171a45885723a1dd110f70f714e5b8871be0ce8b85ba1a1de8f8fd27c1f6649111da2fc4189920a394878b110e4048e8f913e1a27a8771bc1bc4387b9032221dcb715e708538899ee3840fc4b9070568f84ba4e43c8087c82a8a63a88b9aa16a8e843ca741414c8708b40c569ce0b247c3dcdd1961ba20a5f8ef1c42fce9081a423b48e8f94642645ba0e23e274fb11d2042a44b8ad3444742d89f0de07e7d9c60ba3a451a1a29c2650f0a91468b84f87c9321d46890d17e2050109921cff)
(k 9 22 0x529fe057474c90b715e36481a0a16e4685b93216e40ced08723210a5b9aa08e9b25b9c210e888394ff0e1494f904289b2dd0111d1ca2647091f22216e6481285d1ee7f85b90e1c25d87e16e3fc428cb22247c4c8a51071fe6488b9f23788f8f708618417c7509718a2b826c554041da2b91f46421c3243a98a6a88c857a0e344d907511a20c5294e7386c89d17622e49ca70648ba44c5f90747c214ed09d38c44d1b0870ba7f93e03a9fe15cdd18a4948c87384e1721644c9052323446c8de1ce8087390f1f23bc7f90e1aa474769051ba494728f71be39c1a4ff27c26439cd90f7324438f91c65b8878b71ce2c44390121231ca70e70ae5785b8fe10e28c6a9054343e44444f992354908e71168b8060b73dc5688b3d40067f85693e21c528019aa20600c00c9f1962b46487721e5b9111ea2c4e90f5232214929091d21ee888a70ee1da2dc3a8ad45c8a82b83f23a464568df05e2ecff07296e70811a5b87e17c8f8df24e38c13a1e2364648990522224e149090e232c2a5171a23fc2f90f22a4385b82f22e8688a8ed16e1dc4291f1ea3785c96244c8f9ea37492872a1a43c9381f8b14646285895a45c374fd0f725c2b5150712bc3f48990529c47c7b8be7383e5111aa324444771c22c4768939963bc8a91f0b539c7e865a0a3a4304f50ad3fc6f93e1fe2dc414e71f646c588a51c220439c9f4041b))))))))
(br 119
(br 109
(k 9 28 0x66a12829a63e4858569063ec73a0229423e698569523f4ff0829fe3244c8b92469085c880909334f71010f22a4648871d22950f10909f0f62f4cd14a6f8298a91be10a4a8fd1ce4851d0b90873343c8ff20417a669091fa39c409210f224d190209722322243287b3347f996064a3221c9191515223a828b72161527388a8a320d011013f46e9ea08537cc30550e617c619211fc4848485e9d22424091b0fe4651307c87a99239d011020fa254739132428c8e91ba3ec328e32bc224549130808de6491917a204970ad0df4644645713e43444c1cce747c8d84e89748412e668730fa9285791f21a1ccc307312e5b8848b93dc4945c8fb1468b8718c521c21c2f4cd186418438c32262bc90a4624a47c45c7b1fc2bcd93042e43087907d3f43fce90b9364438c30bb37457830c399126088d89938c0ca3c8d945c20444a328883689d0730da7b8971ea0f221cd909f1025183c8891fc2744389714a578418972ece109f0ae4746986718621c7b90b12e152738fb0299ea1946e8fb45c204cd03e9ea3848e88313e91832a261028c8274549c64650f0652943f9e21ce15c838448931b23c8df05525c718e10791fc8584985f0fe38c7c8ce0f225cf70429522f50907b9525782c8871ba3fc7e8b715a27c649820fe15c4987345c9b)
(br 125
(k 8 22 0x10b08133c0f6409e61025683d9250ad2045708115a6a87085790217a2b91119e3485e88118c18c9b1250f618c349ce1134648e90505333c5689b0f63784084087b0ca5e89b49c112204848530570e2204cd1d249cbd15a1ec6789b3fc3647490f1e64047389520a528898812eccd1ca3846f8830a53cc2951d0a54048887f89b33c4850520639c658d524c25c25c610f21aa16c6590312e4285691612a638ff1825b8798e52020f24844aa1e1cc1ec8189e0fa1b43398e1e64043395e0792bc81a3a14e24d270af2041e4309066192a414638851aa48c4587096a304748cb06115a29d271272ec2b5210a724e7282e89312a2943da1e24e294f10a53f42b48112714e24cf73240c22b4408f349c8d8a324645c5290b07d07d2d5130c1202878609fa2261e49b061146455111273c42d4399fe102908c327c28c1f4328ad2d40924f89b1e41e47c8e623649cd30812bc87)
(br 77
(k 8 24 0x43473a3e8aa3a49d230bd3d439d0912727c49cdd0f523a49c719262123d49380787948c9299e1a638c1e47aa46808548c120a3e4718bd3dc19e918c72dc22c48cf714649424d0f24e8b8258e312604c4f9fe18e1e4e111521e38c938e123e304c30a31161b21e456a4e7988b8c30b53cc699be22e1e64f87997a34c3ccff0939e6498f118e1e6678e11ee5d8839011d21f448cf51233749295e1c2214528791021fe5489191f176608868af2324446f9253a41f47aa1e1761d52740c2e41852707922449d111f2126748f10853dc34cbd0e712647c93a1224e8b8429521528183a8908a924c5e95e1021842b8bb13e21cc107d3851303d0a24744b84b97a3fc379170e53043650f10f30c67a160b743c728c118e3747087908128c1c22f48b99a4f89387912e384f708f94a2d43c8e5324152388b9484324ff0870f2334cf0a30cf3349089f34c3ccdf10f12e2148a8d344d1b)
(br 101
(k 8 22 0x49a1e7a88908947c7f8ca43c378ff1e2224474e70b51e28a89723e8583a48934c254748b71ee33c7e8f61ea4382bc5192542c6f9274642945b8c33344652106510e42c18cf70e124c679211be8d89390b236192448a319a19a28c748ca1768c92111b21d1703f0de0d2678571191041e4378e930c494908411d25b8208f634c46c8740c27419caf12725c19c8724a12a909e62322322f8af1193c43c8e924224c7f92704139c4384e99e28c8d8548af14644a46146146325091e63946a8cd127146748519f22367e9192023841e4d907918649c7f8fd1be908408853c49f)
(br 133
(k 8 19 0x6e8c320a8e90e28c828474244848e8a2354144e90b533c186878879ea328398dd16a708199fe063a0e2246ea3a43c5b8c10c13d52309315e47c7a8dd17633c184e10dd36409c53a06418398484b54548391710322c8d8409461160ec850992ec1cd051bc1ee21c45a3a20220cf51fe22e518828871bc21c51a121093dc828c50a93d451a1e186474849d27883d4830f548c354930f11940fd051ba1bc8f88517a1aa57a262261527a84498e15e8e8308894242bce30d522c4245791d3647f8a30a93747088c8ff1462d4578e340c40ccf39c2d448ca30c53fc878429864f83a8810f51fe5b8af22638497)
(br 141
(k 8 17 0xde199c2404f30a345c28d230f61ba4643d95a3dcbd0792261ec7b9170c61fe3cc3d8ad152668539ca648669271ee528899320c22047f87f9e238438513079444930930ad2222148f8e511d2e4c90f92652101f8a723266870946404908b90a31cc1bc528994744847b0a720e7f8698c70b949c7ba266783c9230e63d42783c92e0c948c4b9ee06e3e4399ba0f21cc2f9e20b622c4b8f31067f86e8f112e898399131b23747ca1e5b8408d31213741ecd906133c3fc7c9e245c2b4649c615a3b4e507b17280845c654442e45a9e643844d0910e1e43885d8d3444294831461e65a9191e21ca7f8888f11469182146517237d210c90650aa8c8f523a3c4e10934049f)
(k 9 22 0x8a9051a63cc709231c616e31c9305f36448d271fe24e0824fa060dd424bd0931c65786789f3c4126798bd0c917a7f8498e212724c708ff07e40849ce119220c571172643744652133c1c4d308108112cc147c5e8711f2464609031fe24e708e91e61a6385050ff38c6e93e13227c8b9e21a638c2f4f30ae33c4c92513e8088087a8a2484404cd1012e4145131a61a619234d213fc9284086921e3088e8f93c425ce10649fe608de5d86789f15e37c38c4f869a0e40cbb1ce15e8b8224f944c49c2f89720a43c789ea23a0c249cf92068c8498f320a45d2516e1c691a222646a88140c3648285b49c334f90a91028e91717213a13c3f8df1fe4982b5032463fc938b93042743f97a1c640c89a3e1be888699231aa4146c9172bc2743f9e61921ee699271062bc7891708315e3c50311320640478a323cc2644991743c254569ba21e1a46387319a4351d2ec1cc48ca939c43c184a90ea254f51031e21bc928df1e644c918f51ce708f60c2206368731fa2746f8af22e6183d92322223e48ce31d22b4265070a52146a81ed2322e578719ea2468c8579b21c60ed1443a8a748c8f8d91c245c679ce24639c8b90f10a3647b8f52dc3a4848a51c22bc718708533fc30cf519a2ec2eccf40c274528b515a3645d9e60c33d42b85d8812b48389915e0f61d48f9ce89867844c5b204379071ce34c6a8df127264424e123224e618f33e48b)))))))
(br 109
(br 83
(k 8 23 0x33c8ba2e34c7281e9ee33c4f9ea37c0f27aa1a2944142c517334245070af4541fc308971522c51309d4942c4578cd2268f88291312e3dc57a4220e294578928e320e45ccd23e484435131ba1e25885792e8d84289d1172bcc309095e2a45d8a30fe1ce4b8449f627c1e50d3fc17c2548714a30c47caf1ce2c42c49736417c4689d1aa2f4908739fe25476833c7fa024848708c9a266843a2636425cc307512a194658d919a3ec7c8d124257a120fe19c6789f1ba3a45b91944448c869131fa09f1550512a3648f87c92e30ce1)
(br 87
(k 8 22 0x44c9b1d26f84d9ca2328f8d91c6202394768a31963a50f11323e3d42a4e709948c6fa121c67884c84da262a4ff089a322a4788d11fc1fe7a8f11be8d84b8873cc1fcfb10f0fe1d40363a8814048a8788ff274454fb0fb3642044e8751328f9a621e394498d11c64648d8811fe7e8718e71b247c8791507b274264bb1262b50b0d91fe0c24b8df12638c8a89d10e48c5c9c22460992f4668753743d48d12e4541844c99217a7185e8a53ec38ce71011c25687a8971e26c87087f344f708d13221c498e711f10e2646488123a8089d0553642ec4e8e312682a4211d212858f32462343d4fd1524447482b8931da1d4668cb2268ca2e23247c7f84687546c21cf31f624c3fc5495a3f4788469c221e3ec8f8ad42cf9)
(br 122
(k 8 23 0xce8a8791174347c87ba0e42c37cfb1ba0bb14638cf70f212e8b88b9fa8c87890b394464d30c34442ed1321241425c25d0719e04c7b87b8a612e7683a8850fa3cc3f0f72b428d0506d45c6181e461a2a4249504b89b2c47f48c21c8b89911541c829191a632c8989313e12e6fa3609911a8889322a2c4a91190bb1fa25c489171523ed230fe3646f8f12fc454518f31051468d87f21a45c8c8cf1967f83a8a30fe37c4d8d52323f4548e30ad12a3383a89b1527b8b70a934c78a3a1f62345f84051915a26cc911b2541cc4d9a61be618689fe236264489ba22a8982c91120c244e103d0ce3645f91d22a54a3e02525c16cdf05b12e33c8391d2ec2fc4d90a1fc1628a90920a4746891b11b264788e93641fd1f07910a2323f8e91368b82b8972a525)
(br 127
(k 8 19 0x3c91b13a10f4248f9ee13a2143c8371ce9083dcad14a26c730732222746688490a0dc8f87734c1bc46d091c620c7990f09d3eca34246a8d11c646c398bb06e4848886790a24c214498c51ce46cf72a40a42a8810a92944c8c33f412c2a87d88e384398e907341c5285f0850de29834c950a6738fd0531dc5b08520e21e498bd1961dc8f85b0a33ec7884da3220c7f0a511b28c4d91313210a24ca945c14c3f9211023048d89909310a548928a3464df037125132699071ce11a204852323dc1762d82e86f2143b8e748497)
(br 112
(k 8 21 0x484cd13a8f8699221a63381f8f70b63984d8fe1093dca31d2212454439761ee7e88f82d9ee41cdf04910e41c08e249053dc5b8ee23609a16cf70fe28ce30cd16e2b45f87ba3e1463b8df47413e8d91f24628d110770b641c9711f11125d2512111b4749288c8532c44c8839862544b84d95a16230d0d0c91368f88f90e2ecd90d90f72448c8771ba1fc1dcbb1a628c788e912e7c85d87f0f720e4e92613a1cc788cf1923742f9250f22dc7987f12e28ccb)
(br 132
(k 8 24 0x4f88947d0f1d21461fccf0a341c8686a91f46428cf909d3b443c8f97e1467984f82f9468d88791f37c43ce710b1c63cc41cd32323a46192a13627485a2a2364b8619321922551310f23642c5ba2e0b74443a89b07717a878429ce1c64b83a9921222f8df0853346588f9a225417c4d9469184288d1ca2448589913a1be6a84ea0a45c4b84d8891011c63349d1be91a420df3e4808f11ee1ee4c8e91e639c17c9749439c448651c6214414d12220853dc9b0d132c494bf12225ca9)
(br 137
(k 8 15 0x274730bf2a41cc2a47f12e7283982b92e33c3f8f20fe25c9087319e2a4670cd4641fc6285c9522d82a4972323341fc730b67e92e43c1cc850732b449854a222f42786687316c8f81d4971fcc10f90c5394398f116e19e7e8548fe20e8c83f92e18225c9946ca91921da398e51720567c8e91e217a2148f8b93ec2b45f0e726c3c4a505719e1d48734d251da20e3e8990de2fc1bc7323e1324391122e3c42149709717cbb09713e2645484ca3239c748a507f0564644f9861173345292617c2043f91915241c7389726cdf)
(k 9 25 0x1cc4b86ca0e3c4739170e512225c748ce0dc304788ed08943c83a4621e45c7f0d922e41c3f8a31ca39cb90732ec45c918733dc0dc2e41e44e8f90ee39c7d30c5d85689f1cd251520e669843c4b8b71ee608a914634c5d89117c1c643c7387f20e3643390b1da3e4c31ee4d88791720e2360fa929211261fc8789f30c164f712124424c8b9363ec549be1d242c8091b1253c47d8f91da2a4cf08b9ee1cc2a4e71862447da3e1521b4429151e239443cc321c2dcf300fc8525c2b88713e05e5b84952309f444f70731861bc3c88741c28c4f8b606f43c7d8b70f23dc770a31622744b8f71074944644d96e1ee6f88386f9a2404f32f420e9183f0794443b99e16e27c3390710e20c8c84887710e648649ee38d1f0851923e48a9192b417a809191da4a84e8730aa46c3cc791e212e7b83c90e3f4d908c8ce1dc828870ad3dc7e92616e21c4b8e31ee5486a9010fb20e405231262029088095237426d1f12a1365685490e1ee19c3ca3206e12c39887136928314970e637c7e9868b99a202494335191fa19a788bf0808e661861a1a454a50628d337c618d10bd1967486990f2422c434d151ca0ccfb05da1e7887d86117646d0b07b9be3a8628751a23ece704f1a62542d8fb0fe13e26cf70fb11a464972dc30c4d8e509b37c2d878a3634c5d8871bc0ac4d89d12a25c25c4d8dd1e456a4a1ee3ec738df23616c930929e224c7d85b99a47c1e447cb93dc314df10e1d2619191ce8b85188d136464438a524232c3f82592225cf30cd09720e39cc324a19a8b8b706112245c7388126c439c611a4645b8d3087494569f22020f740465a462029090f0b141c8d8e7106102528f91267e87387ca3e4944b83999626c5682d99a07e888d92a51d))))))))
(br 112
(br 108
(k 8 20 0x13e0da61a3e1c647cf30b711f31c7d04d98a172369ce1b4268a73142e8798911125e9191ea17a3ea4e0fa2642a85e9c63dc4987f09b1b5071030f31f4838e70da0f21363e86d15e8f9aa0d50fa4449907d2e4cf12723e15447c80903174cd12712739c678f30a713226c3e85f9028f89387d1328d96a24e1b42e83e932122264f742c4348e8b518a3dc768629ca1127987b8fb18228c868a72e424438d1d1da8c857a024e87d861a0e1cc4989f10e32c8d8888f349c21c93a1613e49c859ea1ea1cc828873e437c7b91f206454638d311642ce725417e2f4551ca1864a8828f12744d87a9fa1ca8683e8d54546686690616e3f82889b3b45d9621122364d9191193143350707f4941cc929962325782d8832c4a504d12a29425cb71213246987b89546c578bb09549cad)
(br 126
(k 9 22 0x1a291889172212748918e343425ca709341c4244b84b97227c488408534351f0990dd21a408ff20e908264d11ba43511093246224889211fc1dc578e70dd44425c3fa1a24c4fa161ee204938a744c3442451f2161dc658e90fe44473a2a0a61fc8f96212214c868890fe2c4f50b718e1be2a8a71ce38c7b87f12e0aa1fc498cd41c4ea0212e09c3f89390244c498991ea2c51d0d10f22948689d1322264882c89939427c4c89121639c529060768e841cd12f44347496223e30c588993d42946e89d13220c618e740428c9740c3ec25cf313e12e7f84983e8668382f4d1244134688932fc34486a161e62ecdd08f9e671852852a261e50109f3d414c3f8973dc14c485032bc3ccb146c47c5d8449ee3fc7485d8859261f43348949c33444c8948c1f5030bb38c3a49d057112274910f717638c4e8e74543f87a8e313e5384f87394e4547f89d32c1b44687d20c29c659626088d8a511314a9190708093a2951f0a520427c858811764c83289913e5382646f2c4ed)
(br 129
(k 9 27 0x3f13e8588723e24cf709f1d2464868f53cc27ce308c856a424445296a26c3dca31167f87b8e617638c79a2a1ee24c528731f621d230f70ff2ec8f91311f21c1e67b93e38ced03d9ee464719271fc42c8f9270872ec698670ee294af0470ae28c39893a4242c3389110e45448c56915109444519213dc2267b8d11ea454ed09522c2b47733c0ae938cf0ed21c918af0f63cc858f932c21c4f98607f9ee9189f10d3cc48ccf0572263d40b82706e3548a8471e643433a3223647d210f71dc3f89b1866f87190d1aa27c6f8f10930ba1cc618a349c529621e23ec9183d9e61e24591309121c335191360f22744598622a2742648b34c11a4a89324e71a0e0919827d8d117a4547f84993630c6282496215a2c4788ff22c0925a8af11624451a167384849f0f616c4592708b41c728e317628c7a8788e321a464b129c0f3374f720e12228ce709f34c26c990378a344c7190b33c244790a321c408cb07f18653837c910fe2745da1a8083082443da32628ed1d23d439ce310b47c26452895404264bb0a333c2947f14e2468382591d21a588588e744c29c5898609e1ec588868f542c748a723e38c69a4e638348739321bc7687f86f204618d50954047190d1012b4970158e623a434911862741cc9399a0f2414788e744c1622749146419e2d89d44420c738c30f28a83692723e60813c9121c22c39cc112334c7b8ad484414698ed2462947898e18e39c7b93611b1cc4589b13a304ff0ad13a4b8738f123247c4b8873ccb7)
(br 115
(k 8 18 0x1271e24889e09119c610674544187ba420ce368248f20b54842945892226c8c91537c1629089b22a1e43dc6092241c7304b0f62464d8789963e432c4da263cc254254cb0f614c7ca4e6384649b14a2541d88315a32cd30911360c2569111e24581cc439c63dc8c9152bc2b4718e528c17a7b8d318e374829090e345422c7d8cb394454f9202434970610ce1b44849712241c124a306119e6988b09512e2c480a1a0c2448af1268582a87f91337c718dd1ee3944b8c315e28ca7)
(br 127
(k 8 22 0xfb13e6f927202204579112ec7b90719e24e0fe7ba161ee33d1f0f70f73247c90d07f16a7282495a21c5189510742c28c9f34c25c4c8af0cf1e44a85795a28c2d49f46c1fc2f47c94627c4e91f202658164729ee246828871d23ec3d4ad19627cb70bd08d11f3dc9397637c5b8810bb3541446a93e1aa5688592a33d2107d11924221c5709d2bc8a8c51021125389f21a41c46c729ea1aa2ec5788392e8f8cb3cc2ec1fc9d18247c334af20a4988d88d92e33c3dcb507d1cc4583ca461168589083993e2b4d30f928c48c4b91b15a5d88f8af0732f47a89349c24e7d90b434bf07f10247c1fd1b1d21be2043fa422464588294e12a304a311b0fe24c539233dc3dcbb15a8987b845a4e21c1f45f9761ea5690b13e2bc498848af0af2750107128ce309087e16c7c8909ee0f2688f512732c1250d08d3942347f15e24c83)
(br 131
(k 7 24 0x9523a4649287f12e2343dce310b09d39427d2112e31422cb10733b4484e31251227c8ad1e617225c8d8d315a136809253dd1f11124a16c7189749c1cc9394e1a62448703d8fe24a76a26799a27b825072134788c321a3e42349d18a24a3dc938a338c38c4d8fe1f26f8831621be3cc58a2a1228082d9da1f625d111251223c47ca1629cbd01cc6396e224459ca0c2244f908b3c4768928fe35431cb109129cf511b0fe27493)
(br 111
(k 8 17 0x8685da4611d48c7b1f219e294fb12732c33cb110924248c6f11f40441449ccb2463d4c30a50cf19ccf14a2f47a87b24430d011762c425491a4219e7b88087b1da3e48346c3343b8f709249c7c93e1ee47c8c87718e0ae4b8a50de07616c950b114a8084d8a54341a49f3cc2365a92107c9f63c5271233947687b8c53cc46d1f21a24e3ccc712730c1fc8d9960fe809261963d48c91112640432c334931826383f8a51dc8f88f9da1163cc3f9ee898798651a247c748691ee3e45885a8f624ca7)
(k 9 26 0x10521a14e7a84a87f39449cf11273e42744f97a17a56834ced1061a68f8f513e23e7c8f11d230c3c4938f51f21ea638e933c4b87a91f0f932c274c713624caf42c17a698638a715e8fa0207f1760cc4f85f19a2c52713a3b48883b8af10e17642c57a4e24253a3e0a72bd01024cbf15e938cb3e41864e8b115e12a808ed2468d8f105b0934843385d9111cc4849d14e2367887f33c17a3d48887f0ac9189b2422421fccd1e23042796e17e12747cb70961bc1368f8d52163d4cf15e4588884248947c578a71e24b9f6728ad12a34c688568da13e2dc69a3e12234822d1d232494bd10b1012dc971461ea5a8858ee16e4e84e88931c224809250ee848448404b72f47f09913e23e3a4809091a24e8a312e8888f86396e7c88d87f11648c2550b07f3d44087723e8983d8bb10e5789184097a21c5782b89d1f244d1f09d33c2f49f0d318e4a8b148413e8f9111463e45789729c2dc8988323e42c42cbb07f2169384489d23e9188991b2026783388923e405111114142c4f114e499ee0af31c2bd270a515a15a908858324ad4644d9272bc4f8589267b83387b946294498bf13e8885e8cd0d231c8892a32c39449cc73d42746686d24e4749182784097612a9396a13e2bd1547c3dc9394e08f9ee5e90119230c378c715a49c97090a362424888f93a09d47c938cb1ea4b87a8932226396e7988f87a89146c2d8690f910e7b86089124e9087b93a2426682ec8d8638e28fa2a28c19c64a1208d9868f9271dc789010950f73e486851a164048a85b93a5e85f85d8cd47c8a8c327c0e6424649151ea8f88fa4e678a708109730c468871da29caf1270af2346e8bd1a207d11a30c90a4e6084ba3e24266a222120c2909012220c23388095e13a3f8368951124045391113c204f124ce3))))))))
(br 122
(br 88
(k 8 23 0x10f12e19224e2446298e30ce31962ec83845c9124e7483789711a1e44f88ca366f86081e84b8a621c6298e2ec1328c9be1d246a2a13e3dc79833a360ce314e3116454938ad3344540ce8a9f247c8584a8934444c82d89147448c48c79404869ca1222b44c8a713e38c9390533c144418790e9234828ed40c538c511a7386310e4744c9031260be38c4598613238d0b0829226788291933440c9f1d21fcf10791ca49c818cd0fe3ec829a212e22c9388520647486833ca7126434c71e63a4689aa0d522a444e718e3348e90319637ca90538a937c30ce3097324668990973548d8e51a21527483fa2227cfd0318e61f22590d19e12e254c31322a4066305171ca41c6790b1e6938d1364404688c919a36422ccf20621e61830d111da6f84b9e63549b)
(br 133
(k 8 22 0x1ca344c30ea1bc244b70f613667860895196224688b92f44c84c8954742545685697a23a488890af3446783b4492647484a89946d250691122444ca1a0c12b44889519612e4c87b05723a264dd12520d030993c410e7f82e49515a5b84a9ce122254448b92f5270611a240438ca31e23f49f0b91a24684c8e515a1864d84da4e25c25c2fa1a0da2d49512524e2247f14618657a4612e0de5189f0972647484b98614625c8d06e8c73045c92a8883e4c112315e688ff1233b43b4611ce3741a44c84115e414449c60fe2bd011aa11a2b4e90614447892610a33c6a8931ba30c468608dd2541d44697a27ca708d19624c819251b22642344c8933547c84998e2fca9)
(br 141
(k 8 20 0xe33045c9091f23b44387c8ed0a23d8912222447b23e186608609fe41c3cc76a320ff304d30a723e454938d34444448d07b08d2548a9c66486187b40414e608a30b9254488ad1230f630c5388d374104489c6404bd0569c61ca29cf72061967f9070c337c1d4d91013cc930c32462345e9e223e1d44685e9263643ccc33442f41ec18cc33243dc3d9da1523486f0ff49c3cc618891a27c849c7b41438c618f324c8e87c8d91e2404688ed45c3c48d49449c5e8871260e32d46ea4612a8e81985a8f62324691d32448c718df30c24d032641c66088192e1823dc889da12e29d1f03a8c93046689320e9388e9a20f92224a8ad14e728244ad1266389389393241cd908b12e404f31233c4b70e50893b42248b9b23f46292711d184519111013cc404e31233c41a4768df3449f)
(br 101
(k 8 17 0x5ba1e2647d8872323b46789f12a4f8c72322dc5485b9322124b88744c1ec264cf40c3c47e84a86122289901116214689fe12a264578d51a219254854a0225c2bcd945c44c8b91d0fb22640d2530c4144f9150fe2444c86a95e14e6187692e0913a484a0614625d191151da3a4950e72a5230af0ce79892913152354688f11f63fc8c83f8a948c4951723a4986290513e2548a8cf0848f63f84f8d519e6c85487b40c19cf30550fe4989186492a2dc28a321922f46a8cf12a2dc9904b25d27)
(k 9 30 0xc91162dc699072441ce938d30e343c8f9363b4144ff0e310e2647690719e27cbb1e223e3b47b90f1c641c7b09b24c1368791f0ff2ec38c4aa4e8885da2e11626cc30e329c29cf945cbd14e39c6a8ed0c13fc828608570d2424c9494304c31fa0f23782dc910d21046186f14e8f8870913c422e488f623e12223e5389523a92a2215a29ccf1060a74648b91524e8684a88927c22493127222469f6136136678f71aa20a2243f9f60fe7883f98a1367684da021f6498679170931fc4a84a9ba3b44b9760ed2328284892a1a65681d5191fc8f86f1fa3d82349512e2b4e50af2224943d98616e2f4258568f60f67c8929da18a828c31e2458608610e72446f9111ca11a4b89318653a260cf132729191ce4145b8e31ba3542ec4a97a17a3d8ed0609763dc7f8af0f639d170913a4618254bb43412c9705699233c7b8d306d2f4578dd07f3942f49722e10a6a8c326c24e2bc489766f826cf70cd2ec38c970b917c6f8938b70c23b4950f12bcfb0751ca3ec87946122304678c310f1ec7d94e91834c5d84f9f629d1f069a2a424518af12e12e868df18691830c73a3e434418d91d23fc839254741fc4b86ea4693825d2324e36463a2e07a469a211a22c4647488b18a3c82891217648d0107f0f2444458f61166c8928d918a47422c750b71a4869010f61b21ec12c693249106c8f217a3e88091245c2ed1f1ca3f49b1271223b447c7f344f31051052b44a826d1d30c7f8870790fa2024a9aa0f64683784896e182918791e249c0ea919a212a7f97a12228c6899e11a4948307495a47c3d8b512a7685d89111a5381ecc120217a4d93e07b184688f1136498868931362ec939328183d8808991aa474e720637c828ed1231fe324bb07b4441ec7397e1768b8468d51151ece30468f69286499a0f61d221cbb3e44043247b22ca9)))))
(br 132
(br 133
(k 9 23 0x2dc438a522e6a9aa2dccb2221964985f89d3641a4ad14e74821cd118225cff06897a27c6a9fa23e7c86c90f15a618c7304a52b4338b90810c33050f0f92447e8d10fd1d2888398872ec1328797a0c21d4818971b28e8338f70ae24c7e8bb27c0c28791d22cdd1110d33444f8a708530c2dc9112e1a625456a421ba494749161fe5d8448d10690fe658ad31c29d133943948e90305d9d23dc9d0a52b47f8f914629c3a4a933c44c8c8a509114a2bc8906f2e4484950a523a2bd250cf27c4448d06c94a4845c91124c3448d95a79824ce91963048f8c70890e623e5c9b21d288840839a423045489722232cdd1ca7683985f0992bc88857a1e3742bcbf15232c255270bf22c1468c99e24e28c4ba3e07e4f8458af12e7f84a91907e15e538cf07725d1339c2745a85f1321a44884e9a212a24cf30d121c254af08913a254c72220ea2bc3a44aa1e12a4898213e204a338c2d43cc3288b294428518b5234718dd0e31e64e84e97612287830d0f1766086e92e1ba4c8618609d24148d88512e5c8899527883a8850661ce899250da294278a913a13a518178771127484492e13a264e3041847184374718c625c338a925425c25cdd2b42544389114a5fa021b215a748e322613e3fc469ba04f374bf08508a8085e8e717e798214d93041d27891d1ca38c7c8a933c9b)
(br 101
(k 8 23 0x1ee1aa798930f72944847996e15e9182a4f708246c8f99e1ee04a528a71321bc8d9fe0e62bd0107324e738673cc7892315e4946f8992363e48f86c91523e8e84f30c3a4938651523e419d0310a7287b8489e6264928fb24646c6184114a64833cf72064646a84c9fe08929d230973cc7907294e2e4498a915e1523484b8a916e24d1d0e5294294f341440c5b88e9151da7f872a461265d88da2e0ce79901152668698bb1e23ec578f71f21ee6091b07740c24cfd11919c2bc850a53cc870d10e747c7d8288810d28c8529be0828682088933ca30429fe40c67864a2e1fe7c8749da20637ccd08128c738368a541440cf327c30c7391919e0a46387691941424c8c8fe40c40d1715207e1fcf303f20a7c840ccf46c15c9744c39c7f86f1be29c4f8bb23e30c6c9010579ee27c7f8df0ee46d1707748d0f)
(br 121
(k 8 25 0x8d234fb1ee3246889397611a838469c61e22a82a92244c7e88984aa4e5c87e911127344d90fd1a2868971271f616c710d908e3dc38a420bd2444a8ad21a3c43448d1fc768718ed15e3fc838e711224e6c8ad12733c28cd50fb324234f70cf1928684e9be2fc7e93604a1c43fa0211a22449481081484204f108134425d231221c6364c911b122808919da1465283d83da024a81b47689256a321f63c4688f722a40c4a8ed1fa1f68690129c3a48090d1f649c7c8a70a541c3251308914a888529b20925683d9c621e4643fa4a4584587d9ca3643950f0e92fc364c30fb31c26ced09139c5384889311629cd10d125c7187291120a3b43b8d9324b7)
(br 113
(k 8 23 0x414fb254c310212a4988d1220f65d84484a9868784a89d27c12a618ff1e24c84c889126444609151ca3c4ed10f18212a3a8d113e1b25d8f745c2548289931c1d43ec950fb2444f9ce13a2544896e095304688d509d3a5010d50ff2642d9171762064988d2361225b840a021ec2449f2fc3445a99e10227ca30690de1d43d88b840986498498813fc30d050a72348884e99e3dc4f99a12a1828d8bb0951ec1ba609321327882386f404254ed091394870950e21329288910d3a41ecdd0e533421cd12021225b9521ce152328d10d21dc235110da1026681f8691ee39c9509546420441c951326c87509540416c7d88b214c9)
(br 129
(k 8 22 0x8d17a37cfb254d50ee3dc728f6122198a70d5414888f905d8f63b5170ae22e4c84c8199aa438918d51be23e768993fc21ca505b0ea1841c4d9232234234fb0d949c5389b39c3e4788939f6294768f70d514a7f86089b39c46ca724c34c7389b17e0f66689314a0e27f83d9be4f86e8a90a924e388ad1be3ec3c4d323210e1ccd10a92448084e91629ccf11b0f61d2898e70930f63dc738be25c19e1ec7322c6387885f3ec254548ad1ce17c52a4e24e8e88d9fe1d21ec870e71ee3fc9b2dc22a4d89d09b1fc3951f1da4441fc6c89d22c39c8ba4e1da7f8489e233c1fcdf0711363fc6787327c27c4a8d13e41fc4e8ed0ce4b88090729cc3)
(br 137
(k 8 17 0x31ce50f11d26a87287f232678428af12e4148b8bf0cf47c548c73742eced3b4678b720e48c3b4fd2221ba7d8579d20b73b442a1a1ca828769f215e5385d9273c4d304283f0d31d24089b3b478840a2e19a638970ed07e2646489f10e2344a84290225cdd3dc10218678a2e3ec8a82148148c294578934143b49f0891022449299e102264488b908548c8da322225388b92e6f84d87b8610fc568fb0752541ec308fb1126086f8c724c22ca709b25ce7)
(br 84
(k 6 13 0x202434ed1ca4546e90134ced1923e4e51767f91705d9ca838a70f71fe29c8a8bb3a43fc22cf73c41ec26cf72362ecc70878f617c7c8a711647ce70f10429fe728c70ce45c26cf708b39c7e8499d23b4cf)
(k 9 28 0x3b47c9be1be6787c9ba1be808728dd17e20e8b9fa11733cf10f11923f45f8f912537433d1f07e9ca29c88976176769fe19e46c5189715e1ce638c113a24c1ec80a2a25433ced14e1265d8678ed47c8288d8439362b4518e713225c5391f15e7f84d8c717617e7f8dd43c14a2f47b11626c838a70bd1da6681cc8b34439c3d8ed20e3c4c90dd07b1fa494bd2ec2ec3988b136679ee13a28c39ca514e1dc4285287b1ee4991f09319e234bb12e2bc47c459326fa467391f2021ce7288396e2946688e9fa3747892711d14a7b89f0e733c224d508923e8288e90537c112729013fc1128f92719a8886e9da1a22546e9f213618c21c888f63fc5b8e70be87827d1f0832b4528c743449c838df24a1ee488a3132294638f110e10726452a221362b4e704d9ca4288391f14a868768bb25c2f48f8e74542245d90134437c7f8e72425783992715e21c308bb25523107202202214ed18e364374448e51724746490543c678929f210a78847d2117e6f86fa228d84590f1ee2bc5d94e6984386a8a720a21c4685f992295231f210a2f4648bf1be294ff0919762746f07f14e1dc3e51f1125b85e8e91ee3747e8a71f2414728b70df3549307b1266c8528ad1923646a8930a54047c8830ce2325399e1be33c808ff1a213a788b70ff222748e50d92b434c908fd16e6e93e08948c7f86ca3e2bc8892112e0d2538449f21b24a88f86324693857926739f608b0f61368f9ce46c46c3f82aa4e18c48cfd0bf1ce4d9be20e1ec458e733c3b48a92307912e2bd0109947c4d84997e1066790d0b5254ff10119e7488087f0933f4678d912a3e47491912739c49caf09322a5b88c91211213c973ec364728ed20e39c8b8cf29cc3))))))))
(br 127
(br 83
(k 7 16 0x5789316e2f45285e87b2362dcf318a1e62348d8f91aa404df10b119444cf067a3642d1f0991e62dc718cf14a8183d84ba16738749132461ecc30d519e30c718bb334204748751323e4688c321a2dc8090f1e66584e810a1e3f43985b12132c748f920242c9f0bb13e3c4354f31ca1062ec7f2021128789192e28cfb)
(br 125
(k 8 16 0x13623e46c5b04ea325a83895e2dc2fd0b0429114948e91f15e6982d83096a16a4e8e71269385d89302d27c3245c93613e8e827cbb1cc2f4808b72b4678408ad42d212bc6989d2163c4398df13615e45cbb06149c15e74843912324e343c274579160ed464255011a21e42046499a23e888579f215e74856a4222605c279e210a24c6589515e878fe19a14a7890f08714a5c8f910f304a310723242c2b8931a239c768cf20c1d23551d1be39c444738ae3e42050115e10a234f10ed20c97)
(br 133
(k 7 20 0x689ee274dd1522d43dcf120e15a2024a846a423c4439a618614a214d323e8988987692a21cd50d1186404838d53a44749087290e3a44190133c394a305c8d5394af0728753543790f24e3dc4389317a1aa748439da5d82ed270e928c548af2fc1da518918a521a4e878a4e12a5d8af32c2d42184909e14a428a320e4f82a45187e2bce703497a2646184a8a31d22b4d50c50c27392e13a22c398af2022143f87d14625ce3)
(br 141
(k 8 24 0x90a1e3cc649ee20c2bc751252642f4df0de2244e86fa2a2b45185b8f134c37cbb0f711137c9f0870853dc418951522dc5686893e2324c9da1213b4798a323a6783c52515228c7e8772221ba819ca1461a2768c313e20c5d8bf1173c4314e50af37c2bc5e93233c79a0212e21e7b8c317e2ec678168973941f4f10b70ee2643e8971766988e90e0f63cc830630b63dc5d9721ee6fa2619e16c3487717e1a657a0e05c9ca4287f1963e47889d0d12ec798af07f21e6f8990dd3f454926081334394c11a23f43b4970690fa2bcf90970d27b84484b87d324f30ed2a41f4990a91a62642d89f2e42fc930ed20d1f)
(k 9 22 0x334699271fa2e46f8f314a12124a242689ca1723cc2fcd1152768609021923cd110ed22248cd30bf1e625c439e21da1926a8d11523e448cd341c394204ed1e61fc54a0217e0c9464769e644c5a8a92227482485f24e3443a8f910243c699be5d846428c548e9126908812225d90133c24a2043f84d1a248c28c398e207d40c5f15219227d012ec4c89316e33ce318613d030e63747287f1862bc30c71a1e0fe7884984995e344bf0e33a42dc4f8990af324529ee1322a4cf0493cc304819be1aa2bc3cc931ee12a2e47893e15e2a4c90ed33cbb0df0cf2ed111ec37c578d320644c414f72024547186f23e738528c917244c3dce721c468729322947691f34c1ca259aa10a1cc3f8f923238c179a205e1be2599e0e64f84b96e092192579070c928cf30810aa25cfd0739a638c6f89743c12c878d315a324c110f0aa41c5791924e25c728f32fc13c4e8919ca6185b86a98234c689150e930c8f8a340c47c10e8f9c63a46f8f30d122637c204d51268a8408874047b8428e527c0d22bd233b41526aa065d9361da66a32919be0ea5f88913a1868a86e8b73dc2bcf310f06f214829152421ccd308a97a6885ea1a14a1d44491539c3b42b8f30fe8382944090a6780285305f48d1f0bd07b2bc408918f333c3cd1f2ec3946f8bb19e39c78a220a9344788678f20f64c879a3e28c7c85d89b17e89a0620e19a898d121a4649288094a444679d20f6264264c923e1325e8cf0cd204e322c49c788cd09940c5d9212464042149f18223a4e85a9211ce4a83b8d328c3dc1e4950522dc809172464146fa2605e176275190ca1dc7ba1e23a27c3988b1063248090f30c2743c8851fa3e49311f242494938fe13a7989084512a294798f92bccb)))))
(br 137
(br 115
(k 8 20 0x1f8f70ae4543d9961343a8cf0f72c49522e0f6414588a309622d0305b0961ec458b107e28cc110526c246458cf0da13c3398619e314458891ee26d1f0c12060fc698df17245c918c31ee538538951ee7d86090307e0ce22d051ee45c549da11626c7d95a1163a44d90723e414728ed0ee2b42445c89b16e414b11ba4b8184c32422b4548f724c22c3d88a8c30fc31d050fb2b4698931aa1aa4d95e1ee4145881dccb1364b8c312678869893869892159150973c474869a322227d81cc2792a25c419ee19c2948b11917c3c49b0972bc4987291933d0b)
(br 111
(k 7 19 0x1110890f626c468b11aa4744448ea326787690f21a23a4987f19e1b4829270e547c578d530c444608ed27c1fc588931323a431cc10af18e3c46190d1da408409f61267ba4620e15c378b125c4048118615c378619ba7e840a1a1da838768619d28284d8be186418768b125c2ec588ed2027884d85f18c15c6787b1da264f705f24c4fa2e0b12366788c8e948ca71190c70fe8882f9da29c4449708147c1dc9b15e24cf3)
(k 9 27 0xd51012dc588c51923344f89319645c6183c89d1192bc588a324e2543f8ad3cc3543548118633c4a87314e2b48d8af11625cfb0c11a67c81ec409e647c5789b15224d0f0b70b71fc4b9ee0a53544f8628a92dc8689740c46c1cd210fe3c44290f0b12744585c95e1e21f6648cf2063dc8886491716a2dc8d92523e5c8f914e119194b13345685f8c919621c8690522e19a8185c98642c5698215a3dca907d1f24640ac9915226c3dc8715e1e2528ad34c3cc618bd16232c5692e76817a1e1f84d0b721427c5b08549c1e4bf07f45c3dc811174442dcc70950fe7d826c8522227c5fa161e610a2f4fb30c34c7681f9ee3f4408c318e6787d8f71e633c4e90b1da30c770d523a3e42165fa1a2e463a3e22e30caf0cf0ae2343d85293e1024382c98626d030b70f733c859521f640c8f8c513a2a4859011da3cc40d0f41426c3d83a87b2dc1367c9e60ce5c85b8579e68c89907710e3182e4f30c64645d91a1da33c799868d88586f1764147983925c304648f91322a4ad3741720fc6285712a79817cf31bc2549f08913e2648d90132c32c91873122678878cb15e22c3b90118e444c307e9273cc4a83f99e32c7b12721c12a638c50bd25c618799ba3b427c63a3e33d0b0ed0a5254858910fe2e44b88b10e6984a8872a448c2f8f110e3b4618578b91fc9309f0b948c4b848a166087e91b12e12e9389511612e6984b91a1f23f9f61f22a4588c109130c3f49f1e228c4ba06182404ad3941d43d88d1863b40f6234409e634c878872bc3dd0b0a71f23dc418ed40c41c7b91713643cb70611865888b8cb2942951105b246242798fb20e34ccf12321e1048083c89b2e43ed1710e12e578939860824182f94a0f2838b12f410442d070ca11a4d8918ee47442cb114a4981b454a063cc8c8770c72bc8390b1262948e8cf2b4e9)))
(br 142
(br 113
(k 8 22 0xad1c43789a4641343e49547c26d0b04d3cc41c3aa02202122388ee1ee1227c9011d23c5250bd12242c3a87b1022644d88d1a445c388951e24049f11f09a26c349aa0711221351f0911a42d87737413622c368711fa3a4409861bc7990b15a6c83484a89a1226e848a4a6783049113a47c3f8971ee0c28089507d34cb707116225c6e87c8bb25425cf30cf28c28c9f1fa122184f707d12a80a220de26c2c50b19e4447b83993e0e61c44a96e1364884a99a8187c85b89b18e3dc611aa40c43cd90d24984052112119c858f11251f64884a84d20269848a2a21626cd91fa4384d88b10e10f19cc30951162b46c91549c404388ad12a6983e5272461865686922e4844398224ce704085907a3c44e97a10224c439aa10e888234fb096354458df30caf)
(br 115
(k 7 19 0x3650b0f61fa3644d8f72dc43c330d307b3dc25c364e51d285a4a40c3f1b2414218af12e3f47507515e26d0107517a49c579162462944392711a798878751b20d203c258af24e4550b11622e8f98211656842c750f60cc6985aa4a3c426c8b33c1d415e3d98a20e4590308c9366c874a2a6183d88b15e2b4f90568c242c7c8d924c484498571f233c4583092e7d83489092a4641a48c99e3044389f0fb454454638d11d430c4ba0224ccb)
(br 111
(k 7 18 0x8b86f2f4528819320d13f46e9aa818fd1b224a828dd12546c344828913e47d89b33c3644445892a4f83989b13e8088884b0ae2448086f0d12024f87b13645d1908c87f3e441c3683f9061bcfd0dd404749860a61a448c528fe22e4b9e22bc11f3dd1124e24e918c712718e354d911b45c48c9709b1bc28ca515e798618f12023a47d8f71f22a409d173043cc7b8891823ec1990f132404294e90af3e493)
(k 9 23 0x17627c5b8528c2116234cf09f17e31c2445499e8182b51b36424e7c90134c40c6988724e2bd070c70933ec548d343c344499fa24e8586487c90e1ec46c408632462e46c97a2466986c8cf42c3248d103216498b10b51b233c9f0d9294494458488a61847d89b10e5b8215171167e9153dc22c879aa10313a5b8cb06e96e19c698c32026788583a45433cfb15e04ea165ba2e22a3ec8b0fb10145c374cf1a66686688b24645c24e8696e1f64f8458529b227d013dc1ba658529ee3ed0f06c9ee48c618d122e1861ee4e8f91761f6678b140c8784e90120a43cd504e8d30ac7b8fb32d253c412a216878658ea3351720e1aa24c6110b34424e668971461265f88797633c639f622e3dc549f224642cd303c8933dc698d115229478a4a1f65683390f1ee25c858a924a345111270f2618618bd1aa579d224a2a4308532dc5a9ee2ec6a85b9a61ba31c6a8d342c42c5b99633c1a43a94a0659162a4f73341823493e10b32c7898616e30c4f885936455030c30b91865b9f219a30c858c70cd3dc6a8b920a2947492a08b42caf10b19a3f47c8c319e354838af09f1f28192617a1626186f0f612e26c5e96e19a0a2938cb16a3f49309b27c5784494a7d9ca116206464808b93543c4cd1263c8750ba354408c70de20e418a516a0de1e49315a6c88c8a31168f89084d9013645886a9e22b446a2a07923231c808a524a20c789b288845a1a1e246c459f220241caf0d11f60ce4d90d1f21aa5784e96e1f63449107915e6182f44981a928a53a414c499110f62461e87f0cf19a3485e9e240c62845a1a076878af12220c36424c0d1e29283f94a72893824c7d1e48088f9022943ec629222b4469ba0a519c4e88b0fe22a4b8af32cf3))))
(br 102
(br 121
(k 8 23 0xf223e16e2751b0e51e51109316227451a2a1a21e4788914142dc7f11f3e43ecaf0619369087c8b922c41422c4ea4206e888b911b28c8a89f49cd5414811e22944e87112213a9086c98a1924584f9623b42748a8de0f224c588dd1ca3b4d107944431c485171ee4449397232d250c518621d010912224845c901254092648f914a354918b12b40af494809361fc4947891f2dc7c8fd1624b88290f22a37c818f916224e4f84995a2bc6a8fd11b0b63f4bf20c15e28c56a4e0e23147916227c1fc9700d12e49cb70a323507)
(k 9 22 0x5b89f404539270d30c73a421c748cf48c8d8b10cf15e768d90e91a23546c91730d070768c31a6839fa11b1a624e234cf41c41ce922e24cf90698b122e19e2283b5230da2fc5b98e25d070cf1e4408931827887c9962226e86c8dd09d33c33ce912321c3a430c649b213a6e8cf1622951705289299e6ea0a246294439171062c4ed0ed136294b70bb10e2bc21d1724e12349cbf1960fe5b9260de2326189316e48c33c5b9ba34c468e914a8889189b16e10e808529da34c459ca182244809111ba2327c92a10e4644d8af24e568769191f2394498951d22bc938dd29cfb1051ba33c415231072323e4f10f114a394499a21f214e6e8cf1528b86892344447c7892334c3e4498679f634c659113a445c919da24e2c4428871da3e44b89b3642347685da2248c9511124e3e49f0dd1f23a4608d314a569ee19e1f4d93b41fcd51fa1da3ec69a461b28283c9ca079394538ed1b23f4930489b263891936122364768cb45c2325389b3e44444f8811f21865289b37419e829171da3e44d88b3dc394ad053852a2a43c4ea464844045d8e51aa9289122220c7c82495a7482f887136548748f122e374568919a65786187512634c7b8a507515a5b88717a0bb465230e91ee3751705329c4186a91727c3c47c8e533c0fa789622a52740c35448c74854927444cf08d17a1ec5f8c11aa7c827d232c419e7290f4147688c88c8b149d170a513e808838fd11b45c828f92023043e49f1aa3ec6f0cf0d51628b8fb2064d87c88c88d40c1e5071034047e87c93611a5898619e2067c8d520211282891a2e3b49337c48c678870c949c4688c91108d232204f130c24e7d9262225e888893a2e33c3a9d21b24546f8c12422bc7290f1526a821cf1126414ed08b9aa21c7684899e415030d514e24cfd08f99224cf709514e49c678ad11124216c4587b1fa37a0e0e626c438af18633c428f740446c4d8c327c49c548d522e25c8089f2c4e3))
(br 147
(br 97
(k 8 19 0x37419278a2e1ba3ed0b22207d1226c9f22223647c8a718a6887c99e2b4298e27c88712a29cfb2220aa2950309533c569ca1e243c568c914e8382950b22e0a60a66c90b3ec679110fb32c154873a41e224c578a60fa4284a8da21c24ccf0933f42451111b41c444a738c3948788da22414df1050921b44391124a43c45c4d9c61f6214f90e3136788578f60a61b50311610e659ce0da22e2984b9ce2f4888589060ce6583ca060da4a88f95e2b41e45c86721cf30449ca14a25c4d8e515a748c91c61967383c84f3c4204fb48c3cc648578a521a748df0e52fc4850f14e12e2645790d1be8283e92a2b4d50f921e33c2943ea060ce7984889b37c9f)
(br 83
(k 6 16 0x11f0e9294294c922e878f721a34c8b90721c2548690722e42ccf0dd0a547c749072dc294438951ee4981fcf320e1227b83f94a355250f71be33cb10870b1295030b719e24cf904a8ca40cfb0a51222e47990327c21ce3)
(k 9 24 0x38c21c679ee43c8387190724c33cf14441c67e88c9ee2223f50715e1fa4c8cb0fd43c32c9f0f729420e7490d1fa43c254e31ba32cc948c26c33d2340c14a918af17232c3a4d322a43c6f91f10d38cd50a51221ee5c88715e43cfb1362c45f9b227c364b717616e33c418f141c33cdf0ee48c0a5394699ee3f46e8df4443dc529961a687827c3110616c878cb1be7483d9230b12dcfb15a0fa2950315e8281267d9d213632c1be6c8a9244499ee17626c7d8bf18e1ee6584899e7e86589143c324324588b7244f10f71d24387d95e1ee3ece30871aa2bd0345c1dc394850699ca0ee41c569ee43c7d84d9626c8698cf4446a82f8fb14a2b4889d20f72546e8c112e658698cf18e45c3e89b40c33c7d8f71a632c4389b182244f102d0871f42dc9138c3c45887d1c6354529260a50fa2e4bd12657a161722441c8bb0910e52dc42d0f08b92e4da222166a84a85e9223e89f0b713e33c8504290b2445c9f60be354878d31ca3043ec5512a1a2418698fa6c85c86f0f61f4838e321e26c38cb71ee27c2dc3e9f68f86ea062165782a8df18e2fc7d8af24cf904d8fa23227c7294a2bc608130b12443648597215e244e30b91052444f848a2e1ca8190d23243c518aa1f6244ad0b91f23ec14c912064a85c8578911545f8a313e918918951f628c5289110e6585282d0aa2322c46497248c569060e61f44947d90d2163245e911244728cb0da47c6a85ca4622e5790325ce709d14a0fa24d1907d28c2448892a232245210952ec0a6858b140c56891921095464d50234952e4568d54542744a8a315a8b83387d1aa47c9706e8711be2a82f85a33c648928dd1f41c5051724d8468488f624caf0b920e464014912062bc830a508d1622a8bb0532325c90e0d9464488ad27cf3)))
(br 97
(k 9 21 0x31c43c2d44c9fa3e4dd0f32741927995e13a2bc798f93443ec3ec7915a414c13cd0d43c7e8909f62164f87994e192344bf0fb2bc4148698e0f22250110b3e446c458f933c3e425c7940ce507c96a838858fd09710643c4a91916227cf308a92e40d070fd21641c8c89b17e7d841caf3e42f41224b9e61227c87b1628b88584b88713e26cf320e3043f5030d120e26c448b52321dc3d90d17e7d8489f28882427d87b1aa798b121a1e6818cf1f2539b212e1066385f8fb20e454d10d12bc628878fb3543e5030c70af3ccc911f32c3ecc10f31022e47d9112466e8cf3b443c27863a4211f3948890716a0cb3046c8b50da9092325c568bf10f0f325c8b10f12e3386c84698e21e304970972d45fa2a1261ec4590f2bc16e7d89714e10e3d8f911626d0339c214278730bf095484838ed14e1747e8b10a71ba8292e1aa2450109120a3f9c60719b2829191622e49189188c8c52c4579fa3b41e44649140c1e4c107912a2bc41a022224048c9234344043c93e1e640425d251012c4498679361bc4fa4216221a3148b0b126c579032368389092523e43c8689b13e24cf937c1828a8970ce1c6459211171f641c7911711a5790b0af10627c679072b4e90719be1066390120e25c5f83cc5f1e4434434b10fa314809191ba21c5f84989b1e50f11b0e717caf0b13e4414918e90c51e45f9162361073cc4c8c12463c834a0a0f24f8e917e295250b11da42c8088113e33c5f8871223e5030212424042d48692237c368d524a21e2445ba4615e244e914e216438e345cf1)
(k 9 21 0x52a0e35441c48cf134c41d1b0cb45c32c608d343c32c699f247c246879ba196768748f10f141c7699e1a20ee7488a90a1d25e842c919a276842c853742dd1f0dd2164986e88723e3b51b0b13644f9ee23e3742dc5e89f10e31c498a91967b88590f34c4149509f3e4e53a46e8850e932c3c4cf18235442cd90dd47c768399f21d22dc9b0e924c3644a8ed21c48c4a9ca7d84f87b0d533c7b8f90cf17c588ed22e26cdf1962a8a316a0fc7d8918ed1f632c9710f36412e918fb2543043c8439f61f6918911468f88095220243c8c90734c43c34c9710a374488a914631d0b07312e1e4224a9146245050b512e214548911468b8908f61221e49b39c42c9182fa320be8a9110f626c29d070971ee9284b90b1368f84da2e1623dc458a318e29c3d8d51be3f52111721c26d0f09b2ec25d1b06aa2a17a39c6d234f32e43247c8d51da3c43cc6f8c741c41cd90f91ca354b90b922e40c8f9a207b2347e8cb1be24c5c9d21e60f6748f12363b4688d909742d190f31726e90105c8f32f4468c7196294fb12310e42cd31151012e43d88b21626ce72bc17a4446a91a39c808dd23242ce3)))))))))))))
(br 75
(br 133
(br 115
(k 9 30 0xee234494eb1f6279151c60ee9384696221c1342f22e3cc4644692a21cf519624a6e8771253dc7d8a70fb4143cd0108d38c908e90c62c45f02b12113c928a31e68384844f0eb17c3a52716221c9297a1462c4749110b913a41d210953ac28ce100f1b6315250ce3cc828de24a0ce3785f16224c418a31ee0c65382f90e918728519a60be5d8f11723dc1c262a061c67e9231623cc4380dc5f142495270d33ac9f06f11927c8a8e906f4243b48309f24c6c83ba461522f837a4222cd70468be464484769051bc2351120e0ce424608d327c17cbd11129c588379ae09e458c744c0ce758c52461fa6986106b1a6518329b22424e8918d338c20c469761fa3a88b0810de48c870671467683b44322634d050992c424e468811161a48996e09913c5892613249c5192124428c7994e1fa132488a31966385e8ed0de2dc498912462c4518929a60e63aca741d1f12508544c4384247544447cf30e518216e488d718e908639e227c3cc6597613e245031131228289091310e48c788a941c274549d21c62a4818898ce394a3083952419de24a1021bca30e24143bce922241c47c871623ac28d1705f1de7982886748c7e8f70bd192708444ef35c9b0930be2443b85d8fa1d449d111ee10a4d84096e0de45ca303d05149c8d1250be49c4d9e60922443389d1cc275030dd1b6354830508d54246290e1e6538849272a41aa8b90304d19c498a73ac19c7986f14e2dc6588d3942145b8f31523048b109122394338eb0ee234459ae8783488d0c62045b8b10813a42c49908d1027084a8810ee4f828cc91322dc831091164381c488a4236c1dca30ed314549a610e28c4c9ee176394458d31521764188d0ee29cd710d0d3484778e516229d130b114623e4c8b731c2dc933fc2144c84ca223841fa2f8e217a798488851b2474c90e10e66a8828e113e1ccc10e12a42f42f8ef48c18a324f543c41c79916126718409363dcaf)
(br 137
(k 9 25 0xeb1ee64a464842fd171de22c578a11523a42dc9d0429d6938ad0eb1923bd1f0f932c5899a23e32cc30f10bd2bc848579ee15e3dd0d06f2743cc758f71f23c48b0932ec548409221021f48c8712e42e44e9151dc454730af17e4c84c95a2c4d90e90c6264ff11d20a1dc498f91620eb22c4c909246648c31fe638798448f34347c8a91fe3a43fcf709f1327583b44b116408829620cb27c3e48920e3a45897221a3e4408ff1de31d230c91623bc768e66b87b8ef23e3cc638649fe18e27cc109f1fc19d270991dc0b47c87318e4884c91a11a19c4f99a19213c6092320e3e4398e911a6581f83e9323fcbd1622123642188b1d6334ad0509251f63687f8aa519ca1253044d87109f11a1bc8519620a3cc364428cb13e92a322a43d4bf0851dc3cc928810a13e4828cb1527e8495193a42fc798eb1ae3dc37932099274ad1271ee2ecb1374234319231ae2bc5f87893e4642b88109f3fc888870ad1fa36418c851462044597a0ea234408658e219c489212dc2044398e12a2b44e8de1011f47f8a111624a468b93e4748398b91ae2fc284b72c4114378b107d2f507087162234a934c2147e85e95a2dc408429321e26592304490a9087f8814943c47f9f209910e42a221fe8c85792524635d090991fe2b4828cb0ae2746f0671ba3984287341c19c648ad2464d85b88515a24cb136c39431c6f1d63a447cd717a45c698549b61462464c9fe2c4a7)
(br 119
(k 9 32 0x1b23346391f19643881066414ed15a4448e86c82615a3346708d3744148e90606e7d96e1d621c2b45707896e668569c23046e97a0ea2350f00d05628c5680b18219c4b08711a3785f8769b232c058389c20a65e84d24c2f43e8fb18e0e49186e9d228c47c26a4a0e68a8850929c24146f0878863ac7891a6a86a89316e1262688509d0dc60a021d23b4708750960cc608510de3544084d0712349083735c09a6b8eb0ed3349f03724664810212623a366a84991a10a4f8bd23e48c2344f9221bc648c606310c0988707490e24cd717e0c62580793e0c227ca30a320cff03709a096318871367981b8a31d22b46088519647448c9d0f102c6b8748751342446306f10a374319aa10a9087aa0a10e1f4931926d87690f0f535421d2308d1aa06c8682d44448c1b9253841443dce122a7d8439fe3743b43a52509a5e8549e210a24c5e86ca46318c9314134928631ba122324178519068d89313e21248cd707519c3d45c8ff19a3c50712523628cf70851429084389b3ccf90379923547991f17a53804c1786720a908f320e48c18c43a4a123494db0f329c5185190710a3cc9f04d06e18c4389f43ce30cb06e134828439aa304318f72bc02c2687099610a6a9210a137428cdb1f61bc1b8428a11ee304630bd0c66c8a706347c57a2e0c918c6d8468ae0ea18c869052f41a4f30de19c3847b9051723a4648f11b64987a8bd1268b8758ff0be4f88b90513e18c7087513a31c6b89347c24c4f95e5d8378811c20ad21c750d7172498439fe2bc5d88f99215e918919ee10e7183484b1ee374849151c6204bf0853e48b)
(br 87
(k 8 20 0xd70b50f730c538a926435c7118a092265070f338c41c8510710a6984c8bd192568808f31d63e47a90722e38c698429da30c54a360e219c2151b1922a4568e13341c4428d32122467d87d95a1324e8ed1c62a5110669112142647d95a38c8c8a736c3d42e44a8a141c24cd724e45c568c51270da8f8499c66a88f8810ad3844c86b9f21024d8a90852e4214c50673b42145699a1f62b51107115a2a50705138c144888a10d31c4409aa928f32462e43287323a264d718a24e6c8499f60d6414d511f3b47f86b8991025f87e9860de71826c7d10a13c829b609b124a9304424494ad1b613e8b91920249c878f511f212788f71f20de27cd708110e27cfb04541ccb)
(br 83
(k 6 15 0x1d6278c722e3dc4645f1ba404204fb0c31fce5324f51fa34c918f11d63b45890547c41ce311f0fe6b84c8a3067354729270f73044651b0fb23e464cb1168781a4399324848385ea323ec6b85e97646cff0bd1ba3f4f3)
(br 93
(k 9 22 0x24e3b4ad1ea464374798fb27c32c7d8f31468f81984114621c6f1011f63fa2e1b2588e908b9a6788828f52023c4589b626c9186e8799aa1943246aa362c44246a8c9106314919da07a49cdb0f31367884ea061aa45a1e1263cc818f519a22e6984391a1e6888f10f31ea8f89b0f923e938a305690d4944a9f61e636c5191b0d28097e1ca10e768729153543e4d30991226d88f9e22c4162439d210e7989b41c0b93951f13e23419c47c652fc26d0f3ac0ca4980f09312c2c49d0f54342744397a28c3b8918dd16234d0307132c1e64f85f1629385e9d61d649c2f8a344427c2f9231327884444f21e4d9ee07e8c26a8e50ee1fc368448923ac265110bd434444e10b113243c488771268f85889349c1ea4c8b1194264589072e40767087c8e12e47a86508743475911234d709309909e454d50d541c264f9099126798799921ae588459e22365188fa063ecc70c917a3b4588bf0f521c14c389c20e2788839d610a6d8819ee24247c83a360de4f8839d212a1c44989f18e7d8789071b64443894610e2143e88b4042c4388611e228c31a3a1aa0d2498b120cff)
(br 128
(k 8 21 0x23638c34d1d1328b88e9ae18c7288e9fe2362fd0f05f28c28c7d8f323a4d8d346c1346710e3fc3f49104332c17e438fd1127487e90a2363187486713a3ed050fd10e7984094626d2706e9b62fc4d8a30c73ac658fb2b43d44d8b70de0913d44486343c4f8ff18a264568268630d23ec7e97e928428a308514632d1b16e24c7989911d274474dd4641929387ea4a18c494870673843ccc312724c6589909b0be568568ed24416e438993fc2044c9468f87f879a4e0dc3186aa4a2447c8769462b5210b506f414748499222dc7f86312509d1d4d30a93c449431a4224a45c1b8631528c84c94606e1344ea221d618c4e9e610e4da0e09a4244d86313230c8c8a918a102314429fa3e4b1)
(br 123
(k 8 26 0x773a40584d20a2467e8dd19646c48c48cfd1221348d9ea1f68b8918fd2fc02d190ff1ba2fd0d0f53ac3d4869192466b81684341c4847e8873cc48c2690d1964846e9071f63f51d12318c788839170f11f21d4b51072b418cd70330be6585c90d30c45c8396e1c241434d213ed27119132434838f522e3eca30d90ad24c244318812f418c5e8db2644643649345c2344c87d1227c8498ad1e62450d09f1c25c85ca0632c1a418c9320632d210ad09a234608f510217a7f8991262e511494364848d71322fc28c7691724e494bd0a348449890a065887f84f0be2fc6c8b103d0da6987a9921fa6e8f30c943c8b1250711461dc8104f4341a51b1e21465c8ff04d40c9b)
(br 131
(k 8 20 0x25495464254371422fc2687318e18c4644a8931c41dc498378e21b24a8268498e2798499f2142254e309536d0510513a1cc8d8ff20c46c938bd24218c5f83884d24c548319069188a8e50e2136908c306e49c318668c320c639f60e206f4148e92a464419a60d9134468a91f634c41471085122419fa0f922423e448908e248c489b22c43e4851ea2a43ec5a92620c3f4a10d90e2284638f909a3d44fa2211d3fc5f88d18e27d19494134418731e631c8c8e30e33f44a946242384828509f216a1cc829b210e2f4a30f91e61c5190d91829187c9526584183e8de34c388951961fc3943393e0ce5f8a911a788668691e62c412c6f2420de3181344f27c1bc34a220c61da379461622449b09f3a4b9)
(br 107
(k 8 26 0x12704f3e47991149c408ff1aa32c6e8c717243cfd20a21e26d1b0c12228f83f479905304878429f2444430613ac1fe3047ea3610c8f8e612524c919051f21cc4c9b21fa3cc658399f22a874a0604c89a91860a4a10a318659b224a7586c9fa3cc31cad0bf15a3fc710f512640ca94241320ee8d8c62e46e8cb206908848a924a374868871122125c8758e6364938388cb3e427c1b9d22223792134c0241e8928931c41328f9b249c8691b036cfd43c69a224844d9ca24a2367f869a3e43c4951d24648443c7e9821e61c52721a1327290617e10e8f90f06987e21c6310f24c2c4498d930c47ccb10f38c9086f032a1e7c8ce1ea1ca40d250de3cc2b52108d43443c5491518e3ac26926132234e31f209a939161fe1bc4c8db17a24c02d1106e0c6918b91223cc4f83891a21e658d90cb2463cc5889b47d19)
(br 127
(k 8 23 0x993d4891622846d88516a2044a8cd4941c4568851f21f24ca1a10211c4c9d21c62fc2f9461b6384468c33ec234770b713228c264ad12a20658a3e24a43c8e8dd16236c4a89294612a5697a14634c21c25a3a36c64a321822848f8519a63191b0950c62dc1ca438e205f1a48f8b110a285252369087484b0eb2b412d1d11f46c718e124c34c6189d17e46c749250853f45883b85f394384db08524c2fd2709d1a62fcf527c1c45689910a10a7e8b707d34c708568851328f8439f615a7684c8b128c83)
(br 135
(k 8 19 0xfd1ba1ba8286a8dd40c6389b2421aa7c84e9da1fa304f107299618c7e8871462b44d9f61fa748494d51ba48c6391b1925f87d9167a86322a3ec49cdd2063f43d4c918e32c4947a9aa2b42b48b05f2743b474936464f30c50b13742243a9f62443b83397e1227483793624a24c5f8c62b42dc428a3236438318931968c9b608530c4689906332424cdb07509a27d1109310530c4f8609e6374fd109116444d50892c446c4449924e398a338c3a4668dd1c6494469271ca484408269b626c3748b18a1322844248118ceb)
(k 9 23 0x4c986658fb1a617a938c91e612242448a0a1a64a8cb24221c3b4458fb334414c31e28f89094623e38c69a0624a28c8c8fb3cc1847a85320a40c6986f0913cc4144687530c10c8b49cb70938d31ba4649191f18a5b9623e449c618f326c20438c9f1f223e4690d16a26c8c9d6196374789231f6464db0619da1bc79893246324938c60e9111126939b61b6868cd0f51ba7984d8dd3ac49c374eb21248c79a4a08716e939c646430c3cc569d6065374e312226c2852547c19c568f31aa10c8c9151823183ad1f21a49c7c893a4a46447c630d523e2b48d34c49438d2728c2224a8ad14624c2dc928ad1468f8f33ecbf0b11ea10a1aa0ecb715a2064ca3e23e6588e891162415190990963244887695a8684251f28c46c7a91124610e2c454a1a28d2711f1fa23e568f51624652511d10547cfb1f21f62646a86a90e2c47c97e1f62c48e8e124a196938f122228c7c9193cc24a5a8c92463b4819191ba4147e8278b11228f8f924c47c1f85f0fe1bc5f8f30f349c6331c23e6588f9e6196628658f324a414f511f1e617e4c88d0ee31cdd0d909b3845f8dd4341ea938a921228c789211326d84e86723a1e6458ad08d28cfb0c72c41d4374b71b21dc15d0d1e22c41b2789210ee424db075162162568c91bcd310d23e2b43d48d14623e799d62424946491b0ea19c474798c947c58826a4e28ce30c110d1f2698b11e62d428ce30f33343f4f50873b43f48f9d64f86a8f310319a708b11e22a46e86591f17e698d90833ac2fca30eb4946da321d61546d8670671bc3f8f30e32fc464c70b11f614c2146f18e21cd307f46c214508931ea2fc9f18d17)))))))))))))
(br 121
(br 83
(k 8 21 0x331923042f4648d21122d4570b53648381544297a6888f88539c2f44046925439c4ca0a1327182b9fa132728648813d438c8e9b6081132908e91b610224c7e8fb46c939aa22a1265a8e71fa414214f5107394708709be1463a42e9aa5c8899071260fa4c9f224e45c8191510a3d44a8259ce3f432d130d93ec3d50511f39413c4a9aa6188c8af0f23f47b8d120e102264ff23e4141f5130f928c214fb24e9188b91b23e3dc828f91ae39c464951c649cdd)
(br 119
(k 8 20 0x5c9b222445c4491d2044190718e3fc1acd50e119231d1b0569b24986c8fe2064e8e22446083fa361222b52108ba424089d072a4243c5189b42443c90a0a0bd1824f89b0ae88857a0e0fa22456a3a13a5c809a878d718e3fc6c917204488ad13a919da1b22e5270bd0e92048485e92221c27c8d8872466082752149c27c738d51d224c84a3217a1023c89b3643044e8d90d624cb707f17621c5b8933e42043c85718e126939251fe4244ea2205548c9384191d46c8389d385151272361d446c568fd27c2044f91b4648384292621c2144489d2dc2747a8fe8085689d17243c6e849a4e24e5d85da364583789f246246648af24e2464988b10e7188089b0b50893b44d8e73043b46490245c204df09d15a232449f613a16e658811926c85689d11226ce10b513a458449c622238439cc90da474808932ec1a4378810c624c4388b2e51f)
(br 126
(k 9 25 0x3b50d22c0d82f19a1343b4571f22dc3a84887d1e23e456a4a1760ba929721253b46b09f23a3548905713e4447c8b71963548e92624a4e85784fa4639c5689d0ad35c8182dd2537445d193642ec2b83909a1847886b1361d44491b1ae274499111fe9386c8459e24647c91b2125886c9461121224986509f364494810409ba738cb13a1b25783b8af46c1f43a8cd13a21d110af16224c56a1a1822749b3dc224589271ba0ea3b49113621a5689d2221622444d9274742742a8f52bd0111911949c7d9231623844d90313a0b120449a3624a374869051f62c49191613648d110bb08b334428d513646cf910115a8e89285d98249cf10ad365150fb22624a2a9030488ad2ec64a3632c6b88aa4e122204929b20fa7b8e51e23f84491b13a3b4928d508913a8e8b10990be2bc668b110e918588c13fc4d84c87f962458dd09d12247458a0a162519c60dd11639c7d91d38438c449e22c422d0508b36424c7f8c92ec1f678a4e1e21ac5d8fb48c30c3ad171be3b47da221121e25891b0fb49c5691115e8084489d1821129390515e6587d8d122e4446f9052460c65887d82b4745ba321ca3047f08128d1f)
(br 140
(k 9 22 0x13e7c89b43c5792324e13e7f8c720e0da0fe4a85f87d2f45a87507d1ba184d510f2e5150770ea458728f512a8885e90d22a32c638889b6384729120fe6b83683d1ea1ea4947d19210a8a85796a4343f84c9ba7185d90717e37c354619fe176448739c6828658851ca2e44884298243432d0517a44c3f8b70813751d10524e48c8e8929232363fc9397649838c2fa4e48416a939fe24e374318b745c2445e89949427c57a364143f89292a1a25182451b1b622cdf05f0952fc6b8c948c0e45186316e1fd0f0bd12a3049b0458eb13632c5f20e5c9ee22e37420c2f9fe4345a8f51ca37c51893a224143fd1d07da4e4a86f8a348c23a5c9360ea24c7b8892dc204428951d63fa3e1aa40c2f87f12a2bc3549f11322e6f82d47d3d41dcdd1271274845189520a8f83a91d1aa374bf0851724943a90912a8da020a30fe5e91d18246c7190d0eb10d39c818d147c3745e90321a2dc689fe0ee47c8b2c444c4f8af0791468b84f87f1167b889907254254df04d8fa45c5791d22227c5ba3e12a1271a4498fa27d230df2c4d9)
(br 63
(k 8 21 0xb72dd111d216e6e8b10d926c2dc4e8c71967681bc7696e8285b8929860f24d99213a26ce30b737c31cf109b1960fa254b71022c47690519221cf707d15a4944e89b1627287691d3ec26c8f8811923c4768c13542142f4913e420a60834a222c46a92113607713a639074041c66489d45c27c2c8b120e8f84f9f212a5183e91313a41c719ee43d2711b11b2f4588811be7583ec5f96e8484d89392620448c6f06f46c518f110e18c898ed21217a7c9ae1fe1b22445687745c245270dd2742d5031151da2747ba4632c21c4d8f741c48c2f9ae122718939f23c4e1)
(br 91
(k 9 24 0x1ce838bf1fe19a898c91ba1fe7888994613a63a4220e4244f8ff1071fe4ea2a2424447f9051266f89090740c4847c89f13a8b8fb0e10e1136908fb46c4847d8df22c1ee32d2111b274768932068783ac899032369090520e3785e8f71ca344224cd1da1be4e90111139c2f4689f213e588589c622a6c8448993c42c44c89d3741f4768e31263647c8b11ce64a4a1622743c4d90e94548180ea021d443ccb1b61ba70870a361ee458499f60c21d43dc7d13a36d130791263dc4e86c9368383dd1b22e274e347426c8d90d1ea36c358e31623644745e8cd1622f8e720e0b641c8b8ff20646c9f11b43c1e43e93a13a6583e94617a7d86f48c1bc1d49d07d10a454438a32367f8cb0651e23446591b20a4f83dd0541c136378ff1e27184f9f643d2705b1e217a459130d617e3249b1031e26589290e1b23247505d10a40c1e49d0de91826c5d41426d0f01d52532d270658ae4a84988912a45c769f61a22fc6f8750c63ec3c8873943041c9461be49c708dd1461bc4389346c3845182ba360fa4d89338d1f)
(br 77
(k 8 22 0x44c8a893a021ce7d8bb45c4e91b4943fd030774346d87f9620ee7685d8811da5787f8ed3943546d8e14244547d9092023848b97e1022c4df0df11139c408c92466c8588ed2021623591b1fe374579ae1822c4438c30bd2ec5f8af41d0110217c4a8fb22a414325110ed4342bc15cc91be898899822e416276a3a1e22bc6ba461ae2bd1b0af23a414449133fc364c312341d1f04597a1d42bc8110e067364db2127b810e898810cc6f8e708930c5fa1e22a1d437cd921a10e808f72467c83788708747c46d1706f43c8384a8ea48ce3)
(k 9 26 0x1210f720e27463a464047f9170579768e8dd24a2b41b25d8ff47c494579d65e9250aa0f1484d51ea1aa8a866a022c443cf905f0934051d0ad31c4041c91d0d9484dd1720aa31c8e9211fe6187d8e715e0e50509547c09918521122344809171e206527cf92362c42c48e8f930c22436c9916231d0518c3dc1d48e8b118ca349c7682bc4a8c71fe0da23849a1e9384aa463b4354ad21a648499132021544f8f723e2bc8299610a1d4878c70612ed0321209533457a2221a4242b5030ad474275111113243ecdf18e244474889ce45437c578c71aa3fc3786e93a1fe808489f6206244ad0f28b8929c62123ec8691120231c8a8448ad23a3ac729094943397e1122743c88b92231d1b1253e44947d8e72064348092a1d645c458325172ec6584ea2212617e888ad4743346c9011ca7d8950eb1f66f86f91740c1e45a8c91723751b47c47c448951b61c62fd171f6788a30d52224548f86e9fe35c2bce30dd46c1d4fb1e22e46384493a28c2249549c12a5a8b91f21442547924a3dc638a324e12a7883c8b536d070811da1da5a86d15a364454910cd2543dc7f8f238c4ea467088487d8af21222c758c945c27c57a0e2464548b9ee0af3851b12a10e588438853fc20e708df16245c4aa0616241d050d118e30c649031da45c668df2363ec8385a89d0ea394e11ae2551111b28c2d4768fb17e46c6ea2622a11c3b8898be1f2578909fe0ee6887fa221ee02d0711328c1ad0506b35c1d44e9f69384f8c31d621c898a319246c588d712a8687586b0588ba4743a92322c5d849a363b47d87f9111ce434264488c945c4a9c204a838a349471))))))))
(br 109
(br 83
(k 7 23 0x45c7e8a304635c6f84c89d3dc2648c9fe3ec2840f4491fe3dc4ea0e146464839f20910f5051191329081e8ff13a3c5151073a408d231190fd19c6f90715c15c3289d32c3fc1e45713a8887b87f15e3bc4e9b213219c5885744c0fa8c8b11fe41c89a361de4448d8e913234446caf2263f43a44c9fe32c1f4489be868658f720e122628d91462a47183a9f648d27)
(br 88
(k 7 21 0x1868e883a424648a84ea26132848618fd43c1fc4085713a6f89b18a4641b1ba44c9386f23a8687691d3dc16e8e91a1be4a88e9c617e3b43751d46c43474833a124845186aa0e1864c9152322552308d21e3dc8c9271461ee4c9e217e16e8789913e3347b8789be21e519f20e749c3787f11a26c4a9ae1da474a90fd2322f4628f923a254418c33fc2127e8d924a3c4718a309b0e63787395230c938548fd24e3c515055264244930553b517)
(br 110
(k 8 25 0x6b2748490123628cff21a48446c4e8ae17a7d82044ca023084e9de0d6275130930d6234771251fc4552709921e1027f91b3dc39c00c1f9fe1dc8d98a10911a738c91c25d89391524246ce3056a2643c8d8c51527687f843a2618a9382dc6310e878778ff46c244f71327c85e8631323851904311b15c358708c20c29387292711a5d87092609a1848a97a1023fc8d90131418c43a261468c8629528e84991d0d61fc5d889a322367689b1f63dc9383a52727423a8da428282e8ed0c346c4691d15a11a32c56a260b21e4708f12362852512715a3b8808fb24a6a84692726419c9289946517)
(br 118
(k 8 21 0x31a1a578f73ec4e8811f24948a830d1d0ef4442850d1f215e7d87788124a274f748c39c5688714635c7a8bb40411a778e722a8287d9e21ce8489189d122142344284ef202668468ef35c2249b09d3a44749086717628d0915e878828fb21e0de4249d1e25483790f1362145d9092466a819d23085146879c62027587e891a1e3945d84da3a404418224e34941fcdf06f24c10cf70a324684848a2a3ad07084942474474468b215a488e31d61025489295e8b8888df0434147c8bb05948c27c9190a1ca2a5090851be2f488a421526b846a2e0b221a428d14741ce879360e62347c8b732c2245481590245cc512341c26c3995a898359231c64143f88e91a1221fcc51c22dc2ed250779424043b8eb13e384829a61428b8df0830a13bc658bd22e44c4e96a246495150852bc224224433dc2bc508d12a51b)
(br 123
(k 8 19 0x11923a48441cb51fe11920a21a3620e7d8e70990b28b88661a2247410d170614844745905f1de0b87f11b3fc4a868946938938993c449c868df1de24e838993e41029384c86f89d1a63ec77a2e2c8f90593ac8391b49441c688df1321320b86f87d4943b9171863ec3fa460912b4788d71c63fc918170b52646f95e1f22642644ea4632c7f8af42417c2e8939460f2838e71be3fc5793614627448c5d0a32f41ce929232dc48c39a0e2b4494cb09b2323bd210651960ec398ff0e305d1b0468ad1cc788ee24a196849262bd0f)
(br 113
(k 8 17 0xde1751b10a19c46c54a1e3fc4c84151b41c1bd1711d1924142f88ca0290821a60a361248a8e623603e8b8fb1ce5b81ea3350122e8c91b23a21e4a9460be0be214d71fa39c8c82f93243c5b90748c13a918ff0bb45c3544c9ae28c222449231528787d8891c28387e8f923a28d1b49416e268338be49422e2f92546c7d833a3a3fc495070891528787d90f1fe4a88d89528d27085089142838b709f20e9184f9fe23a48c8ba1e22a48c8892113e47433a36112518838448ce28c888c9414ef)
(br 138
(k 7 17 0x14610a3c92709f1aa2ecad1260f22b489952778fb21a1aa2b8519021fe10a409ce146708519d2126549820f21cccb05499634c5d8793c41a62c8431366f89b18644c3e9820f21f42aa4a12293873952152254d307932c1e4ad0b63d4b711720e49c5687f96a4c84985a8d10de10e4287d1a645d2706f4945185d9322a41bc548950e682a361132366f8ef1fe2a4435171071b5090e10b70f28488512526c9d)
(br 108
(k 8 17 0xfb21a0f50f93ed0d1369383f4ef47437c738850ef4744d92148c39c3ed27414414869d624221475a126192713a4348892124a2ec4249510910a9187796a24e4da0e474810df4446486f8e641426ca91323e437c729861368384e88149c1a2399ce8988987e9de2447d848a4e32c24c4aa0e0ca1f46f895435190bf15e48c10a424d513644d0712715a7d8ee14248c738bd1322a45a8bb0ef1be2dc4191d1322ed133c40ca618379ce2f42b4d51461fc39c8506510a8e81bd0123a8382c8851dc264399110ee8488e8ad1ea2bc5491924517)
(k 9 23 0x688c90aa2a4848c11ca22e24240891152152438bd3ec8d8878fd0bd2048d9130814444a9d21f649c8b9c21ce44c8b8cd2224243591b1527a83184290e264848cd081444708bd0831dcff0569ea3ec3545e9d21fa8e84fa121d26b874a4239432ce1274344409211c275810a608e92261d2488d1132444c541c222484288bd0c63348698a18a709170d61fc578d7212778749250cb07e41c2d82d9fe196848eb10a1a23b98a4487a8c12428285f87e8cd2423acc50c54247d8468fb1d62f5130ff1ae8c90d0a9087152628eb43c204c90eb4143148686fa322fc7f83313a15c468ad15e8b8938ff2323bc648fd1ae4151d20e49810c2c8850c66289b0de28c6f8771120fe9090d15e344709051ae264f91e21a644c2c87ea3a15a878888de23a4d86f94613647487a3221e8687a8d50cd27456a421f2264889193944641651d2427586487e952474f105921e45c6a88b9361526287d07d41c45c548de23a26c9d0ff26456a4a1be474908f112123a608339d61d6698569fa15a4990a1fe39c498fb0c22263a49d08532c274d71d62543fcef04990a32d0f1e2578709111f2414428e91ae34425442a3a31424d2106f2a41fca30a110a928428cd1862a4c90928de578499328d8648e110d25415e4e89521a8e8f10a924a344f511918a728929aa84a020de2643387a91b2426887e88d45c2347c96a2363f87a8eb1f2628878cd1ae3fc7e9461171ae3151b2423ace10a32422d44a9d20fa404ef0bf1e235c879111ce3bc8391b22e11227c569071f2808379aa9287491724a26445c6712a35428c6f15e8c8218c115a3543bc8506549478a3a24a24a8d8170810ac2543f0ff1ae8e8929aa19c4c833a261aa90851a2e4042649d15e848878ef0674147f8e515e4447a8f91111bc2651b13a1dc214d520e9385782c9ce43c3f8172362148487aa2e38445c748f51c26284fa0e13e45c8d8af1ae3846f48cbb)))))))))
(br 115
(br 97
(k 9 25 0x990b60b69389289621e45843d253ac22c928b145c45c2c4c147c2c4ff20605b1d622c3888722e2f48a867494494c13dc2062c4951fe45c7688308b3dc2c50f23a6f81f4b71322f44287a8ed232234df08549c53a261d64648b8e34142327b864a021f2464b11191f26f858a1a10e6c83a98e1226e87b9c2162718d70b10ba384418f7414fd05b15e3fc4148b3a447c7b87ca262143dc5312a1e4234871d21bc45c4691f13a91882a4e11a24c8287514e879962c453a0a3e4869091014648e9250b944c9087591a132918808bd2541e41991345c234af0b10961d43398a1060c62350d21c14c389c238c74a0e18a23432c9d07e4344890514e09d43d1710920a7e8578eb21c3d5011c63b5110670ba38c388991fa3a448d111ee13219d2712324e658ee0712bc4191f24a15e48892a0223a3a491903122414fd0919fa20c7c8b71fe72845caf21cfb06fa261be819231ee3243c87ba1e38c40c9190f1e238c8896e3a410c71a0e21e938fb10711323a6fa3e3fc9b)
(br 145
(k 9 28 0x204588f93642c46b099444364e105d23a234709820d66984a85d11a3447d93a32c10a2e88104f8a20c640a3a264588a931424c70899232274254b122232cd70588d6444364992063b81850d09a15c1e49d0d622a5884c8e124c2b4a347c1022551d23e1b43ec9d0fb2b4f70e913241c8891908d22c5185a93e1166c83d4e120641c8c8d30de22c34c8d4941dc4889542421c4689f20e7d97608d13e5d91f1ee2c477893031899474868851626287f95a2a436509324182468851111dc3849d1523bc16c9311d18a83843916718428c70c72b42649d0911e222c7d9113145484e99613a0ba628fb1026081dcc510a6484e93e1622ec5491a7e84e8b112638c638fd11a2144252105b264518468a321e5d9aa0ad11a3181b0e90da2b4468f71fa11a6990e1268884398e0c606cdf10a3541444398a11a4e8cb3b5190220942689122621c938d320e3447c90311f4342742f03618a2dc6b0fb16a7788f88b0d66c82646b0ff2328f88b2c41ad2109916a324164fb1b220c4a88c90d2041641e90d20e21d2509916a2348c9ae244bb0910da1e49288b10221cf706d20e19ced2f43544988d0851465e8e30bd3dc908519925386988122a4447d8b510e10e7090f08731c688e31b235c2f4c90810512f4d52264d84084285d15a5e8d50bb26441c870d115a116868f513a708709c62a42049b1de5784f82e8de2bc2f82f8718ba878a905d20c2147e9da3bc172908912122a489996162244818fb1963b88989910a5e81dd0f1c22a4929131f62bc164ef30432ca70871623d47b9132122a51f0af1061bc7789f41c2327a9091c22bc5485e9226f87685397a3eca306714638c6393609f146908b135517)
(br 127
(k 8 22 0x4350521a5885891f4648e89b0991d635847cb14848883590d4547784f8833ec2dc588d523227c778e118213e7d8871ae8082b8870d626cd30e50b11ac778d30b148487835a2a2542c49b0ed47c7da261da2c48991924a4843ac9f1a628c2c46b12738428c8740c2741ac991620c25a8588b544c4a84a91d0d62044587d2f41acc13dc2229089b1622227480d8990c67b8438994740c63589b0cc1646b8d3414e30eb0be26c8f8810630be418fb09b10e7484ca0e102778318ee09618c438994643ec790951023ac418791367084c95262840cd51fa2c47b8ad0b11428388f8791ee49ca30589c6608819d20ad384838bd3ec28c569071823a47da3a0ad38422d0d1ee41858879102829761ee1f65d8c513a38c768a92bc1fa3a47d91314635cbd22238c4148d29c22c4390d1c237c628299f641c3ecbb04596e37cc70ad3ac93)
(br 136
(k 9 27 0x750f23a44d8f71a618e898ef20e0d51262dc7540c40c758360ea1e44a8e91ee15c8f8c70b41d5190751d6908759720ea5789121a49c40c23456a261168f8939362bc26d0921e206838489a63447590e12626c439c619649c7181b05a3acbb0cb10e1e235865a3a4347e87b9d623e484e50a92d4568719760e517c568934941345689d1b2848568b52bc990849d63dc424688d722a818a31ea1328c856a0224e47d250939767188089324415a819de0d609624ceb1162450738410a3a89311f20e7094e0ad3ac5390d1fa19612a89a3e2bc4881951f2e43ac819154843652709d12629d1908a92629c359a2102438e308726c2d44a90724e29c204ed2ed0508703713e1de24d1f08d2e424c91095494518870ef126419213843bd1313631c47c2189d12648457a0a1aa539f623249c18a818c74947a90920e1d68f86c89f16a1d51310f29c40c899462b415a758f219629c81a022062043c8d345428ca90bb38c7782c93611a0964389f15a24cfb0a324517)
(br 139
(k 8 25 0x752041987908710f4146f04109c871021447d8251b27686c8ba1da7c88285d3c42644389f404174e30ed23e12c6b0812441023793605d414415011361764384c8d62a471a4e09913e628bd2124644d8770ea1026ca260ba0b2438b913e38c27c768d61726a88d1e24652506592510a2e8808de11a768770ea1da6a88f9be24483a42125204768910b63bc4d85d07910e7d86fa261761bd071c63183ac898f1314878d908511a35856a061024d86c9221065d8398ea15a3c8e30911aa26465a426487683889944c3f4fb0cb324718eb15e40c5684c8758c6419ee115364438d112740454843a1e1f282864a322444d9621764543a9011de44c47c188671ee6c8fb1c61522345e9da1da8394611a226608cb1c2324234a31aa53844c5499640c7182f9272643f44c8c119c778af15a09d32c578d141c3dc41c873ec1748a91337c93)
(br 135
(k 8 24 0x6591313a18a2dceb1da2ec18c690758c63b45f0fa1d62c4b901b10518c8e91a06b18c5d8cb42418cad0358b114e2ec6335c2ec659fa22622cef0df22628c6b8199964883bc4f9da2345b8d724e818778630634745388b38c18c718ed0cb4746a8319d612c58a4a0ea20644cbd16e2c46f8c71c64d82585b1c620e5888391649ca90588a1122314608e93b41345d1f2464314589022a41bd210ea4382451d20a3c4264b918e18e7c9251c63ac9306b20a26c5d84c9d62b4af)
(br 87
(k 6 16 0x20e264848ad10a37c698eb1da3546087190113a132838ad47441c24d0d494244818fb1329085c87321249c2049b20a3b47b8fb14e898459521f61be708eb20e26519)
(br 83
(k 6 13 0x11f40447cfd21a4247c8e30bd162838519213ec47c58a0a20a41c648a3242818589ee08128c3990d12a35c65a261de41ce9)
(br 130
(k 8 21 0xd927449a32232588e313641c41c56a1a24478889a121627e8ef1062ec7b827d0313a38c4a8eb1963047d90109141c2551311a24c7ba3a152434718729f626c898910231224983b9628f88986fa3e1468487310e364748f92322a47d82c88126c26c3592222624c838f73ac234b14543bc8f8fb1072c422c4c87d1ba4e8cb48447c31c4696232c2c5011f60cb1ad210819024546a8c710e5d8ef06b20c4584c8ad0964ea4e1e24542d4a92121422044d8b147c1d48d11f38c09c910df484ed)
(br 124
(k 6 14 0xbe6593e3b43786b27c6389b44c4584f9f611a05628d1320e2dcef07d93e7582f87693e2dc3788b1d28187e96224e13e3e9ee1de548838759623ec418f71526f84244f8df47493)
(br 118
(k 7 17 0x3ad2540428464a1a38c28460a2a2025c85c90d364494518873ec20cf11151ae7e83c49b11a8488a9d21251828f8fb2269084e86f8931fa8f9ee146548508ad1ee244468510a31d444c850348ea5b828448a3e7e85186337c9087b93a3a421ca94741bc278851462445885c93610e344628c610e7491309b2f42a4f10b923507)
(k 9 25 0x2c45b87d1b235470a2a4847e89b17235c4890923a1a62744248689510e5d8c504c881434204751a27587e96209b2c4568b50ad12a758cb10e21a51a0223a7b88486386d34c398b51964888490d1322d451858a0232c7ba428f8658ad0ca27c7892123a314469153bc13a8f877a3a5482645188b1ee3f51f09b12a21c2e88b474808a938c37c4a9011fa21c8a92518a10e2551d051a3e4d8e90633dd1911521a0f1434670f5344404909ca274748808d113243474a321c67783e89920c404688c113a4648aa3a24a3c43951d14620cfd0b1232454748f11d64d8204eb23a38c589ee1d62c4808e31ee4588e9529388c83a9aa12a212459c24340d25b85d1c643490a3a2324948311d106438868ef07547481051a3e4f82e48f8a91c68e91a1023b9f61b23143445689b1ca8088e9f617215a8697a2c42c49f09f0c71d4588fb1dc1d44d8a90ae8485189f1be7b83a8fb1ee46a261a611f1a44587d122264b71620ea21c4c8de0871bc9b0c616e0de6c8fb1d22c44e97a1368980a89d10a2c48306b1dc27cbb1be1aa0f27089110e2425e8b10b11f6418ba0bd2dc37863235071150b124a758b91c224a7487490121c518649de24a8489f1e21dc2ec3ec5f2023bc454a90953147889d10713a3144293e0d6254df1ee8e827c56a3a3a47e8a315215245a4e09e17c37847495136384868c737c438ef050a3a4f8e946424a6f88e93e3bc3b9060be1ee6f88e8d31f64f82591a9086c86f10215a6282b932132358408331d43b8f71620754748d035a3a4fa26818438912321ee7e8f520241c4747099624e7d8708e31f6848659ae10e8a85d8fb1c65c88e9d61f620463a263c493))))))))))))
(br 127
(br 83
(k 6 18 0x991ee174608f9099182589270b1119334d511148414cbb1da1d63f47a8bb28c2c44c8a3176898728b124638c8992108d22c5da0e1467784c8eb30c44c519f60de24c618993a43f46a8e914635c464bb1ca43d1b)
(br 87
(k 7 19 0x768870a11d2304d520a066912748c12f44c8608d51122651f1520a127c9084497a6984ca028d8c51323045e850906414498729aa15a20d230f73e47792709d15a7a89b15245ce111f20645c1e47e9d646cc31130892fc808f921a40c2fd2718a10a7783588924269889a2e22e5482d8eb30cc9)
(br 112
(k 8 21 0x224224ed1d21dc1129297a0d67a87a8c21153d47f0ad274ad17a46c608fd16a3ec3f85693a3c51107f15a8184e88d9128c86691711b1d6929ee22e2843b9031ae1328c9c623638c3b91131427c41901236498448eb0fe0833acf718a1de818fb09f2742328089f24c324e308b2a5270ad24e15a8d88da2a3f42367da2e15a82893a3214220ca30f7146789760d622c184eb1ca15a7d8ef18e40c27c930ad1063f44989f41c3ec698eb057175250569d67b84f8ad0c23dc359031268d846c4fa4a6282e84395a304bb0990d22245489f12a9387890726d1f0bb1ee1ca20456a361ee9385693a45427ce31ae324698759e220e176608d547c324449060e22245688334418a468f115a8182542313a1dc818f29086487f13a19a6287695a1da47cbd05f0e27b82f46124c8b83dd2515a7e84589b1de718388ad05746c499760ba31417ccd21a37c6492111f2b4830ed28d23)
(br 139
(k 8 20 0x23e639090d148ced1de1072ecd307c8d53b4a90f540c3343b4d344c1aa778d321e7d96e3e4498990bb3243448d1621068387d8b11766a8649de78847c3d5253ec5f8fd0d62c4dd11d1de324588f126c20c4f8699de1f6688931ba8d81fcfb1de47c3ed0523231446cb120e1ba4184292626c18a3c8ef24e5d9d61aa204468f51822c48d89322241c7711d0791da788669f21f22848e9aa136848509de102355010852220f2284d5146648498c917a34412cd5305210b70e20b7344fd0ed46c818d31d628c5a86993219a889ee162234234379aa1924c8829da11a908fb1011923545888d2dc2143f93e1468e82c9261623b827c8e8931461ea0e26ce310f1624744c83b93e23a498950be1d64183984b23a838d30c605617c4988b2424750106b46c18c9b37c16c7589521222c9190705b0cc5f86ea362367b8689621e28981e84b26c3ac5886337cc3)
(br 97
(k 7 21 0x5891f4144996222c8d91f2023247c9092641328f9d607d264850991a426463058a0a3b843d2523e415111054844144ca4e23e4d83ac5889f4150311f05511a4588f9061f49390520e17e3944849f46c20c4f8e523e222929d65e8388811231f416c7f05b1163786313620a18c771051368fa2623249c6292521e20e234628e52365e8b71360fcfb)
(br 111
(k 7 20 0x11910238c499421626e816a1e2224f92309f3e47b8a316a20c8e8498c60b13442c51d113304758589ae16e2c4c516a1622b4d52640fc46c7c93227c319a613e7d85b86a92642441c990eb27c20428cd53ec24c4fa321263551d41446c3f88d9262044a91d13a1ba5887696a13a2c5190309260fa7683f9622dd2311d3ec1cc3e85f3143b4a30b1232444698f120a17c4a8811260ec519093dcbd)
(br 113
(k 7 17 0x3b132414870a60fc428649327581d98213218ce90a30567b81d9261321622c89f19225448cf720a13e518d71ac264758b60c60fc588428a321cbb0889323bc0fcc91262c4769161464d8234439aa0acfb08720a2343ac9912620a90a0e1ee11f2125f8f71ac8392120a0ac7d82a4eb4442d8e904392640d1d0fb16249d2301326cb7)
(br 130
(k 8 19 0x6a962729230933a48a83f8a93b448cf10f11ca8983944708b44c918238ed46c2e96e0e93b44989d40c4244243f98e5d8468b71622ec9b08d11626c818b122a2ec908a311b464d70ed0e5404849111ba3c48c85d91626cd303e8bf46c46cd70b61ac458889e234c4d8569761122b4609da7b84d87f2022744f8931767786e8d513e13e728f11d22c4951190a141c778f70ad404868e90cd1aa8882e8ad24c20e318791dc202449a6264eb08d0ed2f44f89d1262dcfb0a915a3ac778899d215a4982693227424cdd1273dc1aa4489313a8c806ca123e3c43796215224c8f8ad2342c4508f127cfd)
(br 107
(k 7 16 0x2690e24c4f80b902126588c621c498fd10a3a45d9aa10e3550308d13e21cf908720c1a64391b13e88840c871922c43f08d1262464f8b11a683840c698a60fc4091d04146c3f469a0e20e46d1903f20cbd0c916227ca308913a2c43944e8b146c99)
(br 105
(k 7 18 0x9f08521c13a509090c66a9823f45688523a10a938939160c1215252f415c8a87f1aa224444c515a0fe224853243b421c7f13a5b80d89f127142438634041a43bc870ee0f2898631ac214344608f12465ea0e0a118ca905e9da5184491511b3149904d0bd15c1f8630631fc819270ef1da3c4892460609de3c4bd2ec18d0113217a132758952463584491626d1f0ad13240c7a91114626cf7)
(k 9 26 0x6688d18a3442f8692f45182b4bd21a27c7690e11f22648c88858926438518728b546c6e97a0e92f5030a30b546c4d8c618228c993dc24e5ea0e1aa3343b4f915213e2642145888b1366a8ed1527885d8ed0b22b4c103c9aa3b4c50790ed1e228c4c9aa112669921aa3b454a1220224d1b0870e246c4d8b70b10fc354630ad2f41c51312707d46cfd06b1268787e9461aa234568c540ce505e9622d44d9130ad46c8a8ed0c6404dd0bd087204768389621761f8768c6264808a93a42dc4c91b08107e748cd0c626c809ee5f843823e5d9927288088520624ce90e52c43148187aa362a421ca31fa1e2418439f22067485d88718c49d233543a46a83e88b3949911d1363543150313222c3251b37421cfb02690e40c7d890a367698e3c9011d20f23488507e112888fd16a2221113a4bd3dc1e45898e1ee1e5190f7079164f90bd16c1544fa1a15a35474a421620f2648d51da1461e47687f1fa5e97618a8183c8d10fb46c9311b0428be688b5206264769060b1404648f922226c49c4689b1328787b8fa0f226c46815a4e20d21087254e50d11aa1545a8e52021e24f82a91d464588ed1368383c91b11a2a46291913640c770c91ba2345b8e91361ba8c8378633142345b8ed0c62045a919354354a90c92642b442926848284b117a092908e91ee47c2dc8d926132809167583188e8ed2dc4f85099a142304bd0633e418c2846097a6a8769d21151ba5ea3222a3b46aa42192454628a320e424608c71ca888204631268087684fa3624c24cc50d63ac8a860a024386a89322cef)))))))))))
(br 97
(br 117
(k 8 18 0x2e88527c808990950f25388f86a95e4942147e93e15e8884296e13e4687f45c890721d4538e323e10e2546698a2344247f08f9aa264338c68785387711f3341e5210952148286f31c7482651f07f2dcbf0751da1da4f92104393e8891710f0ea8283c91712c45c828bf12a41824c8517e33a0e24221e47ca70ce45c5b84691723e26449a4a7b85b87d20e13241d0f1071bc638f711a2141bca7045a1e8888888b47c3dc53a2e0aa3f8418bf1ba47c5386f0ce45c4fa36938808590ea1528e8788dd4943344a8e927c1350f37c19c265070ba3a418cdf0a73f4b1)
(br 125
(k 8 17 0x768489014442e42051f4747c84f8bf35447cc74948d83f1aa1d48884f97a21d0f11d1033dc768f914447c5790116e07a878de0de3e48ea4e24e1268888ea322e46a91a3a4428a24545e91f10e2348886f24e1dc53a0e17e4448e9091e20bf2dd2123e1dc6e901044a4a6a816a4e21e7c93615e19c7b81f93e21247ce508524e44c68839a3e4381e86726c538c748c3dc8f84e8891d25f84f8da20c1c61595e16e4890108d1422752706f29d0509d24e8c9c62d4484e120613a7e84989d18a44cf501f9c23f4f70e11064447f2460e33dc6a903226242404dd47c2027198e1fa374af065a022bc4f8913642546c8d50f25385f88d0a11122350f3c517)
(br 129
(k 8 22 0x1c22e91b24a31c4392120a6a86a9170fc539f23d48089f20e2bc3f5271073c4438ed32c1ba65a1e0fd3748685d1b21967a8ed07741c7883ca422988785d17e22c8489b24a17e8d9ca1ae29c385272421f23c5071da31c710839ea3b45a8c71e229c850489fa0ba29876a36214354f50cb38448d0747c45c6a832d1f394548f90e53c421ce10459269384e8a91e2838732360f26396e1233f4389620658b60685d24241c3884b07124a45d1b11626cf70d710d20e5f88d9ee424428c505f45c909270de0964f8e10932bc8785794e3383a91d1623e4918af12a0e2828709221962547c93e116878928919c22c4579ca0ea45c828e11f24045784286e90824440a4a27c9187115e7b9be0792f427ce10bd2bc588a720a1d4e9)
(br 123
(k 8 21 0x45c8882d9c64147691122e2d91520a06c1583b11635c8489b1ea91891a1e11637c3e44548b4942444a8e948c4249b1ea1364747715e8985792341c1321c8530da49c3f90932c45c102458c144c22e8991d32c4a90f05b22e71a421921228b8bd05b384828ed1014742e4e305b1964444392744c2dc8b13641d1f09391332c908e324641c2d94e17a17e8891d11138445c9301748c7a8770c63b445d2112326c43ca7049922334af070a4e26c5392547d1b)
(k 9 22 0x8090d1f22d432cfd136196212315231bcf110a085364f91da18c5884598e19a5381bcd726d0706b8cb3b51f0f118e4344d9070d748c35d1f1234249088392a3f4579ea1ea2c45f8653742c4659ca0b535c708769521da668af03a8f541cc70af1da7c88f9ca3751b0d11b23c41e26089d1ca12c264159160853b51b12713a46c670f104b2243b8dd232659ae23a374374f91ea2dc214ed2462bd0f136898638f91ea8b85f92323629c658838de2bce90bf21e23e43d110ea3843748a89f12343ccd0f51c24a88095e1da5881b84d1fa2fc588dd18e7c82e91f1623c457895474384728ed11512a7c8b146c22c3a8912023f43f50f084a1e5f8f10cb4743f8808f946c58a2e0af0dd2108e9fa3b48a90d20e3847c880a3639420e7e8ea4d88088e9da4448b8888ed19a4f88b962394878198cd0a2264879091072fc8b8b11ea9188387526d13054a0227c6b8e52424744848f9161264548fa461fc4883787526d0511b1622443a8dd1e20de899011ca2dce911d1f23848389922a22e8d88e97a3c4828af18cdf11d22217e254439050363141590921e2c52310f13221c7090122a49c8b10f24e4d8a705b1be22c8789f22226d1711109943c58843a2e1ae508930c91da3e48510f29c45cb724e142454499be2424148b0cd15249c1c4fd1ca5f86f9171dc1d45088b8fa2c4908d721e255010911be1d4af46c394578464fd46c484509ea4243d49b23a0b69188296222c8ba3e0af49ce908c84fa468d8f122211509e3b51b1e23a488a0a23e0cc2547526c1be6b91d23e4548b91612a878a741ce3)))))
(br 91
(br 118
(k 9 29 0xdf22a27426c509de17e838fb19a194869de3d4759072261f6348330df1f66a89f19a2c44689d49418c0bca146c24c36a4220e3bce31091d2334808df34c0da508fb1ba2f47190a24a28c849210c67b8f10633e43ac394ef1a61a66f8399ee1423688b13a1423291b0b10e21a47c8c912231d030348ea428498f71223e47492132c78a3a0c72062268e9de34c6f8f90631f27b9071e24183a8359c22e47a8cd22623a43837d1d18c1f4f710d2f43c47b8c710a40c9b13a0c605e4da368f8698568a93ec47c778fb2841f650a0e1427888311d10e2343aa261f64891b44438c6a8b113e0ba56877a3a1428f821c6d0fa6e8698ef1ee4448d0712fc0ba2fcc923e27d0320e1073acf10490df1cc4991f2063dc7e8569de1e25c90717e898448a117246c4686f15a7d87887122c34c9d45c3ac6683fa3644c568668df3bc838888eb3dc334c91d22a4334fb0a91f22b4d113a1f26e87c8ad354144c706a90e8e83e84b0e64847588d23a22c4ea2e1261fc4e91f40d0f07d1422a4788b91c627c5889d11b0ba4682349f13a3344d8b144c2b47480324505)
(br 124
(k 8 20 0x1d61d65e8dd0d237c374f510a1f6498ef07d20624c48c851de17e1ba2c84293e47454a2e17e1bc1447d11b1fd2709313e839c61de2c475a1e0b62f4359130e31a637d111270dd24c4ca3624e458309360ca1f44a8b108b31449a067b8629250933dccb38c7792709a46c21c1351712249d1111d1744745b2263a4494cb09f26448c3f8633d44746f9271ee3d48c9261be5884888512a8186595209a264488b11522143ca1e8a89387d1a218a818f52123748988b15231c65832d233bc264658448b13ac458a905b245170c50fa16c458bd41c49c9b364254018330363844986320a0fa4c8bf1623bc2c4428ef15232c3e86a91244c17c9945d01)
(br 139
(k 9 24 0x14cef17e3848289d0e31c2344f51521527e838cef36424c628339ea4943d44f92538c8683ea321c64d9d61de1f44c8d144c2026a84d95a20a4f89106e9aa588a337c16c27c488b146c27c832124648984b1111ac0fa5e9d61be2c47191b26cf703707d3ac298a92260e22a44891b1266f8d11328e84f84f9c62645888d09f1627ba461be2123dc589d61122c431a360813ac930ef4045489d43c38c4d87a90d0f275846a321fa8f89124643cc703b11512c358e311a37490901042a028d8414469c6162899193acd307ba2615a27ceb1133d427d01119384879230530aa3dc848373bccb0569233543dc9f1120da7191508147c2e4bd111234498408428f22251d07526cfb0c52022f47a8c91961a63dcd915246c9382e4ef1be7586fa1e3ec174079c21c212c919aa4588d8d306f3ac718379de10625445a321d67a87797e1fa31c758f51067d848a460a616c898934443ac638e326d0704e8751b28e8bf21e37c7181d5191f62e49288717e28c21d0904b47cd508b3dc38c9b05d48c0dc7e91f2264f81751d24d0309b1422147a846a2219a414909aa40c0bc2c90f1064247f0c511a5e83acd30f222c199b224cf1)
(br 136
(k 9 20 0x274274e520240cdf1e23a46592711b2063d4658d331c3c47a8e543c0dc37cd120243c3c8cb093334788828750f221c709aa23e698e90d12b4fb3948189b1be16c918659f60ad3ece10d61f64583ec7924e274439a62463ec950df0793844da3612a48c7d9e27b81e4e11362e43d44d88309a6f87d9d21226c821c610df24c3a8a14742b44689313a849de1d23ec5f8ef1362147a8e523243431c77a0212a878779b21964246c8d31f649cf71be7583dc1a4e50b61bc7a87332c308509f6196424ef08a92a234f10fb3a411c7b8953ac1bc3c936838628950fa23a3a89f20a1a221c7d90523442846a2a11a0dcf503a8fa3a44387311a384235051526a9c61b2474474df11a27c568c90fb334658d315249c1d4569d208e404308f73ac0d4469e21d64aa260d634c7b88b0df26c34d1b1521be87826cdf1ca454869220509be8f9c221a3bc8989b40c27c4d8a915a7d8608d33c446c9386711634c848309ee7583287d18a2144689f38cfd)
(br 130
(k 8 21 0x1d693a3a6c88ea3e3543dc6b11f1d64986ca260f71d4fb0c726c2fc4f86f12a47cb10918b13dc9086f0fe0de46d1f38c48c4a87d18e242938d51362b427c5691f2c51507f20626c6387b9628783e8718e91e23dc7a9a22644f83f91d0e927cfb0d10de264b107d26d070498994542a48f9c636412cf709126cdf07511d24c2a4d924e4583a48a9263042b4488c113e3a88f8d67786984f9be41c27ce30df3948784c9ee4843dc8987918e43d0911f16243c8d8c748c22c5c9de4e87e86f9263bc2742e46b2f4758588991a27a8f11091267191a1be0ba3e86f1321261f4ad09941c24c8b1d234501)
(k 9 20 0x1d2818ef1093d4878468631a63545889906c88523e6a8ef2f41745e9ee1ee898649369181fd231267d832cf50e643d0108d9921ca18cef0d91ca6585698e33420e759a61b2808c108b0fa1848d90121e0fd1825e9ca32c779ee0c1394fb0fb1253dc8490115a2c4dd08907f364f10f134424a308fb196274588a91a2454808990ea34ce90499d210e2846491f24e34c549b210a21e848b1079192285153ac3ed0104d9de7e8879013746085089d1627283f90f087224918bd3c4d501b97a1cc758f122618c3a4750b14648089b37d1d10105b40c778f11ee23e838fd1ea20248c7b8e91ea40c9b1f671a3e3ac4d8f51d23047e84d9c62367d85089b41d072b4eb196344698df13221a848e304da3e8da4a23e7b8698fb1523ac49a062364348390149c1fa8f8a918249c34cd545423e3485719627c8a8d548449c8f8ef136394628f719a484f106d12a2f4668e91ba1944ea321f63dc38c30a4e48434cad1321a64584a87113e3bc56a0e1f61a6838ad34426cdf0931428d86991927447c758ef32c4048a89d1823c4a90779f637c648f110e3f432927136344568a923e22d0347440c7a8d906b1be2447d88947c47cd30d91fc4983183590e28c494793dc1a28ea2a1ee40c3fa4e1ee0ba778ad26c1747e8d538c19c2121ea3a2b49d48ce1))))))
(br 139
(br 88
(k 7 15 0x438539461ea929c617e21cdd0e310e698428539461ba568a93ac38cd907310e12a374539d62fcd50870de43cc70fd1462b42b4eb44c3ac8789f23e5c82b46f0ed31c49a0e1ee3ac9b1231f22b86f1cc768bf2363c4488c121e18c54891a2626cdf)
(br 106
(k 8 22 0x2ec3bc938e126c28c4390f1da192364cd1bc1bc8d9ea0de384cb03314626c2d4872423b4169d61428e88e84fa4e12c768df2423d48d90a1023ec46837a4a1468c9071be6383d48518e4c8408a11da38c1bc890ad13e6c8990358f264a3e0813ec26ca1119214134870851427588c8779026c82049b3d4112929f231a063ec758cb236034118711da0e4698bd21e26414649ccd0e2344828de2424297223220e378ef172344658f52a423e46c8e9d640c938ef1962144e8ed2bc38c438f515e464788d91191ea3644ea0a146414950ed10e9084a8a323a484bd1012fd0903189f22a908bf0f14744744fa0a24227c5a8873ac7784088c92a3b446cbf43c2044ca0224a7d8258ed2b43f4818f51de2423f87d1da24a7c901324dd06f0ef3241e8671f627c5185d8c913e3851f48c484468cd06f2f4a7)
(br 94
(k 8 19 0x10a19646ce11fa1c27b8a30f744c32d0f07e9f63e47ba061ba78821ce141c27cd910705747c6c87093e24a368518d91fc27c379ba10a5789d34c49c9f21e18a4684f9f2658af22636427c3aa0e26c32d1d11d13e4283c859142519d60ae1fa7c83e93e41c5185190a274ed0329a23747a87321a41c898908d93ecad07690a1b24c8ad20e28cbf06893e47c27ca309f40c5791b09f1d4898ad09f474df46c449231ea22a7c84893e26c5388d17e1423044d95a13e42886a0e15a6f8259460de8982e85314626c429721b23e4f111315a3c4428a3474ef)
(k 9 26 0x6f13e3e47b8753647d91b0bf15a27c8d8bb22a0813bccb1a23c463865a060be31c818ad2343445c8d90de7d9da3e48091d22a4f8fb10e1bc639031163dc6c8284578851527784f9b2454818c732418c439e26987b89f1962043bc8d0ed0de27d030fd31c27cd30ed3ecdd08e8ad24a19cc908d2146589f0ad36423427ccb21e46c549f211a518648ad08d3e52104099231d190788b92343b91d13e2a51f3ac3b46591d0ba1d4df0870f9172234869da4643e411a5c99221ceb0891da688578c9364234c71be0de15cf144413e7581826993e768d10ed18c1acdd1e22743c4579192343e44092136427c6591b475051110ae5387c8768d927c8c86f20a1da438f10d13ad0707114612327c28c6f324318468a321c254428dd21e2d446982414284df08741ce30344cd23a19a7c9210cd304808ad2122a4ed0cb1ee3d45692317e40c8090d11b3bcc90c110a27c839c618e27c3f4659922b4549b2051474809111a246cdf08d0df27c8e8f914e8287c9e20f91de928fd1be46c569ba4985a86485aa3a1ee869c6414244d91961a638cdd0719f241c788d93d424c379be10938c8391f1963d46e8d927c9910308d0de24cfb1111ea7188305d1321f68d90313a2b4570319827784698e11a15ceb09940415c2b48d41c234950c51d61326e91b232494868f517e38c779070ad4049f0f27d9031a22d4808711523ac8c850a4a11a324ad23e31c788719321da838ef12a8e84684a8871722b89310927c0b4910930462a44a8914743ec7a8391229084042512a245190911a621d0732c23a4f89123226c4a8bf1e248c699be11a18c6489907327c6f8ef17248ca309f23e484938719ea41c27d0d09f49415c49c9f26437438d031de2fc3b90d1ea47c8d15209911a2b8df0de9184f899275150f508d31424d1d09343426446a460721bc750f1374174fd07e91a41c4f99a13e4a8579527c84989929ce1))))
(br 145
(br 88
(k 6 12 0x1be1be8f8f713a898439ee41cbd12117a6a85e8f743c2f50318e13218c439c622641c8184f92225471a0a0c61c64389f2061a2828a732443c6f88793e314244398df2fcf9)
(k 9 24 0x3c4748a718a0bb1f4ed1de5e8e32f46c8c51a23b42746c8ed1ac43cbb03f17a7b82f4b90e63ec78a0e1da34c7b8ef0cb3ed1f0fb0a274849cbd0de908284f90d1414e31190de8d93e0bd3b48106f15c4944549f1153e43b50909b11a8684fa0e11a27d130d11da718788d10d11a46c8e313e8f825a321da378284bd0b93ec46a0a46c3b48118c234222364ef1fa5e9090bd2126b8689092324851d0e53ec2225e9193d441c7782e8a30fa7690f1f67c82e8a320e13e2b4ed2123e4f70d923a27c7ca0a06b3645d8f71da2a4899d213e7190e0cb21cc70ef1ee3c41ae868389ee7688e9f624e3dcf90fb1ee84842a321ae37c778e9196878748671962b50507b9723c5071071de3b447cf712743c7d93e1be3bc5791915247c5d8d71a231493a060cd18a5e8e91ca2a51b10508e6387685120a21c8d92721e41ce324c1768285d9ea314929151fa1c607338c2f9be32c879251ae1be41cd93e438c27d0721e888498f90bd18cf70d71c64947b857222474f12641be5e83f8de1f2468468ae11a8d8379de08d1bce324e1f231d030bd3dc2f44686f4641bc7b91f19631c698df1fa40c6b902222364174569ee1ee668bd0e32bc5190311f20638c5197620e3dcd30af49c28cc706715e34c848d71f641c749964389291f13210e7b9270fb32c7483888741c8d9267082bc3f24e46c38c5f91f11f18e7790e1de2b8519132327b88f8f70b238c9f0f718238c778e915a4983bc6309b38c49cbb1a22266b8c743c27c7788732c1da1468f90e18e568ef40cc90850ad1bc818ef0bb242468fb06f464668c90e1132414748ad24c4a8378e949443c4c9460bb1bc628931de4546c97a0de2b49284999a3143c8569f629c658378ae28c35c9506334c24caf47c2f4378fb1da3a4908379764f85d8930574249389f10a5f86288d1f638c6485726cd5))
(br 79
(k 9 24 0x11119217a2223ac729a6898e924e1113ad1b07f18a3f4699ee1962f50f0f51ee6f87a8eb1d246c93a0e0eb1e21845a8f5226244609272f43a921202778235111d24045f8df1ba2367781d688a3e49cf11a62367e8f5354142888518e92023bc6a91b324e30eb1ca3d4938e904286f4446e91f08523e8e8e92423c47a9aa4250308e9d617a245110d521c579272263f47a9013ec2123f51f22a23a8d8d711b23a838408931922e4789ee758fd0de454808910bf41c7b87b91f1ea698f11ae20e6fa221f63c46a8dd19a3d4445074843dcbb0cd14247d0d04ca3e7188d91d15e35c7b91f1263d4908e3176818648e33bc24c8a91921a46c8391f242939c223e0be1d4fb21e15a818e32261e22d47d97a1c22f51b3b41fa769620ad3ec5191b0a643c7887d192264264748c115a849130eb2063ec488f10aa43c8687f11a44c7796a10f3547b8f13444548e91b37c284608f10f50fe3dc77a2221a688e91b25e88d91f15a768278bd0de3c4808e91de83814c4ca3e20e8e9130a11a25e8e91de1aa6f8dd464304568d507f32474a4e0e334c4c90d22658a0a1ae1c632c5d91341c2c4eb1073ec1268397e3243acf71071d63ec7ba4e3bc1fc498f718a2ec58a1e3b4f9)
(k 9 26 0x1521de5e8df20643c8081cced324838b11321ea19a778af1ae23e6f90f2362c4769aa1da20a6a9f61f6444828e51fa3a4808991de3b4649c223a374639d61193ad1d2125f83acc747c578cb12734c47c4750335c3a4325113bc474e311d0d23bd0f0e32343ac40cc926411f40c444ef36418d0121e22420a819761a2414e30612026e882a12314d50331212225f8cb1ca192448778ae46434cf510326446a261113543bcc917a7c8888f92361cc8491d11a38c13c174eb11f444254e90c53bc6988511138c848778de3f4d541c41c3543d5053ac474d31c63e4b108d0ef354698d70ad3ac2b5131e21423c475a0e18e8786b8f91a63bc8890f20e3c474a2a1d6588364ef1a635c318cd1d25e831a0a2bc719da1aa4143b4bd2222bc7c8e33ec234578fd04097a8e8d1222424768768d116a424c91c67b87787d90347c748dd1033b45d8c520234c8a88f9ee35c47c378490ae3b49290d41c2bc7b8cb22a3ac6e8d323e938b90dd3c46384da3220e718f51f27090e0d13ac3ad0521e43437c3f4eb2423143acc91821d66897a2221d6649ee084a36888eb0df474629013943247785e9d66c8f5105374324f11d20f74147e9011ea37c628dd23a31c7493220e3ac7b9621928183a4c938c15cfb08fa223d48090922a2223bd1906f8eb41c8090318e3bc8aa0a2026e88d86b2062fcfd10538c3ac448df1ca38d1d0ef3a4414f106f3ecd509d0ca3c46f86c96a2ec204c10f13347a8c519210f3acb91051e24747a9961de32c6f8d71ea31475a1a3a42842bcc90df2fc788e93542a4468c51966e8379f621e21ce311131ced08e91b3ec6f8379de38c4750720a374468d51d640ce106ba1e49c7784397e3a462843a4a2bc7a8dd1da3ec898df3e493)))))))))))
(br 83
(br 119
(br 113
(k 7 20 0x7307324237863a464143c49190524e3389195e2463ac648fe19a46c9087b20a2d827d0708e1e6919be0791bc1a45b10e2bd0309f1d616cf707b8b61265786724e6d8829190e627cbb0790b546c6f90724e414858dd28c9520646c4685d0f2414869270d50961fceb1263dc518fd0af11a5d89f09321d0f07913a43c608af10e0f6519ce19e21c408930c939c728f722c45c264bb23628c4f8eb11621cd3)
(br 131
(k 8 19 0xf66d90e818f527c7983c4cd30c789112448b91b2dc45c579ce0e67c8a306733c4504537c91106194648511f243c27c4e8c613e7390309d15c1943e90e1589291723a4042552108949c918ed0b928c2328093a1e27b9c2056698358249d643c5d8d31b61ec3044896e46c384cd1862bd150eb2360de428bd1ce2841a4438992bc0ad2107310619cbb0c93dc3f92342c26448c8d06333c8086f1ee0de8587590b30c3fc7f1be112214468df1ecc7050a121ec748b91f234c899160ce0e93c4850da3fc738af08522c93)
(br 117
(k 8 20 0x653541950b1fe1327c87f1ca1047b8354b72340d23c84d13a3647b90b22a3ecbd2020de0de5b9120d5224930b711245c808ff3841cc4489323a1ac3f90110e20c339862022746190f2163e40fc8d1aa364355170d921d190751021bc4192711a20a0fcc302b0f25e86f92621cf511734c3149091f1ee4644486f0f738422644a2a4040cc238448de20d0b0b90b52249336c1a68b8d51f612a8f885a060ce938939be17a44c8ba1e0ea7e88707510e1bd1b20a3fc9f)
(br 141
(k 8 21 0x871aa7a831cf51a43d5250651d42dc8108b10b142439f210b324444b71e2448354871122988b8a110e2047b0b710e48c848fb3fc2dc4487b10e3780ad0b1fe48c6f8b71aa4c87488713a28478866a3e44c7a84ea2228c8597a0e23c45084392213288844a3e23e938a336c224698dd16a1027d91345414c7a85090b1e24491f24c2242445e8409127a83d90e0f68b8991f27b8328488789f6448d322a48ccf0d9089284858f70723b4698349220fa438489020e5224930b91f60853b48916e3a8448c1102214488d34542443548928c1e644891126678439031b228449a460ea1ec5e93a8c8378f10f220c33cd307949c1bcfb1ea24e1e4c90ff24c0763c8931f63fd2311343c9f)
(br 140
(k 8 23 0x12240cf32e4578f710a182398d3081172518408b942c2842145196e34c6089343c28c1ecb71f642c9d051a063dc28c9d1f224c69a4613a1ec798dd1f23052509d24643c2344289113e34cb91266f84a8911ca234578853a40f215cb91a6424498f715e195170db24628c28d0b10e34c404cf0873a4385250bd43c2f440a2e7884e8650ea2547a85da2e1e23e85ca0a12a244dd09d39445c8d0c917a3cc6ca1e24d110a307d21e7988d08d12a7483d8a319e8889309337c3cc8531c1cc8588594616c42c51a1e1466f89f0878ce274519f613a918db0851be699aa1e628c3ccaf09d3ec6f8f721210227c4a88715e818739260f1244518d515e255170c11223c46aa1e1a627448a4609d40c7b8db1f242c829232350d0f318e24a3d86d90b28c88860a061f64e89f1f22dcff)
(br 73
(k 5 10 0x20a638af1e215e9186d9ee0b67d90b0a124e1ee328f522c1544147d8822bc738871ea818284b91e24350f)
(k 9 25 0x12705b0c71ec1ecf71ea146578518fe0f628d2748c49d111ca07b3048892718a12c3587ea468782d87b1466f87a83f8b62bc7b82b0248ca3580bd0d1ea2bc7b9011ec1ed1505b8f68fa060b61ac3350323e2063d93e05b0d681844a1a1ec2251f24e45c87a4a22e0f6234e713e3e4638f72ec48c8184f88d2ec3f9fe0d611a5d8939121463d81bd1f1124087f08d24e14c4487b31c28c3da2e1767f8358670fe1ec8793e0f219c578f91461ed233cc7b0b622403c1ec8948c379210f30bc3283783d8a3242799ea0f61226490f1f25b83d88d45c4742dc651126787487c882424448f530c1ec870818d61ece705b2d422e2d8a116a1bc73a22176176409232424f85d9fe8982d9130863d448c731466a83cc398398f63c4918b72241cc418ca0f6738a30951bc2544e9fe13a9086a8fe45c3dc9190e1aa37d2708933c2245a8910ed206868e51023547f93e7d83c84f8890ac40c531aa10a7d8448d519c3eca308111a224c71be0f216c8aa466987285d92327443c4e8e60e6848910768e68b848c6a8a31952108513221c619231f228c668399aa5788789127c274519fe09d224618ce0c13c47f84498e45c6a8a31fc13a2147b0ae09a3987f0de21c4049f0ce8187f8f121a33c668c7073354334892262bd1542c1e43ccaf0f528c2ec670670a64545c8a334c2bc368f60f21228a8fe11a20a4f9250ca1ecdf06ba22404f70828a115e8f851a4642428d0b0a349c7e8dd24a4e88b85791f1243ed251f21f42645b8f916a9186c9be1120bd273c428c788cd2162647e89f0a149cff06e93a246578d30af3244f87c9326a9b60b63d4274e70a616e9287399e3542043d92507b1ee3e4919f6354650928fb194918b70d53ccc906505b1ee7aa1a1922dc29a1e0938ca9187b9f62ec69a2e1fe21a328f70c73d50b0651ce24639c878f63e41791544c8b)))))))
(br 115
(br 123
(k 8 21 0x9e4e8a517c17c8193e21c398849be1d62951f04094a918be27c5e8fb2461022a444a3e3742449d1be7a88689108d3c48e89d43c21c1cc439ea3182a87890245c5290f1f43c4b10489091468687311d1be294d944c109274810f33c4448e90df28c589c221a102888a307b3cc434df0fa2ec434650c63746d8859233c4af10b07b2743ad0d1253d42bd1709d1524187a88947c32c8f8f143c3e49f162828328e124c2c45e88f96a36c519091522bc5d88318a152304628a348c1ec6594a1021ac9d09d27cff11f0c943445cf108d3fc3645794a0f647448883274c30548be2bc4f9231fe44449854a2e43c5889d081112214499821fe3048890515e8184f8930e65b81cc9d28ce3)
(br 87
(k 7 24 0x711d21d6838d30c614c7188ba061746e8818e91ec40c9d1fe22e3ec8394607145c548851fe41c699fa0f145cc10a51523fc6990737c34c839aa1023647e8dd10637c828e33cc7520245c688b518a454398dd1fe35c448e317a40c36d0d13a41c7d8839863652306988d1fe518469be3cc838d50df29411c3e8894442344891117d130798aa20e35905121444518951fa8785192110e36c878e317a44c528448a94150b)
(br 81
(k 7 19 0x2aa262e41bcfb1a636c7188c92124a474889133fc44c6b1133cc6c8244cf13a3cc608d945c364eb0d522a1e4868db0fb2747fa3e11147cf111d08a4547f8db0c93ec5e88c8873847591341c4445e82f24a18c608db1c60fc7f86f1f647c8b89d42c47c354df1da374195072061b63649d11f35c788ff48c22c1589d1c6484698bd23e0d6484488e32168a91343c37c2a4ff1f233c818eb1e61c68590d2223c487870a4a21243d1710d44d05)
(br 111
(k 7 20 0x698d64144587f93e0ba3b87909113e3ecb90fb3a43a4a909111627cb10e90d622d0707b13a1dcdb0e913e1ac5888b48c1e43d8911168982a4728f6404458eb0fa1dcf903b9d24148990700f2344a8d51b627d0907713e3646089d1f62446305d8f23ec9084f84b3ac548d312336c7486ca263cc830d51e240c8e8789d62947f8459c212a294828cb1ca43c76a124981d84f9d63545883d8fa1b24191320a18c73)
(br 135
(k 7 18 0x43842a422c4418b723e17238c4f89113a6090e244508a90f22c46589d3f43049505d41421422cc105d1cc7e8b90b938c4ea0e0ba30414cf124c14cff05d0d72c4438909b20d22c46b1fe4244e8953541245aa2610a1862e45891a1d442d1f12a2243044a9221269189d09510a274458b13652502f93a1e4728f305508218434916196618f61e24843c4791521724887b1161e222c7310b16230ce30eb11a30c8593a07522c589193fd11)
(k 9 23 0x27416c0f22794a32c6a93a142429052063a5211210dc0f2908850ea3697613a176848550c23e432c7908924640c5b1d20f24296a0791ca41c829764244843a8e51864045b9051ae4e9520be40c16ccf24410c47c3749f222244bb1112742ec5b3641e51309d19e3d4848d50bb27c918b109d13c8f85b3f412a6a9030f61764e85d84f3c42ec3ea2a2062746b08132c27d0b11f13e7e85da1220a27c5b226244589821034842ec792221764e85d9527f8858859763ec899070794542ece51151ac1c5050b73e4868789b21e29284ea220f23947fa0610a7e8678ff1763f5091cc304434870f23fc4a8e311718a2a447d0b24613a7d846a0e40c2ec659031527f84484f4440fc2796e9085d92322e454628d919e40ce907116e3cc658f922e47c549070dd44486a0a1fe898278ff23e589160cf0de27c5307905c1b6428fd0fa1582f84288120a6791909e3044f89d42c2946aa3e1062945886f10e8381f885a0e494818d623e20a47c4ea161c28386311f1ac47c7d2dc0b717c7c9191b6428d724a13c708c123e1b64e90713e9182f91f13e224548f909f13a2948aa464244247908711a27c6f32c4944848a9aa8984e83789d42c8b91f226889a61fa0be42838a16216484b70cb46445cf306f44c1520cc6f09e8383788393a8883785f494414908871623e42785f40c42c8b8cb22621645c7c9134447990727c1dc3549f106364459f60f2494608fd09d1526a9111a610e298898731526583c4f33e441cb910736c58a3e24a254438b113e19630d1109d20c274db3fceb))))))
(br 123
(br 79
(k 8 26 0x1da464850ca0fc2683c9092d4898f524649c6485b03e9e64982d51b18642438cf31e223676887a165e8304830b61e45aa3e1921445a8650df16c898d721e8886191124e3e4668e31b61e636c918f9474848f5364102648e310647c619130ca8b84e8409923c4719c216a1064e873083204328d71c63e4eb0d913a3e46f8409763ac608b541421235cf31861ae85862a0a3847a9171c6818919271b244c8185b21e20a7589922e38c859a61fa0e2618b71a62ec45ce90b737c8d8498892f437d053ec16a3d85d16e3f44c89d07937c759fe2062ec7d85b17a47c7583ba161d67e8db1ea24cdd)
(br 73
(k 7 17 0x2bc3451f0790ed2d46ea1e1963748d0dd21a648fa3746880fa2e17c708af46446c249f623e2bc6543c8f8f324e424748d122a2bc6b9e210f394788eb1d22bc688e141c42cf910f23235c819c61e231c2f8e320647d230550d646c688e31861948891912340c4683e8893c4ff10f21a31c8f8459fe3c42bd071f28285a87b11a3e4918650f93c4709051c63ecdf)
(br 127
(k 8 20 0x14a4c8811769183e88121243858a0a16c3283c8652242045187910e8c82d8bd22e10e8187723416c9193a1121948188d30c16c6588b0ca42c57a261d6374464650b62462949905b2351f09d0b72a479899162418618ed08d11c2d8a51628687988f91a236448ed0f33844e96a1e6146448df2363845488f9061064c8529626d85b8cb1322ec8988d0b11dc264f908b46c2dc58906294234f30bd2d4264af43c14a5a85b1ae0f2878529e240c63852a1611a194c31050d64c887a3636d11)
(br 91
(k 8 21 0x8d87d1a60f8cd01e1fd1f11f20447cf121213c18a434d910a3d44347d21613221d1b10d18c46c7888d4450f03c8fe1e287a4607948c22446a1e5e88f88340c1023c487132244818be21e1027888d206226918548c134c808dd2743c43ac488be46c2350f2061862751f0c6206868b607e23e4e8788811fc8486e8f117c749c22321fc329030e51a68f82251f3c4848e92167d84e885222324818fb09d10e2f84e9a6234e30b113a3c4468409f23cc2651b07d38cdf)
(k 9 22 0x17a274638752362044c87f06b97a5785784e8af0be5e8c615e7c85ea1e20e264898e92323ecc90df07b1fca510f10e2647d8df2c437c4e8af40c2945e85295e324588fb1ba27409c4391b13a3050f0bd0bd294eb04b2650b0e114a21c31c890e1264204448c634c4e8cd47c3ec3f20a305191d21f423a4e9ea106928428a517c2161fce507f3ac748832342bd0708121c2bc2f4870871fd1b09918e2143ec689122344e8a506511a454eb47c3c443a020ca3248591b10613220d1f0f1222469ae1322244382720e2bc4688d90724e329c617a2348f85b1c62947d85f0eb0da3ea1a1822744c83c90e48c4888299623435911216879860be37c09cd914610a3ac7f20e1dc2244e88d2f41fd1b0b5112234418fb13a8f84689d1ac1946183f0fa46c528f521249ccb0f1091194af11f0fe194758224f146c1946b10135c418ed21c16c488f508e3ec929011ae34d110a512221c719090df20c698fb16228c85889434db0a50c723489852a1e0f2424469322245185291621c6d88488d132718818af49c43c4947d15e8d84c88520620e57a4607e0e32150f2060fa424af4342647887914a1e264a3e132234df08e94a2442047191a264dd081122264449c20822248d91920e31c689067987083f0e12bc3f91b05b2f42344ca1e11a31c7191d10e6483f8af216244db05f0f243c3991b0ca1322347489124e404f10cb11a40d0501b1066482d90f38cc308d8be1923f90f08a40c57a460b630c4189d07714633419a468f84388121e42c64863186244fb08d13221c2350b34c47c21d0f0e61ec809132c517)))))
(br 131
(br 73
(k 7 18 0x1c25486a98e3b4254789be1be8785b0de20c5c90f3c46590b3ac19c548911c28c86d1162a485a262c4438589e22347f9ca1d637c619231fe2a4fb08b38c3048c8b123e3ac788873443ec6f8670b73c4458789d6748368769161ca54a0a1c23ac1ad27172424608d11f225427c379d24740fc82a261528d84fa161d24396a16a3441250d246404af1270b546c7f9170913acdb)
(br 125
(k 8 21 0x1fc6986f0458fe438ff1d21fe7183f9b618e8489d0c90ff1a4bb08b1626f88487f0ff42c8889522a52821cbb20a244f308b0fe0fe418a51220fe4389d12340d271091623a490870a2e2dc528831be7583389d30c2444395e12221c0fd1d1e630c1ecaf16a294474df08b0ce30c5292a678224cd0b121c518f313a2ec21c950e54843949109522a2e45894a0552245089d18c6f85b9d687821467212236728df10512a174938e510e5a8af0952745b97a1ca19c2f44a97604f3942a9091d65a82493a19630d031f24149f)
(br 112
(k 7 15 0x2d8653fc31c6f1064188b10e25437a3e23e648459111ea38c0f52733c22c518910cf2a45e87f2840de8f88309912a31c5c8e333d0307b099284829be1b623e1bd1927410e458cb0fe1bc718eb1b623a2448193a2326f9a619a0fe244848e33c4508c913a4f89392313a22c27ca10f12441ec509525a8142338fe1844e8889a60fe3e48296a2c4a5)
(br 99
(k 7 17 0x63354769112348d8fd23e658bb1162844889d20246d171172c4244459110f12c4cf02a91a7f84351b0762465d8f31d64c8378eb1421ac4689d30c1462746f0fe48c4888b42c28c908cd0a33a45a8468d63d8618c912227458a0a0d53cc788eb1c642c618f906f11933ccd08b1228286f9092c4a5)
(br 138
(k 8 21 0x22620c5488d22e0e24c9ca3547690522e2a4a10ed2447e92710f12a4143544f96a1aa41a0216a05b284488a94650906910619e828bb1fa1aa5a8df3a41bc4c9a2132244829b620a4643788d105264748914844143a44c9053ac5c8ff12a1d2848938ff0fa3ac61a42116579e216e40c42ccf1b66983390f1763948189114216a808df1fa0d2484899720de4c89f1b6528788729422a4488832c42444c8891a632c3f89f1c619e34c5791a36c20cc308911a1fca50db1a63cc7892a6485a889152264618939921bc0cc5191a066294a106711634c608c3152274f10f12c41c4af0f124511)
(k 9 24 0xa517a5a8528331fc3fc830a52326d84a8ff37c6090a464888f52362f46593e0fe27c3c4ff1be20c2944f9b62645b08313a618429110b67181be7887b1b630c2b11111437cf513e32835822a362a44e9130452d4849211463781fc2ec771fa3d4274cb116158df1464684644514a4247e8b11be50816c528bd1062c44f85638c3344e87f16a37c4c89f1fa22c454142ec1ea158451fc4887323628c549920830ac5a88d1422dc828159b63241f48e8330de658159e637c45a3e0df42424450a364844288d87c916464889212125a8a91e606f14c618851222a47188349c16c7886f20238c848830565199e11a2948b8469d61d67f8df09111a1423244520a678418789221bcf30d511a4a84693a02b2944e9860662949917a5783ac6185b1061947285646c6787317238c13e658e318633c450af0de3a4718a54341c622899274234509be8182143d8951523f44882bc611fa3e48286323421c358670f62ec8d9011fa5285637c1e63d8e31922d4868cf10d1c68c86f0648f63ac4c9012544044a8e32946f88a1d63c4658c92c43c42a89d21208a808f9182324618229964848d8e327d0f049ccf14645c850451c6508f50ed0ce3046f909116658bd0a33cc1146fa060ce6d91f15e91811b3d48196e11a8591723219e588db07e2324e8df15e19e2444489d1c637c6d94a1ea8f85648cd3))))))
(br 111
(br 79
(k 7 17 0x8788d1425b9621f86b44c67a062ec8996a0d5284f90bb38c2847ca4e36c464879d617238c658c118a19e8189d37435423448972434719e60e31ae798b13c41aa1cd0f24e2947189d1b644d2303387d1e4255271d613a6a8731c60f2589211d244cfb05d942264808d116236c1e4589d6484ff0ff119254918a1132246418931a643d1b0591420e6348109e2182758499223e505)
(br 73
(k 8 19 0x831420ce4a8ed0911063b4e91251426b9011ea0951d23350305b14a8d8e33742547f8e93c42f4868f507a8c28d8c520238c76a1e19a0ee3d51b32c2d40fd111c27583a4b51e26d83289519a8f8718cd1b2254318651ea46cfb07f9b62546686103718e67862a2212a7da321961ae919011b624620cf31c63ac8f9a222a1ea4246c9011ae38465a3218e879270373ec2d4af0810ff1ad2311b44440c759da8983d8848911f246822c8d1a4758f11f639505)
(br 121
(k 7 20 0x1e499142122204a34442b85f1ae4243548b0f6468234a3374344a50911467d84685086b44c418dd0a33ec3750d2dc294408f11aa1ec7f10911610a204a105d2944ca42091234418c61461e4f909938c1423e48d08d2444189906891a9387ca1a8286a88d0f943c3e50314a47c7d92a12a2d4418a108119e48a360832644248d1461f64889509519c3547f0e515e3d85088346cdb)
(k 9 28 0x4888d1622947d87a91f1d640c235051053c42851b0773ec6884c8bd212484938848968e8468a13a44146b90f48c1e458892878a32328a11d23447a9c223a384828b14042468e9060ed2443749d1063186e8ed12146c938fb1a248c829c623a0ca7090522212231a1a5b85b8851323c48485b8994741f4fd11a0c68683199a2463848310512c18ced15e2d4f904589511a17a5188d9061f2388cd0c65b88989519a7d85b962264d511323e16c1dd1d0b122680845a460951028f8ce102718a30e349c1ca3b90116228d03069a261a644c57a3e3a43c5271ac15c8e8d124639846a0a0e61167d9f210248c5889946c44c688531ea38c8c83a92a2447690523648d0f0952462742751b21e3ec6308b0d649c3548120a3e48333c1aa508851062344a8e91151c220c7d8e54143ecf911329411a918bb1ca76852a1e11a2151d07d0ce2a44a9271825891b2021fa44c7a8459f61fa3ec868e147420d032361e276870a020f2878f90fb1d236450a0a5b84343396e16e4347d1c240c808af152888878469063a443cfb20247447c95236678f60f21623f9623c45090f242414748d71ea4591510f1168987296a2224750d03c916384828a128c8c85d8eb20c22c89a3621a2123c98a0fa2044648321a4e84ea0221e0f23d88b0b6424950bb11a32c8d8c60f65784a90f0af2844689d21a4147594a1021e4319051064c82041e87f22c4a8631067d9fe14620c4c91f10a1fe3e87f94a2263d8670a310a5889109d23e3fc41a4e22620c3e49948c0f64289d3ec20c4349915e4945091f0f68d83591b0ce202758d31f64a83c4fb2324145a8bd24e0ce8f841a3644c8a8ff1fcdb))))
(br 127
(br 81
(k 7 22 0x4448d9172163b4848891725881ea4a454395130d724a47c899ea0f21ea6e8a11063c50108d24a2c48988341443c1986f0a147c589131ae16d1907c8ae22c638509e649c78a460d543c6e8f92123b4758b14341d440cb11422644e90512a7084192322e49c7590d3a43748190b0ca3cc3c8d71424145885b38c16c4e88336c1ea3e8791962847689513a414fb)
(br 121
(k 7 17 0x11110c184424898f2484c710f2363f4848f11d63947f1c607949c44c610610f2818918fe38cc14241e8430aa46c938879822423690d08d3f41e4db0848f27582347f45427c469ca5d81546a94243c918fb23e45c71874a4e0fe828932bc1b46387f1e241848c2a9d24248790d0894147a8289f644c1ec6a9c20c143c868c71ae3ed110b720c8b)
(k 9 25 0x499822c47d92106aa4e43c1fcaf32c24c438a1394285030734146d86a8792541e49f1271e243c31c7b0790dd1e20f2448431b69383c4791124e9960f932d0349432c6a8e142409d21e8c8f921224ccb1ca7583c8a920a48c31c879823ac4e88295e1828185789d1b66583c94a4c83989d0878f216a938484f114236c80889274224af32c5485487f15e3d827c9d2641ec468931326388685724e43cc14443044848199633c32c879623b40d52307b1960551eccd35435d13106109222658e33ec2250522c1ec3783f0eb24e6589908b2941bd0306f27c1ec5283f0f114a659760531e41ec731162a489a4607a1123487f10224c4f8951423b4fb0938990ac833a435c2ec6b91d1ec759090409d21e48e89332c206458871b62a4b105b39416d1107b10e21a4684599644d0f0af1e24746d8eb07f2344994a1ca1e49f07b15232c848e914a1f83c8a920c32c9d0f106b43c2d8db1d248c528af264fd12707f1e41e4a91da4241e4608b60dd1e460a1e10c3c44489913e0f24690920a7588984083341490827ce11c633c7921a11a6693a0fa2744f89911a2a4418a114a216789ca1623347485b0ca20c7883c4749d6658d708340c8982c87b4142a52322c2a44444989f3acfb2dc828b63c4238789051bc22c4148912a878758f120c5a86b99e1033049914203d106928993a410e196458ed4944ca461325783c86590e126318953ec8a84c8a11521ac8a9ca0954949d089142274858d722233c1ac571624544aa3210224a1124386f2f4728c70be3e4bb03a87a444829210d520c5d8d10789066ba3e0a116a2b8e50d70f45d93e162474418af24613a618cb0d53a44a87d97616a2ec9f19e9387485d9da3ec6a8a10c319e31c658931ae8784596a112264e544c274938eb06f03e16c4e8370861e88f8fe176578b136d1b)))
(br 135
(br 79
(k 8 21 0x429a2249b23942e4c122e7987311316e30c46923354354c50d534c3ac6a90b2743ad010eb1053cd0d0b91aa274fd0ed1fa3548c99e0eb3c48b8468922746983ac85354859961e63e4858f11da1e67597609942c48cfd1aa2c4e307990b2e430cb70e64048987999e434202429d61e26587897634c1046193a38d030eb12a3b48b90b1863248e8759c62444e82f97632c2242f9a622e9185091912a3b4cf46c19c1fc3a87932c3d8b70913cc404bb0f30f63248a8eb1aa5a9f60dd1e44e8f521246c6a83c9c630417c45c6a98621c808b120a6c86c90534c07c304b91a6274438d508512a6c86a9f21aa5a8e33ad11)
(br 73
(k 7 17 0x3e48d8cb24a40c91878a2e07b35cf50f11ca174578872267999a4947987923632c438951621ea3e5133643cc3d8851fa7d88b8850693cc8e9d60850fa224f108b1523acb90dd1ae63a2208e2c48c88d1fa718438b123632c638e315e2550b09908218e588fd1253c480848a223ad0505b96242c829130853aced)
(br 88
(k 7 15 0x1a67da1640c7d9093f4d322648c8190d3b41ccd70731aa374818cf39445c7a98e678c32161327e88711245c33cfb0c31ae8a9e222a3c4a511708530c8990323e7585088b1322f4318cf2326c88b8eb24614640d0538c10e2946c9e22e4f90cf22e22247cc30f918d1b)
(br 113
(k 6 13 0x1210d51ec33485085304304354fb21c116609111e421c990851321e4cf04699a2943c9fa1211824388b3cd1110a3cc5a82da3640c608af14a4042a50d25440c46881932444424fd4143ac1bd0b10e3cc21cbb1fa3eca3)
(br 121
(k 8 18 0x1e4938508fe10e4286a9160920eca31aa7a8690fa294759764148185288320a3144a8893c414a6e8d11ea4887a9191221745188920a23428c439051128583ca3e5c83e451a262541866892222682a1a21a10a2644a9aa5788d88d97622c8186e9053c440ccf09524432484a1a1162ec2345f2e4124a30489e21e5114940f28c9130a34342249122245c374869e21124a860853315150ed10e4844484888722e8c8509461e24a88c8f1444fb09905322c4690908b17c3d47d08b21c5785c92246d2312722a44c348cb17645c789030fd1da6c86c92a1062545791b354234898d512a62844c469aa5186891348cc7)
(k 9 20 0x2999e7e9051aa4743347711a28c3f43ba064844a9190679031f66e85ca0244c8686792a304265193e40a66e881a1a44c9291921246cd717a679166a85ba362ec638c30d532c8b85185088b354fb08d0cf365030cd12a354c90dd1a6828688cf1f634c234a31223150b0cf2f422c468a907b284448669fa18e488228c728cd71211aa0cc6791d23224462a227a85b8cb10113a3d44490318a6788998e19e13a65986222414928b90d621c608d510531c21c8b42c24a5c86098e32c464689aa20a4ea4224a3f421cd5122474449f618a0fa8c92506f344448bd1ea3ed1b39430c30d170cb42c32ca30cb41442c0ee4293227414c791ea3ec5487d33c0561e4cf1f644842ccf20a45c42c8b10b13a488a340c1bcbb03250135c8591f0cb33c32c9948c2444488d0792646598e10e112678c10cb42c953c43d8a121245d1b10a2445188996e4548188b0679171428d9251f222cd70d517a21cbb0449ae49422c851462650b044a160568d89d22a284d30bd16e3541ec870c928c35513085284fb0859a21a28d8911f61dc3e8a12127e86a8871862f4899827680b25b8894940d25ba3228c4a892a0a2d45d81d50b1164542f8960771a4fb0a309630c3e4a51768088082fa4a1867a8fb232378234bd1328f84c86f08d2250d0531aa23242c9914623235c858f520a5b88ca364384c86f44ceb))))))
(br 143
(br 125
(k 8 24 0x10e3f9162844490b1da1a422c509a624c3545192a11246c2b865246898c30db1e630c0ec7f196938438b912a24c51a060de0dc45c7f19e408438931862e4eb1250b91167e83299628c730eb1aa12a518810fe41432c730cf46c46cf31032f5190770ca224a506924645c3750b11b1d4464810851ea37840895106318a52ec28c508679164148d8a51966387e8a31ca2165d8812741c43b4851263f43ccf50d21fc6989d087294074bb22636c5195e1020fe438950950fe4284a87f1623ac8b1260fa28d190a31764e8a54443643f8449192ec2c4eb0e61e246cb507f2749f)
(k 9 26 0x2bced0d31a627cfd16a32c6690512a314e118e28c3450144c11a4e9e20b72745889514a6e8549f211616e6b9ea13e728399861053947c8ed1ea30c9199e1a605676a361e224a10e78a0249c7285d9f21e213a2850509349c4191306f10e2545d849906264509f28d88b89386f46c6990144444c17d1b15e7a82f91528cdb0e524e2bc0aced0d3484444fd0af3e422e6984e99e2648d8bb19631cf104e8be378698f120236c830699e23747c88322c3c4939261a63c47c88328c3c47e87311628c63a468582351704291a678c314a1864e8c10fd06f32c87034ced32c9508301e2263393e13e33c99054a0a3848b8c308b196648cf1a609d32ced2dc2045c8b11ea056608ed13231d0b0cf09d12a2c45a89f41420c37a1619e4ca361ba1522344c90b35c5d8c505932c898771ea3b43d4c71ca216698c3053405251131321867e8b71ca33c8d92610e33c7291318e51a0613e17a858f91b21bc0de8588321c1bc9916217a1a64289511b21c3a8990992bc5489d36c27c6d9c223a2223383393e2ec3d4950fd2c41cc4689314d170f11fa3e48099616234c20cdb28c20c2d86f12123432c7924a29432c9f08346cc33ac2261fc4588503e0aa379b222a3c4909050fd19c9387f116224b505a9d61e42e48b10a7280f86f10144c4a95e1051bcc11030773ac5788b11210a7a92720c21c4488b11a07c17c6f06f27c17c9901f1025081546f22e1e46306f116868952ec454415030db2143f84f8793c5230899aa0f27a9111f23447290b28cf3))
(br 139
(k 9 24 0x7087d9c64347891b1d24147e87d9ea1468190b06b4241cc35c35d2346c7a8830793ec12a7d8e31524582d8474653ec6591b08d48c7191940c20c4992311a35402c8b0e62552710b28c234928b10ea2944c91b06314a4a9a66785a83e913236639e619e10a8d86791522c549130cf28c17c91a061f81f4f11a64147d91b1264848c9d62ec31c46c850cf0da5185a8cf1cc2544990317a05a678a51a242c6706d07aa36548d906728c5284c8e62d8424eb226226819011c23ec7a8f21f61f62947921619c849761e232c818e124236421d11232344d311b0f22544286721214a1dccf216668de07916cc10f3236464d71e249c5d8c740c708ed1113ac2346a8ed20235cfd0eb162235051192021747087330c0b28ca120e6174f50709e63646a8469ae36d230cd2063546b8eb0e6898788a342c2c4828c9202384768c71aa464788a32366981748711a29485880a1228c8c9c623a3ac718b508b3d4898771e242c8c9f63f828c88a3231c6d86e891494898488bb4140f63551924a44c8a9ae0ee40c8894a23a1426aa0207e1bd0b05f1da6584691910b2944c9a60929a62f9013f41c23b47a91d244cf0e11a61ae788f51963f4638c319e38c54a460fa2944886999e8682f50112230c5d9f64e8718398ce48c10b374829d64e8218811d62e47181f16a4841b43fa121cc2746740c2e4374708b5274328a11921e6868d530419c40c9d1ea48cbb0d70d71b28188185a8be718fd1da0be7987192620a75a3613a1628d82b09d16c3644e8bb19c679f61c6222848a521a1d617d1b07f3ec93865a0a1c68184c93a0fe214419b26993e20a1d642c81a321aa528fd0e90f619c5189344c918249130f22a4409054341d43a48ca3a28c829211767d84a85308d10a17d191262327d8dd3cc23467841a0635c758f31f6216489ea1463f47a8830f54741c4d71ba3ec354bb274af)
(br 147
(k 9 23 0x1d6454454858789d62f8d921240417c5b10630c1a42fa0a1d6698498f318620c69a060ce3cc3ad110671462ec7c8f340c364db22a42485821ceb1b642cd31bc17c17c379153cc19c458c11b671865a169183747490d1ea2c4858de1226d8379d62f41bc931a232c62a3606f3ac6d85b9a648c338bb0f60de6b8cb20630451a2610e3cc3ccf51aa3f446cdb0a542c42ce3075a4a42cf90e345484817cf51ba918718eb21680891891911235130cb162818fe1e245a162167e8f519628c708951b2192898859f211628c63a0a12228c7a8931c629489851a466d8298298ce3d422cd70912546c891946798244f115231c6c8e62163cc8304587911a299130792264089534c3cc918fd1f224c6386c901162378e5226384418929a638d0333c314508d10e11b235c728eb3d4788dd1c60de0793646296e36c67a4a1e238c3790b4341bc1e4b74049d0cb0d20bc5d8c705f48c6184f1b638c44c7a92a2461bc2793a3cc30d030e313a2c42dc811e644c528529f230c3b8fe7d837414443a0685881a3a1ae7c801e818511226b87d202828859760f62e48d8808571c23e4bb0fe798858f5206678588e11f2194378b51963cc4188d20a46ceb1013240ee5a903246898648cf1f2384828eb24644cd31131d648c6989d354254898d71763ac44c918fe34cdb0b70950fe658fd0b740c3d83f9d246c799f64f86786ba023cc6c91b103202748808f330c40c31ce1434236658d722a354689ba12a4046b9a608746c21cf306f24c918a338c0fe8d8d71e66d8748749b63cc3ccd704528c81a261721fc3486520a44c7a861a0624c6d8f33ecaf)
(k 9 23 0x31c798de18e3f87584a98e898f346c498f50b61e6378f117a334658be0a546c799c614a5787187596e4e83f4af19618e38c9d17a2ec31cf342c294378f9126234648951c23b43d96a13a22c3f89117630c628af22628c7a8234c73cd231b62261423646589d18a4441fd0b15e529a622642c8d8f32024f87989319642c8d8798618fe2748094a1865783497a1e638c9f17620c13e859a60b713e324418bb12652a468182423f94a414438af08298e3d83d9ea4643181ecc73cc9184893e2f46d8933ec3c42544f9193ec3ece11ca20a7681bd1b18e214f904751b3ece31ea12a8087d91b4241a6899fa0f23ec31d1b1062bcf303399a27c829090e10ce27d130b6236489251ca2c44184a9a6818658929f63cc8b0819a622c214c71b610322cf309f46d2308b02990a1ac8c9a646c828bd1ea32c578a92068587687aa163c434ce306d9da20c4fa4612220c8c8552468184fa0a09f244fb2743b47a89d09d1ea858819e23e442cf31b61123449190b46c3cce328ccf10920a2bc344439d6294458cf1fa12a2461fc3788c94a718af10513a4548488321a2121ec61915254db0eb2c51b0cf152888528eb15e7c83f8cf15e8086d8af24c444678c711628c498cb1d62bcf304287f22a718db11b48c7e8f327c424488489d62125d86718222c678668c10932444595e15e254c70832465484a9232322652109f2322bc7342c1345090b2023ac1fc2f9b2434378cf0a127c33c728eb13e2d85295e1d6498b10cf3e4888a309f12279a260a52163e47f03da0a42c6e97a2348889195e0de2bcc907b14a7081ecaf2641bc82867216404908808fe618378f5246374808e51fa3848985b123274718831f2678378cf1d6588718a51623e4729131e213a679111d63cc3cc67a1230c294e127c10c338e314a22c294af18e44c9340cd7)))))))))))
(br 79
(br 125
(br 113
(k 8 26 0x1210e63883507114c7a8cf1da2bc3a5032160c9176838fe34c1fc3f03f89241d1111115e33c838ed20a0e28e8f50711628b838a468d829a1e0e224c3f88717e2ec688e51d20de808d319c124339070951172051b1111fc858d30bd3946e8b10e93fd25038a1644429888a361ea919051627e84e8929a63dc8791b1da48c46cf52224747f8f60b52bc588e51fa1b24e90f1fe474ad1190fd176878879193948e8384bb46c7387587f1ea3f44d91d20239450a060792944e88e96a285153542ec3b85d8ce10273833a3621c41c5e8ed2bc275173cc4948e88d91d4147592307921e4747721a1b23a462a0e1223647892a11a9083b96212a568529ee6f83c8e51924648591f0508772064647f1ea698f109119c8383f9ee1623fc3c9d61228d92320245cb70e10a53648e91f0b545c828db2163cc7f87f9ce23e445091ea2bca3)
(br 134
(k 8 28 0x194ad2944918636c33ca1092888a11b23dc80a42122484ed23218c4386d8ed24224c4e8bb43c2850b0712362945f0a53e4234528f9454142908af39c284f511321e46c285213ac4846088c9224043b50f0bd454b705e9422ec1a50b20a1be2b4619f2938488609923f44384a8a54048a8568af26c5aa2e0bb0b44d8858fd2bc5291316a2746f92748c1fc46c9113a1f25d85da0e2bc4188c96a16a43870a2e0bb1e4e73cc48c5d8c11b21cc5a8eb24e6a8689211e218a234569821193046d0c14243c83546591117c8797619e2f44996a8e84449115e49c7a8eb2125183f8911823ac2946aa021824a90f1ce21e4e8f518a5883f9150ad2225785894617628c8589315e44521186274284b510910e284498af22e30d2708717a2bc5089343cff)
(br 127
(k 8 16 0x154838a113a1d66286d34c618bf4241fd2707f13a404759ca1a63cc17c9d10e4745f9e20f2274730698fe2747591d1ca90962274788e50be26c368bf0e642c49a1e1ca374224ad14a1267c885a1e284af0f30f31d43f8e707f0d21e4dd07115a2547987b4241fd1b07b0fe9081d51b15e39c75a3e5a83c8388f11fc6490f162518518398a334c224af3b48f8f51262d4d521639c1243882d15e44cdf1a21264743787f0e26582490e0fe224409d21171fc4086917e888a30938751c52309317cbb)
(br 106
(k 8 19 0x1d61fc898c11861d60fe34c338c5364788c140c33c3f83f94a3acfd0f51820f22947a8c53646f83399e87a222c4918db0791127a91314a14a8788aa2e226798ad2024e86c90f17a3a4648e51e21867e8eb0eb1868a96a09240c768e91d60cc7a87e8ea17c7c852a1e0b13ad152ec3c42088b8be22e2a86494a37c3049b0a52d422e4d9191923b4879132ec294870d90fe2d47ea468d82d4e10aa0b6154d90613d41ec7e8f20fa8a8708fe1c27483c87f16a6485d87a8ce184f91232941f44a84ea321547a8a547d271190ad4044e8fd1da1029283797a39c39cbb19e1369183f8953d420d151cc3642dceb10e1c2528c90e118c3d8f31ea48c2343a90f3f43cce51271a2738628d317639c8ba2636c8a9460e61e48b843c950ea6086089528c46c418932d421c8a8f11624044d89349d1d)
(br 141
(k 8 21 0x2ec911da3a8ed3141d48311a2d444d191de49c255252f4304474910fe28c618ed2dc1228e8f514a1ccc90ed18c3dc3a83a92a3bc6485f8be0fd47c909012dc2944aa4a1de2dca30910f2274518b50e68387b895126224488d32028e83b9760931768ea4e708838b724e588608d915e2ec5a8578ea9183dc618df1a26086fa46182298619d22fc34c7b11f15e1dc839962469383c9232dc5189384916e3dcad414314568829b22c417cc91a6438384828ad202248ed0950a526d250af43c3b4c307b1962f86989147458852a4667839444c5190f2ecc510f2dc6885b8fe15e1e4828b11468f8748e130c20c3b90f1da6c8ad105204394bf10e10e3bccf3cc05c3782f8872440e4a50a52bc38474a4e1962ec698892f46187087f1264545d9e61862bc5d90f24e3d47989396a2b4d90ef09102e7092333c4749381705a20c568f5324344eb0eb0ca58848c7326d17)
(k 9 30 0x34c24a608579d21845b87907b3644890215a3a4b50791221fc60a222061e4608911ce658579e60ea728729fa41c1025b84395a364608e919649c838b51e62b81c46590219c7990723e5d839909294578b71ca374908db076124818f52269291524e43c1cd230574742ece707f0927c8b5222464799be21e1e4919170733f437d2118649c4449095e01a409191823d47b8e51941fceb08f8cf4448b8758e749422a889862225283f8813cc0812ed112021c279a420a54248c88942c384698bd22e3cd270e10ea568859111ea3cc839620922223a88d14a4945f8e71626d84486d8f630c798eb05b444225012322225685f4141d23a9130e917c58a464e84e8a50d139c4891321e32c8f84e9623e41a24e95e1c22bcd3081444294888f91ce15a4091923e848b717e10217c5f8b721e648ed081474274f51d65187983ba3e37c0f223a48a1e5b85b9de23a518254468f33e48e881202285270df07d15e9385196e26c58a461d23cc448a316e2847e8ef42c2dc508469c20ce5e8774442f4708f30fa48c579da1be2dc60885a4e16e9188310212a7690f11d1da928e91467b88f90f10f3dc9190b1e62c47e99e1c20eb47c4d8b1444254f52123cc578c324e0bd444a10a142c49c50a461221e44a8bb3e50701987921220c7ea3e49c32d1d1463cc588e921cf1))))))
(br 113
(br 127
(k 8 20 0x8110a1dc8784b2161fc4d9a6056758f320e0da1e48f92315a30c4849291723e428569d641c7999a10f3ac8187ea321ce809211a64e85085089b0fe214d321e10a26456a160ee758f320e5a8698cd0531ec4c8b52463d44d9ee0fe1cc428870430e62c50f1de41cdb0fd0951bc4d90f18a34c284d10a13cc4c9231626f84a88d0fe18a428ef07f10a7e839c794442147e90e14248d072ec1447486a942404778d31b642c14c799c2578428992022c45c8e11e63a41e4878d31fc438af08739ca3)
(br 132
(k 8 24 0x1de41c8c9a62bc438bb1fa28d1f24a3443b51b05787f1d2494e130c284cf06e9422d4618cf1465288391b1464543792536c3e476925146648709ee43c1ec928928924540fd1912521e7488d92526451a0a20e1368f90321e3447688fa0a4943191515e738828a51463e4839e613a3dc18c4ca1e2940e26f92612a35c828a347c39d0309523e1e46890311a294b70db1226781d9428e83a4930e72dc24cf30e71dc3b45290a3d48f83d9422bc284388851ea274739fa2064c8a342c12a5b87ea1636c798cf1be12a7890f2c43143150f16234c508629921c24a83a86512a8285c9ce18a6884a9b216242c378d91ee384cd08512218a5897e10e18c7690316252843c7f16235cfd444096204768994840bc31a3a10a2651911d236878759460f628ca50bf20a28c878992c4344519921422644a8a512626c7988d2dc28c758c320e8f85188544517)
(br 122
(k 8 21 0x5d89b26c788878f6918db10f2042e4a111117a3248a9ee136222918791428f8e10f31be36c7c8bb13a4451d0af0812750505d9de36c408a14341ee4d8288a11925da2e1c2264308f10b5414888791fa454408919422bd1b11b1de43c46d171022dc7e9d61023c47e9171f23843851f09d4742e4af2222850b08e90518c3c83b97621c43c8b8db454474e51173e410c5088543422a50843a3a8f8709fa6c8918f31be46c4c9111762842848707d0ea7e8850933dc2ec4e90b0fa8ea020410f26b849a2e3dc5b8fd10e818709211e23346296223e4148091107946ca3)
(br 117
(k 8 24 0x10b23641430c6aa2e23e3c90f1ee1f21e4ad0f70611e4e904722e5081ccf921424c3787f23a42cd70309aa2843847906f35c6184721e334428a341c1f43787907f30c8292522e888358b71261fc3983e8de43cdf1250f24641e51f23616a8b8a120243c8299222e3e48187923e21434d110e942c8290f0dc474ed16206747c8b9152363bc838729423dc24d0509347446c42992162878888c91fc28448a3207e2f4428af3b46311906e394648bf2161863c8ee07341c8b8f70ce1dc1c44690a3a445c7f1251da5f9760359ae8d8f70ea11a8f8a11623841f51d0f710a3e47692112637c51a2e688618d51f217276850a0a334378930f71a62b48d8bf4443b4b13f445c6890120e15a2142e9863b487)
(br 112
(k 8 18 0x1052d517142444d306724445c9d0f239c7788a91b1de5d88b9e624213c7e8ad09915a398699e20f134c9d09312226c8588719d1f052a363bc738f32bc4544548089d16e3b51b19a19a7e8ef057a365d8d91e23f846cbf0bf0cc6891703e23e738fd1a624a5287f15e2b4f70cd0f72d43f8d90f727473a0e1e21cc8b9620fd1c43387b1da0fa8883d8ef0ce1dc8ea363a413a2788722219d0711b3dc14ca50490fa5686c89913a5b83f8730ce2744388ca3a3dd171628181cd1d22221c6b87b8d745c568ed1de2bca3)
(br 128
(k 6 14 0x284d34747e87f12216a1fc489363dc7786f8671ee1fcc305f21c5d8508bb1fa294518871de39c7695e1422bc1fc509ae3f46497243c2948e87d1a223a3a8ed1623f4cd)
(br 97
(k 7 14 0xdf46c7891510a0e64e86f9fa3343f49084f1e28783586b91b26c3bd0b09d36c7f0790791fd11043a1e4746f87721a2848b8ce0f20e65a8670df2145b89d41c244668a10ad1e63487e8cd1e66c8e92bc9123a26c878929b645c1e51b0c61fc245110913442fd211191361fc7e99a2bcf7)
(k 9 25 0xf10c543c468d32324546793666a3214c568888cd1bc4c8a514683866a1a15e28452866a1e8588386c9422950511f20e2ecf905299a2bc588508d1162264d50cd33c519fa08d2e4b706688d9428381f94a1a65b90540c11a66856a0e768142364b511a6697e1aa3cc46428446907334748a344424cf91e23b45686ca0a20641c568f126c86846c8d1363ccaf37c3446989917e1848f8ed07e8fa3b4cd21c274698a50d14545790b2222fc438a339c2e4668b71362423389d05f364334d310e28d170df3dc3c43c51511f3f46d8508851b62746691f0fd1a678a361a62546fa421fa4844988719a3c50309b2423446990b0853c43a4912bc40c34d1f242434398c91e646c8b92305e936579b21b24847890d1f22367e8872161d21e4d3079324818fe0fe092184af0af0d624c908f28885b83d84b22e42cd317c15e0d526c43a36828bf1da1b67e92124a126858378f924636c5fa2a43441450a067284d8d30933f4f711b1b63cca307f1222142f91713a3dc4c8a321a21d1935c4346c866a423c47c9110f642c8f9051ce4647b8b73bc0d14644d9b211a2546e9e21467c887a4233c1e4488cf15a8384099a1ee1ee5189520e19c334868d512a2422587b1e456a221071e41791b24218c3a8b115a5e86f92604b1e23b46a89b1f4908cd222374178ad10e46c3d89316281845c738a50ee41c2b0be4444389b1268587888d08d40c7b89b1268f87884ea424447c91f23236c464a31261a67b9ae0ce34c5d9051e2508878bb0e60e6908670da28c6d87889911a24cb508d33419c7b8a52443a46893a8a84d88193247c6d84d9b2122748d107928437c93079146294f906892626c50a421267683a89b0ee24cd73951d))))))))
(br 120
(br 112
(k 8 19 0x454909050f744c41c48a360fa9385c9fe2487689511a23e4847d1050fa9389390213a2546717c124768d50fa3d48c92122417c1c5110f60dd2d4f305f3545e8cb2128e82f91b30c1bd111fa768c321a41c30d1d0ed4844847d0e528c9383f8a324e1b50904749119c6a96a6687e87b10e49c738cf146354b108989208946d2116228c8e9be1ce1ee898ef1fa0ca2544e8f51aa1bd1f11f41c30c8f9070de37d210893fc30d27111204b708d12a244254488b91f43ccdf1627c88d857a2a1ea24d0716a34c5d84a99e19e2ec8111339c6c88d8813dc33446cc10f22d439cbb15e3dd1f0779ee47d1d08e92a23482a4e0fa1e43f8a31ba58a4a0fe2c437cd917634c47cb510943436c8910916a8184aa222bc8585a91135c20e6c90b30c2444488d3f4a1)
(br 130
(k 8 23 0x1dd0f20e24a24d131f507314698d11ca918628be4e88d1722d46190718a8d91512547444c4751b26c314408518ed2344e96e18a488689232364248a8d720e7b84888d18a34cf903e86f34c4d8a31228088706098a1ce6996216e508678f717a454494c51d20cb3a4d10e936c40cf505f1fe4e90720213a254489ca2843050d060a4a58a4e0f646c6d8819362346986998210d1ec4d8a149c1a63fa220f213a6c96e1a21fc7389323a424879961da424b11228f88787f1762bc1f49d16a11a51846922146274b114285892833c790c6919130811d61be48a4e06e39d011132ec3a451a1624c28c5a925474244658b747cef03c9723043686891a1923149108d2845a83e93a1da3544e8452c4fd)
(br 118
(k 7 20 0xbf0ca404811dc850ce10a244b70572342d4429fa10a234d70af1229285887111a8388e889354244bb08511a68841d1f1ee2c50b0650de3e846891162365233cc2241f4951863547985791a07e388c10da1864287996a0af3ac8e9b20be8d8c623a1228f8b121c2545892311246c468c116e3fc6f9a623e40c17d1b1a61be9190f09b1a68e99e12a41c6085da1e3cc5a90b1be4648d8ff18648c48873867212304858ff2c4bd)
(br 88
(k 6 13 0x10f26c3e9090df2123a4d31e61ae3f88706f90334ca11fe1ce19e9287d10e2843cd0921a9387c87fa4e21c4291f3f41a63783786349d1d1090de26d0b)
(br 142
(k 8 19 0x9d18c9511a21c3589b12721e454911921ba40849c5f21e4545e8c91f47c84681f48d39c3cc812ec184a110f0b72748c8e51764483188c872424938710952f44d8870fa35c699ee17610a1f4f720221cef0439de1ac32c518d11e65d89d47c2241449d09b2f4454911421de18c50a361422f4d30630a221cf508513a658bb07d09d2d4688a147cd908d12a34c438bd20212a5d87993a0d228c809191e63e83594216e3dc8942c1867783e91f0be8586a8a34644a83e91923443cdf1273e42348c9421ae4d83e8df34ccf)
(k 9 23 0xf30930de1ca41834c508ba1c4284c116e3a44da465e8314448bb3cc6791a4247e88709188d06f2543e8af1e64244d8872f4409251fa738469b624e1743492523e17a9185a94621c5088d1fa7f8378ff16a17a9185107f8d624e8d87f10268831a4a36c438928d133c48c7d1254240a29198664840c318cf49439ca10df4842ec7e8d31de28c37a362421fe508a336c12a928a143c1bc284c30a111a6f8a313622464a460c214292a3e17a48c334510cd33c798c949c13a918919122843f51f0a149cd106511a274284710c12147396a1423f436ccd0a13d4649231f430c8735410a11a518dd0f613a74846a3634c3a4bf1130cf1244696a5e88d85e85119e9082ba3e22a9183e8c312a9399210a7e81589308a1f461a0e1a242461869051234b702f99e4084694211a2848d91f112204438fd3cd0b0468951071f52723217642c2ec9508d244678d147c3443e90a24e408468810de7f81fc7d48432c759be1222143e9860a23fc678f3494254468838fa35c24d270953741e4c31be12a244418ff3dc1448148c1e48589319e508508dd19a2f437c8392a31428485364f91e6928c91fa41c39c274f337c8f8450df2263784e96a08a0c53cc5d0792346a8fa0fa0b7494f340c144d30b504b1f469a1616a3543e90e1e60ba324289191aa43cb51be12a438d346c11421e629be1b63e8d91aa1e65a8244b53a42d49b1a608d18cc948c216798f524641c3cd0f24221c3cd1b30c2348da121be424519192424949184e8951be7a87a879354cf03f96a17e378c32122142548724a34cc10910de2d46f90922a3d44247909130c30c5c8791a690847c9532419c30c870ae3dd1b0bf3a447c254eb20634cd906f1b24646f8d32dc194859820b737c4882f96a1ee3e89b1869197a19e46c608fd21624c2dc6b1be41c7f8859120ce5d92328511))))))
(br 106
(br 108
(k 9 28 0x20444a2e484f520a484808fd1f4384531b61d61f470a2222e918870c20d33ac6d8af10e5684486114a8e88b9420bf274e90d30fa2026d83ea061112dceb0eb464628ad1c20f21f4ef0db1d64da4a2060f277849c7d14221cf533c48c1f5250c220c4489d3943d48b8eb21445c45d03083a4a7583ea1a1ca7e8e20fa4944091706125421cad0518fa528408951bc429f20c20de9287110a45c438833cc3940db1fd0710e26c419e634c464eb12714a4048b8809027788083c9de5f8509192141c43c90513a7483ad0715a45d110791021c50d2d443c5a8428be1cc438fd15e7680b6708ed1f22225b8cf0de818af0888a1464929d610a8b88318a23645c4e97e16e0f28c8a118a938f507a9273acc905b9273acdb07d142225051191fa404404cb2223146d85ba36878818679369183788d89518a2dc92a0e43c8b9052463998607d0f243c8ca0e404568c51da1d64190d146484464ef0eb1e62b48b8ed2d43acbb1071c41ec8892116a3b5231626f87982850724a2fc438a5202315031922065d8d31de2bc2fc40d191de3cd270951214644d8d324e21ceb044a2e8688b91d3b45185091d1363b4e909d15e49c288872222c4519b616e26c929171423b5230a10f28f9ce0df30c9292322e39c3d5271622bc0b44d8b11e6204e10e12b41923e89b18633c6f8ad06148c58a3a3b499)
(br 126
(k 8 21 0x1246987919a224608fe264628ed0ed1011fc8d8862464047691b15c10a628751961844c8e10ae0fe2bc6b4841fe908db15e32c2d48aa3639c9307f126414449ca06749c769d60f22143f868a1e1ec9084388520a43c70a3610a7288ca460ed34ca518a2bc3e4708c140c3149909311a2144ca4e8f8828e50ae24c9d0eb2061ec448991c2274809051b65182487511f2245a83a9321841323aa4e11b3248508d8925290f08ba26808918853e41247c8eb0c221473a225d82ec89132184519031da274429620e2414698bb1e626c32d230791a28d8808e1224236918ed264cf)
(br 144
(k 8 23 0x8d9033bc809723b435cd11233042bcf90793d4334608d113a2bc5d9c21f20bb2fce1202182768d744c2ec4e83c8e922e2e4b521e7985f91b2463cca30ff23a464878650bb48ce505c96a0fa8c90f1466f8388bb23e0d6708ed1a22066085da1e136899ce246234738f332c144798a30b94748d88ca4639cdb10f09539c8f8791261ce8a8ed3ac48c768810c21d25a85a8f23ac6d8389011f44651f1be698798124e140c7a8ed1be16a5c88e9a224e8084689312a48c7690f2028c8f937423e7c8cf2063d47f8e70f909e8094217228c3d4792c41fc5d8931623b42351718a6486488119e3b48e9151be384388c51622746d8278d1162274838db18237c868c948c99)
(br 90
(k 8 21 0xea19c499031a6409271361264287491a1265c87114a1f41ace11a6265150810d63a46d8572463081e493434072808590a13a46887b1b624c648fe0e21d44c925394232409111d61d6689011d246c3d93a0fe1a2499110711827786093a2643348a9c21d6648499ce8f87382a9d63cc7288da023a48688fa0a26417c7f91719a43487a4e0f2264668818a32e51d119105324408dd077344808e9132928344f31923a4888991be919761013848e8a110a4448c88a9de10a8d8809a2232404f30688867299e1de182468ad192294304851d21d2388808ad264ed)
(k 9 19 0xdf1da3148c85b07f2ec1a24046f8709767291746c1be3bc7a83fa0224d1b07310a76834c91a365d8b130445c6189315a3842487099e47c1da33c5b46c6f8b133411b1cc5b16219a34c4187922e214628dd1fd030e12322c4465010924448b8dd0e12bc3ccc105b40c6f83c8bf232234cd27421419d0113a0fe578d31620791fc8e88d13a709190749a6308414e53242ec6f8d31ce185110bb0ef1fc8c8d31c2324738b1304c10e63cc3391f1922bc5d91704a1844c85090a7c820c5b3351505b05b1e41e4428fe0a11fc214bf15e48c738d3394214cd07f19a4e8589829383fd250ff46446c58a221ce8a8e91da22a1628d88c9be8088d915125304798af1be8287682f9823346fa1a24e37c669133e424a4e8b108d304768df1ce8183e8991da1ce688df394a30769251ba409170c90af2e4448448c2888518af1762143c9d21021e519111274444df0bf0af2144e9a21be3d46e8db23a46c738cf28410c3591b23e37c5e81587a8be44c6f9760f24485d8c61b63bc738c92262bd1511549c454c30f3274c111f0fe3b44e83f9a27281fc68a4637c28d2710a3949282fa362ec2364a8a110a6083394a2b43d48993a8080e866915154b143c3442ec9b1c22dc3f8689260de3348ca2a3bc39c378890d1454610f5114454428c145c2ec518f50bb33423437a2a3e83351515e61844cbb0f23e4518cd11224cdf0e50ad344408711827688f8668fe3d48e8ed18249cd30b70aa1be7089b1a6588748379c23447988ca3a1f4728b1274eb)))))
(br 127
(br 81
(k 7 19 0x164d7264758c911247c7b85109936c444bb1d23cc818ed24623e1ac45c4c9ee1c24e8698759c27688c92511136cbb1d20753747990d2262ec5b9be3888d87f0aa3845b90f2c41e421cb91123e4588698871c22f4c9484334698890832e41bceb0ef39c5b85a9762fd0102744a8e2234e11722244c83885f10a2251116e48c1552121e0b226444a022c50b)
(br 144
(k 8 21 0x1e4cb1861fc234c50d127457a1e2343a4a523247c234ed1de3e48399a1ce6b824cbd0f23cce50e70f24384e84690a8e850962176274579c21be3446684993a3bc284af48c1265091918a2347b9151de21c618e136c2ec7082d88546c46c428e649c335030e53dc2eceb0f242cbf05f10a3848a85d9ee48c1bc790e10f23f87095e30cc90810811cc2a91d1ca1e45783793a6984385312a1ec1ec3a91d2062542f8d71864346690f2e4408749da1722050107b3241e4408d120637c85057284b5)
(br 90
(k 8 20 0x849322343a4a50b920e32489a0a14a4144ca322165e8ed1543a81d98a3dc2585b0f720e4547b0398ea6d839a1624a2e43d8fe2164e9c222646c434711133444ea2e0ea0ea2b4e121a274eb0711053441ece108542c42ce92ec1a23889d17a3348ca3a0bd0e27491948c10a5d9421a23cc768509c23bc648e71ea40845cf723e102254c50630be4e82e47524a4346f9071fc1ec37c790fe5da221da22e214778992461cc7515a3942050d0408e62b8428311fc1ce4087f27501)
(k 9 23 0x848828f24645087e9ce1429387e9d60f24146d07f1cc2351b0f948c46c3ca1e1193f41e4509010794550f2160f247c2d8fe14247c730508b1186464dd21e8183f83ca4a3f4399d60f243c2126e8db2323f8a11d6938408790de46c5e85e9063b48388d0893248c8a12141e48a88518a3dc1e5190fd46d1103991f1ee3c91b48ccd0810e91321d6468db20e39d110b91623888585699a3ac7e9a214a4751911146c36c58a0a22e4148c91538420c3847a9ba39c8aa4e2261ba6f84648333482a021d246480a464e83247117a19a0e2848731be708324893b4374f90db26c1bc7e9321be918758cb1e640d0f07528412a248791be1ba41c77a1226c4ca2218a7395e0f22467b90921611743d1b08540c9381ac811423697e6892321617a344890ae1a24e8579da3146489b23a10a2747087345c2841ccd10ae2752704e95a8887a84289d4645791323e26c8e91746c3b462a0610b102448ed1ee27482a1a0aa1cc579f21c21c4164388db3244091f07b1e447c5687910e688fe0e21d64091123e7784489511337c21499142809a620e1963f8eb0ed2141242e87106d1ec429071da2c5250a5142334628468c519a5c8b13f428439ccb1a648c8987b1628782547913a2143accd444232314839233a47683c8bf384f303d86f424749b621e224508919d22c42c4f907e9ce43ceb0c51c26d87590f10a889be0aa1fc3c87e8f521414c2487b236214cd1231624e91d3442944283448545448d251be0de4e838a12809760fe274508e1192092578298508f6174428828ed23a689760e22846185c9b646cdf0649a20d235ca115a748508d148c2642541d4831367083a9251fc424bd2461a2439a61321e4448b91da2bc5e8db21232450893226878368af0831cc4e87f10a3b43b45b89b22687849ca5374344d309d265010af0e634c6683ca4e0f23f91d0a1214768993e4e5))))
(br 134
(br 88
(k 6 16 0x3a4878a534d092421da488a30c13cc1fcf513a03a314cd0ed1327c8909ce1da20a8b9093641f4eb05090a3349184441d1c23c92113a6885287a8fa2644e84e90a314fd)
(br 132
(k 8 21 0x254e12b4708da5289110a3b420c8108b8ad294550bf35c4e8324ed28c2841c4a51ea14a3b481224384790e114a7384e8ad14225452a4e1421424887912a226738489da14a2b47a8ed224bd0e11b6244448af14a40c518ed0a118226cad0e73444e82246516e3244a8bf1060fe50a2e8f8648df0a139c2544e9c23b4274ad0e72bc79932117176899151d60ca8f84195e05e508ed0a117e569f20db2844e8650e12546f8990f2092284628d11c5210ef1d23d4484ed14640c4c8df0c514a254439c217a46c519e622e17c509ce08218cf90c52b48d0b509d1c42745090a2b418c36871254244648951462b4a505a8e26289091a236284488f31941de879122651d)
(br 80
(k 7 14 0xdb19a32c3cc5a9ca1d268827a0a0f27c8838f338417672a1622a42c49cd11fa414808f93ac0fa6691319e8183e9170db3e45e8eb2066983e82f1c2394838448bb1e48b92720a7a83c85a8827380b4e11ea4848e8d107d41415cf911d2d4d9)
(br 135
(k 8 19 0x4524633c7991d0d919e8b836cb51e645c7d11d20a7588e9172941d28b8759b23146797a1b6468648db22e364e707f22e3acf90d912339c748f31ca4c85c8f310636c808a512349c1f26da261d2468474db3acd10eb0b52047c8a511a2f414cbb08746c3bc91a2e6985e8809921ce4083b9f208a778a50f34148190723e264cb1051323e41e4910c5234234419a244c344a5079122364931461de46c52921404df0550da2441fcb51b2394418a52260bb0d62fa421ca304930c9404ed081922364688db1d63cc7690715a2021b24398211a2644e873484c3)
(k 9 24 0x1112160e6709d21c26285a9fa066294e5105364115010653b4414888811da1c28f83194a698528b520a3b44c90621637d2106096a364908530fa26414c6c89938442ced0b5404bf08d1da2b42bc7d22a1da858d90472642364891f45c3b52110120c10d270af204c903c9a62d47588a8ce2fc3b8f710a1c25284849110a939a22491918648c8e864846cc947440d130c1194206708f5226698289193ac46444cc928c1cc328c920c34c6f8fd22a3bc34cf51d6468428a309d146909ce09910a8e8db1c220c264e70eb1fa468a52469388186c90348c1a208a3a0e64c8cb24e2b50505b0d32344186520a39c264468b91b220c7311928d1f2dc1462b43e9920e43c8768af3a42d48e9b21ca4549192111d3a46c93220a3b51909124236457a221b23a4eb09096a49c4684090616a3c97222a49c399ea0e51b24c8244e51d62e4ed38434c768f70f74742d52721624e56919304144428a523a0f42388315a234d10851221ee1ac678932d41ce7b8d32bc3042bc6b3ac1b45a91515e49c474851ce6c8218898d615c798a50e6264a345c40c8a8730c10d2294af30c5f07a89532445c678f32163f4b510606e2d4bf11708a3e85aa4219247527069a2e2d465a3e0a33a4298db16e394659271c2528648b523a29493a4611d144244a50d26f85a8a511314a5f8811a63843c9a20f22fc2291716a3f46486894a08a3ea3211714416d19172194364c90f209b232245112d434cdf05110a194448b90f28e8830790ca798699191e63bc3e92748cbd068a3a15e648651fa384245270c1102898889d61e6419866688a88f9232021fc9111f22e06e4890749c49c7a9071e630caf08d214324a30c917e234bb08514c2145288119e234d307f0e63648e8eb0852441fca30f71b233cd31863e8488a33b43cc48c8d0e6404618db10614a698ed14639c39ceb37c1465f8e71b240424505264f9)))))
(br 141
(br 118
(k 8 24 0x4191f24224284847c570e68c88f8b61328e85620a589131921b8fe6b8f314616a7a8519ee42c338268a52bc295010a323a839031010ca4d87309511a41c3988130c2d48c8812027588c82496a20c648f51254147985aa3a8983d87f1062247588d1e67e82b857a2e1cc338f71925d8b13840ad2308191706230c6d9d222e328629ca47c2bd01069882908eb0d925426440a321323148ca260ca16e698eb2264647107311a2044287b18621644d211066484288d12a314349ea16e254b117c2f4448c91021ae8b8e90c52c43ccdb23a1ee6f88e9b240cad08596e35c4288c9ee32c2348ca3e1c2648428a32b41bd2310f33c172468731064151711714a47caf08d474d1)
(br 119
(k 8 18 0x678b748c2f4f30f320c7a8af1b63ac20e648939e61e45a8831463d4e10db34c2945ea1e18a18a26442a3e2043cd211be1be5283f8f71be9187b95a1be4987b9760be67a2217cc910a2042e8a50c948c33c17c371322ec7591a0bd49cbf15a1c26f8708de1922bc930bb1ee4d83f88099e2ec4d8df34c24c4696e8b85a87f10a2443387317243c1bd210732ec4c91f1ea1ea1bd230b928c57a161923cc3c8a31761b29183196a34c172389131ea364bd07136c0be5d86c96a28c89a22196808cf06f3851d)
(br 117
(k 7 15 0x1922841e62b4669c28c821cfd1be8888f88d16a3248893610e26d170872c40dc379090c113c3647307f4544443788337c588a34143dc8089b23221c7a8fd2bc2324188d1423243050506110a6685a97e1125189d42cf32f4671361e63b8318792dc1dc5b9b644c8388720a0c93a5170a31ee2751d07337c58a1e16e1d442d1911d2f43851106f16a8288f8d710a578b110e1a22c51708926cd3)
(br 123
(k 8 21 0x48cc11e415c4099a43c6d8650851fa4190b15e21e6488c8c920a31840d1120226c3943f9c20922446710331449cd90430ce8c84a88514a3188e9032169096a0c317a8891d24a1028290b1b624c1b0750bf08348cf314a42c5b85f98623a44c31a1e1c25784190e10a6481a46c96a324bd18432426c489c23a4bb1052223849090f10a20a0e25a86312a8e91f0409862d8a61924144151f24a484888829b6192579032164c84885b21e132414bf19244c5285c8a524e2b4e10893d43cc49c390f6214833442d43285c8d91c2649050bf49416cd10d1085364830431362b52745c20c528db12548c90913083246136528ad2d406648cb511920d111052dcdf0431e647ca3)
(br 122
(k 7 20 0x918bd1232d42f8730b52648991f06f9e630c8f8d92163946590743c849ae36c579131be16e6c82d46f40449c6507f44451a0a0de20c5e8b53841e4b10f321e32c810379763f48990f2840e6418b717630c9190f32436c2bc830be43c898e521c4149187911a0b6408b122628443a060ca0ac2845f10e1ae398d91022063852734c184348990f22848788110e0ea728e1081324bf)
(k 9 23 0x202325170fd28444c519a62268888890936c24e808d720e14a3d86719628d0b05502f2324845c91f2d452a061ae40cad0508ea2944648337c2d46587515a8e86d852a2e4746f89d0912d48187e9a22b50506d9fa588c53842844da063446188096a20c628bf3848792114617a9183848492124643c5a9426d83f4e12464c85e836cd3384418285012950b0a10db364848508bd126275191861961765c90f42c6784ca4611937c4d89940419e8c8ca212264890248571d4d110928c56a0a20a36c17482a0e494669921b612634c3f8914148188297a1271fc4a89914630c2f893122494909c2315131051b2284908b91923448590909d43d1d394384469110df4745288e95a2f42f4528db43c42c6b8379a62d5170d326c1863f89d1b22222344899e1125d89910215a8588787724c2048714226d050df21e444b10df14a14a858cb1a6214588db0a52b442c4d8b11224250f13a808468829b643c234750419ae3145f8bb21e6486d8cf1c24848094a20a4e86d9192641866da462c4fd06f8d60e133c7f0cf42c2bcc307088d37c930b52ec4649941c1b28b8d3117216142294e11866b8bb1172bc838358808fe6f86f95a172384729262c5033a45f11a4144d8c309b3947e867a320be26c7e8a115a6882f88d0fe6d833a2615c334628159b6438414db49c1b68c96e1b633c68a3e1a219a2d8a345c10e668db226464938b71a2808938c51b65785b8c523249c3451f0a5284589b224e46444cb907f232808939361ec2224698a126419171626f8339270ee0d12945fa2e22e5786c9421425b8858a11fa2d457a3e2c4e109288d16c819171194245a89399e19e578578c6122858819090a53846891f1fa3f85190e2024d81bc419822d4c30830fe2c4df35cf3))))))
(br 92
(br 135
(k 9 22 0x7390116241432cf50dd3ac2bced4947c8339de0fe41c37cef1a24741249b1ec4950b10e3dc2f4425051091a28e8a12463b4418f93cc3946f87317620e4e88f9ee2bc484688dd23242458a4a4c88e88e9e64948183c8f71769189d07313a2450b1d61ce474cb1062c4e93ac338e71f23cc8c92105b0ce918791233a417cf70610f2494338cb4745082f8da1760ea1587937c1323787541c44c7b8e710e7698212739c1ba7691d242778f71e63ac6f91328c0968287c992404308a10de24c5885d90b16221ced0cf1e63e4a53f43cc1244c8bd3743d8cb1d628c264518eb3244486494a30c2bc3f8912422244e8a5186678244f30f66c82949d1921cc519a214a6f8b145c0d94148e8f21b44747c99a19a398769051fc19c4c8e91be3f44987f1a2224910f91da4748298209d1b2828f61be1bca30d911d484748fd2023e46483fa0a1b649ca316224d2309d1221fc51a2e0e6274274518de1de3d8911968596e1153bc6c83c915122748c31a216e10e39cdb17a6e8eb09d15e858758fa1463ac5aa321ea3ac8ca0219a16c2481720213c8a8471ce3242f8d949432c6d8912163ac51a3e29448c7387911a2647c8a541c19c3585f1151a4628cf23a8188f8a52841444088d0fa3dc4385f20e5d88b8910f63cc19d231b6284608bb37c1942f9172c511)
(br 129
(k 9 22 0x22a35d25444424e711131439c7b11942c39c4e8c30fa1a5170910cd2751d1251324743d90622a4383e91721644c4e91929414a7987c9d244c608fd20e20c234509191325ea4e0953e4528748f31a44c8930694442f4cf05f3848ea421f23a4768a5212658418e90d91ba349111fa18a3f43f9f20fd4449d0bd13a454a511d26c76a4614a2164e86c97a1824188598a1e6668cb1da5b87583d8e92d49291317a2dc8c8e728c39c274f3146264374ed0fa1da1ec3e8d93841fa5a87d1da528244d72f43cc299860228f26b87d18a1ec768832dc1743d99e1e6234cb41416c4191d1960be3e44d9252163f52316e06620ca11467a87385087914a6f90b2121424c87c9861c22949196a1ae41c7c8cb132928ed0a11f23ac76a2623a464918dd20c1429191d4143a41e4431061062943f9ba14a84a4e7282d8830f20064692519e2648385b87b1cc7c87ca1222e9090b0d926c51a3e1ba39c1e4d717632c1c48599e3344948318a424b1)
(br 117
(k 8 18 0x1250f715e27461a1620e908839c22164946585da0e26c7c9ce1c26f8909073bc44c7d0a11ba2d482a2a3dc4e90b0ce41d251de106748df10544c41c8a8e212542c839013043d4a349c3841c52721628c274f30df26c49c4e96e3bc3e857a0e216848444dd14225464915485170cb0711821d87394626c8387347c1ce154b70e949c709621ba0de20cc91ce3cc2250524e3e45084e88942c414b13f445c42c1d45aa2e48828c4ea2e328489be1ca7785a89d0fa3e44692144c11a89a2a2164d87c90120e3f4828a349c1c4608a347d19)
(k 9 20 0xb51ca19e1b641d1522e2426082643ea421b4e71091841b4678613f4484ef0e71f20994247e92141ce510924222e838f91133bc39c678ef3f51f03ca0e222738db1de6c97623223a6e8c31b644c44cc91172461b624c6ca3a44c7a96a2460f21845b12336c2943ca2a45c126798db2ed250618b61943c8b71e616a194db09935c1949b47c1d25d89b0e636c899ce20c136144bb122859ee1111327785da161ca89844c9939c1c4f70e509935c6c8cf1968381e4733f47495e15e1962bc6ba3e4142dc92a263244943a9ce23e2ec6d9133dc39c6b8c915e3dd171170de3f4298bb2262bc7ba0e0de1444191f16a2bc90a165186d9ee36c7a819cdb1550705f1fa7386d8b13a47785a8378692ec4e9011ae20cf30730692ec39caf1228583a4e50cf22a3246296a274578679fa918828992122467e9a21de0f6918db2324941c43da0e0d2799b20c93dc728910a1364c309195e2748b857a12364424898cf20e3bc6897642ccb0254f72743987b89d1fcb70f91ce32c7088590609112636cbb0ce7983a8469f291846a261e63e4a10e11e42647090720a618738318e603a3f90b2dc3dc799051de47c4e8e1464c106ca463cc39d092260ca48c899823f43dc90a1651a4e216474475011ea232838b10af3b420e5d8b7146648938913e416a7987944441c48c249e6464648b71821e442c833dc494908730fe246938a31627e86487b1e6304658c50b647c0dc229ba2345088396a28d133341427e8889ba4747086e87f3d43cc8d0fd4243747a9ca16a838468913a42543f8a51ba1363c9ee0991225a90911a2c43e9da1ba294918cb0f6778839231623f45085787d24e285170a344ce707f0ed23437915115284f90db1963347c9131423b46087f0f72dc77a021131ec658469b64182446d9ee18436ce521226c8a8cb0e741c2845aa02051444fd1233b448cef0cd0fe244f9464df))))
(br 78
(k 9 24 0x3050524a1ce45d191052f4528cd10539420a609ea0911d62bc7287b414204f53643041845111a26438882922204528488c13cc56a1220a1ea6c882a32122819130e923452a461320dd2443ea0a2d4618a51d6858759251d21328c9151ea2b4d109902f9ea30c3f9a21ea668dd0af1232942f9d22b42f4448e93ac3443a4a5464344569821d6424529190be34cd94441828286ca22344568c33f444c84884a220e235c889e61864446e8d91e67a8849111ba3946b9d61ee8c83051141c7ea421ea44c20c73852a0a9392524232c56889a3220a6e8af19a1e6758758a519a3748ca2214a84a020d94447a8658f543c8f8d70e91828a9130eb46421e6c8eb42418a8c8f52228183890924235c899ca1ea3a50b0e9222424568c13341e61e91f0f22344451915a2d4d10a51863cc6d8f51ae234738b541c204449190c51d2488ad1ca8283a8b720632c69a028e8749051ba44c6f8e719a3d47596245ce71093cc698731ca30c9391f24236c40d1d08ba3e3a46e9ee11f1ba7b8f344c44c7b9d61e6474f50c33f42d4528d30d347c7a8dd0a54644aa220ea2dc6689391d34c6ea022c416a1e8510de2346e86e99e2c48f889186858378729a65683c88d2328381943e8f624c2950b1121128e8859862b4758b1414e1)
(k 9 24 0x1f25b8ef2221a6388389ee1ee568388b73941ca8492522e40c379461b624c578a10a140c0b52310142c2c485a227e8509131621ee888d1109394225011061627c8ef0b148c06c1588340cdf0d30f90fe2ec8b91d1da878519ce1fa0fe6f8e71468987e9ee11326c4386b18a28c284b140c39ccf1de0cd19c494d3176394579130e728c7b87b9fa8585883a9ce162818bd22628461a46398858db0fd37c9392307941c818ef32c3f4314f31ae3bc3343c99e3b449cb50a12bc0d6748b109532470837a265d8448768e14242ece92461fa509be0d624e779ce1da7c88b9092263bc730731462bc37c57922304698e54147a8f71947588b927057a0242c879271011ba819ce30c9089291510a39c34c8594a37429461a063141fc3c8a31a6405053a443c819150dd42c2ed0110335c294e90dd39c629193e440d09206484d312230448ca317618a578819c21462bd0b10b1768b88e91749c618b53bc3bc41452a1e42c51903051a1e40c859232bc474e70a335c619da19a21429466853444738af0dd38424a28a1615e81891a2e15e34d270529a63345d86910a40c579d207b10a474371126b85a88330cf711715e2dc8283c8c11de33c57a065287921621c5a8bb18239c21d091122bd0f0e716e8a85a8e7246414928dd10a40c808af16e7b840ce91de4046c8af28c28c579062061fcc307f1ee3b4519ae798778af21e39c5192720a0de7c8579e615e7b80da062062ec578cd45c61a261ae1d26987ca06206608879ce33479962113334454ad0bb0fe828c31a27586683749399a3645fa1e24e1fcd324a24a2bd0311118249c929ee3ac8e88988d28c234508e10f29083e96a2c4f520415c8b8ef1ce3dc6d88994630c3bcbb24642c3e4f30a3216818d105095a39c518d116e398f520e3ad1f))))))))))
(br 73
(br 119
(br 129
(k 9 31 0x798928a90d9434639da3ac4d8af21a768f51ca2ec759921da718434c915a3949398611a8c8b91211e630c719251d63ec57a12226186354cd3842b479a3e0fa3844399e24e738769ee21e09c2382783c8de7385c8fe3346f85723e0f26384e8850f25b8f71f617230caf0b70ca43a3a19e7883d8e710e2ec1d46f1ee3ac6792513a3c50508e89e418928549da2045c91f119384464f708d0b72846487115a8e8869e220e152568df14a43c4da421073b46f8f72bc1ed0548c3dc458b51021da6a8f10cf1c24e87b98e1ca3dce30a516a3dcdf1d688833c7b23e364758f511f26c8888709b3dcd70799aa3ec61825192384308a510a234568df2221d4484888ad11143c5292510676856a3615a7b876887a4a46c708811ee445230bf13623456a0a7483a89d0e21e44c83a94a3ac408870fd1ca8882787b47419a3dc8e89e3e83d9060f626c438a53ec1328d89d1aa38c789ea1422b4cf0f323a33c8540409e4387f0d51bc3dc670d54844190524a2bc3d822c5790e7982b8a50ce1ec408f73a419c14c3798e1fc468af2ec23a438af1361f4469ce23226c469ae08b13a8e8d71d63d44196e8588883895a20c2bcbf1be1f42b8c70e115e2145c9e615a93856a0243c49cf50378af39c63a3a20a1329291b1f63c47096e0fe13c2047b1d233c37a466283c9210e22044c87e8b719e41ca91ce246748264f30c335467a020f2424748eb24a265114542ec6b8cf0fe46c568c522238c2e51d0c51ba2bc679e61c64388105b0f215237a3e24221c5f8bb1ae85854a2a116274578f10fe9185089920cff)
(br 147
(k 9 24 0x19e36c7e8409ce404879071f62d4cf1421a42f50f08546415c8110619e908fb057236284839b624221e5088311a6b8264cf1b6438659ce14221cad47422d130db19244c789ee19a20c7a8d71ee484438cf18639c898db3842bc3387917615e4087f0cf214204b90cf22c3ecd520e1fa50850a4a0ca1865e8e938430c7391319a33cc70d714220cf13e415a8083794243c628e71f617632c4d8db2363ec3eca147439ce10c720cf30d51210de39c7d8814745687d8f92843ec5097a17a7888d9c215a1ec4c9067f82023c9fa19c2b4429ca484848429c63142d5150b53c426cf711d15a4547891614a6f84951927422c4e84e98e7385290f04b3947a9251ee454224569365da2221a38c878869521ec8a8f10a90ae194334e326c43c3c9b23ec16c459ce0aa5d8338530f6214af0a119a2a4ff0871f63c4898af21e454738d72e51707f0e519c46c8b0990f66388d9ee0f6878264f721e7a88d88b41c16c3f9b209918440a2a236788458171122f48d8670f66586a95e0a919c3f8af45c264708f92220f28e915242294318af37c10e719010753348a84c95e79819d190a51863547f8fe3a437c813ed23)
(br 146
(k 8 24 0x10b0ae44c769ca2b42365b9e611b3cd170a11062b479a0e17a7d83f8e31ee8e82b992246328719d61be19c184af11623a2b4828713dc26ceb1922a44245f89919271a1a22e26c8687d8923ac3297617a2426c8c51523250f10f39c484474a120a2a49d0ed23a2ec3c8f31420fa648871d60ca3a48308d087264508f513a5f848ce94141848591f39c2645490b2423246190543cc70f513622a4688f93a39cd702846598e868548e12428386fa0a242414d70db3d42a50b0a13ac7c8891f60fb1c5150e139cd51211422a45691720e3d48c8508cd15238ce11210c27384c8a91426b8579153e45e9fe13a284629170a93247c90507c8ba1a47397613a879e210a37c8a90f1e21324e8e70ff13a1e2248eb1921fc878c72ed11)
(br 145
(k 8 18 0x3385b0f71523f8f31073d43dc4f0869528783f8a91fe152638e548441caf072a4221c5f8af1b21527b8f31d28d83547115a3a4798670671ca3148f8e31213cd0f1ee2bcf7202484528fb1aa1f426c3f1fe4645788d46c3cc8b88719e2dc7b9ea0f746c5797a6681927a9aa1c48287b89d44441d0f0b735c434828cd32c394e93c431c1366388746c4e86c8fe2a48b84ca1e13a2a4b710f09d4045e87f32c354f10993dc274458d722e1fd1111314a74a2a20e474878838a519c14a309050f63ccc711d3dc184528631c69089089d1b26b87b87b1967a852a2a0f512c8891545c45c4c8d52bcdf)
(br 143
(k 8 23 0xc70f22744247e90f1fcc721e36c8586da1245c672843785b0a13e484819c9b43c8c9be15a6e8549c221e21a4d8ad232908c90650614648983093621e19c893c421c5b8f1142324878fd1ba8d846c9b15a7b8638a913a7383345a8dd46446cad1c24588991b2163cc7b8db2021323095e0ae2dc26c6709b21c8b845a3a0ce448e73ec384859051fe4444549b09b39c2bc891053748988895a15e374c93941fc19cdf1fe2bc214668e11fe2328a9ae3942bcf70e53cc6483fc4f31c35c708f91b6314278c918e738579ba5d8618ff13635c898db2161f68b8328f92e426d1105b106569d60ce2dc6388709d39c4850f0872bc384889ee71826cc70ce0ce20a39d0d2ec35c9d07947430c4da2a1ce718798e322ccf)
(br 141
(k 8 22 0x3247c88b9e62426786795a1e64689d0d92f408533c308b93651d0d936c7f8528cd21a26c438a909b3ec45c649e23fc294af4042dc2d46aa3a434294bf06121c7886da322bce31010a537c789134444747c9192223fc7988ea022bc8311716e2f43f8db13a0a545d0122238c294439e6878368850fe2742151d18e2bc20ca942c324568cf1b62f4789132223844187b3dc31c8e88e96a1362950d05f1362945791323a7e8ff2ec2228b8ad0ce21c638b90ad216468578c71c24482f9c62425b98a1aa4649087f97a26442cc90f121226c89a2221a2dce10f718e41d1d39408d3fcd50ce172438f709945c5b8f31922f47c9113d42f42651d09b3e46a8cf1e62dc419131ca3fd15)
(k 9 28 0x82a1e42c708cf16e3dc19a0a104214cd10b2fc358791ce2126d88690e20e5c84e9ee3e45786f8872042145b8cb1be878e14644244048595e2045b9fe21e718848af21e7988c9051f23fc858cb1aa2fc748df1e67d84e8b718e3f4628fb10a3dd1108b0f21845788506d15e2150b09d18e2bc6a9fa2dc42c579fe0da2747090b10a2bd070610854247e87f99e1d25c8eb2223f8579f621e42c7f8f539441c878e137c7ba3a11a3741fe6b8a5284284790c72fc338b519221c136338b710e7d87f9ce1be7186f95e0c73fcf30fb1c67b87f89b1c61527584d8af3cc6fa0e1da0db294bb16e2bc1b2529e630c628f720221c738e343c16a4286389d21a3fc7d97610a6a8e70832a42146a9052342a4c50a92bd0b48414a8c8ff18a4145b8c9105196294748e104b354275071929084ea223e4f111910537c275091094341fcd91d6102578549ce3e427440a1e20a39c6c8f91e62fcc70670fe6782ecfd0ed2bd1d0a93142ec578c716e4750b08121a172649052123a4638ff1c23e48b042a3a888708b51ce2247c90f3c4474f707110a2646f8eb16e06a6a90f0571f46d83287d41c2fcc50a939c1f4d7075116334758b721e7a8871e690a260b53b4174fd102234214a517a2424c8395211ae2e4808bd3544643892132c1c46c8891024251d10b3a441c909be10217a858fb1123fc75a222327b87f9f224279a2a06f2a415c2f91937c578868ce0a528479a1e1161fe54a0215222ccb08145420454a160ff0d47f07495e7d85d8a920e2d4858c91064048788516e3ecf11013dc204328549fe3c4708af16a4544d8259923dd210af22a42c3f8f71962dc424ff2342bc7b8a910a4542bc4d8533a4214cb132176838f32e41763f8909ee4543385d9f66789087887f2d4338df16e2151107907f3ac3385b1fe3dc7388b38d17)))))))
(br 123
(br 127
(k 9 27 0x16c8b87f1ae424868fd11111d3742f8588fe8782791d1e435c6687f10a474868668db2427a87946417a2c4768a90fe6ea460f20f4638548fe8288297619a184af09187b11a0ccdd0f26f87691d21e484889052262348099e07f48c2a446a1e3ac7705489d216424608fd3748c8df2262ece10b1132384265230b147486879a22132828af20c2143f8af21a1e4f908d8b120c3c8e906d0b61e44190b18e6e90d0fe38c5791340c2f47c8ed23a4444450f20a2ec46883083485150d71363f4858e12321168291307920c870359ba3f4608ad2421ec5d90511a44c6191123620c20cdb136106758cb47c37c3f4758cb20c85a4e226384888e91ea13a3b5210f3464658bd2022bc32d2706d0fa8f85491622416c76883454254429f21be2dc65a0a7888e8d10c72c46686697a1322c48b0bd4348284da2a1322c50f0ee09949457877246898908bb15e858304993f43446692149c334c32fc1b4184789032743c8a909b30c7188b1762bc3f4bf1be099494848e31d6404828ad3441dcdb07718e2ec458fd32c275150ad21ce7)
(br 134
(k 9 24 0xc912215e7892511a3a42bcf91251f2324b90f924a848828f91094945c8891922bc990c924a60884a020ba1a4eb11b1f23251307d0898fa1a446a4a768728df18238c4152512544c6683e9e21ea39d1908346c464eb1b632420cd74443b4578eb1f240c4d8b70f30fa4682a49117636c4da0a2641da4c88d4243e44d88944d1f1171ea106888e7212234649f615a38c758f32064042b51f19244c8d8dd1f642d1d07d06939c2a4f105d2e46e90121e3ec0e43da0a4242b51d0cf2344543e8b93252136c4c8af09933c264690cf3241a47f1522223186da0e3ac608890e742c8484a8993e44248d09911a174418f12dc33c6d8b71f215a6490b4742651508747c474fb49c2d43e85b0f13d4758652124746b87d9921e42447587941426cdd0b713a35c3b91a3a40ca428e31fa21c468890ee1e50f2f43a44889393224e6084c9923b449c7ca3a192828938950fa46476a2e0c11843c9051320d235c912229283c89922216e648f944c26c8da3e24e448648f324e264225052ecbf)
(br 120
(k 7 15 0x7a8b72164ea0a0cb3d47d2260fa649271620fa1be4e9c23e41ca898af1c22223a46f91b12a7a87d08892222c3689d0fa3052709d10a255090f51628297a0f92544e89b0da6b88c8f524a3a48890511624a5b86d0b512a27448a4e224cd03287d274428a9071424414893b44942c4769e6214658df0951627c870a363a4dd)
(br 99
(k 8 22 0x1da32c6e91d20232c898e343c264709ba2344151d07c2c4e91130ca4743f0dd22e1342e9030fa42c7588d23a8d83691f0fa3744691d13c1ca748830f647c8290f2025788f92515e7c88f8af07e24a879fa09e0ae1ac27a3e41423a27a3624a4148d87e1760fce91fa1d6578b60e32bc809e623e13c0fcaf24622a2a45d8f315e87a0e20648c838bb09526c14c348951e68d8808894643588b10e6788a91d1f24644744d89d0e933481a464446e826a0a3f40fa1942709a928858f31ac0ea415234043e4771252462c48da3e13642c6311315e3852107b2367a97e11b48c46d1d04717e3a4468d945c09d110bf38c234f30af42c658758cb18c7c8fd1fc144578951114143a4f509b3342fd1903e16c658798f20fe4183f91a2267e816c8997e32c3f18620e4447e86b11630c908cb1d68f84190e07b48cdd0858fa2a4898890b62c4468cb43cd7)
(br 113
(k 8 19 0x9e2bc828bd1c215e17cd104f19c4545783d8be2f4dd12736c3cc4299a2461f86e85f05f2d48885791a46449cfb20e6f80fc8d35c19cc908b05b16e4448b9be0ae1b85b9f639c1f84f0b51f639c671d62bd1f03a95e18673a1e1c22dc4148ba4a0ea3851d21e23a2bc668d74642251508d18c2549286549c16e8e9fa444bf10122e0f27988b98636c6491d22213a36490a463ac878ee09e0f28f837116454808db24e2bc8709d10a2347e8df2364447588d95a21c5b8c92062fc7f)
(k 9 25 0x3348e8f524e2341be578bf1f21fc6e87618c308ae264888c124641c318dd0573f4e10571925d847c4ca4a1e4839110bb0f2235270764849197a24e26c6e88d0be2a41d88a90607c3396e23a1364699e2c415c2fcc30e12bc318244c315a6f84699e1d28e8d90b444415cf92424745486716233d130f518637c3b8618fe33c8991d32c15c9386f95e48c438e11b220c339e615a8782b87719e2bc8a90710e6d87d8c9152758238bf0472347090f12520c7d87d8f345c8587e9054442343ca4222c45c829113d42f467127087494b104707f1e44188d45447c3c9d61361367097624845c46a4a3e4464fd2120fc2148987e9325782bd171368f89289915e8289387987c90a22c858be3a457a461da17cc104f12724a3d4648e917c1fa938a933d111252223b4828fd1f248c7f1250fe0fe938c92462bd070af1ae3f43ac7e92349d1511f0cb49c488fd05f3651d02fa3e2448990b20e364279620ee4740781f23e21c1f8548fe1b62445d95e3cc334b107983f33cd90e51062c4798b73ad1b07f23e1ce36caf0ce15e4c823916324474449ae0fe9185e8ee18649c4c89b33c33c8fa2a11a58a420e92a42bc8519a2ec4744d8bd1fa224611d60c27c9070d924419c438ed23a60892a2a13245c43962879721c24644188b91a2225f85a9da11a20c7e90741433c5f8b609a7d8768b14542fc5ba3e17e1f66f8cf48c2c4669150e1424679ba1fa22218c6e8fd394444c10e13647683844f1da848928b6454e706706e44c769071b23743fa1e24644c1ad031624551d0cf0fe6d85b87f404414588cb1da404679231b66b82791f20290849c7396e1dc6b9d60e71ba45c828cf2dc214670fe44c879211fa41c8a8771ae5c85c9111ea4248282691f35c5f9270bf33415d1505f4746d9012ec9d))))))
(br 127
(br 87
(k 7 23 0x26c5f93216415c691ce2023c90b0ed2a418519109224304738891521e5210891527d84d873a166387686a916788830c11aa3c4418e93ac1e2308fb1fa2a444a3621a48c4248941443467a2e0da3943a8db14a264808e31e6274e103a9053847484c9da2f46a820d1b1aa7583d9ce38cb90428b9304294448853c41e5011c27c82087d8e73047591b1e240507)
(br 99
(k 9 24 0x9187911a20c4ca4a0a94152106b1623c5071f22464d893882a4a3f49091d3a44946b87e9d21fa8394224a4744188d22a26c728f93d446c928d723a3d48a8ed37424e418a11fa2646ea2205e11c6b89b24e1dc838f913212a22a7e8cd18250a321ca102748c51252647c9191ae11626c319193b46584e9621621bcbb08ea4e79a1e24a24a689192422c46b84c9da0ba5d88c90a3d4870eb1e23750b02747919a8c8dd15226c8582746f106878938a921678a0220a3c46e8335232848591105b46c7588c9231e24192747c20c4d88d24e1e6508bb1ea1323b45d88d18626d0f12113228460a3224233482a3e42d0d08311a48c748f31ca21c172468b121a5088e89943c7c90b0cd1fa788918f121e4da2616e274769050b7374378f90e122c0ac751251163e48aa1a1067e848c79212494459d21164385488b2164847b39c0fc158f32424448384a8a61ca494798cd1ea3d8dd1fa1aa3a47088b1ea3751b1272142c50111b08b1b490a1613249c304a14341ece70b1414bf)
(br 111
(k 9 28 0xc22047aa463345489d1ca22d234346883da0638443ca1087a1a4951708d44c3845e8a51f2788878a91161fd0510d22e8089285d93a3146588b20238d1105294238441845a0a3c52101dd253145d8ed12543471886a02758468771d61d26e8909e213a828f926c1ca5b8f91ea3a48089b0f32128b83fa2208345d211768d8809251e220c918f50834352711b20a44c2852520226c22d210a119a93a2a0d111646d2322e444929051361123052112140493a3a20a1bc9187f23610690818c770de1fc428f93c42849b41c0fe1dd171ca0ee9383b87f15c1e50d10f454839b606d21e4686123616c12d0722e142678991253842342dc2d9423c483a420f28e8275254440fe6d883a42335270992428682d87f48d190a50213cc1dd010f34147c8e90b705c258590a90ee7283ba3a19a2841ece949c4183b9b62ec2944e8b715c1bc4187741cfb0771521161bcc108b32c7c84ea4a0c65d8348611322f82ec5f36ce7)
(br 93
(k 8 20 0x11c6f21e1fc8c8f11ea0fe4547b35c22a3da0a1212124547e92535ccb0fd0de3841b8f508e5f8418bf0cf43c848f120636c7e90e10e1423c4419ae2fc5709197e05c1b8e119615d1b08706e46c608571967d81b8928691aa438438ae798418a10a143c0b63f9f608e46cbf0ae9383851b1963b44282b82a8de1fc7b1273cd170fb04a80e4647682f07e11ccf1a232c6d83687f35c24e9197e21a1e48741c3c43c86f1f645ceb0ad07914c438e108732c32c838e91fa4582f86f1ece7)
(k 9 23 0x7910a274214454368438cd2150f10f3f47081b4c14844e8369ce10a1846d83b8e91b6214438cb1c2608918f22024ea361251e440c8549c4f0b7034a1e6795241c1e47891b1f245c32c6e9211d23847690d1ae36cc10dd10117c828918db3c4a90cf242668609e61061b68ca4e1010f62c4cd1172a490a1e13a10266a0613a304e31fc16e6685ba421fc21d0f1da44c334e10cd3a438c9d09d35c33ca910f226344e50cd1f62a46b8f917e1528d872a1e385090d719a2747282a90e33c3f8e11522dd030cb1e641c368728fe35c7c9010b74648a9e2236274548f14143044e8a921a7389291d19a394fd22c11c3348e91b0c32363cd2511522cb704297e47c708f323622c4f0b71fc2dc54a4e2061fce309388e47c2a44e8cd24e38cb717c1fc3351b17e2b82b8de0571fcdb08d8fb2dc22cbf0ae16e2f8f305f36c37a2e13a20a5491333c43c4e8a909b214898549fa404458909e61ec418879b66b84e8bf19e2a46ba0e152274839ce2d822c4087703447c9b07e14c3b8d11966e86f3043043784587f21c4e91519a2a51b04710e49c3b8f921a0c28785610e4283b91523e3e48686f18a3c8589210dd2b5190e53f41fc8e8470ae17c8f86f16c1826e88b1421963787910a7982a44590d2dc3b8874141d26e91f1fa384374f30e90fe71866843c773751b10a116658d145c2dc3c86f17a32c3f8c30b71862da0e20a4647d90f0f2214669060c11fc839b624215a4e8791524544588739ceb)))))
(br 115
(br 111
(k 9 20 0x14a3b490a4a43d0d18e898f10911b614a89a3e45440c878d11ca49521414234929f220a12244c75a3e43c929214742642351324a5788692123a2269290117636c658529163e45104911a2648e84c9f222c87a4e00f1362dc40a0a474fb091083a06618f510342493840a2621a03e408be11331c4590722a494869d20e94344e8810de17ccb1e2678609271e23e4639130eb2263c50f1252bc3c45f18c4848692510d49c414bb075a4e7c91312713a8e8a509509549c8990324229492a227082d448a1a2bc7687685b9ea3ec9d0f91c23b45d90214a14a4e8ed3c41da4592531c3c422ce14842650f0bb1b23ec838cb0d63188e8a5455230910921222f8832264943acad10d10d17d1d22a22645823a828af24e7597605d4052105f1165f84850115a4750311d11d1743b83c891434db0911769184086718e3c445a1e8b85a8889252445d90923e4848a90f1161026c8789a21e22bc5da4e2dc6082552731cf310723e4943591505f484265270db0cc2bc75a0623e5b8728939763cc358bf3843cc7d8ad22c4942f88b4742425d90711612a7da4605b17c608a918e1525b8f344cd5)
(br 129
(k 9 25 0x8988995e2fc8e86f1f60de2bc2984f23a708ed2bc5a8c50ba434638771da44426c3597e2c41250b1c63e4909321ca4749189917e2bd0707912a0a65f92521246488892a2635c494770bf2266386083b17c74857a423a87191d1324347e84e88b1c63c47c89e3846396e0af3a44a857a023f48e8831622dc20257a42242314809072fcf30f30f320e5784f1fa38d1507705e1ae2948889b1bc0bd2508b1222745492317c2bc670bf2b42b4769c618e2bd150791d25ca2e0962bc1786f23206a0f8928ee1640dc338eb44444ce509104a868378af48417e5791a0f32bcc70ad2c415e3d86715a6185797217e19cfb05f1061165f96e8283785f08b2fc8a9011023e42a4f118e23a578238c745c70856a4608b2fc57a1608e26c709c615a798fb1724389283d8912bc212928ee24a63857a3a08e37844c911f62784aa461f248c2f90120c22a9297e152244338fb0e341c871071e63ec918e317e495210f315a13c928e31131ed2707124a3e4838fd1e64599e1862ec1bcd709e1224151d23204f3a527083a3a49c6ba42136464808e524e4383387b15a234838f10de8980181f3ac20e5d8e520a3ac859062c50f)
(br 117
(k 7 19 0x769da378179fa0de7a88f9ca0fa1bd150751168e88f9f209d47d250c711d1fa6a86f13c1bc9289d1fa90837a0a0ea22c3789d37420e1bc92a3e5c89389d1020c107c17a3e4945c9ae01f47c27a1a1e645c568d51864547d82ea0e5781f419c9d07c6a8568711f644c5709d16c7c90d17c1272745f2dc2dc07c670a62b413a4341f32c434f30ad2bd0f)
(br 135
(k 8 23 0x1d22c4c71ae20e7888388618e1624e99618e9384e92710e2782644950542c671052121ec839b618e2450d0c724e798364670bb2043ccf108731d2306b0f626c1d4cb0be10c6d98624a0fa938db12713a41d231b23b48286c96223421c829525c83c8ed2323f414c339e227424a33909304424d90ed35c0ce7888d4144151538c13c56827879435131151da3f4868899ae33c4344f06717c1046f16c18a5d85d936132658db10e22a3b50b162234264658b14141f4f3125375210bb13a10d11c1784f0ee1bc7c98e12a2d8ad10e04f1e44e8d715a454e347431c859231da33c71913192474868f924e41c438b11e64583088b12726c4e8919761925490b20a0f66d860a42578868c71e22741bc439761e6458b91c60ce22c4ea162341dc2f91918636c3399605e5884088d20a42c6b9212bd17)
(k 9 22 0xde05e3e4fd10917c2786310e1f618d1f1aa13a708f30cb13a2a43599e18216c5a8a94844390e278ea1aa8a9112022041bd0521a8c8d53d476a4213a8890109d414408848db1b2868768f5454490f51ae2e46a88105c9ca3650d0cc41442c82a1213a42c4da3e19c648d91d21ca7d8859822f88485c88293a909154942b43791f22a17c6c9e6172204868e924a1ca909153f44348a9f20fd3842888093201c198f921a06717c6d90b2124385ca2e0be48ccf0469727991549c304308db1fa3647d86d1ca4943a43c8951f63946da4e0cf3cc838711963ec6d8911fa9086aa2a8e97613a0671242f88685f32cbb0b63a48385d98220e278f31f238c5b847c673f4f10439aa3e48290d12122e3c48a87a8e34251109097e7484e8c142c132868249aa3052705d89238cfd02b0a633c278bb0f642d250cf0871368f8248de3e4670938570ce8f92532c3b47e90b01e22a179272dc1bc868fd3cc1bc86a2617e13a8584f0753cc3791722620a3f489a3e1767c83799602f47cb7474c706f13a49c5684389e23a2f88a8a93742a4ed08722e314648f51ae49c708c112731cbb06d15a1948e8dd3941c245d274343048f86f22a394638bf0e12c5210bb1523e4d90e310e2ec8b8c72163ecfd07093a1962f91309e21a8f8e91fa788568fd1ba4345d8c722a2dcf31111961e2918d91113cc748fd23a3ec839251f267916132354568549fa216938899863b42a505093a168b8459273a435c868cf0f22047490124e414bb1ba3e442c8987696a20a2950d1f2374db12715a2166a8ed1ba718264f515a3e4768f11aa9183d83d9fa7d8278bb1523c4808b52468387487b20e36c4e90d24621a234918db24e6aa2a1f24146a9271011221851d1273248b8e110e2323286c9021027885a8954844747c88b31c254833ccaf)))))
(br 99
(br 121
(k 8 20 0x419090d62042846f4741f4728424a54747f0b52128788e887a4e9288a9270814942951d1153548d0c908d4948a8f92220e30f63e489a4e67850a3a09549d0f1152fccd12721e7a84385f9ae2345b92521e7682552306f284858eb0fe44c355191064845f8670cd43d1b03f1271bc1bd231ea1da928469111f22d4719271fd1706a91a3944190721e12a3783fa2207f21e3ea4223a678919da17e92a0a21e2fc809272422049288316e1fc6788d1ea7e91b1a4839150423e485881a3a1ca8788a91a1ec7a88d9c620a76883a4a1da6b8899230f63f48a8e324a46d1710b246474929072262fc3d8f54850d076a2e23635445a4e35c8482d8f610240c9388b43c838938e542c394eb2bc4948d90523219a43446a4620c809170570994547a92511a938528f624a7688d8eb474df)
(br 117
(k 8 17 0x12123a49c8c8ed37c07c7682f1062e493a2e82a2e6f87d1ae44c41507105354938de10649c768b109e1bd11107324294769f21be11c3b9271f241cb71270a941c8d8c122203c0f82f1f22dc27a162420ba8d8d50a149c8b8509fa22e748319174447c84187737c7f04720a3248d84f03e0cc2d86f90692821464a3a1867c85ca2e2c449cd522626c7688ca221863b84745b39444c4389542d1f07690a46c3c4fd20a3a4415131aa0968188b8c341caf)
(br 113
(k 8 21 0x42c35cfd10a1bc57a0a1ac3252141c41ce90bf05d29483a063b44749093223a1d2485071fa1ec7a99e20e8c83d8991fa19e74a1e19e294df0808f51fa8d9072dc1e4429151ae3c46090721a21e9087f1ea42c5f91944423a7c9211d23b47a90d0d719c4750121e8b8464679f2384294fd2063b43e47e88730c4847b09b122878829032dc2fd1709107b4750b47c42c6791d2221d2768f91c2324438bf1211d23f4769329288b9010ed41c528e50a537c3a4d72162023a44f0a51e24a86b90112a3148591d1d2494378af4141d4378af09e8786b90e19a4144a9171168f8748871dc2947090921e41422c439da24a748e52fd230bf13241c45462883923394e911d254908770853344047c8990ee8684c90e49421e2e8a53c443487a060f63a4679ea19e294df0a53f40cc2752311a5ba4e0f6206428992364047a8e906d19a2750f04f2dcb1)
(br 129
(k 8 19 0xf2929153e43e461a120f28291d0df3840fe41c6f17e7883c9fa1f2384f5084a0e7688e8648f22944c8c11da8b83c83b9be41cb70bf42c1fc35c4a8a537c670791da19c3c4c10993743b5071be3f4264f921649d1f1051fa3d448cf90b71fa31446a2e1ea769130de2ec3e476a3a0ce85a1e0f23e47e8ed20a4247a99e22a17e45c379d217e3e4d90ce2dc474809be0df4046c8b13843850b0f947c3f4cf1ea8d8748f11c23e43147507b13676927123404af)
(k 9 21 0x7e8f920a0fe378246264cf232324e50f91e23f4468c137458a1e0ee26ce917e07f0de859ea1ca42c748f118247c5fa2621648ced10110f3c43c5050e53e42fce10899e23844c90d1961ec918c347c152919ba1fa22c878e51272261acf90e52bc3e5090fd4150b0fd07e8de32492a1632ced08d2262bc5f9d20a61ec7e9ea0893f42c4e911a4648e89b11330c32c918f61963f5270a5264116878bf11a11a93a221d23b47e90b1ea21e658991f292a2e6b87482ec679213a48c8b746c4950924e24e202528cb12747432d253e414a7c8cf095415230c320a7e8869171f232c3e9271271ba919e211f4145d91d242494415232023a417e80a4e20a658919e23f4e5093a367a88487e9c239414a20cfd4146082951724e214608831ca7886a8831ca7a8b708b1aa33c5292116e80822c5b9fa3a4918c11ea8ea2610548ced1250991745f91311a1dc2dc54a0a1bc5d87e94a0f23f42a4bb24644c5299e24676a1e6f86a8f142c488789ca4744e8a93845888796e30c3c4df0648b13c51707d48c8883f51f1b22dc878898fe234378af127226859f20f21c28988b2461e29099e0bb19e7290b0de2bc888c31e222249472a261222345b9f21e22dccb08e88d21e2dcf948c588a941430c424b11362bced06f0fe21657882a1e16c7c89b17621e7684e97e33cf50e522a11530c6791a2d45f8bb10a23a3a86a9b211a8b84684d23a9184d9da2c4e91230c91367086320a1d426d1709b2dc294cf09d09a89822d1d30c2325f8e91923c46590f3f4134af40507)))))
(br 107
(br 120
(k 9 23 0x7686f91144c3f86fa1a384df23226c689011d29186fa12324294708cf1aa3a4649161be938939f21092ec2743e89514a6f83c8a94446484aa4e14a4549292722d1711322e578408c91627a8888a901f1fc9391f36c08237c448f944c8c8f532c1f4458a50853b4848889363e43e4510304db47c7a90e14a37d170db3a4404659921fa48505044a2e5784d888a4e5b88b85b494eb0248de22c748670a10de6f8bf0b644432c7f0b12ec7c87ca4e33c42854a1a48c57a0e0f22748486710a3041fc608bb2122a5110b732c1b5070b13a41f47a8f622a41c3ac492123780f88939407d250a914a1f4c91050f645837ca51427c80f87d48d0f061a0a33c838c11ca20e708c912a3745282ece119e6a86c9f22143848396210a22d1140c1e4608609be12a295170a5344435090673b46784895e1d65c852916798938eb1da36c578529361e648d1910e1b233460a2e13a1fa528fe0df29458a1e1422947c8b140c21452a2221a26cc90f512a1b4e108fa0a45c8892722ce3)
(br 113
(k 7 16 0x22c1fcbf11f24217e928909422c483a061423385f86749c284eb12106749c304459251fc7688f9d66484842d8fe9187587f11f1e43ac6f1252fc1bc5f9168c82686099216c568568de1924488b8793ac19d2305b2c41fc8d05f10e5ca1e1232347b0b64144597e404838404fd24250850a0623a2842b86f46422c5089b2428b8454a13ac48c8ba1e0cd284878a544426c6337c1da448d924e0de8391523a3ac8784da4640c8c83788b42caf)
(k 9 23 0x1133f48c87ea221fa8186fa0215a858d908b2426587e8af1ea21693881a4649442c938df206384174709fa3d52114a2350318644c6f91f0ba1dc394908ed0ee495231fc44c8587f32d0b246324768468a1192838dd23e37c898f50fd32c42c892a42ec5487aa06588938671522bcdb0891961e45083b9051bc9392507720c579d66a87e88b15e216818eb1868b8748df1211526a87aa2e0f540ce10e11213a51308b3b43e46a8ed47c16c20cd53f445cdb0c11168582385b1063743f9013ac8106711620a6f8bb1d64950f046470a0a49c6aa0606a97e8188d4746d82e88d19638452a2e0dd45ced0a111a2fd070d122e3345d8c11b642416c418bf41c385031193ad1f0d51da3d5230fd2060b68286f90632c32d071b61e4708eb44c3d4768a1162484608db1d63950f06f9aa8093a04e9093b47497649c45874a0623e33c669f20a11e43f84a9063a4929d607b0ee7e88296e19e7491d1da4244c8f93742847c8fd20a142758858a140c9288f9ba3a4e503f527334c90991212267e8d50413a48395e18619a768c11763648b83da4a23e7583f96210614c8ca2a15e45c76a1611284829907162494e910514a468529528797210207937c4390b1c21be339251212bc6586083b92737c578871fcd51b21821e4b90259aa1dc888af1727586a90115e3648a8cf23e4948b3cc20c1bd0f11a4142dcd91b60d91ac6d8913a43a4418a53842342350f0f27e842d0516e7588785b0a21e4758db20a33c8588790b1d6378379b27c81bd0540448c548d91067688f85791a3b43788316e2e4f305b90689829441a1e1068290e18632c7c8ed1d62942351f0a543c6d83ac9b232444768a545c858529aa474234a93741b23f8671220da354af0e12a4768b932448c6f8f31860c25788b21614a81822c5791f42c6da4e1dc404858bb1b230c819232441126a8c316e22c8189144c2449d2fd0d)))
(br 111
(br 91
(k 8 20 0x4150546c868828a145c38cbd10538444c879da2067c830c910c28e8509d61528888b9e223a46c8990623a7d85690311322e488e51f6065244308fb1f23a51d1061022b484a1e9286e9253cc39420c488e33c48989909d0fe344f510f3e43c4f32063ed2305b11b2fc3c50f1aa03e0cc878f217e8e844cbf1e61945f0f319e38c8d0bf1d2404a10e11f2474fb05f8c61e46891348c2363588520d270c32263d41e49b0c311a40c950f93a443c938d93341c646a3a21e828509d68a88284097e234898eb1f61aa508a91e61fa16c8b8d90da1844287f38c142424e322646cd105b1063ed01123152284dd0a912278a4220a3f4788ed1362124444d99e15a7c85697a1363186b0c32647984d89145c3e4798c349c3ec4d89144c1e69089109113a7e9c21224244d8f322e3ece306b1161ec7d89b4751f)
(br 131
(k 8 21 0x3e4bd12a24622c7c86b1426a85e89b132344578a541419c908d10ee4045e86b20a7084891d15e12a4d9272121362bc8a89920249c81a421f67a99e17a76819c3f94248c909271d643c458c115e899c2474489131164048a8bb21e3e4718a51da1160ee3e8548ba3b4cf07f0ce5ea22246096236529131223d44d99e21a70886982222789d210619e489211c64041dc48ccf2ec33c92a3a26c7584c8e13051706f09b474418af1273ac928938ae1160ca878ce1063b98611a1e2888a522e2027690523a0ce46c570ee1e2378328790d63b482a1a3e4cb1251424248891d21e4348c8434f919e46426cd92264447491549c1aa4da426d8489012063ec1b616d1f1ea3a481913089404e505712c1fc1ba1e1b65d8728893b44351707f12222d1108918c0ec2b91b48cbf)
(br 139
(k 9 23 0x5f19e1dd014349110126c2751924215e5696a1221e456a4a10646c86a3a1068a82d51d3b42a416c9115a0de17d1d136136928928a91e445a0a20a474569c620226c488ad2842225a9273cc244245270f90ac274e307720c4d8ed1050fa20c768c1404f10650f21bc17c92906318888771e22848c8488ad33c8e840a4e38c7f0831224044089d0a53c48e83d8548ee8d88d8eb1fc4644d87f4444345286338cdd0a10a144c868dd079494245190913e42949b2ec2ec17c8312219e294618913c449cf32060ce244e90f93b47192515e9182590911d1dc3151524a4843f4890f11820e448a1a3841247f07722638c6307d0c68887684887f3cc748c31069182b46e8ee4444ea321f2314618f12263a47e841a2a38c80a4e2362d4868e12024649b2fc48c938a912717c378138fe38c1b8c31360be26c13a3613692822d270fe7583288115a38c4d8ce0ee3c4484e3464244630e30ca40c8aa3a8783f4992221fa549031c230429470a0248c15c409f22227992107715a7592502b2261ac909e20f32023b91d1fc2943342b3443ace31110ee1fc3597e1e6444138378ee3e4819361c615c4d8f918d1f)
(k 9 21 0x651e28782b8771c20ae758849963951b0878f12363b8373a446c82901116384879ea34446c5f90f46421e3ba4a0371ca8d8771e243c43d011d67183b8571061642589121e4745788e91b1822bc5f8f51d24d8e53ec4745688b1365d9051864648e8ad1dc7883ba1e39433c6b22a06e808c144c3c43b8cd23a20a4446a83719e7e8c31b615e7283f8528ee0dcf911d12313a528af3ec4443b9d60fe1dc5f92526c0ae4a8c123a26ce147c4440a232a1a4041683b23615c6c81b87711646cd51021211dc6a90524a2bc608e504e15cf10168ee26c359251020f21b82e1428a88d90f24a1dce33cce123621e828cf1f23048688da22236728899aa454928e303ba4a484579f607743cf3077152385230bd0f141448cf31f233c4086b07736c5784a9c218d1f0ad4646719e888f11b248c4086304686933d1d0cf11a6189191d26418ceb14a03910248c270ae19c758f11421fa3d4788a5444bd0fd1d633c898992466a8474d53ec3c423241a3e1ea8d844c670fe284528d148c3f4eb0fb474176138a51d2404bf38412a7088d9c62ec4d8510bf264758338d11b2244f1048a366784a8850a27d87e8e52844046789920414a86899102879f20db2f47c85120218c0c65e9324441f2729c20db18c708991f68e8ee05b14a3541f432a3a48cb50b544c15c8d0ee0ee8784a91d1227d84a9c2101354719420a112a344bd0fa7887189514a8888d90679a4e0ae1dc568708d500e05c1383724a72848ca520c8784ca3a0ae434384773cc444cf0a50c1384798918ee344928708af33c618ce8181e2798ee13a22c33857077404929190573c5130774741dce30798ee75820c570774751f1ca21a2040382743ced))))
(br 103
(br 129
(k 8 18 0x113394d543443a3a3742a4329861aa8491a1c44191918a0e2919c22447a84395e21a2ec459011fa3d47991f49c3cc768f523e48c828af20405482a2e0963d44891724e30c1dc7d15e4e83ecd53e43ec7a8ed10e3546e9270fb3e43ec579272468b87707b16e1ea76a1e0f2485070953ccb91011f607c729070f647c7c9e210a07e279050f648c49cf30b745421cdd1f212a7089112741c3848395e1f2375171f68d84e8e509106e668668be21c3e4f121238421d270ad2bce3)
(br 131
(k 8 19 0x728a91e20b61ca5489102b09e2a4790fd3ed0f22e03b1fc430a90fe09e48a3624e1da548fd19c1368689116a4849195e1aa474888ed19646c2bcfb1fa14a2fcf111d4147c91622a5788b3a4648d11f645c2bced0ed0ad3a5091090d20ece507936c434f90632462e449c509d23ec89a360653a4659191da3546d91f1ca7e84d9093c448c672ec0441d84907f354116529e224e14a44d1b2ec1fc9b0b52bd0109b19636c488fb1167a89385a87f46c3e4688fd22ce1)
(k 9 23 0x3a446cf107f3f415e748ad24a49c5b1da3947c84f10e22e10e9384551b2321b9012ec49d1f0ee2362bc4391f0d6484938ce0fd0c68d83f8a91fa2dc829d20ee62874a4a1d24947c89b18a2a4db0f9464618618848f915a3f49291d46c3147e91536c3c4a9374270ee19c5b86b0fa3e45688924a474618633b43b43b9270ce2226da3e0fd3741ece91f26587682dced1924147ea1a09b47c449e21dce543c2bc5d89919616c32d0f3d41e44149d0ad2bc5485b0ce13a1322b4629251fa868748ed2e40b5011961da72880a0a2048d8205271ca7ca1e89874874a1a2368090523e0c920a869ca27421ced0893c43ba460fe22c22cc91f245c2d9010fd16e32c528e91ea4248981a49d36c7ca1e20c23622ccd2328e8384771da236215232221368b8459121aa898659ea20c4246723a3e4bb04d90a3f4af3ec23a1423c43b8b724a3f8b909b1163c47d89e3e43d8910b6878811aa10a1fc488928b622c3da3610e0dc3b8898f24944948b0791168f83b9ca10e1dc40a465d846d0f19c15a464872bc11a5c89111b3647291f08c8952e4579b64043e4349e20623c48d88d1426aa4e798848f11f62743343349d1e221c7f08510e46c7088c8c51c24048299a444236929224848a90919c19a8b89124e2745b09520a2443549d127334439161e24044d9270e943c26d1511d4248c8e111257843c848ce3446a88b15e46c14c3387c95a06e4287b1320d26aa4e0f62651d3943941fc9122e5b88d89d12211626ccd1ca3b83c47f16e2744589395e2367289388915a8785ba0a11619d113f4e3)))
(br 87
(k 8 21 0x428bf0f630421c60a2e1aa3f47c9150e122e6e8b91ca3c45d8ed40c30c5f91d3a448c6c87d986838728dd1da41c648e943c0ea6187e90e41cc31a243c789011fa3142e50b1ba334bd0c33a43f42b4a522a828318ad20615a3a8e510e6a8838573b43547e8e9384e308e9f6344728ed21e42c30cbf1aa41c5ca2620e2947485e9c61a27c8d9107414768364ad20e3a464a1e2366e82b48945c2f46e8a543422a259aa20a3a4e13ac2165a87591f3e476847d274744248f91a414474e10bf3ec11c768f92164144391543c11c938671ba21c708fb4343045a8e12363f45687091b15a93a2e6d838c870d509a3b4328f1246838419b23ec41c3384390738d0f10d45c43c36c6ca2e47d1b06c90270870a022363e47e85d2061a45d8cd0db2346289906913240c32a3a32448cd509138446c8349cf3)
(br 95
(k 9 22 0x4451b0d93544090f13a12243c42907162444f10d9434335150470ee21c879073b44143a8873943b48e8fd3e446c6aa3e0e23d51710e3551b11f0fc45c851fa0fe7487b16e23616a5da0e20e3848e9131ea3f48b11d2363547e90711d1aa3b51f16c4848ba1a23e3c48388d8b54743b4cd11d45c2ece11ea3a52507a9da1d46c8870409d23651743c304248650d53e41fd0b24645c898fd0bb2044e86321e21e3f48d9212067883e4f11ca3850d49cfb04390a174569ba0c222a4890f20e3b49288f8c140c1fc1fcdd1aa384b50769031fccd06d10a1fc6a91b0ae4041dd1f20e2444f09116a21e22e8d9363f446c7f1c217c898b61923048a8811a212146ccd10920e454e91fa0ca878ed0ad2367282643c9aa2443287722e3750d03c94a424f1117384bb3cc1dc24e8d89d1e21ca3647c9051e22e8939c2236868771fa3f82e91f1122d47088087f4345b07f0c27683e81e44096a3f8890ee4848489121a21e27a2a14a14a8988d9c24248387ca4e3b48289d06513a8783b8438ca18c2f86f0c28686a8f32223a47e9e2132274f52ecdb08507d9160dd270a524a8a822ccd16a4e84590142422c8d9ca1ea22e66a0616a484f108b07949c12d1706e2243086322a6c83f83b48e9171ea4592321c45c7720a4540528b86e2247986343c2c46682f0b7464318e51e21585b89122e2943182f90312218cf51c208e668f307f47c0dc2391606e11d0f0610962b8b60fe2248888b3f40fe378b724a3841f8631e640c2b90f13ce3)
(k 9 24 0x1bc7292721a03c7a82f06f13c8090924a7586590d1fc1fc379e606f3ad1b1c230c4343f83f9d63845da060fe7d8db0e50859aa15c8d9d61da618419b617a30c648db3ec354d108b15270a3e0fe1163791f1f67187190509111b304db1f240c7d87d9763943ecf343c0fe728d92123d48d91f21e9181b2939e619a3643cd1b43c3e47f07f15c328879022746a8799273f41068b88b94219242c4191349c7d85c8f343d030f314223482844d0f3ec8592743443c45c939e617cf1079a062748d88b1f61fd0706524e21a79879a3644c859170cd3c483822cf33843947083f9e622c339f61ca6a8799ba8f88d82f84f2064e84e88c9233647f07f3c416c13a3f92245c91a3e7183647e91319a3947c883a1e3f8e923e1527d8ed03c88d41c8b12711f42c670a945c17c3387f3cccb1050be0be06616c7f324244798f93c43c8142938fe3e4719093ec45c2385b1f66e89391921638c888f94542f445cd916223a648f32221e2274ed09d21a808f901f0b92043685d4143750b06321a3c45090749d0f3acb7)))))))))))
(br 67
(br 113
(br 87
(k 7 19 0xcf12a2a4444a11021827686191a1ce528fd05088d3e47a8e72b43b4739091de518528a13fd2721618a7f8c31ce1fe698fd0952e4668fb1da234bd0bd12a234788ed222424e910912a3b4519e612a232508e71e62f418c8d14a8e869891146294e110b142464848e91c214629456a2215a688518ed24a234d31ce12a8e9aa1f22f4468ef0953542551d0913847391f1e63fd21042a3642c7e8e91ea3ec9091d22219c799231c228cdb)
(br 132
(k 9 21 0x47ccd0993548b8488d52fc4285f85499e5282f9ea1b620a5184d13687866866a3e4a8214cd3dc7385189521e3448e8911323dc758a540414a26d1d146284739fe12a3d41aa4d89533447c4a8a5474244548951ea828e71b41b4549250cd294758952027283688fa3a49434c991252a41fcdb0a91325d892a0e24a444d50a93ec2a4f712512a2a4e51113d48d0a920a3cc8591123a49c7f88b20e172444428db09a4c89b05f28c1e4a10bf21e215013f41fa4c8670f31fa3d890a161523acb707b3dc265030a11368d8888fd23a8386684aa3a928a306d19a8b87e8a539cef0cd06f0ca4a88d1fa3947984a90a3446c877895284518469ce1de45c269ea8684c8f323a14a1147f8f3284132469ea18a1424a8ef464878509fa1421ca528eb162888529ce2461d228515117464608ea14a08a4a85489a3cc87a0e0ca5184a86f11a3245f826a1a1fc608c323a6a85086d12a35452a027688e89b0ef28c7b8eb0251d65285d90d2fc294474ff1ca2fd010a343c2944da2e13228d2508886d4749509b14a28cd5095484dd)
(br 105
(k 8 18 0x9392124a58899146334908631bc18c3d866a36414839de1d63bc818fe24e2f8468f53ec4441fcb73dc5f28ceb2063ec1b4b711d41c3bcf71ae1cc5d9210a51423fa2e304ef16e35c2944f0ef3d4838770ef39c3bcf707f3843bd2708d1622546f48c17c3f91724e41c37a168b90d1154446a8f51f640c1f640c88a3a938fd0a9414445011170be3bd1909112a40d210991522943b8852069285089142cbf08d12a1ce4c8a314a3544052711740c28c4c9ea2227d84a92347445c449d618c4744aa1624683a1e1f62148190f01347440d051fa10a40c73a0e052204828910e63f43192123a888475273bc24a839270f62dc8a9031ac23a528a142c22c428a121626d230a91362847711107b284918818691428e8919361dd1b33c2944d87e93212a7290720a48449c5089928cff)
(br 114
(k 8 21 0x44452895444828dd47c489070eb3bc1f4758ed19a3f448a3620647d0f0db1d29384a986136234488893d44346e9053ec12a829721423d48582851149d0111148c2a44d86787495a468ed1e609a2e46e8f12225082e4a142c3b4a3054a4640cfb11215a28c5f8db3fc28477a0e1f21bc5f8a14041e46889b1522341dca10a1245054544444d84da462f42a4b10f92242a4e907d1525c8588ad3fc255010fb28c3e4889e2928588ad1f63642549b0913448087d86f28d2111f14243c4592524e23e214a907d1524d88092207d9aa9390525519)
(br 123
(k 7 21 0xdb2062791a0ca1f85f0a51fc2a4f511d49c47d190ad0f2778ff04aa1a12a2451d1ea4448a9920ca3bc7f8549f611d230b115226c749e21361f4548b114a3fc33a1e15249c448ff1621f6568952468b83c84294a1450105292236c5489b39c2f44647908e2141fcfb06547c26d0f1ea7586d86da323a47f90f1ce3240fa5e8ad45c1f4fb28c144414791e646c918fb20e1e6878f11dc28c4d8428f329487887a021363f84a9d645c454298452b4dd)
(br 141
(k 9 19 0x1169392512145c278938ad1ccc11fa2324882847f41c3d4a30eb14645ccd08b91149c788f30bf3345c8f52ec3744a8a11f24841f84f0de2e47985f8ad0ce3ccb73644447a89b1e629426cbd0ee2e451848a3a87a2e4046d90d12a17c2544889b4841a4429162468c9250a117a43cb910f1dc2fc569b215a519ae1422dc5689119a42c2b45097e81888876a321728a84aa4249c61842ca30671cc4a9032dc4145fa4a1227d8378fb26c26d0f10b41d1f0398671d21fc4d88b3c49182348191636c8799a1ae284a333c4443b5190f545c918cd0530d68a8488d918c3651d0a315a9089191d49429419ccd23a41c3552126cef05890a192464a107c8c26c9010b94443b446a061422a4809213d426c5094614a7d82851522228c90a2e2162848f9113ac47c770f52223cd0f0c91623bc79a4e1623644d83da063d422a889421dd1d1271420de3ed0321e30c3b8768b124e8f99e0bf3d4428d922248c42d1d08112a2c527314c7)
(br 144
(k 8 18 0xcf1e4b920e324ad1111e5250a30f22a4b708b3fc26456905152468708a339c21a8890b1922049198e06611c8786f3ad2323a26c519051ea3342646f1fe2b45f11715a2347f8db0d515a4d8cd09b2a4414a30a9464ef07a91f2b4dd056a4a16e488a31525884c86191717c46877952182798b11fe374bf0d51462fc6e8ff23a8083748520219a5e8d90673ac2350323e4a86289b1522c4798dd0b1474668953c422456891162152468ff1e641c8b83c946404fb)
(br 140
(k 7 17 0x8a8fb2e52716223e3fc990c148c28c3fc679725086795206f40c950ed0de28c8a8a91d21fcf10a1111254798fd13240cbf03e90128c39ca917e0de8f84592a132918be1423fc4c91723e7586790117e4885886793241c918910890fa5f8950eb2a525050a4e19219c5b8792a449c329460f2799de1321fe1bca30cd4747684ca3e2164888b9b63bc5484592a1322548f8f32fd0f)
(br 134
(k 7 15 0x1321d65489b0dd1925189394239c798588a3136284549e224e3c4b7102928dd1b612291831a22284fd0759322b447c9b0f5102518db43c3f49284da1e2a48d0670a922c6d893a1e1cc22c609d62ec1b51d2541d69390f125334142668f516e519fe10b4741f5271ae0f69290f0a12a44148d0a91dc5f8929d224e1f50140c16e468ef0de1e4508668bd40428c5f88d37419a569fe1366d82e8bd15a1b49388d32515)
(k 9 19 0x829d2549f241420666a1630c799071b6928f52460fe49c244c747423a748489462a4778748a33048f8dd1ea8786392728c488c90e61422450310a21e4a887a4618c589823a5110a323e0f922d1d1de2a460830d1d17c6e84884593226c5483c9469283f85c91619c3c851922215110b115a1368e85889b2348283f91f2847d845946639fa13615a5d83e4bf1d24146d8732064c83bcad2224884587912252870952182214488a92840f43c8a11ba3eca309115228c28ca10a9294cd4543e477851a0a42c8383f51f10a24445a2230c4444da4e09b3050f045a4e1427e90f1228e847c790dd2848884da4e15a49c8b08b3fd150dd0dd1922c8631520c62fc6e982216638488f930c2951711728c444890491522946e9a2929d60bf4444451f11f3547492319a3d447d050529423745f8379ea0ce7383c9de17e7da2a09a354828d7186255070669153ac938790f93747e86a9ce19a1ecd707d23e2a44a8eb4142a44897e24e749234941e4568910ef22a91848a4a36c4444da4e2951d0828e94942646a89544422d2303f8f28a849c56a227586a9ea24a4747308b12a294dd43cd9051a2e47c798c3045a3e888d10a112a7c8cd11f37447cfd08b1fa9384d83c94a1ba50a2a1861ec348f910a44449cdd0cd2547688ba062c41f4e74942c42c431a4e26c5284887f18250817a061621ec7d4740f2528cd22a0fa7e88508512a888c309b14a2c454a1e0fe7984289541c7a9ae7885490b22248c25474a4e14a8a8851221d22547da061422a45297e10a678678ef28c3044c8b71e23cc6a8a337426c508a33fc1469387f8f3454608818a141c19d230c1474284951231f44299a1e233c6b8518a939c8383e9422145f9fa22e0de518a912248c6e8a510b3ac5f89543d01))))))))))
(br 120
(br 144
(k 8 27 0x5a87107f224364668771ba2f43f8e72065285290a339f66c8f71e633c3c85ca363fc2151d0c93bc7e8cd1a60f51a5270fb394224d70d135439c79a0618a2250b26c32433c8930c3851915e1761124451f202354698518d34148c9171f217a2945aa2a206859320852647d8b518649c728af2441f68d85f24a2dc6a9522223cc41c5fa2e09217c7c9324147f88c9071f4224708a94744443d8d51f29292a23e2544d8910792a42ecff19a0de698f71f628cb1)
(br 140
(k 8 19 0x2d41f4953542883e89518a44ced434a1254368cd1fa39c7a96212a1fa508519625e8358ed1627c83c8b111235c738f538419c898f91131b2458791c21fa588894742c48e9111423e4850b10b112a6a9110b1474708f94940f26a8a322a3e47390d1ea3845e95e3690322e114508951f2434748768bb2f42547f96222636cb9095384494619a219e49c5f9252d49903094212a6c8af146454ef0519b62dc7c8578c52f447d0f1fa21e4c8e123a19e43c778bf49423e7696219e4045891523e9392215e2447f8e710a43c5a8578fa051254ef0a347c2c48b1f27b87686c92a3a49388518a3042646d0fa0f27e90d2061da3784a8852dca9)
(br 147
(k 8 25 0x12a81a0244c3686786d22440cc70679122b84a8a51222022650d16a40c6b10323e384f3095112294e511d02999e928a31fa588394b51c25e848857a021f4899861467d8678e720e224a910123a34c8287f8d63ecd10951fe1ad1708e9052848b8950fd2c42dc89107244518419528588084d0ae344858b11ca4948b9ba112494618fb36c1f4528a91fe0be4a84895e30cf702999e474404bf2261948f8359ea3ec3090f22e7782249517a244728ef1ce30c688a5152628869111a20a640d1d0692bc28cbd1251124a8fb21e6c833ccb1a6162759170891f42c51d0893fc2a450867a3a6885f8cf30c2551311d3ec20e619172263ec758ff43c4744a8a53bc3944a9e61322a4db11d20a0e6698a10aa3cc3c8fb3642449291f1165781e4913dc2c44488b14a21e488cb1e63f41a4af42d150c51122c4548449a221e11229a1636c818fb07936422c518c733c33c2f9070a947cf70a93bc9b)
(br 119
(k 7 17 0x184678571946088281c8ca2986b09514a2a4618411fc14c14d1d40446c1ad010fa44c888610a91426c97e15e28c5498a0d623a494bf18a8782a45198a4042ba2e15228c3e83c8a67b81849903e97e52a2a1ca4546787d20643c8d8a308b18645d1120a0e73641e4c519e455250a53850706c9421f44c90522228c549ea12547c1f48694a1825c8e71ba3d49b)
(br 127
(k 7 18 0x11646c898992bc3dc8994a26c46ca111b0952bd090a13d447c509fa20617a80a1e22e0fe8f84d96229443c9509b16e42ce90f53dc62a22136146448b1222254254af0f240c5283c8c716250a4a24a22c44c449420f6528e72163dc4da2a14a284d112514a2545e8a122a828309031ee1a235841ccf4948b8c5214089494990cd1a6528af0d322c7a8d106d26d1d)
(br 135
(k 7 17 0x62a0a5c8d11423d4424e90a52247e88d91f404284529b625428c509051d21422948b8c52f42c8e512a36481a221523ec8887941c2842847aa362c46ca1a1aa17e1e475932394548dd0492945883ca221e639c54a129283945496e3147e92214a244928bb1ce2d445847d051f2898f511f16239ca11251626084c9e68a84d8528b51f2548bd0c72846e8688a918c2f4428fb14a8a85492a1364547d0a93d51d)
(br 143
(k 8 25 0x3147285b9f242c3b4728fb12a24462a222944451310d3d445d01111424444589ba0be3ec7b9b64142c4991520ee489113ac828b90a135c35c7922629422cb70f920a678848a93ec6d8509e63dd150c71ae39cd51111963ac838db1e63dc7d90b1aa70820c5f1f6216638c10b741ccd11740c284758549623344a8bb1f62147388491529419c889221527b87906f40d1d0548509d645c7d97e32c3ecc70a540c1112945497e6b8528a114667854a0e152294d10889f641c6b8bf24422a3ecbf20e31c950b717e31c488c520e8284c8a31aa36ce70a33dd250631070de85822d1d2363887698a122708519fa1467d852906578738739d64345c8db1ee31c474b711d334494e111d33c4948e9ae41c3b43691d42431cf51a22c49b)
(k 9 23 0x1ce45c4348888688da2622c3c87d45412a8aa123d47e850a02374668d62c46c8cd1862f46890b1ce0ee31c0f8910968b8589f212a44903474bf09e6b8c717a18e5b8214bf18e898f51a24046d85b86b97e8b8c311739c1246688b1f22f4658a341c2268ea0618e39c6d90b176889091bc11d46cbf117454708e70be13c6c9073cc47444c285072fc528dd1131f45d9010d70ed41d1b06f1427984a87397e2ec79a2e20e20e758d71ce3ccd906b17639cdb07287592a3ccbf0f28883785d8f31865fa06928254bf1962242fd0b1e636c5b9f60a540c348c71a24549285f8f922e41ca112520e888404a118a454858d14242a4f50a132c17e839b23f83f9151862dc8883fa2e4747992510639cf711b0f3454639090953e4698849ee0c34345e8d51fa1f469907444688869b61867d8848cd42c738e108514a264508911964043e83fa1639c688fd47441883a0621a42417d1b0a140c40c7d05f36c7e9071c210d364428cb3ec24481a221428aa4a1227a99e2061a6838e71e61962545c9011ce42441a1621662889103474214fb0a51067b8fd10b384244508a312a1f6448f718642d171173d4164294619ca434244bb44caf))))))))
(br 106
(br 88
(k 6 12 0x8b24e1cc519fa264928fb1843f46d0eb1c23c8528a31ea8489390512a2b47691b21e7284a83fc6f1f6518a147c47ca90a31d62b4528cb1192847a8a933433c474e91e6222738798fb1fa5f8eb09547c85)
(br 118
(k 7 20 0x136294888a30452847e88d90226428c7d10914228c739960a3444d711b3ec295011110e928c6d8bf1ce8688b8a134417d1306c911202334a513615217c6c9420be4c87d47422c5189b0452847587c85f2644747d4644648484090128c374509821467e8518a143c46d110869528e86e89511a5786888b90b1fe5191d40c284bf0af2651f09514a1462f85291d31c2545299a14a7d88e846a16284a949446c3e48b0a1394284a907f344ad)
(br 108
(k 8 17 0x4d91f17e33c7388f8a322426cad15e242494938af15a4c8928a33ec2648b12743c20e7490b0af3cc9084d9f224e7d8eb069a4e708208e12425692a13649c5690b1a620c8796e0c71bc7087099e0ce8f8b506f39c6d85699215a9084a95e548578a923628c5b84a9b61528588da3a39c2a43d9162163e45693213628cf309943c3cc4d8a349cef1092421b48589095a40443d110cd4742545695e528578831252323f47d17e294294418fd3342942950b24a8e83ca1e19a2948e90f2b4a1)
(k 9 29 0x1111e609a1ce9384d3ec838f51a28b8eb0fa3fc6091f04d4748991924a0a34444a8c212a14a8e9e609924e26a0a23a6d91b2ec424639111ce1dc7a849470a124642b4549ca4742a4fd47c890308eb1e645c6d8359ce5d9051869083f8dd1c25b87d8519b63d42b44847e9091ae3ac9b07b2a47a8409461466d9761022a44a8db1468c8568a939c13c2a4bb1d643c5191b2240de549a63a87d9de0fd1fe359212220d67c8f51d620c898fb17628c21e20ca106b254528a3184284f31b619643c6b84c8a31ca7f8bd10f28446c8ca3e2fc890611251ca449ce1c2184ef0951423aa16242142294548ef1f6142818c71847e84a9e61f4295091360c2484899464143e47f8f521239c829111de1dc4d0f90831ce90865a0a1528790b1fa23228d111f61427a8508ee424750899464485483095e40c5184d1128f8458a51422644d87e91234d1d0f91113a4728509123ec184ef089474184af0a13cd1b030a320c28e877a220c2134e50250c21d4519c20c24143a8a33fc264fd0ad1427a851a121a64648911309a4d82f4d30c290a4e16a094708a91ca1c2448779f20ea6e8269e60da0da449d21de8da4a6784c84a8e71c23d47784d9193344c8fd18210a7292149c2e493885132224a311f0fe28c2242151b34c434e50793f41fccd21e50819cb511628c224e519a52a022421e4429090d12bc26c779822424c88b91f18e3245788999e14a7990528c2bc51a16212448308a50c12bc43c9086d1a2224a306d1826981b4a514684a4a0f62242249b2163f44c8708c125428c3a8fd3cc28c858d12bc61a4e0894748b90b1d63e4a90af146112548f32b4c5))))
(br 127
(br 87
(k 7 20 0x708c915a1de5085f90126428c509b645c2b45086d4643042fc6d9422b4459f222e2f4768f3254284830a515a224e70891c220cf718a0fa22c3bca31c216a45c3c94a22a33c9918a8887c8c11ce3847b8fd1b62244c8768ef28c36c954244444a8728c21fc448eb1ee314e90e921639c568ed2ec294608991e6132458f547415a4483f8ed28c459233ec2b521)
(br 147
(k 8 20 0x2121e66086e862982778509fa18a7384a9ee1de3dc7a8ad33417a3f87b9ce1ee6d8739de2b48591728c28c4d8509de45c8d8951e61fcc70e70dd42c8f8679de45c5ba06808a112a2c48e85190620e6284a9ee17e528679b62b44045a9320c2819d216a334568229467d86087398e1ce4c8db0b1334314ad1f6116528f73441e4608f712a0e6254818f52d44588490326442cfd15a7084489b16245c708bd23622c568848f72547a9761ee1f4a1136294b50a31428d8529c20be4546f0a112a8b8519321627d85089922c10a3783788e15c879e614222d0b0a31365d85087d9166887e8cd22a4048585089922c5d92131c0da8d906116819d614233c708fb10b28c6287384c8da4d8519ee20e5d8818a1254d30951622945084d9b614292852a421627a84d9f61427e8e11252f4e5)
(br 129
(k 7 17 0x294750fe2b44688306b2844c83f9462361ca518ad2ec47c5d85723a2644186b3cc1f4568a511f2646685290228415a6e8a11cc284833b42b48c9212541ec454a11322ec2eca31152b4e709908d9461e4a12426785188d936284528570da2544c9d21361e65291322242c8e91b15a254699171067b82b89914a4844d8950da47509)
(k 9 22 0x428428fe1ca308c543c838ef1c241484822c588e713c8083d10a6080ea6084f2163ec6da1e8a84d84d96a2844c9fa1322848e92111633c3f8e11f629473042a1e2b443ca1116384cd09b1134544551b1623348288d89b2b449509115236334399420850e6509ca07e214508cb19a4a84d8cf1ce494798b1484264e10990f24198e16246c879151c2394385011152243850b08d83e43c1d8c70f51cc1fc6b9b61ea8c8ef1c26784043f99e3ec8591916245ce908d8da32c7c90d21e3945e9da0c23b444885a1e739461962c49192520236c5b8f5236076234848c523a1f49b08d2b447c4291121e1443cc8d1ce2f46590b19236c8494614a28c5a8e744c2c45192345c28c528e6162224833dc878a145428517162314255012545089b112314588fb46c294f71251ce2f50b0991428c84aa3a146908459090d612a8d84a9ee0e68e851a423f43c9960e6202255150d63dd110ad0a10ea8a8739462127b8fb0ad2948e92111523a4d89547c1ac448f716247477845a1614a9091111126d0d08b08b2944d9a218a4543147310b1248690a14a13428cbd21a1a4658fe7588c88920a33c418e521644c33c08a2b9132851b18a2547b84a8a31363443587f1131b4254c50e110685873a0e3dc254688ed19a52a4a14a3346d8f712a3f4828f523626d1d0e71462952108d11519e4c8518ed294908c51ee202264779362020b439a0e20285a46698528399962142951f0a544c7e87a9ee1072948b0a543c295171822f42151b0c12c42c49291a07e1a44292a1622f44a8a51c2568658551ee2f48d856a3e1f27688d9ea3ac20d0512339ca30a510a3d48f91b36cbb))))
(br 141
(br 87
(k 7 17 0x7c913374f733c1d248cf731c1d26c9962fc2f43a4cf3ec3a47b91f1ea4747c8a540c294234f91922f4d30f71a68b85091714a2648f9de1ea34c5ea1609e454328853ac30c4a88d3cc264468639921d2658cf02e37442cf50fb18e618bd22622a7584a9e612a8f9da938b917642c798f723a2544c8349223ac5283c94647c7a887a426d8648ad14223e528bd03d28c184458a13b4cd)
(br 103
(k 8 20 0x6524242c444e923a20a40cd90e5404234698c5102334ed0e5206202748a32126b84c89b1da34c939031967e8255032167c872844a161226c9011da8f85283647d17e4d8b12021ec8188b0b12448480588d47cfb1111d232c47485146065214889ae19689851a062066e8569b21dcf709b12a40c104a108d47c3b8568a14741f6289b211a518468de7988c93228c52a224844446b2021f28a86f05f49444456a4621285831c991272845285095a8e83148d17e2b48c8810ca5e831ca11b24d83780b47cef0e90773940ed230509d28e8328e5364324728571867c835cbd14247c818993b41328e92313677a0e06f3348989515215a5288b0890ca6b85491928418c3e5192424884d8ad17e9187483b09b2e4448299422451d07941c31ca343c4448692523a4147e90124210a748929ca15a7c885899374224a30891bc2fd091cc14a8089123a4444645194214a2a451909484db)
(br 119
(k 8 21 0xb91f21da4c86694215a1ca8399626c454f512315a819131230a92844c850a2e0cd2850b1ee314244909ea1461fc7b9134448d24e13628c294ad3cc0f652a3e7c9367992524244417c6b1d634c5c8508c61cc8e9070a91361e4568dd18e2e5230918d247c799021da1fd17054a3a444c50a53dcc910b09b1ac42ca12063ec1ad230858ea1acf31d645c628264519b23ec8c8911727c88c8ad13618c3f46547c264509961b23148b8750d68883988b1523342f865474b70a30cd2944889910b4541423e44522a4d83c9021ee4546c9132329388c8a313618a1bc651029184d9f61061f48e95a07545c918652169297a0d9242529271220734748f942142888f707b11a42c7c87328cdb)
(br 95
(k 8 18 0x1ba364f50ae40c7e8c30c91fa6388a87f1122c4649011b26b98e4247e90b18a40c3386399a43c424b517636cf303b1ae3650707c9b27d8338509b640c2dc649f61861426d8c51f61d88a8b10767987c8db34c324c739442c5d8a924e40c4c8c71e62b422c6390f284404628812946985285736c124b13a42c44284494216a6c86ca421327a88481f36c1851f08f9362651101f434444770991362945709920ceb0db22245c9190d1a612a21e699f235c47c50a0e3d42b5050a540c7e8938913ec73)
(k 9 24 0x6990f10d09232c698733ac3ac2790b0de1ec488c31ea32c8692715a6c8698eb15a7689383b89b294568a91222022e4953941e693a060fe0ca698811ea15a6589b0fd3ccfb06b0fe2543648582b43cdb043c7336c7d84899640c18cd345c1160be5189514a7982f86321e334519b61b242ccb47c07334c7f21e0a12dc8b90b3ac1e47d9b21426582dce50670fe7583f9f61a6878de0de334879860950de43ceb2062ec30cf909b3ec82a3e23228c8a8c323e2544c86f36d0705288593644c889ca48c8e9170a916e28c4c8c91762c4f51091ea838468c31b24544c88396220c10248c4497a878c93a43f85d1020fc7e85f15a1bd1510b46444d1f0a31428382c47f47447d2507f26c17c4c8b118641c2a4b72262845691d43ced07e8fe0668f86f1067982dca3132294358890a942c2951512a6d85089b146818508a31360f236c5e8ed21617d0f12a2950104aa3e1fc2386f0e6216418d30a30762845688921a1cd0f3acd707c9f6206828990fb3645887c92330c3ed1d0fb44c2844c9fa1f67a88fa22132658d71010c91fc41864a3e31447cb13ac40c758fb13274848c528fe3e4d307d96e30c758e5196212918379a63d44c8d73b42dc152618fe47c6989942c1ca528a11b2404418eb1467987583f8ad374848831960fe7a86e8eb212378759d22161fcd707f3cd170549ae3a445cfb23e1026e86b12a0d63cce51a68798e0ad09e468568d72442b4d90f53742b42fa4e2c48382f80b22e32c7d91120e4a90105f16e45c7994636c2a4568a523a3d4888239b635c7f0a91461861fc5f0ee3cc818d94940fa468dd20e3646b9170fe4d84a84a8be20c52911136494eb04695a2a436ca50a349c9287993615a6ea3e14a1b24a8618fe36c464d720e26d231012223a4294d922e3741f4770ad3d42b523056a1648cbd09b14a758db11128c2dc6d8a914a2451f43cf7)))))
(br 121
(k 9 25 0x2ec28c368849fa0dc2184f0ce3b40ec7f22a22d0d1250650a547d0d22e0ca4a8429152421fc4343b1b2169d614624847c364b728cb905c8e520e3641d97611d434650bb454848c333c0ec3281d9720769181d87e19c759170852221945f1111fc48c52a3e11f2e4490ad14a73852a0220cf703f8469462b450a1a3ec5704d9ee3f42187f21221a3347e8fb07e1f63f86f1c2519021762124c8cd1b23941fca512a12a7585088d08d17e4c91d1ae0fe8b83048b2b51509294a7b84589922a1fd2103499e364a30953ec4845190663890852a12454519de0810c23387c90a0ce868918a513c1e4c70a52ec26c3649914a31d2109915a2847291616a31c5d8cd1a2768918f92423bc738d128c146204150c6394249ba0a31ba738ef1da8b88a85099a2141b9170862ec6e97e1462043bca51b2254509b610d2dc8c81f092758688a11024447f43c2d41ae9197210c738bb1ee15a2424c98e1426785289b2042345689b04d2942d4ed12a8684691f0cf2844aa321162945089522e3e48c89909915a4651d43c2645089b2fc1b48308121a4847791f28c31c179191963f8434a11462b83f8f71b220c294cd17628d0710d0ee31c519113ac254508ad146294419ca818a2264448fb16208b48c7d8ae18e2484a8c11863847d8b11942b44a9761322947a9b20da418dd10914a8586389523226d030571763b8db09545c3647794614a2541fc531361dc448491ea808678c717622c708469de364858a11ca2c47d88e8532943bca308d254b905888b08b26c50877946394b90ae2543fa3e18e1bc8f90f3ac234529173dc1fd0749c3244448b08332c254519b2132778679ca1966e84c9ce3ec324bb0993ac908409c214228cdb0953b4af)
(br 116
(br 92
(k 8 20 0x20615e26d131233bc64a4a24a808830ea8b891a1210a4245085095e3647ea3a1ee2bd1110321644c7d860a0210226d091fa9385d90324e4c83285091a07b1d47b86d8922dc5d9362650f0929362644744d8951b232877041405210db13214c3b8f721e8a83b8928ca5282843289b4743f5250a31a414d150ee265051251f6414649130ee424529ca1b214a8a9012264949085d9321323b9ae0ef4048790521613224a4d8a90f23f4308a61ce5d81ca4220a3b8e50774546c8a54342a42844293628c57884a2222246857863264f5109115214368fd146394b1)
(br 134
(k 8 25 0x10a49d232323043b4a11ee1da518508f52a43e48b95e1231847697a17a264d90a31362a47682d4941924da42152284cd07b1062ec4d95a11610a4d8af1428886c8a920e1765691722208a85816a2a3dc890509da1da46a120cd2a42b4993841944686d10a32c888dd2c44643490f03b2843b5031b20e65e885a4241457890a222221fce125440c90885142384738b122232ca503fa2a3048c85e8a51de214a30f20de5484d9a62327087095e44421644915484264508d71ea334518a91ba6c9020fe2a43043d0a915a29485a4e15a6c86c8da0d22846c877334364888b1214334448a918215a6c8c74851d05d0892d432c6d17a1124a8549ca09518c72a1e2941a431cbf21501)
(k 9 21 0xcd0b23641b46ca3a3b41e5110bb2c50f1b63ac839b63ac658ef45432d1311117a3b4779b22ec3d5050839b648c778d333c454249051de384e70ad12a22c938a31ce7d8838671de444908e51163b4508c31ce8588585f8ea445030a11626e8474d91ce3d48890b35c7310f1031f25fa021ce44c858fb15c3f48b8b111322e2c46990143c34ced11122628457a1211a45c50a0a10634c5d9ea12a35ccb0710f90d69284d0f620c6e84da0232c8985089b41422cad04c88b48c659767383f84a8de2fc579d60991429288a9ea1b28c83aa4228c5784a89b1fc2fc57a028183d8829363e4459151961522064d8ad3b4454af099116628899d61322d5011467784a85b952224588cb15e39c48ca309545cfb31c31c5886c94618e5688b20e44422ca509511a4d8658fb22248c39907226364579da0a51cd0b0af40c2c4444fb22e3f87091723a20c58a4a1091ba45c918e640d2709b14612a6c8bd15e32c93917216779ee0fe43c1b2878ce1e460833a2630c8b8618cf1da7b8678bf4243dccb1091962f4af0d13ec39c484f72121ce379171ae1fc39cbf06b1364642f8bf1ae2ec4ca1e1a6938cb15e12a7d98e1ce2fc578e140c4548c89b1f636c859133bc81)))
(br 131
(k 9 25 0x1924246699e30c2487684aa124848191335c434fd18a49c0f222c4885095226c5199e314249de0f507b3bd0d14a0ef3b51d0ed4443b48e8f52223f4cb20a21a619b2045a1a334ed0923f45a9a219e2a44c8bd364214fd1a22948c8569da30d0d09240cf90518af212888a51ae26c5888692719229458a0a084952869031623044d8af19a314ed17a3e41cd133943bc1fc39a4e28c7a8491f245c7687c8f52ecdb06c8ca44c248731194741cc1e50d4841ccb11193b41ac8f87f15e44c5da2211d1da86873222848528c3162124329131fa45886936758688ed23a1de23a3b4828f51063f4cf1861966b8284ef3650d0fd23a30c8c9211ca40cf908b3ac284db0e51164a8628ad44c5708186c8a948c75a1a2dc4a8db10d12a328490951ccd30ef10d40c5a83a9d621a338568b50e63f8b11463d43448b1110ca3f48e8ad1ea4645a9230e6938c504c8c93ac8191916a769c210d40c7586518234c8784907621a3f4678ed0f6474778e61464d86c9190e647c8b10d2bc4346c8ad0e6464bb073314e70af1ca194434678e60e66984a9b61242545718610d394bb10d39c4546c8b10e61242b8c323e7584a91614a254458af186768869367d83d4668869d6578a30a635c1cc578a514630c248ce15e7e8b70650eb21a399111f23f4908af1767288e88e8e6194618d71ea4583388b15c3ac448a90e636c7aa4e0952946b8a91ea69845936858488952122c4548a50ae242248a310d0cc1462a50d3b42348489514a1948ca4a12a494b510b2bc9189b0a914a28c4487d15e30c4d8951c240cf90711522c46c8e11f64583bc7310d0ca4a8af13648d0f2267b86783691d1cd01)
(br 119
(k 9 25 0x40c888888ae24a56854a0a2dc8a8848e11f215e28d11065484104dd07d8ca2347c9fa0a54445306541414d152e4194eb104328ad0e140c8482986515a888f711543c2b51f07c9112b4709090a6928364cb0ea15a45a4215a454329d60ca2b5130e515a41432d21222518548a512a494fb056a2a2bc8789924a18c5187b42cc70928a6104494ad0a51fc494e10ad0729082995e08214c611d61b2116678d321e1a6908f715e1da3f90b1f2328548990a616e568a51723ad150508ca4845c8a33340f67c85314684a1a073484298578ca1f24251521a15e7b886a4a0e6888568c549c2b41ecb91fc2e4a345c1fa8888a90d2b457856a26082849020f611a7e92108b242568329272064546c8532422b4cb0938ca3f4298ad1b236d110cb2bc194208ad11a70a3a15a15a43c829092166381d5151da15c49c650fe324254d922e888db1152222b42b50b2128686c8ad22a314731fa0631cc8596e116206398818fe15c698f933c12a2450d3ec4846c8d3212444579025f85082998216e4c8e721632c14a2bcbf44431cfd146808869110a33e48b91d11123a36c8b9fa1468484749915a8a8889d61466586386795a2652105c9467b8508a34044748b9232bc31c28c63a421168e83783d45428caf20424451839927264d93d4284548a322643c3983f44531c3a88d1ce36c1ec3843f9172b4368d322243c7e925226768508768d32544088d3242545197a18e578568a908128c5ea0a21a0564a88d15e8e831cad24a32c888af3e406b444898fd1b2508951c21ce4447090528c1d46791a5ca321821423843dcc131c2842d0328fe6488a9a618e7581f22847a90f1d4c71d636c328f709a1d851a120fe8083d8ad15c2850b0508bf1c243cc71ee3ac7d8e70ae28c699b215a15a5191120415a3046c98e28c6da4e1ca28c5e8b71ee42c648cf20239c6c9032e49b)
(br 115
(k 9 25 0x808859051054548b8f924635c730be1051cd0905789222c679194442bc828fd34c2a51d0a315e9090306b20a40c650af30c3f424865222588518ad26c344399b21f26e96a898ad1133d41a4fb09b17cc90d90c92b44b1620ba4250510932c32c234a308d18a5694a14640c52a1624e264294af1ea3f45884595a28d111111132b43f4cb46449c7e9092262fc57a021221745686c901176494c919624e5290b20a8e8468a90fd2643aca1196414808568964182c4eb1163ec658568692ec2c46c88b8862ed270a11ac28457a16152285050a3132678de0a91467a87aa1215e80880a3214a928568d94742bcc3054a325885a9367687e876a1242c618fb1094042b5130671168e81ea420a63ed270fb40c364d311f30422c2f8ad3dc4041695e9198e18e18e8c9251323641bca30bf40c28c568fd2bc17e6490b2022bc8c90a1da2b4428991fa7c8458a3232608639621fa3d4528ed10a8483e4819460ce4c90910a67863867a123f4cb0990ed0de518cb34c244518d910a2c47e8c34448104d8ad2042847e89b15a1123b4a311a146264468f62164042589b48c28c5691615a22c4c9032ecc71b618e2b4b11d68788e9111fa13218e7e8b143c43c2f06d0fc3b44689e19e5e88e8bd1fa908428fd1466e86789b0ce7d8518a9112364279820ce708428339322948788e95226c5f0732122a4518878ce3847d8de21e17ce50638378ce4c83d9520f65289091728c28d1109924a28451a1e2c42ec368e526d1f1010fb28c708992423e45495e5c8508991171012847d8f92225184c98624e2144c8a51226588a96218626c51a420e528d0511123e43c708879326c8848f91b20ae519161422944c97e1621a6518519324846b851a0609e35c819221325f9fa0ce1425195a102264488610664848585689914a9288b2bd0d)
(br 134
(br 87
(k 6 13 0x1023748188d192264728a50f93ac11a729091f234c759173840892b4659c230cfb0a3132234f51172163f4938cd2323844697a24a202508cd1f643c7b8a512a28cdb)
(k 9 22 0x3ac768668d10eb384385231fa3e43acf531c3ac70a161522b49389517a6c831c6499607931ceb394206638509962d472a261861da5a8f511140c324b70f51369184da321362a475a1620a4688335c26c659031031ae638c30a51ae758638eb49c40c7592a6e8758d71766d864893a022ec588891ea202708bd07f3b46d8d93ed033f4c70fd2a4668569b228c19d0b24e08d146819ca1ca4284142b4519ca20d031368f842cd93e448419ced1fa42c728a3136898768a514626c7c895404264568a31367a84d8a912a28c819ae14612a939b667835c7f1270d60fe898ed20236c368fd17c8c86f0f51c23b47d882a223f48c99e0b72950305f3acd30589d624e4a8cf1da24e495030954043b4d70429d6528830cf20a3d430d111c23b51f11f3e4284529b6182364698d71f62f43f5031424044045091621449c4886118624e459034451309908b4447c8eb20212222cfd1b634c22c3296e8582149514a18e4c903374bf0bd0993b47d8ad09b1323ec2ecad1ba3acf90dd2943e4b10fd42448d210b90670f6768db4642dc5687b1ea374588e51f224a908994143b4508ad28c1b2568db0ed4947586b98215a5d8610512251d43c3ac668c11921ae618dd1273843b4db0a324e43d0108b2fc3f42f4e11ea3246e8db21e5d8459f61d62c4768a31c21461067a9ae43cc70589d636c7d8588379d63d4c732c32c454c715246431ca30db49c5fa160d642c2f8768a11fc32cbb0b710a5f9a68b87a8ad0a532c3b4a30cb3f44244696e1ae889270568a5136818911ea2c4878853943ec2f851a0a19e2945e8f92d4234ed1120d72347f42c2445190124e43c2a4b734c49c488a3106424d90a945c21e698b51067583c86511a2d4898549861b2878eb22e8f84244294622e47c9b125254db0a522e20a5190321624432c95374f7))
(br 92
(k 9 18 0x2dc414f70cf4748888e98616e28cbd0cd17a7d86594a1467e8f5182508f71f62448f8fd0cf2bc444a306b18a4c86c8cf16e3dca50fd1253dcb1374294888929363f41fca30a92bc42c8b9132643dc518fd2c43dc818a9254e10529f61f65e86ca0644c618618a51f27b89191f2066483f96215228c6086f05d1fc7e9c222643c5e95e7286386710b47c72832d1f1a23745e9172bc22a28c7e98e22c28caf3ec1ec2bc991461163748496e19e6c8e543c47c5798221e33c7d9860fb15e678c11ca30d130b710612a658c11fa28c28cdd0a3324f73b432c47ca30cb1463d4668bb214888828ed09b1467b88f9f210a1fc5e9111967d8770a923e708518a90e647c27a1614649c4c8a13d4b7111111216394a31422644a95e21e3dc858769271c23ec65a4a1428889933c33c7c8fb15e3d4658e544cdb0fd0a9146708cd0e536c38482a1614a879090773745888e8dd22a3f433c8f9172069287ea227c82c4c721e1167e85d93228c45445a22768468cb11328c488953dcd7)
(br 64
(k 8 19 0x1da3846986d8ed43c618709ba1ba23e6c86ea121467088e9ae30c4450110f464578569da2dcf710f3f443c7b9ea1da3e47a91924e1b665a2e1c23dd13424e12b4698a322a43c2bcd911136c6e85690a49c34cb717e44c618f51fa7d86e8f71da3850307e9860c940c8790b1862945b9b21b2658c50529ae6987c99e1173e49290920a40426cfd37433422cd71962948e90b1ea45c5884d8952dc42cc315e7b840c7a9964947b8449fa254e10af11740c7b91f2321468788499e2c430cf53b428c768fd3ecc7)
(br 99
(k 9 21 0x819132461bc4588194242c5f9f21823f5051961ea698648a53ec2a44d83c94a7b882a4e25423421429511146494fb18220628c7c8cb16e7a8518a13f43ec28c2bd2148c8b9033dc33c9191112a45c829a61222844a8bf11a8782847d94a25448a161f62844889530c42c818c9264dd10303596e548a512a2d4474ad12542c1165b9f621210b3749118234d1108d182404848b721665843cad14632d230f70a334cb109b3f422e81932768819011ea0fe7b87ba1615e6187ea3e0fd47cb707b9463f44c91f33c588328d30a342d2711720242c7a92716e44c42cd30fe658818cb1ee4a9c21ea1467d90b0f91111a45288911a324cf09532c424ed091142418848859f6588898b123e294939c21f61ee294cb22233c5f91311143d0509124e1da5288292a24e3f485136699ca1b22947a8b11c224a2b44ca161ba15a7a8a345c264174c3117324fd0fd0ad3746190944c2c4858e11fa3d4e50ad14632c42ca51232c44948992a7b845d1106f32c26c56a163f445c9912305545c7e90b1068f9da091384769051a62945f84d9922544186f404d70f920a3f43247c909454415011051fa7088a8fd1963788a9da7c9131ea3f46182f9a23747b87ea0217e7089b0a941432d092168e8768cb0de8c8648991da34c7e8852060b4328f52bc2dcfb11d0af3247684a9c21ba6184d8a14142dcfb0a51422544da2e9286489522e42c7c8c31621bc698fb1c21f6578b74443ec5490320a45c47c57905244508f520ceb)
(k 8 19 0x40c908b1058a0a75834cd923a0fe759212dc709090c52bc679270ad16e7d89088294626447d1122e3b44443b5132bc11628d0533c33c5189922e848888a33ec44456a3a2b82bd251032b4428e52225f89091f1da4745fa0242ca52062c46490f12317e7c8c30bf36c2dc3f90f1f67587d8db21230c8199e24a30c698cb1f63ad010e13f41b48091f186464928c11fa1fa5f8cf3941ec568469960b2519031a63045b8fd0ad3748b9ee1964447e8a31328285b8f71a22223d8688ce48c454990d91c2569da1ee42c848569d63f4809ae3983dc85905124f5)))))))))))))))
(br 65
(br 122
(br 88
(k 7 19 0x19a3c44ea32394818f311933c7f83f8cf4741963cd190fa3145498e1521fc7b8994247087388e92a4642748695a3dc4c8a945422c31c951425b8708a941c274d909909d1328884e9e63fc7b8fb09d2b42347d07f30418cd520e132708c50f91fe54a4208d31c384951321fe548d9182152838d549431c798b70a93ec7b91720e0b7254549923c51b)
(br 145
(k 8 22 0xa10be3cc7e8c519e3e4e7132274608cd1c28c8f91b26f8679de2dc4644e90d1fc4645d89d2fc2164489d43c284284bb1123347d8c511a1ce4e8ad0991f637c569461328388b9071be5483d89d21e5fa421321dc4e8549de0dc6883f8ae10f274518a92027383b98222a6490706715a5ba3a22a1325d81387d28c204a90992fc2a4ef22e9288c91d09d37c3f84ea1e09d46440a421d26c884a4a2027284e8a91b2324730814548590d35c0f2518448c52a44c846919274275173fc3fc5488507b2844685e93a8182f89d16e494448ad0fe4748390301b06e37ca3192334548fb3dc9d2161bc3f8ff1de3145c8fd1b23ec3b84c96e3dc2844e88d1322546c8ef0a33dd2110105f264869111fa3a479a1e0fd2647da2e0bd28c4ca0e04c8be6b8b715a3bc838f71e68e83f8ef1522244a8bf1f63dc0c4a34944544e8d91ee3cc929be8d84a8c31022a47d8e51121e2468569c23dcaf)
(br 91
(k 7 19 0x23e454878fa928fb0da204284850a144445489116142468df07f0ff33c7b8d91da3147c84687d4448580dc7d47c44c8da0a51844d2525418250a2e21e394849212b43946985098e22c3f83f98233462a320ce1423f8851323185c899232404748db22e1328d88912a2b51d04488522cfd)
(br 94
(k 7 19 0x1468f9a2234768468c61fc51a4245c274908994644448b9fa2327788c88b1f28e83f8a31323e8338819152645190722e1867e9194947d85187f1825680d4a113a2324c84e8c61423e91d0b914228d254041de508a30a3234dd12507f2b4449c213a28cc5)
(k 9 25 0x15228c1dca10cb0d51e68d81749d3ac459050a912a1a4890a91ae13a779151b2508348a106518c628b942c2742e9fa1427d98615e1de3d83d942474928690a12b48584ea0a0de47ca333c1bc548cf0a11ec629c20a13548d8891f24945484a9c20d333c748a91fa6c870a22454384f708b13a38450a1612a8b87b86f99e275190a113a2a47e98614622a34c819052751d09d0cf354458e11e66290212a2b47f8c30630a3414a907718e414a10c306b8c66a9e215272835c811da1e25084e9a26785090545c3b4449210c242c8291121a464284e51e21468a8518ad2d4629c21a220a54a3a03d274448d51da3846297224a2a4568678d31aa449052162fc284d719a314689f2468568891160de4e8c30d708133c84942475011da27446a423948a8e10e11da888e911b494494d511111a394808e930c45c444e73f44948fa160a315c3b4bf3fc494f30a124a3a48a8f1424364495151e6404dd07d18617c6c8d10d94848b8f32023a419d2505f2e4494cf4743945a89d1d256823a519ce1dc8a88890b1fe7b9171d23850d06706710b45d1f0ee23e5f91b24a0fa3f44691548433d0311f3fc424ad08f93a2ed0d11121639ce505da4a708929e68c88191f15a30c748f319e20a8ea0e4c87e873a2a22a8390d2223dc8b9050a314239c629050fe3851f17e12a28c8490d2223f48aa360f27886183e8ed19e4c83c93a314468e10dd2b5210951427d81e49915a3351910513a2548ca3a6d87c8e508b2a44a87287f2842545091223e1da56a1a2642650508d942414818d715e142548e50ad2651911922a6d8548a122a8b8548a11323c4ef10d34422e548ad1328e84088511a47c5791d05f2644a84c9521e42bc518a14142344c8d145c15e468951fa0ca6e9c20f63fc33c811aa56a4a10a4644a83f9423e84a9191ba4543acad1ee314788d1404c9)))))
(br 114
(br 146
(k 8 17 0x5f8cf1de2ec678ca42c0bd150c72241e4d10894041743c8db35c3546391b464991f619e1c28695e32451354c9305231b63847f9210c13e448c459622d408e91a0220e7d84c8cf39c224f328c66a2a11a448af2462d42248191316a41ccf1073546b883a020da234668bd4641aced0ed364364448ed3441a4b12841ee358689461466a8631763f41cc6a8f21de41ccd24e1321d4e90d1122224839721c25f8618ff2c4a90369422c4708dd1fe2641943995236c37cf30af3f4234e70ff2f4ad)
(br 88
(k 6 19 0x3dc8e8d22446699e3ec14a264cf41c7583487f49c8788e9da0fe474ff09d1225f83487f1422b4c709946c21237a02202424e10cf13a264808e130c7381e8378d211a5691b1221da6286c9c215a374c1484474a9)
(br 128
(k 7 20 0xa119e1428c9071326aa462123748895a0a1354529051a4424888f63ac2744c8df15a6d8888528ad4642b52142c2645283f9b642c1fcbd2241328c8ad21a708918ad1221b64e97e15a294fb0470f67f886905121264709031fa4542847d8d14643451109d14643c6090337ce712114a2448a8ad3e44842650520e42c1fa528bf0e715a4ea321ce16e508e117e8682b4a11f631460a2614a28cf9052a328883d9fe40ced1191052224c8ff099454c3)
(br 125
(k 7 15 0x7685e88d3fc2b4c514a0cb1427692118a5b8578ad14a5d8568630f67b94a2841f8ad23214a778890c6184629ce112294488573cc28c5491515e1465086a95a0b7235210449428c8518a541448a162422248e91918a454db08d0c7244628ff22a6185085794a15e548c721a244d9)
(br 116
(k 7 14 0x44cd51ec48ca51861465b8bd0ea1ba4c84c8a520a4543a8bd2368883a9fa36c9921a2b4434a10fd2f46683d93a2bc6482284ca0a3e4648b724421a1c87f0ea2747e94a8c8869091fa454888db36422442c6c91526451865911274274b90b7244444bd4742f46485692228cc1)
(k 9 23 0x35c629031a20a53bc3bca11b23ac68a2237413a2a4ef474242569051e630c6891d46c1ba77a1e10b142778c548c6d84e85682b94a49c5d8eb19223a40c889321523a83a93a688db0ad22250842d1d1f210a9090946d0709920e112628a11523e46c8e11e235c6d8c94541bc484d111d1b23c4475150a54841ccdf1f212257a0e374629721520ae31c7398a2946d90b0c52bc1da4847b2842bc62a4e0d6294648990aa46c908d91ce09d4845798609936488a0a6886888d186075474990fe36cdd0a51462444484e8a51224546d9b23841eca112149c7c99e1fe0f67383d97228462a060a913233d111c23b46095a1ba15a688db18a2849091b1da3c481a12898548c51e611a6786792219e508548cf4143f49d0bb3ac474528f31ce33c4449d03ba464447393214a648458fe132708488eb196828b73dc3f44c89d20a35448cbb17a8d83152714a6d8548a51424247988e9322263cc708a50a13347b8bf16e3d84e84e9423245c87d0ca31d0509936c11463865244629da0fa30449c99085244628dd0dd08548c9d0f92bd150a508d2142149d115284798b72421428285b8b92442344e8dd2642bc3dc82952264c11b6858528d516e14a3d84499e0a22148d1ba1224c842a22304244468991ce7086a8652f42649d2b51906297614a2b46d84d13a314308e10f20de44850a2630c28c7b0a51c24c99e23a4449390320a33c738b711319e39c5b93209e31cc311d1323d9ee112146264cf32422c568a31327f91228c4c91d1ba48c3083ba3649c618ad05f3144886197213222cb70f615a5a85693a1166ba162320ca1ec7f93215a30856a122325c8569120921a44c88918a2e46b922324284e12067682846491a18c488e11e227449c285210794645b8c326515093a424745788a94630c1bc9d3650d))))))
(br 118
(br 146
(k 9 26 0x1764845792215433d031ce2426f8f71210d31ee8d8b91842065c90d0ca3a46d1071462bc619fa122222668a107b2bc6fa3224228cdd0af1721722f4a3132878368b91223342bd0321a7585285d86e94648899142688508af11a2644a8c33fc2248d8c91fe37c7c83b86b9fe2488287541c2b8e12a41b4908a115237c4489935446c618eb0c32bc5c8509ce1467b854a3a0e6648508a335428ce11be608878cd1ee5884a82b952176398dd21a19a6a8db1822c4bf06d2161dc6191d1523e43892105295e2a4519122841ec379ce1328683287b1a66a81b4f30de748dd02b10f17c578dd344294548a31ce3046e9be099354bf06f2c4d90ff1aa3cc6d9190a1146264749191b6858bd2220a9234f905515e37c890752fc43422d131764a87b8a930c28ce70d512a58a2a15e134488709522c48c8630911523e48c8cb15e3fcd10eb39c244c308789a22a738d72542a473a0a11a7e82651720a1dc67976638488739fa1aa458df1821aa5487e9c23fcad)
(br 134
(k 8 19 0x1323095a254528b922214a264518c33c40fe47cc50f31dc6b9221ee4845291917e5a85683f94a7085289141439c8912111612a8485ba363aca107095a32c3cca51ba3ac89877222414df0ad23e2845c8b112a414688a51e24e851812a42116308890b72447f8d70328be5a89d2f42748d8a50f63fc2850911347c2544c89d47470a0623e2d416a8ea061dc2751915a45c2b4a10a1224464328a52f42350543c25447c9d23a384448d505f284d906f9d61422c475a3217e78850a421ce6191311921244c9d11f0a1484ff1ae38515)
(br 130
(k 7 16 0x7d9133146d829507226264e90af152688748b91b62dc739422368087d8ef0a3404234c713a18a4a8ff22a90890901374484808a11723751f35c4e8910ca2e426450a3e1427f8fb09113a808c509d2542e4c90a937c6e84a98e3cd19)
(k 9 24 0xd52422948a8879fe0c22751d2265682695e1f611a8e8a111139c4448e9153c43c4c9115384294f915e12a3548aa265c89083346da0e47436d1f1463dc899726b88e88e9e24440e2528ad0fa9085fa2e1b2228f90aa2bc2b4528af19447475050a427f9a21130518a913225448a3a8f9112e4568699de3ec3bcc717e2f4b511f11f4242645686a9528e88499215a28454a420d74849d11d2224842a8951861462a5151723fce70f122a194618eb0e63fce111f2bc2a45189913a7b835c208b70ca3dcf10652e42a4770e6324d907fa0647c7d84597e1dcc7089a3a2bcd10a3142234589f26e884858a2a19641c57a3a14213a528a916a38457a220ea0ca529a212a7f8529fa23a274578ff12a1d4224d516a8988e8a91fa454990bd2b4e904aa361142a8fd1d61762444e8a92223344a8ad0fa0fa45c569fa424798348e715a3443b8cb474a50652bc2947507494233c33c9d0951424c8e10a11d42b4bd0211322b4798db1d23dc6ba3617a274fd15e8a84a856a2a6fa222844e8990d732c6f8951e6194578c91fe46c3744a8f10ac2642f4a13849083d8470ee2647ba2a15e7d8658a91326383e51f1425696a1321fe4e91d1162543b88909d0c633d110992c4798328952bc2b4399150fa344a13551901f52111f4748889d1c2528ff0ea1032745289515a30c27478a3e13a888a135414a8c82fa42142618c70a547431cad04d1b44a96a12a6484c8a112a274dd404444194294f11aa9091307894a3544ca3e1e2242529fa1aa3c4a91090cd484758e131c254529ce22e5c8528bb19a2a4224fd2261f468854a2239c5c86997a37d1911f17a1323cc771fa2428b83f9de11a17cc746c1228f87ea324448d8a90cf40c2a46697e0c2648549ba18e1ccb51ce8e87d91f2161228c8631ba236898f31861465e8349d2578548993fcc5))))
(br 126
(br 131
(k 7 19 0x3348d17a206449251fc8591323a464a51822bc3bcad0bd27422e5c85713a3c4a906310b234378d53ac2945691936c1d48287884ea3a528e13a40b65189d03f1b2548469160fa7784589d2bce708d1051a22b48693a61813442a2a2941f85b23223a3b90504939c475030bb2f49908b0d7274548af0fe33c5d88a8f128cff)
(br 106
(k 7 15 0x47d0948ca31162242e48d0a343c28d1d0c52bc618c108d18a5484588d3441f4304ef1a246c39d0f1e635c0ea2f4814041f5050c13649d0db0b9152519191166e88e8d12021fe8c842a2a246868f31b61ae828519721ce47d210ff34c474908d72f499)
(br 129
(k 6 14 0x29440911274bd0f63ec6484e91a3cc184408371721dc6392128c6084e88594a4886788d22e3cc6e8e907739c434678c11ce3c50b11f0ee9391b2642bc529c212214a4596e15e274a9)
(br 96
(k 6 20 0x49c991de48c2652111b494568af1232a4448e90893842748b19a0ad1328a8d119a1ec264d3234234f906995a6487889d36c0ee4c8ad2442248c88b11a2443f8ad15e5e8b7)
(k 9 25 0x1bc3a8529d23fc798528e933c2947b0e91fe35c8110b1ee3c47496e14a3a433ca313a5e818a4e8a914a899b2111242899c213a13a42a2a07f2a4569860ee1fe628528fe3c41f4d70df2b47082fcc53ac87a3e1721f48a91f23444c56856a3e234ef09115a2344149d0c92a428ce911f204dd08d112244938eb0a32bc2049d0bf0df2b46585f9ae1f47494a14a70a1a1461dc4483b8890ea3146c88d0fa52835c811d62e4a908d10a3cc3b8af3fc204489151fe22c5188d2f42347b8a93442244588e91a3bc6e8ff1a22a4ad09130d250a91461be52848cdf16e708828a31c22948d0b73cc2950f08d2bc2244689133c618568891225e8468a30f6778c73ec07a1e2908d70f63847590b0fa528408e11962f4a31860ea2146988b24a8e89d40411d2146594a10a4e8d922245446c7f8dd49416c7f8cb1ee2dc34cd91ae519b6048a226188e91a13a828f909193a5e8898d71a6528488ad1526487786b8cb33c919122468d8549f615a20a4e90d14a758488a9202224528f12dc2747b8cf1164945b8c915e47cff0a51226d8459e68c80fc5f12319c45c5b0d70ae3fc8b97a0d730c850bf10a3788f8851ae134408ad33c46436c4087e2b4618ee22e13442a1a08535c5ea360ae214678f331c1dc5f8909ae474788dd18e1b61ae7b8eb05737519444344444929ae31c33c6b8f31c23b8474d724a444648e11b65f91536433c888bd1123c45f8d93bc9905c93a20a1dc99121224205251161ee2748d15e28c19662952132224ef0992b42a4fb081146264778d71e230cc90a91020d64c8890a33ec569d215227416c991166e8828a515a454e109913a34c568eb2423ec61a021162248e8bf3640ee2248107a2a50b0ad11a274464990bd35c274dd1153c428cd936ce7)))))
(br 130
(br 140
(k 7 14 0x54845a3a2364888907d2942246d0a92342450d08d111244cd0b514a16c3687f1723349097a11a2f4668892846f18e2dc5f88a9ce41c2642943547c2650b19e182265011aa0fe474678df03d2f45f8e7242929112544041b4909ce2943a4cf0e912a6a86b94211a638295173ac264ff0ff46c9d)
(k 9 24 0x17227450875121374858d909106d1ba0fc951112944e8a31111463ecc509d0da3ec378f61961c50d0d70b918a3dc8687a4c851891132338ca1ba11a2a46ea4a44c3550d0ce8782944e895132329e61b2116254488f70ef2646519e18cb70868991f6152265252222bc653a42750110d1be3bc444e11f215e748b90e65787f11a18c7f8ef1f23846da262641823a42b1b236c28cdf07f1e46a8e71e6265250778f28e84343f95e33c8d8db3ec24a4747989949c474451253847da020ae1fc888af3dc0fe19c2b0f2878434d724a1bc578fb02b37c3ecff1273cc1e4e70af3844ca424488f8d71421866e8e11e218a578f30d743c3cc5098e24a1526e90339c1bc4c84c93a8683f8d918a5b88f9fe1527d842d251767484e86d0fe112928af20639c468ff44c1fc5091f1fe8084599e3b84c845a2623e204324ef4742648fa4222228c4c8c3111274dd07b14a2648f97614a6d86485a9322344e88943447c27444a1a8d81fc9515e40c7b840871212224a30671164c8c70712a52509505f2942949d186808274a50df24a3fc5490d28c274990a9444579d25f82650d0994746388e91623a469111251d2548af057a1a3a49292220222cdd0579227d8858e716e1826c87f284d106c8f70fb3445c90b2948f81bd251ce1a2468c92a4234a10a13fc3a8518fa14a22cbb0af1166a8578a12f435c5c87f18236c9d02943787b1926c88949446c5d87916e2750d254474938a109d28c5ea0223a1d4618a91c21b2529113a40fa8889d2021aa2344aa3a4946d8578a311a5e85497612a28c5d99e8981e8bd10d2749941c2bc4691d11d404102899461467d86487720e4883d88111a384224c92541ec468d50ea778809270b92746e8a12f42fc9396e1d22845c9860b22fc2248107d0d22e4bd1d61de4a8db2642643747712a818628369d2374a90a91322841050113a374818770952fc404c548515))
(br 110
(k 9 25 0x42d1f1d447cc311f2b4748569de09130c64a32232348810d51ec3547c91123447c254f111a284409192f42a45196e13a808909b62323c4b10508951d41c84d18a3a48f901162708990f308d0ee2f43cc779aa20478a4611a1023b8c31e2404ff0f32b42545789d1522064ca32206858778992021a51122e15a6d84e8cf16e354b10f3102222778f71c212a2847b8df3c445ca9485150848fe3e4639031de3dc679171861529085e95e7d88c8428751aa899011322a4589a218e28c28cd510242c7f8ad15e12a3844c8ad1628c8578a34446d850a2e13a7b88a9b23447c9ce14622c468b108492a508508a31628a850a4616228c104a10f11aa428f748428c4687737c2049d0851aa6885e87b0d22047b8d52d417e8f91719249c9905892a132628b51de12a908d515e275194340ca47cc506b2a47d88d1b618e518469ee42c2221792a115264b10b114631cbb0589323a8518990df45c848db1f61325a87733c2d4d1095152264d508789548c75848a4e6184a8a31621cc488cd1e6568518912bc0ce4a8f716a214244ad1b222d010811e23445a8c51aa14686877a2e12a808f31b290a3a1221621d4a313213228c851111426a84c8b14647c86a95211a2649d10d3842bc4e8a323217a4c8509022428b88c9528a8588869422a44e8993a41d4618488f63a47d8810652642750d2d4b90d1162146868e10359624583495e20428cc70e1116548e708b1c26a90b0d119e1fe589421622bcc30bf1527787f8b12165688a88a952115204b115a4686c90b22a2047b8d31723045482f96a0ea6b8ad1aa15a3448698e4c84c90b19e334468f71de2c47c84295a2bc7987b8c71f23bc9146525)
(br 116
(k 9 25 0xbe31d250a902b294cd05f404494fb20e44c2f4294cd2044e8928a5254254b11320a5214750528a1152928751326a82a5250d129458899052a4a8890b182334c50a914a2442e9010a51462848099a40c4a9071327089285d0da2945e8750953544c99214a3843648897a31c808858ea3c47d892a261ec4c89290b324324c50af0fe1327f8fb1de31cd52d417a8995a24a2d4838b114a1347b90b16e3142e8ad19a7c84a89299a1fe3bcd51d61322545298a12a6f83d82252533c758c143c5a8b121619e4e87c8d516a3245e95a15a334f706d1d51905f1f6214609b60770f62e47f8562041ec1bd2517c1ecc70a308b294b724614a588ad0ef0d92dc294630e22b45897a1422444a8f730c494488a53842844a8b102b2944e8db15a8888489296a4c84a8bb06d294588850a5244354529321622d4bd13a8ca1a1921922546f0961922b8508c61ec2a44a98612a5b84a99e37c4346689d48c0ea4a83a9462a4f909d16a8b8205191ee37c45cc92b4464db10f15a274b10465073346a8db12a1d42844a8ba7084e8b13c441c335251b6888868d503d464569328a84888490a12a2245199a07a109294652742144ea1e146738529520a52443dc329462a44e9b20a22244e8913042dc5285f18e334f103f93a1e2194a31862a4d50428ca5684e85110a2a4838848671522dc788d3194569320953c46c86d0ea1524282f98a33456a2a1223c45b8569ee494668c13243144a9250ee3ec494850cf3343684295a324274c10851d42ec4e97a8c82f88c889122898ff19a12a838f92bd1d)
(br 128
(k 9 22 0x49c182568b518a4a839c788eb2652105f2c41222f94a1167b81993a0f32944a84e97a668488ad0df10a4a9f210a0da4a89d1d42b42245692a22cfb1071c23b9422c44285191217a4c8ad0e10fe43c1e4fb1de4a8888ad17640c4289931c0e6779221422b44a82f94640cf904c98e7585e8990fa2b4588a339c2b4254991628e8488993dc2dc7b8ef19e28c3bd0f0773ac1f4b529415a43ca520e464738d30f728cdf0a51a24747b907079334d70c711b49c698c11122ec7b90302f97a518b10528b117c9107918e4285d9925fa4a14239c314a31273bc33c910e73ac334518c53842245692a3dc28c6f87d116244f904092215a4a8d31ce1f44ea2213a1dc56a2e05b912509f615a2f449c9513a24a888e10c65f84e9e215a1e24e8b71b28e8929090de12a7d8a313a5885e8ad18a12a3e8588a13342b51d30c2f4508b51e22743e85095a3849906793212a5684d0a13342846d17e2c4c94540f6518d523a22c2b4950951225f84086f1a642c890891422b47b96e10a1a65189112a588938851163c4918c31122c4d10859e23e46a8b51d63dc6b8bf127314224ef2941765089292a64835cbd27439c1dcd51b637c6c86c9123ac588f10f13448593215a284588a53850d)
(br 120
(k 8 17 0x232254464d14646892308d32cc51191a28984a8c548419e8c8fb182254bd09547c2f4628cf1925c8468a53dc1724a84a89d11a6281c4bd15e354548f70bd2744ca328a85084e8af17a39cb9099354464c51a27f82f44a8c54645084c89d2e46c96a2326d8548a516227423635465186216529271f66887d8d133c294af11f3342d44e92a1aa16a4a86b89510a4e84e94a13a2c49115e235190954551d11d11d2948a88c92a41c509de14649c468af04914622c9198a2424642bc12a222d44294a14a8e850a2a0f218a2148a90f16a5e90b1863cc9d05d0630d239cbd1023845288891a3248e92a08b1466284294a232215152c439c138d918627458858a1613a888469113dc214d12650d)
(br 112
(k 8 19 0x628d10a54644643da362327c8d518e1f65086a85198a658509ae3cc24454a3e0d5235211193bc119244a50d528446495132364234488951d639c3bc991e69083f879122364b143414a2650d1ee1ee888868a5464b90ad12a2d46b8cd3fc264588839462a44842650d2541328694218a7385083e9322bc77895464264f745414a488d146c839461222b8c308d194234ad0d707d28cd50af15a7384898e1aa3ac8586aa360ce8f8839b25085091511a344458f715e28cb90a322a33c28c8d15e47c628f715a7f8468cd0bb3545290b0ff2b46c95211a3dc569321f23ec5085e9923148a83788d424234d316a23e364758ff2fc22ce70672b439c508ad22233467a324a8508a50ad2442245699a4542e44895e1425e8568492346b8658ad254484309151f42844c8d73fd0d0ff1b2284738f72c525)
(br 134
(k 8 18 0x47414a509ce36c4c8d712a2c4284285091721d65883e9921de216314679b631c759f61d67b84e8a114a3ad193342f4758f714a1ee4891937c28c5c8610b90e24c84c8a546419e39c75a32508648a30e7216509090ef1ce4ca421462b4638ef44431c484e71d6589aa0d5224454cd22e1121225c8d61122845c99e3dc7384883394222a518953243dc33cc947412233c6a91228c5097a08d34c758e72c42045888b216234488518ad45c508488a3324bb08b19a31c52869946629f2122628f708533c919110ae5283dc912b41ce568a323433c738b72844948e8629462bc890528a331444a2e1427f8528e711a3ac5096207b244648a12ec2c42c48523a2d45293a122162758f31fe4c9a210727439ca11b613a6f8b70a13e42bc4e9de15e7b83e46499e0fc289171ce2f4325031d62c445cfb1ee5187590309122a7785a9ee22a5b815a164c8779212063ac1bc4ca0e3ec588c5254d9)
(k 9 22 0x42c354e70e73fc314f70d733479a2217635c20e689191f6758529ee2543443645f39c324ff4242e46883acad1223fc4a87d464294e71b27c8758c91aa364ef07b87b99a2b4364eb18a1422b4529aa1326d8428d939c2bc529de888618548a116e35cff0d514a738fb19a14217a519b604aa1630c73992778689ee12a284d91321d63247b89519a5686a9628486688b08b0fe6c8a30bf1de33c6a96a0950da848eb31c424df0d93dc4246a95e146264ff0df1223251923e17a5c9e60fe1d62950b1be07d2945489136428ccf0a515e798468a5254234bb0a31b22244883f94a234bd08f9aa3ac858d12b4294e703e9462a40f4a5314234528ad36c294628ad0d7234f708d12a224688911e639c294c50c52f4b90ad2c4f94940eb35439c759fe1fe838254df3ec3accd0d11d66b85289d3cc28cdb0eb24a31c43c5a85108b494579e66ca227590719634c3acc715e1d67f8799ae19e7d8b70eb09d3cc488ff37c2b46f8629191a27d99a1463444e9b613a6c8528a9182364e70e71e64ca1218a4942324e8ad22e39d093dc2742f46ca1245c4c9193bc1d645c588991b21466d8e74246a8b9324334224a50890ce33c5d86118222c488cd2e4494b108d2f4244af1a231434446d250e6204678c71fe5182f4df18a2d4688cd1b633c5895a1be39c758579762c43149299e4a9f28e828439d2515a46c8e8c31326a8b90d53244243551916e1aa6b86a98215a6d8b922e7986aa22132424609be0d5222609193bc11a2846d8a33545e9111721322845184a8bd1b6848bf0751de36c66a32929d61113bc5c8849d6152738fb0af16a464f30b7324c51ee1de35c2b4428569466a84a8ad0cd15a8c8b13ac2bc458a11462543fc7339c254488b12e4244518d73dc1d42b4a311230c739b608d0cf4647792a28c7d9be7c839cbf1f612a3ad2512741c3b851912172548a1023a4a5885e9321222651d36515))))))))))))
(br 63
(br 121
(br 124
(k 7 16 0x12515e0a2408e51152841f4a30a547c2bd190a10f61ae4093608126cf73bcaf45411d1d0af494284cf0a535c4950711142c2b51f1ba24a2bcf72344945289b102628508a51464283d88112210251a02122284469b611a244b7)
(br 125
(k 7 21 0x1de4445f8b718e204718889093fc444f10f545c87888a1a4a8a10bf28c4588292249c49cb70911167e84e9ca16222c489be196274ff09d4442444a8ef43d2511120a1621dd2546c2745883e9092851508589128456856a3622c51a422022447892130c28c234a111630c6585a95a15a2c49122a4051d03b927234408c719e41caf0a311a2b4494951c68c83d87f8d22bc58833487a2e5f8df19e41c9b)
(br 135
(k 8 22 0x12a2b52512251976528ad1222851d0a348c24486a420a3495170773d44947fa4e0672944a88694649c435212163d4b704ea4a8a874852a42424519de1e216a528a31426f8379362123c4508910f6142918309de24a8a892a4226cbf0458ef10238d254444346691d1d64246e8f518642c939110954941dca11b257828456a12324579151d23c438d112421de518908af2544da0e24a3bc45882a12484518628b72043dcaf05d1024d86ca4e898938d11362843c84e89b12a42c5d9b21427784e95e8f81dc6794a26c295271c60d22046294614a728489be1466d84a8f710a47d1b0a34442344a9e215a57819ca52dd19)
(br 140
(k 7 17 0x484951248d21a3d45a9460fa234af0a321446c5892208528c811250af254c709518e3b4758c91fe46c4595a38c0ff1dc8b17a1464282d92a0ee3651709511d214bf08d3ac2551f2941bc328679fe2c43d84345f2041bc409fa0fa719361362044584092a2bc46831c4092a9284d9c68a8518a523638c1a49b095494e508d12a4842452309549422cb51823448e8458951fa2c47691d294f1)
(br 146
(k 8 21 0x8b11a2841d24aa0208d384810e92443a45198a1428a8fd0a13942444a870942788519a217e284b10ef1232fc5688e8d517e4684094238c274af09d3942845792a0c648a120f23a4689ba1023a45288b09528c6e8f148448c424a123a2d48284897e8388283287b1862b45892a0d22f44093a394274e31ba0a5284789226c84247892a22c3444694a16248c4a9221b225521084a0e509013241025083d88d1624a8e307d0f24e9151ba6d87885193a244938dd0489e24684887491a404c945c2545e8b112728407c6392317e4e841c9513a8482ec913246880f9fe38d11)
(br 144
(k 7 18 0x6e8b51de45c2051326c2b4748829a2528cb11f14a15a6f91306f14a679420fa3ac9391f2162949509514626d0703793644c8f95e0693bc4d8811625f83285721a4046d8b124e42c408e32442444a90724e3fc1868294a5b86a89514a2bce10ad10226c4a8ff45429456833cc92124a8e30af2221dc938e3284c711707d2545287e922384f1)
(k 9 25 0x36491936404508d914a32448a0a206708899ca24e4050b11320a7688084da267888591310a3b46b9271c657844d0524e4048d9de0d91031e464a0231c3b8b7050857a0a6c91b1161e5131ca7a82344da2620a226578c71ed070ed0b128c3ba2e09b44c285011c62947784088d12a5782c52315e7a84695a13a488d1113136838919ca848808bd1e2142378630352046e88d1ca294405051862c43c4809da1b2414f71be1625ba3e0a11ec1eced0769d2468a509507b26cc908d14a8b83249b3441aa578df204414648ed1aa8088d9172267083250148c4046891f0d26182546314248c488d11fe848748c92c4294b74342c4528ad11a24e5089110213649d0110a7e88488d1c22042750132c1ec4686ba3e38c47c1b68f884a268da4e0f68386b9071be48d0d0af20441c234e923e1d2508c33c41022d49b12a7b84a88397e48cb70e3236274850cd1da192808dd1ea1ee938e345c36c7882394658849ca1123274c70af146274ff0b10a116a4d8853f5110469c21c226cbf08d30426c529b20d1294e91232dc26d0108d2c421242c3e9132fc910cd20e15e8991121a4041851b0ef3f4818c708514a395092842fc4e89115e758849961b2284518e91a2244528b10e9424778cb4142c45282c4d719e404a10fa0d23649115e0d28f9e28e8e92bc508bf1e24746d850a2226c6f9232020c744c6b90110a3d48890723a8484e8ad3dc474409b2069424b11233fc12a4689b1ba8b87486e9623647f9072dc26c919de0f22b44e8951362852704a9d22844d91d2d43648ea3e10d2344d8b116e6484691d3f515)))))))
(br 109
(br 147
(k 8 24 0x649053d4868409f633c6b9070f52e441ccb1ee0e637a3a23a142869153bc728dd0b110a2541e49d0751ee2ec6b8c919e3747a946928488758ef28451a4212a2444948d942274518829ba13a7ba3e122284519c612a20a519fe12a23e5087720e0ce518911c68785191b10245c618b11d61ea549111c63e4908d10b12451909511a244508e51ee2748690748c274508910a13ec858e51ee08e135230a347c8c8429c65782324a8b149457a2605f3140de8f972344749230951728c8589ba44c9b)
(br 139
(k 8 19 0x7b1f63f48d867046a363f45487728c28cdf2846a83194616c5f88d1be2451f09b23e8a84a88d2dc37c8fa260fb28d0711b38c03d34ca11521ea404869221be4d84aa0e11a578428ee0de23e6994623e7185787e94630c589f621a87a3a23e4348a89b1621465489122641c5b88691510a234489fa37d2308f8d91da38c8d94241c7f8f71462264da4211a21e35c3543da023ac9d2162c4274468df28c7e8dd4942bc518a924648444c9b09b41c928e3464122578a907ea3a5090708d21e928e308528cbb)
(br 111
(k 6 14 0x21e4a87b88912a5487710a12a8d8b91e292892a2243ca109519c28c4248391b21a4a85c9429184a8409528c85892216e0be508ff08e19c2dc771ee41c51a420f647c9086f1624d915)
(k 9 29 0x15e2fd0d1de4642b8771d63d4618e13a4718c10f11623d486a222dc434235190f62c461a360ce2bc6b87716e85888888a1a26c278448879368c87d16e34c2d9ee0609367b8471ae1dcff0770469468c8b70ce7d88791b35428435c9b1aa46cfd0a311a26cf9051a1e38c578fb057a127b8339de4140ea808b14448d84d8954343ecb709b465230879221ee4e874a322dd150d308948c4d84da1e3fc868bf222455070a30de0de888bf1f616c26c7b8ce17e758770dd0f64146186f1aa878bb0eb216354828fb1ee5782f96e1368a84aa3615e4145e89118a2dccb12341c136274508cb2f47d9053bc28c4d9fe8f88d9010a3434234e311b2442dcd30b70d33bc518b11968f835d1f16e46c86a460632dc758e31d219c86a1e21e22a4e8af08d2a448a16101284770d312a19e878829462bcfb0709ae4146793612a15c338ef0ee3ac868e30bb2246b89b4641bc7d8eb1a643c3b9fe13a23e518a90b943c3d49509d2d42742d996112254469f614657846a36434f706f16e1ec3a9191f633c4684da462367f84a97613a6891509b2450708d2320de4d8b10d728441cd50a33fcfd47433c284b704246c178e51de2bc2844a8ea1425d82b9fe06716e1d51d1763fd0f06192a4247c911063284d709b46426c770a141d1306708528c47c6b936136838ef09b43c2a48d08d2dc5785e87e9363a435caf1c23bc8392220e8983b81e8912dc17cd71fa3bca14840f23c4849150953549d1922047c885095224224cf0d712a7491924212a7d882a0e3f42a47287512a2ec648f920e4685e91d11a27423429a0a3e47d94612a7088089d1f641c3bc6b90747c17d1305736441c2f8cd2263eccf10711a3ac8f9f25084486e93a284364952c525))))
(br 97
(br 146
(k 8 22 0x911a28a8913c47e8f70f13d42442950938c3c4448c13bc37471848a126488489142c3c4489be1ba3ac8288294a1fa3bcbd09537c294f1464244608c915e2b44aa2e11a464788c9394214848f119612a5e905192344b104895e1f64a84294a2f4e90a51622f42a4ad22614a4885690f33c4a8829de0c7234829aa1522550b0673a5210318bd20a45c9d19e38c2a44d11247c3ed0b0951522bc5fa4e17a0c68e95a15e2b4c90911823ec74848a2e42c348631a237d1504a86a2f414c3f2c5110951e22744082c87889e5882751d34425454a4213a255092226b848c911824144651124e122588af08e93a448578a522c274879aa2224a84a8a5324445213642f417e9392a4148b85491212a58a0214a152192414af244899f21112447888e9524147d9172463647a8dd15e1222345895a3e4e1)
(br 144
(k 8 23 0x5686e9364d8f24588d0b53dc33a063241ee548df1fe38c4690a116254848670f23dc6499607918c3aa3e16a12a6f8f711a3fc3c8e32f42345889114a828fb0df0df294648ff1c63e47e9231ee1f44d8428df0de2d44d9528d8938489ae136238670a53dc0fcb743c1164a8a90c92447a8690ce7584a89b1221922347724e06733c3a90a14a3184885712a26d1f31c43c528913c42244d8e93643a40ccad2020ae8e852a1e3641d45692a5782bc9112a214448d907926c26cfb1ae1a4318378b73448984d8630f23f4b5089936338c93041965489510d1a24d85489144c788b742c374748f51923dc778528fd0f28c8549c635c3490b0791fa2944da3e14a5b84a8ef49c6c90108091f3747e91d44d170a90bf21a4a8fb1151622f48d21e41423444ca913615d2709147d11)
(br 142
(k 8 27 0x212414608b51de2128685a9c21dcdf15a3bc708ed21e14a2d826cdf3d437ceb2168c8548bd4043d44d9e20df26c8c89d40c2742888091938422c8797a8888188d93a1dc4488d2225b83c86a93a2242466f8c12543948d33442c588a914a1aa4e8c61722242b5190ad1725e87711a11a5b85ca062168fa262223f43d9231162c4568a51366484e89b3642b443c3ac8b216254a908d2742a44aa3e424cb0c90e22f46c864a122c46088d21e0ad18c67a22428548a516e32c758953a421a6f8e311f11242c649da1fa37ceb0e33a47887590322e2163a96e2063b4758449923c4c724447c7a8d11823a44588124e214f90d10ad4648f86d1de3a47a90112a5784d8b115a1363788b94a42c4687709b44440ceb1e21367a8cb0912bcfb)
(k 9 22 0x8982f5134546b8e31de15a7d86e90a13a136568d11d646c548953d41ea8a8c943422a385091ee3ac788b722e434d92f4f533c708ad0e10e2868e3048a1a8b8d11de3ec8a8634444448a91b22e222898fb2127484d8a51224246492341429486911122214758e91527c846c7b10a3a43ec7f95a3c41f45f9b22dc3a5030a909b144338fb19230440d170c638482a2215a46ceb0a90f23e48292311a1f4318bf0e63c4759be8c81451119e4148a8f71ae6587b9031ba3847c88884a9962b43dc85464608658c13ac244549d211a2944e90f12a8684e9ea14a254889fe122222569c60f6212888e122e22c758e93bc43c729f6578368728eb1da374ad1b23e4454d51ae18c8787590537c37cb71150812bc245091ae32431a360de15d110ff15e3ec8591932d1f11923e45c4488d9111d24d83fc8d916224489521526f8b7404236354e51ae3642b4e106a8ad22c87a2a0af20245c64a36214e30af4440f6579de1ba3bc294e5111454274af0810ea71822c753243bc631c23388b8f92221162fccf0954344450509518c7d90b1c2454e91050e63643fd190ae314df0e52023a4828f71f63fccb105067454eb1030ea0d6889172dd270488a91624d84d95a47c26c568f71523248f92716a3ec810c521426d1511a3acfd))))
(br 91
(br 139
(k 9 26 0xa515a6c8a10ee0dd4651f1be142758c71193c42d84e8e646c415031192365e862846a0a37463a4e14a214f912213a7184a9ea1a60f2588d52361d26b8f517e32417c648a53c41be828d52163fcc109d3dc3dcfb15a12a244e10d715a294e30ad0e1164eb0a513a2845688d0e63fcc70a53742b4f949422c6985094638c7585098e1463b50309d3d48484e89121240c730a31228da0e1ea3b48f81e49d162928fd1051c64951907b0f231c5888d49c4045f1f224a104ad09d3741ec568e318e17d1b4444447a8e90e1324758d90e9122444649e20be285010913e4848731fe12a3c4f7454222464295253847f90f1f210d17a709ae3ec13a929ee0b114a2852537c274f50298f64448c8f911a2f82f8a511a1ccc70b11aa3e4548fb11a8a8dd11549c71a460de1646c87095a1422246c8370f264852a1e15a28446a2a0ad2947f9da404364850951126b85288b334285090149462a48c89549c1426b90144c2323c4cd0e61a487a161d23ac8986498e1ae398549723c49107886d284f5046911254dd48420a4e8891421427690f0bd14a4941e82f3c414c2fa321c63c48d0879427a85892a1be488789f612212240869162748378b13ac2c43ec5f0d22f50b0f523e0de2148f9022c5150a1162204488fb0f26384a8410b60dc1d85311a245210828ba2844a88d22618d070951520de214a31421024892132422c468a5122404748f53e51d)
(br 144
(k 8 22 0x5699e2a41f89511a424758679fe12a12a588c61aa33c5894a0519fa344cf3240c64a88791a828448950ff146318848f514a509da11a28c529f212a4943ac3390f294668c106728c4542346d284234f12f428428c5291222c2948d1d21e418c5292a8e85e86f9420b64a87911a3a89388d15a1ee5490938c17c2545523643c348731c612a848d70a117e43ceb0ff4550b0589423fc758f90f914a919270678a135d11095067284234cf4742850b0509023a84a91d10128c17ca12f51308111a2c4528509da1e47c8408a91da8283a4fd0f2314c91070c53ac718ed2f446cf12442441885b0d21dc2944aa063748c8254ad1465e84a9ea364e1)
(br 142
(k 9 21 0x6c8d86a8c918c18c274629d28781690140c232888ea0c70c6648509013548c9f605a18cf109111a2948c89d146314359c62850f1a640c2f8809f63c44891918a7683a9be3341f4f70753fc0c27489142c1624e8a10cb1422c48911116228c850852063c4cd1110f628484923244324888b12542c50133c08a4e8a11622046884e9161227d8408a33dc3541348a9922c44092a1092848d0f5142345010a132c254469be828528cf14618cf902d93a22c468910b91228885fa460da1c48586946416c458cb1ca3ac7d040942234658ea24a28ccd0a337c3dc6f8c121421445a0206f0b434c910d51f44292a5e8509070d32464e84e87922c3b4568b14643ec808c518e3dc849071ae2c4950a112a142928a9162488518a915a464df1251c63dc309151fa2f4f1384414708891052442450308b47c428588e12541748fa162462443e97a0ca3a8428fb184274518611f2244cf07520a3c48d07517e384ed068881216444410d62f431c9520a404589421ee12a748ed1c213a7588d1be0ca1e44288d1f6638329e213a81a3219e2a42085d06718c3e87888b18418c7904f4647b92343d13)
(k 9 23 0x8582148f9fa395111c63dc2846e8c924617cf5192888a11ba42c6590f21224491a1a0f521a888cf2467d88891f1223d48990d3b41025c8dd1da47c7190b1ea24468a0a0792846488892a4341ec58a0a42c2f8ed0a14250106920a2c4c51112463748984a8ed116828fd1c6244869c207b444444ed21243444493a163d47e8e33a41d246864a0a37515172768cf1ae40c3ad0d0bd1ba43511046a227e85289d12a18d050cf20a4347e99608b3dc7aa463ec22c4e8a511a14a9183b89542ce5071192444869d224615d1510524e1446798e22248c5687337c224e30b13851908791b4448290b2460ac2f8cb18e19e7d8918e523670915122788295031a6404918c50d216c22c5297a1627a8cb0519163dc448ad15232c318e347c1ec8507a9167d9153fc2044488d1221ae528ad0ad4542344291544428cfb0a315a75852a12384f90df21638c8188185190b3d4629aa1427e88d0e52c4528728518a13d46e99212a2a4518a51627d8878751aa374528c51963eceb02899a20428cc11a244c589011ea7f8898c93c411a698dd17e3ec878f13dc2a47f8c714a244718c53a42943d4951091ee4e8e31520a32f48d0a932c2026f94209142c5088d21e7582f8a1152234f1414224898fb1622266f91b17a1425685e98a3742b4eb11345411250a0212a22cd70d93dc718ff3840f22244695a3245183e9ee304729013e42248a8911421ca19c8487d2746e90b22601a234488d913a3ac6e8852b4244f90fb063394b10859522447f8e31f23ece903c97231c789052463ec868d509144c48cd710d1f47092a10f234d144525))))
(br 127
(br 123
(k 7 15 0x5b4940f92108d0d26985488e2bc16c238d31ae26ccf00303f06d0f08d1021442bceb22e198288a91d62bd0b07513638c8f8a50a9205230811621a5010a317a12a388ad1be2bc26d0322216c2351b0a332c748ae10a33c8885b15e40c8f858a2e32c7b0890a61ec6f8cb0eb27463)
(br 49
(k 6 11 0x17a234518cb0a3444578659d207e4447a85b0cf2bc6592a0e92945490219641c304eb2363ec9d0a915e2750f0678df25452847c9528d27)
(br 94
(k 6 16 0x4e84e8c54948f8519162c442caf0a31132244294a13a15d1108d2b4668de3246b8f515a234588a50d31d48790b2541e22d49d4042545884a94648c5683793a9384a8cf14a8a84488d15a25521)
(k 9 24 0x588a50a51ec1d48111a3ac1d4908d109a234818a23f49184d8950f612a3a88991619e4e84a9620ea468549e2136274589d2638e30af0af33c4084d0d219e7a8e909544428ccb23e2b86388111a294748cf3e415c7e87a98e09b31d210f5454268638b6494808691c618e578cb0ad13a889c20a52ec8e8e32020f4178c91623a4370b11c20e246c4299e32c69867a2a47c15ce31d6899111aa3c41e9090b24848590d22a48c568429ca34c3f2023b84a8a914a18e4585489b46c2c43709514a22d1f1121dc294a30a348c28c8d07a8b24e86f8a30f67184e8950ea38c64a0214a254294a31be46c4e8773950507b20a11a26c4e9c220a8f8709f221628c4e89b1d42bca50af10a254518691a214665845a221dccf0a91361a44e9ea0f60ee4686914a74a0e14a0953547b0a51d4254570c72c422448caf12a46c0fa37a2240ccf1030ae7584589538433c5193a08928c4d85193a7187707d92a65a4e0771d411c3b9922345283d9620dc22c5289b23608e4a92333c2943b8df44c11c938771962bc91a0a87888846a4a0f6518690810f67a81f86f2148f837c7d1525881ec9511f29451a421c27c88888b23e215130408ae136348ee22624a4e8f91fa294750a313a659ae14a1d4344749011fa4248692333c2bce107b14a2350504a95e34456a32246344d708c8ea0f6678d10d27a8468ee23a40cb10470ee14422cd70ea878465051824343846aa26235150cd0a944c22657a0a7885284d99e7c8678648a22143a9050ad32c7883d8a52bd2109b12a3ac5790747ced03d89d21e8884447b35426cfd07b3a42228c90d206494749461921ec3aa0e2061ec690b119e40c6986937c3ec77a361921d41a43d99e234850a50ea09b1ec5290d3546795e13629454876854a0a4a8dd21a8a8408a524e1363a8ee1622bc548588812244e9ea136274324a908528c2a5210ee8084d8a51622023b4878b128c28cdf48d17))))
(br 133
(br 88
(k 6 12 0x1f61ec8898e19ccf06732c31826c673dc0fa4a89b35c18c67a0217e5483da3e1ea3dc6b88099e3744da2e14a18c398679022750f)
(br 119
(k 7 19 0x2ec2145694a38c2e88c8f51d41a4529d214a4690f0af2ecbf08e17a9188b1f645415c8d1aa1523543394a10919c7ba1e19e355170a535c7b10914a494868d50a52341a4f523e6e8354a511a7582b5170ce0ad2945722a14a758dd2424444843998e1426b9071bc2943ec9094243c5185095e15e488c62221d40de518c71d62bc8f8753542fc469da13a22e788571ae3a43197a22d13)
(k 9 25 0x7184a8c63a8690f91c235c8112709d3547d8fd1ae2f47b0630f65288c88b8f64688c8631020ae5288d3ac1ec284d70a118c31d1711a24a52a3e07e8782745098e1b235c509032948791f1bc13a26c448ae0dc238318ee49c3843198e14a868318a535c7183191a0ce31c18e2b91b35c788f60ae31c9383d91a7d8938a513a24e468773a415c6b8e114a2351911324a3a41ed010a14348c83d9ea26c1ecc70468f626cfb0631a68fa2e1aa34c2ecc91d6294294d70a14842b48d07d14a8a8de1162344da065f87c8828de2041f8ed08118c1bcd50bd38c18c568d529435c394c914a3847b05715a28c2051107e818378508f6658828ed3ecaf1427287c9c240c28cf11ba1467a8528261927d813875424275150cb4641ec910a91ba7485189d44446c579174841dc6383aa2e04c8892722c2b43248e922112518ce14280831ca11521e2528529d207e1ec910a114a45845a225d85287526c1dc529191194442045295e08e3783793615228c65a4e1222850109b48d0f10f2462345488294a26cd733c09d15c7509b1bc31c5794a0c635cbd11a0710ce638bb0951426b9131ec494579c622648c3883e4c9246295251e23d4285010de26ccf12519e2945789511a7d85e89514627446996838518529122742148d1ae26c464578bd0ea15e40ca520e102928e91fa086468ae17e0e6698811f648c2bca50f543c254528893249384d9ae3d84a8429522f4578468852946e8c718c2745186e91a494cb03a9ea1dc5286921a23234d111b2274878af3acf7)))
(br 49
(k 9 24 0x1a63d8838c738c6b91310f17e11a1225e8c918e23a529c632c2fc2948d1228386a88d2322f44088912a2a4529ae918eb12516a23a354529da3e44946a88d24228c52a4611a2f5190a141448c929927782fcc914a2c4414d50899de3783da1e41cfb04695a2a4518918bd294759be089294548af08928c4e8ef1f67b82a42a4ad14a28c234a10c724431c9d48c6883bd2523a38c898df20e35c7b0953dce10ef121354898fb1623242c4648d51d29287d91b0cd1c6425210429f6588909fa24a879070b144d1d11d3441ea4a89d19a1dc719c21522944e89515e8c86c8cb10238c528af0ee31c54a0a20a8083bc951ee44c6890715a31c7e8e31f68887781ba223c46e8d11fa294648889c2488908709212344891120a8a89191d1a6484294df19a14a898339ee192718bf11d3eced05691a7c99e1aa3bc364d71a66a8a51fa1428e9133b49386b9252c42c4df11b1ea444898ef33c474829251fa3d4939111ba7087685694a444e30f10812fc2c470a4a3e4888cf3ec24e34c528e92342348507e94a3848948423437cb11c62042ec6999e12a28c7c8e318e7da3214a1de468cf1768384086b91a146928b11de878938e11f211a255212222e828c8d1f238c13a2c9027b82946ba4a14a909190df44c4842f9191761e4d30df31c28d0708d8c7494fb1c612a778589ee918284b119e3750109d0e113a3dc6e91a33c1c25089d2951505291a11a508428b11ba4a8588a114a4499207511a76911162112648648b148c20488915192464e124517)
(br 61
(br 139
(k 9 24 0x769be3d4b117e3848d9fa30437cc70df17e3b4838af44c3550f0c740c3bcd91070de44c6f8ef17e1de4d90f09b1628099e0951de4043f4a542440476a26234638809c26987788889114276891a32364588c10a13843f5030d92327a9ae20a3142e5152321427a8ed3e41042485b14212a8884aa2a1b27a86aa0214a63880962162678528cf1623e519152788528829c233c628d51ea3b4e309515223e508768812441044891a17a37c628d3295210d91c22947c8d505b33c2424898a232294e32022368a8508af2a4454b10a31622a4529fa7482c4fd0fd33c52893a1e45443caf20e31c2b4f53ec1aa4d8a50953b426ce111a242828d91626e83846f20243c568d71622449185d23e3b46aa1a1de2f47e87094a1c68890f0e114a7886f9621c22325e8e33d41f63a9aa1623847aa021422b4809032223d4f90ad14a6ea4a1c22c42c49b15e43c8482a89b10a2bc878819ea679ee115172424869aa3a48c86a8513b429440a0a1ea7c86991a0b937c788751d25e88a8811da434549c214a23e2848c8bd1e47686d1de434e30a50b62a4c70a94041042d90d1ea2d4d70df2c4174408ed3dc3546f8b11c22bc6b8bd3051d)
(k 9 26 0x2f4288e31d23f470864a224548c90d1273ec15c8d0fb3542ec93a0a4041447085094a3c48a8b117a3f4688d50fb4142eced06734c38d1f2fc34c234ef44c15c3546740c46c818bf22647c7895e1da638325111aa3846c858a060be38477a261ea719ae23647c8489288d162889131f21627d86b927384df0d704514a2f47e9da37c8f8cb1c63ec70a0e06704541ced1ae2ec6c8829070af0fc6b8f1232648b12023748a9251c61d50f05714a04e6386b8a53e44086b9621c22947d9011de2bc63a0a3d44143bc7510535c7083a98e6a87e8e118e2267687094a1ae588508af2223d5052fc0a1414d51fa3e50f0bf0ea1c2468af0d537c3845121e31c385110811f22348c8e1415270a112a12a4d8c714a28c7da0e1de2bc5f8510791f62bc808c720a3a8e106c8e3202414751c235d2732444c3b4ef1150ce6f8778df464578b112515e22a8e9ae1de6597a918254518a909b3f44151f1f69185e94a1c6136708e51ae43474a3a12a2951309d12a3a47e88494a44c869da14a6f8768bd1c2434749272c4659ee0ed21a638588ce384435272021da87854a0e1da41c929ae3f46a8778cb2063d4578fb41428c2f49b1427c87a8f91f637c7e927162354709050de8a84883c93625428448a4212a245250472b4244e11012c41349d4443ec709092062126984d95e3d4f70709023e43846f1ee4841bd110f734c44507111047204b9101136768fb44c16c868629524143a8e310706743c698fb21a89844c7535c224518951527284aa0209e5882a49131c2a43a91122631471a32136254f7474cf))
(br 55
(k 9 24 0x7c8a91da4849291907529431c778af20e1ac7490f1ba464c907511a0ea6a87e14a1cc7189b0fa1c6579072f43b4b10718ae3142546720e274e10a515a28c46c698a310a7783e89b14a8184da0e0bf325270ef0ef235130a11363543d46e9192543146e94a2225488505097a938788a53a4254669211d25c90d37c29406cd50e622a468f103346c4650d20e7d826cfb0d546c818e31a6878648bd176578891762291d24e284828c924240c41c779c215e8c82291a4946990f1f612a0ce57a2a758294e11aa34c468e308d3b424a7588d21a64856a0e0ce3244691b1767d85288d1c24347da32404c707ea3e14a2c50d206374749010b149c0fd130e114a908458a1494225190532342bd0735d1710718e11c5891917a65820e2b4e12343ec838d729432cef0f937c3b51121e1362044a91311228c4289d09515a468a535419c1da8198e37cb10b11be1be6a86b94a43c5785298e202838ef05d235171272062c46b8bb1de4048b8898d72bc7683bca3314484338af3c44283ca1e1462364da0e1ae6597a9182e87114621422d070a93f415e8399617634c6e89510a1cc83850a2632c8c91d37c284458e513635c839c61092ec3bcfd0bf3c47c8769ca1ca828284df1de3386ba02196838d31050ce71a36146254428ed1de494909052321cc7e8c740c2c40d8e3202414768cb11a3e46a91d0667d826c450f23ec1e5210d719216c548754747191924a4450f0578590e2708579521be5084da0210a5884588512a2c5112260b128d0906909d40d190e31122a4849191fa41cc70118af2a4768a132d2308b12a44c468d52122748c8f9454cf)
(br 103
(k 9 26 0x3f4434fb22a22a848e50590c9224509ea2424247a8528814343ed2522a7088a9091963ec7e8839ea0cc928e53a4204f105d0b13245283489514a868199fa11a174529151aa2f4f10690ea7a8589d28e8748a51fa3d4928b117a1c2408408671de35d0944c00c358e103640c7883303314a8e85899623a0cd133dc1f46c8fb0d232c5790306635c494578cb23a7088e9ea3c51910724a1a24948683f22632c7110d07e44c7e92522415c408a54644948c8c722a3948783603615cef0e320e3bc8791d3a4006408953d437c6a86607e3242b81b0667da0a112839e22148992721e10a869091721b2214fd10d38c10292a062261d45885d3d42e44286a9ea2b4868d93ec34c26cfb0fd2266b846a0e146778429c61dc549d22420ccdd0e11ba38c7d870a1a3d473067034a063ec588e23a51909513a2a4578331367b826c810bb2943a8a90a537434cf721a464df45c23414640a4a37428c92a1a102284f510d43c235150810667489285d2f48c9f21362c4909250f928c284691224742ea0210244c284488ea102868578ba113284b10911464283a9c607e0160781b2542c51b10d27427483a1e0d220477839a4a2bc8e91320e7d8588458ea27444c8118e8ca2211d43452886a42049294e908d2545c8cb18a3742946e97a21a2e82b83321e3a8748469de3ec6c8bd3242bc6c9111f237c5e88d0ea8c83a9ea226809da1be2b4388851aa43c102294589e22127b8549fa1113c4e30a511635cef05f0e62bcfb0e51fa3bc6ca26928578dd20e2c42c478a4a484c512114a2c488826cfd204718ed0d34142b49d0b11ca89a1a1aa2144a8fd1368085687717a0fc298d720619c4ea32095354718f109d12a3f5251be15c8c869091136409ea09b464928850811de7a872a2613a6e84e8f12c4a304aa4a2344089103d2c428c8532d23)
(k 7 19 0x12a28c2c4af17e408ad2f42c4692422362045d08897a4684a8e911a19c518ad08d444589c21623dcfb0911427e82ea0e0df22258a4611a7c8889de0ce1741d4710bd28c588519c21425694a09b20448c8d052a0e5091d08114a4e831c813a42f495354244698fd2323840e24894a2c45e9da12a26c8388f8d715e528718bf23e5185188b1da294ad0953dcc9)))))))))))
(br 59
(br 123
(br 127
(k 7 16 0x22c429fa8790a52905085204658ad08110a8d8f30d321e1025290907d26c8d09b14a9384945491a38c899271021f48593a03f2145889b28c26c2c45291b22c7a88113a9187991b1962142349d1468b84088d18c2944686f8eb14638c798b126cdb)
(br 139
(k 7 17 0x37d2522c92a461761f8eb0349222f84e95a2462462f9e60f3264bf0f324a26c758ad08d0f2464708fb2051f12513a2b4759da24a2c454a3a08d1024348d92226caf0ed1e226c494cd212474458af09b1163cc57a468784589913a38c7894612543c468fb22624a808af1763842444e9e628c4343995a888578a310916230c9b10915e918f50a34742444ca4e6d84088d1460812f47e93640521)
(k 9 27 0x4289d10b26c3c48b0bf0f62b411c5aa164c83186591323a8590310b3e4a50632c44948d0a505d1ec4086311a38c809091628682bc5710a1cc5c86321a14a3e881122234719922347095e37c31c5f21211a7888107d2e42043a88d46c1d4850e53ac17c6309b11a5e89288d0fc4943ecaf11a1d4849a20852bce303591a3c484a1a13223a5290d2fc22c2bc9113226cf930c2bc2a44c8a51366187d92518c8691b0750d6468618f207b48c22c86a3a5f83d9e21223ac4d88b3e46e8888fd0914948d8eb1768984c88b1369383d9a60c651a3e11a3b4708f10634448584d9111ea4250d09b41417c5785748c4342b9c61320ae4d8d613609c2b9f204e4943e9090ae6f842a3a222264518ea1221f9b60dd16c2bd2720a1e41e50923a15a2748d8af13622c8582f5191f5250a53ac4944c88c91d24a748631e2424444788ae468528993242bc5689b14a8f848c91109234bf0ad14a1f87589b0c922ca33cc1623241f8c6136244db09d15e26c8e9e62123d80fd2344c3cc8992323a4588d43c384768f911913682857a1e42c1764da261c244c84a2211a8184d88d21234c6b0a52126d84d91b226918528529522751d1232fc7a8488511323445888c94a1d23889b0f133426c8109d05f245091091366d88491d4042447a89d4441ea4688b384244f909909d4444d84ea463ec8da269299e24e13a294518811b642c70839932928919270bd47c768e126c31c4ea1e07d26d130c71363ec8787d93a7584882a8811e64da2a212468528769461021f49b4643d427479a4a3849391138c494759152124650d0848ad4944091511a464c30929321023b4818e126c8588d3c42b42044693a8e8888e32464745190b03f17e28c6798e0ea828f91c23c48b39c20430c8511d2462b48b21610a518698e70fa3ac859361466d84d8e51252b44e8a92123a46486da3a43c788e72340fa4d88b3cd21)))
(br 127
(br 115
(k 7 20 0x15c369071524584593a1928e8db125234274810a530c274ad0a1146274549e213a28456856a0a28c494db3ac28c548b921a2b43c89d0fa728518c6146284408f60fa414618df1b62e46387b1023ac9b0a113a2244688134c26c4e98a0d62050b)
(br 95
(k 7 15 0x11a0892852515e15e234a50ad40c5794a2a433d110a53a445c8d20234c8490a11215e52a4e0851ac8d905206424a30b70f62345881f9052a4618469a24584684695211a529091f246435c809168685088b1467a84681b8639464346192722463)
(br 107
(k 6 14 0x8b11a10234c9d1252b449433d050d34845893615248426c568f9494699191cc22c2c49b15a8f84d9b611a6584584093a899074245490b0f1464728d30ad1363991522647490a46136808588588891b63d85719618ca3)
(br 140
(k 6 14 0x2842848b0f32143248909b1e63a88d16215e529163b44292111232c828af08b37c6d8bd28c214294791462bcad0df14a2844d85089b31c294c50b742c294cf1c614657a1e0e9294608db1624148688115a2351d)
(k 9 25 0x548a31ca374509091f62049b10a45c928528ea15a8a88b37c192928a33ac1d6324ed16215a324c543428c274458a32dd070a50df2a44e8a34744745189d0c92042dc8510522ce30fb42c142399031468f86a8548e1294224649421aa4e89b2bc324568a30ad0fa4d84e9ca0de0c91d4fb1d24285088d2c43b42991b0de4598e15e26c518e336c2bc4584b0749422944e91311a728348af1d426c548cb20a648810af11681872a366784288b0df15e528284cd162938c708110a5682dc851363b4a30b531422cc10af4750108b1463247d86494a0d65084591a26c428324a313618ce31b609d15c7195e14a28d1f07914a1da1a49d1960d25790333cf30890b2274838cf0af1f628c52992116258548a313a1d24d88d394214468af0cf2842149b09b47c519e61122bc518749368084687290126c528bd31422445881414f109b15a1d28e8c90e91e48b84748b2c40892745087d22e928af41426cf90ad4549381c48b15e0e26381ad0d16245c609722048d8f548445c22ca532c16c6f8791ca0dc858af18c24a8a9070af18e7690b15247ca3057a0a0b11ca6f97a1ca10a7499e15a394631253d4519171cc18e4d8799462050105693a26c2b4a308b2d4678e515e89a4613a08b494a30892842851f0e5234428811050ba28c9b07693a0ea3b49b1468984d8af36c45d0334c3ac14a234df0eb275250b126c2dcf312142c26c2f8a914a2848199e10a28c52a021be28c1f6394819e27483691d4848b06d1e24744589099e23482a2a1363e48591b1461ecdb09d19e234cb0799121ec428fb2022b43249b0bd46caf08b04d224468a11f220481892936404c70a31422a43188111a0fa3e4568a52362d49b44d0f)))))
(br 121
(br 144
(k 7 14 0x588d62b4c91ce49c37c4494a5d85b88b42c7188794621637c85284738d51961e4414d71253c42ecbf1c24e85e89d1865782b889a0e3c46d8af10d1f49b04d9ce414508f10df38c6490b2e445c3e49b0e722c5185b94a14226c519be13a5f8eb15e8f822ca115e1624e845a3e2941449b07b2fccf)
(br 140
(k 8 15 0x37c57234c723637c578d510c15cbf15e5e8e50ae31c818f91365d8234bb23631c8e9250863e4b909b142224528ed16e2c45c91d4342b4878265173b48884946f2946d87892714641d230a31b21b26f8b1202454b709b15a6b88097e3586e8db08b10a518791621465f90547c244738b71461465f91f1e232c28caf0af1e231c5c8b744d0b08b0789226f8611b647c244569762fc8188aa1e122294728bf20619d1b09111a5799e0df28c24a5f94a41c8f8af0a51426782f8a543c37c4c88545c8684c87926ce3)
(k 9 25 0x22e15a198e708d0fc138db17e4042944889d0a518e4588522240c244bf0bd13a2951d0849be4684e8a345c4d8868fb226394808f91b6324af089142244444828791f64589b11a739760be1da878bf2dd2307e15e37863a4a24a5f9010af45c758db1230de36cdf06f1167389296e15e22ced080a4a2e89299244428c9b15c2ec264af0c749c4945791a0fc7085d9362dd0704e87507e1746d90d2022c4769072222b9250eb26c919ae0ae61813a8490f2dc41c19d134542e48998e36c3d40f28aa266f88a8ed4341be919071132dd1d0bb32c1764e90d4441161e4eb14646c0aced0519768a83c89d1327e8768311863e4c7494364274ed19236c2786f2226b822cdf4041348097e358868c720e45c41d15080a4e73851a3a32c31c31d0f16e2352504d8a122cd712521a142668a32bc31c3b4af16e39d130a31224741127695e5fa161153345887ea4a1e435c4c8e744c22d0509b1c23e46689d2bc26cdb0f1202214bf11509d494b709b1d64944ca2211a0b63e47d8eb494508db15e8e84e8c91e23543d8bf2163b48d83e8f126c6d8af0af214a309d1323ac5789b06b0fa26c5d90b28d170a31323e42745191623617c9b0c12bd0f0e724a28c5b90f15e83a3e0990912748fa4a11737c37842a3e404a311109913a9292731c495090cd43c48c8789d132132889ea0df264528449e21e24149d1423ec21e6f99a8e8488529162746d917374224488852fc22c4887e91d24a42c879468a85189d1227284c88d8fa43c9b06e93a26c8e84e98e8683789b2bce30370b62366c89d1fa112424808e31f63e4838d92bc404919222467a85da260c61164690b16e16c6ca3a1ce274508ce0b61f2578fd1b68f891a062fc19c3ec8b15e0a22c44c9012063e45f9221a288a4a1fa15e628f5212154238e70af41c8a86316e44c4949b43c3346c901057a028e8f50f244c26448913444818509f24242446b31ccf)))
(br 144
(br 137
(k 8 19 0x6196e32c7d9f63b46f8bb0d69190312333c33c5b8c916219e818649868886a8cf41c2dc878f50d92fc5c9071e231c749f20be3e46592721a33c2c451a46444d70bd3ac28c5089d1364642bd0711a33d0b0678b13d4768d522a146928d907d26ce708911a49c8890b1d607d43c5793635cdb09d1161d4468db1ea3ec4d83d8fb10219e3c90b1b65d83c92230c28d0145c26c46881112274518b138422c244af1c22c45189d11a728768d70a917a358e708b1026c8879f246c6d8838af30c28d0309d33c274549623851d)
(br 92
(k 8 16 0x20e40c41d2305520a8c8808d620a1ac6fa4e0de8688296224a4348c8b113623a549b2136244549861f242c2443ea0a136224e709b152618d507d38458a3e15e28c3ac8f90d28442c9b112384810bd0911162046f87d2dc3d87aa220f65885087920e618489b68d84d84e8a122c448d217621a8e8c91d61426d8b112539c858648a93848d0358811862dc2244e9ae8f82ec9d1429284da321463a8e90d51b67a88d8c323247c928812442bc508f147424445a028b85b8359ce32c7586f20e21a2345e8fd1ca6f86fa3a33ca5)
(br 101
(k 7 17 0x891162bc3e4911a60c62bc67a2220e828d708d08124480a2e3c42444698e12222c7890d14a8e8529ce42c42c429460792dc468f124e11a638d723a42c2b46795e4e88d8af12210a519b615e116568d51ce2945882f94624e42c7393a1527a84e85745d23)
(br 128
(k 6 12 0x7a85f8618f21ea5a8d3216488e638c868690cd15e40829525244589420af2848b0d70b11aa508912142c476a121122bcc90a51162851d)
(k 9 28 0x5e88109b46422457a161a46f8ad2f42b44d89d1221b657a0a9284485f216314f90ea0af36c6c83d8f937ca50768828f245c2044e95a15a85a4a21e244f90928d7244428810692b42149b17cb71050ea2042f8a52126384589b0f623640c7d1b613a8588c90a6a88f826cb71522745aa4a24a6a8a54444944949b12522ce104d88b13a18e44a4a23e528fb39c1253147d90b1a2568548ad35c2f98612205c5687905224a8d8f50ad40c204528a11162f8928a51867d85685489118a225250de43c5287947c224e133c15c26c7c8d51c22f4678384c519e528c31b618642a4a838244148cf21639c768e118e1d42a4ad1d29291a07e82e2047c88397a928738548a11a22946ca2e4645f0814141165b9c20de8583e8a10cf1b22040502e30c284912164143d48190516a569da12526c4885f36c28c49c9d14a24a448ad444186245253a446a2a0bb26c2dca113a19c30c9105f35c14227470a4a364848521253b50f0172062a4488c3294274528d939d0d0590e14646984889b414494890df21e5084d8a120a6187a91a14a1867d8fd23e40cbf0a11f226c6c9ce5885287c9421c22bc4d9c608d2ec448a13ec3ecd10d1136839030af17e41c638d522a40c828ed2b449c669092442a4518889222c452857902628848929c22943386920631c488df16e8681d4bb20e294e910d20646c568fb20e36485986388848348e229457884a0e1fa17c868e349c1c4489863d4878869ae9181c49b0be2741c48511b244244f90a53641c47905f14a244469d212228cc51d64247a9ca13a294508a91ae3a42f85296233c1d250a1a3d478a3a13624a7585189b39c579070a123e2445490935c28c508a91d26683594a21a3a47695a14a1d6488f11b226c42c811123152710d1028e83ac788e94948d0a3136294e105f10d1a236452a4a354718811e23843947905f414c312748cc9)))))
(br 142
(br 146
(k 9 27 0x2f4588a548c27484a3622cd90d93ac448749623ec264359da1da444ad0d932cb70df17a1c610a4e89915a2446596e8b8429b616e38c6d9921ae2dc40c6ba363ac8b84c9c641c7d98610f0ac2fa1621643440830c9138c608a51920f2448388813b440c46ce91da58824517112788688429321ec668c32122d431a221627d8db2fc24420a4e8910ad264b70ed234264a50b718633482962146264618a5162334b90d92161ea58a260fa414c931c0f65e8319da42c28cdb10b31c888c92ec234458910bf0be4c8158c91d25191315a14a2744697636c7d9ce1172445c90d10d264738319112742ecad0912c41cca90990311ac3e8810b12a4c73143ac8b83f0ea132738632162ec828c317a18618c54a120d622c888bb0811864145da265c83e99222e2f4cd0ad36d1f1131fa18c7390d18e2944e8749621521b4bb1b62b42b4bd08b13a444235093447d99e062a4e39c991be234678cd08d112548ad38426493889081132528eb1f62b42b50321224e35c568eb1224288b40417e488489460f25285297a38445c5b8e71ae32c748b121a2149909933cf90ed23e0a30fa8f9ce3a491875a2e1ce6791b22642c274d30813ec49c279b624e42c6789d1d6334d70fd2c4a1)
(k 9 25 0x45c1ed231d22b4ed0fb2941ec8d20a1f25886b85790231c6f8e31b215c7291138424e5283d87195e918919ae3d445c812f4204eb2844c8c714a4447c90f0e128c768b108b1328286f89d1a631c6ba2609945c919c614a758469d23789183591b38c4650f1ea31c2264587b2363d4df09d0d638c8d9a611644ceb0f52b4748409f6162659012dc1328b9230c52260f25c8cb2dc80a0606f47c12c6b06b1ec2b8bb1c629448cbd0af1c62ec6341c21e3ec7b02907e5b8919c62464090706f1625685b9b218cc911b0822dc0825b8e117a414a30413346b87507d8f6549011ba20e2bc768d7102898518408af44c5a8468753341d4914444145199615e3948b8c63a50b0810e642c3850709137c244e309114a2dc549d6116818f51d2162284b90af21640c5b8d71ea3a4f107896e8b9861462022c4911122322346f8b720e2e4a52161026c8579c6314db05c832835a3e689461e48285ca0e2846e8414991f28c8518ea30c6284089d2b4465031f61461ac3a8ed44c808649d20f66d9ce17e2c4669051d246c2450715a11a7d88f9f23d426474a2614a6d8e711920e2648f8ad1622f45b8f9284264488e31d23e4458a1404cf0cf18217e4c8548cf2025b8679f616e758cb0b941c48cdf0b11323e4c71ae39d0d))
(br 140
(br 103
(k 7 19 0x891223ecdf20e43c184a516250850a121226b83b4af2343e4284529d232c589161162451f0c70fb42c7e86323e3e46996e1422b4728c521a7a9030e9142244568b909136c5891345c2b5050910d722d110a911b1fa4548b0c71842a5090e93942b46d1b64d8298508ce1964c8d72362b44248993640d23)
(k 9 22 0x3e43e4b7222394790f5354768c90d50eb122889091a6324768d61ea7083ca463ec1fa2b5110ea40c8b87e9322942844c9c222e2dc729da22e1da718cb2f4a306b18e07d394568c70ad3446f9031ba518790ad1da8b8f939c31c848a116e1ba8f8688a30cc1ac4111a3ec15e5189e1ba4946322e15a6b8e742c1ea568888a11721e46b43442c568489462842b4519022021d4358c52642b4dd10b14226ca511a224264cb1273e422e518df21249c5d91b1ae3e471a460a315e408e32163143e83e93615e4691b21e0de4484c9a6929b6379026f8ed1ce11737cd106f2948d84c98e1763b48d0e71368783a8be24e29492a0607d1bc4884f09b37c2f88591a888638e70c62e46f9ca136284529b618636c2248d21e578698a30e537c28cbb13631d230c73e5130a10572645c925152146408568ed21a2e46d91f11b49c3893608121a38cdf08131c6d8c92441bc8f9120d61d42252518a46a0a12211626cd919215c3087511211a6286fa4a1da5785b86e88921a3646b43c1ec918db2ec3745684591a8584d8ad132152469ce0e2718878a11c62ec648e124a529d21b20c217ce70a343c608a90c11ce8b8d30e721e40c70a3e23e7184947e86da2639c819723047d85089b35448ce304544439d15236102569be2123644d86aa2a1ea5490d35c4941444ca4646c285051c2444c710f11b37cf92c4204354408e21466e86e8c61cc1c48d07141411a3791b02e2044c98e116285010610432242b8bb1b6235130d50dd454b10a3132708898e118648c718519d649ca508b1427c8344810d71ce85876a1e18e898b10bd1028b8468c714a398368813c443d1b09938c13264a062022b4204a31328284c89103d2a5110812261b4848911a246c5282597a918588489c62ec859f29285285f434bf))
(br 136
(k 9 26 0x40517434d714a4d86690a1ae5183e932224488828e308945c7386ba1a6186b88699a7882bd170a335cb90911363a86b90142c10a22cd719a244518bb41c2dc9d09b0991366b864a1a36c35cbf09b30c3a85194a2441950b09d12282a3e19a19a4d8a53ec3b44c87690a2243a45893a18a3a8c919a3f47d83f4829728f8dd1a28487887896e33c37cfb20e42c7c880a0a0fa22c4491f3b41be4d88b22e6e8768af3a433c459ca13a22c588a54341f66687d2b43b45687d21a7388f82f9162245698615e6da261ca3f4404af09b1f426c898a51026e84d8a92168a8db1121ca5685489943428c2149b3443f428caf1325c83f47520a8f8434e71623547293a9385188110526c488578db23e454718bf26439c8b04d9028b837c8b21e2b4b71867584089188126c588e909d0fa4c8e521a1465683c89d1f24584c9122a4619ea112274518810af03e3d42743922a42467932152748db384274274b71da30c37c818cb31443cfb0e53841d46299208795e8b97613a2a4899ce15e6d8878e716e8588691518e45cb10b113a7a91a0f22344d89d10f0d127449ca50b71e4590a538c36c4d89d0742344d97620a36c568a5132408408ad24443c689031051326386190b2bc67952105132648829761ce568eb19e86849c9915a7084882050f274528e11862641e4ad45c244f90a512715a414991c23d41344287d16a49c9b40414a2047a976324688990890cf274568a543c7c8912025f84288d16a2e43449907891a548f935c10a5c8bf1122d4468468912a421a429322742744295a8984085d9521528785493a36c4349b212075244f909b35c214990a931c43cad2c525)
(br 146
(br 124
(k 7 14 0x428890893243f4d70850af224a30a32c46283247903f214a50bf1da4343b4919051123151f2024c8448af1326782c4a13742263e8791be0fa2bc679034145d93615e2145289b1ce748f247c808c90c92bc7386f8af35c5d9131d22020cccf0cf2c42643e8fd216424bf2440f2488a12262142bc6f89b10a5184c9d2146284b10912fcbd)
(br 139
(k 8 16 0x56852a1e32c3489910f304384449760f12dc4c8a51b62f4a31fa2d8491320bc618dd1961d4224e1344384b109913a1964882c94612228d130a3344d90d9073264449ea1120b11e49b15a2940c4368cf1ae3b4868c10d25088f9231ce33c58932808b22445884ea0a0de838752022ec334489be13226c5089d33c1a4518c30d61e4408dd1c236d1f05d9da3f4af0ed1e21e4708cf18639d130369362744c9ea1e2142265011ae2950d2e42848789d14613a428808b110a4c84c92219e1ae358751c242cd118220242c588c119a4d84d8b10c31d64488538ce9)
(k 9 22 0xa336c849150508a336cf509919e3045c9fa1b66482650118e44c4d90913a3ec6c9d61b6424dd0bb3c437c7588d91a19e459090db3ec4344c88d1b2314639022024484586390d26d070d9112789c21d6818588bf0b21d68989904ca02448899e236c3250f0c940c848708fd21a4245c8f136447c204528db454808cb1b2519ce1ce36ce30e11ce43ce905e99214418c5e9b2234658d11e233c4c88917e116234e10c90ad3846b8b1284284879d223643456889196265013b41be3b47b1c61321be4d9091226187d28c4d88109d38c708cb0f52643b48d0a93ec2c4a10a1424b70b91c221e519090810fa2c49d1422ece70291ce13a324590c6224618a13ac39c39c9d152384448990d730c5d886942324f10b71ce224468a13a422c1a46c93616e1b484922122448839922b4cf0a31366d82c49b0b528468891405050991071325187b1861462a48b0a314a284399021427d8dd09936c24e808c32123748508910a7484c8a515a468264409a23245f9221222947d8c31ba718548a5132202568d340c1ac205051462f4668db1f64d8668449922b4488cb0a14047384d9b611a748245012fd0d0c90d7284938cb152116568bb12215e518e944d0b1070b120a848d917e20e6187e8f114622ce70fd38c30ced10d212414e90af12237c768e71b641d0f09914280841c6f9762442450f1da404718c346c2bc5189114a41c61a160a930c569010a9424234a513a28d0311b2163c46c8e321e40c9b0e90e92444c89b1421d27684da161c64147387d1da5f84d90936c26d0710937c26c508ed4043c4769466b81a48b0fa2bc6189b2162ecfb0bb0a14346187511220a4e8b10fd33c4d867a0e1e27384d8af0af22c4c87d17e768768e942c30c3e9f68982c86d13a30416c810819021b4a30890da2c4489763a42442ecdb02b2745197a1be204d91521362644e8c315268846899202244bf3d523)))
(br 138
(k 9 23 0x3d44084d96e7097630c8d8678d744c44d0d19638c699da16e2c4384cf40426ceb0e119e7487490d09b404758769fa6a82c4ed19e848769e21367d87683e88b1965b8618b72b42dc910f12042dca909d0de22ccf0a3132224409928287681ecad414378d319e8185185e8f60f64686f0a11466a86308b33c2b4990ed3d46187d90121e2b4788cb18649cb705f1ba4d86588110f1ba769221da588808579462445688d1623c45f94a8b857927236264528939221368388b96e122214cf0912fc28cf536c22c404ad152204828649010b21e49b1861366c8708f53041024da121367884d8c92121ed270a115a8683748b14a748358ad234e70891362842949108b1365b8749920fd26ce706316e30c9903e9366d85799622e0de8f8a11c422ccf04c88b47c93a260f2284b107d14230c728d91e2429f206f06f1c2839a2434508828cd1465c9030cf3d4434bf0a117c41c568db19e35d1312739c36c8984d99243c489e21ae1ae8d9133a424e4299615e275090e915a6e844ca3136424fb11b24e2b48d42c30c36d2711f1b638c6495e42c49cc702fa4e5f89396e34c36c3c9722026784da06136264518519be0f24e86da1a8484d8a324e284d71051e2468848d72c44246182b91a2fc5b90f1ae74828ce715e2ec5f90b1da30c3c45789937c26c519f636c264cf16235d130df09915a579171ae192868e717a216264cf16e65856899102274748a91622346191b3d523)
(br 134
(k 8 22 0x42ce536c2ed130af414394579d220a3a45d8f531c14a6392219a3a4899232dc3a4670e11d256878a4e1d258833c528db2ec568ed1c62dc58a2e1762b4488a52fc3445483786317a244790d2224588769d20d26d92743c26c4690f13a2442f8dd22622cd70ad1222044c8629522c45092714a2247499215e244528a11627c88989d1326c845c6d8a90db3b45e8e126c2dc9924e2c42bcf90b11ca50889058a463849d4242264249b07910a16c5f9271d2244a511215e394a10c13e42850510f2c46ba021ca0d5324fd1f22e47589d1d20f647cf10e9424899ce24622c6489113a294cb)
(br 132
(k 8 19 0x3b4f509b0af264708a10ea45d011013a428cfb0fb2364e848c9b0992bc6789d0cf46c5da0e2162fc4e8818a3122578a115213a5b8448d913a4c8358912062fccf0df394264878a122e3947086316e768c30a146d13091085075204a31421011723d8cd1024d8648cf20e458891ea1947e8891241385b22e48c508a92641acb71032168d83a8a915e8285191b06f26c4c8893142a44288b1123ac489868f88086f9361325b8cf0e943c5489d0df284638bf2c441448ce91da224548a12163946e8f51a239c8d)
(k 9 25 0x1171170e51ba8f9f236c0d53c4af1c633c5b8d71ba858818e51aa2b45c8729ba8d8e71ea23e14a3d4708dd1ca33c738d742d1307c9f63d46e8e343c3e4678e71861f2648b71b6385070899f2748818fb20e48c61875a160fa508879d23741f46e8e9136898588d73e47a9da8987d10b2942bc9b1132e42bd171133ac608a908b95e408649173c42bd030a31362a48588122e3c4488a51c63050f1131322a4f51133e42643d8b71023544d8751c63d4d70a12262fc5485c9a22267c8c11222c51f089936162458e31822248f88138422c8b8b11b61b66999a1326184d8811122641f4c908138442d1f1223047c8b91863ac66a4e10f3a48d0892062645c8e91022a47ca367e8898af15a1ca5087c94608526c214a336c44c518a12044481ae579b628c7c8ed15a4c828d2308528475042936224e90a31da44c939ce1320e51f49b10221503093932142458893d42164c8a108998e3c4918e30a546c81936102264f506f2462dc738cf14245876912878508852fc264818ed1861323d8bf0992943a87c9021da3146590f1a42947ca4e488294fd0fa19e5e87a99a35c37d1f0a32dc768bf1ba30517040936264768939223047a8bf2c5011070cf1da8986f0913e444c26902136264519b61c644d230839721d2899ca0fa2044488d2463185c9131d42e4678f917e134b1091a26384839170ea49c7a8fb34444ca90b718e3ec548af1f236c2e4ed2468f85c8990f114624458a266485085b93a2445f09d099364768b119e47c4484e9521c25686d10723e6884698a38851858932224cb08b146244408991121323a8b11928084089d11a22c648408ed2449191f37505))))))))))))
(br 55
(br 144
(br 138
(k 7 19 0x33c4c8f61325c8ff09915a45851992146668448993ac47c549861463fc938a944c2b42dca31ce33c549628f8e71fe1327790f05544c264cf2063ec758d11b2528264a311611682919162325070a3142868518c90ed22c548991423e5250d111d1f24c9e21324643e8810e67087988b23a36c678ff1863849d06d1e21f4869071b6304589231521ccd7)
(br 130
(k 7 19 0x22ca111d1b2528eb03c9166487d0a12e4788731092bc2350b0711422bca90af15238c798528b12b45c8c91da36c6790b22422c4491a494848e73b44081c8cf1128b84688b0ea6e856a1608e8684596e0ce5883c9b211a5c86791f1623652705d16e2b4224df31415e3c8df1e62f4f126c1a65d8ef07326c3b4779162dc22cbf00d0ea5a8459be2a4224af2641cc3245089922d01)
(br 142
(k 8 19 0xa122c468af08b1840e4a311222e1f443ca13b438c858e50c23b49b0f5132568d908b1463645785a936898458f54041123fc179ea21a3b4630fa1947290115a4e88990111a424838ed10112322c859323643644e9462b48504088d1325d85719e44c358610850a11be31c8996a768899b22745b8eb2a43d45e8dd1423ec2851320e1ea6c86c8b92a43ec838d92b437441cb92d4264d109b0e685867899404750e107926c1e4609461162bc9d09940426cc32061c21ccad31426c3a8c510a2b426cb913a3c454962136314548a31b23245786d20e434a5)
(br 136
(k 7 15 0x15a1d417c568794947a8fd26c2348d95e15a448a324a3d4e311f4348586290218a5c8759271de638729e22c431d1b2643b49288b1923f4578c32062c4568d92143345684585119e265250ad11a3f4851171327a9523c8c715a43435c9920e3a47087495228c1369297234406c3196224a2bcd9294648892943951f1c61946885ba162066781c8893d49288b88b1ae2dc428eb3b43d4a90a31d423e3c88b2c4a1)
(k 9 24 0x2347986c9366d97a1b65885ea1e1627f826cbd45c2f4a5017cf32dc6ca1a1171e65ba0e14a45caf09189b0f65e88d0a90e6589ce1c63644c836d250f65888395a0bd47ca52025f8529de17a0be4088511a0be4c8792121172f4ff20e1468083d49b2c47784d9f61428199e136214448810a52343fc518cb1ce5882f45f3cc5482ec9d1b240469a2e788458d31d620446a160ad2f426cb10ad2345284d9860f27388f87b3fc2b50b31426c26ccd0f52342f4a10bd1462844c95a13628c629ba0ea2d4628dd1f411a729e224a3cca508914629447c509321323e9fa116284519627c852815c8b28417c990ad23422ceb0a50ea2049b0c110a2745182b9167f84285b9162651309b0be7888908d10a42c7582b916618468b71862945889b19a3ac899520ad22c4d88911a32c4ca121462dc7d3b42243e47689b294399071c607b3b47c88905f38c8381da02344859321da5482bca11f226c9199e17a1ecff09b4341cc529621322c4b9099136789ae1da2740ea7691a0af4246b9321f25290d09d11a619131190e6494519231525898e14607d49c5885198a0f23390705f47c569360891045691f24a1b46d90128422e2f8eb21634c838c52121e456886a4e1da2e46d9ae0752bc7d26423e434ef10d1ac568f9125364638b120e528738ff04b1b68b8a12a4c91230d71c63b49b0a32042350b1b22361528b8e30cf27486832a0e394274ff12339c1964c9ae4584e88f86b9da4d8fa11a19a4598e11a26c3e8811c4e1)))))
(br 140
(br 91
(k 9 31 0xf222cbf18e4241d4a309b14a6684e9d210c1d50b08d41420a458c72b41d4768b120a4a88080f9622063ac9d1da8b8518eb0eb22c0ecdf10b31c42d1120a11728d0d1ae4046b0eb1ce4481e50309d48c1d4fb2f40ae1d45292328cf304e9de40c7991d1be26c294731f6678274a315a1e41ad1f0e640c938869b2146808219128784e8850cd2542747b0e635cd303d86d12a4d873102708768b119e47ccb08b07b30c7982f9462e42350505f46c8585194a146688e91ae0be274458d720a2b49b0891ca364588f220a28ceb0b913a0a2414c71923ec274ad33423a1b48b10a22439a1210128ce149426c2a48110a224398cb18c146858cb1623b43d87309d384569054542743b4219521cc799270fd1ec274928d914a5184a89b40c22c518d92063251508891663a0e15208d204a336c08915d251051da3cc8b12542c42c458c713a8e86c8791464d845a2a1460ea45c7991626d071b68987684947b45c6d88aa161aa918459121160e46c889182888459ae08b1ac4e8bd19e8e8518a53cc709e20c72549283e89518248c9b112454699c619a2b4638d3182254f9)
(br 99
(k 7 18 0x1461c9071a61b22185708b14210a234a312a12a578d61162844a8c2146254568a93b42bc458a11a61ec7093a0e925419ca10e912a8e851a26414cf0a13e4294294d504a91641c699923b4890ed146324529051ae224509c61422748d85114633c3988d20a3845490d1ae588508a913a384468b11724147c98211628d010589162742b48d186224679030c1284718d748c2ec22cd91c62347681f96233c4484a8a911a34c688a1182929011c241511)
(br 88
(k 6 14 0xdf12a1167e82b93a1365185199e0ae19c6f917236368c108b11a40c4e9521be758548f10e67387e86d22439c850e71f249c609250ea3846d9054543acd7)
(k 9 31 0xed0ce2bc1d45089b39c48c7d04d8ea8385089b3cc26c6907518c18c7985090a88826d1d2221a4578f349c22c4d8ad0e66b85085091122c3a8d10fa08a4e84a8f52044482296a12a5c99e0952042548b16a10226c33c8b27426c30c9d1ec518ea1ec4d8bb23e1e4758811e2274a90a90ea4284a874952868428c610b1d4c105792a214f309b09b10a66871152344b90ef17e4485687911708e408890f60ea6088897218633ccd03a92a2746097e9284d8ad35c494568a31f4d5054a2226c6884d87d41c44c890ff2fc868458d1146748548899b24a84488b12a3b4679e222e445031721da49442d1d1d63c48189521a2e4a10789da4743d9e652808e5d89d354354cf1ba17627467a3a10b3a483a1a222474f51071ae7683a86b17241c4e88919e152769ce468578a315a0a51e2918ad12a2a4468eb0fa7686a9128a8234f31171125286309b1d46784d8fa2e4234408cf14a2e4a110f16a3045691d24a4a9f20f61f446830c738cf2a4798f92160a25292322c26cc10731521b45a92a4541163a8892165683d852916254469428285786093611a5187d0b919c0f64d88d49c28d0710746c26c8922a6d84584588126c3186d03691a28d1707f90222c5286d1c6508394af0da2e4850e522e116778bf2542a4528ad1a215e4288d4442545087510241c5ca0a1da184569011363643191706120442a3a06b2346690514a26d0d04aa2a1165691221a2247d32414a24e508ad23a34c8b1011b242833ca10ea2b5230fa0be1ec5687d07d1d45a93615e16a678cb20a0e48d06b1b21d4365030a515e8b817cd916a678818cf44c950658f22848784595a3b4699120f22145288d1128383a8bb2023d4868ed21e3947883ca3a48c1142f87917244c6d274bd0af0f62043083a8ed254254d90af4540ce4d94a0af2044a91528426c28c8112a434788eb20e2349d1150f66b83c881404e1))))
(br 138
(br 132
(k 7 19 0x12a0d53ec38476a4612a7c8bb1b615e3494611a9384a96212a54916354899070f636c8d8fb1e23b45c8b1274254458a310a275250954141ce5187893a32c8e8eb0952bd0b0951164742a4569231021aa428af28c588d14440f4468c917e3747888695e4149909d1323548e89196e36c588ed1a2448d9)
(br 131
(k 6 12 0xaf12a1c2458ad1324748088e87b1c24e85884594a1f4428a9132889e630a1644c8788e9113ac264d113a2c48094617e1ca788d30752bc2650546c1ecdb09d0f3254fb)
(k 9 26 0xf628c4a9c21326882344a9c274854870a1a304e70e111a61860a3e1c2529270951461ea4c85188b2043e840942224f90a314a6c87c9e208b236708768f90fa49c991868984c8a315a47c264519f2146898458e2226788d9354146568890af284548951820af3e51f127434434748a92642bcf132422c6a8f921649c648ad0f65b84585b9322746a87d1122b4428c940428c7c8ed12a29428cc91867d85189936c38428d130f92e4384991ea2a46d84c9d61f2938d91ae5885789915a15e6888991f1ba2dca11723ec5884a9b2142808a91b6828508af20215e4c84c8e21325884589915e528458591cc688518991d41f2458af2063c8778991a240c2bca12046c8db04c91a5486286d95e264788d921410a528fa23e1da7786e9e20a67d8d91d23d495112888548bb0d62b4e71ae3fc8d0b929428c5487b1122847891f226768529a21166a87287a9f2146778891c629499082a06224c90649461464c8a914a628518688ad31c6b87b24e308658df1d6588458b911a2545498611b28c508e914a18c1eca91723445899e1160be4c88d1421425c8a515249c568508e65b8458ad142808db0519133848f8a516236c688f12022a49d0a33651d08911a1c25287a8af2646c8519f21ea508518751032bcc909914a42c509a21c22745098612328ced0951166b86a8af2a43b449cf92b422c398129465885282fcaf1f63a49519a1325684c9620f6548a1444224519b6928518cd0e249c5086b8a512a28c3d88123a1c4e915217e8f8ad04594a26422ca319243c154a13e4284928851126c83d8429463fcd108b23e82839ca31522b4939de08b2844a8409a23bcfb0bf1164145c8459d21326485fa3a20a4748d3c410a518a11ba2b48e9051928084c8668ed1ae458eb142142428890d324a578458af2b422cf5095132938a94443845186f9252e4938eb1ae2a4b10a336d17)))
(br 136
(br 146
(k 7 16 0x1032a48b05f0f24d87d8e1294294bb2944d90b20236c5491214a254548ed2164682f87926440c54942758e51e2334528729863bc3a9031b24282e4449366989382d95e3d46980688543c4d95a0cf11a578718eb2169390315234c4c8a131c2644588688926c428bb11a4042544d97240c224399521366885d942608428a907915a728c72c41de0ce3d92a2642648519e19e3a8d10b92c509)
(k 9 30 0x7d3f416c294fd08d15e7297e0b63f52708b1ac3c84c85d43c758878371d61d616caf254f523a2bc2fcf91d61f29390322e1c66884a8bf1ea8d8578e72b4234bb03a9ba7f8358ad12a8384ca0212a6f83e8954342547a942518182769162843c88d08792722cc50869461cc50a161ea4484c9761328098e15a116628891421ae4a8eb0bf3d428d0d0a331ca90d52023442fd0d1fa224474ed0a33d428ceb2362026085185697e5d856a3e146858f12141fa3b46991646c3544a9d61162ec5b0a521a518728f131c41c29952186429620f9162374869164046880f4ef21a3c4588a928c28cd30b13f42c4850b12ecb90950ea12a518518af2341467a90218e1fe5693215a2c4790a315a3044c90a1ea4482145792a264b90bf33c41c8f8b91ea548d14242a42a48e82f97e4d8a31121ba4a87690a14622d0d095384d90990ad26c7a8339020ce3a85690a10a6f8891861328d84da1e11228cd9127314db09508a12a22ce50952143944295a11a2649198a2127687514a1e22a4f53a42645287906a8ae294294cf2164d84d91215e4684d8991ca2348e8d52ec204459460d714a45903152224c7099146294778d9236428588a90492948590128426c2a48111a224428ed3d42944281e9363b45684d9521ae50a3e15a11a548a110a6181e8518c72a43c8d910a4a849c9b15e15e4c885152254eb44c294568a30fa2844346c92a12a24e28c8b3d428c3646292a2947e8eb21429446ca31427684a88b0f21ec3e8ad10a5b8458ad1b647c7a842946838394c51ea4684589b0813b426d1711a36c508fd1ea5482b4808f521a459070f6234768a931ccd05d84f2021d4728b726c0d2748891924247e91610149c5485d95e4c85496215a2652307d10226444a3e15e152458790ea38c758b116e5085791a08621a0f48b2542544698e11625449c549364348f8b136505))
(br 132
(k 9 24 0x1463d48109d1521ea4088391f22c204751ca4d9ea31426d231f22b47f8d116e42c6e8e523431c3852315a2e4778f90f53946291716e4c87a87a8ea3146e8b72263949504695e22c5485792a8287e9051328d84684a89191a4d90108d2746884d895204384358f30be16e919161ce47c5e8af26439c7108d1950d0e511625485875a0a3f4b108b21a6585184a87a946404728fd3543f4c91322c4850a30ea1e4408af03a89a3142f4790c218c950cf21422c4d8c52365484595a0a347c3a50d1de2b49d0b912a2344e96207915245a020f226c858808e7384638af15a4c85185695241c2648532d1d11d0b915e6a83c93224e858e109193a2ec718c52165184a899324828519231c222c579052263aca9099116274ad0a33e40961a48b20a1ccb14942bc3848109b1e4568569161163890d22e15a8e89290a32cd907309515a45842881085404589461aa45c919051ea39c8d08b11a4147e8e70a32147a95221a41c8b93a18e414569327680f25ca3e314234f518e3bc4750708d2dc6688791d0d22a4858990af4147ca4a1366788f91d0452bc6590710a788d109b40420a578df1aa31c678b71f235d1304aa4e2bc548991a2868229b623e31c659623b489)
(br 130
(k 8 29 0x284394b50ea33c628eb3e4748fd1022ec204d921e236768939b61627883989391630c7e8f13fc9b07c936364a51170f236c5088111a54850a4615e15a528a10d92a46583c8af33c918db1da3bc890a9162152748d914218a708f12543e4448b11ba3b43a8e31d61fe45d1b18a2fc2c50d1524c83d88d92a2642bc891623f4b90a1075264839920f92022bc679161824a8d10953c46c8255270af2a48f90d0a93046e9361b2528648a940c20244caf0af2a4758f128422c368a923458a3a1c213c3e48d0891365288b1d21166483c87b1922bc389b210f1b25788b0da4a83c96213615e2f48b0cb314589320f63f4668e906c89e4d87e9e23ac809421c23a4809529283648b1523cc26c459be1367e84d9033ac4950d0eb0f63f42a4568e648d271250731164d8951322a469a361a23d45691f0c11164d87b43cb70950ad1b23a47ca4a1628689288b4743847d1252045d8a9142404c7)
(br 146
(k 9 29 0x1363b4868c710d264869271aa45c9b1da31c4349515a294c90711928e8214459927e83183a9927a8890c923e508408a133c3d4434c918e588768cd16236d1b11d1da2c4a908930c0f22b449c6926c7690f2364742bc7a91d28c838eb1b633436cc314a6883d88b0db2643b4a30a317e3349b1860e628ca109b14658a0221632422c519fa1a22ecf50cd47c26ccf0d13947686891235c344a109b146588a944c28c2c84499a1467691d08908128cbf1e61124a83c8d518e4c8589520fb26c4a88b946136618a916264819c5b90724e6489509b26454858946898548b111d28c6699603da3a5f8a319e3142a440895146648cd1aa44c7108e946404668af2842a417c3c8ed1864d8a336cf10a3116146768a509535c5e90108b47418c408951ca34415a278d712a7988e8fd1da5e82f87311267936116254448853ac2544e8c50a52b43c99a09528d0d11d2a43242051d0c94047d90d14a3b4a108e94622c71364404588d9186136508768a53c46083c8a112a2c46c8519a61467896e1626482949b2d426c2f47933426c458a11322541e4db2bc224518851e22c4e70b104d99a36c809f66780c4a31e25483c91a0f236c468a51861d4669a20793c4d70c923a1ac468f120230c5898e5c84d842c8d28c2465f8c30ea2ec8f8c922c28cb108d204234cd09b3642bc4695a0d928c4d92a0751628d94a03722c579011d6254a908d936204468c709511a6683ea02324758a928422c37c3393639d1338421417c708ff216468264e122c4484a89b10a22c44a2609b17c48cc720417d0308d10a0be234609368e89389530c384a50f52a42144a88b3ece903c87d1da5189915a0f25084a94a40c5d83d8518af1b63b48091b1f49b07b09928c2549b23a3a4629020e6154638e515e3b48d07915e448255272c4f9)
(br 142
(k 9 24 0x1422644e9c20bf384a921632c37c1cce11524a82fc791123b4308cb0bf384d10e12e41167d8f51de434878cb1d65d85f9b20d61027687da161da7788390b2742e47a8bf15a718214fb1ea5d84e83c9a26784c8c137438c7d8e21f6508429b218e17c3c8b90e28683f4e121a364a908b90d2fc838ad324a308d07e8f64d82d93a12a3a84e89b2a444885051a1e5084e8c11fa30d0b0fb1c46c8518c7152869d20f521a3ecbf0810f674815c4d19e184a320615e294184a332448c4a9da10a6c8a93c4811821e4548cf1ae2246185c8892544c8c90c645c1e4d915a152254e10c906738422cd92841da33c649467f84c82fcdd28c648b915226cf147c12a458a114613276861081364448b909915a628264a308d1cc750a315e678769d27c8204bf1121022745784f1362f46486b19e2e43c9163e44c8458af2841ece9404234204a314223e4289d09b4044486f8a341c234508ad13a2a4658d32dc28c468ea1366c84d9d62462850d0b746c7c9b60a122c2b4891c23a44687088f9466286c8e11e24e84c8a93b4294708730f63c4578db1d25d84e899404274950670573bc2549d21e3fc578579ce46c9b08b0f62147887305d2bc5d8db136858578df20628c6d876a16838458a91e220647c4e9461463d90b19634cb70a10d63b428d0333c2b4808ff1d2434918cf0e61ec6d9ae102224468a512a7ca2617e24e8f8f50d240c22cd90f53fc37ca906d0b6678d70f531c3f4cb12713a5088509b1f68d863885324b1)
(br 134
(k 8 23 0x1760e51b226678d321e1ac8f86884a3246d81c236c7a99e39c9b11a2144d1164a84a9022143d86b1aa384214bb1b618e898c20e726d0107192a294648bb20e44c73a4e16e2947393a13613644c7fa3e3446d9273142845489d09d2549398612a6c8898950a146ced0cf16e30c658d718e3fc3e48b2c41464288b12a15e2267390726c2344a8a149c214458cb24e1ccb713a18e4c8518af2e432c938953a4264db09b3bc294d742c3a44e84d99a31c93874932294658469521823a4658c71e23e4950c336c2dc7c94218276874a262c5230229d219a3c8b10af12a3b5131b64486b86686a9013a4839361965d8579e649c3a4950c52021323389d1b22fc5d9460af26cdb0ff3b43e43f4798a926c4a8d71da898448448a326cc90db2c517)
(k 9 22 0xc509942c4e8891c62546b8b90e13ec6e8254408c11c2628d71ba8f864a0628422c38c8d10222469850972374f922e8f8a31322dc6d84089b1f2898f10d51f291878878a3e7f8788c91828387c9c210a22e4088b1f22843a8c31128583c4c91c22dd030891322745d9171b230c3a9a22f4589ea1131aa30cf111341c878e1046a2e30c5d9131123e4f51133749190b3a42041323c85290242c619361023a4618ef23e23e6c8f11723049d274588cb0ea334628d710f36419a35a2e33c3e458a0e216718669aa16e45c838f918235cb90cb2ec8b0a11f43a4850f9224fd0b919a384758dd21e3cc3751f0993d4ed0859321aa204ad15245c18a7e8459ea1c43f4e50b518a3d48b8f215a1e4d526c22e408ff17a1d46a90b1ba3944c93a1367687689916e1d43e4811925081e4991025884d8991f41da229121aa3248540423e579030af43c8b8ff1d237c6b8ef0fd41c7d8ed0f31462c4768eb176638e50a311a15e4c8ed17a2c4f509b13220e518551f6354428e51623d50108b9ea1ea7487a9ba3cc3d50109915222c3e9fa2021ecc31ca33cbf0679363b477a262021cc8387b36c3b426d012dd1b))))))))))
(br 51
(br 144
(br 88
(k 6 13 0x13637c6185f91613a22c8496e1367884d9ae34c0a22848b0fa2e4e71250ed1ec8291d22a529422746b89923a34476925186424c708b17248ccf03da3a26c828e71ea548788ed1ee49c758f91e633ca3)
(br 142
(k 7 18 0x28d130951423d89b1ec5c8af1161725190b15215e809321051ec3a4991366486b9011ea5e85189b202688518a13ec1ec6e9011d21cc7586512a2bc6885f90f28ca508b0f628c608fb2b444c4c88b33c44c5789b2024e84e89b22629456a0e0e628c22c6c8892845e83d88b2648383d95a2750d)
(br 138
(k 7 20 0xba3191f0a11d4898692464649b0732b43d85e94620422c4486b1021ec399861461864488b1191ec7485e9720f6868459c24e84d88b13a31422cfd15a44c2fca11da5283f49b0e630c3d83d95a18a8287907b16e7890b2642645199e08b2642b49b08b1d48687919e204c906e8e921a708a51d60bd1ec4c9ea0f234cb91424a83d89b06d1e4a9)
(k 9 24 0x2949286e8f50f53b47e9090f24d84d95e14a9183d89b2a426c5e94614a28c358c11521cc6292507b2bc8109b0a32246d84496e384224c31ca344ad1ee3d8c71fa2b437c4d95e15e26d230f54041ed1703d95e8183d8f524a31c3e8e51a418e5789b16e45d1b09b2a42f4a326416e1423da0a33c17a529e62e42b4e120e14a618928ed39c284f50ad2126885285e9422b42a8c31c62fc6885093240c708f52367e91612515e4c91115a0f6508449468681a46c8a117a828fd0bd1362241ec8b0a3204f50f541c2a4399861231ec74a1a1ea878548bb2bc9d05ca1a212578849c245c16e3bc6f8f61f45782747b1cc549073d49504c8a113a3d84e9160a112a36cf5354274768c71aa40c6e9361da1ece50a10d63cc6d8990ed1ae3cc8b4342bc4d97a1da3e4398db17a26cad0af2125290a1ae1251c22b49912a848a320e32d0b0a50af2645686b0f232c408a109910221a449461464a85287a8fd2dc3f50b1a20be7990d22c264c313a7584d87b07b2242244d8d91ee5288106c93614a3d932132224768b514a5184d83993a2bc5298607d1ec51a021d68582e4a310d1ba3b4528f64a9e215a2f46e8e509d1ba13a294bd0db2b46a8f60bd2643e85e9422a46e83c95a344f509d20a3d43ec2f8d51a6424bd15a37c9b10b22231414a2f96e39c67885a3e43c759171de3ec5694624a152458a1132254368a315a6484d87a95a8383d86b8e719e2b4609012245f9fa10522c5183d8c91464c83d93a1461c24e8b91a28882748b192224a1435270af1161ce31c9514a2162bc9d0768c61d48f83e9323545293614a254e509d1da3547c8af13639ca108912a264cf0f30f326c7a8cf07b43c6b9010512bc728c730c2644a8890448b71eca107b2750d099099434408e114a32c8391728d13))))
(br 140
(k 9 25 0x4444446915a47c8b08b28c1d4851b611f22c910ad08b2a48b8850a327431cc30d528428d2512213a28caf1b6408638d52460ea258690c322e46c798b92161a5111ce36c9b0a1394e7274508a240c60876a3a1028b92715a23a12c7506b41434850a1a13a2264d8739464145f83b4a317e374813542750b0769367c84892313a434e10810812844488e946122568204a124e2b44490b0ca4e91533c2440da1f4d526cdb1ec2a42b8690ad2442444941a51d1f2354a918a20a4e90f1ec1f440889037244708792120ca628d120213a898dd28c1d4778310b217c5f8d115a0d610c7191b35423a3a8ad0d28f90f0a115a374ed1f24d83d9231122b4698cb11624a54889873086508f31224296e04a39c1f842d1d08510cbf0e61ca2f86504da3a8f8f108b3f426c4598a3cc22c51a063441d4739051721e4788a145447c9111f36c30c829110812fc768db0ef39c798cb1c228468a4a1521423d8910d1214af06d868a223b5251fa1b6578e543ca506e9ea43c5287a9da3442bcfd1f245c39c2bce11e640c7c8db1424252509b116274b70ed0e724a4e8df0fa3f5050ed0a33d4928f933c3c450869902194146729052025c87298e1026885793a16e26c6994a3e474a3a10245c859051c646c7e89d2a43944e8af19e43c768d10af42c548f945442c3d89b2b44743a5051f23850d26428c1d48505f2043f42851d24a2448a8679462948b08914a8784887b152578518a524a2bc28c548af1b635a2e1461467a8fd22a41491845a4a45c990fd18e3545c87d1da1723e4f50854542148787d474349361461ec224e714a344708f70cf264ad051902869921a617c8b91f09943c6f87591d23e49c819ba03d9fa928f20a535cf10d907340c494851ae3ac8491f2fc4443c87b23a638888a31b2678f50a539c22c3c91b21e34ccb06797226c9287b08b32c718f9284b1)
(br 136
(k 9 22 0x8e9120c650850834881274728509da414275151621528e88980e8c514a2a5252247b0af11d2048d8e319214c3486b2444945e91523a46c6e903254254c108aa022542f8cd12a80a3a44c728ed08992740432a0a0ed2f4788e518e0d27c85e8952952508ea021052452538c18c3a84a8f61a4388b12e41d48b842a4a414589d222a0d292844a0a29449c3e97a3941d42747d474d10ed107494849150693043298a10a45c588910e6224768d307b2f41e4448fa24e62822a0a7a88a91324a2c4509050732ec698b91c66e93608914224a4891d1ed0d081101244328728fa40c4a858942162689170910d231c818448912c457a1a1621f4dd0753ec44c3a98a324474578dd20a1ce3ccbf21e52946212409071c61ec67a3a39c529170c70be828849d216e1523d834962204f509b45414a3d82c43733c858c10ae21e0acb70429ba1448b90d39d2705f14228c528c735c49c6a82f9627587387b1622f42548a92533c49d0d0811628e8529b23ecbb1251124348e8f50ba1ec408bf44c44c17e5ea4a0a91ec8aa3a6484e90d07b41431d250a935c758408a544c49486a4e0be27487a2e0bf274488a52f417440a3a619161ce1ec578768d51ea2d43e8952a40d21d46e8cf22c6893a1c444ca308924a529c21361765883d94a2bc38c768c923e5084d95218a4048691f1822045891223a8a84589d3d4fd)
(br 49
(k 8 17 0x3a48d8d11422944c82847890106b9427ca4a1f24751718a45470892a0a3547b264d93bc4a86915a15a5087789915a7a8cb0b745c22414cf51ce254cf03a932244af0ed1074747a90d27414a3e8993944747690522e122298f70af3147da1e15a2549391d20a3a4728a113a3547097a0953b41e4bd1e645c738ad2163551f28c5f9f63ac2da2a404ef1011f28d85fa160e33bd1707b1423647aa0a08642c5d91b1c645c7aa0e1ae8785d8a306d274728719e22e46a8eb39c2fc2fc850e339cf70295252247a8911ee1ea3d86da2e0d236d2737c21e6d85ea4a2646a95e0a51ca92852a3a3b4354af11d0f27e8579d60ea828494b73d4c71171232fc7682b96e3dc2fc9509539c2550f0a937d130b507b2846f8db11b2dc0f450a1e23a7385a9e21ea3845289916c25436d1549c16cfb0d145c3d4ad0a53ac474b147c9b)
(br 121
(k 8 22 0x17c7082f936132136648819f24247197e06e7090b0c240c8a9232fc178db0c713c2dcfb0bf0ea2f82fa2e518154a316e3f4cf04889d1ec1d4738cf16e518a506b8f6639de24a0f6829130a348c7c86b22a4744943a9368784e8a132c0fa2145f8b51d645c9b07b35c26c4a87698a5185189b16e3ace70a333d1f03d9150f22247ca4a22a8e90d09b42426d0f0628ef2129291d0d63ad1b19e6f84e84a94641c28cd722a09e23e2f8ef26c1ed0f09514630ccf04c8db26c758c31ae294919be9383d48990919647d0507520a0f6768b113217a528294ef325250d91da324879131c648c8f9091f27e8928ed4341ec414991621a428cfb0d741c45d1f1f239d1d0ed1ce1d26e8518664145082f99241c8fa2a458769231921b43e8788e31aa3e48391326c61885117204af)
(br 97
(k 9 21 0x1023e48087687ea3a2367089d122928b14342bd050a1122474df0574548190f1aa3e4718f61011c633c7b07b4552709d3dc2bc7c90945c0f633c7c95e3588190f10121e9284ea2e2068d8789011fa8387698a3e42fd050f90860f63585745446c6f90f42415cf503a8e743c2f8509be7184c87b0ea15c7392344c2148d87ca1e1c43a86c8fa1ce244df3dc192928ad1012e46a8dd0a138c2dce907b3d4ef26c44c3a84da4a2444c88142c7581786b10d35c8a8570d723a8585b9153dc434eb0b732c40486865a2a7786c9c611d2d47891720a4550702da2a4248e8e31053a4869be1421426c88531c4747e8ed33c17e8a8e51d6224878d915217a3b46890521e435090d9474679ce16e3b4409ea1ce214818691963644748485615a708ef09b3a47a85f95233c3848e9720b614a3b4f1454364668731de1ce428eb2123d4c7494474588a91367c87b8b71d2334778bf0a51de1ce56a4a1a4244528a10d23a4c7099142295153248b)
(br 142
(k 9 21 0x1ce36c64857946348d52260fa2243988b9463a49194a1221aa458c914a46c398db2041466d8ea0f226c8b932246238109c21f2698d11ce45c8b1d226c2fc448a522a32cfb0fb2bc6f8454808e72fc6585f9da17e7b8e31be1c87088f9163ec6f8709762464d98e0ea39c57857a023dc448df24a06b17c3a98e15a45cd1075454a90a114a1f29288122a22c494913f47b07b07b244518bd07b214224690690f64a83d86b26428c9d07b17a48c649151ba404274f50a113a2a4e709d3447e91667847c890a30d248885076a4a1120fa6c85b47c45cdd2124d8244a3434568b91d4788548f60f66e8548d223e7a83da1a4582448b3e41844d9d20a5494cb08ba4a32c868f11f20ea4587b25415a928a912a648458a308b454448689da0fa7a8cf13a2b42450d1d24c81d64a86b952458a51d20fa4d8cb404344508a513a28c7c89113212267901152254264710990ea4583d9d211665a2624a1cc878cb1a22021ce928eb1a2458f11f237474917204b707b1520f64d8572461526783994a1366d84d8e258843cd71f644c43ce705489922c4488987b26cbf09b0e72642644a9462a44298e17e528518e90e926c868a92742544588910a8385189515216a5289d0a3264ef02908e3d46985f21208e8789399219426cb510a4884d89d14a2641e8838ca374778b50b528c58a3e0a322c4889d33c424cb1091ea08e4d8a32bd0b)
(br 146
(k 9 26 0x448a536c6487d21e3dc778bf18e35c259361ac579130691cc2dc7c82e4211f21a4529362e82e8ed14a4581084b0e11b6348f91d436c7c90205c8891d244c5693632c4a845a4628c6d8f90f25b84a88b324414768bd20457026cbd48c2445089b19238c5c88b384274448a31221de4d88f9428284a8a50a526c5c8cd1c63d45d8d718a768568a312a2846b8851027c86584ea0a2945ba1e091414919030ea2bc5d8a51ae4247c882902638f617e22a15a4d9010f722c325090f943481876a1e0fa828a92dc9907b1231365b8ed1f258a4e4ca3e37c47cf91d222a6b85e85a22a1f880a46091454fd0b914686893a0621a2883d8911462642f48b42428d130bb146274a104297a28c4591341c26c28c991168783983d9362042943d9168282548b1127087a8a31c21c27d8db18a14626d2709b44c7d08b1462744a83d9de65845962738578a313222628c950ed1f22bca10e71621cd2307d1da2f4710a11466683d86b15e2e44a9c20f6284fb0951422a4df0a33444e8919d21c23b4919166784583b48b3648086b8eb1c244ca30e10f6688458a349c15c528e73a4384489f21f228cb10db15a47c7b90f13a1d43e8cd0652c46e93611633c3a8a30fa374c90529463c47c8c91021466790f1d2578458e70f63e4294a318e2dc43cb132d170d91d61a47391f20240c668f919628c4d84585f93628cf50ad0ad2445485f92a1365285189b47c2544d8a543d270a9132254384a50e62c451a12112254488669463a431c8f8bf26c67a2612226c898408bd22e294a30813e4758cb2bd0b)
(br 138
(k 8 20 0x229360a126d1f09b1d4274b10d209528c570450a31f22e869162324e70a916e4088139c828690ba15c7685ea461022c4bf0ed1d47c85b9c2226649161be1f226c9386e95a2a4b70db434749321163ec2f88513a32c2dd1f05f31c2dcef05b37c2dcd71362ec83a3608e07e898238ea16c26ce70df1e43d50f1f61ae26c3c8fb1e25e87c8e71d22a4838bb1623852709b12227441d270f28284a9962464c8f61361366983d1ea1322945b8e71462d84d90d2846e82f89b1e42948799213226cdb0792a51701983d44c2265f88e49c26c3d87321e49cdd07589b2fc6490f39c39cd30eb40c6b8cb42c1422648b2261e428c911130f23d8df0a34247d99e2121f63ac7a90928c788f91c22441ec8b8e726c24416c9b49c748488a332c1e4a90cf284af)
(k 9 22 0x6a8719ce1ba9182e5092366d8849a215a8588587b23643c6e8813147c81ec9b10b2646583d9b6216528811f212a334658c52262043d946808808e31f6354264e11013e4cf08512228c4c89518a1da528813c42043d8f93a441c2051f2f4729070a2146678cb1f62a468889424424b707b0a233c40a26196348899c21c20911ecbd09b3242f45707b2dc288cf1028083e50b0bd18a224368ad424708519da2a43242e47892326d012644046f9627a8588628789a243c7791b10f3ec838408e13d4204e92bc1367a9f224e26cdd0b12dc19a3ea028b844852872a0214442c750ba2c40fc9907b1ca5b9361128f87d1092043d48b07b3e4424911727e8778eb22d011322845c8409d21f4768f5056a2e898dd09d3ec49c5b91b1d238c46c7b0b13b449c2947b43c3bc6ea2e4d88b90f1ce33c408dd2163483e89b1c22847a952132224748dd07b3d41ec911133ec678d14242f46e89d1f626c878f21021ea4d84d9ce48c6c8cb36c0ca7a85b2023bc6983d96a2841221ecbd19a938bb47c244448cb1170da5181f4db26c1b5231521927483d9423e4af4140a119210c450be5b8ef1962ec838571b61131ec5e89911f3d43c4b133c1aa6d87a9da3245b8e52067380b84323e5f84e9f61162542542a902244548fb424414dd09113232435c7b31c1223d8c522e1f44e89511221436c731f23547583d8ba0f634842ca30c91a6399025783d8893850d))))))))))
(br 47
(br 69
(br 107
(k 7 19 0x1c85293a1846e905264888c91a22b88b83d8d2424cf04a99e7c81eca53cc2223d8cf1323cc758813f41ec529fe0f933c7f8f34542042ec7b4741e652a1a1021423d8ff1d21d22b4a51e6858264648f6132409c207112c45c659031ec07c570a53a4758528a91ba858f3354354708ff14a0f65e81047b15c304691d6444434889027388e88289914a39519105404284fd11d344294e909518232c4ea2a222869861111923fd1f0a1464f5)
(br 115
(k 7 24 0x5f9fa2b4698628bd37c688569c633c86880a2210a14a7e8eb15a7b856911354244529d2071234529e617e464529ba06b17638c8097e1527b8e91e6254609c217e23a4091912a7d8798df15a8f88c85fa2a444b10454812fc708f31fe43c749de15e4752107495e14a8b8570df3cc5f8939c22c5130f90d2444708d51863ac4448c90d19e2a48141437c4889d1522b4829960d22947e9210a13848482ea3a434d9)
(br 103
(k 8 20 0x3c47c8f302594a869032120c7434528b117a91852852a468288a9051022c47487b16c3fc8588aa462ec659ee18e15c7b9053b42ec3c8265230ca3147b85b49d1105b0bb49c16cf73840dc444919ee3448297e16249c2d9190f72fc68a3a0b67a88e91123247c3d87294614a6f8588a51428a851a0a0f27a9a60cb3dc938d91be232888489ea48c8e88ea1205626c519210aa42cc70a51466990343c4449087ba462bc7890521632c31c57099474819fa0e93448e9031961a242c749ee4147e9f611540447c809c63bc295191aa21e0bd0d0a51c23fced1ea0f1454488d520a31432d191ea7e83d8348f242d1d0a13ed17)
(k 9 23 0x47c6c9f6404578dd21a3443cd131962b879a060ae758d30578ae7b8589fe18e7783e97e11711a0ba639fe21a798ef0d52bc8f87e0af15a3747e896102294570a541479a160718fb1de9198e2268e90d05f9c640c798cb0f33bd171131f640c718f347c2ec5f8c723e42c45ce31623cd270c70bf44c6588ea2e3cc849273dc45c6391311f3dc829031e632cff1ec11b38c858eb0e6639230c711c5f88f9fe32c3bc808af0bf40c758f31fe2e5170990af3f456846a3a3cc659ee618468579323242bcc31da42c1ec46a2a17e5e8a50ff2c42fc1ec570af30c859fa15e829d209607e6391715e3bc8f82226397638c8b8d913a2c42c4f71ec15e3d8ff1e685847c46cd93dc868d503098e7188da2e15e85857a063c4758dd07b3bc1fe6390b212808f319661a1e0c91ec2bc6385b21e0fc728cb1ba3a48298617e1ec698dd2345888b88d8cb30ce107b1a615c8f92721e3dc2ecef15e3a50b0c71627f89397a0f6799ea10214a8b85f92310a204f724e0d63fc4088b8f22b84ca3a34c08e5e8c31fe45c8091d21a3d88d91307b1868b8ff31c474fb04c8850d63c4c31f649c829230f687830cf70bd45c284c724e15e15ca51f62c51f05ea2e12c7f88f8f60f67b88111d2ec1ecd138411c388851c21ec14a1ed2321e9390123e3ac8b88b9e20f67b8fb3ccdf))))
(br 77
(br 115
(k 8 26 0x1de10f474df0f124274874a461928aa262144c84289947444cdf11d28458a4a23a404758af2163ec3a4ed3f42651f034a3a2746e90d1da3ad1111f13248c8684b14a3ec5b1211fa2bc8791f1943644c95a23e44c879112023bc858fb1d62b5270af1323c475a060f61e4319f20f62044e82751d16a5c9e62424544e8474f71f643c8530c2441ecfd0991e4859c60bf2144e88e9321021d6429fa0ae37c75a2a8c8484790c72444649d1de192578d30c92025a8eb15a8b87e85aa264542a8a517223a3c45d8eb40c7d90123e1111ec788b11d647d2715a6a8374869012328e8e904d3f4204af4243dc2648b8f20f6204af1a6464db045c7b2442542fc911a63a8eb3841d4264851c238cff)
(br 122
(k 8 21 0x2464c89d1de17e788af18e19e19e788c50812bd1709915e708908af3e415ced0b73ac3142b95a1be2fc63861a1e3ec7883d8f110a6785d9de13a7988b8e543475a3a23a214918f117e3e4628af42c2043d83d95e6d87b8c70f62dc31cc91ba3ece305c8d90e68e8cd1fa37436cef0af31c5f89d1213c41ecbd0e32b475a4e17e15c638eb34c1cc348811861322b43d8f23cd0109905d9ee45c8590a484809fe0f21ec3988521a0f228523081176788409a63ac3c46d9f6384d5)
(br 139
(k 8 18 0xc528d1d0c5274474f710947c788e30fb4447c82a4c523a38c879111922b50d07b22240c8e8a11fe8084e9821fa2752110d12a21a52a161f64685b1223251f17a23e5090f1d623e4a8ef09537447c1ac914344243d8914051509509143415cef1f60f2898c115a3a4af10f23a32418a6a8ea23a4e90115a8c8c93447c8199d63545e90b09d3a46e84895a2942d46289d4742948e9de0911d4e106924647c889c60e61e4db0810f280a4a0f20bf3148517a40c57857125274858e30a347c28c579f6404f3)
(k 9 26 0x8191f226619be12a7f8ef1e23ac0951d43d9fe202102908809d2618808991e24241fa263ec1ec618ff18c2143d9a63ac1ec709c6095082648a542cc70c72bc1f62391f1de3c43bc868fb1d248c264628af44c434e308124634c84a1e6388f9f208514663a162262547e8e321e4443d9fe12a1e448881484cf0cf2f433c38c8e88e9b23fc46c691da11a8898e0da77828c8d98e81848a1a2161ec7d8ef2bc758ae1be1b24c86c8c31ec1a4e11d623a214888c60853b419489a223e470842a1216c1a22a4853fccf07d9868f87895e10933c1ed1302b0a61ecc31823acbd07b15e11c46a167b8238928693dc5087b9de47c888194f72bc7f8578ae06e5f8eb36c15e2388781ed110cf186428e124a5f8e310f3643c45f85b2bc8f9ee3ec779e60f61ca469211021ca428728e611a2845f8dd08d38c3187c8f31223b5131de1e27d84a86d132908a50951e51505f899455030e53ad0d234e50a13b4748f922217e158749321ca12c429ba3ec1a4c911111f3fcc50993640f67f9e22f442ceb0991e2898ad0793cc2644a9c29282a8bf1221e2222628ff0ac848a50a117a3ac818f11b4709fa08137c8687324a3c41a4f71d66d8428d92062641b6779420b66e8799f610a264f104e97e3fc2d8ef48c2844ca3e0f67083491f14212a4299e12a204429aa1c233cc947423e40895404b70af0469f24948799e222638eb0f92dc78892a161b618cfb08d0f642cf707b3fc2327d9e6132354274668db15e8aa461b2244314851423243e4af176304294c709090a668889fe7e86d88ca220ea2350b0b712a918ff2fc34c33c7b11a2444a8690db1e642c748fb2bc608ad2f4294348d50b933c638db1de1324a87b8ef12a3ac6089911a8c82c8953243a52110f3cc1ed014742143d87b8572bc7f8bf40d27))))
(br 61
(br 146
(k 8 20 0x11a11a3e86995a0c9214848691c25085097a2425c9422bc808f720646c628d918243c5490211a2bc7b8d71be28c87917294828518a531c40470859102294294a905d39433d2110b0a52047297a1025c8414bd2c42bc5688d1628883e85716a32c5c91f20a444408b121e649221e23148c90f1fe1f42443ea2630c3b4a51ca10215c908c71e27a83c97217e234638a51625492a1462840f4951ca6a84681990f23216c738f7254425230b54142a481095294888e138c3543c4ed07d39c3dc56a461222a4ef11131c2b4af0ad45c39d0f14a1be2a45797610215e5e8a51626b85788d0bd3f42e4ed1de35cf308f8ae43c888af18a30c78a0a4e8468429422b46a8508912a4808d70a91f2528488728853c4618c116a4a84887c88516a4a9761222d4728a1222688638852051d)
(k 9 28 0x21a39c364529de21a798869f621a748434c516a254f10650cd434849aa374274f50c51ea42c898869b23dce110d2166b8444911462d47a895404264f910b1ee3e4688fb21e31c7784c97e42467a0a10a2348290d1f243cdf10d13218a789050a34048491b1ea3e44e895394202898f518a30c234e10a331c3c4e50a3354938488a318e3949390514246c46a123e488a3e17218a4345a9c2294619091ba1468f91310d3a4668d720a2467a888a023e4ed0851327f84a89938c2a46396222e46c7690908549c7c90123e394b70718ed2164688509d4446d8cd2022c4828913f44440f2578a52444689919e2dc7c876911186174659e611a27439c5292249c4ca2e10a7f846a1608e548b112a8a8518811c2324529231fe3a4798275172463fc8591a21a4c89510b1da2a45c91f2847c8b10991be34c7da0a11a264748951968aa3214a15e4688890a2042bc991f20c28684090121a848578d51b639d1f18618e28c4a8811d244c20454a2e36c7c90d3b42046388d176284d10c31f64246890d10a728578570d62ec678e53bc7183e8e11de38cb70a311a6f8519ee1be254d71628e8b91423446990b1226b84c986122849130a115a244f519a07d2650d0ed28c18c548b92164284898e11f414858d51ca15e7a93a3e4204548a50a9244518f709142c42a3a15227452a2a23a7f8568ed1e24342945310d1f4668b51862a433c7b8ef47445c2fced42c950bd14a4145090d08e90a3eca311323e434911b65b84a8a319615e509be1222a48e90117e33415c5794a36c868a31f27e84a8a914a40c3f4a11b21b24148a8c11ca4c83c94622e2647793a0c12644e9093cc4350b09922a2947ca261322048e8a923e1f4519091fe294f71013242444e9f60c26da4e0fa214678951320f22548ea2a1da2647f8cf4142444c8c321e868d105c90a7d96212a2743d5270f5214689091463fc7e8739110ba28d1d38d21))
(k 9 23 0x810994443a4469821825c8529923442ec8194212a6c88e8cd48c2150b202111234f90990c7284408a523a1ce8988e8ca42c6984e97a9087d82da42364689232028f8234a50a11724ea12132708588348b133c888528b10ef265230d736c35ceb11111a2644ea4e196444ff08d0fa474f703e9aa1aa468cf14a345170bd19e19e294bb2fc1e44a90d24a2c4829151fa2f46a96e1628583a88e86919e469c210b11a8b8e521a2c46a842a3a64a2e314568df15e2fc2b4dd05721a718214413dc2fc469de15a2c5230e32e43fc3189d11a15c6789515e1fe56a321fa4746a9231f211a5e8e316274845c8d0f311a8c8e31823fc918a50853e4284b1494234679231626885882b91a8584c9e238c8501e1146885712a1a46a82950d2343ac8d8bd4247b83c9111a22fcf92164147e96e358388a113a2449186f92a7d8688e90990ae7c87f9c213a42ce50951328288d9251ca7885f9fa2167685f9d60ea0c6469ee11a264ef09912a474768fd09912233d2515e3bc85a4610f234df0679226d88e90b09115c878db2e4464589f63983c46320637c2c4858fd33c254ff0633bc3545292711911a6985b1ac234f306b43c2347f9ee0e61d4db1250d611a6a9171fa0d68e8db21640cb704689518c9290315e7d8244cf1fe42c6d8f312a7c8628e52b43cc3590b0951aa6789921e37c6384c9ee3bc898ff15a13257a468f86a82b49118c7c90b404a3))))
(br 49
(br 142
(k 9 24 0x22e31c31c3f0a115c7f907095142738638793d43943c9862f42a4df0951426b82845746c43ccf1ee1e64148b87994208e1da408991c21421b8a51fe1022643f0a542c6e97e46c2fcf711709e0fcc90bf0ea31c788d133c47c2246b9423145283749924e464628ea33c6c8c915c28439c7515a0e6668df2f4a304a842a025f8e51ee38c6e9f63ac858691e6374718951ee2784a9de22236c798e706e3dc548d937c0f6279ae10a7681391746c13c7a9fe0851b2279190ea43ccf0bf13a8f82787e1462742851b15c9b095152294569f22021f441c4c89b2e45289509b3743ccad09b1421322347b1fa7484a89911a7a85088512a1ad190e91ea4e8729d60a11d466840a1e3645e94602126c4e89514a62826ca13442043e86f9367184088d1427c95e0851ee1b237c79057274214cd08535c35c8ca4e4d8275151120d66c8ed07d3dc8b8fb0d92841923087933ca31f207e26d1f0a110a54890a1209b214548428571ca45c8f905142518f51964a83d88513a1ccd32dc2143486b0e22945887512a20412a7b8f61cc214430852a4254384a30e62c4549ca18e3ec890e1264214408bd15206e5188906285e4a8239b215c8f8991e428c4aa1214631c28c79236508429a614208e15c278bd23e46c9b0a11363583c8e62d46793a2b525)
(br 146
(k 9 21 0x2542b8e113a678c110513a3743d4ed0573fc8f83b4893541aa448b1434b708592a1622a44a8d5111274cf0fb1e215a294e11da15a5089191f1de6484e891102254f50a321e7f8568fd18a2746a9ce374254f90b11c23bc6e8f91fe7b96e16e13c50a0a3d828c7f8a50ed254324991ba3e4828730a3284b715a35cbd0cf14621e1cc518eb0cf0fc2842d9fe236718788c947cb709d2ec0d743cb71424448f87089d33c4f04e95a33ce708d96e43c3c9271ce0f26b8bb3bc0e63b43c8d52dc7f86a99e122709ca0f23bc33cfb1ba3e4738b523e3fc1e4678ff1ce708d73dc08e39c8f85d14a1d4829171ba5b8d51ae41cdf26c0ba1d49b26c769211222847b09130c828409aa1aa2423d94a22642c878c30ad484778f326414c399d21aa146408951928c83987b39428c329051aa264838939362b4bd07d1027c8828990e6102648e50ed2424147b09935426cf91867a87c9521367195e1120812bc1f93613426c5b0cf1f2428ed06b03c8af1d47b8ed26c42c7f8f91ecf50814142b4448af1a6274528529468b82449b3843844489d32c26c428b51462a426ca50ed2243b49d47c2445789d09d1ca3dc8b9231fe2e4829271d647c709367385789d10510a1d43c88926d11041c7526c358a520a2eca105d0fd26c8c8a51da3cc719326382242b4951ec5088a8528f210a3e83c9ea0f6708fb0bb15e768409ba4d87a8a53ac2a4509a60f615e4da1e1da2bc2243d87915e49c8f88b9024d8a933431c528750572bc9d09b15e2745689514a2643597a16e3546689d0993f4355230d545c0accf1ca0d7294669921366e87f9da0564543e9271421e4bd07b1027084d8a113a7d94607b254428b1424bf)
(br 138
(k 9 22 0x2144c84c85687795e41c8590a518428409463e83bc991ec334568571da414528df2242b4868768e11f27a85798a0e65c82388114a42c7f8af1968c8dd23420e1ecaf0d6384768a527428c4699e0a108528caf14a2651708898e1e4849131b63ac778508e31da444af11f0f65b87321e3e4910a13ec1ec5098620a1cc3c8c91c6508e51da3c4428d90ff3d42222791b3bcc70f30f2758778ff3dc15c279071de6b86c8750f6234428f533c11c11c50a02878468c920244c678eb1f60b6234778a115c5aa3e23644c758f31f24347784ca1619e7b9070dd1de8b86698a3fcaf0790af2345b8638ff2d46e8fb37c232808629ba44c2263e9272bc8f8ef39c1024651307b14a808fb101384618529de37413c7a89d48c1f47aa4e5f8509270af1e4a926c26c4288113223415c0ea4d96e45c758b51fe5184288d1329382b89917a2fcad0471b2548878a316e508518bb21e32c8386b20218e3d92213a26c15c1f4758e123e5b946284e709908526cdf0f70690f24d8991862a42a8ad1a6398429ae09e2b48b90d29426c3c8518f6444939231523645288533d21)
(k 9 22 0xb50a12226a8919ea242858509ca2947f82d4618ed444274468991d26a85c87d3fc354cf1ea3d8eb09919e21242c918ff3b47491320e3dc529461322346a8e71c633c1da40a020ea44cff0ad1ea3fc8da0e4d84d87b1de3fc15cdb1231366a9270ed42c618a547c1ca8886d8ef1ca4d9211861366a84d89947cf30cf08126c5183d8a33543b43994a628628629da3d413a28c7b1366a85194a1ee1ccc345c26c204f520234c3d4889011ec124f108f9b651815a32152285090a114626c1a4e52225c84698a0c31ec35c9b09939c8891924e6884888d0d528d1706b1fe1cca50b9152176508b5334c90f309d2262e51124643c718a51fe1da26c4c8c321e8583ca421b65685690735426c244a3132294d12f42344d8c310a3ac5c86e8b547c0ac568e7204234f51e21acf90730bb136136398eb4843947d8f71323fca30733bc28c3dc7b0e647c8997e2a4848d30a50e628c568e30a52548483d91a13226c469ea34c234e90a3136344c507d2a4af0a31360f628c468a92bc27857a1238ce70ad146146409272462a4528469426384d85793231c7987d0d61ec7d8a337c1f426c4a9091ec398fd46428c1e4728d333c7b8df2250503e936264b703d9120e64a83e88517a2b49b0449021f45287311a0d746c728e71763dc9b15c9184e89b38c28c4d9521364884a89b0e31f44288d14a274444910951cd190951362145489d43c2fcf907d07b2144e89091a63846a264045c90b1fe314268dd26c26d2302691a4a81249b2441745e93a232204e30734242444a9860d65284d9013e4af1210ff28c3d47b07b424899da16209115c491f20923d9232023ec4d84688143c2bcc307b2fc718b745c3347a9213850d))))
(br 61
(br 91
(br 142
(k 8 20 0xcd1462b86d10a1e22d87891610a1b4a90709da69811c7b97e2c47f982489fe2382d047384308f917a1368f8cb12533ce50471462a43690319647c67a2a152214459de23e0b47a8548ea08e5e9be14637c678d349c16c548848e61be518cb0a91e23d47e8bd22c28c6f8ff30446d150730a922c749ca1622844d9011968184a89b17a7b8459a627867830c571d41d51b15a08e778810751941d46b0fd32c7498e0950d60b40d89e8784687e97e2846e8d31e243c1e46b09b4547fa2e045a066286b0ea2c48b8a123e43c808cb1ea828508a50a135409e4a88140c6283290a1a41d4204570fa36c83a220fa2543290d21e1ac6288539c214cb09508e7a86786b1120bc629172f42944a88539521)
(k 9 22 0x2a0c41185b0fa194618fd0df284244459213648f85e8cd1fa485031a212222ced04914265a4e2b96210a8d8c50b13945689392243c4648d9de2128088c95224e8988c9ea17a9184888b47c658828738562b4414c70cf3f4689134850d1010e223248c45a0a2f46e9271023f46588ca3e7082687d095334464ad13a21a5e886a262e4434ed2122427a83c9ba091484fd1c243d1104d9ce364368ad09a3ec3d4918ea43c2d88524e24e2b491a0a2361ea859270df48c5697a0f2234768d347c16c69a0632c3b47f9130ea2142451f24e12a2a46192339c48c7c9ea3652109b08d2b45286b13a254838a91c288a2a0e21ac4d8dd45c0a933c8299a0a9275231051b4334918fa19a3c47a91a38c1626c9c218e414649ce1362545489d1c6394428ef4447c811c3aa222946491f1f2414708572b420a4d8bf23e09e3a88287538415ca50c53bc204c90751624e84d99e20a9083a9ca1c25485189b3e4fd03a99e12a178a30d516c28cef06d0ae5f83f5051f63947092337c364204e10f23342c9093dc2545189b3e42142ba225e8408e10ba2342a4809aa152878d70639b23850508d42430c549111966483e85b116214bd05b0e6214708cb3e50d0b91ae4347d8f71961467085e86f8fd2443647e9ae1ac370550911fa1ba2613a2b4f507a9fa8784d9fe8b85888d1022848584295a22c42ca50b13dc3e4a90a51368b9ba22238438c869be22c0ac708a146c334709521c28b90f1ee40c284518a51ce7d88785492219e668bd20a2fc2a4e109d45d1306c8ae2548b9210d71466d8cb3d43d4519f211b3d4548d522e4348191f1f6638648e71968085689b1ca22c51850a0a1167b88794a3348b9fe14a384c53b525))
(br 95
(br 146
(k 9 24 0x26d0115ca31520ae8c9c215e7688c9aa4844650509395e1e4d90af3c41191cc6c8ae8885089b12a7c85784b14a3fc939fa11a26c4a8af20a0e68392744c848254570d33e43c8fd1da4748c90935c224549c611a2bc2bc812022c4c104695e1d45e8ed1863ec798cf324254579b610a152284489011b22424a8f120a3f45719e38cf504a8910df234778fd15ce70a943c284838f309516c384d90e149c3cc7f8468ae49c688ea04e348458951e67a8708a11f6244459ce19222c468891628282550543c294db02b0950564647182e3ec2b99e1222544149b2021a4588db3043fc508e11ce33c8982992222cd70e70891d48506c9222a4458b1182214f70c70f326c529051161da449094444f0a11ea45445c811520b67c88284b1cc41ce70d931c3b42e88d43426c489f61028485486d20a3341b51948c152919fa1467182c4953c4254448d11ce2f45099212a2a4509fe09b2f4768fd1fe4282149b12a484799b60d326c5089144447)
(br 138
(k 7 18 0x13215e4087f9aa1c22b48b94a09e15cf90812f43fc4711f1ae6d88986d0e615c2784710f0ea3348d93618e38c6f88b465231231166184487c84f26c5691711615a4c9da1362bc568991ba13c238d14442a4278db08e15ccf11d2023e47a8d91ce3b4888f1254bb0b6264858fd047214738a50471325e86d1a214a8f81b49544c3d4d91aa9085185793622c44c99073a3a4248892a82889842a3a588278fd22639c254528991f645d2115e2ed27)
(br 142
(k 9 24 0x768f712a2b44647098a0e27d8d10891a21ac3a89535c748729ba0ea2ec7b8d71e249c7486b39c13c458a512a3750b0dd33c7a8448e924e8082447536c3dc2046788e2a439c852163f43584097634411ced0470bc0f4570571191c46e8f32bd17036879254268f306a90a39cdd0ae8685d88084a89e42c7691208e728e70af15c6d8cf44c20e49c8b88e2465782389e3f43f45484e1fa2b84a854936434448a53dc2bc6b0729523f4918f339cef04f1be39c45cf72121469390f2223f4808db38c3c428c4f16a3a428d271ca37c668fd2027c822c6d1222a4b109503f434688711f63cc748608ed1623ccdd09510a2a457a02186142668af0d23c4529de14a1f65a8cd1e63f4f90a50e23bc7d9ca1ce42c39d011f61c47990f1de44457a0e0a62843e8db1ba1ac688f31fa2047486e8ca3c4f50571421f44482b8ca42c1c4ef44d2106695e2148f8991161aa11c750d504e11cb512111a324f51ca11615c838f31f41d44843f15a3bc359191e249c459ce1e626470a1a1462647d9f20af22c2650f45c47c9192119a394939c615e39d051212c4c7)
(k 8 22 0x47c8da3e2b48da0a20a91882a2620a314d510536c254569ca2c413d271053a43c4899ba07e878779071ba3ec7291f12a2f4899ea1463dc699231be7c83a8fb20a49c729171aa2c50141c7d8ef17a2847488d1052b41350124e374678e312a2c48f8f544417a8b8ad1ba15a728cd11731c778f919e2c5190919171d27787494a1c44a8ad1ba20a808828a13447c882a3233c424e710522e134888fb1f22f445cd13d4394828f919e3d5133b41c4414ef2023946e86e8ef324234f90ed39c415110d72542462b46da0a1e4728fb3d4588cf17a44c93a4208b1c46e90112322e779130a5444718f9105484589fa0ef11333c4a9013fc1c88d0951222246288d1ee6485784f1743246a8df2329186b87ea326187b9232f432426a0e15e3252704f0ae6d8919131ba255210bb0ae33c358e30953dc2551f06b12a8c9ce18e15c8b9072323dc6b89544448c8b91f12a44c2a82ba12384ed1212c50d))))
(br 87
(br 142
(k 7 20 0x1ee28c328938c73346d9130c517a3a88521e1ee5a82a45311226c2790b45443ce91e215a1ac368c51a62e5050c51021945aa321d2414458a11366a8628d10ca83826cf709b33439cef1d228c7d8508cd34c3b4a509b36c2250539412c39c828c70fc31c7389e14a838f74841943e90b17629426cf708b47c809152462b4d712305d164648d11ca3a43fd211b6116409171ae3c4f5)
(k 9 25 0xcf0c93ccd70c941c1ace70993dc1ce3c4468ef1ee648df1f6918264e720439c3a4db0e73245a81ba461e6729072f42f46da2e05d0cf1d4c9212274919191ae45c7988d31c142234c930c1ce648e50c936ca50ff0a345c0bd2318a2945d8f30e7274d50450da0b44690d22a05e43436a46246548918c917448c799172041143ec738ba32c6391734436c4d9ca1420ea4c88b3fc3a4669aa0e726c8b84da462745a8d51025e82a4ff22e274a538424e5e8f50c93342e8649e221234ce10a3194394a107b9c236cfb0e148c908a50db3548aa162644d9ee21e8b8a50372143586697635c06d091250ef314428a542c33c324f70f73ec6d9091363648589e1ee748488a52125a8548a513621a48a0207e15c81027a4a3146b97214a15c6290121633c3585c90a638848b90e74947d90f1e645d0704f1366a83346398a3549293a13226c35ca10c92942150920e354629a221236c7b8d508d334364d710210a5c8e921627515444859ee31c6b88d2063a4908df2222843dcf31131425a82b9b61426187b9fe1e62847da0e0b643cd50e52225288890939c4943dce107522643d091ae2427f84c9aa285230411e63a47b8a308512235835a2608947cd706b8d673836c6b42c6ea2e05626c5d89d19e384749191863fc8b8a92427a8849130592342d8d11ba8a9da15a21a1b490a4a43c688371251763644950d196294d711f3bc49c8f8cf06e344c50653b422c568a514626d171231fe49c769ea0ed3bce90e91924246c98e05e33c368bb0d61ae918ef1d28083589b41c13c0e87797a3847486b1aa394b906b1da33ce703893219216c9121e3bc8b8fd1367b85d8389b25081e88924e1462845102f1947d85c9ce11269a1608b2f4688d91d22e4728ed45505))
(br 43
(k 9 23 0x12520432d050509a67f86c8cb4543fc23a0e1742644d8fd20a888354812222d869a3a22e2b4475213b42042d8ed09b4443bc88a064747f8cb3dc244244811363cc8888b0fa73890840a4a4649388b9ee3648591523a4443649b1e23f4f50ff15a26c889f609b34c0f8472224749085b1f632c928e336c41c4d8b115a1167b9920f507c07c2308d48c238790f513437d110bb3bc0f27a83f34c26c889f624a222828f921a3d45b0849270f26783c93a0ed2750d09e08a2c4df364154398b91c21f44d8fb04746422c1fa2e1aa3844da4612a2b44e8fb494e70f521a1e43d4ad0792748582da120fa9384e9f68f85682d8ea1362244a8ad2129291119a2c47c83a8991021f4848df22e3e4668d148409e3c8f72125da3a11a1ba4c8df21a3ec8384c9526584e88d1167e98e239151964048f90b2323fc4145b0a3294454db19214211a4d90b48c2f43fc9b22a42c529a60e62ec6d8d922a8888a9de2124648a8c93b41e448c3283287d16c3c82a94a1226fa0a1322c44e8d922249c678e31b6454471a21da69850a169088a8ed14a122908db192444fd0ad11f16c85847136246508509da0e52444a8f91366c9110c908e5e8918471f277837cbd34c16c5e8a1294116529231a665a4a13640c518938650b63e48592347c244d91231b23549091f2c4888cb43428c3691508e48c34c7309516d1d0bb01784f495270e60b6374a309d3b416d1d10314612a4e8d121a3fc3ea420a633c7f916116414408519364748a9a61163f51139cd7)
(k 9 23 0x4244d87e43c3752506d1523446e9be24a358928dd4840f139c88a4a678668dd1fa728678c93d43847a8549171963546b8df1ce405253b40fc358b119e3bc4084d0731927a85b10a1626f8cb0994451d07e936264ff0911362746e8bb21648c7a891a3a32c648459b28289286a91a3d4908cb1212650d0839ca49c6a87288e32c7b8e716a6a9031ae474354ed1e60ac4e9111762b4688568fb39d2511d14636c5691b1da8f82544489b4951309123a1e456a4205b41c898e92420b67b893892936878114c90f23546e8b51c216c4709b36c1ee4489b34c15411c691864747085b31441c3dc9b3ec144808d50fa44ce74344944e88e9467e84a88b125214488d11c242c7e91119236c444668d121a3ec628c91b63e9013d424a37c749132364a86d8c92446888f93620276911196828198470994841e5071ae1227385b16a425150992121d41d47482da423347ca3a1ce40c90a4e09b454e11213943e4908fb1ca798469ea1ce47c4da0a2426c8268d910a3cc344f50f31e4324510f5384244568fb14a738548951f626c4285148c3544a89b4152512511d224cb0911362651105113233c7b8e90f235c26d051963cc2c4e11ea48469a1a08526cfd31c4f)))))
(br 69
(br 138
(br 107
(k 6 15 0x234471fe11a678d321639d171be2bc196469e6394898e70ea3bc236469fe222204c31111da678ae11a8e84087584d9e632c698ae3c42b51307542c1d52712533c2950f23a5b840823a4a2bc7390d19e44cbf)
(br 91
(k 8 23 0x3148e815d23242214dd20e0d68985ea320e53148e89114a3bc568b923243d1f08e97a3ac778ed1ba44442a1208526c56909122294d111117a9385ea1a1ca3ac888c519e3fc8090d23a818e90bd0574048e880a0a0d68c8829d249c869ce0c91d41d45b03f2fc274d30952342f4dd21a3c4938cf3d458a321466a91124e2243c848a1207e648e91e21ba2b49905b11a1e478a2e1aa868468688ae3eccf0ff2940ea1ac473f412c2d8570fa6183584c9fe48c778e91e28986184c8b676a4a1923c43acbd0f20291d4368810f273886a061328884ea4e12a274d30d1414e10bd06b3d44684d8f24641f4c311f3c42f5051de3b411c2590a0c21ad11206146274e73cc4143c8990e63b41e45d03f1d47e8dd10a1c48691708d0ae1d43990d0e2698cf23a3eccb)
(k 9 23 0x3bc0fc509fe464324588a511a7381d4e743c0fd170951de2263bc470811fe80856a3208e8583a8b11326e82586e5f817446c810e63d47388e6184c99e21e2fc779d20a61923a919236214359e606b0f30cc31c798960ad204c311138c7b88e33cdf21a0c73cc829421328f8bd2427f8678ad3dc284e90c738c758254ff32c33c50a161ea2b46a90b3bc28d0302c44699a3bc7889d31c6e9be0692ec3ca2218e2746a8c51f2222468f117a738748ff12245c738df0962042ea1a0c73350707c87d31c828408d61e4888ef1221467b9073f4484648eb1fe44ced15c2646188d0ba204314c9048c8d384588409920ae4c8a50e70cb15cd50e723e214c331c3d4f30993bc15c7f9272126787e90d17e788274470ae18e568a51e61ba73a2215a0e61d4470812fcdf0bf08e08e3c4c719276a4a196324344e118a404324688e320e618708991e6192728fb33c1c28f9f21e66a82845f8fb3942ba3237c16c6890316a4448b8f923a7686a8a51e644c4c8fb3bc2043a8fb18a3cc469070f3464e70991a238c8c9ba11a3b4889d21c232c8b8cf11a3cc749ea0ba1a4264ff10232c528d51d2868f10c70553cc6a8dd1f644c1863c9fe34428ce70c33bc7290b3acaf)))
(br 142
(k 9 23 0xc722e41c8f83284e0bc1b90d0c722e40c3f0473bc7b8d712718e44c204ef0c71de8391f19623e49c639be4342fcf509909e6b83a88d3dc41d1730c08e1191d44c8e322e40c3f03f12c264bd2fc1365f9ea10217e4c9de1326f85f8a909e37cf708d35c659fe07e3fc2fc30c8131c4e8d709e2a42fc239e209e8690719618e6f84d8d70d22a4868c90bf204d539c2344c8ff3cc1ca0f20b84a84e278dd04f404162279ea09e0d25da4a09e09cd1075132939051270dc1cc3aa2e1522c4519ee08d0ea1f9ce09e174518cb3246399e09633c07e30843c6130d1905b45c0ea8c9fe102374e70693cc2045aa020d2828258c91fe2047990b3d4af464778669aa2323a88c90a35c909271522b46886289d404404d30f3232738f104f0d216c468651e235c36a1a6f8791e635c7b8812fc7791f2227088d10d1366e87683519e3dcf10cf1de2748f88531c1b4358f721e7584349b3ec2744c8eb1a23ec358d534c2744689139c3dcad08519e264709032a5250650560ef11c3291f31c6ba1608e464299130e713c3c50d23e3749504da46244868eb24e23e518b10f108e33c9509b1466a87f8888e6549ca15234c468e71ca3744a867895354788569f66585186b0bf2442f4f71f22c428c4d992162908cb1ba0c21ad131214041b43492a2b4f504f1ee3641783145b0d61b82799609e7987da160ea808cf414b7)
(br 146
(br 103
(k 7 14 0x2c4c919415c8d1ba1aa28cb505739c1ac2b8b10ba2786f83591a9187e85e8ea1cc278d934c2b0fc2b9051112bc7686f9ce1a6264ff0af2227982ba160af3fd2331c06b48c8885631c27a1209e0561f97e09e2fc2b8af206424fb112688751b239c7e81b8fa2ec36481099152254629da136254588fd2e41fa2bc751523743e9921528484a899444e1)
(br 95
(k 8 17 0x3b411ce704742c8483aa0a20a27844d0b2121f87b9321ce19261899112204698b11a23a4e10750d22644089d21a38c638f72369184d870896204818731051546187d0813342f4f53fc2f41d43f0d207e4686196209e4ca220ea15a4c846986204d70ff08e12a2646187e41c5887fa1a1ce76823a168b83aa061d4d50d22642b49d09d364364e10fb47c464811011c2132848fd46c1ba3a88d1da888448b10d22650d0990e22050509d0ca1848d84709e898308693d41744c8793c4b7)
(k 9 24 0x1be618fd03e34c7d90b07318642ce70f712c4440c4658953fc3ccd72161be618d907510235ce715c404448fb1be07d1f0fd15a3750f1190a518608e4c81f31c6f9de09611a2c4778690e147c888bd2062b85e1fe11a2f4588ae47c8786e0ff2c415c8114a26426c4c9c2226858519e64243f0c90ad1d45289e1be818da289ce3ac206588c93fc4c9010e72b4324918ff2f4374739ee23e2346287920239c7b8d918e7984c82b15a859071520858ea648a920e46c8682e9e67d88d8dd07548c32c739623645485ea166a849cb11921128f87f8ad42c434f71be1aa6c9a61ce37c7a8d909947c5687f8ad2f43fca93843f42f4ff07539c7d8649e634c3fd0b0c72b4254588ad3d4ed056528571522542a4b10bd2747a89915a3b435d0d02b0ae7d8e50d91e61d476a0e0dd1d44c85719a6382887517a3b4859aa11a2b47d9093142b44c8dd385111210e11d22686b02f42c222768ea4344e82788d06e2048698a1823d4658e740440c659521be13cd907992315d1f4142345289513a22262852a021c2548d51da0ba3b4fb09d1fa4347a8ed1c2829e21fe24e6288d0371b235c6d0474144c823a0e08e3f4568891b22c48f8f24343fc3fc3f23e37cd30f513a47c7b8951da434f145cb710524612330cbd1233543fce10dd3b431c939920c7324618993cc21a799e20a50f23a4648f3226618529fe888234528ff17a2b8469e615a244788e930d170f52262443fca51c220e235230ad40c799ce1aa3247f8e714a35c828e11d63d4294568ca858468c91ba15c5c8d71b21c28595217a2b4518a93ecaf)))
(br 134
(k 8 19 0xa51a4cd144398ef23247d210a52641150504535c242528ba42c708fb0cd0bb1e66782e9fe1aa738df0d728c234e910b10748c798911f639c6f8c54842945d9621ae2944c8df1b23ecef0a51623ece515c2f5130678d30ac228e722e3ecf7069095264174b12fc2647f8668d22c46590131c8124615c8985d0912647f87f94a14a68844c2b30c0ad0b0c322206e528ff31c264488d7384234fb05297a30c6588121e3a47f8f345c294468c32a415c469ce3d4af1191211de9188f9fe40c658d902b42c2fc698c31fe42ced04f39c294919e619e7a82b86b0d23ed1107d0e66383652138415c1cd112463cc87a0a45cb7)
(k 9 23 0x15a4041fe858d10fc8b81f84b3cc628529ba2262f44c9d22162942b48097a216649231d2132234f318a2261d2468b514a42c3cd190e147d170991e61a48b88d18a204c715c0d84f1d63bd110c73b47088790131437cdd11140c3b4f31113fc295070c711a7e87ea2e18a788769d20a51a4408e93e4c31010f93448191f1c61424052122e1ee7888f99a16a5c9070358750ad191f61c21e4908d110a3f4c508d3a4cf04285546415a52a0214a6e90722e3a4294d11c23cce7032d210cf46437c67a222b414c6598a1ae7784d8652bc38cd30d1222788ae19e12238caf0af2f4898d305737c6ea0215e1966885289940415d110733741e43aa322781c24087c91a30c572326388097e1e60ea2347c92311137c718ae0d62ec4f05739c5f88c99e42ce90af232294628bf1113a48088111c34433d191ba3ec648730d11231963651946c69847c2f19e41c8c98e232778689e21921d5010f13a4b70310b62547484d14237c2ed111f62bc72840a022fc234c70c7344136808e91a22fd1311923e73888a427f87484da0287a0a2421de7483b4468aa2040c8e31e20b43e4691ce295190608851c68c99a2323acd90dd1073a41f5192021a4464cd41432c68a126a8238679021924687d8e71022b8ff075354254c305742c798408ed17a3ec6489523215e898e907541c204ff0a3152344799960a66ea0a2c4f5)))))
(br 57
(br 146
(k 9 24 0x1f91f01b91d3fc23e1590119634c8a87e23e6696e16e3fc4712323e3dc1ba1e0ae1a40ae1587e11c4c8a519277816c23844a460fa738d32dc8784da0a6f85b8ef0568581b8570ad27415ce5206444808449ce1ba5a8c91a60568d99e0f715a1423c8cb19234cb70851132b48c9030ea6786b96a39c33c4487d2466f89e0dd1362b82b89e0962390121e394718d708513635c13c8d36c35c1645748c35c8b88d3d42a4158c523e85846a0e10226cf70a511a3646089d132224e72bc105274518a1136578e51927d84881385726439c8d09945c1fe4690f0fa2582ba160965287f9023c8f701e39c258f520245c8f90b232112264ef04b43c918cb0e721e7f8d32dc26c469be0261022bd0f0961ee5d9110992d45c92723a34ccf0cd2c4c703a871992204468bd0fc2347f8910fa36c4b0a1136136408d91222245703f1151d4365172023b41f4f7086a465e8f922238c828db1a65b84144f2c436c8a99e5f8428891aa3e45090511a848568c921e4448f8d11b210a848e91f2404c3)
(br 144
(k 8 23 0x2320c50ea828ae095464e71193941722b8e7226918579b64c8571961a4888ff1b6334768bd079234f50e918e8584288120a808628a51aa3344e8e51ea688828e737414215a8c8dd1a2578f524e35c2bd1f20215e8584690531c294bf1e2334fd0cf1ce15e2b8d717e12423e57a1e42c294c70a54050d1622321da2b8dd24e3d415c752028b85687909121621493901102868bd1fa32c8b96e0790b74348d0d23ec14646c4e8ae3a8bd11328416e8983c91a7a88983c91a204dd05721a5283a8a50c22f5011012b458a3a10a31c3a8ad20243c7283ca3e374c308d09516a2464ca1a4146b87d15a1ca6e86999a3b42dcbd05745c3943c8d315229480a3a30d15)
(br 142
(k 8 19 0x2fc2785f9fe48c234528fd24637c3dc518b91fa32c63a2e2b81f85712c2843e45736c31d0b03e885404738a11aa2b4749170853747a95e1ba19a748f51111a4224748b52063a844a1a12a3a4e30852e42bccb1f21368099e17e1f4308ed16a12a2044286911a384af0a335c11cad1428c8b1202838808c22947a82ba3e2128682b8c907e2e47d08487e8b86507d41415d2710d2a42a43e9ca0fa45d1911923e768409f232cb70f91c2284428ad21211a748dd1ea404c3)
(k 9 22 0xfd0853742044289515a88823452a224246e98a1ba7c826cff19e25473a020a51ca808dd36c15d170fb17a41c6c872a264044c9d20270ae4c88d3d41c2344f51d2204d50588e907533c718d91da47c33c5789d1b247cc515c3ec8b92723e444659ce1d26d888a460af33d0b0659022c464a021366884887d1de3b46f8bf3750504b0c51f67388f9ca1fe639170ff3548282b8811da1f47e88912242c839b612a2447089d19a424468ff17e354cf10517a2345f8b10ea36c7f9ae0af264468fd3d491a3224e47c8c9232225b889844cd71ce31c5724e2246d84b1246b8cd14a2ec29440a021127292310b38caf0e302f1f25784d87d112244571050a52bccd10b0ae638279ce8f80fc938db2bc1026790707e37c471ae14a638469ce24475a1e1ba15a394a520a3542e88d2fc46c7a8cd1fe31c6592724644c8f8a92dc13a204af1b22dc80a2e15e2fc638f524e2dc1f4a30af2144e86891a15e4486d9220fa4aa2212a1a4408878e31f24c8b71228ca1a19e3945199e31c3352309b36c48ce70e5284748ed1fa3bc5703e98e6f86e88b8dd15c838669131c2868689ea10a808679d211a294e708114a6d95e0ae264214839fe578570fc0d24d88533c5888d0af11a738db0a31366b86d9222167489e09615c44cf51a23147490d0a511a3f4e70a511a678529b641c5897e0df1e426c489ee47c3950d1051ee1e46d90b2462146f8a91228d8d31965b836c810472144489519e24446a1205d48cf105715e15e918fd1f619e6387d8c745c2bce717e1366d850a162dd270a30bd2248288104f254788b10b12346b8678db245194540fd43d190ea2b4708568411c28884499211a394e90239022150908511a46d070e115a43d1f11f404c3))))
(br 77
(br 45
(k 9 26 0x1d2929190810450a22799e48c13c2242799e63813a2e19e7981384f0bc19409c4f0dc14a6785f9e635c330371e630c7b8ef1be35c11cc712c46c6984499e19e2c47588d0fa278408751c648c6788e1f83545690733c6b80bc3349c2040fcf324e8b8dd0cf22e258929a219e7b95e1ae3a43dccf0cf38c7d9031d61ee46c464d724e102484cf1b27987983a9464447591b1c60ea7b9270a333d170f31aa7786a8a329435c578f52464948a95a0e226448a0e2b86b8869a238c6f8d921e49c6a8e51de3742742350d1ba49c3a9074544347ca460d62743286d0ea3643e52315a8c80dd151627a850a2e0ea434ed060a2a7e8e945505374788690c126477860a323a43c8fb0dd31c1348a8c53342043ea1a12a6a843d1918a3c4749da1328f84c8a10f2708729f21f2568204e91f27e83e8a11ba3c4878990c7204758793640ea1748791721a3ea0e92812c798991223a4bf246102508489e21d42847107912245d270813f41e478899214464749f60e26484299e119214dd07537c20431c953bd1d2dc18a2b89d17647c7683a9ae49c4943a88911b15c938c3212394bf1c607a9022b9ee18e494ef0c337c2264488110a6784688691233c4f0810751b44c87b8a309e4283a9da1027188da3e3ec7c90724e5b8389c20ea579fe03f17e3fc6f83aa4a23863a1a08e678ef0ff1ee274308ef125454628e31f657844caf3b42bcd723e232274898158a32228a84aa0e1328f8fb095294224d90e34342452718a3b4568ae05e11c6f8eb0af0dc8a91f1ae8783e91f0790ff08e4e88547456840a1a0fa23240879454204429ba1027e8ed2dc24a5b84887115c238af0f2828205252c4e7)
(k 9 24 0x10a35d0d0d244c858d120a49c92828ccf0eb2068f8ed21a4947f8ae23e7b8fd0278ae1f8244408ae3fc7b88e0f710a15c4f07e11d1d0571253245282b9fe3b43fc4f0d30fc4947691520a1c4cf0dd0e27e815c8111242c3ca020ae13c7c9b609a4046e8f520a868279250866188087149cbf04685713c7a9170bf0fcef0239ba08e8e823a1a17e178ed1fa47c264408ed1fa1b8ff12735c7783f39c1131e44f1170ea11c3f37c3d439d1308f8963b50111f2261f4db1013fc44cdd1133143751711f0db49c8191b1ae3747b8c517e12a7f856a1617e415171ca9284c88122e224628e51aa4150d0790ea8395e1de09e47c8e99e35c264af0cf4942bd170af42c3046f9863cc204e743c2266e8c90d52045289d11a0af20e678e918a3047f95a14a204cd04f0ae20e7f9da102174348e142c1d4409fa14a15c74827a4a394768f51fa618528c310b204204ff47422611c6194a2bc2ba1a6382150d0a51a239c3aa2a21a87836d1537c768305153d4234fd23e13a4848a8d120e1423c83c9e23348587f9ca20a284c10a347c21450a360753acbd0c711f30c42a1e928428df0df2741e4768ff28c13c61a1e1ce43cc74742024748c88d0f218e3a88e10a20439d210dc6c82ba3e13cf705089e42c4e91319a2b45e88fa0a3d48b8278574547ea4e5b88e84f1091ca3fc42d031a649c808ed1fa36c7a97e45c15c27a2a1022e4788518ae38d251de06e206278d31763fc8b8f521a6b84946097241c4e8f11c646c7f95e1150f2474a306e1ee8d8f924e434b704712513c5b8e71461b6578519e62ec7185784f22a38ccf43d23))
(k 8 21 0xfc41ce719e48c12c2242844487e3548b90b13a5fa4a02708d14a34c4c87e1fe46ccf21a42cbf47431c216139ce08d2126389618e6f8469ae2360fa928552126786091b2128689e1e639c33d250a627435c244e72fc7b8678f34243c4244cf132918255151b26f82c4df2126386f972112234d10791121d48e98a23e23e4689513238c2951d1ee2e51709298e2350b0bf1327f83cc913745707905334c7f8df0c11c42a8259da41434c38a460c915d171de0ae628409fa1020fc2f45723241c8f91742c0ae489c20ea204d52bc35c212799114347f8e11191f44e92322e374454ed07d2122e4708a50ed3147a8dd2462741a4528ef0fa3b4bd4948a8f2274748d121231c768cf0f946c2148a8df3dc48c6b91b19e2951308522a45c6ea42314264e14742746c82390a08e7a842a1a6684691b1232648a86692a18a869ca1173ac2049d3f448c1b84b0891550b0468e21f445495414b7)))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs h3 h16
  have h1 : 90 ≤ x := hlo
  have h2 : x ≤ 90 := hhi
  have hc : x = 89 + 1 := by omega
  rcases hc with rfl
  · exact one_case (by decide) closed89 hr hb hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H3.result
