import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H3`: the first unequal reflection pair
has its left end x in [93, 94]. The x - 1 outer pairs are folded and all cells between are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H3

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
theorem closed92 : ClosedState 92 238 (Nat.shiftLeft 1 92, Nat.shiftLeft 1 145) :=
(br 90
(br 82
(k 9 24 0xc305737c679031bc358b30ff26c1bc830f30fc7c87c8b31ec26ce706b2366788a89b11e1fc4b9860c61ec678e720419c8395612e54a0a3740fc4e8d71ce3b40fcfd0739f24647f1ea0fe39d050a70fe868858cf09329c1f8ab454374858ab19e4b8278e719e18c8f0e523e2cc548e719d130cf1f223a858670ed43c33c858de35c729010e52063bc8286b8c24045490d30c24c444c31ec18c539091f27f84d91d0fe394478d739cbf08b1151dc3f8970cf0fc33c830831bc3581fcff26c1a64489b2165588f8e50ee40c6c8a910d2cc84986156738688971a62a46f9033cc2fc1aa7293625c598ab3e4f708599634c879012062143d8991823ec32cab0cb3fc44cd511339c3448188b0f62cc548ed3cc34cef0bb12620c3d8cf1a644cbf21c274738b309d1168588489d1665d8558ff1e62cce306d0d143473a022a4a310d06f0ca21cb30299662fc630e530c768598a73e41fe5387f12e21c7a91340c444729152123b4869161be7787c9ce126549d2222384828f91030d32ccff0d61fe4d8a30f93ec3e46987f87a558868809f2444434ff30c2843b9ce1162ac67a261ba1fa3186b0b31ec4586d3cc30c2f83d8f93cc898cf0ff15c9d08711625ccb05919e0f4164778b30ee1586985d0bc1dc6587b8c21b819c2b1063e43786b0ee20a3a23a3f43f8178ee4343986f32521055a1a29c6f8bf18e0ee7c87c9c214e788788a34144148691a21e4142fc43a1a908469ea20a6c87a9211ae4149d10d3b4435191051fe21c3e89d1ae8a84989b1fe29c24ce709323232824c651ce3b86087721c29d0d4741e2868dd1da4648d91320e1c45589933cdb3cc6d86ba0618e7e82e8521ec3b845a2628c226799761b6878748f341c36cf71de1d22363a43d9b635c778a32fc1cc498db14626ce707e9e63dcb319e0ba2842846130c36c6b8cf1de39cc90fd1d228c858c92063ccff21a1ea384778e945411e508e737c9f)
(br 76
(br 109
(k 8 21 0xcd0de3848d13a335090ad3e4455110e107c4184f9da2122d88a9e28a8de7a8c31923dc7088d1aa16c788834842fc8a8ed07f8da2d87690633459a321023e4dd05f08720c358330872fc8986a9663750d04e86f1064f8d70ad0de3b87f394424518dd1213e419c9b0ed21a4f8eb0dd1f24344e8d52cc469ce2123148d86e8ce3548a88b2ac4543347710e274394dd11a6987683f93e3e49085f8908fe27d0d0ab1366684287f2341ec9d4143041bd151ee33c4e87f8f72ccaf02fa1a4541ba8b90e2bcfb)
(br 127
(k 7 17 0x2d8670fe0c33e48b91e1962064d90e18640c9f31c6190719e334478af13e3d90d08f1ee3a42686313a1de439160de1d4828cf13e5984a8890fe5184588121a3ac8189f16634c284e520c1963f8cf0e738d0f02bced15c719f61021847c8750fd434bf07f19e38cab)
(br 136
(k 7 24 0x6090f20635ce70e734c8486b9fa334758f11d209740c518eb1a61a6909c212a15d0508719e25cf311920239c759091d2334484f10bb3f4c709d19e5988a8ef1d6424789051661667e8e930c3bc3acc71d223a668e70c724424c74a0635ced0519de22c638b337431c244770ae3a42f87f0ed3744b81ac7f0ae17ccf3e41b4638b312a5787387f12e34c3685b0870f6909921a64148491b15e5582885d87f17c2a86d0d21d6278488831c50d)
(k 9 24 0x1de204314474599ea38c7599e19e6e8379e223a66838ccf24c374e91ca1021bc9f06f11d24c4f8849191663a51735430c4fa0a06d4744b869a2e3a46e8eb174071a3a808f51e2678931ca18c748d513e4144744990720a3f44f882a3e1a63b98610610e2f89f0de8b84786720a45cfb08a95a2428e89f194c926c2f91d0c91b43d9010c9202678809aa19244c970a10c3324b3066a42474868fd2124986a8c912e08f3251d1428d84b9f60b3404508f10b322640c8486d14234c728cd484878ba1661744ba0a1963d448815212212498e5037a0a808519e2354c11ba101394868953ac414809171822cc618f71ba1968487a8dd18c72902738738cd1fa1266a8869ba1ce7884a857102829560bb21c3bc459261267286595e0ca5187891933c33c49873a3a8185193e11521a4a956106142498fb226304808f11ba1767184995613e2ad0304f28d170439962ec718579161d231860926639da0579ca408c722a27c38c8a9de1b445cc908a99e27ced09f206394950f51ce23e82a4222e3b4931210d623e2e8649262551d0771da0ee4f80f92e12a27c8f1ba8d8578851ba24cab38424c17c37a421b4454ef07d90f226404c721c47c8e92e10e4d84989118a3bc8991618a3d444c5d1fa3546e8e512a33c394c91265983986b11620c3d8690de3d44988792e8b84b91d1de37424c5d1da415030a120633c768f523e4849f3cc22c314678d50b627493070926478474669264b86e8ba0951ee2fc4889d23a499861862124648a9764d837a4209b0642d88a9d24342289d23244c9098e1da5585585d11e30cdf0498de474558dd11e698478d31863dc6f92118e1265f8ed09322c5590212a2046e8478bb2022e9071ee21a498cf2ccf9))))
(br 80
(k 9 29 0xf64347a886a324742883d851a3e4647988885d0fc1eccf202434d507b23234823cf91bc20c839193b43186f9f24143b8d547c47cc715232c5991712135c8186a8ea23218ced07b41c6e88f9d207547c83a1a0e61dc3548b3bc23c8c87b1de7d8378819da3f486a026183e476986434e70b320a30c8f83d8f912a395190c340412e23c809862e8f50a918ce107b0e11fa6190511f3546e83d87e1868588ba1a18c4346f0fb20e434659fe20e4648799e12e28c869ce23a414519ea10a0fc619090c61bc6787fa0e808678c31ce3f42bcf712a414ed20447c888b30ea3cc32c698b3106678538ba0b319620ccf204374538cf1067684d90d1663dc7481a9de374434638dd47cc321c3b46c8839aa384598e31a61e6628f90f922a424798b32427d82685999a1f22a4ed0fa3947e9d217e1468383e8bf3a4c31071c64546099e1aa30c3d8338878f6328ed1151fa3b8f30812222cd070bf19634c6692116631c609368f834c8719a3646a8f912a384518bf2428c88e8ed1073e4858748a63550d24c1c28f86914e21a414b30e71743fd072420e93848286f0c53fc678ea2364148197e1050ba798cf0713851d10520409e2e8eb20a2047f9aa4f827d1f23224c4447790507747c868e70c627cc10da3d424c35c9f1ea598868f51de37426c8c8f517e8f90e14640827d191de4442fc4fa1a24ceb0750c127c7699e23e4646a8e91be3d48688110a7c83984f8fe2044584086117c16c7741cdb)
(br 78
(k 9 21 0x2264147c8f61f230c858ff1da3a91d115434414e30ea1a42e9050f63acc30973cc858e147c8088887a8ed17e344659164742f8798ea14e0b42285d0ea6d8809fe438174c323a21c7f8f50ee2bc808751da3785f90105f0493b47090e434e702487f8ea1827c88f9de17e8888b06931c22ccb30d191171da18e7388387b15a28cdb0a30d2444c51111ce2163bc6da3a3b4cb0f90ea688738ed3640f433921176708518578f62b4478cb34c931051ae17420c7514e14e3fce10858f31d42e9052cc39cbf08b44c9f0ed1b61b6488931d611e45c590ce1da5d8438ea23a36cd70754144147e93e4041bc45cc31f63b4f31051e67c88891711136c4b9c20e23f46d8930771ec17d110b33a4e70970ea16c3a4e30e23f445a16468748eb09344c34c7b136212444db0698db44c870933ec17c458631de4343a8db1d6658445131267087089338c1264784590e47c3487509320c3947f0f60c21cce146c46c7e8df0ba3a4889192422ec1cc9b0af20c3f86f45c2228a84799625c7e8ed3cc4245691b1d23f47887940c1c24691f0ea24d0b07c85f1ec1ec7509f0ec9087341444c7491f1f6224868d10671268386d28cc90711823e47683da0a23640c698db1763d48c8ef23e8e92105790624c759fa24238435c7b2b424c7588b09a16c8f0831de44c7a9e60ea3244988d0d21eccb0349161d43e869a1a0f61943890d12a3451f01d8ea53a222cccf)
(br 128
(k 9 22 0x1bc2447507535433c1bcc30c60a833c750840ea67837a3e168e7075075354738ae07530c7e88a0a31d4510d53841e67f85399e1aa2888b87d1f62b5050f51d63cc6ba2212e7087508895a2543e8fd0de61830cff222738f60ea16625ce11e639c8d83785994e25cd50d510d444c321c146618a706f25c2cc618e121c5d3546f8e91ea4a86f0ee2a47b0c61be7988706f42c1cc031170ea3cc7d8e90c61bc1509709c1ed110af12e7084b8a70bb3845d06092e2bce710d0fe2a4908970de26cc323439c206468ad1f2888ff0cd14c3946088b1ee8390d1112bc2224888721a22c670af15a3784d92a182354888ad46c4344389b112254df0e13f4384889465588d84692a0ba858468fa12a8983f48d2a440cd51221d49f0a305f39c42c950a32a4568ff1f224420a4a87520e2b4cf0ad12e32c25c5799e3548d0a315a2bc8891f2ac41c568d527c12a8881aa3e40c6a8a315a3f4739864084d88911a25c26ccb09b2bc5584b87b0d425c7989b17425c5788b21420a428679e611f21cdf21a4a83a84348d1f45595a19a2ac4d85595a4145990d14e6a8fd09712a15a254428753e426d071667485586692e26c818fd3ac2bc9f3242444d897116146558771d642c898254ab10615c798630ea81837c83956728608ab12e2344a89121c40c4a88995e3d49f0ef0da41c4b89123a2b48104392227c408951962b4c711b0a32fc888cb15a868408ad13e13e25ccf12a146444719568b84688120e5483186f0911d4408ab3e42ac3789713623447ca7224ed)
(br 79
(k 9 20 0x20e7394630c7a89310722c489150d514612135451a3a2065684994e20cdb0db10740c6286898223c7393606711e2a8db14622a3dc6f2ec40c3e88d3a4304248ab22a7e830c678d7102819661ce6f86c9031ea0d225cef07d28c4183c891206598d70830ea26c6b88b0f62344ba3e0f2739e61666487a848a1a3f47f84d9ee10d24c59a0e08124c7f8ce21a3045190f0ce3cd1f03f09124c348cf1b28c8608e914e07c1881b8aa335030f31268a8149167588f89b1ae1e62483a8ba1663cc8f08f1e62983885d0a60fd070ee1e60a26d8e1192498434932b43fc74946146738df05d07e2b48695e8588189b10b1cc6f8d71d61bc7f8709b60de1a4818973cc25c8186f126318579032ac25c40d190f63cc748668668ea8f9060cf24d0706f15620c4b9032cc1d43b8d92066188184a9fe3a46890528c1a4409ce8d8868d10651362487b126484458458fe09e47c578ed2444343490b16635c8194e19e3b50508b2ec0d2828348fd234769210ed3c46aa1e28d13)
(br 97
(k 9 20 0x1561566a8498499161d4b31c24142aced24c8388c90a24424242956126768d919647c4347297e47823cad20a37424ced2243b411276a06204458db22e1da7081d4d548423d051fa5185690d156126768fd20a4684190715a21c4288908387e24c8d083946458910a33ec24d1f10d24231c488931ca2cc8f47409e1acab22a3cc8e9f20ea2b4838e91fe11247445891354518428599222350508b1a43f46a90221a49824cfd1d241c8e9153841228c8a31d2454789da10a2248e90d3e4a9033ced1247087291623a71837902166348598890811ec7599212610a478768ee3ec37cbf3e4324244f90ab3b46086f90211670a2a4a8708d50d92cc174709ba11a7887d907216174c520a0ce548ed20609a1f46e8ed20a728174851263b4f906310e1ec3851f24241c40a3a1da3e4828e722e23423c749224750d25c22c22d0d08b384558972123647e8dd1ce15a2a40381d0667887e88715645c6e85591a25c2350d09124c4909523c2ac3d8ad11e2350506d92147c4783d8ab35c7782b92a3750f08b1ba5984790712e24c558dd3e4234498ad152414598dd3a5110455193b4478e915a314368798ef23459859a3a3740ac4985d18e2b44547b12e2cc45c8d2421aa6ea262361ee558631e61ac608b31d27182c88f1662324687b156838464ed0c90ea8488c9ca4845983548f0c62ac799f20ed0ad0509709241d1d05b0da8a846cf71d23cc8d47c9b)
(br 58
(k 9 18 0x4586e90e2a40da7f88921611e5682d86f1a64d85191624440c1f91721a579aa18c0f12b4ed1362bc7091a1fe29c28c799aa4147c8f60e32bc438ad14e1ec21c8305391a244890892cc4641ed1f21a41c789466d85d87697e38c3e4e11d614e3850b0d515a698378a711e3dcf30479e65983b87f11e21ccb0698ef1527998e15a29c8a8f70fe28c154af08921c838579072ccdb24c789031823fceb0d73443c4df1113643acdd0cb1be7285686591115e2b88d36c3946d9c622a1ee8290b354354235051fe484ef0819362244651b11b23428d071c67683d86715a46c579f2558598a70ff2bc224db0b315e4683d9221153cc428d520e32c518799662b47b8e124c3fc23c769e6464438b326c3dc778869fe3c4245050e31ec3fced0e521e38c8189b3e4ab06d1f20e6568568be28c4d86f9d611a1946a9110be2148905f23259a2e0772b453842966859920ce2343991d1221564787b0910f62acaf0931bc2ac4790610624cbf0f321c24cc710b22c36c37ceb10f44c858ff1e63745788788917e8f8579c6538488a71164446588895615a45c88926414a90af1162442144995209e5688f1fccf)
(br 100
(k 9 22 0x678890ed31c3f8fb1c642c22434c8992642caf0c519e4385688922c21c579962ec3b44588920a38c6a9151ae116728718729261cc818fe11623d0f0ff11e4384598a5599e3b44687b2424746d8e71fe45c3988b92638c85839a0a3cc910ab1d206746c45c7f2223cc558798aa498710ba15e6a8558e51d2354798e723c829661160d722c838cf3cc24c8f88736c226414db16c24c6d8f611e24c889561d23cc469661e62acbb07b1262b421c8d40c1ec204933ec2342888942c1264686d0fa126449c61e62162ac7d95a46c59a2e5383884f0f61043bc871ee3a471847ccd1da464f30e91e62e8738ab07b4447991e1d221c3a46d166414818e510223a908798f643443c7f32c22c6587b15635cad11f11f21c6b9190873bc828ad1d26a92e18a2cc2cc6788f24c638499a20e924ce504d3bc858869da11e25cf90b338c46c8890d15a37c7682f90e4488884691e8b8888e911e3b48191719a434bb08c89a8484650521a21a6291d48432c7d9032363f8428439d211a798399be0fe568248ad34c315090930a68da2a4a86d88112a1f66890d23e1bc3848708b1b6354828892ac2047f90b1ce5986988b21413453a121fa1e4768853cc34c3ca421112ac7586f12e2cd1728c18c3cc931da1da4481691e0de3f847a2e0be25c5990e1073a4a70468822144a844a2222e488539e262838c538ad13c7685388901c728729151da3f8c52ac9b)
(br 103
(k 9 20 0xbb02292a3d83d91620c1ecb30951441448f8632445681bc912bc2bc8f8e308f1ec8994e0f61448f92e0a946440d0715c384858e71f2144569111960e32247c9da0de3b4d520e5584347a87b0e33149515a364768d50ab2a42546c8e72063d43d4ad22417caf09129c07a548f51ae2ac8b0a71224b9020d525c769050954743f8798832cc2cc4b91212e5684b95e1ee2b45d88512a414a91a42142c8a715a34c29c150db1a65d85684e17625c788229ae29c568670e425c548a71bc46c2cc6f17644c568e345429c4b8ab3b429c838f515e23a8f9190812cc899220eb2064a90b0af2b45388591f474899061e22cc459e6469e632c6d8910914743d47190714e568798b612a4787996606739c798591e41044a8db2ec39c7c871922385130799663bc838d311e7b8898d320c11a48854976254418ad4642544189120e2b44797e1da244778e120e7885f840a2e4243d4ed1c2878698489ce3dc8c8f321e3c52124c1ac3cc5f09715a7784999612a2bc2549122c2b41991e1264347a891152374b30ad21a5388684187b0d619c3083d47d0f0db44c87)
(br 85
(k 8 25 0xf68285d1663dc498893543542110f42c3542d09339c2cc8b8510eb43c77a223fc0ba414d10513944a82e8e73bc49085085414498829ce3fc451171173546905d0d211229d0508935441cfb17c354499c61aa24c8b0eb2223bc1be599ce3748c8459fe3948106f87d087224174712426a8488ae084828951023c415a224d5102229b61e2314888cd2324543bc6d8f14240922b84d1122b5050e31a62cc4988922a6a91a1021aa778249a210a458b31ca36c42caf0d51e2498728f136437441c5f44429c4588d45446c3d88f22228c8598a7084d88d11220e44c4a9221dc4090d0fb1223ac5f0db38c38c448d511a3fc40a2e0921e44a9ca1aa24c8b3b41dc2f8870491c23fca70831fe7689715e1da46c3484aa1e72a0612638c4492120a36c628bb1ee1b62b47d8931ac768768d309e3349108912243c4084f394f9)
(k 9 19 0x1e67191f2062447d8a922645c41c7c87ca260da1f51f09b0950951f51f14426c8c8fb22623e4a891174db0ff1a422c519c21661226d9ce0f91661b65692238422c7d91f21a5385491222e2265691e07f2fc36cb322223c950db09e194539191aa1bc3d9460ee1fc38ca339c45c384e725c810459b628c538ff11e1bc739da11247c4b87b1f61166e86ea2e2cc3446ea16092898599d208129c7f8ad2162a48a8248c716617c8f0851024b82f88b25428cef38445c548a715a0be334894341da248769522b42f89085f21a2bc971661761ad0f08526ce705d8f2224204950953b4254af0ed2442cc518df1d25484494e6d90e1ea354838ef10b1663e4638f51de11e8b8de3848e8858f918c1a68a86a9822245990e22e3547b08b1222b420676936384599e61122b41e63d9c21e676a321662262cc971de4244390d206222568358a94742064b8b34841ec4495e7384748b1070f33e4a70a720c1dc2b8a74143f8e107b2ec1ec8c8f321a3a49508921c22c438a72a43dc7191f0fe29caf36c8d0e114629c578c519a2cc6984b9150e13e4e3056a161c221cd31662bc719aa1aa42c769d62164447699615a43c908870c67785d8ed2223e47490f31c0f63a4519c234c5f8718b31d63dc699821826c87899a146688409968b8708b30b3102878911aa1122cc488c14442451d0490be3b4488b223a43c4449125c2543ec9111e1028d8893e42cc8590f20646c868ef226728888ed1a23544b89b1f25684b8709f20de5990f2ec444868f511e759ce10d1ee102768f11d2394c11de06118cf90a31f23a4e10811f28a83dc8735415a28c512242b5070f51ee2bc839661ea2b4868e11da759b6378a706f2cc8983f19607d29c4f0a717c7d86710f47c7b84548d0c20f64a8791aa106234b323c17c1e4b321c234ef0a71663ec478f723e838488d515238443c6925c2a4ed3cc93))))))))))))
(br 66
(br 112
(br 114
(k 9 26 0x4d8054fb1bc12643c472363d4bf2063e40fe4d8d702a4181dc1516c40c4d95644c2bc7386f2268ea26418fa3ac4e8ad21a4546c86f0a521e5587a8f947c16c2b48342c47caf10345c2ad1d4642fc5584722e4748106f09b1264048e91320e5f8830fa46cdb00a91916c8e88c8de2ac7592a17e28c4d88095e232438951621068984da3a0bb464ab34c304838bf1fa0ee759130579d63782f8eb09b2944490620e1b45291334c22c438af1fe44cf90bf14a8a8859021321dc5187395e36c45a3a1365587a1121f42b4f907d3642543e8ba1f28a83e8fd15a2684c8ad2c41bc4a90f1368e81e85b0de2ad0d10d22a1847e8b11021742a51d17c34c17c771525786982f8b64e82690d0de2748e8ea828818a30331b63dc991192948986195615626d1b03d0fe4e82e86d09a2244e92a6484489312a2642ac9b14e1d63e4db07b21c21d1309510e5887e88714e4e841c5f21e26c4ea0a1521928e8af13620a4ea2a0fa2a4c108b12a568ca13629c5589912615629c8905b2745885390b40c23a558af16228c8b83e9322244e9ee1622248f95a12628c7c8899564a83a88913a4548d8d32a4f103d83d9462ac6a89b06f13a528eb1248688105b01f29c4d84487b13d0f07b1fa5b85b9820bd20c4d86f1d47911509a0f68787f1151bc7785f05f41c7f85587b0de3e83687d3ac3ac55a1a15626c5394a0b71ec5788b1327e83e8fd2262dcdf0b1274a1)
(br 120
(k 9 21 0x4547a90515a1268688f8a70d345c7184393a3bc474b10ab1fe1f49309314626cf708740cbd02b48712e5e8a315e8585185e94e4147c8f70ec47c778e31ee454314f90bd1f215c6107b13421c751642946288d2063042689d0b72b47a87ca3a28c40c1851f1b28685b8971468b86488694a444518933bc630568b20b281845d0b48438c4d8ab2325e85e92132c42c8e8f317e2165685690e8686c89d14a26c5583c9468983a8e31422944c8ad46c3cc4191b23a7c8ee22640c1d84b1e60f2758758f6132658b10a71364984d9ee22e2643e8bd11a2bc539c60a345c4d8c11322bd0b31ce322a0ae6c81c97a3e436457a1a1a62368a80e16e20c294571d415e40c7199e21833cd91c63087193a22a5384d91215e5885b85e9362c48e88d13a20635ca70e32bd1f1051c63749309310e2bc5287d91e28c4d8893dc13c2b84d8ad1dc4986f19e11e5788742cdb0f515a40c628c123a1826e8bd1173f41367b88616e23c8e9211ea8d88d89b0b60c44ba2a13615a26cd31624844ba1a368908ab0872dc3d83a9361e6498798a720c2dc4395a5485f8b712e0c22247b8c52ac2dc4ba2e10d2745892616e25cad07928c95)
(br 117
(k 8 24 0x7787d11a2b46288097a2321dcdd0453a48281e47709e3445e913434344868f717a3188691b1b42f46e8c50dd464809051fe45c8690215e434828b722646cdb11f15a404698f31767c83c8bf1d236c589131ee6384b8bd15a4a886a060f26f8498a70ab15e26d0f1e6294414ad12a60829c869824e8444bd21a162828a107a202268888fa162468a50df2745688f8869022b5190d51b4d90899762b4799012a42ac3e83d07d284328339922268c87ca0a22e2686d0a323e6e8b107918645c8d07710623c4d8ab0f27b83c8bf16244c6d84909e1cc638538ce37c7b8621ba1e6868c746c1bc2988313257813c792a5150490cf216808c90c917c7c87b9e61768288196211e8984b92a12e5087b9132dc2bc398772b4fd)
(br 111
(k 8 21 0x23a568328a707a7a98243cc11b23440f85508645c589aa3145e8310a712e12e568ab11a0f4508c922c2c45588694e2947904da3a1367a8b718a7b821cb111a324888a514e16250852a26156294688993dc16e528b121644c8b8a11e4192234d31b222cad3f42028f9170d3474648971421b28c85390d18a3e93a0792c436ca708b2848e8238972324e8458871361b43f8833dc40c41cbd14a2544086d21a3a4ab454054738830ff1068c86f08b1322943d0991363282b4879164b832832916464ab0970ca2a8418ad14a4684d8ad0863dc529929080a89b0a71944687a94214e3c86790114e188449a6274a91211362648e8c522a1cc77856a1619e2ac7c8fd0d342c5b9152328f8f711514c16e8f90645c5883987aa4226c4b8d32324443d883344af)
(br 62
(k 8 16 0x338a50951e42c51b0953dc558ad0a540c31c3b8ef1b65088aa1e15629c568951ee40c5091610e22c87903121232344809760f621c499fa18e5393a20a2a81507a19427458911414648bb08b40c22c791110da1ec6ea2e344fd34c0be8a9030bd1a2484dd0d12945686d0d11ec4148aa0e1ee22c4e98e20a374d328c1bc3d91f07f29416c3c8bf21c3f4ab09d0ee6995253a424e8ab0f231c254d309940c5288d9aa18e1768da321de3a47f8ab1f28a84e8a51567b8558a743c42c4e88714e328ad30423c1bca512a2c4295190f219420a3281e9a61e49d0b714a4643d9420e622c3d8a32b4d9)
(br 86
(k 7 15 0x4489706d3044e8a317a0da6c869a1a0da0a9f6869a643c648dd0dd28c7c89d1826d890a0a1f21b434c5713a7e8cf0f640c7c9f63047a90d1ce242468d306f374a90dd192484519190bb43c4b8c120c19428cdd02a3f46185199221c34c8d0b725c2350d07b0e628c4b8b74151d0db1760c22587e8a61823d89b0e320c5185189d34caf)
(br 108
(k 8 23 0x47d0735443d150ab13c29cef11f1de4b97a1150d44489747425c8a91d0f434c418fb12e21cf509711e8287d8a50ba284738a711e3bc5f0a50f63044b88f91e43c5d9151bc4741ee1e91918219c5d1fc3ec839051073dc29d1506f06a7784b92a08a23c5085f12e2545d0b7236484439173d4bf1050b71aa4451d33c7f828d071123045588392a1ec3548e98a2944751513447422c618de2424b8fb0a60ee8288e88a1b628ca727422c628f51ce4043d4fb1de23a29845121414205150a51422046f0a145c20a8e8bd2a48d11b13a21e5083b85f1125485088d2325889711922e8a8a7434116558a722e156548950f72742a4650a92341ecb11427e8478b714236c898284672a430c950952c41bca51b402a5e8790ab134474f511923a2e853a1a12e28c4d8a522a1e5051053f429c558b10872f46509b1b461)
(br 126
(k 7 15 0xb71050f25388f0a524c1b48688e9162045e95611634c2250510e4b85892a242206458829264544b8a71ee4e87e234408570d124c3787b10e14e738ab1fe45c24cb72bc34c2ac9920e25c5789d2844742d8498b73dc474bb15e1a408a449560fe8b87b92a40ca9)
(br 123
(k 8 15 0x3e47189341c6e91728c375050f91ba6386a9a61ba2f87c8dd0fe1d4a909315212a458bb1ea404628d333c116579121ea2c4a5474838d11f23a4338a91323cc8f90111d4449d0a51362741b4c316e13a4c8950c32ac1aa559160ba1b45e91d13a45c6e94611a1128e8dd13a54824cab1522644d95e90830c5193a0fe4646d93646c3fd1f09d1364c828cd111a5284c88b18644c7c9420da5b85d95613238caf45417c5b80052127440c8d90b2a42dcab07715636830899294c1)
(br 105
(k 7 18 0xd5414a91f23d42751111f4344150b0fb1f28e8379e620a7390710b15228c3fa2e1172fd190c117e3cc808db07f27436c129762a51b0a944c2745492a13a3fc6391f0fe3050306d20646cb10a717633c8087507514e374c12062c422c4a8c1274274890868a7304808f347d0f)
(k 9 23 0x4548b0b238c204d116236c8282fc8b19641422ce90cb21638c8f8b120a578db0371a21a218c3b84a1b45887f226136374558ff1aa414354b10e729425cf51c6908238671ce1dc3d4a5089374a946c1368d853a3a25c6288d3cc4046d8e303d3fc6284b9e621a3cc8d14a1526e8094670d115c438972327a83d49912e26c468b111e0de658a507f46cef04c91a1944b9f28a97611b10f1b621e0984922c21e458621161d86b8ee2228c88d8c65d8a92744a817e8997625c8586ba0e0a67f8f309722c628ab13a29c44c9922e5d8950378990045388b0aa8a81bcbb21a22ca90631ba128548348ab1ce5d82192e8e81b845a3e454670a9136464538971fd210a914a26c4c88b12a368628e920a3d47c8ef1ce32c6b84c8e638c8a8549065781d286916484454590b611310e459f214a274db08b099164bb04ca3a45c8104d13a4a8908ab1b50f0750d722c4349b22e24c26c97023a424c84592a1266d8e30973e42a43b93a13a434a50db1de39c7c91e1c64147f8e71f2474b746cc110f1aa27443c5f12e2946e89520e2a4a30891f617c4b90110b3e4bd09d12e3e44191d1e642c5d8339522c43e48e90523244438c5b8c315e254f51132327387c9071ce3a42c8c920a8b883a1a0de2bd0b11d3cc42c7990d23a22c4c8a707730c33c950e7314ef0f90be106678891167fa4215213a4ba0206511c7a84e8b64346e8808ff12a198b10ff2844146e91920c8e8839051fe3bc418de23e46c6b8ef21628c9706b9863bc8b8419fe2c48d08d10e7987f88d14a41c6e846a0a38c3cce908b1a2184f50bd1ea3d85d8d110e2c51710d3bcbf454c70a509b0f23046785e94e265210a52344849312a14e458194c10771245393a14e2744a8a525c22c4b94208e234328a11061167f9520fe5886e86e8a12744b94621a3745e8cf196116608a92ad03)))))))))))
(br 109
(br 111
(k 8 16 0x5490e1422b45291613a21d1508ea3e2948309d1212a4529091424784e88f92114a8e84aa2a1b42948d036a42668ad26c21c4784588f2944c89543439c4d8a12cc2b47588ba0642c7d91312a1ca1ac9d0792cc1dcb106f2a4394469425b88182714223e798818a63bc1ac831a60f626cfb0418f21942e89b20e348868a522a5683c96653a023c47d8f23445d99e10c3d83993a3e417a3c8ad3ac2ed1508d16e588a706d15a698f70792ccaf0b114e2a44c8638d52847f)
(br 110
(k 8 21 0x87a1a21a849131e24547a8869ee3ec81874a1641c4344e89b142264838e51e28b88ba0a22643c7891521645c528628892a48386b9468e85089d13628d110b31162a44989914a8d826447a222447890d23a222474a30ef454474519528f84382293a20e4785d1122344747288326c2a49121a0fe40ca30e328420a4e94a9087286b93223c4d88310543c2a4a510f23e5184d9425b8688e32263d444c3f09615c1fc8711f1bc1cc7b11f2dc1c6498d21361ec3490d264af0fb1ee38c8a8518d347c6b88b9521a65b90b1150d32bce90933ccad)
(br 115
(k 8 19 0x2bc8583996611e8287f20621e419170b322e1b4448a528c2fc528d522620a5785b9663e47b20e0af3e51b08ba02202858f916620e7494e15e28c2bc5b8f61fc2348f14e1467d907236848478910af2644e90715228c5388b8a914e3d83c9662952103588f29c4c8828f72bc29c4888f1123f88312128c29c5195a2cc3346498a888508ad12a264294a30a50fe28cb71762bc28c4190329c2843c8a72cd0d07b9521225988314215e2a48f0b30f6518468a32b43e4a708311e1eca5474294908229f20f68d885a2214e29429c751c63348b90f1b44742291119a608229664381f90f11e11e5b8908fe2fc34cef07b16e5784e95a29c9b)
(br 86
(k 7 14 0xeb1de1b280852a1a15e7d8469822028e85785399e1b4759d21a240429ce91068a8328793942041a5111ca2c4cd05391a7c8234af0f23cc8b8bf3d434c418af10d24c5482490f26c2bc4d91a0c25b84d9e6788778bd0f9474388a511711e3cc749ea42c26d150af234c9)
(br 87
(k 7 21 0x10b23e788b11ee1a86a7a82713a4151521e3345d81a88d4341a4ff03486a3d51b10d0bb34c1bc698c63dc3989333c42c469c60c94546d08a9462dc6582721e3fc28c6d21a38ce50d71a21d61d6698561b47289310c274264409ea3fc5e8c91153c42fce51d63d83dd1511b3acd50e91423d4688e30d25982390d20a3ec264cb0e61d64683c88d3bc204e9099126454f10d538cc10fb1421fe38c2b22a2cc49839893324f9)
(br 130
(k 7 22 0x26c8788d22a3ac6987d22646c8e89111e2ec484478f3236264848e923a4e84d8991222ec4991d4341a64ea2206e4a89089b12126475a2e13611e1fd211c650842c870874744745091e4442849b07524ca91071122943d8eb28c38c7c87ca0236445ca111b1d43348f91217a8a94e0cf0f64d8990212942945386142c35c419f209b1068091a10d42c750831ae6183d8a91422951d10f28cb7)
(k 9 21 0x9d11a11a498b70b7216528b312a19e4d8474a522246c26cb3162254364728d12124848a93a3c8148830ca519de3a40f4f50f52a40f48e97608926cd909b10d474e50e502a2a5091d62427f84549d1c62dc650ef0e5424818e30b73ac8383a9e61527a8ff1e41944d88944433c5e89d18e1ec608d514a2127591a12126c3288d16e8797e11a7c87b8a30e23d41fc49a3e2444a90b10b2c42748d10b2cc22ca510b0fe4c89089d2221166383f88f28c3d4cd26c1266691d13a778528b32223e9920546a8790da1f5011010f4404c90e521e14645a3a1172cc58a1a1361d6224a307a8e51d48e90d19e59a121661523c89b0f527481a2205209b23c7a917324274790fe1ee4399a02a1662c47929c1fc4988714e3287a87710e20e45c8591f29c8d0539622cc549f21a21d6808f70f23947a96e6984d84d8a30ff2fc8b91d32426c439a60c926c6986611e33c3f8b71ae4186987f17e11624c5199214a4187a0a620c478de1522745e858a3a3284d94e10e07a20c9b4341521de518a54743e8bd19a274474b106929c26c4e8a3444790a50f32c44e8a9132469f618e3fc2188e8da182136182468c533d0d1c61fe7486791d11a2c4f511d17e838369ca2424745f9aa0c51b4c90b73ac33c6496623a3ec539f208f46c5d921206528314778ae21c7b84199e0563f86f43ca112107c93a2c51504926c45cb70479ca10911cbd29c2f5110c914a1b4f508f16e468548a711213646826c9d2dc1824d91e2c4394a10749862dc538610f65283e5032451d0a711a14e5b8930f921c4888185326c3d45b93213a608a13344745e8cd1ca518548991622f4950870992dc2848f16204e14c6391f22a40ca7126162224529460b7234528991064449b434f1)))))))
(br 115
(br 128
(k 8 23 0xb30ea274729131fe4641142e89d21c2747b10202b1624e96e06921c888ff12a2046d10506d0ac2744718e13a1fc7520e1149903d1e6364438b71f41b45799207521c588508ba0ba5389b0fa1a41f47b13a1362c4b705d2042749931426c5983d09a254409030ba6a85b91929444c578658fb3fc81822a0e3ac2dc23cff42c1362284d93229d0f22e14a21c478a715e6b85b84d9ca3a4788cf19232d0909b14e28cd52f43547482d0b32dc4085b87e3cc678578a708a23cbd09513a35c548a146425c2290e1121749908f294fd0b719e15e44cb11052042cc419322842dc9b1092425289090e1362cd1743420c4385491e25c1e4a715e2165b8f323434c5086996e16e32c7320620c20ca710d1ee3643dccf0da4249b0971192845b96622220c379e61923fc8190b066284bb07b0b731c27883294212658732223a8598cb0f6284528a713683a3a10611a4b85794e10629cbb11e28c2dc6590d26cad)
(br 123
(k 8 19 0x4515a0ce2fc19c6d14a33c9b0b70c643c8294619e3ac6e8be13619c559668e88d16e31c17cbf0b63e4598ab0ab0fc2786743428c17c9b2bc14a274a31bc1844d88d1462946e817ca1132628d1152132294890318a93d46890d15a4e84e8a311a5982250513a28c6e85186d0c286a0619e2c4468ab14a6c90613629420c4d9212fc20cc10a12dc484890a13e45185189b3742a4698c52ac38c628b12bc7f1211561bc17c618a11fc2acbb0832bc599fa1a62ac358848ab0ab484cb0cf0be2949b0a90a92751915e13a518528c91462bc8c85f38c324b30e307613c4e8b33fc870628b120c465130630d6298319a614a2bd0b06326c1e4468dd23237c649660fb1243a91328c8f)
(br 133
(k 8 18 0x2045d83796619e1bc364b320c1bc5705715e3da1a174349190b32c4242598a91064681397a0f64087494a5385d86f32c2cc2f8950f61066f84c95e5b85b844caf2ccc706f0b32344c83796221a40859a1213a8882f96e4b86384099e264264af0af2dc529360f62dc41c6f10243c7783788120a25c5b932294a30af0d528c5286393618e2f85990320c6b844c992dc2cc7517a7f8758cb1131d44188906b112698528c22c4598a30b12548f0cf1092cc7d8d70b34644b87f9ba44c8188194a2365786f9091b210c7e8e515e408848b31622bc6289d44487)
(br 113
(k 7 14 0x1fc14a7e9064242c44e8992dc1fc2743f96e8283d8648b7484258a51cc4386e8fd20a2dcab0751820f61cc419b21f6448b113a5388d4843691912a43c254cb16e3447791125c0c62984e88e20c46c588ba1ac5584186b224af1090873643c8af13a518778dd1462546a8f517a1e6468ff1072bcb3)
(k 9 25 0x1621628c88194e14e7d83f4a745c2c5050a71aa3f46e86b19a1624aa2217a33456a260890ea59a12588a703a0ac1c8471de1c45b88d15a15d0f0751628d91d0a70e934c908b11ca37c6e8cd18e4745f8d715a1d50d0c91ca334638e90ea4d8608891fc0d61fc82912658ff07516e2944c8fb2222f4344a70a135c474c121a414668439d23241fc359620ea6e8589f24e83ed2106320a8d844a062322346e8cd18e20a908ea3fc6f831a0e23230820a15c2990231a3a1ea1d444a2e0ea2250d05f1f223641c4d44420e4c8d511a5983d8871322946490d12a4e81fc830e625c438b32c42c4578dd18215e5991b1122750f2ec1523941aceb09b1f2669210ac3d420c298909667f8298613e445d0d31c7e84649510e3a47990719a2f83e89921a3cc77a3616615c3387f16e2ac4b85b8b331c44a0614e2dc5792113621cfb0c917a15e1ec8107b3fc2e88d14e1bc7902b0cd1fa358df0f23ec3f8a72c4c504310e29c2688d14a264648538ae26c358c70c21d4448b13c44441363ecc546c848868ea1a2255210a94740c43990d20a2423a98e09b46c7790318a41c3a8c60f9434909052064243a8cb23a30829cc50ea26d0f10d0fe2bc6583592e15a558699360c63084d8e620c47a2e15e3c48b8cd2c44749d054a4223c538ab1364483c85490f3f443caf1032741ad092cccf04487321a8c85d1d215c6a8cf0c619a1745e90f14255843cd520a3d81bc691fe43826d191114347510d2cc2ac2587b10e09c3a8559fe15630c43a2289815c3fa064148d86b94e5b82e8971222545489b146408434a11661cc828f12c44645d89b0909aa3d90d19e1522cc75102102518399628382e8892942045492108711e25c55a3a45c15629c6d42423c538970f6688ad234d9)))))
(br 136
(br 134
(k 9 24 0x211ea4747985592614e3cc7a8ea1e62ac270f52162043e4ab18c1d4330931562585591715c2048e868a163788e90b1f24390508399e15c43919083474284409f21fe5590517414229c4989b33c828499f22284983a9561564092110e404690df1de404284fd0df1a6788ab0df3e43d43b87f97e7488c9ae1ba26cd10d1414a50ab1b208b35c788c72946f8d12343ac7f8f70893e48283499a1ee688d90931367896e1e60c620cf11fa314688859b23d41a68b9d22acb105710b2c444c931d62bc5587991a11a3788e8b121c344b70590ab234ff033a3a2c46f9221b229c599120ff234589fa11a24c7589715620cf90539621de46a2e0cf3cc8e8a70be4d86990513623441a021122c44d90b254bd0508a708326ccf08b1a6438a30a712c33c518c60a933c518de1ea5986e8a524c1dc548b314655829c931fe448559010961d43189114609659a2e22e2a44d8450fa1b219ca73a41f46f86f11645c95354142748f11063e44b91920a30426cd10cf15e274599ba1e6468ab08d9ba629321d233c1d4ef1ae1067c8d11b22acad)
(br 68
(k 8 23 0x8a8489fa698bb18e2ac618c93bc3448aa0a404414c10eb22a7c91d10b1563fc528c135c2c4c50c50a716e44c4da3e42c8a9e21de2ac1d4f116e6c85e8d31ae44c2a50520240c7d8619b23fc7c84b8eb3f48e9aa09335c6186b9563c428ceb0b31462944e9a61ae354c522a2bcf70f90d714e2fc7597a34c4e85e9a231425c598833f4f30b10ca162628931862dc5586c8f23244a83d86322a24c55a0a1fa1f45589509a6a82794a71831c699de1fa798eb0992747186996e474f50c313a0ea5b83c89d2f45987d89b2943c44a96216626c4b9aa0f2558558b72bcdf06385f0fe718f70a935c7c8f50e31ae7788aa3e5683588f13a3142fc991760792428aa2e242828568b747c3d42b86f3ccdd)
(br 46
(k 9 22 0x1fa364438a70fd14e334d70a73143f4c90c91a667889a1219a3f4d10991623242a50514a14e2ccbd12a12e628af38c38c678d320a4046c9fe20214e2c4d913c2d8bb19a25c909e6304648579a23148e9f61fa1fa528c112a1c66289d23a334579f21623fc7985099e2743f4870b12f43e45e9071fe6183c9560a11f4a510125417c29c4b9f6629be0aa3143788d12a4743e46c89e1a433c9d09d15e6882ecd120238c67a0a778c31564b8819092644988e92a43c4d9211222842bc6291a1763146d0bd2a45286188d414e90e31fa43c688d308d37c3f4a50fd1de34c4399e162909ea0b3212528910ab2645089b0b348438caf37420c12c8f0de1ec5f86190e40c4b85892626cf10830cf23c464828dd1dc45c8192e26c2ecab0b113a499d614a4844848f1521ea598668f51d64d83a95e0754148e9260ea40c8b9567b8374908861c68d87e89e19a2d84ba061de4888d9031fc2946c8b10b329c55a1e23619c7a8e91f22163c9761568e83b8631362f45590534c1e4af0af1563444d9031262c4eb0ab15e404f70911423a83a8c52a4d5)
(br 123
(k 8 22 0xe912a5e88096e30c334c90cd3e41d4f109a13616e468558ae1a4618f9206628d914a528ab16e40c2f83499e0be628c119214a7c86484d98a848558d917a2dc8d0cf14a234f10cf2542845599a8e83647c90714a33c74a3a4e88e91f1ae294668ab2b422c3c4ef1be2166486f84e94a2b4498e33a43a4eb0a315617e528ad35c206648f91e228c3c47c9c626cc50c916e38c5287197a8084e8619f632426ca53451509d08719e568930cf186548990c92841a4ab16613a15ca53f438c678f1132102274c323a21c3a84588323428c509921a23bc20ccf186529ea16e0c68f8678c121c558810ea1864c8608f11564686188d41c30c4694a115324528c30862ac6941426c474a115e056558558af3e42ac9301728c484518ab4543f48e94a20e2ac529151131de578f53a4d5)
(br 35
(k 8 23 0xc60ea18cb70f92ac258528f614a228294b721c15a334b70e42943da0a15622e5b8c51b240c829072041d47c9e68a8d11d23fc7e8439c63bc6b91d1be3cc8287b0b71567c84389b0f625d0b0d917e18a2748187534c1eccd1d237c839e20fe6e8792f420a558fd07513a2cca519a42c690ef0693cc858eb0a53fc1d4ab16e092244758c122a7c85e8a53c48e9261f220a688639d24543e4cd0bf3743a46e9ea20a284328dd38c990e310531c698368b3334848f50ff10b3ec7a9ba1f67e85e86d0fa3f46e8573cc2ac598829a6274579de23a26c7d90b37c2844384f1d2334499213e42dc5786d15615c4984e89b0ae8b83ca36758578b711e26c518933c4c90871561be0dc4586f45c7c8930af3fc4250b09b0e2688518fa474d5)
(br 24
(k 8 19 0x859e22cc638bb202202668cf1fa3447a8699aa10f1e2799f61ae3ccf90c51662ec44cc71151767d8d319e17e7990b37422c5e8af4843f9661b43044f1e21665488b89a22a13cf91a223e294598cf2c433c578c622e2b47e8f318642c2f8cf15e6384388b14625cc538c2ac478a915e29c4889537c2643e46306318e588812163542689515234424cb304d22a28c58a2e1266e89d3ac21e828a30e348429cfb2363cc28c458f944c67851a1611a5888a9012fc28c6fa3a1be4e82f88b0ae5684592a778599010d33545687f1523bc6f8418ab3e4424b10a9274e9)
(k 9 29 0x1fe354374fd1ae3245e90b1a2638d50fe23c4b8569ae29c558af16e2fc809f633c6988287f8ab3644b90f1fa21c538dd09d2122c46997e33c4146e9a21fa31cf53cc13a28cbd14a30c30c558a5374828c52023246786e8fd20a6887e9ea11634cd50971566085595e2ccef0cd0ce1e43348b0fb2bc5485798e18e334f50bd19a304284dd1522bd210970fe2a457a3621621c498ab34c30445cdd1aa3445ba06146294548b114e2cc5b8ab36447c838fb162192778a51e63d5090458ae1b422c8315e7e9c617e0f3454c71a63bc608630ef1dc3650319e1a62bc67a1622a38d1710323636871952788318c713a17a688639ba18e8a8d507720430c3189315633cef0a314e44c2686b09738c498cf1b2275170cd2265984548d1fa375030f322e33c5696223e2047d86d0c63bc548cf1667a8269032163447d3ac2945e85b9861d47f83c89614e7984588f10625cf50f316e2b813857216318908d50da15c8715e6f86b85f8eb1fa6e86e9de19a788758f134c67822cbd1ba334e30a31c68088f8e3102828408b33d4990218b33bc4b8f11d64a8568a71263743749b15610e5289d0df2cc3d4eb0ef1d6828438ab2bc26cf106d1d62ac529527482b85f0ad21c2647f1aa232538f109323c21c970e32dc558af05f11e2bc4b9d60d62ac799527c82b8619f22323f43c9be1ba37cf50af1ea2dc678df17e31cfb0f91ea37cd308d2060ac8a8159f23d41e4fd0d33ec1dc9911518c3745798e22a499c60b210e15c618ee0ee4c85190318c34c930d32364546d1527886185591a18e34c5b8c60c6678858ae264499d61622fc18c55a2628c474519861628a8899267784b8870ce29cf306311d21c2b85b9623cc2fc930f63e47d08a9de3f46f8f31c63ac7a92a0dd2746c89514a10e628b122a11a6a8fd1a41ac8482304f47c38ca70bd3ec6887d2b421c578618fe15a538933a405)))))))
(br 127
(br 124
(k 7 17 0x5688d0932dc2dc990930ca404b30b334c2cc950f11ba2dc5985b9f6548498c313211a59a1e09334c24cc316e5281a6478ea1a4324870d324c34c4196e5785d8af16620c3d9423a4648911ae3f46f89e114498bb0e51ee24c090e943c1144990e08a42449891176359072422b4ab)
(br 130
(k 8 16 0x6784d952294cf1468a826c7f47c1344304d23e358408a51aa3247e97624c4841f62f8e32a4528cd1426c8548ef06f0f63b8692bc30c4c8ad0d92940ca7b9560fe5186c8a522a38c9303b12a204bb0f72bc688c215e1965d81ec9b14a2b51f1060764984d8991a22945b8d33dc464498834540fe778d315e1dce31d41146488a8d23dc3a899093136468188f730c284e32743ac3787588d06a258871822945b8758c914a3d85799e808378750f62643dcc31aa24c528d106f2a42bc499012f489)
(br 106
(k 6 13 0x81404dd4648a90b0fe518619520ea5d8871191023448d8418a10ba9088711a4d822ca924c4649906793624c458e91461469088e90e5282f50910e1a437c3d86e1bc4589908b24caf)
(br 126
(k 7 13 0x8b2ac59a3a1265b96e349562a4488d12f423a5595a06897a498b727421c5b8ad324324a10f11d2374878bf1222b4648a12342cc578bf18645c4691f1a24c8474ab0b61dc24c4c9161eca5081284799922cc3d8ab07f0f65283b8ba14a4984091a38c2cc9909922509)
(br 87
(k 7 15 0xdf11646c7d87d8d22cc24c349d60d28597a19e284608f117447c8986990e1d68c84d913404c90f11ca24c8a8eb0d23d82363a85d4743d8691c6434ab0470ae3246596e16637c898ab11d3ec5b93208b324748df10e2642e86396e38cf5)
(br 76
(k 7 16 0xd12dce51be1428085b8f53c43751911a2443d48c98221628c4393a1ea748375031de2f4598e54241ca2744117a32415d130df21c26ca30bd255150b7212668598f30eb1ca5b91906f29455a1a1ea34c639091153c428c4a9ca16e8084389533c47ccd0b337c2ac8f8cd3a51d)
(k 9 19 0x5989b08f1365b88e9e622424c464ab1420ab2cc4d9ba27428c4d86593a6186395a3342dd0d1d63a84d8c31a63ec548ad0869367983dd1d1ca4846b83a9d22b4718cb12a5585b9424088b8a912123a4d8951462842cc751091b216619c519031be4848c8651e28e8bb2ac5d0f31662dc8f8e244c364611e2404a30f146c34c910570d2434378812a43c4454a325424cfb0244309ba38c808d62248a8fb2b40426e8771c62b4229070da1ca598548d2558454931e22ac31c833ac2dc5187510e41c3488112a0ea4e8b342cbd0a90bb11b43cb31e21f64e8751422ac2ac374b313a1d48084a89d26d1d0b31027a99e1ba22e26cab12a236458cd06f16e1a44393a22a2744387b91e224ad0d316e17655a3e1ca1024a84a91e42c26d1b2cc20c8e875903184908f1216518728ab24407b0fc879ca4041b4f522e509921012dc4985b8ab434404cf11330c2cc628ef22a27486a321522b4bd09b324404cd0a92327a8718f54842745986093615a908e31de3d4d10ad12218a60849a1a2a4668f51d674822cab15a0692ac4e89b4748084986091d33d0d19a3d4d90531363cc648cd09d1368e8b70f31be3acb30ab38d0906893615a478a91e6152558618ab2f4f12343bc5990123a0fe2cc808ad39444c688931462cc808a945439480a421ca1dc8e9820ee2266e91d1de156549b21ca0d9484808ab474394b315a748458ef2422a4f511505d3946e8f515a818278688ee394549e206b2046890b1963ec5584084f1663ec5b0b32024597a146274549211762fc5691510f166728c1202101474459ae32c26c408b33443dd191072842a4f5434a5)))))))
(br 121
(br 86
(k 7 16 0xde0e42583494e2043c48e9051025584a89b14e0ea5588147c3c4870813e421c47c83102678d12047c8dd1ca3f44251d1e236411cbd0751ae8692615610429c810a724c7891a0623441a4c11d63c41a50b0ab3e440845897176808e3294234348499f220421ca50a522c5e9ee20a17c4749310221c24c8d0ee294b106591f25c558871260d24183993615625c890f1234c9)
(br 111
(k 7 14 0x1ac6f14a558c718617e399130c614a1ca5589d0eb29c830772ec1dc6e90f0c6232419661621065288e93a2ac539160d63ec2d84491611c868ab1133ac9709705f4343b88d0ba29c8e9360a74342c4fd13a3346e82fcb1454434970a92ac0d42646f47487)
(br 103
(k 7 16 0x3f48330c6390908743421a438ee14a5d84c88e9422a4529160c722c22c4393a234488951528a88d830a422544851f23a4d8528688712c47e91b1324542651d1364ba3e2641e4f11063148386a3f4838f9136135211ea21a848418da0de8a88d08b1f426c458790d68e94e19a43c508838a13646389113a598548b311d26c6384d84d94e468690973e493)
(k 9 23 0xa514e2747a8179fa166869050a74544546e88e11a338538bd192484570a709315c238a30e619c65a3a8781f88304e1cc29c649171963ec5590e14e34c7188e1aa178538ce8f85ea0e0858b10c647440a2e24c52a3e116274598eb099224224e343c07c1f9a621e5392e22e1563dc1e4a70f7324474a50c921d1f1dc1161066184c92e12e498a308b29d1f35c2944398e23e1d253853a1e28c34453966166438234b33dc216878c91ca3c4828fd2324548f9170ae3dccb0f715641c1e4a71963b84e8971462ac539ae10e2ccc713c1167b88c9461468385d0c720c4d8698a521c4080fc4a8ee8f840a1e10e26458842d0f2944092e10e2cc9310f0f2146414438f147c34d070eb122468a118e53823a4e9861624b8930870c6518a735c5f0459ae47c8b8a31d61ae8385299614635c8f90614649841d1f10e558b30b310e3ec8291f2ec17c47ceb10e35c8292e0e24646288d1a6878408369ca2f4548b30eb10e8b88b8fb23634cc71a2066838344d328ca71bc2942648b8fb2ac4746308119c3783449722e4985289731c1dc7198615639825c8b99212c5291d22c34c6185f0ce4d8638ab12e26cb3046a0a1cc9089b1a625c354a108d1e45e94e0931bc1bca70ee25c1dcd50972ac12c40962519de0ce1624b84b8ae12e1982ea3a15225c528ee0fc1a6759172363ec7194e01e20c1f8571cc29c2b97612a102174898991922b91f0bb0d518c8d90145c868468c31921f9361e21a23c4a72121861dc6ea424046f0c306d20444ca508114a3a8c928c1c42e8811c6294454c919a2c4ab0c91362648e8d50e3202528a70c114a558698fd2c48705f06125c5884b8320ea218a50a5136234c124cbf))))
(br 124
(br 64
(k 8 19 0xf51d6568a916643c8d09320a588990b328433c43ca106342c871212942846799219e284698f519a3d859869a168984890f1ca2b47485396221c4c9560b60c63288d1662acb706316e2cc43c7b20e3bc2dc931a68e8508fb0cd2ac2ac8d0ab2c42385596e11e02c878473251704c9a61be508659f64349508595e29c558b30d11ae4391d0ab1ec44c5888723a4982ac551428b85792a8482d8a11763ac328c91560ba23d130d32c44a8558a13dc0dc1d833474c3)
(k 9 24 0x29c4e8990ae25cc304b2f412c6311a1ec2bc1eca71322e86199218624430c971320ae42c6321a5884688b2422bc2ecb10a720e4487b8b123c2c49708312e4886e9660ba4c82e91d2a4cf0b310942c4e8c31321e253847c9d414265130650ae5892604e8b120c638dd22a1dcc31160ae4b8588a721a3748f90b24c5994a21e13c7b84890f3243dca50a51f67487da3a1ac434b108ea0a21a588cd1d6122648f714a12e8988a0d6334838f7162264932ac2943ec6186529c578c70f512c35c8991d24c2bc529ee0726f8899921863246b8932ac870631210611d66b8ba22a20882922236485010661ae244808c719e278e5025d132363f4e31ca3ac6b10521644c638a521c3943588737c1064888f11a2644e9ee12e35c899625b855907126558d123c41c2591623424cb308d24424c5592e40424c488970f6588589320c947c9d08d15620c80a1a12627434c33c83126578499562cc3909d304156649aa1322424e8ba12205d4651d1ea234418729562c4b70ab10654a2e106234194469561564388c97a20a1067d8ab13a5b85b8c714e5281c88f106294f10a516e6e8578a72063ac878f70a645c4648b24c24c23cc709d2dc6588595e648818a715614e22c931032c5090ab16e3bc21c4598e8995a0d719e23c3acb73ec20cf107315a174449920ca7b8658b315e87818c3e8870f4264654142cc2c4c51172dc8592e08a2dc19e5b9171de2e8891ee43c498af34c2c45ba1a4a8468750561ec558474c92c44c8649aa08d3244502b88a3546790f0fa0a84388d08a6e81c8c91560c4fb03911a21c78a1a10d33c424451be45c8a82290e10e6389619e20c3a8c907e44c3190523223618cc311d1ec8b89904521c5d0cb0d329c6f8c716630ca504b10e2945587b3f4a1))
(br 133
(br 100
(k 8 17 0xb33dce51dc878464598df1dd150618ee43c37a3a4147a84d84da3a1765999e23a1361dc8b16624cef3a4668e31aa19a6e9150ef4243bd050e919e7e86f86f9de8b8518d31667a8529e20f145c698793ac9708b08c9d64b91524233c3987b1961dc419ae1be3ec24cdd20a3d47189705734c51840c848772f48b8e51667596e1d64848c8908d31ae7d8909013bc6882c4df45444c808ad20e7183bc4e926475050ad23a7a84988d9de41426d171ea1fa454eb39425c8a8a33c41bc8a8771ea3c4519ee0f128c568fd1be3698e06b0ee4c8830771645683e9262744d84ca0e0973f4728ef1e23ad1f1211de3dc7298a1ca3acb309735c2cc7b91b2443ac7b8ef284af)
(br 88
(k 8 17 0x3ec61827853a323c4479428386f1e22845b8f71e4791423dc6788319a2cc5f0790a53c45090e1f621c418f114e3287890d1124b8438408931e43ec5f0ca2dc2dc8312e878478df44c3bc3c4ad1d221c29cdf16e46825cdf0c3126404c711f1e237ca706f12e1e25399e2dcd30870698de4b88091e22a408438971ec6783e94a1ca538b741437c6788116e21c1ee1e8de2ec3dc439011c6218698f119e318972bc1ca908cd1aa14a8c90d0e51ee848294fb38c25c529d209e25c5b8e5364d7)
(k 9 24 0x4b824c4707110232a0a04e1ae2e84b90224cfb07922624c4b8e91d60c724c808a74145b0fb0eb1e424c9743c24c3c85b0d226424c5d3c4204498cb166468568a315e404838b30d21462544989716640c8134c4846b8ad3750535c8d1ba32c234030ae18c8e82350f18e378468cb1ba38cbd06f1d4898990d718e1bc35c5387547c8103122e21c638608dd1d6398cb0bb1ae4b92608324c4b86f11d29c6ba0e04e24c2d88190228435c8d0931e22cc6f08f3ac204e30498e61dcdd3bc17c4984c9ae11a3b9050de7b84691d1326f817c608df46438d1f2363c484826cc11e23bc72a3a1ae37c6c8e91e21386d06d3f447c519d63745d30c22a6f8ad1011062ec488d71f62b48d0831362bc22a0a15a1d46b90f2024148107911a1946e85d21225cbd05090229d070698ee1944d822a3e1521bc8d0c13d41750106f41435d0717a8e82bc811a41bc2847890625c6e8871ee2049933c23e538af1321a6204a309914e7d8879421662a4d908723a28c598d73a4285210fb1422544089940428c599031f6284970fb14e2bc469261020a112e77a421268985792a1027585d94614629c4b8993351909312a0ba24ca90de2044b9011320ba50a0a132284dd3540f6828728de15c3a48299e0ae33c830e90c68087b84f0ba1fa788e92028e88285f18626cad0c31194146791d2021ecd70e91a24042e91935425c6390f0de5184b90518e0a626c7aa3628c7b8ad0472f43dcd521c0bc8f9071ee8994a2261d4628fd17a2b45287e8d337c8a86fa12142868409f619a48451a021662944c9c622a2044c836a1e132508d3166728878a71661944c86f10d234508a53ac1066c89912634c47ce31fa3ec3a8f74141d4418e51ea47c2cd0f1fa2941d487a0a3ac47c7d95a6e87e8409d64744c8dd05d0ea434e50273ec3948b35cb7)))
(br 130
(br 120
(k 7 14 0x1b28b8a509c1c85d14a12ccf0eb0a734c6f0bd26418c22831a3a0722947b11a5b8528cf0d24985b88b8d24743d8a532433c3d86909b14652899225031ca2f41c5171de1ee4d9151fa19e5482691a2642f4a72ac52907184135150ea1262a4d90f71524e84e8f71ac1cca711544c21c1cca716e24c5287e92e7184b8771a22a4899122421228b8cb23643ccf30c3bc395090c729c4c8499861265e87e899254b1)
(br 116
(k 7 15 0x24d1d0a72344084695611a2e8558711422048194a15a6484d89d14629c5286790e0ea558d21561a4990cf14e4544c887156228d947c5d8eb22e46c3084122a0ea234c11c60ea488a130c28c5589710e1961cc930fd2342ac991ea5885186f13624c4547195621c254970bd162678438ef2a4d5)
(br 117
(k 7 16 0xbd04522e719262ac1d8af16e45cf74547789d1b223c868779ee2c87183f4e32ac3d8b713c38c3888b9ee3648d8a10d92c4630ab0ba1bc6c8b71dc16e498ab20e264810f714a2dc588c90b724c5e98e2123046688118e3d41dc818c71de454c90810ee26cd933c1bc3e8990f621a5b8a71ca8087e8af0fa2641ecb725424c8c8c308f19e5583a8ad0b68484896e404a9)
(k 9 22 0x3898e4242c8a124234430c68859126264528d51562248683a8a120434cbd16e7d86395243c34c5d8698de26c34c8709d2dc26c0b24d8530d68e8fb09b1d42844d8fb20c274930a1244294b13642a4ab0871862ac5b8a128c5792640c908d519e43431cfb07f15e5e8698ee126848ab1021a64a86991934421c558932124686e9326b9ee16e33d0111f0b240c678618b123e23a5b8a5202164d909b354354468b718c354208d308b9b28e9020de294a90cf254f50870f617e18cbd0c91bc6b8990bb1465886a8b124c3248b8b10c6354439a610e5283dcd705f40c5388f084a065f87b8d714e3051f05f31c8d82fa2e1f647d130891d40c47ba1e0fb2fc3f84398223ccb0dd34cc30cb17e26c3343aa320bb3f4d71a62c4539567283d88111a21c484c307b1868a86e83d93a454c90c941c1ec6892e0f66a84b8b718c17c2747b06a4544b9260be25cb11210963d4808630f62c4891150d314e2dc6710e25c3b8a92ac24c318b72bc46c468f51aa1f65787f19615e20c848ab3f431c808af1965b855952678318c70d2344408d911a0d118c5098613c20ca906940c5894a7183a85284b03b17a164639260ea40a2a3d424c1bd1718626c5283ed172ac1bccd3dc3dc61942274454688d329c28c65907057956268651ea18c5687d38c45c264ab08b9623d85e95e38c950931aa2943d87e98615e2ecab1091ca3dc2f4671c61f4ad0ab18660a3e0960ea354932a440c7b8ad20e0945f8588a719c86869a2e424424588f51aa1f690a3a1a226ca911d1f4cf0d506f07b2c51717a12e3dccf0cf34c38ca5404ef))))
(br 139
(br 106
(k 8 20 0x394c90f6204550a7156718950870ba5982c4648571562a8b312a1087e8dd23a0842e84d9926184d8b340c40464a260952ac5988d0ab11a538991a426c21c4691929c4f0698c62c44d8c30752cc7183a9568f8908758ba32481822c369927b90128c1321c42b89b3248685d0271ec1548111a6884d87e8f64647589709620212c8d0813741c4d304b3ec096389565e8388f51ba1e423a1b4630fe6491214e28c558559620eb2ac579ee0ef2acbf0b33a43d8488af14e388de0bb1bc2e8810f2284a9)
(br 91
(k 7 18 0x11540c394d915e10f364f518e21e6687a99e344394d32261ca808474589fa3ac4d88c9661a6728ab37c20672846883404e311d0c93f4878ab1a66e875a1a13223e6e8eb1021ec17c3d97a14e3151d1627d830c6e90234c6c82e85f09b1262ac6915a2051d1d6186468991c60b25e8379627b84c875192192264cf18a30c30d150753dc1b43b91a23a434951c6364f1)
(br 97
(k 8 18 0x872f45884e04e1683f0c604e3485e8e31421c81e87e9061645d8ba08f226134e51d40e46c85d23432c6f9031071be174e90558ba2f4469ee0a9174f105d3bc16241c558ba44cd947409c4b86511a0d22c44c90623e2b4bf3d411a7a8fd15a4547283c8fd226394bd12c2f44c88d3744741f6558bf394508970e31be365150fb344474688973d41d4509ba0a13ecfd20437434ceb0e93ec7b8698dd3bc264408913f420c3a9e2498474749ba112374759ca1d67b86e91a1ca4e8d10e53d47888f8b10eb2cc789fa23a568688dd1ca37c2043f86d0e68e8e3454c9)
(k 9 24 0xc6448dd4741fa3484d9ca638b306f1ba5d83f48c9092025f9960d269826cd33c42ac838598de7785586909621c21d0337c1a44391909640c3787295646c0f07e9ba1ba17c8a8891a67284d9be108729ea14620e28cfb19a40c848fd1ea3c441cef065a2a7484e9be34c808ae12615c558970de758698319d60c6748871ca0c6254f10879ca558932c43ac18c599d23c434c758de1664984d8b33748d0891621d67a89d09b1168a9012b418c2f87510e0ea498908ae2b4d10ad10e2742e84b88723421cb10d27183649310726c3a48391b0933dcc708740c31ca311922a4047e89721a3448390332c1bc2587b1e22bcdf0931ca29c438cd0a344ce30e32cc07b464599be24c7d8368973c441c818fb3748087883da3a3f4809ca38cd30e3166196498b11362263d9de0e626c24d1307934c818b34243bc878e311b40c658568cb3ec2cce92ac15c6382b8468de394af0f61666f8688df2262cc970499e22c43d9fa0f62ac7b8ee7597a3040c941cf1206304658df15a1033c4598fb0f136437d1d3f4162838df4243f4868868fd334eb09b1be2b46ca021b23f4284df11b3c43f4dd1267b8868fd12217a808ab1421fa6487e91b3c415c4995a11e26c558c91262ccdd3bc2b46e9c61fa3c49509b23a14e20cfb15646c1062b8693ac598e316224c4a9d20f63c4648cb20e21a2b9011fa20e8e823cf12344743b83187915c878fd3a41e47d90f166588488648ae2c44991d3bc23e648951621ee419011a47198a09e23a1a47921e1044a87791d16640c6f9ee0ef2b47506923a1ec468970690f624c792f42342ad1d1667484d85309e17c990831d23bc878648ae58a2a1922344186f0d223e4c8508af21e5885889938c484538af2041bcb33d4cf))))
(br 142
(br 103
(k 8 16 0x1be7aa1e1d2908879b233434a0e22c548bd34c8482ecd33f42c4808f51aa09134c658a937d1f0df3741368f8cb3c40d28390d15a4248a90116e3f51b0631fa3c4d705d16e37c8485590121216e789a616e22c4182e9a60a8789922ec6a8619ae1ea6e89340c6fa423c4df2f4278458b21166a8e922c4d85320217430c890e6638458e912640c631010c21566e8b14342f4868f12543c4398cb242224a90bd12a2a4458b135c4548690312a7a9f60459a67d86b0c932c18cb30569f64184a85994a558529360de294598d517a174c30fb1522f48789b2362ccb703598e4885b8ab09d21c35877106818749151aa499ee1322424e8a909d284788ab1361aa2ac479150ee47ca507b2b4234971210c24988a9031e213a8d8fd29cef)
(k 9 23 0x1be14e2c48a95616e6c9011ba24c3346c9de2261665b8af1367286e9d21261263ec8c863394891660545090f2321f629c5d2ac24cd90933742ac8390f3a43ec4d9151ba6f83a4778e63dc3c8af0f63790105d0f71bc4990e17e23c8f90f1be3bc37872204d50ab0ab3bc748fd182424808b716224ca50ab3c41f624c559fa156748ef1e24046595a3d42ac2c4fb23e31c6f877a0e1be8182ba3235c3a45592608914a2ccab4541ecfd1ea3c4809090e91f62ac788fd1ea438198930f62acad0931566e86f8fb1e235c6e96e6481562c48392137c649fa3548d90f0d70c91023542e9fa2ec6090940c274294f117a3148d8789821661b4fd22a1e2648bb11535441c8c8a522a3c4599be7b84e8c719641c21e789be1e269869a122ec3f4c50df11626c6a8ab176464c93bc1ae6a8779a61ee789f611a1e216e6c97e1be3788194232421c3191b1162a44a9a6166418fb0d326437c7d8c9224f51031a62ac908d70de20c2ac529ee30414c4d8c11ea878264c90952ac378834644843d1031e41e43dcc907a35d1510f2328481f87517a2648c8ab3ec2241bc528c916e7b9e20c92cc369fa7288f8e522a17647cfb0a341c394df1030a317e77a121127a8819071664246b9b222a789ba0f23dc658d31e23d417a31d071627d83fa260bb44c44d071366f87786f4241d450a360921d458a3e0ea17cad3a4c3))
(k 8 21 0x7e87787e9ee618ab20e12e8487e8de11e25cf508d0f730d0f0fd1ec8082acf723e4248715e2061ba8f96e1ee1b28687b9ba3148f87ba2a10338d0120e17a242334df18a344648d91ee1c66e86e9327e8548e335c2b42b50d0973f4808a117e2ac2fd2122a1923f4dd3bc3f4434cd21235c424c912137440d011c67d88488118e404598d11ee41c34cef1ba38c819ea23621a8784a90f21a484548c53dc2c48a9de1f646c86a3e0d22c4468c31568381a89d152849d21ea2dc47cfd10946c6c877a2a22a31c6894a2063bc8d1627599e3bcc30c33f43ec7e926498c31fa254e510715c3ad0910918c2350d0d71863946f1073a41f686915212484484509fa21e749561be3ec8708740429423c5f8df30cf50619428186f9764047a8d917e83897101166878a11ae23e7787ea36162758698bb2123ac7190f23e7482c4651427d90333c7b85d87710e6e824c8f0d341c579926a8f1))))))))))))
(br 84
(br 82
(br 130
(k 8 22 0x8746c9090f0cb42427ce505d907146279ce0db3048484f16c0b6119fa0909ce2788d9361828f8d21760348492601a14619c9b3642024d8f31b678820d0718239c798b70e445c348379ce23c26c9f16e2351102320e444068f316e28cc307399e2126582a89d1fa718f30f536c1fcd105b37418c2d87989e8f87e8f316e28cd919417c738ef16e1024b89f10e8186586d8ce196478a30e212e23d1103899e3449345428c1c47f11e12628cf30a31567e8b70b740c28c5b93e7f81b8630b615c16cfd0fd14c8d84090108c31c7e8e20fe5b82f8530ce2586d9e205738c5ba225e85f87a89e18c7188d09311e30c439b60fe7c833a0620e779d21061fc808711e63a44049711e2dceb)
(br 115
(k 7 16 0xf52263b417cfd23634c404f91568b8951ae3647490307d8be7e87f9aa23444cdd4843e4f109306f20c5589f21634c51a3224218627c831561ec3f8fd07b1e62ac8d146156478678ab2551d0ed0cb27c5589314623d0911d07b484498751f22ac0f63a93e23d11)
(br 136
(k 7 20 0x1fa3c9ee22c8ea1e0945583c89e21e2ac5d0ab4242f42787925c464869a60de19c7f9f612a40c304f70ff364848d61f68a86f88f13e1bc708831fa2ac878fb2325183c89723227c598651f62351311523a0de2dcfb48422e3c88d1161dce90f31ea3b4708fd2361c68c97e12e2323d89f1362ac4688f4043ec33c9311e2dc1e89b0ea35c458459760ee2fc478f746cf1)
(k 9 22 0xb71fa4846f84da3a38c03c7e89e1462583c9d21be16ce111b1fa2dc749f20c31c626c230fd13ced025c2301e3b8670d723cf30f31d221651880a421be7b90f09b4748a88ba0e1b89085da3a21651877a3210e484519192fc2346290d27c6e8798d513e479ea15621c5b85e8b67d85d88b1662dc518ab0b626c44c7a91e33c26c6913e6d8788358ca1e44848d0ee2cc4d8458770d63ac3d89b16635cdd1563ec2f45b08f1a4ff37c8588596e1aa8c8950f53a4519210a345442c478df0ce1de8090f0de8d8378ed3ec21c87a260671bc89881106838798ed2162dce109d0f3394779fa11626c479fe0ee1b6478c712e1be23c8c9468b8378971ba4f9b215622e274c31c21c230d0d11d11d26c4799e11945c4744d9de6a8868d71fa4f84b8ef13e234f916e1fa22e4b8cf1ea2ec5b88b08b12e8688e91e7986989521a22c4789093a23a469660ca11e558791f66d85b8950ee1e44689f08b92a464608de16e4784f8d71b24ba2a6582ccfd19628c6a8fb2421b23d4768f11fa8983389f09f20c44d0f41c20e3bd1712e27d0b07688f1968ba120f63f4339071468c86c8f11fe3d4304db1d23542eced4543846183ba1636d1b10f11e33c3bd2109746cf3079a1e42c4b8799e23747798e4983b87b18e19c1ec394df0ce28c678e911e2583d9fe1da3747d8d710630c878909e625c3ccf10fb3e41244585f45c3cc8b9a61ee19c2f8c117e8c84610e27c4b88f1063046589b04f0f607a3a1e611928c5fa2e1e68e83551718c26d2109b3842fc870f324c28c9f1211d26787e87b3e416cdb08911e3ec499fe1ba3e0ee0ab15d0d22a1e25b81d4bf19c4342b97a12e4648a8ff11a4f84b8770ce6e82e83a87d17a20c4594611a20cd508d1027e841a0e2f83cc2b09228c3389f21d03))))
(br 130
(br 74
(k 7 16 0x578de3f8ba25cd510e0ba7988091a0923a4ab08d10e2acfd0fd05d1e64685090e6083cd0d11a3b43e90907991a7e84685b0ea8d86a1da354738cf0d21bc2ccab4442fc63946101234558e91a23d4838ef23c24c3790122a12e688ed0c71264395a0bf2845783ba223e48388696632cb7)
(br 78
(k 7 20 0x2dd1b1c626c59a0244419d0712616e878498498ea4647111d0e24188388d96e4f88e9010f90b63acb71de38c8389f17427c499131de41c114b723c23ce50871261828397611e1ce438b708e1de4995a0ba23a4687515a394418bb0ef19e40c7389721ce909319e21cfb0831861ac24c59a360e2758fb3f42f44188f1fe10e5b82848f234f3)
(br 114
(k 7 17 0x1061f4488738fe24c1145193e0fa2cc7707d21c304a711e0712fc4f88f14e2cc3b9fe16623caf0810ba27c498873bc2f42b86f0ca2ac4988588f21a4fa0e10d1c44788914e42c498b310e8785388f13e10e518af0711224995a0e21e48088f0651fc3487d10226c1c49106f21c194f90913741743290f3040ce318932851f0ef1ce2245f8af0f329c5090b10727c75)
(br 86
(k 7 18 0x21e4da067d91b2bc6189323207911e398a31827b82d88792e658498c112e698498a32323e47b8e142c244478871265d87184f1ee0344483d04a4052104f1aa0f45789b18e0be4b8e90f946d0904389b1c6678f90813cc4490116e668609e20c615e4983397628c21d0f0af25cfd11f0961bc4091112e2bd150f710325c5b8f51ce23c499d609b2043087a9221c43c8579121d6304448d628cff)
(br 94
(k 7 19 0x9312220c3e86791a11a3c81e67383243c8b92e4041e431a2a08322e3b51511433c518b722a438538f708a25c3288d22a7e8488971f61223e88d42c4041a84899e908538ed3d43a43884da3a20c4849113e1fe43c3e9461422344f96e6e8244f722a1dc8087d8a73fc818ef10645ceb0659fa13629c559e612e3dc739aa19e29c738ce4483885d16e234f904194248445c9b07924c8089f0811064888088323418c3c8cd1ce3f49090122507)
(br 70
(k 7 14 0x8593e2dc4187f90b1ee47867a3619c0cc678671d427d07444608fd20e1ac454ab00d0ba4088aa161028da1e10e19d030d91227488388f0c620e448e90e93048d82dd1b20477a022163a46d8b719623659880a423d447a3a22a4741dcb7186142538889560a22844091124cf3)
(k 9 27 0x2a8cd11e27c6782e89f35417439cef1d27e8f50ef19e7684f95e2fc47887102668e91421e6868910610f21c44898a0ba19e21ccd1a4404890870ef3dc8ba3a0e2244708849021a4224d508a1284988f05d20424cc51062241d0b722e22e629fa0aa7a8678228893142dcb322a76823c438611c43c8830fe168498498ba21c5b86a8787382ea2e08f0ba46d171e619c3b8e71f629cc509311323c518b733411e228810d4ff05d15630c2441e49f1e620c3cc48a1e6a823cf30b22444199a0931c43787f1061682dc5d05d4346686a186334f504499e344868e11262dced41c174678f517e13e08f2ec4899e2fd1719a0f31744f91d22e22e4887f1067f87c9171ce1fe2a8b70d22ac3509320e11e8986c96e27d0f37413e478930c220c3f4811220ce4484485d1c427d0d23a08a1544f8ab3741743f91711e11e2a86712e08a438b7055196474479ce0fe869aa0822043985f0fe1ac41871034204388409ba1e4174911120a82a9ea0c213e3c82e8c5204388890740e61fcc51e61546e862a362dc2504512621e448831212447690110e08a7a85a18a1a44088720210e558830d412c5b85b8421642a89305d2444199a8f827c418873143787f1ba2bc5f847871106838518d509239c5b9fe0ab3142481d06a25c7c86290e434124dd16e3d476a3e08712241cc50a316620cdd43c21c4b88f10f13634493112244cd0f42ac418d506f2241aa7e8cd146408f508930c354474f527c2444f96e21e2245189113e2dcdd1942bc8f90f19e1747785599a21e2442e8ed44433833c6719a27d0707693624c8e8f514e7988086705d3cc3cc3389219a34c508a730433c24cf51664851131424c284498fe1823dc9f1ce12224c4195e09e4384449b122669aa22a1743d51d3a42844f96e3a8448871133f43f43187530c21c690799da33436c8720429c519c208f3f46d8cb27c30c7c96e12e36c6189f3ac36c678d13747d)))))))
(br 124
(br 70
(k 8 21 0x10e2266783191941c5b9b632c698bd22220c509ee14244c9f10d2ac4646390906715e698971168d8459072222ac2987d2124545391340c37c4188b0fa29c5b8a147c3548a8b70ae3d4458ad21a29c4f8fd42c38c8f8df19623c779e60fa7f84585990e10e578ab05d25c25443a1a7d86d8cf1fe42c5b8a11664244f87b12e76825c951114548f8d314240c5e8a73c41ec558db21a0f614c4490e10e7989d14e11e41c9f07b11e27cff43c37c819131d22b423c3b48315a15a3489d4742447ea0e0a623c3d8a713a878539e614e19d1f0951fe29d210f51e62ad1139c3542cc7988f3d419c539421fa22c538b747c1e65389740cdd)
(k 9 21 0x5b0872444089d12a0f621c8b13612a43c438910b70cb2546287517a2d84f8f710e2546d84387746c18a1209e36c7b8870d22383e8729222244a88b194f108f0892dc3489d11608b43c9f05b1ecdd03d18a0a21a43b8bd2220cc4a8db09532c909e208b3ec4f8ca09a32c5786911d1d0dd0f32046189113e21c4a9ea10e0c2454b70b71362bc4789d2f47685e9e230c2dc578d71d640c6190b1964f88f8f51fa444538f713e2bcd50f318619630c9f0f515e4383f88913a5ea1e0ae0a21d4c310e0fa408638892dc44c7e89d27d1920c0d2678511e613e2b86306293e30c798f61864a84a8df0d65b8879d222e2bc7a90e4b8f621c8e8fd13e08a6286d9ca1fe8a8619e623230c8109b11920c2d97a22a3b432cc512a6782291523e6a83d8f123a3d44b9c20d220c174748951ec3f8578f72044548743c474474a715e25c5e9f60fb1e2898b31ee25443a1a20e44c29c9f23620e45c7b21a6e9420573546d84099e232618478c34044642e97a1ea3188c87aa0e4044a8db1ec404508bd1ea4383d90717a3546683da220f64e8cb0871423c48f44c2f45796e0ea3544383dc539aa1166690210e7083a8872f42248396e869a61da3746687f0894842b4668891063747e87e9425381ec5694e8e84193a10e2048089d2bc4849107b25c20c6d8cb0d23ac8f09d20e1c47b86711e0ca6d8539be4f82eccf10213a618f30ea36d1108110e1d4b30971c223c2b48399e3ec9539c12c334711fa4843f4334712360b8328d61021243920e1ee37c839fe0fa1c4488489027484088d98a4381588c9fa3342f8fb02b1d5110d71ca3ccd506e8ca5b83a88f1d21d223c6b9ca04547cd50e91aa6e8b736cab))
(br 112
(br 78
(k 7 18 0x2b4ad3ec1591f20e4547391b26c618db14246c7383ca0e1ce568ce1b6084769071fa2b47b10710e2b43d84a9e22344b8ba23a0de569a6136112438973cc24c6d85b0752544b86995a39ccb0f511a2027d87392a2847991512e1b63dcd315a8888e91f1c62347e8971de3ec56845a1a1fe7684ba2a6085789b17625c39c4590e7483d86b90e15a4a90711544c7f8fd02e92e4547f9d22227b8459828787985693e24cdd)
(br 74
(k 7 18 0x868869564447e89720601a3f42e87790716e6085f8b746cf11d27ea3a5b8651363fc748a320e3cc4747ea2212e8584988d46cfb0439f621a6c8bf2225687d9ea16e3a43a89b0d2234438f51e621a24c7f8de2064b91122e484d506a91a474d310708708e17c3506f10e5684996e8785992123a2ace7)
(k 9 25 0x22c3f4890f61e44188592626c24c459420ca24c3d87f07b0ba4344386f1e4174868fd23a40834cf7224d50839022222a90b09743c1342a942142228508611740f64587492e20c42c931941ec8a8e521a36c3086b20e45c3f90b1e4474508793bc1a4409ee16e1942dd0f1ce38c43cd51ea12e228eb22a1021fc3ca0e1ce7788889345c890830d5204508690fe7f97a07b0ba448a11021be28c5b9071a4204553b43d44d84085d21a448d50ed136518518b727c17e4487f0c24b8da3945191339c3d45fa3a3ac2245d19e1b4748224e71026a91521a1ca6988a8e512627c4d8de20c1fc408409ea24c419421d21368e88690e1743690b43c1be418791421f63d82887907a20c8190f2241ece70fb1ce7597a1f643c8986f13622241844a2a12620ca11663aced0c12223cc14cbd0ba22a5b9e23a84386787b10e3d47f907224224eb0f127c27c6d07528c41c9b08b16e4b8838cf10625c6505b92e27c838d211616c3b81ec892fc738d31461944f902568404bf1fa34c838a115642c888ff0f512e21d0f10f0bf3b483a2a222454f307507541c3f4d50ad25c33c873ec484749111e64747e86b8f324c8184495a738344d321e0c68fa1a22a1e41e5210d63cc7b85d1b67891a0448565b82123645c85822c24a3623a5b98205b1b47a87919c45c2486d16e7e84988d0d43ec6d8f61021644b88d1ae47cad0b711624c4d9d20e6204498690f22345d0f528c24c408831161b645c8390d1e4469421fa1b68d8a32ccdd0e50bf2243c8ed10e28c4f84f9fa14627c8311517a4683c8fd0ca3a4469ce22a2cc678ed2842268a91d34c45421c5b97a2844695611622e438a71422350f07e93e1da4488d3c40ea448d11562847484391a27d0d06790e194758f12b42041ec891662844848d3747d)))
(br 70
(br 106
(k 8 16 0x1023046585d8b34446e8910970b324c419a2212166888bd1de3cc81a1e09721e68909222204489ea1ba43ca1051102244889d208b102878fb09f444d90b314e30c508ff22232c8aa421d24546d9111e655834460a263647e8538df196908f30909fa8f859a22738318db09e0e7304890db3645982884d0be458ef34c2f46d8f321a42425cfb2062cc438538931127a85091509e768608d10f67784086b08e9084a8870d644cd904fa223cc599213f519)
(k 9 27 0x749132424643a8bb10643c4386e9031968586e90d3cc808d912a1b23fc7995a0553747f8952423c4749ce19e1945b8b33f43f4748b71f63dc39d0b1de10f3a48c9e61fa688679b2498478ad1962dc7393e1b2374ab0419fe24c8c8659ce244454f30b742c2dc9f2022accd0490ce2dc8d8df1962545698608f09a14c5f85999619ce72362b439ce90fd27c464f31027a8738ab0e70548c90f0fd09c6184b21a0727983d4ad2023cc812364843cd150298813cc559212dc2445591321e3ec908c324c454128451d2154328f51be40c38c490eb2b4ff07d0f62dc6f8fb1191a4658ad42cbd0368eb2f4788659122b41ecf50d20692f4cf0748f11e643c7a97a4e87a92a19a608dd1026d8404bf1a227c3651909f3d43fc40cc343c20c579f624c4043ace91a25b818e3c97a2dc3a9e208f2f47a8c136c1447a87515a30ce710b17a3648c8c322a5585391512622c558fb23215637c49a1a79a221151945b8cb2221ba6088a9d20ca8083588914e2283287888a304304e90f31d28a93a1d222a658530ba23cd90f308a1be1fcf11823a4ad0559d222a6c8749961f6338b71823c43c43f8672b47504596e2ac6ca1a1114048a8cf0e94349511511514e3d8d31b23a42988f08b22a569ea1e6374114f11f639c778750650ea4e90d1ea1ea4a9a206b30c598631031122cc7b0b71862cc830e73ec21c539e6092284bb3f51d1071423444047b0ce2b4748dd0933cc285150579664083d83aa023cc1ecd11fe454c10e711510c2fc738f63ec378911b6166638f344423a509111e621cd90670ba17e3d8db2362b479887424144488df0d20a2848b31a2204cf01b0ea2544b8f33c41d44a866a2a0ea568f51ba16e79887091102678b3464ed))
(br 118
(br 64
(k 8 22 0x7d8b6668470ea0a441c3d0a245412c668de21e3ec7992e23a6e874873186424a1067a0e45d1907322a5f83c8a13941ec498c318e7a845ccd10e2846e83786915e40c508966d8838f312e1aa1e64ba223fc6f8799ea4743b88706b15e2847188b45c2446098e188879190f227c438bd1f62844ba020de374508971465985d8a31361dc4789f04f8cf43c7d92e30d1b05b12628c3d8bd1fe09f1ed1707b122599ce1424743ecc10794448c8dd0dd1f62583ca3639cf7)
(br 94
(k 8 18 0x7d88a17c4543c8b8129d221e38c7d9ea4243d487a021ea284e70f51f61a8448cf2124351906792e2847383da32222448eb3141ce38c83913314f10eb08742c618a110727c21ce70eb224750c5142232788f5116244dd02ca0e31c3ac752024d84b8478ad27c7d8718ba1061e5072262123d89313a20e8c87a8ea2a820c89078906838839fe1068986c8e73ac26ca10a11e4e505687d16e418cf0f125c7a8ff1b635c848dd01b0624345b8d744c28d1109b186508498a11e515)
(k 9 21 0xf50af3543c8db07915e4f86a8a215e5b81e507166145110d540c20c6288b9de44c1bcb324cd722a1ac3b8839de38c4188393610e3d83d96610648a320c721c3788c86d8de3a9170831445ba3e1221e441c4f89309335c2ccb743c4648716c21c21c9f05b2165b8839162ec758619360ea2dc4f8f610e1d4510870ea8b97e0aa2323a91506a26c464951aa3142fc2cc4d9b634416c3791612a5d84f8f68789133c35445c6793e4348a8629262b42b43696e2743e84789b1122445d0931151a48b89d0fa3646f09f3d4dd04d0da1f443c9d0d53747a86e8aa21e2285b97e1ba136438b32163483d85523626c228ba12627c438513149707b05a45c288368bb09d1ec8710716628c448ea18247c1a47b1764985d99e2120ea809d60a342435d1d1fa4651b11d18242471075119046498390753a41e41c8d21ec1ec9f44433c599071d6489ce2cc8783623c5d8af1b624c4540ad1320e24c8088e1861ec5787d0c41ce618af1cc464628d50ea444cf1190ee5b8839361260da3d9ba1191d48389709710e2289506b2dc5d04d91933c598b743430c4a8752022dc6d8e70e65f826ccf17e2bc43c9316e7b94207216e3685f8d215a228f711506a4e83d89f126274550450da1546e90b0fa2e85b87b09a1542e88a8892b4609073941ec4f88b90e2264998a13a1b24589b10624c1b46093e136448ea10e2225b8e7254f10738ea1663548721a0f68386b8873cc7f84587313a1a42d8b311d1eccf07b0890ea33867a0e3a4284f31464981d5070a23cc598dd1b6224678872dcfb)))
(br 64
(k 9 21 0x8a9b6434434f308a9b627d170db18a368750db1f47e87f8db0d21ecab080a2e3cc4f90d1fa7288b9ea1e6568628e51ba32c7b8cd1fa7383145d0e9182368748fa1567e88c83a9e63fcad0e536cc30e51fe5b82dc799213748688699a1ce748669fa06a568568ea6786c8738c3156364fd1b60ca15633cc516e36ccd0359011b2628db1b4434752120e33347e8c30cd3cc3aa2a2021b44f8c33d4404868f52b42ac5b8c31b6454868ad1ea284e94441ba108749861e67e8cd0c3394374748e51863647ea2e01e30c6e9b621e15a8b8619e63ec6d8dd3d4424335112323f4678dd10f226748ae1e637c244818f345c778cf0e90a65685b9b63d88691919e3f4728d91a42b4364a31193d4749090f52247b89139c23c7984787b45c21ce70f32dc88a020ca3745b879116404509fe5e9f634c618b720633c7e86b9074443947907936c778889ee11136c37a1e1f643c418fd0fb20e669e61961e46ba2e22245c7992e23247c8b85395e1364f8d31de23e878db284424224c113e22e22511111244509ce22a34c4f8f321e2ec818df1823f47a88691f1ea8c90910939cdd1091f645c509110f23f42ec5ba1e39c909fe6a8464c31561ca3a4c50c33d43f4ad19a374888538dd1a611e2b4d71b20cb14c3da2e1f67b97a08f3cc6191912e29c32c6189745c43c9f03d2bcd509f15626c3d43d9167f8538609ee47cb707523e2066c86b8fe424798329761ea4f86e9fe17e1ae6e865156448558893dcdb0f714e28c1d4629422cc6c8ff1221563cd1139c45c8a8650da1d41947d1ea27c1b4bd1192dc3a4ad4051d)
(br 58
(k 9 21 0xe7304838c33d4858c509d1d63041ece536c748608db3341ed150df27c5586d96e1ea48441d192064547d828cf51b422a57a122122e8e90e923236c7a8519ce4542e8931f66690b35436c4389f206404618f50c139c5b95a15a115334d513a2dcf308a8de30c5f8a10d221c5586a92642c5ba1a19a4246886886f2124841ee79926454858b7354cf07116e3a4f10df07389f1562986746c124608421ce3bc39cfb1ea3d86a8db1ce424599460d722421cc11567986086f1562268a8b302a3883689510b1aa448639e61824247b0f3274598ba18230c8a83b9567483cc9d1563547d96e1e23cc7d86191239c4f8d516e5687986f9aa1367486a8f613a5b81d95a3142dc6933d1d03d92a42c3c51d0e92b4454db0b722a4986d90b12a4548099a23a434c50af1267384e90d23a28c5f88b3d434c3448e9151667d8509d243c40d191c639c17cf53541ea7381b98a43429c9d15a2dc3ac4d89122a6a93e0d93143acd511d254474e9059434ab09b1562545b8f512679a2211d39478878a221226f8e905f22245cf50f52023d85b9f60db16e29c3c90f454f305f3bc1de3d8df1d23d4d51ee39c454454e5222434848f50ab404890579aa0de8b8ab16e30c3d84189b3cc194668f522e2ac8d91239d0706f9e6354558a122e1e441853853a22788fb1ce12622cdb3ac4542fc509d61ec2886515613e3c87d09f22c17c4f8bf16e4447b8df2242444da0e8586988799a1d65f8e903d0de194289f6122738218f21aa444738693143a4a10df0e23a4f133cbd)
(br 52
(k 9 24 0xfd202454608f10fd4444a88895617a4389310d2224f86c95a3445b88a8873342f4464df1e221c4989f16e3ec19a888c53dc77a160e330c6f89f1b2344698fb3d41425e8c513e20e4785e93a11e888ab10e13a498ad093254e70e715621c2e8c118624c858b739412e23c4d97a2b4608fd1562dcdd0a716615a4187e86715a4987b0bd2843e84992a17a12a558ad1061ec4f8eb1764784f9367f87e89d059254444cd0d72f46e86689f17a878bb0e71de3748c95a6785e8a70872847f90b1360fa8886791113a4589f11113a4988895a13a6e86592a6d833c870d923c4b81c926284365110fd134444184fd484184dd08314224c4ba2a1ba25c688931421c4608d92227a85185990621c4998a12a484519111262b468a1a23243c334f5043434889166a836c7a8f610e37839a0210e8583d88712e254658f739c28c658ad06f2f49f087174868314db06f254cf0cf0cf27d110cf17a1364f9fe0f644c4a87b90e10e869aa22e3dc888e708f3fc0c21892a5588788f9be10e788ab23212e6e8fb2dd1d)
(br 46
(k 8 18 0xf318a18a558451ca12a19e2423798a0f6668ad44430c3944a956318628451564387f8c31ba2b48593e12a2b4930628e5474374729121e43146d0fa254568eb36c3645096e1cc488e217c3386107319445c45c731fe3ac4a8d60e2378838650e22547b0390c221c6c8da14234c7d8611ba3c87d88b9561e47f0498873ec698f322e1a6658d91174443dcab2241ec2bc871422450f35424c21cc311911f30c6f0cd15a3d8e505f27c718b727436c668849aa1b6728d921a1d2142848d91c63948082b96e7982b9fa0de1c43b8790fa7f88490114221a558fd2324841ca2e22e3947e8930973cc7f8651b67886b9131d60e61ec3587d1de5083d0891947f8788f21a62248789b14445c7f9072ad0b0748ca0f6224c51aa12e3c49f10f164284670f72443150115a888388a11362440d6849e210726c568f11229090d374bd07b06f33c7f8809b621e498870fb2dcb3)
(br 106
(k 8 17 0x7f1ce328830e60ca3d8ef27c3784f9267d8d121a308c50b71264588696623a778db1e407f27c458931e47d9fe05704d1bc791561423d86d90e8783c85d8f621c4f85945c1ee26c4442893e20c650f711f27c8788788e2287321a1fe21c7790f23e25c4789a1260e63d8510de47c24cf71111072ec7293e116868aa13e22c4b8872b424c8f89f22e21e2b8db0512ac1947b15a658e209e13441c7b8ff1b62a8558f71e633c6510f1563748c82d10e212668351ce0ca6d97a0de8b87d8dd222569120ab0b42228f8aa0d61c43d1be1be27c478508aa228ef03d1de30c4f9fe08a4547ba1e0f621c3986f0ca8b88886f23e2225b95a4884186692221a1ec8f10311e5b868848a2e4b88f8b71862ac8911f13638c870873bc21c418db222898da20e0be558450b32063f47b0ab3ec6d83c8b318a39c448cb24c11e49a260be4388c88721a3ec899de10e464e307d92621cd70890eb41c7b8e92dc95)
(k 9 26 0x6284587b12a668379861567384a9fa19a114328d127c4344f96e0f67a87e92622a23a678ff07b30c9d07b13e2dc7a8739263ecad0364439c68a8772123a48e8b73946f8e72223a427ce309f40c7b9ae11b2227198a0ab35c719113f41fa3a4d723c38cf10e33d438c8e85b87135c788f50cb314315110e32843ea3217e1ee3fc6b0e3103464788a21e21c8e91ea6e838c390424450109143438c3b9361ba4345f9211fa3c47a919202538628f50f607226c8713e22e7f88789d0f2499de07e9124384388a1bc1884199622a5b83d8a23fc3fcab11116e7b8474ad1ee3183986f0f28683d9267d81bc2890939c4987e90e27c45cad0e728c45cab04508939c2887e8f6454818508c60de8090d0868de25c87986116559e61e65b8358ad0426d83186e86319636c364392fc868f523221e464488390f62883d90e27c558ad0611091acb74740f68b89f0c643c438b738c2023285f8de3d45b84995a22a24c8923a23a5588c8659e22ac9f4444442747b24208a1ecf313e2ac268728f70f73cc8f10d11e31838a3621c1e64b9462b49b06311e224108f52361561bce708f1122283196e2b449839ca311e2b49f3fd1f1111be12e33d0b07b47c778f704ba22618498b74548788883d96e4551d09719e21c2fc9f45c42c259ba21630c3749f19e3ec499fe0f615c318872023fc659ce18642c8e851a2e4644f9112ac24c4388f36c222788ab16e3747d8e71b6758488a722e1944e9368982889109f20c3684f91e2223c84f8fe1ce3184f86f0e427cb706f222558444831191bc558738fe2b8379111e62845b8f604d1e44e83887f24442c889124984186e9ae1fc24c910e92acff41cbd))))))))))))
(br 78
(br 82
(br 109
(k 7 17 0x2021e8f1105305151e23a4518539d614e6c8d214e7c824d0522a298789ba09b1a4e50829151a4658991463bcf50bd116375210c10c245c6f8e314e1d51d07118a3dc708dd22a132498cb0e7394184bd35c3047c9011d636463860a3a7685191513e29c758ed40c3d4818a30a73ac678df22a1ea8f8870a3474b7)
(br 133
(k 7 17 0xdd1de38432c871d23dc971d623a3043d11123a7687783d2c43d45e85e8ed1ec498b341423c519090da6c8498bd1964443847f8a31c68a91d11d3b4608eb14c25c4f8a70ae17c47c8740c28c4f8bf12e3bc2cd051628c83989b07327c5f8889030cb3b4870e93ac38c459468d81b44f97e13e8291309915c378729462c4c3)
(k 9 22 0x6b16e20c6f8898618b13fc5986b8b723e2cd031f245c8b1032263845988b12c3fc618b60d67381ac4c9011a2518c11be22c5b9070b67187b86191337c40cb718e39c44ce31032cc9b0b705726c458871261167f84d88b45c2dd0334c30c30d131a613e30c5b8771262c4e31de1a6738f67e84320a43410d1d04316c364ff06b484838c121e23a44ce30e73dc8b91f0f6798898e51ce3a44c8e30c30a65184c8e935c38cc10c10aa6f87f8f50ef39c499a61ba474738e50c322e37d1f21a14c484c10773b4f30419460f31ac3aa1e1463cc748b1182248e70a316c36a065d826cb71c216e6f847c5191d0dcc302b39c3c4518fe0e730c9304529c28c28cc30df26c5887990e44cc70e30f327c538b717e8787387198644c6fa0e17e39c898871260a64f8c306d37cbb02309326c7e853a2621d0305f98629c24ce310e2dc8a9a617e2ecef0c320639c484f31c247cd746c4847387ea3224c104ff0f31ac1ad1b0e31fe5b8598b73a43b4738f31fe3dc7907905b8d690a2e0f63cd1307f1ca3d447962414eb08da2227c899031622f476863047a224747389f30c3dc7689321c116424729763f46c8971a223a3984b98623e818ed3cc18c4f8e11261ec4384789730c1c63997a3b47387a897465170791ce23239c6710e242698818ee7f8768d91624843b46b1c65b9960de1ec1243e51f1c622845c9b12e0be478da08a7b82b8930f61888b9030bd1b2619111961e63a89318c1e63a9667d84389f1ee414608609761a226d1d1fa3a447c8b8fb1ee46cf10e91a222c4f8b343c344388f13cc1d4b710f0ea7082dc7f2c43ac8d88b1f62c4d70e91821324590f0ea22a5b8f148414c318bb0b122c2d89316626c2c4fb08b46c22cc344444c444250ba16e5891b464cf)))
(br 132
(br 114
(k 8 19 0x1e20f64885d27c378289267c84f8934141744511b21c0913c46e9f25b84785094623e3d8488a12dc7e99213e0f61bc3f99224c5ba3220647c23c5b99223e7c84aa421ce43d1d11d2168c9051d23a9010a30a626c28d0b0ba1925b96221e126828f10930f424cff07515c3c4dd232434434518eb1b65b83f87b1226484b8b71ea3c4f32642443a87b2061e440c2892e12e498509011e23f8738bf12e618738290ca1e4d70a31e63a50507b2423244d9131468b84989911e3ecff09b0f222e3f891464bd09913e4045890d196364ad0710a146c4151f0a60e228477097126718bf1012b428c53a321e28e8539221922fc878fd23a1c4b13b425c4c84c8de17a3c8809ce2446e8d10f93c41c47887b4141bc8789747489)
(br 134
(k 7 18 0x9f22647c8b0ee2243c97a11547c510ff46427c8c8ae07127d1d0c91f21e26188b18c3e432cc92dc3247e8b721c2dc518c10e22b48192603921c4051f0f924ced07387a4742884701f44c3c83fce716c44c7594e1bc1bc3c8c943c3e44d9ba1263245e9f63a8378b72cc0513c4df1d21f26e89719248473856a024c82ed130861cc2ecf30a123e8e9031f61fe3249b0792cc3f45b88f24c8d0d913612a8e8cd0cd3247c8b31a23acb1)
(br 86
(k 6 18 0xed1f23ac638759921f66888a9e23341d4498b73744992e3ec788791921342d86516e2548a9ae19625c2644d1e2464df09f3a42dc3a8b13643e46489916e5785b8c919e24c658f739c41435840c470f23a8619323a4f5)
(br 121
(k 8 19 0x17e1947883c8bf2f41946d06d17a648588872543783683691a254788650de8d85892e0b60da5b91b0bf2544394217622c8d8a312e32cfb06d09546ce709f2362f50f08711a3c440ce72362fc649151640e65b88f13642c8d8fb12e284879f22261ce8d9a20de114878e71da1ce40c4d8ef1962c8268da17e1948a89718a88827c913c415c4788728425cd147420e4051d1ea8b81f5050b71042dd070ef18c3690b10b2f43d44149b36c35d1d0390ea6087a8c916e4c81f4b113e264710733f521)
(br 108
(k 7 16 0x30c5b9222223a90113e11626c21a3a18e36d0509f16e42c5305b8ba1d4e3041c609c66d91a0c60da718cf09730c839622263f47488f16e46c8588b1365e839c9115e16c3f866916254278972cc46c4b8cd16e2c4931191620e22dc3da0a0f64441ec5ba0a2e87509f0cf2c48f8db0b6468414cf1b67d8488753b446c7b8b10ba5085b87b89f464598599de42ce71ba8187d8971ce474318451ba09243c8d1c619a38d0510f3b489)
(br 129
(k 8 24 0x8b0ca4887109e2840b03295e1e8790fe07c4682f8839221ac3c8710913e46797e142248518b611a4746d0a30f633c368490b615e28c9139c11c4043c8d72dc7390b22e7582c45f8922ec2fcf71d2284828131ce4b8668488a3454fb0ef1323e4dd0c91961ec324990e22dc28c4887112e8e8244a30e28282dc7f11625cb14640d64b87b0e24140f8251223ac4144c88e2dc25c7f0eb16c374a31f68f83e82294624c7d83e468856488519ce09f1363ec2b0b63687f46c2844b8d719a39cb30a316e4644f89114e26c28c7b06d2347d85389f1ba47ceb09121cc1)
(br 137
(k 8 18 0x1924642582589f414324570c318c4447b0d721c42c9304711107cb710509f4445b8a708d3a437c1f0fb11a4589b36c3048287f16e32420a6d8bd35c8591933c07c2d8a316e58838d051360f42b8a71a222d0f0578ae46c454a723e254ed04c8ee20a479150472dc538499367c82381e88b07d1705709521c3188c8ba07a8289f0a13e4324991262c45b836859444970fd07d1241f23e96e304468650fe16e3c8c308f1b42223b88f22e2e83e8772641dca307326cbf)
(k 9 21 0x16e22e658bb0af14c14d190578a62d86d91606da3e4647488633c458711ec4d87d85899639c7c90513645c2dceb23a1162dcdb1763987e87c8c91fe35c0f4db1ea33c7589b1a23bc6e8869086591f1fe3ec3588b1f21f23d87323a23a589170950fe6d8c6056114298db0c632c7da3613e19e20a4f89911d0f6648971da8f83b96e11d25c5389b20e1ec1a86b8fd063474b70a71363a85b87b254e711f0ee5885b88d91a3b44c8b109f176314588db3e4f509b0f625ca10359fa13e3885896e32c838752bce30668d716265877a362366889b0d11ea858478ef11532c234d11ae41c484f536c264dd0b70b67883c86b1362c4eb09919623c8d8953ec46c11a8d8751c48283507e32c43c8e93213e4547b0952dc589c64986d85904531c6889505724c7788d8cb27c3247d8ef1ea458b70db1ee3bc7397a0ea7484c8e70ba2dc7108b1ba39ced09313e0be5e8b72fc454768e91ae414508e32c4a304721e1ea3b48d0f2344234dd1051422d82dd0f1bc2c45e8c13ec414769ce1f635c7392a22e42c4c8b725cb308f0f66f8f50ea4745e8c522a1fc4b99611e22c2c4990b11c4164fd1cc3f43089748436cc70f514e2c46290b22a5185185b8e61c50501b07b28c8d9110e25d83e4b71fa0e61d49920a0f28884b8c51c41c48e9e24f837c369ea0bb3bced13e1da4a84887b0f537cf90f52f41e4c51a20de1cc388478f27e85b8c50b627c3f9e216e758ba13224c8a84f92223c1e86d10516c16c5090e0a228c758fe0b61c47309f25c4747690712627c6f3041b424c4b89b1be3c8710710e64887f0912642dc4c9051d4f70ef1c611939c37a3e25c2d82d99623e7d88c8991da7f837a0e1ce25d17224c3))))))))
(br 116
(br 86
(k 6 13 0x1111ce39c992ec2c44c98e35c2c4d90c92bc1fc7093e1f6334768f617634c6ca161ce6d87c9ca20a21c708b13d44141d5111f24547182e95e42c6d8368873d4cf)
(br 142
(k 8 23 0xe620c3586312e0950e41b93612e3886d8fe0731148d1172267e87989738408a5b88b90e41c1146c91a69838cb71fe41c8686d8ff10641c4b8e13cc2dc9b14c14c3f8951fe28c3581a4f320e255171363784d87f19e4348988313e28c4ba3613e21c3a83791a8584b96221e888599de11e2541d82308614c888858e31cc2546310b25c42c8311b2cc244a308d9a63bc4ba266f84b8b315e42c1cc8708790e7988314676823cb106327c444b724228c7d0698f11ac3c4630a623e418908912cc9906f8ae1da3a8489321924f83090e21a264438de414bb)
(br 144
(k 7 16 0x8f1849b12e2444f87b10e2347784d88f12e222439f610e25d0b10b3f40e64d826c648e13cc8f08725c304a30f61924884b966378358c912211e4d88708d992308468f610e7084f89b0f6888b309b05523c439f68b85b8c91f63e813866891176404c70c915c38c67066a2e4387d92e13e8383488d1b65b81e8798d2304750bd2cc34c5b9ae4583591b2260d28b8b31ae42c99)
(br 143
(k 8 22 0x3249b1d63786312a20c89936454610ed42c3887f10534c1c43f8d32c426c8d13e17a14625cf30cf2c4858519ce7d8378338a311e7d91508d3b46b9b608d0f67d98a22a3e48689f21625c1dc7986722625d1122c19c31ccf0de19e3b8ed10d42c4b8f7086936738d737c34c404468951f225cf31c612e899032dc0f66785d0d22c4318519ce27c414b73f43cc4f90b1be3e4768b72640971947b07b1323b90d0de7786d87691a2fc738630d733c648888ba2023782849b11632d0d0f91365b8990d91061ac8590527c2343d8e31f227c798a345517)
(k 9 26 0x1073cc708c71fa37c73882a0235c658db1c63ac778f710b1ce21d031033fc7c879839cb10de598f90589664187308b0c237c9b0710992ccbb0b33842ec184b128c2c45b9a616e1667f88d10639c6f82d9c225d030ed11a858794341c28185b9fe2ec798e320e2647b8ef18a3946d90b1f425cfb1011de2c42c49b0b134c388c51fa1da4684687a9627d87f82296e4046d9161da22d0b08b3e42848587112237899034d052c47d08d304434829c213e2541e50d3c442ce343c18c3acf31a620c838669661e2458ed10706b2cc419be16e0ee3f8bb20e16e4b8738d621d030b316e4a84f85e8fe0b122c5986b1645d8f912a3850f07596e3fc838c912a7b84ba168887687c9a6444778699be38426c450b616e3e87f91122c3cc5b92e08a41843a162647d8e544c3ec33c34c5f8833cc599621ec4f85996e0d21ec4f8e116e658db0630a12dc3d8fb10e36d031c61624447c8af3bc28c588f908b4447287b10611a2c4b31c6878798459da2dc7c8fb44c3ec7687d1322350b4541cc799030c628c8985b91334c1e41f032a1e3844a8ff1ea374b307596637837a0e13227c830db1a628c799072fc26c3587b3e4234fb0db19626c3c9c61367390b45c1fc1785989f3946283a9ba39c678599da1da28c4fa0a0d31fc72a2a0de27c8a9fa0ed09f414a338c4b86e8e520a11473859222454679761361ec2c47f1ce3147e8872540da41c9b12e4548b89f43417e438b313e25d0b07f3e51b)))))
(br 128
(br 86
(k 6 13 0x789e23e83a96e16e7690d20a3cc7083e8af11532c4d99216e27c7791e0ea7d845c7b2322dce70bb12e28c4189b11e588578a71fe0ce6491716e31c8c863a2641499)
(br 88
(k 6 15 0x12a50a2a2dc3450d0a639c5e88d8b717a37c6f0b712a7e8fb05d0ea3c42dca117a7283791116e284f50534141341e8f30963ac232688ce414990830fe3ac3d8a33b44143388591e16e3f87385e3bc7d)
(br 100
(k 8 17 0x3ac8d95e40c40cf910744440ce72dc334db1f615e898698631c63ec8d9131067f88d8cb1ce8b84147b22e46d0b18c5d8819b632c8587f232236259050af1cc4185b88726d1d10309b3ac7e9e63dc39c8a90d19a41423c448830f721c3697a3bc2f51d0a71a25788b92a9088e921236454439051e612a5b8839fa508318318ba41c3788388f0fc34c798798c641c4906311626c359be20c8183686b0de4c88a88718a20cfd0f312a3b48289b1ec1ec3189b2dd1f)
(k 9 22 0x19c5188f03f0c63a85736c7e90d1fe1fe8c83aa162221ae0af194fb1c65391721e34c908f2116758579ea6d8ed0628d336c830af116788971ec0f6174108a323a6d8ff2161d4608de23a37c7b11e7092105f9b65e86908911536c3d841a3e888708fb22e7e86d92146c1b4448e128c25c518cb0831b4ed0a32362f5050a30a21b4ff11123a484c121c37c45d1f0bd1bc3a9f204b0de5e8ff20a4442e8751da0f60f63dc778d720a8f86c8a321c45d2136cf305d10f2f440c510c609240c758d21bc0e82f4a32224743788790e37c839b62162f4e10891b67186f86f2847c8438438f63847539c22a3d86691d1ea6d88da0a14e7f8888d722e1ecf910d3b432c36d1120e3b41ec489be2488888f3cc36c908ba11e1da5f89730441c888af1e67387688f0bd29c4b8af3f421c829131ee7091a0450568587d1160aa4446094e4141551708991e3048d11b23231c8a8fe12e7086f87521e7380ad0b1c2798709fa4f83784fa2204d444e71213cc444f908d0818ea22c7c9a639429cf10491163e52111f20e40ce711314e7d9b610610673888a320ba7890547443c8c8670a34548b91b09f4747c88b1e67f85d8a716631c518871e622ced08b2422cc41a1a4c84587388932c1448a8c136c3d87994623e598518c726c2243c8b30fe7584d9c61d60f27988e94239c3cd0515e8387383c9d628c598cb43c23e29c870fe2644584d9112241fc7d40c32c3589b0c64641acd316628c8191507d38c0ac7f46cb7))))
(br 134
(br 88
(k 7 24 0xad20cf523a23c5f88d0f531c39ced11521c898c90fd3fc2b46c8ee15a364769ee09b39c971071923b47ca0a20a3f4568a3192128324d32326b8438439da25c3788a1ea1f27387710e1151104c9ba206335111f21ea6887a9053c409cd90531bc414c90f34542b4e10f51746b8ea1c218c2b47f17642c3cc319f626c95067121264478ad19228c2ccfd1da7281fca30a3484649111f22bcb7)
(br 86
(k 6 14 0x33c991ce22a438879920b2348930cd27c344879da19e2ec8591518e4847d8f11d43fcb70df26c1d4e10bb2163ecf90f11f239c4c92120627cf3)
(br 142
(k 8 17 0x88a060f2388c110f3cc699050d31841fc8786d3c41f26183b1b22cc3ccbb20a4883a9c21e632c4ca4221e12e6586599a1d4768f914e2dd1305b9221de2c8d30de08a31ca709328c28ced46c2546987c88b9ea3c4768b72fc6287792e3cc484598a32323786390610e4691623e314305051ea1d49084691612225ca70f519a1168b92a1161d4ed42c3d437c414a339c1fcf11213fc24ce50f11ce5b8f326c364708f51de39c788348c94843bc314d344423c658c11ea445190933e43d4669661227688c8a329ca1)
(br 144
(k 7 15 0x438ce4988b08a348e62286587212cc308715c688228692dc21c708c607208a3847390b3246f0c927c27c1bcfb1741dc22c871061e421c6f08318642c390fb072388a12f420c8388590523c22d111f61f62e8619460ff41c399132dc750870e730c5791305d3ac7788986f3849907111e3bc2e86f1f611e348ff05d464444991fa1c243c4f8d930439c649152dc8d)
(br 138
(k 7 22 0x438d121c4c8cd0ce1c47b8611193044f98e1923cc370648f331c4f8799225f82087110e6b83388707a184e50f70f32fc668e11241e27988711e1c45b8b6192464789131c23e46d0ed1fc034248671be3c827d0711e1167988706f2dd0f0f31c21a47b8c92323e42fd0f0ef1e4fd0d71e2324304789be394284ed0b3384950b705117a6190b0ed24c4f8648c11da4c8648ed1a4a3)
(k 9 26 0x889fa2fc73a0616e668739921fe39cd90d919a3f50f1051662ec879ba20634c879053cc39cf50a10d743c649113b440c22d0f3bc1367f90f3dc3fcf9087846922444444518b25b85b8de222234609e61b23a85f8a312a4445d9862644f8c904529c7ca0e08b41c5e8f91761168884a9da37c778f714e264879e212a4147b8cd0ea444438991e23247c9f616e3dc24ced1b21da5384d87711a2ec538f54444f8759f28983789f1862348889942c44c7a9a212a414e10eb0eb2dc4583c9660a720a759ae22651841c8d08b2f47c8e120a3247b9a611a264438931927d87889b1f222d0b0e722279828cb72841165b89b1c24aa2e09537c598738ed13e2f43d5031a651824d0742c21c498cf13e6087d89b1be2cc788eb23c0d2518751c417a518b31d67e84884988626c2e88732c29c42cdd1e23e4738e11d63d49946413641cb723272834c8c97610e16c3f9860e2244708d302f4645b8e61e23cc50833a223f44c90622212c5b8bb18c21c3cc4a88737c114f11d60953e50f22c08c30c8322630442c991a62dc930511321a439c8328c1e6418d10a722c8c88ca0a818478668f1444518e70f31c41b4e51031ca5b81f9d64d8378519162dc508d12cc18c2e90b132384184458ea1e222885a32244698479a20ea1c430c631c24d87387897a4f9968f87984a83489e18c3a8648ba7c85ba0a36421c8291a1368b89910538446416d1f3b447c4389544419e5f9050f92dc6285d10e6984989911f324324b713e364cd11911620c20c4d8731fa1924b90309b10627c4399a8f86789512e498419b222226c758cd1c24497a1862dc1f84b0c61bc49846a2e3cc4f8e70bb0ea414f91ea488648ed1ce24c47c9920a27c5e9461921a24f8871de10e468459322061c44c91724c47c498ba08a6686989117a26ca342c30c858f9067986264450a12dc7389f29d1b))))))
(br 118
(br 121
(k 7 16 0x6c8b322e6e8d10fd10e23cf10a1474374438a10b73c46f0a31e4384970619e2418788b722a184508b11823d4778d12fc2848a8f11ea7d840cf123e3845d8ef1426487a8589b22dc78a0a1664685b8990ca4144387b1f60f225c5f9a21664684a9e210e3684390722e2cc5b8cf37423c4b8b72f511)
(br 108
(k 8 23 0x6d8a31de46428cfb16622e2846ea0616245cff0fd2063c51f11942c11d130b10f64645b8c344421c3d8c30fb0e48c8750d22c41b1822847a8f115a5b8872264445891919e30c3111f0f60f61143a99e42c464930cf1a43d4b10932dc1a49732c24c5ba1e1862268c89316e3c44650b0eb2c4465110a116e44c3b9fa25c5d051a321b68f8b110316628c759131225b858a167b822c78a261061fc43a3e19e7783a8e541c28c65a32206284931192c51d0870ea24c3d8b111f1622dcf7414444518791ca146828f70f714622c59a3208e3dc2f88b1467e83d9112dcbd0f10fb1943ec3a9421bc3ec788a10f4194509ca25c464ad0a720624c57a1e2323c9c218644c2f51908f2dc89036a3a4148b91b2323441b440cd147c24c4ba161262c87709331c8d)
(br 70
(k 7 15 0x23a7c881a1e42c6e8d10ae21e7088a9f641410e338e70933bc6d8e1216888508b11c20f4c906d09131c4543d1a242c59a3223e29c598830c32442ccc10a12325d88c96e388588d1083092888a11825f88391d0772dc15caf232344f1)
(br 140
(k 8 24 0xad0f44886584619c7389910e45c5b83f49133c23c41a221860f4f10c307f15c5b8b106c28c578a710e2644785742c30c658690f106c32d1122c10e2d8651fe1bc858573843c43785b0f522c39c41457194224831ec0b639c51196334328329ea32442ceb0cd1bc7188324c3ec384758b63747a859a0a1fe194e710519a2c4831c439c1742b96223e3783f8d216e3a87090e0da31c6710b0e2498f21e247c28cd116235c7590522229c7a84c893162388589112dcbf01c99a3c47e8eb0733941cc6d1162cc3f505105384a111b14e45c21c368451ea3383d0ae24c4582b9623dc22cb744c0d67386915e0e24984991612621c5b86932c1c22f96215e22ca10992cd1d)
(k 9 21 0x2441fa308879a21ba8da362b4688f720e4886d8e720a2446ea3e33811a3a1ba3448786115c144328519ba1268e88312e45828d1523a0d13bc72a1e18c5b8689221a24b9050f41267d84891d16e718ef03d47c839921a2126858cb1b63ec41c289923ac8f97e0df2367788f16e304858fd07a36c458bf2842846883da3e898126688c91428a851a0a1a28e8b72c41ea7d90f12e1ba2fc3c9a21a2738638dd23e41c3fcb11d613248a0a0ca41c68905304508e20c612a39cef03d42c454fd0651c42b4971061963dca10fd0a11ea25cef2160f225c508e22250f0e72dc1945088322c194438cf17a2c48f8b70932844497e17e304618cd18e3f45b89541430c238b710b1d44c8311121a4589ba88806c650b10c26480d94222e47c3584888b1828e88e44c23a3946497e8a8739ee1ee1b65086507b3250f0471ee43cdd07f12643c3e8830f622c3dc6e8e21882dd1318636c75845a3642c488d11cc344488489421c4608418ca2e8399153ec16e4887b2243ec24ce712e43c6e8af0fd285113e423a20e5391f1260ee578893f46e88e87d94e47c1544a95e8588e8c62b447c5391d1c42543dc44a2a82832c37d133f48790720a1c424d1f1ba2251111523a2bc538c31f644c8f9051fc40c3185b1221b44a84991632c1ec499ca12a1dc6e8db38c1741286d92a7c96e7882b5111171242f8a10d71ee8787aa2a1261ed0711538c15d0b0ef1ea41d1d0a346c22a53a260de1947a89503d21d1f0990d21f4328788c92163a88e90e20e4a9160933d41e45186a2b43e8dd1c41fa5188b2c4e1)))))
(br 112
(br 86
(k 6 16 0x6c85b0d234c4151d0d320a7a882a22222414c90d71dc444dd0f510f4744d9e219e3446b9f21e66583a91b21e14e7c9ce13e38c7c95e0ca16c6e8970de3e457a421f23bc368539ca25519)
(br 144
(k 8 17 0x3049f12621c2cc8b32c3e8951f235c2f447c7110e3242e83b89f10e889e60de1dc8e8d713e0ee27c4b8e222232c4a8c71ae4146746c1f61c4f116645445847c4732cfd0c51ca0de344c71ae2544b91e11627c2cc8f0930de254970ba09f25c4f08b13e7e8608e613627cf141c216378db1263241a25d88aa1e27c3a8f544422a4589f3cc17c7888d45c395052640f28386f21e34c26ce70e33748a8b3073304a30710a341c13e838ff19c1e44b91e12e19c4fa3611542c9905198226517464226478c10e247c1a43789741c21c8a8e3264a7)
(k 9 23 0x21c5187fa2a3cc21651a1e09f3fd1b22e0ff28c8c8090544648a8f323645c270722362583f4a324c0933f48c90f1ac8aa3e10e0de518fd1e225c508391a624d1d0350f323a42ca31fa6485191f0ff1d48b90f1e421638ca31744548f9191460ce174478a3474454f51fa4a83e48e8ea0967e8930931548c8650b311630d150931743f4952c44748a87394623e43842c873bc28cc510f3f43f4fb0bb09f28cdd08714625c7d8a11e234c2e879067254f54442363251902649343c698f11e68e88f8a34541de6489b1d64643c94e1423d47c91f1740df4647ea363444c91714e7f823869a3e1d6464a711b16d1104a9fa3e48c91b3ed1308b9ea29c14e3a8789ea17a8d86e98a17a87a22254728d71f221e0f4328f91ca11e2bc598a734c43cf109521e518878a31e447c518993251503cc8b34c328790f12340ce24d1f43c34ca10d311e648698c928d1d36c1468a8588dd1d641d190b33f4788f90530ce23c7e8c11462263ccdf0a30c24d8b14741ce8e8f11be3ec8c8f34444644f91112e24c25c498a222224c21c499b6338479d68f84f88f1464c821c4d89347c3cca31f62cd173dc304338a70932642e8278f60ee3dc21d1f23c2649f0e512631c399fa0db47c45c9f0991dc2e8ff46c2644f8f722a1dc22a2203a12642ce3092284878ef0c73dc42cdb0a74544542f89f394a304f94619e4787d25505)))
(br 124
(br 80
(k 7 13 0x20e8e8e522a41439c718d33f447c908638933f4dd0c13d4414278fd0d6254588f622a6f8ce29c47847a3e1866088e99e3142550706712e31d1b09545441c6f9051ca85a320ce25c2391d0fa29c8a8f744445420c4da42474f3)
(k 9 22 0x75a06788eb44c44c609e63446f8899fe3bc40c838fd1de1ea568f34444448994e2ec26c2b5113dc7d8888a71de3150f09518a3cc7290f42c26444cb70de21e618d111612e6f83f47716e888fb2c443c568e51e61ee1dc5b96213e1f6878f71626ba2a3889b1223048886989e43c7e8bb2162fc6689520a45441c3acd72bc7da2e0bf27c5690f14e2ec1a8678e320a3942e90f35c16c4d8bb1ae7b83ea2a1ae1acb103a9262c45791523c24c454af14e858478b71ce4a8324ad1624148a8c112a7d88598a8c85d8719ca2f47986b0b74148c9110e32b48a90f0b72541dc8a87296e43c838972c425c838f542d1b10b11522c478dd1ca2223f86e92613645d0508f1267e833d171ee39c39c678eb26d190cf17e2263d4d10de0de6d88a9164f83d51920e4448a98620a27c878e522a22a7e875883464c70e513e1ec8a8f31be264d70710db23c7e95e06e9ca414f519240c2fd131ae1fa7996e1ca43c2f91529d1f068a363c4304788c721e0da689b616e48848a321262f48b0719be0db1c5030db11618d0711e0d64c8b70479168988286b3cd1f11f0b70d26d8459861b622c698b71ac36c9323688822cfd18e3cc8d95a11e41c47c990973cc248df08c932638468d32448d84995a5d83789713e24c25cc310622c6883b8fa1265b9628e87e0c447c4d09f186888db1111a68a88f8b61065688f83d39445439c3d1e219439c9f1a427c588b71dc47d05061a3e27c3d8b116e12e4c9ea1fa17447cb70fd1ec828ad32422c4f8b735c42c458fd0c30da4d86496e35c264d303920cbd0fd15a1845b88f0fa3bcaf07519a4148a84c87b16e7a91a1a61164c87a94e1f45788f1ae8e8718ff1d63343346b85b17a39872a2620e6984c9ea23e35c3d4bb20c3dc7d0ad16e57a320aa3d40483989a0e61e8710ee47415439a1e4441744686f26c3e98a06747c3d4b713e2c429c7a8671d41a48d37521))
(br 130
(k 9 23 0x6d8a30f62fc718608a30f63a8770d61ec7196e394450a31c414438c4526c46c0dc5b91f45c3a87b10e2ecd305b87513e21c450fe3d42dc4398a2428c8520ad1824d8c914612621c4a87398a3dc718ff2dc1045b87512e2a88b84896e3884f8e54646110313e2cc3949b2c40dc478b72340dc308c911e0c2518711623cc56a160c91ac3c41267884f22a8b88a22e3088b8e61b21c4879063cc45c729460f6718b33f445c3b8b311727c6d8228771667588c8c20d6284309c60e32dc818db3c445c8c9ca298ef1071e61468a91b1c61b68583bca31e2298b323e10625c308a31c447c2e8c91462cc7b11f1ca1a4508729b227c8f0610e625c8a84f2063c423e4991510625cbd0932cc20cff13e7e88f8b30e63245f89f2dc0c42287ea4240c4f8591de1ba3ac8e8ff1ee454899b61de7888589f3d4c111f1de2cc448449a627c5b82e8913dc1ac818690f61c4c54441644f88f2b4c31110912268b8e30c2284388798dd2c4254f1071162598e50d90f731c898c91e23944f98618624c5b8b148436c499de3e847cdb17642c2f4f113e1842c91d0bd464598e511117a2cc7886d8b31de2c8e52324747192213e3c48591d0d32cc8c9621ee42c8f8888b2608454bd0870e4454db1172ec2c82c9de18a59a424c84c861a321ca36c648f60e63a88391a1b6438e716e18e2f45991533c6c8788d91224447184d07533c9f0e51153f4788cf1b63bc73a3e5387282b8e51ba21c3d863a2224d15049a4228c539b62363346d8751c6678d908709e1ec1ec439ca40c1ec7e9111e65e83d9de24d1f04c9ca3bc6c8fd1461426489305336c36cc142c3cc1d4e51762c46796614623c588751824a8718e52b4fb)
(br 126
(k 9 25 0x3dc4a8778bf1fe4384593e19e3d8e710b2224748186b853a0639cc303287d30c8ea320d723a464c304898681a3e1a24642251125c1bc4f8932b448462879a3e29cef11f22a194a1046d2145c1f8631423bd0732445c438419fe1bc2589347c818d711b3bc12d1347422c758fb1fe45c7887fa422284984219e45c510930d621c458fb15c484b71211163ec788c61e2186379e622e484898909e628c7b07b12e2541ec8322e29c17c87039a427d9ce04b0f63251f1ee38c838510ae12a89a162323ec10628c6990337c8712623218c3d9de0a21ec319ea07b22c3c86d12628513444bd0c313e18cc103c44198642c21c2705512cbd10b2226785711910e738f30c61e639c6f13e2dc20617c6b11f21640cc30aa25cc90931a244c678630319868b8719be32424c8c86b192378b74741464388312e538ba1e24643d89319e364388c104593e8884787b1166186188b14e3744991d13e2dd2108b1e2142328c31f61ba5392107945472822c88a2639c7998a1423acf732469068a1e34c6f8358be35c06b19e8c9be1a25f90721e0d147cdd1e24588d8474c322c799de0d617ce70d709344c44d111ea7d8249210be7281ad211463747b8f138c17c358e31167593217e21c1be374878ca88860903232154d10911be21c8785f91940cf50f51a22e840cf51e4284888d108a194f70711a217e888f725c3d42e8931ce3cc5b8e6087445150d10fb444798e71d63bc7b8a132422c8884916e43c6e8a11a638c2f4508cf3642fcf344c13c465151de1cd2109089113e7a8d706b114798250ba0a632890a2a7891a12e2548e8648a30de8a8858ba23a5b87aa320de07c5088d21e7f87891939c22a468794444545b8ff222484b308724225c4a8d9394b1)
(br 120
(k 9 23 0x16281a2247c698db1fc8d83f91945c798889031e60fe7f83f9033d51d04717e2dc649111a620c79a260fe3d4729f623a0988ea160fe36c738ff17a2c48d8f30da42c5b05b29c4448c84a12a3dc1fd131193ec858ff2221b88888899a1ea2dcad09f46c444bd08892a58827d111e62551f0b11032dd1911911f324c505b91b22e1825d8d613e2c8d729ceb045871086368ad0260dc108c116e3244c86d8b623488a2a22a2c44546297a0fa37c9f09940c1dc8a89f3742dc4f99a2222c4ad0b12227a82dc9f111255190e715a6887a91906b1b4228d113e1be4a8ad4742dce50359d65383a8e316e464858f711d27cc30a70e7196579de4886283a8cd4448c8dd2362c47a8b711129c2dc3a95a0da0da888819e60cb2dc8f99e1a28d82f8a219e7a82b46d14e7f85b8d71fe44856a2e1ea3fc189170b22f43f8893dc4647aa1616e89a3a6c8538e71ae44c668f704c94e304648f32068f8539ba17a778450b21628a88c9a222a6d8838cb1e646c9f0f523e32c8d86893227d1d08b22a3d4ad0cb06a3043d92a09f47439ca71622b4e508d08d22c288739920f67285d132254b743c03d3944f99207a4c80f46b992364db08991e19c8887b1071c442c9914e5e85b8890bd1ec2e853a221c43e8991a420e5389903d42cef08a88f0f43489f2163fc19c1ea1e4687990b0991a47f9111ae27cb108d0710f65e85e9321ca8b84f96e2c5190671112dc9509911e1c48a8cf12a8e83a8b11324643891d2b521)
(br 122
(k 9 24 0xa7444174778e30c12228e8f33141742302d14e35888a0e22622214487051226358e320e238888870bd1ecfb0c1242144145110d6374590bd20e1748e96620e28c8a91d0a23cc8885d11d18c3782e96e5082e820c7b0d141c3dca305d3cc28887a221e68585393e5e84fa3a0df20e4645197a3787790b23211128cbd21c2222e80c47b0e51748e8388de21c4f97a0ba608a330c17434c31a221c87391717e1bc4f8dd15e30c8e96e8f82dca108e91625c27c518fe25444a221e6144bd11918421c8887f1740a21e450a220ce8c9031ec4444484497a388698bd14e1163884596e22e1c51d232908ad0510e24843d9b222224c3cc8b304691ce34d0723644c8190b0cb34424c71042c8b34c898a714288828d1122640c858490e26e8888a71e40df444799ce8e824ca316e37834c53a2240c46cd12fc2f429c49a224750f0351961749084d946136389f622256822d110a32dc28c9f0f61ce498c330433c474b71b66c85188e97a24c37ccf15a2dc28c4a87f3dc28c5b8c11cd191d41ec688464cb0f68888887b484344908ce17a1a2888e221e3ccb711116e4851d11d1be3cc859b24684891118214446897069a2241c1cd1711a9085e89f1ca8787b8650ea2344b90f34445cfb1111d642c8d8b3374374ad10b0da44459a324c822d110eb3cc6f87f8f322232c838ce1ce444508920e71643fc6b20647425ca12dc25c4991d10647c46499222388264658ce2dd0f0993ec3648c8fb2b4b1)
(k 9 19 0xaf1be28cef20e1fe41c4750339c334d30af1a65e8fb15a3dc4747f8f74541b4668248fe2b45188ea1e1d4db11d19a146328953cc0ea668a73ac21c226438d21ec618628ba20e4f8b107b1de2c48e8871fe27c25c7d9e61a63bc3c90b3dcbd0e71f642c1a86290f22e3289719a1548d05d0b71a43dc348b71fe3bd1d08f16e28c6f82293e0aa38c91071122154ef2f430c41cbd1fe46c908cf09f33430d13126468b108789f2f4954644745b8b11e65687f839d191193dc28cef474568eb1e64847188e99a3ec753640ca818899a62dc738ea2cc539fe484eb23e42c6c90302a37c5da0e09f3644511f2422425b9e61ce27c29c2dcdf1d4679031e62a8738f321646c8f899242628328238a33145885504714e3a8891667782428393e1d642c588cf3fc3ad1f0ff13c368738859d66387f9161ce5984584c93e3450308d0cf1d4ef4643243a84996e7b8438238a71d4598653ec1c628cc90fb2641b4638a32066f8568499327b87f8cf1922dc8d0b32065883c8df10e28c588b715a2fd111210754443ec388b72c44c88d3cc23411c4491f11a888b13bd1537449a2a3448e8cb22e20e3489717e23a344e70d10ea8784c8d13ec1a4589420911425b87b10e36c4f8689626c8688e721e44c7d8911622646c8ba144d317e39c838311d61046c8910c21425889721e3ecbd0a12063fc778991e62445888f91522e3cc7f96e1a28599210b2644744c9ce24407a4c99221c1c4b710b284568244990f62dc6c8a145c324508d21ce2164891310f0e650838a2e5ea320389e642c1a5171d65e83387b0e228c779ce13619c174cb10b1ec4783788f8723ec0e9e6648718489e620e6496e0fb0f42dd1919219c990c91461c45b9fe0d22644a8b70ce1c4b105ea361d45b89929c24cad0539460de478991e61c51d484e5)))))))))))))
(br 72
(br 134
(br 86
(k 7 17 0x1543f88117c619a60be7b88d05891225c4904b91a1fced07f43c3c48f8f71da15e4b96e1961245ba2a22a1b42f8b712e3046f8d326c1244491521e1b46c8cd2222c5190698a31865884189316e5e8c10c1444fd0bd1322048885f3bc182454491de18220a558be0e68791d4041c4668468ab17c4188a8ee21c5b8358611b50b0f310624cf9)
(br 114
(k 7 19 0xfa2dc438350aa1144985b89505527c454af11226cd509f126268498598fa14424c4509a8e84f8b71b43dc5b83e92627c808893342dcc51ea13e26c288498954544b84b95621e47cb305f224c90af156174dd079142484478951922ac3ac4793607e5b8af1d427c5b8ab0d52bc7690220647c498752263bc1d47588342c6285ba1e13e838ff1ba45c990b70ce23c4c8450671b423c4d083174b1)
(br 98
(k 9 21 0x9b3ac23ca71fa11e7b88f96e27c28caf09311a27c31cb709f3dcc108e9e632c4c87107923cff11b23247c288dd23a6f84d8538b1142264eb15e738538af146374ef06d09311a2044c9d62c4f50a11190da5389509926c136368611ba478538a33d427c478730fe8d8208e24750f11f0b72344f87da3a3742646e88f26c2bcf517c39c30c739ba2045b8b10574747684ca223049711f12627c5b88d0698ee1924087f11a3343ca2e23e8184f8a316e87857a161c4b307317a41429cf31a616e1d44f94620618c7988112a588188771ce4ca0e0f123c2cc3505786a8884989f1243ec7789f1be1d4a309f12e41c710eb2dc23c334b71aa37c389ce0c62f4599fa16e36c739329084c88d10714e3046c9aa1aa778759ee3d47885e84120e6b82c47921e6d82c4d73242c4cd09b1262044c8b13751509b1a62ec6b8a313e2bc6f9110950aa5984d8a313e8384d8a313e6d85785737413e249fe1462bcef09330489)
(br 74
(k 7 15 0x42c4d946464df0f9216478670df1741748587210e27cc10a31823188c8ab3cc26c7d9aa11226c338b3232166478c11d637c7f0891071fc588f72165b87a8b73a41242e84f8811861bca309f19c59827ca341c2ccf311515e558e93bc27c788a30f22ac3d4a10ab464fd)
(br 106
(k 8 18 0x11343c6b85f8fa608e90c114e2dc43cef454474539fe0db1ae3fcf71da8f8e703b8aa10e2891d0c126d170790c126cdf0af1ee688454a116e1fa558990932bc669f215629c2848d0a72fc0ac7d8c215e2089b0ab1422bc750af1dc26cb13747a8578b714e32c4d8658c62ac5d86e8c10fa2f45792637c0d4668d915e3e4830af14e3dc6c8559626984987335c4844c8a11621a6539e68388590f093106204779031a6242798579328382092119a1142e90f0fa44c2f0a7156092579a213e2bc3a8991dc29c8f9211a614e778b726c47c9088b95e7a84d8fd2c4eb01ac792bc1d43591528c3082287d1fe53836c810d63ac798d72c47c8da1262dc3249f23e3e45586b8ab2c42ac588793ac89)
(br 58
(k 8 17 0x7107d19c2c44f86e9422ac8f126404bd1022c426d1d22e5184f8a71566f82048e94629c4f88c96241c7c99a2125b9b63347f86e9ce3ac789092261ce558858f7066649012643743d50b12629c7b86f9f24046c87a8b11ee29c6c99a8884c83b99a3644790116e8286e87aa06474588f920a7484c87f8b73ac7c8dd0dd19234c588ce45440ce91b21e24848a8d91c48d05b8ab13629cf10a716e7583585b89b47c5394620a3d45097614e22a518f931c454559b2768468a715e2dc7685b9561c4d7)
(k 9 19 0x672f42b86891f1323a42644089313e3e841c6897a404668e71741f4339da0e213e2047d1da11247c5b8ba1828786ea0e1285b91f21e1f47481dc2b99a0e21dcbd0141e4ed0f50507d1b407a1f4a31822165b8768e28a8fd10f0bd16e8f88a882a3e2dc7399a0da0f44d9fe0de8381fc4d0da8b88a8b71ce30c3c4bd23a37442d0508297a4485e91d46412cd11f43dc42d070bd2c45f8279121a28f9191fe1b46e8ba1a83588b89f1de768e91173f40a345c858fa2acd703c8fa2f4df07d16e1bc828bd23e7383e87ea2a414f708a97a3f4ff0bd1023f47c8c90da4144c8bb1e68387389f1f247c8281ac6ca0a5e8829122e85e88109b2acdd154334878d712e2f447cb707897a4390506d16e29cfd04ba3e154829ce0c22f458893112414f706f1be19c878389da22c3988119a8385b85897a1544c8c31fa3044090506d4651709f21e17a738f906d15c284870711d223d0506d0774151713439c8e91121647c768890aa21e828668a141c5d3b428876a321541e8558974542f5011a2162748fd0b12221628a8f2156334f11153e41b2769420ed29c8588932428c3dc5b12610d051f4450ed1622ec1e8bf47c2c4cd04a1621a90f39c1d65e98e0da7b836a0e1ee1323685e8ed39c1bd071141667688921e1023691d1b20fe588ba1d223c6f8c11328b8768aa7a84543f9191da3acc70ab14e3c4dd12e1925787385d2ec8081c5110713cc4147a9326d86d8f718e454c109323e2dc578492060ee608538b323e389ae1263d42eca70d64143a45b9620ba809a60ee2f42a84d1ea3dc758a717668839ca70d61fc5d8bd1ea6f88d85506a0e2158f51071827e8df3648d)))))))
(br 120
(br 74
(k 7 14 0xfa3e9a63bc474450c21a67c8fd17a42c27c558af22228c5b85895a848588871467d87e8f917a3946d843a3a33c3acc5083146878f537c1d6638f916e0f32dce50a340c154d91191fc6d81183b89a40d0b3b41742ac5797a3e43e49f16e156648750ab4147a9a211d20e3e4a107797a36ca30af45517)
(br 110
(k 8 22 0xa70e23dcff19e36c8b90b0bd07a1b4df20e3a44c8ea0ce1ec748579320352f49091d11a568fd4540d43a9031de27cb10b10be2843a4479211d4858aa0991d4479073e41dc27caf1f224c2e8510c60ce4c8ca1071092b4bd16213629d1b0af3bc4f88e8f92ac24c718f91322c4819867283e89911723210e0d91b0fa264538ea1b21a8588588fe3b4908ad13227d150a709f11c4485d155110518ea1ec3183911133c34c3a90e2224c8fd0ba0b25888d3d40ea2391510b18c394d30d71c42a88d1fa1be484a73cc47c258469da11a3d83da220672343d88f0e41b48709f14428c930670f328c1a8e9216124388ea3f422a888931e63b44f8fd2c4c5)
(br 138
(k 8 25 0x20e278630ee36c4f8f91de3a85ea0a1da8b8e91ae484628768778ea19c450c50ea1f20ce1e4bd3ac5d84f8752bc3b43a9ee2a83b48c9130f25ea1e18a3283f8790ce7e8848ed0bd3dc3c90f2423f46d0bd0ef3649087c9ae31c2f4ed1b63e82a8c317a2ac3f9190a109a6b88d8af3649091a0fa1563a84d0cb154828fd0c71b4329a20ea26c5789911a7a85b8ef08fa2e6d8c31ae15e688d91121b4908cb2b41942ac4d0ff23e3bc5504d18e3bc750831362ac6d04f1f411e1c4751ea314328ce2361ea3395a2bce5)
(br 124
(k 7 19 0x132229ca41c1e8728ca3fc1950f09a107394328ba3bc45d050bd47c4844f8992226687984c86d23e7285d1544145b8892163bcad0bd0da19c668d33f44142a8651a63345891a13e3e88c8e519a1fc3b50b07f19a4f8b11363bc4c87d0bd23475)
(k 9 24 0xcd15a1da1ee669121da1d42e8891de2645887d1b45e82f4f70ed1ec1d48916238c8f9ca2341b6668e515a31c8b87b1de1ca2b4890e52f4828a215a1122f5051da1f4469da47c6b8b71be3bc908bd1a63dc7d90b21245c750cd15a368769ca2f84f8ad17a3b4778890fa234329fa0da44c26c89314224648bd23e234588990a27a836a221de1de2885597a24c4f818ced2343a8769321e65882c86a1ce1442b8c916e2264f8931568285e8828ba1543247d1ec26c478830de1ec648c716215a799131b43b439c55a0a1627988295a448688510c70d45e8e50ae24c2186d09b224ff076932132738630a7324224b11361ec1446489b2dc2f49345c1ec38c990ea14e4688908927c49857956858468bd06f2c41fd212060ee5b83b86f08e8b89311f2422c42e8f61da2b48910311f1447688927d1141c41c7f87f913216464908db1f6468769ae17a1949084f8aa6f8889132324843a9de0799da2dc8d11e8b8414bd08d1e50f0ed202164498bb1b238c329212163e81dc4f8bd21644ced1b43b438c7690b1768286d0aa5683c8ed0fa19c5e85e8ef13e829fa1da8f88c8b10b11d45b89314e38c36c8095a20a6c83a88d42cf5058a0231c338559c6232484750b134c5383ca3e18e10d0b06388a42c7f91922e0943291f3b4cd0a10630ee2f4af0b729c45c8f96208a075190790c631c2a8af162908478a719228c588da15e20a519de628368658ea2f428c539ea2b4d13ac1544d8ef08a4642dced0ef1f410626c3e9173b4650f51961f41f4670f523c828b71323cc748ea0aa27c8d86520616e1c50508a13e5e9210da16e2bcf50f542c8d0a70fa2f44c9fa23e1e46c91d09f0da879192423bc4143289f22e0951b10f1cc1e4bb01f11919cd304f8ef19c7f09931c232588ab13e7b99a14e222589030bd10b18caf0bd11a5088d9de1ae3a43188f0e24f8fd314cf)))))
(br 114
(br 138
(k 7 17 0x8e20a3ec651263d43bc6f19609f40c498d92423ac790931964648304d8b73dc458671265586e8831565783751b0ff11e418af0672acbd186498ad16e354558c11da2546881f8d70b72ac7789515a659031b28785387515615e408871e62c47a87f97a1368c8f911b0ce5b88da3a5f8578dd17e3ec3c8b11368f8388c11561f27485f90f15e47cd511f2dca10bf09247c5b8990ab3fc1bc5b8bf3a42548f15e0d50e21c89b16e8783a495484c9)
(br 86
(k 7 19 0x3f4828f51d24047c9090fd11c0e8e323e08b3f5211960b147c718589b26984986895e1a624c9742c194578731ea30c7588f1fa4243c8e71f25b87a876a123e4718ff06b132908e224247cef10b21e34c668711963bc718f946c2f4798a708920e7690b0ab4143b4449f233519)
(br 143
(k 7 16 0x90a064d86093e12e4988905f93e7c84da0a1361cc3d86092625c6994211727cdd11d0c32dc6e89718e24c9908e9ba0c6478f92c4102264971428084b86593e375190c10de34c7c8610b725c6e95e23a3b44989916236c25ce720a34c648f92cc1cc4d8d3126264414d71fe19238ca10932bc224478771fe58a0e0f6264509091860bf1ac308d927c354608c726c498648792cceb)
(br 139
(k 7 15 0x12e40c37ca12dc829133a45b8c922639c838c71aa5786ca3611d22c3d87313630c8d93e0d642c99119073116368fd1a6374638818e713c1b5070c31324b8af29c0a71d44f8c342c44c5b9070c634c2dc7513e628990993d444a4210729c4d8994043d41cc3d9b2404448af09b39cb1)
(br 131
(k 7 21 0x878c51da2543f47ca263a47a9623b4718991a218c388c51de44c539e6156808538f3156345191b62321c487a0a14e126578db1d237d0b1fe1362c4538e90a727c1d4588932ac29d050db38c37c194a742d1b0c523639c768b112622424ca71ba3fd090b10752845586494e3fc4f82f51b20a3887391e0931c4af0cb14e2acdf0751e62f4508993d427c578ff14e37d0b47426439c7a93627c538ab0972bc2c44b92625521)
(k 9 21 0xb73ec25c53a162bc37c3bcb31b62ac4f8a71961625b8af4842c4bf0a70f5162738971b20e61e425c85a023ecef0732dc1ce279fa4151b03bcfb46c39c778779e615e4c8b742c7c839c77a363748c873a16284df31c39c37c9714e0ee21c4b8993bc2f87397e2165b8af40c25c12e558b113277830c739da538278973f431c9f11e2bd132265589913e24c818c31622dc3b4d517e1426f8dd0fb3e436427ca115e2dc49a1636c3bc5b8cb21244c8d88d89e1bc478bf39cd70858af1c65b8ef1963a47e8d51be4142cc3bd191ba2843f4ab0fd27c27d0546c4147ca021924644f8ab15e39c2cc8ca162c427cf944c2dc3f4f30f9464bf3dc44c1bce714e2dc8284f88d9be166899ee08b1362dcf723c08e1625b89b3dc5397e1be8c8898b71be29c4fa161ee3a4af10b1f62162cd1b24246434d130e916e26c6112e3e41ce8d9be63a3a11d40c0dcd91ee06484849a3642c8086085f4842bc4f8ab1a22024c88d88e1564149b02fa42318558af3bc4f1031fa42c4c9010f911e908d51844146990118e3e44f99a20240ceb3fc1c6908cb2122167c8ed0ab14e0ea589ce1663b42b8b114e5b88586596e4a83a90b1da3e4538dd4641d4448e71da38c6e8a747427c5b9d20ba12e7e8711e6304748cb1d62685b8b13d42cc4f8b713213e4b8558e612e9088594e19a25c2e89938c5882647d0ea629260e624c2ad13106508598b114e0b65b8eb23a4243b43e91d0be3044f8891ba2183711631c0c9b21624743f41b8972dc2f85990e29c4587313e2250307111b1aa2646387211e4d8474150f))))))
(br 123
(br 111
(k 7 17 0x768f546481a3245c6da1223240c8b99a40425d1320e22e888408bd1b63e51b09716212a4d84695a2ad1d04f13e44c8b8cd0da424818db30412a23458a32404849110da1864083588b0da8e8833643e43e4658dd2c4779070cb2ac4649922227c509fa12e4648886d9062642dc9b20e1f255a3e23e688468d91fa2223e84689733417ced0792acb3)
(br 119
(k 6 10 0xb313610e5088f92e1aa57a3e19c2990f0db46c8393e15e26483a161961b28d86a9b62bc115072ac1241cc59a3644c47c710b32651708b05725cad)
(br 129
(k 7 17 0x42c7d0b610e418468c52323592620c4d8871322248486b1841847504f8b325c7109b10622c4f8aa08b1142f8871b40d00d0ba2648387147c1ac3b90b0e25682796e30c5590b16622ccf23e20a4f83f0ee3fc3545b8750aa1b48a8d11ce5f85591921626c5f8d713e314335050b323e27cb7077154d9021c6d0ca17424c6313c388b704a2b4af0530ea0a63b85b90e1ac3c8cd31d1b09319a2548c91f05327c4c84f96622a414ab10b2b4c1)
(br 89
(k 7 14 0x8d08d25c308888cb16e5e84a114268350ba1943a8e61da1964b9052023e85b8e918226c9510512a5d8828d112a3a47ca2a09523c4682b9320ea5b9ea20a1f48a8651823a425ced07d16e7c9010c919e364f53f41d23f4ed11f45c798679160c24787988f1a6688588bd1ea344308952dccd)
(k 9 23 0x4d97a3ec8f8c31166c85e8f32c44586d0ee204d91ba3ad190499b27a83b8d93b413622c5790b11e39cbd1ba2ed090fd11e4145e8c31326485ea0230420e32c5695e1825b8950b725c4d9a216247c4a909101284234ab1194144c8318932bc184668c126cdb0db0811b62dc828952c44d8971a21b6344af0db30450a2a11e3544d86da361aa68847a16264344f30a12dc24cfd27c22c7f9d216e34c2b5190d3424758ff0d342c18c498a145418c6d8dd2023b441a3616e41c2fc9315e1b68a85f13e2547f8468b72b4e309343c22c558b710f27c509e607d17a3051b1fe35cc30cb1622bc890770774544987511a3544a84d8d3216508dd44c1d26e8cd1da2641c4ad0c61566a8338711322b44391a1aa1349b16e8f9f223a11b3644d89e1841cd0106b06d1cc1246120a365191051822b4f917613e2dc4c89b142364cd0bd23a36c4984d95e15e47c9f16215e648608ad1323cc748634043e4a1454c705e88d0fb2c4d90fd3ac6488c8fd3441266c8f33344248ca0a0928a82dc479133ac509f20b715a67899192344f511d12e344758fd22a3cc7c9aa15e2c44c89b0f323c829b60ee15e898fb11322c3446c906768578b111e26423c7d95a6e8458608ad24c4788995e27ce90cb136232568299428085789b0c1404798fd0ad424e70b11321ea154468710be34cad11d2dd1f45c45c7683ad1736c36c6311721e22e278631c64086192a22e7e817cad1dc2ec8b0758f345c7193e156232568af2242f4236719aa2546d8e719a126568ed08d1fa3b46690608a24cc30750ca4743e8951ce3b422a2615e449f215a27c5589b12a08d45c9736414c4986295e47c608a10c32544c8bb08b2b4c70bd18e17a334f934d11)))))
(br 117
(br 105
(k 8 21 0x47c838ff12a1b4568d518e0941dc82826071094af1b211f04c368ef1b60da59859a0a344354829b231c56856101114298ef1a21bc4c8639f60fe908891b27a87c8af1b63bc47c898ef19c6891916631c070628952bc568579aa1543d46d2320b347c8c9212267e844c1f15e8287f18e308828d923e1467e8b70bd2cd171211621a28f8f50ab18e2fce33742ac0f4af04d1b23f40703b8632bc518ab11e30c6118e2cd0b0ad0953d438cdd0ef3141fcd518e42c731070af45ca700fa3e4140387d87aa3e338b70b70ce8c91724211f162889171fe44c8c82fa023f85994e42ccd)
(br 126
(k 7 16 0xbf12a354329050a313e378889171667d85b8b1166338830849261ec478a339c1448c95621228c5899223e25424c4195a26420e339620a2254ab1542dc8b82b0832b4598739620c517c5b8d520a39c7a94611f17c838ef16e338628f51aa818f21be3446b883052354558fb0ca0fa8294e07935c3388f96623c7788f8ee3fc5b851a2e109325072841dc408ab08e15c1e4d70ef19c1942a93e20e8485087913e8b88892139cdd)
(br 130
(k 8 20 0x3ec2787d1da094878f20fa23c898ad19c6787f0aa3e42165e8771b62cc45c952425783391320642c8b89511a242254af0fe08d1cc5d86104a878ad05f0ee1543787f0f5090859aa4041d4db0813142644d0813d42bc951da43c2acad30413e8b86714e2dc33ce70b738cc305921629c7786093e38c3b9ba22e4641dc4a95e15e2a90f36426c538ad01b08e1745895e27c13e6091e6383c87f0ef19c41c3b95e3fc32428caf45c29d0f0a325428d2111e2062bcad45420436c672161f22f43c87603e228338ee2cc40c3c8ef1b629c1e4b343c15a2846731ccd)
(k 9 22 0x404315150d91f4315090ba1462dc175012f44c8409820c5204588993a43cc8ba2639c7f97a1942e91909a1b43e9920950cb455092026888091917a0ce8a8992421d2608e73341d40aa1e4d91d28a84646716e3048a92112a66a2206499a338b70e92bc609f20c345c2648791723e3a4ff0ff2c44542c4518e93fcc911714e484f305e87d19c448c310231c2e87708945c1a88a8a71551107539c26c538ab1323050b37431c374792421422a86795e304738bd08a8f242c579b22066883c8af40419a3390b0ca304f90d1111454484dd0d929c5b8e74248d04995e3e45087c8ce156608649211e40ac3c8ab2346c8889f60fb29ce705d1561b45e87d11a29c7da121420863c8670791b50f0a72220ee718f32166e88b8f92164842dcc90a71ba578ab1420f2484ff21e8a87f8670670fe8890304745c6b8508ff1dc4450b08d0fa254f910939d1f3541fe1bccd1f211a738c516e29c5b07308c1d46a87e13447c7719660837a2a22e6e8c90b728447c50a3222647c859171542dcd90d90ce0c626c6294632c42c990952dc28d19083a16888518954042dcf9117146254ff0a33ecaf0af14e1564d84a88896e4f86b0ab20c27c379151b626c41a323c85789f1662ac2ac9b09b39c3cc9507713e26c4a91542c2ac599320f253a127682dc5988f8ce73884a2e23e254af05515e53833a1e0de47c4782e95e14e6f90f41c047204c50af42c388d91923c85e91719e1e4ef0a70ca1bc5b8df1de43c1e4648da8c84c8bd16e16e878952fc22e4d847a3238c8f83d9de42cdd06d9462dc599420d62cc398af0f63648d3d41fc5782a8ce35c11d0b0af1821547708a3d40ce8a9361aa26c24d1945c18c4c89b126092468fb1940aa4d9ce22a4a8104bd0c62548c8449f245c6388f2dc3544d87f3bcad))))
(br 111
(br 122
(k 7 18 0x4b89b15a136368db0b1484f320633c7f8fb22e4848f9420b71b4a71460562c42b86d44c2027c8a716228d1d0b71ce12e468bd0ce45cb309b14e28451a0e1362c4474a717a222484a110728cdd09b16221c5188f166448908b30a746469865a1e2424d8a30750f6234a13140ce6d8630332043788723a3cc8b8ff23630499)
(br 86
(k 7 14 0x6c9328e8d50dd1fa7386a8953e41c626889162908228953a44847c8b61ba3b8738d523a224608f94041bc7c8811092dc6d8dd47c3e48f85389b39ced06785512e45c7c90b3f4768d511a1026e97a23e25451a3212a3b4cb)
(br 106
(k 7 16 0x2028d8809ce3fc344fb20e3cc45c8e9ba236234bd1113e40f2888f922e5088d8fb20e404d902aa224746986c87a1b434c971f21426085089f1f266a060c108919d1122e0ce7388897a3e4444a12063643c81e8d917a2847c91687825ca313e23a444ab14e156328538ab3742aca111a7e84c8b11461462acc91b22f433c790ca3744686d9031f24d8a74241148e87717a1167e8f31fe4047c88d14237521)
(br 98
(k 8 16 0x3fd1911a334364a11a63ec2cc508b713e0b3464b110b19e2cc993f4236889ce1ac4099e3bc8d8848a20fe3d86d0cf25c7399207b11433cfb1fe2cc608c7484204468599322c4254790e720641c8d87ea3a44440c97324e90cf1093243d8830b339c47c738cb1066088d8778ce4249711922641c88942768464b10c620e2c4751211463d8870cb2644848d08d1da50a021820f28187d8ed22c4749f22e3a429d1b040a22465210a313e7785189f424484589fa6e812c739fa37447c648b11b42dc8897a2cc3b4cd07536489)
(k 9 23 0x42c3e85506d1947f90710b1d439c4b87d142809da4846e8951a21f43a8e705f0ea2a8a13b41029089923e6e83a9821da1922a8dd054374d10754043b4229b21ba1a81f51b226344908ca0d93b4950228951f43a9d28485e9091ba4847f8f30b60ea194770ed2840f2798ff17a818c11a20553b46e9071b61da3687992a6c850a023ed1909506392a41ced1f63fc6e83507f0673b44a86d16629c6d8ea12a1146c8dd174254652420891d48b83517a6482ac439ba254c11131ba14e7f87f92a3e83a9210751f44a9d20fa255014440aa1923a9da484484dd0dd0d41b4358db10e2fc908ca254f90e70554246090706a4841e62a9ba0ed25c838dd43c23e2c4749213747c8ea16e344819091948d0538651f40f92f509254254115091b23684f9ba0ba1f48486a01a3743b43d0da1fc1fc951361d25b8ea08a3e46e90706a1b23291a0ea4446590108a2552147445c1da228950ca224688dd22c8087490101a39c888ed1d40c23446e916908748ed1ba39c3a86507c22cf90329d214e3a91908a254688328953e4d30ce0950ca25d211121d417c7f1da6083cc67202222228951a236436c4188392a28c598653b42cc4191f12a4840f9030627ca1e2020da768810752f4738d106a3741d4538d9242888328753a421c3a9f21422dc9546ccd08594e11308a3390b1a64b85390e2266b84686d2dc3e4599ce0ca7782cc7c86a1665388890f19444cef0b33ec858fa19a7f85ba3e0c919422a2e0fa1ce338418da40c1148b0651e48f9da0f2115070cf1c63b4588ef2f445c22d132063ec12e8b8a121640c7d17a22e2ccef1190ca838588ef1a213446a3e3fc551112323b46788123a2dc45c9f11f3e422d210450be5892a0952ac8382e8ca2c439c6988b20e44c3c8651142f4c9095154324328fa4488b8508aa0ca90919374fd)))))
(br 108
(br 135
(k 8 21 0xd1021b66589508e3bc4486690727c5b0f32cc164688bd08a2045989f0ac4145b8a710e1883589310e1e88e9012324147a8951cc6386d1e420a6889510227c5e8b309f1662f4478b715a2547307a1b50910308e2cc1ec838b71967e86599e0f515a2345e8ed0ac1913e1e6448748f323a6e8730350e241c748b70940d6194379fa5d86d22c13e438730b316e35c7a87e0b63bc4f88e0da16c4a90713e37814ccd0da4787a8a710e2dc2d81904a458c746c3f42285d1022344a87505b3542cd0521210c639821824647f8cb11e1d44a8b12222f46a8371761fd15)
(br 115
(k 7 17 0xed0c7474345050ee444c134d1321610c5e88e8f2415030ad17a344628fb2166d8899072167784750b3f44a87e8ef47c3bc8f84f18e2bc1d4fb20e15e7485508941431ccd0ad3f51b0a714622641caf23e1268d88145c33446c7516e47c7e96210547c4b91d06aa3a818af10514229d1711f254408558af12a225110ab2dc2dc55a368482dcbd0793f4768c51172bcb3)
(k 9 20 0x539031462bc568cf1d4228508c61262e86a8f60ea4388e96e19e4686d8ff16e408678b72cc23c568b72c4f51ae0ea20e5e88111a42c588f515a6e86288a9f620a5384f91a14e35c8290b20281822ca30ea2cc53a3210531c819420be4b88c96e2362dc508a71626984b8a716e5584f8b116625c5b8a11564142c437226849e609720e6a8dd20a3344a8828af0f22344a8554542542543d47f14e314859b627c0ac8b1ba25d090b723e1ba5889720e2ad030cd22a1b45788b94e2551b06d9aa11a888b122a254ad0952cce90af12a12a8f90705697a17a468c31626381c50710e4f88392e10540c5696e1074745685d1e616e828753443fc798b11822b4d707d2cce30832162ac5e8fb1b615e2dc678d710613d1b0861cc42cc30c315e3fca30fb22e59841cff09f19a2dd1b11a284558973cc2f42dcd108345c5989544c17c8c87516e1fc28c898b32bc0ea8d8aa2842bc7911a8a83887f0a726c5b84a9560f24b88d0c742d030ab23645c4f8a71161ae2849715e23e59889424ed0ed10312a508459461ea5685093e0a73fc6b95616e5f84385696e27c4b8d738c34c27c3ba0a2fc8e8951567487d8972cc1e4828e316e29c4b88d2c43143b88ba0a14e588d11026e9fa5ea366a8512163d43a846a261ea8f83a9562022e85e8578d312e6a90222a2acdd11f05d2f5090751022ace90ab0ab14e6a8813f412a5e8754642bc8c8f310b40c519130dd47c254539560af17c970430e641c79903284ed0a312a0c621caf19e25c5388391f27c254ab44417a2ac7b12e45c2f50b05d15c4f9660f212a3d48b2c4ef)))
(br 105
(br 126
(k 8 18 0x558a710e236166589ce0873bccf16e19e7982591b162839422b44489314e32c1fcb106e1c64ba0619e19e2c4ef44c39c3e45b8ab226719ae1462ac679fe1ce28c568a114e14629c7c8a1206308b342c39c2050723223641c8c9de445010e70893d4858fb1ba38c3d44c8b1186778cf1fe0d4838598ab41417a73903354344748f51125ba3e1de28c5998a0ab12e5e8d52062847c8b12543bc4b828ce741c5b8f916222429ccf0ef12e598538f91666b8538b13743e44b9013cd17)
(br 129
(k 7 15 0x18a30c7c8db1ce3cc6e8891423d88395e264798b710b2b45999e18a748738f521635c748dd15a3149307f1d23348e8179ba588739070b115e6a8558fb3a41fc7f93220e5b85895a11d1b4c102b22ce30c51323d43d45d1823a4484d54043bc718790f544c38cd123235c2b4dd20236c374e947c33441c6d11a2b4a7)
(k 9 23 0x6511d3548f8e911a2167a90112a1fe5685e8614140fa158bd12a2b48298e20a41c858cb1123ec8092e2221623ece91aa0ee828f531420e3545681a5d83e91d11f0a741ce92221aa7f86a9de0aa79880911334474838ff3ec1ec2ac1e9d24682a8d52f43151903299a3541151d1827c8d11072163e4718f322e6e80fc478b71328f880a2e0f64a88f9fe23e7d87d8599ce8582dc991467188b90b1f26e84490116279a0a1051847f8cb2221f6588892b42bc4c8a7112474224ad11d25447d1909920e29d013d52107a8e74846087a99225439cc519a2227d85b9c61ce3e4d10c52422547da021ba3d4778c31f229c7d9aa4141ec6488d1ea2645b8ab16230c1ec369aa1026e9053a43e4828dd35d131aa7788d1f63fc6489515a1fe6691d232126828d72163446d84748b8d13ec8288391f3bcdd0630972ec3fc8f1a279888882867334638ff1a220a8e8f31923bce70650dd484224909aa4742bd051fe39c25c950933040624b88f0de2fc7f99a7c81e87312e08e1fcc50da12e6683890b374569d215e314518a10ef29c3bcb315a7aa361b622c598679de1d22ac8d1ae3fc3a4f30c5254314e30b7344738828f31623bc6797a0ef4147185e9ce36cf908d18a608628ff23a162748f31ce22471a0217a3bc2bc4b8d71b642c7f9191f662883a3a17a7c8829c619e7399217a1024444c8ea35c328889f2112314550ab414dd029d0736c2bc951ba20e718679f215e7f8578cb1fe8b83fc933cc2f423a809b62244745ea2e184e735428c5f8b718225c2bc598e31f229d0b06d15e898f30bf3ec28cef088a3e1b453a0e07539c858ef1f62547989a2424448987506d11f2546a91120e29c6317444c8f8b32342bc4c9ba1de8c88f8a314e2cc6ea367a80e4858c61ea458ef08b29c18ccf0f31ea448b12b509)))
(br 102
(br 144
(k 7 14 0x1bcc11f63cc4586d8c11e68086a9fa1aa1166d8bd3e422cd10779824648088b1f622e7c83f8f33f4d70108b71466a88d9b6344f5107222414648f90991563e4518973043146089a184314891627388288b08b216888d50c21a2414639321822ac5983720616c5188b3f4e30a707b22c234559821841d4d106d162344e70f345c569ba1023e44584591a11629c898974445083cc8b3241e6459322cce9)
(br 126
(k 7 20 0x12e658cf17e3fc3f8c10d127c27c7916621c8183394e0ce5b87483c8ee3cc6e8a320627cd711f14e2cc519de0673e4819ce0fb0f21ac7f06e07c188a345c3043f8311da2f41fc778ce4a84747f0ef19c3fd151e620e1fcfb0a74441dc338a716e8987c8951922dc88a3e42c2fc7da2e45816ce70e721c29c448c52066b85390341c16627c1f2ec16c7396e1f24a85b8f514e2ec829033441bc45a2e25d1b)
(k 9 22 0xef0cf3cc888339b63ec658609ce828b306210c8991f12a3ec659c60a3444d51113741da829a2222748284739da4146a8dd474284888dd464304589173d436c608ff1f63d47184f8b117a8c90b11a3a5010ed2223cc688808ed142828809de2226a879893374354629ce1de45ce90ef14e47cf51e424c589011da42c19d1f0864441d4cb1aa39c7a8953e42222c4e7065936086558bb06322c324c708918225c8311128c2dcb33b442c414c50ed20a468b73cc2223549718241c404d111136c599ea1e63ec7a9050d125c8090738c3d48f88f85e9463147a8b3404689de0890a1196838b33b42cd051ea107166768a71fe3d4db4643ec5388f90722c414d11ae4648b8ef3741ba4745998e45c8090b12a3bce91112162645689b20a12e5991d18e7ca3604a9ea134568ef22c5d87320a0b13d4888a702687a32cbb0f522d1b0f243c1346592e03e0dc3983118e3d42b4768d722c770c72263fc778d1089222188d70990ab32c538d713432c224f50fc32c648d720a3b8ce062196268771b6354828dd14622c3e42ec31444c109f11b33c44cd712e0ce2cc4fa1e4981fe7699223a22cbf20a3ec3546b8e31164184595621e3bc8d8f225cbd09b13e2ac568b720e25c22c898ff20425cef22e1164a85589734419c4b88b1a23c838c7f8ce60a3e1d23b4799011ea50a2a2361825990701a0c46e8399ea10c2c51905b3e416c43a0216e8e85ba220b68284f8b710e1581743d8ad18a2dc748f20383722a06e3bc8f9071fe2b4889161070e23c87b16e0ca3d45b9161164c85b9aa2b47f05f8b716626c4fa360ca1643131d03)))
(br 87
(k 9 22 0x748dd1aa464829010c13e432c598db12e7a833c102629c6768719ea19e6d8d707d3241b4d112a1ce568738f92f438c344888f224cd50ed20e47c38cf51ae3ec909192223e48b832853224dd1210f51fc538f912a748908f91a22f44a89f4143b47c9668d8808838ff3b47a88b8ff1263548290b3e43a441447cf9232284808bf38c44cdd1fe14638cdb31c16288838ced1d46888f047374fb0c117e1947d8f511a2acef4541e44691512a48439c718db1d2254f50ed192628888f905d41c8a9ba07941c7f8f510b4843d4931f26a86e8e71c65697618232c2dc5e8e933c6b8d10754541d47687d11a1288a86a17a8e8598ca05624c519aa0839c6158931f66e82ccbd4144a828ced1d23d47d8b312a6286e86e8b23543b8631024144a8430b720e3546112e9083195a84a223043bcd50e226420ccf0dd28c3bcb30ef1a2638ad0e720e5b87797e13e39cd709918e35c56a0211a25c688769aa2fc568d732c39c13628c539de3143887b374678ad3fc39c6b8dd36c2c4778e711a32c10e2dc8385e2cced21222a6888fa0a2b4fb11b2224045e9050dd1aa344711051f629814cc13b44146a8ba1ba21c5990728c1f4b715a7182550720a42c1d46a89520a39d1b0a62165686b8e715a5b9f21b619e264589ba1b633c791de08e6a90508912e6488a9012fc24c459051de469ea0633143f8d711a1263fc55a262dc1e4ef14e12628c388ab39c254b33a503)
(br 81
(k 9 20 0x2b447413d112321168083248b2221b89740c5d8628db1aa39c5d8ad3d425440cc51ae3545d9d208b4744448e9821827a87aa326e83fd031ba32433a0a1ce38c5f8c91b63446b8ed3041b51f0ed45c4490307d25c7f9aa119304388768c64744d9ba13e828828b72543bc4789f314114bd08b1da38cad46c17c41c8fa060d535c768a713e1da5b8828a145cc11071ae33860860a0e2dc6b827a3e0ca1644d8712168186717a16e38c9746c236818c11ae19cff0c12262ac4b8791ea2f4339de8a815c4087522c688db1ce16c1e8658819ea47417d11142142858b709526c375190813a40750103d12a455050711ce569821aa0da628369da1ba778711ea454bb43c12e304d51ea0fa3bcc50bb2543546d97a1aa3144a8bd1828a841c9717a304689ba0bb25c6082522a568778ce0bb3146a8450ba1d44a8ad17a09415a1e848588f31561f62ec22cab3545687697a1c65f8288ef0da618719ea0ed30ce91070ed38c748b117a3d4cb0599160da3c8bd21264840820465232458498cb1c63c8990bd3243bcf53441166b90714e424dd0e31921aa8490f15a374e73f420a628bd19239c4646483c9b60f23fce710f35ced0e31ce474ad11512a2b4798c93443bc3a83bc7539c36cc50872b4474629d2344f50688a71268d862a3e4742263bc670e247c1c4618ef22c8c8c545432521374c7)
(br 99
(k 9 20 0x48422c38c6e8d11668d90b3d43eced1213143b47a9920ed46c4847a9ba24273a220f23d418811c2e8f3484444dd46c38c738310aa688ef0713247686741425c6e90708d3d44a87395a12e769053a41ba8d85988b0da1d4f51da11656856a0a19cf9082a361444186512e1967d9111ce80847c50a0a2427a87a9da16e2cce71052b45f8508ad14e2644f8ed374c10dd2423e43e88d18a1ce768f515a1e42b43ca021ba264568cb0f23e4188830a11c6374748739f24b8c105616e21c4f87a0d620c7c8dd1543d8769660f218c608ef1a283a368187784b9f2284688e9056a0624c5e8970e9285050e914e0925689913e222769ba0599d23e47fa0a32c8c85e8cb1f2778f5088a0a7691a7a8ed20a44c7791f17616e658951a214e6e9011ae21c6d86d9627d8234e31ba3a4284f51a25f84a85520a0aa4688d9ba16e4649097a1ae374768799fe2548b3251502323a42b454408950d62b48b07a1ea22a206689da35c6d88c9c6608790da1820813148c8951a28a8ad1ea1a23a46b8db22247ced11d23e1c4dd19c38c7a84b8bd1ea768dd1d236c1ea361c63a4689071961ecef0ad17a1e45b889162738304e9202344648f909f3747a84d95a2f43c88b4850f)
(br 129
(k 6 14 0x19418a29c6d3742e8278aa1ba3a86e8fa09e21c8285523447c454ab16626c4f8a70aa7686789f254454ad09b15a2dcf524c5388b17e43c0d8dd0621ba13c4588d12a314470a717413c9f10522413ccb099354fd)
(br 93
(k 9 19 0x931e4268e30620931ba249166e8f91263a4768e31fe3ec3e4498fb1fe1268b88587e1264144d4841f290a26608475152322547688a95a658888cb1d23cc839420ef2c4858b3132284539ea1b6196748d712a38c7786091512e768538c520a5088b8ef20e6e8508539ba2545f87c9aa22e828ee0ee24c4b8d11964146b8e32b423c3fca712e162838931662645f9ea8d88a86a8dd1fe25d1b1f632c6b8248c10991f62b420d0b46c629d222a254444dd1052b4ef08c9ae3fc598ef13e1f641c6592e71a3e12616624d1708b1ba8891f0ef25c1dc8b89309322c6585715424d0709312e1262243b95a264599821fe7a87a94e1962ac3b8ed35c24c598c91e632c748e3284fd04aa362420b14844c91146c829de0ef1fa8d8aa2422b46e9f22220fe3046ea426d826d211921543c883a22222808811b68b835c6d982599ce0ef25c20d0722e16c0d61bd1712e26c2fa2221c22cd71ea1a2538628f51ba4144594212e41c22cd70e31ea43a3e1820e68286f11273a1e06a9b639c8e92a1aa7683b84d1ce0ee768fa166328930d532c29cf51110a73d4484d50931f67e91a09a1ce4a8771262346a8ea20e24c3ec9b37425c878d52423e44548b20a254ad0498cb27c538d73141dc498ad1ea32c599a20db1d23745528509)
(k 9 23 0x1aa3d4568ed0b323238c659fa2423f4a10d51425589086ba3e6e85084f1ea858658930a71ae798859561e66188b9663f42428591538c2548a88d15a7d8484ef16627c8b85d44c454778a116e2543b87ea2e2cd1f25c41412a0a38c748e71de09e2685d0fa3f87492a1aa3e4748e72324143d0d51b416c7d8a11160b613c3f9567681f4458f31d220a6289e9086a8508e73b436d05105254730ab14e6e88291d1161fcad0a71327a83444f87396e3e47a8a115a15835cad0fa3447a8559ba31427cd5196279fa0d722e2242c8fe0fe3b8e31e60fe4f8db0d72cc1f63f8d72042845b9f2255150778d11f23148b9aa1de3147385d3f4314ed0d1134328559190e72847d0f91de468248d72b43bc718a13749746c1f639cd51de3a4235050da12e7a84385590525ced0951de27c6704f92e36c3f8d723a6e83cc972b405e1c4158b31963cc550621243681f0ce7e83d0438e925c2351d0ce12e808f309725456a2a8484f8238368cb1ba1e8ef1da16e4f8659a22248b0ad12a32c2e8890da1964f9fa0b22244084693e2b44a92e13e1f632cd11ce3bc670ed1d235c6896613e2ac508ad1360942186d36d0f)))))))))))))))
(br 80
(br 96
(br 135
(k 8 18 0x11623c24d1708b1b43ec458e21164f83948b26c1663c86a9164b83686f2543543686119a2548306f06f20c991171162646189521c33c3949312a2ec6c89f1ec1263da1209a1944a82d0da0f65285d37c4541f28a8ce1947e8cd12a0ce2a91b03798a15c6d1aa4145791a12a3942a841c952343fc6d9aa0de8a8651f411425cef0bf39436c8191513c4348e9161ee39c6d0e712e599da1aa13e3d4839ba05527c5999a3941743698a13e434a50df0e23bc698fa424a7)
(br 123
(k 8 22 0xb708a45424a3e4748b88b9461fc758ee4244a87289e4444748f9f209545c3f8f918c3946d11d0ab3144d8eb16e4f88a91f11a1f4848a508aa3e7c8498a3474c706193e1648e86d12a2dc7f91509316e6388f8b745cfd034cc512a8484c99a2947f8d520a434888d70da0ca729b61262ac3f87c92e27c5b82547f2fc1fe4547c9ca3a43b93619e27c7f8bf45c0f48e8fd11a39cc706f18e394dd09b12e45c4f8bf1fe2550503787f3948b94612a0de3e83e9261ac1f4870da1262648b8bf1dc46a1a8d84988707d4744688305745c3685ba360f221c9f40c46c4d84b8ab1fc338751ae7784d8ab11124c4f88e92a2224183f9aa1ca1f4808f521a4543386d2641fd0509f09f1fcf90830fa24c4f91540c26c4a89928c38c8b91b07d0746e92e12e1fc3e8ab37d21)
(br 111
(k 7 17 0x2ec7c88d0650fa2342e8c535c234a511310736c7c86716640ced07d07d0e6768a50ea17422c3b91a14a36a023e48d1f639c3e8bb1113145286d0ba1f23992a0ea29426c6d1ba254f51151010ea30c591152543b46d0fa2946b9962262ac438590f6264338e733430c818f914e1f23ac78a0e1d62dd171660d28993e23613e4588d136254f311307726427c731f62ac1f47689b2943a8398f33e41d4404a51567182ac8a9da294cb04940ce5)
(br 99
(k 7 16 0x10e264750dd35c35c6291a206368629fa4343f4f307522216e828992541d47c8fa1fa1966b8909e636c2350520e434a50f30f3254f50f51b23a48391520a11330c5b8af3747987d20c29422c8d1323e4379050f91ea264610e91ba5393e03920a2649506f1ce3a83085d12e8f88d869a064688a8788d626ca507192a1d4528da1ce3a4908751f51d06d8e71f21ce3a93221639c7994a13e24c4da3a23e8288290e2dce5)
(br 117
(k 7 21 0x3b8a5206738ff1de33c8687ca2e09e3789f2220da2948f0fd35c1dd0710321a394308a30e65b8678951ae12a5b88d2bc3e4478f508f1ae0b8e716e41cc504f09f3342dca30e66a83c84a8772bc518cd41435c8388d97e0ee6782f9de0d535cfb0cf39c41c6b9111ce8f8869ea1664047d9072dc24c9f1fc10625445a0627c8690704f90d21290a3e1fe30cef0e91a63bcb3082a4272822c4fa421f67290d46467)
(k 9 26 0x45c718ef23e1e23f8f320e3fc2d8670673f4898971248316e908778621e23986107a12e45c7d90b1ba2a83ed211de2024351f2162781304a16c1f61f6898e713c7491712e7e8f31211f62cc8887da1a3cc670673fcd3067a4239c7991d2263ec4850b08f8e72ec7f12145c22e909fa19a398da2420ea234769050ed25c8b9761cc1fa698fe41cd910722e42c0ce9087f1f61f28e859a160da8b88b8ef25c7f9a627c34cf342431436c909ba17e8284b8670fe6a8f50d31aa39ccd07520a264f128c17e1bc278972ec44c7f12127c8384589f1f2788ff121156778499fa7285d88b07711625c2786334c18c3b91f23a7c8699661e64f85d9ca8a8538571212dc2fc738889213fc5383696e11a8384a85933c164459fa338369213bc1b44193e1de3fc6b88721220e8a8a30d71b421c3e96e29c2344597e13e22ccf13d030cf14e0fc484518fd1063b83ba3a14e45c9f0ff20628cb70a70a723c529ae073484868db1ea22c6f0db0db39c24cd30793bc39ccb0159e26b88099e3f84a8791b62fc598a31ea838838d71ce8285386d8809aa434870a741c8a9050619e23bc7f8ee13e4147f9ea1e236cb70771de21a5b8a73b42647786d90e1f48188190613e4a9ce0b321a3b88696e21cdd11d1ea4548288314e21c20c610b64042ed071fa7c89e23e1ce538e30a72fc39c871ae2061ae2796e10e77877a2e3fce505904f3944a8c50e71de294869071263b8778760ba318768f522c3d49f0839c63bcb30bf0ba33c77a2e4ba360ee2ac3b5171052344b8a720e35c4f8439f220638cd511708d10e7784c9fe0b21b49090d2ac42cd713e8d81f96e09538c4186d09f44c818d933caf))))))
(br 102
(br 117
(k 8 21 0x39427d110ef1fa4a9211ea31419c8388f13e485151211da2383952125c3c4771ce22a7b9ee41c3f8471ae0670fe888fa25c3086f1321323b90b03b9323ece71ca1661e4729da8f83c87f1ce25c90a0a0f122c434fb1ce1622647491f1f48598e18e36c8590307d9161dc4b8e7484598ef37c234698fd18a25c77845a42454728a321a3b51b10d0a31168f8ab0d51263f84591e11e4f84591a12e28c45a368b87d87d9ce13222cdf0fb3fc4844591a1ca7687688d41c23c4687345d19)
(br 131
(k 7 20 0x1762a93e42c4aa163fc8987b3945e82b8398f63fc678633bc2ec5307b3ec3bc768cf1624583f87f9166d87b87f2ac2bc4f8ab14e0f64b91538c1fd0d08b0bd32c7d88298e2ac718db1ca4184b8991062546d88b0994351b0a71162366d91d15e1fc20cab0831ed0307f1192544b88d116598348b123643c7387b28c3941a51d10f47c22cf714679822c7d98e2bc5585e92e28c1e51b07340d17)
(br 110
(k 7 16 0x2a9ae339ca369050ba3d43ec970ee21c3fc8798e10543c858ef1f6474a70b105e1047a9090451dc858e90f327d1f0749024246d8ef21e46c3688a94e1b69091a11e2427e87d9e6242468849323a4519ce0a60872c4fd1e628c7486f8ee0a64c863873242468f11f42066392121a1165383c8a715e8786b9468885d87312e3a44c83c91e2bd17)
(k 9 23 0x10e234588d50f721e29c930d52ac43c538af10e8289f10314e27c7b8c70de4851104703f35c3ba1614621c408538772644788d45c0fa458a31362542c48707d0e621c459261aa24c7911e1e63786a0f21f4439fe1161be889210ba2bc5d82a8338ed0e28a86f92a7483086715e4c846cc723c2546f8fe1153643f9211152bc46d1f3544543084451b31c23a63916484f333c698d7454538ed0ab1a63cc229921c63dc798ef23a638798ed1de404bf0fd39c40c6d8ff047a2a8b8e73ec22a4d8811943ec40d151de4a8f10e311a27c5e8993a43650d0f311523c2e8408e2264454418653a448437869254cf0ab1152543c88113620c1a51b3943b4788c708f156628e70ca3bc8e88a85725427ce54646d11b21e1be8a8ed1113dc43c3690522a1ce8fa1a22a408435150ca414bd07194e39c4089f3fc454950cf0cf23429c730af1f44087f0d520a43a0619e1146289520a6d86788d12a1fd1709510e2045589f39422c8c9091ee778a207f0ce7388711e2425f8738ee2bc39c4647937c39ce50cf3fc40c39ccf15e37c7d9de10f204778cf2060da6288192a394519ae07939c778fb1fe19e43c819ae538f608717e27c4d88f4543f4a708b1e64843689906d1168887f1ee6783f879354454a31211ec27c8b8e71e21444387b46c829ea1164843c8e50f111d23e7e8e50f1484739a61be34ca30d30fb37caf0a31be6387687699e1da3d486a2a8d82ecb11da24c7d864a0218e6791513e12628d1743c19c35465a3a47c24c67a36264789ee4b87783b4d70ee3d9011fe2427a8769091fe7e83386f0ee3f44d9d21fa3a48894e14e6f86b8870ee798444cf31c3f440c538d50d49086f91b084235114541148a8db28cb3))))
(br 87
(k 9 22 0xb718a3686e85a0da3fc6d8f916e1e83289a1741946d9da18a194ef08898a8786e8f90cf16e36c650ed1f28a90d1f440c588dd1323e48787d0a717443c651543142c8811fa3b45990d1f28398a46c5b8fb0ef3b4374f72262fc374c70df1ba2dccf06d18a8e8d70dd41c13e7fa2a0dd28c4ca1a07a1847d1d43149090d1b63e4074ed4140d43a86398a3ac434f10eb1949090f0b73f42a89090941436c769053643c4368d921a2dd152341061ee818a30d2204308908f2628629153b41a63f8790e628c7503698a2dc25111232454748f915434c5188d19428c5ba1a0a31b5130c52424343b8f91da8283688d20a25c6e8653f5170b70eb2c4748d30b142c7f8e30f127c2cc3c8df0da314cf1051626c8599b61627c88b8590f23e48a9093b49502c9210aa1582c87ea422f8e11661da22c6f90b12a3c83b4791d633c810790c28682a85d1172549705f29c162408591b229d150fd3e4d506b9070a716251a161c2558cb1b622a41cff0ff34c0562acdf1da29ce3071a167787e8d312a1bc4b8bb1568b8368970ea132459f61aa1b43a9061021d64590d176414124a308b3f42ec9b05f2544f8648f91c24147892e20c0ac8740c22c638d310627c34c6518a2550f0551151b43e8ab0ea36c3da2622e0fa8e8b11f215420c75374e5)
(br 81
(k 9 22 0x36d1f1bc7d8fd1e24642dc4646f1b68f8e71b432c4520e0fe3a81bc6d4343f44c9fe0da194550b10b136c3941dcfd3243243a8ba0da8587e93221a22c6d9074441bc8788f3843dc3f90f474c51661020ea4744c88716e7283aa060da6d86d8ba2cc1b46188116621d0d3d431487a0a0ee1be4b84b8de15c3388b98e1be4788f8c721c5386f8f31d6404b70eb3fc1b44b8e50bf1ec8aa321fe82853836a0242c1be598bf1843c4e339c204368bf16e36c7382f9d61d6378ff3dc3ac37ce50353c4558c91fa4541d46da321061fd0541c38432c7f8da09a758db1be39c698490aa2cc84a1e5e86990120a17a414889e23a4648d91c21fa638b30970fe818db0639fa368649ca09e3fc74a1a23e3a48a8c51fa17e718d71c23c51d2543848c87b0da3f4395212224241850508117a7490d1053c41ecd903fa0a37ceb0bd1ca4b8b308686f1be728bf1861865e8d94542ac414bd18618e454e11b24a8fa0b304a37cd30df22c25c45a2a12e4542f4eb3dc1843e8920d93dc8c8431be34c19c614841fc7fa361b225c5511f0bd37c7f8d71ce25459859a1a0fa9085b8ff23a8b8db1e44548f86709525c3f87b07f3ac254ff3942cc8aa1e6a86b8f716e1f62dc5d9052c421c459be1622b85b8d71ec6191d06d1764d87b8df0de35c8f8570971dc6198e1ee38c8f9ce0f624c818971be26c45a0e0ea26c8f0e317623c6c86a9be1748381e8ea40cf50710aa0fa838f543cdd)
(br 93
(br 126
(k 8 19 0xcca50ca8f8664589f206899090e943c758204a50fa8281984145c44c3fca50dd1f48689e21219c5d03346419c8990f0b322c6b07d05f22e1f47082f9165288d2c419c458e51b235c17ce71a64149507706919c6b88b132234df11e8f83b8de11a7390920a0d3294328e520a32c6b89e10535cc305f1fe5386f8eb2121b4898fe11e13e44c798ff2161e90309222cc70e51168ba4209f22e528ed0fa44c384158e919424c4b86a0c70ee898aa1ea2346b09312e72822d133142643ea0a12631c9546c0ca2083289e09e468628aa0ca2343886609e3e84847d3a4294b10690be2043e92a8a814c3b90724c4b8810d30e137419c4c94a41c35c2aa1e4584091b2acf7)
(k 9 20 0x7691d0490aa45c7ca2a0f419c4348b8f9454eb0768e720a848551ee3ac0982525c2946e8750e92544147d1e646c7a8dd1543c88892a414658f909731474a12638748f91de37c1e41e9ea12a768748e70f23d47683d0941883c89211f19c768e722e758fe0e20e21746e86f0d62a822a248aa39a1e07b124798e91ae0c41e8830f204087d1543c8ce25c4198e43c3fa062161c46f88f20a1744c8e91e63086d0f90c23743751120a08f374791be2360fe6f8d30f21ecf522a23a3748686f216454e90491ba3e4868791963a462a120da1f44a8a521279a4205618a338338921548590f06709223c8e91f1d6424e9074a0643c628a61d22e87690518a3d82946f48423a768c50e9294cb0f521242c7687312118e45c59a2a18a719be0ce27c8e88f0671b43791710d12a8a8e71151ea294c703789f1e50508f29d1b0670db1bc90845a1e799b214a3cc4c852a0a4443287d23a3e41b41be8b94a1d48d83ba0a464ed1091050c73d47f22e37c1fced1a64a8238830ee23c838d70453b46591a1be0ea1b4f5097294798e93741ec7991f1be23c37d211211ba41d1108d1da6598a11e4744c8950df3e43e51b09311e798528950fe748418628de12a3ca2211731c7c8e28a9e22120c23fc7107122c378388fa0e2539170ef1fe7681fc539d21a88384fa362948587c9d2658248ed22e0e24b8898fe2166583f9d23d877877a4246c8c91706f27c8a841d1d21a8f87489f1c213e658fa4c81948b2120be22a378ed1d64c88594e7986e86d13e46c4d81e8fe0da4c84c8708fa1b4c706905b13ced37ce5))
(br 75
(k 9 21 0x4f9967588883c9960928483ca069083c96e22e8e8c913e8485b0fe22e128d746c3750704943c48445cb71320c4839032367b81b4248d534c5b90f20641c3d08d8e34243c8dd16e1ee6a9071541052021f4eb46c8990d2063e46102f4b117c908dd1aa3e41b43b89f0ac7d8e137c1e4368c91963e47087a91d1ce384c50c2638369968882a9323544a8aa44c5889f37c154b710912a8d82a8b70c422c388b706212834d011133e47d8ed0f42c50721e40c0c62949911b24243c828e241c7690910944444cb723a7b83d4639323b43548f16e08b4847c8f71362ccdf1840fc3acb70f71c4478f28a8338b1039962698218778f91cc889ee0f91545b0df1a630c6b91607a23a61a1e1622487b8f91841acb308b40c22c22d132066387b8458c20946486d06d34c818493ac31c324f71a643d1b10d0d52c449895464184848309d612487a0a7e83e8b11c24348f9051da3d48b8408ed0722c41e84d08a6e88e8e131410c6f91309f1842e85b98e5283e8d508a45c529ee0fa3f46505d069a3e7e87d0df11e90882a1a4a9b207b2067e87e8ce1c63ac818fd1c432c9911f41c8d87094e0e63ac418a739c46c9b07f23e698738eb1c64f813e899fa2645898e13e41c7589b1f61364851f12a2c4b70a52061944a8658da1172dcbd04d2028d90d2fc45c6987b2261a64383493e0be8186996e6f9ca2124348a88b98627c1be3da3e1326387111e0c322c6b9fa1866786f9091da1ca4c9961ee8e84a8ed23a5b86f8991032dc7e9130992c4d30f913223c528b723a9082486d1163b447c831154748784542699e1ac79444f1)
(br 69
(br 114
(k 7 15 0x41c6a8d941c6e90f24c19d130f61aa36d0307131c1fe248dd0e26986a84d8d31b6388a537c34c1cc899be242294cb18e22a75833a061a86583accb18c6e86e9be136484a52642ac27c5594a1be29c55a0e1c2638559ba22e464909d67e8698c720e294232638d33ac2948a9960e2184a73cc2c43e88497a0aa1a4a50bd194e9)
(k 9 25 0x474d70798aa21e0c9c21846d91b2121e26e8708e648411a8a86e9e2424e906d1d21d28a80ca220c22d84f0671fc455210e943c6a9a61e642478a060db1246a91705b18e1da8ba2a1fc2227887a0db18a30a4205623e8a8251f638418a1e40c2cc858749863d42988aa261e26e8909e613e818aa6f82fc588e937c7790d0b636c9080d0fe1be1e8879e222e2a884a0631c4443d82b24246c7990322a368f20ce1c44748f9e61e2424679960c62949911d41c6a8888848926f844c31a2a2946a8aa18e8d8134528fb1a66f8190e61ba6383d04942436a427b88a832c931f642c550f2192374610b11fe7987994a1d2598348790dd0d22484f0fe22a294f707a1d22c4f134c4847b9aa1c23751b2063b51543ce118613e888d71e614e858ed18a162849010a73a435874a3e2543bcf70671e629c858e90fb35c4f8589ba40462a421ba1445289f0f641d1306994a8b8249150651542988f8f6648409210d6255190639622944a9e26f9fa23227c19e104550412023f82086243c10cb10fd2548d885a128a86b0558c31e63fcfd0f4314232338d519e5886b0fd254df1152fc4043bcdf1e46d846c7f09a2c4358c51b42422c4fd0320c44f0ed1fa1f44a8a51ea3746d83e9d20fe6a83887b11e2647e88a9ae9088586b20e36c4a9be308368df21233c4f8589fa13e3ca0614a22e106639ea09c808808ee1622946720e17e3e841d151fa37c3f4f5254454d70bf1d23285898a789d61ea294768469e214a154408cf1da1c48e9ba1d23e83d8df25422e40c7490d2022a91b23a42cd50f30f6354154e91960c8818f31b440c2b0490df19c41c6e8b30a634cfd0ab1c42347b11e32c3f40685912a1c51b0713c44f0fd0f20942a91b0da212404e911b23a3f4d51cc234528f310d23a708d5314d9))
(br 63
(k 9 22 0x19619c4c87d3c432c308b70673c43ecc91ea1e2678264611d23d4e31c28a8658930cb1c63c4550551ac599fa1b40c26d8e70cf3243d4e304d8c28e8339e22cd090a519e2cc708f211b0fa1a84991322e0e24d8fb45441c4c8a217c7e8ef14a3ac5b9ca1322ac598b74443090d1aa16e7e87d11d3e47a8e145423c5309521a454324a511d3e43f4c51013d50907e8b11ce36c7b9171544247c8f51ce434809170f4309d616e4542dd1f1de16e2acfd3941ec3d43693223c7e8530fa06124c3ca128781c4444552f48682911a4741e4ef0c53ec23c7d9fa1ce2dc7d484444738e10b11f67e8db09345c40433a067885b8671b65388a87286d44c4549510e36c154fd2420c2498308620fa70a36698ed0598ce33c8492107d8eb124e906d0fa31438c7b8ce3882ccfd19e1b4758f60792cc26d1d41c1a61e453a1e41c9090923c3547a8c50ca27c8687a8da1662acfd06d3acb71071b62dc6a9131a62cc6786d98e2422cceb1da659b20eb1cc45c8391b0e6156908a738c1ccdb05b44c44cfb09f0732ac2552132c44c718791ec18a848e526c38c878cb1363ac3c8a614e4543bcab0fd45c43d1b08d2dc3f4788330e626c3da42698878670f26c8454a706a0ea5592109f2dc424eb40c13e7e88d2123b41e4d92ccdf)
(br 60
(k 8 17 0xfd30c598db14e3ac7b8788fd1f618481a421f623c6584a96e2cc8684794e8a88a8951b623cdf09545c4749b10b0c32c43a83ecfd3143687a8c537c7181f49316626c43a062065384786d33c3f4f731c3747ea36879d22490d0b61262044a98e404204589052367e87e8598ce4843d0fd15437cf708f90223c278da0da8a8888cb18a4348a8211be414589e21051dc479d6848388b71aa2947e8878c7484759151151be7991b0711fa839ca3b44547686a89a17427cfd09322a20c19c812943b42a8ea18e4544546725429443c8f18a14a4a8da16e29c4f8d520a4746388f84994a1142e91d19c3f48746c174408a50ea21a369ba0da7b84d86e91e0ba32c8690221a4a8f74840da3fc831263e84647b1071246a8fd16e32c1cc309a621e8484f8ef0350e22d8cb1fa14a219ee1ba9086e87a3ac63915394d9)
(br 144
(k 8 18 0x598aa189c624c598831864986e9062cc310b337c1d22da1e10d1511107d3cc4907710624c3e9e2166848849b247423c498830df0fa728478930fa3ecfd0f70ce36c24c478833ac310f70eb394394a50862484f84942423c29ce916e2a8b31cc23d1b0598ce1d43e8f72362dc5389b07320c26c4f8a71062da0604192a0ce5589217e0523b8a70a723c5507316e2cc1f49308f3c41327884f0b63948d90611a3fc8e9b226c1cc4989b40cc704f0d22dc2f8559e26f88a90f09537c478c26986d)
(k 9 22 0x8c9b28191111e47c67212474278479e20ce0da3f51923a04e47c45c8123a3bc41d1912a8482dc3d45522e255091fa7b85b9193ac19c254e51fa20cf10952065983d46c94a4046f823d0f3f437c878f612a216638e11de36c8b8da1fa7c87e9660f9394799ba11e3f4658d51b229c5ba3a0b62c4f10fd11e2dceb0d90aa37c7e86d16e3c5030c91c23e46a9030aa3d48e8d91e27b9a6398878bf10f23c1b48f96e0833cc3cc3cc1bce92645f8e626c235110e91ee4745fa0e0b10ea40c6d073394408c32dc3a43146d1c233c6b8678b626c8f0766185b22223e3184b2063ec384b711f3ac47ce30e318612c2d93e18620a538eb162418828c314e1ba308eb24c3945b9360fa1b4b319c19c3a46291d1fa45c9312a2341842a8de136368468730da419960a712a2044187e90e26c670f30ac8b859883136838828b10e63887d8e920e1627991723c19c8f96e6c98e13e26c1dc34c7320419c3b47323c308399131f419c5592a18a0e61846721c136638cb12a2ace509b0927b9be8a814e1dc438b71cc2022d89e434d30730748dd1c23d47181e86912a728d731d150bf1fe3bc4f8cf1da395030da3388a83d3dc0831262cc4f8d7454670da7580b3454c70c20f47690919c8b86d3f47885e86e8da0941e82b1c21541362ccc719c248439ca3ac7b8f137c19c638c31ae1b42fcb722e29c4f88487321c4646f1da26c1f4f71e217e1f4df3651b)))))))))))
(br 74
(br 120
(br 125
(k 7 18 0x8a89a12e6c8f914a2646386c9621a4519090b12122d88c8ab162435030c708a1d4b710b1462c4930b70b7156568690a528c468f91628f88b8b714a264f50b70c722e2949713210e22a5d96224c51a2222232c4b84b99e1fe448f909a2942acbd0a53d4174b10b14551d)
(br 118
(k 7 18 0x22c3e4731122bc3f4790f943c3f8c71b214636842d1f2321ee5588d0bb1464f83c95e1923f84596e838fe3847e88f93e3e455840d1f2bc588579321c2568628ad43c22d1311b15a264468b14442ac45caf18e82841caf18e28cb73ac20c458b72065283f88310e2645f90f07b2224749f099294206759563cccf11b1fa1964580f099154858e10fd2ac468b70832bd15)
(br 139
(k 7 24 0x828c91c25190d0ba34c678f920e3d4a522a44428d1b15e0da434579821467985182997a2343d95615e1163d8972c41fc8a8ab1ea4c84b87f1e628c2e81b89718231c3fa1a1b48796e1562bc2bcb121e42c519d20491165289716e11a578448a50bd1eca30a3264fd07d077434578579f27284c8889462dccd09923e33c4b8264bd2c45586996e40c14c5195e8e88e8bb0a51ec678b722a2647c875a1623e2dc9715e16e3cc3d8992ad21)
(k 9 23 0x206196898b104b9d628c450c714c242758f62ac1f4db11f0fa3082ac7d43c0dc294588fa8d8888e916e1ac3d87d06996e8d88312628c558de42c3e43d8af0af0c928cff1561b6568324ff10e384678d71c68888e91b2dc2b50b22c25c378d918228c438bb3cc28c5685e93e3fc678871ae1d4558569ce23a17c718751742ac578ad4142b4f30f70ea5b8414ad16e4688789713e7c88d83f897216568ab0ad28c3e9922362dc4549320e28c7988a9d636ca534430410e6d8cb2bc1fd2107f1b43983e4889d6474718e520616e698fd22c2bcab0db08a384a30588c620a6d8f90d71ec414d31563cc17ccf2ec39c5e8b70b74447f85da3a3cc2f47b31c2ec2ad1d1ee3e45e8891c66683f8b717646c47ca30889d636cc73243bc2786f15e8584388b16e1a6558a311d2bc2ac578f51e63e4bb0ff15a7b9a20fe28c558870cb2dd0f2641ac2b45b90547c4143585697a898bf06b3bc0a2638bd444124358b717444507035a22414751130d6468888ab23615628cc914c324298e716e41c8894a2368e83f91117a394219032024341fc610db1e63a8808d620e3bc6b9121b67b82aa164c82485303a26444c7520e22cb10c11d62dc26507087294e30b114a2645d8b70b72bc368778b72165686da1e7ca124548b3bc6b8e53e447d1d0f9384718d918a39c7988e85d08713e588588f31bc5b87094a39cfd05b11513436caf1ea39c62a121924742bc8e962365010cb1e63ac418a31162ad0d05d8db4548c8a32022ac718f31b2196869ee0c628c2f8f31ae20cff0b12123ac8f9150ab3fc8c8e341c13e2dce310628c2c4f34443ac4f8b7146132458798f62ac3accb43c18c73835c7f4748c9210cb15e438579060ce2b49f09f1ec7985796e8d8558b115e1f24f8db03a86b2f474a1a146778c109715e568438ab13e2bd150ad12e7185e9154241a4738af0af3e4e505193e2bcc542cdf))))
(br 102
(br 144
(k 8 19 0x819131132fc7f81505b2261985fa3a17e1e88c855192304578ff18a8782fcf321644cbf2164047f8f50b68790316623838cff1fa1327a8f91e64186f8af1164b84190f3ac3245b8df10622c22c9706b464650cb1fe3643fc318fd38c5988190f44c2dd0b10f3ac3646a8934648d11d2163f4728f32ac0c279830a3a3ac4749910322c5b8518ab1161845ba161162b4ff0af3e416e22a2623e2ec26c4515e24d170818f31dc7c8fa6987a8eb2223cc468888f31c64c91d1fe688398859363ac728ab0621562a86d12e132608479031c6579ce11616c2a91d0c619422caf0af184368569f241c3246987d2cd1b)
(br 141
(k 7 18 0xd53cc5188b93e36cc10d525c4684691d1aa5b84748f9823a4638a31fa4c8449da12e5e86983b86326c3583386124c26c8b33c2244b83c88b1d2679033243b45b8bd1b64744484f99e40c7b09b0f32fc4c83fcbf20c7e8e91a623a3686399218a34ca310d25c7da2a10227c5189911a06d2651922e47464a0e10f0c25786d1fa7c85b87d22e3b445834c9b18423469a121365186d119364b305189f3247e8648ca3e4468888d32cceb)
(br 137
(k 7 18 0x10f10b2dc4d87d98a848551823947b88d26439cef0fa15636c7f9161ca36c8a8ef34c26c7b8d91ca3f5170f50d511e848d91ca454888f746426d0308f16e27ced0671167c83450f1ca3b47e8ef2161821484d9323dc1a44d9168e82d84f07927c348770550d25184f8fe2221a6328810a21e4468ed19c264518c61da5ba3e16e08a6988b1b21f488860a320da22c479192ac2ac7989f25cb3)
(k 9 22 0x4d8cb12e2fc648a31a63bc23281a3a3146c8739562cc40c6c8c53cc264818f32126d88190138c758889191362ac518f31fe3b4629153ec36c28cd30a338c38cb30fd40c40cab0a33ac126608fd1467d85184d8d52acf345c15a698db1f638c38c8b1561c63fc808f92bc4b8a30ad1463e46891112e798324849b61367d9111e628c3ecab097112718f937c1923b4468f94548b855a22434739d61f64646989f1563cd030e31e63ac818a32cd1f0d311e1da4d8ef0db47c1ec8a8bd12e364cb0db28c888ab0c1112264368bd0ed33c28d1712e71836cb711e28c6596611a2dc6d8b31fe434628ef3ac4348f8638c910e5b8f510d1a2304889fa23e62888a2e132468e306f18a234b31de7984d8d11a616c888ad1c61367a8690ff28c28c931b21462ad1f1de7d82ec9b112364768cf2020cb2bce31172cc2ccc50df1328f8678659663ac7f0ad3f42ccef1f68184d8b30db2bc34c6d8eb30434c6d1e63ec4b9f2878888f30808e620c519110b73cc810f92223cccb10115e20c611190af12c51883202608264a316e688518f60af2648b0af1191ce4fa0615e40c419561b645c6885b9462ac818f93ec11445c5b8f2234798c915659a0e0ef43c28c208f72dc3a82bd0f264468c91da1e6838879fa1162bc4b8a318e888648bd15631417a869323bc2f4611821d4469114543cc8384596e28d170ab1150e64c8c10f62b451a321561ec7e89715e2dc2f4a306d18e4ca3a15a7c86c90f1d610e7e860a121d68185791215e7c81bd171d21d68691125c3acc747d0b))))
(br 114
(br 60
(k 7 15 0x529050a214a768ef3442088121664843cd12023481f452892205210c13840923f9aa1de2ac4f87993613e858d31d42b4528ab3f436c4649095a1925189091d26c628be1ae1f4474fd1f612e294d30a345c26cef18a7184f91f1da36c638cb22e5b88983d51d46c868f311e28cb3)
(k 9 25 0x439153b47a86f96e1747e83d05f414568fd3ec7190913632c24cf31b630c6b87e90946c24c6187309328c21cdf38427c2bcfd3ac3ec2ed1b3d41f6398510c74151311b0a544c364c31d628c7f0a307a5b97e16e2b430c518e308744c7a88989e5f84d9131ec44d1d46426c2fc879de18c2fc798873f42bd0b16e116708598fd15a7d87d8b34646509b1be3f4368c32120ea3f88b15e28c628498e30930fe8d8eb16e2bd0f0c3464304398a33cc1cc828df42c1163989323616e6087f03d236464a307315a879f63781548b08b3bc828568931962bc490ea3144d90f0a312632c8c9c22cc2bcb72ac21c1968294a2044746905f27c30c5188b3845586196e23e22438c639b27988591b22622c771052c427cf90fb2327a87195e10e2045588f90529489844a1e186458349c646c474f91628185883e98627c558f31ae384b325c3e48f82e9622ac5282e9aa24c0f4369c209a908558b111922c718f91ea294fd0af2dc2c47091920a38c5b95a242242528c512130c7c8d10992c45b8908932ac24c3f9c28e8288f914a354839051f4134368af18e599a61150eb2eccb04d0fa4348e92640c23e2d84d08940c498fe0820fe288891024842684928c07e2f82e9964b8398a30aa0aa2d83e84d0ea1284931c1042ec4d1b42ec2dc8101d224368249091fc3986212640c24c8186222c878490aa2424648e8da3484387307a1fc28c991091261886d1dc31c25d090aa1248c8d311d2121247f0da22cf532406117c5b9091f244c970920c26c8639a620632c6d8eb22634c2dc970b74247f07318e1fc56a1e0b725c6c90307343c6d04ba123e45897612e0c25b8751f21245d86d0b11cc1d4d946c26418cb715a2ccc10148e609f2ec89932424688d90731b417cdf0759764748981f0ca6383d92e908478d70de2167787c9364645f843c93206838b32bce7))
(br 108
(br 54
(k 7 14 0x71962858ed1f644c8d0f2232698e7156818f310b16240c559fa2062063c9d62322ac598f521a878344a51623ac1943c96611655a12216156818e31e644c7d90d1d6628338588b334c5f8689560f21fd190468ce2a84686d8ea2c5091091cc2c4af1d68a81ce2ca1a0d245c759aa15a588a507f4542348c9ea908908d113640c294ad13e0c25985696211e708468b10b11d48788b4351b)
(br 138
(k 7 16 0xe90c11ec478839f6136798869fa15e518be2b48d88289b17e27c1fcb10ed2ac5189236cd315e31c42cdf0d340c2348b8ed1be7984d8ef2ac3050508d20a748468ef3ac28c589f60b10f66990b46c750750fe3bc2a84920a26c124c50493f5110df12e4142a8790a334c75851a3644428cfd38411a2ac6720a42c1fe4f8339de3c8484c721c1e51704da426083f9761a61ccaf09b2cd0f)
(k 9 27 0x156156528db1ce6285d0d21d4294e919e20625d111e623246c559c22c439c40cc52363bc224e30ad0f628c618ff1a6314739d644c25c909d23ec4648899e36c28d011e612e37c818e92128582f8972427097a08b1c22acdf0a330c7483ca0215a7d8c10e715a27c558bb4448483a90215a3ec578ab234464b14343ac7b8a30a312428c1e4a538c8485182f93e2e86d91e0af304e70a31ec484519e622e2948f9d20921ecb11032362c4fb414798a322220c719be18a2988c8c208e3788891644c1c28f9191fe6182391f18a0887786a0e1484590e70614844650f1ee4788c91b2067d8858970c27484b89b1112b4578db16244d0907b91725c6987f11646c2b4794044245889b1463ed0511911927c878e922646c1e5051052c4809091f41bc8b91f08928c568ab0ab42458a1a6a82390123e23e708e90c63ec3ec56a3223c2b4588eb43484870a160af2347486f17e8b8479e601a1a62485789b3048c8f30f623d0510320a3cc859131052c447c811f64b9ea1163dc2346705f2bc44c7f11b2224348f8f71e42044348b1cc46c2487f2164347b8c214a2b4888af43c4445889b1462ad0304da0e3ac3a827916156448af424ed0a30d11024446995e1ec2bd191862328188f93e216434818ef1965588b91f1192ac7a9f60f225c519e615612e458ef21a28c7188fa1e898529030bb2bd1b0af126294769112b420e8288d0f62bcb13f42062eced1363d46987f05d314134628f21da3e84787d0f63cc4ba321aa2bc4b82791e46c5197a10f20c558e74341da3e8519362324b8d3414b3)))
(br 60
(br 144
(k 7 16 0x18e26c598b712e1fa888d2399c62ac34c7b17646c44c71a2220c4d83199622e479a213e2dc344a30b717628d1711423c3391b0a52b48b8b705f16e4b85d9463f46106a9ea44462875a0215a474c90eb3f42cc569c61562dc7e9c2458268479152f4222878da0e14447491a22a56856a020e92b48d8e11667a825d0f09332469a3a1467e8628fd1827398618e18e338a316e46c47d1905741c384430b222a2ac5b9e61262ecbf09f4247d)
(k 9 21 0x628d52221f67586fa020ed4048c875a2220237cd12bc37c689ea3842bc3f897414324708ed31c19c568231d62f43551f0b237c7f8c740c0de338ad0b323c5b89743c40c234eb16e46c1850f1031fc8589708131c3bd111c27485e8828ca26c4985986d31cf70bd08925c4f9170972cc778db09740c2941b4ad1362cc628e916e36cc706a89747c498f722237ca31030d54748290b0ff31416ced1a21a2414930a53d442c45a225da120d5144308e908220468882a3214626884a02384368f504120e1b4418db2b43bc6d884a2e40c499011ea3851d34c3ac3ecf70e14647387ba0a1053dc6f98e21a474828829a24444f86a9ea3a45b8e11847084f1d63a4798c31a22b47a87a9be16e38c9731c24c26caf45c404798e907b1fe629668d8758f734c18426cdf11725d0f07da1a4147a88f91a1864f85295a8198216e3142dcf708b2162dc518c506d916649be1166884647f40c7484687f13628cbb1051d23449708d0fe2dc4d8c51d25784d88b10525c3cca3384424798829ee1a23ac7b91d384124c51f62068085688f3d41f4499033a4d308f8af28c3687f1d64443ac479113d434c36caf43c28ce13bc344708df0e11b637c7f0b31463bce90e119e40c858f32223ec1b9ea12440c3f8db16c344808e91a63850f3051507b87a13c498cf04f38c7481ea023b42bcbd1de0893ac678d31ee3b461827cef38c28cfb0a33cc3ed1937c27c5582f9462bc608e605f23234c38ca520e6f8f70a531c678519d6304828c213e1a2398eb0c28d88c8931162942bcab07b27c79a0617a2bc3bc809560c2289050ab2042dcc131420a6985b9462b44f90d0d340c2b47d8fe1462b48b454fd))
(br 54
(k 9 20 0x970658ce1763d4f708d1968da420ee7583eceb21e1213ac8888a8cb25cf707a97638c7722c3443b8708e9484a309739c1f21622f9be46c768f524239c7f85f89715639cf70592b4af0748ad2ec2c44695e3cc43ceb1ce3ed0302489911e3d4458b712e0323a4af4546a8ad34c8885b0d21dc898fb23222268901119314748768d12bc28cc9454444568f30612dc3eceb1be7a8e706115a4450331c2bc739111ea166294fb07d94a4648098e1f23d45295a1aa2427a8e30b31368e85295a708818f53a41ce354e12023a46998a1ee15e42c7b97e40c8085791a3a50d3043043148a98e22c6988a92e22a5685683f9821a6398399be14a2dc4f8db31c4b9ea0fe27c598ab116818818eb1dc39c4d8b315636c7195e848699191e642c4449721205f2c46595e196878858cb15a7382c4af196358858691ec0ed17caf1ce1a6779561a631d1305da162dc718f32327a834c8d3ac3d43285b9ce444469f60fe20c3d84193e2ad0310313e1766588ca222dc758af46cfd)
(br 48
(k 9 25 0x19c3f8398de1c23ec8c87f1ae4148315617a1be8e8b711e0fa2484d0d12b4d30e911e2645684316c2b45b92e11e0d45b8992321ea5691608f9da344c70bd4047490328c414398598fe3dc1448b3ac7b8e32324b8f51fe474878ab0e63a4418e70731360f48c9a60ad26c3391b1162c47f1d61a637c2b46f92e3282dc7f41410c4c8d519e22c8b86593634410cb118a578828748ca26ca304d0c31323fd0d23a22c3d41d22e1a6528269f21f28281c90d1aa2e84d98a1f4354ad105344bb0970ce17a6987d0bb28cf34841bc638b710e20e3fc3285f05f0ab1cc3d0a23385b90f0c4204439ee1548d8798c321638c658e920a464758c711946c32cf71ea1627390325c464a30d304b9567d8a30d32ec31cc31c618e8d821d1f18e8587c8b21ea1328f87a95a588588d321e3ec51996459fa081a026a87390329439c7d8ef05d3ad0510545441416cf91c635c475011d61e87c8fa14a3148285d0a51f431c43d1d1d61e9c20ee146629d23cc1aa3ec828de1d24b84b95e1dc81a1a22a414698a50f91743e8ff1e63acd10d120a294434e12b44744749b0ba3ac748d31fe18640cad04d15a4745921a3ccf508c9a613e708650d340405cf90a51f227c7591f1862b4591fe3a447c6f1e67e9820290a32bcbf0af0542fc3d0bf14417e6f8e31aa8c82d8d122a31c608af41446c85839a0e2391d09f11628c5787f19422c43cc114631c8c9050ee216578de136414908a51052b46a83f9ea1467e8498f52323f48b0b121c5b84387723c41c7c90118a579a60932ec5b87309322c579562324144d87304e1265782584510218c890993ac46c16e498fe288608af3e4e70bd21a3b4559151ea39c578c72cd09)
(br 42
(k 9 23 0x629a638c490260941e8bb0b713c2dcc70b611b2ec4b8ce3dc8784ba421a62dc7f0d31d25184b9a21660ce398a31126d82945998e13e5187340c2ec09e28d051a62e88289a0e68682e8e120a4349707340c4348185ba0a43c5d91a1663e83795a60847d090892221350d0c13d4349031962f46287c8f5464579be08b15e8c87190b1e635c7492e12e7d841a0610675825d191da3a43b4af222468434889be55833ce311937c8985791a3a50f11111a294748ed1f23282ecaf12e7383f8973841fc5591907f23413c4690b31c20c63a0628d210d70ed4650905b8fe28c4b9a615e162698c707f2ec2bc974140f48c9051766088289711a8d9fa0e10be34c0d21213e34c47892344196448cf16224c1cc498eb43c6704f89331c6b8f740c16c479be11a7e819cd316e27c7f8df22e35c7b8fd46c16e2f80e4d32428784651b1ee3ac8890f20a249091fc46c08a3990b22216c7a8eb192464868fd0fe2485f2ec3d42164185898614c8192137c194468ef0a27588191f33c2acd70c936c43ce10c911a2fc7da024583848b23635c6991f0b310441831212484970c711e1fc034190b63ac6f8b32bc1fc1fc7b07f194379210ce0ce7d82246743c3e9821362268289721e384418708af21a3f4459563ec6486f8f34643ac7e87320a2bc6931515)
(br 36
(k 9 22 0x3985b20213c8c9030eb2ac828e70bf1ce16d1b05b16e16e558b120646cd304143c40c2f4818f51964448b25c31c7387691625c878fe07f1cc458e715611e22c4488734c1a42b8398fe21c3e85f45413e4985f11223c588870d63d4739112ecf708f8e62c48187d106164659112bc24238c6d9be3ac4850b1d208a898f305b08307a759fa21644c970df0bf1364647307310516c8d1d220c6988e8af20e45c970e90e61fc8e8f52325d8164af39c5b86f8e71a62bc4b98a8d82fc7f1a639c339ee1fa4848c8d30d319c8288d9210ce46a2a2422bd0305291f46c6d8eb20631c79828a162bc7d07b08d19c3a9170fa2bd0f3042ac4990b2ac8c8af12e3b84991e0e6458498b240c1dc339120ee2bc4b8a320631834c498e62324588294625c7b05b0ba1944486337c234328af11228c319ee0e61123382c8894543b48b15e25c870671011a23990b43c1a63984f22240c3d4df10530419d2100f52134c6d8ed22c26caf0e928c750af11e1e6568bb18e1de2acf707337c878ed21a13236cc91ac34c828af0d615a4b8578b70ce878773ac1ec4144690d17e1342c8eb16211e2e8e60f51cc973f42ec75880a26216288899a21b644cab02e94a1cd1b1f41cc1cc4da422065789739d09)
(k 9 25 0x14c7320415c1c6588e63e8378820fa3185886f0fa18e338731640643e91321e0c4408188b22883e8591023584587315e34d1b05940c0d63ec592163ac5f05f0459be378f90a24487b84320638c1ccaf1a62dc8891b1f22e8438811a240c0e4464991f23986b1132063f8ca11a414638af08c8f515e444739be4b8224df43c8da120bf1a64648b02f8ce1564591920a5d833a2a1ce8d82f88b1561fc730e708d19c848d321646cc720690828c829d60e73ac829194842d88b0b71fc11a6f95e1ea3acc711d1d6698970674542ed130730a216c898651111264683f87346416d050de1461fc6f8cb0e67d8399ce2428583e5111964b83f87345cf707320a23439c398832bc19cd31f615e8a85b08d22c20ca340c3ec6d84ba163ac6983d10b07a0b6279461f642c32916112338112908ce16c2248b37c25c414a31ce89816c971de22cfd0670ca2348285b1ce2bd030cb09a1e68890b0212168183389e1a236c7485b09a518749260ce7a82d95e1be4ba2a878278db1fc688ea23a5b8e321e23a1285b9fa0ea43c718b61f63443d0e11b638c8b08b16e38c970d11964444f8e91b63d4df0973e41fc5184f12e3f47c95e12e15e3783f8b20de5185d43425c6384b9164541745189715e27a2e12e19418c8b0651648e83188b1d40c45d1fa0fe5784b9460f52103715e12e1642e8748ca278310f910c39c458fe3cc0f6329170ba1fcfd0e328cbb0752024147c88e94a13e224f50752b4868908bf1d6458718719167e8e614a31c5684195e27c3eca340c126758e30eb3148a8db1d23ccb346cc1))))))))))
(br 70
(br 102
(br 137
(k 7 16 0xae6d8cf19ce929c7b93614e4b89093212e8585791f21e25ce70fd0fa0fa4796222a2643e91f0ce3a4b70bb1627f88888f0d641c224990811a23c48a8fa4049f11d09743c8088b17636c7f86788f1824f829c5ba1e4444b8e724c4c98a1d20a632c2c95e1625b8478b71aa5387b9324042ec22ceb27d1706293e1365b8993cc42c7591b2222ec31c8b8b72046587591621e7486e8ed0b743d1d1053ccb309b12e264fb)
(br 139
(k 8 24 0x18e718791de33c7d8c71e241c578d325c848f22041291f2022bc248658b72c41e4d1176304788e60e62bd030790b31322c44da1e2bc81857899124f707192e1f624a421764842dc4f89b1cc25c5589b22a2ec1f92117a1a481a1e2789091615647c908b711631c598b113625c6d04c8ee0fc298b70791668884f95e1b6478748b724c7f1071e62c44b8a70b12acd90b71662c44785988b29c25ccb0f324c7d9fa1e62dc43c4593e2c42ec8388f29c559d602f25c278b709716e4d89f09f1b44c826c532bd1b08b0db2bc38ca71a61fa4445b91f25c818888b71fa498f305d264c9)
(k 9 21 0x8593e4c89715e2163d45f8d734c498ab16e12140c2c4fd39c35c2ad033ac21c538b71ce6d87e8d909f1b4759e60d740c748b71ce3ccc70af11e24c4d8971567d82c4fd1aa3a44f90b1e6778808b30b726c748d923a2bc35c93097166305190993ec558d52227b842c4594e2dc698b32422ec4788193e7f82ac3d1fe39c388f341c24c33cab13e15624c4f92e15642c4986d1053645b1012dc25d0708b0ef20e4b86d09721c5ba422427f84449f23a2cc588993f42ac369e613e13e9084b9620ea559d615e27c2ccb708b36c9084f97613e26c7909f20a4b8f331d1b09309b2dc2dcaf11b19634c718e91aa1bc43966264538499b20e32cd1505d94e4543acb7166484808db3fc0e24c87b95e1da5392139c38c5991d08f2ec4d8cb12615e6d84986b1c636d1b27c1b440c9f1b60da628d520a4548088d9ee18a4087b881126344f916e2ccab0b116e0bd2dc9b1660f24f83c8b729c39c718f50e310c3c92e0b613c2a86d1561e51b42c23a454790ab1265b8990b71b424cb33cd0f09311e26c29ce71071aa558498b30fc3e425ce732c26c538e737c1da24c6499e8d81cd192642cc539ea15e29c598de1ce1dc6886318e22c5990321c2ac4b89924229c4d86f1162cc63a22136132658ab11e3ac8d93e12146cb70c708b09346c2a93e3643aca71f6404ff09b13e2ac0b83516e29c29c7111b2650b1090d31fc27c730cb40c27c4d9821033047c8d91c657857a361322dc8b36c2ac7e91516e2647c9031361565883c96607943c933cd1f)))
(br 96
(br 54
(k 7 21 0x194d915e37427ce11111c2558f9216404c503acab3145b91f0ab384859da09b43c3510f114194551111f242c598ea44c2cc5791e0ea4c822e5d9112125585793643c819aa0ab1d44c8af4742643cc9b13e15469a1a23a44478865a424241cc5d8f11da73876a06434a511d06527c5b8991663fcfd)
(br 144
(k 8 17 0x38c0927b8e613e1cc498eb13c1287598e1543ac3a4414551cc790278771e43dc5718e1942a8d945424c3aca519647c898b713e2cc4c9111fc2b4498619362dc2dc4594a27c47c9919c2ac4d8931ce1164fa1e0ea354758e721e414af10d45511314528d52ec33877842222739051f21262951d08b12c39c9f0a540424cad25c0f22b50521a15426c8b1260aa4f8499fa0fa22c7da2a0ce22c3c94a2224c83d8e920257a0613636c22cad21627c7384092e2645783ac8b44430c579c613e3a84f96e1367f84f9660b725c5289943cdf)
(k 9 22 0x1051d45b89320e8d91723a22c730ce1023e4af0df16e24c598ab05b1262789904147307a2d86e094339ee2361d46888da122cc6990d0af22c7c8f72ec46c8487711722c4f8ef0db07a1550d0df364491091a63e46883b4d113e3bc7c90546c6c8408b71f218c3b9ee1a65992e1163bc3b82d99612e848249ce2bc0dd1b3c425c778f907927c434af0ce1f6458b30928a82a88f88a95a4342b51d20a0624349f3644c8f90d90ea1b23ec788d11ba3548b1f28d8af40c2b42b48b08b1cc22cd32123dc4b8b70d32cc4c87495e13e0d12b48b0973e422cb30932dc4c84090d2bd1b3f42266f8fb0b30fb2acf711532c3dc7d8973f46d8474ad1132946f89916669836d1f3c40ee568b313e2045b84999e22e3e45991622e5287e88e92686a361f22ecaf1fc41437d131fe39c32c778ff3c46d834c8b1967e8839f63cc1fc27cd91262bd091090fe8b85689f0d623a49a061092b44989b0f27b84347f1263642b4af09340c37c4b8870ed27c7f8f23cc2b4818df20c1f24b8d92064545788b0a28ea3610518a1549f0ea13233846c9f1b634c931f623a40c3a95e1da2047f9191b656a3e63846c2288107a3c88d89e0a62cc718812bc21a5789f40c7b8818a515e7e8434674241f2579111fe45c598ab09e2b4528fe2121dc47c6a90522e3e51b1963f4294689ce0aa818e60a53f4818750358ce1fd091ee5d9d612e27c598db0718c325c598db0aa888889164342cc4d8f31963e46d8ab13e8f82d8cb1023c8858b722e20a528b3132348528793642ec528ab16622a458db24c27c558f913219ce70bb1162ac4ca061d21262dd1512e4148089f10e3e425cb32bd0f)))
(br 54
(br 133
(k 6 9 0x5da42558559d61163c8b10bb2645ba2e484898b121e4b8478eb0b117e4b8793f426cdf04788b2ac7e87321a2c4d9)
(k 9 25 0x1210ce3dc75976888484bb17a34ccb07f4244443ad090ce1de2d86910917a2a85e9a64b86a8484bb1ee8891d0f12f416e8885b0d24b91606b0b61a48c9163b47b825c312328498e24221278875916212638678c31964b845c7f91b2f4d31dc48427c8b14e14e848d316606b14e8b92e1764c9ea3dd210f6474658dd1aa1ba3390718e1766f8550451cc2050909b34c17c7f06591b2ec29c558b12267887322c156908df1e22dc32c9f25d1f08f9a631c22cf508da425d85b8f50b72f4970bd1ea6f8798b72362d88485d0e22dc770ed1fe658758a514e2ac44c971be1e2589010973dd111e41cc3490d1d20d2264eb05b8cb47cc70e90e932c22c872422d835ceb0b731c7706b86931c5591b1ee888528e9162484f10eb0d234c558478ee2947f08997a32c9087f14a27cdf07323222cf50cb0ee3a46f845a3e4447a8f71e422e478659111c427c8793222e838b725d1503d48e8618ab19e264672365d9171d23c42aa4214a8484d8e60ce8784f8a545433c19d0f2363548886da424585d8d31e41da3c87889913630c559161ae4f9091be7585891510927c3c4a531d0303c84f4846d86b10e2fc7f913097424798e90ce13225cf707b8bb25d0f1210f28185d9be1b64847309f12e294c739c25c5883f8c71764544b94e14e43d1311723c2c52107916e2ec3f8972941e425ccb1764f8248f916e2224ca367e87386290317a34c84a2e1c23d4db0c52ac1ec439131ce2acd511103511e8ba2a1b645d0d0e122a46c7d8848493dc8187f3b441c8b86da361028999e13e29c738bb1627e835cf91da3d47396e08f45c4f8e322639c6d8ef31caf06a8dd26c2426290f10323a6385527c10e618f306b45c3ccdb19e5387588c902898b1038a2237423c5d9aa5587a8f311b23c6b88b83f4744386193e45432cab1fa1d23c47d8e122e6794a14e294579ce0be13e2944923e44c8d8331ea11b21c7089b176878753b4d9))
(br 60
(br 120
(k 8 21 0x2b5210b62942a8d91132bc81830cbb0ef21a2f4678ce1b25782bce929c490628a740c5f02c95e13e3391b09e718b70af14e1dc4f9be3dc12419c7542432c4f9fa06193e7591b1be2bc1ecbd0bd18c3645d8ee0f67ea2a11e41c6589b19e1c65587b07118c32cc316e4b86586592e30c5289b15636d0f056a2e0f637c2994e32c32c9710d1a26b87996e41c8b03d8cb25c25c8b11e1125585594e24225cf716e37cd308f94e11e29c829d633c33cb10ad25c2bd0710d14e5281250d15a4d8658ff1e63a4c50b114a2b4d311f15e3dcb70f73bcc7)
(br 138
(k 8 17 0x30c6497632c25c3f9aa0922dcf70ef12e3accf0eb35c25c7b9c2324838d511e0cc3a8ad2ec384718fe9083da1e3a40923548d9d61ec388ad212458fd0a70fe19e528fb21e1c24f8b30cb26cdf1111aa37c478ad0ef41c658748ed1de2c47f16e578588ef10e2942226b93e13e2282f92e08a5384d87093e83822a2e20e35c8b85f1dc1cc5589343417e2f9026c88f8bd2260be408ff15a1023182491615637cef0ad0c622c3ba2e1ea598408ef1663550f0b314e24cfd0b32dcd3)
(k 9 24 0xb313e2b41eca70e915a2dc838ff1ce3d4374749071fe1ce398fb1ea6384f8a53f418e8187f2227784d9aa90837c5991d12627c37cad1f67e9160d33bc8192e18e27c4989b1561cc4b8b721e4044590b46c2b4528fb1ce41440c5689f192464748fd166908ed05992e8d82dc9706415827cdf0f43d4828ed13c6d90f1a67582049b0a6758cf22c7786f8c624c2d87f1031fa3986b96611627c778b338c5586f8fd3ec3ac408931da16c3f87d9fa3bd1b08132c206759b60439161f5031aa9081eceb19e1ccc70590f62c44d91f1da29c59a1e5782c45b92e26c46c731be11e25c659011a6568ab0bd3acf703d5071c29091121a2226e86e8752b479826c24a0642c7b8250fe6a8908491aa0927d8f71e63d433d031fe14a3147f0f68d86a9da0ea6f976077926126738f534c27c34ca514e7e85287a48410e2ac5391d34c2483707a819112363b419c12633a061ba5f8b306717e24c818551cc26c598930f41cd1731c14a13c551be7b84987b16236c7d9010c52ac3ed110df10718e7e9011f640c8b1fc2ac4f8a714a444eb0d31ce3ec7a8ef1da1122c4539d63dc9704d15a39c1885b08b1dc498f50ad14a3d84991e18e154f304f9ea6f82ccd514a3d42aa225da121da3ec2ad0908ea42424295110eb23c27c4d87b41c2b43d216111424550c732c7984849f1a21544090d46cbb10506e27c1e88b15e434638bd1cc14a2489b0567b827c7343c0f4529fa0ff2325291d09b2c43ac7a8dd1ce5687fa3e10e294ab08f9e63f4388ad0e733ca740c3d4568a510541c6288f9aa14a186888d50f52b485a423dc9708715e2244789b1f627c528538a52168784f8ad374df07f14a25c8388e8db2b424caf2363dc8782c87f15e24c228770f4798539fa1fa2ec7345cd9)))
(br 42
(br 120
(k 8 21 0x27c638e71ea1cc798fd2020ac858430ce639111ea0ce398e719e2228d90109f47c859d618e2f47a8e74240cb19c8d91f1366fa1e10629d0304189b31cf70670fa6c888889a2a3dc8783b89f1b63451b20639c7a9760cf18c8a85d8ef1647b9031131dc4f95e1152b47e9110321147f8fb2062065284f9ea15a2650b0b13e48b0828b13ac898659be2bc5d82e8b130c2988285d1f62c4e30730fe7b92e11e2945389b2162ac1cc3f8f52ec39c678e120a4b8538bb40cd3)
(k 9 27 0x29473414748310262fc6d91304a1245890b2026984f06e4848883d09309a4443b8bd1fc48433a060a713e8184991f1fc2c4888f91a22946e9760e67a98e0fe2644d8ab14a42c818529767b8398f50ce0fe5d90b12140c3b8e721e0f51cd1b3ac062638bd23e1dc26d0321634c739be0f62ac3b91f19e4347a8b711339c2ecf70e316e8582f8f92f4970898fb2164348b07a0a743c838650ea35452a063b47b82b51323e3dc8783d2bc829091a612629c4f8d71ee424568f307a2ec5798e10710633a3614a1da8d905216399b211f3dc8988b15e08f1327b84f2ec1250510b10b35c3d0d72362587f91b0c913c6707fa2647c591111c21447503f89e104889062364f816c410a2444ad0c316e324769051c22ac3650b2c41ba1326a8e13246c8ad1de27d210d519241446cf914a38425d110ad19e3783f9fe11e294b740422c5386719623c838f706190b1ccd30691961764991f1fc6c84f8bb1163a47f8cb31c3d44996e16e57a1e1031cc1bc8b0b637c11e588b31c22b4c70a73642b51b3cd1504189f16e24c3d8b107a13c5d95e42c23c4983d09e7b90f0bb3646883b85290f15e3ec8589f1326f8538f31623544c8a540c8b21234c22c5888f07a24c5289f132414278af12140c8498e0ce8d85e8cb07a13c4989f13229427d051fc354464bb13e3bc6e8fb20a07c484d30d313c17d0f2061662643bd2114a32c4f9be46c1623a48b19c32419cb12223844f8bb0c915a2c47d916638408b1365151010190cc698492121ba3ec411ce14e2e8599091ac1dc3587b2c41250525cfd))
(br 36
(k 9 24 0xf85f8fe13c8391d1ba0d235c5b88323216e5f9be10e2c48b92e3ec8b20a43c2ec4984594a2dc5889910517a4ba3612e15a29c8b16246c6390521e0a22c4808e91ccd303f8931f62ecad0e7294f70711c216427d011963bc868f91032c46a95e0a51624590521e13e578f70a714a43c7b98e8880e22c4498fb1ce464c721a3390121e15a6f85785696215a388c72323b4558e61191626386a9191fa5d83d0672b41ccab48419c1f82921a46c2b42511b4841e8499211b65d88a9be12647c758b73f41c458829222639161a622c7785888914e75839c2f44c7d88f8930d31dd1b0908f6226838ad1aa2c50308b0ee27cdf1110b11bc3d8b712639cbd25d090459ba41c41c5587e9ba33c84821c538d722c3b89f19c19c8991f1ce4148b84f0dc19c250ab14a414738b681819c4fa4235c8082b1be7583d01ea4750321a458591de1dc758ce0f4d322222d0323e44c758250662fc3bc871624144f87597a06922cdf25c19c2c4774543146a8a51ea4347e9ee43c2ec27c3b8ef1b633c82a422f4128779a637c7e8eb21e21a2d83d22a3b51b0538b115a2941ec4f19c4583d1fa11922cdf31c1164450322608422d0120a2c43747d91920a3f46f8eb12e1890f09f15a20655887962338fe0e337c44ceb1ce13c779171ee43c8d95e6c81643b92e0f437d1505289b1560941e91516e29cd30b69090f09f14a3f8c7044d0d25c7c83d42440c12e908661fc33c46c9f17426c398971de8287f8cf1e6588ce07f2b41fcab16e26cf70770c61de718a701316446c898fb11e3647f0771ea818f72bc0668087a9b643420840c559d221a898fd3cc6b83fa3a0ea164799620972c4f90f917a194628f514a1fcf722cf1)
(br 30
(k 8 17 0x15a2947f1ea0fe5d90f07346c35437ca51662645891620a4447a8718b74848791b31c34d0309f206354af1010b32c41ac589a62bc1f2434df1c2458528b12ec22c5882197a87857a0631c971111c240c759011a60fe3ec3ecc72162c5210670f93dc19c332ec4ba2a0be1be0fc42c7b8fb17c970af43c8d8878df20601c0e8331d65d8558ea22225d210a50ab15a7187515e3f9b2020c4d9ee8a98e14a4590335c8391719e47c8687a8c51172dc529161f28183b8bd0b23bd150af23e2f4869031a21acc73ac31c4c89b13e2ac1285b2063981968a8f519c819091165d8768568ab1f68a91700a0751627586a132828c52062947f0af36422c2ec9f162264558d943c37c5d89f13613c7590f23620e2241a8cf14a3382dcad19e26c4f98e13227c4d8ab0fe398d9484f1)
(k 9 26 0x5288f10529c4fa2a3ec1867b888a1e2dc6392e36c6f87c82dceb0263dc9734c1963397606b1862b4398ab19c80853a1e0ce1f25689e1be698b74841862c48a98e34c6d8860bb01206a120ad3ac6388b8ff19e32cb111343c6d9161c622a5da36156236568a51f63f8af04f88b91517c17cc706e15a2787524207519cbb21e81817c3a90f22a819d60593ac7d865a260b2588339023f844479a0620e2b4798cf19c8587b1aa15a29c798ab1c443c1a8d52161c4759a631c8b05886795a1165589b40c638fd3dc454af04995e1ac2e8fd1be1762944f8ab12633849a2a09321a458b68d82945b1aa10c9087885692e26c5590f3dc699150964b8f31113dc568e920e27c8b8d50564244243ec749161b8658e91e641c848d310c47422d1f1563ec88855a321028989f19c22c6a8a50868791505889f1362b4798cb454c703ecc719c718d520243d2140c222068718ce4844f84322a424eb0408768ea43d031be1ccbb0f712e5782ac568a51fa4583a88b0ff24c4f8a515633a3612822614e29456a063ecc719c38c4f1093ac2c4bb06fa1245c7f0d51cc10e29c7891518e7184f12e6987e8a512e1fa5d87b20e18a2951109720e35c5d90b1be568569aa156222529071628787d9130e26385382b34c8b0a50e619c4b9ee1c68d8af0c4d9))))))))
(br 62
(br 102
(br 143
(k 8 22 0xff06229c694848597a242108710690ca1e4289aa14e608849211d21c4990519561a4ed0eb19e3b4288713242b42b49914642c558ff2042322a8750390968a83aa1211427c650450e662821cab354b109f1162240e4931327882c493116212478991fe688478569261e24848d93211257a0a162354408768ad2ad0108f0b11aa518ab06d2364c8459ee1aa7583c8759164845193e1d624c4587911e27d1509313235c5b8db11e29d0f4442ac264f30409ce7585b1160ab444d119e1c63aced0559da8d82649f1ce2accb12122224c798ab35445c4ca164b84583994e20c5786588b08b20c638af27c3ccab3e427c498cb16e16e6e8758ef2263b48f10b28c8284f8b725c116478ab1ee32c5b8a32068b82ac7f344b3)
(br 141
(k 7 15 0x34c5684587595a498c71121d63bc8285f8e722e259071fe374a30a32dcb10d62ec3bc931ee374678f90f92ac7195e11223c8889309311241c5188322c718e929c0ce518539170da4391306717a32c7b8c93ac40cfd0b131c9082490f2bc990358c537c538838ad45c44d010813bc3dc809a238c7692e1262b4838f90a3196478ab08720a19c898f715e4c9e215e25c899052323dc28ced242394688df14e2acb3)
(k 9 21 0x2b441c992161ce518a71262ccc712e4442f42c4859ce4048a845a22364df0991de31caf1210e541c848fb1ce38c39c838a74642c51502fa0e2bc5990b444799762223e47984489915628cb111138c25d0b2026983389314e32c4b8829ae484798909ce1ce132888cb1b28384c8fb1262ac378bf19e37c77a1a132859d608315e458890b31d6498f913242c908d311e454ff08319658857a163ec798eb1c64c84f88f09f132578719ce568759661aa2f4578859ce3145b8e91e6519ce3145b8f31f242c728db10e13e2c4a3166558759111462ec638d315e2cc2f4fb29c444338bd15e32c970db16233c3cd151664985e89315e2dc598db1e6768568931de314858f310e224d943c2645790b10e2ac24c8b0992245987590b17e2cc558bb27c7d8ff3dc4445690b23215e27c759321f24484c96e1621624f90615e4384f9162cd0308b0891fa5390f0ab454225190ab4844844496e1124145690210d43c43c1f1e22fc558e727c6e87d8471051622d8bf04b1e4558d31fe3748f0d72121be3ec5f94e41c424e711534c34cb707f3fc2bcdd0673cc990ad3643cc838b720a39c3f47709e34c458ef25c2ac2c49312e5984c89f3dd130ab1321ee4b8890a7132224bb0b122c2c4af0448af43ca306093227c458972226f817c47912638658e32262ec7d8db18e828448990df25c37ca341c2244b87b9326984590124214e5689f13209642c7192e16255a2a15a27c558e513217c24c578e31ce4b888a0e6481cc993742ac3989911525cf90ad0ff265031210931025684593e2ac539d607e2dc478a32cd17)))
(br 114
(k 9 24 0x4c84c8db414fb1c23b47c9051661f66d8e318a325190f71f68683ad191f238d091191ce24c758a71963bc8482fc419ee908c51f67985e8fb474294438891262648e8f318a8a82b4f90f24244650502d2cc1ce51a3a818448a308b2cc578ab14e24cff0ab0d329c224a311624c4b8758832640787589943426437053a324547312116e22a519ae0be1766ba3a13225c399f21b2484ff41c22c518b31211465683c47394622c9f0a347430c4c8ed2424b84f91937c37c7695e15e7fa1615a25c448871162ac09c4594e2cc41c538cb27c27cef1b28781cc9f0b31fc7484595a2ac294c10df29c27caf07f90722c578f324c294539a605b2bc1d47f0af1243386d0af3047c9321162f422cf315630c8e88ea1e08a7c8e711d414114e31664b84b89f09224c7944c1fc1a4709461462264f88b09f1464194a0d11764fa3a15a364618a313e3245e87721a39c3d8c510d4749092e1fe2fc628ef0fe1dc8795615a28caf10f15e25ca70fb2dc22c418e715e6d8908fb07b996518a70a342c28cbb1b61fc9945c294558891320ea0fe39c829062244394614a38c7790b1da43c9716e10e1fc4b8930a339c5d94e12629c388d91fe59a3618e304398a30a722c22c810871fc29c34c6491628c7694a08b2051d0d305128c6092124c22c29cf910228c348e12b421e5396e0e630439c7894614629c899761c65b9320fe4544583f9d61d63c8459122947c87598e4f85389314a17a28c439021d66481545f26417c408d118243cd511d2dc3c48490114e2f4ed05f192204324e34149711d15a28c7e8cb19227c4b8eb182146768b71f25783f5190a30a725c650970a425c329920e246c5b8f21fa828688c10f26e8f92cd1f)
(br 96
(br 143
(k 8 19 0x459071da1da438879320ee4988e91e20e2fc9703a8673b4788d72024484488b1461b4e30970ea688598b7434364708cf1b6425190a7093116558c30a721c36caf0a32dc22ce10bb146598539172643b43cc810b71a44c92e42cdd0ab166102114971c20d42a87488b1944c87988b16e43ca73f438c21c28a3a264224458e31a2348750591144747b08f13270834a1a8a81cc993e40ee3c8459e242c6d90d03d9fa47486a323ec618909a223a30c498618b68a81e47f1941e2358733b4a504f0ca29c638751023e46d8538873b48e8708f6222698e908703e22c1387b45430c19887434ad12111528c3747f12e20c3383fca314a43c4b8510dc29c5191512625c7b9ae156375130ef1461665b8f21263741e48f3acd5)
(k 9 24 0xea22c7b85f3cc3ccf90f71263f46c9862cc464459de23a444e30a51266d8639f614a7584c88894a474578b340c2645584c9112942b4638f322c264a705f1ae30c7192e0ce1e4891ba8384082e867264458db1d210e465211032243ac8f3fc1ee4c8e70ea25c4642e88e9d2529211661466a8dd42c1d4408ab0993b4438930f737428cc50dd3546d8e916e8786589314e3f44585591e22a464478f123a52815ca509329c8a95a14e3b44c95e1f23bc344778f921e4592e1da598579ba898ef1663eced1a64543bcd517e1da81851a121da2bcd90af36c25c6a919344315010a715e7c87c9e217e26453a1a2320ca709112124047990d484116558e11aa1f25b8b312110e3dc9910d17e39ca73f41e6404831760e685843a3a23a7888e8f20ee465112940b32647522638424c5997642c37c439211ce28c7ba3a13229c788a3216878db0a33ccdd049a3a3e4458ff1e274839ca71da1fa3b48e94a1da2949709710e44c53a223e4294768f923c708eb1f656a360812ac4343987f2647c82889925c25c8d9661b23b4af0990652bcfd0e729c464384790fd2fc384a32021fe769150e310146c8190e43440c22d1944c24c7390336c1e44985d20240cf129411e20ca53a428c454ab0750fe1549308b106474a50a51da4785292e3e4ad09914e2365983a883176558e937428c5584594a2644847935517))
(br 60
(br 143
(k 8 19 0x14e2124f976248418ab09727ce303bcbb25c448a711e2f8498258931c60be5592e758b705f16e598fb176454e91963744547111723c25d030bb4247e8528ff3645b91618a3ac5d82485f2222dcd51e239c1d65e874a2e354e30e308b3acd728c35c4b8870ed1948a88b94e20a5b95e10722c758d71263dc3c4618af25c53a1e14e28c5b8ad0a50a31dc8b0ad23c32c8588b25c224478771162b47e95616e2b452a266984f844897116384a50970c62a8b1003096348c51fe0cf294828ff21c18c5289f2dc28c4ba1608f464838b124cc708a93e28c2283f9aa1543284989f25c1948a9563fcd1)
(k 9 21 0x1e67b91921a1e66f8b31b624222c868f73ac294458459d624c598cf11e7f8be4846f8fd05f3ac2488c9161267b8909e6434ef0ff11628c758970ef1fe5d82f9ce116798b31ee888448768b712e4144f94a2cc5788308b1b633c6e90e24d030ad1fe20c8183f93e1192948b03594a8e8529561fe5389738c3f4518b71ae37c7482f88b3ac3bce31660ad16e528dd40c38c818dd1d28e8498db1167f8769e68a8448888bd21c4788b1b240cfb08f08b2b45185291236c71845a0611e3f85190320c174931031d622c971f68386c8ad1a62cc5789f12e3a47182c4fd2ac32cf31b615a818fb43c25c5287f16e2ac598ff0c929c3bd2106591627c5589314e5d84583b48b294d907793e2b4538ab3f42b4498a715625d0f0a7162374af1ee11e0ff22ca534d1308708f2b43288308722c6a87590f24c41c971ba3150b08b0b328c15a4596223c6d8af05291636c930519764b8798569162ec7e94e1262cc6e8971b63585889308b2941bc9714e75822cb114e3647b89712612679a1a1da2bc7b9011d23c47595608b2944b8491260ad0f4ab0b32dc7ba2615615e5185192620e4ba1614a222518893ed170a50fe1ce5388f0a7156758459261de3dc444ad0bb40c5392e1c644c779011d23b46595e1fe45c2bce320e39c22cef0ef2ec7b9460a524cd908b15a38c2484848b1c2528e931c3f47f8db03a0cc6c90320a4047b8e32cc41c5289714e28c7b96e08f22c7b8c71be2ac4b8e943d1b))
(br 54
(k 9 21 0x2f50b464d50f72949711f236769031211fc17c7b95e0fe25c528d11f6354df0eb28c3aced464878849922128b85ea3e23e748d11c2638648f92021f2578d1097354708eb14656842c528711de32488a424647097614e3248089711e3bc7c8848c92f4688e134c29c4f9090b70be5785d94a1561da578d31f64587094621644c9092e6287485296215e76851a421da8c86a9a21d24842eca50a3355110651aa29469a0216212e5e9131d2484f90f30af37c738e31d2568e14741fc264af13e22c528a31c23ac768568b11a2384c743421c4848b18e34c8190b2261024b9090af2648b9ba1a20e6848770d20e67391124213e5d8758731fc8183f8ce1321765688f2bc15e638bb1863ec758f30e33dc6a94618e17632c889ee40c3f8338aa23e25d0943c264538a521218475a3622621c21cf717e3a429cb12061846285894a699fa0fb3dc2b48b0fe46c1442d82da3e1a447c830ca1bc22c971f66382b51911f374329d612e3ec758dd44431c6e8a540c40c4b87b0ce13419c5b0d20ce3b84323628c7b9be15625c444a511e2b437c4794e1ba819a613214e6e8ab0ce27c628ad2021326995e8a8228ed02294e27c6508f1da2a88d9fa19220e8895a11627c27c8911325c4798a11b4744c8ed0ed22c478e11fa09222d0d07f1467394a11e1fc458b10fd27c16245a224851509940cf108b10e2dc4484595a17e36c454759092b49091e46c294b116611e20caf1aa374d9)
(br 48
(k 9 22 0x22cbb0ce196458809a6454fb08b3cc4b8af0e708b3bc28cfb31c34c799ee1e63bc7d9b61463dc4489738c28c698af0fb22c454f70fb224798478fb4044b90d3ac22429cbb18e14a458459261168a8ab15e7f85289f0a524c338529a615a5781c90e1e64648a84315e4b88340c23c23c670f71761fc9f0a534c39ca709f20c3c48b10325d070ff03718e1283d01a37c0f851862212398971ee15a28c8e8fd2421dc8b097154194af42c15a458d315e22422c578f324c5d841c7d95a478658af12655a1e15a21222c930ad14e578738f11be2ec9f06589322c22c7f087364a50ad0a73f41be4594a3148a8f71ba4ba2605d95a5791514a0af27c5288322c224459a61962bcab0a315e53838c8b0ee3ec818d90ad2bc6d8fe07722c5792e08b29451851a061163481fca539c27cd931c17e4f9ee8b8478528b31568a8a709748431c931b20754545b87f14e3b4688b32161d6719460922dc6c8d321e38cfd0931127884989704b9ba5e8650e328c648528498d2788cb077126908498b720e45c7b8ff22a7e9161262023f8e31061be4586492e398588dd16e3dc3289718a29caf46c32c4987316e166408499561265685d94e36424c6393e06e204638551aa314339461b21cc4f9060ce1fc5b85b9b20ce5190e18e18e538ab11b28c17cad0fd43c7b9131d60fd194bb0ad17690853a1a0ca3c46498a0e32ac7894a0e22dc5190b3748b0e912614e5686e8ab28c5b8d92bc3cc3acfd0b715a898e306740c57845a1614e8d86490d14a4146a8b718a2b5210b71b228c75a2a21638c818f120a364c725d1f)
(br 42
(k 9 22 0xce2bc32caf264448933c46983ec7f16c2bcd9056901454788931cc2c4568788ff3ac6c90b15623e5791622a47c970ff28c18e338d31ba2b4222338ad1163cc4ba2a2bc6c8a348434c498af05e9e23e4738ef25c6ca260933ac0344f916264698458af1a6248458af25c51a2e11515e314f122615e8c86521a1466c8738af1b228cad09914e314c911935428cdd37c1cc2bc2c48b0af16c2bcd91a616227cbb0af23e36c498e60ce27a2a1b2374df0e916244c829210ab226339e214e23c4c92113e34c278fe28d0f09f0ad3c4578ab0d524c6c8ff09944c518dd11515e3644f8a347cf70b310d22c568af1e21d64fa0612610f24cf108f484638909b228c2b4830f10e64c85b92e8d83f8730ed27c1fca315a29c28c6391517619c3f82893e374890a715a2ac7891e1ae1567585689631c518ed2643247691b04b2f4718409aa31409225a3e1f22b45ba2616e6e92e849d625c788670eb22c25c45a3e1163dc4b8fe216464838bb28c6c84b87f10230cd30af20a30c22c9731c2650311f14670828c4b42447c40c9f14629c7d91935c1fc618539ae1a66aa1e0c322c2c4eb12e35d15057a3e42c4c8a30ab22d2109311642c879fe15a2ac5888310212e44857849265130971461063248b1ba3c41250904fa3e2c4af0971168aa2e18644c7b8f11fe3ac8184c8ad12e638d946cfd)
(br 36
(k 9 24 0x7344c699190e7202288bf20a20a0448fa221d63892e13e1b66981a0e67b8250970a21c47b87a1be20239a2a17619c5b1010e627c888712bc0e2889051ba43425c511d25184587115a6386983589747c6a84995a1be8c882a26688374bb23e3dc22d0b06b44c22d030f91de3cc8192e10134c869051ee3cc4982507a16c414733ac2b43590531c47c7148423c4583488a8a223c438e128c4185187f15a4984593e2063ac3ac45a2e32c8387585147c2950b25c45c28d1f2bc2b45b88344cd904f83117a47d090d93441a21cd0913c2acdb080a126384ba2640c13225d0923e2b451a420ce8aa1e04f0e6528b70d32b42b4404ab484444a71ee31c24c5392115625c5b0c514e2ac5b8ad22c2ac528994543f8af46c1c2768458459da1168a94a14a8288588b14e2bc4f97a17a8785289744c2f4698c70931946d84594a12e79852a2a5685e85699207276a0211e22c879010b228c4f98a0fe29c4c88911524c23a5292e0973ac7c90723a19c8a90517631c7b93e1464146e95e10e1a6498db14a4547095a05b2bc4b8e13b427c84a1e8f9e21a62b44f8d107a36427d0300e3c47585d8ad0e6264df0d30dc10d1448b1de32c8d8eb13e1168082110116422c658ed1867884f8e221222c6a8bf344970d113e25d0f0568a522c7f0ad1de1dc689051965784f88b07f1165284994e6384f89915e1aa458ab0ab116444a53dc1d24590f09e126398294730ee7b8d9454fd)
(k 9 22 0x22c3384591f3148186291f25c578328970a73145798e18a47c8e8df08b194d31091a62bc6f84a11f3ac328759fa1168788f88795a4b88a15612e3284f98a0d4f708b23e484718f91ee5282c48b08b47c30d211a61cc264f71091163dc9708b24c57a2a09743c7c8732121fc57a0a0a720a37c7ea1e38c3987f15e8d83f819d1d28c2d8339d607c6384f9ee20624c7ba1214a19c19cdd06523218a294f1034639161265787308b1ee28cd30568b2204698710cb2dc3d92e1032944f88f15e6f85b8671fe4247b9fa13e46d150518f7112819210f71964b8bb1a610c5790912611216d1b05fa3234c6e8af1622363887315a4585686e94a46cdf1030e64f84b8d315e1467b9d61283f83592e424438ff11212e2189311d19e2dcbf1d24b8e11fe4242c4dd1f620c8b08b0a525cd305f09718a45862a1241425d153ac1463ac529166f82f8708ed23a4587593e2b41fd090e634c6f97613e0b7034971764843398e2bc21c25c7594a2244989f15e7b821ca315e8d86215a1161cc9f1662bd0f36437c42c8b9ee23c878eb08634c1f6528b11fc3a4a303b8c528d1b0a516210c388ad1cc2c45695e0ce0ad0ea42c6289e578339760b1374529011fc3983a8c514a4585289913e2bc2948b08b45c629ee1163745691543c41439c6715e1463287c98a0e68aa367885885290e23c4b8b313e6a8194528d322c868328a51a642ce316e2cc1be4587f15e7c8848f731c2bc5b8b1146385030450b131441c6543c194d107f12e1cc58a0a2063dc8788b35424c6c90309e1fc338699c62dd150529162bcf10658b71fc8584317614a458f148421e5d8568a522c8a90346c1263148b22239c818af176454eb3f43d)))))))))
(br 60
(br 143
(k 9 23 0x772243d8c11be20c748c519a538328ab2dc224af12111922cad05791d1e2314a70752248690f21235c7b90e3ac2246187b31c6586f88b08b2b4b10c505d29c898af0b71cc29cf30eb1761fc559092261cc5b90b2b410641cad34c8f0a721e19a7687198e21221d030ed3dc378334893442ac354d91fc20ceb1092ec29c568eb1ae41c335151ea458878c730c454464d919a21c3f9ca1c219a7688b2221bc6898220e42c7695e2063dc8796e4f834c2e9aa1aa3d89f09f19c30cc114e182558559d210634c45864a123447695a13e116568e11ce658768a71027986684595a2ad1106d23a45c8583287a1743dcad1ca07a6296e4b84445687b22c1eca71560a23f822d1121c3cc811211163f4830ad0bd11618c228d5224409b214e7284391110220cc11170d920c368c50f33c440ce30c34142ed1d1033ec9708b14e116419d608719c3687f1161b24193e52839c6a92e22c85845a2222e25c6a8ed0f639c7f90b2f42951d08b2041fc358ea1ce30c858579624787f90b1ce27c830970af45c418fb13e1f6858c321c42c8891d1ee39c2a8a50ef1d4ab11d2dc10e8b90d1de31c7688b1064744790b314204439e65188d86ea163f4658cf10b35c355130ef34c334609212123f4e71070ab3f50311b1462bce311706b3b4829e21da29c559d61622f4698ab1fa7b842cbf19a314829073a419c3a47b1aa32c5191b2943f46990b1462dc539ca0b72048b8cd17622c464829a23dcf30750c11e2528769fa0ea2282c4dd13e2a8528d312e3282acd31ee3ac7897a2ec2c4518b735466a224984787f94639c79882912112558538a314a458558f325c29c9f08f1be3f41598612e28d0706f14e22c9309313e37c538f31fe2ac51a3614625c528bb06733483a2210509a628499aa3946e9822dcb3)
(br 141
(br 131
(k 6 13 0x27c6b85791e11e35c499621de3843f90516e5186d116869050b73948788f26c33c578e731423c519f613e24c0ee4da1a3eca509f12659826c81116748174498e345c858e714a2dc97)
(br 119
(k 8 24 0x14e438a311627c758f12b429cab0a72c42ac9b12e1b65286d9aa3842b4558a510221c4b89b19a22cf30a70a72b44d8971ce29428c6c8e72064fa3a16214e568fb0872947388f08b26c404ab12e8888488b14e4985189f13625c499ee0739764f8589263ec5188b3fc29c23cad24225c4d8a342c2945888488b24c7685308729c859010a51cd0f02390e26c528971c22ec474c50d671823c81097224528870cd22a4d84d88b1a429c528e33642c44d8a31d23f4529268b843849a2e3fc314ab13e36caf)
(k 9 25 0x5529c710df26c5b8788de1be758fb1e61365788f0b72fc37c5f8f52022ac5b9051f63f86f8a717e2bc478ab1f62dd19105384464708578df0de21c8487f16e539b60931025288b0fe334cf05594a22c578b711223cfd0c712e40c5b8df31414a7e9191c223c6f8b70fe314d70831020ea4f8678a32244649309b3144644d91e14a7e89739c25c558a315e37c4d83746f8eb1fa5f8e329c1b46d99e2dd0b0870a72243ac9f09f0bb474810a714613e35d1520c224cf0d715e29c4f91e14e2bc588cf22a499fe11e28c4996615630c28cad1262943b4970cd0924d84d87f0de23cfb09314a7e84f8bf2dc1025288f37cf70ad0c329c3f84594617a4387091224c4785886794e2248284394a19223c7d92e37c23ca33143d43ec748d722c8288912625c414711c2578368ad14a074199051a215a1b4cd1c63949b0a708b26c578809ae28c71a1617e14a6c8a312625c828af2dc224588a33fc2b4498a53f51707e90b16e4f8ad0cd1ca2dc889361363f83f88f1365384d94a04099a3c4bd09b304870b114a18a2945693610e23c6d90d22e1c4858c5334294ab08911e3ec8b8b318a21ca736415a4788716e31432c5693610e5298e0c21b6344869b207a6f8690b732c2946f97a484294fd07a9be15a788611b2608c722c3dc6384522e3d427ce722232c44c3f95a294970610b714e1bccd1ca1cc788970ba3142988714a4985389b1263544b8db1661165689f2bd0f)))
(br 139
(k 9 19 0x5190e1065888119a1165581bcad0f107722ca50c114a3aca30c315a26c830a313655a220a507e1dc55a2226c669127797a7d8f31c607e89826a0e2fc67856a1a18a3b92e12e1ba888771fa28c758cd1fe3048f05b88b2941744345595a4b87b14e20c29c5296220429c1ccad23cd903690d1622ac889161b22b45591e1064085690e1e24d8d22420ba434748cd26c2948317e2c43a4ad10f22a4783c4a5136538434ad25cf509b0a323c528fd0a520c2250f08f29c4083ccad1824445191918638c7d91325c2944da427381743890f0f6454a511e1da2945f94608b295070a51167e8b70b7334930b704b95a1fc8e9191f63945f92126c1741acad1823a46f85e8ad2dc7e94a18a22c4187490e1c64b8fb2ac41c2e8cd19e26c9306b11222cff40c364558a31362ec7391120624c24c6c8bd2325288c8df3d425cdd0a711e41c4b99a14a24cff2cc15435cc519a1b43c4750419d6568db0730c9224f50379d66a85388f37429c518811562f4fb0933fc22423d0b102738518a738426ce91de3b4af)
(br 137
(k 9 22 0xa513e4d8f337c6786f87f22427c6f90e24c5586286698e29c970a713e8583f91e15621c238cf08b434478df2fc22c5285d9da37c518b32426b86f87194e3f4af0909060df1d4891020924b8930d323c1b4af13e7384484494e1464788b12611e588af13e0ea5583acad25c909de1121de4d8a317e23c538ab3ec1be0d83a88a0ea1b86f9c614c1d4610753ec1d50b097136669ee23220c1d48b20a1de4487a8d519a1745f8fb26c7b89313e6886f89f11e2bc1a8450ad1542e87518a5b85887f1460fe4f8ad09f10528c53852a2a3ec62912242408518519121468a9061da3cc518d116e4985691e7f822cad1be2dc908b116626c24c5918a08b314a508f1ae4b8248b71164f84788b3a50705d1622cc568870639161e6438690832f45994a32c196598590d63d49f09b0d710e20cd913e32c5b95613e7383a84d8e72b48f0cb0ca3f43a8a50e922c3f86687514a638e518249836c8b1024146a8ed1663bc4f95e0b72b4658798ab2065290525d0f)
(br 135
(k 8 19 0x892b421cbd1b2364870874443d87f0d240c4449f29427cf507b2166583cc9f15a408889150b729c1fc5395a21c7595a41c6a8ff16e4f8e11113cc2b50b23a22241c5b966458589ce15a19e41c8b1665786d90b1a640c206569164141549f1962bc7395615a36c558b313e32c579090ad42c3dc858a734c354fb1e64787590b1c231439cc30e62ac444f31c63bc598fb0569d615a788af1a23ec72a064b8668409be2dc2e8ed1b6538ba718cb10236c5b8e720e568358ca162444768da4740d42386b1074347d81f9b6105434cb294204af0811b6628288839d6798738b71e67286c9664d834d110b72cc5587b1c636c758cf0a519a14c7290932c868fd18216e818769d21ae838789033cc93)
(k 9 24 0x8a909076a1219e24d050d3474558db11538cef0659de1568e8d516e35c708cf0af414fd1190a74548e8fd1ea798778a50e336425ccb15e35d01080a3236c7192139c3cc3ccd11de15a538799b622c3cced0f337d0d0518ad434308378569a2908e90ad4048e8c31be17e5b8558474df294fd11d242798568598a32942948713e26c47893424294568b71d62045586592e20c7985691e27c4d893454f70478d31561e2758e312e2bcef08494a3447691d16e2cc358ab1367b85287795a5d822c7b95a6d87b8eb37c27cf319a8885b8e707f07f224778810cf1de4385b92e528678f316e2bc5f8ef1be5388b11e7d88c834ca32242eca70a313e3f8b318214e4588119e1e629c3eca321c6286c85997629c3d85e8fe146484789163dc29c36c8b1462cceb0f72041046f9151c64f94a21a4548491d1da344538f716e498758f70fe28c8f3fc1d653a2a464908b713e1165e8e10bd1fc8294a14a598af0448b330c5b8f326c27ce70893dc1ce4d8ff11227c7b07714e15e4d90213627c830890830fd22c5f94a33c3ccef1ee2bc4f95609b2dc2948b23a33c6f8af15627c3fc7794e35c7b8fb232438798cf1de31c5b8d71ce394628f725c3a47e8a717e17e7984f8fe14a19cff23a2dc6b8af19e3dc9340c26c868d316620c34cad0b725c6b8fd0fe15a2cc7987523c2b44f9123ec25cc50ad16627c4b9161864145b8378c50f62dceb23a3847f8e71f636c718f328c25c4f9d21052cc28c830b225c7d8c50b10b21fc37d0d1664d8598599ee38c7d9125282c88f16610c6b8750b72322e9268382044d8b706c936438479ee5685b88f1365584589b10e538890ef05f3dc6588b18629c8c8e31f64445b8af25c23cd70c72223ac3b8bb206484434af1ee3d49f083062a424d87992e22c2b48f41c25c7b88f4741a2838d31be40c778f739c4544088714623cff10724d0b))))))
(br 82
(br 96
(k 9 24 0x2b41e8e64543fa3613e6f8f70a343c16d0b11b045c7313635c1ea363a48f0bf22639c8c93e1ce28c798d321c3cc42d0f1a6458da1c61067b8519e625c28ce70f343c6f83dc831c628c2ace70833cc28cc306b10647c4b9d215a6ba361a62ac7390f36c811190ad26c4185508b1d4498368ba7587188c89b1868d8630e61ea5183a88142c38c930253ac2fc7388712e898c210228c2e86122a30c89a0a22e1024f8830ee2b47e88b0fd2ac2e875126818438bf2421342e8289fa42c3f5190610ba3b5050fd0ba7f8689012223d43a91f10239417c4d89e1966f8f90da2363ba3a0e51741bd054341b4869b64c84f8a23988993616c484399061a61e8899862163783543d2ac08342c5119e4b81e9ce43c30c8591310282814641a0a44cd71131367f85584d85222a1e9c63cc1e617c8340c34c289053ac690479362044f86990e25c32c7e9190ee4183991939c2fc439191a6242419151563f44b82a14646c7a8e74143b423c9b2327586984f87546c7582898a3b447d1521e498e20e61363688f0ce1c4308318811fc22a478831b25186c91f25c3a84c9267d8368369f23b43b47a9091aa4848182d1f68b88b8ed1347f841a161da25c269212068288d9031740f43a8671ae13480a2a0fe216458991027e8768fd09722c7d90b1061743aa220b611c199191d619c808571b61b44195a3286d83686546c264328ee3ac7987108b0ee3e4751f611e20c4b83142c216638e51b62d9031030ee7684788720240c418ed39c1ce278db0c622c3f50344c174930c708f114459031263486391f1f224c3184991640c7798a04a23a7b87720a3851508f12640c4b88b10e2650d09911e1f2418858ea1464348b444f1)
(br 108
(k 9 18 0x17628c3f9110ad21c24c8d8871dc2f42b4511a645c5591623628c6990b23c24c43a3a2162f4831dc3d1fc8b86f08b1d4739050971ce47811e8c91322cf30970fe4f88b8f311347c6790f20c2264587722a8585188b46c6911d0ee3f43f9111060fe4f88591e4245d0d30fe1cc3b84991519c1d232d0315a1fe518eb2164584b87f08632c758e31164d8fb07f21234c3cc7f8cb18642c8b44c22d1b04b9161468d91511b0c2339091a6438ca08f3f441c4d09731419cbd0158ce6e85b87fa1633c738f33ac7186288b45c1be5e90611628c638f51fe2ec1e9b60fd18447ca31ee1fc3cc9747431c4b91d0e636ced2040ce308569131fc19c5507f37c6b8eb20a16e7e84f88f1fe37ca30670698fe2783113e8785590f1467b8878df0fe3cc5b8ad11d4252106b2261bc328d31b620c5582189a1cc788789112b48b1050ba0f4908a3222134174519ba3bc6d88884b08b0bc1995a0ce8e9764481cc8b0de20c22c5d8ee1568c8459a6106408fd0789a622c558df2363ac8f0d311e22c7f06f27c1cc46c87242204e707f3ec6d)
(br 54
(k 9 26 0x38c5e86a9a63a41fceb0ab1a64584b8e30c531c7699609232c33a1e1a647d1b0810bd22c192278d11ccf70f91c63ac5b0309a613e278769ee3ecf504f97a23e4b9be1d61d67a81dd0d1ea5d87c8f51463f85197a42428c4c9be1f217a458df23a2023390925d210971be43c4848b09713c5588e9a610e25cc70f728c8ca224d8990eb25c809210b627c3482dd0947c3b874a2210c3382b4659f2202708339da1a6348c90ee1628898e0810ce1a64389f31cf50c91a6354768e910110b324eb0c93d42f509156458459461a611122c7a98e27c1a63a8a723c22c5190e1fc4ba1e08f28d1b0970e635c6484b89b1fc8d89f11e28cdf0970e62645588113e26c25c3790e19e42c6d8ab06f3d48b3dd1507b1c634c5d8692221624091b24226425c831ea06725c7708327c1c24b89f1fc2c4a33f41863f9210898fb236848e62422646d8c710e5d8eb0813dc18e849a61ee19ca339c21c9088a8991fc4f8830869a6458fd40c31c42cd31ea11e3483d8de0e64187706b0ea2c4a31561c63b43592e1e62fc6f8e11ea2ac6d8ed0d22264f8c323a5d8908c7146738478d31322ec324870de0de1344f88725c43c649168f84586b2364843a83a9a615c6f83a85728c1ec6107329c1f24748c9ee29c698ed25cbd10f21213239a067284545191e0624b85190616c7587b0a310c1ec4b9761ee2a87f06913221c478e72223dc1749b16220cd307f13221c21cd31ca37c47a361b644c47d0b1e63e476811d1516e3dc6b95a23628c86a224585e89721a21c2d88f08b3d437c7f1ce8483f85691631c418fd40cf1)
(br 48
(k 9 22 0x4543a8810347f006a2a8784907f19c6b83fa360ba7e87e9620671262fc4f13e3f827c7f20242ce74246d8e11ae1ae3843b4648fb19c3ec649ea10e2fc7da360ce3b5090ad4151508f8ce4243d48110e24c8da1e63856827c5698e32c55a2a3f4f705b90e18a21c891361fe49a42568b704a3f41b9210aa40c8587723618c34c318fe43c7b9e211e0ad224d31fa35c1fd212360fe4c88d8ad20635c930b33dceb06a9051ea848449fa27c4246720e32c218498aa3dc17c848ad19613e248658ad43c17c7f0491aa264838ce0ee3aa425d84c84c97632c3b84087b19c8d81fcd521c46c9b07f23c19c5d93e7284087310f0e64488f37c2120ea7a877126484dd11f15a45c8587a86b0ad2f48911f1d46b86906944c3fc568fd32c2b49334c43c1261ad2134c438ca2323ac7887fa4237835456a2a3943f4f10fd2ec2ecdd0394db44c7b8b10d26f99211b36c438f72ac8b1011c63dc348c311745430c8113e11e858b708b33c22cf10671ca3888d8f1206328388ab16e45c1cd0b0b12042fc653f49708b0d522e42c708fb23a7e91507b0ea1be8a88110e17a3f9a639c1ea374738499e26998e116219050fb19c19d031761fe2b47389f10b30c5d88f98e1541ecdf0c34542f5051fa1be4086f9561021fcbf4243d447ce30d712e758479c239c47c1e9e28d86e89723a18a3f8f10670c48a8430aa37c7e8bb484a3)
(br 42
(k 9 18 0x8f8930eb21244d1508911e3841cc9311244d1510923c6710246cc704989931d030f123e6f8454748dd206398b60c624c408568931ae6388788495a35c4f97a07726c7f8890d227cdf1fc27c32c499114241fcd31090fb31d1b1ee40c20c49a1e5d86e912374418653ac7b8bb0dd1063f85b0b10ca44cc71151bc15a8a99221a908ab22c1c4848848b224c1a44991715a344f106947c1e238a420f11a4bd0809d64649085e9a60e647c5e90b4241dd1b1941c45d1152224092e1a635417c3a9be216748599c62dca30a309f1cc2f4398ea11e1fd1f0bd25c1fc5189f12e4084187512e3c4771120de27c2b47f2421dc638971a428c44a060ff204858990bd09a27c690b21ba4491614626c1a48b13e40cbb394424448448993943dc8108140c788658891023dc8187708b9923491608b3a45f8f7176424eb0630f120c3d8bb2066983b8430f722cc703b86f0b2194409168a84c8831263ac8a85b18e424788891a69084b83ba268d8828ab0eb3cc4f8b71fe3387591b0810e2194bd21a3ec1dc7f8ad0ca27d1f1fcfd)
(br 36
(k 8 15 0x464d117a398339d627c8184c9a224c768991cc2dc870f6638264671ee90838c8a91226c4789928c2c4289210671942b4329920f476889a322ac8b04c87124c8185d11e2064392e1c24844591b121116328458651bc22c399061742ec7111b1163ec588e10e23f87088b0d31c45892e7e8434730fe0fe7589f08b31c2c42c48b25c22cf71a48790911d4844f83989e23234c672064484f88f1a434c5590b1a22c48b08b16423c448bb0fe3883389913604f3d47391e20c2c84f8fe3a83889f11239c818591321745884f8ea519ca063063454730498bd454670c71fc51831c9313222a18c8708d9763f8a347c1a49711313246c869030ad2247b83f8472223dc638a31923fc7522c0c43dc639161166888189718c15a69a2a11223c2d8970f62291b42cf1)
(k 9 19 0x1d45e83a9ea1147584d20611d25c638df07546c7d88315634c810990fe2e83a8e20673d4818bd2123ac2785e8fe17a398418ab22c6991211625c4f9211462ec638eb1a61be819171fe348398758fe3c4908c72360d24b84b9960fe14e6f8c710e46c909ea0ea22440a068788e9031de29c858b11da13c698bb1fa4249091b0ce1ee2f9ce25c4c8692067592117609e5187f1be0df1cc9084c8b71fd1b11b19c1c4f706712e264348831768788b86522c4847b8d31164746e8ed2243ac2f8a30a709a42c2c85d1321c4972420be1fc6b8eb19c20417c510e21642e8691cce505f1f231c908671e2454224388690ca3f81946922c1de45a1e11e8d9fa1884989714619445c2ac891ba1640c46522c2643282891233822d1316238c7d9031c23f87b87f0ff19c448ba0ca8485d8cb1661de4b84594631c8d9032042043f8830891623845f0ba19420c970c66988d8878d213428c5113223e2e8458ea17e818f708b17e26c5191b37c11c708891ee40c7d8db23642cd306703a1141886989e112848758e628cc70990d20ea2e83388b1ee44976788348eb06910681845a163ec1dc45a260f917c2685d166448318b31162f42ec450ea0ea3b9320b32241a497116658348df23e1ea3a8a31aa41c3ac770692641f6518ad40c1ac449960622e8a20ce28c7085d1a637c5e91f2062c83aa360ea22c90855a2a43c698971761ba3fcdf0970fe8183d44342c810818fe0be3384d94634ce73943d)))))))
(br 76
(br 102
(br 139
(k 7 14 0xc26f8de1e8ab4840f8458aa13e7b8398920bf3dc154df1fa2ec7f05d10e47417a1e9be4b82ac8a9be5189088b0814240ba398871fe3791d12e639092ec224e31da42c678849ee0e68a84488f39434ca31821824ba1e0ab0ab22d211ee124638bb1fe0c21247f8bd0ea1347f40c25c2e8550ea1851b)
(br 143
(k 8 23 0xcf1ae2428a9190f73d4225091fe09b4548312110520c5f115112288858458ff4546d0308711bc41a0e2161ee698f321e3b47f883a0a4082f88a93635c6791320a888828410a2444970c71ee106538678f325ceb08321e1be4b96216248444907089424778ad0eb46c19ccf0b125c41d050ad0aa409ce2221bc21c4787f48439c8116222cf906d04d1c4348610ba204569ba1f21f24389b0ee41c3fc8b1062f419c8d88b3ac1145b92e1ea1544b99e7881585504d24c3491508a1b4c103f03307e7a8b713e21c5683f88b3fc39c8891910e1149708f15a29cdd34427c34c368c53fc2ecf30ed33c19c2e96e14626c7e9ce1a624c888832b51d)
(k 9 23 0x868af3dc2bc438a740c36ceb0972ac34cdb1623e45e89f3dc718ed4640ce5691120a5b8758fb2062dcd709710e3ec6b8b73cc628758798cf40c648f11ae7787b8d746c0b6579152221ee3f88b14608e11646cbf1a61bc6d3fc3b4324bb18a33c3fc7694e24c4f8f30ee2ac4b8b71ee898424399ee22c518458731064150317a2bc0e625d151f644c578bd37c1d51923631422c28c2b487192369fe11655a160fe28c3bca710e08a9de5f88a8a2324229191ca31446c8331c04a638c53f44b85696e8e833d1307546c498e30899de2f476a062c42bc46c753dc6290b06715e28c28ceb06d23620c75a067f8828ad0aa314fd39c2247687694e1da5889717616224cf706f314314ab0ff0ff19c7a8d512e21c7b93e2363b44248c91b38c474d31d61fe3b49313644c558c51ee10638c768971de588589be7384f84f8c71ec4184f9021fe4987f8671bc2bcf70af21c748ab12e8a87f88918a1d61b4ed15a2ac8a9112dc434444f912634c22a4d8b12f45584b9c60da1cc3587b1568184d8832262ac9f03118246c444af12e4099e0e60e64083a8f61ce5d8bd0e516e3681b9122363049710e0b225c438ad2bd0b0871114744b83396e3dcf343c162778cf0f131c438819be25c5b84b8873cc628819ce44c3c4658e715e8588586d46c1c66b8e716e25c1ccc722606d42c6786112e8d87a90b16e39c499ca0ef42caf0a71ce21c4b87515e60a1e9086786b9b61dc8d90315e2f47690516223228c579ce15e39c7b0db1da3e48893e16229c3150f1c621e6795611625c828a30e62bd0b04185f034f306d1162bc629fe08b134188678d22b41b43fa061a63b83a95e0da5e8c547507)))
(br 114
(k 9 22 0x930579f6858f313e1461a64984f8d340c40ca71ea1161d4af3fc236518b12dc8c824ced08615c3fcc50751fc3bcbb113404404b10ff0891b44ba16738578a32244586f11e20c4ba1621649842caf44c146448830ee106378970fe23ce710b1362cc778971264151b04da364848993e1be3bc8d87f1f66184f9030fe2bcb710312137cf311b2263b4788831fa434648899aa1025e90518a0ea46c478810ce2e8458da7f9ee093194194af0af27c44c8d9fe09e22d1d21a0a746c5788b37424c3d4df11428c9089f1de126578ea0921a62a8970fe114bd0f515e39c4487714e23c39c971b437c7387717a23c7f98a83836874a3a12e9084f9aa216628698c111624c818ea12642c7f8d52bc0cc138ff07e2e83586721646c5e85518a5ba1e0aa18a324e705b8a20e62a9a606a1fe628b720a1e80b4e707a3b45b05d10224c5b83d25c3241548683523a73897354324238739a625c34cb71b443c6986487a2164b84d8ff182474e70554146f0c914625c378474491ec3f42f8e31f239c8909722c6508b16e39c22c650ee12e39c550fe17425c739127881848b16206d22c710a713e39c8c8f92124487f1026ea3e242474328434550ca738ff09f1aa8186f8bb14640c638d312e8f840c970fe1cc23d1f0d22e84b8ee12e2ec3990d3d447c3f9031ce6e85183f8609467388b0c13d4750e71be3bc699151163fc2c4fd2260be454a305523cbd45c0f48c86a95e2ec0f48f8b11c63fc539a63e429c8c8af19425c3b48b0af224478831ea7d8588811a26e82e8369b63fc768b73c4124425210e218485a0a11f2245884ba023b4e70971e220c7388c86d9e238c5b16e1ba3c4710ef48429cd331cad)
(br 54
(k 9 22 0x17622a2bc8f10228c15e1a87c8908be1e6788fb1946881e28e8ca404450eb2363ec859fa0fe23c5509f0ce34c3f9ea1921ee338b70a73fc38c9f04d3cc3c42485f1f26f858a0e0ce22c22ca31a687a2a5e8485193041128f87a8a338c6d83a9e211b21e71907424898e90a71ea3f88987533c21cb10971e28587988714637c7786f93e41c11612a1e2067488191f2c422c2c4752bd1508910b4543a8813dc3dc228650250ba449fa6e84585e8d121a4b8732422ec44c47cd31ee578578cf1763c48090b2423dc4587a9d68184b8671a68784b86717634c25caf37c25c2bc870ee7e84b9031190d221c21c9b23a639210970ce6f8f70f71cc3ac748f123a25c8b0df0ce57a2a568858ab30c3d9011c221c4b19e11221cfd0fb0a32fc6990239c1f6618fd1012ac738121f623e7e8de15e22c518dd1a64247d9b61a62ac738fb04b36cc112111644c609e61824244488b2063f50f0af3fc2b47a8971f2044608fd1ba12e29c45081384424fb09428c2c87510f2b4578f34540de21d091fe10e7e8ef22a36c9096201a1a65d87f1ee3ec7590f0af454454973a4d507f21e212398a30a31f64247ea360b646c7d8a319c4442c4f12064586a9762020c25f8c90bb39c1cce105d2acaf0751ea0ce7f8550751ec6a8a7304ed)
(br 42
(k 9 20 0xad1e223643c829da18a1e27689a03fa0a1128c88c992628811e27e84d8f10ea17c3f5131da38415a769d61fa27d050f70ce41431cc51a63044b87a1132b46185f13457a2a15a32c454628ab3b43151f0c5414738fd42415a5d8568e72223f87892e22a458a307548425cc10c5414454fd15e868304c50fe3b43f4a31a63c40de6289a2b44b844c751e2579ea1011190be7e8e13147490505198a87845c3f50f3145b8c218a3d4750c70f52b50910d1ea788398608f11fc518af3b45d1091f64641a630a421467a8d71de41441c4b9e20fe44c458ef15e29c4ba2a1462bc638c51ee738c72123f9030ce3f46f89314623c39c4787b1e61a49705f20c0cc810f122a45825d130de414af47c1ea7c8971131242f88b45c1fc498670cf31c408759162bc8283f9ea28d0f2f42242043386b3f4498ad1e21e22f48305e892454568f61fa3148a91632825c39a2a46c2b50921a3b4818568970ad1fcbb0970fe11f1fd152066f88a8932062ec1a481a1e4582cc4ba12518268f51ce0b4144ed06143c1e89330401a8a8d71ce25c6f95e21e0e220d1904b1443283fa0a20423caf3f4d5)
(br 48
(k 9 20 0xd321e1dc4d1211de658269ce3dc7f8268e741c10e2687a20a1fa4844d47c3747e84d30425c3f83d13e33c4243f8588dd28c34c730fd22a458af0c908a374828f125d1f0c71162bc2cca33fc31c228730fe2bd0f04d11d31cef11f11725c3f82d18e0d47f90f3dc2043f84d41cbd0af1f28f9171aa44c8497a0972f4709192121e8849fe17a2bc4ba0a3048a85e9da22a2044b8af1263dc788498af22cdd0811123743988711624c224ff1da1262243ba067e86e8a315e2f4f50d322e22c4747da123dc454dd1da1ce23e6e9820e6204458773f47f98a3287a8d30670fe28cdd1161463ec879da126578114d52ec2bd051151ea7883f98a1da4548e9011e2414678df1ea0fe8b83d0813543d4f90e71ea28cc53043547a86495e908ea0ce0ea2dcd309216c31d0f1154841fceb0620e66f9010933dc1fcf11051aa1d4bb11525c424748ed1c21da32cf10cb3548b07b92e11f4548b11534c638f53f409c278630ee22c6d8cf13e5795a1461fc4b83387311b25c3f8a33141fc4b9ee2bc124878db1e63dc738e33042f4ff0c51ea43c849da21225cad0930de212438718972043888f374204909050f53e4598ed1ba3a83e5050dd3d41dc753c45d)
(k 9 21 0x7117a0541c86e8ba09a2245d915114134228a21127a85685d3b420a1347a8352b42b4dd2362c8228d205947c1448110308b1026e8458832023e4828f546c1fa8d84d1fe628518af0e6768ca1ba1ac408ef0dd10114e2ecaf0f522a7886e8fe46439a360fe8281951b31446cf71d43743f88d9050f7094750a33fc3751f0f5083374094f719417cfd08d8ea768ba07528c13c5d0754847e86a95e0f91749705b19647c2686921a45a1e608314879212122e8344f10dd454375030dd4244550f0af414629211d40ea474c52422283885d08a5e8204dd0453c48e8bd0c141430509242328458a30ca2bcd50d31150341946715e568d72f44b8bb1d63b46386f88598a7b8598c145c7f840a0e18217d1508b0fe144398590d2204d506506522c33897114194459ba23610b45cdf1de1468f89a05f45c3742fa3e3fc17d051da0ca22e2f97a2e82f8424f719c25c8b2062bcad1150891cc3488e88910e2f88f0712042b4830ad1bc3146743cfd0f41344145795a3d46e87a8ba0b21744510107711521cad1ea374448ca1124847b91f22e6a82284483d1bc3585110e11221c5d05d03d224770f60e61dc3d8dd10e22c568ca848758f50f54847c87c962444464ed1ba3a83290705d45c87884a420ca8f8690fd17628c450651063fc3f90f0941742d06f0d41951503f912424418770f41ec4d0fb20a34c6e8ea6288390123a3147f81fc7d9053147a8d545c0fe768bb1ee35c6a91d05d23a908f51d41d457a1e0ca08a134738d323262a3e6085690b06a2228a81d05a0f48f8568474d1374908e7194374450891441d42bcad242114590ad08a22440cdd09a1450d0651a43446e8652424345d0634141d41d4630ca1dcf50ed20a194fd0378b241429c870691dc28c3b88a194194228f622cbd3c449))))))
(br 68
(br 143
(k 9 21 0x1947e85692e13e29c7288f0310ad3c4971b43f44b8ce11e1ba458974241ce30c6d89b12663856a1239831c9f15a18e538930c71c64b8c11622ad150bb06d182538b106d26c4984d85d94e24c8b1560e52ec971054252104b9621260e64795a3f411e8a92129c25cb709b2cc1b4569566983d84f9fa29c38c5d95a23c6386996e578858b10ba162439211e6444478479111e2898e71b60e73d4328f10cd4543b50d04f1161e621c6d3146a93606d26c4b96613625cab08b1da36c5d85b0c6569be10511e5d8df1ae15a6d8c312632c718fb09334c5983a88b2ac2acb105d15a32caf03f12619c4f8ab1860ba65855a221566a8c10731ae21c5795a4b9ee5689f08f2bcd315e15a538ce13e4845b0c11a630835cad1cc2b44f8fe17a4646491521a3c48b05b99a2bc539360673946687292113c9305b13624c26c7f354124838c91c24446a84516e19a194729092f45692e1c22c4598ab0ef2bc3f88b08b25cf703d0c91744b84d08a15e3a98e1da3ec7c8b115613e5b8329160da578458972b4fd0970972b45b8204459fe194a73743cc6188b1be2dc598b11f634c204a70c3116569011aa7a847830c872124d86192e0921141d9623543b43a88b0c21949f067394174933151b10715a1cc33c8b0a73cc658df08b3040ca4d8411861d45696e1212b4930931163b4ab0b71262363a8ad1ee2acaf0a715a6e82fc471062ac2d93e1266a834c930ab1743286d17a7e8248768652dc2dc671aa09229c5b8ba4b85d8d71862421b49f05d25cc540c44419cf31be0bf1c4608a70ce4d8669151b2424d50f63f421c4b8fd2c421c4b91e18217ce70539820ba4787b1fa4982e8d31262cc538612dc46c5b87b11e2cc3a95e0ce236328c718215e3a83a8f61b4478b727d0f)
(br 141
(k 9 29 0x538ef1ae568cb14622a618b30ef2c43bcab1361ae29c22c6720a4f87795e14e4983aca71fc116334a733c20635ca721c1dc569be22a22c708d325c5b8708f31661de699191ae25c678df1f66384989f3148586188b11e2b45886f16620628c459563441bc478ab2bc7d8578611164b8588d11f6499ee0a33b40fe408d91d6538e10ad24c588c51be1de24c9f05794e27ccf0a742c2ac658c312628cf71367383684f8fe0c2568af0fb15e4585d96234c2ec579260fe4782c47b9ba4544786310e20c7590528c0da6e9360da27c4787f314ff09b1a6116498e50dd37c4784593e14e6684989f25c35c4f86514e25c2e8fe3642dc3149f1662c44989731c39c558651ba1d482946838222369362bc2bc648cd1ce2fc9f0e62b427c7d89b0ab194849162426983687f88a2fc638e50d33343bcad20a518889030ee2f4568af25c28c4b88b0aa1cc930299463ec5887f936394f10b71262b424c5792e6e8738dd1e21de578ad3d5170a308f14e568bd16631423c158ad27c3d45182d95a4583684d1ce4d88c87297a1349710511e4348e8378a71862e91717a21228c750d32b4930a713e42c6986d0d31c2568bb0bb11639917364314134679160f4768f72162f42486104109a5986c93e57a1e1261a24f8cd16e16e7f88396215e2dc588f10e624d1715a15a1948b08e8ca2bc89827c5d41c195170e119e34c668dd10d324ad25cfd)
(br 137
(k 9 20 0x3bceb4545689f31c3bcbb0ad1fc2accf10935c2c422c63a2a7f8588ab11e7e83ccbf1562dc2388328c17a29c8295a4b8658434a72b43fca31be25c4d8b70cf2ad03045a063c46f8a348411c22cab0ab28c2b4971be19259830a0a0da47a0e1de1fa678b71ae37c8290b05194e2dc3f9fe2ccaf0ab09f0ef2ace506508e3b4568dd1ea608af0f110d2fc478660af40c368a320c1fc458e51fa2b4479f60e51b45692e126116558812221946ea128b824cad08728c3f8e108726c15a4988f2dc4f82a82a875434368c71ae23ca702e9ae1b49707b12636c4f9de1268385b84d15e59a1e0fe31c398308730fe6084d8ad19c1943a8dd15a3fc2b4a70a72167294618e13e5b91115a57843cb71c22b4df39c1623547e87528c5983a95e3b41e64593e1466e8598b133422cbd0578da1142a91120e4b87d88b10f1d45890919a3741d4369ea0da6a91e7b85589313e32c22ca316e25c3bc878a335c25c4f89b37c21c47a2a06d2bcff11d12e2c46a85588b23c42c889463fcf70c90ab4646e8559e241405caf19a1062ac7f09f126738fb05d25d1704f13627c22c518fe23c27c9741cc5)
(br 139
(k 9 20 0x1cc17e559161561cc3249f484304458c21563f8558ef1c641c8e8c51f64b8458430aa27c608809565b83ccab0f327c8f0932221b44648b1e23943fcfd1ce13e25c7f0973acb112112e1fc484d30972f42ec8b26c768ca4743950510f1ec4748b0eb3dc19511072a0a8a88291134c3f46991920e1268a9921163947e9621ae23cff0c526c4743a85d04226c24c3b9628494624235c1064f8971ce26c519be2b41c46b09b12e7d815836946334778df16e2b4c90971463dc870628da394518cd17a8583690b1fe4248f2bc25c5885f8579625186193e23c4246e9264742c4fb2161562c46f06d0ea3346a8bd26c2f4458e714679a1a12126c22c6996e11c7b8bf09b1ac6b8b106922240ca30d7146568459f61ae4748491e18a1749309b17e35c7d88f2bcc707309b11e57857a4213623c8b11138c2dc589f616e41c2c47324c24cad3d422c15e5d8da15e8a8368e728c2bc4849b156398768d519a608578551aa32c2e91125c2bc2e9111fcb3)
(k 9 22 0xa73cc5f8759ae0d922a698eb1e23f4ef0ef1d6518538eb2223d4799762bc3cc444ef242434df0c538c3bc799ce1be46438c6e8f52422ac73882a3284858a1a23a464ed0f51ce415010cb11e27c578931de3b471a2a1091bc8a98622a1a637a2212623cd13dc34c538eb0fe25c5b86995e15a6f84d9ce15a23cf7093454639f615a136578d31fa23c16c9306b22c414a30d73dcff07b17a2dc1cc6194e23a2dcbf06b3fc29c7d9a616e384cb0733bc27c4b8a72123751540c22c11cc31b2334146618ab4343f8869d615a7d89b10d1f64b84988892e1fc8189f1466b87098e1ee34c3689b1fa28c8f06d2cc25c4789f1de6284d8eb1467f85e9111ea39cdf41c1b4518ef12e1267b8f505b23234c4b8fb17e638e70ff2bd0b21a848870c32ec21cdb10923c3585998a3bc36c699fe1b629cd70a71467a822c7e86d2c48a8af12e708358b312e26ce30ad17a26c5982d91e2bc4b9f61622bc4b89f1b224c2bc499f636ccf0d317630c8a89f0f61ac6da0a1aa20a8887b1462b424c5389b16e5e86b18a7587a8e711e798868539f63cd1d0579463f44b8df1ce3d4144b711e8587d83540d0f)))))
(br 64
(br 141
(k 9 27 0x6517619c2e8a30c51262cc828dd1d4399b21c23f87312e0741698a0ea6e84847498a26812e0685d314150ed0941d5150c54341743aa0a0ab134fd05b95e0ea4f8df12e374f502bcf520a3a87a0b629c4d88794622c4b9aa15629c4d85d0e628c4b91711427c354a31fa18a5585593637435c8a8fe1064b8ca60821c4589315e37c539b225cbd0930fe10651832956212588538e60b61ba3f8a317a4d83a8c70ed3145193e22e4b8aa1150bb146278708e63b48e8578fe414c10ce424ad0dd0ba10e3546b90513e28c750f914e25c7d8ef1be40cc50751aa8784d89f1d624c4584d9be186354a30b725d210578fe25c458df45c27c8e9050eb2ac519da1062bc678d51d63746f95a0ea3743cc8b97a24c20c5ba3e2063d44f98a1ea56a2a0971564588f1262b4fd08e9463b4588c511e27c43c9b1072bcd90ad05395a4990711e3f4768d54246108b08b20c598b110b19e45caf1fa4243b46293e21621c538fd2b427cd91be1462b44f9760834545d8c51da2b420cd50af39c9b06f90e2b42bcbd1ba26c598fd2ac20cd30fb1ee3ac7c8f321a3f47691e36843c8f0b717e4f8559163f46e86e85b97e15e558d526c21c4d9a61be3bc8e86f1163b46882ea1a41c1351725c45c1548f0b72acfb0ad0af26c4f8f511e3f44b9920611464d88b84d25c0ac3a86798e4f8fd39c26c308229468287d8c916e26c4391704d22e5782292e4999a0ff22e5b8bf0ba1191365b8bb14e368ef15a2f4828ed03f93627c27c53a2e7184b89b47c1063cc9713634c56a1e1ce324588dd11e3a88591f10327c3bc47d0b28c5686295613625c5196e6684d87f16e334558ad3e4e5)
(br 143
(k 9 18 0xaf10f0871d4474b7232518579ca23a29d151114242bc15e3d8eb2f43a8b310119a3048c8752ac2ac579113142ac5196218e30c5195a14e30cdd22c21e1e8d518a3341942bc5d1468188387b16239c29c759aa334550d117639c4390b1fa3b42d82e8672426e85b8f32cc6124c4748595e368cd0d314e28d1502a8a72f43a9b230428d0d1150aa7e88b88a94e2dc588f721e6a87ba0a06d324579ca11629cdd0ab21e2bc334b108241c8998a07a14e1fc708da0da6695a4787290f03d2bc334f70cd22c3343aa0607a2160f50f04a2b5090e91aa40c7287b0e541c0aca30e53cc41c6490f2023cd1515437c798a31ee0ba3143a96e15e20cad18420c6d8f314640c424c316e186558b31ce1a640d0f1b43544183698a22e268158ca16e378ad0ad4143b4568ef2acc10f706115e1ecd319a1940ac638550ca5f8798e721e1ec8307f414d926c0be44c5d1d23541f8cb0f61f6518b70728be1b433837cd33348786f9ee15424cb73cc1624845f1162dcc302f82f9fa2e8551131e64786508b4443d87996e8b88b8558ca0aa7984d33c3945182b0f623c1963296e11e2bc5b98a0be2a84188f14e6aa162160ca878c718a44c6985530497)
(k 9 21 0x184610da7f8f31151fe638730c71fc2ac7f91625c3bca307f98e1de6b87716e29c4b9d62bc2dc6d88309b2ac7984191e16e4b8569fe7b84f8f71ae24c5189740c34c2fca30ad4148c87091615a4786392616e578454c529c2dc9741c19a578d31461d641c6e8d321a4584589b0b728cf708b35c41c9706d12e2bccf09714677827a0619a7fa1607b28c539f61fa28c4387b93640c4f8972167386d8d70932ac418e921a11621c114931da58849a3a14638c4193e08e15a7490d0d63647293612626d030e71267983388b2cc22cfb0af1e620c1b4a3166478458613142dc7e85d0da4ba1e0bb0b73f49318e29c24d152064841d65695e1268387d90b10e41c618b71ce3cc2dc8328c7b86387ba1e3bc738ff20e4d8638d315e15e758bf19e3ec538d716e21e7b8ef1fe478498f515e40c738f727c1e63692e1165983987f1fa23c638af11662a260f71cc3343f9161ca4b87b8da09743c738932ec0340c8931661543090f2bc1b47b8af06143c7e98221e24c7b9b209b2b439c9f11524c7e8a70cb23c24c9715e758568af21e48443c9b14e25c22cb31ee6390345c10e859171ce14679843a223e426c6295e21e15e6491e0fe7f8648dd17a20c738af2b47d88885793622c479561de3fc7390729cdf)))
(br 86
(k 9 21 0x18623619c579361f61fc7307f2ac8184d8af2364384f8c71760924390f2065387d8ab0e61fc3ac630fb1de44c871060ee20c81a1a4b83ec7f1760fe399c61b21fcd30870e11ce4b8bd1152ac42c9f1c619a3d85f0e1304619090e512e1ba328fe22a304669091ce4d8728f53ac15c5791d414a30611460fe758668a31763983987f14620a759fa2261ca7590d25c18cd304f87725d0b0b114e1946987b1171fd030b12361ec758c148427c46c758c657885a1e4986486a8c90d621c5e97e22a41c831170f71ac8392e1c63e47595619235cd30e30ab35c6590722e879161e625c588c311334c404589061c41fc7b0ee3841624b96e1063845b88f8251fc20c8727c3cd1910d0ee1ed0b0970bb10625ca71c22dc858d32ac20c434d32161cc7d8178638e23d47f05ba3e3ed0308321c21cf303f9964042e89f1c21cce308341c9b07f1364047a8db1d62fc4b9071f61624183f48310e8984b88342ca306f1b641c6187c90e21e44c8d8e127c6a82f4f91aa10f1c4438a25587c91122a42c4384b2421bc7d96210e18c5e96e1621c65390b1c214e6988f8fe3ecc922c2f42f4db06f4743ecf31d61b61bd1b0898ba1bc7d90d23a348859133541bc6d9f22dc0e47087f3248f1b435422c9b15e3d426c6a8590da484a321a16e26c830f523a4345791b0df27c7720a15e28c4f90929c0e65386694619c8586d16e1464d8558f122c8728c7185f21a1ec7c8cf23a0b6898dd11320c8d8c110e1165582ad1b27c334908c121222c4f94e3f87588b21210722c5786b0af26c60a0623e6992111f11f4646c8d314e8d8698eb2062bce309f43c2ec668538ed13cf32164981dd1f10e23e1bc6893e116238418a34342ed0b16e35c7488588323221c519051365584589b2222bc5194e8a846c4590b30c19c3f92634c34d150eb1a636ca31150da424608cd44c22c848b70c25783988d88b22639c6d09b334f323c75)
(k 9 20 0x28c4b83f46d0610da90836a2a1161a87e88a18e28c4b9051261e98a0da0da4583690e0ca4f89b0c512e1ec3289a6e829c6d3648b8ff1be40c8f83d21e4543295e0da5d8971b26a85787f0ff22630c288f322c15e6a92626c478aa136146368ed0fe3642bc9f12623c5d0c715e1fc419031be1b43643694622a4f89b05523c354698df0923641e8450aa3d47f91622a1cc368af0fe908519fa5e83b8d30f63ec828498b72bc1947f08b28c47c8f053a1e47c870e10974749b08711e374e71073fc22c518518d523c6ea2e728499171461be7c88e9564448584b90619e19e7b91f26c2bc6b8f623e26c5188729c44c1e88b8aa4782d8971062ac8b05591e1da2dc8292e325070df3fccd0ab0aa3542e8970da22c22ca30519561924b8fb1fe4148698a0da4fa1213e10e40ca30a30b320e33c690c914c8191918645822ca73943c4d908722e20c6d8e734c28c458a710e638bb11f0f63dc6786790e43c2fc6990f41c1ec83a0619e4187f9d64d88c8a70f70c51146886322c4d9561ca22e668518649162bc5b8920c93351b0909561bc5510f1ce1ce578c206f0acd923c1d64d9110eb18636ca30e732c28cb71131ec4383d99e4541ee418f51ce43c8f05f2ac28c418b31ea39c9f1fc75))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed93 : ClosedState 93 238 (Nat.shiftLeft 1 93, Nat.shiftLeft 1 144) :=
(br 67
(br 127
(br 107
(k 8 18 0x428790fa2044688913a46c204b911e2444a8738630e642c498688c71bc7891306f1e43b4bf2b444c8c91b1a226c8f92e226444738338b722231c9309138c4648491116e8784e8931cc8d9620be12a34883122122478ad0e21ca588b92ac2062dc7f13a206368db0832447e8558ad232898354892262ac5ca365383182282f9c22dc819131fa72831a1a2ac22e898e3236368488c73e42443689e36ca304a97a236468708ed2b428ca507d095424b10a32e4b3)
(br 117
(k 8 24 0x3f8688e22cc1f45998a18a448ad0710c52ccbf0c509d1cc6b0b3222124569070be166628f90d63182cd1d1f239c518d520e2b4830a512a2cc3190d13e40c6590138c274568369463e46d8b315e16a2c4970b527c55a321965289d2223cc809123446285f16a2fc828718a31f4464ad0ad0fa8f8488b5206418588a51e6599c21622ac568448b51d24f89120e15a5188190620e499fa10a3144e84f96a2b48f08296609c7d84f0c641c7382f9ca404394e30589a28785893e14a2c50d1f24d85a8e917e2cc26ca511227420c950b52b426cdf42c38c798528950da3d8719460f28f8fb0f913e4784d8e337c24479a0e2067e94e0e21e44489d20e42c878a50e12b4b7)
(br 91
(k 7 12 0x1ac8398a146719124448189317c1c4d1031c7925c5190618a394639031122c47d04e91220c4999616a43c4e91e1f611c47c4292e29447c3491a20c394b526c4443491f19622c47cd10894347c917206538788418971e4ad)
(br 83
(k 7 15 0x19a368df09215a3f8249171be2fd110c50fe3551b2061123cc8d8b90df384304ad0df3ed0f0bd1961022e8b91c2354569032d4344658c51e22bc738832441fc1ecb536c01a568294e915a2485684944409c2491b32c23e44c71a222b43f0891b6254468f60892d48f364106248910e144c718db09b22638c5e8c216a409fa1131a4244831e62d459a0e0a2304308d9172244a3)
(br 77
(k 8 25 0x425093a4518c120632c878f50b31f68a884879a022cc6f8d31f640ced1aa3e47e88aa0a1a640c79a2238c3a43886c91e4542485898237c6a9111fa3e451a321e6172428df11e3f488a1a1be146678e70d9384829060ce0fc4347108922a3c4cb1be4146785a91e16a7983896621a40ce31fa8e8858b141c22c408499661624a87893e8986f8d519634c3d50308b3941466490a0b61466591138c32c428fd21a3e4e10a516249a2e1132c4224cb0ed2cc3f48c90b16a748728b52e41b4338448be6285988512683a361e61963387c87c9966a90b07e1028386387d1742d48f0932263cc7c8e34442d458a360e22c43094611e1c4518614351f06f0923c47d8d50d118e6c87d9be2d4ad)
(br 71
(k 7 18 0x172718b9202698e109d20e254569f61b63e84e8e122a688254611821f46891a0e527c688e20b613a6f8f11222b4c509f15e7e8558fb1be15e2ac9515a8584e8ad40c28c568ab1f6378488951052ac4e8b915e14659a1213a27c6a8ad3b4464394af1fa2e43e4b313a28c2548d45c0be2e49f1462ac5688592a43cb5)
(br 65
(k 7 21 0x7e3d42b11b3ec3447d8d511c28c42ced15a2a8db0af16628d0909715e27463051a163883a8d12121248d1a61222348f8ad384274518b10da3647d0af13a21a364a31bc3445190915e7e85990123e3ec5896a1628b8558af1460e6234ad37c25c25c4a95e2b42b4a30c67c8588f517e2e4568b50ad34434cdf43c25c5690315628ce3)
(k 9 21 0xe21cc898891d22e45187690b2b422c9540c3e83195a0e6268389a62062ac3e8ad4748689311d0d10b27691b0fa5c85687b16a4488d87b20e1341bcad3e41f50508921a18c768829a64a85285c93e2b48289505788a414689127984a8768fb1f456a265f84048909a314748590b111237c74a260e93ecb90c12223a4950d31e68386087320e2e47111c444518a515a18a2b4b90488af1162c9f213e294568af1fa15a858244ad3e43b0f945c1c44720a12628c7d0a515a24c7ca3a1e214a27cd916a3247483d9030e234d190ad126318529e64a84445e8d3124254f322e33c648e10749094747511514634c579f215a0bc528a30fa8291213e28c3990d0e234c4982c9724742387d39ccb07107b29431c9523a12a5888b0952343a42c91125c254930473042343894612e234518b120e4746d8ed1f425ce70d11da2d44a95a5987d85c9d21f43ec5289d3143ec558a51625f85fa2618a18c5a8f32064a85c89513a2c4d111316a5687d8a3236224688930fa2b428cb51160c23249d32c1a2568790fa2d44583e8b51f63c47992a16a2148794a0fa2b4a32cc2544485c9462b43d51320e6f8be12a0e234ca51623f44f8699222b412227c5c9fa55852884912344748b11722b4e10e10e2244699f61622ac2544893e2b5190af0db2948c8b307b20e4b8ad05e94a558598ab254c50b92266f81a83f0e119c568852746b0a50fa0fa4b8af08512e3585986b27c314910a512227cb90f312e4485291f0b32346f8fd08d2c434caf2541344f9011a21642f84a9661663e8ab41c2cca30489c23f44a8a32b4e3))))))))
(br 124
(br 86
(k 8 22 0xcd0de19a289130c1154418fb0e71046e8669a22265882a8831ce43c18c6944435cf107f222578578632441268c87f0831227e8c51527584444a893154344679110745382a9f613212c8d08d0f6074629da1122347d88112221a498fe2a43144c833912434468831ba29c548c68e85386f089204ab0d90ce3dc728489da3148a8b11ae2bcb70832261bc6b8828823ec46c818d24d8318991e61162ad131521a422c912062cc2ac830ab206244639d62bd0b0379fa2a420c910f7394658851b222e5b8448f71e66f8eb0b72ac7890b206708668c112211a2ac8b21e384728fb0ed2a42a49b15e3dcb9)
(br 92
(k 7 17 0x1ae4c8e5079a2e4b8951622cc558a914e0fe46c819011ca2cc4d8a939c12a5f8b313639c548ab1e629d1f11f1960fe738d71d22fc5f11f27c47c3389f3dc2148895e0a93cc7b8688f51d2428424f3174174db21614e2fc419fa22a21446895444304468f60f658849a36878848910d72647284aa2a2bc214ab08d29c4f84f8a7374df)
(k 9 21 0x12a32c8588d8a91466f85493612a5986f8af38c4748d94e1be7584a91b40c254bf04094e27c518b310626ce711b0e32bc4a8b314e3acf704795232c868df22242c2547d96e25c598f71466b86788489b3dc23cb71462a425c990a935c28c6f0b31fc35ca70952fd134245f84695e26c2bcc3069464888549061ae4885799a3d42dc578b34742bc4689b10b2449704c88b1e44f8c311e10a2f85b9268988e9ce14e40c4b8a31322a42fc9b0db22c42c4a9668da0e1032644488d11d0be4f8e10c531c4984c88128c2244248994e47442c8f12a5485e8d119a11a549011d64246a9660a922435c838e71ea4c88992a2349b08511e11e2151b1aa5784689b122264578a325d0f09111e2644549f23610a2cc4991b25424c9709326c37c4f99244426c1fc972065b82150d10f2cc5f8838d60d141c8f0d12dc244fb2bc1fc7387da1e1bc4f8df28d170329323242124f91a1e43a8811121b65986683c93239c648f5112234a709f16e488738798f20ba22e428e70ea1545b0739c64695211e2cc469ba1664744f9090910c25b92a0ca20c4a91517e26c6492608d2544291b2023d44184a9ba11e448468e12023ecb72bc2444c8e71ba18a5488128d1f03a8d52247390721e3344288f88d9123dc8590f21241cc50629122f47908b91241c8588311e5485b88314e3848d0b711223c912ac32c728479da1327a8429d234419c478a30d12646f05f8da134728f50a31947488524c2344486d10a8887a84d11945c234590a3225130cd1ca464810318d305f3f51d21235c4748d0fd3ac2bca92260f14250b2543a46f83589519c42c7e89238443c7e8e11ec519ba12a1bc678e91c23944787288d2bc154dd2dcb1)))
(br 104
(br 123
(k 8 22 0x25c8193a29c488d61962ccf51d212e868538aa27c26c6b8a71d24085189f3ec43c4ea0e0fb28c5398613a29c34a161724a85ca0a20238c164204792dc7a8fb1668b8468429722d42049d0b32442444294e0ce1c4348cb25c2345a89d40c2d4954643ac6a840d071f66184591a3342cc6e8a7106708b916e5680988598625c6f9050b32b48087da0616e8b836c458d21e50724c27c4d8b514e1aa19c808f12324e8658b70f64b88289724c2cc629172b41c43c89715a2445a9d68f83485689b32c6e8b71721964a8338b613a7a87d8ad24c24c5c8cb1c241d1f097102419621f624410a7d97229c8b8cb20e12e8f84b9ea0c224464a120e27584b8952c4af)
(br 121
(k 8 22 0x6788393a8e91112e27c42cc7107364538559be19e37c8507510a8c8b70a911a464264b90f51dc888891092043d45c93a1ea428b343c1ac214970ee30c1123a90210a718428b60aa888b70a710a5185987111e16c3587714e6d8558753d5173ac7a85c91a08c7883909e0d68b85186941c45c83a3a0be2e47b0392ac2745588f1942a4518b937c234558a30cf1ec349051866483296e13a17c4489b25c1e48e85511a414a747c20e5487e9322e49304494e14e388d317224c3284747525c2e49b0b723c25c9d2d44246d8ab11125c264bf0d226c47cc310933433c5a9d211a8c90509d2e4950eb23247c7e8378fb1da2e4771e221a41d030ed11a6c83789724c3843f8812acad)
(br 117
(k 8 23 0x6a814839849255111c645c3a8cd0718630cb20c952328e85e84a99233c6a91922e0985784fa1e41c869173b4732064641cc990862fc318a313e2cc6786a9068585e8d513e1f8718ed2061da348fd0d719e85834a3e19e4c82751d324444b10df15e8b8aa0c640c2485f14e28c2d42f96612a418418ea6d84c8cf11f27c7d90316219e36d1d0d51b63b488a2e3580b50d1323b41f48f0ca1cc2648389521e788e30ea6c836c6917a1e26b82f9922c4678ed22e2bc9311d1520de5389f0588db43caf0389ba1b23c8c947c2a44e98e12615e418a712a8b98621e1ba538c71111ba32c7ea3e0aa5f82a96a37ce105d12a24c4191922243c3f4dd0e12d4ad0538bf42c28d0f08345c649031c20be2551f0dd14e7188b84aa3a3b44e8ad3ecab0d707941c638551f645c4f83384a9ca15a3c90d47c33d090838c620cbf15e43c97)
(br 129
(k 7 16 0x12e2e4598a916a4243248b85a9aa34c2a44c9b62acbf09728c444548b51662ad070a317217e23441952414598bd0de6b84e8b908f20e548990a92cc2cc2f946414cf07d99e0b2838cd15626c7191f0ab45c3848f2b43c47688a952204334851122d42d4e92dc2b4718b70b71168384597e0da8b8cd0ab0472544b89d43c3f95e788890ab1e48a84c9b20c43c4430b74042a8e30cd38438cfd0cb1467a8468ad1322ac5f8953b4254569d243cc7)
(br 125
(k 8 23 0x7499228c6f9110df3844484a962112828bd11f35431c3d4b91e247c2e4e117a3544245489d224454510b13750b0858be3744491d43c43cb308513a5787092e2161c26e88912e21e598811da4f84e8b30b32f4648b141c10537d0b17a1ea6488e8b341c2fcb108b2bc7689724c41c34c4983f0ba2e4fd0e12142ccd510723c4c8e30fd13a888a345c26c43c6b946264788970a32224e91d11d27c274428e32bc749861aa3a4888fd11d1663388f0a913a2e47a9be13a2c47e8a91d284858a0e1161744ea1e20e10a4595e67820c4ba1a3a43c5191723742bd1d20a1724583b50f2cc275112b412422c5d22e16a47847c3f18e45c8912e0fa51843c9513a8388b89d2b4ab)
(k 9 22 0x3f46f87e86624c2185c9c68e87e8bd16e8a87e9ca1e26b82545c8b738d050fd1724244d8a31e2678394339c6888424fd1c632c618d70f14150d11d36d1f0e30c51aa2746e89719a2dc7e8d736d010d73b416e6d8599011e2668df17e10936c788ea31c658425110ee334374f11963b45e88538d170971ae14e558c318e2d4658cf3d410a36c888b715e0f138c3a89b37d171ea698e906a9321ea5186a9b619e8886d96e0b336cdd111132698ad0d31ea15a2dc8b14644429c6993a1dc444db15e7680b87b1da3546e82b0be28c678f10a71da1a66b8dd30c2a4519b62b4639fa08333c5989f0ab34c274db12a31ce90408ab1726991f062895445091b2172354678b13d434c3b8f51aa458f137c22c22c428709a625c8c9fa1be214c11461168f8459e20be385090fd10a304518972028885e88b3b42b4af38d0f039517404878424dd0a938c4c9fa10f38c8889323a2bc5f8cf066922659da20a2bc589110952ac8b90137c414718790e325c648bf1a62ac5a9d209138c8486918633c404991aa2cc659e205d30c388b517e324538dd19e32c699ea15629c5a8b323e3d4db41c454668a722e4342fc43c690db1fc698d707f37c82a0213a838ab0932122328890f16a3342d48517a32ce90950b7414848b918e47c415011566c827487a026e8418bd126122578579962cc4d88a8fe42432c838d220e29cab3c420c6b84a8e616a475151ca41c478699720c341c678d71c26a8838bf11e20c538d31b230c6b95613233c699073c4434478d71e26d8698f123a25447849956748448d3126244588b9374fd08f23e14e6b9050d741c47c5a8d736c1a4599a610629c6995620e659ea0c74547e8e50f541c5386396e20e578c311517e3f4559ae15e8783f51721e23cd33b50b))))))
(br 114
(br 91
(k 6 13 0x214fb1ba8f8c90fb1ee5a87191a1924e88195a1f67488492a1e6212538ad1c2548388ad0692a4f108511b1028f8a911b2344a8e930424c569110e32bcb1)
(br 113
(k 8 18 0x46902444a711e1a65485692a2224d8889462cc2f4808ab2944b89f0c32063ec8386085d10a19c658a345c2a44093e0f255874972648225191d22224a8df15a22245d0d0ab08145d0108691a7b8559fa6a8588b907d2a42c4d50b927c37c8385c90a5588089f1622246b84f9565e8528a91722c49515a8285686994a1564685c92a0f65484a96215a29c8489f30ced0f5172334618a71da27c224888791023b4ab0a9294294608ab15222a4491a7985488d1072ac528a313e22e324548d920e539b613e22a618bd15a2e4588db0ad3542ac6988d214af)
(br 69
(k 8 19 0xcb3dcb9214469e60ab2e4fd10d3548082c479992788d7085172234e10fd0df2e4848d5204548549190e12e4ad0f308544c6a8bf0d24046b9151be6085a8ad152294e908d15a42c388690b32262b46f962205110a9162162278611111a41a48141c222798429f644c658d721209e698c70851027e9b21c21028b8b91e644441ca736c1c44346505915c788599aa1e2858898d22e42bc8988d2a425c8101942429c708692ad030510a5216308690a52043a4a90e12b505)
(k 9 23 0x1ee37c858d31113f4638558ad1bc3089f10b23e53a26202156638df0fb2b4c30c31f63c4858b317e32c809ce15229c7d8b111e26c44cad0c723e454b338432c568dd1ce3ec1c447cad3847494a20a0ee25464a2a0d217e708c9464698769be27c7384789f3f4b9029c56a26768158c2374228df1f647d070a517e1462251f1722142945e9521be5884548da221c27991a07a4649d3d447c8583f91f1f442cfb10b37c37c6307d1ea388859361f64684d90b2a4444610b313628c2e47695212656a3214a2ac5489b206378588a513a698549fa6b8648dd11213a5c8469620e61849509f17e28c8394a09e2e44a8550c26c85c8b13f50907d1aa31c5f88916222a568399fa1628488393e15a2c48f0a92ac47c2fc7d1864a9d624860838a361826d830cc121a818608892347d8f306214e7483c8f30924d840c7911230c7484d9e63ec610ed314858348711128483e88c90b2543c8a51362b44e8c53c4224608c511a29476a020e214a29c598bf3541f87b11e2165188f8b318a7983f88f8fa569c20fe1c46289b2e445c454c50fe43426d1b2043b4308e12c44640fc42a2e46c45d010e24545c88d91520446cb134ccd0d90f216a4483547d11b14a538df18a608808bd13a434288d520a548209721824148a91922647cc91011821f44a9da0fa1924488295a2743b4953c4224809fa0f12742f48910a2545c8a914a23244cc118436c748b918223e2e5190fd21a464d9109172335051051be1fa4da021da569020f617444cc123e1e63385187e10129c5f9aa08120a4e88937c2144549d1726584e88923c37cb50853f4e104096a1e48c8970ed2cc8a8569461464288391e26c23247cc915a3d4748f12751109b1fa12a2e4ed0c212a3d4a90f521a708699be15237c4aa2a1be274428a33ec1724e907424434b52c45f))))
(br 89
(br 143
(k 8 20 0x738e126c8590539d173c45291d15a2166e9051ea2c45c8e11f40f140c7d3643747091b0953c4569110708f11851d20a1ba7a9161ce3cc838db08b45c36d1b10f3ac2f98a09315a798d71b61e2738868bd38c25c569c2136828709ea378808809465a86c8529e21e21250120a2362bc8b86d3d49908c9d635c3ace70b536c6a9070d93d42bc5a9c25388e90d1ba0745a8cd11a3dc7a8e1102848388790923c44884886a09e2944aa220f22e8b508128c1e2338b116a1e4d50812b4fb)
(k 9 22 0x118569264446586287499a2226e885a02122264889e22163c4888a71f66c87d8a71321bd052f42947586ca3a4448593e2161fc5688695e29c28c28c568fe32c578f545c2b48f0af3a423c748ad2fc2d49f3843ac2351705f3dc3783315e1f64986386f11e2bd1d11b12641c8197e1ee3d8248fb2124648b8e10be4f99221e23c40c9f15e29c19a819ee34c4345c9ae2fc1bc469091d63d48e98e24c15a259111721ec5187093e3c46685191a8b9da21621a7d8d90ad40c3ece110732c42cd71073d4434569da18221e4f8af3ac42c758fb1ea638308310a229c6e8e1182404e30fb1e20ac448c11ba3ac7183751b1e45683c8eb19a2a4529c28b84b8c711e2fc7d8af24cd50eb16a45c6387f11727c7d84787f1bc1fc9706388545cbf0cd116578768408891724f8a5126878608a516a2344c8e3196216668c541c2bc469c20af12640c3b9d23ec768499825684a881a0e2bc638e115a6c9e606f16a8e8af0bf222404789aa29c35c8b8f63dc34c5fa0e17e3dc8f1071a4244448a515228c478a7132858465171da1f43d8b543c2d42f8a71c24f9b622207d444f10933ec3ec759071a43b824c8b3dc38c8521208e13ccb09f3d4b122c8b3a4788d32122642fd111061363388794641c18287a0229c41c3a451a1e2786087527c2d443c5d0671f45f0550d627c244973dc2142e8992bc2345189f14e2bc8b8f611d16a4986b8be4447695a1e22124f8ad32ce70cd10f20440c1c4ed1ee2f89111316a425111620de1f44c8b5404444589011aa0741750f3ec3347b9c2095172768e91c24582e44a8810e28687d96216a7087d90f2264445698e6e82f85a8ce43c20cd31722bc7088b39c1ac428a30da3648688b3d422c668ed1ea3ec4c9031522bc2a4e12127883d4b509f3b48489936ccf))
(br 109
(k 9 22 0x22e152274d711b1dc325071ea13a8890b1be3e8f323a3a41591118e3846b08e2222f8358b220e3882fa1613a25c5289f4742222f82f9111c51f06b0ea14a28cd721623a2f8ca2221562a48c8a345c2f91d38c2345a88f93e20242ca51dcc511123a2dc294358cf21a4051f05e1e64746fa260c31ace909f14a05c1d84716a6e8518a51dc2950b0e71ea444798718ee42c7485589f14a898be15646488837a3a6b9121923ac788f302e0ec414798be43441c304d737435c789191ac2166b9d222e3cc7b8f11ae3b87490718a35ced0a513e3a4579c64a88589914a1be798b52121bc294708b513a2a44ca2e1222a46788920e1524a88993e25c5286288b2164e86c8e12d51d0670d93547e8329820723886ca0e22e4c88e89d3a437c7b3b42947689f0892a45586f4142246284888d2ac4c84596a0b22248790b2746ba225f83b4739821a41a881076a024341a9e6324214e10c14248c842d1d22a364829092322447b0ba202232828e12642fc7a9130ee6f8849151562745a8af444254558a521a27c4c8b53a41dca32e434c5285c93a334294f11ba19a5a8389ee05b2242fa120922943889916e6c83c8a90f3424748f73ac19410ceb1721561acf50ee6f8548dd1327e8888b90eb225191130d226448a0e1d6374838d91c639ca329c2942951d16a07e558dd10919e35c8ba261ae2645a8dd19e5186e8e91ee5b8df0ab16e838488791c25382950f38c2ac334c521e37c37cb91ea1d45b8e314629d1f0750752742d49914e38c5597e4185b84f8a31dc324650751046c8539131724488f8229e63ac858ed1ba2247e87731443c4a8af1be3dc6790d0772e5190ab14e274488991b2838f10370de29ce90788fd29c518a906f2acd70751e24545c89313e28c578a91320d62644899a1722445f1d27a85787513e2ac2a43a8fa11a2a46290f27447c9908121a8b97e13229c558a30732dc114af38c8f)
(br 129
(br 87
(k 7 18 0x38c3547191519a568ad0ee3f4d51a633c668c941c22d010ad0719fa3690937420c668cf1aa42c7187d3d4374698fb19a3847b91e14e2245b8ed1fc236184e71f63ccbf0790da12a2246a9fa4243f8cd15a6583a83b96e2641d49513e7582242c90d1c622c7498226414421a2a01a384551fa25c4e824c612a50f0e11962b4b9)
(br 71
(k 7 15 0x3cc8e90b1e2498f51d23c4750c319a34c749561b23a46b97a0be274608f14444c82a885222254e308b9822ad050a917a2145a8ad2dc1c43784c9023a45b8f112a0ce5488f8b71c60f22dd17304569aa12a2745484ea1e2fc254f70878bf1ea6c8a91fa5a86095a7687b8798f747c6385396a35c569c213e2d4374789462646b8a911125428c54a0a2b4cf)
(br 121
(k 7 18 0x890ad05f2644691915234cbf0d322e375070772541dc0ecbf2e443c234ad17247c7a84288d27c2e45497e4d84b8b90eb2162044a93a29441c8f8a527ccb09b2dcdd232434838f10f24143c4cb1d634c708c912a28c2d4568f53a41b45a9ee0f117cbf29c41c3b84f97e2a44a8b91462b4cf)
(br 91
(k 6 10 0x65a0a788d70eb4047e87595a1321e2569da23e2b44d8d73ec3c4f707d14a2b47e822688905364808fd2f42b4ed38c43c2ac8914e38ce9)
(k 9 26 0x1d242c1545493e2b4f11ba224698cd1ea27c27cc10719b28e86ca3219a3ac788f5264444d71521ee35c4f9d221e8086e84489932c348225111324da165e820a609ae31c2f49916a17a668b913e42c698dd45c1fa6e9070eb1968b88b88d23a718539ee1c6254f10e334c6c8e932425427ccb0dd42c294f50a338c414bf1ae1462944fa3e13e212444a516a17a518719528b88891913e7487888d23e3dc26ce9216434828a92b4d50c717235c548cd11f27c27cf70b94543f44311f29c35c772260993543d87110a4447e8a909d2e41ec38a1e0aa414a345c32c2a4a72b43d4538b92325a9c21073241ba649d6444444c70c914e6c86ca1619242c839d214e1dc4589f15231c5c9c21c62e4449a65580ac4c8671d65f87b0b53dc2f85c89e0b945c7f09743c3dc8b94614a45c518e913243cc70b9182374658d51d63c45193e14e21a75a0e0e22e45f95611a27c5485f0fe2fc879c61aa46c3d8711321aa748b91961d63f84c9091d25392a10d3644448d0a7384434d518e1aa31c992b4ed07d20e23e4488388f9ea4449b0dd1da4a8518951ae7d8708a92b43ec7a8f71da5c82e4852221ee3d83688546c3dc7110528c3b4ad29c29c4f8fb3a4c309d12a1f65c84f93223a2545c96a20a41c5c9521322e422c9f08b46ccb0d922a5686e90b15a35ca333c0ec14a3e8893743747d95a0fb10f10c9b0ad0ec238d71343a4374ad1f64646b8be1d235c710891ee3a43ea021521c43391b132224748ad0ad1328684f877454475192fc4343ec36a224048c86b89d15a3ed1d1fa5c84485f94a3b4699561522945c8dd23a3345585589d172878d320c1ec2751b0a9172428fb10f28c748a511d15245cad04514a8394e7384a8e70991aa294888a335c304558a3106474dd0851465c87a9d20a226cad04918219e47c449321c4428ad2fc93)))))
(br 134
(br 121
(k 7 14 0x32c3b8e30c70ed27cbf1466089d1923544c93615e4a88b821a3a2244a94a2022145785792a3d4a90c10eb0da6a87511a2541b4a529c2542f8cb14a31c1e47513a2327695a102274548ad12a4782046f15a4442743346f1be31c8891946c43d051fa5c8608af146474234a70c92541dc4594a1365c9ba0ee23c6589b1722b493)
(br 115
(k 7 20 0x2162c42b4d904f2742b44e8ee11233817c990ee768858b134c2b43b9c61c62243b8c73dc0be6390f1c68086985691238d150552322e4568d90fe2c85686f9121222b4bd0b9214468c617221e3885c9223ac4c8b50993643751120236a123343f877112154389151b221e698fd1091b25388491b2e43545c91517a3651915a0ad274e105f23a5a90213629c588891462e49f0b11c629c619160d92b4808bf1721221b4888f12025390b13e22caf)
(k 9 23 0x47c849aa4149515e28c27c9d1521ea4684f9051c64c82651d1ea34ca50d51b27688e8a524c2644f8f11ea3b47e8d32c447ce10970c9232152378cb09620c698a507b26446c9347434d070a323234c3787495222d0508f23632c36454a3a414364953b4cf05f05f47c8388b0932541ae5890738d111110cf4743248892a27c3b4a71d25a86486f8e315c37471a3a1143d91111a1ea4c86094a1462a4d70e327c1365e9113ac324519191322bc5485185b0a313457a12236464f508b444d50fb1d62fc828759fa3c4668c90f134c6e9621ea2c46487718216c8088c8911621c64c99614e78845899444444a31267684c8cb0a713625c8508938c6b86a88d17420c6708320a2243b86b1ec22d11385170991622542c49b0590aa44d1109507b44d0511a1131dc4585e91234c7188891a414a70448f13744a9010648b26586494e1c44c8d745c424194369122a412c990d923e3889320e0ee698838e320434c3ec8945d1d2dc17c268650e21ac4a87710611e2a44f83b8d9254418af38c41c2bc9511e20e5a9051c274838c5e9122c45785a92a1dcdd10f1ea1ee23c4d0a91dc5185b16e23e499360460467a84e9091b2268519070f52a45b06f1dc1c51f0748565794e6183ec8c8e93843a4d9222474385171aa22a71887a0a41c354748b73dc4446c8b71321b25a8e115223a499da1da474588a5119152708264652dc829e2568829010d73b443d1710f3f43847685f08943c649be1be1d46e87e8b122c648cd3ec34c2a44f9be3ecf52e4072788910392a43c8d50b536422c6c8ad1aa2a45b9321e23085a8458722a43f8990933b40e4dd4043a4808374933c43d4991b22886c8912025c86e88e8f53a45e88515e2e4b105f11633c3f8b105f30c154428d51d22c5191ae25c568950eb16a374b708b0be4fa221ae22c294828aa1be1c44c8e930c136548fe1361c44192e1d22946693e0be334418b94642a4ad3850b)))
(br 139
(br 99
(k 8 22 0x628dd14a2044a8550620f43c91b17a25c428809091c28a86d1130ce1e4a907a8c22a45a86e8da2442a85193a0a94247ea368785691122a75879956202204204f3122384224708910b2658fd0ed1c24c83f4851328c83685928c3d4384cb1f6588ad1011625c99a1ae2362b4429c61627a8f70d5192798df09b1727088f9051ec8b1111121120fd1f0b6214568709322c44987099611e16d192dc43c2b4518f538c28c9b0891368884c8b11364584a8ad1128984c8f31467d8528ad1523d46b06b1265b8519060cd2f4368a923cf1)
(k 9 21 0xc51fa424648558d50fd324eb0d53cc3ac2f4c91626e8588913ec126408bd0bf2a47d9da0ca1cc3b8fd1aa22a42481152708354a91123242a4933d43cc898fb2e41643c8950e212a448b10e732442c8f8593843d437cc520e5482b49335cf11d4808f70c51c218a8c8eb1ee39c6987a94e2b45c8758789127d8848848b22645486b0fa2242fc8f0fb2b44a9aa11913c828408a9404788ed1d62022ac498ee212858758a918c275150f6126369ae07707d902888f12123cc3186d12a27c891726ea1e03b9da304d717e3247d8698d739c35c6998622635ccb0591527a8789ee1a63dc899e60629ce6984d9e61ae3c4790bd264d50d509b25c1ecb91e22b4e111320e1ec6591b07b2443f84884ca1e2e4c137c8b073a1224cd52123848090246426cbd0c90e62e4499ea07739cd305c9021ea5e9ae079212224772167885e8a71023145c859232768409010f12b47a91918c14e7e91504b25c3f8b5122122528b922c3b42f4f11923dc5c9011ea3cc6d03b14a29c648b927c1644489f1c22c48c8c93ac27c3ec810b23cc2d47586d15a3c8798fb20e424c90711fa5c9ba112324848849ae11b4250717246495334226608788bd1ba448808f11c43c4790c122c37c6a8d71fa3c4910c91be374b10dd1e2454459c21c21be7e9070dd3dc7986fa0235c810f31e24c96e0fe15a428791c20da788568892322e50f0850f22d85b83f94a2b44d8ab4542f42d8f10ee354798709ce1e64283d88f10a354899ea548548c109f3dc4a8cd21e7588f8e713e3ac5489505d1dc1148f19643d090791622645490109f164448ad28c1e47089525ce3))
(br 99
(br 120
(k 7 17 0xf30f2758d71c60c48083c9f60f2898e702251537c219110433ec7383147c47c89820c671863ec89a2a41419cf30f22a8bf19c3c8ad05f3ec17c658ad4441e42f0761dc1e49b0950c447c4342c878588791132943e8739c630c4c86f8e72165684c9e645864899095126444b103492a6283cc950d65284c8b71d254a120aa2b4858708563143187116e26cf70991ee2b48f)
(br 53
(k 7 16 0x19241487909226192798448f309b3248110938c414808d21ea2b4718c9212588829152125487d8c92451510a37c808cd16a13a548459fa4242d47a8e31522143ba363dc2c50f09d226659d21be1fa8f91d16e3b423cf30f332ce105a912234308b720216a3885291f1562d4e10b723e648fd4442445489715a15a46ca5116424d9)
(k 9 20 0x325051d28d882a3238c39d1f1d61d22047aa260c3224f708c89b3dcb91191122e43889142c144648991d223a4642290b184454591152a4388811227d8204388ce46c27c8b3f43243ac8985516e274548b53a47a87a90516a3346a828889102184fd19e1f6548b74643347e91520a8596208a1724a88c8b23243482a88e8fd1ee4d9050c64084d8a52362dc4c8621ce33c3aced1f6254710890d28584a88587124c7a96212639ca94244744742f88f204288a90e23acf30e322613a7b82c85b97a17e408a945447485879902164224a9424454454ed07a1e62a90b1b225cf510f216114408f30b28c88e91f16a3745c8d73f447c408b10e91725484098a1064885b94a829c23b47498a2c42b49906d2e42e44c8e92546488488912a4682f4891724d85e8950f2214488e221e12e2e51b1d63dd1908b1e617c255092d44244582b44a97a589fa106114478bd11238ce10bd3642c413c2a91217a3c8dd0f72b4b744443c43c7b8df46c43d1909219a2051d0493ec3148589b44c1325e8f50922045f8450da8f8408bd0b22f85c89b22c2f4e30b50be38ca90a917a5ba020aa1964582b48b39c6b88c8671524050b07d91647c549c62166682b4589167e8d90898f31ea3648f9166f85e8d920a444790b52322646b8e31122e4428859011054647a9223a43ec791fa0f2464749528d85b8708bf2944d89f0ed1c23a48d9132c5090628a5192255093ac7f07991212a5f84d0bf0ec2c82f86b92a1343298a1da35c710fa1e65688f88d9ee3cc758848b71ee898ee0892fc3b8b70fa8085f8d73d42fc3b8933742244a8710ce28c5b87d3ec454808fd20a44c7d8b720cab)))
(br 84
(k 9 17 0x13e2d4eb16e1aa5390f17e20e6487590f20e6c91f1263cc569aa2e45f84f9b22bcfb10719243c7a8d915e27c3cca730c2fc4a88291d12a748b92160ee3ecf30fb2b42b50733c33c7987994e5f8a711e464899010f646d0f0952dc174468b541c13a8a846a0e13a529f6698698af0af3f47888c84924c8787890120a608579b21222bc7a8d923e33d070ad2dc24ca337c3c4708931d24047e88e9ea3ac49a1244c7d82307e16c8e91b1ea76849a0e1011c24245592633d0b0fd22a46c769b26b9ea44c578539aa2b46286ca0a3b48c85796e3243d47690137c8391523e71817c8910b2fd1b1d2404579190d5424758e129c20a2f8828924185f8c52121fa8f9011f63a51d08591b23e539ae13a3c4408e12b44740ece111a3b45297221e2125c88114a3b46490723247c8a90138c17cb539c1f44489b16e33c2ac5b9d241c1624489b42c26c6b8cf3b420c449ce0fa225050df0ed1566b91e1ea384858f11fa1d6808e911b0be7d90729c47c578d71d646c8990716e354708ed38c28c788771f641c3186f20a1e48588b2b4bd)
(br 79
(k 8 18 0x538f1445153851f15e0fd384789ee1e666879a1e1e21e5070f333c1125386d1a67a8678a71ee3ec658af21e2d4e90f308112a7d85c8c922c2e48f8cb20e324a708f4247b9ba20e768212538f31d24e8b512a2c4649d620e42c589130961743a44c9da15622c8d9921628787a9720ea5a8a337cb11723a48c8cd2023cc849071e230c5790f22a3dce30788c634c588698e60e63cd190b20be3ec8f87320e6482f93210284837c9d2e4164a30b938ce7028a1e47c8e8991be3c443c8914a6c87691922612c7086aa3e14e878cf01539c8a8538f518645475a0a14e44c30c274744746f8e90ab46c4750719e11b29ce70b53b4c90e11321c2768b142c4048a9131da236858859d21d2788ba0d318c719131465287586c88918c4c88f9921b2538879d209a2251307d28c2c4e3444bd)
(br 121
(k 3 5 0x3ac848af23618c424b5)
(br 74
(k 8 18 0x15e29c3a4eb0e942441c758b916a6f8d90e938c1d68f871a364542c4698b71c6415070a71be859133c42ac788e31a68782fc6e96224c838789aa1e23545c8d942c41d051ae1a6558b73f42c43a50516a3747e8cd172162788d90d32264744c888a323f42746ea123a4829aa1be3745c8d942cfb0b50d522c7e8eb0c2414f71151fa196444df11135c7d9070d214e3b8b721e1d2464af16a2e47b9da0f73a4788b51d66787e8e909d3ec719fa2448a8d510f3c441cdd0f13042c44c9d68e8789920613a48c8c91e27b82b44d90743c5b88b0eb1167e822cfb20e7184991311e7ba221e234c749131d61a42446c8eb2243c49942c3ec35cfd0dd20e2b46ca22222758699e2678448c113219e5887599219e7887888b32c3acdd0dd34c22ce30c9126464f70eb365050c90ca35c418589561325a8d93b4bd)
(k 9 23 0xdd1e23a47b8b90f12b42b43c8691328383e8ad1ba2e4fb0ad1363a4558810452e44c9fa3d43c42b4789622642251d29c5a8fb09337c6e8cb19a354769d21fa0e6769b20d94748c9131a63b4789153847a90119215a35c7184594e23c578df16a41d111191e2182104308911d62c5051053647e915202136274538151622641383a4890e44047492612629cd947447c7b8df1ea14e8987895a3a4758569fa14e8091538429c4049b2321f446cad1ea1368a83ea0a7687084489722a7d88a8af3746c8589ae11229ce308937c6987b9162d51130c3a47e875a021fa3a47590113a41c46ce347422c4e8e34148a87d9070c222d1109d11e46c719ee101274ed2dc4442f8d91be3a46e8d706c9aa46c2b8811f43286b0d7136374830b71dc35c748f51061321a44891932c6ea3a1b216e74874a3226c6e9120df1ba3a478a3a4783e911136768748b12322346e95a6788e8708b723a4648794e1f68886aa0e16e768d30fd1f637429ceb1da384d708f1ba1f6568a737c474879110a33d4648f12020b7474889aa3b4839c608921e618b71e2829560c53f43dc35c53a1e568dd0fd21e7a828d1f4046986587194e2046c9071e23f480a3211215a40a2a11638c1d8770c634c4ca3a0fa1d6454ad3b446c4c8b111b19a4089110f1be3648d912294758588894548ea0a7383e8498ee23c2c47115a1be448518962265284487126c1121e4749c22e8568d20c62c42350122622c990458e2184489011ee5b8348990993c4a70489ba1be748449f61c22645899616e17c788591226286c85a8fe3883885a912538558d923c56a228597a1362e4718450b920509)))))))))))))))
(br 91
(br 83
(k 9 26 0x1e2284488698f116a284275190e51f2274c90c92445f0c90d3244568518b51ca3f48110d284430f90be1543449b0fa1e24884899a2c8808f122223a7c86a102244508da0f11b42acf91e4154489130fa3e48e9521010c228cc91e20ea43ca910f1566888c8f21567c8f60ab3145e8cd1923449907d1220690d42c8a107f17c54a0e12a2a4f90658f917c791328485486d16a284669d20d71b43d89f1be2ac3e4e71191f27785595a0f68b90f36436c2d47a8d52026c86c9ce0c6848fb19a1f6698698e72327c8569323c43c4848ea1a23bcab0ad1f68791219244c8385b089895324818e90de1a66687a13a34c739421a68b8518c904744c650a13dc39c830df1a63c8669fe1a63547f8811ce1ca3a82f8791b25e8698e727519075102264f106c99241c7a8bd0ea2843088110639d050f51a241cab1130ef2262289943c34c7390f0b60c239c2d8562ad1f304f10f22148890b1f641c7f8ad19a304868d511f46c40c364e71e63d4748da1422d8df13a1c613e6c8f112a35486a1209f424788d922e4886c8e91aa5a8348e92121b28d90b1f60c64886c9e60d2509fa0e21a4464591122650f2942046c8710d21e43eca91052444483c47f881206629e60ea2d44a9d220a4645a90f1f63d46690923c3c4878fb2643043c8a545c3a4389567584587921e23c8d8b50690b23049f15a16a43c3e4792741f67595213a5187d90d21646c2e90f10f28c669121ee2225a91b146508448cd1d24143087d22e4d9ba13627c3d88f21a1f21a8cd10d1fe608ab0e71b24483d8a9156878f10c145c45c5688796a6e8408549fe3544c8891e22ad1f0fd2121e638c9f21a36ca504093e2944d88f1321de43c893ace1)
(br 77
(br 106
(k 7 15 0x659150cb1d27b8a3474528e10af1be418a346c46c5185b35c2c4ff0f712628ceb0fb17a2bc65a2e12628c7b96a1f624cc30890893ed1f2043188b982254385150892f445c8f8eb1dc4f8d90649021e4e50a312e6887483f2d4244758a3434e30f51ee20e788cd0c91e211ceb1b21e2639191ba09e28cfb0d91464183e96a89847c8906d1d64e87f96211244cb50c716a28c828c912e3e83c95a29503)
(br 127
(k 7 18 0x7a93a648fd0fd214469011e2192434890a13b4454648eb3843dc4f8e9314102898509d2224384898f72c4c10c141428ca515a13e22c4496a089182285131ee414284e916222a5a8ad3441c4448410fa13a3a86908d0ea408a515a2d519069102224518e11062b4f9)
(br 120
(k 7 14 0x3dd1b0af23426446a1e468af1263d42e8751328b83a90f11a32c888e723644848a0e1ea4347288b1f24e87a91120a528488c510230446c8990f2745284b9c614a4c88d47c234384f91b243c7d846932568328890892941d4ad08927503)
(k 9 27 0x669de1822bc7b8771163bcbd1051d2818578ef3747790f3648a8eb1f6374408cf1d2324570572543b4778bd122264748951621b22c4810e6304648ca20620e4093e1ba0c13748145c1d239895105204df0778ca454e10778df182448509ba2d48a8e10ae688818fb21645c8f9ca1027c88b8f90e93bc8a8cb00d1f23444b90722e798cf0e93dc2b4ed0ef3ac2d4e510f16a3e4728971f6818728f716a16cdd20a478778fb1ee1f68b90f03391226438a161126790708b32c42cdf0f90e92644489720e205030890d911c8787710205e3dc7a9171c24648319e25d130ed1b21f6728a522e3842d4df1ee41c790710aa1e4748f71222d4729d66386588190f1113945891d23231c739011be748ad1171ca62873a0e3043ccdd1032221d2728b1202334879ee1222845a8dd1822c4529ea18e8288f867a2641c819f24e84e8ef2066b8728e70e73dc394d11be3b4798a50c341c8986f84318233cd708f0d635c3287d11a2f4899de0792144487d12a2266383285733431ca51627d8414d91ae45c708ed050a2e7298a11a2bc708b518a274f90711263dc3488120a2c46b9ba1de39c39c7c9ca4146b8d90650d6294e147d1b0bd0f9236244688c13142f47d07c97a6b83147c9e61f477a262263cc828e513e404739111f6204e90348838e25e8f31d22224490514a8f8488c91821748086b1d2414630e516a46c9911b13220c28c890f222a4088c8b51dc8291145c2641f43697a1ae4e8a50c930468a061222244c88114a1e4369b211516a3ecf9222364ad03ea3e2941b51715a709c609d1a2898410c91ac608e5089102668648912547b82845e91f08a649461828283a89d12a12a274810e21fa509d20b22444488d1928886094a1463a4388c9112808708418fb394738f30653ac749320da43c7e8910a128c4c8c92c4314468dd1c22f45683893a18a3f481132095244893e50d))))
(br 81
(k 8 23 0x7d4744686b0ee11a388c907720c3847596a11a7898a39c3147383b9f67c8788833bc20c2a47d23644c798f1162274dd07d09d20624c4c913315051fe0ee20d0b0ff23a42cf50710833141f441a3a232858f11fe748718ef19a3f43bc71a3a374679011b63a47390b1031de798429fe216264679171fe3cd131130ff226718ef3d48906c8b21ac18c4e86b1ca3c46518633c7084e9ce3b4464710c509945d1d1fe1c21dc778819fe204548fa6b81c4c91d22324089911d4243f4611f20d74741f85b0ee3e48298221247c3b8c11d24885291723a414768f73c49509908e204298a918e2f435c5f0473242f48b8ee43439c6b8f11322d46ea3e0e518e7a8c51ac11c45c6f1563dc7f8a91ba25d130e51b23a4808829ba384374d720c35c6e9052c4a108791a21e3984888521e648398f21566e8589420f2334399e20952ac5f0789122543b8a11ba6185590f35c43ce10792125a83b91d22e2841cc8d464d1)
(br 113
(k 9 20 0x2b445c7d08b9b6529050db1fc2741fc890de344ab03f1563d4658e70ad1ec648b11ee4682b4528fe18c910828fe32c3588915a4c83184f0ce17c828bd2542b45a82246311a5491b1b640c2146d8a92065288488496a3145292a16a384b10a545c8307f1121cc4a8913cc8315a36c768f320a2141fc630ce23e558ff0d60bd1fc5886f11a36ca50f31cc2ac9d11f2364a95e898c511247c488c722e2d4404448f12b436c991191da4a834880952224388911321bc9d0c10c9394b11170af414568ab1d66c86286393a3ec5a89112a206578d904509e58a361221025789915a8a8648af1e23dc7d8b106f2d4154ab06f31ce923c2543bca920641c8f9170b12d43f86f1be2ac254848f120e4048b8eb0d32ac3ac5595e4788d9111621228e88520645ca51090f22c42d48392a45c1ed131560f620448a0a4e8ee0f52124a83594a0da1ad1d0ca0bd254710529960d44446d1f4254628f6454474dd07112a688789091523648f07345c3ec4a9d6152344629fe4f8388cb22218a45c6e8fa19445c389a209936c7f8e91e645c8f0630d63bc8b8db22424447c7f96a294830f322e3c4448578a523a3192a11e3147881723a46c3f84a87e2348ba2613245c18caf1ba5883a48f0ef0fa418749121de6d8278af13e4a8b146497)
(br 65
(k 9 24 0x1de3a88916a7490720a1f44688d91711a3bcab0e92a4216678ef26420a4c9ea11125c5589947c1ea8f8ff3ec13244a021ee2bc558b51c236c828b10af152414ef1f615e265190734342ad010811222a45a9d24786691d294264e70fd0e7454848d521e45c3f4669da3443d4d30a537c0c27aa0e2221925588a91e4247c9de1a28d85889143437c6d96a4a8415011c244c36c1683d17a46c4686d3d43fc559151ce44c398369ea768528e14344543d4890da30440ca53a43b43e8b50da434f70339923846883a9b2206528cf3bca10ed1a2232729131f2232708df0ff20e7388c9de10a47880a3e1621a62c43aa122650d0af1aa1945a9f6568728cd1b21227686c94a39c294669d20cf284e109110941c8a9051c21b87387d109474708be1327a8709093e40ce8491d1f242c528e91fa3d4730f51de1f2768d321e3f4408294ef3842248c9f63942c4f70810ca818409d2578508b515e7f996142454848fd1220f240cbd0ab20e54850982126244468951b6304d50899033548d8ab2bc46ccd0e90be2023d96a21e10c6788126436c1b4489de232818d922e528548ab3e4122558a5434d70d106d0a65789905e1b240ca508514a8c83947b2d40f67b95a1de44844a121262444a9fa2327d88c8af1fe4b844847a320bc3b83f4ef1ee558728d11ccc102a9121144c8d511a2b4224568ba8a8738ad0e6414559f26284b88690716a31c2151328431c930770c63eca90a922c3ec285132241dc3dc839422bc384ad1561ee7a8559b64351f0f71562a48d09721a2843996211e31c468b11422b4828ab45c2a47d88d1166f84485488124c4788516a11e5688d43cdd)
(br 74
(k 9 23 0x47413a7591b19a64855932112579e2226224910f30c944c25c891322bcd11f6758b51a6414668d115e1a2488789120eb324991e43c4a10eb1133447795215224cd70f106b324409821a258832443cf13cc1fc49a0a1266a86689742c4c83ba3a182588ed3a418c548bd0633047989f1625283d4c91d261820e609ce0ee27c1849312e7d8d10a941427c3d8933c41ea468792bc27c913e407d24cc91da3bc2ac2b88110f24ce90861e63d47589114c35cf909322a434878f71ae7d8429321f23d48288121a3cc630568c63cc668931ea3bc4c9e220a13e7d8910fa1227ba260ee314238e915e47c7d9071de35ce707991218c4c94a1da39c638e51be43c688d522635c7d986888748839133347986a8e930c3ec910b52b45084886d0a621e2b85f34415c2d8590da204cb0f311523c244f13bc28431cef18a41ca50658910d43e82914a334af0a51623e44c89115e28427418c8930423cb53d51942c8d86da3e43c7b8931f610c778578a60d68c90d14214a10c4787f12e24ce90e91ae1ae2244312e318528fb3cc1dc7d8d731439c8e8a11de3147da0e1260ec8d8d50363e47986313261843cfb1e61aa36d071ae264eb0f91622d47e8cd18e3947788f2b424c338c10d611e54849871354d108d8fa2a43b8930c93ac41c1d8ab13a2c83acc919c174d544d09)
(br 59
(k 9 22 0x930790fa3a49d1d22a47d91311a449073cc294828b111a778829b621a414e10931523a43a4890892944884493e8e82ac6c9ae24c469031e67684489313a2ad170931052745a8a913e7c8548910d232427c529d28582ac589121d24e8a51ae2a42a452a1a888fa549ba2243891921a1228386e8a924c44cdb0d720e234549562267d8b50698fb3748493e192808779ea0de1e45a88d192404b10f11123ac4989f1562448590d1523ec16cb13a48f10d0f2424748a91190e12a5130899522267e9151a6424bd0e91b627c548d20ae44d050e10fd3748107a90944c8f8638ba13a47ce93241ac8296a1ea404748e71de5894211236c5888c986112358758f23648588fa061da3f4691f61e2384378ab1f68984586c8911c21e952568468849422445a86b8932b43f46b9521a64f87884895e2b4558f313e3e47aa2611a1e25083791e24c4f846956778558a11523bce93441f27483acfd36c3cd05126156818638730462745583b3bc4147489e2066b83c4811d21ae298f91e43bc3e4d71b647818c690a623c6b90d0f11563847e9026686b83b11e5a84083991a23c3ccbd08127c4587b073245070eb20a36c7e8f921237c6b8e91de21e798d6212214458933ecc504e9d213a44885089192898b51a222254854a0a1525684489d1525884789d20422e319130f63cc3a4410c913c2d4cd0f31e4910b118e45c5e8d10b12a48d1091d2414548d116222e3cc4090b2bc8987927c334208b11d215a2c4748d347444ced0e145c11d051e61d2858238f23ec930af13e2f4548c53e4cb)
(br 101
(k 9 31 0x1e63243247687b45c588e704492e7c8930f911a258730d23cc44c670610d6208358aa1e6279122c42245289d18c6b8448b145c868448e139c4c84c99e88845827c6b1161cc404458f9154319121d84b89f2263e45485a8970f22c45789d1a22a47c9122443149314c2a44c88e22a324588f920240c8d8ca12625c3da1615282830865046c6b27c8906b204238358a61122c4748ea1123783d46b1ec22c730c524d1d0e719a116448931621cc7f81147c9122346a95e0f92247b20e1948284ba162c812c3a8990c61bc8910221442caf0e613a2447f8f60bd2249317c13e319050ce14c4147b09124c6986992e1cc0be498af3dc1cc7890d18e2743c4a944c1cc4f8931ce5886989113a2644086f1ce294359d25081ac5785f206126448790343987b02f8f63648a88a8de1ac3e4af2141e4972b42c43d84f8730f68883d89d19c16c499c221235815d0913e2c4709161ca3786e8e51525788484c91f444970fd2063b4778a91ca6c84c88393e1ac398af12e7a84f8890be1bc2247b08125d0109d13e2222247a92e3fc378a53a47d1030823cc3984f2162645482d4d92123c86b1923a47b8f90932c42122a47c8891c215a261128b85a8690da45c40a3209e1e4768cd1ee2c48c836a0a1ea244579f20d68b83ea123fc1cd0b46c2745088113e2c454893226226708498730d63947d9924291e0c60bc7d87d9a60e6264cd10519a2982092611e8188282f19a1051310542c44c668179032b44c90b13c1ac3287d324404284e12c41ae728e11e40f25086b11e798589031ca31c498bd0d620e4f88592e7a87a84b8ca1ac8588f3a47f)
(br 71
(k 9 21 0x6d8c91b2192364f11fe1d624c45c9915e0bd36ca916a6b87f8d73842ac3c8ff16a3247a84244c9ae324cd39435c548993b41b6468b513a46cf30e51ea5883346d9e63951f1131b61c26b83c9b23b4464889091568286da1a10a2345e86993e80876962508488990b5464264793dc5b0ca1e4284d70a147c238ff0db0e1414ab0d71bc2ac8d0db0db3c4970f332425c6488511a1bd1911f0d91b62bcbd10a1d46b90711a698488d70e6394b50972c4d10eb1da35436d011c24246c8e51e25680f8cd12e08e7884b9420cc44cab0ab3dc358788ab12e2d8274f11bc25c899091564447b90b1ae36c3243d1173c4304648ca8783c85b15626450a0a20a588578829422ac3e8a93cc1bc4f8af09d25c25ca1464ef0af0f52648f83c91210a5689f3ec2245088b8cd25c698f716a35449905066926558224768d9214ad0b510924c8b93e0693b48f8e51ee4e8424fb08113e4350f12e2aceb11d1da4147d0551a61a4414ab0fa5485a89d2222ac4f89320a284758a93ccdd0b113a33c3a8c918a01a0da508b103b0d22c4709827783598e01a5a8f70ef16a7d8588971562d4508a944c1b4578750fa25c4086c9562d4508a91268f84e8899423047d88113e3144b8af464e9)
(br 80
(k 8 18 0xe117c858a6364748dd324384889ea17a4e86d9da1563a46b1110f718c3985595e2263dc7b1d2226499de1321bc498970bc25c3d94a314531823446e8910ab1260d64b9c23589f18a45c3f9011d26486491a1a63c49907f12e27c8b94a0a62044491307309627c4c88222a374450451f44686e8d60a652a228f8358e71de40c2783c9093dc14cdb0f51e23246989d44d1d0ff04e9923b44248c92e215130d10d63251f04ea261ac7b8db23a3a439113126244348a62261de3591a21647c99077926214488994443a4a511c0d6398630fe1ec1ac4e8a64444996223a0e44885e9261ac1ac8d0970d61ec3f94a11a244c90d1192408688899ba3946da221261ec3996283814c9309317c409110c62148c8898ef1263d8898ce40444c9f1112ac1bc3c88511c47c7f4142444c88112622a7f89d07b1c211a1e4932acd7)
(k 9 19 0x7d823a0e14c3bc8e9a21ee7f8779d21de344299ba0931e6628f723e3d46e83b16240c7da2e15e1de44c205111326291f0993ec7a844d113a46b0358ed1f22945886da3a3a47f8fb1c4889ae20e1ee36c8598a44c41d110713cc1c4ff071374314d720a2f85789912e328778368a61172745288495e1622947b35c0a62f8d71de8f88989f1922ac4e8729ae8386b8a53ec2744f8a512e74824c9d14a7a85588118e2d45288522616a45c9d0c91d24b8459526e8fa0ef0a63fc2445d44c6684b8f21925890f1a60af25c548ab1a63585288d0fb2c4548930eb2123f4798ef0f33c43288127c434799111f23ed130f91de4e9ba23e80830c6a91613a7f90b23a3e447c9706b3bc5586f0ff1cc14caf04b8ce22c558910bd2751309715639c274af17ce906b0ff1be27c4e86b22a8987f8f211625c559d20e61e6175130f28583f8973e41928985a9e60be3a45d11143c0e6778f214a25cfb47c294cd05f13e2146682f8f210a35a3a09f12e778850d66d98a448533bc34ce70d745c7f84ca1e3dc2a43bc991126d84b8d308c34c3b0991523582f86b1b683824c549ae404778973ac1de2987592e41c4583b40c12e1de488a608c30c3b0f22a483833932858488a91861bc5284b932112559f61fe1fc3788b0f625c35962216114778930b137c6b8fb06b116548e11562164ca260a6264848f916244424c4b9de1ac2bc4b88937480907274ad)))))))))))
(br 79
(br 83
(br 141
(k 8 20 0x15645cf31133bc65922122698489e21221e42f8f71cc3048b88926c1cc4d9ce0ab3dc718d330c0d28c8cb1c61da898ef13687830c5f0d21cc7389b09d09c8b8ef0a27d812c2f8d518643c898b53344d87347c12c789090e723a3989b1228388a85091e254838629023542449d11f1425484e912112749fe1362448387b0e60ce849be0be084334511921121b82f8a90f23987483c9523482f86940cf5050a223646a8798b21c46d8388d52162fc889d230c1651929414a3d4668f243c6a9720d23d44646f1a645c6a8fb17243cb3)
(br 96
(k 8 17 0x1e244c3cd0311f0d33cc8b8a11012acf711f2066e8428f7101294e90d311f109294f31da45c70869a26364bf1031a614a214f70e545d0b0911b247c8b8848913dc818fd1e2778529171c222e26c3cca534c17cd932c23e3c8951ee44c8284085f0ea5f9173ac12244c7914a2e4709be1e62ac6a88122e2942148b9191cc598348a51de275031da2e4e708515218c4d8991fa47c4882b0f322c3f8df1de838891222f82b0f62147e88b1be2a48f91308926c2a4458850ea8a9171723b50f)
(k 9 22 0xf71e45489d1220ef3643dc71a2a3e4364cd21414226d151ee274711191f27583d8e33c42a41a43ea2a464488cd1e24788189d1ee3c42e9661321f5090b30e734c639171d61172f452a062327187588197e47c858d344c3246c90914a3e4858e71172cc274633ec22c3c89d212244738f12167f9961ca3c4849da10a10a4e8719162226c8528cb34c849131111f230c8f0d11de4c8b91da8786c8e3132424788a90a9132254f90951523d8348911527f83251f22e36819c690b22d4549ba1321c6459720990acb31090921a45c8c9294fd07f90f0f94648e84e3741cc3509910c0d51308c9fe1cc698ef21e1d6898da1c644c878ef1ec0d48785aa26598898b31562648597222a2e48091d294df3dc6290f21218a4890b1fa3c47683a9c218a3851309145c1226287897a3948985991a6883948498a3f47688e97a3445993208d43c7d91f22e1125e9ba0de1b28a8f518a414b90b91a63444d90b2d44248c9111661b25c90129444c8f8b916a294db3cc31c50850a062944746d0fe22a7387a8fb14a6c87b9de2164888190b424294df0a5212244ff10923e2f45990b2d47885091516a7e88f9d623e36c718df1fe3d4738eb20a1bcb93a428428480a260a4748f30eb14a14c318731fa0a4248f5186388799220aa2741cd092024c83889940c2128b8b2122424619521165c88f8a919a26c5c9f2222244548b90852643c4810eb1c5190fb2cd070719b21e638d1713221a549071d221e7887589d19a8c8429f21b20f6408428e20e22d82e97a39c1f68791223a384a94543ecb30d31ca2745aa2611214445ca91c23ac18a8a91a37434cf11d23e4335191132cd110448be44c4c83843f2a438449099334184a51f28f84e8d91e22a4f50672e4d5)))
(br 127
(br 81
(k 6 13 0x11a4148588910522e44c358892fc1fce309d152244708b5192478778f919238c950488a91ac588b51be5c9c61c42f90b1c2404478891520c65f85f9ea17a30cef44442c2145e8e22e4589032223bcb3)
(br 89
(k 6 10 0xa617437c7e8e220643c7e8f61d61e48f07912a2042544091e5a8971ee689071423f46490a10a2c45289d16a1e4e905a8971c41cc3c91e7d84788113a1fc348792121093248d0ef25511)
(br 116
(k 7 17 0x5087f1c45a8d117e708c30713bc294789fa0be1ac5a98a1c211c8887f18a3b46185941440c49859186858488ca06f3b46f8b52e430c8f8cb2163f48086321240c458df224424238b523c1d43148110a2249b11d1021fc458930eb12e4489b11e7d86291f1072943ac890a50ea214910d111e1c49d0ef2d519)
(br 126
(k 7 18 0x434711221c22c46c89b29426c3590d2a445c6591322422468a2a1f2434b90a520e3447a8549c645422cb92842a4509090a210c3687b1072e42848910725d1b2c4288cd0ea294348eb11a212648d52160d62545284891288832871112708818651721ac4a9f28f85488d10a224818ed0912545c91e14221432891172254ab08511a294294710850fe23c950b2126488759121e65ca321363147788f172254b5)
(br 106
(k 8 16 0xf52a4a926c7c9a216426c6509b1132fc4551f2248385286b40416a45c4497e1ac3b43f9367d8868429a23d4e30711361da688890d94048f1052543848f90f11523e789171a221e648ed0d11922a50d0c9474244384810d61ec2f8854447c98a152202378c52e40ea4a87111223c7589b1153445c86f96a8c88c8e10de23a7d8ed08b1363888f8fe1c24687d86488e3e42b9a60d919c8f91e10a3c44e8ed3142144e8cd0d32448d8b91120b940d1545ccb)
(k 9 22 0x3e4508a520a19a848bd1625a98e6c87b2262264888996222a42a0e13638c639520910fe8386192a1f242842936224c90851f6285010d91962a434cf920643c28438a121523350123c1c4738d91ca5c8698489de43cd10950f6196248351071da2e8899a21b24788f9a625c6d9e21b20a123c388b9162214f511d3941de839e21e23442e83509232442a0a1a2254448ed18a28458a121723443d86b12e2245088518e3ed0108511e3bc688f11ce4d86c8d30d92027787da1239c41cf132d1b05e9de41c5a87c90a2a44790f11a186859d618a18a2e45e81099a324274489c60e2298cb41c6384790f16a25c638e746c1d66c871a0e4047c8e70d92023445f90f3b48546401a6589716a44c828448920f62fc249192268b8508890ac1a83f87b19c3bc8f13670823cd116a30c7689b2267b847834d1732c83842c6290132c8386b1748e85088f12a1a82951726c32c8387b06a3dd1b0353ec32c238f70ba23c7d89b20e248628ab0d61fc4a85c8cb1ea364ed1360e6708e20ea43cb509b196314314c90a14046890a0d63144d8a51122e445c7f44c23a4291b1722d41e2478850d51937c2848b85aa3e22e52847a0a12e45c890bf18a13a2d4468eb34444a3a11a13a629721b22d46293612221e3c51d23e3ac414c732c11e5a88d18a295190712bc1c47f0a1136404853cc3244a8d1095142365150d11121c642c950f532c38c4a8f5284bd09112a122468488972241c43483d11a1748508d1b44743890239cc511d1ea3445493a1424743cd1f0be23a4799a17a5887184d90f364468f51be39ca509b18a214214528812241ec7792a18a1348f1622750506689d4548288d88923e6282848d1ea5288f38511))))))
(br 117
(br 119
(k 7 17 0x1c212a7c8cf20e45433c898839522d5053dc4b8708ce304878fb20a0ce5a8e545c23438d1712a43d1118622e19a17d131d237c8a89b42c45c8591520a30c7086196a1266d8f92228c84a8489ee1dc8b85891e4345a83e8b125d1f0850e222408e5e92a20e408889071d25886f96a19654a3a1e21944087898624c719030db44c18448a3e5781dcd11ba41c5a88992a23cab)
(k 9 24 0x13a394a313a4542cce51f24442751f0f2388c1107166444818bf1822a8388bf146354888c120e1546307f44c5787a87132c2bce321212a3d47d44444915103284444b9182424444849a212a2e4d90fb10347cdd0651227686888f9727c883a024341d4b52344042a9ee23a2221928ea2e1a224438a3e2225c8879d22c432c668d91ba354689090ce2fc678f73042c4df0550e28383396a4d87d90922223e44c2b8cf22a31c7911f3044e9072a41c45982a8711823a48389547c468234b31070761724da3e1ec7688e23e3a430d071dc41ca30ab20e2d4769051664787988f93618c598b520e28cbf09b0921462cc8d01e18e3f9070be8984d91337c136839132a50b08a9ee1ee3c4d508e15c23c771461463a90511537c06544c9d14240c6712e1be206388499e62042a5111467386591320a1ac7d8e3060a3e8889b0d52cc38ca345c354828e91da2fc519152d4e107293a1c623c4d8a91126a86a8fa244508428da3b43548991a1423b44e8ea1225c8548b94542746085f04f2a42e4a14342742f8891171d41d4b91c60d1214910852a4dd041c468ed214671ca1d46a8b912245419ca31d26682f89d0931d45c8f90a9172718a141423447c7390a1b443c7d90925c235070550a32142789145c3949d0a10da829960e50623a46713a5aa328b90913623c5f8970c123e3b87c9c637c638849ce18e0f88491f0c42181c45ca3e3b48989b0ae7b8608b141c45c5a9092cc44c7b9b61f22843a8b50754246aa3208f3dc508e32ac8182e48d0ea1f2454951121421f43a9621421d48388d30447c58a1207a7b85096a33841ca116a3b43a8c108f8fe41c5a95222e284850f9172304953942543e8890ea182508509ee324848852bcfd))
(br 109
(br 89
(k 6 14 0x17c8f90714a3845c91d2120c2508508fa2128983d4a11e2126579be0be4c817c7b8e71443f45b1da0be578d520e398428932263647a8e710d2122445f21e284b5)
(br 87
(k 5 17 0x3b90f1ee39c768f923e3d44a86f9de3a47984649538c284dd0e344426437ca11d247c798fa42c46cb9)
(br 137
(k 7 16 0x4a8d117238c7f11911b1dc1426689d41c4707f1427e83e88b1863b4970950fa5a8798838360b44c91a1928e9051da6890b0973e4838b911b44441cdf0dd1e68c98a38437c6287e8d510a4689916a63841c82a361f42551f10b2d423c6087b23e8783051f30c2d51942437c618ed29419c4248d98e294a9)
(k 9 27 0xdc771320bc7090317e14ce11823dc8090d1d22ac818cf4746a88e8e11562646aa3e0ab4740f01581e4746b0370d62e46e83587d3bd050078d60ee1b8bf3cc1dc4a9f20e21f43ba160ee1ce3d45a97e3e4798f70710a60d660a3e21414c709323f46f9421de1c48786b12a2e42fca10ef21e3b8f70a140c1461b87b1168f85fa16118284cd103474858529261042847d0a109d3cc9117228d0710b20e3bc1bc8d0a122c2e47f1122143e84a8a10ca3bc3e86b47c40c6984308a3b8960fa0461e63e4370966686f8d119a4249102a9425c8638371ca4542b86709642ce11ee212778ed23c12a5a8a117223a415090b5212324bf1f22363cce10711ea3cc2d8c91ac2fc839da1124744a9de16a1a6769031e614c3b4711093bc8c8ee1ee41c458991da4788f9a242c5f05ca0e18a4648aa1e3dc708f31de1071ac748778bf0ef2ac7098a2542d4849428e8848f31ee3bc768d323c1fc518ef1c22d46985a9d242424cc147c24c2f8951a2384768f31723bc47a3611b3d4648b913a1de478df20e8283b87d17223c4aa163988482b1da12a8c89105f2e417ca51050be1cc488b946c17c6888b0972351d0a512e2127b9c205312c3987d1162a48791f2320dc2f98e23a39c42a2a7186388d04b3dc41c4706e1ea2f88285f0943d4628f70be1a8468ae1ee2287b8c520a15c698aa19c7787a84b2146a87722a23a4b8e74443dc23a7b8e91aa3f43b9c623e8190b0470fa16c4b8771152545ca0e0a123a28d070a91aa28d1f0e923e4c8be1c61422e50743c1d43b86b37c0e28e8339121123b87d12a778818df1de3f48785711d23e3a50706b1c63b837847454404628951723451b23cc3))))
(br 82
(br 116
(k 7 18 0x8943ca116a3dc6f907089142678509ba16a5988497e0466a88291b2124642f87316a738ed07d1421cc65a162361cc408d51c63b4c30930fd22c40972232216849151fa41417cf50e66281290f1ea888304770f610c488349da37d1d)
(k 9 22 0x1ba39c768cd1de888278561a63744246c892174444e719c12441c67084718e506ea22709e6384548b10f3444679070534143ccb919212a768328c512a0ea2c8b946c1093cc6c8ba249fa101232799111523243b43751112a7e819d11124350e11fa2845891b0fd324548b9071a0e2845e8c91c28c8508769fa808648638fd384619010493b4284f50f533c738dd4447111120e2227788c8868a1444bf0a138c3b4889660b3364f309b0fa16a59a021364042850d46c850e10fd1023850911d1666488989d18e8883bd111c22a4799c60e20fe5086492a8d8719724047b0ed284869153842c4cf1521da5e8708849da2a45087131442c769170ed444cd1033744248c9ce1c62c4848ed1122a4709193f43648487521e3f4fb091142364464fd2067986c84b9c246c4089b1427288c91522642c6990f1b2374718e712a3ecc91150fd394858cf1ce5c840cc521a3b4549091093ecf532c38c7b8629f630c658658dd324224cd19e1c66c87da02434414719fa1f644c378c33941d4f507539ca30768f22c43b4d917209b31459a222223485c92a0954147a8f31ee394a10d92a438c6c8e11de1a47b9113243bc4d8ed05538c59838d171fc79850a2612a28465a362750904a8ea518394a14041d44a91b092404389113ecdf1110cf1fa7087d0fd1c20fa6ca2e2064a8449ee12a728589da0e10c5445031da8c8449e614618c799720fa8085886b1b2254768b92cc05718e7089217c668ed1162d50d0611073644290113a2a4f50b11b23d4464878cd45c798699222e45488b99e8e9aa10d2323b85887b98a4d83887718625450a0e1e6394358a120e434434ed09312a7a97e13612e5f8950a11ad1310910921e39c45c75314fb0fd10539c284f31be3ec768f51032bc5184b8950d68999605f8e28c91112a22226c38a120ea1a4f53bc18c8b91f0ca3cc738df2221ecb910d05611c548710ee37c7d8ef404c1))
(br 118
(k 9 24 0x474678328410b11c5170773cc82863a161623e84c8770991942c8838e21221cc7b11d1f42145a89117c41ca911312e3688d87122e44c37c653041868e8f722e7c98a22e0ee4888e96a164474a90a917c45c6b1626e88886687b264658dd0fb244848f111d44c474e30850ca3c43d89141c1328e9f22265892a04e1e2218839c61f68990f0dd17c60883a3620a8685e8da2361228e90533c7c9362362699e2ac335171c61643bc61a023cc8585a8e22122a47d1091b23e45892a152788648951f24044ca3216a2c49b09516a264788a93143c48491b32c2d4e90a916a1a4788e13748f0e30e331c1c4cb0e30f92023a4cb19441c5f06f1e2358488e91ee3b88f0e943423ca920611d32ce508f19618c798cf26c8986f9131365897222e4343f4828858de5c8458d343c264f910d4240de8985f1092d4b111321218e5a8b921a8c88988511a43c848d3136888388fb1c23a4649011820ca0d44d9021c61d84a87d9322486f0b51e443c690ab42c1bc34a260d240cb908516a58a3a1c226c668c5232788738cf0fa374434b92a4bf07e88e11d43c9710f1dc25ce510f3c444c4b8ce0ce2551b0cf21e30c798e331c26c899113dc12a1f4ef19e3ec7095e19a2bc8988e89207a548519722267187545cd111321e2228d83ea2e1ce398d91fa10a182468992bc2bc899220be84817c9911a7a83787a95e28c868e52265c84688b9227081f50540cb3)
(br 136
(br 84
(k 6 14 0x509be7c8c73d43ea2e2e4e321620638c8791f3f4678719f622e3d4639a217e1f4e107734c0be234cb1722bc629ce17217c6189b15e41cd908d18a39c4e87d0ae1dcf1)
(k 9 21 0x6682063e99a4740f20a0f133487a2a7d89239c6683ba1e21e858fa1ce33d1b12c09225c7384c99a2583738403c258ef3d51f2061c619e8181b9e63ed1d0559ea31d0b04b46c454e11a43348f8371a63c48d8f71c2424910991223dc459070f63a4b903e93211a0f51f4708f28f8cd0668f222d0b09941c12a8f83ea0e488859720d6878478710dc2302386b19a38c950ee12a1e28a8858e3214828f323c3a471a360e223640838a1625c3e47731423c4b88b2241dc479072e4c307a8e25887b89718e4748383e91b0e347d090f52644249110718e3dcfb0992e4264598bf23e7084e8408b941c7b87708f21447c878fb224c31050912f4244c51ba7783e840a12264e717c424618184c30a22043887d0aa8c8910c341412c224c30fa8f846a361225987d848a36464828c338430c259728b8668b912a1e27a8fd11f12a8488511f10a3750511f0fa3d51509509a19e6a87d0cd3143746d1ea3c40e246a2a8e93617a1a24284aa2a12a6a8dd06b1126182097212a4684487d12a2144ea0a0d62146a89511b1021999a19a354428953dc38c779071f64242288d31446c45c9d1c6234e12bc2547a8d31073c46e8254429ba3cc71885a0e238788fb07938c6e8f3234254838d51e61e27a88b1c63f82488b11e1fa26c699ea214599be1223f46e88d0fd1ea3e46890a1fa4a8b13bc11a6a8669ee4143e9c21fa3d48f88b9c63c4858d312e12e45cef08f10a224349ee112214379be0de1a4409f610a1b44887892e3e83585c8fa8387b8c720e8498a89819c3ca3e2bc858f319e34c708638e30e32447e9ee43c414e906718e11e8789b2262ccdf0e911337c7190a23e384970fd087a3a638b315e0ce8f9013742f42a8849c622411c2e45d37d170f71e243c254df0c512a7c8639ea3cc678e941ca1))
(br 115
(k 9 21 0x236284c93347990b1f60d20ea3247d07d32c508788d519a304950de8e8849171424042044c85d19a3e8aa12a334255090de374bd11d11d0a1334c90cd24c6a86f1cc24cb1109126828255090cb45cf90a91323341d232c7d1128486917c0e209a17c3b9021951d11d17e498314811f41f424cbf0ca1ad0507d0730ea12c7145c236499121025088e88b89d45445c650fa216314509ca2d4c93844244a85d1262d48e9030c91f417c810991a4b31bc708f90a112c658d520a0e20e21ac8b1421dc46a3a14232c708fb0e312d1711d09c21a388c51de0be6582f9f245cc90508ba32c7991d20a3e82f8f322e12c509121961a42e9661c641c6a8991fa3bc608699f21626592a13a3145a85a8b11aa2cc6299218a5488e8b13047492617e1424586490a1dc3f90512a0da4486a85f0e62e8589261422c46f9666e8848c916212a858f922e669ea1c646c0d28e8fd33c6e88198e1b4448374b51ea424708df2cc284648891c24651507d1024548491d3c4224678b320e8f8509f24d82849913612a8e8449fa0de4687c9520de8c90d11920e434588e937c26c5990f2d4b91050530be20435966166448e91c61663e82e4991be4a87a8cd18a3746a91522e2047191b1724d8408f31fa3a48d9172163ec2a4933bcaf)
(br 139
(k 9 22 0x4248e87d9ea2bc1627a8fb1a234c898609ba4a82e8a91ba0ba4c8b12267187c8fd1aa41c8182a99e1ba448a32e438c40c710b12e42bcfb02a8a31863342e8967c9b21562e412cb52260961362e905374df04e9722cc698dd1be38c3dc718c71ba37c259ea8082cca30ba799ca38c3548d1421728287297a2c4284d10e533c8582e9a619a2e4579b219a2bcdd080942414899be3ec799961be3dc858b30b915e79879a3e0e2264818d91427187a9f62ac3ecb10f71625e85aa0a44c6f0bd0ba0ba229152363ec379de1de30c838f71e61e62d8b10e21963446e9f220a4e84287115e6a8818a10ee3ece302b19e598848450b62cc8e86f3648107104b1027d850a3e26c5985799621246c4097e334589051463bc899c21721a632c898c13e422a719ea1a68587c9be0a13d42acf917232d070e5172374fd0828b91368a8d50cd3647e8dd4043f40e231a2a2bc8c90b22634cf70dd1ca34c7b8579be21a848a30e53644504515e778b30d90d91cc8f86c92217a3e87a9967d8328cb0e21b4628df17a1f44e8468fb17e2f44ea361c6519c21ea3844596a6487d9070d93cc204388b116a7786699e11a7e85487d8e27a8f70c10e23dc3d91319a2c41f4a30a34147e8b538423c31d071fa3cc589ba08a1442e9be19619a5f83986543c7d87c9223dc6f86f88b1f43f4608df384c90f32e493)
(br 133
(k 8 18 0x1f63cc16216249a3e43cd318e1a631c7a9f21a664834c258c93c43799a19234ccf0d31663ecf720e28c5d1e632c8d8878961bc498f720e10a6486486f3344b9de0f23ec22a7d9921864b83c8512f40be5e87516c0fa828de12e3ec499e619207ccf0f312e6987b86f12a404a1075116284b539417c6487123e06f3dc8d8ee1ee3bc2d4711743bc67077404324598bf25c1c5070f719e5c88f87b1f22cc5c89720e186778428b320e3ec5a9ca4983b897136659d20c724c2cc8c9131de46c259ee4045787791f1ee4b8cf08d1ee6484996a70830d0711d3a46386390a0a131c7317223a2e4638f62ac3844a8bf1f233c558c711f32c8391e0f7304b30f70c30a219d1f1562e4549fa0de2e4b50f712e41c5584891f24c5a89d3ccdd11b1221524d83e87318623c24c9b1961161dc6590f12d1d17211b284af0c70ea7085883e8c5142434c9172898508752d42845a8af2acdf)
(br 142
(k 9 28 0x691c458899136375070ce44c878bf19620e43cfb1e237c3b89718e1362f47c9ee0c6828cf12c46ce107140440c3b8d91e212e8f8f70f143c6386f8a32e4415012263a5190e30ee3dc4b90d1be6982a8f91720f91ee3c46f86d1124aa324047084e23e3ec17a2751f14246c4d84d9727b87d8f71863b8d908ca2646cdf0f90ee8785c8991622067098e0d50fa879a2378172798f71a23790721a186258fb12a374b508393209c3450f0891bc1bcb516246cef11f21e2266f8fb1de548638244f941c698508d53dc264ef1071528286a9f61de3ed0f07b90a5587b9090c31468386712e3447d8c73cc236274f738444c778c7136588364ef2cc3ec778e52d48105a9de1de1968f9c23543bcf50d31e6354f70e131c2850f0e10b33dc7c8699de6688688d9f640c3cc4b8a347c618d319616a778c72267285c9011863d477a0e1f2384488d10892845c8790d21f67799e10f304454d51ee4243eca33742146a9070a31f4478b318e6c834860a1e41c598879e644cdf0848fb3dc6381b8c325c6f9073a4931151c244c41c389ca4047a8d91e21be20e37ce332c41ccf078a3e69882a1220e25cef11f1be424f70f51f22744590909b3c428cf743c4547b87705b41c2ac49046922878878da09a519f61363dc6387b9c218e46862a0e10a778d30c71ee4ba361f60f23b9521de3546f8a32d4c9)
(br 121
(k 8 18 0x8a90321225c6384e90323e1a4828a32e418e468a343c1fa5c89b09c25cef2068f9150639727c90908f0ee2345ea1e1427085c891186425050b926c26caf0852cc38c7791f25c6f0710a1112378b90e120a478848b926c0ac2f8e12cc2f4709de8d86288d16a0de778e10b526c3fa2612e7d81748d1163ed070d9206214508af0a115e7b851a0e40886886a3e3848a9091091468c88f8df3541423f86944c4084097216a4b85c8cb31c25cf709b0b5384488f51720a66790f1f622c848df0e131c4ba361224245c8f541446c8f90f2bc93)
(k 9 25 0x11f1661366190d21e44c6586485999e838729c611a204379a60c91ee1927897230c325071ea404df02f99237cef04c88d33d030771223dc3489720e2bc7187516a7d81f4c91223c47485a91b1267a83099a37c38c7d8de5e87b8df20e3947487ba023c42e4cb1a61727184da063ec1bc26cfb1fa30c6f9031c63dd130fd2a4639aa192558718c9206152838c70a91d2678fb17a3bcb10ef19e2d48185513a1d44086f4243dc44c8d83e8891427b87ba124342850324c24cc70f738c44c8f8849ee34c778fb16a6483ec9325c2ac1ee7e8a31b240c770ce25c778c71bc19646c77204e120e8484d9960dc4c8e120622c6886f1d22ac8a90f07734c254338ab0ee6f84d8af1427b8628ab10f44cfb11531c44c8c8af136384808e93bc40c3244a8cb1c244ce31f63bc2e86f1ee24d1f11312223e1aa409c2166878cd065096174408754243dc848c91262049b0912123846689b4542844a8b323e3f4af33c47c464f722622a578df21a43c22c4c8df41c284838cb1be63865a065c826d070dd21e2843789347c7d83597225c47c4d9ee09147c8c8a913a2151310f23e2e49508f92a26c5ca2a619f22120de7a87d0f52124d825c6f44c2f4af06f1de5888489b15e7c8e11090de5587b87710a618608d11be6787d9462121c625c17d0308e3dd1f1962fc344cf11f2067785f8f72d444c869be2e81385d13630d0707d1f637c1f47304787d41cc311315c1f5090c30fa4b8284632121cc3e9ee1de2a48384b8fe4884b8779ee57846d1f12e7084789505f0cc4596a6482e8c90c50fe7a86f113244284e11360c923c4d9860fa8398e10933c398508ef3842a50f0fb3dc8384292216246c9b20412e7d84d8f541c1662551b14234cf711f1ee28c74a0618a224549de1ea2c4508dd19213661a1e0c937c688ef12e3ec3ec549ca3851324c30c549031962fc678899a220e4c8314c33dc47c818f70dc38c8f8de1d2364b52e505)))))))))))))
(br 85
(br 83
(br 127
(k 7 14 0x1ca819b6478df35c8d90f0830d220a618b917415a6182e91a798818f721e46c3d8ad44c204488d11151c2508b905c20c478810ea274508d60ba15a5c8d9232608488f315a20c42c8d2fc2448c8690a22351d081113364950910ea22c36ca5206254e9)
(br 115
(k 7 14 0xe1384a11f2112748509fa0ba8484492a0f2454848829fa43cad095112788408e5374488708819d21e4888ad1226685e87d15a2944084586d21e428eb12225cc106f94a2025686f94243c22c44a3621e4889511f19a3ac489172fcd903489134c3c4831c6122224f318245cd5)
(br 139
(k 6 18 0xd72261186502328408c8d1ba3245a8f70f5334788fb0a541410264899142258259d61161e4b91091922367a87710a444424889022647d0d5063364688899de3741e4569a613a7288d9ae1167b8eb0ef2d473)
(k 9 22 0x1e61a26a8ad0e11c48088e9d20f31c4c908f15a3a4890d30fb1e43a4f30b51e244856a262e51f09d1161dc448991228d822d1f1a215c2f4ad07e41c5f8f73042265e8ad3f41164487519a41ce509d16a08c5c88d3e4212748eb21e628951f21d6689051aa6683e51b20e7281f4ef34c2343e89517a17c7c9e61f63bc799ba11225c4c9c20f23e4df0849322248a8b50e26b85a9191224548289d36d110d72224247983f11137c7790f08916c43c4b9ee1dc2750717e71818d070fd47c5f8898e335c69834c951f222c7990137c47c368fd1226d8848e11f23cc3845a9fa3c4c710922a2d44241882f31c46cf11dc09e338790ea3044488f93a40417e858ee0f347cc53ac690891aa21e4448a8c71de2327b9c23f415a2f4fb1d622a475071fa748708e93b431c9108b2e43345c8e90f27c8568b90d20ea37a0a0493a4952141c41c47c87b4442e8768df1ca4288f1321a22e47c9fa0692166f8670ba848424ef0ef3f47b8e53044641bc3e9da424728729f20fa7ea36508608f10bf14a8d8890ed21446c910f119a304f70793ac46ce50699d27e82b87d1ee3b480a121f6719ea0f20466d8371f643c5f8f70f719236c7988d216528e912a14a0dd0523a23a7a8468571e22e47d9050de6681b88d4641c24789d0ee25421e3b9161ec3351d0bf3d4284b917c294868f711216a3484789918243ce144c4048c8b90ce11e2545f1071e24146930c2d44489513a2e44c8c10de75a0610a2e41ccad1de35c36cb507916a224bd10f254508910e118e2545e88d9b65287987995a43c7791a1861864a91b11e3cc448bf1b6245110fb21e46c889320a247c508a51322351d04885e16c4ca260f51e2394d50dd3cc8d847cc311288837c65474c904888e8e67787f20623c5f8c70de7681e86f09a1ba328853e4d9))))
(br 127
(k 9 23 0xd11b64891513a2544548b12614a254458933f45f05186b454679170bc7284e8c510912a638cf0cf294434569ca278698c10810c51ed0d0951b628c56a2a1b82551509e2143f08b13a3ac5187396a2144a85e8a3069274468ad454226508e90fa20c4345a92a7e8ce1112343882792a22a28c429061743687d04f08b106339fa09e76833895202454234710fc0fa4887516a3144985a88b2545f3d445c4684995a2943a4689161265183b4a32e47f0ed0e9274508a515a13a3e88a8f60ed20c7f04ea2a4088a8831724582c4a10db162458b53f422a5686921a428de1fa1f43f4931522943b4a112222219c950e51da3688a91a2b41da3a89114a23442a1a5f824c5c88b1063383397e33c2e50d0671da4347b0830f6254458be10a244c307b0ca1ac618de1022b4518932c50504588c9da2746f1ea2261b66b8cf18e11c8a8379067e86b8ad0c73144aa1a1463a43391122e2348d8fd2fc2545a89d23e3b4568bf0ba2343f11712a274458499be2443048d13cf70329060e2588c114a0da2f86b0bf3442a4688fa14a414b909314a3ec4695a10a0fe46883152628488339a22c45492a0d22142786f0be24c8193a0832f43688513a314274a50a3254c94742143844342b28448845cbf24c45c9d08322a4a8fb03590a2743387f1227195e049444768d715a15a708568474142c46b1f218a1f4688be0fa7192e1f2314314e50752b43d85e92a10a888868a31f6174859ea0be3ecc907509e25c690ad1421f4e10e51462fc28cf50a92548d09110a2b4469ee1722542e8ef2d41d4819170d2828898e91a235c458ef23e2264b90722e0be2b49510115e35848885414c308511a056234428933143ec950951d434cad0fb12a3445c9ca18a345054748f)
(br 115
(k 9 19 0x8d1460ce1fc2c48308545c20c6b3743bcf30dd10a7c822c499063b854a0a1228583e85e95e1dc47c4187f38c759121823744c8828853bc808a30a51da3bc3f8db41c0f28d9071622f8838ef3f441c828e12323e441c6b37c3bc28c4c8fe719421f66f87917c1b82f87e0be6e84723a0be2b88891f0b52c48e8ce1d233c8890f10f3543d9071dc1627a90b2bc37c8386b2840da3b91d09e1162f84c8852bc5a9de4a9091c63ec3b8990c6278318fb2121f4638990bc8785a86313215c2d87e0d66f8418671f624c3b8d333c1dc20d111260ec7f08d0ee22c4c87f41c46430cfd1a622c8287d2122d45f2b440c8aa2a3f48c98e22e5488a8931326d86c8a13bc7c8434990f913242c8d1052844a9da0fe3b442c930d63b83e85f14cc11b23a4214df15220428c468e920a4c8508ad3e4750778fa3ec4c9c2132254508931f645c769620df434528910552bc17c7d22e4486a854812234414810a91a4474911621627c8418810df24ce122c2c4528488b1142778768b13f42348b15a0da194a9404bf0e515a284418a5050906204770e51424290b22215e22c6192a1b21a43c8ef18e3e4354bf2160f27691a1520d2468fa0e92fc1dc8b1da3bc931171163ac6188b97e2bc2b47f2242343391d21e1fc889321c63bcb53141062b8488b51522f82f87318c17c8691b15a2fc2391612a2364495e14221a418ce1de244418428ad11634c951428a82786717e518828548d32545088908928c770bf0ce3547589916a3d82243ca1a3bc4c8a942c3ec618db1162a51d08d15a354474990811de458af10d294434890ef1322a4a345c162838418e917e298a30ce0be568ed23a0ce174568a31dc9335c3743e8c510236c7687110b0ee838629de3ec718588810be264358711c63ecd70291f61f45a90925497)
(br 107
(br 139
(k 7 18 0x8913a2344a88391620c2b08d0e22244098e1be1943988d1e423c889f60e2162839260a51c46aa2a04a91e2c4df0e27783291511a47c588fb0d90ee778a5152464a30bf0b941c224df2261425188f1ec36c3888c91a374858268dd2845289d11e24cad0df15a254d30f514213a6888115217231c769263549908d0f63d44489d11623c8789908b1327d8418db3bc284a30d31aa4744c8813c51b)
(br 109
(k 7 18 0x329461a22e86f0ef3b41ea549aa19c0ac778a923c1944a84a9d223d090448a63b47115a11e838628e11da3bc8d1072123b44686a8488ae3a8ad4642244888a9522547b8ad3f446c778f921238c8f8769ee22638d0722c2b47694a0b941c388a315a5a8195071d22443551b0de2c4284e30b13bc99)
(br 133
(k 7 24 0x264df08f9be294899127e87da2246421e2d4d137c508a515a264fd1728284aa121fa838c519a37415a3c86721e2bceb0891062941224c9267a82d4951867b82f86f17e23c458af0ee7685e8a94041743384891e1ec838fd1520be888ad08b38425c479628684c8bd1092c4488a914a17a449d20932b4488b91322242b44791a106549f20f6174478254529b27488d1092644887489946cef)
(k 9 23 0x4c8e94247d9aa34c618bd0d54647b8869e23bc7e8f50fd0c744c3a471a3e43c26454a0e1ba8688c88d152089214eb1ba254fb03909515c6784c8b121e268bf18a7a8869ee0be30c5884921e7787a8cf16250a222221de43c5a86d0ca41cc31aa22246a021722021f8fd1de12c43c93212204234778dd18a1b42a88544412c7788310224ccf10708d43c1e8650ea2b87a91109110a7ea3e0911ee1ad0f23e3787e82687510a618549f64248f88693a8984c8632b4f91111262542f4a112222c3a85a91a1aa528f1454508e518e7e9130c63d48690f0fd0c6424238e330c37c5c9132128c84789518e6286f85c9a6315070670c50ce838d51d22b4478719be12e47d1934443c7184ea2618a3f48490730c38c63093102698cf22c12a629d61063f45c9f610a3144a89d0df2843450f14a126589de2261ea588fb1d6102808b91ca5a8848569023bc4a8e3162404994141328885891e1321b4d90b12147889307111e5e8af04ba222bc6991a1fa3dcf905f08318a778698ef16a3f48f1e2618478ef1bc4148887712a13a46c7b11a13a7c99e20e3bc3f4f91ca3ac7b8b12841ee5088317e38c7584c9aa3e45c88d9626f9da0d523e7c8e51f611e89877a1a3b43dc769131623a486a361f215c4e9461628a86f89918613a5190d0de33c2144c8b513a6aa0a23e43c6a8bd1322945a9fa18a1de508e517219e1bca50e52d444c7497a1ea5482fa1a8888788b1ca3747b91310537c4e8a52b4e10d11862e43448f08f2a43bc8308d11e448638ef28c214388df24c234628431a63dcad0b118644c348899a62a45c92a1123ec718952262a47a9160861bc4284f0fb2267786c96222224cc726430c728951721ca408d521a2a42248697a528258811262948c8ad1e24e83ec890aa1a44a88d0691863b48509526404c2d90f19423c8989513228ca933d1d))))
(br 75
(k 8 22 0x1ee3147790f19e3e4838f50771c41627791f1e643c709c63b413243c408c9112464224f10e2628fb45c17a30cc50e93546d85e9e63e814c2f9071822248998a3ed0b03ba1638c3585f1623843b4650e23e47d9ba1f68286c91314a0be858c920a20a6e8cf10536c12d170af44441c898db2166292a07d44c3884d0f71e23c88b9ba3d4444578be22e8088b9f616236445cdd2541e47d99e07f43c7b8ed3a442c3d8f916277822c3689517d0723c33c818889f642c708d31e647c1f6459ee2263ed0f0378b51dcc70e916230448a0e5688b88b08b4343ccf91c21d68784a8f93dc21a4599e0f3434810931072bce50470be1dc22c4aa3e41d032e4411c61540786906f30c23cb902f43c2e45f0e31e63c51f1220b6898e105f2324e88b91f23243ceb0b912a44c7688f3247a88c88d2366e85188d9f60fe799071c2638838992365782384a91e14c8f8a30ee678578f50fa2343d8913bcd1)
(br 99
(k 9 25 0x19e41c7d8264d1164830b542c3747d08345c20c3747d1b68e81aa688ee1ba418f320a45c650d111a2446b03d8833446f88513277a324442648d0773448281d23a0ee20c2b0d12062351f11544c146444ef3ec2641ca1a2222a8519113743543d81c9462650b0671ea274848772a4144408b10ef264fd2541ac1ad1120646c8f88320e3848b8f91c43448e8831623ec898898833946d8f70953f48901f9fa1de889070e21fa2143e86190537cf514610728c82817222688529325090108307f44c3b8419ba10236d1f07723e42c89a0212222c41a0e5684050b0993345888d1b615a334f314a37413a8a9da11a0ee4a86e8de2b489a2219a3b4f908d0fa1e6778cd0dd3d4234499011f63f9133941b442cdd0fa3b4e11071070f3224d10a63bc5687790b20e43c549be1127d83e91a11a374668d50fa708528b13b4224708a519a2b4469328e87c90b1090de508d11ba2226d80892a13256a1a12a10a548e12162b43d88341446c46cfb0993bc808f71b60d28382f83715a8584283f3d42b51322c1fc5283ca1614a468498fa23242cf50e21e654a2e0ce3dc848931090ce3dc9516222624c6689922cfd2fc3546687d1f22f42242a46517a17a3e82a92a1aa27466a328e8ad04a91d464708fb3742c44a89d3942644a84c8b111f3e4829be46cfd0831ba1dc8d8953b42242a4953d42241524a8894547e8e21062b42b48d8a910a264bf1fce9081a3e2063b8531ca3ac8b86b08b1da798828829b637479835a1e8981cc34a123347691705f21e1a50311f1f4404529ea23e708828e11f23b4eb0f31ecbf05f1ea226398dd1d61da3e88294a7787c8f31c21d2778d51da7883983d9461dc4448907d1bc1f439926858748e11161a44088914223e8b845a267b8458a50ee1f4748bd0f614a4e88541cc5)
(br 111
(k 9 22 0x34c7786f0fe2a4444509ca2bc254418578b92fc8e83987d0bf2bc5c8de06e8d14144a85784e778409524648f08f1060dccf0e51d61f42c4f51723f8718284372fc578832951706d1ea459fa27420c47a0a1722550d08f0bc3d4370950734144795e15e5284790d3942544187e0be1cc51a2a0af254398b90fa4341fa3a1aa454748a31fc0ac5784b1461cc434930be10a2543f0b12020b9152fd070cf09a284729170fb1f44e8158ea0458313f47990d17c0fcaf11d1624249911e4a83a87d45415e4a9011ba38c7494a20e4282f84c92a2fc5084595e1123784a90a8288e20e2148a8779170c65f88396210a454e909d0ca828244bf20a3d4748ef15e4a82f9172b42fc508b915225445ca32941e44888b15a1ac2548390612a478778fe6d8ae16220c8c8bf1122b4478d138412646caf13a2b43e42e4e51023bc6e8c33f47a84989d12215e4a88b47415d0d09515e1fa2ba2a36c42c2e45733c294488951023e48b8399162746790521a30c1b85b15e278294579ca2844e89321a2447c8370b628c3ec718e110645c858da1de6d8de1623044a8b923c38c479a67b88d8a91320af434950c322c254758bf1ba398458e52e4264ad0eb15e1cc931c21ea24cf70270f72c42788b0a941c444952843ac2550d1c24e836cbf12a20c5c8fb294670a30a31e4729150911c23b4b10b93dc828449b61724a84995a43cb5)
(br 87
(k 8 21 0x1711c534440383f0853f48190b0371ec45c7111706e1ecc10fb1de2fc8991f46c3042fd1b1c6138718a108545c285111a22e4214fd12a2b82b846c1b22640c44a2e3f46a88ba3e4782384a8cf1a22b9320ae74845cbf11617c7d81b84723c45d1f1c679836d1b1d634c7d84a9d22124148090b226354878e91a6478698db2268886a87b1d22548899e11a254879e61e6294e308f0f30ec8d84b0ba11cbf1051162842fca51d22224a9de05617443c851a21b49d1dc36c8983451f3ac265032221727d84a9e61d61742c8f92fc254fd0953a4718ce0bd3ac3cce92023e4354bf0d53945084aa06192778b909912a2a4368913441323f90f33414a17c6506b254d30bf17210a479f61a219a5c8951ea6781f88f116234e341c0da3080dc8b8563a4368e11260aa768529f64280c9d620e3a46a8b611743c2d91b4541b4508853f40c24446a90a1ec16c8f1d246ccd1e211a488858612063c47e891424f7)
(br 71
(k 9 19 0x1f63747087d3bc858779c61de2062d4668e5384618ee3c4146424ef0f133485866a061c63e8b945c1dc1fd173cc1dc8b9b61c60c538cc11c217e152718889de154571d236c36d1b0f51aa16a709130963347708b3cc3043d8e308617c80a1287844c3585d0f2254770ae3a46d86188e69871881896339a23b4458ef12a3ec8085aa122123b8a908b23e42c8b8ef1526c88188596a8d85f8ef3942548990121669828d1723678816c7722e6d99e0ce36c33c3387945c3b86aa121f6728f30368db45d0f0772fc769013ac22e758cd0eb3f48586f22634c8482591622e5c85c8c918a2c47788911f2047c8db3844884a8b91022c4ed11112647cb53dc19a2584a9f63dc848748f71e65c8879b606e2d4788fa096348548b916a1f6848c50953cc5f10138c394258851728e83e9de24419c6d86aa122a4729d623e11a8089312a6983e8b90c92d4589090d21d68b8a912289822cfd1923cc748eb21216a46c671e21d2424a330d07)
(br 103
(k 9 21 0x1bc6e8890fe2b4226688951ba224470dd1ca3dc3dc670a92144a88b90d3d41fca5354898dd2020ec5c8890a9294568549192551d0458449b640d1d2221ca7c9fa1da4445682c44ca3a3288e92a0de1da2a1163dc7c8db3842744587b14624d052fc1263287d92a12a89871112126568274809132fca10fb1b645c2244aa2643d1f08f92a28449a0e298848b51862a47c83f4951122b51317e42c44c370a53ec0dd0f0ae08b1c405c7f1461d43d84592a838be0ce1027b8458ae11c22d030671f64a8339a216a3ace50f11d630c528b945c22e518ad1fa3a42d50f2263dc829b605f22c3f8878b228c43c9508b2450720c4443391f02e3ec3dc339d21aa1584450d1f6374850f50f72fc758f60f68988588d0d9142709192b417e428d31da22e508d91122e48fa360fe234458d310a2542da0e3b84490b1ba45c2c4448771da14a8b90b2265f9110a516a2f817d111c43a42d49909141c3d8279464183a8e50f73d43b90728417c4744f22e1dc8892a1ea41c608e922221416c77414ef08d8fe44c3e4a31b622a2d88a9221723bcb50ef2023e419c8a9b66c841ca51468488c899146415030993ec2144c8a143c2844885691a28c7d9ee0be19c5a9110ee4a8778a322636c818993f46b)
(br 95
(k 9 23 0x1b613c3781cc668fe21a474a51aa04e0bc1b9ea146828278a519a09c3ea2a1f63cc3ec7986e40c2e4db1bd1709315a3347e90522a43436c588f119a4245f05f0b2254549e60fe0be399f68388d8f31f4798b920244d0723e42c77872851a2e3cc5c9920e63bc3e8f5172244d10f31266e82f9d222e6c88388a93a3d42351b36c818e111c02e09c378898cd13c5c87d0f511d1707e17ce30470fe17c3d8830de759fa7e9de45c608cd1c23e480854a361a236d090649e63848ca2a22e6c88ca1620e3ccf11131e613a8486890914c7086143c45c6d88514a3bd030990ef2548789d11a7584283e8e61e43586f0fe22e469f622e13c6d8a938c1ec27483126828ae0d500c6490f1f6274234eb0a50ad3ac5b23621245c7b0dd1f638851a1613a09e4686508d0e22945c90a15a43c930f60f642c468a9254f30e122e22a528858a31f445cc12123acef0c11aa1c43d8a31d27a8ee1e63d41bc9d1b240c1bc831421b23ac9907f1d63847a90a12a236429f623e1aa839161321dc649112120fc379c63384588588b194378571c63347984592a1de3e8c51ba10a3547e842a223a43d88694613a7983688540ced07b1467c84587d11a2044a8f5206435090cd0fa44c4684b08d1cc878b945cf7)
(k 8 17 0xad13a3146a88d03f21e3e51d11f3743145685e07e314469ca12a7a8528cd0e63ac2d8c34347686086d15a1ec1b85b10b21e7589e1422143e51f12644c22ce30ad3ec6f45c728fd10a2361c6318db3dc404858ae2d421430ce50e92945a90b1fc2c4418a33d43746888891214a3c44698a1ba858628ae2551508910f31445cf72161943883f9423444a89e0ae2244a90708945cf3119096244759f21323047487b94221479a0a08d0ae3982b0e924c234448a112c22a428a31823e83048b14238ca5060916618ee0ee4141946f06f142264830e31f41dce908b0de1fc5088316a6e889077344e13bc1bc1c4518ee16a448838fa1461fc5090720c0fe629d214615cd10d11423043d8911066e85188b2545f))))))))))))
(br 73
(br 127
(br 115
(k 7 18 0xbe3e8e919a22c8788285f3147c8204831121f4519c205f11682a3e12a35c62a2a1052a4568a318c254838cb37c2e4528a315a86856887883414ed01d94608e578ad0e915a828ea122204608b915a1463aa3a15a3843a93611f0de608569023847487a9622e4b3)
(br 123
(k 7 19 0x5ca32384588a11fa1847488c8e108d2c4789da1623847e96611a3184b8a122c1fa519861aa31c598569ae1f461a161c230caf0971422c4828fd15a6886591f1622845685690623e4785697211e43c8d42446c578ad21a3a4509be11f2b4d30c11422c46a86397230c9b)
(br 75
(k 6 15 0xa12fc6b8d123a1e65982381b0ba28c7d0ca0d728c5791221243c668a12b42cc2ccc11423f44484495a1c26a98a18a2ccf50830fa2cc5085f8a116623a0e17e344598ad3a41da508651e62b50d0831122ccfb)
(br 99
(k 6 10 0x2545c8890890fa254a31062a4454889052842e4b11fa3e85f8a62a4788a112a59842ca10a10f2598a30a12a50d0530ce17e4285d1fa3549b)
(k 9 25 0x152678a111a3f42547e8a914247850a0a05523d1d1153bc45c458f91aa36c598fe1fa2442f8a32fc1fc698bf2bc4f1722946d8f522a45c6290503e12a1726a8e51c23143f0af3bc4542f0a111b17cdf0858ea3147c8fe0fe17c57a3a172478828de15a2044688512a294828c522a40c5097e0b90f05f11a13c0a63fa0e1bc5087d87d22e1bcbf0d31ca418548a123c16c34d07052144378832bc2545088f0be20cdf0dc17c3bcad0de11a2a83645f2f41462f8ad33422cfd08b0de23c34cad19e454e51050ad17d0d02b1d42a42f8a32141723794a20a4a85c8459152a4588a31fc14a22c6f07e0f43c84a88f16c3f48d0b91463f9aa1be17c2e9070f628c479ea1fa15a1363fa1a21a728f507f4142a48f06d10a8883f8a5454c506f0522541e8b108f1f62e4408b14141f87d8a228c28c8d0b91462c47f0ad34d1d06d95a2c4598f514a1c223ca32fcd706f0598fe174299ae0ba35ccf15e136798678b323c35c4248f2fc19e1f28899635c0e6479821fc26cf345c1ae528bf23e2c48e84550f20a394b31ec45c54a3608d194508830ba3bc3e8750852fc364af11f162284868e617e3183e8829226782e84e90917c319ae8388e0b923c2544088b0b92bc6f8bd3ec688ad044447a2e254fb3d437c4d88f15e3e85f8ad15e3e4c510122e23ca10e11ca37c689660fe23c578df3a41f4598a10a92bc478e93bc20a2f8b322a0be36c598409163f8a10e916647a0e11e2441b47b09d1f434c468fe20e32c2e9060fe2a46f0d30fa26c7307b22cd715c2e432c508fd1a223d0922e25446c8310522e4d83aa1609b4151306d1a216440a320f5274284b14441d4828b11fa3451f04086d09e36d191ca0da3f5110ad1422a44a91b424c508f10626c2fa021e2234528bd1da414888531062844149b0d11ea4aa2a142254328ad11a142444832021428ba1a1de254318b910645cfb1191a63ec5c90522c67)))))
(br 115
(br 130
(k 7 15 0xa54449d0a5244294d909b0cd2947c93205d2644a966166408528af2242044c88921a5685687494a204cb09d2362bce104a9963a419cdd13a2323b8b315a5482984a9961f42fc669320fa7484d95a5884c89d1662b4f70a90772244b8ad17e5182644095a364668c510d08e528568b32a4ed)
(br 112
(k 7 23 0x1662946285789e40c2451b12e2644e8a90a526c1ecd721e17e26d1f0992e4264411961721aa578a93a42bc314749662644e8a51742a4528e534c13a8f8af1a66688e8cd0b3172889092d446c4c9621ae23a2fc711ba2e4a3)
(br 121
(k 7 14 0x354334c50c12951d2fc7c86ea2216a2fc5792a0952bc5f0bf1d22547b8cd21228c7705492a2d4cb074a3a434668af2b43e48884a9ea15a869721aa46c568eb22a4748f88f96a3bc7893611a244568c10d20ee4d88110d2e47884a9d65986588f86d2cc32c5995a3bc97)
(br 139
(k 7 21 0xaf1d63b95a17e1988e8bf36c15e5f9061d6448489660810942b4332026b84c96a21a1b2568609ea2e8388b3106224c90568ea6e86b9720ea4d9823d4649071da25c4d89913a2a4434599b22d435d110753741d4b91e44247a8b91ae3ac4b99616620c5c8cb1ea26d0f07d1ba2b45a96213a2c4154b307526c37caf1862b4f70c10b12b42989b0c12123e45c99623a3b47a8a516a4c82243b94a102294ad3f45799a2022243e8ad1ae2e4a3)
(k 9 20 0x1361dc2d4091bc4e8dd3ac0cc7d0b517c3d45a9221224684588d35c26c759da21e394b923a1160de248f907b0ac474ad0ef0de658459be47c511070be22c3e51521643c8491d2bc14a3bc4946c668d30d723e1ca1f51b20615e7d88f8fb20e7785694612a22a8f9521461aa568b51d63d45287a9a615a254b90af3ed0d09b1f67b8778ad12a2945488b3a43e44d8eb1723dc8198e0f23042e4491ae1726584da0e1ec254ad0c728d1d0470b9234158ef0792a44d966678b132caf1726086588e1726a85c9ae20e2d47e8d52cc4245995a1662b45aa1a136338668ad16a7486a8cb3ec2cc5a9151362b51f10f28c2224a89b15a3a45991f37c2b451a3a2361225a8d717215a758af15215a4d85a8a91462b45f8ef0e68f85c9661522ccfb1011de6999e0920fa2f8f911637c7690f1f6628c60f621236d0721e32c5185995a20e424528ad18a43c6ea3e1922bd1b0cb16626c8da161ba3543d91f1461aa8da2a15a454668dd3a442c3a49b15a8683b4b315e46c518ad3e420e8f9091f21aa568f511f3a441c3d8ad1468c91533c32c1ed0715a46c518711028e8ea13646c2a4fb0fd42c818c508343c25474a3a2065987b8fd1368f8768810c2244748d9166868388611821443c9ae1ca3d43891b2167784d84da1a2bc2b51d1123d48490b4041663e50115a2e42e4628fb1f23b48107b474104cd11f0b260a3208e2e48e897091435070490d71aa2f8cd1f23b45a9620c530c6b86b8f21ca4d8a5057254294510ad11226cb50cd0be648b344499)))))
(br 119
(br 87
(k 6 14 0xdf10a3f42f50708e20e4b8e9097132798798ae1da6b8a511d06123c599b61b62348f9f21ee3f48398607b224548a51b61ee224fd1e60f62148d20e37d17)
(br 139
(k 8 16 0x5a8848a11cc878fb0a11521cc5a9c2096284398b13343ec2cc588ad154879d62c88915219a3884f0f20f28882ba0a0f65886c8df0e636c668cf264a504692e1744c8df08e1dc3788f1623e81943c97e1bc2fc7310607d2048692e3ed1306995a152798a516a3242d4791ee142588e10791123cc4099a4d846c7d1e2434404708f11cca304907f3c43b88110f2122b83c9361cc4745691e14a2cc54a2a0f2519ae1ba1a63b8398fb33c6484087f14a6d8519c20e6464d104799e0ae3f93616a2025689b14223c519be0aa3c428c56a0a1d47a8a535cc3)
(br 121
(k 7 15 0x4245a8990732b4548f5166748a910a1e45a8fd09e36c7d94a1662b47a8e522a1cd050638652947d03095a11a59831c3b8d22046486f2842947da1a15a4c91533423c4085aa364349b0710a923c3b87d28c1f46889b15a1423b8598ad25d1f)
(br 109
(k 8 23 0x3b8b51ea09c278171ee4141f88d88e15c8a83886295a4545189935c28c28ceb21e2d41dd1b17c35c518ad1323782942a9ae33c2785716a748314a30f12b43c43e8ba1ec9711b0a93c41e49721a1cc7f0970a52b42e8711325f88a83b96a1fc3383d4f13dc829be13a1e4648472360e67b8510ce47823c570ce0b66b8970dd2363c82b97e0e24685696a0fa82852a1a428668a505f0d22951d20214a334ed07345437cf90fa444294f50b50b51bc7e8f70ee1fcc320a6984e84b9622d4528868a52b41ccbf0eb2cd07)
(br 103
(k 7 20 0x8e3248c85b1ea1bc3c8569ee20c394529420ad334b50cd3c4374a30a522a394789d214a828728568c720e8288d1421948a8f51112d51307b9422b44e9051ea2d4528810f71dcbf04e8ad1f447cc91e241432ca525c1d2339070474743c8569ee15a4b89b11d4143b8338970fa26c3ba3e20e7c9a614247c8a8a916a15a529d61522ccfb)
(k 9 25 0x374cd1ee588a92023f42c4e916a1367282f87d344212508b1105404424809a22a4414529d2166788228378831a6728550df2145a880889295112f46c8474e520a2d4528cd0a520a2cc8d87d1522d4fd32415434c7d1d63243a42b5052946698a0be32478852a0a12c6685293614a32473434166648a523a7a858858a228a8829111112c48b0a51627d8528378a116237c68879414284829a62fc5a8529921627a8fb2640ad3ac4d91b0e63347a97a23e6891516a2fc458878a12646982a90f2c47d9f223a194a513a12c6390d082848551a22224646390121a294d70bf1ae8786ca0621e1a234a260854742950910f464898b118e3e82b8b51fa3947c88118e23c3950d26c2943b89d11e1f44d8899ae344638e61fa2cc4b89d11e264cd11d28c7a9151f6768668668f623a4786fa2623e828668e2214588479ee0ea324e914623a3c44e8a31d22145aa227088685a9f21fa44c7da0a2028785685707e1bd11037a1a29417c529ae1dc1dd071fa0fb28c7e8b523c2d43a902206639da21a43c888dd1ea414c5056a323e4879ee14a1f2519071be26488a2a0ee21a5a8a51ca4541bc3b88f41431c4086f14a274d747c0de7288109e15c4790119a1dc2b4b508f3f415c37a2a8e876888a2a2947591d20a3e47f05295a15a3e83b8b5105294a108298e3c4d111d3e48b30c2f4414850eb1f44684293a10a568dd0ca1d45287aa1e1ea888568a546c2a4c50508fb4641bc41a22424374c73943146489b1ca264588a50c70ee15c5e86f2751d0a917a3e408c3e96226c52a2a0de2943b8c71ee1c2294bf434146708364a51f4898f51d64b83087d0a522c4d8eb1051bc7c8992cc19c3a4a50ee162415090da1e4428339ca1f64ba3e0fe1ca428a90831f62344b8ce1523c86390d22c8487335d0b))))))
(br 87
(k 9 26 0x7988e6e9e61ea788f91fa4a87a8ea37c34c6f8f341442843517454528799aa31408b2fd1711733c698e91e60b8478471e23a417cdf2263cc3701706e11ceb01d4618dd314688a545c45ccd0ba22e588df1d2414fb10d3941cc11e8b9e60b345c829c20e6858c311734c45c468961846d86d8fb11c7287d8f3174394eb15c36c6991711a3ec20c8988b9f66781845f1da30c8b8fb42c2262f89b1666f8ce1e645c6782f8f93ac45cd10e511a33cdb0dd1d22cc628c91da16c669090810946d8eb43c17c4e86d2366992e0ce23c4b8e50951062b44789b1668f8758dd1c28b86688ba1e7d88b8972fc20c7d8b333d0308f1a643c5f8fb0ae45cb90fd21a2b41ccdf2061be44c7d9e208e1748b87315c3c42e90d17a2b4eb07c95a4e83d85693a1b2448eb22a3c48f0e115a5c881886a161cc5c8ed2263c47082f96233c488eb354d707109110a234568951ba434d523243c2644a8b315a7984548488b3cc678c32263b4e91f61e23544287d88d1b62b87a8e623c878b946c42c8b9131b63ec2a9091e246cdf0369a243c8d8729c20da3890110d214849fa7b81a8c319e17423ca92322262b44d91a08e8588d9721723a4589f63ac21432471162424788459192444689b3dc0e27b88d1e222cfd10517e06c7d84c9723a4589a623234c8e8e50e51547e8b904717246c8b10f424730751ea42c4590514a25c75a2e0f22542b44a8e921e608f7059106488a520a0f2788eb43507)
(br 107
(br 142
(k 8 20 0x275134545f8d91c21167e8284fd42c434d30c30e50de254a120a36d0310337442c4e9be0eb275090a10ad17e4e90d1aa23cf704598e274274a513623c1bcb30a54350f0810e51242d82f8e21840643088b31c3b86f0ad4348489d47c1a63f9090b322c4ea2e1b644c818a11ba0ec4799e1623f48a90f0b62344a89d1a626c7308997e25c8a88d14208118e3e8f6518588bd19e44c8b90d11e294fb0e90c109d2c4e50e13dc464ed0850de7d8529061b24684b942374b9)
(br 143
(k 8 15 0x758a518633c6f8f10f13547086e9d212a294204bd1861cc1662a511354fd0951aa7c84b8679f2234588991c22f4354fd0b934c4d9ca06d9ee728a51c21aa1d6888dd216384971092b42fc518e119a36cc54642543849d12e3dc6d8728df22e598899520ee25cad11128d0d0f90a113a214f71221667e8ad11716226c7b8d32267882643d40c244444fd212274df04d9e240c5f8fd3a4222588ad13633c3f4b313a0aa6f9ca14a274db414284828bd12e23234c9d0df1e225d111aa1aa444a30a12a430ca50eb0ee3dc3390326d15)
(k 9 24 0x335091ba2f46d8e910942c28c335092062167487ba0e36d05076a16758c51be274b1152304848750b32e46f828c48a0a2a4e91051724284e94a3150f2162c50520e26c468d30b93e45490918a22c6f9ca1c240c3750712a1d42b4a51ca3146a8f93c442c27445a1e424295031e23ac7b89b4344342c484a0a7a88385fa1a2647a8ed0b1414414cb10d28c8788b1be7d83a5090b321a2121e8ad3c4708588ad3e4728599d63d436c25cad0f52fd0b1093ec2546d8e916243c7a95215208c1c90d1ea3ac678e128c2245688d1ea2847d8a31367b8df4441e4608551ca2750106f15a14a878d120641c4d8c321221e40c88a1a28c548fb3f44444150b081a2270852a0215a3850910f3342b50d07f22c628fd07521e1e2509521127da260b11423f8f91ee43c2c4598a942c42c1f4b12fc6782c47d21a41c284588de2a48091a1524d81a81707e19c3d8bf11e41cd30bd1b662843d0b0e2458549071ee44c879fa37d1508a9033c422d090ed414166898a30a341ce50ed2066d8274a34043c4dd1032121ca76a1611e1f44250512e4543f86f3ac39433c3e89d40c789c220628c33ceb3d41825884695a42c3b4b31160fa3d4858ad18e23c991367b8528850cd1da3e4c50a3454458889072cc28cf543c31c42ce51666f82c86d11632c6f90707728cfb08894a222518ad04d26c7da1a22a36c3eca31152c45690d0570de7a95215a116528d10db40c7586aa262a4414a30a33dc17c2b8d511e43c3993220a7d9fa8c83ac6c90b1c28287098a1d64a836505294414df0838a321e758d31be8a852a0214a14a828751052b44349508f13a0fe608df454f105506d8ce528a320a4244a8d33f417e608671324244e84796243c36c589527a83e8f50f512c1183508a162454551721462b4c50b115a454a508f15a3a9da1ea4641bcb91ba26c23cb13ec1bc37c8190922a3c8d320243c5f8fb22d17)))
(br 99
(br 131
(k 8 18 0x3742e4ed1b237c474fd11936c2fd01122324a110a3547684905a8fa3a9d21460e6509091723745989b3e41427e87d1da7885f9ea17e37437ca10d11423b8529961c43dcb90df26c1a43e91e3d43dc5f9668583e88e9421d4284991664585c9111b63f4848329420ca244f10e28685483c96a2945c8b30a31725f8468ce1b6459e611a3ac6e8f30b91d6768829e217e22c598a1294294519fa0bf2ccf545c23a3e8b11ea23e7890506e12c0e25f88f23e5c8648991623982b9011e24d9ca1d23dc5c8a91fa2d42e854a0a29437c748e5166898819ea11e6d83e88f28ccf)
(k 9 18 0x1d23141d28f887a262648888c99e3542844e9ee23244ceb11337c7e90614a2844a8e922640425c518a13442367b97223628c6a8df31437c2e87b2223a4eb07d172284f31dc3a4508829a21d25c887a1a20a7a84c8811621725090144c43c3a4b92d42e4f109d146434dd172798ed1ee3c475836a3e44c8090f21a3d46ea324783c43ca063dc3f4379d623243cf30eb4041d6829be0de33c6f9d21053cc7b8eb1be7a84287a8e51ee3a4789051b48790d44cb311110a26433c8f9131c28d86a9d643c23e688599ee3ac869d242c0a145d051d22548990f37c19a3391b20633c878f71067e9360cd3b4294e10e143c8f8799d21e66a8e51151662c4d11367289d11f3547e8669e21d2768768d5434254f53dc40c5989b3741e4d90e10e92845a8d91ba16a6a83c47f1ba528404a532444c4a83f1d246d1f1da6f8588b513a1f46e87e9152025284e8a1424295130a51a4274f505114a284768e66d97e3dc788f920a6a8e10f52c45e82f0f72323786e8d922e44c788e91c2478858a52022c4869131d28783dc6f0a52fc1161dce912a2fc668f743c19c5a91e7984b8b522e3cc468830de374789da1e225c7b8dd1d245d1f10b23e3f819d1f07e474768f511707e2048f0ee4142b8478de25c19c7f3ac254519051c23a43b8bf1151663ac87a2612a528ed37ccb))
(br 75
(k 9 20 0x16a16a7989d0cb4241dc599da1b6818c309d1462ccfb0299b232c8290f1053842cc899b614a1f45c91f1b24186da0614a2e42e4a320a7d8708cd1b236cc307716647c658fb3751707721632c7d9a603e9da2ccdb0dd32c32cf11172445c8269f21e22e45091f21e61817d09172728518b515a2ccf305c8fe43c6e8d33d428cfb41c424424708c919a8f88c8f21fc2f90f1ca7589e48a3e30c708eb1f63d447cb91b60fa2845c8be1422e46f0b934c424668eb1725687a8dd1f66a82e43908e0be318568a32343885c87716620ce109d34c1c4f13442e4568b33a41f442c5f0de424194eb0e92441bcf532c28c588b31923048990d23627444c571862e50f3dc2944887d0a540c3f47691d1f21a472883a126d83b4b53d43a4728ed22e41cb919a11607e8d8d31ca7081f4db1ea3c46c8cd23e41d1302948536c668b91ea40c83a1e0b51e244d170852e48491f2224146a9f60ad14a4244b1ca44c2f90f20e1465c9e60653948483ea26244194e11ea2363d5170e11ca1ec7499a162788519e6162274dd21a7b97e08ba026587b9a223e568568a543415a528d11424048f8f72061f4bf08115a275131130d132c7b97214a274508cb0e22e43ba32041434328728fa1d66a8fd15a1866e9061467a82f4a51463e4e90a53eccf)
(br 71
(k 9 22 0x414951d236c384672262cc848508ee1061f44da2e23213a238468752261bc768e11dc1f64e8951fa11c6510a10a2751509534c16c2a86542422a315170dc34cb50a31132a4589ea03d1dd05062a024647d87d9ba1a67a8fd212182748748fb474828ae8783b8d322e40c828c91b22c46a8ed0991da878cb082a3e364799171e23a4fb03a8fa1d25c89b2268583e89b0aa1a4df07d23a6d8518b53d41dce12fcbf1ea46c6c8cb1a23846e869a1a3a48f82387740c3cc1b9b63c48083b9be3ec3ec5ca2e1e61dc699031e24042ccfb1b645c670cb0ee3d47d89b22e394eb33c2c4828a30ed09b3747aa061f6788849d220a2542b45490f3a47d8fd1f2698424fb2fc4247e8e90fa1627a9b60d22e44d9ca1863d4728bf44c40c508ad16a2a42f49b1f62cc2e51733c1468489b0b53d48e8b337c2545a8ad1422a43485a972152879e61622a47e85b10f2d48688305f3eceb41c1da898b51ca4346e8fd1b610a2542d8b510f4543684c9fa6688488d2b44645c8349368e8255131da21e669091192b47e8e61362e4368fd4142c44c8a31fa2325a8d313642c28d053d42c442ca316626c848b520a7085888293a2d4568fd3acf7)
(br 103
(k 9 25 0x7287b9aa16a28c4884d89d1cc470470ad1cc370b31f63a4fd0b315a08e08e4d915254548e10d33d426c318d30912a47a8b941c2a44d8dd1ea3b48e94a20e20c708eb1ea1d6529fa1ee434708a91fa20c699ca22a1da528ad0ca3ec5c8f545c4f073136828528238b546c2950910935411c431e23042d48b0953743f4e51da20a44c5c8829663b4354e91f67b88288294a0d219439a3a204788b941c0dc43c4a88e2147888b08b2d4758238b542422d0509b1a63ecf70bf192728238f72cd0d06d94a3947b8459667a8be20a02e2e5071660dc1be8d96a15a2144a84e17e41c898b91d62b46e8e92941cc868f139409c8188e8c622c4145a8dd1e2598eb3543cc7c8791da3c47584d84da0e728839d220e848529a62383e89b1224245c8e11d6658528458952cc22ca93ec26c8e8d50952e4519ea3f95222c6d8d10f62347c91d16640c7a8350a5136245170f51143dc650f71d44281d89d172284b505a9ee3c46989b06e7288d8519ee2cc6c9aa0a13dc4d98618645d1f052a2e3dc688d5166828de2061868f881a2646c2fd1709b0cd374688b33cc284d30b314a8085989b2362a4698373a42ccf507a8f21428984120a1667491937c2845987f36c3d4568a13ac4648d8ad23a274768b32126584a84d94a2ccfb0e91a63ccb90a512240c8791f1a62cc568729428384e8ad1f63847e84e9427b8ee05f16c5c85c9661726e8748ee23232c828dd20e45c470eb0e6424468471fa3351f08c8d2378569a61524245c8eb19a45c2549d13230cfb0f720a4646e91f1a641c8b8fb20c67)
(br 111
(k 9 20 0x41c2710515c2cca505724415ce10a50dc3f4398693dc27452a120f620c389ea04f23247c8b8b33f43e839a2a20a4e82f9ba1f22cc279173b43f44d89111a3748b9050fcbf07b8be2445282f22e3843dc528e122e1b83845f10a3d43c86d09c44d154343cc3682b9ca22c4a8d120e2cc1247c87989917c458838572cc2cc2b8e136c2cc2b9ee13a2945989e5fa3a1fa4345e86a88991f394829ee16a17e52a2e1ee8a8448f73d42942f85321a26c5f87b9da3d41707684e5987c9150d21b8628bf23614c688dd0b22b43e8a11112cc2cce915c15a7b98217e09c1b9172268c8fb1bc212868490d31cc328811aa22e0d4888fb1c259852859a0e458528b516643c54a360fb294548a31962ccf1107116728394b30bf0f25a8831466d8fe08d9e642d1d1f63ac244a31ea17e2cc568529421ea3e8d336c4d883a120fa16a5989b1a217a8f9191ca41c5485294289a1e4646985097e3948e86f1364247982509e28ce10f31422b4f70ad13a2844da0a17e2b45a8d31462a4294a10f51163e43aca52cc2cc6e8a141c1f4598a144c3cc9b45c1e47b8ad11726c8291320e3d42950d0fa618528ad0fa14a508384a546c549d23b88c88305f1192849b1d20be20c529662322843b4b31ca898828414a54244d8e547c13c7b8e912a7d82cc5f0e6424378d34341bc6982f1361046d88f92a1c43b85f05f20c236508b21ba254369d2434294fb0352cd110b30599425289d45467)
(k 9 19 0x26c124a121e236568509e21e21cc6a94615a75856a1a23a47c568f127447c5191b1d62d43797219a454758278ae274789660b312a40c3c8d145c1e4355151e2425070b31a214623a3610341ce51170b3384748849a2354728ae0fa1fa68868a2e3b4879091dc3c41466a9ea17276851a2e23e3b4cd0d92643c4b108b08b2cc448c12121463b85738416a839d20ee2cc4e8b51467284a88d12226c4c8b93ccfb08588e09c6308b414394344ed1d50710d43c4148a8273e40fc7c86e1bc42c570751dc3b47d8f51ba8b88b9c221e4547e8773cccb07308220a2128b91511c45c7d07d09c2f8690f91e605c9114a1e6394898f91e2142848598b116a708858a53b4770c51663a4689090a51c2508ae13a0be529ea0fa2947aa0e6d845cad0f326c172829172c43549910920e1cc489b623a5288a89d1223346a8dd20a7c87285720a1dce1052a2e11c3b85293a7685a89d1e2294f50454db294fd11707f2948289b0de3ec4ea1a6988a8cd09d3547e8b322e22a7887e9321327a8b10f50a33f4e1115172274589ba0520fc2a9da1623343749b1663d45ca0a0ca2c4398d51721624a8748b928440c3b89528c3b49d474132354cd11b26c39891434f72fc23e7d86497234c67)))))))))))
(br 75
(br 87
(br 108
(k 7 22 0xfb1ce30c8491d23245c18d0706e6084348c84a3343e50722e338c90e33fc0de30cfb1660c6718d71928f87186736c304838fd1d232c3d9de1962943888f1321ec30c6742c254489071323946d8ad1f2798608b30ae3fc718d720e1b6528c303b0ae678529ba2e51309b13223226cc11d23f4b11071ba1ec479111e63f4749da34c0ad19c19d070ba384388ef21a3e46587b0c323c4c8e92220be798e31e4eb)
(k 9 26 0x2244c9a20f25c8e50c21ea344728f320a3b4c90f51e63fc838b123a3b46e9221a27e81ba8e9d645c44847c7908945c7f90b094254b91a611d1ba3bc838c51f645c4484a2e5031ee394668613c4ad17238c798cd20e16c8e8789da2442b51b1fa43c3bc4a9ea0f6264d11921f62c4dd3041643546498a3444c8a10832b44487a88f9ee1e46b9051c65c88f8f5374e10891922644a84c97241c79a2217a1e4508a51861a41c8f30d1164448db0f51a24c8b111b0d13146e86e9fa3c46082c8d13d43d4f33241ec588cf2e51321221646c284b908d354659111e63ec6e9f21822844487c8c22043449906113a1b4c902505d3e4888ad132334368f21111e638c428f946c4c92206a3e4688c91623041b8610f32241e4ad0b63f44c9e219e264408b12e484a1a1320aa1846689d236214c90a511a33c888991c23346486d1e42cc3ccc91a421491063166434c10cf2c41024c90d394294fb0690de7c9094041e41e51117a2542fd0f1ee3946682a9070d51e4309e22c430c718db19a39c6783746c0be1b88511317a4343fc951ce384184bf1b60ea1bc8687d3342510716c1ece53046983d47c8f238c7b92210d0ac4c85f0d23942a86d10d04a789fa095102608890893244885e8b3264f306f11a1ec4089932c18c19a318f730c41c6907926423c4c9b62c4d111317e394278f717a334689f64251910d1de3e4728f72061b440cf111f226394818f11847687c8651c68d84c8630d22043d8cd0da3c839c5f2c41322f8ff19e2c46a9071c64883ec6f0f61f644c839020c316c7a87b47c1024299218622cb13043f47788b01b08e538e11c630c769b6424e9))
(br 121
(k 9 23 0x2d441c8a832ca5474e91071325991710714a718749151642d4528ca0a54745a88f13632c8b8fa1f641c950a503e8be4c86f19e3ec17c8119226c759721f629c718bf1668d87490b20646c8908908394e4c89d11b295010d120241c6787b0e9294ef07094a1a48086f0f6264ad053a362942443bca347429c5292a17a4489913a2121ec4c95a14e294eb11523a2049b0991365ca1a1024346188ea0e46c598e31f61023c4205011fa434a5374404264598fb2d436d0d0b946c6184c8bd186839ea16a2b44e811cb5324274570b51741541ecef1d4691a2434344750c22fc768c12023c48393614e7e82d88f16a3f84e91d16626c810c917a0f65a86f102678728779d22fc638cd1b23748e8cf42c3ac5a8ad21a244668f51724c8648dd1e241c2d90b08f2d442d1d132274c30a716a16a8785a9ba3c47e9b60fa2543750115a2e47d90d295130851ca3547a8c90a51664c85287f4342949517214a3ac4d8991727e829c991722944a8518b91f45f11314a18c408b33741aa5389b08a94e3e8892f429c518688fa26c448b91663784a88d97a2246a89b0e12e48f0771960fa4d89933c2f46790f0fe41c1d48f12a5a8448851461664885e96a0fa5287b3bc2943d4a71a222441cb50b526c28cfb0b523c599fe8c81442e8e70d24d86891133417a668bf1ba4648087d2041bc8e9aa0ad29c5a9c22263d8409721d2222688d9202384274cf1727a83e8b912a224428cd1662742e4a306d2d4c904b2262b417ca716a2cc990a709645c3e86f1160dc2f8cf0a72d47d94a07d29c8e89d14a1ea4c8e3119374295010409468388096a6183c8ad1ee294328811722023683c92a0f2818428ee16a4782f8610920f84a9660f21d4550318be1343088c8ea2cce521e7584a85d15a1a43d8cf19209515a404868f25282490216a8d8b33fd1f)
(br 115
(k 9 25 0x1ee7a85ca163fc818679421663e85092a20a5690f0e520642c42cb34043ec419052020fa404a70b31965689b1428b84d8cb15a29c8787112a2e51d07a94e2cc4d8ad1ae3f430c888811322cd0109943c444e33143f4538cb10628c42cb31c63d4dd11d0fb29c4d86e9662b471a2a1f62e4628dd46c4047a8fb1662f47e859a1e4243e487a3a2027f90b22a46ce91010f632c6e8a314211a3ec6e95a1963f4609ea46c749de1423344c8c11b24042551d08d2e4404ad0791662e44c98a1021d4518c31327484e8811aa6ea0e2063ec698811222361de518ad10634cbd1721461363b83a9ea6487e83a95a28c8d0a30d620cdb07b11a718888a109b28c7e8b930c4745c8b515a41c3a9d215a1c65090717205e41c832642046491d11a7fa1a0a13347b8a30b3234274e917214e4a8990fb22212c5c86f1de2f85c8ef1fc11a6689d1162547b8b31d28783187b1421bc4ca0a1322844a99e12a274508609667f8508a316619c4c9b68c829c530f62b42b4c719622e1ecd307511a20507081264096788991b20f8e9174418eb0d31863b90b1fe1063085391a13a7d97a1a6264670bd07720c6585e9a62647ba36116274e30b92361091744c8b92848889b1d21072223d8e91324e84c8b92b50d0631321825387b9721725684c8d346ce50d310626c1eca70832b4719de12218c6c96a2323dc828ad2021bc394990752543f48108137471966216244609011422d4234b317217a1bcdd0e90ea648e30b909a2cc6b93203e38c638911666c81f4794543943a98651a3e0ce4643f453172172428ad08b9664c9072361071dd050b91d22143949b15a2644644d99a40426c9143426cb507690640c598b5454b1)
(br 103
(br 143
(k 8 23 0x7a86e9de749090ca3fc8a9030fa16a26cf50f52843a4dd1b23ec7e8509e21ba294ad2f41fe748dd2064448b8ef03a4587088da1634c8185e90935c40cd90d71d23fc7e8f522c2c4529ba1fe3f4568c6136294ef16a868132879d23bc2fcf11f63f4810d30a53ec4689b1fa2d4950fb1ea1d26487090209677834a222064c8589fe3c4d10ad14226c5a9190792c41e4818ad16a5f83c86318e40c338611b22d41f0278ce31ccd0fd2541063a8630c240444cef22a2a90f3ac14c3acc311710b4151308b40c528509fe18c699ca1d211a728470aa3bc40cf506914a205110ff3f41145ea1617e42c7789b18ca3)
(k 9 24 0x43d051da20a568d30d721e3846983dd0f2b443cc1196868869de1467c8fd08316a264518c3444404868a542442c7e8689d621a4447e9ea3dc1e2869ae5c832d0d2164d8bd20228c3484b1d61dc65a1e3647b8f502b3fc888ef3a421e4e89b1f23bc698ff14a7d86b90f0673f43a4fb1a640c2945889b0aa758f70a11a2414e51113bc7c8419fe36c4244d8ff1f2444ed0751f2364b544c44c295090fd43c8290d3741142b8630411dc42c8b18e0fa4a82ba1a1922e40a85a882878f90ed222294ef0570c31446985607b4345e8d70ad2d4830228950c607c278f2424eb0b536c1e4f10db08b1f21d8270cb172228bd2647f8fb4542fc528eb13644c508cb1a20f2264448d920a5684d8a60ed2b4630993ec26cf50990ae2c4264d52e44247d90d11e6e8808ad40c2e4478d50a63747d89b1fa618429031de2845f8950b5344294cb1e251a2e09615a6d9111622264c8518993241d25e87712a36c7284c9e2354264c7294434508c322626c648a33b442c8b8ed1ee40c8993a1ba3e43e50521e2446c96a1464043d88f206344ff0fb11a294338690c63dc819728e82c4490d2344878a11964443a4404a1162898588f2142298428c6212285030809c23ec749320ad424748fd224294468811325c8818851032023bca117214a2c4dd08b17a7483d86912a395110c66485089b13a32c8290d1322d47d9f222a22e658bd1de2c4768769154444150328d1b0889ae0e25085f8cd18634c29a1a36c2d4588dd23c23c7d0b51623386a8b11ec32cfd0cb3a423c4182d1961824891326419c43cc10fa1d4368551031ba7283a9013dc8a94623a7d8158a331c15c3e8771031de508d50573a41c4d70550ae1a4699b618c4c8fb46d19))
(br 109
(k 9 20 0x1de48a0e3248e9111ae3e428c71a1e2d4c50b50ef1a620d0719216a718588be1a65388792a688508b34141423b45a8891ca1a8f903a2545685a98a898568a10a144cf10d11f220e2846303645c3e5050f9384285091666e88b88d8d9454364a321241429c528a320a46c8506b0c521482a3a14e6b84c8b12cc44c8b861a3629414a42a3a1325694210526443c8d0f688a0208535c2f8910fa236708538c329410a8a9d62367f83b87d1a218246c8543c12c214350c214e4483b45d20a3ba261861da3b8d308511c448e108529d1d0428d14148a8d92d426458a120ad2645a881444e908f2062c45387895a0e92946e8a32141542950f1f22441dcc30a5374a10b10c9294224ad34c244709150823ac8991d36446c56a2221e5a83d8750812842f4a707f264528d34150d11b1662444e8a111b264374b122a20a3648896a132226538b13a44147891528cf510714206a5281f45f2643f87b0810f647852946122284529de142424528b343c29c348519421ec528839328d85391d2062948d07b10b28c8d8992c41a2308812222c4488a11b25aa3214e2b443ca32221ba598f508128426444ca74143a45188b90f2ccc9087a2a414518d92d446c878b5146868538890fa1d6508144a3142478b346429c174b31d244c8787d3c46f)
(br 61
(k 9 20 0x14e1f25f9c62c438d0317a20e698b9344899071da2c44a90d1072f42c50306f3e4d70a51c23245e903162638528769624747c8e110244c2588d192778848551f21c67285f8ce43435d0307929c778768b11de4650721e7588187c9ae34c768eb12a6a8474c91c2294899190a34245a8ed1f22c46a9ee08b0a25e8539aa1423e841ce518e1727c8bd2642f425463a0a3544148b1de528878a717e31c1bcef32444c468e121e20c8188197a354519da0a12945c9628582a8d520e44c8482a9d62347c8b904b20a1aa5c8bd2641a6468ad1f41aa7b8c7244142758d320238c3acd52943ac528912c4124284591b21a6259031f211a51856a26768488b11c238c424a53bd170898379d21743c85887e28cd703f10123c3798e2364542843ca3e3e48e8ed3dc31c7b9d620a47c7882f0a61dc418d32263ac7b89e1ae31c289012063ac7f11f0960ae4c90520229c1fa0e08d14622c5c9a221a4a86d1f21ea6386aa063ad0f08f1c63ac7b847a3e1748784a8fe44c2787196214e51a2e618284a710214e708ed2364747c8a308e94646cc91171464687a8a723e40cd50ed2b440c718a31b25a8568a12c4ff)
(br 55
(k 9 21 0x1c2354408bd22629443d030d51da384c711320a43d1f0468fa294ef0a51aa3c47a9010bd1ca4c88d21a44c8c9ee1ee3a47d90d2327c86b8d52c4648898c123e2267486a98e3f418e748d540c394a307d21e35d1b1191723a48f9f621e7587d9a611928c09e87a3635446d152261727e8e906d47cf730c33275131aa3c44885e9c24148d90d1723e48087e9110eb3547c9922262b4ed09b1d622628cc90c9334334f508a94647ce104b3b4488f91724682785999a3ac899020cb3543d4f91c234c3d51318e2267d9322263ac5c85691b26cb111110328c8c8430c538c5c8b11de52a2e1fa3342d47088d46c3f4a50a51c419c8088111a294c108d2b430c3c8e3206414d511f17a44c529ee0a147c599920fa3c4808a115a434a3089119146508d7236434b108913a2b43aca50bd1f43ec810811668d9d27f82147e8c722228cc90f1144348899173e43bc8f9fe1862cce1061a3e1d4d509113a7d88d88ba3e80828c8ba1a7688b88998615a818d309b18c44cb30b328c8d08694641444c3348d1468c8748a3444a50a30a618c458b30ad35c9906d1462b46a8992c50b)
(br 49
(k 9 27 0x3f4e31b240c758c51ae30c4747c9170ea8c8dd0c32c4304464a31fa374c90c33a42c4ef0b11de464f50b11328085891741c2c4818851de3850d0e118641c810c918646c2d4e916216230ca315a19d1f0c30f5146304c900e08c214b10b11863947b8b6134348618ee3e48d1170c31f638c748fe35c7b85f20e22e5f8ef1625288e8a320e5e83f438cbf085235170be0b31468b8eb1ae47c688e91fc4e8cd0a330c3dc788e90b93d47289a11a3f4429031d643c6185f0fe2b86c95a0a547cdd17a6a88b84d0ca2546e84c8ea2b45e85c9aa43430d1910212a58845d1f0be3ac3ad0f3242c4ef0c322e2b4a54142943f8bf21e38445cd521a1724345696214a3a85186915a4681385730c22e4688518628c749ea2f4ed0bf1d229c6e8e51ea14a3dd0d0bf4646187e8ad1d20ec6a8b9236464d70bd16213c6191b41c1365f8dd14a30c214fb45c1ea374529ae394598c31e23ac2fc75a2e1467d8728b117a83a3e0ee17e4489110a1c43c98e1322940f0830f217a8f8750e23941f0749920ae468a53bc2c4618f70bf0ee3dc7d8a31ca5288fa321627782b9922f8608611322941dc6c8f53c450864a022c4294488d73847688b9f23f87a8e11ae1822644b1d611a6e8ed43d0b11f0673a41f8599fa1028d85295a14a06d070ad1028688b9050d52945a9860a11e43688928c3d41f88109a16c354690ba1c4608ad234ff)
(br 43
(k 8 24 0x1ba708ed1aa1a4434a504c9f28387b91107f29440c952f43ac5f94e14640c3aa1e2321d4768c914643cc710303b11540d071030fc4587d89e39417c879011f63acc708321e7b87f30c2fc7d8a70d13dcd307f0a543ce30ed192294ef2b4768e30ed41c3b50b1723d46e90f2321322e4e12221366484c8a71726a9011131da0a66a91d19240826cbd132354648ba0c11024d8cd04f1f4488991c21227685a9b213a5c91a20632c8886c8fb1042c871142142768b90e3404204389ba5284c8ed1c2324468b93e423c8991d20240c1987592a07c178f709e28c879868b823c56a2e41c5f90f0a338c17e509ee142779620ad234628e120234c848709024347c8719aa21228ca508114a64843ca12c4294708bd096324518fb1628c8588628812f43887d11e619fe0348f144c689112f46a885a32404408e10c70ea22cc30752c440c2787f264e9)
(k 9 21 0x69232204648589ea162808408b1434324409aa2262548c8a72344144685183a96a2944c8b11e21c28a88b3a40fc4089911a1fc878ff4743a47f91f4244251717213a29c5187505d2c41f45887544c47cdd0a72342c4b90b9264f51171620e3264c72061327c81b4b114445851867132528518992341924c88d344284814041dc478a30611fc14c8107f26422c0fc831941943687716c0fc4c8e21061dc4787f1d42e4828ce8683488f07e3ec6b8479624143f9171c20fa3ac7b8e122e87831447a221f417ca11ea3949906906909c5289521a2c48ba3e04e0fc8b8770392c43e97a19229c8b86487e2947505f00f23c7d8e107547c23c2720444c45ca312a3d4254c903933442cf70d72c4528758e51ee2645ea223848d0838d22044786723628c364168eb23420c3f162414ff464c31130d71d68c9070a33dc464d50992e43445c8eb41447c0fcf709b35c16c4f11f23c6888fa0e7485e9050ea7a833833a320ce748f50bd0d26188f9aa09222c538ef234ff04088d3fc658b91d22b4e107fa26234529da47c519131f62d4c31663bc528cb12a2845688c9721867a8ed45c2044684c88b18e204c310f2950109923e1d4828ed1c222e264bd07f2950d08394a0a3295010b92b41fd0d077314294bd03f87d2941e4369328c8338690da194838838ee1e4c30e921220e8c8d511b34c598ea1161d48d0751da434898454693241a44790d0ea41c888cb2f4519ea85842c468ed2f4408e10c345c42cc93744b))))))))))
(br 87
(br 115
(k 9 21 0xb92068689911a4644485308911a1d4bf099162358e62068084c88d1e63a4409660a72242cc8d1ae0b317c6685997e43c99234f522440905132374628e92a4274468991e25285386b1ae42c849223782944e8852322e4598de0e64c8488d62323a4598812063e4893ec2345389d08d12a18c850951f44086c8f32441ac8c909224e30c111a3cc2e8991d27782143c89d202234538e68384e82f89d29407e4491b204778588811de31858840a3214440ca525414c38c851be41c5691a4183348d1f645c1b49d0d91cc2f8198731f64047085f0de5482890522e3743794a0e64c8528d63381ac990fa2b4628868f12224a888952464538258412942b4f90a520c26414452899464304c50e33d4304dd2241f453a023f8234750be214528548a61ac5987f08d8ea33c7490117241c9103314a4184ea1e0f70ea598bf1724c8f60a90d73647c92a079434a70f51c435c7a91221a21a4aa3220e5686ba020ea3243dc8d20a2c4bf0e311243480886a062347998a12a1e6468911de598798ad1be29ce107f9223d46f90b19e2c4539f60f62c4e922c1be434f51ae3ec3a8f305c9ca2cc879032642548e90212a3348e9171ae42c538419f65e83a88122a5681724090b2363ed0d3141d47a9ba1e6212408d7132808e31de1321723a84b0e21443ac810b12f42c45d41c9b)
(br 108
(k 9 25 0x19e14244c8f8bd1628b88f88ba1a46495047c750eb2c47792a238ad08b08ca2e5088f2a4fb1a63cc6d90b0fb2cc5f8e30f344c1828ba3e22e778370c115c9110f2261bc799360c545c464671723e445c30c95434728799173d445c5089515c8d0222678b32548988e15c7d9320751868b88111a0dc30c34c7da2e3bc670813842590b0cf0ce3d8239133cc1ec992248082847b03d9322b88b8ed2341d48b8de1422e44a96217a2646311711a3945990f2161327a848a0a1fa4a99e6b877846c9145c7984aa3243c6f84895a122898768fd1e63bc649132342328b8ad12a38c749091de4788993610b2a4478c33ec245011dc2541b8a90a922c808e915a18a0dca109515c45c8f08f19c4d9fe1d611a898ef0899de37cf31f611a8785e9ae1528f83d9ba1021ec6b8f513243c6311f11a2246f07912a284ff0f921e6183187591a1ea3d91f45ca70cf10b2c4619191324043484583f1861443307c90d30c811de07926c33c8b10230c3f89918c204254c312c2442547715226c4797a2342044184194217a3f8ad0831fe4a88f0952351708494220c2c48f10d264468f612a2447c89b116192778779322a459869a2e79a0e18a22c205010cb234548b30c53bc234951ca2c420c4a8411227a82b48b16214c2b49108b3f48385694219d190c31226e8658df15a4489929429c5690b1de3fc3b8f320e23e2b48f04091e8b88a94211a6288c8831ba2843148d0472f4950f11fe3b4808ef17a264a50a11322544d8890d523426c4a8991022241ec8d0ae36c26c770a70ee478798ad11e8b8c206a8f31c2478a71122b44c871936068aa1962b44c94a1cd0f04589511a158e909529c5682b9420561bc9b0ad12a2844688f9363387788b2640982504a8a515a3244483229c5088d1622643746ccd)
(br 117
(k 9 28 0x11229c224509661a44c88ba26324588b90b903d90630d0d1322b46882fa263fcf10b90be2844c8b121e3dc858d135c44c4e8a1132748375131d2478678ff1720be789f610b35c538a51da3247b91721e1d4469ea0be264648e5182192688e11ba4348786904e8be43ce922e0be5c8ff0f11d51f0858f61428b8869fe3a4264f308b9e23448589530d070b10ae2341f8630de2245c9c60ac3d88f10629c838631224e83709e19c3f85891a0340c8251ee43c38c5887510229c4c88d13a2b41ec891422942b4951847e8858fd0de1ec7090f10f2b45085e94a1125384088d23c2e47a9320ee1bc478a740cc142421441ce51da2c42e8fd0d113a5e8d50e91f4468354592e42844192a132568589ba14e23c8b88d13a38d134441624188107b26420c408db063354678fd1122641d94a0fb204688dd23c2843a8ff1c6488689171da3fc8f8b317e42c9d0810a13946889d1fe56a320be38c7f83fce5284408719a210252817cdb24423c9d09d1422950d0e50be538408a52cc2944c85f2f50109907b0ff41cc922e1d47d84187b294408e30899b64684c90b2223fc3186b1061ecbd03d922264448a111f27437c810992124a88b89d132479867783a8bd0832146b8f722e10642c379421fc284ad0429ee1fc358570ee4887e92a1192045890b11a4787085089d12a618bd11a778428428ee29c3f8c3404f906319e2cc6888117a1bc47c468ad21a7c82b8ad17c41c7c9173cc1bc4ca161022cc8588f1721922c47093a878e30633fc9b)
(br 126
(k 9 19 0x1cc1ec4494220c2348f3dc11a7b92a1f233c9b08391a2e43ecb108d16230c7094222e29cad26c5087b10223c588679128184484d91a2e43148294218a568a73c42845888f11226c468cf0892b4f70810512245094a1161c43e86b14e18a4192a2a8448b90f620217ca10fa20c5685892a136254a70a12941d4508b112a4648d1b42844484192a22c44c9b08f2c422ca508f14a41c56895234c103b8d720e1c644c9b07a89523c629050945b05b2b40ee3144a8b65084a94e294254508ad0e129c8b8fb19e08123c5387d1422b420a7b8d7224010b11c23b4a50322a87343c1aa3d4468a118a0fa20c950a10fa3d4a703d9065284a97214e23c6488910217e4a86f0c320c3548d0c311a324a114a07c7330433a360b12243d8a70b10da4687484f20c4649510f17e2244190126c2345e8b11924783a8a120a1bc6e88313621a1948907525435519202186224c505f3d4670831367d882895294a90ad1922e4688e90b929c4483d8811ae234a10e11925287a92a22614a5f8db0d14141050112a102748419f25484782f9422945488d2c42a4508ad14a1f47da32428778778e6116678b307317c2d8bf08b1ac3382b91e16633cdb0609865388584b26c47436c8d1ae3183385e9ae33c6d8398a53dc6f0599ee29cf310f42499)
(br 72
(k 9 20 0x69846a3633c234f11723ec2367f8f31a22fc7888e00d34c3700d0c215c60a122163fc271ec7790b1fe3cc1de8a8dd434678950649163bcbd07b1163bcb30630d51bc359f21166d8689092263ec8f1110ff354778cb26cf70db0f333c46cef0ef44c4746d8591a22cc5c91321219e469ee1da44c7c8ef42c770899e634c7d8c318210a7784ca161ee32ca51fe5388d809d153dc8c90d0661b61f8fb10d14a858ef11b15c3dc598ef1ec1ec8d8e944c13c688450ee254f110b34c1bc678250861ec60a126b8378469b612c138fb0f644c7790b1863fc46ccf067916608378e919e30c470f90c911a414628dd226344f721242c788ef1dd1f0630f9236678ef11b35c8483ed1b3fc19e318831ba3a429a2a38c1d43d4ff1de42cd30ef1fe34c3d4cf1ec1dc3d8a711e22cf341c1ea8d8509e244c465071f208590a8a99e10a1068d8f13bc2943191b1e27f8418b30de44cfb0530f623c568431828486591b11e354235130e2186568b33dc14c3d91b0fb214569a61aa22c898dd3cd17)
(br 123
(k 9 24 0x8908b1121ec990db23c2fc95099234264748f50e223c9b03cc9b11241c4a89914e1ec3547491e068c23691504188d14a29c3d8d50812644a84188d23c6133411220c468f922e14e3b44c91e2542649b083132284528a711a2544da2a878aa05087111e1ec4c8f515a41c7485888d1123a4528ad1422644a8c2158658d50c27f91b01a0650f0dc1c2404588809723a4234509921b88890721a4747a9051051bc3288d0cf20c7488b97e218378cf3ec1fe4789511a8c8f90a114a6ea3e4044c8e916644c8c88b9da32c6d8f91de11f3842b4e90e93d4658709de1e66d85613244cd708d38c1fe748ed22e42c6d919057344898899ea32c324ef08d38c44c719ae2a8689ba0de42cfb43c32438ca10e9192628950e92b42250d1620da5c85f8a122220c379a223e2943689b3742944d8a711e8085388f11a38519083192284f906418c354b922630c7f8e30f6294254529660e92cc6187b1110f64484494a11e8c8419f21b8508ad1323548886a91a21a444899061062e4fb10b1fe8c9051f23687485316638cdd06510238c7c9e60be0dc358fb1061dc478cf41c612147882641ea44a1e1dc4189510719e4d84c91e15a4684788d3ec2511108923c1bc990fa1425685694e21a2245991a142264a51050ee4a8c2111232224479011362cc7c8db12a8788d0262a808f15a128a112a2346789b3350f1be06472a2a3c45b08d14e23c6a88114a0b923c8f8b11422b45283a4a111e2344d8b68785e8db0320944d9031664c83092a10c3983709e3c509)
(br 63
(k 9 21 0x7987999a3c43cc9522614e12a67a06232768c640c458570ee2cc3d91319e74847c4c9e65f8678f3061a268f8ed10b2fc374528cf40c7c91b1e26981ea8f92a15c11ca7226202469b614a1363a88b075254ff0a70de204468bf21a19c6d91f0ee7186788d0852947489b1162fc8f9f60c64544a84722610a828888ad0ed3546e8fb1f21967a8f3334254db1d21f61f6308d511b3b4748e308d3cc770798cf0f31dc7d8571c6068730b636c3a4718f32023ec7f8db46ca903cc952023ec7a8d114e3e42b81a84a1e0f32f44c8468859321d47f88e115264418a711a338338a73247d8468ee11f23c7190d08f3a4789862361eca509511a1ed113bc0f12343d8e936c3b450a161724c8548bd132378469f22161ece11f61aa528508a51320de8987b136424cf35c3fc294458f91366a8ad2061ba1e2898ff444214ef08d23e17e3d88123c1e442a3610a4348d8ad43c26c538a53ec19a4689b0db22c899e68b84286321a44c3547b07b0a118ca50f92041ec8d07b3241d43d83d91a42c7c8811f61f8468a71362a4508951163ec7a9e60c63c4649011a23d41f8d71721ec990a112a3d4529091a60c24284093611640c9933d070d71d240c2b90f0db1dc8083b9c23ec338ff109294294f11192123c43c51145cb1)
(br 54
(k 9 20 0x408418a70f64e87c9192243c88b07923c20e6e93619e4c8228c312a1e45891a13213236ca71ae41c588a52fc20c258c33ec22c3c8a111a374378f31f63e44aa2e1e645c444ed0ad1ba2c4fb10d41433d010fb3a42944689511e8183a46d8d717d1f07b11714e798cb132294ef0508cf3b4214e91aa3751309d0ce254ff04d8be2e4528ff1ae3743aa0e186404388d11d27a87f9c6698418530be41c2b8a711923c318538d620a3d8808ed1dc15c4a9360961ec3b8e1314c31423bc4684a93635c35cd10ef2647f82fa0e14e41ced0a711e2545c8890c3234768539361dc790cf20e3fcfb0b10ea8b89e07523c4a8a11f626c3ec679323fc670ed2063bc859050c33ec7f8609c2182798f511938c8b84a9f2128324ed1c230c41ce90b921a1727687098a32444cd10a13a4c11aa18245cf3095374464e306f3e47f8f50dd1b0ed23242c688ef23e1ba7d8c30ff1ba3bc2fa1a142828778a11623fd110a70be7988684a9423ec839d215229c838d121a17d0108c8ea304f50630a73cc5c8e91a21bce309510a2c43c8771120ce408d708111a5386f3e4df08f0ae0ed21479877284748ad13208e45c950bf29c26434919192354a50a71127f8808ff22e3b4829031e6678398b314a2847188f35c22c4a91315a29c478bd11a2950709515a2c4508b93e41748386b0f61425288b8de11e418508ee26c3d43585d29c33c7ca0a10740cb10c33a4264528e335c26c5692a3083e8a51420cc132858de08e418529f617e20c9b1192346286d8f31fe30c569c214a15a418f945c354b9304e5)
(br 45
(k 8 18 0x408cf2845888919612a8884a9d2222254a51aa37c4242b41dcdf1d2448d51192543fca52a42b4648d50b11a444cbd102478789152743547f8631ea1628f8388d515a3a8bd2161172246f26c3ec8986591111e8b8ef11f1de454848f11ca3ecdf23444c859071f637c990951622164c8890fb202568838ad2846783b8d722e23c9b0f92343eca50068c22545e8b114e22441cad00d264468a542445c4a8a111a2245689b4541dc45c9b0c329c4087518a0ee469071aa1124a8a50ef264c104a89911226c0115a3543fc6d91e4545505d0ca35c8389b18a1d43548111a2944a8992a50f04088f41c3b8239132342046f0f615c45c67095264f3)
(k 9 27 0x1061bc8f8270ae3ec8b87714e2225f8ef1e6083035050a111e898414a113222446857119254589be23e11c7f8ef22e39426450a0e17e46c7294e1ca4a88b8ff2c4730731427483991736c18c4686f1326b86785fa0e3841d4a713620c38c778cf1dc3fc538de1de3fc470ff14223d1708d1426b8538993ec5514a1052261ac3ecb11ba398648ed2fc1bce903a8e645c539b64587d8539e60b3234cf21234c294e307714e36c4a8e347c10147c8c9523ec136428a73cc21833c6da3e3cc671e24248d9be15a33c478951d229d030c90de46432ca50f68582b91f0ea8988683d95210a528953fc11e3387712a26c538a521614a3d9de17a1b6468cf14a42c3d9ae10a2b41de468811ea4d85c8fb23c4a8a545c5886f8cf2363bc858f32643941ec1b0ba2e41f84b08511c4683d99e106234fb10b1625f8238fb3cd070dc3bc11a70a2e33c2083988f42c628f30573b41b8f50573046e90a668274bf21a6a8468ba1aa15cdb08522a5884e9d209d45d0505711a4a82327a8ef1ba1328692a2384c88d0ea8f869a0215a26d1305706e2a42c8950ef22c7d8568be1ea3788306d9162223988e5287d8798de3548087b21636c20c748731523cce10e14141e64288b3e442c6d9de0f6136678db2063cced0799821f24586099a1ba3989d0c236c215190e12a5170ef1d23cd1308b88f12a3091922640439a123b8648bf0ef3346584a9133cc2750306f3ec404128708d122246c7303e0ac1b84334c2a44a8cd18212a3088b13a6e94e11226c678db099116548a10cf274224b10db23c1bc2e4db2342845488d1061bca50f51de3b43b84c88a2c4528f66b8358678ef20c2983a93612c33c630c329c7982a8611dc26464875162234730619aa478768cf1d21867789d1e63da0e1b63545e8f30b92345888e94a3d423c379860c2204468b114a1cd090a70de26c459fe20a3bc818ed1d23fc8338d0f))))))))))
(br 71
(br 103
(br 140
(k 7 17 0x9509b37447c9d2120ea5e8ad1da3f440c84835d030d25187706747cd504894622e1d477942254598993d43fd1b444c33b46a8e123e09a132888a13e4254fd1ee0ce22c848a33d42445091f3ac1145686f3cc4244ea06116658569b21c20c4488d921240cd32d42d45682b97e2c42b44a86d1221a4331061ec37a0a0d21c43d8ad2021bc20c379012841fc6d8672c41643a8692443fc398551721a48d09d3c41b64a8c926515)
(k 9 25 0x2e474850a263f46b8ef1133741ba2b4f947c46cf10b51362e45889112a2846b8c13d428c408ad0812cc3d88d9321ca2fc818c92c450a0215a2a458a0a16647c588ad20a274fb07a96640c828b508f9ba46c5a9051d25183d9031b21747495a16a508508ef23e41c5a9528491a1d43d4d30f50ce4285f9ca44c3bc3a88e1622b4548ee1922e47aa2e1726386994225441846ca31420e6548953742fc28cdd35c35c28c728953747a96a1923745a9ee1421722fc6d91a1e4418b51ee75870a060ea3947a9e22362b4548b91621bd050f52062cc378990b92c4fb4342c44e89b0b51f45c8689321d2898689420a93a49509507b14274a0e1722cc5a8a31361e22e4993d41827495a1a61321c4b91063c45885f8f134420e788a921634c419421425a9034342344e8b3136264fb04697228c4d87795a1ed014540e44049904e15c3483a8d11622342b86912a2a4b90c10723d84e87b152284828b136c116548b51861724e8b31461ae4d85c8f92846f0750a92e4808689011bc3d9fe0771663d86f1ae136618fb20e2123f44d8ea4041a43a9627487b8c122e41c1a47f0cd264638729051ec2e4b508d0f64a9928e84d899166102518a913a0f65a85189913a2fc5a91d344334428b528420e3d92a23a12a5889d1f67485489d0c9254274e50f528478845a0a0b1414b54343344e87d1721725a8951428985a89b146274dd06896a2cc5483ec711525887d9f213a6e880869a2a2c4a106926c1a4a306942c45cc147d11))
(br 109
(k 9 28 0x5d0de1d4dd47c6c8778f7324424e908494e37c6b9ea23e858ff2063b416226440a027881ec408b13246ea0e2023c48d0f51ba508204809ba3c44690b3e41d4bf0dd22e22e538a12367e88383548518a80854a122547ea1e17e43c7c9031e23a47e90944c2e43e4a91e21725887a966172518788b929c2fc9510117256832442a023bc5e87720e47c819a20ca13a6487910621e6c8f120674a2a20e47c898ff21e06f19d151151322a45083740414e5c8a920628487a1223e19c3bca711c29c5710f0ff2cc569ee1dcd309907513241c3d94e2a4408a34141025188d12a2fc788709222646b8788912e42e51322a21e1e25c9621de2348b95a172132488bd1c247c8991519253817c792cc4247e8911421dc7b90f22a2ccd3434454838ef0c945c5f86498a1ea6b90308d43c0de509ba16245c2a4518de2f42f4dd08d1442b819857204851ca2162347c94e17243cf70bd11a43cff08321e2fc2087d10d3a4274dd0b12845c9e217e132539070ee1ecd30810f60f629c8393282a2214217e7885197220a8f891037a3e4e868870922254b11a618645cad07320a244204b91625485f8f12cc1bc5c88295222e568951662c51306f11a28c3a84086f1de34ca10752ccdd11711a23e549070ef1021d47094622a5988b95a87a3a11a1ec8f8b10b92544c85189113229c6997a1463d47707e8913d43b96611a1823c48a8d31da5e95a1620da5689a172102518b144446c7888d1d614445c469fa15c4c88108d0ea8490f162508488951661a2234ad20a0ce518a736429c4691f22a21e5189940d19)
(br 61
(k 9 27 0x29c838b91662fc1fa8f9c21c26588f9a207730cd711920632c709ba19a3b46e8f10a741430cfd38c2d4384a715a2cc4e8a93a43343c483986384ef0a71521064a9073d4254508a94242323f4a116a424408b31523c4324618ad3851306194e8090b0c520a334648c31013c4465090eb2d4464769ea1f2414e1264464708f91e21c28086ca1612a334839e63fc8488c89d1e2424c9234132828650ea588385190a122e42c951f234c3f46b98a12a8488c96a11929c5a8a11526e85387d1322cc5a8a93d43d4538d70ca8097a0cd3d4828fd12a37c3143f4859ea19a4a97a3fc3f44c91a1f2384b51070ff2d44a9921be46c264b513a3fc5398620a58a220b13c4698b51111d237456a0a2fce509922e16a284378409066184e8b512a2fc4899242c2b43bcc93fc274244c50a7384729e614230c275190ad414ed0e116a6e844cc31c2468488830b5374808fd1921422b48c8fd34cbd11714e44c569e20460eb45c912c50d09523e22e3cc788f71d24e90516a4345c8910b514e1965c93221a3a4a90951a24345c9626a8698244c11fa6584d0b61dc5a8468d316a8885aa0e1860fc2d86915a44c838771aa828888d51328786181dcc34148883e8a917e7986f8f32e42e5170a73fc0de4c89d14e3a4d547c264618771624445c8ad3c429c7991720e42c588911661e2568759526c86989d0de20c548f740c30c3e4858c3264f54542644084c9864147091122a1328b90b1221c2568e50952cc6a83b8c7166648488ad196444858a12c4798599fe18e5c85a8d51fe3cc468570ee324588b92a51d)
(br 55
(k 9 22 0x9b13a2b41b51f1ca508f51a63cc808830ff2d46e8f10f31ee3d4518ef2028785691f0f2174808a345cbd0ad1367d87f90b15a2e4ed0798389fe2843c8912f50d0368f91171ba2d4890f22a4488b32f4758bf216898454671ee14619a358ed0a714289a2e14e8284e87a1aa45c2d48aa323dc359e614629c508a61a447cc13240c7274508898852b4bd20a42ce10ad1521aa53830a3a23a3b8a30df2e48883b917172768569f215a7088b85c8ce3848d9e60852b4fb0a91fe1e6509924083a8e306b9fe2cc639c23c423e4047b8cb354f30a33d43cc204ff4343cd1d06b0cd204368ff1728b86e8f72262cc34cff1821b4bd0bd1368881f8ff0d21e64086b324274508a70b52b429c6d0a72ccf90ad0ee3cc8b8d942c8d0a10a145c648609aa1667a8508d2192354cb0f944431c7b9c21da47c1ccf91663850b0cd2263dc3c86b2f4991151f242c41435cb91052b4f70d736432d1b0c73ac26d030a11e27182b4828f942c174b91fa7d88584086b2e4df09b0aa1368585f3bc244399925888783b9f6314798e30a315a898e90774342c440ca315a638f510f15a0f226c589ae28d1b10f44443c6b89b14621e4ea3a1362747191511635cff0d740421e474a107d2b4868868ff1e23a4a30ad404ef0638d721e40c7c9011de1643a8569022f464a320d628d0d11544ca707c90329c848450ee192778e510222c7fa3e1ea1de5091f08f8ee4d8509ae4041d4b137cc3)
(br 43
(k 9 21 0x1721ee5e8eb08b44c468468993e43ac6b84a8ad354468a71d42fc7b89938435c26c4c96a1be5183493a44c3ac8d8d929cc31191c6434b10b114e44c888d9325191ee3d46086d0f52cc3dd0b0f740c2c4eb0418a335c1c4f74343d4264cb0b1254568249a2186419f61023ecdd0dd0f115435c519f21f44d8eb1660967b9c61021ae5c85c90610a4a8569ba0e258a0e1221f438c9911a40c8594e16228c208b30962b43ac7b9361328584894e89a2e21644c474c309d3843ec30c411424c85399213a589de21a234898e92224647d83a9921744646910211722cb110d3844650b43c23a4689508d2e43aca710d3bc26c46a2622e888728b93b44445d0c917a43c7d8ad11d1fa3e48891a3487b9c214229cc30ad1462a43a8a11c22cc813cc2e48385e9020ea778bf1963ec3488c8751726a83bc408694641a4c33a41d45e9ea1021a4798c31728982d4751061a62d4c31423ec5fa1a13a0ca3e4a71ee7085e8753241d4434810be2e8838fb21e434388a10b32e48d3fc29c2e47ca2e3fc858ed20a1021dc538f33842e4c90a34642e4b10ef14243cc308b8e31663fc8117501)
(br 37
(k 9 24 0x47c778eb1c23e47887ca263a4888fb0a31ba2b4748d211a4142147541c1e43a91d16a0ea468950818d2288f946440d0121a0ea1f4709070a2409863dc364668c916a3e4629050c314e808364c94349904c89d47c428d91962343f4858851d41d4f535408e4683d0f11942d8599f63342a47905b43c254a11925e85e9130ea244828f90a7132214788d92064445e98623e2146c9032223348145c20a144c3202174869131aa1d47b88597a2324349922e768838348d50b22546891f1d47d90d2060ea3d48e98615a1223aa32404364508cb0751221f4c92221865388ea361367b90212a1f45089d1525e83a85497a3ec808811740d2648bd1aa41c1f4330b61ea7d840a3a2e48d08d23e15a7b9c27984347484d9aa4448106923e434bd11320e43c869861aa1422f5070c9314214c31de0fa898ea1520a147cbd1aa14e619ea14e2844a8ad1723148d05490242c7c84097a17a7685688130c6aa020b90fb2f48d0f215a29c8121e4145a8598a31026485991f1023d4510d73841844a8911b243c69464ff)
(k 9 22 0x690ea1aa838fb1c20951223a8c910f44c4445d0693ec31ce13a41d46890314244470a1a1fa80841c751141d4488c91c20ea354f52022886a8c51c22e4688dd1b232c8d07505f2f4888270753b41d44586d3251908d17a3a47b88894e091464c91c240847c6502714e7a8748e31aa4a87aa121428b91b1152b447c3d4538ef3a47891b3142551d0c71ca344b90b113204e3488111a8884c8444b120a2e86f91a18e3b88108d1466b84c94e8081ac748a32044a81085d44c0d90505d0d6254899320ca2d42d0950fb44c878a323419c4c907106204b103391a1fc458910e62c4330a11a21ea5c9031b220e588ea8683a9131d609b2043aa1a1447890105103312a0791a1a4ff0750450ba1223aa1a23e7a8510331a48088691a6e82e4234b112a229131111446e84c94e3bc2845189d11a648468790ce3bc2f8e31f2198199fe10a254ed0648661de2742711238c7c87790747c788eb0271d61f4a70e21c63547890606129cdd0951a222cb907192a35c87a2214e0cc5c88795a7f8d20a13b43b4950470662e4ff0151da5387f9923a9a23e4888bd21a46c8991704897220cdf0a138c7990308183e20ca70b514e6985a8a73fc424518b51c63847c86608329c518993ec1f46990123a7785398240a32618649171d614e2a45f8d214e434d510d1742f46a9022163847d8450f70dc5391a0694443bced0f520c3885d0eb1c640c8b8d31f65388988d0d27f8728309a25c83ac818ea3d47d8539e21442e86890f2348e9ba0ea374468b914e2c46c89941c4144e8ad1461465e8458bd1824548489d44c3bc29c5d2641c4b1434c302e86a8a71ae41c9930c7b82885d0b21c4814041525e8568a314e13628d1f2021ae5890730c6a9d222a0f10da648d24348e8708c720245c8106917a4142086d23a2047520e0dd2f48b8ff1ee29c8391a0ea14e4689b15a8c8468511d622e3a90f0ee31c29c6920e618d53cc3f)))))))
(br 69
(br 138
(br 135
(k 7 17 0x8897e7fa265080f8552742cc50a0a22e284829321427b8468bd112354a710118a528508a721a2fcb90d514a2642e95a21a3045c8c51a23248983d9ba4a8869011ba3443da0e1ee2546889b0b22fc8b8b513a3e4f50cf0d630c798e72162b426c264a53dc3cd1f1aa0aa3d48f97e8c87091d22e4347f8b914a14a5a9b60ee17c2b83b93a1fa4885693222e529620652844343f94a3743e85295a2261546b85f2743d4709130fe0dc910ad2e4e9)
(br 90
(k 7 16 0x712c4429ce42c6d86f18614e2fc7089d1623d83bca51221ae4e9d21a61fc32cef1ee3ec990990e91ec3883d9ce2147d87390532d1f03ca221de4c8488e23448588533c33c778910572743bc8f94e3dc738779367985287b1c6384618851193ccff0e91222024c8618ff19e7784c9661da868d111121658a0e1f23b4808e710730c468d12b429c4687093a26c8e8fb05129458833c85264d5)
(br 72
(k 8 14 0x379ce17e3b8ef1ae448e916611a508249011a27a85997e0c4fd19e248a11071743a4531ea11a3887b1aa264c70a107f3f47b8ef1623d46907b1aa2b46083f8cf1f644c189fa3fc2f97a18e41c70846a3a2fc588c90dd1f63a4649aa0c6418799172641fc7786f1fa629968098e5c8b312a2846e86d9ea29c29c7a8dd314384628dd3bc374809f6092838249d288849274e923a0fc3249931c3b87b15a3042c4508f71327e830cc733c20a324fd1bc1d4398992fd1f)
(br 63
(k 6 22 0x1723e4798648f3284294bd1b633c8e8fb0b935c6f9423a4285131de3cc294569863ecc707d0db2e511089972658539ce14a2e4ff0b138431cf5154608d32121e48191b)
(k 9 28 0xee0fc619ee0ee1783304e07c1b83b8ae18c5387b07747412c678588ae1422b47708d29c29c630a51ec2651d37c30c2f88e23e29c6702393233c4e8a51bc34c3b85c99e254838470ce29d1706a8be1dc678588de29c528c339c37c538cf0de44cff0b114a3843ec9914e7783784e8be828539b60b13842b48d13227447c9b0f642cbf0a50572b4d71242943ec8d1ba41c5882550d1c24143e8d708d2b47685ca3a374850c31363843844e8a71364287e10a0de4e88d0fa348429fe11a1447d9051923747f97a1c215a749132161d26e88990737c3c5050e915a37c679ca21a464ff0690de1443e9e65085088e8569f2354708ed26420c7d87b2f4234a50778de588dd32c2c42347694a20c5988c93a3747d88e9361b65f9ea0ad20c26cc30e63bc718b30c30a120c718b31367b8ff0631668584a9f615a7991d39c1021a42888d05e0dc1acf530c8e8670a112c1983f09911c2944e8ad13231867a2e11a3d88b94e0a21543b8750a61acbf0e335c1dd1309d13222653878972294db0b93fd1f0691861ec408649322b4528568a51ea788dd0de0f65fa026382b4bf1b6254509050a12c40ae4a84487341431ce90ff29c2b4bf1b623a294b11240a11ce2341f8dd1b61bcc71fe4142947709b2fc851e229c3d4508569861f42644a8a12e46d8748f52945384a9fe6f8718a11f66b8620ca2346e8bd0de39c508f53343381a2508991363a4528a7124429ee136294508cf13229c24a063042945088d15a30c284468ff2e42845c8cd2c43e51d02f0de3ec4d8a507e11c5f85723a4c8589ea2a85c89911a26c5986e962304e10d114e33c7d8bf132132598b11360b2528c13241d25388f8ff232648509720bc2286f9ea12a5888087b17a1bca50672022fc9b0a117a40c9944cfd)))))
(br 142
(br 88
(k 6 13 0x9518c8933cf50fa1c43d4c303399e6884a8911ec0cb4649b1220be4a87b3fc2644d8c31a61ea48a1a12a3947b8772e41a24a8d91c23f441ce51ea5085f8489be32c8d82886f16a234cf374344378d50f641cad)
(k 9 28 0xd22cc3fc73a3e1ce117284548ff2022746f0c71ce1fc568598ee42c7fa320fd15a378ea5e819c7518e2f4799072020de869aa1ce0de2a45397a41c7c8ed0bd3fc1d4e11921f87981bc4e8df39c7c8798d25e8ed11f3fc1d4e10a1324510f30f31bc6f8fd0bd354838ad12c1423242f4a713a2a456a3e3b42f5191193548b82b4bd1f22746f20e318739190964345e8259aa1421c226cc518e2746f07f94e45c5485e95a41c4e8c614e7c839c4b2441bc70a264082a4810bd2847a8751924344a83a94e0ea4e8508509022f46305c95a3e464837d1f2742747521a379b617e4646890d1be0fd2fc5689635c1dc6e90f21a3fcdb0ad1fc37c330dd08e3d41b8c621639c8b8ff0fe3cc4f056a0e374648f917a538258648c63fc7987b8cd2f4670ad18239c8788d9961fc888568db35c798f71bc32c3e44e8ce1bc569071b60ce1dc8531c8d14e32c8d8cd15a2146290214e6085391a11a6e8509721ea5a9051fe11a7c8468a73cc434ed20e1925984684494e3e45c8659662b48392a11a1e42fcc912a3cc5e9520732a42a4c51ae12a2b4b521a414db0b51526a86090717212a5a88f95a44c599223d81128b8778ed2223d97e1722385fa0e0fe8586683798a1e46a90b1ca44c4a98e0632e4899be10f20a3d8508ad1bc8c90135c1e46689506c9f23b43a8b51aa5f8961be226639e64c8488a90ee17c3e4899050da1ec6e9ae3bc8389b19a1de26c4896a1ae31c1245a8ce4e8378ef20e2343d8f70e62e419c8106f10a639420f917c3f44f25415a608f91ea1ec4a8ef1fc21a254c709535c9930c21a548831ba244659010dd3245082489510a3ec7e8d51322284c8a942c2d4509721823cc488fb1fa354659ea37c20e3d8a111a1bc7e8992cc3344a87a8df354829361ea20a32d0d11f2542d4b92321192444f274cf))
(br 136
(k 9 28 0x7d14a5a8799ba3ec8085509216a3f85a92209146cc510a1f24e8a91820a5314d30dd07f3547b9be17a1ae3fd1b364334f10c514a848668dd10a2f42a8951aa8185899e14a0539a6748b54241f4830de39c468569ee1ee648528732844a8539ba1322845291712a1b4548ad3c4166748ad101234508dd40c294548b506f2b5190f1166204c505995a2844c9c2728424c516a8780aca51131ae5687299a384294c50ad4242b4f10f22d4314710a91322d452a0210f2946785d0da21e4289d20e2d4a10bf18a2d4b90fa063464950b11422946d8e113a6e9da12212a45c318912c40de17461a3e10643cb1232234a10912cc53829c3d8c347c468b10d24649d07912a3a42f4f71625284e89b0e91ae528b30a5162274a11c27683786d14e0de294c70fe20e4886d96a0fe29cbd0b32c5130bd14e17e4e88d2a4f511f10246c0ac568cd2945c856966354428848a129c204c30dd15a2e43d43f94221e528fb234284538a52442943ccc11f2374679360e72947c8c319e3ec5c8ad2540ce7a8d52261f42ccc70a111a2b96206f3146b8570fe33c464629ca254990f506f0f6508bf12a2cc539fe7e8285190de2b46e8379d241c33c3c8ad18e29c30c379191fa2894a14a33c6186f4041de46c8194a1925385692a2b84d841c812842b42b94a102538d518c30c3786194a2f42b457089205130a112a40c2948909541c6e8529071fa374a707d2cc6785385f2746a8f61ea274568bd14a5482b4570571bc648691b63cc41c7f1864ca0a16223618e429423644c8a70b33dc3b4778e91ee5287b84c9667288d87396219a528c11b229c698e1244294df11912234c7384c8cd2947d8bf0f929c19a5293614e4a84c9627e8588e10aa31446882a3635c5389b1721321e4a53c4154678749ae17e5390712a2e4528912a41be3383f09e29c668d32061b47893a0aa15c2f8a912229c5289d2d50d)
(br 140
(k 9 21 0x1521d2529861f45988994a2842fc9b1ee728728a52e4284528da27436c5295a0e917a2b4509ca5a8819aa09b152264528ad395091aa2644e89135c254568b113a6183696a41c2a46b89118a2544c8e618a216284c31ae44ca50b116a7b88d87110a3549b0fa1b22025097207e19c108490e226456a12768214659da41c4c8659ba304568d5334196528b509a1f44a8711aa7f88d83d8490492944d8952f4338cd0c114a19cdd0b32342a4508e211a334850bd1963049d0951422746d9be0ce1e62944902e0ac6f8b106732c3a45087e0be428713b421e548a50da254d53d42543944a95a32448833c890ee2b4628428fa2547494a14a5c87f88d15a244b310314a2149906d94a14a214728b21822ccbd0c70de408d112a508378b916612a508c90952c42ccf50f71ca2546588121e3cca547cfd1071c62363a44294a1fe6087b12a2b46384d8a52cc2143d96a14a26c7f902152304568d92442b4549aa092244638b509e4e88189d1663242248120e36ca10a123e1fc7b8bf0bf25456932828668951da0de19cc30cd12a3983790f26c254838be1367b8588a91423b8df1220f22c4b908f99e2844a9fe16a1ce588991523f84e89b12a3544c8b112219e234589725f83a8a90de6b81ecc316a1bc3a8813bc1ae608379962143b87f1325288f85096a2946f9b61422cc3787b17a3545a85c89d2c40f24c9360591ec911070fe1dca50428d5294f331d0d)
(br 134
(k 8 23 0xf7234ff0ea3540ae808b91d23c46094a14a234235133cc1fc9903b8a12943a8f107734c7d8bf21e234cf0d919e319fe3ec3b8d91c62fc778df1ae19c879131e631c7b8de1fa37c7190720644c798ff0cf43c788f61c2102234a11aa26c4a8cd14a41ce70bd14a6d838d090f23e44c8b91b6182808599c214a14a539a614e7b85c9421422e4d90a51e641cf11ca20a1e4798bf2a41e45f8db1ee3c4828951ea364df45c19e1363194a3846a8bd0ea234898db0f614a7985289d2a51b033081166738450bd3e4859070670de39c8d0951021523799e14e274468ea1ce34c5f86f1fe3d8828b51ca4c82649b2942e4838f336d1f0cf10f26c33ca512239c3fc7b8de19c3848b8e71fc1dcb909b2fc234c72c4172608719d20da838c70712643d4d51fa37cc3)
(br 132
(k 7 24 0x20e264571b21ec45c6f1866286c9721dc1b25c8c540c73882a3e33c388628fa11341444cc52844a847c7997a324468d516230c779a21da39440ca540413a236159aa30c8991f07e1423385e8e513a2484e8951ec2c4713d42943d8cf09941c4e9d211320e768f51ca23e829ba15a1d25285390222429c5292214a898b907b112344858c30d250850a3e0de3a4b112a0de4c9fa1121d4db)
(k 9 25 0xf507b1f214e79a2630c678e70e70799ea8d9f60f944ce508991b3d4ff0599e60762fc608a93d46f89915a85835c5f8f93945a8859ea14a2c4618cf1ce8d8899ba2267d8398c71f28f9d21d23743e4bd16233c528ad16a30c6d8e143c2367a8898e942c1c4748c718a32c798dd13237c8987f9ca2b51f0899d22648d9f61a2374f908f9ea879e21ea1b2608b519a2143c51b1f22646f8b915a395170a50b13d47ca0e0a73d46f8d71b63cc7b8a51f27887f1be33c6d91718a35c568f71ba3e46ca0e2e4618ff0f943c8187d9c21f2729aa1f245c5c8e12061362b47ca261f27887c86f1e633cfb0990f6838899ba30c6d83e46da267a90b3b447c528539d20e1334749421428988f87494a7a8598f52443e4950dd26c3fc5289122e1fe5c9622642e46b9131c25688f90734444c8b9b630c3d4c53f42e46489d08d1ec5a86f10230c29cbd13211a2f4a50e516a56843d1716a3c47b8c3206394d50a511f3d45aa1614a6691b08b94a2265c85c95a14e4891b0a52844c9fa14a44c8d9ba14a6788d8a51fa41c5489922e76a021c244c618b50a51864d8990d12a430c4c8a520e568264d118636c858e315a448628839a24a8529133743246e83da26314294ad065a268d94214a1ec318690de0fa648ef1b63ec739071aa2163cc6d932226618899c27486a89918622652a020f641c6a8690db1d4618a53d41ec318b31ba202408ff06c8c129c5a8e915218ca518604926c6f05f8de4c83d90b1e6264c90811927080f9b68f826d1f0e92948099e152404838951421b4448e10f633c7a87a98214a6c8c945d05)))))))
(br 63
(br 140
(br 88
(k 6 14 0xa50be244e72062f48d8831d417c8911a264768474fd1da4148510923617c9506e8ea43c6796a15225437c9b14a46cf509521e1d515)
(k 9 26 0x8118a264268549fa1ce528518ea0de41cad0a52264a88504f1d228c428951125e8568fd17a3c4529013342cc4d9be10a0ea3b91a1fa11a518b314e6c8538a91362951508910329c124409460b639c99067932418b309914a38c408c726c41c53917206334528a32341661cc63a3a26c7a8cd2540b4708a51d6334ad0639362244a8812d4e50850a90ae4d840912136248d91d614a8a88a94e14e295030993c426c789461521ac668a30b62d48d19c324528739ca1ec2046f0a30ff19c6f89112a6184a8810ce4c8518951226d84899e1924748d2e411a8a88a88a93226c4917a254488a90672d46c85c84c9111462f45f40c059124eb16a3648199a2064545a8a912226c4c9c60e108a4888915a2344a8bd1e24546c9820f82344a94e1823943747d11a1bc738691c20fa39c37a2e1825c8df28c3f4b307f9365a8608fd1ca2d4ad0c43043d4f11222cc5389b10a1fa1d4b50a5146718518ad13629c4a8a517a668204869462543f4b51662e45389b1e27282946731c0ce5684888929c738a50491224d8f505f255150a714a1ca3f4738f5264eb15439437d070e33e441ca50a51244346e91d14e408549ce3fc3d429c9108126c4c8fb11a2d5150e11ca5c822448a2a26cd909b1326383491f1ea32ccd09513212a5a8b911220e468b340c2648a8c31462944888d1b2768f214a4744a8df20617238ca70fd12a244b31150ce37c8b8e51c2568474a515a2cc449e26984d8ad14e2648aa1e0ea23426c951320a6264a71960f641c6589947c2541e4990772e4678eb0792244694613629c488e51322344a8738d91723a9152b42944d8a705728c8fa1e848518890c32541f47986f1ce2049b1221ce0aa6187d1ea538234c918a1365ea1212a26c6b8a72cc2f41f4419865684d8a33841dc6786784e18c538c71de528254a70829024d84a9467f83983389226c258a312a1ac154e304b3e440c4d2e51b))
(br 142
(br 96
(k 8 16 0xae23e3d8708f11f6378509b60f636c8d324b136c3d8529a61e41963d91a12c1243a8d31f2379fe136166469e60ee36cb93542b8ed07b3243782794a0a515c770a136c45c990d10f63c47a8a50fb3847506f2c4bf0b114a26c35ce91c63445686d972618759170de42c45cf320e0b67f94e1861bc3b8751662025883aa2e152294538f614e858598ae14a29cf309536c29c4d8a51322550937c2a43948b94a12a36ca120228c202278b9264e71e2848be5f84a9d21dc4189b10d2b40ae748fa35444c890891d27d88287492a35cd10b122a3c47e9ea10a8081bca92e4cf)
(br 141
(k 8 17 0x1dd1514a5086595a1d27d8718529f65c8b311215a3ec950d7122294294488893c47d8e13d432c508ef1f63847a98a0953ec778e914e2ccd106b9522341ac99404234509b612a1e45a8f51723a4528b305f0f2519011368385183c95a284428508b32242549b0a12645287c8808e63d4528c32a441c528a71fe4884088d1321d4618a5315130a51e226c18cb90658aa394779460f2568518a11aa3683d86f2d4428398890f617c5c8c314a548254492450d05f0aa32c4488d15210a528ad0a91fa3a477892264b1)
(br 105
(k 7 16 0x10226c424b92061365984d8992c4264ad0991fa5384c82f90a6f815a50a123e4428df1c246814233a124146f92a1fe2945c8b314238c868c31f24885387a94a2e48684895a14a468b13641ea528678a52848184d9722cc354a70fb254e50830a510a4d8990992b42947c94e1324684284c9fa3d45c92a878294670528ce1a82f8f937c4c88695a0ce37c7b3c41ce508568a12348288310326c6d83c92a43d15)
(k 9 21 0x14214a3d8710a12cc6891114e1fa4d84685f1c2284a30a111a244358a3186568518fd1221463092a099285010db14226c4a8a3061264e90df1922843897214e2844c89b12a818f5214528c516629c688538a52243ec33c8514a4d83785b1064c8648a914a264950d114a4687089b0fa2546c8c539c4143990d0a34248a8898730733f48698e082254829ce20a818518f30f636ce3284136708a12e42844489b0fd2544c96a7283a4628a5172344a3166172508598e71961de2fca12221d24d86f93214a354ad42426c17ca3109284308e115a1b4eb0a5142234264508712222b50936428428c991122544d8b315a8182845f0f518a284fd1d61322944489513614650901424550951b63e4508e12d43108914e2945684489b14a5a85690d1ea264a30a51023248b8668f62b48694215a3445088316a4349509b10d14a508ad06c942254811c2404e711a1862342b46f14a7d8414a91b24247e851a062844243d12a454668b52e46703d9be0ce1ea6f89214a244350a142426c428d92062842a8e21724c8338ed172324cb0b90e63fc868fb1923951102aa125696213240c4a89b112206508b91030fb344628b9334488888829923444444da062e4e50a313637ce1111192384688f91425484c85aa068083389915a3e4808529aa1c4d90a11b2748068e90ce29c6f8339661d26a91109914a3d8888e714251828ce72b41ac4d9728487989b1662a45086895a264384e920e2d5150490f64444c9623c8508670e51ec264b906728c1ea1e9fa3547983385e9462643cca93441c48190f1222c45289922228d0d0868a10f42e43d8b12223090f19a848848a11ce3347e90f14620c4d81f04a89b3ac4c8ce244e903a45e9462644d87e94a19e508ce2e41d217c7094626c4ca12188748f513644c528f921a0fd19c19d11284550670e11ec548b91d23ccad04c8ce2a45088d404f1))))
(br 138
(k 8 20 0x44c314a519e3a91f20e434648a526c26c6490614e2b48886b23446c7d84da262128391f21a4882951310d2b462887a0a47c5c9421a23145c84119e1ca5690d26426c4c8b916a434468a905b44d0109b0899364890511f20c3648d09b2a44344091f2842849916a3c85291f3d441c5289b142136688b909b14a868f50e31e618c8693214a7384d9f61ba234688630f62951f08d404bf0599ba2d486852952444508f50f52e42044c9a23c4950a71422944c8528911a64246f0a52543847b09510a678f53a42642648916a3d4868b919e43c489b619e45c568a51222063d8db07d254b1)
(br 136
(k 8 19 0x518fd10f29c47c9b11f2443a4a93546ea123b4568c11721da5092a2121282cc56a1211a338ed1421a8768849ba354790539ba1827e8aa0811aa338dd0f21cc638b91da5a8893544684517a3f43f4b509a154808ed0ed1ba2e4951628d86a8ad1662c42a8a11326996641c7f91316a3b4188c112a3a4568b90c13740be2b4b31f23751b11b154850d11321e22246e9362c45986e946162344950d717e5c8348b10f650a0a1320fa1349b09b3745685991a1f22b4518dd2241547387d2541128d90516231c408ad1da34c789427284d8911ca1421ca5199a1f6244950992e4264378aa1625a85c91a3850d03488947c1bc9904c9362d5010c3144838570a717429c630b91fe588cf09922610a37a1a1ecf5)
(br 134
(k 8 23 0x1825c8e11d6548609221be5a8310b13d4234fd10a182508c70c11fa244d90eb1222d4668c707c26d031ce0c12946185293614a26c5f99a3640b4a10a53d42a4e10a539c5c9ca1063ec4c8c31ce3842c4b919c26c58833a3e294f104d9a2264508c917219c308910f222e608c70a13ac708f11542b4588428e51e6304a5142698598ad1ea2e46c88d1428782c4738378e232c748f30792b426456a064d8891a21022244c8a512a43c268f528c2645692214a2047387b0a31d4a10a12350902a88a36c398c91863845284c97208a488678851c42950b0a13d432cdf09911a1d4649de31d1b)
(br 132
(k 8 22 0x39c4d89914a314858950e72025e829ccb44c42c5e8dd09b39c8089a14e2f4234809662945b075226348598a71dc26c4a8b910129c4c9b2112234418991360b928cdd40c14e33cb9117294f510707a8cf154519722067783d863226628f32162b4a10b314e414718f52026882586f0a31ec28c631ce12a294f509b30c2849903d9668284a9ba36d1f04d8a147ce908d12a2648f8a11fa2443b4a7095142598284e918a142728dd1e223e4895a1425c8599a2146808528993d426c29ca11f647c738f51e4284294409362341d49513207c6d98e8d826c8f88396645c294830a3234cd09514a1a44483194223426c811541149900d22e3bc688b31840f65989915a3546e8e9244234db43c4043f4f515a14a748950b3344b1)
(k 9 22 0x8d9ea1d26c8859133c43d48d8f11ca3243d50b47c3d4789f61e28b87a9130f52268d9ba1ea47c8da0e1ca14a7a8c311a264588db1aa33c73a061ba708838db1d22362946088d1ca8982f4c145c7a87a8aa42c6187916239ced0d50f52a4738dd16236c428e11d28784d854a3e2042043849b1725384090a17a3d47694221e3d49912214e2848b90317243c8d3e414a2844888791a768dd20e23e14a8d9ea13226cf934c1c23047c9ba216748ad0a3136224214dd142254839173940dc488dd46c2850f0671e22646091b146254b90dd1422e51308d1462444c8429362244a8738b91d243c5a8f12b42445c8f12845511709147c2650721e44cc50c123e2e48d9ea06747c7a85f9ca33c7f8e12063ec898b121e6888f8590d2264878c91b22e46887a9e21327487f9c244c29c78a1615a8b8f934cfd0dd1120de418810b10f51bc6a86e89615c2e8549da204214779fa41c9b0bd1ea33c394811923b4a1041a3e284428788f618ca703c94e2846e91a1ba2d4538b10f24886082f8673c4698a11f238c408649721ea8d93214621434cf511b3f446cd51ba87a0215214a4d8b10a51065186e8ea1d228c8106121438c758811724c8518a113620c4c88909b0a928c8fa0214a5c8539a214a284688b9254e509b2948992a2264488505f26444c8b89b41c2485389b1cc3f4811aa1367f88b9221fa2451f0b32e4c10a71122647d8588a110a2644051728c4a8910c437c6e8b91a24043386118e3ac488758a117e33c739171be47cc104d9172267e9e22a845ca92262265a8d9122264858c719a40c8f8f21722c44c8ff0912ccd304c94e878448619462a44a84d94a14e4284d8a52841425284126426c519fe1a228420850a023e8528993d4204528cf1325c8518a1384192508c322e29c528992443a435cb31a23d4b146d05)))))))
(br 83
(br 97
(br 127
(k 6 17 0x464828650fa41c528a311a254112609ce3ec2348c8790f67885e88391a1f49d08a91a274830952262f4818e71f21d48f90205b0f644883079235011050c645c7991b2444143d8951ce3ec3989110211c47c7d8e71e511)
(br 135
(k 8 19 0xef1e2188778da17a1d82246d3e4464404889133dc590c113c0eca90e31364a83989b106244c70399122444a87b10c3045287b0868b84d88540c20c8a9131d63d4468dd0a322a378608a3284285111521327893a09d1f635485946244368609523e47e8718818a11f64ea2a1222747e8e63184189d06f28c398188f62443347e9422141cc3d89118e2751146c0f620c8e87119a8d8852266c84e89b07311b20c891012648986b0fa1364a88d34c16c418630d22543584c8910492247306f28d09)
(k 9 25 0x1ba1e4793ac6d8be16d1f03f3dc329130328be47d0511f05f3dca105f0f21f40fc9d122204c903e8be0be4e89b11f21440a0e0da41c8d0e523e418f106b08914226c5f0c91dc47c8321619cd3047c8393a0b6428be244419f611a26c3acf71463e4304a111b2744547c8eb2541ea2846d9011f50711124420e368e318e3ec7c8f11d64189e22611a428fb06913c17c1f94236446cf50a109e07827881136225032160be3748588311a2851f35c2342346b0e613a2044a8890ee4345f02b8d646c7187b1f61f8278a11c24184088d12a1f51f08d1e217d0106326ce702e46d13c8585ca3e4540fceb0811c6264508753046e8a50f68b88f87308d1dc46c47c8d0d2418279222362648904f20a3d4788fa09d112404990c12545f05f2040e939c4920e3cc7184e89917c508cd1b2112788fd03f40c2a51b1ec20c4684e8f51f4409ae0f8448528811061ec9d12209e468468a126417cc707d11a1ed170890f61fa468fb0fc2f10509b23234d030c142c788f92121027d87490322a4247184e8ad3ec38cd11f27b84488d0f120c4089121228c638e31f68682e51f4043cc47d1b0f728c224ad1051ed1308f91a34c848912262047d89b4442448a85f1c63e423e6091b28446c9b2126b8418ad0f63ac2b49d1192142b48d0fb1524889b1011521ac7d946738de0e631c47d1511f3ec2b90703ea2a71848a2645c8588a87598228c338488c71f245475a128687d870a2a1228684ca123ac3ad1f1ca0fa7193a1321328b9e21ce1ce2d8470f120c8b8f60ce15c2250d1020cc508f140cef)))
(br 100
(k 9 20 0x8689e7182b831a367785f04e9de38d0f11117a284c707187d14a8b8c11bc204488445171f4f704194a818318488de2042587d14a7d8468398c62443e9a619617e7a90310f17e122234ed2227b87a9f622269880883909344699e21e2122609091327787d87d9de72a160f62fc489d20f618c488a50fa6f83b88311a2544083c94a1ea3d87d47c45c4d89d11d264448e93842844890709146c234a30cd2643446e901274354b30a32223a4599192241dc1a48312a2451508e8519ea349f26d8388508ee3543c91f0a51ec3e88a8a52347c87e85291a3483489123e1f4810a522420e1f5130c14242f9360d223452848a0e3e43d8728fa26c449ea14a2444489b0fa6e81f489384f304aa3e1f483862a1e22a41c690469ea2585f0e61124d8911111ea40c8a94a23e274408e320670846a12136244408cd1c2206529093ec2744a86f0c64748f88308f92a5287b0359224683f4e12050d04094646c7085f0cd23a4445293a1464da320f5212468890be2944da027384e8cd0da18e8f8f10812447e84888d13246c409be2d413a3d89b43cb9)
(br 82
(k 8 17 0x8290622448a161ec15c42c632846c86b8dd1b25c83d86340405e43c570c61bc3da2e12a22e8290b3c4304858858f6364415171be8883d84d8992228b88490f2b42f4df384244808e51fa03c668d905e0fd2844f11516a2445f0fd3c418c3d8951066f9b68d90f212122318771fa21246c670f61223783b8488c66081986f0c68188196a21e2448191b3c42443788d06f43c8fa2e7985e8810bd0ec5f8378da0e92f45c8d913c3d8359b60f6304df04e89b46c70839a2a3b81b8df18234c2792a1e63ed0305f0951cc41a122121cc5c88323e2844da2e738698e11193cc3f4991061323d82f8c638c464848b919a8b83cc491c643cb30910ce4a9aa1361124087b0d92847e83f5152348783392a244ff)
(br 76
(k 8 16 0x3c4424730ce2cc45c1acef0df1cc2f89b15c284830a12e43348e87e8ed0d67086f9722f4630258571cc5f8569f2172768f307d8ae3390d10685820d0b18a2442f86b1c22e4244284b918c15d0d0fc3dc2cd0b1f62162ccf311f3c422474a1210d315110e51c242d0510b15a136468793e445cbd1bc6f2124448c85b0be3f45189b0ce0de858388f31ac6c84d8e11722446340443c798a11052fc7887b8d51e63c47d05f3ac0de668bf23a44c6b86b8d2858788689d6284b91ec1a47486b85f17213a668a12363a51f0671fa3348506b15a4151107d07d3c4468a12f43ac828b31a66c84046920a18c3d85f40cdb)
(k 9 20 0x4648323e1a47893a2d4374ad0691e41a4a106f1ce3b8630fa06aa323a51f08ca3e60839a1a3448882585d4041a441a264482e90d0c6344348d90868ea15cf12120d61cc8b8d54648992a5e81d4db0db2742250507d3fc768354f117e4a8449051e220c768a321e1b64a9f21d212a6d8a309d20ce708e9127985489d10a3b47e8a3106708a102d9192361e4951421c27383e8cd20c378548830d24e86e9125e8f607d23639c5688513a0de4488fa161e61b27392a5e9362446983488f8fa18c849171171fe1428488912a1d64d834868a1245c9d2f420c7388f91217e4d8a10e7274768f91a68e84e8df244244519721ba22e2b5191423a43c88309d14251845462a324281cc9d1be8683886593a37c5988310a8f82f86b10622246463244e12041ea6e87b0f73c416a488d11b23c42b4b936c1bc5f9fe21a15a6d8810db1bc4e85e9fe2cc5c87b4642550f0119b64645c8ff21e26c3ea2e0699e618c6e892334344518d945c3646991743c4343e9c62cc2b4669726a8799130921a48a9030a21e4409170b342441cf10319228086c9721fa114a13b412c348f31b61ec4d9f213a2447888b9aa3cc2cc3da1e15a1a4bd0ff26c5ca160691128c8a91722042e4849420de21a358ef1ba488628bd1de2b45c8508d68084a8cd1fa424568e31528883e875142728419f223222e4185b0d61ecd939c8d)))))
(br 77
(br 142
(k 9 24 0x828b11aa0dc2051709505313c1b85286916c144830ed1ac0e6279ae6785185284688e678ef3fc18c4c82799e7984c94643c7e8b51221e62d8798da1f43885286e1d445c811fe5f8df0a62583489939c20c6b842c990b52345884a8ea07945c8387306e35c7f8e718cbf0fc33c428678e645c4184e8c60d133c818c911a18d0f08d10244c48867906214739fe0c93a4ef07310a20c6b8a312a8584688d94a2c4f70a513214a45c852261324a83e9920568c87f9221a428465913222408778f72340acb107d0ea2c4878913ecbf08d0cf1f48b8813cc1d4648798fa708ae0ea182394548b322246c6899e14a6482a4cf206394990993cc2545286913247c630a111b20e679621ce424688952041d418cb11321327982594a6f8be2162162544b1ae14a8b8469fe152264588c920e2f43fc951ae1fe8b87e1fe12a858318fa45c5709910a0ef1f4a50f27384c8ff1da798ce214488ae03c0b8672061fe738951020ce318738d73bc8f83a85f43c39c4086707c1e42b84e19e19c2f11f19e1b8318670fc1d43388e1321e43888d0ce2044f0a909e19c778868951ea368d737cc30df1fe1be224368eb1ba43c29a2e146778518ae1be7988b8449fa2647999e1c4749111030b32642e488902394749ce0df1d47788910639c6705a9421843c8b1172244f70f70f71226790318a2a4338811a22cc6f98219646c2d4451c26b8de0628c64c8570e71026a91120a112204ff06342c1d4ed0990ae7087f9172341463f47510a26488919192678318670961d44084a88120212c572f4112214408be12c1b9050c619c1f442a1619e8b94a0ae16c468630d61e43383a9ea0be4a83386a89e11c7d30cc7)
(br 138
(k 9 20 0x468e11aa30c1ac28c82a362783e9ee274630318fa16cc30c322e4191a2b46a89917a30c2750f1de132858ae22e15c848e6638278570ea26434c5c90210a778790e61f83188b8e10ea42c570813fc2783f0572645297e1022344c86b3cc2048c8bf0ba1a423880a3e294e70c707913c7382787e6f8528f30630ae348419ce0851d4d511f2f43dc3589519a0d24187930c37c990f30c32123ac889ce2e48117c1be3a8bf0ad1be4c83190b17e5283197a0c61fe2e4c7234142468a51327b85e9de1111422247a88990a1acc70f2618468768ff4647a90123e11a529ae2320fa34844a3e738ce1171862585903f0031f5191192b4788b903f34417434881404234778e73cc20461a1a2023743283f0fa0f2868f50c347c8c8408888fa738739e61ba1f4f717231843c8d0ea17c204ef1c21ce648c315c7705c8ae21a2e48d0771ea8985086e0c68f83b98623e5e844c571a41d43f0ff19220c88869a3e2383c8950fa5282b8851063448f97e08315c990910b32643189e101264528770a50ea2e4951062f83a86321a2742d8a511a17c4c883464cf)
(br 134
(k 9 29 0x264224cf1062042342a86b184738eb20e3cc8d8f70a63448991919245c8104f2642b483085244570d50b133c468c50ea2543f08108908115ccf02794a3182b8912c44ca0a10a7a846c8d19e1c44a8890b91d6408489ce1026b86e20a2262b8678c6234214bf0ad1d4ef04191110a2b91b2162641384685e1221b8e70570fc8c91f14a6383e48137c33c254528c51ca3a84889911433c510510fc29433c858d11d44b07690a2b88f8c60e533c6a8572040dd2946399e3dc3190b1ce5e8728f71aa15cb117c2340fc828552361e44489533c17c4b08911a7f84a9e61061d4df02f8d6254e70b10f26b84c8752fc470751112046a91f1be0fd20444c698e91663845707520c8c8464308d12040f12a6784283619e4248c87e0f23247e8e52124648591a1fa42430457122254858960f945c7690b1723845287509d2f4204e718c304848fd0c65883a88d192444f31dc2443a8a50771c42b48113217c244424770ea4a873912234c30518e520c20d0908d1d24e8888ee2a47e8788b1304234990f71de45c790a50b11dc7f8e90774148981d43f0a68b88d8ca1ae629020a31321c4779ce35c619172441247991b0e21063c4629ae264314c12246f)
(k 9 20 0x708409ce8091110b3a47988fa2e3e417c95101284444809a20de5c83a4bd0fa1f217cdd46430c528b30a90f930cd720e0e2324318e131c095294ef42c30c5091922218c859be0de3bc17c878c730c6b8df3dc3c4bf1190de37c5f9e61ca3c418d110954641d5091f27383bca510a2546a8f91ca679da1da204468a51923746f8729ce3543948991f2223798a0669122646f1c21a46189d20e0990da378ea13a5283b9621622544289109141cdd0a30ef19c7d03e437a3e42c8b835a02464e708990947c859190ae31c8891733c2544891719e8383e9ee18e28c389113bc0de5a89135cbd0770be1bc878df17e31c678f920e769ea1be3948591b0d11f23945999e1823184a9e61ce254488833dc8187b87a99e778205171ea294608ef1092d4728528993dc6f0891063dcd7030cdd33c8b8678dd22245c3f02707e12c758a51668087b8728f730c630cf15a858e90b13d419e7790b1ee45c6b8de14220e489ce18a798ee0de2f418ca50ea1dc4c88d1e630c4a8ce14a1d4679170b11aa4883190a2267989511a5f9fa0cf15c3487523e464771be3843a8c62fc28c4194a2364643491f0771d428ca539c23815ccf14a278738ce0a519c3a90f1be2fc3b8cf42c2b45f8df2641dc25452891112204e717e0ee679620ae1a44c8810ce7984c87d17e3bc7b83c99e244418529c6102244e70450561e4609121da2950b02b0f23847a8d13c4204f31bc47c2143ba2218e374679da2241de2c8a919e11c6388523e528678a51121f46e8de61a0a0ce14a2d4628e522e378df08131c18e628670a544472825519424205051667e832c678e720a378358c53f4639aa0e620a294850c72248f86d1221f4f50ed03a9da1e85510a394204678e5274468fd35cff))))
(br 81
(br 103
(k 8 17 0x3b4648ff0ea0ea1382f0630dc5283a87d13c13cc709509d0aa418a50ea2042544c8c311a2143a8a547413c3d86e09e63a1a0b613c4e8730470f618c4a98e09e434834548d0e63a4709190852747a85291d2643944c8851ea3d8fd0dd2441c42b50b16a3a4708dd20c234418992163f48c8c345416a41a0a2b8728548f21f43bc831fa24431c5091217e3248791b11d46441ca918e3547e92a11d3743c8832941da6e8fd21e5a83847b1124042b49123220d0517c3244a8419ba404738869aa21a3a84188d0fa1e44ea2a0659fe468891028c84688312a7884c87b0d61c24184c88d1e4449ea1b63247691710220d0519c32c35887a2e4744548f839996418419d212220c214cb17c334428e51ea2d4a10d11d23e82d48b8a520c428468f23a4388810fa3f4b30850833bc8d8ed226166468a91fa6e82985f0911f4358814646f)
(br 95
(k 8 21 0x7b1d45a8a93fc4343d8c63bc1ec5107b1743fd0b08d9aa7983e8954148883d47b09147cf90f31a40f61d4c939c27447c830c90d2428de12a1d4ed08c90a1d4419c2055354394808ef1f63b4e12043cc6285987a9921da3d8ff4743d4dd08516a738608dd354808408a910b3bc6b83ea0645c4aa2a06712c3183f0a915c808ff0631bc22517394454fd07e90b15c454670911bc7586e9ae0e676a1a4682046f06b15a3e8408ad4547a8728553f42550b05f46c37c530df0fa82886833a063c47e8c243c18c418670be848868b32d4a50379a21923e47b1724641ee859ea1aa2583a89d1b22248c9ce0f60de1ed0b1172e4ed06f3f4334858910be3ac52844c9145c76a1a0563ec2f917414384768cd1ce4648882a50b1722548ba3a0ce828fd18c99)
(br 59
(k 8 23 0x1d61bc409be8f8424f7404344571961ee7190307b44c8d87b87e9b68785e8b13bc7d8408848791ee6f8fb236254c30911de3ec8f8779ee12a3bcc541c30c6d9031f61c4878f7085384548489fa318508830ca3bc5a86f8f24143bd0745c2145c8810ef2545085a9123551902d4db0e23d8488690c62264a9860b51ec8111323230c588ae1aa274419c26b88c86aa263ec5985ea0e0f68f8a542c1f4414851722cc5087792a1ee2746a8c914a878649127980d83f0e22a4778d12164041de1e4851122746306307d1124044a986748619ea0ea2944a9e61b630c858ae085194708f108e1ae418598373247b09107d2741e47b90a4044048990320c6f31c0de20d1f1f60fa528751860a1404769071f640889075464e7)
(br 55
(k 8 19 0x4744047a9660f91667a9961428c8808ca14232c419c60b32344e9192366e8c308c9ca45cb9065a2a20c18d1d2b4c53c5011f629439cb90b94747488b8f344c234529ba0e62950d0a116620cf502f10d2342385f4642943d8a11322450b0813f4374568b91426d82f850a266188988d1031da2cc831f21ecff31c166798c31fe39c2a4f508d19c1ea434e720c4647883321e135171191e2434f70ad2d4ef09d0f620c3e8d922232c1f448a122844248990b1064549905292239c434811e413a6391f3943ac5289d22a1e45089945c1fe418a13dcdf)
(br 142
(k 8 24 0xdf047132204c708f8be19c7b08d3fc0be3fc0798e31830c5f0df47c879ee1be17c5288d0f62047f82e2220c6234708fd1522048598e08e7383e1b214a2643d88131c7384e0c617c528810bc1226f82a467236394c70913fc37026461a3e2f90f18246c17cf722e0f67f8418a108e37ce70fc264418911022341ecdf08339c18c3385e18e20c2f8851221b83187b43c444409ee8382546891f31cc721e2542f8fb236345091f20ce46c7390f40c8687c9be23643c6fa2e17a0328d8f90da25473a0e03d8921d4319032366380d687a360c91f0be2a46f83e12a46c5c9fe0c4444338df10c2a8709822744f099089132214630851423b47a8e71fe0bc7b07b1a40bc810339321a44087e08e4683d8fd2323842a48d102279ae1fa1fa8787f91a1ae708e71321061e4469be09517c6ba3218231c8d952132858738e12322646715c2041ec8d02391a1ec42883112204c705f1f66f839cc7264ef)
(k 9 23 0x254790b31b2419111421064e8868a12243f4910950691192045705f1d4448318fa1943748d08d0be3d8738ff22e36c8306b1221f4388428508fa3188908d1ec470ef08e3fc7307b86d9062f9033f42c4528598830fa45c628f619a408428c682817c8318613a4884886e0be1f84e88d18c3dc3c8e61ce52a1a638294728fa1922849d0da1425e8ad0cd23430c3d9ba11917c45d1f1fe6a84a88311a768468ff07e7a84189912a8684542f0b915a668529114142cc569da0a1234dd0569861967a8eb4342644686b102224329150fc20c2848d3fce719c2248289d22e17c5485f0a92b40f81919a10c17c46a3608d22e39d1b15a6c85685f244c71828a88a9be20a8782343a51b4547a86d0aa3044e8e708d19d0708ca2a3d44a889067234ff11f0be43c7a88a9be0ce469ba11a11a7385f10516c328339ba22a6f9de0ce18e2347f8430ce2a4878c1454758e709d3d411c19c8d1be194ef3b40f620c3998e39c4e83d48998e488891028682245f3f44f09914a234888418670c60ce408a507b0ae3b46e91a8a83348a8ad3bc7f84ea1e37c2b8618ed1322045687e0df1ecdd414234454810672644a891112102454638e60ce39c3485b10315c7a88c9423d89e18a3bc2e8a910520421463033892468318832950d07b18e294204e50aa454fd06a8f61421b2428829126183d9b6112244528570c65886d87b13a3b49917cd7))))))
(br 89
(br 65
(k 9 22 0x15a2d48a8f50d215a4688a8f51d243cbd0e9334cf0ad1427f8264468ae1d4318693b411a264cf3f415c348ff41419a6790f4740ad15c3b89222a3aa2e0673dc6f86788e0ee838339de0be6b91705f15a2545708d22e5f8779191fe3f44c8c61f88a84ca0a2a46f88e96a384284f50b50c54148a8f542424466909434264588a136433ce51fa3d84c8cf1522c42f85893a3ec568508ad2f4708789031f64148694a3786f8468398926784e8951526b86797e1ec759aa13217c2b8670751bc3b8529623fc4448f8f52742d47694217e4a83549913a4344a9ae6d82fce91ea3ac7891721e0ee19c6089d23616a5f8da1641eca905f39445c3a46d0b22a4ef07719e3ed07091132274f70f710a274ff42c095424549ea0e65082f8a13fc1b4549ae22a3e84e9ee1327e82850940c264264a10a1274eb0a11fa5c8469c22122a4468b912a87817c9d11a2a51d39c4544a8851ca3dc5a8778ad20a4e835ccb1aa548569be3f4dd)
(k 9 22 0x40895142244468f515c7e84688d8c110a5f8f70bf39c6f90b1fe8e82745743415c488d712a2748589917c4747e88516a11a2fd151aa1122448e89e0be2647e9ea1922450533c1222b85f12a1225f87510d2244048511c2244087a8e7254274ad0c11e23448593222e5285f942338738891621ce2045c8b51a24c88d8570ce3bc878cd226508cf0bf0f25288f8f522e43c778e71ba4349d1bc2041e49921612a3e88b90b1ce33c890a143c15a3951523a468509fe0e712a2fd1516a474264df0a10f26c8cd1fa428568cb244c70409f21e43e8f520e4342a4649122123ecb107d8854547e8e521e3dca50ad1721425291a11a4348886b9ca3a47a9050712242947d0c12e49d0db22232c388408b12e421258a021fa2d48b94a10a3cc688e9324911dc1bc42a060951aa3742351d3041ea54a362066684a8869322fc6e8a5112728568a51327b84e8cd2442144a8a543c244878e513a3350534c678f31ce1ce46d1d0cd31c6f8f71aa40c264e50a53fc4048693a12a6e87c88112233450a0a1ca8f90f2d42442fc9515211252863835c674749911a12a4e84c9ca0c7254548489321dc8184a9428684348d3744142fc7793231c6e8953d5090910912a48188d85f284428c73f444c3c8a913a1ce4881cc991ce274698fd0a47f88890f1aa4645e83b90a13a254e7234254429ba0b62047089d17a2444296a8a84a8899072323f4709da36c588c51172b444c850c21bc3e8d111b22a23e8293212a4543b8ad2d4244df07a92a244a93647b))
(k 9 24 0x15241ca10c7414414851aa5e85091a20a3e87d95a0de488224a9122414fd1051fa2b49507ea0a2f43f4b918e2b44693217a5880be60a0a42435cd51620be528d105f2f45693a0da1c67e8950fa2345c8ad13a5a8728fd0a12f45887e8da2b417c951220da4e9e210523e4e84e9422945a84149912a7e88d0771ce424858e11f2354ad3142845a88d09d47c4c8b114a2b4488953342a44686f1222643d8414731ee32c9d0da0f6758cf0cf2d4222548910f23c47a833a12528338772c4ed09d09d3d4628fd0fd254828569226e88f8b91622d4488d515a2547e9fe1622b44a84c875942245091ca1225c83b9090de528728768ce3c42b8b114a4e83946295a7e83c8fb15a2c44a89114a5aa1a11b30c31cb10cf142568508cf2542847d0ad2642b44c8b112a5c86a89937c31c488469627684c9f610a2b44a8992d41bc5c86716a24443c5f2743244e867899284e507b0c615c1f2409860ce858ef1051bc42cd71222e4a94542c4288354892a42c45f8df1ae2b49505692a318e70950ee1bc488b119a5e81dc6b97a45c3dc8491239c3194a11234448895414294294950953f4858ef33c29473848a2e33c36509071454859030ad1225888a92a43c3fca90338772b44a8c921e334bd2342543f4a5122314549052e419c5f85f06f29424436ca5214224528ee0f62121f8672545896a1ea15a378c302720e35c338a52f432c568df11a288378ee17c202288ae17a5887a88d0cd3c44090f16217c6306397a1dc750810ae1d5050848d13a45699e0c62f4468cf0ee8893a10f15a4348d9ce29423444a2e0be6783396a0c61244a97212a858658e919e46431cd910a3a82f8b92c40c631c5f07e3bc5882f99e172278d121e1d4c30a516a13c588d115a0be5c81b85f31ccd2651d)))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs h3 h16
  have h1 : 93 ≤ x := hlo
  have h2 : x ≤ 94 := hhi
  have hc : x = 92 + 1 ∨ x = 93 + 1 := by omega
  rcases hc with rfl | rfl
  · exact one_case (by decide) closed92 hr hb hs h3 h16
  · exact one_case (by decide) closed93 hr hb hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H3.result
