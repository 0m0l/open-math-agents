import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3`: all reflection pairs agree except
one, whose left end p lies in [22, 22]. That cell is red and its mirror is blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 that agree with their mirrors, except at `e`. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, x < 238 → x ≠ e → x ≠ 237 - e → c x = c (237 - x)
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
/-- The cells below 238 other than `e` and its mirror. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.xor (low 238) (Nat.lor (Nat.shiftLeft 1 e) (Nat.shiftLeft 1 (237 - e)))) (low 238)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma one_bit (k : Nat) : (Nat.shiftLeft 1 k).testBit k = true := by
  rw [testBit_shl']; simp
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x ≠ e ∧ x ≠ 237 - e := by
  obtain ⟨h1, h2⟩ := bit_and.mp h
  change (Nat.xor (low 238) (Nat.lor (Nat.shiftLeft 1 e) (Nat.shiftLeft 1 (237 - e)))).testBit x
    = true at h1
  change (low 238).testBit x = true at h2
  rw [testBit_xor', testBit_lor', h2] at h1
  constructor
  · intro hx
    rw [hx, one_bit] at h1
    simp at h1
  · intro hx
    rw [hx, one_bit] at h1
    simp at h1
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
    obtain ⟨hne, hne'⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x hx hne hne']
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
theorem closed21 : ClosedState 21 238 (Nat.shiftLeft 1 21, Nat.shiftLeft 1 216) :=
(br 41
(br 37
(br 117
(k 9 20 0x931061f46389718a5f8a716215c498c50753441d4bb0b11a2678d90790ba7184788736c271da12e29c23c3e88911a2747310e1ce6883c83e87925c3997a0aa4996608d1bc4782dc7925c1e46990a1a66384393a0f22f8ad1da37c3047f2a40bd1bc6395619639ca705e93a32c2fcc11fc598a30bd0e92dc538c71da4982c4a91a214e598c71da4b8da1c62a42f4ab0bb19e578698b717e33c478af28c37c6b8cf18e3b45b82f0b118e1b8628ed2bc930748b12bc5f88f20c1542a4678f21262f4678bf18a32833c791a62fc6d25c3b433cbf18a2b4448d50e72a4154769a24386386389111a3a889092182368608a51922fc468c23f8c60ce2ac2f88306731c378bf0c71fc14a3f9761da2fcb305f8bb284608638b124c6c91e17e1bca30c10892c44e84117628ca70bb0c91e43b4689461da5f92e4082743a88515a1c8508a9172244468549123743748115a1e83c8668ea2145689213a1e43f88918e34c6e8ba09d1e41e48d03c88919233902174428820f234c488891322b4608da18232c344d316e11a274dd18e3a4690a10bf274628bb14e36c36cb9087224354d115a2a8ee0f2304698588e733c18e5e85f14e1b42f16e17a36439cb11123787d0e723414e6793a2b42444e8c114e31c7f0a71b631c678b70d931433c990ad18e6995e0d12746397e3b495)
(br 103
(k 9 18 0xa924c398a31420e629c9d13e15228c9b0508ea4c8970af12e2844e8508c11524984b9323b81ce328de1c2264730c218e28c5a8a11d48f0cd17207a2f8738c51c63686e8651742a44c8a112a194670bd1841423683693219a388ee0cd2644a89d1cc1945a8d31d48b0cd1be2d4284568990d92546708b2a4518384c71be3649d09525c284388991542943a86515a1c24a82a48b1c47321c1bc37c9b1d23246383684a8de2745906f1c239c508ea1921645d0c91ba2fc610e11922d45286c8de388fe0710a2184e90d72a434ce10ad1966c8728d716a39c709621a61bc6c9424282886f12e28424c738bb3242cccd0e71924d86c8e519a6e8648dd0a926cab0971b21166f9721d2334a505690a374e1204768e11ce4d86590a12e21cd30a13747485f8cd15a008549621d217e6c85f9ca34c9d07293a354718ad09d2c41b0659ba1c23b4739361ce588d3084284648508e734c2fcdd1625185087710a39c3149b0dd1c632c7396212a6c8de11623c519a21ba39c25cd315e334bd1e43a4738e51961a63c832c5c8f24d85c9b21d21ca37c579363086c8d319a3886f8a318e5586f8d912e1b237c7f384354428e30d92c43a4528df2bc38c6f97a0fe739160e73642c43a8e334ca10b50b1364364df34483)
(br 107
(k 9 18 0x438830e624c15e4487d05521c6c8932cc2d4d105285e8fa1cc14e2f90a1387531cbb13a38c3f8890870e624cb318a1666c81f4c736c2cced0ab0de2cce504188712e4e87d132284bd0c40e51c4490ea1bc1249706f0c11c43a8fe1ca38c3883486f2f46d90a0ea1f44487112e24c47869154354718b31823388a18215e3083e9760ce5a84907128c2ec3b49317a4284184288d1bc9704d04522431c5c8d518431c5d0c71c6428728fa3f8c611a2142344490617431c2e4638dd1c63f88518c2f8518df13a18e698fa07f1f44486d90a378274e51423493e0e519a448142224e915a428ce1123f87488304d11a3f8c21821d236c891a239c750890e320c3a8ca192224688931c61d25e86d8e119228c748c23e8538c10993445e8e61b6364628c90c7344498cd0c73943a4bd1a43146c8e71da3741787497a394688728d919a4984c8931fc7122c3044b834c672ec428428b512e3346f85e8c115a639161623444288917a39832cc11923a4718b91763f84e88d08d1a42144e8ba6c8ee1da34c2849f15a1a624cbf0d937c132768ad18216a4f8df29c38c7f06f94222c1be418ab22432c7d1325e8688a11562ec4b8199121c6588db1bc29c2ccd91a6748698e31b228c6d8e521413a748d915a31424cd131c6d)
(br 111
(k 9 19 0x3e94226c790ea1dc38c8f0e6186144650e3204344728d91d23849d06518a39cb90589161563849d31c1021d43284e17229c8d0a72f4378830db274d50b91aa38c3548d0e511a4e8629220d5134810790d33540e49d1d438c558b918a2e83a8548f2204650728d121c2e4558f209a408748a91863a8c22f85f88d14217e4d86a9a6324618508a918e738284a318620c559723682849f16e39c31c379721421d4478ca172384648fa2b47494a19626c5188113e102478791842e8a515a1944e91618c1e42049d19c1e4408e61c6354708e9102468578bd16e11e1cce71d42342dc931b4052154e71d2314568ee12632c4e8fa59824c550b52842445d15a0c22042293a0e6328498e51c6204790a10e521c598e923432c3b8e718e3e9ba067244658538e534c1fce109d28434c6e8c9186588e90c92a46892e192354628628c91aa2ac6d9221962ac5d8db1bc3245d8c526c3245d8d90c9314650c91423846a8af2c416e708ab2f438c4f868962354dd0d10621e47199a3a489)
(k 9 19 0x2dc648a915a2c45c8cb18a1861625785c996324e90ed3442ac719b61da6e81b4348e922c3a45185896632422c569c6488748e32bc2c46487117a2045508b1623442a8c91243a456952738e131c1123a45c85e932284af12231c598ed2bc628a7102344730e715411432c811661d2498d10e11963a4bd0ed1122042ccd118a398a719c54835424ce91b639c671762bc310ed17e30c658508ab1965e85b9a21d2598f238ccd0399b613e2f46d8ed1ba658539c616a39c6a9860e627c6d8c52fc668618e11d21d25f8668c932c768d125c3a47683687f13e2d4668bf39c24ce322c3b4738628ed3742f47699a1da6584a9b60832d45e9c65786286d8c52bc5f8659ce1da39ccd0e73546e97609539c6284a9963446e86d9c6354768e10c517e1a47689d3a4c7304116214519c62a415cb30cb2f43b44588312a21cc71a236c3546d89f1923445e8dd0c10ca374ed1c6628638870e12dc6a8cd0b709b31c439ce17a38caf1d431c6a8659da1da5e8ad2c419c458458f215a2344a92e11625c608dd1f438c6a8ab1dcbb0af1c615e748d10e3284658688d515a324609ce539a60e131c4289f0b919230ca511a1866289d15a11e5a8708c92f43a4cd0d318e2ec748e30b33b4d50a513a31c568db18a3545988f0d338c334ed2dc32c518c71866e8568b51aa2f4374e318a5f8e73641b47689d15a33425c4495e1c61b63047f1560da2b85a8ea1b24e86c8af2245d8de182344649620cd146598970d92e436c5a8bb354364659824d86685511a2d42bc830d118a2b4970c1166738bf08d16a3344e8ad2aca70648c317239c6d9462b4658cd2142fc2cc5b8993342143095e15e32cb50e31562fcc306f19a6485f972748608e30f213670832ccd1c24b87199211e304599ce13a5f97a15617a64864986334344648c139c2e4648c12fc7098e0510e2458648c21323649b0ad36c1cc638db3043246c8b52c42dcd1374e5)))))
(br 79
(br 107
(k 7 11 0x9d3a47098e0e331c97146718e91c22341d2428bd24439c5e9326984883844131c30889142578d339c598c31122e429c5e8a513a2e4e91b6608508e91c20a2224d137c284304db1c61367083786098e5c8608b91a24c9ca14a18450822cc116232c6d0dd17a1c262922186182748b923432c8508b1c2284890dd264d9)
(k 9 20 0x172364658d10d30ce30445897122748489c61a63641d4671ca708688cd0a5162698d50c11a6334ed0d31b27087a1722c41d47139c728e91be2885b02a1a43b86990a17e34c708cd364214314d31c21483e82894a2544c8db0b70b122c5d0db1823846f08b1a6304708ab0951bc750c514e254150df19a1e9ce398708608a534c18a698df1a24b8698e11ca3b46f9061622944c9ce1ce34c34c609d21ce6f8699c2148638cd10a1021c4d92fc364738739be1b26686c9c203633c2a8e134c3d06c99e2ac394e70e137c3a4cb144870ed0cd3a46c8db0e91ca3b4b90d938419c668bb06d39437cc11bc31c6f8e539c214394a90b931c488bb0ed33439cd92fc18a3685698e1d2314c10e12945987399e699361b21aa364df06798234c34cd93a43142ecd90c1354679c2116334699ce46833cd91ce25c3446c8d537c668658e71be1d232ccd0df1b26a8ce1b236c334739d237cc10e91c2304304689ce2fc5685399a1ce33cbd34c26c5e8d50d919a5f85e9c238c3542fccd1be5c9ca5086a8598cf37c3046a8b909331ce902f9b2334608d51be768688d91da708348e11d228c4c8b317237c668d30df33ce71b65a8588b31b61d2698ed19638c1ca1c4b50df23432c7d162274b90e71d20be769321963345c8b12243145a8d518e488d90d51ca38c6c9420e718a748ed19e37cc10529823145b8db196196679c2578628cf1a234c6c8cb0cb0e51b24a8b51b61d45b9c21826a8729c614213a6c8489c66f8528c70c7214488b508310a34c638b51b2294390830a5214270e515a294488b51aa3785a96e32ce90b510a244244df091334699da618708748db1c6668a30db1da1c2638b117a38caf13a0e131cb50a11a2314d309d0e9116448499221422248d0cb11a349be1862b45e8c517e2c4314cb10e196428b518e39cd90db0813a4688b317a1422e4e30e91c636c99394dd))
(br 103
(k 9 21 0x568c131c1026e9a62ec668719aa36c6c8718cb18634c204db0c33643345697210e2e4d10dd17232c688ad324df05a8b321c1544b8ab17e6e8608a11ba25c5f9361b62cccd0d9196618234c91b63645895e7285c89d15e2941ac2bc9b16e16e5d99a14a1dc4b8528ca29c63830ca512e4a9820b13745088d0cd26c20caf1863242dc5489b13a3784d92e0a25f9ca0a12944b8ad0a129c4d8af34ce906d8a52d45f8c90e91462b4529a618e34cdd0951922b4304cb17a4d8c30b518e304b93b416e5089514499154328710b91e41c44f08212a3588706512a5f8ce28c234228650bf2547685794a214db0a515634c3c8b90d32c44a8ea19619626c628ed17e2946514629c2848f11a172344df0a3264830d11625d85c8c11a210626c5f93a12e2144a8752f42ec41893294e90a71723145f8e3334eb0d30ad3345d8eb18237c1dc598db0cd2dc6f8ad2bc4286f8eb0652746e9961422e4598ad364e106319a2d45c8d114a1a2204271320b91263c8ad12a128718a11321d82e4810de1723189e14a1d2508bd22c3acb10bb0d515a698749be3942b45c99a3a83c8af19a37c7598a1d2344568991622e4b30c90e92c4708d131c31ced39c3ac7485c9b21ca688c90650da1b24698214615e5288b08b1d220c9d0c924c3846c91a3083a4eb093394608609b23883684f1ca1c45e8b30c61fc4d8668d922c2c4b51da1b2708d11e4334728eb06215a354930cd2f42c4568e921428cd9224d7)
(br 109
(k 9 19 0x6c8e509b17a354718719c2668708730a521c304af08f1945b3649b37c5d8c10be14a21c731be3643890e2cc7087a126364528709be2ec650b90de24c5e95e1b26197e152244578bb10a1727286298e738739d24e9da38432cdf1ce1e83986e09d0f44c88f05430431c3d1be334274669ca438274931ce1cc650a90e71c2638cd0b93949b0659822e46695e5584d88715e194398810b117c2c45f97217629cab09516229cd504288126c2fc870cd2bcb305f18621cc134c394748e119a19a384ab0d319a5c8558b71726a86f8e119a5285d8e538c3342e49d22417e748e51be6091a14e1ce17c8f1561ca334b90bd19a394890cd0e12bca50d938c13a5f8cd1ca37cc109d1ca3346f9aa5086a88f0d92fc578699ce0fa1b4448d537c1dc6a8af3342946f8749aa1b47388512a2f45698e648578688b111a538438a50b71dc5e97e0c93a4c70a115e6f8ad08112a2945d8a91a22f4648ad39c768608b7334eb0ad1c215e2b4cd13a18a6084588d14e26c629ca0d121c5f82a94e19a3285094a31ceb0e534cdd0628b917a294c70dd1aa2e4a30e33341425e8cd172264709ca16e3a4649d61862e4598a515e1662ec99304d7)
(br 115
(k 9 17 0x528e12845b86f94a378991560991e4630d524c32c5d8e31a22e87290e0d6394344728fe19626cbb0528bd304698df1ca538728e31524982dc6b354528b7156174a70a91a24985e86d14a1747f0bd1a67184a458548698cd34429cbd097172304e505492629c3b0699a22ac344930a717a728ee17a1dc728608ab2a4bb0528cd2ec5e8d10a51fc344749261a27291618222c2e4d338c4d0e916e30c568cd0a91d64986097a1461dc708bd0e91c24597619a32c759ca14e14e5487597a2e4244b734432c699c63a83a8bd1a23745c8538bb1ac3ac688991ba2e4e51c60cb394758549be4996609915a2e82b45d24c2a41b0568ba1c4408621d63342ac4c8be1be3ac8717635c770cd234648e10c11563ace50a90e52346f8ad32c2cc658c32e4c504d9be1fc1be5987f22c1863388b0f24b8af0dd2ec5a8538e11862ec3b8df16a35c1fc6f87d32cc110a192304689ca1ae324658658b31045089317230ceb2c4324718eb0a516e28cd11c215e25c3a4b53040ee1d2578e11661166f85d17a4a85e92e2b4b10cb0be3243b88708f1cc518e12a4294688a912a1ca5589b0a31ba37c931c23a48107496a2dc5886598a2a47085b8c13441964989b0e62a4648fe14a24c5e8c915a719226383c8a91762bc116488d10ce2a45798e1562ec324e30ab12e6598217a294478438a7304658ad34ced)
(br 97
(k 9 18 0x2dc374a310e1be2d4608eb38c53837ce32c413a718e91ae2b46e9760e314e3189331437c658a310a1be578578c62ec38ccd0dd34ced0e318a0853246695609b2d44c9821b238c9d15a3ac264558eb2e4e5037c5f96e1da37ce3244cb1aa3746f8ed1c6304cd0e31da3847509d1ba5886e8c11b27486c8df35c2344289913a364668b9394569661422b46086f8e91da3980f88e1da1a86c86e98244838c6b1821265d9ca11e2fc394ed12e708394970a137c668629226584b8ab1ba2846a9465e832ce51a63242bc5a891176304699d21a6768d90b10c525cdf0df0df2d4728578df30425cbb38c364384d30a137cd525423c2b4670d91d65f8cd085374768e50609ae354728729da3346f01f1a619a308eb0d528c6587589d394a709312a1b24896e14634c728d913a13a2f8d517210a5990e19a394568a70ad1d42ccd70ad2dc304a50e51824a8fe6881744c8610af19412a578bd2447f06524c348598d11361be5c8bd15a4384882c8fe0e12bc650ad1a48f0730fe29c3648f15a3785789513a1ae498990dd2f4569061da3a4708e315a428718768e32446a89b1622ac2bceb1c2448354689263746b8e905f05f394851c60ed1ae4989a1825e8608cd1ba578e11f4c7)
(br 91
(k 9 20 0x31cc917a1b2324c50411565f85587318e2e4d10a11266e9be32c6a84085909e17a3187706e8d52248b0fe0fe5489516615e5886698a70824c3c9962a4668b30bf19a708c718a18a588d91ba0d22bc508d92e42cc5c8cd344e506e89d156294890dd13a4385e8cb1b24084d8890a12bc5287f19a1ca6e88a2e46e9961dc538e113a2cc2ccd70c73243346c84e9764d8ae0e5166668d32341ca6285e891166294cd1a613a6c8d20972bc34c728be12e274368fe374b106d166688688c51ca25c4e8729a65f9d21361c24487092224c518ab16614a25c4e8c73a4324bb09334431c708d10f2394cb0d11122b44e8bf3641ae324d11c22eca90dd1ae589da15e28431c890b515a4985d8ad1423186d07f15a1cc668ee1c23549513a29c14e4984a95e62818ccd0da0fe4e8ad364324748cb1ae2b4638d32a43343846c9223546e8bf0cb1b2254e91ae598ed3ac20c1f43f8449062741fc9112e2e87589111412a579620d135ca507d08f1c22ac9112a15e32c6c88f20c2f46c86e93a4489718c2944a8a311e0fe1dc910e61964b8ae1ae3ac2c4911563a4708529b20fa244399921a6688579721a22ac791bc1be3544e8ad2442743c9ae1625792615e32c748d718a1225991a18a2cc4785f16a2ac364a50d918e4887d0e5374254628a515a758e1204e3)
(br 85
(k 8 14 0x709a2354658d71a609d384698cb0c73347312616a448cd14e34cd11721666e9be192354638e10398a7354df0c9142658568b914e374d73941824e86697a1a24986b8cd31435c669761be2b4c70449262f4a70e11a22fc488dd1ae599d61ba35c6386f15a17c2ecbd05d9161765e95e09b3945d84992e18a5799a1823ac638e50c5334bf3a41be418910dd2ec5686e9923a41be5c8cb15e7285d8bd172324d709d18a2ccbf0dd1a61926b94e718608c90c10c73a46f8ae112254488e932c3a46583309935c770e10cb3946f83948935c2e47708437c648e9114264708c92fc2e4608e93540ca1c45734c28c5f85c9be718458bb344ed)
(br 73
(k 8 14 0x1ba3ac638cb244418ad0bf2843a8d738c374759a21222e4568d71ca374990dd0599ae374eb0569ae38ce52c41966b8cd1a207d32c568d13ac2b4718bf1d6728758e3374bd0e30d70e513a6594214e758468df17a35c890871ae244528a11722fcd10eb1c66e9aa1ca32c6a8d105f8c62f4478c538c6b83148f12e31c6a9be19a7599218a0a31aa4597218a3586b9621be4d8bb0e332c568648d7344364dd3b42ec2ece51ba26c5786e8bf3b42eceb14e17e7185a8c11ca38c2bcc51b23546886e9d65985a8c91d616a2eccd0e319a3b45f95e638668bf0b531c31ce50dd18e759961222bc2cceb35ce9)
(br 67
(k 8 14 0xd10e535c364cb17e1ae2bc6c8b317e6a8d30e53742f434c6e8bf34432cd70a115a374c90d91a26a9be224cb0a73545684498a1626b8228c71626e85f9a21a24c8598dd1a231ca50c515a649d614615a6586a9662bc728c506597a254eb0e51a26b83f97e7084c8578589965c85992a1b22cc6987d12a354410a31966886885c9b2388ad0810452bc28cbd14e344dd3b4364508eb07f12a5789b1a21d6538668ed1ba1da578e12cc3b4598d11b26b83ac699623b4538a532c3444e8c70e131432ced2fce9)
(br 55
(k 8 12 0x648649ca3546a89217c669d61aa768e30d513a3ac719c20e53542fce31321aa528408e338426c519da5c8658eb1a61964186991e1423ac658e11da51828ceb196304bf06d1da4d9ba2b432438c6b8bb1a61a6588c929c1d6648e11da2946a9461ba3b4708d51325f85f8589c22646a91e6885786b1a614a6584b8c91021dc5297617632c324c71fc34c658731765f8758cb1c24184c8639923545e85e9761b2304a529c1d632c5f8d72f42bcc926ce9)
(k 9 20 0x374418bb1da2cc4d8708fe17a4b8658a717e2bc8d0af3243744684b94a31c390a50758ee26cbf1da11a648af17a2285389711a1b2224a517a116648a20ee35c658c72c438c25cd30a718e418af0af18e4586889515a314b326420c5d8af16626c1ca2bc4f19a3b48b1a411a2f8ad17a1ae768ea0b206632cbd0e235c7186b9da196164e10b111e2bc538a332420423c768df2c44684b9aa264b90e31da2f4668659c215e15e6b992448428a514e1c2718ed0cb32432cd50669462745397a688ad0e115a2fc518d71aa15a6485784b9c21f46b8912f42f45989b11a324690bf1ca2b4648648e128c9907713a22c35c569663b46c94a1ae1aa314df16632cb1374274598d51ae32c768bf12e1a2274e114e1ae32c5d8a73245e87589b15e35c2ec7d0ed34c5f8e109b1425c9321962ec5785d8ee2cc1ae45936348598bb0ee29c4d8ea1961ae4d857966192538bf234e915c20435c5f94a14a6a8708691c64c852992234e114a34c658d70e518e6488d0e5354214578c938c35c658d507d37c25ced2c42bcdd2e435c5f828cb91ae4586e9061ba3b8578d525c538e216a2f42cc2c4648d528c4784292e5c8bb2244a8658658d5384718ed0af0af32c708eb2c411a518af12e196539921aa32c810708d728c5d9326286e8e10b935c2fce30b134c5d8cb2842fc758d714a374294810bf1627686f8cb14a7086585f9426a86585394620cc90638eb28c5d8b3264d115a1963b46b8a51a62ec2bc254578c732c1626591617a2646e9763f8698cb0e30b12cc7f0c931c2f4bb1dc294608c716a32432c910a534c5e94e14e304708cb06498e458728e314e2f4af20c1762bc991c63b43acbd1a23846a85e86495e5885e902294973a463))))))))))))
(br 39
(br 113
(k 9 22 0x5686c8d127c5e8ab085234588c125c598ad17a15a37cab14231c23c4b8a318e2dcc90a112628c4b96a17a2745097e3483245a98e16e12c2f98206d152649a67382b44b85f11a608d30258d527c539b20851643084905215434c791ba1b9c209f1aa6988d16a13e508db0d31b2708638d31b6738478970b534c5f84b96e648698cb1662fcdd1f43245f8e70791ce3242fca10d5234c10c928c548559be0e7364dd0d519e2fc4596a1822f4568ed1c22d4c724434c27c658658912fc6f8ad28434ce70cb15a2dc5f8d118a5584b8bf18a39c148b30e534c558461ce34c5f8961d231c2fcd31a236cb50d90c539c5f0ab1a22fc34cc10e531c18e499661b2304c5234274378bf0bf314638ad3242dc2c86d9661d4364c5156284569ba52831c728d515a5386a86a982468728c12dc3046a8c73b46c86e8ad17a33c6a8d937c1e44287d0de18e4886a906688638e91aa2c45583c9be37437cbf0df33c6c8db2d40ea2dcc13842c4768dd11a3842d4251aa364d32bc5c8324bd15a18e13e6998a3b46f85792a03518a638ce1b62ac628dd1143b4628dd1dc2bc6c8df0c9176699aa0d323c5486f9aa1a63e86f9ba15e4a8aa1a62ac7094e1563746a87b11a4b84a8c11aa2b4628e11ba2e4b703d8db284628ab1ba2e4e504486d0f26587d0b73643585c8ad284364b32943944a8c90df244568e90d918e308db2d49b0508b109319c6a86a92a2dcdf0df22c4289706731c2f45a8428bd31c5895e1be5d84e8bd1be13a2f4e70e119e4a98207d3a436c5d8cb1e42f47107d3245c84a9827298610a2944a88d18e1623046899e0f212a5e8b914a2a4df1da0f234c518c131417e2c4df2d4569d61661ac738a704d1221221a8e211c1d64a89120c29c5f07711217e34c558e718a388389060d22f89617a28c748ba1be284588c51aa3a46f0d91aa314b70d11d23946294a18e6d8518c71a63acc91722b4d7)
(br 117
(k 9 24 0x3892a4f8c51ce33c7690a19e2e85e8c91a23e864895234568d92bc5486d16a1a233c234a70bb14e33c2b4bd39c3a45692a16239cd51ae1aa3a46b8ad314768f215e39c2f4350390bd1a47d15a16a2e8678d114e268648b31d24a86a8ad3641ec358c317220c4c8538c31da5990a3386a8a70352a46b8e70a9314569a60ad2bc538870a735c2bcd50b31dc348cb09509a73829ccb1b4c117c49832c348ad1aa1964886793218a1c2418ed126428658932246195e2e4688d90da2a45a8658c31762ac3b4354c5186344970ed0ca3448705693e2646b0df196538768d123c3546588f24c790d51d21622e4cb15a28c579a60f219629c628ad1da498568b134c344769862e44c85588f3642b4748688ed30c5c8cb214670bd0e91ae538698ab31423c4f8a7344769823a833ce11da0cb1763c8af0ed304990bb156348688ed24c10c7091217a304688791da384498c615a39c678db1da618688b11ba3545e9462e432c608ed34c354d90ed19e5a86f8cb15a1866a8ed1ae5494219231c6d8cf1d2384508dd14a18628c26c930469021dcaf314568b90b318a33c648db30427c678db2d433c569b21ba1e4214a51ae0bb1e4d515a548ed2dc36c4c89b0fa1c46283e89918a3c85b89b172314658de16e0f21966c90a2cca70bd0f220420c5192a7084f8599b6264c31a20041e45b8990b130c2f4e1079186628d117629c3f8a30647682c41dcc50ad36c5e8cf1a23b4790fe3084f8bd0a72cc688db1da33cb509f17a2cc688db19e3b4126598538953145e8cf1b6344768f22ec5183e0bd36c39cd11da3142cc6194e0c329c688bd1da224628b617a678318c30c92dc93304cd)
(br 115
(k 8 22 0x32c5c8ad1aa1ec678659d2172498f21722ac314679d230c67334488bb14622c4e8af0ab1c20f22ac5d8e118c2ec2ec2c45d9963c8588bb384830d519a21c27c65852176288af1ba498308e1196254c30ed3242f4528b118a14e274589ae334649d22e4c11661161723a89f12a1722aca916616e32c568e91aa304a706b16a2a4538cd0ea0d710e3a8da6886a86d0d66d84c8cb15a284264c119e7686a84f9823345c9766985b8c31922e4548711320b52646489d14a166549962b432c438a10792ec1483c892162498691322e464856986609ca1c236c2c46309124c418488e115a598599861562ec6d8e12642543d86511e1964e8a51aa2cc6e95217a3346a9a63a45c9be18232c318588d236c3b4478b31a21643944924c2f4568c130c518408479422345a8ad34c34c568508ce548e10af1822dc569920812fc7083a9961062bc9519216a598ad3a4c7)
(br 118
(k 9 21 0x12a2acd30cd354708b915a0de19a4b8cf0db15a3a4679a61623a46c97e3842f4ab1724d833cd30cf26c4884d9561a62ac5694a19e32c5e9c204b24c728cf1c25f8b91e43646d8b12b4668e5176364364b138428c498e91064385b922136334bf0cb1b25284d86c94a244364e12ac18a2547496229c598ab0cf1122fca515a698b919425c749c2608d50c52fc6884b8708b2194330d51a22fc470749823844e8b61c23c8344c11c24184c8591361824489518a3a4294db2ac6c86c9a62e4af0c518e294196698c50d514a749121d24a86c8911c2558cf15a2e46d96a1961565d8cf0b709b2ec2acbf19e20cd90cf1a23c8558e106a95e32c830cc348558cb224548568b11a2354182418d5164448a90d2218688729821ca658d51b61b66686c9c2224630d91762945586f8db2d43e87297e334930df0db304394ab19e2b4d317250821cd91561e44d8b31a620c364708b928c364e91621a62e4588d92fc569ba0db1c2518d10f21622b4688c61562c42ac9915a1c4d30d31b6598658d31c2418639d22e4d70a115a1d2384b306a10c0d13946993a2f8508e11a22d48f0911a22ccab0e91c26782d4cd0a937cd505792a194568708fa1563848531c34cdd172618304ab1260e2598b90970b6394668df0b736437c9322434c690891823a41a4b7093194410668d92dc5c85b8ab214748ee1262ac5a86f912254364224cd12a5b8cf0811b26e8b926c1525b8df2fc2cc4889d1563745c98634429c748b30549be6186c96e16e499aa2b4c9)
(br 116
(k 8 19 0x13632c6885f95619e598f21262a44496e166344448c519e3399a2445d8a3116274578274d715a15a254cf19a3745f86e88d12a578c514a15e3145f8d10c5334679266085e8930ee26c4186194e176578ab09713a29427444956658648649a23745c8cd2cc2bc618cd192678348b11722045784e9965b8618a903a0dc2f88d19a2dc3044e98a18a5386f2fce506089d35c2b49b0ab374468b90ab11a37458891166354c30569662dc5c96a334d909306d3642945d0e513e3e86a8b71ae3948d0931aa394bf09f1ca668528b9156658ad05c88124c5699e15633c408d92bcd305d0b511a30c708b908d35c5b0b91a635c578e21962fc538e11aa1726b8c617229c24c6d19e648618d70992bc5c8e116a5984985a93e186728728fe2bc324cf21c568324598ce668324e52ecc7)
(br 114
(k 9 18 0x248688cb04936c93068996418559861322c46684c892384689661be32cc90866e932318931a22ac18ce10d11965986a8cb1c22ac830d1166142659920ab324c319a4581b432ca13241b4688509924199626c528e119e20c9909b1ba2fc930cb15a5984c8ab30c264264831c21aa6486596624c6189210617e35ca11c2344618659321aa6493a5d83446911236c708631861964c86a9920c332cb30921886d8b11a21961a2419762ac3345f8dd1b6176588d124c2ec5b9c20d52ec4189315618a2c4db09d1122accb18c1a2658df32437c4c8cb192384b30971a21b6598ab1c2618f206e97e2ac438a51c20a5264418e135c384c91b461824cdd06935c5f8a50ab1862fc831c23247f1ae36c4d8e1264558c309b14a30ccb0c30c61986590614e2ac668bf1ba4986e8db0dd24c659661c237cc91e432c35c528e12643186e88708d334930b11c2418c90950a7264c325cc10b71861266d8e11ae2fc33c384bf1b635c850c917e508708db1865e8558a508f126668618ab2fc2fca107d3246b996548b902e4bf186374678d71964285b0d506197e5b8ad0ab07f30ccb27429420cd71563246e8b91c230cc105f9aa36c2944d9961361f4b70cf2645696a1ae324558c31c22945c8dd22cd9)
(k 9 21 0x354569462e4598bd19e32c568d527433c33cd517a35c8b3643c8b512e0c31aa1b65b8cf1e436c4189b1863445e8bf196338a3334364458ad0f23344e97619a2fc678d72a4578568cf1ba2fc36427c419962fcc50b909f13226cc51ba2b4d70cf15a374770cf17e4a86c9aa2dcc10c11ba1ba3a88d0dd35c4a8cf0cb354304658d515e5e8ad0bd1b63445896a699c206798a2b4508b316a6185f8c5089284cb0b33541e46a8a134c2945f88d15a284db0a1196588628c70c32c45586396633c2cca90b334cdd0658bd34c4487f06119c30c699421462843f9b62a432c32cdb0831a64085e93217a2846b912196588f26686586d8cb1ac354638d22fc33c448d531413a33cc5204314549ba1b62a4c30c735c569920cd10e17c539560af23c648ab1ae3d85b8b11926e8648dd33c24c2c85d8d22a4d518e6886d8ab0ab16e2f8570ea1944a85d90216e2b4558d7224254cf0b11962f4698c915a35c9d0a13542f4558b715a599c20b30bf23c408dd0bd17e558d519e458cd03e19c2b4538a50a535c2f4e10de20c2b4dd11a0de1f4c30c30ea254528b72ac1446a97e186344a127413621cab192234618a11ba14a6b8e117e309b22e4df)))))))
(br 37
(br 113
(br 95
(k 7 14 0xcb16a2bc34ca31761fc33c5689d1b62dc274e70bb314c106094e2dc5a8c318a22ce50b914a2c45a87d16e3a4569be658811d22845a8ad18a15a4884897a11a60853992384c706792a29c5b8c714a2b46b8b53ac31428cdd0cb27c2d4a115a36c1f43c8911b63145696e39cd9)
(br 109
(k 5 9 0x768cf1ae15a578a31b239c10a6487d1ce384c71ba14a1e4364ab186374e5)
(br 81
(k 8 15 0x31c3948f0ad11e1a63895e2dc5383c93e0ea1d23e86d0f2224479361222044a8538c71f41c43e9360f21a23e86c92a178408758fa2446288e1ca3ac8f1bc7d14a39c6f8ed0d335c1f41f4892dc638a706e8fa3ac5285a92a39c6f1ec11c324638c51ae29c6506b8ca1786e8d71ce18e698e218e33c628b218e29c7d22c18e50868966314568a712a0de29c638fa1223246b8eb1ce4785b8a718e314651cc3943645e96e1a6738738d31d64f8488eb1ce4785b9ae1be3accf09f15a2dcc70430d1274638710b72246c8b12bc2b4588d516e39ca720c1c4368418b213635c648ba0a21c4418de1ba324368a50ae3acab1ce3f84186f1361e4488af0d718a2d4eb0629da698478cf15a1b4c90d91962c4388913741f45689d18a2946b8d52ac5f)
(k 9 20 0x6091e1526283699e2f46e86a86a84497a294df0b7214d70b90d52ac22c5c8830fa2ac510c915e2accb0dd156314810dd1923886e8558220b51542d469144528b90dd1923882e186324c11d6728ad05b2144087d27c3048b05b9763047b0b91ce4984f8a116a16c770e70eb27c7f0468d31424f86509f09f34c770c5224670cb0b937c830619be2643d87d10a2dcd70c11d41a25b9220c71824d86b8f622c679922b45d0548a113a2bc5698e2ec274578648c339c5e8c519e6085289b15e15e6185791a2d4e53a42143b89d14a2cc3a4b517a2b4628d50d33742ac658b31ba30ce50bd0c32d432c559ca3a4569be1061be558ad33c1aa4885a99e2ec6e8e71d22b4af09b15e2a42a4748832243a43e93a2b4314648e924c384628e92942945a8ad1aa3445e9225b82dcbd1da33c508509aa1c2528e71ca1426e8ad1a24f8f20d11aa69862976274548354538e616a39caf18a0cf2444191634c5d9821a639c6b9b20c32d46b9ca16e15e678a717627c568ed1ae7592a1521ba35c739b222c33c618b73042dce50b51d62e4df0cf1ae37c768e534c1ce11e5a8a730432cd31ba3942f46188f1a66f8d92bcb1))))
(br 101
(k 9 21 0x2ec4a8c53341646b9b20793646286c95e2ec6f17a3742543a8c51ae374c109d29c10e688a90ad2cc2a4a71b2699c217625c398af16a28c0d2528ad31c2243047514231cd30bf172384698a516e6c9da08915e34c5f0e123429c4b93a2943c87d08911a2c42a4d11d42f44089f1262a41d45a8f2294cd0d118e2c43446d0db1622e4811521da3286e8b126c2e47091a0f22a45c93e509be09d1c22fcc70ab1ba274d916a1da33c4b8f21b25785f8690ee3443443b8f2668628a51722ac4b9a67486e8b90df1ba4486e8c71a4254638c911a2d43a8668d20e84a85c98e35c3a8b519e20837cc710e11a254448cf29c1f4669ae18e254b52c42d4668df11a3741a4b70a9324374bd19e3281a4b70953842d4c919e3b84a87489526427c690950fe5084f8bd1f43a4812fc29c5886509f13a448589ba16a509aa3b40f2224b319e3b4549862b4eb0552a46195609b2ac690ab2346385b8e625c23c328e914e5a87d04b8ab1d46394a1825f86c86c8a22b46895e1b6304569ae16a2fc6b88d2ec2a425451334344d50d914a254628ad112156608d10a53a48704689d1242f89308d21c0fa2f912648eb394186608d31b63ac748618ab11a34c19c5386f11a23c510cd27ca904915234c609a212e2b46099210e1f4468951aa3b4b10b115a0ca1d42893a1d6469720ad24c4d89713a1362b47f12a14624c5989d1cc384548b113e3e84b8c7146334728ed23c3ac638dd1d2468d20ea0ea378599ba27c4d83a9621ca344548bb13e2f87299a3a479065126152588b306528c25c3f8a30de21828ca929c2e49b0791666e8e9204e7)
(br 107
(k 9 19 0x389d23ac6d85688f126294d10db1b23a4a10699a222c4a8db2243647483894617c610e91da5c86a8891d62e469912284758c31a6354a30e718e6c8ad0eb17622c699821861dc2f4af17e17a55868926748d21161a2618d30b9142364a30c11aa23cbb14434c6c8b90e92ac2e4a10e91ce394c108f0fe1b45c8d50e6688354c71b233c538ed3ac8306c926093364d10b928c25c4f8639462dc568c134c3a431cd11ec1bc5c89314e16a3646319e11e638ed3ac2f4688c730cb106112a224558bb0d91262f4a10e230c3646996236c3646f98209d304699d24d8374d3061946728d90af36c364699821ba26c374d31562ec508d137c2d46c9d214e2ec6d8ed3ac990ed0d3344344e51b617634c6c8569ca29c679160fe18437cd10d233c9f0991a6364950428e610a4c8d910615a698b7186369c20863645083b88b1da314930b109331c6d8d915c142458d918e36c450d933c2dc2fc639422acbd0b51a66885e8d11862b45886691217a2d86f8c1284a732430c364eb0d509d16a748d315a348bb1b61b62ecb907494a27c569a21aa37c568e92243ac5a8d31b264830cdf1a63946c8eb0eb1b22d45f0af1d436c688eb124990e51a6364668748ad0fa638a32c4b3)
(br 115
(k 9 18 0x12630c548b91a63a4146638c30d31262ecd50cd18215a699da1aa36c6297e0db156318569a615a548569862f8d21823445d94e1dc11a3b4a90d51da30cc11420ad33cd30c32e43145689514a3545f8a73ac354348c117e19a769a2418608eb1b614617e498db1e41a23c906106156498a31a436ca90df1b65c8608cd3a48107297230c7485c8ed1aa6987490219e2ac910810bd18e518c336c9b0db0db31c678a71a220c1aa3a4d122c3446e8d524c2e4578a719e7589b04a89b15a2886f8cf23c538459da2e4c32c43946f8459060ee20c3305f8f2218728920f22ac631761be344a90bb06d26cb90bf1a2314e905e9ca619c21822b4688bd19e1827283349319e2845698e1d66d87598a0ad24c4d8eb1b618e618cf2c430c698c13b4c91d634c548b517631c69091172344a315615e2ec4e9aa0ea0d25b8c50eb3546892e0e1354950eb20433c4e8a316a2bce90409c234c588e91520be5c9be16e2146f8e9172618699da2b4b3)
(br 117
(k 9 21 0x1b227c254d50e108c3848d0951525286a97a1c240870962324569a22f43188d152254254649aa27c13e6a8c908c3145c9c217a354810ad2643846e8b915a30cb117c2e45682c9aa2c413e6a85d8cd38434c518c32c4354811322f8568c53242f06f0e91a4344569921a23243a4dd15a176629aa0bd284628ad38437c2accf1a64c85085598a344648db15a408ee0a533c5b8679a230c36cdd1920bb344d509f1ba708ad07915a324668a33148f0931462c4374628e92bc28c688b12f4072748629462546d8460bd1866d8d12642a4698c3384a70df0cf1a236c9509f1b63444a8d921c12a588d11761fc970af17a538648e12dc3a4c70d92d419e5094a5f86185f99e384538d50b11aa30c5f9d22b424c4e8a70c72f431ca91b26e82f88d0663243746915a30cc50cf13e2345386c932354649a2418ed05a8c71ba7488f0b51ba518d50af1ba3543546e8f231c3746a9a62485789337c112234c51aa324324a92dc3a46a8790930f25b99a3b4b3)
(br 118
(k 9 21 0xd3314428b716a344538b30e915a16e26c708990e237c5694a13630c890d33741b4648890c9176348538b716a3949b08938434c3d932608388a912225c364690c3192449662b84b8b11224b9a613228cdb0d336416e4b8c31b2368588f61b630c2c4d32246482f4af16e29c3646f8e526cc109b186324698a533c33c228648ee2f4dd0649b233c5f8df15e3744b8c30d93a4374568c919e224d32cc650cd1a61b630c698e91a25286c8d11a6418569c23241d2578db1a66086c8569a62fcdd08318228c7085f9b6126648d125c1064599e16e36c244cd0c315a15a48916384b31cc2dc36c4999a192548b514619a10e36cc12bc728648e133c2d4d90c937c182668e119e25c6e9760db3346e8e11b2598578a31be6191e1422f43b8950770e42548909538437c7296613218a324698b3224330749061126486c966228394c11d21a6648df26c254528b530c36417cb518a2f49f0df1b2284bf2ac15e344c115a17626c5f9d21b2518608e51b228c708a533c28c304e52ac33c6c8e11ba598db0db18a324568e91566f9020cd1b224c6508711c37c570ce1823a8668df3143242bc518c5334708cf1a24b85f8c308b37c4d8c115a728728d9294b90db19a2d46f86d90a24c3a4608c31a2578688c13942842b45096e116598599be33cd93541465c8c30bf364558d30e51222b4c10b919a2d4618d517e2b4e905197e68824c6c8a234c1dc870d32f474962384c7)
(k 9 24 0x182176578b509f3646d82545685693a6c99e15e3545b8268c52fc26c628d130c6d99a16e33c6e86e9821cc568678bd1b26a9a670815231c568b9324324e10ab1726a82f88f1aa384d1284618648d50c916e628dd0a51aa6985f8831a62dc6e9a2498698bf17630c6a82a9723142d44e89915a6895e19234c598e11621c234ca10e11322c4bf06a86525c638610652246787f0649166297217233c4e88f0a314e409a25e8194bf1a22b4708b90c9294194568b921c2fc294b91426a8dd0bf15a2f46898e17e3346e8c3314d937c334638c10bb1862dc186708972f49b19211236c4a9aa14636c384c10e13542bcdf2e4678334db09930c5e85b9c219e37cc9314568608a30db2c4418ab17219e648d93742c46c8bd0db30c5c8548b90d22ac569ba1b2708c92cc3845a89d14a25437cc306a9161b2558e12e43546f8b719e374b10679362ec7086c9566097e17631c6f8cf0cf364364c30c30a51125a89519a579a2728348bb10e3442ec5e8af38433c639623240b4579122745d0ea2f46888d1862b452830cbd1a217a3a88d15a294390af11625c709aa0a32f45d8cf0e53244586a98e2885d8ab1c2408648bd1b630c990a115e2f4688b71b630c608e51a6588be1762bc638d317a1a236c6a8d318e348698a10fa12e5c8dd2c418e5b8d13242ac6993218234c6a9c23b8648a5051394324c70bb0e44c84c8d134c2bce129c33429c579ca3643647296e1aa1f4668e519e2b4d304a96214e6a8ad1c26390619a3642ace51aa18a2746c95e3245386c8bd30c304648e50773346c8dd2ec33c568cd15e394d30a315e364db26c3741dccd13a0ad31c438a70cd33c850c70c53346d8911c25786389d364b30c10e131c1dc5e8529a22cc6399a0c73141dccf1a2698498bd14a2c4e52fce9)))))))
(br 33
(br 59
(br 117
(k 8 21 0x2e46488519a1425e87494a1a21d42fc9d12616e37c7097638c1b4c70cb16e5484f8dd1d25e86a8b71be628d208a0f22685f8e1164a50c2234508850b70d523c790b71963a4911541d4314610a929c1acd11042845c932022074308308791c22a87e17a2dc4f86897e2bc6e8d21386384c97e3543a4af19e1a229c7097a1aa2dc518bb33495032ccd2dc648628bb142334d50d52f432c4c8a339c354c70550db1e4549be19a36cdd2040d620c9d12a28c5f8db0d5132344911921d227c6495214e2dc6299a3f8468c51aa0c51e4cd1ce37410a5b97e6c82e4668c50ea5b8628a118c3f89b0a137c2bc6f0c534c364599326b8678d517e19e2fc6b8d51ce3146d0db1063546b89a0ea6e85989b2f42dc708e318a668748bf19a254328a529c6f9822b45a8ed)
(br 110
(k 8 17 0x498750f61d234c5a85a0e20d85a0e45e8810c719a2d4b70a30de588378bf19a228658a315a5285b8cd24c22c5b8cd16a3d8314d91662d4518ea3086684d982364568920922b46583f13e3a45b8578f618e4986a8ce348228ad16a1024e862922234204748a31222d4890df1b22d42d45699a3c8668b51842d44689d15a2486b8cd15e294488b51d41d45a8a515a274468e20e332c3047b0bd1da38c910a714a6d8fa3185f8db0df3945183a8a313e5886d8c10c10943d093244648ad0cd1ca364e903d0de0ec239ae2b83783046c882224750631a2104588e1172224390391f425c428ed0871f43a4d91822b44909f0ea1fc37c8d0de0fc608ad1b421c4b8630bd28c0b48b1662b4710519ae2b46106596634c2cc62936348be1662043346c8c71a6658698bf196688578c712e28c698c136c1822b85988a172324528ed0fc3047522c33428cd338459)
(br 107
(k 8 15 0xb71261b60de39c678699d236c450ed1ce2ec6f8f63284a862895114264508ca2b45a8578730a121c8505d8db334508b51f41824b88516a3a8c608918c488450890e3244750b91e41ac9f08916218c5c90e0d524c4f8c115a32c690c91262e46d9322681c86d1222241961e8391f4334488658b10b92847d1142e4364991220da1e44c8912c4650db16e32c750a31da2b4608b903532c6915c1c93236c6a8c919e10a39c748cf2c45b8318d11a44f8318971061ca32c8b1bc22c31cb317628c4290e16e34c318cb0b72cc6d8ea2f84289d0cd16e2eca10e11d2208c10d31765c8768e108534cb106899a1b46f8bb2240fa3145e89334c9116a2a83c8b910a13e26c6698215a4589d0e91c2638af0991aa2e4639ca1b24885c8d92ec1c2639462d461)
(br 90
(k 0 0 0x0)
(br 100
(k 7 20 0x15a2dc538ce2ecd912a2945d8bd15a0922a85b90a3c83b4d91ce458598d919e4885692e1c23b46789727417e33cd91da5486d1460bd39c678d51da698768d31b2578318cd19e1ce53865952344368519c23b4e506c96e3946d8e108119c4c87289d15e748749aa2b4c70a513a1f41a46d06d0bb1d21e8ae196228408bd13a354344368a10d21e43887e19e668aa0893b44389910217a3489a1c22643e8cf1b6284748ca2b4df)
(k 9 21 0x16674831ce91b25f8688db176738598bb38429c598599c22ec2ec6094a2dc1626d8cd1c2344bf1e41a23045519a698728db1ce5c8354708cd25c3146684a8b119a36ce119422c2e4bb1667382f4970e90f4d3074932132708db19e1825285d9621764f97e16e0de5c8ad0a533c204e70ed3a46889f20c2e4678264d91a25f85d89f1327385999a3c8598538b7166658748d51c239c8b0b936c36c689a6468be0ae196344196668e918a31c3d09f1327386f869384970488c1294166528658c633c290c11b64f81c8cb0d24997e0d21ce4c88113e418e91c23447199a304314569b21c64885b8c537c5c85886913e1b64997e1ca37c6c8c50cb1c26694a13e738f216617e254631d233cd30364699622646309719a2fc7094a18a3483a4768d532c58926328688d50b1394294668bf3a4244698b139c8d1cc2fc5885f9da0f2728379d217e1e4a50ed1d25c8728ed0b13a42e4d120c3642a81510619e2cc6a89d0f4e10750d21c44c8811222ec3a4b11a2384d30e91b237c7286c9c23348d0e10e12045887498210234c598b115434c748b31ac304699da0e21ac8d15a7390e16e33c234e51da38c3345c8db25c264718e50cf3b4d305e9b63b45b85b92a2b4679c205932c1e4639b62442dce11c62e42e44c9a6739361ca1d2394c11c637c1c66784c9d263837c9b1c66a85e9a2162708678c715a1d2608a70769825d8a33342f42f44c88114e38ce70c13341b45e8cd37c728608e117a3344b99e14e1766f9da699420b11422e4e505f9da6885c8ed35427436c971061aa509be1ca32c5986599a2743b4bb0cd15a3b4c73a417625ce917a18a768d134c3446a81f4632e45e86d97e718264449be184128e91461243f8850a311e1cc7489919e668518df15a728e30df19a699c2364af))))))
(br 65
(br 115
(k 8 16 0xe11c6344548668e51a238c5d8568cd2c43348d22c34c728eb176162688e915616e49966658cf12e14e3f8a315e38c5d88b0cb1026f8d3274304518e310a274548e503b2ec126608da136204539d63087285f98217632cdf10a3ac4398a0c124c1b4348f20c23145888a19a3ac470e31a22c43086d1341422e43444d1146b034455334428409523ac2146f0cd1a45f0e51a637c758a107f25c34c758e328c5d0eb1a63346f8b24f85d8509a62a41cc2ac9f196609da1022f42c49d07319627c6e9522b42f45b8e9182324204379c62c4a105696238c5491a384c7)
(br 110
(k 8 16 0x394638589661e436487022c668de118138538fe0ea378824295a378df11e1ca1bc7f0c510a3c84489f0de2c4568ea1d83a8850e317e628e22886586f15a238758d11921d63c8ad0710de518e909317a438578cb3345504389922421c710b115a748718bf1ae154b90551ec1f44c8d2196364d10bd05e8d922428c710bd2e4658a213a6888a3586c85113a2c4718e51da34438cbd0e32a4368ce19e32c2bc5e8cb07427464865962208748cb2fc2dcd50d31c2448658b715627cd11642e4394e91a619a758cb1c63643ac6c8cb1e43145a8b937c3946f8d9136648334b716a21cd11743a46789b0c7122558728d93441665e8d91327584388d10a708b104e9563a4354d132c5f)
(k 9 19 0x324314bf162354508ed0a50fa2f4508d538c4a8629120ed1c2518538bf38c3146b8bf3043ac668bf1c65c8708c937c29c5d8bf18e6a87692a3d8578670672943b4d716a08f1ec658b307e728658bb3543645798a6886c86c9c21a47685c95e3143544d8bf1ae3ac7697a15e6886b8e51d631ca121c56831cd319235c6a8d90d719a354538b51da75832ccd37c092284d519635c648ad394930d117e19a6a8568b91a2354bb18e314384cb0e135cd517e2d4538bd1ae1aa638d90d938435cc515a7586f82ec8b18e6a8d91662fc658ad18a72835cbd172344658b50cb314e306898237c6586f8cb26c21cd517e38c5a9da5586a86b9822cc5c8bf1a632c6285f8d7196394d10eb2c43ac26cd52f432c284bd0df2e42e4c71622b423cc50c5344e30e315632c608ad0ab1ae689da4f8538ad1b25485521c5a87f1c215229c5a8321c215e4398a18a10e2a856952058668d716a17e548d3114314668d50bf1aa334871c63886c86597e18a758d71a64e83885398a2d4708ed32435c1a4650a11ec394e30cb0be35c7597e2b4a506597e394768d7344e90e31462a4578b517e32c2f47098e3346883a9a61c66b84789f17e2d4669b21663446b8c90cd1a638ca517a2d4e90cd06899a4b8608af1b24886d14615a284bb0d92a42bc7098e768748ab0e91a2398c717211626c708d125c718688e12a4df0af1a233423c6f8871a25c84d8e128438c5091a17e548ad16a7296e19a1be7586a8e232c568d30eb38c748668a515a7082d47b17e38c569921be3ac27ce915a384990d509b32c4f8e90ed1c23d88d05538c5a8ad2840826f8e11ae3a43644f9aa2fcb906a95e3ac748758e91c2508cb1b2588518d90cb0ea6f8648eb1ae728b5344cf)))
(br 63
(br 117
(k 7 17 0x2f4db0b110e3a85e8a13a4568c90db35c1d49f06893e1c6318b10a51ae598cf08d17a628db2445997a32c588e106f24c678e31b631439cd114e66836c6b8a71122c4738688c31d439cc530429c9f1be31c6d1da18212a2c44d8ea244748354739824f8ad19235ca91b214e27c32c6b0b335c3445e8e12541ce6596236c2845b9d22b46486586496e33c718ad2fc9d)
(br 111
(k 7 12 0x549ae688e31d2324588b91c231cd51d236c5b85b9ae1ae2d45b9a2324a10d518638c598d705199a688e91925e83845c8ab0ba1864684d91210e678508ab1862c49f1e4d90a11a21865e86b8d117a548598c72c4648b916a658508b11720d6618e904d384e7)
(k 9 23 0xcb1aa2b46d8e91ae3242945c8bf18639c6e8c91ae548730db3745089b14a1b65c8569862ac17c7197e1aa6b93a3241904a06b17e2545889f15a35c39ce9274648920f435c2f4bf1422ac618c91a23742fc559da1527388b0e6368e10db1c63a46e86d8ed1c65e8749263841ae3b49717e2545399619609a314588bf1cc1ac9f17230c2c4e139c2544f8ad1b6186748d7192384c7304156102708749965787499e3746b84f8d139c26c6585c9561d23b4930d11da61874966338738739963546b8e90e93b4598f21963b4db1c66680d1384166579d23546b8e71da38ccd1244581904a0c41e89d0f2214549461d22e47688d0e930c284768e3334354568b338430c658e10bd166224478b935c678539b61c2718ed1e429c7689b1c633c638cb15a6e85b8c719e374708ed0ed16632ce92ac6485b8d515a5f8e73645a81aa6d8e319618e748c909b30c1a4378a53447089222c5185c86794239c628bd1921da36ccb1a24b80d03e8890de6d8d1069384648e90cb30c7185b8cb1923a4b333417e284648c309b2ac528e70d52e4708f26c8618ab1b638c348a10b317e498619960ea2c44f9ce1623149b06b97a17e30ccb0bf24c648718db2847084c87d142738e6142136264688c324c5e8cb1c21267398e6082ccdb12630c658e315626c284448e91322c435461972324689460042cc618cb1c62645886a9723a46485b8b1344731160cf284738c517a3243b4cb1a23c83e8a513630c5c8d71ba2fc738c9156384c70941ba498d71923843846494217a1a43d8d11b626c1a4931563842e46b9423c82b48713e738458b332ca90a51721aa1726b8e311a32caf1861b230c628cb2ac1aa3788d156708628d11967385c8411962c43897e16e33c688c53746490a2d4e5)))
(br 53
(br 99
(k 8 15 0xa914a2c44e8ad0b71b63443d86f1c24a86f8e6618b513e2b44e86c9521da5887089f1365083a4c31c24a8fa16616e578578d32743d8688a716a4f83d8db19a2dc50936384810b1152304304cb0e91ce38c4d9420ce758379b23848d05e92e1bc3344b89b2842845e93e1da38c5695e1766c8e122428c142689862cc448db1c611260832ce719a748e10e715e1b456992458528708e32dc1d45886634438c6488d39c39c6b8bf19a3ac2a8de14238c4493e13e334758d71c2146578448aa31835c579a638c6c8e11ec2b44e8a50c22547588d0ce6191e0d117a2847096e1ca39cc10ed1ce384688e217a39c6c9be13e364509d22b487)
(br 111
(k 8 19 0x1962f45b9a61d47396231428cbd0708ea194a10a11aa468ad0d31c23a4950f4186658bd2a4758548bf1ce1a4e50d518a39c6b83d0ce6c832ca90642c44a89f0d32644b8738ce284cd0d911a2544783845c9165e85c8d70fa384a306926c4f84f8bd1722dc538cd2842cc5e8b932c7902087506a1963682e4cb19429c7118c6b8670b912e3145f8d71a62882e43d8a20f21a8738821c42dc6911c2b45f82f42d1a44686586a1a62fc6d17c0d22f46592e102738a70739165f8d3164284468710e61d430c5f916204698ba4e8738971761ce2e4688710464e88b0f21a43245b8c31762e4a10e91a23ac5084a9c22e4bd0d107b17627cb91b61b6618518b919e648b32bc18a5c8d119214e3c9962a8b5)
(br 102
(k 7 16 0x4889529c30c5b90e2ec3542fce918218a364cb1b62d45d8e327c224354658e327c354658e32544c95e738e11122c46284f9ca34c5d8728eb20434c5d9da1da4a8e323c17239cb71824d8748749da1926d83b4bb1b63a49f1c63449704a8a70e925c5289132c26c439b25984089519e29c6289f08f1ce7685796638ca3)
(br 117
(k 8 15 0x7b0d51ce4f8bf1e4d5166488851823385f8b713e4d85f8718cf1da5b9460b317639c5f0aa1ec19c4296e5382042c8ce2fc288548ed154344768d910a3c91e1da0bd304a9176364488429a60cf2446089519c8704d96e13e0fca70d71aa27c2eca717c32c508e711c34c7390e1ce32c5091e368568cb1862fc32cb30d31da1ce4f96e1962dca70b726c3a45b8f61b217e658c511a2848f2743142dcc914e23c3242c85d0c21541f1ba0c21743488e13e2cc2445913229c510ed16e2646d9420c623c3d8872fcaf0508b71543a49d0610aa3d8678a11b22f4738d51824382a8d71762044689f23c3a4a30811a23645e8951ae27c6d95e378b5)
(k 9 24 0x7d0db2fc2c4ed08f16e5e9a22943e88113221c448951621623a85b9ae36caf15a248398950d123c33c9b14e368588b317a1666886898a1aa718cf24439c658892ec3b45f8d714e1da5e86a91a1a465952698698a119639c11e29c438cf13e1e8b31ae4882505b8e12f46985399628438ce71b417a39c6b87d14e1ce5b8da5d8768689d21a4718db0e91ba3b4bb0db1c6508768db32c2b44c87d39c2c4718ed19e3449125cc103887b1322dc568c21c2196528f21323149717e0e12f42e4284e31923a42e4578e726417a319c23449704c8a12ec7388d1023384a16636c648d11d23985c8690bf1725e9522141ae2fcbd196152508e70b91c230c6b8478ca39c5f8e614a2e4708bf1e4324708b91ce2fc608c20d2152528b91ce2fc8506f0a51cc648e717e384af1242f45f8bb14232c4285094a17630ce71b4e508708d10e5f8b914a39c26c568a514e6984d8ed19e2cc3b4a717e39c3747390e4286288927c31433c8511e2942148708717e27cd51ce1e8628a70a73b438cbf1ae39c9d08b10e0e65385f93606f29c790e11ce2fc8f06f0f22fc9f394d905c85798a186659ca192718d10289ca6e8579c21c230c578bb1ba768728af1767382e4e535c33c448599c615e588589da1d238c4b98a394d31aa518b5)))))
(br 61
(br 95
(k 7 11 0x36c688bb0b13947695e0c43ac768628a53943acb117642962314688db1be3b419a349d2264931c614e2dc4986f8e522c678538eb36c1a4488993143a4758b91a24f97a17638c1d8a91ca19238c8b0e51be2d4c50eb16a4f85498e3b4e7)
(br 83
(k 7 17 0x36ccf18a1866b96212e5e8ed1aa3a428c558439d22ec510eb29436c374510eb354768d714a1186c8509861b25d8589b63ac390cd18230c334b1152364739361aa3746c8e720435c6d8eb1d24c86d86d9be35c33ce90d539412a668d91ce2745d86d3b4c90a51860e6428508b51823e89b1b239ce30a916e2bc39c6d97a3545886c8eb31435c648ad33c3946c8eb30c2bc6c99a2d4e1)
(k 9 20 0x2ac588c514233c438510b91be3a4678891a22b439cdd204528cf16e1f42dc891b639c37cb90e73a439c3e9ba344568767087099209f15e2ac890cd1a22c4739421722bc4b8c519443828c971563885b8e50ca39c25c5b8e7164628354cd1ce2dc728b1284438698c319e3885e2b434c508ab25419a508e1046244288b90c7122334c306c8cd284650b718e244618ad1ca36c668951cc39c508ad21c6e88e768618d314a19e25c638e213e28c274768cf13e13497284568728749be31c31c7593e3e81186d96e4485c86d8fa0a2508550c917230c768ce16e19c349122b44738c324718b10bd2645a8528b11be38422c728db17a618b51f437c230589862d4324bd05a9322c4950ec12e1bc3b1c211cb905192a2dc428294af1f42e4970c11c2458ca10a2f46c9a231418c6689f0e72dc334d116a1b2708669be1be394ed2845682288b04e1a62ec668b51be2bc6f0c605c08c498a315e2b8318af19c1b25d8a321c2646c8eb0a237c3acb127c8935c3745d8d91861a22ac668d919e30c628669ba35cdf0d339c1b2588211a6162288579027686f8c319e2ec6e8d70ad34cc90791622b46e8b719a3b4649d61ca0da768d11621ce678769b27083b4b11920aa1f4951ca7191e0d918e33c1642a9be238678e713a13a6b86b98e2b87085c9ce364768c908117a1b27285e0b1204768590fcaf0cd0a91023b4e50ea24433cb10d91ce3c8ad1ae47836ce50b11d4718708d327439cc70a31b62f47298a1be3546d8a93b4970b11b61a63a84909a1e42886d8bd1b42f4648ed15a3746906d15233c768c719a308284ed17a16e6d8cd1748706c8c72dc5a8c10c10fc3946d0fa2343ac6393a2b42a4369ba18e11a6187298a2c45a9be18e2f4af0448b931c36495334670d30dd39434c639c61567686998a18e738638b118a6f8b527c9b)))
(br 57
(br 111
(k 8 24 0xd118638c5c8ce164334750d11c64f86190e112384d715a2fc30c2fce313632c59962126314658cf1c2344c91d20d5324748891666d87a05f8a2384558648e71ae2fc2fc5122c2ac708e721c2fced0b13545c8558b927c3119a6c8e50a11322942b4b30a121c36c9b12618633c6b8d127c2943a8e51ce21c6b95617a2b45594e0b318a2fc8b13636c508d11c65b8f23ac1ae1ce598ab1261425b8648b129c2c49f0e721cd31ca368190950c3142344870d108432cdb0c51ae1786d8d11645c8438d51ce36cb10b91625f8618cf1ba1a26d8e716e21c6b8ea16629c4793e2b4748678c51a235c769924e8b5)
(br 117
(k 8 17 0x2ccb117a3446d8e318a33c769a62944d9b617e648539622b4204688bd3a43b4950851666b9023745888f16e3545c8a115a4f8588bf0ed13e6d82f1921d4568e91ae548aa1b617e648750951aa4f8ad1d212a6b83e0dd14a39c5e8ad1ae3147690a0342dc35c5b8ea22435ce30d529c678c51da488c119c2fc538d70dd18a5b8710a73543549f1323a45686b8bf15a4782dc5091e2fc5388917a2b4872743a4658d516e23c568a931c5a8254508bf0d127c354b30a726c2844f9261ae2cc871da338338b323ccd)
(br 90
(k 0 0 0x0)
(br 108
(k 8 17 0xc332c4f8bf16e36c36c718e11ae39c9b0e91ce558559a23c82cc589aa2b4254cb15628421cb70946085b8679562e4508c311a3745f8d71ce549922cc698bf18635c30ce916232c6d86b8a713e7186a8ad3847390a10a264678bf11e14a658ad0693541e46b8c917e39cb70d514a2fc5b8c509535c438e73043d04a99612a3088115a1d22b4a10e22c421c588d73443a45f9560bf26c688a115639ca909513e26c439b63841e98e07932c27cd51d22b40b22cc7923c0f2658db2dc688738e31da11e30ce109532c2b45b936166688ce6682e45e96e1c433c5b9aa264568e908b132234478d732c13224ca71362dc5988f0951364f887304e5)
(k 9 24 0x6a936314648749b61da508db1da558c90d526c628bd0db284970e32c41da36c9317a15a4d8a11543a4d108132c1d4648ad1ae7085b8e915a14e5089b1961c63145696217a36ce1214490d516e3a46d86d90e1c25f8538bf2c43a49f15a3685e8b30e93443a4db0d717e718cf0e915a768569621b61a2448e317e29c2fc569661aa588658e93b4678ce3149134c4e8a90ed1ba1da5e8cf1ae2fc498cb0b11da314e70930ed21c4789b1662dc39c7494e27c5506a9da384628cf1a2374748698d51a23846b8db1ba38c748920fa2f43a89f18a7392e08f35c6a86b8bf39c628768e721c3542f4e91ce3147694e0825b8768db18a4f8da6085486a8ad0c93a48b1362ac2dc6a9b61aa17e23c6a952284578c51da658748dd3442fc6b8af192374508410c11ae30cb90d114e22c5f88e10e23c44844916284588d11bc134648b31f432c5094a10e2cc6d8c33841b6608579862dc5f8c52ac1825c9ce2482fc7097a08c268c90d22ac3245f8ab24c2ac6199616e29ca10ab186738da728314438e5142324b7162162658589321c4568728b11b63b4d508b0ad2845f86496239c39cab1967484c8cb1aa38c768d712a688e131c2dc408a10e23844c8ad0d316636cd50bf156748e30b315a58836cb71022543889913e2b49b0b7344126638d10c729c284db162314718b332ccd)))))
(br 49
(br 71
(k 8 18 0x5f8b1142578c71a22d46f9861b225cc105f8c10ec304c91ca69868946182598609c61ca344344ed1c6284710c71a6394719021ce488768d70d12c4738c31821ce394769920be1543e89138c6686b8bf19a6c9160e728c204e50ce0e728c4115a1ca1a27692a1426b8618d9334394e32ac334334d90b73945a8df0e72cc2d4e30cf17a39433cd934c29c728e71da519c20699ce344718ea0ea328738b51422e4618b117e458518e51b234c6f85199a1a6364911bc394768e31ba408718e71da1c66e8669ae3645a8fa6582041794619c3b4c913e1466b8658930ea2045c8ed2c45682c4a11922dc870c51da364488e3334eb)
(br 83
(k 8 13 0x1924584397e182558d30d32446d0ed1c6374668d91c24484386094a334334ab1c21d2384911c4284568708e225c498950911822ec890c117636c7086993a3742bcd521c6f25c6988716a324718ab1ba15e17ce70e91c6528698e5384810a1065324738b51ba15432c27ce71923345f04f9b232c27cdf16a284a50d917a3845090e1b232c678a316a488588b31d21d2708cb30c79032c609ca5d8d30e92a41aa729461ae374718bd15e34cc70d3244374244d518e38ccd0e31d22a4649be2d47d)
(br 89
(k 7 13 0x2b42ecbd18e39c2f4793ac1e4bb1a64f82b487122214af0e915a2346081e4eb1a64f8af17c5a8768cb1ba2d4ab0510f206612a668e721c148ab16a338912f44083109a1ca1e4409ce1c4324850bb2bc688b525c1e4344970ca15e468408608fa6e85b99219a758738cd16e438b524c17c214cf18e39c2142b95e0af17cbf0891c25b83a8c717e2dc4085e0bd2046b8ed1ce2b4870b10ed3ac5a8d127c39c5e8b10b51da5d8d125ca3)
(k 9 19 0xd22bc2bc5116a1865886d8c11a2438c909f04d0c127c3344122427c209422b436c7d08516e28c6507d0ca1462ac4f91218e2845c8d50ca28827c8b1a42545c8652c42f35c10e178a312e70815e1942f0fa15c8b0ad27c4b9c61ce468ad1ce578bb16e2ac15a37c9708910a5b9c224c39ca30e33542549f0e332419428427c519323e8ad0971462b46789f254d704a87d35c284608ba234344a50a11125e8739b63246a90e0d11c43745a9121a62ac498af28438c508fa2b4ed0ec19c19c8d1021f41942e4b715a0bc3e9160ea0bcaf0e518e37cab0d715e0bc639461162bc1946b8b72842bc3b0d715630c5b92a1aa35c7d15a378718d50a10e71d43b05e15e30c528790d4186378951042844d15a4f9960e31a2578b51aa18a738e50af31c1e4429760ea2742b46590a16e3044292a18a488698bb2245a8668234cb3ac5a8e51e49f0e518e3ac678d30c31b65b89f0d11122b44a9764383849509538c388dd0bb10a448354bb1565c8698db284568d125c37c4c836cd52e47485a99635c3a4718cb192328768af0cb3945a8c716227427cd928435c4f8dd19a2f46f8852242444f8a50912bc5598a1c625c7686490e2d43346d9aa388428cb0cd354438d71823e8ad22c1ca468619da1b64c8a51a21a23145c8cb38435c768cf2c426430ccb0d2344bd06916233c6181f9a2648ad1aa518be0650e22bc3ac658be2ac3390a09f156144850822645684c8d91c4274951bc2ac2dc2f9460cf28c5d92a3c83c86d90a4b836caf16a3345b92612a0c537c6a8e20be214388de2b432435c5c8de2bc4b8ca0be3946d0738be364668f24585b86c8e718a2545f0b11321a83ace91aa3885e8d91ce2085b8d50be268ad21c37c6c8b116a31c264719560e327c5a8a33ac1b24c8e711a22cbb1f4bf))))
(br 55
(br 97
(k 8 14 0x4487085390e1be509b63b41261d8468be2b427430433876479a208d23c3a4438c92840c44e8451f42ec3389d2245698e0bb274228271da36c658428a116a1124b8af0ecbd0a70eb1565f8e91aa3b4568d71965486a992354891ae3b4688cb0cf1ae144bf06f9723286b8ed0d719236c5e8be5086b8250a238c5f8d519a478ad22c2f46a8ed1ae1b2658510bd1966086b9b605532ca70a712236ce327c3a4568669422fc284ed1c619a33c910a11c63648b0df2c46086f8d90d927c588ed32c23c6087098e274718d534495)
(k 9 17 0x214738db1c611e408538c9284284b108f12a0be6887d0ca13e2c46288205e11c329b66586d8ed3ac2b46885c9520a23b48109d2542b42543515c309c215a3a4488d51a61b21ce698df3041ca3e8e70c71462c45491e37c3946f8ed2846499618e374648a70c735c6a8bf36c284768bf1722b4354890e21da39c364d716a37c8f34432c35ca11da759261963846b86c8cb19235c324668d7284718ca1ba38c578b119231c3a4d519e3886f8709ca3641ca499963b47192a2b42bc11cd72241965c8d11c6364738e10d92441b2529ae3348f2e4768e71c235c648659d22b435c384b11da33c6c9421d2718748638a338c678e218e448448d517e2e4569b61823246b8d917e39c6d8cd3445f22c35cd717a3b4274a70c11be4493e0512244c8ae384224658d2104394768691c21726b8ca10e1d27287492235c5c86399a36c659aa087146478439123342dc638b52543645783f1ae334658be6882f4a31d618a2f4790a327c6b8e916a718ad09112a26427c4e8fa2b44786c8e21ca31ca70c73041c4369b615e384652fcab08711a1162045e82346938c708d11c432c1a4d714e5082fc471022f4648469962085882f0992fc538410e11b6468fa2b43746b8690d7294588bd1920a22c4648bd11c1a4e3224374308758dd1923e8d719a1c21444108118e1b4364408c22f48723c1f45c8a50821ae3484e9d62d43843e8a532437c5695e3283345a8df22c6c85e8710ab2e42bc5e9121d8ed08b0da6d83885d11229c3a8870fa23c5189731c23c3a8bd14e2c44c8d316a4f86e87519a274d10650d238c6583a4b727c36c5c962408ad17cbb))
(br 51
(br 77
(k 8 17 0x1762d4648d7174588bf186468449323344b84492a11234c558b91ce33493089244478738ab12a14230c8d1b62241b63b4cd24c710ed0d72ac6e89f1322b42acdf0bb1663646b96e15a37cc31d42ac36cd90a92845686d97218638c7693e3141d63b4cb1b25b8768d518a35c6d8769d6498368e339c790d317e2d45d8768e73642f4769d61a64a8d70eb36c7290a0c3284274ab1b61962849f1ba15a3a8fa0e71ba5d8b31da36c39c6d0759122d45c9260d937c7692a19a3644b889132284608b52f43046c8c72a42844b8b539487)
(k 9 16 0x19a17c7087907d1be758698a51923347094e0f26b87584f9b633c708d12bc33c738d11d63848f06c9c21c4668811221a6394db16230427c709d6438b5234d125c448b70b11f43b47290a112144b30c70ae2348f0d11a42847501d94e5786d85698e33c2c44788a19e2a4b308f344870b50e32bc1a4d90e31aa508479963049f30c0e2468718c31e438c254549b21ca364610cd31417c759664784a8bf1d61c6488c51ca1b45a90a14e17a6386593a36c3a8fa1c22f420439cbd1b62f8d50e135c2e4bf0611ca2d4b321c29c67859952344728699b638c344678b32442647198a2d49707d17e2b4508658e717c6285a8c31d6598658b93542e4569c61ce2544082c9ba2e48f0bd1d61b24e8b31be1c63a47929c9f2ac2c4991123445f15a0dd1862045f29c21c950ab284254538538e1196528ab2dc1864e8d91565786282b4a521c4e8e72cc384204ab0fa2e462864857972438689863748f0eb17e17238c5391a37439cb716a16a374ed08707d3645a9a60a21a4c327c0e71963b45e9ca1289f07d2cc6892e5d8728e714a4796a5c8c30c713a5085292a658738d1264144478cb3b4196668dd0873b4b10ab19a2e4658912f423c5883a88f32c39c990e71da4086911c334568ed3243b4479aa11e0bc208471721a2268619422b4d70a51923ac668af1ae065334768ad19e618669be2d4b30a50a505a66827ccd1d2488af0e91963544129c93))
(br 47
(br 77
(k 8 16 0x1ca648e709936c6a83098a34c768df20430c39c5f8cd1c23746122c3ac329121ce4382b8811ba39c558c30c32542144091a1ce2d44688927c394738df186458384a318239c6e86e8d92dc5690e348698e51da3845a8df0ed1ca3846f8a3166364af0c710234ceb0e51024c87092a1ca34c559523a8638db1aa0cd2ac5715a2e421445881172738739ba12e1822b8a71aa618458a315217642831ccf2845e90e388718cb1aa2e43b4a10990d527c718c339c6284c8a136c1726c86f94243836ca718a1d6739561da3646a8c50d92fcb70a119639c7599e3c8618eb0b52f4638608ad34c3845c86997a30c150769a61a65e86237c2d43b4b915634c6199613e33c3a86f96e17a4389a1c216e768db2846d)
(k 9 21 0x5080ec6090e2c45787294e142519860a317e439c2146748438c706d28ceb1c6146264409b61a230c409a61861d4cb0571862dc6e86d86c94e31c5a8b115a17e4a8738d318e4e90e0bd30c568951da5197608d3946985b8cf1ba39c568408b13442b43a986478b50cb1822ec6d8f216230c5b8871ce2344094e1a22b4a32cc30c688a30c31a238c2dc5e8af28c30ca71da2d4eb0239666d823cc30b52ccd30548f228c368750a31f4cb0dd16a2dc699764f8718204eb1a6364638df274274638cd0873043ac6c95e308b509d0bf31c6b8df2a43ac698af16a4886f8eb18e21c6d06b93e13e6c817a599d64385c8cf19639cdf16a3c82ec4e8ed1f43284f8871e438c7105e87632c4c8ea1c23494613a1945a8710e71d236c718df16a3c85e8cb1b4a72ac304394bb0bd13e2a4409ce3247685d8ed1ca6985d8a713234c589d20ea1863c88136c2244e8c51b61d4e107910a1f4e307189d1da3e87692217a4487090e13e39c810cd17a3c8748991d438c4f8d2558d106d8d11e4328718ed1f42a47509d30ccb0608cb1f43285b8ad21c748850e51da3846d84c9ae162304c30c33a4750e517632c790af1c45a8d12cc1423e8509ca2242f4870bd1963c87090a142388d128c9708d10218e18e658659ca2d46d0cb10e1c23a4491ce2fc4e8911462a4578bb0658da2fce519a214611ba35c628d51ce608610aa14e2b4598b917e2ac529be1ae344850da1a23b42a92210e2e4558a528c3b4a904f8a5102768d52ec5a8cd1e4186598d50db38c29cc907390e2d4bd03f0cf174b10391c63b46a95615621c168390e30fc990db087324568cd204710729523b45a8728ed1ba384748bd0bd2ac570b1192334810ed1ca2b4608d521c196608cd1b23948d0cb0dd38c2f4e91747d0608d521c32c6b8bb1667386a8cb1ae37cc30e31ce37c5f8911ae558658e51ce2846b85f98a1ca4c8d10ed3049f1a48b))
(br 43
(br 73
(k 8 17 0x768dd1d24b8d910a35c6f8bb1222d42ec6f8b314a2744784e90a1be3b4408cd22c3b46d885224651ce324c116e3b46b8a315a32c1026691e196428bf0ed1b23946518414a5084f8df1642cc658d71ce3547d0c31aa4a86f8ed1ae448738ed1d61648f05b9da2cc6a8668c323c6506d8ca5f8f2166224328658ad0fa768658b232437cd50549da2bc470890fa6b8738ed26c164688952fc690489122fc0ec950a517e26c618b21ca3b4658df0a11d630c6b93e2d47d0e513e19234cdf0d434c37c6994e2fc650ed1be394758c3192478da1361da3948f1660bd334bf1aa1861863c8bf11a1b65789b1243b4478a728471)
(k 9 19 0xa71660c31b6248cd0ea2cc4715a1ae29ca10a3182354569361822ac598c30a71926a8ad1be3e82846c88e0d442830c5d88e2cc1a8d21aa37c7d0da4a84c8ad14621428c810fa1da3c85087919a18e3a8ba1823a44c8ad1be368760dd1b64d8ab1861561e41d97a1b6238c90e919e374569661663246e9aa1a22ac4d9da0ed124bf1c43345d8cb0b934c450e52642548d0e52dc688b51da16a6285b8a330c750bd1ca2142ac951122a4314811941ce508b719a1d639c618cb1da3a8758c31223286f8cd19232c591e40e33ac6c8c219a3c83089113a3645a8ea3e8728a30e526c758688cd34c1e4ab03e9b22bcbb1c439c7685d9ca28c2ecdf07916e758c31b48f06f8cd0ec508cb1ae0d72249504488e0a4790668f223c658a50ba26c33c850e71b6374811642ec768cf11e3744289d1461c239cc716a13621ce51b419230cc11522bc39c3688731c14a2e46d3943c8cd1840ed2e49b1a21ca39c6691e1c2394668d7224568350af16a2e4558690cf384668b23a8598729ae19a768cb0b538c708658df19a5c8588cd0ba6e83c8a7176274e90e91ca384668e32ac7d0e31ca0fa394619be0c337c384e523c324e90a533c364508c90cf3a45c9da3346522c1d2658bd1ce0593941f4618a51c208c4898216e3b46899a3c839c5d8fa4386990a0bb1a23c82e96626c810b30f230c468bb12219a4582f4792243a4768fa214650890b11122c8718ed1aa15a5987197e136118fa1c63b46f8cd17e328598c70e927c4e8b11da344471a423c518ab0739765386197e3b42bc618ab38c1da5d9a61c618e768e526c598d11c439c2ccbd0e91862386783b1da708508e732c3945b8cb26c3141c4cf1da718728cd1a6478d11d497))
(k 8 14 0x1c23b45789317a12a12a508af17a0ec2cc8b17e428df1ba33c7686792628451055204710bd1d61ca3ac850c939c698da15a2e40ecaf13e1a63946c8eb254668749021865b8618a31a6768d21a6144cd1a636c6f9361ce4c8d107d0eb27c369ae1a6348618e7324394758cd0cd22c5a8d12cc1ce22c6d0f219a4987d2fc344348c11662ac3a48115a768ba19e35c2ace917e18228c479ce1567686c8ed04e1b4619d6182374758ab2cc2c4748b33443b47390235461))))))))))))
(br 35
(br 69
(br 118
(k 9 20 0xbe2e4328698e91ce30c750d113e4c85888724c1ae4c8b11ec294c330c831663a8e31922c436c748ad1ba4c8598c92ac2649f0b114a1043887d24c1d46a85f09a1323290e0de38c810528ca1641b24c88219c0d45f06e9262a8f60d82544c956344568dd0508f60d8668af14a498c30e12dc0cb2846509514a374374608ca2c850922082428628a12041862f8f20c32ac6b8c2378334851963649f0b5196364578ea1084388107b1540f62a8ea10a38824c551ba3046f0991b418e308608821c4408d618610a1f42d4751043245a8851542046d19c2045887b0e218231c610da1283a8c9156264628a716215a408398f61962b4931643045588f03230c5c8c70bf1266e8408da12630c3a86090e598698bb19a528ca12e1d43545c90e0c2204a50d710e598c10871423d89a198428428ce1822cc3044d0a10de528c20b9184790598c23a830c50887134710c90be30c6582f95e2d43c8dd154204388d11860f22a8611b42cc6e87b0a51ba2a831c671b41545f0c41bc558c90f61624989f0e3126254a50b51ba30c738ea13e2fc6d879204590fc02520435c7905f084488ca0ca1bc738a11921424286196219a488dd184122718c316634c648b91620f25483c9421be334610d31262cc810f4152264211721320c8718b11e40d41d9022682ccd518632c1e4df0d71c25b83b9321a2748ad0c45706f0e32e46e8950519865588716e10a2847b0cb16e3046c8e31942ac508dd0f62e4718ae1721bc4a86f95621c254c31ba5f86e8a11b25886585d9827382a4c31b22cc588e3354568a20f616e30c650c71a64e8648e715e2443e8c32ac2dcdd0991062a4438c93041945f8cd15e39c5696617e13e4387b0ee2b4588cd25c5d)
(br 114
(k 9 21 0x15a4c86a912374658891c6384511a2022144b90891ba354439622a8468890fa134328518a2508648b9196196718a32041943a81491a1f432c990e720432c6d942224a90254c917e30c550c735c21c6192e19230cb50a919238c7d1ce19225c5f972388548a11121c232c688dd2642b4b507318e7485e8ad17e5c88217e2b46e8208fa174d90990e21c23249515a0be144324a516631c6b0618a22f4890db16e2ac8104a8ad1442ac411a20e85b8e915a37cb90e91523443a4b90d9224d50d50e931c6b8db0d532c5594219215a548d921c250658db1562dc6b8bf28c6c83d88111e3545c8891c61965286c8ab2cc1bc0d8be1aa374658c9144370c917e1d257864956204568d731c850ab0ca578ad17e23c378dd2141ac3785d2ec1ec528dd15c2bc658d717e30c374bb17c638528c5324558e11ba35c8506f0ca1ec1d0d114a324a10c90be2946e97215e35c648c717a2fc6b08114a3746190e2ec5505e9962dc5683583a166374870870be6a86a85f192294b91cc2ec658bf0c730c7082fca306f32c3e992142384d71ba288d916a24850850972384738558e707e21cc91ae0b92dc749ba16e468508509562642dc951121126b8de2b41ae248890cb0521f8378821924388117c3545b97e30c6d0b90c335c4185c9421ae30cab093192738bf08f11a2b46e8528891aa2cc6e8ab37c5f8bb15430c598e91aa162718c90b715a5c95e308cd)
(k 9 19 0x1ae6c8bb16e0ad1ba1ec331122e45b8ab304688bf1b613e3746d8d115a698cd384314591862e46d996172268cd1c23546882245d9920fa688d52bc1145d87f1a23b82943e99235c568699ba2e4668d5284102698508813241ccab10628c344991861123c8308c51861fc449725e82f84f8f61566e8b31720de204d5364df0df14e24c294658b91ba24c2e46189f08917237922358608539be3c8628b915632c6e976182648378538c93444484f8f617a498388e1314a315a1a637cb109f12635c5a86b9562b4628c31ba5f8528c71ae374569b67186a8ad0dc688b310e6c8550f217a10e6e8d515a28c528da1aa294568dd2441bc3649f17a2b46e90a1b22b4af0ad25c1f45985f1121ec36cd50a738c438a50ad25c6e96a15a548378af17a374529760a71ae5e8a515a04d35c718db2d424cc709f31435c599ba608378568a527cd319a7482dc2ace90cb1fc408c315a638790c90ba17c4f8bd15a6985d8b31c634c9d0c91a23846b8db11e32c618568bd34c6a94615a548528b51762b46a95e1d215e3a46b9060af3a4548e608732c358e91aa498528bd38c2a4638bb30c2f449992608598c31c234c749be334e7)))
(br 105
(br 73
(k 7 17 0x718d539c528d516a57836caf0fc6286f0b51ce3145299e1ce21433cb50e92946293e0d51346785a9c65f8738e929c6a8d72bc3a47587e3141d46f0811aa6786a8952fc15e2d4e723c2d0e719e19e304e916236c7199a0f227c438cd17e36c6b9ba14a284448350f61d24c88511e19a51862996768ad0ed18e244668c11aa374688bb1d65e8e5)
(br 53
(k 8 15 0x16e2cc9505b92a578ad0892a4254548510f22044194e5e97a428ed0b12cc638768c71ec3a4688ee0ca354950cd16231c810af224a304498636c3d86d9ce16236c448a71bc2bc772641a2538e70f61dc2f4688e70ee578739660be2f46a8e71c63446194633c910cd15e2245b8678c129c1be538ed2c42247394a2a42bc9521c33c2bc529ba2540a4e718a1be6d8314a31825c85f8cd162748ad26c15e6d82c45299e198578cb17a2b45c8cf1d2344570850b92f4568f615a2e4658af10a344b70cb1be374678af21c97)
(br 68
(k 6 15 0x35c850e323c3146d0be6c8d50d21dc4286393e378748c11b2768768a533c6f8768df14a5084f8871b635cdd0d114a1a25a8e11723746c95e2b411e7683d8910f26f8bb1b63742b4e11365e8e5)
(br 58
(k 8 15 0x950ee2e499142294588c716e19616e5e92e0df19a658e729c56823cdb2bc730768d521c32c30ca71b633c670991cc2c46596e10e5784c8951dc5b0950b515a2e4bd13e29418e349da15a3744f877264718e11ec1d23746899a17a2142bc9516430c5b92e12a1c6528e61963a4a115a1d2344718c51622b4a70c31d23745693212a344748ad186609060cd1da438668ed1be2b45f0688db23c6f8ad1cc20caf0ad1b65a86d8ed1822b4dd2cc27c6e8ad0ad39c25ce90e933c33c748dd2843641bc811ba33c5697219a314678e71722846e90e1be3a46689515a33c7b0a912a3743749f30c9b)
(k 9 17 0x26c418f21ec248348791b21c61a47b1060f225ced0950d5194b306c1723c8ee36c748ad26c388d108330c19c3c97618e354a30870c727c5b0db19e2b4b30d11c6399620e221c4287b1220e21943686709115627c528be1362446f0cb21c253142c4374d90ab1ba4f8b318e344254db1da3942c4528a915a1062c428942164cf06d19e7184b8419c61bc38c7b12226c438cd3142f06d13219420c6785b0ca17c5d03b44a8ad27c5287e3c83c85f14433c558e61521e44c8ad0eb1824a8738d12446f0ab12a3a42cce715a4083786d07917c3985b0bf1948729c1e41b65190e0ec0be33c4b8e31e421c6d26c11e4d8ce1da38c678549763b84783c86d21c3886c86a8a533c728bd204204528b918621c719322d81425b8d21ca244a51020cf384728c521c7307392a16a678c70a117233c708d517e5e8d10992ec2f4678bb36c2fce30e91da26c7198a3947b134066368710db1e42142b46f0650e21a48f04921c37c5e88f19e35c568f20a50bd3147915a1a4970eb0ad3849128c25cbb07106f23c3b87690e5581b4870a71322947910228c1e49f09f0cd214324708b121c21c991dc5b0990de0ee4889710e1b242874874962364568c51ca3693606894e428588db26c264558ee1223c82f49125c3747485c8e92446d8e52041b46b85092236c648e521c568e61ce2f45684784a08536c4d0e33145083b09b1dc26cc7166142264d91ec57)))))
(br 113
(k 9 18 0x6c8638eb1be3643307596e37cbf15a16e31c5f8710bb1ec2dc4f9be264568d60bf3645e8e118a192314688e131c2fc6b9be2eca305f8df3647596217e192638d712e2ec399b64e8379c22e43a8d62d425c8306e8cb1ac32c6f8664886c8659d62d46b8e72c43846586f17216e6b8dd0d25d8ad06e8d73647599213a354768dd15a6d839c6298e2f44b8b53a42442d4569d61966f8468690e66c97e33835c5c8d117a2b4eb06b1462b46a8e917e4882f4a31963a45698e1d23545196a0b517a518ad17e16e30c4f96217a6b8e937c2f442976364af0ad0b718a2cc5f8cb15a6c8568e916e30c9107596e4b86b8a51ce274568ed28c384648ed1ba548658dd17a2b4688d92bc5a9d626c618551063b43a8810b73743747719617e538619ae294df0c51861c44c8a31d232c768dd2ec790cf0d110633c6b0e71865d84b8c31926d86d8cf1ce1b65a8c52fc568528c51ce1a2314678db1865a8648831362b4371be14e1d4628c31b4768678c525c2f4469763c85388d0b515e31c5392625c529d26081a42d0af11a2fc6f8ad1ba5986d83d94a30c09c99192638478890e232c5f8c91ba2dc30c4d9261d626cb90c91f4bd0491d22842e4c50c51c46e86f89a3b8598ab16e3144c8a71861966f9520f636c6e8538dd0f6508ab06e1461ec850dd0f62ac512040f61fc3984e8731bc5103707f1e4558ca0a2186268d610225c608eb19c31c37c6e8c51d45d8399622245506b0eb24c2fc7f0ce112418c2228758ab09911e2246f0b712e2fce90b516e2fc6b8eb14a3d8538ab1366e8c31b4e5)
(br 111
(k 9 19 0x284b11ec6d8ab0b11b236cc30559b23ac61906418d11c236c30c509b21c220c9b164364890d918636c1ba6c9362ec990c5102354618cf1ae374a90758d2344658e10ab26429c508ab15a254d918639831cbb15a1da3549f19a5c8658b70bb15229ca132432c6c8e709930c388ad0c32e444966338758618b91d63247b0d936c6584f8cb1861b230c7b0cb34429ceb20c32c6186587b3646d8e6538c51da2c46d8731021d62846d91e13e2c47b1122942f4cf28c18a2b4d90ee36c33ccb1ba0ea7396618a1b439cb314a22432ceb0cb33c619363c85c8a91923445581d8b13642ace105b8e6364648509466d83a8a10ab17ccb0d11962e4548d71923646d8dd0c93ac6b0d11721621d4730a3324284738a73641b25e9561ce6d8f61b232c758528ea4185b8770b2204384cf0d91624a8508cb2a42dcdb0a331c9b0d90ea2dc1ec2c86b172738d72cc9d0c916630cd50b23b46884a8d52c433c6f077374164a70e12f473059186324558891362cc550dd17a2c4538b614e2c4768bd0ed1c23545e8b12741b64d8591da2f4538b11cca30588d22cc6d8589860e64c8c90c9224b506493a2943445e99e192758b9186172598dd1e45d8d92bc36c6586d8b10b73846894620c36c519122cc3745e97230c33c3d8a71ba30c1ec65942648658db0a32e432cb30b114e648c31e40ea7386494214e65952728e9)
(br 114
(br 89
(k 7 14 0x9919a748749821823a45696a1c4136308cf1b63247f0309362c4648eb0dd1ce4c91a1462b46595217e194428ad3b419a308c115a2e4548b12dc39c528c90461ce6e8648dd1ce3ac850c91d6748668c91ce3d9a20c116e168678bf3a433c7b1da14a638ad30c344588b71822b4e101d09a11a2bce91b60e92bc890cb156328579ba1d23645496e39ca7)
(k 9 20 0xe106b36c3046a9763ac214368eb1822ec4b9560679362ac6b8b71963ac332a42ec890db0c126c5d8cb2643446586082d99610e3582618a284ab0c11aa182558cb0cc759921c226c558891522c439cb919234432c688893043845c8c908d3044c8348c1172688891ba5d8eb20c3842e4bf15e31c678b705f972558579920ea1924e8ed18e1424c8c532c2e44483f8de10e2dca918a384db1d619629c5b8eb344730bb2843c8ad32c33c609321ce5486a9622246e8b90639822a4448bb0d52e4ab0cb19a648eb0b10e21aa4d8890b1136468659521ae32c4d8c2196539b6192374758e706f32c6b8a70492bcd124c26c538890b731c2487b17a0c22245389b0e717a638db30429c7115a1b6314cb30c18a344638af1961922e4bd17c1da2741b4c717c589321962ac6d95218e2c439ca718a0db14e428af1ce708638d51f4274448db18e4c8254c91d66886388908d314c312433c6a8b11b61722c4990b119239cd10b10de4d8a90b11ce36c6394e5083845f8d52e47585c9a2172508b10db2a4b728c074344649621623243c8bb14a1285f89a12e1a2538c31d42f4538af1d630c890cf132344758bb1dc2145e8cb3141c45f8eb17230c5d8538c3324c73a41b64288f1961ce3d8508b720c498c11862a410e658b719e2fc6184d8870f633c26ccb1863684495624c5481146488f1ce548ce16e39c6d8cb214370930d526c618ab1ba1062accf0e115639c7b1fc2842144486e0d1274478be124a30b71820c22543d8608ca1045f1aa374448738b91863a86b8a72845b0950fa19c2b4468a20c90c4288271523283a8d20cf17a5b88a1562246a85598233c4d0ab15a2646d1ccd9))
(br 96
(k 9 21 0x3d89b0d630c748b30c51da4182cc6e8db13e3085e8db18a3546e8aa498164830d21b65c8890cb2cc9d02f87b16e15630c6c8ea6b8dd16633c6d84f9da1e86e3ac5489108319626c558539d62e4364c90ed2cc1d4e9186368708e91ae2a85f8dd1b61c24d8ab126172758659060be648658d91aa384769664e85389319226c7486d89f30c3ac768db2cccd16c4a9d636c628bf1aa374708d906e18a73829c373b41da314cb0628db3ac930492f4550ed1863a4678678a73245685997e15a6b87089b1862fc5992a368768db1ce1ce5b8cf0bd35c39cbf0cb3249d0d114e2cc5f8748e7364678c51da36cb51cc13e1b63b4ab1c229c3b4b30b330c7517e33c6b8324a71b635c5f8738d517e35cd10db1966785389331424c7493e196598921061962ac731921b6618344569961342d8692cc748be3f8678dd1b63446a8cb0689967685e8ab1863a4599c24b83a4610931d635c6a9661d24485e8ee19a3a47392a17a24c9f0bd1aa35c739a209f3846484d9d2678328bd1ba264749b6106194598dd1d2244539da364af032c6d87a0de2f4e11da4e8dd19a0dc578678cb1ae13e2f4e11a2354768dd25c27c5e89b1d210635ce70c93b46e8c31b43a414e7497a35c628db1ce12e768dd1e414a748e70be36c3a8529da3747f2ec39c374768e71ac39c9f1ae16a35c7384698a748ad0c91c21ae7497e36cc7)
(br 60
(k 8 20 0x76996172324b70cb20c569d61cc32c598b918a2fc5e8758c51da5b87b13216e3145e8a71ce748ad3641d6658659660eb32c930d130c29c599d23b45e8cf1ae39c468e118a30c5b0dd1c23b4678bf1ce3f9b21d23b4738dd19e399220618bd3742b4cb192758d705b8ad3acdb1a23b4970c51863247482dc469d66b8679a213e7385b8d718a6d8e11da518738759b63846e87599235ca9046856936324658c30c93445b9d61663445e9c23b46c95e18639c3646e99635c32ccf1b65a8748ed0ed1d2528578cb17e2dc2890215a6788f0e10cf196748c31b66e87683a89b3a4618749264b85b8c319e2c46b8db1ec1c26c8c314e2c45e8539a216e6d84d8c3314768613ac0c2748c30eb374678d71b65999a1ae146708db1ce0be2845a8d132c768d90e11922f4688ed2dc3ac679d2374bb)
(br 51
(k 9 20 0xdb1ae3246e8bf07d3b47382e4558be1d4e10e930c2dc7385c9ae29c5f86e99613e6784c8e91922e4970ed1a2618324e90813b4b30599d23b470876986344679221b614a658cf0cf12e324688a52dc33cbf0ed29c344c30b72cc733341da2fc558cb13630c324e13646d8e90d93746b8e72a41ba6c835c3a9b2708e72741361b6398e91c22c43a4cb1a2076618769666689d0b62446c95e19a32c558c912630c598db0e65a8748e71da374bb2fc618b714a2b45c8c51922f43a4628c31aa668cb0d933c11a749ae19a35c5f9da1ae688314e936c344649ba0691cc2045b9d21523a4830cd24c3a45498616e649ce384c70d10930fe2c424cc51a4418314d116236c769860c33144f8508fe3b4284b1164354748b722416a2dc628c31a2668af0cb1a22e8ed2cc3b46d97208124c598658d21645c85c9d2638638c51263b4c90628d22f46885b91216e5986486924c1ba5b8b217a33c769724e86483e9961c4478589aa3a40c9760a10fa1741cc810a213e3488906429c2284991e39c6890a1422dcbb05f1c21145c8691a21f49d364eb)
(k 8 20 0x6781a45b1c2768db1ae374739b26586b11e2cc558710f60ed364648dd2dc2ccd50738ed2dc6a864996498ad0d715a32c768a720ceb04d9d635c678568cb2ac5386596615a5f8758ed1625b8e60b73b46d8d51ce518970cb0cb1ae7387586f132678d11b63846e8ed2ec3b42e4d10cb3746b8d50dd36c648e131c9d19a0e90b132c2e4db09517a344c30e71c232c33ce91cc36c688e11963587084f9d24d8768c31b62c45c8dd24c3a4769666681da598a5162354cd0c25189d1220588cf1122d86490a7486792236c688dd0cb186344ed0e915a738768d519a14e748669ce518e131c061324568dd1aa2f49b0b91d23243248d1f420c2fc6a8a50fa5188f15a688678c70c25b832cb11a2538588a515a6185e8cf384769d61963a46a8ed1ba1aa2dc4c93a094428648e916612e478990b733c6a8dd17266976364af)))))))))
(br 43
(br 81
(br 117
(k 7 19 0x691ce1e8bf15607a2ac5f8920b21c46f0b918a35c650b11c2468d90588de264708c314e4886e8e718a35c4689513e3097a5e95e27c5b8bf19e35c3148d06f17e2f4951ce0da2344a8b937c2bc5f8cf1c2528d50d10ab3145c8c316e354738a517e428f203d09239c29c8d0992f45286c92a578df12e1b42e42e4a51a23146a84c8d12f47907c124428dd1aa0925e8628751e4529a62d4668ad)
(k 9 22 0x7f35c6a8dd16e2fce106893a35c618bf19e748e30c31ae354658db0dd38c35c6a9c2458550f20cf3a4718bf1aa35c2a8792a4578b51ce0b114a324688529721864a8738c92f43243798a458ad0c51ae39c5e8dd08b1721ec30881324748db0c92c4708d12742cc5a8e11b6192628e31d210e688628d12e4314649621721d22f9863c86f17a36c568dd13e3a45506f2c40cc5b8a11cc2d8378ab12a2e4708e711a294164bd15a3c8558691722b4468bf1ce2943d1b20e31645889f1ae3a46d96a578d537c274bb09d1ae3446c8d51ba1722f43481f12e2fc459be38c2844e8d115a2a4e704e8c53a46e83449d39c6c95e384c707390a10a4d87913a2a42f4708cb1920a50a2428790e25f9862dc30c214e1037152172619362dc1b0b918a224408a10e21fc468629362a45b85212e3846b8a51ba18631cb90b30ee7393213a0f2214468ad12426c710971ba2f43749d15a214390af1940b24e8310921d4384850d41361c8c31b436c7189919232c2e4c50ee132588aa14238c658bf15a23c511bc38c5e8c91522244c8708af14a2c8b90618c916c558bf0a12e46506506a378509ba3a4354648dd2c4df0588c91422a8330e3192168d70c9384204708a12e4144468c929423c718d72ac8b0c31920c33846a8de11a274479ce19630ca503588f21459972689ca05a9d239c688e10e136c7195e0c42a99a162126528a11320f62e8690749021a4478ea0d7166388770de142478750cd1be27c748e520439c498f62a8334e90d718a374df1ca4484f8e11ce36c64838c753347483a4890ea178e51ae2d84f87518a2d46a87397a394790b50e733c6389f0d537c37cbd1ca3348b0df1ce374728d509f29423c5e8e51d49706e8af38c33c579ce2fc25c2f0c527c33c579d219a648e517a42830cdd1ae3145e8af19e16217a628dd37c6a9222b4d3))
(br 105
(br 86
(k 0 0 0x0)
(br 77
(k 6 13 0x1123142c9922c466972152314930e32843347285d2accb0e21ec27c4383e99235c5d8cd30436c588cf10e2fc728bb35417e2f4670ba27c728cd13232c850850b13546b85796a39416c3698a39ce9)
(br 73
(k 7 17 0x14e2fc508711c631438c590550dd37c6386e8768d51b46f8e6152668ee0851ae2949f23c334588850cd3b46a86d8d72f4628120e227c6b835c910e2204770ed14e162398fa051072134731ac3283e1ba1b4314ed0d1214668d509f294310628e636c6686a0d61a22dc6694e1f438c7694219a4796a1be3345b8b11b62646091217e38c3746f0bb23c578cd2e427c1dc3e99a1ba438e90cd1ac2e46289935c2c83297e658e5)
(k 9 19 0x13215e4b83a8729120ca23c3886a8ea1aa37c4c8f2198488ee5986a90e0f221c23c438991025d99630c19a4487d1321421a2538891ae438388de718bb09a0ec668679da35c6c8891ca47826837876112538710a11121c48f27c2d42e48110a2244c8548bb16a2e44789921c23caf0891a22144c94e162384608812847716c16e32c9f0a70528f22cc728d71624f91215e1be3a49f2442bc2bca10b32443b46593e182354a721c0e24f8b314e14e6786a8bf1a25c8e50871ca3a48925c3646d8409221d429c5299227c224d70ed14e38ccd0509da3446d8cf1b2438e523c6304494a16e5485e8cb14a2d45d8448a510a5785492247830c4491e21c9902f92211e3a8658f21f421c478d12143ac7394a1864c94e1be1127682e9ba354708bd1ce14a2c45c99e3447292e358448b110231421c668c91ca5286e8b91861ba5988726431c5f8688ed19a538bd0772dc729421823547486a90e2dc910a10ea1e41e4770711d24887d07196e428709324f83a86094a3845c8509ba3545883587d0b25e8c51a21b62c474912394971cc152438bb0bb16e2d48f0b71c238ca11660a13a46f88511e5787185b8e31425f8389da0af36c8f0b914a1c2344af1ac970bb1ae2fc728409d24c8f60a714a3c87b0b30be438770971f45084383e9222843893e13e37c1e4ed1d24c85e8c909f38c768cb21437c5b8870ed17432cd70d73a46d8e52240cc4f85a9761be2d4738db1e46b86d99a3948f2ac1b25b8709d232c156748559aa2f8708e31ae1b6738e523c2c45586293e37839c728db2dcbd0d71b638c729ba1ca1ca6a8589d221ccf0628a13a4ed0b10e72446a84898a29432c7d1ca0ca39c528c51aa3c9be3348b))))
(br 117
(k 9 21 0xf62ec5f8be2144789905f1926f8438d717e0cc679d21862e45d8ea17e1726b86c9b61925d8951d25b93a2b46584a84c89f3642ec770bd14a2eca70d923c2b4ab06b2142ec9308f13e16e5585b8cb1ae3b86b9265482b45c96e4885b8d7186384678c51a21c42dcd50b71a27489915a4e85b85b9aa39c568bd17e33c7b0ab12a29c5b8b115a294cd0e719624c598529c62dcdf0a71da38c688c519e36c32cbb0e717a5983198616e2b4ab0bd1ce3d8628ed17a27c9325c790748cd1c65e86784d9d219a5f8c90ed1925b8b90b738c27c718ed30c850fe2c4a715a26c478c50b52cc6b8b90cd15a448ed13a1fc930c316633c5b9ce0890d25a8b313e26c224768b325c26c7f32c0791ac3e8711144486909b11e2244689516410a5b8cb0d432c5b89a11a11a588b90fa2944c87214a24c4489f1320c83d8ab12a074198558ea4e9b20f227c708cf07a274498e70790fa659760ab1962f4750c917e7185696e638ce08d172324cb0658ea3388515624c3887b08d1c2364528dd12a5b83246d91a1f42649514a314264bd05f0b92dc9d37c364648bd09b18629c3e8922dce915a5780e2438d127c39cc90d116627cbf08913e6d8ad0cf16636cd70d51521b64485f93217e7185b99217a5992a1961b41ecaf0ca15e27c590b31565e85f94e37c7907919230c7199a14e26c4084696635c648bf3a4c1)
(br 111
(br 34
(k 6 12 0x5d96e498bb324688589b20b92dcab1b61861125883b9722ec3146e8b93246d91632c1cc25cc31b6154144ab0d90f24999a0b11ba458d713e2b45f8db2cc2442e4489621866b8488b92fc2e4bb15a718e9)
(br 38
(k 8 17 0x791722ec668c91c60f638c6587087b2cc2248f1646b81095224c55887174274c90a11a23648d0e1166324790d11c22ec990ad204a70598cf29c2ec6887a1021d82e172324348891320e62c84491614e5482b4a71b61ca3d8f216832c718c918624c7909d1ca3986599a25c39c708cd22c2aca92f42ec668bf1ae2b46484c8ed17e38c5984a88932c6716a17230c6b93a6386d8c31b21a45f8c90ad1922fcb905b156224d70891663246c89d0da7083399a0d730c728c91b6384658f219a548ca0f630c284bb0a111a39c668e122c30c658e616e12e618b538c0e67388d17e599621b61dc538d70b922c5f8679c2324498499c60932fc5a8cf1b635cb30db1923b46b8bf30c91)
(br 31
(k 9 19 0x508bb07d204558cb0b314a1423d8469622f4610810c22fc618a50d23683b8c23287d142264274910488ca4484e8da0e62cc749021c232c6d8e91e413a588dd17a30c748d20ee1ac5f8a705f2cc710a41e44e84e9ae2b41164687915e274690911d22ec224671b42443c8598c22ec578ca1680e85285a2341a4891020e20b4790ad13a234610dd0bb1223745f14230c6d02d0be224348910c92745786590e328620d11ec3f8cb07f0891ec658c627c0f24f8d60c64b8528bf16e2f49309d11a13e3e9162c83243593a2d432c7492a2b40c42fc2446b19c578ca0f6244748b12341ac3b4a117e3686b86b87632c598e909f18e3a4488d62fc7d1442ac1b65289522c5f8a7093196324618359165e814a539162ccb70cb35c1f4d102c85e29c5f85c8c310e1f46b112194598ce18a3a46e8b10ca364af0f41d2344771722cc568a70a72844a8288538c21924886a8f23e8498b919230c748b30772243b0890c2132498791d22445d8b319430c748ab1762cc7106317630c3c8890cd2e42e4b317c55)
(br 29
(k 8 15 0x2ac6586c8589965c8289162ec36c4b88b08b32c5d9921764c85d8c92a41b2558bb0f21b63645d8489c22f8cb0890f2668c61322845e8cf09117e5584c88b35c0f41e4651fce3204e33442fc690d12243145e92232c334558d11b2294a10ad264334a90a92ec1122b48b16e334c90a136c9309910e1ec2547909f1b635ca10610f22f48f04a8de2f46e8e21ce3e835c768f621c2bc658a117a458ca6181e46b0911b26b8459761522e4e50e12fc568489b6598e9)
(k 9 18 0x6a88917636c22c3d8bb18e244b90e72cc36c354e324c2445c9860c2172458c30bd2445d99219238c588b30648f60c6668b31843f8d90af16c344708c91625d8738b914a3346b8e52a41b2598c308b38c4992217e394668d718e2b44f8e61ba0d4328e905f0ca3344f8e92e40d4bf0651ba3a45888f2cc3a4438cd2841543684e9421264685c86a172244651ac568588a91323a49508f07f2342344e8d11e43685f8a51cc24c7b16415a3c89f1ae2c44a8e919a448622881a22c4731962ac318468f61ac791667398650877112264284b91d238c648d70d11ba354668c524c38c588e91865e84b89f14a658b322c14224c5e8d50bf38c2f4a716432c21c931941cc6d8e91261ec890630db24c8f0648aa334618a90f20f2204731ac156508cb1d23e8b319c22c7487b0c32c4558a107932c324db0a73446c95e1e8718c31961ce5984795617a488488e71ec2243888f0b2498498b30b11da488d603296e488b61562dc21c3e84a164288a519a6c85f8dd1ce2e4618a51ae548244bd07b3647083d94224c2fc618b31422dcdb16202f24c6c9a20e624ccb0cb1c22446b85996a33c5c8d63c87387b0661ce5b86915618e508598e12f42849327410e6585f97a17e1f4930930fe2ace709f10e24c478b605896e2fc558a1274658e672819e358328f632c6184f9262ac7912e16caf08f1261021ce3e8ce1ce3d82547b1020a24784687d102728b621c284658651ce3f84688f0f62043749310e308af2ec37)))))
(br 114
(br 36
(k 8 14 0x36c73156156658b70b71566183996615636c618fa344618991cc708b331c31c438b31ac142608c71321662fce911e2dc7b0559ae2d430cbf0cb1623047199a18e5c9260a10663f83f9562341c4598b71323983989d1bc5a93613e23c2947b0e121c2144d08d1c23b83b93610e658618bf172499761321ec478b715a3a42b45b8c215a32c851b25785a8718c92ac6e8398d11bc192558a10bb11e378dd15432c6a94a1921aa508b51ba5c86a8b73848b)
(br 38
(k 7 14 0x39c648d73443243707d234364719360cb1f44d8e7079334b70658bd1f44d9521ae36c5b8b3176708732845886315224c2a4b30d71c22bc59912324354b93b43246c8e331426c428708bf2dc25ccb30c38c27ca10e22cc2cc590c624c6186c9121365c84a89f1263c96a08125c688d70ca15a5c8449c2334204549ce1662e4448d72ac1963f91a0a93545687b2848b)
(br 27
(k 9 21 0xfa2ac618a50b12fc09b3a4710a519a2fc3c982164588ba0b916c4d8631262fc1c22f8bf1565981f4668b91943c8c314a0f25f84d873126508b20ca1e41e45a89d1622545496e172324618cb21456852893136608ba1083888915a13624c8d0dd0f63046a8fa18e2c46a92a0d91bc4a8cd15a1663e84d91a0fa5e8d10bd274590cd1c22e4528ab1d42bc6c8cb0a92f44c865912274650cb13616c2dce119215e5c84d8b733432cab0d92fc5d0a40de30c32cab15a0e6608b203d8be2e8591e438c598c31721523c8991942cc5f89b0a10fa1d834455876478548b9142264558ca2b41ec3f8d715a2f8c20bf1726a8d715a1c6324c11c42d0db18632c4c8e31924789f1362cc738cb1561b630c6b8c91662ac932a42dc568cb1c62ccaf0da1c6224598b92d42d8548890a10a4669160890a11962c42922cc7176192264324cd0e22ec264b50e3284408658dd224c10ab0cb23c4389f0bd1d22fc5892612621c4789f2147915417630ced0bd11e718619ae11e1763246c9162f8478718ed1ec5d89308c304458ab17624c748760a10ec1785f11e194cb0749722ac738a52cc1fc304b30c324c4797e2883585285e15e648ab0af3846a86a86f0e92345285093a4d84987f1362741acb72fc136608ad35c176384a10d515a4585b8d136422cbd17c2ac1ac328891bc5f8cd32c2fc6c8710d93a4608bd196598720ca1821482886130c2fce30a913a254c902889b2dcb90610a5144991620db17e7194209b0e63f87392623c2ac3f91612622c478de2c8588e31aa3245c8a91323882accb15a0ea35cc122423c4f8cf0ba2f45f85f8e71c4289b21722a4214e320435)
(br 31
(k 8 16 0xbe2bc438148fa10e1f41d07d0841e42d90a1942104a15e5885f88b2f41f42f88704a638c20b1094094438ca0442945f82a074108e210e1f414a128c7184618731b4374618bf07d39c25c5799a17e354598992e41ec458be03a528b20e91622b4328f21a22e49902d95e21c25c7d0bd1cc710250cb1cc748e32040a4588c20b61ac2e4931162ac8908b03a24c591742942fcdd0bb16e7085f9ae10a618cd0c70e65c8af0ed0ad384628a90e92d4870c425c25cc31ae2ac17ce10c33342043f88b0da1cc429720e31846895e1da35c2d8618ed334558e121c2742c8dd294284558cb0711cc708d1073364548398f23e87205b2c41cc6d19a0771f4459d22d424c6d88b16a6e8bb09918622c548bb214334324b91ce3843844c87d16c5f8ab31c55)
(br 29
(k 8 16 0x1d26182d9a218e344c10d12ec1e4d90cd0de3f8344bb06f0fe2d85289314231cc10cb3647d0c31821f46c93619a1e43e8551865485087d0de162204bb1b25b832cc3136344c507904492e2d86d0fe186428d93841c43e82cc511d4128284710ea204350c90f23284b8da0f2364548ba768354d916630c5c8890f2136658378b93a413e4b9825a86082d9b217630c79065986448618631365c8a907b3242e43f87b1562fc4f9c607923c468ab0c126c4f96615a3342ac6b8bd1ce4d85508f15a578c30a11723247d24c61068966204508b11c2152618568d52e4334559d2176718659923648b)
(k 9 19 0xa10a11cc31c4498218e1cc8117605e8b625c42932204588620fa30c4c8b5176388678bd15a2cc558bf07b17a5a83d8633345d8c21422aca90d51da35c5686c9ba324679422ec598c30d92d46487929433cc9136374a50d7194194550f21d25a86614a0b45a8c30a51122b4b916c1cc2749b0a12e43445c8bb2bc33cc30791762b4389ae378578578e610e2cc6d8e31a25a8578b32e46e85e85f30c196748c31664d8688af294970368790d5196308ee16e1bc5915a0ed26c618af0d535c6506f1da4495616e30c2dca90e3186628d11da668508850be1ec3b88913217a608d515e2b4e10e90ab1367686c9c21163845d8be1361e4e307b1d22b47707b15a6b8364611a21c4569661362bc648ab0bb1bc669963e84d8599da30435c8d0c119654832c7d2dc628c309b1662ece12fc390b30af12e21c6b1762ac16c6c8628d91ae384648e62ec11e2d9c60b2598ab0d42ac1f4e30b730c478e91663d8478d70d717e508e324c32c2f81a96623c8b0730b915e21c8f1c63b405a4787d1da294439661966b8618e11da23cbf0b918e18e2e4648aa21c324e914a3746b0708d11cc23ccb1762145f0cc2ec5483e8b60b61545486d1ac2bc658a11b24585e15616c7184782f8e6658bb0e117e23c768e31ec3741a83c87b17c448950ca59839c5c8e315e5a8a916e172768c31ac2e46b8ed0c32fc930c451))))))
(br 108
(k 8 16 0x618bb0f613e6a9c22fc5b82cc6a93e7485a9c611e14a5d8933b41727485999613e24cd50e30be2243b8bf0fa2ccb71cc1c65b85886532c24c6d8bf1762cc5e9aa166748718e11ec7f0e91ba2e4374669da1362cc690dd2945f82cce92ac26c6b9c60bd2cc508ab13629c4c9c2338748dd08d35c6d8d519e1aa718648b91ba768768d717a354e119a458b93a4508a7156354648bf19e11633c599da36c618dd1c24e832c4685593e33c254e10945f8558bf14a398384649da33c6b8dd0c3166748bf1b40a53b46b8469c22fc6d2ec35c768e90ab17e1da5287a0f835ce90b33b433ce117e4e836ca51c21f4b509117e3845598e608e7)
(br 102
(k 8 17 0x3b46d8649ce38412a23cb730c568cb08917a32c2acc519e12a5d9d238caf1221a21a4b71aa32c2c8e61da5c8398db13e344c30448e6196498ab08f196618739723086d8649c230c910ab1360bf1ac733a4718ce0c3162384318d11962245c8931d238c6715e188a90ad09314a658d519e13e33c3a88918a748689ae1aa3a4688e13b43842247096e1aa384c30e12ac499b638c790ed0ed1c23c87098611e348709121ce648930cf3a4384768930ed324314738953a4af1761c236c384c31961da3a4a90ed3243a4619121d24992e38cc1)
(k 9 19 0x738489c61666486499e2e46e8db2dc3889905f90a10a5784a8c31321f4769620c32545f87139c39c6b94207139cc50ab17e39c6b95215e2c4738db03e0c414e718d71da1f48b2d4e915a0b51ae374739162a426c6b8dd17233838c5a8b622caf32c3b4588284671161426185093a749aa384c70dd1c63b4738d70db1ba1864f88713635c568bf0e3324610e71d22cc718c313e33c910598ea3a430cdb0e91666b8ad1921da3847493e18a2cc768db2447f0e90e31ba35c6d8cf2443b4748fa0d22446f0ed2943b4ab0cb3842d4748c3152156489ce458c31b63a49b0f62ac910db2cc4984a1ce35c748e31b60985a8489c61ba7686f15639c7091615a36c6b8c21ae3a43b47493e2b44a84a9b63245f86d8d72447f0ad1922fc6d8d712a1b82b44a8db17e718718b53b42d46b87f3a44905f9c635c30ce10e139c748b6578628b32fc718cf244196738b219e4383748b1662744499219e3b4708768af324790ea2b439c628c91aa3447092a186384d704e9ce3746b8cf17e3b4629d217e2bc314e90a53b4db0d718a3446a8db0d115a314ed27c730dd1ce1aa18a738e319e4887389118a178628e71643246790e1ce4a832ce11da38c750dd2fc33c378ed36c568658bf19e3446d93e15e2fc4e8ad1da2f429c4e9ce27c679d24b8748768e70f4708af06e14230c558c91ae29432ce70af3848b0ed1c63a4738f21c6354658d71b614a7683d9ce12a748fe1ce0f6318931661c2748c31b411a5783145695e708cf126284738768e31ce6589f25c6e9761ce1c639c768cf1aa488738ed21c324590ea19238cbf0c31924a8ad1b627c708d70c314e18a2d4e31ce2cc30cc91da384e931cc1))))))))
(br 31
(br 113
(br 47
(k 8 20 0x27c9f1322346707a0ce3687090a18a188538bf1ce3448b36414e428b10d509f214478da1622ac389522ecd30e710a2ec970689b222c4b8d327434c3448508b1a26c86892e1b45d9460da214398610bb1362ac3e8891d23c8970ce1aa3a48b1b65a8698d92bc254538a906d16c458bb13a25c658548b512e738738731b225c6a8bb2bcc10b718a33c3688d13a3b45e86096a2b4eb05e9061643585a97e16a354bb0b71a26b8b10d1254568e937c16e204e904592e4f8528749025f84589d2ec274528bf3242e4608c91ae6d98e1061e41e4210ca1be2d46186e8b92dc308a90c33143105c87d13e308618da0ca2f4690f20f22e84a0c60742e4c51be234590811861843e87b11a0c2458c10af186658b10e4e5)
(br 45
(k 9 21 0x5989d10623c5f86d8630f61b65094e1ae588588cb0b529c7489b1d4538bf17a14e3786d94a2042cc4b9723b4648fa102578ad0b501e3246b8a52541f4248c30a20b11f45d17212a5787920c2dc338970de23c638d208523c678e71663a46e8a118a2e4568248611f4730a11d22545c88f26c2f05e92a36c738cf15612a748d11ba1866286d9720c25982ac6d8fa538ad0cf0b11f43486d0c225433c392841a45386712e1a2254af224254518ad1d24d87616a10625c4695e2ac314bf0693746485f8af34c2d43446395e2fc698fa1a62bc3f8c539c2bc5f9d613a2f46f8cf17e6186d97206a8b51e4831921ce4a8ad1d24d8b212a2b46e8bf19211e698e70933ac294e10e7142224498ab26c17e508b715a3146e8e61426b86b8699ce0f2558ad1f435c5b87f0d725c199720ba3046485e8f2618ca0df1ca3f8a312639c638d70991262c43491e0e6678498689461264a85489d2341e49b0dd2945896e11e0c44981d1723946d8d10762f46f0698df164688508c11624a8c72bc0f2498832fc6b)
(br 44
(k 8 15 0x348ab1d61e42744b9361365186c8c71ca528738dd19e4586c8b516e34c688fa458ab1062fc69837ccb18625c9b0b93742cc2ac831367586789b0971ba558b32bc6704d82e97225c670a3294458c30b512e2148324c1b64d91e12e3ac5a82486e12e2d45d87a116124af0bb1ca34c2b4c71b237c7593a1a617e2546915e3046c8eb19c1741f4951b63ac850a515636c198bf184630b51421463946397e3242d4648b934c28c5c9ce16a16a4b8a318e3e85c9d61622fc3c98618e19c4b9363d82bc5b89f2e4698578d316e31c9b17e17e6182bcd30af31ce70518eb16a1e8738b72146906098e13e458d90b528ca51ac1725d88315a324728579d20fa1564d8c912e39c790eb13625c7394619620c2f47d0bb39c1e4ab30c7f)
(br 46
(k 8 16 0x638bb0612bc20c8b2345a8a51923ac4d83284d1721981184d3842e4e70d91d6394831fc0762bc4187118c658a313622c970568711fc4b8bf1161d63946c906498458ad0eb2242748305b8ad274518ca17634c22c6098e3ac6c8e20d92bc3c8971f46f0dd1422d4648509a6126344eb0d31d631c4b9360461a43709b35c2a42486890a1823c86d9163e826cc11a62ecb91dc0d24183489b17e34c5c89a0c313e348568db26c26c4b9722bc3b09b196284608d71dc15a4d8c106e328ce11a1a422c2c4af0af30c8313618e2dc2849f15e2fc6e94a0c72741fcaf0d128c30c528dd22c6f0af0e2344d30dd17e33c579c20b53942f4eb1a61262bc852e43645a8a90eb1522d4490a128c22c578c21ae31c851f46b)
(br 38
(k 8 17 0x18e5b8b31762ac4d8c319431c7b04a8e61ec1cc970db09f1ec7909f12e26c3d892348398658eb25c5d8c30db2ac6d035c7327c5f8c21720b717e368d70c7184730ee0eb1cc4d8ca49812a398da12a348498c31941cc5f8c24783b8638e51cc16a31c730f230c6d0bf1848b0618711cc3d8458eb1822bc728d2418528d71920c27286189b0da35c328f20da6d8fe15634c5f8728db2e46485f8ab17220cc30bf3ac2342e4931566b8498c909f1426986492a2e4418e619235c128ad1b64d8ce1ae27c3e88315e16e1f45e8b11cc3ac6b8b726c6383e8d716e31c2d05b8fa2e4728af18e1984789f16e31c578d219e2dc6b8af38435c27cc70c12dc3247715e528678b91a22dcd30d90b71b4758c72fc6b)
(k 9 19 0x7386b9122e46b13614a4a88f0bb0c50b4324a51562e47117e0648f235c4186f0ce558728d61cc37c2fce51a6364cb0c71b21564e9361b2394b10e51d26081b8b90a912e4d8dd2ec6507f254388a710a34c9f06b2cc55834c6b28c1fc3486520c4b83285c8d620c930698d61a43e88323c1da374648b91ac4187106b0bc8b04d8ca11223c231061823845c8e20b927431c73916172254610fe358638970da1fc7d1bc2c437c9517e35c6382d49516227c6b8fa20c12e3e8e71ae17e5c83f9361785a8d51ae358f618a0740741e42317e3e80e9061aa2d46b8bf18a39c638d61262e4618e9194731441a408c3047714e1bc5f8e20e24787291220c214398469161623687f1f42fc4a8cb16232816a378c91421944684618234c1d1ac08c31c6b0231b4328d902c1a6588e506f106358db17e1d8c60a313e2543d8fa07608cd71c239c3e83e8a22d45f8d60d62e46288917e3d8c20463c839c6b03b0de308ea1723145681d86b184730288b11ca36c5f982182378608e518e3588515a3884a82f0d62fc2541785b8c71ac511b43b81bc448b517e3585286b2545688f0c10de25c558d717e2b4710750ad1c41b86c8af0ec830731ba3ac7718c08c1d82f15a0f618c950a323c3143e90617e2b4710bd13a13a28c6f0a52bc6386393e2dc6b0791d63246e8b513a3b8d208518c558b30e6186478a313615a3949303a8d226c3e8658e6418318711561f45c8ee0ea2e4568c904a3947f0528c61365c8cf0e530c5b86189b24c6b19449))))))
(br 117
(br 99
(k 7 14 0x384658591122e46495e1cc598568c53a42bc6a85513629c7688f1661dc6592607518c4987a21c26c598632443595e1ec2485b0c21dc1f0b915a14e5285c8c90b24d82a8ad2642142e47524c24c5b899186384a10649aa2947384c97a2b4768cf244670d51622b4528c51da1d26784087d29cd3)
(br 84
(k 7 16 0x658379aa2b46e8528d537c6d8ed0bd2dc4489f1966a8cf0ee0fa5383b8ca19e5293a1621cc36c9f1967383c8cf3142f4344379aa3841367499e3b4224dd07d32c33cc51541e427c870d514e588539d22fc294db30429c6789318a36c7686a962698d7)
(br 63
(k 7 12 0xa716e578ee29c768cf16e4e84e8d919e2f4768ca15e274d70c31661b2578ed2942746313a364af19e2f4768770da628fa2043a82f44d1c4db13e2045e8d217a3283145289a3185e881144284668b714e2c84e89114a264568ba3384f8e91b63246b98215a18a2f46d9721cc418a719230ce7)
(k 9 18 0x166204c50428911825988929c4f85985f9020bc538538b22e4db0748a329c2b45198a2245f9a204c90a5c8b11821026284f99a29436c4f96a678ed0468890d5182538b10cb24cb308114e28c2342a9666283199e16219a2145a99e2042ccd10d1162304a727c1262c8569020ea6885194e19a679b63b40704999a09f24c8514e0ed13e538618a71da498528c52046707933c689b219e314678d114e6084f8db1e43d0cf1021b8d91221a23b4678a72d430468859334164408cf21424c2accf1da182598d10c329c550688c5204598568d127c0bc688b317e35c631da1a218ccf0a51da4981ac811b62cca72bc610550c116a3147313225c4888506f96233c768c505f29c4987519c33c768b10d624cd30ed18a29c790c113e1024d8a3132244428c209913e338b518a354d92f427c738c50d3186538409b61862bc4f9a23b41ac748b116e35c35ca71b6598578c61da27c538538771d46285386b1663b429cdb2dc5907513e136588d716e6786a8c918a2c42dcd91b63b4354d10d72cc930870cf24c5382f9660be5597a4e84186992628c34c208c617a3b432493186126318ab09314e418f21a61a65b8890ea2d8214269a62dc3a8178bd14e33c790a71a62b4c516a2f8698a714a2d46a8c51da3d834cc51aa39c6f84690a1aa34c9116a358588344971dc2c4488be05c97a4b8c5122318b50f62a8558ed19e27c4387489f2dc2dc478871d42dca50d91aa314a70c316e2cce70ab1061563c8b30d6324568ee4e84788713a224468658ed28433ca50e91a630ca70e913e2c464926608da0af1ba3b4650ad1da374668ea1622b4d50cd1aa2f4e70791020c2578bd1722b4c50688ea2dc6e8648ca35c628ed274bb))))
(br 115
(k 9 23 0x398b514610a728df08f31c66821cdf18e394608728c712e248330c3334324394a91824598a0db1c232ce512a166548a308b16628cd117a11e1d2458639b630c4d98a067182638cd3b422c6f8b519a18e4d84589b2bc2bca333c6128c229c2324c70c72541cc5187618e318429b618636c304c7146308698c11b434c768ee14a1b43449505b8a3344c715a2348b0c118e36c9f0d118e37cb30c11be31cbd0cd1be6286685798e1d22bcdf0c915a6999e0ca17c30c5987b17a308458cb0b930c6088a17e3345e8ad124e51ac34430c3c86895e668df0e13943a43a4e10ed164548bd27c1246698a1523a4708c931c142304830cb28c2ac6a9d22a4618c922c37432cc70da37cdb1fc2dc2cc5698e28c578c30cb1863446099a1ae2cc63952196384748db37c1cc708a31962e4618b3394750c315e2445483b4cb0d73a41f4c330430c6e9be19e728458cb1862a43a4618971ccc70c90bd37c31ce52ccb10b918618e7486b8cb2a46d8b30b11b630c164cb3942cc7495e040966588c30cb2a4508518cb2e4354db1d26f8d32741922749115218434c970b615225c579161fc1743083c93e324659821922bca30e10cb2cc5184298610237460952324e50cf19617a598d31d26f94e0dd2846184a8dd2c4354b30f20f2658d30a136c20c4a89d18634cc105d1da314658db0c5274599320ee1da4f8d70c232c518e11ba5482f495196196548b51427485f8d50da13e678e51c236c1d4b32e4bb)
(br 118
(k 9 22 0x294558df1b633c2e45585c88111e3685b8be33c790cb1a61d23c8b9166438418c1166578488b9132184d721c4788b1b632c5187095e1963246e96e16a1e49f09f1462cc7f08b0e92cc2d44193e1ba5b85e16e27c6e9763483247f0e66e89d1022ac6786797219a2d46e98219a1965a8dd294284558559a619a608bb1947705094a0d20e6608ca2cc1d0b316a1dc368cf27c1cc284678d716a3b86793e14427cb30b5142194a50a33742f1142e45586f8cf172508249ba0b937cc90408a73044e8a11262643245c9be102364a30a10ea748ca15e35c35cd30b64f84289514a3142843290e19c334709ca29c2f1ec34c34c870c73347084e8d318e6b8dd2c4106328658f21b25783c9720f239427caf0d9144e10e119e334a10a319a37cd70d93742ac6c8e91b65a91211219234cab11e0d66e8a707d0d66083e98e1822946c966182156698c72f42bcb907d15e31c810dd2ec20ccf0790ce16e6c8669be31c2e4af0a134c2ecb124c3742cc8714a31c6b9524d82bce11060a216e579561ca334a10e935c648dd3445685e8891ba1ec2d83d8d217a288a50ce0b11c2638b5176192728d32141ac688bb284394cb0b31122745a8dd14a578638e533c2cc5c8a536c1ba194a31a63245a8ad19637c9306893a35c528728e61a6638b32a4c306c8db1965a8638cd30c244830d118637c29cdb0e52dc6594218e6e85989b1b237c2d4c314e1b25b99212a21c394c90df36c749566a85a8408e51ec3945c8da0932c42b4689326384c8bb2ac3946c85c9be334638b53542143a4730c71ac2ac79152314a50df1a6394668d90d92a4b30d915228c364b515e15a699ba1761726c8749a62d42a4a333cbf)
(br 116
(k 8 18 0x19c5f8792246e8a51665b85b99e1665799a22c5a82f46799a2bc548db16229c6892e15e3145e8d11162d4538d70f22a4a313a13e374618d714e0b532c1dc4496e314538d50bd30c790bd07910630cb71aa29c2c4dd09d17a2cc689ae3385c8ab1ba3348b364354354cd15a33c6e89d2ec2fc2bccd0ee2f43287519e25430c5f94a2d433c628449ba2d4a70cd1ba1a43b8538b117e4985d97a3449709d0bd1cc26cd90bd25c3f9ae6085e8d514e2c45585396e1622946199e0c52043886a9422ac5d8b12fc3242ac8b0d930c6896612e12e528449561565985f9021a24e9967285686294a1ca40820c5f19a6a86b8a119a608498c51ca2ecb90a71b6364728bb2ac29c6a885162334728ad08b294cf34c2cc2c4618ad324314bf0ea162324770af0ea3246194e156156348438ee2c45f99614229c408450450de1b8508b62ec4e8b30b5324d50711861fc699ae384c7)
(br 114
(k 9 19 0x2dc2e49315617e37c5d9aa1926886685f14a6786a88936c2ec5586530c33c618e10e11aa528598bf3241e4db1ec344708ab0a315a618d50c31c25b8688cd33c30c708cf0e11425b8d52fc1aa2b45f9c230c6c89935c850c90c10ad23ce108a1c23a8618cf16e4686794a16e33cd50d916a30c30cab1762e4569ae0c10e43646b1c21925d8c52fc2a44a97e30c688ad0a5224628e61426086789219e224650a915a324529aa19a4785f8c315a55996378498bf12e2846d8448d516636ce10cf0d12cccd0d118a334c90730bf2042dc8f0d73546d82f99e579620cd1bc35c6197e13e7085b8cb0b90fa6b8cd1c23c8408b10e12e4608cb25c35cb51925e86d8bf0d52941be3e8c53241121f49d14a14a608ab17e6186a8c90c92ac6d8658c930c5290e076364528419822cc2ec9d1566b86185592e23c23c5f0a92cc448a51aa7094e1861722646f15615e2946b8a3172508518c11aa2e4c917e384c70c10d92ac2acc906f91668824cc11a232437cb12cc17a518ad36cdd)
(br 111
(br 47
(k 7 14 0x192384508db22c154cb08b364548518ab1522c4364558cd1426d8469963c8a1192374469161b43986e875244549a236c8911a659922ac2ac990a711626c5b9b217636c558dd1365486e8cf16e2acb909b17e2b4b30659121ba6c8bb0ad2cc629063386c8d116617a6586e9561b2528d70a52e49d0810d122c598db0ad19236c6899e1b64a86894e2ec6c95e17a314314d11b62ec354b134c2ec548cf17a20c1e4439961762f4b9059234c3)
(k 9 19 0xd926c2e4bb0b3176408c31a60c7324548d91ac334ab05c99a658648d924410e458a11922d43286385c8932942ecd508b33c598ce1b22cc459560b7324354ab0c318a3293a13a21c3b87b0de0f630c30ccf1721ac598ce0c92f48b1145f8284a50a52ac5c85c8bf09c6a8658e12241ac6a8b933c7918418e192678ca2cc26c5983c94e2fc7b0448f2274698ee19e3f8830bf14e1864e85895e34c6301d8c71ec4488308b18c17e5e8c518e254688e618e3f8d21421424e8c91860fe1dc791b4284b513e24c6d9aa1b435c890bf2cc324658b718632825cbd2e4224688c91aa2cc5c8e61922fcc70b9087354658db2ac32c558d11b6678ce2682dc5e8d11cc638bf13e0bd1a2398a912234c970a116e498658831fc19e4b8d516e45822c7f0af1ec870c51aa35c418b70b73341625b9a61aa5f86698e3586585697a26c3a8a516205e648d509b38424c689ae0ea244b30cd1a220c2e4bd09518a2c4d31ac22c5d8b12fc6714426c234c90d9294588bd0af13625c4185287522c294448c612e3f9961a26a85b8b10d33346d9661165f86a8c70bf11a598b701f18e6785a8b70d3136334cf1aa274638a2186368638d53746b0c914a2d46e8bd1aa344a7164448750b218c4a8bd18e27c6d96a334548611221b4188648d919e334324679221364482cc650a2708598d91063246184199a658558931863246d96a1b231c5d8bd2e46709318a29c589a62d853836ca31dc5d8c30af0812849b1561922ec658b31b620c930d325c33c4991611a2241d4a70951f4264449261921e45f916116224970ab1c232c688bb20c2f4688cf1763b8c60da1dc6e88317a4384489909b14e648b905c8c63086b966112324598cf1724883246894e2c46d9a630c32c648db0c51b6699262ec6708114a30c6e8b91920a719e458bb2bc498f614a196178bd0db176344658ee3543146e936156354bf0c51a22ecd71bc55))
(k 8 19 0x6c86c9962fc5b8a322c5a89719a5e97e6685f8aa29c17e398c216c22c26c611fc5a86c8da1ae33c5f90a1ba33c6a9220891866692e196548ce1aa14e658bf16e2143644592225c5485e85e9862fc6799a28c790d92bc32c5b8ad19a374bb09f19e374578bf0dd17e33c4f8bd32c2ecb70cf1b21964a9ae17a2ccc33043545984089518618c6d8b10ad2a45e8721b22a45e8db0bc6885a9760a117c58877045962318679b63445d86d8f62685f8cf1ae2d45694e09a15a6c86a9161822dc5796236c6b34ce1))))))))
(br 29
(br 40
(br 61
(k 9 18 0x708bf0e117e7387096e19a538698d70e51d65b8cf1ce1da16e628668eb29c6a8e71ca578578e719a33cdf0e50a722cbf0bc63839c930b33945e8668c70e9394758519da538688bd1ca31cd71be12a31c768608e72f4538d1162394b70ab33c2643ac608cf1726b86b8a926c5886b8c12f437c748e52cc9f0dc3b4698d51ae698d718a3546185e1921e4e505793a708578bd1923b4eb02f47307cdf0e513a29c628c91da31c3b4a939c3b42687698a1da1867393a1da3a8b10e724c304a70dc6892e1921161d439cc91e434c6f93e31c568688e11d6588578731d67286f8e52541c44d88b14239cd70a1116314bf23c2cc334a11be31c3ac6895e1161d4539ce1d622c950da13a25c368911ac29c678851425482cc708e239c5a8e910a7290e0ed24c508578e2142478728d308b2bcc90e51c23c8768e51d21ca648539d65e8758ed274354768e50c431c708e91a4274688689c218a6990a06e3ac668b511631c498cf0d6314e71bc19e5a8398a9304758758e117e728cd0bd37c1722acbd14e284070bd0bd3ac284df13a3347282a0bf394758728a137c668460df2f4c70d50811a25b84088f394274c70eb1c25384589d1226b95e0df2845b8bd18e3945786214618c394d30e13443944a9861ca5990a2f82fcd10af17a39ce90e91da2e49306e972354a30df1ca214579660be2f4738b719a7583a46f8b72843888f1122e4599c23247f)
(br 57
(k 9 18 0x23c589861aa33c5f0cf1a24b8e90fe11233c388579a22e4508e915a3143146f8c70df25c35c8f1921ca29caf39c271d2698d71be0fe6785e99631c6185997e13a5185387f1ce3145695e1ae2c46491e0d7194284e719e314688ad25c630d70ed18e33c6f84e0c928c37cc11a22b4970d70ea3945f8ad18a478638d91be394648fe4987285902e1d4204668eb1ac48823c4119e334c908d0b924cd715a0ca26c0dce71862b4394758c31da4b8ba1ca3b4759461a21a2738e52c4344648e73a4b70d50e70bd384749821d2668748e7126698499be31434c758528d319a748e11be6882e86b9262f4cf0a718a2bc6f9ca4f8244d71ca0e72dcb10f20ba6685397e12439c508d118a2fc8506a9621ca3c8bf23c394668c91ae658739321062c4284bf0cf17a6b8e530430c394d11921427386191226ce915a3783ac8515e394304658728ca3545688f1123783ac688931ca2e8af1b2224e90cd15a2fc708e71aa19639caf29c0d139caf2c4364748e51626483b4679161927287f0e51a25798e1d230c638cf1ae3647585a1aa3ac708cf244628728811a233c638e937c87)
(br 45
(k 9 19 0xcb3643442e49b11e698bb0cb15a6484086f11a1fc4199e19a1fc418271661d4e704b8709065c8a309b2cc28c6c8cb1662c8d10689061bcd32dce11d62c4608290821662c8a11a226437c728eb2e439ca90b30df384758d120c2046b8c11421bcd327c13a394d91ce224568d50bb264274d106a9ca5c866899324274a908f28c27c4a8a30c91ca4789b34cab0d90d9224224ab0ab324394d10d92e41966c85d8c92ac2ecd10d11c22acb908c2e46f8ed1ce3ac374d11c24190e0d707f27c3496e354468d117e2b4448768eb15a0e8538b31ae32c5f8538b21323046f9061d64a8ad0af1c4cd0891061a2224388ad3ac35c95124384558a3284630dd0be1362f49707539c6b8cf08331c25cbf0d10d65b85789b12e196448851bc304182379ca37c2dceb27c394668758e52141d4e71820ea2543b4cd1123790e6183446b8b519e2fc569ca34c3246b8991662fcdf06c96e37c3f8991922b4ed0d11722a42e87119237c4c8ad39c93)
(br 49
(k 8 18 0x32c749a609f34cc10c71c23f8638d32bc31c3f9b25080703e88716a1e84895e2a40f4a30af1420fa658aa14a2d46b8d90bb21c27cd514e3c85d8a316237c6a8bf1923a47f05e9da3ac970d911235c6a86898a1d6588578fe428be0c70c734c678bd3a4648569b21a6364d50a33742ec648891221a4324d51861065f8ad3b42f46585e8f21fc608768cb11a578d93ac4906c86c9be39c9d1d60eb1fc6c8e72bc14e4883d0831544286d34c21c384b113e35c619825b8e9176308891be31c758d90922a4488550468c2244c10af1062ac538d91d63c8314c31663ac5d8af1124b8578329d23545b8df10a3f83f9461461564287934ccd)
(k 9 18 0x748748e51622f4539821ca364488c71d62742443447f304244184c11d6364af06d15e6990616e354608738d73a43a4569921423a4e10e51122b4679b24582fce50931d2394609162bc698d90a930c758cd32c2a46c86c96a1d23647f19a1da4b87495e17a19a3c9d64d83a4568d512632ce51d61d232c6195e1d23545698e1a224c728cf0d129c669a61a21962dc5919a29c5f8ad364ab07d18a35c5f89b0c719e658830d9186384418e223c3b4748d11ae374738cb08b19a578e5304569760cf37c7485e8cf3ac2dc3949f12e1fc6786c8cb21cb30cf08f1bc3a49f34c2e4588e11aa1a64f85e9d21b234c748de0d93944a9860cd1c43f99e458658bd192354768ad0273742a46386f9ca29c870d917a27ce90ed17a1d632ce530c34c5299e5182cc9f0d513e748ad1ba1a63646599e09510e688ed13635c568dd30cbb05f9b230c3746694634c334768b211a2fc910df13217a519761463849f15a1da2f4408d119e64821cd919a2545f8ad2cc3ac698629b212a2fcc70c732ce92ac5f0a712e17a32c270e511e35c638bf15e6186187f3a434c20c270b91fc478c315e7384589d0c723c2cc648e91fc2d4698be1a63447592e5b8728e71da34416e768df0ed196344c719e1da5f85e1ca37c488d709c3b4738df23c39c4782729c930659721a24182c9262cc2bc5e9861ae15e6e85a1ba1c83aca3126588a70eb244244519d20cd3a4758d51ce18a6e8fe4f86c86c91615a32c930c7116748388890b5152749761062245c8e93ac39c578c91221323c8d134c1943c8e70d5334c31bc274c319237c4e8c11ca2ec6c8cd22c22c5a8cd2bc1422a95208b39c5688d16230c5f8da1d62ec2bc6c8d52cc648fe1a224c5992e0c73a46685a9ca3ac32cc90ed1ca578639b2248678eb1da3549121c6b)))))
(br 44
(br 55
(k 8 17 0x5e8eb1ce2c419e36cbd3b4294768c61722fce10c31d4c10e10eb314ed1d62f4cf0e130c34cc90af17a66834c970d311226c9d36c39c768a5192334589b25b81ec5a84992e768698c13843046c9d61821d44989d39c5d0708ed2dc33ca117a364608ce0e71a226c5f9821ce498759063243446e8e717e618e21261b2768e105f9ca5e86895e0fe334e705b92a15e3c8b13acd50ed1a63246e8e11d636c9915a1d631c4584d8bb14e3143a88b34c36c698dd0a13b431c629ce4986a8d31423b4678d10ad19a4c8c51cc3b4608d3176394264c712a11e254448ce33c254bf0ed1ca528c60af156728d3324394758cd30c29423c3a87f2ac14a368bb29c1da5593618a459b26586a82f4270ea0d51c40f0ba1b82fcc11ca5286c9a20933045a8a90fe7384c8a50693b4538739965d8738d50e715e5f8831da4e86685d95e15e7289d324e9)
(br 49
(k 9 18 0x991da1f45a8c516e39c3742bc5a86e8ed07ce705b1062845a96e17e38c7098e17231c4c82e9ce0793e13a18a428418bf1c26382e09c1821aa518cb2bc568ed0eb1c23347693e0e62bccf09f106638658ad2fc370d91461467286c97611a196668910fa2b4769a61aa38c6e85a9da398138658d53941cce32bc2f42d8bb27ca7039c688893b46e8cd304344718e22fc2f4618c514e1425f8cd28c2fc850dd0e327c668af06e14a7696e2b4970ed2bc6c8e63042bc5b0c115e758a310a1822fcb50cd18263836cc11a24b8658db1ba3b4550ed2742e43ac5a96e334e523c38c618b117e2b46a82c46295e30c678254b52dc7b17619e36c6e8d51c25185195616a1da39c370af3543847198e4f8728a310a264388449822b46892e1b63b45a8d919e0e43a8e50e52243949d23c32c6c83e8cd12e728e129c5f07299e1ca6e84e8c51aa2c4609d605a97220c6b38c374508b53b42c4418d511e3b4628e339c364668e516a3ace119209532c4785394631429c708d13545697e3f8364428971a62a45a8c11761862d4b738430c5b8c916a728608cb1aa2dceb06099a1ba5b9da17639433cdb1ba27c5f8ad0bf11a34c6492a718224cb1622644f84d12a30434c758e51ba5b8ad28467)
(br 61
(k 8 15 0x5e86d8d32bc156539da39c1cccf0a51a228ca71aa39c2f2fc24c698178a529cb718e0b51465b8748e31b6538539aa03e2846887939418a578cd39c1c47399e1362cc688bf0e939c1d4ab31c5f0cf1b60bf304c70e71c2668739b21da3646691615e1e4648ed39431ceb23c1c2738639d61867285899215e2fcdb0e738c1da578e73346892e0c51ce698a90e71d2384c705a8c71ce748ed1b6608718ed14e668738d11c223c769d61c23b4718d11d64b93e0d92bc398eb08d09a1a42f0769863647188a18e2bc1b65796a186418bf2cc1663446c8b52dc210d31b231425c4f9c63a42bcdb1e4384728e91425284b8cd0d11da36caf0d2364c919c1ce748739b2136718688721c25986a89718e314710e71d23549507308b2bc489261a21da38ccd0eb2ac2cce129c394758e31ce2ccb70eb1da39c719723247f)
(br 51
(k 7 12 0x608cb09c304114d527c0b30b61c85e85a2949f08d33ce909905f93e3484f89b174409b61d20723a48d03909c1b22748d13e2f42d0d51142844584f9c615a6c8d21ba2845793219e2644e8ad174ab0e304214e588ad0a5114618228488be294690af1422f4228d327c2845583346985a3ace9234d31ca38438c691d61a61d6628e1214578d91421c2344ab07319a364cf174b7)
(br 53
(k 7 14 0xd523c2f86185f29c2bce70810723f8e903c4b8519963a4608ad29c5f8758ed1a23748f1ce0d23f86492e1382fc9711e33c579b61ce09c1a63b42f31c39c370e31da4b81b88f2fc3a4a724c1b633c709821aa2bc538971ce758738af33436c758c30c2186228d11c26393e08514e6986992e1844e87f1462ec39c708539a62d42d4973ac2044f8bd0db2843a83a9c260839c810af0ba44885334b7)
(k 9 16 0x1b8c714e09c254af0b91fc1e49f06d13e4b83088f1c4418a711e4683f8ca16e3683694a27c1b6509321c84784f94e3145584b8b719439c758fe16e3e88a0fe15e678bf1a23742fce903718a25c6a8e727c3a4334b31c62fcab0e71c649820c4f8dd1844d8718fe23c3647d2dc8105a8c51fc1784f9ce1462b4658c129c29c3709f1260dcc709f0fe26c1b96e19a394758e325c7508f09f1361d64796e12626c5a8c339424cc717e13e20c34c719265784f8e90eb1d25b8659ca1d22fcab1fc6907f10226c3a8a711e17628c34ce70cf1462cc748fe1381683e87212e2e8270d26183a8349362044b9b6136234384468391d23247f14a16626c810a10fe234698ea1740e438c5d1024b96e1ba1ce3a4750e107f3a47391a15a34c810e91ce2e8718e71a4ab0cd18231c698748b30d309c71902142182578bd0b42f45087d0e434c14a5d8b518e748db17431c608d24f8be05a1ce2e817c5d0eb1c6408421623245288f1c61c81b88f0fe2285e8b10ea314314688fe348578a10ed2641da688db08333c5d18a0c13a46d8dd18a3a82f4eb18a3a46a8db0b438c668dd1b6314690c71d634c6887f1149f09f16e31425c4f8db19e2e86784526417a314b71b634825c418a12dc6a8ad2041fc478748b12dc4f8a10cf1d2738ea0784b8b1021294174768d518a4f86a85e93e168668d30dd27c990c70a117c27c5d0e40c71d64789703c1b88a18a3447196e13e349860e3152142538c51d46485889f0b41c63a8748e327c5887208f30c748ed19e0e72c4508c127c990751a21a24e84e9ca364628ed0ed1d232ca719e2e82749f1a63b45a8e515e314638588c913e3f8d21d63b42e8cf10a1c4518ad06e8c92dce9204270971ba33c2f45f8dd1ce33c2f16e0c10bc748cf12e314af06499e2fc370699c6182748d51da4f8508bf1da17e658dd1923f81d4e71722fc8f24c73))))))
(br 45
(br 79
(k 9 17 0x6f8bb0eb32c558769b6488db1623845a8dd17a518374b919636c990cd1d63046f952678d51462a4608b10ed19a37ccb0b93ac708438cd14a3845c8dd2ec630890cf2842849b172112518429a24184e8c10c6284304d10d13842f4549461423846b8cf1726d8e61222f4628a10df2a436cb10df30437c5b8ad17a6892615e1342a86e8eb0be294850cd12a28c6b8db2342b4518e5204264448cb15a3c8558bd1ae2946284099e2e85085699e2f4304d71d4d30a50d31d6334810c516a72813873982294758fe0d3304728b51d66886a8cb1363b4224991c25d8bd08d06e3b4cf3a434c668e51be1c236c7496a1822d4388bd3ac34c6f8c53741b62f8448e911a6695e1721e4d72cc1c23a4374712343983a8c1142142389261d2344508992142844c89511a1843880a8210dc2844504c8e6114308308a118c1f0610d6254270759ca349060ea354344768dd1aa4289514a2d4384e50d51266b8f20e9182678cd0a73b43acd517a3743946698a4482e8448ea254548850cd264208748eb1b629ca10e51d6304790ad1d232c6921cc3)
(br 85
(k 8 20 0x38c72821cdf2e4548499a61ca19cc91040b83d0a1172338870e51d4104910650d21c4bf0af2ec394791923f8ad0d11be38c628649ba1c6768ad2643744c8649ca12e2fc4c87938c264ed0e30e537c648fe18835ceb0d91ca31ce90ad1d27191a0c2344508618890e42b499126142698568f215a2fce329c25c6b8cf1aa30c688d907717233ceb0d337c2b4688bf3a47199a1221c4228990b713232c8d0a51aa4485e8d51a4174658772fc364e315a6d8478e51da37c678d708f2fc338c706691e13a3946c96e33c6386797e4d8568b711e19c5f08911e354a706e9ca2d4758c90b91e43547693a3f832c671ca4b96607f0ea4c8e9082344388748e31a61fc810752a4e7)
(br 91
(k 8 14 0xd309d1b63e8ad1a26c8749c611a608749d611e708d212e24c468390d715e698d9049982374690d918e74962344738bf11a748a31c2182598749c61c21c63787d0dd2d463204182498b31a21b217a688e11a42cc4e9d21061662f4930e53a4e31841a21fc679d21c215a7586515e2d4630ad1a2254749c6488184718bd26c48830c932cc25c698912c41fc3ace511e1d66793a2b43346e8bd28cb90831c211a6d8728ed1ba4986c9461b62f4688d21d63947086c94e6984d86e8cf2c4688758e52fce90931da18c6d89530ca1)
(br 67
(k 8 17 0xeb1863b46f85d8c319e3b4e91d4688ed1c226cb91823ac688db0cb1be448678448b93945e9461da3ac738e11a22e4a90bd1b664840841072748468bd0db1a230c6d1021223a87d0d1186348608b90f4d917c35c6c8db1ba384304638bf16a3b46e8af3a4304579d62484d8609261d2708d11b215a758a306a95e344bb0af36c2f44a8a91b23b46889b1761126d8eb30ccd0ed1ca0cf304eb0eb174338851462b43444d8af18e15e4c83a89530c5a83a9da748748db1362b42bcc337ca1)
(br 73
(k 8 16 0x2e8e32bc304cd17a2b42d4df1ba538539ae1820e61ac3a85e2843899e1321c4284608b129cc70a31aa2f40ba28c449c61826695e2b4394698c737c29c3987133c3705e94e07c138cf2fc31c7284919e35c7686088d3a419e748e21d2428729be2b4394678d116a37cd51fc1c45283949b17e38c5e98214e31c5d8db1da4c829c7398235c5d0af0ba1c4df0dd21412a3a81a9c66a8ad1bc182728ed1c61ca6f8490cf1ca36c6b8729be2e8718db05537c9910a0ea2f46b9aa3445692e1da314508cd0a137c2b4e51aa39c8f)
(k 9 18 0x3545687518e1084087216a0e42d0771745e8308e11a25881d4890fe23c4507508a528548e11a62d48d0a32046a84511a294890ea2b42f4710ad102294a10d711a17e6c83f966324698658c715e3983b9466d86789b12e28cb90710ea2042044b834c812642288d2e4e70cf0551d41323887a1242682d0721362e8693a42701382f12e19c2f94a0720ba3385e95e07253837497114990af0ce3480cf1ac2729c2145d92e0bc25caf05d15e3391a0a717a26c5f19e1b63386b89703c7530c36c658c33ac658d11b22844c8619b618634434c8938ca70748fe2b4bb0448911a22b44a8a129c638e61b6364568ee1863ac5d8cb1a20c138cdb0cb1764c8a90cb1865c86d89d1ca2b47325c34c688759c215a5d85c9960452843887d0ad334db23c36c234449860bd30cbb08d34c2f46885d9d24c8618d31aa398678c30c3284448bd1b67195e1323b43a8e70e92e45683509923c3e8a107135c38cc50a10e23a45499e14235c678e530c5e9363782843783792a1c63e8811220cf2343048115a1c64a8911dcaf0c11be3a4568618af0c111a718a119c3a46a8bb1be31c678ad1323b9060dd2bc6f8d51ce35c638bd0a52fc679461da1a22b46a9221a2374488a11ce33c569061ae2b48d0d51ce36c7d0a31be39c5689d25438c7089518219e2f4d90c33b4688ad224a70e30eb1c65f8758c136c36c5e96633c29c5c9960ed3a41a8991963545695e15e14a4c8850f2224bb1fc1aa1145f9b6112374491a22e4568e706e95e31c519421da6791e1b6264304b317e30c75833cc138c334718c337c5d8851461ae36c5f8e5354688ad25c63))))))
(br 42
(br 49
(k 8 21 0x16232c6d8a11cc1b8910e92a4d332c498a10f220c4e8768da094308371226080dcd328c1a6768e31d21a6338db1465a8748671463546b8db0db162304ed1c6668508b114e1843a4a90da13e294c10810a11e48506591233c628b114e518308792d4e506b89f0991a2668bf1da4284f8cd1ba2dca119e1aa5e8718ed17a33c5f996758648790cb16e5182c4a333424c3c96a06532c9d37c142748ed1c6073204324748c211a5a8518b51a2348618d1124e509937c36c4c88d19e7583b4eb16e324688c519e2d4912bc38c508489be14272829c933b43b44d0b13ac102498893742c4488792bc1aa2b4d32141226f8ed1ba2646a97a344971760c22a45d8eb0db1765c83d8bb1d67481dcdb3242344b874972374648ab2440f4429a20dd24c4b84d0dd32cc10608ad38c2fce919a374294e5284c7)
(br 61
(k 8 19 0x18230c3b4a90ed2e47485e96213e2dceb1ca2fc8519e37c7485c8811d25e8758e91a2394af0e91ca0dc930b1126344719ba168c90eb1d210e6e8df19e344648458a7102344af0df1c6394749261c83ac698619ca1567690a3247182fced1ca498e90729d2324758d12bc3a4758d30d31cc3549f0bf3943a4649725e87485e992344758e30c9304204b90e31c434c608eb13e4c83084c9261d4718f27384e0eb1c63b45f90a3146787684c8ea38c6785384a1463046b0b9314e703999a182728df192498728d11663acaf093116184768e30b91d4bd1141a2314850e524c1725b8c11d2324e715a0d1304768729463a4bd0eb17a14e1d4e71ca2f8738749265f8428d115a3a429ce715224ccd066906234608a912e1525e99e0d13341c4689ca30c588eb2bc5d0dd07916a3749f17e18a0ca5e8ee17a344344772bc2b45c8bf16617a4d883112254670e90c939c6e90e0c539c758ed23c69)
(br 59
(k 9 17 0x688658e51d2468bd16238c3ac728558e90e91aa5e8d724c628758db1c64f8668db1ae1f4688df21c390c51923446b8e71b6234234cf03096e2b4ab0931123ac518688eb1b6398cf21c3ac5c8ab19e1d63b48927c450db1ae32c7186b96e3143ace90bd39c1e439c529d23244485d8eb20c5190e15a0bb19a748a921c5e85e93e1c65b99e1da3946f8e31ae1526382ecc13a4930e91a63146b8cd19e1d2658c92ac5d0cf0ed1ce344871561c637c2d0c91460fa7196e1ce38c768d524c1cc418a31a624c3e8679421465588a408448db1520e72dc559721b6354739461b6718678ad16e748728549ce3a4719263a85b8718ea1a234c6d98a1c6748728529d231c6a8df1da1da479261d236c638d11121923b4eb21c31c748652ac69124698710c21a6588810e90643ac748721b634c758a11a23a4690e91a61a4730d31563a45d8698e63c8334e91da44833ce90d11ce658ed2a433c568e513e2ec34cdb2e41227488b1562ec2f49332433c398ab0bb36c114e738c39c748db10e32432466942354628ab28c27)
(br 53
(k 8 19 0x9f3ac74861830c272642bc5e8a533c3ac7496e11a4f8648db1ca3a4930e46e87d12a3446197a17a6a8e708933c648698619d64c85c8d11425b8738758bb27cb10638611627384f88f3ac2dc649ca468284c313e2dc4994a2282f46385e89909c9f0a11d25b86e8e70cb24c5b86389f30c8f1a433c4a8659422dc3b4679722b432cc50d30cb30cd11d20d329cdb0eb15e3b46b86897a32c9f0db1ae1b635c9706e3a4931742b45e8cb14214218e3344893e6e85b8c51867385389f11a6d8658bd1426784f8a31a61a6284658b32dc7384e1ca39c931d409c4985b8ad2cc3447590619637cc30759322242d0951ce1ba169d215a2c4739921b63a4208748833444486488330c56842871122304bf1742cc568c311a39c750b311217e498c30b71be2ec8311420c2f4e717e1a26e8c91a487)
(k 9 19 0x5d85e8cb21c718659461c646842827ca70c22245d8f2196368578bd1c42d0508cb21c32c6d0871664f8678df2642cc509021c8659b63447189f1622ec7912a234314890e722c3145d89d112388850d31663045b9021762d4458fa2e8698468e72cc658768b11b619e658d528c196519562ec7506911a1d425ca91761a22cc748618bd26c5d82e8690ea2ecdb09c1862cc27106678658689061a2618c115218e19a458c13a45d90e08b2e4698db0d119e29cc30c11a6598bb27c18e748eb1c636c334cb0cf34c39c3489f10e1d4b31765b8678991062841ce599a232c548b919213a31c5e8b93a45d8e32ac6712605094e25c579861da3948f0710a330ce71d211e6d81e84c9922b43a8738cb15a678e90c719e1b65784c86939c670ad0ea478738cf29c270ad1962144e87292e28c124af16a11e3745e8ed19e6085097e17a2a46d8d11923b4eb04d18a1d4c70b11b6344cd21c3b43a4bf1ce12e6b8c70729963a4568d529c35438ce912e578768e50c73345091e49874889102284284a70ed18a31c930e912e718539a25b8568d5146264598459c630c5c8610c71c418e718db26c394738db30439cb10a11c6254538cf17a12a184539ce7582d4b70bd304d127c73)))))
(br 38
(br 53
(k 8 17 0x18a1dc4b83b92a284568639a211e2cc638bf15e6d86a8d70bf38c930ed18e3545f8a706e19ce90ed12a1d6628ad05f8fe7483f9a21383a83087124c468608cd18c1d23f8a720431c3f89d19a0dc6939c2e4698a50e624c264499821025799e19e19a28420cd12bc2bc738c71fc1fcbf0eb1c239c6c8e929c18e758bf19e1d66d8e11b24786986997e33c20ced19c3546d8b90b93b47385c9c6344971ec34c4e8cf0758f218e4e88b23c18e4783a9da33c670d319a2a44597e0c62b4af30c0da588758b519a348768e31c23ac318c213a2bc759021d63b46d8e9284b707093a2d457820c5995e1b64e8a91927585799a36431c758991761da488a908d364670d90e931c708cd22c8703f8e614a488bb0e11d236cb51462a416a748e70e93047098e1b63a4738e33349f)
(br 49
(k 8 15 0x3a4708649b216e7582fc5396e6f93a0da748db334324df02f17a6c8364bd3ac2ac508b511a3247f0b1112184cf083156688768d90c73a4a70639d239ca90eb1ae2d4bb19c324748249d636c3acd10cd1d65886d8d124431c6b8c91a250842976364af0cf0c707c39c9704e18e1781796e13e12217897176578758d70e61323289716a3b83b4db10637c658e71c21d26b8bb1923f98210a1521cc37c768cf244770c70ee33c9f0810da538628bd18635c508b325c1024b87b10a2dc578488851dc270751462b425cdb0d92fc488678d914e1e91e1222c42a45394212e208658771663488919cd3)
(br 51
(k 8 16 0x1c6324991ae6189515a1862b4890d717a5084c89f0b339c3a87597a35cb90c33142cc6189f3440e43a831c5784e1764f8d27482cc1748309c4f87333c30cdb0730cf3446d8e90d122c1b62e96608938cc32dc2e4678718e91863a8a50b919633c3907527c31c748bd17227c690d90a53a48d0cf1ce3242444d9d62e95617a3644a8588bb18e418639663a42ec6c8ed19636c5c8759662283646f9722d46d0ed1d639c284e91923f8588bb166678459860c337c638769b236c748e72a48704f97a1d639c950b937c5f8ed0e71da188758df1ce17a7688a0eb20c3c88d34425c6c8c11da30ccf0e91b23b4648fe1d61d67484d9b22cc6194e1ce3ac3244a8db26c2dc648951cc25cb938c7b)
(k 9 16 0x1d65c8da419da37c930cd1c41e4e31a62288d0a317e1d637c679064083c85a0eb21c498720ab0d319e498d711424c5585b99e408558e91c2468518c71d233c528eb21c650499a61aa3846f9161c43a4499823a8314769262f4708d10791923ace90bb36c3543447498e5586d8bb19a37c9f0db19a3544985d9d2438d21820d30dc9713a1d236c698c91d62dc678871242d4668e71ae2fc610db10e4282e43e9ce126748db10e3c82145e9d625cab174204228748ea0ea678228c90ea3a46b85a872498c30c31621d235c5b872116468628cf1142dc1be3c90e1fc7519427c4982108f18a33c45184314738738eb0b315a7690e15a304688df27c2cc438c517a5b8d20c727c16637c638cf27c618678d32dc3709f07c30c37c9f16e33c970e90c127c2dccf18a3b832c9714a2cc7590e2e8e60d325c3ac1519230c3841087a0e319e3449714a1b25b94218a29c790e91c23246d96a0cf3244f82d15a33430c649621da7486a87494e39c628f2156234234b10845f8c20cf3846f8e90170e41d4748c91dc3ac2f3a4758e714a3b45e8c90ea3f8748ed1ce1927582a0eb36c1dcdf08b3b4738d308419a768df1b619e30ceb11437c6987099a2fc5685e9d2324271943b41e45a93e21c13e3348b1a61782d48b13a16a698ee0ed27c3b8529023544387085e578698d91be31c4a8e723c2fc688cd1be1ce344e118e2d4648fe348668668e319e4b8c702f2fc5b8138b31a233c3b46885e578698db18e4f83b47096e33c638970d915a538698c727c370ed19e29c8707589718e248610c5214771747b))))
(br 36
(br 49
(k 8 20 0x2e43d3641b8bb03e244399863245e8cf1aa13a6d8d71b23b4688dd31c4b8b519a0e916a498db093334618c91ae3743b4cb0639d2508638dd364c10768fe3045a8971461b23a46e9763c8608cb06d1e45e8851b27587686a8dd19e748e30718c23146782289510a358629627587194e1c65a8208690e33345689112e14e529822746c95e0bf10e6183646594a334a70612a45b8ed06688317e3f85f8ab23c13a628ee228509a2196304388e90a50da208b907315e5f8529563646f08d2d4e535c488c30be1bc1e83714e3ac6c8c118e0ee27c2548f14e0dc3445399a284728e60e6122498db17e5a8bb0d716e2d42d4770bd19e2f84086e29ca30b112629c214328d6364af0770be394668371e41aa408311761262bc5f9c63449706b8a7304568b71b4d3)
(br 47
(k 9 20 0x1823543246d8d11ba18a758ed1ec1d63d91a1ca3ac8716e1420e92048719210e5e8438b3234618b706490e234b10af1b232c6a8c911a5586c94a15e38435c7094a3643a4810e92f4648f61c23ac648a115623467881264271d233c629921ba438749560e521c628d119e658d70ab19e30ce10cf3545e8438678c2344699620f62346c94a2dc2ac33c8d12a25c9f0cd1b20fa7593217616e728b307d3ac1f4468bf156749021c8458791962ec364d10bd13a2fc668bb15a618659561da3ac890bb0d515a32cc31ae548658ad264234394688e65c84d87b1561ac5d8689866482345381e13a0a84e815204214a50c92f41b43e872748678568d62341e46894e2c43b4748e51a2449a6378598b90d936c4f87b0eb2ac38427ced1b6354a30bb0f636c658a31566483e8a115a374378ab34c3244a8db0d52ec10e519ca2b4c316e348628629a21d66b8cf0c934c6c8db06892236c648679761a26b8b738411a3e8791a22d4e50689a6304728af11631c2ac70966116314588e532433c6c94a21c34c6c8e52743447089b13e2dcbb3a45d)
(br 52
(k 8 14 0x31c728c527c6d8c3037304748cd1da36c9f17e3d834c731c21da384c71ca2ac8f0d11d46d8d10c72c4768f619a4989d1764381948718e3143b4708c919a19a3b48717e1d2638f63947f07b13e1d6638bf0eb1c24782949f1fc182728e10c13ac3043d97e2cc871ac5b86a81395e2ec5285f8ed0dc3346998a1561d25d8e318614a38caf3943b43245d9d2344628dd1863845598e17e32c6e8ed186156324c721c5b8de18a2e43b4930e3344176609d23ac6e8758e11d2354719561b21a2768658d1394748e10cb1566a83a9ba4383f87310e2ec19a3f9262443b4a336c304628b50eb38c9f16e17a384374ed19a2bc5b8758cd2fc718519b61921d4d31ec77)
(br 50
(k 8 17 0x4984c8719263346e8718e91ba558b70e41d64c86692622836cc119e3ac5d0931d233c6e8719562dc7515e3b4a706e2dc3946390e08c188538b72141b44a8a919e4b82fc669463a4598c91fc2fc7089717234cbd0ed1ca2dc749261d219a678dd09d3843acc91a63b8f61261dc3941c87f1ec1c23d85792630c5d0729c23b4618d521c1aa304bd1963a8648cf0c335c6983f9c610e7288a2dc6b0af0a511a1d44c81e0fe31c5386092e3d8c30cd1a63946385294e1dc3f92617e14e768ad0e52bc3b47f0e13348716e39837449976176698658e619624c568bb38c2b4c30eb0b53b4224e521c32c5794a1d6394718ad1c42b45e8cb3246f)
(k 9 17 0x1c8930b7156324688cf1ba228708dd19e20c758ea0822c422c4e946172344e91920c913a5184204e2dccd0c519233c6b8b713e0947288a2fc7b03906688a508210cf03930c2849f16e418bf1ac17e608748c119a1c82fcc111416e1eccd0a10e4af05791a182418a109c730649221425c8b50dd384758489ae18e6185f83d08a344108ad13a578da2dc6a87490a30c488a913a2d4234508cb31c264609d62ec3704e9d2304658d706e19e3b8b514e2dc9b0e51ae1ac648d908938c5f94a18232c294a117a398de16e2f46b8498ed13a33ca10751da364718fa3141f44d8bb29c1d25e8a516e3b4629122b435c6c8cf0eb284498af20c304324344cd17e438d30ab1a22b4748ed16e578648cb1c64d84b8b50ea314728b72e4182768e316a394638fa3b86b8a107292636c4f8fa21c5b8ad18a33c284830d31ca3ac950d10f23245b8c510e3b8e60c51a2112748de2541666890e2b4394768c518e35c9f0a51c621c758c730c30c598a713e25cdb0c914a384618d11a6678b71ac13a1d23590e33c3b4668ab19e538668768b917e438d31a2314770af19e3347686e1a636c3a4d10ab2a420ced18a4f8b70718fa33c304a112a14a628b725c3a43b89b0c91f43a4cf0821d24484e97214a1dc3e9a23146f1ec5d)))))
(br 34
(br 49
(k 8 19 0x348698449da0f47592e3642747295228c2bc698db07a0ea758379c633c910579760d53ac9d1222a46c86688d39425c759a64282a4690e5182508348af27438c9113215e4a8548ad234274608ea17a3946a891182364648fa16228444872952244851fc608e32ec5a8eb10a3640f829cbb1d6364e512231c394a30b71322b45489125c24c658cf1b24e82e8bf12e2b4d31b414e3b45d8b3304388850b532c3ac6099a1ca3b4a309f3541727383d1d63645a8ea3c81a6738ea0ea758608911623acb70e234418a388d919e6683b87f1b62b45f9c6398638cd1a235c6a8dd05b93a30418a4888315a374af0c12e4304cd3ac182378ab18a3746c8b739429c2bc8f16a1dce70a11d62dc718ad2941d46699e2fc610a10e31d64a8628cf1dc4187b0c50eb2e45086690629c32c6792a5b8698911523ac8f0e226456836c6691e2744b8a515a29c419aa30467)
(br 50
(k 8 16 0x13a1421b85e8d71be3b48709733c638bf0931323045094e1463247f0db2bc1822ece31d61263c86f9321c62ac499720af3ac768e31ce2aca30bd15633cc90c719a3ac5689920c37c5d8cf1822c41c9a63b9123546087109919e1c4dd15a2e42f4db18a30c2f44b8af1ec2e4768b11ca3ac8707d17a5b8e60e51da12e6f8bf14e2bc9317206124ce70cb21c2c4648bb18238c4496e0c12cc7b03710e618d615e39c508b91961721cc870871c66d817a719725b834cab33c2cc648c11b6182398f615a39c6f9863384589d0d61962e47309d19a14e608611d6618bb0c31d64186f8d51964982fc738dd2f43e8608cb2846b9521ce32c348a107333c3e8509561426b8608b11d62ec5097a7184e84e96e19c568d51961da30c559ca648498448933546f8ad34c6f)
(k 9 19 0xed18614e334b712e1b2334608b114e4981e8538d31b4cf0eb27c304668769221d633c35c738cb25c3d0af1be4e84585e8c52246b8831b43045385c90e2ac628f22b432c768e71ae428de1b21d62e4790e30f220c304d325c304508b71164e85b8d714216a3ac698d7314558739321c624c6999e2b46d0d91a638c8509f0a739c27cc516e2ac669463b86585d8ab1dc38c9b1662b43644e8e328416e1792a0cd2dc274629be4186c8c31c62cca709f0bd2dc30ccf0c721c6b19c3341823389f2cc7681c871082126488791b26b85a8c1172344870e516639c668cf2ac0fa25cc116e39cbd0d91d628cc51ec2645e8ad1723446d8378cf15a6683e96e1161b63acb721c628e614e0c339c8f17e1ce2f45793e06e27c5f9260ea314b70e70bb0ed32c6b86099e2fc930d714a4f86b8e71423245f96e132558ee3346c8e516638c5f8d724c6789f16e14a448649420e5364ab1fc23441873841986284270d50bd37c719560ab38c6096e196196618a127c670d70b917a738ad0c7314688619ba19a2fc5783d33c30c538a10d52c49f08917238c284bd1ae5b8668718679ca1b8af0d727c2847717e498d61361e4618729ba1566b84f9d611e7386e86c8e32ac7387a0f23941f07716e6485c85799a314448339c65a8738ad0e728c5b9421461ce6a8df0af1ca5b85b8e331428439cb91d64f8ad20c39c568b719e1ae7191a2fc7b0d10d719e3b46f8d124c758498c10c12f4348af1ba0dd1fccb09329ce30dd1ae5486888918a33c730ab1822ec304931c65c8304cf1ae2ac2b4a10d219a659861ae234c91bc61)))
(br 32
(br 47
(k 9 20 0x638369d225c3a4369761022343a8651ce6984f9b6374748e11ec3848b08b21c5a83a88719a31cc31a209f384274578b53a4990d30e92146d85b99613e57877234176748b71a2408708e506d3a410a2b4bb3643645e8d11cc6f0b4bf15a1a6738699aa3246185285a146588738d52ac2043c93e156194990e5234304658618e22b4184369d219a4c8de0e734c28c7913219639cb307118a29ce90e73647506c9da1b2728698e518231ce70a31dc394334a7186364698c92bc13e698e518e5e8f61382dc518b31863245a9ca344698729aa1ca6b81bc850811943683c8ab0de3a9da0ce25c428658e530c1c4730fe738420b527c3848716e3242dcd308f1bc3b4708769463247b1560e521428cd30d531c19ccd0d3192374559766181ecc50dd2ac2acd316616e5e9b2348304738b917e334728e60fe3649d06534c0f4bb0731aa2b4a90539b22a45a8e51a65185e8409ce394384890e24b828ce50ad39c7686c8cd1ca28ce90c115a3783d9a63c8508d917a32c388698bd23c568da0a71a2748cf0750da769223183046e9860c1394c705e8b7394cb06733c1967299a344698d50569ca6b86c84393a0de25c750d30e6334650e5254e10668ea2f45a8ad0250ea4e8408728cf2bc6591a18e17272881176329d21b218632ce51d21a230cbd1b4390c9186344658cf0bf14619a658bb16e708668d90bf3941ac608c331c3945a95e7486c87b10a2ec489ae1ca6d84b84e98e2d42ccbb39c344728428a739c5d88934c5d)
(br 46
(k 9 19 0x459be394668a91b228c3649d09313a1b824ccf04e224610e521428c498cf0e52ac6d0c119e1ce4b8d131c34c6c84487098234c678d919a458a910a1c239c970cf18231c528c20d922c39c649a61a620cc71b46f166608db1263a46890e2b46289f16e4e8810c916e368438931b62dc4f9721a23a42718606e0f42346d0e5184cf08716e214629121b6314708e92942fc648af12e36c6789f2cc6b0371da05a9ce1b92e1a61d24e85489d33c2445d8a93045987a0e52ac5c87291219a67839caf3046106b96e146508c31b4630970d91ce5583693a09c6186c8c3192528738cd0ca1862ac9933c3846589f1862ec679721721866791217e3442fc631ce21c4f9663046703712e1ca4385b99212e2d4e71a21022e45882716a6f86f8b91a23946993a17a3b45f8af1be16a4b8cf0b51be2a4651ae3946298213624c5f84994e1dc1384590e30c1a25c8cf2dc568da0a933c5389304e2bc33cb713e17e384538ed1bc34c9731c27c1d4870cd18cb31cc15e29c6099a1b42bc7492228c54824ce91ce384c70bf1523a44b8c90ee2f4739ca0ea1ac448c534c2845b8770de1ae648e73647b)
(k 9 16 0x688e51b23b45c8e107b3a42fc1225e8f64e8651ce2545693214630cb10c329432cdf176374991663645a8768f23a83a4cd1aa35c6193e15a2fc588768df17e3d8649ce498324e72342706f8e515e33c35c9f1ec1d23d8fe0e92dc20c748d93942fca71aa196364c71bc32c508599b23a8678578de1765e8cb06f364670751b22ac3646f1dc2d4668d91ba34415e748de37c930b42dc2dc671061fc03c6b0ee01e3786c8b10de0de7485097a142638579ba138448e10c13a4728c70728c91bc6d0932cc1dc339ba168638509da19a6f8e71ec5f8d20b73845d8d919a0b3384d51a235c29c4c89316e156478418de1dc1ec529161962849d37c1823b8af0ab16e338a70b327c2bc608de13a3247b3a419c304678de0de4f8528d517e35c648f613e1ec773943907485239c3a47387a0c10f4b50cd11e1ca3f8254cd2bc8d0d51821ec5c8a50ea3c83a4751c239c5b8c91862bc830cd1aa33c37c748cf1d45b85e972378728d91ce0f6749422fc63)))
(k 9 17 0xbb1e4650931c439c439461664f85b8389be2b4970d30439ce35c650da53839c971be12e5789f0bb1c24390615e05e2cc3a89d18a438748748e7304708b31b2538708c709337c970c70d13ac25c528b937c9f1cc1945c8bf14e284558ad16615e1cc5992a1ce30c688718ca21430cd30e32f4304b120c2ec5e8a71524d8ce1c635c33c7197e32c314758499ce13a33c5e9d2176719066c8b122c7193232422ca90d12443a4712542ac4987389317a419720d13042bce90f25382ece91d614e2dc6289738c8915a1a61566f8c10893a42dceb26c6f0bd1be3345284b8689ce31cb108938c17a4499e36421434c609121123c8748e322cc506d0ce1ce3c885052912459761821a22c4790e12841085084f8f221c310e11d22b4910ad17a3348929c304578d91a61c675839ceb2ec5493a14621c5585e9861d239c6393633c19c950c32243ac7393e2cc7517c31c4e88b0c728c36c38c8b09f31c369822a43a4af0e91ae36c718873342dc538e718e6c83142f1862a4eb02f0ea39cd31ec3a46485c8c5192718628e934c38c2ec719d2668608df19a38ccf0e935c38c3247b15633c659b217e176748e336c22432c5585e1d4549d61823ac6d8751d212e71871996324e71dc29c5f8709be3146486999a34434c6699e1821c230c6098e37c578b338c22c3985e982334548bb3a43145f8cf1be2b4d905a91a2dc6286899a2cceb0d909d3ac668c11be12a25cd336c6b)))))))))
(br 27
(br 42
(br 55
(k 9 22 0x30c5a9ca2a420cd51da20436c558cb31c39c659a20cb36cbd0c91726d8cb18232432ca319a192638eb3943b431ce71d63a4590eb2543946e8d71d63b46d9521ca0d425cc12f4374d11ac2d420cc738c1066585084a8d132c6717a21438c7699a1425a87195e19630c5583d8c31c620c5599a2fc4d8478dd1565486d8bd2d41ec5588317e30cc73942f4718c71da758a318426c0bc630e22844786b0cd1522bc770e50659ca0891608f1ac519b60c222c6d84a0659ca3348b0d623c390951da354478e331ccf0b70db2fc2dc5f9821ce3b4688e911a638739860e93acb90eb12a324cf14634c9d0671222142d89b0f225c3a4718971922a48b13a0ad152659a619a578a316a11e2e4748c91ba2ac2d4e318e7286a8e93acc51620d318e718c90bf18e38ce90c71d26a8729ae1aa32c718d73ac20c3e9ba1ba18e748eb1c66683b8950dd2a4458e50d727c5885898e738638e312e0e3274dd1d618e6a9b6498bb)
(br 51
(k 8 21 0x569c2354324588db38c34ce91da35c739522bc38c314e70cb1ce768710f6264568738649c63b4b705f9da6a8e103e95e194628e705e1c65f8538b933ce931c5a830c658330ed20c3d8631662ac4986885992633ce91847185b334358a71962645c8e91c630c32c3b8c623c5998e3343246184c88d18c5386b1665782dc7b11e27c718cb14e0f6618b30e31662fc748a72ac9d0511562344489f14e38c9b05c8cb274718c51da418618b70dd34c6292616620c5b89f0b71ec1dc658c61ce4d8ab08f24cb53ac5d8c1)
(br 59
(k 8 19 0x609821d4468d31466d8890699b6508739722b436c5298a1aa2b4d10ed0a509ce905991a11a138598ba38c648bd0bb204cf0cb1d20a53a45d0e223c39c658bb11234c599822b4224a321c3a4324ed0d51a2638748b33842cce30e918a6b8324e91c66782f88f19a698568cd18e3b4609ce3d8658d50649d639c769062a43143acd11da2a45d9d21ca304b914619e3b4628a71766986a8e91825983d869102194e32ac156748cb1c61d22a4cd1aa1aa3a42f0db1c63948f15a4985f8650873343a4718ed1f44a84b8ed3143547491a1d23ac7693a1d2178768c72f41f43d8329462546285d18218a658be1d63b47185299636c518e92bc2142e8668e33a4608cb33c568c61a61243d8698e71ca5186d8e20cd1964186292636c24c5f8cd1d636c5d9a66086590a2b49f)
(br 47
(k 8 14 0x1da2bccb18228c1123596e116678ba11620c22c790da558b105185792e3c8194a32143e9aa2bc588bd0b132c569160a52145e85b8c532c5690631832c890e50e12dc588ad1f41745b8ad1b4304568e21121742cc608b533c3ac7394e2c47927c1922b4419d63446e8608cb1aa7082ccb70af0b6678519b6728359ce46832ce30ad1867584f8578ad30ce50ed1ca6787282d18e314db0ab0ba739320eb2bc27c5699e758a316a1e4e51c60e331c5986093e7383044c9ce4a8569520e31aa7285389f1ae7587099e1aa6690a1ca3544a8c91222b4bd1763d85b85b8cb1562ec831320f632c558e71b62ec330c50e71ecd30ad1ce2f46e9860bd196768e11d62d45d8c60a5394a31d47588f1b6578bd1ce1243947b0ba1d63942d85c9ce2a45d8a12dc34c7106a91626c598bb2144c82ac830c62cc268bb30481)
(k 9 21 0xdd2fc7186a8ed26c176598f613e19a728ed0c539c8306d0e21ecd709f33c20c5f86d1766385d8c72bc39c638d11ba33c6d8b71561564f8608bb1463d8608dd0d539c9329c718d10c93b46b8db11a254c115a2f439c768d727c204cf1462a4578b51764b8648cd1ba36c708bd19e26c39c7097e15a1944d8cb3b4224328cf13a304a721c1622e4e519a3546b81984199a768518d31667083d82d19e0cc6d8408650f636c391122c4e323c33c2ec678ca2b428c7d0ad254194568953143340b82f1c219a394830833b40ca748ad0821f4bf21c38c209ae0449d2112658ad21c5587b07d0cf2bc8b0d524cc70cb1262844e86d95e2b41da4a99a1666783ac9d16224cbf2dc1262c45d97e2547188919e15a7685e8ed15e2fc831ae4b8768349ae2f45885e9c21462b4bf0ad38c1ba34c830a52245099616e304529664f82b4830d50a3384748db1ba508408bd15617a3a4c71f417e508ca1aa3746d8e924c1e4cb06e9ca31caf29c630eb0e11321d4db1da1b66e84699e1ca2ec678768e12f47b07291e374374b30c11d22b4c71760a136c5689933c870ad1d2304e704a9261ecd702d0639d23048718a1ce4897e16212632ca91422544d88d18e1aa2a4ed08b1da4e8ad05b196678608519ba3acbf07690624c638d31524796e1121ce7686d9362c46a86e84499e2e8d10c71d63682e8fa0e721c4985e1ce4686993a2b43b46e8cf2f43b4758db0cf1ec8f0cf1623b46d89118a5f92e0b533c368c10a1162244dd13a2b422c5d8e52f439ced0a11d232c498549ba638508db1ba17a3d8708cf30c568b123c2441687489d174bf29c1aa668a51761aa23c5c9ca1b63b44a8bd3ac3ac33ce522436c5e8669163b4dd0890d5324354c331c354b32bc6b)))))
(br 40
(br 55
(k 9 19 0xc91aa176758448d11aa294569d20d92ac5188b0ad2eced16213e0ca354c9122284568750d91d6388728489b22bc568be71867882156448593b42dc7d0a11ce4c85694a1265c8b10b717630c6997a1162acd50c70608f65b87192e15a3446c8a128c4f8508b915a458be1785e8cf02f06a2f42f459224118c50e919a5c82c82f2842dc398728951922a45e8cd22c578ca0d522c314911322f8ad32c0e22b42f0fa06a1c41704a82e02c6687322438c638b113e394688cf0cd2f44a8be6b86a8d90c93941ca699c61ca38cdd0e316227c5d9d61d63b4728951c66b87585d9da38cc323c34c6582b4389c613a648d322c1a24e8b10fe6186988b11e324bb0c514238c5b09d1ca33c3f9461761fc2849d18a5583a47385e1422c8ad0e91ba3e84124cbf0609b234c6b8dd0c50c1364699d218a3b46b9d604a1cc4e8c70fe304e306d14a0b47687d1b22b4192328992142fc610613042fc9d3942544f8a51b22645e8d70b7182768e33342745c89f0fe1c6498b139c830749b233c6b85a8d518a2dc6b89f3ac35c304cb142364ed05c8b534c628b139c2d42d47912a2ec7486c8d528c569c61ce1a6628408b93b4718d93349b)
(br 57
(k 9 21 0x3047286c8eb0e517a294e90d714a34c5e9ce1ce1ca5e9c63149f1d21f4508711722cc618c51364f8ba1b218a38c6a9821ae7286b8c31ce32cbd18e3684d8d71964684f8c91ae35439c718d730438c628c91aa2f46b9ca34c9d0590ce27c6486986538c728539ae1c6394b333c568728e717a3246a87294e32c6b8cf0ce26c7182dc9f34ccd0e918a344718bd1623546484d9ae1b25986189318a39c6788732cdf05902096e448a11ce21c628ad06994e2244b87f1941962f46505939c568c520c29c3047196e3e8558368d11525b8cf18e35c394870fe0e715a6c8e91a65389a7684384f9b2192678e30ed1022945586317a538728fe1ca3ac6f8d30a11ce7193a0e21823a49f136134508ad0e51ce3e87398e498b118a5f84f8c31da324324758ed1ca5b8ad1721862c4728d70bd27c27cb7344628728a119235c7b0e30e334c2b45b9ca1be1f4528c515a75926478748619b22ac5083d85e9d22ac650ab1b23e8618d51423a4718d12dc568328ad14a234cf07497a1f45086b99e2b40718a1b21ae27c618ad2f42b4cf0a13945882a16e284364ab0b70f65e8461520ab2244d8ad17e30c588b216e2ac679021a24f89a1023441646786293e30cd91522f45b05e9d6274718cf0cd3443c86c916428488cd1563a45f85b98633c568c532c5f)
(br 47
(k 9 19 0x1a63e96e2fc6526c658661362dc831167486a8ed1ae10227ce9224324768d52543b47284089f3a4a109b1623ac6587291611638c729d25c8ad05b1661d64d84d9d262834c5b0d71a62c48317628c3f8418b73a4d102d88309c1ae2d88327c459ba08113e2d8a30cb1fc294668b922ccf03ac9f16c4787f0e50eb0eb394851422c4448b917a0b227ccb20c2a44b89f28c3546f8951da38c639361120d24186a8d713e388698d91e42547f22cc303a87f32c348790ed2841e4d90748e32043449513e5784084f8f213e3e9a61ba1b2748ed22cab07f0e91da17a638d709514a679160cd14a45976196598b70cb1b25582947f1b2274568c5162578428ad16e15a6586e91a4186e85f9d228ca70b51122e41a86b92a314568d125c304668d31ba36420ce30b512e7585b8cb2149f18c1d213e5d8d116622c3147f0e929c7295e0b72bc690c30c53ac20ce30eb33c768d721437c22ce91da1a631869902186549421221d65c8830c513e698a72f47b)
(br 51
(k 8 18 0x3446e92622c19e4587b16e2eced08f0cf22c142498c615a3d9ae0b22244385b1560c32843ac891ce498198a123c328478d319a39c8b32c19a34c5b0eb2ac3a4910eb1d25294e0c632c364699160d121c3f88f30c1d63a45911e5597e2ac538d31ce35c7696e1042dc3d8ab1aa268bf06619412a4f8890cb1a23ac6c8fe21ccd0e20bf394748e71da2746691623cb30d51b21963b4df0cd3ac224e90b90b92f44a89339c37c758ed0b939cb70a71766b93606199635c8b14217a3b46f96e1726685c8cb18219a6f8669d211e768c2156176314e70e72dc5891a0bd3a4688d71da448508ed10e3242fcdd09d2e42644699a3ac528d739483)
(k 9 18 0xd71062b4658ab1461262c47684187d38c1b2499ae1b26596e33c5f8608ab1ba354738ad1da2dc6794e166152538df19e31c2c4628b9166134538ad09d1623e96e1be3345e8ed2547b0b117a0b92bc608792dc5585b8ed17a538c307933c5f936758c31ce344588bd09b35c6e86b8f60b30b4a70932fc33ccb0eb0e50ea35c5e97216e4086993a4184d9564f8658b11ba33c648d51da0d127c678ed0ed254a70c12fc304304ed1be39c9b21c0dd15e728eb1ae244568b12dc16a769420d21b43d87d1ba2ace323c1362cccd18e35c688609c63ac6f8578c13b49706c8cd22c4e8178b33042f4768dd0c1314830769862ec5187688b15a2844a9960cd304b321c698df06f8c120c7698e35c10e3a4669962b43a4768d3182418b10ad1062c47487f38c5186a8ed2cc22c419ae5b8718df17a33c194628cf15a284bf0a1046768678ad1ce6b8668ed17e4192e08d1723b43285e1ae0df2e4bd1da2944690611a2544585910e1941947f32c1fc498cd1c65995e12a1723ac588bd0bc38c668b7196374b30a517a1ba30c529661182082f1c62ccd70a315a32c2b4592fc1241fcb91b23145886b9c61823447585a1d637c6993a2ac8327c2d4698ab17e3743b4411ce0ad3646090e1061321c44a8cb15a578d33343a4638ed0d318e718749ba3e8a502905e104d729c63)))))
(br 38
(br 59
(k 9 23 0x2cc4c8c919e3a43a85d0d20d8679ce19239c39c5912a1925c88915a314748d109c1d6529d23245a8c11ae4c86a8c9234264db1621920fe748ed1a43a87692a0a51743a46b91a192348752e4568588e90da628599020cf294639a21361ac648b31062c4409ce1986785c90236c448448b60e72045d0da1b6348678520c9354950db1aa13a748d62b4870408b63a434c9d0cf26c34ca31061da248518d323c28c6f8d116626cb90c11a61be688e91623847327c35c768d50d50d529cd11b61aa33c6d9821021a4519c21ae36c628e71da4c85197218a36c768e114e2ec548759a2748198cd1ca1ca2e8a719e3b41248708a649560e13a4334c90e9244588711021d214864872182248488b10d2156648660e731c728cd1be598748eb0cd3b43a4649c2448768e90c139c990af1be3ac729460e226428c6910225c33c47922304d30b51a23b4738d51be324b91ec3543f8c119a19a748ad05c9d219a7393e0d53ac8f0970da1b66097e08d34c548c513267834ccd37c93)
(br 57
(k 9 17 0x1562c42c4c31ce15a3a45b8360d339c749221c226c358cb1aa23c0f18a0f216a1e41b37c4d8ea20c598e10e127c2ccb71623241d66885e97e314810e71be3ac870b41025e8ed1aa1da3146a93606d0be0d9c211a648b10e71c23a8f624c4f9ae2fc24c8f10611e4a85e9021ce5285588732439c638591a6344589961ce11e658c517e5b84f81b0c51ec619da3486289f0c11d232c6a98617a2fc5889f2dc3146a89f2046783548112a1b26789f2343542fce91be1aa2c4eb18a498728679962fc25c679be16e6984f8c53a47590e0cf3842cc5c8c937c758679d23147b0e40eb1a64796e1da558b317a3143247289f33c7485e86f9aa32c748c51d41b27685f9ca4582d8651060911946709f34c4b99a2286792a758ad0eb26c4984a9ae14a25c6794e11625c559963b41da3446719e2dc4f96613e18632cbd1a22cc2518a0cf394708c70a13b4758638cb14e749520c91a2558b10688e717c7b0e71da37c9f1f4284748a515a1ae4f8b90e91623846b9863147386f8c11ca498708eb33cbf17428c4b89b10635c35c4d93e0f627c7594e2b41ca3acd71b23247f0890a734c658971ae6683689710632c5c8c714e354324eb37c34c658a1162324608e914a3147597e1b21a66f8649ca1b232c589ae4786f85d1622946989f09f23427c7b0d32042c4768c513e608be19217a6086b1a21ae758cb33c33)
(br 53
(k 8 16 0x578668d31ca5986507286a35c39c369963a4b906d274384738f62dc6187f0811b65786a1c2174bf19a3b4eb06d17e2bcd50e10d7364364ed0c91721ece50d715a2d4768c53ac8f08f0a121c5885793208a468728af19a34c8108f1c23d85d33c1ec4b86d1661ce2fc568b519a3b4eb075126234659aa0ba334578d333c190c31aa2fc3a4c508f32c3a4d70ad1d2708728c539c186478af17e6d83288f1022e4ed05c9ae6794a1061ec344b709734c2dcb31720e50cc3d9d21ca2e4469b60db2bc5f926132344408ed1626798216e3043a47093a1b43847d0e92342bcd507b1ce5e84b99a0ca354738d13b45683486b91a30c708ad23c1a6344930cb1c2438db2fc1ec388d133cc7)
(br 51
(k 8 18 0x1a21b63446914e18e2743488f1822e46a916132558539922c43b4738528893a461996192052458792cc991d634c5d8b311a3a4678db0752dc5786784a996438598c910e5585091e1921aa598d7162498b61d604e3ac5b8ed17a438758b71ae4685c8d516e2ac758ea0b31924e8618b31943945989f2ac32cb91a63045d06c8d73947683696e2293613218616a394ab1a439c8d07391a224728d51d6498658659da2ec334df1ce3ac23c768cd3948720c17236c6919e2642d4758a12f4284d50689666483ac5c97a3542f4b31323245f1621ca30c234588c937c7593619e3a4334d11d6538738d514234c678b93b47b)
(k 9 16 0x598b925c2accb18634c1ae558b11964f8598e91d635c6d8c91863f85484f8722f4688758e11a240831cc11d22c435c758f23a8738ed0c33ac688d209d32c3086093e2343320c1825584195e34c4f976768e716e2ac6783a93e0e44c84f91a36c3ac768d51ce4085b8eb08d33c6d8bd1a617a768e70cc9b05b8748eb0cc1691a0c736c5b8ab1aa3a8758ba13e1644a8bd17634946027156738ed09f162234e906936c1743f86930c8b06c98a0ca39cbd0fe13e5386289f33c2f4ed09f36c0e47084f9062c4648bd3441c25185e8c21a24898e0fe2f46985799e11a324d10c936cb30589d23842cce71da36c8b0cd13e3a437c748662c434cbb15a11a34c639b61be38463906408f604199a5786a96e0ba0cd20c8708f1662ac2cccf106408ca09f0664083910a2f830c97106027334930cf20424c8f13e3881c85f9021141262045b9d636c7093a21c6d02706885a468558ba1aa3b4748d117a2c4330ed1ca1c25b8d1156106354e92041744088a3e85a82293e2dc2ac354eb1d23042ccd724c0eb2dc8f0eb17c8d0d91aa33c23ce50d52bc6990208a3944089f0da2f48708716e2e8f20609562049f0c51aa1b2558b70d31ca619361824b86a8d724c3446b8d51b20f2768e908d3ac831d423c588d519233c5e8618cf29c3ac408e919e36c5e89f17c33c4789f14e2f4e106495e244668b916215e34c991c27684887686632434ccd08d2dcb31ec5b)))))
(br 36
(br 49
(k 9 22 0x9318a20c3b4911b63541e86d87714224c5e92e11a1ec5b8ad2ecd30c23644286d0fe0ab1d26c8e712e0cf36c628d517e698658e71b4428628931064885f8db1465a8f22a438c6a8b90e732c6e8c914236c558d3274254448711c61942b46588716e1c63f8461da31c568b713e1ce3f8dd20c1aa3b42e4cf1bc6b8678ed1ce3f86a92e2dc6b0cb0cb34c6c8bd1ce538698d91b63742d4639ce18a20ce917c3246c8d51b635c2b4e30ad39c6e97e458748628cb27c3545b82e88121c629da0b13b46d0e923424c6a88d0d31aa4e8738da378ad07494e344dd0c30e939c648b9102126528fe0de25c6c871926679820ee182378bf13e3b45b8d30d30b71b45e8bf1ba2b47692e11a2dc678dd15a2f4768bf2d424c5289f15a2645486d31c39c5b8c519e18a468dd15a3b45e8bf1fceb0618ed18a2dc6892e26412a308ad0ca234eb16a364638851221cc5487f1a66682c4e71da3a4698a51c61922643a8d71aa234528ad17a2ac768dd0ad38c589d61d22942844f8953344b87199e12e5c8cb11a05a2c4568dd1da75982364af)
(br 47
(k 8 16 0x36c3749f1ce33c568748cf0e42ac7384e2dc2b44f87587d18a2f4e91620f2294c308d17a30c589ce1a63446c8bb112314539562dc5d3ac708bf0bf304568d518a3443a4509561d27382b41b36c5b9021b616239c5d0e7234204374619d636c2d0ab0e44f932027036374830769064f8608d313a558d11b60c33b4214e722c30c6b16e34835c8b0c51b22dc3a4cf2042246c89d1b42ac398a31161b4c70810d51ac22ccf07d3b428cd916428c6c8c30d622cbd1522c41b24589f15e2acd10608c315a3a48b1a65d8de04f95e758679b22ec364749161926082ec4a9821e89d0d9176698738e914e3ac6d96a1b63a4588bb1ae1a45e8d931c304698853347b)
(br 55
(k 9 16 0x17a3ac548a302a1da31ca11762143445886b93e5784186b15e6583b4c10992bc518bb1dc24c428bd15e4e8c511a334708699d2658618d319a5e8314d324c1aa608d33ac1366a84d96a2dc6286294a334d90e11da508548c70fe24c5d8cf09d314204ed1620ee3a9ce0e93544b87516e39c5295e2c8b10d63b46c8609763b81ccbd176138608b113a3685887738c09c5d98e0d33ac768608d31dc5788a0d910630cc10bb112698b21921823846b0a11821866c85e0d63845e8cf1043247189917e5d9161ce548ca1a226c2a438c9f18e3e86398a0fa0bc359722b433c304bb0eb24c3042f162274a10991820a46e8638b51ce6486284132c770cb10e1963b4c70cb21426ca516e0da1acd72241c63b44505d94638c4d8ab1dc2fc678c522c548ca0c718a39c579962f41acc91623841da738a518a5f8658b11922bc668ee1ce384649362dc5917407423c350cd1ae0d4b915a0e71aca10e91ce3b4830358c73a4718ed1f418e748c10bf39c718e206a19a31cb90b9314304a115a16a314698ee23c304738e31c4364718ed1f42f0ed1a63746c85d8353843b4588c539c4105d8ee38c138c70609c634c450bd1762fc2ac619c6458a919469)
(k 9 19 0x1f42f4dd1d434c7688a0d432c9515a11a3747583f8951a25798a1a224c5896a07f19a2fc931ba1262cc9f04e0c7166748930821984599e182374638ed19a33c3a4678d12bc698f60bf18a748688a7374374e70c93b4659562e859836c6910e458608f61c64989b0dd20c6d1da36c738b319e6089115228c4e8bf05589b274688e131c3ac748cf1b61da648599ba1da36c689562fcaf176308308bf1b234c374e9069176768e31aa11a6d8cf07b3842ec6d1c43b41021985d39c2ac270198ba7483b48b33c6d8748e70e91f42ec6393615a759260e32e45387592618a2e8ed1b64f8b217a1d2384719560c11562e9ce05e1d64a8738ed2f43b4a721c2acdb0d91a639c708cd1ba3a4548608d32f47b0668f622c1923d936678ca19e2f4758618ad1b6066738ea1d63b4568c51a20fe618e911415e4986699e4083e8d11d22fc4985787692e3246999e2b42746998a2e84e8c10933ac73823cc10ee5a87389320c5f8c218219a578eb176196344708ba182418639a64386186a8c31d45886a8db1b2172738e9112384870ed1d233c628629862e86d8e31ce4c831ce919e3842e4db0c139c28cd31ec650871ce2f4568c50c135c638708eb23c304cd0eb1821867186d9c2578d22dc6b04a8bd0fa2b43a83a8ed14e33c588c51742f4658a11943b4568d2334d30d30e320431c4506997a2dc5d0e91da38c5e8b71942dc69152458b10f25a82c94a2546287f15a234374750ed19e4487386d97a2fc7d0a71622246287f1c43b4568cf0fe21c5b8d61ae1ae33c589d61f4768bf18a2e8348749261b65083e97a18a3b4e71b417a142738d71fc2f4870b33b429ccf0a123c5b86d8d727c5f8c21da33c3a4539420d225c6997a2dc6530473))))
(br 34
(br 49
(k 9 19 0x38c5c8bb19630c2e46388d08530ceb0a7344284d51621c6354418dd184568558991220fa2446993a0c12ac6908931c304758c7184304348752e43c8ee1d22cc718eb0ed1b225cd50ed17a364c71c42e4688b30439aa388a707d10e1fc4f91216e1bc4489f0d51c63e9421562749515a19616e1f4659aa16e638599722b4830b312e3ac678578ed19e608710c11da33c7b15a3b84616638c6b81706096e1aa1844e9ba3b412e2bc9d1aa648d61121e46c86129c2cc508c115a29c29c8908c3ac7192a0b93a42e8649461c6338558db1d64c8b115a3b8598729aa3040b46a99e1c6354dd1d61ba2fc598e60ee2fc598c12e4710b71b235c768dd0ce1ec758710639122e4729aa264569060e85c8c9182758c2182448d31b21d66d8309ba0bf3ac710d20d629c3b8309062fc1bc713941c42945f8ab1063086938c394688dd19636c20c659d62cc5f8649aa3c86a1da3a46d8c108933c17e33c76956758669661d6638588a316632c558b71825c8758c317e394658cf1b634c9d06d0b91a62ac37912172224790449562447d0b119220c713542f0ed1aa32c1b231ced33c688d307311a32cdb0c735c2fc648830c71ac33ccb0cd2f45983c9a62c4eb0890a72841aa539062d433c7911a0e62e46a8de2c45e9ca208688d31b2192678768cb1666d8234619962b4628b110615e6a86597e2cc769d61d6294608cf0cf224599ca0b13b44a8c519e2fc569c62c8324618c50bf32c1bcb93946e87299e34c6d85e8638cf32c648d51621aa2b4629062cceb07f19e2cc658358cb2dc5f85f8832bc31c5e8cf1763b9d212e1fc6a86d13a2f42fc5e96e2b46e8cf38c65)
(br 45
(k 9 20 0x3543a49b11236c6b86494e2cc24cbf16218a3a44484d9421a4284c31622b43a43c8611862242bc5f8dd2845883a0c93746087d15a224679a21662c4b90b70bf2843a4648611d6498ad16216e5c8c302c6b0588ab17a3a4750769d228c6994202e074cd1dc2acd10f62cc6d8b11f4678658d71da2cc4f89b1065c83598a1da2fc6789f284568618ed0d64a84f84f8ea4485b86b0d32845588923c182508c515a19a284e91a22245c8408ab1d47708c374628c919617e374d90e5344698d51ae0c26f80c8790b91ac1d49d0692845883a9127586a0769b22f4598f633c34c438a316e508438bd2e4354678df0c93b46e9561ca0d66f8ed30c08c2648f0548f2658b10c329cdb1941da364588db09b2acb706a8d32dc8f0db18218236c3335c2e43c8b1192224cf17a264598578c11a61867284c8d636c264bb0dd13e498b10a533c6c99a0ee1ec364b73143546c8dd18612a374419d61b234c418c33b4a110418224c6186095619e5b8ad3946c8378cf1b22bcd51a610a15e6a8c717e2d45e8cd15a7583a8418b33345f86095e2dce90cd081394578d337c59)
(br 50
(k 8 14 0x5f88f15e0d4718b30e31664e8eb09b0f65e8cb09b1da0e4588758ed284284459c60e528ccb07291e2fc658d2146578de19630c3947684e9d61d6578de2ac374768d20d23d85e8cd364830519da1da2c4648578bb18234cbd1bc1fc718ab18e2ece90d31be438199b617a1b2324ed1b63a47b0991d238c6c8d31d6678ee10e2246e8ad1421da5c8c50b717632c408c13a434c668a533c32c648cf1c62c46087694234c6f0d90d91923345c97637439476946182748678e92cc7b0a109d1ca3086595234c348d90ed22c58986358870d629c678a31123ac1d45396e2c43f9b213617e26c678e23ac6984d9b61d630c699822c4bd0678e93645e8b10d921c770c316e36c30c8713216e678c50d91da1fce932c73)
(br 44
(k 8 15 0x3a45086d97a4d8691621d2648499aa1162aced07594618a499961aa13a528c71d64199232c3b4d11c6718c71d62ace90e524c1bc350e31266283e893156314379b613223c5193e0c122c558cd33c568ee1c628c69833ceb1da5b82645299e198ad0b7066628758ed0cb31434c5199e378348af19e6885886f196748698699d236434c4b8b918a7592609d3ac5d8d918e2143f8638d922c699863586f8d30ab2bc24c4c9360f215620c9d19a1865a9d61b23b44f9721d66385c9aa0c3394768669d21da5094a1b624c3c8ab13e598284cd18618655866916678c119c2ac3343d0ed0667581e87d1363ac6297e05e23c5f89b1bc3ac2dc749961dc6286997a418768e31d64b834c930cf3646186c97e17e4286097a186658c51e4182758e90d23b412a7197a2141d4d91b65a832c9916e15a4988317e1bc2b46932473)
(k 9 16 0x7698234425cc7099162344cf0cd3ac22c6993a1da2c4679020661ec679c60665c84086d0df1a64e8a50931d22e4c10699726784e8a112e3043a4811a675822c3d3740f4698a112e7184589717e142438c30a12dcc71ac1be3ac6993a1822bc6598e2e4668768d7192558de0b102c3444a8a105c5689b0c70742842c4b91563e80e46b0bc274508c71022d4378b910424c568b913e1ae2e4cf1dc6703b871374748d10cd16e5c8c515a254126558bd1da3e826c6f11a1b26484697e2d4334688d31be1987592e192394569ba208e616e0e52dc718ed20c6787194a1ca19220c5095e29c6399a1b6314678dd1d61ba2b4629d219a688669be19a324ed1dc166419a238c648d71b61a8768e325420c33ca115635c284e510418a7486892620c598ee17626c418e210619a6f8609da294718d63385589b0cd0ed1d2198c91dc38c6a9061ec294234cd1c620c6b1fc5f84984989b394718558619261ca4d8af18e3b4c10569ca418728c90c93ac7491a1d238c618bb0e91c6498831460b8668e31be1e46086098e128224e30bf3541accf1ba1363b45f95615e408fe13612632477071936479b6378678d11d238c768db18a3545f8a90718e924c3b86697a0b3334cb15217a638ce0b732c5f8718eb24c3b93a0822e4528ab0ee2fcc11cc61)))))
(br 32
(br 47
(br 46
(k 6 11 0x6c8cf196324304cd1ba1ca688d31ae15e1a65e8a110a15e10a5f94613a234cb3842fc618588cb1cc648b31a6738578b715a28c698c10b11fceb)
(k 9 18 0x698a32dc568d10f616e6d8e70769064f8699560c51bc204ab0a315627c619320ed1c2448ab1b23143f86b1a45e8e1214478cd14a234328990429da1ca6e9462b47b0639061c23985d8d31b22545e8f639c1c2399b61761cc6f0738e6558578bd13e618ea108358ab1360e722c6913e0d22ac990751565182dc732042041dc5786127c2f46b9ce0ea374ab20c196448610c9132358ab0e71da3a82146b3146f0351c43c9ae1bc2f46511a1ba35ca10bd1ac3ac5e91e18634cc5046982598518d31b23a86c86e9761d6539563d84e0c127c6e8e71aa2b46184d8c30833646996e33c1cc3481a63a93e4184e1562dc8d0708e62ec1a48b1321b24d86b0ed06d304344708cb394638d920c6f0379aa1065b8ab15a4084483c8c1122698b10329a62ec618b12a43486193213a1dcc90b72e4194668bd15a6c86b9661a631c6c88120c7b06cbf07a3b432ccd0eb2745e8cf0f61b4108710af03a33c7689d0d90f4384758d91d43946528c3b4368cd0d3274758698a72ac2ec368ca1626798215e2ac538538da0f63f86d8e725cd503d1ce1221b6408892f427cd91da16a5f8cf0cb1024e96e2b4630990dd27c384b719e1ca2143ac6d95e15e3c8509a6468374619ca35c5285b90a4e8ad0cd0ed36431c538b13ac468e12543ac6c8670813941862b4e51bc374c10b7196468da18e3843b4cd06935c314d308d3541bc3487f36c6c87a06314213a5e8cf18a728628378c22c4538813841fc408b13b4650579da38455829cab196758688dd0c1384bb06e9822b4659ae15a3146e86e8cb27cd309f0952bc428d917a6183844795e32c5e9b63a8661ca30c31cdd0c31b26485699a0ca1b4668d932c3943699e0dd1b4d11a61963646e9aa1ca6b8678dd18a11e2dcbd16a162204548da19e528698e52741dc508bd254e108d17a274304628da1825a8ad3ac39))
(br 45
(k 7 14 0x6a8d71ba30c364589be18635c5e8cf3ac1766c8cf08726c55867986769421ca26c658a70d2204174628408c518cbf0330ba364318758726b86e9da2f42ac4a87b0c21d61c9aa2c4b708131c4091a15e1283d17a0363ac204b717a3283d8468d21bc350a71da31c728891f4364a505c9ca428638ba2b436c758e717a1666b8bf24ccd)
(br 48
(k 8 23 0xeb1e42bc9b1aa1aa658c70933045f8608af1be4186184d8b520c5f9ca2f4508cb1ce1bc438b71261d6538bf3042ccdf19e244548c719a1be21c7685b8c523c3ac9f19e2fc9d1cc3b4628db19a344304304e11ba3b46f1521e426ce51661ca3d8fe1a22f44f8598d21ae498548f61263a80487681e378618cb12635c598bf09c1cc3245c8b326c39c930a913e31ca11743947085588332c1ec399da2cc5f86633813a6f8eb2f4768e50593441125b867942368498690b230c5198e17630c1185d94224ca90cd2cc6b0418a31362ac5d94219e2fc658c71be36c330ab1ca1ca598739262bc6099a09b2e44c87392618e518ea3b820cc70f60bd39c708e527429c3d9560665986399e0f61bc5e85e95e31c589d61061ae5b97210e234568a513a284679aa2fc63)
(k 9 20 0x2f44c86886d95639c628ea17a3b4478bf1922ac628d214e2fc678ed20413e708c91721aa688c519636c678e70e724c770270752dc5886194a04e4c83a8b70b7204568721d61d4649261ce33c314b723436c5b8c90c930c690c319e16e758ed0cc6b05f9561d63646a9262c45289f09326424c4f8b7156408ce1561b23846d89317a478d50461422b4364e11b62e46286a95e1b6498bd26c354608ee11217a4b8cf0ed1be3948f07f1da5c85d8a3126638678bd162758d50e51da2b4668d52accb0bb18e3845e89316218e3b46f8ea4183f8b119e156458c52fc23c528498d3304448810cd33c7583f8a51226a8c71ac6f0bb07f3042f424cc117e3985387286a2fc8b0cf1da29c4f8bf1e4488970950bd14a1a8bf19c1d4df0670a124c468910c5274d50cb0cb3442bcdf09736c2fce72642fc3b85f94a3845886b14e2cc6a94619619e768488c53541da4494e5b8ad18c1162ec4b8b91d631c116639461c22fcab1bc1dc1dca314e4383b8df1ce35c930b10ca3242ac768609d6378fe16a2ac5f8b3192156488a91b2304698598ab2ec2a4698eb26c1c239c538ca2044e85f966458ce1ae2e46e8d314a3041386b92e2cc1bc618931666385c8870de1a65b9d60662cc3ac9320431c1b49711628c4299e06a2e46e8a50d3304598ca3586e8c51da33c374708ed2dc738a70b735c568b306d0d3274c104998239c648ee3d84e9c272902344618cf19232c3946993a2cc350c31663683949d19e4487294a1c21fc6786d3046b8688bf1da19e658d70ee2ccab05f9da17e728e71922cc7098e0b7384b918c32c2cc284678c331c6b05e0b717e27c390ee06cd90ed1ba35c658df1663447394e1ce3843585397a1a26589b1d4628b10549ca3f821c538cf12e35c738c53845693a182364688dd09b1ae304eb09d37c931cc5d))))
(br 30
(br 45
(k 8 22 0xa10ed1ce688e91721d23245c8d51a2308710b9132658b107136c7093a1b4428911a605b9c61d2528b30cf35433c4f9561da4486d9ba698a31ae2744b9521da374688e11c639c74839c769a63146e89919e2fc2ccd51260683b4d30d304439c210e71c4658e11a22c4671b65a8204d50e718e314e91962b412a6996e15a4088f1aa36c718c90890e45c8b114216413e204d32643a4712ec488730343443446b0813b4628b10d129c5989517a24c224cf1c6578673340750e44486a89911a174bb0fa0b30ee254bb1c42cc690890fa2c9a61aa409b210e39c678d70871063b8b30cf17c2046d8ed1a22cc5e8951c6578bf09b12a2844696e0653b48f0e91ce204344cd12a33c4993e1da39ca70bf0b220c6d8509d2324568b10a735c3a47093e1c24a98e0ea3544a88714a314738b71ae6c830c8711e1da39ca709b11e29cd70e333c314bf0a12dc3b4738e119e35c9f1ccc1)
(k 9 22 0x33c6332c768458c71c6204bf0e717a2bc5486729c59835cdf0328c61bce31ce2cc950658ed1ce3a46505e4d83847182f0c53b4631ae12631c7308b0c65f8368c126c598e20ce1c64984089f1523d8749161d24386c8fe2cc890ab1821c63a49913a3446986c8429a231c5e8952bc3044d87319c304698a33142ac6886893e5f8b30e11a61a6738699d21ce5d8cd22c1c2314559a635c32c4d8b337c6c9522f8748508cd22c5985c8c91d24d8598c22043a47695609337c748ad2ec35c558459ba294738cd17e34cc109517638c678668c2152109963b82f46c85b8da708578d337c094458671667182dc4395e7686e86f16e10222ce110e2cc6797e18234ce90710d2184c50d308b0bf34c6513a5485b8cf1963746f9263587724c5b8d319630c5d8af0d30e62bcab1660931e4579460772845b93615e1e46992e03b9822bc559c60d27691e0e91dc349063b8a71ce27c5f8b712e274518a905b9821a4b515e334698349064586985b8c31562c43906615636c5b8d21020cc3493e0ab0d2718648db37c9309b1c234c7491a0ab34c608cd0b31266f8ba3381266f8ce39c4589d15e3643b8fe1ce15627c5287211a198618344e91663649f0e109c1cc5996e1d239cab1622e8558b30c322c274a31a45f0cf1860e31be34cb71d239c31c3f88f30c690bd0b93246a8d91b639c931621ce30c39c9329436c39c931d22dc6a8cf11e46836cb712639c58902358264ed18a18e204168499326f8658c1162738368c108331c294810cb1cce90cf17213e22cc1384126678618cb1624486d0b7304bd0cf1be478678bf18e334ab1bc39c398738ed2e43b4739561b237ce304e8770d4468910fa20cc70ab1ce3b434c459c63544e8c708b1cc5f0cf0992ac31c3509c1a66f87196e28c568d125c5986c86a8ad1be718359da528418991aa24c4087d0ee162324730612bc27c9d0931e4c118c59))
(k 9 18 0x662ac6189f13a0c732c508af26c354719460cf38c910579d238c970e91b23944a8ad0e92ac6191618219a1ca5795636c3a493093314334528c51d64f8ad1dc1d23e8ad12a27c678b71fc26c6d83f98616e33c4f8db15a394ab1761561f432ccf15a2dc14a748cf2348b05c91a29439471866498748c516e2c48319c2f4194db0a10d32f46f86599a5b8ad0cb17e34c5284691e678718c730c23c628af15a17e294cf24c6b0db1563492a33c2545b93a2b43a4618ad10a5283ac569022d44a88527c2143ac9d0b71be3549515a498618b5182368408b11b62ac650850db254568652642c42c4cf19236c2b43b9d2468578ad1be1be5b89f0b713e74827cc333424cdb1d45b05a9d21d62d4cf1963245586f8d336c6a8558db17a3e8598bf1b632c6a9861a61a66f8719b6394950991561aa618cf1941aa1d45e97223c5083a9960ba5996e314730df12a17c3f86d95e2fc3545e88519624ccf0429d638c9f06b08513a354b31061264a8679961b65096e10a13a758c90ca628ad0d51b6324214569c63ac7d18c3846c86099a1122bcdf0b51b6688638b905c96e368ad15612a608569127287288d0e51d45f87707525c2bc648c331c364c50b92d4e90c10ca1dc4e89718e314eb0af0cf0e23249b17e17e2c44a8cb20c478933546f))))))))
(br 45
(br 23
(br 32
(k 9 19 0x4f89903e9aa25c930672ac1e4b70598e92c416e37cb10843b48117a09517c3546b895334c90748e7334699323d93228c648d91a6156156768d9084478769421aa31c548a50ee678608d3024294408c93a41a63642131431c3b88f17e12a6587491a06d34cc90d90f25288103c5e8de00f0de638628748de2ac618b519c3a45e92e1566a85e8b312a27c619ae18e3546b8498ed1f435c5f92a1ae4f81217a314b704f9ae1b24a82cc893543ac850d92945a8c506c690d509f0ee638509ae2d41f4671ce314284a70c71ae2d4528c51ce07807026942254648cb14e102768399a60a7224d53343ac2105f9022e46a83c9da16a3487594a2f4b718c14e2d4619d634c354d10eb36c6b86c86c94234c33cc70c31b61aa3199a0f66b8608cd2dced0758c316a3382a95e34c34c6d37c3905b84d15a14e2cc5f079182668304b71b43e9d616e2042ac679aa35c35cc70d72e45a9da16a32c4f8cf0cf334e70568950a1224658b519c699be28829c5985c8922dce71b61ba698d90a116e0c3154c737c334628618cd31c2fce71422dce90a119a2dc2dcd31661f4618b53ac5d)
(br 36
(k 9 19 0x16424cc70e31963645b8e71aa4084083e9c6188758ed27c5e8354658d7304a90c313236c6a86390a18e4a86a94a2d46280785a92a30c5e8619666b84c8b51864b8b71a41da3a836c752ac15a3547524c33c5686e9564086e8811d64f88d0d70a329c7b16e0ed34c668d71b210a7585c9c63784211e14a0e62945c8de638668eb25c1bc324a912a2f4599ce2dc1644a87593e539ce3b4588850ea2044a8bd14a3145a86094e2dc7b0ed12e12e3a8a716e1da3745f8e31bc210e31d23ac618d517a254528b518a3483619e2d4638cd0c734c31cd91b635c3b46b8c5099194528bd16a1d4569d618e1dc688bd15220424c6192a2b4e316e1c8558c70ed1022f46f0ed1d64a8ad06f3440c4cf07f11e152378ab39c1da518c10ed25c738f60ed28c678ad24c5b86a8bd19e3146c93e288758cf18a0de26cc71ba1d64f87495e12e5a86787593e2d43e8c51a20fa6d87b0eb2ac770d31b22ac4f94e0d31dc24cc70fa3446d8bd1021a64a9ce2dc5d)
(br 38
(k 9 18 0x9f1262ac3e8b71321c62642dce11da10a29c729923145e83b89f18a528518a71ca2b42acb718a108f60cf12e2dc108f6468b528ce10a33b4344bf0951c6628f636c15e3d99e0b2618528911025b85b8db0a738c8d0e10c33ac6d9321aa284354ed1ca1025b93e1a61b62c4eb24c390698e30973546784b9022e47b0d51ca4f8728ed1aa3ac718698669aa3d96e07d39428ced1d655816e3d8be2ac3043d92e2bc4d8548ce1d64189f0e2618638eb1c6498a21c6394394cd15e1ca2bcb705e9d6394678af18e33834cb70f614a678ee1d63a4678e516a2f45b8c50fa4b86c8e529c2849f174126668ad19e31c5f87f0498c7334670698c11aa35ccd07431caf11e27c23c728e11da29c6d8579aa162384619ae508354a11222047584a986106204af0fa5b8c618e156394770770ce678768e319e2d4638eb1ca4b83945a9aa35c354c72bc30c768670e2264428ad1fc2b4a70a11a22446386b9563ac4d8b11025b8638ed0c7394394d327c75)
(br 26
(k 9 18 0x6585f9c63b4690c519232c678d519a0d230c5f89b394688d30b117e7187208d39c668e105789d1ec4488d18e618234b70ab254568cf07910a3785593e2f8718e71ae16e5985389516e25ced1ca3445e8fa1921ca6a8379c624c768cb0b317a5c8378ad31c690c70ed254548bd0c32cc4f9360b21aa4f8950c65283044789d2cc67895152488a20af126244df15655922628ad1ce26c528cf09b24c17c9f0d31865b8a20510f62e4559da3743d0c91721da3d8930b91565b8391a42ec61839c5134c2f4d91bc1d41e82899a3182a1c60e220c528598fa0d62243e9862880f4718fa30c1c8190d1142398c60a50e31f4510a50f46f0e71ae3b41e8289c62cc2dc6f8d92c4144728b20e47b0ed0a22441c8d90e2164750ed12a374528b518a07a6a8970bd39438c6e8df13e2c8391a41b0c706996e29c638cf38c24c489ba07a1ec5b9c20e2738539ca1c238c728722e8378c31a22ac678a50d324c27c3884f8b91bc38c7392633c1c4379861da31c4489f0f2558a20972c45581c8ed1aa498bd0512941449f0559da38c9906c09f39c718a21bc708dd2343b45b8ab0c517a378588c51660d86393e348498599ba344274c30e339c2cc5c96e1522244e87133c2849f1743b43b4cd14213e23c3b9c217e23c3b85a9622bc5d9c60b26e85f84499e2d4e518c55)
(br 30
(k 9 21 0x6a89514a2d4628bf05097e3345198e142334670c70bf1da2f86712e2f425ccd1bc3344b8b513e3141126588f15a6385a9aa3486a8639d233c5989f12a1aa518ea03b8c6234408cf0a31bc568768f6668748c11aa2ac4c87b17c1da3889f0d61da2ac7b10a1da3a4990c728c7505430c2ac318931f424c6192a08f18ccf0a10ea4f8348748e11f418c951ec3a4638990e91d633866996196698c11bc090d51d2528c918c5e8c31b61864c8719560c71d49f0631d233c810578a738c758ed24c19e28c630813a48d0719021cc6b8569921c6498758cd2941cced0af17e3ac911ec354328970ce314568d20a738c3a8718e61ae1d48d07b324758698c11d6668de0d832c6a8d733c6d838cc52fc6685f8c10ed18635cd50d6334650cb182378768db15e5186c8c71a63ac6a86a8a114a5f93e1b234c6a92a2b4390bf19e1c65384a95e0fe5a89f0e11d22d47192e10624c448630a127c2546f15a0e1284710e1194c70bd18e33c468ad0dd27c771743041acd50ed1d63386792e1121c4508b931c24c688cf35c35c354eb27c35c6a8e31864a8ad0c11c631c558679aa2646598a28815e718b919e19434c6d1d6318dd06331c204698b91aa31cd106312a608b30c51b6364578d30af1a66394a17e3446d86b8af0d636ce323cb7)
(k 8 16 0x324628d70c31766a8cb0c51c22accd07533c15e6f8d70fa68835c6a9be6983a8bd15a27429c8d0ba1663e9ca1a630c598628c733430c7539c2dc688408b11f4628628a12fc17ccf15a7184f83696e0da38c6a8ed2546784487292a1c4c50c316e334150cd0a1294850768a72242f8528b920c2f4518e219a3947692a3a8538d620cd115624c6186a8519c21866f8e32843943547093e19e769121c23b47287699a1261bc4f9625c84c8449961946f8d511e304c50e519a12630ce30a1102244449be1967692a2a8ad1b60538b730433cd315a18a2b4c738c668d505c8c314a3245f8cd19c1b4d337c26c2bce319a2cc6486d8c51cc6186d972728408d50da1821548f0c91862bc653842f44e8668ea2b436c5f8da758b21c825))))))
(br 34
(br 59
(k 8 16 0x2f4578bb3b4728748ed1fc1d23e9361ca2245d86b34c3ac638b10d73646d8ed2dc3ac36c9920c588993a43a4728fa3243a49b0ab1022b4d107534c010c709b334394639a2728ed17e324d90d11da324cb0ed1d2344b70eb1da1d636487136344d70ed0ed1fc728bd0eb344db0951da334728bd34c390e91a61a6738e50c10d61924e8cf172224ed0db1da3a4b70659ca5a8aa1820e51ce4c8dd32c224688dd19e7489b0679d2304d30b10f21643acb906b34c4196e0cd3a4738fa0ea36cb523418c39c6d8d91ba438991921b65084c8c92ac3246d8e72cc334758669b22cccf29c18e6d8119d61f432cc90c91761827686b16e26ce907698e394a30b11d62ac5d8668eb11233c639963184489516a2f4648bb1822c4d31bc2cc3045b9b219a3644907b1822cc590ed224394a30e72643947590614a2cc758588791366e8c13a42bc4389b34cc50eb162344698c91b219234c6c9b615e448e90d32e4df)
(br 19
(k 8 17 0xe51da3ac6d86494e1ca4d8559661da324759961665f83e85f9a231420cb913629c568618349d64a84d85b8ad0d93548317e5087286c8cf12a2c4ed224352fc618cf1623445e8c909d0c31b2638469d6418438833541fc599da19a2e4618418ce1f4cb04890621c5f9ae15e1962cc638d539432ceb29c1566c8d31ae1422e4e526c4d0dd18a32c20c4b9da1066b82a49726c2b4b308317a26c670b31da17a314831922843b4739363f87687696e264578cb0953545694e1261922cc7b15636c6597e3282645a97e234678db06f0e720c5184c92e658738e926c1363786793e5284187f18e33c6586f13e588bd0bf1966486e8af0cb1d23f8c717e07f334672cc18a33ceb1a23742fc5289b394a71643946884f9aa1466e8d90439da39c2845b9ca30834ced099186738d70cd3a49506707f33424cb7146628678d908113a304eb1ba1d2224e5089072688ba0ce14e1bccd3246b)
(br 15
(k 9 18 0x35c35cb719e18a3b4678d129c3345b9960b720c31c7b2fc29cab0cd0ea598648b71d24d86b86794e2cc35c4e93619a2f46524c1cc4d8bb1b219e748c30e919e118608d51d2598c91ca6c8c91ce16e748ed07699a364731d62d41944299e5f84d859926324619ae1862b42b49316e374830dd0c62240d8448ed30c679963f833ced1ce1463046194e2f429cc909b3541d2314951722b43e8891366581a9ae378448ad1063a46e8e71aa33c5e82686c8cf1943a4a10d5254bf0cb1ca3a46a8cf1ce1d22dc5097e1184a8830a11462c4650fa6b8284e51ce3a49b0d118a364284e51525390e1422b432c618d509a1da5f92a1aa374678ad1723a450936166092659121d6284598ed1a23142845c9ae3a43442e4408eb3945487594e119060a72cc2cce909b2c433c6c89d2fc31c8316419e658d51d2186598749361662dced0a135c2dc2dce920c4127c3ac678568d73446682d4eb3546981343314619c4f88315a7686085b9723ac688991127286a8bd1ae344679be13e3b46385c8a92c4264548fe1642dc6139c8f)
(br 11
(k 8 17 0x6a8354e926c2dc519960d67384d8518d67684997e1563046e8659d61926a94e6f8ed0993945d8538d615a3a4639421ca4284d8cd1864a8a50e52d43046f86b31432c3a4618d62fc36ca12dc3ac6d8b31b23a4678cb112324d51fc33c5786d8eb19a30ca71561ca33cbf0a120c2542547f14a20c4e9961962d4678592cc4d8ce0b93942f4cd0eb34c3acdb1be17234c328728f22d42ac9b3b4394dd0588db24c5e8e50ad3b46786698a19e53824cb118a2646b39c8f0ea738eb1ba3647487485c9ce374688c31ac6d9a63ac738df1ba36430ccf1b6658bd0e909532c488db3542844a87d11e26ced15a1d637c6c8658db19e488ad1765386d8d919e0fa658618d30d4bf0d51d23ac739064386a8890db182738579d63442c46d9ca1623444d05c8f62445d8c9156768658b11b6344750db1ce3ac6a8ed0dd20c630649ca4e8608c9062274c70db1721b6324ab0c624c224c30e7254568dd2cc97)
(k 9 18 0x2dc6d0e71543b4970629d63b49d0eb2bc518b51760d73b47598e37c314e508f15a26c5f86c8c71d64183b45f96e0cc418728eb1da508820462f4209120ed1243b4a10ea3e8758e717a19e1f4d7075912658748e720c290c11360da3b4679d22145e8d61ce37c7286f9da314653ac738e918a196358118cb0d66b89b0d337c5683146b3745e86586e8c123c1a8549367683e86986a0fa658b52fc070d91d6304284e51be5390e14e1926f8d506a94e4f97239c6d8d31d2588bd04b89313a359ae13e2bc548c311a1865386492e6584386194e7680b0439961761ac9f09f29c30ce516a1926797e0cd3a4728df1da4184984a93e29c1f4cb16a33cb30eb126314738d115632c6d86d8d31d6668b323c4d8ce0dd2644a94e19e448dd0e91643286b8fa598588eb1ae2ec104db23c0ca599da32433c318c31d223ccb0e5102324188618e932c268648b21b632c598c91cc678b52fc354628dd19239c6f8e926c3ac658608bb39c678729be14e6a8659d21866b8618e93b4186658c51ae2fc53852889394d90ad1d21523047b0d51da5585899e1ca3ac60986598c908c1424389f09f3645b8cb0dd14a74827ccd2cc2cc7499e1122a4759863246b0d91ca06a6a87292e14a4e8510c331c30c890b1122354b31ba1ce759063f8588c718a17e4a8588c9104448d51da35c33c5685932c0d4314410b25385d89b0df1046d81a99634c37c291124786b8cb1d219a478648a31d223ca115a1d22e46993618a1ca478950a429c3a9121962b439c749362545084e97232431cbf164230eb18624c7489d1a62a411a639921ca30827ce922437c548ea0c11846f8953b434c759621a63247498a35834c6a93a19a29c609da1da3ac649621da3a46a98e04623cdb1f46f)))))
(br 36
(br 63
(k 9 22 0x2fc678d11ae36c6a95e12a17a314c11b6738668ad3b4334738b709535c6a86294a7482e9c62646a8dd1b63145e8ed3042cc718fa0e71c66094e0e71ba608cf1723145e9863449710a0ab1862fc3b9ce36c6e8528c51ba354e903a982768e31ae5482e421ce73046a8db1da3746b8c91c26385e86a8c1344304a918a2dc14a579c20db2cc638fa1662a47194e12a1ba608e718e4c821cc11ce1d42ccdb18e314c31da75812a3a8769063a4568748ed27c6484f89535cc110a24418a738ed0cf1da7487496638ccd0ad1822546288d1360ba378b70e31064c8638fa3b420ca706d9822b4c33ac5483e2ec6c8738379823746b8b718a1c633c6b9c217e39c7089119235ced0bf1964c8738c134432c608c929c21c6c8b715a35cc30e71d21567686f0dd29c35cc30c3344648e131c5793a0748c538c678d11ba1ba3243a8873b47085f8e9186738709ae608af0c419e39c6a8d71b63b4344769d22cccd1c62742942b4a718a18a1f4d51ae2dc739b230479)
(br 19
(k 8 17 0xbf28c2fcab16626c314af17a0db2bc20c609da35c2d449881152344304772fc5e90e0a1184cf09d15a3345e98e17e1644d8659121d2204678d51c226c5e8e21461c6578ab0ab3b45d8668af32c648ee378b70e91a216e708eb0eb1da088658b50ab3b46b85a8d11067586a11236c688d71d612a7683a0b53b4708bf1ae10e658438ed20c4d89a4f80b21f4eb1bc30ce106f38c6d86a8e127c194e70330c71f42ec578c7134488711b2768bd15a0c115a168419860f2528518c915a3999e538758b53ac4f8c90b33842cce715a538538830db27c568e906c1ce538c70c429c590658d516e3ac7483640836c5191a15a4085a93e6781ec9d13e2c434c6c8732043a44f8db2243244092214e3644e90e688738ed1b23ac6b9522f41ce3a47093a0c4668409a61e4bb17c2f46681f4c115e748429ce172718438c914235c2b4910e92bc4289d3b4688b51761963a44c8ad3ac97)
(br 15
(k 8 21 0xb31da23c5b9a606334c6f05e9a63b46e8ee1ae4f80e14e16439c8f16e1a62f86990e27c17a698ed1ba3b9460c43c89118211e2cc678bf0be3544f8768e329c5b8538b31c63b87490e18a1dc738d516e35c4389f0aa518738d714e3545f86d90e1662247711e2dc3b49f2eccd0c22a4758378bf12623c5b8a713e0951b66990e1c23b4770c20c42a8792d44e82dc6a8e914e23c5697e3b46e8bd19e17c2c8750c91bc30ca715a519a61c24f86117621411a33c5f17e2dc2548f0e127c3b8a73042a83d83e8ee20c4d8930e11d22b4870872fc5b84a86f29c35c698d11c23b48f0e127c9d31c1ce408d117a2543185e8ee21c2546889327caf)
(br 11
(k 8 18 0xdd0333b42acbf14a304bf1da1a66384a91a0bf31c9d1ba2b45e90e33c21c5584e8d318c18c150738aa1a6304c706b176264cd02a9da3849d16a198184499ce168254e71ae2f421c4998e2891e0990a218c558c123c5e8ad0ed1dc1dccf29c38c598d10b2204438bd2bc5b8558618a921c5b86388311e186438e716e0d8be1b2162364449a62ec548c10d10c5204678d90891dc718bd152668628772bc30c6c86c9462bc5d8d32746f0b31b62f4334ed1c628c1c636c3e8e114e608ed1ba35ca90cd0cd1dc5e95e2d42cceb1a22ec97)
(k 9 18 0x1da35c568bd1ba2d424c319ce1ce4a86b94a18e6285a8758e131c27cd708f39c568288c13b427c39c811261d24a8479521827681e1121da5f8d73341d23ac952bc5e85e9ba438b70dd1da0b711235cc10aa2745781e2d45d8eb25c29c5e8468c30f63742dce108d39c4385a4a8811aa2b41ece919e30c4f8b70b517e438678e92342ac759321c81d6438c116e16e25ce915a11a4c85a07331c5b85f8eb21c2ac619321c8324a718e12a748b71ec1b0871aa3644f84f9c215a17a2d49f3ac6b8439ba14e678758ed1ae3d8b714419634c1b1422e4688439861ae3047b15636c5b8d22f82c4e70e729c2dceb0c73a429c409aa13e2fc27ca738411220832467882479da112718548bb19e2045e93606a6b83e889136658628b11a62ec204d919e0e12746998e18e768438b713e1d6224593441d624cc12a4718bd1ac344538cf19232c5d8d304e9a21884e8d13b434c6498e1ce0fa234e91645e8a908d10e6c8be378768eb11a2dc0e930444872438648e717a1ba438b71c633c5d0c115a3546887690e39c678b72040cf3649d0ed19a578c11ec34c6287194e2dc2b4d11da1822bc990ad2d46318e374a70d315e5583112e304568768e91924a8468b21923844689b33c06a1c8b71ac32c1f4d91ce3ac669520893ac768e71c2408bd0cc27c26ccf15a2d438caf17a374750c719a36436463946196748578c13ac3ac609361622e44d8cd15e304d31bc77)))))
(br 32
(br 91
(k 8 19 0x1722844889b1262e46991e0e47481c9ae1724d863906468628d919e3441ce4f8c52344d8a20ee18c628db1525f8628d113e3646d86b10618a4d8d20d90e43583c9b613e268608c233c20c6786b1363b8758e919e3183c98a182638738e90d226c9d294072418870de1443ac9b0d60c22d4628d21ce3ac773545e831c6c8c5344758758e71b21ac6f0d91f4294df0e90de4d9021723a4678d70812ac6a8bd0b90a7364638a21d2528618e91a62049f0d91ca3a4618d31bc1d630c9d12a17a488a518c1ca6c8eb1d23499606f18612a438508c61c8bd0a11a2304511d217e26c6e8d211e3743649d2a4ed0728e61ba4185a9b23046b8668e71ba498729a218e3644e99619e3044a9a61da1ac539461d23146b8cf26cb1)
(br 25
(k 8 15 0x688729360ce18e3b9921d2528bd0c31366a87294e1a630c678bb1361dced0c11d2394394c91a63541ec3b99e5f8698bd1aa162364df19e2fc8f0ed18e3644f8770e926c538b135ca10c71aa538ed1d62f4294d11460f64c8ee1da3541709b0c71dc538539aa378378a714a354394768ee35c8f09b0eb29c548c513237c6892e1ca3a4568598db14e30c791fc33c5f8b31a61a6578d10d12ac658688c51da7583c8851326184989735c673340cf0de658619462b4e50db354698618cb1b66c8609ba0d62cc658628b5324588a51ae2045e83142d11a1345e93210e234d13a418e2546f0cb29c214d107b1aa304c516a758bb324748cf1620a2204ab1b62f46183d8d20f64f84a88518237827cc115a438558e919636c993b45f)
(k 9 19 0x9f26c3d8bf0bb09f31c2d4bf15637c7f15e3b47f18617e638dd1be2bc6782e1a61fca70c70bf19c37ca71da13e6b83e1921a26b91a2946b8dd20c20cd50833b41ca4f8811da2a49b0d119e2d4bf17a1da37ca721c3947592e1a6182354ed0ed37c8f0bd14e3b41cc5588118e5f8768df23c3749b1bc0d6758830d71821fc769d21924d8688d5162518ab1dca100e0de18636c6390e2ac3142fce91a212a6d8cf0bd11a61874956168408169b61bc648ed1ec11a1b46f0cf0d113230c870e51bc2d06785a3d81e0f636c6c8449a62ac618d219e2643783d9d219e638a70698f6628d10d512a2b4ab1ae1ca1aa4a9860b53a47289518a2f4870e4354748558cf0e930c7291a2643a44c8ad1aa33c264ab0e4324758bb1961026c84788934c6f0dd12e1bc374ab1a41aa698d91862144c8ad21c364728830d71aa618649d61da2b4b306285a748578e518e698f60d8628d71aa0d52046f17a1aa29cab0a917a61839481136678870d70ad3946a93e0c3394951445f04494e5f8d71da18c688e90eb18a558539ce1be618db1263f83d8629562b42ace71b624c8f0d50ad29c078c70a71da18c3d8691863393e2cc4789f1da338339ca0f66a84997e35c678af02e862638478768d527c628e729c344768628e914a4f8db0ed2cc35c930eb30c7f07c26427c4c8721741d2598eb19e264630db1d2264518eb1ae3247b1dc2345582893e18e30c7393213223c558e91ae3245982d0423d84f84f9da344738cf2041ec6917c2046e8a51820f64782f9560e917cc70e9182758738c72e45e8648bd33c2b4558c314a6a8de0711f439c7594e1ca4c83793616636ca90993146f8d125ccd)))
(br 30
(br 51
(k 8 19 0x1ce3e874932314538719da14a1f4d10d130c7085b89b0fa3b4538991c2344550c72b4588b31ac688559c62f42e44f92618e30ccf0d529cd30e913229c618d11ba1ae718749ce3b47093a0e91ba39c768a734c598db2d40d114e3b4598c31b61d24c93a384c72bc4b830ce306198e748dd1ce0e2264409da384698768e71d238c3a44f9aa374b50da5d84a8b10d52ec38c4498a33c264449a236c1a2578d51962fc529022c8810ba2243249517e32c2c4cf1c229cc71da1a23846a8568b5234768bf1ce1865393e2f429c708d70991da29caf09917c2649b1dc599d60b119e3b46d8950ed29c5e8d116624c7186234ccd0354599c219e7489f1b6698698e33b4738dd1ae548c1)
(br 63
(k 7 17 0x1ec6a8648d532c3548f0e12dc569d6578970c2214548bb16a3647597e3245c8ad1562f4628a716e2cc32cc30b71aa2b4418b11ae16e748b30c327cd907d14e354688ed0cb384618569ce35ca90cb1d22b46a8d716e29caf0e71ae2e46e89b1863247098e4e831)
(br 19
(k 8 19 0x930cb1ba1f432c4d07d35c3b46b8ca438758871ba33c6b0cf26c24c678d117a35c4d95e2cc19e38434c3521cbf0591c226c768d71961065f850859074174244c112a358508e218e374708ed1561526a86a2cc9f05098e344518a916a3343345e8cf1a25792e0af1ec698851121642e8711320c71da354af0d9274a30d32dc0e6758ed18e608ad29c0ca102578731aa19a6089d384568ee15e578cf1da1ac5e8d13344886d10a15e758b51b22a415e4a8ed1521ac14e558d533429cc708d33c29c678da608bb07398e08339ccd15e2ec5a8620d120c2c48511a15a5384388d0e4358638e11d2449a60e92541c2354c72ec698591b217612a758e729c384768e70d62546b9520d62c46a8ab1d2688bd2745f)
(br 11
(k 8 14 0x5b9062ac192288f604699e4d92a2cc7687096e3d86616e31c690ab0b90365b9565b9023b44c8661823b44e8d31ec31c678ea3b8931766c9024e8950da0c41963a4610a91f4619821122ec374768d624cd317a4383046d17a11a0666485d1da3b8dd29c6b18a164768930ed10e38ca70ed2046885f17a2ccaf09316e0e31ce3b41b1ec0a8cf0cd1a235c6c8698af1ae29ce31ba1221c4e70cc3642dc6b9c63742dceb0639c6738a20b3162324e70b48f06187d14e1627698e384688a31522d4668344cd17a2ccaf25c1d6588770ea16257858877304334250cd1763083446d17621c2d4d31ce6c8718ab1d662854877062304ed06c9c61b27086c9da16e7582fc873a45d8d32746f)
(k 9 22 0x4d8508c70b138c8f18a2b45e8638ed334598dd01490e16a2c4558ad1662a4650b267808c3e90e1342c8e70e25f8718cf12a2f43a8e714a3146a95e1360d2478609061645796e0830e11348718e2dc9f04e89918a30cc71c22d4688a919a4b829c611c23b4768e31ba384c104d887304eb05d10635c3118e368a31762142f47086d17231c35c7d1766981c23b4a91d238c599820a72a44c9a6668970639a6304550358a734c5e8552d41c6354c11c214e3b4c706b8e13045f8c733c3b4709d617e33c21ced1ae26c709b234c29cdd2741462cce11d2102244ed0e92545e8768e138c1f44c8a734caf1dc0619da2fc538dd13e6384d88f16630c1dcb70ad29c1dcbf13e6c83b44c8ee23c21c9f3ac1da1c64c8c31c2344c725c9d0c707d186374538ed21c19a4c8bf16e294148c50eb1c6538e10e31f477304070cf1ba30c1dc4a87d06217e4c8b10bf1444485e8d21a83e86b1a22b42b4890eb1c633c6b8e11dc2903306a052668bf1c40e33a438cc51dc35c7192a3443e8688291721623e83e94e6384e86114e3445885c8d64784e8cf15630c5c86a0d338c31ccd2241a63a8e22b42308f17a3b4718d709b32c0d42a4688fa1183997e0e33346b07091a1a6668e31dc08c5f85b8d66d8308b11a22143888915a5383a16e32c538bd0b726c47833c638ee29c5e88f3345f8b23783643649f09f3ac3146c92a2f41dc3445912a638b30ed1ce196758e11aa35ca92741aa3a44c98e1cc368911462a45a8623341544c8770e71d238c7699a3ac5e8b30449a22549f2bc1a45287d0e92345088505111a268749621963a46a8ea1962b48934c31c2c8950ee1b4628ed16616e30c3d9c61961da2c4e71ae5484688f1126884494e11e21ccf3045f)))))
(br 38
(br 25
(k 9 19 0x9706193e728619da37c38cd70ed09b25ccf0a513e1ccc70810991ec3e97e12e2fc5982c8d635cb70b306d9664b95e1a230c6f85293e0d65b86f8ed17a2dc9b09b33c2ccc70b307926caf0812fc2709103e1cc33c2c8a917a4d8658c31f41c64d8a107130c3e8758e31b25284e538698588db15e2445d8d738c2d45c8a73941125789b0fa2e4509da09b3941b4df1b61924c87d01103a7682e478658668990ca2c44689f1ac448ad0ed1be1f4bf0c917635c6f8e523c354264449d6162768e517a5385c8d30b7146768d71d64d90e1ae2947688f17a1a2288728cf1525f8284a90622f4e30bf2041ae5a86395e112759661c635c678df26c648fe1c6234394b50b52442345a8f21da156719360ed304748d31c61c634c8109d3444895e122334c90ed1923943b4e921c1e41087515a164749d60872442f4791821ca3a4769621c4d71dc1d65b8d11da3546485686296e33c28ce9234eb1d238c768bb1ae0b46a8c92ac5e8758ed1a212e748519b630c750e90e938ca50b11863347486198a4c8468ed27c264688cf1861c64689f1ae09d2646a8bf3a432c4f8df0993a4678ea1c83e88912a2e4568c51a208534c6099e09510a6a8cb15a2dc6b98627c510cb19e3543acd70b511a264e905537c34c668c73b4870749021a6244589be19a2c4429da17a758648eb1443646d932122172768d91d25985c8a51a62fce31ec5f)
(br 28
(k 9 22 0x3a43849f0df3947685c9b613a2ac310a5204264538df2a45e85e8d718c1d46d0d119e2ec2dc4b9023647184483590263831c8119e38c539662f42dc3b49f2a438c638d51c212e1ece916417e438cf13e30c6d05a9b235c668e11be3549517c7589d344718ed1b621c36421ccb17e3685798e2f421ca90e919a4986586597229c3949d1aa4f86185c9da2b4608c61d63949b0c115a59838c748be558ce1c21326d8768c62ac3849f11a1da548204489da628638eb2dc3b4758e329c324758d715e688ee16e1a62d4ed1be16e30c6f9ca136678768771ca5f85c8cd18663838cc719e3147295e0832dc638ab0991dc678be19e1964f8d529c3145c8658b93945f8658773ac5685f8c319e7490e0e92646f8559a22d42444386b0a42a8488b93b4568c10850f220c3188730c6707c30c2dc5f99a2d46a8699be2f41e4609da1be67819a5d8ee578c70b710621c6f8cb1822b42dca308733c4c84c9d20d66185a8df15e31c4a8f62f84e8ad19a176578bd1aa19a6384999e0ee6f83187b19e5f85e8a921c670b51a235434c6c9c21966f86a8b916a7693e19a38c678748d717a618599be3449707b0e312e2bc650c33ac4f8cf095354558758d71c62b49d29c270d71da264344e915a1225b84d8579da38c648398db19e364bf1ae2f4c30b715a1dc6b9c229c0ad31caf1ca36cb50a70cd1d45a8c71ca6f8fe16e3ac37c6a8769a635c6c8eb17c3646f8eb17e14e6a9421823ac5d8b53842c45f8b71b633c3d8ab38c8f)
(br 24
(k 9 18 0x7287b1b610e528618d727c768c913223433c7690224c7b1b6344678c30e30f621cb70bd0f65583d9321a238c36c7b2942949f0cb1ca38c748ea1d21f4698e51c2408648d11b637c930b45196e25c17cab0171ec5782f94e24c4f8718e523c15e768e521c3f8618bf1da354688449ca338d71440df2fc5690e0ab1ae6f8c11ca3383a48705c57837cb313e36c7f0ee25c5d01f17e2dc35c408ad21c5384382e11e3b4568c11563382e4df1823947f0e91ca4b87718c2dc2747b0ea2945a8c514e0ed3047292e2bc37c658658992c44689f0bd2245690e0df1ae1ec6513e2b48f0e11d23b45f8558870a22f8af13e1da5383e18620c6b8439ca0f61d4e907b182768ce1dc1b0e1196304628bd0498ce0f67099a14e1726f9a611a30c5f99e1562e46389318634cd105f8cd37cd50698df2c4638619762b430c4997e1e4579c612618c1dc4b9c61d437c8735c24c608ab03e9be2bce30c610e2bcc90ab0f25184f96619238cc30d51962cc890439ae3543b9727282e44392610e354751860f221cab07527c21c9908712627c810c91562e4630871862bc7b3b427)
(k 9 18 0x728728fe15a438a70ee19a1d45b8ab13e2644983090e0a82f4151ec1823f8318bf1562cc1f16e2bc5384a8931862ac3946319c2dc770e527c4b8ba0af1da0b87589d19c38c8f0930c62a426c590b723c1f0590f6186384951a231c5e8be0c31647f0b70f6598708cf1ca35c9f1440a25b8418af09525cc30ed1ca4f8cf0771740a23392611a27c5f90e0e62e4364618d11727285988f0ee758289da3187185e89517c4f8678ed21c38c5f88319c344758e31323b8f60d86b8a515e30c4d875922022548c91c61da4c830ca909136421cb907b38c610c91c62844d88d0ea44817c5c8f6294488750df26c590ab0a711a4385989f17429c439321da344751e43046986889517a758b319e0c317c4d9c610e6a82f89b1c65583a8872e41ae2fc8731c324498ab1a238c5b8fa2884e1d63949b1a2354719562f420ccf0272cc3b96e32430ccf17a09530cab1743447484299e58838c270ad1aa5b8e90b51a2678c31d418e3143a9863a4688639b64c85b8751b6174144618b939430c4c9d24f8708c51a238c1dcdb09f3a431c729561ca3ac1646d8d138c344e92dc31c688db09b27c548a71661623b99e468588c315a3544f8d10eb26c2bc638d51ac1fcbf0d11be3aca70cf1ca3a49711e4985e8d50a33842848f14e1d630ccb0af1423ac8306d8b22142d4e913e19a288b92cc19cc918c17c2544f97e1dc5e88f0eb29c3646d8b917a1dce308305917c1fc9f11e1dce109f0a738c6d8d117a4c8608cd1be354304d30b5364b31ec274154770fe0e31dc650b72144a85794a14a4789f0b719e2fc2bc773143846f8d139428c4789315627cc70e51d64b90219e3146d8d50d91b631c3b86a9522f4409be16a1dc324633ac1843ac419322d4e921c2d))))
(br 40
(br 25
(k 8 15 0x8f0bd32c5682cc718d125c3b46c8e521c3547f06c9ae2ec5691e3e8758e30d519638c890cb2fc5686a8951ba5086789f12a4d80e89513e18c27c6b8e61fc3391e1661d6538e31ca1222ec7f1a22f47d0d429c3945684e1aa2fc538fe35c304728649ae2cc9707f16635c538ce0ed2844f91e38830c4f8538226a829324eb25419cdd17229c354738e21a84f8ba68881204468ce21c3e89516213e21cd72dc1a26093218e10e539962b438c27cb723c6b09701f29c1324f84d89129c5f84e0d52dc2ece309339c8f09f12623c3ac6b0af1ba538ce2c8cb1ca3849f1a21aa19c608cb33c4a8698cd1f433c27ccb3143b43e8cf1ae1da4a8a71723247b07508527c5e89d14a196468ab3740ed2a4d51962e42a46394643828ce30e33946b88d1aa12a2e49f0a326c5896e0971646386392a3143949f07f3746985d89f26c5e9862b45f)
(br 26
(k 9 19 0x38c5b8ad0c516e2fc688ad1ba152254ab0a518a31cc31360b26786e8b71aa35c7093e2f84f8d93ac6c8d329c5d8c519e1b239c6306c93a7185d9da16e3b4629ca2f42ec2c83112a638de13e062638e50b202e5986b8eb25405ca91a24b8678639da34433ca913e4380fa5f88511224c6f19e19e1a2398830792fc5f04e92a37c678e51a22a46390e2bc2ac5f8af0e51d6378e214a37c768bf19e4b8394a51a233c3893e1ba3847581bc9d38c31ced0af27c25cb317a4d86a88716e1622f89f0428be2c8970e31d64684b9665a84e1461cc5589b0270f61ca4994e0be26cb709b18e578528d713610a304b11121ec18ce715a378138cf0cf17e63863152438488950a12ec568d723c2946e8678e71c435c9514e32c2cc4796e4f83e0b126c2a45e89519e488e509514e4f8bb10610630c7181215e126728bb2d437c758e11ce3546894a1662ac678830ed24c618e21ca2f43184689d164d906c8c3394688bd12a20c274630cf2cc5d8598e3244bf1fc3441be1693e2f45485986c8d63b43187f1763445e9d612e27c548ad33c60835c3a8ad2a424ced1ca2f4b90539261121d49b0c9254568498c9214c70e11da3946382e4eb1ca5b8ad18214a26cd92741be5085f23c1a64d8cb0eb17c18c8f2ac67)
(k 9 16 0x17e758e51da30c2b4658b30e226c1fc830e316e21c5691e148498679423445b8b906f16e33c39476942254718221da28c8906f8b702c5e98612630c4f8b70de2fc5e8cf0a4568d611a1aa488b519212a578578d303c2346a8752e42fc658e319e3147306297e2346a87530c2b46a8bf1ca528758b71c64d8b20b318e1d4270d518a3343a90219e4f87182716627cb517a1122845c8d10bf31427c8727438c2d4eb1ca468618270f62ac3785299e27c590708c130c648619c62cc9515a2f827c3d87106b1362c8678a120c6709f15a538338ad2bc384728ed21c30c4d8ad1aa4b8658c919a33c688d506b3ac1c4e11da3786686a8df2945e82fc7293e3544393a18627c5e8ed1663a87591a17e3b47092a2b45f0ed0ed284658d316e3ac8f08c18e338d71ca7394a5d8c519e1c611a729261264a84b86f1d4244578731365385a89b12a2fc7f0e30bb39c2fce5274590810bf274284a50ed19e2cc628d11863a8768619ca3547092a2b45f0718dd1da3a8950dd1364686786e9422a8528cf20c2f4688b318633c698e31ca1491216e29c6585a85f9ca344618ed17c34ca50e126c3946f8e31da0e85e8d71c639c728c317e148fa0be18618e6f8e71643e86183a2b439430ced0cf38ca108713e2dc618e70a419e7184c9da4482dc6f8b53b4728e324c6b0ed03d98e2e4448449023543a8ce13e2245b83e15a2844d8951124384d8a7142254448de1be38c8f06f8dd224374768ea2f42fca505a17e4e85f8589da3849515a2f8728c70cb1aa438af0b117a38cb70e11da5388f0e325c7d08c31)))
(br 42
(k 9 17 0x6f11e33c30cc70b319e112284c70e51d23b43797223c1104f83e1c626c670de1c63848f06720c19c4d8bf15a3b8520df1da3945e90e2bc3942647691e0f8138df25c31c5e8e11c63380d8509be3b87294e32829cdf09b33c5b85397e2bc2bc970649d23446a8df1ca3786a8e127c334254e323c136728e30cb3a438c648cd19e35431ce91b629c670a127c1f0649c238c748c51a611a324d11dc590b51c22ec6785e9a619e668d10c9354106688bb0ab38c618cf0cb1866285c8e319220cc71666f8688ad16e33c1ecc716621c6285c8e127ce50ab0cf2e42e4c30c13441ec408ca2b4ed08f12a1bc3d9ae2f8508a718a32c5b8c70b70ab26437c7b15a2f87485689f37c2aca718a3b4688ee1863445689507495636c771361ca3a4591bc142294c70bd2e4224e113a0cf31ce906b10631ced0ed20436c6519c33436c569da478461c24f94e24c7186993a2ec1ecb306931424cb10931762241686718c2c4348718c63b4274588de0481c4c716614e1dcb10e51be4485d8d32741a25b93e2e84f9be5f9ca3846b1da1ba2e4b11c618e38431cb11be146718cf0941863598a15e14e508639c6448bb0ed1c628c578bb1a64e86f8d31aa1da2c4649ca38c9309c32c34ca9156166274359720e23344e99238c13e6f9221262245f8668e2608bb0d31c62ec4f89316658829cdf1ca1ca5f9420d8d529c5984f9ca2f4688c70a338c6783847b3145d8638b10c530c5d846966358588c70c726c27ca709f1be5986b8bd3149307198231c698468b24e8678cb0cf38c890cc162112689da1da678344ed35c2fc5b8638de2bc2c48f0ed1dce30d310a2a44b8b51821a63b8bb07319e38c6a99a708588911a22b4528488a52e438c890ad112254e1067284df06f0be0f64a86310e1c23449f09b1dce50e435)
(k 8 18 0x13a2ac3a4cd17a2dc568ee18237c2ac499aa1c25b8ad0bf06b31c5b99e15a538fe13a5f8d317a3b8c51be2d436cd50d313a5b86a84189b2dc5383e1aa2fc4d8e131c4b93e18216626c5a93e0e32345298e2fc1d25a8c52bc3ac26c529c22b4770c115e37c6892e19615e6f8e30af3845694e138718eb14e3846f8b50ab0ca5791e13e1b44e84e8bd2dc27c5e8a516e1be4986a18a1a24f86f8cd2dc8d0529be2fc5e8af19a3285582d19a2e4cf15a3386a8384e508d28cb70bf16e7485b95618a1ca4e9860ea1b22a48d11e11a3d99e1a2354234d906d3849f15a0c91ec7085096e1ca3046c8d530c4f86a9564a8be15e1d21aa30c649ca3ac9d0c33340d46a88f2d42dc7285c9d223c8d17a2b41822f87096e30c758b51b42ac398d51422d43a4b90cb19e4d8c31d46f)))))))))
(br 47
(br 25
(br 38
(k 9 19 0x4284d95213e35c7696a31cd30e91ae2a49d1222747198e33c308a90f21b4c104286d34cd90428791526986116a30421c6d13a75821cd30aa184488eb3342dc364699c60c9364ed0a716e758c50a90da334479aa0e913e5b8a72d41b45a9ae1d62a4668751a67384798e398b318620c5f8ab1ce35c9d19a2d426c5585a8ea16e588f213a13a408750f61e4550a111e1cc3c9a62a4df0668e637c698539d618629c7682519a3c8678e31da34c688b52143146993a1d21a275922192244354550d11cc698c131c14e748e3081166758c31846c95e07493a398db06224426c6d8a116224436cdf34c15636ccd0d51da3145e9a63c834c6d1527582a86b0e62a43c982344970488db1ae324b71321d62d41ec7595e748ad1be0ad16e6c8a113637c20c569a21d226cdb0e31d239c7b1e41b6324ed1d637c284e91ce608fe19a35c6d820cd116236c668b90a93b4df1aa3643b43f8db1a22ace90af1a21a23c86d1a67594610a1c627c4293a16a13e28ced1b62a42d4d31a23c839c9b1846f85687495e3047f0a315a30435c9d1b4bb)
(br 40
(k 9 17 0x3945483998e2ec3b4970e924434c638e50b72745d8568b71d23444f92e5e85d8971a4394548c10a334c758758d125c5d8f20e11a65e8bb1861863846994217631c6884e97a34c7b09d142558b319c4e97a688c11ca13872942182274758c61d6408768c51ba5486092a2cc7f0e51c6344638558c3146138638d21424a8a90bb27c598c21821c63046a93e1da384a10d52e45683e8ad12a688344e31a63847596e0fe18c2ec79192748324689d634c6395609d31c5d8e513e34c598bd30caf06697a1a631ce90bd38c1ec384a11762cce515e188668638cf16e688d50718c92ec4d8811627484d8d1374354748dd0c714e688568b738c678a93ac1ec28cd10e519e5d8b13b42a47682717a1da2c89510218c4e9c2428334af0a9091274c703a8aa518bb0b319221c5d863946308568ab0b73447486899233c628e613e23c438749563242d4bb0810ea598ce65830c6718e2ec5b84f94e0a72744c8912cc3847289117647831c598ce2a4428a7122438648a510618c478d11861d6344b71cc29446823467194234b50ea55829c6887a2d4638689ca5184e8748ce3542dc6a8d11e4344e51fcd9)
(br 32
(k 8 15 0xd31c209d31c6985d8ed2d4e90639d21365d8e11ae728274b11c235c769d65086a86999a3743446183c9d22ece50cd1aa18e688cf3ac2cc3d8d33b433c698c31767090a36c36c204c507f3b4384748db31c264528b3192678758ed25418e748629d65386283492a1aa378ad19e688344648c210a284a316a3ace50610ce1e4394852ecaf0354d32d44b89d1762bc0892d4619761e4399ca132354cd0990bb354c70850ba1c46a8ad3ac4897a1323b42d4728fe28c5a8ea1fc7109f146378a90951926182ec518ea7084a89913e628768e50d73844f8d327429436c991c22cc5f850891324610770b22045489f12a244068708c11b4390bf192204708ad29cd90810b73945e85e98e25c3945e8911b24785e9921466782a8730671224e94e19a31cd10890de204bb0691221d43088d2cccb)
(k 9 18 0x708bb334384d30d30d21dc234cb15e6f85a8df1a62a4608770c12bc659c60f21fc1863c8222643881a8c51a432c379127583a86096215e538488d32742746939c2043a87b0d92544687d1461ba334628bd16a1062e8508d925432c7d0e51be4e8e60af156718e119e488528728ba3145e83e96a11217e30c7d0c11222e84a2b42ec5593a0c23645491a33834ccb1ba3245a88d02a1dc1cc559b21ba324bd1863685e8cb15e364af16a2fc5c89707d172388911621922fc519962ec559c61c629c358891b2698688cf0c1122358c509d2ec3246139c1226985d8c10df2a46715e28ce10c51122743c8649761061ec4f8a50de3586089d2c4ed0f45905c89b2c437c2dceb1a64e84884a2ec1925e8290b21e46b0c90a32142ec810de308184991220ba548468b21a22e42c902658588d114e27c1c24e98e36c728bb0db17a1b64f8d5184a109d1a236c728e319e122358a709f1e42f44a875902308bb2bc1da668579be146728d317611e0c633c618ab37c4c8a315a5e8768e50c31762e47095e0a8192194568a310630cbd37c30c569ca2bc310ed18e0a1184489be1121ccc90d327431c519a22eccb0e4122698608639a62c8659521e4598618cb1621f439c7b0b321c548c21c61da35c7098e28c548d32741e44c8a31a62a42bc739922cca70d10a31be65821ccb3847686395e284390cf0c52a4388b90711725e8599a20d137ca71d427c2c8950ed1ae548668eb2bc384a1062448bb0f455))))
(br 36
(br 61
(k 8 18 0xd31b23344e8648b117e728a50af2d4e906988b13a7490e1a62bc728b51dc2f4348d91426b8c710a2641942a89d0a71b2628950ed2146497e1f47084a9422f46c9ca1c23a4a516a0c31b2728bd16a334870af14218c4f87292a364d70eb1b634c2e4ed1ca2fc6e8708c91ba2fcab1dc1ca3447090a134348d31b22f4c728c478578b514a1a44a8870cf35c188e50a707d394274d71ba5084d0e53646398218231c29c7095218e5f8b307d23c20ce90e92bc304c50c93ac3945d8af19e2cc991b6738b7)
(br 49
(k 8 18 0x2445787486d9ce2b44f94e1b6468a90a30366299e2c46c89d0da1d6728bd1761da3546b0c11aa548698a31762aca71bc5b83a45494e3145b8521da39c7482ace71da3a4c70cf1622f439c568ba2ac2c4c934c39cd90589463a46a9ca458448768d60cb2f4758952c46c8738eb33c728a71b65a85486c9421aa3a4569161041d2458a91b22885d8e21ae3246a8b330435c304e72ac1a4599b61aa758518a113a65986036942294569021823a49513e0e7304748d522c25428caf1ca4781ac3f9d636c678c5244354588a517a32c890d319a39c324c5152354224eb214d10b91963745f8558bb166738628dd19a39ced0e51b21fc364a11621ce608ab35c2ec768d90cd2c46e8c73ac234268b136c99)
(br 85
(k 7 14 0x384254ed0eb1a6095224c719a6880d82e85e2a4db06d15228c698d131431cd9095152364698d11464e83986292e36c638689162745a8cd1d6364a71ba6c89714e3145b8d515218a354af0af3ac36c628ed39c2043c99a17e3a46485f906638fe1ae39c5b8d512e31c6e8cd15a274bb)
(k 9 18 0xbb27c688a11d20fe6783f88730c5b825ce90e91845a8e10e530c638729322a45c8758c73243542e8ad15e6986387f3649b0c30c31a4254cf0a31961749f05f99e12e0d83c93e4c826cc308927c388538fa13e25ce90c312a3f8a213e1ca678c714e39c810b31b207d304c7186154364748c32747582e4a116a7281e87692e354d321c5b8618591b23940c4738592f428ca91a21a62bc810639463546b8eb27c6f1ac2245c84a9862b427cdd18a13e748728e11a63b4748c30c72a4364bb21c3a4619ce072174cf0638bb2e431ca10b933c3b48909f3a42a4c31bc15e728c718a3a42ec638de18e1bce70549ce1867290e1a62bc9f06c314588308b1182728810ed2a426c30ccb1623f83f9d61ca34c668b51b23accf07f089394679c21321bc618d515a1b2438728d333cbb09c5b9062b4658d13946a8d90a517234c6c99e1a2708688618d233ced05d1860ba4f9ba05d30ce90c339c0ba619b61b2374324e70e7394708658d534c354d10690ba6d8289d24386d8568c11aa374c306990e2c46a8c71ba30c288cf3b436ce90e939c3a46c8d327c1b0db09f3a4344619ca1ca3a42fc38483174394511026786088114a182354698d218e469ce1ca4384e0cf304728769761ca7085d99634431c344e530c394c90ed1c2354688359ca5182c86511a2b4739a613a314d91bc8b06093e1c26a8cb1ae2b45c8c50cf34427c469ba0720ba29c6893e1ca344510a718a409d21a2324344cb17a3146f0c519e7381f45d36c18a2e89930c18635c62932354748d11621624f8db0cf162224568c51a214a618a20d33ac8d1ce1ce30c678688db1ce3f8c51743447285398e3b4678658af2242946118a3784e2dc73))))
(br 38
(br 28
(k 8 17 0x1b276996768bf1962e4638e327c3ac76942182688ad18a1b227c2bc8b1462ece90eb07318e658698e91ac708709661be34cd109726c26c708eb28cb70eb19613e2fc588d60e67184389f34c32c688a92cc21cbb0af0e61fc9b33c31c6f8359b21be418eb06b1161e4bb05e916116578eb1b23f86c9361da0ba5e8c713e2547330c334638cb0cd3841dc5e88119e2a46386d3ac2b4618d135c1b4488bb3b43346a8419a229c598e915a6f8768cd19e19c5389f18e314d90338ad1e4e32ac18e76828c479da2b4649a619a6a8678ad1aa34cd105a9a61826687f38425c3447f0c11cce905696a17a368cd35c34c4586888b2bc3145f9966f85e8569222ec6786a8b712e3148104c97a32c6d3ac630758c12845a82e4673642a85b8df1a62ec9d0d30cf37c758bb1b2578344af1b2638638df1c61726c8eb1fc7b)
(br 19
(k 9 17 0x1763646f8a91fc6984e8d128c38c6b8e722c30c38cbf1a21be738cf1a635c748f21c639c558511823a4670539be2ec608cb0df34437ccd19e0f6718719a616a31c5d8a939c5505498231c678d70cd384518338c13642b46b8cd1922a45f9be0f6748c217e5a8a117e194419c21a6648628cd1b22d4cb0bf33c324598c31061e4698d934437cd505c8ca2ac194558792cc1945598615e419ce0a207c6a8c70872ac30c650f2152419da0d61445587b07b0a2419c6188698c318a3346482eceb33c3045b8cb18e6882ac669d66a80d25f83e1162885f8d3234558688b31e4df0508ab0ea0f88d0a227ce10c335c34c2e4b51922843d83c9561821e4428d3144ed0b91862ac3c9c618219e2fc6b9d63b41aa6199a4186a0d908b30c748b921c648758e723432c738b91920d6344b71a4354289560a21da3494a10e1da478d518e2ac9f0d71861a44684190e4c8688ab1d22e4750a50c51a26085d8ed1be558eb0e91321a4598e131c3ac648b323c29c4a8d10621e4d51ec1445c85c9620a25486c8a90a22c4748cf2442345685396214e3a4bf26420c5d8bf1ae176344b11a41ac5f8cf1621625c8950b11464789d164630f43246b86199a33c39cd50831466884887b19e324628d734c6c853868916116318b70810f66986c8c717a619d20d929c3189b15233c18c559a22dc29cd306330c304b53ac2ec3345d8aa28c698698a331418c6296a18234c4d95219a31cc33b441)
(br 13
(k 8 18 0x1a26f8ed1620c65f89b15a0c718cc30870c67382c4418a517426cb73044b8891962142a4b70df1b6478ad18c174769560b72fc4489b15a408738c319e4c85887097e39c5690e18a384768e9083344568ea188698631a41d65b8d316632c5d86b13636c4587590e0621ac38c8b05926c5489530c29c4d8b910e5586f88b0e63ac4b8c6168748eb1da39c22cc319e21c568820e31c23b4830559062b4690608ad38c749160d23648d0ad21c31c6c8719164087586c87920c5d0cf1d23244288115a3986584f9821da458730ba15e5b8e915a1a6254758bb1b22b48518c2dc3b4831d21cc4c86715a3a83a45b9b230438c5c96a3ac3b4bb0811d22dcaf0b721438c9d1ec2f)
(br 22
(k 7 17 0x22ca3106438d31ae3647582e9c61166885e8d13a430ce706b08722cdb04190e6785886d8d620c34c758d932c3ac7094630c3a46d9665b8458bb0e916e29c638bb1360f87490e1ae29ca11722a4ab0748d9274608428df14e2d43109d0e93045486c8fa29c6f8fe0df176708eb1541126f8e71b6458738d725c630508b937c39cd10df38c37c669c23ac7b0d11c239c9f)
(br 46
(k 8 14 0x3ac9d0b513a338c10eb1ce33c648e31a2488408590e1244538e6176344718f22a4182698cd1a21861cce70e7364344668c718a1a24e86896e748688811521dc4d8b107f30cdf09f12e2dce30c432c738e91a60e622cc30e71a6438459b6208758d905c8c11e4b519a31c1d26192e16e18e4c8b50e729c679223a4511763ac6d8e70bb2ac3d85796e1965c83ac9d21c7f07b1563442dc619d636c30ce719c2546585d8d9106748738e11d65b8972142f)
(k 9 17 0x2e4768c51d233c568d11ce36c1ccc30c31a22ccab0c11a631c3993e1a63043f8d91a231c7b0b70ed2e46d8768f63447386c93e06720c4d8db0e11ec19c9f03c1e45d89530c2442d44390627c1e4bb15a1966b86c92a3246d8a3082558d205e1d643832c8b30c7383596e0ab22c410b70b73ac768e71b611a1ccc31d430439c768ea4f83b4738df1c63386d8cd22c1b2178bb2bc2bc410e334c7b0db10e39c2085796e1422349f0d91ec8108425432c2f1321d63a4810910443042c8911060c8748521721b22d45d8d30bc368d214638428ced0d72542546297e36c1c26d85b9ce204768620ab1822a8518da1ccc90690a732434cb91322a43d084364638609c234c20ceb104164398810da2742744c97a1163d8409a61a8368748d71fc4a82643d2f4678a9102344538208234a3384234cb06d0b2588758639da36c6c85486d14e7084211632c368d219a3ac528db14e4c82fcd90db17e638cd0b73ac810bc2043443f8d211a304508db16a20c591521da39c628e12643500c1823f89707a1be368a30e61544284681f0ca14e5086892e12e2145487a1be23c5689f14e369a61b23ac748d31c237c9d03c6325cc519c638d71920622e4871a210e7484399e06a18a428ad1ae3242c4731223184c84e99628c568d50ce558698a51221c64b8318833845596e0c937c758310910cd214ed0912047b0d708b152254870d5186122438ad12a318628871a213625cc303c28c6688712a324324a708732cab06310e2146599e1a62944b89b122384b70ed16e3d87a19a34c9f1563385598e25c53851972106628519a235c2544e8709164384399e0d91c24196e0ed334698538b93a434ce31023ac7b08112221c418748ed1ae3548b0e915e32c5b8c11fc3ac9d18c2ec3a4c11a64f85e07b10e18c559da11618ca513e186344b70b729c18c459960c6254c909d1a622c8110451))))))
(br 32
(br 49
(k 8 17 0x1886986c8fe488bb15e3ac294489520fe51839cd91a635c578e50b513a3446098e3348b15e3ac9119a2d46c8c11a62ec548738ed18e34c4c8a72743044e8cd1a64587a0d93b45a8cd07f19a7483f8af39c2bceb06c98629c9d05e976728f21ae19e5a8589ce2dc334a70d919e2a45398e1b2304668ed1fc3b4e50c319234c9d18a2b47312e1ca1ca658d70c715e28ced0e528415a5e8a13ac5d8394cb15e188394a31821745b87b1dc550588c32dc5186c8c3162608638d2354354bd04f9c23b4759962b46d)
(br 61
(k 7 14 0x1fc374c10a91763ace5284668c70c30a9394418b90a93ac394bb0e61da5990a3b4d515a1aa678a50db29c3acc50cf35c2ccc70b314a2ece52bce9186204708eb0d21d6648709521d65c8569660c72a48339c14e1d2399d61d631ce52f41cc2ec8513a5b8d7176254618a90e129c678ce18a3546b8b91c239c6e8fe0ce35ccd0619c23746b8e7394304c736431c6d8c50a93b46c8449020f219ccf0792ec3a456916394d3)
(k 9 18 0x32c478ad34c5985789710a1fce90d31322b4d907f1b2214639861960d91ca659861c22ccc115a1da3347294617a2c41c8a505d26429c6891a07209c870a71ae2f47287f19e289d20e732c2e8469d22b4d322c3b41bcd10d52846b8728e11ae5c8518699aa304870b313e6e8ad08709f344e90bb1da1fc379ce3b4699ce6b8750de688890d51ce508ad0e51ce5c8528e73a431c648d716639cdd0689423648709c3543f8eb0e91aa19cc70bb0fe428758bb184354a930c364698699a20c27285d98e1ca3b4c10ed1627096e1ce0b7364738fe19c3648b0d92bc5186b96a0fe39c5a8ed3acab07281c8f25d85d9160f2518748a31aa6386c8708ba23435c7516a428728c7196364468da0cb39ceb33c8305d84e1a43043945a99616a33ceb16e2ec830c119639c578b715a698384a117a54827c679962b4b303799634c5b8ad2e41bc33ced1d635432c678d537432c9f28c0b4648344850da1fc458ba244354c50eb2f427c6899605a204e73a439c3481686f18a428759421ca3accb17a1d23ac3aca11962f45d09f2bcc31ac2bc7384585919e18a558708e927c5b8720bf2ac688758e92345885793e288758e91ca3b46d89518a33c2145b93e2b481034c9d27c708db04210a1a65b8c11966887591e30c394b30e939c750b113a1ae3acc313e36c108638d710a19e658e90e52dc3049518a688578d913e36c678c718a1dc710eb19e36cb30b71d2132508c908b30c3a4b90a734ce71741924b8c70b13945b85b9a21c2264658bf1da33ce70e91d63842c4e718e5382c4b719e2d4538539ce478c51bc73)))
(br 40
(br 28
(k 9 18 0x3646393a34c34cbd0bd12a2cc6c89f18430c394a10bd28c5d8aa0bd274728d91823f8254bb1a630c271025e8a916627c7906189f2f4598549b21c62fc4f8c63985e85e86e9422c86f8708e931c5e8ab09c3446c87b2044f8ce17a38c30ced1d2364568748ed1b23e87097e3943a46c9aa45838c33cdf09930c6897a3043d8ad0618dd15a27c6897a518a101c14650819c399422c8354d92044f85f8cf0a13b4364e51aa384749161aa3182a1b234c1ca4a8d9102308698d92443445d8a31522cc4089f0f62a85b89f1862ec5984089f1ec670cd1b23c8558e11be0ca6c8bd1cc394708d50e51aa6c85697a4584608315621cdf1b2116748970891a21ec364df19c2a45e8d9354364364833041b26f8e11c6478364bf16230c27c5d97a4c87086393634c6c8d12dc5682dcd919234c5f8cd12e1be5086c9ca354a30c42fc1bc3993210e4d8811c61e4394718fa1d42a4508c313a28c4d8ca1c6448538b710e468ad09b1566a86c8c719a28cd10688ce4f9960d52c4628719561560aa319a21c6234e915a1ca31c1cc518c60fa2548b15a618728eb1d238c9f06b916194568c50c515a3189f1ecaf)
(br 30
(k 9 20 0x3546f3a4568d10d718e3d97a0e133ca104e5e85e8b20d52848b0a12a44a8b32ac2f41d4cf15a17a6287492a1bcc305098e1aa5e8d70a125c2f46794e3146306f8d5284318b321c1aa5093e18e3845485e9a61a62a4df1d65b835c4b8c719e28c558a72f45080e1722c4688a10bd3a42f44a89f19e7085e8cf12a75837cbd0df2846988b3b42f42f4398a309cc71660a85e8cf1aa1422f4324c71aa15a559be07337c608d53842f4639d20e12f4e30c417a2b46284599e21cdf03197a7581f4c713e2cce90cf16a176348639467684613a27c6684f8ce1123a87d0b921c5683f8bb19e5a84f88b10e26cd50bd35c26cc532c1f46289514e0d13ac6f0b11aa748ad0951a21bc719860d1254274e30c71da3184d8e12f4b70ad18a1fc538c71a211e31c591663d86a8950fe1a2628e32ac3ac4a8e327caf05d8a31a6768678ad0d32dc4f8c338c2ec699d21c629c29cbd12a2a4599d64281863547913a3185389d2f4688b31521822749f18e34cd9)
(k 9 18 0x8b354df0bb146728548d31821cced28403838c708d32dc728eb1321a23ac638679ca38c7684f8e337435c638e530ca315a428508ab1c61aa38c72972254568318c91a66285586b93e146529a21ae1cc26ce30c63246996e1ca19cc32bc1ae4f86998a11e354b915a37437c5d8d3146688538c718c38cb70b726c19c4599e15a254648a314e558679865e84f8bf0c610e2dc4f86720c2dc730c90b921c4f8ad22c21c5f95616e374628ab2d41524589f33c0ca338730f26186687910e4d9961ca25c1ca32c568262f4a90e50cb34cb50e51962ec394d313a519c23a4718cf1da39428cbd17621c4b99a1960c332c3d8ce294628870c3152508d50bd1065b9be1863545e89b1961d438c698c31923585f8a117a142589061ca2c4748bf1cc2ac5c8f663821c5d83a9be6586f9421c63446a8e91ba5e8659ca3f8638a31960c131c698df2444b8708df19a3548b04597a32c7906f9963947f0cb19c690678a71aa6989713a2d43f8658e91c238cc70ed1c25d8698d11da374538d51c6668708a5106334e52145786e87d19a1aa344bd14e0b41d43e94a3946283e96a18a3547293a13e16a31cbf1a238c5b8ba2b418c398c30a32ac4d82f46722c6536431)))
(br 30
(br 46
(k 8 18 0x3246c8cd0e933c698d70d71962ccdf1a20da29c5b8cf1a2708678d90cd19e708d10d937c830428991821326c8c62c4658c338c32437ccd19e344698d70b119630ce319c13a1fc830ea29ce70e31a21a2738e91c21721accd09f304214489a6364af0cd1ce2ac6086f91626c1a6748e31ce388608d93843346f8971b26598a0df1fc638b309f1a233c598d60fe1acd90689d235c648739b24e8558e118225cc50d31be2d4b10749422146c8e729cbf0559be3346c8d31ae5482946b0ee1a64b8a713618e244398f628c598679160fe2245d8a90ea559b60b72541e4270e71a23a82b4bd0da254b109f136658678e330c2ac699522cceb)
(k 9 19 0x8b152254284254ab0ee0eb264c316e1c83ac7391a4f830c5087236c5990e0eb1a631c850b32bc5e80a9ce3d8538c519e1ae39c951760f630cbd0391a627c638bb38c2f4459b619e314d10738d72f43b8c707733c718bb2e43ac768cd2a46f0db0ee0721e45c97a1a625c519520cb3445485199e4f8bb1663a87184c8e332c1acc91c22ec688659822e41da4387692e35c6a9621c63aca90ed1823ac5d8f20b113a758a7176508c60c730c5c8d30cf0a73345a8e619e354768cd28c254538c62cc3ac1bc39872274264598c20e63a97a0eb30c5184d8a3116648b30bd1e4314b91ac13e698a30ce548bb09c33c3d84696e11e30c5694a0f65587393e26411a3e85899e30c5b8578d915a3d85288f16638c688e11a62849f0e427c2ccb718a13e738639b61c631c4e9861b6558d23587f1522ec4e8970ad1465b8658aa1b242837cb72541be364b729439cb50e70fa33c4f8c91462ec6698e0cf18a668a31dc27c2c49d0a92342c48f354354708e329c630b70c72344e8bd15a25c2f431cdf1543649509709b2e44e98a1b25286c96a1b63a4658e119e3b831c6b13a7382ace929c6f0ab0d91962f420ce70ee1c2538c51bc31c4e8d21ce3848d0c719e334688d307f12a264489be19a1ac5f9da10a708c619a1463a4c70af37c6c8d316614a2d44a83098e384629821a23b41ace723c7b09c59))
(k 9 18 0x528cd0730610da2ecc91863783788f1226e8d30cb1a61ca3a4af1c21764d85e9864183a85196e29c6a86c94a15e364952ac2bc32c4e8e61026c85295213e33c910af1b23f86d2fc1526c86c8c2334488748c316e6584e8612bc8d0708460c426c748ad0e52dccb0cb30c14a31c549561bc7709f0de2b4628d12bc970af0de3643a46c8c51c238c7b0d933c11e6c96e1c62c4bd2d433c6f8dd1c23243b4c30733546c8708d11863646a94616e37c5d8cf2a43645489116a5f9421ca2c4758759862a45d81ac5905908b1e4548f61763885093e0f64c8308bf13e324728bb16229c8104296628c870b40c70b46b05e1ca03c6d8e31841ac7189517a4e84e86b02433c718d31b632c6286b06c13a398d329c1ec698a3116588bb1bc0d132c6b0bd2c431c2e45598a178629ca18a7181488d0f26782ccdf1ce18e39cd11c634c9d0a30972cc5486d9a6538bb1741763548118217a5882c99612e548548521621dc1185589f32c33c5395e2ec790c10c32c4628d11722b452859152188728bb1d6508668619ca3ac2c4db1c64c8c61960f618c5388713a18e588bb1941323ac850bb2bc790bd19618a2ec652d43144e8792ac2b43b8c31c61aa37c5d8c32f422c4889f176658518c91c630caf1bc1d63849d17614e6389f1b6184a10578c71aa538e10a73ac29cdb1c615e6786b23427028ce51ba3842e4619be2ec2ec408630e6759421aa1aa3784a9860cd354630d527c3548f19e174338729320c62c4688678b91623d8ab08b30cdf15a5783144a8a111e6f8990d11c62d4a30df19c18cd515a5e8ad13e1be438618d11745f9062e4648758c711e1a25c8c91ac1a2419c6106698bb0b719e30c730e51d63346982e48b37c5d8c718c314618d11ba21c5a94610221c518cf2accb0e455)))))))
(br 25
(br 53
(br 40
(k 9 17 0x1ba39c7293e2ec668d31ba3b42702735c27c3999e15a3a4c708b04e5f8538eb11634cb70c51ae5783447389f19e608739d20e71da608739d23d87696e2b42b45b8e91ce33c5081e3542dc748d515a27c2bccd09b33c284ed05c970d51ae27c2d44b9d219e3944e8ad39c33c4f9d60cb31c6c8e516a7686297e18e3647399a1d6364324748d922cdd21c3b4758d90c319a124488bb39c2dce50ba3243249907597a2846c8c11ce0ca1f4490ba748344349d230c710cd1ba33c738e31923d8538951a233c6e8e31da39c5f85e88b3a4728c93547f06a9d633c5f8a10d9126728498d93b418e648953a435c6a8ed1421b24f8cd17e0383c8890e62e4488eb2f42f46c86c8bf17a748dd0c41a26e88d0dd21c3ac9d0c71a67686897a33c294bf32c31c668bb1ae374698d904f8c32dceb2bc24c5b87f1a63b43247491617634c7118a0fe1c4c339c670d71a636431c30c6d1221fce30d70c91a4528bf1727286c87f1ca6e82642c4491cc31c970e51fc264658952d431c9139c8f)
(br 38
(k 8 21 0x15e16e3accd18e32c27cd717a162304718a9142768cf1a217630c39cc71ae1161b4548c31d65f84f99a3b410a6399e13e1d6528bf19e538758c714e5b84e728e714e2ec698eb0da1f44689d19a2b45e8528a70e6678488eb19230cc705d18a27c7197e13e174608ad2bc1f02bcb50b52ece30b518e7686d8d51c6698769b20b13b4488d935c22c698af0d71625a9ce1822e4294428813b45488b3948f05f9d633430c658eb18a728728bb324394458bb35c2ecd90911422a4648d931c18e738eb1ca3b4d30e90d92845889933c870db1d6394344759a61ae1a25f98e2b434c728539d61226397a1ca34c6b8b53b435c758d30e6668668c127c14a1cc9718e304cf0d31aa35c6d8569ca19234ced0b738caf1dc186344b71522e42488f0e20ed27c5285e96e39c294cf30436c9915a0d935c468a10d930c274eb08733c182638e31325a9d23247f)
(br 36
(k 9 17 0x9f0e713e668b717a33c39ced15a3441822d4344b919e738d90c116e7683d86938439c5f8791a22d4649ca47835cbb0e534c2b41f4ed0cb27c6792e136284758d31922d4c704a92e2d44f86107692e458e52bc174478ad18a2bc7397e1d2354a707c1ce459d639c708d91925786d0bd1d24e8638af2fc14e6a8bf14a204cd0d91c239c8f15a1ca3a4758e127c2bc608c712e3543d9da438354768e10b933c33cbf284038310649ca428488b91d61e44b8bf1925e8668669da14a344599ca18a29ceb1925785c87b0c2314649b217230c36c99102324749ce3f8598eb0b91b64d8669921d2324390c60e6324578eb3445a87484487222ced0eb17a698768db1d234c649c21da1da2fcc72a45b85f8650f216e5a98a3b8394629761fc488a916a16a1ce3547f1ca35cc10e53342ec3a46a8fe33cd905e982758678d518211227c629d6186708458c113a738d92bc35426c568b715e448eb1826982246a9da34434c669ce1822d4549d20fa14a2e8ed3ac970bf1c214a6b8529861aa648eb0cb284668ad31c6f)
(br 34
(k 9 20 0x7186b98207d14a338c13ac668dd1a633c13e4d8410e91a46b8cd186294c70b51a62a419c6d18209b34c852e414e7489f1ba132678c51cc2ec2746f08b2fc254c708b16626ccf0d719e5b824c6716633c5f8bb03c1bc6382e14a31ca706f2bc32c5d8eb27c34c6b8d506f13e738759be0e2768d125c5692e2ec6689d09731c31c688e719a338bf16e18e538618ed27c224d518a138748ed0ed3ac678df0c730437c2d0ed0eb344698df274870d51ae39c698589be478aa1922c4658538c909c5f8bb0c71aa4f8578c7142176678de10617e6f8ed1ce37437cb10d91be39c9f21c38c758dd19239c608c31fc568608cd1a23642e45987b37c304639da1722bce30ed2945f8ce308398850c32d45d8a909f1ce314638b70e71c64784e8bb29c2704992e12e5783a9520c24e8498a11e4314738ed1d2458de1762d46f82706f8eb1546e8a515e4b8658bb1c62a48f05c1e44f8ad1d2334344251b22d411a5f98e3b82c47492a0bd3542f4e927c688b715a18e6282c4b91862845f99e338b21ae748c31ce35c2a4b737c6e8ed0b733c638658812fc33c5b82e1721a6738e91da438508c11b2578768e729c1ae668c70bb1a622cbf14e3742706f9161be32c6098e334548de196304304549a61a6304549c64785b8c115a162104409d22a4364a11923f8ca16a2a4578c11a61aa668579d61ce2146089915a1c66a92e18234c688d91ba0aa214e91da3ac6a90e0d239c32c7690e19a3ac3447192e3781e1823ac308791dc1ce308410c119231ca10e919e588309d63f858866996344718a923c63)
(br 42
(k 9 16 0xbb0ce13e5b86699e1a62a4870872fc1644f8872bc1ec528b715a538568c11bc6f818a284930f61d4670528b24f83490e1bcc70d31da3446d8df25c334304e70bf34c34cd51b6478334eb05498e658244cb38432c6a8c51ae37c9309109f2c45c8e1192264e705c9161a4bd0c919636c688bb0633ac4895e1a83786d37c4b8d706f92e244c91a22ecb914a0ca5984b9821da3345e8ad06f37c5b8bf15e1be4f8508af19cc70c71662e40af3b4c71643943507c25c5289f0c11d233c670659c2438e617e1627685a8bb19a7086589335c8f0e43541a2758e91be4b8d70c331c5f8a704993e1aa5e86f99619a3a47685093e5384597e0c932cb709c2f4648b70ad284294851da1be4990e18627c5b8e90af2641886797a0622f4870eb1920c47b05a9aa3346b9260d1166758ed1d24284987513e658ce0b937c3d89118a2142b46295e2842bc6289132c8f0bb0db1aa4b8a508730427c548bd3ac1422bc7933c33c528ca1a63ac648af0d130cc71bc41)
(k 9 17 0x4f89509537c568448b92dc598c519e12a13e6586196e33c5682218a13a1cc770ce1b619cb70a929c37c7f1941da1ba6f8cf1dc3b4718db19e4b84e8fe29c1cc6702c1a4384598df1a233c539222a41a26489b2243ac708a720437c710d40d927c738628eb31c1f0e718e3146784e1161ccbf0272dc23caf0af0a51cc0f94e16a1626f8d125c37c628e71d63b45285b88b3845e8cf1bc1ec38c8f06311e6a88503999a5b8ad0ed32c770168ba27c408930ed2943d8d119c1a425caf1b20d226ce109b34c19ccd0d330c0e91a4971361b4339721621824f8c90df2dc618e90bd17e29c628e23983b4c11d23645b94a18615e1ba3189f38c708cf2443916437c768dd17e354354af1761d63b46d93e13e2f46e8c505c9be354870d533c2e4628cb13e5b8bf09c1aa294c90db1921e8e513e2fc770850bf1da5c8a50a519437c6099e3746a8498c31922a4c71bc132578ad16e1ca428fe17630c6585e8dd0853b4931c23383346e8ea3145a8b737c5f8ed09c678af0d51ba4f8748749d61d65b87498219a3accb0dd1d2638ee1220f62b45b8f20eb2bc638bb1846f0ed19a3543544b9be47810a7490215e2847b09933c6185e8af27c15a3545a9be10a76926338b218a0d1284658374972f46785e96e138af0c91961926d8308c61825986d8cf0d724cdf1d21d631cd11dc33c1ccd71b618e6e93e0fa3b46e86b96e2cc568c51a21a22dc5692617637c6899e1da3749f19c304578294dd19e4586392e3786b8e11b60c47486390a3247f17441))))))
(br 57
(br 38
(k 8 14 0x394538718d319e4d86097e17a38c588d1016719427689d1623146797e15633c2dc5e8b139c9b0810df2c4568e30a532ca70df1ca3ac8325c38c394698df26c3246f8d91861524d82e1b2458618df1c635cb106496e1ce078c532c37c628d50df39c254d31b21be7283e4785f8810e92c4628cf19215a2aced0c918a354768eb162418558eb35c4785e8df1da39467996438314830e93b4688e30748c32ac718eb18a538d711e1be35c758e326c648fe069304388b1122204648184cf0d335c6293619e19a33cc92ac224528e910633c719a216e39c438ab18a35c3045499e6586f8658852742f4d33ac77)
(br 40
(k 8 16 0x1aa31c4f8b719e16e579ce334678c518e1a25b8728679ce3149f0e31c2324628d91a25784f8af21c2b45e8cd19c830439061f4182418b205ced03947d1fc2949f1ce1423841a86519e20c870cf13a338c52fc17a4189f0830e24b87290e26c689ae10e33421cbf15e1f44d9961d227c274628c91643886509f19a16e768c51ce1ce3a4af19e2b42705b8ca27c748c50658b2344cf15a3383146993a1e47686286515a6485e82939c170890e51942b44f8af1042fc7121c2dc748579aa3141c4419a2364648fe538618d31a2354394569da0632bc659ae1c2394c902d3641925b8618652c43647293e2b4e307f0ea1262c9ce3148f)
(br 36
(k 9 16 0xdd1ca1ba538db0933b44487099e314394b127c728ed196698d51d632ca708f39c23cd709318a184334508cb15a2f4a731c32ccf16e18a29c1a83448918a2c89f2bc270cb2c49517a3441c86b88f224728ed08f196498334a51123ac658d51ba5382fcc11a229c6121c1b61ce2f4b114e1a6768751a20b8768cd1a6478548659262f434ca71a23146784e4b856876893284308c50550c2418659120ea24c4188918a1a87588f0b11a239c66996196648658e720c32c6a8c91ce4d8bf1641c23a8ed1f435c538529da1c25485f99e11e728508cb324628ca378768c71aa3ac3046a8e71ba5883199e18217a698eb1b632c688768cd1a4930e91ca354638db1da1ca498721da3a4708710da448c50c119e3ac39c678c91b45f8cd0cd14e344af184770821dc318711121f4e50da18410e324e5194428910ab13636c648e131c758308630e51ce35c3509b194344648ee5786d8c315e2dc678d713632439c768e123c36cbf3047f)
(br 34
(k 9 18 0x1f414e6589b1041048f0c520c31447852768cf18a09c6382f4772dc5f8af0c91d63b4a70c1162324768871fc1f4628cf1bc38c7691e3282f4830e21b22f44108732c20c438ca15e3647394e2fc304658ad1322ac2b4cf18a17221c4f9d23b8c20ea2fc2fc3ac8315a5e8328772ac3b48f18a154690478c50a438c38c8f17e29c6501d052314770538fa3147108319232c7188f18a1a86584e97e19e3b88f0eb1d2324688ed29c4119c2643483299223c7683897e0ad0a43244a86a71837847852104194770d114e3344a86a658c61361da3745697a29c2dc638e714e748c519e14e14e748c519e5f8629961d62e4648b10b915a344bd19e1ce3ac9907f182074e918a3b8ba18a12e34ccb1322c4374588339965e824c678ee648d503b9967184b84b9a631c25cdf26c2745784f83e1d6354718ce18639c970cd1d63147720c1c633c9d126314bf0cd1d637c14a3ac673643b4af19608519cd529c28c6186e8ed32c28cd123c59)
(k 9 16 0x1fc1e4348b91923441709d1b63143f8a71a22e44f86a0fe2c46289318e1c21889514e328589be314bd0c93b46a86f93613620ccf0ed344718738e31da33c4e88923c3546f8b718a3b4cb0df1da314bf0e30d137c6c84e9d6538b20e212a2f4538cf194374628cd1aa39431429cdd2742bc5e8cb14e748ed07714e3345f8ed324324668d91ca3747494a09719e2fccb0b129c3d9be1923545c8cd1b2374768cf0d93048f164390bd1da0ea314970c52fc0725f8ce27c1e4274df1924186589d0f637425cdf1d6538334ed18a394748ee1621d4d10cf0d11722c4df1861ca324669da4786286707f26c24c6787493219a3483497a324770e91863aca70cb0992545a9da1d61726c86c99e0ea748cb0753448317e308418e135c6993a13e2bc5b86f26c2fc2119613a2c462992196318a70679921ca4e84e9d63b8588ed18e3144a83b8b12f425ca719e1fcdf07f0cf1ba3b8608eb20c539a22e88208718444807c970de19c28c1706f20c19c3797e1ce3b48f0eb29c590cf1aa35c6d86b8cf17e7085a9da0e8698cd1b63146a8539ae394290a713e18c24cc71c636c3ac718cb1b62fc610e70e716e758d32741c2578db0e523c8918a1a8538539d60c929ce50c71267182f48719a2fc0f8c70c918e378668c72bc29c5f8ce1c824c5e8a73ac718608873b43d0669c2182768e518a478ca136136468c91c22f47682f4b118a17a1c8932fc31c66850992344a706097a6b8538d10a71464e8688de658728ed0cd1da4a85e8f63148f10455)))))
(br 55
(br 36
(k 9 19 0x18c458cb1c215a4d85f8cb1a4174418ad14226c4787d04c9d6448758e10cf1dc618bf18435c550a42046486c8111863086b8bb18e348758aa09f26c468bd10218439cb1061324708523884e86b828c6c8d25f8a71c426c89053912318348e51c24787285f8cb1ae4f8608af20415a7291641832ce51d639c678ee1a86a8e10d51c2314690753b4324529961825f84991e1ba1a46793617624c768c51542dc2dc8317e3143b8ba1aa3ac6385d29c1966a8991623245e8ed0992fc3948f0751dc538c62086e8b718633c698d90c31c21c2478bd0dd29c649ca14e374629d610623c3047516231c3b8c539c3745b8ad2fc2ec508b10d3304709da1461b4578cd1ca324cb0cf0a11365d8af12218226c6c8c91fcd71944b8e7186364cb1022645885d9922dc6386489b1963446c8ad1023b86e8589ce4784d9aa1a62dc6188f17632ce10770fa32ced0c11761ba768d519e30c186608ed31c830d915e192344d309b2eca70a318e33c5784998a18226c9d2fc59)
(br 34
(k 8 19 0x16217624c671462744b8578e722c3ac5a8cd15228c4e8c1136608df15a32c34caf0cb2a4304658cf19c274a30f4650518e326c5f8568eb20c648fe19e3143b4739361da5385e9923c88509111616422c77172182658768e31d232c6a946196338d218a32c638d31b6374738c30ad35c2245899e3684e8890e22b46285c8ad18a32c688ee2fc5386e8b913a4d8224af12226cd70b90b9104e909316229c2e44e98a31c590e91ae38c328fa1823ac274e914e31ca104114a678ba1462e438c8f19e09326c17a7691e1d2538499962086d8a708233c1d05d8eb20c538c119e28c34c9b0cf1be3548f0a332c590b10d11d46d86398a2ec2d45194e388aa1d632c6f8e90759965e8758cb3243ac658a7354194ed0a706520ce30639da36c648768c13a42b4df1dc5f832cdf15e2ec3146799a4d8c21c616e2b4748c114e5d83b89d112758d10d31d6588104e91aa648698cd1d60da5d8a332c63)
(k 9 15 0x1921ae3845e8e233c35c738bd1961dc2e4af0b926c2e4690d422c31895152244448cf042132244110623284187391e2641e4ed1621866483b9c20e71ba3b48b126658628579c234c7584e89339c9b0932fc34c4c8ad146538b20b9176328830bd1c41f4508c31ba3842ec4e85d9ca4d8cd061176578618c719e488b20bb164630e437c1fce91d631437c758ee29c29ce10651727683f89314e3146397e0af2e4759360911761884d92e2a4162369462bc0ee2849b1c21d6538f21123147686c9762c44987a10629c2247b0cb0e4498ce1d226c7287291e384364508dd18e24ced0dd1b23b4770932fc8b1643244d86e91a09f2bc6c9c26e86519e1a23a8eb32c394758d11c2528568b91ba3844d97a16e32c6d8c33542f4384c71a229421cdd0bd354a708318e16e4d9da1822e43b4c71ba1da758c90c91a428cd91dc5f8c22082c4658bf11e24c3aca7164718638e31ae37c6d8eb1823885c8a516a28c2c4cb1c633c650e307b19e328638df11e2ec6886189b304678b20ed23c328e31f41943b48f1aa38c304728520587186505c390bb14a23437c758e71ca418679aa05c32cd70619b61a6658bb23c12a2ecc72fc33c628eb11618424cb126c36c648e71d65386a0752bc6187686a8ea33c5d90605c2947587498e204a707595e1be509361d610e638812fc37c728c514232c8f10455)))
(br 51
(br 40
(k 8 16 0xc91720a4678d51da2bc951ca344678931b2208768e213e186768b21ce2f43a4af1ba0e131c5d8c11ca3ac5d0ad2341c2394413b48308319a33c2ec6895e0e71864188922c3749313e6583046a9ce3942cceb0653a46e8c90d919e2cce109f1421643288932c104ed05c3b4488dd0d51962ec749d609d10a208759123543642d1222bc569c21b2374758758d3104488cb33427c5b8e915e1d66e8ad294a703512637420cc5172284688ad0d1052448418890cf126598d11042cc710b71d22b4a735c10a32c5e872364186658c11a24e8748a10e21947f0d31ae3ac688c31ba588658a10eb1546e86594a5397e0871ba728d70b915e254ed06e89f22ce109339c8f)
(br 34
(k 8 16 0x588c91a22fcc51961625c9ce3ac6f86a344749060c220ca715a19215a419420d31823191e1ae1b2468ed1aa16629c9f0eb176364b90bb14e2cccb1f41d238c63922364758748f2304204348758df1e45c8d31822e8668bf1ce2e4508c91847703f8df20c4f8ed17e29c478618b51d65985e8639d635c6c8db0813b41d06a96a234290a716635c5f88f1821a8e20649da6c8d519e3442ccd30790cb13e508830fa7486b8c315e2d46783d8ee32c35cb337c334538c105d2cceb104314648cb182354668d119e126698698970f2324678b90d3284304b53b4234618a13642bc598bf09f30c4186699214e5a9d213a20c628b3077166498bb05512233c5787d29ceb1642c45f86799218639c748eb2cc324588bb35c24ce30bd1c639c6b91e176176758e31425382dc8112a3046b8c332c3346c8c90cd39c758e320c65)
(k 9 17 0x598a50a91ae2e432caf1862cc650b30a51c23345c8b31860786a0b30d437468906348348dd16a0d27083498611a668364498d25c8348cd16a184184a51825782f4cd0d3182578374588d22fceb0b30d22ece106910a618658dd0893847694a1d62c45d89f19e3b4b90f412e6186f8c31da1e87096a1c26e8eb1f42c4708569c6488b2186186558549c214e698449961ae32c911820e51ba3b4832ec2bc6096617e24c618cb1062cceb0d5166106728e91ba15e37c374c71663b87083d8dd37c748b31865386e8b510631ced0c31923745086532c5f8c209f0c62cc3d94e1b22845a8dd1920c6344b10e40e4c50638c62945b8ab13e16e3d8c20c25d8648cb15e13e5085a9d6448618791921865289109f3742ecaf0b71da7593a15a16a758529da3542c4dd24c5910409d234738a517a4183848308731c2844192665835c8b1a62ec8f0c91a636c6b8eb29c21c36cb51d60c2738c90d2598478df1c61c237c478479c61a81a90617a20c598a50db1c2478ca1962bc648bb16623c23ccd164390eb14e1966f8669d210a32c678af13e708659da0bd1566592615e20c558d30cd3243ac7690a5985e8cb1266b821ce10ed24c8f1043242a43248b29c768e316218e3049d1765f8eb0f629c4295e17e29c418b327418432c5388f24c5996a1be188970931c23b46d8e710a2748b1a6304548bb0538b3196308b10650e2498c133429c3a8891661061945088d186308bb08d09321c3a9a6304c70f455)))
(br 59
(k 8 12 0x214648488250720b229c3e93a1d43d0fe0c715e2c8170520d46107587a1be1822acaf184384758e918e3242e8fe208518c713a3ac274629d633c7495e308608d11d64b8184ab18232c0e8309d61e8748579d634c1f4e319e4281844e9d636c33cc11e44503f95e394548578a934c2bcc10cb1821e83f8a510e214eb05c96a106758bf1923089a16a3246985c9ba39c34c678c517a3445395e1d218a374ed1aa348364af182152638d31a24386685e9a6304678749a24883147f1a22f4548873ac49)
(br 63
(k 8 14 0x1ae166324538ca0ca4a81483523c3ac4c87196e2b47490611e39c6b8bf14e2cc7d0e50bf0a72cc648ca06a2cc4792a14a194304af0e51ba3486e85a244830eb1da44892344748e720c5e8344690d1204bf08311e768748c735c284748d11325386f8c11d23b45c8db2cc6489a1d61ce3ac350bb1be364758b31922687183517415a2dc648ca2287a0d91d231c830d923c3b4188d529c394bf0e91922e46396615e1d66c88117e2cc6489a1ae1d2578bf1663486a8ed06394a3b4d711e17e35ca7192384a11042fc748578c13ac6e831ce929c6482086c94e708449aa1d22fce30bf3b43645f8a31924785786899a3ac188852cc51)
(k 9 17 0x1f4bb0610aa5784e8811123541ecc71ba1aa3e9460cf1542086a8dd18e578cd22c0a26e8cd19e4882687d04d2cc31c678b115238c708eb20c2cc710bf0af2dc738171662c8d727c2bc2bcb317a2b4104cf1ba37c344539da10629c4487135c719ce3ac6d8d119238c6f8dd1aa13e374b31da0dd284739ae0b81eca11021021ecbd15e13a4297e1be1121c4619661ba2f45909d1762c42c97e10616a269da0a115e418bf38c6b83e4b835cc71be18e2d4669161ca2d42889d0b51b4a305e8da0d27392e1c639c708dd244274698e517e36c5487d21435c6f8699c218e718e5154304274e51da638df082458a90af1ce4b8578dd12a36c910411121ae3244d0c7114618da0920d436c450ca1ca2c86589a4286389d14e18e648bf0c12c43d0639da37c728c11c22a81e1ae1222a8648c31ae3682a82a8ca1c82a8a31222c85485514e33c5887a12e18e458a30d734c588a206d3b4410c719a34c6c8db0af11233c5a9da2484e13a162288738ed1ca2c44d0b10d42bc648d70e434c668b515e35c450d31ae36c2bce504d39c4904b98237c728a91541f23c29c658b30d323c274830eb0a46c8bf17629c710b1176394538ca1622ec2ec7120c4908b10a2747d09d34c758d11ca2f47112a20cbb0e72744919e1ca4486a0922cc418a717e308354748d11248316e304528d5184708ed1ae15e5985988914a538821d23b40ca0b88f1060d4490520d21b4410e43ac2b44487294e1ca4786a1d63b47d0cf18a2c4538bb1943946f8e91ae20c7683a1da2bc478598a529c411543ac1a8e71da0cb3ac628e11da2a86f8eb1da2cc4101d1962cc4188a1e86585790612a598bf07094a204658dd2ec4782bccd29c2bc20879344510d71aa204588bd1922e439c748eb19e5f8ed0ed0c72fc6f8cf32c32c364a519e224a70cb1be4786989715e3acb313487)))))))
(br 23
(br 55
(br 36
(k 8 18 0x38cc70508c92ac83079182758d108334c6790621c748eb1ba3242fc6895638c6b9761420cd1e4609263a4698ab32c24c548ab1963445e85930c1ba284618d52ac658eb09d1ca328610b2344a31ca528911721767385b99a2fc1d23b4c10a3394334739b25086c8f218e5a8688e919624cd70e518e18e2b49d30c304eb0639462c4569a63587389d16a19e30c6b8dd1b22d4c10b71827584f8d71da364629a60fa30c738cd3947b0dd1ce2d42ec659ca0ee6684e8e5364334729461623644f9a616a3746c8b71ce35c529d64d81967198e126214518a9142304ed06198e35c528c51aa748638639262f4b50930b232c5e9a60e3294348d705516a5c86193621ce50790ca34cd922c304678a91a220434c729161aa4f85e8ea14239c6594e17a35c65912116308658d31aa1126b8e72c423c658e715a1ca508658c91ce418438cd1d24498e31473)
(br 34
(k 8 13 0x7686b8c537c304e90db1d21727699a0db1da669d60cf3a4768ea4985d8cd1a61761922e4a31527283a8568830ee458d13a43345b9d64286b8db1a219a768768d71a233ce50b918e274758813a4a10df0c53ac2dce90eb0b73a4cf0c319e34c668669b6768698eb1ca6e87587317233c5a97e0ca25c558b935c182558eb1b66a97a0c11543f8758a909b28c649ca12e3546786d34c20c628b112626c670588d618c850811362ec518631e43143a8e6738eb2dc638a10c11fc0c65b8a12ec4b85b85b98e2846b07f14e0ee418971b6668338df07933436cc11a6498669461724d80e8c51cccb)
(br 40
(k 9 18 0x6c8e51c610e708eb06d35c668308c130c2540a84790a11e3a9220d71c6384791ca19a5d8fa17618e65831ccb1ac394669161d62f4830eb17632c850eb24c5506b94224c659365b8e513a11e629a23a4658e131c2743a9ce1866a83d9ae16a3146a8c31ae4f82846d0b5194bf02c865384bd05f9d238c31cd50c72741d0e11a632c26ce31a214a6c85c9d22e8748e107938c5d8fa1aa186638631b238ccd0c412a38ccd06731c3549d0e11da38c5d98219e2ec2fc8113e126639b21b230c419ca0f22d45d89710a244d30cd17a2846c8c71aa518284528d715a26c394b93b43946b8ad38c669161a86c8669d618a708d706231c718cf1720b726c4b8d71865e87189d17231c6c8d218e3046c8eb24c3a4384b71d622c8507592a294668c518e35ccb0f41562e4609da1b26386c99618e32ccd1a610e204608cf17231c6485c98a748558699d26a83c8c11a62ec4b88b18a708618b50c92443b44f9a62a45d9ce06319c1363396e1ce698c13ac41)
(br 32
(k 9 22 0x4a9262a45e88b13e3b43b4638ea1166787583b9da1086a8eb29c6284b8c9172146408eb03c5d820cc10cf34c28cdd06c98225c698cf1cc284699d60da27c699722e81cc790ed22c6c84a86d3043905b9a631c690310638509d62ac6092a2f45d0638ba3685095217233c8b0c72046706498e1745487585d27c1522a8749823243ac791dc2e4691023586e88f0748ed2ac618dd1ec37c669720cf2543a8c514e3981d25091632c708679461acc70550f2758c20c515438430ced22c3b45886f8c2608768121a4176458308bb3041b0c50ee22c5d8421522544284a8a919c3b8ba3283b4628df112294b90a51721ac4c8e11926388f1561ce384650ed2042a45889514a234668e733c6a81cc608aa1b4528650fa758c60ed1be3a4758c91aa1d23a9260c33846885b86733c33c639ba5084b8708e931c3a4cd1aa2445186789718a6f86a9a619e31c769d66582c4df19216a3197a0cb1e42fc7498219e6989339c59)
(k 9 19 0x17227c2e4bf1963745483482909d1825c906106294d105e97236c638cb13e314350b911a14a5a8c91d633432c871dc2743b94e19a2dc6d84b8eb13a628dd26c1363a8c710e388ad07706213a318638ce0e6608ca13632c2dc669a62a43389d2242dc688eb0a538c950344a512e162328cf12a1ba628c732c2dc4d97a08b37c930eb0eb28c09d2845a846354b90913846485b8fa0c6668558e117e3545e8459961f4c30649963844993617e3246a8369963b4628bd1cc1867083597a314498d21c8e71643446b8cf0773ac2f48f0cf19a5589d0d319a3acb90cf0773ace30cb1263acc70df17624c334cb3041be2b4931461a2428cb37434c264df1a24b85f8d3162498cb0f219e4c8488d52ac508659620e6608679a60d8bb1861421ac458b114634c618bb03c1b430cb50b137c394a318e2ece30bb18e18e67826ce32745d0bb0c2274678518cd2f437c6691619a2c4488bb3146b8c72e4350421262ec1aa499d60d524cab06a9265c8cf1a20c719e718c30e337c2e4719ae19a374eb2841aa758b9176428304ab19217e33ceb1862ecbd0df0bd3ac728d5186374568c50bf1867687697218231c5d9a233ccb0e455)))))
(br 53
(br 36
(k 8 16 0x17e25c668639b62f49706c1366794219e144528692e432c6a98a2b468825ccf3a40ea2042899e738768e50cd1a62e4770e51fc2e46d8d109b33c9718a08a738f61ce2b47685698a2fc678b507f35c6a83f98e2bcc30770d52bc20c289ce0ee678479ae19e2f46698e0b134c598db0d33b45486598a344970628cf34c668d91a231c478e72fc930769d618a418678d71a23646d96a14a3945e8d52841a2638c51da354bf0c11da15e758d125c9f0390b11d2354488cb3b44c8b50cb14a08a768c91541140e4cb18435c5f8ad1420e42844b92a20c36c5990217e6584b9920db304b91a436c65827cc13b420ce50d11da2a4619d22e86a8d91961b23046a9da14a728658b918673830ce5116748a2438b7)
(br 34
(k 9 18 0x348d716e27c4384a99e0ce1ae4f8c319e21c5a97208d334509ce146324508d90c730ca517e07b334314b918e0a32e46a96e18e32c758d125c1aa499a60612bc609ce0cf3b47494a2c8d52243349514219e5c8ad0c7172354c506390e6e8439a219e142439d21d621c338a517e61849875142738758cf0c51a2394b90d3354b70a90e73ac5d8b31a21ba1d65e97226c39c638eb2c49f15423c2943d17e1e431c728a51a62fc9d0f62cc3ac5f99e1a62ec3a4729165c83c85295e284649aa31825cb70d9284758cd04999a3985093a18614a25cb719a638ba0668b73a439c9b20437c5f8e5274698648cd1a239c758d325c334cf0af11633413e7494a25c699aa09319c678b71460a33949f10e0cf3243b47b25cb90e91ce33c6481b08730c30c4b8619ce2946689b2dcc71440d224c5199a1cc33c318b72bc364870e91da3e86c8ed294196438d71be2fcb90cd1b237421c6c9ca3b45790614619c2bc6139c142658a916230439cb325c65)
(br 40
(k 8 17 0x1a21d64985090e15a6c87293e0f627c4c8710c728c569860c627c439960eb24c6197a27c738c32e4638638871744a8739021821ae748df24c6a8338e71aa1ca35c6a8e730c3f8af10e6584389315a648620cb2e4698bd06297238c748d708f15e6986209b31ce707918e668a52dc2dcd70ce2dc638d530c314710cd3441ca37cb72e438c768c60c618e6189f39c39c6f8e51ec35c31c5b9be172718e724c32c1d4e71ca4386a1da35c34c931a21267386b8c71ce3183f867172618748d7172344870d727c35c748e71d63b46296e16e6482dc5e8ed194568c50eb27ccb10425c638698c31d61c65c86599a26c5296e2b427c2ccb71f418c38c9318e30c1267596e6287586399a364870f412a27c688719164b85e8d91e432c610b510e39c6b81908b1042844a99a1a62f45519ccf)
(k 9 17 0x769262546e8ad1a218e748338af30c0e66189333c1a64b8bf15e3d83b86195e3185088317e25c5a8c527c3b43a87499a438408611762a42f4d30d21c25796e14a0d5244528c60eb1fc4786198e18a31c9f17e1822bcd50e125c6905b97233452837c970fe348688c319e488668e62e98e3744286715a1c225c650ad2943b4950db07333c328ad2d43342143a9ba294568ee19a1a4608a51a65b8698af0e319c5b98a1c819c5b86492e6f82bcb91221e45f9c614a3341c9da12226c32439384351ce2c8658b31c230c5d8c70a30b9192458bb0992bc638c61ba31c5b8ba03630c13e3b88f09f11e6a84888531c630e11d63b4870a912630c688290b71e43883b9721a423c631d4628b71ba33c5698e16e4a8d115217e2bc630df19e3749f1662e87a0842cc3b4971c23042cc618c933c33c638b337433c32cc3126398648cf0c517630c679c210e728608b135c768ca10e3443e8c518633c3049f15a18e5b9d60cb27c314b717a2cc5d85b9a230c2843a99e234499721c8aa0d73ac1ae31c9f09f06c3b49316e33c738ea09f0e4990df0cf0e48d0b715a3047490e14232c6a8c716e18a4f86f8c71dc23c4c95e3187683b8b712e1be4988d0e427c1c84f8363483445a97237c6e8ed1d42dc30c598d30ca234390971963481e15a1dc678c508b16a5b83b8f211a738c60db17e498ad19e30c3049f16e1862dc4f98a1a62fc630ed1ec2116419a2dc7b09f18631c2cce70eb2dc690392340e4870bd0eb2e46086699e1ce4e85687116e638c630833c518bb15e37c37c9728452833ca114a25c7716a31437c578d30c121c36c9718a3a8578c7334154b705e96e314568498d133c24c529ba1da3ac870eb1da3d832c5930c6717441))))
(br 36
(k 0 0 0x0)
(br 49
(br 38
(k 8 16 0x518731aa2cc6399a1ae18e1ae509d61a6738628b53948f05499a1d4cf08505f8db1926991e39435c8b1465b96a2a4638cd0aa274284639ca0cd384658ad28c07a698ed13a758bb0ed17e34c668e11ae4590e0d919a458548a10a12fc5a87d11a274669ca15a33cd329c548bf19a6a8668ab17e758ad1821aa10e24ceb15a304730e71d6478394ab14e2cc5f8eb1823547b05f9a63247384796a2ac468ad2e42144488d0851523049533c14e394a117e22c9d19c17e35c731563545d8c719e0e922c9d09d116394639724f8398ab0e531c394650ce1ca0e123c7b0e52048b0831da32c648d73042f46d8609da324304e91c25984486b8e1304eb0e114e39422cbf1ce4e836c8f0ba2fc428709462b4384cb2e47f0d30ed3546b8db07b0b7144e70d533c1766a8a33941ece906899a5985b8a31a23245c8d53ac6c86686b8e61fc63891304af)
(br 34
(k 8 19 0x5f8510bf1b4c706593e658bb1ae31ca10cb28c5686c8ad0d4b90e517636c328d12942e4738cd3043046d8cb1a26e8304e51da558658e71d215634c6b8c70b51b265972172588369b63040b0cb0c13a4364dd0ab3946993a1623b4538748ed144648638ee32ccf0739320d2144418cd3b4344a50832f41dc578738a529c5c883324334559ae18a33c5d8cd2fc2d47291e3d8748bb1b634420caf18a1b639c910cf1722886d891083334ab0418a72bcb1066922284cb0cd324d506691e2fc288669922c4264668e715a418d50b71a636c3e89935c7683349919e3645a8ed186659d616a0ce254254af0ed29c2d48f33424cbf0a333cb3)
(br 40
(k 8 19 0xd30f27382b4df1b228cb907914621ce10a314e1fccd07f08f13a339861be3b4a509f0893b46f8d511e1da538e315421c538e71f413a29c590830d41fc21cbf14e3291a2745a8c710e28c4f8651ae5c8ad0e314e13a2b45e8a520c6b9420fe1ae4386b94e3e8598e91ae29c890c11b237c698a323c310c71763243c8cd0ed28c6c95e0b517e5c8cd1ae2bc19a758ed1724382c8950b10ba4188924415e768eb2941964488f17234410e7692a2845682bceb1be29c651541a6768719d637c7d0e418e5b8699422bc668438a722c31c668578c13546f8d91d63a47f05a8e71745e86286396e3685286a1424e8ad0ed1d64a8ce0ce21c538230d515a5b8af19a0cd3a4698bb28415a3389f2f4551042544f85685292a1c4639ae14a1624a8c51aa578508d519a3847590e116116334cf0d5284568c519c2cc2cc418e11fc7689319e0fe23ce32dc364688a10ad3846a8af1c618e364e929c3d)
(br 32
(k 8 15 0x6c86d0ab34c548c10cd14208415e1e97a39831c7328c3643846c94237c6993a18e1ce3b4708ea3347f05a9da37c29ce719e4890e2fc5b8cf0b127c2dc2311e19e3a4588bb2bc15e748621d23545688f13e35c4397a182284708af29c19c328ad18a2dc3ac4193e1a63ac8f32c3846a8eb1da3a420cd10c12c4771541aa328730731165085387715439c3f91a0ed02c698c319c304758b92d41d64082108d14a2f45399611620432c8d3847905d99a32c2943d8b337c37c608bb3843b4d30ed0ee678408b13ac3d1641564f89d0393ac324738b51b46784590e1565d8738d70b732ca10508d732c598e11b633c7598e0e117a418418f2324509722fc61)
(k 9 16 0x1860ee1ba4195e0b72e44e94a0c11dc730731862fc6285794e388538b719e488768b719a384870e91be30c708a71942846483f9ba17e618194693847584299a142214a50670c2578618db1ba3ac698c90ca2fc7d0588ca3ac2945c94234c64830c539ca3ac7695618e5a8c51cc2d428c85142174910a718e14e1d66397e30c1dc5f8fa18e37c758951624883c87d34c08c3e8a307195e39860922668e10d516e1aa518b117e31cb90d117e2dc4a8a32942c4690f4590679a633438cdf176132244264590b11a2409d61923342e8eb31c334d50a718e1dc6b85093e2dc479822cc2a42fc3a91e1a43c8668b215e3e86537433c5b8dd18e394578638e51822c49f0e1192438708a10e519a558b117612a264509a21aa408509820786a8a70df1dc578f219634c5d8c111a1ca508b906c374698a71421a62f48318e0df184950cb142448ba1a84386186e97e3546b8e31f412a1a8dd29c568668a316e27c1f4b10730fa5f8b2718e11d621c148d314a324204790c10d23545687a3b86f8a71da2b4678dd0f213232c5690e1564f91216a3842d4eb0e31c2508d30952ac32c7097e478588708d523c304568cb21c33c3ac872fc638b70e11dc3845094e3286f8758a72fc5785698e2ec374538af394284870ed254830e455)))))
(br 38
(k 8 20 0x6a87197a2c424cb70d51a25587183e9ca4684994a1da4c97a354ed1aa498c50b13a4688e71b633c2c4c30eb2dc1665e8d52ac33c738e92341d2418390ab18a4d8c9294166748eb11a33c99114364334334e71da394678d11d6418d30559425d85b9661d221c35c6c8ab2dc8b0d11d63b4739262882d45c8e910e758c11a236c67868986186264ab1661da19a729160953ac748cf1c6398ea1aa3246c86c9860c7394ab0ab17230ceb0ab38c2ace90cd39c12e2fc8b36c3046a8b50b5314738ad0c7334930970b53acb71a439430ce31722b4394668e319e7486c93a30433c728e71c655838ce9182398224950b92f42dc718ee3b4eb06c9861d6698c511a6a8f613610e6587f0f60e61eced07b36419421ccb30c39c759561ce3ac6c8ed1964289915a3045d)
(br 40
(k 8 16 0x1d22e4558e70c11b216e6f8599ce12a2cc5e8d115a2c4eb1ae136769260ed0652a4689261c4559861425d84a8768d92e43345e9d22b437ccf0d91962b4c30c91d23b4930bf14221c61956458284e70e5194568c50551c23ac668c9172678d91ca5c88914a2ac3246512e3042acb30cd33c364738e5204b70d11ce3b4508e91d6498668669d2364758e11a23b48720c15e24c739661262e4d717e2b43845c8b71ae224a10d71722f46a8e117e3285089329c2dc628a71523b49b0911ce21c3489b25419a598cf17a2045c8b11d63147689d20c7b)
(k 9 18 0x2dc1ec458c703c4a85983c8a924c6182cc449c21126f8c518613a344a7104ad18a2dc598cf1a60b11a239c93104cd172324698b31ce33c7b0e72ac77081156186398fa1ba1041dc63862074408508da1be4a8568df2f4599062e808229c618f61cc384208c320c3244c8e116630cab174650b902087099e30c831662ac21c618db1cc1b25b8d318638c598f61da2d4738d91860e30f4df1a2498ba1a8548718ad0f63b85c89b18e2246d1661420ba16e548d118e2f4130689262ac770c319a3b48b10216e368821c8408349561741be348c31a6498578c1176334698d50b13ac748ed1ec19a558508f6196618618fa314568559ba0ab3344587b36c38c598db1363345896e0dd174568b124c390730bd0cd284578f60724987183923407233c73166072499021262c46386a8c7314568dd1a4186398529262ac38c508bd1563d8b31743d1642ec37c930e32ac618638e31762f4548b30f415a3b8bb1a231c3ac9517a2a4598418cf0c52ac34c648b315238c9b1861da37c619261a83b8b316231c3117426c598d709b3a45885d1d41086685596e30c2ac618ea1662643a9260b71822e86d1164385b8ab1264088211610e324758d31665b8bb0dd18a38c730dd26c0c432c8b166618758df15a2ec718cd2ac19a6f8c90df186758e324c3915421c688d51ae18a6f8ed07d10e748509ce0ee32c5c96e12e2ccc3099196324698b333c13a558d109536c618ad0559265b83b4951b61f430cb718a3d8668d31720e62a99e2c82e439474956204398f617e324568e72cc2fc558668bf1563999e30419a398c91b2528c21661421043b46d8b24985686c8fa314730738c5192558c713a4d85e85e96e1ce3b4a118a2cc831741ec748739860f621c608eb2cc658658db19a16e738e90a53ac930932ec32435cb32ac39c668d51ca3ac830eb15e3a46d877126324658bd0932e47319445)))))))
(br 49
(br 34
(k 9 15 0x1c65f8e70e2264608609da14230cd515a1aa2b4971ce2cc3a4e50e535c9f04a97e35c5799e1061f4c70638eb27cb707c39ca70b51a61da39c970e602e7587595e19a36cc70651562fc0b8831d67286982a4eb2c4304758a9334568738eb2fc2c4669ca0f91e11e35c4f8af1b615a36c659ce2fc2fc578a116e7483048b16a2dccf0488c722c578730db25ced21c19a1c6758cf1a62d4244c12bc6c8678a50e21ec33ce915a304bb0e319a214334b713216e334e91a22b4730448a12dc4c88d18229cc70d314e2643888515a4b8ee19e1d25a85a8e627434ca908515a2d4970b52bc1b6398d31aa16a094971521ce369820b70da4b8a93942dc2dcaf1ce25c6a9d607699638c32c6b23c2e86b8e530432cd50a919e29ce931c1966a8ab1a23ac7199a378304c70b718e30cd90ed33c3b4d70719822a4588c319e7386c85b9421c6608b1166728528b30c21aa304bb12233c418b13a413a38cb70cf11a5784a9823b4eb0a715e35c5f8b519a17e3acc30eb1d2469963247f)
(br 36
(k 9 19 0x6b8e51621ac4a8bf15a17e186304cf1ba26456835c39cc919a608911ca2fc5691e1d24f8b705c18e658ad1aa0d33542c46b9823a424cb51323ac6192e1ce25c638e515a478b707c25c458e512630431cb31b218e25c579d216a22c608a71ca344d30bf13e3946e9761b20da698e508b31c1ac688e52bccb21c374678608748e32bccd0cd1cc304558d131c6c83988516a2bce50a71a26983345f90e1a4bb0c10992bc5b8d31da758ee304658e929c304c30e524c30ceb17e1022946e8cb11a2e4649aa192304290bb18217e68952192628538d517e314619da2dc2bc3a4831ca1822bce71ba1aa3ac718dd2ac648bf184196304ed1ba30c6b8609c6152738529ca12a2fceb2643b43743245f9c663832cc7182738738d5364729163f839ccb06a142768e30b218e2ec648658b22b4bf0af0e730c648a51aa3148306a97e38c648718cb30c628b319420c5787497e1a22fcd50d11667685e8ed35c15e3284892a2242bc8332c8716e0679d2418c917a2fc2d4eb0bf38c2d4b305f89a2b4388593b46892e1a635c6c85b8ad1ae7185c8c11a62d467858916194e70cf1462ac5a9da15a35c5f85f8b26886c88b0b11c4329b6478618910912ac186769a621c33c4689d15a23ca50cb19e34c728d92bc3b4268c719e364728e333434c5086506d1341048339ca70568ab1426885f8c92a4468b70728e6154438910c11c65794e19a234678bd34c182768e71c6394b50eb1b638c728d92647709c3ac728d11aa38c21c388618bf20c30c8f15a1a80b8cd0eb21c488af0a110e2b4351dc28c388d515a0e8658cd16217432c529461c414a658ed3042fc739322b4590c31aa35c6c86a8c139430c3989114a718e71943b43a4769061063b4e71a21726a8ad0cb1ce2ac354d129c3ac5d8ee1261b43a4758fe2c4bf1046f)
(br 32
(br 40
(k 7 14 0x19a08b3b48708727c39c8f08b14e27c23ca103c0f43c8638aa1d6384970cb2bc368698d91c23348b1bc32c748a51c209f3a4a70a1354cb1c233c668b50e62e46a9da1421964597e2cc1da4591e338af28439c8b0a7334334509da37c32ccf08b2fc22c870ed19e5b8678d706b1926f85986b14e33ce70b73ac6892e02e15e33c7690619e2e46597e2cc670b71164784e1ce1ce30ccb0e73446485a8cb3a4334eb0cd3b47f)
(br 46
(k 8 18 0x33c379962946b8b317a2b46798e0de5b84397e1661525f82e10e538cd0439ce35caf0d91ca196708c90c10da7385b9d23f86b8d916a1ce378d30733a49f0b707f15e1e8578c71842ec550b31cc770c30c31bc1e8650a70de3986596a3246b86c8e719629cbf0e919236c2e4e717e4b8398a31dc22c870c71ae364669420ee3046785690631c5995e1387386187294a63864912162678e10f61061b23846498e168638cf1cc4b8669661ca3b47390230435cab0b317634c658b52e467)
(k 9 18 0x3b47383b89111e25c2dc6f0f40c4508b515e1b2728c11923f86087b15a2dc5f8ed0c91661823b84e1a63b4a70d527c3445692e3c8334b718e2644b8638c11fc569161423b41bc6f8b329c4b8bf0cb146264770ad27c29c598c31922fc658fe1da1b25091e3983ac9706196e4182dc7d15a2546f09d12a2b4a10e114a37c768f21d637c668cf1a6354708a70f4670c90c90e929c324ed24c18231c6f11e29c6b0768a724c0708d2cc0c936c9319e3447286211e166538b10a1324af0c51a219a7485a8d13ac334e51da33c7709311e19c0ce5f8758de23ca10e92bc5684617e2c4748d10a73543446a8b919c4f8ad2f419c3ac6f19a31c5d85d95e0de5383793e0df29c678a30ce0ce558b70a72bc2e4758ed23c270651dccb15427c6784c8ed0f63a439c748d71d65b8ad1fc3ac3f83685c8fe738ed1ca4783946996e2b46a90e1a61da1aa419763242245c9d63046886483698e658ce1962cc538770eb16a0fe658e507f2e46503296e6483f8539164686688b2fc0fe468e71921ae5a84597e058264d71be33c3a4b51d63445792e1ae15e6487596632c469560fe0b73945c97e23c768d706732ca10648ed31c3b4c11ca33c304eb0771ca33caf20c271343ac7287708f334459be354728cd06a94e578d718e079106578df1dc23cb708f33c270e51b233c478df21c1861e8d705219a2ec790b73242acb50af2846713e1ca3a4758e10a739c354728b515a418748b91e420c668a5234394759563247f0a50ea15a5e8449aa1d63547291e11e648659c21c236c6a94e1aa3b8448db18a284688b915a358de2fc61)))
(br 38
(br 30
(k 7 16 0x31c738b704c98e37c5c8b319634c870639ce34c6f8679d635c8f0ed1d22ec172579d637c648fe0c93b42ec659be25432c2e4ed2c434c639ae16e7382ecc73a46085b8a13ac31c7599a338871725e8d514a32420ce10ab146768688ed25c33cd704e8fe19ccb08b0c725c3a49d0c919c28caf2fc2b4768b91ae33c22cb1196478b30e70d7142324a318613a294e10d51ae4685799e5384e1ae3b43b4d319e1d66a8df1ce3a46486989d38477)
(k 9 18 0x1963b45690e10e3ac830872dc20caf0b915a4b8658ce0c11da338970cd1fc569660a118e3387f0e6132144eb2fc354688649be192738e129c39c768b11c24f83244f98e34c2b4eb1b6478354eb0bf17a354e507f3b42ccdf19e18211a6f8639963b4670691623545f96e17e20c648890d91d6588d515a478284ed186344970a111a324a708518e34c2646c8d329caf09c37c3b47596e3b8728e70af1ca438638b711611e578bf0e915422c5794e138728598bf21c1f0a91222ec9f0e51ce3ac688e925c394578ee172186708739961ce678408610a2304e908935c394df1b21ce35c5f9d636c648fe16e3346c8758bb172364df1821b633c9115215a25cc505a8bf2dc5584199a308569860b5172658d722c324a719c2d0bf1023b4568568e925c2b44b81f2dc21ca70df0bf11a284c70a1334608538a933c670870d71966f84e8672fc39c970d719230c5f8673b410e6699e0b121c418d70e71863396e0a33b4528c719a274154cf29c270df1a625c5a8738ca234772745a8a50c32ac148650bf21c21c510df2345085f8d11cc1945c9ae3247f15e16627430c6b8e112e638ab1da1425c93e0df1b2588870e728c6d8e523c310b31da0ad37c8706690e4f8af0b51d23b4758c51ca0d63a4598ad25c6384f96e2bc1f0708a12fc3d8c911227c2fc70986182688ad1fc22c2c4eb1da3548f0678a116e36c3497e27c588d11aa25c608c315a338478d71aa33c638b70e922c30c6b8cd19e344970ed19219a21cb311e338508cd116154bf0759a233c7085e9863247f0d50b92fc678d72bc37c4b8bb06d34c6694e138698c91561463345f8913ac438d71dc39))
(br 40
(k 9 20 0x6686784c8cb1c63785891e14e33c5a86f9161da3ac9709c37c678a914e439920f21cc4297e1ba29c378970f25d85b8df17e29c4389720c56839c5b8cb07c294970b51d625c6f27c374738b308338420ced0c31a239ccb0ed29c568678bb14e5f8588a123c6706716229c5f8e30df1d63b46e9761c23ac5f9063f83146716a23c5385b94a1462c46687690e14e23c419921065f8ad0d42b4768608bb164170538b23145f82c96613a5c84e9422b4364718e92243644490e16620c568a70c214a29c6c9121a8538b713e3e85691e118418cb1662dc24cbf14e2bc29c4990e23c3f8ca1ce1a6334971ae15a32cc70c91da3a4870d312e5b87394e1a63746b91e2bc29c5a93e1fc6b0c41ac3e8911062b40b5324418670d4cb0e31aa2f43e8ad05c35c5d8c915a3287587316a388070cb0bf19c590cb0cb164568620d51c61a8ad0d5194af0598d71da618d515a42806737cbd1aa458af05d90a2f4cd07690a23c3596e09522c5b8d511219a22cc315a344cb08c2fc32ce315a1625b9260e11d26382fcc72a4518af0a31962accd07d2eca10e42c453831c7d2fc59883041986354538ad1a232c598668769422f4bf0d42dc738ad03a35431ca10910d25e8cb0ed1961a45e86a358768c31961a2358b314e19a468518bb1a4568679620d32846697e2c8638bb1b2106748479be11e21c25424c8f39c23cc707c1a60f88311e4b82ece714a2d45785893e11e6a8c518e29c1a64e8a725c0f19e3a4950b23146e8b9192354768ad1962cc2bca7066906508538e21622848f19c13e2b468906324588568d132c3b4e30c32943a4bf0b71c634438cc71ce4785b8e329c6f08c3d)
(br 42
(k 9 20 0x498bf18a0771e45c8690eb2841d0d11aa3e85387493a2cc5d8b11943340786684c93e0f83586509523cb71ae1d25384785d8d64b8304e91a638c6f8498e319e314768ad3ac5d8ee1022842e84e97e2c42c48f0eb2546708c20c338ad0df1d63c82fceb25451831c6b3345d81385f8e3172354672c4591a6374478cd0b13b45d8cf17e338170bf1da0f26f8bb1dc2842fcc915a2ec6698e1023443c8718ee264af0569c23b44794e1c237c1ac3c9da3ac5d92e1ba19a498cf0d638c29c6799614e4b84b9660f6354718a12dc1e44b97e16e324508e31dc29c648648ee1a471840996578588cd0a30613343d0692fc6d8ad23c270bf0f22e46485086138c2843c9862b4204d50b91d629cb11bc1c2448a10312641dc498a11e4374689021862c4610e51c23490e15238c294d11862ac5d84c99628437ce127c350a917a1be18e758bb07c578a70bf14223c2fc7d16218e618758e9224568ce0c30a11941f09f19e3748915a4b84b82c91e172358ad17e0cf25c6486b17e2ac9508f0dd284498cb2242cc5f8d51c617e4786b1f437c36c354cd23c6387196e11e4b83e97e3284e0d11f4164bf0d11622fc6b1aa38c5686082c9961ac6b92a0e51d65f8d51c629c6505097e354568e323c304678dd1d6418de12e1941946f0cd0ca5782fceb0f42dc790cd09f1a22b4eb0df194334af08c3343b4b721c2dc2cccd1c6314730d11aa2dc708a72842dc688c5112254d71dc39)
(k 9 16 0xa70bf0d43145f8a91ac598768e11ce0ca7490612e194598bf06a2bc7105f862996328438bf1ac21c5b97229c598ad0672842cc6b8e219e34c6c8dd0b715a768619be0fe184e920c2303514a1ac1b23d8528cd2ec14a4e9821ce558461cc771962cc4989f17e3386686b17e638334671ce5787189f2dc0943c8768d633c5f8ee0cd122768e3186538568df25c2b43c8659be0f25d87392a32437c6597e12e5885c8af0bf274eb1fc1ac5f84192e2cc2fcaf0950d647834ca11dc5886286b0ce2ec4b99a0f630c6588f1662b4b70d31da384a709c1163343acb70b71ce4184615a3b88f0ed29c5f8de1be2e4718e107f30c186324970bf1923f8d20e31d6578fa19a2dc25cb518a284428ce1a237c254ed1ba3ac6292218624c5094a0e11ca3b46e8ee12218e3546e8bf1844b8de12e538578769164f832cc30c32d4378349421861e8758cd1b64086f92e304568ce1ba354728e119217a6f8568c11aa394d11fc230bf0bd2cc758379961b67685891e1da3ac770b138c730e459)))))))
(br 34
(k 9 23 0x15e2dc678c51dc32c758d123c36c6896617e1667383b9d235430c30cbf38c354a10548d339c8f0c916e6b9160ee3247186b8cd2cc38c8f0c92fcab0cd19e19e1dc5085932c32cbd1923547183b9da0bb1b6698d119a30427c688ed1c636ceb23c334768ad19e19a5e8d12cc1343b84135c930c917e30c7686185938c3b4d705f83e1e4328d71da598f61b2304628d71ce1b22cc609ca1ca364609d21da3a45d9920d924c3d8b91d211e6d8638d928425c478ed1640de728e2718568a1172314558350ee3a46d8718e518a31c59082699360e70d531c8b196116698d90d9074758d11da1da35c6c8618773a46a85d9ce5085e8729d235c2fc8f15609a6a8ad38c1a6364bd15e3145288d0e314a3f8ad04d2fcb70d11262cc768689b238c3f99a418619a6204639da0e64184d1ce0b53b4b90618d518e768c51ce134a505a13e14a668c70f425c668d71743687383c93e3e86591a1ae2e49d15a1da39c698b92f42cc3346593e35c27cc30ed1a23047196e1065e81e18e2cc618c910638c38c748c139c7f0668c13b47383b9a61867191e14230c6b85510e39c1e4410bd1624b8569a66785c8771963642dc831a630c2e4e32fc6b)
(br 38
(k 8 18 0x5b8e70d31ce4d8e90b738c1da2a49b17e344c30739a63a4619961763ac39c9b1aa3b43ace307397622cd718234493093172324748739962c4608eb19e344b30d108f30c0e49908d27c0e44f8cd1ae3b46792631c4f8e5152618488c5116748b91a21ae3ac688e72cc3345b9a6324510ed1ae314688cb16e33c750c31b211e354ed0cf3ac30c4f8bf12a7490e1923b4758b91660cf2445c9c62e8d60d12cc39c9b1861664c8c90791927184391e32cab0738e51d6468749622ac5e8a51321963b4688578c21da448e519e288728639da1527484c9d64386185b9ca3ac768ad0cf3143b4758bd1864384e9a21a2738738e52ac5d0c111a3ac5f8ad0c71fc478d24186a8e71d2344588bd1921ce2bc24c649be3b8254df38c25ced0ed1c63242e4e91865f83c83c96a2bc6486f82a5985f8a11c62f4344cd20c7b)
(br 40
(k 8 14 0x2ec4987490a1aa26c449962bc1da428af1c42cc748cd06b2842fc358b31c44182e0cb2245c85d9421122845c8c316624c650c40e8598ed0de448711563982344d8e62fcb909b1566984d88d15a1da5f906176284728d115e32cc30d117a15a344ed1821722ac649ca4986a05c8d632c34c729061be4d96e2fc30c6e8e10bf15a769420b120c39839334590e91921ce698498d3074074890768d11a63590613661996528cd1ce3242d4e91a63588305c1a22f4618e6324558758e120c324688b918233c931a61a834cb70d120c6588f0b70745f830cdf1a65083999a2c8b30f42e4658bf0ed2cc6b88f04d97211e648ed0691ce26c4e996398618e70e73a4698769260ed284c909f16e24c7497a3583289d19e174378990e91ca458d120c41)
(k 9 17 0xd62542dc6090619e254c90bd0f21ba418ca0ed2a4678d130c59817a659262ec2f46b9161b22ec658731dc324739660cf17a7483d9da39c6a9061961aa418b32ac1ec5d8478a51aa618cb1ac5f84b8d9112264548b91921723645986795632c2543b9a2398509861422dc3948b0a119e619062e8821be384688db19234c418398cb0d634c2ec832dc748658658d60d61848333433c698589da36c9316614213e358d10a12ec6d86d8df13a34426cbb0b31366496e2b4588364a12fc1dc528b317e7485088311a25c234c709b1945684d98a7186987319630c688e317e102598ab3343905b8d626c1ac5d0833b45986599a16e3b4758b519a3147711e19a5f833c6f18626430cdf284411643ac58836c8f156718e11da5c8d111611e718c91a630c5d8ab32c5f86e84a9c64d83984991a19a618d612625c428bd0d25982e8cb02e2942949b0930d66a83989b1d25e8618eb1ce478379da1723a4398ee0c31acbf06999a1d4b31040cb1423589b2d41acc907b2fc2ec34c669262a47184997a10e22c810bf17a4c8ca0c93ac6985f9c63744991a11e05c2c8412ac33c3b8cb07734c32ce91861be718bb1a215a5985693623c9707593632c18e398659262ec5591e378721da1ce384730db0e65a8649be12619e5c8c93ac1ac4585917e26c689863045d8a90c70d626ce906b176698b30f455))))))))))))))))))

/-- The colour of a zero-based cell; `true` is red. The cell `q` is red and its mirror is blue. -/
noncomputable def cells (q : ℕ) (r : ℕ → Prop) (i : ℕ) : Bool :=
  @decide (i = q ∨ r (min (i + 1) (239 - (i + 1)))) (Classical.propDecidable _)

private lemma cells_true {q : ℕ} {r : ℕ → Prop} {i : ℕ} :
    cells q r i = true ↔ (i = q ∨ r (min (i + 1) (239 - (i + 1)))) := by
  unfold cells
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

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
    {r : ℕ → Prop} (hr : ¬ r (q + 1))
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d))))
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = q + 1) ∧ (∃ i < 16, a + i * d = 239 - (q + 1))))
    (hx : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = q + 1) →
      ∃ i < 3, a + i * d ≠ q + 1 ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) :
    False := by
  have hn : ¬ Goal q 238 (cells q r) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        have hall : ∀ i, i < 3 → a + 1 + i * d = q + 1 ∨
            r (min (a + 1 + i * d) (239 - (a + 1 + i * d))) := by
          intro i hi
          have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          change cells q r (a + i * d) = true at h
          rcases cells_true.mp h with h | h
          · left; omega
          · right
            rwa [show a + 1 + i * d = a + i * d + 1 by omega]
        by_cases hmem : ∃ i < 3, a + 1 + i * d = q + 1
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hmem
          exact (hall i hi).elim hne hnr
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          exact (hall i hi).elim (fun h => hmem ⟨i, hi, h⟩) hnr
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        have hall : ∀ i, i < 16 → ¬ (a + 1 + i * d = q + 1 ∨
            r (min (a + 1 + i * d) (239 - (a + 1 + i * d)))) := by
          intro i hi hor
          have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          change cells q r (a + i * d) = false at h
          have ht : cells q r (a + i * d) = true := by
            apply cells_true.mpr
            rcases hor with h' | h'
            · left; omega
            · right
              rwa [show a + i * d + 1 = a + 1 + i * d by omega]
          rw [ht] at h
          exact Bool.noConfusion h
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, h⟩ | ⟨⟨i, hi, h⟩, _⟩
        · exact hall i hi (Or.inr h)
        · exact hall i hi (Or.inl h)
    · apply hns
      refine ⟨rfl, fun x hlt hne hne' => ?_⟩
      rw [Bool.eq_iff_iff, cells_true, cells_true]
      have hm : min (237 - x + 1) (239 - (237 - x + 1)) = min (x + 1) (239 - (x + 1)) := by omega
      rw [hm]
      have h0 : ¬ (237 - x = q) := by omega
      simp only [hne, h0, false_or]
  refine hcl _ hn (single_fact (cells_true.mpr (Or.inl rfl))) (single_fact ?_)
  rw [Bool.eq_false_iff]
  intro h
  rcases cells_true.mp h with h | h
  · omega
  · rw [show min (237 - q + 1) (239 - (237 - q + 1)) = q + 1 by omega] at h
    exact hr h


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro p hlo hhi r hr h3 h16 hx
  have h1 : 22 ≤ p := hlo
  have h2 : p ≤ 22 := hhi
  have hc : p = 21 + 1 := by omega
  rcases hc with rfl
  · exact one_case (by decide) closed21 hr h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3.result
