import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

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
theorem closedAll :
    ClosedState 0 238 (0x400000040106010000000000000000000000000, 0x100004b1098000000000000000000000000000) ∧
    ClosedState 0 238 (0x40106000000000000000000000000000, 0x4100004b1098000000000000000000000000000) ∧
    ClosedState 0 238 (0x40104000000000000000000000000000, 0x4b109a000000000000000000000000000) :=
  ⟨(br 82
(k 9 33 0x26e2ba679461ccb79130fe8d86914255c9787d029a267781e93e4ac4b899186276938bf0a3976282999394345245094e1422482fcbb242819172020558aa564a293f2f28189107a5946793d1624ac525270972a22824944bd332ec515a51451de54c95943266ae89bade26e9e9030b12fc54c5f8cb206a385398626e186538cf49c29c4587b24e50c598a31221fc819ae8d89992f24ec3890a724044e42ec2ac7751c1f49707d11e8088d0c607a6b93f26e22c4389ba4e28e4c8cb07710e4fc9b8b14ec2a2448b11212344f8972022642c4299015949389133c22c928b112e30c9b8b312249a261621ae4ed1b0a39629b8998e621ac3822d9924280853a720923f8908ca2422249d81896227e8099e2725742851310e51c3f869276558868910552241c92104a5a446d3d24c404284128312c42249112647a2e57849cbb11e27c808ef22e1469d91348c11b44ca7aa24845149d92729c8192b24a24251433d134cc29cef09143491890a2e28a5944b86927e4cc438cb29255c3f8a890d0fe5f4a48ad40c9d92111722c1f49f12129c53cbf18654ca59234043a8f20fa30c1769da3635c3f9270249769e84f8c30c46785d9134044c93f0f245d0702ee53b0655c58a4e24ea396f0ca1cca285122623c9f92f13e33c6b91713332c4ca161de1332ac595370926749587f2bc4f88197e1cc9e81f52141c9393b2ae52435c5fa162069183996211242d170b293b2c42492108e48c3c9491461cc24c972168d8162489692461d4388578929e8a324a1223b9212024e445d13126479d60c32bc33c4dcb145c3c94b061a5e4b857aa622e95889a4e28c4387f24619e8586793e5242c5071332fc13344d511624ac619431d6524a0a8a1624cd0311320e4cc5590b1165d85588f29c33c5891714949c38849d455044ec892562062ed071333ac89a3636a226999272d65046194f13354441d3d484e5)
(br 162
(k 9 31 0x9317627c8a84552f2ae4dca4881a4e46ca38cf11358491089982349231333ac4ac44d5940431c46ccf1e411689ae22e2858b305f8d719e42c9da022cc72875913072144a98892365796924e4c810344c612ac184bb09227c598af1821a4858cb5042fc808c710135cc30cf0bb4ccef1372be978ef2765245093312e21c4c8a7096184a1a364fcad89b1330ef51d270bb26e918224c10c226c918ca35c224c7057912264ad94f24649ccf1ca23624ceb0b124e26467a1618e35d0114709e15e304c71673bc4385893e2026b89992e32c2ec63a0633c151404209592d2578eb2824c8808ca142728308cf2ca4882c49b95e9385790117624c2ec659821caa883996219624c5894230e9d91242d131f429c2448d92b454a788d9372c250495a1a21a968264af126395130bf06331cbb0c748c202244af19655c209231764545f99e1ae85846c819224ad27063a02194488f2236194ef0a10a12ec858bf24e21c1c8793044ec2bd1528e1f43bc9d94e25e54d3312f4044bc9907d13229cbf0ef14e318a085521c29d0b0af22614c228990c2404cf224196678a10af29cab8c11464ac3f86792e27c49d030572fc91849c6330c44d3b0538972bc6792b03e49c919573bc8588693b12446c399d6588da0a74cc588cf24e4040ae57c55a5e1849d8ef1ae2de679391161de5892744c31c9592f11326467857a6629c2084cae21a4918a323635c9385196212460a2a20233c6392317e25e758ef236224790bf19e3050b08b0de15e6784997e236538ef1ae28293875a1622660844962264970c711246c858b1284ad)
(br 172
(k 9 25 0x1073048f10749c304d725a2a68987f1071f441cbb13217e458a999e1ae33cb312326633cef0bf0bf54c4c93b24e7282c4bf40c12e6087f16244c6592d12639467a2e29c2924b441d1554ca312f073454808bb12e394aa9392a6162455132a253d6f0b14b45f91e226939032865784b844d2d1de53c538a319e25c7282c48095e48c395132763aca089d8931d615e25c5f93b1de998e51664b4c10cf4e51723c8189da4eb08899270a342c9d8ef4941769696109948c2452718222c818b08cf28255c652962f2b595d1271969e88592621692840d134044f47582bd5d27e264a5a028b8b794b24e41c358911d642c818bb2464944914e22e33c5789f0b7a2642ca591e29c929621032bc8594b22621616283a4e504b295727a54444d2f24a21644d2311321645ceb15d370ef2824b49187f099404458551131d4ab94b09924a8195d12f4cc5393d0e52020ae6082bd1312e9987f0af2642bd4127a29d171171132bd1514611326e4890114e55ca592d24a5444b8751de41c249ae2b445c5c4a895d2a625c56a2a50c609011175849f93716227c4ccbf1174b44dd231de2665d85da4a759560aa03a95a8b81884130cc106d2641042aa821f4b08ae857a062268a9412962264f85698615e248a310348d01045cd7404a7101031264a493b1164b49292722e234eb11529e574b0856a2e1323e92d24a49c388a210e0aa759766381f41922a0321626790b0a23686511a5e42a89910b19125a8392f17e3bc898898b12bc26517244454aba021622bc9689b1661944048d124226455013624ec9692711a639411415a50d)
(br 72
(br 138
(k 7 19 0x2ee4bc958afb6237a9c8992bc3a835d172f26086bb2a26e4b923216276838bb2e222cab0d72bc958b31762fc9189f25e5f4469372a67584ad712c45c5130618d72d65196325e4dc524bf0553042fcb315629c41cbb22633c226368bf1d64f4958c315657aa226e43527)
(k 9 25 0x24261a9e162379764796b1de4cdd113222d1304ba26558aba162166b85d8899334b4ab93b3ac2ad2b24e25e28c6193d16265444d2b2463a293889afa2fc7785f97610b226a8a6e398538ab0a72c42c4e51ae4cc85a0615144c9393d053aa2858b11513044581d62b8d7545033224e455855a6630cb886a52415627a99a425f4bc9390e6304a38c311a4dc23d0b1628b8a79952ae3aca693b2425449e8898ca8b117e2bc8185f97633c778b328ea7a6e19542d5d08b2ac19e55a6621641ca494326658c9d89b1de2bca710730c0d71d6999561566790b24e30d1714f0c31ca45c6783a8bb2c45989f44c3289b12d28c45caf1ae3aca491eb083a8ab17628c45857a062c27288ba0e26444cb114f14652cb193b1765247790721653833c8b93d5845d92f17e29ca4a6616229d231861872ec7294f19e0752ec7593f29628455a0e22cbe8bf1ae0b1394a597d2422845786d0ca8b8508a31d652d0b08b4dc4c86b8ef22e5394923dbd02bca7484998bb21630c33c5453744c9389991354ca48aa2e219e19e184d7206575610cf2ec58c1d5132ea575210ef1464cc8b8891825753b04fca70e61fcd715e2ecaea7a36a2a82cc5f9828584ed331562645184b9627582ed1310730c5f8990a394e42c9989995e4ac899ae0972c4eb0d72763ad5d54458c8391339428c6786790312e578c10eb0af1d69d9622ec41ce565432a28e9e94925a2bd61035704584cf12b45c584539c92d64b4bc975352c495d0aa216328991136452746c08b962b093725e6d4439b1156194352ca5243f856d272922ac9793715b41cbb0bb2242ec550bb28c6b85343502495e5894b0af644a48bc8aa4dcb292314741c3bc979b11128d8578b10ea52451ac61126b94e0ef594a79420a703d2c43e85392e06a819570de1fc1b4bb0aa578898ea41c518539aeb882fc4ba4e8584cd613050d))
(br 62
(k 9 31 0x23d17404ab9331560d4b49652a24b4105251011010922fc55a425949698e30c45ca0a1a0a735c610cb266958a39de48c8d8a7a0e090956809d620238822e2795e184c989733c33ce52161d6084bb0891212bc4f92d21a2642ed7949c1241514dc8694e0a64487f2bc8d92b1de41c5589310724e3bc559763948594213b29e49caf13b24e9b90d0c258842c8d98208992f235370410a653ccf2bc5d8618a70bb46c24d1325e2bc6798e17633c8093e1942bc9b06389e394990c114e47844c305332064b5012826146790b2d22645da1a22e48442cc32fc3045d9330fe29c4b8cf2ac202498bb156758678bb49c14e2790320e236a590b2de4dcba86521a22635c4dca720e0c267867a4e236758608bb42d6112f332304838a8a16b282a9332ca58426c650bb42c6790d504226594bb0c142c9d8cf372b48b98328af5848590d276594155414048901ccc33045d8cf15641c1dc4785d88b2ce53ca88ef2bc9f87319e27d1329633215e8d9693ac4945a439a2e404538cf13e9d88689f49cb16f40bb2aceb1ae26c9d9271011769983394e1362ec7b0bb202348209692c23a90b08083524e578ab089a9e5d88994f0f654c4d8d728e29c93a0e11328e45d4f2764dc5d8ab0fe494938af30444ce51de15699825c53a6e858b88c1434a11010492ec8593e04491e22c4d8498a7434818a12968b8612a631c4cc750a739451d251014ac29d1b0a72023955124641c485270c13bc29c6097e186858999d618e42c9f234544235012d21d4308ab17e2ec9699e13319e3bd131033ac3050124a29ea8875a0e42c3f8779030819825792743424c538bf0fe3acb492746c3047516122e164ae8af36a4cca592521a3bc0091e17649c434ef14e33c612c436a578a8a021045588926595)
(br 76
(k 0 0 0x0)
(br 80
(k 8 25 0xa78b08ea22c2694110e26c968c215448cad15e22ecc8b121618eb883a91a09f8c23a94115e27a808a091218e568ab08f4cc8595d484504e5093089ae2664bc9612663a88195e22458830c968ea5d90d0bb4947288ba2e4b453cad14e234c75749695736a5a4a8ab622e29d5f24a52c45d232762ec24620cc313621d0706b9472ae2ec4592b276808a0a26a985d8fe1174050d1de22e5884050d4cc2ec538af1ae558aa2c248429c750b15a44105848f0929ae44cb888f1ccc121a29cb187f13e1865d8a342c41c9b83aa164b4a3883a7a11a8b90d49d95)
(br 164
(k 0 0 0x0)
(br 68
(k 9 33 0x6d18424c0af584452b4638d724e25c4f9820c1504310206229273046581114e504ba8b1002145615e4729251214542b44d0c71411621ae8094e2ec35d3327626e31c732a60e630855cd72ac928a08b12a240424c530c2758134558c24b815a578bf09995a558bb0c428c5698e45857a1a2a83ac608d24ac9392522a394388793226c4b49136e4182a097906790b2462828b9274dc3ad072561d6808aa0d29d97d21a15e4056109b8a75449592745408ab082d22a5e4819912a21e4050eb39492b3a14e14e5690e0bf484b48a095a1a4b08b1053a425a4af0690ea8088206228c32cb126c28c4b9d649c3c9132ae31cad22a1d4c492111e32c5790d3325e4b49610da0af202282ce8ef02231c55304154050320d27289f1621c42422a8e529a26c588c12765a4b0834b3a209b90de46814e0a32b4234c7504552ea614c494d2fa2ec611ca6c43c9990611b4658750ca03488d2bc5514123c4d835c759131caca98e27c1b4bb1892b45cca08c724ebe85195615a3085788d32c39465065085210545770822ec478ab23627d950ca5f53b1511561941283d0de1043c8611c41dea893b22a45c378a708a3941283d29e49c2088f136404be9620af5447288f04a31c3c8613725cc3297d24e6c5790cf03126c8d91303157c3f85895e06277ad22825a50d0750454848587b0420044683095a195616a466565)
(k 9 32 0x15e4854f24e44c6b95f33214e638872763945d9712360f215e2c49d90724e20c3bd5310e44c6b8519d60bf0a49b08d08d29c4d8830ee1b46592e16220e5386b08d3ac234770af4842bcbf1060524d8958fe061234e55bc1cd711542348f17604d86a28c598b10921fc47875234c10a8a2a5e4b88cf2826385789ba7a4044189b16628c7287519954c8d94d069504411514b59514107b34e3483a90e49c9e88099e27c1a48d0a22f2899271d61a49e88baf248c15c8713e455950c729d3713b23c5c4a0a42226544588eb2424cc9388f66403ca2e63a023ac2350b12615e67831d5144c999270732c418e80a2a0ea47ade1132424ecae941404589655f431c404af22c246638b126658c9690b06d49c759462f218635c898eb27669c4788b11531c57923654b2a362a246cbe9552665949e8cf15114e27c4189b2c4c88234638a731228cbc8aa5944d92d5041a4af06d23c9088a0ea2fa2343c8750926646925a5944115710130c8d92729e5046797315118e968af082a995a1150732c43c9711d4a08c137232c469215a42824042481ccb11965cc9084118253c808348b32e632c4f8c722a704609754dc06a5fa7a6141462a2638b3092308c10822a2808451cace880afa6e5952ca46846ad218247b7a4e40908924e43c86a539010e623c308a388095e2ca8d8ef26615e8981a9d608a4995a14e4f87f2161443acb10af17327649c8195d2b424d1b19631cc10a718e128234af07531c8d90b1d6de8bb5845c46657914e52c939b90ea184a697508091518266485875234a08d228c5d9392d28685695114e4cc24cd71510b4209390c140435d6124255880875041234650156ca8ea32c4189b21a23c4696225a608871ae0b44f84695e31c519390f219471)))))))))),
(br 133
(br 100
(br 117
(k 8 25 0x9ea9e6093aa495326e838a496622e2754707f50c5051317d4fc5253315508f41d2f24615a41d1511559430c8d8a093d2364dc8f2ca54ca391328648c5dae613d0854844d88b0eea49590855c4a997326e48c26d1534e26eca97e23c9e8731021dcb59432a651d2126e48c939950fa4ccb888b14422c5245127c17e5948bb0229450951264525450c1a9245d2509993d25e4949726e27d57049549195484bf2c2514808a327e1cc40a060ea60c25d5f0931bc57c8f09d2fc57ca508a1f425c484bf22c23c9ba2e0aa922a488931e40cab88f22a5145687d24a2882745fa4a194c10511824f850525264d7)
(k 9 31 0x4899e20655cb108f28c4f8518a227a7286792e2844cd0125621a284808a326433c9194e13612157cac89b1dc2d8488c633a51827a4e86329c5992b1334348785397e162c48bea421594f54f32c4cc7309994ec18a290d2fa928658a35042b44e90a14e508869491490ea5bcaa8a10a227c6292126c56a060b35642fcc890d524389252d22b45090326428229290a4a1e45982994627c429570a31442ec7130243cb08e512e2448383a8a48ad246318b312e0ea818b129c4949084894e4ac86a6624a2fc990a7284a549c0a2996679491321d4878510921c4728851425285d94e13a308792a241c8085387310227c628e548433d650b12447d01f49d1334949399e2844c88b44c2ec58ae217d141089a42bea4e24ac49710aa4e85117d4043882b49d2045087d0e52c40e61f48790725624cac93a2c56f22a17e5050d09d46c5249993d12e2144997111e2849126e2cd171170912fcb9892a9261472865a8a13a3e8658fe41c2d88b97d2845148f2e222a49965304ab8cb21a21aa48ab96240ca8853a4a2ec59849394568a112f41c2049386728c4bc8b90317c29e4cc9292f2e2538de06341c4189322614e8b85115a2b81469e94e41d3f05da1a45c8dade14227a8da8a10746c850b31cc4582047524a564b28e528a6086512114e284b18ab842a428388b12128c4c93328a478584af94125e1e49f8971323050727c5f9860810825d4ad19e5ac1334844f95a2046917d09243cb48192a2284850cf5142b59510f564117484850c2514b2a821652b48b0ad2e2564a284511a5f4caa2a4043e8b289ba2a22e34823d6123649c5998622a4584513622aa28a29960a24f87d282194509821268681fcb30e623c8d8a994222c6194519e215250a112e5544290d0ac9828a92223610a3f88ba0643ca884851740440c9312e5288791b25644c939251222049905b29cd7))
(br 88
(br 129
(k 8 28 0x564c18a29372fe938912fc49d2528e2043988698646cd3853d252964bc998912864dd1709390d22e5f85da4a46c4088d986af81d5274c4b09512964ccc397727e1344bd0d26e5f84f902394a3897072ac28b89b91723c3ad0113724c399435343ad150972b21221a66197e2467588daae24a398b3ade54c4f90d28eb8825c92ab254c2fd450bf4dc4c4ae8a9a4a478658e61961969b93e22e8085bca29952ba4dd3153c29e584da9a714f51493a624fc2752f13119cc39770e624cab847a6e25e4b899a0245ca9a9a8789b84d8a514d314659570bb5141697916a5a42fd410a21ccafa4e52c57c294750e69291514d5c4a1886a8e17e61830d154fc5c51b14d09b53cb495d14f23ca89451021cc7595f10f494808c328643430ca74bd7d)
(k 9 32 0x256266046d0d48c9e86f41c8b986508a291749441d1512556430c910479865f88da6213120e264a69269b88393622e49408b8fe698612dcb7ae6544ac8b1a0e4c48aa264fc097a625c41dd2b23620c5989b5cca792524c238528ce0772fcc597f25661cb393763c8b8b743c6782958514e5f48ba4e21a21a0fd0d1864acb895f0b61a4b497616e1e95127e5bc308a944c9e84351345c8d8528979864b8628d329c6788b96923654c538cf26e928628c326c534910c34544949596f2a2534be95321a4dca292f1364990f15f0bb5041ccc521a27aa68c119e93aae24a50443c4188f1223e915256146152878753064d83a82d8a95344196e16e4ac4d8a613a0ee6792b2ba5045bae216e19c6f0989252045295129c1331594953124e878532821bc5397e28a09b33c95941274274a90a90a6184bf0de27c5384da1a2dc7f15f14d49c3a90d1465c4b50a913a8b84cc48a1e13e938812a64dcab90d0e645cc10cf13e50449ca91314acb894713f4041fc9108f16c60a2614661829c8a953282494ab9475c49393722e8d9960a126e8b93f24649c2dd2f0a15f441d012b227c07e5b9272ec23cc11173144dd1517e4c4eb))
(br 82
(br 178
(br 146
(k 7 25 0x50c9d14e5dcb395746c9987911619e32a5446786353c998caa8e5d8cb1412d44355f11e54c5450f35c46ca109ea1e17629c5b95328e40a122743597734222d1b1962cc3988f0bf1c43a95d2ae25c9590f1a607746c8188b14225c8118a6451704f9ae54c5f9d62c62822eca8a36618a086ba2e2852f08797651c348650d740ccb92b2e61ac8b88913e23c4347597e34c628cb16e1023b88688128537)
(k 9 28 0x23613f504a19073325744888392b524c4895b0257c284a4a1e4cd4534264446c46d3318652c9f9a72be2dd610cf15243c72a4624614e9e9d62c23a8b089b9454054d1492649b94f19643ca18c311630299a7a2de818978ea2aec18932a64ac11ec18871161e4a13220cf17e9e95329e30c95ac213a50480abe256a687135c18627e4bc619732d2405454f55917e32c4192b0e651c8190112e2b47288b16e2d4ab8a127e0fe698c508da665649f94f0eb4bcc30e29e9632de8b8204bb44c4ad51072a2e25ea385992f43c4bd3f05ba92145215012ae29c4054f1495442dc5b08d91752489889246489531234fc1a4c529a6788d88d880a5e8794f4f446ca4913342644a88a12825744188713e25c8099625ead8b1a8612e1675145d9811cc4e95f26632c0a15250f0c6264ad95728a404812861969f9472a25046184ea5e958879510f2124a194d27e1d68084e91e292c281e4910842ec6922e60413a8b8873126b43187d0f2224c294d2a2b084509e9a62d45d86222e6588baba504505232fc2a65a53d2b65f44056f2ba674bc959322282959132a2534714241ae22d872c641c7d1323ad4d29626c5188f22e0a62ecd310a57c45c4bd2b11e2dc8089130c4bd1b20617620e61a9216e5985b8a798640c5d94e13735ccb09596e5248393e25e41d231070eb20240c3c89129a6b8d32462968b8c32fc504c09510411968d90111616e4b8d324628cab99e117504a588b24632c519031d6ac840cbf14629c5988f13e35caf8cf1961e448c69040cc09613264e97e2ecdc9890f21a4b388b14e32d1b09d20e0e4811a61ae6182fccf40419e5da2629e41c9992f2925b83944c8a712b21cb72021a44788511646caf8cb18618ca15150d))
(br 160
(br 129
(k 7 19 0x4dc4197626e49c27890ade2748d89913e6b9231272b44d85399617697861a2e4fc30c8f2a49b94311e24a49cd732a544ae86ba1a53421c9e8692ba98853cd7236908a29634bc274449332a248c9790d2364c82a49940448d3f0a79911262d4d711259c9793327a4dcae93f12e30d1708f2b4bf0b1a8a30cd3)
(br 101
(k 6 17 0x24e33d4d30617c4793314e1447291711b33c671860872748b91b2d457c8d9ae14e508b988313f4dc730a697e2b63949b834a021ca9589545c4f8cf1ae4b8938c51012a4a3)
(k 9 28 0x10d45c16e1426b8eb29ea691b14e9994b20258cb08ad1524844e8772368b88b8d721445d092620e2284c305b9a647ae616e142619321211ae5daea22e628be9331a626ea89172fc6783953d1325f41a40d2ba9324249d03224cbc884a0219e1ca4c8a211e508939092c25bc698932ba2ec288cf27ea684c5271a65e4428b31861641692b142534490512125bcbe8313aa7149896a0a9916424cf2fa0b45f54d16a24c509474842650d0349a62424e85d16a4dc2090121a21450a2e109394af8c52a5490508a91a653c6292315146c12686a0e29cc186996e425732624fc938cf51460446c7592745c2c88d91324e9083ad1723c5254f2a22e69788699e0d74349f10d4ac1a4bb04c9ae2c65fccf2a2a99451814dc5245f9529285d8919211ca4fc5688f41c928898c32dc62872a2e2cc49c5d90916644c9f87f2745346196a2a441c5392602096e27c772021c4549210b60fe5d8278a24dc5084e91e1a4435832366b84c91716a4044e8892142cc2642cc772862244d8a926e23c4f9ae0ee5b8b1a9e48c1ae20c59976574bc94b27e49d451234048b853ce54241a4a70832864b83b98a2b4cf1252260fe2dd1727e25c9b8b317627c628930b333cd355c2ec938711124ac808990ce45c9f8eb136126628730c313d284959512024b89d19e236176b08cf24a5143290d11e3acd70bb0be5686b8cf13a598a31520a913aa48a120e34c4b8a48a12a24049289d2ec30c8f1122e6ca893a8a4282b86ba361cc4e93f14949cb501a57511ea49b50e248c928a92425142745da1a5f80d2a497e4345685f9d6544154d723641c25c3d0e616647845d4930c2245f06933c1fca488f19e728284d722e428a31dc630d70b70bb55c4a95113629c4499e24e6282f12727c2f88f0fe22c758428e213d20e26c47aae548a312e10a568538bb24c9f85d8712d4508838b72ae27c55ccf18a4c4d30852fc87)))
(br 166
(br 129
(k 8 31 0x2fe58d212a65ac35d432d22643897e242a78931366549d2964cc4a95d4c42c6a799625c518908832a435d450c551c398811ca22c10d4bcbf1210a70e25f9852662244588149c35d432ec434a11375444846ba020c54dcb187f28e4bc398459d69e8919a60ea4848098629e4cca295d11625cab94714e4785fa7e0bf28a35c6997d3322d64c88f26e24e4593d4c4ae98727e2922fcac9472be644479734cc448a12025a4a89531d514261d2f43c524b78c32b240517)
(k 9 35 0xa496e29cb393d1d614b21e2996e998910f221c3188313627c4b8909510f25a88b1322ea989ae10d2ecab8a715c49c4bcd741c4051709d19426620c759612748b92127a54c2b95d1766142897e16e4ac7311e2424c48b99e16e1766ba2603ca928093d2a24c43898612a4f47597530e9b82649d14e2d4518b72e6604448710e616e408cf0b545c49d3d30e2546195324644d0910d202a285b886883a7a404ab98654c9b8b99212025444593f20e898a4a4e1850f2909ae0a643422c538d726e57438976244e512726e30cc69793426044c91727e4f42ed531ae5a850ca711e84845d3713735c619662e64249f92b1665e46b9815144f45d94543ca10a99a624284893a7a186808a99661769b844891434a889eb0216e4c8dc8992d4a28a893109d2ae2a25090f13e212c08591571c4564892ec4c88f10f33c2ae1c8ab88b93a25ea488f204458b52a2908aba8a2c235ca894b142264479532629e8488e52ae22c5a98616e2745990716a264a31dc5486217e2929588f10e284ab90d1d60bb262958a11d623ca59ae22c83859a2e29c404a893d2626186184e84b9861f43c89f2a66b8a714223c0e214c9d2fc39869a2e9085989f2a430c9794f142264458b316a45c549090e64dc9888f44c93097ade59c839432024aca991324625e24cc4849a0e33d210935f41dc9527e24e9b98728a6288b82a545142424ab83d24204e86895ab65252711e12e678a28cf1cc2445f95f16a56c9e827a9e102544cf2022985fc6719eb18ab8a2a129f88490d25433c55c9735c49ca304ddb32b658c848b51ca614b496b524b99573024f45093f322544ae9230a8a6253c91ac209335cb7a2e22e49c4f8bf2461c4a88a129e2445ab0e25410298afa23c4ad4543ccb))
(k 9 28 0xa287549c54899342144c890f2e650c43d2f27e4cc62886a4629243d0110d544604af86ba6e1451964cd6136e51c20445a1e1ca8496302cda526eb08b52752715721ecd822e12e9990250ca79632ae65b0e5a4275010b548c1968b95d1162d4ad9431a630ca78eb28e2ecb49632aeb9861b1629297897aa254d3d080aae89858d5715d60ca895f32a10a4c9ad09d614314a91455ec2a5b109d52433c69127196d085149d6448b8524811961a4bc92f13251d0d2a69289e89e9371521cc898eb186574b790d45c929261370cf10e429911964044955321a30d5710d24c7109b89b98316a52cbf9472d257d752ce166be9631865ad271274fca893d2ba23c2d232cb19432661c49d28e684a88994945b46596927e5cd5302a52732d95097ae6899234c42fc2742d492869494990c44d8cb10e5449d08f244b69a1664229ad2ba254264a912731461a6221e30c938d74f412219693a7ac087306b97623c978d3196314810c507123d5f13709149d0d09f82ca6e91a0245d03))))
(br 160
(br 76
(k 9 30 0x2025f92b1464dc3988493d146678629022ce4dd2316a09d14e2cc4b9512fc398a325627d2512b26c5995349cb19471272dc3e93f25e5bca193324640448d0910145c2cd1b0731271dcd755c1ca2544795d22e46d5712510a5a8d220e3ac13a848cf1024294311e1a4424bf25628c5b06105f90a6b92325628c4da1a4c42dc35c2fc62a4e4f48390126e4e8950bf19416693a5e0c54251714e13a47827449d933024045987d2fc4a8e546c274810e533c49ca315224e212598a720e27c2fcd70c54dc5b462a0226ca985fa56428c08a91813143e9594944dc6b9594354913721241c9192b2626984bc9296e41ca99271523142cccf44c2d47287f10220e5392b13e35c5b86b1075148698626e4ac939590698ee2d48b91b1162a420aae4c4ad061a5e4cc478730fa21c5193113a5bc45d0d25626c899530b54dc6b9261451373ac4bcc334c40469a0e0fe4f8ad13649c2dcd72841528d8890e6204c596f2a22b48684ba5e29c9f81528d95116a4ccd72024fc9895d14e9b95728e11b2744386b14527c46ca71361cc9b947102938a109396911e5749e8b535c9b8c32b25bd1712a21a7285a9a628d03)
(br 90
(k 0 0 0x0)
(br 64
(k 9 34 0x13d49cc59470be2242e87f23608222c1126b93a11629c919311d68190e5bc21c8f14624c1742156528440c65021cd71124e92e5d84198a4fc49c5d8c51525b82cd2727c1f49890318a1ae0e54dd272ca10e9593f0d744c9d0c552423c9312710e508a79274241ae3156f0d726e4aca4a9e23c2ed5f1263949f8aaa6828a194a496f21aa693724a46cd71362dd2f08528a1ca2e86d07d0551744294228c628a20a246813a1f86f0be23c978d72dc3f8732be24c428b323640c5184e88720624ca70b710e144519424a82be43a4e4bc478428afa7a49cac87285a514d70a144c4d93f11a27cad0bb1370a110a939210854944f4550fe236be86128a404868cb0bb224d711a2542ec9d22626c9f88f18a31850850a8a494ba82a91e394b289b1660be23c5b92e27c4bc9511a1fc9f8a31d612a629861811d6509a60cb28a13a9284b86a24a0a8929262545144ad6524205a9296628a568484ad3942ec2e86527a224728aa2dcd71032be484938ad29a4dc4aa9216e2b46927e314c107584e942554629132a6908628fa52430d2b2ca564a2864caea2646d011454dc484ac9530c6304a591b27a9185d9490bb186ab8c149c514508d74350707594e1a659853986166608699420d3424b713d24eda8aa8951a6304b28e518ab78b789e8d2568524d719644c61a021433948492718a3057d0235092cab097d15a31480a5607319640c4b88d11218a548a111ebe8c30b33052513d13d3146094f2de4fc3e89fa029b8608929552dc4485b94230c728a74351709388d08d2cc4b89b202314cb1062ec32c9f0aa1764a89291b22e21c4488d24632c1cc9b26e23c4f8972263b85994e0e52eca295a13a458d31462922fa0e98d196404a291335a0849664e8ad0d74f49f90114b26c438a713e34c4b8a310110e91aca15a7292512a22c62855214cf)
(k 8 35 0x25627cbf2b21ccae91b1d633d272ca1a4e51d657ca68870c624c818651965749e8450b227c809510a246c449ae1f41d610345c4396929608cd711e62ca989f0a255c39a4a16c168cf20212535ca1126548a30a12b42a42069288225c4d8731ca28c8509b92f3944dd5714624cd312109d4946b89319e21454a261652b2548d32ea494728698aa2fc4d96603497e5849e89f2561dc8094d22626c499751664e8654c446c6b92713a26c9589713e23c3b85484ac439ae52c9e88906a4e96514625c1ccd308a5b81a44499529a4e88f12e3ac288d32fc499754242dc2b4d719e4a8b78214d32b4519860a12cc758d30ca17cba8870d21f45193108a21a9288b12a30c711490a116657c2a4d6ab24c4518598c61ae4b92b15924e9ba4a534568478d7136434618a315a7280da4392115228449a4a534ca8451ca2243793e24283841d951425d495095424c1))))
(k 9 42 0x1cc758811270979429092b27a32c4b9590fa22cb72ea4c41cc658a112e4f4a992224c212aa97e1554c5371491ca6084885f9828186580a4ca93a5649b8acaea599312ba204035c811543caaa4e96e0ea8186a1210ea6949d14e4f49b87d262654498bf11416e6098609d48472961614244484e51940c142472a9244d650931ca554509520d74c4a888919e1dc5092a08784e9330b553c5bd8b2e624c49c9728e54469a9a4fc8a94340c568a312329c5985a9ae30c5b8cf4c44ad0912b2864055708f22a22a29a9793a21c4d8eb1866242122cc979472be22cd385b10656cc19032fcd69892745698b2ba9891510a16e408a713641c6796929630d272a24ad49035d492e64fca79692a257d312465c44794310a34ca290f2ae33c49d0920241c89893a56a985ac2fc599330e657c759531ae29c1dcb71462b46796b49c69848a46455310978d710e3ac548a314e22d3124c4c55122e4ac8091310a55d3714322e5082d4204c55644992b28e454918a116e54c2968ba0254449d452e234c54d3121230d3d060499a7aac8a10a113ab78479d619e8992b0e254491953151455652648d84cc5c49d2b2544ae86113241c44ccf16a58c538bf1072a26184ea9628c90844d3324235ca4907286564eb17620e18275a4618255472875174154678cb1423045d90213748d035344bd150a69aea2817e0fe6593a1f4759791462546185e549264524c10612f22250336aa68cf22a5145d885312938a48d2868548c51ca28c5a95719e09d52453d712a255c518989523155310a24c6994518643525)))))
(br 139
(br 100
(br 117
(k 9 26 0x15514a3949d05049594d136274933229995e13613a5788925c20e4e8450913bc750ad8452747f0558af2754709d2362043a84e92e4682748da6655c5789b2c644c819374bc12635c9d3046184b8a12cc4ac5288f2462cc4f4a0a5a44c51c22caf4dc394c192b2362cc3aa662aa236728aa2762bc8d961282204509de15e08a9ea32588204b130c2287d0d2b09372824ec328409332265588913212e528a791610a4e816248ac22ac4b89d14d10a30c99a5a7788392b1de8d85591326e26448a8e2b62cc529366285592315a2bcc707798a23631d7115e9282b45583aa4a554978b10c7182728839869e84592312640c3c891186628589660c34f44f4b328e2641d4ad0b1284448a492d17451d0311a4b89e95ec48818c4a8ebe82e69ea422bcc896313357cab96d08d5a4aa9672b230c838c5a5e3128d92716248c5252b13d20e9c89cafa1561a5251212fa22c4e95f28e2ba579552f22429c857a92264568b14dd15)
(br 114
(k 9 33 0x2864643290f2562fca0ac223c9b8c092124a4b87724621d4f2722241dca50e643c5f88d91630431d590c758425caf10a284504a589717e46c5889c98e4e8968a125e11b4b4c319631c5792349c15e9da6e9e84b50358c2e6579566544684346393926e2c68da9e52c958b18a0a4e5cc358cb26e24c53d03236a18b990f27e41ca592714a1e4428cb23631c60a7624e62863a4612d10d2bc5cd3b206538650e226c29c6b0a71dc17ccb0539225f89e94a4ac428c10a714146c4990327630448962618a185850d30c9196f18a40c6093926e31c1228691a5c427a5389d20e90a9a15e55a8e137139435472d21cc458872324846392d44c196276538aa94d2b22648ca2613a4295e52c21a5897e40c27615c3295914e5791627215e86a4e0fe4344790210d0d29d96327e564bf88b2be4bc8c94333223c9587f17e55886a1e2429b91b4cc4dc2422fca715e52c508c72364348393714f4ec2458925649460a8e2ac97869226be89e86f23209b4843886b0c64cc3993712d266658998ee5792329610d2bc8b0b143c4b91b05794e1cc9b98e27a8384287320c478c509995e9789d8578ab14a4d8c51f42de5789729e2142c52d05b314638cb49c2bc4885b4a6a725885895b4b42bd953024949084bafa12d2bd890ab12e58c9fa8e0972bd270578d2234c718a8988691b2fccf)
(br 99
(k 9 29 0xb89130cf2bc909611822b46546912125ab69a52de156c08a115935c8082b880a825e4ac889a1a4ac9693910114f33d6f1411414058924a2264b55b16f5a42e66b9134bc284a0a7615e0a72bd472355512115e246558ad21c2bc5542b2c2a760ad614ac923282525011820d46906d2844842d04e9ae20842a4a24a328c086929d3d0a70a11255049e93b50c565932de60c919030ad1cc554870af44c60a4e0aa1612aa155210da20428e3aa92574ac855a1a348af24a24212129c5697b51c8691a4640c48ea4d83a9ae32a808d22bc92a7a055495415d42b5712424bcbe94d0aa564809490e61e49589b10e4344587f1260c2469391d43285092f30429caf30a2b29288530c0a740c499ae264938c08690b99232fa5389b28690893ab29d8458e62e24384b90a2e228840cd7404154808be93a264959592bc3883f8ac9272246185653b2925688112e608234c12da4042bc9d12e1d44389915a5f89d824cd70e24e4690d75c44bd590932642bd0309b3042b48724655a2a0a15d48c92120624c15d010d22746086525e186a084517e2821c460903186578850cf6147d)
(br 96
(k 8 38 0x9d8750455249992323620c4791a1a4329ad0e21d4d0879052caaa664fc95a92b892f352224245211492041d4ab12e236938ae95a8a88a949274266aab2a242b4848955584043501654558aaaa92f0caa68618fa08d5244492717e48c83943156ac889a5a24e35d4112d097404a687d28258893a32127504b497d115564a4a4a26615e1ae9ba7615a8d97929222a939192d21aeb085c49d8eaaa85889d6141a4250af1945554d195122a786656108aa664ec8792f2464dd6f25a2bcaeab25041a5250af2ad3d)
(br 78
(br 107
(k 9 27 0x4e42929289b96f1391392accf48486a822b63981086640c5c51531231217d32aa090334a4544c882228559472925a42a8cf21429c4987d24e19ea090f206308b88295215048d92d21a184aca6601088b504a3841066115210416242668696929a40cbc8332fa4b4acb2a6158106908a5241a42d0fa22aac8650aa294be94d0a54345d54140427640c878565152bc4554925a46d772440bf22c8daee43c939031d45c42ac8d84295ebb9a50ab62436ac231245449541204494a10a191b2ac9985245524aa087f24e40c11e062428d25644490d0691043c86d22a24c4c95e24428475042202a6825a8d93f1cc538a5a8632a818a0a4e20c89820a662eea688115d5507532a2e21848d8651022e2d4867afa4e4a08d2564ad15513d2aa2643e943292214404a52fa44caf2720ab4cca188312652c399220a52bccf08a91b14c3e87529620ca716d2b43083990249c29480a1e49424eb694224296856d255052f1714e44555932a5a49e94d11223c878492ea584244a52bc1554cca19032bc9ea9215e2c8990af0f22285290a1d49288692535a5d49f94b24e214819495045088b0c22048d)
(k 9 37 0x52936978810cf1a4589475ccc39570de065a82528aca2a9988da860e69182049b24c1dc5b0ab52c1dd0314220c2fa4bcaf2822043e86131252c918830a50814550329c4e44dcb122c26c33ccb4fc1265288114222c5249b43c242978b11d422a4e4998b12822b69789c94a16c58d2b286142a3865a365785792622c358830ea46852486887a0216caf29615e9c87d115244a089b99e08a3a86114e2848f03990319650c95897a424e49194b13622c2bccf294242808cf2964349c88f27aaaa9e14a838a69332b651c9693921e16f294af3bc2648189325c554908a1a7a5f819e3a92b20e3bc418a72b21545884511650455a765685791511509b0aa93326e2b4af654448d241c5b52f17e15ea0a025f41a46108d28427657ab215a4087d214272579490af5048d98d05794b46ccca7a5e44eca494151c4eca38fa15e508611029284288b097a065289320e46c3785b06923c7798a10311e3bcad8ad890a02a789091527251ca0959086a188092611e32c9c8a14f4af1152b43088106926c26cc521c05f8ea50c3b8ef2c48a93324a4f5593165a4a48c48a69392c45548108a195610533144b52f04dadea08102b094e438850b122a5689d8bf11a4bca0a422de8186248192529c588a546c28651d210e660c3694f2562049d97915a4e44e56f2062428aafa0aa50828ea1afa5bc50d410da2b28a85054946cc48b0981434504a1a5e14a494d69621214cca08e62668195e9383024e4b482a99e86840a5aa68ad0d256c228408552e2654c297712743480ab229a3288516919e3024e43e88b27e23cb08853826b43292d15a99a8212d142404a0aee29446aea1026283a8a51412ac504c508d0d280a4228215a809395f42ea2ad4135a43477858a9a1629c8ad51c0b12bd4724e6645090349513))
(k 9 27 0xaa8214564312442c94929a4b41c82508a069224c494d27a9091933c478a105543cb2a12455455155564850fa2ac9589ea5e0b4be94d4044041041897d1361fc478ab484b08492b21c45089950453c0ba90a364b4a695924e5384484694d4044895925a4e4c684048d33d0d4043f9270e21e45689125a21490846b1a2023986b25656cbe9612324e49e88f30c242678678a0a7a9b94711a1fc1e4a713d53c4844b91e03117e5c5212c6524bea3613b4cd0d2264ac5352f10d49c5f5390ae9616144f4a10e644c189b524e4dca08caa1abc8508916944f4c309d89096f5c4b4a7a1e4959372fa25e8683996f534898c304692f5349f91b2de524551332aea08c2a068094a1422fc5389991e51c3f89ea362ba4344492213d6143d0aa5541647d0da2b2968ab2c40f22ad010cf244c49b50a5484a788d18649c27a52852a428d88091e4e49b94119423c5890f1ae5a426e8088912e4ac90a8226e8c8a6a2610133c3f89eae2559592fa17d485612aa2929386d14d43496aea14714743411290a362a89b8ca2b29e84f4a50ca1f48d8ca91a644490b123c5c4851212721fc499792364f4a495d206284428492ac10a67afa2363ca4a167604ae93d0324e57119e1fd330a488d10d4e533244a18a49561144cc8915928ebe84e43cae2959250ac8892441dccf144224619322029b865d3b6044d9852922ac429a9256aa93f08d4f4065593426445a5710a21e49285d6245685a49b90d4ec9c92508d564b113d65450c9782253b28e174ab96927ec48998ae286aa9490851e423c8d15a30d210435492349e9952d2484be93349d15))))))
(br 88
(br 172
(br 134
(k 7 23 0xc313907332d2712353449d0f2f224eb789712539430c9312559430d2f1394044954f08aa762cc7289114a534a795734c32c929632ca56c69a261a69b880a822768c849cc34b46143a9472c689943276aa83aab628e52965165124ae95707a2bc4c86f0f61fcab923136b79470af49cb28b78af4b4479ca1f40fa6990624e5e44e4af22c574a0a0225a3944e92f3624649293943c202286698b326c3fa2a0d344ca19152ae49c9733c4b4eb)
(br 155
(k 8 32 0x11a9796724650c9f9632aa67872a8e9c91937e196878750b522c4e53d0cf25c569071de29c0ce8e689a724f4b716652c1a6878b32865543955d2c6202a09032269d8658af24c2d43953d0ea608548d313a604cc8cb1223e89d8aa94f116634658c135a20e25c459ca2a48187d2728989da8e4f44ccb54b419e89853a0614a4598a27a34c4f429ce540c40c351070c529c4a926116379952d22b44e49e96e16e608699de1125789ca8215a8c88d3ac34c34c72a7692812647a064bcbf)
(k 9 34 0x8988983aca6a0e2ccb19470e22a43ea5a4644187719e62889a762bc48cef17e2266588ca861472741964e852a76594b88e50bf40c608971a61fc57ceb15f24c40d3f06589d26c5f9ad1d6969390e51d65587789d2d413a7295e14a4e43a91e1de34c4b8190d20d2398af11a1b43bcc12722d4c34f43944fd3d2722fc67a0e03a99e968a92e255c5b8cb12a2d47794311a49ca3985133554ca867a9a294295412fe57c4b52313330c60a2618a56d4f15b08999e1dc6088d0ea2d422a6658cbf875a4e24ea6887a5a8cac22825944e4e51391ca558912ea534156729652d24fc979394f46095d29e80816655cc78a94f5612ca52ca189d25e2b69d90714310293a2a04b93a4ec878a928e968e511932c5a8c12ae40c498a70a93142a54122a13326c2d8a504da76554a90691dc3f90314e39449cc50a734c5a8c112e24d3d0d313d25cc30cf22697829d3d1824bcaa89322625ceb0e52e24544b96316e2544f4672bc44c7294f2e25048a89396a9c829d332264bc60a0209f986b0a0e4e4cf3165c4d295b139534af9190fe5d433d552fe55c4e53f0cb2d48194b1d650460872a7a226a389da2a15e44c3f955196808ab8cb48c6288303f9d653867a0e55827469a7624c8a96315e5d4aa891a2641c33c6087f12e2d49e8af464ae9de13b51ca7865a4658c5b94125a2b42750f0955544f4e511341c4f50113b0ef44d390878ad2724bd3d28e52c9f8ef2c255483a2a18215e25d3d1d61d6839231333bc4b51330c0fe9687728e4e4538cb1063bc839012824544b94f29655c2451933c8f5bc2262b67295e29d25)))
(br 184
(k 9 30 0x16e958d89693025342823043a9a54cccc98129e48c509692ae40c06239486a821d460a02b193f30c0998b99ca8690729e4ac3a94d2d255c8196558cc34e45055510131446c9d19e1472bd2514b4545588c86584888d11e4cc3a92a595391ca56c808c12ba1325745a8551524ac4892f2d2aa9950e5196a08538698af19615e459362045488f08694d26c8a93a678489691524ac8a89595e282808fa2665049795d0b71331a65742799e50d0d1de41c505010cb56c9584ea8e13a2a94a27221a4fd8b49434c5787516a41c568e528e244aa91546c454534a395514e34ca0853a024550d2d215e8d92530c1528c91524a4e47782a91e62a760a54342ae51d730de2acd393f36a6049598b4e42c2a08ab59414a395395341969ca461392949795b32a40455b321543a95f2d229a4cd6f09c99e32a659031868c86c50d554404c1055a724fd25065a3262a2605bdb158561244a518a1caa094d2aa29c294a94cc4cd8130e266698999562bc3955d15d4ac23cc312314e818b79812ce554b68a932a8aa76156b48488629569792527e69c23c53c34c4bb020c4b089130c6584042f1222d42c8c31a63bc958bf2bc15e9d9520c32445f88315a274c10d3196304b32f28d855a322025bd992729e848d0d14d664d8995236504c08a927e4bcb488d85088d92e584cc9a62444791507798623c930c32bc54a7a08d434729072265043993f29e5a49192f28e9c8838ef2ac5049ea32186ab84988c89da7a4783a95662c958479ca628282778c515251d3b15e6084f5232d256ca3915282204535330e644c6092f0e525c4e8af40ceb)
(br 160
(br 82
(k 8 22 0x9d4ec5a8c528e2fc6582d53d17e31527125276618658cf2de39475952236b188f13d18632c6795b18a4dc9f96353c41c929474e432c1dc6744c2bc9b9752564f4bc8552ba2724dc671a62b51911b14f16620c9f95b272679330fe4ac4ed3718625c8989d17e315012bd0133c6292b0fe2fc618ad12e49c284e51d6276698b5127116404568eb1a62d43987733a2885aa721ca49c418770622849e8ba1272049d15d1a41529ba32b084ac6294f2a4404e52ea49c30d1b1a6124950bf19655c4994d12b1ca998999475945cca104d9333945a97f05e22495a76196256a3ab62969289c90603130d0116510656ca58cb1864945a9396050d)
(k 9 24 0xeb4f453cc11a4419692c21ca86872a722724f525196234a6b520fa2a472a4e1ca434969692ea58c929394ec51c3e95544c179494aa95e714b497511a0d24d94d1526784e55524e56c8c92d29a5d49509995630c479612720d29d913314186b295a09d9cab289d2d24f4aa97540428e89892a3630c479372ba0faa78618e64f449d3b0c3394aa99e46c4b89d05544c5f84127a1caaa8cb156594628a94044f49b9552b44182b47292b4ec8092510225aa78c324e4d82d45515a51c509032ca2a47288325a758808c516a49d610672564043992d2ca33d0d1631061ca4cd3b24e274124434e52bc19c4ccb513a4949392d2ca898224b51067582552d2b42b53d17516429e72886af24f4b29611968089389710d15aaeaaa12a1841848b31410286886a4a0fa25d3311e3145748907f2745698234b2a26e14f12549d471254e41e89696a0ceaa95e2de4d8959021364185792b2726183e9d626e3149389b57444c0ce99a720f4ad9b505e53cb288343423c4b4759752be574aa95713a50c508b4a4a8d8ab0a74ec5789c8c54dc30c60a4e2965bcb192733c4b48d923434e560426662833846cc324e5a8869d65944b4c529ea383144193b44ca796533c51d7510d15233c2a8952b651d5515d35a5684189b98a9e846cc54044dc29c4c98a2844a8a916a50c29d0d13a1cc3489b95e0af53c5399e18a83853cc315a5f8819952665fcb38a125a0b5273956d))
(br 147
(k 7 22 0x15b2dc678af2ba30c4e4ef2561debc8bf12e265330bf55c37a1a2c29e82aab0a1a4f44ca8e5a481867a5a314ad8951ca6792d25e1bc3b8b096e55c818628fe53c95896a2628429cc30e53ac608869de25c8113b0b54348187325a4f519)
(br 134
(k 7 26 0x5cc8984bc2747726e26c8799e30c608914ec59c89aae25c26ca10c15e4ad89c9611222fc6099609da02658d31822fca18404e55744dc5299e2723f8295391ca97887860a261583d0a525c4c95e0cb44cb0a8e2bd330953bc4e55f29655c5595b14e25c878cb18234a9183ba5e2fc9b9891325a8ae8528ef1422bc61a66624bc9372b641c4c9d64654d080aba1d45a9572464e4978bf1863ac8d94b362a789b96145413a55c898ea96925)
(br 141
(k 7 22 0x13b2cd4f29c878ef0b32a45587598218a348cb2da2fd3d0fa276998af0af33c6044085794b3125844b8e533c608d3404c885a4e55e44ed252c63028a82ccc594a53c3ead230c608ef3129d93322a4acc89791d63143499512258d5d)
(br 166
(k 9 27 0x1811131424cd130c51545cd8529626e9e8bf0eb41c4dd2b6053914b14ab085796130c272c087748c0cb2953725656cc28ab1814ccba819ec5b029c8b0986574c4a7627211e4dc4a8752966d4bcade978999130e533c508552f22d2a3a5a15e62c75b2a27a40c6190713f246759332fe4bc4cc97a56614a18b0a2614abcb820ba9524e4268ab18644c968616851912b25a43c2c9331f40be8982bc47b6e5d4c493f2ba9d95708f40c2bc931392740be4a8e52322fcab03ac8985d3945aac234aaa97915548cab98b32a4ac5953913951d2d0618fe4ed2f089a724dc8c92b1862fcb3132488758ef25a2fc4b8b092d2bca18a3a261d69982056130cc102ac5cd3714a4f5391962fc2fc9ea0e15e4cc728832aa2443bc2b32e2fc9d102c091918656ca19c127e0e50fe664bf8b31064fd3d246b092f5b423244d612564e5910b792d44c3051925e50c95887907119584958ef31439830289a5a4bcc58ef33255ccf17e17f464958ef15e1ccb798626451d6958c09d98a4fc3a8b50e62dd2d246574579555844b52b2de55c8784893a5a4a182852d51c9789b8cf4e44e53d53c2942bd3713a2fcba9551a63043a8628c114224c488bf32a294e504ea262445592a1132bc659852b650c2bd0f2464ac4d95753c1d5612ba0cf2948113b58c23c9c9861f501)
(k 9 30 0x728a394e33c3487d30a4fc77881a0e50c33d130b61ca5789994a464ceac2256c88714ec4b59916f58c58501161454ae8a5a4a10f2d427457952074188ad11a1d41812bd1320e4049e92b14e3145f86291e2dce50c50c521e4056112e2b4979632964649e95f2865288992215e2945909d0cf2ac16d33c6598116aaa8a916624452a262262c8679b114224cc0903116244598b71524fc5ab320cf44d630ab1963589717e3982c8e530c1a52509715646480aba9c81f5250ea1ca52af22de27a34c56913152b09230813bc5bd2f15e56c5b8aea321ca60873047a7a6189ea5625aa389e93a2768a9d622640c9f8e529656ca195d25e23c4f4a512b3ac8a9191814941f59918658d6908f0e521e2a44b52b1de25a898af2864056116a2949795d24a5a54f0a52965845fd332be13d2452d1474e42e630569272ae8a38e52c234852ceb6543ad631b14fc4f4a38d8a7257cbc9192b62fc65ada50c2663944ba721ca678b318a4bc4e53f10257c3993b44c44c304eb0d22fc4e4cf32a5b4244ad11a1393acc51021963aaaa181065a0660c9197915a52a7a314b68911035854f13f2c653c9188116624c879031822fc69a020613ac7d16925651cbc93913b1f52513945537))))))))
(br 82
(br 178
(br 128
(k 8 35 0x2929d8712ae58c3d8650fa2244195f28e21c4d94d29e56c4dc1cd3b14e24c4fd5b1ae55c4dd632bc4ed4b2721ae4e54309b95e8189da463062bcb19231664784f51b22c33cad09b2066285a4b795727250caf25c0a69c90915a5644899911640c9198544c4bc1526b92f4fcb78b1a1e25cab8bf18a5b85991b0fe314810b4a364244894328244cab98117e868a096f30c14f524a087715a122599432ee30c86a364dc9c8ab2261d45093b20e2dc40a560d728655c9f82f12620c4d94729e2dc579850b222443a762843495b0af0e64250f0f2102958102664bc90a20c1e87711e284538bf10e16c3ca3615e4597729ea485492e10248891a9a40c2bd3918644c8695932c276658478d72bc5687f12e27e46c5f9614244dd4d0a916e408b08af30c3c8a581c4af5341cc314341965591b10927259cbf332264408ad2144dc9588b20655c61a260971869cab224432ca788784b9862bd2b11e1ae9b9234f4e5)
(br 103
(k 9 30 0x2749991926e3b8b88fe524418490fa4fc0ae1fc3495911e4dc2bc8b4e435c0dcb31325646291952c910af2365bc5987a0af2ac658490af15c244bf11e1e4851715742cc730911410d623c8b0fe43c0fea088f21e1cd1b13215e2452f09312226c1889d084a90af13b2150d09ca8227226c5687320e2dc62a76b189e88328e4e52517105051b2ae9e8790ea2090d141394b091927ea783b92e08b0e620d3b2326989d84798a2a44487710a2669e8af1492c265897a9e48c8388d4242821f43c9632de424a930a1cc6985911e2824e9251ca57486a261411374e4af23215e9287302115e4950f28e166418a792e2444e487a7a08514c890591d425c8d98a15e09d4e5711a443415e8692328652cac93729e41c9e8ef13623c4b8911564e8831124682a5391145c48994f2322ac3a9472864dc779070d21ac3e88313625c4984518a6989b89b9ae72832d1b2fc5049c87509351c6589ea3620c2bd0f0852fc2a4c508315e6989713d2728484289d43432ce56047113b0ea0c49f92529250591046a5e1a4b38851dc4d93724a8789b916604c891909b5042147f08b26e4648396327e1fce50e523c4184ea8e116538458830fe1dc89042923266236849965644ec8b0a92ccb187f10655846cb353c13a5992216e4b865a260d227a4294134c274278e512e214658ea276568a39411061fc978690ee25c44c9d31481)
(k 9 33 0x1372442369794b24627430cb32722ac9593706188129cd31122a411b2ccd70a709d2bc275234ec4dd59272102958971866589d80749132c584890b225c4c8eb0fe2dc548c32d53d1231664bc4ea1212f15e30c9124c15e2d4778914ec505091c425e6b92325658c4e4919411525c5091865f8759031a65c45f9092c217e918c325e8c8b09411d6424b892b2fa30c8c92356c041a366b92b32c879390622fc388d322628261a4a0929231025051b51c46cd712e58c7292f29a0d74f537123124ad88f2721a65584096e5089192543411e2cc8d8570e622c559224bc778b78b0a7e4bc7788f0b330c5251b0579961ec47a6e1962854108a29234d0d15a538e54f43b95d302434328ad2064e4548731162ac9b8b522626c4492b21e35c209410c44f4158d31de3888488918643c6b9030ee1047f01243993a1d4912ae564659630be26c8c8af11210446cc330240ca097e0bf4f46b8578e52b25349e9862a4206504bf2742fc8f08f4e42fc3f8a912e1c45a8ad11655887a6e06a2fc434c334c23c6994249809e5789b2925741e8a90fe1946593f0921ec4788b0e625c848bf186a08d32dc2265b94715635c4f4a71221fc524c30a734cae90323226e274698ef0e625c95a8229a4f44eb021db212658712824bc3f8ef136604a90e52841964e9122b4814cc1d40eb5247514e32c5795d30286848a321c42b5416441644acc09912e24bca794123240824c65a82548248ea27a698898e20a94f49c8d343c0e24b9862828481889ca7610946c8785f8a72749ba9202b5c4590a732cae90308f46425d2f08f6442fca9244c5)))
(br 160
(br 128
(k 8 30 0x8913b0af2ea2fc4d88108935c3fa66524499524342a81cd0928eb794d2eaca9132b2204499492361fce493a16e4585f89d952428434bf0bf2a445aae4dc2dd630b76dc2a4c50690084a94cc4686932c2a96d2b22145097b26e53c9713b3629f85d53f05f18a32cab9230cb15e1cc4293f2929da3625c2a99e0d715e4bc398972922851b36e22c5b93d2b244c2750926e4fd690548cf4249588552c25e4dd4f2768182a4974e45d43893b2c26182763996e62cbe93729e33c1614cc9c96e254ab8a729e58c1ac8528633c1cd3725624c17cbf139154af2960af424970bf27658cab84088517d1b0af14f4e44394d26e2882128d96d27e23c5797e3889993740c2bcad0930d64ec8191b14e15e4598621230c990b7284e5)
(k 9 29 0x9394324652c8d961156424cb0622244c8812e21fc2c90725e09093b24628492a7a6188b0812dc868ab0ab27449d391392244e49e8a39124ec8696a0a130c4eac6538a5a560d62d415e13a5382d9128184729617d3d16e1444c8711022a4868ab2c61fc8985a90630cd70c315e5686b92b0fe59853c92a3629c9c8ad0e623cac8c311b35c4657d13215a2089bab614e5596121a144bf053a7a2245688f1561443892b16632c458e515235c30c848d70e25f9262ce50c8987b12e22c35c8d93729a44c5987310222c508b535cbf8ab2361f4a387b0ee26c8492729c4b93932c4f4c32562b413d2bcd72924e44d8eb0e655c15e9ea7625c849190a734c509132562b46196e3bc3942d472a7a65495820a3253484ac20d72dc618fe1ca1569b97e12f2744487109d34c958578fe2642895d17e524618a14343944f51b08b12e658d30e50ce5a90d13a49a6615e0c0849ade5594f2c65788127e15e2149d13352c2dd2735c49cb311e0d72bc7f16f43443448c6711692a86214be98120e224a485989995eae9470b22faa7859a4e55cb18b7a1a1669290924624d1b13d1265f87308919622c8314734c1ae9e93f226464a489929649c242578e656850caf2ae9c8578ad15232c9c92e06946c3e9432ce13327a4e9372dc698550a22149f89092e24c3f835ca78ee5786588127a1444189323615e6b8b227a23c3e89315e548658e221a24c4f4cb2fc2369e8b749c24e2bc715e425c578812b4e533c1d62c29394f0fea3855133272b7875a6e1068d89989d58c1d6a3a921272a43d0671a4154a49a624a32d2b099a729d89c92122cc5))
(br 80
(k 5 15 0xea5849392b16a61880a1a4dc5b8b30fe1cc558868b311e4985b9ae15e0729b880a1a1445589391a204cb)
(br 166
(k 9 27 0xf25c44794b0aa55d0133c404913422642888112324e22c27225dad10f4ac4094f13d49c8c8892343a89d94e6588ca060e24984f44ad0123466d090a25f82766789117e124be88b2b61f49d0b891a1e4be891404275a111214433c810ea2e2538939ae9082064882897107943481a022129e8658e229c244cf101224918dc85ba1249c7588b66c44cb0ab22929b84ec80937245810d72048d4cc13333caf27a51c1f8310a224c424bf16e2644084534c244389331a65a847890a9234cc51011014cc314204cb2ae1275844093918a55d592d2102a4832d6118a34c498af0a22289c85587f35c1ccbf12e80a7a24e4c8b096f5c44ad91139226b99372b25a4ae9796e4c094312e3ac2bcd31330cb4043104e9a64ed2b16a1ae3d89ca4e5250d1012e2584a1818a7a2c2a485990217e69855a72848b093d464405030b9ac2266578750b51de2bd3b1022de8197d4857702ceb795b29650ccf09129c56c99a424e848af22245253d08303107d2ac9f9b533c4081cc772cc4e94b1492565f89c9212f2564d39571261ccc395f2969984254925d011212d45245f4eb314484be96f40c32ab494b4dc2c6b794b26e40c2bd3334c21a189332f23148cb229785791323248c9d9390972042bc38a1a272458578e60b6759030970752448c92124c2724798a1963c8869a62d4c3)
(k 8 36 0x809492ae5a4429273224fc548eb2c640c898d34bc6956f1962d4a19b11cabe9333022dab09231774dca38c28e51125cc5682512a2dcc68b7a5e202a49792b62145491a0c52455d32a05e4d71cab0a6640c7593b0bf4bc424b712f5a427217e32c809431a6998e5694758b72ae5a58116f152585951011c4584b5181314ae86292f3165a57113b48c585271816153d17918a12e585012ba61810f695771a530d3d38a67433d8b18b6145bd5d32a224a3861a0228e6289da4618a9b8ad8d35f4819025d40c0a7a559752da2dd6f2fa314938879794dc2456128e1221d4c346426e6853905161433d1943426ebb93d1864bd25)))))
(br 160
(br 70
(br 103
(k 9 29 0x48440856c9b266728b329a4e80ee578d72748693308153435c8313b16420d131041a5092f20e52bc349ae236928bf434a49390851646388f13929c598831392b5650e54042884945581520234c868a71a4598250e2308394710a21841a5952122057502509d0e2204908a192e46c939ca15e8985f02bc410e24e92124a3988d90927656c9993f2920b413a72a721660c9ae0578e24e4d70ce49c204b30bf4845388f1062b42c89a0691c4a4af213a9e8512ba40555159067424350848d727217c289010b218457882228869123020cb1c50d071484229490b71646388f10619c5686d0c222413a9082d0daba88d9661448088119410a31c9d1092bc1066ba4a302ba812e929232664f49d21aaa95d09d49c13a9da261095944497931a48c9b9332324949e9812ea575590da17c4d8512024c87d07323658cab93f28e4943f92717e25c338c706b92510539037832aca6b82d0425d4594e51252243395e48413d5548985920e53c9790a484918211121849d9391ca2dc6387d4242bc2ca9b93b35c9c9232262149e9552961ae598bf40427a2095a5484e42109d1042bcd71062fc598aa98e194204852f2144309011ca2a85b8ae95e5e4869552925d44084529a1c4c08b319606495)
(k 9 36 0xb793a4ec89a42574b48a912511b18e30c9b82d1de2245f9ab2de1ae2a8d34f4ad86b8c315eb186b8c326e49b020929ae638b317e32c898d31863acb789715e2a57508306929c6708109d16e6b8d32264341a46719630c59051d21152435556f40c74949d1424c82fca92469c8a59754ac0dc28e908aa60807590a54a7a18e8c854a7228eae82d22630c868c16056512710d09d4f5551472a435d630a94e4152a3aca24e95841982d48598a91065d46509d1964644d8bf1262a4818c33945d4ad08129248c3393b25e41c4991310632c0af2b62242185f12558ca735661c9f98e22c338e52a44789e9562dc5983497e27a698c31552722dc108890aa569790e25d4288c121aac8214a91121ca508729ae2dc5993b18634c2289e8a924c608c08ca5d5090a12540bf15e548811215549d11939412e5f8b28ca2049d96f4242dc7f0cb284395750bf15435c578552de4989c9a61665688d8a730c11b1549daaa0e64e923196184b09192ca21232982102304ab8cb2761449c87114213a728898d75940d7654849c518632c5f9612e2644daaaa724b2a9a1caae8849323026f49c95d1950d04e46b9611524e96e24c35cbf1964481ccc10932a4348a1255330af1791a61ca5f85499630ca71121947d1391425748d93710910d4ccad92b2c24dcbe969106b998f14e184458972dc818992ba1542acd32762b4e519530c15a6192a1141aed48ca1863e8395330ca524394bf2a42bc3e9960d72dd130af03f8af1167291313735cb712e2b45f8c32aab281ca9c93a704b09913127144499533a634388c327a524ae8812d2254b2ab213213a46d0921a17c4095d14226c9d9131a61545690a05b8e6508a90d3236428b2a2625cd48ad05a24c618cb2cd01))
(br 64
(br 86
(k 6 22 0x10e6386f1de1cc508cf2fa134998b72022244987284fd012965bc8c8b2a7a1ca6198e21c3952706393a6b8729d6564690b68d2908908ca8d2aa872916226564909520b7a76404c70b42b2808cf19427480895186598c1)
(k 9 54 0x1ae10608da66399212ae4fc31871152679370d656c808a70f622ca19231064e9192be1bc2f88f2566594725a19629ca107324c19e5b93653c4b8209571fc819ca2644ed2509193a49527040cd72021427297508b2763e80fa508993949185a1a4a70e60de4bc8189713217c398a90fe5586b872a024243e9262025b85b90933cc705392710602d33ccb3064acb195b25e4fc999010424b726e4ac249812ee49ce530616eb194f12748c32c4988a16c4191b5bc4945592e14e8193a0a115626ce51de23c418a70d72026386d24a0b42145f2a4404348851755504b8a10fa264c705b903404cb0ae49c498a721c1ae6790121226449c7d2ea28513029cd705b1147298e1342e87d0a14cc31c4e932156499d60c70ab0ee1cc4193a728670854042e9a6152264891250eb06ba0649c318d32465642f89b29c84a7a5743092b2025240d729a0bc2c8672744b95d116aa8c72764b44196e1f44982153b33c12e4cd5510a2e8ca9ca2a819e3991b154698ef11e25c968a710e32cb28991520548554d7424450f6679270aa34c198a111e4944b92b10e428eb2cc2424cc3493f05a5643e8a92fa594a393a608424c716e15c2686b8cb33cac98124e494968770c724c4047f084a0218e3048187f2acc08b724e4486390a10a4c8b310e3ac2a8691941ae292575092064ed012662241844d8d72dc4ec4998213a6585b8c7166678a69324a8a1820c49ce50de6583086f1a43f88526c4988f12d44c6982f8b719c24eb78aa2569b91b1070cb20c4b52b29610a7293311646cab06f24e34c999470ce1a4a711312e2c81325382a8a72b24293d1821264d9ca44c27483072a76548a39de20e4dc9097327a5bc939132ae29c4b9492dc1375949e92d23648ce529244d3312325a959d627a44c8c891a565989d8d310a1a44d93323629ca58972b28098a1272564b88524a19c998eb1ae3bc399610973943f88b18243425cb3061264c3))
(br 134
(k 6 20 0x52cbf13625c9593b1d62cc5b88318e16e2d416e4ed651f49688313652ce514d404184a72ba2540da29ca692316a2149b92d1d64ece5284618424808cf0d24dc97ade2fc4baaa0a389726eb292d2745395556418525)
(br 141
(k 8 23 0x29c478d710a22c56818cd70ca22c411a61cc106628d20d25087592e10e5a8b69472ac314b30c527a1a4bf14724c4f45f87f0972d45698612529caf061a7a9982744f410525594288612ea0b4ae8578d26b8ad2da3946389518a6781a4d710e3ac448a11662d4958c318a5a4bc8e55f40c2b68c515e15e3ea020d72cc0d71064e90a5f8999163ac2a4c70ba5d44ccb50c73942cd3b12a34c34c29ca918e0d25f9332862d4338ef13b20c9584286622c292958bf0bf2564ed4312b4f4759560be5998a18e508838af2e23945089530d09)
(br 155
(k 5 20 0x9e8bf2aa998870fa31c728a7147314394eb14240c4a9490af4fca7881a0220633d3b0a75a431525)
(k 9 25 0x5aada3956d28e2ae9688a1b4b894920605aae98d0c5534508568a940429c8512a24e5fca49632b655c978a15543944254d5d429c5693b13a296629032fe4f4b48aaaae20e4ad2d292142aeaca014e2093aa39521c4d684e99e4ac5a84298a524449710da14450a4a0ce24c618af14e3949d9752f21c45f85f29a35c508ae92b404b48fa25624e214c50c54ec5b8892064b4578539422e8968b29ca0411f49da5620c3954d2065e41dc3ac9b20624c4e91318456830a7a1092747312b2bc33c4fd2f35c1843952d246254a70eb2124f49d8c0aae13b3152d0cf4fc33c9302d246b8872af2292538712065744a8d214929ae29ad10a40cae8a91442562c6978c0a4a6294d1664b4bc854a7a2fc229131122bc6b8ba25e5089586292f1162b5652aa4ec9184494d4fc315590af5d481a0255829c4fc394ab12b4bc479d649cc50a726c184870729d68c819c9d2bc5f8ad0cf24e6b97914218a8090312515e15e6792b109404495830695e433d2f34c27e6b91915a284818eb25612a6992716a398c3109109284424a912b5544ad192ea5a49f98124e40c9186290a20235c9516a0c5424438890da2545a8a70e640c428a10522bc619271ae2b53b1810d751c9390327e5d4b48c31125e52531d7d26613629c808af07d2465546299e2cc9381066289320e1fc389014245783953d11241ca48312aa1c4809ae4e86d1491ca56833caf25441c2cc538ef1362248394f1ca4049186124e314cf0a217c852061064cc569271662667592e15648c8395710a26c5989312e3bc818af11218a8c92d2d4508315091062cc5687316a21c2d45995e3bca79a615213b3944ec830b651c4398a2b44acaf206136428628e53ac40d2714b2924acad8ad2066b8a4aaa27a5082ba25c308cf394538c54250106536a5f4679592541a4919030e6464428a115e24cb531c2b4394c730d6f))))))
(br 76
(k 9 30 0x3d88487526640c4894913d5c48112f4645b448841352628950c513d5c4710c51440f66296d6446448c96a1ca49c8c96916e144638814340473141e88516634c2a4638b31ec6b8b717e2bc0f64f41ec848b729c599022fc3893ac0857ae24345c4b51222749e90f1ae2fc939892765f484b026445b8ab18e434539256b413a5c4bf11e29c29c5f9271062ac7298a1045b8c721a4946906b86926ebb8a219e06bade9e8b798a2aa3889ea4ab890d26e97ab21364f44589d21e52c3e88715e51c9f9432924349187b3125dc93a2a0af33c3987f14e2e25f86d08a214728950bf4544791b0d74346052515931c8c9910a22245b91a18e0f6a4969322434610214c725648c39a7a2aa8693b04e9ca31c308972ba524b70fa2444d9750bf5942928499e2546989798a15e8a9134044dc9d9152263ac4f51925a49cad15529a2dc9e86130229c638812022b2478488932d2569860638a74bc750c730c29d2d0e56043e830c9698e4b81cd011ca5e4950f622c30caf1662d4a1)
(k 9 34 0x154181404819331ca22c552725093d2120949993d2b651c7593925e2bd55322584358509966b81ae9e9426387292106045518eaa8932324091221a395590412fc29cc309c9ca288578b2266404610728849ae408c717e159205611261849c9490b22bccf0849025c4c489312e22c758c72064e42893717e2ac578292f26442c8c30d448472aea1714249593717e30cc8901594274b89011660a12265b93334c274d71862fc458970b233cac8ea072ae2849591c45941dce51e418e212b2a1a6a45b84927a114a48590c2584909752b23287d0ab89395e40cbf2ca194308970e60bf2bcab0ea14216490873156434808eb2ba25cb310214415e90899a1a4e48c88112e658c32440d72cc5b8ca44c938871d62bc4188f2062fc6389d0fa18ea499114e65428959142484aa9392a42c2205092b222467880a1a4649512106143405793365448a5e868650ea5241098110d242b88559816146052b14b4dd0110d5d40958aac49094348918d2044cc6050d27424c7d00e69994710e25c618eb05a6e43e8490c22246515e0e4a48912aa28440893435652b22425c49580915e584129010ea52454a7a464c1))))))
(br 145
(br 100
(br 117
(k 8 25 0x1562b45189b1dcbc9374543e94d2761a44585b28253c9f9210a0aca4549d8c516228d1b080a369685d8bf49c4644e9de04c95a28e5bcab0be21cc098e57cb988d1162829b8394c727c9f92d1223045884298a49c52a261252425f8c5125264c3856a9e464504b10bf27c4dd1510120c5184898649c2ad4740c256618e528a23c899390fa4948189914621c938a513e2c4a10bf93d26e494bf1574bca389b8ee2ae4d93912f4545d881a4226e4bcc38c115a2c4b993f46440d2727628533)
(br 137
(k 8 29 0x49ccf11a2842ec2029b947085314a9919085595071074ec4684e8b12442eca11561e44d8fa2b4598a2a4a19e4c93f1161220912ec9d0ce28e4949393e21c294c520e33c598990c539456a1e29e2ec1f50722a6089281f5411a44085728619c838ab13e0aa4193a0742385f0e25d833d6326c154731452b42b4348ab22c46856925116234269272ae1d44e88729e4c81f4e50aa5149c925156508565254546098e0ea4bc9d883976584af88d1321ac4f8790a1244598489622942946528a43431d271164fc728c530c22a8799618a43cef)
(k 9 45 0x2c54f166394838ab19e27641c3e9192724fc508bb26e50446c429670ee132838a0a1a0fa43d5727221a9999e1423f8434a29391469d93d27c22d2129413e5d94f1021b4518cb0f24fc9092d0c24e48a87f1164cca7133304504448a7256434a2919182484b793f28e454c725e15743c5397e5e4232a28790a721c6294713228c8088b24220e2ac9b0fe4fc9785398e81835aac89ea9e304a993f286968a114a2c2a68cb2762768c945041d2d5bcaa94518e26c6095327ea083050d27aa393913d4845048b053d5530e27c5288530230496939162504a28e551c628a7a0e4dc484bf40c2650f10314d29c508ad2822cc9ea662368aa4e087b620a2a89393321e4428a10e252a4a14527a5dc9b94318a484598ab14e9d9070a546c3f9870c5182bc85b0c128429d390c52144c925282464ef063863a0626c3987953ca886524a5fcb9853ab627c5288310a50c598cb18a4ac358a7a42284b887721a504289592762c62843b9460942291e1943e85b0f21cc4183a90a19c8184b4a70f21cc13b314a323c508650ce55c8708f4bc1766293e18a9388191a54c0c29e85531c31c9b09118a4c85d94a20631cad41c2863a814ea78a195a8394b28e14e2b5030fa206ac98e2cc5d89f276234628a54041762843494123c6292528a588284ac85c4a11061f4bb08a5948686541c3091916626c3589f28249c5894d24a514c111610d29c9e887136404328c525632c478b314a214458c112228c7f1194cc31d3f08b3bc8a8e511b2fcc3)))
(br 88
(br 160
(k 8 33 0x17e6183e89540c3386d1a66f49287f27e2d47288d14a618a22742853714529c5152d14d32cc1840d3d49cac83942fd2720e3050318a404630a28bf5c493a3620649c9905d90d09f30411e5182a9763143b86f1322d4bf98627493a0e1769b96f27e34c659334ec1321caa697e51c9d9714c42d44ccc12362a4869de14a13e4dcad8ef4ec9987f1a6264585271071349f85b262404ab8cb2dc4ecab0bb23614a2ec4e87f2a64c42486d0c21f47724e4fc5485b1462024c4cb0694b4778d309a67855c9528a2ae4b4a9aa251c4c8b324a21a0bb4b54f2e254caa90726e51ccf0b616e4944789d0fe22ca10b71362b49c85512a308b89531325ecc312d314434b512f28e41cc113b19e9f825626a5a548699de2026584ca4e8989390d26e3944f8bb2ae1fca392f17e1a65082592f0fe2b4a78a6b0658cb88991864fc4f93b28e8189b92f30651c9c95914a46c3e8d31422649d8a7186315010bb44ceb)
(br 184
(k 9 36 0x1328791e4549c8d32ce2d49289f17328e10f11627c770de52c40cb08bb266554a2aaea783b8cb2fc559532fa0ba43d1b0a612a4c81965f93a5a81488b0fa5346789f3165f443d4713229e5a8ab2a646cad901276b3881a4a46451d2f4c446ca7077206839790bb11617e4c49e93b1572a47285f97613e6984599e17e5aa1e09e2984f50321a28a87a5e27a24a5f84e99e21ea69510b54e48c84713e435670a7916838988cf29ca514d12b0c528e2a4a28bb2a24f54f20e20c5f92509a041204a884548b11a2a43185b19e14a9293a1fccb0c11bca98b31328792f2f25b82950716a13a659421252ae4e48194a9f829e56d072320a7a7a83aa24e44c9a32364c49285449c95b25e46d071765dc928955e48a94b1ca4cc8f13928a5b861cbc94329e3148086f14f56d0732e4cd8f16716a46c7f05fa7a5cca19312664e48a93b29c1cc83aae29a58cbd91e2843689916a838d323620cad92b2864c4a5915266146538bf27261c92811e818bb16e5cd0721a2fd792ae1fd4705fa7a4948693b0fe38853d1b4fc5985b1966189285147729e5350f2c2464989432de3029d93f1521969c85315616e4c86587f1a653ccf07730c4e50744c14e8194522646c869150b66049d957262758a38b708c9d629e8793f19e34ca18a7a369d92527227252d0709d5cc54867a26454ef)
(br 178
(k 8 34 0x2ae294276478d325e868611821142c8a88ee3a8a518a30a9c8478d21bcc341c29e83a322764f826d3b12d3145d8cf2728791513b2d426ccb24a060a1a554a8a7653c549852a630cb397913b5648a93924a464aba661423f84ed0f4fc4353704ed5128e4048391953c2be87a4a2ac2dc9904d31425a54d0f4fc16f4b4a29a658c8c9152725ec9f8a2a1e4dccf0c296a4948699629a41c658670b64544c8b51a661a26053d6f28cc32664948a96727e2d4a70a514d1614eca990d2c668ca284886b1461ec33847a8a1dc448832ec6989d1828389d8c61a64c853a721fc53d2f10d25e4045495930627d792664fc9b8ab16a49465a06083a9a618538c632cac98324a46c4c8a919e43c5597e0374dc0ad40cab80dd3722c4d87b16e5f85f4cc3f89b94e51c8d88130e16c59d3b0a72846189f0bf29e979d6102494204a7a322a22a2508b7a8a5e44891943443599152454ef)
(k 9 32 0x4ca2621a20e93886aaa2d449ce504ea0e314a593d714a993f086a9e89886a8a2a6435254b427219e87a262d86795629e09d5bc618ab2a696a62226528ef0c316359cbd8b524e2de49cef22a29e8785194e19e9293f4ec21a5e50f24a29c9b85fa4e30ccb0b52aa4e4a282653126c928ef25e4048a92713132ca98c31564dcaba6617f4648a9331461fc4f8c12f255c4d8ab1764049791317e75824411e434e5202af8bb1522be3e8570e620c295310a7a4e4d97e13d23c9689b11652c9b93905a1fca28ba8ea8384793226249ca70a791e49c87a7607320e1f44ca4e294698a798a404b98cb21e5149285f8994c48a93e2be2be9392f1064ec4c89f22a51ceb0b9a664fc4f94521a2048a89528e32c3e98716a4949d9568180965e4538b1a0228c2850d30c4c8b541c9f93721e18640d27101186554b092d2864aceb1c116e3048785096a16a8685d90724e404458c128a4b49f18a898c39274642fc9b98710263c604a72c254c40d63107404b98b721e2ad3d13724e2d82ed070b616a818eb27e23c89a7621e30e8689394e4dccb10114e67865a6220e58ca189f14e49c89859d01584be880aa62fc4050d1034bc56d3727e302645571132066585da8a10313213d4733611ead8c331e21e9e92f0a929c514eb35a4ec9595326e2dd3109f896b0256d1333c51c5f93f2e641c6793b46451c1f42aa024f4a153c528c52be6643f9792a2564aa931086996554608d30e63b8bb31e5ec4c4bf25e8795b27a54cab85b99e4fc206b08a149c49cc326e13740c979270b64eceb1034e42dcb313929d330b09863ac30c43c4f98233c8391318a9d8a7a6220e9e861a322a4bc8a53bd4d))))
(br 82
(br 178
(k 9 32 0xc3171214a593926e2ac8688b13a1dc3f88941c3ac0fe544a71035149120e43c1514348c9472454f24a14e848c31525f8b314227a5b8712261a69d843c2851310d2048496e2445993327a464a19030489d64f4869092fc17e9790326e388a095746c21a4dcbf212538ac95953d3d2f23945a94d3a2232e092b21a44c28a9da126c497939050a7a4e5713220ea2844487d08a28c72989072a88b88c089ea9e42481156a084eca721e60c3a845ae2284418ab1a44ec8190f56c2442248121220c508fe14e53c50869986102848a316a1024e96e13b1f421d09109284618e22825c4b093721a0c4ab87529a4f4bc8b52fd072ec2826987116a1a62fc38a7a2dc508a3152778598a716a2dc929090e230c5091332c2729d90f2f24cca793f1522726590325e2b29e84e53b4649b84e96e4944ed410a2a0646c41d3d3225848c9092fc3acef3142048d828a849670e24f50728258c5395b2865bc428a91669d9331962829b8a2a5e27a9f89da1e55c244b09531ca2ccad96d15658c16559041514a18a91964f49b9334e455ca993b2725f4ac8cb26e23653c539432964dcc894123240a4a04508d85b4ec7d06e22ca193324a5d8389662643c86916e16e16ea296724a8788d97e8685b8276a2a12212a89392f20e2929761025bd4f0bb3942cc4248134c298a093210a9f8ad13731443c3f9791562ec5693724465a2613e44c489de6782dcbb046d3b2ec6294713205ba829d94626c5699e23c4f8791224bc9f8a921a2cc083a72544851025d95715a3144ca262ae75821a8491b2149b94d2fc41c8490d2844e5031471466588da7a07a2447298610941c244c318a4e43c94727e29e9b90d11e32c6794e2a60912ec62903256a693f2364f43e8a943d01)
(br 119
(k 4 12 0x13b19ccf1861cc3f89d18a4ac87862a9a2fc518a9)
(br 160
(k 9 27 0x4f44dd211d64249f8b313207317652c5492746c6985d90a4bc9988f08f07c6591b15a27c69a6e53c4053107d4845384389949d0313114ead8a79274fc2ae8da8e5f8c32261371d649d5714e52c998a31a656c5493f27a5b86598a0d33acb38e52b628c4dd274ec55c9287f157404bc88099656c9e8aba66196a396711b49c2368094713620c349320848bb2151b34c274a711605b2cc49ccb28c264ad13b2dc202549391066299e2024344a8e51571fcc082ed13424ad93310e2144588f1964f48d9032841022d43487110628453855a125d8ad16e4bc4c93d16149c478209272fc27a40cbb30c44c5b8bf4040a6942a897655c9c8849ca2b4a38630bb2dc4bcab1092ae8089911e3b82e24ad5113a26e8093914f40c93886a3627abf9762ac58ca596e56ca288f4ec2f27293d1122765488f0bb2745185b13224e5b9372265141514ecbb31a5e50d14e17e908d32a62b4cf0ada762a4a391b1a654c9592131507)
(k 9 25 0x8392118614f3149c89926624441cc34ec4ecb307760443c7f03b99e41ce508d2a41dd1316a41c9f11229c8093d26e33c3e96f1ad43c51c07a5149f13a5453b2f22d455c711223b88b0b554c9989d9d616a5487b2ec0fa879a630219edc8b52fc19e53d0f28e4f4998ab1332fc4684f9464dc5a95318629ccb05397643ca889797e20e8085f98a2a69986293323c266538622ae41c4dd271a65449f13323429c27d071272ec478eb156c3862883a8e272a289e91921a6049892754c9f93313b404c30ab05f93a538c520265a0614e0bf29e83aae3148086786b453d0d4ed072b6848b526621a4dceb041c9f544c4a320a294d4eca8a1214c4c85da322b427cc52f22d51315115744c2898149449c29d0726e9e8559252a649c9b8a726631467889a7698883843440a0e5d9312024cc3f93f25e21a758bf30c24a59ccf2f24cc4f484ac221247889a7e2664250123214d24a87a1a21e448a315627a5a8c32a64dc538c532c29e5d89898a544808ab10ea888310e2f22a2999ca2663894527e3149c91913227ac28a919f272b88a2a4a1270ce21cab9254c50f0539334c5010bb434bf0c54ec21a8095327e4ec4094717661814e6193b4f49398126e3465144e9762ac29cbf3221869c8a393b1562fca8a1a27680a0e81ab213e28e4bcc688b2b643ca28a290f58441c7292761c43d011534f49b93913d5e427ca998125e3ac9ca122acbb1034cc4388f1965091b))))
(br 160
(br 76
(k 8 27 0x24a2024248988999e41c55c7593e34c8510928c46cb30a93bc9892708393ae08428da2024a880829d09156629270c2494691092dc44cad11316c5398e34c5b9312b620c75883a0249c2e24e86d1dc9e91b1661527793306798e568698c715a49c4e8d29d85f84aa0256c6995120e4ec1a53d24a8185389d9462026398613b12b276849b10c27042298a254998ad2065a85bc4bd0327e5144e862a2633ca99331de46ca91a630c75a5a1072063bc939132545b9251664f4998ad1122d4a1018e50a0e50c46c6394b3149fa124f427d2709b4b422c518ab10a27c5a9272862749691b3ac21cb30c530c999033942745f92b29626c808950cf41c5992f10144c41cc31de2d50d)
(br 137
(k 8 23 0x4259518620e4ed5b0ee30454cc528e4bc9b9790549672f64093f18a9292d17641c5157118650cc726e24aa38b192d4044b50d5941028093724256c929811524fc598c12840c73159310e604618a11821dc339371162cccb06290725e2cc618c2214b28c128a51c8692d24a484bb0bb18e45862a7e40892b02ab8204850c55149f9792424b4eb0c51762023149da126c4315210a130c608cb30228a96880a7e2cc5d0cf54408093a154a28cf2ec4b4b2b264840d23098a20e608eb12f142a39024fc1071352d12a5485499619ea896e1a631c61a720cf32d2718124e778b5)
(k 9 32 0x84883841d3b1821cc93a1220e429572625d89d84aa5a33cb295728e4fd0110708329d030bb34c6593313d19e4049586f2124cc509364942a45d8832b64ccb9965196404c502849d90141c31ca92ae34d0918240c9e8cb09b4c49f93318a4dcab022c9b28e638cf23620e5d96526656833c872cc33c629de0ad20227c42a0e2764945694e2029785692a0848aa29c51942a68438c24fc998ef0fe314599862124ec2ecb08a92563952d2f6434a585dab615a67861a7a4dc9f92726648449ca28c331492862a324c4ab8cb2dc29c958c312f2ec6092d27655ca18a2a4e11e9993f09b1522dcc505098e40c5393b4044f48093e18a779d605397e4aca68892ea4ec5b8653ac5195b2a24c4678e509d8852626786796e8484fceb17e568759a610d16e1c455881112759650bf2b4838cf1464ed0113d4942a49503290140c868e508198ea38b70ab10d4eccf0eb49441c9526c14e4190915a394a102a4388593ac448d305529c5b97e23c568a31424ec9892719e2542625f93656d3306790e5981b5012764fc9387f0a128c49c851ca61849ca93bc0a726cbf32c55440d253048d0869024042ca1541dc80947394ab8951a611e6095141c3aca28d3182544b8a5e4fc9984e94e84925119314938a285da0e4b4479371d6304928c546c2accb10a10210293a062fc314ef20234c7593f09e23c4588d2041784b26629c338830a218a608711121fc51863a0627c31ca9101284658ef10a2fc9b050976314bc8852a21fc809862d47d)))
(k 9 29 0x6787912221e5984cd0d34c5f8759822ca9e831c9d01e533274bf40c4349093b32c1364e90314e1e43087d1d6304810c101d49d6055511408499e2450d3022ac9d2424e4759031827289da2614609b2128796e21e40c9897e20429e5ba6e226558848879824dcb30bf29c4eccb20e33d010849331d60bf4c5033949e8a12a416e808cf196224950a308129c8993f26622c608ef30221a9396518e32c5f8b30ca3943f9861271092269699e4dc5a9730cf55c428548d61fc758a721a41c8190f26e55ca39514c4939092324349294510a33c55d1509122a4dc9293d59423c9b2fc4ec898eb206544698b520e2889889d2dc2fc8908a9331cc7784d26e23c9e85f1462a44549110e29c3acb720422a9d90f25a19e988eb10a2628182a498936538678a9424c70eb075a0697883a2628a244b8a7621241d650a71ec1c4450a922698855d091a4191664911034c472a5a3224c4ef3141a6538a31ca31c988b521a618988692e26049e8c315a254b283d1ca4243ac8521a80849cc521e56ca788d026c97a62638ab20e60418a9897e18e759912ca544bc853986818890a733c30d5714519e89818a6393727e2ac9da06134b29072265e50117918e56c43d3124e2a2678ab12761c5452f1033ac2a5650e530c315531032d52d0468b31de2dc67a6230c9da660ea19e988a8a8a3944a8b523234c61a120b714e9d8eb2662fc8084ea066444d92718686a9a1a621a6385b8c725e4dd0127a104458b328a49c5a9424c8bb)))))
(br 157
(br 100
(br 119
(k 9 24 0x3ba26879492ba52ca093724246c2753d08d8a8a2650458925242998ab10d4dcaf11b21c16ccf0b14ac44d2f067886a664ea4e22643c9f0d728229649cb11334343987519e8c84296611930416257a266185298a2824f43a9510661bc418ab0af5bca58612721e46795b28e3144f8c325e5384ea0e1595749996911b61440857ae227a49d4912726e5646295b0ee23297a82236465510b0a4e9c8c2a5a2ee1cc4988525e434294af0de27c6295b0c549d2113327a2bc308c124e4e462a4a0af57ca592d12616c4187724e1bc31457a6e3384993715619c9088f10629ca192551c48492a5610a24e48a0e086a4ea392f0854b4379571274ccaf8c52a24f49292b119514a996f30c51c545193824844594115710661887aee09f19d671416bc30d072a629e8d841a1a1224cc588b329e43c6f03e8c359cc999f09e56caf8af21e0ee53c928c351c654831161bca09772a629e8dae62b25044086f18a33cc195b1165bcab44cbb04949d46c608af15d2c4398c313e52c9c92713324e485190a7a0e5d8528c528aad89ea5651ceb)
(br 131
(k 8 32 0x214a513a1768092d18a4fc9792b21e284479390a0a5a3093d0ab11e758790eb28c3ad5d14f2442949b11a14a33c8996217639452949256574868ab1d64f44d8a327c19e8c90125e5245090d11e26c9588711b4b47593219e3ac5048d93f11e519ae19e1ca465131d66385da4e12227451a2a03a93a4548115954450837962154a38eb1414045295a18e4642c457d6149c9b84ea822064385d90d294b988a92616226ca310d53c4784e94f0de24c588a325a23c63a365380de8d8772a62822369694927a2849f95b0ee54ca32724ac93abe1cc28d7306616c4d889b0e4bc24e5d8a327c6b84b4a30de40c4f92f27249ca711513e2365d86f11516d0d08f20c46c79027d812a28a8bb0a3214c730c2368a92b24e51cb09371562844489d1760b12364bcc34f45550d0fa2c2968b2a82394c1)
(br 135
(k 8 26 0x1692a2a79130c726e578552023149b94718ea78a78ba1222754d08b1d4404d70bb4352d10d51453c992fa27a5a4a895b18a53571034a0227a5195110e51c638bb0fa4acbe94d1363155d15114f2c55905d94a14f4f56528a5ac9589b13ea48c292b4e452454496901142534994bc26ea787730a4f4a38991ca19c6b8c74642ec4345d8ad1665bccf1894f52712b1011465455d2b24bc9ca2a14a051aca608ad142294cb9ae2ec0b1202bba8a4fca888d2c257886a9e2caad8a894544c2c66b821a6b9972d6b9a9211e8c9132b661ca8a5e1490af1825744eaca6baa6232454595392ba525470b10d717697901146304c09512a64f4c3a9a11e51c8695b2a62c26b92f1454052d06ba924e4d796123256c2b55330e2ec5888ca9e25e89ab203aaca464569ae13a4587312644c628bb1662c51b1452b24e48c97f49d33)
(br 129
(k 8 25 0xa78a193622a25e484a72bc454eb14a18653cb5a2615931d2513722a4389bab62264948c95b146504830ad95e5045687713627d27086886a4e5386b28e44ca295f2969982269795e9f88c98924a04eabe52d335dc5449fa2a0a492222c9296114257a6e22a60851caf132284b085395a2f8b282b5371368a8de27ea084eaa627e2a2539861862bc9f10604f881454a729e639ae08aa6e2b29293329e5848c95e20cad853a8e58861d1b0ea4cc908a51622b48a82951b26cae94928e8a92d28a584568750b62044594e21c1826b98652c186909152ba5ac589410d629c9f0a72ec5585ac869612665794f13e2049094718221c4589b44cab84bcaf4fc41a0224a564c5)
(br 117
(k 6 20 0x11b13ab78af11623c5692f0d6132599ae56c5cc930ee24224480a5611e8c86398618e4045588f27e1f4a788b27c2bcb9a660c74ac9b8a12ec588c5)
(br 141
(k 9 32 0x14712644c92a6e54c998c30af53c51825e9b8c51caae93316626e4896f0af95eb394e27ac38a390e14f30c5b0b3a5e29ca99566bc59d4b155232584a494f24a9f88a89b85393215ea0899a9e2ce3ea5eb986194150c28214e59a7a31ca595f18a5f49f87d28e93859c405372c2464af27e314a892124a53ca188b1ca28c4394729423460ca1824ae649c2d92527a4349691531248537232244b897f24a598ab2bc295872a626e97816c872744585191e2329f93305995e61c3489d53c24e214b339424a5297614a49c7d0af31c5043469baca4542ed87069242a38a38af4fc1f463941234274c513713a568488af2cc53c6396f54c434b114119c23d330c72de97a2667859ca72962ac519730be21c5455f2de23c8304dcaf19c2446f0d62ac4988329e54c2349390e18433c7d1af2e699821d2524e4cca79671cc2bd13127053a6eb794b16f4fc388613061bc1f4ab0a553c408a110624c2bc8506754421d0126644d410a707d294e505195e2c4538810e60ca4e89326611c378831423948991624228c8f186304cb0978c729e0d6579472ba9e825e9e9562829090d24a5548a9af0ab61c3184e94622caea6630c2ca5797129655c5cd4f15a18e6246904735e99851a7e10c23c5198626ea0857a5e0c723c830c712d5bc9b86311e5594e1461468a9662a2524a788a8ea29457925282be8a788b0d630c3e8af1154ccc1115023cab5c53310e22c2bca728620cc395315328c22a5796652c2ccc1046b022e6ca98f11e2643e94557428e4ccaf53c28cc340428c3782ba9b93f28e53cb786f24e579121564e8558a7946568558d621c2741d4a329c504a889d0a3404c394b0c21ac4388f1022948d14126623447a2614f0cc910ab4bc2643e8851224bca986b11621c4305191a204b333cd7)
(k 8 28 0x30e1769ba9e28a868ab25a554928812de5d82bc9b97654d4f157244608a89ca56c4c84718a4545c49c9872ceb581bcb7ace5cc2e243567202504408378e63394d09b059ace3b9012ac5c5191415dca8a66978b78b38e6504908812ee9f853ca08395675ed2f0bd95753cb5a6e204bb9211574949f8c127c1cc5d88f0ce5044e88321c4dc53c185412a21ca8c8a0a4228a9299e29eab84945da5e8a82ad2f304c70479252ec8a88710626c5098911a2b46096b086a665789f1334845f55725612b31c9914f4dc31d3f51c1872ce0665d95e979211ca3144388128e6185ac808b888cade09e869214ccaf0b895e158504cf0f4404b3037ae2488114a29252bc4f9212ee6249b95127e2b515115304308c31026b88a82b53318231c8a92526e6b8c516253c8b)))))))
(br 88
(br 184
(k 9 31 0x17716632c2bd472ce304418578578d31f4274a3931282244a885447716e9785795211e9c84ccab07d34c728e6092a8e65c978fa8d99e15e2d23e88f1365f48daae1a62ce6792527c07719e4c45493a5b89112611cbb2fa534aa8e51362544695e0732dc559a613a46d770ce378b314707746ccb04899e0cf2dc9595e51c4191b11e0ce4fa7e15e2dc5989d2a65bc51c770cf4cc1dc911514342dc8f0cf21aa781ccd31d44bce52ae4c8c50ab22a5bc8d8912be274a78d3305130a522c5a83ba0609b1f48d89984e577232a78e50a691928a32c7d44c5dcd307d5ac598ee26633831477264236196988ee4f49c9192b66785347d0a790d13231467a6646d1327a4e4ada8e1311828a848a324bc19c579a620c8d8c51765a8808c527a0dc6795312b434a285a8cf1dca513323660c4e5152aa4049e8811332ae9889f2b64585545aa2a5744c88a9662a2b184aae65842a699a3216ca78434b5152584a99451134cc7289918a1554d09b13a53cb09594e40814bc9b4f42665147d1a65284344549d2a64653327a63cb18031060bc2d91611e274555333162647298116a9896e878294a18e50de694348af16a8d94e17675854c9ca3208b464bb10d21e958959822728a89e94146c4e44bc87a26264cf12f29d0703b97615341d190af44ca38a31a62569f96f12f1c41b5332c24c428a979610e65dcab9471a64c50310729c41c41c8a87314ac794f1ca2d45196330e29c659431a68d857a4a2362d8b329661813a5da1e16e23cbb85ba5e21a618154bb27e83a3221e6089799e13d4bd2518a604ae8988569571a69996b1315044c89b1661a66189991615f2d223cbb97b1164ea4a19e9f82ec9d24a20c5993f2dc2744ac7d0d34941e89918659caf1252a453cc5125266133254ad96f434629821764e4678d30ea49455a3218283a2621ea589e90719e13a8983d0b650c338a90ad55c998b30af2aeb385994e2ae41ceb46cef)
(br 160
(k 9 40 0x4c4514226579511325d49e96f2ca3144e8a515a0b6548a328654c598cb0ce8d9671066792d2b6065c7d2ed7b3468089918a8998f2862b4aa9631a65bcae833c7d434308c116a29ead95127a2368c94b4bc434498cf18a9c82dd0d10d2bcb18ab9594045692d0b3464ad93d2de998152969312fa54c5588f2ae3145a8cb1821848da2619e999512de52c5853923258c34c9f4fc5449ba562364fc9c9632564f49ba4a1014cc9b0771132ec4787330c2ec979d621a5442a29ca665bc9e9632622c62a24f42786129e574a596f1d6ab95546c304ad07715e46d190b515e555370afa2620c929bb2c62cc9b8eb2dc44c9f0b74acef11b18a32c8096731e5342bd3714630cad93325a26c5b91929c4bc4e92b13e102998cf15e93829d1b39411253c9893d13e574a89394bcba8e51462d49f96115a20c4d943182494ad8d32328182d53926e4f42d451a364bc5384f98a1868988daaa25a5949b85da36314a98b74042325299e23672886a5614a4dc8d90349d07)
(br 178
(k 9 33 0x33c19cb1996394819532ce8d88a85791914f404488672ce5ad1b16a5853708e2dc435590cb4fc4195b16627c9c92b554a689f2be584b497b0cf464a29152de55c9589594d2de5148d9512322a299a5e2d22b65baba22a53d0112b32c4653909b89f1f48a9250b734cab92b51c55c968a78de7289b8c2a5e46c8688da9e28e999570c22443a8579ca4c85d9372d44b48b137086818a291527216eab88b16a9f815ca91a662a2619e1dc9b028d2d08b2dc9b2b22649795d09b34c9c915062a565648a8c12d41365b89f29e0fa2d52b32c1f4bb05b8de59845a6e21a1cc5488688f28c9b84d9a62ed1912d1964fcae93951c4fd1b0cb25e4548d84daae2442d9370ee2cccf15d0bb45446c6593a5542ed4f1532d4274d310d23220cc293f16aa38a296628e2f8a78b324422a2d4bb16632ca393e13a2ae4793608b119614549471425b8548fa46c478b3202528e5054a9e574698e53142dc6993209b2dccf09d1a653c2748b2320e6959030b613e4889c96a28a33cb08b513a418679ca51c4991b5ad130bb13632c4e88f20233c469470cb46c07aa28fa1522d5190959521c448a5a15260955026d5d5449c89b88b5144790d28e21a99a2a2ba11e4d9321a626e67903394af43c2dc8d8b33ac22a809332c620c4f8ad0ea2cc5b8e52aa5349693f24a564629391d6538615190a793e156608bb11e3ad2d2721168a82954f43422c5193221e67875a361ca4348a94e83870429d0d0de25eaa897b0a4e45aa0e5bc614af2ba20e958a793951c29a89a7e08d946838c116a4ac7111b16c928e51666182ed392d252caa94d26e584a293d12b43c17640a322324948d90f2aa2d45389b2a415e9298224a294c513d18a5745d9d624a464a598623246c9ca0e2ba464529372365142caa228e58c4885da324dc2dc8b09b33c60852a9e2646195524a5649795d434ef)
(br 141
(k 0 0 0x0)
(br 166
(k 9 26 0x2a26186196e295191361861bcc38b749c1768391609314652c9f9474648f1272bcb784fd1940c4349914753c3bd5d0ef4c4256779a613941c9392f1564dca71472722dc5994329e4dcaa8e52ba4c4958ef314998cb10733c31451c5cd2f2d45cd330aba6627c4c96b17751d0d1395144c49c9614acb489c8adaaa968b5a322569f84cccf1332dca392f53c2bc2ec409193bc6985b1223949f9862ae4585d92d41c51d0344c544b084e9de9e8978254b9a62564b096925a9b8a7aaa32c628a794a26ca38c314f2d6838a7a7e52cc39331d64f453a025745296b30e5fc8194f30a54c958ee1044ad0d10d2dc44895a0e51433c52a320e4ad84122cac95121a2646788692d16e9995d15d266a2896a5e16e628aa95707a4bcad8a920631495a6213e728a794541c54d1919516e5748194f26656c8c96a03b96e998b5295131071224ac9ba4e1130c224c2f96b2b62cc4797641c4592719614a5a8a32841852d4a54f414a8983ea32314ef1a509c98aab895873077314b70772ae6089795d2c29893d28e4645fcada4e1274cc598992d2544ad94f2ba4e49888f1524ac509de28a8384e93d33c9b0899614cca29871524dcac89ca4e2c24cd2d2565a451d1908b26eb5828d271514ac979372d2ae89795b1de2f647a62196206a38a297633c4693a12b434574bb15155c6796909d4c4729272323782548b1775147285da1a262ae8cf05532c5292f4042d4a7a7a19e2a4938ef11e434992bd0f)
(k 9 37 0x8152d191194dc9f9392a277893a062c65549c98aad96128a4bcc297f2aa60420c731de2643794b27a2a472886a2a25a4d8c514a4e4454a293932e2ed270a29164f88c861a4e3949790310652c4594e1d65584593a21a9ba0e06928a4e4be94b26e54c51a4e3bc9f96f28e16ccf09c95530a304549692a62744d9572964fd0753cae881947306644c08c52ae2dc8a8a749429c4ca0227e98881a6616a4649895d0469de9985ba5a0a61de998bfaae5ed2515d1ca404575475bc1768a857a6624cb795d2a22d58716f15d55d370b7264514a38e52ba9f8699660954b42bc8a9325744bd2509119c51d3f15d272555331250e65ac9692f12f4dce506b1321bc9289b2a4cf05b8e66285d96f2a24b451c3b91e2cc9f9150ef204c3101266458978ada5a8389c9072024cc584c328e55d0344c33c9993f32c26c28e9683e96e234be937254c293922a4f4a285d94521aae84bcb70eaaa8a79ca2325282748692f2d61cc5689144cbe88d126294ad883136304d30b72cc4cc465313bc0e29983b93a679070cba66938a98a7aa221a9b94b27249c9e95d2022d68a83a93d2a649d3322c44c6593126e57449c8aa1a15d44cbb1372242328993d24e26d5311913632c83127262464ef1131361649993f1d4274c29825a85983999e1ca2741e8b51522cc418952dc939071514347788f2650f))))))
(br 160
(br 82
(br 119
(k 8 29 0x1120a8a425d886a664fd1310d29c15629cbb464484c52c254cb793124a4f41125ccc78a90b791227aa8aae5141dcc52ca16a599768d88712f27c4bc388eb10e2a44f8b718656ca593f41c5852726e2424dc8c9612924c42ba9ba7a2caab8a71425d8b308b2b41d88f10e8d8979d64fc154548eb314618464832a628461a4e1652ec9785da8a464ca8c34342ed5b0939769984f5372be0ec599312b62d45b95e23269846c5592f4f4a99454956302368c94328a4346790a2a44a8ab9165d4ad8b192528a54d2726644c1f54d12128450c998a724e5795f0a19169b97625e4982ec852cc9f8b298621a4c45393724a4f4b70bb3acd715105da129092527e44d2b)
(br 131
(k 7 26 0x9b84e98a27a57d27236545030e533c395610835fc46c9d15f59c574c52fa514bb14f5c418a544b8a362dc28d091423ac4e8831ae27d6512730c46c8f0ab4e45453f1374bc4242551915289852cab96328a21c41843abe22433cab1512b51b27223ca993f0a93144f8b74044646793756c49d2b0e503b99e24c53a3657c4792f0d22645092b43462c2ec891265d4ab95d1425f4b08c313a1d6959272a629e8d88c93e4fcb5)
(br 91
(k 7 27 0x2ec14d332a22842f976574c5925166979564fc5689f0808bb2accf09c8bb33c4f9a60cf2ec8309d2ca5a84cca8aaeaf89c835d331965581f3162eca988313e548c993953c2a25d9212629b80439d65daa22645495d2b69b88315632c6993f4ac22c9998a49c5393d)
(k 9 46 0x53c848a72dac9a26544b59632fa62cbd96f2d24c4a494329e9788b2ea2c253d5713652c4189912f29c4c4ad0ab0af55ca582a90617c4ca7a25e5985dace6b825e578cb44c5390d57c4bc4c444d2f2bccb87315a60c5489915d29cc096f27a2cd370a713222ce50b2a02524a793123263d3f11323cad88709797632cc195b0992a4af29e434ae94b302464188490ee1547286903e952424868b2a9e50c4390a10a9e8950b324c2ac8f0af0e24e84dcb316c3948094e1ae0b335ccb2041ae579160d72265791215343464d0132a5d4458952baa882ac979ae21c9b95d0558fa868ab8e224c8483b9665da360659ae8d93f25e1ae21ce511b2ec3953714f464ada622a2418b2a720b99ae59ca59632de5b4ad8a94bc398a2a725d47294926223c6588b14e1aeab89b2329984c4808891028d95a1ae29c5693f25e27a9988327256d2133c2cc9f8338872bc2bd4f0cf10c5d85715d4cc32c772be2b44194615355cb290d1365cc44971035c3b8a72ec4785b2e68da9e1ae514a99492f65cca58b360cb395f25e56c46d3f1069285d89f841a5e8d873146618a782ad1b2ce4e4ad92121a30c9985094e4644395e1762d94b0bb55c4d88327e23d03044c618a90d64cd1b272394928991361cd2f0bb40c4389327e11b2bccb2d405da5e4c4aba2635cc196f272578ad1662d46192124a4f4a588b14629c9f1430c38bb23254caf99e52c849251062d45252f2fe4fd1b28a4e499a4e1ae2bceb0b30438e546c448204b34dc4789b1061a4b193933c2eca714224c618b52063acd30d314f26e5bc4797527a4ccc095124257469a3628c5d8eb3141ae404bb0eb4352b))))
(br 64
(br 128
(k 8 26 0x12f275452fa594568ab13e554a79612a640cae9071165d842829e7294520e5d9ae1a49781bce528a57c8493a13a1044494f4fc4689515a1cc4241cccb0aa254cf1322aa394979868d86444987d2ec899b5186988678478cf13e2dc539632968398a1452ce5d8c510a176ab89f11621cb194b27e4cc2ed032de54c658a71ca28d2d0c21cca58494bc4595f2ca3945395d10e5bc8188f13228c9689f19e30c84a1a16e6988393620e4fcad96f1422b45d9092664c49789f3ac44d2b)
(k 9 36 0x10d41ca58ad27e4946285d85d945494838ad05499e8491930627e96a2614b4b48b12d1de988969462329b92112d2323145992f27e4c484862a4234c4f9d61422b4a598615b30e5d51327e28c759ae13f41ca712f18ab781495943286d25a5541ae4e90a5d8a32620d42a8439ca22c5949911a1650ee6b9961ca6385d9122546299e0cb18a6794e232758839822846188346c0b3956284c098718626459a1a22caf96144ca48e52a65bc5382926b9552be61c698ad152978c346c6588daae13a9888ca7e19e2267791b2ee32caa95727e29d090e54b49085d98a15222ca996f2125545188918a4d88d9d6998494d72c65549892d236083ab65da2617c9796f1a627c4d93f40c5d4a28cb10650c6289f1ca4b49293725655527090890a6e655030a6a4e8392d0929ae33d752664bc98883a1224a7789baca2b24256116325a54c929213165bcc514218c358a90ce28c238832f622c468b98a311a2cc9286329611c418ab29c2e93320e152978cb35c4488f13234c938ef09d3044981dcd714e0825989912634c6399e10e628758e6142494728b324e304c3029e2094916628c60aca0d24e83489d0b4239ae14e9388f20e3ac398ef1261ae2cccf0e55d44495a13a2ec2ec8511a6550902e8cf342584c496d1167288316623cbb96f0c51144697532a3bd3146c60417b35cb88632a4938933628d8d316e32cba8c108523634c5b8cb182ae8c317b2ba40ce526224e6289b0ef56446d3325eaa8314928ef2de939214ad3d))
(k 9 42 0x46ca12429e8cb272434849310c2538b30cb394958ef22616546c9f91924a5d4ae89f10619c988550da2ca2c8e50d71844d84fa1222c51892a4e1524484da0e0e67790d242678508e534c18486898a66484848a724e15615263a3627c9586395541c1968d9ca22659820c59a7a2bc6b9d6212494a127429c728998852848990d30c113272424938c23bda121a4ac818e52542542a4658a146c988679ca142aa89d15d4344bd0327256433d091d626e95861a0e808404a132a6049093319e30256959232a882aa8d99e19e69859a4a2244d92118e4649393d2563ac818c320e3bc4a8e20ae9191428997b31c569372c655c4fd312963bc9e92d1ae30c539010315074dd2712f4cc2ad014bcba8931121dc779572d2604a893312f464849492ba53c98884afa2cca9867a6e30c508e516a29c9593d24e578939465bc44d030c726e0c2ae89314e4f48496f29640ca48e525a4acd3035a5649c988ab1de284698af11e2b4aa89f1ae4b44e9012067584ad5b19e9289f89f98e21c9b93122630c2786f15a35c3945a8c52129e835cc74bc93862ade2cc578979a627e359330a73bc25a5688998a089405452ea202aa8849562ba8388b0ab28c928839ca20e44c9d0b318a98856a4e0d60de598ad0d21dc605492a25741e83e862254308429ca53c4494b10e23c459ae15a6399e8d8c98b316e27c838eb1de574a590325630c808a14349909e88da4a4e8af1de608bb)))
(br 82
(br 178
(br 128
(k 8 31 0x18121c539ca28c179662b43e88f1766788313622c4f4a494710e659672b650c1ad2b12b2d65443989b11e2b4a397326e4f81e8b31961944d88f2b628c9b88b2dc5cc9f89913629c4994316ea785cd0f15a264539372ce54c3c93f14628a95a0e212ac82dcbb2ce32c458e528e41cdd93744c33c5151320e5acab94727e4dcc094b14622ca7a9a16f21e57cab8a327e51ca4a1229c659534e42e651d2b16746c4094d26e29cc50bb40c15e8d95927253c8687329622ca392b14661822c5794e30caf9372061765f4af93729655c38961196a793f2a25648994d27227a838b735c46ceb)
(br 56
(k 8 28 0x21a3ba666b887286236a78a9b7259cad88f266a88e521a6e4778a951c2d48907524430c9929a1a51918a1565442ee678d720e8982ca3640c77a5e29ae08adb62086a66a8b22119266a89c1152ac88494316a56c5590d29e3bc34854ab22746294d6045453711357427241d71322534a794716a4dc868994ac1335350910a4086b8899672365cc57886a8e4fc958899ae3028cae22369b8a9a7215e8195949429e3bc5d96728e20c4792f087264244af16a30d1b2b240c22461a0e24a9b88798a12560483b624ad3d0a89251074f4bb27232ca1)
(k 9 37 0x18151c9fa365845990f29e1d44c8831ca22ccf09d29c314ef1a627c568c31422dc8132224cac94d00ee4e9190ea524cf1168d8d31de19e878891422b45788996e30c4988798a1732049e9812c624c568a316a23c578c32362ac929571cca5a660ae99e314568af16a8d95321a56489949119585370ef3ac1ca408a341c21a6782cc898d72de58ca7ae25b8ef10f46cc89252322ac729071d62b45a8890d330c57899926314aca5e1333150304ea7a959390d75440a193a848a308253c0c8d72d213d3bcaf90f2ba435810ef2cc5788790e8d85ec86b022d53712608143d2b1612a4464eb16313d46d031095344247790725697814720eb995f2f64ac348c35145a94f23255c6b97d26eb0a262662568c949212c8846c9e94d30250c759033224092f2261883bca791929228c7588d9194cc8112f534549030a14ac425130b9a3627c619132565345395d0831648ca1ab8867859c8cb025c4679331d651c579de2c62cc438d315e55c86a5625ec880b6214815c433a2624c3bca920692821a879572c62ccae8c3212c085ba660c44e9b12924bc89ab2042ae2869a1292a88759334e4bb0b30bb44cb385d90e2566585da0e35ca18eb11629c818274bb08f17333c578894f42e69e96728641c5b0bb35c33d7d2be2a629e6b9472a2658678658af1de9e88d58c4f48746c44c9ea9a0bb1d623c33a664ac538990bb34d0d1510ea44cc3097a1e44c5d89f10e64475907043a1e61ce094f342264a88bba922052b29a40cc51876041ae97ab21094ac579332ce21c56889a064fca38cb05da666b81499e2ac35c8b1863aca18a74e416ab09594dc58c44d2f2fa29c51d6120651443840d4f4dca688197141c9584bca71de14e678429ca2e254d4b0a72d4818a397614e2ec6297d2be2648713d4dc18ac08cf2a4449092c28d8b8a720b31865145926e4ac46ca992b26e658bb11b31477aa20a19095c5510d22650d46491)))
(br 141
(k 0 0 0x0)
(br 146
(k 5 13 0xef29e55ca989d4f4658bea8e40840a262a699899a621de44991)
(br 172
(k 9 44 0xb515d15b19e9c898a662044cca68bb2a6b089897d4044058944c2ed070bb19e204b194b1ae3bc819b120e5743e89943417120c5b8ab2725bcd593f2d28095712626c478ef2a29789915a2ccb096b1ae898a914634c4589f206574a18cb2b66254514e2b621e41d3919693815e32857102214819071ae3944596127e2d469a261d4538732964c4c31332721de5d94d1961dc519031021369898a2de24ebe9b109d514c496d20630c49ce518a574ba93152449c9994f20e52449d3951c2263e89916a524448ef30241c539450cf49cb090118a9b89b8488893065ecbf8a90d262c8388d31227c659811162f6b090929e87887a0626e539691335cc43c838e20a6808879de20e628c32622ad3d12f26e75820e939632be2dc678ef1d662cad9752fa6b4879a111e1c42093313327aa984891ac089b881aa6a8824e3953d2ea5f581624558394a99375452f0bb4341de978a920660c538cf2de684a69750c54f4a390d5c41d69393729e29c779070ee21449c9158440c8799d4c519)
(k 9 23 0xa58d715b20e3ac5449ea5653c4dd03151044a1a2ac9bb728c9761de6985d90d15e5bc819191095452f107171464c511915128e8399e25633c84a620ef49cc39034cc242958d7404658849390b527a16a93aa627a5452b0b88ae4e89594213a9884649888f196a890913d2744f4cf27c29e1f49f51c2cc6b8ef4cc464a89332342dc5cd3315227cb79451364ac478b51494f49b89c94935c424a4a6220eae899951224524c54bc1334e49e9572561f52f28e21c4798920e3149896113e4dc6588b29e80a1e84aa26189916a2625ccaf34653c16eb89512c2999b90d3262a38a28cb4fc33c69a4222c81855aae14f28e6e5095a42deb98d32ae4bca293f0c32a2999de17d55c4e94f3465ac4c93f2e69585b8ef3145cd070545315dcbe87d0bb11a8695d16f31434ca1132272614408a91a641c6287d2ae574b4a5e2daa2886b12196a78abaa61769584e52f2d50f153342284ab9892d25148092b29e2d537051db929e5d8c546513)))))
(k 9 39 0x9d057a2a639372aa51cb294f11546472897a5a8999e2ba9e9090ab15a488559571ac4247511628c43c43ca92cc15e89a662265a88992d2ba27a9895129651ca78b535c2750d051cc74552508ca2a51cb295d29e4dc9695140c4c4499863bc45415e2cd1528a898b2a5a22631d1910f18e4984e87d1d42bd0311530c849a618e2d48691216513a4350329c4cceb04548121e2bc598b509133d8149c24e638a91ca1366790921a4dc6b9471228381caa993a26c27c75077594358899ae16c4c4ef1d613e9388a8638a933c729071251ac5a8899a6594998eb1de4b493a5e24a2d4890d329c2b4c30ef1a4b70cf1ae18698a020d6922838eb0d2122a98b70c356cb78412a252461d1525e1d628883b2222a38883ae24cc2052512f24e84849d093bc20e48aca20e8088ca6209f1955c4c714741c09b204c720e424968d311e558b595d4c44884f9663bc33d330d230c808b744cc508695128e8784e50f109525331a632c55865ac259c43d3718e50c9894f1860b393a678a107717351c5b92f1654e4ab886aaa998979860cf434a990f182a785498e25ec8861afa4fcb48aea6e898678d318230cef1274f4538818bea2690840d213ac4f4809511ae4dca390d41c1a63ac6f26e35c639271de544a39070fa95853ccf46443c20440c9394728a54a322747788d2ba52441c87a1218e2a297a7a15d604a79494dc49d33049a1e5752b0878af4bca396b2aa4b46b953256424998a74c42d4c311925675835ca893a29d0d10d28416ea78a32565ac578cf28a2669e867a12574538ab1d630d01080a121cac093712d4c426cb310f5a4ab863a7e1caa8898aba53ca392b12d04fad66399525e514598b72ba6284b50f22c25a97a66166868639471ae4bc9995d40c4b44b4c528e514849332ba69854c8486128a54a321664c48191a2623bc6994713e18e818b70ee2bc6b889212434b50c730c34ca144c99176a691b)))))
(br 100
(br 103
(k 8 26 0x5448a8410694849d2da1ae3e9590fe20c588b30d72444d8b8aa2644b489ea822c44f5011011f51b2da56406535cb48e53225549929ea9829eb283146d1901254146cb88a7065404b7a1a4e45149ba2a13aad853a420d754d252bc17e49430915514bb14915346d270909ae56c4b52723277943096a4e83853caf31c5148c8a8808aa2a1a244a88e52bc9927e1451760c44093f59462a820f23482bd1903995ea0a6621a9c9271451513946104097150485173132114ce8611732442b5012a28a8ac857aca2cc5588110f2ec868a3a2a1a44554526639493a4a05da8a869992aa494a89ad1256140ba5894d0d624caf04131c3c84e8af2642bd011891b42748090a2cc4ccad155244628998b1133314e54b513)
(br 85
(k 9 32 0x14aa09ae808a084f4cc4048f1494dc4b8c1166394514811412ec504b11332451b29a4e47788193628ac58a2a4a564628a295913e4dc4b9392d21c4588c118e14c9588145415e86ada1ad2d2578a898e0d2388a8b425f4a6854499151494d894d25aac939080acaa08929422b2248910d6a82408434928c51ae4556910a10a4c93303a2449c9515c443420422a4a7784548195126628286a4a404489820214af1dd330c7264504450af2944784c93e266488b118a2665d8ef18218830458a4a434b4939132314e544c35c7288124a3bc868bf18e8c88da421323149e91529243490a0e151085504588a10732ec9c92d11e898a889d3bc504a8a3617c5046b8d209d44c9b1253044b4bf0c541ca49210d74cc35c911ca3082828da8a4549294d2b64e4a89212325b4778c520eae8205592f21f4b48afa825342648994529a50c528a10aa22a409570fa2bd710812e28d8a0a6e2da908a09ca20e1f4a091b57444cef1334e416699a7a18a1ca3147d1322369992d4642ec46d4152428e228a12824cc628a517e5745448aa421de8c88a9ae5249ea4a7588d88d93335ca7)
(br 175
(k 9 29 0xa286a4c54844050d14a2bccc8a085228ac28a2a5a266ac85652d14a3e862a9225a485552f22aeae86394e14e4541049d09d1842bc711ca4941265789d2924789e8a095e3288db2222a63899a1a0450ca3c9552a2314428a28c345415a8a9d623443d3d0a55044f48aab228a2cc6140422a5388a95a25a4890214a21e9e9424c85fd395cc9694930e5aca08c726e14eb1a8a15e5f9070be1ae56cac92d236a585bd070bf514c3023a3625c5f9371661dc9293d2b635d4f14520c4f52711b55c35d2b0d750c25a45499a8a1dc8385798649c87a0615a304b98b32ae36e578adad20eeb7824c972de8188f09f3946285797622a9385990241c2bca09074dc07d2bd690970d4b7967096184728b498649c99a36898495453bc26e274a294b2b6b294325a2ec2ed210bb44c4b490a0612e9988098e2026b9270b7a322bc509492a29e9570ad97e4acab9192724841a8bf9865a49e927454eb0fc17e44d532de19c9285f91b49c17e4e9ae23635d6b125236be85f8d74dc15a5f8a11664c858a1a2367285d89941c1ac5d98e24e538485072921d631d1b24e18eab9731275644550324a11e89858a1a1826b8ef30c751551130a5226405455cc5ccef2921fc9592123618a404899151d6b390711321e4ccad90729a9684891b49c19c8d88a95e195370b321e1ae608ad204204a787d18644c93a061264550d0750d627c448579261f45092715b2ec7298e14a15e8a8b149451)
(br 147
(k 5 18 0x2aa53c628c8a922de908eb20e226ad84c93943c56d2d232a691b14d4f49294536228aa0915)
(br 184
(k 9 29 0xb4a1a5bc9c95b07d51c142b990133240cb7a66202d288093961450555093315132ba14a0b43acc51ca908899415949e852a325244e45142d2a25748093d18e4650f14a5049595127a5542f8ef20e1c43f87d13630c7597e4540f2198b289143c515412fa5a4294310a51c4aa86188f2b21c4b4a2a13a7595e21a15e808731de23cb318a3941d68a8c50fa15e5289f0af22ab2a32202508810a093a569321de4849e9192024544d9030c341c13e8391b3aca485da1e1224c8b988d9862648c8a2afa132b383bade162a988787715c2661ccab8a65d8ab833a36378b98fa5789990135c564908e515d43415549304071454af179284728ad31c510162a8a8a289a927a3042945897d1ca304b488d13aac8c51de2ed250618e546ca59552722ec1a96d13631c6b8ef0aa314515152b650cac88da324945350729c54c595192664f49085fa3627a6b85fa021ae8a86b9392425656f0eb22a81854c931ca2145d8a141ca486b8b311b2ed0f1130bb30c1a51b13643c4c8bf31c30c7789d0a131c4d8991662fc6ba1a10715546cc31762747791929c75)
(k 9 28 0x1152a234e3b933126244a9a2a4b462a261228c9692924f49292b09d10115d45432889a1a22abe95e3150f0a718424c5b5151861fc868bf27a3147109d41c15ea88732064b4528c508f2fc928d7292758810af28415e8a89ea021f45f8a50e54945388793a27a3288104e91569ca2a1a24ac8919624a083ac80a42394266c89691654049b8c1132544a088144c6a52d0b29768c88c88f1534849b98a0898c34042889914252cc3a1a4cc44cac8b2244434c1332544968c510239545080a1a5a46194f1224fc3a8a1296574ac9512924848c93925a41cd727a10d2a6998284a552444ce517961c409632ba878579372b235ca291929d4d05114e41c9b9b90e21d4a79491024ac868265131863ac56889a8241c5f9494042659127213a5d850472a262b4429424f444d251133048c8aaa4210122a578410aa1a4408c10fa5acae8bb43cc70a513a3043a9872fa3ac9f8c52a24b4a993727a4ac53519097494a4885137244909de25a1512bc9689d31a1b42958518a55475a023943891510218a274910dc95d4557d17d46452463b225051b))))))
(br 88
(br 178
(k 9 34 0x16b54440d4526629caa93d2824644545395e5da2a53c418972a24cc5393d15a244b8a8a16a8c8e50a897e3acab94a2cd1b05f8972a6554729332e6074598b514e34c2fc34c990ee2cc72a9e8d9390eb40c9305fa8aac8a298a26c4f846440cb53ad0708a8339372365a9d63144c8492ce434ef0b885391e454958e5141434398528922cd1b2b221a40d070933bc409860be1372d45396f0eea8875b26074a08c52b64cc9e95509239480945206a686191b1d4464b710110126e3aca09511228d830d074642d49b0eb534434a29515645ba5a26e294cf10727a50861a4a17616a4c85a8c30fc5347326e07e4dc69aba25a7286184e932a382dcbb1d42942dc7515c5481d4b72044b44986195e318a988f186504b193f2aead86984b9762a51b115434132244728812720fcc316e1d501023c7d13a1dc9c9012bc4b83b91226c2ec4489d0921c4ab92d0ee5ac9289711e26c9f102184418a111a2b43a8991ca5584494f0ee30caf9510bb46c4b89b2320ee488ad16a4943aa662cc13e0e2728b71529698a0eb454a193912e5348c9410ce5143f9330ab46c868a927e1d6698c53bc2bc228a38891361763b8fa07c2645496e13959c6108089b0ae1dcaf0e61d4308b72722391b10d5dc418b18bb0ea3144696f1022445988f0af46c308ad2729b8b3a0e25c41ce533d1305e4b511e204a39012e2434a2a264e4434a293716aae83e90d1d4b58b314d2a29989bab22e234c928692b21a65b90127a434991792a2574b597e3040fa62c4e857a4a2e2d296f0912ec9ca2625c6286115a226464929394ccab8b31064f45f90733d0f)
(br 184
(k 9 36 0x3044cc9fa262fe5f8bf87330c22639b2e236a7822a3993d2a24e49894159cc388f0c62d4570a7a262fc9305da262997b06190f27e2851311c23d5b072a26698a38c126c16c6188c9a65b88d9335dc53c4da8629e4ac9714e19524a988a718646ca09790c3256808928a52824e551052a02a793310d56c2ac8689595b574144c32821865449b11b24a434d305153c14487a024cc1dca89332f20eec28a91a622a60abe1a6568698772641ccc544c24a3b92b26253ca6887a724347555c879672c655c2d4c14c43a895a4a15e5d94d2324e4a08a129e43453d0110f52cbc9331312665289596e14a59947060a8aac8a3ab650c7784c4c129a5049c89985090f29a53c699770ea56c298a996e3e8832ec16ea290d27226c4897d2a64fc2bcc121ea385588f1bc21a4549c94f55c1e93f13656c548d33bc2bc7789b2fa4984954729e4f88689f0ea2ac4990f2a64fca38ad1065aca789b2624550112e26513087a2612543d3131415e50899aae2d46993d2024641763b8a122a1d44092e1a6498bf0e66183a8a116e494628c329d7308d93328e5f95b156534418b30ea50c4651316e2844649f1153bc54d3927a75844ca121e8388a9252a24ccc38eb0c344c5a8838bf1d6608339a6262628a092526c454998a12824942fd5f4f417e20e5d8ee3045a97b136574a893918a4cc9294b1a624d4f09290d2fd770c3a2a4f88690715620c4c8b523652c62a8e1312fc304928ee52c51d531025340bb44c7d4349c83b8de2d49e90743c2a6898618b546c46d4128a27a435790ae15e9988111322a9289d12526c2ec6f0469861d4ae93353451489a1e17e41c4094f14252ca09d61025592e0a2a4a4c4aea1e4049c9411732d4a79331863ad57057a2a18634d1b20e2aca694e50d0309b054d1314a3e91b2320ce5588986e4f426c44c7713a4f47293253c34c53286578869de41ccf)
(br 160
(k 8 31 0xa39012e62aa6e30caf0672d44a85da9e20c568e503a8d8c50af4f4a58b314a27a9389b29a50c4f5072b65445b8eb080aae4ccaa93f15217332e26c5b8fa30421a5da6634c9c8c788f182aa8548de2be6195e0a9035a025da8a6344051b0cf2b42dc830bb27c30d8b24e4e52d057a8e5a8434af0952dc528a927e2b455d7d56c202819272aa4fd0714f38233d510579764e4af8cf26220c569515744b4b995720656c4b55124c24cc544c24c9395b2a27782a41568095b2ba544bb2bcaf85797e3ac6293d1de41d2b13921a62cb79032362b44f93713951c654a2aa20559761f4b4a2646c5989b13e1b44c8eb404255271023949e8a29792de51caa93d27e264af84a9a625686a0e1a65388d9de50857857ab627c6195f1062cc9588118a4dc538bf1472dca893d24e3bd25051c5f2a24f45295f19e59caf16e204938ef20e31519)
(k 9 30 0x9128a09926e4c5572e64e5130a51d43984dd134b45385fa9e26c11e2bd1330c57c69a1a22613a4c8a549c49c07314c2dc7d25a25c41ae60dc1f84689a29e9b81cc5b24a3a88109923d131de29ccf0af04795e33c2bc968d31f4cc96f096a8a9993744c5ec9321a2be14d5d0cf26c1f491096a260752755f28626cb504cd2d44d8f0af21a618a709512721a56c3ea5a63cab8678fa578631062cc3a8911a63945a93143c2fc9b14e15e5b8a289a2624784d92630c629320e08ea5146793355ca591926e434699deca815a969452724c49e9151365b8c317e3bceb13d0a2a265bca79374b4538ef2fa4e424d150e5494514c312d46444d0d1133ac04913a4dccf44ca18c317e29c2ec8f21a19e9c8eb1825784c94f17e33c53a023489881544e8b513613627cc12322443948d2bc4cc750933bd131b125a6450d0c1404628bf14e5585d82ed4526e4355f24e2644dcd327a2625449c90126612e55cb39314545289ea4e3acbf0af21a4d8434bf50c0952ed1311a2fc9e889a1a1d46995621a54480a9e2025385f95f3150305454527e4f4a39794b49b95327253c869152fa2945389694f21a49c87a068383aca292b41c179304699631ca2448c9590619762dc479452a626ccdaa24fd2d09694f2ec72a7225a4e461b46232938578a896aa384047289a98854d5b28eae89698a25a678b99572aa51c9395f2a299a264f40a10a52ecaf29e1f44b86116a24c4f89d2c68988993334c2bcc117e33c8ca1a1574e4679510c1266544af0b793a54c7291905a976398bf28e33c5788111e4e462a5a272a296912d4049e84781f44d4dd310b52945158743c4c42746985bd2d16a55cae92712e4ac4498f11e57a264644989997e2268684b98628423ceb27a1422a449a0e4c8a71311470a7a8e5d89ca1e5441764b98621e99a2625a5f85793318a1ccc596710654cb492d20e93887a7a29d0304da724ac8c9dea691b))))
(br 160
(br 82
(br 129
(k 6 26 0x89986b493f13a5f50113e1444c8eb26241c2fca929a5bc248d30c35449c8758c348444c80a662665a92704ca364dd3d11b3944f525)
(br 119
(k 7 24 0x10a5d945232b28849422a4a18a71d652c9f9572424ac9282242ba514ab142b28424e4ae6869212ae5d89911e14e9f8eb51c5b4b395b16e52c5389b11e3ac5984496a2fca191915a2a53315b19e9b9491133149381125c4a499e4ccbb142264418ad2568d89591b08546492aa20a746ca495124e41d3d)
(k 9 33 0x9c85785785b8af2ac4b8831263b8b196505a2744b14557c1f55714503b8fa55ad20fcbb15a10d2bcc327e01f2bc4995213a1768688113620c4688f13e5444cc7d34c29a5dafa10a4c81ae449ae27c398970b24e43b89521a0a2998712ce264aeae6152a79192bc15e5489d1732acce89712a20c21214d0d2725447115d1a4498812ec5682745797112e848ad2f24e4a8945202be99e0af33c1dcbb15a30c6b96618f2ecb28b715a2cc9c8594cf5753705f0a75f4af86b89229e2e6594ae8b9a321250917b4dc988b9a2613a55cd727e678b495a0835946b93f12e2faab9522be618b88d313a4fca289527aa882cca8b261ae4c56f0bf17c25c6bb1e09764c2f9521242e28986717ea38405652629f88092a1ae4c55d1a60ce6183495a2125cc17c7d26e30c53880abe55c2245394f12a274d68924c4bb2bc0af2ed7127e5ec869091262644f4d32851b06ba7a2fc5b9390b74642750927e29c284e529a0b7186264508d344d0d2d45cc53d574845442e25cc3e8692ec408a91ca264264a387d1864c46b97e8d88d889102434ad9392964844c89327a5085d96a27c284b727e27a6994d4ac33c898bb07a6288980ab215091ae53c6197d26e4aca2976b283e90928422521113274424a294e26e8093d1733149fa0e2ae9385c4ab8b515e5a4af80eaca2045b967142849371ae2acae84f4809692ce2dc5790d2ba57cd75b45b4728c530c2ca6ba665dcac9310cf49cad94329a14746cbe94d27a95a920d720e2ac594808fa55c998e52ec8d88d9332fca493d09d34c4ccc30933142bd2114749ceb10d2a257c5145488133ca594926e3149e92124e46525)))
(br 76
(k 9 36 0x55833c4e9ae34c958ad36a0d74ccb50d7152728c30c31562a45993725a1cc7798a32a938b2aaa256a284185f25629c638c31f4314da94514e5f5312ae8d89b0638499491ca5549ba362b44faca4c4ab92d15e35c939d60ad1524fc93a3235c7592d2564dd070af25ab3861a0611b19e1fc4988916652ca189f23256d932fa17c4d92b1de41c61a1a0a795f2aa29c30a8a4b4ab8972de5241f5651093944a85498a15218c4b98e1aea585fa0630d1b2ce41d010778d746c86840c4ba36809422325b8b293d2322b2628ef15555c9690354492832ab999e2b4ab86b1d64fc1898f256228611021749997d21a545450a90ca5a4b88970c7214be88d2a26b4ad93a067a8a4e91210ada8a296608d9521c41895536a59c15a0be2b4af29e6c59310625ce0969514cf2fa4dc8688902bca38ad33c95955104ab97d0e24e8548c2545650b32a24989f8a94940c7262a295224c9519334c4c55d0428965c44b4cf26e5ec958610a941c7795d10124c598b7314618ab8af2622a4b519328431cac865136594698b515228a5688921a4c44689f24a5a50313349d13)
(br 90
(k 0 0 0x0)
(br 64
(k 9 37 0x95862a265357125a2ca142a68b8b161a4314a725aad851d135144345b8c54cc31a868c524a4848c8ad3bc9b82424b54d41d6f14549c55d3d1650d7394a289d12a5f4aba3628e44d03171012ca944c4a8c50a20d25b94327a10a4d98e13a2a57d14527e65c288a110a25c5b93e176568848952aa3ac729865bc9b8b308491b2ca4fc4e942214a48b71d641c9b96f2966b8a6a5629c86a021de2b62a46290128a838a28a11094051325a5244652524e4342ec53a362362ca404c728a4f49388da664346311327a81abe1521528986510a17cb795b2aa4cd1b275092f656cae8650a12a4a194b25648452d072ae2ce8691927e234d709d1fc2ec4349525c25a8993e0aa13a21a509212ec8c8652dc31c6b9212b45942eca115a4ccab8b72b24b4e509d25a9288d9574c44b44993613344c8d8e518e6988993330446c5ccab97b2b662ca18932926b89b16e4953d04e8c746c5694323224c9292d29c2dcb305d9ae27a848b29822cc4d9de0d241c4297b26e4aca195d2964cc449192de46c9e8a70ee5249098a0d744c8d8c50fa25c4f8ef2862cc5b8891a61268488d1822844e82b58b4b49088da92232929333ac1d617c2a92d1847296f1a628a2842a8d32de3947d21a4849293327a8195627a434ad9432e224cae95527e59c6392709d152059a1234c9b9762b49f90a26c9389718e2ce3285d99312e26c3b8fa15a5b8890852342a8868932ba49ca3889254aaa261528c9211573944b525121212a485484d9265f43e8890aa494468b712e254ef1651454b49387724255ca48a7314cf)
(k 7 26 0x2424e8d20c2194cf2060b43183508a534242578e22dc484550fa4c4928eb08d8d231c568af20629ce511b4043947596618e4a8728a20cf20224d0929a46411b2bd6544c839271d61842889e98e4c4565550cf1d6729250c740c24a8996e5486391b1ca4049994209d2065389b2664f4759a61a61fc6394d30c554928951ca4c4c1)))))
(br 82
(br 178
(br 128
(k 8 27 0x16f2bcbc96326e55c818bb10235ca594914e2fd4527a0410d28683c8cf0732fc6b8bb5249b867a7a1ae1685f9371665585f8ea0ab5246b95729657c9bb42578972f24fc278832a640cc39370bf4f4a58a59ae4c86785797e40ca90bb19e408a7b12176a88399092ce284569512062ed1346c33c9b8812faac82bcc33422a49b9912f2244c495127e52cc38a72922fc9ea9a27e1dcb702999e1d46b96926e9c814d2de899595cc564a6ace4acab94b0448b3514a68cf2b25f85fac60e6a8939033cbf46d3d16754c4d88f0b356c3aa1235c9ba1e15f46c5d92b2964dc8194f3ac33c4887111e5444c8eb312564618b70d22049b94d20629cc50a6a265b4b18b725656c9e94327e40c759531565e46b9370eb53c568c518629d07)
(k 9 36 0x3942c8910e61e4b18b324c318679561d453872a6e19e29c410911dc048bb18a665511094e433c451370c44cc3a872122a6899b622324cc46499a263bc8d8eb212d086785fa364ac7790729e5b46b8eb26e53455a922268188d93720e266899422b2315890a88cf44cb6813248a12a494326e4ac539c12061048da8a14d424afa7a0920a1264464cf3421045594f54c43d372063acc497d292928449521692ba1942296b13a57c2087114e495a11325e4a78d728a2fc8c95918633d0d10f2364349c8d2084a4a0ea869764f4a289d19e314819592364648113323229223232e5dcb39195cc9130e122618bda0628a9c887b5e29250835ca715e43d694f4464eb2b650c33d0705929e574a69431d643c4e903062524a2aa212220433c9313a89846c14cbf524578a7a065e46194329a41cae8a723256d0d10d2321f44c90f4ac0912cc5f99e1225d8eb0bb3bc2050728619e2ec930cf044166489130c451d2b0ef29c24d1904a29e50ca491314943c9582e9764fd5109d17657a1204ac9d152bb8b9b1656d492ba26c839632da104a687d22640c9e8eb2d220e8c8ab3144244343e8bb4642ae84a7226c33d4329e4ac5a8bf1862324e4a988f41c44cc51513bc818a7a7a14f544b3947206694c394b03a2d4e098d2e64fc2ee8caba0c4728a90fe55c4e90d46c710388ea0c99668494717e2dc9d08491921e0d71f4618d344c5f85f95e389572ec5dd490bb29c4fca12564f4464eb05593a628cf838a266a4b19492ee30ca78eb5444350349571))
(k 9 37 0x14b10f5bcab8b716a574caab650cb395331616c41c7712158cbc96d29e3ac618a3a4e242212559de54454caf1012e6156a194f40c424b897929e40c4e8b518689815eb88932fa43c4095f14f5a4cc9891a62749ca2629c7794324e545451134dc43c41d014ac2d28990f2662fcad8cf1a60b8a2626cc28bf404c4a1227448838a724845c41dca13bc3129093913233250baa0ef5cc578b9a1ed08d28bba1249c9095d1863bca7a920a15cc8792728a53cae97113240c53a0e2021c5790d093321e4ac838313325d95b28a53cab8a2b1221e8089d1ae264678bf2f244a1a0af132176188b526e898d317e3bc9385a9951ae3bc698812564e8b7a9229c9090329e5753110f13335ca99732d250cbc94f14e30c758ef3162ac959374f417e819072f25f49b94521e44c5153304e8624c93d3142bd190534aba120bb5c5250bf61cae8a98a995e5bcaba7a15727a989092d44f4202a295e534b68b511e56cb78cf16e26c40a661374c4a690d20241d0343c618c51d610924ca89de07127257851caf19e41c4d953404549692bab987528653cad8579562f2a68b30bb2dcb18eb27e34d0913955c4345da062ae40880a622ae5a89c8c35442fa224a290d55c8198f2b6928494d595e30c468cf34223c408a2926544aba662a24cc4090116e4c4848cf3151316f32e56d7129a66427507322212d895f04ea124c899b0e133514b7ad629ad08a90e5634a38d3101322634868ea19e2bc5c53315234d3d13d2d411e999ae40c9b9312ba26292a1e266778c32f231475a9227214744cada62435270752665bc5a85c4931d643c6288f244a89370c54c440a32ac91b))
(k 9 36 0x2ca1d4cf11328a8790d14e41c0d74f50f15a314a78eb2320c72bc24cc50ee34c51d031256b4468751ae4cc55cb315a30c5ba2609344cef10341c4548c945434494a2a92b88498879132742324898a18a8384895631c2350d1131263bc4d8eb20e464698c32044486294e4f50911320e254a28e516e30c30cad18a2e243d571153bc6b95b26e29c9994f0e51de5153d10f42413a899331de57c559372965742090310a394539450e53152516525a104428c70e2315195444242a69699e9382fc8196b24e1952d4268752ba5aca198e17e598b71228a93711310f454cf10f35c15e5a98629c0d28198a2ce55caa9371ae56c55d1315e7594f0b1b16778ada929888789ba62262898d714e2268385b98a35abc8e5113434a788784351331c758a720e2441e89510a33c6196517e52d0940427a524508951a62a44cc9e9822125784eab22e6c38adafa2123e97909d31c8193743cc28b2aba55419e2f2654b29494f42bd310a9404a584995b3142d4849914b458c84a32879030c7284991095140ea4cc31c67a022fcaa8951a617e4887289f29661cb189b1a6408579828795d2065645aa1a2ec5385c51953c4b4c301126795e7289530a55481886a662cc6987d07118a1562fa7e878612ce554c88751ca54d2d0ee5442a4b893a56486a0219e998434cf2cc2bc849692a25b95d067a0240d311a64c82dc4a8b32649994215e31cc31332126089b95321a5a85ccaf2c663c5b9391a64fca88b525a30c3ba322ed1306b932464ef06b8c718a40cb895d1524c49c91944c9e8c117e30ca48bb3ac51c9889893d2066448c9321532853325a3045da4e0b529e4653126e514a49391423bc838bb27a4352b534206578d31562cc5b8c72924649595b2a242440d3120e1f4778cf1529091b))))))))),
(br 133
(br 103
(br 108
(br 154
(br 88
(k 9 26 0x14326c4088711b11e4a4a086f176204a99361dc479371562de98aaa20cb30912a42e94508b0fe6188d11f2ba4549488f86d30c9393706d44c2ec5cc912ae4bc9395324646c94a663324c89892723e4a4c297320c1fc9f2541ee1dc698bb10e2dc4b937252988aa93649c3697e1060de265131224a41563991b11e262488bb2ae4dc938872524a84aa8a27c2495a1865cc418991163dcab97d047a4eaaa1a0ea4c42293b29e22c1fcc30b21c42446d08b1864090d24a2a464c8995326e2a8822942ec6189791f0ce56ca193b2ae1067b92729e1065292a08f1dc4d92221a254cb050d4f08b1844c92a144c28a516e0e89384c93622c5293e0ee2ae419312763dc5b8ad8a321a61d270872a425425473152898a612720c4108b156184998552361b4434a92fc50c1b4489322869988714656ac6316584156b1a264a48f90d23615652cad13e5a49393745c1b427c25d1726e4c4350911541547704f9761644504f8bb2b61fc5584f22ca28311a646c9f96f06d204309274348a84f95a22e529721864cc4c56708761c2cd2f2861227b84ca4a0bb2cc8b03b92a4183696e4dc0e664d132362083a8439865f84789b8a52cc5d89108f4cc7b95a136106488c3226b99570ac9868f8618d31228b822c46a6245ca09a1266264a90a52e2234b18ad1165c830c831722a4aaa1a0e21ee4dd3113217e2e89515a4f84f8bb17256c8b86b11e2ac4186995a29e4d95515546c8f89fa664953b5fc1368994511323caa84daa255c8b8a992553c5151f2364a4a08a7ac22c212e6192f22e47d4312913344cb99172a247d3b055a2e2644386d2465f4a09292365148f95a1562ec459750e213259a6e11e5145853326e45c9291b0b35049491f49ce5)
(br 76
(k 9 27 0x89a023948d8192021d42095a2fe404e528228c0f23943394114689aba1b4b30734543956313314a394a902886d2b47290126c1012cc72a2630844ce51c42dc16639a26aa89f0b88a794d2c698859a4a2248683123e459510da5bc5689f2021fcd70a525c0cc8ea144418bc95a292529591cc869290ca3dcb30e258c8f8d70da1fc4ba4e0ab2b44f86d24e5349989711645c5190d0e215a4c5413345745986b8b32aa1524d86d12a46d4104139435d3b2e21012cc9994d1ca9385649b8950f2435016a46692913e40844ca89552e255c558a8a8a35c44d330d7494b986ba3628aa491707549c3942767295a808998a3454b324449426e262948912cc5c51b25e1fcd715a47c4dd2304533415a548cd11234c3a8a30da4fca7897246a0883047a4a48c50c9b93f0ce53c570d75149791f1a625c9f09113e23c6b845136aa86990e1228b891a020b323c5193322e9384b93719a8a866a1a5f84cc8d927244c290111b26c2d89519a34c4b8bf05fa3645840a3e2028b8728810c29483a8b328a25c9f21a1515cc494d726246c8984597e47c698b8a7e0c2c2897a0226cab09716621c2552711646c6b8451ca55ca7aaa17e1ac2449b28cc3)
(br 82
(k 8 28 0x4a8a313e1cc9490225cd491f30c6585da661ae5586f2a20de29247c5589717612e6b88b2360ec3398648835cbb22427c7905dac249c899332a25248f9ca186504410bb29244ca188f1365e4c29311222883aa4a112086224338e52ec8f86b0b22544683790e25c4789f09b14335c8f9165484588f9866684f84f10652c9384112e1243c85d0654c4b91131270fe6b87924647c3a8b913620c949512dc1ee50d611861726b850cab1868d94b19a27c505270c325c35db716134d1709dafe564a783aa6244c9f92f12208135c5454f4944c49793f2265142098b18620ca8a4649c49d170f20ee26c5d93e14cb303c9ca0b2244b30592542cd3117227cad01cc2089b30c5b8a316153d2714124e164c38b72a24fc5692e07949d530831bd5042c9432a2524bb0bb4dc35ca291626e22d4b04ba2e5585d9274c449ca2a5e26249c22db7186116a598b48d01)
(k 9 33 0x468166459ae26c5f927244ca94505c481584cd08d1525545d89b0a66546d04a19a228489861643c8710aa10214c2055522645c4b8408bb1362fda908329221c5b88f0b344cbd8792aa08a2e94f24611750c9f23e13e4bae212726626e5d95510e2443d8b711e25c3b90201a20822a7e1c4a92e40bb44ca4ae24dc5981956111a1544d89735c5c45988d9760e2228592e42445d0a9554418791bc17259b523dc5193304248c9391327e5145248bac6654028411633342e439286554a90b920c3c8c208a448488a92b49282084699a154568bb5045846194f11e4dc30c9f0aa11e26c4f8c31166f5410e25a48f9252922247514f26630ca088924a2965caa20bf29e15c4b9161ec6987315a23c9391308b28c4d8cb1060de2fc6589b16e23c4b8ab2c63a8185412ec46c4f8bb1562e87104d8a25c8458971465148d9864953100d13e25c2e45c4832345f9610c249c205a90ca0b917545082654448cd0ea8682664084f86d694939370814fc2e9151a613e3c9252e4ca9b105c916a888a91e0715c4970cd5142fd311460ee56a520b310626c8f9a90a65c4a887911221c999171d414c6b88309b0c25d8910f625c4f91f07327647ca326e0832cc6f0a322c2047b95616f23e46c811dc448505312b40de4091f2ba5144f90d19c24e5d8590ce27c8fb0a23646859a2e16626c5d91f15a545293342e8a925458450c515132f256caa92f2465591f24a22ca488716e2b43892916630ca89ca03788d0da4091715a654229521662a8489134c44383a92a30d01))))
(br 148
(br 114
(k 8 24 0x162264b314910628879102584a5040ab22949b0aa13326c6914150c14a58a8a45c13aa78991029285b90d26e3e8295371275244591724a47829ea285313252420d3b0825296b24a5c48ba3e1623b821c1ac8f94a408650421742887712a2cc3c97122e26ea887109d2349286132c1bc50ca522e2c49b95608107714553c9f86d2c42949947c518ab282282598a088214691829a86286328a794926c2c440ac208b1462eca495125ea194f10e49c3b8a896623d5906907110a209492661543ea1a0fa2144da4a14625cc094132cc3149294972ec4d84d0e62ac5045b93a1942e86d20428820aa20a2204310a523411e5289b584584950ab13ab889f05d2cc568348c20b7204790b31c4d7)
(k 9 33 0xa0a8649457c9994153c21d2327ea990f14521e9385744c94a504b08950da4549384b1729b82e4bf24e584559410da5745d8950a09161b4b104b24e4c8d720e4f85c85ca8635ca092509f5142cd270b147c839021720d713b43d4f2ba4943f9c50790c53118d264c0842902528ab17e184478a30810c21e49896b26611436936454a286948789b30a5292a1762542102ed4f2943693b11e28ca896b12a43d610bb2a2b882653127c2ec6ba8212535c108950d7594c295113e514b88b9274b30cb2354904c8d708798d2b25146b9311444187f2c22545894a598611721a44695a08b21e5995132a4943229894b2b243c9f840b02116b386b96e514144ad32a494558992942cd411251843485f91a6689391b28222c42857c9893e504a29b34fc2048d11b116d085249887120e494b993eac9230409152ca2e49f20e35d710de2c45d98614126414122c52c9f27e618cd0409ae599852942dd710f20b330c8512e19a8791512a1432664fca089716e4dc87965205610812740e640996166388668c32fc1ae668c219a56809e52ca520443c7924a334208610b2214369ad2e221e4b89d0a22b4b908b1590ba164469ad13a1b44b97122a5c8ad29e58830c532961045c9150ca2144b8bf15a43c30a4e8b84a8a30b927c1068a93616253d271271642c46708135c455650d712a4e85ca921722a94d0b2a4aa882ad63352328409813341c41f49f19649c5989513a42826d6524a5b43395d036ab25c42e849d731f49b8b92c46054929a24aa89760b110a5243285519a19c51b022344c89529a308618cd2925349d850cb12766142a879082175952ca2346b9515850d))
(br 88
(k 9 38 0x1a619cb1a2612a4542e87534a514ba8690752fa5749b09927d3108da62ca887a4a0a9a6243ca29660de8aa4e0a62a625c5594b0de5149b14f17414c7718122cae9ca24a514a9aa20752368a8fa24a28a9385653f5541753123e41cc305d24a5c848c9da8a25cb695d191153555272c650d250fa22cab8952ba02aa29611157144bd8d1155fc4951f27e2aa91861ae223e49c5d05d0ea48ce556445449c5da8a28c4e8d30fa47cb192315950c9f93344c226a288a24a1f4b906193327e5b4c691312e2eaa218646893b5a24a9b86c49186911658cc89713022e43793b1061633dcad91f2de34c339131865fc2692f495592d64dc4dce52ba5e4a8afa021a4a1151b5952ba134a283d27eac89d35a48c4a81f4811d42e8452a24fa1a03b8868e56544e93717e92ab25745687d09b254468452fad0825e16630d271321dc514f74345cca2aa62c68f83b9520ba9190f2ae2a6a58a9ad622d590ad8951526148991f5644590721e55c2e9232d6b381750d5e4434a2a6e21aa783eaba11428aacac21b128aaca7e21aa8b1227e494a5097a1a50c9d8b927e52cae8b31524dca982fd0d28a4fcae93713a302a7872a66131554bc94527ea98b949c48c910aa294b490f53428653ca598d21e54cccab224a9b97127e4cc838ad2c28b83dca985187f152938772629293f07b9ca32c9f88115646cb08bf63cbd88d15a5741528d92a27e998a9a864bc5ed2313f5c48385d93f44c3e872a2e0753946591317e41cb097b2aa5c4ae89530d41)
(br 82
(br 160
(k 8 27 0x9388b92720428632ea49ae4dc23659aa616354cbb15322e2083b9062c624e54ae624e35c236409664dc46d1710610639835dbb2feb385d8b35cc54c9f2a2d688949413654b6a654a28b1a7e28a164c89ca41c4a8ad028c812a21542c96616130ca48fe4fc0b29396125c514b096e224102599432a453c8b0598cb45c3994b1361dc448b714625ca2956458650ee41c449512b253c2d8632ce4fca99430fe24e518974dc4dc53d0948c4bc91a9a0d72cd750979370b35d53f2a24ed1308baca27c4b92728a1543a883175254b388529e6b4ca86918622e4499a1665684eca7a3627c3496d20e59cbd92f153081584a48a926e9394d034a4e5ec4a93b25e424458ab10aa2891a26194449768089393728aae85d90126e2ac9793f0a91ae062a4909266514ae97526e4bc9f9665844fcad0928b24f8a2a461a531)
(k 9 40 0x5d826235d531312ba58c4ea9221ede8a7b522c64d8894945689531a163525a50b923ebaab21665d4410a95e45d56d059ab2a29850a79171ae27c5cc530ee32ea288916326c45d8521e4dd5908a16581030d492ccba91f5342e42649394f24646c898a9a4a29a5d839165144b31122b4a2963424494b196736a674b69851ae46c8f9ad2f6694a992728a53498ad23222363dd31654266489ca25e1e49d97b1165994b0fa194418cb14641ca788f2ae58d491ca49c568951865b4c28ab23e654535452ca50c0b3ab272a8a899232362a5010a4a1e30a6b8891365e4d498d32a5f4b48bb0a69372c6a48bb424204410b307456822a622265485992a3948d88796530a2ac8d96d2ea6548989515250c93959405a10524978e52cc91202254a6b1214f11b4254928a24aac90720229e898412622548f94d54429a24e8b8c393e58c22ea696526661d0f11757449ce54248389511250ca8913159514208a92466e43498958447c9994d2c24c48d92313745c3948bac62ca4ec66a1e2ca5c897b122b44a8a90c35d53f))
(br 92
(k 0 0 0x0)
(br 76
(k 9 39 0x54429a1d48f97531e5fa7e3948791b2262743792512713b4948f9132aa1b48797112735cb7141236174879332460ea49cb895513b24e808710ca5749790f4249296620227c9395a2a61943e94d0e26a4a909fa0244c9b8971524cc9295d15a2fc8790d5942da13335ce52baa087d2e22144a89f1520654246b96649c2acc30e2174b590d3528b892849c99a82d6859a3629ad099504095d33a48d41624077394aea825586d1255548789f3326145f9651172a4105452022b4b88716044881749f88a24e1951854111e4a8a290a19444d7524a30d310c096e684c888d0fa2548b82aa8486d29a598a90fa24a9390711b26c2ccad0ca2544f8b589396e72a82099a2e53c4f9634245f8a91ca2b49baca082c482ca45c214d7504b311a254328555092625b8a90bf17c26cad09b6245048711f6043ea0203e9ae3a8950cab8845c9f8e530a4948f8bf424c32a22022e83a922202869455244fcb29253348a8494e54242f8a32dc395631091f44390729a5c4879012aa17e979430654ec8f93f28a1024d88521a48c2128b9232665c44d95504a899270d723e48c808831164349386d13f26cc30811ca1f45190d2742ac1565fa022045193e10a204cd10d24a388929412a426c3b8bf0da334a9892a6e2a4911512024a88095a19a4fc86886a5e49d1503e8ad2a4429250ea27e5b895186654a6a621ae30c428e510e604b282d1252a61567295527e5c41753115a12c910174e507ac896d31a614ba8ad04a554429711441d49893a22a208ba9150ba4944095d30a302b28e22aa4953715d2a6a88b89255144948a9552ba2aca2b2a1574950d1490ee2b43691724643c26c951468088088113a102928ad09a21c6194512a195411015344cc54d552ca574b892f30a48c929511272827283a95a1c4a283aa9a655092cd59)
(k 7 29 0x6b5251aebe8aa9815249789da7e24a8b93324628a8985199a5343348d1252cc32c512a4594bf0854c411b27e45d01334950811d43488b95a30c08a308cd4242cc46872a4a2c243892a925c4898106a48a9a4a22c4cc53d2545c83902102d68408b35c44b9ae2aa44d3f05b9172c24bc8d92328641c6993f22620c8158c20e4d9461664f855912254104729522fc5693aa0838a1a2442e915)))))))
(br 101
(br 84
(br 88
(k 7 20 0x3389b8fa3dd13244308a727a494b484da821131369a9d530298849cbb2945988d86f14f08a4083faae2dc4fc7327a27e5389140419c184f70ee504ab13a24a24e3e88f2be26e9988d12a18453a1a202122899253020b42f87d2d2294a089d12746d1705f88959cab89b18a54c298a50a34fc9b8a722e4f82752719d4c50f)
(br 82
(k 9 34 0x6542ed094848789e8525e4525371610c4b9884a3e0de9195d21a2422463946290f26e408712f299845d4913d484ca9010e25e4628999121374f480ae6254ae88a212a289190d1f422e8088d8b31ee5ac484bb13e40845d015e44047104b8de4896308993b28a3dc9f90d28653c4bac299a6a2421354051726629a8699d15f62448c7d2d213aa4880a8a4259113d21e4dc6b84487d1093269e9773525f48795f2b60429aac23148146c46d9910926aa296b15f53cbc884b1258c45c4494347c4d59110948c2464cd351ee47d132ba0a6a6647c9a9025150d05da7a43d690811c565040a764dc46c9b8d7286102b4887a0254cae89ba9e5cc909234f4a290d0af92321a27a87902314a2a6628a11a90b2a14517648c808de488b08a6a023e89094f5f581045d81594a28c52c6928a49353126848997d1494248d89395f4849290f18a5749fa622c209f6346b88b855923584911945848512a0651bd91181084424350558d64cc4b8ba1176047121a2745847d1351641288b8720595249f86f4c41662ec7289112e24a55a7a17e18c5d85d936266558b329e3949d104244c556421445c46c4ec599222ec4f8999ae57d3d2ba624a797d0850441c88d8a626a919315842459104a21e23c3c895314634711314948692114413a2cc98a364d492923226484b186b93653c2083984a1ee9f86b85b1c4329271451ae61c3787714f24e128671ee57c1c9372ec2c819cd72342ecb706b8632aca991324e1cc4e8b323c3dcbf08d9ca518234d75e40fa6b84b2421645f92e25414c8984d976448a285fa4e2467291324235c8b93e1760fa938399662ac2de5ec9f9568b8b705325c4fc3b89f136434a18b32462ac518bb2c69aa022021451f52727a494449210b22743789726e3dc9989531541)
(k 9 36 0x11303dcb32ba19cd713124a5b8a32364fc5f92109293b2be8d8e529a714b8a7a674c69752b25f4bb1092aeb285daaa17616849d3d5744ed0d11b24ea289d9274cc11223d272dc46d3f0e523609b1cd3b45c1564ec939ae2ec4493f19c114225254844cc93886976898214d72cc4ecc506b9669890209b3952350439426caf8a722e314558590b30de1592049895f28a5585591e29cd70559ae11e5d96ea0872a4628c5f8be1ca2e89d8b08394892ed130e25249e846c46caa88f21a6144da66494ab29e47c938a71652dc1053d1591744f549055c8d2665244d961595711611b43dcb31411c4d732a0de989212f20de8a8954d43944b94529216e9f9432762acb893d246226234a299510a3e85d023cbb12e3e9314d41f50d07329c55d6508d47c9084249745c10245c7d2c653c5d5270d75f4aa93118a24ea29950bb12d1b40428a394928d72ae4091f0ba1372ec4d8794d49f8bf22e25c628a727c4c50f0ab0ab0651f44d90106f2025da6a29c5f8890811844289518a42491)))
(br 78
(br 100
(k 8 30 0x2269087f21e29c5d93724624a21a494168ea2425f4468971a43e8559135944f53f09714e6282290a08526cbb146408898b4844c8149494a2e58844c8118c45435d211b41568b922544314538d727c494484a08aaa4a408868821494947d141102b29150814a435c5911318c1dc6d117244a88c2058902a08bf332614b495929229c8792324e47c489252a253c9e92905a5f54502fd0d1dc5893f0c616225d170aa46c45c9129444d172862342f87b30e4a4af9574ec7b94524a47c9b95112e43c58c2fa4e102a78830fe23c125102a0a4e4f4a893b2864ccbd84f0ce23c44c7715355caf87b23e3dc9b97627c2ac89890a665287b94613b30223625c90a4e4d8630ce28ca712514e28ca7927244e5)
(br 82
(k 9 34 0x2523dc90ae68690613d272be11c9191f11a1e4628ab13e4dc810ac941204a295124650c27d131254f43dd2904fa1a2c8aca3eb184094518c1b8290da92125244c9189b9621a4bb1dc2c494a364c427d4f09f4fc27c5dafe29c48827c92891485090830a7a4a434b99ae21a4f9450f229c53509129282515612a224498828c9f4fd4911b45c16260c8d97d2862149292945c98a1e24e0cc7b8ab086194468631064249f88f1461cc49c9991b246544388b11454a42151743c524408b12ecb30d72c613e1ae5990a2de8785990f64c35c8998923627c9194921e47ca78692125d82c26b8ce2de8795929e3dc8992945c5248b85d93e48aca2a60b08774344f875204bb21e0cca189294144c3c84094e45c3992e14d20423640a2e332998869612b2d08868926442deb08973221c4ac90d5140c4690b25242041a4bb1064cce49090e248c45d4f24e5242ec1ccab4f44349e89211b2ad695042525598922435c8b9132ce56ca791f286282249490bb09708217cab13e1c4a488f1a42dc5913d62521025cab204c095729253ca191f0921649390f0b6538534812a6514a487d23e48c7907154429c9107908d1c4228832cce5)
(k 9 34 0x22e184468bb27a5b4aaa824fc918870da434228752dca28a0a261ae49d5921222e0f724a5594329e534e517627a2c69485da865344347ba6653ca4827a2e47c45d0f0929564348b87f46cd72460a99ca9491b246438494999173944945d936434cc96908e0e646a4e15627650c8f94f0ee55ce50965542c88d0ab19cb190d24643ca703983a96e56ca79571ee8b872a4e2ec318832c6514918894242825150d30a5d4b79692c649ca991f29e2247292544c0590ce224b2a124ecb890d5049e88d2269f8a09461ca0fa1d50d2548102dd4124e29ca490f204c5069025c998f735c2ac7326ca195f4ec19c4ec772ec9f89ea4e2dea786b92a4084091265451a821252049d8950b253c8a8a324e538a0845cab1764cc8132a4552918a29e2dca191b18a14c538a321c2824089633657c628a72da12cb88a328620c94ad614e918a788d44c4a4554844a55112908135c908f203ea8253c4b87f204b592722a4f44783e840a5245c3b93622e395090812341b86108112c2aca318a388bf0928b724e45c9e93616433892a1e48c2ec40a26136a79624c410e24e8997318a0c48b93117ea08d70b9a265888d14e43c9f0262a09020a6949250174241dd4f0baa8251486840a2e282b59290aa3942c9150c22092107311a5b9ae11a328b12465984088b96212c91)))
(br 63
(k 6 29 0xbb49c5d8812ae154b985b26c478650ee4dd0d0b12cc378ce9814c444c8d17e2dc558790d20fa4888529248426ce512e35c61909)
(br 114
(br 166
(k 7 17 0x484a889ea4e47c9b92e27a51812aba2ae5589e9212a299851ac612e7b88ba1e1464484ed4f2665249e8732ba47c4a884a4e2424ccb989704a1d4a0ac212e1b82052323e545372eca501926628c2ec310715443c88d22e0332c2204a51215f4c08ab14617ca89632e648c9998694861)
(k 9 36 0x1271374241dc919374f446d3308352449cb489733252535226544514a4a3e29e48cb0a4213648c93949242868a8877242558bea2e1464782995d10d2425642828d88f0d6409232ac26d4f101224504590bb24243c8fa922823e95114114625cb39572a248c8f9432663891321421c1cc8511e4d4b329492848d0914549c9f8b326a1948690f24a2ac9f2e208710a224504a31066649983882910aa8833ac210e9083e842a825594a0bea4e35c87887294530a523c2249f0a8a9e49c8795d25c4cc9b8510d61643b8d710623c3d88713e2e82996645c92a52052a66434a19632aa57cab91f24a4292721e17ca794526a35c3e8870c6224a88591665388b96f2c64fcae95f2fa43d6113549cc49131135149191f29253c25d010ee52826a3269e96b2ba43d6124e53c80877294510d22b2c0891aa24844d97124a1f4910c210121e244a52de27cae8650e24cc3d88322e1843e88f1365c44b8891023c8328495130a32ac4f91250444c3383e92e224b0838913214478998974843c891294628a28630ee1225594e14e24e9e92513e1047b8bb0ca14c5187b226122629660ab4849a94326e56cae94123e55c869252364a44f90f0f253c93a2e6481049712248c2e8610e21e4598a3090841ac21454f4910d7505270ee2ac0a74f5412fa4a4a196124e47ca487d16657c3889e92216c4847926a8d84293e27a4d82b810c771a42084853524e0e87d07701c5f42b8731e40749f10232221a93893a823a88091b47c50d5125c0811224ba7e5194a6183b87912310d23e45c830bb1cc3c86b14e408b326623ca896e1060e6558a713e1864b9550a522e9a8a4a4e1564890f0c348c1dd371292a28f84fcc324e47ca7955112908434a544c1cc519660fa5b9250c246819d25cc30f22ec40851ac212e3a94a224504691295642ec512925c43089110a44c95))
(k 9 32 0x35c2246b9026494321e0870610fa20c9b14e57c928da2cc8f9374342a88f262226a79622029e8790649332cca521e1624f9090939331925291324a3dc8686114e4284f4a726247c8991524a524a9885037294378408c21f44d92227a1043c8711362c436986187212939252661bca08f71921cc8d90d1061b44b88713629d210750a61cc23c3a86d4f4c2871091104245212521e44b86490a1f44d98a15b0a51bc298872e2424b313f26a56cb888510e6189b1942c48900963283d294298452a61343e90d22a2143687526e43c4693e15c3791b1365f84848085311225ca513e314ab28c0c312e5294643c8b8b30c24545b88514e2c49509994126c15447c9b9624a84349b1b42263eaa21366b83e90e09994a19c369021c8438b11049e83ea0212a4783e93d07a4b852a6202992a1ee26648c9d8772949b434518e21375449186323e49ccc88f07d2545103294a1dc9888f17e2c8999661272824d8c204094a2497108115449ca28da35c478970c24c5250a309a966528d716e1ec3089713623e3ea9e10d1f49b9312ea21a528b327c46c528973241290952cc4dd0d21e47ca511b2ea5a531204808f72a21b430a9209aa6e47c8795724e588f72924f45292211b252a097904a0e4be9010ba164a884b8e22fc4a42989f1465448dabe0dc918c9484244a28598a6524ce87d13625d0906f12a2446902cc730ae2824948785b12e5642cc9f246146435331365748f9310b34a48112532448894a421f43494a1b44a86121424212948480a8253c1d86308087a3b8372e65286d2120954846baa62142a89711e1843e8c9224bb)))))
(br 143
(br 105
(k 9 31 0x86afa6042ecab1725e54d2a6494245650915449184fa7e46c9b8ad21e528494b8a2e5348d9322964fc295214f41495c51726e404879213142948692a0bb4354508495124216e9e8a720e528c50ee0fcb892515a72a6e57c3095d18646c2a8812fe314be94d0ea53c294e5086aba2044e8b92365153b1454bc46cbead22b48794b27e1ca9e830d3d2442b2a286114e53c8392a186255012c430c294c50a548531058a1a4f49892131e2445c9091095946692313413e869952fa2e45d86d2e22025c4a496325e4fcbe90d15a8b8e512a4289792101a4b73945d8a7a42564cd85db0e494b88868ee4dd3b12a63425cc0a2e0d21215f4428992ca40856ae2564a88628e20ee53c629720834fcb11212ec5653d16329a2ec58ce50f2184a8ae627e378c9827d5929d3b1571ca919862a21022943c8692ba2fab8862b0229e339ca5245ca8a27621a9793d27e45cd28c513221a4848124a514cd0a294d29627cc32b22dc6a425d4531e54cb693f2462dc9b9592043350d29245c4ca0219a15d3945c8cd12a5645f94a878aca629484dcb1098aa26686117e22c5d8b721a26e89894a4219a8b89e8bf0b130c971172e426e589ca073162618cd26212abf9530ad46c5c5170f610130cab11e162458ae97e15a5c4b708313c27c05330c9d9372548d88912253cb12922fc5686f11e494bb05d883254a491b2ae5a43c88f13e23430a1a11e5c8408949862e5210b4aae13e9f9372a6334970911452e6569373947714a09f1ccac87d12246ca99370912ac234b708344c4781e94613e5f8bb0bb4342c4610b122c27c5d99a0ab29458c66a5246ca7a4208f27c5657f16e5c45d87d202988b916c2628084893e1d426e525172b4644cd11729a41c5f94f2e21d5210b109f30ce513535)
(br 93
(k 9 34 0x2ac9e98b25230c5c8ad1221025489492a4c489822ca189d26225c8497508b13a5595317e46ca51222e4254ad1a430c8492f2625445b1091162544b8bf11e25254c830ea29a4883e93e28ca18419862b44a4b9524153564488695252518151427680aca32a1f97104594a23c489270ee44cc909a2c429e808b128654cab9792e25a4288bf2a575035d592d2408da15419d511312ca224bca364a41b4c90a31568385ca42122668558ea2b45289e85497ea480fc8b17b1dc8302a90222cc315d2021625491b4dc172b89cb36e54c448cd08158c5f8ad192404988832f69189d8cd29e2446b91307e2b42520ab0c4b11dc4091b24e618aea6e524954d41726482252917e2523b92325e494b490113e1c4a9891294325711852543a9370fa424989452ca122ac90a12949ca9965093916588ab855c77295511535ec33461a022022954f02955158d2304d4c35457112515753d4309da6a8d85cd5724a9785289d2c654549163186116294619350c235c2292f1594044d565041535730b14dc429495142145491b4840414dca18a4a5e4d4a52425c569083ac64bca28a8ae2162809210a194a494294955f461d6929224254975236ae8a286d26a14353c9b9164ec2e5490b1494ae852a426489d840a6a4bca197111b24a4bc9398616230d1319218666840a92484754340714a43494d53c418b294942457c9d27a14a90890a4e1068981c49e8d7294a19272265144baba1841dc1dc534a288b2524186055f212124b48fa52852b22214434a920452441a6a10220d7109d49453c46c6912549cb103e95116244c9d92708e50c9a9490921cc5194a17c29858d0d20c4f86510e6181689f24e2a44e8690fa4249491e083162619091465444489726e2524e8a92b429412c9188f0ca49ca1986274448918c24ec5b8528ba0a54a4d70ea0d2409130621f4548852542142247d324e5)
(br 81
(k 8 28 0x5f8669213244c4991372d25885b93a30c4fcc513f302918648b152c3251b1452b41cc25cc33942645fa1209f17e5284f99229c728c50e5096324378a714a204990529868690a11a07e204cd101264950e543c424a69352422ac8d88f21a2045b8e515a2c44391314a5485f89f85f057149244bf2a49289fa3614a9a9130da26a589522c45f8a708a1452943e8a21bc8d88312e5c43691e18a3a89893a18a5589aa4213e9489e91a0e61f4b704796241c274832042ac9a99a13e5684f94512e41c538ab30c4fc52cbe91b12e908ab1622b48388116e29c9190f32427c668669922c458c872fe48c5585893744c2fcc320e26a8d9714343142c51321216e528589122128786195a324839ca2d88084054f0ca394a588344c878ad0569ca6184e8e524426a9397e0329524ca1213e988404b124e2149293116e594a48bf2123a87293f2624245b98a2624d4cd0668a94d5210993244d)
(br 97
(k 8 27 0x13d1ae1944f4cd14a59c9ea5e604a194910627c5f92e2ac9d96d13d13d48458a4e948559272ca58ca49176644a55926211625c5597117e2c4b49234fc4fc52466a525ccb48bf156594979232e25650d04fc40a9e404b89212be5b498a5256455b16162a79692a24c46b93d29650c3e87294e194972e214a5948b1322424284ab1e1d45f90d1568d83951b2b446c9103c95117e24eb9a5246cb490d2469a814c4a44a445853151614a51574d42c4c51dc4d58f048a9e93852a7a194594ad3944049a9695249195904d4b115a7293d2b258c459312469f8a693f2468684f90aa28b9)
(k 9 29 0x15a0c92e2254568534d51b0b12741cd21097242a582551b13a5385389761c0d754c974241ae5f82752718a07d3251b121404988a9a6a2545881ae938bf0bf58d532365488dae2298b2a1211b35cb90649aea583149b9572ee4ec4397f0be58c4faa63245887714e52c6b9ca26a3949092207d18a729311922445c8b143c324628908c92e44a854a6a2c449c588a943424466a02094962529ca2c6848214b91121d44a8e5135324d70b143c6304f8ab14e2dc808894d448529132292a58a509943c4a84c98a18a4a4a983494a4d48d83f12250ce509f14d394bf90f2e22ac5c9621ca428e64588482425c48b292a19752a62a49e96d25e4dc58890a761ae7289d9372e684a9619a29a2e0a512227d5335228ac99672762e25c8b8a362dc2a614ab48a5a368099a17e338a189926a3a81dc972b44250f14332428627c9d90922c4dc8f0a643c5693a0a69385c4a18810b92c45289520245c3152121a29643c5fa521522653515307343cb70cd12264916b18e54fc52c5c46b8771cc929870b64bc84a260808c5162458b91592a4b88b8a1218a4a8ad4fc294e52264c52302dca509da42628ac89d1926042f88f0e693866a6213a24253972242929710c925c4c47d1291925c44b9252ca564989451726b84ed3f1ae4c890a92242848575212542948124658c538750f25b87d0c21444a89d202234389512e250c4f8c93942124a4e543c2ba224b594324a4c48383127e2543b94a58841c9e895132405270971dc3358728624eb984d2462c5350bf1722424e8729624891604e9ae41c3d88f2ae19c6295927e1cc5b8b125e6cc9da964d489a2e2b483)))))
(br 157
(br 52
(br 114
(k 8 30 0x41c529628d94d24a524ad92f25218722e5bcb120e19c97a8643c26c9f12512550c830fa0a553cc30839412c448a4e9e8912fa56ca481906262c388532865bca689f25e4cc8684935c0624343a8191221cc2498642822c9294310630c879492b62149b314534a08c90da2444e88948426c872122364a44195a29a1ae948f210641c999210c2504b28839ee1163c96f0d752c56829a9e1dc3d86b861136558999071163149485925e20c136d7a4e1dc358e64fc22c670d743c43c87073424b70a51564246ba6e04e9627b909242898204b72361d409252899845a9e4d84d95a6b829a4e13a3d87710e1570ba21cb394524e4d9862ae50c9388728a554830772c42b499a0e20e20d2f08d93a9b85888134257c9792726e1f4418ab49441c9f0a99364dc8399244c4dc51513424202528809024cca293720e174aa9130ea162a6959254bb08bb0246c4695b1222b461901242504a488b2522dcd3)
(k 9 34 0x14a08b1755045c89f35c14a6188f2662b54f0d761c30ca0afa15d2825249294f35cb70a5202538da8ea1064695b27e2527b8539a6286494808755c489a4224250c928a1ade5d93d13346c3a92711e4a446d95382176a48ad28a5544aa824245387d11a1165c93a2ce6285d8ba56448853c26c999162945686d12227c55d4308b3dc52cbb14144d212b26488a89d59416e101294bb22650c7b85d9a661c4d94f08490256c4f8a728653c4693a2e52128a4dc6290f53419a0d750cbb0e623c2de6b90652c2ed1316f58c5f501484484d330a1f4b295918aa98990f72c44cc2c42c4a734c909712ae49c8d8f713614a4e85289f2e420cb7066a4e09d14a45a6644c4d91b186264d708a93608b2743395650c484a511e2c40734cc9d44c4f86d1062e4ac9920812dc7907924230c8988f11a26c4ca0214a2e4854343240a61ae325731362c53322c8093715a0530e616c2793709d41c999921dc2956546c2665b8b20a72744d8da10a4550f0c51624884584d93a4a84593e1364dc5390918a2b4198b92a65bc8f064a3635826cb108b2647b11b20e6185d4ab44c274275134fc2940ca398d71724e8c30f6264569011220e65886192a27d270589362e444cb71433242749f15a11eb190f3dc4185f4b195329a5255914a0c54053721e2e4569610a0a6e8489f8a720c4353314129e8d858a2a2264052134d17))
(br 45
(br 114
(k 8 28 0x14f5044cd552d216e908a914f4945d856cb73dc136539252d219c53cf72422ec5494609d2665fc399832c2a7a962964cc538d35cc3d834d3f10ec9826cb72a6878584b756cc58f726c4284315a27c4389118611c2f8a90f664ca98731769385384892534d3706994e162878851023dc648a924e2ed2f127090936518672ae24abf88721230c9789f1561dc6b04e87b09e27c43976574c095113628c7b851a4252c1868bb2622e9ba262e210a619451221a69486294668426cc90f614e294a999330658c9997328a459352121ac938ab46c18a4d88915309d2dc529692043e88da02116b99370a94d43d89390621c1f4a097628c325132a22b2294a492217656893a5e83822cb70320ac438611561ec3685590a04f20c4d8ab04f30c30894a4a5d85d0999652947909d0f22148d0b71865684e94e13546c911252a42ec97a2627cd7)
(br 84
(k 7 23 0x20e20e4dc485092ec1728388726e8d867176a09352ae52cbf82329e26cb39170666b84d8d62669f83985da6693848ab627e4250f0bb26a3d8b89ae5c9172ae4fc4d86718a5544c90f2821ac41d0110756c53cb110727c5053722c1225894e05052f59c295070c21bcbb10e4dc4f93f21245d1310f0a9916999130e62c45691a26e2ec9093f04e136a7858a2619c314a7156176838cd07d2dc56d0f0cd2b4a3)
(k 9 37 0x24a4849f0bb29e1461929f83729e4f851b0e64c9ba26172948478cd56c27cc313f4bc5b8518a796e494b188507e242479931221dc53d5714f3349793603b30ea5a662828d84fa4e05bcb081eacea79023dd2124e2acaa97326a4dd49029e51a4252c9b0ce46cab86b1ee2c43b864a6630c698ab2e64dc8b0c319a1064589fa9e52c34d5b0cd5cc9b93323628c5894e43c2dc27d25202554988ab2924bc568c30bb14c4cd4f2361767b88d2e644c9b90f35c24a3b8a71361028d8538b21ec54c8b0b723629d3711316f3344e93716255c6496329626c9f24e1a662d0f0d61271164d45393653c3d913156ad8ad864a264181dc9d15644c999531a627cf709b106478219630d61ec418c308326cd745c58c4549d09d46ca28c326e44c5c92f252172938f71768381d4274899924d84e8aa1928387711e2643e8aa9725fc4f8518771ee4844795d0ce46c4595610222cae94a15628c83ac62368084388f102194838a513e2ad7d09f4dc2745c8f221450459441d730f621c7d0ea1365886f24a4840c2979212a253d1312f09e3dcab95620e13ca3052a9ea99270f727c0a6b990122649c8389f4dcbb14f09b28c1022e42791510e5da0e618aa8c30921644490726e1e4908771562144f8a517253827c4cca8921275130ee1ecb891b07d28cad935252234b19012ae22c30ca70f21065c88f16e69821480a8244cba8f724e4849b95d10a1bc44cab08521c14c9b29e30c8108326630c9b98f164204510c2174274b92ec4786d0a54d41d88d0ab32445917013cbb106998c90a2404ae9512dc8d8a713e1e4d71652a241cb095915914a9486126a2e6648b9ae228c454308b913e544990994dc4dca70bb24e4dc8b8a74041d4808851323c87d1810755055502994a27c893350d)))
(br 66
(br 100
(k 7 24 0x2b252492839a425d8ab172528650da2044848791a41c4789391231427cad0b31534dc9991320e518909222264c88988f2922446291517226d3f0a313e7b87d09f286504a29591321f49993a0ee2e43689f27e49c478c522613e568909662442cc6721e3dd1709113717655c4f865544a092122e22c484ab0aa2344dc8920e3143087b95344c26c7d13a204e5)
(br 148
(k 8 22 0x5ca1e28c4a8bb24e4dc539023dc6990f2b4418710b94344485d93a26430c5d89958c3350109090234c4e89927c13ac088912a1543e8993943122989ba5e20c938a70c358cad9450832ac1e840a022024844f95a2867b8b19a614e04e932338d31461ccb3112584568908f226c20c1bcb32ec14e4bc938ad0ee10c5d88b30c9b8a30e21ac81149282809ca2e629cb09312664fc2ca3355d1122e55b43ca50a50bb2044a86f0c3265070289ca4046684c4b92ec9289f12a2e8394be90211e6989d32a1443896514614eac9211122e4c5)
(br 86
(k 6 22 0xaa9452da605c51495f4468c31091d445d65204289510c22244045042caca4049b88311e28c5d872a4e3dc0313e0f2979894f444872aa22129f97d29446c9f9a521e5449ea6229e27c4695b4845c915)
(br 92
(k 5 18 0x5489145d3d1761c4a49515644e86122a5f49f90921a58453cbd8a91ee98921)
(k 9 34 0x16629ca287b202548ab0aa1d413d46ca196653c2c8710ee13c8487320e4e85586507a35c9b0ab3dc898c31a627c5189502043949d21eac8459ae21c328a99525989b28a2ca538a98ac9aed08c7a360564731ae3a84b146194439a1122514b3152b8845039031481072ac9a10a21849895120228c418820e65484509d35c3e8912ac1ae166ac913505950a288128619cb30e52acb18f713e29c419092a234c808ba2b286834c988a32acc326426c404b295925e4c44e9251a628cb315627c4795d13344c908e512a30cbb0504c5106244ab27e63c4d84b14e6544c45d1661c45d921045254be87911266808e8d93325e424a89132421c42887327e244b324e2ac3b9492665386b1662448388713e5644182cc9398624eac8e61f4388a08992744d88d9465440ac8b2267285194320eb18f711b292584408a711623c419452624948b96334c49c9f8d32a21cc998c320e15c418459562645399a0408d746ca29252125442052f24e59892a426a41dd6308714626cac91339483829956166418594810e64f4c30670be4589083d27c4887d2ec1442c82ca1453d2c28d86b0ba4244f47327e434088b08724c465521146598a09210942cc7293f12245c712c61ca0f47d13e23ca90394102a496166c5950d2cc668a331260450c7d11e4fc83a3628a93886a9e165394a70b3212ac9512264c490a022a2404405171e42a6a0854a8a2448493d1134844f8b08e528ab2912292514c395b24e35c22e598b2a1227c5195b0b349c538e52042b8890b32743952f1615f4525510b333446d4327e4c50f2941463947110224463c398404a9092104a524a2026689f106454908752a225e288359225f42049d0b21842944889f1ae43c7109f14e13c4188f2c21943b89d34c202408f25985486690235c3f035c9d20240ae20d72047b1591740e5282274868c310e34c80966ac89b2648d)))))
(br 105
(k 8 24 0x45c569250fa21c869011221ec728aeae259cb090145c4393f21a4dc2e54f2cc1666687d17f2e5310b72542e42993a0992b42e8870fa4944e93e19a07a4898a0811cc4f8550ce61c999251122747295613a5d84a8c523c494a6a121321326692511aa085d8991662b49289d1d44fc29941102574a790d1ca27c4a96215a2360762994e514458ab1766185688b93227ca084f84e26aa285ca1a16e4a8479860cd2542e87b1861f4478711720e6468890ea5585045c9091864093324a57cbb12126e1745955921a514a685691a808bf9373941ccbf95127e0a65b8b8a2a24a9882990e4cc5c8c31352444dd452c513)
(br 93
(k 9 32 0x4a899922056a264d8a0966114a695f0ce1543a8ab4949089b1134ccaa8ad2c246c9e949262424548b329e4e86b8379524789aa0e2129b856a2a27c5043e92a2263dc9110730c4d42a9631ee5744494d25e424379211594349299a2425945c456a6a4944cc448953944784e9664dd29048a361544349b2e4810b30ab1724953519a2244a95f10630c2386f1164245d0bfa264049e91b14b41c9295f0b926a9b8baa622527282389a95661843515226394929310de2dc831372cc44c2b289849252868b312253c435374bcb106726a19b2a48688911b1f44f92512214f5fd352be1bd730b362c156948b34cc4cc599ca0a6d189baa60531162ad1b26662c4a9ae086b18839860a4816a78ad18641c2393620e22c288b11661164a93d1862ae7295f25e5248089b2624244890605353c22c999312920ce6194f08e52c2452535c7ba4224a41c849531221ca5a4489510ce979312423dd132942ac44c9d1ca112668b927a4544a49293e524598910e526c9089b92f2261163784716e54d4f3244cc424b31624a50f)
(k 9 29 0xab22c15323c838b922cb1887314122588b926c5386b96e27c4dd0f0912023d8ad0aea5e22e459450914944c53508ba1e35d33242434c398125e9e9450c23148a8a7266494b8921099244849552628d88b81890d10d204d710e4dd410ab21e5886b93328a5ecb79312be4bc9bace29614a8da9e0e62369a95a29e9f9662961727ba260f75cc6dc731621ec25eb9a9e1153dc4d90608b16e3253315a8388386ba1a4843d96364c3dd3707318a8d8909171720a64793716ea985bade1164a82dcd72a445d0f13e0a486708e99a2e4a498897a9e1524ccd709887109253458a1e27845a4221e11a1cd4107345c8a8529621ae1bd290d74851b0ad21e45d3704095935d0d2cc1ee22d332c654d3f1372620c2454b78b92b2544548ad212494988d724299a264e8c311721e53c21e459374a43d90715d14e35d2f0a4a12b78a790f55c4045319348441c878ae9165bca495110f4a4a7909171494525214cc1522425040e6a09520a2488488ce2aca50ba2b42947506f5c44bc9b9621369a9661368396309b3151b06b9164942cd291564344f8a796229cc314f4fc2c4629ee10d166484b497d29e3989b26e21c6189f15d1ec83a267289989aa3627a46c9aa2e4a49293111b4bc5553712920c5059b041d1b45d0104ca362950d1171170b353c869165149799229e192458a7a0220d21039a6645c8d9012be64ca9a7e29e4fc869373dc26c9f08b1561064a4a5a0e3dd630929322348a88110e2244a855a421663c92f18745c3689102796e4d82ac8d1361743a88912a26440a365bc2364586e1662ac670f72b44f9ae080a2e554539612624a43393f2cc6ba1e24a15a2946b8c91222a23dc612de135330ce4543a8892021563d8c344ccd))))))
(br 66
(br 178
(br 100
(k 6 23 0x295292821844487d1321668799a23c1dc9b20e27a978a289b46c4b89d1ca44c8a891137494a48558bb2e44ccd7)
(br 148
(k 8 32 0x17614316323c359ca28c3c96d2044190717e0d3584519810ee2ec0c9072b46047d2e22cc5fc1332cc813161a48b95a41c4587d14e2fc20e8697620c4950f33421e668831ca628890ba16614a1a45996b0b22fd1711243501045c86a9e4cca189b11620cbb86f12e28c59986302124e517e43c53d010324684f8205810a0b029196b30c879011664c89b98145c458bf1462ec61925266584d883114e20c16154c8093f204a5132668e5181104a48294814344047288d18a2b4348a22243e819564334294558e50cd2cc5121e2eca4aa222e21c3e88912e5444590d1764047288d18427c4d84f48f2861ac5d9ca56c9f85294622c5597117e2cc710408ad2ba29c4b93e43c28d01176604a09075144e809b4348123657ca592f15625c4e9761a44691715a514a493f1810f225c4e8cd2a24fc41ac2264b9)
(k 9 34 0x24a52816658d1b0d22fd4135c2a292ab250d0d296314568a089b91b2965a441879332494d74f40d48b835d4127a2ccaca662b4c315119aa984f5172c6488b69415841028bae20b09525a51700aca2ec09669e94a669632e28781844198643c4dc812c25c49e8c513a2b4488a948c4f4598a92c22b4869712e414a266a0a1a5a4b797d2b648c838912c254c9b94b44c099564a096317648ca79512e29992542411735d3721234caa8c511b2a244c62859a4666a022b20d304946c9185289f1ae61a1a59c46ca9212133434b592344d41123494c49711222e4a8a5e13225e2ba45d4120e2ba45d0d1125284c9225544bcc50b3604b8884a46212a888491a14a8791339413e424aaa8246c488e521e2b4123504cd0fa2445050940444c19aa0a4650cc3054913186918cd5c45ca7e25e113202529612a26cc23699b1e59c4bd3f19a20c4f852a46624ac8c31011445ca1a312cc886aba202b88528ba266348ad1224248784c9234f42955351422e978990de1947b95313a53cb31561f44395b11a4fc2088ba821a5090a52fc9b8294b30564812c69982052f14a8d96d0d2a094521e28245c5135cb884051b54425e598c225e2a49109f11b4045d94b2ce54c2d2a090112253c4cd4b2ba6b89992f514b19714f417e5297d3425dcac8912a61a430971494584b89012b4494568bb1ca514424910f25843097130c204c5172a4915)))
(br 164
(br 100
(k 6 19 0x2b4469251062fcd70615294845597213aac8990d727c0c85d922172598489461f42ed4509d2525045c94a09fa4227d270fa28845921404244e5)
(br 92
(k 6 28 0x302528a7a424ccb990f26e2ac3e9252eca195927e5449882ec8124259840932314176a595958c565171172b4a2a521172048d2aa1662b45dae235c488a9)
(k 9 33 0x9994a2b43e86f10618427c1e44786b0ee29c979250ea45c4b883294a09151635544bc0ae528ab1a4e50411f44a57106918448495121544c309b1024e8494a92b6254539154c4a2853d4122e8488784e85d93d10250ca52ba5b45690902d93a2ac478975554105544d9025ec4588f1061442c9a528a1a4bb4c48a9510e540422c6111a14a4f8a71212548b87935c1ca9392210213624a234339520f42c89f2f217635ca51a620c2c2939ca2aa80a82127394912a22ac9d1467249090f2f22829e8d32a24042884d0b2584468e51d49482c25ad090815f4558410294a4a51ae46c565312ba4848695524a115a50a51e453c808d73121e44e8652fa484a8b0a45415d29484ab25854504c481274b4951366684d28e522a5143c959122b8822e6043396d3125297d26246c4e88baaa48443d29099a52a28f705f2a42742394f27a694878f711a514d72047295122a202274a28f2212489712b44a49503c93a0e4438c22fa504c32cc2cc549210f23dca88611025c44a8ba252454aa89513e09b24e4a4bc95524a72a82159294aa89513ed985cd0f5445445488d9ae45cb190f5ac294a09632aa4544a91708d9294f4ae95524a729450c3434a885763c0a94c4a0966c483aae21ca2741c8de2824a5ad0ca06f0a25991a166488988989ee3945d0729411cc54a0218410f2944f4a929e4044f90909a09d55541186194b30a92444a4d312e2548126414e25c8090927c5d8b313a1d4909170c25c4a09551592825447b8652643688b13122e53cb09a508a46c9e9012425484c88b18627ca29290a94c41bcf721a424a8869242185250bb13a1f43088b2e22a4848d76143025490d2c24a45d098ab28a97e28213649c879011a6988611221f4a28a3242424146395591d4c5)))
(k 9 30 0x598ab2a648c9f90d0e511b4f44948d899a1a26e4f4a1aa632a3952135c918ca98d3341ca93aba255411276942a65990d6140d71ca5295d20e5649189f27ea08a09252acc289530c604ac94a6d43c8a925e43c4687519a654c28912a29e95a5b4264548cd1231d55514124e484aab121671214cca521e56c9b872a3641c6695d29e254a892330a55486ac20a54f45495d29e34c4a9432a24bc9f92330a4349095513280863c3e923504494cd5c432a5acea9b533a58ca50b394a618469615549182ba7292f2a62ad3d33a53c91951564c296d151494555714244942050d2aa5848490110d49c348c30a5174565715148a85449f961294494b0a2e5c86183aab25b43e8cd2a624a4888321e2824f9612025148a848a121a44e8a9048966ca8b93142b22b48d94f041a4a938d30e530c66872a1224a4483092a18662a82244315451724557d1630e51414f4aea9e29ead8952a214ab687d22a3dc4e827456a42838a79722aca98aea7e24e598a993f4dc24e5d9412a22ac4aa1a06753cd30e549449422e394aeb0245486887a4a4fc811321745c5950c3145590599765050109f9662e54508b9451a44587935a1dc9e9371364345985d24a23430c4095326e494a291727e202514c0921040b4ac685921e654419665041e4a70b32b42ecab2a2528868a722e1f48786127e494891252e443c99101156584a08832421a4c5335291252e24bc9495d15a1f44c94112549c6295522a244b189713a53c35c5c92327e27e2b92f11e2b4334970811724e85993e0ce938a7a02266286a0a0e141274f74846149096134e454a085d24a49cbd94f18a2243e8912c625c478a7907132244558970ab1744489f08631456d271664d8830cd3dd17059a7a244e508b0a99012cca5514c9)))
(br 81
(k 0 0 0x0)
(br 59
(br 137
(k 0 0 0x0)
(br 171
(br 107
(k 8 23 0x2e4bb2ed4115225c730bb564494b70ea5345282547322c2e45d8862a622c29ae6296a78c912f24a8a8254a58e621a97a52064a1a97b2618b2e68690614a72854a1e13546c948a7ac214a3252113d6045dc94aa62524bd6d14b16b5cd4508140421ea6a1224a53d4113525e494d9a1a1168a880845a4243c9296b0914243f86f176c996609aae65d8b71735ac978a92a64f4928b8a96534495552ca13d58d4110727aac82ec45a6a8a857d21296504555732b22b4489922e65051b12116f494495292aa3242750d23617322c6f1095044955f2cd3312912a1743a87111b1291164cd4f1215ec0a652973106978490ca252558312aa174e513341c398b90e54941d51513e2ccc3)
(br 131
(k 7 24 0x831762b5210ad4d4369330734f43a80f4a51625d846d35244574791295b446caa8ab0ea14a5da922422791530ca986992127413aa7a1a4dc14a6193e14a4d44d51b202a282e494a1a4d4f709f1732ec809212a44044f9511692969a8809594a44a51b0a7a6a9b963135514cd04891b22ce5)
(k 9 30 0x136097a7a8b90d125524a889aa46ac8e512925e48cb595d19a62c698f713d3944bd0d29a504b0935514aa866917404292979552366cc43d01149494a9923424264488c915a2eca294109eb66a59512c23949a89ea7e27ab685cd594cc265012421a61bca990e26a919551172b21bca288727e294404a5a1e25e918a0a4284842469a7a514918aca1a2ac728435451725290112127a4949984b8ab0ce2cd2f1b352c4fd0f3344249a929202166529412664854929d670538cd2021e4b09490fe244458b1a4248c58d3f13652c29d092de252a2ace2e44791b17661822e948e530c488b59594bc6489492125e335350cd1225cca58812945253322a15530ca2a4a28a458aca1208b34cb90731a64e8469524a4b99552961ca9289530ca48f727e58c8a8c92661cc5689d24227c5485c97615a9a86996e17217269a12478a592548c5cc8d8d315221c528e513e1d45da1a0663245d819a1a4242ec434b1899a422d8b991645c9f89712215a848b193e398b3b0e21a1765c8430da2549094b18a2643a8ad122425230a519a808849ca16f1321845389115a72901163484979331014d459c1fb0e26a245230a527c25d3f097524484b930c1cc484ad3dc2ec8d92906e4545c89521a51466861a6a26a3249719b4844358f034986b58648e519a9f8f722e379362c24a4998f729251452c9d30e19a9f8668de282548bb0b99729a8198bb0bb1bca512124a4a4e513313e2950d05b4bb2e4488c915a39484a4608b24661c39a9661966a784f8a89765149785ca6a684b09410ea244a495d15a43c9f90114126a8d853d731528a8c092554c49434c978a0966868a90ea2445ad012f62b434d3f2c252c5051b0c9236a28a8ada25287859a2a2b25053305f2a22a4b094154ccd05997210e6ecbb122684a08ab1a6404a9a4612346c879ca0598e548c9992f156335410e54942e4a99491564cd4d42537)))
(br 107
(k 8 30 0x4544d44cc53d1b0de57c2796654c0d525234488790da16ca28991cc2b2599ee14aa689724214a878ad0252e42442cc81454a908a2543a85c9921522944c8951224543a88d25258c649361ec4bc8a8810451ccb08912a6544849630914942a5410814343dc9f1921414cd2102948122a9997d172244a996f2d25d44f90929e624aa845a4a4bc90a2e2524bc5687b1362de2a44cd650c2454b31411cd1b12a4e83f8732121843e8ad1222e48a8452da254348752523246309786f14a1ec184f72cc3f88b2d641c489351362545b906041212494b1a82584808929221229089739423c4b86125225e494aa95f27a4c48494b1524e851116174274b90da1665684092a14a488690a525272886935454a68408a50ea25c2e9b32ee5344586f31e54cbe8f72624245489148414a4084d2ea2b4228472f61cc7b90912e5443086d22a1f43a89112a879762820f253c489ca4548689f16645cc3)
(k 9 23 0x5c8a521e21c3a8ad11710f2e4909a61864f86996e26e55972314568b294a454a6887a2e48422e52a020a6949410ea30c4f96603993225cb9186418b2834cb94d4a68c51661a42e5291675045650f1161222e48d0ba1d45294e0b30b32b4a6921202236879412a4418b71864d82e2698532e4559012824344a9552da4bca287513627d0714d2a214d10f294b32c621c45859936255311314842e56509f5044c4ab2740fa4943788312e5289491e1841ee0de2948da625a54f26c21a5c98629a3a8528d21862945b9292aa1143a86950446d0f0a92fc29e528b30c21d49aa6e14a254418bf16622c3a89d21e53490869244bb01228d9865454f1294fc4d8f726e43425c53a4243c5b8a90b33144e92520e728314a0925564568488ea25c5c82029795254c27d3724a2b4a51252ec61815a8bab269810143ca88872cc5d8c329e979ca4c44dc488ad2e22e42a4294e521e5989b97634c2e8c346c1a4528612a631440a421014dc4fcaea5e4845d9411175d4aa8c31a63954d4241764091711726c204b320250452d21129394c9))))
(k 9 32 0x12511617c2c88f3241160e6121455330c2408458a55cc3f9ae5b85ba7e0c489b2dcd753c1020d724a6493729a264529290ca4596e43c48a4e50ca285593e2b44cc95274324be84a9164e86b10e56c8395d27e5649790924a1272748494f0ca5ec2895d0d62542191a3244c89f15aa086bae208b1cd01073514a18913942fc4d8c61272ba264b595921e18c4f93f28a50c979252127290622e15926c8494d13e324e5073294a198a13327462a6222e4344a52129a594ac81894a20cb88992e418a528993024043e9612e2594a09171211ca22e62a1221c83820c8b2e4869a6023d4f082458ad1a67287d12a21c4091720e29c23c2f64249991734c4d9452c2104928431ae4c4a50ba16c1a652922248a190722e21cb08a711e0ad4a44588f29a4089f2625c4aa8f224e2791508ba82308948da242124488652862b44386d10245c7f0a731422cbf0ad2e429e34d212ca454538812e2404aa861132868808d72121b43c8910e52ac4c9612621844091717e29cb895525cc3095081106a088f0735548786ba4a4542045588711e1864a93710641c294651210ca2429e93a45492a521334845d14b26649d6105044d986908ea29ea2856ae2202ac87d07d0ea5c565052a42848295211025cca195928a4dc8093e14a5c84bc9997d286909922fc324911a54c4bb))))))))
(br 97
(br 107
(br 100
(k 7 20 0x4890224e5693b28a47c29e93a1a16c5b84694206f15a4986916e4584589316e2cc9b0349024a43784d20223c5086b1172523993b0b624c9f13524a4550308f8ea1225088d0ca5a4244458fa2b4455811015151b11a1c448966206318530ba41c9583990727a8a8908fa51424d0d10312620c2852f24e41c3c87d0fc2849b0751648f88f11627c97)
(br 148
(br 190
(br 52
(k 8 26 0x6c981172404308652624982509a074869491ca0ca5b8459361c43a8450c646cc10b91361dc4b8da1164a85ca4212e364ab17e29c22ca11272b430446c609ca1e4438728c20c28683c83a9824d4988970b7084388ab142458952d40ea5aa5615622c664909432ce4ac3f857262184b512623c5c85280128422c728da1ca29e9a901302484ac8921cab28d90e53044ac3045686514a7292120416a528a1116664d292514f4ac479351725946088152422c21c418e52b21849515a2dc5c8459261fc478d918226a538e65d82965295d45c9588b8811954d4a49811722341e4a52ca5085c9562827287294926a58498830926594c08a12b452447ca48e64ec3787f2c223c5f95f4841d4728389262b43f93e1ca4ec4a9990da1850d14136422c4c49f11e57c9791b30a45427d2508d4349082508a194c105b92a5648691725e1e45f8830ea2944f8c12d4d3)
(k 9 28 0x388609720b6458d903226c1e47f144338cb12623ca08a492a1c480810c209264b94a0b24c5150c10b91c4730c10a5364728ca10d3044d04112625c6d0a529c29c6c9350da134398c12844c4610790933041f84d14e28429424cc1282484509a61b4ad0490129811211fca88e27297618214a6c91f0d91243388f06a1343649705b1721046d0972cc2ecad14e2fe4982b4c11b24d4730bb1ca1482947932c14e529251b2508328d9454304938a1079364698e52540da6c87f23e664268932b26042e4499822c29891a1a6124294e50bb2b4770698988ee5688b0bb16c2e46d09a3645986092e1265390d11a32c610bb0c222c509564083c83f8971c45988f19622cb50a12ca1b4d499514a454468364c116a9a8a49211dc3043892122c32a529a6142c08c08a510411634c32d272943991511a305170d927624c3b92f23e2946992a0a534d2b0d34341960e25a8232c61240ee388b65849593b1160f26c83647920469886926528610e6728b38a08b516e21ca49311163b8d91560fc4988f14e1b4308c10812b4509761ca234164b512a1b45693156475))
(br 185
(br 105
(k 8 22 0x1a45090727c5d98527a958610ee28a398c111a0ea56895a2a14141d4f14514a4c8a28a55944cca59932ee57ce29672d655ca2965524ac82ec8f92a27c2ec8b12e25629eae9792ce3991504faaea58ab92b22ac482786f20e07f254770aeb7813eb79591265354f23c27d652c2182584989512ce664c38bb2ba56cbb907266b584597e9a89095f34213c3196b17e1dc22d350a2564468958da5bc9797212f56459d6504353c5356d11613d52daf2ee2de53d073024545248fb2616e27aae82db264bc4994a14222c1f87719d1707732a302a295f11f4ecb59330e245c1328fa5e5642ae1ccb91329e8ad93b504b08b795f2d62de979574ac809ca14923e52c298312a25285b06919c9d85c9760f48a8730ee1b4308d909f3050d0a693d47c8a9312965049984fa5e26ab582dd6d2622e4ac9010b629460a9214a5584c91e13e40445a760ea0e24acbb284b5)
(br 93
(k 8 23 0x11f4849795f15c4a88f10216e4d56308b61c53a9e24213820ea7a42318408952b412a47d351cc294d913512a4bd2b0a705092aa798210222d4504a91648497a2a1165c88f92b2da574bf93d2be4bc47853b425aca2b4e03b8d22944da4216c0e6909422c69588f2d426c8089d8e24f42551f14e2b41f8930c212e2544982d0ca3025a9951a4558730ad23e6088f16711623cb9394069394b511e1ca3a83ab22204d1847a0e26a5fcc695d27a2e4d394d25e5acd785c8a5394b6a9e2ee4bd2b5245bc4d88f22a59ca488fa964cc5090725eb284ac2b82709e2542d9671021243194a2ce4d8b3b4622c478b72920fc6c84d87d3050d)
(k 9 26 0x1160d23049312747c2a91618c539024ac12656a661164d88692a1cab38b32a212615a4587d14e26c75093264558a58751dc4ac4f8650ee1549989b1662ac4a87525c65425ce52664acb384f9272668b872aca1728685692a26c1168f8970a45f81d4c122a598a71322ac3b91a1331492544f96618c9090d25645c3487d13658ccb09f092204b083a87f1dc5246b15612e1250d0975945383107932ca5020c9f49ca796712657c83893a6623cb78a725e9d84698117224c13c6912e1f425c8a91611a25c9528a508504504a52c22fc5c4aea6a0c2608a594223ec9855a2a4595f25e5bc47c558bf151434509331824b85743f9161165c92f0813042549713e4345f8458972ae2fc9793257cb30b8a6a664af91f11a9890713317e53cc08a0b0e6643396f0954bc7291f45c2ca57d1715627c6254f2764bc8f95758c172608713226049d8750ce1825983c94a26445c3c9952765acc39425048384a83a98d0a22e4b34c5271351174cd2b36417229e3161ccaea924c4309151dc5986f1fcaf96b20e4bc9d88b8389ca4d48691f12a2e43946906926a6cc5c89548453d872620ea6084d4752852713108b1dc304a0a2e2628f83a91e2ae50ca4a420775250d12a1165988f94f4ec0ea39942a587282625b92f5245f95f0791bcb285b1dc52d1f0b70de9d828ab20491442d94a0a25c84a84d8d23089d8e21270a24f9822620f2528551061f46087119c558d62a261c8f9212562ccd09992d60ea608389162929982701c47555c6f1512941d4a112a4b81cc4b8b321a3a89532cb5)))
(br 175
(k 9 28 0x494b928a5943bb8a809211061c43b8b92c24cc9d9572a2234408b314e72818b71481294288931662fcb8951262262458711726c84595a1451ca4088d0ce608558ad2ae434305272665444ba2a1842b43484c9b22e46d0670a6594388972023c88f8b925e38aa483f0a5364ab8670e55945686d11e1443084b88b2ca21c47957126408a71825d8598c887293e2948b2de54423452c49c9f3949592e1ca52c670d907f395631310d9294499a62ba4f46108b9b2544b09310d24ac69a2a0e52e412e6994a2ac538a59328688b95d24a4ec3787f2da4c4938a6a1a998294e52eda11a111f24e58ce508114a9989387922e4686132c34c2961d4b78ad12a1dc8b9a61bc36965714938610c288b12a36492b8a23ca88610da5d915166304a29420ee47c988938ab93b2c6064a889d87a3b96504b9163951f07f34ca51590d26583aa2a284394ac976184b511f0d34aca7853ce528a4f48a96d0e5615af2ce1ca598a78d330a41c95a1a25e998aba4e0bb4ac4b93328a52c5995d11f4349394322c514a492b30e4ccab96d24ee48a792758426653d2b28449c49d3332d6b)
(br 165
(k 9 27 0xbfa4e484b393323634c558971766bcb084a8ee604eb96f34e0b722c99899ace6dc6989709f13625da328669c4855b0b76054f15118220d6503faae2843049f2cc1a46997e0a4a9e3f85b8d32fe1f44d52727c8d88d92a116a181e46993e1f893b2229e29493b4e14353c9389b67c2f822c9f2ae4784c97e6c82cc8b0b31b224c3647f2362ec4a96b2860b354440824cb33049d92111e2ce5d90136e9a8d353c29e484771a61acad9655742f99f0b32fc55aee077236234d592717634d494bc58c5a8952e256ca896f47c2e456c5991f2342cd5914f1f4b383b97632a534aca4e0a24a87513b0ee47c498b32ca52826c83292304598950712ecb508096a25c9d8672650d0b085b9022ac194b93641761e410d21524a509f2d43644d15a0e634cb38bb15713c6c8230a620c77016e45a4e6dd490ce5ac4b9932b650da303b9b229c39856cd923c358ab07e67c25d675dc15c4f822c9f2dc254b515a2ac5383b9762d84b8364c2a9e3b9660808ee0672dca297712e404ac82ba365ad49286a788359468c5986d0ae264999452ee2ec930a79b209753c4d8ad16a4f85d93338613c699631dc2cd775bc2b45f0bb8b71662b4158a707e14c8d9831a6a785ba4e24c2fa7616a24a4b84ba8a56446cc12c64ec938419a62ecada5e27a29414cbb09f49c8d8970614832dc8b2ae29ead9431276cc25c93ad615b7154547ce50532de4f4ad84d45291e2dc69a9e1a62b52f0609022cc670c116c29e3f8d330e4049e8ee394a1897a661b24982dd5b28646c53ce51a61ac2f8ad92623c8b0d325e5f85083b8ea26a2dc9996f1ca20cac8610a11dc4a8d25a8a78c08a5524dd9a73265342d5432b64f4c38e547d17)
(k 8 21 0x2d62aea78e515a254ca84356524a55c58cd90a495a7292624246c6f0e51b25ac990c11769d83b96a21a1b24aada29a93895a621caa28750ae4bc4c88d862124a893314e514e51a624e9d8a10d324c394b30973644bd2b037ade15c4a9511b24ac8685f20e13636425c951569784bc2724c49ca12ec266b783a9652d449a2e5284ac9504a9763044c9ca434304c386f1325a84791667c55d7f14949c49c498d927c34c20c6f1fc514b316525623cad94f35e8b8478d306f41c9895725e99822cd32fcb7)))))
(br 154
(br 82
(k 9 21 0x44c5c89b13e4aca590325c3fa0225c319310b610c33880a8a6c86c9161722484888b8b9364abac211e9d83386c893a0244c23d1723e4ece51695942769391628aa588f92527645c3a89140c49d3d0972e48116f0b92027285ca2e5f4248a893e2cc4596a22e2d420c8112a27c5148b12718c264971261c49e84f9611d41c4b908f534650752264c4a29632fe4ec508bf2ba15c5391f01dc8f22cd92ac1a4254409b24ec22ca11262e455d032961729282849523c4f4558752822c2a8a422065bcb534c52c6988fa0632c24527069584498a72ca8681fd270e552c1e85aa8213123c8b20e1162f8a5a5e1ca8f88f9a62965389eaba26211e5a99723e2b4538e540c40cbf1212c2394218a7292504838bf25e5144c52725d1b14d14d20286a36434bd93d1b24acab0771bcb28b529e14347c8da761023389791f29e9084094908126ce512123641cb486716e15cb08b9059434499160ea18c8f9951fc0fe409491162542ad3b20e25e4acc38be4358312f32e44ca18e52ce09c4593d306276a794d52c2843895724a46c9088b16153c8689350429e9d94d0ea4848f8b940cbb)
(br 58
(k 8 26 0x23c1a49110245c2acad34c9889885bcad16f2844091e29d610e2234498b32444c46f25e1942b45b23e608508ab364206489315440871a50316e26c468711b22ec23c810ad5645f8ce1315848191f0e21a47f0c122c23c5089b0ca1dc8f8bf11a22c6c8509764b82ac4b88b0fe6c93216f2644103b89b29e5f4b092524e2dc8f8bb364e508b8608d2508509261826c86f12e41c5f8831362ac5b8b30d32b44588115427c478978bb22a558fa0ee13c4c90317e26c838ad1562845b82445091e27cbe93d45c3184fb0e0ee5991f11627a3496a1822065a96f08f49458cbf25e122a490709396a4ed3109717e4f44c8a747c1a45d92a1362acd907d0de2de26c838ab22e4888125e2cca146d712024bc8f91513e4cc3e92717e2dc248bb12616a0babf9220fa2c8610912042451b1495044684c9992921f48a8911a46989514e5850d)
(br 64
(k 9 29 0xb295913e2ac9e9250a795a18c2b4871224344188f9565d813b2b45385a5d8e52ac399590ee24c8b9221fc40c6310627a4f88734c34c9894524e4bc5593b056a762acbb19647c59a3615a2ec3907f16124c8f87293e2ac40c8f0e220c4d85d1664584892113e3e85d94b5342c24c4912d213c9386d2340ba11e5393d24a5c89e93e26c29c4784511a2cc4d8931b45cc9111b5144ed310a71f459453d3d28a47c1acb916632823d0328a1fc5994918c4c4cb029534c10e506129a5c877166292558cb1264b8b088b893a6657427d212969e9410c15143e85ca62da85a49889f34ca093203492725e614a191f0c224c9287d29c4f4b71665c89b282514550ab3521fc4792a0bb4f4a11030c114b29e568818de22d3b16e2cc3049f0fe1822de4354b242584bea2e0fa5085dad20c145d2f0a79822445c90e0bb284ab0bb1824ba2a29a24e598b70de1dc4193323634c4588f09a1544d86502d2ec4b8598c62c24382289f116154ab04f89728619cd083d22a1cdcd0c246c4588f1760aa4d8ab0826c4aead2042244951272061844787f0c625c4d89535246955117504244991426c85c5452b25843f9310c224501)
(k 8 27 0x9f22cd311e62c2d86d2de5c80da5c98212465a065041c8458438d927c2b4819410e23b96126618c730ce25434c610ad122504308d912a5347f0a59725044a86b20e868569360b93651b091116184ab07f2cc27c818bf0ee2cc5650d2362842688b49c2cc1fcc125c0728693111f34d0108f0b3304e50a7a625241728192222e1fc6115147c5bd3b0d216a4b8c588f24c4c54506132a1f4174545730ae02a4792228acc88b9272b2a59b12367285a85c8610e2a89275a42e455c8b848aa28195d07123c9e8aaa362364c4a8a961720392362696a1724b8b75bd710b51caa08399312ac5bc98a0228254448a1a2844bc869570e529655872a4e20c2cc9b14f11422c8f23e0ee6982292521a2cc9f14b14534cb71451fc4346d0b79562fc8fa3609f2ac9508b284d926446c2b49d87291b24a4ca062364a872a8a4844f84b95626c5990d182538bb))))
(br 82
(br 178
(k 8 24 0x8b88b17640459819ca7102b48a791625d41302102929990f22442cca11411fd1b1414ac4f56103fa2e46ca799130227a958972de40caca664ac8122e5e41fd490221ac4989f16640c9795916a1c41c9912e449446d035444ac99a9a25ea282cd2544c25640cac9491225cc3a94d2be2ad3d22e1c4a890147c1725a4850b4a2e524e504a2664b848a4a23e0e55049da5681872872a768d88f94d2e644cb49451074ac47c3913b25646c99a9e2e4bb0850a49ca57c5b8d35a42158b3426652f11669423e4bca787f22e25c914050d04128622c2ae42a761fc504bb1ca4bc4b9071574ac4889292b5442cd5d28a24a89961266534d9)
(k 9 33 0x52c9d9b12ba6441d4808995cc89a1a28465847aae21a4ed0310d52c8b8a59734bc4bd590604912a286ac2172c6880a9249d4d01d54d2a2868a1312bc94307212e17232c4c91f2762cc9599b30e2845da4e5748194b4f45441a64893309247ca8ab22b2c492b142a28202a29221e44c8b50ea2cc8b88f172328c08a2aa29288694d242b4832297a1a0e5435270a4a5e584c088b1a640c9dab21694bc5b8cb20e22d1f10a16a508c4a561e45c86507250c929455f427c40cb09725153104584052125c5095d1961ca9ea9a0ea1c85d8ae10d1d41c88527a698728d6202a293124a29c22d171665584948b90129aac91f256292a289894d2e4509b213b4f43f957292284ae90310d1562063a8912ba2e4bb28a04f56128a939ca34c24ab21a61c890afa36458c5d83912e435251454c4812361951d4484a111613b484ae98313d204af84a956434bb04a544a28258bb0551dc4686b1911fca193104a3888d90d4045249902ca3629ea287f286234ca95d0c65fcaf91325e1024f8ab2c26c88196608f46c459332c2434ca895242405170313620ae2dca392f12e9086f13e27a4789092f2565d4ae94d2ae23c7113d2564cc990868e2a888da4e236808459b22064ec9392120222c6ca2e25e12146c8b86b13e23c46d2f4f44352b20236423d2720455c0c5012d2b086c897a9ea29ca17e1360e242897132868388fe22c1c55127a50c434cb2ae059434af92f2ec168a18992ac43481b221ca4341c8d30868e28189f1164c49e94923c3281a51b292124be90d57423ca12d541))
(k 9 33 0x27d0d08211b1091d53d20e5f4b793132a13d2aa8b93117611a2eca196f17e4251b25e10272840c8b902604acaca568408e52ac898424204ab2b4a78bf4ac2352512f08d0ca6a4ca9812d25452b24e3942c86091e4949f08108d1a50d08b9272ae44c5685509e6547292508146c9d8378ce1749798222cb350426c5048d22a6c8308a711a1d47d08d1c43c8498958e52364bc2d8932b244c46d2508d4345349f0b33648a90247c97093a1a4bc9116a0202a0a2e184b50965ac409514cc3c94d2264ac8f84048494d1024ad6f23e2cc42a4e156204958790ac8ba4aca387f394a892212b1594948395653c8f85652716a8687f14140c2d49591f2fc9706924e2045649122c2062ad2522e4ac9791f34c25c394734f46c49783b8ba0e4598d9206494c087d27629e40a3629c5242054120647cad06c92725e29caf96736a44c4f8d328e4ad412b22ad31081a1a564699264c809712253469892a12ac92b26224a405411316541ca698fa1664a8a090a46cd90959b2a88808c229c36427a064f4991763044ec6c909202534a493d22a47d652faa285589504bcd912546c8111b2064f4ca8ea1b24786914534c34c5550945c04090aa49432aa23c569130ee15d0912a4044599528a0e6928bb0c2558204851164684248f2d4594c15043691528443427659cc5925116134b294b564b4872971394a294b1166b49391329a0e4a491f2caac90224e84991072969495511254c42d472a5629a212a8ade1ca8691b1424c8a68d2184608d9176454be97228e2142a9250ee1844994d16e31abe860a4e0d41d49509568410a9e9ca43521)))))
(br 117
(br 131
(br 134
(k 8 23 0x5954914e4f89722a286c08570c22c4284bb1435c4574932b6244a2a82534a199f11617ca898727e25ca789f8974a4bf8b717e998ac94951c24d6911726a2ec4f8cd2d2564a8945286aa82949aaca6045894f2be8d8525632e2554499472e64cc295414842c42ed2926a9384d44d51b24e234afaaa504408a50af93f22a5648f58c46ca793351c504b709aa2a4f89a97627e0e4db9710ee24cbf94f0de1422945fc691321c4254c124e1829f93e2e62e23796e1769aa529d8284cd1735343a8610e6214608529765d45885da6a2a24b827d3b57c4fd6f23626a2a29da8a0b5285491472a2b48545730934d49108532a5752114929a484a28b149d1f)
(k 9 32 0x2c45285a95a3344896117604b5cd512345696b2ce264528ee294668ad1263369daae5ecba9511224f88f9513244a4b90b915109f4ecc597729a5ad292f263cb395b6a45f8aba8e2ce8f90223e5298719a2eca885d0cd2643054711f5bc309610692c453cb988f22c51cbf5142c24f8750c223c608ad16224447d6f29a2fc5c8c949c27c3c8c14bc2a2574b094914e4f8b928a58c628611625bca3a7e08b4a5330c10ea5e45d96f192184589615a45251b1352762ad3d08d8b11269aaaa57c4d5410811164bc218c106a14a4a84d2d2554488b91561d4a10b899a428a69330b19872544896f15a5cc58c5d8971464f8c5a8e8f85d97223e648b992627e2e57514d17327e8f94711f2ac4bcb3b0e3b8b1a3626650d611294f42b44f8a511f4048b0b8845aa25dca3a3e584b196d2664fd9d06097d4d4499632da53c4d56f2c246ccead22661169493d1925a4b8b0225262824c9f89f29e50cd0855a0260c939614d58f02ed3d4a44a850ac227aca93f2d24289aaaa13e24d41049951294ba8c910a14ab18948c91d4568bea822eaa39692aaa4a4209f5245089a98749c9e89a92646c1dd3313522c53d6525e2fa9d848ab219a55c568a12544c894962555150b92ba584a48a494711f5cd6f2ca17711647a662deb188f96f1625088fa7e2e64d4cd12123e428ae96327e53cac9411215257d1352428d8998a52fa46cac899162594b991f6045549e98f12a5fc47d4f11f27c5346497258c4d51b08327a9f89ea92306afaae23627ab094928247c97a761355cc5cd4f27657c97a2a12e2ac3c8d319a304ca96526a294c684b8ee254bf85090e2d4538b70ae8a52d42b8418e6214499591720e6608ab11f334334ae93f29c1d4970c13249f4a517))
(br 95
(k 9 22 0x24e23ca59432ce2963a8ab31e59429451cb88a8927404a1a3e29294961434122b890d28e8f91b2d45687f0a89321c4cd18a14747c5c91b2125149e929294b0a7e1324c485052aca2924fa8211e43429c3f972604a08c51b42944f88b07f25c8a9270ea2b4a086119a468938559291d52f0ab07543447d2910d3348a8852825c449c8b2aa2e2568c548447c4f8b928646c2b89716e514b292f12f51cc913f07714a27e64893a0228a6296112f0de2d44396526a8d8504852ac4052908d8ee4246287e16a264ad13f2dd490e227e4696612228e9a9620d60cd434116479312d41954518a9386292e21a468490a290d49c9e9712c44c57712e574b49212be52d0d28a4f44f8b596261c1629aa4e8f813221c908b159c3388d23d2f0993242ee0ba3f8a51dc4b83fabe15a5889f2e4246588c921a455610c920256caf85c92e2cc4f9872c2434aa94126619c5714d10d29a9389f83147c27d452c221c3c94e2c6166338b116708c459730ae5fc4f8a72ad03)
(br 139
(k 9 31 0x49ae61cc6496127c0ea0d26096122a4fc9f16f245a314b0bc2b8851160ecad8530c925c1d448aaa1fc2d4b90c22965d44b95f2c24342b861206728a4903126254528853141229e9622c25685fd2929e408c52d21fc309032c2504e522a234558b2a364244a4b094927e46d2110614a4885c96158c58c2e4e528e8689eaaa14953c991292c453c9093d4ec1caa08a7a1a30451c81122554c79591292e453c8f30a282a584090628220c314e50821fc9098f1224ed730e52ad2511b14949cad26613e2965f45897213e8688328e5544a5212d250434cad15729eb08a5b2610255855a7e46d3510905c85ba66bfa7a63ca692107727a49c668970fe5542da6a172634aa96328e69c628993164ec2d94124ea785948f2b25f55f17f12753d0d13546c1429e9032c56729c1fcb38488c10772645892911a24c8f07527a2f8aa9494bc4bc87048a7a4957f14a2dc4a49e84a99a2e4b088511a252528b3b0e4344f53f1554249f0aa91e46c9785f10e2945b8a610a24c07d4f19412648848a062845552f0914fcbf8b70caad83148d8428aa2c45098726a1223f83faea4b82928d88f53c3c84b88e49897a064ec2ac3592f0cd53c9f27e10a40c9d91612627cc132427c6089116246c8495a598529352d227a729632fe14a848c5a7e52c4d57d0ad48423c398632c6298a6b4e1b315d4d4d097d2fe58c9f9ca284a4a524ec4a41625c97d0ea28455ae2978a78a7ae652cbe85530e51c3c8ab08e64823d4f30ab7829e53a968685692921c12e528b90649423593509724425e3ba42126608c2a1a13d23d7328e11e2de2385727ea78c29731fc23ca710926a568328e52de1dcc896312251cbe92f27e5a49a8b9ae26144d4ad0b94255707727a55c564ad28e324ab27d1f)
(br 143
(k 9 27 0x2ca534ab9270da2ac21aa689fa9e5cc908ee23698840a4a28a0a67282ad8b3325141d4f42c4ad17113f206588a8972172a787292212a2ad310755242e53d03b9569089e8e546c2b4be9bd30e644489430ba53c2aca5332304909234042a2a78b118286a6a18a1465884fcafa1a4893d2620ee5c853ca8a1a4c4b9afa29e608a295a425591451570b19872b2595b702e4ed73142544d397f0e546c8696b2621ca9f8a31dc2053d10d0a655cb1a961351dd232be9481dd290771012423157d15f4f45956921249453d350ccaceb989f95a72858b1e26a81959073206559231044d46088f0a4aae25c4992734e52c18d7d2765c84ca020972e4bb08f29c24264abe21c2441dc9953414d544569834d44793f34e604928be8a257c404ac95d4245f5211225285c4b931a4245cd0129657cd389ea9a0ca46840464a8abe8405451424fca518b484810ea14b2c63b92314e0c11ad3d0a750c1780fc7720c28d2102e4571769a88094e204c093b2620ee2d57113550c55c2b14211e908c385e5fd7312724220ccb95d57c49c4295f30258cae8938a5394a8860a423244f49317d65c3fb0a08b17c28c1c52f2963b92e16a4f4ac90e948a89630be4a44986b0afa4e72835a8e086438830418ca4587292e1ca21d4307734c0ca9498229d0d06b29e5fc23d3528aab8830b62e47706e29e2399330a0a51dc932d61caa182b1494bc1ca0fc939731dc2f92e0d61729785f61c53c938fe0772ae4bc752feb3848c7712e614608c917215c4994328c48cc290e2ea25c5284ba520ac9d95f08f49ca18c110e424bb0669270ea59d3521256ade15a0311a6c58ee2ce1789e87611a40c9488e26ab98568608ad55cbf94e2e62145088b11a2b48f0a14341f4c905b1062d41d84f0ae4044b82f19223c2188b12243499083292304af8c915715c4c89112e23c652ac9f)
(k 8 26 0x1fc32a2aea691e5845c94503a8909424cc5993f23d2908f314588348fe0d24c83353c4386688b2b69d86b0b627a3048112a2e45298d07e63cad890a02b09150b911e9a8751322824f54527e2064fd310bf95b26a304988772cd291454948d8c797f434a487713e2dc5196b19a30417a521730bd8332a1410bd5f0bb129404a11620ee0ed4d080a522e48d8e54f41d4394428bb24261c608c08d2435291222c468d4d0852643f93f14c46c9aaaa1554d45c94540c57d5b15f2b54f29c52c11e728b926259c90834d2917f2cc34cb92d2a48a48a162c2cd3b53c2d8479451723b93f2de1ad2f0a7a92484439570ada9a55c9194110e14d032764fc57c9dae6a3943)))))
(br 129
(br 95
(k 9 26 0x19c599871a611e22a698490ce1d41b46ca1a122559621668084c93e2ce8d8a707f2b429a6c8f22822444f8ad14e4288d88f31434e9586511e27ca50490318b310a61c6724627c43859a365583a84c94a4850d0f213e1dc6533416323c4b94d1263b88730e2cc5689f0f212e9a97717234cb514114a544a492f2e22b49e8a0a622e4cb959141177544cb848a8a5c45693d48c4f8668a31725384f94514d4353505d0994549ab0e0a513c8691e08d34e59c58a620a71569a951292488a52be48c86891a9e5951b08d962594989492aa564a0ada9f8489350a748c4fd150e22c453d210f25441e50110a0fe9288b05725c5c895a926482e44fcbb96a69cb3866a8a0975c4a592b28c9919619a468122a8a1a32c809621352c4808cd0872b4b28571468d824a434a31dc3a8cb25e2c44f91b324122588571964045184c93e4849e93119a3154d01957725659cd396b30e0ec1fd6310d4bc484cd0a315c59d1b1dc6989f2940b5264771625a4a89210ae1b43194511a36451898a0225c9a91e064ace3b83b93f5dc8d8cb11e2c44889f2ac324628a50d358c3251b1592c45694d0b918c8088d95653a3e2be27c33ac69196a1a4b4a1a16a5192b3024f4908852825f4568518b528257d1b048901236504568712563b8b30c61a43c94a29c46cc510d1244acaa88d15a5f4af97218ab081d50d2d24c4a092129a124cd0a68ca2e42488711e3648da8a0ca2c253ca288b19a9a8630e2684c081f10d0ec2488da82494428972422e46299215a4f4b494111625c809610b546ca28b92c5270489332966d4d38a52e4be8752362aaa088f95a16a90852c912425343a8cb2664957713d23e66852ada23625c9093540446d2712f23e6486c93d58517)
(br 139
(k 9 26 0x3f95623c5c8e5564b689314a51c4fcb084f4b111a24ce514a5f4a69410ce1d4a38b098b2822d452a924054f0aa95762c2cc72ac2314cb0394809252aa2cd4f126a093546c157564a59212e51f0ac9661824d8ab2665b45287f27e1dc5c91f32414f172a493d3169a8cd27e4bc4f49f8a4a6a172a78530c55342e49b0c129a5997d564534a51472c65fd150b960405aa9e2cd6f4d5012da11e53c5ca4219a6485646704f53ca393f50416f4d49097f23e558c932c172325730b632d271351b2314459631362ac648a797239469ac24f85c90127a5ecbf98b0b69d87291f15a5b49f89e8b1a6a27a27a72ab226a9f97213d4d55d20245429e69a4228eda85ca661cad38be88f1ca9d84042357d4d49993f1691a625c9f93352464ac20ad1a64ccd799f29232cb09562c26089f08153c9fa8218211e404be95515a58c628c9584a494d27e2144f99b49c4fc9e93b2e2504808c13342e49e8c115947d4b0728ad504809263245c89153c5996727623c529a119651cbb82c53b5b4504598cb2c656c8aaca282668a0a4e1620d353d3d4bc9f93546ca7)
(br 176
(k 6 16 0x24280b0651c9994d23658cb58435351022c52318aa78c1a7a1822b4629451722046493e0c12c464933133169534c19af0fe3348d8b909b2ed355fc9d93f)
(k 9 33 0x27a5890d2024c41ca6554f4d453c809552cea287514f26a56cc09211822b44bd4932456c5696328e4c4aaa7e15a4d53b0a7a1a56d4d17327c53cadafe09aa02a787915a4fcb993d26259c53d4548c534a29962921b2558c929657cb982b8a24942985587e18c1b86288125c9883ea9a1561acac94f12e2847507523c1bc35a4e1729e89a98512b2e4194cd10d324b993d0872b48d0b90b93163646690155c95855cab5142e54f0d925c5a52715a4c85095727a21a4f54715a5ac0ea2b81730e17c531872ae4b862a5e0c616cb92944bc7296f06251458d2727e21cb8826221ab24c85a93f2e22b4d388d29a2853d1312ac29aab8ad34c315211271e41fc6c8cd1a6404498b51762943a85d8d31465586994724e28c55a1a9a856492972484a28a1125314808ab3247704ba56564c28d91421fc298c50815144acc908f10e3054f32c182b29472924849393f26221c0ee2ecab21a9a8728c12c44bc5dc5596362d4516b11a2c49aa9a60c5155b1592eea294703e534564ab39eb19811595742ad8534e66cba95b2a21634d45d96d0ae1d46481dcab564a68c890269c4f47312f53c2b2398a6ab864c50a8a80855d6329e51d2124e19314d310815fcb5ae61595142d272892aae21c3a8a62e46090132228c3e89323c1029a8c92b43165c94512a55c5142e4d31dc5154f15a29a3349313f28c4c5a71821851dd0d07725e23cab8fa29e80a4621a2b29293f262a581dd352625449383b8a6a8ac29c71716c429aa2b365944355910a122438750bb102558a7a7e21a6485cd4d1761d4a593f30655c4391e1621a4648812b42c4b29211922a29a9262a234c410698cd4d4b283f1e42ac53d592425cafa53a3e18b5c4b297d13561447d5b32e32456c9b09aad21dccb195163192b89a72964854f0ad2ac4d55527627a91a3619a202c193d07291b53d95292304a6a820c3931654d794529aa793d1722642657327648cb3))))
(br 101
(br 139
(k 9 28 0x364adabe61c598bd9b24ed612661cc6683f0432661cc58a1a3393f12a26c0f4538b62be4386696e0488a11a4278ce674428c12b626c4388f12a2c56f106938ab050509394938cd15f14a204a3a9e11d1b15f17c1ccb523e0ee14a5397e1822fa1429491f22a494d90509b23349113f5a4418a705394aa389a93f44c252aba561b2848408cd04fac25293d2529386109485599a4098a2528d828e2c2959b223c808cd27a40929125252484c521a2028d8610c125253a822ae4cc8f847a024a44292522a14a2526693e14a8689a8a546c4189e92717e47c8691b202314af8ab94a488a4941424282334b787324a47c812524352b14125223c4a4c1136508ea26a2ac4f8c521aaa8ac8810c247cc091515613c2c90d0d227c2e8531361f4c908f15f29e5f4c39412d25748492105f50c498ac94f4fca50910fc4a49f0412d25743990924224c3093f2dc55d2b24a14a8684fd352de494959210c25b48d89f2ac504584913142424aca52544941d453ab2484938570821a44192b12a608a7a3e13f2948f9090ca254868c144ce512902b0772441c91b0d224c848490b21564a4c1266454a48ea122598498c2284628952d497)
(k 9 34 0xc94343a87f048a1a668b51621628a84f9561626c91b0c6729020c69087d0d231423ca529c4696f0479ca4a8830970fc3b8a10b60948ea608c510616c9f16211e12e949b209523c8503a9825344a8510c62142b8b11b23f84ba562520feaf8851423650d0a121c27e20c4d90d2b24088693f4a4cd03f9ca5a88683a922234a08791921226c97e08723ca2800ca716a2950d08115ca0801962254959460fe294728a78a79ca4b86d2ea254648b99222c423cb50b763c63ca30a52fc2dd870971732923645897e246c792943429a53c809450c6b084fa5221cc390d30416ea699d22653cc78a314e5d53f4d44345a8a696e364728c912928c608ca12e2945a82b98f16e21c1dd0d29c238479060fc730c103aabe15ca38b325c4883f32a364508cd16a28c5883aa1a144318950e52aa20c408b331e4fc2ba6a28257c5190e69d1b17311e3344d92b1b22d4418a34ed2705b84a8959023153f0da284970c613c5185f824425ca54fcb189307f364628a15f4478c127c0c25b94748c0bf2569388f21250ca89970ea5dcb38c90ae518971ca53c508b5162af827cb495f49c43b0e1462925f94e12753cc284f92eab82952727e2dc31a7a17e4f4958304972ae276395270fe29c57ca127c284b70959632ae5c4508c110e4f8a7254254b151410e55c5396f27c8485a44b9312fa4249f21a20d3f0c62fcab0b70cd16a18c488b114625447851ac6be93d1561947312117e20c498851b2334628a50e54a45a8ab0ca57c5889546d1f))
(br 131
(k 9 31 0x73cc3a8a67c952ae4cca39652c250447c9785d2ca28c4c92e16e50414a9492a25caa9694fc4fd8b172172af88f95611f4a4a69692aa55c999475dc5058108b44c61c2b68097151411ea7aa28f8809565acb09412d239608f5bc1dd292d6505b72f663d5705cd570d65ec418a54a4c79414cc2954911f46caa88da8e5fc4a53f11f2d251d2f1232b2438a294f173525150a4a3e5a43789910e12c51a5611e8992a12eb2a6a13f25c9a9414f419a46850849aae6548aa5211a5851314f5cc3158f0c7a662c69f94128e4ac5591329429e5c4a086d33a5449f92b19a94a5e29e5f4668ab30225cc98772ae51c9598b27a4fcb491b47c045ae694847a3e244bd98f27e51ca0a9e0bb204b925e5f48d8ab4d521091880891514be9614ac4d4b12821744687519a5b4ac88f2fc2e6554af97d25eac92122612ea79630aaa6a4ad6105f45422c5687e15525658c979210832e4428be4388085893522a364429022dc1f91f25429e9a9552be1729092b0834bc8f89e3262de0aba9e9aa3e808cd22a2fa9f8a4ac612e9e93304995a2552f03f22c584a798112ea08a49411165ec9793f21c21d2b4a4334265632fc57ca094712220c998bf26a8da2e15126659448aaa29490929159524294244811162c46c91f2921dc43848a9e1068a84597eb18cd058922a288f858a8a45c9496922a12299a6a0b9a3e16299a9e514539552d20ee91897ad6246b1853a820a11d42b9591562525c85d23c43853d3346cbb0b1a5e47ca892122a62c6c8bf16e25c6694f28a129364b126a9f858cb1135594af8d90b16044284b94a4844684597e1d4505294ad0d)
(br 139
(br 141
(k 6 14 0xb38285412765954713f14abe897b6652cd194ea783953d2921c52945257d17e2ac5095a494d0a5220c84935)
(k 9 24 0x2ca84aae4844fc9128e5c9a728223e55d131820a65585252b5841628684d5575844c8ce18225623e4bcab4d4276ab8672942ac5a8a50a6a094f09f9615048691f26a898a0862a264c93e07747c12e14947c5f53cbb8a4ab2be95f2664f44f56d296017d6327c3f9772568f8b129e978e5a8214927c674a4365132c6299092b2214b389aaae45452d250752c2454398d94ec2b4b0a82252a48898772e41dc931135fc9e88b64c0be14255a262143b8b51324a44990e1ac2e49086b0ca494978d914f09f14120c2787f204b985c8d6102978970b944d2b0d94fc25e9594f2924549fa1a2d2434b795d20258c58d3514749490a3e2c20e54351f52c1fc2265ca6a22cac83f850a56528528ca13e25c8a9821424547719a14a5a8184692544ac5c95abe8a78b1a962b43092112b39453cc59252caca8b8ab215a58895b022cab696127a2dea081d92b2b2584d78b127a5056714161c256b19412c2434b693527a53c90897292b988f99a2e653ca0a024cd292dc4a42ca9a820462aae2961fd011575248aa52a48b70c65a4498a122a22a2f972122395250a4925504ae9552ea5a44a52122ad3a9e0d2c98ab95657ca39330caa9e2c49a94d3461ac418b8a7a2443948a972254aaa5e0b1ace4cc8a95f24ac58b907e4bc358832e6bf85254f1564f4b99334ec22aa494b4fc524b293b2964d49f9932fe4cd0d14717325e5c9a72fa64c4fd632763025b852a96172588c593d14c58c60455ca7ac65c4db8975cccd8b1abe2c6c99490b74fc2b4b88e55f4564570a7aae52d014a462c4f4c594f55c6089520227cd393b25e14cbead23162fa56884ae6bf89f89f8ee86a3e53822a64c7727e1c4b912e2944889f10a3342dd0d10d5dc07e95afe2e227e8692122a2e442894a96a7847c428b514a0da48a1a2b42c4b9242978528ae424bf))
(br 143
(br 91
(k 9 32 0x27a0a312f2ee4f5570ee2ba1ea562bab1a520a29f96903ba565fcb894727e404535692124082a8c217d14a4f97613e05d27c830be1ac4a4a70991f427c750ad142368948aea564248109f5a413ebea7e116468e614a4c428901302204b48bb23c25cb909aa5213e9d93f28e2facd969022d9558ca397529492a4208d4d49e8aba52404a3ab20ee2e49f98112e5884a45a8a50ea2644793d2c62ec4a4171462fc9f172484a3a920b292f58c4c89095a5c4989570da9497516251ca292552c2ae4fc98a5612b544ab93f17e4f5350bb23cbc83ea4a302309092962e5230a78b14d49928e60cb90aa5b4c0853d354ecbe8b50d21e44d4a524a52c1734d4a392f27e48c5d95d2fa2b49d96252d7130a1f4b28a6a1214d4245a8ad0c22888d0ea5243264c9470a21f43a88d2922d4919692768092102514627c4b8ae83b162a28b794a15a288588c213228a5888d54420c56a42162204931571262e6a792329a1d45189713e8082a8692d42c43a8930c24843698116a2ecd288b29653c2b59f3264fc519254ec55c9a93d2924fcb884c9622941cd4b0f228c514972425c85d8a2a0253a52728142334958d20d2468b7a6212c3789f1260c2394812b21061e8728ea06a39451923086528308cd2642faa29590ea294654a452427e47aba14a4b847a46202589470419630ea24d2907523cbb19a0de1fc479232924843a902176b4a6a4249504ed4b1812a2b99775bc4ac370fe14f52d3f12f48c4a56d26a162a28be8a6a964b846ad244c2c55908315d4ac2094a2764fca894b3342965752914b27625691993116588cd0a72942956904b30452d212ed0d)
(k 9 32 0x5aa1a26a08f2b4c094b1ca5b5290531761423344d4b54a42d52b0125292a2ab8790b6264ad04c8865f859d2b2b248ccb93127657c9f9872961fcdd95609311e94b4e09923d7f0811292640fa42956404a31350fc77094a56394a525e15929aa28aea6a2ec6087551c4042ceb193b29e948c525e295210509b23348d03691e3350d1955f4729012425b4988408a5254aca521cc3e93f12f5a417d0d0a528c295831a352c65d730811954a4831222b2608254772ac295130c114a468979712fc1749a93214d294468a59492643aa8e4b93e132434529475dc12627c5690131e51c2e951122234e52464bc849311294849281b42e9026544797f2d218451897122252608b90b919315a4c9ca2343a89499a122404ab03b46d350ab182394250930a1156514a8b0a28e2a2949811ca4c49087f27ca504d5452363b83b9ca3e8ab973376404989492965f45148f25eac84a49a88513ea792528a2e43e89334e59cac8c11ca2950d10d1725f84852901e8ad1ccc787530e2e6b48492ea244529494d44d4a292f2924fca784fa5226a568930695657d13512e0ec3e94d0ea28c4c89310a202508c1053314849021c340498a36252252a29ca2368692a53818c9797315a4ec309692461ccc083990d34e5fc5cb1e1cab383988252c928b897e29e59d3d29c23628c5c8ad1562ea3987d0731749f92311b28a86856ab22365f94e0ea9e8bb1dc53d311164acb1))
(k 8 21 0x9da1a25217650894926226868588434832ec1d8cd0c21bc438934ec24cb94ac1b499a9e09e94849aae26aa293353cbf8610fe142b38831214ec5c93f23c2d84a47286153c409670824c4588b927e194959b230a4c42827288d0c24c53b2aa28a8689da7e142a8957197524bf88697251c84ade2ca2e45bd490e6434c99151b252c478d604a49912e4585711e2953f1510948a527a455654fc5b825648d3f1224c9b24049f04c8ad2b2674c78a54fcb912f25222cb104892f3653508b48413e2dc6d24c24c6c94551c4fd1b2fc1490534345c93d4bc2aa3995728ecb8568bf20cb996e18c3598b2fe3944d4868b927a394cb97f2361ac4189112e4987710a5381ca17358c989594a4868a382791ea78bf2dc3945b12917e51c4a9b212a898948a0a1a25cab88f226b78ab236978850c622d5b))))))))
(br 100
(br 117
(br 107
(br 129
(k 7 22 0x5984c8933726046507f53ca3aa25cc49cbf3025c9530992742fd012c228e9085ca76242af88098d13a5948109d16650850d3328255ca289915147c9b95a12e53c4ed371122fc4e95f454204c10af8c25845ac9a8674544481f93a54c8fa2e0b32048b93606b27c2cc9b1262b44289d0b322c1d45c86725c73)
(k 9 30 0x3693b0ee11ab2a521cca194522646c9384d12e29e5c8514930379265c93b54c9783793e30a404a52cc8f87d0b92fc294ab13d22a5688a8cd12e1fc890612a222c7b89f2842b45c48d92927615c2b4ab13e4d44989a9824941749289308a2ac4f9352e4b30a790a5287d5240ee1565095d099a5e4989f2ccaf84faa647c3785998213e5f87d2444bc2853728a2e44790106346c0be3090215c4487d226b389d025c4047f5cd331335241e49f097102a08a48bf0fe2763b8cd49422a1bc2a89f2044899517e2945c95510a4e8928ab0c61b43f89296e2b45f88a2e61bcc109d282292378c10fe13b1bc9f2be13ea78378a22763184e94a266368751a42fa5a460a4a8f89286f0a78ea2667b92f2762444bd252cc4f8b7182294a10750812444b91f1352e45f95f10a294608fa34253c508aeabe2bab48a1a663124f4851511d432a46ca550413c93aea2528a89487b8974cc429432ba46c8fa920a13dc9aaaa23e2144d4f713a404289130ea4557d13309d47caa97d4948b484065116498ad17e27c244458ee28246c328f7214b31121fc22d1f11f3344e9320d227c4785b14246c5ec4f86f0a653ca991317b34e27cab116292478c09122fa27cb91211942849084fa92aa8398a113e49cc29592364dc948b908f455731150be1fc8989f2b49d2c21422e4a50ab47c09e4489d2921564f87322a1ac3f87d1262e48508a93a2ac528ad09d1fc1788514b23c2789f0c64d81cc7511a0fcae85524a264b08850da1dc4546b1422943f85592648845845a9261c2a91b2de26c9791f4d41bc2e4175372524d48d97524a1cc7f06f2149d86b13e4bcb303b9564a4368528ea2764594f0fe22419c1b53b2dc5cc9b0baa9e5bc3992f13e598b48f22768d99a2760aa569492522744ed250ca6045091f30517))
(br 95
(k 9 26 0x4a53f11b4dc4bc184629152ca4bc528910ea429372e226410a53d29085504908ab2cc29e908b61668da9248c2522e48b28e4bcbe8458c54fc9b92347c0b9525212ca348a488f93e3e84bc558b90d2274b18c123650ca389f52427d1f4944a420c838ad28e25cb88488fa20e358948b92a62ac939323dc20cb127c8d9372460994a49296614aa0a6a2821661224d4ab2e22e5490d227e2d88924657c36a6617753cb49632ba61ca59332aa56c4bc9aaa253cc89491dc318672fa27d2530230458893a0214f14b4952f2b65252116950c47c2e57125c5f55f09d1714945d54928a4cca59432b6a08b48a7a02554a19492fa9f84844d54549cae85732a1dcb88ab13548d6117d17715d2b2b3a4a1bd1508093a2e4bf96709914caf9212e24cc8a857156a9819c48d9515a50d35085146559271352e424460a5e0ca3689d3022c4b09b9048d352ba4bcdc9328093313512553cb6981342574aa9b92668a8aeabe372a48494bc99d2fa5649796f2d249ca29c536e2ba80a6a314a59a1292274c08b128657d1f4dd03)
(br 91
(k 9 23 0xbea922c24ed271ee4bc83892a761dc7308f52c1cc330771fc1cc4325e4fc4d5332528b84cd4f0e52a24047725e56ca9aae1254cd6302093217c4088f0fe2ac5692525e5981dca48b345cc884caa28a8599270be1eca38890fe6048394629e918a991744c27628c8ba0e4944495725e58c238b3116296898972461164d93e11724a1f456c3a8a64e8c10b793e9d8adac612941c4305d25c26c3314627659883a5e48c89a4208b09928c9f87d136224478bb13a51c838ee56c4dd130b09735244f87911a204ab8971823dcad89b39422d235940ea4b9451022740fe838b30a24ec4693739425d251292ba584a08242729022cd3d11255492a2e1022253f09793a41c7d14127a5244d8511562042056d28a4a48a91e26e9184dc732a62acb1872a464fc3087b0fa2464d8ee2ca24a8ba261ca4f841c3b92f24e26c4dd3b394b292922a44cbb12724a2745594720e1ca90859a2a3dc44923226594a304b9664c94229e394514505371413dca489baa63941b8928a78a660830a26194479661f41f49f11351c53c9091326c0fa4cc629351712045c92f4844852922a8384d8810e541c1ac7314f54cc98a7a5e1ca9985bd0730e3b8ba9254dc4955d0e52921d4369374d414c3093b4545cc3f98125c2749293530e25c9f04092e2e4b307b8fe1369789f3342ac9a8a9a9e4bc9993744d170cd03a93a3344d8650c21e48109739447851246404519321660fe314568751122c44087d05e61c4b8e503b89e8b89f0b648d4f13a2ac3986b22c93)
(br 93
(k 7 24 0x9a92910641ca397d2aa54d4107b94293923049a828993525e20ea193b4840ea7293620e44d871211eeb5848cf725e4ec1dd292269b81f5211fc149484e54cc2924096724e54c48937146294588909361b48aaba04ba52839272a628c1f51328a48c4d93d22a4f925206037a921b4af8ab8432420eec589724e3e8afa261568393e242298908c220c9ba3e0ae23cb3)
(br 147
(k 6 18 0x18cf70a32521020964292e0ae4f8554c51bc608fe204518270664bc3788b096508a55241dca993329657cdb97f18210a3aaae2929a88aa2612e818284972ae40cbf8c14948093b)
(br 85
(k 9 27 0x11718213522e8388b8fa3044549d27c8084f92950427c41936182998b985bd171729984da3623cc18afaa64045195109d27c9709d23e4bcb19512364d49193f08f4cd3d03b90613e8b85312648d2512f0974d48396514255c8aa260990c214c3b87f47c4f1172ae2daa493d13e0ea274ae9670fe51c3e89927e55ca12ca20e9793b28a48c9492539423cab9651425149292927651c14224c518732ca4a49da0e13ca388ba3e4bc9284d497a0e47d1314761c8111715c2049904ba925cc4498f24a47cb29631fd5b0928e51074d4898ad1360dc9f0e52642653f266a188d89d9490ee4fc5bc7345c8f92324a9b848c55c8322646c5184fa428f85326e24c728770fe4580fe27c4793f504aea4252c4a53b2f2252276aea6e18f23c8b0e54bc4cd231372e6334b88852da59c8d87128a2444995b1424c864d4126a899151332be4fd173dc46c978a494b18422c8f09155c4cd5f5fc9a89a8e51229b8532de2645bc970994bcf704dc971162943989345c4cab60911fcaa95b0e22144cd2f0fc21490a7e0ba9285f0de22e4f90112f44c27a1dc668c115a4544091313e0fe2048991614cf7202494a12864ecb30a583284526a1463f8b110a4fa3e554a09672c24548089b2664dd03)
(k 8 24 0x9629e4994f2ee4995f04291e9b95507f45c4d4a796f17cb395b0994bc2fe9b899454f713350c8087ba2609112c49a4a1ee50445a4209724ab99512422445890128a4bc45d132864f82983151722e7b815214970ea12232814c930ae22c7708517424cad0e5122478aca8226c214a30851351ca7b8a095b0f2948a311626c809321ee4f88d88b1712e5250a5a2e608a552453c484525170cd24ca082a8e6294f706117c24c9908d14a4592513e12ca10b08b911a27c971162c4174c514a4d429e46cb92660c42389b0ca49845a260a627c218a11dc27c8993761c25d750b923c608de2b64dc2848b86f1fc8992f20246c9aa7e2ae584ae96934e63cc996f2fe484af89ba5e5049993f40c3053b)))))))
(br 123
(br 107
(k 9 29 0x116559410b92cc4c87d2b2166a28558d2a48a714a1332521f45c8a54848a8598908a51728695928a242b092e1669b90f12144c2645590a15611690862498a4a6a28604f2ad0d4ec631725943291526a2244187b14a2ac4783d97e1bc3e85b0d214e4593b244574a094927c2884989aa5243c8d9271c411b2cc3d92e1bc3494513e2643e82e4972445293b1565088a9291324d4b094124227c4489d0fa1a42285b27613e1bc478910974cc3495d2ac3289989d156574a089f0d21943587127623c8511513317220c4786f1564ecb59851325758128a234b289f26a508a795a408a090d2965148d9a514a1fc539152de43c4796b29e2e55707f21a2acb79530de1f44493511e53c5292732c5d42363f9132de4bc9ea6a2928a8a0aa62fc1850d11e2243289a8a12b43493b13522a9089d09327c2044f8de21a3e9822424bc5dcae8992821d45bd1324e4b8a892226e2cd3309494932a294c190d2664ba9e07f2cc9982e49722c559421569d95714f32c07f4ccb313e1f4c10bf2522525c8b31223049795707732cb193b43d2b04349a9665145054317715353ca396f2ae5052b1414bc3e86f14a122559260fa1444c93e14a25e594a09714d44c94228234895a1e2668991b0a549c1169a92b0d2304418bf1568a85291513e4d42941e85d0b20a43eaca2649709f21a594a708694e13322c8d96f2ad3b0a097e49cac91b214cd)
(br 101
(k 8 26 0x4ac9088f17e28c598970a70a5176318b128a0a54847d0bf1829a8538fe1824b88694613523d330e5504434728f64f49a95511a61c9b94e5141394108a14c3d8512661fcb796622e2b8b749c4ec868de43c25c999273122eca994316e266a78559531629a8b097d4ac9b82c5351f41bd0d0b75acb281f53513a2c45196d2aa2ec428c514aa0893ab21225989aaa20614347296f29ea2a260911ca1fcafa4e53ca89210de8d8be91327a4dca29831565c4b49512ba8a84f46f0e551529)
(k 9 28 0xfa2e4af94312741c8d8a2a524a4379132e44ec898ee1ec409270ea4e83b8c61272b250cb928d4f14f21a48d4108f20c1494ec7725258c93983286958126949161dcb30b32260fa868691562249194126abc84ac8a9350ca30444a521f4bf91320e20c318752762accd0a494513a869212862e28993507b2a650c8da76504af8b3156b788692129260c9a9272562cc2cd414bc2842cc8557412628c41a5618c4595f09aa9e8994309721a838b32942e45fcb314646c9192f2864ec6688f43c2941cd072c61bc918a30a6554a193d22610d2948394311644c908b2a6a315412922cc5c93e0971212e64bc9e9271dca183a96624283a9e116af8ab13e48818c4f942252a48911632ac2e5712e60b94a4e51491d434650d0d0a53941dc8329228d3b05ca768d88691e1ca2925087d2ba50466abe1a49182287d1273943d89f2ba5043a935127276528ab4848794e26a142274a895b13e3e8869351a4274c128a2ac2853f1322768a84987515623c9f92e24251828d2b29e2d653c839ca2524544f88110622c8f13313a89862862a9e9097218211a314729570ca1e4459725985c87d22a3943493b49c12b29e45c5150d2cc4a47d2264ec930b62e64549708692627c990972ec838ab33424c3483099a28c508c11765396e15627c5989108b0b915d53d2b0aa1a44886d13e29c3e822a6a5045151b0a792b33453a2a5b4b19260615148a8832aa57c5598b2da58c539790d246caca9227a5252107d2941295cca593f0da4cc4197227c5995914a1c4589411824d51714128a454588912b219a949352422950d0bc9221d4454992664d43e95d1825044852949cbf)))
(br 107
(br 102
(br 129
(k 8 22 0x9984554345ca096128a49c27c4db0622a9b9010bf43427c4d8f68b94f2aa49c3087f11215415c9b1422148a850a6626a9b8a20ca3045688d14226e8aabe2362fc830ad24213e9591724e4cc3091b0ad1bc808891069d84092b23e54c484c117e3a820d5126e29c999170ad5043c9812d249c488a12aa1d4990630f220c8b8a711646ca512708d404a88a2a560fc8d89b97e2668a85050145c45c9f14e26a46c1d5212560fc4989f135144a295f1415b44852722ea790f2cc30eaf8c126e2843b87d0c645ca981e50d0fa50ca88a8a8a2348b97e46c2848d8bf1022e2908912e412657cb31846248d89b1332cca707f16618c528bf14e47c8303e972094508a526525)
(k 9 31 0x448bf4841f92b29617c5387f2de58c5b92f0e61ec8b83b8ab8b70de4592f10d25c6082ae4594f4cca091322a52c1892f0ce304ad0b70472aca888521a24460a4221a12e4594a0de25ca114e4982fc8b13c12f4cc8109722ca28bf13313cce85fb1e59424d0d26c214591210a54a43f96528a126868551456645dd2b26a1e445cc10ab5bc4ad5147c0a121aa587314e2ac4c9164ac1f84d0621e43d8850ee12245c3f84598210cbd88523e16c55c7309ea96d095125e2529096325662c4182d07e49849ade26c9f0c388308609cbb9672a25d4db93726a45ca793352c5596308e1dc2ac670f650c9586f4ec14e458bf132136508a515a4cc4284fa561168b84d8ee16e8989707f1422dc5c90222625c3f8f69384b8a70fe17e8b886aca41c1fd2731e27c29d1f27619c6308089092215c468972045094f08b304448b90b1a3e284a71171641728f97e8d84f90d08b86329c8686b1121943a91b15a1bc15c4fa3e14e5b8990ee2fc4848504f96e12e45c9d96328a18c4c8752b45386f23e0ca5f92615a2fc5c8b74ac14e568bf4cc8b1b45d42053b1428789483fa96116ab98107f22a4bc3886310299845a3643c1fd010712941bc4ad6514a6148b94524a27c8507f21e4ac6b07f2020fe5089f21e21e358ab22e3b82846f10a46c2147514e2ac970bf1372563f8372a669c1fc574cd4f09149453c5fcc128a20c3f14e29e4345f8de17e4b8ab83f8bf53c8988311c16e998622963386315614312e34eab8abaa65653307f52c1bc310ceaf89baf6055aae0248b0c611c5f0b9a968b89592914e61c5ca1e0973052f14f2965ec5f87b11a50c9b89110a5449e90f0b99574cc1fd0f4ac8992f2a619c790a5a524948792114b0628b92f0ce44c4313324225c12e608a50ce948595331225eca9921086308ab10f45c509515bc4f92621e22c2e48515620c40455a6624ca5860a5e0ee8689f4ecb3))
(br 78
(br 129
(k 7 29 0x50c8d9572a64b89f24c3e8b89729091f26e564b294509349422c9108b2823588b89316c24c7306126425d0d0971152e47b14540447ca08a0a4e418326298550ea13c428492fcab91b0ce1eca50ad30450811a8b9162949294e24a4085688304893e5c9331422948d86721e9d83a9431162de1dd152025645f860a4a434a28a526c29ccb)
(k 9 28 0xaa8752ac3f85596e10460899a2a4a44889f2fa6545c8a50fa2ee4cc3f94f24e6545f8b916e2952511b2be25c2847514a538998da9090f01ed2914a14c972c61fc4d89496e17c4f48797e44c938a58948ab4cc929273122942d91b0ab21450889afa9084ac8791b09e14c9388324a948558ea8f83494e11b55ca58afa4e584509292da5649b96528a295411632524f91609f256458a70b644c3b89325e1b4a79330855c426645a2a5bc2949b19611b11b4944cd2713e45494a42156429532b2554a296511a4090f4ec1935444b87508229493916504409320ea2923b93b0aa22c8a8e63e90f1dca993b0ce29e21e4092124c3283990f0b6454499165b88a97246c29e5b98210208f1cc4d8d253853d4b21e64c4894322646c1a4c149413343c9b92f4ec9296f24e2848d8508e6bd84590a14e418a5042849a921bc8d92708e4586b09e26c528832fc5d44bc42a3658ca58a524a24c4595f2ac50d1f12113b4f4a087f0e64a450912049a9e4587f28610c22c47133224898a4a4e1163591b0931cc418b20b7143454aa91629c4492922621e1d4730772843288323e36887915252494a1913106214af91f14a46c1d4c132c05ca92349164ec3b8a9a3e20c5296f1964fa2e08b827a5e41d4b3260afa824cd5714e2249712f1ec9d897a2a07355c6f0672fc47d632ac2c82293e1164686d04b94e60860a4e1fc5049988f0da6582daa09271d4c29650814a46091f13324e9284c92551426d1509308b24e494a48cb4cc94a4223e24c93a262ae504ab2dc2fc8f8cb1828d84589488b0f227c2c96f2ae49c8d8a725ca50932e50d))
(k 9 31 0xad0fa26c46c5d2a65944d50d10616c329450498ea1162e96528a154910931061c49293e4ac468878a708114e4596e08b29c9709f1265f8514ad09a9265442786f27c6d0ad21e2689092b22e4344087d16e8f84689a89329c45c6d16e26c2a87528445c9a89f21a4544d8a10ba1043292b11a6582f22022ba6a5454f07d4941f8928be24ab284fa2a4ec4551b06104ed4922a55c4fa9e5fcd09750da104a72a61ac9588313c15a4fade13529c8b92547c15d0f14127686856abe21a5f8568ca81808a4990302f1bc9784f1d45f88308254c8689b09127c2822050d122124ac824c551fc4d84522e13c3a93b23424c4885d136458498a70ce22cb68911b414e6589f1cc175450754a49eb2a5448993b0ba4ac1894124254ca49650576044548b0755b41bc4185a26a4b89aa064942344928a0354d42445520622c6d28412624a949612a622c4d892a065148112917450a1e0908ea40d4f14f0de25c878a61229a89493549c21e50a760d64d8419020f6a286d25e2fd1b0509531262a98125659489828aae0e61692129208ab693b0611243c86b14520415d592b42b44d87f194b30b708fa6a5d44792907e26a454369964343d84d0ba0811d56507520ca283a88f21a244a292628a45cad29c5f81b4752844d48192b21e57c435212a60aea892928a26a508bf15a2a8998ca0b71944792928a32c4988d0fe2845689727c89)))
(k 9 33 0x27d1711e09497e2ac9d0de1e41e87322e2524eca38550ea4f48d962574a516610f4943094126629ca986723e4841f8550da46c27d0309d394868810e623cbb0e522e19cc10fe22e12240c8b83305b12c305332461366283396613627d0d29c2447b0a747c4688b90a06329c4e8868961ec8f90f266504948812840c119c812361fc2185b176588538879765044491709d8bb29c9d1172c4a99291dc4a429d172a62b829c72abe4d43e93b242318430b62ec3d8a10ca1dc4d89d13e4890d2821828b95323e4a48f10614e24a54c9f23623c4194107518c3d9332525f872801e7291b0fe11ebb869206434aa9210664889d1764fc2d94e69c1f8830ae398a493d0bb0aa9093728a292484a28b14342ed3b0bf4d4ae85da5246c47ce515f23615c329332824a4468852cc48cad8a70e620c7291b23ca549c4845f9510ee13d2cc2983f29e51ca891f0bf4841b92b0a740c7289f8ee144c189311f27cb89224cc55827d1f1bc2fc9b13b1cc454958bf24a40c9f84789f045494a543c13e9393b5043f9460fa3944cc8193f23e214d38832a6654468bf0b21dc5095f01a5172748787112223c398331ca5286d09088ba024dc878911425283f1024f81b48128c102608bf0da28c2b8ea938564a722e2ec3f92b06e14c90966176379711564b8b1827a5249d9b72ba938e6544b19472ce0e6a9ae62764f4a09294ac9a82753b4cc0b61d4bb96b2cab99592a25c43c9152564f49a983126cd89db0e22e2385f01cc99a2e61c8125c86839a7e2529184a5275144186f06727c288ab17e5b84fcb716257c3c9232764ac369332c608f08125d1749c9b9452a24d44286305da3e45c45d270b62ac9f1612821e43986f2664d43194a12e48815711e27c489564ba2e728b3027ca11022c4599812668b98210215ca307345513))))
(br 91
(br 123
(br 108
(k 9 31 0x4da1229545292045d41205094ec2cd272a69588f28e58c584a90b305a52b27e6444c94d2fa554a2a824086525e2745f88f2c62a54f13f2aa5c4608992fa166a2826ca291645c60a6a564328a7ac614f334a902845490230535246554a889b51c5149d0c124e26ca894515247a2614a4ac508b1152274ad09943c0832942644d553334509270753042c284a922d2a693f21e95866aaa2fc9789d2e64f8a293b13e58c3693522e5b4ac88724e9484a5452b253c5897511e29e5986d2b62a4aa9132e4264a498a152099334948aea6a2c42c84594a0ca548459722aa5054f4ac5752711e32c2c42652b18a2b42e8cd1722d249ca08872944f9662a64d5230ba98a49c3c84594a664a395513a164608b915a848ae8a913e21c479750ca13e3a8c52128784c92b13e174505091524a45ca929889b2ba4bc9f9530fe28c9196b15625c999490b92944f8a79162b4ac8b322e9488f06f26a9385990e56caa89918a72895866a820a92ad3509b27c50459a5217e458424a4a565c8172ac95b19634c6296b28e6243e8a12c6424b28a95250f0c5a762fca3895a9e10ea492914752c5644392f1422c45295d2d2594a3a1e8b855ca79892b6554a88a32d249c168c294a959992ba21ccd96332a5f4a3a8a12b4a4a48a918a2649a89594f2ae49cb19331064bd3b10e32c4d4a10b92cca89ca9282949f41c51c252588b3165304e5256256b085504e962a689d8b9514b49492a21ca468958ca22417e4d8ea2a42c4a117f44c554379252d21644094513e45c458a94d4668544cd2650d)
(br 101
(k 9 31 0x19c4193f22a5849e952314348b52922744d8508ea21ca285153f17e5bcb683a8d34d4668b52b2868a490d164a882a48103e9a623c5fa1a2d4b10bf106b189a8b12ec2042d50d18a5143088314f4f4439491365454d0b522a988a98314a993d504328824ec698a90aa4c4469611414345aa423ae0a60bc8b8b531e49c3784ea9e898ebade2a45043a99a13f4348d05a99a1bc830b12ec24c9b11e4a8468a104699a548c51622742752514e23cb321e21e0499365243f8871312d4a9a562c4509210812cc20d272542d49a8b21669e895a4a21e8b90d4a413b2e617c46902398432a62cc499871061424b8a2a6a254274c509b11e5a8998de43c3f8a93944cc525652c62249088f1065745d9452ea0ea668a942412b28e548971a658c53ab61a49284d8a92741a5291174cc2c287b0e2422a44ac832aca28a79172cc25c4c4a2a1e4a84ad6f12b4fd0d0399020bc8785f106104289511421bc1bc973942c2274a990229e598ab21a156548c3ac65cc47a2615244c558692d4204a78a930e58cbf8b51a62545390f27a44c9392521a5d8868ab2fca5)
(br 80
(k 8 26 0x28213e4d8609722cd250a729420e434959131325290228a8484241cc7f28a4f4a9a822e4a5aaa1242e87d15a27c3a9a65c4a489b0d32e42050d5941829d9714542ac948c21021824f83043f8a6494499150de1a63e8a544ca48b30c29a8424539a62528b92120e52445d351260c28987d0da4544d90d1e426a46a4e1025bc5388729e49c4d9091322cc304750de43ca3086a8227c308c1292264518b915a4a4eb1550c2494b286915a3044792b14e1bc3e94513643c8492717219c9d04c851a6a1a44aca50c2524a990715a5c47588f13a698869624a49389497226c8792e1821024853b2e241c3090f0de274478608d22ac588eb24e26c4ad292ec34c2950d2d40a54344088711e184538a78a62743689593245423d0934c8394924e14a949711d64a84ec939493021042b875956469ca12a424a9)
(br 73
(k 9 27 0x26c144b90eb24aa383fa564c4184950b327a72a8225c5c84c45c91a0b953c8113e45c29e279d69481a4409ca5149889f226ac826d4f4542524089f29c4c4bf12b11a4f4398970d2564b2925424c104e8d24584e93217e5a8ad0eb17254812aa085f09b25644c9da9e43c812b22a4bb04fa7613645c598872562d452d3b2625554f1315fc568994d410223c538ab3043ac9f0eb2cc948299ca4344586096a2263489b15a26475058d7327cbb94b26645c16329a4f8b34ac3f856a2e16686afe11a27ca097e2ae1fc5f92f1562cc86a6a09727c8491721a2cc988be08bafe4c5410ab4d45ca2625e2561fd732ae44c990a69315fcaca1e116254599312262389588788e9d8a716106a2b43496514512b4a48795110f264989731845393d0b354c5c8bf11aa799a25244c4cd3b1ca17e958ad15221c458b929a2650713b24a54c59845d2515254c4b93b44c91853d3b4a4aa894a0e29e44c75a2a1134ed590b99824a4979232aa41d4d04d982988759330fe25c5488b282554519532462ccbf9134d44c8b92c422e4852919a2ec3a836a1a17e4d49f0cd16a29c8b9060bf23509045a56514929512621fc4acbf264102194cd2922ac4e92a1091ac870b923c435071071352b4eb12b2c4d3)
(k 9 29 0xc21cc518a711a2c49a9332924fc9089f89293e2e499895a9e29c879090ea608184c145c4786093a1ec2b4eb0a32d427c51aa620e0e66693317213c5395618243ca995b09e18a9f94b15a27c5387b0ea2ac8392f24e14e7588393a264529ca28a3acad8a31ca53c8789d2522ac4790d16754c4ad0709e45821e53aba424978a0895a1a424989330de4d49294722e669150a708f2b54f03a93e4c4518870be56c878a51625248b89d1d62e56f34c25e28c37a5653c868e50813144f8ad1a654c478b508329e23c7589f2c45397606d1cca985392b1164f84d90e1828984f94a1824fc92a121823c816a6222620c628a71165d8a99d622e998409254842649485914a2c4b50c113e41c458a512a2649493a1254a4204cd1625c8a085886d4ac9994f11e1243c8a712a1d44c8a51724845a89d2aa56475a1a08f484928a292927caa89a945316554999292de4bdab17254c4949a8ab1725bc9793f45c2244a87d1d63345295b14e8689fac60b383991a4f90654c5053f13a17c5748b0c22a69889790e14120d0908b53c264b91569584f91721253c47a1e698ad93529e41c8686711e29c8110727c3a9820419024d92e1fca984195609f2748b09d20e20c8787534c21c991454241026995a1471824d8ab10e13e7596a25234cbb045d271d6a098a1095049a92aa482e53b13e5344780da948b922e4d9071622d44f875304a986288d2ac524eb246294e51a4548b3)))))
(br 117
(br 80
(k 9 32 0x59859a4a2348a91312911a3943953314b45439489a4e06430a2e4e850429c3e8b522a1851727567049d6f27a4248988d07e2d49d0c252d532ba0349ca4bc9d9092052112916a478510ba1264a84f053a1a35c3e83ba424fd0734228c62d232760aa24672a66a08909650f43088b96620e5892f02051727e23c839213953d0811caa2820a4a2d48a94908a88d35c9288f16a43422e3b8d25149fa5211a1a45893b2a244c9193f25e266ab94522a5248492a698598e5242204504848b345c3e92515a4b84fc2ba0fe6b9025bc8690927e5743e902254a581f39417a2e0a694845cd72cc13c8f13f44c9188b8d74bc2822995a07341c5692e494d30d32d49386f0ee5281ae6982d44ba528b93f15a1ac5989b20e49d4927c13d0a21851716624d410c5a9e9291516a2543c95213a14e484a89452921449d87d2460fe6b89b0de2cca52aa28c5488d13e5c8434928892124f4c28672524684692a0b34a4be9693025b4538a92124f4a4a022d42d4b69091ca2549f0e5152b29453042345248b9a6424998c127e44c9192115a5547290d0e5029ce548499a2e1ca9789ba4644c08f45c979ca928bea8a1824f8a2a52182a38671452b5410c11022b55d08494524a69869a522e4568d70fa5743d0309290fa5b42e94928a6094749c0eaa092925c3949092728c548524d30de48c9b8a315255ca38ad4546d01ccd7204b886d2c65545686b93e23ca28b912a0e65a83a917394205230d34042e51508f49c13ca31014fc869320928a72924248112129e9988911e4545052912a6b8a324644c205370da5945889f21a2a4bb)
(br 73
(br 107
(k 9 30 0x11e13726626a90ae61352a48f24a1e4238ab10e4085042a48f45c991212664dc92b0e1024d4670a6847a4ab285050d24a54d3328a5449083e5051727a484b793745c90a6a41c099472f609ca988b1a61e4238ab67c2047294531e4958116f08f20e40909202544a293d2a62f84844853d2b2654ad95508151c928b32a6544a5a82bf85953709996945c30a6a21ab098121254480845d414f423c8690128e3a8ab23429e8b87703e49411e8b93528a544a38611374956f1162cc33a7608f495310aea4a24a9990928a5448093124297813224aa09012a2394b0909594a28aea9a61c99a9e14124a1d4b19012a2b286b2b652d7f1354849893b03754c2f87e01fd17242bfae654c2ed2f44c2cca792f4544949985f2a656cb990126e5344a88b2262cd570baa6a4c42baba89ea769289da5e2968991509a8d35d5570b2a4ac583fa0e4f80a23f89f11e8b93b1522ec26a4cc9e97d26e604b0a2e454aba9613315228ae626a152b88b91ca2544e8b61762744a9612024c48a88b2ac1d54d1254843ca9207d0c27293728a4d44a8510ba13e3a93107d2042e4ab13613e5988914e574494a29651ca0bc8385f08123c138a725e2ae4bc9f30434c3c8ab25e4c45995d12a4c82ae3b93a2cc2753712a29c44a2a26e2544e9162ec45c594608950fa3f859a76296ab8ab13217c5052f33529)
(k 8 35 0x22648c5491525223d0d116152808b325e07728e0a64789aa269b9552544ec5495924622cad10d524305210b33944bcb91371012cc589472e622cc508688f0d69b97324a58c568aba46454a392134c18223c58ae62a4b09212a6a784796a25432877116264c393b13a2ac6985f12e729332924dc8985389b2c60ee6986551c34c629332e43f92f0a72b45044d8a08ad26a89886ade4ec6086b0b929c9499a0ea59a2e09b2264bcc1152274328ad0d61dc4587d08d29c0d28b8d32461dc2b9452621f52905d2e452cb322a25c04493629d4112a1f46d1170ac53c5733426aa789d25e25ca29152464c43e8b9166588609764f818272a6a4cc3b98d13a5fc4c94d31e254aa9492a615a9b96325217227547202544a288b9166048688ba760e652c9f18a0811121e4809551165744b94d18ab986111a2b45c92f1734a52104aa2e548869212ec11eb991744c34c524ad45507))
(br 88
(k 5 16 0x4f92953c9f9a64545c9312de4bc4e95311723c394c51522ec518b3)
(br 157
(k 9 34 0x16f45c8f11a1d4a398f18241d3315609e9793f10e59c3055b1332ec4f89f88f1cc1cd3706b2e445cc509fa665384cca72642524a8a72422ba4f85f27e2649791734c14e4dca89310e54944f9a64cc9092909f49cb184fa0223c40445d4f0808deb789394a58c9098a0534dcbb069a6e27d4709b8a92ccb1a5e2ce9f88a89f1761cc93a0e05b09934d4f05e65c5689d28e11c5581f30e49c37809e6986f534b095d32a49ca290111a5649a92926253d335cc9284789989d16a264b88a634c8a9292024c5970532ed6f10d20253d5708f59c132a787e1321d829a0e16f6dcb38ab4bc2ee9998768c16c5bc699571bc1f92f2a62acac8bb11abf8e98be02949910c9d0920f42a86d10e174568750ce11cae9152963344683f11611a4bc0f85f29634c4394f0ea278ab2cc4cc978d358c1a64e93e6b8ee2de4bc16125e53c770f66b87512a5543394715a21c558a64fc5388b8c123cad8baa6e2a641d6315722a11e4a4a9833a2e1ec2d48b94a17c3b89908f27435d7f2b6a79632aa11e5684ca021172ae6b852a425fc9895524a2fa8a8de0ea97853a7e69829869a5e53c438c091656c2ba69a6e4fce507510d45c9892f13a4549f93e15520e264528775cc5688b99a101435371721ac728e6047a666b84f8e65d823d1731469)
(br 59
(k 9 33 0xb509ba668087d28e1ec5692f15621cb896313e14a1bc948a6016a588107e11c558bf29e26c3d8a99160b6399152741cc4f0a54d44f84e92a2de5684a48693d4cca990924a5449a93122a5a8c78bf13e53c45ac62022049297115606b2949d22a549ae1212fc3c89b102254b191713e17e978ce2529f87289b89b9329995325e5c4aa96317e2948b98a1162b404aade8b9b71ac16c8f2ee59ca787317e51cd70bf1d4538a3a6e2ac7f0a517e14b22a49c8111659ca68ab0410ea5f93a22a9b8c503c8734a42747515a80880a6a116264b92cc2524094114116f4a4aa85ca6a1445a83f89e27d171413949f85ca1a0b193294aa212935d3115128245d250954044552134c2aa314809324842fd2924a2045c9711ca5184a4408a62542b47313e21c518a52ec10c9185a9a611634cb321a2342029b99a54c48d610cd4d453d1714f58c5484795a1a64f84dcc54fca38334b34bc4044cd0d1524949f947246b88204e52e411e6990127ea889f93711e4bc5c95922a27459a2612f24e2ac4c91724a4d4cd2a20e6408a91ca23c5c89d2942a28689f25e58c4e843292394549232ec1ca949352a2282928aaac617c49d2f0a925e52ca798710e2ac1f85f16f06f4bc9d2cc2a62cc5486512a0ecc79971bccd88b2ce61c3988f0bb30e58d4f40409d52c7327c2c253d2920263c5689f28e6985fd0d44c4a51535d57)
(k 8 26 0x2968385a8939162043689f35c29c6b8e614a4a8a092713a568274d72e42c626ab990260821252a2e4d49f931202395370814545f88382746988153c8f0ce56c3e89b26e4cc8b91654cb797d2961b4398871253045587508f22a164a585f0da4e85396a4bc184952620e55cc2e8430fa4bcb1869aa64f9ae13e484bf0c08a526a58c279ae57460a0294898aaa0d7404308309a64c48492522e4348a8b92644d454ca507d2d43f8870864bc9b89711e2b44a9760c11274052922a4942c8671761d49f9632c24c4978bf14a204c5))))))
(br 105
(br 82
(br 108
(k 9 32 0x12922641c27cb313a0b2224a787d24a5445c9021f4468831120ec8995114c328a7a6a2b4b187f11e47c43ca89160de1668796324644ca888f28a12c56ac20fe4a49290f25e5884581654943cac87d2c698859a9628a10920c92a3e2821fd170b32741fd3711e4f845a0e3981292cd0f05116695963302584449070b32c4730820c8a30871121f42c49d10222c47892afe1cc8489493545c91828529196564ad9250a114f4944e9592c2598b11254c44492343c61d1312511335d4508f25627c6b89d28a13ea884c8ae2c52f08f16648c508794cc1722764087d13e2248995311e6ba9611e44d4720e278a390f0a34ac8396315a9f84c88311e1643281e5532043f83509ba9a5c8448822c42652904187d0be398418fe2242993e17f15a398b603e26e2592913e3384f9461e832ca389f45c4e8ab2b2194568b128a4a435895a7e49427d3120e23c970811ae2b44b82d2522aca485f25e21c5089499641cbb13521e5e4ad92326e1164245585d30a534424992465144e8411721f55122e26a40845d1f2c4172424a2aa22643c8690420c48b8b10fa1044e9691025354f1170b31429b95127e2528794511e1743eac212920458ab211e5148b9692b21f456821032274a39512922c58112f26e4cca894b2ae51cac95b27e514a48599ae2b4188b10825e435d3510623cb6a8241ce5)
(br 101
(k 8 28 0xce2849984129a1a4328d71061548102789f212154672542548713a10e47d212ec4788f8e61069f895a1e0538e64849a9472048f86f13e8b8378a4a1e2342f8572661041789511e20c4f8d70ca5983a87306b1311cc1956111a4095126a082668358a213e908f22fc21e418d728e2ec4f879079254484570824484f8a98c09614f448cb316227a949025442cc871532524a8398bb48427c908b327e45d410731660f8328bb12c204ab11e1e8b5013c810de104928ea15c4786b13a4844ad0d17e4b8a784196f0279022747314c2ec410530871769592119c14d5d01cc5310623c8f86f2048ba5211aa884783a0d21789b8d72464cc8793f22e54c3587b0871cc5988312956c55840a8a23d3d0872d410e117574a713e47c810ae274289232423c88491725ce5)
(br 80
(k 9 31 0x6b9455949e8750734ec9188bb022c42ac6709e8730991e4e50838838fe4d4731911e40fe9eaba2fa90890899225170751f4073394532c42643e85613f21e1ca399470ce20d1711e29a35839a3e2aca287d05648ca7204929092964849d8a70f248c8994f26619c2ca9eaba4d415cd7204928830ba13c1cc3591a07909e399322462ca17c56883242514731321758115d2c4b308b9232661e44791f242524a888d3942a83c88910e494478ea0a68993543407f14c44c7d24a27645c92a5653c478ad2923984f0f222427620c8688f13b1d4a38d714c2e87911a1f44494e4f83f8a49024a835ca9829a3e1069585524644c485092041541fc810ce2ac9521e13b47c919130ae2248793e494bb13d0a71660ac27c3d22e2348689d94517640b8e13ca9835c5990f0961e4a722e6ac9f90d2662644a88d2a6c28398a7a2e5ca5222e22e4251f10e0ac54c3d15656ca7829246212359292664dc2789991e41c5c85c87d35c1721e93221e0a62789a8f22e46b95d14d51435c358ae2a209e3a839264424b0933292a588baf223e514b108315621a4a94d13e5d9ca4942641323a94522e1544088d26a4fc732ba0e42652914952c29e9aa4a256868b12cd6f095a1a4842a9411413941d53d1624d49984f8951071d4568b145c928479324a49708305d23c958bb0d61048690711244cb5)
(k 9 28 0x12b09f10914c9f1568f8e653c5a8a30fa2741cc190951625d866ab623e9b88707f2664945a83b22e6b88b8b5246545070731ae1585894e0fe2c43989f29245c3d0ab14e4ac2f93d0ca28c4f89e2fc4782046b32a2344a8ab10e41c5387911f0fe45ccd22c1ac1ad5112a2fc2789d14e4c49903f9ca5c827c8b0f209f52c9d0e62b4b188b9094ac22c8f09f51429c0917643c4ac1452121a94894a622562ecb793f2ac11e45884aa63a82acbb22e23c8692a21a27c8787524a21a45aca0fa4cc3c9452125943a9ca0d7062948d8a5e2525c88ba1214b35cb193f28e41c4b8bb10712935cbaa9e1ae4a4339172a6a088ba122fd2109d9414a49793f2129b84a8bb0fa2e50f1090314a5590ada42928c0a8a25298a921174844fd312ca5e4728b128248d351092622e4729322ba5244a52b0ab18516345ca78bf4a44e8971172e521226112a289089d12448428a6249422ec09312c45244a4cd092394c09752da5149193729a44d7911713728ac0ab209f312908952f2494d88d8ab25247515d0832d4a49371762ac4b91313a26aac92528a0c8990289174a4408cd0723c83aa12156b2a3e348b3))))
(br 107
(br 148
(br 52
(k 9 26 0x32a9086f05392a4c44f8b919a4ad350a710229836a6e0de328908669492624acae9071764cc4aa6a2ac8b08b43c4049914f23e55cb7861095284a99872b24c4a58908354bc27d3709543cb508797d0de724c99874acad8b92c64bc6754b24241caca2a25654c3b93321e1842d5314943048a823581524a68650a12d443c7708141c32ab1a4229a2c2b1a6a15d53d2504fa6e5cc58d5d30e958a48b792b5849093525e998a589ba6658d530d910229c5589915a2549295d0c143c2b44114b144658775644cc57535405170b526e27c8094f2964c492892a92204aba8224a24a1956514e4d427cb519a0c43b8b9156104a08750c11442d4455854841269092a564335014343a88b062a48caa1a6d4ce9791332765c5850da1e4534811062824a8c4a4a5949a8a58a0a6619c459171262664a91f24a5e450571141404419356a455c4593e2826c856956242524418612d42b55d0a492529aa08b51b247c8797714f1049908b93a5c8408ad564e5)
(k 9 35 0xbe93332a5741c949126544205450320f46b5152ca4d4264510168ad4549a8c22b21283b8ab0b60ee2883511e58441887276072498b284a274989152e429a4d4932620649083109245c1e88f15613c868b313e4044e8bb22a328498aa06d47c4e98211f2ae525514941944f826a4a20c9090d06a154608b314e6684989913a404988252da334288408e52a2268c10b6182a685532a4947904d4b311f3941e84d2925b49598132a5348b881264608550652e426a39465282568bb22a6c90f25e19c2786d11e5649e9372022ac3c865262434909410aa2cc458a718227c810d94942e4cd1764545d101079132308c110e29a4e8e50964a8194810821742a81e9824481a9452fa574a98612ca4d42e86532c2da4084e9335144a86128413e5cc44a1a4acb28792ba22e6684e95615498860a6a26a8094109d1842e4a70b92641264f92a0f22043996513e5682051524a5984c9593945648b90d22a2046089d2826c89a92522a65865459a6a07f45c4495311e47cb2b025dc6084ea761844f83092a5091a09d27c5251721e4dca086112a4ec728a12d43624f87703b89329a29c24ab2184c090254427d952560612b48b0192648090d2420d92024e8610a24843c9ca13aa08a086b26a4345989f0f2145250772b25a84d4ad202504a993d29a55c8f9251412d46090d1ca2a8205593021544194111a1043c9960c21252746d11e54c409650812642cca716f4d44f92116a2eca11012542044c91f0f212aa888d1411045a84d48148483840a021b1204c10952cc2050d33475))
(br 154
(k 9 31 0x1fc1848b15a7283f972694ac8cd0652fc978b32264c8bb2960fe9089091e2425384188b2961b2408651264f84f91226227cb51a10e50ca4c9791122d4808d215a8a82d8932824cc308d91666088a853972868524611324546597908f5448092a0cd2e48a92117632c898d91822d4870729721fcc88ab0b3276524ab91f3225c48b2822825a8cd4942e49096f1ca2644f855a82404b08a493715644cac849a7647c6c95a1722a8a08c12425848916113e2ac398ca2b28684c92a2d517073095264608b51f41765385ca2e0942d93324a1fc264e508b84984a4549089f0ba398690809ca5d8fa1325684092a6542e4611822d4a111707327c2c8a709215c408a995a0c25983292a12a334204a12c62aca489e0991cc408b315945c4a8ab5bc20466a6616645cb91171135a4ac86117e2b24f892aa2504999312a6a58608d922e102508511372b45597145444c4a91e25e47c21d4f0ab45c9d9252b27284f8ab4348d0aca4a1f4b98bf20e2243b84926658489847a2a22a4588f8821951cd2b15348452c90893194364ab13722a8b8559376a4284368d9112304ac9761325983292a0692544595a11752cab92115a4f4a986122a4081565991f0de3987711e29c5d84796a22c1a4ad1541264095909345c2492120e44c53d1f137304584570b532c598558ee6685a86943475)
(k 9 31 0x45c3953d16f0f48084511632c6c99530a5d472a2e5449587293a4ec52d0d182574304651763354d0992542553108b9425a89895d2de928a6a8a12f45cc792b1422d43a90928a49513242050aa662cb090d2965944c89f2de408a8a6e5642644e8190560fe1e8492962fc868ab45c4ac435214bc484a78a7a124f44198b16f58452d0d15d4dcab88b92b5d4ac8086729651261fcaaa1223c5687713a52cab9323983f884ade54c5f94b17622e8688f2429982cc7f13e23c86a2608a0ea4c9572424345592f33423c4a8a716643434982040a564aa620e54ad9518105f886b793119a4ac59a4a09f28e2ccd0a4a13d4955927624a979651022c6999932262a295830aaa1caae83a95a0d9142729492ae2646096525e2ac47a120e5284608a5a7a17e9295d064326848284e50ee8b97527622c5990d17544c424c113b29222c35a4a2785599a0fe4349512b4c48d056864c989b24c8c110e534c08cb19a1024ea564349d95715b0b292a8a1251cc2843ba922548988f2ae5aa822920e54f45592b0c14343948690227a5a90112a5154d2621845d9252428f915)))
(br 102
(k 9 27 0x9a8b51562b44d55725e0ee9f85591a1bc2f8970288694d44d5312024251f12f20c1564951f21a51ca7a4221a1729094e21a204469960ad12a5043eaa24c4418b9131204978a726424c8697e226435710a08bf212654b888315d47c3050d4ac2054d20229c6594759453d0704090d18220d355642050f05349a91a22c92a6e1cc86858490a6a42417d411d44d4a712504b504cb10621a5f97125e26a5c54513f43c16a2b83e8e626e5387507754c348bf2649f09da6a494908c125e43ca09660ab11f304d09714d45c55521e0755043095a1564a89e89e982a985596a0775045a90717e29c8f932182928aca2a08d54d2104692a1ccbaa021212b4b909f19426aa0a1a8b8a0a9e204608b925e4cc4956328a4c42fa5614f05127c98a56514a596319c5f5712b22fc1732823ba562fc60a2e22e539210774fc8382ae12aaea6a604a9ac629ec894b1351543286f179514156b18952d4928b192145c2d4468750c26449194f14f2648ba5627e9ba3e2562564c92522e5850f17112e13e6090708328c358ab2da29c2d4bb1725650d0751725988f8b305113e878bf12b45c2044105398b254bb32c22c47c8322e2569985513b2d42545aa1a12a908b308132c2090740529)
(br 132
(k 8 38 0x3943e82651713715545cb0a924bcc288fa4244c919424c4a281d4ad166574908ab1491494dca115d5143794714521c4784ca5e1423e85c5172bab2839a2e2b4a29574dc3498f2c21aca994b28e67cb19652764f44986f2924bc2c63f85758b2a224c9d9635bc9794509948c58d932a60ee379474ac5249e90e07f4dca712f20c48ccb0a11764eca588b4cc2ad210a7a46479ca2fd4100fe43942184812624848f85091a4a9250568e62241889505a28211e72b6a664929312d432c44c4f4ad30a1444394d2aa2d5170a29b24f4439664944aab212e2ac4789f117594c2945053aea3644799530a1a4550755644acb31424945a98211f4f4b89131162cca487d262484b9)
(br 92
(k 9 30 0x279510611ca2ac5695125c5188b94e22ea588ba2a2cd3524a6040b58771854f2aa20d355bcb684127644c458bcb26a8840ad225c8a83d02cc6b23e28ab245c2cca6b022749904ba2e2cc4e83d21e164c102de1f55134210449917394b09134d412e9e902072aa23686130295846aca24a348350b34541e90f13a508a682650f2cc9794715a98844c4ed3d29e9a8392566044e91524a9081715452b4d44e9451ca868468b311f27618422d4f14f45c5582b4931824d4a7051a1e59902166928a78b35444e847c47d4f25e4dce522a5b407f102a79cac086927630a5389d89a1ca4e856ab20da8b88d1664c82582748d2cca10728c153ca494d2b20f4b68a710686852d1512f394bea420a4a1e47ca59164dd314a443c49825c812528b8ab21a0974a4508450fa494899550995a4a89312422ad2b06d0a88931cc2d8413021a4ab96912e4c8a88c24842653b0811e4b08b33942643643f8ee2048d1350993944a452d351661b4928c145c1e5470771fc4a50d11a538ba11a2642de60443893494731461064b86ca2a0ee20c3483108d43c8b08b04b2642a88a11545c8114d1154ac7d0b8a564e81bc4c93727e4bc5f9075bc8f85988a2562648b1061161a8b49020fa3088ba962c86b5150f422a4944193b544b691329614eaca1a07743d4708307a11c8b9471461841dc8b08710651d3b0731ac49809e6cade132c988fa764f44fc83973276a584392b1ac5993a25252c9a87f55c1b44994e0da408ac88128a4944c8831664b89d85113224c4394d07a4343494210225c553940de4e828aa89ca4c9592764cc2a83694e26a468a59024542b2ab94b2aa58c4f56d226455172b4b1)
(k 9 25 0x2cc970d2254204a10ee0fe4dc4193128ac0892a2a2565d85d8830f225c368c090209d916435353048a88a81d4a11768696d2625649508323c5949d10d0a14d4459632ae4048fa8a36423e5d9372549988927e4050d11a28c2049f24a0752ec9d1250b4b081ea2e26e30820537454b11f40bb47c8a92f22e146aea1a1942e88f95613e4796a2b410e3289b93a2b4418a123e1422b9250b323c5593226a26a9797b4dcb695913a4f8610de26a5a8690a08752845a94f1661a42ac770de8689d897a2a9f89b8d914f6052314f22cb189da9626e504ac886a46265570d913f4dd310771766588685d9b715d4dcb49232fa1d53509f2d453c9d1568f8a89412b2554b196511e2ac468b326a4c5250282326aca6e5ecb197d574b482055d584418acb6e9a89d15d4344356d13f2c65655510d6045549fa960ea405571590995052545c1028b8d091f4d45aa423984d417cab1352046a4830b213a36a2e1bc9788f12a5b4a295922a22d07))))))
(br 81
(k 0 0 0x0)
(br 101
(br 135
(k 9 33 0x10905fca5058ab2b08b532a4acaba7a625170bb28445c58a4e58c2056f0a509d15269cc4a9280834afa51c0e62ec58933295452aa5448f8a29592ae56c394a2a4e654b591f2aa51cbe95113d23c5a9064c44992308b8a92ea2c44f95d0fa25c4a91a05948145c958b11b25f4b795d2a4988a713b1622de989012c627ca893a2d4424bb2948f89ea7e24e2c29e9173225f4a89ca30213345ca532247c8097d2de6692305287d136988cd12a4ed455341d4588a149416298925212b888ba2a12b2943e8a6a2e4f4ad95725680925274b88891024049e97b2ae4ecc192b24a2c2256729452e2495332743f8e648c41892942102364938830de1844789311a59816129533274538832f6b184eaa228a62814a3993a989810b34542955d1454fc1125296a28a4b87286ba5645c6293f0a22849509d2c45c431e55cad9712564ec3a85b0e6b782796a20c4988d4042049527e454c095d13325c448512a22c4508278b54c4204d926c1f45a9760fa494599171761fc9f11716322e9986731612a3f85712520c5d8528e622e308408398f2598b533529)
(br 93
(k 8 25 0x16f4ec8a94511e1fca38ab84353c4ed8709f5ec4186d0832a4b188715310629c9509513e24ca388f10e1cc8aa620ae8b121abd95913a4c43154d2829b9472c68981d5374242c4949312a6294a7a661572944382a652a9e4a8a95242568492927a2125cc94a6e51c4992514d4cce513604f94d394532fe23cb396304621c08f26c849ca1624f8a521a9187703313e9589ba3e173394528e62122184c55311e4184f844a125489b92307524a21c808b10da4ccb998f4d44349d212898b19092aa66cb98a730e1dca093313e9da4e14d2745293b1062fa4351f33a60c50427d234a42048f0b51fc44c5283f24660c4a9525c52109b23e23c3f8952261dc498471061442e86f1b228259426a20c8f9ca44c8a89d1d42e840a525090d08133420c5cc9b88312a998a78b649cb190d0be44ca509d9423684987f32a60cb88a71422744a88f2a4d7)
(br 147
(k 9 25 0xcd16a11a4e84e8468e63344b83994a2d4505950732cc8721a27a21c8f023c731a444ab22a454c2022dae63991305f4ac972f2a094722a4f49aa9e26a8684d93d0c22843687710251c5ccd712a47825cc49852f25b4b59590ee5fc5f2b64f58709592e59825ca0ae69981cc8f08f2948345c25c2d88305b1132a61d4cd8a609525c3e93a20c3c88f45cb193e29e4ac9ea3e04e8cd28a29c44a02529311362d4b19230da1dc3085110e5f89185041f4a12359516a2a47f0b321a45cb9935117364a38bf24620c2d498945404b184e93e0b6549621334dc1cc5249aa662665993d53c1fc6052b44c4cd4712b28251cdca7e2a64182d83a92e47895a3e0a920d6308748c3344e93e2aa8488487f1494d42952113d66c2345907f1445495913307354c8f92314e408468c2728848b084f5b32629baf656c918b097d12e2d4b7b562de4dc95a661a3266b0853a469a84d4a50ca1854512112e8685849a902b189a9332c43949f9331cc4c43f89f1754fcab92b29225c5b13f2c64348323e3383b8511621523f97ea685a8a112a0734dc514beae614a9195b2d6584bd9caa79172745cd5307314a224628b11422044a92323c418728d90fe9f91f17e27c09f23e4dd533949992e07f2744b96609709548ce52f629c4787716647c5f90e04e8831b2399ca47c4a8bf13eb18204790a71fc4b8b322e54c6b93333529041a3e4a46c8548b52844d89519a70c5399b3465fc1788f086274c99332e661c5985293e13d3b)
(k 9 27 0x19a14d4dd4f16a0899029a889a3e13f335211061125a95113629e9584f5214244f4a10e5256a49151354943092e10214f4d49ea3e564aa9710c2454918a724aa2844d211175ec2d9011061d44252313616114a5653f2a626c419231ca9a84053f24239841a4a13ea28a488992e95a822a644d312c64ec2045c53f22a484308a116a274a88e523e26e3f9454a46b8234529091ae4ac6ca2e27a1fc8a9251ca514849314dc1b2528cd2624549292b28e4189bb0e11514a9f8cd24a4849892b137212b787f25c26e5597f26e20289a826dd172c651c4f53528a0e69583a8fe4c46b83f8524958e69f90d11725cb1945262b784b8d720c1ae55c7f22e2824dc959452625dc9da7ec392509b23c8114d07f35d4f14110224c448950ee2949888f32245c9f897151334419012c626ca293b4a435c5a8a92564242592528a4c48998f2c62ac35c484478a92c6494c793b2264e9452623346283b96a3986b8598fe26c2d963262468548cd13a58ca516f25c256bf8d72c64ed471291b24dc5993b129334548a528e25c9291353d732469981fca794510629498a6651c4f9621411fc9a88b94a5144d89f2522c4bf))))
(br 93
(br 82
(k 8 26 0x1ca2986f13a1146c93b0b22ac928a71362a49b89511621a6c877366144508871562521da3e4cc978978be1731dc395335bc2422ac438b9af64351f0be4cda316363c22c6f08910e2541388b59c830d90eea78205290d922c25225e53d211dc5089b14c4f0b78a64a4a89492624dc5497f1164f59316f0fe36486b060ee4ec459252ba4c4908909352ea8f96126e16a2746913b3651313521a24e17c1dc6f01f22c8309e254a78860de4345493513621c898144691521bca79412ce4dc4355722ca88378aa25420c379ca156504b785524e4a4d906f4cc47c5f142a990f05a8879162a4a7aa64c4a08ad13619c53c449b208c2d87f12a0ee53c2626ca1e1fc55a6621c49c545130ce16c4389511643c8f9634ec5049b90f226494949532852b)
(k 9 28 0xd250443c8f9250de20c3e88f14e26c29ca082d3021f4a903f1363484988f16c2a42823395a3b824c67116a689a8aa2a615aa4a120fa6c902112a882a49323e364a485521229c4189b0d22e84848a9025149b8409162544d4a7304484b504a9152aca984d0862b43683f0a21041683e8aa12a1b46c8b52ca6649b8551d4a88c12844ac849212fa1a44d94511621c228a7049495902654a11829a8408ca102368929092a414221229c4788b0ee409491d49794549c102509091162a4a28b553429c9512b135484ad15328a8f8478ab292154849210da20c3489b16a2545d3940ce3048791f2620d447c8b0e5494848752045386912526c668348811824a8b55641ca2ac524451cc4ac3f2760ea2e6558a7aa62569988b14c2a8950339564984aa264e81b49d09d4cc1891f24a1042a9450fe1f46083f93721e1bc3955309d47c9293511e59ce50de52c479310fa4549291f20e4d4879531dca48b29b2408cd1121261f4239351ca364448cd0933041e85695645822c7287d1124988f1353645111f29c24c958e51212049a8510933048f81dc458431844095a29c9508112a41822cc112643c3f86f23e594928e511e1dc6c8ab17413627472a420e42c8ad09229c2d83f0ba2823088f11f254ac895a625448096a14e26a2542a8d958c19dbd30213ad589ab0e594a28430de2d4928c12a250a5205cc4cc2a94524aa088722624c7707e4e88f26a1fc13a3b95213666894a3e1264585947d2aa1dca288908a1742087519a5645594d3648114e2d50d))
(br 85
(k 8 27 0x18f129292494aa9452fc9891521a26e95854aae1ccd920e2623651f0b629c928ea998a72fe58439a2e4843e8811722244a97720e4dc5495724c8b0cd5bc4252f08111f0999166c91a4a4448a114a2545508919a4ac4a9215442e697855d532fe4792b3944a45054b2021bc8992103f1ca0fa364990de4942cd4503949286106224c22a5e998d248473013c8b8a11660d9394a2929262b7a6624c16f45d2f25244c9593717c4bd2507e398070c261c8115323e4bca28e52561855708f83e1cc9795758c4a91514a4e84e8b789d2624dc459210621348a8550fa152508998ba1ca3a86904bc72ade4c4ab90d2424549d0979ca454a90774a4b092b06b2b48107e3989508d33430a97a6a2265283a97e3383b8411524248093130e13c1f86f33e274728950c21a4b79490ce4bcb5)
(br 135
(k 9 31 0xb08a104988b2744189b276202528891092d45689e972081395450b55444f49291a584264cd182ac91f04d1b24044985132a4bc1946cae20ee84861182284a912a153204b09514ac4cc928b94c44957d1371714240d9424be89b45c26e979ca2249d91f404525610e549c188512ba2542745491f0aa508729954ac5c85499a2d416120c812a6334598a12942755107512a6082de59a924bc5a88f106584b89812e624c4a93b08347c1cd5d4c423e4ca8aa69150b31170509512ca184ad8150921346093a59845c184b34543a8b913229481067c7528a4e9250b31162e44c90260456aa614b22c5b060a2a58ca985d125294a294d1554909d0294b329a1342d8692c62ca958a5aa65ac9d14d1ccc0a921b432ae60ee2855708b2541725989b12a10436819056284478570aab088112a404988191664f4ab94524a5349d0a588f13aa4901262494a893d28a2e571095a66ca8409151dc2e44e88610222c4789993a2b47f09d54c2c6408e62024c926060a9e04592727449a929996658c2da760d24191f2ba0a145c52c3985d0c21dc1e9272041029292b2ba184939662662c88323e4c40a6a58831261252cc733563041e86107358c604408b92da534ae85522c275270a5235490a490222ca59950d22929897d2ca5643e9850932e44797108b234aea2a6c89985087312a8b96a10226c368a712a24cb88358a71253643a8952de6084595a2c21e4b895112aae829c8b1fc27645a4e14a5986c8e60b922c99045aa23b840849982808998b322e594c887b14e2644049309355c53c8b14952c6c9250995449d0c994b24a4e8d905c916a88a51828f83b8a69325a9ca0d92e61d4449022643485915a2949d8b514e12b22eb992a55c8f88333529)
(br 147
(br 137
(k 5 9 0x47cc14d47511e504604ab9320fe508d90d945c2b52f)
(br 89
(k 8 22 0x3f84f89d2122e4212a093528432902142418950791524c8399091ca1ec4c89b1060cc771290fe2844a8ba13a8a9251954d4604e50755ec4c89f0ba508aba5e1e49884f99a468959ab14229e3b94a0be27c3947f0dc1fc8b1371b25142a692a8230aa68ac88d4d4275750a922c1524581e49d4a45092f2942744a4d92641cc6084c9b24345c83f94a0c41bc6ca5272a922822745489f0ee33453c8b0a53641823783f9b20cca586109d29c2849919a2552913c1412049d21a26c528e510d264ac83126a22c668c106f09e0de1cc2789d2841bc830be28a97841ab24341fd351366c8ce1b24a4a11fc98945172194538ad19a2522349d03129e1984e8ad5642845d0a4a620e552d410c2404234331dc2348326a152458990d919c4d19121a364a285d0da1443c8610a54a49a937076194669211825f82641bd2f326b988d29a6bc2f93729627d3b)
(k 9 35 0x25229a0d24049a87d524e51311d497894a421b24f8e60e6418468a21551cd170c1224274ad1292645284f96a4ec4a8cd1370868ea4949a8548a24c55325613623c5c89585f89905747caa8b9b1e55c252358908ea52c4088927c6692b14cc3aa617eb18d21fc47c1a41f11e2fc5381b0fe198398c10ea0b51022244789554c5287513a348620ea2646f0a714d14f2fc9d16a8b85b09489aae64f43041b28a29a5c860ab235e5396912a8f8a48c12fc548868e5252334990bf5041fc5fa2e1ca4790611254c9b8418584750fa2e49589b2ce55cc795d09c1b9cb15a2249b9930f60bc0f93e1844e86714e03ed784f8de1175fca09292ba59cc39372ae6bc1789d10c2783497f23d3b0430608a993aa49870de564304bf14f2d45248305f8fe30444886334694cc8b052a522e4549175fc0988d22ca998f2de5342fe1490cc7322ca693a22e4852f0ce17c4f8ab8fe29a484a09170c22d9870de2565f80274cc8b20eb985b07215c448a78fe1bcc384622e1acab92b30e3942d87f1734cc5301f1d422c3781cc8b09d5243fae60de3a89f2de4bc54cbf0a916c338860735cc5c89514a66c378e52968f81fcb521a2fca98731725bc9789f0952248303f8b91124199a0c26c8228792041bc4f92f23e11641a761163d8ee023ca492f4249095d5049e88922a5143c86d2524d44183c93e1ca6c8c11cca1)))
(br 82
(k 7 24 0x14f5cca08e52ae2981dc16640a52a7894a822522cd9f040a5247869202694b4a9e4d44a8b519a16c9e8694c42ae29eb99674cd210198a89b2574c183d1023354f63c52c53d7f30e3355316d11e4183b88691e8984a5331ca44d631614ac4ac0f93d22652d07041b1e26ebfa2e1b25d467d4914945c2b86cac65444d50726253c9f0729060ce9d9132ca4dca28d90a94c51f10e458a1)
(br 153
(br 69
(k 8 26 0x9292923c15d10c7f13644cbd96b1b254d17077172138498525772e6aba6a1314dcb30b322e46844cd910661d670a592609b92694ae64ac1b89b09913c1fc948a24f4ac8a928a59498ae6534958ee1731441b07f1d4144b3033554c38470cd13a08e98901172304498ad1521528a92b36424c3642994d19a2545489e2da9e14e1b24d8abae64c4a68a4a4226e958a492130666cc395529a1d4409372563f8930d92cc2f11312514e2b44a8a916650498849a2e44d3710611d9f0abb4e10647a761294dc4ac5cc9a92b4a4a692122a11e252b9a92a7854a820862d86c91a1fc8b8de24245c95913276514ac85746699f5cc9d88f1264552941c494a9894a1a1a4a083094b45c1852b24211752d351170fa53c9090d0fe22449aba1531a4b509913666828245c993649a9152a4bf)
(br 157
(k 0 0 0x0)
(br 95
(k 5 21 0x1821448094109e264308690622922e89a8862e49087515a20c4481b0d616c5a8a9)
(br 65
(k 5 8 0xb314e224348de1dc8388f25260859a1a5148388911e2d47f)
(k 9 34 0x15ab794f13a4a41449912109330430931226a588096a478a0a6e204598524a69412424d44c8a586110d2a466a2e26e9589b92915c305070b2a522eea596310d5cc90859a6aa78549ca2e62592602b56f5cc9326e1f41dc9d11229c9489907a399670aca9e4ac9a8e5182504c59bf16f4dcc19132ceab8b50d63f829ea581b898866b78750751648f26e4ac408b33640534dcb393520e22e3583f93214924dc307f08ca3849aae20e1b82b25e36421ade1a45f094a963f8512824f41799b2f6304144b337e1947292b07f4dc5388915a0fc979263645a86b13633826c1b259a9645c2f84e91e134449350ea1fc730b319c5389519a2d44f0302424b32262248d1fc9785391e2e61985d0d209e4d8549b21662a48a89526a1e47285f1b223c811292641dcb528401f59d4b04f2cc8b85f05648491a8b92524253c14f2ccc14d43352913559c4c84f16a394478fecf8455650ba53c2e65453530268c4e84f28e55cb391726ea586b0d26fccf90d1ca2d587090a5e0ee364b307e2385cd6f20e45c14211a4a4d28b92625149286508a5649d1ccae82a653c793649930e0f41f84088d0860fca286508a174ac89b132c083722a1b2278514408e6338cd2cc284a912a2522e4b090d30e4dca70d623c3b8de13623405690924c8691a8b87504e334bd886a5e55cb384f14213a3b84d9b22e45aade2ce37803e89e13ace5349b25668cbd84312a2a43398726ea78b612927422e4a41b867274ab85d24a3049a8e50ca398cd1b20de4c89514916f6dc838751026ecc599b26e0db8a127a53c9909d1f41dc6117755c83ae613a9b80596622e608fe5eca984724c17c9494f08e1dca588f22662c869b72ce9781cc9d1b24d45386719a2544f024ca91ca41c8b85f1ccb2935086152278671823345a89b9b261c378471ac1930cc7f16c2824d4405292cc4985b11e6dcb395326d7f)))))
(k 9 26 0x13e409b21d4c19631321a4c89550c24f43b89d302424a09530510bf09b55c9d8b334661cbf9672b61fc4354f5045c90927a54454c59a6e9286ca9a13a4944a8b50c22a4264e51828f89e91f1822cca7935514b08a789294f3648fa623062e48996328a8a829e2e493205210728398c136492ab24c44c577019a924c54f09f59c5cdb10ce2a2c28952422fc1322794530a6ac5c88136e07cab9662b2609512ba29c4c94f4d43099322a514908b32ee254338e524c55ca28671ca2544e86116c1662fc66a9e564a293112a24c7709b16124a26c3494f0a2298410b61843b9212824f46043717e2cc33a2e06611c2fc9330e5fca9890a7a27ab39312eeb184f8a4a9e19cb19674ec2a21e44a92626427d6306216c2cc4a9821822cc6688f15a60c2cc572c6264d915759c5a8fe2fe1595248b9852c24f4b193e2cc208890ee2fc9890622e1fcab8d916a484a983d19a2549b860ab220c86833a762aea293147d29))))))))))))
(br 88
(br 117
(k 9 32 0x4493e315030fa14c8690711a538a313a10326e51c838893049490d2d45486312a2ecab1325ac4b94f47c1ac9e8a695f2d651c5ad2348c81aa251d0d15d58c838b513f5ad350a2a6a5f4a8a862462069889227e12ca193a08f4d4568bb0da308a78a74f51f1231034d447c5394f4c467246544c689711eb99072d61ec40cbb28e50caaa6e13527e4f95f26e13e918c54a41bc4388f504116338a6afe99843aa60479766645f4cc92313a8086d30a29a3a89e94a04ea8a634a994f1221d559434568c540c40c318ad2665cc0ea6a2be949472aa9384f8b7898a8a1d4c286d2a250c5293d26a2ba9ba062829f9294bc51c20c5aae28d89895926a8a97e08693509f4f43055d13a2ecab0da254b594f1523944c89747d5705fab21442fd4129a09923cb894d0929a83a94a1cc49c87073314408ab2cc27c14e434c141ca785a8a713253c72a3e9d8252b888731aac95326e5a4b194716343441d612822667289b8b1a3e2b44e93b2ce53c2995b2de54d0312a16647cb18913144b89b14a4551707293f22e56cc113e50ca78a322a7b8398a725e13c5994f2621825a8aba2648c29d1f22a25c156314729825bc398f71524543949713a1825a9291368b8a7889a825d820e55982518999171fc47d0313e49840c8b1372ec1328f92e28c4d44894e24e998812ae24c9d8e51661168b8f72e450845d730e528445c6f1ee1428a84993e4fc26e8b8ab2be28c9495b13e9d81bc931ac4d5312464bc5f83985f28e3943090710d13d0994a4e51162b42b4c1135404604a29562524345293e13e4d4bf29c27d6f09e93517e5c951132224488a10d2564394552025744f90d1351d49705f02496928e4dc30875394a71226286286f0fe514418b489f2248389725426a539474c51f11f21a8987b89f2ccd3)
(br 147
(k 9 33 0x28e5f84f94120c4795b29e4dca984896648c4087322a2d4458a314e44c5084a8a3a3654ca289f2fa434a2a8e40c9f95323e1ccae881a1e4dcbc898afa2faa091727a2d54d0a0a2e4ec8789f11eb487bb1e117166a091f44c3dc5391716a5a427c7d2826256b05a95527e5154d21a91823cf723e32a4944353711253c5753126654c4951720222e9e84a92551411e8ba2a21a5ccb093d4ec910811254349e945276006538318e623c9985148143c4c52326c07f14c1fc4694e23c9110659ab26584fcf70cb45c72a5212522e504998b52e60b65cca726e48c23d291760c627cbf32c29d1f06d1464cc4197323e8982765384d8f745c5053f24644c29c5489a2462f84f93369c948a11b21b23f853a3e2eccb29a24891853a6e22c3994b1064bc3f9732ae40c948a117e44cb31329a9032024f4a391715d22e8792926e0ce8691b0631cc4c4d906328c9a89a8a6a1a4dc949453dc1ee3e9020832fd2b10d2065d84792a21e5984e8a9a2e2525d8339170f443ca30a94342d84912a2449f07ba8e2ec8f8ac83193d1121dc5d88a5f89103197e26c518732765a83a91743c98a4a26e40c2044951729a4dc5d90d0a34d49f10d2d427c8ba5213a3d9330e61548d8a6206539961fc4594a26628c538a11bc13a0b540ca2881963494a384ea5616a9f97e06723c40a6a184275410c12c6538274bf15427d29226254304b313d2a6494aa92b21a4a45991345c45c7309117e28c4e90d46c29cb4941262494959170afa82599291372be5d9ee21a61494881a7e4d44089516626a29ca98b314220c5193e9199622c4c90f21c26e0ce10220c9b9413049f10e10e5192916a1cc152a68b52765049488714e2583dd414accb0cb46c1364f8a91ee4ec9586f14a534491ca22cc514129a4d4518a731e3149709f2e42fd07)
(br 105
(br 137
(k 8 23 0x4ec4f81cd2b3141b21a42692e5043793b07327d170d61dc1063b8ab8a63dc1596a0c145c5a8c20ad4d4ab94d23e4eca28a32625c83b8f71122b4409610d65142f8ab28421ca78e60c2438aaaba1224b8ad3dc17d6f13563c364451354c45c86c9174fc5649914a22e4f93b0b91bcb309716a2e4508b31b21849f93328a54498a5e0b30e61e87713a4cc21c612464948093107713e48c9b83f0fe4cc2f95647ccb04fb9a63c5055719662c5594d2462ae8f85049a93e9b80d49288727da112e20c3f92f2be3949997626a83813e2ba9584fa6a61c28d4f4ec5987f12532cf710d1962ec9988b16637895ae62765c89725e36515)
(br 92
(k 9 31 0x27a53c4584a4e524c5288d1024351f0930945fd3126e4fc3e98529c252a79314ac53c264b8a4a21c9e89288b11440d152aa26a8687b29a51c529292fc4bc7b92b2ae998a889484a54f3dc9aa5629c488a890617e9b84bd35302294aa95f29a4dc94a62284409471cab582fcad1464348d8bb122554628b892930e4344b9471164fcaa94b2fa4dd4510d5b44354d5e42e24d4439574ac4d5035848f95f28e5f46c93f32a534b196b26e2744dd0d1734ac128a55445bd331354bc8d8811454a44a4c510d4545156d41c4ac41ce52ae52c4594d0a71644bc8397620e8d83957151c4c55314a55427aa2a7e4dc39447d0725621c6c95724a9a9151eeb4813295a8a5bc5f8d928e14e819332360da978a326e1294951f08b206a9881a7e2043944bd031469e9150f6878a7892a1e4bc9f94b26e204a6897151434b09152da4f43dd310de4d4819660a5a5258cb79ca4fc1e8a694a654c296d1ee3145f935171554b092b28e2de8790d0ad45447d031662522c89145c12655d6311f15a24a6c853a2a15aab98145c434aa9732ae18c0a85b0ee1cc2a92220e7b8554d92cc4dc7b89715657c22d072665d8b1a8e1262a67ba1e16620c9f94722e43c1e89114e4384dc538ab13f21cb19672668b95b1662ec879ca0494bc4588787e0c64895712e1c428a8fa8e2b629829a6e14a10e9b95b39443c9b97621e20c4b95728e4dc4b11f25e558879661ed0356424a22e8f91b26a4fc20d0d26225e94887a2a28c434f729c5d8a694f4ad3b)
(k 8 25 0x26e1967b84085305e4ac978cb28e12c5193d47c9988fa9e5c43698a4fc1cccb32e4f456865ac257c4c93b1374bca701bc9f2045aade1eea9827c658ee4e8538f72cc1454f44a8ad47c959560ee43c4e8f749424a8f90325c264458b32fc47cb890f13221c4b93718a8d89a8a9ab21029889ea8a5042789324a4a49f85ea288d2a68793110f2b42988ba5627a729351cc868629295144493b29c5692b1ca46c8693522e24d1f13a12545c8687d19622e4eade1960a651ca088b10e2794608b93e62a9622e21a2523988722e46ca383951b40ca71465a828c9f1172cca78ae89f29ca58ad3dc1121bc3e94126a434239470563dc494cb27c2cc832665d8538f708b2d48b8fe23e4b84489d11f27e1766595d12e12e8193e2cc8d91726a5f94a08692e5d85d90e2fd07)))
(br 98
(k 6 28 0x9e853d034c4b09532ae1dc439332766591528223e9584c4929ee5992f30e3049f8752be5bc9d840a562645a8b314a24c9ba624944395343c8d92912b2ac2cc95a262de46c8794d20247c8a9292068b8e511625c838b9)
(br 131
(k 3 3 0xbf29e44c364b9)
(br 75
(k 5 15 0x13222c9993116623c4d89289922e434d90de2d4518a70e621c55913)
(br 151
(k 3 3 0x349314ad3b)
(br 139
(k 7 29 0x5bd5528229c1369991e1cc26c752d254cf714a50c9b848a5626623c830f74544955f09b4049e91f08da4a404959612a64fc8f94d2be4dc9e8a526aa78bf054a365650f0cb27c1ee3390f14e5987f11608693a499721b294903)
(br 83
(k 6 21 0x26a8791f1264dc309812464cc5588d8bf08751446cb515621e4d93308a8189ba2a23c5982cc49a2a4ccaf97317e604ae9ee9892932c5c88194a434458e5)
(br 67
(k 7 28 0x26c418bb26c4791b21a658378ee256ab93724607f0b51bc9fa1a53d130b0996c095f113394f704d9ee2ec32d1324a2269b95612a5084d931364254a90f727c4549ba062268f8298bf08697e3647b8fa0c62a87312217e3787f0f744c574b51ca2a4a50494cb15a7b8304519ee1fd6f2362a4728a11b24fc4f93b20626cb321e22c4c8b9)
(br 51
(k 8 24 0x53d252fc3993314628443c23d2504da1e0de26cbf14d184a08731762cc46c928b33dd311030928de87829847cbb1523793e0de7b8298f712a2445493f1dca532c2a4a293721a204518ab2ae24c3993b1224589904793625449a621ec3a8692524ac2fc3dc951dc4e84aa1a658879463043989f14222c7296a05332c5990d0d2394458931820f4a590302d4ab2a48186d13222c598e521a4d8a313e284ab8bb1fc21a21a454911761bc408b30e60c22f996266528369333044c89f1168982824ac9991f0bf4fc535034c44f853d6116a46cbb8f743c27d2913355c26d0d32c20221e5f89f891a06624a89252be988a3a822ec156869ee4a4cb09897e9aa8a13f29a0ea8685f0fe5287ba564a49a88b16a45455a6e10d13e23c2a5330f762c3dd5912b5bc23d3722a1ccb89968980d44fcab0b61cc8691309a0fca912a2048f88b3047d)
(k 9 27 0x2ec5489f3dc878750cb48c6c83ba06282a68a094d1ca40d330bb21e9483b8a611e5a84ec1dcbf13e6585316a9587f1161b24fc23c3a93523c5284909127c9295f1dc5185f2762045583b8e6073454a295f29a504999730ea274878813dc27e2c69a8932664894146c9484a8bf0fe21e4f929156959969887b9820264b988153c9995d28227c518734c45d8612ae304509ee1bcb304c52527c2a4418370da46c4e89f13b11e0ea99a1a6595303b95227c86a7e1ee518479561761384a4f70a94d4254c114255c868fe2644584f832d352565490d2fc5bce513340c52c4f89911e2a4ae97306255c3b8a12cc9b06d0a90330774349b07f24c2b286abe0a91fcab04b0fe2f8309661364789593122a254a797665a2604e97e264609661a4408951ca1cc518b51424ec10f2d657c519334c52b26a17c0954acf726a3f9230834a444cb307ba1e5290327a21e22a8189f23c40c4f90d28a48d590b79ee40c9e87b91e928989032fc1ee23cac82f254a08410a617c5192515f43417628c2f9311b257c8783b9227b8550e63787b8bb0a65293d1669d99617e4ac729472be2d4518a1276a788e0d907704588a6c86d434bf27e2849d881146394599721472942fc370e653d1f))))))))))))
(br 107
(br 82
(br 95
(k 6 21 0x24a92901112428492863354115114450559172202524910e22829881dd0d47c47d4d09d4a41328fa6a21a495210a945c34893)
(br 143
(k 7 22 0xd20d65c8a10a134c4889308b2a46c8909122ba4a4ad0b51729589d15d15d45c1528da4a2365a9961162449508120226a4a4ad102124498870b65bc429122c6de85d08b64454845af6908aeb0e0712a5252ca2524d4564b525e2a42d23ba42236808911721a683a1a2ba2ba9496909e916c393515d5449889790726a5150d4ac14c2053d21a4d4a48ad0b65385392b112144408710ba434229212021f457529254bb)
(br 151
(k 8 34 0x1b12929494328e5f4a69352265ec959a1149404ac84ac86a82b4850b32142a897909495d26a4496a1024ec8392b2ae3887294e244bb1724949881dc4494303b1a4838a70c610242832a562bab484090120e50c7114124c9889124a5d8948e52e424d3503a933394498d30aa244539a332a5e4ae9252852105d9134ccd9050a3628225c9aa42564899311325689e8338f70a22843a8d91222d4569311063acac89b202484850851dc499660b5504448d909e4a44e869a424042d87745c03e8c63d8872ec4488d0ee13c4b8931b245c3792a08693a4840bcf72ec504eb14152448931163404404d90b5226728a49332ee52c489212ce5f49a95b1b24dc988b51d616c46a362648b82796625ca910d1352cc489211263644a83792514e364488a12ec2425d9690b34f44b89915a234810b32a4cd08516a2a48f)
(k 9 32 0xa49732da5645089328a5844089da825e4758b9a661267b82a5212668991b0d345c32d5b0cb4dc39451caea420a68d97728a44c9982a9260a64ba8626e46c8ba021523dd31132153226548d32424cca8a4a41c204ad13522e284568d32a22eccd0811520469524a4a993a394498310ae0f4448a658c5386308a08b1a4266339421c44ad3b0e518c3b8ab8561ec4ed47129242838999525144cd131b2404988908a08810f645a4a0a6539762641762153b1a14ccad899a6e3025489995d28218ca6a862427591313d51ca29011214c4485250bb26e58465a9241c3949099d2b41572ec42a4214c48513202494242899812824ec988374aca49071dc6f094a66574388912824c455d255641432a64948b2ec0e2505572ca2b4508d317c658631d63dca38a914e564cd0584d32564a44c8691262853d15a494b189d2962a42d48b45d5f0810fa1ac418650c61165a86588b1dc4988095258c7594b43454422c3955728e41cac90d1d65bc7b8990909265246c890a624babe0ee5a85b1211424c48506f10a8b8a89171522785aa6a5c8548811ca16a909412ba1a64b8671222364cc4c4630f72264cc7295f12e12e69a422369b84096f49412654a1a0673dc4b8d92be1b2898931dc26672a526582d499a423649291b2fe1d43287722c2a5071212b422c758b5126244568418ce8b91e12b2ec488a90869354ccac92908a5445093106f504cb0bb06955c3a8d912e2a49b9011224c47b91b21a4d42786f22c34c4585f45c57ca71324a811637abe39422cd91322445a89d042899102254469211221ec4585714e284b792913a4c49babe364d30d31b2a5814e4296f16a4c49babe2a48d8eb2e42846989e3dcb3))))
(br 148
(k 9 39 0x2a2135484d30e226a9884a8ce0ee8085c8b65a81bcb504496a4c91616a5986994209922c930b696aa0823e276379810c6224ac87117227ca890111e6996a20ca18931422cd7d04588711e24cd30992545091f3640ca5c93523421a4ad510925841c4d91354c4a0845a421d48088912a27c970930612a24c4c88545352425a92a09a9264c8b51ee1ec8b13527c184484b91742644f92b2421a4750b50d28683a8695642761d4ac88b2b45c8d904e22e4985d5f44d48d08d91a5999a17213734c652fa5642a85d0fa584449210ea404469ca09504a9372d5350de3483b85b07e1f48929211656847c9524a5081d49523c16a909152965449894519a3644495d15a29c99a5e0de868348ad3944d49297d0ba4c4568712e44c5592ec0358f72548f8631bcb514e26c45c8f11a24c598a10a13642f89f32c0499323084f22a5645c9351172340c9b20f41892121a2964f84911f1ee22e4990d20246c599213342e47d0753ac2d8892fc292594a289708217c4f4808a7112434bb63c1323dc932fc2fcd929a22e2d51f0bf27c5945a90117e4c5590b524a27c5f8a8ab2364988989660ee8ab420610931125d89f22a58cac8bf0820c2399612024c4695f42621547109c2fc8d0bb2841dc2d55928a4547b91b32c9d0669424546ca2a5249e94520e25c2e87710e5fcb791b1ee13c34c7326a1bc8f89f24229cb90650f424c5b0cd1ac47c2f93509e1bc3dc970f63083989a99a57ca08a126424c670ea2241cc950b912b22e4ec5093533422c8ba3e27c538892b42664945099a24845c7332c2e42e4972760c43a8ad09219c4488d12a7281889f2026dcbf89507e3dc8d8699652cc8f84f22a2b49d10d14e24c18849112574a086713e45c4a9211422b48f14104193a728b914326e4bd33145334454a10e53644dc8f0b952453847a6a3a6104a495f2fa52c329871128f872a4a28247c4489514e29a9989991e5750d2ec81)
(br 154
(k 9 29 0x22e27c458a92823dc30855cf72761ac49966404448298a908a404989512ae19c7b8970c2574a090d3644cc2452b21a154339912c2404a8845a2a4c424d2525e1373648b87746c8f8eb2fc4a8e50cd11f2a4cb02f93323e16c9283f2e4458710ce25c8a9752b24c51f11f15a328550ba24a7290d12a4541dd3311f524bb08f9724cc6b0ad1ca2444b8cd22a2548b8d31bc28445837a66808978b1a4a7b88f8b4a5e44834890972394a70484998830a9284484954bcbb1164044ba8222e2e28f8d3362494a08cd1332924948b89b1ee2242eade0924a90136422c9f03dd332921ad2f0ce29c364d313e22cb30448d92661744690127a58c1a9170ce5497f0e624a8f8449a624c5399640854893276244a486914234c504ad0bb29cca97908d9763dc4b90d2821a4698a12a22b42b52110d454488ab9169980ba5c949065594811164346989b494395170488de1023e99615a4f83097e19629c4592a478b508107292e5c8cd0b912e4f8988d24ec08a66a3e0ad3348b023e3999a308890fa1a4278510e24a81263086b14e0e46c84d12e568650ba2343e8690e23381bc7b88925e3b88b13e5a85c92528447d011732aa52c7b8ad14e1ca4986919a488698671164784943d94322e1168d96f28e4bcd923e1167597e0a591b22e4bc99832a825f9013648f8731ca254ab93b16a2044b8932a49904cc9289528218ca10e2564868912ec568a09253644b85a91645c21a5a4a497d12224c9b8d912a5d8a122e8f80f4a12044c8ac8912cc25c4a87291e18c23c770be1a48f88132c32c5a8899224f8388991b227c59a620292279164c94725e47c339b25bc5d97e0772564a8bf22e12a1264095a1f44682354122c9d89f09f32c32ca711747c47ca88711224c499090a3e5bc4f84d8a21849888f89b2445994107732cb533475)
(k 9 35 0x5f88baca2844a834c544b3292ac8428f72e43088fa022841165c8b324c43452d1729a514a38670eb47c514f725e5f8498850c22848095d12a34d131134c41171ee5f94527655c978eb23e1ac869130e625d59126549320c0a4a5c9171122544e8a92c2404508ad0ea2d4e50bf13128e5ca561222d45c8a12c2254988378b924a868e51a4534c094b0aca9284859a6255c4ad130994042650d11e29a8f89ea8a1ca9290222e12e23d3332c4357d236454908bb1252de5744593125645c4c85993e4bc8d865afa524378ac93132a5d4aa8b790a4f4b388b99a50c849512ba41c0b346c994dc97849a560531ee4992f0de9985b1492fa7597e2b22643788b0ba1f43488f11213abe9a610d2cc95a8a1964a8468cb28423446cbf2562626695a2562a48d8970f744c978525253ac2d8a115a1964a9170cb34d470978de32ca395915945c569ca4845d89e8aa8be908a72fa52cb29332c222c50d5326e27a8d8a912b2aeb780c65089d3941d4550ba224328cd04e8892425095222c4acf712a5d50912f41c25e729b22de8084e92b19a8695917523625686a8a28a988b282752f514bf88b286574a9a26143424539c12d21f4b6890afe5d42a88b21a565492ec22c49a2e09d17c5388b12e2346c86c93225457c378a911a284cd0a29164247b9265983949b9452a65bc90897a560ee6c91b0ca334bb4940e622e429310f6224ba89534c4e88b0b641c728a927c4841251cca111211214c971bc698a70a92344846993a0cd34c9f0f713e16c399252361f9960771bc1d44f9330d21543b9425fc2e93d0ca26c1d44f9123ac5389712a22c2f8d310916d24a564848693944954912e2244a84e8aa1426c8654bc4ac4f9173344689913c2a6484e52ca242a4897a8a224869130bb1d44a88d2b21963e8551454949889f0a945c284d9132479022924ec6691324a55c34c8b08a254728a90754341c88f2d541))))
(br 123
(br 117
(k 8 22 0x1073049a895152a493e5549796328e5bc5193f4ec1cc8b9320e64f87d1224dc3a8e53045d92329c27cb91212944fc2049f0ada7657ca725e48c3f99a0c525226454a924d83a86926a22cbf0812cc4351305c8811dc3f86113a3944884d0b63048d28e2a4629322529889112a2cc5c9610e219a5288115a5542a4bb16713257ca496127e7288d92525e48c8995327a45c599571ca4549d9311724248d2424289b94724258c72872a2614a568a70c12ec839261ca58c53913132524aa89114a2ec244b315a5082344c8d22cc44c226409662e47725e2aa4289294a1722554715741c204a112628e26a59a6e4a4d3)
(br 105
(k 8 27 0x671cc65925125102468a0a4613e628b515f2ec132598a750427cc10ca2548111e484205550d22ec628b542426228a8492521aa088d15f2ec5a8ba1092764fd410538992aa2745a9255047521a3788b9262a65246595513a2d48a8bb26243559045c46a1210286a822a84093f09f44c469171261fc5091524a434ac8959964bc5390707513e284bb9666686695a0992cc869211822ec4a8669964884fccd0ad166ab8c11225643043351730e28c929331132d4ada760ee29c6f12627e6c8669612822d49e85a8ee988aba0e10213c9e83fa565142053132c2445a8a113247866a5e525351510555345d9722762de4fc8395f1264bcb699a15a539590ad13e5989590e0e60ae95a6e2562e53111e32d290188339664fc228931469585995a12b16a8ba6a1969084093724257c33a760de4ed0d07f18c45845a0e12151c8f0b911eb18a712f2eca5)
(br 137
(k 8 28 0xea2344cce50c66087708f03661ca982f2a429872a2e0fe848729360929ca608851a42843faaa2545049293a26a11a3f9220509334fc6090226a4789e0fe0eaa0abe0a91224095f1bc504bb01d5412ba4248a92532c2355f20e20ccd1162ca57c9f1311212ecc515a11532c99907106184348c12624844589f2d426a13a19d212a24cc849251422a29889992521a3a85188f27e488848b52669b81d44ba7ea08242728deaf9960de6688b12b2cc5687f2945c899)
(k 9 31 0x14a494a98ee27c4b88b2be09899a2ec5188958c4e8989161c42a8988cd28a1f49986111216c4e86926c908ac92522a43491129091214b90d928226c1d48b0ee1a41450d2424681524d8551122b445c911166ca6a21222c9589924c2745490926a4f42a4512424c44894a5f83a82a495aee5fa0e25222caf90e041a5e424a99071dc810c094114e2fcbb2fc8386f29a4d4a2a562243f89115225c4e8ad2622e43192311a264519331ca4fca48d94dc1a4408409725e4a093321223458cd922e284729820d2294b50959362b44aca526a19a4984da8a2521f84d0ee59828a95925264a69570e621c9d92f2364545c92112a2560a94ad3b26623c918971465643488b27e364a514945c7284c96662821c3ba56564a697728e13a21c9b14e09e7283b8870488c613c4b98d21220c8f14e2cc25626cbb96d14e4cc8693d1bce50a08628de5449ea569f829c84a7ea69590b9a76256b7a2e095a129fafe5288484a94a3945bc98a6a11e5990d13f45475041a12564869250ee29ca38e52361f8b194726e2621f90d14e25699915236494cd14109599a3a8fe26227e669152b24942a517117122b78488ea26c7291a27e1460fc9297f2ae54c998cd12a958a083f58c3f895aee2cc1fd6d13f56458d8b09d936b9860859d412669fa8a1ca9b84191e45d2902d5292365294d046564a492526262cbb98d2fe5c4284a72c6554468910911fc8491757c2441414c49291b2b245c9a9652a4669510e229c4988926e529450d24a43a90d2fccb))))
(br 117
(br 131
(k 8 33 0x11eaf96f46c9b92f2a217e4fc3f92f51c909825244d48b0478ea4890113544c2fd1f08f9174d4a28a32264bc9f08d5344c86093a25caa8a090a45445c9090d2ba4544b8934a418c548e514e24c4f97608b8a724cc10a74ec5c8a31160f45751f10a2644b8bb22a568950ee282101152644448733022ed4128a44c9792122a408bf23e10147d293141769094921a544458911ca2b43150110a5289a89f2ba25c4a8a910a1dc8691b23e534948a51764545c96a22e4841728b92123e57489a6a274a2872a820a551cc52aa4042e4899324542be5aa1a15a4689e91f0c623e9090d3044a890a52698484c12844a45288f8949762d45092a1722e8528a1252458868c5264468bf12908b1824d4a71461325a89aa2a54c4d5172264f8458611823145d9331423184695212118a8b98713240450933204cd)
(br 95
(k 8 24 0x27c58c94880880a529f8bb2124f45693147c46d4109ba3eb985395d1769a8404775dc27e4a4929351768f977266b889baa613a2ed2f2e44e91b10e20ca18c112222c539332124f49892522a17427d3525ea4827c3a8a547caf8850834a4a993325e48ca0a422625c4a197724613253886a664bc0ee9b96328618c4dd552a652cb792f2669a829d1f4f411a9793750412f20ca4ab21069a8b1a8229c4d46118226e48a4a26a8a8b392517d47ca995f4842144fc8b21c24a2425391550c9193e8184c52f236484ad9432e65249b8a483d29421c9115922a5cd7709914a8f8264832665dc48a6a2ce4f88f891a5e4849a9765489a94126e57c8693f13546c9086f29a1222a4389252949496627e141274c995d17650c9a88f99a2e4488c143448d092664bc2648695d0a61f48495322a184998a52821fc8d0bf92f0e24c4ad842a865cc6083f20c9b95304490a4882a68daca4849a93340447c9f2a547)
(k 9 35 0x29cad13f04f8ea3342fb16154a48b90ba104a295d26e27a9494e10632a6a2528689487514c4346105193e37827d3d2baa689a8fa60822d291dc14e6693242413e3484119a2443884f93a184498890a226a2e8b91760a71769aa065a84f8d325c1724c8c60bb11224c2e89d1222845a94e2049503b9762444c8891022e4a50988ee4844052927e1844a98a2a407315a40c9e97f304a389f0fe57c4a93329c3b8d314a55429ccd03f94a27a4face17f15a26a2b5633044f49108151c34e5399a29414a4198a8f820c2144592634c3987d0fe2b48196713e224a721a2845a87714a2a427ccd2aa11e27d3550413527c66a822e45fd2912224cad95509f23c9b8a518a5983b92926e47c6290d0be20c3f9410a718a6688f2641664f93626a1724c89d44c4d42054715a19a264b9053aca7284091e132818488d227c3344887113a424a48e50c223c4f96a26e9492e8b8538cd1820ca17c6096614e2988f91222e4182743a88325e8b8ee12e4d86091e2948d)))
(br 89
(k 8 29 0x9f1cc5a92e196488ad18a12e564c521a1ac3091524a24c810772762b4508932569a84fa96668bf45c13e898fe22c8d86993d5b44ecb694e12e44d2f11e26a5c8244cb21a4545a88b20229c9793324619a9d8831ca2b4b692b11e25d0309125e4c82de5fc6588f24220c568bf45d4109f2642052b0a11b297866a7e49491893424060996494b795b11646ca599a8b88f15929cab97f26e4bc418e52562649da5208145c5a8a91b2314419571161fc5c91315a4ac9794a26ca2931)
(br 105
(k 9 24 0x1d49911615d242488690ee2621d4608610750d26685292a1dc80a6a27ac2827c4899a1dc991351f44494e1251d51308b0a73348d08b17615a3b9720990ba669230de958928b543414a29a2082b29c3585cabe5246285299614a4b82e4a7514958528ad1825648d0ee3348984c55d26429d2920427c811d4cd1b221c978a10ad03aa6a4f9828984eada1269481a4cd1dc4a43b9852c22744498a19a4c844ccd1ac264b504f0ee5c87289115a25424ccd2941351820e4750ba204d08b518a225131325253b06706716a898fe2e22c62e4ac99a27a5048692526e6089fa7627a6287d1a30ee438668951225281828f99a314c993b14c4ed1b0610ee2e4b507713e276b999613f4ed6112f224a705f0fe1823151327a294929152521ac5c8a6a665252b45c132488ad2622ec948750a51229090113e0bc868651121f43b91323c4bcaf93f15a1844c8a284bcbb4347294e1769589598a29a908948568c5202ac88d14a284c0a2e0e621c6f0a728a0a72b4cd08b1ca184bb242172438fe0e55148f10d19a234ae8a3ab26085296a176a08478a114a0eeaba268389097d2e225ca29370d632c8996514114a29c8f88b2fa282508910fe0c2568b9097534404b511a14e60832d4119a2564c8b95c4226a093d4851708d23d09)
(k 8 27 0x11a4f89a88714e10e5297e2d44a85fada0ee9988a86e15d2fc58d252665044aa6211229c8115f25c398548a726c26d1b0bf424136304668a910631472a6627e2be54c508cd25620c8689528e3953329454d1f2062125f84b93e2824692509714327e818572ce56c8f90d4d425c8f45c0815b49a95126220cb187f3348689f146394478bf4a40672ce9f8a720221cbf12a27c27d292aa24472a8a23e23e2e29a91524248c419552566691b13d2aa51c4190321a4d492a8214eb196d28a19a948848fe22e47aae0a327c55484a2e394948a694a23e45d47256282a2a6e27e26a9288f94e0e51ccac89311a51cb393d19a99a760999412aa13e9095915f5053313e5f449973286808c10a5424304911ca4dc57d2b1815bc92a2e544a291526228c970158771361044788b8de1f49b8c5a821cc27cb08ea2d53f2a29a846ac61fd13)))))))))))
(br 103
(br 139
(br 105
(br 119
(br 102
(k 7 22 0x26e0a23992909f1412b452d290891a41d48b09f3144b9021024a54712926a30894a824dc4b8a52b4b589f0d622cc08bf18a1949323e14a4889494e2529082ea4ed412521e49095a234c08911554d462a361212b448972159244710b2a524d539)
(k 9 34 0x172488990ad26e25c810bf14459d290a522c3a8830a53142fc710b9534aca7230a1a5a4a996f27a2043e9350b89364884bc9b0fa278671591b4ae84d9724541ec9726e0f65f88a8fe26e3584ecb947cb10568429225c84897e1f42d86b0971c42e49b24c14a5883d11a264969350ca2b4869372ba4f84885888d1324e9350912e44956305b1c44e45c8c21023f83d22a25c4295612d27648d4f2fa6244fa421624dc86a820852e4276184b9102172a7a6a4e4728751062725c44c8851569485c8e2242c094d13e504730852720954a4810732ac9a96114e18453c4092214a52491a42122998498bf12a3d84092124620c4988d1320ec998910b61ecad05694925a51d2918a4e4ae9335042ad6f0ab17215714124222c3f52cbd8930b60ecd385320e4bd4f26c868b7839ab214a55aa626a4849c88b24a28eb092325a5bc2949b0ab5ec55c244ab54c1365ca661722ad0d58c47c2e48a90d2f62ad5929e54cb10730755c48c8692721025886713e1c4628489632e45c4b0963136528314ab2c62e48b07518abe85849997d12a458b928ea689a8da26a3c82ac754842b414a39956a084a8b9434294868b913e184a389e95a4e44890a9d9860a595d21a29453a765885ca6a4b4909412fa4a51b04e9621ac5591b25a2644d9550488c24bc3993d10a67c1cc3c89b29a1bc2149f0e2504589212943d8b78ce26a968429729d85888d1344196609b274868b312327c1e84f2ba1566c87315a156296234d90e69a8971352942cc4d89d0e2294a697213e2e51f0ab21a408cc8b8a4a564a69812fa1ccae92f1328c89c98a1669083c8ab30c5845c94b1322b2c0a5a25a2726ca8214a4348544c244166b29631ee6147293d26e979470a70812cc30d0d4cc4b8a08528914dcc517e0a4aca5295546c1c4294d953420c628ad47c2644895529a3152d2721332b4a38b31b25ac488c20892946292d12247d210ad2e509))
(br 123
(k 9 28 0x10a274b39365689d82142b49329e1025297750c3692d2422449b2e42024d8712c24846b0991dc26c9f2822ac2b44e8911092943d8ac8ac90a4c94112f0a790a49529080902a099a2662822ba55ace4fca78ad13a2645b0a09610d64289b29ebf8a692913427a42a4629622ca09290f627c4e93912a494a79b21222941c4cd10d5043344d29aa18aa8ad4b4b3084ace2744a85f0f6334a796e29e244a688315a1ec8096110127ca08b70995b45986694a0ca848398ea5f8598912822ad350d905f0c19368696126a54d3b25a136a78b314f2444bc7b1561342d901232588950b617c9284ec9b0f63b84e8ab27c3f83f07b2cc1d5990ab62c4b50d2c41849693215662813658a760e65594f0fe05ca586b10623448ae615a66826d3b31c26da70532e40fd7f04fb4e276dd8ce242a1831d4112a244b08ad25a334868b9214214484812941611ec910b32749288511a434639092822249d9470d21f4528b91066c80aa3b8812c472c7526a2543c97d13e214668a098a2949094d25c1b24090d25a2945993912d254908a08b112a25d012dd13)
(br 131
(br 132
(k 7 23 0x1410504e51acd91864349b93929e4b43b89333e5b8a715619442916112488bf0f61322051b13614a1362ace510a4e4908528992925e49cae2694969852b408d1d4ad31c2048092127222ccd1412464e48688b0e2604969652c2204535212e2aa8b293d25a2b4c892114d5c4b90850c729cb192d08a30c5f8a52722e4c5)
(k 9 33 0x16226ca09570a095a8d9652b258ca696b0bea36505011ca5784da6aa7858a6648c254808ba1364182bd4f0e62149116710a0ad59cb903364c72883264244429590b246c33883326408728c516c3583f885106a584556309129c429162023943948095a1726286b2962424088b10611626c8c869236274629224984889a9625f852cb92662645884c9163948094112a16c9186b2dc314a389115a5584191b26e52c909352320c52c43589b1561c53921a394489412943a89c9152de1ec3b94712d1365c88514e24c10a4d95a252162459410fa4a8a485894a8685c9222bc23e5548b25a4844985b15e29c5692f292504730a71232b4c718d08526c498b1a8e55429cc50f62e49c97b1222c4a68ab97b33631c8b141162294bdaa612946c5289cafa31c8695e5cd4f1734d45584a867266264408912aa51c58d7b2de2b45284895e08b254d917e2ae538ab93320ca489317b26c4e455c734b42ac5796115a12252941214132458bc9568aab2618558468f22443e88917e2e4484ad1011b43882ac911d48682b43e8c50ea554ab1164089b01a4a493d4052917e434aa89121429e3ba6a052956a185d29e4344051b2a65949a95e1224f4b488fb02102429630d246457929264cd05882c5332023b9562745b9631060f6bd8b58da194265190ab4842e49b18a08d4e4378d92d62442ad352427284d98e52c0c252cb116f07752ca09932ac5b92117231d2d0588952ac629712423344688318631c750ab16e4dc9797d18a31ca184aa822e44692126a64cb890128e2426195d19a4088084ca5a4282acaf29513))
(br 137
(br 88
(k 9 28 0x918a6872aca5cc1f5331869c94325e2ca5652509d504394a516e5741dc27c914d42cc6702945b4d4811232722dcaa8aa83ba724ea1a13a4346d0ab06d1a4b91354dc1caac8690ad2724889d0570a619c5509906b07c3e8c304ea5e4e41d5810fa0f4308c314c5c8670ab2448caca28253c9ca4a08326c6183d25462852c48ab25a4308ac96630c8c8da2dc52ca69812c62caa09594cd2d0ab13227c4194116f26c14d231414cc63d3f06752c5b8fe0e60f413e2723b9560fc4894f26625e339432f6ac8a184e2863788314a14d1355653b26e504bc86b03d594394ab434122ac8731ec5b83982983d0f61121f4732865589cae253c5b8b9a4a46436859106b584a84a8710d620c5289b28653cbc8913942b0191361cc5b93a1062441e972579362bc529592c618c2c95d2d227c9195528219ca589d923244cc84fa6e4d42bcb91370f43681e89d1fc40a8e13653c106578928f6d88998e262ca589f9412964e4bfb964dc1dc4bd651ac1dd471412b497139282314ca8910574af5645657313915e489954d4158c993948c4d49ba96272c084fc5b21a13e5789918a5056512e8089d85593530a6644e86f14a30d3916e20c1869c8205933564d4cc99f2ce4cc33963534369234344342b09ab162444195a0ab4e46112e102358ac9355ec1dc72a962b29683697b53c244d39594941dc25cab15a314b947c0752ccad0b926a3b85316951c5281745649516106a14c9d8972e5350e21d425ce51061f452a720ee92852d712b24b49d3321614e4276acae6868594ad172a183944a95e52c4ca9e2865745fd6121a12a43491a7253c5b93b4dc2ca9c93f2ba8c8b287d276264da98113a2c2ca925504d9)
(k 8 26 0x2029c88121224425472a3230c928c515a21458c952aa564315094dcc189b2324bca593910131c4e9250af12523456a8e12abc82ac854cc1654053b5842050d50413a15e7289d99a4948d4844e49088524a2b462a3e242264b914b0b315a8492f10630c579252725ac86919172244d91411372442e8b921a2cab08692724852d0579124eca788316e4cca39692e216e2cc9081912231c194990c230c27648902073296ac9332421dc408ea5684893605b4ec5799a2b25048f85d13e5e4b49392421d4caa5a2823e90d02692225c4c89b2e5352cc813643c9792e614c9994718a1f44489d13b20c3187f12a1b261897061a428f8599252142765995e19a2143493610211290891394364b914109d3949a88143426c25e618b327247c19caf4ec4e8c527ca5))
(k 8 20 0x12551d2522cb126624c3292d292244b084d902272aa96f2f61b224c4f0a717e4dca1852ac2428408b14542728c949099a32998852d2524b7a5eb994714748c2cc9904e543554a4a2a2a62e4a1a7a2663b858a5a0911cc14a9e92f2cc869470ee2f65c9630af4b4309154dc26662ca997d32eb996f13651c4344e84f10a286388611026044d8c75941f51525a4184553721a80a7616e2ce2fca513229c4f4b912558cc890d0c22e29485784da521ed013340cf8b12cc638775953b24a8d8598b3937294cd95518a2b45c82ca59a76a689bac25ec2045853729cb584897e1845350125a2729185995328e574c090d46d09)))))
(br 119
(br 75
(k 6 21 0x648ad3348995909a5bc7b99229c5f8ac97255c998a929a1ec2dd412529691f1b215a2e44f8c914a1aca98ab24c31455a861b25882054914a55c258a91624cd2709b22c3dc83)
(br 141
(k 9 32 0x969530e6a086932a2425c88b17e4349689522a494b088aa520e66b8612145395d21a4549292d2d26049d9632aa5845faca1ae2c656a6a1c42ea9d9560d7275270711fc9b0324b183f07a1fc559270d21dc731724d8d71165286709b3dc0ee5c92f1ee1ec569612ca294910d7252294d918a14a548152b092714e58cae94321a5046c9354ecb100f65c9166b8504d72642e8710791d44a88f0102529ae6c89b14e1e44683f18a1745c8c91811c49a99a1163f85726a55ca7925322604ae8612c63148a8b9594919531922342949924422c4889a24aaa805c18c6726e669152525a45f9611362b4930488c3a822769a99a1025686ca4e154b6846a52314b49611322d8568c92525b4b08913dc50429235c3394a134d09b31615ac2045b18a554938714f42150d24624c8a8ad2a417d27a648671555c44ed35334324b92da192948429ae1fc7ba423022e52d1611364844289311a14a1d45486f0e2454309231264b4aa8ad172b293a1b25896608b504274c925a2145286724e5a43e9291ae4844b4bf0f6314e50a905c48124e574469211122fc558a95d4ad2aa3142cc9109d9267284893a2e509)
(k 9 27 0x55c4cc9e8a518a4253b2ca10c4989484799a0b648c9317e20c598669290a18ceab94d49c4d8b930c086966498a52961a4214e525299872a865845c8fe2c42043c8693325f44489913643413e61a960a5136949ca0f2b088696229c24cb71352e42e49122c21424d4d132244214a51624e84583f99a16286899a5254c770ad17e26c5b8931ae2e4998599223249aa5a0b922d1f143059c5c9615949ea76918b32ac264569532c60d497f3366b84b246458568d74ec93848ac654c2447b1621729ca6627c55899899a826243889113354c4e8bf13e1a4468b10f61f4831091ae2144788913e2c45f88b2522343487d19a2d84f0669663f86b8b912a274ab93924cd9056a125b4a18c52c2246939291333245885b4b32e4bb84ccd921a584364b92922c493ab2019564919271924e859a5a1a43b82e53d4ec7294f3dc24452821aa08469026b96318a454aa94d25a1c43d92716525a564919532e258c629554ec081194d714a848b924212f11a2149922a48a664e424e6c9621ee5595225a5acb98ac94110a3345053514a172648e50ad2826c84998a2c4938b74cc26d230d91ac276b78b783f927584b32fa3944fa961663644996518a49c358b10f627c5b90628252d53156272484b712229427cb10b71632ac732961ec41885274938589614cc3c87f09b2a4a184992d0c2264588ab1225c8244b13643645ba6a13ea0824cb7172668528a9314364a7943099935244419551922344f8670b70fc504a5286a583dad64345c852899274504850d924c4b49b2ccf7056c934ccc30b947d13)))
(br 123
(br 101
(br 132
(k 5 15 0x1795c4a79273224f4714e4a09010912049094a52496955)
(br 137
(k 8 25 0x15ea98b326a0fa5596226c4987906f25c7288505895225c348af266194528c524415e316339623956912d2322949387d3421844b81c8a50fa604258930da394cc8614949d0b106f2950104a94abe83954d06f2945f50118a625211250c51d4aa84b0ce4d54104886c8ea9c95515e14a4e869033a7253496a322e25544b1ca12729501242b088083e8b10c26144287912e26a5b839966364404af0a51a44d44e92a9c8b488095e5045ba8e2c2328808b126c72a1a28211a2244e87b0d25587d0892c41d43e96e1ca2989a8ee08f2945b8534649683baaa24c2025489d1224d849496935282404ab0da2025b8931cc404b32044ba7250c9d93325a1ac318b12821e416ca508e1bc25d3512252c4083952125a1743e9330772942954126a2c4ab01f4772ac7509d23c0fa4096e1532ac5052d0da428a098a2ccc9)
(k 9 33 0x730254af09b28e19d252c4a794927a4042e6408af20253c4587116e7285898a1069089caa610d4cc588af0be11ac59932fa65c485532ce53c96a9a12a6c88f08d24c0e6589490d220ca38932021c41b8890861e4628ea2669a85842f87911215c46987204e50e252c9a9391629996f2a624cbe96924212621ac19734045cc72a362e628241a4a11b1cc5795353c46c40a1e529332b65ccc59850f2564b4a7a4543895526a53c275490fa1842bcb10a510a224a78b260c629011411623688f16e24c409929d89092e16215e15e2543387505e17c5cc832325287b10215e2544d9520b12a4330951f47304d8de254630af3642bc494832744958704a8de20c3c88123615e5491910c2bcc508e43ca584e4732522743e92e4cc498bf50c0ab4cc9292125a4e42c86d0ee554a79492864d4468a911b2bc4a84e9432a6404b10929623da76236318932442528d96616e66cd98d93262548d9431664eca982449d22a13a245472720e45b8d90914d4949622862c48d9531666285999208322c4e86488d2025848685d1164d4e51662546285b95211a2a4868e512a2dc6289125caf040a8224a1e929090a02348951224649a94d13953cad89493d13d4d48681f0721f4c908ca8246c469332a613d11420c852362043c8950ce2443589707c2bc7d09715c1cca90a990625c5f8727281e48351c39450c5f8c5484534b1152204115471734cc324b317d4045347d1535dc1a53d24a4d58b29527)))
(br 137
(br 85
(k 9 30 0x1550bfa825dcb395b26a15ccd87b0532c53317231c4d57d07b15a4289cade15eb4899a962e6504a5a4a2e63955308348c9f84053916210aa08c5a66534728811412d62b4808531025744e5092a60cc4c93324c19a998b14342c4ac8a519a4fd350408ad1724e49318e2a48087b0d254c9f8a52dd6518f1922dd211590731591cd3917233457b265b4be8a624ab49772aa2b23d8beab619a1624d4af2fa53442aba1251ecb0a9654c2c49a8853028690905550d2eeb594b16b62d3315b0f648c649532aaa082398e18e1022a4928c715a20c930c92bcb70c92ba27cb093512211a529531351ec929332829082ba2b5a52e648cc397529627c4845b316b583319250441ace2962dc670a916e3248f4ec1362443e845242214e50b12bc498b318e2745c82a4338419ca25cb14e49983387b152254578b912631c6294d10a485550b11ca264ad1412dc0e6588610ea264a99672fe2dc4d54118a2cc12e408428c22c47d09d15a2cc4f96d10a314a0a422425c89132412e589351662dc6287d04a2e49d90d2de1144982b0b12a48f4b40ca12258a5a15220c4792d5044b53312a464464b29335c44b50d2ba13a1c4489412321624a8894e448c8c9390952c4869012342945854116611e4883995a0e6638a08aa2c22b4ca94111e434b10a54941dccd4d4d9)
(k 9 28 0x472464d4378911062b4628b913b2944ec8512e2764949c9350ee2b4628b952c2d84e8ad1733344883d8fa20c5c8c50931725289a8669663b8928b0a822b485594588298950b0a6a29ea09392cc8c87d0d213a4689a8932b42a6b589d16e1bc4b88d2945c81fd4b1530dcb11669c95921a51c63863a6a11ea08891061a43e8a099a14c3397f11a25cbd93b16cd924212e12a5489c96620c5c8e50b3294282598951ca25c908ee4d4628b15341ec4d4a99a9336634d38b72c23144b8c7172a59412f61f49d8691323952d15926a5748493315a4644d52d11a484a089a941404a6896aaaad84193b29e43465c6f1721dccd97305f1acc98b712e2c4af0404a95044e85994a11a5b8638d213a3b8ad1222e41664989d1224648686f0b620c5c8e518a1ca2446912e49d4d09d48424c5b8910c719a568e512e9a872847a1a5744f8b926a2a43b96205315a5889292e2542754d1060e63947b10d2dc6285697227c548930479ca4c8c724218e27d410992152d09f09d07b3943989f2d6154b12fa1449084f97213a488ad26a15a638588b63148095e4d815a2045ca7615a3598112239414cc706b2bc2345b16649857ab62c4c9))
(k 9 24 0x99858c6499a1f44e8912ae2948c961242394928772fc5886c97227a968488a52345489129a2642144f94a4d42ae2f9262c5590a5b1656c5b28214b13d27e4d5653349b1252522969c8ad2c2b18aa8d927e31c4c89115a485091090e68c8b694a52ae2ac9910b9534425551095845254114158c43c66a86484589350cd21e948a08c90d94245895b4345044a4cd46533027d39424a092926a2e69293d0489530cd205592fe58c54d412422c44f4849415842ae4d87b17286a6614a4a45c87b15926458ada0915cd9b1dc2a4265091929696618d2025ccad9253645c89b1165544e4aaa923252715b2d626c59d211222e4265432bca7849c9b12639450c59881126568750af294bf8ab080a5258c409551534bc8691524a12a5043aa921012cc57a4e15a4c8404a553ccd0a096321a53c928af15a669612424b493ab624453cb909395e4a45c8ab2c41dc2cd274d415e15e214cd132598dd9161169392d0af244588e512e2743e8693251b05295b16218e1793519a1555ac5b087a86b1855d5b2144794f1412bc2bc558b9057a865892f13e23c5b95929a56d7326c50c4992126a1ac2d89f16e2bcac94d10c41847ace1623b9332a63253b)))
(br 107
(br 101
(br 100
(k 7 25 0x5d4998891dc9d14e53c2ca422349b8a08e21b44889991656c31855a8613a22c7309d49c1c4a092527e94894a020910cc39a362e22748a889a0246d0d11b26e26e4f92904520c378732ccaf031236a5854d2508b24aba839a262bc2748909293ac293522a4045996e16629cc48750d22dca58731262050f)
(br 72
(k 7 28 0x4081f93a11c378a70af13c1066185d0de3384e8660ce59aca4cc8793715e1a4a989d2aa51c3586f0664549690924226d1b08126e4243b89b06646c490b326e3a81e91e13a2a4a98af2125586192a05d2bc52c2d9132949f1351cc22c7b)
(br 84
(k 8 32 0x8b585352aa2148c92520452d2715e54c2dc579772725a4a49534048d872b021849081144288215cae927242524aa92526a4fc077214928e514e11635889104169270c210a4948d82108a23c448611ca399551394d4339012342bc2053324e5344d51b13a2869289b0e22147d12a055a664dcaf11611a93845a961bc9687112a28a820aeb689d8a08b6156998b793321a08d8a65589e8de2f6998230ca10c1ad132862cc4a8928fa2362363786322c869015041049d029837a665c54120250c5988d8c6254712bc0ae8d8650f24348982f0722244e85b27e0ae4585791a2263581f08e3382664fc3b8415044e9122543c9010862764589990218cb704ed1b07c8b06e19cb59592724d49993713a66c4a8ab2cc19d770462243887d09e44d4b19b2a69383391e26c19493294156428e51332dd0902cc8d927126458af4f48693924a1dcac82942d9664689b0661c50f0ab05b2949f)
(k 9 27 0xce584419ca1b22d9252721021446c82b4a40ac312f22c22152112110216cb711b434939b2a585d21a23cc30c35cca485314b0ac4293f4049b86f22c3644294e116448a09012864dca98892ac4991317723e4849491913f4dc8d93310d25211255842a3618c23618aba10693a82578808329b2020a7a54c8111a4e4869212144996635a66c10a4096687813c21477137224214ab12927caf13624c4788129630c7103b83b841889226a08a728649ca51432764f87b04122a1567291a282199372bc3689d916116a58458c22263a85b902033902424949770ae2bcc797d28e1c44488d2a61dcab0690ce4943895526e26c4091524e53c368a622d1b1262662dca1a1e0e21029385c44526e24c4195315e4e49090a064aa8204a521214a2148487b27220a822523081849384b5042a94d0320accc87921e1b4b88ea454b32742240830fa55844a6e5285d11a1123783d2bc15ea089d19c8a8751b21842748107b43c3688525410216e1a54111a9988522a494a783886144c25240a4e1ca5382ca860c24a86d04111a4544491608a1e4b306c810533424aa92525a1a493a82254750aa87524a5d4ab29e49c8788d3061e44585746c73))))
(br 97
(k 8 34 0xa53642442448f29a4a4d905750ca50674043c8a0a361f452c42966236908710a5107214811351848a91621a2766c80b26a4b48d87b49c1163391b0cc26447018ab25f82448d89d9565294e1161ca22c3c90d23e0fc3b94a2cc8d0b324c2148d92926c36414aa19062fc8393e1163684895a1160e50ee1caa087d20e5598117e29c389214cc4988f21a5843c94d2524fc1d87b0d60855049a8bf46c7307294a4d44996f1364fc9992713e2cc90871102184368a715a2140566c8510c2214aa94722a4b4409224a819c8b03b9668d81b23394aac88da522fca3852956534395350e220e3587b0d92525381c4a526a2449b0da24c3989f16c365130348a59662144793910644c358712422fc4d8930934cc8694a3f842809c948152da424ac89e6041594d0921a45993911e12c5292508d2148b0da4b4214790851cc4cc9307929c2882045848d87125a4e42a9569a89f244b9)
(br 137
(k 9 36 0x2caad88326e50c6c9662dc25a13a0d9274b70934d48f8549724fc4292125a394ab09d32447a660ec358e65ec9d8a1941099a825989dad609d2cc9109f1665c8a08e61669083b93305528e2e646aca1bcc887337615435a7254cad9751353642356910d1a44fa822e41c4c909524419448ade26a4c8ac94703a1ac2a8832a63244f96929a0c5190e51120c43b89508a6044284894a4dc56d410771a44bd0d2c2ae8a095d122928869414241cd2d18913e909560ac8a92aa61cb089f2ba51c9b9352861cc2a5414e4504992ac599092f648464852a1a80892833651c9293937656cae91925a20c4a96e5589f0391a49b85b8c61c4c19530c996e9da820770671f4428cd0e24ecab23e1a42d9bb0fe20c4fa02232a18910b74842025b99205554126a574cc9392fa5bc62d71212b985287736443585286494488a0a5a2b28c88caa6558ad13b1223645689d2e52f2f69f95e05b9264b4428b91cc648a506c8e6214648a51260cc24c8d2cc4cc8f09d1ca24c8323e6244f953276a585044d48c94d11e1564991f2724858b106664ad855a1a102b08b912d325330d62949d89f12c56c3654b49c202245631711cc218b88b6132668950c891a5684eac21fc3084d56350424c690cd17427d7b16e48440880a961d47b)
(br 141
(br 89
(k 9 38 0x17e29ac2428590ca53ca99812d21741e897854a7656ca987f4053d07909438955149495652121cc525150c24844045284913d10a124bc95321a40433419c5948507254ca50770b43989ea4a5548489dafa409521543085913b0ae1cc3f95b2f2494998612ea3893550410a4ed410f20e42e89a1025382f8a70e6648429350da19c1c8a50f2324ad0408f29484d8f603394a1fc5387b0c2484852e40ee0a5504350e2468850ba26c9087b2125b4a9852a1e2e4af09b0ee214b296d0e23a89a92a13d2a4929012523249d8458af14e5741c871141494938c926a1d49494a2e49901611748b0c62ac979522641e8852da9e87524e2ca6684ca026044d525075644a79530e61492bcc9057a6a684c08732da53c808774542152107715e3d9092441334f4a92d65a4da98124a54c0c82b1a7165152d092511a53cc79372960b4ba80591dc5b4ec1d48b14e54ca503b8b63089507b0e23f811c529562fc329252654105b2bc53d27085266399150a54a44893a03f8624096f07a52d6508e5292722a0e49a87315e154538590da174294b915a1e426ab087f3226048a9092443183307f1323d832a1d5411148490d22a244850a494a978a08b90f22b41c96d10a30826450d3b2c6244c082f0eeb290917e49c869154041255953d2124345faa61224a87104594a494a087715e2b4398990e21fd2904087f2d654c4882d8b21543297d2f2684b887924e5843a94a24e949090e625486871274d905493b4f46c83d15e27a9289da0208b3641cc9911a1c44a82ca9da02264a195d09a184bc97524e56c9994f072194c09250af1b214a42a7a4245f55503d2ea0e4848612aa2b42cada254a95048a8308cd22a1cc80a520a54f43289500a2bcaa8190814942a8612522e449d090e64549d14f2529082bc3891a1cc558ad0fe204334b9132648b286caee2bc389432429a8de0c92652d)
(k 9 34 0x12a2e49089b0e20fc26889152244968e51cc87885031936214839370f22445b13a25253c9e94925a554a990f26e1e4568851125844e84c82286690913a468ee15413a4c90a12c348214a926c51c950b24a4152468c61529b8ad5043685d13b2442ad212bc214434af29c1cc75055943204274731222645c8590c62341992d15e648648fe066a6a404908910de1350b643d730fa2ac92953080a424299211a11aa09525784287d274424949212c22a4b90891d429218454cc90de2a4ab09a1ac3a87f14e2444c8890ae3942d94113a4091604095a2e43399a4a4968429b21fc7289d0e647825422cd92766686d0f21fc4292d04c95643c2d9372c21749089108d2e4af09b274728f60b91430b922d3b25249cc90d94d4a397d25e26ab28590da3943b8951522182ac998e53164853525a51c2e46c86f28e4fc9394f0f21b52910a04495650c2c8ad58ca799243c3f97e13d2bc9a95d24e434a788d5046f0e21a43a9250b252420e578ee4044085788918c3c8910632ca358a711e1565f84321e1523f8549721410a1a825bc9788d2a4a390113a4349a85b266204a58cd1ca2544d95629c4782315a24487a763240998635cd412b652cab0ea1568083348530e49c9290f29619c3c9350de1fc3aa86244728d913a2042186c97245822caf1723345f9274a4a5))
(k 9 27 0x2922c216ca915a5548a93916e4a4308cd0b94d4848755941522744193725225424c711321523b8a190a4e48b15a09a9524349c877252498630e23f83f992a089ca4210d43c948cd27e2e4a9a5e09d2143892112a39824c2d88303b1fc810814bc5683f87e12622ca197724e54c3fa9609d11c9b0561352e20b722c3190915a2daca6b437097a7652c2e9192720ac458cd1dc21473040aca4e44d8990e6554ae87512a2b42884599a1c4308c908115458535212a091a07321249d490ce22c571370e62645349d10a3245c9532441415bc949c327a54c4c864a1e2e4489214bcb593711631620c27437ad656c97a86578a08a090a282294a908154c2dc4c84c90a4684288d2e4204c908b1524649d8c20855942a89b2324ec2740f1c422c5484999a272528c91411444a8a18e22b4210594855048c94d2524549a8954bc22d210a0a9220c57085244ab0c908515e4c9354b415c9a89562c8c8ad14a0ce3a93910a13ab7a824ec5c89aa1a1022945f8ad26a9485b82e8732041b0852721d42b0a096ea985484093a2144a8ad06f295610811435049d8761022743c8854bc5c48c8e2102274b78a71262142a5410e24bc568b60ae4dcb08632b654c4993b2445052708b1322e252d2f43c1dc504992bcd9)))))
(br 135
(br 101
(k 9 40 0x4e8342b89432ba394c089b1262bc38a3651c4faca48c1e9b313356c4494a4644cd591614dc2b8550f60b7584ac8512362bc808d29e840b125f43e8b88c92fa6144a9752ba3645792326e86955024640952464a594a1e413d7507a27e4dca18e65754d09d2329c85b8c209e26e46caf0e615e549912021ec9105853d4cca395727e46ca196908d94a50d372961844cc9b9692361f43b88907a4fca90a515261c309691b24fc578454644f55513d0e61b43e8692965749f8832b2808a690d4e42324e84e9162ca9c9551d446cc52c4434be9372928a8648a912627c428e51222bc8d9374b414a4f83485cc9d24a2660bb6e5a45a56f0752cc0622949d1cc4f49290d19c104d91234b45a4c92c43c8853165f41624ea521064b8588a214358492949362644be96d3022dc6108118a728588e22861acd199b2ee276b989f0be59cc58512fa2ccaf09494a325010b08e50b12bc6cae648c54b121591920a72044f975232162368952fa4e9490c94b49c9155849290124527149099966464ac90227c2881a47113e16646c4b8752ce26cae95923240ae215c27d8132217346d0110d48d09)
(k 9 33 0x528c921a15ea18b89622e4928bf0ee4b42de4fcb19152ae4b53b052a76549392520ac5c87f12211a6684f48d31c56d2512d54c5cc49cd962c58d6729607326c2c47f276a182764e94a2e49290d25231c668ce1b258c9693b095274b993e0a536426cb923266cbf82cab994a6049f88a55481152454969392325643d826c5c9024685493914e1ec3b8b92c417cbf8e22c22344c89d2a6488c94ec56cbf15b15b2e56707350c6f42ea4ea76a589484896729a4e4389592aa4f48c97516c4a53f2966683b856c93334968fe998978450f649cb085c9324a4af0286b28c75c4ab8c5052a520855957118a324539891525e44888d3343da7a58c868808b28948d28beaca5297512a669610feb994305cd012fa9d8512ea2542e9332a657894ab61ed4909b2c4434b9173494aa864a5a8d9660a4a7614b4ed0146c9494d11b56d371710b2ae22e4628ac91a13a1362c2ad81156114eb9919204335811262bc5c471294266a48992ae574a993b2c256d1b159644308a4a020ea294628852aa62c4891b29659c9ca462669b89f2cd090b1192624be9772da58c5f90d24a4a4a4813d2a4a51331cc2f89ea8616248a76276a98528b12e4276588664dc4cc5c9152324b4869370ea6c85288d10d2665491926e8481972949194b36662462a769e97d26e434aa8b925a4951b1432bc46c5c91524e494428951ec48c588d94a4294c904511a5fc2f90124e0b948d4326e1ecc72cc8b))
(br 97
(k 8 30 0x46c2ac81101364458931061165f8458ad0d913948c8c922252908710a7a92484488bf1268094a23610645a820ee565350a5236628be9390ad4a4a695926c26617b4e4830c24545f9690e253c4c91629cb10489625f49687128e5c84a8c7a764343690604922cb4ac656ca787b2de588850f204b2ac7105d0922acb78550ce198b1aaa14a5389314116c66866a423142ac990559068085389310a5544a8b118a4d51b12227646cad2bc20c8693e0831dc4f9532860ad131351231632e49a9362022d8d919a1063d849a262bc081202a199a47c969561724d44287508b2acba8951592b45356315e4b53b09526a554b0a3615d2424d4918b2a725bc5795a22ca6871504c7)
(k 9 29 0x434848710ce5cca9826c67d4b26a1bc8fa7664c338a92726384c8810bf1cc8b081171564cd10918e325011094841dcb113b09d116425332941623353324424c4d97319a6cc5884ca5a3f84cc7f19ab7824d71272324a392d15a5c857857852a761d5010c5394568bf192244294394aa98a2fc63aca165204638a912a5f4c490d2aa66857a421028a92d1721772b49e88f116948848a0a8e3d863844a7a202e0a825f4b89470c559456856a121bd3b17e05b324cd0c7192a4866a1a1925c863a2a0a9069324aa9471729da5a172908568cd2fa948568c92bc489361362aa2acaf0813342bca909b2fc5c84da522528a91a0ab2bc308c499a31c648e50e29a82967299314e23ca387d22a2a42ac2e95e0da64854a6a09b584459229d87294a364949628d8294a593d2025853b09b2dc588b920c202b999313751cac8c7ad62d6418c0aa6484a78605532d64bc9b12f56c2c47b1934b42189b8398588588e672824ce52a4394752ba648912424245295d18a2148118b10a568db8a9254ab0b719f3244b07510c0cc4f03e93b162664a195b2bc1dd4b08e15a604468b11226484b11215e628ce2724843998125a1d43094b1622042583b96e4185887f0552bc9a95d1524d83f83f9264786482c48128e2142bd39242314ab1525742ac990ab4d45285595a0eeb985591e165314935bc484548194772bcb94cc234a95bcc49650ab504348570da2824e852a422829689caa62023d87510a2044784096f3144187295a18aa58b60fe26cb38ad89d2bcc592317d5cc9c94b58c26c9f0a995e58c478772964ec91af6133504d90578a38ce54c4286312227c4094b2ca5599a1ca2b452cab2322c2b78610e524c15aa08ea1414b45b8b92864bcb899215e3253912d2140d2a689f2a6234a19414845945489a95e8089b9391654d46492d4ec394d931d13)))))))
(br 145
(br 119
(br 108
(k 9 34 0x14a14f26c58936334358bf09b2a4398891264fd410cd4cc334a7127514335712ca09926ca509b22c3e8590ce16226c9146ca688321a1165b8668938a5464639070e2232a684e9622624c8b19020991d472a6a2ac58429cb12442456507104d873294b196e46c568cd1562449c92712a15263858a6a2fd4508b15a4f893937286594559553221f4c09252f24642c529454136588ab16e5450d28c28c2046693622c6383296e11a499252a22525294108a9464954b262ac88680b64d93519a1ccad0b22443387d1ca16292a361ee9989f4ec27c1565886718e1fc528a925a4e4ac95a434b912713a654c48ad1274ec419392ca053a4e58a821cc102a099a0b14d4b28ba2e249d150b15642b472a5225213621c978853361cc949414c4568832b25949913b27ca68668b1276274538a913e86842842a364e4b914101445927aa09ca264b08ac9221224658914e2669788d902282418488830de29cb124a27ca52cc28c8689147c46ca58a726a1ca5884695a0cea38428672fc2b4c71712e4a68728ad41c4d456aaa2363a83993e26226d3913958c165151150912e5590b12624c852a3e172869a612d2645aca593b0b250c3591916651c98843aa6928aa8b14d4494ac8911465584c92641c28ca788315624c544992dc2c454c992b42624d4b349c2625889314a4649c92723424a9a90d3345449792722a23412f265512aa9a86129e154554cd28a2745487d30220434919272584c708a92f2c65444e8a5152ac8912ca51ca191928a5849c9315c418eb198f1471352b54b12a4ec31cb096b2e250cab10e2ccaa8853021ee938529272aaa28569520c21f53909aa4e2ac5493915a58a821364d4498b32e513)
(br 143
(k 7 20 0x2b251c518c710a2326698621ab59250cd4cc969390dd9864345b8a9266274bca2a146434a6ac628e58c488e52e24e48aa8a0894347295b4d46485190d22a5884549c9a65c85691510d16e5289f1254d446939139324264494c915a2a4468c20c351c3b92214621cb11510a3494671390ee21c564c71cd1308c8a330e22cc30b14cc31d252c64d531)
(br 150
(k 8 24 0x132a28c52a54113e58486a4e14e348d30812e4a685d0ea4e49a85053d2b69397f30e57cbc96f1ee4cc9784093a8d9390a26485c95318a2dc4f8b314651426cc95443248d92221a2e4548a329a9084ea4a08526c9090d2aa2a44587f13a28c4892528661cab0e510627c428a30fa314928409521d4aa89d04f9352cc979450fa2e491091174504b295113e1e4bc86127e2447284e9ee648505811a42a5610c71ca132aa927122114348851bc9c92144c03a8b65689141c2049092931a554a398e27ca58a093528c204e50d61612824a4ad2c61fc729252aca68408e531427c8b21a6186182e51326531)
(br 157
(k 9 32 0xa28698670b653423ccd30c588698cd52c30c931371dc3346d049ce527e618d31264589d19331c22cc915213711e2d9661660a62ccaa935172cb85990e1f44d48b262494628699221dc5889d0a09a6558a909d232938939410fa46449c691261dc554d32624949b0939652cce504693615a539551ca58c9a95f26e1453245682288d3342b8e52cc938a915663a361623245c9ee13612119a4fc5b0772acc73264dca38b12dc2dc39927145167584c323624ca38771722147ba660ea3944184d85bc9b324418d331cb384e956106554c316f27c30cb10e54cc5ac618b12369384d96f0ce1f4438890f21a4529931625b86697216654866a8e868618bfac66aca092927252c548e514b3dc5889d0ee0fa6149a94b2aa2ad1b2a21ca274bf95519a58c9cabe18649872a6e51c46c6394b29a59c9a86753d0708314b59c535472f656c5bd5104eadedb847b3e57c1b85328a13c58a7264ca39732f668cca9752da554ad94d2be584a89452627b8a3afe15aa1830cd319c31cb30b31cc31d2116f28e544909614fc5848510d15131cad8b3a96a08558772d65b87b8c3282498a0a0e09d31c5489f1660fc398672fe50c5b90728e2ce9f95b53d13)
(k 9 29 0x394c70c913e4dc8b2722442b45ca0e1468984e4c72ac30ca506496e2745c8a515a27c488a71523949b1292823348388b3dc2aca39370f74a44d5334541d43245c966294335370ee41c7b89d2da29e4bc9a8670ee41c9b87f2b4548a31561ee488e546c2e45449a95a0626485c8c2664a88caa4a8d88318e8d8a31a63dcb78c526e20d292b227ca385298666861a0e0e230ce506127446ca90528a9192a289d46430d390ad8d618e274ab09d25e334419070865ec9b1452a51311313714e2fcad99a41c408e515a2824352918a27454861a9629eb0894a722e413a8999208106219a3095153c979370e258c928a91ca8d846d7124a6b47293327e2a4cc8c32c24e4505634f42045445450d27228664ae2224548615148516f10a274b191b1596043a85719a1a46493f2962a42951924a2968986191a1929c9221353345187727e30c558c729651caa83588b5644d54509a99ab889d0cd13a898a9455652422c493931)))))
(br 123
(br 114
(k 8 28 0x514ab8ad28e4fc4e96f2724cc54c8d827a83a76a094a4a40771922341d89b0e69d89d93d4cc1bd551264b50725258cab0b15e44ec8d92214629494a1e23c46cb317e2369b814aa084dae221c5693b18a54d5716f1f45ed3725e57c9489121e59d3111b4841b2528af8999455d4d9aae2622e98d0932344a57930a116be8acada2a6b285d90226e648499328c8ac84da8220e9a9292721b29888326646490a4e17127631ca390f18a59cc293f13e4f49693926ca29512b24643e88726e265250b10a30ee2cd5931e4fcd911a22440a4a6544957915a4dc479530d49b2b281c4b89812324c98e132628850b69321250da588ad10a28a628c7564545012724c49084c902968928c20774b434a9a166494931511222744697110e4d4c90a924a2748c8d92724c47d0498ad4d4a50b12ed13)
(br 144
(k 6 20 0x14125a4e91512a314b685da121dca51224f4c289518a29a459154ec568c92f24d44ed3310922a9389d97204994a849134c445529)
(br 99
(k 8 25 0x614a5a5a4bc44d352864f48d92913626e0950951024d4a38fa334be96359c468a39652f649849a6e16559c9b44d4104d849a264cae2136458055a02b3937504aa90f2728991b29a4a44589a93916e514948b3906464a695921e41c4f99a274404ad36413a5d88d2722b4648a5ae21bca29151751328990f236236a89314ec364b593b25a1dc26d1321c22a4c90f16741c899721368092d2ea5bcb39392f655887296152478d30d92cc4596b316282a28ad21e4f45c9434fc364b29152a22e44993125a57cab889a7e4bca28b8a520a959d0f26e4648da4a13f5049e92523626c2e9571132826b4c09650e2ac94d11b22c10a898d9234594a2a6a14129650c598bb302155014b4515295e40c20ea5c473264668a091a11a3684fb0a4e42e246aaa494114c51452e45d4ad0404651dc6295215620c9309d2ed09)
(k 9 28 0x4f48c88b2ea5144c4a29632feab86c8a55e41168c9273661b24c86ca025b4c398b126b98b5aca15944c44d414b4594aba2a0991628a9292365c8529632ca9984b4b943c5945353128a5b4dd8532b614ab095511a27244cad9411268c8bb0a0a9a5957314b2b444ca0a5a848698428588992a4528690b134c668699723245b8ad44cb588b0d321210a5597e15628c948c916e5ac4587e2ceab8b2a6e0d24a84d8ab1724a4a28d31065ac458b8a126c89da2a1628c8314a310626ca592f2d655c5c8d91162d844c4593b2a46c92910e1365c84e9062264a89113b34c648ee17e99826ca29152c26149c91915a89836496a12408530d94949988797226e3648b1412342c28494328aab8aca523244244256521e2fcb69431090d944d2512a2c244d012524f43651929428258c315654245ed0f25a2e4b6915316b982c296a82938204d92ca2829291929a1b29489489a10a458c9334b34fc49c364ab2cca19372c25549c8968c21524f8568de1565b85688d13e358a997606c8e65349b93249c9c88d0fa2ec3f0ce6c9392aa4dcb086120e2244786c95a2ec468530fa2d84892625a64a2628a459571272828d8458948ee46d3b06c96650c479291764dc5f95749454c504bb30e2828993b2024f45689f4c449ca2a662a246c3654113d4cc8399a09b5ac5995745535))))
(br 131
(br 114
(k 9 35 0x13a59c4c87921e53c9988b1620e61f4a58a096729e50c4697d236434991121e49a94615a93855a72236548588e29d858a024d81f4458a6ab24d92f04e8492365bc4354514623c428931b24da820812a53503b202544ad2ec9085191b244698be9350a09592f68c845a724dc9aa8a05d96e9d96f162868504a8a8a404388912de54c9b87e26e2826c4c891f0fe604a790f2a21e444871152a289f2ae2988f1392821c45baf2176504b896f2a62c42990121a4d48fad613b116b890d2f654c9a88f46c0a216c0f47312f19c4a84709d20c319762443888f21e14c7709b11b4ec4489d96e4d41f88f0b647c548de1414ec1992f2021466c8770d24c84cc8113b16ea08bea022343192f2a662c4d8912ac29e4ccbb49c22c8095111b4f44090a073144214ab05a274389262821c458992058a8a3791f27656847c29a66464ab9591222c48097e484a501a4c516b17b514b11021f49a8639922ed2d23229e9d86390a18e5c4d92724851305c4bb15620c5f80e658c9d11a23c812de46cc686917e869271a654d410a307d136a0aca614ba88d9264e44e46926e13aa28a3a9a0e41f58d075144bc89da02644bb1521e4478b397e5281c49c8bf5c480a3e1a6ab823ea289f26e49ce09b1342604810811764dc8da821e44295517e104308713642ca27cb792f0a2388bf27223c9b9452a65645585296ea889b813e5d8a21743a93b544409531524485d8ab31c24c4d8c71b249c8d9130d934c6051f13e55c429320bb4044089d3226044f97911255ca888d1414e4275190d3184504bf23e5689d88509e274ab8a913b2ca15c6393728c9391b0c21c48f98a14a488468d348509)
(br 134
(k 9 32 0x13a184604c713e2524d452869334156b08a33244a4d91412a416e424c387d0fe1944a94528e999572de2126686721e2944296313e22c8102dc8128d270668a92ac7114110a9081d49b1461fca389f2b21b28793509a5bc3643251b49c8f9621565644f97204094624c948a72b22364a9b221414a41851a8e484cd0831329383a8ee02d9464b4a68a52425056327c252669352826382145891b58c3094724e5c98621e254588c326a334a089d34c145106555092741a9a132213ab083d0ca30c4a8cd1652e4109186c090258413a27c810592a4208c312a13a94a764bc2046190a0fa30c93089102458b929436a634b29124a4d092709a47c9695519a2e45117f4d4a096121e5648c96f236424a28a09291c4a50726846c5790da14a3e89509a554a698d26a66571081174664c90b93645142a8651b24d4548b9141324978331861c46107d13b0e2a0838ae21642b989085276618950954d55102da760ccac89f2324bc618852ea534b895123e23e1dc1986313e4bc4984f90a1021489507722c6694a02f8b656420aca2ad2d13b324938d91d40843655928e2241dc26c830da4b43388f15628cc31a32762dc3b90e28abc89dada18622d4f2522e22ac4f8a92ae324aaa6a1869384e8d934e0941892d2b22acb90b91a619c9d823062594558a92522751f0b90ab30c4d09b276a084e94a588428c3484bb)
(k 9 27 0x18104ca021468489f2aea088d0a34f44588099a4649c81a4cd4a4314d30ab28655c9c8388ab5349684fa825d4809862ea1092045591f2a24e9763021849c9132021810c22a49c9512da4aa82334d29551712f22dac79a513ab28aaa12568132899713164649e92921e55c2653b272b28948c26480c22648530c898479a64e4549092e42a4186a2a5256cc688d2c255487861a360c54a57913d404a7937296236a08aaa4e44c335191450d9505090619654a53909c9b24f47514f1131264c9921671294e4c30ea4245154109b4045491b11b3255754c2dc5c82da4e26ca889397e324b29571862544bc29ea292a28a558672264dc528892c4294710b1204144528589865948f8891163e8ee1164bc999412a429444ca924c2825489a152938584b895923e4ec81186244b292915a1d45b06d1222a4b7927266184b9067324bb0b11521524985b1928d83081f49b1412ac1e4a71766493912a13612a4c91b15a234499392a4458ac98647c1869c84c9922b4324bb2e44ecacaaa0ad1524ca8a6384882a2b89292c22e4c705b2ec938b8a369d93909f29c47ca9266254cd0b90c327244c584aa9372664a48096221c468ee202458910b12b25e42d8991728f84d14a12a498cd34d350c08bf12a18e53c6995a2ecb6aae14a2b5291572a431d3505c54f55c29563156214b910928c5f44f9393346142aa4e1022e5130b932521)))
(br 144
(k 4 7 0x13514a56cbc96b07322a604a5a9e4dc4dd41)
(br 135
(br 114
(k 7 27 0x2dd4b5bc4a5272fa1f4b689f2ca21cab92f0bf51c5bd551294b46393f2a6262a28c91321012b24d89989b1664bc9f89910a51c5f94a59d0d12750c5648f8cb2364bd3d14529a89859caaad654c4294521a2ccb794312d44c9eaa20aca1a31d1316e2b45f8cb28647c388a6a0252c9e91b2e24cc94af22e214744c8f9292c464a4a14b47c13a9885f8b32344486907334c32c815348985488728e49c3296711244c9924a46c274c715a31509)
(br 134
(k 9 34 0x5394328a4e9621dcb19575accb126214535711b259c26c5891b5bc534c38c228a9f89da3e2caaa858972264564510ba8a7157514b15441325c8e217655d0116b1722d6939651765cc595511322cc5f9672a6535291454bc1964d8b9236a384d86584d94e2ce5196325eb589916647c5fa2a14a2b24c99a28a12926c29c938459365ed612e2ad93f09b30eb98c5b4e276a38365272fc584cd12754c2cc588a717e1c4a9afe2a25c85da3e19ab392f058ac2aaa660b11b22d65c94e1dc55cbf10647c4c8b0a362b6598aba4e438a1845893842aca2a55b1662fca196726c5ca5a2c24b4aa91510e162a296d23e5949f97113f5457909394328eac94d27622aa888944c14a0a347c5bccb0cb26c15c408ba1a44289318ea28a896716e31c6ca261524c97535aac875113554be8ab91a12656ca1a5e162b292d115324308cd2524cc9fa4a0a527416e214a52a60a3196529666344481dca547c5cda112f34c4f9022b65385d9675441c45117e25e808c70c2364584c089d342644bc96d2b21842888528a5484eaaa14a348a685195216e4e854a2634c938d9053a9a6391a14a668529724b509)
(k 8 27 0x2345144b52d66499564b3202604296ac9455acb082e492ae6b88a594355c5faa61728f82ec5889135292aca2d6a681b29295723ea9a520b8a4a24cc733449425aac90131ca916329c1434b4c72ae938ac92711a9981762a4a59334945ba8a56cc59670d944c495632da2ca9e9812c210e6690124e528534594979452b625eb99272ccc096154c5652d0abaa6808a717e15b2651f4242264049498e244ab8bb16247c6688b2664a93b19611614e2dc56881196584b6955424808951594b45ad151155e45c84593b34c1a6a295120252c9c96131c2945ca7a196998b88b8aa2424408c749428a6589b2766486684fa762e529058a8a5b49493b46c2968988996328a3652518e2ca29d1529a0b144ca18a71964952d089946649290b94f428a9ea6610946c4d99a2269d9669f8aa97523e204a589e9464b531)))
(k 8 29 0x27e4b54f21225e2ecb913f10e69c8f0772745585da8a13b2cca595b1762aca298f3020fcd38b39b22b86909918a2b48513b51c2cc51c9b65c2ac9d92d2dc13e9aa3e2a24fca79414dc1368086192a27e448b711e2cc4693b27227c399415c4c696326e4bc2994720256c5046126230c5053914f52c25e4c89625e276a787528e3766188a8d214c9b1416044d51f13b424ad0871724e94d11f3144542654128a4e49d89d1722b485141199404205613024c48f9394b4c7040a8213f16eb38b925e1463e8c314f19c28d1f08127c505372c44284a99a27e52a1a08fa4a5885191f30c5994f14d31c4fc92a6a15929a2acc71cc47cbb25e17b1769da6e2ce15a638b8a8e47c4bd37080a9e4dc3e947212b2892a7e2a28c863a726c859d592724049890d4b425a4c939214e5))))))
(br 151
(br 137
(br 119
(br 108
(k 7 18 0x4c84c8e21a625c43ae62744b8a926c4c83f96615a559620534944947d1324084c8929025292d1252668c86983a9364689f91b26a4cc5d84c9a64884c91921a5cc638cd1722b4468812d228a5445687521a1c446ae24b509058a72514849951323083b89913514a51c3e8b126c849394c423657cbb0b62ac5152511b34cbe8529454241025d96e1564c8870ae9271524d86b07d2ec698ab23241c9c98e0c22646b927266494aa9392cd41)
(k 9 29 0x1510cd17650cc595115a2ac54a820e26485d08d4e4308849020bb5049c9514cc31d1b0d491b19a544348e22242097d2d61849c88695d15a2a541286a288492245456c549a11ae2dcad8298ce1856317254c2824d98e5d84db0e266b58528751e44e4848c5322724d295d1322a4ab0a939431c9993a2b62b66baf630e5149c9690b91f43092e266488ca95528a2829aa361594d5150bb34a0c94cd392a62ac5491904ba6a3151b0cd4348a83947d5742ac548610bb3344b89d18a2e49c89116e8488d8cd2342e25d8c92825ac4ba4a2661765298623624446d511662dc929321923165d9390ea23453cb30c92ac334831ca2724e8a098a2c62dd0731d6524c5889f8394c71a68c96730a5745c95509d2129c8b28c954c4655b14d27e4e4c9a1a0a5424598c32d65645596727e34c638c92865554509d0ac9a116eb98b3a828485ba1a28a699511ae46c8ca662b264c6b9692ee504639534953b04092513234c618955044f8638c32b45b8c52aa165204c9a8a1332b6a089f1862cc8d9a12f2255b133254c5c89d0bb2362e44a8c515634c4e9a111b264638c30bb504a9864a72a885ed415352d04ba6611a1ccab13546ccb82449729457c212b293519a4e42954d1522e41f4c913565c7107d2442e4612ec264998912b4294c303394a1324b9152720ce9a89a98e17230c5691a6984cd0d2d261ccb8cd18a5ac618991922b42ca5da4a31c8a9a115b4d48d90209994a1264c8970ea2744284d4bb495512e64349c8a89a62a44688122451c698ad2a25a428e5d8b712ea29532fa5ac4c86995630c8d962099a8aa88db93231c5494d10254c6193921296a3e23620c8f8d34c420527))
(br 107
(k 9 35 0xd91dc27844883a824c4498912a4928632bc2a92d05785b8eeb99bb36e2e2c29970a21850d0a92e4569560d6bd93b1631b212ebd83bace254988912a25d85bcaf0d94c49d9250af5c480aa60af12a2ec419092761543c8e2184265312022e84cca090925a24ca395616c358633465acad9532f65bccb8b71a41764a8ea13236818d7330a4944c813b504498972eca99695cc449852de4050d0932b43c90236e2bc8085934654cb797b2b64ec3699221229a4c86125a1769992543c4b486a4e065d355048089126254447818d33102274952ac8c85d95a26a5c9092f63251b04d4af2821a43088929a274488731023249299f2de2dcab21e03b93a2e50d2ec569271ec12a544bb30c2bca685794a21cb193711e14a266a886112d4044e8ad2ac3a8810a549c8d8619012a2204a6895112274464a8a66184849252ece509a9512d64b44d541122404848a527649caf08664c4e97b08095e7293e0ae92e202212235c5504a90a95645e5850a21121ac3e8e21744ed312a22445c8a0906202968691475f44ccc9009963504848892865742d92522a4f892a3211a544be8b72b24b4928c65784882a58b19a5f54122a574309312a2494404a88cd282b28754d411a2249986917218c8c909122579b21322243087325a1a4428d91221d44e92a26a408ad186558404a89565344f8ad25a4ec4388321a23c4e875102494e52f61229390f0a095e2825a46c95b1224c43594a1a414acb91530a51caa89119a1ac8d1351cc4e87510223c4d4ad172464cd8e521e544438c946d3f0b789d925119504b58ee2caae84d10f10a4993249c5d824cc91842b49f91922a4e4869b20da3252d08d057a6e20cc293224c185254d41067298627e4dc2d81c95e5048d8bb424b3)
(br 131
(k 8 28 0x5b1925d96f18e3245c88911a1ec4895d0b659449c30ca89764f83899a1565482d8c395e4d86392d34d350811a4057ad6b78c31012a53513a504b18a0a4e33487857a32454348b9aba21e3344189d2c65cc3593e15e3d93212d2646490a28230864a7626a5cc878a895d4ec408a52022c44886395249c4e96354c2e431d3511a324968bb14a2caa08c313e58c4889d24c26480953176184d91652a24b4a08c31562b45d8a08ea4e5090b10bb2a4968cd1a62e4b29514cc099aa2579561564890921e1843888336e1511cc5594f54c4396315b34c5ad7b0a89569b86993a21e4f92711e0d92646989d0c26384c8933141324995a0ac8e640537126194574ab266254478c70c227426ea89922b4bb12d0bb424295192041065d9552b662cbe96726e18418cab29e21c4f9532c4e5)
(br 105
(k 9 27 0x6c89c91f28e2666c89b11e15a1b29b98527226cb304c9b2618b999a30a5ca6a1a42cd3b04393e42846c4392a26a26cab0e62e44e85732e17656c8d8ad1364eccb8672cc1f41ec9913630c9d90959caf04a8b129e1cc3688725a23c8d8ad1722049ba6a214970ab16613a6c8b926e5b826c8d11f2b415a4d88f11e568870b227c5b90f23632855a4a20c9d847d352e48c8b2a9a4c8970972749c84c49d9a526e5689d0d91f49289d972595150d90c24ec8f86b0561b4438b321e4e44187d16e5344e92a23e6285994129e6144493915e2b4851414b44d44d499092909504b887d18aac89d29a3a98e13e25a2ca2ccbb08920d4121e15d6c4a0a72061505330a5334564b9031d3914cc30b294a14a44a12176c88a78176a79975ecb72ce21c4785d9392ce65cb90d620c424b318eb8832e29ae22cc6386125ac2836436962174a6858a762ac598b91412345285ca121c4365330b12bc2948526c13aa68ca868514aca6e2ac478c33125c4208975448d90d26a5285793a0ce999250288a29253648f8438d94ec4e8975449912a12e0e64c9220e62b44f93318613c9b9691764e44aa5a1844d461a62212434988650c24d49992d53462859c5989aa6e53c99102156618be8c22ec4e8a7a360a6868a7a72272999620892948d8c721a204b992d214e5)
(k 9 30 0x172648751122745b8610af0af0668e24d98e2dc990cd125172649022a25350112a15926531122265732ca4044087f24e2249c95d10a244848970f62546689d14d20c9f18a19256826c8098e4c49f89118a2e43e9250869324fcaf2361eca90af15a324e5086a8e4dc3b92517226c5494a199434b491926246c438810c24e4488970af2a4b104ec9b434a693f122132729094b40b898e4044889d26cc5997564b78ad26e2e42f86b11a4344344c96246c2b24d8f66c8136b9a72364448a927e2444ed5915a46c8c9511ca998424595014345891922a27c2ca2c499a1a9295512a1844cc810849372b655463a1a3244fa76058ab2144328552d224c848530c286885574294d91224c4a892d2ec464564b2a4a2662291b1915e45349d91b21aae93926221a8083952d266588a69590ba5f43a98511a2946493324e5e5bb0988ee62cad927232cb824a4cc8d9322949b08a6c8ac85156526e494a516e2da4086109b404294d90a54c496a12162212a88c72624049c8612b4b3)))))
(br 119
(br 105
(k 9 37 0x8c8e52d631c5d84299a10ac295526e2fca399a2943894713e2544e8ab18e2ec6295524c2959113b21c4ed4d0bb2760ce5698615f13b5051b18651c9b8c52aa90866830aca395491222760d26685b0c73944eab24e431c4891a11b0c34eca518a554908cd4c430d2d08d94e14e98937276274468c718a8f84d91918629c4389727216cb10a8a9e4f49b931242264aa89118a4b4b92c61ca2529993125aa289886711e25c4389f2c651c4094f1312645388d156276a08c710a524969451863145c93919a3e8262498b1244728499762b4968d94d41264eca094a1b25889d1ca484cc93718e4b5252861534d44e9912962ec4686916216c4389b0795c48d92910a1726c8668b94cc90a2a0d2186968b11565acbe95310a514b99652c62ca8a8d941c10229c6196248412621571276124a48890f2166408690c3484a50beae2176298468fa5545397227246d3507127621ca48891022545a49314e2349086112e4e49a92d5045041d45c529294aa93926a2248f99a868598c523e30c9c9311224844693317e434a28851765342ec2ec6943f51426cc327a176a6839a322a26c8a49022a6cc93124250427630c930d2868a69194dc5044c9661265f849461aca4344090a5284b89987917e7289b14e2ac4c889151244638c546c58c4dca5272614a892125a23e294992b4534a39212e509)
(br 141
(k 9 24 0x129242668a7266649632aa434969151454d4b914512e4cd5109a9264b4488ea2aa5f9362a45445e4ab29426c488fa12e3249089d29e334998a935c9385f8ab1ae295310638970fe52c9b0e61f4728a518a2fc29cc95044cc338a512e2a4648e52c43146399319a274a89532662e4488ad42426c469650e6308b8b0a19253846a6a2fc3386b9723141d4950a710a4899a1267286b93a28a28a6b9521ca5884a933162274948b91225f4d91570732965394a26a18e64a5a17d36498893a6a075365411625ac4d45b0d91344e8c725a3244984e9352e4991651ca1b24cc538791025446689d17d244a5424b30ad1022a42949d87b34e244b598703e1dc9a88128a998af93a2825895302988f99a545332ee49c9714952c3353715619229ea8824ca5504b1852a622829a84b90214a4a864922282548a99572c435c5149730e9984099a3e831ca595124e0cc399351849b85d262274648b91222945f96615d09357c2cd490a55c4908ad504c99b32a64cc8f85d424bb)
(br 85
(k 6 24 0x121286425652a22a2a0892a4230ca19072942a52d1222e45884b51924a9484f4a529a24294aba09e21a20d6347c24a8c90d324bb1192426393f4ec58d150fe18e59897)
(br 99
(k 6 20 0xbb1192ed274a5410ba2dca18619392aac888c9261d464861a4a2e4868668bb1922a4714ec324a394b11a46483a420cd465510b92b62ecab97b19252d1f26a45430d31)
(k 9 33 0x4982a22ba8687ba12528a88a215a2d85049ca1a948a0a5a21257c4789f0b64c48ca3e083294b10b894a2a45689529a4b42944f8c3464308505194c459d1f11e198464a50a5494c92ec1d8949192d25443a8c911a2645392523e2cc7b1290bb2c5270a08f724e528c925223453a429d93f12e18616e35c9a9470ee13a5389316c338912d63dc30c4950928e1f4488f625c94971294b68d92125244284a4a094a86854529286494b98972923655908c94a5683f95223c308928a795919a949532044ec4e8972c66494d2aa4d4968912ec42496a8a2529384eca89762ccb110915d464af92d26a908948c91762c45693d2b24d4489510b149cb91762dcae8791b254d712924e49e8cd12a314538a915a16c9a89925a244648b1035d53294ac93915216c4689919a325190f62e490a3e998a88b68910a55444c90907330ca689d962276938aea828c93126a554495371255242ca92afa24a429450849768f8968fe4fc35c970a52e42e521286a580a6254548a72321fc41962176b88cd16330c3a86191a2ae9093f4cc4c89890a8a816e5288912a3642385b10e1ec59884972314294c911a2c430d272861092ec8313229c3c8619224fd3b17e25c499151ac28a2753b26a4544a4850bb4b4be87f0bb5241f54b0bb42430c8a9261627b93708c94a2e47b92719a868244af9864d49b86b1ee52d212a683825292852a1224aa5886a5a25290894aa221258c9393129a2c4909ee5d93f1270b34a49a9871621fc429552422e4a2842a2a1622750d0b32fc214c90660ee418971250a893b4a4ae8a90a24244250d12a8c88528a58c4252d2aa212938911294842954d1212e45053512105cae659490ac68a976998434908b122a5444e8969414a420d7d0bf56c2fcb92ec548d91ee28aa595341c9b)))))
(br 123
(k 9 32 0x1294dca4a825c49c8295731222e4aa94525a25abf8ad27a52457a662e6b19310b353c23210d4cd29133494d71224c4808972fe4d896a6a2669384d94914a2643e8810c64d4548e50d60cc4b93720227c9f8d750c6385249f9390c2999512022c44354315227c728c72d64dca287d262878a08948c23249a90148414a5045149ca1a49c5ca6665cbf899a9a484ae89f0a54dc63a1224a1654cc48541162564cb8894349885645899115a1ecb315653c909692bec590112125a8c859a865f4b793718ead83651929e5fc948b111e49ca49212aa5f4b4899abe166c389992625ccb9312025cc53c7d1294dca188487d43c9aaa62a6176a489f2aa56c9b9250a0a325590127e4d43ea9624a8a81ae4d4b31523149d92712e2c4578a55043240955cd412a259864a924a48c96d16219aa793b14a9992d202244878ad172408d928e574348af11a4ecb186b94527a5b45c93b5942e8a486ba829a8309264844045887515a574b8a9e141242a4a522949b0b31ae7283144e966324448809522bc5693b172638408c916251c9a96b15e57c5290f15625cc1859ab65d835c3ba6653c53cbb54c2ac9a8b290d2ba51c2ccd71922942ecaf0d94d490a829b8d18498b99531cc948c907723cab09b31c5c453d5d10d35c9a94914f4c421a6ba820a8aca6b8c74644046ca4e12258966021d41294ae8a2ad649c9a8c921e598ad12625c9d8c516231ce501dcab26a544cd9191ca25aa983b92e43cd70f624c2c54f4cc9946c27e4c50f1261f42e4c72924ec969370872ee58ca294b26226c9ba1253c4786394b2764649fa4a1192ccb1242266a092914502c4b8ab64d89313e2ed3b2a653c5b85296629e8484099a1669ba1a4d412627e9d936334908b3454d31452f62acad9392de5a4b195d1225445750f2e24644c866a661322ad53296454939211ca4d507)
(br 107
(k 8 30 0x948564a513d264868a8a4a4b42324e4948a62643989dab2b2827e2d899204b713b29c5c5092ccb5a661512cd192525549693d0ba29c3987b2f2424be9911ca4dd6546c10217686a664a54d0811ca27454a0e1663086841cd5328a46d3306e50c3087d12e4544a8bb24480826c1dc434714cc9b8871025992d0c24042bd250f62a64994b10650c3e94f12e274c902a484ace4b53307d56c568ae8c22543494b286a089d9860a52ec9493f21a4046191b49c4ed3105318668c649532962bc84a4229e2f652db72b668ca8921192264a994347c30c7292725a9a89f)
(br 131
(k 9 27 0x1211922c6669272120e5292335712425282125292d47c8a92751448438a5228aa881654b481424579211b2254ac8caa4e4a464a8258cd294f2861242b95923221c5c50d13a2e49b83ea522e6a494a15d5c44485513a464729372d21414654b1094b48a872a4e145394a0a0225ac89021675044f8b9202648948b91926389491924e3345c9852f65246107d21247d511229d82e657886906554a0951252464a792717e364a5a6627cb1052a323249d8952863345052118e26694863a4e2665893529ead8668558ad24215a2e48492d2044b466a022b2a084b11f4d42b4af1594e42049096b24cc718a10d2bca50254a514e24c628ad0f21ecaf2a299858c4a91f48413cc727609090a61cb7ae25046684f15e184a69350b294a4d88711e15e4a8c725a869760af06b0492ec3488111e5a4950c24183095610caf8bf0af19c2a9512c447cb188522a49c8092125a51c4989d95e5248682d97631449c9094a1769a93e0af4d4938b199a4886386395e2c49994717e26c8082d976244529b26182bd3321250c292408b112a27c499432946492d122404a894b18e878bd9432d25bca092d26e11f50cb599d2aa5045253325a4d52103d8a9ac64b45b93713a24c9aa42278a085052925a24cb5ac65244e5530b11d49082ed7b13609cd195b2a6184b194114e5ad4f1415548784087123e54ccd4342e2a18aaa6a43cad9391221624c8852ca1626c92d10d524a8941266ac83352152c282b298528a2bca889115a314ac89929684808faa28c94a435092924849a899a8250ca28a79592826c8a292a28a4e85f922314588a7a5a14a0e6578bf12a2b44e8a72862c496a1e7289482e48115e2a2388b7096186559322869a8a710918447d2113952c30d4131cd3)
(k 9 30 0x4e862d6521a19cb197b2be554d3ae22dcad96654c7289728e2622fa4ccb30b316d28a1269896b5cc408a921a538668fa0b35cd091092625d95146c2a23b8d925a09c2385da125542b8950ce58c9f8e52b625c869472d6b3816e59ae2a682a2598a8a364642cd012ae528b9262166948b9a1a27cbf09fa624ccb10b149c54c14a848ad11a334ad8b924e24ca38972aa488a9a324a45382ccb9ae258cae8e51726acb292d204524a8a7a2924a8710a99665893f56414a26c2663994a244648b12fab9aee544264d908d9010e62dd731525384d9191843953105ba666685dd332a2564af17608e29d272ae21cb310d0e258c9e95b24e0772ccbb1ca2ee8d9512628489f11b31c3e96b4ec12759c9e8b12323344b9474cc9893f17e26686a860612a2122728a9ae21ca588b72d625ca385992616286a6626650c9b2024c42cc9518e4fc4f90629a192159424bb524ad8b118e264594e50c659ca992525250d371650712122124949b9670711093644e8cd0ea215532f6ac82d8b2262a48611095942cc911372a2166a189614e35826e56cb3122ac8931ec18e9892a4c85ba661321315355d32256cb28cd14d42429d33204212a894d39486829d371026accd99127e1f4868bf2ce0a74354324a4cc2129d8a717e1664d89556c05b3953b27e988928d652850cb919a4c48486b2764cc9b90d5ac4dcad8bf286244a393112a4cc3e8572ec08d2cc8c96b5cca726e2ba5acc7137544448418e226e3d85390e4e4668538c217c29c9b3229d8bf2ce5e42b638a4a2923348ca662ec4950d4a4204ad8529871765e4b58931ca26c5f9474a49ba3609daba5e492a1a0da5c8539661668d93313b15e4c8adaee1669881cc2d89129c3d9ca1362e4612c4d3))))))
(br 119
(br 141
(br 107
(k 7 25 0x732743e9510fe22c9a9210e2073524479022e453d4311247cbb0274812ec5c95114e36895055902db850c4b976c585c8ba2342549903f82491629c559530e61b4388529322a63c8a78f62e41fc5c90e2b42049393a6c84e8e5234b305b4b29152ba8caae2d6b786cb0e25c54c9294511a4fc771652e45cd4f26a9986c85cc5954b3645d93365452c43061584468ab12e16ca30b328254cc90c91764d52d)
(br 114
(k 7 23 0x234268a98932ec998ab12d2043ea762c24a9350ba2645982a99229e538bf1332c4ad8a0a624d95f14631422871153214698a308b24c4a88906f484998939b25d8870510f22ae999210d9104b313129c2146491a2ae10a3794b12e3b8598a711226c3b8972c41165d8a72865251f0bb146204bc9211664cc3c95a15f33650ca993355c939211625f8364b3264a50b1132324c295d2a62fd25)
(k 9 31 0x3644087910a3dc6398d12e1665042289b051544cd04d8993344289718ebf89d14e5e419ac69511661944c93b0851141a495081166a288d3424d4610cd17134d210a52765884d84db0a9384d85044082f136484ad0f6634610cd25c988710cd2665988ab4222c3e852490881342124138d21944a83905a45498951274102b59625f422c99a6a0839369987b0fa2e8a98b31729389da4a11650c2cc838471cc5f89508120e9982f89b2242e2a28fe01654c7723e0a211c0f8710ee34c494bf2a6498498770851fc6c8492761267b8671020a24c4a195f22c7d07d07d514998cd2424b8598be93b5cd272941b2484690813344492526a1f49885d0af845a8253d430ee1eeb99270e6276a48938c62864b8330bf34c55d3309d26625d532942e49d8bf0fa364b101d99a4783369d94a4b44e96631a0ee4843688125a4ecb88731122c424cf71662fd5714f3642924b55715c93936379760a2a8227a389792425294313a0ee928e9a6234c4b8a718e2344c8c516204590a1cc3097654c908d926234ca18a72e44ecb32ac25c234b30a21ec5889921c14f294bb1ee2cc6288717231ca089d2420612ec7b11a136408668b32642824d95a1765585d845956234711ee599411321b43f8792a61326388920e29c628ad0961cc3e81bd3b26c1ccbf0a28592e21f49e89914a4ecb918a2b49d0bb08b2e4ab05f13646866c3321c930a989314a428c5232494a188715615ca08cd25c5152716205c98e2649a9452ccc58c517e126538672de19a7b86325a1f4588ab26627429c730ab41c4ec870c719a4b92716c5942146688d2e43c87f162314939250fa25c4e89a176494628ad13229c9d8cd47cc90568388661ed450932663644a87d17e4945388933424c9d18a2c498856a3e0de4688b25a264a3)))
(k 9 37 0x13b24e2fca48854cc5c94115a27d0725a4f433e9985293b49c9e9775cc49c4f96b282a78f72860294712823649ca762c50724e868838c2058a76394a89492b224e4ed454cc9e89997220ea793610d4cc364a50ee64c498de30e98822c8128225c5693128a1a4cc845b0e464cd06395d22d1f0a0a765948f9ae28a49ca309da3253c8faa6266a58594648b10e654c3d95908c9ca4d4628a549c1ae7b87b11a6353115d21a66852a922e42692d10a998afa7e5988c94e11649c990f709f24e5da421454cd2504e9722cc5889393657c3c89911a4fc66a2a21c10d294bb19a464a59151ca20e4547294b2b4a98c50c72d602db56458ad28e9d9452a652c9a8868853944851f18a0f28a93149c4ec4591f1729f84653b11947c4c8ad09a4549f85b2c44b422d2717e3145c8932a22cc538b111a2649f8790e654c6b886a762427295f4cc22aa48fe24e4b41f96b24a4fc4991523e2c4a591928cc302ec1168689d2950724a4848fa7661cb793122a54c6c861a961fc6389b12e4fc518b32ac51c3349911904da2a6684994a434a184e840a2a46426ccd26e5d8a0a728381765c9b25046196214726ea79491565acad9154844cd2515d2325151f11515a3953f05c51f1ca8c8b9266a588f97133650c99a623363946386725a514b794b27e23c9c94f28255cb58871362b4a39334ecd3))
(br 123
(br 105
(k 6 21 0x5d93b4dc408b3067294418ad28e2644dc5f92543c33541202266a2859a6224aa5859a3221e4d8a784099a40456947282264a2a0e13b2e48398e19a43c8a93127c4ed21)
(br 101
(k 9 32 0x1251ca25c2a96d2b213ca288135c9893d099ae65f4b59592ca57ca59392329286310d4fc5995649c1e54f0831265d89389322c22c559391262ec939462625f88c96e09520498a6e24a2045d89c9668788d88321c21a595332824648d95e21a1bca994117e614a294b0e546c3469891b2de21eaf96d28e0bb3946c8a316e9d95316621a93865574cb82acc2a7625d0d16e9986517e49cbe94d2ca52ca2ace1761ca879272969b8599414f415699a7e236bc82bd332369084cc5996512a52c86b2a5e49f94550c17628d3b16e50ca992115e2fca593d28ab5886a0206f2425749e9730f22341985b46c35cb32961f45f8952662dc9b93f53c1a44fcb34942ba4fc5d99b0e619cd493721e4348b12a1c4a294704597624c418710713322495111a4fc87838a662665b8bf1562cc2cca28f272925464a515d0de544bc8af052a9e9084592a5ac9b8ab0a8a3299855a821ec4693f13343c5b9252248a88781b2274be92d1469db2a614ac9650774948aa1a4048d96211b57449d330f2494448999ca25ca7921202365350a892146c9f94926e1dc87919153202869150e21664288928a2764348d94524e7283296528a2249d9010a52cc868d750422c7291b1f4266869210aa1e44294521e4549d0d70d7274610529165886b8e5204c9)
(k 9 32 0x17226c5192726aae85b8295410f6c98d726a08341c87aca0fa4f86491e1725881854158c2c63e90f1164d84d8a528c26ca78de26ea9842a4e8688089b94a90853c8111a2b44c96d16229e334a52b21b25353128a49c294648b115a23c5189d29e1ca594730651ec9385792a15e498988d70954fcb393612a968cd1bd1caa2a322625c9351814842bca79272142b46b9451313949aa929984353310649c49d01052a82838bf2f2a1821e26d331cac58ab2fa4dc2cd6b232276464b128e232a1899a6a5044f8c74942c44f89b0c709b22d070af49c34931137484484d71212545653516b29e668ad4544dc1b2599452626b97f28225ab386b97e2ae6686bb0a17330a584a69664a8598cd5249e898a4a14a26d4f2c61b2a18b924e1f44f93f26a4048a8c752c09d2645c94715a8388f0b2a0ea093326233626c18e3498b2be41ca08970fa174648a315e5d89953c1744692126654c9514f294588af899a869a92704aa4229450cad0bb18c999731465945c9ae04599a1554f10e1fc578ab13a5b44a8579655cc5194910e2753d0ce3344a87b5144d91924e12a102a29ae0cd204ad14f26652d430cd4d417435c468af0e254cc921e50d5108121e2a6499354c4324bb063932808255011ae5249392d15e2646c8a2992a08879621851413642d9ae2141d89317662caf86719250c4689ea1e116808808715e44d53308b176a78b129452445a425982824986b935364908bb1332b44e9661a45884994a51c3787d1725f829631d8f43c9e9452e255cb28a5a9e504cd95f28651cbb93b1762249a8a50d22c5250d70931571bc2cc8b1ae528a30991ae54cc29932c2b28be9312ca5144c9530baa484c4b3364294584d92c42cc5da4e31c50cc90c08b1262a79252a646466cd92be43c35d5721c26426cb1192968499432f62344c8a19624cc648ab05354d3b3951b)))
(br 135
(br 141
(k 8 21 0x15d0b956c438a2aa62b4388ad9a62bc2baada022b64044b94b22c56cbb1454945155d15d4ec58d252ca2bc8cb0201b2bd0116d54413b525732c25448c90110eb8880af20ee5896608718ea496b4c45ccb09250c7404a88b10929669881bca74ec26d6b4fc26c528992fc29d330bf1661ecc485291a262589530fa51c518399774ece50a315a3144e8a71723229889710e394588731768f84e82c499966988bb1465b42b89728e1ca55ccb99523e15c6c8a328e2ed3b1361a44c47d2f26582664948d17214a4e8578a5264ad8bb8c61023d892af214a5384ed492024cc5293f2a2a296615a2b84097615a348950a892563c19a5994a15e6489714640444aa65acd7)
(br 105
(k 8 27 0xce2eea48932a64fd330b32dc4c56b0d61a42e4772ae254638729534dc2e47320e08d29cab93621c5ec98a8e2ec5750d0c71ca8f8a48b926e2c4a28af2ca404b58579ca4c8528c747c5d8930a528c2cc870991840765792a132449390b34342945f5743945687913a3148a885116294349490af2545984110d067294810c227e3953118e5385b85294e6bca396b4cc1c45ac5390d2b216b31c5d93921a54c3db0e14e4988b0bb2a6528b356c225470a71bc9985f0ee4da762621664ec813345140ee9b8a31063353b0a547c9f)
(k 9 29 0x1870469461ec468cd27e4b49b9021c47285cd492c2394ae8bf5c45ccaf13b1ae334a2a3234e5ed5103987b56c6c97b1772da9da621b21b28c9620772dc54cd737a2b6bd8bf0d728c28a3b8f60eeb386b99b69c292ad94d1ae69cc797315e39458a4e4d849cc787b1924b45892554c9897630a2fd3907b0812945448d31e5646c8af0d71c42a2c78b72b256c64a8a232c08b124ab296641d3328e5ac2943248d0a3204d38b90ce1ec204b70d749c5f9370a52c404f1169d8e20b315e28c26d154ec5c92d2c41622b6b2a661ecab9471b2534a990212a3089d8de90226ea885d22a6b97614a4dca70bb5e4524595814942c50107b2cc5193720247cab9592d651c498b72044b8330ae6645793f0d22243e8a713266a1a0468b72cca99930bb8d72dd3b0b15144b872a4e1762345392a0fe3647b0d92e42c46b8ce1ae214588a724e51a665ac3e8cd2c64fd4b0578b8936584e50e5204a88950988e613723e4f4e51c44cc410ca0c439446902081394950810facd83949f916c48274428a32ce2bca48bbaa2998ae1b2394a7202528388931363d828c9b14a2244e85720264872af214b4c452a4a0e20b34eccd95924e5844589b12625cc496b2945ac4d8d92dc28c5104e9025d8bf0a53245385d8c2176808b0af24950d052aba4b4a89650ee2cc3083493a28c8ca1a2ba9b9151129d8552ce404a291f27a4949894b2c40d27283893a2144b857314cb058858a1a15e2ec8b32c838bf1631164d8ad0af64c538b31454944384597261cbc95319a2649f0ae8b322cc7)))
(br 105
(k 8 24 0xad061ac65c4ab88a92a2bcc78a894a1862acb597b25a6948aa421264b44198f0ec1212e5635242e45691531ca9a8629e9b85d94916b4343b9372ba4f44c99a16330c4c9412ca4b4ae8c529ead830d7d2824b547043486986be92d28ea78a71561fd43121314ad96528229e2866192d28e56ca096558c484cd0ee574455374e42e6a197d25a5acad8cd2a24dd3505ed734e463c434cd15e26c96976272a395310d5045688692d1732bd3514f464aca66095484a989ca6a808a197d0f626c668792be5aca489310e5444094714320263822a662ecb192d282465451410ad2928092113a21c5c95112632a468cd0ba2942745297619aa38b11474d51b)
(br 141
(k 7 20 0x2acc92144a92122a15f30ca513a156628b91369099a2e4c70a72ac4c96b0eec292d27a2c69094117d594a28af30c528731264ccad034abe2746493d15e14634e1563498626cc72665ccbb057a824b4619ae156334334d751c1566384d92153c8087310e3145c93314a1f45ec399652325acc328e22c294d754c5885c5450bb12d2b48f98763c0c4710936ec43840a422e46481e456ae2484c724e9a8bf)
(br 97
(k 9 25 0x455bb2b61c40f25c8a311a2b4b18951563349392d2042056127250458c4f92615a378a8856d7d2b2b19a51635fc8c858a5a2d649cb395d4ccb78bd85da66bb852abe26658d5305dacaa4852a9e534049294a8885096b18d72be4b4a7899504214a99411262545c8612be4b46c8cd0d29c846845ad61bcd997d15e564a996f2725451509917263a1a05ca668694513e276529572fa47c2025789f10e4cd2717b57c2b49913b54c4e44c98e176584cd4d40852bc6caf25345f95914a588cd3365844ec814344f8b1abe5bc8098128226a5052d11954c3c95b2ae47d470b915b505210a0850469484a517b2ec5f8a7146184484790cd1764086d25a2a26c84ca2a19a4d45195a13227d6504b5211065d86526a264a9972202a284087129a58cc693916348414551042972154578a317622c9a88d24c204ab0b91bca0856a026381c4c7101294408ad0ad50432a3486691655ca39412a214a3c91526a53d210b189931d5f1354b49518a28e2942bda525a59425535102134ab89a96347c808ad2c543)
(k 8 31 0x2ca58cad92708626cab92d11e2bc4e86128e4d4450ba0cca78b987b24c6484e98e2b422c9518715c808b194f2c40b649d732c61266389b04f61c3248927c106b190115611613e49cd699b5ccaf886926102a48610ae1a480aba126a78a611522c31c4726e524a292709e55d4309d0a5434a30a510a61cb696736228c125950aa5cc9695116214a4b45892a12a6393929249ca2a8205793a4a8d90af4543d8b92a2194428cd19225a1920448ee9d94a1b44ed1524e0ee6b8cd0604a50b65ed9519a2e46c8850662a844aa216296a1a1026948aa92298b287729e564938499b22a2ae8330ae053294850af1ec969496142822149094a56450493077694295850ba14a8c8a0a6e4b4a487b0e209b214810934546c8bf22c1022745ca1a614a88ad16230945052ae614a648bf15a49c22a6c42f847192564388b91361b4af2c490a6a2821636555d29a614968ad1a533))))))))))
(br 139
(br 100
(br 117
(br 123
(br 101
(k 8 30 0x11e226294c50f213cb991f0de13aa093d25266c2a86b0c64fc2287511e4091215c2248d0861dc4fd330e22141b42663b91f3064ec369131169083191e14423c7115f46caf057446902394aa9152fe4fd5315e12e4784310a60c8d86362423c910e508d23c4593522a3986289d0ae18a3488120c4541ca2f92e49846c6f13d13a5b87522a5080ae4595ebb82848f0ae24c3b9821134e48d9752aa4acb792926a52c22c8308b24c2751f22a304b109711657c438450f212e579612da314484a508d28448824d4f0cc464b108b0969f8ac88b2dcb3)
(br 99
(k 8 24 0x16615e4988317f21c2782788e57c20c9326a2e6468af05e21c239664bc3e8450932744c8691fc5253f0de29e5fcaf8af17c15a8a8ab97320c9f14901a4a125a684b0a7a4d46d2ea234274af1732b44196313227c8f12f2ac454b988a972624408850632e6c287526a11c484ad0a615c5c49088f24c5ccab13d0ab24cc11630ae2fa3e23e2b44a4ac9212c2554b948c39423d4f0992cca69412ea2b519057854d212aeaa9854e4ac850a5a25aa6853d3951c52d9513950448452d2d5d44e46692d4d513)
(br 91
(k 8 19 0x12b13e144559212e629255cb30599264586292f12f2825992913e9685c95513a27ca107f25a728568a115613e4ea7603f92e5988b59c5cca79621263944b4b313e33519081292394c11531625781a41d48f1321945688d22c62896966304224af0812844fa26aa9350b652c308948aa12f2e4e50e51163c85cc729264b89096126a5052d0ae8d262825c81282224228650ea55c0c24b98a1029d89a2a64d44f8621442ea4e9821264d4b11412aa668108310822e4274ab0b91441e8c12bc2fa9092b25252444985284ef)
(br 87
(k 9 34 0x4ba56504af858d2b12b60c9f35e51c5099716312f4ad3b12b5cc58c3304b1322844386f276218b18760be1268f8a658427c2f04ea763b84b91623e2b8b19562c61f8c9b4e106478959571569984ed1f2be51c9998334e0fc6309d172ad89583ba66b3824d5706b25217c458a659d531330b924d6b19309d96317c9353c03d22c2f8931065886b0ca66c3b89ab124844689688f54c10a4792b0ca5049987e18a2a61dc2fa724cc9aad62824e85c83f1564fa262a64cc1bc8346c1f45c92b15a1564b44f94144c1f45caba18a1f84f8b64cc4ac5dd6b4a4276558652ba4ac99929142a9827c3f8932ac1f92d26622c2d8a118c57c6b09485355c3488d2564cc831132a64ac5695b2d21f414d211324b49994114220c9717311f1cf54cab87f13b24cab0d622c4649e91f20c2c49e9534cc54c5892e1264691e0b12ee162abac251c23d1f1321f42158b1575f423cb912d54c23d930ab464198a9a5207eb589769c24224d6b2744845049d88d0856242d8974f42152d15d4d45889d8484a08a524d735dc4d58b2c60932154f46cef02155524c564bea2a21c455291822b421ca108a5042e49f115264455750991229a84bc8329422c498c110e25c8f08b314b3)
(k 9 31 0x2ba09d0ac8993e4f8c5126454af92927215c6706758447c472ee14c589332b611f25a9c87292224c4f89c99a2e28a92924223e9a822c691caa689091f3048f12312d44c2453921c27d470931825ac298773129e89a93f5040e54b58d2fa3344994b14256ccb96f28e14cb599f2bea989c91f29a5f4af94b28e4a48a87327a24c97058a3e25cad89ca5a352a08bbac21ccae93522a24c9488fa6651c9e8de22a116304998628ee25c8f13e5ac7f0b10d29d820c66a664a420c9d1829785e52d2de51cb893326aaa89a95f2d218c9497d13ea491b06f052a365ad732964642755315321c55c9f12d2ce0ee4ea462822049093b2924d48f0fe15346c47ab62829789094155427c918e22c4274a112347c2828cac62364bc408b90571162249093523e4783993e284418bb95558c589222c22929796f14a4644f55b2aa2c44652924252c8f93525c5849c8c5ae25f43954d26a4844e5472828983a8e526a48c5091f226609de1331dc2564594b2de464528852ae13d4cc9599a26573053c7f1324ac93ae648855abe1264a42b8b126a454aa95b302c782ac94a329f853c934bc24c5f0b988a3044c93e18c1fc3b8531412aa54ca598f2de958672b64bc778630ef53ca1041aae43827a7783f5cc4c85f0ee4644f92f11e3149a92e2663149392b102564a09552424d45ca261de18a1dc49890aaa53c2ad3526697877b021deb084381e18c11524c9112e2b89791e0dc2149f12926a4c84515322c4d442a822f24a490982a484bd2106e4d4b09671321dc5688b153504948298932c415658858a821dea98b5ace17c4792916c554a115521428414d530854bc54d5526a04ca9a4bc5598a1d4948ae2fe5887702523221c184590fe4a4ab8be25e9f86627c154454b4b3)))))
(br 98
(br 87
(k 9 28 0x3288a85318620c198671261963792210ec88970911f4224ab05749c93b504969150fa2a83e937244710659228183e8690c62cc30c3eaa6174228ab0b24a4244892060c81c4458728de18c479221743486d2e423cc08921530ba9c8a50b2224348f227203b972be9224b455919252272a085d2140a5604a4a828d881853d152662ac42897196bb8592740f4122b89031262244289e4548d8ab26e4b4948a20970d240ccb0922e40d8d69121e41b57d10a02c528250a5574a39910ba11e4f53908a4a56108d88f10e0ae6590712d225530970a697844b1220c4991313720e26d410911b40b42258929a504e508712644c088892740fa0c5412e253423ca513a244ef0a5053244b307914d05a2949d893244c30478ba4a4a08ae9410f24f4a492f2721bcc08621265c90a07754c978cb2725542ea2a0922ac9d8b932a4dc1744590a19c658a518681a424e43491e08a459ad12625c0481d09a5d4aa95d32a66425c46c891b41cab691b10e654ba8692aa2a816a5a1568182289232a488488250e51554d036a525d4aa9710ba534818620229169e83512e46c3894a047aa61bc3f883136624129950da6644525a40ca68911f412e2b831092294388b92e22c89e8479228c854c8b20e4bc958592ba46c9b929454b1)
(br 91
(k 8 37 0x348219964fd3328e56ca49932522244388f06114cc096326e0561855306122c0821f4af9530aa64c96a82359891562c2318348ef52c10e1a5412b24a45594b06454d7d0be8c2898564a49028a93a09b0eea997211e4981f45c86b1161bca08409125f42e8410cc3a88f25c082a08b91fc282a592712e564349572266449c8614bc24c2042093a3c84549d14125c378a09de0d2478779561fc25d2f2721d57109325e5984843e8450d63bc478770d21949330c2885744b9021f48a96f26e2e4369470b91342044b92612e3f93b2c40b424e4e88a4bc6187f1726442885c92e1e499)
(k 9 28 0xc610326696844aea19cad91b11e2b6899491912e4812c42e84b0eea788db4e0be3385891e12d53c908de0ba6546d0b95f41847527259817c2e96620ca988f0ee2243e91620641c4785327a4ccb98bb8968f83f88da5e0925885f24423c9488f9564bc9925c2286902ccb90fa1844492e2643b842a7a17245896aae114584690b690a21c4f4690ee5d456c5993d24e4e52d292a093308727a4883b88b4ec12e2449c9265883ea8e2e22ae9e92d3124844c94925e8f9de0510e25583487a2448194a10a24c818910fe4bc52cad94d4b4b320e5ec9c92e5bc0ce20e9691e17c4384f32e51cb78830fe55897a56122ba89090706210c3696f47cb184c9ca2061190b65989c88ca9e8f90303890223d070ba4b8408d21f49d9620ce5293f15f07f2ac9386110252c07a9493216c2448309124c14a458aa17296845aea5bc24a559ca0fe598870a52765882448f14a21d530da77859907091172a4883a8248c41cab2fa4fc528692768d98613229a2369097d24a2429b99505d4f48992b1611043a8710b927a4549c897a421c57123e4b8451121f452852a0e1a47904b4550821ac4786f01a2447284bd032c44487d0ce1563b92e2262783114f18c3c8450811a4498a51164d84086f11e1c4a089b0c32448f9960693bc21c5727e106978348625040a658d7708644c458e506216c4282525220c8191227e4d8448fe23e9181588a2425294f12223c9d)))
(br 138
(br 144
(k 9 27 0x5584b8aea3e348b720e15cab29e18e4d88d1554bc33855a064489a90215e2449188306f2143988d2922046b0ab5c42dca10b194261825c9105f284b309713619a509494a42bc334b727c2e261c7526e574c48612921ac1a57515e0ea4695a2e42e44f82bd7d32627c9292f10e25cc711630c3985c91e1125b8cb0ee2045cc6199d10252c2fa57aa61869d98925e24a8196d1251544f8cb2925985b8ea0c71d4524b728410a578439222cc3984292e1dc2bc8b0af2dc47956077116204479714d45595a0c71562cc671860a64b84ba5e25e23cb7334930b493751cd199320616b4d5631664cc4595f2da2b6bb859a4a48c58d5515530c9392f1472c69c8155752c64e42bd7153c2cc618c705735c4b98f16ea58575374a427c1d4691862e422a923f85793d2ea23ca594f15b54c4955508f5c42e8892924a42256d0b915e428598ea26a568f211f16e16e32c5091a7143092711627cdc9a14f45c5ad1712b48385506909f5cca5a920c24892514b2aad4855a5208a5c92f0412e2b481969baaa40cc296d2965c48f93b2e64bd7d065a7a6246b9031064ccb189ea962e28f90724a1545c97d6549d)
(k 9 29 0x8f95d15524e53c9d99964463ab24dc1629e8a9a922a6564b329e27c524999722aabc84596e26e958999492564dc389952bc4ac99abe13b4f4558c748d8115d09f29e224468cb0811a92355d09321422c716049194b15e644bca522929282ba47c9162ccd93d25646ca392309258c639373324a5351351e405bdc14f48d902574e29a10e26b4af94f2a62bcb1985604aa9950b164492822cb16c5692c4b99232966d4b4999256674c692527a554b695330230a228122c09722243289316e2b46d0ab1cc2bc793820dad08612524dc63a72040a764d5912525d45b9792d2be827c6d19a2724686935a2442cc352da2b40a8550ba1d4ba89d2d22041d54924a2c4ca93d2840aaba92f2c622c3589f17d2925b93657cb989f0d648c9595523e20c6588f2742c83a8a4a5648c9288b0fe27cca97d25e574a11596645f4790ac89d4949191f256574999350521043a9550d206421581122468ac88d2d2104cc8590f254c32ca489f274af07515624d390ab16623c1b4c717d2ba508811c407f30d492462749a93d25e41d1b0af139284b69491491d44ea5209318e5984d95623c3f91f0b219a2447710618e41c458790da3888d0b32844f83895e274991950fe15e20c508c32561dc911960aa5b8790cd1ac388a20690772d2a488511a5749e9021e4919552725685588b13e58cab93b15e2dccc92329e4ac6595306d5542da22a7227252d290972cc4a51b2c571))
(br 143
(k 9 26 0x1148905599a5c4ad31a5e4c08990c0a424e840a521c41562e9421424684799615a244c307f1292f21c4378a1129234af1120578ee1d57708b27a779561264b8bb834a42244569ae12e2842c8cd0ea35c818909122452f05095e1949f0d70d724cb91212d25649e9492966945c8d727409f5bd3d2964649c98b1162e4819622522746190332c2429ea6e5281f4ab1221a52d1821263bc0c4b119a1848189111a5886d27a24437865132334308a52e43b92315a18223c4847708b2e4638a495a264328911234f4c305891e4f48108316f20625cc30fa1c44a4b11222647513d18e9b84085792621c3a8c135c0452bcb911a3349088109331c2c4ad0ca2442ae499862644a5b10ad3044793e0aa1622b46693d1326449cab22e2528650cd1846b8489721624dc3289914a2447d14d27a6446189f48427d490c324627c58a525584f89332c644564c112e4eca79470614e45e46516912e40866a7a2d24e4c292f3326449fa42242be9129a82423b84e87f1945dcc107713e508b998e55862cab4f44bcc491e2341564883b9825f43c88b2764fca395b2ae21c638a130c35c4ea9e13a4b8b18c12fa4b4bc820ab22043bd371214e44b85593a2ba948529422344c912182658508ae8b8a72624ac93b0d6b98559225245c5690ab12e4a53d25a1829b858d4708956c9794929e9089092d274af1210578e22ac4f5215c431cc314f24658c2bc770d652ca489d4a42648109f24453c6109d194b949420c5cc832c46388d07d2943c8650ee484778870c727c15d1c5712424298618635827c5297214c8b09f28423c910c72426089093a14a6593711211211220c37ade15c2c53709331c3b8cb1211f4224c106927c266428fe26424c970c72843046507110a10a908a108525cb913d244226448a11721e84cd3d2744e42e53540caf0af18214a9e92d464e5)
(br 148
(k 9 34 0x1f49288d1593042dd950852e4a683e9ca2b254ccb0429425782fa4f4ca96e2ac3792f0fe23c6389f10a728a12925b54113d49c2ac5794a32a9682c21f44593926a779632ba4cc638832fa484e50ef6144f8a109f4948394f25635c5288d1960419caae97d090aa664c9c97d2ee4cd8113e5b45084f897aa6234a50e23424e5250ac93e9a95e3624d46696d2426046592d2dc142104b69ad1821b4af5048918608f09c91652831831936468c32bc188730c205f2bc6d04693660860ca989b1c44493e1365b89a92d0c23e85b90209a3a89a875092464a58610e626c2bc5532c134579560625089d2c4578830af4849b90710e25c0c4ef0892ac288812143b94d08f4d4494c1060a4a5b85788b1732e25dcef2b220426c839821dc55d2f0b96048d08d35c53c5798610a4c8214af08a36809097242b0a638ab1ae2dc2dcc1274172389211824f826a4585791a4bca9a423289c9351d41f54113532c0b922c3387725e5f44f9de1e461883057ae2524b088b4ac25d0711e15e4e89b02b35c6587529406b22d3507d13623caf18227c5589d1965882565c92e0ef2e43297d29a584469212bc2563e9821724e87793e2c430457ab216e3042e4af1629e857895a9e5046089f31c2e43e8754b46043082bd4f3049ea321252ee4d93d2ac3bc5788b2944949e9967284e46191b3a2224309ad26e2ad352821492dc1286d116114619372561d4c110a294c099a24a5243a8810da614a124c1824d40974d49b8855cca59b72bea793902048d5c5910c163c234af15629e4e56115932c30d6d0cd0cd214a51574bc0814d4cd1961b4b69611a5295490a55040da4b96249814a4597d29625c5b82d0421043a8cd16230430926c083893219a508588554b4b3)
(br 190
(k 0 0 0x0)
(br 153
(k 9 32 0x3947788903b88113b394b71721948c8ad13b22c2b8e65dcaf8554b729240c899194bc428830810732b21d48c975154329032be18c458e52ac2aca5026c8d2825ba46236089aaa26cb909746c4710a3223793713525e6142b9410ea9c8ba93a4ac8c9130ee5cc9708a6bc278650b64dc4d91b2963044286f11b1fc730a115a1942757505e52c2789b2723043f9030de2150706926e54c1cc458752724b9560e61fc1bcb30756444e89b2945d425cab2243222823f8ea4d45c9771534bc22c850b32942cc6f08b2acd708b1220ea2ac4086b4dd2300cc732dcc886b29611c9191913615c3395f1062248986f14a729261162dc4ece54fc08a1941dc778469ca5249696d1725643944525e4e9352dc2b89795619ac885098619a5985d0434e4274a506686f24c569372c25643b92d14222c558e520e4284d8ab2244889723c11e13d62c9d96d394b70de5642b8a09122449a8a510a25c8d84f2ee30c5999627215622c3b87d12e23c890ab5044e43bc890fe40d2108b1c41e82752108b1c44890a057484cb0893045085d2bc0fe5b8892de41c608910e50c607d4d42e9720ba9e95e1cc2dc9d07795e24d1b02e87291657a6e0972e42bd350c6274529361ca5585cc48a6a25c559022c24e5810b712223cc08a12cc27a5bca5ac254cc08ab2824e459a7616608b4ec8d9373bc750899072b6274af40c564af98f2fe1867293f05ca06578acb0248d2d05b8ea2bc96a3214a23c23d3508b1d41589332cb1)
(k 9 34 0xab89c95e40c2bca5a6e2b46181a8c34f48d8730ef2ac1f4114af27c478b491627625c754d4508505354b450427aa98832e2534a09130b91c4479030aa574af1260b9174b732a1262dd3519528425c41cab14240c7502b91e2bc4998615e469ca0728da2bca088d584c09690ea4b409b2dd350752ac4dcaf2461564f9531ca46d4713d534ac9555d40570c653c498c34f423c2b16f41c8995e52c939031721cc4d89f09f25ca50574b794a9e92716e5544086d08f2441292d0ea52c308730aa3048199626a4fc608aca5a4ec4f8cb172114b312d1821151905b8ea02b9de3a83a98e2349798513e32a92896ab21564b8ac849956428ba89f3062349105339410a63993155584ac89713e2443997232620ca509f2c46583f875116564b68b913e55414d3949288b2c2348589725b4ac839a5a4980e6349ca4944696d0ca2e49794918432d3f2dc4bce50be1dc4f98b122304638a798931a244611ae654428572be0b724c9d8850aeb98ab15a90890a4a694a495914105322d5712b6140daac9854b45bd3f14130a3949f8cb52c1564b94b1962c45b4b7050a42524ab94b256a69550ca0908ea4b4b712246c588c12f2654a5b02ba82ad4119652aa603f96e2e4a38572363bc638aa9ae2957349c0729376041056d504b71824fcd299515a57cb08b90ef22cc28830ae0a78778a61949bade22ca996e3049f8ad122585752364b42dd2510a10a4dc9694b0c2638a513b25a564a08a127e20c4f95625a95a462e26044b8cb34a5a4c99830851647786d13e0823195912f2c41deb88cb2828d92d27e244af4f49d))))))))
(br 119
(br 97
(k 8 33 0x1cc8158409dac2334468b313e26c3f94949d3d23c9585b14255cc11262944d449c4596213b4d4cd0b094e24c750810ea5082187914252847a5a4ad33075194be852cc130e1acc292b24a22c58a520ad22d1f0932145c8c509b13b10d2525b91627c4c8a194e0ce1a4b90a71e44a51f139093a56ab89f1fc2447305c84b11a50ca72ae4ac5b92923e2c44d10a1720e6458852724a48989b24ce52a60e515cab08309a95928249c8c95b2c416d790fe8693d10a2e66295730e57c1192c53327a458ac91347c11f4e499a1a49c9e8a52c45695725a9d8850d65e44ed1331a1620f8b998a61caf87f29eb78a188b5f44346512728e23c9e8a718a2b8ac816d5b49c50d3913e5dca796f4a421a458b12fc55d2b0b107d314528772de14a2989908523cbc89da7a41c435132525584349c9062ac5f83d28e266ad8e1a5653c948cd12949d531291434846086b24e23ca98a13364ec418ab1ccaf)
(br 89
(k 8 30 0x2bccd14a57cb58932e2484f715324e14266a522ac3765292756c49cc112562c2bc9b0f72441bc9287f66c9b9350cd4bc614529552e4654528b93143dc9aac614f4f4d711b1ee2b24bc244529592820e4269951792bc26d3d24c9499a52c334a105714e15a5089b0ea938ac98a4b429cc14cc3365053d26e2ac284c118a0cd3b0969ee2f25793b18a4bc6089b44c14e2344d92713258c5088546ca989e9272ea574b89692422aca690d1135048c96d15e56466845182179525353dc32893a4ac482bd5313d49c2bd3524a4dc8984b8962f2508ab121226a19390c530a9488dac61acb6896ab22944d8579ae52429d3b07b95e1ee4d44790f25e4993727262ca584b27626ca499a1ee3faee29e09b2364992721e1cca98671ee284564b6a52668c548c4a47b8c527c44cb1)
(k 9 35 0x2fab88a12ea394af2921ee9a9252324b42bdc515d5042259120e50c494c107295e3989e93627a6b92925e25c3dc284499892ae4bca0824c508833dc97554448b10c14d42746523e13a629473264947289110a5bc122304959252864d44d5412ac2ad0d1532e44b490a3e1ee468a08c522c4353303dc05a725588d0da56c999192c42567292d2665d4928c512e4e8c48972a620c4589d24a3989a8468e513a2648ca664b4a99251562149b2bd1317509692e494a394926a4ec2b8e510a26c4897727a4a4978b12aca794352c3f90f0579254f4a087d106284554f70ea4d45684e97260c35cc128609e604a1962162b186b9350ea4a43f86f4cc4f4c51ca2b64ba3628229a4d4f7292484af28e15ca19292da1d44e87ba265644b87f2ac9988d15a26c6292f16253c878b929652815b44c299624f44588921e4ec4c84b0fe5792949c11655a460aaa72112234b7a6647c508999ae8989118224a949230fe66854d392324949690725e55ca38b90e625c11f0ba5586528241c56961232112908c509c9632ad53091274bd89aa561229684b91f2e4284298e6578429ae898589772869e8c129e1ee6689b2961ee9192924e1fc8793e08d93b27a2e53513a13d2bc939832d22c4ae9552b24bcab94b2c6928810ea27c3b8a526c728b71ee51c8f8c52865385fc9e89d0c21d4878e526cc187f27218c3594b2564cc4b88b10649c588c51ee51ca19772da564bf)))
(br 123
(br 101
(br 137
(k 8 23 0x11e4d42a80b03e57c26a2d8334341dc6f13a11e3695e24c5b85292e1852e24e84e8611265dc5893f434a088f5542dc4b88f31425a114c5162234be90d26a5bc478652042dc4b91f26a1bc6284785549d2dc8b1223a88c88f12e4281d49727e2846286511e2c4528452cc1d4434b08571029a8652326087313a52857b566bc9a96f31209e4b97f12657c1297711e284488631622cc4d43a9192a6484c108947cab0578a6a423492d2725844e88b0cda7251c3a97f23e4ecc397311e204af93f08f15e55860a9624c45aa612b2acc51351dc29a5788f2f26a45290d0de1f48c9591221ac3087510222c9a893234e5)
(k 9 33 0x244af94b2e64cc428bf1421ca484ae91b1164d49d9832662144384e9560d2628230865286f12e2dc1cc528590fa1c41cc970861ac6283990e20c328a70652441cca9a1a27654c588922362143e8bf0764644489394a4784490d5b430a8d93d282465290572e24a53308f2dc1122147317e53c53c572be43c24e8a86625c4a44305cd3b54c948971164182ad3b3144ec418971bc4ec5590e3b8459332e21449c89135a5dc8c8b113324e5ccad9190c6a994f23e4a5591274d41943896906225c42889141284c48512e24b4488294ab4844cd5926a4644ec8711e4a425c5723e2a64a54f3942c454c4188f0ca0e422cc52921348093311212c5ba760c64e857252c18588c50d64ec4489720c9a8e523217cd795925249c328710b62fc2695b21e25c3587d1cc21e8d94e24414a4591514e25c8c9294340d23193a0de57c8726605fa1a4585b0962444185728e1ac4488512e21a865780dc18c20c5514cac9412c24f48c89aa9e224358650ee0354ec6f083114af0af1f41a43b93523c2747508b21423cc508695e1bcbf11b21a52c4b93b29c24ea18832664ec3087516e314328318b710e4e88f29646ce51b411254c2b9ca1dc1dc970c20ee588750a74541dc9d15660829c4acb721c810e524c0f2294608a12da29c428910d620caf0af85095e29453a9e1942388321c294750911424082b91e2d69989c87e12e9f84896252c5b89315643cb3))
(k 9 36 0x154970612ac24c6b2966044e8750e61944f8ab89f13a26450b5e4ecbf86705365cab1352dc65c8fa961562384998213e568238de0e69f94f0be6383993f13e21cb313916e2cc56831c932bc5597208f96f15a2153b24c5585595e2e48f04495e62a2627226a6390d1122bc2286525e4a49e889a66464a491f119226429153342461128fa2656c9794f2765cca4a8618e18a19a498af53c0932dca3a9e5cd130b71ac12622c4e8e518a284ab95e2cc1d8b197215c4b96708e2c4bb9561132dca188d16263ca7a760b744c6f09329e978aa87d1134d46293e16615689a4618e8fa561dc2bc4991f0179531420c25b8ad2965fc2f91f15727c468b09722cd1313b23c8a98e166b392f0c704faae284bf8b744c5c8bf91f24c3fa56166a1855a6623e4b90616606f15a2dc811661c46090130a4cc8f860a6a2e42acc544c05591e5b88948ccd0204b72023049328e4ecb9a9e0af24d4309aa261829d9192ea56c628751ca58ab20c72cc5c94e06388f24c24c4c8b92ac60824d2b0e63b8458d215aa185595e6691f2c24845892d29e20cbf0499662e43788324424c23c17ca097e252a78570ce18c4c88b0de6689713a29e538a994128e23c5c93d25e28455457112274489212661ac5393518a57822a5a1f4588690e620c9da360114851432363893926a2443a99a598b913e47c908b113a25c4194a029a564cc5094310a2448d92e2bd27))
(br 114
(k 7 32 0x12d26ab09251472e41225ca3e1cc3288528241c9ba0618a47c38af20912e4398975bc40d3b28648c32cc113a28422ca511f4cc8788f047c9d1414dc4dcc509681863ad655cb1821d4749c418730b626c4dd3312543c3f93b1264845895e092919282584c318a8197e4ac4951b0c326623c5f92b2c656cab16e4a42ad3d)
(br 107
(br 102
(k 9 32 0x12f0ea1148a89b2820af12243c3996666c2cd7711b0d624c4791a0932821bc2d99b2364ecb314e4fc2ccaf22c22c894cc1d5530a521407526c538a510e22c3588f14f2bc5fa362dc294ab1262368685791215663a0208b29c6914911a54c114931dc2ad4705bc930932bc44857a769995327e51c6392524e8985593e04d48b3425c449a922ea6395527e5651513646c4dd0124e059aaa80a8214a554a69354cc4dc62453c60a6aa4907226292a18b8a7e2245258d2b2574a693310a29493880a82468b8a4a0c140553133465030524a12e226a8d8a511b4843c9662365584389330424c752a6504ce98f1951428092513e2252906b1352322b48b29a27c63856a261d42d90d2522ac80881aa61269d8928ca2b2428869012944cd2f47c2cc0ae24caf454bd8c094152c428d091520e9994f15e1e4ba96929a4bca09260fe308c130254c529552b61d44547309e43c42aee16654cc708c92925e27c9310ada8458b31829e897a7651c45457a3e46c448a4a4e44d2b)
(br 99
(k 9 26 0xb990110eb194346c399530a72cc1531a59521410f26c632a61cd4f09b08509b1d42cd151494a51b0fa27c10a8d9152525588a8e60b349c836041669e929156968234a71061acc192f0831f4b195313e56cb7a761561d4c098521a49d13113115252c082d25e22a349470fa27c4d50114e4982868a84090a5592515a2fc5394f47c23e5592d12d24d6d0ab126ac8085454a10ca264b32e42764bc4793f29c204beada509952b24ec670e652ca498222d151151ac4ecb90a71f4b18a1a8e28e24c7f0550fa958308750a12b44c8a191529c3c8ab47c1828a8ca32a27a9d8650a626c949191494ad250a115524c4e4a71560da4f8990fa1948fb022769695304554b53c2385089794e4198715663c29c9da7e8d8285430a16046089aa3e1950109323e4ec4f8ab0fa2645092d2c2504851011564951330c4549c8524909a9455351152749b86184194e8f89b91f1ac20c4997e15a328235152f2274bb9272a65043995e2421428f90a22a4dd5515504d94e2fc35a6a4dd0115526a1268a97226a2643050124e5045789ba7615e2fc9b0c31d45689629e4548093746c504b694d2324849693927653cbb8c32cc1ac47cc109f4845991b08126c8c94149503)
(br 96
(k 9 31 0x23626a6588325a47c8082e88da2a4d48f95340c15a4d91f0ce2285391e23411518d0326a4a4479420658814cc378e64990f09b0ee3f8a988f2021745910f07d40d250659364948f89340c8787706e19ca685b2041bc8325e1fca988d11e4ac5093a11e898bf0930ee5785684a13a3286189b2dc32c5384d0c246c87846d4726630cd09530ca819291a90ee8087f1212746d1250e61968a93b03724c4d88198644c9e9292561264a4af1431fc9f0278c61026184090e4cc29c6f25e47c8986190623c958658ee14e8787f17e2dc75026c6929c9587f0b99424988a9812b2404b089b40c23429c69274495412a62526184797e23e4542e93e11520623ca09532521e4209252bc650652364d4579250fa06a4984e91a54c3f8c324447c8190f0fe4a4258931d4495130c32dc5691625e4543783aa6e1849486199508b1065392f28429d0d2b222a4084507550440c9f13654c5549a92527a2bcac8878812424bc4f90315e8a8819424984d422ac0a1a46c1c49f2a61d48d03229d01137115564ad159194b3)
(k 9 33 0x234d69421fd1510a584568a51321acb30d21144492114311b2cc4c92111e0c438885504454468692de23c9b08d2824994723e2b21162fa5a54320e5ec24d6b1965bc598452e246c4daee51c9389c91f1894dca69252326348d179266a0844ac28182928d94f29d2f13327a4949489992922d530b323611253a1a22a2e41e93709e2149c9470ca22446c484b940c1bc9b11e1268695323e9d89096e0625212245ac24922504b089b40c9f093046a924f4cd85125e5a49488d94249c569771962251528247d2b13521a20c5c9250894cd131291663b89a891091484a99192b224ca49712c20ee94894a364343186b09f1c44a44fa8255850489336284c48a0a264bc469430c64dc1ad1b0a72cc3f825e9394a8684493621a3686593e24c4ec9091b0d6524d289b30a818a69351565a4032ccab2484535812da26555081859292c090d2424d4235a91032243b88f08f5644346525e27cb68ab4550109f14b24c0b64195e23c27cad082202558818c256c202818558ad29a4ec99a3e4549e92911e45847cba92528e55a1a0bba86116999132765bc979560ee5790f24e9585791510a21c4788d0ea494a11492664ed1b08b107116819361431164a44cc8d8e655842a3e49c2b89792627c928830fe43c26d0311a4081068a95e0ea5691b27a4a44092b1b42765585590213e8194e1711531262964fa425850308b2848d93d2524acb90250999564fca5a2626c4f9150fe43c9396e04f2dc4cd2710629c4791f21e6144cd211012bc48834a2a2844cca392910612c8f90f20420c93913494a18558ac90616ca58b714e2048993e23e8183e869214484a98ab28629c9593329640c2a86721e1044894a46c0ee092999030664dc4546d2bca591b1060dc4d88f14e19c4550f1421d43088b1022b887080a1e2042c86d0ae54c488a12ee554428a513e499964e8c3))))
(br 129
(br 99
(k 9 37 0x29c8c99a2e423e2f246d4f1021aca7156464c327619a4ec890850ab24cc09712b22644695b1862e46085f44c4d5070ab1725f82ac568a747c9d8a99410fe579060c14944091b2825d49d93a1cc274ab91926c5989298706923e9a95328e52444943090a6a4bc5599a2e44856d30248c2ad3714f4e44e829c9b0a753cbf90f14f48c524ad18922450d2f0b4a6a25eb8a0e15e9b88792f29e59a762d253cbe92f46d151431431d52709b0ad30c37899126564a68c126e29c7f29241ca191325e3049b9872be47c128351061bc4984d86b1061bc2f87f14e4bca106195aa583e8a76f44c9594d43525688961426c5688a1366682293e2965f8af01a49b1865384e95e0d6ad89f55424c938cd5ac2b65682b8c32262bc2e936304b59812b2264b3056a6a564668af19426c6689a9132b42195d08a0fa4c95912e2244e8af2ac25e49c7546c554a08055555743e9592264281a49791f2ba2fcc09532d2274a494353c30d591352bc9b88345501)
(k 9 29 0x4f8fa898750c221c608a111a23e5886f1364548d8730b123e44a3e3e97d25a0a48c9552c2244a09560c52aa9393f26a8095b0a0956998629011b413e6291f2024d44da9e18a28280a362364cc3711b22c46c909352d20ae39a2a18a47c3b9012664546f2bc1acb304d873122558b3162408438af23615e4d8a507d27c9293322a47c5594e1272661d480ac23050f08da9e5f48f89f2c22e2a092d26a4cc5597e12153c969392321e48984bc57a6a5050117319656cac92327215697a2a11a9284fd1525e5b43e8992261ac5892554c1268a93e11b404bf1150a725ea486d15b4849394d25a1569a841d355849c9132321ac309222022aca50b31fc2ac850c113b46c8b0af0b12ac3fa6622a15e808ca09d9272b65388a9752fc9f90746c4848a9561264f84688a0bf454650ab2365289f8fe21446d2508395656c564bf24e53d351072048c9133343024046089f0d641c17e3f95e5583f0a644c4b8cb29e56d1f0429562c44898a6184644cd2151c9f890ade11aad94915b4b48f844a6a1d405753caf29a4e43989d0ea4ccb124a43c4e51517e9b8b9))
(k 7 25 0x14f282aa84da6a114b692f0d64fc9c92d07525a5245786b4f42bca4ab219446c8530cb594b08099a55861855a369d88d8fe106334890919365d49d13514d19a54c4e9632962e52347c3048d8c59392a6554ac85a45c9428d92f1122745a4acafa1444f4c14ec30d2913b1c4b689aa024dc5b5212968a86688a8cd186c09950fa2e4b096f2824a480a5627e55c579811214dc5695925e4ac296b98c34d513)))))))
(br 91
(br 117
(br 88
(k 9 34 0x394e53148c93d0de1ec8a86289b92a9688d0821f44482d94a29c4d91316611e2bd3b0e524c2bc7285a15e31496a560fa314670a70954a41f88706126430c7f05a224468a51363a8618629264089d8af25a0aa4d8b303227a478890c211207a728d21044d50d0fa0d21263ea5607d2562552d49c255550b312a3a98225a24c4d88d1121fcb691516a1f44c8a50609ca349391cc07298a9d89922c5389b0fe15e9685d1262343687328e5c8628af166464899712aa30223d39256104314a51474348a8619720b318a1b52b16a2249308f12a3485c8e64b8729520ea5c4b09592524f4aa86713623c5993a13a1367285911e1fc5bc408ea2cc4489515e4f87785b2b42b44dd3913d2042b51912b16a60cbc96f2ca4543988b2325cc9e86f0fe4fc6b0b925257824ca727255c4b8af27ea381163987f2665389d25e2bce513527a1ca578a394b26650486a5a1d48c89ea7207f4cc8b1350ea2e45396525a15e95a521268aa0e1024349f08b0af2544f9471728981cc458b61fc5c929272599a60aa19c12a248731291b456886a0e0da9e94712b12e0aa8a8c320e1f45386d20444c9f34c434af13912b4f44c86112e4b4a39ca23c41c4f4b32765944a855569454969292262bc9d08a8a519c308e521a4b49c8a693a5c84f8e5226274478ef136224b528427c17c11c9e93e0bc27d152745744f1151bc53c22a95a521e81bd2b1844ac37a6e056254869412ba0f43096926e13c37aaa09e1bcb88930fa17c1683b2d44a4468611365548992b2ca4ccd882b2320b43689322a5bca794727a17d391370870d62844d87b32a22c4fa1a4f4b4915137274af04a94a274a9095aa64f49b8672c24348c8a508226a9c89ba520ea8a84f4412d4549331cc0ea2322c91613eba85b1422343088c92a0ea59845b0e56c9687d1265bc4089c9523dc5785789f44c25245ac213e8684f95526c5c45088d0c21f49d23ccb)
(br 148
(br 64
(k 9 33 0xa78a78ce2e63b8339960ce37861a7e0deab83aab6196a985ccc341c30c669de06194e338fe24a4d82743e8ce092628b91611423c83c8971641660bcc318e3083e9821865283f87b11a28212a3a9730ee1666187b11a498282498870b22249a895264ef07f2944b99a1de1123b87a0b2182ab86f0fe41c1e82f8970b2a48a11363483c89d19a11a5299518a65a561861829a83392a5052d093049982b194d11e2cc3f8f70d620e6386089a1268a85b12a1d4448598b2a2a2be4693524a1b48399a0355247713a0d2334d309532c3349908b13a196a494a1121d4698a70fe0ea4c86d24a5093e29213a26e0d2a48a14542783d27e0d25c95d11a0fa60aca14206358c5995352525049c35304559214d41e48a92a13a12a1d4c12821042acb95cc14e5c96d28225455141149494cb07526426a2a8a4a2a27c4c895196668658a12240f25c86d132304650cd15634c3d92f0b61dc4e94a6b8a79263149787b13e194c10931b43986b1191dc4a8790aa1a4468469163dc3047f09b31c4c89393a06d2661fc4e92625c4ca1a34c434308ef35c30453cc092634c24c9d15d35d3d06089b13a246619263bc4b93f1ae928604d72e61243c8c510e1bc6184f06d3046988b0e65743f83d1ee1544ba561de2084ca6e03486124224c3d92b2662f93a57c13a9f8fa1e42749711e1bc4f8c3116154cb01593a25c698b91324bc6187f294e5)
(br 150
(k 7 17 0x12a4d4611954842e4e5196242628398868a5a6a26ab29ae30c16a9aa8e296628b904d8d2728434b918a5243f87d1662bc448f216a1f45107d13e41c953041e43092e26441cb532a0b49386d21a5049e94907a348b68ea594398b928420e1b4729bd1a49a95917231539)
(br 96
(k 8 28 0x730691d4ef0d722c2756315611649826d2b31c598950d70a11a46388b2ba2ac35c9b0fe28e53834ac62a647834a423d87d1ec9b2a6a588f16522c438790ba21a4483312a4d4629212ba0e4288398509722aca988f24c28e34a7e3b853cb78a99de3493f18e23c5989555c33454c998ab27e58c448c5aae3492112a9789182e43e92b11635c6924cac8412be1b43d87f14e254e512b14e2e43293527e3bc5988f1ca1fc5249530c2245089d17225415852c690f2a480ee348492ca3a86513a3944a8b90bac08b320e4841955d05a8d2564510933349f03b9ca27caf83696648427c7f093254838ab0279371b4a69212be41cb28892846049d23451cad81a54935c8c8e549c13c4f824c9b0ca1b45c8771de4dc4a9ca35c61844a661fcaf)
(k 9 31 0x55cd318e16aa489aaca2a628834cb532c13c5d07a4e46196d1491492940ea208a494a49c2d4610c40485ab6a16a2950d02896a5c43f949164468ce8da095a925c5252e61545289711231ca395716a7140c4992da49c4f93a0a51122889d0da2344b95e256274579c927e49c9c8890891b45a9493146c4628616554109d11535cb909d0621ec19d352a630c9c86b9725b41e8f209534c1b44998e24a2a9270d325c6588a93a0f40694344ea2ab287b8d315e4f8254d31661a65794a12a1b47504e9a632c4984d1121442e8d703a1a63a96a13924c4784911a1d49f8af30c29c8a9322d49997912e4541e87d2726646a5851a4209bd05a32a1f57124e2e2b686b8ba2e42e52512b5949e991132166528f222a12b30cc492f6a4289c52da0f4604991151d49e84ea4a12ac8863a8209d254b52ca308454929411841a427aa58ea58c939332ba434a696d30a12457d15604b29990f22542a834972295490c707d2d430927272454ca9850da104604caa4a254ae8af04113e4bcd30af1ee528538895844e4550c711e27c4a8a70fa2945993f15e6184c9720ea18e4f8c315e65862508624a388d0be1bccb2ba4e45589f12e1b44c8b51a432caf0aa1263e96302088f1a4c70fe15e24cd7504618a70c093a24cca87516a629591722543c9ca1ae1121dc778a7294454c30579ae5049d11526652c979411164dc930a531e5c81aea79262953518e26e66835caf13a49d3d0b92726283bc690f2728295530afa82729ad1956242947918612a468592da284998c532c2bc368f71ca2745851512a2e4334ef27c1260b4b99ae26e46857a6a3944e84fafa1d49396d2823159d0d28d71d415452b0a4bc6294152521))))
(br 138
(k 7 27 0x52419ccd04b90227c369264846b8c716313e1f5490a7115610931447b8892e22542e84dd214ec292b08892421ec978f72ae548990a493d256234930921a43c90d081104288b926e29c308893340992043c8693347507f2bc5aa6a284628cb)
(br 123
(k 9 33 0x25e4349d8612b22649e8b518a5949294925a1473142657115233433525362132c88cb27a30490902132314e51212bc182394b291a4348c92525a4aca48d22849c96114d09e9ca999091662e4918cd1a658c9292f0b792525e40a564e458472a422bc4f94a14b2926388f2ba434c72ea1b4435570963bc185473262eaa592712b574b284488a25c458990b22bc8d0c71162bccb0cb1822cc650608cb2349d955142266868274a11826845789724e2ac86a4a4b49e9ca0da2bd3909b1ca5a832c5988914e2083132a48428872ab2284aa8c12da4245a9520e521a21c4b96f32c484a9136264508b31de0ea478728b513a195b11561fc97963294394958b31de23c3f93d0fa58c2244558451c564e52262ccaa8971964e4908c115e6284490d073264a48a916623c6099a1520ea5096713a2261d4c124219a778a716614e698469ca2d45296127c4ac53c4d99618e508274cb25c2845525e3bc598508fe13a45834ac64ec5d4d316542425c7294a29c1d4a98c513a4c83f91e2ac4249391958432c369491324950d05f29a5489598212530434ca127c2c213aa98fa154699091254352d0394c117cae88b06125cba8a711e0aa26c4f0e527c29cd30ca264548ef24c21a498672fa54c528c512b4ec658ab3348150429619a23d6514b524c392312e4cc9327218e69863a762b2548668b5112658435412942266095e2769084d8891de24c599132ac0cb2247788f1521fc4f94a2566094916a2bc25ac24b53509e99a34c128651122d44a861226554968551591d44696d15e274a99092324e45c9210b3294ad)
(br 98
(k 8 28 0x65825d654641894a4b4309b107a12cc88e52125549d88118e24c5785393a52c4b83509a729490e50e52ac638ce08f3944e8a73042fa4c99a19a2cc4e8aa0ba1e826e2088118e4c8c10552cc538b22324ac6594915e1546095528e4f55d09b0e5264650cb25a524ae89719a0ce2a8da1320d24584098e1b42a8c119a3a831c4789319a4088b0fe25c578394978932049593a1023284e8974245a8fa2ba4f49292d062304558af35a1d4369552124484b881362334a55041b1212338ca9caa095558412613c4b82f9964dc528409125254125a184978af0f25845c9551869085786919a1e539)
(br 153
(br 80
(k 7 25 0x2823984f27223c7784e99635cb286312e1a6408ad15e2a434c528cb141242a68513425c42349ca1a4f44ac839a107a34c18aca295092e2124cc99109d4843a9021e4608af25a728529720aa294c308d2545342bd412ba49cb8897264434b5)
(k 9 37 0x6503b85586f2a4d71360644987b11e081394ab93b2924ac9786f1ccaa92727432c510d74d41ae4e88f22c204970550866684e92a13a22c2a9550d225cab8a526a5683a96a13a0da274810ce1443b88b16a2943793f34c23c8687316a618484294cb274458ad16a30c668f214925e485352aa2749c97208b13632c204970932a45a8a55043343a92f4848914902093a4d44a8e524c3c88b2ae2d44489710d3345c89f9a64c865834cd712b30cc090724c3b9372721bc9f90925e464a489916a0e52a41027284088d11e348350ca1f49d0753342a854a6a30c11e194931deb08329120cd264b55046101b96104791a2548689d06baca2fade67c23d8f03e4dc5991330226e6055f0815245a81cab98c3235550b51521783a89613a2c82f8ce49859aae10d4d48911351c5952b13b3bc2346f16f4fcc104d5650ea1a44c8971561ec2644d48133428254a1a2b23348491e1f420472897274584b912a166584c30cd4bc19c4787513a2043d8b912a30c979191ca608184468ea3044a8b96044d44691308d4dc5c92f48493069294448fe2b212626c448ad2922645a872a6a32c52cd312ea09992422e49b89aac296840a8226c4587f35a4841e48d394204930a962c4489516a1d45596315a66ca38ef0d208b13a4085b2124e42346126a0f2499213166b8478f60a9504cd186093204c116f11a2755508caca5647793f28e4e4aa9ad1863059908f27e2a43344e91a1fccd8c14dc2ca30c9ca7a126728a52e41a6334c5a82534aa8b926418249a0e1822e49aa5a1ae4d44a8a91261ae6594b08123c504ef0b19025c8cd10930c0d29a9822c296840a420de3d860aaa4e5490529ae49c5c8a914d18234c529371727292d26a2d40847519a6b4304c31325549ca1a5380822643f88b0de6b86d2422e44d4c10ba548ad2721ca698c307a13caf))
(k 9 26 0x1520652a4cb0b30ac3d8692ae2bc9786b92115e564abaa6528330c624c6986592e0642047318e0ea5086117117520e32d210e6164b28af152196959491ca2b4166529ae5b4ac890a1255c3946b89f2ae564938a524a1bc2a47f0b218c9189186311a1bc3f8d215417c7287f13e1a4938a931c1a43f92b0aa1ac4f95714a3986ba5e408205210aa064ab89f15e2943082f9962b4ac9a61a696a822e4494142908812b255c8d1722d4c10ab34c7707627c2d86b13635cab8cb12d0b6568a516a14a25a3092729a4e8b90c12821026b8cb0ea2b4778b51564983a99a07f2e4c30d709d3050d049c7294b504929024e4aa9610d32b4668b524c559992c25749f8e52921fc458b524e2a4ac87299634d350408a919a305352465c814cae93919a658b90ee2743f94a1234d4929552723345288d11e61a7a0968b91fcd32640fe04f1ca0f47f1862554713e274869a61849386d1261ca548c116a50850452cd72049f8409960de4f8a094a26a6685698614a478285411ae5542d8cb2742a46095513a4b45094b2e473141093204554499473044684d57332c2ad6304990223c6698628e5086194a1864cab61a62aa0e69a893a76604d725a13e908cd18212724a4095514a1fc4592d19a4d454a822429c8c32cca7)))))))
(br 105
(br 123
(k 9 34 0x20453c589160a52041022c48a95525a41aa64344ad4118f32ca49210a714a47c831651f48b0c2224c392f0be2422e4790b94cca49751265554d0459724c82796a10f28e4aca513e4e8aa8da27a9a8c10cb2ad3b1390b14ac530b914732c3f9230be4385098e1354349505894a284b31151ac27e142274870996057d0a09b222c5a86529a25c968fe1168f8950693024084e49d69c4b56d18b2822a84594a13a5047d1212e431c8f94f0ea26abe96d16a604b2880ab25341f49512ec483489d172cc87b12d57c254a09350ca2d4284a50a7a824d52b4341425295929a19c51d5f0a627ea083b05e11c285010f64ec2046388b0fe2651f1390de47ccb0811669595629607c3093b14f1ec4fdc119553425c29422c815fc3781f94d53c308c11a45041ed355a426a508662e5610c11425043c8970be1fc4a86d0f626414c4b07d2748c8299124ac5993e0472fe9f9470f6464b189f95a2c22f89f86f0ec32c4587353c1ccbf8b947c32d2b16927cb144c5649294d0ca20c358c114a58cb097e1630bf2244a87d27c5684f90221c2054f0c14d4254cb11f2942d50d12921ab68a590d29c12e4096620289853a760d62549787f16622c5395623e4c88f9152e4cd0a787a15421a348d905393e234598670aa21ca795f07b29e29c35ac643c9790221a50947090a9a3c8868fe2ac505391394cc47c9092e5282044e4cb2948099a2e403990652902112868790624845c94908218480893114142a0aaa13e29c5991317e47c5084530a5945c982039aa6584751b44649c86108694210260a8229224c8f88d3349515a2a647c1e48c94a44c404a712a2e45f93214d2643265bd2b2e657c5ed4f504658ad2722e4c70a52d509)
(br 107
(br 148
(k 9 26 0x2acb585055d24a4b4304b51cc4fd8328e30206eca8b92821ec610ab13c126ae8b52824943d99a14257857963282525870d59732ad6f0b7ad68792116320e4048693d242142a7a7228e13a1582f3024b451d4f13f1044b4af29224a498cf9814844dc9fa7265a8e4bc5f8ad32e102b89530ab5743057913f1dc615393222ca8c84a8b52845356722a4d42852515d24aa08735375840bc28292b02124a99655241b4909492325044ca5a0a48d213a234409721d8af8561725984f99a5cc5254113f09e5845098132c24aa09351045ccc332a1892de4d5491962928f86592660c1a5650693064f86147f0bf5944f89d07e32d5f092a824d46091f10406446986c589a89e9ca4942929095f2de58cc31663344084e9351ec6d09b87a2744944119a30c159212941263d8bf1022cc5391909e9782088b2de0e63f932a784f94d14912c4951f1564dc2c2c092d54c145650a5464728b29964e55952c284348b2ae2404908b59532b2b0822c5595f1664dd536042a655a8e1824049b9912424354d0af1caa081984656d29229aa090d1a48a88d202284cb16f2b25ad3916b4bc57d4b14b30d3309509312aa78790331663944a86b1123f86f1161425a85a9560ee57812a225611a4594a12b42beb28c0a9235a8a8b2a665349c93d28e4e8608b311f2852f0930fe2b4c314b14f604ca9472722bc9f0691724c84c8ad12a22aa48af19615a2645a93947ccd0409422b45f8cb1660ac4a88719a2244e94a19352ca683a8af93a5c45285792a4cc6a539165334b083596a524284bea4ab19475052b)
(k 9 32 0x2ac9904dca552c04f2054b16a2aca70a25648082d499ab2aea7a14a95884a5e0fe14a5090147c498604a529e47c9792b0324049d0755f4276574a589e2960c9470a54ac4991f5c41d45586514a668a498211252c3f9552264245789323e5646c90107a8683649e831534c0865ab21dc28852a3e2bc5689316a064158cd4649292d097a7647d21052ce53325e4b89194f49593f2ba58460840a1a52429d552c61494dc7293f21a5549eab244c968b524a484730b912f080b1e4bc8695317e22ce89910fa0d2668d90a22945c91a2a63c89096aa69611ad56461a721841823649792d242309251422945a84cc9e9024fc8c95914a4946c8929820c24c8a125a1fc9d15e13a4087710e5545086713e424928b51824ac3f88912a1ed6f25a48489813ab7a4a58ca693325e2244a92d2421b2bea962786c93d1261fc4484cc9d2344f8952420c8a58a59b21e86c83f94e2ac578b55742761844999d0565246583d4cc5a87f116808185331b20b54cca394a40492a722021fc5399a296156584468aea6e54c5953d3064e454d7915310cd916a2248995506929c9f9011cc554ca9492ca0c48987f2964649792b326604499692ba29c5a83d19a1644cc1e94b19a408c125a4950d5048a89e96f13b23e2bcac8a50a590253913060ac26c901061264296399422262492f15d5053701f4568af12a9b8654544c9912e25044dca527a4b46691f4ac1fc32c8b4cc9c86c91f2024f4a395f27e35622d132664ec29c6f03b91a24caf12a09e29ca5044c732de2941794112a51c9993b284458fa075224b511f2822bccd2ac47c9984594e2c6a397927a20c968870a74ecac91304094a1b48a93915a6c8af18214253c3f82b27a114ac93b09e294458cd15a2bc2c86b14e1b45991a23e4c97210711a6092d2561d4529332aa5644556116a4e4a090143535))
(br 131
(k 9 27 0x1292c2525591b229c499ab1425bc5784e51f126a98eea08cd2d2282a49551494552b094a3eac92d12b5ecb094758c5253714911610280ad60af33422d7b08b26e5252b1ca528968932922845291f15e202b58f61594e50d06c8af23e554acac622c9f91526a6389d0ac8b158c8693727a4b458d611334e44cce526a0e525aaca4622a308619822b2258a12422726697217b30c6390d2925aca089d26acd8b996f23e24ccf9630fe1d41dc8b14e14d4f08116323e72935266454a484590603c3945f08b184a38cd0d612c908c112f2849594152c2344344c9ca5543953d14d334282398aa0da22c491822d4a38952662822842850d29411a728a71265043f85b13323e459551212b4364a3ad613250501204504c70639615049e9373124041028095a5c4668c117b26454d7d27247c504b512a51c969332aa4352b0a710222cb94242660be7291f0ad2d43792f172848af0af25447ca50ad17252cb091f2422256d1090c58bea093f0de2128f9472044048726a2748a9290ad101254484a71324d460923256669560e62bc1dd6b1722944094b1160b94e4282849026c86683a89d296294979425586c87f1729684c8952aa4e49793515e2ac4bc6b31d13)
(br 137
(k 9 28 0x3e84dd3301dc5f4ad0d2c432c2c465a669f84e94715a5794f0894bc4f84e8af0ec398c8935137272ac91657cab97b13952c5652525e276cd94f1391ec27d7128e32cb110930490a3e13328410d4e54b47c47d2d09d2bc398fe13a2768f93223e4d4b290d15a4e4b08ca16524a8f9392425042786f15e4bc47d0d2aa14a959612ac4e42952115a4944e4294ab4d4669913025657d0990894d4578a3a7632c5a89d31c0fe164b125e304418991024248692104c96211a568c712e2ac5289a90253c6092147c13a1422a8ee1b4608cd2b20f44b90914a20490a8e14a204b28ca5c846429509504308584892f61acb294b0a5505350ad28eac89ab4a27e4bc3a89d4cc86820c7f15a96892a3e1161021fd2b18e282a38832f224a8f90d25c26a3f9370ca494a59792761068f8e61594943a9196041334349b96226a2e48d0ca23e53c578a115652a726c85885588692a0e64e42c4af2842b48b4d41a46508d304575550a112a5a83a82d53b2ea3993e2661569a8a3a762bc398b5196278408b298f434284ab11655c4cd3b18e0ea6589a9b226a284615041552662bd0d0c231c5597d4e49d0365591791944692b12a18458aba534de96d2125549995713a4c8958458811334ad35087282274869332ae4e4d908b2c45ed212aa1625789a9964b84cc43539276574b199723ea69470c3614908652fa5d4b28c76042544848133501)
(k 8 25 0x2b26c97325a458af29a524b9182284408c594e172528a7ac63169b9011394cc2cd6d2ca32c1b28c8978a68b2b0251c498771969b9614f432d330a543421a58a7216224c1e95e15e8a8728c230480a7614f54c9b9a30a497229d8b14a20c5989ba6616c65a5216f312724808b132227d2917e4e49687d276594b88cb14a1ac99a5609f19612a568b314915a2bc65a2a2d5290cb29c9d8b89321325c8a53340811b260ca9a7613b26457a029b9710a74e43588314958c5352d15328eb5886a6626e658a7a463045f8b09334ad09)))))
(br 119
(k 9 33 0x13b12a2842244d8459ae4686710e1ae424af0d716a3dd3504fa964cd231552fc35c9594a14ab685489d11a2543e8871361dc3488922a47c5a8af564212a098a08118a2843c89d294998484ab2344d8af2e410e6c99a1520409ae4248b2345f8d911e17c438b9276274b795714254c558b518a2bc2cc9b24c27a998751ee2545f8c519a4344d95509a16c498611824548c9252724b50f0365412cc5a87d10e3dc578a12464d45f89b172334990a9182314b10af05342dae6554af2ea4650d4ecb48ad2c4b187524248c3083a88b1cc1cc7910d1940731d53333422c81099ab28a814d434e52c4c39632124b45097d2de54c3c8cd52c16a2bc5295521251d612a65f5571534ac4344f8af3041624e4909ca1e4b904195e6286094e6184e8d926e284a092128e1ae21e608c51ee0f230c56921334a3a66394162ac95e1165592b4a462c2f92b1724845888713647c578a114a4b81b28792d2ccb589b142454348430ee524a98932f651c958af0af55c7ba9e09317230c434cd1322d409361c8b15e358a54cc9d89092e21a2726c925152588588cd1b225d1f16122414a6b93a1866089c98a186315530999261529da8e172364a98872fa2d4418c128e3145789d4ac5f45056121a54c338891621a43b91f28ea586c91f0294d935caf11f25c35c9d11f2b4364b909724cab0459624d8468398ea1643386d0f225c5489516a2b44f8b313a1365896523e4b49c88b14a2fa2c4c50d916226c990b9334141204cd26a1645688313a2ac509612b22c4933dd13)
(br 123
(br 101
(k 9 26 0x2a64e44690d27e534a392524e564a51395cc808a9a72574378a7a1295853d2b1095bd8312723c4acab12b31c1d4b321a5644ac84a5a2964352550428449d2b56c27228295a9e26c294832b2405290cd2569a9210731271094f4b995b1534ac668aca3e2bc54cab2944d83308ca1226d0d0508a490284aca232cc84256562c15eac8ab23443480872b5a948b2a6a998a09390b0a7a9394f1274a4439095b41cc4649c94d2825a492886a560e6a785fa6a23223cb314f21c8aa4e5884694126a26c308950cd53c5056d12921a2ad2b10e584908b11422749303e89d0af2842bc9b23426c9509b31453c631334d44cc9316a25647c939332964349a99a0451d50917d2de878c2880a8215d4ad3d26a27292880a661015346293316a505212960892a5471421164a8559530754ac8f9ca0e61064090e14d4041ace50cd204194a9142868a58399562bca793a1022850f29410d2954d10123c24845b1e27420c5a9360832bc6d03695e178256a09352965294f2aa43cc08950aa1a43e86125a49c6c90215e2748709d24cb14ec0594a92950114f46541242564969250ca92712757c508af2d2b0a6a256598b093f6644ac590af2345049f95915e47c969852ca464a589d92b535531531b453c9509762c4ac3353515e2a4cc8b0b1654c84925242aa85352b26a584b89592aa52c4a8468ea26ab48b491e12b4044b2a62029389fa4a0ea9691f4345049a81e9010d252ca50da282668a9aca1166286108d2840b23785507e0ea6c8b318a588294a92565585492b19a2bc950c526a232c596129e33a720da49450462a564840da468cd18a9c91f15e6384e89994d14a408ab11e3141b85092a102668b09620dec982f8c619a3644316a2a6584a91ab53c53cc706f4ac234af04795e57cc58672965f46684318e21c5951d13)
(k 9 40 0x9780fe25e5999518a54c5a9232aa27d2b26617cb3a828484691e5b44cd5914e1824fc97ab61328f840a9e1b29384ac9b1b253d35059a125f84ac6292323e42472a9a49c6c9611424ecb90c71822a44a96111618c998c520257824c879470d62b44188f14e394b692d17e27c9197247c3487d08b1563944b92f1122b44c8b518e53c80ab250457a5217e04389529e2e4b995924c629272041023a86730430425649902424b692748c1d44d0c112b1564a85d12b1e4628879522e42696d24e309391352b4b30bf1a42051f08b2b2256408949592e62b4b308d3642349b2da49ca7a0227e47c608b1a5e4cca9a762bccd07316619a3494129e49cb08831722560cd27c478871064e4568a0a321d4584790b953c4f495a02264b312b4ec2e51f364314af0b32843349b2422fca50ac9b21b44a88d0ea21c9187b0b62fc548a1182588a78892be1264789aa3e2bc508578da4041ec9f08111a4a84f86912c254938612b24d4408971422ac9b09f1429d96510255c4a8c116a1424c8508626041784f1875fc2354d13a56413ebf926282a79361029687f07e142268a097f2761a52b17f3642fe4994b1ac2769aa3e1264586f0870ac89fa8224ca58aca3e51c5954d2aa2d42a82f20c7f1396bc0783e91f07c3783e87311c47c4c8a613c4d9562fe4fca791f54c24c20c9b20254c3795e6383049314f2fe26c9a97927e63c4ac9926657c24caf0f613686a821262349ca02123504929192564d4ab15a6684c8808692aa4acab272304908af3145549c8c52e425424c8111e2748c9531520f42c90113e2b4969390ea22cb28c52c42026687313620c548b92420fcb089f162284a5054a822944e89918a57c9f87b2aa2b44685692b4042049f09f4b45c8a0ac20fe90825cb92c44843654126a6084d4a7a822c44f8a5141304a12cd13))
(br 88
(k 0 0 0x0)
(br 95
(k 7 21 0x25216621e4991a30c7284999a2e45a8a91122529681162344e90f58c939094ac584b336454ab21f42192d2123342793f24a26c938c316a4c91f35c35d2102ccd722a314b68b519a55c8792926a49c95a6680847c7f2944b923)
(br 148
(k 8 29 0x1424692b27e27e278831822664d896ac612a478930f609323549196598a71124e49e92d2a62b2264d92da2da334690b349c80a1e47c126a49192d64ac92a5e10f49ce509d081304a689514a574728d91321a44495353c2745387b2022945095924e5a89f059859a4a4544a8e513254caca1e4842f91f03056530e51c568951322252b23e668aca7e2a69384992727c09e58c8b504284b512720c196b29414cc5bc998c14bd4b1491810562545684a893234a687327a4e4594cd26695860933504284a515f564b693f24e4b44f8fe11613a658932be23c8f92b2ac292a083b87d11222c5c93512a9591516d484ac8a0a021fc4994f0da27c6095e6b852c3290711e4ad3316a26c4f8ad127284a989914a404584c712b39452d1f19655c32d3f2da31411e4592b19616c5987f29e29693887364668af12e618bd8cd0c348523)
(br 107
(br 137
(k 9 38 0x31655a3e4ec6684325a184b08c11322cc478404ab272484359592f657c2195e49ca085d45a86f0ea1649da8222cac8ad11e2544ecaf83b939155234ab2d61e42c95911649c31ae61414fc9aa765788f12a6050101ccaf0b2a088f2d656456aca13a408c12420c12bd3708b2cc40446935284968224af20c21a4e49ba9a204969591824851f17299823c9986f1332bc4cc670ea1844dc7332c93b061012bc1a457a7e2bac38559424ac4fd2124a23e9697b24ead81614048c95b2d2494af0af484668b910215e5042788121246466925234ab18213a508508c22663a88fa5a13a3d927256b184098621a2747f10116513210d1fd4127226a2a52f276141234af12b116608558af13a4a8c34cc9292603d22c9083fa82184968a116a13c494731824d493a96055033274928b90de558b519a12c958558d654c908430c61b44f87b03349c47c8318224c13c990c21d45854b10230d4713326a13f4e49a857ac21e4a51420af4d48c89d2721025282f0be21c8f86b28e28418480881063d8b25e565732fe59c658810c24aca989e3b9092ac4e47b16528241855820c8b234424990f62e43688490233822d351544cc7509795b2c2304568a12f627440875504a988f1cc4e50d0a94b41429fa4a0e6598658af49c23cc301248b2cc7f05792f2fa2ad412a64981fc618c8926459371422645586191e49c3989f8be51c9991f52cd9)
(br 101
(k 8 26 0x999161a46184fc731060f4929350ca2de1ca9986525657c378cd12623c4f952116449475043c85508f89d9165484ea4e1ca3487909d2bc4d426654c7d4eca487929e8085653328e4f45389311260445aaa0ca2243087924e5543384592629ccd12726a508508aa2a69291a45422c93a7e1dc4d8871064ad412a657c4988f0f61a43789f23e0d95048d22a224668ea24e504950a12d45649e90143c4f42823b85049d2ac4688f4cc3654b04dd534fcaf8af09d43c479162a68f82ac338810f243cd920c266a08ea53c0a6998d929e4948690f49c364a10152c193b50533336152b28a6aa62a68f84cd5348408a999562668794f40411e458b2a1e3344a94e0a61530be5483d0f24948108321e808750ce5bca388695e08653840a3e2aca78460d954c8688705e51c3d9370864f43a8a719349c6314b29e43d2b0a102756516523466902254248652722842187514e4350f2cc4cc9f92730ca5)
(k 9 30 0x6b30c2822756f2a6939b21848a81fd273048f94711204793d2aa504a4ab60cc8b1150fe11e6ca9623e33823af603eb588f8c14ac202619151013644097b25e0feb58ee0d922c6f06f4dd33027ca515a274d911251c3489523e3d84c8958a913a1ecd94b41ec1fc9d12a2944c97d11254c30d330765081b2a095b26a9381fc813025cc8c93701bca108a5641b8775bc2847f22a0d84b0c6255331864b48f88f16c30456d0122a0de47c6088f364508528b620ebd8a992f5ac8301dc7f2cc8a91f1153644d4618e62845ad092f69f88a8186a59b23043092124e186808a722c4489793a11c3787b2564dd3b0999b201146b22c4394f06b1dc509021ec929530861d42747f24e4349c94a29c10252a023348a8611824b50f00acc10ca204908a10322a54d13e0fe0fe2c6b092d1b26b49d92f21a99a6a04d45b2cc669022744183333e166af82b0d23949684b1323f83f2f69994f13e54c9da8223c23e458e649805093a99a9a599152421442186b0c22b41cd410d21e44c8a516a23ca38cd04590f4cc6689916a5943388f404448a726c5783347326a4544a89327603c04995e9c9250d656c2bea093213d6327a51c4cc6c8610aa58d091664543a8814ac12d0b6959504d92cc9aa6651c3588914e4549d87b1bc2c64cc2196d11a21c409591066c89d0ea51c908a725e52825e579424251f04ea5e424c7963302584909352be4ec52a9623c62d3f1412d4ab)))
(k 7 27 0x2764b43095d08130d0911666c4d8c50f609b424ab0a14fca7897a762de919792b62c644d2d0e52bd410e546430c8d099434909390ae92d4ad3d04ac932651f0a7a26a582853f2d25749596f25a5244693d27652c5c8cd2b29a815930d3b4d515)))))))))
(br 117
(br 88
(br 119
(k 8 28 0x12b5744a53330e2b4aa96912950420c3925e1225553b0af1742d81fc8f24c53d4708f48c34c811732462662d56f23e5a4610ae8aea769e91f2ac5bcae9732ae5a44892f24653d531294641d4a113558c2aa0829a94d4ccb295b15d19c604752a63949185329e47cac872a5286841c94a66126958a715a2445094f2a623e558b0a760a62668c90725653ca3ac62aa3942353519f47ca791943539024d55434a992313923cad92f1532d48f93d1021025685695615a9584593d25656ca79552a6204948ea09353c9e96f2664bca39530ea4acaa9228a822d1f2aa5cc0fc8f15613453853a76284b911f1ca23e12a9491926a54cab982122368244692a617c4a92f34c464b5142a585093d23216c8a9290fe2d527)
(k 9 30 0x8d4e41e9671164cc968a122a69cac81e82daa6454cb0be8695725e19caa86042e8912e62495322a24c55c5708332d2b11f092a78418910533943391e2beb48504a396922a9589329e23c96a3607290647a7a0b28189e95614f2e4559532361b486895252204528532de16c8a84195e256254b790d23226652d5916920423c9c9ca25694a3e25614a63cbca9ead815481284565550830fe53c326418a6a3817c4a46d47c468a516a2448c9031164992e2b43044b88711e14a9e88313256c3044115a19c3e86d0d24ec50855a062e40b6728b792a4884785f27eb0834d3d29e23c9682993d2d21fc489ca142b08b487f21c24c608d32b45358f1290fe2e448ac645459d412042444793f46c0a67287b27640c4193d2bc23c5caaa08f2442d9552366589d828e9693b126298670751ec4ed7f14146cd393f53c14ca119659c9991f4342b64cc25ab193947c4992727a48a325388182ac81a6a2b44384d10258c4b52b22c1c84a8991b44d4d308b2842be20c3390e4bcaa94f0ba2348186d15a4984a847a6a5a84cca9a7240c8d96f126234a50b512aa3824c8b11f2049a8671395b4ac9552062722524e44f23ea788f88323c1a42c95911a5a4a991b2061544792a25a4ad2f25c53cb084d312604bf8a988f564204a6ae24ac0ba96aaa31e8c8969555e456496ac623ea384b94a24c9104394d2042f9632661a62449511f4ec1a63496927a23433a7e1724fc559192824ed0308108157c4b91e10d25c3f093097204a129c20cb48b4a2a4b48c9592724a41062491a0b4a8e8d9290bc51c3d09754c58c9799130e4b48c9590924893d08d15925c9e91e19520c4b94a24c5cc2d04a922558468ce11e8195e838142959570ce40c9712d4bc4d5292da56453d0d1354e45548f09692e4d4869220914f49c8814fc5cca512b2728c88c84aa56458a7ac62b4b3))
(br 98
(k 8 23 0x1ca125244969410929723343087926647c8112546cc292b084a8283840a2a12e8c9324e4395210005252464249920e484b091927a121494998652c2594818bea325545a9ca47c5c9392ac4a81225ca5a664729552562d4be93927a484b084caa6a68af0279021fc97939166334458711253bc248750ca2721962c67791f1491dc9092708125c819221165c91e116a089c88b2ac5bc40caf92212ea984108f144a38590f257812e408ee504b7a562821022e44792f2be254971161e448a365282085288b1c4a4849a4214a4b86d0850f25fc478970da538538a508519c1886d1263bc928cd11e22c8103ca8e1c4990ea5f4b294d08a0b41e8192725642486d15e538690f21c4e50cb0e22ac29ce50cb4e48c961106106394af2541021e4388492c258ca54ac0f2958af08508a9c9660e22bcb504b94e494a491f1061145288b20e4ac388b305990a0948388f07a25c0c9322d4289392e529)
(br 83
(br 148
(k 8 24 0x7720e1f5653047527c41c1511a1fc27cb908393e2286092a0ea309270ca92a66860925154578971592142bc66a2a0b927c5912313e172408cd26420c9391b0fe14c208770792bc4b93d2945ec91824269a3648c929631dea78831a71fc9f8a7a3e32c142a78ef2664546595e14a86892852ca122a3394d11a6386393e0a51d4578972540b620850b2a454455070b220e9a88f8c26689a89f14213e6684aab20ea1fc7d30a26a3383e97217293982a383d892935126b186994a2e2b28b1aae0a131c610b320ea0869a4632c47c9725a14a57834d734cd3909f4640da1d48c94d10e3bc8f8d312e06625c8f8ab2143b8c093210481040840a824f46990a1642d83c8ee1a63f8931720ea4b8af2941028f8cb0f216c5587f27234c4289715e465250a52b24a8608a54cc4951b079234e5)
(br 48
(k 7 23 0x3e8ad51c84921232102999392aa121234408d218e4c8399421324d50d0a49a65957d0c11e451c9710911a05e5690a2122844ca9a26629e72899244122305353226044290d1428f83aa2a28e4e43988f09911a9988518e4348f8972323949504698e264228870fa3bc428b312a164524c12d21e45084a8ef27a2b43b8852ca264912324348a99a1631235848f92d27e594174c1322242729794d4aa93910a284b9)
(k 9 31 0x8d0c711e2bcb38908819829e9491329a860aca568569ca49431c6098124a5951f0c745486890ac2174a6821c28e419594f4350b20441484d11e2b28f8450ac98223c228a391f232638a3a12634ad0753941b5331634541d49916115a5248c98d0824248a8f2234810fa25c18206920646c9f95d166638c107f2353d07901553d2ba4098e1a44d0fa18e36872869867115a108149c11a69a2a126398418820e52048d92d166134b295525c9c84baf29a88a9325c827ab29021545c90a1824a827a2acaa86719616c3b87f2c647ca397d0fa6083aa369a83a98e4948a85d10a1411d441132434cd08a99a4647289087916634c8d87727e156369570ee5648387524e32c7291b4f4a78524ac90725a47cdb99b1d4aa85923c174b92fa6090d0e50fa2688fac607514c1108f4544c81d4ab24e24e8683a8ee46c9299a1569ca6a2c65342487f2fa47cb392519a434658991ca4648d04d1152e48508694f2e63a92a13246c3986d25a5241155cc9fa6a47c9193d2964b4848b9a422348119a5f44a939232214ad2444845e48513228e868338d22822ea46ca693f0be3bd47266266868791823a8a793d4944849ea7221a488950398ea8f9152842f28f87f15e1e45085053526646c5797f24e27d4929e15e2645091e2424e5610e52ca5c82ad471ca27c2bd3f17248c9c96142419a1644fa8e0a63a88f17256c57a4a23e2de839270ee0ee8d94f2441715351f161595191651231561fc2ac730ea4fc928728292724949d8b315a16433909106479222ca5c84ec910fe3c84088f0ea11e7292525c2e4d30912bc13e4899a0f229a478699722bca11231ca8d9191491ca34c668b315aa0a7a1a639416c52c108832463b9072822b28c8ea09457820c5795b0d22044b87329a24459aca50961434a5)))
(br 73
(k 9 28 0x4f93d1829a9212f22144eca50cd23c12e5294216527d07125634294b298129abe85081c94a8688696a21a12a528912bc43820448972284990a4919264610910a52847788715a2046092111a3a81de5aa822b45784798228416a478cd142528b2a5615e8d8469720668b53bc8f1164ac2d8e632c15e1662f9322345294725c23c428971963045090719a4082d4b910d12e54ca5206254244508ea2b419c7f0b90f24084ba5e46c12a918470fe478c112b2cc658ee9982b4348790ea32c8392112e26421d1b09912e1e425c7f13e5649c9721024784695e11b244b54d42cd810a22851503a90614c4a88f22a2d44c8a12822cc6698e0b531c0ea5092127c1d427cb50fa6088716a6393313e1f42b8450ca1c49a84f8f24188f9161fc2d43388d0ea4b84f8b211e3688503a8fa564a792a09a93e194429724085a99a18e5044b9322c246c3b94b10621c25d872c625e4a8b51953044781344688c92a2d4cd2825842c8a10e25b4304b927c27c63a5a2564c96614227c4a88d159304cb08f13223427c810ea728458a13bc069574c12721c49095e13e2564b8698be92e1942a8e2106479590ef494668b512f20e1d419c9f0d632c7788f166508478711421dc27cb510646c698a224212e3888519a2cc4791b1fc22c1e52510a23caf29529)
(k 9 40 0x86a12394ad8650a634c9296325e1f43c86b0724fca392b10627c4589088b2b227cb90ac8e24bc5c965116128409565287799a3f8ac95a31c3083a98221c5aa3e0ad3bc3341ca4b84b9722b4438d308322c1a45c98e1563084b92a12e66848a1a3f84e47f1ca1945c8616451f08f1ac2952b1032cc2942948f172388b508b28e524868cd14964cc113d2924349588f8fe21a338c125a51c9f19155c2051b0b532d3514201c44194a51c9f88b11a8f852a421846087b23656c5585f19a254438fe10a598b52ae28e5088a91e0a51024847f1663044a9571427785ca5a32d29014a47a420e25587b28e0ac2985912a1e48a8c747c8d8c12bc04b2d4564ad5c44288d2c655450855a8e838948604b490926652c8a95947c4a84092b2321c4948eab8907029e3bc4b92b524488412aab88b523e49494a2a6685c8a218448ca113524ac894d15e0999221e49fae23344a88b15a106244ef294990850a7a924a457a6ab0941)))))
(br 119
(br 105
(br 148
(k 8 22 0x6693eb883fa8e14b28e56953162608ab915286b684fa4212647ca98af25a504308850f22e450a72286cd8409211621721dd795c492817b1a1c4c989c8f6a58af08b2fa498484ad48c272a1a8e25a284b28af292a9a9e27222c2bc3a99a35822d732ae574968564a715a48458a962bca991f39412f22a22c5c8d24b450a9654cb69ae07f24c5651915e334508acace16729aaca92435330ad0ad27a1dd7129a21c55d4722a15a51d4912d5ec728539ae134508612a62145795605957d24ca095f32e4d41c54b0c55bc9191528ea790726621d2b)
(k 9 28 0x870fe5884f09b2966041594e27c5287309994e9686290a284be91f19a1628a90226448c0ac2bd1f292ab9430429326282bcb107531507051d57286c58d714329c91921332d388f89b13e1dc579232562151501720ea98ab88110a424628d71162bc8aa7a122116628af0d74547b0a701ecb162d1f15e4f4429150653147f0b112229c5783d8fe29226a8a9824688f915122214594c50a72857d26a58cb10e635ca994b3025b48995924615e508851024248c862a5a13550d1513d2c6cb853a42b08ac96511f29c2693b1424f4428b14bc1821fc5796213e3151f0774f44a8a10918fe538731aea681fca71ae24447c8515e10a9e953294ab07f1222143c85085794a5549193925a484d59352821ecbd8a71cc2c48b13b2925e4aa94f2864944589b2f648c909392824d4a38a75f422cc524c0c27293929220413647cab83b95611443849a76588812969a8308991a45a84984c8204ad47cb1159605150ab08729cc106d1323884cafa01549310e3b9134d48f8d70da1c41e8a71225088f9330612c42353916aa681c47d1562044556116a1e4be94931428422cb12945949ea12099a2a47c9da6a1844eca5a7a315210628913624f4994b44f4852e429ca69350f6172458b50932bc5f8539ae4bca184e4b147cbe8aa96313e3948ca4613b2c5590589365fc7f0b16342345891f5e464c3f8bf13e50c47ca752c26647ca4858ab29a95324a5546b8af45430414c328851822851f2ac29c204508a71228f8bfade1424d866472ac6464489625a45594a0672e62bca58bf4cc10a728f653cb48b1a3264c3957f20e14c294d711514a978911b30ce9c97d24a2e6ac92d5ed0d))
(br 87
(k 8 28 0x9104185b284908c129c29d8d2f20f604853b29ca520c2b8730661424c84997e0cd24c5b4cc4cc9089144c4347f09322c304ab13312ab99072de498a712a29533029906479912ae21aa094f13911e8c8b0ad212a729534ec5cc4191630e4d493a860e516c5711357c2b2869192d261caf9472ae8f8aa93320e4655b1332fc09c91a284d391911e22d6320cab9532f6394ab0b893320c729392861b4a7a7a5888688695b029ac65594f0ce588a72de0b14cc7b2a68a8478670da1642265292215c428650f2628ab87f18a51c2c57b0b157c5f9071430e68a9271264cd2b15909a89322d3913219cb795b1592b4728a106345894abd8a695b51c9694922a27c9aa4e17e5ecb28a728e16d4f1574ad29)
(k 9 28 0xac8b10964d44d4919821ac3982d515434a08be9233142c48f9ca21a52891ac24f43044d5152822645292d10a284358c5204454cd062922434b927a1d41ad6f1364d44ac93099184b507f4e43b91f122868932562b44e4b927a464b10ac92252c3a8830b523c598e616a23d210932562b4a105c8a524cd7049a1a5f8ac94e21222cac9411624088698127a554c88510c25b44e4b12428a80932950d5048a8a118a428588ad2345cc868868ad29c4349109147cc38489160f29c8aca2a57c244bf11a3149599a0ab9625a86d15a2fc3287b22a214116869261625c94914e14a3c8528b1284968528b11a4468398912056102d4338ea454b083f962126728850cd59419cb3135174a38599022350d1ae2846295915a2d83f820c45a6a55491a2a1cc8c858a1a23e899092762cc969411421620fe52c1a53b4d45085b29cc14cc12227672926a98958c504d94b304a39ab23250c528c52f624c9ca66284cc9532462b250ce506b9828f87290a0a122d6d4a423c27658ac24acad85887709a2545c86511a1d44ec5885888b1dc8f03d94e52ca68e66084ecc15f42464798a07329c3f97d2b622c628b511e728588b6028eb08ce394ae9252b24e4b12929d9b52fa634bc87322a0d23f98143411e21aa39625f4958b91825084548694312a394c12462942da5228e3142453d1169680bda5216ca713eab88b2de44c9592311e4ec3890d122624e5214434296a4a522944c87113b504314650c52044a48514f2849599a54d27)))
(br 129
(br 154
(br 141
(k 5 18 0x27e4946094b246594a722a22a2fcd7322292b889eb2a292498a396241c28e83847a929d86ca8220ebb921)
(br 99
(k 8 26 0x1360c153ca70a59ae26ca10d71ac29d070d94e44b91e21c4b93928e57c9789f0e21ac3d89b2b23647514f1ae3f835ca394e364950ad98257c4387f11e12c359590f68085c87d0fe564808349b24c89d9562bc5542f87f15e4e4b30d91824eca58af44c3046b90727a8f83487112a50435c7d0358fa52c558b327a2541d4b797d2c253c9b4042648f93e22ab483aa4e23e565391725a8a795b296504e08ab20e35ccc88d23e22aa395514b4f449c2024da9e41c55893a2635c48d1f2aa5a4a5b2a23e5c8d4a76031a7a4043da9e0b6938a5ac62c6a48ab23e5388f8791424f49d8811ae5bccc9152925a4992b4454c38811755046c8ab2b24945a8b32262bc56d1f2aa1e4cd)
(br 92
(k 8 23 0x8aab635ca794b11629e698b30e22849d92120e27c34a7a28ea48a4afa44c17e6989747c09b29d151ca5a4b885d07255423453853a7628445a7a49489817c8d47c4ecab2f26086088394e4e45287f08b35c5fa6623e4ec29c8f88b35c47c9f05344c1cc4f8d7272598b09632925e45988712e204a113d12e589250b9ab247c9c94953c11a458389561a43097e14251cab89125e27c102b19a92fe49c899662b23493b30a4e45ccb123e2fda136434c564b113e64458cac9992de1c45087b2b68f87292e454999320711422ad1f2fa1849c8c12c2454b5)
(br 85
(k 8 29 0x5649c9012d2504ae955058ab2839491362cd7324a25eaf97f62c15e9999613e9188f97313e4f4839551969f8c98cb29c5fcb7aae20e55d7b0a10a74954b13d09fa0e14eb9a661fc29c3a8953644e4af8e52aa21c4fa262b42c4a15842bc438b793e52c4ba8e2722bcb28b12965fcb78e515a2f28088fa9251c4d9552c2b1841d73083a728f8b093e2e6524cb15a51d1508fa262964e49087b12155c655550a132c1fcaf166b982bd6349444d611754542e6a3a0e5257d0ca9610d2c593d15e494be89f2aa13d584e515a5f85fccb28266c9997704f93f2ae594a08c15642086c8ee5dc9990762c2849ea3e5f447cad2aa2bca391333432e839772c652c99853aaa4fc66880afa2944e54922a4946c8b31615bd3b)
(k 9 28 0x52cac8a50ad93d242b992706598233472a9e29e568b1b365383d8a52d4598b9a26196578acb0e15e0ee4f4cb1ca2b63d9472e63348a9251b202cb1abe09e24266a4605315a1eca733644cc396915b57d1f06b086294398e516a4f86b94929e3763da7618249456d4b2fe1945a8b32be61c8f9130ee2386683b8f62bd070cd29e13d6ecd72e61fc4f8b31ca4d8408d705891eca89f2ae1625f8a6aee5546f4a729e454b18408ad15e2fc5aa920a723c24af611e2c47d0791025549199b0ee2cc53847936162b99db1ae364154c1404454304568ea328244162ada02304dd97b12a27ca791e35c48c6994e0b14f4408952c6182a48d4a9e27d1527210123cd90b508f2c5130b5195590c103aab62bc3d89711a2fe9c99b23c7315b1013164f48a89f14f5ecac88114e47861cb51ec23cd7040962cd880aee8388394f14f2b644cbe8d9404728899a620e6b93915e9d8d353cb990722a15c3987d11a2548985b1ae107304b12be1ac3047b0ad1fc3048b04f9824b84595e2fc25c5785b0d626c699421232c4d908f1945a8d20d89223a88b1ae26ccd94716a234578454c16544fca39412d21b4cd962394be977272554365131551622d4731151f4122588bf1ae27caa9156a432a2bc58a4e14c209393161f4bb91316a454a106085fab22048f2465046c84794e5f4ed89f1ae5cd0132d61)))))
(br 88
(k 9 33 0x2b62cca3849897b1e2fc5789529a5fca395d53c405070534813952723e102604a393b1565fcb0a5a10125cb790744c3949d88125e4b4182a0a8e3148fac605924c9116111f28e489752664949ea321ca254ad22a0b515653d4d24a6f4ae96d2c29c89e851c6c9332b622c9d96315ea0853ade7290723227a59d3913d57454d1f06c91e899252945c8528970a7a825ccaea0254c3e8b92ee202b693312268454d1922a1169c89ca4a58412672a261029d869d3d23e27e9da8e27e16a9d94f27a5bc8d9692c21d4968ad182454a0a0e1134e49d8ab0e54b48a852a322728084b916584394932bd651692464cc2d48da4641cb69c530a594af9a72e64bd4f2c24cc46ce518a32c59a7a25eae89129a4fc29a4887f2822b457a3229e5c820291a824bc48d3d2fc504970cca328f9130728bf1565ccaf9532322953d13d4fc5751f49413b17e808970d252ccd9872e657c558912c29ea2a29e052a9e44d531966f48f08b2e4c089eada28e9d8a9a2a2ce44d3313d2968f8838d92a6918b187294e44c4b9569cae22c215323c49c8129e5749995f4f453d072d227a11ea98b329e254659474b4a5896a2625a4e417eb09caa084b48153458448c8b45464d2f1072c68f8305472e2164ba9b12ba5a5190931022bc1225f8710ea47a4a047a464e49e8af1b2b08d316a9d859c47a7a14f0ccaf08f15e8394b1074549791323e11a92848aa6b78a993d22a4ec2bd692961d49189b16625e304479071b25381c92e22aae89ca8220e32ca08d92ce5fc899632ea254a690228e58d2d09b49425a51c4092544c1743fa7a48ce503fa8e8c84949e87314e26c489ca5f9560a710e56c9f8bf4f40910bd3d5e42fd63139454455070a720e229330e22ce56d470a52cc39492a261b225d1f2e559)
(br 82
(k 9 31 0x15e9c8d917e6649f84cd071669e89c94e2025684ccab93b62cc089b2462fca09ca58ca3841d0127a5a4a48bf1011dc4c8711022b51f17329661cbf95b2be2966ba6634c3885b3022cc4f8a5a469e8668d727e8397712358c4054f22613e3946ba3eb783952349c2e25598a23e2bc5394118a8c85388b0b22042acd927227c23cc52b69285087f1231c4930488404cd18a204839990af5f4ab16aa68ad13e25c3c8d312635c2bc6994e9084049cabe1c42848525e13e3c86c9221cc25d071190ee17cb387b26656c4da462025049793333405ea0a4a1ca1021dc8993e22c4d93316c23c8389f0f25a84f44b9b229ab197d1ca4bcb2a3e34c27a458970aa51c698792721c48098a0729964b9561ca5044d92f12e1229c9071324649287923e2149f8d32fc0e639480a3e53c3d95b08b41c9d85313644c6b92611f202ca9a532e60cbc96f24a5d43c8ad27256ca393310a35c4b8399012d52109098a27c508bf2bd5306c9331ae47c102b4aca1e4289792922e2459392a62853d0a124c628a3b2a5f4565253222d49097204ec539632f2808d927ea0a9e0af505071662025697f12359c53c29c93a7a6b829d4156c29ea595b30a5c44d87117e2d52510124434c6ba422ca5c490aba3151b)
(k 9 37 0x5091e25451c66449499ade5a49394d0c5901155244ab1662bc23cb50a71ec2cd5b15768447d692769e829d3d2aa52c8a84899a398a7b22ac855a5a4642b21c4b51b24ed9918a2d43d87712a1f4244cd10a25c729132324b49d95622a3986105a2bd531262b44b4a126460840499aaa49c9793b08a2548f98f4844b451d196d448c29ca11b256449027a0c92f24e47c9905a154668690fa255011b218406b1152d4a68b3264a392315e27a6292d232ac87f126254669222b4608ca03153d22a35c5996a394912d25c813b1a6928b315e5355922a4fcd0922404308a11212024bca486510a394b291524a468b95f43148c85c49984d1b25342ad15264a99010ea122628559664655912a14d41c4a8932fa6684aa4225a508c115a4082e25752f246484a596d4f492879172304b18d709924a939190a14b45698e2022429eac23529c91b03484f92a19c9f99a2b451c808b315a1fc5f9391ae2a96136a11b53cb386b13621c3f95928e102669131ae2fcd301b2a795b29c365070a727c4389b2849c91922629a808899565642ea1048991a464cd03499a3f88092f29e4848c9130ce35c9c92d2ccc70408c719a568d9594404970a112a578468ad1942c8ba8cd1c411929cc391a4fc458d30ad5b4ac89715e32a508710fa4e4850af0a73345f8d712e9986b8d949427a508cd232554ac8af24a24a58c599b261ca993312a2b28086c8ca4c8538af0ab3021f4d49191362bc990e21d4e511b1564945995f25e26c24e0aaa795325e9e8ab00a064af93f22652492959554128d902b94e26c458972ea4fc4947d2be4cc918930e25f4a98693942ac6506927c35c728052be5e4978192aa27c950d92845784a95a334c11332d541))))
(br 88
(k 8 27 0x2662bc9f8771021145699730621c2d89b0d62669792318a51c52d1f0771a9326464508751592661ac5f2544b49b1162b4919560a39014a413d6f0c28d88b48c8a896a725cd4f11b4fc48d3508b1ac25ca39352460fc7b14347c22c2524597b14e2e4a3a465f92f0a712d22d33135236578ab25c4c85792a1ac5688310e64c3689c9b205f47ccb86b22c5549992626c5852d0aba6624c6c8af30264ca711f48c26c45ac610d1721b4249163643189b18a294579332fc0bc4395525e47c55a2aac84e44b9562e4a392f07e8982ae454a1961266364968b92fd6310219c5785794a1dc58c40ade4f44cd3512e51d2b41c2ac4d8fe6985a4338c50aa395390ae2444c8a50da32c279152961cc5c91b4ec9388f)
(br 98
(k 7 22 0xf23b829d07106409012420f24a853a9a698a511b2440ee8396a13672826d071724584ca961fc214265132125245c94f126236264a7122205071725e43892119a404a594907e46c2d877294564e516a4b8b324e0254a7a8e25c42a5224cac8650ba15c3d93d1ca4ecd32bc5f88f)
(br 107
(br 108
(br 82
(k 8 27 0xfea693f4e4428a1226266d59832b653c9297d0fe4d48f08363c13c451662660aca96a689e9484a48116c1021242ea96264488951661dc8386707615c9c8a12c62391608f20c29e2d8fe4aca9a4e020c6749c8f2a64a4a592b5bc394a08810f653c2289f8288b290a3f96617910a4187b13c53c998b30fe4592f08323d1b11b04288f092a591615f19c470792be5e49fa4a0620ce4090610a9c88d8a25c8488b08fe2828d88b2a6808a683da3e58c0382b06711e46c32642a6656d3f0320e4a386b14e0f42f92f2de55807552c3f8952de278a704a429ac24f54d1e41f54104f19c81129116508c790a0bc3283f8b65e420445956296215630ab4e42ac4192216f13c42a3610a0c89491b0acd3)
(k 9 29 0x2521b41264d4234a7654b698e41c3b8aa0aaa38792fa5943949903216526472a120aa4587f14b19621c4aa6a2cc4092d15b4a48d82a94e41c8cb2a1022345385d6040c89f1165f4b29820c111a1263a8790ce1fc4589f4a47d05a4b08aa4fc9685127a574a4899302508b087f0fa2cc609495344a5651495f48c9390754244d5011045c429c2c8710ee1f43288f12a494459531426082ac2ad614d49295321a4248c8ea2a6498510ab0939663a8653021fc8d92d24a4c92221409e92226a8083b8ca5592d10e4c86d0ea24c2ad0d12d1c465813cab22a21c3f88503247829cd31164e49387f11e654be97518ea68558912340ca2049911a4a8b29350be4fc4589f0fe5984ecb35842347d0b31322ad2956403a8086510a1fc968a10978ea0750731dd2f2a641c2cd2b11e4c8be8a122c9687f24e6550924a24a2a8c08554a40b326453a124a4be92a2324ac4588f2a64ec9393d2524947285d14260821c811423e8304952fa2648d02090a254252309420b6b689f51c49c53d4b4d434c6393f20e53c4981a84d29c9385391e132a985b0849564584c9092542056108f1fc2ac8d0faaca8208a0f431c3a9290e253c4f91b0e634ca38270fe4c89289111e20c208da26a2a8929262c28a8a090a0458eeac9bd20e53c8d894b5221c4f90930249c1392d28e24c3692a1e43e84043b92b3024f49482d04e144309470fe4c91a34831c3592b0f62ac9988b14b5242451b09f14293850a2a0a10a622c550a72442481907b4ac46c4595627e4f817b8209427cc10148aa2ac7710e1c427c938a71141c4652353525a4943c87d1a108f0e29a89588a5949697d28e1029295910e04552c9989f29ca68509660e25583e9ca08119c8d92f29e1fc939470da3043c8ca948852e41224c92924e46c3f80d6a59169a961202116499470b634cbf))
(br 128
(k 8 26 0x3a9561e43683c8d60e611e338ab1a64a43e8790c221d4b1a629497847a4e5943c92908b32c398ea23e14a2d93e0731d4a10ab51c14a3388b12234c2d83ba5e8d96a2521ca5594708f2443286d1a432c4886b20409e96a948ea0a132a575434d423d13135534ac86b31c1cc63852a3622c27d5f196204b308b0ea3943c86521226c4f94d0d6204ac8a51222cc950349325f84a450d350fa2545294227a4a49a9321ac3d9272762446596108226c998e529c1221843991f2ca21c4f95b2861ec4a9132b216c389350725a8fe1222945f8b30d646834d4b24c18e52ca12662543f89994e1944d8b308d0ea142ca8b316a948a397d54c27c53ab224e9d83fa1a46cc1)
(br 90
(k 6 30 0x22c29210e508c2304868b315622c478cb09f02a48850a762c290a6a2fa8f9551615a4c096d0a4982aca2a1e47510a09c4a4a529a1163889508b07e4c941)
(br 83
(k 9 31 0x8104193b1d4af881156a193f2122864d4672848c87b136069204ad11e09da9e6089d95a4249525a0da0849350fa255432ac259421149913b2e4c706911911e39a6614f2044389b23e27c2d89532c0c14a54b2764b431d3513627e4385990613d15a4084729e4b4439722ac52c9946c11b26c471064b44f87d12a2649991f1fc18247c8d93b0ce4092d1327282b4c723e4b4659332ea5545343e9ca5942e93b1e42766089b15624c23ccb0b6284910154a10fa4b44991531c8f87910616c3f8b91224281a4185493021b44988509e8ce23c428832844a51f0e5464c712232c9991a0f649c6582153d46ca50c71434549794d2fa18e4556f27e58c20533040956454b909a94239840849a864cd470ab292564a69812721e4428c129e464529a73265bc418558b64cc3fa3e23e2e50d0c9915126a1a52352358564850b924c8a86112f244a385c44515a1851f0a51722049a9414842e49aa5a0d20d24d91928e4f4c991f05649448982242294aa9250fa1e49988522a14a1789e92f0fa20c99a6a2523689528e50897a76a5853c304a10e69493324a29253cca9692125dca59154bcd583f0874ec4f48507f4b44fd3546cd3)
(k 9 29 0x9f01a5a92844ec4793d2be58595081524c09650fa2541829dab21666583993e1823f8ea0fe3c84f9352e44588d92215a35885045a665c921276154a79390d252cbe8750810d311626c9598221c1a5212da525292b422a569221a64c8a7a9a09495a6095b4bc4544a85706989f1a49c96d0368e64689529e9482f902264a121a1424788502e54b1154acc111e62c5dd7b073564a387f2762644d91310a6381fc958b294950cc125a32c0fe4cc96925304898458be53cb793b1969a94d27229a5089910a27cb324c0c1116348552121f4c08c20645992f023c6910e5692527a53c7307f26c3286993211ea990d0ca9826393908b2144fa821ca2445c885136264bf09f2b64ccb196d11e2543b8cb2b222ca389127655825e3c9a62443b83c93e23c34c8b29415a0f663a6a59428461129254299593226044a4710ba2344949a83a839a4a2ba9a91924c56d3f1434548993b3041269a8750ca4e54d034c932b4e51960e62b53309095a1d46b10a09f2e422cad10e20c4a9220949a63985f0fe22c4d49495a21c508951062144f8752642644f97e07b09f12122c2d88508b395432265fcad8fe5bca9845a660fe488a12945244888b2ad1f)))))
(br 101
(k 0 0 0x0)
(br 95
(k 4 9 0x404869412c2424a689496a2648d8a5)
(k 9 32 0xa704a92320c9fa524e5632da53c6684aa9a14e5c8651411265789195612b10648caf88f29e46c4d8974a4b522a3425c4959611823349095f2de56ca092327a46d350d9182ac827648c9796f10a46c2c959135304a74f44a8b5256aa84a94f2721744b88f0f64244d94107526a424b50d6252b694d14e2acac8d919a14e4ac8112914e3346c92b31e2ac57a3680894935101564b189c93548c4a57b1394b4204ac92325a47c45a7a0994a4a10814ec56491aa611b4d450cb8ab28a8694494acad10126a4e45c89c91a5ecab93f44c20251d1b284b986b1064e48f89125e4ccbd96d2c626cac94e22c9585395e2b229cd904a94e4ccac88b2564bc5598210a5c88096a23e8a8454b98af0a122a8d92353cb281eca123e5b5012562562c2499333364fcac849b16256579470b90ee4fc8a93625e53ac61825585384aa022d4cd4a424c47c8b0b95644e5230d61226691b2569a8284639b220c101284c730466846a1a2025a85090229e4d85588141c2ac57ac20d925cb944c09b10946ca725e2469992b0f622c428aca2a244454a115925645448a3e2bd0704549b156838c7107564bca8e29253c285130a71dcbc8ac91347cb193b4d409e2bc9187341c8a8a090a2844a51f27622c8d08315e4984d51f1fcad34c15e2049785f15647d070d626c4e44bc9129c204672964ec44d2b02829495e4aac608107251c289791222850727a568204a74347287288b1fca5019a53429a9d94255490a6a5b418253ab211a949532461826c82845aa9ab189d93522c2e52b226838578e20d90d94ec8992b12e5545aa0e10d412de52ca387f31c34cc3981102574b789129633434d4112e2d43988b2525244d47f1351ac252504ac97b28e6389112e1fc3b94b2762355704b9151ca2449daae52c9915e3650109489489b076494a10d663883916252158d913b4543999313b29c4888519a2cc5687f0ad2bcb797b2964982994a49c9f)))))))))))
(br 84
(k 0 0 0x0)
(br 100
(br 148
(br 119
(br 141
(br 85
(k 8 32 0xa517252c9088112e0fc5388b1424bc0af172b992b3264989293530aa98578e626c438a99ae4bc968a70af2fc214508ad14e638afa8612672a8a1ae5983888a0c4a093d0af6049090a17c4394325e2c44096f09e494574c10de52c22c3dcaf2ec538b78b62de6b8928931324e8274d710a3080894f4f724a5790714e398b30c70b62ece50af0932eca99431325ca7618e41ca195b2be15ca98bf1622e52316510a584ad98709d8f6ae89d8a2a4aa99ad13b4bc4b8528851195154113b0f75044b8572b6276b5923654574b107d67c20e4988515365497842a8a4fc4953b2462a6b0822ca52a64953d15d24a398b914210a28a1787f50c9685ac8b0f65e49796f1024951f5dc50411231450a82ae8a9a760a5505491621264ed6517347c24ca496629256c732c22ae2425254132654cb792d4f454c4ca462822c543604eb)
(br 145
(k 6 21 0x24ca70ae4994106d53c9287329623c9986b2ce13528a294cd29c2e47f2cc31c3e8894b424cad0e52742cc5ca4e314588438539265f82cd3b30429e5c93d0ae4649994124a23c608c516221ceb)
(br 147
(k 5 12 0x5047b3364bc7592d1420a14bc469612144ec7287923e524cc94a2baa98b08b32922042b98a2c29a943)
(br 151
(k 7 23 0x228b124c4cd3b27a47c4b8a124ccd8ad11a2749685530a12b242379721cc3345121427aa2b4a0ad24c650931d424c589ca14e6284d81c4a12a64f428a37aae214484e512e1262c9762748f94a1512821e4629664c81c496881162284668c709326cbb18214a538fa12d394504cd18226c5390e19a19a4989d0c22642ecb914e4b4bf11f0b327a54c43a8a294d70114469265c89d1420872cc4e8972946b8c10972c4eb)
(k 9 29 0x2eca723e50c928c111e234a09971433dc5c55308539453d0f11f31c29c29caf1ca16c8788509e1d4a989b29e1326296613d2ecbd95f2861bc668a718e54d070638af17243d571422a618e578a553c3d8c515a13b19a638af2cc2bc571532825c45c8a114a2b450467266a28514a515e282298b30af2748c9331322b4f71571662e44c93323c1662847b8a553c628ad61c3f82bc53c7d2ec728c715a3344e8751021724c8790bb1843992e2761842cca789095e6391a0b92ec6289d0ae2b44c86f12e57c528c741c14a5987b18e0c2b29251023147287328a539260429411ca4945287553c50887a8a20cc383dabe15c608c511a3dc3f96660c8704394b0c25989d35c2e44c96657c338469161cc3287d0b91142cc8f24c3d8830333142345714a47c44838809ea89122ca504932c210a908449422a262a760c515c4694125caf05715e4d87b9820c710a264478650e6498ab94a15c8f87b1822244d8de1fc4ec508a52742bc7b9ae7582bd6514116520e5d98711a62c4092602bae65944c98712e1bc50926638c115a1fc1eca709357c2bc871572be176538f72cc2a64994b21e5c8ce95331668cb38a716655cad92b27e52d7733617317143cab9212a2584ad99b1531bc930fe21c1ca49945464be8a729657d4f0b335d6b0bb9760932ec9e94311f3acb78e51431ee379254ec2ec5713b1846087f0bb25c1f48708b0fe1724b96615e5394b2c4574a892526625c61d8529e5bc514f720e584bf)))))
(br 131
(k 9 31 0x26d3b126126c396b26e50ca489d27e4e4a88f70fe25c4390f04984b4bea4e2c4c34ec2e496a8e0c153d210bb276565430939864f8bf12e24ec393710d57c438969511ee61caf8b926e5dcac93f2dd3513b1261ecc2973286232618af11a2e42ed271322b46513554c4ec9389ba3230d3b24e5d83d04923c13c33b0e1069f95f1ee15e878618e654c6686184e8a108e3dca0a664fca99434bc1ec971321bc4384989d27c266619361263f8790c31265f94a1391f49989d28630c97852a8221c3c87f12e2a230d2116254c4c98a30e27c4ccb907d43c3c93f1ee1bc4c8c503da6630ca188327a2e44d89911a5780e29d95e4fc9687f1ee31c4da4e0c21f49d0b925c438484c324e56c3f8890fa2645c8c70c2204cd15a54c5f90a09a9863149ca762144c89b18e1845c8932a61fc4e8972ac24d2b06195e0932346196e26c5589f1214bc24d4110627a9595729213e9d84e84695e25c5f8ab19a1bcab93b0e2529531322c42425d8c32844cc57d2f28e4fc9c93d26e504285270753142852d2ae4eca98cd2146545c471182184189b50da4b4409570ea6951907714a1d44e8b115e544c6840b32162b88c7a5a21565039a9e31cb99491562a6a08428a530cab89926a4ecb2a867585442a25bca70c14cd352f61ac428b130c3288914a3143f90f13a3dd23)
(br 135
(k 8 28 0x172584998a724a2ae5289709b304284af0af3dc62851cb913e5447d0de2747b8b110223c63a763041f49b14f61c26c6114f5e42c49da8a0931532c4408c12c2544172a98dea78b2abe29e4d97d27a2a6bf83f2e655d2b0c13342e413ea898a2a25293d2c20f664caba9e112ac8b10c208f3dd4509d8af142514309ad24c550613355d02bc23a7631c2b9264cc4d91607d27c99a960ea294af94e0571946285895e2843a96e09996e4f49caca5ccbb91f2ae151182959490c22ae5888123e51d452969289b88b13b4cc7b92513625cb32ec4ec2ed3349c2dcd7)
(br 98
(k 0 0 0x0)
(br 140
(k 9 41 0xcd16e2043f8b10b29261264b8fa20cd897d08a0dc2bc5f24a22c3783693e1cc63a5659c939831660af28e5942596729ea29275cc4cd5f27a2669b84954524eab84fa965b4ac8b59411265c4929334ec409760e52da615511829784ecb70932944acaf1662ca5f89729629c9f826652cb39274ecbb13e4fc5f87f18e4ac8685d94a5744b8cd4bc3d89926c4cd2d1b12768f87b9ae21c4bc1143055d0e5504494d70b15c452ca29023024ca565b4ac8b32ac2ac5285299a2fc938b123e2752311f057c55895906564bb2baa883d36261c2494b00092652cc2b025dcb388b14b47c6b94a2669193f24e0fa638514a53340aa49882084214310e529c1fc8d05158448cad0ad2043945b8bb15a334610529761023a92509b0c45688d2465882044ac9997649c728fa2cc26ca719a2bc4f88d15a609860590294b10f47d03a174328294b2aba4485299a4b43aaa206194a24c328a24c8ae9650c44685d94f274595810f723e144490a288d23e4943eaba2c44e8c20e20c44e89930a1243090a1850ca5744558424aae93316626c0c4af33248c3a92d1852c4c106089d594ac8b10aa5148f92d2e258451455899a825c4b097d27a5b49691f1862344c9591666558107509916249431104429021025752714104517e2bc328b327e2dc9192f6142a85d35a2344c8751b42ac4f89b0e615d2bca52e249c224479761863f860a5a1eeb084f89a15e4685588215e2ec91a8204a2642ec710da584a088d30249860845956264810890ea2cc5594105a30c2a8ae932188544a511249cb08b711a2ac4092e0a55044090a15648c978991862fc5988523e30807d2dc4cacaa88bb03ea9e4cc418bb204bc92517e214b891f14a2bc9d394eb)
(k 9 28 0x4ec2849d25a9799111629ca9893a96584c093726a5042e4978f709d1625047b84cc9323e188a109256ca511e26c96a7623e929761652ec7296e093335230928cd594bb93f26a4dc9688b30248c9391f2da608508978f70492944d95f15d49c418990f29d89d27c4d49392e0cd48c5952f23e6386697e09289d14e53c99a7649c5092114a266ad9432825d95e25a4384681dce52ca5d86d19a22c204c102ec81304468a54945f87295e1612bc5f8771721343e99530a1fc928c10da588978a52721d46506d0af5cc458cd32e2da3f85398e4b51f12726650c9fa6a1362645393f0fe0872c4ae95f25a264b895e31c66ab20e54ccb687f302564a18bf10e29caf8b9ade22c47cc724c4fc608b11792e21fd25093394328cd09347c3356d13549c9083b94a919861ee48c22c6192130e4e4928ee14a329572c22fc4393f0c150c638399361ee30c9f95e18eb68618fe14a4e8b312e5583f92d15e2e44489d1ee2acd7))))))
(br 117
(br 131
(k 9 33 0x23ea79266189d0c32bc57d8114314327229e57a6ab98b70c31dc50ca11355244d52725e0bb30c47c7d2022c4b08c12ae9d8b992754c30d6327c2988f8aa11a2a22c4126b9a424f95b4544d4750af8c327c30d15214214378c209f1f461a7ea89592724fc5894d2ae62cbd97f2f22fca18bb2da5849e9491562dcb195325eb282029a9466043e89a99a25c4e8a1165214990c30c31760fa578891322dc264b90b945430c808b72a64ecb0a6a2c46089d27d2b0c311e2dc2793f4cc4cd3713546c24c5598a09d15630a9a8a318227cc696d10a2daca93d2929095924e46c508992a24ec3a853c9f1863153f2ca969191652a6304d693f18a1d42a816a5a104b886d23655c9d919292a084f8af13b115264930d620c4555f0a60b95cc7d057926428972f226c22a4c97e0b9454a115330446c3351509919a9a9562ba26c5597622a264498150fa5b85b9011762843507d11f1264ec54c7b29e2fc46932284751652d62caa792d12115d2658511510c454831430fc2e5630d61545947d4bc2b6544b19762dc2ed1f24e46c9f84fa5a1264c8af11b4041f4c123261811485504c7)
(br 141
(k 9 39 0x172bb9572de61c2f846abe5043e889142275531962564384594a166588c124c3d83d9461163793510650c3f91f0b3292559ee4fc4d82cd3f15e4948a855aae2743f94f23e4acd708b27e5f890857d2b47c9693b2ee23c3188130c0de12e4c84ca024cc558509864b4524b927a1621bc4c8c112e8c96647c4e87d4bc302514ad88712e4bcab18618622c928631023044c8a347cbb89319626c116a792b14621c608b12862fc2652f2d6126319250de30c6293f2cc9d9ca16212d2fd2f13a204518cb27635d270484852fc9fa4607d1863049999324a23e518991262ac4d93b3946b8af51c4942821f4ab2144b88706a394575350612042646d08323c2143e94225e105150930b4604750aea8a4b49a8e52864943a91512e2a8309812423942052522a10a9594f11e4e80cc4c90a53c8a89705a5f8504bf27e21c979192ee1ec3593b2565849e88f29e4944489b3341d42f98632a469270ab15e26c5f87f05a1bc439250aa1ac514214a10d61d49e9190aa978979ae1429f93b2cc2bc1e94324e2747283e90253c618b311a2846a5253045cc9f92719a91859849a3e50c4552311530c3949ea5e3225946193d32a174a28f74ac48d252e4c7)
(br 146
(k 7 24 0x13b0b718e9b8c328e15d5445f47117660c6b8cd0c24dca2aa23044fd850ab9824fc6289914a5455d07725e5fa322765dc9fae612f5c4850c1276658a8965172204608cb2e6618bea8e2ae28cb29411574fc5c8c1196295234ac5c4409425249a91f)
(br 160
(k 6 17 0x15d2fa35c0fa2bcb75944f9451869595714531c9d9271452ae9f8b28c74bc31c9592313b4fc28d3724e2095d28a3427b893186314cb061276204be90a06216e4acf72bc2ecc11951542ca3ea5e3029e9ca8c949)
(br 128
(k 8 28 0x182234c89bd16e25ca6a421022a9791f4ac83e8ca9a8b113a2842b24f90a03b95e2fc4787310652c7b9230fa4f8ab162528909270aa3049a8b726ea487514351425c4684f95e284a297b0ea54c998bf1626185788517e4c89184848519a1d4bc95630c514c111f49c1a8551422ca4d4bb2ee15e5b95331c156529852cc2425151f4bc18657c3b8bf30628cb184599a18e3e99514551c51c294c352c5753b15728e4ecb195f2ca13e4b8c75cc5c52307920430d2147c2baa59ee28e9f8b326e14a998b74ac1026146195d23e908991452fcc5)
(k 9 31 0x2cc0f49193b17ece9392ae2bc5353c4387f0992ac4848d0c75dc9a8a4af212658a6e26c22ccb16e27cad85fc8b1371463dcb189716226d4f0f727cc18ae9665cc33ab9aa6172af85c97e132918459210fe05dd93574ceb025c49c8bba8a614a496329657d4f0af21c2dcbf2462086388b3352b095a9ea181dca79772ca52c9d9433dcc89512e22c4ad89b166b58274c709f2dc524bf2f22c49aa4e1212dcae89592651cac9452e24eca193515699827ca794b2462ac4086731c599630f222cb695b0ca2c4998cb2862fcc3059aa6322185186264b935255d5117d33419a50ae2142408379629586193748465c41ada49cac9334bc5940f65c89b0af5744686110229e51a5649cbc85cad629e27cb317e21c116bb95f28e284378772d652c5996e2ac172959374bcd70b11662744593b1022bcae8d70c26044b8b72664dc9785451508b294a286f0fa47c295233dc08b2941247116e0e25982116519418875145184575151652355113a0fa2ba25c8a99522c308551665884988fa8a48c9d8da2ca5f4369850cd454248a7a8a1043089d3422347715d0c229ea2b021122743e89f23e0fa589022152b0a2a7e938498aba5e2da9b94325a49c8f93b24627cc28bb1561f41a96513a4fc454c32f2214c7030b0a594b892758406527c5593b2466d4998b306d2741f48108130d450ea608408b317e628a284e90220c23cab2b229e208cb08126c518b307d2fc5787b94514449c9f030aa29f81249f47c2bc5504e8c24288f9860b71848d0579261fc9d8a30821d49993724649c5f8bb27a214448e213b2242ad2323e26c4f84fa4e23e6198230210438ae21a95444b97113a1c4429271021042a93d4bc12614f2caaea5e4cc55cc309325c30d812761ee398ab07148c5748b13aa893d24e104a539519))))))
(br 146
(k 6 19 0x8aa6662caf88716e1cc5c85c98e1263f8a513225e144c58a12bc658a70578c10fe29c659664585b94647c4e91b)
(br 123
(br 101
(k 7 20 0x24e8d90f3949987288d94a9d9151ae0ab15e4e83c94a1272743788d394ac81dcaf29c35c8122a2850d1268d8772024fc9b91f21e4d48a96516252c9987b27635d4f0a094328c5889d14a439451ca1ca8d94b2e64cc8788314524d3b0fe35c5f9161565984492b0ea2821844593a2ac538a12962ccb7)
(br 93
(k 9 26 0x181514869411ca23e54c5c94518e14a879411023354f145282558a79452dc1bcb99572eea390714945417e43ca7a8a29e8f8b7306156418b9a824348b11502bd2b28620d1522c938a520e202538c11ca14e0fa29c7726a13a7296b18e28c1425393e182408448a513a5584f89b95e53c8b12d1ca5b88f98b2924ac188c115e17c9685788b1561f53728620c3050724d0d21a57893394448855745195316e0a14349f25a4f4b694920223c408c70a1334a2a8213a29c4f9471371bc409450c14d43954f0a7334434b92a24541f48b09d31c870a508b2d657843852aa61b50d04ea1a5c895a9219a4784998e60c31c86a0e29c29ca343d3b15d029ca79720b5151ca4b42954115d1f48f8294854053b26a41d210ae8b128e8787b16e4d4a18ab0a7962869790e529c3952728227690829ccd4048c8c20a50af2e5532cc0589ca41d4f292162b59512e44bca109d4844aca305c9165587b0b107b22ca50a125e5385f9490a131d4112f0872e4b30bf23e9381664842b926504588490d6284478a710649c8b16b2acaf46c24ea0907276454af90f11e47c31c4094e16629c95907156394b90c148523)
(k 9 33 0x11b1ae454b3891a8618ebb91929240545095a365bc9c9150e6574808750c65f8c110f2dc538b111a5043d93514717722caf2da18eac857457a36454a49352a64e43986b90e1bc5892b16e5049993f4ec2dc9f242294868a2a8a668850bca3e3e8a70d75dc43a3650435d610d746452c668ea2928a93720e434c7068c5751f46ca483b21a1acc70cd29ca096f1624bc479374ec9f8b71631061162c4a88bb919504334810d751c5ad4951452d3507d4044d4b72761ae8a86ba0e2d6918b28c726a86a56256514429350d651caf92f27e23c5393720e58c91a6611b10d35c8b2f24cc428a725e58c9197220eb684552b2669084e835a8a2fc8d9ca2424ec509072021c4979232941452644ed0120e1ae378871011654347d16b4644eca2a821ae5292310d2e52b13b394bc86ba6629c35d211625b47704098eac88a8d70e219a3e8aea021ae8390d2422d69a88706a19a4288ca8217eb685fab2394bc8a727cab12349c2848a85ba1e27c8c92326a25624624c668af25e639330cd2fc2fcc10854043051913e2c4465415143341dd2329c43487ab210e9385193307546c1d49691b30a8c8ab08d4344bd4306527c4cd35242454d712b085264a52cc21c13222a459666391f24e2949085f09941c116c297e141146a984bc458a314a5248d92126a454b335cab91f2769584ca8e1731424993b1bc1265994e2562ccb393f2424d48690700b92149322a35d1b54c9d91f2de4e43998e4bcb695914a3345392750c46d4b0cd2dc3e85149a8852564842a91b11e29c3b8730fa2949320e49c6b85ba5e1bca393b4cd4f)))
(br 114
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 82
(k 4 13 0x2a232c3f89d0d74049f88728e27d0f16248c5d8c3)
(br 101
(k 4 6 0x13a5b8b314625d2b08aaca1d50d)
(br 69
(k 4 11 0x224639262dc3587514e5e4b326615c4e87d)
(br 143
(k 7 26 0x176228cd4d44ecab0ab35c97855a561ae2a92715e6141022e499214c70de156868558ca0d628d5f12e4044d5431351ec114b934e214578ab1510ea25cbb13529e574428b924e8d83a95127e5b83a92d4bc0865d91b27e35c808974ac4e4428bb614c75449d8a331a534409812da4b4ae96324e1728d93f1234ac5790115a4e45509a92b19a6392715e58c4b8bb27c24e63a421945898683945)
(k 9 44 0x9d81429a89185195f07b2ec24c8f4d4a715e14e558ae90a24e1d46f0ae93628d530ab4bc15e1eca74546b98e0fa9f85d96e17695817319c5b89aafe2acac8abae22769c96b61c27650af6142cc9495251519a0fc418ab2aeaf88f3065dc57d3b15f4d49ea3630eb796713522a868af08d11521a23c5c8d710a58ca14fc2e45113515624c7109c93f4eca49634bc1424688511e5f44d95a1422de9aa4e15961ca789b14f46c939630f22bd531651514d52d055464594049a9e5bca12f21ec4f2f646c9393907e20c5c85c8cd23d3508f54c4d50d1562b52313b32a2e4b188d9262bd2b053d6f48c8d92703aab28a891b522cac087914914e2ac3c89b102569630ad12e958454755b4c10a11825242b5652ba4ac978af30a8098e194589861232b657c9b94725e54ca496d10a5ec9fa9e46c1762b65391b31c8687713a1fc9b93f28e4bc5b8651565c84bcc758c30caf0c333430d271431b4ae86ba5690845422a50c4d86721a49c3c92b2466196313a30849a361f42e47113b2ac454410a70fe3341b493172b882244eaa21292d15e22a30c51151246234978979865c43f88915e1863e9272141848a8308932c62bc969230fa0c4c310a508184c33026150131c32932839450a79154ac3f9012cc1ae0d7434b1a7663c6094927e2928d89fa5621c752a24e4ae82290a18e57a8209d9150414343eaca574115452ce4fc3f849a5615ca9897a028792110d4d44489d0c32ad330ab10f22a126a292d1122749a90114546ca086f24250ca39ae2e4919271865f858c214214bb09928c2429a8b919a404508bb30c17121a619012569a8d724e304b19812da5043513a19a1445d85d15a2ac4e8890e23045789910a4ad1531d072965149f)))))))))))
(br 119
(br 99
(k 8 30 0x61a8e1754843e9192825650d10d4b4494a12860f624e3aa8e57c9798b2d66194327e52d4f14b0c34ed07147186285510751cc41c4850333426d0f17227a1128197929a594a890f5149a88b29c5b88710a276759130a8a260eb11621d5111a1ec9da4a334958ad1031566185cab21d660892a1e0a140c9a8ab29c9e90d0539868c84c85c942388b893527643c428b5a260a74648791329ac08cd14240a3e16b4ec2b95b30e1fc2154f25a5e49284ea8a10a75853a4e8d81a8c32cc1d626a594ab44c3d96f08a14c2725349a93d296b587722c22d59085226a284991a23c0934d51313a1942f8872e24f44291b264484c10652cc5f88991b2b422c9c92115a1cc8392d2e44e51f09e9262b42dceb3342824ca321665382651343cf7)
(k 9 35 0x284aa96526a4848190d14a1cc3392646c5948724a30424c0ed3d1ee2e4a284994a2662b8508e61ee8c9031821724790729c1fc4d4f714e5687b93e6685b93611640cb10fa2643b94723e051cb119cc104d8ea24a5895f13221d030ca26626c8f13b1e44347f05528e49866856a064ecb89390f28f8a2aa21073053d1610b14346691613652c9e87954c5c9860f726a20486921182244a792510652c9f92714a284cd1662c43b8731368984591210f02ba06538999ee668b124e51c3b97e0f744c5c93b21a4844191b27a49c9d16523e544a385b04598616e22c90a9650c47d813044c89113f1fc5f8b327a1cc8d8a5172558478910ea47ca988727a51c879130fe46c9389d1ee968599130fa53c92947276224818ab08dae615c3392d13641ca393b2262ac4092630c8f90a12214f5449b94124e23ca38a89564e44950d20e46c9e88796e588599ee21e24c55a5a16e5087b90a15124e46503274145544b91ee4dc4088f1423044e93d21e4ec2951947c2cd13112728818a78ee47ca988f13a4cc9e93720e43c7b92716e13a9091b282584528a70c324e5f98a30e4dca28772e244ca994b28614c47aee59c4888192d0e61fc428c121c5b93b256465251722844f96124223e18292a7a49c2325593f19a49c5093b3dc2acbc88c922334429550811222848c89326e9287ba6a16e4f9320c116e92a8e1192ac569472063354111316e284a392708c90322c932c416b2c6bb94518a57ca694b47c8c8a51425bc609412a6584394b112d51caa9670ce2dc9394324223c9e9860c529450858a32a780fa4eade30aa295326e3dc488830fe2949391f2069981cd331624d826e3baee59c338590da4d43484e9374cc2e52125a49c4f87b2862dc9e9471ee5f818ab59562b4b89352862445053b24a3040852de5443f956b593a2324c86716253c9989b1423349392d46ceb))
(br 117
(br 99
(k 9 24 0x458fa5da4222c8d83ab02116aba824ec2ca8090a116c287b9ca564a2826cbb0a793628255913404ac83e93e2349d91b2862e535103202bc8a78a79411813dc8b1261ee5d92f2a252c49d032b2968a885d8c24b45f91b0ca534ac9791ca2e2b294551c12f2065da829c85084288da5a24c8b2562ec9da7a2be0ab4e45c89d22c9ea3e09d594909850891573dcaf97316e174ca88d1827284f54f4ec8185da3e28a56a3224e0b95451f13623c958b89422dc908bf26e8a82e5790b92b2a792d0ca33222a38a8a5344040a2368899721e480aa29a842a362025c4ad1511b4568bc96e2ac4691b4d4aa94d3426443a8592da604428c21350c4811510e28c8a8945284202b888da6aa08898ab394990591560f2185351720c2d085d9ca1569c93d2761321723c9432764f44684110a1762ad395c408d1425c5516149d13713aa0826c55ab24f4811412e28c8ac8b7136504a388f9126088fa7e22a8da4a28e14515615a30885264509252724f472a3e22a4689f1262dc24cb9055a3e5d851d4348424227ca093d404b089324a5cc8f24e11e8d8558bb16e24cb094124249d190ab4fcc3)
(k 9 32 0x624288c1142558c08c1204265010992b43589314a2c45c8e525653c19644cc08a126a408cd22a4acb292d2ae28c4c81dcaaa6e5ecc29712ce54ca289b2ca55c2b424c7f13a4e49e93b4ac49d3f25a45890861132a3827c814bc14127439a6e49c4587f18224ce5137494b704f890a023e93327a4e40cb2741845f1367287f1462c44f89114a215191374948a9032ec5d932518852765c94d10e50c9f8819021cc4787526631458967202464558499061724584799654c0b91dc4793d2765351f394a09272c224e9098617747c1469b899a7e2b49583ea3e2646196109d22c588a098a23ec0915171061394c28afb3e30c3989b9561caa98ad2c2b2a321869a88fae61ca4fd2711517690827d1f24250499a024b42c6a29775c4c59911829f95f2561729c88fa6a534aa92128210e8c823e4c8652be52d772425548c87565c398b183396b4fc7297f242504aa95629e5d89f935382684c08c12e24e4398589722eca0aae1561324e8a79763049c92112550430cb14bc13a2e2559211dcc513f055b165bc468b12be13c2c8e50da8f8bf8c653c4e5452425045655529a9988cac222a2aa10e8f956808404999654fd5309d031a6a4c93909913a3e88091522c6282ad1f494dc8bca9a57c5342ace54cc625210611164cc3e89907ea7a6e1354dc9693930630ca284ea32314a68b949d0311551cbf085093157214e532a61c5189bae64845952b16e4b49a825a4f8c534e4dca29355044b52b1ca13e4996f30e57c4d56b44c08b44d211325093b08c97e2de5592b47c23e156b28b746533045af28a9ee13725a26c9f881214659272be53c6192f0428e52fc978814844c8a127624d1b))
(br 123
(k 9 33 0x146638454c7145512c24e45888d902184274a70638539662fc8d96323eb599a083ab2b59634d41566691b24446d3313d2562ac8d9ca48428c8793324246c4fc999713353b1591074d47d059a36a08116bf9264849a96727e2acbc91f05581793251c7711a3345b89f10ea99352f61dc27c9316e334ad84ca3e172b8883a4221e9588f8b897252d8714c02628c5c93e4185c84fad6b785b8e62f2282559434fc2798e23e2f89098a1165882722ac5087319a5145b9166384593e4649095a0ab945146a0a7e2b44f96628a4b4a597957c1265b8b91564783e93530448a2614644c439330fa244668690ee2148da4e166528668498274c726a478c519a28c588b32de2fc9789794211652a822c6514a715f49c484b593d17e43c8d94508f31c59a5a0c72021dc4e9792e2204a747c3344585c49f50429d1528a46cb7890a4e26e5151f21e9d8598a7242116879072265c844c9f16e2c4518a52de284a29711164ecc391517222a878b323e4bd2b08393e4f44492b16646c3095f17e23c5c91f394bb)
(br 82
(k 7 28 0x28a3e88d10628c4892527e49cbf2ce51c729070a3434588728852ec5391b30c535830f60e530c8d8a31d423e6591624a47c38901282244b89210bf39429d0d236318868b926449c2ec8d97e1465890e1ca2148d87314e9783b95613e51c53a1e21a46c4288b27e9d82fd51334334b340c47913)
(br 67
(k 8 38 0x5d8608ee1724d84d8fa2ea47cad05f1fc2ec6b30c4493f15b49c2041b48f91526a3a92753caf92f0c124cac88931c454a699a1ac4f93f276214224bb4042ec9390127412753c4f88d21a4d83f95a4fc4ca821764548305c8ee9b8264c724e1f48f8911825f828d010bb27c4d9451262244881dcbb2e49f8bf13a4dcab12b26e1863f88d27653c5f8bb27e598b591f2724550f09591b2325043f89b102224184598ab2ecc713a4ed250bb1721fc5989b2b624c5192722c2a2a782aa3e46c959632766149392f27e2cc4587f28a4948a962101186505271466584042b83518226422c4f53c2045f10159cc59830434c125ea79b72ae56c4687324e2aa8093941c6689f27e10d19a9aa3e11f304ab1352fc5349d17221a28c5c9211164e45d89d2ce26d1505f986928809664dc9d90f29d030cb20e43c2ce46c8695923256c4d90726e5044ea0649ca393d21e5f9ca3145b913)
(br 129
(br 135
(k 5 11 0x185890fd71132434b910d49c514cd20229a6585c8e62b24887f)
(br 72
(k 7 30 0x29c13e51ab24849c9510fa1e4b192f075204669251362e44f94d1561cca70a7146a28518a732e1cc589152c65149788527e3b899a7611b29c66a4e14627ca39ca2324e49695920e4ec938752422327291b10262847cb11fc29a4351f10a1fc9d8a70761a4588930f615c608ab2ce56c23e4f90210a4d83b8aa2de959272365d827e3b97e59c9d95b14261c608bb24e459860a896227c9c8c130c8a96614e4e937)
(k 9 34 0x404a094702a28fab29288f94e5344d44d88aa6e1d48396129a0c629c4f89b2765d8a38b917e47d0d23215122a4ac4d8812765ca4aa789b95b13654cab95521a4e41428fa4a204c89812ca58430ac49352e2204a9a9e534b5a8a0c48c257c5691b5444e8a89762049c9214bc0bb53d4749c2649d8e614f4ed41135060a6aa795728e56c9088540446d012e21e4a5a9e2843f93b1022345c88528a4649a813e1d44288141d4f2324040ed372ec9588308d0c65f88085dab6b588092113e8a83e89a94e54cac8b911a4552f2be26a2848c971102214a09322325649da4a2a256c5449314217ca393714f4ac869192028f99a17651c8f9452a628cac885047cbf13641c9b91b28e464464a721a5c49d953334990ad5046088913a146809792acc726629a4593f12f0753343f8c11ca28c4dd410a12ec9388b1623149993f13e5988a92b2c21c412629d5147cab8a10a34044d81024845095b26646595272538791724fca288549c1d44c98a1272fd2f0969390e2284929351ac6293f25e26c33855aae29c9f0bf13e49d4d10d2cc28e8f95725e49c4c9ca29a58824c6291513627ca09212025f851a4e61cab8b31422c42b8cd22c00f51d1b0a32fca68b10f647c9792b1362ac3b89f41c2acaf96b26a4641f840a0e29ca783b2ce56c958a30f624c4d853a9a1d48d9271162c4bb09f1072ac9391b0ea60831413ca32028391b1624349993f22a514b788b1ca2ccb395b4ec1d453429e43451a8e2347529c9a93b28a1365d98b2722028a8850931461324d8ab0f2132b1a561262ed5f0ad1768c84ca4a14611a2965147b29c24ca1049946af8308a32ac284850a110a5da3e0a74bc28d1f27c454264509612422048c94124a4eca717657d5b19517629e80a4e0a34d4a092f15a29e4d89791f1425395f2f627c558b8a36202958b2a721262024084513e194b283f1561ecbb0bb21410aa8a768385344ca0253cb331cc3)))
(k 8 27 0x3349391b053b02908852ca59ca992b0ca3945c43f9271132ca4d54119a0a1334a70a12e43d8ab19524e4e45c88f08a194429860a321e5089a9364645f8830fe23cb695919a2ac4f8350612241f4650611144849d0b90774eca705c85153c4493b0f62acda83f39551036986614ac8b90b94d4214cd13a194184a0aca24e72a7a5d8a70c229e6698d2a650d512f64ac879812da52cb188527610a142498a74e45588113a1422e52d049aa26090d1654644b4e547c102538e523649c4494113a44c990930518ad926a792f29643c3f94223c4d4990a7aea504b0a4e26a228a693e1765389d12f2ac5bc8994b0a7604584ab89f2f6604a99432aa9392f135226555411135944856d1134ac9b13547c1f44e8ca1122b44c98113a5555909314e284a58bb1566149a9594f45048508533501))))))))
(br 119
(br 88
(br 129
(k 9 28 0xa30a38ea2548716157c258591661ec498439ca1714d4ad1a718421c8b08722a958b0a4e14e338338871fc594b8a8a1ca51d4d0c1051c752d49c8a75c4988ad08715b57cb38439d629c83925244598244b50913949b0eb1ec3acd38c203117951c568e51330eaad8a5a6a3ad710b0ab6af9460ea0eab78fe2b228eb787b10ea688396322c27aa695349c51c28c9114229c92a8a47858cba94129e29a2cd3318a2d56124a1a6a28b0a722dea892b1593953b0470912d48394d2824c4459320fe2d4b0ab2514989252765dc2485b05b26c3d8a1102234771d60751dc469250ae60827ace23e59c2591610241c98925136488bf02798222c488a10fe26c5f94515a3ac1f4b51356148707f107244a70a72cc2d4244870ee534a08ad1d622c9513d1324ec9a88b02f28e6089eace2344ad7717e116264c5087494e52ac18a0bf11e2acc08a3564a89ca21c4583088a9e87d15a45446869afa1564ec615151d66b4368b31ca9c8a504394627e2ac35843ae215c8b14f15158cb893210e9888f0fe4cc5393b0ab3ac93a6a5c8a688713f282124979772c656c9d94f14118460a8e29a1dc8b15147c56525151165514911772fc504a68b541c9383ad51282515190c11252457f0b28eab086083a8eb0b21a42e87d0862aca293b24a0d4608b55c42ad614d42c6bb8e524a41cc697f29a504b392f34c5448c9251634fc979454550d)
(k 9 31 0x2524345688111e20c1365192b1025149c8514a31dc56883166254a105520e34c9110d0a3a2a519390b60b2488953ac2446909aa2a20c598952729f810223c569461463baca2cc4a88352c504949070d234ca58871b41548a83794215c408499d623cb394b21a4fc5a91626a4545850d49c4ac418a720e5582a2a594663c9f849a8e27e5a86910649c2569fae62e6368c51228988692911e4945289516a8c8309ca304ad9192c6604408a51722acb383122c5396f09a23c6293d0d324e464910912b45bc998b73ac4ccaa9632322b49e8c513334c690a8a1a49c5dce526250c6293d2d41ca309264ac2b2868eb51c59c3b94744c56c51455a329c858c6dd5516a4e52725651ca889341c24e5a9072853b03b9654545a875a1a44c7f0698c54e4b182d651895106558438691062546998224462d4b2fa8a8478a3262464ba88351428c34d132e44fc5188743428e698ae27221a519ca22a52c6d27610e44d6701849c9463b87f12616cad92b08f394418490ae59c9d96a05594521a8aaee534c08e511534c455430e515c28d672964588688c90d27a184958991ca439d64cc2445190d28a21c9d94d2623042d69f93b0912ac60a322965153d0912e44d46d29c464418ad21a5b8a39811ca4e47588b4a51f))
(br 98
(k 7 23 0xa76e53d1ca818b934252cb291325a2aca68490a725a1e4a793b1725345349da7a514be896a26a886124e13e244a88b928a1a61e47714d554968bf0da3944192b4c44282ad0729633541083ade4ec4292d17244d2113d5849c89393907534d291710a34a515)
(br 83
(k 9 30 0x24a40a762649c8cd33255436971061182554a194125419a9491524c102b197d28a50ca79292725c4469611329a8929152144a4b90a797b13e94894a7263ca59632aa2ac8f94226a2044a4a12c628c4d4b91633049d8205195642054129ab28264850825282948116128a21499927454214b924430e12953d7331e21c2853927e26ca593d2328a8ab27627ab197514a5049895529a9092d1352646388519a614a128a14c528832f226c5f8d083aacab09270cd46449d5909160413353c4894246866a421464083ba5a32a948529292e4244938732f2604a88b927c51c27d2930424c508508ee51d150a89223351f4342b44d44a4ad11a254c7039a76534b587b1721dc4689b4cc9c8ad8812844a4930a12825444c9332c64283393e51c2545c94509b204508cd0694e42c856ad62ac9a88d34c4cc6092211a4a451c8109b3041429395928a26d3919a2e421c91075264a31650a134ca541c06b1561ec4987910a3ac5188d5bc1e4aa8851464fcb387f29e27659d6134e264814f42ad4521a132638429722842644f423eb193b29626c5192f3169aaa25fcaa96114149c4d54f16f41ca2890a5a464ad08d043a6a5d44296529e59c5c94516f4ec244994f45554113d69d5b08699a0c2205650cd13251850a824bc0b31bd6124a4bcd38a1136434c108d2e4a2a6607313227d3d2fa4345594523e54452a9a25a4c4908639420da2b8a09022ea1a84a8795842850d08a21a2043c8aa32a4285695619a2156530a165334a514d5142049f0a55642423a899244484559822e54714113b4d53910d03a9711462545088d334608ad0c12e4a28b19569a8c707569cc6947232494aa93945503)
(k 9 37 0x2d410d2d55908f40c3e93226a564b90b9204468c11352b42d53928a2862444347505099b0ab1032ee868bb87d2564e51f21c5dc8f07d2b2638284c719c5dcb1ae619a758ea9a8a7a425154f1223042b8950c747c3086b172146bf8438ce5cc40c7714250c2852b1325149295528e46481027d594d4a796e2062641426390d0ca23c558508fa1fc248b7031d591d69aa3e4647528e468568b92fa5944ab0249d15051d512420cec385092a6144c94d27a52d8114f15ab28791163941f46b18249c1d68a92711627c9c92b1cab98cd2b24c4a28518ad4645ca5215a082594af85753c9386b0f22544591f2145cc3489910265418e3169f8fe27ca39812963344d54d14718497931115514234668a14e45ba3e21493a2630269ca691315a4a4564c14b44a4868ab2560ee2e4948479ca5d49e94319a27d4707b156a289f9065283ad292b2594284b72be63c8c96729a294969034cc8393b28213d262a391930e4eca295333e4e4b78aa93917221a23219aa08f64ec5c83dab229e2e54d0b526c594d351c0e64c88b28a2e4489591021a65285346f11e51ca31064e5070eb11e3f84ca3e9984ac428812de2dc9925a5149c8a131c16a4ec28c912b283895945276638e510734c40d871333ac66a6a28e1cc668a99472564948c89aa1a514afa062dc469395dc25a4c88316e464244cd15a284a293921c4d472a260a324440c4342b48116e47c469215dc2e4569d61d6b98a894f28a5649098e28ada8a88c72e628c3ac818795dc5b9324cd3515151c116a89431451500cea897221c5ba2a294998428b712a28e279ca0a54cc758c70a55448a8812ca8c8698e52b421c0aec095151c19ccd166504a693514a594bf88315a4cc3988b0f24ec4f9420d24953908b18e4ac2724ac4d96d2b2c088534c2947927683851d0728a1e44293918e2052d0c70b93ad1f4a493))))
(br 117
(br 99
(k 9 29 0x1d44a42369090922a5949d90d0995344352913d57ca5a8e538e52a629e95829c8ca525d85d8a755c9a84ad150775052f01d5032c654cb297127662d3d22a478ab9474fc0fe2d43945d10e564459033028691910a4e46088d09327c4d4ab19a1d4334a709916a4e4418e51724a531053aa214e3a97927a4e4a10a7204142a68b92622ac3a8c10fe8489a89a93927e464a72b41d4948a110a464569760a28aa3e23219423ea3881a6214ea69272640cea38869324fd4110950c494bb0bb4ac2e535236b38204ad16a21cb99290b50750c2568931764e4a1a3e3342ca9494212a5645094b0ee2f88f9355344a48fa8e07513e9a8b50812841f8408a25345ba560c1106544309412aaca8ab37a6a4379590824f43b8ea9a87d2ca24c1f94d28e4a44a4a119a5384a8b51422e84a8a7894a3e5092f07e23e0f8e51354aca989f0a749c4d4ac8a729a20c8f097a565b87f0545354c48d90928e594a08a111f3948195325621cad26501)
(br 95
(k 9 26 0x2b24d486855881a1a46ca72421272944049f32c1dd65046a1a42547256122484a088715a7285293529e4ac4f91b2a697a6a4793e5e4b29411675449c8a51722aca292d2124948c94328e4fc95aae27e0872662e4b888315655c80922729471961144b51b1032d48c96221a504850e513e9485289910621cb090915646ca08852424a4c50751352644f92129a32c4cc958cb14627c90a7e19646c5590e266df815a58a069e8434b15942c5290568c549c770534b12445683f16e4a43b8a313e3343491a2148b12712b4d481a2a08095a2946686129a1fd351620a50a52d495ade27c468a32ee29c5888b40c4ad2928e0a75346685387f0f620c2a87325a3a92911a21c5883b8992d43085290a34c244a307f22d0d0551161221a49f2ac244538850d2294948b509928c459720752942d5290911fc3088b0ca1f4a394510a2b4404a192525a5143286d0fa22c428a30c2868b908f09121cb1043a1a468c53951f)
(k 9 31 0xb18528ee11e28cdb9a72ee2eca3887145162568608812ad030bea0620647ace28a4e53f18b104848a293946457c2445313251c438a105328c2848310a304668244a52ec4d4ac96710a494668a128a20c5d95f10e36a1a14d2045d9454f427e8693d272948388c126214a3942ee3a88d14e2b29e8b9a7662d3527e478a116a3b8a32c64f44688519a2ec9f83498221c538a130a94828cad1764f56716551c294809152ce10e9a9190a324c5d83b94e3050d0ad27a234509190ee26455ca503a90d0fe304948ee21c4c946182294cb20426a3b92921229c8c8528bb14e8688690351c54494a8a2024c89aa7aa682d47730a135404518851424fcad12218229d191352ec9e82350327e1fc4c8b5534ab27c53c19423c29d29262264418b99264e48a8ee4f829d034f42644104d4a740cad0a893e848b12e40ee86896a9e266b397b10a29a508a3a7e1e4ab9732724c45693d0c1101294508b115a2c24d57d28a2e4b98a39012644f48740c5649aa2a46d272a611a07f21c1b55728e94894a8a2524049916728e5bc508912862e49a90d2024f49c94a101294cb1574252b15928a26a20c7729e2e43f8930b9534395472324ac52a5e14a206d6853d034d5410932522ae8090d06e59c9f87f22c19a28c609451764c44354f142394979412722b49ea4e24c848a69352c24c4bf9732ce32c72aae25e32d1909551c42494a7e5b80cb29d350bb4a429d3b10650c4f452d012864a45187f294628a3a2a4652710a5c449d411264b521)))
(br 129
(br 131
(br 88
(k 9 35 0xba0ae3b88723e645651722b4469390b24349b205652564e4244592fa504938932b2234508ad1724584ed0d1840ee868b509423cb28e615a1a85d9731712d5b50488772fa4e48f61410d1d48b1140c138a1894f24e4b49c91e1145502a9762722e89106a34c56a8a10216a1846085915a1cc8f332614468544969591821cc8f434a292b5d41162c90d08a5284898a28e13b1842de4644cd0d11949c8f2fea69764ac28a478731b29c90114f25a34c99a3e17623c515272fe2346c92f182ac821aa697d5b44c96a4a85688d91e4e42c87b15610e398439022949594514534c34c9b0b891e5646989329e1dca28d915a4acbf91f22c6f07716a6149c84523e4aca284092d07515a404550c228aa89852720a68ea26c359332f2188450ee2848b11a10122c3986125a284b50b510251452a1a4782298a518478439460ee2e49123611b244811a61846dc8d8ab272398ab91b15a54c5c93325a1729c81b156264c597736e458305011515c52f08f9765846dd3951415f404b78bb23ca28b923626ca089929a20499a4e2762de3b98b171204a997d21a29412a43a8a1161ac6992f1cc4c91b0de278b094115756430493ade5dc4cb365fc47d2b4d40a64084d9470408872fa3a98258c498a10608ea56851a720ea2e8b9163244c2822a8a0ab4d5910e6234154590772944c91e3383a81bc8746c4a8a78ee4e4a682446f26c2452f2d60455fd3b0f612223c4a93b2aca711b096a9e5f4468a7a6a439b534a6140a754499a6a7144a85d372a28434872fa2b4a0a7621aaf9390872e4434608d9176978c51b44349a87130a24c4c8452ea08aa290118a46c528b511e29a9384695a2acbf)
(br 82
(k 7 29 0x459454855b404a39450e21cc468511365ec56d1f2de28c9d8a123c5c84597611e3b8851514344345c87b11a1cc3b96f2b64cc6686f13234c488ce09128cab0f21762443b9261412ecab92727a132a293b2721bc479210ab1cc4d4cd2ea4041dd5114527c2149097228a3c94e14e5f8808479162e45f96a29a4642455928229aa989503c93e282339021d44c89cabe132b79010ca6c85c565232202a088b18a2ed1b)
(k 9 31 0xd32044cca893914d03e90232a6ca9e27c97a8232a0d2aaa4e1271d46c8821761f4af98523e21c46c5d94eb184090a5080b5952aa2ad6d2eca791b1161cc3489b0a728eaa92f1422b4a990d25627a638ab13e194c102ac951b253541272584b897914647c168451821424848691f2723a9510cabe829a142a78ea4cc868612ec6d4ad8b798f554d094d29c9589e93e2326c8ab0cac0891095155484cd03a902ac82de1f43495907d4b4998ab2761041d5c111a4089e9b25545c48529a43541272b294516a093ac26641f97646c5585088d1169d8af853a9e404a996f3a21769385d0a1234744ad25e4884792f2de4ccb503a91e4cc5a96b33e0ea14e2ec96aaa22c3049b12f2d52708124c4041426084794e3a8154a12d44d90d53c204508b50aa4a83984a91e29c8d161142bf81a43d8ea4ecaf8a699b2021ecbb1566385da561015e4c297d2be22c5d9572aa5c45bd5127646c408912562acad12717953c4bca7961156808cd96abbb2a06098e508509761425a8609221a45582854f2362ac4d94e66c2b6ca93b29a585271ad202bf8d4a721224692b1f41f44589508f4ec1f9992a62345445d90e66cbf89b18eac84a91b047a4e11e998b50ce2842f97653cb28b09161766385392f4842ec4aaa20ea49cad0755fc9599a0d622c9595f1012ac2b23a9761614ec9c810aae5cc95b2e142bc85d8ca25449d7d21a156a98ac93d5944f4ad12d2d49f0a132a684bc85d27a0fcbb8ab3326d4be86929a2d42f2a7a0254c2448091a5fc6699b2564e51f0ad515351590cd16a9a97e05597627d7116a5cc3097f25e57c5692b17e5e49c91f2e4628518a296f2ca1c44099a2fcaa86723643463847d450455344a87536495840a5a0c219581075284808a89592669a84f8629225c84895a29a5a8478bf27a1643695528a15ab893521a4cc328b550499)))
(br 99
(k 9 32 0x3644ed4f15633440a6223c508a32366149d9450794b48a96524a0d95653d0ca164284b51672e414c5388f27c8c845497a9e4d9320a7a5e1324293b29c9089e9010fe594928d91d42c89793e14e518559822d54104d94d28229a2825649688123e4c94e14f504a11413042655f51c5c96f56c1fc4c88d2cc25e1fc46966282404a70992144f8c11722d4a2a4e29a9c8c7852ca794e62c7528a4ec43853ab61824b443a4e5e49084c96656829e5154d0a2a9a53ca324a4e4d92b62cc1026ca7a14d1464c957182808b515a2e48aa560ea28e958d9276534ab89ea4e464a29252ca404ad97617615a11a5087f1764e4978a696a0ee4c4810a32e427c4b4a326466a565cc2ed5933625e5389e94d5ec24a95a9646c1dc5695f2b20ec2f8b5097a3e584de97532e46ca112b334ab0b185188a90121d2b2f24e4a695910216c2ad2f1268f8a71392564548085329eb98958ce64c8db1614e57c53cc2955316565015dc1fc4982f16f5cc5c8cd2b229c53c6d12b4545d93612f2be4c45c9592eca597b236478479390ad2ec95ab6195544b586921a57cac9411765849c840a9ea293b14d0404abadeca93b56c978539b257c4c84db3627c9ca4e13b284958b78a74c4668b528a2e456895aa21b25349095916a2e4539cf24c565152722724699b2cd35)
(br 95
(k 9 26 0x4d9b2544a7aae59c9e92223c2c4930369628a9010f22141566c93214f10a24ce52b426a5999a1ca4f8c5072ace99846c6996d2965643f84f54f2e65fca289f26c9c8da19a3989c9721325594e0af9ca3383399a5285c85c9b2194a98c513e2b45288f23621a4c88d8d959c59ca70b11325588506c8fe1c49089f21a23c5292d50477035a0223c9e8ab94146c8a89b0d327c9984d9665a84f49918a1773642ee6cae21b2ac88d90d2d4568b39a658823cb528a504698cd13228c4d89f156528588d92c64e4b592b2b2ab85c5774d42645c44c8da5042c4b18ea4e45586c93e294a74fc4acb290121a4fc9e8728a70588a713228ca594f62c4dade54d671736ac4bc9f15724c45933534ad8405351ca594b89450394872c44c97252c394a508759c8685899615732c698ad116478438d92ac5185a87f03f22c4685c9b21b2a287521a2ae55855ace16a478398a61791ac80822b560e29594614f4acd31571624bcb1a963b8a283c91e32c1d48b11a0ee8682d47713e4c8589b210d1dcab08d33451a9a17207710e7288f116364b10d91724c84595632c1c45699a2ee5188e21a0da658b90d92aca747c294665592ce5b4b088d2624e4a0823d0126219452a6627c56cad10a0ea5185299a075654518e61326c86ca8a14a264a723229a264484a531416a1caad8cd23cb59672822144589aac2234518a71b29e8588359b25c858c870e5654dc9a118a5fcaf95b46d27)
(k 9 30 0xad18258ca393913e5cc3997f2b61e44881ed731464ec28d5b080ac2a79394d49787f10a0cb27621cb394f28e614c6ac25f44f5212026691904093323c4697d37e53c3f92f0e62155905553d202caa3626a868b928a36e5285355b2b22e45289126427c8d98a14d4343f83f28e4649888518a514a088693246c529391726c853547145434528c51721cc8d9352c64e49787f202588a7858d951364ecb38a6a625acd0ade5f48091907e1dc4d50d02327c4352f04f5614d4b3afe5140ea9aa36314b98b92ec0d908b1455f175102a683ea0207755cc50ea0ae4793d0728aea386c9965282708e2960ee3591515a4649e92b28a4c81acab972c38ab83b92d54451d2f2d610c6088b09917c4bc968655dcc588f196558458114ab2348707728a16c2782e4d919a1947f15a61ca78569164f42446ca2a29a4984ca022020e25297610e55c7512f1735ad5305c9531dc3706093d19ab58bb2562383585f2a6534a3051a8a2983a8509026580daab976264c587314622c8f4d423c4f93510e204316a2a9a1a64f41b05b0ec55cd91960a6468b98ea5ac2442b4209a655ca89190d31dc254cd202558488992e43d83683a93e4648094712a60851d451721d4b589928c232408ab0ab4cc2b48f0751b4bb29c53c14e2ec3f1ca2c428d010b52029788b0f63b8410bcad61947297328a2995b14d25aa38cb1511965152b2da46451ca507712f51c6595b26669c5891923c1dd674351f0a70488d6a597729e59c4354728a0812325384f87e55c518b12ac45858d8b1422c4a29ab14623ce999b29e68c870a729e514528b132c5c4ad1ca09f2ad3913549c2649b14f4944f4b314529e959612824bd3f))))
(br 101
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 144
(k 8 30 0x4d89f1062ac4798e0eab791b17e28c1a426d4f22cd28cd24e94840a6629c4885d11a282282638bb1221145a92d5545bc285272e21ac538aba522b45c95111a24c2e25d96f2aa08b13624c5398e27c654c115a2350153c53c910c733455d3327a9a855ccaa5230449c8d8634bb58c458ab2261291f4c12da2b424c8d31c8489113533429ec08bb4cc1425d96a29e142a692f156584959552a208b2ec3a8ab256694ba9552a22b49a8c131c26a5da2616a2b56d0bb2444cd094b49513d0a115a2d43a9392a633432a5aaae695292a22349790a0cd4a4c508f31e52a0e046cbb013d4f254a993d17294a0e394a593913e4bc469a62943f8bf10a49cb9a8e4fc9d915)
(br 163
(k 5 20 0x282569ca315132561ac478bb1012dcbd93f13f29441cb11074642dd2908754c8a8a717e46cd3)
(br 82
(k 4 10 0x20e29c2794e868d90fe4fc47d2b2763945f89f)
(br 88
(k 7 22 0x8f887176af93308753c1dc73094a6a5b840a3e3649517214d4e4bf41c41d2f2964548c91b0951b22845d88396353c9785da6617e9694b12b57c8a843a361511654b5070e6494a591528a20e9a91b5542448f94e2ac2ed29202868958fe4ec9f8e5)
(br 159
(k 4 9 0x2048ca9e2b4508638c2394488814d4a08c5)
(br 114
(k 2 1 0xad534c7)
(br 79
(k 7 27 0x14109502d1651d4458ab2842545108112a228850621c4690f24e4168b919a49cb54a4a885c91a2b449cc105cd4f24e2ac849425646ca021b24c817650a52252608d927a53a0e6394b2de1ac3f8c522a1290a14e48c9591352e41e4cd15a29c4e5011824c4848a9a8a1761d4c090110a424810cd30261c9922a6383713b5bc3f8c59931dc0aca6a544a989aa0236442850a728384291a45416ca71012d64c98e1dc3587f55c59d4b10e8f8bf)
(k 9 31 0x56929094a9e2aca715929a15653aae14e63d1f2362b29c94516a10e66853ca0902304aa91f2a251453c3a91b28a9a85096a1a50d05591e1dcab8cd2aa214459652344d4809294ac53cac881122594c08852642562e48b2fc2fcc5050a1a6ca0e1fc4041552566c8ab1764e54d1572f2234a69532b249c5196327a0ad9763a9594b416a3aa72146c285d9721425585094f19a49c6c88d09b2e41c485102304690b18672725089b1825e44795129e2ad45049a564c8a29512b52910912d12d1d4368814a5010ab4bc2ec608952aa53a0e0a89764a4978b2a9e5e45347d2ae334b08b92ec348795c45455911a176a286a45c9792c25658728a2765a8cd4e4184235512b425a9ca4e264608a8aaa18f1022a8951262ec2083f0f24e45c49c89ca5a56469093304204ab29a29a4c8508811264e4af89b09b2d41f8450d229c5d94d156264ac8fa8084ad1f2024a53d41c47cd92c652d3503ba3e8a8c68a2ae25446c86f2a6264b184aa025544690d14e8d826a2aca894d2ec12aca95502b8ea9a93909aade5582d94e8088509aa9e58ca990907514eab945272b889ea761324f49d8ad4ac2a255cac9451029a92b2024e4429262a613624c3791b10a58c9594222c9d8590da17c9c8832f229cd90d93044e4b791a17625a544498a72c65154f4a4176a793511a3050d41d41045a3e364558fe6389785092912d1451952524e52d11a9a894ac615a4c92a838609393025945a8b956415a4597e25e564d91354ecab843824e304bb96527abc97117644cb08b919a20535256514b19092324e42c6a6827250a5a8097111629e568cd1723044d53d12d264a889a926176a28a2a569488f94f4ec4042ecad1324345cab22525541154d0aa6c86c9550934a48d41c3f91531c26a1b21b43095127a594bc93505d95b58c3d8932565c49c9512f232a9a8ea2d46085c4d916a4c8b3a524ecc71161a686a0e21a998c514e1fc5f957504b7))))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x400000040106010000000000000000000000000, 0x100004b1098000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x40106000000000000000000000000000, 0x4100004b1098000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x40104000000000000000000000000000, 0x4b109a000000000000000000000000000) := closedAll.2.2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, true), (100, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.result
