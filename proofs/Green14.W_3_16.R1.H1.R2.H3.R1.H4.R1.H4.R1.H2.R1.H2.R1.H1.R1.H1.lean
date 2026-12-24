import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000000004005080000000000000000000000001, 0x8d1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001004004000000000000000000000000001, 0x1c1049101000000000000000000000000) :=
  ⟨(br 121
(br 129
(br 92
(k 9 26 0x142d7851cbb47c538828d6594bf8d7926232494bf883126be88a8a14ec66c5d93520a4842fa2c9050d64992519b47c19c635e4a5840a160d647c5d90b0b248477ab608fa328291519a4bca593d2421dacd91d082ac29c866c9110622d250a09de4290b2cc3bcb9aa65ed1f272574909192c25245990f2e648cb297f2a61de48d9b26653c24d4b2b64bc85b1619b1192cc6992f186338970e214e19ca10a112e498ad28e958929390f220cc8859a82162248a12a2334908589213bc4748511d52c568958e22162827791e13548482a32c288596124655c205511de4e45751523a1a627277a42121285850712166885451f51c23d4910b08f3bc299732b649579075157284a289312e1943b49d14a5e4b0a6a1420928f83908e52c9d88faf2102929390c61de478b510a5381c84710e1a22a84090a4e447966ac81a6528b10c62349707212e2053508111c594418812a64149d8cd0724bd7708314a2ae3588f27c27ced29e16a23c42d3f1164d47694f21e55c22c9f08f2ec8705daae2f83bc8711e09f55c672cc4e4909191da41469a4e1065049c93529e3b43388b20a4ac9991921e2cc930b527249ca98d126656c9792b51d43)
(br 162
(k 8 24 0x59858a0a29c8c93513f2b42c5310ed4944989a9322342344f93f1121f57d11a4d47694327421c658d727e4584f99a5844284e8b111913a1a8870911f4b08324910dc174cd0792544296634c12a4192e1664d4938d3264114931430930f2908b0ab21f49294d14d464b506b96a28632c45962318ac95f2ea4cd472042cc204b124a6885a82866b92e1ac69b023024592315752c16ac0bb24ec55ccb0874bc4983c94f23e16a4594e286b58630a73447314711a26249425e65a4e3446192112151c35c732b222cb10a715a7689393224e82824e418992043b8932b252c7696647c8f02e9625247688b12e5d84c890897204928d11c52542d4891225444e9312321668288299a0b54549891920ab284a9760e22ca2484ba0a174988cd08114e9282e8fa2444c9620ba51c498ed2462645d91a16b264318971262ec4888d4d465)
(k 9 26 0xef0fa43c9390b2ca14328258887aca49d2512530c50caca0a34cb88c4aa2162595190a520a42820cb329c28e688c31c44685187914e034b88912661668288d0e29a85388d3b430a588659da568908712825a892932047a4e589432ae15c5a8d708711e47c2a247a4e13e2384faee2166b851ab63596306b52c20c20c8f29e28c3bc5b2c69d82c45b20a4f4909312ae2d46b9432741466b90f10e52c53c8f22c16c459771dca387792f06b1cc938ad28e53c9a89d29c1ac6b95b07126a5448795b1de21e539574ec9393f28e286458762ca52ca6941132132c390b28e4744f9a627e4d4bf89d3365ecc395721e4cca392f2964ec459860ed1215f52728e5daa61460f2409920a12ec348cd25e32c2748596643c49d230872d42d48792328249c9904c9532d47308f153454879231212749888d24e42cad1492b22349894124643d4d0b34642cc489591321747685694e33446859899186518bb4d53f4152712a2849e9572a65648784f4b314b24e5cc1d8974952f15932ca393b08b2761dc4a8712b634c658a120a91893a864cc43c8a9861da0b555d43186565210ed22a30ca70952868c88d0abab250c9094724e4653520420c3e89a94e104388a112e2649c93111a2b4c91352422650158416c23c9a91526228c8285993a464a386695a32487ac223451cbb25647493)))
(br 119
(k 9 24 0x47c9709d1624a44c84d95a938c3ab62d65a894a723245c87312725233816cb30d62d4a289319215c9f8672b69687713f2965b83fa8e28e4fc939351274a428d8708f4b423d3909312e2d8278e61a28e97625254c9c94517226d2b0ed21d2d49c9184781f2d44b52928c2cc2cc9b4fc25a3b4492b44fd450b51cc2969186b2324c4ab96e2e4504768564794bc3e8b71264b8418ce0b50b549c6b34c8f823cb109f9626b9271da2d4a38671a69989684ca7e5c4a395324e2a6ba8d34ac4a4598599722d469a3a12c7692149c9c8932e21dc5151316e474ab89392e26655cc3a524b46984cc8f47c484254ed584399768a8af820cb725c95a764dc458a0a924cd592564644655712525cbe8ad28a2666486889995a9488d04ea52544b1133474334979192e40b79ae274ac89f2864749794f2c53319c25d3104da5a2c4c891f33e2b2bb89699a2dc8997626652c5c8b12824c44b91d226b18ab85a85b22ca584196623a2dcbb29e4bc89a7e1fc1465889fa522d4969631361cc5acad1634942dcb31252ec8e85a97211955c9491d4cd151372962b4998bb0fe2e4264974d50b)
(br 104
(br 135
(k 8 21 0x5b92d1f4488a51322148112a234244cb0971664e8598a711a1c43285716e908214b3122a4854c7359444d390b7474484bb05bab2584b891d2d431622c2793f12e929271595bc1e8952e24742ca9291f27e474a492d2ae5c4beaa2588a994923e1042b93323a484618713122ec58a0a1020ee3989513e0572148e976524488ac8c1a4a5883c88b1942c49c8a52922645f0db976525610b12ca2849a93a2d40e6a184c9622d45b85936e63c3b93932c4d4a71211624e49a9f69b83a8791222cc53897159274a593d1352345a89f94a2a64d4ae9392dc19c4086511aa488293d13a4fc8509795d564b109d16225c5393923a294229270722345ba425c8928b123a2cc5b99910a58531)
(k 9 30 0x8f94964527262494429610e64dc4749487f2fa2dc9a89111a5d8a79711714dca304aca7962c898328647d9f13f23eba8abab623e49c951274bc1dc4b4b352c518ae294c58992c62c462c731634a4bc8931665ec8f8c38ce16aa292f13f25a4dc8706551c41851a962962cc9d06b2044b42dd4110a1e49284195354457c672421664e9390b30d62b840b361534a4b50831dab585447f5145052b052d2928c4e8b762c28d370b332c2cc9498b2ed2744c1cc4b49ca3e23c475270b75144885b91a122658469392ec2dc7516680830c4e8b70a52d44849296223e4c97544c4791d2624b8a193712a9982d521162624a697723e62caf88f2ae5244c88113f4a49593125e48ca294f26651c9c9f60bb12e62c19cb344c4fd59033a26948fb2ea1cca491d29a1369c88f2ae1769988b2e44dc5b8a70420e42889509f2c45d57b0e2296a389fac61168f8328ba972ab852ac20b9714b097648c23d8907f11e518528599422c48ea5216e28ca496124a5bc9185897652c7312108f12e2c57524624c2c4a30852425d87126a42c9484d84ba8624458a4a2ea5384297524aa3a66059a2653ca091f28aa88598a32c4a192b24225c50d3713f09f2c4504392c2624598512ec5049f8b32e462501065172208a6a3a31619c58450aa24fd290bb2a29985983f9252c4cb49d05))
(br 89
(k 9 27 0xa1aae4bd0b28a32d4b2e6334959390b649491a5a25e828bb2be09fa164a42d9232c64e52d34e664428391722ed1f0b725e29c6b8a311e20a8f93b2be20c5d9574840bb47d0b17258cb795f14e48c9c92f3ec28a4a45694d2fa584a997330e21c7d9350fb48c41a7e28c5d95723a23c858fe26a4644789d10248d4f14f0948feab83fa425bc8e91913f52cb195f0b998b23a32d232866b894a7630e978a189fa16a988f14e11e28cb713f13f55cb595d0ee3ec8596923262caf92d14e25ea9a56192264af10b2ae5c8b18af47d1508f28a4a45c89d13219c9c92d13613c8f81f6408b94fc8e89fa9662c4c88315e43a264fc9b09653c19c8992132c4c96b1494eca6889844d3f19c9292d42c44c9d08113a958a089e1421f44c91316c4ad1f14121620ca5a6a28244d190a4a524d4af10b4745bcbe93926a4849192912b5150509f9512de5cc8c92b2c61ac90895a2611c5a9150b60fa309431fc8f89954c324a0a020674144751529c4c454c898a9ac253c98a5a14b16d510810fa47447a0a20a52d6310b10b325491352bc4148f91319c4b52b12b0fa4149d13548c27d21202518a48539062bc5b93b08e48ca589b2165c8244c90a094d324b12460fa949211422d48e8a51724d4bb49c1fc5b89a9052fa5bcb68912ae2649d11f21c2dc470b552426a6695d1351da9090525a2bc2d95109e2ed6112113a5344c87d20a938a494d27e13c3088516e414ac8b119c274a484ea4e538648674548e80b6a98b514a2748115a475191274c49c8474871024145085b26a2bc4f89d12220c2a89313519c3b8a71353b419d190ed2ba54c4e96e16e54cb12e50f)
(br 144
(br 79
(k 8 22 0x11a27e9291d0ba3b44e5291431762527dac223e3ecad1968a94222c2792712e1cc274af2724742047d89b14e56c3489c91a5c8b092324e2ec9d8b923e4949c96a2c2528929960e60e67695a2b22b2db9712c42d4578831622b44e87d8ee15a6591d1fd0f0b507f2eca08a71962b44e90a2c2518938aca3e35c9b91e14243c5795113a4a4468c323e2144585da6a6682345d4812e41cc9d19a24a1c4b10810fe358d317611a658579da23c5285794619635c930cd17453823ca710e14a4a89b08222423ca10af1c44d4b90fe144669860732ec9587124e1545189328a32c4e8c191e42a0a0e62948e88f1962bd01)
(k 9 24 0xbb1f615a89889a7211a668578ca6244dc569335844285894224c15a2c5130c358432d0f10a4e89f94123251c9d8a324e4bc6993314e478ac93f2822a6768932464ad151410712c5451372c22ec5394928214a6583995e1744289328a2c505029c732264aca298618647a021620ed4548984521e1e4399862742c28791308a174b894122a2143c88319a349450b148c499012d4454a0a2a4954314e2dc938a32b6af9872464dc2c49710a2dc5a8a55d42c4cb09725613f25c9b0d65c8564a347c32c618a197213c9b8550b64d48f8b18e67d832cb1146584528a75442465893a12e28c498951861e425cb916a8c82985d1da1fc5189516a2846193713a14a7d9a61da2325388913647c564b11962dcba93514a284a889d6249681962c435af29f8419f6624d78afa4e2be9b841b421411362e4acaf229575049a7e2d893b160b549ca323e1cd1306194a186588829252e46251f0b13ec585710791742e48290a1252c44296a20aa48284c312647c4488d14a274225890e24942d89b12e76a1e4091d09ba0247420c54d8b0b7316529490a115c2dd3515e14a5c89a91a3129182e5430ee8e8619960822149d092aa64dcb143c6b92b2525042dc8f8a18b116f4ad3f15728c9c8a713f51c65850939232624a38b72ec2ec47cb934c16e9b93f52c2dc8f9ae2521ccaf0a50a12e45896d3122742e54916e4fc578a743c172a4ac23124dcac95d31628658a4626e43d1d4148b))
(k 9 29 0x1f62e88f094a16939250a5414578ed15a1da5c89389490547c928d71f640893246159264408339722b4ba8ac91e47c2048d0812542ee949a619a498baa3a3b44a52f1968a899845a3e4e88589d2fa0b1494812621768e8a49721028aa1e10f294518bb2460e256896a261769987d93a14ea293f0a12bc2ed4120a1769387d8c34c420443cb91061dc56caf252514998d715d2662b25293f15e48c949451ae7d8668c34b430c43c7329c2bc9907f13113a8795a26643d191371765193e20a55c732924949b93f12e28464ab21842e4bb2624a4a394f27a52c6b94128a464669163124bd1d04a98632c508af4045ba6a12714314e5444d5590a7244b92ea5149488f23e2d44c847a024549882ed3716a23ccd13722a4a85ca3228c9f09244c5ba720b71462a29b8a74b49793d29648c2d51513f22a5888aa4e2b4928af057a4e829312522e44946194124e1dc8c9154e432c30c418a327e8586725a29c4fc8b15a1fc698af099a167d9231692be524968fb2ea29c4a4d723e49c8c9314542144148c9724dc52a7210210294a5e4f8459312323344294b24e29c91876a2a2bc829291723282e5152664d49693d29612432a3a15e285130d7882a7249d374052b))))))
(br 101
(br 129
(br 162
(k 9 29 0x1ae9a8c925e918a897e1f4485271351944d50110224684891ab21234d52b13d50c282908c949466cc28b29028c84c91e2264d48c9852b2a38849510d74654d14345455992092589130c95d49f8a6a6651c465931895642752314d5b4688115352044d5011434548493d16d246465211192024d5410ab13a3dc688b527a2f8ac92159c5f4999492463dca09752ce22c9e90926427a202325355f4c8846a829788ca4a16259c909011324944fcc91355a52745c2628b840a4a24a8495113152450565123564998919692a2505351352622344789f10e4bc5f93f1569385889d12a8c89f8f725e1fc5588d0f725ca19312ce9582e8b52ec2650104c95625c4087bb020e6b587f27e122184b115f1023c88b91a2ecc942c166958589431562cc9f09d0f42c44589710a1c44f9ae10229c524b132420458a9a0b1274274ab17ea086112b11927cc30612242c4d108f2ec9ca0a09d0d21fc9f18d21c6484e8e60e2b384f12e1842b4910d61942247d9020c63e8849321564782044e8fe5985688a156264a08bf3442cc8b0a3a4257cb508109f484989350c23449c9862eced)
(br 176
(k 9 28 0x2a88524262c1da388518ad264908690ed2049d07122c28d1908b13e3f88c8a31ae51cc304c95a2486b8ad0ec102518e612a49c1274bc550ae1a46183f8f22649d14c618870ba1a4848310392643084126257c5690122a858458c693a8c96603f95a7689119231809d2cc18c5f986114359029a8ed2022326487d15a214a709d0914c48d0ac8a7264d103e895216598ac9322354d1350a70794d4665430821c49d27a30c2054111a51c9c8611a282826a564471162423984e8fe1547696614e5f9472023284090f1ae4042e8a087f264b505984f90142c5f93251c518849da4c427d212a212727d051474645384e91a4785c53515a464859272125341b85d08a1a4122929172325d4114f7081424809921da6886489d4145d48d08b883324a58851da23468834a4e35859835a1624eb394b2be3b4a39392464544693215a262389050d2204688c90995644bc99aa27d83f89110a51c7691e1023b4b52ac414bb)
(k 9 26 0x5508e8aa9289113948c4950b13342427291a6224a28c9e83b0a2528c2a929395909cace214bb8972b25fcba95129a42d0122a1091a293925186564ab97514a1025391516a15c428538e60ad4247715112e30c5290107c2fc919592741dc3ed57212102cd8a7272454b6884a7a2aa5e2468c84c51d102324ab89d20a4249e98f1da59c8a919246a588493112227455d192d6494a58b691a4f45d438880a16c382949d4d5170c926a4f4b897f0ee6148e9152425d49c893a02342ac93323245ca5a2622e2628c93513542c8293d2720ee26452a3a1328084a9710b24e44696509e474910953b42d442c912042968ea267b84b88b8898ce56846a022045888f03b91a18ca507f0e66887d93223a282929312022649991521645c8c92231a5c4bf93526666c8092f1753446189928c58c5050b2d4216488b508349c3f87107f2644f4a79da4150914109549c49c8ba625649096d0954f44c9492964cca395f59c42c294319221924a8a305515c4688f12e15a3f831ab212a58901132262484af90126a23ca89192122c44c8928fe44c7703194a264b50451922d44c9027b85049794907151cb393d14335d2129e286988911210d25449f8392ca43c3a9172b48985d53142c312c29172164bc22d434d42a2829352822b5191890ad50509084a5e2c4689470fa5d4b588d28643c76917264a1a8255c939792664fca593d13257c9a8b193548c519130634144bd210aa42450ca793f4648b8485436344c443c7538aac8689413b5252757d)))
(br 123
(br 104
(k 7 26 0xa38a3a968b927332574998fb2a22269490b1068593126a5743998712e5cc9d88f2963ec9e8489dab188ba5e25e44c93a5a2523ec598999064bd450b0a4a82848a6e21624509049cb316e59c274af0b725d172a225284896a1620a42d3709524a2cd1314d4c52b12b2262c52109902fa164e9472762244d88b12225cb285715e2545f88596a17e9b8450b34144682fa3994b25e4e89511658a1e2269c8a292111a4d48989b1462bc3a90921e41501)
(br 89
(k 9 35 0x17f5044fd712c64f49691d26655cae84899260c4c93d5f49f96b0b65cc49d4b12644c13abea3250c308811162c517055a2e478be9132667685f5334849c897a022b245d0f1830ca2ac47939192404a0a0a1174b4928932025ecb69592be4143168595927e32447a5e4f45b8a5a1e544325272725ac5c48ca8658c908ed14b44d6f10b25a44c8793917d484fb09d10b2260e6878874942757f0f2254b88c904e8ea21c3c94b08a5685d2022162ac9915713c275270994742454d0754e5351710fe564a68a312d2ea2954110a2122149916a2742acad31a35cb193910b16e214af97311750cd493d2665fc3f8fb2a258c9c8d726a9782647316a274848ad1ae58ca888562445c9994b27e5741595127a1fc309091ae214b19395244fc999352be3ecb189d5dc42c9c8ad4942ac9990b2ba44c9f9350ca5dca089d27235cb1a4e109286464812ba102a493109d2ba9a93943c24e4091741452c47a020614bc3f92726a15c8088f1064e499a42b08b188328642c4147712f2bc2148b226958214a489aa4e0ae808691434c452d9b0ad485171a3504b9963093a8289890abe22e999510fe2269283fa1220a22e6489d4644e43f9f6102156649671f65ac5b95926a574b08870924944c8ad0fb2563c89890a2d42b49d12b35c35d050a18e64bcbd87f10e494a78d724ec388cabe85a8a27e07f4252b12b2c28991d2321262144784596e274b693324e2b490a2e22e2b49988ba3220a4ea9216245c13d2b4d452424ea796b2264cd5f22e1024e88f0a513a5583fa6a4ad0b04c50b324265352c67d8899354e529)
(k 9 26 0x3b445812c8150d212945587d1928282acd714c9d93f02dc8b4ac4c8ad424418978e617e9387692b1622d44589925a4a84589792b30264c569391064ed0f1da9a8485051dc20a90a661064cca190f3ec50c1328792aa58588319562d44b53f10e2fc4787321e858ed4d54727e43c488a50c2214ba8b116a4ec952562647d88f2b2424929392521f5132024742ac0dc7310a1942b94730650c318610fa20c4c8930f21565f839891274244534752c42c4b50912bc50d2b0b143c50c50c4048f2dc4696f0832c41cd5b0a51922345f8b14ec1622dd434ac4ec2f84512a2448e8a524c2444e88d1432dca08a0a022869d8588ce51d450831927d8768972bc8b1130b54cc4cd310c62623985f1162bc958898899562bc4993159c4cc898994d444c6b0731f444cfb1331262bc831dc0b120c8f0f2214b3855a2622c1f4730ab18c20c59cab24c22d2b0b716422c3e93a1223585fa1e2ce62c99894a165a8859f61262424a44e90623ca59450e62ae514d094920a4cca090f12a4ec93a5621e5f8399621d42fc910993254320517)))
(br 125
(k 8 20 0x40a523f88b12a17646894a4a534a393b0bb44c424b31134e448498a1e22627c688631165349894727e4e4929da2120fe82a464b44851513715a3244a8b1132414a094d10f4bc8aa2e0d1454345230bb11e5289d28a4b44092512d43c344b51234fc162908ed2ea594a093d10f4544953f08d0e2949570b12744948128a8b8af890a464bc8289727651c8ba260e6274ad50c5845788d0714cc4b42bd2f52c29690a0a2c2b1889a4626445d4d05511a4cd5702aa429284e8fe29e22697a7226e4bc484971375a45994d15a1594f55d09d5e4a39330ad5445259315d4b445c3d1764e50f4d42c22b4bb09d4a49292f092966478c302b9764f8d712e1762cd170a489f2042b49709d2c45a9151062ed0f0b32ad0b)
(br 135
(k 9 34 0x4f4ac94a14e264b30ee49c338931232164f88592e12626a4c97e0993449b0c92b21343e9252cac6859a0a2ba458710fe20a5648503594a5b88d0a70612cc4188b0ae2a850d1712a5941f5232d44d4829130e2525210970bf1629284ba0a20a0c892840a0a1e8a192f1cc9986890544c9d89282925a24e3c9712622444d4bf42c46845cb12122445992b25a32293932254464a885aa424148987d26238830ca526a0e211840a0a0474d4bf13535c484b52161325b81092724a44c49d052cc2945f86911a485311330aba6a4087116a2dc4cabab08584898930ee1fc0ca6a264968952e2494849052b222d2312109f15f2cd0535a254b497128e42c9993b105524c296d1054f45f87511a1c49f8909a24c4852740b10dd3514e244908690b1264ad27247413a5947322a579272a26ac9681db0e2fc9517612c2d84f16e0b6983594a4909242214b7a2e5dc969312a251c8b097a6a3f845a7e1312323994e22e858928ad26c29418c2ecaf24ea193927c42c9292d24e4649c981242454b58af27a20aa3b2600ad1725e2424a8991cc4fa86ad8908ae9674bd630b794b27a4544ba2e2048c949212484a889f1ae2ecb190b4ec42c5304092e27d331312164bc770a4a9655c9c92127e14c969632761dc50d872164cd1d13544c45c24a1755912a1c4b882553552412eac932a188ba66266414398fa07f2c43e8910a298898a762c2298a890544c1cc829152164288e9432d69c847539164d10c316325e265672664ec8b90b4ad37)
(k 9 25 0x3884a49b8c3266a592b13e18cad9234245d8950ce4ec8085d93f454424585051024eca692525e50c0ce8493a2862ec8f0b3405270578bb4542e24a9624a48289d10222c8d0af2869a8ab4b48110650d3517e19c9ba6612e848648ae4f827d3f2124045892d30c58c9f8c624a26a8c8ee18425c8516e2d48a82ad6727e1629388325e50c4c41463e8c321226d6727c3b825d3335c5ba56065254bb12723c4cc7304192d60cd78d72ce2ac55c770970b123c979051592ec2ec56a2612e958a6a3a2fd3313f0814cd430ab23a23cab9872e24049f8bf25a61825c8149c49cb70bf1762ac478ad1624b44152727c49c6345c1565184fa6a2dc5d884a6e1dc27d3f11e3f843841855a2e61ca492f27e9383fa4624e4a4a30ab2ea60c2793b2f64fc5b9232864acac92f4b43524752722e9a92f202938a310e2ac5699b23a50ca789d2fe35cb892b0ee55d5f0831cc45c4a8589562ce898518ae5648286ba5e2fe3247711e1ae2789f117474bb9230c922653c6ba4e4acaf93f4cc664968938c61d44383e93e1069f8852c20e65688bb0e4d49190916a10652976598ab97126213e4ac8e8b308e9987709525a5d82aca35dc1ccb8a2e176c3855a124fc454849174a41dc13c7310e2988eab62e221d2f1091fc11e9f96e25244c07f2aeb798b2ac438b51662468eace2525b8bf0ab4144cd3718b166b58588652ecbc85d8b193e5245993716e47826a48c3ea9218d672be4cc4199f226414528b7166b085587f40414a48d632924cc438b516638a4796b0ea4a45ba5e939a285939)))))
(br 91
(br 133
(br 146
(k 9 24 0x12d50ca79531ae45a5634c8499f30e52c9391515a2126488120ca115748c978991561dc4da5610c53c4393b26247ce59161cc4acad07345c5fc5344cb1aa58a888b12b49d35039a5a19cd72cc2964a4b312e4dd1d0458f745d6308f12d22cbb1511350b25e48f9722a29689d0b3284c88c0a96166b084ca5e166849311764dd0f0ada824b4878c925610f4d4a0ab221e3248112d46458d8b28a262514508c92c6474aea4e45452d2913b167534a299111284841457176324448ad2ea388568411024dcb18bb2ea3256131c102264a310a19c4b8c719a284224639922742ecad12f4ac57440a8a2c4256b199515a5f459a2a1029493512b0852ac4652915a2b2ae8ba98e4c4262b188f18ea084f1167b83592913a54c9186725e2c49a91535c6151d3bc55c43c85045a56584f70a558c5088f156084a56529312861329491f1424144a4b126e5189391526e3dc5f8710ee2c45087310e23c8788b2d428c28cf715c5649b8f75d420c5192722650cba95726e45c8f967166106ada962562ac38875296534b09312521dc3988711e26c2b98e0ea414bb07b9462cd2f09a9160ab49d51474d1)
(br 151
(k 7 21 0x10114a264408d14245f9465149a93f2964b431d27063a2625a519233248b8770f70c91fc6392b099274b30a316622a23cae91716658c208b931c730450c25d44c89b16a1dcad1ae13a464208c72c64dc2ba1e11f26e5c57513a2843a8598ae2ea8988f26a264878bf29e2d4d3)
(br 171
(k 8 29 0x12b22d433dca29090f76bc22ccd10e25a8f88c851a564148f93b2ac53c1cd1713a47c8493b52c22e7bb0e14c15a5994f14f21d230a326a21c5f08f9164784189594f1922b4b311e4047f0458cd20c5689d4fc2cc9b12d35c45c959011369382ccb09014b49186720a2049a92b1dc22cbb0b329628d1508b25c2ac5050931661c4651d0a325c3dd4320263813647d412b24b4a292931c535270ae4749a8b513235ca79234dc35c7b91d2a62b4669631422744289b0ce212518968f74ac52cc71094dc4ad1518325c25ccd9873264546391d2a64dd3f11d08b4a49a9620a54b4bb3bc2e48b9090b91368c84393a166b098b2024142b9150b34745d93743c20cba893a6e4ac24e4197527ea886b1633dc4ad0920a1895648e88eaa2878b39051464250114125a47cc095d0ea24e5d91522e5588e97552cd1)
(k 9 29 0x9684c49aa1e44c8c868a520e561097454638410e22144b51d16a4ac5c4b09052ca25ca888e98e565750992528f8a58d71365445da8211621e598ef10f1dea58971a245429696946c484a48b16a575450a353c26a8789490652ca288f2ea4fc89a2e0879325997525621e10648c949a54ac478648e621c778ba8a608c8b0be2966384c8d162c2a239b261322184c946136b19ee1664544c9412b42d4a19270c73bd2d26ea09592321de278812ba60c9a88f8b19de4643f90635c8082ad274ac19d4f0a5916a28598ef33452c93a2e16a26c9a98310a1fd3f12e24e0e6588c70ee22c4a4cd2ec1169583918e60c43a1e28250c51a0a14b2cc878570ba58c5d9a131614c49c830812522522799a28a4dc94ab241431c7794621e918949a28485988708b23a5190521243c5a9a629e0ab2cd2b0b33bcb0895a461564ad310b950c48d290a317cbe85588158c2cca18cd31c2cc6395a2a62cd0f1512469a85988b12b14c638430be1cc4f0ef052a1e59b0612b25a419a20a54ac4698b12e264bc9612622d45687134c2b4598810b334c8f3dd4d))))
(br 137
(k 9 34 0x1f45c45691d5049488ea422eaae8a092942414a35a0a11223c5313a50cd11324dcae94b0d14144e9211da10a25ca117e19c26c870fe2a6419472464d4c585923e4ed0f12621e2ea979351263444c9020d131c5ac3988734c4bc9316225e43c7f29e2524bd2706b26c478cd13b274b302953920a2768e98e264918b513a5188e92f10220c9083588911e25c18e9791d11e5088ea42274409a62ba4984d9da2d419c5787f0e62c4328b53446322e1392be485290688d6b595b27e66cc19471430815049f89d48ca988b92113928d3b08b8d69a86393934c29e94a560ad26cb10a992930e544b99470a6a094f4742cc505173360872cc448690e22651d16223c66ca313660c26c518d322e91847a764852518928212643cd11722749d88f3b4f70d30851ac4d93711e2744983b09b13a10469883126638b5123484344af22e3b88e863863a565754111a0929664289914625c4688f34c34c7108b98eb084252f5c44bc3107b98e24c4694525a4bc76a6a1daa8901050517495211231dc689532ac0959a294863a5e9c94f1390ea15a4c8c92ac325090c727423a9c96a1922b4a892e23a4bc56c972c252d3f15b3b48b89195f0c720cc994b1569d89c8af9ee1ee568c5a5651c9789698e2a210d1d09b4fc25cc912b19c1ee474ab2124fd3b49457c4b84b91d20c4bd6313952c5691513a4fca3a86778948948c94e4429452422c4308ad2c61de5a9352c25749588ea4a4dc494ed15e42414131d1d2c24953f24e2728292322e34cbb)
(br 81
(k 6 20 0x94a124e4a692d2a649d2b109324ad91d05298e808ab92324e256809052ac62d3704b52c48c588430ce31c76929454454a59ae2569d891a3e1a6274a588325a54c638d723e4549b91d276a18bb)
(k 9 34 0x15e4190932655c2990520248491a562fc4ad3912e29a3b82ca4e29c478958c490923228412d5745c3dc8c88727a284b0a9e2562b8ab9da296bb8aba3a4d44acb12a21164d43088ba3231c968571421628e961262544bb95349445d21163096a195f1174fc14d4acb588713623cf749c50c4d8770fa24c45945504b89692b231c50892a52162919212be4252b192585051214e44d49c825a9297d2fe246a193f2c448d21142ac9690695842c439a9a25684905127464988c72ee54476a1e20a45cab826a879672c6a992b1424fd2328a28aa19271ae23d012cc9b81cd0f13a2e49094127223c948c71564151f048cb12c253c92857282464559662d42b49d28a52c45cf70a531c9b91f1433b484891ad623c948974ec12b136424f726a2c44841991615cb30f73b43dc588bf0ee21c448a711e59439a0a24c8e9472721ee8093715347c504769050be26c938892ca47c8e98e23a9d8af12e2d4469a2022d231268b95f0ae2c41cc4b8a1162418a69da4d4b595127e4849c94323a26cab9ee77848c9da1e23c4689b18e2d44b8af1de8a84588e9de12b286879394f426cb124e2828f88ba463344788b92b1a280868a5229a8488f90e21e8297625605f0d613a2b45088124c2149b3dc1ac9907f23a3e9392be16f10126ca9a5656c1795728613c33a464b43992714e1dc8a813a3e89310227e3f8a74ac274d724e14a3984e93204f26d430854750f10e23cb316a2bc9d8970959ee5ccd5849a76544ab95b1361842192d27219c9f9430e67791f4bc4ac598a12b62349a89d23a21c3989704ba0a4d4af91d4845a89928e4ec4148b1062fca992706390610e18e458a70a52e44ed3515a5989da3e286b58b513218e9b898a561664e88fa0a132242959471064ec810b32fc5da1e0b34ac1ac8b52c484771431432424acb328a4a4989672965045350910547c8c8ab22a53c9b8bb48c43c2651d404d3))))
(br 86
(br 151
(br 89
(k 9 25 0x13216427cf72662bd290c24d44a89493254c3a8778b612a5189495326c7314949c324a10899da0d2948b12122d43189927421c428ee0632122644d8ed13a399220b1174146938f7324948591292e252899a421328982596a20676845d0b3ec49c7b8ed34c45c7d8c92a6274428b51da06c9523c34c4e8d724e43c5084c884a9a4048791d26a0e68189d1f63c87d95e08f1e45b0791ac10e4cc8f1f61e4918a9a6a4741e49d1361ac910ec1d48783ed352561ac1d88740c930770ed0d2284588912741d94d10e1343c8274ed4a42ba349260e66484043090b1cca510b1f62d48f1352968e8fe04b04114c8090a0fe7d8a491d25a8b9350ba05f1fc9306b8e64a87d93a0fe588990730d62fcb58931ae49c3f9221321fca4a120a647848c8512a5a9560a088f1a419c8b9751da104809212144a92d2942543583b87f294254a30a523cb58a11d40cc478630360ec358af144202478a31424b44d8960a54948b9561922947903c9929a8528ed17429247a121da4e8768508c214a9a8950ba5243c81b2443b4848c91424044d91321cc7)
(br 105
(k 7 24 0x49c6b28e48cbf29e4eca193723e14a2a64245389f4ecef21e3dc7d90b1361de9584f86b2d429c8488d2ac3b4498972e22ac7b8a716a4e85288a97e4c4508f72162d47da5211a3ec951351f65782c89290929a3091d266232ae94926a23a23c5314e13676853a1e142bc89d90f4844ad3111918343ca091f276a189d8962861ac479ee08f66c8e93507f50c2989f14933653831a968188f8410a65241157d26a4cd0b31c2fc284ef11e2bc99)
(k 9 32 0x2864ac2c9032563dcbc8b12e45091514e23ca59de12612c7713b1424f9192020fe27c3b92b45c5789511317e1fc8c8a726a2863187724656c5789b1cc24c9d9793164c45389f43c8f8d7040c8d10a1c4a189b24c4f92d2ae4fc9d89511e3dc3c9270fe2bc8f8d71ac33429456d13246484268791cc4792d0c61da5a8b11392e427e81a564948f864a1212143c849171922842bd3116a2649288f16247c9f3ec0fe45cfb4a448c89a6e2422484f85c8d73bd0b15d2924947792929a2547b8a19332724a4a524251c8e8a71da6384a81850b1131d44691d22a3b493819d0b47c14d2d1094045398e0b617e7793b13e4cd531ae216232779ee13691852d0322642c9d08f202474768b524656c5f8a71ae54d6f12d2723dc4f8af12a2d48e95329248c539354dc4e48f8ef12a4dc4f9151ae3dc5387f15e18c499532462d52b09d0a740cb108598e2165c4ef4a423a8192d2de4ec359612324543b48f26e4cca091f1ae4a52128c17e85885a124ccb594711735c4988c86310928d2b1334840fe28d0b48c9c8908a9a2e8086386ba6a9388ba3a2568a88b88513649c809292e257c4c84cca8a163b87f21213c8a92b28e4e48e95344c3eca7045d351143248b84a8ce7d83b8632923589284a1222889a8c92be498958be0ee8489a8a52641744c8a524617c4990923447d0b0b1132478325091328084684c8fe24c47913122254bf06308f4944c89549c2143b92713a5381dd0912729c238370c624e8998e81896866cc74243a8850e647c8e91922a42c9a8638a21ee8b8b913514c2c4a710324c9189197e778909512025044e84d2522544796b2d4ab)))
(br 146
(k 9 29 0xc9122a894327e21c325413021da988a88ed1d440c7b8d221e42c40c85226544a51752669681050b27e454388750a13b45450f0105413b50327214127d233022263b51d10313e348504a51922cc94909302224388c214a020a82819da488a08514ef16634c9b98118e4ad0b0f74a44a452945284635651095a440c639271ee1c4b0a722262068596912e1ccb11290ea2e42e94754423e428f73b42fa85a1e2064e4c09a126e2e48599929a7544c9651ee43c388a0a528e88ac289690310b22649c4f85d164668448621c47b8a092d2c4c8893ac224e77893a624651709ba124b45892b27e1ee075312c6684879372c49593f0b13bcc096910b4245c8c71456244c4c953424657cb11924ac9f96959425664aa23124c4a696528634cb4a761234c4a890b14aba8588c92c64548f858a1e3345f93f2563bcb4864aa244d33030ac22849908b992a38b2a72ae898869a2a1ac6392713625295858a1e21e5d8c910f47443d332761512cc4c8778ee4ac4f97d2ca5141752917245c2c49d10a2245f4910c9164638cc9512468ea1642413a2645386111e2e48b9621644485aa3a262cc96110a54410a559925146384e93113e2244c8312a276a06a4810855848ade50c31c870a32de4f8a18ea2a2c28d2a2e2a94113207da16588891813b4948992862a28f919226082cc887ad21ee8b93a17610e20c9d09d2441e8992525f8588ab1724dcb08590ee2246395327227c5050b192122a899a262324a98892d2684938b79612d2664c48b93026848308354442d332be2649caba9a88b88b8698a24d4ae951684b587f13b1a445d4710e0ef40c69881a724d4bf92b1ae0ea8a8768ef44c9683b51351d410a50ed27c4d8398d228c1a48714222831c3ed4115e2eced13628c5988f08513a14a418af16a22e399351352244384222e50851276c484788b93e294508a312e1fc438692fa2e89a8ee2c521)
(br 161
(br 99
(k 8 22 0x42c7560c9a88316653c4851d1de2165d92725622a8f9010d32162ed0310b43c43cf71840cca990b19218c2982950b26c878752067d8419152161f642c598754cc20cc92d614c808ba10b3ec8e93e12127ca088f0fb4544547ba762568f89da4e3bc58cb39761f69489b090a1e0d681a3a2428c9da09d9da4cc3a8bb33218c9a92713a8185250342c8c89d9a62163b4f711f2164f90128c20c4d4a0855242296768ea2bc3187111229a5089d23a2449482bc4787d8ce3dc832164689590b21e528358fb25c3ec9f45c1464d5031364fc9b92d24e44c85876a521da5d88190b226298a123240487)
(k 9 33 0x24c9f90f24e1f64185c9da2743ec530e62d41261ee3591e21c5f8af1ae4cc8ba064fcc19132e2514a690125a4648f8a52ec51c9f92d29a4eca29f615e2ed3511743c1a43a93a0872ec14a8191e858498bb2823244c8b125a1ac939455bc9504849a92aa985da162825c93f1143dc5788b97621c45cb913c0c681a562424e49691920247c899152d614c3398b2de3dc9593b0735149f94b21649c5fa4613a1ac11a8191e4ac6b91f09e48c58946087a424cc5a93b10e45c3489919225c7b8e623d3707328242c9b1210879da5dcb28994dc11d4725624c3394512e3dcd30b924e4fc6b9131468e92910312913226cf708c8c247c5242ca5254c3dd2d26a27440c990a635c43a162261d9391132169189496a29644c275033b43b442d294543dc819a62062d50109b43c8e8265031da1da4e92314a44c2642b2de16a5189da5217f06c25a662168e87baa62bc40c2650b1ac42c1ad031fc454bb096a168f88b8992668787b90f26c48c6310f2a6698e659842c16a23d1740cb38e64ac238858be22a23ced05a1263187d9ae22e5792710b2fc8f91d10b48c2168b89496a0e64c9210734ec938ed1422bcb311534c42c47a020b127413a59a16878246909f643c1327d887274598cd2024743b0cd1662d43f8af1260ec3392908e25c9392b1ac4ed370fb1ee42c9b09b12124cae92721e5248f91923a1063ed0316a2067697209726e859464f85052104b899a4e5da52324a6894a6a2d43991f04b88992621cb910628c9489f23e2cd1d1321152425da2e08f1662652722e44d6b12919a95844d293dc44d230b32822e481a9611d34d371132740494cd292a62924795d1462662c65da825444a5450b12744ccb916a40c48d1542cef))
(br 78
(k 0 0 0x0)
(br 166
(k 9 27 0x2554c93895a824ad2d2fa0914b4a4a6a26a1689593553c0852ccab094c58ce2669397d04a584a98b54c40e691a3a1562cea4b3626a55c475491f6b78a98a50964a5091354dd0b0f70ec498b9052a124e49389312a8c842c938cd10a5990915e25c498d723a4dc3b89f4fc1cc9a884a1680849cb325251c4251912635c8f02ca127681ee59a4e4d44b88d1764eca091f26e18c398b5899a6a14a14aab82acf719c9f8bb2d64ccb308329625a160e64a44f99326235ca788d23e276ab8bb2824dd230771ee5c87b93524c4ad010235313dcfb45c4cc7b92314622e524508712a25141cc8b9633065054f13546460d2d16b47c5451d1412329184d972858a091f34c45c5ca564e4ef0b30ab48c19d1f06756c264d71273bc7d859a7e24e9d9391854d447d2b0848ce8c85583b47425426242cf728231a8c8ed2cc9988ca3e23ea5899976132bd88cada13246859a3a0ce9a859ab635c1ccfb45c4248c88ca6a28c5fc51a3a14c9307b95647c5d8cd2560a64786340503042c2ed3523a3b55322e4e49d96b12634c7327e4ac8184d4733ec339311174dd0f10b22e604b493f2c249c45d4b10b464a488592d28c504ef27224e42c9688d19284885942216948206309468e85d8849f640c8e90e21245d0113f296254b5a1e16f42c8194912b4642329593515e27c4693b29e26a7d92d45c4d58127214a5852911940445d1d3dc5ac80929334c7)
(k 9 27 0x1fc248c726a514968a544c614a43b8b514e266265031293244a4d7044c4fda731d293ec16aa985d91a4a9770499f655c6b8a30b926a8193e04a91a7d9310af264f7089a9e2cc9194920635c44d37077a464f8638a725a48451a7624655ca494f25a27c4c9ee544264912623985a89b8e68089a9232f22c24a8d7292244a39272a240498aca18e898a117259c6113526444c6b2f228e5f94b10e4c4a48a396a2269b83bd9348c64d270c71de4d4a488728c40c908a329c3bcd714f26252c9b9491a626c519ee2822d4999492464c44d93b25a5bc9493755d1d09095f1924b45398e2263dc6491f3bc5a89913e47829d1d26e5144ccc72024543dcb916a23d191492ca4dc6398914b2569a95d1f68789084893148ca08870f73ec504d728e10e9493f1722664c51d12317293877a6e12a1725fa3e2924d48f92b26e878504ba92924e5ad9b20647477833a3e4c47b9352966382cd0f1761215b4699452ba3dca89f6b781228e92b40c9d898a4624c6b9352de2068f92928c40c1213ed1526e3bc8f8ab2542888714626c9389897e4a4a889f1ee4788791d2564ec5c8a32462ac47941464ed))))))
(br 81
(br 151
(br 107
(k 5 18 0x964dcef20a4a4a98b11234ac414af0d61de558c92021ee9a91f11e2fc9d8c3)
(k 9 36 0x359660c34e458d092864b499871075284c7093a9253c558688bf4d58b2de4245a95729a4ec5297d1624a49f49d6331a21c4b455d5b26262ca5ae217e2cd010bf166bf84b56350c24e6496320223c94a2612a4b811cc920a5342cd7125255ca5927266234b18ad95627cc706393e18e89a6e1563344ba568589aa3a0b52c66ccd088d132564494344994ac48a1624c768184c732431d4b11348c8091d27249c5fa2a04898e3245990113262c94993256334a8a162144a54b1014d44d5392664551f2a629c9085f89f11e192a99012861549c91d23e2c4bb97d24e11e438ba98e0c730ca50812a65a83599b0b64d4a70c918e132344898b520229447a124749c84faea1fcb301026496650d6127a4c45851522647c4eca70c75fc1f45b0c71949c9010bf23c8e8a516b30c588ce12731c8e89f0b39325f82b96a0ce2642950924442419c993245842fc6b0c624e898be22623ca892e558b38a7266484a5898aae1fc9393a09a90b30c9093931c344b10be2165986393a2d41225592e11a538630fe50d2b40c1872ba2c44ea1659863915132b88a52ca224919372c630c5f8809a22bcbd8595154ac1d53914e474a992126c55c9497f2325442c9311422743e92521258c24e599a22bc358b524215d2752b09b4dc9c91d16129e49c8e93940c8089190354c42d3b1371532c48f09b2b642d3311916a4ac9c92126e4249d91d34c1928584148490b2cd2b29e40c9988f2764dcc712b18e49c5894f0e62bcab3dc44c58c8111e27458891a6e55c1acc712729448ca716a14a24a8e9372ac22ab8a320ab2444b1394844754313e22631c539234ac7b84d8d314e1a6958598bf44ca6a122c6212958b126648d4b0b895626a9c91d0ab5443c86713a48c27484a960c7142559234ad030a0ae22fcb18cd29625ca68b51621ee55891a6e14a2c52b1334a4204c742cef))
(br 128
(k 6 14 0x13758d351ee4554314349c2bc8d0919ee828c929e14f1ee638bf11681830d0b23c216919a612344c4190317e23c6895628654cd7)
(br 146
(k 9 28 0x2ccb2a564d47693b10654c3b5151232c42c42b89927654c8a9221413bc99895894a7231cf70b1594489211633b4a992720a898828b125234d190c71633bd1f04592b2727b88f24e2ac4ad152761ac8f93e15f44c9d92311627c588d12a652ca49372ae49d1d0b32a24cc4c8b50b123a3b4ef11e54c9d91f24e6b8c904fab62fc35c9d1da4e4538b50ab2c44148f0ab1ac5849aa7617e3dd1d09d0d648c5a8ab0451ae2a91554c27453853aea3dcc71051924ed0914f11e2745f96122c24ec58a723a57c318ef31e2d4589232864ec6ba568183bc154a9aa2192849611da818d71634549b92d2465d88e9052c6454a48bb0bf48c5392b0c631c6889b2864a4c305f9ee4cc4e9de4149492d23e13e93ac615650427cb520a13a5f8ce13a3a877ac217e9b855d7f54c13320c7794b58c2c8871122853504c8b39a21cc4791f58c509310624248c8a50b21f49109b9623187799a1a26184f0a5142638968c722c5bc949612a659c9a90923e4ccb30969492d64d527109142558559ee22a3dd290309ee8c8598ae25c4585aa6e0f72c4a08a13bc2ae8c9152a6a18938a11413dc7798e0d661a561ee2c250c989672964ed7f2a630c57d1f17e49d03077a5a4cc9390310341454493a6a2ba4d43895910a638448b327c564c299a1de14a638b158c1845896a16258d490479626897626a4cc9388516a2444c85d8a161449d491372525894b12734445819cc71ee1144c94911681a3a09213e558bb044a3e6385591626c47893899a9254c9690323e31cb308f08b40cbf3250b)
(k 9 32 0x24e2a23b4bb2662fd133064d460c972ee55c4393716352cef0963246b92b0ef48c8c8b59ee1ee4d889a7622c4ac1a695a4e57ca793719555ca591d17647d0518614f414cd94b31a4cc6b8c924e2668c882a2631c9d93122a5d431c9395109652c3593b47447499256818938c72765f45a9351da58c5796f1864b49b9291a648d4d0969de23a4cc8c9235d44dd4b13731c5d54f1760ef66c8a891ae2b08b78a0a9e4756306129e6485d54f4ac2ea8a84a8d12563c95b2e261c459052143bd5105da5a594828c92e24ac4e93529615c4b4c712e564a8919276c485f8949325d4959631762a28ca3e1334744dd2923252c9198d2c64aca7a9a25654c4656123e818106688e60b788b48d712a22a6bf896a52598aeb3613e778a9a561de9b88ca662e25f89592322655c85099a52b189992e1514a4919192ae4b4b516117f54d0315f31cf742c13611d4a4ef25615ca59212ba21d532ccb289391a2525f8a7a6e0872cc489a289877a3e23a5387796a2541de3dd231224c4a792926631c689561663453b1233b40ea969432d657cbb95729a584a892b26e4a4bb12935c44c474f71ae47d1911627c23a9b9861133bc8f1191a661c2252126e26e918909ae136af8a70ab55c44c5589f49ca48cd4143dc61c9d95326a44c61d231ee558689424146b8870fa22a478a514e30c598358bb2c248447d2b06744ca194b27654c9398e2d423c2acf720a45a069c909))))
(br 76
(br 151
(br 89
(k 9 24 0x12243c4291520254c43cb389b162504a791d13b40c9490106b35c8aa4e47c26d130a5941424429133ec5242a63c91343ca08e611e5a851455a0613c158a2a5626a6b848ade21435d290f721c4acb509f1564e86b88f49c23d0108f11c7ba4a4240e9350561e4135514b096740d231ae4b448d6f0c699293881a022b25a87b8d74a421c479f63389594b26c1024d44291508122aac8f720252c4dac28787b8325494a41ae8ba121929d87b8d7494bd8acace2544cd3509a8aea92b08b143c21e48ae24542feb587914a47c0e8aca1e818425454047342c35c2395e17159c7b9432fe2069597712b29ca98fb0a747c4ad290a74544553908489c90eb392b2524fd1313927652cc691529a42d271134742048a9092564942e252840ab2a991d272879a610a16c8a845c27a82204ab08722e898204854a42444105049122a40cae84512a5349c935192b08c21f422608e4392247869aa614111e324278ed2446b91d4fc0ce1942448f252b08d723a998122969022148a95912a5742086b8c24d48e8511e41ae4089526a184278ab28435c8e8671565a8948d726a4e8275032c4ef)
(k 8 21 0x2c42c4ef1f619c4289722e2048183f9292d44e89f0e64d4648a708512a25c6687d9122165a88191e2669684a8b549c4e8a703f91e47c948952fc404959ae12a0ee8b88193e4689b09311d16224c47a0648c8989d12a454968bf3bc1228195d28a4e4ba8a125613c528fb25a25c2fd33344ab12b2261568b896a6a4743dd0122a0d144d0f24e5785a8478852724248f87916a4f91d0e613c958ab10329427caf1414d426c8e8931561cc358f71de44c529226984050b1f64054912a12a9a9251a628a4091515f5f4a98849150fa5e4a994923e12c80a8e12a34d3913a8188085e0e621625481081142818b143c8e82d47335c42c95835a6a56c94892a7e45c9b94308a97e8782d9a621e40c4694126a7d87f13f2bc4047d94e2666b93e2564d83f91d19923a2c50f141454a293925a2bc7d929344c3))
(br 71
(k 7 24 0xe22d693873116324af8b31de4cc4d8d320640903204d713a3bc4f85faba1de58894b1a1de488c90c92065986990e858858c91228986b89f1a62167795d14a2442ccc942435c8b8c91de27c6993f1172cc4d8ee1de3ed47272928409da5c440c7d881a1630c3c9a222a4a901)
(br 156
(k 8 19 0xa0a2a475370bf3b49d88ea6a47c4585aa0619c5984740c2fc599ee22aa98939de0af48d1f1031363bd7f1131ac47c508a635c19cfb474938f714a2bc968d72564ecb79611f6ab877a6e0b517e818fb14a254689da5585582aced2828a93716a26c9389aa2649480a8a1663dc3dcd31ae1560e6599de1de4f95711694826c214ef4a44a4fb1862fc30c89a6e26e80889a3e4744585aa06a186888e8919664ec388cd19229c5a9030ce2347317e4ad0f)
(k 9 31 0x59cb788721e29c284d322e49c162475032663bc2ad2307ba2e3bcac88b23e56cb595f26643c44d232cc43cc311334c6713554c12b45d351032ac7795f2d626c99afe07f40c49d2b22e2067791f166ab8918a11661ac8f92d13649c55861a2629834489aa658ca58b5a066049f9331173dc8e96f50c0fe9a96f2a65d4c694b23e43c968b31a613ea19f612354c48cef1a64ec93a2a0bea9224e9a8cd15e35c969562924e8fb2664556912729a2743991f11630c8a8fb13634c2e95f05aa2e51c5994125a4cc69ab2a2855c959232be3bd590a634c8aa6e27e0ce818a69668484b4371ae4087f2ca32e8199531634c1fd530a52ea62d8516b4554116344c27cd1059a823452721e1492ad1d3022a63dd2b0b31412ad69181192ae868a66116a185f92304a104398971862568988719a2d45058116212cb495d26643c9d0f72962c259c4b812d491121c44b96910ec093a334275131022845295d4d46048aa6e2d6102a0a8a14f5842acd11332c243cb31812d44ac3450f2d21a29991525a13e43c3702cc6b345a95bc25a6892b6640dc1fcd117e45d371491753451d0b316f2ac9b96129630ca513526640c9b8d31f645495aa614a6489994b44c204ad8a9a0647c34d370d2b584dc2987f1064aca4a1e3ecb18c328240c8aa862262cc8f87d0ca50c4e8410a20c45a8a12822c41095d515590ac9660e254ca28b32925a84097e6444885156132425d134250b0599021fc388fb192284524ab14a44c344af1221a4ed1491ee21627d1722647ca387b9de54c3ecaf14722c1ee1f46189b524a98fb1de6b877a122c2648598599f69f8166408cd1372c50b2d26249e8af22645ca593f10b08b2c46693d2d252c389991924fd43282216688ef4ac284d304eb0227c274b1026e858453dc89b0230ccc84a34c578a71422946893f23e3253514147529))))
(br 154
(k 0 0 0x0)
(br 87
(k 0 0 0x0)
(br 146
(br 71
(k 9 29 0x618d745c4f92d1364bc45a867d8988b2a32604b0941242454ac814a1ac45ac635c9ea2e0e29d8aba32a195f2a281881a662522a27da122068f824503136504ef04bd6330a5345f8b929220c29547424d31652b21d4999512be4bc4d81d44893f18e3bcf751c294d31860f740c979f62ca9da2616240c8491f2261dca08b510a1c4448a124221c638592ec2ec2ed6b25e1165593714e2742ed1f13634c2aca50bb30c5d54b0bb44c50d470bb1362ac9b92f24e3dcd717d1ae28226c389431164f8b918623e5d86998e162a388192145cfb414082abeb198d2fe21c414a52768183f92745c8a89b1de4a4a38c3344242a38505031033eca9947106186998d72ca5282444488517e2ec4db0a575131050a54845d069a4254458503564244cd1335245a93b22a47c778d14e40592cc9d09b2044b84095629c3ec9984189f40c8c8358331228988729430c2149f2843dcef02c913116509760bb1722750316630cd1121232454448bb1862e53908b919274275055243bcd709d2425f9da09f3ec3ed172324bc938bf166102898ab1ae64822c3dcd12c45081c8690c1a92454a08711f43a98d1a631c4488527c292b19225940ba4f834ad6828818489563ec319292264cc11619d631224182e8c22269389b1861a25984890a2fa3f8c70488c320c9720414158cb514209419887226654a698d0ea2742e459a0a2c856445c939152ca5345f92d10e2445a8ba68850871122424b09312ca464313425042c42c45d5242c58d2262822c88aa52162349762063dca992d24e62c2e90522634c4d8419564bc3b9331861673dc40d531de4f9722ac319091de54c2b95f2665dc3b92725a59c458c323e4dc8292f1362cc489a21866386390e52840c9695322e49c9994a0815f4a99624bc7d89b25222e558bb17e206829ae1662942cc2ccbb112a488511626677839a9624e3f8970b34242ccc73250b)
(br 161
(k 9 33 0x964da823b4812ae19c4396647c8a93b22e1662c6a091542c779030813ec172879160812cc2299a53c2e5390ed35c4189187330c26d470b910e4e48ba522824ac3386b1064b8414599232a231c8b9032e46694f2ec2cd1d0b332431c5448126e4a4619390ae186614a69992ba5c8c0a3a5083dcac9392a64848711634c7d8d70fa4c49b85710630ca48690fe194398bf1741924742785113a3b49b1424488e89f9025a83449d07b93a4a4699664ec3449b0ae3248e8fb1760d1174b509d51c474830b50b3204a118e1924493e129544978731224c4ba93d20a564a0861487903544ba9792722062cc084c750428859922176988c32ba18622c7b9291722ec7316442c8b89f10e5748291f12e43c8195324e15c45c9590f0c24bc339472e443cc327e3bcd104190f09b44c779a2224bc96934241444d511954c44393a22e2cc818d727647c31cfb16a2ec275270ba186898ef27e908664149471222c9211a226c69a6e015a567b8730d62065450f09e4cc1acc321616689891204a5)
(br 151
(k 8 30 0x5049387baae4ac7d9452522eab390522652c5053f2a6af90f0ae2ce9992714e408af9291aec882ac5046714e409de1ee4d8b18f727e6442097524e2441365ca82224550baa824e859854c899664084fa1647c20a1059918643c448a704a1f45fa060bf204205030fa77aa21669882ac2ac959752cc31cc92948f94722a44c42cc31220ceb089d1034144c5171de2a29faba1510fa174c8933664a394d0e2284b09592622627692917e698a8a3a151274768cd2b208a1de40a821412752923a067244c9091156988a08512a243c699312d54907ba162b22a2ae97d2622d4d29371da87894a2a47c5387697e21e8b857c859668187114149ca38ef3445641f6ac94a1594ac9b1591549d933103454a38d704a2fc30c7123e166938959de45d21)
(br 171
(k 8 23 0x52d032b63f89b0ed20a9594f26e2c240cad94b1f620a52cac8fb54d0f10f51c40d410ab47c504534a0a0a938afa2a1ee0814153329650458c6128a6b4504c915914b505490e094a324a68b0b42aea1617f1eea08fb3224fc9c9312ba48476a761673dc9585fa0a9485a4c09396149395116a4c449cc92b24a482a3a3dd0b366644c08c334a2847687120a564948a72563ec5250f22a4c49093f2468b89093d19a2fc94917085966282819ee25229885992474ef)
(br 181
(k 8 27 0x393b4a690b09d1a6ac882a460d29483b4a3813262b788a2162e876b0a2a26688592b1ae49c309022fa5a84d91307ba169588312229c9b9471764fc42c0951334c0941acd343c5651510549c414bf13f5e49891f10b17e6b85627e3dd1702b053226769413bc2d42991309f26c3888309b2ac3b84d94e056438158ab22e21cd70ed4c413e4e97e13a668911441142c88127e6490b20a4084b0ba22431ced14e3bc5d8828ed244414a116a3244153f10b10b414778b522c27cc2a8e14148c62453d49262859471215f59b0a09de4544fa7620aa684f8509de9484148117e30c5d94b2624e44194d14e2d44f8509924ec3dd290f73b5591490453b4d30a8ab2104a50bb09f42cba9052b21de6493f45c3f10513a3247d09c90350424ea0a0a24ebb8599a227c8a820c9d25231c2054542c1a485aba28a3329993927e919310ef24e204c910b43c42d170ed20a3245a8ab172a48858d330c67)
(k 9 33 0x34ccc8bba4e23aaf94727e5741fd2319947c4148b0b35245384f97e13e68898a2e35c544b515130c8a89891743c22c8e93f292564a38d122e1944f8c716a4549497613f24645c618fe7d88195d14149c4ad5129253c5451321e454106529222824388797e20a5094542c21e8289d1415449d93f0a14a4228818d251c51d27023a0a6983a8ba2061768291521e206619da0a231c3e8828ea448198c2474144be91d2d44cc4091d1f6584c293922a4a4879590474eca494710331c4ad230939a6284611235745242ce4ccf74ac879632462fc618bb42c21e9589590247ca395d24622cb512712740d3f11321e26693947186688ce16620431c2386140cae8408e229c474d310b13e2d54910b3455f13b10542c918fb14e1cc948b193f2527b8c717645461a2ec98768204b513a31ca38972562265d8a717e338ab3bc2c21422b87313e166a08891132446729220645863a7e26c5f93132459a1635ca08fb23e4ec8992b10e09b42cb904a11443c9d8a2624538408ed2843489d9a62a2a38348b9224256a893b20644ccd23a2525a88e8409422e844d0520626e5049488322a4cc5d9031291750b1295349f88b2762168e8d30d31562fc4d9da1a64a445a8e1f88594116a454818cca3a778508913242cc164b513a3e8618289a63bc8e8bb1365282cd330fe31c459412b24e44b8d71922e44ccd31862ec5394517e4f44ad0f1de21c8f913040a269d8565055740e2bba7e1a2a3885a2a33840d0b292274538ef2822064f8bf10f3dc42c831132ac43cc31492528eabe21e07e8192145d7f))))))
(k 9 27 0x8986684f8811223bcd315d1023b4b916235c648ae1f68190b1a620634c6713a1e4158488350f20ac750921a69c84153922645c858fe1ee648ae0fe42834d1349cb189391329640d012cc2023245716a51c6b877242344970818d324e4248b8b128642c89852922404648d70f22b8d6216398c71391ae6189312d2a2534848a190b2ba1ee4299b2a226c77881a424646993e1712c481b1a1f6768859ae49c4642ad2151c4150107d8b145c5589b202464938ed12e24e5f8a729a64868a72a484152122a1da23e2d5390791028a9090d3244a697f40c45469a162c45849c8a54b42068a8fe27a42d3f0fb1de4e5290ef25c22a81a022162cd2712d24249c9ca3224e0a5405031a68986395d1625349c94f1da29c4989f1f6648d757c52c29e64a160ccb98a590b16c4f5630e22fc4b8b9956286464d323e1ee324fb0fb51c484d707330c2ac1568599251c7da2628e53451d0927a52d030fb2261ee8194d22a9ca6614b4e42723f95629c3c83fa024648584f9622744b89119a19a27c9b1133240fe558972fc2d45c85a9f625c488c916242c73033a722446491923e4048b90b31c42c21677a063ec2d8858fe5dc43901085a0a4244385b19a5ccb189b1de0c28c939206404f7053922216529130b640c4e98e5987789335c344819152ba54c8b9492424fc3894326624c9d84b07f23419a4688594a24c9f1020d67689b1393ec45480a8e2c44ccd730c50c5594726e5bc4b93f1de14a4889509ba429c87da9a13ea493d29610347d3111f226968778339054e51904f9f629e828670b9244f709f42c5051534d75)))))))))),
(br 100
(br 102
(br 86
(br 138
(k 8 34 0x2045189313245d2d24639c1289313245cd48b92322bcd096927225c50d311d42a86902d1e41e42113e1041c61d541141604bc98d25a1e4b693927e4a8aa8c22aa41c8d91912e184590c0a824942ca221025b5950412225c4125312726d4388da1175d49296925a164ca9550f2184368491722624096d4ac40c42c953120844092f1ce27d51142102262b896d282282ca821171444a889914227d29063ae21b45045b89f146286968cf1ce41c4c52f0f26545c56d24a206a89020811b4610592a24c52904c9062082046d28431cc2a222e82623ec2d272494b68a16b4a9)
(br 148
(k 9 31 0x3f8534990b6a1641c898a69ee49c8d9022aa829de0d61e49f0a08a919eb08af04a2842484d0aa598a187312e2bc7b9632724fc8388a0e4538296bd9020a4d48b914263c2295327e53412aae152518548e725e35c5795f15542ca0885b6241c42cf720a33c5393931cb48a0813c812ae50453d6d27e29c6782a48593728e53d432ce4fce3584839392d21de24642ca5a864e48d92f27e2ac83b5a3685349f95514631c812d2284a0afa10255454a560ea3026b4938f7216508b237a5548d8793a26342c9b145c42c5c8730ba1841e95b20a12e3a8f719e5ac55850a5e41d6d362161392a18ab2fe6c48d8f71ae4146796b20e684c0b2a08ac68da2da2c97d29a2164c8791045340eac68e7704c08a708a104ce97d06d2a49596927e42c82a620ef19542c678a727eb0a4a04d88b42c8392315630c704639c620e51902045204a098f0591d4b39662642a4458612669f9170825a52d0de8a9a5a4fc2de77b3a414ca98d16d5f45bac22964dda903aa8654cb389914648d550722862649695513e0da5b8ab1048b8aa8b2102959691554c437a36a364e4635255c418c17b2663dc232de2ac4945b53f4ac1b48b12b52c50d272360933bc5992f24a16cbf10728c5554170427e20a554ef2de28c958757046797d29aab902a889586388709735c738bf20e49c8bada53511)
(br 168
(k 8 24 0xab9023f8a324e3dc7d91b2322ac1c433c811c6819310812e259a0a2e21c88cada2369d8a72ba16688867a5616d40c6b8e3504444c30c6a865841e52f0814c40fec192b494b78a0b0a444444a1a7e2224955709320a4453342c2161d5112ea4c4166889c64a88592714b47c8993125e23c9983f9862bc7b8fb23628ce7143043a5e15622d1f24e3883892a23c04d1fc678730f48107f0e40e46d10b1e40ec49a620e213499879262094164752aa958988e746c2263888f2c224d3913129cf9)
(k 9 36 0x3e42c8e325a0e2c494714d3dc1883923e60433c8114314d0ef4bc34847c751046144d2fa25eb08aba4623e5b931504b88b88a30ef5852d1310c411e988979de1fcf70ae92d184989711f22548d90509a1647b84a11711333ca1a825c43c831c6138c7c89506246c1e53120e4d855c4a9411d45b83a830a821b4b4a3e1724983a89a27c5b4f920a8881d43687c8fea097123621c9887912a084188f725a1c8b09421ce5491968425e639272c22c2778c2a824b45991927e4c5390cf25e2dc8c91f494494879331844b55724e4fd610d24dc558492361e4548308b2141266a192f26e124558791524948d859104c08229725f4828392322547c8310e2286c49111424c50b13924a5395508b84bd1713c5f94314d55c73a620bf40d25092a0a6543c869172604b49192fa4f8286598ea8888884a88f0c69889f0da494251952a424a42d613bc33c818b0a1645c33d6923e24cc08c20ea5385baaa15244430c7112a29d39042c5d52f1348da6253453453425444f913102c9190c4751320ec108b90c21c8a12dac683c82ae85a4a614498e323e0756252d20e4ccc085492d3e48138a65446d7d12528661505098902ba80d067a4a39ccd8631ee53c8297d0ea24cc08c22621b4a712d464aa96906106133d4d03a8b212854a720750471e48f20642c548725b45083f84a8f21c63a90b1265f4b08a69721ce2542503ca62268618c21b45081ca4a88af22226048c85bd412625c4a395b266282968f92d20ea4cc898f725e6d4b90b942c8c905684ba95524a2852b))))
(br 91
(br 84
(k 7 26 0x1291ae07342c21cc72ccb294712b25c938af23e2162d8858e21ae7d8779161f65347f0fb45424cab0ab2fc204b355c4991f24e4148b97112a0343f853a5e2648c94d22a4ac42d312721f638831c9311e25c3f94d3021f4b09560e2459ee1ae51894891ac2838498ef29648cae88b17129a7c93b1ee4fce7)
(k 9 30 0x2525956136227cc49592720c450441c3bd0b1ee948638615949e87b8e228295897a2a4087788209219e48c1243dc9713e28d292043a8410729884089b14e0fa1049f39c1f5511291462ec1c87515e1024f8610821c45922214722a504c713b42c9b87714e15931ccf2460741c42c9162827784ac711b41640c5252aa9483086d584082988392a2504b082d27c33c4ad290611648a87129a3dc49902b8833c5da7a27aa08678c22b22795717b42c33d752462a6958a706121cf912f282204da91b2b203a9e94d13d1645c436a5212b4f4f90b344483a2e1f223c9787ca3e27c5993f22e4b427a7398e12e1d4ef0c75d41c4d720e0eaab87f0ab2167b831c711a42a247cb2b061d4ab92307145c4f5812822054d0638e23dd611190f70da388a20514e4390e728218c4785117648c0a5170f7204a889f1664fc3fa2a2625383a85da2e2163dc97047a463f88594629e594ae97b2a65343f93f0c61447b9ce312538558812c27c89210b2764e49792b0fb47c839171662168993f31c2167d95626ea8825cbb2565d43695746c6b835a959764fc7390b07f35c4f8b322e8a83f8bb23c31c518d724c46c5188f156544a72c28892a12b3dc1085711a4fc7790f1ae5841c43bc8107f22c248458ae23655a162f626c878cf1168983f8a08da4a84d91339c2268ba221064f8948e715e25c8a87f30c518619f64c84fd29156109021022ad3d16628c3f92d2324947d94d0ea0341a9390921641c83108b9024949c9a116627c30a2a0920ef42c4f8da075205171463ec4685926418e27d4139c282468821321d48a8611445387c8b311333d110469f228c738ef14e1844f8b3544b9))
(br 81
(br 80
(k 8 22 0x4ece325a4e4128a712633c1b471a52638ab0ab4bc4bcc31f615d31c87a0a48c8385c8c30da3ec5592f15e26e5390719e1fd112a219e6b85d843a0e09331d0b1024145c91b25e16694867a2621649c9695920a2a4a191b38c10e639869591f38c6b83b9ce26c3183699e152858679661845783898616630c8707f0ab49c8593216611b094719562a496b0a25e35c5788f0ee21c4d95119e1a8578e3174154bb1851862a4a707f22227a8595125a53491863a7641c5392a2222229d90b13221c679ad0cf49498939246469b610211a30867a2a48d03)
(k 9 28 0x5910425c878d724e31c4396626c16423d43362564f90f919e48c858e31b622c4086d1c41fcc309e90b3e47197e0aca168a8cf20e2629286b8bf5441ca061ae2365f9231f621c3a8639c6166a98a1a56216738599b61c442cc303b26e1f26390303b5048392b2ec610f92522c24f4928c21f2a887529c17e534e719e25c7d90b1c615e6b88b06d29c29d0313e4ac930630be96b6a50c6b8ea1cc60c6308f034710c30540ea3891a1b42a85f8720231c47f08d1b51c5150ab5040449f0bf20430c5590713e23e3f8b31ae40c40d232824bc6da9a15649c8792f082234858c307150c6b8b30712fc4e49e8410520346b9074b438d750bb282a687f13e5e41c85a20641c4f8d75841fc71887a1608f1d41d4c320642cc28330ae2acac8632ec598d70f92065f8188a18ea1c89218e38c18ce707e13c2f87f2c24e431c8f29a27c6b83924c2223694e4a80d61c54338c559231f61fc7391512647c39d2f0e75441d54d20e25a929721ae20c109551ce26c618838cf2fc94846cbf1c654c498718ee4ac6110329c2bcae96120e27c4086b12625c878a70e340c5f9724c8739192662349493d2c24c41c638931454204418e706a1dc9da162ac2344787f1f641c878d71ac1c6268620e4234858820fe318106399c61fc3b86b8da4f825e9881902248c948391232048f24c40c9909c836d39234465951b47383909a41cbe81106227a4c90529c38c35c6b1645348a9372c242c9d9070d629c71899254a9))
(br 71
(br 136
(k 7 28 0x22e2e49e9291c65744ba861cc838cf2a235c508a89562ec2ac9536c1fc391431c62ec8b09515e6389f0af17631c22cb926c264a1ae21861b4a70af0e32ac4d93f49c2543f8212cc12a388933e43e4b888b9764a4838691ae2fc3587f03a2647185d93e061252b6821312494af8932625387d01d94e1644f92a2a25c80ae2492a2bca894212a2ed270bb1f69b8718f926c8d)
(k 9 36 0x7393f2722643f95249c8f8570db3bc9190f17e45ce31af08d1261fcdb23e4dc9389b21e48c8b8e70e72fc6b89e1d4619c50932bc7b8cf08d952184bc96925a4f4ac9293422cc31d2524e30ca188d92922e98a2a0c721e4093e2364143e8691864a49389f1664c4929560e25d838c73a361265992a15323473aa205d4c44d8350fa4644c8ab0e441436c9693d2b24a443c8731211a4c98112627c739052a4a89172ba4e44a94e2362341b4812e429c2342a46d94e614bd9512863dc6787f13e3bc6d0a95343bd251290da2c8368e30fe408918992ae3dca88e70fe3bc952843bc1c4db5b4454918ab5040db0b65491928649c3f89b0921b63c85d0ea1264c87791a43c8986d8f73ed6122a0af6b44097113e25c638b30b9235410a730c2c82e86215212e4093b22e39c6b90f18e1cc5f91b15e1d4538c3022084498594c42045caa2262166188bf1262a4b092a0e606d44c931f61744b8a71861b6579151365088a9131614cc8f8a119e1361186da6210c33d23036c3f2ba4990512e33c438e61526b95112a17231cef0db46c44cbf17130c7106ba661ae549630461ee2995d2762e44a8430f748c8d92712e19e8989f0952cc5f8c32ad2f13d1721fc4f93127222c618ab1332a42a5570a929c4c4bb25a0e24a9f227631c3bc939430fe0574a4f7362544578d72847d86d99e4cc898ab081152184f90ab0e64cd2f0bf1764d85392930c6144fa2a0ab3dc7d86da2a46c618bb14e5444a87160443c3f8db39c0c2538af17e26c6184d97633c92a461862eca68db11a6343a86145d07))
(k 9 28 0x1425585093630c4b8e70cf142578184a148c9684aa2a09b48cae89727ac0855a2e20e42cc720e5087522e50c3f83488a1563e8939c60fa87849a7e39c2a65d8e32664bc858cf05d8ea638db26c18b4f4bb22e36c838830ba1b4d698d30c31c8b86d1b60949f8c35c42acf90cf35c31cbf0c20a131c3b87523617c43897186184458db1ae1643691a17647c4b9370b22843a9150fa1b43587f19e2acc295e27a574559721341ce18e39c8d1c615c6d85d2ec6784d30a21c794440e68887b845a4e2224b8948fe0feb88399360ea8c8c32ac594b8a061429f81fc712fc2fc61097a4e4e46188d0fe1cc4d9190ab4a4a18615042fcef0bf1071fc2849b18649445c7d0951d48d8ef0b250c3090222e2850f03a8610b2678810ee39c4389f17e25c3f81b6d689f4a4b495d16950cc495527a1b67785597e2aa8b888b0a46427c6d88b5042acfb0ab40c6d2e436c6792b23630c2fd030ba1d46b87d08d26c4cc8d8631162349486d27a0e28a9270e72e44506d0cf5c4591611b64f8829293bc4bcb89853dc3bc8b9032322e4a703dcdb11635c9b90f20e3ec91913206368cf24e26c4391b1862348a9425793201692a6d4ae9a929a5549692520e46c1850f06d1649993220e5353d0725f4bc88d09a4a4d0829c20c7191a2fc4f4951022523e8a696540c991423e426ac24c4a9)))))
(br 117
(br 84
(br 152
(k 9 33 0x2b44786da2a14609da4a4788a9752dc8d07a0e63685e81a0a63489b1152f4a994324653cb38bf5c41289f0f20e4be905306568519222ac0949e9168588f8a34e423d4d0533544fc46c858fe4cc4d8d50a423c2dc5688f0ae2ac348fe414be94d1aa22cab8911c44f48a93923e414a69330e626c5586925439cfb0ad11e1e4a687707314c454b308d0da5084792e2446d88b90611e318828319b65186d9aa20a48cfb0a111e1aa228b31465f4a6a520a31fcab0ad31a9b88b06a8d22349191725674c4553d12f2442dcab0e64a9ee0fe4a42551732c0cb45d152c2684ca97d2ca2f4999231b6414a38c70d742c3dd4d23e16e5580531dc7d882b28712160442288b16626c5348135420c454b719626d291152724bc36c531de2cc658fb1aa0e4a689b23c4fc5e92b1421c414d152b4930a98bd15645c7d9731664e49192b2f21dc54d252dc9989107f16e4791b23e3e83e84891e48c659170410e20f4488522729584d1252f46d8a686daba5184ac532f21c41e929354bb09726e2764a4a98fb2ea5b92b2ae51c55c9f0b745c4a54d1573dc45cad0ad32c9c8d50478fa2dc2dc6d23245d051571aa5583e96548ce3)
(br 138
(k 7 27 0x4dcc71574ecda96d1674e44094b1895143b499117246e288d9394ac48ca31ad15a8189c88f36c1148b99616e4bc8daba3896504ca72489952fa4944e44091a18e46c518db25635cb692f2b62fc4d8b31965e492a522f45e49492b362674819c12b245c6d95d0ae2fcba84d0f2144489891962642c9a9232d093d)
(br 176
(br 48
(k 9 26 0x21628c1cd3b4f44f4712fa21ca390712f2768789d9b632c568992e23549185e84ed1b246768d5043aa640c6311911b2dd2f0574ed4649331a1dab6849a662466d87bb0a2467182b5235544cc7911b4f4595134e442c42d7117a17ab28468ef36c38c12a7621d250978ed20e38c4bcb74f45f51b07a236ca96d2461f44c88d15a354b8a2e16e2b88d0821265093b12f27a64c9da1670c21c7107211e24d6d02320c4ed5b0c1a165f8da0da2645197a2161c4659171f41de50ca9aaa4cc9c93f1361f48d8cb2fa5b4519c604a24ca51770b7654d099d31a4bcb88bd30a5f4b69da2169281b4b2aae2ca5e8cb1aa11e5287a0ae17a1ee2f4b28fa129c507a5b4108d5133235a54a410b1f48f1da2949e88794641c8b89499628e6a891a325d82455d306594b68bd11a4cc7193d252a682beb2ace18e89865a064dce292523216ea689192f43c3b4b39c61714fc770ed5fc48cbb0ed29aae89e92f68442c1fc499ae6d88c9252661c4369de1da4f4a79130f236c9989eb4216e5d8cb23248d171233ed45)
(k 9 34 0x1021f41a4b71aa2fcac825252264528950694e4284f712915caa8d726e1029f8409ee3bd2920e254348291291048b81a855529284b38ef22e5b97528a32c568d52ba1752fea295d0d2094515591455544a82920e354514412a64e4ed051942b68da1021f41106da5215aa29071963544c8fe11e3c831c8f10626c718bf2f64fcad87f1962682dd2f1c60b70d5291b641c574ed26e0f443c0f47196e508790d24cc13410f594811b44591e0da23c498db0d22387f0979422f4278831161e41e9132761a49b93320e1fcf70949b69c836ca310420e5190f22e26c9b83d1c6068cb14a2553d0ad12a234068410f23dcb692953413720414b2dc478e32040691a17a5687908243c6a89942c12a4a0951f4bb052a525b4719b509994a12960d571265b42590f2369e82b8230b44fc8b98d25eb898910b574d297507a14224c4bc8594b4f4b89851575541ad3307a694ba92371416eab9071264ccc29992da43c1b51712346cd29752baca8c68935f425285a4a10e28cbb13305d9b645c9fa522bada9993123e88b93313e53ca19131321ad4e51b24605709e3698d13e6952914640cb69da2b246c45ccaa6e236879892e248c951932762dc459a524a6a84fced2b44f494a9a1da46c56876a5e494918931762543b8fb5147107115745c91827a9a28c15d5344d27632abab1a0e254d0b0a55f436d251c92b2bc8acb4226640ca6aca0e2b69454642ec4a442c9538a5f4a6983166a994512912c634350ee3ec4a56d34232c9280e30e618c451b6478931c44388d92a3ec4585312f2ba6592529a0d53d036a526a97904b5945e8c18ab93e2f4598770fe21c2989a2883910b1ee236aa90f12f21e839470fa2649183b5232063bc63876a5e4ec2cc6b27a44c48cdb12638c5d9074e425e7688d2e28b887afa2ba4bd4d03e8bd42c4c90749409a8b9961250db5952335491))
(k 9 35 0xda12f2569c96eb28a32aa12859102234e89c120e0d4a10ba92b26647d811161144a8a3a721e46045914a9e84bcb698d3826a44a8250dad08590f2568d52320ad1341f5455c48294711b48c5b9d13820f4ca89ca9a5f47690b13d236a291714d256978979456742b43520e1f4a13523542b482ae22f22c856a32294610bd32c4c842ca116e57c9f8a326e6744c9c50935546597d20a534918611aa1f431c5acb71194dc2699531a28c658ba8769551b4d50614bd710ce91923e206918a992a23e959855c49d8db0d218e7392f2aa20a9ea721025c4a2ada04ac7314541455d172ee4eced26e0668d8e70ed51c126768e72044ed5b0d211b3b50b25e47c5d4a29aa1133b48f8a31f64ec919c6b88a12b4528e217502197f2962fe6aa8a5642686aa9a2f44a995146234ed04355571266284979792ca0ad285a16c453428a8290b0b20341a97d10b554b292f20e2041094d1f45184d18d2943c85091a3540e238c2dc4d0ae1ac3086a92628a9c88d5c42dd6527a11b1c4a31394bc1aa28ca18e2634d893b21646ca58b730a594408ef28ace9071b4ec831a36c4148f0623bc2c881284ce96d20e694d884d14a32c6ab02bc80f4a69852b663cca96f2666944e54533a414be8459b60c44094245c9596d1965c46a8596841450ed1f46a836a7e3bc7114a5f57120a594a68bd11a764d09329484fd23026902858389b607d2050509c9051f5290a54ac468bd49410b14a388139254ed32a534be8256d459aa60daaa87689627e7d83512912ac687725e32c5d46a93906a5344d1195b4515a924a1a4b2ae24f4d086117a5e45107207d4bc1b4a323624c658e320a45ca388c97942c27e40c5e92b0fa9c9da0952321f5b5104354368e2284838128ed2641b632c4e4e70fa2f4468ed08f354a39172fa6a49290513214a38838a16b88c211a354ba90522e044be88117ab6847a7a55491))))
(br 72
(br 94
(k 7 24 0x32c5c81110724c8d83e93210422aa094622ab886589190f28c5849922a7688a8519da98883a3e14626cbb206518e70e64443a90f17654c9f8db1261fc19c9f22e3dc6b8ab18e8582cc858bf17624c439461fc26cab1962a87389723621c9b87f1ae2ac4f8c728428c31ca10a6104399712625f4b79532164dc42d1b07d26442d6117646832d3120a35c5f85c93e284438db22224c4c4bb156584234f70fa1fd511251ee174ef)
(br 74
(k 8 21 0x3ec7506335c1c48f17e5591110b38c438e709c9c64545291127c15d430751368386b0a321c3e8db0d64447123e23c8591514a0d21d42087d0aa21c1a43e93e148518d53ec2986d8532acbb0a315645c7b8ed25e46c2ac7510e38c8394225e31c39cbb4641b50728f89f0bb4c49586b4447b91b3bc1da454bb0ea2844092f23619c478fe2562fc8a84da2e1fc9b8751461cc8191b1024bccb0559191ee45c8f1ce08f4652f0fe2a214c6391542c1fccb10226cb3)
(k 9 34 0xd72cc2168c9322ec22e558e21668786daea6d42223a9252360e4ba9de0ae2884787a0ab28c5507b8e23481489a11e5289b84c91e1fc4b8552367387388b32c2ac4793e0a35d48d0e708f45c6d86da362345d83b1da08b15cab13e5782988a8e263896895aa227c469652623b4529aa1da1c426c518144ab19622c4d8e707403a518cb1325981886d9462ac410ab414750659764f832c291320993bcab18e0e43094a06d8411d4b320645c7790708f1c44f8c72ea26aba0e209f2947780891509a3bc5d18e1897e27a38c97841132166a88ed5842ac2ec889b639c4f89322a38c4384120a1ce518b31da5085188f0e243c4c92b20622c6386b20a4f47189717e3bc2b91512623e4f9721f416628ca691e1544693f2562566b90307f36c2357507f5844989f0e31561f4bf11503a4c8598bf0a41d50708f31c1d4479721b66a8cb204264e72864dc419da2328293d27651c9184ca2e25c584cb0b346c8184c8a336c2e9072221b53dc6591b0ea45c889371ae205151aa1666382cc871531b648c750c74fc9586a93e106468970ed45c286d6a8e1b69e8a1a0617250c3a911454af0738c727643c8b8c61728c87d2a220d5f03991a1a4a111517245c9f8c71da3881d41a9662a83a93b27e45c4f95d10231c234b320e1724c91147c2cc9d91738c2cc464e32ac3548190735a664408a30ee0e4658559322345992627e5f88b86da5e1b6a187722244c45d1f26e1462e4e70a338c2e84f8e213e8189d92f2fc23c444994fc498ae94235c40c47956222638818c73550b055a2211e9784c847a223a84c9261328d84c9ae0ba5085998e2bc5f9073bc6d)))
(br 54
(br 99
(k 9 36 0x46a2a3dc208550a212c2b89f0ee0fe2342ba0e222858478e60a4114790af111284c311122c2bced0d221c2848112f0ed41cbf06308f2e4258510ae3b4b89050aa2fc4087114c0d623c9f236284618750fe42c5d0613541fc8587525c284e30a12f446cef0af24c2342349706612c2b91b1de21c4990b0a619c5096617a3e83549892d1425992a1de0712845f88712e1747f2ac27c57a3208623c898b3018a6210e388752541ac2109720425c8b0c611e2724a92612e2e42e49f1cc455850738712555d0ed13e12c4387309e1c4510b31f41450b2468932224543a95d25c9c88b2323dc828870fa3083e875126204bd0ee06b24caf04bd8f4a4ca8949611c42c294aca6c45957509792638d110b09ee2e89691b12f44cef01fce345d891171ce4a8b29290e31c5050175a1584d893119d45488a162ca4e4aa83d2ba42c4e5312b23a9420ea1de2bc930fe3b48b8498952ccab2dc1646841ad15104bc9192c222a408210e20d6464388830fe574aa88b2f24e439cbf1ee308c494226222685a0a0ea0fe718831ee40c23d1508212c438721c644c4ecf7216454438711343dc455132ac1fc828e327cad)
(br 87
(k 8 31 0xc30612e4889328a89f1560fe2b83fa5211c184b71de21c1ad1846d8870ee3f9510122e48d2ea252454412b2084264558e21341322345c8bd444790a08b70b64c8c31ce22c4388314622a5689f12e15c6b20a07111f2e46a8ab16620c3a88b1fc5125a5844a4235154c42dc0ce8b8b3066469512621ac8183d12e0a44184d01fcd5184828212b406336c8f052134988ae11a208510f22f45592608f1114a48d9372c246851abe4c4234ef20e11a5e8b71962aca8a7a05ba22498fa10322e8a9422a225c6588311e23454cb30612e45085ba2e27c3545c953504265193b4584599371561322852b16d1425ec1e84f0ee22c498ab172478468db544af8958958d68c90719611a5b85dd2930a4c42aca107a544cc89f1b6778498b31de32c9712f16e3bc8c8cb45c132b08f21423e85c8b3151354ad16d1264bc839752e25641889f0ba28c3b84122a4f43a8ab2a21e4468ad2f4f7)
(br 81
(k 8 27 0x21e10f2264b48c87712a5b88f0479ee438c3156a987ba6e25a4584c97e1662a64bd0b26e21c4bc9ba2a25447a3617e4e52312f1ce44cad9231862acaf9370d6948262204e725ea993e1ee6b8ae9262824a50708aa5e4a42e50719612a6b841895354252252509051aa254b715a35c659ee16e4a46b90f46c2dd374ac57c7390b1661c447841a524646a8d712a8f83f90b2e4388673dc8a91f0f217419c550e72642084b08f17c2b85991a2542649f0b321c3dc8392e1ee1d4ab0811341723f9861ee1564792611a50c8d90735cdb088aa642c5b859a7671826426e4ca165f8731c613e5e8ab0c61d49d89320e36c828872a62846b84651f35503)
(br 75
(k 9 26 0x46456a822f4ac857ced4c44c48ca8a0c61084a8824444646da2a1729486b9424f41da5087d0b3184a388b12a2048c823d2f2d64ecb99ee4443b45c8bf116618cb8bd4a43b44993e5b83f8ab17e2cc6aa3e2364ac8c8a08c31fcb691f21e2fc5692932e7184f52f17255c2e48108123c418631aa04145c7715d28247c8b0caa82b885997e35c2cc979b60314f4950b727c2f51142d3d1724c49491f11e5b4738a107f2ac2849310632c254ad09a1843b88b9594646b8db17e3888582cc508db4ac419ee39c6b87526e2168d8d511132c4acc311e0b9264bf0b72544aca29552b443ce306a9668fa860ed1862552b2324cc6a9291720b72f4b396b186444b320a39c6b84aae236c478bf0b92ac8f88295a16671827c568a12cd0b5442e42fcad12f45c3551925632c5443f8e30d624c3b88a8824f8a10cb4c4414d740c22e5b87f11110214c3b9030953543588f2cc6b8bf1b60c345c4a87723e39c878d717e41c408931b63549f08192b0521645b8872765443993d2cc839150b3444619650ba1ac388c20d64443f8930ee204bd0410ee1ac83867206264618bd2ca3a91a0572cc2e4234b32a218ca18ad1422ae4a82e89e0d65e89320a27c16685a5e25225e85a265b8499ae36c2b44995625e4442ccad1fc42c8da660b725eb0905256296a09192ea282ae897ab22164f9321c613e4f4ab47c0e6172598a113e4dc6b8ab1324cc56a5e7b87b8b741cef)
(k 8 26 0x5105592a1c43f87a42c3587912627c2caae94232c20a1e90b0ea5688111a1425e8598bd11a2e4509da17aa0899021cb72642e8410b7414718569861965e8778bd2fc23e5992b17a104418712349e8619b61f42b4a11840b71261ce598c220a859320f43a830871172469512621868889f1062ac3c87d1aa1ee50a5243cb289f0a611c6b8871da08e4788d0fa5b9111c6284184c30b715a658bf27a08e21c750c315a4a88895617a6d86b89f1861da659260b727c658b318638c41877246958e61ae20aa184f9aa32d03)))))
(br 48
(br 94
(k 9 23 0x568208aa1e45289920a5949293d08711a2b51534a6348d82e902282a29392a22222cc4c87710e20c1fc75132a08b30fa594a9905252494129455c42646395e382a88a88f212e4084a4b732c1025988315d2a64c87726e0e65689328c18d4a4998db0d64ec3a95d23e48c51a9a0d4399250f25d849887132528b20b315e3c80d06a15a408638af5042481e5512945040a5705411de3b55d26425c408af41cb90970a34a43f8db22e3bc7b85d0ee2362cc6705b8e65d8b48bb5141ce5b4a28ef1cc24a720fe0e65d8e72663dd370b72b428c8b05692e6b8d093d1134a47b98e2224a50704510622c4b86714a0d44c8ef25e4945450b2e420a264919474e41fd4d2da674468ef21643cae8ad604a108d062d174fc9b95f15d25cb70f20972dcc70c727e4f42f13f35c4448593311a40c6b8c70932b44c8791b69784683393635c7b8cb12f2dd070574ed4bc818db28c35c5b8c720e16e518bb0d716e928cb085a4a818599073dc2ed231fc46c9295110e5049c8cb2224f45b91320e4cc574f725231cbf12f11a1ee408db10e20c3c8158fe16e8385694a2824c9de0c724c1e93d1462b424c0d12f27a48c9c9ee3b4469412bd61)
(br 64
(k 7 27 0x468e720a30c1fd2f2666047789b31c4ccd72064ac31cb316e1cc2fcd688b296604c694d1ee4695a15c26c7910e18e26c930958ef0ba2b84691e6041e95d11557c3b8831361d4970f736c3dc56a0e32c0bf12c738c31b64148b0e621c1589b22a08b1741a98d0fe38c949152dc6a8949724c822cb705d2b45caa20772e420c4d8d72cc6185691e25c2686a8aa40c8293d0ba15a5f8598db2344384b52b2dca3)
(br 44
(k 9 34 0x1292a225255c5c9661ae6d8772062d204aa88b710e9284d111294b6885a5a5942645788f10621c6d8bb1292944b87f2a2a08b498e14a1e8a99031b62fc438c707a1351509351446c4589718e3e9191aa2822cc51a222aaf6674455652263b4ca87116d31a594ce93d6b5692aa4145ed4d06a22216eb48ed2aa2642513d5145547711615550442d452b42344545698e20c398771167241a94527e09482823ca10a131c752aabc85354120a50d03088a9a5147b95527a504ef0ad1325545090720a4a4a6b020ad454929722820ae4590725e3b45d9a124a23c43a5a1555042a9aa0b3444a69651aa414128b915e4b44d18714d4bc504d093d4b44b88d2942caa08fa46599004ac28972b452a82634ca9ad2ae46c8c979075544c081988312e1fc7b98125e066544a107aa68a894d4949e82a856aa28285289932c294790711f4554a691a355c10ad10e10e284a510625e4c88b03aa5e32c8c96529a41cf720a2822825297e18e2b44593d24a414b90b715a2957907514aa885088b20a0ea598e70b33dc4794620a294438a31665d8518519326a8978819463dc5f88720a3545509e9421e8888ad1342ec888faae81c4a888a15a44c22cb72be20c264ae96615a778388972bca88db1d44385552d0ef5744b94a0e25d83d0251f42b4c707514a166949792a20341d51507a1763e8db1aa88838c5d8ad1aa066439191513dca522a20c4d08188b2b43ea0a1262a815a3898d236534979251de36c3a9a1382e49292a2014a79792ca0348a91123422ae088d10571)
(k 9 28 0x4b8c70b4318a32b41293d20a36c2885717621c2cc15aa092527a4b84c9b621c3551102095a1327b91629a1424e5111aa22c9294131c2b4a69412324949590317221c6a88b5447508f13625c3d09a2824bc5b8a1186584358bf12f17e28c2fc8b1de1aa7b95a2ec2cd3d0552226d86d9c12c2354c08f70d62fca098e0db1266388b12e154690631342569e9390b9504be9a10d222c444a12f24644e5650725284445994a0944585516e2b46aaa216e1c4c0911132828ae8a30948291316e3a89592e1265785087a15a3b52d1412a2a285083b1052e4550515a12dca88bf17440d651410ba2b88b8ad17e7387b8599465d84e55d28a20a5698e0c71d4264b91666d84c85055d07a444753543b44d12d0ba3c8414ad1a42821dd5d132594968509160ba349ad0f25288191733a494888db1132dc2a9510b91e46386909a2fd156144685b8638899ce48c9491a46442c9908d0cb2648191b45ca58528ad4bc20c2b46a8e6134528af0fe598458972064bc6388d1d42dcbb08d2064b45f8331065188c8a30a291a32c4c8e22bc6194b206166978a54ac1044a47122e8882cd0b0561042b4f722a38c2b8bf16e1c65185515e2ec638a51dc2da5050b1132643a9b512f444a59391ee0aa9485997628a2e89288d294684c6a327783b87541425c354af14a4fc5d8b311aa880ea8f90b2b49691514a6b426af218e504174ad08234ae22287d))))
(br 60
(k 9 26 0x1290aa2fca31aa5148d0ea31c11ee08bf1aa4b47bac232c47a225994646c30c9711726c45ccb0bb5bc23d370d691e4b4c711141c4ec7197e5141c420ac22a26a8704a69453625d4c0859124b08930223b44f9024a8638ba2a22ca2095722e2cc7d1ad0813543893122c5345b48294d28a47c71902444458210822627687692e0c63895a2c21c4769322a209584a9e9691324143a96529a4e5112945786a85d0269aa1d45f821272175510b090213e4ad512b43e89908211525438822d5124a4a4590752e4a685992622a1882cc95266baa22045444af14d0e2454a284aaa23b42e97617531a11511295850a312625c5f9030a322c638f717615a33828d150aa5349785d12a46c338d718e24c8107f32c14511628c2a91508256a62768298933ec111454a318e5145c8a5216228888fa08a1f4a99150aa32c408ad1da8382093217631a4c9451027797a26e26c858732525142544798e1746a8871322e4408988711723b48b2a22bc51)
(br 87
(k 4 12 0x468b2968990724e4294752a27b8ed0a24445d931)
(br 42
(br 93
(k 8 24 0x7f20e4a8ab12e31c2550724c2546b1311464d8b317e20e2b25448294d0824a96109a3b841c9550c142a88898a3444830888e24383b4711f4142444a32f42fc36ca3082554a293123415128c348391da4a94d11ab88509512521cc2548997a082888719460622b8690951153b48884d2521d4518e2126254a89072e27b83890e22612a8a894a8a21c3e8f7234b7031cdb2845b85b9464145f8874941da4a851a6e12a889962621c641c888391962169b92a0fe618888d21d4948b31442dc468a3504234389612a2504b907b911234d5)
(br 99
(k 8 25 0x1d4872b47b89f1260ea4683a872254104ad504969452325c418caa8931b62fd31111284ac85048d262c484684229e8d85686a1424c5254544c4510671f42345089509a40828ac20558a65f51513e204618b9282584838988520811d4a109a1f47104a8a10ce282408a0a228a83484a4641c9611742b442cb722c42cbc9aa1c609525e2fc711062fe438bd15618c1c46906a5a43a95a41c5c81c65693e2cc4d8ab17a5647b8b7126a085c5312345744695912626c5587d3541084a8a2172409da08d514888bd1252228a9331b620c554a0a0e075284408ba11541c454b719c15cb31aa4b529)
(k 9 26 0x768e731a45cb08515d4989a10ad20c888ab2f21a45984091a1f41da5b93913e2e45686911a5e8418b79362ad290288ae2b49504f9da0e23e9111292344103897e32d030ab0f72b4574831023a8db0cb22211aa089b9110bd11aa08599c65b865a0e2566b8209862fc4449b08897a44c575412ac2224a93e11a2624a8b31862fc558bd12641cb084d1a44442108b8950ba5742b8bd0ea5b9020ed45c829293541144a9510ea12a3b88106a4a45f8e212b28647c9992525220c9f0592345e846a221dc2dcb31864145f97213145c4a94311f42c3e92520a20461876a0e15a6a8859ae8181748110e1dc3495d05e35c5583197a47c4193324a1fc134ad11125412638c8d0febc821c8d0d23588892909620c4d8b3262174468570d2124408ea16e3dd073bc41cdb25c22a5b83b8ea0e622c6b0b727c57c8120e2e45a4bf8fb222114468e72a64fc718b9166948250750e2618db08622255942284949311263b414c2106a1ac9c97a17e88815c8397a204a08b910eb39710bd1044188b050abe30c2b89724a124459411063a8d51150e72ccad17517452c8784f2342224a88127c3882f4751da166408e30ae24c354ad04f22c444b91860ee4f84f8e211b454718619da4aa5614226c204870b3234354970e724c2b88b13e1c442cc315320e4a88f9560fe3dcd736c41c3b9152621c4a98ab0bd11a2b8950d620e4c438a6e20e4988f9c61d4508d740ca3)))
(br 93
(k 8 30 0x2225445193d1aa23c2e93909591f11f0514f55d3522dd112b22ba509372462c2a68ed25429448c951da1341c92b29a6c46925216e8c8b683a8db4accc9a92d2604ac9ad2544451729a23e85888b063549b91957413d1c6ae9514ac8f9ad2fa1f4618d524a465a509a2ba494c2933584544e7246142464ed2523882dca151410e9e9ad26648c5580d1b620c5e85d2ca4a4618d504128a3ea820ea41c5088390e22e284b709a0fe5e8508d2494658bf2828a83897211e17e5185fa0e26c5b94524a11ea88d51de5848d08a82dc6ab0628c6d888a2aae8a8b1241448d4d2543548891720a38c949c14ac3b45d0955142688a91a50531)
(br 99
(k 8 27 0x9f90246541056aea9884a81a4940b4d508a3023552d076902b08504ad0f40d6478830c622c0889707f0ea1343196615c6d85690eae8a0856ac2c28b094126222a189360a191ea08ba0ed234210ad15d2825f48296527a4a4268634c47791924a5844108d1f415c5113d2940292fca50ea2342e83f9aa8888ba0e2165e4b293d1b6414949611291fc6a83fa223b4ab09295a5e81d4a507517a469721564a4838bd15a5087793f29e2ac4688f10b22e3f83f92e1f45e453c970ce26c5c89a0e4455112520951868a9290fa3bc4d85757c4f48a95529a4e47b92d0e621c4794110b2b45c88d2523a81cd15222838288558e24aced14f22623c9d90508f3dc859471753bc4ad3f0ae2ea0ac9b9364a4e3075262444469792ca53c9488f22cb7)
(br 81
(k 8 23 0x598ad132206254858e72522e5150220e2458544811322e4db076902175610ad123254310db2063b43584d2561d441096896aa64ac952062fc829291562b471a62115264454952a20684095111a5e82e87f0c32541fd0317a36ca106324639c7f05e4ec458959da1b64786d89e19c8114a12a4c84109511a508234db1c422c738d61da8187693711514a3f9071ae5f8819c6ba89595316e5f4559611aa262948a9a161c45c8468452845288b1c688823c710399da1c43589b0e72540e84b11614d1b616986408410db2ac204e31aa1b65284ac71444294b91320b74ac8588704f22c46c6a9b61a946cbd0334dc5c88f10611e1c45b9562167186ba063a82c84a8c32060fc438990b4a10950db0c61c42590723e30c752060d6528f71372fc3b4ab10b38c39cb7081264544b90992841d4bd1155d)
(k 9 27 0x20476845c812823a84a89914a2e40880d6642043d1753bca289e87797309542cac90524a3a9410592644386594a2fc5caba0b3454db09895635445cb72564dc948659c607d1d49914a2fc4c4ad0995145c9ee2a2504ba92528a4a45281117e2dc568b90754558505b8b25e84084211e2525b8e31aa4c41c4ad07a2e45289a2320ab2363a9662dcc28ef1b64a45e84bd4111a254418ae1569e8b91041da2b826a2e11a2dc810825e4b29291b6b084188d07792a1965988313244c828ea17452852aea30c5f8b90a51342ccdb17a888a10951422cc658711610a29ee32d432e623c21677a265b8254b717e718389723584a89911723c5c8a517a17345cb711735425e5b9054ac166409da14a16e5f8e225e1a4a110b1412b4d715f32c2f4e709912a294738bf0cb40cc30bf1661568a8bd36c2dc2e8999661ac4384a84730c2cd0f23e59445cf717e32ce31fc4a47681f58512a1ee4093127aa29110b71aa2b5810cb15a2945c8711de2dc751032a23f84a8ed2a29c8468a125c2dc2542091f2523dc7694116e2b8b91421a4288ad1021e82b89b1422e4568992f42dc959a923262c7b8ea4a8411960ea7185b9da19715c228e30fe2c961131216348529b6082388bf2820d25e8811721025083183a8825683dc752824caba0b21664a97914f5446d8a89c62fc3dc2dd3d1c62844c8ad1867784ac992040fe7685fa7a444bd12b594495035d48b)))))))))))
(br 99
(br 136
(br 54
(k 9 28 0x11325647c5758529e0c26189f32a6a42556d0e308d57d651132ac454b9115075594578931aa4884988d2f41c47799e25e44cb688a9a928c185611aa568a091714e5c45c53f0ea60cba93b28e2e29b8d52262b4b0aaa2e2bc8791424141b66b413d715944b8738970aa1aa488710f274424aba414718719ad28442d5506325e8a81d4b315629c828790b44546b4492f20eab28f92345e8aa95a988d09651aa2e44d098a661c6938898937244c4b712741438d852aa0fe57caa92f16e38c939412d64dc5e44d1796151f0a31792dccf0e216e14eb88e30e321c5590511f28e3ed5f0b733c2444d5943ec47d6708391a0c2578b91562f4489b61466782dcfb39c28ce34544ec718bd2be33c8292b1474bc3884d3bd390c315e0a72366d8a114330c8988716615e7785c8f20c64891e1863887799e08d9de479c611323cc984f3021e44a8310ba19c53a161de558828b317a29cae86d8e742c29ce310b2e467863156518598c322e4ac17ca310e1425784aa761ce4585799e19eb08719722ac53c9d84d21e22c738cf1722cc5592e2ca85841ca11cc47cbd2dd3d10b173285792dc3ecaf15611a42ca71434dc42c6d8ab57c29eb6b3a4c42dc24c8d5843ec285612f42de898cf96b1564ecdb16d1d4d8931165675690a718728d8105b8af23d7110e17a2dcb88a30fe1d4268cf1b621c830ab1b628d270b591a59830d3d25e21c8988b1ae2cc79051a6e5e4d48a7aca2da4e4b2ae66c44e4b2b3a35ae08a19f61d4af9720a642c469710db1fcb38ce9691b64b877b6249c3a8d75545ec858870b92560e4b09b1332a18ef165604938752e20af50c3f96510e1d4e097127a49d6d65450c1b650a1624c5b8ef10ec28b38b29074bc6da2a12722e12e778b738c44d0b17a216678a722a1569795a0ef38c27c7f0f233cb88479f657c5e8db41529)
(br 42
(k 8 25 0xf949444d4d1796048296f0f9061534534bd2da1c47313e11a2281cc7511a1882c89a53ca6b0ea993b2ae51cb888d44ccf93f2620fe5c56707336c1883ca5e14d14d2f5d515644c979610e20c4b888d08a4ed7d089ad2a78c2a0a948ab93b17120a5345926e46c9f9311223e4c096f24eaa8bda82036184a085385592728c46d2f12f51c28d0b0a1414750e227d5d050a9a694558a717a20e2165692f0fe5c446a5253c1884913e144348538f229a488229aa15a3885ea0a15aaa94117453428cb70fe2b4539a52541615e48d0621e45585d2e233c538950e22845e955282ba8298d715621c574929414bc2345697e30a2ec9892a12a306439f60b92345e9072da174aaaea1766749897935254c5592b24a29cb88751725b49495536d15)
(br 60
(k 8 26 0x9c89309538d3d17957c928cf13d42c6255524e17a0a722e28d534f48d89713953c2c6b0a862fa9f9272d2262aab4a0f92fa5e49792b27213c4b9272d25b4aab4ad68bc93f2865a4b69556142347ca9a0710825e5751841d43e4a511a6156508a0a723c598e314624c4f4712764ac8da7a28c719791f639c93838aca21c458519365283888f42c0ea29c51146488518c612a0ea12a4994e2cc228871361c8a39aa15f1d429c412b417e56925136104b092b2da554b293d08a1c4c08c218614c4b8611f215c488450e224c4d0fb0e636ca69391de5e85288722e4ecca97d20a354a69551364945e8ad09a4faba1612f529)
(br 79
(k 5 11 0x7329c2550b14605d0947110e06c14843cf903a459151152343ecbd)
(br 48
(k 8 25 0x1812944886909a55493838ca117e2fc388a13e48d1652445785194e14e8384889e9420485399eba8294f91d41c52907caeac281f6ba9465e85d89107421d4f1c6468772161fc0286912229c4d87306a1c42e850a0e8a853441cbd5d4b2955282604b885d4aa91f6947122a9c824ca30e21b6106518468e221c59aea1460e84884a1dc2cca51a50d428c4d0d20688a810ea789718622c5989b0d6ba8692f65943991a5b8928593540411641c5ad454ad0bd1361d46d8478ba0ba388b320a2fc269711aa11e2cc2bc712445687a0b316e36c23c418cf29e1dca308d1742f6518ea8a8251f21a46a98515a294450751656845e9952fa2cabc9051d42296d2de1ac2c9692842369c9271364ac33c4524a5e45e94a3545e4d095a13929448a82176244618832d26045b9a12f21a45e89a27a4e5550b715aa6856a2a0ea1c8146978631d4a78539b641436c711860f42b88717e10e5b84d0755d)
(k 9 32 0x22a22a2c88b0c635c4784698614c3485188a0441c8510ea2ac1466d8a186b30c4ecbb17a15c2fc3f8e221c42cab11f17683871ac2534951151422acaf8a719e42c3a8ef2c2494aa94d09ac288589b14230c5986315e3e41c84d0d21e84a9851f26a82ca3a96b1de38c9e91511e1761cce720e36c950692fc6184797a1aa21c3d09b142388cf10b0e233c4d87f0ef5acab0c61355d0591160951d48f0422342543f8620fe2884694221c1769e87311e134b297508a33c858e22726a80d2941c42f43a85930e4685133a14cb90af15642c47955095131272389423a8310ab26c4b85597e53447c4995e1e8739662865182bc3d2e41c40f50b0721a84abaa11607a2cc4d90519e9c8c9a4a5f4b08972aa535710338692542909507a3e41a8cf1261446a81a1420a24aaea0ea11e458d51655c4a501cc2524e04a3f92529ed281506a5b4c28ef07502542cb69555c406a128ba26ca710b1aa23c19c272cc92a5e46a8512d25f4d69852aa17492b4a07a29ca694a7541d0539f2268838712e246828d3d24e234b496d05d5d498851b7a5e89e82892a0e736c2acbb0e72544b8a51262cc750770d220ca703d1aa398210354a71d4508b31c624c4114311e1c8539071342e43544127a28429e1e8e20a6268bf3e423cbd03890b19e1cc750722f44d8d514a51aba0bd28c208510e24e4da90705197a4685d12a8a9220e21d43388709b0a4518c315e0d24584d8362ce189750b28ea8583a8fe0fe6a8f905f1641a4390e62e41a406d751164684d19e5b80eab488322e4ec9f95728e4c46d9392aa6151514a948ad))))))
(br 152
(br 106
(k 8 31 0x3b87f1364882449509136ca68969171365d82ec9124a4bce70691227b9052fa5547506d0ea3e8bc91a2b45284502909529ca90104952163a88d176044590420950f4d090215e38892885a5a1885347055d25e3e47524a5f4aa90514a2b4491790e72a47b8690421f436c5136a2ec20871256294aa88d13467ca70e65ac3888312e28cdb15e27c5b84a95610b36c9d8ce43c2dcc306d8ea4ec8d05315e2a4e704694e28c234330ea7d83eca91ce5d80ce488723e86d9051560cc958b712f42cf709110b39c6b8fb11a4d80d25386d9f22a4910fa144618fb04429ca509514a414878f70e23ec5d88faba2482543694e2dc389021260c62169d82507a2367c94e30ca689b176144828750fa2944d59401f94e3a8e70e220c7b9220ea5687d1022a850c6ba162167b855a56136978979861464bd1b03e9ee1e9da0e22345988f1362fc8288b15a06d5c5453aa1d4088510420c4d28598921549287d14a53529)
(br 91
(k 8 25 0x1465744d8858c190f5742ecf71563eca682fa2e4a88b8ed1c63e84a8c34b412ab294d0fa33ca10ad4a44a42ec5088d3dc4545750b4bc5547daae1293dce312f2f44bd1b24a3124547b92912f494a687ba761ee718ad59c38c7d8f71de45c4587d29aba8aa25e28c769f22ae2ea5e8954145788a9425855f2c29e8af12e1864a877956d68a19f60e627845c95252ea8718ab5c41f64aa360ab284350e749c12aa18771262046b4b3942518768f74e42847d87509e49c718211ce4e44087357428cf9071aae8282888122e4a449ced1f45549c95d28246ca29751f22528295a16628c7391f2ca454a795315e4e43bcc315649c8da5e10628cba8ad1f65e8da07f3dca687124a2b42cc9511b42c38d0505f2ac254a30b30a40e28b8772561fc5590f29a494598ad1cc4e4a69760e65e8948f705d9454a4711023e82acf74bc0a48d8bd0e2254930f72bca9)
(br 81
(k 8 27 0x11e6192a568db19e15c2683b09ea5a22ca510625c1c4ab15d4644b49f2e211919c6b927136134929020c34548d08b156092468751544b42102a9025e83a8820ce4a4a794d2720c49382527a1d4a10f92764648a9411da39c26c4550b206216ae871232204672442361b69c8e3aba3e442d0319ca990525249c6d0f70ada5e858e709147c39c8ca7238c6b94d24c266858bb1da5ec42d2726e35c878f711b38c38d292fc0391b45e8a511ab287ba5e2a69e84d12f4544bd0b115136568929f60da948719ce1062046b85908a43c7d8e7136254568a51561c442ce30d614e49a360a62b54d2a43dc7d91b0e33e446c931ae4ac8187ba5e12f4ed150db30c3e50f0bd1292fc7185f1b62ca57d0f1f240c9793703545427d531f61633dd2b12b30d0b13922c22a8591b0f740c9788596630c718d73b543)
(k 9 33 0x11b47c978c314e22ca094711f26654d0b1632ec46d3f16614742c8c9c617e21697b4e4dc23e6d9891c6a787312f23e55d7b0bf49c42c619de21646c4f91525446ced085a5e3bc7c94128e5349392d22a47d3d0a91ce53c9e97525e69c7693718938c30cef1665ec4bc8da162323989f4ec26645457d1b276858ed26e1cc4a4ef24e13e7194f2f6a189e9a729e4cc458ed13e2cc5d8e345c4bccf0bd25e5cc368952ae126a18ef1065343988598625e8d86d95e236a79ae17e45c42d2f13e2f44bd2543c29c528bd16525e2f4912aa5144a91709255ca686d41423e4f44da363bc768b317635c4f92721e38c828cf4e44945949f92716638c42d7b2ba5544ed6129e50cab8f91ce548c329a1f22486da721d45d89119e1b49e9f61b62bc739ee0bea16624a6939392979a52ba1eea192d2ea12f42c369291f228a828ab19e38c19c7504a20a5087b8424b5790259521548186d17a18c5289f1062ac9389b0421ee9495d0e4514a094d2ea1043889f2541b4bc894a4a684ae9392fc1c4504491411d45e8a111a0f494859952152718858da19eb388db2a2527da2a16625c30d030c35341889997e554514b89551868a8ab09b4e439d1b17138c8283d3b4ad))))
(br 176
(br 48
(br 91
(k 8 24 0x9e94524a1c6b38513e446c859de1f65187d8e3414499070a12264fc8399e354234519da2369d84dced1455351704f464284368392e442c20c392b44f44dd0b21e9789d9ee23638c1b4fb057a364bcb88ef20a49cbe94d1022ecb290b1eec1827a2e08c4f5a527e0f5291170e33ec1f2899de5944a50716f42c768bb2ba3dc3ea820ef42c9f8831162bca787524e2167d8a323257cb287d99e26e4389d9ee1f6618ed13b45c42c599134bc38c948fb46d570cf11342cb289491341c4148710b3e4152858bb4f446c9490b51c4f5170fe19e768898fb3dcbd)
(k 9 32 0x1f699a4a9e95d20a4ec4593f16654d0b10e24c6183bd254642cd170a55049c8e30ef19d16c4b8832d233c5d8fb44c5042bd190fe36955089a5ea78f715d25e2ec9ca6e28a4bc61a1e1ae18cae94f2aa4649c9412523bc578830da1c667a4e05c54536d4727e1b6858419ae3b49486baaa4f49b90f24e29e4dd1713d3bc38c7790b27aae8fb46c1b6a292f0ea5045c89794a2bd4d12f020881a2e97a1638caa88da0a5349c84146d0d6128368369c61d842c9b2f445c978812525384bc813b42f4792ba1da54822c632365f823ccf3dcad0d719e19e8791b0db3ec768e30b31f625e678b2a1e5550b13d2162ec719031f65545f91321e7b897897a5243c5695d5b43b497a9a2062fc53cdb49ca31412263ec9d8ef2062766d856a8e4dc28cb28db1ee1cc9e95d26e85838c948f71ae56a2e2165e8a29f215a28d270d713b2526d8b32263bc939034bd4302267ca7a9993b1a14e4bc8a32ca3b44ed1b1f627a6d8f70930da28c5b5732d25f4aa97717612f2f5a50a550429cfb11a2da6787d8aa30d290aea5e27a8da1e2525754d0bb12936c54d3d49436c5da4e83851c9993b0e64fc9383aaca5550b0a730c2269992625eda84992f43c838871ee34236c7b90b45c43c4dd173b422eaa9131ee2ec9d9951b607e234389050ba2ec458751062fd650f70745544984a1262b58529a4941ee3688a1528387914a6942a87d4a4d5))
(br 72
(k 8 20 0x979362cc458bb0d725c9b8bf12a44d0b15e20c14c46d3b20a4e47188b2824b4db0db50c38c5d90e3dc216929f61b64147190f13b33c414f71f60cf4bd1315325e29d2512d0ed59cab9371c624ea9897a0646cb28db2aa8584bd0b26e4f47d92d12f44d4128c4f43dced45c4ec9789f29e5d45388f06715228cb288f44c878b2a3614c14cdb12f49c26d251ee3ed0711321621644cf714e1fc595050bb21693893a821368b88b896955146859da2ca928548fb204d5)
(br 106
(k 6 19 0x811fc6b95a40ced1291d43b44106d174555650751e43b4438a20e24a84a8ae0a91da4095d29a1e4aa9450824a4932720953b4bb0fa15e17145c812344a44aa820e252839)
(br 56
(k 9 33 0x1395746daae5c44a99929e4fca192f1ee1ee9c9830a53e4519071262ec0a11b47d9194e49284933c4e5a52aa5342a47ca8a1d5652da4b425446a8211b24a2043aaca255050d745c1b6124950da42c41ca31f626e718295071f61425199e1d444c839ee1ee42c5b8bb07a21c498cf0f20c6368fb0ea22c8f04ec4f574ba94504a0f440a4a0731863ec938b7216368790ea38c5d5251764688290b22e21627a360969c633c938fb26646c6d136216558509ee2fc088250fe1343a8bb14a2ea7a1422a8134552b42042a42955730261441c9388f1c628c2e81d2724bcb684622c61a5a1249291b0a92363ec6187f35a33cad13d0ea174569ad6f4204b907d04d114790a50341f45484a15a23c57ae20aaa088d07b8e32825687ba5e0a6268a088b33c4987905ca822fc5096d24e35c8d04525e4787d1ad30a2ac4b87f1ee0fe50a0e0fb6b4b88db25e42c4f0ad25e0682292f12628c4bc83ada42ca904f14f38d1b05ba1636c67836d4338c38d1b20eab8da03e952d785d16e1d41488b17230c46b4a9485b89689f1264e421c4aa363068395226c5f8a295a10716e30c9d89e2b50f11b2042b52f11910e33c8294d0ba2b4a30ea0b73064a8bb12457454ada25e2a65686d20e654b690527a1743a87a146464a28aa1524b436a5214328c4d89311e1ac7c97221e45c25d1b34a41c2fd7512640c4d8bb15a5b48d077a322327b907504ed)
(br 80
(k 9 29 0x27649c33c8296f11b2169787f0b72369b88da6616e2ad274f40690309e94f28e4dcb289e20e5491b20a338da69423636aea12f23636995574cf1ee38c9d9a11de40cac93320e614b68829b66f4d295d25a0ea1ea722164ec8288ba4e574b7882af65645ed370e620e42d2d1ee4e436c6b91b20e978922761b61fc9c8ab1362cc898cf4bc46d370a94b4226b2a66a282dd1711e1fc43821ca936c4ed7906d42cbe847a0a1f44a84a07a11e2dc719392ca27a938db1b44e51b3e412f1749c81904a9e88d1f24143a88192719e36c3e55512d3dc828b293946c4b4e31b4a3022c954f43f8a320a514408350fa3e43a82210256854a9a12d2ba2ec528b70ea9e825494494da84b88a3e4a191b1ee5b4569172aa5343486d17a2a84684bc24cb72163982a92e46c28d2718625e4690211a5d8a52720814b4450812b42040e92715a2f47508d0ea208838b703a46c4b87f17a4e4b68a518623422b7a03d2dc569520ba4780d0a907d2f4250678b69ee56847a0e65444d551071f69e897a0a0be6d85b49796720a674ca92d24e568522862ac8b9591b6c285390b1c68d81cca708f50c85853a4e38c578cf12e5187196b2761c68d8ef25a1c69393f12d42cb71b529)
(br 82
(k 0 0 0x0)
(br 16
(k 8 30 0x2ea3b4c490f2363e4be9850694bd03a6b53d5948295907a1f4bd2348f0521f4ce9b12ca6145697d2b241425c1d34a94856a325342352514d4b4a288d8ad20a4949681d08a1f55d0278da33829d3d2ca3b42b92d0960da249190ce1a4d283d0fa574190268a713e234a29172b4b294117a8182ca07e8d95f23c318674f48c85ba5a14c558870522ae4f507117216c194d24a0ed1cc7c90b14e46ca689b15712ca313d0b742c9391922e534a28839da0f4bd036c8f134838570d629c338fa0e63b48d8d70ce08a1a8531362162f8e308f10e3e97d15725a5b94d035234929a50ac91e1ea522ea3b41cd292b4a9029c6d1861a8cf0d21244bcad20a534929a52ea514ae8bd1e417a518aa92525a948aa4087688d0ee21c7c96511e4f4248ad2e412839)
(k 9 34 0x2522547d81d06a1744901a5541fc7188392a2da6788d1263697528a12a1e85b8951f44a41e8bf0fab28569da0d28c8968cf0ad12d1255e50b20e554a68ae9f23a96516515aba8a086d0f45951b07c8ea2a85942f4db5d4ae8872aa3dca69a11261b4a90754140921754114e53c839552368b8b688390b24e24e9791b16e1340e84692e1f40d42f87d13e21c0d82ac8387d55c450a20f4c29592a46d20a20ad281e48d15428d7d08d5342de898ab146564af8549ee36c2b52f0ae33c8389314e1c6b69a50aa96893850cad22e1442f4671b4ad82b4538a302a724c098713ee099d2b69687f06d0f4d298520a5c844c5511e2b43c9bd15292a5214e2165e8ba95a4148b8551728c843cc311712d4bd0b19e12e838ab12d38c6f51b206768358ad0baa29020b71a4568a30e41b43484a0a29521528d85718649c29c5d19e1fc5f0963684b8b71244985b8e622c19c2910e11a4d8ab20406843a5a2ec09791a3993323644c6192713621c0e9024941c8408bf1240d5a525a3dc068bb28c3a95d04096e4bc478af1ae0da8d851a0e3e4228268732341c86928a0343c97a0941e80719028b96e46c838a71244fc3c8b311e2dd2f0a303450cbb1524a8b929a4e53d04d9522b41752920a5c40c95d081154154ed1f205422808a5495d0324085d0f23e84b4811d40ba968d2102a293901a043a4a4a4829024f42e8750f41c8ae87d1242882ca3b44127aa087911e1445192a09411))))))))
(br 160
(br 72
(k 8 26 0xed21624c5ea321da1845d0530af184712fa2042cc5528c7783b47141c24e388ea2322bc35067a0e3e81856511e38c5d9072aa5342a94525a89849db56842542ca5d8e21ae768f735415e07e5f8c22044a89f1da2325e8a50ed2ac234b31071f51f0d545c1435d4ae95536a518518e22329c91720e5151506122a2f44f8a516626c9588f0756d4859f621612728cbd0e21541b46731225e0d8fb0725f441c518ea0aa1083a8ed07aa688d2e42ba8f8e319e51c1e92b1da5bc3990b17645c8b0ab08d41c2bc75312084e883533a5f41c897a2a204a28d69072e4d0b520ba1152bc7184a9762ac7104255c234b90716a47d94d2fa06c458814f41da8383a9ce3eca692f1ee0e328c5da26146678769aa1ce4bc468d51662e51f0ed1fc1c4558af0ce3dcbd8bd13e104599271728b8939de1ee8c84a8b942c29)
(br 48
(k 8 24 0x1b61065182a90b2fc2fc970bd15e4d87d28a4685e9020b24e4389761c53926c8d0a31040282507a15423c4d9851740e94d06a0442bc7d02492e1c45188f06a2c8468ea3540ed20c8d11e7b8772dc19d1c49c9272666a489aca24ea695527a2263e4858e327222c4d971186ba92917a5281b428c5911f3e40fc931391ac5291a6a4164528970ee11c9ca5e29a2048f0a307442c5b8fa14c1a89b0ce044b306333a4a41c83d1025345b85504194d28c339172524ac8f86b0da0949e8492f49c84115e5c8294518692766145baca514769150aa1b46a85f9028c81da409360d628c8c90625c2e8290b2146208898d21c45287704d9863f85191622a3ec2e8e31454a4164ed23439c25c479c65f83383fa861b428c8f10345c50d130a35ec4584686d0565b8bf42cad)
(br 16
(k 7 29 0x20e2dc678ad1c49c8290361a40ce8a8921851752d28a0340c82bc618db6b42f8ab1024f40d8622521e82508d30a2a84d86d4641255d1f20ce28cbd0cf04b1c4b905b8aa0811862cc6d29a2f48d1f2094930bd1f46a85189b07a1545c8ae2ec1c8a5)
(br 64
(k 8 26 0x14709b1fc6d88307f3dc8388d08d33c4b828cad12a71a2a0bad495a4bc8a8db10e5640d6388359065185192e25e3f86da0e12e8c85688333c598229561725e87d1b44549318120e574318bd2fa2aa8a82ea5222a575592ca1b4750b91430952dcbe83511741c46a2a33c3e8bd352464624751541545c8bd25a254ba8715340352e4948da286b692d2ba1f42e54d2ca15a3a90712ad083883a97208842c3f94310e22e3525e96e1b433c8d11612a4188997e0be5989204433cb94f457c4bc4a92d0c6819271ee464778e70ad42c3e8e30e710727c498d71060641887d0e72545e88a98626c5991950c4f43d3b425e50c2e8ef36a4a44b94f1ee5949e87111a1f45b89b0a3254838920440f44b8ad2e42cc5f8952ca26c7b9071b63f89309515a0444d83107a2e47523c13628c7502224cd5)
(br 8
(k 7 27 0xad0968970be5d48a8670c65547d93d0a612a4584b83a4a47cb8215a5e86b17e5944915e12a5189f126718aa5690707544c7b85ba7a4e429867a5e18c26c438f90c627c3987f2ac15a3a93d30c4bcd70755942ecbf1b61366a81894623c578228ae8ea5285687f4a42542b48706a1a45b84a0b70d24a9162564983548982d22e3ec1292a3e8e20ed146388393424a49c84520e594478bd1264f4b9)
(k 9 33 0x454216568cf2ea2ac50c4920e36850cad17e36c558fe216c484697a15a11a8aa5e24c175390ee0b76745e88d0ee4e49502f4b92aa3684a10622c2dc9519c2b4d50ad1a41aa4ec4588717618c154ad2340e65692a2bc5584a86d25e21c6789328c2acbd0d61a4ed07f1da3551902dc6d23424d19272b284b8768e31072ec1892f0721763f92a24c12a7a0948fe38cda86919e5693d02a35c5982d20e1dc128d52ca3b4499191721e83b8870fe42cbd94f1ee24c7d89f2dc41d1728a4e46d92f05a3542eca31070861ac7d9564a95503ba7645c5d85310e2ac4582a9aa1fcbf0a34a43dcaf08d35c28c579060da19e4f97206d38c3b4c322a13e5f90725e2ac21640c8392b1f645c5525222c9b06b44c38c8312928c3b8ba91a1463ec1fc6711a6787c8871da2fc338a30860870fe13c778af24e40c838d525e10c618ba2ac6d055254252b4710950bb28c5f8b90d212a1149f0ba0941e88b1aa24c3f89b15e4782485b89f13620e559da2bc1da2497a092349a107a0e4478fa11a23c6187d0fe5284b85d92b1b4859270be1744f4970b741c625b10492ac348312ca1aa9683f8e21567d8824a80e64a8c312418a2a0490e24aa7209420c55095156a684ab521462ac2a9ae0925786144927a4d8b909527215628c3186b2aa20c579d90a322c5749711a2087c8458aaa7862d0b22a1884b4a30ce45cd68c2a2ade84384a1c128c4556720e3541488312e3682a89c92f08d33c3ed15104a68d5071095130556a421c9c9152e4ad11e1362ac8988f1660e29695515e0945e8fa1072beae93d2940ee1c4ab22a4f4368293522ccb683915e24c4d88f0d20c4528b90f475))))))
(br 184
(br 56
(k 9 34 0x5d4a2818a4a464aa95d1524a44188f4a4828571264ac818479b61c67c87f0b733c514679222ae28c4996d2565750b0a945c6b84790b0fe2dcae9032ea51467a5e0ab95225d293542a4770948d528e554831f245c8592f17e23cb49752ba414ac8c313414633d650fe558da8a928651d191b4176488ab16e24c7195d1524a49b018c2191e5486125e1ac3f8af12633c558d51223e80e32a49483123c2292b5941224794d0fa4acaa89b1844a4d5294244750af0fa1a45d96d1862acac84d2320bb23cb729a1d42e8054a94943d04188f13621c5b95225e3ea5a08716e11a479c525a36c2dc7d0c30c42e89b34a495290ea5744a43d2ea4646a94d2040fb0c31fc9f1463bc8d8a51362344b8528c20da28c8d9810c62ac4d88d152858aa89a28a6783fad20da46ca189b14a234409c62bebe854d392de2a46a89b14a968754a4d29751294948c95d29a5683dc6191314612e4595d2b44d89317e2ec8c87d1025345510b25e674c293f0ea28c9c8ad2da4148b9590aa4b49508d8db08a23c5d8932a42b4fb12915a1ce478db19e9c8310358a62e89b0678a62a85b88f1134bc6b8fb27236c9503f8ba2ec4996511e1e82b4a965416e3688721615c1e94508a26c2a85d184175252fa0aa3a88d89c96d184a291712e27cc492508f42c3b85f93611e4085912a08a188ad176468549228a8438910c620c8d84b19e144a68ef2860d44d84507a2ec3083f89305728c438519063bc6b8d51561567b82544796e28c1a83d1aa20cbb09526ca909494626c828d51341ee488ba12a3a84d8a320a8185b8590da2548d06d12928cc308f1462ac8109514d2dc550a323e5f83f8a38cf1864391711a1844e5051051ee9489497e0aa6a89514553430d192b4ed)
(k 8 24 0x1451aa2ccce88da5e7da8640c2168aa36bc88da2e23e6a8ed2b415abc86228aae8948223828284683d0fa24c4b8b2352ba88a88d10e36c829c14944549492b09a494baaca3821b4bd12d464235591a10979aa46c4690b10b6b48a99d2ca1f45752520abc975092aba46cb687d27645c828d51da185190aa826a4abcab20fa2b5292a40ed514611193dc678e304d4941892d0eaa682349486a13629ca6a4a354ae92d1544a8548631de43c4188b1662ec7d91b07d19e2f2718f739c1b69792a12f494f90afaca85897a0a45c1ce9c9da24abe8978cf1b62264dd2d28657c3a87691b22a0da5d46d92f4e4bea7629a2b83aa4a1b64d80a4334144e48d08d3e425eae96d2d25d50b28c1f27695d0ea53caf96525e2542e9991045e48daaa0da25485a8a2361da1842e8550ab1d40d5450c61f5790a95345341a92f0ee468208fe1569b89c9361da9588f8bca5aaa9171792160a52535491))
(br 140
(k 3 3 0x2ca4147691b)
(br 106
(k 2 2 0x2b43a8ed)
(br 80
(br 208
(br 91
(k 8 32 0x16520c4b8871c61c64148f8c7a5215c778da07d39c3d0121a41a48f9f22723bc7ba5e1ad4f52d0e720a4a48f92d1de0247caf22ca1a411022a72468ba91b1b49320a4ac779a532a5741e89f13625c4397d352614ce8525345345907c8e75d4810e72528a8c4a2e2724a84555320a3bc7c9170220941e92d12a114408bb0c4414ad03e86d30a3dc829594a4a28aa20a22a3591707310621d290e33ec0887d84a1c63ec430fa2864d82a87a46c4e4c31292ec5d1294945642e9a52d26c4569952fa5349282a9020da7793b1656144a8bd097aa64a4a69ce1c63ec8292b176ae834a2e3a8272a994d1de948a6afa594c28b2a0a1de4f55d13d45427a5e98541c50c3195a1534e44e52b3dc35a898b2a0a678595051eeba8a68d22364ec4d92b4bc2de939530cf4945e51f2d24bcc09f229a4f497a2e3082b5452d249c8f91b2a630a22630a4a45c7c895129414b293d039a7a25d891525750b)
(k 9 29 0x8b89c844d6d09b4bc6195f1f641495a5225aca8f90a6a5241d7d2b429a9caba15ab489c9696244a8db14d4f44f456aea2d64a4898bb27a36c829434941de56a361432da5e4c0a526250b054d4324a45c8d8b6a5e9493d4544a44f5171f2ac96524e0612a45e81f6a9867a269c9171c642c4bc858ba0ba5e8da20ac289ea0e2a61d54d10b22e2163690525e2549117517525e9e96d21630a82854ab225e9689cb6220ece9f209da3641436d2f13625e93a7242c8b92d22aae894852a86152a698920a4bc534751995a47c8a29155744395a23e44c4f88719e42c3ec229360ea184468db2ec618814948f0f704a11a25e29d2712e26ca98bb4f48a82aaba60419e928f95644b4565254a42344d85d2ea15957c24c61a86454718cf1563684992925a5744d95915621d2f12a9c82449b4142444692505d1543b8932ba22d0b09b11a42cad1531294b4ae9032764149c8952ca5d49ea9a0bb50cb68cf2fa19c858ad19b414c094d0aa4544e443a5e22a5b44d93929a19d29143143594b694d61450c4e48d24c610f96d5390e64dc9592f0db0b4ca9852da6044089c86132abc97d1394148a8a9a52126ac90710e1649684529a2545690b2a4a3))
(k 8 28 0x22e5748285b8da2a64acad94f28e3ecd297546d891ce1848aa7a764e293f0816c4ce82dd154dc28e8d8bb1ee33c4153307a47c8aa72286a6854d8941c534ad08396e57c85a5a44c7d91b13d65c4f8a1aca4dc4d854abe27aea85188a1ee57cbd15f6f4ce8ef4e4ca8b39575b4b497d1391ee272898872fa164b4a2a10b1b52d1ad17a6145487f13754c4b87d2ca57c4f97d2d28385b8aa17a13e8391b27255c4793d07a2a54d12d20e1b4b593f14e4acc29672da36c534a32ae46cbe8f720a454b293d20444c718b7113534a190727e4ac4b4f70fe42c8295a948128611de674c48a50a96d49b96d2862f4408ad2ae5348588d22e154f9))
(k 8 25 0x14d09e968bf12a4acae9552ea624625152fa10e7c8e71b64144a4ed12959425455ab225a534859291569e82a69e96e57c9f9652b223ca793720a3e4769791594a44a54d1b64cd570a696514d4b52910b574455551155d442caba7a2168188a9b61527c90528c534af93f2665e4519051f215b535291da595a9073a864dc4a54d1155e44f53f2062864f53321e183252535431da96ad62ca2669e93f0ef534c292b0714a4bc99d1292b51b096a9a12a498f92ca3dc6781f4a94a444cad13d4544a4bd0ed55507)))))))))
(br 93
(br 72
(br 101
(k 7 26 0x17e3996135a53c9691926e5048b99f11726e87867a7a27c7692724644c29c478e713e67c0f84794622e898bf42c5788787611e4dc549ee11746d070f723695891853a2e12a21c519170ee44c3c93e5e41fca90a90d44588988714645cf911e0c63e8899f66a8898bf1ee22e2bc8c8f721c8a95121633d030bf13b2222668987f10f6849f09649c4186327a28c20cf71334ac20d0307f21ce3)
(br 106
(k 8 24 0x2ca2e95d47ca736c4387920a44c7b94308f2bc8189b1d41749f0313b41d44d84d8ee1a8188a72944687d0ab2a22261f42887f1c67682d8ea1a446c958f720e53898a2e03aa4e6da160f21c4a50750ba51845ce726c9510f10e23c7397910527cfb01f85111e20c8287d0a718c08f1fca89430fa6d8ea1a44d8819f61ee9583e8538ea8b84f9564a85511a1c8438a50db22e39c4d8a71a42587702514a1e8fb052414208a306a234a90750750c6518a51f644c7b94117e4142e87d18447c22d1317913614e8fa362e449c75091a4e7d851a1e1b62fc4d92d2d64950b0db25c0a64f8fb40c4e4969312bc44c29d1141c29d171173b4f9)
(k 9 27 0x13908fb160a67c95639c33d371f60e33bc858184a136c678779ce1dc4f87391617e49c858cf106284ab1f60ea3e87791b1b639c5311b17e2343e8770a633c731511f28384aa6e2ba8aa2213e39ca38af26e43c8b9b522a0c47d857a7aa98838ab0fa4f48da4a1de39d670899232acf70ed2a4a283ecbd07127c29c828ea2bc33c7c8129de50d1110525a44d0f0cf48c718778cf45c2262ba3613d3bc919331c625c96888a2e33c4f9562268383a8578ba3c87c90e26646c0e9071f245ca68710bd514a186125a464db041d9b2ce5349291719e3a87116107a2ad0513e21d5d0fb1b65485e85e9de59c96882a4a3ec464cf28241c718fa1f233cbf08d9b64b47c8ed0fe464919050a29333bc8391954436c41d1b22e38d6b0ef49c2ac4587d1da1de8596720a0fc91b3e1569b90f03b9b65f846d170cc3bc6d93e14e4387c9053ec9513b2467b91e10e27c5f22a4ac8990b2fa5844ad250ee39873a2249c8f84f88738c3dcab0cf26e47d0312610b184a90f715d33d070cf2fc2f48f05f9ce33cf909746c47c4f87709f23cbe91108f33c838ab36c1ee9b8e315642c498e73ec0ea9689b2220ec5f8a921617e4694e518444c49f229c24c51aa26c450da12160ef3e47d8cf23c0ae8891614eb088d13e0c4b9)))
(br 84
(k 9 34 0x7f27c0fe508f72dc4d8930b09154e48d17b2ac234e30bd03591a26c6d9421f89c83f91a0f71c6879291f23bc6d8168fe0f45141d08a0fa268b28b71c45eac21f64b47191916c2356d22a0c48f09ca7a27a719452ca3e49392312621c8187f1b63896d1eeb088d22a1e41c8310b24a846c9e8e260c59838a061fc108a72fa4a44996d0f72f47c99607c8cb13c710b62ac5e94a25a12a11732c858ef1f6278790721de2fc610cb5b4538db117234234bd25ab09154cc4e45fc2dd8d0fb26ea290729a45c2952914e5b5612322348a8316c425405f10e478a51c4a29c505a0f4aa96d1b62cc7d89e0840683914e2f4268a20571844784f2da32c4a91925a6c41fc710a10e25b54d0a10848a8ce14e1a413e2547109624c3f88713b39c4546910f134828f72dc43ccb06212a2d88292929428a4a8870e621e4792d09516c1e84d252034510b72f446ae21ee23c23c710f22c28389326619c2c8510a12f48a88d1961a89485b06da0e2fc938a50a13bc36d0b12932c2f4f908f23411a77a8ab090f20a9286d8ed25a4a4584f70c21341c96d14e5e4d08a291a1e4829aa0e207107132c2325a43c1f45084f9532363bc858db23223c7688390e2ac7107a14c2089e0792f46706129cb6ac216422665ae2139584858e323e46c559192ce4ac9490512620c2c93d0fb1fcb896e20e288279aa0710ae21cb70e619c478cb1f204f4b4d52da1643c8a72544f48d60424c4a8ed1421e41848711e142468ae92d5b44ad2914e25a1c8508871645844d08d354284bd22a5187b8e714a27c216b289f1f41a865a4a196539370ce2ac494bd05391e48c7392513e3dc9b89a2ce0ec5785726e2ac718670e616c5946b20a5b84f43c8a52545389b17a5185e92b12628c5b8a54a436c8b9291ce8a80b2828e31460d26d9291eeb29aa1464544552905a584a28d523531)
(br 36
(br 74
(k 9 31 0x1613b47c8e70ae36c0893320e4f432c3d256022a283d16e4e4a99372366b47391f3aa9e8ed02b4646d92b13904f3bc4f5171b64ac465592caae8068b0a32c08c2b6216e2a8a891b5147103a94641c144ed2b20e28c8e71662f5150cb16e1c82cc77a36534c19031b6454b69595e42ac3e47127241c1493724e4ac8c87501a6a8bd8731960f94f49b14a28c91877a061da2a8db22a355c107522a2942e8e720a3541c44d85d11a2946a8cb1469c93d0c428c2acb71041de45c710f71cc598db2ca1465588b9aa2baa885983faf61e85b8d50f928ce30b2a2ad886192b07a16628ce32765947c89b8e636ca888b95616ea98d529ab48da8da9aa17c228cb22a294de88d33a17448d3915d544310720fa075574a33b42be5b8a323c2ac4e5154cc1fc8a93316622a1c4a32325841c8aa22aa2a820659ce28c778ab2568d95327230c8184697e2467d9050b73dc4142fca321e3bc7311f36c16e43d3d17e40c619051ee36c5103aaba3b45b8c321e45c659390bf5145748b9ee3ec515050c19b6a69aa1463b477a6e28214e6d8b595f32c518c31f64143991e988988a691e294469070e31b62567b834a0e2953d12b1541f49ea7227246c5959d454a117309b2fc2ca6d84ace34f48d9371074e4618fe075574b2ad26c44dc51ce31ce2f461a1e1cea682b8db4140e2958bd3065a4fb08f1ce36c5f94d0fa998388a8a0a2a84f52b0fb2f46d8c323e1b67388f17e166bc8089f25188f91b2be30c5592324e2fc49c519b642c5b8bd13741c7d92b45427a478478349b62fc83aba2865b85515d0e436d8536229ab4847ada0ba829de1334f44cd510a0adab484daca4e4545d529a0aa5b8a344d11)
(k 9 29 0x478a120a6b4c28790a8aba14a7c8e21423e9b12324a42354516d1743a823c7f1163dc399050ba21c3a87d0f2464bd0a285d284b088b15f45ce09ad0616147c8c28e20faae8752dc25cae84d0ea0344105b95d2f5810c28bd2843d00c24697a3e4819192722ac358830f2c6871083136528770ea174a30a50a5232494a29295842c85e87a1e44188f32c6a81d43085911a1e46a94a5144f5512e44f49c8a1252464658d50d2174208bd0c411a11a4d86920a6b4c287f10625c5b8cb1aa13455b1a10e1fc26cef1661d41147914e4ac8291311a5288b11e0f4234a115d1f42e823477b1a29444c7d11e17428c7507a1967c97a8884a4a10515132f43b83914e3dc418a291a5b88894617a3a82e9f22e43c8cb1aa1c4768aa1031112f48d0d25742acb94540a51c4338772da2dc578ab1143093306a23c1e87d0aa174a283e8b7165174d88478f26047687506a5649e97a4547c8a235a1f238953156174209332522dc2cc8d06597aa283a9aa23c5449ea220ea1e84f55d0426149980911e354209452e428c5ea2aa0826c3885f0d611a598cf1567c8ae9062ba4b8ef0ee1462c88b1ee14428c4111e2dc6a85d1420f4a287d20a45531))
(br 42
(k 9 34 0x25cb70458a2538b313126c1f4750f928c1f46705141c28c3105a1510b24690719646459828ccf10e2fc658a72ba4147bac20ae0fe5b8bf1b62cd451ad1461682f5611e46113112b1b629d1138c22a0b72720848887d28aea82ba0e3091a4649883150443c8a94526616c2c8d216e558710ab0888931eeea8db534658e716e4c45387d0320e42285ba8a42cd48290b22f4828174710c44691913114620e1b63f8a32761a4438e20716d49891b1044685ba8a14344446919236514aca661532224fc711662f4469314e5150a310e25c778f714e5649c9192c24b41281896e19c2dd150f25157907163420e16e7184da3628c398931c44683914e21e348b30e30822c88395676824c4447193e3f9791160fe539450bd29a128659da16e2d8b303890b2320fc5b2ac0e46d95920a54c598ed15651533144954a4c291b1f222c419330fe1dc5388da4e16e8f93b2460e68b83ecb74442f40ea8d9f229ce705ea0a28d370b730c8184b4a333c1dc679b60ba3e4ab013d453bc738ce05e9f25187d0fb4ac6d86daa24dc53a0e1ce41c5b89f11a2f48b99d2228a84dce729e5ec8992b1b633c4b88b13e41c3390314c2dc5990327e45c828971161f47789f14e43ce30750fe29e4b8692a226c5b89313e22c8a8730fa3882b89c87122e27cb711a43c9b89c8e622cf70bd14627c2d92d262494bc8ab2b236c1463f90f23e45c3e89319e3bc2d8ab1052dc750bd5142dcf70a338c1085b8d21ee41c8d8b722e0fe7790f11627c9b87328a388ac9114555d0222a69150441750517a234a293126620c2c907544952840ee1063f88d252508389de2cc538bf20a1464d9510a31e44b83113e22c289412e41845c80fe598f70ee5e492879234590774c42e82cc8d1d42cd0b0b31f48c846aa21a45b9852ba0b22287107126c558a703a144d5)
(br 70
(k 7 21 0x2845907930624a6d93d17e7c88797a27a2f47f0ce3094126214622226e519462f483a36146719511711cc61038ae2478779532dc01a5e942564d683f87309b1e43b8692b223e23c508e20d41c8ed0a7889a668d89ea4aa29f22a21885f87194636c7b9ad4c58d13d28a0e49516d1792b21653d2aa4a46d53906a5f4a285d24a8a82c24789f14e764d88bd2a20d43382105224a50931514838a312a0c8b90b2a220879f230895514108192620c4d5)
(br 60
(k 9 26 0x27239d0f1ee2fc499530b65144789c9de0e283847a160e24d8e31aa1c632c1c4d513159432d2d2f21461c891a2a196858ef09caa28393e4a82106a27226925049ca305385b23c938399ce3ec18ccb20eae847a661de718710e32368a8878e326c2fd3705190522e094b4aba5844d9aa4a86db1a135110671842e83085743c419531b648caf88790b06135443c27c951c493b061c63a83926eae8ad86a03f1441086120e49c778438e2128988ba19c5741c9460e2e2929067a6221e41c6a8af19e888692664dc94a5610f2163bc3992a16c7c86129c04a9490f10711ca9831a6e1747797a0b626251a0612a0c52d2942940ef254a516613cd7a361342547509314cb68a725214a5e8418af166de82f45719c2f45d05753715ccb11114a22e389c61868a82fc950e2654b398510e414ac955206104a69250c245c2c8a69f24a4d5041151355450af1861a42e89b0e228c8f1fc6341fc51828d114ac7d88b2063b4b084f14e1462980e91e5a41d45b1aa27a23c4557423c28a2a0d428c4d90322a2684e5154cc40c0d25a514b9)
(k 9 24 0xa30fa2cc3b88b1261cc0683b2520cb26c4387f0a719c9990f0a303aa360ec8312625c4582d2520828b65b90f2223e94204a44492b5220a0b6658f727a20c6d8871460697a13319643cbd1461c48897110e2e85e87d1161fc3d11b0fe40c24cdb16621e3e9530ee21c2f45b07f4dc2367c9462364594a15d28c20c2514e1a46588b0a321c1e87796e1f4e30419c64dc94a5a07f58441442c585131ce3e87f1c629c9e8509ee22c4396e2cca09190e2a281c5410ee0f48d9291424649683a8b0946928a0a722baa894d18114c26c1d166514459721072842f4b72e232c618712821343b8534bd24c1963bc2791907e1dc338a324ca503e8ae9b8a0a8a14a7188b03aa0e5c8a2838946438b21140e8b70a20d44d81c4f91744f07c8774b49493d604575112325443e49307a222b688b10f0fe16c518972322dca283d08a2c8870725c4269411664781f43385d0fe528f911625c5981d186514418b711e29c5183b8d21d4d5)))))))
(br 87
(br 54
(br 123
(k 9 39 0x15325e6d907196354918504db2a64bd2b2aa5e4aca860d6af82113e0fe188b724e62436c710991f43c8a091a1464dc6a8db0d641c658ab10e6144f87d0a44ac971431aa4e45ba8e09948c97a0628222c5987d1042887386a8390ea4f44788d1966d85954140c504ed244548ad0b720e778978b72be594518ad11e11e6da0a12f2ac658d52aa2825c8baa325ac548ad45c4a41b622d432e45f8771de41c2e8ab0fa2ea5b88f2f423412e94aca2cc8b877ada5648297509a634bc92d1da4641968b8b715a4dc95a2a2828189497a0ae548516c4123264db0ed40c4b91321e33c264cb0cb45c50cad0ad20677836d292843bd070a994336c50d031435ec2cc6308f32c3b497a2e10532cd5065a2e5f8539391964dc878bf2461e45984ca063f8998ed3bc4a465a0e0ef184ad0db20648c8b8a194641c2452f285ad10522e1b6aa86d86b4b49b90f0cb44c32c7d93926e54c879134f449c8b96608f36c3f89309244c389171968c8ef20e22e56b321563bcb70990e22cc4652f22e20c354ad35221c878a10a12ac40d0716e0454f4899192aa4dc9c86132ca913912728c5384d2324bc3a8790fa23c48c4992f1f644c36d3d2442083096e16e8b8ad2f56113306da4625e5394b23e13423cfb6b44f8aa9662b436cd70ad4ac5f8b70d532c819371de9886d94126e51c6252f25620a22ca10bd2b42dcef0ef41c6a86149140c6588d54411a2dc8f12256c4188b2264ac23cab13e25e5e84a48d28c8186ba6e12265811e30941232b083111a16416c5f8e226e658389562dc32c9c8911444a49726454c958bd16644c8b8bf1962dc438e72b412e4791726e2dc419132062fc5688b9961968795135571)
(br 118
(k 7 16 0x879664c93f0ba4dc6a9ce23648c6b9f2132779ae3bc8a9590ba20c838e745c3bc508a92dc1428d89f1225049c9331aa558678a3105265030d71ce264bf0a32063bc5ba620ef46c46cab1ae2365085b0f922c8783e4e728c4cd7b0e748c5f91e11a16e7798612241c6788f1663e45b87f12735ccb)
(br 103
(k 6 13 0x265290991f41cc8ba523f9272b4838598a320e4685e96e0d69b89107f20e206938889f245c5b95607d156b08ad464156388939321cc41c8d25a23e8c84386b2cc4648b16e2b4b902dcab2645687924e1f4cb)
(br 101
(k 5 18 0x9929c388b72221d44b8d526227c7c8831161e4a88ab1152445687d)
(k 9 28 0x11e6d8509ce1ac8c89920e40c1728f87d01c4db47c451523e4598438992343189f26e354234c311f17218c1d8a12b436ca386d9aa45cd70db39c45d151861f4db0761c4508431461cc9186326e49c2a4e71ae478818c320c8788aa0e3f845d1b1112f41de46cdb21e4143bce70510e28893248c0fe6d98640c23640cef2a28386d82c9323388889924423c8194611123e6d8b311e56c418c31ae48c8790735445c838ef1862652b08d1863bc4c8a312c1aa818b322643c3188f1ce4ac778388e746cad11b0d535c1c4db20e0ae489524985687c92920e1cc5f83090f0fa41c468d723c518399861aa3bc358d72b4488a98c32269186b9531b6959262845c8b62362266a8730fa29640c958b913e3bc4189322e43c599132461de6182495a8f91622a22e13d45d2f11b3bc930ea0fe5088da4623e284d711528c45503048aa26a877a0e30cab08d06191e264738fe0e726498a2a23e2382e47f0ee4547394611524ca90b346c08d4a48d9cea1861a6e43c4bc4c90f26e4ac8d8a32062ac7c88b20a27c3b9511221f4509ae1264bca095708e1dc4393723e43c3e4e70922e4ad11514330c73a0e22a39d271150d74a42ac508ad13e28c8d9071fc1fce70e750c8283f98623e238751acfb08b11b0f906717a9c8a9a625648d0992a4949b62468786b92623e438bf2321b61b64c9de1222644a48d097a367c86da322365454711b43c5e93f0db45c46cef39c3ed070478ef1843c90708211e50846a365447c98602e51b2343e8b09326d88fa1e11a619073542fc6a8ef0a939c4395a1ae1f62f45994f11656c9586724643c9491a22e1f245c8d39c234919152e436d270e741c256619de1ae06723473893116262319291ae49c9e87c9de6d94722e3ec6192346c2847313317a30d3708d9dec2a225388a87791308f30ca590f25e1f27d84f22a3549311748c35ca311539cb7)))))
(br 84
(k 8 28 0x23cdb4bc910820fa8d8830831343383091a156838979961eec0841cf71cc5b8489aa49432c3fa521145687904782d95a1fc4184d1225e40db5d49194d16e1e5612346123214a2883d24c2c84a4094228fe5d4488d51567b8c687a0911fc7d1334b4928878931061153d1c424a5588b1062cc4997927a3b48d88d091354d090716e2b51f03e9071aa45c94ac20948c92d061264398bd15a144a708d0a715aba92d0d6244558ed0ab1f4a10610bd0e2b8a2a1b60fe8d81fc8f25217c3b8832563ec9b86711640c878932345089f1aa14a3549108f32c5582696e11a2f4528b71f531)
(br 124
(k 8 27 0x1de8d9370612e41fcd50e61283c85a26c1e4450309264684891e1262684188f1aa1445c8ab5d407f1aa8f9221e88f97a0a31d4a10d51745b8cb15a07a2481ccad17216f1961290309a25c479390ba488a10d52345644902526e1cd3d073a361dc4592b1ae51c2364688725649c5c9b632c4d8731aaba8488a524e2f4838d515a1e8444db20e7794e075354398ab1721c4c09711de2b44cd410922dd2d0248389724c48d0a21d44c47922211a4884e5134dc968db1960e61e85c9422accf1aa035390d62dc6582d1164f4968489512c230c988ba0c44f94d0420d42285908d1e4554ad1561445e8b908d0415d44b8b711e2ac288bd1722483a85d0f4244c09312362ac3f85908a234b08ad284ed)
(br 94
(k 8 26 0x3108f2369394317e36c1086b1da24c288ef0fa1462365682d2725843e8fe26439cb921e41c22a5d4db22627c3190f12922a4c90707f28c67a2211a1b61fc99146398baaee08d1cd2f1330e63c82e88d15c1e45697211aa6ac20352642c92f29415ab08ea39c2de468a55043825c49f9532224e54145436c2c23a95a2945bc8d5440f25ca0e1f42e4b707b95a28c2e4db15314c3f8569de1344a48d0992ea2e84c96e0f2838165294441cca50fa2d83b45943c611560e746c898bf15628c6d84c9723ec2cc6d83b9462fcf70b30a1a5e48cdb226444418fb2564fc819171262fc838d71da2651508f0934e48d9253bc0d69b99e48825e7b9151f60d676905244228458ba0a4398410b22dc5687a29a1de18c9484115a1142685389e9655d43b91a2dc4f45d18d1e5611291644f4f71721724dd4106d8c2a888f15647c184ed07baa239c228a88c22891907a1d449)
(k 9 35 0x11e22a309612b24b4b88ed1ce624284285154441888ac292f1862345840d08d5044b43526204788d0ee1e46121e3bc1888a1cc1d84f1160d4068e2694ba86d87a31a288ab05120648c3b8830fe18c2986707d91e388cf2a24141c8ed0ab1041d5110558ea5183d1965d41d92227c3dc1564f8c305a6643b8308e62dc43a2a3b40e83fb4a20c1148f08f0f22ac9ea5a1224682b87a29c15c751422e85c58d3125e49883906a2840e8cf14e4f43a9a518d2442855111a0f4ba9272325283c85d34a0f434a7b9222e4ba81d1da4cc5388d3542640e4a5124236528598ea5044696105a4a43982e8c24b4838b71aa0f4248b913414a968fa033d750f74bc7391b09a9e8112f240c6a8d2a52cc8a08fa24e3a95105b1512223bc8792527a528778a1a66a083e8921fc23c8d9110fe5084d01a1264448d07d0f70f736c8f26e46d750f72aa2aaa090303a41cd51852825c8c2132504ed045d3d1da545750c40e2529032da494968f224a11a1e4b32321343885b0cc91a1ccdb0ee0c25c8ab13e0c42ea2a03e8f7294610f4988b20b24b4252c291f17115147cc28b22aab6816c8b82d9de26c9314220c3b85d03a96867aea2720b2b89ee1051d4509da1861c4898a14fc5387b8454ac55496b4a0b25c45982294a1e8478731728a8c20c450c7913e4c4ad)))))
(br 136
(k 0 0 0x0)
(br 123
(br 81
(br 129
(k 8 33 0x504ae9512665554324e1cd0b1421dc989571f644c959392761169181fccb2ac48c4988d3324dd0707f5f44394d03595628442c3994d272454968ed32c9588d226678505231525fcb898b2b25e4ab94f2a250c9c9131563eca692b3545389b9411231aaaf9ae1161ae91a3e2863ec5592b23e2e4538a14bc35c548b921629c8a91354c29c5093123e0fe5586311a2a44b8d710e5541aa97a9a1cc96897854a3e2346a93b48c49c5391f4144e46b8cb4640da5c93e1aa2e50b13133cdb0cf2262545692314a17c8f89f2860e4548d717e2349c966065a3223255a0a454e3)
(br 109
(k 9 23 0xe703faa6978871392869185512f49c828a19c6132be8630a50a54e52912913265a6227c1c4a525611eb884792222c4ec8113253422c2b8e320c29426a0e1c64a4cb08f08f55d8113b14a38c951291ae48c9391f27238c4884510e41ca12a42529789912618c9c8871c641ca70ba1274bca193b23e504858a720e468998a79274bc91854a3e4a4204030b31841ccfb14e25223ccb0810742342ba0e2942a25d4a09022a8978cf104bd0cf0ce18c0a4210d71141b47f0832644385513e1dc5e823c9325429418c9510648c5707f0ae25ea88632be114a12ac2444c462d233021432a4a793b585652b22baa685525a24e308750a96342a50512b42c29d292a25043b9aa129276939571274bc9e894a5623c2be9792d2528f8a6a0a2be9183f8e611f5944098d34241519097aa28a857d396044550b15d018c7110e4f4af8831b48294d0f24084797a12408e3f89f1064c8210810c42083688311e0c4828711024881f85525a4144f48f9815742290b28454422831295430299022ac9d89329a1242646106d1d44883a8aa0e21083f97a1291fc6341cb9)
(k 9 31 0xb72462467382865ba1604396e8f9612be29d2326e116678b594323e35848d3956c8392f54c584bf13921623ea9a7635c4dc2952732c6a8a98bf2ac22caba6219e49c6a89315235c5590b4cc584659f6166282658bf073196b09310da2a46a85f1ae4a85e8ad12a2944c8bf1ae22c558fb0991e45493e116718710fed091f0b2264d892d1164641cd7113917c41854a6232c528548a50ea544468e22525690f09927244c8c95525a1c4b90234a94c4a890f14a2645c9aa2a23b89d8b927c3549512d2522e45693323e2ac8293920e17a9187712a1724fb0216e4bc7d92323e17a5588d1aa2943b89550416e94850ab2464c597d21e0fea992d0a148c1325c93925a2944a97d24ea093115a27cb309186120415d3925a4644b8a524e12e5599e20e1ac388ab13e1dca08b914e4b46a8a91f6254aaa6e27223e9492d2fa4cc9e94f0ad4bc9b97b23225e4a4ab08133c4a45948b5444c4a89aa49c2cd4135c4ec50cb69932665fcb595726e25c538b3157272174b74a42dcab31e17229c938771026a89519643ce34ac11638c35c6a8832ad2b2be0732cccf12b44c48c978d539c50d3b0633ec838cb0cb0a9354b0a162fc91)))
(br 84
(br 135
(k 7 20 0x8b29ea1a16598931394ccbe85ba5e17e9d840a561666b8a5a9a16e1d8539aa1ae2b89183593b2565b8d517e89895a0e2ba2ca6a8c6a2e31aa69390615bc11e4cca195b2fa52d172729e9131654ac3550517a6584c90550c998ad2c654cb5919246196958bf13d26446a2e2466a88713e51c509c613d32d370cb16126218cb395342cfb)
(br 63
(k 9 24 0x4396e2ac9b8a51961c65697d0ad5342ca948b216e2452f352272bc88d0db252508595291b63b48197d2ea574bc94d09a6a895a7a25283836aaa1b699816e598c238c6589f21645c48c24c8589f1b44a8870f2464ad0348c28389488393e4645f8b706d4f42dd170bf19649c34989232568a51da388818a114a18cab0718e22ac65a9a0a54bc838991174f49108b96508336c65a5224420ca52fa5d4ae95929a254d5584196b297137a4dcba8bd11a2b42a68284aca114a235651da32d392fa2c2b6894a0e0e22ac50a7a15aaa851d3927a4a4838ab1444a4d51295345c55d60425e47c9b8e215a156718b74e42c9793522f4468a1286574aa97d27a41d1504f9c642ca184f9b62469785b8db2ac2dc4fce34ac67cbf1de1152b4585391b642cb3048cdb23e5f4d51664acd708f15638ca689525229a569961969b8a98e340d3105f17e29c598770960e2478389961841883d09a1a4a688a8989614a4a68a68ed464ad071aca534d517a24481)
(br 72
(k 8 26 0x4786136a204498290824c42b9370cb0a722eb085946d4c44f8ab29a2944a9aa2cabe8598cb0442064bd650c2262399852fa2f4a687d26e12897842c8f26e30a32029d2f36c8f08215c9b89a0cb0c23557525c390ae1ccb3881206354be8ef22e4645293703a25a11e988731344689519c0c2478e212b32c1844095317e8ba7a25e48c9ca0e15629c358411021c44687d22c2466d8479ce4144087131a08f36d6127a1aa25517286134469190fa7180359b6b0aca6d4738114e449c295174f4408d5052ac2968b097a1f44e4411616c48388d26446427697ac27689ca2a0ed41ca1)
(k 9 33 0xa509f264979070723542fc951262ac5992b07d35c5e84a94e2841cc4c95a14a1f44c8831841f43d0254cb10638c56a2a634509b52ca17155ca18b8a5e2b4aa88d0fa949791570b76d5191574f4634508948ef2dc149190a1664234412f22b42cc61196355390969aa454659a925e5e42a696ab246454d3974409baae2569496d5c53919520a4dc6a965564bc97504332a5d46ab3e1195657b2aad881ae47ae2157554ad3521845d482a323b42524bd71594658bc9aa4f48111925c2b53320e19502042d2ddad1ad4bc2dd651554ccb68410452b42dcbd4a415638c7d8d720eab8349b62f49382dc81166bd9330829e88ba5e38c2995b1560f4148d70d22f42683889625459a7a1049b97132c2ae9e95512649c251172267687d8db19624c539aa1c60834a4db4e427e9484d09f36c598bd15326e4bca748c4bc55cb716532c538412da2b45e9954641c8479070832dc354e31de14e6b8bd17132c102948e311e2526a8bd27235c399262f68c8aab2a1322dced0991c65f8b6883a7a4b8c209796e11e83a522f424ced10744c818949f62524f4ab08f2ae3085baca22e718769074cc35cad2840ae11e6a90e2fc298d71571c42042293e0cb1c43b8bf16e166438399c6014990cb11e3389509310455c438d228ac203485b8e657dad2868a84a8cb11e2ad651156842ac858e7654454b29c51042045ed655e42042295a102468b28722161569187136a684468970e64b455d1f22e6a82dd6528450ca996132a55c598e715338d3d095aca38c47d3b4cc5942053d4144ccaa86aaf645455cb731a1f46352f12f284d085baf228682853a7a94a623688b))))
(k 9 30 0x5f8b311e0b301e91e9787129a44c52ac222e23c598a522618c7789f2ac2ac5713d41c32cbf24423c5591523e4ac3188317e248ad19f19e39c5694d2e432c42d9f4dc45c569c608faa223cab22e29c2686119f2fc569aa15642c418e30da9485996e11e1963684186d1c60da5593b22622c1b4cb2b40da659b615a5e82f436a1638c459512263bcb70710fe3c829ccb0ef24e4548b8a892950c388db42c29d5b0b738c45d1316117227c7929a40c8101c53d12958c189651da4648f897a2a2846d30240ca693209511e234318bd49ca18532261c423d1917226471897a2a4dc544ef23e4889e91541c45cd56342dc5454319e29c50cb315642c4aca122a2e2286a88991aa124bf8a595138c55889a8294842d7127a988958d55d40e2958bd1425cc5991308f1323549594d27638cae8e726e17e8ba860c28c89b9da16681895a7a2a28aad6262b08a884c9663562e43bc5996e2ac9ba1640c0fa5599e2a28f8568f2156478d51ce9786a8b317e488166a190b27633c4fa5e40c1fcab2326d88b8ed15a4ec3b9152b64dcd09432f21da9883b92a2e2a882b45ba5650ca797a27e28295a262ba9e83b859a7ab084ad51464cb51405b38cd516612c4a45ca5e2164794d09896627c859ce22e5592b19e1aa20c5994d25e6b85f8e744c1568c94d27627e9e89f286614b38e3262554959b617506d264b329a3545349510b2ac2ac3695a2063886b8ad26e0745e99e1b61c48f0a72fc17e3886107a5289f8a1a1612c6b87130a22e0ea599322945e92b0ac2fe5389496649c5592b1fccb14717e83a6697ac28c8ed12a5bc3588d13f35c5844bd0b29c9d8631164ac438570e233c4f8658bd2565b8a50cb2fc32c4784129a2cc988712b44acb910b4dc2dcd50d51967184ac71a867791f22641d0f)))
(br 84
(br 152
(br 113
(k 8 26 0x36c8286244fd250e2d58ab0ce46c7d0f918d45d2706d9964ec94a2a54c7d99519520a49c349451f6094a984d2dc2528a89d8aba52388f92a64954b0350f217e4a4b723424d7743c738a70a2658a11b49389d8822b62684b23e3bc204bf1221a4598ab03590512e2acba93b0962346d07114546c828a70d43483689a49cb71369e84f8cb20a5949e8b7534234398fb2f65747c9531161dc95894a4e2525993712b43c558b722e26cd50388da244414bf1b659c234e710b1cc9b90f1365182fc738fb2162ac8189307d16c71122252518aea3e0e4206658a20e29c88f8bf27c2fc48a4a0459b6739aa13d45d0f1754ac5ecef29408a0e638a521e42c8fb14e23c9382f8a72340889b0452044a44d06d0e41888a8d20f24144094d21e165790e7284ad)
(k 9 29 0x878cb2661f69f91b03b99620c4688b15658d172562c62dcef09f54c2fc9794611f2b50312b1465984d88b08d25cdb05288d09a0e4db05e9b65185193e0d21f4b70a690525ebc96623e35cfb07117e9e827c469b68a82dce70a32fc4f8730c6415390bd14a14c4887912a27c408529464d84589b25628c8a86b9f65686da062ac2dc2ba929451564546daca6844558d2f24f482885a52216958858812b40da7c9f626e2ad031151224f4e727209e6a89529a6582f50b2f6778fe16e8d90f2466588f11a1dcb789b13e584a69392a63549488b1562165982b4cb2c2354ba853272534948ab4cc7d94723e27e43c5584d2964a49e84591516e7d88f11a2f4a686da722164bcad10f28cd706592a45c979392463e4a994d23e4a44f88b1661664682796e1aa5286d9222525686d92928ce70d740c06a859331ae2cc489031334a4ef24c1345549996f13e57411e8d91930222c3ca3e4bd6531a26c1b4950fa03912f20ab28b30fa859550954fc9594b1b624a23c9f94b49c4958d32c5853d01a4fb5944685731a4f44987d0e643c5ba7219681852c812b447c54d0b45443c7c9054dc1aa6da5218d32c6a93d21e40c4a8b716625256a2e023626a164bc8113e5e8568820d65b8409f221612697a5228c4fc518f906251c46c8d2a63181fc469b627c4788b0e620418d7515a5e41cd2f21e6a88a98d2c226c4988311640c3f90f45c16518c412540da1c84d24a5f4469221021a48a9422ca4a44552f24a0d451094ac218c8b8bd13611e268512722553d35c36c4d83690220c518ad11a1ccbf11b1456249b91912622aa98b725a3e487851a3e2cc4e52315f07d4e5330ab92f5d44d8b32328b86d88da3e6a88c92351c32c1b628d5f3552911f22e4a4a595316e43c5e8b30d54fc4fa167384987326622c2345b9664ac4d9033bca7))
(br 176
(br 113
(k 9 29 0x4c84c9b660cc48871472467c9031654ec21c8f0b70f22548191314421c710a353455a4e2764dc919552ba244a291925a4cc184919b653cb587ca8e5649489c8610574a49288d12242c8c92d0991229ea7e0ab32c8d92310e26e4c85128e5297e23642c7c9da2060da5949292311629c46a7e116488fb0fe28c9f11b09e9f25b94210e24c9d9591b626c558939464f4bf8fb2264cc4faa60d613d42c46c4ca469f94d10e60c4b8a343c0fe3689723243c9f9331f216e36c6588127a949592fa2661594f50f24653ca188725221e4f8390fe464a50d50fe40c999da0fa36d4d05ba52468398ed2540e29495d04a0e48789519611a3094d2b43b49f94d13e1e49195912a2343e8b75144f4be91928a624368952a6654468ed24426e49cb72845147697d0cb4a4a6a368b81b555634c588314e5b9852fa54c9f8469a74f4878dea8a4b48c94d0b75ec9989f12d0b7184438414941aca110b0da6d8ab11b144252d6a7216e08c4a4a292d13e24c4397d21e464ac93929a13c732a61a4cc9270992ac998db24a3885093608d2649111321e4cc26d1b29423c5b8a1254ef)
(br 118
(k 7 26 0x2cc408a7106534af87f13e23c6b10e2161065b8ab94f46c2dd7b06d09a1ac408ae29c42c3991e0570d2598511022389f3bc2dc8997a0b74bc7d12a216204bf1371ae4b44a91608d35c5e83d09a2548c94d13e24c9110b0b73bcab04dcd746c4f92d2662325690f25e1343e8e21710712acef28e4b49b89f17e9c8439aa2524bc5f919272918558d741c3bc8593725a4a4aa94327a2548989f14e2ac54d0709a3549b11b40c2cca3)
(br 133
(k 9 26 0x16e464a290f0db4f41b63542b91913c968fb4fc35c36cbf4a40b71cc3e9a70c6464a292e1dc5f90f1aa53c4f88b13635d1709f40c25493881a4a4fc5191326e20636cbf09a17d32d0f17d45c20692a324b4911171ae0e27d95614a46c3c9130730bf4a49917a50ca78b711a104569de0e636c478ab2522dc1c51712f35c9306b1b44b87d25a6588b1460b48189e8fe0538fa43ca2aca0b4228221b64c85386a0be16e3ea5208b21e939f622e1345e92614e5982f42293223c4f9de252114ad0db17545c7d86d9de43d7d0db25a6a8268731225943f8a31f62b4818d52341b410f1b5650d4a187f24a0a4659712fa13d594bd15a06a5f8110a21a43e8711aa464d72040b32643b85728653cd72461f436cd507d13325a4f49f92f24e1acdb1de2f4a70e21324d83ea1e44c09a4797e1322cc358bf1de81815c8b09a23c368d52dc12c5995a1b6266979432061c48989b14a2cc8c92d2462b4931460a736cfb01cd1724e5f48da7a27a9291925a27a9b83ea520fa3c84b9aa2fa4a4ad09144c49ca30990ae1325397e1326349e9a11664a43c8a32fa35435cdb1f24948f05f8d611e4b94a658c207336c928610fe1ac3890f0ce2cc3e8951561ae1acb720628ca1)
(k 8 24 0x16d04a9ae2944689f0b32b5332963ec5186ba1e21e6a848a461c12528b90f12a6589f9332da3bc87a0e12921e21e97a6622c9d89723244c8daca1f632cb711922e41c9d8fb2262ac978ef40c509b651c32d1b2ca2b46b92328a27c5b87326e35449c838b729646c49c49cf94f4fb2324b42cc4f53b2a648c968ad1aa465170d743c46c9d94713b69ca789f16e2b4399de13d1f26b8fb56c2aa8d88140c24c40caa9b64f48d9190db4ec2cd1711924a43c8ba8a15528c8d94241c264599de4b420e408ef56446c8b97e9980341f4db6348d88b8b28084a32844f87f1aa1424f46136c6d06d2b41841eb4a1de5b82f87322e22c4d97e07a6586a8a220e28d2d4a4a7))))
(br 40
(k 8 32 0x46c418cb2326249e80507a184bc80e9aa5341a83f80b4cb13f2dc6a8e663446ced11b54c24d0f16629c43d790ee0e5531da35c8b8da9de39c6d90b02d4b46759508f3ec978a989b1f68a88d9963545398d0251dabc8770724a8769791968180e4951562fc778db1361a4339030ee32c9487a4941a82fc7107252816e389291b45394d1341260fe3688b0d6354be83d1c446db532a4b43b84d0bf43c5288daca0d4bc98d2064951909928a36c6597a0d55e46109913e23c6b9892ea4b4c685b20629c878ed0c20e26a85f136244134769195e43543d06da2a92836b520d44581129a40ae201d4e44c90505a764459593525341a84114a1145e4950224a49e9270b24cda1)
(br 184
(k 9 26 0x495ad29a38c9588d17a5d42f243d2516d132554c68972361fc6d11a2f46138c3f93f12629c8f9bd34a634348e707a1144c8d511a1b4aaaca1ad23256a2a1aa24c4c9b133a5547197529a2f23e88d5641f41c651a5a768769790d2114b289902243c024d551421e1b4614146b5290cb0fa0fa2fc5688593e0db4a4ab0db4ac4accb1fc1fd0309b95ac68439aa2164a96d0368ab13e3f89b07f0e64a83f89a0fe8185b2fa8a84a50b22a2ac1fcdb07f40cc68ae22a1dc1a92e0db09a2b4229372163f88f9f20cb1fd0328c0ad2643e91509928c6d83d09a26c7f10e30816e658fb4549594723e12e28cdb36a2164fcd70ad0a333e6ba5215a8189f9de11540d8d24c1fc4fc7795909a85a1e12947c5f90f2945b49f8db2561a47c94b2a617e81825d8d4dc4a49f09fa725148197d45445c950b7091aae5f87308722c5fc9759415a8f8a512a2165f9462da12e4fc3ea5222aac94d28a45c55d8d11b09a4fc9b9173e41f52d39c27c528b72067784fc519535950f38c15c4fc9f10e18c0fe7190607f38c930ef16c54c9514b35c44c719ce16e8783f88b06b25cbf0ad10e24c4f9131c64d8a58bf92e5586b89515325a7394617e819da3889f8931f2414878ef22e4bc495451954b4515a102929c32d790f925640caf93f2461f4978d71de2349b94517a9c835d391ce2f44a9da0c22f44f88d0d21f44090324a4bc36d171aea69470831ae2fc8589314e5549693720a2f44aa3e19614a5f9172ac1f4528368c26d4e091732a4b4be8a71654642363e9da0825e89c91a6848a8a68720c4409321162643086d20a5f44081c87f31a3e85189caf25384e4db6845e51510b2f41c43e8953b48f030a724b4254ed0d24ac8b8a28e20368521a57910245ca717925aaa812a9a1fc928539750ee468a535491)
(k 9 44 0x20e46c23c27e7193d24e41c6b8e72261452350f0b31a138d752165b83e57528c4083b54d1ce3482acb71c416e9c88f1021f41e88d9c67d84f4a336c1269c8e3114a11072444a4cb12945428c6251b0168a34f4ab87326642d3d1465657513d6b43b58d0d732a229790a348c7c87691a16482b022b29781ce3e48595f10e1c4355d5651757643b44688207124c2505b94ea2829c5991320a2ac879031f63bc8f90b0d6509550fe56483b8a0a739c27ab29ae4ec828ef16538c83a720b725e1ce518710a34141cc829c65090b10e45c769071752f29686053d2baca8211840c2ba9960c238c8b9590a13b46591f21662438b3a0518a711a1f4598b709f38d3918135c938972842ca520e445c6ba2a27a6d4479223684dcac96d1265946d1654acae81d02a1fc4f4ac85a48c71496a525341893208996645c4f8f925641c819891f635c414e33021daae85b8d628caa8598e313e1b47c98908f47c3588720a9c84154525e85889a2a508bf14e0e4ad05688d88295abc80d0e24b4518a1ab25744b5c12aa50855494b02575071220e48a8991964e5d112d29a5f4b28389da2342357908d4a44d07686d0f21f4ec9390f928ab2b420444c9c10e229a6152909a6a4aab62464928968ae9da2aa2690512d564ab88d2ca6a82ac2ac76a7a156398a726e42c1f4c09c6272266a687d2be3bcbc90f46c2729e8222eee885ba8a272d89424546589915a3548c83925414e1ce1b6538b70b735d390e73b4978c095a252859422724889cb621ae8a850b521261f4208ed0a118448a9a32c8c89924a5e8a5)))))
(k 9 27 0xbe961544458630ee4143f9232325c91512754ca692d2b223e6191911f24ca087c90e50c21d5f2c26d85ca1623249c85a9e25e3983685c92d2324c4c30672b45e89127c1fc8991924e42cab13314122a838ab2866583f9aa0c342c27cfb20e9b84394d14a4dc5acab1265649d9c61c65985047f10216132ca093112f47d0b0a70fc4685c93e2165e897a761cc4dd4f20e10b24a22c4689720e9b873266318839562865549891523e7689791f1566a89109f0505750ae9b8772ca5650b2263b412d6b09959c539c60fe2827191927250c9993114e47c5589f49c38caf94f20e4997e0ab12f1ac910f221cbe8658ea54c1648386b15624c4b8830974c41fc858820e6308859c6568b393206b1cc4886d2561f27191a05f106939152461fc8588d12e29c439420a70b214e988831312841fc6b2045297a12509a564a092d2f65344390206d1c65044c88d116b087914a4ed271235b449d1325645438d19272598938bf15120a50493898a167188724624ea984ba5e29c295072328f99e19e2c223e4992b1364dd230cf15c2aa8fa0a1aa6188f93720e4cca192b0e6a88499b61028a86194e19e3e4b30bf46cd7)))))))))
(br 92
(br 136
(br 105
(br 151
(k 9 26 0x59452c2688f1b49097b2ba58c9186187a13256851826cdb0751b65b8ad1462652b0c730c17e31cbd11e11e7796551c91a2a08d1fc9184f24e1cc388ad20a3544b8a51e42ea26493ace2567c9491b685823e958fe2b451d0b33454c859491f236c8fa661f62ea1752f46d8af165152ca26c52899252114ae8cd2929c88f8468838f29c8a398e204a49432420f223e778b74ac146148c728e30ca58b746c2043d0ef2b42bcfb21614ab285ea463e42b4cd1324983692118e2ac2b8b32ca4e4204db2165a84c83c93324c4b90b1aa3e49392220e49c3989ea722dc6692b2425750f0a4a1621e399651b61aa9c89c9de21695847a0e2567d86d9ad2728f8c893924a23c85a2a1f2a38958959029489592928e9086a8529de5694e20e23cbd13244c2a8a71362ac1e84b12216b524164550921e49b8ea2ba528b54e43688106b1de2ba63a8e2922444389714a1b4408b316a7d8599aa1475ecc887524a1ccf90a10d61327d88714a1e459cc70c76bc3ecbd12e2ce41c5e8db1563387c8489b625c930fb47c1e4d50671aa598b2a4612e24c4c9de958b19512ca584478bf1b652ca4a161de44c5589b0c74549586b20a42c7d9252b45ec398b50931aa959231b6908276ae98e54431d4917a2927d8990792cc4f4f943ccf)
(br 173
(k 8 20 0xcf1260e2458918930e65949c89099e6a8908539aa3b8ab0cf11615a5f98620e2426790f52441c9911f42c10f4accf10b47cb30bf1aa2426793715a1fc4892e14219e8f8732363ec33d0f08799e9985fa5219e9b9272922568a849d4942c19e3992e5e8558c308590e30c7f54c48c41c93083a5667849a42126468cd16a2acb295e2cd2b12621c338a324a48c5f94b2862668d8e322627a4ad4712349c28cb50bf25650cb38fb5942ac2d4a114e2ec7d94341cf90bd0991f2679412421325584ca0a0ce52806655a72518198550f2234ad0f90ce5a8bd92b23e23e518873222d429c6730cef)
(br 85
(k 8 29 0x7ca4e1fca59530874ac4c8672525946a8931461de8d8778a34543bd3d0f925c999252462dc7590b0a3aa61b6468811865046a8a09f21f2998a322a8381f8530ce3ac5193316e48c909c608f33c8d87ca1644c6a89714e38c33a6e11a36c778839322d44794726e5783f89316e2bc489272165e84589c9de1226d86d9761de6184995a1de5188382119c3bceb15d3543bce30ef2f4124a50bb42c484ae8b71164dc339232ca36d1347c2d49389392242cb3)
(br 63
(k 9 32 0x4789592b16a7ca8e899152522346a9552925dca98a5863a2633458c5142c51885a3618e5f9431d6216538bb0c724c50c7c9c609b99e958a317e524a18e30a73e44accd1763ac8b067a169188a8cf246ae89e9471262265b8fb16a908af92117e28c51d4326e1f28d8cd14348c26cbd0bb4cc27a5ea725350f0b719e598db12b10b2465e87700d96e469531222ec15c9091e1262265b98e28e4b8af12b29c1e4a516a2962644b92b18e3ec85953176618d509494225c518a50f22445a9661462aa5b85718e2729984ca8618e29d530b75046a90b13944c2bcbf0c724442cbb36d1f17f1b62cc4796724207754ca3a3e28ea184798e18c4b8338a321e5047190e186898234db46c29cf91472a643d3712133cef08d22a25c398a099e16eb294911331c26422cbf24c33c8a90e09351cef0cf22a28caf8992c66d83eccf35422c6d9761aa36c9c8ef2ba5386d8a11465a86785a94223c8789597650c33c668a34cc52d233e507)
(k 9 27 0x17e36c87a162dc42c870d538c528484bf08f0f90fb4848599e244484d56cc2b43e4b72bc3e4a492b12130c488d543c1d45385b8d6468858668ea2d4990cf1322dc479131d60b719e4a46694b6cd0b10f19e6391612738c5fccf1f64e446cc710f4aca594311eae83ed0f0a39f28994111a46c7595557c33c8596619e6d8d98bf1b68a893893a7627a8d9130cf38c5690f1b330ca19de0db234668cf15a2d4bb10b21e2cc9c92323636c759131b32fc779432f45310b21e4982843eccf2f24848988f0bd3bc23c4d1471514852908b2ec4acdb14c4a49309159ca985d92950d070cd0bd2445a8db1662951f0990e21aa2b47914619b6a46d01b1d44a52317619e16a9396f18e28c574538cf252455394e46385296a1244c83a94e0c444c5b0d51b441d2316e49c29ca30a32de858261b61445f8932426682d8130512d4bb6cc29c9115525c3982b42491e1f66790b25644c1d4bb10b1764889e94e19e52b3223e49c2ed1516e48ca38cf2260ea7595e1b6282839131f248c858a324e23e1f2938b72c628c8586d10251d8d1473ad6512721e19e1cd212163bc33ca506731c33cb738c19e25c3390238c24843c812dc8293909a0e428875176194284b315e244244d50cd0da244ad0492943d10f0af38c43d0b17b2fc49d290b31aca48ef12736c2f66da2a14e83836c912ec454c707317621c4c8570d6534859860ea3bcbd14726e264938db2463545390b1766784890b19e2cc4ad651de2ec9714d87)))))
(br 117
(br 106
(k 8 27 0x47c8392b11f19cab87714e0ab47d3317a45ca492242c9292936c24c9708f1f62dca1a0a21e38c8b0972cc23c8f92915e90842c9b116122494af1c6898244a49b619c3b90b1364ac31897322134228b324209a8297623e2ac859461c645c9984694e42c5d8409da414ad14a12156c618530ee2045e92f0bb36c524ed0ed22c26ca305543c234128752bc4854b02b0ed1fc458da29215e99aea21e45ce304998645c3f88fa862ecaf8ed25c25d0b1e425c6b41c84d17a468a31160da878bb07a57449)
(br 97
(k 9 27 0xfe0ad1fc8d0878b30ce18c2891718e3b47f1b423ea89c606b38ca114a08d21e554a3ada4ec2b85114a0e2ae90529228c5693a0fe2743686329628c3289714a0576cc479330d647c3f8d990252c529991c42764e8a345418c4086d38d4306389729a665432d419c1b51709d39c838bf0ee4e45e83114622c5a9320815448b99913e41ca391a43c298ad276114128391462052120a2f41e8468ca5244c92607f3064546d14a1174ac711322569494712913e9087687a0fe4084688113e87836a7218e5688b9c65b821e0d9472464e8a504ea2a4c8a3a660e25a84ca7213a414768ca09722c639c624823d6d12e28c9f93b13213a27cb729248c9c86529c2346d8235212ba4e91716a524bb07f0b693e9088118e154419391162ec328b514a28c1b4ad29211a5e89089f10218ca693b2924141fcbd50c790bd0a327c4b8c70a736c8a8bb42c13ec382dae625e5f8ab1c6146a58b5051a5e8590f0978e622c6389f14b2845a90f4ac2561984ea1e13ca694125e22c55a2e1262424688f2ecef)
(k 9 30 0x10709f11a59c504979130bb47cef1366d8b712e20e3bcad05b89ea3871027d0736c5b92f28e9f88f8b714436c991c61de2725188f8da484918511152642f4ab11e1c45b95e1b6858568b72044bd0509316e8784bc559232f4284b723e42c2dd0f11f25c4087111a23ced0b729429c4950739c39d5504a48f93b26626d3f09e08a5a89112e28c9f1325248587f09f0a342c5b9292425e85e95616e8a84f84c8ca20a4848d20e2725589497a2dc409b61472741fd0b25229cef12938c4fc289052ba2944884fa4228c568ef2ecbf3ec5b8511361144194712e2345a88b14e17a20c359332262844589728e2dc670db4ec2dcad0db48c2dc2f43c9462b45a9262ea524b693323e29c9f9132824c89d04f97a50c459da55441c7112941459d5b0ed15e878a51c69585e89713220c4591f10224c3bc5b8811162bc498491323a8454b72342453f14a0f44e88f16a2ac739660b70af0f2769151062ac6d85b96629a8797a2da5349e9812ca8f8358ef23c2bc712aa39d1701b4ed0ea2447107124c9088597527a29c5292112218c498e70f24087689daea0e28a96533a25cb092928e2947390b1764943f94d2aa4848d09d1168284186da0e0f44b89225e35a4689d0db5545d8bf20a25c7d88b242142244ce87a29c2347f07129429c8123c2864f8932422aa24a554db29a4690b09f8e25d8a50db08aae8fb10b14a234e70ed2164b8738a551c17646a0ac382748f0da50ca387114c1b69c97a0ea1e4aa84fa26204a692120a2444e8858960f25548d14a5685e9de10213c978fb15d3b4164970812b41884aced1cc38c9f0768da2564e86729a9484b8e742c0da4689308d295390af92f1ac5988f0ea2b40f85b2823ed152dcc7)))
(br 99
(br 118
(k 8 31 0x2169e9432aa534bf8af2521469c8b52ec4b9572164fcc59472824bc5785f0e67383bd1b252144a08aea864d94929e25e9b85551b49c9988597e2364188f91616e4a53b13b41c2fe9d883a862ec8a8778d62fe8d88daca0d6cc897a166184bc9b45c28c30cef41430c4d99e1464ec8390529e27c25d0b2fa614a48bb12f2be20ca48bb20abf96522e0ef30ccf1394a441d672aa9585d85ba1e2445190b10645c958e726659827c468812fc2050506220a4889c8921b4108274872dc13ea486d2364a44155d1542fca6838a0aba89492714c1c4a183c94a9e8a68b71434f4a491b42c47c7794929e17c5788b10b21c9d93324e26c418bf13e2dca30a511a599c629a414b092f13a11e1024147111a38c5b8bd5049d873a6620ea493d0e34a42169784fa4e4d88388d09f39c5ba722561c62dd432764cc8fa2e2165389c94f46c2724789f2bc0e223e93a862ec1e53908f26c318b728cdb)
(br 151
(k 7 19 0x898c333c47c9990725225c5b8cd24c33cad13a0ef44c5ad4329e274bda8e1de8a89c84e49124ca315f22624c5f93e26d1b22e5ec3b96730e41c66cb79430e641d5f10725c57ccf28e1de8986195a1de9ba5623645c4dd0729c26c738cf43c46c8990f2cc2c64ad5f2ae5bcb28b719e05155c5b26e286569250a35241450f17e51d0b)
(br 63
(k 9 26 0x5a8e22048b14224c438af0ae2cc4d90b08f4e43981b05229c751131362ec7785d90e3384985745c05323c751027382448f0e411e6d90b2f414e2ec8f2340ce1448d2423e43289717a204c30618e23e48588d1025287d8ae9071069393a204398971764e44888701a30c102948832722846d0f21ad2044e96a0a616a40a2a3883894a1761c88d17a4f885814c9f38c4e91f05a4140d92b2362ec4888f12e2d45388b06d30c4a4bd03a99a8a82a91a2725f8a52b42163e4a79212a6454ae9c649c9f8670898a623c8a887036274468c336c39c5ea72126678af93745c30d1b0899c621c9c90519a56833cdb20c16cb308322c14c4fa0e13a50c9b92909c9422346d09e42c30d1513725c4accd3ecb70cd0811f28990527a4e45e83691e29caf9152421f244d3311320c27d1f12b24c3bd270c31de39c498bd42c24c61a362162fe7d96e1765f89085da5647c2dd1b15520c3eccd10b4dc938bd17e45844c2d91b26e57c2dd0512e334908bf66c41877926e688995e45d47)
(k 9 34 0x44c6da662169289ca8e4849b8af93a2669586db0641451cc3042ce727e4992b4a439cad10b49c42c3a9de1293bcb294f28e5749393924220c738932dc2750709f22613e8591b18629a8785fa4e718738e31f236c38d3925619a16ab28931c442d470cd13a5b90e21629a9497a20e38c508b329c26c9295d2724a4938879c629e12e7d95715a5252b186226738bc9de42c42cb333c27e6d856a56494ae9552821b69386d97a2cca78a30519f69b8e30db46c7789593730ca3a2a0e22521b62dc2a8cd38c1949301eacab190211524cbd12929c16e408ad3e442c668bd12229c5112917a154790f92ec28207a7c86d20a289212759d14a234931de484ae8312261443293908d25c1b48107121c578bf08109f1b4a316609f38c831150941f69590f27251c8f92933424d0706722a43c8d8971663ec8f0a30aa23c6695a2942341c4a517a15441877a0e1d4668ad11e3c838c52a7a3ec1c89711e1428a8921b625c3383b17e17c32827c811c4578771660da30c2a9421f6838ef11e0ea334579261245287a24410e27c5e8972721dc6d0e333428c910ca1e42a88584f22e2fc5993919a46835a8e07a8f85ea2a1b62690707796e2f45284d0ca36c839261482b8fb2d613e8595f22e2164e4db10b30ccf06191a36cc28110925747387716633c5290b12e21c418cd16528c488288e25d82ca138ae93e4847c8a515a28cc30e24e830d0b2924e4488b306b24c5d8f920e2b44196a1863bc858a329c15f4ac9496e53c9c85ba2620c4796b1662ec4dcfb0db2569f84f8a717624d0729227a38ca38972da90885a1e1c62c68590f39c38c289492720b4b294d0812dcc312b2261c67da0a1f642ccf13717642cf909319e2566d8ef2f44e4a788110b3bd1b14d87))))
(br 102
(k 9 26 0x21620a7193f25e43c5992716e11642c8b04a38c8790716e47c47c389564bd2b0b71369081295a1f622c9316745c0ae40af20e34ac9f8452163ec5d90f13a1029094227e43d490fb0fe47820c878d62664fc1654fd511c4878992924dca69f615a1acbb0a726e2b45ba3e12644c8f22e7c88588321e2ecb333ca189093f0ab41c878bb0ca1e4469392865f8a30ad12e2dc4cc8328e2745391b15e07f2b49e89715e236a38bf2862dc4e8a73e44852327e1c68787c8a195a2745089f2ec47c27c99a1e29c5f8bb28c12e2341c4bb14624c4085d9362dc4cd433e4929f642c9c9ce13928622c7190b2347f0320e4228b708242c1fc830831244d81891a27a5083b264264b509a2ba2c64c88f09a13e5193a1943c8bf86b10e22c1d8cf20449c1323fafe1f6398938a60b4718af2960f29c91b16a4cc248a211e19e9c89c9ce4f492841a364cc858679271ce5b92f0e347c578e211a20c47c9f24c28c5b91f0ee1ac28ca706b46c46caf2662a246d2722613f47c93a16146264e307124c1365789926616c5383fa4e24c8399e958949492822dd170388532341c49d21613a1e8b52ecdb)
(br 93
(k 9 40 0xfe7787723e4e4a09052764949e8490b626c234ab1549989f2fc528752ba0ee3588715d28c4f4c30710945752116613e30c2a83fa422cc5384d20a1263a8908552342424695a3c877a2a0f43bc1c5212d45444f8ef2841c66185f9da0e71c420ce325629c509f221c828770720e2568751664e8718ef22e5948a89d16a3b43181c9461c4958b327a20a3a92220a478b28949de8584cc9b9232367387120e156235212162bc879f617e3bc3bd170c341c4f83925624447cd516a42c30cfb1661d51303bced2b4618879aa15a5284907a2842fc9114341c30c9d0ad19c858fb27a23c5a9160ed0ea4e92110e0ea3c877014ca113a3a8310c62a84e9161142842889d2d41c83a8b52440ea899aa22630a7786b2ca6641c4493062fca50910ea2d4958ef24256819c9f11e828284ef25653cad9492661dec589b2da39c33850a1e35462d1f45c5ac8293d1de5999e11e23e23c156478ea50c359221f233823c19c3f93e3542091a034ae8250c41563a91f0b22347111511e578919660b323e3a9460b407e6a841c738ea518670af2343591f08f2cc27ca71150c429c034af0d4388354556b4168f20a71f218c2c8389da4688b0d6614a18b315e2866a95d07528c49014ce710e45c838291d42c87a19e2344980d04a22c1888395d29c1e4d50a71464882c8e20ce7c83887a2682347f1460e5210930ce146478b30920c43892122e22c1e4af33a0441e88a19b1d439c8392b24e234530c60541542d08a1ce51921092508245070911dc7391710e29c19cc31271271c4949da13d1c5330ef23e0b64f9460e20e23aa424e8508a32d4db)
(k 9 32 0x489aa3e497b127681d4db15627c458b72422cc3f17a4f439c9323e1ac4b92b00949324e1ac768a712118c07d2b08f28c389b60ee17cb70bf3e436cab13627a47cb31068d895894897266504d513e8b8538ed11f54c5b89f0bd44c499553bc0e625c9194929639c4a490a4e0ea1368d8654e4d51de718718f927e4e40fe7c92127e5f91717aa383e45e93f1665249125645c358490d547c4e4ef1261945f84527a4a4338b70f428e4c8a31b64849d09d091354228750da27c4687193645c5b94d17a568234e329a45c979470e23b49e8bf2be49c1e89d16e26c24cef43c264144256368db26490a2624c3c84acb7274329791aa22c4acb308b16e8f84da2e2d64ac91a1e2265e8899252b4cf15346c6797a2cc2b92f32225cc39272fa4dc9996528220c4e92313e45c328711c60e25f95515a51d150a386795626c6a8a12fe22d1322a29c8f90f0ab4ad070368711322265b89f91643c2b47909b1945981b4b72f4cf2aa50c469f62722b43b48f91b20e0fe6d8509f24841fc4ec8b4ac4eca38db0ef2b41e9212744b9860999b6768ad9ce1fc2fd1f22e2849f14b0db39c569261da41c830db1f24881fd1f12b3b4a689f25e4ec9995f20e48c9392543c36c3e51f3ec45c338fb09d26cb309589590e5245f89725e778b18619de4f87796620c48824c732c66d89588f1f62cc36a2a0d69383f9ce8584f88b9ce558778489b65786d94e044d8b36d270c61fc9988f08f23e8584f8e6226bc83595a226b392310b28423c4f8a11062fc9191f22e41cc30c30d64ac8592e2425782650b43c1fc930ef0fe1328596615a2644e51329621c3c83c9860a23184514a2664089721e132458a89660fe908339267d99e5a95d))))))
(br 144
(br 124
(k 9 28 0xc70fb1b639c4a49f14ab192324a1a64a5470cf13e5784199a2520ea6189713e5f4438a91565141fca5143234294fb0b247c9297613e2ec4e87515147ca3a8228e54d0f18d16141c4686d8922c29184d1523345a8d319e29c618bb33a2f494a0e2bc938b0a2e31c738ef13d24a3a94151c26d2f0a923e5443a9852de25ea18fb2824a4678e71de4b48bafe1475849289296d47c829330615d497a3620e33aa392f43c8f0751062ec4491720620ace8e707147d550bb13a20c4090514a55438c49c8397652c9d95526eb08bd0ad97639c4ecbf1a62f4618b5102928538e35d45fcb08b0a5241c4a4e31074b487887a464cc585552ea5441b54127c3bc6da5e5181c424ccf286294539a65545991f13e206618e30492ec4e84f4a34945a8a199a2f52b034d6328248c8b85ea8e5f4830e314226c458810d42c893175554108490d312b33cb795522e2fc4992514e1125491a17a6385e93e19e2ac498a317a184a8867a562a86791f33429ca512513e4e834c63ac233c7d91f43c32a4ac6d13a2f4528354a4b7047cc730c5a8a90ea2ac4b9de40c8d9250760941e8a910e3ec9688d2ec9185599a0aa4992f0ef2bc30cb711f2fc156818b710325c9d9332ea44c638c30cd2ec5a92525a6782dc8909a1d4544c317628c5f9c60ab2044f92d1120b4334752462dc5e88d14a415290af0713343bcc318e4942593a5684191f13e40c9981b51f15644ca09512061949d92309a719270b22ec5e836c5991f24644caa90311e28c4b8c252836a2e0db2ecbf0d3179234490bf15b126538bd1462cd0f10721e3a81c84f90f3422eca90ea5781b48130c102548312a224c1e8ab25e2fc5d8134e31244788d21e41cad08f8da11f51c408ea5e4478611266785f8a312e544948ab13e2b48791f154d5)
(br 148
(k 9 30 0x146918a182998615c5d814d87084be85193e2aa5299d36c28c6189193e8288da8e20aad88395615313e3a86392312e3acbe90513e274c31520c25299d1565b88281a14a0cd0d4b723427c5b99e10e27c698c31564ac584468469860da6985f952184184a52dc29430c7f093204ce84e9ce23430d451564783a9762da39c61cc324656c5583f89f28a5b8a2a562a6a3a0e15b2ce9e98513e30aa290533c7104b4b686dafeb09511663ec9f06a46c95a5e16320c23d6d16d27cbd041cbd12f6b4b08e3176234aaada5a44ad4311704a1845488d246be8cd13a2a2c68408ea186ce8aaa361de10ea18bd2fa2a471a0a2aaa38898579c63dc698ab20e5446796e0d333c458b70ab1368b94b04699e50c8d8c30e222c8288124c918b513a17a54841cc32ed450c716e415850c34b418445d8d17a33c9797d20e544a52b425c49c5687f1364f88b06795a2ec3a8e22ac0a8969260f48b12655c518ab12e23c3c9852562cc2c8eb1ce1fc5397906d0ae24d552a41d50504b9472461fc3a92d1164f8d3154093554a911e59ca091f2f25446182920a2cca296e0e427c1b4538830ae2b43f89309aaa9a12822ec3a871116164b49811455e4544550794148d1912f4554368539524145e83d0d31765141e871146108551166d82eca38f20f24f8ca0ad10e4ac29d45176549a1302414268cf0a92aa499412d254438c41c3a9264b40a8571d636c6788722c24c7916620a2a8599861945e8c213e22c5494a13e13e4b8bd19e29c8288f1466145d92d0aa1945283d0c4d5)
(br 160
(k 8 27 0xcf0cf184368beaa22d4458a3204aa8bb0998971f69794a19e5b8e32b4184db0ab1042eaa88b517d45c30825e30b6a528bb2d6554710b4a0a14a9793a1c6554be9056742b430c8b8e213aaa8bb2344ed3d1170f731c4589719522e5d48d15d2ea528529766741c4db27a28d070529172924b48396d50c558450698c7166679171b69783904210522e31c5786d13a568a36d45d53d0db6744901fdb541cb58b6a8667445d3311e25e24856aa23dc518db27a5e85149d10616e33c468c320e2d49795a10727cf715d28c1c5552a24f428c2749f36d570af1f63348999d22e3ac7b85f8eb1a6334711c62ecaa8b30c350c1c4db12f28d231b5066a8627a6397d28ad897528e41c308af16a1245e8353420fe4e84fa0a2ec979ce25e25e6983aa4645c13425c9f16609e3a8499512b481058cad0aa39c4f9022ba47c719331d42052d0825189695e0ea5d86789723e2482b45d856aba308712941d555151234d5)
(br 82
(k 8 30 0x1d40c2b2a30925684bc88313e2c2268251432745d809204bc9190fe5d467875352644b080914e2f41289d1e55d06a8c2aa867ad231a9686a88fa5633c4588f2c220c4f8752aaa893d03d2240ea82828da123e21eb093d2a2554539020c2ba85e98623451c9d10627c2281e9aa2765d872081414204d52a21140680904a0f48f8971764b4ad0184d516e6c4cc90211f354a9056845204739251165544f8591121d55125a2ecb493d13a088311421c4248b5)
(k 9 35 0x8f354b686b1f65e57d02b4792f4558934145b83d1523345a85145489a104ca96d0f23344491a0828f22b4211145746d13a15a0e4558c317d10e2ac73a460544cc8f8cf17629c4e92f36c258109261ee51cb71856c42b4bd05d9aa604b196f30a36cb491735222c3683d19a4ecbc91b20e7145b9b165446882ada224088468823a81e44ea0a0bd2ea10aba194838b732a1b4208121aaa893d0a31610d44cc5b95a49428e929ce2be043a56979ee25e1351f1064cc3186988f9b62ea3dcae93e4ad3b05b96109b34d5d11651c750ae9cec288f94738c2f2a390f0f76d45193348c25ebc9232766d52d18d25a1d51708b95248c3dca31a64aca888d55429c34c8f12636c4183acf741c8995b25626e2c82397927e25c699c631aaa87392322e2b4959554cc4bd510e324659afa6a85681655d25a20c959ad28a544d082b52323c8f9031162ccd513e55c928db1ce45c45cc719a2d4cf15d28e5f4d08bd332464ce8c297d634ab9c52de47d9b25659cc09193326c4d48c71d415d43c678c231c5e8a949431c7593e0426696d2ea28ea293307555446839c67b1a47cae88f18543c1855511f2864bcf71a1724638cd1341aa45cb59571f646c978ef21e2acb68e718e334755243ac3a8b6867ac24cca48c22acad09f03c9ee22c25d471c662c1d49f1b66a84f99e4cc3dd492da266aa8aa98e6746857507516e2926795a0d52b4ae9520ad184cd5e427c48d750ea47ce698b2664acd0b6a15a33c5e9452250520424849436c1d505146b092d2da5158d04bb2aa88cab322a44488d16a4f471)))))
(br 160
(br 131
(br 125
(k 7 19 0x9d88f82fa5e958752de18e5695b2a223e40847cdb4e4b19330ad07bade604558d54ac7587593e2744ac9716349c36d394a48112e3e4b29752ae4cc9f9392ba40c4a4eb29252d47021cf911a31d2924e524bb0d30db31d150eb39c36c49d2f18e204739222061865d8af24e2dd23)
(br 143
(k 8 24 0x30c5b8cf62c59caf1a62d45da720eb176245392b49d93f091ace9485d9ce3544091714b2d656ca89430979a6ae8bb07f39c9e8af22e21c45d291514fc34cb751c2866d8d35bc4bc698a327e30c13e9c96f36c9496b10245cc70ed17a31cad85e89a234b58c49ce1049f91727a35440b32186a98b6840cbb50c9992716e28cf913b266544ae9530ab52c5755b13b2dc938d35fc3e42ec36cc713a4695d08750c4c8639462f43e47f0c72dc31c3b9ee1b66982a234cf71dca18cf0d32dc9982249121cd50ed19e3e5270c70cf18e388af16e18e7b85a90e2b44a4a31760a31845a94a1b6b48468fe2864c85bcbb3e42944b90322e33c578f910e4ccd517d2b)
(br 161
(k 8 23 0x3dc819692663ac2754724e3887b8ea224469761363acd50eb2641d436c60499292a3a2a33649c28e388eb26639c978bd3b4910c2a52574939232b439c9195e664a58c392726630a57569296544c59810c72b4b5a2648cbd25e44cc59853326b4c18c724e7142ec9996f3e4af93b1694a5650209b6a68ae91506148d7505d9b64b45749129644c738c316a3ac4a4d31270bd4a4c712954c2f4638c345459d3312740c48d994e41769492722a9e85d8db45c3e48a95b29218e768bb1864e449d3b1494dc8b859cc72de57c31cbf1a63dc51a521766a84a4bb39c524b39174cd6303f89f2721b6b29b34a4819331ee1aa5785449ca5258cef2964bc52d232921b6ae82f4db49c96849ced2664ecaf8d55d52b)
(k 9 36 0xec17e1da463bcaf86da9e316a982dab6252278b727e5ac36d4b27a19f48d4712321c28c4f876a668a8498db16e7b8ad9034bc56c69afe1de11693a760bd2944c8cf11221c6a8638ea1ee488810ed45419c9f16e19e21cad26c4bc9d93316e7582885503a1f23a83d16a10427c638d51b41aa7c8992ea1b4610991469c828cbb1323543a88a13e31c8117a2fe1f2a392327258c9144c25a6d9273165ac3f94b022ced66ca894b12e54cb18af12630d0313934c1da5fa661da4cd4713b2c6978818f956c2342343b14a2049788715e1cc498f91860db594d303b2f43dca30251292fd5b03b2dc2728196b12651c618bd1b6b9a460a52ec518f710e36c978979a65d57f04f8af16e1181199e34c618d51dc36ceb05f0a534c7694b10317630d2310357c17c7c94625d2b0c71ee2bc7592b03e21c244bb11a30e16d27116132b982d84130a2745a8eb116568af96e17636c33cf934c4cca30eb1b6ba869a9625e16e2092e24e36d230471766aa262c86187c97652c5e8b71364ec5b5231d673830cef2be36ca593b13a3ac3ad2f09b48c2352b1132bc3acb745c3e4912da2eca492d15e4dc619730bb40c5a9692ae5ac525330bd3b47386d9f24fca88999de246a995f1ad4a547133644454ad09e28c2dc51cef2ae59459469ace57c9b95144c4cc51d132464bc51b161b61c45a85a8da2bc518679222ec2f4919da22648d990750da6183a8679323085a9ce1da2ed5d4e444d3d081a8e21c6da2e19d3dc4bcd32d60e44e49f0f7354308a69f22dc5688149c34c35e6785d9da7b93f1861862792912328c7786798e33a17651894a2a55c8996918e6d8e70ef0ef2d51758c8f))))
(br 106
(br 72
(k 9 24 0x34ccf2da48d5312340c2c891b0a524f71471f64986d9c61b65d873ace55439d3f15517639cc8a762465452b0930eb1eea3897902da8544f727e2f434ce312f33c4983092e0daa48ad0ca2ecda9121b615e8f8fb1127c8a3a5a36a24c6843e4d333c7b8d09762049d963256555130bb2ce47c57543123644469551028b8c296115d5b4ce995266534aa8d0aea54c2593f22e36ca482a97a2b4a288d41428c758bb06daba2bce720a2043e5750af4ac1fd2f11f24c40c48c6d33c25647ccf17e6989188f2aa4fc4986512e36c9589795e1fc408e71d61a83a95725e1b51703f1321d44f9510965f4b59b5126256408bb12e29225c408ca414a39ee1361b693863246204ae87f06d33c8989303a5e8678f72ea52c8283925e2bc4395107534c4084f87f1766d86797a1f2498970bb2ac6644fa3e1e823c9191f34c5d8392a2a281c8b5aea33c5e91ab285682bcdb1b44acab05528c4ac9b12e2ec1b67389b57444c8f99e08f3dc81051c4b9c623caf3e4ed)
(k 9 30 0x1da5745da8a614a495d1d639c4f8db13623c2f45104f976448aa0f92b45f82489a4a47686500a4b85e87122c27c44a5a2bc544448651ce5547c8af0b215e76aea15a44c5992f0ea3ac61857a461c65f84687515a698449b60b2524cc9652561d4a28891ce768da1392ac498b310611a4d81493e02433c8b17625c190971a62ec5242c8498821c44b9170522ec8d25a574f706d08b12934c578872b4478650a21287381fc7b8ab18625c6d1764646984f96e52418ce7224a30a3851071aaa579c53224e46d0ca2f456834c578da0e4d08db15a7585691225c6d4411460923a8932641c4948890846144b94a23e3dc758518b30a31b45685fa76768759ce33c544d30a22aa33c8b0b2594810b68e716e61420933272264578bb0326f4b294d1d422c47849224aa8ad01a09494a0a0459d65b9171ce2cc618cf0f92bc328391b60a490236c59a5e3e4719230b22ac578930aa69929322294828bb0821d43d020c829464648b955264618810a34ac3a89c93f17e1dc3888f2dc39cad19e0a3574bb097146164a50bb3e45981b4528810834ac3f8ad1663e48c946ba82a8ad92f4ac1fd0317a20c5d84188f1462ecad0eb25c33d690b714644cf912f0db3dd330ad17a49c998e31ee4a46d92d0aa5a4bf04c99e599a61f22f41164c8f712e21c6d9471f2369051da2ec1e8652bc61))
(br 91
(br 48
(k 9 27 0x414c72b4d315a4544c92d24645c71a8e18e668668db22e3e4830991b431d2b1660bd47c639262863b4719130b642c2b48f1163bc918bf26c50c4accd52c18eb1a7e0be20c34d2b17e224a30d329a0a531cad0a34ac970e315a4e88b92b2aa1c6739051da18e4e8f92bc19c9588598e464518388b23b423e63b3a2fc20496a9a12b5d4bd3dc51c9694d15a252959193ac5d5450d30d32b45788a8cf1471d67791f1ee42cc70ef45c7c86985528a274db0ad1d67d8b31461f642c7795127e3dc1e87718e18e4085519a2745d4ad0ad5142b4eb0ea95a5e0ea2ca2b46d1f619c1de5688a19a31d5504c95a2c87bac6224264366858fb24e2fc9b1864f4ba83a9ee1644b902252334830992cc20cdb09b09b31c3f88b1062ccbd0af19a7c8758a383a95a4a45e98e2cc2f4db19e2fc7c9633aa4b44e94a10636c5e95328d570618229b66988298e5449483baea454a286d8cf25e5949495128a5e83a9ce10e1e81c4a53b42944d0db2bc2a85e8db18620c638ed0ea36841451cf72f4779131c61447d8e71861545188322539)
(br 64
(k 8 19 0x28e4b9d6b292d22a19c9713e4b433aea1645998e2941c47513211726c7595a07125e3695314a2b4d306d0751323e54711a2945e8b30b22c210a7a06d27c4c94617558505031d291b41091f24e48c5f8d312e12e28c8b9050d41554506d0f44caaa0b612f1b4711d62f41b5750971562cc528bd0123ac3d0421d6568b2a8a4152b08b8ea20c08a8595a1ee5588a9f61326d87c9a62cc4b83a8aa0e60a6859231b634c5594715a3ec4c8420369324f94623e2aa1f6d8a8627a638b34accd06692931c698db09a2aca28eb2ea2944683515a2654d)
(k 9 30 0x8a85927211a0fe10e50cd30db2745989b14322c990af4e4478da22a2bc7baaa2a26687589c84699a3ec7184e986034ba8da17a579051f20849f09f91a3e4c28468cd09a114828f90424f8c4aba4656104e8da27cc70f92523b46985928a0344c82506a5745e9060534f46d19a469192a239c948ed2aa0742c97d04a4b41a95d13e414c28211d413e4e94a27215527246aea5149698522a069916358c70ed27e4f8af14612e31c678c30ee28c5708626e33c144671fc27c83033c8d092d695d2a218e76a723682bc490fe2687c86d0833b4ad0594af1da339391d631c4788313e128468ea0c311636c9e84b0ce28c2398e45436c730db2fc0a6639ee0a27c89395e25e31ccf15a4e84c87504a0d43e49d09a20c569153347100b20fe4fb5a4b4a293223c0695d1f23b4418da31c3a84d14a0d43903e4978ab95a12c829ad1240a93913e1348d00a0845e9852ba0441483904a3341c4990ea4488287515e34c069551f25d44c8cd28a2241f2569390ea468bd13ea681a65e8af2ba2cc1a89309a16cc49552c25144f8091d60742c825e55c7131c678cd09221c52875274a68a26642286d15a1e827c711262345e83dc511d44182899a19a5594d0bd4e41444e91217a3e4a1955106698a312e164568aa18e1323dc63975164234f929a2bc6982a8ad13e6144e8753340e22a88a22a20c1f85727a3dc3b8752f42353910b13a5184c8a393a27a2747691512e4e4398ad2346689e9f20aa268a30f91c44904caaa0fb234ad0551c4b49451ee17a698eb04a1d45193913a4485e86710631c3b87f0c624caa89f04a4549e92920a3b49c80903a1644e8750f413e468ab1891d42f4ab8718ea3ac6195a11a1a8948e74e411a9c9da15e1c831d3914431c1f64f8490ea164a291a4e83e455a5e54c418db34c2aca31b441)))
(br 86
(br 161
(k 8 34 0x27cbf3ac8198e4b439d1324e06131c270632449592910b3e4778459c652c3e41c4778f931c2063acbd18ca30f925c18e7696a0c64687688d0a316a52c9589d1367c8211221843904589b08d38c3b4e731c4b89d21c4a49909f1ce3ac4695e1f21d6818960eb5d5050af45c31c38c8194b20a4bc5f9291848b89f25a52839cbf1c69188f8ef15e498a395325659ca59031d624c9192f20a7d824ce7061294bb12923e10e958639ce48c31cfb15d24642cbd9151f68988f9132464585a97e256718738739de454ab86113a4bcae8bd52c31d1715d1f23b49192b2ec8298607198e4086313a12c4789704220c398af0e321c458739262ec8282049318439d231511c43e4fb25618e8199a1de30cd3)
(k 9 34 0x40d671ce438a310331c7c8819de2464a493a160ce8b8a68499471764ac9d9bb0fb69c4692333c5190b1f245c2eced117674534a38f925a45d7f44c244295630c70eb39c77a7251d571370d62ce948e72fc1d44c8890da19e5e8f92922348f07397a17a2445904227c438890c713e33c489152a252c710e71b431c77a264a44690b22e0a33b45e8821190bd3bd3917633c9694b17e454a888d25242d6b02fca33b4c0876a9a2644684116a4b48b88922a1b485b32041624c09512d2654969172ea2349490b0412f5571132d67ca3e30a252a68a697a20676822a16524518f9584224465a122e4a4ab88d0ea17a248f92928287797f2a24a4918fb20a18e309171753ac8113a22e4e424d290cf27623c639f206d33d612461567d99a09340c1847682acb5276544b099e1ce44cc315e5b4a4889a9e11a5f8a4a96478a5a4656c3bc359032b6334a7a1620695847915216524a795b10b51c959d6216698d32044f9271463ac2045fa1645c1850508156c2044b246146498a89ad46458d4f1174ac2044c94a06133c448cd5742d4f929212b2044988716a7685509598e0c2668a31d430c9d11a11534c1298b1465442484caea3b41e830abe5242a86d13a2345911513a5d4a888912b1b48b95e1ce0bd42cc709b33c5f8639460c26985190e488272cc8a35d428c8119a34c1ad5d0f92bc33289a661021146d1c434c5747c8d60d649889a9e4dc53cbf29249c1ad170ef39c2fd2306b11c4159c28c6686689d2729696f06b45c578819170e731c7789715e7585592227230cbf06390224c949232166981fceb1a642cbf8638ee3e48b8ef06114627c778af4ac5597a17a24c684f92724b4cc84d29a574235231891f2768779ce20a3e19e2bc818a327e2746192713e2a2959292164e4fb4bc07511a9c9da37a948f916a2648a8cd112246369490422444090b13a45d55))
(br 81
(br 161
(k 9 24 0x2aa2d4598aa094368cd0921ce4c82649f0fe6d8368b522427c9d0369676b4739532fe13ac2a521ce30c4492f1b63086da0613b204ca9291121d44646193225d2b0c32564dc5f8f748c34c39ccd41418461831c893b53902c98e2564087f10525c3bce70591240e8bf16a20c4f94a04514a309511da4649793d2521b47790b0aa2041fc49d8b25248c9c88315e1552b1394544f97a13a5245a9051125d823e77aaa20c9392f12e48c5f83342a9023ec919272064ac448bd14a27430c6d27c294bb3e44088b10e2fc8f90b0ed27c39c6b07324c4e52b0ed20cbd1c61b63283907397a4c8890e718e3a827c3a98e7c8918409b66989e8b29b6534828ed5542fc9d17648810e639da30c55422ad693e2aa6684d02d2263ec858ef10e18c1a84d1b49190320417e4fa0a1de1d436d1f11f3b44996712e48c7b8af4ac204a51762523328f92b29a48c10e528cd0843ec698611ce334918ea7c836d5d4e436c618f90168da4544f8411f27786da064c831c7524436c294c31021545d875185414ae85f8e748c1d50307513a1b44c8d33e4590418bb36c4b8551f239c668c70a518e3345f89f24c264af11471)
(k 8 36 0x6995d06651f4acf707bac6c98b1a521b69195713a4cc34d130d33ec31c9f16a12b24cc30c71de81848c9f2c22ac8988f13a4a49b95720a42ceb06393e8a895a961b624633a4e0ef58d2d0db2063ec698ab33440c7595e1de1acbf0f739c489b65947795b2662328a9552263ec8f86b1261c45587f13e4dc718bb18e2fc1692905e9da36c778ab0e21641687f1264a4e708f8911263ed5d29a5b4b29150b25d46503dcdb106464610fe27c2b86b2662ac6992d0e238cda9150ea4c8489290e21d40ea0a2a22643687125a3b4559151240e726439cbf0da23c5d8c227cc303889911e5444f86d17aae85da4e164778d320a4a43a9151141ce4c88204fa0631cc324e2bc7b9851062449487522436c738bf20a2ec2c845154264cd07f0da3b434c452d539))
(br 93
(k 0 0 0x0)
(br 151
(k 9 33 0xb50210ea4f8fb1d648c6d8558da2342062a9262165284881a0d4248af0751ee114778cf1860cf36c758c31666382446d27e44c5992327c258a51261545aa721b642c678c314a154558eb1261c45a88122e3f8488488db3b43883a94a114918fb16624c55aba0b21342a89b16614c7d8c31120e41a8bf8a22bc3a849274204970750248752f45112242c369a610e294228890ce25c4e8c224e465491f216a0f92f4204b51da1a8a511a27c4486d93a1a65747109f11a1a91c46d114274489f61612d49309d1da33c558890422486389d13e42c7d8ab0672d4a589730c3b4528db252154368c214a3dc4b49b98e2ac578e720a544750db17e53c5291f0913b436c9999e4a4828930c23ec558b54e5471ee4a48f90322618c4b8730db1fc919170ef24c448f92d44d82fcb51663e42d89b1268586111a3ec75848ccf15647c6d88f08a16623cb517e4e44e49334c8285152b02527a488599d61fc4f97a0d32d41853925a5281024899e4e48287722e27c7504496522a698971242cc5f95d2741de9c9ce0b54a48a93d04a1242fc779a614a4989c8c219e3a84789310e1d49d0eb45c739861674ac16d1fcdb0db1642585591219e7b85a9269c8359d617a5f8499ce45c828939f225caf0db01d0925e89f99e2ac19e938bd2044b54914925c2bcf90db0ef33d0313f1de40cbe88130c42d2b11f5747d87789d1d67b87b8ea11214a3085e8da2ce409490cf4ac33c7512249c59d430ab25c515050c9a864acf710320a49ca49f642c2c29490b2867c9a6a39320ea1f22746d88d09f1b4a182117b4ac33c959f62d45f9321327383ab8a0f45986d95d1a6414968bf12639c638b34e4cd)
(k 7 28 0x4f8388db4a46d25657c4d8d3332534cf11a1945285a85aa5248ca38650941b4c30cf2243a8491232f46145e83a8da3084a4d33ec4cca29573dc1b61d4af2442bc919132064dc34d850e32fceb06d16a7786d86da7e124308a50ca1d4244f716630c5e9ce145185050115233ac3a93f1de4642492d36a226829271ceae82264553f0764f8832662d4498210924143a83a8e2224cd))))))))
(br 176
(br 64
(br 135
(k 8 22 0x678d52cc2165b89d99e5544f98e13433d4515d0f75151708ba7a27c2fd452cec6838c69899414518cd1d44f45351762427e6a98d0eb45c66a5a0d545c294c714629a4f98612f15a2d49d90722e638d55f420a678a315229a8ba9222e778a990b26635489a263545b8ad116184cf1de19e7d94f1862668d89f2aa20aa285295245c4cd2316a7c8d083547945c42c488b522e4ca3224a1e551045919146778f70969de55c4b8a742c4c91711333c28cb324629a718a1a0a10531d1b0c33ac3ac6b4a9354ed)
(br 163
(k 9 28 0x934bc2f4d524645cab899a4a1ee2926a90704da5e6782a92645c8c9150d529c2f4ab0ab3b471867a4a0ea4948b9431f66381c91a488d692531a354b707c8b70a61fcc708f1b4948ed07f35430c552061aa8388b0d52441947692e11e8289927c1d4454a798e41c9185e95238c22cb724a8d836c5b8c326e34c979aa4548d86b0911a64c93d3ac2649291b20e27a5b9153344a4d691914a1948a8a2aea35a9289909f1d66a87c87a46c1fcd30c74f4828cd1c41da838f909293e194718931a6334992a24543c91727a2948d96a12e19a7c8d317e1f2638eb09f9f25484c94a1f2a187caba24630cbd11938c33d030f727e8588190b1c633c7b8839d68b8548c70ea2945e94d14d514534d30f9334559192465b84c8bf19e31ced1251d64643c93311925c699aa418fb2d656c5594b22a5744887b97a1b663a5e1b69d86992e38c81871a3611e46d2311306a5545297515f494a288d2a250c778e30e24f4f91653ac4bc4c9230e222c6d838a3638c75a0a0fb36c8a8f72a423d170e32522acc695113225c4f4d3232534a284b9d645436cbd19e13e7b8afa0a0da3a8a50c31f215c418c25b84bc8f17a33c2f4c315638c759da2ce3dc29c309a63ac184fb0a95e43ad252a21d4aa9aa18e1529494d28a4f4308451221aa4f86516a3ac528f20919b65f8a71561f6618619421f24a4d31151d448c818a4a6645cb399e838ce0d559c3dd2523244c9387b99e3bc818359a62ce63885af21c6a792306b21640c938ed18e8d8699191aa3e44d94d0b530c4bcc716e3343bd2950c34cd68c318e48c6b4612f23e45a8ed2a22ae94869a0a156668939335d442d1b0d54948f0bd2da49cd295107a4fc4fd452ba414669033ec55c31d172a63548193f2baaa8698a9454ad)
(br 177
(k 9 29 0x85a4e8c9ee45c91893a1652cae91311741c28d154bc4bd1b24a22e1ee3a8ed3543b4354db1a627aa68ab14e2cc928e317e19c8b952146312698bf1de2cc9e8ab18e3682fcd5236aa87116e18e2280e4d523446d2911730c1aa292d690524a22abe88d24431d1b0e28189499a1523bcbe94d2524bc618cf13306d4bc938fb1c64b49b97d14e4a48a9a61aa5b87799a19e9f8858a93b453433d291da4148d98e06a93624c558c372417a638f28b95a15a2a4524cd27a45cf90199da4a47c91714a5a8354859b64a4558ed17a0b736d2716638c1aa5492916a38d170db08d3b4c713f18e7c845d3f30c2aa7c88da5231c6a83ca2e24c838a18d53dcbf0f90f93ec2dd2322e42c6d94512740c494a511317e25c9190b2f441ced125354cf20c2dc6783dc859791d49698e1ee2465344d2a41d4cd132126264568a30da5549b8a916e38c7b87b9562cc9186396d3067d9174a41f66a85698e538478991462b436c712063bc9191922e5a88b85a99e31c36c63a52122829da19e4dc9f8ed1462ac4686696e5d51512f29a28c1e8bf2ea46445cb51da48c8a8d530c9f)
(k 9 31 0x127175464ae8fb2260248d94524a624968d6a9a1527c8b50f933422a7794325a4952907512929a5146141428a4a4a687f724a48ab18633c5aa2e0939aa2652f2262dc4651522e5147c89dabe1f29287c9515e44654d25219e35450a0a20a33cb305117e6683b58929a31c528751c633c5989116a3352d08599e30c5189497e3545b8e34dc414a487ba8a2ba928b522a7d85d4679a14bc8f302a48a52d62dc9f93b1f24944950512544c8b8d0a8a10559d7908f454514fb3124b4668368cd4a40c2828cd534ad0fb1d634c618cd1c62ce39a36bf8718cf2a242c8a851a5249c538a51290cd33c33d050622ea4691b05f94634cd50d61291844786b0ea5e8268d528a3695a48c454134d536c4a5070534ad22a8588d16a4b4499232ca41c6d8d524430c5695d292414818b30c2334918911aa2f5251e49e85b9270779052dc2dc7b9b612c5310b29416e6d8c320c4dc52d432a27c933051a529185b8698f71d47f18735425c779da0272dd171290f91863347546c10519a9486d2dc528d505567430ced16a5d43d0d51891d45a93332a5f4b295129a1fc468699324883bc6991718e2344f8794a4be9332464147d9272a220a7b8a51da4fc6a95a0ea25a769571f229c7788d38a2b48b995266594a897d186415031650090d315336c4b8994a45ba864dc9f97d27a8a88992351555))))
(br 80
(k 9 31 0x2f447a0a4e45528a27a8a8db2a222ab28244750d5a116e6640c8410920eb1ee5e8af1a6308184992941147107a3345a89d0752340a31e4168352f41e4a507a2744884119a2dc468710243684f8bd07a2943a89d1462345d8c308a132ae9da25a25a43c9384227ca39512fa534c29552ca07a9284109e8920f21088a3345a85e8aa17aa283ab320e24c88d0bd25a4f4879552a24ec939251b5890574ed14a5f4a68cd20a4c8790c413e108a316a1844695219e0b72aa4ddad11a2ac2163a98e16e8b846a7219c25c4689c8c719ccf06da72778679da3684794a2a4828699170699b6418234c723c31cf70c708423c694c71e4184338ab11a5487b8a9226414b38ef0fe0f44e46d27c18497063a0e1e48b08d1a62a42988b0f220ceb0eb13e6944193211e19c7690b24e4dc978ef20a5197a0ea294538d319a2746188d2ed2904190f11431c751a62945d91b2462d40c4548ed1761543a91a2f40ea698698b551c9911305520e234528b71b62a47d92351c8d90308342c0ea479761864e8b549412523c1a8991d4211050bb1544c93e27a43ca32aa28e30a9283693e634594a90294db41c778cf2ec36d6d16a2864dca30db0db23d550b52642c6928679763bc9391b2ca5b45188d8bb5545a9a60ce27d2f4a420e28cae851ad63a83a82a024439051471041683516e0824684693d08228c310bd11a2280d1b608f1d43d15e594548c69da264a28b5534f9)
(br 48
(br 124
(k 8 23 0x7513213250c4384c9f63a93d34cab83a95e0fe548a78710ea4194509927463a8e07527a514248530da20d470832757904e929294a894d2925148d82be9e9ad2941d49d1c42090519a5d852966106358949532464ecaf94b2a2534a486d083274ab8af26e4bc4c946123274769572fe1de618cf20a1543586194a664278991ad1471d4bf83d0aa132828732f648c999a60ea5188d8bb33431c6684d0aaba91e1aa46cb288327e48c4a51728aaa81c4478510aea387316628cb194d1162644985519a1345289d2dc54c998bb14324e9d9472165b47d8c320a25e678638a9514ab91b11b53caa8d52a20eaa689ea2e48d0f)
(k 9 25 0x2a56519e0ea6d99527a3342a97d29a0873549e94a30c23d1b0ed2f41da36876a1e5b85ea9203a4549d052aba5149c9651da2441c89c952126569990d652407f04256a9a19c1e5650fb35448d391da286528498bf0ef28c6b1632ccbd045354638b31de12c66857216594498c3084a48a914a1e48f16e1524e86a8da1da152528330da1f62cc6d91729a1543c88b94a6a82a4d542c23d1b0a530c08a2a4672164987684e46d43cb70bd52425e2dd0f0f23349e89128e41c9d145a100e91e15e19e30c1d49d08428cd517a3b44886b684498390910ea5681dc9d1b6464a69392dc684a50e25550511722a5947693d25e48c4d9050bd36cd530a5348285697a3ac918368bd50c8b8a391e3ec5986aa1e554af0eb57429c1d4af10e25c859551c643ca304b9d643c838fb1c628c6d8830ea5b8a185e92223caa90f0ea7783ac3ad432ca21cbd0f72448787b95e10e778769c61daaa88f19e1ee8b8579b65f85e8a4a0a618598aa8da4e88294312523648c3190b1253ecbd22a0bd5946d036d251d4a493d2ca4785694a4b42b4574751c6294b293d5344bcb321e554d30b70ad21ea699a4c81b62b4618871d628c4b8ed106d69391b43c82bc7b95a19c5f84c9b615e3dca30f725c2bd1708b1267597a13266842cb720a41ca38ed0a215c4386d94663836c83850cad2641e97a22c25ced16e23c2b4858871da5fc6d3bc126568e21064e83346d18e30a768599aaaa8bb0a38cf14e21c598ed2aa25c8bb1a2ec4789d25a5284b49322e29c768a31651da2722ecd52941e44d23614a478294bf27466828c831da5e80545e9270b628c638bf0423342b8ed20cb70d542c34cad2a529))
(br 56
(k 9 30 0x21652d2d25e6a44894728a286568cf2365f4a8852a7a1440927649c9281654e496854b061949e9da43c4f9891a6288a31222b5d114504584f9da54a5a4bcbe9951034946255127e6a81ad3b52d272548792da3342a86513a2b4ca97d24a25ea28294a94f448856a2a0c4210a2b124f46181b6e48970ca0484112276a9a051354fb1470878eb0b54e4aa8a31b450d851aa768830494d51b4912fa2b42fc9693a294a685288a3ec6693205d8d550c5588193238c5b8cf1a631d5d0915f42446a8552fab384887a1447d8470d6554248cd2ca2947519922a4e43b49924a3ec8d0db030d3912e48c3dcad6b4a983d06a9b63dc2651718d1e4518ad1232d46193e1b6418da34c5d84c8265552fa4f45184d0aa2ec5696d6b4ed04f8eb186368d31261941e8791767785a94a14a6383513e2fc419da2bc8d8ef17638c3c863831c6d1c62290e18d2947f2da194294930a605341c9d0db0a65b86d91607a17e2ecdb24a084719552365a87685b8d511cad06b15a858528af2162dc718ef0ca0844bcbf2ac699520298fe2b4d516e25c518eb16a1ac4e8af1470db354698ad1565f4918936b45d8c73ec45caa8af1a64947d89ca7e468754a429450c9d28a4e4209750cd264aa8d50cd1144689115a82842c498cf1f648d0f1aa3b44dc9f2ca0db41cbb10546c4149e8b2a364dc93923286a384c94315227cae8fb0aaa684784689215423c9d04a226274859031ac51ce309f13229430c6393a7da4a08d41cb189396e3545194714a53cb289f54431cad0ed5541265488b1de28c618cf14d15759cc709315e33d8b06a1d431c8313d18e47851cc750c234274510ea4cc228310fe354529761520571b445132134468bb0252943a89e22e2a277aaa19e2a4650b3a8e698176479af2fe44ca593315e6d88d1de33c718fb0ea555a505109d1d4554a4f9)
(k 9 31 0x25e9e9f25d44f95522a5148c86db424e46847907923244caaaca3dc42d85149494a684eaba3ac6687c96a2ba3b4a50af27233c768f914a5e83552d2a22349393d23233c36d2f22a27c13e9ca466541a9d50ed5348598501d54733e644ba8db0aa6149695d1f6534d55241a567cb994b0c62a4a68db2ba66cd513a4549e88d2aabe83ad3f2062cc85a4a25e8d8a69260d524633d392f462c10731c4f9da4e4918db1c62fc69a865f492811b42c5113913e7697a29c1d52f13a5f45a83195a13e3c892872478a692325e7d81d4ed2ca2747d8790da494978652fa5182eca728622ca29572ea44d475949b95d2c63b4ce9790bd292246a1a72082ca822c755340a4bc8720bb524a290b3ec4bc6daa243c24647a4a6a833d2f03a9da51851a9a24c46966d081d4cf1b628c8d8930ca3544384d09783524a4f48d8a2154bd1a13b44685e95a8286a95128e4548c92724a5949e92f23642c5683920a11e3dc7785512619c6797d0b29b697829a0e0528b90514535451cad1da5e85e876a0e468286bca460e33b4778d324a9686b19e1344e89191720e3bc468ea54436d2728e5946391523228a5e91b25e2b49e8dac480e5651650d63ec8585e9172fc594d31663bc354a29b64f46d1651041d57d12601084aa485119434d4d0a4a7a828a689f07529d5d08199e2f4a29551c61cced13d25c22e3688f1c6464aa86a9da4944987f20a5349688d3ac3262ca2fd6715648c2f8a70ed33c718752aa4f46d4545683dced2745a9324883c8bb16a194154aa91a335290f92aa27ca68d50aa4e47692919a3dc779852ba274b7)))))
(br 168
(br 124
(k 8 28 0x5114d2445141650706a40c2a91a09334c8f2aa0ab41c75076a0ea18979aa3125349f8ed2ca4ccdb9a52c643c34d2b46c5283893a10744c5f9672861d4b586b10736c13341c5a889514554414ec938a53225d854cb725e8f82ecc324e55c578d316e4bc5f9750822f4a305a92f1f63bcbe94d12239c2a87316e27c9ba8a43c8f927146408d8841cbb534aa9a11276244792f33417524e698bd4f43a88f29e2bc6688113a684b291b06a6746a8c22561aa6d9670af2fc9b9330d528c355d127a21697846cd52346689d06d9aa0686aafa1b65f4b28bb12e2d47689d27a1045189211b244a1b4243d490e708a1d47692b19e2f46193319a256be848a4e568d32347111e27d8d00a1642686517a1d41e8a33126c4a697d34a2b44ac778bf1b6669851760cd30a2dd4d08b2b4550815942342aa8a294191594bb27419e409552d529)
(br 148
(k 9 35 0x4d02294536cbe8ad11e24c558b71ce4fc2fc6d94d10246ced614448650ea2341c4d51660a242c20450c71145354538288d523c188409466d827c52a0e25c5391b15e28c9791f1869588d9252cc2044f95a3c8958d50f41252d45b99e3acaa9391762b41c4d51541da388b71662b42c88224a2ec3a8b327401e4756145936c678bf13a1b41647125e0698ea294a29b651c97a4a30c36cd508711e28ca286518639c5f89715e1b4450d52b4610cf1ce36c5f99a0451020d41696a07114623cb51e41c46d0aa3345b89d06d22a754c495b25e19c558ed1ce0d49f94d0aa30c3889d1d42aa204b72cc7248d284142228810b21944e87199a34c15a5fc458b712e154a39026783681a13a534a50d330c39c353bc858cf0aec28db0ad5b4185653626743dc59012104c4844a4a2fc2166986b17e224368af15a438650ad0db4e47391b1d633c5786d1e41b4d529a14214e4994d1aa1e9450a115424a534a297d24e3ec610822942dced19e30c6d8bf22c468184b715e2b4738959d62fc8307f2ac34c928a129a5148a85551c4f836cd31aa1ce568699de17e21865047c612564557b13e5185511a2ac368ce0d5024cb72846a8ea14e5685688b2bc494a50ad10c1a6568eb136448568871ce2c8c227c1106715a2cc216958d534c1b4af0aa28e7588d2c62ac4f92e0da0fe5b88d0c415a3c90214618d4e4859a620c9f83911227c6a8af23cbd)
(k 9 31 0x519072562ec81985272454a289ea9ac483896e0e27381114d1845685eafa7042088c9aa2ba2845e83894629a9c9193822b46a9d10c27683111a52414527a4e4595152364ec4bcbf13e43c7395d14c4597a3bc2341d0bd33c42c5149287233c9c8ad20e24a6a86aa5624a818ef0d55243557d036a9297b4227a19e9c9d11aa2b4a291911a704ed06d13b0e4a4b0a488768db4bc2a9632761249292b13e51c5283a9d616ebe97a29a5d86516a27436c9791a1472f417a9788724a4889d16428e768b71b429a2949389f21e22cb286d96e154738652f4368bb16a275891a152443c4e44f9251a636d5d0d3535070b71760da8389d24ac285e85e92b34c978ed16a2ec2958912252436a1607da8e5e87710e4ac34d5d0e327c598a3a06232be836cd34ec29c8b1030a734c87a163a2154ae94d2ec1b4b70a4b42342369da3224944f94a2fa464879252ca294d08ed61451c228a530a49457836a16c49aa2ba1072949e9762dc2683d0ea22c3687693a3ac4487696a2bc468e23345105509111f654be94d0a3154d516e30ac499d22a0a306d49cca91b0cf4648f8bd11f2cc1554d3543bc538bf10e5344f8ed24e5545195a1ee29a768e314e2ccce86997a47d5d18562443ca389b13e29c468c31222162cc508ad20e51c5394d0aa3aa4a0599466a8ad39c1de618971a6235150ad14d494a51e41b47110b23207aa2834d0b13e2cea391f08da5e2f59511e28e738ad0eb3b449cf73541aa5eb121c62451512f0ed28c5690731212ea28b72321a8e09851c439d25061232354a51190912b54d17d55575047b824fc958db23641cbe98922a594a49252d420638a7a33481)))
(br 80
(br 192
(br 91
(k 8 28 0x21646c4689e694ba92d0752523993931cce8ab08134c189150c70cf21e27c7392522e024baa9a5e8d2aca17a758699320531549708d3e401a4687f2a4768af0990573e415c1652b28e5a47c89b13228c2348b89b1522587592e08d1ac670ca98e4f89e90220d29125574ce83aa5a17aba8092aa2aa768678c7102114aa8e23684a4645650f72a4ba8092f42a82125a2041d4baa9a5549e8a69da1c43d04c91a106368920c24a41292d03a0241081e8b23e44f8750ee20c5598911a204a512b186454494368ed1d49d)
(k 9 31 0x917a17a42caa8bb07518cdb0752ac1b49f0bd5f410b414db06d2f43088a152152948090da4691514729a4149b90f10359c4155d0bd4fc2702125242ccf0753324fc369532ba2f48795548c9684954713a35a3092325a644879753e44942494a12915d34c6d17a0974a4ef0ef3ac7389c96a43caa829cdb2941d54d0a521c39c5ea7a2522f4f70918c24f4490eb25a5350b094a726685e845986829326390f24647c7b86719e39c458971762d4aa8cd13a0241859911a2a4ca97d1394142f45489d256c4867a5a27aae8479f24984fc8596d2ea5348308f54cb39030224dc8a8ef12927c6795d0f71ce5b4ae9a948c7c89287113e1cc918ea1de95892a1e27a4950513d554969020b2a725e895834d4d2f4be8aa5d4ae885a2a4b439c859061a6aa81d4739232ba5e8ab23e53487905132928918920f25488a877a162163bcc321e36840d4324a7c8498f920a186928832ec18e3699a0814a47c96a24a4e9461b63348290f2561247c85497a8b85d8538919ce5189497a1244c8f719e768768a39364dc8f8550fe27c4cd532fa57c91833a4a10f4f463902272548ef13934c8a8186c49da26c6791719a264638d3152968704b189733a12e768a32fa39c53915204928bb2560eab486bd4d61430aa692531239d6518529a3bc9e9471ce33461a722460a36354d13949434c991d627c7387392e5e86987b97a54a521da24a146968af19e1b663869a963a8ae97a5d452ca6aca0ea438a514d0aa6442097510e094b50b52a41fc9d3e507))
(br 208
(k 9 28 0x5e494a9a2529c895a7a1ce92923094a268b903039cc74a4494bc97d1026d836c9325e47c67a9a6644945353924e4dc66b0a2721ee73aba2522725ea460da1ee5ea160db2f4a29152da19a4095d2fa7780123697d2f43092f5d44f431c7787f1d44689d2528289e8c2a72818a514d1762f4ed05e8aa1865a95d0813351723c5f40214153923cb68ed2cac884a49e9b617a9299130644c4e99919a295690338274670a54f43ec3b23e2de9491b20a36c23cbb51cd898521621647d430c309123c9f12f4ac29569494f906d30a30cc692b042154ba8d322e574ca9652d25f44b8f91020d317ac49a52fa1544689f14e3dc9c87515e1455f4b49391b69490f12b4152508109c8a907a27cbd2fe51c3a8814a54d1da34a3e4a503aa0a3e49d2dc3dc9193914e47c7184b1de2dc2110282840a5e04a54861036c5da9a29c4b9371ce41455256948c481a27236894a16102668b513a3124a57d0ab16e204949f25b40ea7c89297a335690bd5d48a8948bb3b4a303aad24f411b4a4d325e49433d451ee3acc295d2ca368b493e1f28785ea9a0da5341b40e97a454baa720b219ec296a19ed28415391694a49e94a0845145b5693221dc578730fe0b43e47507543c4f9391390745b45e99e694188821ad2d48114d27a664398f92ea5a48195d20a2f4b28679da1d41a69e9292d2034a685a07f1b43a82d0221284106d4e5890b53346b44a53d19a5d47b9992725947597d20a3b4a684123499)
(k 8 32 0x3ab129492d0638d303a0c49693d2f24bc678c313e2dd2911a9c89e95518546c1888d2ca7699908d2a418633d5d33a595073622aa4f57513d29407a3691b624d28910aa2748299d31a5f4469852ba5b42dd551293b49993f1294bc15d1da3ab121b4ce95516e96816aea388b514a7c8614ed332415450184838f72261d49e86d94630c469054a4978912ea575392f4094a7a5d44f95515248c8589ea76c49ad2ca294be89ea0a4ccce93f082a7a978e22f5d1013e2dd6530a674b4a52064ba95d3124f422d2d0ed43c6d05b8da3383b88f10e2347b8931144a45795d16a28cba80a5542f4062718bd14e9484520a43c769231268d82110629430c7508227a0754a46d25e57446d5533a5d49690f28a3084a46116a1d41885a99e34d391293349905514a414308921862f515)))
(br 72
(k 9 28 0x2460da6daca464878932724c848c25eb58db264958479123ec57d7907524c48da15245e589095aca8f86103ab126d4cc92f126224a4a5a07b9b691a726a8328bd08d92f2fad09751aa5949e89d524265690d513a1544696924c5242a84d13a1c8a495a2aa2cad09521328c8710bd625050bd0eb48c5197a109752765143897d2ca2b4b48d515d2642f4264d51b43555503bc75085790fe17a8588d1456640cf264599554e4969790c42d25149916a0f4108ad062234269150b54f439189166c28c48390c209a469521072ba44cd6853166d0848c4c8e889953d3913644c8f05eaeae2847a2a28a7789ca7a5b43555522e0da85847a0a5f4ca96530a2884bd5d22e42c9994b276654c297d2d2594ba8ad139265193b42ea9692711e5fc8596d1072b45d52b08f5941f6839761b649c91aae1f68d86a9230d671853d3b2b64aca59da1aa41c710ed25e8f85f873a924fd5508390b5249797d33a1c53311f11a1634bc994f4f9)
(br 86
(k 7 26 0x4b4279571a6a6894a4a56ccc8ab1aa1de5497d2ce19aae95507940c468639ce4ac42c3189b1de2dc4683d25a2a4be8a72464ac9295d2aa1343a9f20615346aaea29a5e9051da46429a7b90f25619a7c90519e494308369752f48c885b1a2d44fc1e8ab14e31c678d520e2d4c6905123464ed14d1f296848caa9da41492876afa4b46a9cea48a492313e264558cf20e34c6698925a2dc9288d12b55515)
(br 106
(k 6 14 0x308552925d4b6833c6153425c4d0b20f23a9551550a958ca317514928d190831232323a9a629a878518f726629a8794714e1d428d031490db51ceb1032924646255534c43c3ca2e21e2a4f91175b52d)
(br 146
(k 8 26 0x10b0cd41c918fb27c6790b2ce40c3e54958c3e46126e4b4252d69325f448d5d0b2a523a8519071e41124f95d1f20f46794a1493e430aea0551d49fa0a19e5e881a7a2464a42dc2dd3f2324ccad94b05953c48ca3236b289fabe30c42cafa6e4b433d490cf3e430c5ba0e958859ce0b728639da121616e9e8bd36a13ebc8a69126248ca1e2161b63ec8c88327a2f4c71ce2164d8ab10b25c38915073a7a948478e72d44ac5e93d26471831c4b90f57c7b99e0c29186d99a0c72562f4611565ec4f8858ea4a50510f2522ac2288d20e136738c312e3347189946c4a4859053ac31c08a308f92a4c688d0f91b48a8c392e17ace92d0c7534678ab1860fe2a89e99a1525f4a6a5220a1d5192dd47)
(k 9 24 0x2962565192b595292f22daa483506d1463a848d2927c4a51521e574ce9552322529688991f29e4f410685a3613e948bd1ee48c5594753467866a2e5f418e14d1ee55c8da86b18534c729248d551322f426431c714ac5347b94b2262cc5395717a4ac8c96d1f24f50f28ca39da2522ba4c9752328281b5ad152634a68552460f4bc9552ea2941c4bc89921e5d4739172aa29c9586d4b4be8968cd3e4264b197a41429a96aba4548c96e18916e26466a7a27a8a8eb16a28c4a49f14719e2f4af89f20a48c9baea07546ca3a920a34f50f2322523b52d06d8c72ea8d827a5a33c43cb708316e9485b96d27c2dc8d0213343b4b50612654d10b1462dc20d3310f3dc6788d9da464236a38a34a41541a9192f44a5150a696e4fad64782a52909f2940f4c321d29226768ab1292fc69894a4645c4984b9ce252678e23344b422d29246518339753e43e54909ea1e5e894a2a0e25b8898a4843a5a3384197e3dc5b8739460cf18e96a1e134b29150d41141c49f28e3ac51cd30c743c538b719e0f2528e72ca454a48bd0cd3e4184350da3a89e9173625f42991524628c5b8fb17a3e4949494ac0ea4f49f9332fa0d496a52524768f71ad3ac108590ca294a686993d28e4b4a487c89f1da1cc66a9a0f934c830f91da8796a27a3e46126507)))))))))))
(br 124
(br 84
(br 144
(br 106
(k 8 32 0x4eced18d12a564ae96f14341c9f91f07119423c9d0a73b449ce306545c4ac6d9ae5d84695a23e0da7185393a34c4dc41a560a41449f0ed1a63889588a23e528b311725447cd71472ba1b4a591b20a41c3f96f13a47d0f17512a4b49888d1021b48395a5b81fd450ca55c7697523e2b4968970e35650310320e45c56a6610760c4d8d314f13a538ad10335c2b24ea661143b4ae94a19443c468bb0e6494a29a126209d21c39ab64cc528c26386baf25ec08835166a299d13e624d299531a6442084d08a4b48f9171a638c368a50ca4ac569811455c5290db0a71764a5072561b431d1f04a5572565b93138c27d3712945c818718d32cc17669a1e0e30da9495a14e1b4d75541263085116e2ac29c813221763884fb8238c5e46d0934a44a45b95a11738c498ee658584d711e1fcc88cb2524cc149a1262564bd)
(br 86
(k 7 21 0x34871afa0899232564fa862cc8d9da1960ed1356125224c24cfb2f451c6d06910e92835ced1de4ccc28952f238c9288a13a18e769292dc5393f28e50c4d16e24c3888923e2eca982507a1b4e28455544a505031cafaea5f4aa879584838fb08a284498b71762f42fd291124684f9472ea38caa8bb16e9892d)
(k 9 28 0x24e32a2949e93306531c46ced2e2094830832f421c408c22aa2685287a6343b52f15522e658408c70a22f4d706904999a2f44d11b05d91e3345fa0e4e84094a1b66b8718cb1b42cc528452b62d426a1e1c61c64e8522524cd2f05e9171c62d46915e0a45d8b32ae27423cd71362fc2dd2f156052499da1963b45b95b0b738c9493e06b88a149291761dc5e8a528c38c478f216e43c5d96e21e4085b91a4e85d9a626c31c2fc8d1a64cc4d8d720c0a25b88a2842dc3d1231041c63b434cd72dc579030b741c4d8da15d144cd0bf1ae4cc9d8b318e3345d94614e1064096a1ae284bd0948bd27a368b308d1447185e8c23346d85197616e4e92616a2f44686d96e252838772661fd2f0839b643c234bb134144408ca13a234a198d25e3c83083293a2f4ba88329435584448108328ab18e0651fc4090f2fc4f9750451b44aa0e20e44863a5e31a66824c5f86b9b66b42f83498e26c5786d99a839050ca4ac5299d27448c274a297620e4492b26643c6697546c28ce30e704d13a4f85289d2ec4193d1ae1463692b1567686985295f1ce47d0f07f35c959231163ec35c931120ed27a369852fad889e92a28a4f46d9761162fc739070d760c7d93a06b85a34ced2367143488b0c26b4be90514a3ed75022aae34ce30449572744798e23e414cd2dc4a45285183f976229051c614a3092b0bb254d68cd0891b4879963887184798e28c1fc5b88911f18e44c9d24e3bc838a3a666349f1572bcc1849cc734c2a65b88f18e538a994723e6b86b96609f18ebe96a28e9585b97a1ae38ccb03291e2264f8a391f2dc5e8a99f60db1a4ab159236698478712fc6b821d4716346cad89f32a4cc558a341c4fccb2ed25)))
(br 152
(br 106
(k 8 23 0x1051668588592a4ccae91b1461ae5d843c63a5e30a164fc4a8a513e2ac5785396b2dc4bc91a8e146234bb0a2a5e5d4a6925415790aa8c28f8308b727654c9194b26642c9cb6a14e2ed1709b8c2718244cb12714620c4f98e0ca5d8ab15e2dc43c5792a1768b8c18ab09521e5b8bd35c3ed1f11f22e718308952956511f1341b4538cb1a64bc638aa9ae45ca6a522964bc55d0513715a0f4999c64e88f883234a38d729c3889b13e25418c9d09f29427d2910b14e2744f8a32dc16e53a5616e9188d95622c31c8f92614e4a4d308297942c9491f0b324c528ab05222c4f976091204a68ab25222c3888d12a2ec59a4e23e4a4af1270da294658710ca26c4b8a738cdb)
(br 101
(k 7 25 0xe715a176a694b2f64ac9d9262f4698fb08f48c48c7f25e1f6538bc93e4dc4f48114d2dc5588d8bd16a334528d34a44a4539b626648d0315b20626e99a4a14a13d31c12cb71c45d84a9ae0725684bc4d27c1c49107129a6d89e95609a4f41843514a5e81c45596e9585b88b8a3634d294516a9488d8ad13e5385e52f27650cda92926e5945da4a8582fd6513f1dc8292d2964dce086d9a1184bc92929a2b446ca31171769e89ba4a4ace3)
(br 91
(k 8 26 0x5d49784e8932c2a392d1664fc4a52b05a9768d84a4ef0db3ed250bb1665688d8a34dc4a469a9a1b639d231470bb34c8d92343c46c3886393919a7d92325643c6b8ef1762362cc878ad2963345e856926a687d91b27429c36cef17e4e52547c4ac4acd745c20c5bc6b5346b0ee23d2f35c1a66d93e4ac0d50f0bd41443cef1052ec1cca306d17623c409752d44a84788335217c7127e12711e48c518b3494bf08797135c9d1171562f4a512b09a4fc4bd2933413a17aa28b50710da27cb19aeb888150c414978cd2ea23e6d98e31a252668b55546841b5710bb494639750e255450d650bb2751b1750da56a16046cbf4949c8af14ab897524e252638538c62f2a593d09d2ac2fcd308328c20d1714713e2ec69a0a0c6aa834c234bf156284519062ec5a84194a50c3511f18e4dc8b9050d227c389395349588291729a2ec235292b4e3)
(k 9 40 0xbf38c82a0a8587326e574a791f2e654cab8638d740c9388191628e1a44d8a511a719230db34c51caf1222b5251de43c8b8e701c97e3bc5697a4783f9561792ca4a4969272462445289d23c2b8ef21e28e8f9570db38c2447122e17e558e70d40db42c719712aa244ab8fb1de43c8f8e723c55a9615a5986d8d353417e4787194a2f4558ef21e39ca59a14e423cb512a1026693d0450db31c6b84d9a643c8b8af25656c23cb523e14a598ef1f61b66683c88d22e2bc3092314e5e8539ce27255a5e15a2d46387912a18e3884f4bd534738ef1b638c5989e8611661c4638ab26638cb2a7249831c7190b12a26c5690f1163ec8f1de34c538529452964bc4a95b12e3ec4589b15e534999ce1c42666391f24c1286da522d42b4cd1291ce4cc308a725e5e81c95627495a3604d27c36d0522e18c1691b0db2ac1c49d16a156288951ce2f45293d2ec0ca5e87388a36c46d1f05a6d418454c9b8fe1144994a2f6236b2a164bc18431a4a0bd1849bb1a14a20a5f9c6125295790931ce2554d036d25634aa8cd0db1b49c9a106a0c48d01c8ca4f8368bf122558528ab12636ca68359ae1ae4f90f2565542acd30a52cc5a8cd20411406c3189320a308e20c747c9d88321e52caa92d266216a18bb2a64ac71a7a2363bc739272fa11e9794b1ae3344bd3d2aa31aa692b4a41c44f8bd2b4a3))))
(br 176
(br 80
(k 8 31 0x12a4ccdb09620e3990b0ee26c3f8a32aa5d9232061767d93722e4bc3390f0691392544688725e10721cbd26628cd70db21645c899070d73bc8189b1b42ec4f8f20db13a5d8fb13621caa90f46c49ce30b713a5785e8bb1c65685b90f2cc20e5d8ef11e1b4438ad2d4514858a70db0671ae40c932ca42c8782093e3685e84a1b607a5b97616e234e304397a3c83695a16e2f44396a14e4e8114e31c4c704504953d35cdb21e27c4388793a27a7186b9562cca68ad16a3b481021c692261dc858e30f4468a327a2522521a96523643c36c9e883514898899c64946d06d11a3594d1250519063690f1842f42dc614e416e36c498d25d85a8f211a4a81846d1c4d3)
(br 56
(k 9 34 0x6ba161da9e9391c61c64f4979965b8879a648cac8ef2764fcaa90322e22c5188315676865a6e38c2468786b1de40c9e9134e44e52710b46c34c71a4a5f841c879a649823cd70d706d38ca383d06d14722eaa9da5f8cb34a24d290ed0a512e0d64c92720e22c38ca32fc3f8559965344993e2aa4a49289314642c1190f2b42465f847a522528d8a306d514978d320e43c6b94d1f624d6d10b4cc12323624ce31b6368918fe3ec4f8cb29a5546b90f26657827a58d571c611e928ab9ae514bf3323ec1190f15a4cc9d13f26e16e9796d0ed34c8394d0b72b48186da4e16e57891a1e15e999aa0d72742748f1965349c9331263547d8d319415a43cac93d20443827c9b354558a316e0da498b299623c594949252940a46513909eaba8783d252534a286d18445c4393d0d22b47186b0ad3ec8315528e1da948ab07a1fc9994d0778da2ac898fb196754ae8499c69c94510f42c36c651293545688a22e13a5552924e494a686a8931464f8ad1026b98e1f627423c4189e9566d86a89f1e441c6b0db254254ed09528c354cb0c6a725b86d90e10f354ad13d1da5949f91724e4cc949a513a528638ab1aa36c7d8cb1ae23c4f8ae8ca09a1e84fa8a28a5b84a95a2789c95d0295142dc8394a4a4769a65d89c9270db4cccd)
(br 48
(k 9 26 0x9c8ed14e2f4b18770e611e4998e2cc5184e4932167788586391aaa8e316e206236638bd2264dc939551de28c718fe16e368ef27650cbf0fe24c5785b85b91a6385b846cdb31c919da2364e94d0e3254328a18fb2f42dcb30ef0ed2fc948350ca24c3bca713a3ec991033548313d1462364ccef3343544948598e4ec718ed0ca294a28bd1a60b7494ef0fb28c3bc930d540c2dd2312716e26c328a515e28c36cef0ef2f4398d32468d84797e5d836c818a51f625497a7e44c2ec33a7238c9b9961462725b8d317a3345f923196274bf82f6a18c68fe94851a762724ecc715d53424aa6a8a5d848cd34cc34c6a8a528a32cbe94d1293355525e29a49c8d81ea52252ad889a662bc48d2f07f1b6a384789521c31c9d19d0711316e51c5e89924659c7791b0650da6589508352c2645b8cb14a4dcbf25e8b85d8bf10e1da27a5b89319a46cd31273bc34d330ef5144cccb066a76aa82ba69a729185b8ed266272499aa052a5e21c32cbf4f432cc706a57c4e8ed1064cc0d54317653cb28d524646caa8ef42c1264a8ef5340e62cc8d89d29e5950b17649c919331da3551743c49cb797529e4e4b293f24627a5d85b90b28aa3869d233b41da4dc7d92743d5d09193d6844f5274cc3b45bafa2465e885b2a17e2f44dcb7206234a394f1aa41c5d9272468b89b876a724bc9f96f2f22747d96512351d7110303fa46a386524e4bc4cc4c8d32462cc6a8479272dc21cbb17d32c16e3f92f2f50b0e2a167786989941d2513d14548d55069933634598bb11e15e6681a8bb2742cdbd34a17a33821c1d31c2f44f4b723421cd50538da2fc3384c99a208b88ca0fb2dc938bb11a48ca306532c26c1b4638bb3ec5e86d9de614b29a50fb195394a4d7)
(k 9 25 0x8b9470c71b610ea3a5e1569b82dd0f14a49cd313e0ed4bcd50fb1da918918d72cc21e9791328e29c3ec9f1b62ac939234cc3b4b296a2261ae9394603693d1b61489e89a4dd452261fc328a532c0ca6584bd0f2ca1e4d722628a598830b34cc6a8a516a27c919321475951b19514a6544989d08a3b52f2d68791313d51c5ec832ea5f44f91b2463555d05a8795154d05397e1ae8594d08592335d651653ec28a6b94d2760f44394f20e6395b07f29423c8389927c42c4d041a7a65831d0b3541ae2fd0b2fe5583f92f2ccba89d2b22ac9e8cb57c9392323644c519071062645998d1de9986596a9284ed4714650c4ed6326e4cc658d524653461c9193744c8b9c61795642dc89a7a2d4719652365355506d03fa7a4cca792335c18e31a5f96aa39a50352345281b4bf1360e49d18d55451c1a87a25e294468961a64f85f8ed0fe5342583d27a2681e8ca0c716e6b9bd13e694d695528c35cb302132d2910b08d2fcc28cb2fa0d41684507a2f2ae89d0c711a3c90f22e35aa68d713224c7696d2aa5686b84989a264ac87f16a534468268b3146114ab95a194cd))))
(br 184
(br 56
(k 9 33 0xe3252114aa95926e4b44585b13f2166b86ba8a28c5150f1452549c87d9ce12a7787194a14a25a518990ee0ca1286113e2542649d1ae21c5b89c9da0ee9798d16314b48c5593b12e4bc4dd0322e3bc89876aaa46c4bd471aeab86ba1e0fe14614a309c64897e1c613938cae8ef1ae5548990b2fe5f89b12228cad0449291b4aa88328646c518912ca16e8795b27228a2fc9c8a327648c6b9532164a46d9033b442c5f92a29e3ece30672ac554af1de194d30d325a15636cd5106a6851a765ccc89852b657c9b96d2a656418ca325a1a63ed0f4e443d55076a5a5649d90355c82871a262ca38d250610a66a91711b25a35492a8a4bca68224d50ed2264785f20a4bc398bf0d526c258a30671a6528d74a43b4354892b40891b41283507a5546b91729a354a28453b44d8ad0a434c478611b628c5589308a0c4a68690569ae94a16226184a29251571447686920a2fc9d1471460a51848f194c70c714a50c3684face1acad8910e345c97849a5a22e81832a162727d8a1a5628a8789695a2164e55d085912ac85150b35c252859655542b54d0e3122294518ad1453ec9532c2ba5189c9961469d88f8b74942248f167354224ad1252564e89585f94a2444a8a336c2722b51b3b4aa89c94d28a4947685fa8616e448ad0ca1aa1b61193a31a65a5a07d84a45c65947226d288f8bd8ca9689695a494c6808cc72745f46aa8a13ad6a525d8cd)
(k 8 28 0x4d23e55c9797d24a29451835132354a593f2da55431ced1324ac9197d1764683d06a38c5e94d145194858bab22574aa92d16a32c928ad09a2089daca6a43546b851d3911f14656c4f8ab4ec9b91731c918af1a64bc29c5599612a32c108af07a21c268a219631d2d0659c65a810e368b513e3bc9b94b1ae4ac91a725344a8af0c27689c8cb20a4bc6a97a04d2f48b9232fa0846a95a0da2b4268db13e3525ea1655442c7791f0c73ec518cb14e18e71923494890574874948586d19653428e35457a4a28c5293e39c294ab2d636c4988d2aa1aa09545145254234ed12d2b579))
(br 148
(k 7 32 0x28cbd5542128cc09a51472f4c730a4b41ce5eaca272578b31a62ec11e554b28ed644b513a0ab1b4710a398e554ad16d0bd4946118d13abe89e8b75e40d2aa85691a5f4308711da2f50716516e4085697e3344c8cb1aa05a88a3c84d0ca0f4208cd53441c56ba213f5e5b1105144d0945)
(br 64
(k 7 32 0x4bd3d1b45993323641c4e8452b21a80fb5e51f3541b65f84d8a627c87146638a39c6306318b516621665a4a13e32c594870a46350f2562ca6b86b4d505a114ce9852fa4adc11230e34959510f28e7696d044aeaaa896b1216aa6809abaa5a0fb135ad2b41946595629a8b8bca0a13a66836942c089ea8a26438891)
(k 9 43 0x3329c8438d20f41a84a25433aca5e49b90711e2b446828cc713e2645f8cb1b62945e95f25e48cec9853620826a847c4cd0b595251791425d9a90e2272c693704cd65644ae99511a1c476989664a39222462843c89328e14438a0a2f2be826aaa0d0a4e268d33b41a83d2be494559894e48f90b14a3544c82d12a234c299520a5f4228650f20a4a3851362e8838ada051cfb1a642c8b9550956556403b4114e4c491f32a615d10822aa6a9b522e4896d0f24143290b28e5f4d89597041c424c6a8cb0e22b45e4a51322ac4a9225b43c9370ca9680721957903d4e420b221964c9050991444e44d03b5396458d1396c48b9472b2718168b708d17a2ac14c5398e0d223e4988a3b4718b317634d391392b236cb58b31c62ec5ea4a5f42f4790bb0f24a8a51991341a465041264284698228da12c3284d2fa3b4528e20e22ec5392d25e45cbf19a18b624be99603c8e312a2285e91a9c8521252343482d5e4414be9b51453d03d1da4e84e4094b711e255651dac082ed0707a1b44e48f2165e47699d1662d44ea8a0bd0338538bd2dc1e942574568e30bd3b46a8da694c68b51962ecb68528ca6146b5551596c482879065144b2a7217a2b4639473a236cbe8e31761341c9b11962946a89d0ca928928d51ce43c6b8c71b63b4a389316e234829c12da564aa9815e40ed3545292522e51c5698e2545d8cb0520c4354410f2144168b72b26052d28a1c4669122caa6834c8d90b02366d91ad083d2aa2dc8591731c4a81cc8d2cc12ad0976272a68c6a4a28e21c8b89321647c979252f408ad094505ba720d46baea554969952fa49436a0e08d605791da274a1042294658d51321c461)))))))
(br 80
(br 105
(br 91
(k 9 29 0xa60646d88f10b1cc1cc29a7a4682b88a11a638870cf4841a45b13d5d4115270358d718e4688328c444810220a6128710bb2544f43992938c27a5d811112054409210cf43c9381498e222228a304a0857907125c24c4f8aa91212e678d727216c87827c5b1c65d867aea09e35ca317457c449862163b4a99430971fc498a719e52c49483147226478ab0fb38c91892a361254dc3b51b15638ca19291376052b13d25250d5512712e83849ccf15e30d0f07d94641cd707f096256358db12f0cc224d706b24249895a0e20423c4094e20c27ce31cc6d048497174719390b64443f86908f0cf20c2f47f10224c4f4d711212633d070cf216204fb0af38c0e8691b41748589330c27c4190f0ce33c9394e28aa68af8cf06d31c168571c62ac2c88717a204a69390d22282e9760da5349c8a72543d14a13950c41d2910f24c5383319b3ec6f50b0879268d88785787f10e6b94d2722ed6f13d21e754be94d4dc2422ab0a21e3384993713727a15d6f24224e97833a4a3b43b4498bb53428e4bd1b66c24c8d96722636c4392123c555856344bd7508f25611e8981da6e6784487d99e54c9b92f2225549093127a43c8d90b31c1b4a194d10e19c9c8bb1262f4448a703a33d5d039a1e4848384519e3ec1749e9762422a8951469688d94d29650c2789515528c8885b2a642c33c6d14a1cc3f895a4623c484bb38c610831260934bc731c610690804a2c869265651466040d23f88320ea5820c6921c1648f07311e5bcc081fd2b106948da1dc6444e4a5242604a69120b225227c21c671a4368439da9382a86711233c7188f2ec3b4a692a28e20cb09652aa1fc2c8a98e627c87911204b5)
(br 81
(k 8 23 0x5796a4092933c9188d12636c52cfb09ca1e6194312f1da8d826d0f2f4256409de18533c9111b21650c3f94b2262bc6d88d2522cd550bd25c4a49988d0c624c30c8112e16a9792310616a6d8408750aa4485ea3624457a0e10f30c25a879da4f49b88da162043f8831222349794b24e10b24cbd0b533c4b91e186186574cf166b187788f2523ec3f8af35c19e9e9652763ec2a8bd1de44cc091b28617a564a188118624c96a6621e30d0b10b25c20d290308a656c7788d5541d4b310f35cc705399e7186392719e30cab)
(br 71
(k 9 36 0x1da4c84bced27c6794b20659451c6d98e07a1746914a05d1b48904f8992d5390db4f44f44f47529644c6d9232864c4164ed2444a88d05b5147d93d31a48489a522244a88d2220643a89706a22c3f83107a3b42346d24604f89ea3936294398a38989da4883c86d1224e50f1031f63bd7f12f2624949192725225ca591319e8597a0bd19c2f4932d652c9683b09326c24ced12a17a459ae0930cf2160a697a8e1fc8887324624451cb52f44489e91643caa85e93e494718db15435cab0872bc14a3385905a1147689912a1546b90f2864b46106d94e4e429d0f27614e8d93111b31c20e3ca4a42c6789093e44c7794d28607924c25ccf0e624a8597f0625e85391b21643c9b89f0da88833853a1e4c499911294558449392d427a879da0bd49490894a0e52c9c83d35c4a442d1b16a2a9860c31de184558ed44c948e320642c4a91b14736c49ca389f1224c4aa92d24642c498e3286b384885553c444b514e16730c4989f2b22550f12524e484308c325a24cb38e328629c7d90f4f428e929ae12633c2e8b5a1e19e4b53322228624c8d84ccc34a4bd24e2be2525ea4619e36c8d0db2ac488b541cbb)
(k 8 30 0x1471c461a0e53c9192721e2acbb10242c29887061a0e6383a93e20e5784992922421c4f9da1567181e507176678578714bc2ecba91a089b325a4d899113336c7685799e389452442ac30c43cc71c46d09e99e21e4949498649c8d9231564bca70ad9762ac9510f1a114559cc88ab4a49b91b246254bd0c719e44c9188718629c5d8952d4598254af16624c5e8998a7039a16878878bd30c4a4ef0c32bc515751e424c7791611a4cc8912e0929ae22d2928a5549682b94e3689e92d20421c3b88910625c468671024b4458949666782f44385ea222345706248c3bc731b6216528950ea204538fe0ba554369030ae4949c83b2362525787321e3bc8896a29a22210e59a5e204684b536216aa28a71111e4968678b5644c09da28e27c9b8679de24cae9450da50c44d1138c4ac4587f12658c4a8d72ac99))))
(br 99
(br 91
(k 9 26 0x7308909b4e42e8a7a1e74cc293725e24e678ef09b42c610bb0aa2985290b30c2341a93a0fb2365d87321645ca788726e33c579c60e64f81fc6912d2742e95a2ca2242e9020521889083988915a9488719e1764e867a1e0e69c92f2d44993921694885aaa0b41847f0ba308828da4448d92705a71824c7193e1648106a0641262e82d0e21dc3f8870945744b9272722584489359419c71a7a28e2282353933c46c4da1e0aa1c64a4909250e62e95d0614c41c52d2ec5bc5d8e32b41125d85da1e528348671021fc204498ab0d23684a46d2426183688a0945287a0fe2243106d8d24c49295925a3bc9b90f1f623c2e845089484408c310e4bc4e4931291124d96a2783bc2ec4da0e8984f8c622643c9b93124e4849788754c3bd1b10714c3988d946252558ac9ce21644c73a8613d20c559212624dca996f2b250c8589b21e28c20c9711a27cfb0620bb0ee1cc3f90b44c5592f2420c24987a0c08c28992f252484859120da2c23496a0c22266790f11239c0e74e529604a69b13224c4c486d216495652f44a4898cf13e2c665c9f8e71de51c47d4312949c8991719b46c529c607f25c9b93d42c39c534e32b40fe20c6054d26e7195925e33c3b8ef10e252858fb2d41064b98124e2ac399652ba252a684fb2224a5a82115d2b44b4a6a721b6aa82e89715a27c5aa42448414ad27557)
(br 81
(k 8 26 0x2ba6e6192124e4a49d8a70bb24e819071de122ad85da720c64485e90e2069789d1c613326c9b86307644c618ad9de22c0953b11324e2988f8ce1220ce56a16096978ac90e30e42c458870ce2668789d444cf0c328620c978b325249c4e867206408448578da4a41b4610e61d44e8872864448d1071293bd5508d25215e7193b08711a5f4cf11150c1cc812b2057234879212624e4ae9112ec11a8f94326e4bc7d9132f40ea5d8cf30ce7071ab20ea8592f10e2749496b0e349ca18914b4234858ef10222c438969124e422c912ac1228d8ad9862ac908779072665d93d27640c7185da160753bc4793b20624446aaa4984990f23e21c3a89d15e2cc818a725e6b8558d717623c49d4312718c71840c7d986858468bb21667867ac614e9784e55924e11caf0af26cdb)
(k 9 29 0x2ac1c61b49886928a2056527a1564687194a14a948c31de2da4982393a38871a8609141d1713e4a42a8ab10633c618889b62249dabe5ac4f43c9311251c9892929e13640ca50be2228f88384f1fc928888488ea294d09791124fa8613b2be224558cf41cef08fa86b68488ab0ea9383887510624ca183524a06c4493a27a5b46d91a414bb13b04f15f2da49c909763bc8788893a51c7195736a2bc38c871c44490546c2225784f9b613a738ef28640c6b8894bc19e8984f1765a8b316728624c618619363bc8d97a27a1e4a70309764a4718672862be3f89d12222c44d2722e11a4987119e2d450caf94a1267788711123649caf0a516a3ece70539b63bd2f02797640c408db0ea294579360a626c4982b09321e3689385520c2ec310bb22c50cfb05523422c890450f41b41b0cf24426c4996a2063eca71290aa1fcb29051264f449d0721e35c26d2f1053bc3bd1b1ce9997a19926c41c22c9b2f44496d1c61c63184e50733c8f87794314a3895706113b2ed1111129c3bc9d30c8f14733209e27c9996324e0e244c91444c1937092a8e53877aaa24a5e84953d35c5650f0bd21c2f452947414274b509720616a43a360ac94e478bd23633c294db16a38cb1aae2862d4498a74bc5984f9568581334a5132765e4829211744489d2ba206554278ef204988a6a2e4b424a5552941c5ad431752da9c8b083a88117633c5fd292aa38c4a43b16f2bc2da9c9750b5534aa903175131294b48b8449294844b440c8791b4857926241430c30d1b2754708d20610208cab0cf13c5e83a8ba252398b511297809e2aa9e714ca81b0e65b4ab83493a174369a11a14e444d4d07a216988b52aa888888bd2444b4ae92120a5d4978190625e41e845294ad)))
(br 93
(br 109
(k 8 23 0x8d27467a222220ef1c49d18341ca2ab20ea1292d04f50c1d43f10711e4a8154ab0762243190b12a2b24683fa8625ca30b791a50c5d0f221651c27e2b87311e8396d0a339c5790330c4445b48f27c146618252060f43187f24e46c5589d08f234a707f2941065ac55a420b6234afa8a414bd882852b0a5147f29a3325741e94567c2743992d30a27c13d4512a50c4b8309060c23fb061061fc4789511a0c457c2529c4ac4e84bb066787791b24e1fc5585711a48c6791f14e5196e1a4a2834aca6c4ce9892c2444ca8cf25a3b41a96e0d24a93b29a114458948ba1e4b508f1ce44cb394713e2562569491f41c46ca190b30625ca308f28e27c1e87312e39c5289e13e81825cef11e6786796a4984e93d25a2bc5188899e23c718950e327c2743a8931465594516a29491)
(br 103
(k 7 26 0xc496105d5148f1115743883b25a17a9289da560f24e817496a7a5184795a12751c99a524c49f93b23e43c928b52f45683d30227a8895d25a5154d047d3d4456d0a30e2c18968b797a28c3a92216e24a4789d0f2a9857d072161de8888596e54c28d8309eac85b88f41417440c8391323e4ec828fb25a478309229c83b86b0890b41093b26612c28c750e223c8889f20a22c4449d24209f1d43d11120e2dc358d216e1889108b3b4ab)
(k 9 37 0x3f82867388315344c47cfb46c20d3d069224b70b72ac0aa9493d2ca3b49088924a47811b4a4ef2ca2247691e3c8ac93d082094908b51da2ad110ab0610ce8d91129449d030552b415f39c55a723ec858930820aa39c919252ca99855a7a16e23c4990b20ea187389b15c5a93b20651854c9e9212865f4b08c21ce9988b0ae0f4558519264ec95876a2642c44d170a34444f85a91e28623c791f61de568e64a4b093129a224a29392b67788b0ee58ca993b09550c5592323616e7d88392e0b74ac9f08315a38d330b613d3ed0f1431de8f85b91113a2b45a945156738a28b519c046388af5b443c7791e1c6126779290ea18c3b49f0e60cc67caf0908ee27c318ed2521ac5683107a1cc1849b14a2d42d96e1262b4e71331132d4671562781548f12a4c49e92b24654c8f84722246c7385b24218c5582a95a184bd11b0892dc4f5611434a43a87d8ae2564e95b156518b79452522743b8ab22e46c4ba1624a41c8d8908a3106254b712e5385e91b2624945195b2762b49f8630be4aca98a715e2ac4e91f40cc312311e514569221290ae5184694d3b447c7928e14690851953272174c309d45c1c545061a0e4790b02e88f29a3ec7714e3bc3189d0fe11e4a96e1460aa479212ba1d51103387328e4cc7691103f90b1e48f0b70ed3d10f0c440d210610f44897a0554cc9592328a4844895608f154948e70f22745e90b16e5682724946108f1dc1896e2bca987512928c488e70552ac1e4ad0930a32349d414d7)))
(br 161
(k 6 23 0x879267789c89725613c8f90b13e45c458a59de11211e7684f91628c39d1b13a25d0f1333bc5693943c458a30ce25c4f9070bd4447d8e6618618ef2cc939032d43f8750c22449e8d7)
(br 107
(k 6 24 0x558db14d224419110b7274a38732461568f90f1de2568b88f0779b67684694e24a818b32bc4089321625c5e8c3)
(br 72
(k 5 18 0x2d51138c4e92312627c28ca72163bc298a50af2b42bcb30e62ac1c4db28a46c33c8f)
(k 9 39 0xef113222484949da1c62d447c8b92129a39c768992bca285b0af1744a88722e7185a84627c21c4f10242c498859131263ec9c93d23639d0f2dc558bd14e4cc2bc8b10b4941cc5ba0e15e03a42c2dce355c498633322f409e8791b1e43a95d0e316e41c8789317a18c8da721da4f8a723c25615e7d96e4fc3191731236caf8e714e23c8787525c0894a48d96e1de4aced12942c3c8bd0ea29ca306d94b0ba5645a9111263b4b090b28a484ef29a43c918fb1ce45c4b91b5b419c0ce92a56164308a72da24a8583491e20c3a93a61814e5798659823e7d8db20e39c879331160d277840946618450ba444598aa0d628c878830af1c627ced11b4e42d4890e620441c550c31ce498ab1b64f425c9d1661d43093613d30c85a0608913a4cc358fb25641c4f9292362dc5b47689c8f2274af13926c3b4a589b28c3a90317a6195d0459031461b41291f2361d4c30992bcaf88913c558972b40ba1144c92520e28caa9032bc5689f2360c41e93311613c3c8752be1548796d1da42c4d8e21ce938264e71fc4689389d0a30a31f64789d1da1324984c96613a6d8a989d40c4a5370b72ca5349892138c4e451c71a4e43c7682e95a41c8189309e4444e8f25a87111a26c4a45b82c8830c60832421dc43a264b4b79572965b8fb11a26ce30519c63a83a93a45c81881a0e16e27459a1e26e38c9f1692c24e4a688989d2dc4695a57838c7792e5b44f9391161f6af90721643c599035141b61468388b08b51c8b9371ce29a7189393e43c2dcfb10f1664c44788b0f42b451a0610e16e948ed26638c4f90327612c4588894623c970938974a44bd1721e256ac89d2228596a4f44d88d0ea40821e4e54b2d41da5a94625cae8610e226c81986036d3944c2dcfb0620ac49d0307a39c8b89c8b73068384c93e0831b41b47f11a3895e24c478810d22cc2a8ad2accf)))))))
(br 60
(br 136
(br 102
(k 7 26 0xe71861264789710b21c6344d90f2342e93719e7391724644c6d8cb0fe12cb295d29a46c8f8932162d461932029976c686914e5242349912a4e83684213a39c59065a2e6d4329312c250c858cf09924c23c9d0a217475069aca1d42687f15e2748589b9964f8878b52041362348f13a4f4618cf10242c3898e14d23c8b8d721e2344a84fa16598544e715133caf8a69171f64e56d0c350c2ed3304f8fe8f8a68e213e8584e9322fcad)
(br 105
(k 8 26 0x21e3892f21652857aa6146779bd1ae41c4f84682514e20537093175294598a71024c88f09a26e14a8d8ea1de29c408ca11a36842ca506d24cda8c31b627c088810721345d4ed0ea6385f8ef292479331b644ca58cb5bc23d2f1331daad88d8fe29646d0b0ed0a746c7311b262408534659da9b87791b26628c555375440fe99ac214e8387689f2ec20c5390b176a9843c779da1b65398e5a84086517a4dc0686d0ba684b282518e5b44c8898a33b43093d0b21d43899e0bb13e5a8cf20e0941694b0c21d49e88d0e216a518aa294a9a1626c6197d246186b08db0c744c7d86394e3bc4c885a3613ea388d9272ec6b853a0e33c4784f89a15436aba14717e4eca516742c4b87713641c998fb166174368550bd2344784d1021d4679aa0ef18e5f8a31aa14c3f852a6e1543688f19e32ce3)
(br 99
(k 9 33 0x2ec4f0fb42c136768a732c778ad2d4518b284a29a5e84889cacaba82b48709113d5d02a8ef24224ced024ced26c5e8ad2d4292769312ba28c2a8723984384d9224b82f42b53104a484de85708a194ba86d3b424c9793319e2f4b51463187688721638c598db49c494938908a4a864c55d2ce4bcc785699e42c2b4af8ce1443b4438af16619c65873094ac8568da36c499550ae594750c31c442c7d96520e36cac955107484269750e224cd50d51390d2a62af9473026255d26e584b495915f4844ed0715e4cc49c85aea09da627691322e4849baaa0525a83fa4a528569492fa4dc8f91b2664eca38ef39a6d4ce98534ae49c11226c49096d29a604ed0db2d4245650b55d42a897204242b68a52ea494a68d52342ba25e878bb2721c642c2be85996768b315f26c244692662bc4e4a3aea12e468388fe5280d0fb1544786d4f417f295610b204a17429b02724a390f2d223c208b08e25244185518443c58c4f82c89b262b294651c2ec4f8610b221e7791e1fc18c4695923e26c598fb3225841a95735413e939131ce034928c31f629cad07f4843884f92e067ae65d88d93357c739371315f49285d9434ec4c50f0534f41fc599f6a786783a83906c4bd3b1aa2b419d4f0a72344f89706792f14c3494701b2b45386513e3189e9311862b51701415a5d96a4e82425692f3b49990727a2448b82f50b20e6586d0c25d47d8db2ca24cd7)
(k 9 29 0xea21e77871a563a8e318613c918730c327c9c8358da1aa3893124a568778c3294382768d524402518d5124e27c950c345ca685687793a27c2e8950ea1b46794d26433c4c8ad26c48d5f02647133cfb08793a468939170ef30ca695f1361b4479071f633c73aea17e33cdb09535c3546789b1c6294cb0ef0fe46c769271ae3ecbd04848f22e594ed20e3ec26e46cc339c4dd7d26629c0ed39c47a722ca4dd4b216658858b78cb17e769252f417e29d1b2aa15c46d4913323d5104f13329d61051aea11e268479da42c5799e11e2f46591b16623e7d84d9ce36c3b4bf13733c33d611cc23e1b6769de26c5693313139c858fb54c1cc3ed6519e4e84f88f99e5344789b24a15e41cbd0cf2b5272d445c33c23e7792719e5e8cb12219e909310e22348f02535c44d8308f4f47385394a2fc6d8738c315e11739ca521627e90813c713bc479130ef36d1b05f94a14c3485d24229c4789513e154468911461ce27ccb0ea36ce309599e5245f84d12632c4d8af04a27c32d070c230c4e4a524a24228c9288d31a4ac9990b35c33cfb1555644e5650d72424a86b9b66a81c4e71de57c9093326242c3a92b0ed30618c4ac9892621c21c3491a6d85f8a745c354439835f4584be8ed33c7d8538cf4f419e3894313625c4789513e6187689e99e46c6189e8cf4ac47cd50fb48c15e9589736d6d274bb))))
(br 144
(br 86
(k 8 26 0x2e8584aa867aa25a89b2044bd270a89864582509a2241a4bf08716a768544b51040ed051ae09d55caa86335418c971551d43b4bd0bf1c4468a50a31c61290fea89862cc6b92325a2d45f86791a2947d8619de1aa768719290e330c529965782b6d0b4a3a9895748280d16a5f430c9d09a1aa3885d0ef4a429cc18ef4b451c61aa20c318c13c870d2aa8718ef14e208618bf1de25d6b16b20e6782e8c0aaa5452b1430ba2f430d6b19eb688d8aea86768948ed234bb02709e51c4f252414aa92f2fa2049d89711628c3993e13e082a1ada186258898e310e2ec7da4e33c50c409470ed08c4e93624a266838cb23633ca70cf25228ead88b99646c50cc31f6ab8abad6342286769292f43b48f8aeb424a4a517523421e5d8cf27646c8392f3bcc7)
(br 106
(k 7 22 0x1da21e31a50c878e22545745929455d1706115e838c69ae042104a18d723e31c3909692a028619c62a2aa8bb41c5194324e5448d89736a6c4d0989302614b4a5213438ca291a2043a8cf10f16640c2ecd71512bc7189399e6bc31d570b329449c8f083102164a31452341641c4212fc2bc2ec2314a704d787128623c5f8c726c9d02108d634bd)
(k 9 31 0x939061c497a8e16a4f89723c23c8d2aa58c6b8ed0712241066194a14aba84697a087a5e5a88d0b541cd305aa5221e51c778e70c658c6da5e25c6b93d24a184468a5174252528a71662d4878bd2c68d84e8894ac2346188919e34c409551163a85288f0a711a6388b17a34c2e88112408424c91afa0e48f071234928a509e4ac698a708a1950704793a2348f96904a694c895d1668d8598c724e1dc3186913e4959d0712b635ca28531da2cc92a860a424d310820528db23e50c4788741c7109209ca287f09a14c6b893072194ce91208a3b42896a13a0285456102211a4497a2fa2743288916a2345905397a4943089715e2941293d00a2345d02952941d5506793a2346b8ea5d85e89b2ea234698b513e1765292a0b51da24c388af25e6d8bf0a517e6186393e1da29c479371c69685287125e48c768932242a8938da1da408d710f1ae36cc386da4e49463843961184978af0fe2fc1d4529262cc0e49f0bf14e4084096a4e86389325e27c3f8b315e2fc6186d1da1c4448452aace89e9032562ec989332763b42290525a224cf12b19e1da4faea14a49c309751da25cae8529121546b87534c294494bf0da256678c709d27c2a8752341246989324a1fc1048d1da5e85d889022554968678bb33a948710ea4f47689b07131c3088114e4946b88d17414a2ec71254a30a314e26c958db25e30c5793311e43c4b86127a2362246392929424a25c359124f8959c633c24ca88e20212d46789715e27c528ae8e25d4ed07106a2bc7188f28a25c228550dac68294ed2da5f4a88511864ac2952926e4cca288f1c633c2a8b20e24a88789514e4082c889102254388fe1612955509535ccb)))
(br 152
(k 9 30 0x17a499471c63b44889714e26c4f8d720a36c678698cf05396a7d94b23e40c7686995e39c24c9511a26c6b95d12e36d2f1250e44bc5e89111a638750512ec27c5a99a17617a22c730cf38c2f52921611e6183a84227c0c44f81899e668718c32945f4978972ba768574ed20a24a9498e11e13e7696a19e10b534c318e29c31d252564bc35c8292d29aa18979da2be5288d2042d45d8c7244ad0b512636c1d4915942bd3d0c316a4bc204cf16519a3a8af1b646c4684797615a7689314a4e8ba85d102254498bf1842344a8ed14d2ec3289109a184b293d25e15c2889d08a34c6d8cd12638830881832976116d789d12620641882aae528d70830a52fc8110f126578968bb13e4944e9552525a8738d74bc14a4187193e6982945d8e22d4950b517630d2b08f0c32054d0b316a2fccf0c317e31c978d71de47c4f88f26e23e71871a0a53467a721da2082fc52a4a33c2752b1a62542a8410ba5349c91a10230c468952ea1047385d27224ca70b317e22c9105794a18c3b8c313e25c678a726e2d61cc8d1261766347692a11a6384b89f26e2fc638cf0d61dc5389308448c8f1251da208479390ba4897a1ce31c2f93725e12c5f87395e2a28788111f40c31c9f07513e4e84e8fb42c29c5d9c62524e4768e314e4acba99e19e1ce60cc32d42752d2b4a3034d0f2668d87f166126538ad09214346ced1ae27cbf1da42c4187f1361343694d0aa22e684ad2ea4cc9687da4a1168298e1ce17e858fb1ae27d5110f2ea2453d0915140aa5da5212227c8f0612ae1343687f0a540c45897122254919512564a42a8d320431c949b613e5788798615a29c4d8204ad27cab8db1a666831ca517e36c5193712634c578c338c43c4ad0333c23c4589317a1044a84a8a22444bc9b84996746c3b9570a529c958af544254518aa17648c31d6534c272bf8a518652c4987394633ced03b9262949b0a70ed1864d8ad15e0c44d2d4cb)
(br 168
(br 148
(k 8 31 0x9d19652821c352fc4e8778af0940e8839964bca50356458d112134328c18ba5b43a8aa96d234354388c325e6c48289f312074128490ea108519661aa5e94d0db0e2a288f8250c413a5d95a13a3685516a09f067ac22945fa4e2aaa592b2ca42cb513615441c731ae674a286111a25c8108b0ef30c4b8af17629c6783b1a615a8391b0da39c6d86996a24c0688d0620d49c9911126681fc958d741c9787104e9764986b94e1b66988b0338bb41c3888b15e414a693e2c25989c96132c5344e9120c621c598fb1da2fcd51452342ec7507d93a2c84e902176668a21aa2b441)
(k 9 29 0x4e9364f93a1142a8b30da40c5f88d14d1644bcbd256a2841196174c885a89f04241c3a88d3222fc4d8a713a16a2e92211e3b49509d2bc3b4ba94612a0d4611530d34dc5d89d1ce0c42488929417643d2b26e2fc5992f2c2554d514d2ea14d41c818cb1ae23d610ba3548115a0fb1ae514aea5e2fc739072ee2bc40d530b551c9e8caa7616ab28a3ac20bf3544f9071ce1743545a99e11e354bd05990256a4e04e9b65f4999aa2b45f8a327a5d8158cf09e1752447191b1ae938af12e2ec6988911a3543a86217a3b4be8a716a28c8595520e28e568491042bd050af0c31272b4b517a4ad0f01029394643c618d31962344aac230a9217d2b4228752b250c2c8313222244683523e1048d85112a534cd038d8930c43cbf2fa2444794533a3548d95529a334568e229a2bc46c9d8ed32ca984f89125e1764d8b314e254d08ed0bd0a22c8db11a1848f02bd53294538ed11e4dc5a81128c28c659c60bf28c738af0ba148c283094a8284988917a6a87185e828a0e8d9d120a122518cb25e235490ed1aac88528ed2925846d8c311a5346a86219653430cd50ca184229050ea234410a3a0e57c699531c417a2949119e28c3a89f1862d4534ed0e35acad0618e224ccd0a502546c8994729a4bc8f88f13d3345e85109d9226a85e8ed2d5890491132d40882106250c6d8fb2062943288b2563bc2fca31762de8f8cd0a541c208d556539))
(br 72
(k 8 21 0x4e8d514e2545689eaca13a3884b48382217a4c96513a2b46a94a27abe89e8b30ca254c692d1042ed231652462b46a93325e5789793d31a5945e97d27e1c56d065a7aaa88905da462464e85d18e24c1768588b2f42b42b45d3bc48d270d513269a920bb15e6a8710ba22caa8a4932294db0bd15a354ed017eb5a924ed6512647c5695525a634524db1496849788936a2947696d2d4328ad19638c6a81c97602226b420e31262d48931a47db50bd4cc9e98911a104e296d13b13b49c59d5316748c6b89192b16a878baa5a24e8f93d3b4354d68bd6146b4710650cf355490779530ea295d155539)
(br 68
(k 0 0 0x0)
(br 164
(k 8 32 0xcf05a8a9a4645c4d9da46d810725942d4d30b549c2685196612f20a22cba96717e569272ca638612042b48d12e2bc18624c2c8830e65a8fb28e22e6785a8c320a234978a719e598750b5044478d504235c4b84cc24c93856a1633c28cdb186b089725a46c28c612044798e28e578938638c2878518a719430c5aa564e84a8679a65e89d94324e33c8b851a46234a685d27232cbb093830c9951c4f8b30814cc2e84d5841855b161234ba89536212433cad1965349c9c90622d4cd099965274718cf21610e9391729a094228811a61545f84c97a1324a8c21769284d1234e42eccb584594b50622b4768d5634264498cf18625e6683346123c2f4cb27217418a7a04c93a3b46b93d19c6584e8be8a791e49cc7166264ba93929a4f42a8951a632ce48ed0ba308590c7354510750d319e5e88d12e42c5d8a328a31c7183527220991)
(br 176
(br 48
(k 8 34 0xa30af3548b94323620429e3552531c4993a13a13a99a0e32c3f82508324a4c8999a643c0fb51d2511731c598b4a1e1a434c51a5e1f66a8d29965289e90b0c72957509905702f56546c250c75d4a518d4dc29c24d7528c478494a53540e2276839763bd5d0bb1aa71a7231a4f4468d71de204a39172165d5550bd33c63ada31d6d1d423cef0bb25c26c6308a1342786508f29c35453ac61c4ab88b03bc9d2765d93729655cb18cf25e5186a95e1aa23c998c751c2e86391a32c16c990fe4e4aa8d317a27210e5d88b03a2342984c94e11a6b89b11e1d42685193a1aa23c6587513222cab84d16c3546d84d20d8d163205290bd107206128ef35a4bc5993d20a16617a53aea2ea61847a2e14a858e312e27495059897042174bd15417628cbd10231c878555341b6478b321e55421e5791b2646594d1026680842ed0b274458970fe3bc4d92525e29c22846cbb414678810e2174a68bd19626545)
(k 9 37 0x1a52f616a9f883b2620eb19d53620e6c099d32a0eac29330c746c2b4cb31a15a9285a94a2862d4878d328c2b44d0638cf1ae939431a643d6503996aaa8328aa1554a54b04d5d4ae84bd5d13a49442c8311a23c6b89319e9e84e9aa09d31c4c92e13a4f45391311625c4c8e309b28cb291b24645c4dc9e9ae24c679431a651caaa06107176288b39253545181fc471061862bcfb25e5282fd2f43c2b6529961760c3274af23c31c4a4bb50c14433c9935c36c6789921e13a9e94309e34cba85f9aa4686385d8ba6345295a15e174228d327a2ec4988d1341a614a5da5255c6397534a5742a89491a40c26aaa38841c9d13e4dc9791728e234aa90f11e1072758d19648cba8b55640ad196679171de35c188972163544685115e2cc5da524f54d0a52542ba34cab8a3294294c71b6114458531de2649789511e35c818af19e13446a720bb4a44108595a15a8288d0621d4269332fa5d4aa9851b624cae94d0cf2d4288af17629cac89508218626453a7a6681766a8fb10e33c8b9af25e46c4785dada55c9d13232c8294d3420e45385396a0c45984127aa28bd))
(k 6 24 0x16a1962fc590aa3bc6688f33a3544c8951662b441c4eb8226c4689f2d44984f9461544b89b11a594ec9751aa1343a8ed0594b44a899534216d48c31aa33ca68991daae8b68ad12a088968b55644b4a70ed554534d3)))))))))
(br 76
(br 105
(k 9 33 0xc6a225bc42d530a54cd3d2362924e4529da0da33caa93913e43c499232363b56114e1c4594939c622410f24ab8a7242caa93d29a08f25ebaa826042094906712a294aa9da1c43b95d2928d9251ae54c4192711e38d611492ba228858ed19424c858d711e9985b89b15e3685b91a091084cf10f29c6108b11e558778bf14e0c2b09331da754de86531a604228310e240830859aba3a80e248a163b49993711214630a5a155704488999270308da6790f59438c478af1f6d08eca5a167244aa93921e2f43103098633c750658c2768489561da38caa90b125634969662825d4a490228244829c81124d507104f8e22ac6d17a13eaa86046d4ac6b84b5712c220c1894a2052909117a2ac9e8b30d51245ba8a25607435232c5981128a534ba8950b2a08832c2408b0aaa252c681932244421c479550a6a8e46c969de2bc4f8b70b276894b1222222239ae22262250f02ca92224aa94525a5043b4511474a43f8768e649422476a561da4f8448771066780e8620ee9989e1362cc3b88312a1944484a0895043b883342634528950ca38d391613224cc7194515e504678250b24943989488141c5842ca720da2bc8959420e40a0601d25a2564ec4790f595910b20e621dc11026d48898d24446c2cc910ee32c5f98d08a254a0888a162096a25a2862bd291672fc2049321615e88857a3613e4a82246793d10642cb09863a84991e2523985f99612932c8994327220c2252708a2266789491e112838b0a1e2264a895a362168896e21623c6b9560b724e48c8d819a2220c948bf184188948a22ac9589f1654e49688929c06d224810a227c878948b2252b09112d4cd)
(br 102
(k 9 30 0x604948839030d73ec4dc751962544a50b26648c8d85184a96e4180d52930c21e35caf102234a18971062fd491291ae41c8daaab0813ab896e9688d9714e452433d712529581ae4e82506a1a43f88d14eb09710ea2c29c95610f10f30c6b985286a19270da29c4996f28e5948d92329e1741a96e1ae5589497e09d2dc6958496889272d089496a2c21b4a493e2dab08ab20a2745f8930ef1b4aa88b352114d092b25a574812921a45382506a4e4b895a0bf04a2b494ac26049694914e47c3105b8cb2d65d4ae95504a4bda93b27044a45690f13e6d4b28b50a20954d112684b48568b55245783127a4e459049ac206329c1d45fa520ea9e8c217e1c49e9172722ac3a91a4b44f8ad11225a288b510413ab893d6440965784196e2345a8bf1560c2254289ae16918435161196c882dd294e42244e93e093a52248452b426e32c8b89d30c9386595e2ac4b8b53224e533032c6b89b0d720cb715a8589716a2fc8f83a0c32754903a8ad1f640c811ae2dc5788d266644a988f1562fc128350ab4f4b29490c425e568a484d8a26b85b9060a24f8288d21d42b4451490c42b54d1396441843533c4f435c3188b14332d291290733bc93ac23ec81861afa1f6678a4a8e16e6d8b50b293d1a4ab1c10574a42e92616e4f451894a72382a68b554c4112b0d74dc42cab11f23c1d4cf17e12f35ca193a1963684e86d2b47150413326e559430571854d01a29c15aa684f2e25849192f2863985391e2668d8a1b8a352635570a74ac50c9301d6842fc9d12f0fe42c32db52864ad6d0bf5d4274b2afa0e229d5d040ac216e4783a9564dc2fc9d16a13a56a821862d45f8d709223e5589b99e9c811e2550f09b1d59110635c2086b91a3225382bd2b266186bda9250c8584190b32c35cbf0950ea42c5f8b221e32ca18bf18620d614f511)
(br 87
(k 9 29 0x17e4e85f9aa0c4594cb16630c35cb716116e2885391a28e4a96d30255412217e6446d0622cc3a8c33545ba724a44e458449c48a8e4e48797e5543a9330db2dc658cf1263881ccc310f13e4ac8f8e235cb891b2aa4e4ef06d0c24485d53932230c389251665542c8310a22080dab092f1ae928bf2565d4aa93909e40c6588d0621d4448912b435c338922c25b4c09652be0c42486d27a30c5b849b22164bd05e8c25b4778b71120c4568495342fc3085fa4e22e2443f97a19e2c8ed186254448cb15aa4816e27571196388bf206684c0891a4e9685f8cb0ee196b89392d429c24e5c5492449e8489262c2768b311b2545f92d25219e388b70712b4044b51124d84986a9c655c8395f1f61d44485e83895a678cb1862dc9e8234d51f640c2dd270ea27c9588927a0a26784b93d2ae51d2f16616e6185f95a11a8293a0cb1b436ccf3829989e897907274658e32aa354528ad0420c4208921862fc594719aa4bc8b8e71ae32c354cf1365b457cad0ad24d750cb1862fc1449b4b42f42f46126e2cc5f8ab1c6244ef12719e2daaf82095a32c4d8b72d5410ab25e54c9184f26646c9c85f9ce254958b30e622c368b513e24c4d8b70bf13944c919072f47d89590f1f646c9184f0ba2549c93314e33cb28971562945a9861866d8769960b61b4468b50ba568750cf16636c658ab35d11)
(k 9 33 0x2050b1222d6979611f64e48995520e35c4dc6ba861ae2f52712f13e38c769552cc4d8a50074b70d4a9a2e82e92e948bf2062749380912a094ba9a12e214d42c7797134228cc692f17e0b233c4094726618c4b9811864e89b24ea4840aaa122968b88825149c82e8958a25541027049c8b26589391628c5d4891750841b54904a2724885141d02d2249cb4205197e5241d2fa224a293a1021881294905919e4e99112650c718289121ce3187310b20e25ccb12728d6d02d11f11232c5f88726e51c5684a174a99451040a2659360ca778158cf252112b283f90b32c102e096e2520c82da2c9394a44f073684194409460812249708940c2049d11f41c42c9b30d4110b2862fc7792924e5c44d8b73b42524f84f82e94d38c4996d2aaa59b5342634229172065681cc5d24e6348190613e51c93aca06a2b49d1555d4174ef2049c84fb221a433c4e8ed1944a8b684a10487ac2149094a0814493ada20c892f44e45f82dcbd3bcad94718629a6789bb522c2c689b216244be85d49b97e11e658cf0ab49cc294d186a48a492e1c14e5b534219e928aab4a5041fc4e81fccb17e30c0748da16a49530c3196b080e96e1224d808a3e25d6544424e24c979431224090f256554a292d2722f47057104a05d595910bd3bc4e49b0ed25285894b1a2ca4e894986c496a17e17a6791a11a35c4890b24e33c71))))
(br 64
(br 102
(br 86
(k 9 32 0x4cc4b4ae9412461c4a388727543077a8623c3b8ea534c324e0ef1fcb30c318e4d89591311b39c9994d2ac4b4274e72dc27c54c8383988b3bca49212361433bc4f8950fe4b4a30ee6191216a658444c30c32265184f9661ce658a89561cea386596e1de8d9260ef484a68aea622fcb08d729232d0f12d0ab47c8d83b08a2fc4586310730c6589b40c0fe5b92714d4ccfb03f9962dc9f87327c2991b23e43c5fa8622212c9b16620c228ab0d616e46c9317f45c5846391b1dc9683b9de1162ad530bf49c50c4991f24e5189693327422e2acc70bf35c4991b2a620c22a061965a8639f621e45c3bc968bf4dc5589d23617e8187798e1267d9868585190314123c2782b0a60d6ab93b16d39c44d0f0933ec5b8a6a161295344e9212066052d0a34ac4448597e04789b1b55124e43c8997d12b45ca68a69414cc0b6899de24e3bcb51952dc40d7506d2ea5f85fa1629296842cbf0bf40d5f4bc2a2959170aeafa909291294b41fcfb41ccf)
(k 9 26 0x34c5f92a2248920cb720a4ec4394626c43c9319612c3a85f9810c64fcc308d2aa18c9f89718e6b88d89517e1d4e70d709342cab0d709743d470894a4e716e4a49588b12e544558391261dca38bd86113624c8311231c25d4f00a21ed499e05528c4d84b0ee1c4888ba05b9174a41c91a4f818c8d1ce35caa85fa5212c4f8679560f4618cb0ea838498499861b477839c6b92a3f85198e27c2e92919e41c449472aa9982112b1570d733c3a99d1b617e41859a361ae55887a221869594651c17e57c4f49b166879812a21575844c50b35c47d9d1574a435c35d5729e51cd688d30a5f4ac95162427e6b90f30a2c28295d6bc0b52d2dc1861d5112561c86b885ac24442dd2b18651d4108309a0a32cc5fa224f93a15633c4f8cb2661d427cb307f30c4591e04199e5fca325614649829a5193733a51c368c7124a49a12425444592f126254890224443f85988917e1c841a36112658a38d30fe224aa91e179534448973424c42e96143cb5))
(br 99
(br 86
(k 8 22 0x1c47683ec8d90e136898ef17e15d1362ac5f8fe9087da0a1ae414878ef29c30c4d9462344f04922d812c2444b6864d7550458d291754845047529a6a44a55504485d58d2d07525a8785589f2d4092a18d521619c978bf3b4136bc8890da22c4f836a2613e5a8b694e1168284591a1c67687197eb789789789a1369081907a2fc768b18fe2dc6b833d412255d1cc1750ea6045a92d5e44922e2fc2e9c90ae91b27e60499a4276911342415a5055aba0bf5e53128228c8990503511a2c9222864e833d2110622e21c4891144c26cd525e35c35cb30d542c5584d8a512235ca30b09aa828718e72822528990721e42c2ccd72fc4bc4ed754b52714111314635a3a9051b46b95529a5e4584d09431616d4a6a4a17e50c82a6219e29c71a422d4294a084796a4c449ca313e26ced09390b2ac50d251aa33c438af98626c518829ae4b49d14317e4848d10b24503)
(k 9 38 0x484494614f4e49052b223ca1ac22be888bca4a49c69aba1dc1d49b08f28c9689d0b2528479ce1466794d1ae06d93a35ca709e53c398cb11e33c329aa1aa4189310e11e21e518d519e24c438d72cc2cc35cdb10ea28a186122647c778650eeba89686208591729c29859226358a31ce3546794529221c294db20a2aaa094d24428c1aa5988e41ca389122221c3b8aa1b645cb093d25251c768e31de4448788720e0b61cc878cb0ee45c778e32062ccb182912e1aa5389b13a122838879465289389d39c4986b8a3154bf0a710651c6b94f17e3680926194a51c7102fca52446b95624212710736c1c82b10e43c4b93a17cb78572221cc338ab28e24c7197e24428c488392521350b0ea29c328c30d51fc29c8f19634c4d93e1a651cb70d883d2ea23c8d8e21811065ba8e29c0b727d21494658d509a27a4946d0ca1d416ea389f242aa90f1ae534890ba111244141226359672863ec8f93124222c59ac621caa9810ee4a4731060e64f853a4e2aa1265b89f2b20a48792e1b644c839a124246c9786b0ce23c498a5156448aa89f40c28645cb7a26194778d32161ac3f8ed14a13c0e50f1224449791b0571741fcbf0ee24c3382f94e40d4713a5a806c878d71461061c45396f27c28d811470ac134a78c24e84e92e2dc27449521224279550308ce27d7506123c2cc310e61748d))
(br 107
(k 6 27 0xc32556b11223c6d86321e3bc7d8e728c33c550c21a64985192222c4953d19651c7690b0ad29c1e89728a4a4558b7)
(br 105
(k 9 37 0x2cc5b94e38c8388f0deac2354a0933186484124ed11228c3885f8ef1862dc4f5075d44dc1ccef24e5745989ea1e41c5d4b70ea8882250b1da38c9990732c18690a522aa484ba92f20e382c0a5a52893147051cb742ca504f50b16e4844a8b338a4cc9694a5244da1e14e8883588725e4782912a49ca526636c9587312e3bca48cb2ea7683b44594a2c8aaa5214a7189312114135432912166a68878ba16e468234bf14e32c4b1060bf38c538cb0ea18c2e9071da534a48932446113e10716e2252b2ac2624886214ea28cf0da15411e4f898a5658c8795508a1644a81ccb70b719e4f8ba2aa5180d41ac47aea1fc49d4d12f24caaa22137445590832dcd0827a8a2962c8e325a2aa16541049af29087199609f19e5b8e625414e4184b1c60841e8921c84b52f2aa28e838a529a2cc13ca31961652908f21e2cc3592b096164c989123620c42c518ab1c646c34a4e1cc659da0a715641c4aca31243f88f21e4848914720e32c4492b40cb5)
(k 9 30 0x41ccb08733c19c3545f88599e4eca695a1944b86320e6188f8249865281fc658924a843a8626c468768cf1b62945592204913a6796617e9384f8cf1262ac488db10e18c47897196554838aa1c61ce568948a32dc3bd172be1164389393e0e328c970a341c1061a8438b30fe18c19c8b49c88877096244499b60ef2b4519071ce2443f90f1cc3b5030a30a35fc2783397e1de2b894a2e2168d83194d40c4955300d449a9656929106438928ee36c1fcfb0a58952ea504ad146154e705184e8ce7791b0ee0fe7d8439ce4cc8ba221ce2fc970770ce2fc57d3f0e71cc444971060ee8b85689e1ce458a29de27c534a32dc46c116399de2524ba0e1da087444a690b3164b51f26219cbe8a313115147c968b74dc5348914b274a2852ce746cb08a1a660ef1cd0712b23e5b42595f22e584a29072423b49992e879860fe29c222a595a2dc4185ba5609652ce30831dc58c3ba660fe2fca30e729620cfb08ba168184bc919da2be959031562dc99a0e085a3658490aa22dd0f32c8792630c4187d92e2cc52cbf1561acc988b0b705999654c459310cb2dd0f0ad4fd6f0fb55c8f93b04b96e7184ba2e0b6a7e5691739c16e899b611352d07107252274328672de224598db4cc07a5689723c38c38c4f13e51c458bf25e444438899b61568390f49c25a57cad1168184a48310e29cb390f1272fc5988f02b2b4358b728c07f4dca98b31f622635a1e4b4929290fb6344f91723e39c4593b1c636c818671cc29ca8856a9a11158d7916f6342286592b5944449d11143c524888ba1630ba5454d4a4274534893425142e92949412e2e8568734a43190321e4fc88a621035fc8f42c39c28ca595a1469388fa5624eb588b0a314e56c9d92b11639c61a0e0e728c274675fc42d3f0ad51c51cb708325c2b48f3bccf2d435461)))))
(br 72
(br 90
(k 9 27 0x7f24c2f2638678ab3b44449b11616444d6b28e48c2e87792614359cbb0cf2fc156679c617907a494690844a95a156b28998ab34c1f66393e0a734ca50cf3325e81c89f4444459d09b2fd790fe40c44ced2da044aa92d28a4e444427640c87af2b391723652c25ce71da4e4ba8ad5c434ca590327213c5389d17e1fc5e4730d626c544a54bc2944ea820bf27c950929712aa9d9390c75042955315a5f427c5049c90e4952f22e2fa28863236c8844c4454d494b38a522e4dc4a8bf28a5b4aa856a5a4e4c89416a413e51c33c6b1447185508b1744a94b1cea484e4a52241da6789f0422ec258650cf144278872ac514a091718e1a685885a063ec8f8449ce16634d4b0d32fc34ccf0ed19e838b89172462dea09762a28897a4784bc3f84e4bd1a6a886994e2745d8baaca3b48f09f25423c8305e91e3b8ab12636c34a6246c4593720e4ec9189529644c5e9ce11139c8992d24a45c9593b2b63984391e1ce1a87714e43c818a50c734c294e30438fe6d88892f20e1a46995623641c38c8395657c9590321e48c9d9174cc48c3f8ab3ec2ec9793722e14a2225e88725c2f488a1e106bf8fb12f29c7189508736c2fe528ad40c2229795685841cdb0c643c8b93710b2f4498e333ccb)
(br 94
(k 9 29 0x19e0ed04498876b6a5244494727a4acbe8d50a324c818b317e3ec40ccf2bc398cb0d542ca28878cb1133ec1cc6114a0d723c679da1aa32c5310b4441da479de10e3ec82a362263bcab0cb39c2ac8d8d541c222b79252861744455304a262a289315e2953d03b9ce3bc0ecab12640c6a86a9962a6679465d89990b19e3ec8f88308b23c41c8292f17e4f8af15614a24c2fc3b92f23e6d50b06133c478859f651845a8e1462bc9989317647c1c9310a3184d510b0ef1063eca320e2faa48cf11e88832c5f888a7a2244dd1320635c23d1f09b3550b1b5112978830cb39c26c779560d51764fa8e23e578a614714cad13119619e568bb07a1962b4870a22ac458c8a0e20c25c459270da20ca31892e25a4b281120e0d6a088215a2829791227aa29da638359310fe2244f84f91e35ca184f97605d27cfb0d524c14630a5e2cc184a50c71ae26c4789f2663eccb0611ae91867893184978af2a20ec438571361d4a18ef0425189f2263ec598a509a1cc5d88f4442bc4991b0616d4a2a0e0448bb236478d50ce21e51a162982ec532ac32c9188316626c8191306b33c1750f0cf53427c8906b2bc49cab08b28c28c413b4d3)
(br 86
(k 8 21 0x898899c61ac368770e2679231163bc3bc8989b0c62cc38d1b1ae7388f2bc7d85784399e6587794a1a41c46b9133541ac9d2621cced0ee2fc234a70a329418ce309d39c2947392a19628cfb09317e4584e88b1de29c528cf11a8287691e5d87184597e33c7d8a70da2cc6595611128c0f4528d521626c9884714620c21cab3b451d131473ec20c5591625e8b838c9d9da6785597e12f2725294e0719da42ca693129249493aea0ec538bf22e44c8d08b414c7)
(br 82
(k 9 30 0xc23f8ab0ca1a4419431de42c3997e1da24e7186594e21636cbf20e1fc4983188735449cab34c34c8b2fc938e70ea50c468d302227c778db0ba0741b69895120a46cc69410d54e49e92a3ec3b59116627a419a9032c77184738ef1da1a42e88311a2c88b8859965386a91622636c51a0e12729c738ef54c47c838fb2acbb08f94e1aa8386a93e52c979050d52ac738739464f4ba9251de23c890858db10e25c4f8ef0b228c4990726e35429cbf34ca391f1393b4448ce02690e4148389709e5f8770bf2765187f07e39c8b89f0c61d444842ccb08b97e21c9c92511228c9e8989b65446107f20c2aa30a0e1aaa997620e7d85d9563884446a8a32ec8287510e4cc318ab0ce1fc4f8ed14e224478b3274444388a30b212532c818d514615c9c8e720e36c998af0871790d31b6478b31465f9c634a3a8518af3b46101c51f1da42c829330c61d45788d0bf3bc4cc771849306a8838ee21c2cd4f1844f8db27411e1e9121669685195619642cfb01c4d28e71b641c4e97e2243183a92728c494971de234611f610b32c5f87a4140e2308ba4b43bc859665d84e41b11e32d9109c9661b6478ab19634c469160cb4f45d94708f40c7189e93734c32d552362fc2ad0727225e4489ea4e5c42363f88fa4e6d89891a262828ef29cc7)
(k 9 31 0xed34c6d90507f51c4b8d721622414ce309b28c03f4b4c69492724ec18c5391b27628ccb1c610ea3ace0344b49f16b20e6144f87a444184538d728628c29d0736c4b4bf06144c0e221c4d89f4b54d14141429d450db1ae5583f87722640ca288308e26c478d321e18c518970712fc658a65d829cd30c635ca69431061764d8e320632c4b8d208722e41c5195e42c348388469b60e249847a760ee71849a0e2be1d84aa2e0593548590e07e31823d113bcbb0870c692808e5f8e30ee29c4386314c3f92f1ae4f86d8ce1465986a9110db19c478bf1261fc354712ae4bc2ec92a06222599b131227ccf02a8930425187112a644d889f3120d4479ce2e20d50e26d8939c644c8588724645cbb1ce40c678b32ac1b614e5186aa0e2628889f09f23c254590711ac1c5130d52a24385050751414c38a365d92f16610e338893b417e8d84721e45c0e25da1638c7792514f33c0fc8d0d541c2ece71da12714c3a88d13655836cab2241aa4493e1aa0d63194e0563f8468ce11a5982fd0b0fe26c1a8b315e29c27c238e71663a91e0bb354578578ea18c3f8859da1aa5586a94e3bc5987a0c22862fc9b94925e42c525913541c4af236494988b315629d0331c9d0414a721e12a6b8ab02f2342fa27cd510eb387120e13e6393d2ec498db1ce2bc29ccf0db2cc6584f9a67d85f827cc731c6d90513615c3b87f0bb0fc4389529644cd51ce176318a293d1de27a36d9b0a218c43a0e15617e46c8586aa762543182c8a24142b91310e5d8ed206da83546b97692836c419760cc9e87f0ae52c319052ae21c2899e1250f48891e13d23c3b8ea4e83548f0d621c4683f17e24cba93d2065383a8ce0ea0941884128c21c5d0a32cc2acd329a1b62acaf07532c8b)))))
(br 144
(k 9 37 0x15f1b64bc6c43d2dca38570fe0fe5749793e23c418652062ac958ae9ae27a6795705db628d84f8db2bc124a30a33b4544ac94a3628293a1271445592314a3b4951a632c36875020d4514e28a5b85b9a65e89f16d2545788d30a4f4968a3174aa8698604d3186174818a32de1944b8cb4aca28d70d731c678e30ed18e4784aca52341849513eba8348aa2d42bc26c514b72d45284908d4f4234590a197aae82353d2b238c2c8ba0925189e91e0bb2341084691e28c4193a11e4f85284796a9680d2be89b2d42888d23e4b4ae93d0c21248285d11e2a841d7d11a20ccc9a92364142dd4525a29427c8f3220bb564a309d2ba51d3d1a61747118d09f2f47549404eb6243cb708d0da22c638c32bc438e21641c48f08d20c6b87507124c5383884115e15e1693d13a0c41c8cf11629c968c30425188393d13a2482093e13a1d48d92a32c5a99a20614a5744f14333413cd71ad27457d2b1555f4538a189496e2ac49a0e3bc679270fb2345e8574bb18e33d6d0cd41416e3697f2665ec5295e0cb50c718b724e3bd6b0ef21e40c6b9071c60ba618cf17a2ac5297d11a0ba2a89d5440c738d5521e35c819530973ec768a517a33c4ecef24e23425266aa226e5581c469275570fb16d2bd2f024aba3b4468932464ac99824aa2ba82a89d49432c6182d0e62a21d8c71da03421c4915548c50c311562865288d13a518aa96a0cb3ec5b92316a49cbf96b2263bc8b8bb0a897633c8f88d126094518638aa2745aa0e15540c17694ada41ccc9b50da4cc47d7513a196768b550c54c8b97f1465f49192715633c5d48d0cf19630ca58bb13a574b71267186382e82eaea5b8a515633d855044a4718bb05d146638cb0bb33c1b4b71562945a89d4b4ad)
(br 78
(k 8 27 0x1160c24397620c8794b2b24bc2ed130da15c4a8690fe6a89f14a282558af0d6282518ad13d02ecb7504db21e5144f52d14118e6a88399e17619843cbb2ae4a850cbb15e5649694511ace8b686795e9785ba0a18e362468d885a518978d51da56857a3649411a51894852a266148d8949766d85f136b2832a4a20c6b8ad1463b4c71652bc87857a961464bd2d0a095e8286a92a18660c4a92b2da3b48284ecbb28c57ab225e4a451aa20ae2ad455c471038863aca5649e90f2dcbc8a320e5441c91b2924a44389f33410e494bb18e254668af6840c721c3f8a723644ca58a324a234d535a564528ad19ac08b5)
(br 160
(br 56
(k 8 32 0x18e21c4b95a754de8511249697d08d51c5b9592461345d8af1b61743288f12634c4d82512b16e2561fc6a94705a2383395e2ea2e8290621aa0c2638e32522bc9997618e0925d88f0623284395a07698e0b4670af2b48d15d1d430c8329431c6a8da25e11a5b8210a20942485d09a1d4328e718632cb281695a6682bcb68da15a6687a08731cda95d2ca6543b8570ca23c678ed05a234698a327c0a52b4c720a38c6d8ef19e2dc658248d622c4b89f103254578d304a35c1e88f2ac05b93e6387315622c3a92d2465ec9994b25e25427c3a94612c4995a1aaa893d0c724e4ac9492322636c558b73aa4b4369da0c331c4a99a26c478d30a22a945)
(k 9 37 0x7f38c979452462bc8184b05a1cc948c71ce33c43a7255419d072d4254459561961083381a13911c4d0ea1c61a45595515e1281cc9587a1074e4672062ec329262342acd50bd1744f8338ab86397519c999d52060948fe338cb0baa72638ef34c1645b2944184a45d25c594bb0c75342949b05d96ea282da5a12b5d4a31392ea328698b70ca2eca694525414a1daba96e6a8578578a50d20144986b1460a46b8bb0a25b91a1052ed5d0cb1aa4dc7195d25a0f463ada30831c8315e12c518da0338ca248750c435416a839551f64cc7382dc5136cac93d2fa414bb19e0672ecc706235c3a89713e14c4685d1462a831c234832dc1e93725e4ac6b8111861946586396a25c4f8210621d4cd15a2520b43186918632c1241644182a8ce1441e8d31b524c269450c32546682c8b3a4665a725a86689331c2d41cc5591f534168338d20f4308c70924a4578cb09a5d87512917416e468ab20e4b8b882bc3692e5b8952da0925a85a82dcce87a35ca3892a888d0ea5e82525b8c3196668671561549f0b714612e2ac8f8251ae1844a9452f4234bb062574aa8553541d4779272522dc5d8574bb26e1fc1c89716e38c550493b412a2a86d09a1cc2496a1c61b42d49513e35c948d20924685d97a0aa176519aa2a22da9499a12e2262e8a314342c51d8f1de02eaaa33c8b8da0e4da99517a674c28cd2dc16e669075f449c8faba2345d4ed0ed0a347c1b4a3a5245c668920cd1c641c738cf5ad2d0ed05d32c21d0317a33ca38b74bc5a8769566395a2083987f1aa25248c9791f03e49c9690b16a338cf0ca2f431c309450b63549b03d2ac2a85a89c9565d89705d28c4f4d70a3234154468621d4368cd13e2b48f))
(k 9 32 0x3d1c65b44f8af2ca12a38c6d87196e26c4f9555c44b8d30bb1945c5590a34f42ecab0cf4a432c491da23ca282725e85e9a6534a493d0bd4dc5349713921ea98a6a8a11b4e4aaaea16e2bca31b638c47871544618ed0d230829a5e85ea52514618652b236c4f8ab0ea28c66aa2108564b8a72084328e30d225c4792d28a4a44f83d1711547686217a524658a32aa41d810948d32dccc9a12f26044797504a27c9c8a3206574aa94925a6441889b156154569aa2d407317641c6b90319e4ad4514e0b51249985d11eba86104da8a6a85a9962ea2ad2713e2bc8f82dd1f09b15634d4d1ce60c9d96d1b62ace310e29c659552d432c5503d156678578ea1672da29a338730ca23cb51c636c189552ba1d4bb20a16e2e8698c212a6aa720d31452ecbd23429a5b93720a1d43285d19e4cccd0bb19a0843a8650ba32ca283d0aa41d3d01292b1b633c1694532a5f4aa8a719a5a89c97635c418610ea6744f88f0921746aa520aa38aa2288578c349428e1b46696d2aa45c9db9238c5bd291255f41e828c438c305a368cb11e26c55a72514ac8db1265947686131c21e18d3915e7046a89c80ce5b90b2663bd5134c4e5a517143c6b55d0af32c3b5990674b454428c2538a654d68d536a5f4ae9052ec545031392f4595a90d349404aae8af2aa5d4c70a71c630c8f8bb6842ea578e71de1dc5d8b7164bc8c2272188249394f42a22ec5d53d15140c194c71b52bcaa83d2fa124e28d5184d482ea4a4b4bc95906210851d75107594aeb022d4635b115a644a5))))))))))
(br 84
(br 144
(br 106
(br 118
(k 9 38 0x87a7614e30a3888799f5141ccd715d4b423cdb3020daac8a515628c0da4396625c2be1b449953146ae92a1268c84388f5e435c34c75a1e2b5610879a60bec18e313e0e4ab8ab14636c59ad61b64589586d91e03d13b4ac6d24c8b8e71ae0da538574612545188b0ae0e2529061ae23649d9f30a3f8439610fe22ca7a6e26e0a2bc81b0e64ac8d0a52d64dd7d2dc3c860cb9a86234ad947584718b32ce39d3b1ae27c9b84189515c3f9273164ccaf93f09f1ce35cae83913a1e4349032a6734e09795145e4aea361375752b1c168415d4ed0f0954dc9696b56446c3f88d29c1ee4ea52464276bf8e320636c558951ee6545187f13e49c6bb0a2564dcb0afa5d82c62b42b4f725e9d8a3a5a3ac4bcd724e1662368f9451ae22d2b0e31a69b88b93e0e2184a52dc3caea16e35c4f8bb2bc654be95925628e7b9452a628c9389f11a1ee4ac93a7655cba92f0daa488790213b5d4b98f72fa2763ac5392b23e54d3712b24c9f9330a39ee96859ace23e5b86324e28e8d8398f739c15a25643aba4b4738a723635c4fa1e11e4ec40d7d21e14e958bea8a47c43dad15d21eac821cb30e22c88789b4b4a384395f35d2f0b312a558c183993b3ac538ae9062868d89da5a2ac818538b72cc23d0f27e55d171852364ac568f714e14e46a526384988d13e3dcbe99315a2ac298a325a5ac45c7b9271ce35c8f14e2bc979572ea20523)
(br 148
(k 9 22 0x27c9f3dcb72b4558b098e1266b8a30b721c8f8590c71e40fc6512322e44c718e723e32a8397607e2b4698a518e694da9ad32a1959f17951d2d08fa5a44cb30568d32c6968710b266cbf91b28e35c2289b12e1e43f8da07a22d2b11a14323641c9196b16b624d7af22f2ab95f0cb10411a20c6daf276435d912dc2f2d7b1a2c65fce08bba0e2acb5b0a07393a41d851c63882758513e48c898e34ac2f24687909a20e38ab217638cd309796e41c3f8e71ae1ae7599b17925c5589b08a36a8a17629c348eb02f88b09e29d832562bc9309d2cc2b48d12b09663851d5f24649d6708314623c4d8b309a32c3888b56424c3dc8d34c29cdb03897631c4991b12e6944e88d0c22cca50a72561fc5789f1072b4274d707334c5184b9b611a5986591311a4184194a5b84698d25a1141e87324e26cec8cb0a7564b084d0b719652c269067182ed1b2264acb38e325a52c4b99511f34c2dd6114536c828a52d60e32b57b24ec8817c2982394e35c9b88f09f3ac5996e26c228daaa81ae53b222b4bd)
(br 78
(k 8 24 0x2b5050829265d85693e35c418870e722c5288d24e1966d873966024c691844688b13e5d899996918ac827cbb48c929711ab32c254568834eca5b120961052fa3b8c21ae408a511a06a418ab0fe0f72ec8f8e31062985d93e1ae6d8299361c836d3b0c7414be93324a5848388b54c35c87a5e1762dc4d89545c48c2dcad16638c4d84d15e23447c478478db1a41dc8d2665d8439060fe414c70db27c47c6d8e328e26c578831b4a709d9961966d88315651481a1e36c5288d15627c659032ec3dc8b1ae44c3dd0714e28632c6ba4a25e36d1b0b715a2ac9384f99620c879c61964bcb30f70932ed5b25a17691846a6616e1967b94714e35c6391b14354c939075552b073a665548b88323e1a44690f1ae1cc5288b9660e2558568a71ae2ccb709b1b6a384d8a748c2bc919550cb45c9b91f1ce43ca98b328e26c4185b956718658e322d57)
(k 9 25 0xae8ad0d232a51d2f0e315d3ac95887a5e46c5ecb317a286658a795f34d7109793723eae8e30568b282b820db4c52d059262515d914f23e4bcb5b2226ec282f54329e2ba8292d48c0f75c53112323e828af14521c2c98525aad88f94532a1769685da0a18c438a530a8c933045ce324e1ae8f88311f43c5296e28e28ab08d320e6044148785b9c634c739070e2ae8ad2aa5f45c4651610ca5c48d161294bb0bb14ead89391717644c818e720e36caf92f1ae658969752bc1045acb0ae2082d0835052204bd0b31552ed33137286524c48b311a53c9d9a12e2286524469a116b5c51724a17d48c6d9711231b625c40a2ea28b8a3e0bb0fc8f89710221c46ab24bc29c24ed89ee53cad9c128a6b4c09a10f75c4c49b52b24648788ba3e5e829d5515a2bcc49711714b42b4e30bb34c36d750bb4ec45d1f0bb35c514aa9ce49497a8e26b1a25e20c3f8e70a713b1065b8720724ec35c6314c51caf12f32c568a38cb56c081194c71ce554468a55c410235d954bc4a8e731c4194715a554d097d4cc1025ba4621c34c35d332cc144072288631ee4cc9291a294bb040a7611a289c60ee0da149560a216e2984a10215a31c4d12a2ec450aa8212ec12c8141411a7b95b126564838d715e45816e254578b31a6614be8e321e2ecaaac26359504a095246554b71ce164998af2623692d28a03d2ec43c8141451c638652b638c5998510e2ec5289557423ea286da5ed083dc8f9134eca78af2c20caae9031a655443c6d05da628288f9ae28e9785b91b2b44bcb30f704a9eeae96117636c8994b28a46c8195532c4bd5b13b2957118579))))
(br 118
(br 86
(k 8 26 0x10654cba8af0696848b88b12a624938892dcb885848197d55c9598d1a64a48d12b0fc4f8bca0a5b49988129216d4a4a493322613c9595d13657c2ea4fa8e1ae5e8a49d628c08d45c5fabe5cc20d473162bc99949042464bb0ae8e327cbb9a12e21ccc296d28a698a491717a828a295312a1e44488b2e25243985f861234518814ed4303ac9d9a119b514c2a866392b17a57427cb711b35c515890a3a2e44d2912b34c6302048d2963ac309271ee4ac4da8613e6995314e40c27cd71612bc21cb30e32d5231ae23c4389f276a18b72d6614be9052ea5145794911a16e759031de44c4e8e31022cc2dcb524c1122564148127c59875a2e1044d84695e4ec5a85397a0269024f8122fe438699260e65b86989b08793e6388b91a2ea5b9a116a0bd20a7597e16e21cb30631ae498d21ee1ee95895a0623c2c231c4688128aa188f28e879170eb47c57b12236948638b73bd2f)
(br 91
(k 8 28 0x12e24c5f8bd5844e8a75c4ac92f12f0fac48ac89339c528b091a2d435c41a562c21491b46cd303a44cc184f17a17a228ab16a11e528478d628a31aa78ab2525f49e91a11a51834c87a364b82902924d61256108478bf10629c9f0ac845584634090525086b8a10344a8890b20ba9452348783507a114528d716a2740d43994e11a35d2f17a2fc1cc415840885901a254448a217518e1a89f55c3dc71871a3614225c3e88911e6d84152b5d446ceb0c709e49c899ce22e4a4a293e1768785854335e4a4d70d71374ac8b93b3063bc27cdb4bc2e258489a8615627b8a0a3842ae8bb30225eac8c4a8a2ba54d71137256be8bb92f4b44bd051051c62ec9f16128a9481848f0d620c50d2920a528a98a9a529e9a613e1a68797e12a35ca384f9c62fc8990f55c71)
(k 9 34 0x28e6385ea3615c3535c4e9b621c9391f20629436c8d10327c5088b0b239c6bc4a8e23bc46cb521e3ac898739c623659826c6b86b23e40db72762c235c2b88d46c4584990610e598419b66985e9560d711a285612bc40c5850f0fe47ca38e72fc12621c5148d17ab09761612f411c9f55c4f443c4bcbf1ae36c252968ab11a20cc7176b084989f2e213eac8ab5d446c4bd612f42fc2cc34d0f17eb09c5156918baa0a518234ac8bd1c646c5593d5d52b0479611024a4584d7342978aeb5216441838a5625a5d873ae2195286ae9a12e24a51b1612ac5749792717663496959252a38978bb2e251c9495913e8b8b091a26ebe84ea0a16125e2364689523c4bcb517a52c82adace8a98948e204f97ea185fa5e16a6d85f8fa2545988d584574bd1c65642ed0515625a574b892931c0853d0bd24609ea286b83892f4a448cbf5b44a5130a349c8f851a5a08bac21c51b23e49caf94717e9e81a4d72842be4f5611423ac4f92d24e48c8f94e11b0c74bc5d85920a2f4b688d2b2a18a1a8a2ac8188da3e17a1c4a114349c48d13087a369e9a613625e6d9131662ac9e9470a146d5723d89)))
(br 130
(k 8 26 0x5b9c629d45081554b68871c9524a995a27c598cd14a144349590478b731a5f4ba8ad292448b310f2fd250a28ab1ee698bf1c4234c70892662ac3489f09f15a719960a751c7193314632c228ac9ce47cb69a93026448d9a115a1a41c5316d41ee17d4bcad1455d47189f2dcac8692a64cc738db15628d7901164fa4a5f94928a554918fb1364bc5592b0ac9ad38a294a295555c929960fb27c5989311a13e658ca10f1023dccb60c36c6589f3344ad1b09293e2aa5f92f4cc2dc9794e0da5693a16e2fc668c729639c4692f12b47ca988f2621425388fa3656ca28ad62428a3084e91e17a2b8650d215a3dcbc8a5156a9852b120d2658109460d4738512ec0815540f4ad2dc668bd0738e2658c4ada16ed08468bd14a1a8b8b0a604165790fb0a55dc3284533639c1a96b2a6ac85f8ad28c514bb4a417a4bc2562ec8d36a5f4ae895a5e5b91b0ab1a42f55308128c565754940854912532c7396d28a55439)
(k 9 32 0xd25f49785557d32a2747114a235292ea43c228518351762fc2c24e96e41c8b88909393e28c0b76b49f16111431d2f08f34c50cbb10716e4aca505da5a518e20388a11a4a3ac2674718cd16e0686b86a3128d813a3887d26646c11e639ae26c498b315e29c7185b97633423c2281531a1089992f2da38c5d946b0aa62ae34c91933116744cd8a725633471b62022aa60b454c52976b0859256554d8a7a5152909f14e0a414a114b893e4bc711293dc7195d28a4f4ba9962661765b4308a313d296564ce9551c41a92f28a949755f45848d36c08a0692dc7791f12941c43893554a993b1574b45f56d28e5ac9785d8d72a68d9310bb4f4518a293d624308890419595543296d0da2d4274d71475f435c4d3026a42fd4526228ac490f27a334810b55d47111a73835c10a8e1b45d883b1a58c2280d11a28d610a739c36c694f49192b07a43c4f99d2ba2c2b886b8b725297826b6a1a951cbe8f726641ca1b422525d4cb0cb06d11a184839750d48f92b13e43cd095d5b45855928a224bd12912f32c5d8ef1473ac4a45f9ee1d6bb8beb120d22f4c723e35ab88e31292aa1348d02d274ad07b8bb23e524a59312ee9d94520e46c658a72a61846b8e331a4f525))))
(br 152
(br 106
(br 148
(k 8 20 0x594414f71265da7e2f4a28a296751c4fc63a5e17a658b31454bcb58af2ceb898135a654b095a1ee8b88592f2d648ca28b716645cd701c4b5ae248c9d96732a2cc538e651d2b0b5aca4948b09593f27697a9624a5848b93329655c6590611632c8b89b28e294498d32a62ec2ed6b06d2cc8daaa08313a0f724e4f8931fcc70620e665820cc7196308bb07113a4785986317613e398971064acb703d0da3284789b15e1346591610647c959ad156104478932f42ec4189f08a194ea94a6d824c2f4498c21065b8469664144d8da0444583128c36d4d)
(br 178
(br 99
(k 9 26 0x24ca311e8595523249c23cbb0ca2162f87b9d61469995320a1ee7d8408772725b87d9b60ee14a4a88d12e2743684b9221fc24c8117a8f87b8e71d63ed470cb11e12c32c570c638842d3b2a65ac5e88109649c8d8eb1b62bc9994709f9268291f11a3ed2b0510c62f4d712b0498f713a9da3e4183984791a16e658529761228284180920432d2f08d1766b8bd45c6108289fa8a3dd0b10b51c42d5324a09124c658bd4ec42ceb12b3ec5d88313b27c4bc7ba2e1ee4e81844d87a28c469192e201213b20c958fb5d4c886717523420c7f13451d0508317a9c8309262ec23c3292207aaa84984a1060da468822743ec7593e6d8348bd0651444084d13abe86d86b9264a94e1b64943ac23d0f12e2a6498772d69787bb2225e8f84f9ce2545584996e16e3f8558e72ec43c8593a2163dd830cb16e2563dd0f24a23c42d490d33ec495534142dc8d85ba16ba841481106534738b712a12a47cf72d62ec60c9d0832ac5f01b4912046b85f13e1cc558b712a20ca30a30db274268915f453)
(k 9 28 0x7325e07306d29c458a33dc73828cf720cb70b735c1e8758ca2941167b93a2444bc7126626c1ee4ac8d90616e6b9165d4b88348c24e41d63496e0d2188468825542345f1ee538858bd28c1065394d27c28c8d8f724e1cc5ec8f0b64cc1e86547c4fc9793911e39c338830e618c9b0a724c5283f93a1163889136c27c1ccdb17a146514832461943b87114a2449990529226cd3022ca71265e8771360f4d28711a62944e8f71065784989d1ee044458712ac25c35c43d051b65e8510999b64d9552721b64883f90622c3889f15621e4fc9d07d84ea565b9ab24e35c4d8930ee244f7020cf72dca51430f74cc5395e0a54bc2bd3356c21e8589128ccb08d84791f23246c738d719645d9f1d613c18ca713f43c3ac930a54acb70b734c19849ad62442dc39c5f0db4fc528731a65ac1e89142c43d331364a829c234f70f723c2bc8b9061dc3f8539d624e9c882946294b71220a65589b21e22ce313f2724ace29550951640e68286619c4143d06226c5e84d8952444185b8e212a3287394a292ae8254b8acec884d08f23246c828a387f45c4f89d0d728e45ca72764fc51cb197b20a4ec4f8af27e45d4325622e7184aa4e14a2764988f13e0a4938a747c1fc35c694ccdb0b093a14345cb793912648d0f0eb47c47c912c649c9584993619cf70c4b4a2bab88bd28cbb))
(br 188
(k 9 35 0xa6902a1a1e234a29392c655ca791f266294b59472766242442449359c5f4c494e0e74b57131c2b4250f72ec578b396e0b455811442d493dc5b95d11638c51296292598ae92a09b31c8f8af15639c5da0a1ad5c4a6829d7119627cba81cace2944e44517126c4584fa32254998b8a3638c510a7106488ba92d524145052ba6d8a484082cc814b48588d28a2ec4d2fa2541295d4fc134145672920447d85d94d2c2ca97d0a51221282c9461b68282ec830245142454920a3495d14720487a462161764884d16e56ca391904d47c718ae9ee176518a390210282aa620a0d4459331ae43c9186d9054bc4144152f20455c590c18e65d8368a50941a4952744bc5347b847c85aba5152f0f765442ca3aea6394b13b0f72ba8591b38a2ba978b8a4a9f88584fd2f3dd7d12f14e27649846aa62a62ba859ce29aba92d28c51492875a328292307310529a164390bb13c2dd570960fe338468ca0e66981348d29c2dc8b12228e5f4ae95312219b05115d7112e5f46913a2764986308d48c35c8b20c24c3499625a1b447c9113a414919022722dc4a8bb0fe2cca536c61)
(k 9 25 0x2562b4be8c653432c2050b45c4682cccb16e528959a612a3dd1f0529eead849a6622ea385b9c625e2344112b134b588b97615a12a3dcc71767383dd1748c1160cc408bb2d6ae92d11a5155306998e216a98b314d2dc9181d06339ca308b98e2dc5d85112a654c08baa725350510b2fa534ae882aea5e84a84197622e4791f14e34c368c99661266582cd0b14a22e7b863a3e0f423d051164084b89c94e45ca69051f624c659332f4272a386d08b90647c5348d1022943f93910b46442ccb236b8818c7f1642e25349c88120c2c8e60a25996e16e25c9988b1462444985ba0a2942dccb38cdb0514ca97115627d2b29247c92a0a20a4aceb0b735c2dc7589f23e2bc638d7236524aea2e256a592f12f28a5f43910529c034a2eaa8596b45592525a25e4944f95327645d7112318e118495712aa828ca90550c574b887f25429c250e21430812dd5d4acf70199c622c7d89b04195f5c4cb0a52ac59aae11e32c2986301a24c4699905b8fe32c3189b29c47c732561964088f88fa565989d9060e22563997613e2cc6b895106494a29493422ecae8726d8554ab9831c44685b96620a36c6d07120a6382681a47f0da5b92d07a414a707f1831c49502d12a14817d5508d1cc3914720a5857d05388316632cdb1765f45299949436ca3902c48184831571dc1a505105106538cb12e0b336c7b87710632cd08ab1fc2cd2f0e20d25682d6368b24a83f87a0258ad1669589f1cc4ac828e30cb3dc7707755c14c7f059a0a538658538fe6d8859061762cc968ad18e32c4189545d711049d))))
(br 130
(k 9 23 0x2449c839cba8c7184ad1565542b54d0ad3344f873a524f41ac710d32462ac7d8b317a4f4a50bd2ec6d85249f91e08d3bc4b8f714a27cdb07181e93e4e45690f1222ec9791e6385f84a0b292723c4889f42c5d8eb1de4e4879d50c25e86d86b14a1847108f53415647966335250c71492ca958ef29297aea0ab59447cbd49439ca9a8612731d7912b33448d0f13e17a9485589f1c4aa88795517a9e8aa9752cc4f40949ea72a682345eb1a13e9c97618d2f49595313e1c4ad28c063a8e4788b17615c4d8634949794527a55459841142204668ab2740ce0c6958529ded09672aa74434c4993917a4ac739552b41289d0ad494388958950712f69c8a20ad2344e9252ec18c255390252ec528ad1421c44eb120814ac2ed4d4f447c8b8eb25627445cbf1ce34d0f10b14515a409431764f53f0538a25540488f14a5345687d27c28c558b31f611e2ccd310b0fe6d8a703e88f5d4878ad2f40727b8614e467c4e93e1de2753708f98e1a6858fb25663455c9d24650ce30ef0e345c8f8ab1464e44bd0f2aa34c9197e08d11e254610fa0441882514a144aa976b8847c91892a16b887daca5f49784699a1b6698514ad4ac5286daaa24a5d85697a4f5292dc2944e42f4772aa11434852b1a126738c20858ee5eaca24e43c7b9252dc0f43693924e40c5ea7a1ce27252881a9a5d85e830926568639b64a405731c758b34ac9387395a40c9b8bb1455349286da462bc4e4b70978bd0d438a2e21843c251c639c8b94529a1c49b88114a2b49f0ce94a104c48512ca49427cdb2924e82949d15a22c4d8878ad24c22d4d0e3114348bb1752165349f0ad2f442d490a54944dd391f622e8189c9b6bd88c88c9ee48c9490b1c62164f9252accb)
(br 94
(br 133
(k 9 23 0x659b6156998eb0cb31c2dcb510f1f443d5d0cb0f41fd7112f08f1ac3c9330c2a38658298670cc5088d08243c3492215d1e4bb08d252a58c18db31252c978c703943c1f5711631ac26d3d0915d4294b528c2fa8d87d9b635cc49950da0f4918478d706b2dd650916344a54b17d4f44f436cd72769785c52f51c28c1676b43f902194b0aca7549e82ac5ba7a6b8978db12e45c49d3d025464739370a343d8d087881634c09330c24dc20a8e0fa23440a521221f4469760ca1e843d3d07a18448a96a685b92f1d62465198d17e51ca71171ce2dc2dcbf0459b62fc1c93b22a51c3e8b723c20859cc708f35cb88ef22a22c35cb723e61c9b89b97e1632dd4b0b096ea38d60b735c6594e0bf244938e70c231c4984094e122c697f28c1ac778b74ad750d40bf594a984d0c229c5dabe23ca39270ce6b8a3322724a2847a3e6d851b0e0a3286b29f62fada80fe938bb594919962be7793706bace878ae8afac666cc38fb20648c9b90f28a978398a995f1de6d94f0b728c12e5192218e35c538ab27c35ccb0831b62dcbf04d61c36cfb4540d2478949461b628c5907f43c4a4d497e1292d4aea9a352538d48c23c859cdb2a65ec8186b99b2dcae9a90c25248794752d2504b0b88631ce2dcbf29a284810a127c47812c9128c4bc9b07910432c34cb71cc4bc5b8d724653c2587f1360b48788f24c16eb88bf28e48c3c9252fa5354b08f2ecad)
(k 8 27 0x2dc5b8fa234a297620436c93047926ba86ba9622e48849a5e22e9590f0db1e45f86b8759172dca703c8ae1aeba92f32c25e9588fa9a5185d8d20d21569d9531964cc9394b4e435c9491905ba3e9d8cb176b88978b70e61f45288b13650c468eb1464ec638bf29a4e44ec94a3e3bc93a4a16324e929171d64bc8792b26634c8186da8629a2285b9262069ca8e09294eb89172d65f428c47a5209a408ab1262726584512905ba72978811962847f0538a311723cdb2862763184508f0fa978a395628448830a7208f36c9311f11b45cbb12f0fe6586a8a88192f17616e8d89b1d634c8786d97e11e3184ccdb32ca584514624d2313e08146c948a388fa4652c9483e8a31dea68eb2ae2728a8811f65b85b8a71ae97828d29236a185d9391e44bc654a70a728c2acb70db4cc4d9291f650c8f0bb21e48c8b8ab1024a4cb39c47c28ca716e1e439873a9a18c4986b26619628c49a522ecad))
(br 148
(k 9 33 0x7f03f93e17e4b89b11e1344e8d317132c27cfb0c68e23ec6993d4bc1e83907d164db12607132c451161662ec6505b89f1fc6592f1a62aa9589595685832cdb28e30849c7f1e418d2dc7da7a45420c6b97d07a3884bc8a8e25f44e80514a42cc707155435c29c8583d2e21f4559631556b4be9155844989d0db29473a3603d31c1c86553407136c8334c598558c70b52dc024d72ee4fc978e72ce6582ac5b8121fc5548db620f46b99d4ac0b76b47398d1b4a286516a1fc6586593a2941e93e18e28c7920416331c27cbf1a618e2dd470b21465d9b623e918519ae17336ca59231a62eca2aa614a77a4a16e1cca695a12b32c24c2d43e84193e22c208a11261f64e82d2963883889d35c9286d2dc918aa8aa9964ac9797918d09e638c696e4bc8d8a701a24ce286711b24a5dac213e13e6389314e16e6b92b0b72ec50b12038b22c497b24e5845b8312acbcaca12f2164cca5a4a594e29550128ef2ce3ac3e8650963897b24ec4afa04a08f5fc9392b12e1b4b704596e0f44e86393e29c959962ac498816c413e4e9c522a51c58c65a4a14e6b89307a1b4aa8b30ca208b2893b621681652ac7132c498650da5e45988a1250da5b8b56542ae4e8cb1061b5ad032c7d16e5ac528aaa4e50c5d99513f2867d92f0bb494498e22cc3286d6741552d4cb4f42dc5a9a62fea29b60cb1a6c68a500a3c8718f7216514ca841a36274329471574bc6986b90b13e2d4998eb166514a38f719692855c834f432cc71953bc2acbb1ce5f80b4aa92528a1cea58ca97e534b726616e3684f88a4ac3c95a348368831ce4fc29a27cf714646c718ef28e2b52527a4accd08d88b2fa3eca594d2b4978a31de05186a5fac227c928ca92514b584918a30f24cc5d89f1f63dc639ae18e2ec4f9261de39c7b88126e4ec979331c648c8b94713e6681a9250a633439ca315327c3395616e5286b8bb14a27cd30c74ac8d)
(k 9 31 0x16e2441227388313e4ac711161064d89e8b19711c4ab10b22e5d9390858659ce3892b2669f83dcb99392dc9791b2b626c4993308b96e71ac20aba2e71a8e2561ee71aa60c742cfb0ab0ab4acd302ba738bdaea63a7634c498639566345a8632c25182ece32663eca99391ee918baa061c623c3387197e32c858b08638cb5d4810812444e4a392b15e47d330b7196244c683e95648cf70cb1ee18caa98d24e1fc9190b28c136518ab10623c3dc6b34c184478af28e42c9309f28e28e6391b2564e81fc7111731c9981b2362443dc6111634842c4ecbf1c40e29598e27c0e2149224e589020c7132c5f89b2a60c43c89f14622c1c4810cb2ac2dcd323e1fc4996a16e50c4e88b122116419766d83dc658fb16a28cbe87f24e6d9230392ac27d2f1531568190f1221452511b1750c228c8798e17528e63a7249414cb31ae634c48289372aa35c8b89a11e6989c93e0c234831d2f5144dc09a45c7f35c8793907f51c36d5708b9b67b842cc721e6985146b26e31c9c92f23639cef085872334699260418c2ba8410a248c36d4538cb70cd18e19a34c42cd728a5b8e30c6558928a31ae1b6998f71164dc9390f23631c23c5ba1634c8b8912ec36c27657c3dd1939cbd92715e1c65b873b1240c4f9961fc39c32d8d2660ecbb27221e51830e2ec8795526e638b54ec9e90325a6351f0cb49420c478c721e4ccb193d24e25cf70e20e24a86b2f6624718831b627c8199619631d250684c71b61c94614632a1608591e63a8e16e16e7b8af0cb21e1ad170fe4e4ad91f296216a3885a3654c779034bc54c234a996e91847c388b736c9b8ef0479b64dc4da5e48c578bb0d232c879a61a60e43e8489061fc5d9565286586d8eb2dca48ef28e13e0e22685b8a3234c70a518406a2d4a50fa1dc4f9221ee9188b8c743c2947f1260a65144589f1421e47b9ae1b65983099a40a9a1752dc3986b0f228c818813421752dd0b17627cad)))))
(br 176
(br 118
(br 48
(k 9 32 0x28c1ae46c8f0d711a5197643c4089708f2bc35d2f1320c65686b96638c1ee9791b11a0c68784892e1b6a984c9ae25e858bd0a311a568488ad21e578bb34c34c7105250f4bc43c8f1162aabb82127221e4dc9686d93948d3b087b428587588591323c6d88117a3bc818f72aa48c418bb6b441d170d6a1625c1d9572720964795a16704a932a4a5e3dc8188b1765548b8bd5945944691704b42d710ef20636cbb84d15a1142b50b1c442c8788ca76518569070ad4bc7b8a30d736d2911711e21c838db1cc2b4858831b67197e05795a5e87588f35c19d070af25c2643dcad34c5b49d1071c42344a4d713225c978d31025186b91743c598e324c26621e898f71374e44384784509a9688ba3215e41ca52ec4b8991026a846d3929e40c7ba7653cc895d30e4f49489b17e38c7593f11b4bc7b9b628a8589eafa10b28d552922364f4a48399ae8b8998a343c2fa46c2121e4e50710712912920c5d84b1ae5b44bd1523c9306d10651c2f97d0e61fc3383520e1f44a88714ca684195528a6a834d2f2363bc298e313642c245074dc25410e9488a27a528e20934e4b69150ce2fcba8f72ba1c4858a313910e55c85a7645c4085187d29aa489d46417e8392f2f44dc25e468c628c8d919272254ad31c26e6a8bf1d63dc17e96a1e4f445d0713735c45cc70b334c1ccbd2ae4543bd39073234b289b86385ea7a9d96527e42c31d0f22a2ca1cd1710b35c51d190bd5351b0b393746c5f8bd29e50c8a896a321667b9070d73bc5148785ea7a8b887afa10743c59a9a0ce898a683f9751de9c8712b52f0bb1662b48d92f1a66348988d8a99a6454978da14a7181cd1b12e2fc458db2267788d97d12f4548d05998e38c9f8f75dc19c38cad28eab84f4d712e34c5e8bf22a534eb4a4b7)
(br 72
(k 8 33 0x2694d27a44c9b8eb0e614c699362362b4bb10e3497a24c538e30953545584196a27c354a50d512f2f4af04797a1fc5789314e2ac718d71aa2b4670348ad2f48104394a45c6b9661aa208144bb2341a62344d28c36c4b8d30be1fc878a715e38c558d711a2cc208fa27251469836cbd0db4e44390f1d638c6b8ab23c6a95511a4b46d0a52e223c6a8e21074ec12d0b12d4dc11e8390b4f419c8d28e22e21c6b88d1aa27ca3a5e25e8a8519711564f53903189e8a51c62bc5388d36c288571262ac2120e0db4f4878ef20e644a78672729d81ac814bc2089508321c4f54d0691c41a48588d4dd1b0b390e272978d50e245cad04bca513b2f4a691e24c5589f3561f44090b32a35a968b894d28d1931c1191b43e89329a514d322a11a9c83594a2d4558ad0e235499)
(br 80
(k 8 31 0x3684528c2741086912625c3f88706b9061fcab9370d72744b93d10e1685d88a2528a96e0419a63696a1460685b83526e22c4387f01a19c35d3d2f40bd1f4455340f4398a704651c2121e0f4338b508d8424189d22638c2b86b0220d34bc8984532a4547b86b27619c191462ac4d8af1b45d88b0fe21ca691e2542522ecb685b93e24cdb28a4f46988a93d2544f4871c42263dc97a521143989d06a17a2ec35a8a2345195a23627a518690ab41c4e8ad1660d2a695525a1c42290f11a27c81)
(br 56
(k 9 27 0x22c1f4b1846cbb23c13c7587f20c4b89f13609e558ef28a22a3685d9c64cd7f08b9432dc7789f90626c4b09513a06813c4b2b443c6d976254c184d14a41c254d515a38c4f0b720c408931de1765589b01aa988aa062a61b4779a62361061768a9b616e2592f1c627c8189713606d9de4c89f16e6985d95a5a823c9c86da362b4a297616a25ada10b12a25cd71c62ac83903136ab846cdb1ee38c8591320625235d072ae0fe9788121e2b4a30eb056a46259330b745c5d91304b36c21c350351d64eca19232668389caca1d64fcb295d28a4b44398315a4ec8c91714344cb690f4bc132779a615645c91a062764bca30a32fe2ac9d91715540c8c9951a68597e034a0e6d90f1de40c2ec9f90f46c2fd332ca1762fd0b1132542dc9ca5e17e2943695721e4bd174f44e413c838d343c2ac830832dc294bb13316e4f8ca9ae22a3e8232978964e840c9f12f204ad0948966a846d0f2542046b8bb09b27cad93b08321c454d31de38c4bd0f0d542c27d390db12a3ac23ce32dc20c6b95a08f36c41a360f735cab5fc3542528a95541c8c9171de25a4e5031c642c2dc83a1e2169e843c932543dc4a96d2ec34c5b8831ae8d835c9f2b441c6a956a984b8871de41c6d883a5209a8d86d88635c21cbb13b2ac718408ae1065b80692609a5689528cc7)
(k 8 30 0x4bcd31c9019a922ce9e9152321a82903a2d44e86908a6b95512f2cc2921aa1e1a620cab11a0bd20c9782d9ae40c6d90728c0749f0d310e27c5a8451de568899c614611e25e5286a2f4ab828c3536cb89550479ae8386d92920c5588b8af9454bc9f06751c4648a87ba2e024aa9292b44cd552ea56d3d2865f4c389d0fa57ca791514a24c559072e258c59d2926e11e5a811e35d653069ea1e2b48ca3603d15a9782b92f28c3e85687342c4bc9f0a21a48731c1461094721e5748c850ccaa2e44c4e98d30a5b4ae91508a464ad1895549484f95d2ea555ad08d15c45d2d12f2944bc8712f08b1465697a1363ac1f8870ce8381062691e09651a7a06a28e20c6ba0e17c7188b36c0d4ab03687d4bc5189f264bf063899024aa98d0572d4228d884254c5186913e2b54d05144688726eba8bea5e554b38a30d343ca684510f6b4c722648cd5)))))
(br 109
(br 148
(br 64
(k 8 27 0x25e9397f2664b49d94d24a334239470fe3bc75854c9d17e48c53a0e2d423cf71262a67183e9462a641c5188f2ac2865b92528e4fc31d0725e1e44c8b50ca7d93e0f71464f9a611e9e8b312f2f449c2dd3f13f1ee6388599616e7789e8658d28b85b83498e8d86395607a19453832b121144996a2f62f64f93f22e185070c398e46c5583dc8f11649ccd0ef2f41c4b52e2a982288398e42c3503513a1f49909f3ac1de718610ae5190620e23c1e91b216054d297d17a25ee4865132534c689d0928ca274cb02da5e59822c7316a0423489f146534b707f13a5f8a68fa0bf1e432a2a07e27e298b522a54c478b723628c498a11de668be9151c4d7)
(k 9 29 0x24e1de3485f9322ca20c5d97a0fb2f50b02522a132418fe0ce20c3f96e12542c2dd6525a3e8b299a1472dc6a8da2722cc5fa5e31a1b4478369aa29c4e8a30bd13641c4e88f146328bb12f2fc6687d09191e3545e8418da264b70990992746a8a20b71b43e86b28e334630451652fc5987d0bf23c9189b0ce31c5190e6b822c4782d1de25ca396e6549e89b2da1ae0be5d8971de51c5e90e0fc2992f0bd19c8388d88a10e2883512619496834c8f04a24a4b92f07e17c329aa5343d12d1765344c8e32c651ca990b13a354a509f1ee26c9c86348f2948384fa2a07d16a718f730614c9787f32c2163e9ae5b41fc650da18455c55cd708b2fc9e86522a26cb688318e4e8638e318c2dc4791521c2fc27c3399645c7787b9ae558a30bf4fc998fe3ec578eb06a1572fc2792d2fa2dcd70bf1b4518a595653442c4527a1ae3288594a13e71871a7217e1fcb50b70d71fcf709d0d742ca68e314a3095326414a4e97d18331c9e96d0b72d42fc63939454a685b9ee1954704f9ee2d4d30a324c1a44794d3361144f9390a224cb686507f1061f41a86141c454eb08f1ee35c4589d1d64e45a8932da1955308f0fa85825a663065197616e09732d5709e13e264b68830c2368d30c724c32ce309d2ec1065d9472ae34c7586d194d51c42dc5d8791390c70fb2f43d1c62ac4989d1662ecd681e8fa16e128151160b52364fcbf99b31a6949793312622cb6939594698e241c31cb6b2a11ebe8478c217a2c66b92f20e2ec3e87313a634998b510e2acd699502a2ca3889f2fa2cd250498424e45303d13a27c4108f0f72f4451393346913928ca1))
(br 80
(k 6 23 0x3490621c8b9330fa24ca687903491e104a6a7a4e47b88d3121ad6522e5343e8531023f8418c21eec68a320e3bc3dd2f08f244bd25a27c3889d)
(br 106
(k 8 22 0x7113a2165b9a12f216e4eccb11a09d35c390f72ac208950b718e41939063aca488d30928b720428c4d0c727c658d72725384092d1464e47d9071ee49849cfb2064cc8990b23216e8b9672864e4e3024499aca4948b92714e25425072274bb07117632c8b9493420e4539792725781a89109a104289190830949297a92a666393b0ca254898e30bb16e8b90712d49c534af0e30bb2062054748c15e6ba5e34c4b453889a8e534719071223389989298e6584c8d729a38844c8b90351c8582dd1324638c49aba2044b8b199613c639062664eca292f34248c969f613b44c968fb0fb49cae8e314748d390d70a7494bd1842466b841a2e2dcaa93b1c64e4b3)
(k 9 29 0xbf25a4948d90714e418969de16e9384ba5e3dc9989295e2cc4bd390695f40bf2055916a24cd307a16a488c714d2c611b24a6383f97e41c57a8e0832c64b4bf38c31c9306356322e15cb2a9a48ccb016ab2a4e4cc28a7a25aac9232e234d550919ee226978b317e9c851c9918e2dc5992d1964e94a0712d45b90b13a29c598c7272144cd10b13d204d70194d71061a53d2ba464a284c94e16e264338a31969e94f0fa44d652ba5248c8420f42892f0c653c3c9470fa6549f9ae574a28a2a662ea8a83d4940d74bd3d58c29c9294548c4f54d083132ac84bd7531a28c659a10225748c94529a246acae208f29c5189a14f24a54d3f12549c32d330474f4a183bc991ac51d4d0cb3dc32c5f8b89361f41e94d0fe2dd2f12f41c518c226620e066409ae4988d94734225e35ca74e41ee29c3091951c6747d90654c97a7607f0cc3086b99620c938464992262fca18fb17d32c6b12f196498b39151f6b88578f748c1269785710e4f53908da1648d9307b8d69d86591613651907244bd0ce84ea163dc838a327234c3f94a1048a81d61ad152263ec83825272ac8392762bc328cd24e2d47b88d1a64c86992214a4980e94e2fa464918fb38c9f01a5252dc9689f27256412a2f4b71669193311e24428638b120e21882dcbd10411a5e9892b22d44e91512241c510a615924a1f4a517a5e418e8d86517e1c4478c20c223c539c629a9989d1669d89d88f13e42c7788d28cbb))))
(br 133
(br 106
(k 8 25 0x1c87124c8992d08a29c4388d14a5d8e316e14a2695d13a1ae2541c89d11e1145398e2ca2ae4eaaa0e27d84e92e1769486384e96e24c1c83511e29c4695a14e5241c8b734c5987b851a1e45ca19650a323c218638fe52c2cce30c724c2b88b9061173dcb70b744c31c758e30a734d470352442f22747935c09a072369170ca6389e18e15a4e8b310634c488d721c8102043c9ae03d2442691e0a25d8831f6b29192525e85d8a596638c7b8598bb29644c5e4b724645ca38e324e9f8a29ae1764bd03137137534a39ad1463dc9398e28e4bc40aca25a698969f6654be88184098e2eca395d49428a7d8929ae5e8898569ee1e4a389714634c818c732a5f4b2aaa16e2f42b4930c725c8b85190627e918a54a461)
(k 9 27 0x21e4f932252419965747784a9160da1f46110f32c3993729a8b97b24659cae9131de52877aa6081334a30990a2902419662524684fcbf2ba21c468950da50c599531de52c3991b14671849a8e2523344547f11e54ca286d2b427c28d0f3ac7d89483ac9952ca29650fe33445d2708143c5f89535c4a46b9761ee6984f4878d31462545d94d08f184a515a3ec9493710e1043698e0d34a4234c728431c5b863a5e144594990f727c269292fe26c3f8a71d616e7787b8948358ef09b4bc7ba7a4085248d9a13123bc9490227c22a2a2522dc7f0a71e448c7b8451160a4a49190f2499ae033a8e514d2987232266cd92307a634bf9295942696314e5f80ca6ba7a1349f91317e4a4cb0b71de3dcbb0931025182dc7307a31c410779ae4fc8b99d05a1cc24c4118e534d2947232574a497532a252be9452b411e8a999296724ae8832764fc7d9431960f48c9451b36340670e5471f64642693f252b294d5c41535c49e8a531a46d7f08d0da5194313d1ac4f4cb2462faa589293215a498a5a8a6644f54d13d22a8b834d2f05712654cf717f2466588715f4f4518929761a6898518cb50c52c4c89351451c31c5ad4915c4591914a48c4389f28a32cbf04ca8aa6aca488898bf1432ae534978773dcbf9631de20c2fcd313629c3e8fb03f1de1062644d9710f22e25690212f24c5706b2525f8498b71fc26e4c856902319ae1361a65b98e11b1ccbb053ae224c5294d09320c650929ee2847593d29a294918ef1f62dc3f8779761ee6988328c15a408c712215a9f8a50d713c2b8650932ec1fc3dcd726c35c5b8fa20c48cb29632fccb184bd0204042b287d0a23691e32c3f8412265e88b89e8b713a34c668cb35c63a5229aac86593e2522f4a305e96e5d822c3e97a28c46cce8fb14248c6d1c625432c930ca1c4911471762fc6595d2940cb564811de24c5b94d12a17e3395d2a617ea489111a22e528d31f61ae598cd264ab))
(br 106
(k 9 29 0x12610721c41c38a5e52c3ed27062948538bb1a66245e8a224435c698eb20451840a9225449454c4bc610a998e278a506125ec185baae29c184d312e19429cbd4a42f4910c75344a4929a131a5d4968ad2ce0a4ac89f4e432c8115618d495493dc4a42ec7b89f0e249d5329a5149695b1564cc838cb1a62449fa261d68c83ac8996e1963dc438a331c7d95343c31c759391222ac7d9132922f438aba08f24e7ba0604596e20cf70eb2ec4a82ed3f2442dc7b8792964bc4d8a228c2f49f056976389071a617a4085d93a2ac514b99330bb13e6b92f1d68189997332c3dca3b12272ae82ec538cb1d628c40853a5e044204d309ab28fb2ba2b48389d52523048cb728e9f891a4e2442ed0f2ba24c51887156524e30e310e479550f215c254a50ca4cc469892ec23c4a8772964bc468871325687192e1764f87191626c44c2ec8f2961e49788993e56c9989795a658196949c627cae94b25e17689846a8aa185d887996464af1290e28385789f1ee8186595606132c5d9ae0f732c75945266408514bb2442eca297d25a43c818911452048c8ab1ae63824e7b97551c594cb5242ac3dceb1ae25250cbb2325ea2e12931c918811a62ec5189490e1025aca595915a25c499c622631c8b96e2acb3)
(k 8 27 0x1294fc3099b2fe44c4e9964bc75813c692ec4f47b89554c1d63894d27c3ad0f04f66453465a5a31a8c8a728a1c63ad1501c4e31564dca38a74a49e8452325148a86125e43cbf0a50e34a4538bb28a43c8d0c49534a45392f2c651c27c8141c534979153524eccd9630eb2364fc9daaa5149690f0c2114a111b3bc2360c2758711ac8394f26e454a389491b10643c872c627ca983897650c8c94525a1d6918bf12a6b81a81366ba3640ca72862ac6384ccd724c14e8d9de09335c75a0e25e4f94d12f58c29cbf14744c7b848845902658838cb0a1196108a506a1ee1f4b724616e439192ec0da205290a9926126948c2454ad2f42fe3acca9371c635c538810612349797d16512f234caa2a1d677a524ecba95d18d534535190e35157106593b21e4b438cbf3121d6979230cb1dc32cbb0eb54c7110f25432c6d1530e34f4838a99d651c811650d44bc63989142a686391a22a7782dd472f559)))))
(br 184
(br 72
(br 118
(k 8 30 0x13b31c1e8951ee2343f8af10228a3549b8950c6204ad07190512a638bb063a7651cdb2568d863a1e44c28a638951ae8a82694b2268b83229c98e2b44084d22a52c828bd57451431a4615a18e8f93722627c8786394a45c918815343e81b6a297a1844089f0da2545285286d97a15c31d9129e17aa988f95627d3923c31c2acd31ce5985d88107a54c25a5a047c87a7648c4d1562f44ec7191525a54c4f9231ae57c6d4e447c7789313e2080d2fa2041b4d508d0d642c6a8812b4a30b2a2991042034398a28c2054129571260f46a86726e4b43689f11e5344088914a28c3eaaa1ee2f44e47d29a29451861102144aa8d525a4c826e5d8c75144692b25a1324acd36a427228ce70a30bd146144e731c294931661465d88118d42c534ad0be94a4c85d93e13296a322a635431d2d32a5548a9450960f43e86d09d98e5f48a90521648c6b87d15a518e213946c5e8810e2264b5)
(br 106
(k 8 28 0x5f1953b0e243c3fa3e5548291712f494a486da8a0fe5383d0a518c2588b8639172941844e4a50a5194db11718c21c4b0651b64f92512528a8287d8425d83dc1e8972944f87f08945c539960712ec55a1602521c08fa76bc92b2ec8b8a724ab29911c60443f8150e212c2ec65196348990a50f74bc828e314e4b4aa83d0255243894524c5d42ed6524a4b4af1170db51c7b95d0cb524828d312d44c47c738d72a65241ea722169292f63428a5d91a08704b83321c24c3f10b18c4e45709629c9b8d32aa4946113e1ee2898e1a4468991564b4718da0932244683088d2ecad0498f721e44c5daca6d41eea38af1ae5f52512b684a693914963416434c8920a36c4fc410d21440e94d1450f492a3e15a4697a0c76b481)
(k 9 33 0x4981f4812643dd3926e22a42ca1ad6684cc9b52fa5b4ae91f05f932a28bb14a5e82f4e72241363f89314a2bcbe8a71ee126518bb23e574a28650ae38cc4a465549688c8659a12f43f8d715e14a5d8ba9c625a2b88711f292464db0e748c348598bd28a4c8639391462465d863a3e232c684c84d8a31965e8bb46c17a9d92f27e2d46709951434acaa685e8739962649f0bd0da5f4578f726e0ec538e30ca2ca52a8e17e18e51c8a88917e7384bcdb28e32c5180f58d5348f8739325e8a717604d14a9c92f32a3ec3097d0ca39c368d23224544c8b314e38c96923176524698ae17a4f82a63f91f744d485717643ca3aca132a29b53425f49d937112454bd14d6b50b14d2040489514d0af48c224978a39b632c779553dc2f48102108caca514a39ce42c264691c62051f14e4540995152f26e3bc42d3b232574225390bf15e47c638d31f6a38610c738caa8a746d7523c4bc8f8af04251cbe8e31a635c918691765b431d5d0db4b4aa9150db2fca290b1c428c5342f451821594db19638c3486722a524534810bd48c1b4bfa16272a287107396a4c9951f64b4ab0b29491657440986128a1ac15cb593211e6583d33210f524a695d35240812c7b91e3bc32d23224bd31a19525036c8f5d4129b133a554c48af13e34c9c8bb16511e51c9198d0fe1994e4bb28a5e86512a0ca34843a9a24c1648c94a12521639c6d8fb176479120a52fc7116682814d2ca358830ee51ca28ab2465e90542c7385e8fe20a718930c729c578639662ec5291a25e06ad6539c1f50b0ee5154d32c6b8bf22a23517028621cbf18e0c69787312622677863a5629a8c87d88a8c235cbe9b529a92a1617542c929153dc6347386924a8f8b59994e418e858369128297a45c7195a36a2369182326d91b4ec5a89799643c9196d1ae14669a9a1230ca52b1229aa39552925148a9252162b579)))
(br 56
(br 118
(k 9 29 0xd522638c0689308990e594a990b15a48c4b4931c69f93922a1aa6d9031de0db23cd31020624c89f12e55c1cea29190611de43c4fc5709940d392165f88594d2464eca590321e44c3bcd30b547cab9461ae1161aa439762643dc4c93e1fc3e91f2ae25d2b09c93e45c8c90b2361ce51c8f0a34ec27c419a60868a820428a3627c529b602588656c9f96d0825144e8831368d9261464ed7b25a1464a44093f28a51c8b90b4ac39c9694729a256859650871468c9170e498328e4385135e3065292b0ae8d8aa8952b26d48b9192364a4b694554d43143252ca82b49f25215aaf8afa721463688d94336d570eb10e2be9597520647c4b51723646454c950f711e9d826d2d5344642f9b61ee308b3861514d505f0fa09d36cd70d662cab31c36c7b91b03f9d64b431c2b9b63dc278ef1ce23c3550f6ac4149f0612fc1d61f4610e32b44fa521c69b896895a8655c718eb13731c3551912b6648d9656541aa31d2d28a5d8ba830a8a4641cd5729a24c4a88317e6b8438a3aae35c59cdb45436c8f87388db821ee8a92b2ca30a722ba13a9693912d4a4a290529618e8789594311643d1f10b664898558878e62ec6b8e718e3dc4584590636cd51372fc31c5584f97e22c4a4db12935d5711f2728aafe13e39cb38632722ac8591715a0c720cf712622c878719d61c65d87b89e18e1ee8f8e321643c4c8d64dc106638893bca581cd5711646c5687d44c1fc4784787e0be2b89f25a114b386312643c5d88335d5308faae0fa18c4398e13c52894a5612a7b89497618e879050ab176858bf22651a8e3545697509e254a59670be38c4ad1f20a53443d0b10b36c5589cabe10e35485a9e0bea29150f74a47588790b1c64786d90f09e23c7585f2168d887a262fc42cd7089a5646d3734cb7)
(br 130
(k 8 22 0x1451f64496e13e329390d21145287d1191466382dd2b0b260c879391b65b43284798e49834cb747c0fa638d52324dc918cb53432caf0cb2b442d5504787d3aa564a69752ba634be8ad102294b74941143499a1455944d84999616e4ac699251ee554d505a0932b4890ca36c3e8da98d294668c209f1b6204aa939594bf05f18e2bc25e4f88b1473549b92323616e47885a1e2b5570569c636c458a51361f52b01a12f42c9b8fb2b63dccb0db33431c650bf11f3555527455c31c2ac4b15e3066a93e46ca993914618e554ad0811262accb01b4533546588b08113a3e85188a0af2dca98a327256a560a32dcef0d50cb2b56d0ad17e2c6638c5a8a4e4779a624a4fc778ca1551963e93929529)
(br 106
(k 9 27 0x21cb714528e4b49511627c27c9311e17627c6d96d2ae1b42d8650ce8983392e1765784386d20c44c9b1291ce5149b84fa2e5589489497655c5786535c45c4a89343c1ae94a5e2522ec8f89f2264fc878e73ec2ec2dcdb13a23c4b90f0c62643286d93f24c9782ecb713c2dc6b95626d0b11740c1291164396e20c4a449a262643ec811362bc24ce70934bc44c9f2065682546d91b1d643c47c6da5e5b89b11e2bc7190334c1d64b52b0979651065b9b62bcb6869aaa4dc73855a2e25aa687f036aca2bc9688f1ae26c5696b2aa116ab8652da949033dc12945c5b2162567b93b11351425a36a5e46c09e27d291fc1fcbb1171ee7589d857a5638d0f1132aa35c479031dc56519089a1631a4a8db25ea68968db3eccb0f70813eca19735952f06d21c4fd1326e252ac96712f43c216b295d21e34cb388f106a396d07f114be859d5755443c5688308aa697512f08a33653487a260c2b3843896a2832cb725454c4f88321e53451c4539c08921c2294d1842586914a43c4a90b0ca2744089f1569d87b87584640c6d8e72fa43c5150b29a1949312508a2caa6a3213f2ea75495903724a98db29a6fc929672762524ea5a1ce15604a5288f4a424c55a1627c228872ec06d1852913a4b42dd4545c4b43dc9d08925442d850222b45299d0c2494a686536a464128450a4c7)
(k 9 35 0x11e20c9586d8ef1aca28e30fa24abe8739f645caa96515a16e33461081a166b86980954d1c624cdb2562b42dd1747c27c11254ca3a3e38c4184ed25134d285b96a2ea494ab903464498ce9961ce5d90f19d1ce43c5a84a1063dc739132062ec87a9ab28264b52eada95514d4b42ec36ce724a2ac6597d26e43d8d0db0db1465d8699ee1c69590326e176559b512691897844a5a8b94a052aba5b42dc196738db6749190b2da969532faac8528c74944b5552362b4a293a1172dcbe96d2aa52c2dc8325a28c9b84cb2a16e5f93b0c71aea19250d717eb385b9de1ae9f89fb5a256919471551552fcd691529e4fc9d86524a2d46584c9aea193b25e47c959132f610635cab15e2ae2fc2d08f21c1946112612e21c4999511e638aa86b9327d826c4b15c32c0d5ad2044bca309f88135c57a4ab2841ab22aa1322dd5951c0c74bca38af5657d36c32219695825a5e28c1297d31a164db2b24b4bb94a31214a0da5f8c7594288ef4e435c5649c82d4c71a44c8af1de6d86b8eb1362ac779131ee564d68a342d5303385b36c638408a528c328ab1362bc9b8bf1963bc2acd734c07d31c9790208331c498d248c6b9390ca16e528858fb1ae6584795614a578ef17e18e3ec438bf1124dc778d70ab3ac4992315e3dc698962ca216be923126295170638d71de6d939065264a327c32c6994b28a54c8d8d70ae24c4507b99634c9c8fb1ae56828ca391709f31c558ad0bf15a349b555c1144f15e2d4328498db5b42741e8b531a26e50d2d32c0ef5559535c32d7d07da8e2652f17d12654cc489d16e38d4509d97e514979471122d44eccb2b647c2296d27e8d84c86388a9c82048f8bf2366d8af246514d588713e1432dd9514644c4fc5a98e1b6c78a795628632d170d74bc31c9308111420553594e709f14308da864fc7796d2b251c968a536cbe85ba166547d89b1ee348bf0a219446ccb2721142dce709d2b43bca32ed29))))
(br 140
(k 8 29 0x7194d2953b25e43c3689313a2b432d0b29229c6b81ce26ab23ac47a1647c3188706a114c70c2274898cb1c625ab6851c65534a488198d0126d4bc92513a568a491f14639c309ae6a8529562ea274b316a14a5f8658b71662d45f88315a274878d72167b85294d15a9182fc42c5f87d1a622d5d14a1a46db5a15a8f93f1ae4ac5352f16a684e299d13235a6a97a0ae959494bd2b617a7380913e34c6b99d2ca5d5150ba95a18e6a9571c63bc738639ae44c918ab0ad2fc8786ba361662b49911b2d4a38bd3b40eb2166a96d5348798d17e2d47689d45c2ac2ca638bf1a613a658ce27c5e91f165224184ad15d0b72b46d89f27e2cd4d14d3b505)
(br 164
(k 8 26 0x75a1649406aa16e4aea6849698e24aac8134d72563ec7594548c354b316a3625f835c418bf42ccb2ae5349f85ea5e21caf94b1660e4aa92d42c929792b436c9f0928352f4ab0a397a17546ca393f19636c7ba1627c4995925a7386a9c60ce4ac1ce368c227c968e32b22ac6a93218e51c568bf1de39c6b8ab27412529ad6a1687842c5188d8db4ec46d232563ec6b9592f51509594616a4ecad3b45346a8f71ce2ccd098d1562645f8cb13a455170c725632caa8b31a63bc5f9451ce030a16234bd25e45c438b3684bc89d13e53450c1acbf3b42b4d521e8284ad05089534cd)
(k 9 30 0x3b4184bd16a2dcad1051daae8cb33a624d68a384fc9d4149daca21651862d451965954d0c736c31cd509d40c8d90f24615d2dd050828ab6d44197a1b65a847c82aea3543552f21eb28b2a7e1ee5685e9de928ed0ad17aa69c92da5540ed31c6daea17aa689b2767688b0624dc4d91725e1442586135455891a5243c2b431cb73bc3acfb0bd4144146a97f2ca658ba96aa287696e4186728e0f44384b0d6ba87d0a219494a8a16e828949961da8795d16a3dc519a61650ce5e92910f354468ab0962ea41894ab220aa684694a123574ad0a98f727e1dc518ad494188e71da294a696a34cb689d05a555ad0db05b9b653c9b98e5b4a28ac93e28c8d8e71a645caa8ed0ca8a8ca856a0a1948d8e31a60b46388d2fa5744996d22e39c32c8daaa5d4a699a0c2b38831a62ac738269b60c49786d91a0b43595d19aba8b50db32c3e8390a23dc5193f0ca4a4d722419c6b96d2aa32c7694d0d4034c8590f1344e95925e5b4ce98e2b2328611c6117134b73548916a4545f8cd25296856887a0a25a1b642cf720a06389b20ae48124f8651120a34b425e8f98e38c6990556431c5ba9a0874b4ad0892768d9aa08f9aa978a39ce2aca509694331c9d9da1aa11f354c714e43c15d0b0859da5987d156d689696a085a2629cad94b156969052062b48d94f32c5f8828d32a69484bd1f1562d45f91b1da32c415296c432c39cad17e91828e6a85bab22fd2d67406d31c5987d1962945153b16a2b52d25246c4a5231294bc5fb120c746ccd0c71050b742c9f19a17e20ca990310546c2588f08f23e534a285292d51c20d1b20a6389789f2ac31ccd36c36c7d8e323e694a29294fc2fc639de2cc18e5b96a25242ca290529a29c719960eb35482a1e0368cd1961fcdb16a2ac9f21e2fc4a5051de5186593f48c35a6a95a9281ee3bc9f15a94a2a08f9aae49aebc899)))))
(br 80
(br 192
(k 9 29 0xae252918a3226574aa8ef29a27c8f89d0bd17624a2748d19a5544950f03e8ef495893421b62ac6341646d2f44a4cd4e50526e9e96523665caf851ada27c7782ec8f96e46d4d0121054a429a9496746c1e97d13e27421091a522541aa7e574aa82759f17a0f5891396c42528d89f21e16e8989d2fa5749f955674e7105156114d285e9b62541e8368c2274668638b716616e5e8bb2346985a24a1ce369050c2ba88d8368bd41424a5ea52252918611ae274698ce1124144e95a08a04223e94aca564ad8ab2f240c7784684788a51c8795923e46c638cd534495c51250da275b114d67411a4a4c71652f44ea0a0bd4955d13316a0f466b425544a4ad05a85839c450fa19c4f8ad13683827a5ea9a8b82dcc715a4f4711650b7534ce81083d4942dd8d2da156668b30db23431ce72ea0c7494e295521e6c4ce94d0fa8289e9252f431c9d0892b481043d3d1c41029481e97a6a4859032ba43c4a899a2ea69550949a68f8a1a4616a569da01c4450da274448612dc27d073b4534c71235d46693924a2b52d)
(br 208
(k 9 25 0x21c796344f8693522ac4088a2061e81ac791120d54508397a3e89509e9464684f8c715e1f52f2ba1b61065195d22e66897876a869684a58527643ca392f031d1711206a7a2546b95d352204469452dc33245ca69631465e89e92b14d1ae5b8bd3b4515591121857506344685b8fa5b41ea5217abe8cd21e2545a86390b12936d2d2ba40c2f4892caa6b3a097917084ed0f2c881f54d4140ef1b64692d0b542c35c6d9da1224a893aba40d4d14d4157922a1ce4a4c28b50db2464ec969752ca518638db4bc31db50bd0b44a52b0b297a146638e315e2ec5951b122828664a319c1de6d8e322a1ce978d21b64f89482d2362b2a39b50fa25617a94aa6054978ba9de11a2f54d0a31b65d8469a625402d13e39c938da0c4bd18e184a6a0a1652f44f4bb0d64bc2ed0512638cda8ef22a2296e11f2f448c8294e28a4143489339c48cd7145534698e308f8fa4f4488932f204444976184599b519a4bc4aaba1ae13d0c25e9b609336c8fa9a3344a87d0ce57495a0e27a25e565051662d43e8610d281a721de4e40ef4bc54d13256a298e2526b89c94629ac28f70ed5d44a51505ba5e28c9c9a616d0eea291520a8b9030bc9daae83499a4b4ad)
(k 9 27 0x1255948286931a5546d0828d22ec208a30bd0841e8d71a62d444a725f4494448fa0d28392d0b74540f735c2107a414919da0db1da5e8f22744f461060c5d86552f34d8913d5d4ce9da55c308af22a4949c8348b70c2274c71c41143b4692b41b455d390c22d4838ad07a34d791253341769c89c97a0f41085b84e87a3bc298b316a31c4982d1a40972d43696e1f46391f16e2ec3d25e0c40e82d0f24ac3e97a24c4949f20a6d86d8971c624c2ad1b24e2bc308d711a2d44508d08f1b43505b98e36c6b8bb25e7385e8ef1ce414414931563380b713e1f4c68d7266074699b6b296d35a5f49c89785a39c828d238807a3ecbd13e2ecce97f11249c3083525e5e4ca97d13a1c4db41c16a5f4a296e23d170c48aa9ae5b9da0c71c65b86b97a3b431cbb0c744c46c9190727269877a4a18eca89f8bb2368b87392f24a2750525a568928ad33418e2ec8d16d2f44e4498f235c39cad0e24b42b4ab88d17a41ced28d29)))
(br 72
(k 9 31 0x56b1210e348933426d45e9aa6348b84d27a2640a2be86908931c4c836d3d3425ea921895e4a522a1c424c1a4d53421ee1aa5e83548c21c524bd5142921c91a072518184d50d26d892a7a0970fa39c3f88f5245f8db28a0f72f48d15e38c558128ca4f45a93207a24abc94a1aa39c7111b5546251559412508b48cce87d31a858ad1566d45288923e28c2b4e71b65b4bd1255151912314a9c8144bd1231a45944e41053d36c9797d16548c36cb326428cbb0bd24c5945d88f29225c2f463ace554da9aa29431c9c8e214a38c5eb1a1562f45d9391b62951907db425685e8ad24a2943e9128284bd4501b52b515892962d4288610fa49c99825e5288d04d2460f44795a13e6b8d210e368611b51442ec1453b354354410fa0da55808a0a9c84e4d508f1aa979450fa9682097d2da594ae9330c24ec6a946189134691369c90535a2948383d0fe22c418a30fa654049850ce5f4b69650421443097a01c97a2945591e9e817aa290530a5f4b696525a4f451b421f45691235a624be94515a38c8d84107a1b43e8a31563547107d0da2f45290715a354990132a78410fad696d2ea9c851464ed)
(br 140
(k 7 21 0x5597f0bd1dc878564a51052dc2b26a91213a55949050d65494bd42cca8ac92317a5184510f54c5651702897e4c813e4eab22f48795d39c24a638ce32c5b90f1a6674c1883132858b32a645c738c216e45c558990c250c73a5a1aa6b8a48a49aa7686a9051da47c5b9792b45f56d)
(br 164
(k 7 26 0x1ae2ea041a3656ca58fb2f465a7a58caca16112919792aa2b42cc6b8c722e6a8659531b62645197924641cab0d527c4f4e71174b431c32d5927439c1ee5ea2e8789e90b4ac0fe5ea9a35cb795511e858452a6754de97931a39c719a50da0f44e92d1662fc668c20ce31c6986d9960ce5e9532aa39c1e97913e1ce5697529a355050bf1ee4cc4f88d16a1142f50710b31c166a68c728c286baa5a2569e87b9aa414ed)
(k 9 30 0x2522f404b1f64f88d2ea5748917a6742290327a4a4db13e51c8785f4892f44f54d31a0bd43c4f51f2063dc94aca13a41828d29334598bf42c17a859569284f4bd0d42dc8586510e5346d851354aa842c8929a2ac6da5a14d27a4483545c2ea3548d8ab2521b48917a2361a9da21618e2dc3d09648c558bd0bd43c3347d05a4b48b8ed2aa08836814a1f42131d4d17a48c669291562d4958657042f47695d1aa234ad08939c32c518e72a62b44f8b32ce5b4ce9752aa3b50513225208a42c27e9493e1949189e9ce10e3f841aaa5f8414bf40c5642fd3d45c42c949a61961a64f4b715541492a5620a4945a8e713e48c26a1e0a532cce9291125b4d68d324a5d52d0949965747790320a13455a9a20a5684a4bf3b42dc76aa615627a8b826ca332a39c288ab10e55c259173b489887a3629a43d250b751c1e86588f0fa27d0511b20c5684f92b27e2160f42ac9f5948b95313d39c2dd473121f6ce84eafa4b42d41ea9a29a76843ada29456a52638268c720a16e4e8ad29a5b4329aa21627443c6d29a1f4569053347112506a114e089d13e1a912532c1ea7a4cca18ad13a704aa88f1da85866a5239c4c8111aa1c4d705fa4a3542fc6a86a8ab16e18e69a1641c5a88d9da39c66a8e216564918bf19a4f50f14d54c1da354538650a2654b69594b44e8cd19648c5a8778db2dc739531564f896863851a5a768d51ce246ca8a6b6225a48d0f38a5955512535c14d3dcd50e75545f9671de5b46689d2a63b4d695a1aa5345b94f2a652cba89b0fa34c598cd14648c6595513d43c56a0a1b613e58c6b86dace1ae658b29560429f8a331a216a6a4a0d449507185674a996d1da16e568e74a579)))))))))
(br 80
(br 91
(br 90
(br 94
(k 9 26 0x4e4db0db4bc409c12de4dc9391b0db58425e47c9590713eb289eb828b88bb2a25e22e9d92b13e39c2c87d112664a29915f45958113d4849884087b8b20db564409121451ae49d751241ce24a72092175952c2a881a51524a65444899151342e0a160ba0ba1cc8104a42c1d04f50b1cea882053d33c4f8bb0fa1a424a6d917216604892caa6845c90b826548593129a91833d2f0e71065383497624c4f4f72c229a8b86d8690842541a5171b64842513e13f4f4b589f0d61041285d3025bcd69853220850b2462a8514730832ec39c7f1a65843583f93d1764e49d9b627207f2ec909394f4c715127c778b58631ae4e4638e74bc1f69e92627a1b6638671a628c19d0b06715cb18bb0fa27a128d72726784f5512c226cb187d24227c128bb3dc27a7b8cf1f63bc908e70222ec8f6245350f4f46d87307a1ac3384b13621c4a836a2a44c418a51761516347d13d11e0487f0584bb1543e91314a27a1b4810a442c990a6a7a4544c8730944fa221b61891a61fc6911e5dc46d0b0e619e9c8a314715c832ce27c978f709f3ac27d1104d93e7387d88dace4e4418ce28a9086d84191314634c4999e2369c9212624444c4c894b4bc33d3f07f27c4bc731392228fa5610633c3e9672b234c2943991219c318eb1f6106538e70898fa7b89b07d27c908a312623cbb04490629c9588f0db18c4d8fb1a6174224bb06333c21c5d87f19c4f89ea426ba520591cc1ac3f88f2641cc2d0399ae279150db49c1e8399361145282b87329a3483994621e7583492a0d24383589225212489043c4b87f1a48314e18c4d89f0962941690708a4dc518352221244988f2eced)
(br 118
(k 7 21 0x25230c2b8451c60fe3190b06b8fe1b61f93e13e4d8af9de1a6a6827cc325c2566994d0b221618c5d23649834c730db25c9b8e34ec1b65d8a712625ca986d25e27d170418d32568d9171264dc3892a0fe4e890917041986778bb12e27445c450fe478698398d336c990a30574a47199e0d634c114d713a33c8705925248489)
(k 9 38 0x810db26206a1868b90235c2b8bb27219e6384085212f294210db75436c638859025845d9396b422e4ca8e0ee2081cc590f42048912b4ec204e70aa9e87183f9b631c988090940970fad093104a529611a42ae678630ee4b41e93127249c5d8d71a6102638550a513c450a51b60886daf208a1024eca528a45c96b0a14a5943104527c2046d11745413e40aa22a29089d009c448b2c38870fe0638fe33d2127a564b282529a0d66d4e29bd35acc9a532255ca399531c1691528a5f47b9856846d8b2a4a12428a908e20251a624c7f5842e8091911a666425da135a19e36d2109727c36c95a463428582529a418aa94d28a0253116529a1747d0db21c6905d1ae02d2246d12b0d4b093203f9a630c678a52644d9912c20b4478c72624844e85510e0e82647f13e23c6383d0aa1f4310c304f98e4b8ab8c71cc9187d8ce0ce42cd310b2b436d4b146185604aa9c124a5152b14e1452aa564db2c249456aa214a14b2b46915728e29c6994f20c3399e2ca1d6b08a32a22c2be863a4a8a8568731465644c96527a494e707311f2565942e8cf25e42c758a70d221c319b623c4f88318634c8a9ae29a23e6d8958d74bc5691527e495310ab99e29c2792f0fe2426b86713e112484d326293902948978a5011544ef0d722a1ae1292a031c7f36c9785709e4dc4d8731951dc7046788a28c358da6944382506d1c433d1514e5442a8ef0932741b41d06d23c1b49f14a11f1a4274498a719e34d3d15a3bc4f847c6911492951484294368fa14e2749504fa5246c7791f2261b6216b789493e1146b0c71fc418a311f35c4a86db4a0db5bc5194e0a329cb2a4e13d31c3bc8713e2546b87794645d150930934854b0c30ce28c9d03e92617c8b8431de18c3988304f21c518db0ce1fc970930c734c25cdb0db49c2b8d70db28ccf2040a54f436c4505a1b63e9591a61052113a4c49293929a5944e49514e124a891503a1545188f2ed11)))
(br 78
(k 9 24 0xb322e0f4c72b24b4b29a1262348938ce0da3a83aa2a29c31c678732ca28c918eb176b08388ad17648cb28c619ec28599ae1ae4ac5d99d07508ccc80d14e0d71f44910e224db0478ea1b66b94749466435c6db424c41d53d25a5544adad2a213d1d5210c612622435d5760c1d4ad13d2aa15aaba2e1ae24cb312b12431c568bb0842a29588d35a55d6516436c1d48b90724a36cc70db22aa5863ac629c19ccf0c72b40f4d707d1cc31d272040c336c2041b14f3bc4383d3ac36caf15614c544750fe11a3b8b30e329e29e1e927034a9e308cc91a1254ad211213ec0cc358812b4594c310b43c1a44797608d1844b8fb2b223c06c811561fc0531c1a47d0db48c18331c3f8a315e4bd4f2ae0141b628d5d1840d80da1667829e33d2136ca70870712042b8af1b644c5187d0ea39a2211a067184938ad4a419c5bccc98e5443e8cf444c2888aba02b1d4212b20c749c810b31cc2345784684620420490aae6b8308af1864b8618d729c30c6b892921234318c728a124bb4141c41644ac4acbb1d406c812460d261a2218653861b1a0eac28a7a2a034a292d1ae4a82223892a1de3e87f035976538538e61b4d78578759aeab8ae95a0fa55cb30a72aa468978a70db41caab320ef30d150af59421c6da2e1210ea24c2c89b0e65d8618c61b44a47f1112cc56a5622423cf70db1760fa59961113444578e333ced)
(br 48
(br 136
(br 99
(k 9 27 0x1cd0b594af90515a5a4be9252aa534a3836b5a0ea1684507319e0e68589b10612a19e3a917186438ad12f21639caa8a512a36c9e8d2ae81b4529c6ba8349260b22a88591a0e65e92103487191a20c6d0aa2b41d49724e6943387194a33c5e9474a446c8390b15a2ca4190521e19caf8959b639c7d93716533c4bc5193b0aa2ba899211b669a3e0d228e4689c92a1544e4bd15a8a80da6783a234528a31261c64a86788a1c6aa846a1608a928234c292520a59c6d4a48a82782791e234534951261068a8a51d4164550eb4840507f0d212a0747505a2565689588a4842a836c732f4469760da1d44a81b19f2342352907341467cbd0d31f630c71869096338ae80d92a12a8286d0732f45708d1469b88a8c60e68583499e1062723493613633c8b84f17506c1d5850c608c4a91523c0b29493f2261151d4cf01b42c3183aaaa19e8790e0ea0b40487590b2265e894a565541c46d0d211493038da521c388bb0b31fc5e89b08a52836c878670d66145694d12a3490508d1648a89498f2ca6646659b24a12a8a94d1d41141e97524e454348aa11a5280abd84aca196522a3a8710518ea2a8ef1d62cc51d2f1260cc1a46d08f2b460c8a92a2ee4f50509529424caba3e19e3bce303191e256418871260fe14cbd0bb29441d870db4bc8788ba6ea9893871ade3bc5d91517a22a758cfa0e36c1fd2f1754848d0fb23e4544990f39d4f)
(k 9 29 0x73a3643c898fb0d736c7393f24245c2f8431f630c8981194e8d89b0ea1cceb16f22a7789391523c22a6b8ae4dc45c61a3e24c8587389090618c578a88fe23428c3324667d1b36c0772f51b26e87895a2641c17a8d9f623636cc31d612a106908db2aa534899071d68b86d8571f63ac618a50d22bc8285e8929482487511a11a898eb21e28c9c99f0a32543390526e7782f4571861dc9b0ef21628c758fb1ce30c3483492a1d4229260ae1366b8fb1da114358eb1ce2363f8c30bd2941dc710d71d46d83e85a2784a85907536c4691e5d846cbd12a20c3a93729e1b61d41d4bd2ec4792e2f63bc29cdb25615e9b94f0696143e89312e19c2a8eb0fe0db2ed1714642c939c621e39c9f8a5186272949660552f4918871325943a8770da45c3484525e1769b89316638ccf06317627ac682ec735ec1ccb30cf4e41c4a52aa0872cc234bd08d535290db2fa48c929550db5d4348aa2362568992124a5544505d90b2265e8ee27215c39a2a0bd2ec168cf0d22649198529a454598338c655427a484168cf2f5290b32943b89223644c2d29598524255493a5224c3b9371b410e398db07320c4b9135740e63a88d0fa33d6500947520c75891a421b48f15338cd3))
(br 148
(k 9 32 0x1392ca6344b85994a2b408cc28eb1542bcd712b0f41d4aa93134c34d2d0ef3b4a286992d12e03446945264ab823c499a61f43ac8d27e07563c9399130a0f43487125615f4e4a19450d2b28b1ad220aaa93110b0d2b087d31c1a642cc298e4ac968b31262646195a1a66b83a88d20e1ac4192307a33c4c8959b61126b8759da34c3e95e06db3e42c3984b31cc285919e4fc9592512b2645986395a1d6828710d328c31caf0fa3b42bcd71fc31c568f715e0eb4acd31ce2c2aa8758e751c59cc325c18e3a83a91a2bc7683f9320666ba2e3686d86d9051b477aa211e3bc3f94519e45c6142345531c768ad07a294a88d32ec2ec55c89927554b393b26e5acd68c32c215482b3a4bc2c8750692b4c715554439d850bb634968419661f638c518b333c3682c84f35c35c6395e1769e87b94e27a33cd3051a5a5f4828bb0aa294c292b2a2514739b69085689c8fe1393bc9095717d4acb288322e58c7305e165296859a928e4e49089cac20ec50d532ae7b9070ef0fe6b8fb09720e1ee5199e1764852701cc932ec518a71062cc7d8ae1760da1f4c68d7124438750bb0942ec5514a49c4f07f0da4e42b8db14626490a3e14e27e4b88316624c2ecef22a1b43bca311a3ed1b1650fe51c5694d1ae2349ca5e11f42c36c2baa616742d2f12b3b44ac4ad2f4543ac550898fe21ca386d12620ccf01da564692134c20c3ac8d0ae2644d89f92e2b428cf725e484779ce0cf54c4950b1062ae54d2b0aa216ce88d1a12d27392f13d22a5157d1150d45854712b45c4e5050b0b4ab2819d611249883f9691065682b5454845f44f4b2b4a0da468b0a8e2ca695391ce34a41c7d89b13c584ef0aa2b45dd9d60410b06a2a8b259c1e8890ea2b4979612ca4e54d31cbd)
(k 8 26 0x22891a8a49c9bac21cc9888721e52c9785d9d634c31ccf11229c5a51f1174541d53d1470496352113d3dc2ec9186d9a629c8a8f726e704c8a725e84184197a17a1cc8a92b25c3e9550ea1de569751663dc17aae82ea5a1fc959a12ca454aa93129a6988d3b434c2c2c69392ec36c75165644909172541da1063f9a124633c639a603a4b87524a2b49c8da049cdb534d322a2bc538e32fa1b6678579ce1b42aa859463bc2bd170a564411eb29453dc2f47ba0a35c34c6d8eb29a0e6968e326e4fc254af22e3bc6785908321e4ac569812f43ad453b499)))
(br 54
(br 105
(k 9 26 0x27c494bd42c8f9810c610b25e5e91e24c36ca70bd4542f4cf0734dc718154bd1b64089509dad617a899661b60fa9298e55431c11e5e9b68383dcbd50c59d9128a5a52b286102a3885b022169195124e0db264a894354c1ee42d2b0d24dc93b0a13eb084acf741c159234591262043386d9326782990621654cad00f4692c64b834a966041a5152a24f442c5524e25636c732f44bc52cdb0ae5849b92728e538a1aaa0ba6ba5228e0763ac5bd4728648c468934a4338d715a1aeae90f12a8d8878235452aa35c56a52908102948a736c5789598e4544a48d126484c303f8e650c0408e69e8d60e68988f9b633cc724625e4f831c8f15d27d2506d902a88ae93b08258ca892309e5d44f8562bc2d29596352c4ed8500a94e0ea3f88f9c61043b8af07336c1fccf0569083a88d18e51843c731234bc318e319e35c2787d2cc2be899210660823986b14636c6792e1915944fa4e12b15eaa96324e2b46b88f28e27c41d2f2468a89793126e4f4959472ea0d68a90721e18c6792707348c18c7d1ae5ea221064448d8bd0419b62524488d26e24c0965e8fa254858ab1c64b52b02ba522acb318616b14e9791f0664dc478e628630a888332a219ca396b11f49cb09375540e69789535c4bc4bceb1b649c7b93e0931cc4f943073444388b78ae28c1c48f12a60493a1e13d36c4f86730a5946b90f25a45436d432bced)
(br 83
(k 5 18 0x778d727641c9ba5618c3a8919ce47c878918e64bc858831c633c2b927)
(br 99
(k 9 25 0x890b21d4db0e621e49c9b1130e65a4559372863bd612363ec758aca2e19e498d092f454455811870814949f94513d1a4b392f22a49c898fb2c28583ad894c42a885a562cca9a4a2fece87b8e66a49389590651c2f46048d4e42f4ad0a361433c5796507a12c418fb0a627d610ea2c24dd3107d29e644bc95f106584a19472622b4a29de322aa89b8c39de6189e8acaa6674645451593bc5689ead249c4e5652622b259cb2ac611f30d550f72363bd8539c13e738738ea234c28bd1865853f01d44f083225390c625cce9311020ea615610fa1611d4350958d24b4491390343ec625392c25e84f8e23022249384906325c25829906034c883b1d62e9b615a2d2c49610712343498f029454c28c28fa3329389e87d2f5174a41eeac84087f13e164a28bd09e9022982c91e24c3e8e646c04843caaa1653c3dd2b15a13e174568e20aea384096f33c5744681204b4ada91392563022e9261394a461d1738c1c69ca362788d8468249361fc408951891f4618ae2b42b02f8ea554a28732ae0129587d16127c5687125c2f5750cf2162cd274145642088fa6225e2543d46d1b47c5552b25e4dc838fb15639c3193f0e358c47c4b9391ce20c3192f50c36d9715757c87a7a27e1b69e8fb09e5bc4786333c44c13ccf49426e3a88faaa60c8d92f26219c4fd0f15a32a4f87119e858154cf0e61d44f50b2f416538c20d8313b42c7524a57c559ad1392f41cd050690be5d4b792511e2f4b090b15e6784a1132161289f13625c4788d13938c1d88122e9387d9391ad09e0b4291550923984681a18c0eaaab0a14c2040a4751864b89e97a21617a4ba4a0a693a5212b2045e8558baa5e4687f11e25c4f48306b02420c490d227e39c9509527c204ad45511)
(k 8 28 0xf440842c3a8618971cd8f07a07a9e9750973dc24ced0ee2723e8953ac1f4493ac7393f2421d461861a1e5543acad0aa2344187722e4e44f91228e1025e93923e20cdb07523c0fcab0bd22a218498e213e718498a30974a44188d1da4142f88f33c126958679461452f4a98951de1f50f03d1cc4f8e32aa17c570db1da6b81144b88a91a11a399d60f728ce713e226858fb15623c28c571c6226678958e21d61e84a4bd4fc2f5570d23f82f4a313e156958e349c264468970478ef1128d86da4e1ac8391312e43ced076a428f8831291fc30c7792712e20c9b91112a958ac8ee20a4444b8950673b49b9c61b64ac9192f13639c8982b9f643c759270fe4f81122788335caba2e13622638c770ce18c36c7f12e28c4199e1f67b83bd292b24fcb387322e2ac6b985454af))))
(br 42
(br 99
(k 9 29 0x1ee55d250e234c2ec49c989c623e5e81e92626ebe8bd89288285838c5369455ccf444222604409694945ea562b24689faaa4b441495a1607a3f8e319e2ec4a85d91a25e2f54f01b05255c6189515c1cd75069a3e5ec9592f19eb785d8c615d11591444584f70732de47c908f71765d5250a78ea388828730e224811511021234618491a40ea5dd1128e2ec8785d89e1ce5e8d325e30c8592b25c4945e8692ea2382f42117417682a4e2de2ae989692c2624c08eaa4e0f42e85e8811ccaca9a9e89e89e8399026148596f4447b9a10fa2ec1885d15929a4ac4f80507a1f4ce98520a5e97528a4b4248950440e6234388874446187d0bd1a4408e706920c9694524a0eaaa82aa8888ac28311313524a8a38bd0641748893e2b5151a12242164149709612f25c348ea1641c4c30d31fc0ba908e624e6048d0811f4b78348c30b21f5450348fe42c8b92718656836c754b42be398ce0ba2420a4750f430c63c752ec14c1247d0ea8a8b194d0bb1fc5fc4b83d21c5347310611a7d8299023126a52b0534144545a4491f42b5452f529)
(k 9 31 0x4b87506b10f15623cf70f74e405d3dd2b0594e41ea52102b08758ea20c4f8ad2f425c890388494a4c304788a3483dcbd14e1fc468750d239842cbd53425e6d93d29a6b84684145930c108570e26140522baac93d19ecc98528a0cc3181509215c109b62b42247d05a22e1f44688a1b63485d0399590ba0d2a6a7a48c3e81cd3d4140fa4682927a1a43a87f0730211f47b9055f4478db1062c24988995a9497a22e0832f4db13e2727b85ea0a174619251125382728f86907aac89ca26584bc93122e4b49392323622e418712540ef27e4e5292b241c4f97a1ac3888911a1067387722e1149e8d712a30d152ec3bc2ecef28c3394b21e3ec938898ae23cb387da7a0ee6b82b86b1fcbd04693d2ed0508797a9785e8b7a7a8b89490220a0ce469862263483a91327c53c408750fe4b8e7054cd71d64bc919132f43acc304147c8589ea2a20c7389f1029f82b9c61132f4cf03324ec9c93f11e45c7583d05a16d4d1d41d5052aa2542faa8a7a0694f55d09712a115790bea7a5384782c90612c3483312a12976176618cf0534750fa5da521464095736c28c6ba4222a39c908590d223caa89f28e38d7544436c33c6d8a74a4129150fa0858b26147d9912c229d291d4ae89512f2521a45687529a5844a4348810eaa997513d5744a5230fa19e54cba894afa27d1510b29a3997a0970fe94a421b6484c30590810734aca39610fa54cbd0d20bd1cd2112929a4f8949210752f5850db08a9280c83aa361cc34897af21c41cc9f0b238c44c5e87d13e36ca69272aa1a498902ae81ac7f12328caa8694542264847f0220949186712e1a4678e313e1f575444d3))
(br 99
(k 8 24 0x1c46188132a5f48b88a92a43c5d939095235110295d40685d1112f44446912b17a29a7a19e2942ca6217ac28c4851c8119e43d110a52ec2ed550bd14c6d823ca52c220c398d230cbe8ad0faae83e8710444f4890a50d25549788d2b29088ba5a04a92f4e57525a45d4d0b294d2722ec5701a2b48b82baee4bc5946917a10610267a2a3022728a9ce2426189c95523498830c3d4452909d89b1d638c5588722e9e9550ab4a4574db08626e55c9885d11a54cb099e2522f446976224a6852a5a2b50b02288108236d3d17604505)
(k 9 28 0xd70e21cc528448fa19c224ef2bca295d22a0ab4acbd0bd204aa851a1e0fa22439ca70d64fc778779ee146878398b208aaa9471c642ceb09599e8b86d8d720c5683887a0a306b06b19ceb11e5e8710cf2043ac950949ee6d8af106554718ad25c17a3587310638c69038899059224af14e204349860ba1fc3e94529a27a0832861f49746c13d4d2721da8888f08f234db0484ed36c4a94e10623cc30952568a83f88d26e48ccf20a1614549e8592220d24797a0778db1a48394d0621c4ed20a26c8a87d0c639825c888fa3121f4bd02a414528ad0ba1b61fc828e618c110730c65348914525c1e88f1da2e84b8d20744847f07f1de23c2d8890e61048d0892b41ac3fa0e22a1881f4bd1564158505d08f1a4469ae2bc0f43385d29404f1f4bd1b61fc7192314629c1885315e17c478ae0692f43399e2864186d8e21063186d98605d234594a4bb0678992bc738a72161a45649e9132425346d85920a1c417a9c91208f2f48899e5d8810af30c770950bd1a43b8a71751f4678db0ae0fa9c8a511a20caa8d72cc20c908111214f4b294d081114106c29da264388890b329a224770ba19e454858959da11444c7d193296908768ba05d204469465e81e85eaea484a28469da2c8899212ec1da9e9152424e49192a0ba2052d11130c1fc2263f9472460fecf90b47c3b4f713d2468382052b12a50c3e8a72969781e8c31da074168990d20e64184c8ba1125d8714a42229c946146938419394b4db0228958ae6d9150ed25e3486718633ca685ea221374bd0b0bd0fe5983495a4b84a985252444718ed2bcd3)))))))
(br 81
(br 94
(br 135
(k 7 20 0x10b11134d3733c539232ca414738ed1f614e13c769d619e7b8a692e11e33cb58932463b4bb07585739c5d89318623c7d9111cc2a66190b3bc0e6a98c2159094b389520e5344f55d10215442d1124216527a8593b12a5647515929a49cae89ea224852f11f21629a9e94f184c704d99e3b424cc313734c990eb1862ec1d4c725624c62507272484778a58eb4440c67585718e3085393225e7d8618aea163b49190734d1b)
(br 149
(k 8 18 0xa99072164548990326e2fe6986383f12942c838eb09c9ee46c8189b1fc3dd230c741434c6191b3b44e5312269788587f1665440f84b1060fc7594e236938bb1530974a48289498e1d65384997620e618948c72868583b9562b23dd6b47c444618c79b642c2ad311762369987ba86252d48948aea22455390c34dc08cc71312969389889c86630c4bcdb2664dd750308951295a4989754448d1592ba5d476a0a77ab2aca5219c2643390212c12cac96a2b6618ac9360674bc7d0572ec4a4339da16a614ae93d2b22ed11129137564858c325e2b42d09792e49891234439272ea5ac9d8c32220fe2b87b8671229795716a56c4a51f2621d87790512f0c4859692226389390b40ccf)
(br 76
(k 5 13 0x5719e46cd30d630c2b8e716a2490305a1cc54ca70673dd39)
(br 177
(k 8 24 0x19e09331c4f0932b47d8679ce15931c1916952c33c2b0e61311d44453d25ca883a849a7218e678973dc11e6990526642cac88118e7784e44998e3ec7b84895a26c33d590e62cc4e4c30cf23e2ac4b0f72046b1111de245150f73b41d4558931da46c8584b0fa204738db1fc0fa6394e20e1a66789b1663bc7d91305a39c9b87322a29c918ed0fe0ce7b8c212650d211531ce2ac6d90b20c11e2e8a98ef0b2408ed0e624c7b96a46c53a16494909232260e67393725214c9d8778fe1ce8f8fb11f3dc23c3f8910c66783dd0b24c13609caeb4a12a14c550c66383bc9386b1541cc912ac2527398956c4a424d0b286618739232861fc33cdb0ce0c241cef049024ad84a53d4844891a1564a49089daba36ca9923564bb)
(k 9 26 0x4a4a98928a5b122528a8b4adabf869a9a2521d869a4618649863a6222a7588a840a62ae88d88f44418e1f52903f9de888b32360fe758949ce226829230c723e6d83396a20e22a3c8679de2443091b1d64156115b46ca19331b6778771111b62450716a44c3bd052961de75883a464980e8638750a4a713b0aa1ccb08a9a4626cb287d04786b4a4cc9372b63ac918ab0da26c398ea1de338913dc2b20ae948aa0c41e45d12a1f407531c2b86b19e1cd291845a8910445b4444db1373bca698d16a39c828f72ca48c1909489311f33d650aa3bc3dc6794b5b4ba9150ef6849b83a8eb0d639d4d059226828d091f48c29c6792f22a31d1112210822214b3233c9b92311f164ad8e70f24eca896557447c20c3e99e4cc538f727a1688d8db15611a6793b16a4141e4c70613dc358a98730aa26c36cef174538ac8d348c48cad125390aca0a2042594d21620cbe8db13948c4f491012184624ed40c1ee678eb48424436c174cf0e60ea8f8ef22605676885a2a0ba9181549118c210739de1de42c8311e1cd2911f26e1b6938ef2422724a9072b648d110479de0eca198619e19e1dd0b18648c9b03a98618c4187d0ef39c6d9230ae4ed5902b8aa2544a4e719e2263987d1363f83b89718e3dc445070ae49836cc71291064785707522a1f511061252248839de15939c6b0c70ce3bc2b8e627a908912344f49c91526e5649087f055126948f707741c769230858aa3dc8f24a0fe41c9387d4443bc912acbb)))))
(br 118
(k 8 26 0x10e2c25a8949ae5949390b0cf54c43d571ce252584f70811b67586b8e72bc4bcb293125a1c4b093a19e47873059a227186d9531de39c2489d09d3dd5d0db19e0c45997608896a6988d22c2d46d8ef0bb24c5790b1cea18b092911e54c3995d41c21c4c8810ba2749386b96a2b48385692622c73a3623639c24c4c9ae2444092a09d33c9590b2aa2648d88da0e818125112964ec9e92d2ba19c81825062534ab91b1121d423c679222065686d116204858d32ad2b2624a49e92d2c6136aa8979a62568891b28642c2b8eb10747c45877a1e10f29c47a4225641c3a91b14e1d68790e12f1d4819b625243ca688f2aa4b8878a725427a909ce4bd2b2f64f4889572ce47c439210ae23c9191b2a61cc738931b625c4a4610ef574839ae1615543bd0f2bc5646d91b09d444538cf12e1de8589b10740c29c8d0630843bd292ecc3)
(br 130
(k 9 26 0xd71393bca187f36c9189ecf9ce4ec919ad1ee4686712e11a9b857073a223bc3593b1ee574ac921254879760a99766d8971de8186da162564388b25e0f717640c8d12a19cc28ab12b1ae43ca793924cae85d8f713a38c999de4ec1f45da4e1564bd0b31c35c21cc72b442c36ce317659824cc721638c4485712e1fc759550ce43c738b32040cd1ee4dc8792713a48c8192b0a48589111202410881252468870db3bc36cb325e53836c3e83b44422d291111162292301d21c0745683598e4085686d2341de42cc706b2cc918ce13931c930e32261391ac598bb4ac498db0e744491895a66ac8949250c712c49d112463dc11e9c9761eea889e809534574cd29629a4acad159199234af06d06d39c5d10f2be5444ac77a4e47c8594d1cec28a6a62c489487bab224c8890f1c639c98a4267838d852644e42649521e176888819365644c55115350c4e45d53124a7781deaa8bb3025946791f0cf26c859436b49297d2ea5652b01d4933bc319111392628191b09c9111b4444bb0ef3ac4489ba0621c8d09548c3ad431432064ccdb09726d9905591b2c24e4498ea02423e9e93248c31d4d13d25447d1106d33412c9d57415f4e46d91f2a250c3987792625c858891d636836a0615124ad29763345d0ef15e46c639331ce18e6b92315540c3bccf0951ae9789d94343c43ceb484c3)
(br 136
(k 9 32 0x12f19927243cc19210c6368450e218e4a8af29a4684a8ee1e447c8b11533c2b86388d21c1cc9d30cc28979651d44ad5d09499e5a833c75a0e1dc338572aa46c7d9270fe23621eb095d29a4c4485292aa1f4d30c335c30cae91653cb284992a11e468aa8952ba53c9387321e538e30cd19e29c4e9152aa15ad999d12a35c9394f31c15c830ea40833d211169187784552b13a1de569862444a8a897635c8d8979f6614758931c649c3f8408ea1f4ab0498bb31c4a83bcc71210ce5d84a95e1fc5387d23431c5db0a2423bccf04995722a6395503698ec28672421f4538ea20443ceb0cf0c738c6189d1021dc3387f1532ec458eb12648cad0cf19a2ecb503fa36186459ae13946c8988b1f648c758c3574e702562ea7a2baa698e1025a89391615d31d850c31224a877a861f47581b4ef2345ec958559f69d8e304892b31cd318755418e9593710e49c4b87f14e614698832ce1f45a8ad04a6684bcc724c24e63aa62b21dea194b27a5949392329e33c758b510629c9996739d0b09c99e48466885a564ec204d32361cc484b51212ec1d5530812344a8959ae59852ca721649cc295d11a25c5787d12a1fc668831c61071de42c8988312619a4095d4ac7187d33c598751ce4c85d85d88f2344acaf0c721c5989b16a176618558af1fc25646a5e10e2ed85073a3e1643f92608d1565d9de0e217629c8d2421767784a8fe26c5a95135c1644e4398da4884986391a4e4438ab34c2d4858e31266795d13905308a3bc9c98d10e34d590da1764e8b313624e578679221a6a19550ef20e286938e766c2cd2f0cf35c2747d09125408c31c7119e1fc698791221b49311f11a25c4398f2364bc579d63a8258a7106254618e71c619e3bcae87323630cd718e24c30ceb0931d45590214e30c6787d1260b27182caaa12a4195d08d2cc3a8ab264db)
(k 9 29 0x25e186408d715a4e45d88792a48c3084a9ce0c27789106d0891b69182acdb0e61868589b8ab15e67891afa0da33a5638c4ad3b10b43c4e4e70cd20c23e6d9ae1c6308699611ae46cb32640da618ef1ce33c6688929a5955d033cef07336cbe89b1ce29a918710ae6185511e38c4889d069932598ad17631c7524208130c3bd9d1160b42e8cd08a584a687f27203e91a13c7793124e226b1866a166395625e61a1649c4ed0733a584a694323638c759532722595506798e54c41d2d19a1fc3bcab04a50c204930ab22cad033a16c28cc95e35c5a8259762563bc7b8e31d61565d87f24e3a8b695948410b20457916918778810558c331cb18eb234538cd155484204ad1ae121234678a72ec918b539c0d341c1b4ef15e20cb099e35c3e8751ce4c8102958ad3124b4565850ad5344bc2290e4e4cf08134c5d8959230cf54c9912b4843a9662562bc6b8711ee38c1b4750fa1c66784c96616a3348307199e2e8bb0d7484638114bb0d731c4e8638e222c668cf16a49823d1f15c1647188f0e61544e8a701215c908c712130c6690e0552ec678c72ac33c6688f23e3bc9388308399a6b86b98e1cc4bc6b94b1de618ab2041d4ab8ef0ba2ec3f8831560345386b99a2cce736d29)))))
(br 86
(br 118
(k 9 29 0x1430b524235c488610d649c9d87513224c4684997625c559a60932d44889713a4fc579212ae7b90722e39c4385789304e83b2d447a061032bce30933dc2d44c54d1222bc4696626c558b6945059534bb33c1a64991711e1565285999e1a6978e70d33ac1849910221c4faba1ae082828f720e21c5788113e4588785a84915620c2786b332484399a624c1cd070d74fc8d86991624230833a0612f27c839d60ab35c3191152c828779032d2234ae8cf21c19c7588f0b540c2d8ab1362524593a11635c6786111a26cb30409de738988438c6a529090729a5541095e1de5743bd210d722c738af2ecc304a473176498450d342c618949ce33c4f88720a4849786b1747b8e713e2944389324e18c4d87f1160644c8698bb1241e83508a4781cc169326245d9213ac3bc678779ae45c7381e48f3dc3a88708a0cf2ec4b8b312421c35c6313e39c618bb136758d20bb23d0704b90b35c5d8451860c64790707933c4389f4441fc2488b166408698f72ae1d4839112acbd)
(br 130
(k 9 27 0x3a88f07b8fe23c758559c642cbe93e274b592312e24c57cba90e1565d8890c20bb2ac639ae0cd27caf0c72342d61192935a27c4388b12944422d2302306d1a4cd0690894843aaae0c71c4779031765788893a19a2ec8d86693e23c930a88ba24c3a86d24610e3883091a279861c619c24ce72ea18e8192b09d3ac468892041de6648f90330c759171665346b94530a2049915134a264948af12e1862494a4d8ef2163ec818770c230ccc8b30ce1d44388d28a13638c6192919a234c71853dc498a29760cd1269485d0425345288d0ea2245d866a2255831052a522ac4783698e334449171244441b49b1264b89081249299a9497529a2249593128a19c3a90212530aab89301a6bc8b9313324ac30d450b24e99e09d2ec6392209b4a4544286a28930d228abea526944a589061644c098502528ab0839a2228a988c2a72494bb06228a4c8598da12e2eca38f710e39c4f8b30bb544eb0bb2ac5457510205d272236b0a52294408310923ac8b9a531c1cc63889244bd)
(br 136
(k 9 26 0x44c4384b8c70a18ea3ac3ad312a22cd0b04792644c3c8831221dc24c6b09625e4f9a61264587789720e5d97a21e45c4586b52c1265d87924a4a521099334578b50949a64847d8ef20e29a5a94b22a0d666829a638c218c55890a522d48791519a5d84cc669212ed1710b2a24385d85d25e6b845d212bcc30c706b12618e4f84b1532ec41d150292aca597a18e2087590e3ec21c859ae2bc5a8cd1fc18e10e408b31161844188f2460aa4d8710da2bcc327435a1ad4849c8d22dabe9991292048a93109b5343bd5d0815444848d30c31ca50af19aa587f24e25c699c622647a165e97660cb389925e2cc408938da38c2ba2164f89990653c9fa2612944c9b16f4845748131c34d150fb2264885e86725c31c9795e18e1a45d93a2a224a90b621152be6390b17a48c5990e1de1365e90b13aa58778e0aa2274988451766b49c92b2d41022a2908765340ecc720e42c5999a0cd204698ef0bb274274b30bb2ac718bd24c2524d86398653c9593b0ce2444b8bb09d3bcc494b15e5dc5b52f16a45498a2e03a98e4f89096a60c20e4f99a2425d84795619a858aeb1208731c77a72c299e1692be6385d08b07f0ea42ce09950c24549f8792f2638da554554b51292046b931139262494cd2a253450c719312163348d88b12225ca59232a22755d1432a22cc4d8d72164545a9d607f19a2ac758751263bc870c245d8515d2ece7)
(k 9 35 0x2c217a17aba85517a57cc6a7250cb698568418e5ea8a21ca59b119a0c2c0a9a08404916a42c990d2a6912554495693220a568531061112bc81154d544368a89451321d48112f12f2f595098969685170679324c41d4814b41844bccf4844945d817a859a614a42cc715e2d45d923132a68e31ee4848b8cd6242f4398810691d45d8f72425445789114a4691513a0ab0c734ca991b2ce4fc4388b0c749c4986122e0c8a5e5e88b35c3bcbb13a1ae66866a96859070d74845a8278cd17a2ec3bd2128e46c484d710b21ca59390d72d46a5ad1f61ae91889847a166998618614a6392112648c8d94b0fe49c9c8d338c22e27c36a1617a698b08d32a2a19212622644e8e30d32cc669472462945a92d20e5549c9ee0872861849393f23645c718bb42c4e8b5242c286989328e48445cc725c3bcaf06195e2d44b89309f0ce07610e3c86112e41c5a8671740a8c31662342d46390248c4e4a896129a2744096b54c0f4a508a96d31d2d0bd12e498cc95e8995704f9de2ac2f55312e2bc4389b14f4ac2047f12b48c2d53f2ae24a598b08c8aa25285a9267b82d54d24a2166984b9de2754b05aa8a13a5da4228e54c2d42c8c72ce4b4c2a9a2bc4e93122a3dcaba2e09b1125bc6d06917a3f8698f21845a9171f60fe5984093a21c2f431c8130c2ac204b524c1026391a0fe2d48b9272643bca88f713a2d44f89325c534a50a52bd2f147069a5e4ac8114d48c938a8a4247c6383f9c642c5351720e0941752d0454e4cd33c2cc9c84b2d25546b89317651c54ca29550ce6142599122e3dcc71394fc0da639911665545d9853bc16649a5e25e2d49f9ad09259c4e90228a17a97a6216619e7ba9630248cd093905a5f4a69313343345a88b23625c578bb11a2f55139d29))))
(br 71
(br 94
(br 105
(k 9 26 0x28a1635a4918a98c324c4682ecdb33d292661594a52118549c6451f0691764489ca2a83b125949e9512ea1dc3189191a21c368679060bb36c3f8f219e5a8a52fe92841c779064c82521e53909346c7516a4c47d88107650c4ca5e14b4bc919371232ec7d8ab28647c8d8ce0f230c4bcfb1763bc4987314a50c9f0db12f14c9103a8f212430c818ce4dca189ca260ea3685503a9b64189112f0cf48c9f1473ec49440c7da5e2057f0cf07936cbb036d392064bc5d9268da762666b899a1e2ce48c575610118ba25e9186b23e3ec6706716a52835d6120448d8510f05355d19c3f96735c5da3614b4949e8b554c224b29320d731d2911b36c35c7d926858618d72664ec6d887a161b67794d24627a3dc8589354c25c97a9e25e89885a4e28e8f85849133c4bc6ba5215343d591310e64f9da0fe8f88725248c6783f8b2d98768e625c3380ae4988d27619c4b8736ccbb0d99766b8114551d493887a5e272b383c89342c0f22b9221de8a8ac93e2a650cac91324658c9385da5228641824a1e27c125390ed12e49c8995d0eaa689e89ea1e4e4ae9321da48b322ba276878cf0ab3bc4cced0ef45431c89a6e02544d2714719e2ac898fb21e42cb7a5ebf88a93d2ea2cea695d2d29884991324e4cc47cc38fb2d26790b17b5754b02d29625c938bb48511)
(br 99
(k 8 23 0x3bc62d6111750c45c3c89136c4e5330fe28e8189eb2253c15f42d3147c36ce724e43c2444d94713e43d132420672048788313e2ec3a8e719e06726c1747514e40c6d8d70fe0923985905a368368c31ae29c5da0a04b084419220bb174618f29284693912957c4391512950c454e70e749c414fb1de27a12239c43cd7126b294d15f5849b8b514d4c42ed1515f4a50b0d728690a360e7684879152d260414c690ef18622c6da52342be92712915f36d1b12512f4a50b087a4a408488790d21d4ac9252daa691712548489024cdb226949332a626e58cc314e47c318f70d74bc928afa722ba3ec8199e2869d89c9de22e8a92721e838fe45c61830cd742c8791319e41c57cfb05611a9c8c79de0da04842d3d2d4a18a51165d41ccae82c8c61e89e8d71762449b0bb13d42c9709b0cf2ed2709506d1249385d93621c0c89145511)
(k 9 30 0xdb0188ea23444445c839b60340c48d03f95336c8586746c1d50f0a611a0fe49cb389e8ef4a4791114149b82ba8611a839ae08a4f87790b40c27c3a85311a54ccf1ee057444fb111252458aa0924d8890550f446c22d170d64ec1e889a464c448c952723ec174f705d4146242e8a1a7211c1fcef0ee14c3a88911a6d81156104a2543a99124e26c8a931107534ce9da09236c92a423488588912512515c8b92325244415d1b1114cc164228690ac46c3a939312d488d90f0744458f1e4224879162161e827a348ee4d92111a6186183f923272234db0db1de1d4ac96723e44c9093314ec786b9163ec4989b1ee27c732ec33c6da5e19e2b222c8b87314e6d8da0ed19e0d641c2ad1b1de036678731743ec4f89620e9181deb0a3614c3f9b605d22d390790fe4e41a80905626c778ab042889761b69792221e7389909f0962168d93b0ce1acbb27248c8990719e3bc90885a063dcac8aa13e92841c7914e1dc8b91b2b21b49c88e2243f8679321f65287d90b18c3bc870ef1ee294318a710e498859ce0fe244449362361de7691f21640c35c779761ceac88fa7233c1e43bd0b0c61ac67a22484c31111ae41c898fb0ae3dc24ced09f40c6789112e49c3f8a74bcb5)))
(br 97
(br 144
(k 8 26 0x9d12e3ac8286b8c722e1543183691a2d51b15620a5788d8b529443c5299d5648383b5610d226cce85a8c633426cbb0c7234778d48ef29c1ae838cd17633cd316d0d71c52f13e9486b8bb28e39c4093d4941e469849156334468630bb04a4a43195e5d4ae89704f1b413c730bb27c2a89193a0e32bd57102438ed26e1e44093d12a1a4e292913a634da96712e18c0982f08112c2052313e5384a8631a66b80f4bb13a4d83aced2942940484db525d4aa89d2d511)
(br 174
(k 7 20 0x878670e6528c262436852a060da10824ab21e407929c6b90f34ced06d1d41a45508d94519e7689327245c5150524a5d8b683494e5648392f24a21c3193a0c7444ba92528a1244391729a50c3888b1d6408389053343ac0da3a90f34c9905298e3349b113176334ab)
(k 9 26 0x31c85885a2e3bcb50bd98e538538ea0d745c4a4c74541b45aa0614e20622cb527a46ced0ac8c71b44b94d24622c669b618e25c5a9d61d65585385d90b16a9e8e713d50c1289783d1d48388da463bc235511022744f45d8a713a8887793d13e768b4a5a0b55b4222b695f25e1f8630ea1de5785793262498905082a86ab876aea2ac24c5d94e27a6985da8a25e52c6689d18e4c49ca5aea841c8883d4f47796513a1d5170af0ef43ca50af09f3ac348d7176274408971a640c3a91b0ef31cb2a2a4a81cc63a7e0674bcef12f59c265391156748b827cd31290ef4bcc72721cc4e88719a5388b08593e4c49c88d27a1844e9b61de36c8b95e13e828778530e64fc8b82995e2746382ba0a114388ea4949c93124653955226274be91522e114838b523681861d2953422c7789d0812364cca19a628e19caf0c27685a8c72062344b03393725e2048585329c2287796a5347685a93e1da6988b43c27e4085322236c8286922e2c820c3a91714e4bcaba8e21c4f9052c6334ab0aaa5a4f4a517611a09e5d9031de29c4e89f0ea22240888a0e1395942bd3d2644f4d309ca224f51525a2225d4a50a1a5a4f4ed11b14a2745d88d20a27a8893145c956b40c20da9498e52c0e8310ee0c70a736c6d1a620a878779da578368af25e8b85785925c5585590f15e4141844f22c31c6d94b10e5343b8cf1da22cd70a727c124bb02ba524145588b1541766d93f22e13c5288a12e294558eb204414768752741ac4bc9e8d742c678891de2ec4e8409292364f4ed0891da4396a0eb0aa1a4949de1d4468d310e4f42d45798e2744b84caaa2526b8889da2ed1513925e46c5397d22e42ca689f1761844e8979da1766ba06083976638af0db29c408b506140c534828ea2222728d9c616a4f88892f20e7789d14d2621ae699652da2349e9da0e61ae888ed10225d1525599)))
(k 9 32 0x24248c9382651134c25867a1645c8d82fa0638c398911362bcb50932d44889f11629c918779ee40cd321e35c858e71c62428d8972ba4fc8b9da2064a8eb13a1a43a88d20a36c5580963bc829325790f2ba2524692120645c4191106d8ef2bd1f13a25c4089313e2ae40ccf040a4269834cef2068a86d88712633c5589f29c3499a1ae30a0eaae83a8a7ada2d5212ca54c9c84449f4fc4699e1563bd05067a0a818952861ae8d84f907049a0e494750d713e8883c9160fe41ccf1852ac248a712123420a2e8169052346999a1d627c1184f9a62ac9694511aa689093a1054843104593e48877888926236468d325a4a81d4cd84a93e0bc4b83499a88834861494248891112755d36c13c0f43aa2227c27c9114e42c174d309327417c69a36071164da82f29a1fcab09225233cb504a8ef46c36d0713627c6791a10716a4f916769761030ce244cf09616c4b87327e46c7d9171c639c4989b0ef29c33d0b2ba2547586120a36c5594a0d24bc8990324e42c27cdb0b2294294911251b69c89c9de14aa684190e0d34444513655436d1728622a4a43ac811394bc908e339c45c4883394a8d8738612420a539ca3a22578698444d328e1028d88713e13e9283094a6d89d9de50c4d9270e2114a684a9ce3a8738670665342d8631a640c2586d8b2484538872c62944990b10227c6791a10242ca69ae16a87836c8d24a27c7588b0e624c4387108a3bc978a5136124234e724e1650510506da421d40485908a22e27a2226c779272761b68588d92a14e9282d49f244445152ec234106949b611533cbb0bb27c34ca50d31764ec7796a1b69785da2e35c878af41cc7)))
(br 76
(br 97
(k 9 28 0x1c6254388c2112369330ee1123a87922e13c96831a2a578718ef2d4444810eb24c0ab3bc890eaaf8d719e29c0ac91236836a521b67191110e22a4a89494e5791a22a3bc8289314e2045aa060978d64f90f08b33c3a8930c2584778ab1c646c53a161ce45c39c5389f2542550b10b20427c539de0b2828858ef14e4b4498b528656c43a523821de4a906668598af0811c413e35c8d8db11722471a165a86ba064b88793f1ae45c779032361845388d04492e35c632f412529d0b16650c528bd0ea0ea5149719e4555d13d22a4a4448610ea35c678ab10216c9b06d8ef09f1b69493d272538859561de5a86d94a0ea228224db23e27c590ef22c42c6d8612542bc8393b1de81885a9a20e35c7797a16a2527784bc3693322642cada565e833ac226eae81029597aa285eaa619a878750810bd4a49f25a1de5581b52f2a61d49c92340ccf0cf05908218425e2e9291e42297a1d4528a70812548d8979b60b54bc9ca0621e3bccd24cd3)
(br 94
(k 8 23 0x3e9ee21e5984b8418890d610c63116454eb2720f71b45a83b2a641c2293924c46822c871de39c4085a9664d850c8393919139c7b8950872d4349ae4bc468fe12f22222c8133c1da39c9c966256678ef28e1121749b11a2b8888cf1de164671ee3bc2794323e49ca98859262966b9071b61641242e86d14a5348a961286444974a44e46b8812165748188d1b64180fe6ba225144689b0f736c258831cc41c97a1e2522164b88d2462cc83a3625e46cae90324654c6b88d0e647c3190b1ee43d37054d292369792322a49c8891311b222879031b6111534ef11127a679da6981ccd713916119e43d2f0ed42ca39232862521da39a226983b4731ae8186796619e3583b4979a61d8e70ed3ac4493e1de42ca38a2a1e18c8192726e15ca7)
(k 9 30 0x12e184ed0ee47c36ca711a2243f86d95e1da8183f88a0ed16a3993e0d22bca50db24c24a4bc8796624d0b09b4dc2cc4388b23e1fca390f13625e05a5a93e24c5283694e2b8598ef38c35c5389f2c636ca693924e5581b4b096d2aa0d6ac9391360948d9b66146992d0ae24c7193d22a0d60e74a47b94725e34c9694d6b42b86127a4546b90f2bc252739de1296b4718d31ae4549195623423e5791b13938c4992a1b68188794e6685792b1568b83682cc6721c1185f05a1c476902224349250db16640c9e8771123b4698da17417c598b21f69c8349c6222498b09153bcb503f0871ce1dca39572be166279272d49f917206184778710fe5283e86d26c44420c81a1657ca296d1263bc970591161a67189b0ee15327e949331b62346993e1a63389c8ea0f70fd7f08b35c3dd2512e2728786ba2e25ea39032bc36a2d42d87f1ee42c9292f12e34ca393e21638c8114a45c77a6e13e3bc2b89b22e40d0705995e4dc7194e16b07d096614468fb4a4918a51ce3b4a691109b41c49c8b14719c6b84ad271a62946b89b0fc0da668ed29a18897a2e1231b48ba065780b240c9687d1ce3b4af1ae3691511620c492163bc4095667830ab2894a724bc6d11a8284589712a5548794509691510638c4394534c4b89515612e8d9da4e433c452fa5345287d09c99e534459170e63c8e720a1255d)))
(br 89
(k 0 0 0x0)
(br 131
(br 102
(k 5 14 0x1271a44d8c70c21214f4b291a0baa884513d2d43f850d3d20433d1510e888f7)
(br 56
(k 9 25 0x1272943c895a220fa3494d1ce5d83f89e1263bcd30931844a49b0bb22c1fd5709e92d2ec910f723431c9d36c8a8528294831371d41fc9f0c724cbb0bb22c31c2c9222564082289f1b42c2484c72a22948d0469764e81fc4894a204f70bb22e8199e2522221dcab129294bb91711a2548d8679ae39c81a4621c13a3489f0f22542e94d09e2ba248911a6454a293725c33c2ec49c4ccbb33c529231ae3ac399171ce3dc8a90327c2946392e14a6986d93611533c870db274b506b024c679b6c28c4aba22c3186daca27c1a42c92227a818c28622342344f92a0f28a9761b4409da08d0d61dccf13a1d449cc71a6294a682ea2e21c294b527e40c778952bc0949082342ec8310e9087906927492869897204a69394a431c6105d9230ee22c4b86907a1544385d102909261761847508d2564a821d2912e2042ec930b231a4689d0a5102ab93904f2542ac5d84991a2944a8b510295a221652d4678af11a368958ad976584a293719e48c4191b10e22c5586d1021d4484610cf2755d0b78a513c704972ba1843bc4a97627a4a4ac95155c8184e91a1764d8ab3b4c3)
(k 9 27 0x12b12b57ca692f31c40c812ba51c4bcd315e2ecab94d29e44cc72ce8893b10348c31c9f10e25e938c2aa250c4d84692f0fe244a394b1ce40c4d8eb10e27c579de4fc4a51711125e34c408c735c3bc6387389f08b31c2b87324ca193b24e48c8b91b1d622e5d8d71364fcb507f20621c7394312225c9f8a715e176779370e646c4d8eb1027682d457a5639c7d8ab27646c454eb2ce25c5d95d1160969e8ae8a293933c3a85742d99e35c4f8ab2be978aea7618c8d98e0a519e7793d15e46d510368bb0f2948871124ecaf875102575431110ef29c5d93d2ce44c3a95f4fc91891a062862ba5d8ab23624c50c8b111274439030793ac3bca190225c5aa2e22e4a49b08a9de22c4b90317625eae89b3b4c30ed25422c5a87f2ce30c1122b93652c9783f90e1862b25d9d61769183f8d724c15d0313e1865389999e19e9386190217649cab04449ea5667927296574819230ea1dc3f89b1764dc4b8ab12a46cd31291a6092559ee1152ac9111104f0d30fc9314f15c3c8498fe18c4449f035a2e558358790bb13ccf0ab12f33c4f94522e11c4106b4ec4bc4bd113bc27a8893925434cf731cbd)))
(br 93
(k 8 26 0x18619e63aba27c2a9a707f19c3b9ad13a24c3594323630d1330a02a9262ac2562c93a3a82c922126d68491866d84b86722c3e89e8552a21d48a89e8ed1861d4a882922a1e87d0ee564308ba18e5a843ced0a645c564cf1ae46c1ae5758536c6193d13a3c8638612a2274454593344f42e89f0ef5646191a08b12250c47d2b16a9e8610934fc8b90f14d2be4e4af0349864b9271ae1fc1a49f1de27a04452aa20c736c7506d8ea4e88b8ef15e27d15095a7e13c3393713e3bc4e959226454af9173b4950cf11a07d116234248af19ea784f36c33cd71860923b4254d718e3986d8d719e9186189d1b65b44a8cf1e40fc1dcbe9ce0e66385f04a0b41e8452461f43f8971ae33ccd1230e6698052309865543a8cf14a234558590f22e846c6787712a5646995113a494c32d42d4c692927d21)
(k 9 37 0x10b25c9995f10e34c0892327249c8999e0948a8ef19a43c9b91b22e26c2442169486d33c8b849ccf2ac1b45905d0a64989e99a1f610e35d0b454c706d99e3bd0504988a88b1b624d0b0ab3349e98e35c8b9ce18e4a5210d7069262b792136c5655122e6949c93e0d4368cd27a2444b9151062164d8409561f42c89305a4147f0cc92227c279270321249084999a4682c9211d430811a9098e4e82043687513a4842295525627c3098e75833cc70d625c828591262443a8611d6528e307189709121c6692127a19e22cab1741747d091242528c286d2423086d91a1066b86996a14733ca894316a34ca991b1d64fc77a2a16a3f8908ea0da31c778b50e64e95e11f2723bc6b89f0a4298cd08b2748aaba1c63bc4e8b51ce1fc8789f0911d490855a0a1842aca52a235c9504598e21c778ae93f10e33412e6394b27254425c9f2d431c251291ce4585a9de67877a8619e31c4b93a13a6d8678ef12e8b84b8a518e758544cf1f620c468db1de254af0af18429418e9591b05750c4b877aa243c2983d1b627a4a81793e0845295e15e4e866a2e718779ae22e2ea1ccc724cc307904396134c9987910622c6d8698fe26e8a82baa6102938679ce23e9486192e30a4d86da361024e81d92a5a88d1561847184f9d61d425c9322e244ed)))))))))
(br 76
(br 136
(br 117
(k 9 29 0x15522e4e96d27235c144254838e70b745c4f99623427c9497e15e5356d3b42fc8ba6608b2dcaf8b524c2fd4704aa562828ba2a14722a5b9de47c4ac50cb738c1de574ba91b2461b43f8972dca096516a1d43991529a2547682cd2f5250b0519daa9815a1de878e648ca393a4a4518568b50ee958c095e059274598b71460e49f4bca39550874ac7d92326615a8f85ba1e1de578e70ee28d4b12a0b727d6507793a8b8aa92b23648c8f8430ba51c2dc9f0ee4cc8b89514653852a721de2b44f0b315e13c274b70ef2b41665ba9614a9c93324c25642c9d14a2dc97041077a86a497d08a1743287712a1532c27790b2d42749f06325c17e779c61de518a70952dc50c594541164e89511e29c7384aa2e1643bc5b13928c4189596e1062b49f12e3f83bc1049f164249231161dc2e84f0e64e44b8310f228c538b89150f22bc51897106b084512a4698607d1462bc4b94d2821d4479393bc368b51ae2dcab09d0b509d09d5c4911565f94d2524949989b16e091aaa12ea49292745393f15e4cc4a8a19da2ac4d93e17e3f84f10b35c4986108a9292ea234a09530e21743b89530c8fa561269c87536c4bc8387d2863ec898d721e48c8f8db1da2565b9332362ac3a8e30b527c858cb10b1494bc948a722a47c718ab1b63bcb334c25e858aea4644c9f92b27229a2ba5b52b22653c8385188b90b11628c95879205493b415ea494e22648db51d910b25ed4a3e292ac94124a1711de4097d2766a44692b0be9de4bc9290b54c3bca70731044f88d96e45c8fa2a143584c897127e52c9d88fa4a20a1b45912b12420ab0993092164d716d0b29c8b898d5f44e48b94b27ed4858479534454b54a4bd)
(br 105
(br 119
(k 8 29 0x12f27654c8d8ab2862cc899554f450c8d95a22a9592732213e2aca393b19e4ac898b317e1ae2d4d4a5e1a4174ad11a7683686189f24e2ccb888d0ca33d61272948a486d1f411a7692b0fa2725991515627c4185b252288a389393e87847a3e19e4a48d84f8e616a6b8949660e6568ab0d22345247d10425e4ac879550d254c8d89b2d43b4b30fe2bc8f9291561da6b8921152bc3989f146146678ad16427c208310671fc2291f21e21ecc8691ae2b45790504b30c6142527208ab889306d4a42c95d1c41863690f29c2f4a384a5612042050f14e5c42c95d15a5282b88d38c17a76855a3e1f4498a717e27c5692218d0c323c9b9150452048d8e31da568710ad2365f8678ca15c1dc8708336c47c878a72cc43ca5087234610cf14641475)
(k 9 25 0xa9852cad14a8585ba3619e7d83c94e27a8292915644c28e27ca193b5849397d15d09e96e2c8ada2a49c41caf27227d5311f46c5750f11b44c41c9e99e2ba7682450b0748f90710e2a685a7a4a44b89f296504569131255845849c92559c6787d64442c8d12f29648c878879234dc57842ced49c4dd7d082a1ea985aa0e1462d4b1887a7262ca59374f427d2512f24656c8294b15e54c8a8e60c32fc3989b0fa50c6b8b324e2bd1b0a5a7a46c33d153ed4910b11b43c5b8bf13e33c42c678bf23647d3711b60442d2920e44c412f46683ecaf16e44caa9291460ca4084194a09f2f43b9961464d8a715325242c838cf2ba5682b441aa626cb504f9ae55852d2f24e29c85893aa65984e5532765541053d43c4dc568cb0ed35c5588796629c66a920b743c4994914e30c8aa369586b8cb20e33c22cad19a1165592f10744c5784fa1e1945291b1c40fa8d90b19e26c124a709ca3e41826cbd41c1f4750cd2040448daaa16e2043a91b12e1945f8e2236a482dd3910e26c5386d16619c8f1275840ac4687316133c438970ea29c839532441fc5845399a4f85b9392e246cab36c0972cd2b0b314e5785996e58414659a4e1c4415490cd4dc3b8879962fce3))
(br 102
(k 8 19 0xb515e41c6b9430ad1ae18c22c8799e4cc49a16618939c62343e8619131c62344a95e1c6a186b9969589497e03f93e9f8d719e46c7d96e1c6828408539967382750708b38c2ac578c321e35ccf0e32269385591a19e8f86190f50c32d5f071a9282822c630b212e8a8cf0fe17e2aca19c62345c4558e219e8789490f116618bd8d74f4e745c39c24e7184fa5e33c8b95e15e5388d9ae1ce4189ea0e20e1066796a1171fc4d8e319e2748388313e16c8f05794e4546789d10638cfb18524e274718a71565b49495d1028f8958831c624c5a93f1ce47cc30b239c939c6274b889312e4bc8b8b520e584b18831aea185a92942c5044bd5322a22ab086122e29c9382c93a2162743f91f2042723a9562729e88993f12e4a44099e2728d8898c7a52504a985791b2ac4a4a34ac1cc5796115646c4789f99e42cd72dcdb)
(br 174
(k 0 0 0x0)
(br 90
(k 9 29 0x2f404da5261aaa1361fc8589f2f455925282274ac82f5295c493b226146449513d216ec84f52b13eb28aa89d17a8a81b47d8d71b61366589e97a089473b2454594952dc1cc9b9a131a5d4c28793222ac412b223caa86d24ee083bc20aea534ac9552ca9c89722a274949da10b4a4208930d723c4a4ed1de4dc3bd1513a764bf06d2e2594595292fa504ac98d13a2b48a9d929a25635d3733c5c4911026a427c618bf2fe46cb888f0bd19e7d861aa61711fc228c316e1b44a88f13e8b87da8e25e5690f0b7a362369994321e2ca918971863ecd71431ae3ecb315511327420cdb2362366b8a095549c51c933bd610bf1ce0ae6b93327a4ac4b9070cb0db1ac5688b1364f46b88f1563f94711733c8785593e19623cfb13d2cc33cb08b326e46cef0d71151da26c329b611e8389f28e19667867a1e3ecbd0a19de09d3bd1721e25c978a1a6646c5544da0e15a0e8bda8e3ec678d730c4dca19232de1de8a9252ca5544e92b0bf16f3bcc30a327c35c9589d49c5983bd1b24e35cdb0d73ec22c658b31de4f492851a6e7389b89ba2a678518e72ac4546daa685a921061961b627c810354ac4b891274644d70d21942e8410c30944f4950bf6142545686d2563ec3489f1de8a88b84a9b625c4e85f90222c44c9f08149ca985f9de0cb35c4e90f1de27c6d3b445c778db17e4ac4d8fb26632c4506b84d9b694927296454878a51ce46c4548d9de0d635c9507f23c3283693a186558959da22a4ac9b8651562744885732c3bd5342c19461877a16454518910c35c445d2308f3ec13a28d8b1f659d2b11732c28c8b8ef35c5c40fe4f92b2049c86d13a244db33c71)
(k 9 27 0xb250c5b2b41ac9f19e294c30e32dc9787d23624e22e5b99613e5185692619e4d87190f14644c4d89725e49c958cb23659850c15a369de27cc333a4bd0507f16626c528b73ec0fa4f9172ac41c779da0733bcaf92716e46c55917136738718b326648c9c9852360b62cc8d95a1dc52d0715626c6597e11b0da1d4769de32c9589f1662344d8b71460c41da568f2244248ab27a3ec679162560cc598b70ea27c938cf36c2dc2dc7335c061524388b08f22943a9952b45b9052ca0c29e8ab1b6564a684925438c778795d4184b586d96b5d489830a1e1f4184650a723c56818c4e4a74f4898ad21e36847a0e14e7d887a8e05726ccf13e0612b43282d13e0c42c81d0fe2fc2088d34a9486b8b31f60da8790716e17e5d4db19e0ae4bca38ad16c1f4310a708f5248d06725643cbe8ad1f633cc313e1c867846a3e6d44f87d24446c6b8731161226d9270fa23c3282885b1b45b90713e3ec6784a236236a989f17e19425e8d8ae44c8383299e76811a6d8399865044f9de3ec2345712933c5f92720e8a8978c322627cb08ad0db29c8386d86daa615c4f9ae2da7d8cf1e4bd))))))
(br 160
(br 72
(br 94
(k 8 22 0x26c3981b6199474bc8388b14932d3d12619622c8b8f72261a92b20a57435d1f12f33c65a7a6d48123213d4dc4108111656849c611534ac568eb2fe23c4f9712724645aa762de2fa5848f8a3272b695d11ab287d28a10219e5189f0b323c5683f95e45c1d87d8479b62cc3985a99626e758a30cc33c85a761662bc318ad1ce3085997117e4fca393928a104658ad15e45c93171147704be93922e2b8524f722e2bc8d45413e8591720e39c348db0b508f36c31832d3742c838410d228d3d0f7184a994511a2b47583a06a19e2bc1dca3184d5)
(k 9 32 0x12306d9c62344d826ce72d42bd1f12335c4595d12f3bc5693b08f9ce5989f11525c22a9791f1aa22c71a2e11f2d49388d41c15eb289f10e49cd31470d358d3d14611a27c559031464e4568b31de4dc719d60ab3549c891a0625c9e9151de7b97e14515611536d671ee5f85f1c622ca685fa7a55c2ce2945a9b62ac9d88b29a45ca98e32ae75a161d41ae39cb507b93a3b8870da4ac3f8d520e1ee5f85295e48c40ca30e722c2bc558e30b539c4784e9aa25e308a309d2cc4d8899261668584ed652665a4bf9452962acd093909e1844d89320e4f4bf0b525c15e6249d12d5c49ca2a6d885aba15e568232454b339ceb02bc9d17e818eb27c42cd332c09d49c3595e04a1ac89a5e584ab94d23e41c27435a4e0c440aca5a8204cb1161fc1894a5742ac4f0a54e42047512e15642c419462923088d11726c23cd3032d031165a9270c241c4d88d1aa2ac278b89465744b8309a614a9c841cb52726d97e3bc14a2dabe95d2746987d08193a1f4498ea4e47789b11a5341d4af2cc2bc4e95a1962b45195311a36c8b92728e26c7789717e2ca5f48396a4e51512b0752c2408598811644d88188f35c468468da5744bc8191f11a1b4bf94d22625c399a61ae41d1728e1ae57a7a6788b8579b63bc599192561aa9c94d0d54bc2750b27a1de4e4738f7156464959170ba2b45794a1d505))
(br 48
(br 87
(k 8 23 0x3549ca464a44494727222c3ad171de12a3bce711741cad0e728e82823c698cf1c65696e15abf82fc698cb1aa25c8292919e5693d29441c818fb0c639c758839265e8db07795a14a738e31175d4818d30cf16f2f481a462068385eafe14a4a4db13915a5d4819071c66a8b21aa126598b720a2e261815d152f46717117151c6d8a327428e5682f4ad30c51c9d1661cebf9051b63ed4905e8da3545a4598c326656caf95319ed087ba2e1235accd16d19a28c5b917196355291171b64e8ba94b0d6978b592f5f42f45116b0e63544ea0e0cb0ea4e8950448591b5290ce3356512f2524153d1170e696a5615336c22cd51391aa81929196274274b30db1de2dc4e88b4b41aca30d541c698468e717a34c5b9d66b88283f9862344e41dcad24e32c59136206698b58732927787799a0da3348a89d2dc4f43a94a1aa228ba8ce35d55)
(k 9 26 0xc308b10b33c6b8fb09e39c938948ef12a22c959050999021cc478fb27e618fe32c22c234c286d12a3f897a562967796e18627677a0611640c9d03fa862549f8b720632c4689b106274bf55c738d719e1b43a92f0ae274a48e320632c20cbf28ccd12b29483828e6692b50c7d8590ce5344accb20e22e67895ace4cc8f8d73dc4a5390cb2de25e6b88329a2b4aa8c30bf4e4b312b26e2fc6797d06d4a44197a1ae32d451291124545689d1ce17a6b9472d255caa84e94a4b85e8318bd14a30c2fd190ea58c33cb340caa8e328e4a4388ad35436c465171ee1666a84acf72f49c84e9ae47c36c710b72fc2f5030b728640c7f09d1862f4274bf15a5282fcb317a1fc9c8d71064682fcf70bd29450d1f1c65b42dcb322c3dc9b0c31b639c1dcbf0fe22e5e9030b316e30c9729a20d0b0cb1862dc5f9150d740c7190b28c14635cbd116779d60950a32fca50ee2562fc584449025b86191f1b42f4cb0bf38c2dc8f06726c4e448cd52cc2245993d4a42c25b86d4b44e5150d516e42c619060fe2fc7790355423c1fcb72921dc8a8831d43acd70204db33e23cb70e666825e8199e41450c6d26e49c2fd0710622c6b86ba1625c6584596e19e5985f8ef25249c449531ae41c2ea455671f649c8f86d26654ccf2f425e859d617a2fcd52b4d3))
(br 64
(br 102
(k 8 24 0x1ac4f89791e67893a3e22c4b8cb2aa1f47d8659ee41426c659052566b833d1710323c3e87112e4147d8979ee35d5712b09d35cdb11715a30c4f9ce07da5e678d726636cd30d713e1d44e9051cea19ce4dc978f720644c95869a5238ca99270d0a5e4a4cf13625c6b81d0fa22a3893d1b6414ef0cf0ee6a42591f0d65544181d0fa5948b8e707f32c3893d12f35c8297e09f22c224d70891f627443a4e1f43a84f9ee1167784f87d25c1cc4b90634c12e778db16c0da4487517b4a4a9a565b81dea191220c0e83a8e2574584db13a39c2d4b095b26624c4e87f20a30c678d30b716d530ef12c7d847c7796e6b87da9238c1f4619562fc6586b94340ca3)
(br 90
(k 9 25 0x38d43454948db27e22e4fc998e71cc224d702ea522784492e29635d3d1ee16e35d270961065284e8c32ac10e5686b9163dc4b843a8e30c4f99e286a489489d2cc30c6d9234ac535030db0e735c30d2b09640c5994609f36c30d431de40cd302e96e20c34c598e6252958c32f435c4fd1711e2165b85d09e9ae948950cf28c6986b92e24c2dc569c63ac50d130a30eb22c4b86d0fe5f89d835cdb4a4f70d725245ce704f0be514818ab1864dc2dccf24e19e9fa566585183898633c56830cef1ae9993f1d628633c7b94b4ac4a4cb07f2f424c2fc9d22a3bc678891ee5b86d8a2a56698738db52434d030d719e34c5e8950ae2b495a4e13e224739331ee33c4ea46838679150bf1eea389e9ae2f44e8b38b30ca7045e99b24e17417cbf0bf454ba89527a0cea383391e21613c28c7717e23c2b85f0121744a82f9ee13aa59ae1de2529594a16f5951916436c47c2c9434ac4e9a133225419c1505935ca491209d22a6d88f17a22442ccf12b40c2acef16117413eb0a5223e23c5989d48c2244ea2e286738ba9ae0a342c8b8f72557112321633cd692725a534959492da02a4e97d09e224055752b52f)
(k 8 25 0xad1aa4a43544907795a5d4678bf1c64cc2f44f0723541fc679051962dc3e8871b62fc2dc5988717e4cc338cf2f46d34c9383ac890b24cc5f8931c61fcaa90309635c4f8b30ea4b822d752ba5285e88c94ab2847c598da3ec838ef16e39c85895881aca52836a5a3ac6b92928c1645e86d90b25e1b4d307f51c6ba7a03bcc310e27c948db4bc8389734c51a2a0d320c7594516494897a8a38c6787712626c3bc4b02ca7a5988315614a515070ea4b52b09e9462947f0658bd16639c4922c8a84197e5c46a8d713e7b89f91f28e4540bf3549f1ae33c4396328e2b5032a61d644cb29472664f49490b15635d2b0949968b8a1883146294558b31124ac399271aa33c659b61b609f2cc35d2717e679170bf4147386ba863542cc630fe25e41ca993d24e28ca189f0ce1465f96e12f2dd473dc0591067593727c8382d96e354678e722e32c42cb32c65546b4ad1ae1063a93d30c9d)))
(br 56
(k 9 29 0x1d64549e86189487d98638ca59471ee5b9150ee29467867a060772dc558c31261fc5283dd230c35c5032aa2b4bf05f83996e7584fa2a1866a98515640c6592719e6d86197e5f47189320a1fd0319e35c939432fe294b18e712f3dca9881a561ae5b9464e87b85f8b73ac310b719e454839530fa21c7b93d14636c5f9a623e4a412317c038da24c4143b96e39c1b5471053544793a13e188d317e16e6b9390cf13a454948b70820b42d88d2b42dca509f1d42065691657825c579aa228568af22a4a8698cf17e77805923ec297f1ee30c40c478f75c4518890941561ac591cc3294508f1b56505684a16e718670c2a4e1ce2dc9c9031b63b99902530c32d611465156525412711920c6189ca3eb288f06a31638d2b03535c251de54c9b94515a1943699e07b90727c8b99e2866b50b0558cf0d227c8b2724b4a98ad29a5b8858d317e2e86788b84322ce711229453c9586b90634c83865aaa50c1cd1f0592fc1fc6d0e326c38cf70d321c4486536d2910327223e20ca195528e6d833d472aa26cef0cf0ab23c9f09f254174ad11223e554a993b25215c718cb28648cd34544ac698bf0478d350c6d8cf22a38cb0b320ce4a94d12b4bc6584aa0612a73a7a18613e19650c8324e4f435c2504b1dc2dd530252b412c6d1076545c54716416428c4b9961a46b9434ac19ca50590a524e4189f1ae094348512fa097164b71126d82882a1942093a5a86d93905c4db0c46144525e5556502da0622d2b097a568b84192b3bc1266180896e4a8c2971171454730311862dc2887f0ba0ea2588f16a44828c5a90512e2247b87f2ba4fc81aca1b6b0851a6e54cd70310952ba33ce31560240e84516a5680b4a320a4e8718ad2c236c5a82f19e1145588d0425944793d1b4cd)
(br 32
(k 9 24 0x25c2e84a4d32b4aa856966574328568ea166968950daa5a5d4468ef2161745f8b72aa5185eaca0eaa4859a7a10622e758950ee1fc7391914636c7ba2a16e42c7b8a325a45833c8917a4f4af03a822cbf1960e8393ac3ac6507549c1d422c5c4bf524f71711441d4af11217e5547d0bf2343dcb70f717e25627caf1161aa5985791a25ea3865a0a1b645ceb0870ee2ca758cb39c2bcad1030ad2064f8d716622a418970b31ccae8931160e614681a326182ccc309332c56a161ae2cc839270b62b42bc7313e15e658f71161b65f96e2c8518f70b30b315e8c87f03f42c2cd631640fc5197e24e8382bd492323ec7188322e22c49cd551c2bcc30af2dc5699e4e8274d51b63bc5b8cf1a62fc578650fa0092aa32c7583ac7530c3f85122e28e938af2744a8d35242e8451122f4190698c31cc164cf16e0e64b86794619c704bd07313933d190625242166b8bf12a19e30d1f2ce2f4a195559419c5587f16e7b86b91628a248918ec8b0ae2b2847d654e4455551ce106a489c9452b4e30871ee12a3f8cb4dc1c60fe2dcc31ce0d21ccd71271cea18bd2542b85119e554891452da1ae5f8cb0ca4ac4986b94307f41c8316f5c4a3839164c89610818b2584a2a321ce0e4890c316eaaaca08e5984595a0541a42385a4e813c9b9572c609530c731c620c5925a2aa899472924548184524e20e6786196612a50cd31372f465a7a5a8b089b8e31192c29c8b09372dd1528e4acaa8aaa9235c0d24a9120ba224ad04595a33c32c25c731c65789b96e15eb29051d417e16aba0bf254704ad16e5745789219e2dc458bf10648c8f90521625430cb285d0b40b57115a1246d95607424c5b8832d628c28cef20633c288db1432345aa7a07d1de188739560bf114af0a336c36cc303a12e569694a42b45b8bf1161d44188d0a216c3e889274cd)
(k 9 24 0x2562947b8bf27c7b88b28615875a2a1072fc41a06196b18818b72ac2565999e16e13e5fa8e1ee1864549f11aa48658b76142241cc670be18c828b311e28e3e844a0e2fcaf274228952720c43ac1f4658bf27236c2295e13a5984a4af0c4164a509215ec281292a224d509f1c64ac5988311212a5293934c094114eb0fe2dca28312ea30c699ae2665948a9711262945985904a0fa4f857a7a27a458d51065e8095290ee1b6619650274db11640c891362cc38c8f92a2665e8449ee24e29436c93896a380e44a8b2778870890852b16511273877a2a10751c6983698906d0743299e09e618698e611e7786794745c49d5501d0ef2fcb70b08ee8a81b65289d2243919c1b42fc38c9b07433c738b749c778d317a24e2cc590cf1dc1643905945438c950951fc9f01d1161cc49ce708b20e8b8c89270fe8f8c8a52624194390a483a49c9d09d6142e87392a6b89483592b49cd497110e08b9aeda8cf08f30cc283f3123995507316517a6b9120b20871b52f12a2f4a193e23e4f444a9616e7789e99140c8a80e48951c1969594724e48c8aa928596a05b07d5840e59103a2721c61f5611969493e252958189124f44f55d0b09564a4448ef2062fc830cb274cd))))))
(br 176
(br 64
(br 105
(k 9 28 0xc63b4a292d27a454658bf31240c2589784bd4924e54c524cb0d74f49494d2f41ee76a0629c87a162d40fe6b93d25a5544b91b25223c3c85714e43c5b8b524c4145f9de2ba2f45a91928a4b48a8a996e1da418cb0b316a43d49206438294bf1ae1661b49395a206a992d0ad2dc3a9152522065a82b4bd25442d0f0570ed4bcef5dc2f44ccd714ab28a987711640c2787f16a51c5b95609695a2d45b9663bc5f91528e22c3e8a483ea9a12cbd01095a94881aca28a418488ae216c599e8194526622c9e88712e2d452867a263ec7595523650c4a88314e17e4a4a695b12e44c7d95510629453a1628c2f4d716e43cc314918643c5f9151462dc949053344143bd2912a38c539232ba5945190b0ad40c2b4ed0ed50c3e8911962dc9f16314548c8d9151534a44a90f2aa35c538b741c1664389b0e61e42cccb0fa2f440cc30615d4a2881aca244d505fa7a2cc518ab1864a46683396e554418489de14e4f87ba0e0e22f4598a71068a83f96a1863346a92625e2448a88710627c968a72e25548d9da02111959c7d93d25a49c8a92919a9789f33cdb)
(br 117
(k 7 18 0x61116568b71b609d27cc30bf24430cd501a8a291325e454ad5c4bf9252f42e25f8b71f41065f8c325e0c2a18a58fa2864b85692222ace8d551cc34bc610e226c4a8a316e1f4ad8f720a1ee28ccb17e186778599da878919f613a2f43ecc30b72d465a5217e25c2f4b513a1da4f8ab10b2dc2dc54c5a97a45d29059a168183b4b3354d7)
(k 9 29 0x5f8a18b32324e86a9ae23213e594af9151ae2b441d291033eccf0571867186308ca5e32ced0e31da4547d90320ea18658cf24621c458a309e22e5f9530cf35c878fb2dc1fc6184193a12e6b86192f32c25e6588333c33c13c710caa688aa322c65289314312f2fced36cb50928b89254549d94928613e9690729a25e9e876aaa49c8d86d9ae1da5685ba1e5a9293bc33c6103587710655cac99e1de478fb1b65544e94323641c26ca319619e36cab21e19e6b87d097ab232c4992723644c1d4498574a45690f0db30cb70a499e5f99a19635455a0a2aa53833c2dd2927a569065b84f92a26c254bf0a34544a4e308333cef0b759427c7d14710649cdb1431266b8519f61292dc9f96d2065350507d2accd0723b46a94914e2cc3291714a8582cc350c21b43a91514e1f41990b20a2746a8aa8b52fc5692207d9861da4a4318b70c31fc9390335cb51172540732d4cf58c51d1506618649835c351263b4910c242c538d515a1f4bd10519e244569031da3bc4585724e1052b5291c636ca3820a399666b86baca206244308ed24e1c4bf1591daa982fc5b8da414158830f216c8787f0392b49f05b8bf10eaca2a08f12641c9d90321e48c2787112920ca987f1032b41c4572263eccf1c650c126978ad21e4ec3f99613b27cbf0cb1b60ce114ad45c45c418ad13e5b96a06a16a978bf0e21f429c9d0ea1144184894a25ea383696e1222b852a1e16e4f8878d741c9704993a29c6d84b93e6a8b886d0fa1c4328950ea3ec2287f01d27c5a85f8ed35c27d0509d29c32c5f9560bd58ca512535433cb707699e32d0f28c136858e30ad40c20cdb1292d42b45a8e3156114a684f25a5243a93e1b68a8b18fa27e2dcbf10b2542dd0f334f7)))
(br 56
(k 9 35 0x188579aa2dc6187196a13a858569d613a0da5b9da1d41b47692222a49c61aba1864a86591b22642c3b87b8d70af32c468da1eea687b84a4cf2d43289322a4f4ac88a0b532c9514d1da2543e90b38c2fe969235745744a98541415e6787197e6a85a9710d7274ae98613e1965686b96a1dc558569aa454eb45c518d319a15e08a15e368cd6344d89f15615a1ee186578da334be8652742e85789297e4e4668831a66655906bb0a5c4aa94d27266466aca17e3343105d0612bc42c252542553d0ab454414a315922e1b4b512322e1846584f8bf2743dcd511738c34ccf2361554b49e93912a519da8189683a92a12a9e94a1d41196e6bc4f80d12e56c9e84f2664a42e87f2fa0aeb590317e3dc27a6699e24c32915332186455590eb2ac488ae94a13e414d310514a4a85f8479868b838cc32bc614b896a1a619c274bf16e24c5588d1061d45682d51b35c52861122769de08a45c7b8d70ea1ee828eb0cd2bc468931a61ae4a8228f242c9e8b89da1a63389f0949964e44d88d0fa1d4ac8791da25238c2d8671da5b88f27a678650cb2e251c3a8eb1a642c4b8af2944a4c306b96e308184b727a3b461aba16e4e86189d3542d42d4419c63b49e89d12a08a3097e12525a9184525e42c3a8d52ba27230b321395c43b4b522a4f4c28bf24413a1ae978450ca9490b09e40cae8e304a3b4968619aa2caac85b9ee16a8a84a9461ee658679a618642c399651c633c279271292d4768f714634c6587692911e3dc6984f2dc9f0ed2523085aa3217e32c61a721472d4698a311a41447a7a1aa488cd1b4db)
(br 72
(k 9 25 0x7689f0ab1231b63b44995e136538770db19e4589f12e51c03aa49471da3f84591a13e758579a615a859aa1d633d5d1de08589f12e46c9d90322a65945136234a693d27234ced292599050af085a0638c34c9f22e6a8ad0ab3ac59c6b99e14920aa4a065149c94709e28c4b9aa20626d8513e464354d31175c42e87f1663bcf727a454bf06d99e1fc3b8a31de0e4278970c22748380927e3548b90517e03a34c568610ca2fc77ae25285341089f0d24f4528625a812659a362bc3e83693d3b42e257a2a1da4f841c9328c26ccf01a8ae5a834c5751422a3e8bf3dc45c7695a21633c4f93923236c9189315a3b48b08b0741ee5989327a5942b88d13733c6d87b8972948d80e96a1963ac46a2e1a64fc2b87927a36c0d4b50c66b8678fa16a246758ed27c4dc3bcb3236518e60470cf0733dc939a62065783f8c619e8a86612c45c5710e1668583593e1a627c36c859451747d02196a3c85a90b28a4b82e8d20928fa2b9390d61746d0a29a65691e0721f48b87f11a33ca688b03a574859451650945685694511e1f525354bd)
(br 94
(k 8 21 0x1da26c4990b1b630c678f70af2fc3dc7309b4a411ca713358c194971292cc6a875a8a14334c7594514e2521cd0b0a2a368185984b8e60e6a294919e1e43b9372ce7b87ba4a1da2863f8a717e0ed3ac818d61a63b8a29ee0735c5950c31e5152b424c438a38f215a9f94512e4bcfb13303688d95a4b89296e45c919d619e41c4e44bd293dc8d8199da11a7786aa2e15c5b8368d52ea524932bc24651c8b91b68446d6540c2bc9496926616ec69372160853d1255742bc8d87790b4a4438768ef24e598a996e6984b8a724aa29ae15a1666986796e41c9383f94e1668b92320c0a592319c9388e9c8b320a33c6a8f70221041a86192711a3dc978d550ca99372163eca3)
(k 9 26 0x166216658cf5149689b10328c9c8699aa768519861b653835d255f4ca840c9f8490fe22cad22e19e778c314636d4d0599273548c89b1de29c6527a1d630d0510533415a828cd1b635c36c40c8b83a659150ad3b43343503b14d22ccf0cf19a4144e8d710528c7706b0ed2b4438570f230c4796619632a921862cc8b8cf1b64bc438af0f2334bf00ea0a20c9c8a3a9ab292914a19610333cd51862fc33c6a95e16e8287b8ad30a4945f86d99e2ae5b99a4f452481aca0a335433ccd0ca36c758a54a48a88a1ae2fc8586b86b9aa5996328e26c414b70b32b4a99490cb1669c8568653bc2cc5789b1c63bc358fb2166786a8eb30c1862b43bd171da578eb13615e678654a41aa578eb17e518779a61ae2b44789b2e213c698cf16608b2bc2b4cb1861da45cb328a27432ceb2ae1ae519aa45436ca71711950309d17e30c13a768752da1fc2e8fb24624c9e8e322c4d9651ee16e658d30ed33d0f056a526148a8751055549e94919e668da1660eb45caf2a622e6186aa1641c10e29d5334cb186a8f74e4515051391a642c8b90722a2dcdb05b9a629c8a90b20e3dca6873116338699061da2463dcd535c0ad3b47195e3dc838b314e20a6ba060f74e4a694922a5144184597e27a87aca06d90532c618bf4e43593723641c5391529a42c3396321e2dca30a313d41430d4d3bc4dc718f733495)))))
(br 184
(br 56
(br 109
(k 8 24 0x8c8b716e4ea4a5544f8aa943062658650af4a42bc47955106b291b29a0fe274d70ab19a13c468651a64641894d0744b49512918412f2bc9d11a32c6d03395e334c312d1864648f9aa16e7685784b96e2aceb08316e1ee40c4d94d23220ccb1a62541894a2ae28e758832ba24c858d319e3b44f91909e40c8a84a4af13e13cd52fc1a696915244146449652524547682c8c21b53903eccb2dc8f9750949063b51b09499620d4319e4bc1f69f8ef1ee54c858e70ee51c9786712b2065292d494205191290c3175391252fa4b465a9a1da50c9596f22e4bca390b042c73174979471da50d292325f4aa81ad29204968f70831965589d35c4b4929360863288909f119534968a68731ac9509c91b3b4718bf19a32c6192525e031494a191f09e144b68ed25a5543283512535c2fd1b0e613e26c61a72165291b4b5)
(k 9 28 0x21cd50cb3b48a836a1639c4bc5699e52c32c354af3dc3dcab01fcad27cd309f0c432c910ab25427ca30972fc3dc1ac5f89f99e4f94b0871ee33c5f96e2b227e67a5e1ee3ac3ed0b4548d8cb0129ee4484f8cb1865188a8bf1dc3b4658ab23647c7b8e718623c5f92a5a832c618cf15e568579aa1dc978c2186a68a506b90f32c308a51aa2dd4512a454a689125a4648f8610ee27c4b4bf3dcb187b95616a4ad5309b96a2fc55c419964accf10f48c354578464f72526592f44c32c408951ae4985fd4508b4a51b12917e454399c621646ca38e319e2342e97525e1dc898952ba2942d52d29a14b094aea321d4308d530c1964e86128e08c2791b29a20cb689b0e31965a8e72160ea568ab12935c2dced1473544a5150d5244eb45c4ac6b8bf15a11236845d191ae2b53710255432c5ad2b1469687198629a44c5186d10248ccf0cf4e48d9252ca668618af0c328a32ccf11225a188910da22a0a5a4638ca688aa16ac89d33c8b8452d41ee3344f90b48c8989b0fa454718cb25e45caa94559433c8592d26e2bc669ae09f19a1846b99e30c488ad2365f94308f88134c51cf707b95a858619d62168c9aa0d56ac48cf714d196699150ad4e44e48d2a628c57ccf23676a0612f16e535590b53348785a94d30c50c87915106554a594d28c25c618ea16e8d93907199a5685188c99e0c4ed0e71ee5549694a1864b49292b11a2943291512e2fc9c8c20b75343a89312e1fc7b90319e30c928611466b81564ea1675830c859d63b4738cf272115291290c345c928d71395347b95e1da1da9c93b11a2b4448931861d46685fa522bcd30d3244ef))
(br 64
(br 140
(k 8 23 0x8b2b46a96d0c35245f842c328c2768ba8d5594354769491561643e88925cac9150b70599ee6796d0cf2ac294bf15a35c1445285b2260b4c32ca1843dced2742fc328ad244494818ad1aa294288ed29a116ac97a1da2f44f95914615a8a8ba24a4b4ba85e9aa15a758620a74b47b94922a4a9da1fc2e8a30ee0fe6b8ef16e25c0b48914d40c45c6d0ed2fc678a514d30c224c6a4a16629292a2a1da4549f0ed4b456c5f8d32de32a449432ea43ca691714a11242c618bd1944fab22925649d165114b5)
(br 164
(k 8 26 0xb528c9290312f45cad94750c3b4cf0ea1844f867aa630c598ab07f1ce1b4ad0ad26c50c3dc9b3341da54cb795b25a51c97a863349293a25e5384d92b12229c5586595a28c9d8cf38c11433d2f19619e619a614626ca693b0c62f4699aa17a1c68ba361362d4668d345427448897a8e43c8d9151da7783dc2cccf2743b41c96d08a46c1597e1ee558bd0891744a851aea17525a92a2a0ed3acad1151aa6984f04b843a2a1cc1cd0f1da5e89f0ed35c1128d92d1965d450d371c6604978962b42f487a961964e9030bf0ba63473ab2114b50ed0ed2d44a86216f2f48a9171232cc4f8a71562b40e86520606a4e9220559ae43cb525a1d4769171de2cc678971863554d08a89fa3654c2cca99a61d6a297a1d6619552064b44e94d1850b)
(k 9 31 0xed22a0b715a2fc4a4cb25e15a929550742790306b1291063985f1296b4ba89487267428d5510b5643b5030d40e635c56a526185e85e8ba8a8458d709e3288d94325e0db52c5f8cf1669491534c28a32d5919e2dc8188a01d174568352444a81c811534b50ea15a28c61065a525343a8614b44b494894a86528489aa039d251b645c818b52fa6c45fab2252a296d12246c76891a164dc8787312e27c558c32522dd452ae0e4ca8751460445297d725c11451fc3e8d6aca073b5a47c8b9032d4528ed21e35404aaa45442d2d2742d4768b728640c8d8ad1ae34c5e97509e534489150c2554ef0ab0ef2dc5f8ad01d174ba92f07d5944a84515949455c3e97f27e9695d21e01d1854d3344a40d711636a8a0da568a72ba5e89513e2aca692d24a28c3dc33c672fa25c2f4b71ce45cca8259da16eb292d0c3554a682f82a05a194d70f720c6b50f0672540e4258b21591945115a5a89292d294614d515506d564594c31ae3543093a05b85a8a336c50ce75552925e17f2dcca93f5947b8cf1594948795d25a25445d4d2066685e81b451872668a515617430936196274878f72ba4949695928a29c1c9031562d44a8ed15a33c12e1697a1641085e8a31946a8334b717a3e85a8621d64d87569416a9489499626c3a89536229c2e8ad12f454564d51da2f425d4529ab68668d31864a43a8ac8ba2b45e8ac93a1846b91b3bc89)))
(k 9 31 0x858454f71a623c15a8589f2a61fced0d34dcbd1c626e5f86514e2ac2f45f8651b62ac3e89f35434c4683929a38c558ed28c4546a8e727e29a7688aa4a5a48b95e28a0cd1b42cd089f1ce4dcc69b510e6454504a1b639d397049792517e0d4288692d448c7692559434c578ea1392f49b08ba8a6445f8752caaa818855aba2b52d0b50094bd2de0e4b517eb28e312e184538af156234d098d09f0c224d452fa1c651cd50cb1d41d45fa0601aa16e888aa8a2ac7197d2cc2fc65a2e2fa634ad524147524af3822ccae86aa8a15a3b42b88b29646caa8eb0f72fc15a1603a5a825a4a4549d0610756447694a0cca725e9692165243a95525a45c738a53bc454a4836ccb13e4946785125e184538b32060941a87d514495b50972925f86d1362927781c8612764dca48ed25a534d30ed194c886593a0ba528756a407f19e2d41b6088d71a63982113e19e738ad2f45391715638c1b44b54d14639c4b9152ba7687694a17a294697440458d0821442fc8a8fa21639c8bb6a15a308859491943a85a4ed27519)))
(br 90
(br 156
(k 1 0 0x11)
(br 56
(k 8 31 0x6d836d4d12e418e62e9471ce2c8a690e1962b88a87327c6181a8429488ab1a2b65289d0870244551911229a768ad12a1965b52d12d38277842ca6b8229a96a06334564b2aea14d3b55506da5232c678e318640c928ef14a6344489d19a254ba9197544aca399521641cea9750b71debe841a9a29aaa88394f17e256b193f2ea5356514d22e878a18cb3b420ca993740c43c9508793f51ce74f413d20c618d317e858cb20e5d4448952da5f4768a99070531152252b15623c1fccb1ce3b52910b24a36c4956340c56b5ac0945)
(br 32
(k 5 17 0xa4a16658ba0942f8b30ee49c3f8312324b4aa8ad1c61e44e865)
(k 9 31 0x7392b19a33cb18d726e32ca68d32669ea9a54c9582d10e0444e82c94a51c6b8bd2be5bc0b2a6a6e28699a1627c624624cb22a112b68d32862ccac89f0db22e1ae5b9150518b29e8b31ce08a4f86bb124adc14a40b250cab9b5296454b2a526a4ba90321e4ac4ea4612905e83a40c95aca33419e30c83564ba881a9a224590e7112878ac93e045251c1089534818d325635c4f8e714a61491aaa0da7684495a4b442c878d72561da9e8559a627c5e8ef2a64544549e8cd17e39c6b8bd1129285ea8e65457d7d14d1961643684526e4b49295aa4842c2f5651b613a8b84509d22a02ab22cac690f05927c1652d1ae654015753522b4b6835d0b3b51908799930a27c9593f2aa49c8f893594be8db1492faab876a2e2ac7189d15a488448919da14942d1731247c9697d2ca2f44f4b297d13e4b46989b92b34a27c96b529489e9de15a10b10643c5285708a2ac36b822545ea7a27c7384f4595949696e17a2b294a2a2448c93b6c429a29a1954906717422902164b29230592dc3dc4493728e4cc8a92d27a9484b49e9154a4d30d316e1b4c294d246254a19156241c84ccef23e4dc9189d072114c492916e29a4a4a195f4f44a4c30cb19aaa8949a61a5c10cd0b72be1a4618d34f48a9550b74b4534ef1da48ca49376c44f45b90322a274b28ed0f227aa18650813bc1c869112d0845cbe9de47ca18b724a16e9185ea6e0e46986b44f8b2948a20ab5245293717a48c1b5290722aa5b8590c4a289b27649d070ed1332924ac9d91f5941c85724e554348ad0ca8d80e65f4bd1a635c318769b62fc2b85f14a47c498ba1dc5683125a1a45589d0ca97815b32d6510b0591ae5ba7a51cba8ad08909d5952520e05939d7d0839b66990302ca1677841c5e9030c69ea2e02ca4a43c69ab29195525a19a1944492d1a60b54d0650878a1b46ac85915a35c8908a5b45ea32408248aa8da0543483913a0940e8352b2164ed28a14421))))
(br 72
(k 8 22 0x1051ee45caf849c3f33c4b8ad0a342cd50c2a498907790b2fc3a91f57452469830996a282bc3dc2fccf48c8f9aa54c48d3f2ea514415691ce3bd251054e42064e9660ca9e85d04bcb3574579992ea414be96d2ca6149993d28a2b4ed08193a5146d8d306a1942e87532a5f4188cb46449447834c758f74949e8af5942b51b0598ae1cc9316551417427c413b41ce47c998769eeba95d2da5146788d4e42ba92a320f75944f8ad2726a97a17a17a4780915e38c568ab2725544943125a354a5)
(k 9 27 0x1468596613f33c4b96e16e3f85b8cb25a9490529a0c42747914e1da5f873a8e7b87b87327c2fc6d1052522acd712b20e534778d730c30d5511f11733c778559291964f95511739c6b8a485d0c235cbf0929968281d489236e088328e074228614f44a81aee0a522542292d0620754d24a0440ea4e8a31c41649f12b13e3bc8b96b2de46cbe9753521143a95529a8286d2dc2b2c288f02a1143e9a50ea6b45f87129a45c4a9552da2522dc3e9471ae45c4a9852249eaca2ca11f2dc8389522e39cc4ab238ca38cf15611e254590e213e5f91b454cd0919ee494a69472de46c448d70da4a4bd0a68d72dc5f92322e5242dd052ca33c1649f11629c768b31532f50f10b2523b45991904aa9ab690f0da2942064ac59a9232d052aa2f4ad09195a4144a94729a54c35cc314e2f46d8b31361c48b9aa18610b49438d4326e54c8d8a30b34ad492ca1ae5b8e09152da4152909d2244d89b90b16d1b425d1516d4a4bd1252862252d0cb15a50c9192b1ae36c7690f4641de2b28c9862fc22d0f2ea256518bd29417aa4a9a05fab22b26591515a4e90f1ae0c4ba94d1da5b47110f22e0c6598d728626c224bd354eb1292b225a246a49055346589f2ca4f427aba9070624a4bd10745425242d593125549689f15a4146d054c894a54313d25a3888295946415c4ad0b19e4b4b289f3b42169e92d0326343895920a0c4ae94a11217e42d4917a414d5033d8d12b3b441c6d524aa8828ed4f4b291519a47c948a51e4d3)))))))
(br 72
(br 94
(br 106
(br 168
(k 8 20 0x15e574c48ea176889411492045f87b9263a26251b21e0ea8f828d412fa43c8db223122ed3102439ca48d717e40c504f7116074b093120a4f87f15a0442ac5f91121e28c35c9307d2bc43c0452729a1041f5253dc184558d717e2bc88a3e07d4cc9f23c5f8db15628c6985d95e24a7b885a0627c4cc931494fc35d2b13125640c9991b4ec47d2f057a923dc49ba20ea408a61c81f430ac247c185912924c41a8ad02215a20c9789c8bb21e1cc498771ee5143f8d71f434c9b2923ec4f8720c21e49881122ccf12716f1a649c3fa8e74443c828e723647c93ad617634c4a93f19e4d86b8cf1442ad4d0ab4ec2aca3a5e24e4bc4b8cb1764ec1c9d112b5f49f1050973dc95a8223e4ac9d8eb0ea4cca49412364987d91f36c89)
(br 178
(k 8 33 0x22d0507533c23cf724a50444c2907f39c0d5310632464a8208953225c42c8d2a0a23c44c9187717e32c928d714c2247d11a57445d89091a8e224ae8bf25e1c83a83917e9881c94117e624b883ba5e4993e07b9761e4d30fe49d1f08297624c6d8811ee1a41a92e184164b081d0615d4d289187242c525913122c29294d1895740c214ae209742c6986256b11a498bb4c4a310b11e0520ea3e9ee22c2c8bf10b4ec3dca3a722465c59d0d724c5b51f10b0ea98815c3a8891f52716d11f34d410730ea20c8d0a79135f40e92523e5042c8fe558a488987948c4387736a67c6d8973dc52505106234698458fe1364992f2fa1f43dd750d733c505675849591b21e494a680f5330da9888bb120bb57cb68f764444c9291b5c43dc9c9712365a4959912fa59c829d131245d8d0b6b221a69892747caf)
(k 9 26 0x34222ca592f0ce2fc2625d95e0db2ecd30af20c658318bb15e4bc6388711632ccf0ad2c27b8c6a4e26233c2e8bb1f417e24e9882541d47c20d436849d9460e71172ec828931ae2fc6db4216734dc905d8fa9383e9ee21e4aa660d311a1a5a125c414b095d24a39c9d92f22e1fc19ed0a4e3424a88b9310e61fc971a1534c8b6a2222221eed08bb22e24d6102915402436a821765243d029634494411a525449539048cf7206615a122e24c998410c214c8d913091ac2eaa9a36ac88d09711f4535310a38cf27c558d71ce5244b9310cf31c9794b1b617639ca31312be75aba34249ca08209a650cb6a3e3a86d4444929312ac7511f34c5f877106164d0898892a222fc20da112634231c444bb296262a99031b6175a30f219e39c5f8b21b55753b0cf5247b94651428c5349328a4fc7382c8d08fe28cbb2763dcad0415316849d8511b51d59142c2d65587ba461a4685710971ee5d8b88d312c41cab19e20c46cbb21eb687d0a09eea495f0bb5a4a693924aa38678b89eed28b69270d72da43da11f6ad87b87b86d41439049cab3dc91891976998698f70963ec348870da2ce9395a12527c7392350c45c5d99136c34c27c67b424985d8eb22e20c7394310e2ac49927171494b58db0728f844c6dae22aca69331713dc319272d20e58d12f1ae4ac34222ca388f23ea299d27e43c1d5255c47041c96d65434d9912f11b5c4caade156b484aa9a4ed0b1410612da3ac558369ee1a43f94d51c1c89532242c499a56d489)))
(br 101
(br 99
(k 9 25 0xc2266738bb0634ec27d270754442724c49b23646493073a2a3f8af851a325b44554315a09b3dd17087926888a507d27c39d274bc1ce22a978a327a5c51b107444a18be94d3dc4bd0311615a4aca189f45c46c39d194ec594739330db4c48d91514335c5d51717656c5053d49ced0932663dc5590f0fe1a44f9a62922268aa2a978ba1f54123628adb825e989da568a08821b45fd3305d15a27c498e09da624e29b7352ba85d86a09eace0eac617626240d7d2c6d0846d6334266ca49451769d804298a9a3a88b9493425a45fa1e1154bd2506b8a493e2e8a524a22e5d8d0a1e4fc2822e95a0d635c479310963488c9dac889b9271464bc6b8bf92727c58c4fa26146198505634ec4fcad0ed09a8c8d086901d61c4b8bf1568a8c3a4a27a24ab19a10f72ec44d171434647db36b084b81a91e2fc3f9b60fe674b38ed26e4fc25e1d45d5043b4ad07f50d2b024ca30e44d85d8be9462e89511525c454928520ba3482e9122ac4c4959da0565d54d0d08c22ca8189b36a3b4a293f2de4089291509712cb508122a3b4ad0a32324548996136c494fb5c40fc278a194619c1ac9793e16a878b7a4e2ec0ce4f8fe0d65582684b8522543b93609628c8995a16a454ae89721e3eca491e21e5fcbf4450b)
(k 9 26 0x35c3f82d4cf0206518a51acbf12e8586992626242d2b10b0cc8b8308cf43c16a979ae39c2b44b8fe0962d4839171ce22c4d8cf1a43b41a4870ad39ceb051a064ac9f94b2de514768a516a19e5988b05aa1628c7690e0a325c930a306a6d825d4539c8b9ee40897a2a1251ae858b09da25e7590327610e36c42cad3dc0c25692622c278bf11b2943dd0f043cb542c438d72221f4278bf11629517043a1645c768e71169b83f90b272444568ed0c239c1c88b97e18c5988b33c40c4bd3722239c5f94611233c7b86d8d21d4498d326c730568499da2264d91b1ce0ba4a8a313f294888e625c919760cf58d0b27235c8a91b1f6254294f721e26c1da2050b19e2944b2d41f4769461670e63dc6b91127a2543b8b31f63b50b2ec43d5d0ed1a43b47b9a619e3dc6ba2e0ea1ac6789c94a438349161462549189b0ea3b4458a52ba2cce71190fe26c599b6478738ed04792e0c6358b18e72261d47f3dc56873a722921fcd32ba0fe9587d9261da36ca32464440ce6ba2e1a6838bf2ac07d91e6984f22a50c33a1645c6785da061ac4b85d87619e5f87f1263ac9f))
(br 81
(br 176
(k 9 25 0xcf11e1f43a89295619e0ea478a08d621c3b9761d6634810999de36c5f893a0e5245589312f46c23d230bb3ec49cf708f4942051503544d630bb12a0d45710503aacaa08479da2268a92508d46c254574e420a4cd2f107444a988d0cf4543b82b96306111963413431a2a50c8111524a4cd130814f42fcab42c685650cf48c4386795a2469c83aa3610e33cbb16518e4f82fc4d0c25289c9130bf3dc7d9071de4984548dae25349e9652722ec559b62c62ec678f70ef20e6385727227c41cab3b42901b48106d0c64787715e2225f9650ea11e4fb1a41c4ccc703089b33c624ed1563125d8db5fc4dc778c6a5e8d84389f2341b4418ae4550b2d62628d8eb12622aa48a522650c222aea9a22a6d867a0a1a652d2308ca069d8ae9372ec42d651433b4454979eeb893d1152462862fc85a4e27c1d47691e0b68882b09e08e5d93709f41c42c8309398e468998bf106558859f624a8989790b46ca5ac611a11eb89150bf5947693323620a9b9074e439057113206678db10e1da478b30ee2165d876a461da4f8818a612f42c9d9031664e41992314316c998db3dc8d8469f619e498779d612633cbf1cc23c638bf2220a67790725e24c24d1b10e1ee9181f4bb0ae6d86395a1050e53913925e4441499e1b633c5f89320479)
(br 190
(k 8 30 0xea5c4d09050426447789f57439d232325046d85d90b4447d15b0ea594a08db11a1a85d1250bb0ab27c678af05d31c7d45415e36c4689f19e3e8fb1a639d5114125e4c4dea660bb2820a497a2a535b111110b1f5a50aea222bc36ccf634174a09253dc678d30ee3bcb193315649ca594f29254447a163ec578a49ee06aa087ba4636c5054d22246d7527a31a1e48994127a104ae9750558fa889da1de3dc444818c721e2cc4452533c9e8889561ee40c91a2a3ec3bc478ab3b41dc54cef1f66d86d8af10e8d87605d39c33c7698d18c3b4a890e2ac469b12165684f89b0ea36c1ac8f2461b631c4ac9f2ac8791115a222578831152cc26e7b9a62563bccf0e718e18e4d8b306da36779da3381e4698ed1d45d89f1f615c27c8d9ce1ac7b897a6e236578830fb2aceb02ed891da34c3bcab05d3dc5789f1f43dd4d09798e27c5794d1ac444cf1f64f493)
(br 204
(k 8 28 0x54d392c649cd49c11ee5a4ba83bc55a62769852da15a6393321e6d443d3d20a14d0fa3aa4a31ae894909287318e44c6d939143414610ea6245593d1ee3b5a102918ed89070ed07698e33c4998958c8c85711e48c4f8ab26e2ec174752e21da6a539504116c6887b42174685750ef1d459db53b26a4c29690b3a6249c39d391166149185d46431aa69b523243cb49432ba174d09856244e56d08152442d250814f49990546c4f440850d0b524358d09265c4da88d90b6344f4524752ac42c8f12527a5c53710f1a6216778eb31a1b6578bf2ea2162d65f92627c25c6393d2ac34d374c42bc8d8732ce0a6558c709718e7688d8c73ec3b48b1492ea9bb822a617649d0b09ea1e8d8db11e4dc5589f1643bc6383333d110699312329c9b506a174998c72924948393d6446a42ac638aea5e6943695312349499a322c6a48ecb4264565)
(k 9 25 0x972a649c478ad10e31cd889ea9241c9b98d21e4948d81763dc73164148738fa0d6638a999e0bb635370148fa1cd150730fa25c739da0aa2920d43907d1747512512a2fc4d87515d7118d22c2863bc699272460742a87d1648388b0ea0e48a9251da624b2b422923c84944548d8795d4878b893b57439296076a72574528bf12642d2f276c4876a7a4cc14d0720a5059107507696553433c3527a1f68a87695a1744c5250cf1712ce8585d222234558751ac5058517e2924c4778751da40c9e88fa9a43c9331c758524c73dc262888ad1e45c495aa212542c7b85fb4e15c4985501d0cc9d83ea1e18e4798d2a22c8174c709897131d4d24a8c8978958a895d0c74bc525435c49e90f42c43834263a16678679a621e25e67a9a10318523085a9a3a87ba0e22648c95a229b8978d31b61a6a18a1a1613c3b843926444534279d619e3b497a0e49433d030cf4c4468479561d67382baa1ae224c9992f15a4ac7b8d309344c838aea1e44450d271250fa5b4a093d24e4cd0331d530c72223bcd09da768ea1cc2e92b27a4447783b1662fc7d90f1265d49185f90f3ad310e754412618e76a626981f55f11e09334c8191924ab888710648c838db1ce2c8758d327a4ac5690f2463ec838db29a4154906d22a99a364088593325606d276828149310bb23634c12d3707531d6b171464558a542c534f74944153d052a164cce29a12ea4f4308cf20a14a26e678ab0b3aba5d8f727a9281a067a169888108426e2b5435048382056b20627c958ab3621eeb89c522a504068529152b48da5e21650c639311f62fc8d93d20e414931310722041087d2264545348db824ac8788b057b264ec9593322a22c49a321d43697527a7680ae5d84b9d68587593e22c3bced24e4ec9787590e52c3085d8521da5785d92626e5f8c494f41c27c939a611e25eae8769de67a222820cf0ea2ecb891922a52c9d8724bd25645b5))))
(br 71
(br 90
(k 8 27 0xaf44c9d9331ee33ca69ce5049e93f1f640c33d4908134c8c852c590d307f52459a5e0ab1fd190a4a8ea684cd4968425e559493525357d17112c24a559122321fca0b2213e6782c95127e52815cd718e20c438950892ac698b309629435c639a1166a6a36858448f712533d23026c2aca51ac3f89f12a5c50b07f19e1a60489b4bc2ad150420fe26ce74c415127a21d2542cbb12f58426c1fc1ccbb1162cc31c6b25e85915123504b0a861ce83835c9b92f23e44c8c89f28250c7b9471ac0e4558fe084534bb20e33c44a2e1ce4bc39c7f27a2253908dac26c4be82caa204446c8711943c9d8a98e75c49889eb4207241885a820744c4091160b234c679020b2585070730842ac31887116449da0e73dc9e91510648c5987f112166679170833b44e4951023c8a494b12e4e48a87dac22621e4bb0bb2545d48a8793b417463069a5e3e84a8ab1ae43c8f93128241c5d9131fd11)
(br 105
(k 8 28 0x1b05112f1e52f2220450523e0f42d82e8a61d419e888662ca25e2e9ee039594898f748c2ec270cf2fc9f27a1ee6d8810db2224b83a8fb21c4a86da3624a20649d0b2d24448d888a3e4f447cdb0d61b64443dc7d24621cbb0fe558a784f97618e7b91f29a4f43183505d2aca18831022cc4a8db22c22255a0e0cca5e6d8c6a0a1b4918fb0c621caf08888785d04a2550b1b63dc8b12341ca511312e33c1fcab2b42cc7783b0b647c6b82d95e1f49188993e10527ca286b1ae1a4bb12e23e4bccf05999d2362bc35a5e4d86786718e4c4578d720614c8f91b21e25419c4ba160fca195a23644c8f8970ce5342bd032ac26c818bb1567b81e8a383618e3bca52a633c7b89b24625e899110a627a295030f742c3e8a39562ecdb11122ced)
(k 9 34 0xb31f45c476a727394127a4dca493f22240c558cca3e49c49c1751b26e0844490326677873a4a2fe44c8187d1da7b873a0e45c2a68d8b09b645c8386da064448fa8e0ed39c9391f43caf06d95e7d8738d228685821caf2b42c66d8e60ab39c8308d9ce47c599160e71332461234551b1113bcdb0f7246558430f73ec36c8b03a9362ac158768d61dc3c87f0ab52c7daa61da419032bc8588735c1b61120693d0e722caf222574858fb29414c36c458f72461b6978872bc5297e33c4f81d4928ba1fc398770571ac598578f21de4a8a3a76534a081ac298ea1cd112462224f835c8b33c33c22c5d59c22277a720cf3b44187721e22c7d95a10b24a7790f24645c5688b19e8980d90e10b50c495031565349393927644c8a91f246144a09171da7b8768ab22e136678fb10e8382cd0b0ae544988b2a864e42891b22e5043bc585073b41da558ae93e828988b313e888fa2a617415c839de2cc4cd4110e42cdb2ec3ec44c8b11921621c7391b27a4bc288db3b41d44595e11136c630cf3bc174139030a22229787f19e1ce7688103e15a2591b05313e238999761332b5051150c613c889332063ecaf08a8ea2062e9b60c69e9362164bc27ced1254149d8e71f622c3c8af0af46c27c7312a36c408fa1361cc4f97e0e726c3e8cf25c3ec1ac3191f1024f43a85d22e44c8388d9166d92709e40c2c8ef17e25ca50bb20cc7)))
(k 9 31 0x1b64d9370832ac8184f92e1da318559021065285aa4e3bc1fcbf03ec752ac8791b2bc23e889a6126205230c715e20ccf0a19d6738438fe4549d88311b22a49849a5e0ba9f85fa3e44c7d84f0d32a68192713f26c10e24c8f93b222599de41c17e1369790f20e3099e0d724d1703fa36738a6915143544929ee1a626c6b86724e3ec2782fceb22c8183f90e45c31a6e0aeb1a26a8a1ee2cc739da408839052ec45c9792e22409325e6b8c63dc3b48710b10e4b91708933c3ac830971de21c50c930611da6ba8a10e9b83193619e18c3b8930a621c3bd1b11a5d834c6119e48c758bb09e21cfb13722e5f83c916398898298ed24a41c2189b0c6234338898fe758a50eb39c47cbb0ed4c42ec6b10b0d72244690734c3acfb08922c5f95625e1de4395e0978c6066438670f712c5fa16342698830eb0bf0f726d471a10ccc885d113286a093908953426c7bad62ece70eb10633c97a760bf23e4c4a0a1639d0504ba164bc4388297652889885a5e888858d728626c8a91110e8b87387f1760d63ed0b20a444ab1051ee8788586323249ca187b93607f26ce7043a5e6b8cf01d3bc25cd30bb4ec47cbe9560c68385da1e20ced0611671124c4e70c621c8b31cad)))))
(br 90
(br 118
(k 9 28 0x2c82c82c8888ba19c811c655c9c99e19e73839cf705944c4395612650d0b2b4288db14a0aa2822e8471ce2e84c5791a49e9411314bca89610e346424c5f0971fc698a88db1e40c46985f04433c1d0091441c83294d15a1489d14d03a2a9020e71eea091704b42c348388a525c4584e4cf24c57859a5e2c99612732c49ccf1ce54431cef11250c3889b41c1c49f05585595a2c91b1b627cb087910e4f49c9112ec10633c3f87e0aa49c3c82ac9f0ab34c3f0ab131444e7204128af1032aa4e49f8c732c4484d02e956134449170f24e4c896122221c3901ce3bca99071649ea820248b9912c221c88b320b2c28890425282c8a227a19e2726590722240d416b42b4216659ee1cc9c9915c433cbb23c10331d7f17132c27c5da22144718b09025448c93127a15e39c3585720e17c8f89f0cb5aca988f09f2ec7795615a4453908715a26d2f0ba88599644cab0d28d8a984f91e698194638e26648c89b0fe18c85833072144408a88872c21a4959391564eccb0cb0fe9781c50727c2049d1c60d2a98d336c95)
(br 136
(k 9 32 0xbf13a24c4d8d35f442d1b0722ec3991526e23cca8ef0ae54cb08310bb27d490199b623c4f84d13a075990420120a84795a21610621c4591523c6d86912503a56847a9a1b6b582117644cab0679960cc32c44c3bd4b2ac6d95513a8584f4cb50404267ac20db0c733c34a7a9883494d0a456863a2a0d2ca9530ae0724f90202046309d42cdb32c5d953021c3485108223c92996858cf09a43cc706234c35c5d8eb21e44c9f5942fc658db11e0c6559132a6c2842c9387e0ba3f88f1362bc8791f1762fc779950ae27c5692a13e22a14e6789d2045246916525419c6993923e35c5d9561b631c65a9a1022993711723ca98a495a8383488f176074128ad32a6a4a685508a83932c024ab1761a4a88ba156988408791361a4a99260fa1549d09a10230a8a9512824c40e955176134b28621de36d0710b1f62ac599130bf2543f89317636c9f10b15a1a42a9393524c41294d09a14819d4915a2080aa999150ba544458cf166658db1de27cca83ac6b1962ac539170fe2964e9390e62cc8f0d22ec988a2738b281293d2164a86504217e92834a9a5541a57d0ab6d4c685f4ab5443f85d90e332c28349ce2740e84d0f238804847a1615c3f9610f20a4388e70ba24cc28bb13a134a5)
(k 8 29 0x16104088933c398972624640e8698558939a63ec75a5e2c93d09e2fca506994d081494a542c33c7390e12f2954317522e40c0893112e5849e8650d224c664554350e250d650422249ea8224a1882c8b29b650d7132221e5c55110b39c06aa889d0ca9386dac234ca50528678d242c579271ce3ec8a8b22e8295711441310d42e902102b881219910b1b6204938255945909d1448a821052584188790744649682aa12aca5441c9a11ae08404889062a091561442ca090e6587d8e727a4ac39d231b649c32a723325c4479272a2614698bb2c210b36d1746c08449c9787f1f652831c5594a69c9d94523654c1e56136c2981a4b0871176a09991741748f0658ef1124e44994a7399141c0b195685a7a36c9f8632aa48c4f8e720e454a196113aa48ca82cafa3bc698392ea584839430e7544a695a1561969e89f20e0c66d87f07227495)))
(br 86
(br 103
(k 9 31 0x65927204499b134257496893a820c71a50317610e108658f22bc8393a294a6869a22222bc84eaa213a354638ab2a213a5bca690718e09aa09112f21f66a84d996408721040af1643c8fb1660f4968392942515108118e2691a04d2946a9122468a8526390507a4443483f88f34c205530c75242fc9d09e2243885f8ee0cc23c631f61de4193f0a54ac42c3592d0d22825f83309e1047b9660764d89710305931c2fcb314a4144b91a0d641c208f709e52c828331aa2fc4b84b91a8b82064086328c4b9960e62924697613a17e409112561766a85d8c62cc930d518e57822a638479a6408b30830ee23c8893a25c658af1b4610ef10245c1273543996f22a45cb89752063ec810f22942044d9270f20c425873272444348a51568298e32ca70871461765982c9ee1ee408e711a29c1646712e04192b3dc5588d2ccd30bb1668b85d8f71ae47c989aa29a29a4083383a21e6a89788b9022ac44aba41c23c468ab4e42060d8d50822340690e11e4bc6983f9660e65588791a2048b8d520e2c98e08d14a31c592bc2bc5d8cb24ced)
(br 115
(k 8 20 0x1aa1da22cab12626c2ac6a9960bb3548792f0c610224c559966442ed110bb24e26c3194b4143f93a0769aa5d91a17e38c8c8ab1025449b94a1aa57821cd524a4e49f91b1ee2942995d156a98418b314e2945789b0c61b49f94709624c3b88d1ae4b8a30469052fc559de23c529170ba1c44d89710618c469111840a4870a60870e359d111aa3dc97840a7628a46852b222757906111a8282a82ec59514aea724c4cc87a11c418438f217457413d4520445d19171534c284392a0d625e758ae99626c5d90b20aa09da2223549c8a0a4e1da6844e8331ee4387910b10eae82e97608102415076a3249c3f92d226234a522c1844597d0c610e7684b8b24483b45912a23412a769021027b89da8e44d1502922a3b42948913a26c5347f09d4bc89832ced64447d050531f629476931139454a4a8205d0947692d3bc22cb32acc7)
(br 118
(k 9 35 0x4acd71c648c21e319a612c97882a2e23e12ca390b2a645c8cae234ca688f0e64c48287b9562c8afa2207b87127e18d712624690502447c55b16282998448421aa3490710609e5188883a1e428d5d0d31669784392a638544a19310fe4a82109622e2867589b23234c719070423dc9f831216638b332c1fc8f8ab22648c4fd1707f18c4487910629c8190713f2263dcbb08743c21d5d19623c8b04b8ab176b89172ba614348952a24bc699de10b14e40c8fabe2062586394644c2acf727e43c9182c84d0724388f116156418658870ac718ae90f11e1563188309a35c819a611a7786387f11e21cb320e4080d8638c60e24384387e084c294d20a0c732c38d0516643c41907206644898f71de2ac1ac559a60c65d87a1de22e638b30340f4504875c40d20e8392542e2a091714e444a893117646883831887156638f722e156778a70421294a0f7204294bb1de234164d31c625c818819aa29c5192612f0819aa658c624c31cb31de35c48cd30d6084af)
(k 9 29 0x1511021c94b0e644c958a5111274444d31ee25c449030bb0933bc8d93f2a64ac318af12a31c2042668197e1eea884106a0945292b2a62ec388d32ac2fc639ae0bf2ac5d0ef28250c4a912828a08c732c63418e4495120e55a9a0612fc0d28286331ca68f7126224658af45c09a31c4384115e828bb22245c2a8d7292514bc91a09d0d740c4a9762947188f12e12a24c612f22065186d13620410e2588190224c308e30fe26c829ee12a6988d11f1ee164368d70fe22e9788f2ac38c174bb14a2ac4688f22c2b63195e08115f23e5043f89720e4bc9f91324c8b8a5156818af0bb21c4a97e2048293a054da9a125e0e49f87108213c3c85512a44c22d6b04a2220c20f4699270e61fc4184f204630ba2ec2ac3094a22645c42c63224184558893dc0aa4e8859565e49c8f70fe1cc5d88b1061c48703f8a70e21dc4d87310e5250b15645c8d31c40c189415031ae5350b2be2ac9f9471d62165d8408bb25440c6310354c254af0954455135431d15))))
(br 78
(br 106
(br 93
(k 8 30 0x5f0ae0471d4770d20350be2a95f28611e2925388590e3a82d94621632ca39ee0ee5f8ab14a20c398478e208e1c43b07436c36d4919e1445582b01d22c388a520a1cd510750e247c478570e62942880494e1f49f0751560fc828830e43c81f6519430743e9050f24c4418c622414328c4c4288790fc8da465c42984c4751161f43c9da0c6888579b61ee2468591e0470e4399472168288f14614c989a12e25cc1f8819ee44c7505220c448918f20aea38e708f36c27d374b40fa518532ac2ac150238ee27c7108b11e3484fa8a0c608323d0b111544449451b64392a2160ac1a92601492a3b43c87e22c2a85306a33c478148891061cc3c85312a22c348630e27b857a2628c5f93614e0123b91a08324c11a939430a2459051462bc438299271dc1c43b9960a64488f0391f43985f8498ee11628ca515607e4383ba0a1263e88911e858938fb0fa1444588714a1c43993e11a3c89380e46327c40d0b25459)
(k 9 29 0x8298e51c888db1c69388728a24cb88830cf26c31c81a161da3f831c9f0fe33c71ade35c196a091139c2546b85654419e36c9192520a46d0314128e444a892d26238c236af93f25645c718cf32c4388f0f71dd271261364688b9271030cb49c59cdb12624e76a8243c92830a2246c19635d270963dd310292620e98e5783dcdb0ab2d648c6795127681855ade24e34895ae224c889051d646c46ce31272a27d893a1615e15a922163b48b0af02524a1e4859965283dc4bc8b8f726633caf27624ccb0d242c4684494a23c7588b52c1b6254af0c24145195511e42c4187f1121a47588b03b86349c518ab1066385790e1b64f8a529c1b693823946254528f710640824e5388f21e27ca38479132541847d99e0a329d0503d24c43889a3e226418a50f2638e32865455d02f87d49c3088f0c729c498830ee126528f71021964f87b94b2a20ac888db28621c4991623e5188293309f1569189d8af36c8d88b9c613e5184d92749448ccf1495445c44cc9f4bc19e3e85f136408518b8aaa858a540c49c01d1fcaf36c4f89b116b782acaf14640c28c9f25408e49c3887f0932944788b10636c53829a8621c47c9f136638cf1c6ae97e12622c5287b93e42c4a95d22254c6d8a71d64ac73))
(br 136
(k 9 25 0x15611a19627c27c752bcdb1162cc164cf0bf41449c27c7592a5543c8713b432c731712942fc3988b0c23b48a8d20a736c5997d2563b48b8930eaae86d8898db05541c42ca70741a49b09f39c33d5b0c62627685f8e220e558930632941e4a30ab14c1d43911a1b60a62acbf1961b6768870db39c518b2053164164db414146858fb1de26c3193d20a39c39ccb1564a9760ab13e578cf0e236849c768830f24f4b894919e15e438439761766d85fa2a2548f1262341a8ab0ab0ce10ea189309a1b62c89f17e294a308b17e116468210f21b4068a51da3883388f0ea3b44186105924c5187910e2982bc164a50cf2ec4f8bf09f14c4a91e24c5587a0ab49c719252e24f42ac738bf166859430ab1da498858c20b222ca50ab0fe4a827ca717e2a82ac691c44d8739766598e31d2742c9e8e314648c4193732c469150b622c7d86391f19c87861063996738939de2e248c4f94721e5f84aa0a13e3983387910e234778bf1ce8388a99e1f481)
(k 9 33 0x123081a4a6245794621cce9410d251c068954144948d03088b414a08af29431ca71260b333c919411466744988111a1085c4a3262624298590e20b2349760bb1ce929ae11e1a882a8645c19e235251710e4128150b329449946764e280d33a624288690b2254b3a0a2061a436a8220aa193f030902778a48420592944086a45cbf08f36c102294aa90f126828b328e48c6b81d09b84b48124a2ac42cbf15e15e46a5e518ef12651c31c510d2294cf0c714c234529b620aa185181d14a5d82ac6d19e3889522eb08a98c701c431cdb2fc5d91a5441b6388c711219ca50fa1763a86101491a57840b3a14c47895504504e741c1b639cc7031ca32fca50592925d8951612cc83a360520e231d4114e3ac36c8189f25a2cc8b9550c722e684ae8b339c2acfb1165443c8b20c70f75048192322e7243cac23ac739020ea3689532c27c27c39c6392a0848f8e207a4791b01a1fc1c8510a329431cb314e24c4388d15e0c715e1a4599190af1848a8735847388f10e36812a5d8e2144538af16623c439ae2042ec0cc368691c4578b333c11a5d895164234348b308221c828a70f225457881146225b106304fccb584838af1ae1e48288f17610b3a05294e639192a23ac838af3aa164cc8954bced)))
(br 82
(br 174
(k 9 29 0x20a29cd327a36ca095712f50c34ced0ed19e55c938674e434caa8ed42c34c732cc28d030ef1c43bd37043ca71264c4a68ef2cd1b10325c34c938bf1f65344b90b28e58cab15f1b66584bcdb41c46ca98cf12e57c33c7120e42c4aa2211e9f847c38ccf11251c3890734c819371de9591710b39c47c8187712a27ca195724e4dc83947126444878e71c62247d8eb1da22ca993f22e4acd507795655453857ccb095966158259a60d6438ab2062ea23ca30f27689c8fe156448599261a6a387388f38c23c2049547c2ccaf82c88128c2787f0ee21c3c99e08f46c8b92b22638c7d9270ee5344494328232c4e46336c49c444d321624c878db15c2222ca9794e584a69172822242c8951de44c499431468382cca091132227c8f80925e478290c257d0503294e0ca148350720c6309470ee16429c8920621c898a312633c3c9433541642768f8fb1b641c0a86703a17c951c4444268cda0a1c44142b9472729e9650cb36c838184930fe6a97e6381ac6922211c2c85599e1dc268830360cc46d0b02fc2903997e33c83869126128e22223c83987a1fc0e241c612aa5e4188ee23e2fc2883a1b6419aa111164692546d85f86212c2932219404a4a8c21b6b882c93154441c7509a20c712724656b20a2cc0c630857c732221dc318ef29a2c8310638b242cb094d134328870651d42ac710cf41c27c679070e23bcdb07792a1d4388870b336ced03920ca30592222ac838831aa928074b30841671843a92a40c6788327a2ac829f616b48c858af88f9b645d430cf0711850710739c8d8a0a324f4165251de414419121112ac184d529a0b28282ca0e36c068511f60744186a13e39c0a33b424ce742c8b8eb2a2af88b8b39aa9583889740c57c8199e26e1da6a8fb1261cc8b91b1ce838839a621e5988b9c620ccb023a4e1aa4389f1ce42c8c8ef20a4586986a93959c6d9251de4f48c90529cbb)
(br 74
(k 9 27 0x686635443a9a0d5534f70b326e4f876aa22625386da0e1a65f865a2e2a29593d1de0584bb20698b5a1c4250bb0f436c5d12f6641da129462325586d9392fc8386b4ed4f5651de2caa88b36945449e812a72888638ed29a27cc88bf0c71114c469aca1aa6d951166754166a681a4650b05f83d03d5c45d8670cb634a8a720ce544ab2061a55841ea7a07aca91709ea220521e91942dbd0584db2229c8ed1663bc8b8b2a32c2842c918ab4c42e9991b641cc69bd0cb534e7065aca27a47865976a0824e659da24634cd52560e3156769b607399638c6391f3b5410cb4642ec4f93323223263893a7e4c47d90f4ec408a0979342a38d097145c7782622f867354658b4a1e1ac4089f1de85806ccb0c247851c859aa2eca7027ced10239c8599619653a5e15e39c699170db5850706394618e658811de598c49612e21c45589ca825f85056107a0e42888131a684ca9790ba9ea5a14e0a71c69391732c3f90b28e21645c598eb2fc354af93b28e1fc4493d1da47c858ab4ac2fd07095996888579ce166778198cb15649c27ca31f644c29c558fb1ce4cc9ea361fc3b5070710732ac519aa14632ce31de24e1fd110a70b7a224c45195653459a161b62ac970ab0d6116658b31c646c8391127a8b98eba85185f87a31d05)
(br 64
(k 8 28 0x6986797e41439c8b13e36c1f833cb31de36c888e614639c779d50ea6f51b20e35416625e678f722e41c888d523c4fade24e7d84f10e6793d21622c7b96328e43c8396520a39c3b9a527e4ac8ba9617e818ba92e0db2fceb0c6a5a4141466a9052fcb293d0e30743f87520e0f42914b20623ced08b20c1a6828b78478fb18c718b32061ccc70eb6344155112541c25c6aa222fca70bf1da45c4b94725641c639560e31aa0ab42c29cd513f464bf31c418a30ab44424e6a91118ca883491627c504538639da598739d6156c686394d1aa698a6a066589e807b86a858cf2fcb094d222042049070221a4610611fc0d4971d6ba8d503a23418eba8ba87225c34903232538fb04ad754f41c9560a731c5f83906c194ed0611d467)
(k 9 23 0x6d92323607529cb334a5448b8e72220a476847956106a188d07f3543b40d8e237a63445d751ce6583b4659a645c738711de96833ca31de1443487f0ba29c0a47111634c27ccb2a21aa1e976165146354251a619c779550a21746597911e20c9286509a0f44692d0725f85786a8969761da9891628c9e8698d53ec32c6703391655871063823916578ef13e15c858cf23c4c45d44f4a320a222de9160e4b307683d1112ec5986daf2194cb27a14845d750a34f48292d2fc2720d532c58c8597e2ea598895044e4bc8ef20e5d81ea4a024deb3244427a5f8e2222468c20cf54c768cb1b62fc2e84787a39d5102ed114f4b28d511110566466ced0ca3541c84711a554d69b12322ea9893d4e43552d6944e413d444bf11133c40d4d1960c26d8892ca16676b321469684c54d6c4145511393558d073414ba8c72fc28cab1f619e4597d24a20c8b8419b61942e89c97522438ccb12319e1e88b8ef166464a086506a5f4a688924a2346588b39c123534cb4b43dc8b8712363bc8285711a094ed15322e27c7782b8c215e33c8b0ba116558710cf3ec5f91e16516534c2d8cb1da388831161742bc2eced18c5588d1121dcd55c459))))
(k 9 26 0x9783a8ab27e3ad1721e44c739051a626cab32d2723625c419131a61b645c2190e0ea3892b21e7682826242ba4e1cc879133b47d93e0db13e4ec8990f1ce4cca18ea1da6389b20a5186992f22415d110d20f21cc73a3e28e36c519512222bc4385188749c8b8e729c0ea47c478e72bc398830c615c4583a8f221c878971123fa2251c4587f1ee26c2194310628c698299b64fc878792265aca892b20618d0b0ab14e58c4590f2761a44490348c2bc9189f1ce45ce301c8d338c31ca70fe184bf10b07b91e20c3995617e23c199b61d46d8730ee3ec9693720e14c9c94e24e2f8c613329d5110b15f23e559131061dd2b10b22ea289387512e20c31a062a218c7f10312744c478832ce32c7186310325c3f90e50c23c8388f88f29c3c8538e620c3b8b38c643c3f8bf34c3dc7692b24606948d3f2d60c68883f83e18e899361671b623d2322621c1d45108751cb881441e89b1d4a69411311b696a2e1316951114108e3b4ab12334c6955108da4e50c3f84713641c299ce048d4924ed298d0f48b9410c24c49c96d29a1e443a0a5789680eac493f48d6114114ea385310f12d44c8b9da3ec0ba8bae22463dce71235e415d0e5230a6448b0889a46698a09450a61f469b221da4b88b89f9ee988a39230a65f8575130b24acd69390e218c769314445241d55d11e34c50d231475349881528a828478699da1ee1c4a492d26253c5f93322239c7690707144c1587314c3f8a71c66d84151117b47c6948f87f0e236c1d93729a1e838a660e2448ed093a72c6895a8a4c44ad0f5449f01d4ab0e40a9432721da4f85389f21e46c4b8e718c2161c8ba24ea095120a01c8ea43c278770b68581d07515639c6d8c60ea3288910606327c1885b1f439c5912750430aba0ab4ac6d89f5c43ec9b28cbb06d9172e2504889430a742c3f98e20c658872261e4738ed0c640c81))))))
(br 144
(br 86
(br 118
(k 9 29 0x336979850ab9c63dccb0bca5e5a4a98a315620c5390f11a2f440c638d6758b38b745c1ac59cb724c2de18e758a71de2bc24d170d651d2f2e238c898ab11647831cef1a63dc32c934a43ac6188311628c679531265e4828498eb514898ab3025c4719292d26151f15d06391e20c8f88b14643c30ca73ac5a9131c618e4691910f5b4819230c745c31ccb08b41457871a523bd1b0f70cb13a25c3f8792d27588b1462d4678ef18649c5595735c0c2639532461d69d91313b38d411ee28269839a0a5a45049da0645c2bd2708d1a5750b893e2bc9d0f20c3504da9ad0c72347b8931a645cea8cb06310e5e4758d21d45501c53b504919056142dc6196a03d13ab68d71ee2d52934a0ea52440b1a2824154b0cb1260e66188d0c727cd2871a0613a828818b734c2354b514092b69031d627c27c79232694bd08b85a5049193b1ae1cc618818c621cd6823c9d20632c308d234c3a8af94a11e4984997a0cb5046189218e5187957543)
(br 130
(k 8 22 0x5d4369255d45b8760764e8a091a2d6b68bea522e2d299d125634918658bb5143ed5312528e7587b9265788f0d22a2669030f225c9b8cb2821a65583ec9b8765189588faa29484093a1a61f626e81b363bc61a8a12e2dca39d69787195313a51c948d096e24ca0ad219635c4988798634d550af23e3dc928ef0b73342dcd71765dc948931a6c288f8ef14540c6b8979d638c458bb45c17a7d9371ae28c4586913a1264094719a2ac0ed0326632cc29171333ac71a3612e23c3983892646ca98bb097176468690c628a4dc8d95324632c999171f66185b88720634c459472667583f88b20424c10869206204a38f712e34ce308f1c630c9f09328c30c9d02e88b9de6198533543)
(k 9 31 0x5b88386ba2ea085b8ab24627c5e831a8a5452912912924e38c30d432063bd171463dc5a9ad038a2e669022521762f51735a0c4d08551912fa5b4c706991730c812347249488d2ea5e4575a11415f4438ab0665a48d95113e5289491b38c4f8772a648c8997f2962d4579031d62ac5295d12935cb5a2e5d45e9511ee4b571022e71a864ac8d90f08d2bc5298640c7b8ab0b72f4518d71f6ab85e818eb6a8616e469861a6a5887a563ec4a44a46b8e323e43cc346c50ceb0c3634c29791555a44a4a50bea2ea4845d294b419a838bd27c2f4528f757417a8baea0eb2dc4f93320646c71afe20e38c878971ee2946b9031f6ab8a08bd5ac11a8b8c717a558d205a89d266a091b45d3b05c517504948d725617a8d8fb14634d2f0810e330c539332a22f4878f715d4bcbc85b8c32a23dcd70b72ac7d9962e22bc498698b72921e4730922045d8a28498a29375448f863ade45c6ba5e17a23c6389d0954111732c12c6587f16f0ef2a25044f92741c1fc8d1c6b68a2afe06b4ad5707f0942d64bd6d28e5c4c097f2de55d4f35a28a2744b8a2a5e49c518af634544cd1575a452a520b6ace28a94a0e20eab9711ee43c718d70d732c2d4fb48c5043bd5761419a948949025d52d33c5bd25)))
(br 148
(k 8 34 0x2530c96826d07047976154ab93a0aa25aaa4b4b709a21c328d895624c094a519e3485d99d0ca21c6985296a54c498af1565451b0a53bc1ded8a8a1b452c6b90205b8976c46b852996aa8d315e2ac49c1a47d92e34c27afa134368650794b49f0b716a4ac9e8a524e51ced041cb516e13a5586d13624c1685b94a2bc4fb6239c830ba388be99d24e978658815b42746b8294cb1de5aceb28e23c274c314e164698bb4144bc2742945b9764bc9587d6c4258591a646823cbe96924e39c3f8922da408830be96e39c6115e27c20c578da5e8408409ae174678931de12435cc318e2942c84e93e18420c9712d2ec27cb68591062aa638d30aa469461d446c9193b1c65c4958d30d329ccd)
(br 186
(k 8 27 0x16a5289724a24c5389d9170c60da12e7696a48c35ce70fa5b92f124a99251da4ec8b9471c646c7385314e22c124459171ce1a4b70cb2046b89712c09e5b91a0c232c5d19516e4a8578d341439c3dc758e70af14e6b96e15ec684acaf08412d6307b84f24633c4b15e35c839a60b719e41c5296d186234b89251847398e1e420cb505d4bcbd0af14e1568d8d30d32dc6186920e33c4991e0712824197120a38c4b88f18e35d5506d1250bd31c8f15e2ac4a8e31022063893e28216e096504cf2362869782b9969586991a106aa89f1ce31c2b2504b896316a4f4a518e4ec4b9862546b946196186092678c73524cc9e8979da1673dccb20e958578f246c1eeaca4a2d42d5711055544b89f11e35c59)
(br 118
(k 7 29 0x558cb5042593b22e6b4be95928a30c674b727a5a85a91f33c818d30939036c47591e24c5649705596a6384b8b720c32ca18c711e24c4384e96e63454cbe8b77144a8409ae4f4a30832344b4a515d1aea3825d9d1460d6558d327c3a8e229c578bd)
(k 9 32 0x2da5e84e87d8a3a861cc8989f19617a839331c620431c8339c6988f99e12407a2ec10ab247823c43cbd2f2679471d613e6d93323e9785b88313aca82b24793b37a4f4d297a1248397d1c611e638bb0aa3a82ecdb1ce0d2478a513e1e42a8ba0812d4558af176464a305a946388958cf10641c2c8c70f21d45d83f31a1542485d0e228c8d10f07f51c698478e228c36d0316e2765d8978e70b220c5b96a38cc349466843c2945b93e46c2e8690ab35c20643db128a1b42e96d1ae6184f91a388d301c55925e958692a623c7383d19e28e878a713e6686597a1643a8a19761d628d3724e274b793f2ec27caf0bb51cbe81caba2ac208368cd2dc33461a1e0cd30c510a71a40bb23d531566985d10221e26e184bb2f416e6783497630cb485d17a95854c8d17a2ac7183d0a2164958815241ce274bb1c625e4dcf720634c2a24e95e16e2eccd15665840cae89622c348810a327c7101470ecbb5455f1c63aca79691a654c5594b19a1512ecad8698eb15e52a864cc34d492561c4658d091f4ed1b1591d5250d893a51c2c8751a62ec5e92a828968e32ba35ca384146d8e76747b89530a28ca492d2aa38cbc8a517467a460a1a8a5e8cb0e22ae4e8aa94a25a5a93d45c05b9b641c9d12f31c13a5b8811068b8d706b82a5a89e84189f35a2bc5d93d41ccf0618612348f05585a6585b85a9ae738b689f1764a85d0630aa96e28c6596a48c478fb0c327c2dd2d25e528468bb1c63a8e21961765b97a1ae32c4a9473324ac3356f2a62ac2756b25e5142c8751765b4528bd41435220629446b6251c47822ed893a0f443aaa4144a8519ae3885296f0b223c6b8952a638d430b733a51c718c311e13a5d99a1d4514bd12541)))))
(br 160
(br 64
(br 86
(k 9 28 0x40c33c3d12a32c7d8d728619e5288d0359a62de1a6769de25422a519ae1464583f8819ae9189d30c3bceb0ef4a40ed3bcc325a49c3b5071d638c948ba06b9463b44e8e340c699aa04ea3e1dc1e8952261aa838cf40c699271da4a46b93e1de27cb70d709f3b47d9270b542c468a519e4a46aa7e08b30ce70cb13e49c818cf0d728c738ef4141261b4418ab0921565288b0a51ae1a48f0d74cc3bc5d20e6983f92a21c7397a039d752860acc32fa13c35c7322a5a9070b52dc39d2714a27c1accf17a354414290c217446a2e0968ba5743987f11a57c7790324e47c94aae0e721c8a87f08e0c46b88b0e60f4174c314a235430491862dc950454c350c738ce15d59c4189f1562341894507a76840c5c51530c4f82e9da0ba438d70e6294092b692a5f52f05d06b08f184bea5e8b821d430e70b24f8cb1562dcbe93a2662268b8d72aa2ba7683135aa68738ab1c62dcbe88311623cb505d16e554ae88992a0ba51a0e05b4bca699e13a1b4758fb11659c468cf14a1ccd503494d19c610e68582f9ce2be5b87390614639c5b13e2864588599606150d2b0a18a342c6d0249da20c658bd40c2dc338a321c44d270731ce5a8ab10319616e7185592a20624830ade206a391545c0da21c38cc31741887310b5345a8a54b40ab28ced41c23c8986194a27c54c6d11675842c8f88d1ac279470675bcab8ab10e2d41b52d33c0a41888f8da6aaea6383bc45ccf1fc1dca3038a2e1de678a331c42c8310b48c42d0514d49c5b851cef0ee49cd30a33ec33c4aca1a16818498a335c31c458a320624c998e31a665830ca313e48c6b8cb0c233c1d83fa2e2dc0f53f1063ec4988b39c07a348399861462486d2d4cd)
(k 9 31 0xa398e00ce63a56ba89536232c3a94d294c310635c31cce8511241ea560c42561843b8e731c948ce754cf9b12ae4b434c832e23342948d026eba892528fe2ea75808998e18c6192919c4194a3ac6789241c2682111e24c4d87551c234550a335c1d49728a1b4b701f4972dc12e6d8831c46689799e12c2aa38848d3721647c7686da5238d2b05ba6ece9460e219e1f49707f2541099639c5941b4a30691c4258cb2ac0b408b2dc518670ee0ce63aea1fd2b0b751cb88188ca528518c30ca3bc32d1718e33c558a192aa682547112b2dc518ab20616e758650cf0841247d0cb33419d0b2521152dc6582145c45ca98c728e41d4302a94640c638c319659432a7a6b83392611735c39ca318e2948f2d425c25c438ab04b8732ae3ac1f4c722aba88b0970fb2946711a464b70950143dda90cb26c2ac4b0699ae18e529a90c61345b89b23c4904b1b43a9711065e851c2f4c71266c42f52f2dc838e719617c768c338a1543884b11e26c2dcab0ea534196559ae146aa8ba0cd30c298fb11e3b4758671160f4838cb1562549f0b704acd30fa16c2dca30154cc2586511e1fd7525a528970621da3a86d07f23e5e85b9ae09596e5287f11e24c3a97128a4b4368971ae7589f0aa6a86381ee47d2b35431c8a93e2341e86a98633c3dc6391528c9e96e23e5583541c50712e45c6589507a4f4c30b23dca1a060ab30c4b03383399e958c72d466850c711b12ac4385f12a334830b713f2d46693d35c9d))
(br 56
(k 9 33 0x3996e4f4679130d620e5188312903189f0c719638c5d2961a682827896369aa3b45c4750758ba5746b0638cb19e6a8c321c31ca3040c9f30c2d2b42dcf70a21a40a330c3b8cf1b40c4b70b73dc308ef1a64686194a0b72346388712639c678470d641ca69391a632cc287514a174af05285296eb896a0ef5746d87b96a4f43583d13e234bb06b04215c318692523dc6d90511a124d713906a8a32dc9b8ce0c72460fe528a31ce36a578cb12428c208d5174348752b4294bb077976136af8ed21c8383a8ae034498fb31c2b45d8fe1aa288190bb0c41fc8b24614a1d4a309c976064658970626d8691a6ae831c31c1987f09e2dc5797639c4394a1283a8690ae4cc1290b12626c5188d1ee2ac6d8e715e0ad18d7535c234234614548282dcbb1de42c639590ca0942b905041174498311ee1a42889b5144f82b4698e33543982d1da3dc359a927226c518af1b413630c398510db2ec309032466a86535218e518ae8d21ee828af2740a331c348b7156768511762a83f89396e41c9e8a315a5a8658c30f49506394a2748f0950db20a35c3a92319e39ca32fa12ab78e306d23c2886930a5744e8b51962b4cd)
(br 40
(k 9 30 0x4bcd71564d8af2aa4140718c24a97125e5285922a51439c1de5b8e63f88b0ea40cae8ef2ac4dccf0e729a254bb0e72bc49d151755144e50508b1372563ec6193309e398cf1b6338652f43bd29544156769290ee24c3a86131c2f5490a518e196768d316d2bc3a8b7252838294950ee194398671265c45c4591714a4254750a6414390a50294672d4124af1161ae5b8c71391d40f4bb2f4103164b50e4308124bd20aa491e1576f4ba85e90b18623ca68691262acc709a1f42c8d709c98e5ec499b115e5ac9988f2ec3a82507d454a28eb4644f89d0b705931c1889b0ea13a758b6ae21565e82c8f720a13c558650ea1f4398bd1160c43b88f1391fc12a4ea8a5d82ac590fa4f83f89d1f65543e84b1ae23cb68c26a80ce52aea18c498e31da2ac5b4bb0ea4b4839150a89aa45412c8f14a1d4659190ab2da23ca69451ae20c184bb0f423c1ea0e5e8b684a27c2c8ba035caf0ce248d50d52ec35883126104028950fe4542ac6382495e9c97a092d69550ea1740925ea9216e5297113e1644e91a04e4b5254b7154254cd)
(br 48
(br 78
(k 5 18 0x2aa5b9031b64bd051165b403483164575270aa464568b892a6a82d2922bc52869)
(br 102
(k 5 13 0x9590312a1946d50c6792f19631c6b8bb1ad4a41954d)
(br 164
(k 5 14 0x19657986186638f711741c31ca306395a738638af1463dc3e8fb33c5749697636c438570ca1964d88f)
(br 94
(k 9 28 0x6a83b49596e7586a81d69596e51cbe9a64f4a6a521261d64b9ae1a6a9854cd340c3acc314508d1854143595a1aaae93d2ec0fe34c7791520e39c5b95a1da9b92a0ba11a5b8eb2b47d90326634c6792b20e30c970b732c2b4ed1473542343485d36c25c6327235c3383823acb72da3490319e1643387d1b630c43a5e106498235754f4c71451bd1132c6a293d22a948693dc1b47595722a4bc898c70ce164a68ae19410b1763b421cdb31c23e359a618c50d510ae48cb70bb41c574c312605db825b87720e4585b0eb19431c4dcbb32c272828cf1de70529294294256bd9371cccf8eb0fb2262b89caca454be93d1392ca97839a661134a56d0a541c2b439d390ad19c9e90711a53cad96533a5b43698e28e2b42b52955c234125395343295e04698e41c8992326e3ec7596e30c6787f1ae22c35c3384f0da5789c8ca09665836d0734ca685b9065b44a4918f724e0f4a987b98e196898a69f62baa193d2ec9b)
(k 8 32 0xe716e0ee10e6391f0cc2b9290c71cc7055707e5b85d0c724c2581e815ca32a24148b88b1649484b0e67b8198639a63f86386396e4782ca060b7574478ef3ac1cc4bcd3216174498a30ca12ccb0698838a8893354858cb1464a82c87f18c18cef5742585d2524ccbb06a9162724a8c311e9694a0b2087164479463ac3987f1765148a91a1452ec9707d92e4185b9ae0f72dc6d05a0b63481fc8b9ae34c2ec730c338cae87194a3ac9483191e0b729428c3b92a7785d8d220e3685b8d525c164e706b1a12765148a8ed0820d60fc7693b234c096d254128518c6084c284b8d21aaae86d31c1695a0c72dc0f46726c2348b92d0768e30fc01e8d62c96e39c5190e1a6658a69765282e96d0ae8288ba2a16e36852a520b4af05184383d15a15cc70b713428c7d0a354431cf702b87d1161dc8b85b08eba95e27241c1f8cb2664a46a976528579291da968830ca0c71deb891a5b45c4550da16e4b89b05a1a4cf)))))
(br 106
(k 8 24 0x2911f30c34c7522e13e8c9230972dc31c758fa0fab192705592e398618b21560ed28c9187d28e818d710652c2ac970e61172dc7711924e50c5b9960549d09f44c4698e21c6b8a31964fc1ccc324612b31ceb0a338c47ca392740c48d4907511a174c29713b427c518ed09e12c168bd0c432d4b0c31d68b8698bd414ad0770ce414418b58a650c2f8731862b4234871260b43a84d0ba2f4bb10309495a638bb1ee28c2c87d0ab0ba28cba91a48ca48ed1031764e84b8ee2493a50cb884f0be1cc8c87f08d0fe19c4196e5541283b93e0541684d0ba5742745b9190fe6141f8392ba0b43185baaa1746d1a60c44a4aa92e4e4499b609331c18c59d031b6618639f616e2b4e70c332c1f68f8e721c21ce304398e16c3396728617c518973dc40c4fcc735c5e8b289d0970ee28ca392312627c2e98614c0c88f8ea094968312ec95)
(k 9 29 0x924a86588c92323e4a85ba0e39caa9454e428c5509a0f4254670b8a7249831cdb2161f47197133435c970b71d43bd290491748280cf1244a4bb2dc5d48325c16aa695719620cab02e83d2de52d7525240c2d8734bc22e249ae01cc4929a5b86d25c3197104922c515192da41c638ce2340b2248570e62343492a1d4bd0b717a0b72f44585b09e39ca485920e1fc6186719e36c558391760c4518252ba1d44a85531c9f1d685a5e3ac6d20e2bc9692722e0e69189f1ce20e348399da0732f48d06d454092828ab2163b44691713e39d2906d08d2bc7587615e1a65b9c60e42f41b4d332c1d634d051da0b4468fe17a2922499e05d2dc0e49515420c25cbd05d30c2f4469f612e4586588fa5e558468e715e4bcae94905a1132dcbd0d2358298fb10330c738cb2724385b99e25e7683685e8ce2341283d0e64b4a28690730da2a92a12a41c8992f0da1c98e02a9da638ab1ce3ac578cb10e5f4338cf0ed12c9192925a24c128638da5188288a97a21c6f4c304a0c4b892d2ba524498398bd1564b41c8932542f4829ce252518692ec2ac21c2d062164b502bd291a633c658da2dc8a83907640c6381533a2522e97525a534be82d2ba614a4895334ad07383593e30ced19e0d65b8cd0966548b9050da22c9d))))))
(br 168
(br 64
(k 9 30 0x4ac0e236ca5494b51d6071294d312953433a95a7e455593921d4aa93d21e35c32a9299a12b2d4b19d52e27244787527a43c6b89d19a7785d0a199a22cad0b7196174e70418b7334a68cf1565d4ea9850aa4f86784e96e35c7d8db23625c538949d6194698ab1968282dca51a625c9d9151ae39c66aba19636c7789d16a3346b92a06d3343986109233c5c4db0a5274559d52341ee6d8972322322b4d33542b46aa920d51a63ac6699641c499952ca5646d83e94a29c2b95328e2349da0621612a6d84ea4a38c494a70215745588586989f36ca50539b69f84ea7a146a48368a324a5249f88733c36cb522a13a2d5290b516e4f47589d15a4942d57122a174a49de0932b4534db2ca40c4a95d292668668eb39cc314d28e12e2ea6588f21e4f4b520a0e64a8c312607f2dcab1471842663e8ba1d41d4259aa21e4d8878ce88a8a707d1cc94a4a0b23ed2b2dc3eccb1862ac8f9d612523e5a90612a13624a538510cb2acbb88d07d33c529530fe7b88b18639c82ac61aa5148795323e2dc2d54d1164648a824a7a414949ae08311e32cb50ea2346b89520a24c308211361746b11f1ce56875a061f61155d4ad06d8e655833c490c23e8558960e64a8569860e68789b11929429a5296a0e6778858b515a4a42e90528621c3699d1b63548f34cbd)
(br 40
(k 9 26 0x27a5b9b642c108e71de1945911e414248248b75743094a1768189f095ae25748191513e4e83c9aa1c42e82368c94a6744ac979710ca5953928a09d36c5292f32a53429cd313e0c48186d8921d42ec793545144e95616e4acaf0c33bc8a8b525407397632c7b9652946993d25e6548a8592faae8af2522d44ea0e252668529710c223c23c9d2340f236c5a92a1b68384b0ba33c4997d15e494478595241050f26a8af14a4f49c9597441a6ac8f71b646ca28eb32a9286a8eb2fa1943996b1262544d8a515646c5799d10539c1d55907ad085a847a8e24c4a8db2b21749ca9a216b8830d451842364f45a9762544f95914a9d814a3390f1aa40c6d91e2342e8951561d42726d8fb20a5792b0af35c23c9f1d61852f0bb13d22a3dc3a88323244ce701d54d1250b1390942d50f1753ac36c5d0e70e643d250bb33c34cd51250bb5149e9150bb534498c227c1b63987f21e1d41de398cf0fe338879ee3544f95d4bc44c7d8eb21e174a688f22a176738338e7124b98ef13f4dcaf10f2723dc538bb13e23c6aa0a5b8a488597635c498c310b33c6d85b1ee2163f9031d60c68285d09b34c29cd50d727c27c9d8e71ae24c6188f22c34cab32cbd)
(br 28
(k 0 0 0x0)
(br 58
(k 3 2 0x568924a855)
(br 46
(k 8 26 0x11621e5796e16c418950f23545141de9d9d61ac4ac8f86b25e2bcd313b1a63bc81a361b65347790358c2bc8325cbd1844f8ab02a96e104109953425f467a566a9031ce534414bd10e10317a69986049aa638c6113e4fc9588f2bc2f4ef2b40d55c47795a4a4a31290ca23c498c329a3542f45392512623c8394d15a17a6185e936a293915627c3c93d22a5d8b881d97a15d4900ec491842f4570ca38c5590711e39c6a8a329414a2b45792522a1dca68cf13e40ca4ae24a48d185334ac859)
(k 9 34 0x15a1f61f4a70ce34c4d86d16b1264ec9e94d1b647ca492e10527a36cbb14e26c6787e0ca3545694913cbd1052bc4786a8828c328e574ad20e525030bd20a778818db28c3549d0ef1aa978cd046829c152dcd50398972b4a293f14e0eb2dc5697614ea98c305b92e35c8f9b65e83546993b0ae21c6d97a32d0314d2721fc328c320a778414972725349d8651c640c2f4d717632c47cdb0bd254618ef22c36c4390f2bc2bc164ad0aa15c328a71c66782ec355252f42f4cb0c32b4498ef39c2ea5b93926c4786d90b22a4942585710e33c4590520639c7782d28c43c34c4dc731864ec32d1b2f45192b06597a6d8518cb2ec4a86d9aa52842ca393b2f49c8e71465946da9211a18c5293a0a28970fe5691533a1941065ba4a5e832cd50b42dce713623c12e5e9b617a538828d72aa4ec8188711e2b81a65e96e24c8d0d330c415390d528c36c9505691b20a194bd2bc6d1253357106daba33c1698511e3ec8583d04949d4157115a22c23e1562750b1ce4142594d0aa36c928cf5c42ecad0bb40c36c8d2aa574529aa0819155c4658cf1032b46d2ba5f4b28a31765345284205dae25199a2e27783296a3882dca714a5ec419130d622cbd09733c6585e936176a687127223c6102944d97a47c9787111a308a392e32c479d602497a5b8eb1641765e9de554838294bd2a6084a68410ca26c4685e9aa32c779071ae29cd30b894a61820a25c2f4a52dc1b48d04a534388c2554659072bc30ca30aa2ac14a41c678cb1562bcdb27401e9150da25c730b795e0e6698bb10613c931ce0968d83f8925e8550618fe094528af0b404a5e86d11e1549f8c6308a30529051849f8bb20e2bc2a8e71de4589d15621cad06a93a4f83119a2d529))))))
(br 184
(br 64
(k 9 30 0x18428630a6586129a4bc4a9b55d43890f5144f99d1466b41c52d2aa574ac81065a8ed5345e8952943b49d11a0b7515051754540da2e8eb1a62545a915524234cd04b91510e13c5584b14b28c418d30a312f4ac5b96a0f432d050ea35c2e8e246c1f42b99a23c594bd4a430242cd288d21e28c5d4418e324628c7baba5b85ea521c44f85518627496949030ca50e647c8a93a20c5e83dd7d1772f4529530a330cb50ea19e87828c8593a4f895a06ac828c4b96aa684b8ba15924643c7d92d2ba2d4b733419c8796f25a274ba89f1de33c388aca5213e6694939c36c7b8ef29a2ac719371d64fc5ea0a28e43c538ab0ea4ac719490e230ca68a3a522948186696a8d85a87d09d19e5b8e713618e879190bd096a18878d610b43cfb0ea27c28c8299a65843ccd14e22c2d8e31963bc558b51d6154519030c22948f4944ec9283f8da1250e647c9713635c4196e2daa485129a464528c30aa3b4aa91713e2569683dd2b30620c3dca72aa5b4d692d23245c6b94913e12e6393a1d6514969492aa35c8b89f09e17a6386234c25c4e830a5a4a86791922e42c5ea066a842caf8f72462dc16f354c7184828638e652c33c4158b275450bd2ac0a8a292320c9288d1462062744191712a414558e709e0f4354559ee19e5e8538c238c7788d52452475a2a16755ca591b0cf514779054a428614e978538e613c308da0c35146587a28c2f4618d546c1863f913146918a2aaa17a468558cf1869491911b4544a8ef34c8b8870e22e85f00a4a4349b702a1344587313a292555750c312c1c84f86218e1e8518c71d4918ab06139d2d06d1aa4fc9786b13e48c7585ea8a45c5195525aae8a514518e3bca191904a8c2a484e9d633c5e9290627686391712d5b48a92f2ea33c92867a92574cd0469a61375d4a498e1f6a286397a5b433ccd062a686192d2d4ad)
(k 8 29 0x2ac4b4d509728646c8c9252aa0963dc9d2dc9f2742dcab23234c4d82e87b89e638638ab40c4144e9861262ac27cc744c44ced0b718611c9691921cd506b0d531c8d1b10972dd251ae054d50ca5b48a88319e0846588d36c35433d1f20645465ab24e41da6d90304693a638d32324e46594613a11a9495e368690a21d418e6aa9a2ec5282942943196e188af13a20651852a3e1ac294ab0cb252769391ae2b4438512d44b435d171da5695911f2dc2889597618625c6118d0e7274fb35431d650972349184e94601f11a13c3096e144518c3414144ef1b62bc5280bc3b4ad184128db4e42b4310d318e2ec2892d1542ea4b49c90b1da4142a8c22342bc6395a3eca289f1ae0c54d0afa5a8a85687a25a194b50ea4a82346a8630621342a88b07a21c4985d1b433ca513e2ac9c8751764783bd2526e5bc3b89511e1fc6385d04b1b4658ad23245cae95522a4b44e8b50a21a4cd))
(k 9 39 0x24aa38bd16a5b448c6aa923bc6b8a49a6292a992b2aa1aa968998d515a38cc70b50d548d1f09f53434c4589718e2d448ca713a60c294ab0c621c29cbd1c6618928b715a2344f8db2da3bca48819aa2465e85d12e2266399e2ca24aaca2a0a1a4a5ea7a29a0b50ef5f575186249a114d564368baaca15416aa68e227cce8d5024aea354b6a3229a3552d13d4542949d45c23c5bc591461948c96512e1443086511a959475d42d5bd236694698478469c12863ac289a1294d686521e5653d04915652c418971a64fc3294727aae895925714495b10a51d46b89f2da55427a418d71ee34c4fa9a1a12f424a923821255651913e25ca487a0aca4a34c28a322344f8d7236194d08612da554a6b3a1562dc5a89f11625c710e08eb5d46990f2865b4ce94d2322e8146e49a1524aa95a2926a82065285aa326941e96d29243d7927a724d08610ba27ca1a5a1de49515063a4a2346b8930e229c4f8a32ba554ac8d31b42a845caaa7a0e24655907a46c6a93a858738a69860d72d4cb22a25a8c89b12d29c6983bd072f4294a988f0842ac838ba29ace8658b50c71ae518e350c46829c558a31861553d29a674919150da8d89f03a8a530cd514927410e6389d14634c678b510b32cbe8d534244c8d82ea9a47cad3b41ae494b7334095afa5a9653aa5fc2d58511a0e28a8590ea27db114a46c668bd28e0b715f30ca788599e2cac291b0b528c4f4cb4ac30c9f0ba3345648d09d39c36ca5036ab25e8638cd23e59c479793bcc687505aab23bcad8711565e4ea89d14a27d474946752d15a0cd4b49eada35c1ae6d8aca2e61445d772ca22e8589b10b3bc28e5a8612943bc8d0cd27c6b4bd53529))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000004005080000000000000000000000001, 0x8d1048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001004004000000000000000000000000001, 0x1c1049101000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, true), (124, false), (103, true), (131, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, true), (128, false), (104, false), (96, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.result
