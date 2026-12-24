import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000001001004400000000000000000000000001, 0x20920d4418000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000001004400000000000000000000000001, 0x10d4018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000010001006000000000000000000000000001, 0xd6418400000000000000000000000000) :=
  ⟨(br 151
(br 109
(br 105
(k 7 30 0x47c9f4e4b09190692fca594d25a54ca48bd0c740c47cab15e28c40c931675440fea6a36266a1863922252b191d1134ac15e2e68fa2646c4992b26628c75a8e0a395e4ac2246093e1851345415e95931292514b194d2864943a89f18e3ac9708aa264d823d1f3ec455270af14a5389292d08f13b2ec4fa3e49c4d84fa06132b0838a561365e85e8a916e29c529f618213e5d8389221229589b17cf7)
(br 157
(k 8 22 0x4cc9f2721d49291517e16e5195123250c4e51b143474b18578c723e9589712949c18e8f88f17a30c298b72367585fa060895cc8ca1e29a2065785ba3a2368c85ea1e21ea28a693a244a1a022325ec4785591512a5b8ee3445484a97a47c4887d0b624c2a4c70952bc5fa265442dceb11340c17e47a8610f4ac5f97325cbb1150bb4941dc488af17127c28d0147c345311f62a29c85ba3a24aa485d91d2a4b0854cfb43c4545e8c723a49465a5649cf7)
(br 183
(k 8 26 0x46c4d8fb2964ac4acc311f50c275492c649cb090f16544ca393320232abc8658fb21e4b4a397917344cb08899763a4998a0a023ac8d893a92262baa9a2ba24ea8afa0fa5247589b196544ba92d4645449388f9d658c878bf2368e864cc389b15651caba261dc538972a25f4a58b71432a67b87ba3a296758bf15343c50d631911314a55f0f721e58d2b514549594648e9011d609363d2b33a65cab91f09d234a883f9862264d86ba5a226a18cb0898b65e86191327c35ca70bd0b62d4539335ec47cb711b2a650c6ba4e14146d631310d124c578772e223ea985a89113a5cc549971ae959273dd15)
(br 79
(k 8 20 0xe91253ec5451f11a59c9888fa9e24a9687ba521ee6882bd1f2dc23ea89d632e8a87da1e0b60ee87a2612d3ec2750f2063dca4a4e2a251c4b96714e4a432d0f1262dcbf0bf156274a48cb14630c878fb136958898a5a2a21eb29271134b42051f29229d1910352492991272464baa3e1269496319629c5348191f4cc24cd2a8a2ae524b09412e2684658a70f7274949121ee47caf14d232808be855c710c48c92b1d628c939a54543aa929192264cc809a52ea454ca9a12b24a57959c639131ae2dc938a71ee43c47cfb12e24a579011535248c89293332c43d450bb0af3dc80933206a6aca2264cc7b9294b55f)
(br 40
(k 8 27 0x1cca29530ee3ac8d9ae1fc5f88fa7226c46d5111358c8e8a8a5615e46d4714923ea189998e0eb47c4e53325247444c7f28e28d7b1474644cc6549491d1128aa4e1272748f9f62be494a88af24e4b4a6963136585031712fa5d4a489c91b46446d512624a41328fa8a1368e85b9f68084e8a924e474a89532725149591928e2bc5e9612028789895d29a514bd8c32c650c478ae94540c47cc709546447d2d04496e15e2454d1ae47c47c75aba16e6745ea8a16ec388c8b60664654711931c61d431192fd1311b4ac46c5b9462a22dc6b93328a574518bf43cbb0a49f64b42455d1514544cd1f2c64ac3ec2996354c8c8a4a8623ca294e15d47ca192906896ea297d29a2c287898a4e40c5851d15d5242dd2d0c116a15626d1d18e196878af0d750c204a710f2dcae8d149450c50c9b4ac47c50d152f4f7)
(br 209
(k 9 25 0x95846d9744c6388da3250cbd83f9d622a9388aa5a2027d82accb0cb3eca389724e46ca98eb4cc3ad490a6a0231d0303b95e2945185591e27444cb70e616e448809320ab5445b97e0892acd709d29d1f15122a16c478a8a8a29c9688da9a24e7d97a0954050f06325a49c398b895e24e4c9492062941cc6b8af2ac5e8529270d723c5ea9e12a23c5314b2e63b8474928c62065289917a4d839aa61020e2578a53442a29291d0e2959ee0b1a8ab895d28e504d09592f255ca9865aa22f2a189b0992f4a692732a2f296a5226612e4982d49318e4b4578b89152dc2bd4d0d752424c8d18c31cc30af286594969672924648d94e23644d4723e0a3136928134f757c8189311a5740fe5ba2616a6386091e16e4a84695e2864888aaea13a3052d1612f254426a3a15e2d451893534751012fca395d272b88972924acb18c71363dc1fd7b2963ac8c91b10140c1ee319132925481fc891f655c7591f15e4cc8186114a2fd510a51f616e89a8211944c68a9a16e2bc6589117e4795622a29c7b94923247c6348a88a04547c8f0950452bc548bf13643d1329a28626c8a8f717e254538b72a243c74a025e8638a51251fc59ccb0659125b84997e2ba3e85aaa21964b9270cb26c2a44489324e5ec689472024e83287d2f45445397f4ac26d2d4a403)
(k 8 19 0x8996e4a49d09d544515011362bc574a2a8628a2dc988812864e494af226222a8f94117a5149cabe23e564a8aea1515150324e4642ec818d110226c4c8af1ae32c2752b21e928bc8bd15e6b45187f1365f4ba893a068e828c81136244548bd2522652d0b2a525745852d3222529590f202474409412d240c40d7d15d32c3a298aea388a89290ea30446834860aba5b8d124e1a25788117b11f705710cb4641d52d0712442f65583f96e5c48c88111a29ca9053a2a2548c91d20226c968912f4494a39132324049963c2042bc6316e1229685b92a40457529089a2a2448189525a3a8af94a0d12dca88bf2322ba52a3e20632c2951f2a457481897136294618af152204a291a23e44c4b55f23246c2bc8fa622a694889a06252929270d1544ab05b12a3a4a892d1154048c8812f428e9292d232594808e9265a5)))))))
(br 129
(k 9 32 0x29429464d5f47c5cd5934c7d8af17e504a488d6fc18a8f96115ea383144fa3e4e8524b08ea3f8c99593dc2f6558962923267d88d3163dcb09261a60ea83ace0c55957d0bc961292a2a6618c2265144f9412c2af89d3265f4b194725a23e4690e0c7594b388717e4d8afa9a0f718e126b3a8a26c5157d0ea2bea49474041f63dd1f1073ac658c711f59ca697d2a424c196438eb29634c10ea48ea2fd1f0cb40424d4d09359c31a86292534b18ad2662fc8094749c31ca49334ec49c44cc518e4dc24d4d28e2025785daba5247d9860a941c51c10e54976574ab8b8ac6176b59af27e5a4ba93959c1a6a48ea23e4f834d7935a104a48772ea6549c8c51ee2fc5195d2d25659312d6d4315010a95049d97d2c2534cf0ae9432c652cab89d2b25ac5ad492be1d462a3e51cb4889a02202be961276958282a29952e2ce8e0a0214a688a097a2bab28cf136314265910eb6d45e5391465842ec7592b19633d4913a5f45794d186a886455f14917ea889b15214a62862a8e49c80a360d33ec758408d347c608b526628c6186899e1ee3ac584fb1a624c618af1fc1fd6718e0fe4ac6193b2c209747cd32fc1a67d8bca8e47ca90c717ea1869a4e13e3ec639361570af1c453c99544b483fac22c2938639362a29d859d4f342164a3a9a12651d434051d0659a62a4939432562fc2244884f97d06563c5c4892a4225a10aa1225689988930c1a4711795a4688ba1613dc9909f2ca8f812e25b5a684578bb13a096b88b1aba345510c8861862b89330c518649c579333a4968871791712d4959522f22284f8ad07a2443089d25a2a59523a1ad1d2b887d08aa687115d5a42b40c44cae2474bc8af0c21c55108f1862b4be969344a50bb0bb16a4f8570fb30475863a665a4295510bb50c2ec7b8b51526589d8ad18c32cbf10730c55c2a4912762be8394f18e2fc9599e1369389d20525)
(br 99
(k 9 32 0x538b98cb26e2d45692d0ee50d130c616c5d92710f30ca489b07509f1365da264da2a176ac8992020e2498af14a13c9988ca1e26e53824c9b4a4c30bb1fc29ca99521864ed2705314e1dc3995309326cc50629264048a84fa265249992715c2be4984998a126898d732c45426d0114e2864ec929762a413c8aabe13e6588990146429c80933292748898612fc6341c21e4994610224c4652b21c57412e5d85b13e5eca9a0e8f88a853d6727c6589d95b4ac9995323e5244989294e474d310f0894ac498bb51c31424cd308aa662b4a494d20251c8f8c52e24ad190cb49c518a910e2585d87309544c628a517f2bc454c327226c8e8b3a0251c26c26ccb21e534bd8d12be99889aa610f4ec698b6196b88871465b8b8835cc525612625ca912b57c5b89513f49ca79012825350729220e49466d1515a684a79652e24749c899aa64ad1912524ea383151334c24c69a6220e4aca994716e464b895710e58d1f2ac43c958c512b34c34ca70c321e2ac3189b1dc17630d070e64c4a78a723e2c64787f16e18c43d3318ad28b190f49c19887146678308a189307732c239070764fc9ca761765b86589616e24c5b0cb31415a949a656c6789f04899655892a920914ecb595b2fe24c809474548e829cd30ce41c628ad0ee0ee29c448c524a548af13e09f5ec73cbd98a5588399e958698470a635c6943ba5616ca190716ea98988c9a8653450d251a55f44ad630d356c4ad4908757c5ed1d1152dc9b13f21e57ca788123a28ca391f1a254d333dc2928395303aae235c931535ec2ecb729a1262d89da724dc27cd30c513e18c9485b8d32ac34d3323e1564984f9ae15d34c5d8b68989b96729a4fc9295313e16c8c8d312e57ca493b21c585470d74745bc21cd308a926c384997657c5145b26e524a388387747d2b052a3e564ad93323a2265d85725654c3194750c4ac41ce930ceb)
(br 104
(k 9 27 0x67a4e838fb2fa2d45d8a58fb234244a908799e8c843cbb14e2f5530fb50c2347d96b28c2664f88c98629c51b1e1765243ed0751c3ec9395b22a19cb594744c30c518a717e10e6596e0fb0fa5d8812c61f65489123a55ca58a4a6619e8c9150b72fc539260b73ec5a8bf20e5289483ecbb33c519560bd10228c28833a2633c9f92b10e524bb12e49c9b133093266294838b73ecab94b2868f899abe44cfb24a43c5cccf23226693849a961f6568879463043ecb714a2ca43cc30cb45424c24ccf2924549489f23eab883849a262ac8c95114630cbd14e2961868797e17633cab90f23249c538a354c30d4307726c7f0910bca1e49ccf12a26c9888f23e50c4995e2520ea2868f97668c2a47722a3064f851a1e56c6794d14349450d3f12552426c7d8a32ae5248f8a5152304ba9254ac50caf14e13a126565432fa2f65b98f15209633c9b0ee0b750d3f1432bcad99619e21c4d93921e51c5289f0772b443cb71822bd4b11f1f6584a494b2564fcad90726229c28c7d0fe2c25b8a52862bc8a94d54c21e659612fa28c9292d4cc939ee09b33c12647cfb1865b91924e4ec898878a923249c4d91323a658bf15e4551b11307724cbe8a526e13e4b87107215eac83b90212e7d85d8c6152949470af54464c8f15f2346185d8468fa2f2948fb14747c47a0e1264d89487d23259c988bb102a98899072563ec4d85711ea184f82d9862bc929570bb32d0f09f1072fa8c95f14a4e4a995718651c4d9434cceb)
(br 94
(k 9 33 0x1152524acd319e2050714e2fc518af27216e9894b2ae15d33c62a1e226a3951266226b28674c895b266594a6a26b8869aa6196748a9a020ada0ec8941272534da862ac251c5b8c11d2544408aea6250d3f16710f535190679a6314949534b443c9fa4e152a4865841d6334c9ba3e17e29a87a362328e81a65b85d89124c8719163c9b88136a584a39010a9a6e988948cb4fc34c47ca29764b44da9214e41cc30a919e204488e929655c99961292544808b6292938a8881122252439272b64dcc79472028784d88d96e2a68792920e49d4d09f21e2dc938a933a2051d3ec24c5689ba625bcb89392b625a5785ba7e22aa38a39f62863152b13946ca683fa3a18a4c50f087976a88548994a4584a7a6602f27c438af47c4c46090f09f47c948c515a41c348ea20ea49d60e650c4397115212223e4999626624ccf0933042edc10cea564045d05d2a24cca196b12a24d530bb2bc22a4752b0fe23c549a60c21964c95a25a286b0b6a1525b89d84cb221045b8c10725843490f574264468b719d2a44d96124e74869869a5657474a8e0bb13734c578ad47cb59512fa534a3a921a60eaa4915204f7)
(br 149
(k 9 25 0xf73265f48e9452ce2be7d8ac8cb41c0e91924a13a21d4923610e758af8659ee25c8c89298aab8699292ce32c558c523a8f8758cb12e34d3b0eb05752924c7b9ae878a491f0bb1f6bd8970913dc8d85da1e55c43ca310f2d48e91933c51c3dd1d2324043b88757441cd72325246094b23634c369571d65642eca71965d42ba3e2fc26249a1e1a633a34c4c95715a2fca51363aa8e8eb09332c2eca91024c45654916151c89a8a4a8488eb2b212c499412725a4a884923e46c878f716a5d4518a50931ee8e95e30c4ec41c196a2a1e18865a520e22d81895226c18687aae1eeba8d70bb44c43c8a9d62a2578578579d64ed1d0618a327218a321071293ac6b8621767ba4a2260c4759a620e14641c65862146758188bb34c8ca3e18a264539070bf24c568b521e35c41ccb0d730c2a46ba261d64d87b9a612a2a4af11f24a8c88f8d31ae8eb3a1ee514be8d72ea2fc9f8cb1863ac8ca920e61536ccbb09329c2ec770d31528e8a31362ac5684d96a5d43198f2924fc6190f2fa176928d73ec9f)
(k 9 30 0x2668391309616c2ec9b11a49c44cab2b64b4ab9492961cca986b9864c4528c116a14543c4a95d292494a592718764c3b953276276899f61ae24caf0cc9492e24744a9968c86588398643c9896e21e25251d0723a44c11e838fb282594ab87d2be32c9491d2e29982dc9d35c4c88995a0ee5a8af92220e44caf3ac2ec43d3b2265f88790112d494a489b2321765f8d715e49ccf0a98b515a49d3b16e4ccf713b06b95e8986b9f6474226759432e63ec4b93314e8782ec7715e464cf24e25a3044ecbb3dc4ec3b86b91d2ac4c83b93e1567d8be85a9022825b95933c4cc7b9591593ec4b11349c7594332c4ec176999572964ec4b8f72867d83995918a698af08735c4d867a4e176658478cb0812ecae9455f40cb63c93907286929474fc102928c612535c41cbb286b58ae8bb27e514a98c51a64cc3194d15e75883869a8e47d195243ac878af9764ec6595b2324b4a18f714e12c4c4cf29228c3dc75a3e0bb43c8989715a2d4538a31292acba8cb2fa4ec7b89f99e2dc8f9f61f63dcd323a49952098a1eae8b715e49c8c9151335351b)))))))
(br 142
(br 129
(k 9 32 0x13324c24e958344a52fc5449312b21c6057909935ccf12a09f15e2ce67a5634c93a8e1ae12b51ccf3ec17e2565d9aeaa82fc4c8a914667a4a0fe1ae4fc8724a5d4a595724ea184ccd72a22243097f1a61dc6589b2ae49c7d89298e2bcdb0cf0568d11d6518cb18e8c8a88e219624e6392a18e33c1d065aa22cc7f03f946928a899324a2a81555119649432c7f2aa5644097e28ea185195217e6983a89f19e5d828ccf17e5d44656d2fe494ab8a8aa61fc2d4b32aa1d6af8fb15249c65ace14631c1dca50392fc4649f0ab544294d11221566983a8d710e498495791ae548bd0cb0911dc4995e6da3e1ae13e5f94b0f628c31c8714313e2a25589faa651d1f07130c9d8959753125ecb68d70895442d53f2365044899e07d4646b8c61b62fc9b11f34c2d64484389f1fc9d8a099e2369f94305e9f6a385e8b5946244348991d42ac5f967255270cf1aea6a021562bc5e8c12aa21c3d8db18e2ec5643e8db32c318bd5ac268c116a2945f95f116554bc87b0c631c5d8d753c36d6d12623e5484bace176ad88f90619656c5f9a64ec11cb589d8fa66c6395931e5dc6598b1ae2a28fa562562b224d671ae5e45299e1965d45283912656cb38cf0cf0fab09550bf27c4ec832ae53427cd71b680847cd72a22a5530bb1ae31c294cf51c5345292506ba4e15635c49abe9993925a2f42a4d3049abe55c438bd25aa98939961526792b0db19e55d3b06354428cbb3ec18216a449b628c4995119640432cab1a631c578bb17e56c9692b26cf7)
(br 123
(k 9 29 0xa909347cd317627c3ec6321e4cc34c830a65acab853c529f64ec6989f0e65baa60a9224cf0815442dc6394e2ae3f8af1ae2fc3889b9361f66588f849a7622ca689b0cb4049c88faa29f86985ea3ea582a53328e3ec3ec9f2e622c3889b2962bca88d34942f52704995223e0ee749765fcb583a4a92ac31c409ae152998a39460c614667a4e29c2bc29d272fc47c2555124ea982f5271542ec748a91ae4f85d8cf1ae544fb05f94624428cbd10e2ec4ec531454944a4a909f2b4555530a55fc49ca3ad62ac5388f9966986b8549f619e6591f17a29c5785517eab82a8bd26e2b45188112655c43936958928b1a4e1f4458830c25fcb795114a2544f8a32a61529689317a2965cc2dca30fa27c538ab96b276a99330a565c9596d05b19693a3e16e27d61051a3e23e32ca394d2c2254a913e25c5e87d43c112bd88312e1cc3e8712ce54c298912da24c9589f18219629c638931566848a92912927ca9095a3e1f5510952f4fb03494d2a4534910e621c2a4a530a2543e8bd17632849cd71465785185a8a332c4ccd730a18c2dc7311f20c4a88f98e0835ccc107324e328299262bc0bcbd0931514cd6111f08955d531fc2d4938a30fb1fc5d86321e3b847c2c94711627c398af17a5b8419828086592712a5fcb78c710e2dc4f84f88114631cb5a562f4968af26c26c47cc129e2f447c7f0a929c928bb34cdb)
(br 95
(k 6 20 0x17636d394ecaba3e23e999610db1769286d9ae1b68da1e23274915057a9e8084653f4dc36d270d750c24c6b8a74ac47c5d98e57c4d8d3)
(br 117
(k 7 15 0x4993f1661fc5e8d127646c2525d8cb1d22f4ad9571121d24fd3b1268784a4d714e4cc5e93b23246cdb12b454326958af12b34ca18b72321fc9993731c20455d471595ac60d5f0a332c4642ed514ac7484f97a152464c70ab4cc12a9d9592cc4ec95a865d895276286638611665442bc538611826889d9224eca32561f4488c715e1a43896a09554595095aa2494ab8ee2a243cbd36c304598c734d1f)
(k 9 33 0x8135c35ce90cf0b30cb35ca98bd29e244aa8a34cc4647f16e2a2a596d13f5645c53933e24418e438752724483f8a92f44fc999762669398936c4c95f15310e6785d8c72be554749534ecb1a3e0a317a31c9fa66196a594f12aad86d94b12554cb195b51c14a27c47c832da5545788b1264ec4b9b65644c96315a56c9985e996948254cb17653865a862322326d9861861766d8d112a4ec5e89346c19e5991b14b32d3743c2ec53a5634c9681a4b704b21c28c548cb60c539570b733c3989b12730c30c8fa1e21ea18658fe16e23e6390f1765f452ccf11f60c43d430cf26c33c2dc4b8c72ae8f89da6e12ab685eaa220ca191b11f1968789b59c30c21cc711f255273442dc2a45a99e24c5d8c312a598aa87497a47cb99293224949c88aa7626c3f95104dd1f0a551cc72a25149c93b0feba85b874a66b3887a8646c2e65b51f21eab8878aba3e4986795f12e5445d9432660c48d84a97a688548cf13625c8d95125a50c33cd30ea12a3f8c109ca5a5d89317428e6790f1a21746089552c5448787f16e61aa625a6b8448871361365d8c316618c388638ea544498639a635c10e5489916a57cb98a50e94ec4d84daae2ac498d723e544cf0bf93e539434ac51c9485a8b314b2dc1f53314e2446084893331c2dcabae614e698638e618e95a3e23e5c53b026a3e345150b32f44554311f2ae808958c29a6344b083fa9e5cc6189b28622d530b725c1dc32c7f35c32c29c4fa3e4ec619011362666b8aa9222766892d17a278438d324c24c564a29332765443a8c147ca695717a5850f36cfb)))))
(br 148
(br 109
(br 123
(k 9 26 0xab85ad1f0c2875225250fa2944c89d8e254c5eaba1129994313b21e534b59532ca2f45792e08767c52897266184348cb08a55c2c87125a2f45531251c9888793f17655c3f8bd15e35c53a8243c9c8a517a13a4c8a916d5acb292d09950caa83989308a50c5e8591ae1d4290bb14a1142c8b525a2f46b8aa14b49414d5525a2bc710711f51f07f0fb554cb0a19121949f86593f494968bd0fe9982747521e104538cb1ae2baa6957156295315cc1128fa4e0e20621f43046d0b2448990bb156a286515d5945e8af29a2ba9884494a808a889c87e29c3494b2a65149985a90f32c152aa93b3ec50d7f17b49c4cc9f92753447c32d3355c2ec47ca94b429ca592d286578a3853a025ea9e1f6304a38a71164fca59630a91cc4f9530c64cc2d4930b64b40e28f95e2a650d2710f14a1d5310a9a3e50cbb1012f443c8334424a9989317a2645488313e2bcae849a624d8558658a19ae1a44395215453c630a929c27cd30c74e44eca1a4a15624c6089f1064d84d95e0a53444e889132276928fa14e26cbd0632762f48791f5152b)
(br 135
(k 8 29 0x2f651c68aaa5a4b294d0c22de5d9011122fcb19852a610654c5994d2c65644496d15357d3f2564cc47d3909f16632d450a90bb35c630cb1542d43ec2991b2a447caba8a2fc930932f646d3b0448529765489d166152659570ea1f44c8bf186ae84e84788d97e27c5989f95d1c51f29a5143193325625c47d3b26258c47cfb0992f6574598a30ba658388a515e5c45a926a889d0f627c3a9122fc2e99910e13447c6d06d2d41b4a328a0625298529a14c418b31970da3ec9284f33231c188c116a134710ab99613ca28c70f620c4388b27627c5909d16c1c4af11f17b22447d972762cc2d86b9f62bca905191216c224a915e4c43a9a21060d2448c72ecb704791f2a43e97a2c644c59d4d0d155ca38bd27654d27)
(k 9 29 0xd728e5f851952224698bd12627e808518b7544d28690f62ec9d1952ce4fcb514a1465782faa62ba2f46887d624544a70d12ba264b306ba9e29e538d10ca224a91512bab68338a717e51d5f053912698578bf24d1f12517e18d4e42dd5527e0fe6b8bf47c9d9631264c45ea861ae4c5150a199629e98a9a2ce4c52712720224cae85e97646cc28579a25ec2bc96abe11eab85ecb70ea24caf8bd1661762989913a2ae5789f1a206a54d1b0c725a93a3e13e15249d1f1942e23f84fa4e5f8b782dcbf55c2fcc70af57c939ae23e294938559122a45d9a68989c93612717e26c6893b31e614a797b17a899531131264fc5392d51c31d254cc47c5a8b31762749d8bd07124c2a8a30d72a434ca713e1ae6388f9062363189b0a95152b11f11f18e5744f8a71864cc9591223eb286530a26c31d4f13f49c53c9f91f32c6886b865a4ea6849cc71270ab28cae93f47c3992b0b734c29c5b0cb404598939860c747cc11ae26c96a72266498a19012f4fb12b1430830ca53c605431a23364487d494198bf8ea2862a55f1431243099547c4b88b11b23e498bd25a0a931c499392ae2cc8d89f4ec1fc550bb1ae2645a8bd544318a38a915e1ec458a31265aca691b18230c4394f2a625c5e9a61ae998499362dceb)))
(br 123
(k 9 29 0x4e91e5484928a1525a95f28655c9387f26644c5189b14e07b156549960af2a4518a70fe26c3a8a515627cad0c20832a4959320934ac5a8cb35c6985d8af1364ec5387d22634cc10c28a91c422c9b24e196a187f2962769985591e28c898d3182b58608d319e47c6d12b1324b4578cb1561a4af89d2861fc938c12fc1321846086919eae8a19362023e87d9432662b53f15e29c11e2d45389b2be4c99627e5f8a185209b2648ab2215aa98968ba5e843c478834fc2a8870ea29c5686d0a93ec5184ccbd54c4f8bf0be17a4d8af14a34c3096e1260d224d2b13f09432c4130217424caaa3e0b6529570f617e57c9387d13634c9f0cb2dc2a52d2242a46588d08f26227c419a65643e8bf15d15f2a44ec2b8610fe0c4268a70fa614a513b5dc4fd7b3ec2a45d0a933c11e65a662ba5549c8cf29a6146b90111643c93159182264548cb13e24cbf98526e1f4b1a2627e2f45791329ea38ae9362d64fd6d0fb0a522c5d8a307f27c208349060e627cad15e35c4ec7d14e126b687d9254cc4ecbf0cf2be4d854996b3826cfb27e2346986128e15e518990f621d430fb0a950c4c97f17a33c5194d15e1064987d8a62263e85db1e20eac87d95651c2249698f17a595390ab55c6b869ad62622b53309c9f653aa61a61265496d14e276559150ab51c6749f0ab55c5785397a0fa67869a4a156658a28cf26d2b31c24c47c41ca892d24a2d49b84f8875ad3b08fa26a99761761884ec871342ed470bb22c2ecbd19e16e0925d95e29c2bcbf0af14631c7d0bf10663c5491314e51c5795119e134234bd4ac2dc46a962e2998af8b729411c3e8959764d82e89d14311f2dc938a92d45784d8af0c21743e8f616e2a44995a13b2d44e8ea2765e9960ea12d1ec418712945489319e29a50cb50a332c33c9d0cf1cc2dca98cf2b251cbb0b51963e83e98220e21c3097a28633c9b3ecd1)
(br 137
(k 8 27 0xc52a42dcfb0ea1843e8992f43888924e51ca98990e6564b68b347c1468fa8e5aca694324e2cc4dace6987da5a25a839570c52f41f68f8a52ae8088f8bd2ec51c3ed3b17a8784c88930c54c5e8fe28e54ceb027a1e1529d9431462cc9331c3ec28e9d87f1762ceb591f13655c8798531c4989394725a24d0713b21e598eb23c20e2ac9c89b15a49c9d98e47c6190113a2ec2cd0f2bc2249386114614c3f8650d22ac3d87d1262765a89d0c72645995f18665851cd32fc41cb38932e24dc438c30839d659d5f0bd27624cfb07f50c3ac83a8e21e5789b14d49c27c49cfb15e8f8bf344094224878a3a3ea98a3b2e4b424d4324e12651d671862dc6595f35c43c5784693e13e2bca79370933aca90eb2ec27cbf0af18e5e86b8ab32c1266b98631e3ac9b05d28e698b9824d5735c4d8a398e34c65b5613615e8394a18621e6bb3a20e18a5f94f26e43caf8cb4ed2b)
(k 9 28 0x5ccaa8b31534ac9b868aa20714acc509da3e638a51362dceb0bb0b34accf0cf40441d6329e0e22a4958a719e264598c318e7d84c8d132c3ed4d0930eb1568f91519e4b4a785b9f622c8094d0691ae928759961d63448089587a2f48a92d15a53caf52c2765788f14e4fc5b92513630ca692d1262b24ac9f92d3ec598d750c3ec52a4e152276598af18250c938d746c24d0f19e7d89f2c64b44d87daa6136658c10fb1525e88f14e23e5b9570cf2bc4fc548fb2f69d8618af16ea584accf4dc54d2714f24e51d430bd46c3ec43c7da0e6b8678d70fb5644d94316e4b43eca915e304b596617b2da57cfb11618c9694317a5349389b18623c658af2ae24cb598eb387d82aceb1762bc5ba3e46c999530c504c94a5989328e4cc618959f62da314bd29a87847c5392d0ea2249889b29e4dd5d2ae2bc9989313254c9598e23e43cd724e0c318a7d88797a5ac318ad08750c224b70fb2a43ed4b0fb4cc5388f13624a958b30c346c3f95315e1263ecd759c43c43cd71a23ec639965187581fd4715e23c5d89312533c538a78659168390e02d98e33cfb17a4f832d076443ed270fb19e599330a91468d87d95d1262bd4b0eb47cd306793a19e5d87d2362bc568458cb25a29c578b515a0b51a23899e13e5ba0e1a23145b92d29433c518fe1a418632c8b21e4c8959361266984d8d32a22dcbd0c350c4cc2ed3b28e6382d44c99e60caa8c718a598838d330413f41ccb49cbf))))
(br 123
(k 8 26 0xc48771a631cfb1762f460ccb1255cc3045e91e0cb4acaf08953c53d7b12b0a353d430fb27e4e4a69612f25cca189891e2eca7ade24e10e25c3ec774945e8bb15e4b44aabe0cb4944f9152dc53c53c8f1962064f92d1261cc488954cc5ad010672ba6999f4e4268d116a544184812d61714e4b28af12246895a4e274388a90274815c549095a8a2bc4e8911a62a43896b5645245527e1a25cc54d2b28a8a8a496b28aca8635550eaa868093f39a524b89c536254ce185795d29654cb394918e184489935d4744651551dc6351515d4e42bd6f32a0fb14c3b9395942ac5aa8aa08e8828d395754f0b2aaa988595d132a2725b8e89a62ecd385aa8a2643446993e92a3e1794e4aa9972c654cab9331524c4bd96129a1c50f)
(k 9 29 0xc393305051b2328d8af17a31c5aa6257d3f272244c69452f618cba97e1135544694d2b257cb89530af23651c4489897e32cacae6266b085991312a674b89592caa785baa211ea28549010cb5145f97b2628ca1e0bb544a38c72ce55454a565242bc4ea4a17e96824cc708f2ec8d891146274ab98d2c61d444d012921265989f93e2351502ecc72a28c87511a27492a0617e6984551950c34c548ab14a2cca795113e2742350116e7d88a8959433ed2710f28640c5791b3ac27c8784ccab0e9294518d10812d46454f166274b596e1392dd310b75d421d2b1792fe4c44e989176344a79522be5e44e8b59392dd550d10892dd51020cc744d4315e21e184bf1552fe5d4a994331a5e4575011f621e748e214605bae2a09531321d41c94309eaa8eb13943c4885b95e1544984ccb759c53c8d30e51d1b12b1a21dcc69010ea2742a91b2a22fc5449f5242dc5583b93e524498a305b2bc958449d63ec63c5fcaa95f2a6564a7af2524959410e24c4c70bb2ccd313949c4fc524eb2561024f8bf16e51c80a322f665c7d8bf29257ca194f31221cbb85da8e61c34d4b0a528c2ba53cb746c938224a917157ca194f17e49cc498e18e0e2699d616e6884e8eb2bd2507729616e5f8932861466888f13234c7d87d13f1a64f96f0bf49c27caf98e2a23ed7304496e34834d1b0b623c468a9176176b995e0d327c2a4c73ac4cc264eb2ea2dd190344892a49392209f3a4345752d62fd2b4551f))))),
(br 136
(br 116
(br 88
(br 117
(k 8 29 0x10618cd721616c4b87f07d2ac4d86922a1ecef1b61ae184a1069142aa85789106320c8c89b4ac36c3e93a22e4ac8b0d72f251ca4907282564b692d0fe22c4b95512236853a3a2042f44789e86335c9391943c29cad08b1b61f4409a52540822f47d0921742d8950da2748c87f1024f84b8958b620c9688723210e5a84b9f60628783fa3e2f417c9f07d1544648f119274256838bd26c26a3e95e23e44c4da165d8474bd21e4cc53ca713e1a44ccd727e22c478a513a5989388aa2e4a49e97b2161ccd305d8a65fcaa94721e3bc308fb16a22c5ec4ed234744ec730979de438a3a2e08b204ae94a23a10445ca527c604368a50ca21d290b324e3ec5385f4d4b709ea1e256254d708b2d47d93308747c5389310f2f459822d1d2dccb)
(br 107
(k 8 30 0x3f89b23e23c918870a65f49d86324a32c4f833d1713e5788f92a2868984512619e83865a1e1964948b83e8c681833c9b1b449c1fd0310226c568a528c36c8b94e4645986d96e1b60fe8192e2064ac4ad432360c640c4988f12a5549594f2522ac979b647c1f50f06f4951845188f07225c2484d32a154aa8b315a2955113325a4f51908112248c3ea4a1b68988393621e5b97619e07d48c5992528c8b95321e4ec4991315e23a6d9033bc1dc1569a9033bc48c5593e136244db1512664a5a527a087136b1a920625444f881a92368818db32a074a11511229b84f4558872a24a45087d292aeaf20a32944503e9172265055d03a40c91965266694bc91510e174aa8a88da2449e937604b5)
(k 9 29 0x8785450b0af5549e92f23e1b48a92d246a78ac96926e4bc9192b0951562f49d8973bc33caf2362764bc6daaa0a72053d25a8e84f51d2565449492d28e5249791f14a46d9507d13d475410ef0b34ec16e4089522a27c9588ca6a25c2cd412ae4b51d08da3a4ecbb21c46c27e2cca0a9e4bc4f923296779511962949492d2924d877aba0679de36ca089f25a8e8af29269847535256574a994909136c8f88f4cc28c3153b19643cae9331a68182bd033022ec9b90f23a2045393310f2066d8b714947c9186d2ba1de5984099626d250d3206634568732462cc998b713b36c87a2e13e27a4193324647c8b89714e2fc3f86716e2566d8a495926648850a1e26c5e95d1761b48596a25616a8189b22e5b4b291514e5545b93324634c85a0e1221168e9332463144789d88f32c4749b1551964d55f09134c818698ef51c3bc9a92d12a4746994f24a4cc879031169585794a21e948459472be2bc478a30fe2766594114e48c318b513647c5e93e14636cb316e1b62fc314949a64cd1714710b4ac8d9292864cc8c845a9212aa0829a3e28e8b89d12b32253d2521e2bc9699e25611b2566795753ca38cb2062bc4889f24a0778fa4f98322a4a4859a647c5b8b7a2e29c2bcb521e438968ef2068385b8d30913bc438a52b5270770ef0ef46c488a72f2494ac9331354bc2f53d2a61a68f95525a8e88e9461766588ea1e23c3bc4b8bb2dc838a0a2e1de4949d0ef36c5a9f63987d10e2442dd3f15653c4d88f146254a992b0b728e778b52ae2f4494c5232166968488af27e6d8ac95547427c699761de8d892a060a51f65b87f17a4ac5790322ead88ba662ba858a592d41d13)))
(br 80
(br 103
(k 7 25 0x8791723626c938a71ae1f446c4950f2b220c6993d23a5788799616634c488a542c83a6a124ae92124e184348b895d154538450ab5b4268778fa1568e88b92929421427c913ec6b87d92e0ee8d88e8ef42c1f4a30ef2ccc308e8aa4ec578d71465b81f5352ba4b4948c710b1544f85d20e26c3893d2f434c4d8a316e1fc174970a332ca78a7a4e5944e89f21e35c81)
(k 9 26 0x5bb2a929331162421d65796a878658fa16a41892a2626c25234a1e2049d0922544285d55425432c5790e2052b1131066385b87d1022cc469ae23e4f8ad1331f608a4289515e2b49288b4744a45589d0eb4cc2e84a32a2425a8811064ac6b831a3a16a6388513e2ac5685b91a16a3e83ea6a1743911f1354a4bd11f1163ec2287d2aa2b24e92b22e1d644cb51ae2b44d1952ba32a3f91d03493a2d4eb1162cc42c3e9a635c474cb0ad31c1fc15a2a98e1f51511a30848d150870fb2ac4287d22e23c89a3e20e3187715a22c128950af1964e89f24431c949511a64b48d9272662f48190b0bd43c34c63a2e4ec898d711f11531caf2aa17a45ada16e528c31331463bc698fb23a32c4cc778b51365b89f0b743cb684895a0eb43cb30ef20e4582acc716e6b8a50fa25e1d628cef10731c9989d9ae15a2d45288b1669489f30c25c20e4b87d1844bc77986094ba89b2260c25a88791627cbd24c1a127a5ea3a2344a90f1961564884891d15643c104ef12a2cc8d9ae274204850a797a3e88d95e15646c859270fa21c408ef22e2ccd30eb17a274474872dc3bca48db18e45c6b88514f4d45e86103a1ae4896a0b33ac9385b9ae2bc97875a1e1d636cfb22e3bd950532460e620c3dac225c20c6915e594154d71220ce2448d3222163eccb1171f4c31230b50eb2cd4f29449c49c30cef48caa8a7a2e4bc9b869a3e1d649c6192f0c32450b0ef2364bc8b8b52162dc8f88b3ec2cc7d87d25e4dd0f14a3b83f8429a62dc2d88d102254318910a64f86196528e52c3d90b0fe22c4a8ab0eb27c528aa9231569098d0c32bc5e93529e49c31cb516e0b73ad0f41ca7))
(br 52
(br 142
(k 5 16 0x875b52d2aa26a8591f10a4ecaf8cf0fe5c4929590724549e881)
(br 98
(k 7 22 0x45c3d8b728e3ec4389692734c63841d270f621c5b8fb26c498778af29c1de24caf2ac2dcbb12b29c9690b2525b49e9152ae49c458873bc8180142950311e214328cf2442287d2bc5b8579562cc5d9861221965783691724ea393b2662745d892a1e2062949da9e156638ce14a2765791f23632c599332061fc30cfb21e21e5d86d16e2ac40cc71364188b883176256778a519e43c7d92a176156958c895531c5b8aaa8e12a48896a3261513)
(k 9 28 0x1034bc7d87b286464eb2664ec898d314e83841c255132ec9a96e16e4583e97e13a8b85b87d2267785b8fe31c274b319e13a20e5d8c716e33c9b0198bf2745ba4e09b1de2fc938fb0fa45c5544a94e2cc6793a31c8106547d03d2dc21d2512349c4893322e1de5f88b9f64e84e99e31d0f13527625c599591364185385d8b7184d702c97e51c499331f61f4698eb22620c6b8c71224284e82bd0f32c9384910a26c698c71061846b96d1221f48d18613a1de2cd292661366989299e24c29cbb0bb14e4b8911292fcb684aceb49c08b4a4bb35c35c2fcef09334c6795e15d24c538cf2462445d9865d424644c5da4a3ec6188baaa094acaca2ba3bc8b95b26633cc297518620c6bac219e8c82ccbb28e1dc45d1f1025d41e93314742c9588d04214e48a6a1764a94a14e14eaa849a565d4ae91318632cc08bb1210a75244d0af2fc24e4e9361366b88a9062923291903ac9318619c4d92b1762dd7110610a1c95d0758d70fe5649d8bb6554909a1553d10f09d48471045885a52ae95915e49c1fc5d91712620c8184d116a48ac98d09a184c09de2525257106121e5657d2ea4647d04286226cac8832ba1c45d9135942523023bceb5743087f07f30c898af27a464aa9272ca2dd250fb0458621166b877206ae9592ea5947796123252810ea48a52524e91930a4f41488a90b2322942090a0f43287111442c36c29ceb4a45782518614a9383190e0e4309150c324c294859274ac29457a762e2368528e24f53503b87594e1c4292ca2bc938830fe174328251590be2749d86544d93f0be1942922d49244b5)))
(br 56
(k 9 36 0x4f8ab084ca81104a11443c871fc9f0ee714cc9212ec16a634bb25c2ed332ea2bc3bd1f12121455493151084a50490b414a5d8aa094b1a2bc2a88535a134ba94aac84f88509a36835d2933c63430d515b41ae5d8cb1a66b4cc9851864a49990b19e36c6388b32a5b56515d0a55449515d26a27c0c82d2ea09442965082554268288fe1e85da5a4740cb084554658fb06d16633d4125a4cd1d18e5949508230c3d88f032154168c20cf4745903e9d644cac92716e2cc57969282654be83d18e5d4968952aa4741565d8418cf0aa0f4af0af214638c2159574b509a5e89a86d23425c928bb20405792a30a6a494529591264b49106392622c4790b16e0641689717623a408914f41365d89a9228a832a1b44f91e1fcb70db2ec464959a60b42cc5290609f2ec7d0b71669380b5130fe43c9088d03a49c36b320eb084598b21662dc810bb2542dc9b0b713e26ccb09f1de49c4691714a4882d47d0b2254598cb16e5586d8b316e26c418d30b712943ccb1212ac45c9525c2aa938592fc244a096524a4f4cf09298d23e5f46d975504a89592da5948a93d2aa6b4488a0925164658b52bc9d0911562dc4e830861b2a1143e88f30a2065f861a8613e5997916e47c678d312b1a65954112b46c3bc832bc30d3307d22e23c8f9072da48c998b753c51d0b1761766585d93d43c554698912942442bcc317e122528b71762cd2508512245c4688131c4ec4886d1022545e94f16631c5290f17632c8706d17a2548d93321e1fc458c729e4f4698913ec17aaa87b11623c4196524a10e2a82d1332544088d10729434c7d0ca22e41c9144cc5)
(br 72
(k 9 35 0x524a193727e1de31e5a8be5f4a78a789998535c7582f8aa47c074ef216de8b68b6a6642c6194f59c2daa4a7643c4583f8b19561567788705950c6980e8ab4d416c758bf2040b23f90f23446c819232563bc9a88b30c2ec61a160a70b562ceb1864985d8579a64d4858ef2c25d53b4f417447c779150fe40c918b22cabc8779035741649316ac082344f8eb19630d152fa10c8788b0ae4ecba9b534293830935554898638da0150a718649c7787f1f6b693f2b4958054590a215d0315d45c525550ca214468611171b44f9350940bf2053d1263bc4592b03a624cc9692c2312d2a3a33c0bb2ca3ac6118e4ec65a6a1ec4f8ad13652495027a3f8bb30a5f4ba96a0b4ae82114ea495511a1f4408590da33c8eab206130c578871761b6c985712622c5753d0d34ec6589f13b2fc454459de49c3bccf0578c29a9594b424e184bf01d2d436cbb06d27c26cab19e22e57855496a4e2ec3e8b21768988d27407f6f41285d0bf1841d1021b4678af32a49c2c88d26a4752502890b1a6574468850cab288129440c1ed972aa4fc9785f0f610e6993e33caf0fe1864987309f59440cc723e3ec1fcad94e26c8d9330cf48c4ecbb12e2542ec9d13b19e3ec539331762546391f28c3bd0b1961033bc92a9e24a878928ad94712a1fc2f87b11623c9f8c713653c9f12540c5393322a47caf91b19643c1ed0b08a93e2bd170a748d2706791706c4a8730c324a4f9552ca31c2065787d2663ec85985102a7b0225a0b257857986898a78b4a7649c3d88f2265642a895294c5)
(k 8 32 0x2ec3e90f16e36c44c9f22e49c9d1461366788189b2fc59a0e33c5b8c51660aad689297e17634d5503d6745552734a6141557531a0a42886509222e29c2fc678554944d2b22bab69191252bab2893a6a528c70c6841c9727634cc5294bc83d049554a49592ba4b43686122a4f4c305da7a14e7590f16e44c1e98d1464ec5995524e5e8618a5214484ad03bd552161f49289726650451d5926a47c4d15911642cbd0c30aa1845d4eb1a66f41ea7a1de8a85e8eb2266384fd3d0f61743288b266634bc9210fa5a4929412aa4b44986d24e4d89f03695a27caf8730aa1f41fd150e44f48791f18e1846989f22a5e48547424a24a1e89a694aa9350a547c4789f14e1b44289b11a1543e8c732a5b4a495d22a4f43089335c0d72828e91f15a464678eb292294aeaf226c6292d2b259495))))))
(br 140
(br 96
(k 9 31 0x4e82e8a71042ec8b12d1948b8b50421f41f42d07d077a562dceb2fe1fca38bd04a0e43285d27a2bc5a8209623153500c98925245cd099d26a644baa5a4f86b47d18a2f4129a115e0f4c497933a614be9510ca6949389992a8782ea4aa7aca89a83d0fa368a484130a4ac6d87b3322f48b8af0da1f58d0b48fa6b8588190b25252532a6db322bcdaaf2644c499d30a5f46b859362694b49750595b46381e9752da3292b22e4d44942756d0925e4268c52b2102a89951f44949f0628422e83e97a2a8a1836c778b71561343f853a8e6189d12a53c51d1313614e7585396a22d3d0a735c1d6539021f44f92b2142facc8bd30a22c4a87d4e416a759131134cc6b8a713a25423d2d24e53c8b840a4a0b43e9692723a85883e8bb0b316a4989b10e1fc5d5130a342cc492d1835642ecc310f2dc810db0db43cbd05897e4bc4d92713e6988598e28613f24cb31ae2bc3b87d29e22c850878c716e1345d8ab13e4ccdb1a68f84587d04a4a8a705396a1d4618bb2662a2be83135a614d896d16d2141659113632a3689eb4216a928ba8fa2669c84288a1024a9891995a46252d0755640a42053d0729a9d68e8214c72865ac9488f18a2ec588b50ea35c6d89d22e40d65)
(br 88
(br 52
(k 8 29 0x2d4c69592564b8bb12a4087534a114d89173421169681555934c929891591b41daacad230a949390779c5564e09993a2654de84511e4a47d02e86509d96a45c458ea5646981d18aca92b1da53c4a89e9d60941ae3a8da31a3e9395241f45d83e9132542cc3e9360ca6b83e8feb684a92d033d9510621c2d8eb29e4aca18c522e0944a87d524968ea474af03111d1b41d64b9ae23a5a86295e45c94a6a03f0ce35c5b85f16a4d8458ea176478b295e4d43d0810d31d625d351de23c4a8cf1da4946145a9652524ed59294176de92d2ca25aac8c6ada2b24781d12a1d49d)
(br 28
(k 8 27 0x20642c8795927618426d1d08a44c758650d724c33d0716e166538929472761148996525a195170b517433c4e89b126654a496d2265649e9de09b28c898bb2f414e1b64d8819a62747d0b623a3b85f09d1ec3ad1f0eb20c4753b18a0626b8539262768985e84514e524ba8eb16aac96525a4f82291e25c4746b8bd2b46b8db57c3b8ad16e32c4182a93e44c29c41ab21764d86b9462cc25c8e89627403518c555b423c4d89d2b20c86d8e63142fc5d8fa0bb3ac2d4d726a3142fccb1de2dc23a194629ae4b92d13a0aaac8628bf1cc6b5134ec2dc4753b34c3bc0ee6d8fa5e86b8a48fa8b85189b33c8116d1de5e4a18d718a32c5f8db0ee1945389b32a544ac91d12625c4796525a4f4af)
(k 9 37 0xd71b424c518fa2d51d22e1848104a0c235c5518a0aa35c518971065383e91e14e1f49a96d11416d1542d91325a4081d07a2f8ca92d26c2a23189a12628c6ba725941b42d0b523a21d5908316626cb292d14e24c2e84d11e4e42294a2da1462953914e4943a8498228931d65d41e8a528d5108eaa25d85f13625c948ed25a5949e836ab22081b422c538319da494811f48b92925a4f4b2853a72314d882d06a0c25284092e2d40d5590ea1082093304d9022a92d22e4d41284d96a4e41e8212f412e2dc5f87f1ae0dc613820d4c682511e1142f89b07a21c5285517a5687583b85d5352b219c7d13e0ba4d88e8b50f621c2f87e33c8b8a711e3141ae1e91711e28c538311d45a52509f26a25c3508e9ae329021046351d18d61cda99d32a44c9fab2694e09b122e53cd09993124a4be85d2764d4bd0b5114082caa925944d56d0750755645396526a194b68a34b45684b88b87a1944392a16a1685e8950941f440c4d03a194778970ee5948b9292da49416a22c7d4d42f85d04a254a5069aea26a4756d11d1761764a8ab544294971352d4315650eb12e9385ba260d35b4b29da2ca5b4bab0a14a9283ea521b62545688b4f41345a8320b45445a87d10422c474951d42043a83a3089e97534a6248997923a5a4768b4a6a17ab6845b7a1163089e8ba194968474751da194398eb075615590312b4528aa148185524c6a7a1f43122e594184950aca7a5449485b22e594d298d27220820a5a49427c45a6a061254a52bc0823e95931a1345646d11e1d49d)))
(br 64
(br 86
(k 7 30 0x21d4301a724e09c532a5e4758bc9662944da3a674c89a5312494be86d0e650c7688b0fe28c698c34745981901a49c4d829ceb1361341c8da14e92859afa23eb682e86a254c0aa25a41e896aca081a7acc9813126444999d34a5f4b49652da6b98d13a5242c88f)
(k 9 32 0x4e986274618328994f136ac8c709e1746d8a30758ac9866d48f8b716628c9d4f4b489d83149d1540285d1b628d51159524c28618538b34b59517f181154c691b2c644c518b32a25a85a9595d48b8759da1b614e4e90a0b530d3509d5944a859d3d0b32d4d29692ea52431d2d0b34d4de84e9d602ccc34f4268596050f024cc317e44cba9474f444d2d6544781f8c697634cd29751da45ca4a3e2062ccc513631a2745aa56117186598ed14eb68d218a17aac90f0b55252702565f8bb4eca391725e4e8858bb25e4cce49d613c2e89518a26cc28752f2634ca9511b649c898bd2b23e84b8c32860ea538b717e1a44fc194a89271de598a321c2fc9f0eb2164f47789e83a2ec3887b5644a81165a9432b21dc5190e0ef4f49592f24e1fc2a8a316e7584d2140872d4b793b2961ecab93314e12e29ceb1469e83909a6385f8ef0ce51c9389f2a231d0301b64ac97092438ef2d41c88b2fa144269590ea1a85fada1663bcb896d2ce1343a903176898ba93606124c8989b09328c458c30ca96a5d9030a2134b68ed1f407a59ad216a07247d7506a9a8d310f20644ca888f946254ca96d10b14e2547d0148721263e87b116254439660a72b26443a8fa0a44aad24d4bd09987d2542a88b1a62c876893a8696a3a2a21031b623cbb08f29d3d22651c5c4cf1da27a6289e93649c4f52d117594b485d32a525251511795d40c98531a51c6785d24a1b623e7595720e4cc7691b24630c1a4439664ec3a85d0a733c818678ee14e2ccbb11d0aa5f81d4f460476aca1f44f47785552410e9e91e44c474a89463144989b2da6b8969650d292d2caa8827c959d67687d23e33c628b2a4ed68690a7a5ac884b43d25442cb291f5d428c4393a0cf5448f8ef22e594c88d706125463ada23a35c8b94f3225b4429755a459420c971161545a9b52965b44f8349752745186392a4753519909d1d631d2d44c4b44e81498a1244a985564a5))
(k 8 26 0x1992962dc6b9254740652d0b2368cf0412742cc92ad22fcb297514a56434833ca52ea2bcb29c515600848f8ab185a10a52f1b61fc4589f13a1a427c4991f2c63ac6d8871ae184b291d0f42ca6a0aa4d4658cf16e25c4d88f23e31c5982d0825645a8694f44f4969752ca1f4750ad0ea2d45287d3b444c529952fa5647696d23a24c2c8752ea5949eb0a26a2486149691d44c6b84110e36c578c70922d43690a0d207b24cb302947c4281686a16e1d46114a23c2ec7d0368254745299e1fc2149985f9da5d4968751242ae0c29a99953caf12d1da8b89d08b0fa27a759170c25e4b496524e2b42bd1d1649505998653c8e8af17615e5647d0bb2d453d1f03a8fa23a5a99e16a269170934d4bd))))
(br 148
(br 28
(k 9 30 0x824d90718a0a42993d09a25c188750be1949a8bd14e28c97b8223c28c8d2b22d431c6287f29628c9391b07332c4e84f9a620e4788b87d3bc568838314aca42898cf1de3ec9286d8c72d44696d0fa4d84507d1ad36c9389f0b20fa9089ea5e08f14d130c71822d49e8d217a4ac9b0120aa1281f42a89f2f46988518e3045b86910413a9e8fb0fb4bc29d2b10b18e8f81fd1f25642c898c763c3b52715529e4b4b69153bc14c5b93614e25c4789f16e28cb556429c1fcbd16e18e4286108530434863b2a2745a93d41ceb05917a17a89887a42216a48ac9de0e627d6d05e89e8387d18a49c678ad4ec9a85b8c719e27c3392f29612627c839d6106898aa9492140fa1eac60bd41d271070d2478b691a25612e6386709d3bc4ac679132cc484899260e644c9f05728c5748d07d12e5eab20ce1a4898c511a28c9a8598e656c5ea7a2aa27c429360c65685b91713619c778ad19e3d986508b522e624b49252ca6392716628c3d8970c22423e88f08a3046787f0599424b4308cf1a6594189bd1462d45e8692142156d11a136368bb0b22b49a8ba0c30db3ac9a8a1a562344f9270ed44c3b4d304ea564544b88f0f627cbc92d16e1fcb59de2424d8274ef41c484cf0730ea639420a13b430cef0ca1a45987d3140a48d25087d22a595952da234a786545c0aa554938c3166114a12a2454114eb13e33c288610625949a8652d45b4ad0292f4af08b8ca96a30c678c509f10663825127174598ef2562b41742d02ab2a544410af32a2b47b0734bc1f4348ed26c2cc9312f24e2ba1f5212b62da9e92e0ba6083183e9de518b691a5086d35c214bf)
(br 96
(k 9 28 0x36d6d5c44d8a72720c5552148a89faba6749293d13e4d45744d93d14e5e842b3232ab28ca9131d416607d43cdb5ec5752326a5949d1712ba27c6189b1de1b551113234574190958bf1d644cd896527a2c5bd08d5b4490c31471de4696532a3ac136b696504a024ea9632b26948a9622daa79270752d41f48305a8920c46383a91a2c44988f1b45b48513a27a08f3acb287d1954f5591b62ec3bcb316a2fc2b2758492ce4949b26a3144f48d0bb5b4b18a38db1d6a783a96549c6902086d5644293e0ea2744192f14749c5d82d0323ac5a85d14627c27c8d14549036c6904f29c5b90a0642487511e1b4288478692c41a48d2261624f8b513a2a80db2f4c315549c9e8291245f8b129e0bd524479d60fa8984db2a0925a85dbb22142882d04407d29c3f89310404529c768fa9595903a41c4189f07d6544d8c527a2340489d0ea44c4192f31c4e90b26e3bc4b8a70eb2bc9388713617451c9e89b52424eaaa0e20e46c5390b58c30d170269065986989715e3ec44d0725e36c8b84695d3bd2b0c30963e84987f24e9a83bd351da2b27592f33a1668a9252ca4f47d8b718e6550f1a44bc3f89b2261743a8932f4a105d058ada2fc978554416f42c44989b36c7d0a11242884d18a0d20fe7791a0ba45844c4684109a5087f18a6389f048c6914e1f4a88ef6545189f116234750348ea048650b6a923681f4a12d44d41935c29c2483f8c50ca2fc4e8191623e8268da14579)
(br 88
(k 9 36 0x7d1962ec6b87f17e1cc4b8833021344789333217430822c6115d14e2493316a90935082382b683bc9a9421d4c0a2e0fa598ad3220578732841248b1845a8552941d41d07d12618833c5d8b316a4ac6593d17e2b40e84532a6442988f0aa20c6102407a3e8154a10a31f55d15d4b4b291507d4941541d3025b45285d26a0245699127c25a248bcaba4843a82d15a2ba3e8ca1851346d07d03e96a544778252ca4b49293d1a625c4785d0c22dc3d9422fc154490620fa2083a88f12620c3f83a604124651791b4565910c08bf32220c5088f1d40926a2b4b69b608391e21c7788b0ca2fc0c4410db11610e2a91713e4ec6b8651247507593b24e45420b2a45c678ef24a13e5d8c51f43ac329664d40fa3ad8d1061fcd2825042b68268da08f1d40915aa489d0b50fa11e0b5554a727aa492d26a1d64e8459f60fac093324a57449c75882116116938ef26c0bb36c7783bceb4ac92a9243cde9350a43acb31275b41d6ae8574414d4a50c09d612e208bb2da58d170969b63148390b19e2cc7d9331061de7589a94a12e368369360225a89294915e6646292d13a0f48b1590a43ad5d242a783bc4d8871044792144c4b4524778cb3ac22d270ceab208b564ae8c5614b288aa92a784ad9545c1b6ca9331f6494a392b08a22c6287d19689844d2b2cc32d3510715d33c5b8af29420c89ada1d625c4e8b519626c5b8af226339422ba16e0749c93d2ca509490b30aa25d6d09b1662dc6d14a3142dcef35c6904844855922a2f2ae92b22e248613b217c5688f1d44e87d0d24d419012e2bc4929c9993b2262ec5a87f10623c9680514222c3eab20c4309352a2312e08ac85a0aa0623eada024575810322b4bd)
(br 56
(br 52
(k 9 39 0x7d0bf23c3d8d71061d43f8c68a393a528294bf2aa5d8af09d25cb281d5131134ac5d90f22c3bc45a6a26a26aaa96a0ea294c715516a6b4459250fa10414ca13222bc9a88a25642824d1310a5b48a9651164d45085961444c4ec4ac59a2613d5d12e2bc2684508228e639350ca2147698516a9e85284593a468cc93d1de35c3e93514a23c468453144ac3983998e43c6b8971762bc2288514a2d52f09d10f196604b69374f4418d30c325c2687d0a613a9592717e12b664658bb0fa2c8c707f2ac25cd7049a6a35c0bc8f05222caf0ca1140c49a8af0ea554b50559424ac498b33024d43e96d17644c3b4499aec28aa92b1ae4d84e90a6d8509351da23c3f89b0fa2cc5a8db1740db1a60e6638b20b2298b69963ac5a8659550cb565850c607a3e9420aa2485a9662ec2b25a8ab2ca0641292e1261d43e8cf17635d5d10f16a4288d136438aa92b0e648c6d91f27496b2a31c418d7052694c488792b1542686509d1d4d0836c9d20e23c284ef15508c6b8871562aad087f0bb60cab84f0926247d12b2142edcd189704da845b0a11426c938d736a61517093ab209d36d952d4678ac95d454564ed0b312b5553d14f1da47c8988527acc88f93d28e3bc878eb22a61451cd715e6d44296960425e2146392719547c5b87b20e3bc4ad3d0b555c69aaa4fc8b92d2766247698164417e3e8b50ca0faae93d4d46048d0b30d72ec6995938a1149988b98e2d4768cf29521)
(br 44
(k 8 25 0x8b8ef2361ecab8870cd130fe2148780423993511e0aa9e92b274db0ef0ea5090719e0ef1a621cc28b344c838cf31444c43a4e15a2849385113c2dc8791f22616e5d8a79962cc2dc5320e13ceb0b70a134c7588524e36cbd044d5918633cb69152421ec938db1da1423a84b4a122a4285eb0213d25a8998a2a8bb16663810e4f83d1263e88a9424b44585e9b60fa4549d09d494b285089311e20c288bd1669e82783d2b4af07d174157554b695d2162ec6588b0f6174554c522a3e8cf08521c698c715a5f88a95d1d613c44c5797a214508ad2342da508bb18a4d44685d17e594d7)
(k 9 28 0xaa96a5d8971da054328510bb15917e33d5d2423bca509a0bd24226c558fe33c8505a86292893a2a5949683d27a185294678bd09a4544d85a1542aa3e85e43e8d72d55d05a3a8208a517a6283a852a262cc618c71ae34c7696d27a2145796524a0b48d049b0a26c558bf0ba1592845747d0ba4b49e97a02a97a16a4cc899652aa0c58511349c1685d17eac8ea1f62cc218570c2674858ab22a5745d9891046b80c44985519eae86110a5285743a8aa2d42ec6997a5684f420aba4949682105a454d686b95a15e508850c233c2eb2a22614a06249aba0842e9ad05a1f4508ad3b425a554b697a1cc4b9951ae294c504cca11d42dd2d0422ccc695517e2b25e8ed1792d42f44b8ab3324fc698af2d24b46299d2ec44d3d0bd10456a421480fe1d65d8fa3144188f19e1844988d2f42d5791da16a9e857b2a2b49696524a27a24c938c519e23c46ada2b2048d714a0c83080a5951ae30ca115aae91524a2bab68831543f8bf15d29442856882049a2636ca114a10456a5e16a0c89e8930c42e80851d4578aa508bb042104568a548424c969990322d4859912d25443987f176454bd3022341d0bd142302a589317e0240c8c51212949e88d4d42ec4b92713620c478eb0fa09319e428b716623c4587f0aa06441cbb0bb2b49397a1551591243f9911f45696a05524cd703e97ac082d11a3689d)))
(br 52
(k 9 23 0x4d91319e618fb1a62ac30cc506b96a6589a9212b29e89593723e0944ad0b0ed1264b92d08726a4b4af04d4f47d85d14f44c5b88988334c35c9b09ba1e4e9661d41862566287b15932c599161745b8250822c92f07d8ea14c458858fe0aa6789694e4544844907da7a5542491531434c5390f21633c2dcb524e3142925a9f624e4f4d76542ba2993d1ae594610aea9e36a9e84522a49cb29550c50f42509b03a4680bc590920756d09b03d3145d0a70ea1142f82791e1fc41a0e16e0ea558c5126094268c32da23441113242528878a51f69a98e186958671cc67cb70876144ad3b0eb53c29d2f24e20e898d7061a424bc2a99d30a52834d5d48c21c5290f4945982bd7b1f4216a7913246b68234c71263153904e88241cb89954b431457893174524458b30921d43e93629e9a9de27622e898c329e18e20d592da29c4acef1592da1fc25d2b29e31d0f076b2a2aaac877a1e4b49a96d2bc2bc8b16d1212d461a720fa3bc4d8b71da0aa2bd6d35c484e098d3324d496887ada654a48d749cdb)
(br 16
(k 7 36 0x4292b21654467857036438496544981d1161f4898aa4b4c69552ca18e9e8b313d36c518ac8578c52156d11507d33c629131da24c2989b15a28dad08517419e1d4290f44b42516a18e164568b335a124b68c31da33c518255742262c91a3225c44542aada9a836cef18a2dc5682526a4e8d68b50922345b42ea6a0944e85a2ba0cf1556d2f421c09)
(k 9 28 0x5386185390a908909da14c5a85507f1f40e857521234235151362b23aca793b11a26c93a161654d44b84e49090ec295d16a154ac99e3e8ef19e1cc968572e66545587b16e18c4d8c716a0faac88528c4853d09690a13e3ea5e07d3b5130452b23bc0faac9671ae2ac4693d5b4318c709a1554915d15d10711a75833a5e4f48a92d29c49ccf00a27c2a83d13644cbd0cf17a4d48588d174154c503189319e524ca89b07a214579251f4768c527a31c15418e538c52aa4f45e8ed484484a31210946585e96a1f47501045390a24cc702f27c2683b17a12427c7b16613c1d01d4778d330a49d9515a4e43d92d2aa2cd2117a3084382a8fa564898ad1ae27c478af0e62156d01da428ea19c1d84f1862cd590c223c128b52ba18c09035d2b5b4a593d18a9a8628438cb24213c518ed19e30caf16635c498578b31f42142507d2f41f45d07b0ce248ad016ab25a88a15d0a75546f5252da3e88511e074298ad16d4f42b513136314ac91610a18e3094a1482d4ca8853b49a88b09f0ea5388f04124c0411d42914c1d53d0615b407a318b516e26cd71061fc2162b25389e8ba3a85390a49c4587d26a5b4928830fe2a8104750245b4ad36c4e81844e882054054638450cb18e2a90e18e6d86397a08a234a318a13d2347b0931cc1fc6283089e9132cc998299864ac558a49da314410cf18c054050e642875829875a7a33c9783a9de4dc8585993a5393b0873ec1d4a317313a8987da6622c4f4c30428aa10e228ce0db2147b07510a0289e82290a0eaae8aea2655476a560c713a4cc751cd5909f07594e30cc71f63bc4589d41c0824695a09e98e31e5b8830a63a8418460f44982292321e2ba5b8fe33c19cc30ef27424d5b1160a72bc8b95d2163ec214568678fe15e3a8c511413aac8e620857acaca8498870af1d44584d07a124468b30e61ec519ae15e1d4938d71d64940684311a24c2144917459)))))))
(br 156
(br 96
(k 9 29 0x5396513e18c418550ca2084d2a25541a55904d90a16aac8da13b292554c8ada6281928210a3e95d26a11f27a2ba4f5852aa3485d05208ab689b2921f44296528429cbd0348a6072619171161f42687526e21c8d14916a2881a44288215ea49da25418c0eb3bca716d24d3d0a393b13eb6927314968950c89da6b4b4aea28c0c8438fa18a3698507d5544b4768ea082ae83ea6a21e254368bf29e4dc898fb2da154214db0ed40c9a87d4744f4aa8778fb5b43a95d0c524c3193313335c20614a3a14e619172843b46d857a7a0fa77876ad228c3689552429cc687d11628c3a8ed18a2688e86328230c3e8538754ccbd06290a34c368952b2b28b2072574644850c8a3a1f4a12fa5446283e85a8da574a89c155447c8d2da594475350bf5240eaae85e91a30c4291d18a9e80b29e92718a1944782cada2fc4d90a0e43e87d8da5548b95d11a7683e91d2547f1910c52543e86917e0fa6b8468324b41491d2ec0a14f49d8bb2ba10a1f51f30a0643a89525e554592ca4b45a88d5e426a3bc1ae4989b27a23c45b22348db22e28c4f82117a0440481912a5e4b1)
(br 172
(k 9 28 0x2c412b6351f0aa5b43ecb113618ab99424b4644136c29425aca08b533c554c30b12ec134614b12822d46186517e2454700b23aa3a2944d9212843e8b512235aaa8c3282da8aaaca36a99836a164b28b310e254249d6c28b117e2ec4d82844a8b50ea2fc5b962c88cf14a30d5d01cb0aa883ec29ceb1625094f0eb7643ac950d347c284978c516a1d6968a3a3e2fc4aa7e0b23141427597a148488b991f2847d9b60a118a2c89529e2c45f8a196a4cd030a126c5c48f834ca14cc458629862665f84a976898b3048b0a2ec5393f18e51c6199917a2d51d05b491254ef4f40eac88b299135a968c2aaa5445b4cf12d5c4554192824cc06292f30c590e621c579422c433d0f136142142638af08a30ceb0493bd3d14a1262144d96512224e2496a092148daa420751641642a90a0a44d82c8fa2945f9411862445a8bb2a28e88218a33c4f52d13d25aec850b5a142618a5162142c887d16a11f28423e509d64ec938c32da0aa968c392a2ec3e88511427a508a524e57c9d8cf04a0f46192d2e2208c884ac6190e58cc78b32262ed3d14a1f4614b52fa214d297566425431095594998439422ac2c8bf0fa57c59a3e594468a50b14ec4a8912da22c53d471912ec4d8cf18604931c4885398636a5a8bf2063bc5d8cf4f55d0589762d46d15548425419e2aa7a6341886d3322949084d1764ccb6a3a348d28952aa664ed)
(br 88
(br 52
(k 7 20 0xbb2563bc1b4c526e0ec7f0ee314228ef1661f43685b4af2851f0a7116678698cf1d652846c40d6d5253312126a6851d06c51f1f6575495945b52d0953b403a254d731a2da50955242104769a14f436c7791d1855749e9d90221b4b52561ec6ba56768ab23e23a5b9761cc478a709aa36578ad91615434ca118a0da7784d8fb2fa3bc3f9751a66785d8cf2d45b457a7a52591)
(k 9 38 0x11d06d2ec209271de2845b8926649a850a421161e84518a2f42689a8bb1f415633c958fb1da49c9a8de942694b293d2da0caae8491513ac390a15d4284af0ba4b4458bd28c3ec5d8329d65284f87d30a4ac8b8771b622c368bd2aa4f4b50a126a0b4208450ee21c4592d27a0745e96d14a6982504589514a0c519e24a5635c22ca3057916299332840bcb695d0fb2957908792a3b8bb17e12a3288e96a1163687d0318a39de1dc5b8db09a2d415cbd27a44c4741d08a5088712a2ec4585796d17e17c474730fa21d790ca1163690615e3bc598bd24c478c203d9462ac9b83d22e2fc508fa0fa2ed21151554142de9a623a3ad351352bc1d63e97a0949685d16a2f23288f27aec82422f47d284478ed2ba0725a849a7a2ec3688b15404f94619e698fa1341a84125a094248724f4628498aa23c5f89b0830fa5a85d17614e2d46d11621c528320c40cf15d47c76b2211d1f4ae8b72da125790aa1565d85997e0ce194579a60a31f52b0a10da4d83e96a1c93d06d25420c8b06d21c1541661943907d16a418ed6444d93d10e3224a882088c88651a6568908b517e1dc188ab13e2548f8ea09514e28c7d8db1de0b4ae8551a64d48b8ca22c5d8908ea0945e830a255792da8e8da2ba4d4aa93d2d4474ad075064188120771f491057ac63e8fb1ae084aa8bb17e16c088354d4629791664dc0e921062754d298d1753b422809016c5e9222fc551462d45992103a0f422aba1341351f5751941ae3e847ca88727583ea4e2da545550123b45a8da0dab286ba7a21c1b48b95a22c508750af25549))
(br 80
(k 9 31 0x8fa56146554309a50ba214e497d1b60e5bd0a50a32f46102f2951f0520945a847c951a44297d0d76140e8c88a651da113614a998c8852aaac68ae8186ae95119ede89510a2d47d1361740eaf22a203d25490a6a628c88692aa968184c294a4d455077594569490b24f411314314e34c29cdb2269e8ad15f4cc658b24d5bd2aa2543e8bd16a13d10e5545293b6f4bc85789f2545e98a12a1294924446c18e5189f35c4f48d949314b5861a061ae598ad13612a528116a799e3bcaf0c315e5ac5294743c544bd10f14a4ac6b9d60c33bc62a760bd18e7595119e3bc628af47c9387daca2be4ed551472ca13d3ed1f03a2f5130b898a33d1711f1f644c9688b21e14e32cd724e5449d91736c3148f89311b30c679031360c6758a522e49d330ef0a52567d94f12b5bc879830ef47c2343936a4ccae8551b69aada1a147ca38cf2665949e84892115a2dc2caba3a833c5313d16e4dc488d31864cca19692f447d130550742e84f47f2f20ba3192a07222c214a716ad6829c951042da4b45a88a5d469067a06254b691f18e36c488d312d07571028e87a8665cbd97d2ea5ac50d0318644d3d1d64cc4f4d326e908a786b851cc7166538bd29e0cf3ed0307da861ecc311b5ad3d0fb1b69b9131671f657d1f1642d29b96d49c1f60bd4f4d4146679de1d61b67d9350fb3bc4fd1f14627a4583ec9aae22f4b51031f64d45192f24e43c6d87da3ea78b894f44c528ee1b61d65e8ef34a624bc97126aa88698998fe2d4ad0cf26d1d)
(k 9 29 0x9d84d5b130a1553149519e7340851a4ba87514662a7a4ec1b58d01a136ae8eb0c52f43ea92012bc84ec416f476814e3f86303a4cc918cf0951ed3d0fa4d46985511a634498391862ea1f4da9652e24d45545e92a2aa664410151947047729e2e25d4be9a52ca4ecc68c695ea485b4d76143bc615555e429c578a7a1e1868193318e2ec5e9134f4c510ecc91f0da5c4aa93b17a1f4d683f92a1864f43f9761766788d0cf18cad93308d29c315650bd57416c9326a3086644a94e1b653caf3b4184bc96527a558b20768b228c538190529e98d0da1f43089313e0e42a9271a64d44d8751761051d0bd0ba29c7d9bd0bb1b430846d0f27e4ac9794122e27a3f93b0e62ba2351f0bf554ad9331131552bcd306391a11a3f94e266286234d71a627a6391722631843853a3e778538da49c59034cbb1652d05f9262ec2088717a8e847c5909336c9392b063b8228c4582c9b60244d8d30324ecbb059474165550520748b9da5682be15e35c9b26a6949da924748992726e1f5d117a184c28ed03a5a8a5)))))
(br 164
(br 52
(br 172
(k 8 28 0x24e2ccb794b1034ac5d85d92b41cb19572422acae87699e09598617cef10264cb38bb2763b4658b3455072c26143a8c12ea254588b31962ecb68ed061aaa57430d3b4ac638cf0c32c652c778911622ed1542c0b51da56c609711569589130c4a93621619651ca5a5655c9792119e9b88392759416a908ae9364bd330284c32768aa460cf2fa8588193632c3a8832da59433d4710341caf89f9233bc2566194710e2bc4596f2ae2c453b1a61441c77a2a1865da7a12b19e8a93b27a5754f09397142c8a8ed1062acaf92312740ca78bb2766d8768b30d32a62cd2717657499a3e0ed05d2569e92f182618951624cc8f94f20e7d8918a18fb4bc85885a3e5d442d3b15f11e31cd3063a8eb2841cbb60c4ac63a4e23e1968390316531c4fd8355441c5395634a27a2aae215547c59d3d1a616247d151f6122284909561424f4c710b26c478b33bceb)
(br 182
(k 8 18 0x6798611b0ed40caf21d1510624c3f90b36c4f48f06188b58c9b09d2ec4f4bf0ed22a58877aaa1daa191e62a4645c588fb103554a78ed1632ecae877a361864ac6397e1b53b11729e8f836cc34cc27627661b2e60c678678c318caf861b0e34e8b86d9da3865544b11723c91885aca1dea3a4e13655c579b109220ca78c70da21626c9109d2142767699e694ae8fb2542fc609751334f4c686090e33c3ed1523e3bc304b3077a7a5d4a71153b410eb1a0e1753ec2449515e3bc6347d0912ea2bc598a145c4cd6b0af12a538c69da22eaa96214247c46d352be26c8b8c69172c4499551da49c2448ba2a27a7790336cd7)
(br 202
(k 9 24 0x23e4542ad3d1071661669192115640c9d86295e52c5f84da5e47d7b0929f62fc9095d0c640cb2b4a0fb35cdb29c912746289eac21f46788124228441cbb9211429296930a276be86d90355418a2e95d56c35c6d8c712e8a9de1de56c839171fc40c58c15e919de59c4f52b2061634f4c50fe56c4f53b0934bc40cbf0b19364a9ae52c8dabe08dac68a88fa762ec2a86b93656c26ced12a595890a10bb27451cad9334ec30ced0c14bc4887518a13c4cd6517e698ae9251365d46d9370b52ee6447d93f29655cd190725e9e8778fb1668f8a39a6136998ed0af9ae2bc628ef4544cc81aca2663f96208716655421ca112b484978c51da2fcc31b65944a8b142c2ca678ed24214e3b50b0ed36c8d86da3e20e9793328e24a1aeb28d31664cd1714716660c6791f3bc3b4998c71de46c858d35f4ba82bcdb12b35c838ef0b151d150ef1da91a4e1ae1de3b4839252961fd3d2362cc2ad4718e4842eea39a656c34cc99832468f87798612b1867787f11e25663a2a10322e4d97624631c3bd1f2422cc5d90742c42d3313f2162ac639150af34c3bcc11661626b8951769d85a8539863046b8589661ae4792349ceb)
(k 8 24 0xef2be5dcbf94710e13f18ab1a0634caa9431751634f52b0ef2fc4f4cf85d17e57cb29432aa8d857d3d0baa7ab1a6e42c35c77a3e23647c5f9772ea4953514f1de978618b199ea58bd93524a5f4858d32062745f8ab29e9985a96f05093a6193523e46c9985d18e36c40c3153516a18c468591426b93d4ec2ec6d8a708731c62cc30cb46c3283bc8713a2ecb513513aa78778c742c4ec99a9675835cd2b12614ae8c39d6306a78194b521c2ed690ef274ba8c2a7a1626289a9422c6a58778db30c624588ba8a858ccf19652c6385091f2d42c52b1861034949a98511f36c8712b5f41868aaea24a5f862862aca47d550ef48c454aaa8e20e97a4e13535c53d032761754f49a9f61367589ea9651c8f90b11749c95))))
(br 36
(k 9 29 0x938d727c9e8eb18610a538538bf2f4908409b622c3684d0ca234558af0825544f49508d0af0fe2a82f42294e59595115634214050220e42e8c513d3b46783d059254aa84d2842da5389f10a45c7698632c7d88328647c9a867a1653c759420cf2845e9de19e4d88b85535c2f4418c30d727c7f16b2343047692a1021825e8d31d42da618b69ae628454c1155314e88851640ea4ec6992526a2acc122a314678bd0a330c4f88d2ec10aaa92526a5784d1f4284768630a21544548d05098a4a84d0ea168a88551da5948a93d1025a861c2ec5b49b2041426b8cb1162da698b517ee283a94e0ea2da509d616a5781d46293b0beca8da2a9550d70da32c5d8812ba0821b4eb2542684a8ca6341e9620a716a8a8285790b503e99e2d4519428a9550fe6183e8ea2545884a91516a284458853ac14e2565fc7d9d68a88b11558c1d4b51542fcc50a110a1d42a8838fa76851d3f1a61a6d8a7a13f1fc618c512a5d83a93d0b13b49087d0325782d425575206315552ca55c9984d0aa4f49091512b5744687d0b43ec6187f28655458d3307a1275553f10b22c2fc8307519c14261aba18641cbb15e1f69e93610e186768d89d62ca2c55d31a4cc1de43a2a28e30d0b0ed4ec47caa84aa564189594709a5ad4f1151624d88f89b2ec2063b5272fc6285d9474f412a7585da064f4af30559)
(br 72
(br 182
(k 8 20 0x779152fd2717624ca38bd18a33c49d070bb4f441c9e91629e49d0313542c36c698c54ccae8fb49c858c659cef1063ec8381f4cf1f62e88a89f36c2ce1b9592565f88a92324e14c5091e2fd0b13e174659791b631c7d90755445c9185329c0dc5086311e29cab11713b33c4797613b4d49eafa2065541449d22c26e938fe618319550c52bc6393d1f65749505785198a2fd031034d42fd1708f5d49391f0bb41c21cb18af27622c8191b16b314ef11b0aa5e48b94324e24c77849a2a6d9ae25646c53861a4e4cc4a96b12b32caa853a8e15623d1f1332f40ae8a8a32eceb)
(k 9 25 0xaa8b390b33c5d9861f410640c7d91f4ecc52ba4cc4a87789f22e4cc3e88b24a634aa88f12a75875aca15a2044a90b18a5382fd150ef4f42fc3935c1861864f85f14223cef23e146678770db2bc4a8618732fc9d07597a29c2046d8bd072618cf0ba0a742cbb1ae2546313d1ae1d6c18bd17e5a4858651172555f0bd2aa27459c92986104678951763145f8fe13e13e5941998614e0fe20aaa35a699031552568b8b1a665f4cc821c414944a8568a117436d2349c29cb188d87594e568a19ae1768f85709995a4985399e07265829d3d314938439272062ec8385387720e679172744f49513d17435ca78ab1d62ecdb14b24e35cbf06191714e36d270b2986859790cb58c30ceb1651743acc715d2ec49c7789f22e31aaa15d30c8f91729e2549387d17e2b4478ab13e1fc5d861aaa5e82f4eb19645c4597d15528e33c4588d2c69d9852361dea789eaca22e22d5f34a09d21d250ba2aaa181c9ae17a595272bdd11868395f10742cbe84fcc33bc3d9852ea266a595512f4ec3bd1507b4dc2fd650bf32c8f850cbd146594b18bf116554c70a71d1275270eb0be5d8950aa93b3bcb58cf2ae4cc91861a063ec3ed1512a31cb28bb23e6288f92721631495a9e1de20633c50d071233bc41d2730c4554f11657ab212b0a158c62986186578bd17e216b5861a7a3ac594629ae1b69985ac9d40c5f4999762ce3146d16955449d8509d69535))
(k 9 29 0xc313d09295e134498c51f6638db03994e24cc311645c8d93b25e48426aea08cad933116186278654af08730cb298d2763b430ccf1044ccc50af18e9390a50863aaa2545d87d08708b30c9399526628c33c750cb1fc6d82cc851cc5b49509598675861aaa0c63ac27c2fca70a32843bcdb0a720c2fcb330c3ac7707d1d429c3f9650be2fc8f8770ea9e88f8cf2ec29c5d8830fa3ac2888d1421dc3fa0e176a78952049d05d8cb2745f8579421e825e5398e2ac5989f18a1745f94f24e4d43e8bb2aa2545198d15e1021e97a3bcb692f2b64cca192731a5942b89318a22c6584d07a4d4768cf0ba254598a3284d702299e31c1088f1963145e8930aa1b63b44a8bd13d4cc8195d1de3ec75043a7e618578f61342755507a1746b84a0c4368194428bf24e7593a7689e98646c9585da8222d6d1671b442c052ca4384e832054cd87d19122a634aa8412c64f4578bb33618c750bf53c3ac7785fa4e2bcdb0938aa29c5f95518a2bd2f042ada1f4a789f2aa4d427d2709a5e8578bf1162ec21ca70da6b87592522a0ed59d6d0c6042618152840fa2ac9314227c368810ea2e827442d95186134628fa4ec4f8bb18e2fc6b96527a284a30c50630fe2eceb2541546d8a327a2da6b8c718a13e5f9171f6256858d34cc41c27cb29431662ec214ed23e36d3f26e18629c83a4620e47d4f27658c2ba8f90b52c10a7689d49c1753310b2ba4a849c6dada3e8a397e34a28e7695e246256438a127641c5791f17653d150af31559304154ad))))
(br 168
(k 0 0 0x0)
(br 52
(br 224
(k 0 0 0x0)
(br 172
(br 144
(k 8 20 0x5aa1e8a89311e1643b49d11d5d43b52d23e09b2d55511f25a528858cf14747d5d11f1da4ec898ab14a22c831c44acae98616130c768cb1562bc8f8cf30a5748e91563430aae91a29c5882a8c283d15e1de5aa2a0aa45937226216ce82525a1dac682cd2b2744cc5a88ea6e6548a8c304a41c8f89d6d414a26cb50fa22c57885a8e41c818539d64b4698c731a30d5519d21e1fcb78c723e51c8a8cf1da6d55d0c296225c4b4ed15f5548a8c7124a109d0715545a8ed2ba47c5782d5b5474084aa94a1dac28ae94723e1142e87d2c21d4d28a723a6158d07221e468b0a2a2c4bb)
(br 142
(k 8 23 0x2d4388409d66b46988a8753ec458c3b1a40c8707527a898b888222a2e82a9b65082c9da26c1882aceb08729c3e8af0e20e24b89b2146145a87d35a2fc5d8ed15666442ac21853b46d050a2a26c428652c21c45f8bb1da1d43681d2443b4a50509da23e42c9110a15e498bb1de1b4950209de2044a81f46d1023ec5593d142c28292c42543a8852663b4529990520da208311751c49e8c70b22d4b882e93d31a4cc7689b09a1f4528b31621f6248b5284cf)
(k 9 30 0x832ac2745fa56284a199e13a7795516e13a5d8508a7304629861144fd5f0db4542ad4f0818e65fd3b050871204538bf0a1a5eae8851de234c18c143c3a84695e15e12e38b0a15e5884aca114e2142cc87820ca144c811822bc44d851134ec2051511a4384e88b15e43c63885254226508a70a11762bc3292a204910c71da51c418b325633c458779f643c539150cf11629c498bb0fe2fc4e8979b617e818959de2dc4ac87048a564ccb298a2569d9862e29b82453353c4cc2dcfb47c33c40c30cef25615e83861a1e11430cfb14e36d991135743a8aeb0a57c9da462c82bd2b0fb47c558a728e17651ca993b2ae1da2ec539954acc70a1a5683831d5f20e818898715bc51cb70db0db57419cc714f25457a5e1663044a9de0b74fc899030b330c7d88b3b2455710afa5699836c9d25642c2cc8b2662ec7685b94e04a27495164eb12b1421064085f99e1d63a8408b32ec66d4f12b1132ec951ad5544ac5a8751222fc67ae20e29b84a95e4d8979331863bc4d8bb18a1d44692310a44cc08912764dcc68312aeb0a7a062a7a5fd3f19e20e9d90b1072dc624752be136a798d25e18e17e33a639911c43ad3b18633cec9764dc40c85a8e1b61656d0bb0bb142638ab8731762c4438312f695863a9e12a5986452b11e4bcbf2da0bf4f483a8e186294cf57428e4ad5d0b3284a78af0d329c51c858a53ac2459d3bc20e2552b0412ecb68b13320a49b9471b4244508c508a6347dac20c71de3ecc4a762c46d8eb0c66545ec9b1471da698b714e0c4b2aaa049966638ab12a6344e9570ef3ac488a50c32bc4fd3316e2ec44cc897e266a384bca112a2bc7d99e25e538275130821883bc45122b08b6a6eb8a5a095b5a51c51d4f2261426193712b28e33ced4b527)))
(k 9 30 0x99875a165da6641c778cb274418d7095aba6784e91a58c26a421914941297d216cc84ab0a2144844841cd955745294244d212666b4538fb10e42c309d9072254484a10ce20cc28d7204164910ad93ab2816ea59371966d95b2a650ca7848b0224a584a145430a6048daba654c685d0b219650a8e023453136244a1102929da0d324aae9622aeba860c274ae92f1860e43098d14e285952b64952129e242b888503a93ac089096221652832a38a4253c5092b2c28b89127659476aaa0539423bc8a94f0a144d21030942455ad062214cc8fb0da684285250ed2c4b88811221651d125314594769821dab6861cc50fe42cb595d26622e539b516d22e4bc7795b24217e3889527436d910c34945896530a256594af8cb1635aca592526610b4ad070c555c4953f1031dea3a4e1474ec61cc898934a5bcd096530c4ad5d14e2c68b97124aaa8858958bf30c4ecdb20641c284b12ca57d431631de4948a965162c08b293b2662ec6d8b13ec2ec29cb896f2ca5541e8c324a4ec388bf31458d3312b36c5d5670c5644908b6a2a1b66085284b942589ae0e21ae488c11b66149293322a2b6589653ac16222ca11de2dc2c4fb1761f62669594a1424a850aaa2669286517e164388c147535)))
(br 80
(k 8 21 0x4bcfb28e53c489370b720e628b1a163b4678a395e35aaa8488c519e45a5a6146198e22c9587f2ae454259031f62cc4ccb721e33c48a5644c979232ba2dc468550b324c44c9d0cf60c62986096538678952bab285788791641c2552f0733ec21d150c759431d1f2661222e9d620e28e758db25a55487a9e9e829e959136647696326e555270a31271231962741d52b3ac9b94e185104ed0af43c13a959672b64dc8398618a458428a793a30cbc9130c622d5548424493848a664dc1d48715e22c33cc307727a5e80e89a1335e49ea9e2a61a69ea2a13721c4f4eb2064bd3f07f0c34cc8192f1162bd130d31d630c1d4b715e4f4979da26e9082454f03930c458bd3bc1866787318e0c665cfb0ed2ccb59130913bc5acaf33a216a789e91314627d334ac15eba8752551d)
(k 9 31 0x1742442d6629163ec274a75e45ea5a3b4cc88d30a17a24420430d7f19e28c5b92f26e47c9194f27428cfb2663b44bc318752ae47c9992d08b48ca794e2fe558488c31ec36d650898bd0ef2ac91254cca7a20e27c12a559791462fc274c3244778cf04897a4b4bc98a13a598155d92aa254b71da665410bd9234f46794b21e4b44a96d33a53c4e97923e1b6538ed30a57896a4e06193a899150a73ac638bb16628cc295512a49d21044caea424e9ad2e22822a8871665b43d99930a2145049511a29c938cf17a13a5b45ea2a2ac7688a95e4ac7d04095d1de39827a42b326147798a2344a8cc91335a5749389f32a0a4768fb21e4884a8b73ac3ac244fb2f44ec6784f0ba21c5e84e95e27c44d9d0db3b4939860c517a48aaa24e8a84f4c30e621c57966186254ab9331565e44e95d332674c294f1da43c938fa07d2745784ea3e0fa62933015c7d2755d10e33c768eb0af454c288d4847101089690252c6792f274c283897a1027d843c9d0148f84ea4e14e468538c30ba2cc55a2a13a768a30852bcb28952aa1f59106396718527c4a8499561023a8b72f4bc83a8952aa3ac899792bc4f48b0bd29c8584d0913b51d07729e2fc9b8ab28e5b4438638bd1f69f9022cc558a310a2f613a1543aca70ba9f8bfaaed888eb1a18681881a6623a2147b4f427c518ef0a310e4bcc291f29e41c5f90210e53a2a3149384595e13a29c2148713e2fc628af1462084fb3a5942e21cc29cc310e2bd3d2ca52c9398555442c3ac9d07323a42a5a27a5c4969da22628cd684d021ca73ac3f93a0aa618c510a25a7690f1b345453d552ca1ec30c5d0152bc455855e429c968ca35a474629553322f4a38ef2ca5e4c28552ba368698db1de1547d07d93e0bb17a4b5d91662fc328321f4b285ea2a3bc938ed1133145791d332a084f4538bf15e21c412ca1fc5b927116504bc91d254c1)))))))))
(br 133
(br 117
(br 119
(br 135
(k 8 31 0x4a49d96e2ae498a12c22765689bb1e2ae2d4b10949572dc2b95f276a789498a16e298a184b47c488748932dcb30fe23cc2862ac2142588ad16a2248e85aa3263ca387710648c518a722c8185a8fa0d24a43f91f11f29c4492330423e5a94f14e4c8c08a35ac29c29c7496e30e8e89114f1f48a8ad1325e853c6089d2cc2585baae16c2b87b0c118d171a217b1194ec87316484a18909425fc4dd6b11945c918a72624545e88ca52146c7850ca355cc31290b72f4619372c223a5085e8a34c42dd23083166c78988ee1869a8518a627a498aba2a29e909190b51a213a3b88f1a324c91a3e22cdb)
(br 142
(k 8 26 0x2ce6894e6daa28f85b09a1a4b489122a2145492126616a2462cc2695f0b61dc5894e26cbea7e1312d58f23616a2a4749691324a4b08671665085891615628ebc93122e624b09692523a44a9210f650c338992669d8a293f2665ad030fe30e284919172662d4688990995842488da52132a885aa7631e3a97a08b21cb58a52aa28cab9371662845e9310a329c29d4305197a3f9860d129c8c8a515645c3a9210db2449989b2262542525197a9681369b96a2545992316128444d170b50b64fd331430472d53b0a722e5489b8b514c4582a251aae6184588c94e9696e17a1568f98f13f55c9d89513522456459d1f4f4b4843a8a17a6183446740c4ec8b0d10d144c61a5a23e4b4a70b3abe26e9e87b0fe25c91a6614e12a96903484c7)
(k 9 35 0x5e858a9e4187b14a4bc8989491e2642996110e1dca490715126c226988ea2624ccc70bd3455524614e4cd15062aaa2cd2d017a6da52aa9156342524c49b97a3149791316a2523a92322a5188b84ca5a564ab0c7152908c10c709d36c9b8e925e24451877376194b08a48d125222ca28c145c8a894a7a0c4454b513d25a4492330c2ba948591294c44a97930225a908b52dc604bd275494c44553709e5bca895529a5748b88b0b55149793f2ae4cc8193b12318a45c528db17a9688a84194e2448193b1169a830cc517c36d43033a5a45c9790e1d2264ac8c52f24fc819851125151f13144c14e6183a916908524a33564cc4e91722647ca288b206484528fe27e5485e8b52c447c58523226608ad8770f614ca196b26612c5e86712129c44cb514a2a4c70ac8ea1d25e833a5a4ec908a92dd47232051a926248922647c9189f91f1d2a384b5714f4525ad0c49d24b49d91f2f2c087485a2c44b449171684c68a49452462e2968b25f4a685ba4225a52896932236224459952a42e22a8538b55146889d14a28c5484996214a63a321454b454aaa0a127622c63a5a17c5897d244ad)))
(br 99
(k 9 31 0x25e8a8bd29a2649d94312e30c29caca6e2d45484a44d8770fa2525388b12d244248c09126144c8d11d430e9496a294598a90a10db0db244a71522cd490a71322ba624988ea13c438b312c36c9728aaa81ccd310e1742487d12a22c4b8711292f5210ab14a45454a6a09f8ee9887b12e65ca493525a0d11dc1dd1347ca188b2be13144c4b89916e294819352924dc7f0c59432624553d1a252cad94e2fe57d850a2a264c49a96f28612c5293f13f2a5611494854723226e2621b65c43992332a5f45587b1a2538b88db2244c5890db0e44547f2aaa48a291f20e664168a529a1fc9904cae28986995220e51c8991f2aa5c4cc9a10aa29429d234844f4610a50a72045b92310325a6d9454642425c51f25e26c8395713211f5c51922a554819da5681791f10317c9193b0890871b68c891156232979232262be8b8bd14a55455c979132d650cac91747c295294b457c0f45b2469088f8fe5bc524c79572264844896d11929245cc7afe574232568349020d2488b89122952d1492f416a9e8920b25c5651572ca48c5eafa20e47c59a6a242aa88b9213064bcaf9bf2fa25e55a621362cca1a520469da7e09fa264dc9da624b48f921286a397614e2265e89b1290bd264b494744cc495b1125ac769292622d653b021da9686709b2dc10e9684b27abaa7e2521b63fa2e09b1fd8f09b1a24f5571131592d43e9612622624f49b9232c268969186484538db1dc4fc69849aae4b44b89931e5989e898a42af89511713c21c3b52d0854f4cf95f32610ebe88b08545cc79311b61f4538952de13d1927640c1fd271750952261985990e25c4f56b0932843e8490a12242aca38d32623a8c996b14c2cd290a145c19d3b049a262387b13b50c09eb394e0b62ec438930f63b4db47d1d)
(br 91
(k 9 33 0x26e2f42766653113b4849684dd2d30a24cc0957276ac89495941c4a4bd12d204276a3af2224750891b68a828cbd3a429d352322a41dc10c6187311a28c949211374bc9195115625c4f09b89726a278a610e6d84fd171021f86083492a4845589723c11e44c83a5a20e908be2a625a909262ae2f4a91170a31dc68d3f4ec1465e8ab12e2c45287111223c7f2ec5989f92f26e53c599710813a436d57076a76548749420db454969121d2224410891fc28a8392610226254839092164a897125a454bd08b912484552b445c2ccbd23248c4b49884d8b51290fc748771122ec4592d14d56465d311861123f85495a48d3715b13755c9887f4653f0968b32269f89b1465bcb0a8627e9389185e24c9da3a0ee1a49d9d21c456966166ac85e8f62c44ecc112e14e2cca90a763c6445b0a75945d821ca728c4ec1165ea86594518e62242f49094b25e5649d8890c24289daf22860bd4dd535ac1623a53b4643a5230a193d182544b295528a49c9ba76478162454b34eca895d2aa5148e92725e242514aea7a76848ca91d2534948890b350c2a44511e17a30890a76508438a18a9a6e5387b26a1dc28653a9e23c4a92355c4bc518891d211e8c85ea465a845953246464db03b8a70822042e87f236254429572ccd18c129621c5889b9424bc55cdb17616c3d8892ca8b89f93513b484ab8a315a16cc307723655c9f88f29a4ec55c8a9da4bc4487324d0f)
(br 83
(br 135
(k 8 30 0x10e5642a58111a2944c94f0874a4af84f4bd2ec2045d9d227aad859b1e48c2f42cce94c414c5198623616628d3729653caf91746430c509290bb4556511d16646ca29652ba4648a93550c4f47488b1869082cc870ae4a8731324a53f26a224a79652b65ac1e6439272b653c9b96b28ebd95d26216caf85990652c9198f0b310a518a597a17a748598f309e90807a598a521d6713f2b410e598f32463b85747c2846096214f2ae3b87497a3d89a89fa3e56c5e8e92a659493)
(k 9 26 0x156102698c314f2cc3295b2661da9f88f0bd1763056115a3443a43d8952a434c599b6988a4a521652151908c91e57c58a5a09a846618db08f2cc21c8b29e2ce5d87b1369b820d4f2b6ab808c96811b16aa8870f62ac564ed28a4d48a9290ab1491d24a4ab9665949688724279836c554d368c1994f1562cc0b0a92522b4558f314f2cc9a92114c2d4559362422b2a48e956c5245e8b52ae30c9f8e925aa389fa3a938930bd17612657d471471832a25d9062444a55511717a204548d112a21c4b9373cc5444f09122e242a39a60aaa426887726e5949a93d0bb2f44495130d070bb50c3051d17a5e4ae8d109253c9094917670cd191b2cc57c5d8b59373365993523a56cf309548c3cc909a61e62cc90a521661d54310e5984d0b61ecaa8751322525e8a528e2b4498891622543ccab0bb48c2f4e91a6a88698c128e31421cbb17a3cc489312521eca914b3064dc9f9291d21d41d4f30ad34d171290975543ccd30d3262a3860a3a2242f44e8c13443ccb5122508798971dcbb2cc8baf61ec4986716a1cc4496508e16c3a88b9a662c298910629a6a382995a26e94923286c9829eaba465d48d9930bb0eaa182b19b14c28d8303129e20cb3122176045204449234749889114651cb508316a464b10911431542448722e4844688e97a2ce548a51322c42d95a05321c50c5512216c528a59666884181f01f1224c4d19af33667cb3957316c992631e0aa688912ce4c4c594b106214548b31262848f07b0b624c3a9231622f8d336d1f))
(k 9 34 0x13308f2ac62826d372ec8f83b9a617c1b63385e8ad46c5d88f0b13145a966232618c5a8e24240c8b821d3709091ea19232ec10a47a2a22a50826e47aca604c794f4c4232479452428f8bd0a89069a8548a34a425c932b61da4844846292e344608991594a423c9d1372363049a86090e588a9890a06264e908fa3240c908e909756c930d129a11e8196126a2328d89d146254748ce24212e8f8fe2c23a45a91f49c4a4a10932f42558f030d3b2744987f3322845e9874544647992713b484618872aa8b825d3b22e63c5e8a113b565312cc08f4a4c310e1fc4194f31e1828f94515a1dc90859a2a2c49a855c7d1a230c8b97611e8c84848f23e8189b96a1325e9b68792d2262a24fc9485f25a1fc3ccc124212e588910bd254304c50c614223ca9344ab8e90d245cb294926e2d427845d2d0ee24cac85f15d4848f12d3044b4b3a3e22ea28cd85f2a450c49041887464bf95d25e14d3b0c12423f89097a0ed2a4968bd4f414a439934a4276cd87f25e02d35143226a384e95711e8a98712116a23e8b92e11934479aa25d89092d1a22f49e93528a2769f94330e5442b47f55444c464748ad21c4891605891f115524bd2524b84383f0be5589d15228e6088f14a2b4489a610e0ee20c4ba2e564939472364a420443a4210e458a39213a425c2b5212f43cc2e97f1d25645ea2a25a1154bcbd4f44b49788a9d25448c8a52b24a44130c5242ec3ba2e2840a65d91b2a4418911172b44c85496a13f2ec798a12f44593683846cb528e166a19371164cc50cc315623ec38b48b55d4698ba93649d1d)))))
(br 97
(br 116
(k 9 34 0x9120e23c89a7618aa491651c2b4629762424b87f14929c4ed2f09708e46c8993b23a1855708b24c5a8fb2ca26a4a44d56525e4dc4892b11d4cc485272264c41dc69a7611b27eab9131163f89d97e22a474ad9431b40ee538489352849487f17ea48698a71165688396a8b88e99619e19ca112729c49c7f32c2054b0f32d620d1b09091d33d570cb4bc5ad3f1370538aa9387f10e4744182848e99e9faf608108e2844688f0fe21c4192f29d4713f64414619ccb25220c9590a2624648988d142b286793f3ec28c730bf1364fc8b10117411e67a460fe5a83eca719e4ac9d88b0972848e87f1368b8808e212e6287d95624c1428092b25220c38899097184438bf2264ec8d8cf126838ad08c9312522d49b15624c5195125e29c7d93b2264dc8e9765e88b8cb27e16a4496e03697e4b9312422042c92710e26c2649111a4748085b11e07755ca50e622c14e4b94212e5b817e24480aca2dc9391d29cd30bf0ce405490bf142568699870911a4930a723a4044388d11d2142c653afa1c4a887311e22c938ad126284bd12728c5d9b612727e4b9010be16a49c4c97e1cc508a515a3145b88b19e4ec4996624e2a24ec909170ae4dc489591025246281469b9e64f4629632568c89e9265f95713d4fca38bb40c44c2851d0bd4ac3f8b1a922a2ba8a8b0e142a585e850a3a484a49452b4418988894fc1fc6918a0bf14e142a48bd10e2dca30fe2a2c388324c554518731024849492b2149d8a58a322c2244ac8b1542246294b0519428a93b14922c9102d45928e564428672a222d1940cef)
(br 140
(br 104
(k 8 29 0x14a33c9a9490fe40c6589327a0925e8590ba408534bd1f41e6528cf0b2ba8778cf4541f5290ea0941f4310db154388408cf2424f42c94310e1c429507206524c70a30552f57104085928c31c4921431c478931163b55903b94622c8383f17e0fa5e90319603d3bc8392627e53851a5a214559152ca4f41685fa862b42948f1b61d4990ad2cc17e29c5596d22e318878ad4fc43d2b14a22c4c453a5a59c778ac8cb0e2ab9490658cf17d3b0a524c2626794907248c7d18b0e22fc96a060ce4dcb30818c645c3a92314a2643891e17e21d0708b0fe2ed1327413a7785194e1749787f2024746d8bb12614e639070a33ccc1)
(br 96
(k 7 18 0x6390f28cef0e245c4287795624c4b84493620c21cb30932ca3f88797610226c2d8932dc28c81a6a1e63bd0706d92e40c3f93725e41c638a19460a323c4d90f3bc2cc479325e84c840a5a17a3e89d11218e429452864742b2979e62cca7)
(br 56
(k 8 24 0x1354d47722650c988cb1661a4b516e2ec4048e9131b65284c88116432c3a8ab2ca0f4898bb6646b49b17516626c5b88b0624985f84096a56832c4787d1365a89963420632cbf5142649aa5a14a698850cb2064b45b93d0ef08cab88f27416e4e8c710734c1dc9680c8c25285d50133c2dccb04b1f4274850aca9a202a284ea623b45d53d1452b2bc889b3229a9596a1b55349aad21264043ab2a908167264bf19e41c6387509a2ec9896a23c16a5d8551f49a84c96616a55836cc72b431d2d07521431c930ab34cbd)
(br 76
(k 8 26 0x7793714e8e8b319e41c639a129a5648a85fa8a45c1664e84396a59c918890fe2ac53a6a081a6a5f87798e2145389b28c2fc2caca1e6a1842a5e23a51513103103514db13514e18ea18852c620c798ab15a2cd2d07f0a540c8f0870a70ef1dca315a26c4186396645c4b82c90a23ca188b9e62062cc7791b43c31d1304f41d5710f17e6585184997e2ce4b85f896166204cf1a623a63840a86274478878ef1f42051704393b2cc2d10312b3bd630ef22e32d2f0812d628847943126164428cb166594a70b526a34c4187f22e23c1a8610a219432c591de26c408a30fa6d877a260b54746395a2ad71029c592861dc4d4cf4743492f1b61de8983485a8b250c1682551424c3484992e5988e86a2b429c8f0a891b22a31ca71f4bd)
(br 48
(k 8 27 0x4eca512e40c3b88925c898871de1fc2c8931f425c3511750c2064091617e9884996606394a46d6726221c4b9715942246d9060fa3a85945190224c8f0bf1351f4ab14e07725c288bb10621c558a30ea29c598528d2628628518bb2e22ac8f16621c418930ea968a18a30b22941a45d8b714a28c812421469885b98a20c53834966146498448ef1668988f2744845190314e2ac5990718a6583cc33902194b88970149665a88f03a14e3a8450820442ca4e87710e654209451564a4cc8b209710e5c4810ea6287d10642811e3b88b0a540c2e845a3a4c48108116c558751061024e84788a0fc224cb2520b72057108124cad)
(k 9 34 0x23c11d490fa0fab18a3a2e1de9794314921e11cdb08f44c4385d17115a5346594325645cb48a70fa524b282a8b54a4591711166283185a8722ad350a495a0b4525430fa4d4c707795a21c6385691e20c3f88514e26c5b8a208758c2d4bf0ba29c898d208f0ad2d45d8055248e8850fa1a40149b0b22dc628ab226a28978bf0db2d4a502488b33c14326c3d2ec22c830b21360c86904d23cc6898a2a29a9e8148621de3a818e9695720e5a4a53b42ecc507329c514870bf25c294918730b25943a897214a48cb0ad24c31c4384b1b651c958cb106474878ef17e1743387310a0e62385906d94e22c4191e34c0590f442aca4f40c95111512489853a3a51853a2e0bb146148850496042788307d34c7508a81a514ad0a727a1d44188b3022b48e9450ee064399261fc19e5398a5e8319469688328a2ec5b90313619c3f8770fa6649a94922a5c43a81909b3144b4a719624c3285911e1a44b91224214a6389092e27a43c3a9b61069d887a3a12432c5297e176898590a522434c9310e174550c507f2f46d9131de45c678a52cc31c0ea23d0f27e0ea8b9370862dc6390707d11e448818890ee49832c473b41fcb30774840a4870390d4971de10a52844afe0ee23c4197627632cb683988b2fe438f322e18c9895a04f25c174830971dc5d85911e21c5999e2ae4848d88b1b64c4768bb1122c6a493b2ca294428cb0bd33c2fc8da062dca32d48108114e2943485291e44ca19310891fc43cf312e12e698b30d30a540c3187f05b1f41f8478ef27a14c1f8d2206598448409e6428930a225a224ed0971a68a822503594bf07f1310d2778b32dc4bc45cbf2b24d49d84107e23c77a0e04394e408b720e4dcb688f1666584c49693b2da1f4339021968191711e262778b333c9d))))))
(br 148
(br 104
(k 8 25 0x93877a1e13a7988f12741c4991b1592426549d29c4c8ad11e45c528ef1562f47f1f610e4592304e90a26253927142142778ad1262f4969b647424c539760a136cb70f316e3bc6592117e2944f0bb0672fc3f88b14a14a429232922845e91d09e6783e93523a099285591f60fa5f8a71591cc3689390a10a5650f0a711e32d2308f19629cdb12b2945b84745d8895446091b2c622c659260e63bc45839a3a2947d88f10a9684389891e2dd3b28c2fc5b8c11e645c8388b2462ed1307310e1de4eca30878ce27833a5a10e5684592d44c12b1d4319712842584d0b64f4b190123a5944292d3042142dc873ecc7)
(br 96
(k 6 25 0x20e2ecbf8b515626e518870c729c4592331a25eb19710fe2025b89ea4e4d49f82ec8945c4fd1d0a720c17a6da1e10f36cb313b3bc07a6d9071de4d428d2312344c5395b4ac25cf3)
(k 9 26 0x1f42ecdb15a1fc2ca6d92633c6384d89218e36c3990a10a24c1a55d18ecc825cdb18e2ac428da0c724d35067a1e2fc5586315a658428b724626c8b8db2ca2b425c36c7f32c3696a13a43c969de2d4c096d23a404db19641c398830c224c13cbb19e43c7785926a34c598ab2f45242fc3a92721e55c47901176474274319962b48982c96e1b42fc9336c0fa3ecdb0be33c698a720e44cc71134b4474639de16e9d89a93b17e5291205ea422264e8e22264985290a17a9784e88b594a485690e28c6591a19e3ec968f309e44cb294919641c3a8d317a2ec2244b8ef2ac4d8a714a4bc5198a0ef13d40428c7d23a5e85e5592142d49e90e0bd2565f8ef2763482fd512364749689d2b26585fa2e0969784e95910f32cab88f26e31c518b313549c29cbd25a17a56887a023bcdb06910a4b4a513f1de25cc092d23a1b66593b0cb26a1965188713b3bd0f09734c2b48b0db1de5988788797a7d851ab649833c4997a29c638ef2b229491a0e14a24c8388b16649c5f83695d36c2951715729634c9dae232c474bd2468993214641c7788924e0b26794697ac634c2b9270731464786992e23a9683e9124fc3888731c28c778c614612b31d2321418e43937066544938cf24626c5191b0c62b44496a1de31d1305927423c0ae95895a4225a9e90f1e65381d4c726c4e877a261c4418958a713641c9391d1e620c4789d2ac438b556431c518cb14e256779072423cd3507789b13c8988926a20ca509598e4d44488717a5244e8ad45c2b48e84924e46c5388d0d226c449130ce25c18847a022745a87794643c9a8832dc21c24c4ea7a49c3ecc72261cc568ef2cc21c89843a0e24c638ef13619e4e88995a2243bca322c18e47889097a7a5b93f08926e4c4438fb16622d0f08f0ea568639131663ed1d0c724c2b4ef04bc9f8974f47529c32e178fa14e4f4779060be2f49790f1963bc89a563322f4a493122622d2736ca1)))
(br 76
(br 138
(k 8 19 0xb51f6284ef2ba5c4958604ef564a30a32f433cb49661754d5c106390f28c5a4ef15916a25cb311e9e828cef12d31c47851a1e52c10e96a4e2b2c795b2cacc89ea0e13d32ab486390f5652f12f2a226e50c95946ce87791d28e2f45992b04898e5c449a7e1a6a2877ad227434c778fe1029b90724e8983bc8145c4b40954524e2e29e8abab218eb2843c9732c2f5372266d8c4851a865949697127a23ccc9591665f8ac9131461b69789688eae22b4879de2e21de969a20ef48c97aa225e24c36d3d1de5f8639660a13bc9b9451f62cccf11b41d79)
(k 9 28 0x9e85ad2708543c165790fa5f8a7095946688b312731c28c29c5ea7a778778c213528d430470a32d4bc8d14dc8b8568bd14232c870810b5146818ab14e1deab8a10a326e4f4a28ad16a1c8852244cc8192722e304224c712e50c4385f90f32c9b8819a6a389b863a065285f8b394715950c28c5e84f31c999573bc418d312e29c4f4cb24c4d45653d33262495a462aa5a49b959123236b3943312a58246339de2cc9d94b13b31c4b91708634c678cb3ec3ec27e48cc73bccc8bd1968986382956110e1cc8908724e4e8c128e14ac68a18b298e41ca3ac61242c26392719e2955708eb12a8889a6617136a8e84294a25650c2f95b544555271e624e9793728c16d274a198d123594b88c49f62468e89aaea1265eac213a6892216d5c53d09bace5d4ae8d320623c9f94b27a4bc22c6392344c568b31b62fc5850719e46c60af22264fca58fb19e23c1de2fd130e65458f1464dc2fd1b24e2268b83bd8923631d071034f45c52f4ec17e9590709344d4504acbf27e256aaa4e62c2fd4712631c4fc5f12b3bc49c8f2f21de1a293a5e12b29c474c719e7d848c752564ccb28b31b620c6992710e15c4e8cb11e3cd130979969b88988708b2fd075652d0a19a222c638344b1ab25744bd4b28e1f452a061594bcdb15925e4984897a07d6745282d17a5b4caaa214241d572362be21cac8cf4744744cc43d5913a41caba7ac08575354ec0d22569aab26048e9372cab897a4acab8912da2c2b18939594ecc0867a3a1fc6395f2ea23aa38a8a96256a197115157451d2323636c47b1223a4ec584bf24e2949b92f45c12b33d351b61fca591d5144cc8b90724e89812e87ab21b68b9331a646ca59372be28c4bccf11e44c9ea9a5e501))
(br 68
(k 9 22 0x871172fc2fd2b0bf122938b8b5a535490bf66426aa2aa232a1c8a314a2869d831c524bf4ac45cef11e50c245453061de15a45a0e2c2a5b1224e1368b93b4bc54493917332d0831c77b123063ec328cb156b88aa8d21a27989d25629418a2625a1893bc3bc11d032fc6da5652c1b4b4a264dc9e8cc8873bcb487f2aa3cc3b93f1961f48120633d790c49372065545c52b27a29491179544d119904d2b45907f3044ac28d7928e49c0fd692c22569a9552964f436ca1a1e21e4b4778a32262b467a6e5089aa5a6395517625c878b8a6e49c8b8b0a962c2b48688854f49583b9b61a267877b321b6659f68e8ba816e568cf1dec492f2f22262445d0812f2474874b44684094a1f4544b508516445cc51a20c4511030cf4f41a6c48a4a065f8938692665745292322eaf88f0c743c654305454bc23a13540c638750245b8a50ee23d8928c24e5d44d54b11e59c36b12cc85f91d22e31c1885925e5149e8723124f45288ba8a6d89e8959821fc878cf14e0b28b8391462444e86d17e34452ad20bf4ac3693511d6642852768425e4ac659272ae57468ad2898538cf14a50c838b721e45c6388f1a21f45140436c31c7790246c6552b25a1b45242ca6a2925a4d10db44cb08899490a4a8a9b8a2ad246c798fb2562929a863a8e0ee628a2a1e21e4aca4a76b882926390f14e2dd451b618a8992d1494ec6913528a2d4568b710f4ec508a2a5e4b51702668ba92b19612fa5c4508cb20e2dca890f1715e46392f25acc8a49170c136c204d118a2b4a8a4e0ef21eb888127652ca39271134fca19991824d4959174742c62fcef24e292146779b660c3bd4b0db1a23bd13077ab65b90f12d3065d45f9131e6a1836d490ef4ad170ef0ad4b48daf217e45d0762515)
(br 164
(k 9 31 0x12f1460723b8468d312e538419361de628ed284688bd0fe2b44b45a931106214468cf1442aa1e64546388b17a174cf0a7134a29651da508b318217a3f8609061d4454bb0bb14e34cc50aca2a5a84c49b14241cb68872b481042834d3d25618e9f88b1633bc798831da508c512b1a622c8187f26e4049d5643bd3508a9421155653d1032748d83ba422063e83b8426784ad591944549093510e1424586d0725b44887d1762f45a84593a8391715d0c54ac8a89599e13aa6898aca3b43ec798cf26e4bcbe8ed2ca9e895a2e22a328515212b28389e8839de9a8959224085389122a0327786d12627483887142154209952b45909f9370fe23ca28ac9de8a9632ca2b49a94b2364bc36d175c44543bc8b8b50922cc2622444989b12e22ca8b76624bd204262274518b221c02981122122b89953125684089e2f29e810aac85527a5145917a9084e98a131244568409a641855a023449697e25e33d3d1b650c839766342286d10a4d427a4896a21c4c4bf24217c5983a93d1944545908217a3e85d931134194ed0cb17e0742687f0822ac4d8b327431c8a92617a18e5da020662448a907092102958831e617c808778ea53836ca7262404208871562cc4e91a05398e4891531a2368086395640c154d316617c13cef19e1f407729c9725a3cc39892092458ed09e9b64e84389718e2084885e92e1545d0cf11521c3a91b2aa6342cc9d13d36c9a84ea5e3b4b52840bd13d2f10e3bc4989d20613a5f8ab166628558969422cc8393514e52c9788397622e7983f93d08f41d0111712b4053130469)
(br 172
(k 9 28 0xcb07d8f34ac879152ca408ef29a21e454a392d1a622c5d8f310f17e9585d92d26c44d4d5744ac778bf24e3b9224acb28ab12e2dc3e91516621c5a90f13d14e594878911824085752b26c5d84d94a0c44b46d12d554c709597e48d030678a716e2fc9793715626d2d5c44b411d2b28652c9b95b2aa0c4368bf33a1c54506d02e88a1b442a5a50c9b8cf24649c5f8c514a1c49884e922b085746d9652629e8cf18a294aa94d25e2ba89a0210f21c4acbf29631c9692f1e64fc5385f9b63bc21c4b52b2b64c42ecab1e68a81752f29a91a6a19e22a50867a622dc284cb0459421fc5d8b711e8784b94e18e8985851531a7787690a14e33c23c7116e1147786d27445436c9d2040ea989032c24b48097e9086382ec8718e1052d0ef18e2e9010a519e2343a89d484484bf41c3441425aa7a49c3f8710c094248975116664908769961de4f52b0934d44684f55714e1dc9387f24236c5d8a312632cbaa2a34c4f49082a9a24e819e9e94234c768bb11e4dc4ea061034848e93d1032d4bf12b2423bc8993d2aa4dc4d57f4ec55c7788f08214c3293724e4d4a599933a40c5b8d13044ec6897532e2849b8879de31c9e8908cb53436c68b3a25e958274a32ea10a4894e0d149c43c9397e5e48991d2964f48a95d5fc2fc5999d5ac28e49c9b8915d4978fb14736c5d8c111631ccb93d1dec78558a73cc32833cb515634c538ee9882ed2111634c4f4c741c34c518bb1164dc3290319e2dc5f890a6a4f4c504fcb799e60c558f32ba4ec8986896e2d45746798e27e3b97522a9894520641d6510f17e2ac658b314229c6d89e96e10ea294d0da17eb8840d0f24e2764acbf16e2466d8c14d44bd130b294227aae9571a26389b8cf4744bc9aa0e12b284688cf1a61a2838c50b51f52140459)
(k 8 30 0x4ed670ba27a7782ea2e2cc458c71a6275311310c759513050a8a5948713d68459555131102368639da62414e21c778b32f49d8a54d42f4639171dec08698f30972f47685e9225f8594398f31224ec8114a2748396102e97a6091310e4282bab28a51da2753117e4ac5d8c136c36c77877a6214e3a92622a2629e8bf10e41cca95514a4ac4991366425e14e6d8771562fc428931da1b45b8b34c414e2fcbd1da409130fe2aa51c838872564e8c532c64450aae40c28443cdb16e45c9795518a2fc4e8aeb2a44c4c54515d1b43e8ed312294d0a023465fc819172364fcab95b2ce50c3228a84f2ca4d53b14726a59c8193f28655d97182554de99517e675710bd53412632cdb07113c25cbd0a531c2e88702a99e274458732b62dc43cdb22e12e36c7987329c4546d98e13a778d30c744ca116322a5749a86d1962145591337a2750713b09b2f4bb0cb14e0fe528bd2fd21))))))))
(br 137
(br 119
(k 9 23 0x21cb518a244992d228aa391912d2745a92912d50cb592f048a5a4649089b41c51c8717a1fcbf11747c399570ab16660821cad23c16a266ab93d286112688a523e2c64385e8872521cd4f25e5185527e23a23a9691607b22cad07b27e0e4748a92d24548c91f14a28c9d13327ea3981274ad94530a4f4989612b22524c490aaa1344b4a310a5e44b4890a515a548bd074aae53c294a90ae1cc45a3a2664fc9193d22a22c498bd51cf708c9463dcb493b2526096e13216a27e9184d9f68e88f1162441d48707552c21d470b54ac1a24988d11e52c308c50fa1d445843b022d8224872b42d42b451a5a24c6311d16a4cc4cc9b1f651c568912f418c5297e03094a4a4bf2965c45685b1822f45b8a94ec23a4992d33652d1f048a62312122aca5a22a5a8ae93d2b445462a4213b4ad2912b18a4a4455892a45c42249328ebc89892122ab48688b09122b2ab85ab3a07e3f8611591f424c5193222ab487da528e84987d179224608bd464ab04ca3e4ec9688e9425998e0bf2ae3f8c128e58c9684d9160e68b8b70ee16cdb)
(br 123
(br 148
(k 7 24 0xbb0604b723cbd15628c138630bb32c8e85f08f0a62b4a117aaa8c123a22ecf88389e26423c8e91215a2f9632de1125d98e2421f6ae84da2e17ca90ab54c23c5d89b18218c830bb3cc2dcd30ae91730e5145685f04f54c5146d0731fcb70fa294aca9e1962c65b8c73442952b0c78f30ea2dd5d2862b41f9312fc1265e8c12a60be5d85697e19cac8ac9a248d5f)
(k 9 30 0xcb152314aeae22ecca8694b44496d14a2dc3f8a6a6253c4fc98a3a08f5c4959472620cb1fcb0a3a294c71432fc1912c24c9552da2952d5949089f9152420fc3ec2ed1719d1da6dd3f0ad54c2a4cb0b12f495858a421f698a5a0a960d5f0b72ca142989552e234c7f1710a145d450890fe8e8479612b64aca197e0c712b3b4408b54fca395f24e1f48e9170fe3449912b1120fb2a53b11ea78989552ba53c3e96d28a0fc5f89912589024468ae2968812c65548e95312d2e2ae84fd1d33e23ca795f4cca384926248453427ab8a5a48c9082c87f47429a9892151c4c4d112d0bb4c4799812e232d5d2a57913f24213a5f8fb16a306488c10c718f2fc798a993f484a68204570ea1ec469711822c4528be1f64782d4c72dc5744fca1122645450c74544fc768b521c23d3d07d51c22c998fb27a8e8d210760d5f07d0e62445742dcbf1a44fd5f0873b5b705b9423ec3b8b116a3045186394a614490911361c4518b11823281165093b2c255cbca42a789e8458b529e2fcae8811a4b28fe0c708b4fd1d13a294589652762569695f1e64c84c4bf4ec3397129a55d5d0be1fc3d8851da5949685f8a32444c8c727a2344385f9822845b94f136294d1068a7e4f44589b1da304628a125634c63862431d5d2664f498a7e53c8a863132304658be0d34fcc78ab1965b8658fe0fe7989f8812628e8484bb22a474508d31321a23f83f98e15665a8e15d4b460d31242242c294f1e647952ac856498a7e0a94fd5312628c4795d16e11e30ea78ad14228c268509a62ba4e96b0fe1969982f48b2dd210c52625d4b695528a55c428a12ca26c6587f16e2c47d89917c34c6285ba628b8ac92b454e9))
(br 99
(br 125
(k 7 20 0x5d91e21c9d923047b1eb78ad24e54cb3855a5a5542ad311822624b4a128aac98914a2244c85da2a2e2404ad4fc5a46248945c2ce45d2d2622dc938c52a44cc4ed311591f44c5892fe2f4b289eaae53452a8e17f4dc9e91747413d4755931249c5653f11d664a39012760ea98a3e1275346d98f08b1fd29)
(k 9 27 0x28a2a83498f0fcae95616a2ad2f1021369183f92a0ab1ccb712b1222f8988b61a22b48c88121c63caa9452424c48c8c212a2d47d0ad18f64cbf4fc0be4ec432ba4a49904c8910fc5f81f08a19c2b85509321cab8ac89e1421d4530d117d2d0bf16a2dc438ae89892d3449087d15a55828c8116c2f4948a348d1f0b4b0e25e9194d17eb58548a116e2422b25a83f8ac8b26883f952464188992ac5182f47d16cb5a8e16a4fc96a4e1561fc474565152622044c8a925a4653f2aa15c93a661120c6ac850a5a5a421d190630c24c868a524cd370ab05732c1383f26e21c156ae8bd15a2948b0a52fc938598ad1522ac5294723e8b86587725249c45b4e10e2fc658a90e64b56b11f28c14a4c83f8a62b4318914bc32c5fa660611668b96e69826c9b96a2cc3e8a31162ba568bb0b551c1fca513f17e4b49308b2dc24e318bf26e2ec1f89b0e6304aba6645c8f05b8969a254c5e53b29a1853f05d22c5a818d3f27653519169073465170ab0be48c3493224215a8c8932b2528608cb1652952908122a1422094d1f42de2e82ea2e2944887d33e5741285b96a2648f0910bb63c5b85725616ebf89e17616c5582aa0234c4a52b0d10fa5951512d26649c9f8912b258480aaa28a56a5e12626c1f4ab0cb4044096310118c5e8ad2fd0709196e1fc3e84d89911c2648f09b304142b29162322649b97a13211e94a5a1572248707347c2dc3f8ae15a2f4949190ad1224c8a5152698569171162d44bcbd18423c3b97614a15a439692b21a44687d0ae0d23a8bd0fe5e45d85d9522d83089596a50c2d95314a58c4888f1762a4b593101651c4681f26622c199261362525e84495a2424b4a52fcdb))
(br 57
(k 7 32 0x19b25a22517232534ac9530ab4bc3b93b2564753f1661768f92312216c2ad5f121121555010a94c4448b1a321d48ea7e5b96b2528b95f11e254488c511720e20e4597617547c968772d648cdb02fa2e9789797a4ac658990fa6984191f2be16c55aae20e8a827e8b96e47c9887d13240448a9625a484f31074cc518fb)
(k 9 31 0x29e10626eb4a7e4549495d11e438bd1171b4db9a622eab8ab86e67c34d8f0ce1f6112508932ae3f88b88b9f6978a593f47c22cb50b332ca9825e5d9f66888f8458a54fcc392311f52c45cbb12623c998851a22d4aba421d2047344cb18220c1b86707745ca988513a2cc9094b26c10e8b88ca5a26c278fb2464f45a45088f13632c3b85da8a19caba6e15747c3711f1fc51c51cd325258ca193130e4f49189b48426d150bb4cc26d2f36c15a5a41fd2936c698a2a8e48452868a0293868811e9688929e9b8a5a2e176b28831171ec3b9a613aa387f1211a625252a3e25a5952702f9b65688f96a076a2e27e9b9472ec4194b3cc4b42f94b2ac1a74b49093f28e2ecd313a50cb288911e18c5a8ad1564584fcbb0fa1768f8a19164cc930d31325e8c988524236c4c5270db2f4a593624e3445ecea8ae8fa1b68a92937e4b44dc93a66262428ea176248c983a24e2f85da4212b2ecd309305da7e4388513213c338ab2669d83f97a65819c4e94a1566089b1262f4278274d31561fc499161961fcb50a516a9996e5f8224468bd2ec09493a464873444c8939191622156d0872d4a286926610e0b28c9021a25b87b0b5132278969192f449c6332ca99170bb1192544698f26618c658bd15a2acd312d16e20c468e91122d45688513224c4d8a12763448b04397634c5e8a116e608498b72a425a5953f2ae4ec9192b24e2f4c796f2be4bc688991261192eccb16a19c3f8ee09b17e798870be2ac998aca7e59c498c115255c5093b16e4789685b97625a4292b24e1fc4687716a24c9d9572a6344a541c32c9389b17652c9091f2a61a24ac909e62a4b39571f61a24388f28c1b649c4d8a52fc5584b4bf2249988b142296518ad1624ac6288391d2e24dc7987b11e1a449cdb0d10b243896a3e658fb08f1561fc9391f34c22c518b51962ac9590123a4c82fc8b2ce454bd12d2a436c8e9692023ec98a2e3a491)))))
(br 142
(br 67
(br 143
(k 9 31 0x2cc7985f8f31565d9272061f659c3a95104729c03e538572de4ac638930ea6d8548d11f65d807ccb4fc28cf30cb18e938ba8a72fc36c79a2e1528182a57933d2d08c94659c819de176296678bf1c42a45a8c714e3f8678f33a41b4568b30561cc8b8bb0932f4548b70b331c5592e05baea24cc70fb55c2ad030fe2066d86d8fb2ec55c9687f5ac938678ef2cc2a25ba9619e798a88911632d46397e2ae49ce90b529e1565f8771065449d8b70b333c30e778db1e6398638cf1e64ec749769f8860812762c43e92e8c9512d41024b85a9de4484928a2948b88cb0a1e6558b192729c1c4451192b42d444a5214e25cbd0a51126882949d88c95319e4b96a53c8b8fb15621e538b711922e7244911934429cbd2a29a87793b1593cca10a118e36c368bd29634429d596242ec6891714240c938ed4b4284850a12f22b22846917a204910bd22e36ce90ac9223a4591545ac25d8314f58c81840cb331c558ac95113243c639f62ae07a6389119e40c5192732c1dea294b29e51c40d571192a493859a5a3ec4d5991454046d87514f27632cbcaaa544ac85a85992e28cac8591522ac5e96eba8878cb27e49ce90830cf40c6d8d12fc2cc294bb12232c5089315628c549173cc6709516a16c398599622ec5e8d11422a4518ab0bf2dc2ed170b331cc1)
(br 129
(k 8 32 0xb8a7a31cbf0fe5f44595313d24e31d5f1424eca5869aa246ca6865b02484b097913d3cc2795716743c50c879b651c13d53c5dab26643f96b1b631c32d793dc294be97913d312ac99e0bf1325854f2f2224768a10cf164ab89598e51c2cd0f5a443c6795245c29e6784715a2ac598d313632c499631b60a18a62a46599e2b41f9691b65343390f4fc27a5f8cb5ac0fa678b355c2c8b098e27e8b89fa5a196a3a321962b25f4598448fa344ca99e5a4348930f33b4554d322e17e6d85f8b227a4acc713f5e4a3a0216216a22c9d8a52fc2fd5108315c2685a8c216c4ac9b1191d47b84d98e17e248590b52245485f9a21ec4ac459460b5174545350f626a4c94d2360ce146a191b29429e5ab426794711b2acef)
(br 157
(k 8 20 0x3ec53cf711b3a49e8d12f229e949192ce5fcaf89e50c3eca785ecb324279a1e2569389b9972fe59c9491928634c6598e0692cc2cc50cc71542cccb0b34644645292a14a4c8b095228c53c65a3626a9b86588b12a2949709112e4199e26a2ec464ed2d2768b5156348cf3122aaa38769961328d865ace1224486584a9e6a18698b21a64ac93089167464a196e22e244e90934a434cc72fc2365b93f14316a638b126a53c8b8499352cc31cb18ab3ec4a46391729e7b82cd4f1f620c8c8d133cef)
(br 150
(k 7 22 0xb38d32f228c8c8bb18e52c2325f9665342ed4314213c4645514e2c96b0bf2cca69431593cc5083b5452dc9497b1432322782a99e2b290a7e26e17e5395a0cf4649baae46c2ce8c88ca6e545470644d310a4848d97e2aa948f345c1644ac4f19e45cb09ee26e7d833d430c74dc3ec890ea1846d8a71292f47b8aca562ac8c85e9320ba5991b17e45cef)
(br 171
(k 8 23 0x46c6587f24e2cc5b9473261ee4ac65a7e1eea987ba6e46445c7d8a350c0c149c8d94e3dcf30f727a4ad4f25267cb389e2866d8799964649b87f28e54c4b8a31665d832d3f24c29e6dade1e636c5443391714e7d8498fb2cc53cc11a21262ccb70c149c36d630bb50c24d1943c21e7babe0fe24cc395318257c4c94b09e51c939171753ec958a31ee58cb787731c16c4b84b90627e8d8a729628628659a1e2369385bb2a12b50cfb05516646d3711b3dccf)
(k 9 24 0x51421e9bad6584665152ea1de8d8a7ac65443dd272024843bca2a5625649825cef17634463858a6a1a69b92724240495a7e17e4647da9611b3bc5d894952a1a2e34c638f729658c8d90f24e17629d371022524ad710e92aa3ed992ea0d2b08a91370f728658c8da9a34495b1a2528a868a422429a89087317e584b196f18e8087b8ef544db1611d23eca396b20227e959832364dc519692be50c5d49f8f72d258c5198e0fe58ca38c734ca88c180fa863cc4fd632ea53c4f5511514a48d87496e1e69b9271a65f8808b497a2fa958fb26e6783124a4b594d2f256451a9e7b9212ce0bd2525e4a89213dd3f18e1665b91b063a7ea1825ca1a7e808698bb2c21fc8d9352021a66394324e5f8638bf34424ea79f6ce89f943097154698b3464cb02dd3f4dc4f45ba1e31c2dc731321f67b8408a922e2325a89712231c51c993bc26e77abe34c3bc698b52fc6543a4fb33c36cd1046d0f28a34c428a991b33d370db2362d4689512963b53d14d58c22a9babe21e55454d3751c33c8b8599a63cc7b85993619e638ed1066253f11508e2d439875112544b19de4842dc638fb0f629c5183f9162965995105d46c3445a83dac65449e91b33c3bc9f8e609733cf350ca10f709933234c7b87d31cb08a71da18eb18499630ee5a45a4ed0fa2cc2c8a336c4dc665474542cd1b19e1326885643a9474fd190a10fa2cc94aa227e3455f0b33a428e74a421a24647495915931c908772d227eb18b32f216650ced1b657c948a18cf5148da0228633cfb32d81))))))
(br 77
(br 119
(k 8 20 0x9b894a622d67b91b2420fb31c639f6564731b62aa484b70c70d45e47d0ab2362dd890a14a4284ad07f22e3ecb312b1333ec930b3465570c71462244c87b9522ac6d9170a92cc4c5212369685b9d215733c5985196e588b384b8fe28c2c4490e946c5589911b33c25cb711931c162cc9ee256c48b0a5a2322d47baa20d2284428711663444c8ab12633c5acc74a43ec638b51d4bd0bd26625c0891512622c639892f25642e8f71933a425d291125f85f8c70ea2241f4f713d2ac3b8a112b4b503)
(k 9 33 0x2dc18c156b192318e9f8831da1d4a187b1212321a44186d2362145492615c48431c20cb54fc588e92dc5199622ca985ba2e27a2868b85b9ee4dc0ea8b92712732c6083a98e2242a631c1a8cb0fa4baae0cb31c730b73dc224224c711616a588a91ee50a7e26650c9309194e3dc8b8b74b44647736c1ee50c54cc703f45d3f2361b6ab8a3156b78b183b92318e2789325a55c458a323256c9b8c128654c8babe2cc3dc5e9f627e29e5e8cb1462cca99332861674fd3714a24c3a8a198e5d87b89394e7985a8ad2422944487b9525c42a44c97a1f416a9fa7a49c4c8d129a544a79961dc4591b28449d5b0999b6a189f8db4047491909f8cb3dd370a72cea987b96214320d1707b98e1a25a9f613731c7d98212645d6f0989ee3a48094f17a49ca99171f64643dd232ac26e7b87b97a798638d12cc24c074cb2ec7f0448c70fe7b8639320fc5496916645c3e8db28618e8091940c27a5442da7e2ecb489714649c465370993dcbc8988f712e94868a2a2244f4930959ee6380fa7bac617a9894326e46c46d9722a14e4989f84c889232499370f728c1329e8a350c555bf31c2624a48c96a29cb093736c3dc94a421ee5b9961933ccb30938990fa238baab22f2b098920246c1a94322e46459a060cb2023cc9714a1fc8a871176224498911327497e0fe242638a314e2dc7b85512e22c5d8bf0951524ac999172c446c5189b95225c2a99618e464948659529883b88b9524a44487d2a24cc459431464c46888d931214a5095b1234414a54a6246c8ca5a0e92dc8c8b1152344948992f4cf))
(br 82
(k 9 26 0x519de399424646d98e2c47989b9a62d45d92b04c8891222597e1de0a13bc6d94b12a639f614e9383dc588a114e96921152254958bf33c142969661662fc146254ef1662fcc724c4a44a48943c09a778891421f47490113f16295831d2d3ec3d85a8d31764ac8c8bf45c3ecf70449de3a50f24e25d63031cef0f71629f8d12a246c2fca324296854a2e2d4749271dcbf19e2cc3887d0f620c0cf29d2d1ee665631171dc4ad271f62324a4ef30a142908254cf2a4878488fe0ee4b87788b0b32849316a3485f85398e2445487d9122d4498e9214a785a850a521de548f70a216a3b85b9f62444647d95657c4c83bc7d8e61eea589716e58c4b4a324e36cc7073152152598b696a3a48d8971621065199e1662a4f307f12d33c9f90f2520ee9b8b32865d831c7b8e912e484ef15a20ca88b11f636c878bb1e649aae10219ea889710f3ec2fc691521524d4b11a64c48b82ac951512cc1dcb730a1469a8b1a1e26a6885398e2aeb3a3219e0621125198e166a18b12d612c8b9de1e634d2716736c18e778fb30a58c7986897e5b4588d34a44c4778db15245c4c9d28f83bd6921e31ccc87722e2d4a191f0992fc7681c4950aa1329a8811deac8ad11f29e50c890a31a636c588bb54450c9f9332025a5790c70bf564599a229e29e3b9791a245c545330674fc3bd471170a29023e88fa6a4b8be83d87315a28c4a88525ca391f0bf31c96a868c85f91721e66477877885614405554842243bc639661123b8d310636c7b9528184fca295147c878a78949f6484699793dc47cd11e631a0e93ed8916a2c45984ba421892cca90e91524c841a52132688989460ce4c51b33c244448b51792522a4f70832c4255330c61568185b966156498679a20772a4e93bc2d4588931665544d55108a22eb488ca6622e7484cb1a4c44cc5aa02232256799da2063bc7b8b529ebc879881922688c6935484345292fd3b)
(br 91
(k 0 0 0x0)
(br 72
(br 116
(k 6 17 0x3289a9625383499e1fc9530219e49d3318143c53c8b06336c32cbf13219e8b824c5597d28e4c4b08954ec8f9de1713bc5592b22e5685489522e428a1)
(k 9 27 0xf332c2e87f1163bcc093b20633c2ec4accf26a4543a87f29629cab1260ab1264f4b51a628655cb58ed29a5e4b098e2ec3cc970da344344bf07f05726a1fcaa8d32d63445da7a4a84a91f196408689461a20b22fcbc87d1a25a87214e1a407e6895636ca68bb40436a3b4951d5590db2f43bc4d4fb1012f42557128647c409992c4568146194c7206554cb256404a18f329e47c6985199e2c48b828c9691b29c2987721e2f49d8b53bc458769a20ef29c688b52ac2ac589010ea3447d08b1c41f67b8d128647c808592b41462b86594e2b41ecb115933c458ab0d302c9ee2d56317722c2b9471432029d823ac22768784ad3b3bc32d6924c9389e8c8ae25145c57903b96aac87d15950cb086783a8ca518589795a48b86593f25a45ca708b27a1fc10ccb0ea688965f9321612aca18fb0254ed2ac458bb0ee2fc2b4db19e33a9a84b5c4808c488191f2ac9e876a5a6885d8b48592ac6902ad6928647c87979255a10d127e29a555791f652cd09471ee4f4879012d2498689350e42ac1ecad1891d47d9010ab1643e9811441f65589a97132c539012845a45a4cf17e5546d87b996404cc94d28647c9696213f1de5149994f26e47c9e8cf0f621450ae22ac5896a448a695f23e4ec3dc2e912658d11e64985707d9ee5d9691a60fe1126396914215c798d317614cab1166348b8689270559ee5a94326e4ac8b8d30725a4918c71162eccf0890ba7787b8c73b431c6594e066174148db2043b49e93213d31c3ed0f1da2b4798db2361ee4b8d312d2ec6794f03d9561944c8ed0ae20c539a222ca30cf07a12e3697a0fb27a4496210625c5088b0db29c32c770db1ec31c459f63cc4c87b8db0f622ca30cb40c14e4283d15a7784f4cb2540fe6386514e1c4a68f312a264d10c723e6983d99e12e47c778bb1064c4ab14f27a50cb15e4a9))
(br 103
(k 7 23 0x31c5f9463dc1388b0c61d4be8610ba3a428c8f9190e632c3b829103154b11761c41dcb506d16a3485d8bf16a534948cb13531c891152021345d88b0ea5e48c86910a4a445069a6a2c85f8b5116688285352b21b43f8ef0b21c46883489714629c2c8711a2309510ea2649507b9de2ec389612ae32cc489a9421a47485d92a46c9884c8c71d428cd148c28c264b1142164b08d131a4541a24caa21d4a69310d24a4bd)
(k 9 27 0x8788111221e49cab9012861667d88c9462548192b36c748991a61b621e3489920247c958951a63a4a10e92ac23e09e5096a22c53c3f8a3166164af90f0f34649591f2f442836cbd2544d4ab13223e6989305ea9e2ec288630ea2aca88651322c443d1b12128c4a4b504f34c1943b8fe1d2b088913736ccb0d31e623e5d8cb21e22cfb0991124a4348b11425a44289327e2ac6998253848453d0f20629e9596a3a44c8a89612f42f47f13b30440cd30e90a74acb11567b84dca717a65c5a8b32be26e7b8b0a624048c88c8954fc2ccd10fb2ac32d2125615552cac97927e2ec2e8b316a2845648c92a4ec2d50f28a8f98e23634d1f25218c87946174388b31563445d88d96217a5a82f42e9e649819c4a91f2f429cd30952ecdb0589a693824c9759c264890bd31c344389590a30c620c3d93f26449868a620712f4e912a0fe2ecb10c72accb0b3232326698ab1464c4688c7252608a8895242256949593025e4989ee23e4d4af9172965e4b490f0994fc9087ba660ee588408462b2938ab2368185889712a344598ab14649c9585910a1c42f4f71822242f4d322c2c47984c94624c1d4c70a332c32c891ee3a43dc74956236464b50b318e94850d0f22e81a765f9321244a8610ee40c2e8f708247c908539422664d4989150c2254948b328cbc9590690a31268c9890fe5a85f90a12e388258bf2242d42647f34414e5e8e612e45859a7612e558264a30821cc264f70ab2845a8b30ba22c6893b051a569089531c1b65e85f9467485a9291324ec5588b17e2062f5192c4ef)))))))
(br 147
(br 67
(br 128
(k 8 24 0x2b214e32c5247496a45ca78d14841a5890bd59431cfb1555b45aced1225443b46792b1f62f4174b315917ac38a49d20bf18e2cd492d4564d115927640c8d8ad6446156b069584565510910b22f4a28950d24c8344614451460962cab26848d8ad17a9489f8cb2dc16aca8b4a5290a7a0521dc769032ca2244a94a658bf2062ac8784899e304518518a734c6c49904597e122698a316614869a2e16634cfb1591a41a62f4a725e43c34ccf1563e86c47d87e0a4c703f1a632c5f82a99e2e84888197e41ced0fb1e6585471531a65b833d0f18e5d4d88ac96a187564c897d2964f4aaa4221e6252928ede8448cf17e5287d8819a63cc59949196a287d90319628c5b93b23e29432d570d34a48786599e3cc53d0725d35)
(k 9 29 0x1528f8d127a1965b8598c74dca49171353ec28c14cad0c62ccdb0531e63a84e95519e27e7987d996ac84b85520e2a48d93b13b2b4a509596318e40ca4ac23b4da8b710246c3459528e1da1b65396516e2a660cb1a3e2569b8f72fe41d5910319654ccc8c511e2068f90726e5fc5191b28eb589e9492b4514564a354460c2244793f31c7b9f60a528c4289926a304549590aa515290ed19e29c7d88b1462a4f30c119631c5b9490c129c688ad2cc3cd174b44ec2441dcf3045ad632c7b9a332a0fd2b0f73b45548918914e2054923625626aa4aa228aa392912b45d2d29e02452b166ac9294b45198d0ee6aca78949b6614658bd2a24ec81851a924d53d0489f62fc598cf1321f44b51731c749a613d36c678d331246c2dd07196b481d29585baaa204a396a0bf5645b9a261c41c9e93b6f45350f0db0435551f0aa9475654f0a3a565288f8f32926548799f2526242a8e929c8b89f854a7a7689f8b10d35247b8a4a9e4a49e90714f3a487a8a2aa41c9ea6a0ed1244a4a91d256a42a99931da45c3b92f11e29c5b91b3061ecbf87f3362ac36d0f1ee18e7d8cb04e8c129e5f8cf58c36c750cb2444ac6d90f18e19653c908812b45b9461f654d470cf41c19c17cfb25a32cb591729e2565e82e99e594479a619e14b55c5596553c45cd30b33ec26d0724232cf305fa1e524699074a515))
(br 72
(k 9 27 0xac8b11da29c1ecb51d22b48d865ad22c26295322e6745f8b49a21a26d8a297a26ab2814d6328e2fc9587d22e36c9f8659e611e7d82fc8934549091a7e6383b95f4ac978f312b33c8394714223c36cfb0fb31432ca3952ac828eac87e155d923603aa565b56119e23c5087b102c48ad0a92f4154b11470679a2408f31562c4b08688aa17ec191b15a9e82f4fb27a4ac6d84fd3d25e638ad2be2fc678d15245b41d4bf1953ec894b43ec3a96b0593447687113208e3b8a48f6196b288947c26a638c522e2046899116213a4c94a0ab17e33c658a13629a9d538223c2b2a2ad20bf07218c63ab22b458b320770fa9a855332214449692362b4d109aa0674883895034a7a638c515f32a5f8d15242069a91b55434c638bf45c26416a2c87d962a497a1122fca54042ac234a498e2fc479171a211615932cb522e5342d87b204254204c70150ba23c5f956123524a993323e5a8d214e7985243d97e2b263946156142638770d217e6d9890f61d4390a719e3cc4789d0a75a46587b314664a508b2b433c458c707536c31cab0349421c91f21e2fc289a11022b45197a0f71fc6784da2e0a69592d23e16a1a66d89b19e2542d8a329c16a6797a1ee7d8204c522c146338db43ca90cb08129c3f8cf21e27434d170c628cce8db1172fc568a53a531)
(k 9 30 0x2cc1dcb716a254768b118a0cf18e34431a562fc6d8b70a917e16ac696608f4b4fb0fb5944ac9d879a628784ac6928e58ab216613aab93b2da19c5095926a2c4e91472362049909597e2d4879455441dc90899276b487d89913a664a388b27640ca88599e646c47d312d28085895a25a66433d512241429a86da3e18e838fb1ee34c3449a9e61f63cca90a153496a5227a0b51a438a6222417c9fb4e5ac2d89925a5fc12ca31565f85e92d3dca686da2e22c3b86d98e2b232c5e95729ac9a560c7116988a326e2aea491b2429498305083fa663a8a354c48431d2b2da514339151da2544ccf71524b45298341c36c4bd3120e5148b95725a23c8a98327e2acfb0a793d1d5030db1522d43d8519960f62352913214ea28658fe2da8183d9d22ac7688f14a56853ccb1f64fc9787f1d2918629172cc11e948688711025687d8d25b8a495b25a29a519372be45ca984492a2aca28b333c53c7689925a29e9f8d125615f4ad3318246c458a32a617a4c4a485ea2a0a6599650b34b41425487d2666289593217a6899e25652899a0645c7d9e6112252658ad1422c4768659461a4558a70971122648d9231da2ac7d0c13141f4e90a74c45286596e45c598f30bd18e14c3e8cb1a229c8b99e1a22f4528a12ae3b4a289915a29c4a92b16245c978e93124c4fb4049b)))
(br 68
(k 8 39 0x17e2ec4c8c702d88e1288f1423ecc0baa5545b93b11a13b46461142554ad119094518990fa3ecb6b823a44285513a2d42842b4c70d2948205452f228caa8252da6044289d16a654aeb8a252188624a8975206254e4965322aa88128e604d115d28a1a43b885102a784b5455846548cb5a5f4464ed0968fb35a5847494f25256a9a6142ed0103b8db28e808d112a3bc4091b2a2014e4831d3b116c487b94623247d031a6312968311292a2748638922024ea6a664514689355a425ad08e92f24884880b6aea52aa91926a134818771365494a5249e915)
(br 162
(br 62
(k 8 37 0x242418c721e508f319e684599470e92ec2853518a2f240874b1a3b448474a02252a8961206528952d232c5e9490e920231caa96110a5a40712f52920236c4a89f8db1de749210508d21257d0a15442894d342252c4936292768a4af29884044d4ae8e90c736c31cef4a46150310a254c485aa8e5283698a204a4ab20c74a4388bf1294d4a89610ee4c4818c21014d4295212c4294092528450da2ec659490d22f52921c6346788b1624ec8191716631caa885107564d3029c8b02fd030f42d8a723e5d8778cf23c2fc45c8731c19c459360bf18a43ca88ab1246d85d08a4b8589260321a4950ea92ae28852944a46797a14a3884ba025240298d4642d45da2a1ee2fcbc8a129a254c49293042949486d1962f45891518225c992e213648859)
(br 57
(k 9 29 0x1da5b95725e45c2a4bb08d254308992661dc7d94a12a3f845c4c8530ee4bc7d92b12a698a725c5a82b4b7202254299331766d8ab8f320e2ac9b0d32f42668b8a71162d4a19571f65985d8f316e2f50f0b316e6084fd0f1564d45e8db2b24048c92925a2dc7689916255c599072426590308b25e34c47c4650320e4b4698599da16a2e88b21e2627d94a1b63ec8a8d320e14a538ed2768b8958c514e2ec8c88b12f41c478fb26c2024ac87a629e86d9822ea3f86d9310ab16e0d22e8ad2e232d0112b5240fe989524ec26c34ca53142c8529da1b68a86d93b1a63ed290b09b69ea7e13d12a47c8c90f2023ed31104c717650a525294909b3a44acd315a36c588bd1961765b84b14920c3a54f09b16e4b83f08323c22e529e61d25649d95f29e48831474a628a8568fe2622dc63a1e29231cc104a4a521e638c11964c8593dc1c45094f12a4045692105b0ba214269521064b85989916e31c8105b9b63cc4b907252404628699622a51921c21c748528a718e1e86d10a09a5e8b5292234548c522a0141d2988bd22e5a4a48f71163144bc3925a5648393b24456474b1a0a52a5291190974a43683911a5249da0209a1247493d22a4049494910e1442085316a1b4489622522042483f09a584b48cb17a3a4468c222e184529211494a4588529d24ec6150f0a62529e87ba2a1043cc10a3222e464598b10cb26d0110e348528b52024549e8cb17a3a4589325c4cf10f2aa524c48f709221c9095925a3a49491908b20c554db2760db20cb712116e43d8d0a7a1e598590a514e568458b505129c8193329e45d2b1825c4ef)
(br 52
(br 67
(k 0 0 0x0)
(br 96
(k 5 20 0xbb3dc799951564a51718e2cc6d8b73822925096129a3bc5a9891524b42ecbd)
(br 177
(k 9 30 0x2ec8b91e22e3393d22a5f49114224c294558f322c768991522c47d85296a1b63ec9b0d323e4bc5a8989b6284b70fb1e65e840aae17e4bc96a660b52fd3b11f16e55ca48bd16a2fc7da0e2522ca285313dc1ee4845491f4c4cb1890a51dc5488b1224f4a38cb2028186587997e45c5b8f7276878958a51471768c88ca3e2ca5f898a5a4ec2fc4c9711f65848392b276564911493b42ec8f9314842c84c4fb20647d0f1312529e852897a464ec6585d1ee628b4919404c70fb1174c43ec509d22dc6594909b2f45a829ca56847b8a91313b4484b127626423c808808b71628f8d31963a519189276c684c52b4f436c4d8c71a63ec8f9491ee32c5e85ea62948488db454970268a498a2d53116e29454838a525842a9852425c4c68b113223eac8489295744c4909d22622449585ea52614a48fb2c2184588e925c4c47485fa5232d010911d29e84c4911d28a90333c26c22c6d8ab2e2524489532d25892d18e3ec3093d0c5454ef)
(br 37
(k 9 27 0x3398e25c5a8ef1022022a8bb2942d49110a234508a90d31364842a95923214c308ed2662e8ba8769a621e47c5d92316a3b869a421a6c482fc674642948f0b22785849494a2ea8f9432ae32c5e898922284db0528b519c698911325882cc6711934c908bb17a18e4d8679963bc12931ca51762cc799430a552cb8a3e23234c808a11de2ec48a0614a9990f6f414a69894a5e5642951927a2c48384c9032fc778862622cec394f1de55c554478ef19e5c479a964ec5d469a5e0ce9e8529292c429494a421754bc5f91f1da24477ab219616259a1e0d34849e89126a2a50312f4cdab0b5136a48488bb2422d44d90320e2f47795721e74850ca79170cf2dc485071263ec4ed2b29429c6792b292778819361226384da7a1365f91645426c47c4c5210451524d44ca324a4778bf0a918a4894a1365e9712929683cc52a628a92f0ee41c5f92d27a564459222524f4211d22cc294b5276122588051315542444d8bd14e36c698bf1152cd2b1313b422a548b25c408e538531da22cb29172320fc988590da5a4b89492ba8085e8e92323084b9191010a4308ed27a4542c8b12642cc5b8b8aca2d4294b126a41cb092d1523b42f4599a61368a894a7a50a7e0c8a52528fb12b4d49b84592141ca796127a4c44686d1222042c9490bb26a294c509b454294992e22f4f7)
(br 47
(k 8 20 0x488a10228fe31436c5bab2484409190fb3a4498ed295172ad492ae5c49e9150a5284ac9212324a4748b729c2944190f2025985990310131c9995730e4b47b8b721e5c4cf09b32c18a3eca514e1147693b25e4844186d9961065b8592e25485b8cf14e2ac5f92d12d34c7989129232c3696209a3b4174529522529d89d9624f42446115925e32ca49f61223684c4a525a1228086d31a484228611624f4952ec51c878b31da4f4968cf2e220c2c91511a1b4658b11222a499)
(br 187
(k 9 27 0xc71ee0c72f44995505d2a4bb08b3cc7685e91a2d42ecb720210633c808c72844054b0e910f4a46991f0838770dcbaace594459350425a4b0851d6518a34c949211032c443d574640c24a43710f24caa8ed4c426ca38c71763bc5f9294b41de418f71164b46996e16e204a110f18e2cc628b11761065b8a14043129a9472662ecae955152484595612d23b45a5014eca515248c7b8930a6294748809f62845a8628a922c9a85ea1e47ca69893423b5312761369e89925a5c4ac9220b2a1e166339552942fc910f314a4598d1da2c4252529493dc29447d0f116908678b317632cba8c74044fd1509b0c518e36c5d8bf2952d09503b922459a61a6206678b31ee25220c809361648a97121e4b4a11291a64b4aa93115610a8085328e2f4b896e252604749194f49d81e1b614a969171062ac59852841a76698528fe276798699963ec17e69a9e0d329434ca125a53832623ca534c9da3e1064045d91f2e255cb712d0c71dd0321e15621e47c7994a16a6589b07722c50876a7614a81826cc73ec08b53cdb1a65c47992145c32c8f96e9f84082ec48b363569591f4c4295190815644ec9589b1962d59f12922a4ed891592929684592d634404b703743c53c9d9e65c4cf05f96a54c699710b23cc294bb0cf24430894a7614a4c84da2a1369e9ee1492446294d3422c4ac91925240c22e8788796a244a50f76345252d0bd51c2c9713bc23)
(k 9 29 0x589654646292917d34c53c8fb1a0664985da5a25a1a622d29554485471654d44aca105091f13540c9728e19d011352421628b95d0b54a44c9550b12aab692d0f74cc2aa949f63b4b4845d214053b29447c2048a96508d3145a8a51212aa5492d0659763dcc70cb40420c7b96129a4b4c48ed16a5085ac8b1da7994b26c2dcd328e43d312e216422e136809151ee1167996138a43c7493534253426c5e8a162469845a463b53116247c9d8992e25649e92d2441223cd3f12b22c9189316a302c38a71da98894aca464c69710a53cc9b048a7ebd8528bb47c26c798c71f6ab8404b89471e65d48b52c1369493d2322449a9234cc1762fd4f40c2945e91f0ef40cab8cb2662ec2498716e1b840c798fb2949e8cb14e8789f89b18e36d150a5152244c68992e22dc81a5a22a3cc7694d3425949e8b728e2c4c690f25a5c44c84da52564f70bf16e2ec298b31622643b8bd1964548c8594915a4819a64ec0f18526a584e49691d22d4c487494f0626143d1361644894907e154594bb2aa3dc7da2e3cc8784da562d42946110f2567492d34221e8f8498c7465310989362449a8a93b4b8852a4227626d8d023ca5464b88912925884d94f1d29e83a4911b68a852d311422dc9992f23e1352453f24234c588992b2465010638529765547b8f321e0dc699354c44c93b4a41ee1daa793d2423a4d092323e988b109b0a92852910363479852a1e51cb889fa021e64c895a7614e4c4469472e2584b4894a424053509b5648aaba14a0bb29c26cbf36c3f85f90f32cab8f30bf4ec4649898e29e8389492122a7b8a9a5a1661b6639f61361769d90f0b214a8088b25a5c4b70458f718e988f34f426ca484d97647c83961162264549210bd3a4ac847a762569e810a321214ed8d09b4549689d9e643cb899ecf8295290c74c44a53527a2568c87bb1a18ea39150a94b42c9713bc23)))))))
(br 96
(k 2 1 0x5e8a1)
(br 47
(k 8 25 0x2cc3a429d190cf2cca518d2952b0f65c4b18931da20ca390714e548679de1844c880867a624884c4a522a284949ee0812fc4c9b611617e6995a0fe14e508a90a63b4368612dc2321324a830a524b43b4bf0ba0a44a4f7294a481c86294a489150914f4295212e21ee3ec6da1e1ee1fc6286127a4d4a39212322448a949032438284610e22dc438190da52448a026385493b08b9024b445853292185192521b44c96210f12931c7b8d30c22fc59a626585285490219c458292d25648c84d0921028189307b23e2945d0a92c4134248c21222a854852a5a3885499614a9485b8811b49d8529da5d82b5491522ac59)
(br 37
(k 9 28 0xa112109096a29c2d8671a62dc28931214ae92d2941c4bd04d4d4b885680f4c7176528c51422429d8b52042ec8d0a10b6a48529492e221c7688d1742046d0a52444131c431211dc3f8ad21e21c4189313f36c10d2d0db0bb26c8b0db1b433d3b13713645c8f90f27e07c6da0621e08b2cc4d99e7984594e1065b8638a71421dc2993d0fb26c670db13726c4c8b713f136979960c74c4294b311629c6d8b73bc14a638f320652ca38ad11a2dc8793b0c421c9787714e32cd32a410216a8c94a5884587108b464588bd16e116598239b63140e84d091081134290a52ec4a4490392322345e86d2e21244119614c418c21155245908127a484294a70ce1024887ba66122368a116a102ac95108c94a244408e20b524499a2a4ec808388ef4a42c97104094a588528bf2524c8613a42621d29094a2f41c52904294a148528a214a568911292329d88c9291da2f41c8814d42446d053a321b4b109b52446814891072308528712022b4490b25c455)
(br 42
(k 6 20 0x4d919081117464949667d98e2a2108931a662471081574288ad1352442b44911a3b4a5096a52464408c20912949a8612c4284408e92f411a508915242c971)
(br 32
(k 7 29 0x5752930a214908771292f44c4b512921c36d4912a0e40b52ca2553104d6358907d94a9484d86214a699520c51d20c4c08952027d8b54ec15d4a44a4a92955905a94a8c865a625746d92126a4048c933206528c492a0e24687d9ee23e6986d1210b2b125496a2444c5610b714ca894953c3a44b49495216c5689522e4644504d8ba25252942147294ed0a1085294a705d2c42524d44894a2521c8b5202544b08e9184b8859)
(br 27
(k 8 24 0xe27485d0a22326844645e9023149b0810a53a4b511921c4653b06704230842a921894c44589527a40c808c527648807a8c94aac88c8528a22324d9490921842e93b0e4b884640f46116a24c80831122529622340a4428428922b4748db17a14a468394a41351844094a1fc7483b89336c7b88b0b334c2048527a4b44b4912e21024b49e8ab09222c4292a2c4658bd11a454992921c45e8ad1442284909a2043a5190b5484969151da4a41dc698630a627828a7a14a2627489526c18c1344d8ce6d83196214a13625d3121e41c26cc716e131294b30c519e7784d99619e4084d8a614a698ed17416a2ec629351064b431481116254698a79570ee204699f6036488991da5291521c0a24884d234a90a495a43c59)
(br 17
(k 9 31 0xcf26cbb2562fc5a8ed26a408bc98e6844ad190cf1ee7985d85a9ee554958ed624948254c764c5b84b4a92841c440aa2122808baa8e14e32d0f02894e69a627492d17e544b09690319028c8311420ae4c826a6a2542d48c8e22342e82ec3d132308a8a1e08b43cef02051921ca38ce1de9487b89b27e22d5d03d10e124ad03b9762a4c48991da2d47b8fb0625741c52915d22e3b5210bf286574779071e6624ac9331f63a4b69612424a4a8a6a0854a5554ec2ed01056a5a988ac93b244464ba921252544818819ee34c76830916232254b11035a43a49a94228e4c9010a92454f2940ba9888b1421fc768290c2534d09352a24b4809212e22c4ac84d2524642489910e02859c509494c4908314a92b24b45b8ed26c5a95109b4548083911a1522497109b0ba4ec5f88714e2d436a521224b49905308b2a49d88714e2d5190a51341225296214a264610b422a48818c910c21341dc9b12632c5e8b50da4ecbb11a1223145b90a14a81848a1e1161c44c4911da698749420e29488c84083929422c9508114c2b4a12e214aac94931c19e458b50ef0a55f49f94f1a133d3109159c244a10d341ca98f315a4ec4188b848916538678a710e0c49491943c29c5aa3e1765b88f9da5480a25295234c439331da29c508b50bb184488f72924a4369620d31c4488b11962f44686d1352049958c5249a99529a3dc59)
(k 9 29 0x22a569d21d2c4822ce959c5b9512f21247b8408b29632a4bc83b892189205152a2a485448119e4cc919961525952d17953436c978cf68459422c5f97625658c711e68c8638cf1ee508214a91ee2fc74a52292808ed26c309712b22c44c88703881489589243a5225421d1911a06125c4d48c96a0c4a78d325a2149909309320c3f8c50ee22c464950523b496899189214a913b232264ad0b52325881c422c42a3216c3b8f70ce4b4870428c2b68390952645084c9d2408958e91060bb0f5191262844c83895a1163f8569de0854b47b0a919c9485a8a91265955d11a4d83889512131c4849b15a07725cbb16280810a40a5a285310ac93b1425a498a6a4894a01418e5487b16a4044a8f30ce284948268b10ba26c2625a88b2665949a845a5a549011420522a5291da1027d94a0c60ce528320142a42d0672640bd0ba548a123e9882888b26c1489924408f204568fb2ba254508284b5264a519610274853106308949190fb1012d53118a24c4a48088a14a1489485a14aa887da5a1361522994b22e4bc22a66342308ed0b317e31c990b519e24c76862152488294fb1662f4818ef0c232ce909926218e948bd3dc26c3b4811561846287b126458e2122594798fb1d2544698f725a47c308da2561764ac9b2ce22c2055116b654aa8f326a3b4809295249d81e21e52459)))))))))))
(br 152
(br 77
(br 116
(k 7 19 0x29c832f4f3202678a316a18a3124e8b52fc33c8d1560cf2a5590f32cc33cfb15a2ca2ca679292a2454ac87b9964cc32cbf16a5d87ba4629414a5f85f93f2f4db0bb27a5542f50116628c568db2dc2d47d88f2522f4a98b31b629c930b397a2ac678b72a22ccef)
(br 140
(k 6 13 0xcf26652ca98ad13d31c5a8e227a4096d13d0e2678ad1529f85da6e13333cf31370bf59d6506da5a4fc4b4ed45c4f4a687125a27431ccf0fe24cef0bf1173ccc1)
(k 9 33 0xdb0f716528cac8fb19e36c7794d1162ba4b84a98e18a429152041dcb50c51ec4aca108115a3bc428950ea468ab0a1304484488919654bca5848a362564b88da6e45425e48a2e18e28d5509336c4bc498539025685a906091242678d114e79824d6315a2668b8ab14d4ac4e85398a3043ec6899e0fe4186586598a7988b0631263ec2f88b19e2d4bb1652f2314a53dc2f49e8a4a56274599813bca90a14042742e824cf70fb31c598cf11763c799950815ac778ca97e2ea9187d8baa48b292336c36da10bb29a6ac4fd2b4f42fa91a9619f5246293d4b417a3bd1b19e254d096f18e3cc2452d2964ad8913326e52c5d9da0c71754ad4927a4bd1505e92236c4bc5faca0bd36d152465f433c9529a3b47504e84e8962fc79a921d4284ed342908f75744a8b32b65ac5a88a9b62423dccb121534a994b2aa2669e9870db67429d2d067a564587b92d2662cced12d22a7d87b93348c4844cc909eea789f8b32dc60c6793d30e54ca592d2fc5544b52b0c7244ef0aaa5652c6396d1663143b49127a4cd8f12d1eeb283dcbf19e79937564574459a12fa3b4a79372962dc8b9653125348d8aca424f42fc9e99e80845cb09b659cba88da5e21445cf3067aca9e88d9da15d33d21053a4217e998ed1e66587da961e633c6592b2964858912b3bc4cc33d2156436ca5a2ab48d21ee0ea6d8a70db3044685d1462a4528ab3021ee4188099e2b4628639663cc24cbb1012aa5b8959de2ca2aa4297e1424045194b16636c639552563bd3d1370c71b67b88f07b98e6886396e27a4b86294e18e469690f728c344518931561a4bf0a333ccb0db12e12c4188b1f6544599230a72dc7783f8508d14fc2588f12648c778a71d44bcbb0a333c2ecc51562664fcc095122a202678ba0b51a4bf2f529)))
(br 96
(k 0 0 0x0)
(br 72
(br 116
(k 6 16 0x1069192b1dc8f8bf13b45c47c5251729c45c8d09523e55822e699025685490a1765a85d8cf22a7d8549262ba45429cc53424f48f9de04993a294bf0bf47cdb0a927a1ec5a86911a2fc4e85495636ccb)
(k 9 32 0x274bf09d36c5fa7e4cc91891aca52c8785d01221424cc702a11f2746780911e3ec6385d10a5a840af22843ccab10f1ec174110a11762d50109d1464683450f2664b4698bb24613c4a88f08d28c508ab0f6174bc8c732c054250a11e6256559da0ab5251556407e6d95a09691f2ca0be9187f09d43c769a233ca488507b9565091556431d6913b2b43915916a29c879953422544291f0f6234308a109d0e49e9de26a36c7994d11625a638a214e17e4ea2e19e1f61c97a23618e4ed2b069a762851713b17e458ef0ba1966d88da960a145d810c70552024b97a2562565f877a2e558ed0ab4542fc45c6d94e254a3877afa28450c79a5e13f36c6997d14c36c8ba661166385d0bf3dc5f5230a16242be33c8b8f71e658ca716a6252b0ae94ea58274bf4d4116508fb12a5e8979565343146d9171f62845e8c74b413a5d8cf12b31d1503a94e4b4a685d22a0ea4a8caa481f8bf0ea32c319351e65349d9150f71b6126538bf19e256458879de1d4b509510129ea49831964ec4b83194a1eea68f30c733cbb06d88f29c5d92f1e68f82fc3cc5292a538bb0ef3dc9a91531402a4a8830a62d42e85a9de3dc8a88b11e55ab2348b1865a7e1a4a68bd15652c58d3325a3cc5e51b03947c2d4971a611a3cc1c94e1562ec5a99e0a714420c6d204344ef12d3ec4592b0a312332c8f94b0a32842ecab14d4ac4585d9994b43bc638770ca29c9312b4ec06731d0f5a42046d8cf46c4ec2e95a1f615a538d10ba1c88793510f59457d1f2762886388f1de574968b49f647cbd4f422c638cf0811e6538bd065294c502923fa9e5856525629e978ad08217452495156345170128cb1a21265397559445d690390445e52d29625495b121b631c36cbb0fb28c628a71e615911e1dc5396a3bd2f0c745c33d1b05d95a4ac658ef1b65842d4ab0b533c2b29da7a14e2925a88153c629ee07232cd1454a9))
(k 9 30 0x53469a2e2dc6793f1de968b521e4d4498c484a8b318a5746887a2d49a95212a38862d992caaa88cad210a18a23c59895a7e5484294e50c3ec711652fc1a47d9de2ba108548924dc978b292b1e64cc51dc50fa1c4768b526a8c90f56421e68a52252564798d325a584a10a10db13a948a91462cc5585496951c778cf1650841a4c50ca2fc284f30ee464958bb53c28c6895a2961460e28d8d895134479a525b4ba8a1232232408c49192540f46385d946968344a90a943c19e408d21c4508db2a2ac8ac84d575624e2995484484959512969784fd3515925e46c968d22ea909951656045949094b7242d4a12aa544bc8d10844a46895a16a564ed47c0843bc1e8a31355948b921135176408629525451f2aa214598ad29a7481f55926e34c9989097e1268c8aaad22cc13a599de08b564c70f727e4cc34cbf18e47d65022cf7274779c523e254ca8c725ac48638951667d8fb11e28c2087d3a4084c518e2d4be96512b45c9987497e236b4829a749691a561050d0f3143884d2fe6245d8b571429ea6a3218a3ecb094f11927495a6a6784789099e19e5d94712e0d25f8fb2324ccf3159159314a10fb16a4840e55d5e41426795525624cc485f93a6889a96513a0c513a4092d4647d840af2144388c225a4cca793f26a284aeaa2232568478cf0b33cc97846c9d25e4ac679de1524b87798e50d290711e61e6534ac8b72428c8d115a76a760691dc4d4bf2662d41dcfb0a2214a68999294ec4d52b08b184d69792d21d24a8ad1da66501))))
(k 9 31 0x18a3a44845f8c733a3444b55915d3b419e5995229e6284ca6a2d52b15918eb693322e23c29e4586887d57463877ab21d29a86122e2d4588ed132674b6a8646c6251f14f1225a4ca97d2da5343b8bf15a265792ca1deaa84ad6141c1eeaca6e2aa2b4bcaa208b33c4c8632662fc4a8d10875547697940447c8b8d326631cbc9693ec1e64ac53d0f0d14dc4386732225c6997e1a621e7b98e10641cb70ef2ba678459761de7482dcd115d2fc968c71debc89a8c49a2b282fd5d1623bc7d87799e4b49785592e19e4aca917634d8d0958bf5742a8ef0bf24cad8a910a19e688ab25a598688c7176568798ad0d26548792b4844ac68a02949352fc519b726e50c628ed25e2dc8f89912625cb188f20e34cad869a8e2145348b8c51a23b44988518e4bc8fa5616a33c4852f20e4d48f9e619e314b28850bf3b45348f16e04263a1e0420fa15434ced0ee408931322d4084d11621a65488520c2fc5992d19e7789d2520f361c518d31766c453429a909622b2ba8f353c45d691262145649925a4cc535790959e62dc779a21a26389a98a16a31ced0d113516a4c8e92b65e476b0225a29a68aa20d2b0868a520ef2c44cb2a08131c17e9aa2e3b479aca2663bc6384ca2e052128c529e4a8778d318e24c5d8cf14346c629290b32ca96895165174a90f434c678b518e22e5d9951662b2b690f2562b4bc9892d25f44ab8a2421c45989513a46c68933252544428ed40519)))))))))
(br 125
(br 128
(br 137
(k 9 29 0x8d18620651d3929647c4a5bb2f622ec99590a623cd311f4fc40cdb10327e9785e8a122c5191526611a1fc5da1e0c51824546da3e52cf309112943c818bb2f634c4392f32c9f12f2c2c3898aae206a183b4a395927c8f8ab1a21a6a28cb14a4fc79861a7a45491a4e176126164ae8b530c4a89d11e1a44593b13e14a878a10b52f4598d31391861fd170872368f84da6632c28d272dc0ea918ada8611ec18948cb1464fc91a8e1364f8571372ec51d3317547c23ea39560a14a44fca3aba5148a98a13e55cb69670fe61894945272594659412062528f93f34c36ca38c343c27a9fa4e1432e6948594b730e5bc47d471470fc58c8f1a752ca98b2a8622c60a7228a9f82dd4549c07d4e4749713124a8ba60449d570b72f48e86d88f95a2f5310b7089252aea468b98e13357c2ac6089198a2d45da7e0ca638950c716a2ed4315f1dc59463a4e0fe5b83b96116a2dc6198508931c5da2e2662ac6395311a49c9fa7a2e624ec293d18a4750335c3048f85b97a344529530ee17a45c9c976272ab88ba461172f4ab0bb2ae9f88ba3a0a10ae918a309ba464f92905ea2e5b94712934c48cab12355c9991d11754c26ca509b1dc4e451a3e1424547498a638438d323a29a68a7618a6b86b93d272818244bd129344a18692062649305baba1cc4893b0ee5ec9f90332cf7)
(br 142
(br 116
(k 7 17 0xbb45d2f18e2ae2ae5d9ee0bd4bd5f0bb07731c598fe1862849107f28c2cc850f727c13e46cbd22c186938f716e4bc8d9962ce3dc4f850a2e46c5eb0214e2cc5892b1762b432c9113630cd305ea5e4985b848a2e9d8638528c72dc2ae5b8d3266454bb19749c31cad0714ac8b8438c716e4c4bd47c46ca585b9a630c2555712612b254699433024545b97614245861a7632c428b48972f44541f444a6a214488bb12a2643f88b1a66389a8a52cccf)
(br 148
(k 6 24 0x3dc979370a12cea599e6042f4c70f736c1ee8d92f2dc6593b1eebd97728e59c958b514e46c5995f1765b4638f319625ea193b1a61cd3305ba666b87b8679472f4a2a2e28631c978cb49c52d1f)
(br 76
(k 7 23 0x6b93728c568d31822f418c3953c5389da3e0ad21c29c4b1fc21c6251727647c5581617aa38ac91f2c45646ba5e25ebc8b99893dc45c34cc71362f45395109f35c5691b18613e9d93d1eec084388f98e1086b92a26a18ec48c09964ac598c323e4bd2307f0b345cd10d123e49834c9eb0248c5a87f1221a45e9993120e4cf0cc94f256194c70b318e679792860ee978851222b44d8a3186344a5)
(k 9 30 0x9f2aa53d3509510a2d5510ba98e30c5da822feb094d2dcb72944285b942084b185b9821844884486d18e0da8195713157c9b13b0672dcbd88b1422ccb18c12544dc9795726646ca393b262162afb4a0d22dc710950642768b9a610e2cc3e8950951ae448a30e22445902c96e29c4585b93e34c428871221c426c6d0a44c5891ad5b44bd5111709540c6986399630c5982ea56295270588d7614390b718e454398930da214538bb18222ad21b65a415ab498e1643e8bb26a30c5a8c112413c5b8bb0bb26cbd05892225c25c1c99328620c428710d324c4f88b2f4244a30692cc2f49b0f72ec0b2508921764a86596a2946183f8a71a6584a192709126c3d84893e30c2e8b314f4f45183492a2ec5a98e1272f4428971361245d8390e22c44f8348f71365098512a609511232662ae8f8afa4e1b6978390bd3045a8c313e5bab21ee09f53d8925e49c224391672f459d1f0891d432cb12a218e5b824c8f8b712a35c590a226cc483930440d176642d23dd4b1562cc5e9152a246c6984a8cb0b72f469059093254254318f70fe53ca88ab13562431cb71365084a8e20d35644f8b52366245393b1165445b89b2f4370c70c71a421cbd0842ae31ca285d2061c42d94219c3f8ab1ae1cc618b31a62149a8638b21b44d0b516e30c348b3072114a50a51892b24a8b71a54d48a9510721245a976069ad221c2d8b31123487f0da5045b869a2e4d4b102f55952c559151362cc268bb14a2dc8b8b0b125448f91b162cc99e1865c57905d9222941891b1163041c89397a04496e638b30da4dca32f24f46d86d89f2968b84915a3022449510326cd1))))
(br 107
(k 9 33 0x2ec693124ec3f943069594a784542acc752418a8aac20d22c8cfa6652cdea6a1612ca1a4be94b18ea48b749c29a1031a59524e634be9651e6215234f4c881822dc5d86d4549e8b522450aa2684112a48b118e30571181524455611e650c0c8290729193337a594489a12e25b5992aa0e230c5d8b718ea083054925453d1b1352945c49da8a28246c58af226a9886dad227a544b682111e1b4b88f32aa5e4a294126427e292af9630ba2ac4c85924e1b4b2858a6a1626d8a30afa064a88194a9193b2aa53c799452629c88b061a062dcca9812e25749f94328a4dcbc93123654ca696943c43ced0db26a21e4eca49234e52f0638cb16e879810da22c7994725e4dc6288d24e4eca189b29248d2903d8f34d4cc8590d229c5589b18a2dcb491b12a13540cb110336c1b6275352ce5b4c281ed351352c46da9e4dc938951365a4a11031672ed4109cb0a4284e4a1276988b284aa7697821d03139254ae89ca766749892f2e2605450894541fc4d4950cf40cb388b10e3b4618a598e4bc4bcbb12f3041a46090328231c4b05d9622065a8722ce4bd610c71826da920c70a736ca691b13a508411764bc588654a517)
(br 97
(k 9 23 0x3f9151373a44d49714e1d29393109e1371751b0bd18e59cac92727240c871274a44f48d93528a25c988b74bc454a308d081a8e938a728a52c7993b2625c4438b72524bc8f09a89199e8a855182274224b72763cc769672524bc9f1451372dcdb1472de067524c492e9a9552ba455750db4c44bcbb0db30421c9d09f34c8d84aca131c1354bd272f423d630670b527c6386385f58c29d1b17a2369783f9a67486384b9b6236979272dc23c1786da5e9d82c253a4e34c21cc70ea14eb19672765bc6da9623631cb38d30fe2d4a29031764c4cf45c2b2979352a652c8a9171122560d24549d62418eb998117a4ec658b31a294881af22fe26a5185093a574a9b3225e2524e91528a1543128620633c31cb317a55c31ca726245d630b310328c6387f1969c82b29a83d24e338ba1da206978a996e52ca191722a22e9887f3042f40fa4c8bd1a2604565394d4769792d24c55109d96e16e2b9990e6564468930b727c4d55127213a3f8608890c61425b946182a284e92226a4a56305731cdb0bd46d0f)
(br 147
(k 8 24 0x50445d452721965a8a50cb28c166949391823482aa528550d234ca18a1a8a5b8cb2667b8528e90aa25c569770a190e9489f26628c34d4731c2ce9c9292ae14cac9411564cc4eca31e6768748f34c421c5a86913a314609671162c431cb31564ec518f719681821c59a2e8d8504951e6294a59290e92dc588a30a13dcac9364f408531c5e96745c538b108728e31cd30c72ac29c5e9960a73cd591174ec22e9a9ee0ba1c89a96e8a8a2a5e1a2266a48ed0ce5449f93512a27c9887d14e22c4e96716218e8b92f23632c7ba461162950f1170969f83715a25c4782f8f669853266162318528d117aac89b0cb28c57d0f27a22e8a88b9472ac45d1b09a95534c8a9ee26a32c87a7614e97858c9f98e2b4528b114e19c4e88b26246c8ba4614e14e4d4cb3cc91)
(k 9 37 0x4bc57c8f8991b631c5b94a34ca194d0ac9760e9254bb514508d111f2d45b8b309531c4e54b11f6246d8a329456581159664658bd1621b64c89d4d416e3cc6d8852fa5b4a395529a55c9f94a9989aa921e643ca0aba1353a45e8ad4545242f45588d13a2ec5b8c51663042087d1123485da2a664b394b050c9519f4d4b28f327e22c598851a263cb98b5294c49490fa9c84904896a2f4569d20fe4c8b145c0bd4d497ab24e53d04f0b232c2e8a32824d43e8491624f44c9493b44fc1ee1b6a1942314598412b22ec8f84f90f3a456a8a0b55154b3323443a48525e2c451a520f745c7695d2663049e94f48c14647cb711e1a45596715a48c5886d1162d4ae9492564fc3987d1962f447c2d4a511648c9499e45426a528bd2d22dd1706d8ab2664fc958b116a344a5274274b30a53cc6085e9a69d84694318a5b4a68628bb12e2745a8b333219e4c9894d4748b114636c3152340c524528bd1d28d95109fa5e2549194911e29c518f71a227c6d8c70514c116e534c49990598d29ca621042627b93f30aab88517a1444891b1494bc5246d8ba1b63dc6d149454b88248bd254a081dc691454bcba8f71c4a58d145c588ae86da922f4948bea3624c918a13a44485da06264ac93609f1a206396a13e5d89151456912252c49992f216eb48b314522c3455908a0b54d4e90489d21762dc318c24a8a08e908a664bc9892da36c598b12b2818638b3264a52ba1b45e8490b21a4a493d23645487))))))
(br 138
(br 116
(br 117
(k 8 26 0x51c9e85ba3a30e5257529c2e8b524e2dc4b89325623a4a44f92323e448cb0932cc2ccc519c518569761293bc8b8b327416e4e92323a2e2ba92729250d3b06723a13a29c6293d33224cb71462c45d9231495648104c96a314948bb4d42ac6293b29e2dc31c8914727458935166634958ad11f2ec6cc558c51662dca30ad4c42fe8b91e968628c3166256a98af98127c9488b89f2dc3bc9317d252a788b8be13e9a85691d29232c630b718e31449a7616e8988f34c13e8e86322648c479451762449895209da2e4e92b43c18634c51cb70b75fcef0c34ac256bf87f2cc47c77ae209f4acbb0b722456aa21861fc4891d19647d1b)
(k 9 25 0x45c8d90711e28cb51ee28e29cc71de2be3cc8b87d25229cc50c74ac0b55243b9451024b4db26c4a4799330c623c6d91718e698658c743c1366395a12e29c878ef18e59a4e29cb513627c468ad10a4b45193b19624c7989d1a64a459a621366789d93513e4c44196e0cf4d43e89d0d22cc569292a22dc879762b2b29710ad122122286638d32d21a62dc9683108ac086e1623e88b8ef26c19731c5994f0dccb0968a91960a765c569662dc371261b5610d326431c5088713727c32cb11b624c8784dccf18e24c659661225686592d2dc0fd3b18c2a426ccf2ae1fc8f8b70aa43c3e88795a5d8558b083faae2e2679731ad47c2b58110f23e5d8cb21c4d0610a92fa5d81996632cac8cf0d22dd3104484528421d2d27632c98a528e81a663a522867b8b70b72528e8439de15954d2d099a8a4956907d23a9885b8b30db4ed5f0cc8fa4752312d073264af95d10eb084744498e15c4e8c516223cae89312705731cdb1764887b92d26649c9b087a763bcac8f70fe3145d92d4fc4fc4f9e68984c89185524e22e51cab096a6a6651d10e14251c9d9312b42ad2b31c29d632a214249c9588d25c25c55a3612526421429c732b21749594218e9d88e92e69814e428ad1964c8fe0c716d3bca728c4b428c4386d24e1fc6712e5b81fc3cd2725a5391b1a644c9493b1124ac244a316e6284accf18a5988990724c1dc4fcc71573bc4284d8f35245989f131664b18cb12641c8d96a26a5246291d2ecc3))
(br 148
(k 9 32 0x6d89591708731cc328e58cb38cb08f2dc2e8959ee13651c9f89f9ee1a43e85f2925645ba4e2464c54f14729230c7f0b74ec51ccf0c32ec49cb10b50c12c4368c52ee2eca792b2be2846387510e296618b70875144ad3b19e13b19e1c56d16256ca094b1462da6595216e1ec61a621692a49594526233c43867a7652c930a11b68b9ae0778a93dca11864c42a4ed0509ae4386d96263c35c35d5f1a633d3b13b1811a5650a12dc2cc5488932d250ef29e32caf8b726635cbc92d19e4dc3456315954c8b8c12768e87792513560c878ed16631c559171313225b8938c7564688933ac48c59062664ce96d262508450da564c28a91964dc939651261de9685dae61de5e892abe28634cdb0c71b68783dca3a8636cb989d15627cb194b1763ac87aa624e3bc650931ee4d8639661de68a260549425a4d737a52c2698d16e604428cb1261de4b51d0a790e3dc2e95b2925e8678fa2962ecb31674cc6446b9d628e1426b91d25651851a621ee6885998617a1eea98c31ae89a361765642a44d4d72c4a98d30a933c33c7d0d726c5b84ecd749c0691565485b0fe6b9ee21e49cbd09a96216a6b8f71a6c0821c549ae3ac35cc15142c45ea2e08f35cc71a230d0713f1b652c9888525a23c6589fa6623aa793b09f28c35ca716602da92b29512365a4338c51462cc21d4f2629388b9a62ec52ccf08eb26ac843a0e10e8784f92721e5bc83917096304a398644cf3)
(br 164
(k 9 26 0x1961e658d3f18209136c838bd34426c518d129e3b4af92313e1fcf70cb1e6a38c509a2cc2864898e1964787994709a34436d170db3dc8386591e1466389fa8618e7790e13e4ec318f311e69a4e14336ca394f2ca2569a8d12b252c4953b19634c29ca304d9b629cbd1da30445cf31661a224a6226a17c928ed2a2124799765c427e0ea9396a2ac4992313e2841de1fcdb1423048d84918e538bb048a4636c5c56d28c11ea391b27e1749b8ef13624c688a11769883bc518ab48c4ac91942ac89e87522e28c4ea7613710e638bb1427688b9e61225643489f9e63b48b8d133c4d4a888f19e18e9d8958538a124a4889f45c4ec8b9e619e65a9617a26a9ea0e61827c3a8a395621caf89d27653cb293128c9f92b02d58927e1525589f86331c18d6519e2ee958c548c13ac48a927c48c95a767b899ae21825d44e8250ba21c98a821122449593b0ea1542487d2e265448d412c41813bc58d5f48cb88870549ee678999372360fe33cbb0f660c2693151c1de408b15444acc304fb029da6a24660cc084faea504f305d93f13f1fcb992b2de4ec16d272c49894518e8b831d3b08f45d4b03bb069188f29e0dca39710835044389a99e7795f1952a4958bb1774fcab9072de11e9d9451e69e82d45853f28623d2318228e1dc969e621c2da3f92757c3bcaba7a5c49881a465b029a841a821434fd1712328e23c50d7f1464ccb894126a63825c4eac229c9a9862ce64ca092d10e5c43a96326a45c989515cc63caf97f13f3cca1a7613b4fc3e9471de57c3b96926a959b66b814430cbd0a92ac3a8b328c5c4b10b33b44b89b8cb35c3026b8d316625c618c654c27d3b0b141c63827d810ea29c6ba2e27a47823ced1863457f0b11ae45c538c72b220e9e9761ae4ac9ea9616607f1dec0a6a0b2644ba94b45c2258d2562a40836054713460c6315f22e4acd709f22e47ca187f2ec45c8f21ceb)
(br 172
(k 9 24 0xef14627ca184389f31c2f428d5712727c910915b43bca187f0b34fc9d92706727c7596a1b62cc6289f5e427c711570bd13e31c6d931244628532ac1263dc538752f5750c70bd2450710e28c5e93b5d43f93f27a43c7b8cf09f3cc3bcb509121427cb317518644c7593d34c27c75a0e23a614a293d1312564f44793f20e4ed5731c41c878cf1961fc63a865084751324636c28c7d166146538c51de3cc8398210730c32c3dcc718c6089e8c30c6598558b31ee9586198136c28a4f4635c424e318c0a3a4ac6d8cf182c285389321e5e85989e90730c4ad232763b4bca7e27e3cc3b4871464d86d91e18e4fc2acef18634c6d93b1da21e798b344c9913f21e0bb43c5b94f21c50d1323e33c5849e94749c48c43a7621ea58898bb2e27b8638f75d455c55d1318e2866092d1a65b4a58f71355d4c4829cbd21e5c45b87794216e9a85d18217a5d92b5851d1750850c72261b90e4fc4ac899a63058503dcab4d42f51319e5d49d95d4c423e8e92725633c8988f1764fc6193b5fc2cc4d4b52863dc4d8913b410e9a8eb41c09733c5d12721c538d33cc061ac23dc7693221ca732247c9891d21e04307529c911861f4b51272cc6982f4c330448c5aa2617a5b88e88e97a4d825d0f3ccdb1a417aa19071e60c64cc939471da3cc9588f0e644c9193b1465089f01136c6093f0690829695128215725ca892d18228c5d8d320e3acec8608829e96218e18e8e85d91d07f32c518ed0658fe6d85b2c64884d07f314474af94e122778315134ec5b855865a3a678638db49c27e5a85d09f44cf306724e11d65c67ac62ec3dd0f1876446984accf1763bd2d11e44c44d3f1611e6a0889af210a10a4d44793f25aaba7a24e3b53b21c1769189587f13e48c2ed732fe50c31913474b88f326c48c9a95d1de2041a962136838588c53aca9)
(br 180
(k 9 24 0x30c870d30ee45c2dc40942638b892223a4d85095615a43ccb04d4b7154d110a15a34d8903f95a2dca70b70812842851310a344154cb27429c6d8b31960fe2f89f0ad34c344ef1422ac0667790f44c30c8f0b333c9911713a5d89a98a10e24446ccf2f40c3474ef11331c6b8b70894ec798a8a1e07f264d302d1664e9461463bc898050320b42dcd311e1cc488c519e4ac5d8b313a5b45e962112156638605352824742c92530c2ac5d0d345c678689760bb1464496226a598344991244ecc51612f47d26213a10f27467b2e12e2f48f0ab24408f21ccba1e398c506d091274b109d0d72c46289b09721d8119712e33c43050b0e13a438cb1663f84e8474a12c5330928cb274eb0b192e61c768c529626821c5e8b125c5d0b7276898958cf29e26c3a9312264746d8f3276214658bd11e6984ec8e95b19c9890711d44ca198e07f474479170c74d5750f316650c7695f28e54c45d5d0d71de3223b98512659465a6a4c489a360f32f45889d2ec690b28bb2b657465943282928504db4c4b384ea7a19e275350ef2625189e89e976a29229a9ae6749b96529e3bcb89952ba494595450db61c9e847a7618e8983bd271374c5470d71762f5171571424d8ce2762ae29c9989316e43c79973166664b18cf17a2c65d8ce8e84789d2c453c7591d1621de898f30b133c4d47791320e9ea3628e18a4f8ef20e2f45d89309b276678cb34ca9)
(br 188
(k 9 26 0x9a6d90f13e2e2ce89323e30a428ef142246968a0aca28aae8c2b022467585b9232863bc879a2123344aeac215a1555115706395aa08cb10a16e96836aa24ec878ceb1218e2d4688551364082b5412764f8618b70fe48c9d91f14e35c7b8cb2a60e4584c710a27ca14744f436d1323e798918b8a261d6768689711a654c49a3a22679833d5113634cb302acc715730c498b31a28e8cf0be12c63c8712236cef26450431c2824091227c5d8b5474ba84c8b22822a861baa5944756d0990b43146d2ba249310c71714ec7990721e2dcb08cf2be9d9251425cc8d93730e4b49e9432ca33c6255d13f29e1b6a08cf5845055f13a2dcd711321e59891961344176898f71e6a9899ada0aea766d8d11a629c5d8b318e26c678b70db54d311233ac47c53c9197711f1ccbe8b3abe4eca294331c47caf96e46c6989d8f316e6586396618e678688ab98e4d8eb07f13336cd715343d1d1452da1b62dc9688f99e48c598a70b524c4c49eb5a5cd1d3bca9)
(br 196
(k 9 31 0x10f27e344568751b69a88d2822b4c694b0ea214604a30940952d11e2fa899952ca0d10954508e84a7b8a282510a2289ab0a18123a128712f43448107baa2d69750fa2c447c0f75157155c3cc26aa88c755ca5a3a11d24d7d0b8a6a658a58ad91f23ace9674ec4d434aea2145156511f2aeae8a39511473bd2d16310a6f4938c791f474a284e9b6182baa8216347c9693b1e6c08478a09de43caf93527ea18c09512ba634958911414d4b299118e838689271028981766b8eb4d4938658ad2ba58c3a96713a28d230db3cc49d170d1654c78852a221e44ca1a3a5944d52d584891850224c33443889b10a47c758b308921cc2aa2604ae8b11c14b44d4c888259426a574899127054508a1a45e89207110a3045ab9226a5c44284a59c568491026b45893b5b45c430c5a8bb1322b42e92d12240845166704b0a4a4c412535cf322e4d4b391f1d626aad8c2b1e0651056d1360b54d51d11d28a68896aea33a1128985ccc29128e88ea4e41c30a898d3514224adb2a1ae23e44a4a0e62448f12d24a4d8a28913ac20c6751d6d46543051d3442286895b2cc4ea82091574938f724a38833cafa4645c7995b20e246958a2a8e54c24e2fa6a2268794b0968cb2445051359c32cb6afa113514b70a3a4645c93877a8633c5152b21e8e891a4a12675ac2122122559532be2dc9d84d99e014568879e628e36c698c11662dc9a97d17a8b89d09b49cb284ec67a6a5944794b2be1b6798ef22e6b848a8a1e61e66b89b23a898eb4c4a9)
(k 8 33 0x113584be85f10e41ca599d1d643c8d89aa661734d57127e4ac1b6b392328e4d4d087796e2c25c4cf11e17cd6a5a23a43d1f0b0a3aca8b0aca082ae88e88e92644c134439952ea2f44eae24ac4751f1932ce17c7589d11a47d2320e4b53d1632e25749a8a0912e882c29696d474d693f11e3acca91323e5942f90f49c5c48114210f1ee3bc9f85f11e28423a9aada594574cb29eb086b8b211d4f5131d63483dd714942845b8a78e64d47788e99e54c9385f17a2825f49b23e45c54ceb4c445c1ae34a6ac8825a32c8f8eb2248996d474ae96517a1144e8692c41d49583bc51d6744c518cf35a14144c751628e8b8a7e5949a89a8be2c22e22f9675b40c717a198cf474b285f1da688658eb24e2f50f16d3025089e91e2c292932154193474c0aea17c509331755f46757125643c9296d1f41662ac918779863dc6791f2363051d0be0c64d8db1422c44793f11d1f551))))))))
(br 142
(br 129
(br 156
(k 8 32 0x33cb111224c51844976084284558d212a598c30aa1a6224a8829122b88b88bb1622683916a17902f2247f0423686585296a2ec8d95128e35cb18932c4558969ee514509751b628c4a82a96a49c8909334c494c303958427cb30ad9613dc690c31762d4518f731d3503716a31c698b207d34c2698215630c9906393d49c35d510db18e7b8879761ee9989389f6ec3b4dda2e18e6987ba361b6a185a92626a2d41fc438f72c43dcab0f745c50cc718634ccf0bca9e28c6989f24e45c5690f4bc631471ee21c5d9330da2244990f1ae898b086381b8c716667b2e28c3189313235c89844cbf8a331cf706330c999de21e0c73bc59a3e50c458bb1b64bc4986154715630cad91f166679332a26885d89f14a2244c8eb1562d4598c71861ee31c6192325e768a12f21ee77877a661863055112750c45c53cc116a30cd70ed3449b)
(br 172
(k 9 28 0x2d4cb19e2ea768972da3bc1fceb0a134c3dcc1186294599890f719e34c4bced24eb0828cef1da1fcd098e27a4cc52945186bc8b08c143c2143e8c319e24c6089a19630461aa21de0ee1fc638872e2254c293510a2ccb18b26244d44c9da25c3455124e305570cf0e23ac1f4991da5442d53514a30c490632f2588998f726c1221f4f70cf21c758db12f30c33c4d0ef1244f5511822cc878a50f726c698b153425c528ed126a18bb0f70a107228c25c3fa7a24c5d8bd24426859962106248678f722c2450f0bb18e89832ca127c2844f8c704d2f4418979761a6344950331ee1282851f2cc5890e1ee0fe9783f98e1ee5d94326c2eceb2a425647c5d94329e5d46983925e52cc084d14a6792d26a26c6d87f26649c1565e84d8a10ae5a84884a0c61c88105096a4b83193212e54855a2624c698979821965d82aada2c65344d0bd1f4529ee32250c9692f1760a41fd472664f4b10254cf4f4589270fe3bc498b32668784b8bb1a66447b8b11d626c938679963042a4c708712a32cdb3b469)
(br 180
(k 8 31 0xab2c487976624aa8850cf24ca78ad14617524ade96d10a5545192e21e53c4295528a236a38fe44c2953b0a92cc6d85497a21e4f843d354bc112678ab2aa44c758ad1462ccef04399e618294cf26460851d3525e5845d8db2aa44c9282cccf4f4d304a9a133c9594b28e27c308558bb224608a31b61d43f91331c0a956ccf25e34c5da2e26c2f444a4e0bd4f45982eab624c618b2162162938678b11822ed2514b4f42a8ba8fe34c33d1b22650443d3b063a4e44c528b12c22cc5d90f276a783050f4bc2cc8b8cf0ca18e2c8a11122c46913d1664d9da15a2646093b166284938cb8bb25e53ca396234c33cef2fa36c768bd54425e608609ae33d33)
(br 188
(k 8 39 0x459ee16a6782d57135c5d4eb25a2542b54114a36c58c8994328a0ef3dc509232e236c8907f19c4f4a321e11323e77a5a1ee9982a9da27cc714121e5d833c5da825d49694d2c424cd32da08124651c8d9632ec6b82548713228a528a110a1eccf0bb1fc4bc7b93e43c6d8ef12e2ac871422143282f2ce25c3b86319620c5189f24625a5d4ab9ee0946d8810890e44b51303291227ca519d2ec2844b0651343dc7f12d286998b1a1e13e6b8d331c1020726790f13e1fcc723622c6984d13b44c6b8931cc10a21d61093604664d7176674b6955236294b50a099e51c328d31065fc5d51f24a27c504ef25e43cb11d65482b4bb12643c2a8ed0e62846781b85d8c6588db08a1124584395610e688ef1a62155115f25a4ec5296124656c9995112e28c5884c9d627c899660a53bca896d1a661812a919ee34c619530d346c2ed5128616a2ec54a5e3449b)
(k 9 26 0x134b889f19e24c6880924a7442c85693d0ca45c194cf5043dc5c58d0874b4ba9a121e0b456849a7a09a76912093504390a08fe33c3ac8b0ef64cbf9432364bc8512707f3dc9992a06527c678a52862829997f25a46c9790f51c5d51f0a924e1f4918ef28226c5589a9470873bcf70ad34ca88bd12612e598af89335c6189a9332943dccf17524633c8d92f2549905a8994f4d69512aa31a8f895089644688449da5b4810ba87d0ca0cab884d224a88550c25b43a96203dca94f45d9350a958c9392d182b09911021542a4bd0fa2e2448a5161134308b10ea2546932e9a8c331a534ad826481182285512261da4a8ab92724630c6096736ca189a9514ec1da47d352465349693b1362b44a8716042043911f34430c68a8e1b6c296d0a38baa3e5443dc7f2764495f2aa1ae31cad14d3bc6184a93e26a928b32daa081da5a9ee684ad89a9465441c8c110a1d46d94b31a2ec89ac215a2aaa08aa976176618ef18e50ca69252da1562ecd0b0a2d4491510ea22816a448390925445d9ee57c698b323e50cb385a9a214a4a96d33c5448f97a28e06793ea09a51de43c929124b4695351255142251f2362c2be88faea282c296d0810f719e1344951f2257109319326a4b4a28d31262851f1250e2678a796613e504bb1352c23f8679672be48c758db18c5552705aa6a879da5485a8ab0890bb2d53508a3045989917a1d48f8951a589)))))
(br 137
(k 9 30 0xc108719628c528d107b93e2ac9996d2e236c9498e2ce3485dabe3aca90aa2be97854c7f2cc61aa631c338c129622c5191b1da43c658344bb30c0fe879b62c44a5891661569193313319730d3b09d98e304ab9332364dc8792f51c22c8791b1b632cbd13d14a27620d1f3dc2d45188f97625e5eabe1da2249694718e2ec9989f3acb713b11f4dcd302dccb4a4af93b29e176878bd12f24c58a861265ecb39532ea46c968f72be55c5d92f35c0ce969472a657c3d8a11561827597315a176688549e62d4a593b17a55c6d8338224672a4c71861371fc2be698eb1ec34c831761d63b85e91611f54c558bd10a2843f8631b61ec2b48b1d634c9787721c1fcc32dc0b734d1f1d22643b84d0c22a46195b10e2ec34cc71165987594b0a94b4d71470fea1a2e13731c4e418e948b72da1767ba5a50c5e95f0ee1fd170b718ea98689260c753c68aae09e29e638f74f44bd330c736c9b08f8b731c9d863aae23e3f8b31392d48785ba3625216a49a662e2b182d51b2c445c2dc930b72c48b0b125a2a4bd0c734c55c9c88b28e4b45e93b13214219ca90b60ea348770fa1cc3f8571222ae58c9d9470832dcc98670b622c9185b8c607d48ca3136638518b527c4ecd30a316a244930b545cf708930cef)
(br 135
(br 119
(k 7 24 0x93044aa247ce907b284499393dc224850ea5b85293e1ee5e87f0fa2a25987b8a92861fc4b94e2a225ceb0b514e45c7303b96e21cc489733245c9d89335c2ee56cb730658c2c4758734ec599160f72dc2f48b94255c2984394657c1a45a9661cc3e8a52668d8514f70932cca89330fa1cc3dca728e61c21c5299526e49c9987d28c6b87f1164ed291222760632245096e15c4b8b314e50c4598e15147cb188b26646cd105194e4dca18b51b64ecc3)
(br 154
(k 8 25 0xb88b51614f48f93301127aa889e8c21345d8b102d0671948908b0b1545a52948928cb69a12c24f49785d1b6254588a90940b528cd88ce1c85e8458b128653c5d99647c6d06baa226644a3623e248498cb16447c999611da3484a9610ed194269a50ed26622c6d0892942dd5717a23651cb10bb0312655113d285690a396a694264b8b3254ca584caa2614f70769510b34f463ad2294cc8f723e2f45a85915417a548f722e3cc4f94f2ae4ecda8cf23e144c49514c447cab85d9da50d4513d030ca14f43b8619966649796a0f755d1f0ed5a42d5510d12a2d285089a2ae3694513d50c3cc5985919e6244f9b52a2344551552f427a50962ac82dc870872d45d8b119616ac78638b613e47c6d8d154419cb318646c22d430b55b539)
(k 9 33 0x33c5c42dc978c716630ccf1512ec38851d5155c624ed0b727a9d8619820b728e4ed390c13cd1f344344bd1d224c588f717b1a2518772dc3487bac6214458950f72b4cc8cb17a4cc598c10609862544593b2ae28ced12910eb389496212e3984bc44a523e83f9331961da618972ce6b84bb0a18608e5298e5b4488b885b1422daab88b19618e2c491044887312b883919c5e9521524bc9892927213e9d98507347c9336c34419e50916674ab9511464bc608b39763b458893276a184b8a52aa4e45b95717a8d822c224d12364385d92a3a4978a89621765389d9221765e851ca897a294929390fe4dd4314330446c2ec973ac2a4f712f166304db0d117a36c9b9862a26b83dcbf9526389d8bd14211649868986266598459d61866087486246c46ca8a5e276544509622526d852a3e17a5848f97f2a24e4318a72b64ccf708b35cb754c36c36d7b2662ccb98509a229c3051f17a4ecb0a4e27614a1dc6b96e2523991b2721fcbd92f0b755c55d530a13cc618bb1312ae2e694abe16e5e876ada0f34a5270b73324c4608c317a2ec9ca860a94ec5e8d114253c3b9532be49c9497351d17)))
(br 172
(k 0 0 0x0)
(br 139
(k 9 33 0x285611fc4f9da6345856f17a3bc9d9410a70c72543f9991572ec6d89709534c79a3e23e4b4b11614bc322c48a925e67852d2514f14f33d3b13b49c52ca3aae19ec685094d46c51cc697a17a5dad225e16230c5d8d133c4295329e6049b94314b504a68ed0a1584a293b23e4b55b16309d97618c6087f19e27c3d8b70d24187332646c9389b2242252d0b198e3045d9da2f589063152b982ec939da6988f8b216a3a84496213621c990b7282a98508fa294f71694c42622547514a3b4b697131a2245d9673224d43dcab8b1ade6649684aa622de68841a8e1dab687b90aa789d8f70d333c5d99935a51cab9621732dcc69ad16631c6896717629cb0b0a2ae1629da861ee2845397128a1de6d9690b118e678bb1da928608a51222d416e6998e3ac328bb09a90628e5d9120b3294758b55cc3b5310b53bc2ccd10bb3cd1f4e423e3dcbd0439a65b8cb98e162aa80dcc728e554438ad1d660c2a45396e5cc8909b0d32dcc695712e49c8d8ad10a2aca50c719e1cc4d981276a18f30a697328433caa93115a36c75a5a318184cf0a72aa1fc528ad1b62dc4093b224c30d32cce905e9623a493844a5e24e6d8c0a8a16e5d834cbd3dc3225b9672b65042a5453126045157114f36c9b96d0ef29aa386899e968b898128a4c47f12d25e5a4b69313b41d634ca116a214a094d35a664688bb18e19f6145d8a763ca286d26e9c821c8312e4bca09871825b47592d0e61662b4329a61627782a6438b1262929521767987d47d29)
(k 9 28 0xf72ae0bd2ae9a9c929a4b4a885a54f27a1f5291321767485da564e4bca5e22c618619a216e30c758d71fc3dd8109b1292f4528b51d23dc6b8b490e12a3dc55b0a24658809aab8a12a43a4bd0e94c45a99925a5444c9391a29a86255725a2f45085496a3444c8a88c797a94a561692a45b92d3123a44485e92a2be459391a425e6893730ccf054aae48c3f8972ce2dc1fd352a619e5e8932cc50912b796e75cd1859332144aa84995216e2a46d0a92b43987f0b722c4c8264bcae64c4b50f76242c4e90518c69c8519552a63a44c8ad0b74cd2d05096e19e548b11322b5290cf25a688678970a908728cb70fa26428cb316a5e824ccf30228c568bd2444bc294cf14e0fe599a67781525e854aae244a88a112e678eb0a54b49b8a324e14e698c10ef35c2f4c30a91ee2544d9390ef1a4608891a62946b8c30ef2d25043bd2928e3b4eb077a7a1eec79673123b4a8aae5b8698b51fc8514725e21c9193114625c5a83e9ee10e558559ae30c254b70d7204614b3afe19e5e86baa21522aa5e9320cf2258927216e688af96653ccb))))))
(br 148
(br 131
(k 9 29 0xed3cc5688328660ca389324a43c8d95d2a64396726a4f47492b19e2ec7b85498e2b22761a2919431364ac2dccf0e629c4acab1351a2214a19475642dca907f24c4d4bb17b0e6a79ee1ee9682ec3198e9f895a5e2567489696246c2dd272942c64d97a11f15a549a60933042d429d0f21c9284f97624e28e4397a28e21d3d14a14e74824cbb48c25a9189f2fe4fc5d98e34c8d98612e13f1a697a8a46c58a2e079952438b7186304b98bb18e48ca893324e0fa26c558bb14a2b4a28631820c62acc70b67b83dd355942dc9a99621e31ca889e887175830549ee3689e8f72369684fc9a8ab13a33c549ee4f854854a4a4ad2f11b25e8b8999270a94fc9a85514a4eca990f22e1ec958a10fa588978879532664fc4fd2f2de5244cd2d2a49335c21e47d2f17a25c3d8b513611f4bcab04f10e65847cbb4f443cb714e25e50c528609262dcd722e15220cd308724a23c4f50f13e4584992f2762ac8d824d8351c999430a934ca991708b2942948d9172a26b88b96e5885b98e18617347cbb16e34c639273a4eb)
(br 135
(br 117
(k 8 20 0x4793546cb70b728c2f54713129c46d6509335c28c5b99614d4ac9e8c11961b4448b330c4ac8da2e2563bc588a922e2257f09eb025149896519615c5d95b14a60d2505992632c5d14747c9d8588872762b2519350d74ac51d1f13532c28d650b145d3909c92654c9394b29e3048f8b316a4dcb28bb11b1765ea2623647c5d9a207f1764b88f27a2946b8a898a57c8b92715d2dc89a5e1961de1de4e8a313e5946584997a5b84991e1fc2cca70bd2ec54d1b25e10e9f92b0b345ce9)
(k 9 27 0x1662ecc291f11253c9e8a314e2b420c5988f1462b44486936c7782853123e2249e8531664bc5d89894654c4996e16e5887998a3045345098e16627249421d1f14e0b5284f72ca3141c44c9d216a498bb1593cc3448509724a4fc959522569794a54460a8a1e618e0b73dcd119e19e32856a565746292f0b316ece85ba6218a2d4e90798c55b5471de5293d1829d85397a32c32a2dca319e2ec3f95313b4fcbd8959266bc8b8b30a13bc49cbd26a0bd28d470d2276448428896045e92f13e679271de23c688469661d4c18b7099224568930b7112518498fe29c2f4bb0ef2764e91b21c4d49f8519a265825c930712744f58115a49c274d1182224a98bfa8a1269d8498a2b929c860ac62c64c4958c10e2674b2857494db0929462f45b9170d23bc5998a618ae84e53b28c51cd12a646c5992f1861ec2f43a4a38bb31c978c31662c44e96e0f60a619c518a931c21cd11742da638bb23c344ed0239ee23c6189d11219c930f71fc344f309f08514247c5496e59c6887317a31c4cd630b73043e9b618e2dc608b32e62f43d88f49c1525b89d0aa17c5287f0fa13a618d117a2a66388b0c330431d3b3bc574638db0f62a43488f0b149c7b8c32362dccb44c3b49a85441429ab5e49cc2a9a16c588ad15165428c9896e142928438b12a423c3dd251a432c5d14d304db08b4ac1169a8cb25e6543d8c327e8d85685396e7788b8db29415210e6dae65b44593d0a9262d58c2b12256c785bb2a2eeb286db0244c930a916e18a43a761262e66d8b71b42843a8ed1761ec658929ee6389385aa6a29c3f89325e33c588b718a1b677895a2e2ec4d4cb4e4d7))
(br 137
(br 119
(k 8 34 0x59d5d0ad224c4844afe0755d326508ae8a654c11250ad21941eea29360cea081a5256745755b29e564988a2ada1595cc518db11249413b5c4ac8691ee62573166a2a720ad5154309ca766889c9262724289cb0a27253ca189b0b6615550931a652d3d13b1865ec8b8ab1263ac6b8b7146978498d31824f49c98533a214aa8d15346051b24e0c73dc5b8c523636c4997a15d0b72954b3021a62ac6d8b317a24d452625643042a5455b42b5550c11d23285b9a20db21d3d0b727459d2f12f46c93a3e14a5c40955d0548c31a6979435e4aa8aa8d24f4554e912f0f7554a68e95143156d049a5e3a55915346c2747b8c517a186498ea29a2b5231591ee9c86b92736d2d)
(k 9 30 0x215453b4589270ad4b4c08ab0a551c534d111e2d4284c324625a5d8528eb5951711f2a45188f97332e344c78ed136284939e64ec65959117186978618d312f47cbd12614a6d82729698145ca589f0ae51c3f8930b51165e85e95213e5993b13732c1174b4bb2a62ccad89f296b187594617a4b45988f1964ecd30832765ccc088b0574b46589b2c62f4db12746c2ec6d8d347cb70d317617ca393b09b4bc75a661a2176a78890d2554c091f0a517626cc79732724b44b46d162304514bd0b68b8a304d9632dd231231cc2964cd5f24c1452ecbd10650d4704da2e51c528a934c5753b0b50bb3a48d96d0bb50d530d30b53449c88f11628c608731363f84d85e9764ccab05aa8e2dc9d9961a228a49cbd1f4f7050a4e2e62843fa2e22e2ecc295a5744993b27a6b8c9830d25127304559232242257f1461461fc4f852a3e5b83692726c4e43f8ab1ae6585b869a3e3a8609521365d844a5a0cb58c595271821a2968452ba0a5284c29591b64d87f1a6a682ec699991b649c659631164b49d8d11369cada28a5e80e64b4ad156284891762f4e9051c9f3062dc5287f2243884f91f10a564599d22f41429c8a524616e574c297b53465851d4d59c5753b2a6a78a909b0fe9284f94f16e2a621c42a3e49c530aea8e9e98a0891176054f2de30c918752a661cce8bd2761164ecb79633146092d50c0d21fc4d847ada9c97b1d209f0fe2f54525a3a52313b5649b896945296a68a91712c6a18a29435fc2ac5483fa86a98a7a6611a45cc093130a4f4558bd2aa5349297f2a61a6294b715250d473dcc7))
(k 9 33 0x13e7b8ad1a22145d94726a47c294538d134a684e398335698ac652c979712aa51c2c8ad2562ec15aae92f30a3451f11f1b67982ed2f4b54504fcf32d49689695a3144f97314d34c3ccc11471f43ccab1de28663856966938b2823e51ca529e2cca594d31c368730fa554458b51764bcc88c151496a721364c426d2f2f416e36d2717a33c698439ee25a9c91f2e2594ae94b3021cc529d214529249c5692b25a6d8699de1b63bc4b93a27c214959772e6574a4a5e142988a197a0c72845e9312924ace90449a64bc4d92314a2ccc50a113211e6387f0e22ac688ad1822d45b89e26a48ca599f2ce634b489d16a2943f94533c21cbb30c1cc5384318a18c558831862dc4fc22c50ca70ba1042d92b2d22b44794214e2a49c95d2da49498965089524a792b15a3b43d86731c9686185d304558b736c5d86da5e6b867cd70539ae2ac678b31ee34ca125a6344b4a50d7134524bd2d247cb113914d25a5548f95b2c452c652565244282dcd313a2c43e88f14a2d4558d718a2ec61a5e25e5e85fd4725a2f4478b316e2baa589b0b75544584f94b5c4c992f08916247cdea72272959d219321cd13ac16e116528cb0b730c2dcd10ad3dd2730214a49c498b498628c8f847cb73dc65a6224e45c7b8619a25c4ae92f2a64acc0b1a16a26c6199e1363dd330b714a7785a8ef0c51473dc588ab186304a10b163467ccb0678509522dc9396a104c69812629e92f0cb0a91fc9591704a0dcb28bb2661b458ad22923bcb985d32a1f47696526a3cc6186d14a4bca307794630c5d8f7196146978cf4b4d70968549626b86ba2e24c1d4d32be17a748cb1862dc2dc60cd71865189e8832cc45c74a560d73bc658bd4bc45cd113f47ceb46cac93b))))
(br 146
(br 139
(k 9 32 0x36c51d1320649c9d8638b72a43e86933a899831662d44e88996259c4c88fa6a4ec4d853986b88438a39da44d4b0690a951c3b8550fa47c9d9271862287684fa2658c5d8ef26a5dc3b4d709fa268f9671474ac939436641524896733225c5387d14a52c6b9430d72dc6193524ead83121529fa3e4b4b29272c689961058b12ad9575043065b8570892ec3a89d2ae182b28769621dac68a70b11dc2856f0db4ed6909a8a15a44c8a728a4ec6b9411565c44b55b16a30d2f12d18947cab93b1361d476a621731ae46c8794725a284ab96230c8f945332678a0850a26584a197d2464d48198a02049109131c31d952a452852932898898aa3123e9770b749c16a4da6255c225453dc51c6793b09149c6389f9d60b149d6514730c26c51d2736c1da93a5e1d64ec9392318e304618b5122a281dc9a9270fe5896116631c7594556c122939ee18913a514969363b4938f31ae51c3a8eb0bb244ada6213541d1f52428e4ec912ae524296a3a8a16e938db0b718a2451f10326c28a43834d6747c4d8a717649c2e9d618e18c3b88b1661144c8db08929c5a86db424d4488228a121c2249396223ea08449da08aa594a08947c44c938d7312588b89da52c59937292b78c4a6208903a264a508958cc795f34a6244793112211244c988772b427c9698910e538529b618a558ef09b1761fcb70912c493831c7d09b2ec3998218e9a9ee28a244588d72626782ec9a8b50695741164496249c9894a2ba9b9491a1164368c1595390d30c71522dc2c4b544c3149d13914a2dc4798516a7588f94e09c956759132823cc3acd31223b8699362262944b4b728e2ac87889a726144b97714e1dc5a9ee0f7505270a3ae6a48b30a38d31366287323644c4c95b25a4ec50862b2e31c328b530c28293a561222ca34c4b87f30ccf0699654ed690f707712d2dd7319e2cc6189b4c4e9)
(br 129
(k 9 29 0x13e2d45487311a50c6089a95649c629d6294518ef4bc638979672b6294c30c31761869e95b23e31d0f0bb1d24cc7794118ea98528eb4ec678878a536c544558c326c4ed81021d075a4d0965312664cf98b2a6294b89511612ae574aa953342594c48a51355a4b89515dcbc9392823acca9ae1491025c461a5e47cd094125a5844595b2a24e4c4a8a1ae47cad8bb32a5148394158c2c65245d1322a4c48e923e14a9d8db16228c2729d9ee276162a4858b0214a548611492744e4690ea1624e49913d30c1525ab12514294548fe27e5d8b18bb18a59c9c93b13e30ccf35c2ee7b9071121fc5d8cf14654c8f92f1d2cc86189f13b31ceb48c5dca58830f630c599951d228ccf9530be5fcb39371362c67793d2be2ac3f92723e8d85d89e9de47c6ba2615a27c524c31822cc3d883956176a994b1464e43ad2314a0a547cdb08746c3142ed2f17130d0f0a30a94bc4f5274d434cb10db25e9d855d0f44c32c6d8d30c5294898bb3dc21c549352a258c9e8c51562727b85d33ced)
(k 9 34 0x22433caf87723e9a89b13554c1526b94b3cc2561dc8fa6a224f71d20d74d4b70d71de9889396616e6184392b1de758778b115a34cc48a31361da618589122d43bcc51761891762d49f25e8f8615271de4ecad86da3e54c628bb2dc23e6d84da7e4ccad9853a447c779661767ba261d61da2dc619812ca26647cb285327a50877a7622ca98cb14730e55c27d330d32dc3a9b61deb49312c62ec798548db16e3cc7785493a314d709f3dd130cf2cca4af226a2cc778cf1da0f344ca493d1d63b46795f47d3908727e638244cb05d99e2ee6d95325e5446186b8fa4acb988907d2be938b4a629a9950938694d4604d71b64389a86dad25286daf2182a2852a723a44fc6d85493d4d4b78e955c5451f0cb25e25eab9d61b62dc548bb146898508c124e22c628a71d635c27ccf0509529a8991734ac5d9511664e4639da1665c42ccc30c332ca99131272266d9e68783153f664a195f2ca4ecab9ad2ba8987d3120c4528c288a284349312a20aea76624b284c9565ec3f8bb30a3cd1330618e9e889a6254d392922362e898941292748a09393124ec2aca11962a27489930a54c9b94914e33c8b0ef2925889f8f70d22848f93b31a574a894919e2926b8f3204525350ab0c6132639432f64dc5387b16e54c44cef0f7284ae86923e14e9887ba924d451ccf31a3cca911318e2ecb30ef4bc3b4a09b64ad230d70a496a32c538c518643c5d8b727c35d830f758c3484f94a18a2ed3d0f318634c5b86ba7a938978c123e23e5d8d318a4f45b8693ac16a33c9f1963045b8d352c2921329a8ed3dcb484d523224a998e0d7524488692f249c2dc892c416e9d9490f310e2dc9da6a1cc5057912f26c19ea989da46294c489196219e4f8919ee196a5855b322dc438419532ae1814d53360c938918b719eb181ccc52961fc459e66b84395325e34ceb2a507)))
(br 152
(br 137
(k 8 26 0x15f17a22c5994b10a5bc4793f26e45c2f49f25a3cc509270cc5b88f27e2f4a995915616e2ec5f0b316e5089f91715c268ad0c227215a8b98e4f51f0a3a7e8787590f22e31c7989f24e16e8f8ea28e25e5b92617631cd71392b25045e89c926534b089b25a77828c9d4ec31c55cae9432a63bd391173a448d5f11750456463a8e13922e63a76272698b2a7e27445c4d8d32a449c575394f43bcd71967b83bc6990f29a4ec9d24645c48cc736c4bc348f722e2b46b9da1a613e769472f23bc748bd18e4e533)
(k 9 34 0x58c9b84ba6a2dc9f9271de27a29253cf714630cd70c7ab6b48b9afe1d2958ad15f5542a46b89e95d16667af21ae3a8b495f336256b78d324e34449d3d0d33bc568afaaa31e5b8658659ee57cad8a717333ca4b322563bda115f1aebca5e0423a4aa8b70e94bcbc9690ea2b49e8eb544344c48b34e4524176a48cb16a4d4f753430c9e8b30912f45f4930ea19ea886d157274519273cc3a45b8f727a0cf48cd116655495a6626a0d29c9791a27689783aad25549a8b49760e4408349da4b44bc35ced12b2ec48947524a0831ca1684166a493a1da5cd990d714ec48b48528511022445a9da1820d2538b3524a08a3b426d8b08bb36a294294cf136244cc95206199e3ad650fa46c9394f25626c4885b88d99e4e94d3a425ac48ed139284cc8508c21a23a89ca4e4ec3e8255392445a8590b712d31c489270fa748ab93a1422c62c6768bb31e55c488408ea4ac9694d09116a4e936142ad85949b14e5ccada4e142a3a927ba2e1761991764884d312176bc8f346c0f4490ab1849c82551b1a2b2816a8b9ad28e59460a727689c8ea14a9d88b84aa4624c9a9552765e47685d17652c9e8a33ac20c8d96e16e9395147cac89785a8d29f8a70bb3045988b2c66046ba7a0d2ad83ad3d46c4bc34a762564ec9d09d8d2a589592f68425e4fc6951c276348f312451ca30a136c3cd3312f3dc12279a3e5441d6aeaf21355954504899e0cb2d41ae499792ec688c11464ec4fa5e56c3d89a96e15f4bcdb0cf2f49989aa3e25e758978eb51c29d270ac92718e36d6523e528f32a42443ad3525649c528bd1e628833c5dad28b86d8594a91ae7b8752a25e479b1213d1647b97953436c57ca89a22cc639a12565b48f8a2a8e2ca51517050abaa6824b1228aa19270db3bd3907794a32c4987d27a2ec3089e9b622e798c4a3e2f4a88eb3a50f))
(br 137
(k 9 31 0xbb48c3dced0d74bc3dcef0ed3cc15276a2e1da5749d9452f20f72a4a194f1de2dd2329a2f474b1227e4bc768c51de55c9b85ba6650c2954d0ed6046445515523ea296d05553d4bc67d65312694ca94b2866ccb184bcb71ae22c59a8a0914bc5912f1547b96d5e43bc818d31ee1a48b8ad4ec132448a531c27a6b86ba2e79ae22ea31cb28b7087594a1ae236c2a4ab18e6047b8c197115635ced0d753435d1b12330d79123104ec87b8549da674568c36245e8594a545c4bdb50ea2f248c8f9322c21ae7b98113f56c4bced171344a78ad4ec45c6b9e612f22e2b47995249cda8996543cc6f52f2ae9e8624a926647cbf8f32365856d053cb19da3bc63af24cc7b8f32da6d43a93d0822484f98925e186778b120654c7991715a574550f722e31a4bd1f1175fcb18f33a54115727a17a40c75a5e554699270a924620c699de18e6198312f4ec4c8979da1da6d85b9622a6534659ee3cd5902acc70c522c478852942a831ca50f6304688a331249d1f126564778688ef18e50c4d8b124456cc316554c2ec8f8ae98a2243a94313f4ec5895314d2da8b85dac21364c8b348c16d69d594f447c518d128626cf30a536d39)
(br 139
(k 8 25 0x10e768639b66b8b294149c49ce907499e61874a8e1893b4a38951762c4eb1472ee30c1da4496133a644c18b76245d88f2de58c9d87699e3dc97ae22ca9b8748eb1625c55b314758d11821d65986b9762aa638ada9620e5386bb1e55c314a399f4fc2a48f18326c60d450ed0d72c56f1de1a6978a398618e2cc4d96f1867486b8459521cc778d31363b4ab8c728a3a4cf0a736c34c959473dd4918929214a9a875b026d4625550eb5b4388e91493145b8a92c68f85282c4ed18eb7868b1a6d4de9892825c4b087597648c9a831c9559417634d9147c35c8f9b63a4a38b28c50c71a68f96f24636d6d06796247c6189b09a1d4448ed142a4824e4f98a2ac478ef15a29c688b70e62ec4d9ee30539)
(k 9 30 0x2a4ef19cc748c47d352565585491e18e5e8ad0893043ad2f12f27449cb108f4cc31ca89761de49863aa613e37611e5098e5fcb096709f4bd4516634c2ea4392333c0c5294c73122c49f87719e9d876a6e13e0ba4d4cf30c3bc9b08f23e2b4978bb17a26c658cf3dca180da314cf26a27c8192f16e55cc308954430d3b23e1242c84d8c32646988713b53c34c55959195544638c53ac2649d9471626d4ce95513a3b45693d1d2664a495224679825e61b0632c27d5b2de0d34bca70d33dc918b7076a7613e918ad31c8fa4e2b21d2a293b1da52c31cf72fe524aa8b110e1da7593f1e6bca0e20628a05f2c4534f713364d492ca20e5953d0a1b2626c5685889230c628c118e4d477a822923a8448f75443dcca94619e9c8b70890a9312a09390b11a53b1610a13dc9c8c32a24c8a78524cf186304628b72f63ad412a61ee638a4a6a29aa88ef0ef584534a32724fd6719526a97a4613549cf32e26b89e849ca7ba2624554ef2a65b48f8b699e5bd491126f46649916e132a88b692f2829c853d3928e54c5b8cf2a22a4ed0eb1663bc6799d2462a4a514f1414d47595525e1a57716d3126547591f2de54c9c8ed5c432e779032e2264b294d0aa6b4aa8931022cc5287596e3b468af214f5b4ca9d20ef2066b8ad1765fcaa8e92de5c46653523ec086785d4cf2662dc4c8a4af2132b3877a7260c748a548c35ced2de47d630b125e24c568d115653c698c11762cc8f9e62c621c598b730d1b1230d72c4a288714a344978589ee34c5e8c328624cdb)))))))))
(br 129
(br 128
(br 142
(br 140
(k 8 28 0x16328ca19452a21cc20d5732a29ed7843b162865299e49c264518691822145689516225c3f89f95e598579e60af33c2e88515a22c798ab24615e9399634c4d9131b624e5f89a8c76742cc6393e17e3cd6b14727a664c58892e24d4c313b085515790bf4cc52c5f8a51352c4b68490ea5f4b485fa4e59ca69471b644c4d93345c54432d3f32631ca38ac8c75145456d0c71842653505faa228c4f96715ebc83d89926a0e89a8b345c2e21ec9592724651c428a364cb51591632bc3e8ea18e99a3e16a6849d94516264cab8751575f4b389d93d17522d711476145c4a2a665e45149d933584615270a55a41654d0a5544d7)
(br 76
(k 9 26 0x1121f43b422d353aa1f42d8c65f45994322c605670fa2942d8911ae12aaa9850b55f47107149c1165ec3334c57c75072143584c09872ee5fc30d4b2aa4bcb88a18ab2565ac569271a69f82f52759c99b3a2e22aa2cc6048b0ca52d35072116699411a246c2cca19550ca5ecbd17159c06899a4e5f5bd045d4122d8d05e88f8c2c69470c34cc568975446742d58169412a3a82b8a24f42283a8b26082544518f02921c528830ccb89a509507434c67ac617b34cb306b88a3a88b2141445e81e92622c768750ca4d80fc24c712fc509550fa07f54447caa96749caf8579da122218a109122c49d2332c51c1fccb31c16a388ed2cc21c4bcbf0ca56c4bc7d26631c5198b1666189f91f1415d4a788f87e53449d6b12651c918c334c2d6699230d347c1f471033244830d3186294498bf44c17a6786998e1c452869966a187b8bf0ee17ea289712730c4993324620c9f9131a662ca18c718c4bc7b8599864dab205f8b547d3f22617e9984994212a5288f9da18ea187b8bf4ec06a3fb4a0fe6888f933142504439432763022bc951c411f1dc7f4bc23e9f92f0f64cc328ad29a50ca293b2a2344390af1ee2a25f8a1a5e30c50cc71aece8978c71ae3dc9b5e44d4699671554ec308a10d32cc6194718e1a6a183569aa3e50c8d95f1866581fc872be4eca889535c2aa9a9432ce564a595118c26a63a462768985a8c712215ea195114a44c61a560d72d4488d328626a528d112a32e6388b9431fc2fc3933c4ec8f9236544d4a313f26c2bc2f4bf14a28c448770650ee4286913528431a23ac22aa4d8229ae19e59833ccb50c2949549d89)
(k 9 27 0x24e4d41425a8bd07f2443287532c49cc70659428f86593534c34d130d30834d4930a128c59cbc87d23e3b85092126628c638c32cc1672448987f18e2cc518b52f46d0751a6b88214909da28c498db0ee31c5eb0a19e51c244ed26631c950bf11649c7b93331a30cc10579da31ca08951224cc15e639352d45ccb350c4fc978cb14731cb693b0c74ac31d3d0cb33c2cc9397e0af57c3b4cf22eb389d84aa7a6b85f9174cc53cb597d26624c768912ceb0853d2723e24463855c9f85ea42a78c73dc31c8f9434cc5984597e2ce0ea658c71762cced0ed0af34cb686d18e2ac938bf1662f4cf56432c598d725614a938bb1da4cc611a45695109a98e23e4989b16d26a26aa89670d70c35445b18949c5a83b45b24c45d1f63c6244d88b1563b4608cb1862d47115a2a249cafa5e0e2a184a9351562c4569672a22463b49b28636826aa196123e5a46195f17e50589141544898b48fe49c47ccb1360c316a5058912a2c4518c727a26cd70952b42552f21c32c31c6794216a7b91f18644c4d92f17eb1825e4d92b5c47d06198ea68938b244810a4cc61ab21165a8c71645184112716a50c6987730a2b24a8b1a6a24ec98bf23645c9787723e2cb42584910c226cb885184a95626d890a314450c35d352942557d08916a624288611223a84487254456849d5912a34c9a97d16a35c4d8512c25444d5893045c4b12f2cc849c5e9210a25c4cf22e31c3b8bf15a254528970c72262fcc0b1217a24e448750722b4598331fc1fd7d2761242955114326cd1)))
(br 154
(br 107
(k 9 31 0x8d31231c5a887922142348631964c8a59864dd810c35b42355701ed7326523018c896642918917ea08304db22c246a794321e246adafa29e50cc895b2ae9d93d10f1161ee4c8de8d21f49e9755842942646188b276c4aa20a5264b69510e40aac091f12429454456cc316a2cc659612dac493d0922c434a4e30216652a661225949e975164284588410d218e8b83198222e48832c3d96a2f8b6a8228261852cb54ec17eb686320e9385a92722c3dc5fd1724e9995152441c9b861a2ea28b18ae966114a683ea822a22455b10e29e32cf70af18431ca515d4ec224438992d447ca08b621e61891a66246574619332ec4583197e2ca2fc2fd3b116116baa2e0c22649d9512ba4cc448a314251c4988715147c4f84599630c608bf97e6d857d631eea2853c7f0aa0faa494511643ca195126651c4495b1862fd4b4e42d422caf28a908908bb0712d441ca7ada4fcb08992e2246a084aaba2425f81fc5785f2fa58c9d96a1165f8c716d18458895166235170b324299891aa21162654509914a1422ec5189f2d42388d1622fd1f3a40bb2244b8b527a28c5f29e1a42fc2248b27431c5a95729628c9e94f26416a5f8932c62bcd897b05d5c49e8990a528c348388fa27e6d8c4a429d89d85291614a28a8a0c22757d13f112514cc8db0db6fd330871241f44e8993046282243ea7645c4ec9d16624c998be9322eaa296216625c418db1961ec6184491628c33c991571864e89fa8a29e8f9630a524c24c6da663141f4c143d19)
(br 97
(k 8 18 0x2fc21b06b1933149142a285fa4e22e5849c94928aad85f8599421c52105fa4eac82cc9b95e2985992731c45d47059a469e85f99e16625e49c3dab217c9c93b1764dd0f02f8adb2e55cbfab224e4c8aca7a1dc5f88928a3a4a49962a24dccb98b27656c9996d28a51c93850a7a21c5fa561573a4998a10bf5449798b12f2ea21c675572a21a474ab21d25d4c52ba6045245d4b512234cc08bb51462417e4eab290874a2e83856cb30614dc51857a0e314958cb11251d19)
(k 9 29 0xa2b3e45c890fa554da97318a564519210a297634a724dc4e46297e48c4b8a185aa3e2fc998a311627462a321222325d94117e838284b52aac499902d51f3dc5f84cd453cce90338db5143a4aa94f2fc45923264514232a2a2e47ca09332cc2868b8b327e26e5197f20e5444649e9550ee4dc5fa1e4ac2fcaa94313212e8f90703f2c69192f15552c4845094927e6649790f0ee624b091735e294b18bf15452d2b17b21ea885251f51c2445a8c10830f443cb111f5d458c3f13263ca68cb0a50a15d4a3a4223e95a7216221e8f8990c732c5f9392da3042c4c52968ca9e11f2722c4b88690cf4654f16352445d890b53045cc9933a13953d5505cd1f2be544a58d32760c6878ed132a792f29248c41c6da2e2b29e94210645caf8d31222546d8991ee2be8f90729631c4850f14b4bca4a8618e4e49ea5622e598bf5ac4e44e49907d0b28b848a924ad411211bd2c23e86da2e37a5849128209116a8f8b3146b695125618eac9d257932254518b127a54c9789d27622c5592324219610e5aa0e11f32cbf072314154590f31a42424391f26e48c628bf3dc6082a8a5182638ac9a618e294839d21561965e8c516a28c22c5199e23e5f8839d252432d552fa3129d80dd0748c32c7709d2c64dc4389728a34c6314513e2fd0f14a0a12acc724428a6789098e5247993b2b634c17c911163dc87a8e1661dc45a2e13911f18eac92f246484df97d2da244a893b04c2cd0f0690972649d88b2940f5b516b116624528912aa26432d0f51c43ca393a17e2aa3887e1da5045a94927e1c44e4598d317e2c8c715425cb584d0a11622a83f28e4fc491071e6484979d219e8b95e9395d)))
(br 140
(k 8 20 0x4dc6849d15e3482d162594344411372cc182ca82e8aa5f527147186ac93948c898870a391e33c4c96505a8aa684d70bab2a4cc690692fc6542d0b3564f30274d7154d696509d1a4ac91354c1e69da8647c9397d2d651c49c9745c484711171a67989d8975e42554f09511336c528610955acbcaca2263cd3314930c294618c73441863889d9761664cab22b21c4308852ca2242fcd11264fcb5514c48798224b51326bae222e15a294688a34e445d3f1710c345d3b1172924fd9506ba468d95b12333c45d430b69b69e83099513a27a6d8c310a345210d11a14854508395e31d590a194553c658a316645c314d72f216453c711821846889c98636cf312312130c344f324c30c48ccf27e26c899434ad4d)
(br 144
(k 9 27 0x2bc6937a6541495d0298d2274d713d44c524ed16a30c3082569d8a19ae53c898619434f41a69db122f41eca51a4a10b131430d270c715e2ed4914a1745e85118a194309916543688516a6843908d584284ca9272fa5c45a851554208285271ae1454506b94315d4ec4ed130e229a528a4a9e18e768d23145252737a176a28591a55c4b09d91f42c5790c30af0fa5886790714d4bc9b91f1ee2cc6394215e6d8bd0ed49c2bcf32662542462766994329e508b157451c2fd3b44c4cc284c325eaa8a28c313644c9d92729430c29ea695d5242c933226294aa87215e30cb55641e649d5966450c938393826c4b09912f244c4d99914a5a4c49a228a28a1a48993b18a28c5f4d32c430d89012292768d111312431d2705216430a49cb122630cb0ab20d21994bca183f56428a348c2314d0aaa4f53903114a4f41c54d12f51404859082124308a293b0af34ca68798c74e49581fcc34bc1368b92f53c2745da6628e9e8d20c8942ca8a529e5142c8b50e41763f9431362542c8a316a184698ad144342ca88b16a5149ea4e14a6286d917186c4834c4f4a1654529bd16a4bc4f94f48ce9)
(br 156
(k 9 28 0x23e7693d1555642b255458a828f9da5b49ea4e4cc49c768bb43c33d4311b34c53c8f8c72ca4cc879b625ea985291f2b243c771062cc49c8da762829582f52f534ae8ba9431a658c93a8a25e5549b8c712f1745291f163514a095d1ee624a18d344c17e31d272ba514a696d2ee57ca192b2b64fc498db26634c7b9362366b88f8534c295d5b46d89313226ca18a516a504af95335c5548f8a513e54d2719351414a8f9274bc35c62a7628a5352b1454ccac9e62ca56410ab68d1ab23429b8244d75f433cd31373a4136acb7a9e8939592cc56d890a89aea0861861a924dd4d15d2c66b4cb8d114d30cac8af1f42c44dc255272443e94d2ba43c418b33b427e1229b957574878f71a64bc579272b2bb8578d74ec30c97a5618626ca514147d2301b6898d729e226c897d2920ee4d86b99e12c52ba2344910fa5a4b09850a3a264dcb998b2ee30cb090f29e1a4598a39ae2babe8be8fa4cc4298d6f45797524e28204edc12554107f3444d94a2c6b58a10d314abe85943b95e284938d214a628b58a51f424e349da1daae893b12aa84795d19e35ca49891133445998511330d4d074491b12584b48a50a55f4911a2342c29751da49c550890af1da5746b9222844d8c311b1ae6d88fa262ca528528bd50450476a8e2827486d8ed24e33cb1155236be88fa46246a6863a66b68704ad0a53445a95d1162c66b94718a286b58d327617b614b289b2d625527034937704aa87d08a2cc509912fa2e8ba8d330c344ed0a11625ad4951517)
(br 158
(k 9 25 0x5b4a18b495928620e76830d5928e50d2f08934459a4e1e62a28d96d3a44bc9314712b276978cb1995844bd5126e2b2348892da3a4ae94f43c27431c65a1e998978bb1662fc9b8c70f64cc95874abe2ac2594d2a624c9b13b6042c687a8a18627e8d8f71366d8345270bdab20d2b48a3a860d2658891692eaa2a5e2da6051b12734c958ac96d28e4cc83a762cc7ba2611a276798a3a4e6649994529a44c4990f35c1664ad1b2d6344769531952fa978931b64dc655511376044ed5f05d5143b5330c15644bd7b1a6a48b193b29e23c99824499083ab25058d0916c4ba87b1e64dd2712720e2c4a09a132258487ada09158c524348cb49cd090f322e08479862c4579735245195b0cf53c958831b643daf0ba8992bcc730229230c2c46d932698ac8c32cc28461aa20551225b5270d116653d5926c2b229eba8d116a578592ba248678aca4e2b4638bb3dc26453c678d22c4a69a1322292a095135c24e32c5d981186162594ca89fa666ba9243c35c568c331c30c9390f29e4bc18991342544a69424486b8b095149c30c5aa9218eac830cc74bc2a29388a1ae7b85ea764fc5450f3a523)
(k 9 30 0xcb5648f94f2f624ca2aaa2aa8991b2da1546988d15936ca695d03fab22348b94d3cc59069999524899455e45252315a6245886114a2b225e47d272c61b6898899264ac918919ae20e9d88f94a28e36c9b9231622549da2e12f2bc639572f634c998c31ae4ec59af20fa50ca88d72ba2c48b83ea76a688397911a24e97a8a4c809544cbd95756427457a4e33c244c709d2cc234bb12f3325a8acaf22c9451461444d8ad0c22949191b3122c4ed03b4d1164a68ad1622f4528710955156908da762921369195135cde8a39335a435d4f0c33b4a2891a5e4ac36c31d2f1da89859d6d2361f4de9951225a4798f725e35c4a9172262ceb2a4e2866259914924e51c4789f18e514a788d9ae44c7693322eaa8c48b69da664a88a8aaa44d1f058a9a31c9389d20e3b49191f30a6645a94a0d1624992241b630cb59331131fca888d8db3cc4daba2bc45d4d0db5f44992b1134bc2e8a7a4616a2fc9193b294555652b212a26d4516d14a48c0e58549ce9)))))))
(br 144
(br 116
(k 9 31 0xb5136ca80d21caba0fa2d4598bb1de3ad952324e84f4b5081274a08c32141a645c574c72822f59525412e5aa6a0812548d05a8bd0c21262092f2265059529e4d44a8fe0ae8c2ce94329659c8795f2464eca39ad2fa464c292531a388ba89a2b413a24d951de2acb88d318e32c409891861349a9420bf14231cb18f709d35c89a4a51c6192310a5d44a8b55e40932748986d0f65044587d11aca8810a12f4598c30ca9425a84d1251c41c53515a2a8a91270d228c558af12a3bcaf28651cad88d2325c4779272d24e4429750ae97e9991f1f41762686e13a128ad06b88f9b62ec228ef13e4e8852725a80715747d644899692725e4aa9412324983dcbf24e47c8994734c16aaa9522844ccb30bb22c232269864d4a504d9762cc578ab10a2340c8a9016c4d93e2ec958730f620c810ba144ea85d4814d4498ab17548c45c9a89ab42614919793aa389392942cc558c2104c50bb1ee1767594f11a0bf4cc9d8698af3dc7794f22632c9d05d8f7275230cb2262c65f86ba9e3ac638bb47c53c9d8eb0873dc53d3307996a2ecaf0d7494105410bb30c8fa7a08263447d173422d49e85d9165482ea2049d15a124549555045053d1552945095d5e427c1ecd31ee50c9989b09b20c7598ac082465d90209189a5d94a214624b512a2a443c9e9b62c63dcba8d353420e5d8c71962fc9689515a30c549274bc35ca1052ae2284348250c249cc48db2ea4f4968eb2268f83e8c30f622c3894d17e2cc5586127a56cc50a54d545)
(br 84
(br 172
(k 7 19 0x23a579dea397927623c4e99e0bb344f30bb11d33cb10cf1361c891867a3a3bc9b9ee1163dcdb14725a9787995b28a44c778d318e2f48e84d55451c5e4f711322cb50d11e68f89589b0fe49cb198a0b322c56caf4d4344898af27618e9397d113534878eb08f95e9a82952b23e4b8a092b4744accf3b424e7b8a50b12268e93b1d64d533)
(k 9 40 0xa49da35c50cda9852b66945690f2c251c2ec458772fe96834a76a79ad32a5f4e48ef26e4641a5712bc1a422c9d2ae6b86252513b1a4498ef2be464a99472464dc998bd3ac46476aea1d61da3485ac08768720f708145ca391f26e4cd8144c29e4bc958eb1ae2f49995b1965d58d5a4625a104d8f319635c9584e9d6a491312a5c4b10b517a31c59a4e04f91648cc284508b6449788d10a31ca08f716a08276871042a68c498d21e4b4d10db1da465751475a49991f29431a0f745c7689f1e6928d723e3aca982d102c08a50722c4919a12e24dc9794730a5d4b4b7a23208f89a254b10e252829142584014ed0af1da0e45e8b5104108578b2232e49411755a493a6a0a385b23e274399232d22549985d4643894a14a929612926283484f93a53c3152f26a44d55046a923b409553c929954644d86ba6643c7695525634876a4e0d2899d918d5a468a7a27617644c6ba5a2aa79af21da18a36d9f22e31c634d117a19e3444d93713e45c8c8c520e254588629de36c6593d0ed44c134408b10c64f4ba8591261b44a92b35c430fe18e4ec33c312b191910ca505a8866b87691a1ae26d3d0fe1da33c688bd06b96a16a3b4aa91718a5291310c3fb9e0134c725a528929ae2c4398bd0da44c87ac6deb920cf4b4658db1ae73cdb8959131ae51c1e88531c87b5625aa49271d60ed2cc4991318a4f46d8629d632c25667976524294ef0ef26c4d4679ae0ed6246254750456cbd22c18e7689518a1dc56876a8e14c8991717926c48d3d1172b6a49a6a282ecd725a34c2cc658bb2bc35d891891967b84d98e27c9782bd3d3bc3dc77a660ef5e4d10438439ae9e8b12c6142388590da2f2398a509e9ee458599da1a4b50624cf1eec68a51020e4768b51624cc4f92f2aa958bf96945d1d))
(br 140
(k 9 31 0xbf11351c274cf10a25496825a4a28a9e8db1254cc8f82c83e98635c1094517a9a81fcd70e648c8b8852b649c4f59525cac97d24a5246992d2462cca293533cc684d0631764e825d4723e2747d027a2e6289a8d72464988ba263ac36c9b1450fa4a827535292136ac8bd4cc4d4ba94929a33c5e99512a4f49691b28c4f4ad20428a0fa5a9761d42a8cf18a274998af18427651cb39435e44594f23e4cc6d9850fe5f49296922e5341288526a07a4e9710bf1a44982495a2fa5d4ca99930a024b886914547c2e8b508b5e46d8bca4611e1c862ad227442933126309392941066b8bb2a626ca18b31d648c3689d0b529496835d3b24626c3692d29e6d86f4f349428e5289b1663ad5b0813146140ca529690aa55c6994931a24e3a8bd18a2cca289b15aa68b8a4a65cc197545c35cca9372e25f48797520e3ac2ecf32f22fc778fa2ce246a796b25aac8a28a2a2e8f8274af30a5d4be98328a052872678ef23e32d5b0ba96a45cd707d0a45f4879d614a9293d4d44b43cd594ccb10bb0715640b267a9a23e25442875624968a2a4a4ccd1)
(br 156
(k 8 31 0x588650da2488d10a0798c248c8b84112ac48852849782c4a11a233d1d0678c22c49305286517a0e4d68924745a88d2ec1eea2a3e5544754d0950ba9a8288b1744184ae94d16a4d456852a4a7045e88d10a55420a8211d2c53d1430723a84a875684779627b9231265eca18929764dc4291f5e45a53529a524469c12aa6442096104d344e885a8ea3e84754116430c929175c4344529a12264f53312509295e2cccf23e3ac51cb50b3104284751362f4aa869b222fc4283e98e1645d843a9209196a5086115624c4789524a3ccae8bb1de21446a7a27a61933342348164a131414a928528fa6449e91d0ea2144689516a584ed03a8ef0690ea5a9421ee5e89b1461b44a8ad0fa4cc8f8493a22ec769413424d46285212b12b584a19370f7554c188ea2628e8f86395d4cca13423b559)
(br 104
(k 6 26 0xaf096ab28f8930bf1062d46389723e24cbc9430fe44c8ea6609d1c41c91d2ec2861fc6788d30a3cc5fab27b8ce93a1f44788b2f221496ab2064169450aa2b4468713024744a9da5a4c48a51364f430851)
(br 172
(k 9 29 0x116ae8c52d653c204bb0751f43dd2f1b60cb284419da1d649d1f2aa1d699889853c7525644c768852865a92d1a64d4899432663bc3cd550af4d4679071412aa5f8d32f238861aba15e9693a16aa288980a29a4b4919350e64ec9994523e266409137642082567b8b327c678934743bc7b92d23a5186284111e28c5d9d608b1da0c8af1465544e8050824746783ea664a817ceb15e214208a30ea2742a8c32342742ccc512aa48698bb1d64b4a489d186134518af1ee4387686593510227cf725e1dcae87513a23c7583b4af30c498b321e26a3dcef0cb1a68f83b4af23a23c9a99e15e63867a6618aaa87788b13a518ab8c31261b63a84ea5650c3d96a508b25841ee28e5891631c5f84126619e6191f0b213a2c422ccf0821d42c89318e30c5f8a668443c7b8c717e47c679da1d6ae832caf13644c208ab16630c638bf19e47450c7b91f4ac30c591611747782107e214b509d2045d8a289b8f313341d5512616a679872ba1e64748b04ea66618aeb9a14f33c939da2aa898aa9de1ee49c4e91314232c3cd071d616a6188d13543c3b4c709d33c16a4e8bb25a30caf12b22619e5d9071561284e8af19e5985a93307533c87935166234ef09d1133dc4784eafe13c778a118e2cc274770aa33c468451da2683a8850bf2d45993512a5eac22aa25ea79132ba8f8e228e50cae92d25626c798968ef4cc4ecf728a1d6284ed23e1e651d2705a8bb4bd5552469)
(k 9 27 0x618a1154a188d1a6634288bb0fa3ac518950bf314438ab15a09b1ae588eb19e2ec8b96234c3e8bf27a2ac2b46d32a33c62a8a24e35c7588b27a4cca392a1ae6384a8b230c518a290a18a46812e34c6296b514052ba6b4a693d0b21a64a87b11a5543e9421951554112429a5895e0a28923b45693d1260f4438d7312534518248ea4085509e9425a82aa821421c8af0641d4a29230b45144109b892abe5f49e9624d85893750c26d2f0b15146053b057a9e514d309e8bf20e134a7876a4a32a95962555270af1d635cef0d730c3b48511aa49bd23a104b088e94924a664978ab12641c6b8ef18e2d43b48399e5545a47688e99e7249692b13a6653d13d3dc35c4953b1d630c9692328e44cde92726a4ad8918947c1274f4630c334c5989b1de16a2e89d09e9862ce9dad655449d1f061ad65542e87b3024b5991d6474898a491e27a63b2a1863b5452840ba508b129417f25e45ca391f1762359519ea488ba8657c49cef0d74eca78c326a44cde8a523a998ad93d2663886793d32a184998b105218626ca12f46914105a9023f8a09de1dec486b9361de154b118a0b2978a09da34c13a408c517618cc487f1e634c4d85130c3ac3eb5a282194128ad12a2144e8b518653c0c9550a2624af0550b579)))))))
(br 140
(br 121
(br 103
(k 8 23 0xcb84c84f92e2d4548b14742f865aca4cc152438a793a2d461cbb2364cc4588fa4e276478a2845a3a4b94a14f4744d4a2a3e14a688ee116096474bf09d16c4791b0f632c730b52ca2eea8a9623a1a2aba7a12a1625298309d3145e94b176a380f422c99a860be5a89d0d32a4495c514301462845a4e52a0e12a132878a5a4a4f41289394713541c7f09913a1544b8b10febd8438991625a85994657841c872562cc278412b62f46289713e13a5f8a51466193a2945a851c811fc9e8410ee2364383688111c25c6904b08f0ec498aa1512043687327a23c5b0b513a3884793e0e22cc7b0a322c4f44f8ba27a65827cbf3144f45f8c610e2cca907d1955442753d25a5144ac970cb2a48f88d92d27aa3818a3a5884c8a32bcd7)
(k 9 26 0x6b9330c65f9431d260c498d116626c4a86b9d62664793a53432c564c343c494af13d49c24e4e95316d13353cd70cb3ac3ad5b2725147f023c659ae998af48c35d1d0d70d74cc558db13d43ca28bd1a62bc74a8e10728c4d88f35cab93713e3ac6987d1663f88e97e4ec22c2113b24c25c938eb10e5950f14f24a2bc878b51343ac2fc57a1ead80fc8f1b643c608bd15634c83a8e18220e5f91d19651c87a662b225a9992728e26c548a315e074b288b12a2cca52c42a64e9572fa4e4a2820cd751d1713520e28a8b88b95e28c87830cbf14623c8794f4ec30d270af21e9e828cc30fea38930519869985892732c0fe578a297e58c499360fe1511fcaf11715e3b95724e116c18932667585487d0ba45c9286115e3041f4b1175204168608aa15234860a7a152a29ae62823d3722e4e49691b13b2ca5f82fd5b4d4534cb2464cc45c9b1512bc25c3ad3724622d3d11751c28cc304f9d25f43a95111621c588a3a6650c8787f29e26a578d10b14948b89b2461622c64cca89d25289d852a665fa0e22e14a45cac93525a2d49e8af2fcb98cb2468e97603728a16a5289e95e0be93852a5a61c4d5336fc5d44c87d474ac81768ea6650c9c9490994f448d3711d4b453c87052a3a938a9a0e23c264af2ca51d510cb16a2bc1f53528a16ac09071332ec1f4a518a23ceb1590a8aee4e4a799f236754c490726e5f9a20b31b6df8e945c22e474999352fc5197729e60c3d8e907b2bc2bc5f0d14f48d85799612e2fd070af23c53c9e8bb09310e839d61669385c53d27253cc496525a58c9b94928a28a4b5472a645c549ae29e2fc24cd713520c8e87d1a24cc938cb11e6db261d62a25dc27d5708949c55d352668e96309756c4e5650bb514544a2a8e15e274cb43d1f))
(br 139
(k 9 28 0x2861a613e3f86b9862ecc5286528c30baa8ab28b312543c50c59a3a2b6b3862ac2162a489aa9a28a2f65fa5a0a556d270c34e4cf0d708f30ca48d31d6c6831c29465cc35949d98a13e5891d2c218c5593944c2944d49733e49c2950f0c747433d730c54e4b0867b12524c68ad9d62b4950a518a35c7589297625a494b69492c62ac4d8eb2c489b8a6cc1626b94b0f65d43999e4097308217433c9512e3ac578ad0cf04b2ec3d8ad15ead8589664741ed13156b588993919e19eb387513a35ca69255f42ae56c9c9622b42ed6348c43c34c9f3a4438db0d70d727c9b9570ad1ec688bd1822ac26e8992d132294688bd16a1ecdb12e16a19e9c95e1ae6389b9a613736c2ecd72ae5ccad94b30c4b49d24e1b61ae588952b655c2ca3a0b1475430294d736c58a6a15e748698c31064dc6389c94544c6b8a297662a8e2765144ed4b13649c8e95332a56c898752fa594b38caa922ce4742fd710b12a46096518e54cb08db4b417e52aae1ae7488ea729982b54512d12d33c43ace1d69a88eae22d66d82f8af13e1f45997123a2fd3911d14f23a638772a658c1ecd32b611e2bccf0eb0f6598b385f096162758871d236c830335c59309715e1233acad2c627c5fa920bf51464c6d8bb4b49a9ae081524579391d51f)
(br 145
(k 9 32 0x1071161f47589f53c3a8bd19619e5789d17622c629950cf3bc33d3313323a22cc38af4e48d8abad628a938638eb4f44cca3a0e23a2649b25431c9e96b0952bc1f4cf23641c529a21d65a85a9ae182314c329a18a92816aab927316344458bd2b62cccf18e604998b295130251d4f03e9ae46c5697332a5dc9595b2a230d251334dc6589b1a131429a67ab22724acb68bd18246c9b89b26a778629d60cb3449a8ef26e1fcaf13947c15e208c71ae9e83e8618ce07a6b89516a3ac4d8a50cf5d4266bc98e1ae5485d9821a25783e9168e9461a6146b38d5a8e46c3bd370ef4ec1dd9114f55c4cc26659a3a51c56a4e15e31469a0e28e49c1291e0671f4c10b514a41c9b08f99e3988f9961de49ceb0c189f2d4614a38fa47c3145d8ab98249d3317d24a4ccd886d04a16a2cca914d5245147333c5249e92528a2285296d28a47461145135474991991d43045d9266b9622c64f4265390af1466185894f29a4f8a294d5442c49ab1222c68852a661769283d89f146b085da3611e2bc66ceb17a2d4d38589592a22ac4599646c528c34fc51d270af0551fc9b36c35c498639762f49d94d23634c778a32a228e4e855a6a28aad96b24e156998588694f411b35cb541c62828cd70e61f4838b309227ca892727634c5e8c514c2d49989926c2646390716628c3e94f2763bc5594d1843bc8b04e9762244192b29a55c5589f18a56c115511de9284783893e28c428ad0fe35c9f95113249c7793330ce9)
(br 142
(k 9 26 0x494c1162999ae3445e8619de1dc4a8870d71de578a395634c2b44b92d15626c5a8ef060a66588338fe584a797e2ce2d499a4e1de12e304a68bd16a588db0db43d8b036c999ae1ae5f9632c4688bd18634d3d14708936c9999617516a5881266b86712a28c65a661fc5592d2fc458d315ebc8a38a69ae17e4986ba76266878eb1a6a18778bf25a2c8758c31a61625fab616a18212525cb11163445a8a928613e5184fa4e1dc398d34ec658bc9862f64e45a9430d21cc3f8771a626c658a334e53c93a7a1de34c618f61625585a8c22bcb30d728e63832c370af36c53c5e8d319631c5a8a89b610cc093e0b127c7788318e25c9f9534cc2642103e9622d46d9352ac32c63863956308438db15652899830962268d10d71461462d4af19520c544ab17a1dc778af96659c758bf0529b66384c9a63f8688b52d64aca88af13e17a5587515f3ac2f4db0c72be5f8d30a99326b9268f86391f16a22ca893327e25c43c9e8aba3e5f88f9d6126af8499a632c6189b045a7a27e998c308126c51ca525a2665f8af03e94a0741b4ad182102498529164944d84498624aa68588621145787154432a6da3e11f4fc4fcdb13f2a44d8a32d4d70bf2ac47c87ab613947c638892d62f4608a919626c9f0459ae32c698c7063a76ab91f2ccbb0d10af264344a50af18428cb507122428cc30d1134174690b323e548518b31526b85e53d26a53c2a86d14a25a3087505514a448690b51a21a64c9520fa3443d8cb13452c54a4a0329329e8751a2544c321c2cc418590d210e5a9a109f1d44a84d07d0e49a8a92f421c28c55ab21263a83896a2543445d14a1444f4690a512e448529ae12a0e25a8a50724b4268d34d4bf0a50b527223e4ed350a31742954753cbf89aa4a2fa2d82e95911616a3bd5b6c451cbe8b550c2cd95059afa9984b5475e42a54d2c4cf)
(k 9 32 0x24a53c5248da8e152968a39334f4d706ba8a25c3b88329e5350f08f13e0cea38bf0bb46c2eca337660c1da6e0e951ca889350c4cd2705d943106a398312a2ac4f89326621857cc329e43cc7055d4323e678a29a64dc998db030a9e2ec5998e26ec38a2a8e10f16647ccf1b64f44dc9e97624c4e47493b51caf1071162fcb282054f12a6789309d4cc9e8cb31456c0bf56ca54ecb19333063bc6d88721e2c69ea4a1763144c9711964ac3f95915b0e22f45589916a1fc3e97e2bc224c710733c4acb30bf4e45183e89d98a51d0f0cf21c6d8ac84cb029e843cc558cc30a513d55c9c93f1462953b13b34aa387f2d427a5aa1e16ac589f92d15e28cd19b616a4f8438cf47c51c9309d3044c85284cad651c52d831d236c4eda30d224d770a396d4ec5989327a5885d93d0b54ec45ac61b627c458cf6c42957d0a531419e2ec4585d34651c3d96a28c20893063a8e5297d0896c433ccb0a309733c770e227c59822ca53146089930c34243cb50b52ea3144594b276678fa0cf21c33cbf1626c48fa8a13f20e4dcab90f09d4ed3d28e14a4c8c50fa5148fa9e0d21765f8550ba28c588e91b61f5250a327e17614a5b49d196224b10cf126144318991629e816c9f304a28db0b293a3885f8db162968389d2999ae29e1268788789d9266b89e9de0fa4f84dcd713e6d899a7256c9584c84393721e6d8931568f9d69a89b)))))
(br 142
(br 156
(br 119
(k 8 24 0x64428cad03a1dc9313e24cc715655c4f8f61562b45096a322588558b6156448d347c1625a9ae5844d84caa217aa788b07f126598589514945e4bf0d74cc618a391b0914f459c8b1475444fd431ae15b53ca315b504156bc98626ad685185a93d2f45f8c70b52acd10d14949985583747c2c49993d1262fc688bd134cf04c8bd44c3166396753c53ccf13e4cc1f4bf0bf14c2fc31ca14942f51f0a117a26c9995a09b0fa56c4898e2549989f15a33c299120af53c518244cf494ad91f2f258859c2c57926a5f91618e26c4592535cf7)
(k 9 31 0x1fc196b389933c4f8452c6294598d310626c17e18a2e06206267a86197224871d516433ca88a31343b4588992bc2c45f8d21514d4a109f36c3b4c70a11512c4d70c70b135c56a662b61649989914a664698ed08abc831e1f46d8c719ed68af122b38a510e13650850a6a0d20e44c9ae26acc836b0a2cea085c4cb16428579045514164d33dc0c43dc9186d94212a6b93610e67879a1e1322284d9a20f72852f10f16426c7b98e51c15626ccb18e24c5a8bf2c2744a1933186344244bb0c79ae30c3b99e12a2866891213328433cd130a2254d0a188521c2284d1061a4ed0254991120e89117e2c468af20b533c2d8d115630c3b9331da2865f8bd31e534591fc1422c47f2cc2f432c2399e304558530a121c21c9b0a12c42548909b3b42d4590a399ea1850ccf1eeb187698e0ed1a25847bace50cbf1591a25987b8ee938a389b0b150c2fccf17630c599a69e855cbf0ed49d6d2865044292f16d24cba9452b22a94b2b607760d670a3b2e2b55f0bf0930ee2a87231a3b4450451d42f4155915441262fc5518e28d8f16d0b5285630bb17e36c830588cbae267cc48aa28c5694531a31d2503b8cb21c2d96317a9e85a8c12ccbc85d8852a20bb27a2d5d51b624c8734a1341884897a0ce638af0bb10e34848af215a14c5a89314a31c8b9421e65e48309f8bf14243a4e18e3dca888a08a2bc438bf14a4c87b8c71762d8229791dc28c578c716a2b4b31fc2bc20ca51792fc52c7710a26a268bb1820d24893f0a11665e832c372e64fc5934c49c4a9431766ec17e2847f21c24e6391224c21ccf31e10eb182a96668a3e0ab22e174528b30f731cd30d32fc519530f74ec2ec9b2b60fa618508459622d4618c1147264d285eb1255cb49531462cc5d93e23ebd84d8f722431c9311f4bc34c9e8c643c24cd709f4cd13))
(br 172
(br 84
(k 8 18 0x97851a662640e4898af3dc264770af33d792560ef3dc8b0990a533c244930ef0cc5d819a5622c33c1d2aa68833d1f19e65850a3e7b84ba6643c20cbd0f744c3dcef09330421cb30509ee25c9b0c73ac2649f897a3e5788f8cf14636c2bc9513621c1282d095114a284d1326880dccf23e26c7b9731a64bcbb4f51f21e59c9e9611a628e6395728657c148f325e49c0a4528af33c4bc9b0af16626c973b42cc4f88707a2945d8ef0ba134998cf13d2d42997d13d22c33d2d0ef26cb1)
(br 93
(k 5 7 0x56d2b22c58a7a61ca381ec2ac474f4b510f2ce8f81247121e30533)
(br 52
(k 8 30 0x27a2845c459c2bcf70ea664a2a7a3bcb51d61d69987114220cb69c92c2194da9470f7164b50bf4cc6986d244284110bf0ea62469857b0a1b58d0af196128164195350da5a87210e1323f8af2465e8950b50298ea509360b396a9e933342558c396722c5281fcb51165984b8cb0b52bc7784c97e2cc999620b54f42ce7b8bf10e10e588b353c5299e0558e22845883d1d41c84512a204369350375b40dc47cd3644428fa1ee33c9986d18e30412e508af2c431ca5075554c489a0cb2bc7589318243c1fcbf07d31c6789e96229424e8f92a17e33cb30aa1422ccd30bf0b533c639274ac2cc6d13d26c51c2cd8344ced)
(k 9 26 0x2fc28618659a7a3bc3e83bd3d51c4f53333c408658489de34c5f87d2f27b83e93321e4bc6d8c316689828c7f050926778b307f2ac798870911f449cbf05096a7b87988514221c658810fa1d4710b54d42844884d0fa59ccf1a68f85a877b3216a674bd0225b4284d326a0944893e27a2bc8f92a0b52566591318616a598d10af28634c45a4e31c1c4bf3b424c30cd31ee0fa9a96914625427d330ed49c3b9821427b86995e9e94125a48c8793319e19e13d6734a6240cf2fc4a88759c76a4e142a888326a1da27a7b8af26c284b133a13d2fc698c70cf2bc4d989102226a38eb14a1354f4b150c1eea38fa19e49c5889514a214228810fa1b48789313e598618bd0c332c34cc713f2fcb08ddad644c4f4769661e6aa8699271161ccb58a328ea182788324c0e26789397e6884bcf718c544678b32bc166509622663dc408c326c75a562a22bc5a855a7a19ea189ea5619e4f8439661ee898368c2af2194509621162ac7589f1424b4ce92b1640dcb38a118644c62ccf13d5e42bd4313e096588ea19e61448d796242fd553bc44c5a8a50ef2cc1c8bd0973042943f97e0cf54476a4e2f23bcb10934f40eabc85a8e21fc1ecef0d14ac544a30ed2ccaf0d10712bc5a8c717a2c416c3926a34c910599de27c1fc772562c4eb17927a27a388509da2c449c650a11da5e44930a1624f476a6a1621fc498bf43c8747c99))))
(br 180
(k 9 29 0x164c09912be43c97a7a1f430d3f0c63224f56b1361ae3f81cc855e4ce85e4375848b84992f1962fc4892b19e998498399deb385e4a3ad6a78bd9020614ac9a8650e6674a50c89622852517b55424d1308715545c5893d2ce51c34cc11d61a66390f19149c32ca10af17e678928cf2cc1842c46d4d4ed0cf0bf25c5783e8fe1d4aa94f2263883b43e97e0fa5d94712745c1f45098e2544ccd712733c33c588bb0fa9a850832d2725e678639632fc4fd330bb59d2b05d8ed204d68cf2c210a4a95b29ebc82569a9765b4a38ad1ae49d550ed1644cc45c5f8d757d1309e97e28c4fcbb18e22c5084f0d733cb59791da2a29794721e44c9312b12b0ad2ec679ae5e49293d132294710b11811224946388b07d56c31d4f0a125ccf13314a53cd70d72b4899de4483e8b11161aea38af0578cf2c4898c10ea224a10cf14a598678d318e35c898c115e4d45f8bb136ad844aaa0fa35c678e21563cc67858a6618c6989b14721c4a9132aa1c45293227a33c5f8c113634c3896d1764cd8d0c11b62649e9335844945906ba6622c4d92b1333bc6792626a49c9d92f29a4cd171912c217e5787f0af32ca3897a7e43c196508a521e938759121766389e857a262c89e99e768d211b1ae5e4a086ba6a2145e887a8e264504699262046d86bad65553d1250e431c67a660a78911744999e50813e6b87f29e26c979251e636c3989524e32c3d88714c6791229e2ae49d3d13e31c49c9b3b44cc4ccb33bc27a6b8ef17a1ae5d8bc99e4ac978ed26a58843876a264bc998b145ca9)
(br 188
(br 84
(k 8 24 0x2ea3b56310247c23a7e5f44593b2ea2554514644c32cf709f1da2cc8789fa3e32c268769162655509e85d5c4aa9a21de9189d86382699634cabae22bc204b5132928768a31eec08b1a3608b13426ced0f627c4092325e47c6883916a5d8c6ada1ae194b133a0ef4fc3dd5728a51d4d050a3e3dc3b94f4b41ee6b91f19e16aaa8bb1662c4268d118d4945c49b1551b4c094334a51453d2d1d609a5289e94744d33023a7e44d7b22636c588a32a631c494d32da57d1f11f09a51c7b8b1332a789f858a4a53cef1256743bc6794515a34476a762ea57892a3650c53c10a9d91f55c46d812ce494de9991a69e8a1892a8abe856cef29e3dc8d91327eb186b8aba263bc688bb166514294cf2869983459315e33ca29430661463dcef32a9684ec9eaea58c518eb28a2267692d22d41)
(k 9 30 0x2fc2ecd726633c2fc2d4d71422ac4f8cf1862e23e98512227a2c8eb0f731cb68fe2943023f92a0ab5047115f09712a4b4369ae43c9796312627c928591da16a5f8a899e2be638368fa8f847cb514a14c618c721e284d10528ad10a18c4586ba7aa88b118632c3e8591222845a8c71dc25c8f87f1424b4a88a31252c4204a50d12441fc950b2418a787f342b082fc4d2821647b89115627c31c9525a2844cc7bac28985d9130b52c47685f9133dc1f49f1ae1ee509361811165a92d17e4cc31cad12d3dc52868847254a689f1361563dc6789f0da6447d0ab2841ee238bf584136639ae0952fcb10bf5441468985930cef15728e58cad94d28a2ccaa83a9134fc65b3218e4a84315e22c5d51b13d58cce8b19a65145852d3121b447cd15044fc8f97d21e55ca293b25e48c99a9e23ea18c09c11813449f8a51411b4cf07b9265f46986d2aa1fdad0f72842bea08999de2cc5796311f4fca2842a8629450b0a1413dca794314a4d8968bf1ee7681158523e928c089692a58846d3d25e634bd90f2b655c99899aaa13f57cb197b284215610ef534a7899a862aa369891554b43822fc3e94f34c0ea8a0ef2d52513312f3dc9b0ed6946959d162b885f8318ed17e578a511f28434cb314526c4cc678af3bc2cc5f9431b42bc1b51f2c45c469867b029288fa5a15e50c47c678229ae4cca187b24a3f89b2fa2c4599461622bceb04dae21b4c354499))
(br 196
(k 9 24 0x1840da439710f733a9a85294626a918678a52546348791f2ae3044297e1ee148508ea2046446192619ea1aa26142a2799175541fc488cf34413f1fd5126a514a69813826347ba8e0a7b222d62d9a509e0a4ab9832ce58ca5aa2494a69c12aa51cc28722d62567793513624c5f8c889530656c0c89b0e224ca69ae1fc1a5253020da68943166555610a69ee898a88930fe33ce09450e204ac088528e4b40d292ac2284284f70d15d41a61aa260492fc639352542851f3b44ac1c48f88fa4aa894d09958c47cd114733c63893056aa2295431433b43456d14344c5445dd2b26c49cb1b0a2a25081eea88bb4ac2fd1f14631ca1a6a18e16a7b8bf3bc4942846b850a3e0b6768cf29628d352f62aeb689fabe17e17e7b9de1de2ed1318f26c3bc9a91f24c47c21cbb19ea18308408fe1b6a195a1422ecad91f1b624a7b8509de30c8989b58c544514d719ea6ae233a4942649f47c619254d41ae9a88b2945555f2ce50c4ac4996a2865699514616a23ec78fe0d72545a87695a4ac618c149c23e1fc6b90e4b49598e18e24c2593611f1844da261862fc494b53bc51d6315b2c6a6a824486591316624a5289b1261ee508d725a19e2ce5a87f21e1ee59cef22e50c1067ba4a0c72ae49d412c63049a88525a5d4c29a12da8f9120c747c5990f19e2bc348438ba2962cd250e214b4948b9475842cc9511f3dc5fc7ba261ee4d9273b4a9)
(k 9 24 0x1ee1ae0d725e3bcbd9ee58ca1ae25a83f89a0e4878b196210a019ae27b96a6345d8c125a2c533096ae2688164b52866949696b3422662ea9e91251d8113345c1364ad7124e33c9a9da0711a24cd3d1de5548b8b12265987681e89aad68791725a8f84f5431de27c699350f719e58d6111f6945c4ed24605d225552960e5250b98d11de3dc5d8b11da36c978cb1362b440a7abe89e87b8b50cc33d4313d44c4f8af13f3bc16a7ba4a1254f51f1751ee4cc4087227a2144d0334b41125a96224a8b8b1b1a1aed0833d972ce4b4a192709a304688931764fc11cb115a31ab18eb22c23e95893ace768778a79da47c998b12cc1a249caa9250e24cc5d9714f4704ed33a16a58afaa0851c96ace52c998b3a8627a24e3dd7557c4cca58c68ea2cd1f17326659d530d128e0fa634f758c16aaf9532d627a938b32c63ac9693314a0e88f87b96a9284d489126aa833d3d1a24cd7d3bc6784f84a2fc634f714755443c2925a16c9988906527a2243a94623eb197d34a31a27c9707d2865548d9a633a60885544344d292d1674f456861182214ed1752c44d414824d4d26a27aa18b24b4b58a50895542cced33a1ee928554891ee54da50891da6889a87f10e8f82b4892c4c687783110a1fc30aa20b26983453d14a2c4a95c5332864d46b98116a1da608d313d5d4b596312f1daaa87d16619e4acef0ef4b451c76a262ce8b8a1a4e0a32265ad2b53c13d35c7699e3bc899160d76345aa4a04aad66b857b2e6b459d810d74944cc23a261524885e8fa28e44c5b0d721c51d630d71169a8239353b4f758499))))))
(br 150
(br 139
(k 8 26 0xf709b44c588c185e9ee698584ed1365d8d719e152999470a917f514b594733a3ac6ba3e2260a93dd890ee36c7109b1543dc44d1f5b435d3517f19e2266ba0e1860a93dd1326651c8f95b1d6ca824a1b8827643ac9a8f72264484d9a21522c8c4ac2a084d8a09ee2cc61869122274e91131813a4c511349c9a922629ae124a388918e274369831674cc4389291619e31c5f96d13a318629d218a31ceb1a218a618919361d626ced0c334c1e676a4e0c723ea79eea48448a3b4636cb098b26628ea691316663cd08992ca56c4d8ed4dc0d764468ae251c509352941b6294bda2657c5986d27630c6b8eb02fca547cb094929e17e928f7226322a68c314d48cc50f718c244528a498a9387b8b6ad67488f88d95e30c9d9274d447c7b86894a4d4cf16d1a629e628ad2c64ec938d151d39)
(br 145
(k 9 32 0xa505888915620ccf1a23045e8ad196505072c25249e86791e838cb2c21b4bd8a33926243d87713d31c6d89f2a226c41cf716618a51cef0b12b5270a52ec4ed25062a762cd2b051c2c92231a9393541c4d86385da76524498d323c248679422ce31d2b16616749ca31610d2628958c53bc3085853d3b45e44f5494941664caa257815e4bd0716120e478a312648848b6220ecd8db13e2ea6395116626c51d2b1ee15e7788393d2ec605250e60d11daa78bb1125e49294129451c5b2f64cd990f70f7276489d216b1da3dc4fa4e3bcae92b2824943b49b0da9c892892a5e09e838ad17656c112a498b2f2274568348ca3148d8b18ef13c9c8449961464ca7a0ef28d2b16614918a478c727e1de4f9d236cc315915915257844a6a314504ef2c628aa896d1d24e51f0c50c527247c4c94d51c6d8e911f31c929331473b45886297618a798630f326c31ccb077a8e4f8578a69de31c58a5623e9a84ea4e7582c4cf2be19e598599265b43887b0ea27a4d8a08b6854a76514f731c2cc4c92b4d42c5270b1294162a4aa213256833c638a6294891351629c89e9251de224611252665d899982139244b68613143bc958598cf4f44f4e930cd7)
(br 137
(k 8 28 0x6981d5591675c4264548b2584928b8a6630c910af0a9564bb0aca664f8b08a92b4344550999526286294a9795b1ee0a92b27b8cb2d6304a981767b922578eb0d313297897a4e2cc4bcdb15547c31454c9915e26cbf1867683b5590c52a46d8c315a248528ed17e3bc589632ce6545294d0c21865d88313e14a5191b5c47b83b56314a5147ba821dd792a6264892da15236c4491f1de31c9bb02122294314638d32da5d4458ef2fe59c9f95b56431d6324e13d1daac98d3060935653315656d0710620ea692b13b60426cf71123483ac6d8d33b4a98bf24e47c778c762458c4bd3318a4ac9395b1ee748d70d11a636c629891ae534939412b63dd39)
(k 9 33 0x2a458467af25152f0ed524c48798911a21ee7685faaa30c34ccf0aa8f7564589251125449798a18674967048a6a3dc67ab61029e8a8867a5eb18798c319e31c529352cea08a08a493a56a4e3123aca8945342294bb0f324a30c5d9792c64f43ad2f4dc34c97a861520f332c578bf1352ac3b5410ee26c6195f18e938ad9d61e674893a7a2ed2b06585799e9389b1061ec4395d12730c5d9ae2f25253312651c5e42aa4ca4e176314eb09924e2ccef15135c282132939b629828a6b8eb2649f0a7a4e2ece0830a825e49e99e0bb0a453cad0aa57849d590d7504578ad27a5c5531450a91264d4a2932604b18d724e5b5471715244ac4e4979223ac55893aa64f4c087592751c44893a82156ce854895a4ea484894151412257863952bc893b2a2820be31547142574a51455c4ed1410ed18a7596330233caf9533121a49c8e929235c93a4a1522ce9781c46d8815052732a5c49c85e8a33bc2a5250ef5444bd533454119e17ca89591424d4428db2a61dc418731261964e8bf0711626b85295a282598549462f4264c117627a5b4509752aa58cbc851a925c454951092564af1252b25c4a895d1ae3a4c507129e54d330578bb266a78a34bc49c679a20bb15e388bd24e28c608a394228e628a0a4a24e689d6179292a78ed2725643682bccb1b630467a4e574d33cd1f03155915e3cc5297b18e18c758768f62b46b9250ed30c4f5410f75442ac890c31ee7498325e9388312651cc08bb0ed14abc9334ec2563dc35d071de47c224618db1325954127a4946889a9493a4bc98d244a784c9390c30db53c5f92523e3444c9712445489c94a1aebc8bc9394ec47c6b89b1664ec619271d2a09e61864dcca89dae2122a491f4bc35c44aa20591322a455527276489513b426c490f719e2da8f87699615ec089284726e32c608c535c2bc9b057a4e61811d271265f89d9274bc4d4ef28d1b))))
(br 162
(k 9 24 0x10f5442fc978693b491848cbb5243b5412761ae548b8951292629390c545c176a899e14a544a493b1ae58825e2650f544e910f27a898449272822951f0bb2b633cc88e927a22eb894927248ca694110722643c8b93b1d2c48899de17635d510c71ae4e4ad94b19652454d890a548c5c51347d6325e3150f1de30a8386595225e6798131256c13341cadad24f42ecbf3cc31276ac22b6a084cd072562cc6b8cf31256d3b15125e504938f336c1b6b8a3e2e22d2678db2ae314c89612828b8658db28649c5a85d9ae47c778b21da226999532ae49c9d8ada2e3bc62444a0e20e9e91f1a457445ca948c4ecbe8cf054a466b8c1a2e1ae8f89da565c549091a3e23ea1891abe4bc3ccbf1de314619272264ece94fc09947c458ed2ce1de5498924e4e4a529a4f4438bca0e27a898b8ad230c49d491234ec1dab896915241c678c70b257462941047c312d6b88cf10e2442c9272fa9c9491868b9a61a217e9d94d05d9369184d94145c26ca09da29445d710810993b468a26136226b88d20bb5f4d08ab22e534a08992262c818a68517176528912461b42c94912335c44d4113d344062529da3bc29468a4e9c8938ae94a978489232d63bc638bf0f31766b9133a4f7)
(br 82
(k 9 28 0xb8a26382274c48cc87a6443b5790b348c3acf31712d40e2a08b294d1d644c83af255caa94326664456d1735ca90b54d43ac55113062ae82a5892264bc9a8d21176448993309d724de98d0e226c5498107229e769320815e45c4992963b4c306b97e132618b32ae4ccd685d0cf7242a8999d63145d8ed162a889a92f15a36cab8eb0bf3b49984cb925045451f18a2c4d88cc95245c2485516a1a527046c595232a48b95d26a7b8b322618950489ab60aa769912663153b0f323652c2d89d1768f9ae4bc7588f9de1e687827cd73dc5454d14d5e4c085d8f72a223c5589d48c35c6d8eb45c4485c51b22e9d87ba261764ecd31232a25988f92322699856c578eb1364ac3bd0f0f744c4ed332a24d5712f248cc50155355452709d8af1712fc5d98a5e45a9271de504998d7246619d21525742ece91b61849a8ae8d22b61e88b9a2276c88b2af209f31513034824912c69da1412249a8e93222a8748b10552ed51089a5e3cc9da662ca224a8932b48939431364ac9b9511862ccbc95b26618aa988ba3e08a6b8eb0eb43c3ad231bd0745a4224938c317e4ecd6843ae21222f8b3154aa874aca31cbea6a0874d4b292326e3ac33c58a4e5f4bc89b2664ecb513516a36cbd95708a544588bb17d1556310f1462c48d8d12862fc48c59a7658c9b8759b62469989da9e2c63ac22a2e13265c5f88915a58c5588d0eb2c68b87598e34469a3eae808d5743098a11661a2e2e2c283faa615447c4897622ea08b316a4cc4398924e344bc95b44c5941883d3b539)
(br 192
(br 117
(k 7 17 0xa18a1932584b483fa929ba7a9f94352c9a89fa928f957069274bc88b1465489e936286ad88f9de123524778af166344a68ed132a88a186da6a9984ed3d3145da3e45c5a8c318a6849d8629022643147d0c526c314692864cc779d213f45d13)
(br 137
(k 6 14 0x6246d8c51172a49996927a5e4a92fd690a9504cc97927a4cc45d3b20e1126190f3b44cc76afa27a2c88b84098a47ce9)
(br 107
(k 8 25 0x45d712ae4f428248d892664d4778c52be2b68ba92594104710691eeb08799171355c4918b1264a88998ada2eb485acaf8c51dea489f2a233c388aa025952292a8a4645ce90c529227c4d53d2b657ca68a6a0e19e56d171491ee6651f1173a4122548a4a7a3bc4c95d2be0aaa88588fa5846646927e282b287993f47c9ba46b187782aa82314a195f5e56529233cad8752fa6549b9430a95c479847c411eea09a102ed233dc5f85d244628cca9a17e26517020a464d4618cf21e45ca695b236574d089962428613555d1f2ba4cc48d7d5240c8992ca588246a0943524b094d0babc825d49162244d08710925e4104592c23149b9411f41045253554413247ca8a825348b9d21324cd695dc1224ccb293d48c41cab93f2ca6247b89ea364dd35123166af9790b519e55cc19792c22643d8ad2d222c619de17ea18266b4a6a6297115f3125a4db0b517630c5f9433a40aa678c545d3b)
(k 9 28 0x58a7e9a9653325fc6394314327e9e9551462468d90f2c213aa8a9e20eb49372bc1622fa4d5492bc4d95b2ba554b49572864dc6911223630cbf0c307747c798f71364dcdb0a193f3424d4ca8cf14947c7685faca11b17ea7ae21eebd90f14f5842b676ad25788926e8b81433dc8da9e5a42c53f342246c18c714f5dc8795e28cae95726e16353d5b296224a8a9a29e5ac1e6588ef15226cc78895049b93d10243c91853d17246a69d24cc1672b65f4af18e2fcb5889102a483bd232b62fc4095d18a5fcc39691634d4ab9434f42bd171b620e2c48b8912863dc638bf3b42c462aca17e4c84e8691863e830c991022ec2a8244af1de2ccaa9692ba5943688126a348a911236d8915b1ee3cce92669d89182b67b8b148c2e9430da2053b13636ca691f21e6857902b51f2a236cb495f11f46c29e768c72a252c59a9a236a197926e5784d467a363cc41ced0cf2a53b0f322457cb191f286544bc88943c1ee3b46390f1a6578a78ea1523f8b126e1da9d88945c2365784b1de534879551ee58c36889162204e90ed26c87))))
(br 202
(k 9 23 0xa09ae3acc327a33c9791f18358c48da52366ccb4a921a648cc79e6246ea844891858a0e5489926e2fc6987b9de3a4c7a762461654ed6b45c5ac4e942132204a498949c48c48c816841d29d8a9322684589712c2264b490f2c649c8bafa0815a44c989256256b891f3b45a48d881342754de8993065e4a69411ee47c4bd231d20f59d5c48d881246704b123e61541322534488592aa6642488d1825844ec7587798249c46827c8116628c224ed0ba62858c9d2d22cc468d77441124ea821ae58a922922745881d6408910a2174a0a922c4890b244d7907493a578748188b1224a11131d65a4b08a11ae4ec91999264284127545ad2643d1f42cab48b283b53b644e08c4ac2368b4879ac21642a53725e4ccd0b1a08d224812fa2962aa584c687acc8e91071714ec56caba2e4ac979372fa3b49d0a993b5c53d1c9312a689d88f9b630cb498d15746cbe8b5a0e1b61b69d87a2d236c9595b58c4ec75879a4e4ac5991f3b5490778eb524cc8c325e36c7487488119e1746d91b0e9624618a49666b89948c690345691e6a89890b2244579132765349e8d718958427a9194123641cb488fa2e2667b86b8b218a4f52712711f62c588db4bc5ecb494b1a618299a7624e0f349d693b54908daa24f42c9ad2f2de88791729a1369793b2462565588d14218a619133a455)
(br 72
(k 9 30 0x174af1891862a5350588f75252308f858a6a2924184c97e18a5495e5a44d8391028b86346916558c4d89923e2a4b488130648d7715b5e49989b9630f717718a2ec692c467a4628c45a921e6b882ca821d432c4d88b11a53c5193e26a6182c90e1e611a9198d2a4524645352828b85d8b12fc2462b5992ba27c619a518a2fc8b971312634154b12044d48b8cf26650456862952b48518a914933c4e53d1355a40e4610ea2e84e523264d713d246132618a91ee4cc4d8812ba5e52f16904f27217491881132c693d0aa5043689d1462c4bc9da13509aa0e61867a2ea49412f23149c8c69ee15d0f757d4926e1c47793d28234d231321422d4674c497d11769491939524bc89916b63433cd12bc33c58c7b976754638a323623433cb50da344a904f4f748d33057a7219e549da9d89d8b597e554a18c526662c7684f0c528c8f8f71522c4a791231a47c9d95d0ef4f49c89b10f50c574c52b620e999d629e554634688a90da2fc27a8399e43cc29a50b14d5690bf1628b8b48a93144e8554568b14e4769ee0592645490226aad88d8cf18a27a838bf2ce20ead92f524998a495547d271330591525c48f89d0da3dc28d793b42d2548592824097d22e2e24c89eaba22ec493944c3b49a93f1861f4aa87b97935c8989eaf6276132cc9a202a368c53420d1265331912faae8578c31ae1da4c85197659c408b132229e26a9da7a29ed08769d62ca2c4c495b44c4d4449421da2049a98a0ba3b4628b15f441c9aa66b485892f22e314e913b2666845955d674224c685685a83d58c6b88112e46c9f82c4ed57c226548da4d44eaca2f2c489a9861121da898d767417b48c8baca7548f93f2d22469d9772aa44c990af13a1dab49d6a08b59351350c8aba4f4c69412c4569ae26ac28ed0ad3ac4d4a10ef34426a348990593449b9a52bc50d134e5bd)
(k 7 21 0x123614aa9512c26341e861052704cc8c51820315f4990ba2a25a49793b38a4cc629a1332574544f73a41629c8d2079b0aa09120891429c8b5102d6830c608b4962368bb3a41c96118631c5d86935c146368c13145a4970896645a49c9d60991b4759561ae508628a118454435c758e927658c639552d24c87a1d2a08508b1154264a88a30e25f4aa941176134308c51620aa7495e0e25847b93a2d535)))))))))))
(br 128
(br 121
(br 69
(br 131
(k 8 23 0x52c264a529a244cf0c351cae85152135c23cd114b45c4a868a261d2558909761353dc569471362c4b194d13552c909172562acae91348c52a6a574a6937292504a394b2b24f4588c117a484898d12569f84ac4b27e23cd314f32c1821865e8b51d219e588b595a24252a4e13629490a461868989097626aa88899274644851713512a1ae90917226a28ba14b12a9385699635c4d4af2322eca8895a4610e9e8959622528b9da19e15635d2124634c93)
(k 9 30 0xb3242619551da8b85998a2444a859a6a1329f89b28e57827c8b9da16a528578ae4f4465210b328c4ec9e88c9669a8908af51c284c512a6b8629171da4fc5aa5614a14657a9e07f2d42785a90a4ec4a8a32b251c2d8ad0ee9b84d4769ae2243494e2c42cc7688b9ae608284939822445a8b10d73143f8ba3442bc2bcb312a2c4b18ab14622e5396f23651c9593712227c9d94f2265e82545195e91813e2e8ed1061222c4a745c9d88f34c2c40d744c91a7e4d435c1a4a72269092b1a27689092e3a4a78488ba6582bd132925d8474bd1270ba514b128e4d4528488bd2d450c9595e14e418770939369f9812ca28e1dd3b12b31450c8f17623a5649d82ea42534a298726a20c3b8bb1da598908a585d2323142d90e4d44844f1d22ec5899626e2f44d4a73561dcc093b0e623a5293115e4642bd2b12151c465492ca23aa695d48c26c5d81f9272f428c9593b2cc5cc4894e2565783f859a4e5a853a8e0495a49709babe90a361661d29082cd2754cc0965196242a4890a32314489ae67845d3f2422f44e4bb10e5648e95d0d752ca886ba3620ca289714634c53c3b89713a2b4438d328a35c9b02bcbd1225146ba2e2c49194e2942ec588a714644c52a6e4ec3049f1a26d814e5ea3a22e4d4af11750c45ca1a4e1765288316a05096a909ae29e2d68d94526a48cae8ab14e45d2b0bb344514988af1ae6285e8b544c49c2d51d1ae34c4893109144c5e8c51764d44e89914e2bccb3dc3dc658d718a34c44c958cf2863451d12e46435ca72362cc93))
(br 157
(k 9 29 0x1a626a244af0ee4845d94f1493dcbc88ea8223cae91b0bf1329989a93f26626a5f9692922b4aea0e1768984c87b18a2fca091b35c16212a4d4af095474508a526614a4b8fa1225f8ad18202c99e28c5f8c14d4b505883935d5d15d1123045f9531468983e8b524e8c8b992b31a464a28b115a32c4694d1a6474aea422324749086589095e939130894bc2949d1a6304274d730c19e1862fc894d44e91315e1829185096a2142bccb0ea26a4a8b115a5c49927c47ca482f5cca196113247c9095314a1622085aa329388f9da2ec49d570a50a121d370af2b41765a97e27e13e939372823b52b1411dc4d456490a3e49c4693d26e4b88f91928628690a2657414a4548c92b2a65244ea4e0ce25c8c8723b48d913182174ad9861820e28c8990a61dc525410a35744b85b11312e6588d98616246cbf35cb30938951271f49ca6a44c4aca9a7a27aca84f49922aa086082c96aa481689a8fa1042a9491244f4899273027496905a94f2bca694918254c9b9274644d4b59230e61543a5412261268c9531225a51d0990b30fa258d22269083a47d137524b49472729883e84f8b344ca39351322d4b4aba26249d330d309e2ec518e90a1484314bf23224e8e9130770ba8d8509826197a1352324b94b12a2b45e8a318217e438910fa25e41cbb05fa3a658a8a3623420e8c95f44c4a4899ee1eea182744f9962b42d8a51469381c4b524e4643b8951321294fcbf11d2f44684f98646ccf0bf2360ee678c328649cb33442641ae4c93146c8a848a6651435c959371ee9a82ae57932a1811a57932898514d715e8c92106115e8e82fcaf1764bc2fcd73b42fc90825cbf4d4a507ba6a18228c9095e2444f8a508f0ee2cc8997612a8c8319620f72263b88319651c5993f26e5e8578f734c7d11d17e32c5e94311a27448913344db)
(br 80
(k 9 35 0xd717b12e4a9824ac528c308712a3b4691d2564af12e29c31874959292bd85323a4f44483927e24c4d8ab2440c351d1711e29c9f96b126294768c55a4c684a92b12626c62aae1323b4489132362aca307f2c4236578b133c35d33044c772bc399292b21fc4289d1466142993d1364ac58a422b46582e8b49a612a5792f13f44c7488b9ee12a3dcaba660e63e8a504ca563b4538c333c5683f96219e9083a4439352bc6b89aa0e48c0fa579624cc538930ba658608959861da658931622b49702eab22261c8f712a4893e24e26c5793f03e1544b83519e44c958ad18624cb512324e4ac7691701dd172bc188d70ba4dc4d98627c45c97019ca733c8509b1829f8919271561844b91b22e3f84c8579863045309522628c5752b47c45c9d12127a1fc8f8aea56274899961865684549095e28c4189319e57c9b91b13d1fc35d2308726c35d130a317426c3fa2e23a8f88b95a5a96618612133ce90c316a48c9990732c184619a628c2c82e89b29e5b5490c330403a1a4cf20e4893904ba4e8d87b95613630c2e92320e8b823ccb146898958cf2cc34c5a8a32463986189f12e6246087f226072519334c43a4a894927232c304690e64849891347c1dc95849ca330ca72f44748b8ab1311314a49c93d2c65648e83e87532caf09c87621c4c89f26c2e2578d712a45c55a261842352111f14655d330d71ee4889091e2b426c449330c63043e93a22e3b48d92e1821825789727a26c519372cc26c7b97a25e2f48f92b0fa10e488771124dc8b93323628c5594e04932c2f5212362542e88922e1544b9620ee1824d9a6294db)
(br 168
(k 9 31 0x26a30d2f23e5d4b29952da6b483915264c294d26e51430c628ad13a2bc498a53a4988368e911e3145a89a8924c452ab200a9329a85b17622979099574b489aa7211f1d29a89a9125347689314a48c2651d182574b48c52624e52b06d4641c41328f8da12647d3509932c23a389232bc30d5d06d4e42696609aa0e5748a83915a144e927246c8c8620b34ac6b93709f4648f85d1ee4f49796913f26a4495d06223e7491b5c42466b81c4994d461159272154208bf23e18253c9e8bf464308678659554bc2651f28617e9f8f74742e847c3e8b32646188f0ba3896913d3a446d5d2625e88d8b315e07d46cc113613a8a8ad115514698bb2b23124651d07d14e5749989726e5e852a626d84c4c152413f2fc6584ca3e17a678a51762b45aa3a0994fc938db0925056d19d3b4b28f70cb1868384c92725654c6d8ed10a3dc8fa365742653d29a30241c4293d51423a958ad13a2142e9072ca2fc528ed27a1323894d1b623cb88614645148eaf22b2b48b8a921864645a8c14e4d1)
(br 190
(k 9 32 0xd720e03a4985aa42176689330f709c97646c3a94725e49a262ac126608a526644c689b624298867862926958d309f14661846cc31392ed170c512622e30c4d8ab1a68393111e35c6789a242938989452e2564a18c123241c678db11935c588d116a485490938ee2ae8b9810c130c688b517623cb78cf2cc27cac9470ea58ca18b51b62b2838d30c325c24e9790729c49c9111b24e1222c847932678839275a424e7b84d99ea78ac8b10b2a487b94f1cc33c33c590e298828c7d1627497a16a13e488db13a1145e8188090a22a84891a1221c845d4d2ca3b4aa93509a234528450394846d8b303a3a53914950417d7103aa3217cbc9692920a40e8452e22d4989821d25245889216617a488c21621c4475191352447692a11953ca68ed23a4c4a08b50b53a4618c11664e448ab20554e49a9792325248e8b522a10e1b64a9822344e89a9410661448989317a4741c9493a4255211355c45903b89b45cb28528c2164b8871092604298ad20e46c91875282135245151173b4958a0955474bc89aa321b69e88992b564992bce92262ac9c91928e41c2486128a1b4448ad0e658c4b8b12e2524ae85e976484998b50bd29c41cd112b2427b83f868a0e2bc9e8b11d23dc9d0c512e6b8ab93914e53ca588928a4c49984c9ee474688ad17a6d83e8619d2184539392922b45d8d1157264b30af34ccb)
(br 201
(br 47
(k 8 32 0x17e0bb2445290727c8c82951922e49c950da13e898d70961732bc8391324e18a6b889996574305532ac4d89391526246434d172269584a92346c3dc6b9260e914a98869a8a2245885b1da264568c116a20c2bccf2da12c5cc7b2c629eb58870d349c5c4cb22635c8b91b47c27cab89b2262ec998cb30c264578609da2c48f8ab9ae1dc2545d8a325649c5a8613324c4a2894ae25284285f95e3888f99623e4988d91323e45d4113f11749c8f8bb4d4b30ed1762b47b8bf0851965a9792ba13e4d8938b129c1c4610ee28c8b8939a60e261a4217626c6787b86596a2ac6092f12a44c528a349c498599452fc32cc3344bd8770b61c4c68831262b4599322724a9310d7234b188f13e2364b88d8da48435d4510e2325285f92212222a57a6a196998b194615e698af8972ec21c4bc598d32bc6b94e2324d8af8579822b48b89b1a648cf70cb344db)
(br 58
(k 8 20 0x4ac768911964f84f8fa13e6285f8d75742c45593118a28c608ad1b41ae76aa61223b5490c212a5384d96a1293146992716a8b85f9294844f51911b2426186787d07d0e245c538965a49c8610772444e4c307d1862e82ea264c42d4578b230444c244f717e4bc44d3d20e47c9395522a4742c8492424643911924cbd06796a44c21cbf1862264e8439822aa7b9a209b4548f857caf44c908972321ae51844d5f2668d81dcc11364a4ac9211064acf70af4742bcd315f344db)
(br 73
(k 0 0 0x0)
(br 25
(k 9 25 0x35c4aca51172cc8992755c558ad09b2c44785f96a4cc8d8c5186262698bb05990a6783b8d13dc0a71dd171ae48c518b517626c4292b13533c2c46ba4224e244d10773dc2fc4d9b6a4846c8c91d13625c464d736cad89f96615a1325f8c310e2544d51d1a61d25a54f16d46489a2e14e1da8b88ba46588cf0db3dc2ac8da4e57823d332465ec629351764ac2cc44caf49c5f8939ee34ccb0b299e0af49ccb12e57423cf70ed2fc2fcb51862ae688a294e27e3dc74a4215748c629530ed2bcd704297e9989a89524624421c8515e4bd491211a64d53707310a26a5f8579ae30c918bb45c9f14f2c6769172521a5310fa2d453cb118233c4c4cb0a7a622c8514a54ac4d5210bf1b4514870db34413226a3f8af256c48e915b34ca793728a46434d790a54c494a3a12a264388891a2514568c123417e988a50bf2ec8c8cf0b21b48d8cb31452458d452cc32c8d8f708d2bc53cc544c36c4b91911a32c8d8c535c1ec5992b1a228c32cd349d1f1152d654c418a70af47459859a6e07b8fa8ea5617e98893a422622e83444c95d182485592660965793115930c0e4a726c1d22444687f0d22bc9b8834d45385d1760fa65a3e0ba8d8488c52322b66188f24e1564ac5893f2cc69825a362ed1700e4f75645795d23e49c8b94144c45c7b8771324ac8e8cf11749c2ece90ce20c6586594e918a68748911632fd3124215e8e8a7a320572bd1312f26c47cf736cbd)
(k 8 28 0x12a0ba23a3e8ab2f427c5e96a314474c10950ba0faac97622a08927c4da3a45c83a4608722e3448c9768988f9130a7564bf06790ea382d4cb1192fc6991718a33ced04399e304ac8a717646c5f8ed2cc32c27d1f0872fcdb0ad0692344d8851460fa4b8a74c43a4234c113228c5f85e9a60fa628710992b45a8890b532c769861822fc2688d0ee0fe5987b946484428cf1862ac6585996a6b8995548f8d72f24c4418b32561b64d8632522728c82549949c36c4a8ca5240348d08d1542366d9d207f2645909917a3089391d2725186dad212a628ad1292365646192323249c9a8e21322143e96a0bd087254692c4af)))))
(br 172
(k 0 0 0x0)
(br 58
(k 9 25 0x27c9384ca2a4f444d5d2621411263b49493127c1c8bf4746b45d2a6594574b29552f257ca191947c60448869262a489186b89329e6048e8bf2324c4a993e0e4538ee27aa38938b10ee17e2454712a29a6991d11f2d5170950852d5210c1132618a79271364744b01ca627449095506918ac085d062922ca9410e227a8c8a692344c464590a730430493119474bd11327e2ca9391d0ba47c7b8a699e23a264930cb48c30cc1344c145cd710e5ac298611224f45a5330fa3b4cc8539125e44c85253153c898489331da9c85fa522868e8a30c11461a4a7899a3a4e5190f717e47cd309b344db13d2622f4535392ba13e8989caf24a44c549113314314d713912c535192a62329083e8ba23a2b46089710e12c5388f29e48ca18cf23268844cbd30c4ac4f4d149c4749888ca42122a4a2a29e44c988aea464e44f8d31324a48c8d10d353517131302264bc9992d245c8c939292614ba9210cb53428d3d09a13e428b50d213e579da09b4c48e929112274898d70af50cbc93315a27c304531961827686113926435c8e93129c4648b8ed0af26c9989723a5f84791f34c47cd136dd5)
(k 8 31 0x7110e1648c8a31562b4449271212bc5f8990bf4ac484b112344c484d71821191da5f83b4c51122b42594510e6986ba6a2624b8630bf3044c52b45c5a8cb0959a64fc244bb0b6264174939961627689b2661da9089a927514244930bb44c4acbf12715e8b8579352664845bc7b14e54c4d4a30e62a67b8bf1824dcd709b038a6a5d8910e94aca527c27c27caf1a65ac659332363b4c31270d7484a695d2a60e28b82f0994fc438770618fe4e8578ae26235d731572fc264a713f4dc3b4970cf24c1c51f09d2c41326794627ea2898976162a485f92926a30c6b893304b31131ee26c8b89714e33c29428d1f19e938245132fc478609866892135c8c9230ae1f43b89f2ee21c5286714e4ac5981fd133042fd3129e29e4fd170af1cc9b80fe5fabe8d89b93f2ec998578cb0d74cd1f04995e44c9b0cb1312ec909ee1ae1828f8bf136a28454c11664dc488a51365185d9a204f976988bf34cdb)))))))))
(br 123
(br 148
(k 9 36 0x16e29c55a421b45f87f0bf2745683e96a4fc4692712b4d42c51708d26c49d491461134eca49a6292b28578b60e24282bcb10e228c5f8d30c2234cf0bf2644d434c9322434c4d52328444c2c44493633c4984d9352942dca114629c4c88e89b14122e8993129a47c9a9a61424d4428fa1422265b8a54cc9f07d08f2bc8e85593228c6986910e16a508b228a26c9388716a3a45891b19e1f444c9da3a136959310b12bc24d490935049a9960ab11e4d96e5b41c96a0ea308650a11fca088d0821b4428a30b20ea5885a9821a634843a2e10e34cb395307245c3492324e4c84788999622e4d8a32da39826cd316a28c4ac7327c13222d132b432c32c9b25c4742dc9b33c3025b94e0a326c558b72fc32d350749361d26788b91e2b49a8a72bc23a4ac9d94932c485551135742ac8b0ba27c5393514d2bc609231f45744d9172d632c5394f0960728e85d26a2dc5b43091d2b4bb2f444c294bb1962429391b35c48c2565297632c5789a94656448c9b0cb1fc2bcb70a54c44ac5da2e05526c5555f30247c9ba3a22e2568ea96246608658bd34c07c1fca38830b64c4611761f44f89908f45c535231a60ab51cabb2a0c2a5830ada1a65753d13d15d48c9b14f2fe958559431a6518568c117e52c958a154d1331c13a3e85b93532c448ad11a0b75549d89f0aa938a7a7a654a99330c748c45d4d2ba5142765194a09f1465b89b18e0fea18a2a7a159534ca95e28a5285b97e49d1334435c1f4c10b132c5791b0e24acac88d85d15e35e5886ba8e1465297b53c4d4ab05394a21e6b9762b450c458992665045691b4ec4ec8788910647cca94518268853d212f42a620c999a24845089eab229c8d96e26a35cae87f32a9182854523e8b89b8639ae4d825e3e89f28a0dcb594116e6245693645c4192b2364ecb38352a64f48f8450c222c2dca74743042bc8d91710635c9ba9e6b4ca9332821b4ae91d1362b53116b34cdb)
(br 116
(k 8 24 0x1324c92a314a888ea829584fa9211d4ad3f2f22a61365d96a09b474bd2ba2562d52112f05089732c6ba3a9989894e0979ae6595326e2949d89a92a41d4308749d2b26647ca188d19e5344e9510cb2f44f9372a629483927276a59962c4bc96b11e13e5f8c51762b44d92128657431d3307d4c45b88f9371765ac399431362dca720e6982e85e8af4d49388f14a35c4d8832b232c5b89328641c8b0b51968788e845a428d89a85a956638bb35c4a8cf14a2c426d1d28e2b431c5504d98e3f88d09a9422eca6965276698558909ae34d3313131422cb711d49c23a4d8c72f435d1b48c17a5ac9592147499869a8e53c468c528629e5055f24e0b7474a08c514f5f4b688d2aa564a1a7623a98890a7259415a4ca2a23a2645e88754c5a95d44c20c31cab045a265b88e94e23ca48a493624642889a4e18a3b8a50a12d41ecbf2ae18e5e81dd132bc48c8e88346d17)
(br 156
(k 9 27 0x514a7a5e35ca686da665b469887a46266d0891b1244c1124ecaa9491964dc6b93129ea694522c28a68aca2564eca88d32864c86d90f2562f4a7059cab8db48cad98d2a65dcb189b1964cc959551ae53d4d28a4bd41097a8a4fc5552147c35c3152f28a48c899412a6a3830435cb114209f34c6b9324cc53869a622b4688b71161461825d87f1a6594bb95f1ae5249b08f36c67a462628d94f10e5155d0315452ecaa85596e15a4d889ae615e294db28e6245949d87d25636cb6aba08d44c6298b2ee29c5ba4628a4cc9194d57c294a6a3618e4844294d122514b291f14e524d30639b65cc9595d16e0a2114a515a2fc5794d01b4692ac4d9827453145c14534c998a745ca492b0d34ec5b95914a35c578cb14647c9191b49c50cad8691422a94122e22d890fe484498c49ae31c51836ca7b7a1e933050c8f8aa3053b2a628c9982a9aecf84eda52ac47ca78555d44848fa4e21e4ec909171b63689085ba3e2429399623e48c6daba0bb0db0fca48a131e5acd798529a27c5f95d0a554c36cc72b648499b3e2ba558cb51424265a8e266484d34d45749992f08b44c6894f2425153d)
(br 164
(k 8 24 0x8a89a85e95e5e49889198e22c90ab21442bcb112315e4d95d2661360925793118930425a2e15e4c4ae94d27a1422344b8931462eccc9a52a24553528a1b42887224e276989152d622c4552311551c455732fa5348b91b2442857113549ca794723629ebe9226342453b13131a4cd4d27a1228a841c9f1b631c8b81917c32c248e624e4d46985207726232c498db244390b121c4d95d32aa083e8912462626d8cf09109b4ac4acdb23628e6783b8bf09222c2e87d16226cbb12729a91a2e02a4385791b20e6546791531a32c2997b0fa4844393d4ec1cc9d8912a634c91ad62625149387d4cc48d5d1a434c918731264bc3e8bb10733c658c71b64486593b0b148c97865a664f44d84f4a12769089198a18a4a865a0e2423692709791a26c368c546c678bf0ab2d4234224b116a254909762822d46591b276234629271dc2d418cc711a314608bf27c4848b35c21c1f4af11f224d1)
(br 151
(k 8 27 0x11d0af1631b64ad1d14f50c67d4505aa3ab89070db484a193131c4689b0c71b4a8850a4215336cbd10e5388e94316a25c4d8a5262518af88e9b69986599e1b64f898a1e34417a6d8cb2664c53b5642626394316a33c628952a250468a4626a4cc90a4e16a18e3496e1b66b88914102ca3a18e9884ba6aac95109923a4cca890f36c1c4d71072941fc890992342b28e9361321969fa4e26a5b9796642648e92746c53c27d3118a21c248b712e5146b89b14a47431c908d22b4a891b2ec36d17)
(br 172
(k 9 27 0xb528629c698cf22a509b51765045a8aa234a68c513a17c15e34c2d51d1b6cf8a98a721d350db15e48c7d099a3a39848a260a09334752b2424dcb28b5a7a2fea28c729a36c2f487286b98a694f14f24e4acab96528a5348a89d16e36c62aea50c4390751c29e36caf16a44ca0a7616a28ea78db2665e4c119f1b61b64e8b716a27c498a32e65149e9a213b13e31cab11d09147cd30d314748d130bd19e31d7311f1564b847c8998e4acb593b32c244919a2276454a094523e6d93217a4d85bc87869a7e5344583ea42898d128e2fc678b719653ca28db57414f284a59152822749faea50c13e5aa6a142d693b29a5741f45798298850c54ca74d42e2a7a5603f31c4689b2644d55f11d2629989091d22c1168e96e196938a999e0ab1a68e834d1d1f45789a91650c4c8cf2f453c5289095e9d829d1f20e1629094522a26cbb15f19e2d687a9a2a62dd1308d27a454989350af31c3e9533462d655863a662e64c8cf0ee2e66da4629e5b4b29872aa44c8a94527a5c436d3b51c2469e93114e22690b2a08b44ca38cf17e32c8f94f28a29c4c8db57469)
(k 9 35 0x6389e88726a15a8e9a618e578699132fc48d1b08f2262849a94322c4d45793d23631cd70b9a465748b93619d4744599613644c8e9511132f459caf23634c4748fa56344931232e6528528c7050aea50cb090711e534d313620e31c4d95e1a647cbf11746c26a5052327e6b86891d3162848391f2860e4578c729a57c4d91b1ae22c559960e22fca190711e1a68f87f136534a984d9ae4980fd2328e2b4b091b24e605131151132c2919515942822c52322aae831cb7087544938aaada23ab08d31361f44794309122e8a8a89a2246344259952c6674a79510d2ae8899ae28414a5d85d92228c604c7316554a989d9ae276a18d111722c2950f12349c2d4a129634d350d126aa681551d07131c5b89b21e23a8a95514344c1c49f29a2266891b1a649893895a3a65912c4835d2314624c528cb2e225425448d1515a54cb898e46caeaf217127652d1f23623ca196515e3122451529a14f2569aa1e26c475552ba11f4ec6088b29a2764c91528e2a28e89b2c218947c879472365ccb294d136454578b11513052335c26a1fc468d32248d94314f2bcae94d11e48c52a2e182999370914f4bc9b617917a55c578c747457d4711a5f468a825748b94335a6846d8a12ca5b49a991036d351a645d9929e575810d326ab893b0db534992aa064208550d22c834cc751490931)))))))
(br 131
(br 107
(k 8 25 0x3e82ec7d28274a6a3049e9691322824d4b992f2464cd1724e4a4af22651cae8bf22e20cab93f2762dc278c10fe4f95321e25c2764b8731565bcb19130f643c5d98624e4d45d93f22c48c9b12322647c4c88514249ca98b519e25c49cc30954ed430574b548c679492a61fc8788b1824fd4b15724213e9f8872c62428993d09d4cc2c46d0d2176a29960c532caf8529860a1174ab132246748898c5254a1818d632ec10d5305d2269f85291724654c4bcc34cc32c3a4c322c4d4b29891da1eca58752be26c4c9272525f82d89b23e094b68bf10a2bc4c84f12a52cc131c16e94857ada2149188b92a2442154126655c8f93b11a242628cb0da454a89272323b51b)
(br 105
(k 8 30 0x2522bc0ad4ac23c8b17e909865449f895a2a2ac8c87723e136a785ba82186998a2a9646c4ac93844a922c4998870bf2f44ac730cf1f4428678ee19ea6861a8216ea7843a7e1fc8faa617e2dc398872561751305252721c515212544a4908a732a4fc3e87728a16e23c9f94b28245a8e22d813321dcc78a72c24f4bc8e91122648c85eaa65b46596528217aa483889493d284ae941132304448852da594c71214d459490a4e2428d8938da54430d330cb15e9591f48c30c9192b0ba2fc438ac9d247c498b5a8a554bc9692c624e998752ba534a391b2264fc9111314d4dc9a92b113069264bd0b62262dc4b8bf31c15e5e8c713615c678870961747d031d2158cc313f1134dc9591b654998898da0ee4dca48852ca4aca093527e4584d5492c6488749352324a84d4a151517)
(br 103
(k 8 32 0x284912acc096f2429aa4e2ec4286d16a5b4b287327621cbda9e15ea38939da5a42a9432ae176a88a8a1e21e9582c49091f21e5449d9472da21caf29a276418bb2566589392b14a45c90ac617a24690a361961764a8771da2d42ecbd4f415e6589f15646d1505b54c2f49088325e2ac5d87d1321b44f8951da294a99152564d8a188b2ea52ca996328e2ad4513b12a3143f95329629c508992922f4688cb0ab2bc8d9261230a61cca691527a20c498e917626cab0aa58ca198e57421e1429086713c22cbb01222252728a43ca14f48c846a422d45d0b5544564279271964dcb99492ae56ca08ed2ca5b44c915276544af0ed0772565785a9261744485797629c4d90e15e3b51b0af15f49c9d8ab0b606749d230da1cca885ea3614a5d9d227611b245272fcc3)
(k 9 30 0x9383052f4ccc08912ea4fc1594d52b5140a14acc30f62dcb29814f430d171562f4b289f0fe2145d0fa3b4a695d2ae4ac8f90f14a2ec4cc6748c4d448d21136554a08ed27e1fc948a522e45849d2b2549e9230da59448986554ae93537a27cc08bb1275148a86722e43c8f87f18a4fce909b92b30caf055a4e1d29992b14ab6822c484af1534d4918ed0a724e2bc998bb2ca9782e9826189550c4fc52a9602f94a57c8b90f514bf015e9a8c11365b4a693d266575230ba55a9e15630c5cd2f15a2bc4a439093574c489e95d59454d7d22a28a2e697a3212627e97a82252252a294a1560a14849b12a2946893f15e30cb70b193622c9e96f2664ac558a52965d49fa9a15914a9792b0ce5749088b2ec63c2fc9f55c2dc5e965256314a58ab28a2ec8ca2e1424f4949370ce304579411435948c92f13d63cb995724e91a2610626a484588d108d534b68488ba23ec089095958c26cbd0af1367695d48c25e26a4195e5753b09d9235cd2b0b19365453313b1163994512617a25213e9d97e4842f490a6617a8d88c9da1dc91810c9f2c69789195e26a13293821c9d164539792922245688d16e464d130c2dc5f89393e1165794509593a4ccbd8b52ca5343498128a76845aaa2ec2da689454ec4ac6d0bf2f42bc5d9692364cc4c9221dc48cc7145256978a0a2a24222ca08912da48c76a7a14151c504aca5e1a4c49214fc4bd1944ccb))))
(br 109
(br 135
(br 140
(k 7 23 0x256579661fc5853328e0ee9b98b11e1dab389bafe5ac4d4bf13b5942cd150af32c51c9d87f53c27657a3e12616661a7a13b5b459d4d3164f460a7214a23c8f8b10faa289d92b08f32c9ba5e0590992f54d14d184a986d0952142dd212664e42cca3a7a27a608bc8ee14d4bcc713b18634443937166224569212c28a84aa8a8989084ec8928a1c5350ee45c5784906226a3e8589821643687510a26a5143687d1121d4228b110a4c828c9932cd7)
(br 91
(k 8 24 0x4ec770a6508b10a11c44a8771a22524483f9d23129ca264544ed330af1429889d92314d4849894a0ed22a345132621a257a5e08f2954511f14a28c4b90615a294b311514a22c5e9652a25142c4972fc2bc99a6a1662fca39332468b84e84595e65850850859a6e664339392a29e8658821824186514a14a6889095a22627465912071274a29512725f9860fe0fe618571da4cc5984f595234c085794a11a8f8871060831c4bb08b1333a4951315e45a49e9621769c8851462621a4c1061a721a46585322a274890c1514d7)
(k 9 29 0x22a11316b1325792f1762cca9abe246398488d129e52ca9aae0ce76844caf21c53c5712e28e4bc5d95117a27ab386515f5844888930c5f8fe45c1322cc25cc122e454908449862fc7f35c1ae948911862fd451392522849088523e514b68991a22fc9d8c729424434ad22bc60a6229456895332344cb98133a5c4b09851da2beb284ba4213a9781c89126265c438971764ec59825459866348a10671642bc4912f5ec3458509a4dd3d0c10d2265450d71da53579048aba534ce9a530a604ca8a52f65943e96126215e34b1214a2ec609810975143e9122620bd4c5593125e4305452428a81c9950fa5945a51511f564a794514a4c5510b317a7491a05d96651cc08916245087113315e4ec768bf96657448d870c322a57491a7a1dd59316276aa8c3b321869b89592322e664a3857a7224499a9e05527257a3e0bf30c8914f31c54c3049da2e1c42ec919172244e45511625c48cc324245445d2f16d2c25349d8c14ccd709915917a5f849b121162fc91996067564438774ac2466b98e1864f4550b32bc9b8b7a9e132a3ac617e2cc6b94f23ea288a9990c31a45ad5d4c40d43084b1122644f95308935cd59c928e1669e8b115912e3f8c096d5344ad390af2a6a79450a11ae12e5743e91725627c9d4c42cc5d13d0610a4bd8c60d224c4487f1621ae458b31a228435cbd95e1ae4e4c72941fca34a535)))
(br 139
(br 180
(k 9 24 0xa3851d2b4c4b993f1731fc5b54f14a11a768b69ae272485132aa30257d450608bf18e8995f18651c4b8a72c62be5d8bd5ec4aca591b20c2f45f92b0b6936b9913292262a08ed0bd4545285b15f214a2a6626c7694d2e2484488890c14a4a11762cc1a4b12262b4484a5097214688479312f42f6908d11623045e92b1863a4a091529222a9895ea18c68d72ca20c19c478d15b4a384ba661d42ecab1552f4609711622fd3b03112f2bc3692b12b2f4aba3a29e13a6b8a514f65cb28a7976186ab899abe1765e85f936142638b19732d662c4d97b2be5783f9470a131cb294517628a9c844955276998af91d272aba261ae4c48a91314d58c9d95728a2ccc1850a662e64d8a70af2ec26cbd50cb712f27212eb691d25616d4e4af13f2665e94314559423a254af1da5154b0a531c27ea68e20f690a3215a0961d49b11a1948c8890b62145889d1562ec9d88996e4ac4fcb31130fe26c488ee09b25d4911d29c2845389d15a2f4c309892221c898591132cc5ac9b1d25f85981b8ed26c1a4772762963394109d2c4c984e4772dc50ca717e4ac53c2fc59aaa534a192b15629cb28ed46c3a5152bcd3)
(br 191
(k 8 21 0x2f5430a72845b88527647c559730d72fc2442fca50b991f1cc5380b2364ecd707b10c35d430972ed3305b2be2449d8bb17a2b4558a512e5cc5f90e2864789d8ee14e4648f8c72562ac478bf62c0734745da524e4584d72cc45425ca496f0ce9988ca7617a5d88b05fa662ec5982aa862d86b8fe2563b88a83b8fe4751b30c28a50d3932e274af86085f93a22c6ba5217eb68b294d1568c83f9322667485f92216e22c3988ea3263a261862aa8983996e16e5087d25617e639430c329c46450a3a2261dd1f074a26599a698a629f95f2ca53c439570ce34c3f96b0e64ac1d4c714a186274448a528a474688b116e53829d1d17a22c3990a44c3b8bf13335c9b)
(br 70
(k 7 19 0x7f2cca12bd491060af29ea491e26c4c54d0895042cc2bcc3664224a4a7617a488cc85d9ae2c84da8a050a924d4a29862145e8d129c2bd212262dc528578a51135142dc514952ec264b309923c2bcbd05e9229885d9a21651a4c14e4065184b70b729c5287d1165044486d06130c568910a7264428618af2f4e9)
(k 9 32 0xce59c9b94f1761ec598baa3e0f66988712e1169d89991f2dc57457a561a68d86987f25e30c5b97e12b4d4438730e22b43f94f15e2fd5716515e4bc62d4b14255c4893127668c8f1331a64d8388a10d35249085b8d22665f8d11122664d8524d74fc5b44ec1fd3f5351909d9d28e80d5334ac0af0d4d316e2246ba3626629a8ca2606a2c444a8a1a626cb191d10a4dc9591312147ca2a52ca94309096d28a52c99a32574b094110a664988390b20fe10e1c4af106574458854a4514539752da22c428b32364c457a7226a2240c94f2624ec369330c61a42c93a09d654569d21165149591b15a55c9d8c32261864e8b326425c5b8618b711e6385b95a4842b4af11f2cc484711351fc9894f2842b46894f1865045f84a8e2264bd02253513a2b44a99911e215c11312fc4c8590591c450ce90da15a688a197a584910d711e2fc5989d12e2eca28b6a7626a5e8a79192dc48d1b1394cc61831cb711e2fc5988c9762444ea261d24e5370b311929c898bf25e958a7935176266948ad13a98b562562bc748bf0d21062451f0ca5844288d8bf53c1ec7d11f0e92851d1332f61c448a761560aa5b91246444ca18c314e2cc9934c610294b7075464af0ce1b45da72524a092f0fa35cbd88311261caa97326a3f89090a474ae83fa2a0c32265792222a5249d11523a608749472ca244ae9992825b4a491965444c8ca8a11911e5789929220cae94517e4582c53926c4e4a707308b30c4e93b28a35c5f89aa4620d4b0295572bcc69194ac4642bd2b25c53c74983296534a38832c6474b692327635c9b92b13209157d3946c46c484a79872e22545595e29e3f84aa3a2364c85b0b319c36857af62244e51319346429d4514513a15e9c91514e46cb711b1224744d8892325eca29630af4ac9734c77))))
(br 154
(k 0 0 0x0)
(br 141
(k 9 25 0x2dc7685b8c121c978990bb4641665196514222c9889929455476aa225c2ca8f9152925344c9410992fc3f8aaa521a2654348e92922648ca5e578af8a7a3e29a8c8aaa762cc4b8a89964dc7d1572324549e86d29a32655c45a52b680ce3fabe488a787f16651c5b94e15e2fcbc87d1224c47494927229c594aa87f2320ee264498895344653d0bf32c2fc8a922979892da618579311226148a94927e4ecae96d1062cc52a460bf0a14dcb714e1f4578a31223a4b69894741065b85b51f3b44896326222c9189727e29c8ea8647cbb156122658b994611f2ec410a51663f846aae2c42ecaf242112c28ab8ee2d24cc9c92907747c9096e27e48c9d89927263c988af2feb385b89d976264428c11432bc5756d242246c284c8ee3285349189124255c578694fc749392924a41da8e891246a193b4f4524c3053ae62646191f182474c2a6e27a164544b99535a4489210da5252f0c31324bc9089115d184bf0b114e26452a3213d4a4389852464ec8e9511561dc97860a322545286096223a30cbf0cb4841fc458af2322c46096ea385089927a4c4528b89820625888c88a1c4464e2a421b42ec951236144e5751435743b4aeaa21da4cd1f0a1a7632c5793155422465a3a2325f92f01ec9d65c4858928247422ca508a23a4a850b322baa8852af2246578b10894e48c8c12dd4f35c47c2dd410bd26410e9b94716e1fc9097e17e30c9714729ca994d23a186998aa8fa48cd3)
(k 9 26 0xcb97e9d89929a4e49491d2da2444f8949ae25255c224748914fc618bd0c327e6084fcb72d24a4498a51563a51d1fc4cc09d164158370be10c2786712a344a38a51869996e9789f8bf25eb18a182f82948935c598c111e11e2987d47c23c2dd1f4bc1fc608ee0871dc9f0369850ee30c689990aeb68b61aeb184694313f2ae978a191e2ba5585710e4983497a2fcbb0c114a3444387712a264a78ad19651c5e85d97e8c85f8a08bf2ec2fcc122c23e528c30fa2144884591f35c4c8b10c64645e8a11664cc5fa6e1ae9493b17e584be9752464644687d1d23448aa4247c4f5391215344851d15712a5ec688912869788ca562724a49d8bd1a24aca7ada2862dc504610d217a8c88d27223a909150612b24e4b69a22321fc5a5592624e4748990b68fea08a091a272b289d0d14540908c9da50cac93115a264a7a7a9f95e24613222c3f89d0fa3b4af12f1cc4982452f4cc439361162cecb8c30949411822b54750c30d150af35c4e4990b718c2dd7b08926c2f66096329e2ec338af4bc48c22d1d27a4542dd212564c4a395d4fc514a194722a504a788f17627c558af1f45749889fa864a48a9450a535d6d17326e294a39570c32dc5596d4cc53c8a91d13d4cc9c92128a4a519021c612ba5b9212528f98e1592f45889ba7626e4852908b2dc3984e8bd30c4a5650fa0874ec509da2664684f93b1dc51c24411a7e6ac9094f08f63c8a89f11a4ed230a3895a7a4741f5210994544a98e2cc4e8b117e2729d85b9762427695e15e2769f93322a5343b92357c29ea08a7a3a2bc9d8b709f3b49483ba424cc4ccbf47cd3)))))
(br 105
(k 9 30 0x12914f0392fcbd30659c59a6e4ec17e2e89d8562344d98f1660723b8bb05d1fc21c3f07b2f41754345c4a4cb0a3a564ec908b12be2ac3d8630bd2fc3b8b32f659caf11716731c9093347c31c8f09b88b0af4ec56919484b288910a4f49c88f1174a44ecbf282142638cb13947c5984851710a47cbd09ca76464c39652c650c8e96b2be5649e9410b3514638572b63991b22a4ccb706198f4a4a09651732ca504c727a47c45d6722a4ad270b705a4559d25b88b07e464c585b17652c3e8911368b93d2ba16e9c9791120b111a49c639d22242e8bd5045fd591172653f02789da423b8bb29649caf18a1f45692b08e2443688b0a11064f85b98e13e449191330ba2f85b96626c1745b97a18e4ca2e242ac88f196be88c85e8c20bb64c478ee1564284fc7732c53c9f96e16e2449f88f4ec614184bd31a53cc09590c76540f9150822b21a89c9222b22c8b112a57831c9f15e484bd8570fe2cc4d94609f5745b8a329e2de5e5ab0d22bc53d4332a3a49493147c11f32d3f26e4ec9897b2c250c3d89b2d628c6188b16e8e89c81dd172dca385922a15e9b8a30da2444d88f0fa22c26c9523430c5853727e9e8a093d1165ac4892118645d270cb4ad230711212c44884d8af302508baa3e2ba2fc9911722445c9ea3215e22e5f89f21427c5f91e28213e8ba4e0bf4ec4ed3f22c166b086111a28ca19272363688b9195942cc2624fa4e19ccb1594aced)
(br 107
(br 135
(k 8 30 0x48c4a93d26a4d4ad9733125a4771862424e49524630417e9a9124f53b2ae214508b4926242cc94b132272484a30ed44cbc8e909d97630c9aa522464851f09332c45d33054d3d2344993b2421745885353d50c4a52704ea7a5b848d3d3044f4411211c448c48c6593b4f44a9d22421daa6a3230a528264ed2723a561133121464bf14b09d16a4e451a7630499851a3e32c4ccb11190b555c9c97e1343b4af1392853508aa46162ae8ee1762744c93310a0ee8d8a70e948c50a2e5982551722697832c4989514a1ec60a4612262919121142618b293354c439130c31da45899a2e14a2443687310623c538a316a2543d8871865d84993547cc7)
(k 9 36 0x2d86348c478a10ba2fc608b510656c528bb2a69f85d9265c44a8768f613e5192923618a3b53b11f24e5582cced2dc2367689116a4584fcb49da2c43b49f1694dc2d57923e49c3b9391233a4628954844844649d9da4a53308b07f2a6599860fe2856b09d0b224c9993f1d2242578951462429c8388c213a3489108b26460a8e1320cb55cb9a5227c9c890ac219422ce90eeae86586d2e29788908c95625e9f8932e25ec3f893996266a188ca420ce618529432ec4bcc513f1962522e91625e25245aa6286ae98e08b0ad9232ca3b5132bc8a9352925142bc95123244ae9561b46087f28616249c6282bc491224a93b13a09b2bc2bc8b48429c558da0771fc2f8cf25e4eca18b72d42dcbf46c1cc2548995e4bc5b8c10fe4f851c2acaf14e1fd2317e5fc9788b07e23ca184b31c44c464c747c2ac44cc72369980ee5aa365844a860a261366383494e2268c8919620f65f84e96e1d2464cf0b747c5245a8c705e1044189923e16e8c9612769996615d16216c0ba9c9221569a89da464748a87f1661b4690a1a762cca2a320e45a4491352326083489d1228f8b088d12a30ea28a713650c6097113a2728d83bad25341a48b1694744d58109d8ee8c9152244848db320954ed331150954d412ab3a461224591f15e0ee1c89aa5e12c4cced123485491671232bd2912331cbb04d9421dcb089d0da11e458b313e1169d8cf1211fc4bc4597629225e67a3624219e5da3216a5f9868b951))
(k 8 29 0x51a4e5a89594e2547691724428c7326e2468f8472a61ec298659062566ad3b2362dc5d8771594fc2364897e26234898a8a2cc189510ed051a6a9191716b0b345c7685aa625d8a707734448d270d146ca508b0d12ccb69650b50cb29c9b92b36268c599951234540fe9a9a22568c9691354a4a312921c74865a5e25e4994d0cb5e448d17087135254588e92ec2ec539593b42cc4ed3d14e8d95e05527c598a50be0b54ac21c971210c722cb3122224a10552562ec5305d0c44ec9595e252bf82ea6e16a1da3e89111217c9b882256538688a597a1eca313722e3b51b033ae646d2f0550fe2d4314911121a48d97e09161c5089923250c9785e95158c8d85187f4a427caf12322c1c5210592322e8b332cc3)))))))
(br 131
(br 148
(br 82
(br 170
(k 8 25 0x242628e90972c45a89b0930c4428d21260c8348d715a23c292ca4ecbc85ccb718a30c9392d27607a9a8348ba332ae8ad3bc22c510c327c27c499270313b45a8f71761a4710c31761a81c8458853a49d0a113614275846ca130c5d8fa1862fc388b518430c3bcd322e3cc438b52645742565387d4842e87112f13e49c5ba3e2868993b1214d43acc51da0ce5d88b0d31767b98e17622c588251a62d49385d0c21353dcc710a4486b8c712734c5a88f96e106224bb0c726ca904ad3b1ee4e8a71de2bc508ad1d61866384e8f7484484931161fc2e88708918e5a8a916e46cd1)
(k 9 28 0x5892f2321441a89d09a264348e61163f8a0a4a2840e6688c20c2224871530a9224830bb0892a42515d0d25a84489f32276827ce916a724309171f41fc308ae96a638438ba1650526890a459e6588090320e426c6183927c2091f0b64b42a85a8af0f74d4798d20c2a2e349a61165d87793a0693bc510cf0c33bc99050b0a938504ae84111e3283298a136938cf13a264288872a41a42858526a6384d4a922e2e85488f1e645c618a717e3a4509652143cca38d71763082bc288490c23e87328a1fc458850a12d4548b711331c2e8ab09d3acd10f450422c45162284ac8d11da2bcc888511f1426445a8551a217e574610ba22e3483e98e3b45452505a9852844c89b0ba49468a8a0c7514851730a1575990832a43d34a9586151f03e8b5226094398f71d2348bb13a19e31c4e90a4b42e865152322302349c537a5648d8652ba4d5530a10d434d2715d30a0ec5d8871161a4610a930aa08bc9621e87115e90827c8ba3e484a69131862c45442d4a923634c93116256484e90a95e4184631812f2674ab91f1562d4a116d664142a68b71a6544939792bc0ca54a760a122c1c844d412b25496d33a49ca8a5a2e6302909850fe2fc59d3b16e2424284faae664614af1794b42dca93bc2a48b95d23e929650959861042797914e46c5591f2420c32fd430ba21c3f8a12260ce3dcb51160bf3bcaf041234548b71d668b1a03a30c1a68f8a11326641e86115e4b46898e23e224bb10e0e25f85d022c8913227d5d3a45883091f0734b457893484ad))
(br 162
(br 117
(k 9 30 0x14e3443388b0fa2244c8b50890ba17a3493d0c2142908458fa5884485d5942855109f23e49ca9841a7e43ca18d311f3cce90629de2845257f30c2c4998d345c22cafa42524b11da116a3858a6a3445ad171894ac64c9b2864ec08b5ccb156422c9598e18e21e5b9de162968a68ce0f351ca18d34f427a4d4b12d42243e947544ae8778224ab27c2dd0f0c62ec959431a618a7989928e74851c834cc142048d330dbb05b8932a2a98831964ac484589e6196339430b109f3a4908d12ec575590f34b4638498459e66981352117a61874a6628e8b89e1523442d4831473bc5389f8972ae2d4ac91f4ac2d45893e1168785a88b35c2844ec931629689e8ab3b454c284d72dc4fcac9172ba19c4b8c327a5d850aa207d2ec458d71de2dc448991a67490e37609f08e18a8cab247c4f54721c1b4b10d15940853531245cae98209e182ae861a824aca39431a61a66385e9d21d25e45892161c4acef0bb28e9687993f18250c9692126c24c9704f292454878e91a6a8a5e14227c5a84597331c2acef162614304bd21e17a2acb70932ec4acd30d31a2b28699964b435c878f313e3445d92d48513)
(k 9 26 0x4d4b58ed086284878bd15229c778b728626656ca994326c9184592b0629162245a8d10a22649f16218e608a10b71962466389315659c33891a562fc58d2f08b54c42822c9f3049b045a8e4ac5593b2a655c978bf0cb49c8790e17e2ecf307d17a2ed1712f09b304ef0c71763bc798590f619c7686111217a369331a2968428bd1de2dc968cb2a41966892b09b17632ca992f1871ee55891a5a1212845d8ba638b110e2a63f8638bf9562ecc10bb45c1de49b0a15245cf30c71822c4bf0c71362ac58ccb17e1fcb51cd1310f2462accf0908a91de26c5e89991a1064c9230bd45c31d651214b493a26524484f326a2425389334c4ac3e8832262ec29cc10da176568798e214e4283e99e147284b5053ab24c8898c13b42d47689318245c698b70b73bc871591265ac2c86d0d23cc5d8c11da08749c498c14bd4905e9a629c234bb3143046991716e3bc890678a39a63cc9090e9a8224b519e12122cd31de344bf05fccf2c61424998e2dc2c8b1a664fc8a98d24e554398bf15a51c5383897631429c5e8bb25c27cf30c7135224438bf13e51c939512d4e930c50c65a7e2ec939510fa97854a7a2640da5496218932cb7016ace4cd3512b2fc27ce909f2a650c9992319e1fc589ee1262844598209f11d130cb1e65243e93529e48c58a4213e3d84b8c2182b287b88d0ce26c4bca92c623c4592122622623c930471263e8658fe15248c7698a2265f8658f60f62342a49323e1847487d2ec2a4c131c4ac224bb45c2b45d8c11966189a838a421165486598e2c431c2ac6392e164508b747c0fc6d04d18432d650ad1424f85da2e5a8619331322ec8f8c112345c25e549e622e898389171e6908614b4d7))
(br 182
(br 137
(k 8 23 0x21eae9ee2a6758918bf9265a45f8af4ec4f5232c62c8b4aaa17445422d0f2c6a988a8611765698e21e4384593b11eaf8f30f713e34c578eb51c768a095d25a304af85aaa62f443cbb2f648c9d8830bb3dc2b43e8a9b8a63863a862fc59cc308508d574f33441062ce6593b1046b8871162ba74891a5a2462e8851793cc578b164c3ac5a96f26e2ac4584f9ee31c2d4af1472fc5549b1a658ca68d5a362361ae54a7a2d2a08a68b4a8e43d3316916b4eca093326e2fcd14ac4eca395b2820ba9395d2364cc19c8d87f2fc51c8b12d3ac174d315531c4b5230ad15217a344a7927246578c10ba46c51ceb43c30c7594d1ee4cc8d9154acef13324651d17)
(k 9 28 0x9e92b32caaa6a5bcf72a226ccc96313b4fcaf1356b44fd850548cf2bd490cb15213f26a659622d4a193323643c9ea4e57421c6d087a4e5e8c10538879ee4f4af19e4ac588a797a2d49986d2ba224bb33c659192b248cad91b1822f45388f2862b44289915654c938659e66888d93f2663cc919d219e8b82b4af2566388d92b3bc54c938bb22e3cc9997e15a21c5d95112622c2bcf32566988782147113618c3451b2fc43c6d0d160c2bcbd0411591f4428ad27e58d1913317a2bc9f8c513b2b26791b2869389d89d8af14e524208490da22c5d92b564f301895e4cca184c8e61244583e8c22b4428bd18a224ef0b51de33ce90bd0b51d2678ef18a0e25d8ed13c2f477a7a24e2d456843ace46c959150cf43c2253d15414e7798213a0a19322acef1965f8970b520c2085a9d23045d8f31a45643bd2734c4d5230e945c49cae91515a554c730c2d45895d18a1b44383888918a6351f25a26c879330ad24c2c4cb2361825d8878d223622c2d426ccf0692ec11e3490e27c264c102d54cf708704a5583488daaa634b12a42c4558bb1168b84d8ae8ae8d2174c69522d4968551e69e88791730c1e68c91f2a21fc9390f2362ec5a91715e5f8968578b527ce903491215648cad0fa27c8b8c30f724c1f45a82d15a13c659322fc554c5182639ae0bd1521944d94d13a0644796223eac86293d13a3445a86117c4ad510bd152224c685b1a2c884b4890da564418aa2342a48521e1c42c84488c8169621084111f6341320298d2320a82a8b20cb15147ca711f2f47782c98611c4584598a26d590710931548f09308b4f4d70b122e35c22838a1e2d442aaa1822a45d038b1a13a11a54899164ed21c4d47d0890fe24c4e8bb13b314a488f8992c4554bd0428e22344489217aa398d0bd43ca885884c98631cef3a4eb))
(br 172
(br 117
(k 9 25 0x388bb0da34c29cc719610e5b86596527a20c4f84724c628368b208b21c4d00a08b2dc4393a11650813caf14e4845b93d1162ec5e89d1d42a4ab09909a2746284c8da0c47488f1424d4b102d0da1d44180d17a0a65083a8521141b4d100a2e8749860cb0645cd1f08b4f46994313d44c61874a6621e938ed12b21e9a82f48745415e54a421a22e91a2143cc32d2128e53c484ab0b11421c4b70f33b42bd2b13b16e998659321323b52f05e90e6185e89918618a458c11b48c8769150e23049986d1494843192b12e30c5897617a49ce90e909b13c5d98e18204d284c311e50cc396b1620da2389b1061629983da9e17422cc5156778968ab12d4845e93318e2ec76a263487785387312e4385e9d253c2f53322617a5884293312e299350bd10624c398cb23430cc70c61b429c9a93e10e688998ba1a2798ae92d1472ac4d88313e28e3a8650da142468b71132de4285d26a3448b0d12ec304ed0c512730c4186d13e4cc2dce90690e45d8c108b1c4128ed15d3449a93a2a8a98ef2ba4fc958852aabd8548e653c1763cca94847492d2ca5384e9962aa63853936196388618f320c2a43bca12664f89f94725e5349d91328656c609330e24d4c891a0e943c5091f28644cb5853a5a9e8608a91621522142e933284468b298a26d2706197a15e428710da3cc4acc71762744f85213f2a46089d0ea234c688fa56182639532267686192715525a9085d25e2f45484697615d21cc10a746449d1334441)
(br 97
(k 9 35 0x7130513057a2650887a462a69389594e33c8a84f8af2749a86889f12631c698bd0b232c45aaa5089384a55c469cd12d4d434513302256ae8554a16d48a8bb19e1c52102b6779270af27c349425746389b17a9093b1162ac798bb27a3054904f0d20c876859116bc8278278b24d519045897284284bd26a2ec4689d2321b4c50bd09304f29c524bd28467838af210a688279da3329a8bb0a127444d6518d4541c5191134f4290a38b224c368970ea2342bced1762748c8234429da1b49092d2a20840b29a84e464778713442bc6289314e5941509d11a0c8209821424d43bc8b13649c6596518a6448c8bb10a1c4ab86d1da3484e8c12dc8706293e090a925e4cf2847685708998a33cab16e4543a87698213e2f4468850da538469762483bd0f14e2f46395b2864cc658d313615c49c49c8733c0d243a321a23a83aa2648c465151564c83bd471474b4b193f18a5549586d24e25651c42a6618e4b84f9e62ece90aa83ea6a1a49e99925622c44d5d0da4e857a2a0fa6fca70394842485589f21425cc503d95e698b70991a65e9491273a4bf)
(k 8 30 0x1564e8c53cc48ca918220c8794717624e4ec09a9e9d9872b6b9a6a4dc9193d0f33a43cc970521822a89393b3dc55d4710f2464bcd11232dc09f49ccb14e3a46888d27a1e6c1a7e0f349ca3a421a22767b97a5782bd7354c49c3dc9093d13654c4593f2a249caf50c3449397e0cb484ad82f95e2f43cc9934c4ec9189313e2acc70a9191344aaa5628e7782a8971de9995d0588a92d6909672562f44c8ab17e50c5fc5d93b2f616eca85f8fa50c959ee1962dd3312149c2dc459de17a4cc959271de6989b8a3a4228e7794317e24e968469263cc768d32ca5784acbf2863145092715d34c798cb4f42d6344ef0bf574b28c52425ecb19271e6a98c293326e594969431de3dc9e8a9aaa16e2a48c9271a28789d91e0af24c3a9062aa3f8399a60fa5d98e2ce2ae1e696aba3bca98aba56554978ed22a26e9994326d13)))
(br 192
(br 52
(k 8 29 0x831d22d4449530ea4cc8a92523257c338c50e92ec22c8730c8dac60ea6588da1e17a5882f4c32929d8698bb1b42f49d87d136174769251564d45d8c72fc2ac9d9ee0b4a762426991724654cbf8c714d43caf2ba5489089095e3dc9d9e6186524ef0b71194f49d89eaf645ca19670a6a8e29a6ad0f23658c8a9255a42dc2dd3d28659d6515d18e3bd2309698e2e89d94754c22c619173cc76a2616a12127e5497f1124b4bb0b119c4f4ef0c61b424c8b11331c4f4e92a60b12dc778630da242a489318e3b4750bd13b2c460cef09e54c2e850ad247c478c712c14e5488b08716e29aa995e16e6589e98622a9d85e8ce878878e95942a48982a4a1484f33ac0ba2844f4c513632c7b8909e60a655c41956548388f61d41947d09f9524c832d2127a4cc96a2615226c3e8411b4b286297e17e449151213a44642bd3509924c7684b15227a2e876ad231444cbf31c2bc5488717e2ec5b8c612e322419692c4d7)
(k 9 23 0x6542c4908a684b12648c6b9673a415e778a154431ccf614484a6ad24ec1d67781c4e92848f855a76624a88cb1132f414277b3a1d22f4c55742e86b4758d726490a6a3b435a4ca4a0498ef0b274947276574918623b4929350321454904526a29e3ac9d9250b21d4711de14f1c4bd17e28e4c8679ae44c12c5093512e2ecf71133b46285d12435a4ca32075b3aae94924a2ba8a8b11da1869a8749ae174890591f47b9126145388717e15e7486d06d2ec2864486d2b42285106d1c42b4d31671ee1143a93a0a49424e88508927c4b8c721e292579de1de27e3bd492c40f4224594d44f41de3a8c71d24d44e9422b40c85148415e4d8d318e30c4b93d0b229c8c8851425e82d831cab1762dc9089b1d62f465afe24c9a83895e18e4d42e8872922f5530351da1ae29a6613b3b435d2133c2749696218a18a214ed0b29e86783297610a6593518a16428441a2e228ae8f727a5395220827a5695e1865a89d0ad0b2274f70c321410e30c768f30824298a17458850c3e8923b44989d10a5fc6293609d2142d4c315a454e906395a274289170ea5244f84f0ba3dc5894f26a448a188908e2a63e8d305e93e5a84493618e1f4c505e8b242846d533a45749d0a697a588aba2e09f0babf88b1264f44d8c31a610ab492d484136909e62ba4843544c13e7b8ae87109f3dd1309f3cc19634c4984fa762dc5921c2ac7d0ba2c451c799d209730cbd15b0ba1d4d987d10e4eca8ac615a126899360e626c61887224a10898fe142a19693121165b86398a0b2449192a214227d490b50b511238a6a13e3a4b4951292114439191424e87b921144164328754f4332508af0ca144678b717645c630892c4112458c716a5446d35c55))
(br 202
(br 52
(k 8 21 0x11313a9189389643cb495528e908eb1da0b123cb71172ba6b8539260d330d2b12b15e31eaa98a4640af48434d2b12f266b495725a8991927e27e93846c978ab35d490d72562d46297b23245c998d35dc464c891315548451d2f11349421d5d0934f4eb09b0f32bc538c510e4accf2a48f89faca1552ba54897ad23ac5893d1d244c9391916e4b45f8c32ca9d82ad2327e454b48a917e43c9586b9766249086192149c58c9585d17e698aa8bb3124bc9e85da3249ceb1ee2aa5a44ecb724e4f49585d22e48453496a6617648d3744cc711b27655c5788995627636843cbda2634d5d30a4543a45792124a55c8992f3ac5bc2e9a14f430c3acaf24246c69aee25e2ee7593b15633d2d0499d6234588bf19e714d998f1a64cc8da920a12bc4b8b118e33c7b8bf14e142908759564cc3e98b12c4ec9ea4613d44c61861a5a4d89090f49cef)
(k 9 29 0x25630c919891424dcce9531d2464ad9413325444486d2f233aae8908b15244b4ed1494945253b24e0eb4fc5cd2123e4b424a75af2232a48578eb4ac2bccf14927ea88a496919d5753b13b3dc48c8aa4e4f8508b1a5a4644495d2769e82846989e4fc049192820bb44cc50e923e568ce8824ec58d491822762ecab92b29234cf71412926b8a0949174615270ed0ba5756931c30c758b50822844ac89ace2269385d9ee484d109f18625a9d85089d0fe0fe305150a124c448e927e3dc67a8e21e998638a898633c75a562d24f4a70ab1265885749991719e62a3617b292292618f751c2e9a609330c24caf2b4544ae92148c4ac9b17f49cef063ad622c5a8cf1da18e7b84f1763ac485ad0ed282555130852fc142ae915282484e916216a22a31ca128248c5d0b5aaa8f89d8a4942928b589189f284628bf1624ecef0ab2a21da29c749862c4274cf1e658c6b86291a10a8c91f176a387585a88b0ef27c8c9631ee33d470270ba2344c86335c638689da2369385245d15151c608993cc1c44288d13222650a4614723268a761ae049285492269282785d11a2d4a68991d2524592bc1c4588b51822642c85091a2ba628a4a32292b18638c53a43bca68bbaa22a2ae8a123ec28b48c52143ac8cb1a14d13e779855e4314ed07793a2ec4c8a11822d4484d118eaa9263e8a9))
(k 8 26 0x12115543c9b8f3312634a09232be44c9397a4d4d9865a4e314a089a8b23046b8aa95e2644489baa22aa589a112148d9d0ae941674908b14544d4ed1ab49453ce92322aabc865865a26304638cf12e3dc6b8a3a361d6a9849a7e1daa091509f54477919068aa2938878932564bc9b890a8229e79849a7e22693892a4628251c8994f454af63c6ac2f493aaa3a4a18ed2a231e8a91924ab186ad5d167544bf8cf2a635c2f53f12558c50d1714331c51d792320f693a3e11b0c543cae9b1554938aa9ad27e22cbf9c90ba694b4aa233a919891ad0416245a8eb4d41d646d5d494768c498d4542f45a5352c46745e85935a48ce915b4653b)))))))
(br 138
(br 121
(k 9 29 0xeb25e4842848986196a33c748bf1263146085a9ae2b433c484bb47c2d42d5492da564a8a560ea488a4a5a408314691d25783ac8112232c478ab18621446858a321024e8590592b4449592264d4628da0e93ac992760b52ac4d8a71a63ac9985a8af1ee244cb03b892588990d745c2bcc109944c44cbb0cf12e2b432cb518a3045d8629d654d3b09914e10e75893a424cd0f0b511e2263acbb14732c174411422d66289dafa2f24fced494a90a09262645653314e2d46184997e21c2c424ca94848b91324a5b4c48d72a226d3f1623a4469272d21d649d4905b4ac45ca72422b4508b50c32642eccf0bb09135c538eb15a54902186484a084091253ca89690549129287496a1862569d8b12422b2a0a92282162b5a2e0922b22caca26649849c8110a2d43e8a10e22b220855186228ba19d23e33d412a628a9591711f5b445c991495a42655117e76847897a428c85a8539d23dc5d92f0e92b23dc2e98a1d2318489420bb21c7b8489422a84c8ba93a25c5a9490b52841749114932c7d0c31ae122508a716a2084c8a11ee4ccb48eb112c08ac8a91429086b8878f717654d3b2fd3527c232304584af1f45a9892d245c308a70a116a244174c131229cc305d0508ba3a945276624b29355241f42bca70a749c308a496a15ec0917276504499452260051a4a9003244b1061a322bc292578b234cbf07118626cc2961092284990af26a4acae9450af49c4bc9b242184538d33dcbd)
(br 118
(k 8 27 0x14912d26e1ae9795227cbb07595227d350438ba5795305da92958a70af52cba87596e15223d590af0873accb0b51191d64acac95232c4113522e4ad1b163196938c113325661826d2f1966786b9591325a4a98eb093a82464b69692b254ca944c2345751309b4ac6788113246c659273dc102619131961fc5d8b50cb264609432762bcbf15e4644191b1564c8891d647c478a116e3045d949186232288210721f46245f92f2262e82eceb2044644108950433ca909912b44cf73442767b8969d64cc6089919e49c35cbf15e25661875aa60ad4ed0f0bf45cc7)
(br 139
(k 8 21 0x3a45fa761861867499e59c8d8bb13652c588870589561565f89f91b2c48f92b27eb19332be0925f8c72ec46d75081256a5848a5e25eb085251b3a446c749866b830cd728a90846cb19aea783f9de1862247496b2924d4a785592b2962fc4486d1024fc6094551c47cbb152698a29351a228a908410b5162654959372a618c90a9210e968605491a6a089ab3209a0dc3188f1764481a54725635c5dac224251421d491643bc448589a64b454a66264104c30691322a46b92d2761052f0be9864d41a4b718e2243f8c53a4eb)
(k 9 31 0x1792a6498a0943505792c65ec619532569d84094163cd88a08d75842ec9295e276348514a932c8f8338cb1a653c758bf362694c69b53a25d45797a2ce28ab097b082b29a135a2ca5055d18f1455a53d1951526346b9ad3425ecaea5a0d230c9394128a53c8fa4227a484b9a8e145276574b28d135a56d691955ac2a43916253ca193f37a4b49e97d644242b99791626b49d965133204514b29a115e4ed6927a4b4e91790af23e2052533a2b42c839a426447495d27a4b4b2b321a25e49f8ef0b4a8a34c57932a882f4b997525a35c4f8a91a252c9095113f4ec3bcba92d24234c691131a6b4b2a32cb2a3207d46443c5795326634ca1a7e176284c71d23bc64461afe18e4ed3d0ef6342428ca8e18629d2b13d21ecc83bd2158430c1645b1762aca789f13d4cc5389b0fa124b98638bb1a626c65a3227a75850aca1863bc698af06997330d2b25a44c8c87f2ce53d910a747c29cb72f41324ed3323e34c7592b31e29cc8952ac861c5f8b714732c9389f0af43c624bb4ec4acc3aa650c5394514534ca095d2660b597a959912761324f88923252449c87b3a1429e91b13b12ea184f97617e5045d9433442768798e0c724e18c9f28a5b44b93f0b52ec9991b1a6748a190f4844843a4cf51cc314713e17a5d9452a64cd4f0e91512649d8b70e927c17aa49533325a44e8992825889db2252c1225ea7a09a4491909f564318c70211222dca29520be4ecd11474bc0145e8a91224bc5b9991046f4a28579d2264b693d09d564998b14ac4aca08c32b20925d8248a92f4604265594ec5b4d109f464590bb0a7605210438d1274908438b5132186209192bc2bcac8a91745b95143ceb0b10c331c5cc7307d32c31c9309f186a09210c750c31cbb0f727e5491b181292584b489d09d4853303198e3ac6135d35))))
(br 140
(br 121
(k 9 24 0xd213632c30ccf1762bc9691f2f4688730b135c47c6892d27a30c870d125e7588f94a1d62929d857a4e5349792d27a768654b129630cc58a518a1f49e8bf49452c748749d613e528ac9863441f52f0b295e4bd0f0c14cc27c6b97e1325e93d12d14a2967581085d8da878628fa0973ac6088b276225450a54cc3acd105911f515c525413a548811820d243cbb0c530c658659ae15e35cbf0a92f430cd125e17612a628ed26612c3088b1a27593d0f53513302aac6be8af31248c9695a2144a8a92be52ca189b0fe24c589235144f454d9549c4cc7d1455645149694a16a8f896a5e2a6758b79451ae2ae528851451f4ac89313a32c4f861ab612e6885d9d6a685d9591862944594719e014108bd28a14a5d46116a9aa4229a54cb993724e494428cb2ca27c7693b25a3151307598a524a3923096a8e9096d2ae50c3ac6ba6629a484a5a6a1a62bd1f11f0e95fca98d728e5a54f0bd25a17a628d32ea52417d1f1ae4cc22d4b51517)
(br 118
(k 8 25 0x5d8ad18a2744498d30d2f0c321ca394f2b252c4c89192a2fc9f8b691f32c48cac8cb4d42eca90cf1a28d89f93345c58862a2607125e5492332a2144489905d8b51a51312d1b42b45514d25a24ca512e0932fcc70fa2264f831c8130c5246393629a15e9aa361335b41753d226659ae12d0954fc4fc872261849e8c7099b2a2269fa2e25a4fd2f2a25d92712f13e4ec428ac8b229c314cb1490d429c7d15e64c2ed730a730c2c42c8a92b42c44fa3ebf8568af0d23144bc8554c14a16e27952152b685293e13e2a89a8da1f424c4f88210e4589792544c27c54b1a05d4bcc735c1529d89a93e35c9784f9a21a24185798629c4fd1f43ceb)
(br 139
(k 8 29 0x2861d6c18c32a65bca58ca9a62ce899654b469861162274b99432da55ca994b30a145205492d258d330bb48c2ecb289d38a27cd0ac26b433c3ad1f62414a999755f42be5852d0b26b4458c32d22b4ad97d4841a65fc398bf0b14ece285925e2bc438eb2ed3509db2a3a85d9432963acb191353430cb99af2a62c49199b27e52c5399d1a658d25090a2634c5785e9860eb1864cc748c133e52cb9aca968b2a9a5d467867b321823a834ac22c4c50a2a3e2ec968c52c630c6789aa464843ad6f14550c33c8b0c544c4cc9b12d2dea692535c33c6294f1d247c9a8d713f4eca995b28628a918a2a4a25c7789f89fa9a4ecaf2ae266176618d34b435c47c439a61132acaf52d47)
(k 9 31 0x2a226629a18e9ea7629d9528e50c2a4cca26152266caae62548f88997a2c24f5bd14934450d2106394a2a275a5a27ad084cc52862a5a638bd2a2634a3aca1864cc9689b1ae52c9399e1212945f4b19271d62a59518e698cb14718e3449394b0fe524b789d2a233c5891f0fa1d64c9c531a29c34c75a662c62642f4c34f45cc9da1e25a2ed6512d5d46c5535641d64f8b127a1866984fac67781ec5f87d18e17a4ed3d43ca796f2b647c47c9d94518a0534ec6192d4ccbf84a8c333c4cd2f09e9d69086199b1d6a1847d3b1865784eccf56c19e4a99b24a3363e9622762766797e5d94b08f9262865da360c343cef09d84f9861fccc88795e29c2ecab09d3449299e54c4ed4f296a388f8c313e4cccb0a196a1d62ec2108924ca99252661c4528bf0fa13e084c702127a6188f8cb2669089d13b1d62643b8c718623e3149f17e2426587a082152314690fa1543a48117e30c5905a952494458c319631c998a52ac22c4c8a519652cb99431765344ed492ea5b414a5496a30cb2a366b8a391b29629623e418bb514d34d431c162778bd1a22a896aca32cad05598e2c4458a497a09f176639592962c5630af186698998bd1a6a38a392a17689a6e51c978c519e2c4c39832de614999ad24e53cac97913e584c48a493d5345299d0d75ccab8a6aea9086b94d0a4ab2a392514751424261ac62d68984eb1259456b1a0ab15e9e93b16349c898a3ab227cc4858a9a33cef05d09e254899a21524bc4a8bd2265646894d18a30cbc9961262744c88b13e2941e8ef12a34c619214d523))))
(br 144
(br 116
(k 8 21 0x6388116a1952752312f5e42867b949504504c50a2246204bd1236843dca395e2f22f27baae1a631c5a9a113ac4862845a8229cada5a163176619272ba46ccf04b52f13aca98524e2462b46ba9a53c89a660a92ec4b49d26e1de99b020b7574698af32229d1f0eb050a662d4579ae3145388993e1a68f8ad45c2946185db3a5a4b095524e35c50a6a25a2f4a690f26a17aa094f0c349c438af1d69e85a97919e12aa285e897116618a28812ec10210226af252852893a8a5486793a13a5048b9330bb64c508a911649c6b85098634ceb0f70ee22c5e8eb1ae28430caf44cf3)
(br 84
(k 8 30 0xa18209d609a2c4d70eb4bc2c4390b750452869af223e33cc4a8ab18b71422f4ba94b21e31c1491b25a32c6984b4cf1142989314f22c1a4b11a2574538a4a663dd231231969383ad7931432c55c9792b2bc99891a4eac81167b8cb1ae2f48ba46644298ac98a2d4ce95524a2c4b493344c33c6b8a71d617a2c5332ba1629286793a13a2bcb188b2ec2bd1708b29413a5d94919e688624589763446b89d14732d13189266d083296a0cb44cad91f1253ac2d4d708d24c6989294e4cc294cf13a19e57af21810872746917a504408b12f2b49e611f266759232363dc6797f1a651c3ad891061d67980508b064314a50c193a6b9451629a85dc9196b2a62c44d97914ec08b524e53ca288728244d3d)
(k 9 28 0xc8834caf90235c4a94f31a2bc2549d09d49c30234962a4892b7a3ac388588654589d635c69286102a282c5455f4918a494523e58491a4e2ba388a1b42033d491a4758bb186ca82c46913c5242c95531649c6592d33ae89430c328a35c524816043889f5342beca8b16f49a9e62aa49ca69951e629275858a8a1628f9610e23147d0799622754101aea4b2a2f48f8d35dcc599937a0f319e2d4b5975186ca94549c969ad26a37a51c525333424d4629d62aab194f0b9858a92349910b2684c596318a56ca7a9a092a0a5e28e89858ca717e2ac56850a8a28a5a82c8a22bc3acb129e0b5790619271a449d3d1d651497882294266588bf19e48c63822cb12bc4288d2ba1f42fd790cf30c52411c628bb33aae8f712a61418697aaa53c9685da8a2b675893a3e1e630c4e84ea46998578c31023e8a78ab17617679a262c84e8619021c4274951d69a96110f14d14f48ca39160a13cc91a661333cca79d619e24c4099d0a699e5097509d524c3045a46a28878619e648c2c54529e2ec7594e25e19e3a8f714948ca28a55741e6aa8c36843cc4697f28a20c93853a1e9a8d22bc5d99d2ba33cab91f03a2dc5585525a53ca28a192748c47c38a6a3aca48b20b24684109d2261c8169622f452a82ac86b8eb19e104c694f0ef0a13aca188116330c2ed8b1435dc5242dc699d64d5330eb47c33ca49ae13a2c5131a456d4518a295170998aeaf2554458f719e24ec28b718e1ee5d84ea260fa44d2309d1e63bc9388d16e6147503225ac6ab209aa285104d6248b86136a294d1)))
(br 150
(br 164
(k 8 36 0x6397a5d8c12ae51d231a62fc43861a5e624a68751125444a89d1ee2c4a08d115252c1524bc749225fcbd95113d31d4f27e15e7693526e0a148d2b022c9b58c7695115e1da619352aa26a95861a5e14255c2c4e92aa152769510ed30422c509222829e9e69382ecd31de51ca08f313a3b4958bf26a99848d2750c49cb198127a51c5f8931a2654438939864cd1b0c08a728e3b4af9512364cca2a9e4d51f09b0cf34cad8f31de2466184391231c76a2e25e4fc4594129e45c1672ecab10e5349788b2c64cc33cf312532c6259d2a431c4b0a924c4cc2c5172deb68c49171e68f8a78770daa38b6a361453b5271235444cc6187693348c9391b1e6545350cf23649d4335c34c18e69a2e28e8f8ad97349ca88a888b93a22c49cb11da9a8699262e647c538bb28e24e9aab211253c51d1f46c47d431173bceb)
(br 172
(k 8 28 0x2ed230f313221c6899e58c3a4c30bb26c48d4731a16333cef31e38630d5d27e2d6514688bf10e674ae8e913630c99a5628aaa8a094f0c730c998bb26e5e4c79652ba3cca28872ae5549fa7a13f3cceb0759e6bf8a38b39d67685d97a9e96b14e27c9599d2765b430c492825e418e919d22944aca912f3442545912b664c7861aba3ccaa8639d64fc76b2a0e92de6194b19e18631c7589f1da634cb8f71624f48f8d114e958618a729a55c2d8ef29634d6316e1863d8619360ef2452303b9a6558578cf0a71450a933c8b0ee6289b31a2c44f8c108b2f422d3f08b5044c8659a223c6187b833cf74ace91653ac0ee50b062569e84caa212215ea8a3e798918459e62c44c88112f29c8f8959da5047549c1ee548992ce2ba624959da1969795b09b2fc344b7186132758459a62467482ac61a7a2fe769271671daa08bfaf24bc7498a2c649c9598e13a256919de17627e5553d1063444f92b4cd13)
(k 9 27 0xb282246899e3bcaea464ac5957922626a35c49cf31892de4ec3cd2519631463a561e69f8244a95e45e8ef14d4bc5e491aca344f70594d733cbfa2e0f74d4a68c7176174628891d629abc84112a4ec8b96356c2a49a89293f5e4b18919e64ec9585fa2e5b53313311715e798d71ee58c5d8b1b1e26a19e79a4e4bcb389da5617618649d355142654d12324e898629352763bc799260d748cb70cfaca22ec4b027493d07592a3cd27082654ae8ef1860992952309f15435d650a557cdab121453cd5513515ea693d09966415e91b0251c1329a93d29e30d1b12324e35ca2a4a1d66884ed955b42044caf228a4d430c991ae4ec93a5ea8853c26a67952514bc95d1d619e8b93b18629a4bcbc8af1172dc9d8d11328989a8d128a30ac21235853d09249cca8593b4624225792c20da2febc93b0bfaf26888112a48835c898cf08abc91f23649d950991243b4410993cc26448a56382246bca8a2f42264fc8912a50c8f91b15e1327792717a4acae8411643324acae9221053d0515613dcad9332ba46ca391f1da3140e8b12a26d4b297516e1253503bc9e8c71ae1745db324898918a3b4958c114a204588492ae514e0a4a2c22ae9293f2fe2ba9782d0918f35e4d115d27ec093316133a114410c719e44c1a94f3b4244294c516247d2714b1134fc97897acea285e4c71da4ad3d1272c2515352a426633d613826244d471125764ba86bb922c2b28758d747ca289a8923442a4591992caa3a2e31a48c176448c328a45844a260bb22d171451249d95b2ca28a17d1f18a1649e8224bcb3e6c4938391324ec248591a27256711f132758b18b3af263877aa223699ada1331e648d6d31a58c2a4ef2263129594d2ca6044d55d135135155b513a12b47c5b9472269f8778a9256ca86392b2ba9e89aa364bc2a45b4d31162bc9a8a698e55c5ba2e0c31ae2bc75b1e1868987b90e1549994d13ab0851445952155793a541)))
(br 164
(k 9 28 0x31223e488a12ce58c4791b49c5154d2824d4ab8c71da33c5d9332a44e8c112346c244248aa0b53cd271171a433c8b2a22a2a9829a5894517e489411da5eca892758cd715534c142938b3a8a23c9198d2aa56c514bb28e544644ed0811221c98308758c5149a8c10ea544998c71da6b84e88262416a25dd11a629c7697e124c313b076a8a6b8a2986164a393529a504d68fa2e646cb189aa7634c918a90ea51cd295e1962d4578c328e4cc779351a61d447ca998329a9389d1672ec4f4a73ac34449c4f4c312735c5b0fa57c6989b0c33125082045d989514a90a11a6588438618439763ac559474bca08d313b3dc2ec368d114e304c689d1a65485db122763ccb10b149c77189162504758d331a3bc4889d18d2a4af0919ae4bca591715f33c9987f0af3cc778979d61d6a284392f30c1fc7797e1d66985f879952938d2ca8152799ae4cc578591334d42ecf71823442ecc72a23bc3dc9f89b2a24f4588d1152658579a60b23e91b0d322421d3b14d1e65fcae9651ae5f47698d0fa51c690ed3ad4f0bb19646c7989b04d87ba465489198e0cb27c5589b32a9985a8cb22c33ca2854a6622cbb13f2968b8244a946cd70d15444ecbf1473bc1a4d31170bf124c308711b4d48905a95227c578559de2246985da2e2c85d8f322e10e9e9333ad81)
(br 180
(k 8 27 0x67902658cf12f4ccb395d27a5486589619d244d1048996638b7093a8a3aa514cb17e2c4c29da1121882a45d54c49c658aa14d514c28a91a2624799420a12642d12f13b12f4f42e8a1204168ee0439524ccc69834ec2ab2a02d9527986b8ed32c2c854942c085cca13bc0b69da2e18a1622fc5d93d1a645c62a7e285650a122eab8244aa9122a46284c9ae0aa2e8419629a833c1e9324f4265bd0996543a89e93a56c2e8a09765446285496226a168b397e5f45b8492bc2c47d0c51e64d44acad99e2b65881766194b2ce60c58a6a33cab8b72fa4bca2a7a21e7789a8ef19e2fc958979e69989f8f314252c6995f59429c9d95f2a64d42ec830fa3145f8291121d62dca119e26c618cb3b469)
(k 9 29 0x1350d715e798d31d630c285130f726a9d84898118e52c8d94d2466586589a9512bd2f08995e4ec539550fa514bf0bf47c312c08af1820c4a886914247c2526a30ccc8eb25e21c899a1382534c292707218440961244ce8a528aa087795d4f45886054b0ca46d99132234b19272bc488ed27a87981196694779c50a55cc2bdad1774d452c4fd811d6c489aaba27a99852a4eb087b9133442964fd8131a54d1f0a51612f64ea760a55052f050441274488112663327699d34a1b41c93d65418a3b46793727a4d4958c4a1e34889a6625e938c49961ee9d80691a084a114b31245c6653f25e0e43dc9924e6549db221da44d4519d2c4a902505a89d2bc658919ee58c899950bf32236b326343453b0d2284188812ba54458aca1510b5294638c32645f8290aa44c3885d0824ec3a85289a594348a09622480d24cb7a1273ccae9470a730c4d54b2262268b87ba461427688b93b51458b121276249daca31454c75a3e07d32c624eb11e344624c69512a648c9da3e2641ee9d91b24e1f44c8d144c18965504135186c09ad1da664b2b12142aa850aa22825545092f714ae817e799a2644979171625458d15a0c4284811891a4a5224ab8a3844a824f4a693b14a51479881048a8227e4ecbd8cf2be768a114128e63c7b8b121e4cc8f97b4bca91411529182a5451246055d08928aa887b92f2822bcab9debc81eec09a651419e549de204105851a206594534c9d95718a48b8212f265352be1e64d5270fa15459))))))))
(br 123
(br 135
(br 137
(k 9 31 0xd150c5b8a92561ec9295f03d96a50c27cd11152dc1d5252ec3f83e85e9462a4ef0b51164e49295e152494d71613124483e8bd24a4c86397659c959235b4778b711e1de98844a8a13a2a85b8959de4f8588a91762f846d3b116cb843af61063bc6387128a2844794a24a23c6905690e27c328b691223d6b0c716e27c448c615216e6384c9453bc3bd2b1761762f87794a2341cd3324c284689252ca534449330d14c4b685ba8a1a43bca557c23431cb889d1392bcb713228c4cc9313151cb392b32c30422cb702a96e658fe17a0ad24c4c9de5f85d8d1077946638570e25ec5f8518ae8992fc1c4bb266284588c116a4989d9963e8638cb0549169d87b1de2d45f93335d290b502d4ef2dca58a524c4f841895132284af0b71ec2d84389115e5d853cb75c431d670bb1c431c484bb1dc2d42d4bb4fc0c23d88b4941ed330c71f42ec639ae0a32dc6b8fe0fa608498c72421ec3f82996e4fc998bb2f411b2b6bc8b52764945299d16e62c459553bc5d93f18e16e9097e16e16ea3933132276639252ce65a3a2ba4944498a1262ec5087d12251c918d70a913cb385905b8a9484509162541a4478a112a244319672bc408b11820ce9585d93e314474bf1292244c89193b23a2fc4f89924a9f9da2b24e44c8b10bb2f40ae264588bd1063b88f121236439523044ecbf0908d117e5d8630fe4e48aaa62be2a4928bd2422649f0928ed29e2b48a89950c8d89d9532a4919312da27caf052a42948549462722f4a98cb314f3)
(br 107
(k 9 32 0x608af0da1dc4e89119e2544c8811d22248a92123a2945a88f842a462844981d92531ca91434bc4d55115a242588bf08b31448ca988512656c7f04aca98eec485925e4a4a899915e2424a890af2116638a88b62863d822d2b2243a44ed2947c122548e9094a564593124c4d429cc72429c89d98a5d89a92b4cc33c494948498ba20433d2f16b474b09524e415a8e92a4542a42c5354844cc03ca731c4d44ed211eccb16b1822449992b0c6126b98a5302474588b52ae314458873bc29632c9598f494ab91f09e9329194526e1269881757f1460961484c8a518454595051a562242e9262d648d1f0fe0baa282e8a326660ca8a9e29e2d4a5a7a948ae94f2660ba2bcb507b31c1c42929a5455312929e55cbb95d28a52cb195329a1cc5cc973025842d52315a23c3b89ab12214458933bd6b2623b42594b2ca60ca292310646c3b843a7a54c4c5730a31321c51f05796a5cd1502ea52a78c19734dcbd94d2c24cc4a4ef4ec4a42652508aa7648cb098124a5489d9330c2254a8a6254c5ac928812f6224638ef22c2524f49295276af20ab9529291a25231c5849ea6a5ec588cb11b5e4929994841522987f040952658b1129304a888d1232644ecbb129196328908fa252778951231dc2d694912af86641cd312525494511a4ac44a5e08363c5444a48928c458850b51dc388a516b6644a85e4b53124d43d996152544ad0a924c24a548932a25d85d95e12929e534a916b47c9d8cb31d1d08d116494638bb14a244568ef4e4db)
(br 142
(k 8 26 0x46d251424c4538c109e9b63a43d9a31da5ecb58b11063049317643995262624749292723b4af8c116e494b189947c3bc4c9451824949791727ead82bd1f2f41de46cdb26255cad95f22e29d4f23e5195b262494a689f2aa51ca293f25e45c438b71262eca798e16a47cb59171d256c768a79762653b09a8ee2a616c9c87b18e2644595b3bd370c70a52dd4b07798e2765ba6633c1de2dd1b29618c3897e14e1c41468f96127a494948e92f217a5797e14e5488b0bd4dc57d2114f45c47c4197336c2fccf3cc4d4c393b2b652cb594f24a3a45e91f04fcbb15e2b45e9292a44d4952aa7985e8fa17aa882f4a693b1462b49ca7a26a5787d1252c4db13b2664a42688929e15c3a8610aa29c459251251ecad87d31c2449a8c74dc4ed2108b2dccb)
(br 87
(k 9 28 0xdb15148ca5a3e58cb0894ae25348b94712946cad92f2a623e908e905ba624c4db11626a5ba5229e3e89119e2544a4c714d2c24c894ae2484ad92f2723a4cb13d2623a45e89f19e56c4c51b22eb683cd390bb46c53c979963122f2a7999484748992a647c5ea8624236cca97114659cb595b23e16a918991313cc768e92a6ac8152989232729a9712ce2468d89917a54c1e6a79230b654ca59631323a49ca2e21ca70989e65f836d2f13146d3712927227248ca326e2a69a95b1d21b6ac9433bc12f4c54b2f23a44c8ed2d627c5e985146484ad97114f3cc36d171de54c91a2a29e29ec38cf32a2ec5389924a2c68b86dad654d2b04a4bb5544a48327a22c518aba463b425698a5e152b0851a861de5cc5f87717132c9b94346c4d477a7226a2a4989e61de748a7a9a1768b84e92927a3bcad9312fa4acca894af215aa68799d22b2c6898a729086591f1591b69e86da6e26a98865a9e48c638aca420fa5d8549d223e7685da2e8aa760bf2d44796725620c5d88b1de29c93)
(k 9 32 0x33c918db0fa4cc4784a9a245c2ece91e61b63444a9172741ecad0a93143a93912527c26e4f8ad26622c5b04f93710650cbb29c1021dcbb0ea27c5393931c778928f32764e4638e947c4d48f8e92fc3d9351323b46898b29e4bc8b88bab67989aad62e65392b0bb2aa13b2ed290c64dd5303997eb194b0748a91a245c95a7659497a8627650cc713515218c6794b286928538b123e4a4448332c620d571174ec568b50564f8670c61ec639430fe23d231de2764c4b713b4cc0e92ec588ad1a22244ea864dc7788f22c09f2ed1f08913231c770bb28a4388b13123c3f85d92e2c413947d3b2dc1dc2dc8fa76779b65284dc8fa521b69085a9d24ac65879a465e49c93d1164548502d4568c72944597927a4dc2992b13e4e4588cb1322a4609b629c79831ca51f48a86599e508bd09591f2664a4a38c119e9895126a0b54ac4c51f2ec4596b17e3b45752313223c1dc4d4bf3cc24539135454244a71594842d4478a70c75e4b58ed1324cc5ea860cb18e5c4b39532562c45f8712d62244c8ed17a488529b648d63056a524389a8711e64c4998ed13221c539791d232c8a93d5145b8ef24c3bc9093504896a4cc3e88b14e45c608bf16e48c7985da523442dcdb1174e477a6223e4483a51f21c4c97946c2c45b8c711b2fc5693518a1dc4a8810c7aca22c9114203d4d4590ef4f42ba9893510e2f44a877196314a18ef0a629c5093d1821de2ca723b44e494a4a0bf16454b320ef2947d15d484625150ef1b6bc89293d0a61fc4a8bd2425c4aa95d2a6454a78872527489912f224a3)))))
(br 137
(br 148
(br 119
(k 8 27 0xd11d52b23a5c4a193928a1cd3b112146929551825f88d147093264348612ba146689332f417a5ec7d48c2f48f0e92464f4bc8352625545292511217a6088711e4d86894213e2f4a90bf15656826491a762a42985f10e23c1787f12b20ca58bf8a328e2fc438a9145284418438a614614c55d6b0ba9285087e558a50ce10e264ad09e8532ac9b31c136304af0e648d170af17e294338d103a98e5689d13e26c939171524582f4c883a97e578a911e20c568891425884584593a116548c117a2843483094a1164d852aa61464e4a285093668846ca32d652c14c9b4cc0d4a988d15a185172dc1149d8610992f456473266156604a1a2e22e4ec3925a2468f84d97e17a5885594a6985595d27a5e44685d0ab294478c112b146a08639524943284f4ab18c21cad13a4cc5895f0f627cd7)
(br 104
(k 8 25 0x1450549065782ce919424d856a860f6a385794a468a327a54c459432761364994757c1c5370b72722381c4af15f26c5309b0c62356f08321c2bc7d1432f417c3e8ad47c2764194713a2f43aa9e0ad24c4e9431162f48f8768fa0b61f457c9b09222caf1120fa6388703f53c2a44d94725a419761312845b8852561ec3095323e13e5e8af45c15a21cb707b28c7f09f49c47cf316b15a51c938a926e50c51d5f093a8e18cb7ada0875b43895e15a2be49ace0e69885a8bb2863e92b09d1322a4f314f08957c9b0b66584f8a190619cb6875116274a387d13b27aaf8cb22e3cc958bb24e11b50c5653126cbf)
(br 99
(k 8 23 0x1757f2462b88b23448c8907e2f63189195222e3f85490e152528bf91f2ec57493059126308a787f15e2f449a8e2e62a4bd8b69366581f44594b1320c2a296524a4686317e9d85493925653c5785599618c4da7a1365ac498cb2b24f4a3a8615a32c2a4930a52464d89f156908b992b0934f44f8ad2f622e5d94f0a615e5f8a18bea9845854a6e23e2d88305b27c5d83e8611125584988e2fc4d94616f48c3f8bd0c24ecd398f10632ca193d1460a610eaca9e47c5284d91e10e27c9591751c51cbf34c24223c4996a2345189f2e21cc4c451d4f4941423085f2f62a45189f1262ed670ab15e27c47a2e29e998578cb22c23ca505d88945c4f96716a28c9e95726cb7)
(k 9 31 0x3985688351c8f95d1a60b723c6915a9084d266548e90bb2c42a47f0b71b447c5d97f2a62ac9f11710a2bc9388b94a55c3f97e26422c54912152518548531463b48d94215e2fd2b05485327a224ab17e5a88e9392ca2b4519230fe264ab8a10f60a94849f12d34cae8bb2562ac9b04f84597e388e9162152418691122845a85b9364cc4c92609f26c6991f095952578452766084f8a916a2646095314218c3f9272567981523983091e2342d91628c558750ce47ca384d8fe11649c4697923a5043089924a3b4b68ab0ea4c45195e658a78af1e62eca98568b10ad2eca90f318c1a46d0ca19617c799362244c8578509529584dc5b95723e1d436a4234c4c8891fc2ec9f0a915d2ec8f0a122e6090e2762ac32d27146234528e91212844485793e1428b8c11f40b513cbb0b71764f84da46196a3850a721362d53309f47c3089904d9768b89194716e3a47f08f17657826cbb14218c9d91711a49c7d08f1962dc59121142196aa96d30a5c48fa3a1462bd2b09915627c5b8b12fc34c4f88f96e2bc5d88f17e5684d8b707d196478af0d2264698a384d96e32c3e91a16e9383f8c2b383e89909316e28cbf22ea997a28614aaf87513d2564992311e2ac3b51f0da2fc1ed271122645888d2da304316938bf27cd7))))
(br 121
(k 9 35 0x3ba4a46c910fa2b4bb1121846248d28a2542a5530a98932a53127a22e5283ba722842a4ab08f3145889c9822d42547f0a917e5184797a25a4c84589b07745c1f4871462851d05901dc912da5848e9312a6549768a84fc8d2624b4ac8b51520248ee549a22ae314ab13b0bb494968b5624458a990a2842345497a06a8e85d9461fc4c93e0ba0bf24a9ca2e28c5a88ba3a264bc95e15222a5a85e93617a629d22f627262a5609b2b22943e85f17e5d8499d254c24c9f08f2c426c870bb2ac45c22ca90ad4948a8751623b8749592f49e86110a28c4dcd1159164564b50e96642a4688bf0af3a44686127aa18550c61fc9c8a14849382825e88b26247c92a7e17c1fcd10d12fc17c458a94ac17c5497612a4743f89596a2ec870ae97a47822c5d2bc11ea087f0d22b2be9251420fe8e93b08d51c57c3f050ab22ac8723e0a15645f07b11a254768b127a0e4af17e2869ca42658658548549962c4a2a422bc4a849ccb4ac9e92d0814c42d56d090996a189591a19644857a722fc1527693113d494c50a9304d7)
(br 118
(k 8 28 0x8e8d324250c568b11892d450c239760a65788e92127628c5aa3e1a64793d1365b4624910934ac214c52a4142c48bb1262bcd705789090a284a91242bc8d8b208b94d2ec3a8912562d4588c11ae515891a458499099099474928492824f49d9210b25f8528bb17e2441f4892da5149e93b25a164d10d30850912846085d9262dc57853d2151c5051b13628e6895d11d5b4a90ab2fc35c995e42642659932c27c6295f276244528b116a26c5184f97611e4ac2ec5312120c6289092d2849e91d0d326c51c7f2a451ca98b51a224c9e8b723a4585589116e294519150fc176548969a25781a4711624ec6897e13e4c85d92b12d344cb0690fa314608689224741a93d11a454248a51622aab216e2349389d9a227c558a313634d31)
(br 139
(k 9 25 0x18a34444860a4a1a68e8bf89b31c5853f11f2fc1f85f8c723c34c638bf22c2bd430d318e9884196e2ba23a4093128e5d853c8fa4a4b4225b71a22ba1765552d0a9474c68af0fa29eb394358424a548fe2c24d849302209272c66f4b094530a5f4b69470fe5d4ab826c892ce51c5e8af4743e9435042c59d0af1a62fc2251d2649889f93110a694ba98d2da684b595d28a29aab92725a5f45f84ca8eb2b1209b2ec34d2d0c64cc468c10c298a1d4a78c11a22644498e176a98628fe13623c57ad625a9386896b1361d4a288b2fc295430a2a46778688ab11f304c688b10e2245896e1231f45286987d31c514bb2ca26c96877aae1de2dc6d0bb2bc304aba6217e58c629220da1562c89921c3bc5b9433452515d2e25945b8a533e15ec29272665d4b68929655145e94d51c2ec5b8ef07d2fc2649b0754c4a9a3a9c813634a722045299916a2fc589a118a275210b718e47c2944d8be1424f8638b61423f88f0b73bc34c850b71125a83085596e314af05c4356045296d12254c569621a631c1c89f16226d1d0ee13e4745a8b12f4e9)
(br 145
(br 116
(k 7 18 0x9f16a332928a12a52531c4787f0c735c568b11252d4ab14124a2622a4ab14a1766b8ad1622625aa7614d2d42d53b0a192d2ec6291d505210959a635c49961044a82156928812862a4c70bb2c4570ef16a3d82acb518c22c528568c21a44a8b51364845096e1464945d91d25a594d089510234c588c52b24fc4948b57c3bc96896a2a284408a50c72b4d096513a2c4929320fa594504c5162264bd)
(k 9 30 0x25a2ce2cecca9a2cebe9650c558c52d7528614b614a1a8e25a2a53d26e28e938ceaae4854118933aae847c895143bc96ada2843499106384aa3a4c9432be2ec5b96527a4546245b8b5092956274af89335c2653b1361ec4589297650ca9055932274af863a4a2a4494b516e1de8e8da2ae1528a8cca566085d8b3a4a4b4d111d2f490ac20d16646b91d2564849d862956275310579de8e8d314220c479372f650c498b194627e45845aca22a4d96d28a6388a98216a5885798a2ce184b70ef4f463cb3a620994752d1613441dc4b4a90a9454b684fa3a47c5795f0969a2988c1a8a4f4ce97631a1de5849fa3a57d5308908b4b49e97d5745048e8b51ae90af222a4844f93716e122519652ae4c44787302b98e27c9b0a157c1f44848f2ec58c57cbb17c3bc7f0548ee2ecae8b71a250c9ea7e23a22a5da3e10618a3bca193d31c5b85487d26c51892141454af93b28649c23c4d9432f216a8a8a11622a52102c96a9884e9a25944ad3d1765784f4bc98e594a192729a23aab9452ba344991612424746288f30a2769e88ea3e50cb293116e6984ac9918a634af9411622dc5d85d9a223d2d56416e12a63a761f424a639570c25592713b344a993d28a0ab494b18d13bc4b4750af16d2ac3e9452ae26c468be98249c9905b1650b6b697a4dc282588779a2142349a127e2bd210911a24ec31c995644b4bc8ef1ae164a296d0fa25a68a9a24a31c8f8fe18531e4fc6995731c4d84d95331a60c3a8da2c447cbd13f304112778a117a2c46087759c2dcbb2428e82f2a695959c3a93d159574d08508d231e928929de0a115a4f55d2aca992b4c539))
(k 9 28 0x8b2dc548a60fa778ac96a16c23e5a90627a4485ba4a52c9b89093627a658308b50fa244608e90fe99899023a9e47c4c94b62427d830891212a6ac97e4e457c238bf0fa2d44c85faa616e494969452662425a8f60ef2f51f15324427a54c999de548498b617e6594b26e3056b12135c22ca791f3062ec2d8bf2664dcc7016eaf9313bd793124e457cbd077a4a22caf8710fa4b56b0929dec183e9362d44f82eca99151362b4e90d22c45aa420ef2dca98b512652c54cc7306162d085e9d25484845d30a534a293116e54c9e8bd296ac85ba6618e4c82dcef2662ec2dd5f17e47ca50ab94f3bc9c96725a1c42949b266b695616e284778c729632c8f9a611616e1a64c8bc9125655f1533a45e4cb0b74cc57c908af8ef5e46114116abf81dc9f4945e5390b753d3f19915325a63c5e9de2ec4d8cb0ef62424c811a65ed2b05e95217a69957196604bc8bf0638fe262498bf17626232cd317a9f87b0872dc34d3915f0a114a6993127e4f45e4aa8d72b2a083484a1ae54874a6690850aa607f55c4844582c98e578b11423329589c97a4cc31c5b1571ec4ad8f0af1594c4aa97e17e2d45e8fa0138711624c9566b85aca134cef51c32c6386987783e9122649c95647c3bc3f0ce156658ee1de2f56b0770ab294630722ae4080c2639de15a5798726632c930579de3d89c97e282494778b527c2f42d6778d30ea4541c89f31c408bf17648460b2a0a94ac2d52128c0af142bc9d21de588309123045e8690ef4cc528b51525b85b85f9712ae485792c24c42fd3911b455530ef193484989710ef4cc8a9454f53b))))))
(br 138
(br 107
(br 116
(k 7 18 0x31c9091b246778c724220434945262245250ab29c274bb09114e548ad0a306306948cab1761b44ec8712331c48d211a12564f858a862869487b2d4584284a74742ec9592611a27c3d8ab15a15a958612ba29c4b46d0961dca38931027986385496a1fc3085919e3cc3691d16229c29c930f31dc4e9960fa2d4bf)
(br 148
(k 7 21 0x1512d55d1f48e8b6a8a1da659254ac3f97f29e152a1849a622562bd1b1514bc2a55f07d14e3b45f94f4d42966589f4dc4ec968932564c45a8cb15e5d858849889286768588fa474929450fe26a2a53109d1842bc5fc2a5951a41a8a325e27cb505aa56494a193714624cc136c18ea1a422862626da4e0639462a44e9562b4609270d24b448d1b28636cef)
(k 9 29 0x918b25a88d94e3cc968a0aba16a9585e4db3b4475990621b69a8504ef50c3b54f11f504919612c624ca5af24ac208f31714b44aced286624b28a093f13f2d4b38499de51c95922574282c4a6a54836d4114e5c58106d8772d42f95f142142678f311a98833ca91e62ba5a9370b54c49f0cb11f5045042f24296a574a9142184988720f314c5694f30a5c4cc85e4f32d4538ed2362c69193d09159cae92b49436c47d7911f3bc3a93b0622847d0ef1791de5a8c0aba5b46053506227d51077aa21de5a8c725a5b408110e104ae8890ca5aa825d4b688d25a49453952314224b1081284491412c25c49a95d48429c2e29ab1233c979430a74c4b293706db32af85a8c2106a3879a5a152918a3a42131624aea4a11d2a53b18917633ced3021f4690bb0549765b4a88ed1421f4628c10a92c4a08314c7152518548a32044dd270fe9185cca795228ca29315944ad710b50fa16a418730a30fa628588b62b42a4af0f61025f8c13cc1466386329e16a548730ed20ca094327a2ec98a6a16a16a5d8f346c47c9a95f1561e63d91b2ca5c42466393e21ca7023c3b9561fcba873125314638558f61469a85aa8a2da60a4652c5ac2d5352828d84791b27e29cca91f2ae53ca585b1021ec8318350c514871635c4ef05198e27c6793d0c72aca09471de49802f2ac4e87b13e5a8f30a928c504c524215267a463b45f85e52331c16a1dca2a464c463aca17e498679765c49b0a71474947687d19e658224ad13a2a43f8959413042ec588a90d292892941114275811454d49889109d29c9386387f15e29c988a924a658608ad3cc3cc9a89aa5627c9b857a3650c9289f83ba768f8318a35ac9883fa8e0fa2689d98932ac08418a31025ac4397f2ae5c4a591b286778588911522bc98a822463bc7993125621cb896b26c32a548772ecb536d49)))
(br 87
(br 147
(k 8 19 0x33c244cb1de27c28cdb0ef56417a1de5f8cb28c3888f136558a38911a428c679e61e61635249a8a19e63189f1491362fcbd0a128c6342111e23a948d12d43cc1fcdb0f332c32cd116c27ce902199610a2f4db16e3bca98a99564a4a9564bf8f329e56c28d2b2e617a2d4ab18a33c5b8bf11e26c36c5199619631a28cdb3263f8268a48c6344349294b5b108e9de2b49b92928e1dea18f319e9182c6549953cc958508561de3e8778b61e69191d13e1b633c5f8b2196748d11464a521)
(k 9 25 0x48a3e4accf957067932ac9522f42a5352a22563cca097327a114ac8ed1963454924215416a8f8525174ac624b8a4a1841c4991da3485d86924a1524ca6e2da45ca194118a1c4689bd065af245c418c524a4d4ab9432a4908638bb28e32d591354ac5915915928e5f45e96d1649a8991a25447d099147564bf04bada20cc085f2821529285d91e2dc344bf16b5652905aa56494a491b22e7484accb2ae46c2fd4912b26c5042f49145c9089089a9572864892f1d2544bb1352b232d992f217a32d291da22e2ac6596a28c2f4b712b09928cb99172a66384c8b6a522442a5491462dcd11532364b4a094712b4a4909790ae6043d8ad16e4dca19dea78498cb0c146c16a489b629256850afe26a388568cb1064ac498913443449593611a1c4608a48d25d8ab8a10e2798958ef1b623ea0876b5aacb124d4a089b19636c9489d12e1cc498c49a21fc8d82ed173cccc95907b1265388b92b31ca915916a2b22c8ed22e6245d4c4a924dcc08d127a90868868853a5e494a93321b65a879a421b6638ef5e45449d85b0fe31c5f92128629c928ad0cf3cc2d4cb16e14e5d9d228225e10632cd14a479851149244908e928d3113d17e31c5d8cb05936c9d846d672a48b9911364ac2d43eac22c25b8ac8ef2564ec8b9421dea89210994dc9484bd5915a30e5092112b2a49b95127646d310cb0cb31c678ef1762dce90912c63bca095116e4a4565570a920c3bd992f21cc4dc7f0ab28c6592112b31d4f0a90752ceac9510a92464bc9eac22b2949372f51d))
(br 142
(k 9 27 0x1767497105f8e2142d28abace2ceb08a79d258d5907d1d42a53b16766431c894acc09410508fa2fc284cb1b62ec4d4a91596640e6c28ea64c9d8b6a5a0e2ce854899332448b747c63ce88639d22249d8a14f416accaa20a11521529e92d28a28236cc99de8f8b8a365841529da9e2dc47d515e45ea3e3bcb698116e25c588ad27a284b8861176544b08ed22e0ab284658933026b49d93d1762dcb88ad3a4c48aa0658db59c204a118e12b1f4ef16eac89eb0267447c3bca15c4448204c73a4690cf0a91ec3f8cb1a6154588690ea2f43a49f4dc4dd210ac83187d32c778752442d453d352845f8b715a18e60897a42184284ed0a76b4244731d20639523ccbe9225d4a08c11de2fc5b8d31428b84fb326053115717a45c749792365049d95f0fe49c65937262948988c38a12a4448471d20db1e65a8b14849384fd3145c2b25097a262c092d16b0e22fc6384726414e45d2b16e4c45b11b132bc85a8a748c11d410a1262768c499130a2b2908959425b4a09311d2664096949231b646cb69672c23a46794124c4486d9965e4c08fa2369b93614b1a6508a723e1527988f9b61427691719d62447d4115327a5b879b0223e265510e94842f44aca11961d4a89890fe2dc6dac22a6584a889927a2dca094f1d2778a097127a9d8a98f32e633c4c8bb1961f4748592be3bc6996124226d79097a568d8a992b1794ec3aa6e0a799e3bc2e9471da36c54a5645c9693728226ebc8b74a487)
(k 9 37 0x1b6205490ef22e3444f83d4bc524f31630f327424c9f12b3bc6386d0932a5291492b21a5a51491575649597d4842743aa824dc15227c33d2b1365d85f2762b42d89f23e23c3f87312614ca9a926d89598e26a628bf0db66c659a12b226a9789a83d8a72ea5f44dab246d4f0690772a4508cb29e27c4992f26ea38a30cb1523146787132a7988b8bb4945242c65a9592a45f5251e64dc2d8ac93a22e148a317e3154108b86926a3144d89d2ec5f8c726e4bc658f32b21c861049b124dcd106d8d232c518cf13623ced2441761a2304db26c4a49f0692526797d2be0934a51b15934c4a54126a54c484a48a11967993b28e175524779252fa344b68b23e861ca92762046987309b53c678f312f342928488d2484244ef0cb574204a38b518e8b834a522dce94c4122a49591da12228c5385f23e2ac990b21226885e95a14e26cb50c54c45641e9821593cc4d8d314629c7683f9b6152978acb320973cce914548433d310db17c244d10912b4cb0cb1a22f4b0874ab233c551251b61b65a8ad0be11e3d8d311a1d42c8553323a44c8ef10227c608d12a24489889892f26c2c4d30ee47c3cc8f33231460947079922122a188911e4c4a486112f29ca39251da34c9099932c32ce91a41dc4bccb1592f42d49f1493bc4ad991a217a2c4990593144acc109f1a6748fa051a6a658f311212e23e29c7f1492acac95f36c47c959522569b8524cc8b1242584549594aca38c514223c3d92f13650cef02c9b64f8679d20ef1f4ac8a498a50c9088f2823b44f45253529c2c5250a74dc314539d232cd30cb17a5690e17a10e7784d9b648c348cf1313cd290cb28e5b8769292365fa4e012232d632fe46c568734bc698929e62dca91591e69484d9da15a248488fa48531112264c697124621d79))))
(br 142
(k 8 23 0x2761f49c8d31412fc53d1f14109c9a68f94d52c495610b12364eca911f236a985dab64cd3929e2e29288f8fe604a595311f50447d730c61123889aab649c4d8a92c2534f31731e6152b889928251c285970af1645151f17629aa9854a660a11f4d314a95836c959522ecb08a28a5b329289292b1a4285632a64cc4ec8f9a61122c8ef5544e5210998ed048a72b185b17e304953021c4a6859139484cc95526a50440a6223615e4c54f10e142928bb0bb3cc34d1f11f52c13633c5faae2bc778bb23e34c34cbd4ac17a4d8ef2423e8958a11de36c798b725a59d334a44b44b4bf1425b45789c936534b08a90bf13455d550bf4cc5685f97a15e3086988331c2bca70d347c494699e62a65b8245a114a3cc4d8b74c4e9)
(br 147
(k 8 27 0x16a16ab18918485552522b44c52b28e5a8588862465e877a5a6d891ae627c628a78a72865b891aa614346c9197b2521fc5b8b526a514908bd25a4eca395333c2927791e2624acb295b2be5cc4789f27613667a6619e7488d97e25a1224ac9128e3bc9795337a2ad2d28a628b597e28e3e848aca50c0f65f8539522346d8ab4c4152489421314b4a5149484244ad058a926089096e0912aa5ac9fa5a2569c97a262272a287790e9485544e5292ca2649b16e4d4748a54cc122928bf28625c2b52116e4cd3b34c0a7244a287d2ca50c508972664a4d304f982988a51a2484568495492d42d4af11e2f4f3)
(br 162
(k 8 27 0x4e48d0698c7284798bf16a2c434c558e2528810508d14a4a38290628b712a4d8d1272988c12144a4bb05395b081314491dc1065288d0da204191294b44c49117a4ec18e2545a94a25c459812c21c4408850ee122929890c55242ac3cc45902182c48b52e2534948b72421c4508b119e4d8bd1254ec3152d1a49f0ee4a51f31c308711162d44293b1a22544089b07106d862ae99d12e51c368951024d5d90d37244ed6129a26ac092d122624a49122922c8c892d30256cb09891220a531c4b86d1822d446825162625252642fc9d8b7246184c48c52727782ac6d8852725047794a5843b88b0db1a64d9892760c110218a5545f83d10a2d44a8d24e42ca62484229355245e8fa12b1de2c44595327623e5d8d31e64b4408990ee5289131252487)
(br 152
(k 9 30 0x13a24aab93f2ec689392661168d84095a13a50cdb10a2847782b4bb0a136cc712b33c13ab28ad0b6558a489c9762ac7997e15a29c2fcab184524684db2d434c6288b1562d4e905fa72534968c51d412a349da8d98914e5cc3187b15a3cc468c116a4cc778ab18e1e6698752721a6be94315d16a204a117e2365b8285234a4284948ad0ea2dc77939282534539950ee6d8348cca5276869827cbb48c18cc72663bc2eccf0952ac908ad16a1d223c778ad16a4e8628b52845fc9c8f32426d8b28bb17450ca792b4a40ea6390a0cf3144ad234b45f82ecc126627c6d8b51563442d4a115a4e4ed5249b05398e2dc9089713a23c388ef17e3445a8c0a3636c568a9a3e1429689f1763cc4e44e85b15a2fc9a87f2422d43081ca52cc8768d12ca4d4a09222723b8d088f97e2a44592915a2dc428b53a44840d25489d1da1dd992ae4094a15a11f2945589728e3043b85297e14aa19a6164a48a195216e8d8a18a3a924e4ae92125a1342d9760d26247d1492729584884891e6d8558ea3b53b149033d4958d2328614965d2b14a55455c7311b09b2d4478b717e5ec4f8c718c36cf3027434b1227c398bf55c8d88f13616c678768b25d8969a219e1763cc568db12b31c5b8bf16a34436c6109b33d5737a94855c958f30c62aa8da9226c951531e625226c5d8f325a5d4c0a361fcbd88d952cc83b434a92284c48712c24d4d0a42286122558c70c736c594768c53042fcf30a48aa5d850a429c87785aa6a26c468ad28622c4f89515233c638b73a4af)
(k 8 20 0x9d91b0832721b43f9dea793528648c604aa8ad25227ca9a421353025543e9494ecbb095976604778a49292fa5b4b09652ba5592358c2959526611a798c486da9e2ec478a9a3e1cc999220a7a36578f328631c5b933246748d30c517e1565b9b6ca8e629cc089f0f622c55c959061de9184792211618cbf12333caf09114f0c54ac5f9292bcbb02bcbf2e648d3b60c46c9d8ab9221126d890b323a4a48a12fea18748ef152584568b125652c9689918e6988d94317e31c33c730ee2dc6d9361762342fd393cd25))))))))
(br 164
(k 0 0 0x0)
(br 135
(br 117
(br 148
(br 104
(k 8 27 0x284c30fe53cad96523e2f48b9230b327c448599822d421c7695f2a210e9a97613a46ccb08f90e224428bd142166938cb0a421c8fa8e0c12cc18259b6248c5286116a72ca38750b32746588952c2941f4bb17427c2e88b28e45c918c116a13c27cc3112cb91507f0c22eca98571125ac268a726a1ec918bd19530ca38a38a732c24e598ba518484cb1864ad2f0a72422f41c4873bc23c2cc9f09d0fc7685722a2148c84495211e3089394705e22c2985f22e20c6188f1fc23d650b325c3a82cc5b2ec2ecb50b513447c5d97a6d82d4db0cb2ec5991b30e4dd130554c31043384e9230991065394622c4783f88511e4dc9e8a72428f86312e08a2f43891525623c458b309d30c871151469d85ac5290e8b861a5e1525445e9762ae5cc9b96510a5fca792b2262f42cd1f08f2ec8c8a907517c214c116a1de528a11166d85988318228c528b509f1d4458a117445c9a852a322642cca90a92ec284c33b4af)
(br 140
(k 8 22 0x57855ce91462c455cc12cc2ccb706960427cbb09aabe6587b12b13e618478e95ac2bc2cd3519624cf312b4bc32a3b4bc94f18646cb319623ca293d4ecb289b93b2365447493d2964fd1f137059b2e4b8890891162a25184595e24cd711f27c3048f06d49c4dcc308f2dc24e4c89f164db0a708a9324995b33216e5286d135304429850b895e3f91f3bc13a2c92f1b62c43694545c0db4ec9a92b1572bc9bae61267785792e2f6a688b98a2ae9e81f89e9de534768b518a32d4b1263bd5325627c4787f2b64ec8f8cb14e67cb5a7e11698843857a7a928a9a5e2b224c3892f11e32c599310cb5ec9d0cb32a116499461663bd1312f1814f49a9312e247cbc89aaca13ab68cb46ca9)
(br 149
(k 8 24 0x21cd7284b51963045888b14627cb48bd30e11aab8a795e1d2b8aa245c2345d17b05d2348bada0d705e17a4f966126578ab98615115e2e94d24a5d8ab8aea7abd89e9960ba51a6a16d27d1304391a5386144ed5d5443488522e2c453b2a15b2cc9f89d1822bc24cbb0ae27c25c6b99616a8f8ca94e5482ccc31ae4c49c93b25e14e9184995e53c2cd2522e2467498a0a330c2bc930af356438499b60a521d6f0c34ec5bd3709325c314499ae12629d5b0db47cef)
(br 158
(k 8 27 0x2753f55c8d90e2a69c843b7e2eed186336217aaf9950a95342f52305b97aa785b9131ec938574a90e253d350875e42745dca9a364e4a6a421ae2ba90a760b74843888f0c65342a4af16a2ec609393b4242769530b14d4bd89d17f3a446ca715727eaf822cb74e41da5ba9a1525a89d8c649cb308b0b34d4318a31763045a9e617a978bd9230b54d52513525e46c4e91215211228e65ca12dc498970b72c42c4bb09720c25d3517a1da2dc5a966166939b615e2742f92323655c24c8f05271cd596511b13a5388927617a6592f1466185b8918b124e52cac9350ea274a728e534ab8bd3562aea79251573046d83892130c2ba458c322446d3b0c547cef)
(br 167
(k 8 22 0x8d26a9197b1e62cc36d271060b349cb10b15fcb49530f31669b8598af0b32dcef0e922e224c50c51b62bc8f93b0cb4d45486097a644a58b3262518214db1663bc5e8a9a2a1236aca588d1468f85e9621122c53517429c9b8a91d216e778ed4842f44f8c11de2dc9894d12e1c46dab21662246596517a2bca588f2ae0829c93744c35c22d2315223c9f85b97a2ec3986306320c18c3988f1466d879ab6146658589af1465982ccef48451d1f05e96e2bc9c9371e62ae59a2622648c7988f27632c1a4b30c68a85e1d22f45a5372a232cac93f27259455c779311b65e452aba2244dc77a7618a2246090a2ae7685e92147c15e5486d2ca55cae8cb49436c5187d1322c49c951112595350850b52bc538ef0852645e8c50a332d6d1942dc5d84528e2f4264229472bc778970e916e2bca7137226518908c526a4fc9d8ef17a25d970af1b62ec2bd3b12e2f8539662263bc92a2a0db35d1f0db3cc53)
(k 9 22 0x36c4dcb71ae47c6588f93e26e8b89ba5e56c2dc9ba2611227e798748329b63bc5b8cb494938548449469b87791f2cc5e55f0a3a7e2dd5b0af1d2225170e915b1f4bd11f11f0fa6d92318a2cc5e88b1de26e5388fab645d6d08b13eaa8c596524a60cad8ef1623a43bca10452f4aaaa616e9085a8890bd574928cb0af47cac8b30af52caa9452423b51361498a3e749e64845e8570bd1ec45847c8728e6d8cb17730c9385ecb31b635c659211d226a9389c9de9b88f8e948c1ae6da6223e48c598e92a632d5f05d8b547cac84f2962ccbb8908ef3a4659531164984fc77926ad86d8909961529d89b97a21c498ef2dc314a28ed139304bd95d0bd2ec36d2516a32d130479b6234939531162dc29d370a73bc3bcd708f1de2ec93a2616e44cc50b69de618cb2243bc4ecc2a6e1b42cd3110a26e548b10a95945ac7797a262418989ae14e4985fcd59b62c44f99524e23436c628a928c36ce913f47426a53844aba474ef47c16e9f8bd26e2be518f322aad86289296659452c5494e2c45e95b27624d53051a6a6588d8a727e9086d9531de51cc391524249476a26328599230e62849889b92530c6b8b12421625e95545d73))))))
(br 140
(k 9 22 0x2ca514548f31026d91d28644c474950af2cc474929e61a45492122e5d8a88a895e2cc5a96223a2d49592f26229c799211862565d9260d14747992132c2cc2d48b94510624c1dcb717323cbb09f2566588b98a5b41d44a8a3604286798b72da264a711723a5ccc0a4a162b2ab6256514850aba3a0ee7983cc9c94f1a2484b2aa65385b8f3242344850b5176a6857a4a1e66185399624a2142ecdb4bc276ac8a91de2dc9893a3153d2ae3cc6087995e5349d87118a9e834959362484cc96d2743e8a50da4e4d28b3a8a1b14f48b96227c4ca6a14b2764994f2b22562d49b9671b65d9272424941fcd128a1b6a88958c32261fc1f54312b5652f07f3bc2cc27455d2f2ec898599e63bd5306592e1fc5189d26a2dc629251a2b78958cb242ad82bc52c934d4658b72a21d4a745416e178a711636cc0921095a6a2e68d85ba964e45389e8752722651d12b44c7992f11e5949316545c22c2744dcb711e544b30bb36c61847a7e0b354421c8f13a5fc519262a24d45445b13a2244c85d95213c4585689d2a25b8a88b325c2dc8516a6b82cd5b19c2dc6887b14a5b45a86718660c9b8d746d3b09c8b329644c7989923625c9325e4dca18fe0b11f42ec950951663495b0ea28c458850bb29444cb706130c3449e95a152498549ae10e2dc618970b219c308550ea194ca98a2b64c85896a579da15135d51286594b589d26a16a5786d97656c4b8951452866889a8f64853b0a29a24d4578db3cc26a6da9e1514ec5ad5929612cad9570f6304ef12126a6583b868946484959650af2648a8cb13b4d45ac4b0db1e6a786da4e1467693e1e609f2cc5791b31e5ac58a6a59c7792b27e538768f33151f)
(br 138
(k 9 36 0xd73124ac798455444f87111e2cc9a96a1124c85a94245c9896911a30c670aa16c3f8519a23141263388909330c2a88d1623145b92e0aa062748c51a25d823c618ceac8508d724424c538b216e36c5993b11a5a44787f18a35c690992b2428a9125186564488850bb29c508ad13113155cb70b744c21c89b3228c1a4b10a922e628599352d42869d82d4694c5890acae62b27985ba864dca79131462145889d9da1f48b82a53b624e3879b1e6749785cd590fabc9256f406916e584428ad24a4f4db5a430d591592842a5890a95e41a49113d2c45187226a2422a4bb24a8f83b91724622e2d53b062a629096133224c428a13a41dca79132a63a44ed17117494428a1162b285d9a218a1692ed891d22d4548b8af26645b9612243123bce932a4c4ac893142a8836cb515223c3e8a724a24424cc31624c93a1462cc688b727a154349211212a42651309f19c8e8ac8b1226544f31511744ace932c14e2dc4b93107f344670b25e86d89a8b4ac24c93d0ba4c41a4284ef0e2265591355444f4388992f42c2db8133440fa4c9590c41dc50ccb1ae3152f0598d23bc4ca261352448e8a12622f42e9891a2544265610e422e6045e8ef1a5211212624f4978911b613a68af22565444f92127a588b48f323a24ab08ad92545c5a57129e3429e8971253144c8930f329c5958d189214ac8929da2b24c57915923a1a29891329e4f492aae2b25889888b9531de50c9593d2260d2928a71a2b494f2b22c5210768911a25644989913a29c5b8a15a4428c514f2cc6588308510458b0e5489292b24253c8b88b98a2e2a88ef3a4af)
(br 142
(k 9 34 0x26a50c508a51fc548d112a3cc2b83faf21c43195e13d50c5891715e30cb70a725c2c46891227c29d5b1b61826b93b09f8f329c6899616928a9e82553d6342a8353121f460834a720e42bc6116213e29c8908bad26b85789f0aa3446d8d72b6bc83488916220d6f05509f2bce92ec4948b89f1a230c4c86213e27e928d11862648b96613d29c30d671061869b85896636c8b8d719c1963a45885e90e4fca70e21cc318a313e0e92f4b70b763c14e9eab65bc8b8db1860b12fa539666749d8831ae45850d392d2514a995722e27c9f92511256c9b8db0c32dc30c939450ee2149195b0ce55c44a7a27a188588b316e30c8b2765bcef1390b09575e4918bd296304304c326a56cc38e925e4ed3d0fa264b58bb24c27c2ec989612d46087d17a48427cd11de19c4c96b0ef22d1313d061ae25a4799171394dc9895b29caf98913217a74a3616627a539690bb27c778af07f2645889ea761124993113d2f4344db2b2a88225891254e42bc9926224eac84fb2e0934e4db1594f42a45e95a15a4fdb113512536c54b4626a5984fcbb3a449d9505795227caf865aa2bc8598b59392625c44b89f3625e8d716b36cd187732a0ee3f98515a1b6449253bc2a457d390db4f4a8840a6a2644e4cb912059564710b349c5449703f9b6779a28f8164a70a3a262544293515a5e4b70af55c29d9d312152928970a72244f89189f26a4948302c952cc84dca763ca884d4a74e444c930db1a28f85a9320692bc24c970872dc2a5252262e6af860a7212e36d1f1321e66889c9861528b88f93e598a18578692cc4c88926e4e53b0509524ec8d8a30ad2bc4b9610ce152458d298d66427e9e96a2649c98917147ca892535ced)
(k 9 29 0x25e0c1112768971a211e618b32a22647493914e28e798b52844bca89763bc30c6d8d716a2cc5da2e1de1428b98a1322245493d4d416e1762cd13117314ad9521e62a53d25e31209e8d254ad24ac3e9b605924452a7218a2ec2a8921debc8a32a21662a25d8db27a4bce90c11471f47489d2643a4b52bc1ec918b714222c518b31864ac4e8a293e1f44c8a732c36c2742cc79b121829ca6a4dc294ed076a8e4895b28652c28d230db4f43b491a2615e74891af2272a2859b2a8f85484e91e4bc2a51319625d594f4275a10b514425e9e8d22cc55d2b09d16e152689474ec16a548921663cc6b88b16e49827ea393d29e2d44fcb72ed5b13d1b61b6a389517a1f4e912b29c48cc79811422f4b495b3bc49430c2c88b3022364a84a94e2b268a7a9a836cbb246c48a389ea464ec9786316e49c77a7216e2ce5da2e27e1d21d259a2e4bc3cc5b89358448cef0a922e9a92b0e91e629c97a7a1024bcc30ef5e4c51351b615753cbc93d12731eb597f56448d950b314ec489aa7e12e4f4aea761528d8539d21e64d52515d1f51f0c115d1a2254a693b25e314a113a5a42ba108e24d440aa298827415529c9a9172bc4e952204ae9452562b69d976214b78799421454dc09d2848b96e1242c99925e4d4534bb2f292865126152958b49594ec4948108b15e569da16e0ac94e4ea8e6586ac9d88d10a53ca39790f31613b58115a284a69a10aab49712a6654a29233329e84f4a70a72a4bd1790659e63b55947c4bc2744f9522847789728a51c6185514a6244589a95e4943cd990921448d8bd27a6883cd1f17a6849e8ac9da2ec3493516e9c82a49322e144cc8713144945385e93d2bc32cb313e21c498b729e17a4599d27627a6d8c50c54bc315170a724a61c2a91b29e654628bd47ce94842845e5390a929a4d4cc82932a9e8bca3e194b1)))))
(br 121
(br 87
(br 109
(k 8 28 0x988a79172ec8a85dada27aac96313d1352eca8a3a0b11fd1909c93f2ec8e96332e454abb0e10e9d8c38ce0b35cc97135122152478ae17e29e57c548b9a325d8a30bb22c17e5d8be2e22a49e9591da164908a317a4d4231822d48aa8e49c0fe58892a4e4542a48aa6224e4c4428970ea8c9962d5351321d45e89112a23caf93b15223451d1905b2c421d250ee0a4475152420ed305270ed2b42ae5f93a05b5ac3993f24655ccb0a7aa229e9a9192ec2fc62d4746c53c55d351524853147c046a76b9a7a51c13d51cafa762a44685747c4d555171242479311164988c832d4d2ca47c919552da1dc4c92f2a64fc9888ca4aa38a3a7229e3e876aae24a4c48d1392d45c44f52124a4bc19d312a6af84648711a494cb99f25e4f4af9315ec1392d547196312bd93149d13)
(k 9 24 0xa782c90e27aa189713b47c97862a525ac76844d5f0771d25e88993d5c4a183192e2862c84b91a24a2e2a890e24a4e4c516d18a4ec6191d4a53f0ac90e4748c9431962c4899230ae2f48b0cb17724625d2509722c15a899da1da8c8bd2a405e89622d3d564aa89ea52494768a925e5388a9512b24f44bd192724a5470bf16656c8f92914a44c44c5e8a5252564a929e24d3113f13e1dca388ea9e234538a925453c2fca728e2ec2fcbd23628ca582fc4aa32b58ac9193b42cc658ed22c0fca594f2a43b4971314bc53c2cda728e9e84f49794721c5fa4a32e17ea389d17622c9492519621cc318312e4949f23230c4e89728e4c43baf64fc2fd8734617e3b53b0b346c2ccbb18b5ac6588c8a327c29ca925e29e4aaae9a81734d4872524c48f88f93d564548bd232599431433a418659a764bc2a4cb1190b64ec9511f44c768b111e9381d256ca52cc9a96b2ca51c978a184c5474d4948ada3a454bf0bf166619230bf1822445085f11e7689285fa325885394349d170528e222c33d4d1152847491d17623a538475792729e85f8cf23e4544692716676874a2e30245c49cb34944e4ac8a3a326188c8349553a429d5914747c9c9790a14f53113123e464308492729a83a4b32f256c498bb10e29c4586517e14e4a88ca2e51c3a47708d184084ad1da4e4590aaa6a24e9ea520a52ec4189313e48c978b326a0d26242748a94e98865a3a4ec28e068cb22c3b4b113145c2ecbd2a521))
(br 97
(k 8 23 0x274b30a1a7a4cc2b9170e64c4a11223045e89094708e4cc9487f1da14c2f96b12123c4492e0ba2cd371a328c52d2f1311374ec62c8a88f2f44ec3b0972cc4ed3f0d24944ed2118a0992f41ec59887204b288914b344c389127ea18a5a2e5f89c84e8a50d14ed7f30228cb28ad14222c92a3618217a5ec7b10a0f69091b0bf45c1ec8711b13c46c3b0872cca70b31462765a9271822445088b17a225130cf065d371664fc2399e19e15c9391552c898b622c22ced142494c593314e4f89d91312e55c4485194e5d84fa6e554479212864f4a38630fe5f9271312865e85fa2a28433c508891744fd2915a3144f413a3f87d10a4845697e51c4b8bd29c25c8b0b51062344788b09e4544f497132544408c50ce5989089f44ccb)
(br 137
(k 7 21 0x16a13a4dc4595308f46439a7e50c909372a61fc4590e3441dd572ec27647966166b182ec9d28c4646723623e6084fd5f2ae58c568b32f628e5494332c0e2438ab89d26210e9b92133232d19122232b182a9b6286238bd15326e9f892a3617a2b8658ce5f89c88f1524dc5696311646c6086717a468498b317a22cb58ed3142f66d8671165945193d28e5cc628bd12129e314688ad17a2a45a86732d27)
(br 82
(k 9 24 0xc50b312129c9496b1da4cc549172ec928b52860952ec0e24e9510bb2c4488a91123a49f93e46d1f0a724c3a4850c515222c5a90611f54c53d4326658c428d111f1514fcae94718a12aa98931254855b1295ec2665d9452d69a84a48e8e912a4e51f0bb48449849a861a2b58ad90ab9849a9626a25e68aca13155c4c49329e5951b09f16624c5894318a1622cc6728e3b44649aa422323b88c80d91f0c64e89126268a7610a8b97e0b326e4fc9d13e1ec1ec7f1262244884f8b32d41ed3306728c568b118a22c8b8a723c4ed270a7284d10e22044a88b2422529b83f9522641946909724c508e90bf5844ec989512ca4d4999231324e54311f2244ec6884ea6a22c4989a8ce26a98a322623443453f116a3859868a6a3b8b28a8a8a52c45a4a17e34447c465572cc908e92621dc0e25fa4a2a25889ba668e816cb32961665aa4e0962848f95b13546c938631622346294e678344b316a45c27d371522b44194726612e5882ed730c625c8c84396623e4985da622e6c588b93120c2ec8b8991dc4a431921274464851225f80ee8f88712ea89452322a5250bf0bf2744889f11224c5688b1424cc5891e49cdb)
(k 9 29 0x15926e50c8a94d0ce1161a25999e47cb284f8a34ec1f84589e99e4290e45c9888317a0f649845cbf56c2fc8b8a91cc45c5e8ad1622a46088b1662d853a360a947c688bd22e5d821c5993e6d813a5f89f1422a42eca322a2244c85f9d213e6d8ad10e2c491242464154b31dc2f45d89d13225e6889f8ba36c5a8ad16209f29c5697e5c4cb13113132c5d8c117e484949191664b85084a97a2a4748658ee2b44dcb113f54c4d4830cb49c8b89b9b614e8d898943143264bc8b12d24e47491b2fc16a3445d99e23e244768991622d42988514222c9f15a45c4b81a26088129c1fc8b22a1343393f27629e8d84b9762c411619d730aa46ccf09fa86498508850ba2049f12945cb317719e5ac8b91b0b6418769250a62248a94f0bb47c419b60b51544c8a192e4dc5389508519c23e8c89ea6a45447ced2862c4538598d26089aa4245c27c8b9221260e218c9705616a0f8a702b19c8bac646cbf21c6d8991624bd510c611c2b8710ce09736ccb0bb4d413e8fa4e12a609430974dc25c25cdb2862c4870e91b64191708b0aa56c4f860a2e2145088caa224c6594e14e304389270ce45c65b0e48450c8f8539624cc688ed0ea22449c9a9960ea38ac60cb27c768890ee18c4889d9352ec154b113553c60a7e26e1a2b98bd23210e598831261628f89912525c25c950bb62425c189463a42553133c55c5e825d432a24e44489916228d1f0934c47486086d95b544c385897a61449860a6a182c49314642f4a70ed4844d45ea2e5f8928e926e8d8fa8e82ec2ed5922a2d49e8bf22e2244c93910e2c4518a70bb36c912e2544949191664848f)))))
(br 119
(br 109
(br 88
(k 7 21 0x12a2dcaf12e1824189f08995e5f8b304b96e3043f87b4cc1851f0a50c1116578fa0891f45286128c49c10694a262326b93922a6045093213b2bc9308e9d2489d247c9189c9421a44b89913e514578508c644c5f8749164ec0c6528d715c51d170519429984f8a32724f43389924c474579225a82bc7d16a29e1b42b95d0ea4cc408ad15220d1312245c478971422ccbd)
(k 9 35 0x15d0d12fe49cb08ae2ccd784ba563a448a7624261913344c297d2e2564ae8b716aab83fa4a1291869e9611295742769e95d1295bcb095765d732be07d554518a7a7a4945a96351c4a43faa60b9aaacb96f1462149295367415c770276579a25c4369531129495d5449d15751415730d2928aa684b8a3a624f45a95110a244938d729a5153327227a8c8a38b71825843b89116a2245987f129494cc939266465350a960427a4948d94d2ba5bc6089390a2dc56a522529984d3026643b9392323a854a3a2f42364f5130af4c433877146464488d705794d13b2d6ab9514a4988d72c22044896328a6186b8bf0af2f51d0bf1229c8948d71122fcbb9451221dc4ba5609d27a4c4b088723a2b49c9192c623451986908948af22c23a4b88714a2bcab92b2425a813a1494717a1fc2ea5222cb189511a30e9e94523a1dc6b8a31332d448a6a4989e84ea523a49594524a1fc9087723a4e4c08bd48c18211e578a314f11263c938af21c4f8971521a25b8448fe295291292cc44c449266042dc548af1661fd1d09f2d41dcbd28427c8e88e91224a919212621125749592323629492a521122cd130a54fc4784fd1323616a6b96e2b40fa518550d2574918a911e5e89995113235c931222a627a8994b1ae4942f45085e9a249d1d25648c5b95e13d2d4998c124e2643e8d71222f2578b34ec35c8984496e2d41f53b26624c624949d24ea3e0b3284579472c6244a291d09493a618ab9731d4c087717a4ed170519352f45b8304a32268f88e9ae27cb084ac8c8991f4478d726e2748989495a256b095e3a45843a8bd48c26294a4a13a8b8948949133443b8931310ea8e8899892d4475371592a252c7495f47c5649911358c25647d875749291755d15))
(br 97
(k 9 28 0x49463c9988aa965542bd890d22564994718a9a96716144c5f84ad612b25ecd39932fe2153d14322631581099534564cea622b224aa5a7222a15e5fa2e11548ca68c522e908ac8c52d64e4c49673061fcbd85b08922ea597929a51c8992155c4f44991617a4cd190bd0ad17a2ae5ec7b51c29d9d25607f28d3514a2265b82f4a322691835d2b24c5646095728a1a4bd85527a214908962e629cc712b05ea5651849a2651c4844b0891fd87151296c0890a7e0a32ae29c9317715c9b91716e60cc087f0871ec27d470962d649452d8148c55c3d93926a29d272bc21d3923268cc18a544c9e849af64c4ce94527e256515ab0ae1263f88524e4dcc59250a1314a58d11821135cc8922d290508ce286579210aa24444d2327a22d1d11913d44c2aab5820cbf2bc439231192242a8499832462248b0574fc3985f8872144d56f1354f45752128a10e63939113305291372562d4939231824655122e3562bd1d0bf09391319c9d4cc2788e93d1753b)
(k 9 28 0x1290b73144488f14a284b387712218a4f4c72ae2f43e85896a2362bd1f05e932314ae8ad162274ab8b645444c5b814e2585b48c1622d91b14e57c9bab618e1fc932bc2f8918c726257c910d118e3144994a0b118a579160af09122c9889d16ead98b33617cab935296a3829cca9592dc4590e0965cc5395723e93946132314ae8b715c2bc918688c511e2242f88714a2d43e9351261624593728c5393e2462764a49191513e8988b0fe15c3184b26a29c8311b4cc4ec4cc53858a363042b94b48cab82365092915e16a8f88d8c20965288ea8624c9988fa26518532765b95f0949263148b35c2bc2bc8918253c8995f46c9396d2b223e528730be2445e8990fa31c0992bca70a72844e4930c12241147f0c12b258850a9a5bc2bc850990b11f4bd1292745cc57a42918538c70be1fc899a213a2f48a89914e344870ad1a22249893526e1fc9f28c9d889a663d854c16b54cce96d0da4c8ad14a4c4a284ca3a3149995d13a4fc8d88d96a27c3b85196e2b68aa264997e45c1268994f24a12c2694b2661ec31c31d332ba27ca78bd1822d53b13a12e22c498459ae2f4298452dc47435d1b29c1429984ea768b894849a663f82dc928b544d1511709344c5b98a16e2769994b0b61fc8b91518a24c458af14258535057af25748f89f29e1d29287d0c244c588ad9264ec999170a72f45451d04b2d41ec9d08f31432a152c093b0e26b95923a2f4b707b23e314a50a51ae2bc62a3618e2dc8b48cb30989264848a8c11a2494a78bd0d713b31c5e92744c2d4a79312de9a8579062be2b95712e2fc4f93323645d2b)))
(br 107
(br 109
(br 143
(k 8 23 0x2a244ca993f5ad7124e52c4fc7532a4f4af9312ba0fc4544651d05a9529886926a9d9450b52baab8b59322ca4548e95f13b4c4d0989189264ab9d21522629a953494544ae9351da2248e91548c464ca95533215274a4216613a5f9961c4c788a13a5292723213a5b81105617c294a31761764385d9122b42744c8af1964985d8b7146548b589da3648c898af32a1f4498993b42bc5ad3f1d26383f89d17e31c578751136145b8989520fe5d9231af23a2a4891266085b8a50b33364e83d97e2b42cc9909d1f42dc750652c4264509351521345688728c0a489996142304588ba1422a45191b2243b4c703f226274568a303f2a4bb07f2be5796a9489d8b3132474898bb14f1fc6153331226a928c2a4616a264ed051a3a265990aaa6a8d85b95a0a54a55d0a14841fc4ca4e1da4a88d26224539)
(br 153
(k 9 33 0x16d3d16254d5f0e2574bb24c488b508f2144e91b27253454d1d0498c1465511190232fe9d92930a3a4ae95329a68c97061a7a468b988111a5988e94249c4e45d96e2be49d550cbae251857d19146574a59512722748a95324645c9388d59c15f5cc5991b4645189d2a25349c88d2aa9a831c5d92f24c5186910a19c4e91b1662d45f92322e2dc44d291cc14c5aca68e90ea6845baf64a44a473272252919ab0812d423d174c426a31875131534af91524e464918992a645c225291fc13a988509394f54f0a911a514b69272965749c95129e28c4bc949264644653d151236399531192727687f12a534252989420a14c52313b45c34a49a6ab28949270a924e8e8bb11a54c8a9194dc32a4ea4a22a26a94a561862b41d42311e2a4468389664ec518989021664c8748898a94a4265190a9474978a32724982b8b514658851842952274488a2a2a12663458a761e8b38b314628ab2a4e658658cba62284285291315b448d4f15328c1a48d13124c06294aa22149a8b896726e28a9f8a31661fcb68a2aee2e2b194f05354c58c6916e23a42876a3645d1911525245cd3a562561a432c9d4959d)
(br 93
(k 8 28 0x9a895a7e2be9798b1215148e8499295445a9250933049896513d1da2a4948691822d51326e53c53523094926c0857d7f22c8d91709310228c4e84989d2242c84087d11e5889112a232608771192d4544e913d53c16cb722e0ee1028c9160a54651b1194e42244e91a0ca1da1c45b2a49e92e4c43b89311e274ae99712a5ec46d3516b554af88ca5e26a9589111b0ee16c1f49d55c4745b89112a4489fa2a25230cc1061a522d68c92b62453c8d1ab58444d390a53a4694ec22ca8859a524ec4783ea4627a8989112945418d2f13b24c24c458750f61f45689112a768b291545caf)
(k 9 27 0x2d48c88f196264b10b545432d130a92cc28c5993a25231c4c8a60b7256509da16e2265f8c116c2ba53d2905094644ced2a217ea987722c0629485ac695946592b1af2245cd89115244225610895e42951309d2649c9868ca5e549572561d43b4bf2a2304659652725749881485282946410ed7a6a2329e88cabe28c5759512b2a42b422ca914a4f4979572562ea522561123b4458e2aa8988ed12b4646312f26a2b51502c8e24848c8fa1511529d9622327484a5350d25545497910a5ec4aced2ba6043b9610694f44e8e928a244990ed0ed2a463a261120b49c88b0fa469262764ad172462a205aa3a9ea2a2bcaa94f24e624b496b2ca27a92892a6a186989531161624c89ea7224c4d5190b70690ea2c4a10fa2245f8c312532c8c8658ba35e2bd150af2724f48da2632a1945f94f0ba4655308b27e498578931965aca589757c2245f90e9488ca2e2c216e4d4a89270ea57ca68990b50a92bc938894a449a7a16e8c96522e1424a523113454464c309e942928913b47f08e89288912a274b72da4ec9588d24e4d4299314f42248b22624c6185a89d0b7226619510f61425284ea6e13a3a92b0892fc30c9312b1f44f46596214622caf24a0fea78304891262ea522562bd171290a330c398749061f44ed2312b49430d131268a89d88d26a5344d4b6a524bc5557b24e246a79892a21422252b0914e42a5150a959427457a4a17e2dd373b457))))
(br 89
(br 139
(k 6 12 0x9b8e926211a5d874a524644a45d8ed27695895a2a2364389591b0fe56cbf13b30c6049da660f62ec464830ee29c3f9252521ccb1)
(br 145
(k 7 18 0xa92264943045845d4f427481121312518678ed2644e4908c12ba274951250a94f4b1153302998a9828c994949f92b10a24c9d9155441329c8b747c9c91b29a4ed3d0c12049a91f0c2274a7989186494999514c45b43f85ba4229436890a6a14a3b44189316a5488993254444d2713514620c5b9451329c89092b0a65cca791b1c40a489979142174b14a432c6549d1950a94948a94224a9593b12a24c4c865a6612619cc7131474e9)
(k 9 23 0x484b71861164ec9314e12c1a4bb26614a12661a5623e3229d82392611a9c87333c4ac208a329e5789085496e25c5193311a2641c52b32c4fc4f48ca4a2d4908ba1963a4c70bd9390fe54cc31960934a55d061b0eaf8b107d47c5a88fa9e23250c2fcc34cc6bcbd91f32267c3b96127aa88998bf15e4f48f93149423e9d8bf9865851522a2753b2424944c88b16229c3d98927254432c495334a45784eccb47c4547710ec182529e92117b24c518952c25449c8b12669d8a724a5d88a8ae8b54a49287d2662fc528950bf274294b116d14a4c8998b099624c4e92546428a5096d1329c828d251264549095e1422649c8bf30ccf4d432c9e8ad93929a9984a4b51462c499a362964cca70a58b52c26795f67c46c9f8a72962c4bda86276584ca94f0cb2762c5431822be1869f8cf4cc3d8a32b6c18254b73a44f49f9331463a45397614e2d44a4c332a908508812362c45d8998c324d6713b1768983d8932bc14a5d89712a2144c8a711324c24cc315e26a4cca193724a47ccf07b14346c998af53d5313318649c5398e8e89584ac21ca924a8d8949862e699854a86266c1845abe5083da262648c850d191290ba19c238c4a86958a68a944c9315d0cf4d44399b30616ca19952f656c49846d2914654d2b226474afa3e13d2844c95e16d4f4b884f591126948898e22f650cb6af214f1a56112931c4dd152a22264c93327e2a29589e93547c5b450cbb23e4cc1c52922664cca89eaf22944d51d121186b098d2fa2e255d5116d4ac2ec89a2a8c8654898b709a55c9e8b5484b697913256c9b92b266574a29355353b03491f2c4578cf4e4ed)))
(br 101
(k 8 25 0x770539164993322a61ca792501d21d2a1a3a58c20c952dc9588d2a414e0e6579524cc2f89991e23a4b82331e97831a2622618c4ba7611d2544594d11d2c4a89652ba6249c91525249a7e092a7e2749e91b2a44bc74a9a1f4988812a24e48ea4612a264948b72324eca594324646cb10ba2849285b9060ba4685a92e162498990b716a4584c95e2744c4952a45a48a8b524a4748c9394bc19c4748a94d2ce49494a7e4aca88710ae4e5334d45a44743f8678e623c23c832265b86bca748c1525a9624942ed2f1193142d5150a299e57d1f089916948458a313a4988f8fa90822c24d2914e25491a425ac928991ec5ac07d19ca792714620ca69422d4928c50f64cc4ca4616a9d83d95a2261748f93b18a578bb09322cc712b09e92911e5943f95122ca316e454998a72464bcc3)
(br 97
(k 7 25 0x49a320d225244d6b21cd3a565e44853d1735444acbf0908754ac7687f28c4949c8ad1748b1292328d89daae2868a8498b51425e52f0711022644892507e3684fc295194ec2ba4f4a29da898ad0c61b49c8b61024645688c96ac088c88b2144a51d26648c2049992f45c4644e8c124a29c9484590e2ed65089a524cc51824c2b0ae1cd2b0961ecc08608a361c28c8524225e0ed6308922c2664496a27625ced0a12b4484234a129c2d424ca52ecc7)
(k 9 31 0x11d05b16b22c4ec97a56638ad1622542655f09948c908ed0549da5b84e8f612929c8f8579da1daae88522a638952362d440a461823f8b117e4646297105488117e8d87b1192c42d99e0508772a51b0964c4408a50f624c5785b2dc48c958918c699824c57828982314428b519e46c3ba4625499ace1da2d4ca92f14a4744888521c4e55113a19e3b4949672a656c3f8c515e458554318a50b61dc8f9152a44787d1626649489d11b4ac188e92722724a8ad1192fc498af18e9083148b0bf1821843b89498e2649992f06758c3f9261824e89095e2428d8b50a91165b88e92a25624a63a461023da265191716b0b72762529184f11d2865749492324a8995228c4a4bf0a93a412694a3e22624695ace15e1165492316228c4199e23a3b49509294d0c22bc3e88b4fc498ee1710b14ec46d3d1262bcb38952a4a89292722562564985322c254254af2fd350cc89512b4eced2e22d43b91b0aa2bc3e857a6a4e46095126249453a5e08f9232564ec479290d25a8930953b433c4a95e0dc3b42b56d274609521f4308a755c3d89d8254ed14a8d8732f216c298a315a0349da9d9310a64e89a83b9524e49496a664928d289d2bc5383b457a764745692914e4e45284e9d211c3f8c510e11e1dc418e915e5492b22c3b404760c579da27e8a95713a548769291f44a4610a92c4cc9391d24c4930a947d2105a8a325e5144bd5713125e28d3b1193b44a8e912529a8989aa4623e53952b2810241a322d29b92f0632762c44392f46c2fc7331e5bc8a898a462464488ca664a42bd2b45c1162a412a9f8621545192616a1164990e10e8b89f8ee16a8f87b31cbb)))))
(br 103
(br 97
(k 9 25 0x1570ba908ba5e82790e4aca6868976908bd24e4dc239512054314725616ca316323a8d8d1474bd00351c52ca7056418670b628c9bacea38d115712cd59370b62ec3d8473025952913d10299820ca748c1468d851a562369088e8ba16c5d92314c28e57899142294ab89709e10e958570ce52d3b06894e2742e9250814846d053a424d43987f0b61a4b29450da24c9d8b52862ec5f1210831232bc5da862645284f0ce2465192726e6381583f0ce64c258bb2624749b9331463b49193e15e0d29091627229c3492945c9c92924211c338692465086d0e210a498730fe27c5289e97a2c62781843885d2842c8851261fc4f96a4642d4019604934642d9172d2314468a714a21421c692042bc4985788e4c849919274b30629432a22588717a16c8e96524e46d2f0691164a41a4970fa12e8c8908911164f88c98a09e464a71214e44480f9321a24e8408bd0ae9351649c961132194928893442853d1253145b494a5646412918c4c481344a38c52325389887f1169094613a2bc9b85a8ba5999610a276529351461469589302aa764583898a18a5386317326a45c2388327224c9984b2ae126464b387662c0ac49a561f49293e08128c3d88312651c9f8550d25143448910a1b49787109bace26a4ac9ca6225ebc93e13127c45a3a2325a8a18fe10227a9a91d25222c68a426580fa4caa20ce4b93b2861641fd3f23658c45848497154102538c60fa29c6909927c20c9118a2864ac269310ea5a46288110a484498692523897a2ae32655d3b0f650c8d8871264e49291d2ccbf)
(br 101
(k 8 27 0x4d42544f9a22c44b8689121464c8711d223a29a5487717eb197127e26a0729f8594744753b13f1a28a8ce50c9b92f027d3f4e42e8aa0b12a468a361272a45f8951624585f93a17e2f41cd152642c45c51f16a2fc9793b13a4dc388c52ba448989d2488689374a40588a72a49288916e2fd1d4fc938b313a4a46914d2d649c48c691d22649c91b27e4cd2b2324844f4152688a70d2989892a24e43e897a521524a5150772647485a96207b3444f95114e2649c8951d228d7915902ca6a0853130a4a5210e92b2a684a89ea4227a4a49ba6a47c8c93b2569384d53125248cb88991624ac3ea4a11f48c4186304a9a23a8b30d24943d86894626a588154d14842144a8b12dc1ec5896a16e264e9474af)
(k 9 33 0x14e9880424892108d3442846316a988ed0832945b87f12b14c8da4618e27257a5e13d2bd270c717a0e950caf2522942985b23247c9da3a26a14e5e8d12569984885f4dc4c42dd1d2fc2c424612c39aae52ca99372863b44753308b1460ca5b8710b720c4f895aae1469b85b8ee4d44ad1f4ec55c95a4e14e19c9313114615849c5b252928639425285887607a2d45f8b10fa644494e914247c1793d1468d85197a14e3024a4a693f4c49298f0ce47c1d84b07f16c19c91aae2363b83885b1045cc919434ec4ed1913b4dc22d2712726226249c4ab2a958949192568b88b89494a7495e5984ad211d22342985aa864649e93716e1fca8854a6627298854a4e094a765291f2e663987514474458265251d21a4b699530e4849291f2be61495a364d4c494d272769611a22044ad1922a2564752912b5744d54504694a14d5913e18e4eca185310257451896102159662fc4189124e4bc2d90e0a72bc1521a205e9089324a29caf29a15e268b11d28d821d1d2622dd292c25ecb311b2fc6395d12145cac9451062447b045caf0578b12569095122a59868a7a0fabc92305995e948a325e2241dce94ec2cd2531659c494295171021f45e9732724a42bc8b92a2467492f146988768388ee4982bc8b906b2850c7492f15228d311314d49b9251124889a9251354c44ec8709312aa188b2fc4c49da662ee27646d4712155c9b89718e0ee5b898a4a276a1898a6616a46c8747c4ecbc8b71464949e839a4622c2765fa861268d92114327e4383b88b2f4c5899ace1174ecaf1d22a49b85287687d14a9d85b23e4cc5e9590ed24c46cd124631c5196616a2cc1a29d95e22453474bb)))
(br 137
(br 91
(k 8 28 0x5f87691a18e478a10c62cc176159274b54846893113146c9c89ca4a0d24ea7a15c5d8d113e4ec4488f29e4e4c094524a948c70ed11f4fc670ed1232ec4e9161164fd192c63984f885061284448570bb3b4a29712724ec8c8bd4bc10e1625087f29a464948aba362f48a865b3219c7318258c47cad08b51d1d09f1525649d89d13b4c49c8299954a42345aa3632e5f847a329984592a0851669d93124a1fc3b44e4b547c308588ee09d47cbb0a9344162a387b0fe3b48b055284224c72944941691a4b1a524fc8f0ee0d28c87694a24aa9845a7211f5ed3123a1da8a8528c22f44543b54d27a5542148b2724ec74931246475210670f622cad08f0fe22c508e223a4a8948e92724648a8b114a0bc3184717a214b50508ea2a44c49515a294429153442549791d04e9425a88a9a26595e09d08b3b4570ca13c2bcbb057176988418bb55c2b42f0af1fc2524949d32c2b51509d4cc224bf09d2ccc3)
(k 9 27 0x9d4c42ec578b392326624a48c345290af18424d3151c23d7f13123415ea398f32e2cd3d1fc53451d2919658c95931246ab9530870674f53b57c4ec4a47f5ec2352f087087234630ed15c5e49c94d4dc8e84384584587694223c328952bc51c40a6e0e22689d304448a51624cc398ad1222421da57857a5247498823a4a10e4989daba10e8f9330533443445793e5d85d89123a4549997a10a284b50b311d11f3444c88b2bcbf93725e0e6bd9965484c8a38aea76514978908914f4658b10c6af88723a3b85a82d44c9524989c94d4fc24c57093134918bb0934bc2a4af1311842a88b0ea638bf0cb0d12bc438bd0b12fc31e3fa7a09d26290a8e31e768274cb2a64bc3b97b18258d5704ea52224b28ed0ed54cb392f0bc1964fa6628e4f48a93928a19c9987747c13a9e8b123e4cc5f96622a47cc7057a5e53498a4a9389993d2724fcaf13e54cce98d2ca65c9ca5e1dc5296b24a1768e89d96253c24d4d2be0fa4841dcaf13f454b29852a632a928579794f422a9d9121765283e8bb4744bd3351c4549794d1474756f13d11e27e8a8b321c27a8a8b324246c9894529a22ca789797657c998fe22a0faac91d33a53cb694512f534b28c330220c5288b16621d6716749c28a4992f17a32c31d3b06896b5a54706a1869e84c8c228e9b94f0c31822ce5a91219651d2716615e15e639d20fa11e1f4af0e65885989d9829984589795e344998459d25d8658c71769289e89e95e8da5214f0a917ea389f17365c44ad215e15e2ec4189f51c9ba7e2d44296508b5ec2158313d25e30c598b51474fcbd9731fc2d56313b5bc5953308727e499273b519))
(br 97
(k 9 44 0xb30fe514ac87b0ea244b592f1121f44e8a5146498cb25ca693928e998a115e23caa92b2ae21c6392322e18c5b88d24e62c13b1354bc6911e66432d232f25348b93a5448c85131211a9c8494c45f5211064dc49c4f4b717e2622e226a9895125e6583d96d27a32eab92f4dc24665a4e19615a9ba664e828c3d8b72744388f14c32c5f15117e418b302fc65a624e8c117a3f85f89a8bf4f43288914631c569261662fca29892da1fcb88c11323442cd270be20cc0b2a1632fc24d7f26e1665793317126a2cccb1a28c8534ae93d18e3886bc934d4274c3abe0e2448634ad2904c4cb33a594569952562fc9993a5149c9190fe474938b31294f52504bd1927a4eca397e48c9985f85fa5eb989d9062669589885fa324983a92b266b581fd572cc4c52508f137674bc847a324ac24c274d12cc244a88694c45b9968a84d4598b711631ca28c10fe49d2907d1668a8948c14f4298608a52da584aa87f13e59c9191e1668e85f8a54645184495a127294568592bc48825247a6e474959271125085f84ba5631c9194727259c8d87f20c2cc5cd196044dcb39552e651565127166929da12e46c28c464af12255d3724a474bb)
(br 87
(k 9 28 0x11b2be28c47d352a25842fd4711e48c5b8c70ee1626588fab227a74825d212d264ca88b711f31cab86330653465ad616e51ca9a7223e2529e93932e4d48c9592da31d4b0a996665cab95129623c65a6e23e958c488daa226aa596d0c6584749372f62463b8bf2562b89482e8ed2cd1712211f45447c478334a44acb30c3a6a9e8cb22e2ae9b9231461735ac9e8c6152978549d233a5b44c91a07323c6596e27ab089e8a31662da8d88d26a25625d570ee244a396153ca682dd294e4b51da11eb59ab32e584a793d29a17e5d8768ea4bc31c6723612669c970ee11e5b88f8769669b84c94645c34447cbc94d2c249a8e0c61cc4996232d194ec1fc4785aa7a25c3b89503aa4a344aa96b2360d148ccb27e4849da3e17c23451a2a23e9585ba6e09d4d4bf09489511a5648aa3e2f4a693b12e4f49b9660e648d171161662749293d2522444a49e91e27a3192f13b2fc48c8b22a1a295891a2e5acbb07d1934bc949269884a4530c1a62a593b2c22528c84ea6e2523193929a1665644ba7a13a9585a8ae22c47d2515325658828d1f26e7692f22e19691a4e0b517e51c3888d24c0d85f8ea2764e98b30659cb58d116e1dc4bd370a332c8b851a4a1daa7851a4e24624c959272c5630a98a99662a2918ad47c48c8b2d60e618cbf06893e25d1522e11f2c53b0a9a3e8c89aa361629b89289713e1a24a89111623e918a9ad64548b97611b4d45b91924e4bcb585717627a9d8b126e48c489472a676865ac611f464b58c728e4c44888b15a1f4c39512f228c308e924d1d)
(k 9 30 0x2669889f1534dc6094f1622ec13a988c12364f4b895147c49d39089464769170c74a49088f96e23e4184f89b93d262938b11314cca88b7236464bf24a23e5982844b8bb15a454268a31d2598570ea1151dc5086925245c7693f0ce1fc4b8952244882fc2f58c2325991f0c219c518c71d227c3b9264cc918488a103f9664f85318e2dc919630ee22c23e568a313e284931624cc730872765e4aa8e924a284a88b70871662dc5189f0ce1451f0b324a8d88b1621fc9190626a4dccb2622664948a89b9da1fc3049fa3e0b527d5109318c545310b309f2ce53cbf0b547d191f423e438cb0ce03b4c70e232c8347c8926227a47c608a31664988f97610e9b8311162c44f9528e82753b24e17e5d9710ea54ca894f27217e4491929a2d6978b124645c21ced2424cc929294ac51c58852c998a92325985ba4611c448ed23a29e9f97112920c8d8ad1328f8b52dc3088d2d661c2385b0ee2965492710a4ac3189114646cb189d21c1da224b687747c8b8990c22b49587d044a3e4a45986911a2542d92b2661f4769764c44884193a1da68a760ee089176514832d44c84190e345650b70b520ca11160fa20c599262c61122c4428ed15a2cc46aa24fc338be0832d44ac499764b85187d14258c459331262ecc7010a948e29591b2ca4cc49c5b81c5294d5311311dc54476a3a1fc2c44bc550fe3b48da3249419c2d495aa24cc499930b51ec2325da362624e81cc8725208c2587b1664e4b714523a4e48509d9669388e922176568c747cbf294464548b726e4842b9252ae13a91899a620ce5185f90613a45ca69511324a4428a3272464a296616e4cc7f14224c28a8c9252c458c9122a32c8f)))))))))
(br 107
(k 9 28 0x1471163b4194b52863045ccc509f4e4b4854a6226e196548751626449895a28e7484c9471312a49c8c15842a4568b518a44a7e2a65a53d0b51da9485aa3227e27e4e89491661816caf2365f84f8cb14618a3e93d0ee1524a8759661264c862a6e1526089f91627e1527696a2829382bd7331e4eca29572ba1b44087709e224769150be4bc588b50a321d4711b25e3143b89493e61855c9f1665fa5618616229a455312c2102a287724a4b457a320b54645289515e3895b0ed284204e913f24c9c91f093095942768a316227cae92307151d290b514a28c4592d12627c2b8af262274a9484295412722645089d256579210c61cc5683b4af2d43ac890c51b4284629620af3148f12d169464ab0891da9f86086295e50d1f0c52543b876894a3e5983ad1f2044fc958810ee50c2bd19182484a2a8e15e2c49492d23e464bf06925615c4e94108b51c4c8e90c6624b48509854a4908952c22b4588811822cc3ba4e14a61a2e092b0a4a46514224e548772c22b49585aa7a21c454af97e46c2c45fa322324484f8bf24a4c49489f9d65a4b185f95e4649d92d12246ced09f97e48ca692f0ee224b992b2764dc8d89f24e2b85795f22c4785f9190da574508910ce1cc5487f116498ab8454af14250c2d89d11e2429393708e3d8891264fc3b48b10e20c548eb51c2fc4889d1424b45995727e15c8f88b24e5588d0a08fe24a5491d10e0fe5a93b25e4dcb194715a2ac27a2456923e16a9c874a821d44c84fa3224a5495e1322745a91d0ae2a48b16324e55c9595d4a41fc9332cdb)
(br 95
(k 8 25 0x9d8979394e4308b32d225e438d10af2f495b2654c1065989f4ec57d210c547c94aae25e9288f84bd8709fb0e8f90e17cafa8627a4ec43a361a28c82f24652f29e674aa8b355c8d8a52da47c319251dc2328a88ab264ec1fc9ca7e1b6465250aca7e908ac8fe2ae90abe574b7963236504d597f2d24e4949532564ed891532dea196d51c11955caf1025744651b136624bc8871574a457ca39a227c50cb3242df8af92552c1fc2f83f8ea4a44ac9b24a4844f93b12f19c318b328c46c4ad2d12d4842ed5315f47c658bd0bb0b66d8475934fc54c9f898a762f4a5a8623230c8f8ee9b82c4af1da28a8c8514b2a32968c990a224514c509695e9c86297a171272a1a3e24a0b257a522ae1da26d3f17d17)
(k 9 25 0x11a2da314bb16a196549250245251fcb98a51669382d95624e4943a9461762f8730a91b64fceb1594ec55c2ec5994b27e64c62927116968ad16a252618a10a110a314af923186ad8948599da22c5d8fe2de30cc195b27e14a62ae6142304b10c524e15cc48e91322c4b597a0bb234529531664e51f189131232285232d2264598e927252c938ee8b8658909d62ec629251665649da2a18a22a19695a5e49413f495472ae24c608bd2a4b5861d254845a82651f3b44645e98610e2948f88f91951c4189b2d63b490aa615250c9289915a4842ec8713b3045e8b52a617c9597b23224a3b85a93f15750492abe1264d9b615216a419232cc458a794a484479392d4196564db47c32c991222422d48f93e24acc88f88f996bd84952115c2cc9098622c2521a4a128262424919132768274cb13e958748659425886d91513e284a98b323e3b88c8948b3614c109d09d162928a51da5483b4db1d260ca391f30a2a44f52b16654c950b12321669f8491165ec9085893647cbd11505d2cc9f92d24a29428e9295228e5e9231da62a4e2522c40fa4791f2522342a9570774e4be8a50a52b44a44a4612ccbb0bb2fa4d8a68be16241826cb12d42a46d8771665f42f8911d228451d291324e94b1252529385298629e28e1949588754c4a4b306165453c8f1360c29189291a49cc5054a9e52c309690831829f89916a15a2852112149ced45caf)))))))))))),
(br 138
(br 92
(br 145
(k 9 27 0x8f93d3ad2b057a964951727e18e2ed0b0bb13e61867ac62ce8d8afa7e58c92857a1238cb295d55c4f8678a64b4b68cba861eca09331467d88f95a13f47c679512369d8b396e16e4ec67a6e0a334c608c315e5e49f83f1f6504c38438a616323e958ce1ec8d9430a4a568b858cc32b4b38b726e7789b8a70ef33d2706332e2d4638e315e4ac50c33c638af16a9ea5e15e9b8a1a4220c50c8492b26cab846cef42c5d877a3e0c665cfb13717647c9f18516a26c9092d2ae5943e909236212959332e647ca093713e9fa3a22e3bc859250af3ec8f0b50b547c6189da5631c578b70acaba30cc999d2c25b45195715e2f4990f63568b8e329607f47d3305927e3a48f93b1174ac99aee2564ed2102f2662dc8593b58c4f52f13d23e7585aa3a49c92a1e15e15e778bb14e10eca8c3276149574389250b25ec9f86d25a21d1715708d524ab0a70438fe3a85d91e30c3048d0a491a3bc5992b2bc1d53b5444bcab93b2a20cc599430fe23c2cd0f14621c50c878b31ed5f0874841d457ca749c2ac2bca733c18e21c428b529c574a30a71467792112720c598cf11411a5796e27629c4ccfb0534fc9f0af0fa2cc3885398e3ac5b8cf13e30427c6096a348245490522eca082daba114619990fa0ea1148f14e0af234312421a43ac9f2c4d7)
(br 57
(k 9 27 0x54d2f2d6136998e326a46c19e0ce778af2362ac2d4d710e9eac61674f56d15752c3e86b9551662fc2293330a2f471a121ae5652112d2be38d1707716e55cb393f1c645d3b18d334d4c89872aa624a595313530cbd94127e2da9095f2a21f69d89f9a62ce58d0b13b38c4f458d3521677885a12a485cd3d21227e4bcef2ee2127496d1c62dc9985053d35c4d567077a7e8587d47433652ca988f3ec5d91b0b54cc46c4d50f30c4cd5f0674ec26cbb93b26654cafa5a23635c9693523a608ab8c30cf4cc608b542c38d2f0ef2664ecbf0911461864e8b526621e858fa1ae2da9d9812ee4b49a8910c33bcaf89b45c38c3590b17a33c3a933265370b515730c9a8b710f35c4c92122e16e9989f18e758af9170fb17e9d9090fe38c4d8eb4942d44751b26a2366b8eb12f31c45d3707f20c2bcb308b98e4d86baa20fe35cfb1174cc11a8d8af12f3ac7d8c717c5649996323a5444e833a5e9f8978bb27e4f8468bb2a25645a89d26627c618578bd1fc35ceb0bd2fc31c9b43c62c638b313e554849c61591322f45693731c8496342c1ae9f8bd1862641b95317e1fc24c770d73a48589f90e14657c758af18c5dcabaaa12f65d4b0c338c424ac8eb1f635c96a2e08d35c7495518645cbb05d98635d373bd2b0a315943c8b8959de34c9b828cc72ee4dd7328218299834d172fc1d48793f1a6544978fe26a544779c60fa4cc4288d1a68e84888f2aa9e8778ac83a1c44c84526a2a29d96a08d4746995a22e43cd706b91a1c47787f06e2d51b11b07f43c568ab23a54c5f8d72dc5ccb39652d654c9995121e3ed250bb09331c5f83e93e2ac1f4d72d611a27cad07d4cc264b527a2a2929d609f2ec5187122e33c598ab15e4cc638911f60a43f8b507d08d1145a86512223c4f8cf18ea48559a62aa38ca89321ae5b8aa8d71a6368bf06d4744acbd4251f)
(br 79
(k 8 22 0x584a091f2b22c2264a4a664cd3f29228c6193526e61d2b11f4bc4dd550bf08719e87a4e26e2665cca9a56af8468bb26e504568c71862d4938b74ec26e4ad0f2aa38c5dac61321c695a1221e49caf93b0fe9284ac930ad4cc4bc5d97e28c554b9986176599d624e4ec59885abe2928f9412121329295d3040fe9596b13349cd70af0b518229d2b21638c264c30930ea7589591d2be8788e97e23e1d29593718654cbb08749c4dccf3bc4aca992d24a4bc2653b29623cb193f1064ccab15909fab218eafa56266a092d26a21e9d96311f2dc7783a90f4dc6544ed554744dc9f8c735c0e223c4cd254fc1c51f26e3bccf0c12acfb)
(br 90
(k 8 31 0x451eca72bd2108a3bc8d84da4e4ec6b8eb0691ec851761362684d8861269a8678c12740ea4d8a75741fc8e93b2562146b8ca07f274c304d8ea5584983a0751ec31c9b1b429c18cc33a418c368412b42742747f1c423a1c9350e25242ec7b0c40f64e8e910a29c7d03a936248638870c749c5585599e25e4cca092526a5dc6091b5745644fd3510a5f8af075a564dc638fb0dac28a08af4ec06295a1219e26a57ac60da5693207b26a3bc978a4a161c41ed5d1323a842aaa20c1d8651865048e87d166488559431de2644289d2661ae5d90b14e26c1d4930fa30ca30a48ad6541b44e83f8ee3a82d09d1f421e3692b2641d4af0bb12f30ca302d1d24f40a86b2762ac439550fa2643a92226628c7487d17624c9da6a15e186518ad1566b84d8a326a24c48a3a126274518bb1ae0743b86311451)
(k 9 26 0x1572b23a4a18ab24e2669f91b0d70f61c4429273bc5e4ad0fa03191a908bd1213ac8d90f212b08af9592da8f9671c545c47cfb06397a274cca5a12608a5e89091eaa81dc9d0fe588468ef1f633c8b95f1d65543690f16e1944d87d1a608a2349d2fa654968bd574162958cca864f48e846956575351ad06318d2ee8b91a1deca8ca88d57c57c5da1613a6786095612b2744693b0ca5885d8d74d47149999513a56a929289925a4d4979331562dc6b9490d72b4938b327a2e69b8a32a618e7183ad3d26e8588f99e1aeb188fa3a0fe4dc4691f1374fc1b8b32d645c274bb1ae13a5682f4bf1544d8478b11365b84c9d631d0f0a309949c49d630ad3ac3acd71432ec8b88b9a623a8785191d1ae57c8ba6e7782cc5b83b8fe26c8b95f43c5e88798e2b431c6d08595a6983f8d33bc3ac34c7f6345590909d13b34d6301b8ac8fe8799e15a23e3bc6787d2743f8c72122acbb12713613663a3a08d0da5d87f18e6b862bd8608750312b4286ac97622e75856a3e1268482dc850051fc5595d0752b49393535c38845cc71172b45d8eb2125643ad51156468164ad0c71b4ac9352644dc8f88f9c648850c852a21c4228978ea4d44691f2122451d1092b249c4d84287520c6b91d0834b42c48591b23a4b4a0b82093215850e22442169386d2642c4ad25eaa8998a5aaa494b18b1927132a195312738c50c92a125cc49c369410d74cc848999c628c9787f26a8d8719275644fc8d93547435c539353ac50c9a91b11b5255d11708a52c45d3323614e9383b8d238c848c69324751f06d65)))))
(br 96
(br 132
(k 8 26 0x9f96312e34cb693b25246caa92745c5589b19628c9389516a2641dc6b8ea0fe9189f95f3ec46c6b2a69588d9274744ac9f1272745f86453d29255c4c8a32be3ec5988f095a7e4fa1613e48c4e95524ebc827d3f2ec524859231f64f4b896317b474478bb38c24ea18310e642c9e8fb2e21362e2524a31532bc2f42d55f1ac20ce317e31255885a5a9585ac835ec5d8bc89d3529485d93e13e555413bc1862bd3d1ae13b4f59123a978554af016134554b727e23c5f85197611a5986397a2e68b85b8932d42ec5f95611e4e89903e8752745512b27c0ee2dd3d07d11a958aaa4e24e6b8718b716a49d411322964f86ba5e2aab39de16e5cc348ab126234b88bd13e0fe40a3a07d5545d8b334d1f14907d12e6b4810771664cc358ab2345f85a98e27e318b705ba3e9d88f9761769787785da564bc5f93a1de4d8af89b2e64bd2312f34c595271c126525)
(k 9 32 0x8e8bd28631c328ef24e2ac4e875164088950922fcc2893a6647c1653b1a945cae8b51362aa43c555590954f4ae8969360a41f4e53323529292b26a21e38cae89b98646c5e4ef1f66149e92505d5545a81c8e51d40b2d4a56a888793b24e0fa7291f10f3ecae93524aca89f0a9985106bc95932a2568589f162594928732ba4f49a97111e07d27a8791b16e45c7d85ea564949a89f30c050b2ae2614ae88d1364949a8d24c8aa8ac9ca4dc4f82c8d24f45e4bb0e526c5691d5040fe2c88ba4e4cc1022c9a917a234248b71626189b15421c3bcaf13a08520434cbd19617a3e8e52e2124bc86525a6188d1625745a89b64464445d2b32a54496831cc34f417a619de22e8f85e91d3ec30d5d15d2d42fc190591244102044a95943c3a93d25627c349322f49a85523a105c90456246b84681367797a0fe40a4e2142824392a24e5a84093e24eb18ad09b08130ce3051ab25d8ac9260fa1026193a16a49475127126254af046a4e2745f89b1762b4578aa0550ba61ada22e08f164c32ba24ea089f1f6186468d32364cc5aa7612a5dc4989f0b35b45185191a26c154ad16a0fa1683f96d0aa1483f8326b8408468951542e8752c443c136b694330c6992323607f25c35a4e26a4190b071a4e7788787d1ca5891f0fb31c43c9d8e523c11e578ea16526c2cc23d173064ecaa84330c9d09b1de1de1dcc311e47c7d93e15e2768797607d234d499510212e7789b0aa2663a847c93214654b508d92e48c8f8ef49c23c9593e6b8778338bb45cab1a5490bb1550e30fa9392d0415449a92322e9b8bc959352778b69712a2154ac8412ba45d670c309d276d4a562765b4ac9432ce57c779f61351f4409ae10f26c7d88f1262ec2fcd708130c574bd09716226e938d70853942c49f176186498aca5624e3a8ab10f08538d3b1a435c2d49b27630c490812b4256879272764ea922c6276595a91492a235d9549529))
(br 88
(br 116
(k 9 29 0x21619c3993d23e4dc4f89e92e2bc9d88d1a646c5682650b29c4788591d2fc5ac5f9de10f2a255527494ae86f4bda4e26c4a95914e24ec892312623cb288d15a4dc4e87345c2442d8bf11e27c9e95d19629c7d93b11a494518d32cc26c4ecaf2d42fc6991d2dc4ecbb11725623c918b727a1f48587297e0fa5a8ef12b0fa5788baaa28c28cad1172442445788f4ec2dc8d9761de15e958ad12e7d89da3a6188d9172565588312a2cd172ba2ac5688d11e4f44cccb2a24944981f5272a24950f08a27c1f4a30b314c5384a8a715627c8b96a21e4f4a18b51962bc9b0cf2be29c971172764a4ab92f0e629c4993711e2344b8a330c4d4679291462b44988f15648c8f9252be5d8c08518825b81f45a97630c5189f0c348c468b721e25c579de2668e9ae1de35c328ad1664cc9d88d13659c938af097a6649c6181896a2bcbf0bb1865b86bad612aaa89494e25627c991562661fd1f0579868b8778af1272fc538b71554bc9e91f34ceb)
(k 9 27 0xd71d6949361631f48f2ee2ee4b8950a4c883bc0ce34ceb125491f61f559075a529d8758208fa082c8b0213b24e2752932c4dc50d5909b154b701243ad812769489d1d44a8810241491d46991f0da4acac86119619451820b0225446892b48ac93b24a23c419910ba2344b8ac9291549b8208225a4c093d0da0244e98617e4ac4dada4741dc2424dc7533c33c950fa2cc1dcbb2763ac26c9d0a74f41f43224d8b311e4e9861731041489b32c2bd2b07b11d4f4619890224ac9b925282574409352d41366b90f07f4d42466b9de09535ccb1851354ac4d95e11eaf90b087a6e42c6b8ef23e4ad2705da7a7588788f4ed4911d0fa1ca6192b1d6698d21025686192b1634d434d3b0e612a728698bd26c2f45f9d61245693219e09532c26c9d8652b250c32d272161ae779175240a4bb0533ac14ea48a491e394958670da618b49323489a9462f45f8ad0822348e9c124403d26a4c89118635c4d834a424945e8e50a423c491594f42443e86a32c5b93d1d62ec4f8ea1dc5f8c31a62f45a86d10624c4088d1461244e83a1325b44884970416c418821225691d06416a43c9583e97627c5f8cf03b8fa6b8ab2761554916d276564cb0da0f64883507b1048e8b717a28c569c111a26439))
(br 142
(k 9 29 0xa708f90226c704d70fe5c45e88f9222bc46a1233c13638a7e0b54ad270b50fa244858d70d750c699272e2554b69652828d8ad0eb11f2449390b3a433c9592123e2449a8d21915645653d382674b69552c26a49589717642c8d9892f21a4e315111f424748910c67d8c38c31363ec74a1e16a1c4a32048f96a644b78d32aa9e8fb13e2342c8bb2d4538c304396a5b8911752c6aa90b13e484879230a9a3e50cfb56442497b1228696833cca8fb24627c468e29585d92f19e5c4338911742443902c61ccbb17e26c678bd1225aa1224c4694114e34c61a7e1531cc5b89b14e624b08f6214568619d24d4ef052c6392249c429a91c62dc4695709a43d611025f4b896d2ca544bc86910b2b461035c3bd1f12e2dc3d9630bf1ae979652ed090da29c4d89e8ea33c429350518a7164678bf0622144b8413522ece48cb16e2d44d9892f4425611d2184491590a597a4bcce9912762ec5ba3e5b4bc9352c21a4748ef5a416e5697930643c9d8e319e1d44d9a90e24d42487d2822d537)
(br 94
(k 9 28 0x1562cd0912b49c9109130c1885d0c232c590bb1c12059d0a3664c48428ab4a41de5189205530c4a91f0ba215910ac8b2424a716e26c5a8ad0a312b2461a63ad1f22e8483e88487b2448ba4e38c49c9f9171ca554418eb21e4dc9b04d9d6538939090eb244870492120b2488cb30c20c478cb2ac47c4088f1a69d819cbb15632c5507593b11a59855a4e23c7d9230fa1225189b16a29c850c311a1227587532229c918cb2b40a63e855a4e4ed295244f450c2fd271dea4891a122b4c482cad24d44d8b52bc2bca085791724e2b4778ab11e9489da6e6544893d1593ec7104d8ab4a4478952823ec468b505a6545682206319e1668495911a47c2a88495e24e4243a8eb0a62bc918950e315eac9de2e22b4191360a428c849962825a8712445652f07d10a948a710425e9e8bf24645ca492710a1f4718e50ef11a5252b03330c569812aa4dd610948fe24c878aa96907d5452b1595c472895ac60bf24d3b1552562bc32d690e67185a9416542867593f21ec0849c914dc4dc8fb323ec9e85785997e25c4188f0af24c3f81fc7d28c9e8599362d42463e94e2aa0c9c1159664c316928614b4aca9ace5c49995912b4a4585a916e4eca088f0bf0d607f0d4b51663ec6393b16e29c47a7a2568f8a89ca8485797b2b499)
(br 90
(br 76
(k 7 20 0x13a3acc0a6a0d2aa9252a25043ad290ea1c49d83498e2fc3ad790fe081245270b8895b5a0ea2047155447d410c3332b0830d0f25e3bc1e8832be42c2bc3923e19d3d1225455915127a5e4cf08325613e3f8c71f62044e9710620c717e3f8653a44d84d8cf1b41fc4f92a0ce204930408e23a89142431cad)
(br 116
(k 8 24 0x3f8d21ec8b8a315e4ec176b19592ac4d8639f60fe878489de24e4286392627c1432ec950871f49e9270c226c489d610a424390bb89117d564848fe1ac518489250c24cc5196326c5d8be83a124a893b30c1de5d95a1d60cc9d8af27443c658c342c12a3488332a0b41c8ad26a5b97649c328830c22143f93f15e29c6189a90e24c9493b16e18cc083b8fa274188392425f8638d709a92a2dceb1371ec275270d72cc274cb0952bc3684e94e28c3083f90a24c5f84f98608445)
(k 9 33 0x2c69a82accb31247c7792549ca18931296f45d8e89022dc47ceb035d493126142912b49ca091f33a0445b9616545cc9ea7624ec88d232acc8554711240752ecaa8650fe15e938c70f629c1c4b70c71d61fc5b90615e4d84ed0f32c690814a42dcfb564125792a207135c21c99aa2bda3e4a89ea7e0ee4f8a1ac21d69285fae25d81ecbb18e3bd490771ae49c168b714621ccf073194106408da04f43f1cc8105a18c5987b0be50c4186512e358758620a30e2418ea03f21ca70a309f1c44b09a24c1d4cb01c4bb17e408b71960244a93a12a5786b9360ee0bb1c49513e194678cb14e24c4e8752c21b4a49711363488122e4ccbb07121c5f9513aa1de4f89b0951ac538cf08127435c518ea102e084ab522bc204310b79024fc1496b13e54c2052931226ce085d352cc822ac218e3697129232c49a5612f4ac9d92310247c8b88f9f63bc1fc712450909f10f10a5e49116e4ec2dc9d0922ec518ad3226185640ceac89d3ac6b84ec9f03d4fc1066b8ea45c5586d0289025549d15e32c4d82295515f4ac9e8ab276274d492a849350518952168495115e1b4909351749b8e20146182d12923e5549e8ef242102928858d7174a090f26ebc838922c0835c2052b0ea5c49d95d15e67823645c7782f24a504b08e28497628675884af25242ec770ca1591c4bf0bf26c28c391224d4618fa10902121cd552ec9390b0ca3492a4844184a8971fc0244a9462144849b0692743ad5d0951244882ed511742746d26a3882883219ea489310b0e4618ad1042ca624758c307a0b42e9224d40886506a074a889d09a0e40c8410691f4518ad0714a461)))
(br 78
(br 132
(k 8 24 0x23c229325f91b13650c5385f92f24ab28729561a42fc7793b2cc264b710b12f3bcbb1f60e35951712b25e9182655f28648c938b747c1de9792b24e45d7d02c93248c8f87715649c3d84d96e3a48d02eceb0fe3944d9021f493839aca25c918fb0c22348b869132388408b70d21c47505384527a28c9f87496e5d8bf0eac885bd1f0b73bc3e89b13f21c618a1a2e23eab9270fe22e558a31f6bd877891a5638c8f877a4a0e29d94110b1de7d82997b4f44945d96e67867895a4e38c9283888314e2ac9589f47c13e4c97e3eccb)
(k 9 25 0x9128c48d17073165244af09911e8788d90f32c45c830519de0fa5788327c2642297e02a594ad0a7095ab24c9354a443c4849a99e234478679a645c1c4bf1062b42462343b95e488812f606b12a578d31d25cc5688117e4fa7607313e4cc8d87f0c642c3bc8f0990c64b9290859325f85709f29cc31a615a8f8cf2cc4ac4d4cf2ac15e4c8618d32c2349292dc43c1a4ef26c38ccb4dcbd89f1061869295909f3bc8f84c887a76654af917322958598e31066788d95615e2ccd304192b30c810879963b84089112a484a4865a5609f204850e2394bf06b4672644b8750aa2bc6995a0d238cb706595e2b427cd319e2165391b26645c5b9d20bf0c497892ad6544a99371c6594a194122e30c9b0619022b4658569322dc558af0e245d290ef15e2ac568c321e91a4e12522e9d9c12c25e41412bd3b102564518b211ea48e92ec29c6052526624e4ac539911762b41cd3d09123c264af0ef4bcc30398d28f8859253a45b9670ad1d2a188faca2561cc4945d981276244a895927a5043a9022162c9351555941c44ca522caa1802a7487d2042293528230c4787510aa497e0c35244c92d28623e9387794323e49d250bb5045250b5ec1f45393d1d22dcbc96724e50c8fa4611f2ec3bc4da562dd1709f24e24eaa89595e1de56840a7a1662560faaa9328f857a2e2ac2bc2b8531462ac8f89b11e978b703e9321a47534ceb))
(k 8 26 0xbf18e2046584ca76102938d7176b68550c324e3190b52429ceb3421deb8827e2c91749cbf15560449d610aa24e4d8b18eb072b48524eb24c3acbb0c335c29c93893986104979611d64695d0b19c62bc498eb1761866b8cb504968a189932a2da35c9795d27e4695f0e62fd3b244c486b8a70eb18642c9105b94e4d84895e1229d845cc324c35c9993f2ca4b48b9212a247c9b93b6a41aca892316e27d273a43a45d88515e35d2904695e2ac4f8551de2044d8b32161325f8b71d634c6b84d17638875))))))))
(br 133
(br 119
(br 154
(k 8 17 0xb91620ca3045a8b710e5e84388e97a53495887aa24bc9b9861321a45449e94b01f2c4e92923085e92e24210629cc327453c5889d2864849795d25a46ca597e2a25a4a4858d3d464a7ae217e654a48b711d464b895d1f6264b18488b52f4608ea4a4b327a53cb391b25e3a48691f2860d2242748a68752e4a485fb1617aa78a7a52aa8244e90912657119729e4bc8c8bb27e47c2fcb388716a3a45ca863e85f94f1761ec5e93d12a464748a5962b684f9192da4f49794329e2ecc108d97a8e9d626e4ac9697112e464a492913220c7194b2c646ccf)
(br 170
(k 8 23 0x6cc53c50d2113f44cbf26e1224ac94ab205a9685aaae17e1364b95726e2845389d1ec3ad0f13e16a5980f6898a71724dca08bd2fc7d87316a5b9630b90e91547d89096a4b4a89594744744747b05a244b68992d225253c9e9d619cb1897a925184a4968b32fc5a8a325e47c8d88b2c64dd4b09d12b2d5090eb2b227a8e90923e212968a32541ec8e9022d43489696e4a42544a4b7284a483bafe27c4b49e8f68488488496a4584595a2123ac4885b96a89827ca755c1d6539572e45884b8635040f63b92b12a252ab8b917e17e538b111e3e8a78759d25e8a188b16a9b9760992f4a492921244ce3090a7a4bca49431f616e418d9aae4244851312f2ec2ae5da5627a4ac84a1e10a52ce312f4dc2d47482d2128e84f5672ae50c5dafe13e1cc958e34a4c3)
(k 9 32 0x1631221767587d1f62c4348a728227c2c4488ee38c568264eb46444cbf097a128d8c89612324d875a461324f52b1692128e8cf1233a49b85645651d2126053d3660ba2445692b2ba4745d8cf0b729d3f08e8b729e5244ba7ebdaf257ca990912e4acd48a32a22eca78a129250c8d95d58c44cd4aae33a1a48c85ca3a1688e8b8b52308a892315158c75b1e2b2574bf0e94844fcae85f9762b4909572363ad2f0692fa4249502e52b4fc2a2958b1464535212362268f88fa9631a44d412122326451d1516a448ca6af23061f6b18b314659cb88ad0b743c44c9b10f3ac2dcc3043986918878c34642ec898eb21e1b8b39630a343cab97223ea5884a364842f2a88b94753d65456443c4748b28629e8d8974fcc697b2ae1844a96f2969b96a23e4aca192f34627cd098d35222629227e4bd191d255d5d2f258443c95a7aca85aa3617ab693729e32a5a51d0e94846949b96f2ce1345386d25e504a597227a8492925ae282fd490e23ecc49792825a47494f13e2643e8ad0992e41021a4a094d2d4b48e94745096119533c3ac5c9821d2b689d25a4a4850b19412d4b094d2da53c3a8832424b4429132862868ea1a0954f451899177074a7a5aa5627ab683993d4744254913d29c475190b52dc5f884a8623aa78aba9a27a5c89f09914d21d3713d4848685aa461463aca192326e9692905d96a2c4cf05ca9e44c91856a5a4ac4f439a3a4344f88e99e42b0a2c609555cc989d1625bd2b13e4649195929a5049f93710a44c9089e97e27a618b89d613d2451b0b943428c4f4bd27e3ac58cc323646489a5a0954f49092b25a4dc5f84b90a146a08fb0b930c45858a328e8b1861ae24aca789716312e898ab91f424464408bd2828e8245091493ad1b14b4dc908484752e452d0d2d575)))
(br 135
(br 114
(k 8 24 0x4cc718b12565357b65cb59a90b29b9353120cb31c4fa92196a784b97a162948b70608c74dc8195529e2c44e8971c61fc9b49cae82649146413a2c451a562324d94f1c62dd631651710d2ac92129a2f4589512c28e8488e329e1f4918a31265a49593f2ba4651f08723a4cce91332924acae899a326780a29b8ad1675bcb194f126a69850d25749787d26a2528c86394248419eac91947452c3e92123a8f99a063a9230d2b2525349996523a8488c9092c647c8f)
(br 154
(k 8 27 0x53c30c3045c96909730d2725231d2b05a8b349cbf0a7a4e2fc4991617e49c58cc319e31ce31850b59832962dc3da4e54c5997e1dc67cca9c612e30c398bb252958cfa3e4bcc091b4dc2ceb1a3224e15149cc30d61dcbf91b16e9988caba0e330c33a7a0cb19c4b9f629e5ad693021dc638b726e584992ba58cc494b2321422a85109d4cc534b916a3ec58c930c74f4534b4b0a23e2dc9ba3625247cb28932d29f99a091594588cd2661f4594b523617e4653d08717a61a3a16615d60d1f18353c30494a7a2dceb)
(br 170
(k 8 27 0x2cc5d8c716e46cb487d1323a45e8ad1364845c96b1f61d661840a9a1962b4908569862e48d8bd2caa483a53d1862ec3e95113d4251d0992c43ad2912b49c5c46393f14927a4fcbf16b4747d84e972186a891b0b953c658bd1762c53710925649c484b90b931c568cb1325c44ad491f62f42eca7a521765255d0aca7a758ea24e38c908ab9f6252a791d08b3a45447da921f68f88e97623a564619275ac2c60b4939869588f8e93ac4a48f92b5742ce5092b1c62fcb895113d52c939494245514b099252ac8eb24e9784fc970974bc5691b0ee2f44a91d2a649c2b5490f627ec597f17652c2dd4f11d4dc26c9593e2128f85d92725e7486197226e1329f9091264ac938bb2066388f9d61493ac59d2924e26ea99031094745acc19720874249309d126978a495923a4a4c30b312654d2b2fcb5)
(br 147
(k 5 19 0xb3ac6304428caaa22742c96516532cb089ba9e22c594e308116a4c9090bd3a4a5a9a2548f92f)
(br 178
(k 8 29 0x11f11f48c608b72da30c71961266ab9532c63eca589313625c2dc65a3638c4780e53f31c5d894a9e126488bf1672ae2dceb0cd1c61b85ba4617e5687d85f96a31c7597712e6f48d98b1c655cc311f13f4244789719e55c718bf0933ecb189b25448ca78b74cd3d1495441d69ea3223e2922fc30ceb4a4b089113d464c69690cd4cc7495121429294a6e0b523262cca8cf2963ec5d89f664ab8cd1426249193709513f0ce22c5f88d614618c15644f5610a15a429655c7d94f4f4c88a12464dcc4969754e09712a23a51d065830d674cc8da7a48cb596331655ca585f9c65444f4eb26e3a52f)
(k 9 28 0x855648d93f296184588b5aa24251d1325744e94910929a958c292b11e164b18e31d22e46694b1324cca794d48c2fd2f12b48426c53ccd0a310953c4b8ac8e626c574cf0c6524951622642549311b23c5649109b2ba2b44e8b124633884847495614bf08b2e53d047aba2464f96b13653c3b8b7109474a68972424bceb186b197119a254ce96b0fa2b2a48b32de544565090abab2534af8cd2d62e4c894959cbc94b2364842ee9e9892de484ab97d1728e84f9d218e9188e92347c2ae58c38a564848f8e957423a998bf29e47c909230b71672929991f23654c4252b24623a289570c32e4a78bf91b2fc2b55f12a2b2669214f448c565190994ac908e929eaeb4a1790a4b2a2e2a6a7a9f88eaae23ac697b23629aa596f2a29b832c338af9f62fd3d0678b7196574b8a7a3345f99d2a2ac87d15f3a4565191572e49b9c524252d2f11f13f2ccbf89725e7580a115469564a684ac45ab25c94f2461845651f0a12c4a88e917a2040814acafa7a2ec9f91b2d65c491a12172908eb614b513d05fab258c6687d0c18bf176ac966484b58424b18bf19661ca6a7a4652b2de27aaf91b17955c425332a61596145fa9e12e7589f9d21422fe848e915a2fc3e9331d657caba5e1d6a58aeaa21594f4a98cd2ae2b43e89f2a219a5b94b47c59c958cb23e69ca795730a012b1a920ce2b4a78bf0fa464908bd2e2544a48eb1741865c43a8711967143e8bf2a653cc2ab29b96a5b529))))))
(br 103
(k 9 30 0xd32be23c8189f3024a4bc8fb2864fc55c29a4d5274ac0fce512b19c398c716e2be1548712747d9f13558c418b930e1fc5198118e4853525e3ec8194b2864fcc697f2324a58909f27e4ccc694d09126e93aca12b5649f9374b425ec48cfa6a4b4bb0bb17e1f45889916e29c3296d10a5d42448fa4e8d8b183aa369e84189f92a38c4dd872061a42d56525cb889e8e92821412c4950b25e46251910a2327284a9692e25843a8a127a34834aca2425949e9190b94b4b485caa2604a70d329e7d834c2a9421c45987313e2eca789b12a28c2849712212e3e8539ca162395410a2ac8489352ca1c4429190e91f4236748cfab2508509726053314b26659cb193f16e2145181f49731258c5194113d564710751891a5571192c4505270974dc8d96a8e84dc48a9a4b44d9792da2547492923e59447c6592d0be2c44189b0fa3a43a52b21a7290257430a5254f32a5d4a092b2364bc2cc5252f12b5d41451d09753c5da7a5b41d47daba2ca968b29c62ba4fc948a716a4cce50a892f5242e5653a41d45a8e949c2d453ca09ca4a42fd2f08125e9e89393f16a2e52b11d2bab88b2ada8fa120a7264418730fe0fe20cb10ae1ca4d8950c621c2444c96a16a4085388526e1424b88111f2d48485a9724f8958e209690e428e52cc2840ee639326244a5690b54bc8c9095c42cc8c9092fe14c8d88d8a20ea26c508b113e5ca3a1062d44397623212e22c72a8616c6995f0d626c638e31f649c25c9688ca362d4434b90bb47431c6b0d316693a6e3d8589290a11364b84c96a1c45d85aa1216a638851742440dcb10fe55c4b89510a2741f48116d1765089487210e2c85a8949662b9270811768489b88712e4c84dc8f94e284c728c47c538a78c24ccb18fb2122c6268b517216212a7d9330c228c464b535a4251d0814a41328693a212254bb2dccd)
(br 99
(br 143
(k 8 21 0x14eb895517a27ac592113d232569573ac564a584f8b52ea909720eb4fcbb0b50992845c9993122b45e92125e5a49489f44c4fd2b1ca13d1d427a2e4b514e2b53f0c227a7d8510a590e8c9411192f51d094a6e2fc1dc898ea0ad504e32be1325185194e14e6992b49d3d0b62d9f6aaaae2aaae9491571dcba96f2d2684c492307549c9789fae22ba9489493e2aa474b89c623a2d497929292cf8668653944fc4f5552e22baba96d282624258e52d267c8e9274ad09)
(br 151
(k 7 22 0x11e4c8af92d0a14fc958bb1ca6686695a524136569d616a2b5130990cd132132b18d34f509165212132958ad3045545d8c114e9e8e32849b84f99a2b4a59690eb5247290d26a4847516512227c5d92d2aa1656647510d5248492126a5c8969632862b4ae9552563944b49926a2888c8a496a2129e889aaa3ac28cbb0cd16a56a5213218c9495f49c2129e8b513d58c968b715a3ac4f5551634d48696f1ca49cbd)
(k 9 30 0x27d4d44c668613024f41acd32be434bba662265c894a564d4aa91d1132ec474a70c12fc459872ea0b72045f827d132b463ca733e16f4a4c32ee17e5d8358b8aca2b43d9771132ec5391e17144ca19772da30caa85099a4ac991572f63353d05dab2afa5a0c14a43294926a554b09192562fc5ead218722ca19130c233e61861ade5047d93d2ee5fcb49c62ca1723a8cd0ac99abc93d52c25a9b843a3a053986c382fc53b0e0d4b50be0bf61c5b9d614e2d4474b95ac4655d0eb0eb16a30d594cc2ecaa9192fe478618b92642328e9962567da7a08e93623c5692b4f45f8c20aca3a55430d2d29a395652422f4b89191195741d4569432aa24c72932352554fb1555042b46144c2b44f4b516e2ec3a8e52561d65c99d1651ca2649a921284aa89e9f6bb82653d11e3ec9589314e0a73345f0991f62445e8a719a4649b15a2e417623d3d1f66185c86a27aa989f58c23a34b121862ec568950ea534ea8919d6394aaa922aab48284990ea2149a93d30a2f4568bf1d694829c57c6b4642c87125a27c474359720e25d85341f895474ad0bb23c5949e8acafe60829d1d2fe2ec728ad28429c4c8c2972aa82d51315a908a993d1d61d68ca520bf3ad491132ea554fb05ba26504aa8911822328e8c317224ca48a703f3ed635e53f0a10359724a453a66264af903296d0815513f2846919a534284994dc245411412e42fc35a1ab281d49f17e2f4518a11862c8226b5aca26827d4157c434b09032264746684dd1d2aa234b92c659c2449506b2fe608615e42842c9630b517aaaa521320ea33a94a26254244a70a75243b8949961294dcbf2c62f28e95a05b44ca08fe15a7192b49c266a685d96305f93e4a97f1f6176958af8fb2d412b2545aa7a5fd55060a7a5e4538bd0cb2dc9689f2468e85f97949c555414fc50c959554a4ba89992b39444da10afa563ed4907f38d09)))
(br 95
(br 147
(k 8 25 0x135544b48912429595312b504a592f2b235aa48a9b1a296af89ab2e4fcb293757c69848b2a2c4214e90c6122598832a626ed38a48bd30c26eafa9e1728484d461a6e564a08e910212aaf8bd2124c8438bd282718d396b19695aaa60c27c54d4909d2d6619331a638d291412f65d43a9211414fc4a8aaaca2445052f17f2b260cb594133e634a9aa24cd1315126a60826a4e8b290d2e41a4b125e489290922ce758c14b44d419c4c88516e1fc2549d0ea30e6984093744c44cb912912a29cbd09d38d5547c0ea0ea4f972172488aaaca254254992524ccad1552b2594bc89116a16a5c8e90e92f44ac4aa1216a484868e91022c49f0912b51d)
(br 143
(k 8 25 0x15515530675875abe0a73ad8d1554246544f93f15a9485d8759431a6aa89f31638c670a09934fc48850d551554a4e29412b257d3d1514d4555a908526a5989f15954c7190e17a52453ca896f13e5dc911822ec348b313d2045e98f09115c4fa7e34caf853a52424979d61d63b840a42b8869864cb52d25d53f4ac1a45c96e1d608730632c5d96a2b4545951722c42325a97a14e5ba7e34d1d0254538b913e62c5ea3a34d3f2369b84f4bb26e2d22d45e8b11322e422cad33e57475a7e10e9089b9a6898a18812aa264166b58b7a8627d3f0f623c20cb910946c3b85953d2dca09211434a4979370b367c4988eaa626e10e5c9c634d4b)
(k 9 25 0x1d65545da6661cb79492965ec819215dc30c9b35232c4f8d285baba5543ea9e27aba8aa96529e2a28191b62c13d59ceb4b453ce30a78c317a5c85d93e86823d3d4241f4a190d2fe4b49e8ad2aa89869a56226167226214498c327c1d4ad4645c5430b8a3253894a9e484097ae2489d621c4c8b3ab24a4908b729e9e84fa122b25044bd3d1594b4b391b0b7424a79495545545690915530c970871134b48d96b2ce57c4892f232594999721951862f4a7969122484b2a6644c06a4a875856b064085aae22325e8591d22e4464b3a6616aac869a429e94125a8e861d1304392219c27a7a29c748b12ec44c754aa9c30b627c609692ba848aaade2ce999962f42d8932924643489f15a2645d8b125464c850975d43a8618ac96a4245653313e53c658ac8ea8e8a197229e30c59d3329c4f52912f34c96a569f84b8749221c45989312a2744759513d5c44756913e2364c8a7a52232a48e321a5b495a6a05555453caa8bb5942aa1d4b89228e8491330ba9654651d17240c4751b17a684b5081972c285689fa7a4a84a89d17ab488caf609d204254b117a2525a8948b12d24cc9715a16a4ccb910d1a66182f85693a2d45892238d130b913f2c4618bd2da4bc2451b25a5249489913a5448197b4d537)))
(br 91
(k 9 25 0x8689f9555643493315a186748bd13f13c434cb14e38c7291d2964a49a8a68474d30d32b417d2705f25c4748b0998bd04a8e89e2ec30c8f4fc868474b34d51d1362e4c685105e2ec949510b549cbd88e8b91f62d44f0be28d553345388c9362649491319627eaa8bd17223a8d8728a209d1cc4b91b2b417cbb15523d4f18523224e4c8a590d146254a9894913082b28abb162ce99ab22522a8869291a431e61aaa4d41363a8ac99a8e84583a935144b927c4fc55d1d13f5548693517228c8da869b83a9554245545ec9991d1331135ec3395327c334bb30e132565572362ae5ecc3a4e9b8cf946424b19214b4226bf889aaa75826c434a315a0be3b95509f30c474fb17634c30c919190b62ec5691e18271a6e50cb18eb212b78aa871a1a2f4439291ca3f84253d15a2129489923252c4a49e89515a6685da9e05d95d4fd4f2424dce51090b65049193715a658718d30d34dd2715d27a44c939093044249e97a13286834d552e45547d94b1a62f4ca9752424dc8687727a46456ae232a33469969232574b8a6a08a304cb8fb11610e598438e22347485bc87284568b11962e4698508b544c2b45a9410d22c44099a04a4fa3a8f829ccd08c986b88410a599a3b8551954245454f1714843354110904798672a5238c254b2a7a0d30776544ca26758b1a6a14f3045d8a312e2c4668e326a2d4658e613e5845c4bb0ea53c758955541c4274849863384f93611f195264cd2b427e89a4e1551547d8a72322645697a2262f4554d32e52f)
(k 9 25 0x17f2ae57d952524cc518ad2462d4658b94dc48c9512340c4ad350cd53c4fca795f196748524a7a7e2cc5ab062122e4bd0aaa9219ac58fe1372145a9352c2544588670fe53c3a8a315a32c7489597a8e85245f15f27c3f93535a65c53c574344dc949090f619c4c85f32a20c488c325a2b4959c617a30c4d4cb1c64fd2f093a1a226ae9490ad1ca60872a3238c11666a9e3ec3e856a562444ad090ac8ea8e82927593f304698a8a3a598ca97226e24e608d34d44dd5508e90e3ac849210eeb885045aaae4d46983ba6e5d8ea2845d93f1ca24c2ec8d0bd2043ac850b934c2ec4793a2b44ac2b51d11d53c478e52c42aa7590926414f1d44c972b285c8eb11a2c48e92b1a42c41d4bb17c52c2ecb913a56475840aca4383acb923a4347d95d1422cca78b113f21c9592314f42491069a122e49f0a791d15f0d22e4eb2ec1a5091225a83f92b0a69384f4b90b92b44c83a9624a412a51a6a1622449a9ca10e59807cad29e8d85c9766694e1f620c4988f23610610659a4e2828987332d1f)))))))
(br 113
(br 146
(br 92
(k 8 28 0xc74748989b16e16531d5508e8ad47ca89191369b88fa660992fd030fb58c4dc469760315545d8ab26631c4d99529a34e818fe1f6554ca9494bc3069399529c2ae5f8b1a264ec8fa2e4ac424a896329a45c57a1e9a8c125e44c9e9272665942c97d29a2ac4696323a33447cc713623aa18b32560e21ec519762863328f883136584e49890da574ad11f5254f12707d0dc9599e15e0ad2aa5b91907243cc71622cc6791d0b728c958c30a32ec2dcbf1cc4ac2ed5121244c4d8b748c47c166b186e28c28d1d11a084638fb21255443c9b10f4649d831d1f26e234b703716e9189a89d2a229c5887b2ec2dc4ed5744c9f)
(k 9 33 0x21245c45c23cef30c5393515a26c3a85119614e2b457a4e196424b706926a204a497e0b31643904088b14e4b50913621ccf0732262bc5692717e32c6108fa6a50c7789b19e7044cd7d0aa32c229892f2534a88510723e859a6a1ed0f26650c9d92b1553942bc9f09f4244188791e0fa1fccb22e2d230c8491729c2bc9da2628c25c539562122126196e2061f48b93314b47d8110912b3bd3d08716e0fe5799e2b49910911620c898c309f2dc3d8a30ef2ec5688d1049d0920ab1552923209943c978770964344587b09915e4ac9a9492ea4249690d0d61dc4698e0fe26ccb10228c2bcb310f23c2344ca2e15a8f8830af2ac15e4c99e25645c5694e18613543c9387b14611ac288798e0e44b93213a59857a3215a408ab0c733c969170cb29ca49ca0971864c9191462ac968b315a4f89a87f0878e2469766684349a949136578412c6234598b70a724e65857a3245c2649391912b32c94a2609d4bc24e8792b1764f494899a26292208d225ebc83e8bb464c30e521e4eccf08f0e52bc9584d92e20c20ca70af2ec26c9f09914625c4ed8d4642644d95a6696211907d28c464af1ca3342488d2c4288590e22b442a3a13202c93257923276779431512343f8939362668981de4ec30c9b0fe62d492261f444d291320825b83a9652762cb5250c3bd351695dc6902746935a4f4bc8750c34a4899516a4bb8aa2ba4d51912708344c8c9af3325c4cd87b2824bc1ccbb03e91721e66c96af661841a1a0e64349b17b24eb2887887a4e5448f91325e72889a46ca82dd1916228c8f8469565051d11d1de2649a943155594a884c8fa0fa94a9e1363949a88f25a48ca89432760c69391305791e97834a3a22e8f88333410f29e77a7a4ec3e93325a31c4f4b717e2ac4f51d11d50c554af0ef4ac16e8f976848204392b4c1))
(br 114
(k 9 29 0x4bcaf50c9b830cc495e25ea1891296575231374a4b68598b74cc5453512f4644589711d0b13351b08da6e124868cf2524646097e19e10e57a5613a0fe1228c88d2da484af2ba5351315726c1375e49b29626eab8753121fc4e4b725e19aa18465134a44dcc314e2869593531c40c5f86788b18c18ca711946c505490c726417e2c8ab1662668689a9372644389b23248c63b2e2822a29b95e0bf40c53aaa2829589990326a54c5e4ac8bf50c9798927260c95a9e17e264638af23217e9798609b50c3e92d26a5548ca520cb12255c4a89b21a58c5098925a53c589532bc4dc690c395e9489bb2a1f426e4589d2fc9793323289a4e11315633d271232dc5188f13e29c819491762fc95a1212f0bf4cc959862b24b4cd12d6a450d8905899a9c83a90e13a2c4c192d26c4d42fcc34dc31d13091162308a6a1224e2b286909226266a692d6344e433d632aa24ea695d322584ac85a54353c3350d22624e26d2d1392d29aaca2664b5191431592c655d6525a1f4ae9352aa1fc388ab16e21c609a930a42425d132564652945c1c44a5270c66245081f4af162a78b2af226eac8b2a322322d29aa3a574465170c34cc4d49994f1fc0b12654d2442b2578971590844f91a15e25ca78a10c224c909170fa474ae92319e4d89983e9362529a989232574564a7a3a668998488aa8d21244f98613a9a89994224ea795d232a48ae91e26684a1e508bb2a22cc424b706b1f4bb85da361421c98109f5b41a49d0348874247103f2369a88d91a1822a85797a29623693a762cab989592f18e4ec2f88d2424a4609020bd4e51307d132868848bf2445ac9d917057aca2dd4f2b449d190849424a4a1891232ae84589c942424998812822451d0b72c42cc55c8795e13a0e2a899e15e6588c8aa0e25d8b12862b459446899252244c70af49c2ed173351f)
(br 154
(br 102
(k 8 26 0xaf05932cc491d2320f44189f0fe184518419322369c85109929e0a4c48b31765255108d08d2bca489723227c3190f16223e8e86394e22e9485c90f2722ec8e8610d21ec390370c67d84a89915e0a44b8fe3a818c4343726450d890b146453d3908d0f643cbb0b49323085c92f5449e85ca921569484689547426418cb12a24f4269492842645087b1742bc8f8c732c3515115e9790f0fa45c6388314e4ac868615ac2e4b309927433c5189718e45c8788ead24ec96838ac62a259b2e142108508979326185c87112e5d89c89a30a9e83487527653c51a920c22651911b11f2bca89634a425c9789ba325888a08d43c25d1922e22c4e87f23e6088797f3122e41351f2c61629c8cba6e4a527038ad243c1424b87d3045c8cf097464268612a24e42e845a521165889494e11d176538f60f66388f87d11a2544e8b927c55)
(k 9 27 0x32c4742bd3924e53c5d94222e4e4c126615e255510b595e5e88d1272744bcaa89591706353d2711b6043bc9f13b1cc5b4b2a725749927a14149c518b69333054912f14f4dc7791b0af43c5ec5d95747c47c6511f3364b4a591b25e4dc47d0f5bc22e4dd6f08d43c7d8aaa3e6042757730a1325894b18e46d2b0ab25646c97860903554274349f650d6311f21e1ac8d9514ccaaade52cb39613865dcc193323e19c419ad2ea18ea09372f69385d91b14362495890a3e4cccc887a4e0da9cada1062865d89f0d646c8f9395946a49990f4f428c1b4750ce3ec9685087d1f63885796e1426383a98213e99850a728e83187f26629e468319626554904e93e352274624c10ce3a8b70c155419e4e8f63529e83da921269c85b9622a97213343c778b593245caea320c73ec4c8b717e194c0853c3e9428f8b117a26e938a714b24e47cef3461f6ca91b22e4ccaea5207115719c6f4ef1728787f26629228265458ad254c5c97b0a74cc28539149134c18aaaca4a52707117f49c2e9653024648b8b91963bc9d8b714e9b82bd0f27c26e8796b1724643f95721a50c5b8a727663845cef21e5d843d6327231c4f99717618cb8a5e1292bc6389f0a61fc979f618323450d39474c3))
(br 170
(br 42
(k 8 20 0xa493a878639725049c90923a4d93b2364ac3ec8ba5e11650d3d03049b4bd5123e14f17a578bca3a4244e84e97222e53897a263f844c9b25e4f845c9ba8615e8f8ad13e2c48797e11f20c4f92f11f4dc45c5b0a129c16c9d17e2364b8848b93ec3ec8da9617a30c5c95e5b82bcc30af2f49d87d2521866382b261af24bc9496f23e8784ba122525ec8f96e2525383046192f4a49c94945c5e41964eab21a50d49c16ca590f2762dc3e88713649c22caf1572762749091d13958c9589b91652c285270b72bc3f9861224b8284bb23e4ac4b95724e8483d82d92222c5783d1425c81d4911424283a95930645c9d8970ad2bc8e85797a1245b9092fc4246189b09d2843a8619092dc4251b1492fc2dc870b72e46546195a0ad30caf304ef)
(k 9 29 0x9d21c8792b14e0a5092d228c16859a924091d0da4e40b74246915e508288be13a398508fa043a1240aa215e1de9e89f22e1f4348ba11e27c2e92708132c9105fa762ec1a5171821ccb10879824d85b95a1821513047d0a22041f55d07d1b42bc8b1511cc2c49b0cb1a4569320b22b24085d32e49cc496d2922ae3485131c4e49e97a21e0c11f4654b91fc5085c89620c488ad07d12615c3588315a5e84e87f25c50c8f14629e23ea196327644c9bad60832f4a709b98615ea18a731c44c49c9922c18cfb04c97e29c49cc716647c948bd2768b89f0991273043045ea7221e3484913a18e5c91d26c23e4bc9917e2cc8d9172521043ec9711e28c4a84d0992844f8ad13a29cb70bf252124a489e8b312627c478d220c8b8b7272604538958992e44a8ad0c12f416ca30b907d104518b713a508939132520a48106197a4883e90f14625cb198109222ca7939292254408b715a3041b4b95e45451d3bc850c711f2360fe5f91d1f62365392d14f22e4e5032c626c45c8f91b4dc23d3b15d25d4322616221c6385897e14b1fcbb83192e274588ad25e2449914f0fe368a58bf43431d210bf2041fc5792f26c2bc5397a9387d93e057aae8f8b92424b49784f17a1728e96310946c4b8cb17629c5f84251f49c4d89687b26e898348b128666c978b92362fc46d3713625c7d93b45cb709d24e5748494922e3ec8d8bb23e4bcc492b17e8784b8ac83d8872e44793b226042aa62295e608ad0b929c29c8107d17e588458ae1728b853a5e10a4888d8519324844b8a72dc4d84d8c10c12bc4897a27c21451a3a0bf45c5883e8ee25c579371092dc5e88494e2b45651d12129221e4587f2e4bb3bc75))
(br 178
(k 9 24 0x9e85388d16e5c4690a18b2a489b2a227a248578cd4e427a9c8ba0d22dc4d96213a0c6588cd0fe1b44085d11d4e4b588f33c25e9e94329e20c4f50f13e49c8693227243427296a4e8b847d510d25244085d8a732a26c55a7a4b444d27424af23e45c4b88d13e29c27d0d30256429c6916e1069e81fccd33c2bc469222fc16e9e92f23e53ca49270a74b44683932e6042697219a4e85789f11a5445f8a343c2865453917249c5b8a192f65c5645f9861852e44d0b71862fc8108729c4cc5b8a7142679814741825246191a4a44d95a4284a853a3a44c1a90f2ba1644791f10e08ead64a9792bc5c8c30b91151914f053a5a9b94b19e5c47d8a7a2e1274dcb891d2b259c8194b65c44d5d13962453c939374bc44cbd91e25a8689b91d11e5744889b9672c252ca995714e53c9b1f6435330a14f44f493a1e0a595713e5b95d29e625091131765c8af32e3342789121a8f893a9217645c45cbfa125c445d6325223e57894a9a4bc968a797f21293893a6e122868a79f62063ec3ed4f27260ca991f2e26045d92f21a8ea8610318c5c95910327cae85c9765c4b191b25223cc0826cb144c2c50f4647513704321e4a56d08da6e9382e53718213c518b21f6c58638e224e3f84d91e17249d2d14e2262527da2e26e5f9892ba0bf4cc96a1a1622644e8bf11e2e4cf25e15e27c5690d47c3328f94f0fe23e8d861a4e29e5386088142449c9b26629a53d0314f26449d632e22e24752f0ad136948579f627258ca792707f53494a2e17e4742443f972678978b595e46c5352723e146848c111e46a8615e25c474a711628c3887f10e47c428b90b133c29c9f13913e29c8e98e18e89a3227222658cb924e12a8e88b92e5c45389f075132204ad0ad0ad5349d2dc65)
(br 186
(k 9 28 0x164a897a8e8cb2f21ec1c4a311e15460a72182848250c12924687d11d272ac84199a27a4082ea320a14f4690668638b29e88fa121f4b08250d2564a09321062265e88d5741a45e93d2324888c86592253c5b88327219e2bc69049264c088f2ae5884c88d08d40cae93e05a4e8464610ef5445f8c725e09153c669212062dc7d97b2565448c8ab98b44d3d034a764185454d09a9381854d45c25e9c92b1f68f84684ca9a4b43e959102bc85452b25a4e8a68b1af24f89c85eb1a19aa884ca32604ac8251511f44e44d04d30446841af21425349f08d274184694342bc3f831a5e2fc5451f1de102a78cf0b929c2dc5c9f60526c44597a1f40e29c8c227a464694748505baf23ec668cf21226ea784b5375ec44c84a2e26e958a992f096a268695912e5849594b27629e9b8a6a9229d2711713957465d192a64dd1f0af18e49c48d7b2124ac44d1f123464a9a3a2ba22655d7b0bf53d3d0474af464a492d25646ca696319e15c4b92121229c818c72ae53c469175ac2e44b4a315e1ec908a71621214e4bf16e4342bd1d0af0a31f48b97a1464785193e22e274968632125745e82f41d23a5c88f226489de2f22565c8cd2e22648c858a3a4246398960475)
(k 9 23 0x27a264c484e89f0f64cd0904e9de2f69e8d25a4a488ba3211944c7d09ea324b4cd0af19a2928ca1a13e4d81a4cd2ba27a849222c632e4ad2d49c26cb495a27a274348ef162544b190943c21221266aa229c7d9410d24b4869130ea8e8b4959284a189929e18c77a124cc334cf10926c46c8fa6e27a4e44d87d3422444f9092c28989e96d52421eac9532c6504999711321f447ca199a26c425235e452443ccd1a42f2899621de1a487afa2260d2a7a5a342050abad08cd4e5170bc9514e52713d23e1d4589172c63bc29caf1174b493a322064248c91f1f665c8992326629e6692b09ca3e40d4330227233c87ac649c2c54109ea720cf4f45c581334cc8255645e4a987d0c20948d8592124ac669415a4285610fb22633c779194b51d1371392bc4ad272c6232a98bca26226778a192745c266cd893aa6a7830463aa694823cc099a2b223cbda9e302a189caae5ac32a66a3e21e2bd530ad4a43368fa2621ed68265133bd3d16b0c64645f8af0b9604478a9a5222ed683da269683ec778bf19ea7894a264f8235511512264c87514d5e449d190d2868869712d2564a4951172c484f87d17e4b4898b591f1f64b44b91640c8d8459191815b50f08fa6653ccf0fb0c644c8d87d99e5b8678fb29c09a5399525647ca993349c53c538bd3bd1d21585)))))))
(br 103
(br 119
(k 9 27 0x4ec8492b2c655ca194f1952ea8e96d0b91754750d08694f2e44255d6142d49525a17234c518994d4296848b11f692828cb11955b4558730c62325a91d0b5424428b71096044784b8952869f846cb522c2acb935c0fa5c8498a135c848b711e16a4586b94111623c4f89d23a9287b0ca8b535c952ec50c5c94e5a9372562744b8a31623a44788112b2647d92513616a5048e94b2764ac3d89d42442459cb50a72e4bd12325e475590b529e9a82c9191364a84c8ab14e26c4984192e22c265570913a42148f11b2dc5d84ca4a132168a095725446c7b2f612e2d4fb16d122519ae9e85d93b15735c3286b96246c9696d2b22f446c7da6a9491719504f9092d44389597a1ec28c7487b27e22c4b9432c41f4d314f564425392da2125f85a87b0ba96a4a93524a4251d1352e410a4f93a4a55112293834cb91461ae6549189710649c35d0d1194744f849aae1ae5b94b11928cb50ca96a1ec4f85a8ea4ecac8b92ec15929a5a97252435d5d2da2442d51d25a4f5c506997228c9b13f0a72544b84c9222ec4e4b52b24ecbd08329a8492913d21a28c3a51d13634c5c96216a2e49d10d1ae1628e83a96e52c9d88c8aa24c2f50913a0ea0c65743d957244b909e9462dc6b9192542e4bf09f1720e228c4a8bd4747d88e8ae256508b10b92442655d2d4272ac93b27a0fe8e90934d750d71773269588da3a4ec9f91713f24c6989d97212b2c446d1d2d6a18a18a8a565849e893a9245d630b923a5b86dcb8a364747b14f52d355bc5449d9272325ac55d3d13b59c475230bb1f65b4959751a628c9393b56455d1b0b39232e50d10d0d34255f12b52c0d31d49faea2d4c696d30a4944a95714646c5daba12928c5748b1572ec4f8950ca1dc958b90b624c4aca10b51cc46527053146284a8ad2286af92335d1f)
(br 125
(br 154
(k 7 23 0x252072588c71a60a123a194af3a42c8bd0b1244266588912e40f65c9392522886b96e0b2a3acb85116a12e3192a15e35c5a8954f458c3893a1fc4f85526e43c9989ba7e19c9593906b474b91a632e1c89c96e47c4fd3b1965a49e8ea0b953c4e8950ab1262544b8910b23a85d0b54ac3b8392d24f4cd0cd17718d4913f13f53c9593b1620e43f89d9a65b499)
(br 146
(k 7 28 0x1d4b92844f89b09a0e42e89f8fa4cc5888111e5a44b8a18b93342866b91d0af2dc6909b16ec585ab022a24e850d3f1364c86b8aa1ae4cc7f05b9ae9e8e912b23a544d30d32869d85451d47c43c4d87113e654a88992e62143f8c71a6274a5a521960ce40c6b8598fe32d5114e2bc6386555113f18c479722ba1023fb1229a5b85b94b292d889e93f13e47495b0a4ec2dd1f07d1724d8959a64b509)
(k 9 24 0x16e4e43485112d0c605916eac99a15e588c293630a9f94911e0af524d70914e49505792a4c90909b11e18c3497210a14927a244952bcbd0a18b7132284cd13e2f427a4a89934a5793b21219727e3a97215e8f98e1d24e82648ea7227cd315134d2f29e48c4e5032c652c63897a7e0d6c190d1514dc25d2122e2e234d2d14f67c5cc4fd3d29a474b693724253c0eacb92e254ab88bb3e27a4fc978b113a2bd230931a6a8ade2a252ca096d1d21394357916f5249fb1223a302a89092725249093f11e8f84fc4fd632a270c8f9972fe484b89570c74ac7510335c74ababa9290af0fe099334264b71631065884785096d3343389f1a4538668c64a89d21216e2725085b92a1cc6589f95e27c0c650a3a0e24289f93a27e118a710f2042bc2bd3f35c6449e94913f2644e9392c47508f27e4a4c0866ab25b46389f1024244e9a615e25e4ccd727e4b45b82f10631cae8aeac634c9c82156326e23a868311322bc9b08f27c1fc9d2e4869625244189f10e35c9486d0ce1fc308cb0b21c4458b90164692e48513a4242e4c70b12046559425c50c18d5127eac89eb02264575290a78fe45c8794b26e47c4b8992924fc9495e42453c53c8791715e3f95153450c9eaee2864cc4892322e4a44c8af21227ccaac627e9d8ba9394745440d29ea862568481ad39474544b907126435ca89094a450d9f1215d448c959172765dc94894a5eae83198143427ea890d6248fb4a212544bb897a8658c9b85c9394744dd0f13945c8faca21e52c5589d12e4cc4cc8f89d14e848949392bcae89ca1a2722b2388773344bc992dcb5)))
(br 129
(k 9 27 0x28649c27ca08691c4b5292184408a309a18c3b92335c2e45796209f1fccd07b29c57c4e97628658c8f0d743c58cd30a196a8e81fcaf1761ae5c99b0b929c968a7a862125f8b99492c449cd3544286af95124e5cc35cbf15d29e5c93b13547435c8e99611e53a6605d9ae13a5faa2214578cb16a2c43494328234c550a78cd2e46396710219a244245652c453d1713343c172b294d266938b2ada0bb5755907d19a4d5751ca1224a85c8a793335c9396a2662666ba760f65789a94d10e6a42c88f25a5b49f9512b265835c999231ca2d49c8d35942653f0714ec4fc6694b342c185c90e3482669393b50c4d4b127e544544cd4742c449d332f5190bf2322365397f16a274508711512665c97307f23c2e41626b99a2d45449997632e9a89d92e1ae8e87b18e2465396b13b46c93a9e17e53cb983f88f55caf89750c3345c8ac91e9785c9a629e1325395e23a24e57996868a79392b258c35d4325e1ae25ea192d24457835c7f4249d8ab8cd0c625c578c714335c22d6d2ec48450d5720c2729f93328253cb685897e4251d1512da878b194f29c35c614a12862764ca6a26a5d45791b32a6049189517a5b4668a1a3a6b43a2a7858a3a9f8264b14eccda3215e4fc2bd6734d3d)
(br 135
(k 9 29 0xae85786b8952dc4d8595232645941fc6b96a2bccb0cb1c4ab88b17352c614a897e9e8849ca15159c999422cc3d8af1622e421440aa258435859551146ae88b12e27ec49ae2be32c115515cc8b8848b92fc2a26bad617e2ae598af1622e46391752c27ea8a3a92852d1d051a4a6b8cb4d435a196318990a620cc29573169292349c1325445dd3511632c388a8a3a16a84a7a1514f4bf31223a55c388cb2d63956d2be8d88e85b8e91326b87d2da12a5989f1ca49d3b05451d19a45cb69252ca5ac97ae62bc394b288e859a662bc5196a29a2e6ae97f46c2d49292926ad189da9227e59445925292534b5abe1ecb69ae166ac8658b752c1366b8bfa765f8ac89f9aec585e89516462d271271ae7482668e97e21c28c438992525996d18e3348b98715e24a9388b59d1909d85353b26a8c85531659cb189d9ae5a96d1355ac28d6523a16635cb714b49c5949b1651668b83b8a8a3626c4e96b18c23ab9a4a2ca534a58770f627cb691d163564264b9151494394a6a4e99a6e09d90e2a28e82a8af2da3345c91d0b1264d703959c35c8b18e8c95724e59447424c8e94b5442d4cd13a2a2ac84e9162d65792706913e4753b1c421c9393f18e1a4ab9672965c4a496d0721950906b9351c52516548c2a24249d8e256460492a965240e29aaae232d684d1190e4918ee16a1321a44aaee49ccd87b3124745984c8a32c421cbd0871232661ac3ba12508b90a32bc0d24edb3242254668b924e4d4b893a5ba3e2a22a29d909099aa24d47f15156427d190a313e9382e5592122bcb193b34249c6909a94b27c2e8951ca35c918695b4252928a317a4e4bb8570af544b693613a33249c5793e35d4d12f123564b193b0951a4c29332da4d53d0a48d26048f94d2a2127494e92721369491712926415e92a3216a255591252e44653b2c52b)
(br 141
(br 114
(k 7 23 0x5a91d25634c3b9832f224c518498d329cb488f1661d299893a7209d4ad0916f29e5253b0992dc34c21d2747c49c95a520812ec4e4b106d424948489322accd058a922dc939571325347496916a1fd0d0a312a245190991464244288b10e1f437aa196a23c1444090903e2649994e32c4d4ab165334584b716626e91893a1a4a45cca787729261c9385547c10c4b8589665f8a495d464d7)
(br 154
(k 8 19 0x2c59747d415255149c32c9d27a23e5bd370b227247c570b113d58c9d8ea0b15ac3f9515fc4e47b0cd6044ec9b97717e3a4bb1172569483a5775c449d3f1372e21d4335635944ad2f1872ca5a4a892713f50499886a5e4ec9ca3a15e45ca081dd192d426e579321326584c94e2ee2329b9661325b85789b93229cb69720652e4c48952e6c089ba4e27e09958d2f2ac9d85ca3a16a49cbf03192a27a488b1a922d48b92714222e3f8748921229c8b907f264254b72c42ca668b14a4d7)
(k 9 25 0x710af09533428c510fe22e2725b94221ab48e910209135c4e45c99a4c8668429422a850d1d2a22e48b91f2f43344aabe27a544af91f27e699090b5917214255412f247c9f94949d8509916e588b68b12724ed1906b92a12a668b91323289d93a2a21469c92d12d1948494113953455d5d0b12a28e897851aba8f96307116e9e85192b34c2de42979162274848e92925745053d2442eea8895a1226e9c89312b57cb18b596349c4dcd313d2444ac9ca9225a23a9cb3e2a22dcb88939a68f8ea21a4f4b191d1574ac5514d23a5b4af94125a15d1d4b89492d64acb6a7a3a5b107f1ae28cc088b3865b4b89391496342453b0b10e22dc598b90aa1a4cd46435d690429692dc8ba42ba92905c87f2c447450c5ca9e5086a47133448ca70af143284850410a19ae9e8bb23a654b702f16e4749712d23e29e869492524e589057a9e5cc658811722c56d0cd1492e474ac215e25c1c45b942524488ee2824bca591725a4a49f9391225245393d2ac4348fabe26e2449f9170fe4e4a191f49c244bf12704ba668e9a60b9574c698524e434c085d2da5c49ca3210d464a491f2fe3a4698bf0e21ae5c8992e2328a893d15d34c938bf1d2475091710848ea2bc2e4772ec428d324e4eaca29e0e2534d72929c937082434a483a5443e8668720e22a9c534a19a948ce22c5dd3914e2ec2a89d12224c559490b30d23f92f2e44f5a90abaa2c48a79a517e334c6985091352b890d25e24c5186714f4ac28c5c9761f5190a306b851ade8c93953cb1aea1975445d9172424acc490d29a55cb1b2a18528630e484a49412665ca9e1fcab99527e4a44dd4d57c4f48c92925e2c448a761ae166a686925e504a49171224fc919292ca9383389e88c93243448d3b2865dc518a135c4e52729a5b8a892f23e45cb889131249d091392c62c6d295703aaa25c8bb0974ccca965474b5)))
(k 9 23 0x19a2d49b98d1ca5649f85b93a29a9392d06ba1a4b4978c292d2da2ed2b2e40f64e8e94d435d3b0cd4644649c90d16a4ec5d86ba6e25cac86693629c43527099172959624242824b4d095d0e94d52b0a74dc508aea5e26a2649c94d29e3a56713723c4349996e26e282959ae26aa485e8cd29253d190e52663d8a797326e21a918a70e952c4349d9412ba534a489ca326984c87f13a48c318bb13519d2b2c56f24a09d1cc2329c94f27e27e929712ec2423a93331cb38a095e266c68669a61a6a494b03ab1a31aba88517a2bd590e54251f121574993954f2e211ea488526e1ecca92f14f4d43354b0ce116418a7a5619a9c84d5395b458d330cd5644652715929e969094a424e86919072a9e4891f0e65fc478b91194e44e4bb24a5cc4e53709b26a23ea79431234944dc6b24e4343299a2865649492d0e659c489232325fcb88a7ae64e48f8a19764185c97e16a26646577176334c0872a461261dd6308f1760b94fcb753c58c7307496229c8c8bf26c2dc49d432bc4652d35c4e4698e942565))))))
(br 143
(br 93
(br 119
(k 8 24 0x151284d71771422825892f1dc3a53711d55c474575951f427c9d08b29c424424b72d62526b95714e092508b126e08b255410772121721449488335c539371f429cbd5542862ccc2aaa44d1718112a52444c7516e4e47583930a184538e923a568554771166148b8a74344751910916e3a412a389570695744fa822b29086baf20a28682dd1b1ae9c9490d7464204ad26e13e5c8a89591095551d0eb0be2e257cd750c2ae5699d09e17c8491724c1f429ceb16e1066b8a11722ee46c9328c1ae29c750d75c444cbd22e3f89e8ad13e24cb32d43051b0f628cb689f2aeb992f1d6392a19530b15ac4e92908b0b9474948eb4f44fcaea3213e9b89d96e0ee5782d4d729227c5b9950e9475411512763046985b1562bcb691d14e95875a2e9a81d51327611e424b70ab3ac5985a94e4dc424539ae1568e8a4913284604ad06945d25)
(br 117
(k 8 28 0x2345f9190a1a6a579251662ac538579420439ae4694610e29c9093927e42424a2a8a355c9f1510aa21c4893f13a5a85386b89514eb9aaa12555ca094310e6548b8bf2aa29c8f1090a123cc704a8914d4e95544a9330d62041886727e31e6096d0ba12a6691d0951540f52521a0755948d08750ca086097a1825f81f4c1464284e905f972255350bd1423a4910a312a2bc5e8a11221843d8e911e27cb11fc5941548d2b41569f9292da57c55509143284244af1952b46688795f2f44249f91a15e4fd250499720ea5a85d1422044784d4952fc1425a93e142948bd5441a43b88d1d24241f48f12643c5694327471)
(br 137
(k 9 27 0x15722c2e87113d2549c9ae3345c94f0bf0a64bc9293d2bc16a285512e23047717a16a0fe6b9221422445e96210e2da6b8bf2ac2fc3915715135ce902043492a5a8b91620fe558ce1ae2e422d2916a5689c8bd2521a448a6e15e4e83b8bf2ba2469293f26e21c5691e2ba0af1ecaf9332ba2042cc5684307e5f8bd162a196f45c1372fc4985f1222847109d1dc359892da4244589f93715e474668910d20e48495d29e2993e2b2424b69691d25c49488f1720fe5098e0ce13955c7711e2e257d3709521c4887b29e2f446caf07745ca18b2a7a11e6382c8b92b48d14f2aa21231c55a7a24aab89495a2aa9c8749414840fe4a93946c4e4749591254253313d15a9b8458af19a0942ad3315a4942f50908f27d8509995a12a5092511e27c4cc9d24231c458aca6e2f41855710d2122884a833a4aaaae60ea2848b9230b120c334510a14e40fce908121c5a53b0af2f45688a0954241a5250f6434ab93323a24a748bda522b45cd3915546c2b41a4af13e45c3a92924a23458b0a2a822eaa8ab17a4cc928d7424748b10711562f430a724a45688b8730d22749b91b28448c9f2d4b70bda2e24a4245899726e45c998ad0b13342b4832dc57cbf08b97ec388bade394d3)
(k 9 27 0x15d2823f9b727a14e5583319a2343883a9a665cb68950772a610eaa97102f4a453d692662c43358113365434caf15a464b71954342aa5b9a51a69d84387f2fc29c5faae1092dc2dd4f292434c39192da1f42dcd32ae29ce509d14e2bc868872da2fcab8ce286614b28e52662dc5a8b94dc5045ba6a0a721c9b99b15e284544438775dca092f07e26e3d8a490226a3f8469620e22e63f90915e4ac568b365450c5392b15e4bc568874a4504848a72764cc568948665b8a189da6a5f8518912da4d51912f0a31065b85aa325b45b5351512da2449aa66484ab35c4bc21c27ea795e23c29e5795d16a9d85698e465430af48c1acb716d4cc50c2cd4f16e4cc3b8a73345bc2347115a31d2b15f2ca574aa8a71495b49491913f53c61c4996f14e1cc7b13527e598a193b2dcd70af1ae4eca79552ae27453c8ca7e2b4910bf13f53c4e87713923450cb71494ec5989c96a4cd0945c4f91d0c295e6549996d2b255435d6517e2744cc9f0b94749b88ea762f42e42e4712d2284a48508609266b89d9622f4285290870e42c44f8b5334494a795e13e51a6a2762548f0d72d4ca92b4f49993f0d7266b28a997e494ac8b991b61c21c9f0ca9ae565570555b410e6b9534d44d4af96209f4244893f24a6684386baa62bc928a1146594998e9162d385457118969d1d08725654cab95917e27d2912323c2bcbd1fc1c4508bd31c27c9289a8fa46c5752b27211e35d330874dc2bd3b08b31c21d0908f2f48d09526a0ee2544996a27c2c48b11e26627cc71372bd190af8f62e63491d07b494474391095744649b95f46c54d5526a2be275572520ee5e8caa7613a2549295e27e494cd2dd0f))))
(br 88
(br 119
(k 7 26 0x3a9465e91d28245c5389f2f20a14dd3516e48c4a9250bd14c9f81f4a31225a82bd431ac28cab12617a19c5c8ad44c24435cb92cc2b4518b60af23c569272a650c418951665b45581b4d72566a49295513e2d49907524a4684c96e0ca4943a88f24e5184e55d0952bc95ab26085787d2da4585aa422924ac9293a0a74d4b39370ee0ee9d89f2b20ca9385188c8992bc4192713e29c7515a13e609130b3494d3)
(br 105
(k 8 23 0x282aa92b139334a71562729485d0cd45c7487b12f2b44d4b315527c334fb12b13e9d8aa8aa4943ed1d1821d24fca193b2524e4ac93722e1d42cd551724f51312915e29ce51192f40ee4f55515a3a49498b15d2aa9c8b49254ec44c9c8ca19a7d8aaa362b2bb9192ea4d4465270771725789d9ca2768e96e1321dc4087b106132c58732761324d4909652bc5b85395522c4ec930aa9d64e89593e1d69e88b87d16620c939413364cc32a260aa24cad05349429d1d0e9394bf)
(k 9 27 0x8d24e99a6a4699622c3b917057875234b913a08a1462643b89a95e32c4091a0ea3299a1725685392a49432cb51173942351d07d26e2d4499671352349295724e1d423477116878878cd27c29c3b97a0ba2643487d15629ca888115a24cbf2521d62ac4f8539ae12a24cc115a2666584f99a08b43d53095116a18658ad23433e75a4e1ae4f45c8cd1822568b9271965788c87512a2b446849996124348e947415e468b948c35c8e92924649ce511d1232bd251542f46083997e2846587592750c56aaa11d26a4f4aa8cb2bc519f605535c1f4bf10624c5982f4908aa4f4af0c14744a4e544c1d443c8d13d2bca19132aa4788782bc8f1dcb689ca4e5fc29ceb22e15e9585e8b524e45d5513944c2bc3d10f24c4ac5395612b334830af24416d1d0cd2740f4b30af1260b663d1308a4841ecb309106743c9d09920c2bd2b10f3a415e89982272554299730f61cc2b92b13350c5991315e4bceb09929c54c8992721e5a8408b31568e97e1822fc4a9491d22644990f1464cc8d883166226488bd14e7284a4cd14228c458932b224a5991d15624422ceb0fa2d47d87b0ce3a45393e22612c3389f1f628c49d0f1065dc4988f0e66580cc47475946c783997e14ca19331062bc4a45b09f24650ccb12629c28c63c3e88a15d1b0419825544f8899961262d86592229c5a853a36075264bf1130cd2656d23a0751b41f8a72e5790e50cb2d4394cd48417e4987b31e48517093a522523291717e244728952ccd71fc2846544189f3025a85793222c35d4311345c4e44597e1322544198218219657ab215e2fe4f93a24a45c2bd132e4568508991232bce50d70992e4a311316f4ec978a715a2cd1d04a9827d8d786511e0fb0957b08b45c8c8578ee1024a59507529c3ed5913e1ae22eb295a2529391d09f1654e46b88d13a47513334b7)))
(br 63
(br 137
(k 9 32 0xc70c713e244419291320fcae8b910218e4586390e2865a8cb09f49c20c9396d2ac27c1f9330ae598939432f48d893abea782995f0ae19c8f0398a14fcaf8398c11553ec4a8af0752ac554b91714742bcbd2be0e94752315521d4f04fae6668672dc31c6687d0ce244d31de19a4cc639ae17a2045749298213494866aca16a748579222e64e85cc9f2e46516515d23a20ccd96e3948b8bd0c24944bcb68e917aa88608e5122af83953934c3949ca4e3bc33655d5135c18e97a4623649d5503905a84a5749912234c6388f11624c594950b64842dc611552cc4e4ab17a17a8ea821822d44d09f1322e4418911de2bc5c472ae653c9d0832ae2be6b91d54c770b521a54caf9272521f42d48d8ae9322dd55266132b88b30af394394810e516a35c5e92a1164cc9389310e13462475244575251410e55944893a1252647588d95e27448a5e272558408578aa5cc558d3474bf0e6639332e2544a08bd0f65b4758d30d32e44fc6732e132c385e8b92342f4cb0bd474408910a121c2d45b92a57c264488b92fc31c439262ba598aba3616a334999292d632c758c7122234b88b3143336509512da24c4cc4cabe2728e9ae1267788d89098e34c928bf1de57cab1552ae4e835d572bd3d)
(br 117
(k 9 28 0x4798e2648d8671ae14c9791927a5042b8931461ec439350732fc2849295607d15434c24c578d229c35c9f14615c3d8ea13242845cd74942649591723429c9d0750a329c4992f0931a4928b34f44243d83715e4fc478830ae1cc2685510a5f89c88311e559722562fc489021744a4929552324f44990f0ce1744387b0fa1325f89590228c3893511428c4e8851d22fc4088719429c5f88f2542966392b4740ea594b90ca49428c7116b2742a88112a13e5984e90a1468e8429a64bc2cc5305543c2e8538ab23ccd0a30e221c2851707d12a578aa94e1665f82588b10a4082fc7114e2689c8e90c29a845a1e12a4fcac9412ba634428b92642152907527e2669e87b244bd0b313d10e7785b0f61aca787707723c2bc8b04787759c4b13950c43cbf0871cc2e533051ace6985792609359c21c2b9462fc59895a8217e3d8b21325585f8b34741dc779060772844a9a715622c9f86b10657c948b327c50cc19332be43c8e86b24a1725f8b30a64a52708f2aa8b85549905b24c57857a5621c5f89523a2f4418429562044f98e13e0ca20c5c9462cc4384fd092865089587e45c9c84fa323364f45787d4a4282958530ee4e48c88326a4c81985b4cc21cbf35cc1)
(br 119
(k 8 23 0x1724fb2a4849c923282434b686ba3a4bc1d5591551a652c50b0661435cc18871f69a8424d345cb885c95649c9489512721223c9193f14e1545c8ab095aa21845c8752bc3a44c84c972428a08b92122645092f24445c849a64a4bd17502696a2aebaa1227c9499510912a146b3aaa32a2547d10962cb68a0a4e2144ad350aeab28c884a2e14626a8789f0b320c2d8af24645cd7177434c108721245c4889f1562ccb688512a4349a8a715e4e83e83053d4244e97322e49c538ab30247525)
(br 125
(k 7 18 0x5b8a733453d390c15542e453d65179544b6ab24945591e4ac4c8af1022443d9412a621ec09ad2e25553d09f0b752ca88ab1694cc698e92728e85c8af4fc2a62aa520b517c2cc870ca10e23d3d3662ba18eaaa9e27a998aaa4a2aa12c6585f2564a50f1291cc53c9f0951571acaf0cd4fd09)
(br 135
(k 8 29 0x609660b920c304b32dc2dc770bd12c358458a626a9396b0b94cc27c930b708524a5c9462aa9585f0e61f412a5985ba1213a93884932173264b92fc28c2b9652a627c72aba2e623cae87d11620c498990992e49188d2be2844f9220550d65f8a985524a52cc116a48caf059a4e2ba9989306548c8e84247353c3599613554c21cb32464cc658b50812ae54c328b288f134424b524e09a8e8e526a5b89295e2449599a1725944a87d1532bcc096d13d29e555511221824cd5f1ca4d51b2cc8e8a326a2642f8650e21ac14650aa620c3b87d0cd6044fcb913f23428c8b0a796e4a8264b70dc2566087b29260d551222ba3049313d1725f84aca35ac4ac2cd3f1165ecb589332c4ac48d3f4e4284b585b93224c5f8af96613235a660d62845a8992465789e8a8a125b454cb6aaa1469a84c9721952e55d04c972488398770a60e63a8b310e244a146cd7)
(k 9 28 0x4e8991ec533046b95e0a6c585f8e623c538b707316635cb9127284998a312617e234cb03f1412dcb688f16615c1d48d14e24c830750832e44e8810f624c4792715e21c5baee1664a45f89d12257d730bf1332dc43899ada274478a715e4bc3055f126ca82bd532ae61c5985fa4e3944f4911264ccca9731065e8a7897927554a998332aa584886b9772e5810af14f2e45cd392ac698418a71722342cc3313f4e40ee5b830a827285b93a1ca4889caea5241d4729a616a16aa4ae227257872a562ba4ac949972e22bcab8d754454d2712913d5956d0ca96535c2d42d4992fc2fc9d0992441265f9ca0c135c47951174144b915f29620c750870b760cbb8419666585b9a61ae274a7555090aaa9e2ee33ea797264c55caca562cc918810c72ca5c4599775742ae909ca19a998669392aa6986682bd4f554339331ca9f8595431424ac3d8c716e1434fd4f1661729085f8cd18224c59a52634d7014eaa8a14a44695f30e34c4e52b12b5054313f2ba918a0aea13a978b2a922aa3b8aa93952c2cc6526684a2e02f16620c69973172172208bf13aa194b4944f91d))))))
(br 83
(k 9 28 0x16634c2726695e45cc0848ab214284859aaa2053d1461ec478b6aca19c3a92f32a4fc595092b2494aa97219a9185196a2122be21c5589949c46c7296e5f84e4948ab2a63951b2aa4ac598aa96e16e2d923266a78598ab3064cca785995e4bc498a332c236669271024bcad0ab22e116848aca325e8469191555648498e27c8e8668910aa52c638468b919a2458b27e16e2a25c89d34c474bba6a2aa4d4af08e9a6568498a321cfb0a310623aa188da3249c46d4f1272b41465baa62425589305b8ce998332be16c20cc71174ac919ae1d2244518991352ca6b8c70670b922c8d8532564cc22d3f26a0ea4d4911352f4264cd10e19a598268ad28c4ac9d00f2bc6047723427a9a8950532848c85ca4e0451ecb505e9722855119a24a5689d1541028ca521662e48f0835542ca5c890aaa14c2b4cd1292cc2e57521a6141d51906913e5f8810530a34aca108d09d15cb89554f42851d0b909927474a6a699d610a25e1a48c92723a654919a516608a4648507535c2cd352e42e4ad12a4942e4b70b70a15e4b50a30a33ac9388b0992bc9290e2722d5210b925e8685c93a27cef)
(br 78
(k 9 30 0x16e9284d50f2e42e4651ca28446caf072893a4a5b8952b421e9282a95a50c43cb71262cc29e878ad2b2544a1ae65b42d64ed73252524508774d44a85baea1f4c103bcb927d0d0ac8668b64dcb693b10e8791b1d624c5786692a21e518672863bc5753510f20cbaa7a13e4882dc8b0b612a518eb0b92b42dc7d893154154830fb43c21d650faaa843c5311322c468992864d43e8ad5c414c568611d22843e8950e24f4488af16e5583e82e4948b32d64fcc127c2b8e910a2849e8ab32a2b4578938e213e868e54ac12b27c979de14c55827cef26a2648312a134498938d24cc508b32862dc3e96a15e0b35ec39a1e15a6685b9ca19c558931061f4488348cd2264f85750f27a3285b937146a18938ad21c2bc59492a1e46843a6a21e50d2b32c1ca5b9552568b81166696e2bc9e9771d215a9394926a15a7d85693345cac8831de26a488929721722e67789da2e3ec5651327a16e4084f982aa8938cd1464cc418e513e958608b314260c478e92be4a4558b91352bc9e97122e759a6266cb8911694d45c8e210cc18730b30ac94965059a1e8492f17322c4cc59abe54c49c8485546c264398910ae2051307523c5789a838906a189a9260e24d4ab09314b27c390851964d48707310f4ccd78b315650c5544315715a2e5132dc30424a4cd0926a2b4458992dd7109fa6a2dc99a2e2ca1d4ae95108b2dc9a8391222bc8b887394226578b32663ac9384c95a4ac2b8e50e520422cb703b9d62dc9f34cbf)
(k 9 26 0xaf1ae1ec4f85f89f4cc4789a8ee16a638bc8872642b56543c8697523a5e44388f252284af95d43c2d4545352ea5e44790d2ba59d3b11b334ab8d71542d435c31d3306718e4f86b8fa0c70e4af464ab85a89911931c870c722c5e9d6504154ac97715e2ccab93f2828b86b89d8d7155430b5484848fb22605731c5c84595e23c2bc531131f64f85c8ca17256835cad15665865a4208a394bd0c29d6598398b915631c7716545c8d07514235c4587d0a121c908910f64755511d2662844c93505506ba6a13e2769a97e3a8a10752b4594aa90a2be27c8d0550ea26466485544b911d2324a8554ad18e6585f92913231ce50bf10f22607a7d90e5749988995632c3b8a10af28c1ca8998e2762349aa2e2269483e9d65e82b4af1f646c1f90f0be1b4998990b61dc4f88f1ae32c848a12cc1f42bc3a835a325449510a204488830ee2841dc8c91b21e5685c8ae27a8488f1792a27288799622e3acb30ab0d72cc5791a668e2077284478bf0fa17c7297723628c2ca8b97907146caf0eb2b43049f19a15e4f4fb0eb474d309a95113521a48427d5d1d4bc85790a3ec5a97214634cab8fb23644c4f8ee20c0d71d4d28ab2322348e9725686987745c4d4b32ce23c43c8712a0a63ac8482cc87244264b505090e254a30871f421c41a5615e8c82b91e1d65543ea2e0af19cd30872ee34c772f4ef))))))
(br 153
(br 93
(br 139
(k 7 22 0x14d1c48d8ab1262745b96a65ca48848b535c50cb0a1a68c1fcb321e089abab297e3425945691b1d6424a492a21a4a457519154464a1a561ae11ea690f4dc4656d0ac9092552d0d72860fe43d2b14e1ec5ba6a102274618b68e219a535371372c45085fa564ecb0889a12434e5)
(br 135
(k 7 17 0x12a92abe4742f92b0b72d42756d2a20b34944952b424475350731ac4e48497e17e26abba762124ac5f9d20b524abb95f2da4ac169192e46184a43ea4a2dc60c9c8b94d42dcb52760bf25ca7a322320e4931253a44f4a492a2ca4d4911530712bebba560c229a9a9292a2b68af88d16a1c4284b71955245456d424d704a9ae2fcc794d2925b42dc7526e4d4c7)
(k 9 27 0x12a2fe4f84e8c125c3f93b086aa2ab84b9d61ac568e92121d26388d00d66692a1627486944c398c31ca494b704bcc72ca2d43d89313e16e4b85b05a96e9b8e544c6996d28459431c0e62fc4b8c71d5370c72ae9788c8fa898929574ec5b4e5057d132dd0911330c31ceb09b89521a2f46985112e3ac848ab2dda732e4780b7255371651ec31c5f07b2d434c4ba5e25e1fa261627286308f30c55c7f12f24c3065f8b753c51a8611ebb88c95721a284b68390711625345e8e52aea18a18928cd465371861092fcb50b113e3f88d40c2fc8193718e5389b91d2125dc928eb27659844d372ee2ee63a5608ea5e5f97f3461acc09430e65b4b18cd27630c5092b1662dd35086a6e27e6387d1669189c9291094fc494b908d1412ac618bf1222b48f2da27e205190713a44bcc10974dc234b31252c41c4464ab1225a8558671820e6568330ad142928b52dc5fc4f40f56528242494abe2348c8bf09115c5b85112a3faa274a2660c4889513d5045448f1795bc4bd5329a5244d5570971fc1d29f89117e2b90d11911925ab2a9e23269d8508113d23461aee2327289f85aa26464ab96e26a15d6d0bf09755d4307311e0c6b68971d25248c9a74dd1b0910b123c4b90925a19c669190b1304234245192b4284b908d29c53c4890914f2044654328c28c5696a1462345c92114e4b448a6a08d53c5688f1c428c4798615a484518a124d0317316b4fc929352be2365fa562a214e2352527a2462b91909769cb68aba56232af84096a4d49689311921265c5a95f2dc4fcab0b711e55cbf897139234a085734e898b295716e4d56f1193264e49494113d232af847a865bcb593b2ee53ca99492424d52f3acd7)))
(br 88
(br 107
(k 9 30 0x1d42041d55d4a48c96d0da0e49c8e90652ba4c8519720ea2e51d0a32840ca4c8e92346040ec938b71361743288d07f50c4099a0d25f8671811823a8b49194742349f972928464cd4b42045192613227c5589b0ea25a7d90f1461847d0ae919292204558bf4943046692e484cc91b1d61a85f8ae9820ca1a430c9714e4084b8c21f4468479723a4968aa2ba4f4969a516e4e43492a1192e4328950b64ecb183911a292204cd10d49c598a69861545f922352226c88e91724aca48a4a3215450a2e21e14643da51224b43e91b0c68791d19a50486943276524a792d13e3acab96617e16c598fe34a5a4a18eb236276a48991d42cd5f15616646d2b01312540c8da9a21e978878c11d69381e96b24e276e1887949464c083e8aa55c2cd4f16e4fc5389f156b185387f2724fc5b88d0aa4f4a49f625627c4c84b9f646c93a522862d27488c99a434a4a2e12e90a6a06313c284608c308d1424c8fe29e4dc4790f28c28451a3a25411a4c9220ea49d290bc92713e29c959992d26442aa52544810690ea5f830c2d8fe1b49b8a10d22544090f23a2dce9394072608690bf3a4658ab14e1965089f0cb254908518670be2ac4f96512e4d5292720cd1dc4883926421e26c952dc11446c9fade28c9084d996146a885b8d62064f91d1823f81dccd0aa1324d87d1d228c074cb18612a5f9210812dc4dd1d1ccb5)
(k 9 30 0xa71b43f9a62749392b45c9188c91e15a398a316a09aa2e2f8b712b30c4792e4749d88c853a5650ceb0e50e516a5393b2724749e9231d697814e48a2e4f42792326e23cb30b29d6a784e46991d2dc958911ca8984bcd313a28cfb09ca2e5e813a3ac4ba266687d26a2cca49231f6464958e527c49c9b8a324646ccb05ba7244c7d92b23a4d45a8cb1661f4569821d649c23c9689d122395171f64a84f92f07623c968a30e630c9f87d1ca4ac919374940e54bc5e8b529ca79131f65349b8972be2749f8c140c3ec5984e45a89d26c8d98326a24c2d4cb15a2cc615250b7394cd1170b34dc6589330c2d491066861a6eb2866a4a2549d91e1f619a4fa560cd27c4c8fa3a44746197a0fb4d4b943c117159275273943993d0c34eca789392e27c8c8878e9474254ad27207d2d44eaa213543d2b12b1ca9684648ea768d82750f15a46c9c95923a1ec4e5652e446c8b98201f49cac91d34c1a45a89128616a9c91d0fa27a9582d539434595270b5182244e503e93a5ca2616e4748989113e226938b31274e44e53512912a959213acbf))
(br 83
(k 8 25 0x9b98314f4fc4b8b50a318c0eac18a79325f8b9a5e10d49cab11e2ee49ccb18331c18c9bada50c658cd18e15d790b62ac5a93524263c9795913a1865f9095c448c638a7a6e4bda704888d0a3284204b50572aca193535c1fcbf0a327423ccd0669ae2b46197725c2acd346c2fc4649b8e94745c8c72f42e45fabe1d2594b6a5212727c6189105c8b65e4d717a25c69cc709b42490850d032a24a4508bd4b45989393a24e698938479aeaf84d894a4e5b84753f1668d9d615f4fc6389f26a4e4ab9371961d6868a331e49d2b06395f19a9f8b30f632c5188f1a94bc1729796e27eac897a3a10d35c908b313a3f8524c763c5e88e8cd212699f62ca58c6b92b34257c68495a6a55c50d2931e3424a4e517e4242bea1961292ac8c795d52c2568693a0b93a43a5354fc4d52110d2b22fca4a6e16a9188c9592c63949f92b4b517)
(br 78
(k 8 24 0xa889b2cc3a8a30a3594234598951dc265a522e5749d8e50939512f628c8ba125a86695a29a164ae9720e22e5350cd17248a1e3ac89825c4786718349c49cb509293e728b39274d49d89aa2e8784ba5e434a191330c5584b47593e6692709f30d131364f45094316613e7d84f90932c5a935246109494338c324e2529b892a7a252328a10670ca4c85ed4f2761d4ca84d1421ac3b8852de3ec9b97229eaca1e2122e494a361362b2669ca2ca58486a2e21e7496e12312e3952f13e16e9387726a1f43f89b256244d313f1726342b45aa5e2148489507116e594b69492ee59c9b92d12a2d444cad27c2b4349092b2504b6895292134319291361fc48a4e16e49d1713d24e9a8ce83492a4349285aa8634c9aa5613d2928494f17249c25693a6a1224d53b12b45c9ba1e11e1c42c848a1a3a41c474a4a2a24950916511430d35394bf)
(k 9 23 0x979134bc8d2ac5f82b96640c5183f8bf1662b481a8627e4d9ae1ae44c26d7331c608ad2526b8c317a2fc5985509916631c6525c1ae899092a228c7d8e53a425e50c5fa263a49c8e51f68683b84d95f31c608e509b58ca894d1662b4338fb2d425e2fcd74d459ca18fb2da58c94a921ca25e5a85b11e1dca589711318e5f8a31666149a9774645e4b317219c428972522b4978b50ad16a5f89b44c7d8b6a9a18e2da81a1a232a489fa6a4f827c558c72da4348c93535ca594912e758d3030d13296ab97f23250c699351f69588e8b912f44c1fd091a68d86045dd3d4ac35d6d15115c478a89f62fc4f5090c75644f97b0958d2424a989b0d72cc7d87b13e564bc88f57c35ce913d5949d82e42b4d704daca65a7a4ec4f48d1634d472a5e25657cb69094a45442849b17e2d49aa3a15a2d47484b8bf2cc5c88f11d31c12e5999a166122474ad0992e4d70b526a5dcd086099a2552b4650f0851a607f1361c58d2fc638a4a3216658d392421ca34d2d0bf2541ecbb8772dea693f0b318e4785f89543c4ac5fa6a1ca2b4598c30ad1849f9491426b8b194d0ea2149694930a5b42fd351ae42489a5230a4685c84d98e16ca58c302d9225f83f94217e698c10a69362acb50e943c4249759517)))))
(br 148
(br 93
(br 114
(k 7 25 0x286484969192a6534598871212ae6b9352725244bd3b12f22e958409d223245cc1038aa24e84bcd72763344e88b21245c25c6691925a2cc4ea8634c4393546c5945e94d2b2334348c11624949a8631a64b49ca6e13546c6fd251d29f88c94626e34c9f10929c1aea7a4619a25e9296e15a2722dcb519a4d4c7)
(k 9 28 0xd71ec518d72264dc0c8fa2cc1a48f1551243345d1a62dc1d4610da0a634c8b83e89a9469593d18e2dc479420a146ce910218e1426b9170b25c50910907546c8982847511e42517083335651352ca1a48b88b0d70bc3685d1c40c69b9570690f68b83a9570a64dc6698228c4785f8c221c5b889aca226698e908f4f44849a9164e82466b8ea31c9793704145c668bf2323a4a706909e88a509861173345395a1ae22e0f620cef26ea78e90814f427a6b90910e2dc4e916162524af0979de2bc358409ae2c44f8534ac2c43895a0d72845c48f12e27c5791b07d45c569861ae2c44e89f10e2566687b09d162618958d714c75a6a1de0da408c71d64dc9187d2561443a8ad29c27c74a322a8ab889838a9e2fc53a5e13a11353ca127a21c5381c4eb4ac698cd42456857d4f6041d677a7627e57c9da46143424af86711663895a6e0a115a34c6195f625170b316229e8498b10e22c5f9a90a12a2464518b12044785993a1d64257b0b5a12ca8ab94948c2bd811812b50f14f2f663450cc72764dc4f8a3212b1a4a095aa234c969de0fe3991b2464fc44d3710e4ec23d0f18e2dc23c4b9350d64f4598a715a57858b02424bd15504ba1ea796303e92e53c668a74bc335432b227a8497b0e49ae2cd5f11b10646453a461ae9b8878a12dc2cc9f038a6e22c5b8831264f44ea2604507116620c8125c9d8390c224c748b113a18c5397e2424e49195727e19c4989f14e1ecaf8b731c2764dcd71623a4958b714e274a19634d414f25e4b8672925355110e2a2509391262749f85faae31c55c9f8e94d448ca71232265b9d60eb02c6b95f10925e26a9589d0bc8c8ab14e2125f89345c50c334a10a21c4538bf2b4b5))
(br 83
(k 8 26 0x8b58c5e87f52c3296d2362ca5685745c508b6a7a0c352c08d434bc35d531174e46584651727a31c9b92d48c46c2ba561ae3065b9174244f86384d89fa6a1fc3e92f35c48d0917a1ae5b84dc9f92f30c2b95934c1426b8ad22cfb0e50c73a4918851654f44e92f1365643e8d499a12335c56a4a2f42868d9532468489926e27c95a9e0fb4fcaa92d13e55c9c93d1464dc9792b1062cca886996e32c5e834cfb424a9b1e2324d49b9251ca212408b51d254c4f8ad2fc554a497d0ea5a4a896d27e27c659392464dcb293549c53cac88b13619c53cbd0811d49c861962284848b72462b42dcd724a77828463a5648cc782d51913f4f428d492564d4779ae2924ac9693e0973bc6b8d325aaa82b8ef50c2d68b9161de3348c95510619a9589d1a630d1b0b127209965463a565f85fd492322f4918aaa864e44096549ceb)
(br 73
(k 8 21 0x1134bc6b9861d4309191a626c968d74bc7797e33484855cbf2127285a98e2ae0af55435c8c9ca21c3291b10a8983a8d710a5f93216216a9788f1663a4898589ae464329d617e4585f8c74fc4f446c9e99318e6bc9f9494bc6996d1d622d650751ca5958506b8b52bc2aa699de52cfb11b11b5747d93f4d419a2fc2c53b4f44f89b08f3ec978e918e25e4d4779ae1861de849632ba4d49d8e52a29f830ca5aaa564564b69d633459c27ccd1952bd351553ecc28afa121623042a9531866b8d7865a6a728b686ba762da848cd32a3bc758ba0ba30cc74ac46c5345889926a959651593ac2b56d2962d65e461a768ca1e1351391c42b8d34ac3d895a861d64d88f1432fc2ae759433bc2ac578eb35c30cca94b232334bd94916a978a5aca4b428625c5698626cfb12f2862725f8ef0ef3ac4595f12e465130a115d4ac388d317a4b4598c32da2263294d1de8489a8eb4fd17)
(br 88
(br 183
(k 8 29 0x698c117e4b4a19692a2184bc84d8a1655852b26b46185e4c115534c518eb204104ad0691d2b687d91730a53d490c117e2aa758c32741d54d13d2aa30c4e94d0625b49910f292534cd02919622e6ba420551d4968bf1325e844ca4aca2842a8e92f2614958ef2daae8938c3196052508991f45744f496ab25b4a194d46435cc08cd1d644c8b87f07d96e2ae6b9176544f927074b2a5e54d38a26e44c9388329ac284f84db2a564af13d23249ca197e32a3e9390a4aba55c9b9c515e50d2b06bb821fc9393929e13eac8ca8cb0b72844087d1545ec8307d2fc9583eaa21aea1aaa5a828d0f22e15e35cef0ef27c15c971162765b84e97e50c9f9210b71169b8a483bd5353d270cd10f35c939432da2bccb4d422e5792f17e2266b8a327e52c9d93516e11e3a441a1e48c23d1b13752426c4d4bf50ce5)
(br 193
(k 8 26 0x1d28b9551173bc484ab91744c9694b0778ae4fd1b0d74dc7d8aa85191b35d630fb1132bcd30e949c49c3a53d1f64942e87d1253bd0f09e86692d53ca11d61943389d0fa0d25784b97e15520ce94d41d42fd131a62747486d14626e8791b1667282dc6249b35d191131d648c3951b2651727a59c328e917a32c5f8c309b46435c619233bcca8aaab21d6a1848d4f3944651b0d75b44652714f24649ca5a921ae7d8729a611750c9395d44c44c879271de908fe0b50ea508e53525e41a8578a62cc19a5a9ae1949a84cada136208bf4e43bc8d8bf2b42cc7588b11e26c0eb4f50f2fc7787d2b24b4c285750f5544fd672da17ea485fd1949c464ad22e1d6a19391532769b89b9ca4941a649c9b0971fc2dd3d13d3bc1fd730d74645692544c35c4ed0f3ec6b)
(br 203
(k 9 30 0x669171f650c5f86ba2629ea58ae91322e28c5087d2aa8d8a79de2aa3bc89a4e10f3346188ba4e46c778d311744d4d16513f45c958651867584fada31e44c5fa4a14b4ac9f88da4e1d6a7845d4f50d350750615e46916a1f43987b2da34c2a9022f2cc8ab17a614088b30da1512d45e8a195e3342bd251a650815481644284831270533bc9e834a4aa48348a14d44dc89814a2e1b4e512528c1d423c9f1ca44c7d8d316e4e81fca103d8ea4d835186274598830fa2086684d96a23c778b71593ec26cc307b15426cd307b0c255c9b85d09e208b31252fc1363a9130c22d4bd1241fc8b8ef11b1d66b8674ac2042bc8f19a35c598148fa1462086b93e146958ab96e5b42dcd30da2741907593a2041147d0da2f4699350d707f26ce50555b4e915c30c6b9131d64ec8d83ec5725c1f4b315632c3bc1d51723c0f52b0811b4204e90eb21e3349588313e5084783d46425cad13d0fe2bc7487d13644c4f8970ce0644192b15a4e8990879ae1ae759672ae44c8b92f12b34c598959134dc26c899f63bd8f13b10f30c8c96d2d650c8b9252fc45c898a6a3227c27d3721e4d44dcef49c6b)
(k 9 29 0x3ec9591b151312898670692fc2dd3b05a85aa1e8c87dabeac85b9ca159535270e51653344ea5a16613e41a6a08b4d56d06b8bf2d47d1132e6166a493d26a4ac4acfb029544b6aaa0459364782ac4f96a3e8a10b54f43284ba6a136958ad1ca2a83d86d1d620cd311313222c7d95d13e0aaa98c33bc2aa27aa78b51422aa6594316634cb48c31a5132bd272be2dc23d2f0ce27ca484f9d224eab88ba462aa878a5a564fc48c77a7a18615ea79f6352a891956449c899591f443c8b8d73340ea5a86d24e27c3e8b293a328668c310f4ac8991b1de5555d0e913f5958114f1191d4eb12722eb68758d70d745c598c332a292938a9ada1429086b9f69a8a692712f2a2a78a4b0a334c09190e959434cfb22627e2b2a49192aa52d5d0751ca154a686117a1862485d2ba334bc8654e45643bd132963ac669811a69e82654f16e2d48b8a7a962568d8caa3222c9e8a79963ed3513522e116524ef2324f4918bf1f644d6d6ac7f11729627e5b87b256554608c2ad222c52cbf1135ec35c89aba27eab88793e5447d99518634c4d4a493d1a64fc9b8cb16e604478b192b3ec339c311615c4f8bf1de50c6b0fb4ed25))))
(br 183
(k 8 24 0x65454d09136564b72763aca793f2be9e9131de50cb684fa5a34c5789e9372262bc2c8672ca154658579f61968491718626e3bc7d85bb068787d8c12e64bc9f0b53a4b6aaa075154ad0bf0aa89b1a4b71462ac578ad2142fc778518b512e45cc493f2daca93b14f44c9193d1962ad2b1370af44ccd1370bf2bca994f2b2334bc8992fa3a49592329a52c9d95d27e2264ad170bf24e4243f97d2ba534a797b43ca49ca2564ec0d25a8b743ca48779424fc8b860a9e22e668a994949d35)
(k 9 31 0x305090ef0f623cbf92f3ac3acb993b2c626ca99862dc43c4b9f62568b8578eb34c5588799a22e9693712f2ae4dc618cd22e8988999626a25e89a4e256117256b9943424c38929de1d425660a9e34c6586586592e6686996d37eb388793d24634ca18e92dc10c618ef46c21e6188722e3bcfb12517e2dc4fd2b195554a19d613543d270c320c2bc5f95614349c4b8b71a6604b48a1aa222eae96d24a0ea7786729a20d131bf0b33bc3bd272264f8fe04f8348ce20c7107a5c4a493530c55827c69304194cb0810e443d2f1090d2b2855c4098632c3293516423c5b9421022284f84085955c750af16e6683a8ef17e6985a92f22e3bd2b04119a3d85f8a324e1022dccc92743c424651a60e43d8ab3942bcac8438c13ac919651092d46686090f53c53cb708796e658494aaa12524ac9812da53cbf12b50c50c5b8871de45c699f62aa9387791744c1ec5989f2462dc4795717b43c8d9493947f08991b32c5089b0ce22e5988315a3bc8782b97e0572fceb3a45544dc59a562b47296323632c5f8cd0b1b2a13e2dcc492f4ec4d8af9f60a12bd2b43c43c7591b2269383296d17e2d43352b45c286758fb22606232caf0ce20c4f8ad1ec4ec938b322e1d6699133a46b65c22e484ae9352f6a5828c478ae2cd3b43c6596730c3a98916b5944dca5ae221ea789b09ba1e53c3f9ca5244254314b26e53cfb05ab2a9185f96746c4dc4851744c3bc5b8bf4b45588981c4bf394848eb16632c9d8ef1f62ca419231254fc4302dd3b2263591b1ca6246989b27eb181ac8799a154b695a302424c39592ce4b4898eb14650cab877a363946687d9a62ac9faa614d44c4196324252c9d96d25a4d48b93f2921fc748ef49d83))))))
(br 139
(k 0 0 0x0)
(br 158
(br 93
(br 119
(k 8 27 0x6189722635c578a326e2ee8798123a4ad2517224c2049588d0ea24c6b8c12266148d8e650444c5c91624424a588ba0e2204ad1412f42e4568c111e28c4e8c31134b4b895f2ae48430d3717a21eac81cc9d14695890afe27697aaa2aa4ec8d90f1554ac249851ae55c9b91d15a4d4588bca324a830c958ad0c4c289517a538aa8c32129c83586b1ae40a1213c9b9570fe2ac3b827af21d6538bd0a34e43085ba321d6588c31262445f9491720619166b95a0eb2043995714e2446b9490d4494898ad2cc236489372b24245992108a534518b70eb274388bd3a4b5)
(k 9 30 0x23a5a8a32ae544a687510e2ac668c10c32c42c8a1a722b4409ae1869b84b8e20579d255d35146978d892a2724689aa9215726e6bada17e6986996e0632ca6b87f12628c5b88f302614b68af19a2ba9a8951864fd1915127e2f44e8bf11a2bc4882dd3f50cb68d3386848618bf11616a2fd390b705ba5e5aa1226e5c89f897a862868484a97a12e9b8ab15a2e4c72da0951d48d13734c12e4dc50d2f2d4478b315e8c823c4e86192e9786397e5c4578b310e484aba4a050a4a2bc4894123c154b50ba0ea5693916e25449497a12186614ab9822ae2dd5535d1312f14316a5549b93524248c2f98e22c4bca71091fc8e829d632126698f2da5442051908d2324389b98614e2429b95e17255c389130ce17e4b88ca6e544b190919a30c46a7e14327646c46a9e29eb28469354dc1fd7915f2541548b1862ae9f98f2aa12a9c83d8458fe5a8a793527616a8c8ad3a416a8d92d15e24c3394314f57c6085f0ad2fc244e90bf66c4753f186318535432be849ae1372fc5393f34d0313f04e96e16e2f45c94d13a848bf10e25eab92144c2fc43a0621240c970b54ec31c3fa562cc2342ba89a120911551912f4744952d1232dc21d3912325418cbf2425bc2352b11d24a3f95735c4bc92a8216a4ac3f89798e2066b92d242aa89f92f4d449412e465252b4af08c9ae1ae9195f16e2f49594e13b48cc33ac24248ca9847a4a5b54f14f17c53d1926a1ac284aa9514ac5544d52b30c24a3f8928752345b8af1252c4568929d24e44943aa3226a9d84991626a2882dd1b2064ecaf92f2464d4588ad254d70b90b949425c7f26a5c44e9092fc54c84919125234288bd0c648c8d8c292a4ecaa9661722122e5512be56425d191d624c4e93b0ab9ae3a44e9461663886ba061091c42c5191d214c4e89320618cbf09548c186a89354ac464c70812b429a18cd708128c3d8751d62f42887110e5644589715a274b72d50f))
(br 83
(k 9 30 0x2bc4651d17a484918c70af23a23c909a62e22f8b293930c26a6394358c2645c95905e3a49698d24230c8718f17eb686396d10e554a8a1214331ccd0c292d53caa90918647430a5aa7e31e4685b58d54454c3a89955c69c43a866b8978c72ac23a3f95132a097a3a2dc558931865f92b2e4c0977292156b188e88ea6a9b82bd1d234172a7a3227e15e4d52f3344bd092e25452f25654c9a99710e1734bd772aa4fc5dd213022caab89f9160b54d49ca3a4244654f02350c4d4a18ae12e0ae519862ae53c4c8c290e5bca18fe07f48c458a3123604aa85715623cb735c474c693734c5fcab8a31565bc2ca6ba9e484a18bd1914d469ada8d95f09f88f0cd5443f94335c749590d742450d2f26a47426c568870fe578b313510e50cca9832da6189797a1712bcd31370bd4bcb73ec11eaf91b32a206b88a198e2d45985f0b92bcb788706188716648d1919a2064d8a198e0ea2f48d074a465b848a6a1566986babe9f82fc8e9212b25dc6395f25a9faaa10ea582155f29254c9a9092b228d2b3ac2f45dd39167424979630bf5642bd1d12112255c3aca353c46c3acbd3a41ac2f51b1462c42fce92d446c4196e23c26a958b510622c4b820cb546cd717712e20cb31f612f2e4494eb26a4747d9a625e5549292130621cc305b9d61ae3ac4894634c8e8489860ea908610d26344085b9624942144892116e5689293a254ac8488a30bd204a58b12d41d48b48cef)
(br 99
(k 0 0 0x0)
(br 88
(br 107
(k 9 27 0x40c3046689527224457c23c33a7e8c861a2648444d2f08d4ac21e338b93bc6b0910c125c5f95311a579231460ad0c62044787512a12e2a8d61827780d24c8d6334b711a28c0ce9d92b24228c91977504a78c346c1392651311348c9a89ca3a5acbd89a8a6a328d8cb99540cb68af91b206a78ab85fa1ed3891a8216a778488bf30c7f11b34e57c9092b2724bc7793b50c1ac5788da329685a9390810d257d972322cc908b93ac2768792d24226a328a319a5ac5950315e504778eb24c0dc4bc6b242534484932aa23a9c860b4e332cb85ba5a15c3a8a4a767d819c5fa363ac4b9561bd172485132ee4dc23a5dc7f15e8d85b15525c27e5549093744d7b15728c2fc2d5bd40ca496d0b524248c57a9e16eb189a8bf2aa2e42d51d242184b1a1e23a4dc9a851a4a57cb68ef23248c670bf21e50d3b121286524fb0e913b4649308c96a4e4eb09a9222bc4b85799a07644c4a89b0954dcb510f3bc19d391254ec25cbf09914c5756d0b547419c578b1a364ec5f8972da474778c221e276819862324e4229d6186498fb0754846b60c5fa6a87a7660c9b887b864849c92d30a23caa89ca3a1355548c92d30aa98a98ef5ac46d43090a369f85251b53c4dc8c9972f650c96aca0ea2d4ab03fa1eaf81b53f2ba204908c30ae8986551316343caa9352862bcb591d2924ed2f1392f21542d89723a244309492544bc5b5992262ae43d2123a4b4579f61de2aeae985102524b694f23a0ca969215044e48793b12644c9586924216c5c8e93ad6f)
(k 9 27 0x26e2341ac478972dc16e899a620c1ac9b16650c23d5726e1a93f2ee59c408b70ee5047486b2fc16a8e94327e2b8479461d211b4fcbf22c26eb7a9e05744c46cbf0b60b68e88992211346cb688d1a616c418912864746b26a2369d8a3242c18272488a32422428e95e2b50308991d2721ac5b97e2e4458979862cc47535097484668fe11315a5f9262261325f8a30af3a52b08d9435e44589d0b625e2dd1328253490874a562cc4bd4f3ac4dca4835a7e3a495a4a25e2cc9598524a40c898578fe9182dd3925620c488c30d24fca49f614f2aa25448d7b1d64793b0c32d419d3508b0ee60c9a9370634742d54f0775ec3ac610b555c928a79322b29d97e1595948d0cd29e1fd5f0af1193ac8e9591f624a61861aa22de4d8bd0a48cd26c4912b57c1591249292b26c9a8ae132468e925c5642fd191d217e5c86196648c9c85fa9e1dc658c29192ba2049c99a17e4ed210b919aaf85ccb52421d44a8ac9062cc9a96330649491af65ba1e15e55c3389725e226ac92b04a95e9d834a3a23a5b92111d34c3a53512b5241a4149491462b42d4e908b34c478b33ac1825a8d317a2642548f29e3a5191132764752504e89926e5a8acaaa2cc5688f37a132c889baf625e464b707f48c2648c8ee4844653930c1d49a8558994e4a79232e4ef))
(k 9 25 0xcb07515a0ce4d49933215aa485a8993a4bf15320cbb89aada2aaac8ac92e186564ab94d1561d64393b2da2649b8cb4ac1dd630ad2dc2dccd02d52b4fc598cb0ee2344796516e1d4a79630b52aa8da1205c96eaa8ad0b7664418ac92e4ac15a2e4ab8b25785a92a256908cca4a4251307496e91827e959554bc749f60c33ec46d3717e4ec1dd2b155484b693508d25e1429289124648448cb926e212ac865a562ba5bcc19f62462556d0bf2a27485c8bf4d4570c316e54c9a8b31723069b96f17e2beac8979d62c6908909554ecb685785f9d627684a362362a69299a11a2fd2b1ac26c5f93507125c9088d24c1f630d092ae4bc4b9531532fca78a7a065548d8668c34843ad352da17e1cc75a5616a212a8ab211e32d2313515116e6195e3fa1e0bf24a8785fa5628c5588108116e23ceb10f22c7d84ca5e12f1d5130b91ec43c8d15920c46c4943f96f43c898750f64b412ea9a564bd09157043a4a2dca49591554850f17548c969131064bcc312b0ee43c2fc7114623c468aa93515c3d92624d2b2ae15cc889710a1a4578b72461dc4d48d12f1d41cc8f102254598618b520c3d8ce16a1869a87512a4884bcb912130c9283aab25244192334c0ea5c8499325685f8aa96a20443d7b0338d25c92312f2dca697d29e1ec469753a4ef)))))
(br 66
(k 0 0 0x0)
(br 88
(br 116
(k 8 29 0xbb30d2b25a4d41f4772ee53c2dd3b17248ca587309b28c7d8d315a1764b9032361728785a85d8c31544687d1724d4eb1ca32c4b4aa9351d6302a78caa1e21e5a88d1254644355912b30c4d8d309539443cb707d2e46595e0578eb2aa4643d88b12e5d89b2462dcef0af4dc32d0f1724f87289f1965382bc20cc311a12caf91b4ac9194f14e394395031d6256aa83e93a34c20cb916e2b42f50f0cb27d270b532a0848d9a507a4ecba89f25a594aa8e515a1329a83093a5f8154ef2ba106968bf29a5943eada11e2540950faca88a12b0b70bc954d44d8a33025b46309526a1f8ae90d0c26a41e92d1a91b42d195534b283e94d494254b69ca12a568659320831b4b913517229ca68c32342b44c89525c12b1f53516a44c8c88d14625c568e52acd7)
(br 140
(k 8 40 0x958a712e5acae8ef0fe22c9793f24aba99503a694c28452c64e49691d17630475031174d699913f1de2cc9b93b2363ac1e96d21a1154921e0824745caca0ea35c4946693224c778971b45dcae92f21e3044b8bb2264741a8720a70823ac878ea4e4b692d23a24c368391540e4210cd0fa5745b8450da20c4c8932ca5b46108e8ea5646196d0da1548113b182434928ac85a3344c84507d1740a4412ca1545345b8970da1aec18bf0ee8e86694e25643ca68d71061f4408552ca4948e8ea5a8b285c87d494b689294e24a308928c1154204cc8451745754f12743453d3b19a30c1c8930642bc4097a0a18dad68bf11e5243a845925204ad12d286614b288f0959d6ae89695e25c359371762dc1f4a702932c2fc9ba1a2f495)
(k 9 30 0x2aa4d43340fa6b866a4a40c1f51b0d748c5b8ad0d73ec1f52f5e495843436a4a15e728b512a1d4148b72845e46b89f17a4d4ef0312f23345d0e54e43bc30cd75b4182274698d75e4bf17926a07230c759130c2694b29422d472b320450bf0ba188669ad1b45a8fb5e44941907a4d495b024c8490938ef1ae5087792a3ec3a8bf2da5946853515a8e8bc92508d93250a1e1f6c487282263a87d14329d271de032758fb17e1ca9180ca7224e2852b0954bc5e50f2641c824a3a2042685a8aaac84dc493524ec9585a956534228ad0ea7649a8cd2be5b4aa88207526e554958b1a1e3ac4a86113a234a19232363bc550fa5b549053d2521e4c89f17a06a778af13a5749910622c4e8bb21e1fc3d86b8da1ae7789f15624a5091d18924a4743687b1561c8fa09a1326baca1322f46b8771244d84e8192fc0da9a8a113a5b83191e14e5684d4cd0a4284928ef21e2ec578930b7274ca92b136106518670632b4168bf156124a68bd02a20822c24a6aba83d08d0469ae318bd1424aca689295a2ac1e8aa0f622c9792b23623c43446c899ae0fe5f8898b60ee9183fa06135434af26435c570d715e15e249f617e16c75897aba40c7d8d71ac49c248d715e2fc2a88b29c0be1b4991f62dc5692313e35c5bc7d04a1540f49d11e778928a313a8785743d06b0526987b13a154a10fb073654bd0d30fb35c5791b0d34949688b2b23ac2aa699de43c43cbd10f08a274bf09f17e5946b88d2b411422c7b17a3388213a11e248ad07f22cbb1d4b9)))
(br 119
(k 8 23 0x272d298525635ca696903930a35c4e94d3a40a1614954242551d07d174474810b25254f1d53b15f22c7592b0fa27612a95a120aa6189fb065c43a4c097a2565048121e16a8eaaa2b222c61a6e15e2545cada0b95543e91d4342544e8391722042e4898ea5652d1090e24742d4bdb2a5a49b94d2924342c8c204a8eaaa8c33041cc6545643930a1aeae8b91d224c8696a8c81745c4b517e1f4185ad11e8489d25a0e422c479d21028c85909d304a0840a6e2b52505c8a49d6184510ba23607d3ac9b89729e958d73a42e47523a4e535)
(k 9 29 0x11d2d23ac9593711d55c9a97705ca0644c8e8ad2121ec74a4a5f889a5a2f45a41f49ca8254c3d91d186424bb98d1468d874a462b25081ecb929c44c8d0bf0a095e899491021555051b2b25749c8b09862ae494ad0b92d42bd091651d22bc618e526a494aa91d2dc44c5b91d11315a4ec748511562545c97e8c89288da6e102a18b717abb85848c88ca4a8991d1ca46d230af0eb5544a8e52720c65a8e90c34d4ae9231469585f90311a2dca74bc1132d44dd35256394929692924e44a99a2fc21a4a8c32d20848986d272234c10521822348489219a5681563a96a29c4b8c10b224a3ac8d07540c2343a8da11a3f85ca122543e969095172235490712dc41036a4a424728a32c255c289790b91fc8d866a925549a87d16a5a45b8492721c8898c212506d44c8d07e1723183a9d61c45b8728721249693b1134e48d95526a1094ac9b92a2d4a12561dc9d94d25a53c8e95526a4944585521a1425a85117e55c9b839182041284b91d41d459272048928508af99a848b72265cc5f8ad2040e25a9250811720489318616ab290305c92f15e29c498971d4414641f41f4b93a4d707f0d7060a56a4a6a302ae97905d3a41d295a9a2dc235390ca96a4e497a32256256a6ab212ab686191922c6056504fa5630ca696516e54c97a1225e55d230c4a9e654c194d0eb0438826b90908d23c424b74fc9a8568ba29e9b8e949416a53d194750f)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001001004400000000000000000000000001, 0x20920d4418000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000001004400000000000000000000000001, 0x10d4018000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000010001006000000000000000000000000001, 0xd6418400000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false), (133, false), (118, false), (136, false), (145, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, true), (136, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1.result
