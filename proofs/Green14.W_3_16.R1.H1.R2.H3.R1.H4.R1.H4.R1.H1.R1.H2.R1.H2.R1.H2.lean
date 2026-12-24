import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 2 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000021000c000000000000000000000000001, 0xe2090000000000000000000000000000) :=
(br 97
(br 105
(br 107
(k 7 13 0xfe444a282748748c8e89ba324b4908790a126a2e44e8951fc4d42e51121c4449b2c426c4588f29413a918a52253d12308c92327452c9fa8a5893b2b64988b88b89b84b97227425093232bb96216296a8e074abe2be9091912314a9292b51415f23cbd5844b44b451525242af93b2e44ecb5843ace48cafa1e18b5141ad4b45d0b0122a28ca26a4e92d2425887311e27d01)
(k 9 18 0xb10a12621dd010b14fc2748c8809ea05d404890888f657c9189f18b22c494919561ea9d87aa367689c95511b4044f8e61160ae9da1e06b2aa13e4796a16a5089884ba222725349691b51c929621022e44a89f14aa884b84727445c51cb120257d3d14d2be294294750b112a559da4d8748731ca2a657c4451725a11e8c8ada762228d93540422c224af0e52624d8b913ea88ee9b81b82385090e27c45a8e08e962a38ce1611112e4a284fd5f2ac8706726c57890a6e5ac2d421cb90f526c57a8e358a38a29624b84389b17c56c2c4445674f49b859cb106b4dc224af13ea888d888a6e8082656713e1724ba163ba562be43c5649da6e11e14a4b8b10b126c1fc951371365a9da26e2bc5a92b06b2be5889ea7ead937262122359210f2588588ea122448394b11fc23c7486b57c2f64ac9da6e87aa20ed4fc9309eace2569b84c53d25c43ced27459ca493d24a2564b8bb848ace25c10eb3a569f8b3a1e8582949d11613a4754b16724c9d90b45c2544b4444e524216726ec09972d6a2898a365888d93622e22e2b8872741aa2747f1122721fc9107f25445c8d9261114dc8f13708e4d8ad92b21cb5404bf15128a28e8788792b10f59c25c4d419d4528424433936a38a295116a7482456315f0a148d2b145474879474f4b103591b2c41ac4ea8e4982986b055ad60aeaf94714521c45a560ce14295891272ad95322e28a8d89c91e67846c5788b13a9689082aaa296d2d51b4e451c4ea7a4d44d4a288da8e306aca6e1594dc9a956096a365049ea8e242a99111474649a88c94725a0ea909352229bab6142116678508a096aaf8a393a116b58b395f2ad2b40507))
(br 133
(br 107
(k 8 16 0x9289093112121445890aa212b205092b42b4991090ad484731212853d1ca1ca4890f10955c1a57513d2c44f53312326247c2c52b544544bf14a4b49d0919171174c443d2b177494a5142202ab8328990a123c5297a13a26c5ac194a51fc194970929222747290225a43c8b8e621e56c43d6722e51c8f1574acb151422425a3b856d7523c2963c92124a4d94a11f484928428498a54b484a7a28a8288728413d1128ba4207523c4489093e26a43a5a2963f8912b425a5d4528f24149d31c4842565152112b5444288929429445a5a25a4c8484a526c8485293a1220f22752d2422568495a6a81544ea8a10e72852d2545c22e35a12212908909093545141649d0a8a564596909928a2750906d484bf0a10852b45289f08b27a4e82644e9165f8b14b4b9)
(k 9 18 0xc38749610e9514aaaae0a12aaaba7e10218b25cb959c48c25cab8a3073146b3abe6a89f82e4b097b57c4e94521c5150f14621e08eaf84295f1160a111c870a143d5915f4042e4aa8eeab8d613aa3811d470508e925ca3abe0675942325f5a725c5644babe09762c4728eb3845d3f03b8c710e8d91727a08e95abe2bea38af863a7a0b3abe8c9014b45fc514aa874ab28ba4a17720296a8e4c44c53f52d5b09d2be5145ca1e4d82d577035a7e11b5553b0d914927e8d96128a2b69da621554954b45c24abb846d2527aaa8439173a44fd8b57c5552b13125c4ad0f04986516b43d45145204256a2a7e12219c19d6111121cab07710e4ac4b4a2a2e10e9f97214525a4fd4b0ab4ec2ad2b3541228c89f95f15f5042d69fa8a9591762c28aaf93f2768dace5f8af8554aa90116496ab62424ecad2f652d1710e2b6af890848a622768d8a593b2b28bace5f90f2ae51c8f03589758c21c2fa7e1194fc9e94155c5d4bf11e0baa62a59352d62ea9f8aca8e1475d56313525a4c84b96728e9589693f1514f456c95a8255c4b4878915658b2e4246ad8968c89230ab1265aa622eaaca9618756cb3a1208f5055707713d1ad6308714155cadb16638408638a321e9689a92226a1429696a25a9084852d42428c5585590e2b25fa566a814ca0a96212a396331618e51c1dc45b0eada368f8668bf0334ac9024a8ad1325188497a147364a104f49fa2ec596704fab225ab3a6648c58c142acaae2ce58d3f2629589f8c908758d1f2ac4b44949fa2e43c1015d43952559c87a6656c4fcaba4620256c9ea8e19b21eb382ad672aa1dc39aae12ea3a56a28bf96723e125262b393f2eead8294af8af90e26d5b45cb183f89b12e5154746ccb))
(br 140
(br 128
(k 8 14 0xd508e95a2ea668d50e44ea5a2b42d51b26e5144e8a38b53544b13723635472945174b28f52824d48e83f89b24cb5859a6a30a8a5a82247a8c628a3d48f274275512643341844493a3883d422d455a44489696a28a2d52103a86228e3893a5882ac5348e92a514cd16229a28a2fcd52ea2ea96831a6a4e99211b5143a86692a544568675452364f4e514d13d2b27293a05d514395592825b48e96a26e132a28a296a31d352444d45345a85aaca5643953d0ac9669aa6e13727aacb16133274a692127a29a9b9355f42b24753329a13a28e5a9114b49e856a6a638ba84e93d544484ad1322765a9aa13751caf94b2561669d896a9a5444ed2146c79)
(br 103
(k 7 14 0x21c10e1fc6b15e28c4eace4c44b9470b506b2b4474569561224844e9722561dc2ac8f35451cbba368f85587b11c9dace0ee9591b23e31c52c5449694519c9593b43c2aca595b2e62b28fa2e0f222c638a29ca5441fd1755cb311f15b06b5ad470ad46c11d3306b28a59d3b15f15647a0e13116a16aa29022ae1228b96647c1325a8b114627c4891e12223e5a95646ccb)
(br 143
(k 9 17 0x215210568af215510cd1e47289096a1ca408184971020f2204870d71cc43c8f27420aa896916a1127291d26a48847891077334175210912d44e96218e5d4395572d656c51c41cbf12e8d926056a422424386a8b9544242a89564484e8ab1212d48105116a324544b90f2112408ea0a6a0aa89220f25444089d0bf12e8d89124c414968b5137334ba855a422e42ea90a36588aa28213a4155123a0875444e91219235a0a48935044aa21129b9ca5a40895657108951c51c4e91d5452d04e9aa2821164e9722ca55c9a9691474b5372363a8968a8a361666392615a2da414890935d49e9354844dc4d4cd24213a5c91b2c4710910ba20422c3948f048ab255b1e10239448a2e1ca5648711729a5aca099219a55cba89b9ca9185c88f12d2428d8d551c2ac3d83d92e1cc2ac8284d22c3025595b45c1e44090e0b21ec28c8b2364793a09710e559472d62e251c8791e122274b92c44707926646c26a5a9632b21568e8b5a56ba8a3aa20f2b482b5752c64748503289510aa890526a4889988b8d75d46049927416345d8b28e29a9b99a2d646c4089d1474dc2e5173947f)
(k 9 16 0xac896ac63897528222e4ec4953721e26eab93f39425a87a220fe564878915442e43889151498816c6a8878f65983b06b8c752c6b0990b359c8f0a35fc15a6b8b526c26c9da0e0e52cd5b08b94752c26eb8819d3739459d0f2ccbf833897059a96358ab5cc17c47a8e56488a6e25c2cc3c8ce4d826d591592ac5e4514b08d69da0e08f1ec838838ce27c18e20a33a6e11c45d4b17113eaf8d609b9ca1ca4f8f259ab628e26caf8b59669589d83c8359467293d0baa629684fa8a6b93a0a335c5a83d89b2cc26c5c826d590810e54dd170674ac6b0989464f4a29ae0f24444dce51725993a09bab2478a29ae448fe9983353717211d1854504fc655142546695623c5c8a293a4886ba4213111e3d53719a038b423084ea7a244b4a8a2625c85c9374841373d48f46d470f50535372540ca2e8992b2254a6a8a1323a8a289b8fe1923588d926829223621ea569050ad5d4564a2a9a4442e4195452649d1451ea4145d47929a2ea4a8ad48411c564a288b4dc59c870ad0f551c8f06b41c4dcb3335510b50b948466866afa2562cc6b8cd25a4e883882a7e1362cc9d0b34b41cc4e99a13a35c43c9123c4c4b55142ee4c56517f3d44b52508bafe49545123415374ccb1))))
(br 154
(br 56
(k 9 17 0x8389fa662b265d5712b2029b8ac9631595acab8abaa68f88faa699aae4fcab2b611b264ac89f4dc2644b53732c23eab91b0574dc2ad772fc4047a94535c15347cab2363d446c55aee1328e89341c5cc1969091b4dc2c47489d06b5550712535c6310f2ae47492855d3747c55d6110f23e48465a7a2aa8d8ba8551392449689d2847506a8c747ca995728e19625a55a0e52c8782fc56cf547d1b21d8313d24a23a41c5a49ca561ae878a8a3627a9089ea4a5889085155124246cbf0a8a7a338959250a15555936441cbc8cb17e3a44b4a10509b2274b3137484285453b42c28e81e52141c87874a5680abe1ae0d75846b25617730e919470d74855b10f12556c9596608daca242bd89f60c4ad474dc4443b4a29392444b501024555544b497511b4e47906baa228a5093a335074ec21e9888d9210995544dc58a4a6c891a7a17756c5e5370872ac6385fa368f89e91f24c5153341423a4848da0e272958658772364fd310470b9aa6b58ab2562a26a93923632d1f11f0791ca2746391f55c46c9591f1dc47d0f2cccf)
(k 9 16 0x1014dc5f83c8a64ac51c6b09b97e658918b0a6e43c4dd211530b35ac1dd5b1968f85855726e95ab22b22fc17e58cd94dc54c6a8bba6e46d1f0910bf2b45899626e95a4a09d09d2fc58c671162464dd453641624f46ca464448e89b94d153414baa3ea889291f2569c81dcb117e2944dca995a17e5c9ca17536436a426b85154721e1514dc6c93320233caf8ee23a48452d0f0438d69d92b2fc51cbf8294518b53644b54727a3b537074a8e9588732c2b44b4b109ba5a80874a721d2a2858933484678cd125275071470ce2fc8089ba5a4842545f9b26b8c60ee4f4242564cf12b404514ac9624f5070b696156c4853d28e9b8a286cab24f4809960d64044fccb21e51c1ac32c9515a2362429297e9b84dccb1233649e9210cb244a10b525a1729084ed2d14721ea2896ab24f4a105928a4885f99a83af219cac9b256c5c8908769215653713941c9688d93b24c5442545a9b25f820e39aa62c29ba02aa84991d12351456ca2a4224611b2663babe2b680aee0eec3855d1d2424b84955b202638958c743c929b256c96983155484a888793a13a3653d1212a2534b112127680a6e5982449991b091514b110751c24d3d08d9452444088da724b43c9252427684dd2118e4ad013a448c1464e84e92a2449087f4cc514525510a88ce24d7d12554c17e5c89d4f424c96a8e14613a3f8974dcb10439422744b4b11224750105098e24431d250955844949e9612664e94514717e9583f98312557ca689f4dcd935c5cc29a6a8b956c3588b03556b4ccab9562d60ee2ac43ae614c48c5fab60ab11c8b54c083956b5b3255c438cf28e9582b9472ee9b85f8ad32c21c5588397e5dc4b8bc96d4dd1b47c55))
(br 77
(br 168
(k 7 14 0x912144ea5a1b28489ba8228e25a25abb9474dd1127a1b22121e4518914dc83a724fc5dd3315508da5a12e99a0e4f454ca397710146c5dd111472beb0a6e9093106aabe2ac5c8b394746c88a561534fc4cc8093151c558a2a5628e8d8b386b1672cc6b9070b31ae46c99a562c22e54757d1d1210b94cc98835ca69074cd2d1614ad0f)
(k 9 20 0x9585f52528a999491214dc43c328368a52425c94707a91ea9839525272485370728da55a7a2f28d8f524a4dd3328a58c4850912154c4954b0c94fc4dd470811569590f0c8a4a4f42ad3f14741c95a3a10517e2946746cd9035c649b227aa29172969294707aa8e9689e89ea129593314743c2fca3a364e85292d04b4f546d471392b69985f95919a46c96a6e26e1394cd454f44f496a1e23651d2b1330ada7254c56d4d5d4958b0a6e4f4968a992d5143549b91617d56c294a39ea4ad1b4841ae6391b4750109726e26e56c4ad21494485530f552c4f50913751c41c3d4a2ab65043f884a562ce9b84b4f528aa3a3627a59c5647926e18e96a6625687846d4b0b34cc2aa8da8e26641ca3a568e9da0928d757d3313313359c2e42e52151c54c849332569b84a0b915b54d9107291d2b62a698b2226ea29634044c4930a2a664ea2e0a9a6e3c89ba1228e16290833456ce54cc23c23c794850145c29a4dc2754113354d1728e9885856712145c51d0747457cad89ba6641c8ba4a0baa8e9091d4acf50514aa9214044e8b145c36476a4a51c2222665353103f9629ca2e163365251313b4a39214dd771072620d929a98a6e1ca1ca564a6a2e1ca2e51d4cc4e52b1374850f5ec2fe9b93909ba2e98883a3626e8889689b9451624e42ca4e8794b5171174848ea7a2620a5a2e9e921262588fe2364f416a58858aca56c8da5a43c8e92122416c22e4e92127e9e9261ea4c48791d13f4f446d3713d15f56c8da426c841d1b14b4dc0fe9b8afab690890a6276852c52c4e55f56c5f8282afa8e838a9a424c51b15f28e878b193d15b46c57c29498aa69085cc6ba9658d3945d0114d2e21214f426e909da4045355b1091014754709d43d5f4ad6d))
(br 63
(k 9 20 0xcb035972584a2a560b5a3a4849888f2ac6b8564cb25c554bf2a651d5705c8bf2b25852b1312565893312b51c9ea4615627a908d716251d2129a404485111234f4570ab5244f4991212aa515330b12424f44f49d266828828b0a4227a88a1209196282890b2a2f4a6a6222251c2fd57272246ac97f29a95a6e0990d91623394715a3d46a9014dc26e65ace4c415cbf2568d862c62d3d54ca696b23a524a29470d74cc9c8b594726e9889ea462d6166ac86ba464dd2b43c65c2ad570b35ac2e4ab8ab25627a918558bf54c52d7f05b59c2a6b68f52ca5353769c3162b66aad62ac5349eaa62a64ad67236c785c9532aa4e48703d5393549b95305346c6588da56a38aa85ea622ac4dc999314149c85555b1392ac8d9473d40f27aa9abba3e22e13d52c9284841ec4a89747455a6614a29699a2e2728d966b386382cd210e54951728e2c23d44e4bf46c484564918f63d53356c1394051b27a14559d25033a6655ca3a3a2428784e58b48ccb1211231451232e4b108b2b62544ca0214a48d0f1612753d0a595b36462c1ed5b19691a4a1961ac4ea666b88b90115632c2c2ad8ab1162725b49e89c9ea22d2113948d9912320a27aacaa2055a46c58cb202b18484ed2b645ca694727a84813e2748b15632cd91ca27a589331da928bc83d58b2c680882aa217ec188087a94aad89d15b1ea272809621eaa383d48f2c614cc18848672422b4cb3b51b4dc0ab19c80ace14c2ac9b86711b404cb16717f2429b8b95641214dc2e4771ac56555202c588d9d22b22e44b96123627425d670b3a36808495594dc48c8e8ce5989c8671b26b89090923a1214dced0ed2e46ad6113a2c2424b1a4a46cbf4ad5f)
(k 9 17 0x56441caa89d9474dc4cd2b4b44dc95a7241441c3946aa560d64b5651014cc1b2ba90f12d354565334f412d6945889d9da528d52ca9b87696113b2569b8d9126aaa2228e988953d50743c6b875262a987aa6e564215452f43d4810b12ac1d4cd2144b8b111e1d44489d95328a8084495624ca50ed15624ca3842955204ad0ad2b22f4a289e94a6a85885892e214b94842442453718d4e49892d13108394a2ce48a022c54512b26259c9b880a0e26258a421564ac5889d96651c839b28d82550715928e4f44dca2883a5a4155b1370ae11ea3a622b641c932c442441d4712b10ead8a3a621224845fa6e14624443a7a20e499da28e2aa0ae59a6e35c5546ba0e2aa2f44e9452ea989b21314dc6b95b2c25548393b03ba62a289ba7a99a462622ce55cb317308759c6b0b31dc3b5610b11b27a82aca2ace46ccb28e1661acb393319e2ce1b2598cf57c17298a8e9586c89ea8a2e55515712b2aca991b28e808b389f9451ac9d8b385951c2fc80aaa2764982ad970f267a0e1b22c42c52b2026ba3a2aa47448d3d0ab07a95634e25d1d2e22ae5e89e99e14a156b293a12e82ad617a2ad231655dd8b04ea0a2aa8485653328e968bba426a87a89ea461eab889caee9b87a92d20a8d84149710e04897e2b88712e12e2388091e5582ad2d2624748385cd4b2d69e8f632208391e5ac4762c9f97322c14d1b05f88f11d5b54d1f)))))))
(br 133
(br 132
(br 143
(k 8 16 0x14127a488aba561572ac25c8d8a714621ccb0969566785187692e718989412aaa995a35432c17ca314e46c4189d12f14f494a0853a5a558529aa1055b4969410cd554a895a13a6b99205190e478439961962e233d532563989095135446c9194e19610e418a983f94e594a513f1ac2b48f2ac25c6a9ae5e8a784b843a865ac50d1704b16521d671435dc14a2648708724c55a9e718a49552622c6978aaaca4951b0ad14a27424c911466a8d72fc2388321c6486a93d264539170a72f45dc48ca722e45815cbd13245c8f0594a32f4554d525c21c4f4a735c14a355170a51aa4386a8a52645944c96b14345ce309928cbf0c933c2ca768d50539062b4a50a54944b52312d324ab2e421c4b84b15512e39808eab94328c17c50c7325ce309115a35c4384b94a65821ccb66c17a5186b95214e5292608750c24c51ab635cbf1491530a351d2d2ae918438978979534f5632acc7)
(br 146
(k 8 14 0x2c29d91b08f514bf04f992565430c70bf46c9e8a2ace48ccb055a7a62caa949286958a292325a4ac2f448a866b8b92b2a18345433245e8ad15614a9e8aa8a28529c62aa51a8659c38d5b4ec918a192129259c2f53d28a192aca56ab848cbd04197e528cf15f2ac2accb15f0d748c95852a861562be52a765c9ee1312aca294327a2864c4a289894b1562624e945242549921423249888f33c4c4a58b2a862fa9e86492314a1429ea8a5e8448b4a4210e3a88893a59452ca193b3dc9e9720ad2042e4a713618d2a415ca708b27450c9b06317aa29922225648715f2aa4f4a28a2a6215a4794a1234c47b9565fa9e05f946b3859ca717e4d8ac8a5192a18324a317a0a7284ab17e9585f8bd15714a142a795629e524a19572b458c558ab95a27cc732d2f)
(k 9 17 0x17e0d70d750ca5a7a0d714a38d3d51c1426b89f14a32545025a2e52d7f08709b295470a11526ba7aad8a189e85fabe568c918727d3b04fa865c450ca2a8e28a6ba9e1750ba98e56a7a53c22e9e9263542e49f5552127e30e15a16b5fcaaa420a72945e89951c57c9fa2258c28e909412226ba7a5252d1430bf4452f24615609f2045599a15a719451ae28a698d10a2996678d50549ae0968c65694615a6782749527c5289694e142142a292d2acc903589762c224398a914a12e508be92329c55a8a1466a97a28616b169295451452756715f5542944888b13a2ce519aa28616753d5538c514d71565f859c8313610e5f851d2d28a10626c57cbf55429414a9d947554a70d43b815aaa8b38a74f585043ace968bf1553542fc27d5551420c458438f728c20c9f2bea18b214f2fc50d4525c3dc152b295555c55d5f0c789b3dc18c9719e12e4384394eb382b84ba5e21c28d5f13ea185e95f1a6a38d60a51c44e89915550c548a2a5a28ca104c92e29c58cb595f15f2fcab91628a4f9ae5ca560b0a2e5c855855952204324910ba13d284126398ba244bd0252754509f0da244ad06487929aaa8815d413e5c89104f972204488558812fd650ab1722fca917a2b46512d0cb1462425385699a0e33249355413e48d5531c244ab0cf1232e427cc712612648cab05689318e5385693625c2b4a315664aea2ea4f42b54b2f475045cad12b09129c8b97e558a592d2ea11b45c9daaa156a29921462aca293e1ae594a69750794b418453a8a5e92a08f2f42f45445e992908488c92a451c9098e09113a6497e12353cab0cf06b2f4658ab0ab2fc6344e9928ba0a18e5547185c8c74f445d45056a2e2aa5f81c51714627cb909728a28a3397a418a2a0a1b220c20d652a65585d51718e27c2fc2fc830ee50c658e310553cc914329e29671a8e1452f45593b4ac5729531)))
(br 107
(br 92
(k 8 19 0x63098881594a882a91219a3a93e12527c9d0a913a2145e8752942664d4408914648892325a4c8274530f74644391e0f718c48ca393e13a5289697a5383a4a913a8b80964c93a262528988bd2a4bf0a390e112318a290e4ac9d8754d498917043a8a3dc88a5a26a1b4444754849f04b1024448f0613542324b92d2643dc225212944444844294a2042948d036a423342b9922ae50c9d866a8e4f94e0da19a204889322444d49d1525f9161252a44c82441fc9d2c42c48d09a8c620c992fc2620c64b87f2fca504c88112e274bf14a4584eca524651c4c91e25a25a3689d94a28e1ac41932539a60c617a264a709d1164388f18e22e2626688ba424f84f88b4b41449691734c7309ea4628a0974f521058a6a48519246c293123e04722c51c4193e9684fa2e3547b)
(br 99
(k 8 16 0x9e8f2414909420671043c83c91e33423c4490e5484848913d23ca514d12d2649d8871dc4c42623aa5a27a45c28e96a3221c30e4fa62548968af9529289689e9311e4514894849b09f11926a4f48f85497a1524b92614b27ca395a3584841b52d24c59c932769695727654aea1d4930ae9094516c1369e8ce2ce2664d8c609325c4f8d6274a704297a2644f81e52128429c9b1cc11a5386b1363d84d4989691235d49999a0672a5450988b697a3c94548427c568bd08894729c4da7a15a2648713d10e2864c85487957ca54b4cb13113113a96844a422b6919670a526457c4b517052912908295174c49b0ad94b28652a3e1acbf)
(k 9 17 0x10212b20450d215844c8a2856c35857c7727c38887514d315b54c2744b4a192b29aa293658834c4da8a1364e94a01fc9b51426c9d10e5888311601aa8a328830ad2749f2a42c42c49313a0ba1cc3d8328921b44ca8a15ca70ad04d9025884589b2740d94d4b108f9624b49d24c4c48f92509b12d1a65491e12323e45c8324a4e84e91f2424b4932942c44888b90622c4d826c21c912c41fccd2041265291e25648c9688f1024c83f8a792324c4789b08310219c20c771365293a1a6969231014d448c9d2642b89190e1622869a9252044948d0671a627496931294a95140d32c65a4a94d56112102b92224c3c94a4b4126a89451164e9aa5f82b4a8a4236419a24a4b4498e60ea3346c95125a4d95a082a6a49898a4a4b4b154c5544ed352a42a44c4398e91170e6544969365acb114aa285f8ae3a50524a0da96841a8a1061063b93e0fe27c6b049a3e5149292b25c538548a517e4948b0a71cc4647b11720a1b229496a4a4d93a1520fe2b49b0a924c4b44848b1365f9aa6482620ea669024f89901b4cd11713e4892325a1172448105390226c969522be29c730a892225a5491e58a8a658192458d950c4992d09329c32c24ca108312a4f88b12129c2144684994e1842a25393225a394b11b206312312c831960964584193e13d1d241926548ca1b21061c4a92954504854f28a9282a92651d21222222528910afa8a928a2a2e1255153316d0a1242a2a469e8b59470498a9286a395154c5f90f0ad45d31169112264588e51228c8a19191310a7286a39114845444c53d48c92ac24784991126647c958ad0891265492d354bd)))
(br 102
(br 143
(k 7 12 0x14a4395a2646484396220c4c94622c73083081163264871465f85384c88b887274bf24c15a4199e25a58c14c8731d530c713d2fc4185392d05f98e4993a14e33cb909932c2a60eaa1a5a27a2e55129a17272831c4b10e4e946c5854c8714d58c4b44fd592ae1a22c65293f4f455c96a82196a6b1614d14e2c69eb16a79562620a521c4597e33c638638a732c21cb1843aa653421d4f2ad1b)
(br 149
(k 8 15 0x594529560d62acb115a9e87b8af85c8875656715f50d2d29e0aca5a55a6212a10e88a9a12d57d5509e9591674c4a795619e0a94c4ab4d41d29a9022b24c458ca78b1a629a9722622c44289509f11628c558b12b45aa9a5557d0d64d4870ad3dc45820c811162ac9f04095a4d850c811672aca309a95a5385584f93a54819e408539569a89b32459421d351ee5f85489955427c748a3aaa50421d19159484b293d09f4c42ae9a99e2624d4ab2e56115717222c21c58c32d5729e7b95613e4bc9b0d3a7e27ec797e132294588438a69025589892d33c1065f8cb1dd6704f90634d471430c926a1744d5611acaa84d497956988919322765c54729d45)
(k 9 19 0x17251c5185c90e0811192625c88e2ac27c50c50c9f5fc2b54345c27d5f25e2645588e6388c9ee24245c31c5fd171eea18fe12d2e44e91b1022ac8726c21c21c21d0f31c678be25a5148d8f712d08e4642949891b0c9464c726c55ace10e12621c7484644392f51c9f26c2b84d8a617d4f0a2a5a4f427d312664bc8d8c71dc2624ed2113148c8d8679791314ec918e912d28a5449fa368c855c8b1352fa106a2a3213f61c41a621ca87861d0f4bc51451d0f4b45c423a36a189189e94343c61d2f13d4fd8b1190ad554555010be99e2ca1069a9561562e467a8a276aa85685693a82a621454849a8bea3246c26a558a54c4e90b921e19e4191b50d4f1110d348415a30e63a7a21ea189ea8a2ad2d15546c33c2e2648a54b44b4325452ac5d53b2aa4153115926231cb091b25a2b2192829471814ed454656729c4b45e443c8ba869e8485433a42745c8b094526450cc713f2ad1914125e09950d3d62c45c43c50d170c94fd7f083286514a513f10f0f73254325ec5a622be13d2024394a236464f711924c4b49084da628b82653d2464c50f05484595a24c518961264d992ad88c89d84ea324bc9311925aa18528648a35d43686490220d3110121c09d24d192224c896863921294a2a7a23627a8b823a5e48431c324a914696956b384e853a4602b9924e8b910298891a224bc29443a4214e14a43a360830ad29d3107f3a43dc9eace2022b49a88321cab53cbf027d631311e42d4910ea17f27c7b1022464398e2324b51b11a2aa242a29170afa869e88109b17e20d1b04052146ce905149b45c8da625285389113e0ca8091b0734c4514812c425e48cb1a7a2ea246c593327e5fd312ae2664449a8c5aae48d1909f91107f48c7291b29c485671353dc46c8c93d21d4f2accb)))
(br 92
(br 152
(k 8 15 0x55426a549555d4544679170da21454b4a13e0752d4cf17a45c54b320bf554555756342865a8b10bd2fc369171552a581053aa213e43d3b19e45c9d05551720ca38b192210a594bf11e29c9194f2a4bd07b1172950f0bd27c2f427517324274b109793d1ac1acc9041a8623cf71432c42c497a6a67a8a14e31c4f80ea5194e5e81c6a39469d84f8bd2c443c5899e16255858a2e0572942745a9061524089196532423cbd06d2acbf0ab0a33243251713e51c46d3b19e7ba5a2aa2d41d49f1922ea5883a97a2b424a3089b106528308650f713e528a792313e5e84095a5481a63f88b2f41ec324568c65889a8569925585593628e4785e87527c6d0bd07b19e538294a331c4d8969561551d4c921521)
(br 157
(k 8 15 0x878d323614728c8d851a5aa189687293d1194b4aaace2b6a487b957494242464ad9160a669a9e15728a9291b0529354f50f1611575151950ca7056d2523253ca713e2b6698ee2649086b0ad119324631b428ca2851aa24e85695215a43cb515128a488878ae14311c5554f21c24414d0f34c13d2446b2acbf0a295615c438a293e055ace438972fc25c458ee0aba8a558b0a86554584aa9a6538b08649ca5a43552105f4b4a34ac4649085f84394e25c4f8a355415625d19242554928d612f2426983197e28c5589f053c875544f86a16755ca38d6958aaa920aba4a2c8909251ad79096a7a4444ad212841026785730e1474b48709695116ca709092e28c4398e12e45c3597e30e28c9f50ce3)
(k 9 19 0x4f447c4e92b4d48c852c99820ccf13ea193f1815248f83aa3251c495552d42825aa6aba84d49e952117595255a420428c38cc714e2ac6782a2b28ea438959ee42857ca30ea51c4f88fa5627a87838a6a2569993a0ea10ab295515513e929350549026a8da2921062fd6321e08160450911554a389293e5aa5a021d5f554a1a56464554a196a4d457c2245f94a2be33c55a562f231c9f12b2c4224c949433c504a59474b44b4ab1165451f48429c7184bce32964ccada4a14e9e8508538ab8be5589b0ab21c3255f4ac4d5433944b422e4fa4a07bace2c519147484978215194b42b2b39572469294e27e57c1634949e9068b84d99215545c871252361129089084ea4a6489289299248ace2328797e17a132448a520c5a82948332457d6308343cbf04392120c20d0f33c6381d241ac61064393e09f10f33c8318e3982aa5f8cf20c8f0aa94a3542744299216a878911ca11957c9f1324da860a71561ca50841a862ca74890aaaab8aca7e4bc12143ca195b2c65387710e2ea13e9096355c55d3f65c4fca196b0979592ad572ca7b82f8970c929c0d6559a610e20c3dcab2fc354d38c926c232b29320f710e4184394e67ace1362f5474ac1772aea58aca86928a1a3246c4653f05094e25d2b08725a25e90ace2ae54c9f92d25e59ca193d45c46495a8e71a8a1c612120c2ce959c62428f95650caf852ce308f2ac27c8308325c2a41476848b2d62a491a42444a72f412ec18908e52ac9b0ab34438c958908be23e4b89b11e3dcd513d1c620c47853a4a4aca389a895a4a4847188f25cd309aa5647c25621cc6a422c43254511e928b19114f4106959ee678a292531a2224d420d2512557c9d1255a42d228aa0a4a4f43a5352a449451535155444b503690623654857d5534c3249b0a915a55821d252561021b464aaa17a57d4526a256559162d5212fd4f)))
(br 162
(k 9 17 0x12c23d0f17e196808930cb102558c70ad98e4f88291715321453cca95664824a538e30a72d2959561dc2566989b11e1dcb504294e13d29c8913d13d1ca539250830a748447a86a784193d24a7185389f13d38c4c4539569597a1c623c539621310ab4f4a712d2864f49896715f2b692936236494e331c5a4256256469562425a44497a1dc852ac6487711e43c8084acab2024b8730670ab404c7184588a1843c9b4c4418971560b14042c50f23c1dce92a42a45e9ca2024844b490aaa3a41dd4f0ab0ee9583ba4a2461dd312d4cb1251314ac16423cb51929083f883132485010c91012d4c714111713257c8321e3245889593154423620c5911b4ec98a024e8a0931242262808c912d43c958a092b2027189593111e698aa8c91314043a50f2564d821ce92aca92fca5053c7b8638ee38c17a7ba561c6978a188f1565f8b49d22be58a4a24649463a7a2869a815665a561968d89ea2e8094a4642fc5a8c714a2c62c66592b2ac2fc4bd1b2f4192558a513e06d2fcb10b134c2fc5596a17e5e859cb29924d846d2f31d950ab08f156658594a52d60e25e97e1d25882156315663a7a0cb5c424a8b97e24a648c709197e325050b1534771632ee3dc2aa8dace4fca385dc4dab68b85f92538c5c54354c22c0ba479c61022f48304096a2c4cb13512b324ab12f21e59c8288529ccf4c491)
(k 9 16 0x9327445c8f14e27a4b42fd2522ea1856c49892a865f9aa14325a9e851892a862acbf31c17ea1a3615634c638236a18ae286968b48c940439492a7ad0825d1b27a14e0bf28c538875544f84f91e10a56a4aba88d935264e307712e0ee21c18ca70bf34c4f84392e1a6509c622c2ae71956958538a115a10213a5f89094217e6c84e9a22b4344b518e5584844bd4b15b43cc705698e6c8ab27c4f445d2d29a2ea3a8559962a692890a0a5882143a896aea17eb29255c42b45884a9528b82752510a594a892d2ac26690a0a64855933162638bf1062c44088f0ab2740f2639521632fc5547916228ca894b38c0755548096a8daea0b129c9981e4751566385592b2367b8b1a8e1c61c6a3a7617a51c9da1e0bf31c2fc8328e4f48793345d2d135095a6a444429561562b4b1a4a2828b95509314223d3b04194625428c8f2f4d917d1171922aaa7896a0251c12e6c853992568d354c27a9687717e0a32fc538cb15a3c8a194b2a616aa3936638aa8c913b22e2acad15326c5554f46d2129428e53d4b2ce05697e3251b3dc28ea58559ee1172ac494b169420c9d58c534aa871865a3624a58afa29a4eb1a05f9062ac20ca558c9a8678bf0832f54b66415acc85f93a2153f1530c7275330c931614a5685699e0972acbd0ad236588414b123c2c49d0c6a36414bf16504f97aaa8c48ad362829c61a52968f9872463dca3aa6a8842820c8558c5c53f12529638d8d266548b524531))))))
(br 103
(br 102
(br 89
(k 8 16 0x12b4d44ad2112b47452cafa662b64acafa7647c474a290f09dace9992f05d16a53c9da5647c5c93e0ca548931452042764593a2764789583ca5e4ed6118b57d571dc51412c9d07b23c4709d1221e41e48d049316092a28721222345d0698b956485041a8a2ac931331a68894e29e25e5390113b57c8fa360734f4998a2ab647c5144fa861434749892f1754cc2ad015f451498a368b8a191d098a3a99853cab4bc968514409354c51b1592125ad2b0958964c49682b44b4cc2e81c4ab28a4984993358450d3514f46d193dc4745488e91a11a418a310f2742741c43f90256854a0215a4783888893a2624d51b244c7)
(k 9 17 0x518a285198e5ac6b1160c750c50cd30ab28e34c22d4346c84846c9690e23616c46c7b11628e5c87b9622ad4f15f29e63a321162ad1109345c8f02bd192ac4093b11615e29a4d4ab1024191b062d3129e1462faae2b82bc23906a380d6b389d2bc5190e1062ce698ee9588d89091b2a42ad2b08eaa22624aca9222b3818c8ea6248487a6a0830d6b58ab2b60d62ad3f13f4fc3a87b1162644795651d4f15b28a9d85c9671315152b0ab46d1908c92b20ca993b12b4841ac3c89d2568791b50c4ec4c54711d2762ad3f14513153c1ad4746c4b51109da8e8789e9474bc14750cb928a2ac8d8b5b1695824d3125a2d69595325e28a9d890956b39a65384744f52112b51447b1651c51d332762d69693511b11b4d42d42e48da6aa38a3a8a12125aa3a7a1160d655a7628e2229d92123c28e8c95925a2a45aca9a6a99af215627a9091d0af51c2ad4511d4ec514909514cc4449091e18e96ace05c90628c4b09698e5142d4d31aca98b0a7608f2e44d45894e45845a36a1a0e08756ca594f0830e65582e5190815445442bc20c9d29a5451914e4fc4795618ea181c44095628ca962c5442344195627e1070ee234835ad351351565494354c2a45594b14362c8b08b14e23c3b94710e1563982b48718e29c9346d1f))
(br 122
(br 105
(k 7 16 0x439c6274a14ac3588d09d8ee5985992223c1ac950b329c43c539192642cc5093b2ac29635947087a764bca714741c50cad90e28e20c515071662584eca713e958409072acb5050a56087284e312123c4acaf0a141c38c479072d443cb32f41ac284878a1a562428c91d51c484428284872d44eab228a4b490a6a10e0d611e43a4243c1ad2f204b9)
(br 140
(k 8 14 0x9359ca59050811c65145c85d0e2a88438a889622c2bd050ad2cc38a8a1c6318568e6588a30870992c445a5a04892aa894520a2c4ab2744b44c89517a2b45789d1b40eaa885195a2a24489692a1c65889917a2447909d0259622864091d08145c80aea13b20428ab5962968988b1362634a28274816042c50156413a9894504b4cc558205310994052d24c38c4b4a6a8a585472d415e7184eac223c4094505692a28cab1470a39c6a584c49558422559146161564a3851a763c8870b28d621c296488ba565452d451c478a32b210ea297a7285a85e4b54b421c8b2a22bc568bd0b52542047115925a51ca88c728a1c6514bd16a448ac86115e51c5696206395a809510c715e6a88916d2f42bcb11e521)
(br 70
(k 8 15 0x1471065e8b908f20d4b16229c18ca32b612e29c5185189a88347c878e6b585e9260660dc20cafad624cb3053d432e45088312b23e45c8796610e5384397a1421c620d1f2bc8b0b323e23e0fe5988f9162e449a9e0479461c85d0b92a27688fa6a43897828cc752c53c8b0a34ac5f15b0638b35ed1f1cc5b12115123c50859ca78b65994301ad6725c59a560d6878514b357c284599169d8564588b318e2bd21042a4283824cb32ce8e883a2e0418e619d6b10918e3445f15e0aa2688f47cab071ace15a28c58a860e659871ac21662b48111d22e484ab12523ccb)
(k 9 17 0x344ab18b13f59ce31472c45c828cbd05eace578ab09896738c558812c459cb948427ca391e26232d0f14713a28e5e82ead613a6a8479722040a338cbd24c09d3444b1025582d8ab54d1f04bd772ce8e8359674ac1968e8bea56ab865a8e256838958a29962cd0f13323c28c47841a5610211ea289f15a2c4cb0cb2cc53c2052f0838848d6c58b329e95956af9171fc12120c23d172d45c8a3021cad23c1063592e0c72d49313a16a51a9612e21c5185ca8e38d2b04796a658518b922c0a2abe5a90f1612b4cb17208308f2f45c8960d671831996a58719474ac4948e92121e2e48b1fc25c418909512e41aca312609124c3984989f2564184188f132458a98a59c6242639465e87184e4909c65688f12f2c25199638871818c6b25c18c8f07111e3984f88b32c3f85ace3276276a994658849966a183c86d2425144e88e9ca2862e42b45ca3a4c429d0f0ab32c43d2b18c0fe728d92422752523e3021b2458ad2862ae598f22ac4085992a116404a396228e5ca4205ca42419311622cc65a1e21e1caab9474ac15a3c8912c22551d12b1560ea4b83a9222c44a82e52b2044384e8ad24c1725893922c2c663ab612621c2e483116a9a3e2a8958b924a0a12bc0f2509622e4658c388b50d210ad1628e825c56893106b58ab2a63542c65598e2e51f1c535))))
(br 132
(k 9 14 0x45c8d8d529227247490a0e0c723c9093d0911e49fa3e3942cc2b450a3e0a49415ad1f4bc90a0a25e4ad450978bd32c1dc1fca39421722bd674ac11e5084195a27651820c7f2e44ac9d88f2ad0757cf728a21c2cc4accb4bc4ad4f28e4844ad0712b46d4515e2ac204b30b320a9e88f0af41c41d1b0d506a97a828c91723951f23446d310d50a29a23544ac8f9112ac9892220a4e85599211a5945d4751aa274b909f93111d4f5051aa568e2a88325210652b2928da09a2622e9ca25ea2922242244d512113d0715949109117d051252e438c928929674ad1b46ce524a3545ca3e0b65388f8a30791ec471250e547c8d91e4389688f88fa826a8a3a8a0822ca32a6212d355070b291d1953d05b10e23a3f84692228ce50729474f4284ad244654c4ac8a5a828f91d236485055b414541d1d24208f45d31082a7a5942b423d752969891d2421aa9ca3e1ca242a28d54ad7b1452362ae51d2b0135252850708759c4948388723d5f2a42244c8194a92cc15e3949892d38c9294510223ca105496620e5095628e4c45f46aa562564452d08892b11e968ea0654ac21d470eab28a3a3a494b90b30970992cd670b32845148929e27a51c9892520c2850709092553c8f2f4d3)
(br 92
(k 9 16 0x873b450559494286aca6a0d68e89e8889850b327447d594d44446c406550d652648883895ad2a3a3546144c5652155109290e4c450d3508723a10e8891f56446c51d2b24a47d2f1592622628e9ee5a83452526a4ac50c471252848d86988d8a121c55a5e1a25988f16715f49492a324749a8a3a56a58a3a6228e544474e34bc47492a7a27a28e9592514145c9890f21451c265350d14743b53124a5a8d61594aca390711e2cc2868ca2e4bc4951b0a88d62cd1d14714345d313dc2564655916312b20420519244274c928e2369a82cc9d43c6c51d1250e25d5312c54508b0c62b4d11a24393a116408369622cc2c5314641023dc344871474c488a325a81ac3dcb346431abe10ea881ac3988f1668c87b9161474648d91d18d4310a116282494568d61667b842a620a58da2b44655f1ac87835a5e4c47b902548b58368578d6286438f74ac29c2c92b0d614e5094326222245a8e1422647b8a720c25e538994744c48891e69a5a14726a508ab0ea0ab1fca893d5449293123e50c972142ac9e9431424683a8449a60ea3188791a5381a44392e2345595a27c50c354971794d434ca703592b59c38c2b48314ea184f8a188ea78c61594d4a113547c6d09f08720c2acad23c20c1d49f15629c14e6990e2864649a8a11024b83a91d28644835821c8351c8f2d427c4284fa5a0ab28a27c4b5ac4941252244b4ad5909d93e214439021a6878a390f4d451c1c5354744f4ad2a521)
(br 87
(k 9 16 0x4ac559532362c212b25ab3a8e4448d89091b0a70be8caf249459d3f38c0a12f671828d1911d4b13524a11259d192a646cab41c59c2ce6aabe45c8d96625612c5590708301c48312c9d93a20e55a32097a6a8882ad7d12d355190e30c954c6aa422c8698a6a328d835448a3213a959112421da46495a36598c489e92b097106106699c654c55a4241425a355811015b482836a4a24a5a8829228d838d212b23028392d1224ad35091444a153c22c3d8911aa20e5585b4b2935244928719ca2a2908e226a4844149a9221754849a9051aa244a88e513ab691a12b3544b51b11b51d191972325ec5a438d2112d46c7289d1aab688c8909052ca3946aada348c0a6627a5347293926a354910b9a722ce958c928e274a9ab254a3e1531112325a8a6aa247c9693a0d324c2d4958cb25c2d4929512451b1190930eeb382c4e516a4849709734c25d3509aa4226a4ed1b11b4fc2451929c34c82849a6a44412d2d48312222c53a32a39c627a4d4152428b5122254cb0971eea78d10a10e27187b8750e21ee41a5655a621264ac4c4244a932c83824d3b13b262a3af24e49094f1c42d4588951329a82c5310772d4d311a7189e8afa7610a1c65a8951962a531256b082b85a9ee29c8b966049a96a38908e527238896a762356709896738c46ca7106a9838d1b2a620c6584ed2d236484a9af241c38d67166398688e312b0498d6b394f2544189884fd311c44fc988d625e5456722e658b38b38d64ad072ac4d45cc244728e2234e30a6a8e8c8a947d1d)
(br 152
(k 8 16 0x8c88fa0a0ab4648eafa23a2b48c9c61622f55304750514e718ab21454d3504bd8d62d1b0a18d345cb98429894f4a588b88d9662a265a5e1ee29d2b12b2c651c9a92f0b12742c55143c5ac2544fc598a7174832668c897a4aa289a89284f4ab4d45508f2a42369aaa2126286236a8a9a1c4888a1a4a4e85596524a4285595163452c8b8a926aa29b229a3124945d0e231645ca8856a32558c58ae3125349291911922e558a291d53d990929172aca391e25647c8c91115a1c49d08322e29c8eaa62c51720a22e2e84cd176c44292f25629a544c49190cb50c38a3a0a5b1254a3e22e568a1a4a25e4651138c52ca798131a51447cc6a5e4651b39438c478c70831168b87ba3652c8789e8a296629c254b108328e29c8d8478ee4acb50b52acd30b50538ba2b82e8c92542542e8ad4149988da3a548414568954748f91b54539)
(k 9 17 0xe304ba8ab383dd2f25c658834fc52d1711741cab05991725e55aae04b99641cab57c24c458e350c25d1b14b1622cc16c52c6b0a313e34c59896718719161672926589aa3227e8f8928e32321b9072aca98af89c95150c80849a0e8daee29661c55883a366386584ba3620c49825966112152166a190752c8d98e54c126a58568a59663887b1512344acd310671820ce322c59c4bc9f9960a762c4bd671669e84693547c34ce301ad6725c62cf723e29d2b2ad6302582b4971963189310631d4310719255897820ccb50c8daf21a231c20cbd16a2c820a268d12ac29ce30f22864ac978d11da4d5450792366396606731c9f85988d38c4fd530c71e51f53c0c9126b3a8a28a5994318e286a986988d15106b50c59a3271a7615a0ea2224d4650b3234ab18b2a63683398e065544369c620a1d44a882aa2166be89793b38d8d06d1668d85e8ad2141ac464c92860d60d64a8538ab11cb10e324a4f48c8d12cc2ccbd5141628d96a3986589d92b12b236c5812c8d86362ccb1aca985a865a3614eb385a91b41ca9af216208e8d86991b29c29c499672363588d8a741c1965a865aee4188d93b106a9a8625e1a68384aace12d50c50c8953c11b0f2a1a42214b4890a6a5444892d2b4234588d329c28e8392525627a9794f12f2b225ea88238a351d432f4e302c4970ad25a106344bd28ce314e2d454a3e020d4b2b45aa862968f8a931c87)))))))
(br 85
(br 175
(br 123
(k 8 14 0xb906b3347493612127a4dc4191a1fc9bace4645911b26c4d492891a8a15e9b89b29e4ece9059d3d27e8b9190e94dc27274a46c58b085dd1751427a45d4562c514c5a6e26e8d88d9374ec23266a6a3597e23246c136a593d18d53d1d1252ce4dd8b054a3a9d89d8648bf0bf1928e8b226c4ec6b06b24a8488e89aa364b4cd5e412d48c21d1b334a789b1212e448d3b3a42e4649428388c89992d2ce2329a99a29625e2c93f0735840e6b393f1ac15eb394f46d1d0668e613f14a3994f4744da8a0cd4dc9f92f24a45c8d88c8a5514e9054a4a4b490a1223209635a7a53c96a3a27e9281fd194dc90835874a9e4dd2f0711d252b1608b8cea285290e2364d49295e509960914f49b8e520209159c26a4891911a2363f9962fe6983991b2465fa3a0b5a5e17d4cca52c246c5fa3a4848ca9e0bf2949b0911512328e8d32e42669e94913d45c8c93525a4dc4d51b0b1a6e4652313707f4649f334b3)
(br 153
(k 8 15 0x13923aa78a793d1cc47453d2122ebf84ba760b153d190b0aae9596623c484639791421a231c27a8e91953cb311d4ac23d1726c2c28e89d09292e464514639d2a784b4c70810c75651922218e8e96623a4188c90123c2bc9d84da32222958344b31da0b326c959b20d6364834746709d25a8bace0675cc2bc4889b19d1d17d53c2947aa8a09b45c8f11d1fd6710128a2b95708c9ea1d25786c8d14749703394a4b44b4f50a11d24d98e6587292b25a3a432c66896966196334e953c4e4929195143a4394b29452c4b913d25a15e4b5211594649188ca5612159ccb3d537)
(br 63
(k 8 14 0x88895a3a464244f527248459c359373344ac8b9528ea8a3d448cb59ca16666b2e1ea334630ad3453d072972508394cd13d3d48f02b5071192225991733484845ccd222494a289594a1111ad092fc19a9e90914a4d93a23a23abc84bd1d26a4848b9233d44d4a28a6a1259448cf54dc59c65d8b1429584444ea4a19642884a8a10a514215593344753508eab24848b9ea1964ac2c666a6e918488a795a19c4192b2953d36420e458b38a54bca788b9451925653726a1514bd1112115941c7aa5626e1ea95a320b394a4bc2953751495a360ac99697911085324528b30d312e2a2b38a54ac9aa3a80892841d230a545c2e51b12153c3988751453c2e5452444dc8d9212564d86584ba5641c4f57905ca4a45c65d2b59c52a3a1174dc4dd2123a2a24852b0a111e29e59883895ace4dc9088f1ac4e4a790e8d82cca111e919ea11114547451923242c584f53923c4dd79424ed)
(k 9 15 0x16641c958474a88712cc2cc9b8bf5e4d90af3a44948f07a9093648e9122f25442e4e909119a3d4b32c4324a28489ea24651474a7253c5147aa361ea9585089589c97ec5a1220e2fd1d3b44dc52c3a51b53c29e52a8a28a8b88b9ea12f2cd1d11123a95a021660b92cd3719641c5088f12f14f47490888a7e1968da0223a23a8091227a2228093a26a28448c9b966166c588d91e6c8728a8a8a1664f44e48f4842846d16a17e23c9b0ce21c5f88f59c23ca11372ccd904d9b227a6587497e23a83847aa24483a4bf13d11c08e4da6e27a335071664e846d4512111b31c4850705aa5a31d113342429b9073d40e69b94f13626e9fa320872fc3244716626d1d40411e9b8c710e13631c4e48f41c11e3a52323a26cbf0630ce2bc4dc9f8e6658b33b44360c17e2024f47aace2aeb9a5e125196b3821d6762c32d574fc23a5453f0c5a7e808c5a7a838909511093b44e4c088f444485010f509fa024f4cd46458c2e5451ea1b284a369b87a88e9351253d57914924a1ea9b9625ad1727e4ec2c49793b59c1b2928f54dc4449d13727e9aa7a0cd2c44f4bca3a8384893d22e27a4e85f85fa3a45cd909127a83aca19a2222456516a2d617e88888a0e136254c94749a8c582c29d896b390726a29a4d4bea6e7aa0220e18b4fc4fd674744743d457ace2e441cc72fe23c59cb34ec41c2e56713f525171250c19ea4789c88f5649d93f4dced6ac4449a92b14526a1454f51924a1224f4f52722223344954525a27a9c8a916a8e85e53522e445652c44f44f44f48e896ac8812242567a826a97a7a4fc8d865a4a0c925d2b4742344d8c5a56849b216a14b494959ea4444dc9c92b46c3d4af13714b46d091170a92fc27ec5a0e16732d1b16655c59d2b474ed65c6b))))
(br 151
(br 105
(k 8 12 0x48a6e4acac966b18b34dc65c9ba560ea26e48996222b392d29c448538b3b2e34429c8e93153c4c4cb0d14dc4894532c61cb3a5623aa784888e8e614e6696619a9ba7a2222424455126cb10a724c13d4745453107f2d4a72ee14e90890ace2724ad370cb45ce30a1090a4a7194f10924295891a6e2427480a7474812c6244b907f07f29cb51ab27a65a6207f0ce5285cd5913d53d6b0a7ad6258a7aee14f2940fe52a964d89889e96b4744acb994a052a3a33a9e4dd632ccf7)
(br 154
(k 9 17 0x6b08faee5982f94e2e6658bf1c61ee958b919aa08c71ee1228297d0c74b4b9a9e13d0b919aa8a9e29e25666888a623d43d52515146c12b4c54f1c68eb2e1b85853d2f21ee0ed4f0b938d6306b1733a45090e0ea2c435865a3e1ee718bf07b4dcaf1730d913a484969ea1ea398870e307f2fc394a72e43648f8ad15213a389333340da5689899a29e548b923e21d1d0668b947c358bf03b29c2449e9611ea658a79514ac1fce30c75cd6b0b917e12e244468a132caf08714f11d32caf0e523a5c94509ca3e32cbc9ea4c41ca4745452b1fc4988723e66b2e2681961d81ccbf13353d7329c3585c9c6262405370b1aa22c69e8989ee958c61962e614e65a620cb29ce90cb4dc2027489ea625f8538659ee4052b0af0cb31ca111123a7183893706592a7189b8670a921cbf09517c4b44895a18e508a994e2425ca3e0e631c4744f4c72563954f0994dc1fcf707f29e2e4a72cca51831c629c6688093127a2bc7188732d3f)
(br 168
(k 9 17 0x11d035a3a4849b89eab227a88ace11d4f40f6a78ae12e809370a72944f4399013dcb305f0810ea19c591111a223a5f8d614f2ccf74ac5b42e4a5042a3a8289e87185fb168e8a4aee14ab6819d1d4159708eaea35450452d7523a4dcf50ad23a19d055ed1f13d20a748908908a54dc9e846d4529a4149ea6211b3dc53a562428485647ba5638c4c49594e2eaa78689662d23256747427aba8a51aa8893619a3942e44c8892ce27a8291f47413682810a5691f20448c891328eaea3543244c57d17eab864a96202b3a3a1928f88f8e323626c930f517517d2151d0bf1664c4e51aa5155906b4244245c89597527a3946aa9e52c4ad5748c1ca2cc42a3a88b2e08514f27a4c4e50e68e82145ca3a2fa98a8a24247c2cc8fa3a66859d3d19a2ae0ce53a62828ab82cd2b3dc8fa12b58568c90a72e42041951f2fc2e43dc650ce15cb30bf1022e4648be1d22fc890b326ca509e9222e42eabe86ca0a8e8ba91d11f4f49ba122faa288e9094ac3644d8a29228d88493127423a5654f08e32c9b84ca56669a23f8ba92304b94a8885f8bc84b9661b255d311c6ba85d4719531725285299a2ea42a3e2ea14a43ace8e8474474f71c64044751f5d49511f26e9688892135425617e9e84b96659d1d26e1ee9889b88ea5624698a3627a1b28ea121232fa9593720290a8a15727a2fc5989eace8e8a7a46342324bea6e1ee4dd2117115a17e2d67195347447484aea2a66485e8cd1b2b6a3e82815d6b13734417e8f88f9c65282fd6712e38c9312b0d9474813d471)
(k 9 17 0x598e33dc2852b08da8a2367a9170a547488a022124444247a835a3a6c9230912724ad45109274404cd4f436456484941109524295395ac4e88099a14a90a3e149053a6271af21c69b92b11125a27eac8b39263168ba7a1962e4668933dc484498c92222c6262a594a54ca7a0214f3dc9b8a713a22e2b27a91d4044042bc7ba3a44484b2e18e0c74746713a42432cf73642226c89d2120b9a2eac91d222cba7a1251924449c9495d4578ac8aca122564e51114e9e88eb06222bc859a026889e84ea021334f5111ee1ee4cd2116726229e7b8a794e8e94abd9360c90f5475791390659c62cca79ca2949592314f4753d09b07b0fe2842446b32c2849892b29e484e30b92ccf70bf09331c6688e94a3250111d13d296272969ea5a44c4b4a0a23a40413d1fca54e4a9aea53414a8e95312292a3e2423344da3a7b8b319292a9e242808a78be1ac1ee4dae632e40448d3d4ac48d3713d1ca23a27a989ee424cb05ad172469e9012fc2a6b58b59392a68e92547c26c32cf71d21d22f85c8cb47c2747b84ccc719cb31011312029e97e52af627a26e53cf708b9234f49b8659ee4ad9712138c3250123e23a11d4f4d90cb4042ccf70af13d3d4e302f9ea1ea5789ea0a2e45a8d547c4044b89d94f3dd2b5ac60c32cf71832fc4f4e34fc4b45053924215347d011d21011c6a2a6227258c33855d1f4ac729014f43dc2fd1f474a55b4a9))))
(br 139
(br 140
(k 8 15 0x514989364f441855ce528a5f86896615923a999452c63244b565133222325372c41ca5f899a0e4983d55723a2ca4ec64a8a4b462d6313b2c69b84758b4fc4ec32448a622b27a848a3a999c609eab2668f523a192b3963083a6659d4b2422ce41d3b08899a3d4564c94dc5642753326e44449966808a29671acb19721612e53116623c4383953132c32c9b1312bc10a24443ab2246b996316359ccd09ea9611e9892125a11d5acb19314fc9197e7b85d53f27a2e42b2438b94b4908a68914c44b4a69372827a82b25253f26223a9e94b2820fe4fd4d62c535373351f)
(k 9 19 0x9b97e32c808a490726e9d8e3282c68a092123a4dc9ca3e2824748093b1094e4a29ee084a425684fc6b0a547c47d091668e89d09d40416652a72246a288099a9e8244989213b44e44e9092422ca71a6e4fc2c6989ee13f4c50114d16725a4845c53709361d4b2fe4fc514968e3242a9a7a0d64f420eba87a95e3953308e9734f5012c620ea9813a76a96928564b3996514a9a6228a2964f59713d50428a989c626626698aa62ca4f54d4dc196b385f9314f49096324a7baf64d82966593921255c9d91d4f465cb293d4dc2fc58d371b23dd2510117e1ea65d374c414b0b15153332c9285faae4ec3953759c10152d972660d64053d41c4848087285f8be2cab18659364f459d3b17254d310b90f74c49da4a26259ca6a6e718a58a5a7255ca087a857a3a27284a7a23ab1a3e1b203593b28a5fa7e4e4a695327671871a6eb287b8baa8255ca2b1a988909da3d44c49da021da59c71a0e1211c4589312c2262488b291d131294a28d54e44e49b91d2763383f85289538c12c6513a246588933941264fd1d1212944fd314053d13929654c3549ca5a272a089c91d4f43249ca6e0d54e48091e0d952c3654d18b55cb4866aa62c65c8d54fd1f5b42e42fd311da08f4c4658b30911727189b131584f709295738cf520224a838728c585e8bf54c4b062d1d12d5729623a5c4809da0969d8478e31d24c45996719a498b9a469e84b53f2ae1eaa692113f4949884c51d4f424498a728fb125489d8ed1650b34f432e6683f93680a6e10152cf71671674ec172b3a622625149d9214dc2a6988809654dd631974fce305893f4f44248e9313b459d011673dccb09c9091092453d1454044051d41cd3))
(br 145
(br 143
(k 8 14 0x7aa724749e8cd07b99a53c10ebb96b1fd8b0a51571c5530abaa64683fb2a17e17e6c853c7f1261c4cd5d51d1310872a68e93d26e828b58b5a6696aa20b8a5a5044b56d3244fc53d3126e4f56315918e4dc848871373d4aba722962c62bc43a7225aa093127a9584e4a59ee41cbb820c874fc52cc729e55c2da4190754d1d2a410ec08106a9aee17b2e48713131c9b8cb58c2a25ed5318e18e998a997729eab8a9ac62ae9f829463af632c874745acb19574ac9ca6a2a20b599a11ebab167b8a715141c6389a883a3a5a9370d555d19)
(k 9 19 0x59412b3b421d5115d970cb60c4993355c2348c92b0d91191311fd5155c998aba761a636499b165384393d26623a484969452c64ac4753528a1668e89ea624cc7f256a88b94f4908b50ca4f43a9626689e9111729985c93e21d19090a7a0e923ab889eac6a892b2341d24c49e921544d329c4744b53331c26a4389e9315442142e5350bf234a70b317e548b698e11a2d443997166699da16618e2cd352a255c4acac95111a539b2a785c4998ab88cae2bc8968b959414e8c853a6221d5116d2322924c5516344c4d91caa783b4e94fd770cd1224e460ca293d276b68cbae22b89a93e2b24e42e498aa253857aee5884885c93d152588e55e429c0ae9e91e3a489055c5760c538bb8958ae29cbf27415123c9c96227498aca2121ea2fd8314508f196489d22729e8478958ad29457a4227a234234bf0b134c9a85f972539da18327a1325fac64ac444988cd07f2cd5111a166549b20b0a6229e9e94554427453957465334dc3a42fc2b48f1d27681ca669d21ca479394cc13a32d3514e1a6588a92843344eca78933949c91d14b4ad3d41c2e46684c5532fc0cd2fce91429f88f05385c9060fe14527d970611311425c94e3993b152354584988a48b32c6a297e10643a5623d5702bae655c2ae53a762764f81b8731390d3424668c5a6253ac617e2c65c813ea4ac6669091512ae58ca52cc4c4af18b23d371450b912c2e4730b95dc2e49c9220a32fc5c8a94ec23caf0699420bd4e48f42455d1d08f18d23a4ad5112b584cd41cf7))
(br 157
(k 9 18 0x7195a4dcbf9014842fc5994f46c25a5151b266838838989c612e59a3a11138d2b080a4241c2cd371d2524838d6242a78a796638c9e890a6eb6880a662da485110359b24e438ce514f5451d07b859aa22ce53a424752b24a4684b5012620d67b838d390f73944f96241c5981acf75ec4c4599c636499ab23b438cc949453c9b8c94845a42fc2fc7bacec48b347459c8d859d1b2624dc968d60d69088d96619271ada0f70e353c9ba4241c8ea565484687a8d613723a639571213544dccd2cc24a21cc9172718538b30c71ac7b818c6b0e90a54c4f714e9b87b8b310e4c4e32fc4dd2b125125169474592360e52fc648cd151474508d64ac0d68d9d283a6a20e5dc19a839451ac274539660bf4dc4dcb32ce28a83899aca4acb106aa9e55c3948ea8a13a1222b4a74dd3d08890e0932bc28a3599a15e99a0e0d69b94f0cd27e18c4d4334c911ca70335071ac9b91e4ac59a0217e2ca4b44f9510b196612e72aae26e988b3a7e5c85ca0e23a43821cbd1572fcf509708911e345071774dcaf38d190a70ed2cc29d7f1ee0329da14e8093d2cc7ba6e1ee0812ccb3a6e9584c427d211429b88708e9721729883d9661665a525142a78908f723c48421d2b14a4456712d2564653f38cd3)
(br 169
(k 9 16 0x5ed4f2ae2ee2ee53ace26c484494a7a6a514668a92a24450705cd3d05f94e3dcaba628e84c51d18b3dc9990753c34d2d11d4242fc545074453f1391ca3641ee9a839aa234c5789b48435423c69a4a84823c5724a968136b68809a6d385396d15c26d5116313138d35444364a89011c624a99909053a4296aee9b811e588515392824750141c34c08392669936808d912d5b54f0bf0a953c839353dd1b084a7a47480856a423342ee17c20c732b45dd1d13d1a24382e4ad13d0a25645dc934748d13d13d1fc4dd3158c2625fa0210113f4755910717710e9f92623a4188091e2ee5fa3a0969e9410bf404b18aba6219a96ad627a214908d51a247447466a0e10a5c89097a528e22ca1128284cc82a3a594710854b4c95444b458c929222425ec929921725ec9892d4743d466a0229a19a9f85dcc90cd1ea80a5a4f5892a414f69c8397714e418484c938cb982bc3654f19a648b1afe17220cb995a0bf3d50115115710eb4a3a2689884745716321c5399a19a2d4b49721c657a7e09899231d890cd2b45fd210c92a283901107474a54d51f)
(br 143
(k 9 15 0x848f54e43d52b27a2123d466a9a12282831d39474334849574fc2da9c9211aa1ea9e82d2c5a3aba83d5710af4ac9c9015044f44f51d266334b1a0a1ea17a848cd534244848a7a9650442499a0a0574145298b4c415aa0848a3a5c8a699a3f82544ba3a41c9694a14127a48a0a17a7a9c646c25a7b84b44f5053dd1d28223a1928292e2665050762c2447a8b92126a8e2a8890884a720be4ad2d0bb90717d4d17716d2ee2f8b95042b24fc3254b15cbb95e13d56496ac618913924495898992ac97b05dcaf19ab68b927aa0a9e19a50464a0a2c629e4fcb687f62cbb8af14f69d1d2a453c2a46a97255c53c5785a9774742e5311ea718cd0a7b1e638a89492c68d84e495a9e4741ccb90c733457b4e9a89a8f714e172a782e483b163555915119a53d1d0974c412ec79a70ce7a85c9572c64fc5451d08e972a78cd5dc2145449508e84bb16a8a0a4d4544b9053aa24d4f516a2360fe7b93514e6692210113f4745648ea6658d772bd19)
(k 9 18 0x2ae202262aba3a2ee9a8474f718b07b96663d671cc2f8af2fe05c8c9196ac8bf99a296584ac838aa255c53a3a7baee8c83d49ea4219a28abb81caacace5ca328389889e857af22a4a7853c538af4f469d0759c69c4f54f4d432c7193514e9884c4a727a27a7b85789e8d6839a68e82d22d4e3167514c5a3a15128a488b50af4cc29d574c427a4cd6726223c27a7b97e266244b12e43061ac62d3341c498bf18b55c0934cd7d29c196998474a74044cc4f9513dc474c49314f545335194fc5642827ba9e4f42b2a08f541cab81fccd5345a42fa62ca753c0feab9ee5fd512cc55d0705faa29f8ab8d398734d31099a5a5f56747429a4e42bd413dc2628e8f72724cd571674fc8395223a0b3474a09ee1ee4b93f09e8a13dca0a0e84825a598325071ac41ce95444f430abe9515b55709713f19a5396734d110b1a624cc19abe94f47483a6a13314eb38a68c5aa226262d3355c808404a753c2fc5c82cd4516717e29ccd1cc0a2ace2fd8b0fc9fa3a0669ca1665caae5fd6329e31e22caf13e7ba329589589f857a56b388e92b145256a69410a8a6a9f88e935282bba0e0932cc4b8c720e12125aa894e2eeb984652d2727b8748699192a25383a5413dd2b53d1b))))))))
(br 79
(br 139
(br 105
(k 7 12 0x1ae1cc26c6b8cb166808589022b2196589ae2f45aa8e16607b2c49b1fc2cc2382b99676a6e2026a8599012742cc2d4588d526cf713108e931244bd04dcbd294a104397a5484dd631311554749b87726c9d96a2862122953b2cce3)
(br 140
(k 8 13 0x2bc31c8392606b242498cd35c658414a293a59824ccd14532c649110cb20426cb90b3274b10b48bfa8a13666a6e21c3d4d723c4c4b92c4534b2a862862c44593aa384184e8b92cc16c9b3dc1522444da621211eec59720c74c4b5065a6258843825cb926e358a39654ec4982c49726e458565371264da8616231c5e87310621c2a5452764785e9667184cd450c73d45243944e88b514515412da5345153f33426e66a761ea51521058a8a2cc7193b47501)
(br 84
(k 8 17 0x2660499362e5331ee365311210c70cd4c4b08b135c35cc94043dc6ba4a2021ea4c49298e658aa92d0f558432c3249b2761a4325091ea2d412cc70912f420c7b8b125e528909729889f97b2b61929da4a718928aca5a4e4584d912627490892962242276969c6242808a693b28a99a0e24217b1ac10ced0ed11238c588c64d8515213b48088920a3349b2964ec4b025a023b45b08f1364048b09b2f63d84d8af96227e6c9961da1622249b196196414d90aaa0a4849784d9621b2509c6b6a6e10e0f521c6b09313352cd71074ec2ca51d3b38c20c24c5696152c9d8e30b91c6324668d62584947f20212f4dc649c607918c6b090972448f70632c42662ca1a98e4993609b9c620cbd0e314a6488f27626c23cb109b11e6685c8cd35c8b0a396256c2b86b1771370964d9c61ae12cd932d43)
(k 9 17 0x1129082e5093b43b49ba8e26e4e8839373647b8598ad4045641ae9b8b5172192719622624bd0102e42b4cb4dc419c61aa25e63a023a8588e322431c719261371724bd0911d2d44dd2112128a58d313b4334f726c0cb2cc2e5073b43d49b9b219a7b8514b319680892939092a966b87b0d74dc4dc3d9663f89b89b9723a44790716a08f4dc92897aaa3a4c71452cc2b4cb08f0534d74dd47266242ad8a3a0e494b107aa424fca493728a12f4dd410b54e431d1d404354f726d5f0af13718e31cb50d52bc5c9da22428a989623dc9b0870ba96a2e44cc9b99a4d8d603596a3345c89b9623dc9b0e64ec8f09991128e588d913a6b88084484cd071450f6ad9da4d8d90b92747b90613331c4692606495a31c588b526c9d9c613107916256c6690919940537072a6e998bf9ee4d84049b09b4e44853341c17a4183c9626b89307b38c7f5ec20c26c8f1450d72762c6768cb136928929212769b84dcd917226c61ced21e98ab613724aad9622b60969b9c60324e317298ac65a40b938d551753d45d531058a0a9d866a9a9089886c8b14145aa722d61626593b4754711d0ad3346a86696a2d26384e4484e32b4cb121196334729628082e4630830fe35c718cb4c419a1ae5e91616265a6e2821ae4753905ea72514728b118e1ca5c9094c47106c8e231c5a8b90b132d250b90cd2c41ee9896a42416265a722729289326d6506a85a8c60c66689305a9311e4c726c2e45a8a597a242718960b62e4b589ba965982cd4b13617a52c63926274d70b90909723d4bd17531c0f2639361262cccd1ac5ac14a2f4851223344b1ae2c4cb4cd43))))
(br 145
(k 9 21 0xbd0d512b2e4668bd18e41849429e9892692881262316499ee51c494d91452c54b2566b83dcb915e03e438bd20caa84991e62d4b0f70ae95a0e0f74ac11e3dc6c906106638b127662d071ae3183b43a4b89ee4188f1ae3993708f1ee19a1ee5ea6e1922c4544335352e4544bd0cd4643342f4b92a4a70b105491e5e8af0cd1d25c85c9aa3650722c0448d532424cc71622b62c47b97213a419ae2724ad8b07f12b224ad88f2669b8961dc2aa20c2388f09d13b2e4d712616a6c8961725e89998e8394617a2ae13a1ccd726e9985e8cd3dc35c7b9263b420c389b2598a887711656c35d4703b896256599ee29cd315717213331ca38f723c46459828e8c9722c631c439471fd5b29c53ca295f11907357cf713524a6c8464c71a6a39ae16a17253877056d8535c9d88f14e588ed26617b2be3f88c83b9a6334f71192a29993b2cd370c70c72a4578bd05c9521cc438bd2a2478648d518e2c579076972334e90bd1b2508514b135d071ec1514cc668ed1ee4785384c5332cc2ae7b88911e29c56d331112c45499a9b84dcbd0a88ed4dcb334c091544cd1b211211e498a708f3b46c97a1ea11e5e9621dd450a90a7514c906696613719a2455135c18322cbd93b51c33445891544a7059a322b2518668550552441c4458b339496aa2232419ee2127697220e4dca387699217a7b8909726a81daa593b41c2a48f26e51c19a4193b29cc716c1fc424a915e08d514650d90a957c3650510e4084391e0ca1571514e454a0a0ae9a92508f515370a928a409112c41526b909262294234a70d92244b5332326389683a53718e339453b4cb)
(br 157
(k 9 18 0x1ae41c808f716a4649a9621192c5470409626482c4cd274324929b22d43644797a24235c5e9ee9b8669011aa1ea9996608c8f526aa89251ee9b93314e5c85c82326691e14746492a0e20a2c4484cd088a8e6488d29c2e4649511193355b0669624e823cbd0c92b4669b20ad324578b140450c9a85c8ad494f74dc8b09091108cb06a8858a8e16222ca74dc484f734c2129b907083a664e88394324c5398e09341c5995f0cd06a9265995f0f6a795b1121694dc9090f03592641d331a6a3890937262146958b51352cc1669aa22494d913305c9354cc5a89a8a7335192121666c9252743546b89096a3d426e8c847a22484b69652aa6691d4042aa8e89aa6e4ac35c9aa4a23a699eeb08a1825d430b128629c59a3223a31d0714343c9311914957d5b1612329b8979374ac0893dc8397a334284b1143121544a397224a2f48c91e0c91722f492a6e1728794e4583dc8c96216a2b659a0226ea39a6a2811cc70c70b946451cbd222424554af4dcd788e850cad2a28482a89a9492aa9b9726485448c9724844c51d11926a6385ca120c941c5c90e2aa57a960bda6e5485c848a628c85491925c4944dd192421212e51d4d41228e909137294244b534c7b04dc7b94b146224b93541314dd5115250c41c9ba322a22329b88e10e51c9b91104710e9088c93152d872f450c2e4464911212b53705c8c64c54b0a9284c91370e2234478a92326384642c51125e10290a6e22443844a8e3dcd312ce3)
(br 163
(br 136
(k 7 12 0x6686b97231c585335b4e90cd5642c5214dc6a8c757c2e45386b96231c8708f172136638d51a65a84b4e316a354648cd09b2aa63ae208f33426cb521235cb086984a93a578b18c938c63a9a0d34748493109335c2aa989091ae9b8af91931c424b90e3354bd)
(br 135
(k 7 13 0x28641c23c9b9072942d47285899214a638bd13718e488a34c450c8390e329364788f4dcbd1025844e8d31aa19611a5384390612229c9b31c7284d96a7a828cb504da6e23cad03a8894b44b4a706b262b198e28a14d4dd3128626e479620964e99a25a1624d4a496141ca193726614e8c92f0539165444da424c4b9)
(k 9 21 0xc713309b4dc8f14d08314e4e8a792d23c958196478544b126cb1b3a1acb0a6e10123cc7334334af0f525a5c858c58d053027a8a6882a66ac8588cd53c5649a972a186689d162748809611aa25aa18bd9632d22caa59450e94b42c422d015353710150426a748a29ee414a5a7e1695144e8a74ac1965882654533416265b0624c28a499ee28d3335c13a5487a899a0a568335052c435c478e31225e85e8cd2d420a4e95e106a68b94c413632c4198e29e19950d5f23c6985e858a0a31a2a2be943272afa6e12631c5a9aa15f0c63343255908f18e9893620a0ea1b4cd0458569962a9eaa786587a9aa1ea7195e1552fa415371371967a89b9010ea638d5063a6ea29ae18e11e2d463a6e1d42f29ba0a354554bd2943346314a30e2d86590634c49833484a6e3d85e8668d245a9e19a0c6638319620c6648b5099a62514848f618e499360ea15c34c659c64c44995e031a6e5849984dd3360ca199624c60c84a9656cd707c11e2f5450bd0ad0ed2f4cb19a9b85890215e3d4e30a897a294d509b0cd1ea4c5331da38c8498e2861622f53718e82896bf8638414691372954f2b216223c5e85085e95217a589c61c66a8ad83c996639ea18e0ea9b99a0a19927185e8c729d095a420e4388f26e2c25dccd0cd1771126485498e2725890935c4d4af28c354638a512b2f4142718aa9aa57853cbd07197a438aa85497a65856936196579ea15e6691a0ea116538aa84594e4388c8d390e7182d63a97d50c2a4f528a28a8c9512f45155f0a18da589729082c48c9ae4ac2d429c658cd0d32d5610d72c4810968a89166b86b90626caa82f56150c989720d729680826d4f0f535d5529225a8c8a78a725a9885356b10157c4da86638a18a6ad6364638a197a34c11c164a186b5cc2425692e34c50cbd2626582f5550b950d2b038a624d44689b2024654b38d1d)))
(br 151
(k 8 17 0xa18d6262474359c6b5819cb32029b825849a9e3dc15753c31d210c72e4888967182e44b19a0d618caf0e328c2ccd34dc0f7334b30b938c7703344b1aa598b606b4dc7b52c1dc438af0b919a354b319b29c61c4853738c544718599ee29cd34ac2940e32e5212226a9010792c451537262474ed2021dc34cf71725a93314e3640b129d4510107f5442c5832229b8b92662567b99a06ca4a40453858a0a9b8d50730715a40ba40952a2852d1d152718af972648404d5a9e2229b89996d38c38c38d37096a865eca7121222a78a1a121c64cca55e44749b90960cc726c49458d370968af8af484a291d22258aa22861ea2bca28871374b457306194ed092a8a50d3320212d11129d7918311129d0112d0f229d3331c262888f528a1a626c34c8713726257a421a629c1ec53b0e18352c4898e1dd1d38ccb)
(k 9 16 0x14320c232669661373352b09a8d66b8f555d052724d44452d4dc4d4b921e15a4d488995056a6e4d4cd48419a95a3a19235c9f94f26a48487a8a0b90cd4dd5909b26e7a84d91e32c096598cb286a78a189d26e6b89b89711935d454ccb11372864cc668f528a24a8490f0c71ea0c735c9b8f228628256a120c0ab69b9162123d4b0aa22b650d454843d4999252568e9b225a25a1d24b4cd4444ad3509d25a2223253726615e35d350a1a661662bd3726aaca3214331c2d425cd318e545450a5a6a9683d4c71ae9992b0af26a19a69a6e9084d4c7035c9b1962fea198e2cd330b54fc95a3a80844443c26d114b4b909ba4a0d541d2b3d441d4512b4243549b81665289b4dd450a18a198e658a786b4dc18e9b85a8b150c599364acf50cb2bd2116104da8632cc714341c2c53f063a862cd332560d65ca3a7688394504b5592e450c22cd7166a289b04da0a1622d54509d4b4274a28b14d4564b933519019245a6e1ecd71362bc5c85c85c93641d590b94cd2106495a494a49412724b44dc92a0e52c9fa121615aca59732aa4945553f474f7))))))
(br 73
(br 157
(br 105
(k 7 14 0x1ae0ee2f447ab62b68e8f756c6ba1e4bc8baa62eea297f08b92f1014843b2c2465670f73548d97e28a2a643ca3ab616a478adac246ca70cd0b091929cb51ae11e5e8514651453b42c4811453dc2056111925a45c9d0f73544791b2fd43091088a36264912945913a14a588588388a72443b9214c4478a115226222e14e8e94a29e59ca39ea2844796a02b8712944c8b52fc988a105e19c4797a01da7a2c9190528b246c2f8588e29888f2bce3)
(br 161
(k 8 17 0x549c63543547197a1ae1c64f57531c2b871a8e514a70e359cab8589c631c5494e55d870a714c358638c941c6b8979668e8718c714e51461cb14641c651cc745c15a284689c611931c6494e20e4c48c97a1ea24453ce32a2404b30d513a474639ae4b89e92f2ca4e45d4a284f5455542356106338c30e719551c51d26a11d38c768abab63dc5046aa7a515211772fe4742c5074b41225888e9c68c838d87038acab395146cbf13925a06ba429e95727227a9a883a3a11e1ae538c397e96847a2e25a63aa61534b49d0ab90e4bd610a751c23ab192d17f544cf92f5150f)
(k 9 17 0xc920e2d46389e8c720e18e3549f9ae18eaa97e284598e30af2f28393541d552fc24683ab659ca784b96631c2425791b167474e30c728a2a2b09ae388aa8918c735c35cb310742466883883ab638c5995e4688388391b2b441c9091e38c19a9e9665486b88f06b9aa5f86ba8a29e5989998e1072bd1b0bf16671a3223a0c72a435c772a2a78b39011c40be6ba3229621ea791e14559cbf0970c74641c435d192ce5fa0e1aa06b9aa8cace17e8386b91920e4ccc70bf11929d4568c0bd58453ace41c31d4505688f2344c4b39071c40e2a2a321da6397e1a722e3dcbf2968d8d61da2c29e88d8a94042346a91b54469c4f54f4d453d192cc2425487a8649228c89090127a4688c93d2aa484324325195b41ac5991a192988aa8b35449709715e2cc63a6a08d08d23a9eada23645c8ea022ae3dc61c7b95753d511354c42aeb38b3a7e8c97e71b6620e10253ca70bf35c29e5f88f15341c4b23617e54c0ee29c970970d72460c74658729d4f02bd511b26b97e14e14a3a44789115e178a89530c7514d714551d076ec3b10728e20e2fe4789d10717e63ac218e2fe2c4d70b113a2d4bf51414e18e6b92e09d464bf59c0c759c2bd7f25d1b1ac11929d310b21ac4781a8c70b22b4478b617a23c4b8a89a25784c44c53553cb39170c913f5fd192fce318c4645846b14731c31c51d190731aca712f12f25cb31470a392152cab8a394b21e358a398e242599ae45d7f0ab97515e9091712f59cd18b38bfa8a585192fc1521668ca4211a978202b494b48431d1d1772668c8f75844855353c17aa885f90114f3d5210bf4d44742fd3515298829cbd19231c598bf46431d1738d7b)))
(br 139
(k 9 21 0x11b334648b117a1ae5790715b47c718848b313a6389f95712154c9184e88b47cbd827462c8f41c6b825a3e1ac294c752c38c4e50146c15a9e91b27e48d5b2fc20c688cd07f266324569ae10611eb698e2cc2b65986b9622d85b4b519227a588b343c32428a9e96212d4f49d12125e56d0115b46c08f2fe908bfa72a992f5ec7b97e4d80259ae3d54b20c7191b10112d12c8f8e310ead8ad91b41c23d3d2c651cd711223e7a8e314b23e48835d4b21c47ca5ab60a59ae4185b12e838d66384799a096ab64c416d0710f0b66b98e21e5a86b90609d4f4b1019cc7404c926c0d652c8f1363348d95e236246638e31332026b863a3e59952133324514514c92c41c452c9b07f0be668a597a2726b90f2cc0dc4c49b06b28a4e42a42cc529368e92152c2f6266ad9368782d49b0ec28e10ead91f15b23e424d72a4242ad91f2cc5b090a628d98e06b31c8d92e2623b41ca22cb10ad1452c5530d95846389893a9e848898ab60991621cd3d22c4e498aca2728d9c62424c4f711d27a2aa458aca4256ca0884a7210ea58d747cbf50c03584192d35d4b11e5487aab6047952999361ae4e98e23e2f4bf1612b425a6b8bd1ea18e2749119a5984b51d05fa5a4c459923514b11612bd19014a4187b9011da51c9b4c41dc358871068e96a0a538c8093d41c1674c446ca538cbd0b113a6681ecb110117a17a9ea8a274d704e9ae57835c4093613f26c9d11613aa584e93d0d729613a1cc9b2c44c4ed09896213aa5a02a2898a360588d655452a3a23a8d852a62424e32fcd3)
(br 151
(k 9 16 0x5785796612166c4846397e24284850c750ce69863850d3d2fc2fcd338c638589a62d4414bf0b397eca94d4c418e5f8d614305b66cc70ee59a3a0a72fc59c7308ead24c4262c3a724cc50d2d31c4c49d28a879362a68f8424234a18af08498e4b8e31a68e816a7a8732fc698af48450d0f1ac29d4f03b87a90931c578d648ca98d50b68fad615e08098e4d8d353c2a46b0b88990d547c31d0517a3dd4f2cc13690831cb34742cd1f1eea18588aa8c723a4c501025c4b53c639da11a55c50cc747c4d97e05dcbf1a64389098e7a85f8c714f2aa438a78c750c69a3a0772fc47cc71a698818e59a3a3246993629e4c45ea2211d29e47c871ee579c6a5829e7a82d4f534ca70f51365987a97e04b82cace1ad512fc5982fce926d010d32a253429cbd4c42024683d4988a72fc2fcb354429e638af2a452d350bf13119c5385aa8e699c60972f466884859d55484bf05f94b634911095a42fc2fc848909ea4684699a2d4334c70f51663fada18e25c2f53119a5485f898ac65a53547d1b)
(br 145
(k 9 18 0x5dc1dc4c4c711e58421d8753c9f88caae3dca38638424d54e463ca3aa655d1f15312d35447c2c4bf21c4c44398e0fe21c464c70eab8855cbf18e19a31d192642bc2bcc916623e63a0a11e11951cd517525a364c72f427e5f8bd34cd702bcc9544354bd0d54646393509a983232bb8a290e67c60d571192f4bf03b17a69a0e0d713d23263a3e0a89ae5858f30e5dcab96611931c1a6a391f29c598a28538b151c585771ea0a931d1f35c29c26a8f9aeabab605e8fe6b89a88fada26aa591931c698a753c2a45388c97a34d0716c4645acc71b22f4589ae13331c570ee55c234166a28c74f4a753c4657b0d3a9e29e9ea1e0638a765cd751c18e5486b9662c45a8af1a22a2464bd1091052cc579aa8f835c990532f42bc8341c29e07f11a4d469a9e6bb4e1ae8784643f55c53c578d741c16231c35ca7414424992ae41c5716320e2121a648a9e27a47c2c54f2c255c839ae20e57b1e15e15e53854a9e17a6b84654f1ae6385e9a6a3ab63d8164438f70568bd41d552625f84082c48153c324570e6538234a72ae3dcb307f0a88fe5f8bd47c8b0f507b95e2c43245e94e31d0717e2cc3d42c50753c8c8a7a624fd1b)
(br 163
(k 9 17 0x4c47a94512e2865a80f6478af1ae26c26d4b09920d532c229616287a8a15a2bca5a366685290ea1a3a38c5384b4f54e49a9210f5286529312d46b810e2049b2c42365894e6685885384c9c623cb52bcd304d8d353c8f9aa13326c4741328f91d20ca90ada3e5289712d23a08e9364c95228656ca543c0cd20d1f0d62247188f136a584d93314e38c4751f11d50c3596a11f1ea26c7186b11e224a91421065384794a8d98e14338c8f88118e5ac35c274af14e18e4390622c4b431d2123ead810e638b638c4d813671a0a136a6871916a1b0e121534a28c71095c51b0a70d60d66b91b11b22c4382451f242354af14323ebd92e1ae2a68389893a1ae6a828cd547c4751b13138c38c8f98ea5831ca713911d29c9b20e8799214e11e47caf08c9064888f9ae22ca18418d338c14e1aec38b61c6484d30f543c31c45a3ead814e23c47cc735c488698972bd6b14523ead8d604652d222484af38c988c7020caf3544c4c747c47c9891e0d638c4248f0e328a838d321c1ea998478d54642449c90947c41d1d01e4a947c8c98e6ba9615e12147d5114f09c92d2bd1f2a48c88e8f550c3d459caaa0e1c6a188f34c28a4647a906294a746cbd)
(k 9 18 0x28a9e90135caa8245054c453cab88393653d450d155c5c52153c9b1075ad3d05708b21d3f0d317e0bf4f52110518e4d9094e49a8829214c41ea59cbd56d4318b1364c511088a7e1434fc9b1ee59cad8a7a429681a671a3aa5850d3911d069af69e94b14327a4585eaa290869890a7aa284f57f29e50d3516729e064acea197756d2d43c29e41c35d352b69090f04d9ae53d1d4cc1c620d6b17b66c35ca897b43c4fc31c63cd72c62da27e2590e0f65795219a07f63cd397e11a648b38d72f457aa22ae2bc6b84f55721d7b52ca184c41fc41d352fc2a4a72122dab60668839ea35d430ad04395a408fe2861fc9d2fc5486b92e15b2fc5ea1e0bf1fc6b8af52c8b47c25c3dc4c4a720c8385390754429e969310579068f890a0eb684191f4d41fd5b04054f0bd3dc8f9075dcc38548b518e43a8606253153c3a50720c9b0a19ee14e9f907096aa250d1f0f720e9a97e0bf3d4988cd05dc43a9e8095b2ce23a8396214f29ced34d1b))))))
(br 67
(br 139
(k 9 19 0xd61ee2e41020f68da0e14750c80aa65893620e2f8358ee13641812d3d48e88e9095ecada3e4187685b11f1ac20d1b2b64ed4331c47c264a393b18e3b4b90d30a126c5494a14a264ad09292125cb1052a724ecc917a7182e48309b1724e8d30c9404274409626b87182c428e239c6698c91433dc9c9362b45e91f22c28626c4ec529c62b68f98e4782d86b9431112741acb10a94048b0408d51432e44e8e922c56c73050cb927228a9d916359da2b61ac4fc15b12ca952c2d8d33b415a2d4274a952cd90f523a80880a364186b82187f4043589919225e07112c4c8c91fc4784c8c91ac60d5b3b428a9e87297246cb126c09912e3585b09d13234c5288c93d2a5671af23c61c474acacaa1a7614362cab9160a5494968831634ed5b38c0e350c38ca9039a860e2b297217225a5889d4648b031c5648d0c73165489648c59d5352c2a4528b641a3e5f83b4808508768f6a3880a364183b11b1ac458908ad93a2c422c6aa025f83582fc648b912c359068f82fced1ee3d48f2bc2ce5888f2c231c28a588d315c3a8286a39192c45153d18e35826d3d2864655b13d08d364b085298e4486485aa8e28e5884754329411a23d4b2ae51ca18ae14aada0210950c2bc8ea3a15c508b514a5642d2588a551543212cb831cad162c189294356c4d87a8aaa3a50d4705aa3a424d33b40b52945ea8a474848af14319a4751b3dc35c8e9092328f82351d14711d50cb12b6132ab88e97e23a5e95909114322d4514223a1432fd4509726c10aa19a652834ca514226d0938ccb)
(br 157
(k 9 19 0x48c2c6358c606314c08e8d91951c30ea9a1ea785e9ae15126a43ca2aaa35d2b29c2f42aa7682e4ed1ac2b4204a93648c88ca021d2588a72fd5b11d1252a45c88d29c6a887aa6ab94f090aeeaf84e84f4878a554ca761c61d471213dc204a38a535d432c24f4569453dc4e8d916243cab8a99010ea1ae4e8d9162a786b0d74ac2e45fa0e4b8768c917a2026b811e365210d74b55b54c4052b1010b93b4d515315332450c548969ae5c89092b0a935cd53dc25656d2328643c0b6c389ea1e1526b90718756d5311a17a8c94e5182467b86b2b62fc2b6918bf29c8b2ce1ee3552b2bc0ed2022c4224572fc3d8530bf1dc16c8f56c4ac35ca796725e9e858a0227a828ed0b12043b51b29c2865382d88c95ead8b0a562862f4d751c4949e811d2150c29c530ada8a9585f14f1dc479ee6984798e0d928e2742f51b1523188e8d1125152554c928c55c51a3211a4946391903257729cb3853a8ea18a112123c4844950923a0a894e8e91a08f55d1928c2aaa8828e8e8c64844848e946a183245ca420ad484c72a428c63a32c38b623a4642a48c972152232a189092555c24246d4353c5098e172344b125c16459c59c47135554a314217a4785e8d6a588c8959520c608e5544797a04b464d10bd1ad4b0d525caf1431454ac2a45b4a88964d4a1a9e14f04b50c710a1896469352323982b8848daab89288492112d475432a22aa9a9192ae2d8465670c62ae605431672aeaa88f1acbf05ca9e29e5f96703a9010a42e43f097ace30ea1897aaa5f888a8e17e478b616711c3b89092b05924230ea1a9e059445672fc7b94712c2e47b34ce3)
(br 145
(k 9 17 0x9147ca785c88f95e0cd29c8f56ca38af1b23dd7b0af47ca785784e94532429cbd56c7b0bd0648bd41ca70d953d1b07b35c3647684e8929522f69a91947c8d98e0aa94e47cc91a214e5ea5614541c2ae8f88f93a23e7682a8ae4ac4b15729c8d97e2aa2aa768e910f2c45dc43c1347f2e51f0adaaa3645891f2a6ab8b188f9522da9f94f0a929e8d88388d9d247d5126a19214a2c47f032a724f48d02b9522385ca6aad88fa32538538538bd5140bd29c7baaa10a509722ae8fa5624214e3b458a3611f3dc484a72e4af22c19a41841972172364284b111f16cd70b10b147c8f0afaa65845e84649a8965ca0e162274b08c718b47c3242c4cd0a919a639190c735c464b916d5b0832e621215242452d592e51f0a71626b81fc424a92e43a4cd0b935c35cc756c7b0334504b941c53b1613a0e22a4b956c8b09d19a2d4588318319ae23e2c471159464549722326888f97a959461d2058ab65c85891646ca70a50d72c4a393a2b627e959ee14e478539da2562c4768a72bcd30ad16a47c17a8f86c94a63840853d47096a8e4d55b46ca70a394e4f54502bd5514e8d8aa98e2847491f0d328a5448f3b425a6b850a3647c35c8f2c4cb)
(br 163
(br 101
(k 8 16 0x2d41226687296a2d22d4810b12f42f49e88d4854512123c8f823a56a8647c8c85693228647c8e97a63895883ace0ed4ac57d7928631d0116a3645e8b114e336a1ace8e841d1d5dc20e8eac602bce90c995ed9abe61c69896057b266aca1abe20234d8718d4f1211211211214e49a9da3949695a11a15a4ca022c225a4e5012425a8908912f41ac199432c434ca73d42d41986b0332c42c54b08e031932444b520c3645895a29c0d6589a666a361735449a8909a608d03194a4895e50c6489086d143244264529b2568b38a692d50c61ca5a3e58846823973336a19191a65ea3a11d2f54508d95e16946c4748d2b4244b11432aa23c4aa4223a116908d32f42c5193d4e3)
(k 9 20 0xf7354768908912363351f1a223c25a3693a1aa5a89588f91d25a18ced2e40e21ea5c8b51aa8f88f2f42e4578529352322a4c91433445a8578184f52a40c28d9432d4bd29c26a274c90b50f66a8b917a4b8a58a59722965e9ae23635c4051912d27a2969c95b13d5ec2a8548e20a94e48d17b4d51f03d4631522845a8b906323a5ea360f517a8d89d54cbda866385c89a91d23e4b890853a3e29643cafa0e23e8c8d756c29e25d1f0470bd25d070cd50d1b061c5b0335cca72be0f735c974ac8b02e44712b16c4194e52c22cd51550959ea54853c4e45b54b47c8d95208e25641921544af053a5a4f420c2bd674ad1905b50cbd0a895e50cd103d4af2865e91e15232e47c5ca960f6bd95b31c3249a8b11432e49592e7188d8669212bc25646c4ac6b29c29c8912b14e50c16ca5242718489aa3dc14c3d86b14e4b4a196220e4ac5394322c1c62c46b1061128389594e4846a95e5c89e858a5617250cd715e20c7689086b14f46c1643d46b0f511c41ace7197a17a1ec5c91e09d41ca98d517223c46ca70f65a9a609ea3a5042968ea6a26a8c92d41c334a91622d45e8af1aa2e43253911919aac89792d47454c718d542438c8b52c35c2a44b4d52e413a5c98e11a718f68f94306a8c71723342a450d394251f21e25a6a4424a692d5dc9aa42464464464afa5a4e55956c08313a224c917ab0853818da735c5e972172424d50b904712ce34aca310101ec6b09d2426b850cd354ccd2c4768a111111e2d4a50b128c16246ccd29c23c23c6989d1c61a68d962548589110e34749591934413a588e316a46cad1aa1da058a5a69a365049e896a220ea8c88393d2868e87a85494a9088d91115f484d50259a6354768a74acb90669010a769c2e48929e968a1a3614f4052f12d35c1c68e8d71d25146aa721a729d2b32452453c6b91d4048c8aa85c99b2a696866d5f4e5431392424753d0f527a53d2f31c9b))
(k 9 17 0x2fced27a3dcd302397e192748c1a9e928e90f55445ec4754f4f4324768d918ea185fa023f8cb8d927a3b43b4474b119246d67202202638d627a1727685ed253248082a6b9a028d94e17215a9291d2367b93606b06329d5105e9da5184d86b0a329d3d0a71367b8c385f8b159c17a76b2e23a29e909ee11119a51484ace3dd3d34c324668bf4052b05c8968f829e929364048f8f60c62fc59cc3a3a12159cd311d28c0c950cb188e5cc24a50cc904712d484b911d31d9b13934c9b05ca563581525fb0607f152aa88098e222bc8242a897ea18c60a912cd312114331c589362422e43d51f047474a352c4844689591124229646aa224228d3511d2426995e1ec59c5b4c715e29c52c9b26a2ee306b3aa22aa4ac26c5fa9e6989a8c747d1b38c0f53b4c725618e84863a4a0d32942c45aa3a23a5385e86994e9585a91d11d2f4f70f727a8485884f4b1474474d91ca3242948e9da92a8a1024051111d26a8f88085f9ea0a525c484af07f2c453aa20af404538295011b21925397e1ea35866a3e4689591f4d41ee259360af3dcb38470d61fc538c614f3b4d346c1a6a892126a256a285f8a89632ce47c8d08e0e52fc7f15526c4845c52d122a18a18aaac65cd3505295e2f4589a61623da3a11b27259c53caaaa250cab94a2864c88e9624941e458955484554ac9432f4f538ccb)))))
(br 61
(br 139
(k 9 17 0x20e4dc4e8d70cd0cb11c35d372c42d45144b9622bc9b9a220e38cc70c715e768638cd2e42bc5c8d73541963b44e8d1101334b315e1666a89b8cb172514202669661726b9621da14a5989d31c58c9d84195e23e6b8d92f48d05995e2f42c4b912e31c2cc5799628eb182cc63a021ae54c2bc6ba6e2028d8a3972091514cb2c429435c44a8e4c8334b33dc35cd526c58c354668b913226e5893609d202364b318e6b86ba0e3fabe15e1ae6584692e0fe1c626e19cb132c1cc4dccd2bc1629b89d1c66886693131c6a84bced1c62c4b926d7b00be5298e35458c9b99a57cb308099a4584192e166658808810c708da02598f71c6528ed09887732c339622e46a9360b918e334b32f641c4ba7613a1064789b99646c5c8d52bca90a291e2764c8669ae23a2c46b8cd2cc2c46b9720cd2c4b095e1662e44b8c70b92bc23cd72f413a6b9aa8c85884c4b109699a35d37236588a951c6a8969724d84c82e44b49ba0e32d472c4af09d06b1591fc1fc5ca8e07935c9d89097228ea989d2bc41c972c53d04da6e768f70a51472425c833824a5cac64b9620912425ca76162658bd38c35c9d9161721369b93b13114526e9e83f9364eced0b58a535c9d08da962969b87f4044dcb18848a523a4f480a762364d9c610952cf72ccd3)
(br 157
(k 9 16 0xa11726b8af8ee5782e43a4878a641c494d72342e458a3211b2bc3a4b90c9334a90bd56ca7119101162588c90e61323588c8a92e41acaf29c484539253dd37063abe192464a756c2c4648539191625c89698e1ee6a9ae1923343346b17a1da6389a89ba324e89b9511da4ccb90c756c13a234af18e2d456c689721725eac215f56d5341ca30cd0d71525e91e1b2404488669620d613a2c45720218e998e22461aea78d10b10b156443cd54f459c63a6619a46d011091727691a10127a6689e9da21e6a8264c7364a909b8ed24a56c4dd3d2664048d08e538638d11aa1aa8086b97a28a4dcb1464b31191522ae5988c98e167464a705c8ee30e5985c8b31526388f0589721cc234a529c5b054992344394b317a152324a70c942446414a68966488c192f0a70a32e54731d370a90538b1324b91a22d43242e5352326392e718ad856c57404057155372ce9e8ed03b48f0ed15c4e8b10571dd3709d090ab6589ae5787694725c14cf7091172294a3825cb91225889b8952f45a88f38cd3)
(br 151
(k 9 15 0x5cc548b911a32c2a453992264698538b3866a6e0c7234538715ccb30c72a27188e8a50b331c849962e659cd30a514e14c971cc08d294549964245c91b054971067272a294a2a212269a1214a20aaa99a17a46caf9721453dc34ce323655c2944c98e15253a3a59852865a6e4248f88494e2e49753c0b13344d4a532c5c8a788d8fe58459c688d319c0ce4ca6e0e22345491f1dc4d44689931c26aba89907f474264a929c46c3dc8e8b918ea797357c4dc9889b972474699c65982d43b4bd32c3451f14e2e49758c16611229e4689132c1c446af6192424a58cd17a54a6e11a2a4b90c92743b4d3098a6e53c234a723e8d95e12e4dc5c89e925202af8988338f72cc508b91d431c34c674143348d86390f1662e54510116638d1d050a7a84932101294578528ed2e48d14e44490853a3a46d671961729e9010a294e9288e8b92a62628d868a02a78928929a67189091119a28a388af94a495372c44c4928b8951144236a78c726ea682a698a8e4dc53d511b28284945c88e718638409964dd5f3249b)
(k 9 17 0xb99471735aca5a3e41c4648390656ca314723c69857cbda6e23e2b6515572be5cc2e2ada6ecf96632c2b2ab95329c11e13723cb132c5c818e468a28c913aa894a17c39854847962324cd03a4bd56c4c97246ca71a616b4744e892863a3aab8ada6e55431c0ea63a3a27a33458ae2c781723356b2368e94e14a14a4e8b157c29cafa1e59a9e26e27a105525371fc6c90f0b155c19a0994dd5b69cc79ee17231d1f0f70990c65281f97231e0fc468c91326694e172334528cb51c166338514b91620b32c4a399a23a5294e34e3b90722c13719a588f71b2598c757d6311f0af97256cb1052a7a47c46452896a7a66858932598d50772b62e4c900e67babe3648e8fe5e85e828d1f2e48307f14513227a529ee53c28a9e84f55f56c9b84f55f15c7b962698a282ba6e65896857c8c93a5989a9b251cc709909931c294b90b93245144dccd2a62e4b10398b9544bd0b193253ca295117a2c451d214649694e14e26e0fe538a532c8f35c0cb4dc1aa8fb0e1375449aa9e23e7b8ae15160c9991b11b2f69b8262bd9634dc4dc76b0ead8a98d526e4645488294e8f84785e96620cb19ee0aa0fc8f8d511e46c9ba0ed38588488c4a0e9e8f72624cd8f09e86b9ee4655b13d53c998ad86ba724cc35ccb2369babe23220c41c8db6618c17c2e48311e4dd7b0bd2a42340e2a8a6e464cb083196af8284b10cb3b4d351caf))))
(br 139
(br 49
(k 9 17 0x274668b90649623b53709d3544182c41629994715e669366b8e313d2ce57a4a7ba863dc2e4c91ac3d4929b223a8083f83f86b17c57a7aa583547f16c4f41d4992ca28a5884ea0219247425c35ca916a5885289b91e3550113d2024eb062c2296a28d51210e523d433dc9b1111ee32426e219da3993b08f05c93f2124ba7620c2647f0e612e529c65f81ac971061522121724195a6483991e2121da2121c63a88493a5688917e24a214214e32e42a5013249b0999366a83a45f90610938ca38479432023a85c9120f24b53326c25d3b1ae4c85483a8d711227471871933147266af91e0baa66bda624d819c3c89d04ba7a718808e32244cced26c8da86010d5f23c4cc84a861c6989363987f294c71070af35c139264e30e33642648d04b2228080fe5c91a2542e49913a2bc172469527686a8a93dc13a7b8ad152364a18e33243a41027a8b91ac514f70f70d65787f1c65897e458242718e528e20cb920e0e3202274991da1ae5887b93b1c65297e0961723596a09ba7a5882c46b28e20d011da579a60d92b45f8184c70d615c918808e32d41163595a3dc9905489917e718b50a9364810990ad2fc8d09911e3dcaf09b04c9365688b11e11e5785791a7685a8e305aa861ae38ca923c11e7b8c707698ea393713738c9b0ad22c3dc57d012bca50488a52a43984c46ba6e1dcaf13d28e19215ea3a6e1227b93606726250c5248f26ce311b26e262718a18f70ae3a42948f1cc668839372bc8b2c4cb)
(br 105
(k 7 14 0x2d6719472e45e93b0d70f725c5a99609138c38cb12be52ca18658a18e35aca5871a763353d1452745ac979232967b866a020399621fc52a7a274d72cc46c1ee488d6b592e16c46c8309094a1da4199635c3dc808970831da2c46b1aea5839839a865fd3b0809322c47709d16520227458a363f97e27a2029b8399ae3b41da9b99651caf)
(k 9 16 0x11b12c8385f9ae18e2d63241024c8ed11f12e52852992a5880a365f82044492e21222537294408bd162162364d723c2027a8f721235c8332c404588408c918e4193b16c2fc14a2fc832121dccb04197e4785e827e4bc9cad65f9224246b1724ece32a412c2f45292e1cc6b8358cb31c0c91c46b0e31cc3f8364ad95224a46c9d09d0b6132359531968f82e44b2a67b906084a724c428a5499638c9d89635c8f2fd4308f8589960772bcc91724ec2bcd72a42026ba864589d8b109619a35c10622cd72122bc17491264a90a9162768398fe0751fc549aa1ae1ae3f97a1ae1cc1e445845996116918458cb20c27a458ad88b12d5f23611e22c5b2a49d85ac4e9521cc9d8b593b23c4582e48b1fd43294b308f0fe1664b8598b611b0d65f9061664585995e1021ac4789715ebd8484f517b5148e86b99a2bccb032c8d8e65981223b9661964253717e23caf0970772cc32caf0e64dc838599162584586c9966b85f85c90925c3b85c91613a166459ae23c6b06b06c9011eea58ada365f83999617a4586c91b28e4ccc720d5f03ba3e41c3581521ae47ca512c3597e06b9522591e4181ac971167181aca2a5e2369b847c6b55c2aa9b8d720248cab852a7a4e48b0489da4dc9c8750d72c44e88f9ee1ae80a962b628a9b8e34ecb3035ca52a457852a423942429e852a82394f50a90b123c4b82f9161b239a8a11e2cc484af334cb5b409d1b2418418a912e358ada365f83d4bf0a92f423cb132c32c4b98e14a14a2454517204b3dc76a120f242422c910963985890135c30e9ea76274b350c8d)))
(k 9 17 0x2f5072320c753ced1b23dc2fc0f75dc5189995f62c4794705e90662caf12d0752c2d89b9474ec2f455453aee4ec4ed472be1832c62f45c8af54454b160bd4c474ae65382bc7b87f2f48f4dc15f62cb9a0e51827a5e89e99a1d26494e41c23653a8ea78bb8a88a619caf87f13b41c41c9f9372967b87b90615153c4e5370890be17a53a0ec597e458a39ae0cd14a2bc32451d552e4588bd2be4589897e20e3dce91ae1370813dcc90b52645e8ed16226e53815cb9a6e0d71fd5f25e2be4ed472e452c4c55127415cd528d2b18b1161dc18b4c4b118b2944c87698b46ca71ae14e09929cf70af8f7294548bd3b41d2528d713729cb128e9585394723c4acaf34c51c28a6989ea324d499054a7a3349091a2045148c99214a14509131c994f440905192b2835c69212294bd0ad1372bc5eaa226e54474851945145544d701fcd728e1ae90848aa2a291e2a228e47a365885442653507f57c23652992aa829cb118e6b931364162a38568911fc51c8b1472bc518458bf15e838a394f13115e51ca7a6e11aa294e2be4d4c73b4cb))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000000001000c000000000000000000000000001, 0x22e2090000000000000000000000000000) :=
(br 141
(br 97
(br 91
(br 95
(k 8 12 0x24c46486aca1654c51724ce31671c62864649f94724d291671264dc8e927262808262ad93740425a5a9c63b88b8c1ace24e8095b28e28e58854d174c51113904099a2d4102728ad27480a520ee116388610e62d42525a8ca0ca4e96210216a4187313a1fce33d44144d48715516a4c8a38654a42525456524a306282b58498895c459cc18feaaa120fe5a41fd512ce0fea383d96a9385889908749cb8893a52a985954727225aa992526a415630b58b54a53147c2d41fc24c811351644d82c8710ca4583290e4e82748b22428a8684187947c278b314306547c47c5d1454348b01dc674ad55264d9)
(br 113
(k 8 15 0xb888714718c2e84c88f90e328a389e3064653f0c7136a08948874ac5142843d919256419430790a3b32bb96b52c4ac22e9590e26ac18438e51743d92e28e9b8a589eb385ad2b08fa329f8b48b493a27e4acb51475144ac7f52ca29272124448323a0f6a3ace16618c47d3f0a38c64cc3d87f59c4392e28a2aa8e8b2a7250496a2e1110eeb387f3060ee4d87b22e9b88b9471172969f93748c9508f92a23e4488107724c4dc7b10e2a23c447ce516a4b8248d90da2d495a9658825c89096936514204f52d425c428b12e45782bc591ea1eaa18b30f547c9509b2b445c4a50929a15545c9ba8a4c41cc8ba864d4a10f5155404a591926212ea18b387aa2ead83ba4629a45d3f24d210a5a862844b85bd230970eec1aaa56c19c3949759c60c508d9063b0647460c3baca118428ca1b2a087b4dc58ca29331614fcb3855450a6ead8b8850aca2cac194150d170e51411414dd0947d05)
(br 89
(k 7 13 0x1ed331da9687706125a25a4e87719a808908a121e5142753312e5887f0950a899a4e899895aa2588ed4441328095105d0e643c91962162769ea1061eab388ba864988528452c7920a1066689593a1063f89588b937059414a522c284b109d24c2148083c8ce4d83c8652822c4959326c89484e8a15349a8589322524b90514d4dc20c328ad26e26e87aee09912e3983348321e2e90d54d1f)
(br 77
(k 9 15 0x3b40ce4e8ed4cc808b15944ccb386685e6c857cbba6621eb7a5a18328e179ea05f0a3a5a3656720c5890521e1533d4294d9142239760cd0d941490a6607b1161e5830d94cc185214044844850151c08e08e998a11845c8118b951c9391204492a318a398e282459da2621161e43b8462840ee509111ecb14dc2846687a912296142909da19a1122056713311159c338f20950bd4b14221c9d0509430bc25d3322216a989620b799a1789b95f4cc589b213f22e418588b38808ee9088757c87976958339af0d952c879261292428b9310ee4b46c85d88e1dc5d047254242988f22ce438cd2ee14511cb3a8e12a3352720c1421b43385e4c419d0d0d91dc25a8b88ea5876858894a3250c1dc23a024344a48099a9681dd011214c44ac80a5a508a2866905404d906c8ee4344041794225628430e98976b3a4e0cd12a4188111208e59c5d94321c21c673d55f0770c93642be264508ee8084584488633833a8e0da1b2404774cc45c7b4dd5b)
(k 9 17 0x3f8448f624c4394303b1ea2249709908925ca187b2966395305352119a52c9710225443a560952a2b38284a8aceaf8a502553157c45ca12c428a50a6e0a09129c833421499224908b14acd90ad8b387a1e4508b5224284b10a12b43f815e45ab668c950b120a4c83c84494a21c2c49907f1172be484bb12122c5092a95a020a6a6e086568bb2544383294115a4c8a125654d1f1263b8848888508c216a4492a07952c1124aace284ed09c95e4b4808a11025d856d5f1da1eaa39330af0b54c4a2947404404a1252908aa8a110125ab388ba966c82251705aa022ce76a8e16a5d90e14a184224554991166c92933456c3b43194b0808bb3d4472541092544760c4b457c4a52b57cf50a145c57d2d0f551c4705d153294d909524d210bb21c364256af88e24ccd12109924c998958a999aa384990e0f561ca5a2e22e1da9f92a2ee5d8be1122ca4284a89090a5d8568891474ac969421fc25a8090d2324982852b0cd264d959d4312b24e46498856850cb525a3944b4b4ace21e84a9a16a49c2d4f52124c92a2ce31ca992b1722967a84aa4e0951b463a121126c90e15b21ca992b25212b27e54460d43555090ad534256a6a629085049312929a232a8895a422aaa0912364cd47c83)))))
(br 105
(br 131
(k 9 18 0x808b112d33ca49511554a4a392612924c594b128e808ad9012c44a8cd11e99849a8e96847844a5224ca390a0d225a428931024897243824d293a40ce49962b3842a0a16a909760853a4a188f05d9014b4a489126c54c9333c4b42ec9b19a2a222e99849a0217624c4ccb159423ccf2d42ecb91dd450b520227456d211625782d4930a52425d8cf1625e89688092906d33c4ba420daba887122252428b28bb2544049d0730930931dc4d8da16a3389712b274b10369d21764049510e16a274b10eeb39420a54a410e9595333c5044e939082aca56ca4922149634a8848d391dc9f96a0e95445885ea0aa297625a80a4e09551c9485797e3342f494a4214267a120af2d44c85e82fd292d493049a8609350c9b06d3a43a4772c408e438909061263b97612a1dc51caf15615e488a393624ccf4744849a8b3a7210a8285a9510b548414a908b519a448a897211240824c9ca4250a520b559c254528b95441cca10610892e45a8a295b13550c24d472842bc5284d8952d44d4a11e5212ec19a2fc3890512aa88999022ce5093a19a27421ca11560da10e4c84c8f21dcb5404f5)
(k 9 17 0x284872ee1621da1d82788c8cea389088eb38494a4843a02a3aa61ea9f8b5887081162af8ee1425248089ca2251c394368772d21764054529251d2d0d54fd270b50a50a524c8308328422e4197a11228e24c14a8b95f28eb3906cb85303385716715351c8712e479ea10e51d191670809128b8be2ee49c2149496a274589262fa5084994a32ea3a2e28e126284a3afa14276849947525671274b416959c4386751c21d5f12e7a93616117c4b84d90e10e47893a320bb21cf54fd430cf0ed14333d3f0b54042c49b0578a127267858a02202ad86791e1fc405330889552c452c90a024d8ee20265c5f4528b6a220fe50d4726c1dd6145c13623226c95276768509622323b83b48885aa8e4785f405674dc12c48474976264285010259420965787f25c4dcaf92722e588588e921c24ea9849cbb0bb4055f15f1fc1fc74888a02255170afa4e13524ea9ace63cb593f56c25c59c74a2e999061210af4b43a467202ad82ce849121fc7690125c56c749672d54708712e0b14c49686912a12a1e54911421c418888fe4b44f12116704751c952627a84b86710e428a10b5942142a382c44b52451c2fa5a28e7a83386912e21c558b13b41068b86728e2ce51c874446d07aace17c10a3f8668b128a2fa2e4dc9388785d0be2248709494a239021334448b83a4b1142808750b11d2434cf05d0a12c49097617225a589023b9369582946917a28e45c9307f26c1b44995e11924c8b92b2d406d2767492b2ce276a1a8e28693874a8a28ead84a8499d2a884b9514c4b1051c43ace45c5152b21e9493a1ea1dc25c4c89b44445c2c5472764988884392645c8693a11145c51c49ace28e958888ee254af404bf))
(br 140
(br 147
(k 8 15 0x9d0b919a2c45944052d0815244ed232743347717aa28968f20f11a42ec4388f25651c598e35143b90a16d4b47895e23e2f4888a290a23eba85c8c2111524790bb13a1dc2551110547c3caa21495145cad217e0ee589e23f84a9671d2286ba92b5d49bb1ab28ad96721c47d435345950d18f23e2dab2a0a31a5d4429e20cf5d447d05334444c8815a8f97959541262728ad96528e5052502c4bb28e5e88515152480a8a48810152d6528e494a19ca20a524324a3a762f480a8a1022ce88a5a5a4c70c70c71ec598638c60bd23c4708f15a2640d2638bd11c4a90613a11e5687b0b1264670959625581384186311c164478e91623383d9665782c44890223e88858a462647709929244478891aea31ea28ba83b92a2c45faca2a25351f1fc52410663a3e23eb3841881246838a397e12d47c770c62ce1dd2b21c2ec4acb5895a8e4452d147222c787691128e50d651112be63d4926cb5)
(br 152
(k 7 14 0x2a22b619667abe17e43cbb1062144793357c5349109aabe3b82c5290b143d77276b389a85d87f534534a8aee8f8a58958a59514fc2eaa594d47c67ad650c59c5453f28647d7713f1ca43ca1a7612919ea18d517eaf92e0e92422427689d19aaf8e30e32869f84ed4b2b68f98e23e1da20866962082678679212bc2bce30bf3c456c5fd5157c504a29234cd37)
(br 122
(k 8 15 0x8157c9593527638c811c62542f84d97e1c64b85f95e17e3fa8e1dc2a217e40996126405671510bd51ce30774ac5909d1721365a8b11561c65787197e9b82d449a9a2ee948b29774d42ed3b13748c0fe418b108325c204769361065d8bf57c13630645b4616a638bd18159c2f49097e2ce95a8ea184dc484808fe26e99abe4fc57ce51431ca0b54dc50d334049f8931c6bb8bb09317638cb390e0935dc43a1e16a2da2c4e310f0fe2d49097e2da16a5face0b15b49084bb0631d3718318359d430588f2484bd51c8f0958b3a662463f9011213b55f2cc252a584ad7526e5a49687f53426a3b88718ead825d6b54450c50d3b27e56c20c9696919aa6aee25a0e55c494ada60452cb38b38fea893505aaa2b28239655a44b52151d1f)
(br 177
(k 8 15 0x2ee31c5ac31c9ab1e18f31d3b1352763b820aa892e5349695b5dd1f13b05aa7656ca894563c534a294b276bbace11647d6519626c31b0615144450d3513551447d3b5dc3a5410a8a763b41dc95acad39230e326647c1669aa96116c1ad69b8b39431290b14d49595b2ee276a185dc9daeaa68a59774b4a8a3e48c870a09225145a88fa9231c4eda3011d3b534a294113b3a456d330999d291b1e0ed4b425c5fa76324be821ced27694ace83831d432a2256414839765e431e74b0626e31d3302d4e93b50d099962292808ed2cd5f18f16926a2da5a84a8bd16d2d4e5101514604b912d10f394585450f14d49290eb389693b0b547c3188f9162ce4d4929452c2c789698e23e86a962da2e4b10504ad394a88b50b5514e90b533547)
(k 9 18 0xc25a92d0c724c4a495a022525350f10114d47d211471475349a9221014145a96224632480929021ebbace8394712328e6382d53363c5993f24c5247292b149404771651c60e912a51c9192b59426d052ec9090a1362ac2cc9a92909110a5da921dc246429212e41365d926c080c6449622643881754d28217ea389324648844885484244e52f426672894abe2c46490121e41c33418cb520216a5fa8e658484810cf047ab650cbb5342ed0108096b53423cbb2c40bd59c5fa0e4d4498814a42a24e8b90812d42ed2120213a22cb151d2d51414757dbb08f0eebf863a6e20e2fd671672a25351f05fa8e1d2bf8a38bb1011625f81325fa8e3b45f59c9b8b38ee165524a38b49474d45a54d1775443ba3ed189b91f2cc1ca5b4b295147caf88f9492a21d2b089faa22d494af243c5451f0b523d6d147594af8a38c62be3bafe1169b8b332c21c21c9d09723e23c2e52108f0c64a96a2465d813d1f14712e9f8772c40c64889f863242a38bb2bc244584e52cce307188f18c26e5dca3aca2ee51d6914758411d8722c23c51cc757c5a4c39812ea0c65d8bf0bf24d6716723e57cb350d3b)))))
(br 147
(br 63
(k 8 20 0x2624342b50528248c9a97e21c33c4388f214a89472522ec2fd011013a458a921492143243a48526c3f0ad10e1922cc24a8495a17e5a8b910a3a54914a268b284aa022e4568bb14a2022ecb11dc52ca0856a9a4d41e52907714a2cd051560ee5888710510e10ec197e2524044a54151d1f0a5a861513b49482955147c8312314a3b8b309512352ce308294147c7197e2ea52c748bf4c42fcf114317e5248f9625e83225450d2624a85148b94b2544c91d4044384a56516a13a9294526a5f8a18b32c408f2254324a2be2655b145286404bf1612ca9b89aa3e829b21c61da74855a3e132294792461654acad91f12b17a26c528b32554b0b31d226c95a6e14d22ea585a8bd25455ace1c6438a59371661948f85311e1dcb114b1174e48e82caa250445d4716521c21d352fd11)
(br 77
(k 8 15 0x4146689516216222c3187b09e6781844790a3489488b20a2146708f28659c870a115f2ec7717e04a8d27192928a0bb5f4534a12a24045d0691012fd4706920264823c4399e2ca948bb28e42828a809672ec2055b1622fa5048b9c63ba9220210e45931204bb13a34834a8e162494a10953b43b8da1672ec5884393a28410e458b38b12ec509471b41b477514274a399a28e1427489d0ee20220c5590e202224cd31c872d638c4e889192294a38a1a523b421a749764282c5470b11421dd0114a38c59ced2d52d04a9c64045dd470a69222c44046d1012d42fd4756c18c438c711e2aced13711e2accf0872ed1108f0ee13c3c81e45d8ee14a6385d91e09d31c3b8b53352d101142438a58b128ea18678a197682888857cbb41450c8728e338409472fcd9)
(br 49
(k 7 11 0xcf52cb0947584a38d9176418338af97621d2b0749763b895877083286238ab086b3827647b46276a192b4dc12920c20d010b150d8304712b57c3a43a5770e957c59c4e90e4197608e2a657cb591e67a0e2c211e678772cc05788e4ec8708892abb87959c5893717721a59c59859495336478832762ce4394752ce3)
(br 56
(k 8 16 0x49454d39147252b085b53956c9b9311312c259421cf119aa584a82b4e524a5f8e919a41541019c8b2744188f0b121c47c2844e9c6474274b908f33c2e4b120236852ce32144e44b46d058a5a74976b48a88e52b62b641c41c8f3b54120a4349295126a4e51f08f11f2fd4708711e6789883956550456cb1a7229647486aa22a2b39c624a24a4d49d0ea51c38c4799e0a54148ea02b481dc438e94e459d512ec9108092a2c48289b85da0e2cc2843d9c61dd3b0bb15620c5990a16612a718892523b45d8b12f42c44a8891062fc43899156202728cd10a2752d514106568a516648c9b89d15626a2028293125a3b47915b03c9c69694552c5145c8b33a42b44488f93a6698e17a2c44a8bb0772845582c88394220a4d51f2864389196614220c584b31c6082a3e5797e3d88884888295e9c842992142a3882a121562c4bb23cd9)
(br 35
(k 9 17 0x9d0bf3642ce47c9d1b4430a9a0e4ac531671671e4e302ad6741cbb0a138caf2444a8f22fc3282fc910bf38c7528a19c15e5f8bd09917a718950e328410e5f8e347c6d0839422e44491f31c8b1073a44a8a13b41a50108736450cc70959070ad3a48706931cbb0870871412ed07141404af0ab1761563a4a598e2b81652b51c41c2ac5715a13554c870ad51c2b64396b4ad1f08738c8305710122c7196612227422418e4494a2ac3a4b908725410e45942838339015842246c88f96a5f9370bf2cc264439c63d88096b2b648c53447c9511f56ced16623e5f845d6738c254254cf19a2d2a385dace1c65f8a989da2e33d05091aa659c47c8321d430ad0a1912a488095f2ce5aca195b41c2bcbf0ed17651d3b13913941c5ad4128e50c5a4ad17e8f8b39c62c88094726210556ca3aa620aa18528e520a8f880a922963a51716b0873b457ca559d2923c0f24c88f142294294910ae22e21c2be4155141c14a839d25d8a98578a112221c8903f1b2528c39768f8508529052762b85255b57c07e4a9052765d852a2e2b643a020a11e42bc4c97e2fa45d6738c77)
(k 9 17 0x12a20a4b4a1111142b088893a0812ac5c8cd13aa0858821cf15349a884905504534e51111421475d53b1015248fa7212a17a47ca4aea2229a8478bf2ac2fd0554459cbc93b1350d5545490e3256888545372964151f08f0bb2542b48717e4150915b1da7887195b14147ce56c45e45d50d1751aa4156d29a10d5d549191494444e511f2f22cc5fa82c692224a08f3343c8b32944249105999a4b49d0e907952c4b57520a508439566382f438c5d8ee2582c4888962fc670660ae748890bf38c8b9011dc1da38c4b22247c8f0349422946720c19c1dc3b0830b11dc4b12a5781d4448ee2c4274bf1021023381dc750a12048f14c404b30770af167255071c62fc5982549120c0ee5785791e44841d5b10623e5f8b30bf38ca513a3d845c2991e2cc418672ac2968f94305ea862a240488a3e4184b5011625f84a84a97625a448b13a447ca121cb501dc40487254b514b12a528b104a906508438ce07610e29441c950ce4948308692a12a5084a90e0a6488ee57819cbf2ac1dc3396621a10120d1f11f2cc7189a8b592a5f8f620a1429c8be90113943457cbb2d44e52513925a528928bf51c8f36459c718b311e176748838e363c2acbf0950a114a6c8ee0ee2926c96212a3a48290a142544525611492c4bd1510b15242c4a12822ea8084797e96871847a6e50c598bf4ed45))))))
(br 154
(br 42
(k 8 14 0x12225ca68ab19e275370ab3d45545f93b1ea8f89b93b28421ca18a12564b8cf30e5dc6396628e658364cb19e9b86c86ca765f8908568b31627a96319a1263d56716710e958b796b16d59ca88a8ac65fa3e878285612760d94dc5089d5244dd2516150c3225f8cb47c2769b8a4a8a47ce30909452844e88f9764e4f5414242589390cb244204a48912865a8bc8c094217e3a4a88910af9d258a921426585e4a896a5849c9810b132d675142865899a2a65845b448b023c5672d62382b4ed12aaa8b0aa212d554748c625251d5f14725a1269c89c916515434ec2e4274b10ad484274a109d3342ac4aa7209d59c82921514f541c2fc294cd13a1223344e8b09b24a8a104ba5643c63867a6e51c286b3ac220a7188f9472fd63052a0a254294cb18150c414930952a2968bf5150d)
(k 9 21 0x11120c7196a12a16a719372bc2444a99608732cb104eade25c948cf2663b44a8e32cc434b90418cb43ca38a892d2428395a19643c51cc70ee0ee32c59abe12a41474a6e0ee2ec4b8af41c2a61da41a0e4ac2f87719612e7190e1661dc43883a8e15e4185a89738c2944a9b212238c21c831664e84388392a5dace1d819e3b88732ca18ad13721a718869060b13d42c455a72334a28afa7683a7e1961473d4418c750c598e32b61ea2a29d887ac62763b865aee31c5454710f4e51f04ba1e21ca3a560cf43cb38b3abe31d310c88b14b44b5230911eaa885884a8f225d210488f26586799a12a2853941c22c22c4b8991222945c8b31cc5a4a12469b8678cd09d26482a1a28e28e6785553b31e54c4ed7728e30e67a3e4a417e8f886a8e12e95890a6e25221d6743c3d42c4cb0eeaf84ed3709d9532fd1f1ea828668286a2962968b692219a0f64e8aa8ed2453b14548451c768e319e2e45d8a50952bd1d049a422fc828cd09759cf541c3b0cb1675a4a39211b25f9771ea20d1f1d223a9b9312860d91dc65a1a21a4dce305891d4e43d5210bb5145149d19a83a7e3887f06c97e17e26450a6e21c1c450a0e0fe41cb13c41e41225883f95a9c8589e21ea324589b23945a86c8b10fe5288690527525))
(br 77
(br 182
(k 9 15 0x8692910d172b58c199e9f887094a7ebb8c190528633d11162484a090511138d770d925a3643faaa2e56b0d90b938d830951832c4ed10533da74dc252b38b398ea984acb195325cbb8c72cec7820c93049afa4a4408ed21c11c418872ec4e44e5410bb4ac4aca0aa6c782864995320c559375dc08e4348312e2ee9b9c62b636495896a6e32c4995321e67a0e0d92fc3652d15b2ec67856c8698e2fc95a022ca20a33c96ab62c416a9596b2724b5011749690d2426784b4cf284515290cf32c588f50b316220e5d8bf364810d90c70c71fd011070891161dc3f98e19c74883ace414bb29450c2852b07912921d672ee19659c9704e5433d4c70d92561627aa0e4dced57c20a254cf1210a133c498ea2de4e82424b55b2ec89066902102c797d22224c4eaca0a114d4446599e2944996217d594515490933d45252d0a187f3d4335491534b4a28879264085289332d290f51392944e4cb1071434a4ad926126274508792ea2c45fa620cb4e432d31484162988b1a722751140456c4a4810a52fa4442223face415370394a54dc8892925c254a090612e3069ba7e71a2e1812c25451d0e521aa490128a2923345f945424174508cb0cd23c7490d4442868490d222a085090d0b11425a8808408a11b4f50588da2ec86ad21421ea5d82e96a1ea4e880aeea285a99a1162ec5a8b112a26e889b22024344054326e638838d917e222668cf43d2d0b11424353f03b53752c5d4244a891159c950a53a4294cd0a18c65045091720219a3a47698e5a88b94b26e41cb10e92022d4254d92fd390b10b14e42944497e1ea668529d217e1ea668d91422c47496a11e2044590f0812fccb4a547)
(br 168
(k 8 17 0xa510e80ab643407f3d52b1964cca492e2924ac9884ba1a9f84cc4ad5f2ee54ca192e878c190f0598ceb598f12b0598ce204f557ca986490f21c1763649693357c24d051dc43c86a22b387a832d5f1ea8288690559457d4118333c2cc2727aa9a4b441565282bb8bb90d44537050c9b9b28485f8cd434bb82fc2d4cd4356310d26ea28878bf1492aa40450cb3a562388091e7a8a58bf25674a8e286c192151d4328e3b48b31e0a3a8631aa611e9f92b08308f43caf89e28a40851c8b5544a8a28ee28a19a2e43b4793d422c3c89136440860d432544cc9b8ee32c4716b1da2a6408950bb0951027a8cb1b2238af8999063bace1762ac2d4cd0a54145fa1a25a12e998930a3a5a24d453a507)
(br 175
(br 122
(k 8 15 0x2c53314a3225d83f9b20bb1745287f1942c4a59213b456c808a189896b56c5141e5312d6808ba17e948d91330d91fc63a721ca908d91390ca5a92d4042023c84f17e22458a52272254aa8b1085414bb29415521d5b12941c9b9dacc856c430d94cc4e8948d91fc8128e1621dc56cbb1da09914a2e5551671b23b480ac220251cb0b162ce28a9090225a51c99af2238ba96945c4b84a8c631d470c70fe528a396208e4083f9daa18514b12522ac2c5471552ce2ad331211627688b85e22e3f8a39432ec8f02723ba4241458ab623c4b86388350c31c3b90e12140537285830a692140452c988b893159caa89b897484a506714d1dd6b0d90974a4810808ba4383385d87f21c4b9213b41624855516750c1b4a151d2b)
(k 9 20 0x15b137404294808525010fc5f9b210d594851011b24cc7712510d59405d41c52aca9c9212842c46790132c29422440a929483d88110e19c4e86484894224a908648bb0da908cf285391da3485d8b5ab63b83a4892142843ba1a133435651292663b4495470fe33ccb09c94a0ee508b32862fc9492521a6cb020809d241d3924a4358f1671434cc3b431d2955440549043977404a490d0bb0bb3a5070bb0bb3a44398ead8d497f33c31d474b41229c850c9992926e50850a4a4356509ca6e20a4a486a86494a99b21054dc770770a121ab28d94ac4ac9b89b939324928a2a5228a6789490251d4912b0bb0bb50d072fe4dca3a5a29214d4045d88799e36499a56c785052b24a4a4bb86795521c83882a6e51ccb58c594968b290725a5d89699e2c43b89b8a19450ee2cd2d4045e4aa8853b449450d37256162286a2a0e43420e3b96a6c88088094a4a4294d90d93244cced07f08e434809431d2a385599e65a3a03ba425d894aca1372942954317e6c85d94713aa486c87f32c144494a121a354cf0950d921c909da8483c9650a2a023b52107910d33c5d8ed2142c443ccf0770ba285010814a464a9215b2ec4dd0115b31c45c334c717e4e8cf1da96814a6399a4844a8528ee2c45f8673645dc3b56717733c505370ada024cd1732d31))
(k 8 13 0x19c2ca828528ed4753713f595052824a57718e0934a4a086553f2eec18bf41c17e83aa620e43824c4b4d921d0f0a48814dc9f89b9da24c61d0f33c3025e52d095a66494b4b067a9632824b84ba1204712e7a90f21a27248509161475870951710b160c630b122c22ccd18e9b85c89d1292c4bf51c09e09ea2a4221c74a8e9892660c5d84050538c4945fab62c6514a3a6628e588514cd4a54910f16a2ec5c8d2a48bf06951c5149894728443c4a87f12e4dc348bf2942045294b21e24c33547215650a511210152cc3899a1e2fc93129266588c38b51624dce309333c2554732c1ca112908929552d4a50998a5a525a88924c4dc394a55943942662eca54846689083c8935d41e4a5095224484a12d57d04492b604999632ea495473d517))))
(br 161
(br 56
(k 9 19 0x2e4c712e244428a123c398398fe22e25cbf1662ec21e8b87a92d2ca5f8c710f22e8397716517e4b92612e38c4a4c39412ca5dc9326e65820ea992612ebba3e09723a5889097210a568a993b17e5049d0a9b0e10f54c54cbf41c2c4971662aa28a8285e9313d421e585014ec20c5faca52d170a131c9312b2a60bf24c33a8a4e4908cd2e2478bb45c45d7709331c17a8b91f1ea3f8434591651c6318c71964b94a06322e478748b122c1724092e1c62fcb34dda10b314a38c5884e9b222e3643650f20e49898871a8a5089894514a5e824472850a02a28498b13341072b44b9268e8488791392545889d0bb282728cd29565165117484a89310a515a9485289d162334309121628e8949012e2514929213942c44389094a65847880906a99eabe8428a10e313345ccb1454045044fcbbaca22e9892d16554c930959626c8a9a3e14521e31c8f8d960c74838ca52445da766484391d08341c8793719e50420c4e8a11620ce21ccb16628247abe08f1169b8c72ce11e83a7616743c41aa67685d82ec8b19956c3656f09698e90a0e5c431d0f0909da364718bf4dc2769b96f21e5985bc49a0ea98638bf4fc0bebb95310757cc3883a1e31c2ed3f21c1392b6b29c6242364b107aa962e2a28a2a72365291212ed1748c0cb11cad12623c9189706329418c4987a8b921c57cbea5247492ace13a23e4889711f1fc4b50f1b25f84188711e25c2949d17e668838b92562fce9024c4b8832944acb495a12a294bd3d420c4baee12515a44a122a624c5289747425cb948415143c6ca5a5a44b4aaa422a22da91a3a1164b46c84599a658a89015945b46691d4e458d252c547)
(br 49
(k 9 16 0x1fcad16640438c8905a92a2b4cf08b08b41cb10b12ec12a5a88f1222ccd905699e1172d4e316610f2d4d90f524a3642cd292743a4bb0f51965884e8f508914552496a5238c4a53b17621e134b10b51626c84886795a65b424081a4ad16212e484b911610e25c950bd04b9627a85893a122334848449ea1629c95a4a49693919a1024a92117a7a96a4784b8b9097484589c61721012243d4bb165274ad0d597f172c58334f530e4e56d2ee58cb520c21c5685a92a10e1fcb113b0b53d48f32d4703f88f2c4448831720e32023487190a32cad12e6482d428e5a90e4dc8392a2e423c2ea4897a2d4254f51072142124899656841c8790e20c3c89daea2bea587a9624e8879372cced10f02b8b545c9b8c723c066478225054cc6708f38c2541ca4a9213d45e8b925c0cd204224f512a4844291e1ea6584b9c6a38478cd08f2c22245725621e2762ba0e16252c4b8c738c8b0e90be38cbb10112a2729087a9620ca4484b9c61b20fc4285a9ea54cb31fc0cb11d472ee13a8b8112428bd3a4671330ce478224d90ce3d47f0410a3a423c8a3901254748a9a0e2b89720ca5)
(k 9 20 0x166a48589b20d2478909c628e364bf0ad17e8f85f8a5a6221c828a28e516658852939484f5099242254639052945a9b22044385246c9c63a4438d22424786c97e0bf18e4ad472a65dd1f16211626e119670239168f82e84596247838c8b11e2c44b96712c21c531474ac14a909067a91224c2245a899166112589961962944b848844895162274d909548472b021662e4584a5424364528d209526e2fc589b22e44ea8a1b2514850718bf36456865a8e498274d916a5447286c8bb4242c4408c90b12664a49351549177054cad4248715312131c95a8e8f8588a385894d45c4392a0b1302a993a1622cc9706909d2c4ad0b113a5c9ea2a84a4bf0ad32c21c529b217ea48b13c41224a82e8489091e256a8e0bb1e44889528e4a46ca460ba4b86c89124c32c5f8ad0569262528f8959b24188f2641325f9212e42244c48f08f0bc1265f8ca28e658532c445c2449324647c47d372cc2d43c4ad1627683a46512a1d25688f172122448418b33d45f85c96712a4dc4dd232ee31ce30419772251f294bd)))
(br 63
(k 9 12 0x2a622232d771312ee504504a493921c59c95ad68f8998b596747c2fd530bf18f47d2b25c0fcd1822d05296485771212ee2468294d12117e8896629221a415a3282445830535091833d511165415672569b82fc2322c74b4620c2aa2527a97522d1f10d26e47ccb04999647c47c94865ad25f84f08f12e3188359c4a48faa61292fc5551f28a23e7a9370b532d2b51c1625e8479b216211e908e962c0461b23bb167a84b8ad14c33c808b39764a92a6c85e9d248483097117296419ea20220caa8b5962a484b88314d2b0970ed22e2a2405494ac5256109b94a584b388b96326e959b22c6474ad04aa2e31e26652ace14aad8808d91744aced2467a9662624949c9370809471a5490b326e4c492962475171173249187aa6e0b24384aa8e6c82582652915a25658a8e1b22c52314a5e82c4d91022945247aa023b97e10e4dc5992b0bf1da4a42650105f8b1244648ceb389584796aa382fcb528e3249732d5f)
(k 9 13 0xbf8e30c91c64b8b6a5656c5f8b11064b92eaa9962cd970b31eaad8bf57c25c5fa1e26612e9584b9ea16b176808ee0ee8688783baa69888092b21c474889312569face15520a4b8aa8f54445dd290ad54c1567aa7626620a4b9532763b8c78970975dc54c8720a4a56747c23c2fc9d8b388f32da30bf4fcf51d2aa90d05ea1a7184ed9d10f0a67a829a5a1ea2fc58d2d5c45545f92d13925a7a92a8f822c7a88e17c33884848ada5145892e1212bc488b121d2b51c1d2485771712da1da848b89ea21a67a2221aaf82955f0c9595050b88ad2cc4848b1921dd3b02f5672c22fc8f0e31ec334589210ce2fc8b0bf28a95a8e222434a28b2a0a91a6e1051d2a289497e10e484b909d2bc5682ec74a8a47cb112312358c48d4512d57c24cf526ead83c8e93b419a318b11d21ea14a488b20b28f89592d23e324438b15a418d330b1246295211332424095614a0c24284299e2949119e0bab49332bc2ce879260b15544756721a6586788512647d5308f08711e3285913925a8f85889e2a651cafa567a8918bb3641d29188112e57c5888f95a24c7725507)))))))))
(br 85
(br 89
(br 77
(k 8 15 0x10d45c7791929e53d5b12f404949331de464c713109e19e3f8673dc2846c84e8568e533c474569050ce6c90a0e24996e12f3dc338c75241b20d68090a4e43987f3d42744047f10124c514f70338fe18e498f7364364a08338d91eea286ca9e5447a8934cca512b0d911c398970b112617e266639b212b5248489333c9108ba5694824c96a9e18e0fe0d69499e238668cf1ccad0498cd1b24892d0bf474334ad3dc810a10911a6a28b51731a647485139202968509aa10a2424998e16231cb39173d4254639b27689589113908b99a4886716212219c95098a665aa9a3945b426223d4d16aaf92f26e8084dcd927217e4885f90119e9384882145b8e68099a8684e87308f214958b393729e2dc9791706b49c670a790a72a5a07307f4e45aa022424c4ed15115f535333d43b4524a6a0224e4044b8cf16ea8893aa62a259ca98638b716233d4f14f4bd3347511)
(br 102
(k 9 20 0x2fc2be2b8f719e9b84891926a538948f725c25c6787baa68f8af8d345c22c9b90aa4a324d44d4f708513c2f8b388e1ee2b829d5f26a9b87ba46398404498d9052a02548be4ccafa2e23e404c767c45c14eaf8f70911a6215170f712e4dd1911126e25d351cc370831161c417ccb08d26a398475353642b48111921417c8c926262464ad9ea0934049a93947d7711f1b2111244408b507124c1cd4525c47cc70c726e4cc524f712e2388f8cf18e2785148d088abe1352452325e8c94e16b25c25d7709591f25c29d194bc29c4716b31c4649aa6e1528b8beb184188895f07b926b584999e8c88290218e3dca50c70a294e8c8d948c20a48d6d22257c8d0a712614a388a29372348e88eaee2e2b388c88d3dc1268888125d5113312948c409a6a789a853ade2924dc8c88b9268081b2b7a6e33c5fc9b89c91d53c8c94ea88af8c6a9e94888853cd30e5464a714929e6391726a99840456a0a5348c8a913914e9aa3e9d8b18850b90932a54f14f1ec3585f0851cc27420c9310a2128f8e213a33c4989995a4748113910a0f6808222428b22049d15224c0d21c430916418a68f526a569b25b88b92d048a22678b1048848a1a07a8a648a72888b7404405290cf2a23dc2dc42a02a284784785f26a4888309129c5b8388ae8f8488cf08b2022d641a3e13a2a52908529cc705691e12a3588110d0d64d4a289a8712469c89c91e4884886b474444918a516e4248336527)
(br 122
(k 9 16 0x2ee4454f266af92f1331cc808a7a3e0731ac1ccb111f415630808d247c0c642a5e12157c3731c1fc0fe97ac62324d47306712623239a9e29e11f53c39a5e57c9759c0ea4a86c8911112ce404951cc5ac978d626a364729621422045888e972908a793914f4bc9aa0a5381549313a0aa2e4ed1451cc3b55b1053645d41a54d09cabea2a0213a3446caa208553c2746c8e68f96e0a956c58cb70ef0a92c4524a297e2c6979214a44c44ac5893112ab18908e67681fca296357c5489596e8081fc734cd170535330914d49ca3e15351495a2e1252928b863a3e1d447cb18ef20d4b08bade918a9848a9a2a2534a28e62541cc8d0b114d2a28092914b47c47d332923f89991f0994aca4902978172538814bc2b95312e1da6384187f1b25b84bd711054e472aee1512d47289d44429c6ca46a78be23224c999351a61da2c494888a024b8570670ed266488a88d94744a4e508d404a70ef47c48453cd310157c9a8a961c4d43949d13310a1d57911f364296359da4a4c70ef1524cd174ec52c828bf0a793a2d51f07293a47c7f04c8912fc408950951ac4e505105214d90470a52d61165ba722d50114f151444515232c527)
(k 9 19 0x92948948678d623e5f8fe0d62fc8298e116274d904e8fe2541fcbf0b717e3bcd91cc2044a4a111d2a5210869b247c5453b10d23e4643648fa921ee47c6c90a14e9d9022f40723394227236458a460d64e44a92f0cf4d45fa224043c49c8ba8679260bd464ed12b2c614cb89392d4162ba8954454d0b52a209556c93951202ba824d753dc444bf434d91da3dc538bf0cb4641b25fa2e33c9390151458ca98d31da15a40a4a2a63445f87119e49c9297f15a445350a6a22404e54c40cf535750d92a2a28e524a1b224d0504ec8b92aba9453b5091731024d44985e8ad1114ac63895996b183f9351262f4bf0a8a223645689893733c444bd0bd2225f8e62f25144355120293859c8289a99ea88b19355bc272499353dc4450152426ab78ed2a24cc5cc5fa620a680a761da2665885889297e414939b217a7b88499ea7848c2fd35364498cf20268a3a488999510779b21fd4f0a7a427692920a4344151f0a718e49d010750ed1b24a8538951da4a51d09515247d210d90c7245050769962f49489d3a4650bd0953646589090531c4d4932b436412747c505012450534407359c978ce12a5b85ba420a8a5e514a989e0e64a94e1b28b88b8bd3a4405274ac19424432a3a2be658244bd24e9586595a7b82569393925e3f89683993a23a3fa022023a88f9014a418e4892625a071244bd23e7b97e5284d4a70d11170852d4978734ac122678a71d46b12b3a44443aa422561d47896223229216e5e83f9022952b3dc4444bd332523a416e5e8a53dc444ed1628e82f46b1d23dc83119394b9))))
(br 105
(br 128
(k 7 13 0x24e2ce5148719a08719aa799a1cc9f8872dca707a8d6335370af41c4785390722e4d88384d89f92b4dc83835942b585096e1420851ad6b126136a9843a564eca70488b749c59c5b9ea4ec8912c29c2d49112712129c5a88f3d42d4af0958e910e5a88baa64d895962768a5850a764fc0c64ec52d172d4484a13b4cb06b0b12bc8e8f50913a42142452b09112e234cb09123ccd04f0b50b125c538da3a49b09d08f244508b521d11)
(k 9 17 0x4984c56711926242495145262749da1d21964449d92520a9994e28a4c4b10929da2c5170a709b4dc4799e22249c9885b8cd15329c33445d312c4334f529e99a8a1ac4bcf509d212508b3a42334588e91174c42849894e948334a70b51272e4434cd14542449c509090914c4af1aca788889890d1452848110d1d49b33c49c438358872dc4c4b50284488d69385b9ea10e5eace12a5149099617a28426d312c445c514a510e749da95882841c930a514ea28838a73d458853a6214e2c4cd4cc2a44ad210448d65a8a28f516a3f8cd07f16a5389d94f19a5885a9d29484c44aca11ac424a713623ccf05154b09149d0d262484244b1044a4e4ec9892b29e1964d89590e1227aace15e4c4a29d276a7226228a08890a57a5653c2bc49a0e26ccf1210b15e412a35a1a196749da1d213627e35a0e4c46592b4a426c8b84349b1d295895a9e2be5449f99699a3a22e1ea838b709b0b91961d21d24d92753c8907aace95a520892d49d1291322842dc408a50a12529a97207f1225dcafa666587489510e5a94e2ce24c7489589b4c42e4a12c42224d82053129c748a10b141c4799e72817d270a125e2dc908e94ac4394f12123c15e24e95899a8a3d46b27653c2bca791eb383bc49d671ac4385329e23d5b13f0ef27e749171454ac23c938938f511e2bc9529e28a74ace073212a291d0930fe23cf5049a9e4fca895e908748a10a12e4b108f2ce2ce9591721d0715b15b25a778448a148429e4289d12a222529311734ece90a125e49d2b15325e4ed6713b1ea828bc8969d259c8729cbb))
(br 145
(k 9 16 0x2fc295054dc4184fd3732c252a78cb3d4484a58939ee12218e5d9292fc2fd1d41c192839250bf474ef12526a5147aa3209099ac685f8fe2d42c51951476883a5a494c90950b120aa88a293b3dc910afa0e116a78a290925a9389da2e54c9f97624a10749cf714f24e949373942a610ead854a76839490b2a0e8489da4a20e668949ea9c87b8b095b2a6bb853abe45d3323c0a551493a6e1453bc82a4a1274154f076925272525372528484e4a51524d4514af9354ec5c890a1216231c31ce549d0702ed4f29c9b9171de26621c588e541cf52841172c4584d91ee4a4ef08f11d3bc66a9e26eb985b8479624dc22e478b94844189b99a4bc7bab625a5d49081fcd94bc13cef1192c47b94e15f20c7797322e4dc0c72ed4f0c72a6939170399229bab61b2b783649296528a8b96f26e7b877aa224e16e49d4f22e9497e0fe18e8c91726a5449b9969885443dce523a20e9c92223253c7793720ea286395110e23a5f88e9969d8a88ef1392669b854d071ca32d4524a0ca2fc9495115a53c53a62528a28a49ca2d4245350bd2a4a89722522749b84291929c2fc4988f14e464f7334e910708b99623c53d074cc4e820d4f20e25e3a466ab61762fd51196538254828a799a19a9b94e15114e1065b92753c4d45b91724eb997e11d11d544bf25e778ad95127e4dc579966c8a88af282424988489d21964dd1d3b50d)
(br 153
(br 140
(k 8 15 0x244549515949687292d1755049516209b504f72764853125e0c624254531026d2f2ca06a936ba96557c9da9eb3859d3b2ee4c53f13119e3dc9a96b4acaf0f112526a9088fac625a989451413dc25aa7a5e5c8b5a769fad64ad4509339450585049a76505752fa292514c916e0935150d1632a24a458d4113b515051510b74b4a0896a623949da221074ec41c72a8a4ad3533415b47c47c6b29e1ca3348f0cd26d670b3abe958658a2abe4bca498e4dcf5)
(br 168
(k 8 14 0xb585d8911ea8291116b4743d55f0a493121a5387a8531062dd1f1ee2024ed0754c16b29cb72be54cbd15f2224bc29e8089694f2be868f513b4c4a7067a9e478bf9490f516b33464ace1774ed4f41c20abba6e31897823a8690157c5ba1a80abe4bc57c7aa224d44358329d670a747c21a53866a3ea982e458d8f434a9853cc916e809ee4dc4f0cd10121aa28bb95e29e47c1ad074ec22253c65a1a8e8538809364dd314fc5ac8f9370cd6540f541d6b096ad626c94acea28b5ac6097334cf0b107499158ccd57c434b3a9e09512e48466859c9b29d5f2a68e854ca712e3dd310af08ea1a16757ca9a02668404cd4c447498a422c653cf72dd2b)
(k 9 20 0x26e434cd12a3dc3dc668c88f74c51725e4d8a705ad312d24e55b59c12f25a5f50d26c9b88353c1363dc534cd09899a0d61cc419eead8b4ace8b94f4ac53d1f1450af4c416e1aca6a3a22e59c4181accd2ce5ba620d67aa564ec0cd2429896e23c9ba9e17325a528cd066a8a234969b20967a8968a7a6229e9c93f4444053b29c2227a85851d08f2f2a68295015149291a08091e25ca519214a579526588e8b397f4b4bc97d2c2a989f9674744753917512d4ad414c45053705d55b45c4c53708b92a22e669214ad4d0cb51429a98937272514f524a1312821eea2a6e23c4dd7f08f58414531ca991727e26e908b11ee988a99ea28a50ab615b514e9096825d4d33490a6229a8e8e94ad01054ce918e808a104f2e2664589530b298e748f72429888eace07332e5b8a126e59d2b53c9b045c9b19629c5144ac53aa6b38a54c42bc196989364dc539ee2e459c3dccb2568e8a9826c6494aa28b925a58ce90b3936136748c725629c63cf711116e3dc8353c09b4b54f1735152f12b14e2822ea98936262b081cc9b14e32d45165282584a909b28a2a5393350d57c3a45288386694e868b3a560d2284b9025c54d1f434cd11f29c65ac61ee54c5cc5ca925841ac639692ca2ce5246329a2c29f866aa6838838b919692a762b61ca28a9d92b09cacea48b3aa68395f25e7a857d2b1672566592547535)))
(br 169
(br 65
(k 9 15 0x24c5a97a20e59d1f14e1528085a880ace6c89498e20211c9293511e47cbb404c921c768c949c8b9b21b224caf0ed2d421cd502b9b2688a286d23e2d4b708088749c8b9764a8988ada5626229e6388f4046bd1705da56b384c5891311311044053957c9f8968b521ca71091315b47aa3e10e47c808c941c47d3548453c25a5e50149c5e495a3a24e838f50939b20fe808d92024883f93a6388091715c364b7167322484a74c424e8091712741c8f0a515e2e44b4f512741d1f03655f29c24d1720e2dc8fa1a5f823c8393f4045345353f26229a5b5410d94d44044392118e96a3e10e2dc2ca5a8f93527e4382798e6c847c8727423431c9d16e2bab615226a8f88f96e0dc2dc57096a3e4d4c724c29e8888d0d126c5b8328690b21223188d3642351f29c4c42a50125647c83a5266831d1d11d41c31c6493620e5791f1452e410a24c9a8c22745390725266829d014c4136ada2e74857857a620c0a6a23ca292223a49809e4895e1fc8f94525a5297e1da4c45f9720b528a5288717e2bcb709126a6c84e4a88d910721d27242165244729514c45444d5311b2484a51312e4272489512422144052d0fe26a6ca3a038a56528b3a4e256488bf2e62e5453242a41526489311a478b725612b364388912942dd2912b10d2dc5790714f23c63334f7)
(br 73
(k 8 15 0x23c09792929c8d53c8fada0f50e28faa211f21a5f8a74d45448f94f16123e9aa0e29215ea788f23e1ee988f517542453d073bc1ee2ee2fa3e0e25f847ca797e31c3dc8f22eb68474a4a7608d4ec54a822020e2a8a72838a51ea5148ea0e17eb3883a924c441d0d4d441c2a27b94f25e4e49a91a538538bf13123e7a84c51f5449a96e09ca1a5787490707315e86a3a10d475451073d48f897a1277ae610153c4244245341c9a8b71311313d421d4529e2bcbf0968bb3d410e7a9225b4a28a511e16e2c47493918e989093bc5149c8215312127793510921c5b94ead84a4ef12929c4a433c538bf4c445d0116753c45c86aeeb689885aa1aa889c92919e838588b5192284870a11de1de9887f0ef2b64044054f20eb698e2720bf5cc77a6256cb38a12dc9b)
(br 57
(k 8 15 0x1011aa19a5b85695f0d111d33c648d54d414c4e4cf16f3446488f9aa4055110519217c7b88f9623fa0e0462624344953523e3f897ae61310463f97357c4d48f88e04640419aada1a47c262908668a140453c80a5e0aface8092523e438988cd3dd731734acb729c29441c4682b88d11d1ea8394aa881c55120441cc908d44441c8f8fe1311fc3d57911a4355f08eace434434cd1ea47c275312dc47c47d0711f1e24acf714e13a5ba6a5f857a2e95853ab62ca5f54f1870bf19aa785fa56868434434d929d770484c953c4712b21a4b83250d22eb38868af41c544579d215a3345f9012dc2dca126c29c8f8648bb1aa2528ba5e0d1364768294d932459cbb20e4a86c8a8a1a56c41cb3a525f8364bf17a26257896972172948a892b25a2566c94a1225d9ee272122a28b53a4ef)
(k 9 16 0x2022a43d4a493125a1fca893529c60c678f713529c2946491e8384a85704892e7b83d94e23c3dc7f3bc23c3b4808f74c42a4e92022dcbb92711e538f71012ec23c5f59c3dd0d0e90cf17c1ee648ed19e47847a1a8384b8e921a1da3dc8f3bd73063a9e162778538ef4a42ce869b229224e88885404838a78c48af24e9888391e2e68699e4d85b8a799e4342c466a4e3a4b39071763dc3dc4d9de03a9361ee1fa62434a71311de3fa560a22a45a87a9a236449cbb0e9152284c725a1ee41cbf053c4d8ef29da710e1de56d870bb14e2fc2ed5112d2c421c4d8b994e23c95a021514342ed4d47d2744423c80850857d7723c33c9b2a419e29c9b0af41c630d11c426c83aa211629c5f9222fcb98a79524042a51f23c958478478c631d070a921c344434a726d271310f7434968851aa4943647ba8a7799213612a19257a0e20e5884b8389d252c52c74a0e2c5772420853a44898e29619258a4e14541c4e49891d244f73b422c2c67b8648bb15a93a3e21a0912351f0c65385f829d2715e45ab615a31c9705f4ac2445a84ba1a7785091f1ee4382bc5fa1a0d27484394215e6691f0873d5074d453))))
(br 73
(br 185
(k 9 16 0x5398f18e4c447c53a7e27e8e890890a7e1ee9c931090a821eea0a424755108f94e29ab38c74e48d08329e23e2f88f2a42424c4af1ea14e66a3227e29eb38f726d6b0a717e2b6839670cd2b658d1f4d44e4ad82c5774fc9a9de23e29c26231c53a9e2ce15e8fa7e26a29e909deb589f84da9e29ea091d14f29c9a88491d3bd770731165f96e11e484a086725a52c4c4a91491529c89c826d315b53f0a4ada4684345fab65b8ef45c0ce0be438b693529a638a69de8f96f0a70c63bca494527e58831d311493d43bd0d0ef17756d4f3642eead91f33c28a5b8630a74fc29e4d98e09b14a18cc727e2356d0638af47d194043bcf70b70cb17e1962fada3bd174bc29a4451f23a514a48c793f28a45d010b38d64c45b42d49547c47c839421672ec6491e54831d4f10120e18e8f9524c4a28e2047a0e20e8f9314fc7b82450714e4587488f26231aa208faa28388f8f514eb39492629a89f818d0114d47d670a731c334cb05aa0283a321671ee53d0713952453c7baf25bc1eea49b21ee3a5510af1d231d19084a9a31d1f3bd3b)
(k 9 18 0x16f0988b6b1e2fd4f11618f16ea7ace15e2d2a79deb585acb3a5219e9a853ca519a4252114f03f26d1d4fc0a6aea4d98e1015348cb1e4749b14918c2da4d8a6a796f0a74fc10d3648e92926d671410af2b69f94f2fc2ec04f31c9b0fe15c53ca715b1ccd911d4a47b8a795b21cef4bc4fc16e202464c711d1cab388ca7e4d84d8a61362528c94ea78a68b497f53c53c4da5e2625fc86aa2778a0a0e32d770ef20e12925e4b4a287f262b68579313bc5bab68b85dcef14f18e658779191ac5fc32d4f29c31c7b8298ef53cbf14f14223c4fcb09771ac1ace941d3b0358cf47c18e3a45f86712e29c7bad6a79672b60b747d7709b23e56c18f53c9b2321ac31ead9962325f89696d29a8f865a6a638ad9511ee4648f8a895b4c4ef09b0f73bc631292a223e9a8a8a72202a2825ccb53431c5353127229a66ab6b3a5e1312fc26c86860472a8220c2bcba92f10615ab3a9a98896a92ada2e1492ce778a494e2a24d4cb1510ef4bd1918f1ee09132d6706b31c534ef10526a2d55147d3b58c56c56ccd09b11f2b6525091092bc5b5774fc1ac8690913632cadac61672eead8a6a3e4e4f50a4a7e8e856c8c90d4fc678f75142028e8ad91d43431d1f11f4245248f9de0d943480a8a0c62848f8c71de7aa5e20e20231e2fea48a68b559d070f54646b13509aa92b38a92a220e59d7f232658a687b84fc8d1ac334cb5b429a669494640aaa4a6a3bd1f4ed83))
(br 65
(br 185
(k 9 16 0x10d0bb53c334a0a3e23ead87baca4744c4a710d4d441c41d671d21670c917e86a9e7b8939311d2958c74e4f722c959270bb2249f87498e4455b0f516e32e5dccd11d222514a7ace21c2ec959830bf59ca795b49c3bcf736459c4d48686ca225f8cd083a7e4ac871d21927b93a0d659c4d4d90d921c444cd1d23dca70b390e1424c4bb96748410e74a0e20e465270958b52dc93821c939222d50725421a9c945262534f73b42dc3251d0b72425ba56ca8539363d416e988f50e41844fd1d3b44e43d52b2347285b8c949c20ea092b11d4fca509389893f29c29d4f3344a8b38a0b1a24e6c97e18e74a2280abe2621725388394216726295898a7e2bc31d4f2fc2bc2bcbf2ee358404a290d14536463abe9385a898880ace5d92b404a795b2dc49c8910115e4e86496717a768a091d26a17a76a0e0bf19cd92544045dca78ae27e49c6b52c17e938c70bb898a4e8094e41c2dd4f05720e23c53ab66682928e95e31ce9167077a962f8b395e14d4fd770a0a96545270a696e49c66a9e8fad62b61222bcbf15b25459c87242167142a595b26220e9f9da1b25948686cace3a489074ab65945f93a05ba622fd5b23a3d50111d25a4849c893a9216e2fc93a6216e325413dd17)
(k 8 17 0x33429d4f1274c46690d4ac7487490e1962ca53cbf31d5f0a1053a569886395f49cb70afa961b25f8e93bc5246c9ee0bb0cb1de09289e98a9e7babe4ac4385d8f72dc3347b8ef49d8f0989273bd7714b59c24e7b8a5893a925f829a8092959c5f9491ee0d93dc5f9295041b269c59d291ac59d01127434364f752c2d4e94ad1703589392a14d4c5670c91b27b8a097e13674a2e4d4a7ab60cd019d8f49c3f0cba524d4b70e917e639775ad1f0ef24e47c0f531d1f0af4fc23a57ace58c19a5456712d2525349c96747c23e3b46c92a778778b72fd275ac24e4584e4a896d2125153f12731d6b56c2127787798e18e8385788e8494d926d6710141c4348caee9f8638bc85f88099a63a0e27e868a48bf0bf0c93dc768668bf4050d1494642fd2508525a2a29f8bd18e83ace9384045453f11126aa4a4e63c31a3949c90159c74a8a177334a28af22c2526684fccd404c714921a848534c73d55b57d83))
(br 177
(k 9 20 0x26e2a22763346c8cb4d51f0cb2b626c59cf72be1762ce26d2f53c5453711913b232b3859d694d43fa3e278af97e17e29e5395f22c1674c45b8bf2925155b067ada9b89babe8b88884baea5ac434cd09ab4e7481f9ee2be3dd8f10e0f74c4b70b70d661c538f747cb383dc6ca825448e8f50bb534405451511515b4af94126a528c78be9ea94a5e0978a11d23dc4726c2dcb485b9b2b393714d0cd2dc5f09b5240be46859c6b2dd45046ada262af97e8ba5611712d47d2f0a521c324e91512fc17a4ed450bf1452f4649221fca8848a727b84ecf71452f42d47b90e22e749da13b26e5f898a2e22e4c45e8a53dc28a8b93b59c2ec56d174bc45c45d2f11f21d11364ef0238f72fe9392f16e14b2929384b95212a5b8e945c4bd37069d4d32e51517111545670e9054b2e4b93724e2dd5f16907526a4a89b9271ee45c912bc26234e97a563a41ac958e90489d2af8959eea28958569d2a484653b24e544958948a89b297ace202256af85cd01444768f712f4a45ccaf96e2f24bc7499e5ad4f29c2229784350525e1113354f04a55f214a49113a42e66694e63882a2e2de2928b9512de25c9128a678a729e10a7b8578cf43433c1da33c910a736531162af86c9111ea978cb8f722e74a562a24a4768a4a2e3dd6726c1ac7b8a70539b231c59d2911140426a5387f3dd2f14f26e6780febf874a9e639371eeaf99625e0c912aa585ba5e25a6388b8fe6c8a48a48853245785c8a52f44d8d93dc17a7b9173a43a45452f13b1b27b94e06ca62b789aaa2588c1865c6b0fea58888bd3a4588364af28a4ecf71451ee262a696f45ced3bc63)
(k 9 17 0x4450d1da3a432c41c45cbf2561eeb38d6af853d6b27e8f8488bf0be47ca5098853abe8084dc6cabe59c2da66a2e888f70a70ad3dc810d90d629cc91170a0abe959da0974fc7b84453f29c45caf9794dccf26c41d3f3b53b192309671072e432d5f16715f4dd1111128a4752b13f080a7e4acb3abe5dc9b0b491132c2623dd5f26c6311f22223e8291d11d59c7488e8d943420486a8a4684d86592e26253845a0e1028f99ea889f8534978d69595b28a26eaf83593123a5155110519aa78a2859d4557c18c4455f1164fd4f098a3a47c958a7a22a894e14e274262459b247cbf0649b2262678868634043646726cb70bf0bf0bf4dc4dc5ba566c89b8b392b1963a55113756cb11da12e6781eaa88c65387a8a8a3a5dc4e53b19e8389892f26e5049f8b6a720bf4e53b1392eeada3e9a82dcb91da2d46782a276ae2489450a72ce41cbb05b9769f85dc6314522cb393f13b262a88a289b4b42e52132441c59c6b1361ea8fa0223e2d659cf509714e23eb38a69ee989691375152b464364242768d92841b2bca5e23a28a509ee29e3647b97e0c917e7b8a70a12ed670a28b73dc8b87b97e4bc5da1a1da3dc978bf22e748a69091673d49795b47cef)))))))))
(br 101
(br 103
(k 9 16 0x2342827492f166b98910b489116a318b358c12e8f8459427186ccaf896998b9851d3f0ee71848a66284244e913726a59a76579450bb0ee1ee5689492f29c57c97a6e14e4981996a49aee4d47714361c4d45dd6529a8784ec3b89b52c1663ba5e9b80cd7725e4d49d85149aa96499333dc26658c770ce0ee5988892f0810ea2853529c1cc204b32667babe4884a8588e32444284a8789224cc752bc2444d4ad152394a28a592f1262969f96a4841d49b25c534a18569651762ca5893609b5b426d4356c2a4af45d311751631475b453c932a43a4324a396252c51d6329ea18494a95a429c548771660f72cc7f0a750c4b93357c5e498945286a8846882a8628e5882394e2be7490e2562ec3690710e20e54a6a04ad0d2345993357c23438d475b452c7193316616a4b54927e9a88384aa1a4c5512bc25454858831a8e06321cc904722e5d83f95214e76a860af8d264a621433242c4a91431cc999d20775cc45d0f24c9b4744841923589892124c3c9520e52a52f16d12682825631ac6af85988295a2ca488bd54509)
(br 73
(br 139
(k 9 18 0x80aaa514ad90702faaa56cf521212f5cc9f8a2a961d24c48326c4049899a09b4a41ea8091d2942fc9b60c17e2c45aa02b9894a46112404e355426d6109119a162142b9936a4826ccd3a4294aa8b113612291a0e0a533426d1d2124b491a1a2e617eada622620be4a4f521221a4c4cd1552024c44b15513117c7482f93b12e20d0103baaa8690729438c6389490643c9b2a56d0e50be1674a452d77262484f50f512c17cbb87295b4c414b3dc58aee1c62eeb085aaca2fa8a5283a44a8b15dd1d05f16211e1b8c712e668909450d93d4588a59230b5514588c60ad1c4cd21c38c294711762525482b45f3b50917309719a4698728a1392350f16a21e25d691cc5dc48d6517f2cab98b4b0e28a2fe5a58317f5943a5616844e54717359d3b08307aafe0cc87056a623d46694514a2a45898708352c5f0a519c2c48f14d2e230ead89994717d0f26c294a388d1362d4514669313dc6c89d8f528a4c4b29622462ca9894556c26c295450bd394668b54a4bf50c4244344ccbf8e355474890a864c42ec50c8759c2f8514e32524c4bf294262528a126c2949d95210e1cc9888e8670ee4d898898aaa5289883986729443a8a12226252a762624cc3b901334b50368772624d85149117c2868e92f1cc1dd3b149286404488809072cea290e20e4749d8aaa6252821c3ba0250ccd2c4d3)
(br 157
(k 9 17 0x668a92121092a4a89071c421d190989161315fc52d0723e9a861c7728e41d190a72cc13547c712e641ca78554a5154c708f92e1dc296a797314b47cc70773dc15cc7a0e29e5fd472a5b313119a0ca2448f8e926215a2f44fcb15444fc27e58a6a26a52ada13f54441cb115a3b87a8b14647111931c3a48f20e3a4a523e4640ee5a8e514a9889f91912c294690e542426a2625892223c349ea11611eb991f2ce4fc6399a548561220ee528528f50f51caaa8e923e9a8809353344d49f96728a7aaaa18e5545996706d23a80a9e3a43d46ca9210f27eaa8bc98e1c6b3a0e47c15c244b13356d11d0ad09f9ea58aaa23c1dc5548b294748b323e3355123429c5fcc728e41c46431d0f2ce27e43c51d675b4a790752c5fc4c50f4d440436e3650f2a4b38538872ce41d350874657314f2321dc14e7a91a4d45550748c51c5cca7aee3dc91848d5541c9faa23185f880ace12e31d472462ce2781ea2b86b51cbf8d943c1d216a6698e21c6311f0910a743d4714525c5f85098e28a7b9162ee59a8604ca7e2c5011472aa1328093559c23d4914214a74823d3f46459ca78b9a5e15c4ba620bd1552c57717727ec3858a9e59c770ed50cd3)
(k 9 18 0x98858aaa27ea59432b6bb8bbac62b612c4d56331c0651dca1b6e23217a2664c571252bb9660f529c29d194fc20a3b8ae2ee2ca8c98e18e1ea8cb1ea7853cf51434648705dcb194a52c43a8a0a129424252aaaa785f92129e52d091553d5070d596953c8f8438ae1362465e8f52022da86b1e17a2c5191314d57702b49b52cf705296a0e65e92e3b85558b18c5384c57309892233417cf525c264528ee12e48c53ca929cb309b10e316316aa88726225d77099aee5245b50123214e4d87690121c988439011192025389761d730d356d3f10f0a91c6b69330b197e21e7a931544524234568b30c92a50116347c544ed1054cc9714d2e64d8868971ea4c5350878cd2345b4970428f12342350f5445b49b16d26a5494e19a424988539ea6987a95114934c34ce306497e8091f21d6708294a2641ea528cd2344d4598a11c447c870a11fca78668f54640bb306b9ada1325f93614a26c8f8988f519a09626ca56248c9352a4c74bc24410a3888b544184428c726c554c49520ce18c9f9a620e59c74a6a0e926c48850cb508b2c45384c8d21d2548c19332450113506334c48843a9e1a44da0e1522d45ea1a0e219c5446993516440543082a8a4e50d1433a4a547409b4348889498e5a91f09b29c31c5397e21a15c434c716d23c23d4f080ace7485f8c750c31d1f1165283591928647cb114323247cad3342ee3162c82fd8b1ac478918aa88f34c464918a29a6c590e0bf23c9b4fca184385aa1e0e32b49710f2ec0e216921cd326450c5f0fe5f82fd0710f29c414672c42c4aa90752d670510652945f8a714312321c2455512329cb122c26c549352866380b2528f20f221ce503090e588a888708f464a196a0f25488c945244bd3d547)))
(br 67
(br 139
(k 8 16 0xaa8f508f28a16708d55451ce94742aa469ea4248360c11a41ae62e63984ac632b6224631224ac4ba0212241846a4610a7185885f92251c719229c84898e242368a290a15a234d90319365aa3a24a2c2908bd0b0a4217636485294a28a29222ea136a29212c25a9ea14a3dc0ccb1246668668c18bf5145fd6528e14a2356118359c1832949090138ca3ad29d835856ca51925d83189b17671a12a184e4948f71b216a26d011c62854317e2bc514514484b512228a9c8d90f733418d3b50c4e44d9c60c29194a1225e809b3b4408660e65f92350cb1058a8e0a38c6a186c9065287a8834444849c9452960e6b98489067682b6909ea122a28cd48c2c48e945136284364a538c8d5b414505faaa4bcb39225289b38c4aced1292d45782caa29431674ac2452523a17f2cea1a765297615e80850c51c6b0ee8e85da762aa6689b2c4d3)
(k 9 18 0x14f256256af89588e0e928a06b57d1d19a0d67a91f2342024acbf54458d351112d28c8e60c723e4ad6314c204529511291625152b155232514969da2cead9a62a205fa02a8a3a34c8c89b06c8bf294638bd15a2c4f50a8a022854538c19a8c8aa8479554fcf513f21292846876a3a14e9f88498ea18af8d32a21d292866a3227e12c22c5691aa1a9e2b653c5146c85292215e4c8c913555458af226a50a0e91811ca184d4a717f294568b516231d4329e41cbb1eeaf8c60c38f550c471072fc3dc5bc5d8809ee41c8d1674d441cbf28629d7313f1ee59c971cc3a45cc5ccb11cca18c946428611118c122a791a458748ee2329f94e2aa54453d0723211aa188f1d25da461072348f96708e09741d3508f0b3a0241c8d1074d46313531c192b3a8611f2bd1938c14a26ab38529622bcbb099074a02284a196212559ca529c2cea79c669a761011072028e94513f0a5404f52863369585eac64193b11d03650147459cf50f516a63abe101294cd0a4955474928f50b54048c9450bd23aa190615e2322ce83a9661c5a54314b31c20a6399714e41d5f58c630a71162861395b48b28a4695f2a20528a15e4b69165550708b2868c8568a163c294c71452da9fa461510c64684d5671512945b4c72864653b1361792ea4155109b10154495aaa31c36459c958c7235430b3ad29aa3a13620e404a51424d54504b13624620c6317629c18cad0588d6162a192314326aaa91614a9585698e0f22a288858a325e9ea7184042d4af0fe2fc5393214e66820e4144b27620d6708e94f28a25a565284ac8394a1122bc9091a14a4a82648096a478968b529c2d4cd18c2568e8cd08e88ea562582593636866835a3a1c4528c60632bc41d1d2764a962079122264f50a55148e8a11552c4bd34d47))
(k 9 18 0x4884a8912a4569920424d92bc950af4bc828e926415a11e1dcaf264264b33d42bc5399a0d2244478b304b11a184a72f423c13f4dc234f512141d552bc29c3b9512447482449b9eaa1829cf52cc0c25391108f1dc57a6208b29ca399a58819d3f11a14e0ae152588af27e11c2bca723d4726e08d29cb320e11e50cc70af0bbaa25d8a71512c4af857ca93644c49b8e31b29a8ee16215c23c6110d41c6384348d29c51c719ca21a88916528528971660e61554745995e0b32bc3d47304b8734844ec790a1364a50b116666ada0a5306a284b23a30625d3b13b1cd4323409948c5f11a2f412caa8458a1a0238c41896c58b3514515772940be52a6212e8e8528909c62ed0913333411eb688b166116202718bb10125c59a869d86483ba465795226e4ec598808ed17a4b84c8ee0e31da529066989c82b46394326c26ca909b152478808809a65787b8479da444b326409b264ad0d92cc3d4b51764082448f2222224d83d42fa8634d471310a191e7a84784c53719c9b3b45784448f05788f5544891a1dd232c42ec2cc106598e32a4398bb0a90be458d35b42345d8419a651c7b95e0f71cc4dc1dcbb1ee51caf11615247abe13738c11c2ec5a906c19360cd2d45682b96211e71823cb51c64d85a89b3dc30619c9b2ec08e5d88f1cc4a44796605f15c06e26d4524217cf720d4329426c4784d82f88f29423a45a764c42ec56a12a18af0488e61da4d85790623c5bd0957cc918d17))))
(br 105
(br 103
(br 102
(k 8 14 0x810479025c88796610aa393509a8811dc29c8515210a2443a93523a5c84c8a70a70ee9596eb28204b314e50ca39354ec4a8990ea4d826c772745384089b2142e42c54321c4785388f0812544c96a15329c1ad2b1665ba5a1221029884d46d10a5c89d0b921c4c44acb925c10e9589726e5b88f0911ca20426c8513a4d4b305994e23c4c96a8888e81d51d25651d3312a41412ac2a4223a4ad3517914e4344352b2622ccb52bc27e50c5dca797f14311eb9aa6122ad94e1432d429d5b2a453caf14f26c93)
(br 92
(k 7 13 0xa708126c4ac8896626208f49d4b14b42452c95a96a38bb147244c1a8a25e25e989275d426e88897aa2514264b728613752d474746b0888a120e23ca791d52cbc94321c4ec1d44b46b5ac43c9696e4d48e85e4af286286968a794215e5a93b51c23d1148447413143c731429a88914749451d750a11475d54f1452861e25083b93a25a98aca58851c878369022448ea8a1321524b48128e4748524a0da2445088d4d454490965444e9)
(k 9 16 0x5b45a45e8b516e3484ac8512b2ec2143494e52545222049952538e30a741c5e4770b13a51d06b0f6508a1a76166a584292a5a8938a72842cd4f0b309524e50810a4a96a53a8a126296b29520f69394f0ee5988712626253a760812cc26a5393b444b112711125e45cb320e5d83b449a620b349d4b0b302e966989621668297a097a225893b10a10a4a85a97615115f2d5112cc2ca4295226225cbd1268e9222924442ca989ca8892d2c449896a9e1312c54505890f4c44894f091242a29422224b4a70b10814c4a910125a5244289347414354c4392b49c8b845cb11dc8384bd2720e51d4f11147441c45d3124cbb26c1765144e54b0b34bc538872842cca90a11452344489913124c4ac872dc23c4841dd371211229592f2845987312521cbd20a8485b52d0a921453c414a92763482cc692741a44d56d0e90a14ac1d2839762da80a5a1c69d8da2f215243429e868da0da162969393a5691668e9311052325346b1d241459aa249420aa894d24aa784d51914749cf10850e2254789492a28e8a8a62127284a785349529e4158b05512a7486aa629c9221524ac98898a5a262a893b20e107232ba8499d22a22a29ca0a21a97a9e9985982cc2cd3919c8092a07914ebaa6214d2cc4a893244142245311ac4344c89103ba9659a3a07b2cc51c8e94e4ad2f10721c62c2224d42589d1dc3d8794c4448a12c4b50284988b352c6a905244494828da8489b8404a1166a784049517698896825d4d4c4468874ac2ec95a1216626a7492b0b54c51d484af)))
(br 91
(br 89
(k 7 11 0x7f0a5514908cd1cc4b45f0a10e645ca1252528bd1333342024e8954b53105e8e638d0909c8830994047310143c21e20c375dcf5029c419ea9484e4f51ca1ca5e92d38c3d425497a1276850962a78ad8358808f6a287a9061454a45150129d27)
(br 95
(k 7 13 0x2a62344c84fcf551c2d511052a8a3344950924e29c8909483f8b5264f521a4c49317a4c8950b92a41fc20c7297a528548ee11221d2d0970fe1ccf51260e63d4b538c2e466888836a52514e508724c4b47321e4e8a1888896972358932c44b42be15243a5a474cd2221392644a83583590e549ea2be12666a620f50ee548274f52d42756949d01)
(br 113
(k 8 14 0x28a5a4514a1a2e4bca395514253c17a4a84388d24e448a70bb2842ce8b90610d49c4c47f444a50a288723a20ca79052947310651c4b51d2a24e4b50b553c2948e88311d1b414a4188e8ee938a15a416a21446a3a20d3314d2aa4148ea4214b20d312bc55497977165394395270438b28d6a28a296211290a8e53c44458921474b904e48759c12a368a1126a583fa0a095aea5491114d25250a4228e14251d670eea2a12404a29511ac5094323a48c4dc20d2913748c9fa420e55dc9f8a7b1e27ec192352c5dc18ca787759c5dd2121c10e09921c35ad2b385949cad2a58b08b38a721c5a4950875146d0a88a11023596a17720c4b84b8632bc408aa8630a92ec3590e0810a921d6724d2151c544968e5272142909454bc18d28ab396951c2f84e4894fc12c9088d2d2a7859c4729c51477414f5)
(k 9 18 0x4055f28e16757c9394754c212294ed2028b8769530b90e621d672f417cf5084a2e4987a8908cd404938b39769f8878668730952bc4c8a12428085c818c952bcb14dc16248466a0243c4fc8356c4fc24c2ec4a43d547484252908994043c87a90e20266aa614d404949334fc8353c12715e1cc43aa6484bb2661335aca991724e3d48e9092ec3f92a2aa4389913310d4048918c4cc588961ea52c2d4ed2022ec56c2624049395e4243f8529dab394b147334950af98f28e5ad4f14f212b3a420ed0ed0ed59c4b16718c5da8e12759c50aa656c8720c147334202b394721d8b0bb1311ea2d50113a578a396749c57da7109099896c58af14715e5150114749d9b04c59766c2d443ae60772d2afa4e2bec7894a9624eadb661332d22d4af094a8a5c9091b31cc51d27093ace33459d450774748745c13a262588f52125784a4970ee404224af1626684a89748459cad94749d6b057a6242421d450874752f1ad2b06693124e47484ae6202109604a121c4a4b9043909284668d20989264148eae63b85090a07321c5c84a9262862144050d0854c4cd08490e508404cd172588498cd415650b110d1ac2845c8b149c10e938d22568e88e8e64c4528a38a3a021dc4c4b995b29e28653d0d54c24ea98b8a8e9599a9685289ba122e466810aaaa5619a8095321a8e84cccd4c51112b12b51c9b823410ea390228e5ca4221454c891322529789fa0aaa84c89484689d2ec6b08e126728468990852a4a988940420412c204871723584751d6704aabe4a440a622422a643ca384b1ca20c8707312d2149906d4a4a13d4a7))))
(br 73
(br 94
(k 8 13 0x979422fc22e989620ef4c44c4bf09d97e51ce30bf53c17e9488292117ea2a0e52854ca390623c48a12212244588212948b151507041a0e0b141d294740b3a8641c41896529c64648705090e29e16a94a0e41c8f27e3bc5f8998e31dd230a790e27e718b38b51227787197e25d3b0971c62852f041c6b28423ca5043a0e2a6a794320c294e351c23c23c41c4848f142948479da3bc3b8a393925e7190e549ea25e1da8b87a91714a71850cf51293bc284e321c284970e31dc25215538d172944b97e122588e6033ace51c4b83b53c4744897e17e4a8489291de3589f95322e418a38aaa5e4fc4653b23a53c8693138c48423d3913324609559caaa8ea784fd554744e50941caf)
(k 9 19 0x14f0da13a14305f4c49b1121de3599a13a719072c42bc3c8a510101ac651e4448358ee588570d14342c4488991cc1b48f334a707283fa868b89720e94827a1e244117244870f22764b89083c9ca51529164a512a13143c9d020a488ba0fca529c2864886d11d2729494513a1224a4a70a543c9913b15e45d0103b92222e4c44b478a5222e83a3a1312442952913126ce508baa62629d88ba3a8096211714f21c4a8a7936589091ea276254af1a228a2c49c83695e202968f10a74249902b94e6689193a22e1fc2443fa0e514122165552867a94aa397e14f0e52aa5449c94538d2f12f222778918a78cd1d438c59c71a5e53c6325214321e4fc3b0632ceb98978e514a71a76538988f50f523a16266880b0e1c6b3a7626c7716716723253ca19da2ce948b9a02438578f541c25211e4744749b4048709693b1ea20243a9e3bca1aee2863bc570244730f23550117303f276a789b09b50ced0ed1d44387a87510ead8b896711d1d49da6610e4b487a525389484a49b47447577129242a78af133242145555293d50754c19a5142fcf515b29e8387aa86a98a282589484e29c1d8358c67a84799ab3809b60d4354c35a3a28a2da514f5088aaa8ea7e17f38d3b51c484594a18969da28638ca51652025fa6209517eb282e6a18ce2ca5f9362024cc7716521c4c52d0b10b14b5494741369895e0be11d404bf0a538c3ba76262434a1898a52404cd45cb507a97e2a60b12861a8528b25f8474578b513a5f9d20f52a61a8e926c8700da27936b38ce1622fc1312924da862628493b59d171332861ea106474a7aaa09b59d4311d3a4508748a11eaa2a8e1172ce285474242fd2341c2ce43898aee41c9d9171dc266266989492862bd1727612aa9845c672c42863faee23a3b9073bc2ce4392123cbb))
(br 67
(br 163
(k 9 18 0x1a42c27aac24d8d25454925a14e42896923444b90830f51a4a90244889ea1a4a7152668a111109fa022849b2d40fe5392f04194e5f895850a8a244e312d334106538a11365a94a11d13a2458d1c614e0965cad240444812c3d97e18ca50358890c64c8952d4af09b14e768888af1ea01188eb382c8909caaa8b38f506148497a5a24a41cb492b25a25a9095e25621e96a861c69d8388b925e428839d224e2562565faaa8894a5d85f85f9110369767a86a1ea1212a44b4a50a94ec0fc952ec2548511c2542a44a88e57859c59c8111c38c2bc9693b53c95aaa06d24a848a906d4b4a2aca2a2244892e41b457896a8a49c9d8812d41c641ca50891ec29808e529765c8448848f52ec244b920c20c20cb910a1065785329c59012ca72e4579426a88b83593a224528a706b16a2e404b1b46b29e5f85f8e20d62d489063254af27625616a748b29c659c2565faaa889430810812d44a94258859c90835a0e50c1aca19552425f8ed2241453b49092e2d4224af20c1223595514a09516720c2555518c1ad2b2bca18a138c1272fc2fd1d1aca182246b25c5096217e484244ed286035ace319c64785288494559c2422bc39471952238488d616aa1818c474ac2948322438c4186b16a2c4950710af484888951224fc1ad051212d48f2ecbd)
(k 8 17 0x16a9ca52ad8a1811d8f047ab63ba0e5d84e8b12a6086938ad9765f83b8af0a5162948bb1290852ed430bb1de1dd5b29c29c27e5d8bd53c4fd433b429e2ed7914f23c53d550b917a18d4b286718768bf0a61dc2862a6a7a52404768808ed4fca71670a73b4ef03b9d22ce808749553bc478bb0779670812423a4bb29c43c8f0b391e5e9dab9814eb79553bc4641ecbf286405670bf2cea7853c8cace554bb38d3b04087a89b25a52a5214e2c5551112325d85d86b1de26c1ea88aaa768294464af1362e42ed2759c2f52b12b474a794538c23a7a94923223287893976bc829ea893b28a58852a522324aced3a41de5e8e310f4a4a14bc5f9524186b2f49694913206b50cb3852852a865d9c614a4445d93a1c61dc8896228438c5f8bd1624b8529232bc142528e30a11c6444b1052a52444bb26c1429491d276b78888bf404142a185da562564b8af3b517))
(br 61
(k 9 16 0x778b10ee2ecaf1c61c649c56cbb2fcbb1222b6589372663b449ce312762c54c5f15e292176c787725aa79660938af4e4aa9332243f85796238c63c578a78af1dcbb41c1c6bf83b4808a149c718809191c659ae653c19c25c3b9c62524cc212a49c6266a7b1e2e64055f59c2fc589011da23c1c62b8b11673b4af9669ba76011eb39c69d97e17e4b819a8384498b2fc3588363cb395e17e49d53136a384e8a78a792949ca50938ce7185d857852966b39da23226d4711114a01ac672644ec8d2cced4dc4b852826d1d14949c98859a7688826c672844449704da325796207690909149c5c8a519c49c398ae5987192714a4a4a397e2ce2ccaf06b25cbd4bc262888948732f42c2082514a53b40be33448a66588b78a28be29a244aa9494ece325219a809662021332945f20c2cd270b38b39c61c63ba4e17e2aa4c4e306d266b3a7617e838404b316738c732ec2629d8a11650e65c8bd25c204a38508812225882a69688129251c889621452c49897299888898942808938bf1726a838d29222284514394939425894a0a54c48e90924e7693620e112948b8a022964146693a17e1ac3b89b0989221e9622669784c5610b34dc4749394726ced2bd17)
(k 8 17 0x26e12a49c5dc5a9211dce326609d24211138d2f4dcb31252324dd4708e95528e718b141c294748989622344c84799a28e2c433458aaa5c8478a78ce43c25a7483c8734bc3a9320ea6a8b111a1dcb329c14f2225394a14e6a8b9132222588bd1fc0be3f89f82952153c8394e27e53c57d071dcbb09904b9da5e8549760a13b48d1321dc588e31314ccb317628e176b29012fc9102f8fe38c9d820d2120a4bcbb07f0ed252598e605ea52418bb276183554948e65f87188325ca50589012cccd0588bd1ac252958ef1cc51c404528e65f8809331da244b32bc0771fcbb1112c425c214889322c425c770a49472224b8fe5c824466a66292172999322665284c51125a768a4a522223b5012cc2545c8809661212ec8304a962264771da578c626d17))))))
(br 113
(br 103
(k 9 16 0x11f1749d84c49b1421fc26ca796613b1eca70e623d2112f1e463c870539095245e8a123e8285b94f0b716628a2dc4db2e9784c4b712623ca189145c16e8e91729e16e4d92a12214517c0dc7b26c2c49c91e2bd27093b1e4382451d1452dc84a0a09107726c8fa5e42449c8731d731310b10b12bc9d858a2eba850c8ca764958304fd3b2bc2d5311728f8254958c72e6baa9e0a1aeaa3858a9e4ec8709b2864d49d8989192e4498a79192bc212a6a3e26a88a4229223a57851cb1a3e13f47d4f292849454149714516d28a2dc9aa624745149b0a191f142c18b716612f1ac5993112f2849b2c416a4d52f11647c988b889aa5e3595e23a23e5782bd1d11d26d2f2548488493b23a2764c4af13926c2cc5c89b1714c54f48426c484af09115147c50a12212a2a0a9b81acb712622c23ca38c628495a4e4ec49831d431628e893916438938bbada598b51662f49899b50c1268e8b35445cca91314ec23eba9454642cd0913f0964ec1ac404a931c17a4445a94923c23d7318c444b349c9103b922389351474649388e96e9f88f90e4ac414224a914223a4693523230611225a4e45853d792623183b898a325a824445a6e49cb303186b23a9f856a6241c458b324caf0af12e0ee2444584692e2d46b02f86b0ee0d98327611c870a90fe24431c8b16511611c8712c12e2bc568a91ac25d4318c0fe8e8b50634acb32e413f286b294912c5092d1770b326231863aca8885993169c0a11ca63a4e50c41d090c70c9162a1a3a2121928ea7e2224048f60c24a4645097f11ec194f0b74c58f05b89798e98863a9e41c9308f15e26e508938a14b42129b88f2328889351c2cc9793f13716ea790716d31d6b26d4b)
(br 91
(br 145
(k 8 18 0x29d3728a594a7897aa250c568a29652862fc56a7e15e2123c8874e429c4fc9d3245054f099434ef2b649ca382bd550994353f0f50a54351706a8bd3d48694229e45d3120c21c8498e0ada2e418c71fc4fc638870871de2862f51713f53cf523229e8683bcf514345d31077aaa4349885f2bc9307790e2e41c4aa8a195a10e4a86a2bc06a3954324c0ce1fc3529c10e8e8951dc53c831430991722822d43c94a2543d4bd0b529d551431434248caa22c82f4870e653c5788e07f20c20c4a95e4250d0529062e453a623184982e48518e14a3fa3a0bd3d4505092b431c1fcbd1271dce52cc0a51dc84aee47493851d5528643821c50a42a78d194f0a51ea9f94e1311429090924e294830770a79ea9f8870a545c53d091cc1dca786ca7e5797609397611d2f48292953c45d471374e43dc831ca5285f94f1625c82aa8ea9e4249391921c7b)
(br 139
(k 8 17 0x9b1371374cd1d1372567a87aab617e17ead89590625c475375149c85ca820770ad9ee41882ac6528bf0732c69b85c8bf106438418414909429b9362c61dc215730a52c625a3dc9b20c4e8908c724c295370a52fd3108d12b21c28a3b88317e5285292a24c4b49b0a693621d7301ccbd554a3a6e8e851c94aaa2aa2aa9094d4dc534b095b4bc535312aa4493725651cb1844ace59451c831472fd450bf13726cc584a9069f9eacb8b38112909eaaa8a69654c44fd0d08317e59d2b424262b19612aa1b2b396f1311733d421d4517e9784448308317e7a8b956c28a5c8aa92d1674acf50f526c4ad0951c4c495a722e62e484a7ec483029b96526c5f826d650e61651cc4d983284971832ce30659d3703358c7f05f12e2ca28a4c4f52fc31c9b24c59c4244b8931eac397309747424c474d91653d4bf21d4316109553428a41ab64fc2fd4713f5cc59421cbf50d27)
(br 151
(k 8 15 0x23a63c18c36464a3ab992717321a21a4b44b501514405270b8ae69894a14a23ab992721c53c3445ea3a10a9895e14f5ccb90b9a424e45489d0fe2e62e64d98e29e6c85a97a7a82e49912a15a2f4c923a5144ac772aa5c8d621a52831835aee49caf064a4e47460cf51474649893629e1eaaa835a3247c8714f0c926c2624d94f31c31c8710d474579260c747426c4747f2945c966a585e89595e2423642f47f136272639ea1322a27aa8a0889a25357117a27282a3a132224b94dc59c4051d09c88d1263584996a1022c47307f2ccf50868b323e3d47f16a528a28a92e4bf)
(br 163
(k 8 20 0x6b1292225a48317250c1ac4397a29c9b8439291ec3249707aace434222578875a51d2122e49291924e3d48328661c1052146c93653c7a8af17a1ed3704451d3249718c16947d090931062f420ca73d4202b3a3a29693a7e12617c12e3d43383d89721d6724e10e3584e9261d97e092b1e56c24d6752c4346318f1ec52d9b0bcb1ec382bc429361ac3da6e2785794529e1722222f82f51d2bc62cf51691ee4445c8b3989484a88c497ea79060bd52c7ba4e106538b48a909642425d21084ace358888bd18c8707b92130e49c832ed2b11912925c12e4950911f2ce53cf50bd47521062c8fa329391d05ea327a84da1aa584b8c189926d370a59ea4dc8e909414c7)
(k 9 15 0xa08b92524d84d8e60bf2e58b12929452caf0f723eb189490d041b2ea6a9e12127e9494b29a7a83dd2b13110d5149ca9e29ea5880a7e4dd1d14b0951450995c4bf1714854113f2724c452d37534534aa8a7a8a1aaa586b0f20a547c7a97e94a1223a26e6c8514d90a52145093607347d0914f2724dc8f9353d44e49993523e4dc8c9412bd0503994a4745c8b307912a234af1053d493b060d6a0850d4117c3b8829410ee60c93a024d83b8952f42b6c1857a822f4930c18bd49c49d1f2b629a4144e4a29432f54f21c429920c68e88686b1942bd4103909898e3298319c17a1d8a19362841de3184756731c6b21c17a4a8890be2b423a938d63f81ad3f0962ce938359ca1ca4d8ee06b1311fd6b07f0ce3185ea8231a3b9660af59c26c8ea7e21c7a87aa9e2ce84926a5840983111234448319830d626c9508eae290818c474358af5344cb321654458352c52c4a8732f40d629cf51362bc5454f14d4241b2638850a52f41acaf475054dc4444a4e5202212828528498630d6848f513f31c4dc9b60c3d45c8ca2122e447cc918ea083443450d2621923bc9b8d62cc444c76651d25c5144c48c90d13f60d4b1291e423a3c8b38d63289a94e12623a2e46b14a21cbd080a7223e938652662f44cd1126a4a853d4b26216352d2723ea08a893123e11f59d4d11d554194439292aa212a084394ea7877925232a58bd2b69089a8a693518ca08a79de474f720d77)))))
(br 139
(k 9 17 0x17a29493880a760ef1274c4911a2474848f612f294849aa09114a688c617a2c4919211ee5c84c8b52120e62cc11a5996220c9103bc7328620d552765287a87a8be10617d312122122cd3b2a42aa2aaad9de23c2a43d5470fe252778d615b246aa8554a951c8b051c8b62cb3a4e16512ca94e48b276a3860c6b3244ecb294513a3985e94a1553d42e6cb91651d2350c59c2748d09391e28e359524190e29227693893ab6077a763b82953123a5e877a22aa89d8bd09d94a1de48852972b583bd5b48c93a8a17229449c9488d21ab6a8e3d97e17a27691877856a1215a292554469430e28e877a624882caa18aa945244b11432aa1c49913b2d4f508d09d9652aa488b550ca511d28625e7a9310aaa86504a294a3f97e2a4930b51220ea404488f625c2449326c3dc4d83983b86322d231051232422b92f1fc3d448c9123c152918b3a4e3d808960c2257712aa2a865bc479270528b393a2a44716755414a2ce9d8b39522744d88ea1b0e43854858a4e21c3308714908d4856d1ee2667787b8b390e9390613b11a1fca513b2a42744b4c9143294294a921c15b21ca4ada4c41ec21d6949c4ecef0f550cb104b4ef2944fcad848a863bcb10a50a54eca915cbf2ec24a4b4f52764c45c81651acbf14a48c870a52ec5989b09d9923185f81c4bf4ec4d92324d4304397e9789b84389912628a4684b47b10e24ca52fc1ea264bf03d97e52aea126172468874844bc4c89b94a4d84749927628a52a0ab682825e91119213b2cc4794a5f81ca3d97e17e5959b5d44192349cc7)
(br 145
(k 9 21 0x3651d28a11c5494e5448c9271062842bc8f0a72323997a02c82e4bd50d4722c979271062f2554ef2fc2322123c884aaa222528a122c478554a7286424458a111e399922924642f54331c544238a88b231e47847a3231c17a218838a729e49c49cbf0232c45146397245a865d822ca90873bc59810e6c9de2447a853a862345497a14a3d4b504c4ef29e5e8779a24bca393f0bd22c3bc7b96657856c69c45a9e4fc9794729c38857a6a14ea184590e3dcbf0fe1553bc5988393511d434a194a14353d3105fa864150910e638488f50f551c21ce5464930d11431221523650914a1ee9892712d2e45551132413b24e4c4d929422caa9722aa5481214748b50c5545911e4397a14a5a8478d912621c528991213544ed39162544ef11d4342964fc869de6c92107b9de4782a28692223c968aa92d1b56d1522768c83650d49c3bc8c9274c4bd03c8a54342f493127264588d51725a95e2420af4dc474f717729693893a9e0af234a891915149d2f2f41dc4bc790544774dd051623dcd10b12e4b30f71792c2838a1ade0829b2a1a8e28e869311661351eebb836543346a3aaa10e262908b353c1772aa8290d29c58a7e23215e53d0d4bcbb05694a2cc1de2951d26249d2f2122e4438438aaa129084888c90eb289a91d15224484a0a638c61420ee31c4985897e4887312709924e4892f2cc244598a70a917a5f8939629881312c4bf18e488489272e65bcb314e8e81fcbd1623245f94736e22c21aa38a3a4e53c9797617e3dc83b1e1452fc2fd2f16277815d3714f4bc7b9272cc18128a5fa9e4d4a3927093a1a4c52f31ca50a71552c453c9b9272aa5f85896616614e58a5e5c81425e8478a1324a708f31c2a48385e8c91721727792f29c63aaa29e25e56ca29273bcbf21c7b)
(br 151
(k 8 13 0x1422ccc70d51623249b09b29418e9885994b3d428415cb30e617ca50638ee59ca38f726c33059a96152b395e29c21a7794e464910989de7a8464a72bc3f84644c4a5244bd3d55127623a9a8ee2bd670990ef26a5291931cbf0b391f2ec284c70c724c4e49b0c70c71ac4d86397229e6481dc9b24d4b14e0b929c4d88e0ee18eaa9191193bc959191cc239ea2945d8960ef1cd3b07f1de4d48c9260fe4d4164ef15211d5559c24c9a8a79ea1ea4d47347c524a393b1675146388ca4e3597e43937029d0d29425a638b90ee4649b10e2c61661663387759c2cc63a4e29e4382cd6724c2626392726d7309904e4c72a25994a2d4588b911d09b31cc9059972294548c72f5370b38a949c5895124e5889911d2f45489396a488778e613b11a276548b3a4e8085554f3bc5542a5454348f94a0aa9de464910bd2a4938a74c4444b92fc7b)
(k 9 19 0x234a8935232b39764ac2bc630928f52565791924e5e8239360c917a4656729c2128f890a326382388311f23a1192a49c9ea5e8d90a111a2644d8a51522ce24a17a7a91e47d6511f1ea44854a7263a9613a2868288c90617f18d4b0c731e50c9b14ec38424c71ea192484b90a926c31c5c943294588d525c0d67a92d03da9e4246c87aa8a484a928623454450d512860969091a4b54f2ca4e42bc4848d15447ca188e17210250cf5212549161213d4a2a6a2ca2ca7a8914641ac5e9b310950d2b0bb1790913061b4baa3e17aa19163652708d0bd24e548ad13524e47ca51352324c852a866397e15226a17aa78b52bc31d09014aa5952638b516225c6a9ea18e14540486907232a593616223a424c917a53846846a3a4d44d54523229e27e4689ca864d48c8b53d423451529424bf24c41432452ace28a3b84e5270b6a9e594c71772bc2ec730bb3dc330c711e2b4588b919218e23c31c51c8f0c72e48088c992b385783b4af3bc54935192aa8c6a582942c8648b91acc70a61cc6a92e11924e648b91671225d94e24e3bc1922641ac939764442745d8c9464270ef1cc172398359de4849759c3244e89914a6397e07b96a152648ad1624b8bd04b9a22f4af09f97a16a63863898a3254863a6aa5821c25c6b1552ce5385e54f31c9f8f73bca3898a6a1511c51f08f8c73d42d45395e12277a320ee2da51cb3a7e0ee8f85298e1553d535052a127791a2420c7235092323bd432fc9317714b0d66387714e0c60ec12e5f8d61dd672cc2d414e324a50572445ca6e24c4788708709c90e939762324848298e172294294b691916749d8710531c29e829272cc470a7162324484589724b8398938a395526a5490e0b121d1d08d043aaa778a924e51c9116a0771de4b84b98e162488b51525c859c7b84b8ae21ca38e5244554968ef2a4212778aa95263859d015149a8a396749c49cb5294bf1ed3b))))))
(br 93
(br 145
(br 131
(k 8 19 0x28a5484791ac789e22c276bb94f26a3b841863ab63f8a397750c3d45493b286276528af45c8c8468a1856d435143d49d9450432a4b787a906aaa2e5e450c14ea197a17350cbf0b24585e85e9162e4e909388f14556cbd1dc871430af90522e22e5094aa2845c9694a21d6d11d53c126529174ec28a4e845d4329454a1214322c57c54890a868b9ea49c571272122bd5b2da554b794f12620da70e921caf810e61d45212ad96f08753c2fd631a351caf91610e11cad8bf1211423dc770a120c868529d2c783b856c21ca79065290915ec789e14a2aa908e931c58c8493b45c7b12114511d28a51c4b5510f557d2109c922b2a8614a0be57c538912ca24e2955150c3ba0a15e49d0d0b92c449c5845c99217a1529094a24c588913a45440ee31d73294578af95120c4ed350468ee58836453d2d20c9d9732a422e31ca51092b45886c8bd122538871173d54355463)
(k 9 17 0x16218e5dc97a660c6464639da5bc93841474a4e0f63b89d8ae21abbaa212f31c93086a4e31cbf093a327b8b710e0b7554509310bd3a4464871310a490e7492a2aa4c4a89191d2c883a4b10934841ea908549d24391e13329cc489496e4c4b691920c232b9a5e1062a2464a390e0a521c4198e10649843a4e24e545732fc2be3552f12f24e29c1d25392a5e85297e0a73d48ca4224e5884c5512da464932cd4f010e82a4a49ca7063a4e8c84b4a51722bd0d0748f723c5b9174c42f4484b73d40733d5210f54147b88711e24c588ee0ea2f44bc9a897a4e989250bd3a424c57a4224e828f7090a623dd170938f62e51902ba2e7a9661922a53115e1225294710e53c588f60a94252512745c4983989326a49c162aa93524e439ea0875247a893464bf56c27e439190a50c921c49c21ca52f4e908317a7b86c92128a0c64649121282821d2145c588038a427a87a9625e91918e4391e29e036a427a91e242638f715317c9309520a49c498e916245c7b9660a79ea2aabba4249c242528f729c4242f4f50be4396e1ea4ec2427a8b125a364870a9b3e3dc9f91713b53c932fd43))
(br 135
(k 9 19 0xa526616614a978a792f57ca714f23e2763bcc730ea9899ace0c78e657d730d6839471071530a73d40a517a7aa86418318b397a3193b12d5bda311609ca863196760d070f54642a65c90947c14a41866a3895a5e2e60ee0ee838a997e12150c8c94e1ad3b10959c7321c15c4187a92b21c2da3b8a197e3bc479771364ed530b39de1724789b25699826c6307f136133272528e6b3899ab650c9d9668b89589b23e1169884d8a193153cb992b17308d3bc358a99431311434747aabe5382855329a4a48b936398a28f512b23e4393107a91f54c51d4353c47d771472621b2a193641a420c60c65391f14556d0512b0a88ee56c734bcb7022d431625c89782763baee5c9172cc09a9663b92241c730a1a0e8e81dd1d21c20a598838e68489889888ea727484aa42424474a381cd2d27290a8a2569788e9074149b33c50c404b30e92fc26c5fa1a3bc838b3850ca545c1dc9b04da5e6385cc9b2866784441dd2f19e45d5b2865ba62021c83ace3a5452945ba9e1662ce2fc51d431de4d845cbf1cc5dc4a45896e51d4f14321c53c26d4341d1d07717331c8b90710e22e41ca3a8618f41c59845cb320e4d4770b33bca1850d1f20e30eb98a89de5f94a9d8aa8bf0bf2a6515390545072fc4844a9de9d8a193b2ce988a191f0bf4ec8713b4142fc56cb396697a1210e2a62f44d443962b38b70999628b83b8714ec41ca1841d434ed830839431661dd3b0ad14a26c54cb121c2944ec9d16a26c4ecb151c4c5172fc5dc514a199526a29ed3aa62e2a389694345c5853b13b22eb68478ef20ec18a29512aa1cc515312f521054a7620ea189da8e26c26ca3a662729a8a1a2e2dd053d493)
(br 95
(k 9 15 0x13a50c2c4a192a3244447a94a3988f03996623caf2761b211d1a44752d0b5162484f50a916a6ca8e4d4544b18b1abe192a1823c3254345d5314346444414a46a023a48f8b1aa24d44ed194bc7315f13554c57d170cc50c8b8a18ad99210928a6488c98e2d5470a194545ca560c5485924e50c47a2e2049a8c90e94448faa64190e0459671de9d8a75cc2c43983245cc7b96229a7608d444b915b2955312709129447cc704681f8ee0d24a94a978579aa59859d5321c56c44449ca293b294b345ca38638579271528b9063d85788d12a2124e83a88d12a2752f0439ea31c26c4883c89a922484f551c4254515528a9793135426248887145424234c7ae6839472ce4647795e0a191a4d4912b4598b54ec11d51d2908ea72829310774bc11e5782b9ea10511a489ee51d3b0194713d43a44fd434744bc9b21cb10ef09d8f55b44e498a861de578872c409e286399624da2e13f1c4a984155128a4688695318e4d84695109b0fe43a5e1073d4869452629a8949de0c71de4d441ca2aa2b9a760ae07f31c82a8e2cc7793f2a6a183d498ada131595430a190e13c4c47f0b31c49b1474ed1729493)
(br 65
(k 9 16 0x8f53d0112147c4d8a28286988ef17c9123a2bcf703fa3e212b38f71de3b8438909366388e9d22a25c8a558c8e841c92ac63188e8d915ec195304351d25441d45232498a28a2ad210e5155514357d091812a220eb69350b9464af8f611d14a839191832bc5445e441d5510959d832563068c8528b91ea9694d2aa2948ea9e4254314354c8748424c8e9273dc093222648bd4745c88894549ce951c28a9890d212212578848af4744b4a50af2125e82022a4d9126a187b17a15250c968bd29c958a9a3e24e8c90e25610ea189c8a9a864fc57c8faee23e50d473d417a7a95e25617a2a6549ea28411c9b0851aa3d4929532bd4f04754354ca682d450936af84a95e2f53115514f4448e8afa624a45e94a06c90e8e8a10a99522845e9473d457ca55142869593f23a4c4a0847cd553451c1e9694944a4e506c8bd224a3854cf51515cca0a9ea2a12908938959532bc529ee5b82dd310632bc2dd1d0b71b2848731220d918c365452942129c86ca4a1362f450d075142869ca0228a968a1a4e25a51ca18a995e9590e0b6ac6838ef16e2bc7b0779531334e49513156ca385289c90e26d4324c1612945ca8618150d310a115313618c2d4870b714a44a86136499ea1261ccb314d1473d43d49b0a1aaa8e8a18a55142aa52ada8384d9de16641c7795e90821d5b09154c598489452c69582dca1292a18969492d450d213dd17)
(br 175
(br 25
(k 7 13 0x48429e3b44399e131404b722e4d8578f714aa78ed09b4443dd3518e6788cace07f59c578a49453d43da2e598a9811cb391718c5987490e4da560639362bc748c63dc4788b96677867849cbf9624bd2b0cf063a5e21c7b8444cf3a49b256a784bcb71ee77ac6076131035484509052dc3f8779673dc9b08b8f726c471731ac2cea78ef23c7309892b45c6789b11923a3bc11d2b0b392118c484399de988988ef1314ac6b2dd33)
(k 9 19 0x3bcb70538b74b42a84245c8d2a283b1362d48719e11a3b4364c919e16a8b8d60e925e958c708ba5612a5b8ee53c1ea8b8b51724ec67a861312dc27967139414b71ee2ce2247b8b521d4308741c1d2969492222bc7ba9e0870694247a8b550c578b751c1b23b874a9e59d2f26c10a1ee4d83ba62224b70d622ca19de3183b8f60f70ec16e16e9782c90e958ee1aca78438cf23c10e47a860d51921b25890e33d0709892f142252a18a18a19b2828a29312c4b720e3dc9b0848b392b16a438b98f5414b7043a768c898936538e62a6172136a188f2a620e848838e62bccf14c0958ee5b8ef09b4bc23a8294e1ec7311e4ec11d26c7796e1ac45c7b18c16e4d99e998244b106ca0252863a220f60f69387787b1cc0e6528528ee3188f45c23c57888a9e678244638b997224a528ef29e3da765980d94247ab0612c1b25292d2621b2848b28f50c74b48287a96510a4b56726c6325624277a86021c7341c5b84b021ca51922550718c0a53d46307a8c6b29363bc47a868b83183b89593614f1dc5383d46326d67025a319369088750c7b96e14d53042a4245c29420a4b49b2dc578c614f26cd54cc54c254631aa5985388f0ae0c914329c7a86b25643859c9b2565b810e424c917aa1a0e318530b74cd4703bca545c56cb71ec14c598319291664d85988f1cc12131c2350c21c74a56050c870ee958c68399e10112228e6249497120251410d7f1352cac098759c0c62025294e4d55350c2993319e0f6414b34ec47))
(k 8 14 0xa390e47c23aa199e0872c6595a34ec5b8b5ab627628e2868b8a1a76318530a2a862dc23ccf1ccf709120a1ee5389b1dea988b83d8bd3dc5293b2cc3bc16e39aa622e9d83185248711e9d8a996ea185247b2cd670631222cc14750c630634ec2e47321c5289d9531663d9d20e60b331c8f8909de18e1de33ace16647c4789b3dc9324e0870b349c63a763d8778c70b30b33dc59cef0d09666382f93649859a4e1d24ac8f90e9785118c4f2a24646254d53c828870950ad1645350d1092844bcbd3bc0e64cc4bd4d26d2b05f09b59c938d614220a2f88706b2660be4995a2124cc9547cb706392f10e4d8568b715331c93a3e048936398932a67b84bd534ac4741222e94149c768a79262a69a93b18e0b53dc26cc74bcb333d73))))))
(br 77
(br 103
(br 89
(k 9 16 0xed0e52d615a408969daaf8c79260af1da28a498a7a2219aee06ca023953112d474a183643944e92f514335cc3641b256abea796e0f25e458c3943a92553ca28808a7a2298888a3aaf98e0808f654cb711e25e8886c9452dc3a8810bc3f84e51123d5f12d11c11d6b49c24458cf71535bcad8c745c1ca57c3192f2d629e49d532862389361c4248e8e51315dc9295f10922e5b8ad822295ada8b97f69c2c65b91d22240458c5d0634ad270c7a4e24e4449123a4ac4b4b705f394242364ad18e3b83b8c75dd4f10109345c24cc72d62028886a9da1165ba7229a15e4758104c48c92249849942b98a2858c9124c40a920935247f0e54b46c9eea582b4b71da1da488752220d93b4244569022dc4bd1118c272245850952b42b4d50af292364998998ea828509495144c4175454056b080a2225a18cb71ee7282e8509224747288116e2028884b4ed15e0ee888ea3da6e0771743983ba1a2da8b93906390228a7688e0930ee9896e23a31caf89caa618e4653307728a978b6a2e21a2a298945272464b75cc2624a8771ca25aa2a561395145153123a16e11d5f50c474a28888f615b1ed1707b1494bd4d12f242414634dd0f)
(br 73
(k 7 11 0x1926388b8f72b453ca188f2324399229e192a198e2854b1430869012752f51463a62474335ccb720e29c202464a91192b4514b70771332dc53a6261d5322e2b445d6312d2a6b6845cc75144853150c15263a0e87845ca786641caf)
(br 153
(k 8 14 0x10d11112b43482a9e192a291d2621375dc4fc9b88693751db32e617217f25ca1147525170970b923a9bb06a1818c8ba86514508bf9514c50f12b10508522e60d6525aa18a10a3a868796e08690524a4b94925aa78a393120a9b90f12d515190e91372b66683655b5144dd791110c91114750d0e94ac4349697754d4f0e910d3348f0488ee2e49594528448418e428d93345e418cc747495a862224459117167cc79453340cc5dc635d40c6889d229e31c539371ec9083d8773dcb59534c55f)
(br 161
(k 9 15 0x24e508334c73648b93f11d09f91d365830752043aa7e4ac50abe16e8b8970b717234857c9b9169689603498e2e66c86ca7ec18939472841d26387f09e28e9593f57c30650a2e19849d731b207f11cb9b0e10721c4786c9071fd5f54c2e487858a7e12e95843c638958972c5471da28e504959921982e5450b117225a21cc7474524b29692e631d270e515a9fb060330c921c4b9522ee23ac39272b4484b91450ad1728ea1e0d93244090728e58aa62985cc5bb0e21e838970b70cc9f8a4a2e1922e4588b760c730b908115a51c4c4a291d192a290f2dc952821b44885698e66863863a3a5489594712228a5b8c92e56521428e28e669272b41a42ca56931214b485493143c215450cd0d25399221e48421545095abe54d310c90f2204204c714743ccd2dc242a38a395a54cbf92b23a5ca5a0e622cb10282428733249295a18e768810414c920243c8e99a2ca21cad2dc31c4c48688e90e4e4c92a40cc4753721e4c4b136463)
(k 9 19 0x57840898a22474b1058a6e6484bd3722e8784894523a324b913126e5b84bd3729c3dc4b8af8f716e0ee4dc3b4f716ed98661ec4dc98ad64bd4f13725e12222d6b31e29228aada2e16d4dc7b07bad6838988e9116a7a1e52ca29a71394dc24e428af2228b92f14920a3dd79093a6e57d254ac7b97525e22e1b28892222e53d8d0b91622568ba8a25e334c70cd12f644a5a1e988588969522b45794941c4040d9444af0a395e368ea43c6489798e18e43c414c92a50d0910c91852eaa396b24aa484c54f24ab28a484a55f2d64bd4f29643d2d12f5cc3dc5792d15f41c93893a2e4bd2b0b112a395113a46358c27e8694f0730631ee4b5370770b91053244dcaf0c94ac63435630a494716b0a48c642872a222bc25e31a5a5cd4f58ce90c923d930a4a2e56c57d7909baf225c8bae60472bc3b8a716e868a291e3a44dca0a0e10d2960af1ac435812224b424486af23644148892d2f225a9798e9b85854b28225a939d2b188f18d831370f61161692bc325370f725e3590f0b90a95cc4146b31c19a63a0e08e15f4b457c8525ea78a795e43c889d225e18d49ce908119286a5625653c97a6231ac6298a11271010ed12d214e915e14e2dd0d57c3a48692e21e33eafa561920b753c8515f4b4578d94c41455244c4af25aaf8afa56bf89890d14549c4bc4043b8af3a42dd0d53d730239023b453cc910e14f32410a4b450abe568b931c2e54707b08e5cc0c621c4753ca715f4ac131284324af53c2046dd8728ea492e2b615286a1e298878a916223c524470c3a92364630b928410a74a962bd07058b0e5cc29d7722e10f3a5070af2be4b8af880a9e434b71cd53)))))
(br 91
(br 108
(k 8 17 0x4144487914223a1949912f2944bc870a511290a024e451c474514a7a0a4c53328624c670851332944ea1e2424189b89ca0250c98898a960f29095a08d0b12d47a8a510ab88338932664049ba0a04e7b8358989ee262494b10f54155b10512b061132808932145a86b29624e4188e962a284687a886a624cc8515e07918c4296a15a49a5e6888883d8ad90615356c9786b28695a1e1062d482a1a4dc2864cd2b14520c978869de1de4bca1a1e0a6a624350f286ad83ba6e2583c85f0c610a388968ca568a28b992f07312b18d5f14d43c7906314a222584a68f23083d4ad1c450c50ca52241ac8d0851312b45288d20c1cc1ac8d1669ba02668388335011454843351124e08918d1d21455453c4498e162458811550852246308d5143350d1542148715f10e9284088513321a4949d126829920cd0e64682cc8b10e1263247312b2049d04691624a3c9621061e4990792d4bf)
(br 73
(k 8 14 0xad9672861aa1ea689333344e94b0a11b40a26896a5681798e18e19ab9a3a2e60f28c9ca12f2ce3bc534998c753d73324330f51533342bc428b50f2205310438cd08cc714f286192988810d412a1b4cd09891d1e4b51092650d07a93131ca120c0da06d2844f31c24298a9e1dc31cef03d8711331dd5b131202434a9a9e0caa181ed333bccd0a19473349794e8787a93103d5471b4cd0b51543dc948f22621e4278b340421c3886d13117c9d1011ccbf)
(br 89
(k 6 10 0xf507a97e44443ccd2c4274728569371ca17125266a1e968a14cc4e54d3349391d0b12b44c8951ac254529452752d04e9627a81acc7285010c73b40ce4cc1ec5699a3952d17e484f7)
(br 65
(k 7 14 0x5a86692a4841dca117e0bf0993352d0d21dc4c4f510d444a70cd086a2212b1de669674b4a712a9988b8172319172152d2ca14e348668af134509ee4349550c4a99ab2a8e24e3355b12121a348af15b3d4508a184382399aad8b382399aa38bf4a410d1dea2b0650c514a12422bcf70cd05c8a190d3344ad1d4b4851421a257a6612116a214484cd4b47a94e4482252115b2423d4c710e1aa4a8a71ee284ed)
(k 9 19 0x13ca128245c3306d25a25817ca154c2fc484c910131c690cd13a4e45a8ed183224404728ca7a85a9110b112d4840f28888b8f6669054dc4dc4a49b8f62388692e18e2743dd3128427458868857c850dd2d12e444508774ac202a2b060cd60cc71ac1322343b8811ac808a293aa08638cd13c2b45142c5314dca789ba56202b98b99ca2f85542150d15b58ccd058a2e2e6af9292a698898ace1927785890147412c2c450a0228e41497992a78f619a6619a28a414b10b125e7683445a8775ac5153316b3243447b19c1162143d48d514908b51454cc2786a8a11dc3da020ee162688a1050a8a21457c66a66484c954c2c43243ba023b47b85a8bf0f633a3a19226e19a998d629c45c7b0999924041ac544bf5ac5aca75cca18a18c954d0f07b99a1ee4e81444ca5a3d4b107a962a98458f53b42144c9050813d4a72b4730648d61daa38449451451accd0335431ad29021e9890d33412ca51724e8ed4cc334808e53dc2d22566047b8ef57d6308099a5944343543da9e09565d2b57d330c0ac6a58588589921334c501099992404ed05f1ad7305a8952c44e86b4dcaf02148799229663aca348999370588da2861ee8696a1e44cc7b94311c671312b42b4c70c747472863863a9e2be959311214dd0112f43c4c44c54f09d20286856ace099a02266359471ee42a56256232a39530998c7242112a290a08ec3a022be87a86133274588ee162404af3340a28cd4048522431c2553321e0955d501274274a704d2c4c94b407299a9892f2ce4dc5389896299895a8e14d03599a2c453abe54c97a62808404a728eaa898863aaa7686484a92f404768a743511068842a86275011011010cd51c4704e83098e808d64482d4d119a5383985a90f334b104045c8d66389916229ced3d463)))))
(br 139
(k 8 16 0x3bc75334b14cc4187b9aa22251c4e9011ee0ea6a8b91313b42564bcb1334631451013347b87b142b5831a22588588cd2522663dc7b2025282d5012526a8ed2cc2cc2e65999a06e879261334c4668932124849399221c252a1911054a022cc7b88894a2c47b058a924c48390d13a039ab61b8479ca1b443a0221a4c4b19ee28a1ea595291652523253150c272948b13bc932fc56c33433493242a184c88394a0a52fc930931d24c4a48f51fc52c978bf1d221c4993a94851c8714a44499852966097a66529111213546310f2e641ca18a293249854992808998f516650c4cc5994321423a548549ea4c443c19c832d4529262022867a90e15f4dd113b4c7)
(k 9 17 0x6c8c70d918e08f2fc6c8c71271d241c959922995154c59c258f508e29e14c3318154c1a47a854d2d29c2ca7a9620961d4424c918e6c97e090a3a4245a8f50c736466abe318948bf25c18c16931c634b50f50c50c464aa831c6919aa1a5a2a618e3b5433d429ce90a744414aa18529922fc5a9b2252404a120c2c48084086d4a406521ccd0c943c29229e809d2434a19312fca70578999293348329643d77099a1e3b84056d1491da7785f96d4c44c44b56d1de2da3bd2953c40453d7721ea193331c1212a4c715e2c45a84a4f5286434a08a2a722524fd1d2fc4e54b41c3446a8414a9324265193343a54324241419a878215434747a9522845b4a194a0cd14a878f52d4c70b694a3354b03599a204b1083a965785287296a1ea8c86c86d27e1692423695e10d0ec6a96a244a71672725049f921212474828368f521294a0e1ca2aab392d099464a19ee155264554a512d252a187aa326397ea39260f72cc29c2cc7712e668888b32bc2cc19cd92fc294b91da1552bc2d48ea224b4508668669ee59812259953444bf0318b34c4669b25880a74b4a52e654c6310d10d294779490cd465331332343647687794a1fcb331c1cc4cca485f8e682899842a8a10d365050e6288828af53431c31d3312a1cc7532428e2ce238539d22855321c2da14e8cace2b659c132adada0995b4a72326388c9920465790ef4cc879015ccc715e3dc330c70ed1b23256761c14f1ea6398b58c14d232ad98e3dd732a62020ee132ad8ed25262c8e98e11931d4f0ad91d31c670234cd5cc969493dcb352c59c779190950951e44082f8e621a262b3848a32232808ef1b4a716712254c3984a90e1b8b303f82a85e51c3d48695b262b3ada28e8c8d931cbf24d2f))))
(br 103
(k 9 22 0x12528a0a931c3f89d4bc2dc39a4214d0ea49c691aa3c84084e8e68282d4ed1ca5442564093949c4449b9015dc2d51915f4949c98b52c45c939112324a856d272022628c9ee1ca4e48091124ab18a5861d275d53b1492e647c76a5e1274654f53410224d312022928c8ed276a284bd4d28a4950908c88149d0506c8d117450c979261269d876a5653c545111111115452747425e5dd0f163222938bb9632d49c88ca8a1cc28493a762228ea6a488ad92b23e1195dd4f15b2a60775cc88aee11a29d4f1354ed5f0ed16d52d1708ca9e11a76876a3a2969a9ee2d62da122549da20aa888ea6a26a8881252d4915c498892a56405194dc24418d1107b4d405d4149122245a4e09a9195cc338664995e24a26a888978a98ad8fe5ad2708b16a515170b71dc538284b73dc25eb58b51453dd374ac1165b88d0ed2442453547417c9a84449a94317c6b2a62229085a9214ec484731452527481953511a1d4b143cb908b0c724c24c4d49d12a23cd91191055c450d1d26a49c9112711d53c23d8f2764bd4508b1522540bab892224e4784a8a712223c23c458a718e8884a96e2024683e25640abe047aee31c3dc6388f24c28a2f96e1632dd175cd9b05714329c47b0e0914d425a569020f6254b711c24e8f8a4a9e5841dd5b0b728a4d5310639262a288a0211e05f45c9350c1267b83d98e49c1dcb746424417c8b0d695a9629a1c423cbe83d922444428ba07b22c48a6a20a4d48d046a5622c4787b2043644e88511a2549996e9b83c84993a0f654850d172543644987929c1c48513911924c514a70f61dc11d352441cc4d5391264683587708d1ccb743ccd)
(br 91
(br 122
(k 8 14 0x47d4d2b623e5155326a131645510468469a2252508aa0fe18c2152f25a52887876abe4646953c3644282e89890ac883345d2564089890614e3946c95313a2044712907f57c4a463066906b595353c37214508810ce498814a43b86c91629e3647f13a0fe1dcb10cd25253a4610123e3447f0a5364294c70bf2a42a4cd4e427425e45cbf14f48c7f1021942652b12b07f2049711f0d611a2542fca90e424c6520c11ca717c1b22be949011fc3644e4808fe10ab5ab61624048b0d90bf1fd1f11f19a4048315f29c3644a54548d270d98d62fc56c4e94f0bf364b3890a3eb585387f18c1fc31a860cd4aca1a2e0fe33418d0f28a3652f08512122c4e8cd0bd19a4184597ea9836487ab612f364a748c73)
(k 9 16 0xf28f8a712aa79450a715a26447c9d1cc47c3fa4e04a9aa8f8c728a2f83f88f93aa884589593a2b4d90ad0e6254ed04e88518c27442a2e22e10aa994247c21431ce51b24d5110f11b22a2908e503faea8f890a665e89aa523dc998509da428b11522740854ad171066c8e5053a5a429a25849586cae62fc1dca1405450828baa5e0f2a9a3e444414d912b3b5090830fe2663447b8bf13331d6308b0f22a42422c47b9166c8c711121436453a5aa7829d2125e3dc588bf1cd1d0bd2a22224b501252101214174833643644c89aa0a8f8ad91f20263a4e5282f429aa7a3e9085485e94e358285450f1474908e512b20cf706b1ee7689d1625c8998434f75dc17d0121e10f5c56308ca6656c464f753c46443d014144cd1707293a4045352112120c948a9a1e2a699a3e01ec6910a4aa0224245843c811162023d93a13a14a1a485079254a70539165882745f21e0be4e491ac61caa791724d2d087a9a0a213a53d2d15140421e4ea9a0f25349a9269989694d2c454c1e49347c12a2950145d110a9085015d2b1647907a22e3283b9022b4214832941dc5345148526a9587b14d26a8784295a4e89a9450ad21417d1707741493364cd))
(br 73
(k 9 18 0x8fb4e0f531d770cd0cd20cc78a54a4768b68ef5dc8f94326663a9e18e13353c2a51f0988cd47d5111f2629a886a96bb8ee10969c8f8a5aee23e4cc639222ee4cc9499a4b82f8778909da14e5dd0f17e25d4f61c02b94347c9761c77829c66b4e19cc7a1e097286a7852c6343c334ef5dc18c771430548669de94919286a785f9091213d415ccd0bf24453d0516d232a5a3e0bf3bcd910f10f3bd3331d3b07f14e17c5f88e8cd25c47c7733e2bc0cd25cc79de1de5f9434ec4ed3909723e03351f202878ee52c2f46692e344404c754d770c48ed1495b42527791f266bbaa650c4cd1915363ca8a9e07f54c57847c9992e77877a7223e4ec8c8ed2a2a7ad6b3836456cc71de29ca1a1e1a23343b43bca19b20ee999295dc4c4171334a717abbb2e21e3b450cd961c2f45386e14e33874b1e0a929c728ae1222524cca51093b4c753d2302024c5432a24d45e88f9432fd5329443429ea99352fd1d05e84e49aa1a8eaa657823ea9ac6047d052445aaa6246998be266578a190553ccd3dc25c3b85f8d229c284c70c70bf08c53cd1018c7f25c0c63dc3c8710ed4f2f49104a4bf3d4214d517c17e779511ea0fe1ea2448d0913bc31ced53c54ca90be8487b8948999de638ad14e3444a4bf1232da5443bcbf06a87759c544f706331c538539deb184614e0ec5f2942420f24892e1ec4152309743c0ae2fc53a9e0563b81d8be5299a2da12e7785bc9995226677ae615216a4b8ef47c13125cef17e4043bd6d266b3877aa20bd16a31cf514f335194ec47c3dc9d1aa15c5382149097a2325a8cd25c9184897e57a5e0328fe19cef17e31c3b8a18a193129416aa19ea0ee6686e14a3d484848877ade21e50d332522868099a28a688be1ea364769432029d80ee56c56ae63d4cd2a42f42fc7b9292424cc7a9de334548d12bd17)
(br 61
(k 9 18 0x17e24e7781e45c8bd1a2a58bf21e8f847cb10d119a8088f9da9b8b9858a6e14a8089b9da1dcc3ade05494a49c4e8d547c464ed31c20a878514c71672743b8b10774055f4cc53c2bc8884599a20252abe2a219a8085296a1daa7a6e07697233452b4e8794e127444b126647c524f71a231c9121217e578589720e62e4444cd15e4689b90d1ee15e5cc6c91f0a74ec29d271dc23e6391d1944e4364910a918e8e88f9294b54f17221e57c2445091f4d49d89d91a6885453705718e8f87f2fca504c84697209e5291931ced0851372223b453a620d92452723a4241c48c95e0ef364768a724e23e3bcf72943948d2f52f05292931c21a938779270ef24e1fd4f2944e4bd364464b101dcbf1332f46696217a4cc7f4dc3a49b863a5e7686685791a1da3a8a48b99de4dd1d21e538525372322bc2a29b94a334f748c2c41fd25091123125294474af2625f8d11312ce669ee1de2c417a6c8fe1a27bade1521b258c7315e1ee5252756c3dc2c4ef1524ec3bcd94cc3bc334d92522be688489ee4e858899066a4e23415cad87f2765f89dac2344a5404194584ef3b517)
(k 9 16 0x910eea88d518e10f0751064b54f0a550d2912253827458a522b83b8a75bc1e45e86685397a3989b85eade3b85e9060951229b9431fc2f4b13640ea14e3f97a17a5c85298e18e2b85cade76866831ce93b4bb87709914a3bcd91372c434e57d4f0734bcb797726e53a6626e2bc24e48a3226249cd119a7b82f4730d90732f496a8a15317c2545f8e623c45a6216d17c9985e9de11a398a9a8648cf512b11d2fc5289898e11a14a5e9a20ee1b2404d10bd1b25fa8a0ed266a283f9b22a4919ea4886c8ed4244047b8a52469386c90108b11e938aa8a53bc3d48087aa224699a17a2467b8a58f72944e8938a94042f4ed2bc2aa998b088d3b49389ba0250d3b03d48f13a11a3991103b8ae28a7b83b88f364948a188f0ee9994a2224b99a264444275230f71fc4788349c3656f08325a9493313b234a506c8929ee528478f52929493b50c2c46c8a2a024a450c6b1453dc993444044cc9931c234ed079242414415331da254d518d17))))))))))))
(br 145
(br 135
(br 101
(br 97
(k 6 10 0x9491f0b33644a4519622864a458a8647d470ce4f452c278a30a34aca19ae3f8498a389f1fd6d0d909e8fe11e51962af84cc94a0e1226b894a3e2ae6c86b91f1fd35)
(br 79
(k 7 13 0x28a5d93326a2aa5153b1621b251c9a9332523485d8b11b254499a3a98a0e9d8814c561131514328aa850a6a4c45498e2527488f06518e23d43041aae45c83a561292c64984694e8694a08d29c4a4479621a64c53311111a6c99a1762c40b1205454cc4cc51c909761caa291e364f5)
(k 9 21 0x2946b8334a19624788b1a605f17e1763b894a2e23c2ecc729434cb50bb0e234c4c966083a8a17663883a524344788905d98e3651f294294cd2a429431c8b9760ae6b8a1166468295510ce0460cc8b19a2a4a70fe23e17631c911121426b85494e0bb2a46994a5e8244869166485282cc5394a45d29055d292cc204bb35c488af91723c0fea888b3c4b11ec31cb0852a72252588ad0c716228a4344ecc71514a450d1729417c3b88107915c4783956d31ca18a1a2e6b8479453d4394b199a4684351708b4d4514868ee079294294a1143264c7019d432f46685d94a4a56d01dc7935c5149110a28c1763ba1222d511c4116538d70b194a424c714f1ae262434a3852a7a53c94b1212d6248498e29e096295891893347a91e29e2ae6ba6a18e8f84588498e8385612d514349295b4ac96320e5294f0652444f51d0639ae1ae52a3e23e848478c72c24a4cd13d2aa23cb09ea28a8689e866a5235c3d5054d597020c9915c4586b96121a8b8a386ca2e2f8a3a9ea195208141c1d85e92921a6b8839e215c4782f4588f135c8481d9223b8fe05386b962a294714345c651170a522d290b1204479a6498262b08d72047890d1221162f40f222c9c94a244c72a21ae14a63898922334a71e29e88e87485f89889ca869e98e262a285a91e434a508f3d4264cd51c2be3d4a291e09151411e22d4529423ccd0910fe23cb296335d3d1511311ae5248f204474a388eaa2789620a7a7a29e958aa8a71468394a20e4982244099a29c990bd152132568448a792658c57ca7294d70a513524c66a621ae45c7493d08b19a8386ba62588989392c21212e252aaa52c29551425290548d74a423440aa22529a8528a92621329a98e1ae31c2429d9312b29ea862a2474989e22121326b9511222350d36463)))
(br 93
(br 132
(k 8 15 0x41d3b16515125a8ea861ea4b53912d24e50c3d42aa638f147c3552b4e4a4852aa2286102ada8aad91f12b514a890d222474a492711d2224e4444814b49556435c59849ca71aea18868a8a8a95a5e11a28a5288893b2948689d90214a4e9453b44bcd518c0d25288f91a948a28ad939234a4a2e14a28a7a8444a54ac50d1f21c50ca79590954749895112d514c916d0c909d93a6aa8628c5688689d86350ca50b313a2865288e922106988e2252252435512de5147f11734c932fc1291eaa3aaa53c9d85558d4c48e850d072564c450d6d4b42be968958ada0e548ce97a4ec51cf513b20e3d5610f5125454842cc0ae539490a3a865f95f4c450c15c53a622cc57c8f292ad85153115b50c205512926b8a891d47d05)
(br 105
(k 9 15 0x9890d08729c9ea9e2cc8893a13a5f85ba5627a10d5249d93a4754314925650c9a90d23a2928896a1112d44e848a92838588b92222f42548514a6b82fc4f4a4ac227a98ab613d0b15258953c3a52b1311313a4958cb97e256a7ad625697823d271860ae57c479ae2be2a6c389f25643827aa99ae5b89ea2ea1857da30ceb1ead8c79a3336458ada8625295a0ea283a4a70872fc5989584984396e749ae2564c46ba221ae978c994f12765c57d8115351c29c618b75bd430bd2be18c4588728e10ea18c30a517235cb58c34ad074b416a51cf51432b69884c55b4f44f5510f515129e4a5551534f52b14726a5449594341c50c4d5072b616151cad9ea1ea4449da7a27a958da2a62a26b93108f30c54c811511aa5c9294b44f457cf516a24e2dc6b91750c1ae7489ea621ae1aeb09ea368538ad9ae95821cc7ab650c95a0ea2a4217756cac91d1552566a82aa522b61662a91e17a2c4528911524ad0718150c1223d4a48489654c55b07115b2449ea861621ae54a561622f50751420e948d54b414ea18a197e52451447a622924c52b12941c41cc32d539)
(br 150
(k 9 18 0x58939086b0e5155915917e6a8951ae12a5692f0830215454f4868a1a0e5284c4d50b1514f5050d2b13b41c8694aa880f254ca2aa2a18126a1aa6514b135c6309516210e568a115f29e14a31c4f88708735ca3a863188e16214e28c4e86a972166528a28b92c47b06a8e92e42c4a527c41c2f223962438a18a8a7a564c30bf1ea2863a486a0e20c59854ca2a86434a50544d52545e8b10b12244bc8535c6349c252aa92111d13d5c456cb885bd214f5452724c5431710b8a86c2abe26a4f455cada8abc81aea1b2260c30d3d5944ac21d1f56427c27c54cd7336a189e98621c4c47a93d18d6d12927a12abc863a7255c50c438d75941b421c610a14a4aca8a938978870d55b43b91f2566b96f2a649c8694a10d2955913d2b24ac6b98610a25427a6193a14a2c41267493a6b89f09510a27c875145146b8d521a988a2a3a10a22c4e89f2e5511c447453d431433d43d43d54f10e9585089ea622a68e8a79ea2b650c43a4e53811d2130c3a40b88ee499622ca5685e93522e508e60873a49d0793548689ea52286979ae5b86386a97227a1714f48395548441d810b32c44ed390d5204a50b149c2942953b0d54e42fd4314349d3108f17210729e2b29da42242519aa7a85f93d0bd3a46346a98125255d21074a8a4a4b135ca9)
(br 168
(k 9 18 0x5e8a990d0b11aa3a54511118c910ad0c9294850a53c42444297225647c428b730c14a4c48523a434489b213d54c8e90d2222e430c30d310811aa528489ae262868408914740a31ec9487e4ecb921454c5690d2c26c8f10a70b123a3a4ac874a623f84196e0c614a9893b17c23cc30772e4b50c4254408d119220e27aa99350851d28682b53d1ae27a1069a9462fc4f505354294498ca2fce91860853449f1923545e8b15149115521a1aa9a9450b127c9497224e5242fc2f5274341dd2b15947c3a5070c1a1a4c45ea8620e1725f8871312c497a6a10e5b96a06b91d47c4f543256a9858a524c4869b20d72545c89f14a0b94d4a29622864ad2f3c45516d11f256529592622a68e90d08125223c35c9521a2729a84792235454c20d291aa434a51544c45944f51d24ea98529aa23c5552921a4282950d26a4742945f0e623e43831a7621a988839865a8f20d74c49e84c56509da0aa28a1a7a4286b83a93b4c49484d50741486aae17e1864288291aa486b85291a2e42b4c326226a4f4710872dd1f045a0e29414a3a8ee21c0998e22f966286a987735c1065f90718c1dcb724c2e4938c34449d)
(k 9 17 0xa51e21e28e8399314e431a98a4228653c8390e24223cb08a91b21226a9ea24251c3c53d2624d4549722de21c3f847d431594ac41a6a2dcc311d13d50c2d53514f0b51b23d41b55b50c35457c369ea9e89ea6a9085aa6614a5b48289ea86286c0841d592564f4c31432c22a450d53177354f50f52d430c1d4c74c418ea191f475391e44c41c49494247c8893a0c3284989111ea2621ea5cd4314307956d3d48456c9893d0aa54c9106d1533d4a91b2274a7a4e27a50c50ca3a0e0da2943d4a907329e50c939221ea5c8a18e921d5b1174ac0c63d4711aa1ea4f482ac21ea2c282838962b2858942105252499313a49d51450c5649483b962ab93d11f21c21a4bcb527a21455ca493121ac68f2252938ad8b325627a3a48298e2866a89391e2a4c686189e8a931d6526a3d46d056d8d4f495aa623a0fe7a96a1a24aca191f3547909da564f48fa521054a41228291e2d45844f5533d44a535088a7a0f2b09311226a8aa9c84389d9594e44e48ea7a7885892f2624f49d02944c49156d0510d0a941ca18b15644e4839434f427a4c4913a44f4538b74ac27aa18e921c2b62629e92a2b24142dce9094204488d121c5243893d1d25893a28697a8ac3816a1668e8c36656f1274a4ab89e87a9aa5249890725647c23c23d6d13d17d1aa5548f57c5b94326a2a88b9271aa4743b49110e27a11eb09ae20a4f4588ca4d46d08f1ea5a8aa93d26a27ab69274a53906d09c8da4f4a19ae2944c4b50d72564f4c313d13d23cf54844ec9893528610e1b4589e226a4c58116f13d2e42953b16f10721c5ca3a26a5bc5c9ea0d52942dcf51472e49a92955c2dcc34844c4b0a4e05f4c450c6aa762629388f9861521869391e1524d423d4324e2dcf510e24e94a724589e9592ae4bc4a8b1275ab)))))
(br 105
(k 9 18 0x29c29c9393ead84784f94e45d430a71dc28e4987714623cbf15b286598a193307756cd707707758459a9e1773bc23d4f1332cc63c588b929c2c44f85149499a1de5c94e24c51c2e4870ee0766b849a0e5e829d291da59830e399454f47a90e538438fe24c2cc9e92d53c3d47717b0b32c43b9ae5bab62d81624f90709f3bc3bab6b581ae4382c4ef27cbd0b12e45985996e09309f14724d5b09f53cef0479de27d434ec2b0bb8533bc2e45f94514614e4fa8629e598960ee4449d8bd0b305b9623f84e97e30c2746194616f27658cb121c2e4588514b13bc5b8afa6253a7a16e1020b65c8732c44f89d56c35c4386914927428a4f4aa8c34ec890991fc3a49e89da42508448a721427c4e4b114641cbd4a40b33d48494e2f429c870409666b8539172fc2fcc33b52b0ef0998a38fe77b1614c598cb84f58b29e3f89335c5ed070b117249c2dc6249489693a2da979112726b88f0bf49c2a647a8e9e82c4d707f13b4f49496626653c9f4c42cc6ba1a17a28c3349f07f2cc49cbf0939462fc873bc2fc4249305e8932fc5ca521261dc9d08723d0756c7b09597e20a538a29de0b957c5ea62286838a18ef13928498821cb708516e5c94e23d4709d16611e4c8bf17a12d13aa187aac2444b70a530c2e43b8a70c32dc5709693a394908ea25a17e2e4a722413aa89452423f86192628a3a4838618a5274484b909d444b10588e6354478589269ca7a16209d2645b8b12e449ca10b92f449851c439722cd3b0b74c42e44789696e2f45994a05e97e838a721a4ac59a122d6316838285074acc34a4146a38870a32b65f85f95b2c409f51c8b88750cbd2561ea538b33b48b)
(br 89
(br 69
(k 7 15 0x15747c6c8ee0bf2c527055c235391eca197a344a70d913d1d2a790529c17aa78fe2c44e94a13a7a87a88e85297a5384ea3e23e848e61d22c4b91610f525a9e8b149cb70d90af94a5389909d1de4d51f0910ef29493286109364b731c3b4778bf0bd18e49824cbd2c42524e96e2623d4d945c2dca1857cb711750c7f18e55c19c94877a2e31c931431712dd1f12949cc3)
(br 61
(k 8 16 0x272a885395f2de9e8ed5cc2be49d732aea48a49311da18f58c29d732be9e9ae2c62b2aba3e1732a29c8639494bc3bd6111147d3308b85253d35d8b12608b8d95847f16d0932ae5256109d14958449a7a6bb2e292252b08989b2252ab91153c186b08a293a4e4978e54cc4e4ab8ab9ae27263a3ea58a788693128a34449cc72ae1ca8492218e39849c9ca7a55c7490d21213a4cc3652908bac64989792929c58a622ae8f94a25e4441a25387718e49ca30ed5842f4e92e414e9e8ab8a72944b5290a51614f4d911a14e2626c8989394cc364ef27c2524154f24c4e4889626686c8554d94c458424c4d4b4888911265286389d1e4254828a5364728c48e9272444444a52c4625554f44b42453925e7689693147c28aab96127a27a9ca526bab60992b69e8b113d0ed27ab98639de45c56cd758416129cafb4e61c63a9e2a22a29e92744426698a7218e2725558f34e8f85555b55d3b)
(k 9 18 0x8b91f058c5f35c6392616112a339ae45cab94324c50c7309347c5b1461dc4f8888aaa72584af95711750c4b0bd9260b67788291a29e2de4f8c60a318d5f14309f53c8f8965385857323e4e41775857323ea88a8a9e99855c444544c485baae94a9e50c930a18d754455c4b1392ae9496225224e35d512c62de43424d2927a126638f214f12ca193a6c86b81c44b2fc1fcab98618c2864987f45c24cc713e768778cb83c8cd13aa7ac2444978e54cc3946b8a796e16eab9630abade618498968fa961512de27caf99718c8b858829c9f16c3344fa2e3f91f13d09493e0ba508993641fc58ca79062651f0812522e44c8732c44e96e0d91624891f16e0e64a89910627cc308108d27cab8d722e25a560fe1cc6c8831260910cebb8cd03f85290a2a8b920a254851521fc6719a0bd4c4354869ae334790d91264cc5889ca529696e1ae84827a3f9aec783644f53325a264b7212978778969ae1ae49cab96e4251706504b5574a4b717223c639ca2d86c81fc434cd364514588cd25a2c26ca523b45b0a786e49811c7794e9d849c5b2c221a97a664f82fc4ec5849e92f2a47798e498b12ae27627ca7086a669385387a9b22a218ecb9263b84f8670ee20a6c833a7a4cd1712d5b)))
(br 81
(br 69
(k 8 13 0x7b0d121c488f50c327a3953518436a422860e2a8a5a5c89690227a789620b94c4588618b941c8682aa5c94e41d3d51c2c49e8848b11ea2955b24c51c9a8588c34b43d43d52d03a986478958e92861fc4194a11e72a7a4e88389f12d3bc958b70ada4e4383f9864c429c5f9074241128388f0fe24c7794a9485e89a89f2a23c42a4572e43242f4c724411e5c8bd29408e7788f31641c959860b92f426a619423246390e7689685290d32421cb90438fe23c21c770aa9725397a0a712cbf0ef12621ca1846a762769a98e28621c51cef0ae0feab9070ef31c4b4a89394d4c307f15b13a1fc872dd1f)
(k 9 16 0x28e41c498839ae21a4ccef5249893d13927a83b1620e2f47797e31e44418ec5a7255d1f08903c9de438bf12612663ab609d21c3bced20c55c93a8618e3bc6b8948d724c2f47a8c918e12d31cd73b45b8415510794c47a8e525a5883d4ef28641c3b4a1a12127222778d712641d511433954b0ad96215321cc9089043a125498e2e46183bcb12dd1f0639ae21c7a8cd03d4871ae63cef08749d2d0c790e8494e2d8a188303983bc930ee6b84fa4ead85b852c930ee6b8c347c5b5ac4a463816c9f08711c3b84faa22a58f1e231eb087612924d3541c0ee8385e93e23c5305250727a78876ac25bd73063d5b2e6234870c718ca709331e5f81dc948e22344e458d3531c1e4728932a51f13103194eb789f16f47c424f12a21dab0a869d8398870c61722dc9d09d1fc6188385e8ee2762b89e89e8f526a3f9ae2625384e85eaa2b285548715135d5b2c416250831884942539490570b729c850a11fc5ea520bf4242f4f50528c9162439ae1ea4f84447f0bf15f35c5710e619da2e213232e948988563f8968d719a544265091cc2d8ac8848cd54c2e4c913a3c410266a522521729693d26a274d10b11723c47297a4385b8439621622f8570bf10e10e778588be1585f89610e12c5b8fe61a3e9585e8524ef17c6b8770ef1da35c4982dcd765c3b0b920e3bc4c53320c3b47797e1ca28e888595094e48395747c5cc4cc94a62077b166b8b2ae64cd49049a1a4a4bf05f9520832fc9c9734d435c9c9091dc55c54cd75441dcb715108352cef47d6b0b6b1e26a8f821263ac20be78831c6b9e23b863adeb981d93e9d8238bf10617e212838d710d49d5308f9ae21c21cb71520a52c5271dc2e449c848849272e439aa624e6b94e1ae24c3b90723e57c4249394e1722243b89314e21ca916e6385492727c2b24b4b909e9ae1cc4e852a5a9889699a2b24384c4bd0a54b48894949cef56c7b))
(k 9 16 0x2644e8778b123d8b2ae2ae23d4314306ca868b8449de4187793e0d92aea19261da2c421cd728624c5b0c596f16c4a5392ae8f8a38838a190e31c930b19de8f8439ae162274ef2622ae9a8d723e4997e039a667793e1de1de838bd8998e6a88a8a3e1262427691f50c8f09a88735c10aa89de2524f8828930934f466a0e2da761de50c1de2866b9262fc1cc8f4ec50c8f896b584a44a45fa2e2c4338c79ae3f81fc8396320d1f047c7f224588409b2274b70bf5bc0732651f03fa3e4a8b10b128447c3993a438238ef1571fc9f4ac23c54cef1071262dd6b19735c18f41d3332e0ef41d471171973bd4b0ef09318f4cd075ac8304ea0e3bc53017e9aad64f55313531c544ef47c08f41c710b1149584ef07907f222365512fc3bcb70a9aa23bd1f62c14277814a779262f85095521c1262b88735c2668389d82bad67782c49113aa891e1de5b8388b727a3bc7697e18e51cab95347d731ec2a22dc2dd2b10e8f855c5b8aca3e41b2e0b747d8b15924223d73055c4765c09d49d3d0710f522e3f9624783fa562ae0fe4788747c0f26c96ea183f84394707f10ea8a3e2864183f8874ac2728f843aae9a8be16e4f416e58aaa23c4c5270b743424c2dd6f0ad08f2c44f49d1712dd4750c55c1fcb74ac16e239570b12522e44e90e8f97e0ea1622b89ca3e4a44984a85f9da3645448293a28a28aa896213a13a8f8949629a82f92638842a4e8384488288717e4e88f92612b4eca287f12694851d2113a21c568514a54f4274bf3b45cc2443c49350c478f50f52629589a8aaa8e5089489d47cb13bc8b))))))
(br 139
(br 101
(br 140
(k 7 12 0x71a8213d24d31176159334b28ba9ea1629e86b89e9a6a282444c49359424c595415d45ac4c5754f45648913151435cbb395331451ca1ca1daba9ea1869d8af14535c4a424d1f16266a7e1864f9527a87a96a718bb05f1865886190e15a9e85899a1625787a9da1da2629e96d35d21)
(k 9 16 0x4cca284ccd72447282ea4fd4535c2850521a6c85da4228a364cd157089335590cd1b239423c588bb484599ea27a3d4aa8cd0da55ca58d70d7155335390b117619c6b86d51426e6b95519a38c7a90d0b15149113924272ada2ea4fc2529c8d96aca59450612aa1da9c9290bb5150913128a27e6c8cd4f424c508ad25220a52c9f0a2a7a5d9ca1ea61d3d35618e9fa721874e4cd0cd52c2c44fd3d51418e36427c9d9c627aa2a72ba8529ab4244a45146b97614a4c4b53946303354b2766384f5391ea6c957058b064f494a8a0a1514e523435c31d470ad142718468bb56c56cb30e311a14a6394521c2aa7a8508a55152912917614a6b8e523c2ea988499ae1ea439452769e810e7a8bb294989090a135c6190616d28a94947129186718469b211a768b127d2150c14a988cd09f3d411e2bd2922423c9896211e12556d772ec20c364ab0d927c4789097606323c558772c4d714513727e51435d3919a9485085d9ae4c53d129272a3835c569474e424d2d09320a849310af2ed1f13d0b54b44c54527e4844e5292c41314e40be98a5a5292127e20a1944aa124ec7a9c6b6872824ccd4c43648f8cd1c69d89c92524426248a8a2424c42c52d3d42445d8489c68489495504a9b2b295b1291068f89491f22427ea29292c431c5884994b2ac9488f4f42b64988f2ecd762447c2128f8ce0ad4a45f0d708947c8f04994a3d44893f38c11e6b8910d719cb107911e424b30d711e4849f97614a47c252499ae364484bb20c1c62f8bb16224c24c671212724242946915c8b1771c61c69d89312135c4ecbb1624fa8654824435d475145b4aa89c96a4c410e4845f94a112668d7515290930931562ecd719a4c457a661314a448894a8e13e998488cd05dd3d11a328812524ccd75145144c466a7a5596231a2769992116a0854f45892117ea29da2664e417ebb84988b17ca505f42418c3b87b1269d850c215475148738cd3))
(br 113
(br 132
(k 9 17 0x58454d49142252525570bf2d69f89ba4213f1ccbb11f1454ac870ad08b2fc5d418cad24c0ce4985c8932fc4798609d186458a52ec2e42442344c9165f84e87894a5d90e07151422d9f12b55cb313b2aa22c12cc3050a422446c8388d9142a29392ec1cc514bb24259822d212e49f05faae15a2e46386196615a5f9161424145f97630647c4ad572ca16650a720bd916568b91452ed211fd4305591e4ec34a3e4b421c770ad1327a83f94a23e1dc7a9225f84792620a4f85588f93b2ecd50a28962869d8912cc4b43f94509f484b906513141450c87131286414a531ca90f703c9061ccc30771e21864197607316d8b11f2aa438ab84989f13a989371ec256c5ad62a655c3f88726e5596e1422aa5d8aa9661668292d09b9471529c97e15516650cf709d97651c950bb4142645497e25a5ba8a1312867b9721662ac4a896952909a61754c456caba5a5842fc96a920ada6210ea197e2dcf50458ab2fc564bb43527)
(br 122
(k 8 11 0x20a0a94845ca7a5d49685d823c58956728a28589ca4142c28c9434849f1612ec55a420bb15690aae08f3952721cbd08724e24e484bb1272acb712708b4849993f3645d53d12a5648c905514ad2aa2ec3bcba916395551ca2e48b27c4ed7b2ea4595a0fe5da86908908bb2dc4ec50d7b1169f812a1e5752aa2b69093d3bd2d30c5545d80e258a8a4ec234ab3942dcd90a29761ca55a4e1622dcad8a39de5b415abaa4e9685481623189312d21cad106458548b12ec394ab484bf)
(br 97
(k 8 15 0x2b61e25c56551427a15a909162ec958fe2e24a44a4aaa423c55712b0e51fc1571c49ea8a45851d530b14f4594e55649da721769f82fd0d26e55ca188693f27a47c9b878a86176abab21765644e57b4ac1063c945079242428bd9264b42852b0bb27c1ec9d4c4b70baa6612d256ac96a0fe20a0feaa9222565a85aa769c8f102c47916aac92d276908ac8b117a4ec56caaaaa2849d88b184a993d162ba8ada922a62b6baa5a25651c9d514ef0a1957564788ab96a0e556c9ea421572eaad96115b524394cdaee2b650d3b0b1177286488ac9e2b2a8a8c8a18bda7212156ca4aea0a188e2625f8770a3ab650c8f3956508c9310e550c50aca5d4788b5242b689c9572c227a5089e9214c459822d392762cacda86a28b28adae62b69ea5a12a11e2fd4743527)
(k 9 18 0x292584284b295927251c2ea3955b62d3d2ae2725642dc2c44e976a289ea8ea185889f1051652fc588f70598b13dc9e95b50c56ca185e85597e2c4e555d4501fd573dc3dc9daea564b51453641e411e2b459aea34d050d51a67b8b14cc2ecf109f0f74ac638bf09f34c0e65e89f1623d823c4fa8617e6997627a414588589a65589296d2aa5953b4e423c156baa62262a19110bf2ea86850d652ae2aeb6a7228e50c7295b098aca4e5754f52724449416a17e72a8628e414d34e49e89c9411594f4b090d49c0f74953b12b0b2a76a1a724a5571591b254caa96d12731caba5a20a24e9e92d4cc2cc50850d651435d43093d1b22e25649ea5a4a85e9a27297a22c9f0969662f4d314324c2f4ab19224e5d8778aa8be49c2ed432dcf70d301dc9f5645b8ab1ca4f4bd18e12a20cbb21c4e42869c87156427d292c41c43bd410ef5c4505470bd2764f4b28932724883b9625f8584bd2ae4e455d7114336434c28668ab29da0aa286987293b1e4b796b266968f1072aca9cab251434c27699869a7250cab8f249ca2aea272594b585696b3945acadaea1762dcb10c74b42cd454f422c49c9e9431625d8930852dc2c4968e527c2c42dc3fa7a6986485ba7a34c58aea2e83bd3315217634c5ba72828648649562aa3248f1261de688ad16234c344b31761421062b45d90a27cb73dc4ec28ec597727655d39069926a283ba4e1269683d93b23c4e4ab92725a4197e9894a0a12c2a282a55556455c908564e51434854524e43828a36a5a4cc488929e22624b4949ca1ca555212c411620c3988f92121cbb0fe1220ee5d88734c4c42cd1912d276778aaa864f8a296e19210e9591f2acf713b07717a50d450419ee5a93f13115214aaaa5a08750c96a4e156555212fcb9))))
(br 105
(k 9 17 0x176af8a28a151ca99372960bf1ec5d87715627c9d8bd94b176d185ba8e58c8392627a5094b13e0fe24c9e97b17b51c7b07b2ac9b93b35c3b09d8ab2443389c94b68c2ac4a43b1ee2769996327c0ec24cab35ca39553bc3bc1522f49335c13a838ef10e5784993e1ca274778a58af12924c2fd470bd3b430c2945897e2845b8fe6b835c4727c284489ae6b8b124cbf13e1dc618589225e8cd18614a5f8b93bc5849e96e1d8f61ae1215ecbf2665146186b89d2665b84487727d3704e8728912c4bf1da3dc2e46189f3bc4dc7722c2844f4e51de1261269984cca10ea2244a8934f4d71391ae7685c9ee55b1618614a21cbf05f9263f89f14527241c619272920b12849084e49faca4983997a28a17a9c909242438a2a926b97617a17a244a48bb2fc5945f0bb28424cef22c2fc51c9c8f124c21c908730bf24cbb13e9da8606b8bb4b42ecc31e2112848cd05cab233484af63687b92217e1cc3b96a252296768f71ca1eeba83bade4f47f01fcb79624a41fcbb6342ec30d295ec1ae4a8bf3b44a4b54e42ec2fc284b119a525290a105094321cb10912ec2c4730bb1dc252b29491fd3d0771472de969292742fc5d89f142768558988ee2fcf75152b05e8fe1492229c93b13b49c96a7a0a1b0e9e9272c65d89489e962b786b8a5a422de9d85852113d2c4264bf5142769c9222428485d95e768555492864b42865087717a4b53909f2ec13e55ac60b15243b95914a2de9884299a2629c8a4a1219f1ccbd03b8aa8e6a29534b52b3dc17227a66877a6249c7b1ae2ac9d8bb4ccb3)
(br 97
(br 91
(k 8 13 0x16135d8b16f47c7794525a4cc8f95724c3b85891f0ee3f82648313d1ea508938ee6cab61ae1b2b986c9061b25f8274d72c2a591f12d1062fc5147883ca422be969ae23e274e556c7b04c9b215a598770830d962c3b95b47c1dd3709ca5247c909de23e2244a8a29572523949d12d0933949c9212c4274d92fc8b0b7841a8e4f42943c9b29687f11f25a5142fc669614a50916f07f4a44a51f4e52b08724228a20d2b145286ad85c4b296225457cada42112274194951429e9ae2864149e88347cbb)
(k 9 18 0xe509311656c2424585b51cb114b2125149084848b3d42fca389355c2ae5f94527422c22d452c52912127a4a48493927e6c8a58ac92926e9c89594b55d1f0aaa4214aa296510e24210672a7a25435cb12ec0b14e44f4bf1e29585e91e1620b14e52b0b1a566c89c9251214f45884a5094ad4b1612725d9ae2721393652b266598bd8ab1164ac604b317b2fc3ba6e14b0e62cd091575144254b4a439545095a529c89ca7a51c2568495747c4b2b60a5a5251cd709ea968f8b61b21454a49e8b62c5210a51322cc4e8bf13d1660be958bf3641ea4e91e2da55c9594b047a7a4a4bd05f24c484d92c40b962cb8a9664cbb9872ae8f91627a4247884789e92655ca48d923e15a41a721ae28e479290f54f5212ed431fc1612629e84c47b2c42c4e956c8689494708f4f42f4b10572922c44389e9065d82384b2fd43094ab64cc9e9392cc1fc394588a48fe9e9330b0a7a6c8b095b15b50d291431622c22caa195b4f4bb35d2713313d1764a435c58d074cd4509b93d2742664f57547c94824cb32c4cd13f28a1765d4a2a7a1ae998a5a3e72899858a527882c5330bb4f4a3a428c8a28b78498af2b64e47b09d17556cb09554ec56c7f15b04eae69d91252d33050a424cc9c842a5a08b24c790892bc24c3c8fe12d2b4cd0f125a4ea5227a554b192d095a5a5a85a93a2a64e44b55b4cd1f09290515523e488cd4e423e9caea0914e54513a2725a8aa96d28a5d4515474844a4f113905b5d44e4ba9451ed332c4ef))
(br 93
(br 107
(k 8 19 0x5153f494988494aab06948af96528a54d390adb06b18465452729388c9454cc2dc93a5a09495b514e51b21cab18578555432be2a657b3e2caa292718358d391391435146ca7e08d2b42349d10e13a498a29561ea54a121b29697e16216d584b594361ca98b2a624cc790b3256578a4a4e515391992744c4588ada4e4cc5ba5a1062c2a292d2869f86383c8a1139295311395c45589896e15a4949c83f8a1a8a94962266a09ca16e49c54c61d314e45dd991395ec31c55a6625a584488b0a62a2847ca2906332a1a7e6ca7a2aa5b4a384c41cac0a861e457af6ad8aa93127aa984f53919958428aa3a0e3125855b060cf52dac08d917aa18a29432aa8489895e4b55f48450c50c42458ab651c72a8a27a524d90b310751ca18579b29c8a294927249c59ac627a47c9c84e56523ea1a7e2b628a5854348505)
(k 9 17 0x49c4b53b28a42458c31e8c87f55c2ae3da4e1ea2bd7b12124d310a2aae2c68492d5544249e8ab94a9892527a2c4999632a458c7f0f10b93dc90a321452ae9886ca7a25aa4a4e5983c9331592550d03dd311cc1cc8f05dc56a7e4848f3d423cb909f9ea4385b8f507b94a3d57709f9ea438524872e4830bd1ea24c4844148f1ee3984790e0e64e4b34244e42425c90923d3b14712123ca29570a51ea7289e88f4e4515491669384981ee3949fa8a4994a2765c9271b228a12686a12242212a29571550875c53f0a527649ce53d4bf50c27a3dc630632b24f819c7308d2bc831621ee2b2438294f7166b193b11c28a155424f75b418c9d8598632bca90f7464272ac93d2dc438ee2ae4ec9682b95e58c0fe9889895e4ecab14328a4397e958849391e20461dc23c93125312ad858c6520c17e3d966548ad8f11092724690e15a1dc9e87b9054244389e9ea5b82aa9ca1255c7885ba663f89fa3227e4245653950d1f1390b69ea4cc8d15916323451d214244849e90d15517e0fe418aaab608712c3f95523d5f5144e4af13d2821552bd212664e420ab1887514a907896128a56ca94ec5148293d072a122ca4f5454e42e47287284590e51cf51472aa84a42a189992146507))
(br 89
(br 149
(k 7 14 0x5486705f0d91dc5884e9092748d0bf3b4344514cd3dd6d02e99a458ae1ee12215e7b87b952b68c62b65bd5f14b0848ab9ee3994b15c45a8628611a948d91624f8a58a284f87715eab9ee8c822c52cd715c2126b8b60773dc4247b8ae3985e8d919ab18588b917e31847c730f72125f86c8be558fe12d27406155c3349d1cc515633dc4b458d572c41fc668515631632863994a3d4214ad9ae0cd1cc8b364b7)
(k 9 16 0xb18733b45bc9e89f36416d1f12714551493a7a6b96f0ef3b44b4a99272aeb987695528a58c9ea6e2de2aa3b57326e9d89d85885ad6d2fc9ea728f8f62da24e779ee2c65ccaa827caf9532ae668c587795e4ed5511f1194dcafac649c4c4a28ef15e4ec5cd274e47b1ae9989987795e5142dc5491919ab189988c945152b189995e424910bf49c58c524b199a2e4848af10d49caa93e2aa12d27c5684884f9eeaaaee09f3347a84f49151450d091cc3347795e1b2938b60b758c58d2724225a30e909454f449cbf0a092d28642428ab5a4e24e484b161c5b2666b8569631271e2424499222662c63d9ae1de4cc9f4ed5b1da4e43dd5515c338772aaaaa124e543163464549261da364ef02b9ee232498929b228a7693e02b95250c930c719c4f4770931b231c2a44e8ae419ae2ee4642a48cab62ee3641ae639da2127b93d50c50c76ada27a2d66ba4e0fe2445784649f162669de2d84fa760cd12c1e26b92612d12cf504889312d090934ec12d630d70d73d4b747c14535c76a1a5540d94b4d712d514aa8488d94e49da7a16112d2429e9ae2445f89e8cd4e43b47baaa7787785155f35d2513b12756c1fcd74641b2244789ae56413a3c53b2bc5c90947c7b52c28a424910913bc8c83f8568af2fc514cd0cd5546392649c334588aa9222b8488a517a24c24cbf02b94a24ccd07917e2c45e8cd1528fa7231656c3dc5889d1cc3dd272dc8b03f97e3a4998f713d0b19eea29271751713dd330634249113d276157464334b74c44f45249149c49c999213d4234a4898a4e8495a1622c67a8b91ee0f74644687f3349b93e29205f9521ee93ae614a8fa6212239852a7651447c47d4933447c94a122122c65fa6e9c8a2824cbf15b4844a9da16e49c4982d849a961cd3d36415c1cd3d1265881265f9b23342965fa8a485291091634e42dd2d47c25a19c20c9d52d3335cab))
(br 65
(k 8 12 0x9335c48aea2d51f0c93b42f4d90285290329ae6ca9616d212a586c9ea8f90e0a15141ca439ae47c7a9314f42122748712611f21cd92661fd5906b89306ba4ead9b21b23f84f41c4d935c36449d3d4c49d0931311fc969270d74fc52c93ab676854adaa4a1a595091b21b22052d0398fe5b91947cbf024e6b9da4a55b0b09ae4c4ad92d4cd2109893f25a7686ba521fc2e6262499ae152b19594cc2946ba3e2e4e90d512b4249382a698898a7a648b1a4e778b196a1925c824d311221574c4af12d42456c98a4e0a54c5452fcf7)
(k 9 16 0x15a998b1a7e15a2e48d55c9c9532c6112ac96e5044996e5c4a496d3242dd2b08917219a958c92a42a49b8f711f0ed0a947c4b13ec58728c956c5c4334c91ca8c8b14ccb793f0ed4848484fd190672a51f1eeb991e2124643248c86711e19a3c49147c958762760be0b92a412c8f08c2e45d48f4644647347c4724e19a19a2f89f1ca4ac4844e51f0c93b4949524cc2e4848f519a3f8334c91ca8c8335290e62523b410c8f21d5f41c2a42c4649311191cd5b095a6256c1ea9896213a23ced1fc08b4dc4e8fe24e2455b36407f20467d2b4c4c59ee1ca4646693116e4985c8ab99a2723f872a421ee489d21924ad0d0911921771fc3691e1ec24421892a72468b196e1224989c8ad1223987ba328f97e1b20f64e82dc439b223c25a438951d2768514639da1526c85f93a252364b710d5b09c96e1ec124388488f6b6843a328f8449ab2e63189f8b727215f2359709696e4855b2323982f48f0e6292cf8e91532b623caf99a52d330b9a6649c224439520572343892113e09e95e93838952478870e6ad839a3e5884e89107131c6683d53d1294c44e51f15b4ccb70950ed2662c48f0b72244086690e5487892113d51499a32499ae12725acb89089e92d12117e9890d3644b41ec399b24eab612d56c908b9a7258c930b1095087284d9296b789c896a624f42fc58a8a2925149c94b2c69386493d2962fd213b44e456d270b948529092ab2272a584a8d91392d474a5a8f89d92112d4c427a57a721724c417298992a286486494a2f4578b923c25a478ad1534e45c963149285270a9a723a4bf3dcef))))))))
(br 131
(br 85
(br 107
(k 9 16 0x5482ba4e4d55b0a290a2a29d8bd3dc3dc56cf52c416247a66272162a88a947c1ea9e843a764cc8f93a2922929c951151272ab847840906a2851a665d8c93dc5e9290428af3dd850bd0f5144b10f735417a7b929073544bf021ab61ea2b85f2a4122a89092968f8bb8bb91e2bc8f8bbaae53d330d315249aa60a2af65ad8705898315c28a272a8af65d8bd8235a34ecf757ca98b2a662661ee4b56b0b1033af65d8f757c2c27b87ba665ed3b5dc514cf95330630699a9e3184885ca9225a354549121d42e4af0429122a4514912f46685c8a90892bc66a522964b41b4a285e9227b89690e10a748a09392964a4a313506d3245e952768244c90e230c9d06309488623c31a4e12a3983a8734641b47108f2a4b127c12d2fc931d227255d1f0ed13a4b490a7a0bf3b43b5351352728f841a4ead8274990a2a12468849021d233490906948a289d19a23249a6613a3342fd2d126484750bf13a17e96849d2d13a424a31ca252909121d224c274830412842b44e8a92fc28505041a925cca093b0e555ca32ecc70af946296488a8ae6514bd84a5455ac2fa252b6840ac2ab821d5754c55d651975cc234544285451cc69ad67b8af8f70810e2235570a92be4ec5452921c3dcabaca12d5ac9da7a0bf57c2fc7310e5197612d2420aea28e21461cc4a82c47309f28c7107116d570d503f0b6ab91a1223389a8a313e15ca91a60e616d24239b3e21cbd8438ed52d5f56c52c25425473102a88a91392a24b53547d2b)
(br 116
(k 7 13 0x4e4549211a6276728b50631524ac9d8ef2f46484ad291450914e4ed0488e234cbb1626189c838a5a39417e528544e52ec9e8b1515590c953c1a6276285352423dce512d0d316f2ae5d8ed162a2a565c827a9693a054a5a12a20c56a6a9598d3dc4b44e9ca12d324a70a914e1fd3933407f3354b18125aab93d0c08bd3dc5893d51454c47cb126e0932453d2c29c89d9450b152c969393942564dc9e9ee2eca594f4851d)
(br 134
(k 6 10 0x8f8bb24e30c3b54b29284830d2b24eac9460a34b426651a966484d55128a8e847d2b252514968bb2fc4accd042a8a47505)
(br 143
(k 7 11 0xa50ad415511522a28492d0c09924243252d6a46348492d2ec2a47aab29aab62daa58ad9862529d916212334c70969164f5514e44e43349c91653c2a245aae13b22d0915731c18e9aa5a16a4f5534742969c89c9522725255713d2de2764f575084a3a3556d07f595510475512ca5cca316a152aba5a0f73342deab8cd4b42b29c9ea4742b69c96b1655ed3b4d52b)
(br 80
(k 8 15 0x4f5212c4b08b0aea52cb2895514ac896a760d32e44393b07f2f4f712d0e23bc549273244944ad6525a5150907ba4a4cc53c93a5a292ac8a5a421764ad3d08b2562c424e5d98632d456346045295f0c75142ca5293d2443c457ab228a4dcac86730c244528415335649e899a8a0ce5892d49c2f42ec911527a8938f70f72ec51851a5284a7224e14a5e8a9a6625610e0fe5297a7b83d4bd2c457c2152726a5c84852729253caf93513e5d84d49f32c27210e909c6254588811764cc2055334c20a5290931ce5)
(k 9 21 0x1a227a1a25d88e98625a648294649c62ece5196438698a899210e728b53dc212a285d8c09413dc889ca24e42424c56911395510c71ca4752d0ad14a475212fc093395331093dc3dc2747b99217e3253d6343452917b26656c9d8c713e5d89693b0af2fd1d28c3dc9090925a2a42ec7b8c785253d5ed2712554c245451272940af2f4b153c2fd0904aa667a8324e31ee0ec8705e9ee2ec5893e1222c44648887f4cccd3940fea88a28b695a4dcb0848a0a0c65857349c414d30a8aee4dcaf96f11157caba4e3347a8bb95e26638d3b0a921c57d735ec2e6938939ea2a29d8a507124e579162a22a49f6bc17a49d4519a24e57866a1227a3b4f554c2bc3344b55111a11a7a8961ea4f861454cbf15f63c4b18527c5cca915b4b52762c25a948d31da38c5882bd5162cc3054ab25b49d9451ea1ea544b50af16f30c7a92277a721255cc96866a7a2123d410e9382aa124f8b984a8aa4597617610e3349f11654cc31211761162c54541417a488b50fe334154154a515e2a429151031a4ece8a95cc68cc7825aa627d051730871ea3349f082a4e1ea3f88d12d8b05f895674a88cd1622a2389869c8438b985509141452a4e17aa285f9ea4242c48899a72849cf70874b430c096ac95e186a28f50b12d5393bc2442d47a8a51190634e491091214122a08d293878833922264589861a2484488630fe8483f99a56b1a4792b))))))
(br 97
(br 119
(k 8 19 0x3b431a554ed1812244ca52284aaa7251d5b16c51c9d04e57724e9d82445b5642852138c4e4b10b9a8e17327c5189316c41a6628e49c9996366c2de3b47190e28a3b89362c2aa438a88af0af1471514e4870cead87693e2d88f106bd82d83b93b4cd6b0294b94b45885889f5143c4514b14a40893d52948427a9693a958908cd057d592c44a4a119a9c89c9334ec4189688713341465482a4e16b49c99a7657cc9054555245450aa96225a76a3a0e31622745d533242276948a29755457b51c7b0af2221214ac224a28a12be585392aa94894856ab65ac4a53b2c64985bd29272172a292d51c2aa589791d21624b42c4a3926a1a7a0519722852d1622b64b5510b14e4ed0c6a8e58c28d511635149d0a1a3a20aa284e55b49c4a54738c8b)
(br 105
(k 7 13 0x45a5a01d9123d8484519121429c9161162745784494695a5227222c4e87724c0f62755b1269985bc8728a56c11c178aa8ae2848b12924c1223389308b21cada8e25a272748a10871266b83a8d74a47b0a14ccb10771bb0ec21c3a942254af2f45a84395517a589051dc9c88b1d2ce98f0ca4148f04391623d7b04589a9264b4a114a2d44f56c0cfa525bc5f28e09e4791613a4395f50c2d44e8a514210e4883689110e459214acbb)
(br 56
(k 9 18 0x408ed25236428cad0ad2ec2b43b92625a2145c8d50d93244893e1222b65695e0bb1da3a890a52252a28999454140bb27c958ca9d94a1464b4428d90912b49509f0812fc9e8968f222c4a9052741e4328499b22664e9621b235c9e89509d2c42c5451d223a5150526454c47c8683995e6c89d28a12a5153310e2aa5899a08b684c89412a20a35ec7918e5141d48f2be1ea949162521eacc92d28a5d8a38e312656d534e451d3b14507a8d94a5394ac2a2519e20569165f8ba92b28cac838d7b4ec5d8cd4242ec2ec28c5089691e4584797a28e1ea51482ab654455ce31b24f89612951c51cb78953645da563352150c4cc28a9994308b2727193d5ec20c20ced1b21dc4b476850a7a5147b1290ed4e48b0872727183b89c8f69984589f27420a6488b2c55b0e92424f4b28a892127aa284592a28a5884f47728c2c4872ec1c69e88b17650cada769383c471a4e1e2ba8789594cc27c42a8a2c43c81ec789455ec638789164e831d33334176a28cd20a90a321290f225258a5a25a4ac8eaea162938294c70a515a948751592ec58850c7923e71a72122545450a88872ec5885d8ad1622952912d1d4284e3484242528949212842525090e4f44c9e2334282544a2a5649c2ed3327535)
(k 9 17 0x13307b4e457a521222bced13a2c425a2d94658c2ae588672244e49f0ea2b458a522c64e4969da4585ec7b4cd5b3361a333eada761a361ca88a4afa2b6bc99b26619f56d3b28628a1429c8b12c24857b1432b65ed5709f1165944390558cbb0a2a52504b0943090976a88749da2f69e8459622c2276ada662fd6b09093d2b2bd8d392110e242c6ab67189985c90d0ea1d25aaa20b95449d0829762f4274b116aa289989d1626685d8af4845644cca8a7a15aba8baa8a484f10718bb49cab8789751469984f878962a283c4b112a30823caf48448423aa8a4e3c87893a08b2745899a23a3228a4f44f458ca2a0a5d490a66122484ba96a09da4a35cb110e7884e8b133423c10615c6b88f5ec4cd6b10d38c7b0588ae4583b8d710612c4384f4d71ec4585d4c3a8a2929e92d175415390b10b13a45257921a13a6bb1a08b5ec5d54921ab1ab61d22c44f4d512d2d43a45089f0bd1754509f25414a2d47728c36422d4527258505082a8a4b49e8b121cbb49c13a2be2ecad90e15a3aa5a2b24f457ced08b2c471a4e0952c5210ed1e22ed3907b4cc38c4b55b2a22a27893d23e33635caa8934cc2c427ce34e53b0ad074a5a514a127a1626684987b15522c65a42948508718912529c8cd0e316227245a42275054d455))))
(br 113
(br 67
(k 8 15 0xbd1522b42860e24597a8e8a28a297a2847297223a4243f93b2b655c398ab97b1ec164a18766481052f6318a13448b0a19729d83f8a28ad49c49c8b2aa1425c81ab4846c916a1a3a5e89683da4e0f6848a889113a2a53b324a706c89627624e3bcef4e55515552c939574ec5b1162768f97a17a5c95e28a1165c8af08b2422bcbd0f6698d58a29575dcad9a314f63c55c771432ee5bcab869b4611a1dcb792d1a6c7b3a4854342447a721b22f5452a214550c84ade24e5453b14351c2a2a1aaebd88e90925a4e42eea18d928ea284e45ca86ab93e0a511e415510d9514908bd8d911e93847aae13d5144b44fab248428a52ade28a14a7293d28e415511657905e93b3dc968af0af4e49089094553c484968bda868e83654324234c54a12aa81dd3b09cab28492d2de55d1f2ec48426a9daaa2aaa28579421215e51d1551a68484590947ccb)
(k 9 18 0x42450c9085650917a2c4912ec6586384cca72445da760772544689915a3985384598e1925d89c97a2c51d07f17a2c44a8588cb29c3b8830bb8b11cc4ea762aa21249c428bb97a4b5431554cc49cbda762b286853a8e5d85e84e53d31c8f2943948689391632c5e51d0cb51c4ec9c92115232c2f48b55452c688aa91632cb10aaa76116a389397a2c4bb2bc2d44745b1165e9211553645a95e3242d4a78af34c3948289d8f2638a29391354ec4599623a32431c57a763989c94505b15e9d82953931c659221962422a4c7424931431322bc1fc411625c82ecc914e31c0c723c5092217653a4e1cc2545a8a74741d41d4948ae2645e87b90d12917a5088f49c2ed050508bdaaa5d8b54ec14e29e5d8cb16f2ae63aaa18e1fd1f24e0ef29ca10fc1525d8458ef29c69a8e5281425d9625c8f60bd1ee25a5453b50c398a108e97a1d494894873515210e51724e491045a8613a244b10f22542e47320aa7850d2d26e4e43dc3dc7329632c4a8b10772f472a8a28aa785897220a1453bc4a83daf6aa87788d23c1eca11522720c672839a5aa18398a193a13956c728f2255354eca51290bb0bb2347282ed2131d430c9129276398991962b248aa21ca548208a12e5090a588955429e4a889155164bb13320a2550d0591054348b046895152aa90d32c4d419ccb08b3bca12bc9f))
(br 105
(k 9 18 0xf71469582044ad111cc578852ec4accb09595b07aa564497623c4a4cb08128e5c895aa62d850c2c94e44432816c7f17c484a112a28c244cb22c14e65823c5c94e2d8538fe2740a74aca59727b85f9164c82e4f711e1fc23c2b6478ee50cbd8bda5228a9588b1e25d97a25622c3b8a3095127444a183ba5a5d84448b25625a1dcbb08c28a959421761e2458a32f44acaf03ba8a35c789965881ae4783b2f44584748b2c456c2724ccbd1dc17ead91651c17d432ec51c294bb2d42ec779532bc22c1626b8ca08b2946ba1a3c42c48132c93053abe5ec2c4538bd05ec549aea2abe5bc57d512665d86b94951da308c29c530930d19161d25897e2bd4b2d61461325f824ce92c45e8578930e92c54b0b916d8b025a4494a2544855f0ee5d86b97a2644e8554bb10e5381fca512a10e4c89d14629cbf09d0a721caf0e911115f1dcd72522bc35cbd2c52b0a50a2895294578bd126aa81525d8af4a4d70a79e220453d292d658c25694aaa5890d32c630bd23a2a66b9090bd28c23c3889396a11251d332bc1de5789d33429435d292e42bc11c3b95556c1d85191d3a428e578771266b96215212d56d2910d0f735cbd15b2c456d110949ae578a39260b52f46b811e5e94a28c2f4993dc2aa5e962122888aa8b12bc096a38d724d8b2fc17e4cca503a96221c828931dc35d7b02a9051dcbd847a8e5e8508828bd0b921c4717e23c8b2ec15e2f66b9621522545097a2982bd8f08710210eaf8632ec4983c4409372c4998ee0b121c8b32c7b)
(br 101
(k 9 16 0x35c106a28a32042a216a95a721214ac668f208d3d4508cd22c11690a8a11a22caf25a0fe84a520a7204770469ae1ae588a8a127882c44c8651aea280b2459ea11a528d74a40d70872c44c83f97a32a8a3b82952d1294250d0d73c435c2841e48d0671c42787729419c10a52a5a1e4348912a48c90931c9309497624c57a12164328529022128f8a122c2bd3704384895e459e22964443344f11a868389ae0cd162458a514e35c4987602b91a28a4e49a9261761c423abe25a5494a1222950904c94e668d731c4cc264529b214a5d8471372c4498ee3d8a4852aa24d490834ea89024dcb78a28b1a6e2c614684a529582a4a50a5334c712118e9aaaa36e1b2296768aaa522c831d5511d8b052a5a152146a8a128682c55f10e25aa493527a5155f0874ec28aaf9210c758d7314525ab5976276498d189698e276a282a4c758d7712112d4f44f454a8a11a94a9e0b9a425d8c992628cb1a8e6b8c610e5541649102c4811222a5553d44a44083898e2be4d4a88b228a5494a11a2c4cd02042944b48490e3352918eaa9461375547711c2444e49482eca55149a89125a4ed5f15250828d5514257896851825abe84945434146548548af36428c469da4644e4a283b952588588cd2429985283c90919aaa90516525a788949025843650d28aa889484cc772c53535c9f)
(br 81
(br 61
(k 9 16 0x13324e47d7b17b1ae276a3b1e276c38bd91f2f21ae67cc7aaaab8d3894b2e61c14ebdabe2e4872f57b2526acd3a8e126638770bd1261dc9f58c28e6b99705c9aec38590d743456463a3e2a6aa8cbac6a581fcb90b90873245f13e17251cd72be16a4a89395f26647c770f71b223e3f8951265f8578b9065334a710d18e1cc474729722664e4910bd2221dc6ca4e1520fea892742444451cb09b2668254388775449392935c3b62c5d89913eb192714a19a948428a12e427c27ced2bc2e47690e1da24e6c97a12a4655f0870bf15ca39ae1ae0ae265830d72da11a51c752c6d384c93e1ae4387697a27a51d5f52c14a6b8c70872f417aaf8ee5d90612a464232a39355ec23ebdaa249c2726b9b22f6768a89390f149c9ba7617b5645249da4e9987886389db1e3a90517a2f6a395f10e0b24342c4969ae29c5e8c62be35c9d8af98e3b89f2ed730a38ef4b427d331474842fc2e4770a914a638788e92aa4f84d48c8ee57a7613a4845c8baa5a043aa25d8c70a52fc2da9a9720ee27d631c454c6391a1725b45f8fe6b8b193b1632664b5290d91fc2bc9d0a8aaa538b13341a713e74ac61e2c685c84f99a176488c9434324a1050a5231d390b112d14a5c8639762225f9ae9389b8868b91552fd510a11b21dc5eabe2729392d08d494234af9ca27649ca94255b)
(br 79
(k 8 15 0xed0948752e4d7126364688829920a94a43a99a12624e6c97a0d728615e2149d1262585e8788b631c2e4d73b412a20cbd1e2106638cd3654b04a4ad1292c43dc6c97a2e41d42e4891613644a49316d430b918e4dc3c4d95cc1d411ca491218e4982f4531ae6c838847274588930714b48f1ae252c789626e3b84e8f74d55b0c70cd4a4252568b5274081594b91922a4f71371263c4b10949ae2043988912a6c8769d810a364ad10d2bccd1922e428e4a4d73b44ec9b9391e21729496226e15135ca19722d4689ee1e23a45c90d2f52b0911a211e7a84487a9621fc6c99a19a2f46c89331c3b451c3f97a4447a9720e207f11cad21c3c45c95e4589d8948fe21c4849689492d2667a85e8f513b2450923c16c3d48f0ea5c8545091cc1229389d8595e4aa85c9d22ae58d0d1dcbb)
(k 9 17 0xbd0bd25245a122bc0be5f9ea0ea414458bd0ee31d4b05b17e6b8424c70be1dc1dcd71ea5d82b877052a865248c9351434246b89a8a515cc710963d3b0c717309962cb90992fc3647a96214e5e82f92617a1473b4588d9126c595e0c38b0a1217a788b0a4ebd95f50c42493a6e0aa8d95dca726657cc70d70f758429d5f0f151c544789094dd734ec17c1dac595e0be498a394311e2d83b04658b51c2bc5308cab29987f063aee499432be25849a76a586b95512709dae6af84b58150c5cc58543212c398e5bca386b83650917264815c42a8617e8884e9ea08935c4a9b25286c9622f57b2ec28ec985449da8ebd8a994361c2bd4b13b09ba76a3ae630eb186c8bd0ee09517b51c570ee6b8b9b2e1761766c8fe12d21ab19872864eca757c25a8e85e9ea3343347a8be2bc17d435bd2b18c4a45e8b924e3242c4f11732dea9ab61dc4e52723218c5b09697a7783bb360ef67cb792762c35c0a246893aa63bc3bcb956c4b0bd2c23c435cd91291433dc2e4f105550933424e9497a24e5c8449ca35d5b16c3bc9d89d97210956cd10e521208f56c3fa723c49097a25af609d4d4a89272bea986c89351c768a181d9728f87689318c4b05c8bd5ec6c86316c3b87682d9b277a961292f45283f8c90a9424b91531728e88f9ea11f10aa98319722a4d713b17a578b509c9622b63dc8fb3a688324a716223e5bc539472bc3f99a9585885895a2bc2b4162239720a550c539e21523b97a15a1625c8a73348b04d42c4710a52a4771ea11a2d9ae25617246477324152948f13641dc9310912b4a4419270ee24e4797a16f2be2525ea563188e927242172889091ea1ee10ab08f113a4247a9ae12723c1094a543194424f12f411f4a5093657b2ec87)))
(br 49
(k 9 17 0x3dca48969451ee9e9052422424f5511212b2222a49512fc32443a9e15113b5144ec2caf6408549510bd94a4189f07a91a24c4fa129484ec810f52124ec57a529584849aa9e29e54884ade244294a287b922af9aa2121455cca515263aaa06397a2e62f440906548b91052426a85692a2522e658c9594f1066a95e11a2e62f495a8a4a40fe448952a42c67892715e544910a29225c9621622e653da318e51c9302a2bdaaabb87f5549e8aa93d20cb9abe3469d93315f2aa1729ea8e1ee5145cd3b177272b193328eb08a2877090a8e2fc7f4ac58441a4e121266514b0b4631c9ea9e529ae14117e848a8a5a2929393328a4150d09d9732a44183f95a10228e8692913a528730731452042a4a508149c295291452748714518e4449c9221ca2744cd2d1524843242424294a27d512e44e49692128a959d21772a2424485472bec98365932be9682f464d052523263659b0d73269daee2aaafa8a4e43dc66457d294e45954729e1092c47baca274acaee2b22f4871775cc2f49f1651ee4ed5f5144844246b89f24c9d84693d3655167c2765851d021d653449088e93b544b094f514514585294e527021545544848a2ab220ab095f1b21b21b2949454e422ca496149c2e408ea2939244434d927c4f4c70b5a8a57c294c74b5870a29095541cd1d14510e3d45ea5653d6f0a29e2042aee2f4a52de2e4f713d332544544e51ea9c8b286caa261c2fd6f4244f4aa95951c554bb94710928e6c9590a5545210f71095943648491d585275ed43)
(br 73
(k 7 15 0xbf1452a455d3523223410626658d971574d58f0af4644f0c3a8a55c3a86baa22f4478f11aa9d8bd16f414276828ae4685890e17a13a4393b26a17a6b89d8d715ca913b266245191dc21c5f8a29392661aa3a835d5b2324ccbd1dc7f03b2761cc3d48f27c252162354f50d9152528be0d24f85fa3a35d4309693926a414b691935c08274891242414a9050d3b2fc8289d9420ee2425082b97e414d729414a9089095217750cbf424c7)
(br 61
(k 9 16 0x26a5149c847aae0d75b4c3af23a46babe26ab28ee28a4f49c96531c4b449d4908eb0657d5113555c544aba72d59330a2af256463d611873065456d1812daa7a762ae31e4f84f94557d4713b34e24e24e508e957c17a7491f21c23d571272ae4e429d05266638828e914224e5448f266292a393ebd8a8817d4714557c5791653c5ecc75bc11a2fc8b11e17e638279ae15921c908e91512c4770e910e2bc49c8f27c5150510e0ae514b10573a44e56f1dc5e9d20ee438791912c44cc8d0d74148f17e11e2f48282fc479475153b22c27c2f88f17ebd85f9052be13e938b90bf35cc708c22c14a45a6a11623c6b91a2668c8af98e27c735cc09e28a5f94a11a638509722bc4f88494e27623413caf23c1725488f0e53a447886a12938a515e0473a4869724f85c88f2842a49388298e1728c85291a538245271720fe528af10e10e539162be2c424458a761625e89d8af2122e857a422f247caa8d921c49d3d0a114a828ee1180469e2514b118e3b8489aa1452724853510531ca892d2942307109c9624687363cbd84689e6b8438548bc8239d243450a4e4f87305ea8a27c938d94242fc354a72bc31e4789e14e2745498e18e6b823c8709d35c21cb102aa124f87b89389d21c6a89f2bc21c21d2127a5c8ee21ab61192f42bc910bd29423c55ca794a4382e5a70aca9e58c3a5272ae438648ae27a2f4d51dc2943247489c8d9122484d717a2aa58cd51dcbdabe14a234508bd952948488a731c83)
(k 9 17 0x122092394789520892a43b94a0e50ee5bcbd4642a47287723423c538c78ee2e40e24794568c23d4312c12729cbd08c97a2a48f1722324888c93a152274c903f8710f21952b07f1e22743c83f8cabd8772943b0790ea08e3b87103297e4687897a0fe29c5c94a4584d4364a28bd9e22794a0ca3942a48c89e27a464f12f457c468548e249c5e8ee04f584584773244b48f88d1922f52b20c2fc11e548478479524647711608b2a5292565e8b08c791e2425c99204e8f1254468ee0774849d92728a2d48f15728a7484a91613535d2b05f15f4ad432c44309d11a0fe1c451440a561b22788b0ee5280e26ba6a15f1dc8d0bf50c1c44708d23c3f9621920ee78a32398828a104692a284bcabe2123f83f8b24648683f9d2024a123f94e0439d250c4843b252a18439d235486a4e1ca0ec3541948749c4b22431c212939631fca108908712c0ec43a4e45857c484f12844e8d503f9aaaa8aca1a3a477050a423dc22c488773a4589721421722f684a422a42e48291a1275643992113a4a4791472724b42c9052aa4385447f24e172549d2286076549ee5384620a21c1e4ac8f71528493b0f5244242468a920a3484344848290ec692d14525a9c8a29ca1ca848999ea938a38e52e42747a88291a2e47323c21c092439122e44584685921a15121ce91dc19c49c77095234a10b91251720924391a2122e4a91ea1cca70b909d0da2d4a28545274642f45514f2a4871091cc8f10c9f))))))))))
(br 123
(br 132
(br 146
(k 7 13 0x2ec5e9460a135c35cbd2ac4ac8f8d70bb38c2ecab0ab122578244ab14618cbf05d9425e9521565986b84794914e9d8a318c6b9762b42ecbf09f1765e856c52cbd1764ac9f2cc2ec2e4bd21d43022d1f18410eaaa562565c94307f116274b305b2ec2cc5e8af23450c9595728e5196e12d28e1dcb91291722aca10b193b6342845c8a551496976069294bf12d10e5b88285fa8e4b451d452f4d3)
(br 143
(k 8 15 0x3b5392522aa8e894a0a17e28c414b31762ac5556d19a33a654ba8b92aa3351d0b30b31164ac9b97e2e42fce3095aca558fe25238c2ac9f9565f8830ab0ab2fc8b09124d1d11d28c4c48e96631a5d89b9291aaaa8e2a88194910b31ec438519392ac2bc558a31b44e4a0859a963f8415312b22aa9491d146bd821d810f638c498a0946ab95225a146ac8ab9395540fe95955166a589895554c2aeaa8bda56a082ad571b29f96e1162722a66490e4b45b828d551534b4bb0bb0932dce30e30be20a5b8d72cd43)
(k 9 15 0x5f926a589f0319471325f85f95217e5c8b322c18c5c8d317e9d8db8f11421554852d2925d84985da5a5b83645789f22c15e5f8d30d72f47b05094328c17e51aaa13ea2a761390f65385c93e2aa579c610527c20a4f94a13e2b4bd0a293e4c84c8ce97a20aa4840aae3d96615e1422f46ca8a15e2f4448d9474568751451422cca50bd354244364710fe2b25452708f2a4604a1414ab4dc2e41722946515a5d824ca32fc2fcd31660b354455c54a5234c22c57abe0a95ccad9492ec26e548e31a69d85796eaa8595612ae558116a195b08f1ae4f8b328c4eca1a422ea6c8cd94355d2d0a30a32b457828c8b0931ecbf0e30b28c6295432ec698b996617650c698b324e15e2cca327ca892656ca59652ae15257949122284ab09315e5ba0a09513a13a6a8a52ec1264889513a1225997e32a2ecc90930c91fc699560c64a4b9039a865ba8a98850ca31450fe2a4a71ae14e6985e846aaa159514b295525aa19760ee0e25792d2e4668a284692a5e96622c34464853a867185195213b1dc2842bcb32345497626e26e26ecf97a0eeb78cd1522765d9471466993e0af5545945d8a28a3172aa8bd5441945195216b25e5bc8d1590bd5447f1525989693b27e1452ccbd13b5bc17aa3946a1850c50d3b2ec514aa8990fe5c8af16f15e9885796607f554a938c524254d70d7514989552ca2aa9d8b7a5a698c614e2ec4182ae578ab90ece8990fe7189491d0af4b4a3039a5a17355c45845ade2aeb1a8a2aeaa9665b816e9685b9b22de988e60b3514244bd58c9d88715e08eaa24a9750bd1a6a2854a5a6b82442fc8112a9888327eb28b698112f34ca12ad2b)))
(br 140
(k 9 16 0x2bc5fa4e24c5b93112b2e42042449b8b5a8a12222cb92f51d0af05ea8a4f4b9344069524254af27c4a44f92608b24cb733428a4f8990912e41222c4cd1323d8245450b9394bd0a297a50c24463132959ae17e49c2444e992166244bd0af4743c47312b11e47c578d121c59498aa245892a5658c47d1d26611d22d272425c8a389f09d3245889317e6b9461262e4478bf1ae04f9225984e9ae0f65f86b97216a438930991271dcb15242e4b70d70d7122a289284ca8a5c8a88d70b32e51d2f4d30b715e05896a5f8c909594b16b564b324a11f52caf2f443a3a1a23245b8489452c5310b30b713e17a59a5616e2bc538b609910ea189f22c4a5310b747cb938c21c10e29d432f421d490648b1515311731c647c5148709f92278a3a1c63c472872a4e484af06308550c4949f23e5c8a88e50929627880e249962244428a7514d72ec1d22924799247c47c4797a0ad2f4b28e50599250b2aa23897a8e89397a55cb311e2d54507124e514c911f2ec55ca491f1451cc9397e19224c5f91f4c4910a897e0bb91e989920ef23c718a497e9395e26e3242f419c479272c62f4852cc394af05f88316a23caf4c4594ba8a91e28f97211d256524478aca7a428b18988caaa28e96d2822ea9a82555111d5d53d47c2528f93704c8da5f95e16610aa4a8a13d2de4a51f11e4999a1055d49e8b089d0ad6053506d4843343353d21449c9a93d2445d44294b2a4b28a487505ca9252c9f90a1069a9e227e172788a4abe504908bd9652564cd4b14912b4a4b98548bf4dd57394122126be9754147884899a6145ac5cca4aea9e8414cd10a8e8414ba922b2819cb913224c3a4bd15a72aa203389f926b5aa217a17aa4ac60939125e88119a2744cac210a2755f09308f2f5650e555c17a42842881524215571065c8244932fd4535cab)
(k 9 17 0x49c2bc8f23a5e8d704ec578f627c77057a6e5384393114aa189d93147c27c1d85b0f66b9920914ecd10528ab97b0ee6b8f62625784dd6b47436527045a86116b995b4ecbf04891f16208d245491523647b027d2713735c5b0a293e259b29090a1ae48a3e57c7794a2bc938f60ca4997a17a5b89884888524ea29a2262162a49432b61168f99a1220ca6b8a29a22bc23e568a4ac213e6899aa59661432fcad8668b10cd35c1223d97ea489e91d0b349c27a489ae484bd0479de2b65f8908689622fd4312128a17ab09ae9d9a61213bc9b85447297a2d82355503fa7a50c22c9f2f4324b11a62fc1265e8a915a2f61ccbf139324514d34ec5b85e8bf13e5794a0d12c4344b30499165f84f96e1a25781224989d15e5f8488a73253b4c43bc2764897e17e538b308b2bc22ca5877aaa16610e57a3e5e8b294909e966484bd34c52cb7474e307194304294aa28b093a284548528a13953d0284a551427652458a8649c910af39435c5b89155c55ca94c49281c648848a8a284b2a7a08d35c57a922c22945791d49417e5884a87935c568a10e33241dc9f16e1c65285b95e98a721ca0a53953516e27455ca947c09314e284478ad50c50cbf0af2cc4ed5b1c698a425d82f46486b8d55145f9222745789385f9660b32f46c94a122508395511225853b08f2bc324594a48a2a7254c91085132365611392842fce535d3d0c911e1229391d03188f30a4d4c917b19cd70bd2c417a6b95e1520e66b99a04897a8e927142364334d72cc17a364b30318715849c95735c4797e9b81593bcad9574e49a92227654a4a192091324a716115a9b8b715e26e668bd8931aa6b8524c927a778499492cc2729d8910b991e4dc4a95e2c655c9d9265fa6217e2a65684c4c683f8b14743353311d2d69daa248830248aa26b89a93a1ae2ea17a8eaa210a6485f99a2c65b9b2262474a947cab)))
(br 119
(br 134
(k 8 13 0xed09106b9da4f9461062cc6392738c35cd30ed1124cc414b894738c949860cd0cd3649f16e30c5651f0af127244e30d91e23358525e53c719474b425a61a961224154504498634c71861a8e93ab62d8719da489c6a892923e11149c9d1521326c88f99a1b27887191f1471c63a8d914726451d294b48b0ed2521666c8529c615519a2626b9b22b28f8979c64a52d04894728a31a948e31b24752754428c8f8d90baaf615e6caa21b24bd450d91aea59e22456151d311371cc5449694a2e42de4992d1b2668af14749c334a28619275446986695e8e8638488c956d4f4cc7b09115e1924bce306c97e768718d956c948768b515247c5156311d25e6c8c90a9093364d74fc1b29395116e1b26b8a4a8aa58a889fa5e1b24a82dc9538cf10d909508947cd72a22fc948e34b4ab)
(br 130
(k 9 15 0x3d49da7a1220992f4b10a72bc51c9d544948698698b32444dcc325e17a17a31c5b9c60d32447a9662de4dc93986a28699529982e21566b91d6c46c4e3244156488c31aebd87189d0c930c324ab05593a6b8559521864ec15ca393b38c38c5895648a8a9f84a461a4e18616e30c5b0b34ec2cc578f62765ac9794724d3313f23e4589385fa8e26649cb134c23e2eaad8aa8f69988b28ccd05b8c71a630d330c305523cb109b9861427a850a6215e9d85098e71838c8727a0da4cc5995e548b5834ca74cc4c4514b9a7a15e4eca495627a9b85e8939564eca293756c23c1ed374ccb10c7126a384fca70a75bc4f9861cc7b2f47a8af4dc2b67a95921c29cada760bd4c4c70a5aa64f54738c910568b09425c4f516126ec09270f5515291370f511224d3328e1629499a9c85392713b31c9b8538578790af334b15442fc2bca3162a381e44e4aa96129e51c8b15552c559ea26e29c35c9360451c50cd72729da5213110e5884a98611a5685551d32454857861a6221ca10bf1662b42b4b116e34cf538d21)
(br 140
(k 9 15 0x1751752d630a276ba9da4744f4cd544548a4859a3a5a8ba9ea1561862acd716b4a44f51d047aea718b0a8ea286197b0a89621264ea8a2a423e618932d4564ba88eaa22dc5451f38c27a2154509524a488c70e92d42d45c96a538b71ae126638639271ae4e849871a76a288f952ba956302544a291f3353f0e919a24c61951061b4e49d751612a24bc1aea59275d4498961ae1ae27c93a7624c5bad612631c30c4b16ead82cc538a95145155b151146514618b095b34c515753345b0274c3514544ba89d244548af049a3a28ea29490b34d4cd1ed3305689596a7687a94e2c4a88b58d54f4156584638e35b435d310d72e4ac8718d70d74ccf55d41626b89e95a9a8558a39c61ae24cb11eaa2a4228a9e8d75ac15a9e89e9ae6a8b514514535d853121c6b0828d6b12a2d4c49615b43552f0544a59ae1aeaf95b0911865144ecc758c18e48ae29e8e35d42766b89315e2c68f92b4d427aa889d94738c4f5450d714549cb10950b135d3f031d3f2ac9d94747c5449da668e84f461abe14b4f56314b524b089ea8a18628d33494f1)
(k 9 19 0x8f9491754f4c28d50c31667692255428e1da4384e98624c55a7e5a84f4ab08347c6b9551462ccd9050a3e2c423a11e38c5392a3b5751311424f4538b33d447c7696a17a0c69e8ed3549104c9da47c16a989591ea1eaaf8be9ae17a6a9221aa9daaa1aa17e18e5e9da23e3f8254579da2564ecb51324f4509861462d4478c729c3545396616a35c30c5aa6e588166244bd2642767a94b2845d4b10618fe0aa5786d1224a9c63c8554b307512a718ab0d72aa9e9b29c84aced14f156588a79b20c3554214b938c554162aa8d90afaaaa38ab4dc9d9390e31dab08aaaa21c6584ac82e52b55449cb353d1d05b95538c768598ab126554a50ed2d438cb9071aaa589ea0ab3241e4166639b2324a50e311e186598d72c414e2ac850ab294589729ea4218652c1752e44a8b358c2e451d4b4ed3d06ba7a38c5995153c9389cab22de2553d5449d93728e1aeaf86ba9e23e5456324e484ac825451a3e9c85cac227a12a9c93b2cd1d0c30950a547d1d5b4f105189d4ac3d88b05398e34c61820c9d28d3d0a314708728ca756c16a25656ca329c29cb309d2ac7506b9561564e89e8a316a6055b24c05c9469e8ab29d5111d26223a0832942949d4c4a312729e598870c70a52acd73642aa35c2e5474ac2aa5f85fae25e5310d916a31d4f03c8639b25282acd91464a8b94f4ed05e82954f2544e9b21862e42e4a148451c51d552a614214245ade6385ca5e0c75d52738d2d))))
(br 143
(br 132
(br 91
(k 9 15 0xab2ca5ac5d85e94f1395049fab2282aa82aa4348b5ac156b5b0a4fd570ab0b3504aa845aaea583f9630868fe2743352955c5d4e317613955c594b8a8e272b18a0ad6518558528f24bc519b29589789c97555c5c53113f10552d6514b1391ec5da8e04ea4a988aba722f24a452d4127227298aca27227292ab2288a095918b2e6b2ade28e2caa09312e438c4a4b88874ac21c26e51ae24a47b14b14649835d4b2824e4b308715e1cc8b176aaaf616512b1662e2718d94b54b28e2ae56496a7e1562eca3953296988b589fa96132958b2a622961caaba52aa8b886154b59414294aaa4fc62d4701c4ab5945188d565396240e6a08bf12a2824c95720a618a710e458e305cd2b2d65ec35d4b0eca306191628c16630d5752c5b04eab25da8615638c22c66822c8913a38c5992f125571762f6224558a70c310e45872aa62cc1129490d156958b910d20a4e89597651829487087554186458394c34ac99066aaa52d2911d2f45e4ab155172176528d54345bc9b92930a828fe1552ea528ab13a2528290d36551)
(br 84
(k 7 12 0x17e4c8a50a3116648bd0639922f43f9765d8a31aa29c598d70a311d4ec4ed051764bcc712f1465b47297a0c75049899a157394414c712218e224a332c930b91aa08928d7b082ada5e8538770a52ecbf0bb0ee2bc539262f62e45d8bf2cc5ecab9c615e18e718829762e420448852a6251cbf624224194528c2394cb1ec31c9886ba724dc24ab296d2ea2644b4988639429c89893914220589604254b290524a2ae7188932cab)
(k 9 18 0x5e8979763a8bf0bf264948cd1294144e4870aba96718769411372821269c94b256aa8872b25183d4448cd14b3b5390bb0ed3554920a55854cbb1e228c294e309b94652c598bb13b0ee52c930499aaba84999aaa82957510e654ab1a513a5d50d0a49aa2f4474ba9562925da0a17e1261961ec4a4930995c4bf0d752d55094aaa294870a51710ab9c629c51932355555d41862b5531c614a1d4b92728e81665ca3a5e82952b2ca5585ac634d5504c49470c35d49ba1a13a524a98e31312aeb78aba522aa4bd374147f0a317523a414d716d4dc4ec3a9051561ae24c4ad872ee518670a30a35dc771554dc12a294519862ec568ab2aa3fb1a0a9b1a5b51d175414aa90e0a335c2a66b8f623c458618ab10628c470ce14630c498ee2aa4353712b12b28c9495309122c870bf51c9485f9ae4142b48708b4dcc30930ee5186b8b310e6585f92f2ec21cab1fd9f1470bf1265184397614624cd71052cc19a274d720a55882a6ebd82643f95b13a6185f8f60729321125789d30c8b09d09497e72946252394b30e52f656c930ad0ad30c4fca51462cccb09fa3a55aae105264264aaaea2b44e895364715442ec658a32a619c244a718e0c712b5445da8e2ee6b9860fe97828e459862fc958c70a72343446196632c5714b0c322c2fce30b917e29c528bd0bab0e51a5623a524789760ad2fc554a316d149554bb0bf0f12ed250a35d48d04b1466590e19631c438b892b19635c6386b9665684597219624c5994614b36255d411292840ae21d2b14b4a5511514146393b0a50d75dc6394710eb89860f125a438c31ae4bcbb1c543)))
(br 130
(k 8 13 0x8e96e2b25c5a50910a99222bd570ab922618b75445489a85392232ca9a3a16eaa8ad5444d4a95d4364186a88a5324ba93a1314dc464c715e2dc2e28c93d2920b738ca9aa24d4c339429c49855aae15613a5251931c544b73341864cd5118e3346c80e2619225ec21cd919a458a916e05b2dc30cc752c604b29592a22a21d43389e90e4d4d91192ea2c69a85388f0e2668157474bf1aea891a4886691d2a4ab05b90a13b5ccb28b5a7a554a196d5442ae31c8708515a498a111e728a92ed3f)
(br 134
(k 8 14 0x4c9226b9d22eeb191d11d04897aa88c309d35d7509323a58c53aa2504ab08132c2dcc3334334a9066aa2302335352922a4d904a95616e23a5588e9861566baa22a4544538c30a88a90ea4d44795615694b0214e6599a053a3a9a822ccd1765b8a89492aa2ecd70b71754d4a19866ca7e0a31565c85c96e1710d95447126a28e549ae1922dc2dc504711921b295956089504a93342845b94128e5c42dc6baa250cc34b42544bc5294b35c254b281d4955651d1720734744acaf15125a6b8a8896a8e4bd6328cf1)
(k 9 17 0xbd1aa2945c8478c70d7049b1a9d9aa2ac354f10d517e76835cf12c42accd4e44e8aa88715555ce51792e6276474294d70ab3345ca7a29e0ab2e51d13d4ec474bd5d42e49d9aa11e4dc254f11aab68588811c672866830a66a722726b8f14f44ccb912f0d74cc2ea78a7a5b4165390ab5251d1fc35c5c9370feaa8335731e24acca821c950a52769b89db0a9e8bc9ae53c9ea3a126bb95709f99643aea27a09112a55da52ea9c8cd13ab689b9aa1c63c4e504399547435c8e8ab5c4c2aca1ae4dd551c55115113a09d22c2fcab364604a899a2e235c618cd066ab2558264cd3d45bcba855ac64fca394b13d5451d4e45d492871aaa1834e5650b89c62754b2a27282bc5c8c31ec14a1cc4f4af2f4929652ec4c819a63a7a2cc33459a3a4fcab4cc2ec4f54f0d74944e4a58b98baa7aa889e8b15951d08716a23a579751622e44f565564f12dc30a31d5929218b5c4a09492d4cc88eb0223ab284dc66b2a19ac285c96a2e24757517b31eb2aa211d0b13346baea9a85b8cb07b38c1ecbb03b9c61669b8ad98e0ee9d9860cd31ca49571ae2dc334988f52744095124ce51811414d431c26a558cb0b14445b96a2a433541135394a4aea0b5a9e186b1871ae2ba9594f42442d429c910912f65ca3a23a5d5332aea8a7e2765b49485c85694335ca3a7a5645d5311591595d45ac5b9474f435d712ca8e85882f468a3a35c35d3128c29c2ecd716e3f8bd8e52ea5c82866590e2ac5b88e95e5aaa20a8aea8e8a8aca4d5570d70914f49a85e9631568e9511720ab35cb74cc2b44d42ad752c45b85b92a11d2d49a8428394ad0812d4cb16e2e57521d3f3c519))))
(br 132
(br 130
(k 8 16 0x13e2862629c848a4a524bb15a272578554a91ca234a886c8bb1264ed432fc6381ec4697652cb709f1965f8c319627c7291654cad14e4eca72a41dcbf09d9526584f8c350c5445595e9888d14b1565b86594315330c2acb73d427c618659522ac5785596e928a88ab18628646a92ab8ab9510c91662dd4304fa86a58e512151ca48a19510a929c27cd328e31c5ba620a1324a48cb18e2e2a1a8a286a9a9e1524942925d8c9186a185787724a5b8a19429f855832d5715e4e41fd311392cd51157272132aa9522da50817e6191627c27c598bf4ec39445996a18bd8af2dd37)
(br 95
(k 8 19 0x15250cc98a193b256b79511212a2d389889da4208b29d515dc2cc3652b2dc2dc95a962921291569888d10e1562cc3b85690e4352b544156156658ae4ec5382f8ee08b3d45ed2b21ca905c8a918e29c8b02648b33652c8718615c598964ec22ccb50c494868365454ac3d931286256a596eab80c63b84356d29c8d18e2ee0539b2bb853926318c350c242538c728655ca912b1b25ba7e14e4ac468c24394e10e5689d14a244bb087132258438a51325784448d15e192264870d9544698484872a48b0631164782da468c621aa8854a560af18d7b20c22cc308b08b1c46982ba964985490d1ec1e45494b2dd470a88af1522da0febd8f6aa8bd8a88f65983d8cf9320fe529a60991fcc30cb0c714e45a862da2a4ab0b30f62643d4ab2dc2745b8a914a0f648a629b85d8354649163645289950ca586c95143422cc316e08b1767a84ca9243859a761ec4e48693f2ac5b53705d9164a4478914c527)
(k 9 17 0x1921223a848869a22544a560c60c9693a0ea3244e82ed511a65285295e30d710aba4a23c969554ec34c295272841c45095209d2ec3652b1425b8568ab9662861fc3952730c2843652b0d326418652ae25b83b996a58a38a2af250c1425b94318e30c65aae0d32da5ec5c4b751ca1aaa17161c5c5431875e4aa822cc91562bc6886c8a19925b85c8b730c65aae2860c927c5ba9ebb830c47aaaa3a962b29390e0a113a2563f96e2bc698579a2286152ab99616e598a38a1a4e1325b98617622c4347295e0924e8435452ae14e312a2854aaea185ba6ec18728cb53c16c9387287555cb30cb15e0ee6a893871152648c3166488a892726e55c30d711fc28aa18a191a49cd95646987f2dc568b315e2442acd509129c6c8568b71562bc59aae2ae50c548a70ee6584885096e34c57a8e10e14315c3b8e22865b9861432dc698c349d75254156548b71ca057a8e5b894a9e0fe2bc54aae15e21ca75542344a8a72cc25a5486a95a2c21cc478ad3244b4b70ad30c4a46194528418e5689596e15a6185692d2ec870a709f31c4399614225a4397215a27c4a8d51ca5153b50c2ec2dc1c4b097613e659520ab53c49cbb0b730ca106190e1765b865ada2aa539272b42aa6a84f88730c4acab2e4f514f2a265415e54ae225a9d8b94c4354254c91452e45791d0b6a86568a10b31292dc648cb07f30d554dd21)))
(br 130
(k 9 16 0x624a18b104caa22c5370b88e216e1dc2653713aa89860e2508528b147430c30d430714dc2cc6393248827c558b12442f4a914212633a5e8498ad8eeba8389960ee2dca1295310a121c2764dca39552444ed570c594a475812ed430ab464589224ec2dcc30558bb5c49d514488bf18e2bc618a293a458619564ed751550f529eb895221a2eea194f1560bb50c27caaa8a284a5155175474af0bb2867a93b0b726a619b20a14f49b9433953f1371311dc8e82cd754ec51cb595713730c5d95e2764c49d055a621222cc5baea15655c6595e09155cc307727e4756b14f4bc8514f26234c2eca39ea29454448a5e27e61a8a0c32dc5788d0bb2aa9a8aaaa26c89b853caf5d497898aae0b71a65443ba62262ab93d2942b24d55716e2a29b98672a660930790f66985491627d31544b08f52b22942453127627d4307b15e5b85493115e2dca10f513161c54c30ac38a9a8a45a862aa5249a95e04c94a565433940b7555315455703f8af0d32a248a62262a48658b709f166699353d52f0489ea23c3d4a1316564a186ca3a9f81cc619160f62acb70f50be54827d431864884595e17d2441229898626257aa29ba7226e28432d5516e0ea0f25e8a915a285311552a20fea18b707f4c41dc5ba3226e6382c54315a2324785b9372842b423cb11429881fd315555730c5b42c5310b71431fcc34740bd0a73651d1731b2a784599625ea2822d4555c29e8ea76a18af21c0af27c559390af2dca913516e2eca10948f22a44e43b89c976448a1a3a176152aa8c25e89a94508d5545d9621164d42bc449524fc14353cad8bb196438f22dcad3d521)
(br 134
(k 8 12 0x16e50ca893f04caa229e9992229e28e99853d2d55c5653f2bc36416e57a960f648848aea93851c9595e15e12249cbd47451c5b9860c349c1dd1d0b709149d4f52c2a44b449cd92bc28e54a8a15e398938a3a8a24e8892216a12249d5128a8e81dc3aa4e2dcc3564953c49894f2ae262a293304a93f2acad8bb49c34c2f455a8a274a514513e53d2d13f05e94aa292d1cc26253cf114f4cc1dd271274b4af4bc28a2a4a50ab1864885449116e6c85dcc329e578a88c30915142a25e94a2bc2ec558913652705c53151c9795729e28e9386c8a3a4e55caf4b4bf)
(k 9 16 0x2cc9e92127227a3d4a112d14f52d5512d4c410e9584ad4f4b430c7aa7226228496976052ae298a662caa58999392ad970f523a2429e9312662ae9c8558f54dd7b096a9e0b717551d212f62cd1d29223a554474b326e2429d85995553d3d0af23d510ab966554958c72a2a79410b31429b8a7859aa29ea4212b0f555ca393d2354b15726e5553925a4c56d0a10a12aa9c93315125a5c85e4591668e89b84dca1484b7a762661656353713d17e2c5394c427a508908e512254496aaa266564b31492aa4dd1d0bd4c52f34c0e518d272528915b456d750b1595312921565ed1d07289d5242f54f2c20b73953114f484f549c4d42a24fd5912551c12aa2aae618a2a4e19215e2fc9d8952d51d0b5089122264e52427a85cd4713d28a2b228a72aae1475ccaba766185cd570b9aae90839545242a39ea15110a274548a890e484c91111862bc438b98c355ce50e52e67a8b293d28a242b0a8e9391e0f149c2ec8e89d13e4ad4524214e24c49d470688f149ca890e27e4f92227e398244b11471324785892625449c9d0932dc3942f52127cc308e8c949ca389d8a94844ec2a4bd2fc2f4909625c8b892b11d49ca38a59270b7484e53d5430c313d54430d2115e1ca9984f89d93530c1dc5b9ea12116261a8a1162c4b955c5651d12b1721ea7295123a17657a5e1862862b2a5a3a16ab095715b3d430c4a5570d14745ba8a0f65da4e5982caaba66266a392f05d3c413e2dc539453d4215370b11372d4c308b2e4a3a421ea0f522ca908b1ca5782c4bd1864889d04f1772f65f8b12ad274c519))))))))))
(br 113
(br 123
(br 139
(br 132
(k 8 15 0x2ad2705c88f2ac48412c772ed8b2f617c16e3245c956438b2877a5a136a489387b0c6a4e558731361b24fa620e64f49389b2aa90ab615b29216e9687312c8f84853d2724fc69aee1162f89b5ac2aa9c85d8aba728694728251454c24cab2b62ec4fc9b4c43bc69a92176285270c91292ac5b9b2b18648d514a4f44c4559a65242f648a3e27a468324479562b4aa8244a51565f8488c92ec34c9f3bc2fc5da4e9d8938a0b0e4e450465a8a55c505910a29492ca508ab9aa32d7d0b3172698ab5144e8d92ae49c1b46c9452dc34c870872ae54a5a0a92ae9685ad8b1dc5085d90e23e55d6319610e27d3b5552b0b916613b2fc5c897294354bb09d97e6489b063097152649960a52ec6484c95732c870cb02453d2b44eca52fc699261a626c5d8a2a565b8828908484a134d5527d43)
(br 92
(k 8 16 0x15914d47c2f5251554f4b692713d13e4953b23a2ca3445e90a35855aae10a9885e96612b2dc4fa8608556464a923322443b8928d109124a42b02184525310a1a6255ca4959284285215f42f541276262284484bd0bf106ab869a76aaa8a1250b397a8c8a12625587711920c21cb713b25c50c929312764f8318bd1562dcbf136728b08aca4228a2562ca998962cc8f8aca860d650d47464988ab895a3a47ca18c0961282a294a14a1a64291f4942ac464bd14247c9889b2dcf10bb16556c21cab2ce10e27c4188b15b2b2abada2b649d7314728a4d89ead60a12dc5f85f9161165583993e28a4385b9572cd2b09b07327c5984d9569982ac9f4ed2d)
(br 82
(k 9 17 0xaa92d12d50469850a562828f86995725a3bd251554e427c6c84faaea192f30256c3656127682882a722b64f57d099a1aa08c08698b3504868699e29582d4a109c8abb3a959e24049e9414a450495943059aae56c65afa0cb50cd91434ed2512b0830f6658770a12144987787f0b61dc5f85987350c2663d93d34cbd0bf0bf1fc5049491a1de4181cd432dd57025c9150cb68928d33bd3b55427a4acef1364943bca393d24a69a5aa284189313e1fc20c20cb70ab1062565a9de0b62fcbba860e24b4659a626634ca190225824ccb2a62a616625a56166458be27254c0bb54c4fada2dd57093116a184f8ab2f65dd331430778d362d530cb5dc50d7b1532ee99a8acf8204b712b25a698c917e10659d331761a66597307b56c7307317619209e5b8bf12e5585b8bb17e34c7b13e156498778eeb1827c4985fa86ab827d434e469869a6616a2fcef0ef1a696a760b33440c26896e1264b4d317628a4b49c8770d34cccb26d3106c8a2af65b9332762c628a9593127a2c29d9333bc4d8988a9a7221aa28999455541fca296a2aa4c52d34d1d05cd5b10626c95b4611e5584b4772ec11e2f4ab1061563d88b0ab2cc4d8bb21415b4b4b9b465f817e9590626c4588734c2d423c5a8bf142558bb4ed27)
(k 8 19 0x2aaa3a3a0a149ca28bb23e555630bb24ea99570bb0ab2f413d2925591e514c916ead82ed211b216e2854550c1523245d9431a69389714527c65a761b210232c699560ab55c930d11a64f8d504f825956ab9921a215664812cab32c6aa660cb2c4598d50d327c324ab5142a4568ac962354a382ad052aa64a7210228a51cbb17e2e62ec5fab228a2fcc90b30b32f4478811aa2ec5649d8ac945494bf0754e428498941324ab49c1492fcb50d32cc19d632a64cc2ad6b2aa16b2acb313e2589c94524ca397a1562725e95a1a62aa47cbf26228a24cac9665885e8a39553c42ac1dcb1514569762324eccb08c9272ac4e49896264a3a488418b301744993e51cb50b12ccd315b32c27cbb069a6658cab0b5354126214509a25b810a5b9a21622ac599a610a284bb1474b5270b312712d4ccb50989622b4cb4749b))))
(br 91
(k 9 18 0x24227a15e26d3327e4c51d0294d925e8e93147c4aca183c43c53327e5e91d2143956513a4955905190a204418874b42965651d12b5951f05e9ca0c6b292b25a286a3a4e5c82ac4b89d09d0970feb5a565c8a38a390e93a8a23a28a4b48ea563982248e8952f447c3956749caf08f9562bc2e52b11f12697a6228a262968a38bb49c9b46421c21c96a320aba664ad212bc5284392d1b226c57a3a808354808bb49c34449d2f51449d331270d1142a2854d2725e156998b3a529689392b2f48f94a24e10a2725592913213e5e94a3484bd311cc0a89e2388792f45a89303897a8f8d947412d1b25452b54c25295a8e47c126a7a5e11220c1acbd1769385ea3a57a1a0d52bc262519434b4494d90992522a657857aae0e615e558a190e968aa8af0ab4b56b05524a294d94ac3645ad2b16b4b53f0ab15350425a6a8b5aaa958a096b0a53654b0ab0ab505770d91532c655b060a514b1064acd554c4e453d4b256b5aae0c95ac9c8f60f650cb192b1735acbb47d09)
(br 85
(k 9 21 0x998d6ac85352141c0a695e35ab295883a525c82bd1947c16608514d47c6b0eaac88f8ce8c83a95e41486ac629621a1fcbd1a627c4b1920c919625a321a652a6641c0fe52a6e2c6096118cb23e25a52a56272544a59332bc17a9f842a664dc58c78a3e4b410a8c95e5c83653313f34c3653726d1d08ea5641c5793714b2e54f0c7ac62c612d3f2820c92722eca91de3484b88b0fe528b19721295f4ac94125a958a7a0e11d3646591f28a284a7a6e04b47c3595e17232c9b4244749b9310a549c5142e52714524428a9c9292942922c91f47449c8f95e838388d902451f15e5e8bf053922648999a621d1d13723e90a0a29224e9893f23e29e11e939332bc25a4e53123e17a4e49688520e9394a24e1894ac9893924e52a8a04495e14a3f97a14e6989391f2fc4e4c94750d0d314a2e48f8930d321c23e5d92d3542e4af0282bb89653c5449592d21d1f26e25a2ca8f8d949cc94255315127214a3bd251722ce12d23ea88649de16a9aa0e4c51d0294bd08114a5d8489922bc5c854cbd1922ec8741d2709695e49c2fd37126908988528c913a2ec438af1528f9290ef0870bf0a527e388ef47d511a68e82025489a9620965e8a1176578ad10224c64a428284789e8294912b2bda3e4b4948949251b45ec32a4217611e47c509922ee5fa4e17224e5d91a23a4dc0911c4a505d8cb1b2528c92551f0a51794148113d24e479315441221d45291d087414a29922bc4c4bf3bc4ac294bb0a12e4d34253b0c92322f2284988932bc29a29d312444c4b91594945284a91906488e3bc9b8d614b256658b94c51d05e97217224d1d14a59898849c5e8cb5d4b51b20c949d3925a122325450659223645ea3a14e3c49694a17a32caf4341fc2ec648af4645ca3e1262d65788126a4c4544989922622a28e93b059a3a47c931522bca50af06b23e8e90e04f32c9b4152f)
(k 9 21 0x49c41457081474414c911d63c4cc5451f1765142a42d8a711e24a9b86592e8385182d9769385f93724e8094a49c1f8572fc478d91a220e08d28cbf3544948e92e12a2eca713a28417e488d52a4658908ef23a27a4dd273245148e9328484b49d9a60772c4cb1762f428cc905199226e5e89b0cb434598bb10516c4ecd311d1968094a9785d88e85f88f2942fd0924249d3b136a38318a584655b49c8b1273bc474938949274257b12110949c52d1923ab98778a10bd17635ac624a0ee80880a963bc29635a32978848bd8bda32938cb25ea186482b2a3a32a19091092842ed554ac0b941d1d286172848a197615e52d2f05b52d4248388f49d5308e94b4651f0aaa0212226a5189a9762a51f24a0a29aa14251c18ca52f42bc2f44b4a52ecabb3612d29cc91462d8a892e11f32d4b41c4148e8c94842e428c5248f85cd7b41cbb12e6a8938568b630e5d85d98747441c8fae652c4b9921760b914e23c5b294509a60b9354af0bb15a324a199624e47c6593284a764385f8af17b4c42bd4b0cb2d621a1dc8f88f966a584351d34c14e2cd1d15e8ca5e23a17a0bf07728c1a761c915ec77aa22745493f47c47d214153b012e548a532454450c4694a5fa762bc52cb342427e51c25ccb0bd19625d3b47432d090d326c2d42762d97a57a0e4982e4998579372628e821cbd10a24d454644652104ccbd47498a0a2628684388685ea32578a49432e52b0d515e2ec64a12119192a585097225c2bd370b517226c5da8a15a2b6578c94250705e92506b23aa589741c9892b0c391d28a83a522e43646985da3a4dd0524223a077354b915e34c6889097684a761314348c89884da3226292a964ec494a19312e42f48c87f26a26c21a464bd0cc2eca58b93251d09691d464a293b4dc25a2f498a1a4842924b45ea3a28d190a54ecd34bc9f))))
(br 119
(br 139
(br 132
(k 8 16 0x4f882956142489764a8a927ca292a4f41e51129443893132166284ab0a52e4d315a14a2249493d2dc1221431e4a512a5d89f1666c89d8a109514a4149f13613e548b913920a20a3a89ca7a4842449eaea27a21ca512d04911eab850a76a295627a254b18870955548289b2dcc90112828908ea509762cc284ab03aa425c8514a11122ac9513212a1211d424c9522c204484870f27a8a08a10f2828409212920b6498fe093414912b41fc26e9e8f21111fc950ab26e4ed050ab13d20c9b911244a513125a2c24a94d14a26e2554513d2764dd05274c30ed2862aa4b49ca7a286a08aaa8a286ac89d89952450cac94949c4ec21c8b51c4ed3709d9552722b53d30651c94aae2621da25a55d3d5544f4a295550c94a560a4a764dd8313b51cbd89cad64ac5d8ab58c11c102239860a549c2653b1ec2944e8e62f64984ec7b0b3172398ae2ce50c8705289d4c44c8ee0b24148956cbf)
(br 150
(k 8 15 0x9b89b9562b23c8ac8ab22c60ca397e14d2ac9b9452aa60d2f05b89f2545592f17e5d8cd8d316321d1f25211f21d2f27a27a5f9561562a4598bf08930c3c8b613a3d8c38aa88f15947c9527a16e9784187b2fcbb54c30c2ce5d841ae634d8b08327cd5826caba424bd9b4cc24e3d822c2b52161c5a9862ec30c6493617616e284c30f52b42ecb316c1724d88b14d30c25e4d9424c430cb34dc21a4792f0c32c62789f09f21cab0a513a2ec5995516a5fab61452ac3d40d699840a3e2b25593730c284a516928aaa92a08330c5b8ab10e9e8aa8a50ab4c4bf4ac4e48e9550951212d459c8906b11e4e84e84ea6e3c84ea7a618d304a9562749e9760b51566197e0ab2fc6a84f88f156142498aa902619ea09f06b13e44ace2ccaa8909425c827c7312a26e4745c8c31ec3b8bf0772ec498ab11e17e27c872953b)
(k 9 17 0x4ec4ad630c31629b82fd754942b6baa622561b28e92515b4c5870989b24585f9371369784f88e94a28423a589312f460d4934c2fc34cb125e9483987a9361b24744d8f2137514789864ec28a6484f96212e5a84f97a136514b709d84192a5a986ba82954523a2622945ca7626221a509366987a86ca3a28a13613635a3a5884f8f51364349509b1063c4a29861764ec0d64f962b384dd4518682869a5eb1a6614926c30d2b2762ac14a51c488535252c43d52914213686ad22d2a09312a413aa48b31562fc7a8959472b2459572761620a12acc90911865e84796a2924d8b317eba8c592b27669a8a0951662d4528f21220fe529762744c4ab2c66c818cbf0f620c2fc8b11e26c2b661cb109d94a2644589293a5f9862b658cab3c52707908b4745489f27623a698b713327a51cab88754c5d4d923e524a3827cbb50d1d0d314949d450d30d32ac34cbf4ec1e48293e1a65597a1a65a8c906513e1dcb107907727c559762fd311432ae49c8b02f9562fc23e498962622625993e23e43899a8a49d6324454c54c7696b28e1a699a9210d47450ae613158d1126c50c0ce4ac9d8a495648aea1225ec2457322c10e1164a89ba0a2fc910559225dac60fe142126588aa1263383aab22fcb504d96a1574c49ba0a5b458ca98b1136928a1a7a4ac0fe9882d47f5644a9295542fd3b1e4c34e42d41d4a11aa2c4276618429366487a92e0974ecbf0ad9862b6ba8564c32b65d827cc34ec16e2d8618f643856d370f551c9b07b1ea474b589b936c38f22e42f67a84f9721271ea5689526e2fc5c9862cc5d85f8c908897e27cb90bb12a2b44dcc91115c423c568bf51c4f57530c21c9b56c0be5c89b5ac8b08723a26c4ed3334d21)))
(br 131
(k 9 16 0x1429b816a4d85b51ca19262520950b119247864a961fd2713f414564848bba3a51956136a3aa6051a4e2e4a393354c7b056cb934ccd85b1062122825149c95656c3249b54c2e464a9609334d4321c0872425c84193753c294a6905252a2896a3aa389ba864f816c930871aa27e4a53916ca5a5a2729382d8a5a723590e4dcbd16a57849cbd12e2e47b1251252bc5c82cea5a229682f46b19223d192122ce4b45a9394749f0538f623a8298e1731722445889d14a5447b2ec32449c2384e95a25494ace26a4a413e3da5a508a79674f4828274a12c44e46489516a15e5d94b27a4140ea579624785a8bb1252444388c9250af1229397a324325091ac27e10e96ace8e9569d8a195309b28651c49d5314324249d9b2661272b44249912d284284255271224cc2bc59cad12a9c8498af4259b4ec5b03b82549ea4e24eabb0613d2ed47266b189e935252b592110e14a2224daa64189c84790e4149e831a47b0654d5b08f27eb98a98a990eb3823d2755cb5849ca292d59c4a93d0c91ec8285096217c1624148908713e17c951ac2324a95924a4f48289f96247a765584753d08b5644f4590a29625644a8d6414162939420a126c2848b15655521045a421ad434dcc3)
(br 143
(k 9 18 0x95893992155644c34844ec7313a1274ec24ebd9562dcd90ac95510e186b9937156b187a82c4489475acc325ea586189103b986578554af21c21c4c89392255a769c85c8b704a8418a5156a8a3a156a59272f4f11630a69eaa59a23d97a2bc6483daa2485272ec638930af51c49c5592109d31c874ec12124c2a2649569daee09f92e488f504fcc95dc9b8771769d8bb95e51c4cc7b5ac28c11cab16a2cc5d89d8ab1ec49a5e10626a5c87312d16a8e88712d12d52c5d5213d4b7151175093156b5a4212a27649ac60951325aa9629623aa89222a22ea9393a16a2b2ba9354cc1121065aa964ac498ab4b4c346424e2942ac5dc7730ca383b9262b25b92a28e2dca31630a131c5b82d54749c58cab52c2452f43426ea988e95627e9d92f28e09d976324569869082f464ad24cca90c327505055c4b95314a648af10e5dc2947a9722ecab02b45b0b91523d82b84490e4b93731c5ccbb0a51a20da649569d819255864a96a994307b2ec2bcbba8207b3258309c9ea1065286492a2ec3dad62a61a2ba8b5aaa9596e0d10f65b82a47b31c4ec930b7106234bb13710e0f6494b712664a8e0871d42ce439ea112928508892945a448844aae63c55d470832dc4e467c8921d4b13b0af09123c3fa4e4dc2bc3f8a10a12445709d0da5b8aa93b1564392a0956d469d6715615aa69394f41cc50c95947284284891921125c9254844ec558a10b72ec24a4893a0895ac498b72b42b54b13b3250530d09)
(br 147
(k 9 14 0x1ad4b25a1471ac254831765e8bba920bb2f5730a3a962949497e17a26c51c5f98625ead8f6057ab25d85da5e50ca58c614554c544544ed4e42054d26a474292364968af54cbf0d614a63ca307b0fe1924894b27258c8e81b9369795612223a2ec2ec8f0812cd3b1360c72f29d84ed6732412d62c6b51c2bc5e864a764792b21c1a29d8478810af564b197620c4fc2d53b47424421c48a76434c9256558a399d16328e4ad8f2e62a22b2789455242d4af1572925cc2ea5a95158c64aee12a264544911512742745648f51423cb511d2cd3b15928e4a49da5a61a322b62a24e4911912729d89d9721a64d84ecbd18e14a5f8a49472b69c89093b2a628e6c8a3a7224a5faf61472854f21ca894712253c4d9394bc4ec9c90e0baa592b18c1591e2a9af217b0a543478aa6c1821d4f047a72a994b5449598d2c61369ca5e534478a9b4e08f54c870c92c6c1ab62720d65d89d122272bda76559353c44aa428e8bb10a24458c9d04e97e52c4a8874b44d539090af64e498a8e27234e59aa228e2724b49517e869868885d93914e3245dcbf13b0f50f5276768a394a5f8d114914a20c4c98e18e4ec4d8b397e648bc92911e5590e04394a34c5c89e9762ce5f8598b09762249c92a9d8f60a518e18e6490e0a111e4345992556421d4b0d128cab54c4ecb092d28623a8884493b29a4745292d08e12a5350d6542e44b4ad0ad23c43496863a9a508568ca13d244a55d4274598af09d97e1664c4792942bc9693b2b52530d09)
(k 9 18 0x1470c328e0a327d2d0a394f4b428d5321c30c438f52769c8a79391b255ca896eaa89c816d2d564518b128429c5b94712d1862ad5712d365310f513930c5582f53127ca7a9613e5ac29e5c8c31ea5089b8ac8b90b929a8e8439eaa3aaa9089095913e25c9f87a92d2965b85b85ba8eab85b95616e4fc30d210c30b927c53a8e13e9d82c4a716e55a628c8ac88e96e15e30ca789713e948242618a35544453d4dc1324a4b729e16e9b8a354c30c264b885ba52ab94f63c53c6190e04857553d551250911b2318568a911a9087515524243ae20a8a223657527a4c89085292528a618a1a7a2fd2951c2dc4c557145284a7850aa64dc4c41ad3730cab016c6990ea38772ae25c1924b93e17e9b8509569da122922f41229f9b22e634d330ab09f1562663d94b29434c9b51436455cf11534e5310f109909f2041ac9d90e2ce448ba91d21427cb52e40934fcf12a20bd475332443540d12d52d4749888eae64d8b193f11d13b544958a8a5a5a94b09f484999ea8c827c4393b1e43d46c9362625544c85e8bf3549d89da3a48842853cb921c18e3c82589d8f6428a31562ec53c9da3a528528559724da5a14a4e83685b8a89722c4f50871728e8ad8b926d210bd1512949d8a10a311a23a53c9913a2944d4ab14f2844f9721724885c8b71764d9e2888a489089f11d2a24e4b7139152559ea0b717e325212c65148e90e1124349294a1ea5ad392625a4aa97329250ca293b474ab94b049849aa2126a2a3a9f89ca1a494914152f)))))
(br 131
(br 157
(br 85
(k 9 20 0x1011928c8529522528483185aa7e1ac2c4a99091591629fb5e27243a4e0f619c08a3889c92d28a448e521c24e2448712e19cad0b115e25a0c658a4e23421c529524788c91d414465572b6112c68712024f4bd9171274743c52909113a23d19135234871641862bc43a321c4469270f111a4b45a8649524448c91e4a84b87b17b11911c2f45797549c4b48f21ca305a94530c438e509691e1764391149c468274874d4244a90245393b419e395275644991d22212a2743aa6a578d6b3828c21c890c619d270ad4740a32bc8e91211d5447111a25a21d350518439a22386491229c5aa4e18610e648a74f4590871511526491e08f2bcb104d4af27c2bd7b0649528491d0d10c69383451926a474938968b523261ace1272c46490908130caca7e3588c8e54157902aa6a54c9f97b0af0d60a94e49513f2c428a9c89a94554c7290e4f52722e508545092661929389c97521254449c49d6725423d3308e93959cbda9641419c438d61389385292707b10e19d395ec47448ace17b544549921d884a2e17f15e4246b0952a28e84a847a4e4d539032491545054fd1f)
(br 155
(k 5 9 0x9f255354b4474aaa8a27a8484095517b4655114214e18e284618f69384b81ad2d27c8292709f29d43)
(br 45
(k 9 18 0xa515e23c6789317923e4d42a4ba8e549c8c8a7a5a11d4e49a89c9e2ba9411ca938479521765285794293852a8696896a321862ed4559c870a102b4bb09930c2b4464772bc8759c498d659c6491d0552f46191921c23d170af11e30c630a908f2947b12623a49c5d48729c9508b91d394618af41429496849cbb1192f48711d3942842b47290e5c89395e1ca0ea578a933c1da3d87690e848a19265185e8939422a45288c94e18e1423d8a708e98e4983c99e2bc61a7a1762a44784994e2a224caf25429c234c713930c30caf4141674b449d09155544678f615249d3911f0714749691924ca361c0f65288f1262bc0ee5098617b4e4a290925a1512ec5ec9c9922bc8085d9ca142bfa4e1ca24e4d539212212a288c89391f2ca9c9455ec4d4938a2a3296ace4387890928e1521529c90921c4242b55111f4e449ca111e67867a6619e23259c8714a9685e8870a52ec5c8ae11f42461d1d232499460ee1220ad14ab39762325e81caac97549c969192bc8722e18f1dc2ec8711e3d85e8ad14a51454926111232ac94e0913242bcbd28c950c327245c30d1909caa28e861a8a82ae613530c284af1a22b42b435872a0a638a310e14630cb925c21c28c1525e8ed232438a50cf3446a95e25c5b4a893505eace2a4244a3464930a911e19e498973242325197231d4b)
(k 8 15 0x1869c8c91ec27a5498e1422a42a4464c31e415cb108f1528b9761725445492927c2323c8b119e1511e49f2bc14a54857a3282817a9389495233c7b0a927c33c4fa32518294b10f230c5188b91e33d430ad11927c17a4f8b21522f55504f88e3b88f08f06888e439460c66381e56704644721c4b0be6788c8d5087344464c908733c6392610e16a21c49a3a1192c42f24f90e8c93e2a5670ee67821d67096a322549f2f42f53f0d118c18c4f9265783b4a299e848d624a54410e9a9514745485b4a89268f82c849a3e8c996a581c47307321c31c9a857a324981648fa321e29a84aa86618464932a459c4d4591450b28c81cd0950c630d118e26a23ea89191471925ca663942e463a123d86485688ca3e2a82b51f26a3888f91a0f6548388529862b447135284cb0af16a08e91927caf32c2a50910931c424c91ac97))))
(br 97
(k 9 17 0x1594e44793728a45ca392908faa21012b258823d9b25443a4e5582ac4a53f09751d5162c47c9fa6a08f5244e4a49455cc24e9c9452924fc9b09b544a3850a6e2724dc9faaa12a27ebc89395928422d554d57b11925a11e16717613a7a2b92a1569085590e41b063062a62b8a28a9a7267b0e087176c19455cc2848696709eafe2e69c9062ce8088688f0a12545882d86759cab5dd271170acafe03f3252702da4e5453960caa84a45595516c24e509064da7e1211214a4b99064d5470948d9222b69772a24d48c92703b87b1169389393928e45d5909b554a14dd5b11917f4fca2812a41a8a4dd4713727ea988493f47d6b03b88b49ca6a7a27ab3a5a26ca092a30649d3f1364fd272524f55322e51c8f906282b989f92e167043aee5da4e12ea3aa21624144b4949172845b48293d5544a5514dc45c9382d52728e5444f54505aa3e59d3f20c4fc97058a7a415374656315913a2644a89717511758c58c9ea4a4840794d52109b13a444ab135495595ec11f20a3889b071445592525155102f5451454b5671175d42ac2e8c926a828a2a7a484244b188b8254ab20a4e9761625c8489632f42149099251d5946426c19c3b85dace0c64788693619b2ec23c5ec672ac6b5dc2f2cd8ab26e56d5349d3305ad591624b410a4fa424d87312127e06708d7b25a55c33e1f95766c8b0588ce15d5b0509364f44fd1d09b4a422d1909b13e2d52123e4b84857b12d5ac4849709e0ce16225d4912626e6c85f25a13c9b61c1a4364509164dc36422d372ae2f4cdaf622e51c4158356c24227abd9532b615745d9b22d8709b1ac1e450890a5a61c51c3597a12e8fad6238a288f13666cb589f2ec4844d44848ba6e47c9691922c938bb5cc27a484938a11212e417ca522c5d89083c8955244284290e24c42450885122b28a38a510e6c859d474b49b0b912a21c9716d43)
(br 103
(k 9 17 0x21cd326a2b2605791531565aca5ace909251352b28f89c9352524b447d215b425a22c9543466ca19632b60ad5242c51126c59cab0870a31362784d9432ce318484ad31d830b3863ac64db1e2b61ec5245093622c55aa62c607958c509da4044051115b4d4404999215640d63195b2a6728b195b0ab60c1a2acaa69c95e93820cbd12d26d4508fa722b217329a4a8b54e41caaca4a29a4dc18d3344410e60d6714b2221ec4598ea085953329a2f69e8ab63c2729287954d2709c8b15654524415220c2854509f1d450d4f51c4089a9472b413cc9034ca5a8e908a1a5a28ea28568c949c8f90e0e650c508a395e1e249c909162448f9625c849c49d531534348fa7227a24ea9aa226e21aa9a8a272172458b550c50c658ab4b44b4a9a4214922262c96a4e2b2324428b517226d775944e54908566c2b45a92613e96a8603195e2344d893122b3a8e30649d1f11f54d4b4744f4a29291211ca2724b5250cb514a91211fc0b6a3857890942a9892a962ac9b056a7a4a5510ad8969aa2a49294551cd305358356c58d7b15650422d9b0c915ea5869b1e0a14e4a4aa6938a28508a30a34f4474929451ad794dd09)
(br 139
(k 8 12 0x2f434c5e92a1634a49690e2862aa4b4d326e5885d8a90bb50c69a0a0872b696aae2848f937286ac93f0aca5a998969334f425ab38d30acaf6508aca865b5212e41361762d9734e46987289c84394334d4758c564aaa6e07327c16245ac60c750c9b1569f8698ab14526d5305ca8626d21474484b98548c393641851c834a421cab056aaa9b810e5d89b12eb3854ab24dd6304d9522425caa62a62ac5d9a61361924f4ad10e354688509490a5364bb09f1765c8d350d09)
(k 9 18 0x14f1369f8c5b1e24243a3a13f15263a122128f890869a3a57820a908588a12e44b5091014a42e51923e9f83f8af13e4344da3a1421352849f4dc1372e5210c942451529086a7e8e887064a1223aa788ea6a8f81a28e8e52e4908950a123e588809aa2b22b21a448a7213921c9494a23e8e8394a52b4bd0950fe2445484794605921c51ace10e9085496264a4ea982049109713e142588939465c8518b92941ca49c80ab24e4af12751463d4f4ccab14b05e8c90bd173564698c94e45cd0149c202938c94845251d11d43421c424c923a8faa62ce10212a28cad15e415534cc2868e8a9a1252c930a12664faee050d6512d47c948a9a4227a4d494af6224b921c24a47ca895324215b484698b4af6544b90a5514870a128a4e4499252664d8909431964cc5d8c6a78369214b49aa962f64284a92d50c488969b22f6242a5aa214b4b4e50a5a5aa28908bd54c5449a816d9b50c2f4d307147d390bd0d30d332d6316326c27e6589b05e88d59c4d9352bc6984bb1643432c5793947d4b04897a2d44ba8649a3a1461435ec1a64d8ac89491f59c90976cd9530949a64946497356c2bc4d8d352c8742429417696890a8a0831a625d630bd4851d034c59129284b956c8705486997612d34d5b21d091ec2eca8896ada4d44842c896a86284b912226e24252cb926c444a5050972414294bd5140ed5444d82e4c29830b296a3225aaa90d52c52c971834d41051c55116346432c43a6ab9890a6e17b4dd434744845c8969aa0b2578949a22ed0927d47)))))
(br 143
(br 132
(br 91
(k 9 16 0x29a559470b322e4fc2ac6252d1914a49e88baaa2f69bad6ab84dd6b28e45c5ac9c85ccc7252a391713d4dd7b1ec2ce4188b8f60f65597612d0835553929a12e2ae2ad6b4fc554aca6e07b5ed4760c66ca093d159242a794ab88791462545047f20cbb17129a1315ec9e9271ed7304c48327a5347b0fe2ea176bda82b586192e2f6474a8a6e0fe1061fd6313d0d26491d092a4214a519761215349e90e55aa61ca49ca38a91b4528438d22043c89512910e3f8722f62cc54d570af12e9f85993f49c394aa9391dd8317b13f51c2b472aa6a0857857a7e1e4504518c4aae498670a8ae2438909712a63b8a98a9aae2a6a08fe258568ed1832a45c5410972822ca728d21055ac7f0871a24a85c47710d2cca3aae358a08ad0ad54c504c915315aab91d07f2ccab52c08b8b315a12e9f8722f6a08a098eb58d616c16c5047f1465d95750c2649482551719e968b4a7a1212ea418b589728c5ed3d50445c518948c328e4195311766c30c9955412c2c6d992e12e2aaa0aa62820b6a98b3975242a38b3a72cd90e0972c650d1714625452825ca52641ccc316721c0b64396b2f626451a8e0a35ac234519ca355292fc282b59172a60a35acab893aa696956099096a3867b3612e558a88d92d230aab95507f1750835957105d25411cab6255352d2b)
(br 147
(k 8 15 0x10e294c90d52e4ab18ea982524597e19219243aa631d9b024a64864a9a558b354c63b1e2a6242559632865d82f65f9160a30873244a92127e55aa6c184589085594d21c64aa6bb8518324528bb2ac638b354c7b0564bb2ac2ecc912b0d62957b11e4fcab2fc2ecc705f8769724386b2bc2449c966192264528ee14d1762e4b38ed21c6386b0ee518344ab15c2a65d8d51661662acb90ac9662a49b98e14a5645ed65185292b18acace5f8f69d90e2d95a294578962d90e2bca9a962cc2bcbb153296418284bb1663d84a8af14a2765d9531dc20c3b4528388872554b22c54c2fd3b4ac12914ac185690e63d4b2ee50c958fe11e54c578570bb252438c18fe11e2ec9f9630874ed8f043ac6bb9566181d4af18e2569d9592f6276959532bc5482d98e4387b0c322c2965491e1592429d92b29622cb30578a91ac1ad3f11e55823ced09595e558a928ccf)
(br 84
(k 8 15 0x959922fc5d8c751c51c7b1535ac1964b8871534dcbb95617620a648245631565f92116b31c65a2e1aa414728244a5aca2967292b1ac41487172484cf04ac5790e2e45d8c751c518bb1393248709910e6383d89919c394570c924c9ba7605b0ae5f88311627627243976276658419268b82b82fd17244438671aa14a5c8bb153324ab16d1ca27a2b443898aea8286aa72594cf5ec2946489124214b2565f8bb13907b1464ca7654c54c5c9aa2764aca9992438324b1a76242b59770570c954d572ac13b21cbf13d2ac5d8aa9aa272244559921aa5c8cb45c32c438ad15e2cc6a94b048a7610652992498c386490e28e10e499592bc768489562e4cf6245ec31c5da760a34ed2b0c924c2ec9daee196b58968c72ae24c9baa61261269d84999617e438bb45d43)
(k 9 18 0xc309133c5b451cc30c3242244cf14721d710a39262cc9516b2ac5dc4e5471054c49bac628251c3d48705fad6948ab04eae22accf4ac2ec4f44c8870a525425c9d1372b4c30d52e45ecb299209d2bc598b933d531790af15cb28ba8bf9391ca15aba85f8af176595475eca98b48a392228d2b21c1b24389119c3b8b284ca7a3248e828c6ca56ba87b055a564fca98b32449702454f322438970eebb86484ca7a9ba7610e2b432ca3126049851c6d4a4872b451822e49a765297e0d118e4996623a5d82cc9354c5d46388f08f11c23c2cc9315c29428e9d9215d45c92e15a438568a54740972944392227aa38a3aae3646393261a860a9b1e2fe9b89715315c2ec872ee6185d8528bb2fc9b89716624c24d6b0528b315ca992b18e2b211644a2e19652c8717661a862a61461668286b25c54ca094b272438649394dcab1fc16649894849a7e8b8871761262b45c8bf166a58a58ad18e3245c8518f62ed5304b14b66c19ecd84b51c28267ad610ea9a5612b2cc5189309311722ca58564734acbf1692425da860ad0d6638b30b324c2b45288f0a628c258b30c724cbf1212ed3b11717216345cbf04b2ec4b85f90e55817e5284a9aa34421cc9172a385d8648b916c8715e2fc59b0e24c4ac3d89319c2ec7703db0e4b85f8b30eebb85fa6e9d825c5c93710e688bf1112ecab1051ca5d4568d5172324cf5448d))))
(br 130
(k 8 14 0xb72b44d45b82acc3474d906c90a0b74749aaea5282dcd915616e5d95e18619e2ccab12e1ec1aab3986b58618850ab0f63f88d54c59d2f0ab4ed512445d44ecaf0ab3d4989521432944645ba624ec33caf015e3bad68c8b71371fc4754326a4ecc339416e24cf516b17e33caf0ab26630cab1265fcc324c61a3ab58bb06192e9d857a8e0b3ad663ca3a960d65599e488b49332dd51048a2e2ec4ec2fc38a3a55842848aea4d4c33642764b8988a505b2966184895e4986191e10a2624e824d630934ec9123a13730c5f94b276578d62ece54fc112284e515a2965b8bb1560ab3242dcb11421354c4ad1315542dcbb30c2b261861a76398a38a9986135176578579ca324a3a76276a190e12a14f12c2bc5553f1ac5ad5103697a31c619161869d95a2ac4eca383f9862dcbb3d521)
(br 136
(k 9 15 0x172958bb19209d9865a53536415e6c91a0bb11d1dcd91532bc5c86c91730cb71630bd5649b855c572ac2ad2f2762d6679221322f43d48e99e4bc2453b09112e4ecab16e8c85345898652ca7861aa64bc9d83c8b71655ac478b5aa24d4cf22e7284984c90616630c2c4bb5cc4ec4a97e25e3f8439560711351e4b11221323f82bc9d8e20e22442c4e530c10e2acbd3d49513b2ae25651cbb8bda764385e92f2763b937295510728a38a51e4c18c352c28458c952ec294ab0874acb74e4554a8819e2aa6a17a4d446aa246454cb72bc2349d8b7232ac89104196e4d452d4f13d2aaa89722e2564b28a52aa10e54d5314a25ca3a5633c51c5c8bd90e9daa229654ca39372dc294588b94d40ab0f65b94a14b2dcb11221fd3908cac614a5b85caa299a3a7885555114727615e254cf4d42aa5c92b2965b8156a995e15e9581723895e15e15ebd91a9d90e13b14b2dc5c8712bca8ab20a112a9a84a96e618234234a32f4558728e24ec959555445d8752c43f82c4951569a8b68aa8e60cf4d57b0fe53c9c9422a2234b912b30212b285551562ecb73d521072a9628e50451d4b2f4a6814a5e9065d8528c38638529462a65dae64dc5fa763d8a98544c38b61532c41eca513a5f8a893928d3b0bb20c1ca9da9629e52c28d2113a365595ec2ec9d92b0a9af6a58bdad25f94d0b4aa6b2861d634e54721c5d4c892b16d2ca2ca7288f165294365911514354b0b4a76122b9a722421065e84e90e2c4bb30c0bd9765452154c54c9d05f96354cf10871864ecd90a69514ed392ac26e106a5b2e2725593309d0ab65d2b02c4e552c30d4723c11e9ca763444345189c95e132a889d0672c41168e9662562cc3587b2dc7933d27)
(br 134
(k 8 17 0xa317e25cab54ca385fa2e27297893855a2e51c3c52f56454416ea5a722a29984885b96a9f82ac4954b54c2dc7b2720f6a3a4e0f29794a1262ac2fd2703d9e249cb719ea785b89520c518cf12722c49d4b17ea982b25baa64cd770cb60c2dc330a30a352c5f89614b54c570688cf16e8e92624e4cc9585195702f9065b89754c58c958d623a3446c95712ea589397e5584e51d1354cd2f2bc4645b96715951c2d5270b50910a8a9a5a8aa2329683689112e27471093aa23f8388c0a6a1fcd9048a4e175244710d94d53911d2b25b92a091127545752d224e6c85b8910ab49ca0a72232102a88b71925052d2fcc3)
(br 140
(br 97
(k 8 16 0x4a893aca1674741754d0aca7e5b84ca8e5649da7e2b2a185ba9a29a26aa482e4915656309fa5627eb1aae29a2d64ed1d5444fc1dcb38c747495a96ba88e92b11d14b51d5111e29a5da4e5a82454d27a4d46384f5511629984cd7552c087354b29755452727428e28e429223d5690b3a6650ca494713d55c50c4998952c4ec25ca5a3a2a25249516b1969e85f9755b42d5354fce508115e0811e45f8871165c46393a1510872dc8125417a5789d1563884789d15745c5ad4d28e9884985d96a274b14b4256b594127a4eca39430951591065a84495ea6899a6a0b705d26a7296a2e4558b15d521)
(k 9 17 0xbd14678899028c714b4b10594c70bf22c2ed7b08b50d470b70e531c52ca31166785f8bb4ac55a4e1212a4594ba935176788549ca9d83c4a38b529a9380f65aa4eba8988c909328eb29ca2762ac564cf1590ab15952d7513f4f4b29e23943c56916316a3943da660598b533cf11ca93a3a0ab1268e92f055a7e33d3b10e10e51c4ed8f0875dc2f42d54d33d275449109594b4c45dc9b89719e558870bd17e4841c452d1d33c4b48751c3441e2394712f424c5a8a916225c4ea625b84754b17609a9568e96b59c59890a569786246a963256a38b71569384394b09361c27e484931aa4b84389612121ca5a5e10e4fc908bb92e5593714d1da6252709317a49d470b297526a7889e96526a504a49ca28ea88a685aa3a4d53f26628e9399e9d95e176176544519330e54844cc974ec27428ea8a4e276728b29432ea4d4f1051a5a9785489d9464bd2121c21cb294d27e4b51712f1522b24d4f11312142155113548427a5d4752442044c96a1224b8b29925589a9751354b4264244ab13a3a9210ab12e264b5121354cf03c51d1944c89d044a5a47428c59d4b10e10e28d2b5949090a23a9a85188712e27e52ca092b264e52dcb905d4cf5ac49947133274438b710a19e4ec5f88b97e264474cf1ac1ad2b5d44ad331562ecb50ab2a42c4488851352756917517e4cc2645b92f28e2f54b10e7289d8a8a8e2765584a84c94d1565a85b947544b499e9386a84ea6221c4a8b92a20b71c4891312d42965b8a399e4ac52c871632ac810478ba2fc5d9629685e89d85acac9895b4cf4ac33c2ad6b27619e72aea2b25d935044a5a2d547484f5))
(k 8 16 0x7289f93d1e4ab963122274484d93d45c8f12b245a7a504958bb3d49c87aa760b2a769c94a1ca5c8788ac97b1769c8d9474908bb2c6a09552d2ab89d121394f51222e48e8909e24689b91d0459ea908fe0598e61fc678cb2728e88f17630c3d5214cd4312125a0bb1ca3c49ea764cc9694a2724885d46aa5a4e423d3b26625a484b912f1624845f09f97e58c9789f9622ca7889ea6648a620bb21c958969564ecb182fd3b1169f8930bb4ccf52a451cbd87327e0f6272bd89e9762ad310bf058d6b4c458d591ac1cc4b5631565ec7b2565c88e9392424384ac55c95ac628243a5a176909ea13f20c4cc4b5574acc312b06b3d4618bb50cb7))))))
(br 161
(br 95
(k 9 16 0x1ca1c4910e51fd312c64ec2941229d9e28e8498b73d422c4c8912761924b9721261121fc479ca1e24598617230c5b8e623a2ec9590e0399ea2f46b16e0e66589617c91192399632b62944f49489e9654c4cb24c2b44891d22c22cb913125223c318970d62b23248b16e618bb4fc24c244cb0d9122122588731664584744748732ca508f0fe2941cc2c48b24d3111d0911874758328e23c2a661d832ca49a761371261622b4649474748b14a2b2958a396a2dc2d53b30d39514e53d44895717a12c2f46ca5656c9d87a8a52ec1fc319660ba9869d88b0b62ec7a91e1251629291d2ca9c8294d33c53b0a90ed152588529e25e8f51a53644947893a0c9584768a55148709590e5ba4e0892b423a439452942947313d2cc10e9391e13d11e9d88713d2a430c52aca098a7a9d95a16527a5153b116ab8d209495a15a4e8a51312ed7b0a5176b2899131244f50a294a2d62cd31252274274122989552829e889252569260c92b4d90910488792949318611623a439321a64b8389922ec294a932c1b23d495ad616cb74242541da568d516e8489d8bd16224d4513d4c43241e4bd16e2c45a89e8e68e84986592a25c51d3b0bd0932b42b65892a2cc8b30c1022d2768d92b41d4568e50f22d4b105aa8e2dc970cb1762d4a93d411a568a92e521)
(br 105
(k 8 17 0x254658439394758b2d24fc999221661769884f89710e65aee25610e458bb58c2f84984f89309521d1d4ec2d20a95144e9762844590e2cd2709e865a3a2d4598b751427a56491059922a293b4e4908e6145284ba93912a2ea9792127c6a8ba9325a85a95226265833d312cc514659212924cc1264887911620531145284b105da929393616a16a1fc2f465a3a9c83f9313c4b4812c7f13e26d330b328e9d821c58b0212a5e8c3a764f447498aca25c675055142dd272942644bc9099e21c5e843897294242508872c44844747310e5b97205d9424f8871aa12e28421ccb2942765d9520b61b4a29212dc21c9097224d09)
(br 155
(k 8 18 0x848bda8a319630e60e527e484cf08eab299939212b58c31091594fc7303d5590b12e56b27230c84ac61624ec6193f24224284af64f8d626617ab196e0b192299861d834ecb301cc9f61d5b0909861fc598b609f4e43d46185eaaa285210ad0a530c2fa6197a828488bd30617a63ab218e1b2b187284f981484485692c61b28493f30d5b16645848484af627e4cc3589f92e4e452aee22c15c568a116a294848e60ce0854144a92127c3989730ccb105302514262474e5105142a28f11594e56514504f952998b5056d59282998aca8a729ea1053d50901b545604848618b70bd9868e8a0a6623a6385c9aa7aa4206d4244cc9792113f33cad28a14a6184c96a0da122a28b509f484b132c2724148b1e2424999415249b)
(br 75
(k 8 18 0x2ae9e93b1054c42c583155494948415312b20c726c595452ae30c2b4cb0cb364b4a7a0cb2d68eb060f21165885b8d694a7e12b2c4a3861a5216e439573c427a05c986bd9ca4d8931b255c0e6678c913d0b1394c306b2e53b07a8c34ec3d49b1e41924da7e15a1e44089b10e284618a932c395571b224c4f962324598ad0c91425c91d2d610e30c9b19645a4210539430d3f58c4a42dc688d919213d1ccc34ac5ad3124215a28421cb90d932430d2b1522cc8b1310c33d4909361020e216ca28b923a528ad0c92a427cb34ec324324c192914a5683898665a121b24840c91acd94742ca488a51055254513d2425c86a8cf3d41cc4d9960a516212a5a9211b21364eaea2fe59dab0829361cd6305532c9f8658f213f26c5b30d33)
(br 45
(k 9 18 0x15a12721c84a7612a2fe24c2f85fc6321cad1426185ed2709c8b1242bd84294a6193326c26c9d91e21249cc5933136598999270bda4e6396e0a104690e568589362a52103393623a4388f0c342539266658568b110e2120a508e3c88e9091e2b390e10e192848ce23c729760ce2422728e90e4248b064a421ea4752127223cad1212841e4a92122648714a6383f8c72cc1270f126d750bb25226d09090a8e7295a10e508324872c45f4b30464b112aa384d8a13242c48122c0fe828b1294c302a5751421768490e1ea1e4484a290a4d8b39091fc30c809ca5bb360ce59417ccb0c72fe2fa3245f26c5ecb705298e47a7e0c318e7a84dae632c9d98106453b2a40b149d7b0e67a8c35a42dca48b315233a474a497a244729810874ec394cb5142ec5b82ec8f49c6185d96928a438a2a766c812c5ba7e1cc4fcc327621d57159093976488930e60914749b11d5145548e94a16224c7694716e2953114531219c5cc2454926c21ccb2aa618294548c321c398930932cc63a769c86187a8c30c71fc32c12c639ea4d88f1265686595208b30c2a49b2c430c9c9660732041e49b2dd210c7087196568b30499292b42b448936294c307f08921c4d85251d56429476ace0ae479760bb1fc2ec7a89326cb742587)
(k 9 15 0x7f4e418d451392ec2c49e9161761624da4e1863069c87310ea28a29e220a2c5395242b23c8870b1515811814244f49385a4c3424f518c4798325617627cc318356c39827d3922cd908c60c5a547101394848a2a7a6589495b12f20ac1865a7a18313e659629f83983f89c98621cbb0bb2cc4c44f5451724fc8b2b627215c4f88732d5707910927c6384f9961964785a451d3911d4247890e10e2b8670a513a23c7306327cbb09f1091cc3c9669d821c05d2f4658d91926187a9724593b27c2a415a6187324e4591e0e608130c258369721cc939165082e8619961d48e8852821161861591d17b1fc399ea11d1ca65822c56986354394cb16e7a8318e6ce93690813ecf8e6272242242cfaea58c2b463a1227247847a4e2cd3b09891d0b8a6208f4c46923abda720638beb1809e4a90a2c450af62f643a4e1260da7a8cb8cca8ebd9272129089e82796e5f4b59834fc9b05089893630d2116204f8f2909522ea2029096a0a3aea90aae2b24ec48ad22f655ce505d49b4c4262ba92227e8ea721322f643a12658618b58b70c31ca2445b8be10a11e5082f9eacd83d4371212b24bcc716e3193601b9366187a81f93632c9f09b2dc6b4cd73))))))
(br 105
(br 149
(k 8 15 0x5956327a27d5558d391e22fd3110e488aaa5a2c659c87524951622b2535670bb5945f9224f45a54749c32ca48554b121c5a843846ace9385f262a282ca2845d90e9389f12e9d827d3915521c7305f25a21c4c5630b38a121c4cc968be2c25bc7312d58c584ba873595450398a390e96a7612f07f564458245551169e9452a69883ca7621d390b70b72fc27ab390e9394a2b225a5883fa7a2aa4f4508b32622ca58858887252b3a8a16925a3585aa6217b4f4a3a8a25aaa97e156534a28bda7a9992f2e425459cbb09f0e512a514b72841fc444bb1fc5d8910e622c4f8972849d94a16e21cab0a28b48f29e83b5752b24f4952cc5acb39962ca2ac142b390e5c8264b90992a41655d56924e58c32d451454b4a52fd09)
(br 153
(k 8 20 0x13e59849c772ec6582ed6529232d450aa93e27a59a7625c4bc32cb128a4141ac951314ecab0cb16a26232cab16204b2f4b34744349e8508910ee5896a33c2c4a90b52ac2c53d0cb4153116f2ce5d82e64453125aa6893a92554a99661972e6989372c254ca4aee0a4aea5895513159c8292f58c4b4658aa9628e8658aa93e07f174428a90b51ca588bb4c42cc5a8cb2ac468cf0ab49d590aa93113227ccb137284a4894a5aa293609b1592aa3c81e49b12e244b109b415310658794c537082a8a4bd0d0b127a1369b90d47425d3b0831364ed27294484558c8890af69e8215592ca28e58858a2258490a3210a2c44849ea9a27ab09114c44b49e9554bcb9)
(k 9 19 0x849452722e44053f1375ec244205270b12aa5c8a292d27249ca52cc424969212f62385cd2527a12e4f4bd9015542aa5bcb34dc49d491645142de9ea5a4bc9f9272425249c9012841565bc911474fc5c85aa5a27a848aca42988529751e25a43993118d28e2944c94924e9c8baa5a24e4649693921c2ed210b30914c45d9494245149689ea4e484525472e5671251372aa4fd3b0b94844fc2fd8d0e52442ec5ca429882c42945096a27a16a3c9051622fc914c443a721395dc4e53b14926c908485314b443a3a10e262262ce97a4b44349693627a1315549e90d5b58b0bea7ab284b589262a489ea76a28909310aa852a72599654f410e9e8772ec868b742409b2ee4ed391e29889da3a21c2c4b911d2629085084396e8484ec494595fc2f49db3a595455ec2cc5945da6217e868ab09c99f242988244bf4358b0a29761221dd3120221c2ec9b59c59d3b49d530b31012ca2fc1425a96a4045896528e488b99365a85aaca4ec2fd7b2a5390978bf1625a94a6341624884d852a725a98d395310912922e6494b50bd4dc2444ec24d0d27e464aa96aba98d048a6272858ad28e855486a3a26c9c84fc914c4f10aaa3a136988aa9311b44388ead29683582d236a5a5889697e0da439722ca1764d8b9096a922eaa38da29425e4e4988889625589c9662fc5a4bb2441624d8ac8ee2dc2c4ab2d4202b383d9669da4e2621224b5551311b44dc7f1375242fc49c95435090a50b392627625cc48f65f85fa8e4c427e5f9471ac5a454d5526e2cc5096717f2ce9d9312c4284b393b21c4e42c5311254ed7515326e2aa9d85f9da24a4dcb1202594494b3a8eac84c4bd28e4ec8ea0a3464dd2f51563)))
(br 140
(br 153
(k 8 15 0x4f4baa4e10aa485d5775145d53b055a7a2fa5d47116220a42a6220a50449d3d2648885ad3128a51c4b42549e8b1514b0aca0910a916aba9614c4cb1474445154926c4b49e84da3a09512e4156b1922dcac9615149d8e612d0ab9ca9e96528a3587884ca8a58872a425c859d372f44193e26c6a83597225c09b1069884d91e4bc9f31c2d44d88f08f2f45c99e2ec25cb31592ae2eaa08baa424b44b448a9217512d452acf50b31572825b86a90225a514c917d56425a415572422c4a2b3a2563948e9a104293a2cc1e4ad9732422c4b55642457d0e513a27c2243f921214c90a2a5656cb75d4565471591624f4594e544413aac817b59479564e51e20f523aac945192ba921584c3)
(k 9 17 0x3956713d26e4b425aa29e208f51caca7e6185c861a8a5d430cb31452824f49f91e9085a89b15728e968619ca3c4a38c926cab8bd09b2c451cb50c91cd3f0c928e39426c9d514116c689b13e136a397228a27a514b288522272922988d88aba5a4bc514a092d4841ca9f8ba94d4b4395454c42ecb33d4394408ba9112ca618908c95345348725ab6864a8a564204691452444f573080ab225a6491130ca391e0e526c488489761864e8729562f6648b14c425a5d89b434202a29669387a8a293a1863d52d1735d449c9104c91d0e549d4509955c25493893b0e78893aea28a4f4ba87948427c4384a89f3c4618930c323c5c4f52ea28e8ea5ab387a8a4a8e2ac56461b5e9f830d2d0c35d43d52123a2425c8274e524425c618913c53109f079484968bb172244b34ec21cba84e8174a9087275670c32643d49519d09162d59394588a082dcf5514515570b35242fc5588e9762cd3b28e93820c274a397e61851cc321a4a8a90c313e2ccb109d0d62a44f8b32e41692545949d0ab27d672920592fd4721d2d4ac23a5d85896634432e958b31a2ce8958f562c2cc5f4a3ace9490d10513659c7a8b916298862c979291ac4a48695b16e2ac9d97e4dc564be84d95b5d4415454c53f0c303c9864a87aad20b15249b16721c1562b243442986ba887244252b095b2da564b293f28e2ea989ca2924c456443a8e4ec26c55a7e78a4e17e20c448a912719b0b92ac2e4bf62c9d878a8a08727c4aa3a1627a84e8bf16a2c4559863585146b14d4bc9b93615659c590bf1452ac2a4b10589864983c93e0f24da620b530d0d15709b8eaac92f18e2c424d450932fcb34b563))
(br 147
(br 95
(k 8 12 0x8b17b4c4c928259450557141294525591314fcab0d90f6156968a49ea2923b8872ec1494046bc55a4a478a4ace1225ec4e8558c8b1667c8b4c45cc294ab25a22c2ac22ca4ae661a1a077434514f525a49498976a98929472922f65953d09ead2598ac9492424449fb2213d23ca4ae62ce27a47a5a2e628e524810b94b53156c9289d61c28e92a7e5d48492d1473d4294594b08da9e8515491652b29eace163176ac9110f123a4045d53d294b34ec5644e56928a1669d892ab628aa085a53b4f42fea08acace61c4c4b3b224356507703b93a4189506322c274644a90bb1ac874b52b)
(br 85
(k 9 16 0x27e4cc59899a621b29e8949334446c8c92c42e4444b11ac434950d94f58b13327a9d83446b0f511658a5627e1062b23594212a5983589c9665889985f4357f0a12664ec4cc5f4841624343d45642d5312c45f0feb18b98b14cc1fc86ab64bd970b11424f41a22846b4ac9d85f21c5a4948ed1921ca5d45889994a3249da5e0752c5591751574ad3d0339621fd5b058a5656c8714d2b2252ab9332a69088e29224a2ca9ea7627a4ec80ab225a26272aae4fc24a908a49252c4acaa60b13243248709e976324a490d1094857f0b51624f49689e90e728648a6a1a4a89e8b14055b23c27a2b48f0a993b23c4aa5a58c2942c5312022dce506b0f610d30c808154912f46491e0c9394a904d8c60b92146b2dc26c9688f0a516e728832d44f13a15b2422a93d12f1412ca9e9ca2747f14913d2023d49514910d16aada5e12d56cb99620f54f4a295b5ec1eaa6941292b1863d3d0832552b14912b292358951654f53b19c594a090129258c4b4d5a761914b55b2521454ac5e9ea2765945255b2725cd3d21d67)
(k 9 19 0x588f6b186305892122c439472ce14d2524855b26cc30b08b156c2c43cab228e4397617626259cac861a42adaa60c30c643861916958478a48a113d59cbb4ec2b2ad8a4ac61761ed3b15b4ac3d456c9d94a5896603c96e31c7b18621a25ea489caa61313d45088f10e4f57b08f0f62c63247756c9b0c313923d3b1632cd731572ee27ebf84790d51c2cd4902b88722c1624591e2dc0bc2dc5f1ec33c23c2f16e16e2f9361dcb3aa621a0fe6184d91e2e6458c710d09b4c4b766c26c2b623c7b0b11862dc9b5cc56cb34cc24225a9788493121ab3aa65d8a484f45891e122424b308f31d731769d83f83446b21d2b0588c316562c434b726c52452480ace4c459d652b216559d612ec4857b04785f10ebdae60911834f460ca52ce5d89b1450d215313c479362cccf09888526c4a84d94208e4848b1311fc1dd0d166618524b392d08e5d90e0c32544d861898aca9e8b10729211dc4f49b28e3c8728f621cb756c20225a318b359cad88b28e27a14a3b85090e5ba5608f08f4e4b30ee30c438438a51660874f4b391e186509769db0e2d8ad8478bb1362845ec60d6717b54ca3898ab62ce2ed492663cab204ea8a4e4b2ace2ce488a916e16716e30d3928e524794ac4ac2ec871ac0ee5d87f30c4e8a91321865e8a50a532430c9b19e112594b74341766189fa921764589b10d56d010a118616e1764385098633d670b39868685287f0b51525b88496910d4b4bb5652b25430c16e508c355c394394470ba1b214aab91e142968d7ae62e62fa2e8baa5a98ab62f6098afaad9872825cc5dacab389c8b99751e42faab9732b672a669e821c8f1860ad23cbb15b27a4a89b13127a2ea2e69e8e513d3d45cd0156ca148483)))
(br 91
(br 196
(k 8 15 0x4f4c0a425a47893655c4bc4b53d09b18b4b45ec5da7225e4853f4c55313d21c27a1e456c50a7e1369ca6235621a5da5a09b106969ea6185595b2e44b44b4929864342a62b6509862ca2caa99369884bc96972b5872898aa6242ab92f1314b4f55148e89f89697230c59830d450bb4fc2e69f9361369ca621394c50105c54528e59d2d2627aac613628a4b44455512a9e85fac625217e54d313d42550d4243d42ac7a9630f521d2d0e5474254a285d54508720d871452fc4b98628a5542552d2620e555cb48aa9693d41a2b492a142a2a7a848555090c356420d314e52b)
(k 9 15 0x9b13d48414d5152924a7a83943952130c4da622429b87aa424a49290d2b2106989362fd3f08285fa12988aca4a2ae28e2fd314e42c45f8bf925414284aa8ab4e53705f1054945f8bfa6e9fac61052aaa291d2724c49f9575ac4f43d44d87aae6445210c34e45cc7aa1205f1e417d211620f65f811c9b56d3110923a4c4484ab1091ed3704fd3126c9c87aa420f69b8278471214dcc30bfa7a439422122550d54c3649b88892111159c4441ec55942528419b22f5310972e62fe59c4c4ac96712a275731ecad858c7b23a9b98610512a4f4a518126e618399375945ea8a0b2a7e2753d072942589729989e82748751c9b86cac61862c23650916b17c2f46c96558c2f430cf55d545088a122ce284c34e45f451c1fd3d42415a849314e55709718623a9b8ab4cd2b0b988317e2ad3114555425a3d8bd11d2ac10a4d8618f6828a088489b5ac3d97b60d3712d24a0e60e69f82c4b510631c9b1e29889b9252625c85f93730c51c4fcbb17215920c9b89b9731069893690860c7707aa42418ac872a0a0f690a6e30e4384c4e52fc55a8aad8418aaa6e0ee56c136909054dc3f89684da42418ab4c425a9b8c318f2ad450831861cc4dc9b4744c4b94cc424a3858ca921c4cc17d6325425a58820d45272b392f61c23a4b49c888a6618650ab29b82f8872ce4bcab4ad97))
(br 84
(k 9 21 0x1550a12c24853d21a84816cc71921e2514850cf1aa3242cc7b28427ab896b28a2ad2d027a7e27ea299613f2de27eab89f858ab6bab223c42fc17464a7a849451012aa5144ed3d05fa1258d5b5dc910638c926c2d464926156ab8cb05b2c69d858a562fa621594942f5311654f40f65e97e5c84aca297228a4f4508958d54b50920210a4ec90939494871310bf1532aabf8a9ae6276b39310874f52d0bb13127a9688b4841169093156c1565e8a29969582ad2d13eb186389897e32c95a127a85d53f1770bf58c9d8959631375dc9da723c5310bb848a0a1963c8b14c53324205f4f432cbf0bf2c44dc98a0a17e02ba0a32c294bf16298898a4abb92211e9da8a08f514871252524cc4ed3f13b484b90659295144fc2729e8f20934e465865a66828f113d51432cb113f4853126c55459cc88bf13b4f53113d4a432cb989e89f4ed3721a0ab3229da568485889517e11e20a0c65f95927a988b48bf4a49ba7e1691565653d1470e52942c4814c41ca9893e4a5330348f217c4fd3b15322d21045a424ac870a2a6e17e0c265a622429489d9371564842accb4f495a127aaf61754b4b117e4f4b5813e9da5aba8d90712ea4b49d9ca9882fd311169589b93158c948275313c4262b19011314ac9e9374e427e1554e42c5636447289faee09678a624892115709e92b62c2fd6311a25e27a9f92d4a4235370ceaa6bb896a7613b1c49fa0a52a8a28a12b5155511e4384853d0bf0bf514968a2a5e485310872429d84bd3112d55d2b2e44b48289fa8a28a9485aab24bc5c84fd312024dd210e52de4bc25ab2a8a2e43252154c31ca289b9314b44c4a158c9b04d8d51a45c8ad85ca5a4ad5712d0ab12a1dd5317c4b563105105324728952842aa2852b0ee4389e8cf13d3248692612d09b4c49b9290915dd5b0be65a1227e1374fc95a7a13e2ea528ad1aa96856c55a6e58c95a1227a2029d89f90925a5d8ad2aa4dd213d56d)
(k 9 17 0x4fc27ea292909faaa1769e89ea760da9ba427a8445212e410e9090d1215a4435631ca8e8909e231a176649292c617eaa91d0a115b2fc558b34dc19e3246b06b2ec4f42fc7313e5985f9b210e4f4a14ac2850d4244c422290890a5e2c28494529a9b8848829090f14853712926e5052d61c17513cc313e27a18e2d53121a5544b48f5cc4a45657526209320d6b61c604728c92aa9b898a5e17516c5a9569f93d25e5d9867aa42244788559372d486a7e0da4858d04fcc73d57514925e4dc90ad20c74fc4b53d0ab5d4225214245548096514d4c45a90d5144f42ac7aa5a5144b51d1214c4978bb088a5a4c45052166d6f54c4dc848969ea23a4c52f12f4fc4b497a8a21c2729889c92f5144fcf516b28a4c48893925e9b9621472ca8496905d942514e525e82ac61290a68a1394b0a6ea289e9670bf90e4dc23aaa28e9888f484444f110928a2024f447a424346447a9614c4325371311ea92a7e1624e420a7aa8a28aaa9591312525155b0414f52229ba121ea4c49493951d63061a6231c4c4484b9a6e50864509272889650b11371562c45c8bb0a133d210ad16a515312c627a4c4908419768486182799e2e647a7e7aaa60b513a58890a0a14d4c57307b51424455498a420f65fcb50ceaea1ed451371565cce50b50910672d4e528a09e9f9866585150d14523a9e88283fab22c465a62b289893721a4f490a222b254c0feaa8aaa622a6555610ab4f5210b55142d5411312742c49e9112d248856427cb16641943fa4227a48835a82254e53d5335ec9b)))))))))))
(br 105
(br 119
(br 153
(br 139
(k 9 17 0x35d4b0bd2762cc2cc588c6294214cd25c2cc7f0b11dc27425c528ed13a2b8832bc294418af04194a318579625d89b0669620a115e5897220c5842a45789890a244ed0f7264284b10af274b30b30f12445c8832f449c4a48695e24ea2857a7610a5c976162162668b925c7b017416c811dc3c53b14258833936244ed0ee49c26caf13a4ec5896a2921da578f61ae2440eca291d14a4c47b1065e87b8284a4ad61ee3d896a524d8b113a0f22753b2cc25a4d8a523a2525784d94912d58d4514949c4653b2ec9f03f81d93e26c9d05094726c3f8812c4564225452aa33a5349c9622729e8968b5484275052ecc30b509119a35cb117330c1026689d145292618a4955058a8a32886ae65a85489f4b4274af26c59cb189e8aaac2b9a762621e26186193b29415caf0652526b97a1812f42849088696a274c331e16a515491491a46044154924430c6ba3a1072844493d294524284f121a2749b0a513d30c6ba5a0ae5793b2ec93)
(k 9 15 0x4942ed190b99768e886927093a1a5d92123251c2e497059a4e4ed1d4bc838a38c79668782c4f71760d719a9786a96a11e5ea3209116a338ad8ada7653856c56d3b15cd743c2d52107b92f2f412a26ca99766b88e96a33457a1a10d2bc484f541c9308e8f626d471471474753b43c50d2f1474b49584ec9c96b43d2724a15e2ed2112b0f62ec49c598b5048a4e58a7617612a4853b3d40b3162939294eccd0bb26c3d44d84e8d52cc5a8599769786a8a393a5acaf46452c4d8a289397a17a8e85e9ae3352f12709b25e2596a2bd0d27c2b29696928a5ac9a8ac8acad6176a092914d252868b0aa6292a3857a4293827658937464434a397624d1d09eace0ce27d3707b11c23cbb16b4ac3345893d15c1ed3b13d13b60cb395f35c19c4ecb991e27d2743c09f14a5d8b10af2744da4e828a98498ae1362b226c4a48154c49b4e13654c2c52b63c5048c92111924a4855924e24e949352ec414292b19354642ec93a1a43c27466a525542bc4da562565642c5554856b04d96223212a9091e58c5348c9212564945eab20f5484949192bd4741cc3))
(br 149
(br 139
(k 8 13 0xbd89c878a8e2762f49ea8a2228796209b272272a29094f496ade24e1d29e9121452124b4a394a14a13a3c8a392a6189e9392c45589f2ec2725e89c8cd43c8488516929657887a9294817a508a294a49cb520c4d89527c5149704a97a284ab0a12c45145584a90626cbb0a512751c14aa2a1226cbf3b40894ec4ec772ec18cbf1561aa5c820d2d08321c5589b2d42aa9690a04c97e5a82d6a292725a429562ec26c9f0788811dcb1524136294bb09f2d42d4871452e42ecab2842844a4bb0d612c438bf1091451ac9714b142294ab2f4f7)
(k 9 19 0x2e44b0c6838538538d5444b5093a222228e9452fc2aaaa8af294a28d7142538f71553b5090ed2f42bc319112c44442125385a8aaa125f8e951c9385e9ee35d3b16f28e0d618d8b0b53a42d4f74642bc888d71110a74247ba8ea985a89c96242408e4b87b8d65e88491d2fc35c7ba329781d4bb13a16a49c355213b42755115e2f451c4e9621ee25a4c47a8a751c9485895e0c65d874ad625e5e8949474ec1ee5e9ae8c83dca1076a6e4a44a5452f44bc5094e25e2f49885d9452425094a1454a4329522bc66a124f82f44ec9a9621da5d898ab64bd191354a44a52512d1da26214283ab628a94a420b94645acd72622849093b2a67b93d06b8a710aa885397628a4b45e8a527654cf71da4f51d1590224bd35c2eca13b44085d94a14e3b440a6210e578358a51ee1ee409728489f89a9622d42d41aca73b44e835d211623a429d2f20e49cbb444ab05894e0ad92129cbb0a513b56c949624f853893a767682e4d74f449c6baa68784fcbda52554a59590a528a20e4e91d222b784088893a3588386b22232e5bc895445144eab6089296485290a346488a8e14a4642750f2223f8156488a30fe5e921089232254af2762525083f93d43c4f45a8284b551c4d539444b115b0911212b293842a7a8895f12113620c3f89f51c27aa38a2a4224293a1215f4f49095943c554a18e90afab2ad8a195f4f42be52a520cea3a0e5d854d2710f2426b8b59534dc4b54709b09f4dc938d712d21e27621d2113a244a14444fc93840a5a5151d0831120e62443c887146508408ab255093b4c3))
(br 157
(k 9 18 0x12525a5e91d2422fc474252b59624f44a42056b2ec28a27cbb27aac84957314556c56c9291e5e5470d52527689e84949128ec69691373b46152917624a27c5d9374850913704fa8e538a99373b43a4ac8bf2425da2216950c5a5290a91623552104649113aa882ed1956c7b94751427525058ad22453d415270a70814a47689117324cad86b9762aa4b43b4b512d2ec78896a7a88876a725142c4888f723a2ed2104983d94a5d85f92e28a5385f8a721c24a286a29764f8509312ac29cb18bb2e427c49cbb2cd0904997a29c27cbb1562cc0d724d2913a2444849ea8a5885a43dd45474928588bb28a9094a82a5e15b1852925452718351c949764dc2944e8571124382d95b11c2645b0a61ccb914312c5cc6305545b2e4cd16a28e2324b4b7ab64a4399761765994e13e1765f85f9da2cc224294bb0894f42eced49c3b4284bb17a6b8f613e29c27c8b07612c27c6305fa8e21c509271ae3d83d8a51722b66b9760b627c5da8604f9763d89bab622c539665885284f8ac93d51c4f4d72ec28451ca516a27a11e93976768b78bb28651cb11394a4c3057058876dd8c7ab615b23c4e85f0bb1532c4770cd1ae354b0ae611294aee19c142554988ae53d470a3a5a0ae90a862525dc274d72b62d48705aa8e33451cb11ae539268785d8a39453dc24c7b97e1262fced1450d0a8ab48a2a429e8b38b39ee27aa18b38a59ee50cb79dadd835c9d2124840f62aa78962a38589260b116c5a8bf1161165c8ab3dc2f4424971ae12a578ab1552c44b4a10ab2d4ed5cc10f2124e44bade10f5bc733b42c43981cca51222bc4e9da5d89f2cd17)
(br 165
(k 8 15 0xbe3582d476a8e438b59ae2224f41ae869113b44654730c086c18570ed5ac415470ed2749f1532d62d25ad474a41624d89b96a2f42325892d1274442945e8d7162212599da1664e8f617a212949190572c48708896255a5e25a24e4256714250c9684fa92a29554a44e44e84e8c316aa38d62523a85e9111fc49ca289289ca6e24a464aa95e4f54709ca8a9494913d272889620d72f42a5210a90a12542cca5145555091452c412920d092fc2f4a3a4e24e5a9da8b8a38a391924e588b193945d0703f8912cc8389497224e1422e52f0b945c1224e93e1666684c97e09f1dcb152445c8c827d4949cb5026cb545c27426cb527c2d4ab0b515627c6d4b422e35c938f60f64b88f28e12726e258979ae4f89791721c244478b91454249c8464ed35c2449292d294ab2f4f7)
(k 9 19 0x43c868878d724c126839860ed49c48883a8e186c18a392643c4252f09308b9224245cb02162604c304752f19a498c352413a619eab58d617245c4a4769862d624c28476986b989485ca8e1426188e962a484a4bb94730c939ea14730c878a39da1211ae61ab69684b52722e4f9162c621213e96849a0a4752f12d57c51d0f0a51213d52712714951c4e4931da14924250a521da2127b9472f49ea2e4d496ab258d0751c43d6b33e23a51d6f2fe61c6b823d0759c4f8c184fae651d2704784792925a90a0e24282aee25228e8786713eaf9170f525a9e9865d8a38334588b94a50f26e49c21d2f0a3a0e61816287887a52a384a5390ed1394a57b21213d4a50f45c14545d1d3dc5ec30d394dc1473b5090b33dc126bda729792d0f749c4dc8691114708735d2f14712683849a1ead8f622e0af2252907483a9725389d16a4388b9470a121c544a3a225883f89721e15e4bcb328e76822e9697e22e5a8888f12c44e4949170b54b50f11121a2c53f0b541c9309d21e4dc2524ea2e28e93824d1707f1ae888a12c44dc939da619360e9434a492d23a24e879050d70ee4982c52717e4f5110d704aa5a6192750c18f5cd270c351c7b15b4fc7b83d85cd0d22249c5f0968be5984b5272fc3f8a71369785988309513d2944bc589424447f25a13a0e64f52d292244bf03d96606e4195e2224d851c2c52927a14a285091fc26cbf09b4b4244af24c2f4444b11dd172ec4a48e89288486b97a3d51d25a0bd4a4968bb1395ccada1a9782f4b9a7e8385d861d2f0b135c9ba7a88814e76b0614e14629cd74a40f68691125e1ea8297625e2c423cbb56c23c23c8914e21c23d073dd270489620b15bc5bc953b43f8588934a44749c93d25a7b81fc3b2ed172ad53)))))
(br 123
(br 153
(k 9 18 0x16a026d4f2ad0105aa022a44da0227e48956659374741564c51d286528498b3085242559ae080a3a4d8d714a9484b51d4ac415271720a712c5149a9ae1ae488498b29ae4d89592d2e42449e92b17227d59096a6e17f5dc9ea8a2b29f89f975256a8a3a0b919c5e88f0bd27d2709689926c24c6b96232c2564f97a2e54711d1ae19a1326b9964b45e8ba95124435cb94bc3344b4b912209b4b47712d5944985c91d2f4cf0ac947514988a7a3a0a3a8a4b52b59449819c8e90a5e96e8c82dc49ccf25e8c93114a35c196788bd28a2d51d2769289384097223c1214ad6b2725589394a19ebb88292154c494418cd51c5dcd712124d0707b1ae56c4d8214658a125a4d88eaee0d65cc4ad6549c32c5153758c36881594598cd14552419c2b9960a912e429391225e85993e6b8408528814b435cb997a28458c5851d0a94c492852a5a65abe558b3907066a7e15c8e9964984e57328a126668cb23a0a932cd70b30a52ac358cb2f41026b9729783d823d5b14e0ca4b4b30b317ab090718f4ac62c932ad5309f24e20c20ccd0ab29c29d1d11d2e44b4c58bd2d614519ab297349d2b2dc4745c8668969361021725baca2f52b04d9662a45e93e4e4cf4340b92dc968b50b527d2b1220812e42586a9292d408517c3f8a933c4f824c7f0be19cb550c0ce428a485b1fc969564d84b89316e2564d81652ac3a88111a2324f48e9320570fea286896e2a4bd214514a109b4b52b2e46b0b90b926c5a8bd1dc5149e8b38b399a28a93a92172464bd08e9555cd2d09388ead6b9afe2920ab4c4335451723162ac4f89b4b59708149c2ac27c9b24e54ca10971222725d52714a5ea561672562589b09f136b589397aa19664ec2c4244ab0b30b13340d6258672ad4505599aac93b1390a926c588868ee12b2622a48692925c589553351d0868f621a498ab12e4eca532d17)
(br 149
(br 139
(k 9 17 0x7f03c51d0b11e22f5270a92623c4b91653346d06690a2f47f6342a652d491964ec524938a90ab0a12a4870ab26d7533210e14d3358b142c08938938a12aa4389394a10e8e85285290a2543b8814c42ac4f99a13e9d84c45593e2aa4394726d2d2d42ca2f45085b92a25a6a85caaa368b184397a3fa124e42eab28bd0bd3c49d82fd472b2a48a18aca9231aa0ac62b252432ccd14911d2f465b1a10a2b25e855996524334a3b025aa9605d2f46a8a129232c504994242ea5550918d43417ac6965292938cd0a54c42fcd54e49104f93628e5284db2e14a2dc5f15321c0d64d8419761765583344190a5b8b10991434c57d0991068c961161504852e42dc2e4a116a2c45f5945f82845a839902b28ee2de2ca564aaaa61022a6c5a961975645655558c2c652cab63c1564d9da1e233eaa96f07758c50c3345c9668cad6a48938939662820d61cc3bac61661dc4b4241ac16b25c4c8d62594705846890a3596e1663b9720fe604a518b2865542dc4715654c870c38e62dcbf2f45041dd552869d8588aa90e1dc59c730428912948d13d10e55850c8726c5553b32c594b68a5aea2b2b5893ace31a07765d6b045b1a52814aa98b15fda11592d65c53d09f4ec32d4710ecf84585ad8b312398a990e4ed6f035ad609f5bc7329651c9b4b545)
(k 9 23 0x6b16625a5b89b47421c908cd13ea381dd1d0b72145099e24e35c6589714e28a0d635c67514b9145334515270954b428aac94e1492e47f63c29c4a9650b924ea285c8fe1f85e9651494b49f0cd4d42522e45d90e32c0b6438cb2c4a48358d713e5e96b05a8659622f48718d470b10810995acb928e106668870b52861dc28ab589510259896a8ea48488a28b32e4bd33c51c8e9310ab14551c2148e88328e5c87494321d2d05143692d1ac909724745997a5b86b8a599a5441ae788b50ab334cb17a17290a5e8c816e59a3a10a48aa604b63c1352ed6b49c8e84a4d71212e4678cd0b08a49724a4872d68ea8e23a33d530a2aa626c484b919a05735c4d887474678458509671450ae6bad633c43a4e55a0e05f9d28e8cd4ec0d719c658a3136b583392e10a54c514671cc53c7f12d04d8ce32c5387f5ac27e1721229396309526c6708529d6b0b91fd8f09c0a551454ccd5942e2668b94b410a5c97a5b8938d71122cc5083999627e0359565342fad69396e24e1cc54cb706b35d8f15c15914a5e8948a332cab4bc0912f4b292d2ac19ab596e4f8ac82d4a2a5a25aa88a2881284b90a2aa69885ca3a05baca27c5590a2a45a99a0fe5e99e8682846b8224bd1424f8cd17e0d72f4b951c35ca485d8a327c2f45dae614665a5e04a97aa3ad6286264b89291292e2a38348891721ac17235a8e54c4385986b1ccbd0a78872f52f2dc50c4f8b9159102264668b91dc2f4cb17e9d81464c4a50fe2a44488732c2d6448489662541225994a5e829e929212625149e9652945248128456ca79594b425c4393114e17a6b86ba920a51fc40942a9859839887284538448a74b4b714f2629d9560b90a92244ca5a28a2cc1d4b9034a4a21c4a4a3945154b728429e508910b71665c8518b349c66c872f44c53b33d09))
(br 161
(k 8 15 0x1011425b8a390d4b41725b97a1222d54905d89b116a390e16e42482aa60bb2e4668a4a3251c2f5052426783c4524cd24254519093292848849192f42528293f0d727e4399617635d2d0910b314e4f84d92d07327c4b4a72ec514cb4352f052a4217b21c5f89f4253b0cf1011315c435c96a8e8c86babe54c40457c5a93e54d0d0bd4244253b0b1a124646b93b4bd3712716758c54d3926a4842fc679264b44855f0871552ea17a6b8b9484334cf51d0705f99a2422f617646545272b2a6228a8483c44da024c4344bb16e1365ca8a17266aca2cc850b717212224249d611394f4b3043b0628ab5833091302678849264d84fc33d450bb49c848b926c9eaca508338872d49b1165ac26c4f9764699a4fa8a405272124e4768992cc5884c4b5176498498992fd4905988b294438359722724f4a2921424bd07894524d3b0b50a299a438a2a7617f51509086a5e4c4295611214a49332d17)
(br 157
(k 6 10 0x1390b2458935ccbf1090a74742ce55848a8a8b9962626b892814e52a4a84ab62a65ec6b8cb53c49c32d1d4045ec679222ad0910927c424529254a4245271ae1ae2f2848bf47537)
(k 9 17 0x35cbd4248e94920226a8682d68490d2ac92a6e0f12f49ba3210d109284b311d2325e89288d32d2f13f0a495693925093956af89341c27216697ae64649e96724a8b86050919e51c3c4a89090d724c5086b97a21a46484846949474cb4bc10e8e92519e8388e92545d7b0cd1e24e48283c52f0933350d1251374750712f2929795109533498a324048284dd1d41c57ca3a4a0b3aca4284bca3965464bd0ee28527244334335671968b88e8cf12523aa3931055abe33c214cd0bf51c5ba4e23a32c6b9054bc2e4668cb45c6d6344dc2ea9788eaa24b44bd310cb11ea389ba7e30a31ab398f12d5cc3b9490912f4baa4e8c85255f26e2e62924d8931554b465a5e2dd0d05f0ee19a474b3101196b38968cd1725fa2e12633c59cab41cb50c589b4644d48e90111d42467ad61962cc6ba5e08d4344bc9f0b1a5e558b712f474679194944dc8ca8e0d18631195ec870b524d47156839291491872be4bcd728e1e21e2b0a3a0a12450116125a404504214bd614535670ac97a488978478d1565490a49222dca39675944646b8c790d2ca8e9073c58d0558b316e428b108512d27c6b8692743b85590d28423a428d72f42325e8a12459949c17c5f87712927a4e42cc65a4a49d6745d4509ba7a13735c26e669091ae28ca2a5a25a98a1a1392124b53709ba5e1fca29ae14e10d2f4a492d4bd4f1061dc5fa3a20a4dc9693d202908908a291d4353f0ab12d4c43554911d15617e9c88e96e102294bb0519566b85646aa925945e9228686794712d2dc6b8874042f52106b97a82a4e1474f4558a3a7252c1268ea6a16a5cc47424c559ae5ea4219e17a8ea6e11e14e14a479010b904794a5e9ae55a4e8385b88e8f62ec2f4968bb59c62d49181098ace968b684897e49d492cc2fe14a9697e4189689e93148449c910b62ad7345d53)))))
(br 131
(br 169
(br 103
(k 8 14 0x8b07526c1d8578b916c26c7f0c609b4849491e14710d2f4b98238a13d47917309b51c8f18f4a44a447a9231e2f4a48869475cd6b0e412b29c58a9228c59cab12710e2020eea2855ab2618484b93d4a10b5841a52ad89392a52c1ccab2bd350c321245c87823cc329e1cc4d8ab1522d457a4217a8e92611e254a10b6334498f528c0f65092b2b60ea56c489361423544890630218c3a49b254af05089b1225785792a514a70912e6284a90488a923c7a85089110e51822c51a424942852b28a618b104852b2962390d2bcbd1672862849489391e3022bc7aa4215e24d4b2d45d05ca5245c1425ca4209b19a5c8a74ac548484c31293d49385199a52cb507299a558509212c481)
(k 9 18 0x928b52962aa8782bca547452c879aa24a2bcb113d26a888d3858a9695823c508ad95e5385096214e88a421722562fd291554742fcd707b2564188f2f41295147a851c9b474a596a2520b1484d714328e136948399168e8a2a965f835c8b094a7e2528782bd291ae2529fa8ead822d29474a597a28a1ea908d74cc930b523a12b4cc9d09988e26627a4cd1110e6b89e97a26650962266498448a71022c44ad6b0d74d42f5390d724c2c51d4a43d48e8cd404ab0302a397a2bc55426cbf24c5ad652929485dd3d26e4ac4f53f15923a9c8c0965292a285e8b5aca525292c42c48ea0212e1ae564af0d724d3345c26c24e998a34cc869272b621d2b1ae1454ad0f2740d549c4f52b274849392424746112113d1e24e8ea09d222485335444dc959090f14949c9212a244899899a2ea38ad8498aaace1265fad60b524c474a2b02525a10458bd28a498285451455b48eb021e224c408a1594a510f1064ac24cbf1729a8604930933d4a497b51c51c51cf52ca28e2fd6b0b52f42427a87494211e5e94a28e1ea1065e947294af0848d756c17c8b21e0da4d92644a5225212a35cada8e27258d372a208b48422d3950c242a3917093475451471d2126a18d70af2ac35ca14fc56c9ca4e0a1126a38499368784e4a885091143d6f4ac11126c9121e0913a4aaa5612b17c3b89b28424415ca315617c4b89335d332c425223c254ab2842ac5193a222274cd12103ca425093912b1211cc77139444b109092b26a508f507744445c930909ea24c4a9362acb5404c3))
(br 149
(br 103
(k 9 21 0x4f5591695944e57d09527ab3828c8150458c99981514b29d2a49512724f42ed4558c545335fc2b25956914943d7b035aca5142724a94559c28a5da66b982e83aa1a141434812fa0ba4cd652224756f1452669a89c8ac9b358cc583024d8b517ab3a8a5fc43d7b12c20449cc5861ae6a6884ac22dea4899ab2cd808126c5f05f1272ed5912719d672ac4d4888810b2a2219a869450a12ce48486ab222248486a9a28a9a986ad84d844b1624224284862d091ac999860830952bc09e2f623a124382848319cc30fe0fe13a4189518d670508a713622c29c6b1a42e462cc318b29d4505c9363f89623a514e951c2f690a861d20b128a4d99a1368e9092c62ec1624d8b916a27409d2c545212508a290628e4cc3b9392541ac1ad732acc3099ac61d221a4aa5a12a3353906b222558b39471228495e8b84383485892a4343f8c60d22583d45e896518538c58a121a9387f2ac0fe06d0ea3f8692e44b07f2ac66c870b91dc5d9360509d24843c8cd0a12d4142ad89e2744a90608108522ca112a35809eac92d2841ac9528c2542984d4a110a4086a895174870912422d44c89092a3b8258830950852045090e12a56c7726c1423595661abe28604197a2d43fa4229c5d15914349c848f22864a8ac9271432e4b10b105aa8a1fd2112a31e3d4a2a7ac582555943429ccd0b914530c4b52705f2ace904d4ac9492ec4e89392a29c8305098617c30c9521a21a539162123f8969512423a4ab6ec26c2eca917a0a126d0916a212558284ab3d40ee4d99a15608b1a4a112a1022d45e867122264830bb1624d9861ea334a71ac49c6185d8b91624444f4a290f2ca2a2998ee4d8618ce176136848fe09209126c710a119c3347f2ad6713316742496825455ace1ea50a421564d4e913d0a0aea156a8ace4dc5358b09d3a5272bd6b)
(br 139
(k 7 11 0x1562aaa29471471471b456422d47156b48b54b44e4142848528c34e4894a45643b9861fc578578c6102444ab2c53335c31a8acf8c6528a2a66162558558948c64082bc6351c21294852a8e438849390b128a9983b92a16925aa29334f4c32ec13d5a42ed4516a968968889493346b896ab299833474a669493a15616a8885a94503ba8aac98616228e6195e47501)
(k 9 17 0x1215144a42f4a29ea25817aa294a2bc5c8e918c6685e82c521252a29ae5b44845885ca4a2f4788259aaac835c74881514584b49552a2515290bb2e51d0aa94e132354af17a155294bb42432c4f42229e9ae24eb389086ba3a4d48888884b5111ad3d5ac474e9145284b10811393d4849491211624256b26a948af8244cd16a1352d55f1ac748a140406b4453d0a298b49c9507343427a589ae24eb384a8b106735d5f0af88d1ac4587f03f87e1c4a12ce908474d711d2bce905a9651ea4d4888d62e4448a721cbb1452ce0d75146b24224219a358e95641424d4285111ac4d9671ae435274ccab1451250af12921cbb0a1222588a6a02bd84186709521cb51092424482c51d2640b15ec5189516a9092d09e8af20c4397628a9997a2521ea9094525a1592ce484872ec4450105710628d3369c4b4067294890cd2427a935292948968242449ea5249aa52a889692151c2845e8aa93d4b4a39292c426a19d6705d4f4748a3a4206b13643ab216a2c45949a9423b84194a5d8564f526a524969474055f11110913a43c3d5214a4484445511112424a55b091242444968444915bd3d143252a39622b24d45a8ee19d5f15959457d5b0adabed3947285512c45449515163459d651112742453d28ea682847892120c5897a0be3a4908674a451c4e8419e21129495e1620e22044a88917c1acaf0ce559760f22bc29a4d9290912acbb12e1562bc4b92928e44863c9b15e25c9d086b1e1211222d4bb12e264570572524e94720d3308305348b17ca10732bc1222246b0be5583388b12a2fc9b0d50d52842ed451dd015acc3)))
(br 153
(br 103
(k 8 16 0x3c87f07a8fe5d93624c478558ce1361364e4bb444c35643f8af14624c26cab02b23d832960a0b165ccbb09323c55ad62f88788ca8e15e63ca3a424444a42a430c4797a26a484954e424c559ca0be1265d87f43c0f6bd83384b2eca5a8eb387607b252bd95b08318618662c59d7b60cbb072a8e21a51cbb050c4b176a3af64d8a297f66c0835ec72936121222bd97628a3d49303c896a5aee0c356c24c2c45a8a130cbb0215451261768cb1628a41896152214a28929591592eca287930c58d270a30b92bccd1ed8f13c11c5781765793a4187f0bb1ea244931460f6478a70749672ec5388f1731269c95631814248474976176418a711e5c89108cae6222869052bc484828909027a8928888b10b1464929212ec5153930c77058cb95642ad4517609b2b24189301dc9520c1dc9b2ec4e4ab30c564434cd2bd17)
(k 9 16 0x62d4f59c24226d4f2bc59d6318b56463c3549489496a32d6725a444f51292329f82f5195142ce2ce6b84e49c2b85d87f1ca1ae06b2ec6bace2e6868c6bb8c6b1e0828e51accd1761291ad454fcab072ab23a407f2ec9529625aac93d0cb162828564b12e4a50ab2bc2244a4990578772321fc28a3592e3d8a28c6588ac8196b38e9565012accd0369290a50a54344f4908ae5e9262e40fe13a499622cea289c92d2aa25a4f545294909760b11fc338810ee32c9b0cb136033996498d62041ac5f12d0b48d6a4835ac259d452acd745c0ac906232a2a8e4044e9065cc564af45cadaf61dc56c56d0116c28c478971261dd8b1470931aead82855b15b0ee23cb54045ec56caf27456c3b8af2c46b04e848a7e20c58caf08f18c6b0b110f28eb398f1ec20c2d4931dd6b0499011b44e8a314a22e2e47886d0929e25084ea5a2b635d112c429a45cb50ea51c5884994a4a845cd71221623a89d126409361554841dd5b12a0b3a32b58588e94a49ea8a135514a6911242c784789092a51474a8e0ee415171452ce2ce2ce9094d1211dd7702791ea38a287745cd70e91774a4a3896a2e1e445c928929362bc45c772c428a489514141654658f4f5630b52724845ad4504091eb3a4e12d2f56f2e650cbb892af64645dd6760c4848c92717759d6b05c8f11d44846a97a5144eb1e0c61d45ea8e11e2a24ea0a28a3c44e94345d592ec4e42ce31a020634e4b127e0b15651706b8be18c8b93a02f8d620a4786759c5dc6306b1195153f06745cbb2acc3))
(br 165
(k 8 15 0x2324948ba8e2ac19c35d3f11104d18c5ea8a03f11c6b972a394324e4380d672a7a35d6b051ca123a5546b90e28ec196b1ec0f135d472224749f92616b5944e52d165294a49110b906b067284aaa8a13632ccd1192bc5a49c92135d4745cb114712711713a58a8a19a9b88c91e2d61d22d51d04b11d24c88a2e1834fc45a4e558d540414526d2d0e91dc404a10d522e24e78878a8e1421ad372bc2bc4d8ac94523a8b95623c20c20c9b12515e488749164745584591e5c84dcaf2721592bd1723a11126a57972bd87a8a324e47423c7a9262e428eb395e5e849ca31471221ec8f1172bc1264449aace5588e9215ec474772d4cf)
(k 9 16 0x19b2124e44b50f0b525a56c8085eb362c52119b02597642412c9b13d7b0969292424e44b22c17a35d5b13617e29c8b121047a429696511646435d1d2ec3c4b116a4984741ae9094228e20c212a390e10e9e97a252a49761164b89493623a23a908949392420d72c5015144a42ec9e97a849268b8878f508103b27e0b652ab60da2ee51d5b24c1129fad614228c28c518cd5dca522e5ac5ed470a117a909124582c65f8cd20c45cd72752909093628e45857c9094522cad8a303a9164393f4b44848e92916b4fc245172b6499620b122c2745152124e5085096a0a31ad6712145d0109e91e28e969190a3a425ad2903b49c2424a5472d60a14849e890a6a425775ec242a385e8ae21a0da5152124ebb890a0a45887813d674848eabe09d25a4849a8bd162b384a85c8b126caf9162d4870cb9b72aac18c19391834a48eb7e306cd89092957d3f0bd2ca2729e843a42525172ecc304849ca8e4d81d99b1471364048f30c4844b4f52b21ea9a866d7d49cbb09b24e176cd8cfa8eb5894861a7214290a2e10f2426184db3608126c5e8965ccb5af618668c604b28595272425e8cd23a28e9686189097a7a8ba25a0a14845ad2d30d350af94730c30c5c8f55ac515172041725958b2f628c2e56b090927284b106908528421c9d25a3d4bb0b92d65e8961522ec9322ccf)))))
(br 139
(br 149
(br 128
(k 8 14 0x27a56545099a62728a2a3a4ec5353d21a5242cd450ab16265813672a9a4f5114cccd05142d666a9a988a491130c284a6ab20ab2bd1d4cd750162254c35342fa4a54d3348e9454cd630284c351432d1d52c2ea9885245b8b32145a4a1276a283b54521a4e85985a93628a4e848ad26a8488b312a2bc2cccd10e65c4d8579114cc2244888d11621c5f2ad270a9a8a1769d848a621426184d8c33942c45145a93e13e6188896e66a1e156292938d5050a4e2d44f85a9aa4d86a84896a398a990e1424c54508728a9d82553116a2624355927657813688962244514ba9422b25944ec3b965292a29112d4c31450ab2444f88911a2a45a8578772541dcb733539)
(br 118
(k 8 15 0x4448e89114a4ec6baaa989590d71cc9db1a16a8e84194a1272d42849d21c49c5bcd743c11226cd714a4742549f10699a5a1222ea999270b29aeb68b1927294435590b7ae69d85289f0912ac6a8868f298a7213b4e44ecd709158c6352711d0bd5553309b09b4744ccd714a969e20be4ec938658e61ac12727cb126c2f4274488812c452c8d35c142489310910fe588559362953d1311961e2a4a5e28e35c3989b0a92ecbf0f124e4b4555491ae21428e5fa76162244cb0b51474b4a121d450aa8fe28a9697e5285f93633c59c9f1322ac2644496e16e514a114517e26455996152284488a28d6598a28a11121761e4950ab2444b47513d25a51428e4190e122598a39312fca52f509)
(br 103
(k 9 17 0x3695e278810af2ac488851761622385795217619a3a4b90a12c47f0af12d2c49f0668a9174244811590a1204b105c9022585c8b14445f0259724b86684b92d2c4548bb22c2842ec30cbd15e2dc9509513c1ca619391362725785ea123c85c8b73a4830af09ea5a4e45649ea8a424a119752c58ca999a25a27a9d9451724244345d52d3356708c86192a969393a42a6524ac93d5bd311590b1942a69451454344351917347419aa69532922c4a293d4c53302747f28a9e850850a8a28a989620ba4c44c4812541391e4c30a14254b0515974c4cd04aaea59c54ccd4344b4879d2b28ee0b752c2dd451022968896b09b912142a58b11252ea515395645144485a902a48ac9451454b4849270832d54704242dd392bcab17a1569684297225aa28509395244e5114f41223342045d9361620ee40986a28af0971862bd370af1522f50d08512225a5085a89396e448a589129240844a7216ea29561522d25152d1222d41569399a032a7aa2a121fcb95942bc5a85090a172424bd0a121221e428af5943c5494a46b0cd25a24e9c89d95923a2443fade1025a86aa1227a4b4a4a1e09d19a2724ec4f9624f56f5143342bd310af474524a694b2a659ca2a4e998988cd05a902a49094a4b3)
(br 148
(k 7 12 0xb530d391722726b830d39334728579e26a93d28e394aa94516f32c57a121d235c136428af19666a6614d3a4b38a4a8a292a585084c8c35250f2741ac4d8af14532c39442452a7218f2f5452929e8438658848d65e82bd671555ad8f292978424af2925f9332ec1749c8605452964c460539284515650f15242d29c8b52bc43ccb050aca604a48a397a13e659394ccb1)
(k 9 17 0x4884c5270b705096ea2a5a445972f622228a96a1e1ca03595e5b85d4d7186968598b713e1dc812542542e49396e1dd4525a5355914a1e40912d4790792bc528b94454b1450894b488a7a0358d71725b8ee25c4d85a9567485980ac1c44b2dc7711a2940964c44b5452cc9f18606b254434b32ac4d99a998a285b85f12e27c13d2dc6b2bc6183b83f26d3304398626c4fa1eb782e45989b1190b9444988d75942225b8ee1565085a8ab5249ea663c429a888a103346b2dc9eaca878fe16949c1ac4b83f93618641850a8a998448b710e4cc4fa5aa38878335370b714a30d450ab4c4a9a720acad6cb8a549c4dc5142dc6d0ac8e65590f65d2d0c32a628a0fe5153912d1454e50f156ac84ed2d21e4e461b1e1395a44e4aa92d5156b13119a5d496a220954b4988b2a8a4e4b75bc1ca5c89d85f97aa285f8d724e27cf105b04490e3584e88b2fc5781f93627c5aa5a0ca204cb51c35c13a96ad63b8971223584447725a3183586b8c6578938319ae3c49f13732c0be0d6274d75ac4b4888c62e4a985147749cb306d0ca4dc7893610206b1fd1112e2845e8514b71361ca888ee26e5798609b1fc4888909ea22468ac878a9a54c4694928a40956999620811729685546752d2faa296959c35cf113b2d228a96a121361ad2709d0a50af2dc4d82f450ace274579860c326c9f02dcaf1ac339564a8534ab1ae32c20430cb71dc26c9f09b11130c6b8fe58826c444632c42c46b12d0c6b396699861d2728a2ce2952d2fc1452c4731aa31e5942cc45a761aa4e52d0631fca504b5532948715305d162a28d513a6189684b5695143f85ea12a38ab02c49d4b4558969521525e8b292d294274af08d284b703f8ab4e42152d4453d0a510f4eca48ab0ab444444b74bcbb)))))
(br 161
(br 101
(k 8 14 0xb14a4808589da1164a426c672ec27aac85153d2945145886b3b4485471292048704b1062624d8b488335c5a4cd4cc1454841065f97613e2ed331124ec2d4b1294224594ed0bb2529ea120ca2c25d850a7a27a5881169497a449ae2b8998bb28e2d6809650a59ae998a594a1654f4ed514650970ec4f4408b55f41026b8b514a42457046a8a2ca2765fa7a39890835ca910aa289094a4c410e58858a4266821ccd28a5a890a129489c85aa664042d52943493)
(br 77
(k 8 16 0xa3858a624e428a619312124852910d2b24c42c5454cc1cc86a021011ac4f47699e24260c2fd3d19e4984e8931aa2e54702d96624c3c4b116a2e41262f99e99ae62625cc33cb912930c5d90a13e13a2d4c30c32ec21cb90c30b54c42d49494a1da4a4bf0274a51e261a66169296a28989022664e472a523c4b10a90da3941027284f0da1d8730732d421c9d2ec930f1176142618a90752e46699e172274678a90670cf15927c344875145158107f394bb06714521cb50c313a33c4f867972668619e242aca212284b51763344a812cbb24449c8927c2fc8d17213e4083b4b526427cb10a39762c451d292026185989f13230c3489c9422b2204a39722c4cf0651332d44089d0b154c504bb0b13c419d0d0f14a43b4bf24d49)
(k 9 17 0x4890909f1291ccbb2e64f42c440494a924f48b1331494a449d010bd5cc9ea960bb294345091094f45c9420ed52452449a521428093d05287930c2946196a21c5caca0fe0f24f4cf2660aa7697a0872d430c2e4b716642876848ad60992e4cf2f430c678971092dc30c871725082d4c326210e5e85ea12498d616e2d815c65cb33b48089d14533c4f49489d30c14a5e96e27a5c9162b22b22664a97a3024652127a0f21ca51485061ace5083c92616e142618cf25427424d4521d65033887255492ec831010cf4f53b02c4a285da7a2d90e0e64f4571390b10b11cc4ec9d4f421c484a294a7692609d2ec58851cb117649a921e20cd594848a517649827e4249c8bb5945292651d814a4106768438971522446b0989da4593b052a52498564c328e4a422cb92c4bd2fc17e30c931656ac5149097a525290a117a28a1fd653b424d3b14b4044b28e202126768b61664ec52c5f8b724c24c5b28eb5817a3fa522dc4f4274bf24c2424489d51c1265ba021262721cc949452f45143f966769161422f4499491021122744994930d33051d3b1942029d8b95845089d9126ac46444a921492aa76849a8e5f8a2a7a1215848c8a29492fd81050a7a27a5484a53d1e4194950792748c84644492621cb109d41428a498911722a424ca52fd652ecd7)))
(br 153
(br 107
(k 8 14 0x4e92d024cb15949685147f2e425a444850b1242334750930d64e4892ac5949d4f45149e85793609b1fc1dc812c42c478ae615626c9d93a05592a5956107f28a2ad3d1912ce5ec9b2ec0dc4f8672c22c2b58af26c558bb65c32e55a7a2f64f4554a394965c5ed6159c2745ecab5cc934c44c49e84ea8a4a40852a49e8d627a474909395cc4f4b9a6228a449560cd2144aa92196aaa021394bc172979e20a94e44894913aba8ba92f4b44e432d5513a5242252d3a42d250462d552a42e44e84992a788b99492aa9ca960cb2a4448a513a2ca4b45ad491615554b0894bc13e54936a282dd4b19626c5281acb724c26cab3350d05ec9f26c1864d85ba962cc7f05893e6583b46b0cd14a4d83589b2740ca4096230220417a768815145b8a5224ab4dc1694b5470b09d2b293f2ea4f4129585652ea1569ea9619a2cab38604baace614c5a962fa5ad3d2c2a281ac6693a2e45e8b152519)
(k 9 15 0x5ac8c8ee23224e3ba962ac2c2554774ec2968694d2aa2f84c54525a52c9d9491590b5976a294b4644c55559c524b385657522258459d4b145505192aac5826ca593a13a27cab090a627684754b04f9361dd0d1aa8084b5492d64e42750529616b4641dcbb202a2acecb815f2ac57d6b4c57327629293afe988a510a14a938cd1724ec4b56f2c254c4c4d513a17aa2a7a14a10a444b50a516a6687689d4b4514528ab27a50850952131404448ed2bc59c1e4af142434cf06690d33cb916b0af1aca691111129a0f696a6229a2bc9c9495542d63894d2224e4559425884d91d01ec9b2c41ecb917a25c5bb160409621624f93625a5b8bd08799e3165b972b582029885a96513e4ead652c4351d2bc2228084454b2c4c31dc28a5544b51d52c4e44fac62b24f48e96328a5584f59557c4749e8aa99a23a2bc52caa94914958ccd65c292cb8cbaaa988c08cd0b14b49ea8ab58ac945145524b0a3259a6e12e5144648680714f4ab12c408b14c57708121a2f84f82589310628a4baee27a4c4aa95917ca513d1225153b1732c21012ac588774c48e82acb10ee22537131434af0aaa3a4c42948e9020b39764fa1a0ca176869260ea12a3a4588a5a3a3388e876a624f89092e0814c45f2ac9b0358728be11a0f625c4d893245012ac17ca513e12e2144f966152578358489291022f82386527c204772c44a489334cb))
(br 157
(k 8 17 0x2aa6b90127a33c05f27424c4e97e9e83a47310225c4589d4c4475252fc4f4558be5bced0a39aa13a60c50aa65bc55a02162126808ee33d7312525a514aa96514a3b49e8678b292d2de988808cf59c1dc43ccf29651c909d2b985894713e4045cc459da6ba6e1560971aeb79670bc1d2328ae2fc4dcc18c08268ed5cc3c88cad6b78244ed59ccf1591673b4bb1531454dc4e8ab1aa2ec26287ade808b09532ce51433d370425736456f0a28e62e8b39769e96616f2429b893057a6ea38811562424242ac848915bc27ab3a8a15629425d212129b9da2620ca59d452ec35c24cab404cb)
(br 165
(k 9 17 0x464809211012522028c894a4ab384253928a1753d057ae627a849da24a0af4948688ca5a28a498aaa929489385e92d292a28d54f4106969272744a4928a2a7249ced0a4a5249d010ed0b91aa9e890a020da2d448a1ab997e27a2ce768b310123219a474bb9094f4405672ac16a43a8e20428a7690943428e9289c8438bf4745a8589452958b15e155485094a4cb02e49b23a2d64e42f51d4f451caf11103f936a38b3334514a3986588136368b54744b42c53933484896a422123f8b093a948242579112caac85253909b2b2889862ca52545121475010a511d2d45b8bd11d2fc26c9688e97e848484a52126585991d2442cc4b509136579da25a44412259a3a1120ee8e8a12bc2cd090b28ee5c8358c586b56425c7b1161632e250a2261830c578b91ac484a28e5212508b991124a1c4b31af1724582bc888729429c8888b194292845a9ac593667a6e0f14e41ac2bc7b464aa85945e836a5a3da6e10e658bd8910911720f62953713a2acb109d0b14b4274af196a3896945242244890bd1fd3d05592d272504489212c29e92625a59425a368b39395153d0669094f47f07f4342d6a2a920a15a4a2a4a0930794e462cb394d31244b1e4b52103fa32196b489c961485374a425232c579622745084a44e92651ca916515e524bf16b2cc2c45094930c4e4939212ad010a2a7a6044e5650854642bc5085097a928a2a922124848c890a7a59848545212658b097a9296d196252aa965145272868408a2b12a48a4929464594215452929eb161494a49e892a721815152114549d6713d29227aa2a5a14559478909109272a49211474b53710926e26e789270914e49684dca5485733b4d7)
(k 9 16 0x558b92723f84449c90f1fc969622f6578908af2725ec86b062ca2d69694933c2cabd9860af03fa6e76898925292679362624dc67ac212126d010bb20268896a7a59843d6516b0bb2cd3d0b3404770849da1dac18c1a0224c5bc245310914f48084fc3bad69b9272f667898a8eb98809831454f49490627a4049489b82c50124c948ed22c2729893713718b22c4c5735ecb3a8e2e624c04b12658c57b16a382bc935cc7b5ac222808529260b6262499491472bc4f51113124e515012c424c4dd2d14752529083093474a28a3a4e769362ce14a8684b492ace1daa4a8a0f62043557f11115e588bf8b292d294934c4bb2fc62c5bc274989214f57313727a24d470a11628084181265fa521262042b9473b42845ba021dd8b05712651c2cc5b9dab991607e2847f25a51c4448713d24cb1058a222424984f4874b4bf03d8772c4af12920227424ca530c0e6499730932bd7b26c1cc27a4e54721e49ca28a38ae3d824c9b26e3f8d58a39264589eadeb58588a2893242768b7a5229216e49a0204f484af6b9ade2b95613128ab2898b021daa4850a021da5252528e2729e81b4af10e2723ba5a2c227e2729689ca22272c497b4f44a50d0a122228a939214044e4bda8ec5849890859496a7a51d3120c5983f87726d7f2ecd7))))))
(br 153
(k 9 18 0xc7a76598ad91e15c16259caf966338cb0cb51c57c7726e0a29965ac4a4a988f0ae5d9ae23a3b85e8adaa69d814f2ec40aa6102b38cd35c658b085daa63b82f8b397656c33a5ebb8589530b14eca70a7094ace6585751c930f528e5d92b13629c514cb29e32cbb14e26d4714f4ec4ed3949c8f2445292b1364dcb556424c56ca19764ed050b52765184d853a7666829cbb24e2ce0c693a5609d49c7b13614a29ca789399a2eeada764dcb306514a4ac9d89b09b29a4ad2912b274222529314dc0cb11c8894314ea393b07f2cc4ec77334b10f50ad94e59cb316714e8685390d32d2f27c28a51cbb89615b5142a69595b0f65cac62b62561ecb312620c3ba9e0a52f41ed6522293852a3a1532d6ad8b59290b1ad69695314d4452b15b24c222598f6668534930770c629c3fa5660c274869350b11d29588eaf6b583faa61024a41dc9d14a13a9e888b0613a67c40aa614524c9489d0d61fcb12ec2ed2f35cb709b24e0af8d69596e0d6a3851c339362a6bb98309cb1a5ecc094517129a6044d89f09f23c5eab260c23c4d89f3356b4dc17625a4a88f0b126d6717b1364ecb3a7a02fad6b394627a59cafa566b98605c84f46730c8308327c5183b96e95895a6e4ec17cad9432ce51c4dc4c44e5371dc4c4a12c41629393728e23811d3724e61813d2713d4dc59c772e49b04a49b2d65c8488b90b926266a560b94acb712d2225893b29c56c5d8488bb49c2e52b1111729891d1451729d8b38b38ee49cad8ada767a812caf9534ac5b83dab64eccd03d88e2ce3b9362a660d372cccf)
(br 149
(br 103
(k 8 18 0x1661722ccb962cb32a618ccd85c84b57c14562c9f5ac0564d976b38ee10d26c5986e15c3384886b0d50b53d45449e97225897a1231e10a5648895362ccd0b908d5cc1d45c8d619a5885ca621ea2cc5c8b12045f09e972434a185ca624d94e07719a2525389b2122c43d4bd08916a2ecb959c870a1ab211616b3346b58c2e531087424284438373d432e0d69bad631658d5f2622596e0a32844d95313e0994f4142278670be31e284470b928a3590e4dd6730c284204a71869d865c1ad650a9906b3b0a2a6b68a68f52ce2625e9115f459d432b619128659cc496154c8889ca6ab98a68a4aa6cd854567222524255610539aa9cabe041b2e6196713728c5b89f03352d20c7a88e17620c5a8b917c17c4b4b11724d8968b91423d44e51129d6b057ccf88122cb32d62d6a18e94ed27)
(k 9 19 0x5385a936768bb16313726d29035972222588a28bd3b444435d492ecad8b3a52438258588d62f45d89b05da4e10619c3f818cbb1dc94ace21226a9384e965202988cd0cd4344c5291625393e2b62ecd757c1423d4a705da7ab385e8b135c5252954c399ea2946689bae64c43b4a897a17a9485c8f52aa0bf2f52953c322948bd5941ad4d0a8a9a9384a59135c19a4ca6a2024f435d730d713aa88c389b8c3a4eb9ab64a450cb99515bc10e3a4a50ee0fe27a5cb5649c1fc61d3d1da4a4d70d70909875152756c58c53c770a2a7a644d75bd8905a8c3ae2b992929c544595292055315914d4849a89a9311d2a8874aca2aa4c4769621ea19a9387a9352cd010a12622f5290890cd1592245293a2cc6b81dc9d1ae398444968965c8b2a52212189424d71513d5534f42729889cad61ea49d4d17f2d6a7893aa626254d3d56d5f09916315135c4e9ea4a43b45090e2143b45441cd090d54e53d4445146b97a9796e2de1292f4888a12c42929493a1ea284888750b7ab25e9351491061fd4d1214a4ed0948bf2dccb87f2ce8083986b8948d726c444b703f4dc7f05e97e20c35c2848b5bc5754c24249cc3aa618f48435d3d2b25b826c8710627d672ec3d421cd70ae1ae398b29351ea3f88313eaf9861871ae1cc658a31664dc3bab61622024f45c84fa5216621c9e8d718d891872aa35c4f86babe4c41382d9da4bc2cc635cc21c519211112c4554ed0c64094e10249c39894b0e0b91020ca5289d35c5cc4094e1aeaf816cbf19335cafa8614e938524bf0a535ce921cbb053a5219a8089797626e3b853a4e1421626b84085484094a0c64c89d61cbf0a10bb35db70889ae28635c810b5284a705f85c9766b955142142204af94ed3850c588bb29d2721c57076815c4e95f22d3d1623222ec872426b89f30d3b))
(br 161
(k 9 19 0x2b69e8ed05f8b11722d8538b122c162a9936a381cd6711e116106b3b0610a4b4a481f9622f55312d25e22d5f2ec05b20a204a70a523a0969388126a5daa651c162538a517a0b129c53d472e41aa294a72ec298938bf17c8b18717651c8f04597251414a2f4bb09d22c9aaa66ba7627a1364f52d242242bf98726a5d9ae1164742fc17c969760ec2045f9166ba76116b59970b52a62a65896b29c176a988b2c210e0439ea5d91e29cd50872754709b04184da5a25a9aaa626a8c90e5ad6705d93d54c14527aa99766b99709e8b554ca7065a7a17e76843976b382049b51d2f24c137484a393624e23c49c9b4042b29d92d147484af8528a3a3a2929394e27624e43a5e08e49c438a389624c9b2ec4eca399a20c07354476849cbb25a3a85d93b14a4489323c9b97a0a288d29cbb32c2ec93893a0224e4ed2f2cc32c59c9393613619a65a6e081514b31371cc4e9624f847424e53b16a999b28e12d14e14d20d2754c49893b364bca397608b6bc53ad60cd27ca985387617f49c5387310e45ab64dc49c2f47a9165f82e6a28a98bd162398a99025d96b02a9da25a4c49d13116b2750115309527440976459ae0b909d3d48b25e57c6b1530a9a5a3d48b2ccb708713651c24cb51474ec20cb713b09393a4597b4f417ea985f9471262848b08717c22c4d8d62766b96226a0a55144ecb547451427a5e89b1452c46d1452944ecb548426ea985bcd718b51c8b09b27d2d1472761ad273b421cb384b54709f0b52852123c116439362a65b858896ace1628e92135c0a64f93b08f13e21c8b16754d272ecc303345ca7613724e9d9530fe5987620c2e56b04649e8d52c22e53b16653967106258cb9472fe17c2443a46a8852e4a70908b129c7a8c316e9b91628e1422b8b309d21c358b72ec26eb583d53713710223aa6046b383f8278618bb1fc4751c498938979272724b5531672a6a390e2922c4a726ccf)
(br 169
(k 9 18 0xa28bf29c1024392907b51c3b9620bf35ca39da0ada5e1622ed2935c6691d24c56c614b91661dccf0b8a9a625210935254f2a214f19a909652929c9110bf08728e57cc584e4bb2dd4f0afa9eada5a29e9a816e5dae6594a391147414518d362969ae30e584bf5cc35c28a6ba421262a2bba5aad83b94f2cc1764388e92161ca74ec28a5f82e5591674255b05456f272ad8b39112ec4d97335c5cd3b4bd3d12d25e2cc6b876a7610e9387693b53c1ae21c968b753c8e9272ec4bc4b53b26a17e4bd4712d4742ec97a42aa8166909455cca39672b62ce9c86ba6a0b73124e52153c1ae9d8cf1474e52d09b14756c26d674bd3d3d45944e4729451663353b16e12618128a588991666b8a294d2dc2dc24d3b33467a5a2e6618334b3a5a25a9e93951c0a94a47a93b53d350a70479eaa784984999a11e43a7626c1625b8a10b14ecd7186908ad8538b30bb35c4d5612dc4d811ea7a8e2ec2842dd2d1474455b1ec584cf0cf5242724455b1ae5853b18693a022b605d9269789797a6b87712f29c584538bf09ca524d435d010e92ed4f0bf4bcb71861362c226cb30ee67a1a0fe1723165ccd717329c2fc484d75ec59916116404770572f66183b8ad8c32b245ad611d2fc2b84728e0fe6185f0ee28e478b31ec35c9b05f82bab617c15c7728c222ad91e2cc53a760f617e2dc6bab64ec53a5e136292c289aac23d41669d93909b166968f515425a62c9d96629c2d645a4e25a4d92f5cc0dc53a8e07f11cc333d37)
(k 9 16 0x14e2fc5d85d8b109eb1e23c35d611315bc9332c6780ce49a8e0cd4a44e8d508d23c9f16f1aa29c770bb14e6b84f90ea7814a5d93e33c2ecd72cc17a2b94514514535c7712d1962b8908ee6b91930ec78c788b29c3a4b094f11e11653a8e14617214a5d94e2aa35c770b925a2929387497e46429c6ba424588f21c59857cd70b097e35c4f43a49ca8ec3b1e1ae2948f035cbf22c8712d26261c771b749c2de9798f12757cb31ec242539310a106725259a4e1022ccb7b6e0e6bb8588b551ccf0bb8b31dc4649894e25a3544a48f196202a2a8e2be252a48a28a51ea53a4e4fab62a22427685da8e14e6789386ba6a24ec689aaa219a545310a528e9693a2a20eeb08e62c20632ccaa8a12625385f0ee166262369552fcd509eade5844c49696118624e15c8c9aa5d88c96f166584ed23c3545f89d04f4a5155354a394e27487022cd74f4a398605f0ee6b8a728e5882cd6f0a89664d56133cb90d7093a9227ce91011da5986b9ea2023d4c292156c35c544e929248519147202aa88e865aee362654d724e4bca3a7aa2ae60cb1d2284488cd2c44e851ca72521d45896a28e56c2c46b9960a932c8f08f27c7b0e908b2c44c45a93e678678a714613133cb91962fc5e84c491172588ee09912929c9f1da2c24744c8615ad5243c8a4ab23021dc8113d4a4cf2cc14660c4f8b115c5f84f97b17ea38cf30d37)))))))))
(br 101
(br 131
(br 153
(k 9 17 0x7b4948b93e0f60812b23c93f0be19cc30c30c35148b861a1aa393615926c45cf501cd1726d4529e0672c4c32ac142434c315e53ca299e28a3c42bd294ec43494867a4243c88893264a690519e48453c6690f4a54710d28a4a4a3b1e1ea15960cc32ac30c30d0d0c34442ad1f087a52a3aee12d51490826cc343430cac9e20b130c66a5210d4b4948b3a422b28f956b582350f23e9daa20c09ae33cf506b90f27d772b223e334484394cf3d44ad452ac244788484ab1e22a8cd0ab3d42c496a8a618498d70a51473d4668d727c2848f956a788f92512d43c0ab3dcd71ca544969593c4494494ab2e6b09454ed3509d99a53c335452b219a4889d9292bc4a4316c0878ab21e248858a8a6184f84fa5213e5889909aa5231c7b16b2764442a5592ac56caca2e668d60cd2ac9d8f147c33c1864fac68686493628e2764a45893e28e668b284fa8ea2816c9f5dc51c66ad605d4a924d4b45c45c9e88b93d1623dc51aee53c2ae4fc6b27a28d3b0b1334ab121122514c335d19)
(br 149
(k 8 16 0x12910635d5f05d8f72c20f128a46ac69d88321c21c78a8e21a63c8f88fad610d18d732766783dc9a8af85fa1aa8850a763984a99e55821d470d727c10eafb362beb193714716328e13e7890e33c33d0d18c2a207315c1da2bae625cd710e1fc67abe5587b840887a5247d5117321e9a85788d2124d4f11630d7584788cf2a42b6aaa6e9d94609e0fc16a3b86756c94abe2190112915f5bc86821aafab64daa216235c571114ec4dc4fd291420715546baa23c45450d51c514868589451564d88495928a5099e2524351f0f11da19e9690f0cf54443d3d25247c4b50112925a2da7894513b19e879629a9862be162969091015cc19e4d9062a517)
(k 9 17 0x19a2a4a290e28a4f96114a4dc650a910e10e8c9372042bc4f9e20d663822c811e21ee31c9491a4943dc8e9292a55509114a27c1768c88e43cd704f952b3810e5dabe2528f821c5e51d12947c715443dc554469672ec538c623e234cf135145058a8a4689aa6e8e84689a942929175cc21c3c4514669323257915616267a323988e8a28f12a443d2d1450a52da21e6b9521092a4ab0792fd290398ab5146b82350f17e2ad2910f4b48faa21670a95851d23e16a94a6a25a5144f458858a1e6b86b9221e28fa32498968929e223e4b4ab93910e33d3511f54435d190439ee26a59d391674b44b854a1219a2aa35ca5212878529092fd2915f2723c4849510f70a94251d052a5235d0f10f465611290e516154459d393dc63863a5a1294e46b9e21520e28fa12558544a4896a6a4f8d914e3dc508cf1092a2bda6e51826e8e88788790228c559114b5350aaaa249487ac213f494f123e25a4fc6b828e3593f2c42c4ad3c48fa3205aa1e9a8878b546443caa8a15ec5a4668c1afe9f896ace9498614510231d1d11d33c3c46380caa393e54a4a05893e35a321da868678435171524d57317316320427d0d1e2a384e46c93e20426a4f8ed31c7888719ec1818eaf90d23e53c7ba7e33c4349f080a2e33d732ac8314725a5ac2c28ea7623a51d350a8a8e405210968c75b42ad2145c4ec4086b9563c46390d46447c9d859c8fa8e4ed1d12d2768cac60d73c43c53b22e13f26a6b91d4342769f95627612d4eca913b45c4649b26a63b064983c48711f1561e24988f849b4e639374ec18ec19475dc3c455abe0712127889d95623a9b99e1252329d91d14a3343c4d70d9434638ab0af0d94ec2bccf4dc9f28d4b)))
(br 123
(br 157
(k 8 13 0x16109323c559524cc55d4345c4ad451e2051a42559434dc2868f8909464cca28ab4a42424cc9ca0a22ea188b952928828949331463c49b95223e515510b38f6af9354740a52ac2c2559522e64693548428d1f286143585171430734ac998588b517e2ac99a2e4d54505494525a8e853d5f484a19354a5010990c62f455430e3190e2c649a7a0c624ca326e09128c4f44f451a3e4988ba861569b9520c650d5f024d2109347c4ac3c51f26e5185689350c7154509)
(br 149
(k 8 13 0x214af28c53897212435631361468c85193d5cc468e612958c29c631fc0e64a41fc6314ab196619a2c66b8a1a8a47c28cf125251441a3223eb1a3a14a28cab0a31292e2a1a124389985149483a9e214653cab4642bc12a5795686a620f14c44c4912ce0af464b306c83b9e25795128a8689490e8e8a29252ca8499e051899ace8e935244731365292e19c1cc5735c26ccd43421a5991d29e58d1f2ac28c1ccb28e614a59973544548b194655a121630b335c19c9b07f136318448e60e65784b8d715e519568c94328eb58418434469061069495e11a21a57831a322acb3173091464318e621c2ac968b588c9452ad3310e156318b68e64d8598a292e0bf18c8b1090c63982d42c4bf514999362522122d54521c10e2fd4521a25ccd50d17)
(br 153
(k 9 15 0x1dc4d92e296578b314520a23286839a3a14d2528691d28e488979ae8c92110d47c29494a0a4b84d9450b38d751c51ca926a8e8a38774645ed1f52c4646b88f20c930d5a9eaf82f682a3a2ce23a47d0108faf68687606b23ebba3215959d8f0b0a1a23e31658ccd15926c394d74653f15126a26e8c83988fac60e60371fd1d5dccd1772a24d424d19161151464970ae6b82a28e866a32bb937514b314d05494a3251d11d4d45cd4527e4b414ec08691224b9ae26c152c08bea7e51494a621ca1662583fa6a27e4b99a29e0d64c44a89e57a3223a6489b15e29585083202294d711d2326689a8ab94d15e8e9022345185990625c2b9ae5488c89b2c298835d354b50d57c2cc42891464528254933343346b89b4f435d3513f234a70498a94349094f13f19a2cd190b34141515acd719a8f92e13619a1cc4f14f2cc7f03587b146bd95e9795626226e0ab26c49a628e857931494a2813c4195623c4c4f10419565789891d1cc4c44c51d1ca1ca4b49f91d2b49b0910b368d454642a457a1a6784888c9ca4e44644c8b1026d3d57c12e80a862868694aa28af056a3214a5489e95b3951927253424557141232b084d9572b4ab0910be9652444d95614a1522d49b09b2bc4845493d5f4594565752c28caf6418bd84d83949b1228c84099a29439956b984644d94d0a94f4ab09b5fc3b82ac9b1623dabe0a52cc294b515a1662b4910cf26c58a869884a4972ee19e24c9b11f52cb983389b23415255906041a7a26cab2525787292d19a0ab5ccaf28a8c8234579561360a94f446956b38b396127a4b87709b5fd5f47517)
(k 9 17 0x33d7315629e57819a8ba5a4d494835c651562029f8f10b99ae86a3a26245d09157474394910fe2d4a78a79734c52f28a21a25e5599a8c92625e8f826d3f15e9b8a28670cb8ee152b088fa9e1322451905288d2bd170d757c7b08d22e1fc5288f26e318474d712f4a44bc6ba3212235d1f2124983f93511d4648f825d1d06747cd72ee2324254f03954f0932d66b93525c3fa5e29eaf9172ac26e8e9310af4bc20a54a126796604885590d26c21ab99292bc438579668e84889b4251711d51c830948afa5231a5246a4a4f4b089e840a52ab8beaca52a8a19a485590a292624c9cac24a457d4514526c18c57d7d4fc58521294184b14c40912fc5d926262648ad05f13d24ca91310a5166948c612108318ca526c584a290e84a2e0e667852824c14a8090ea2849a129091923e0bb1cc40a2e17b2324fccd22e22ea288091935c5145da1294824d312122128f9e2262294968b18bb42424d4511a33d0d4bc2b4488734dd43011a869194bc4bccf2cc4bd432420bf5844254b0c38bf1cd45156052a86a2898a1a2ac52d0915e41a2e15e35c4194347d5b))))
(br 135
(br 157
(br 70
(k 7 13 0xb78d90a54849c849a7a2c480852a4227a95916a286791f2041e48f04846350c518b314e33d3711f1ae788214a5049a8a4884881954511f31c932a429c31c9333451c9992927c27c2c4d73c45147a99eb185285291d2cc9982c54514a2424788fa524989b99e3c44ac9b824d4519491052a8a23c948f123a4faa204d4b34a45194e252498a4a660c724c24ca547c3d4cf057404e5)
(br 140
(k 8 15 0x244514b7952162789a22c50111e548c70a94dc30c6b9e2458a296a1ae28a7aa42334116484b113e242568a30c32d4668aa07aa429b83d52119ab78f216235c31cc08792de252252a28599e231c3c9ae4985ad453d42664893e18e4a4a299a1622d466819cb14dc51c99893514c358c4dc1434749151408f244a293e133514569267a81025a9ea2656125209151433d3716123c3c93d24228a4285aa526184b88f28a4f42c56516535cf154426424c4f9ea0a902e91e6696219a4fa8a0bd08f0da58a8a6b8a18b311e40822ca79ae9488b8d711e6184f9470991ae1326696218667a6e1652f429c9931d2d09a96d1d24dccf0b551435d3315147c3344d44098624d29059a8a2f45144f98623e18667a6e30216a8e94519a948ca1861522cc2ccc333c30c890ad35cf10a70bd1ae3349331ce5)
(k 9 19 0x514978a304fa8a538a892d51c17640ac21b25bc29d4710925a5d98e126242a38c73c41ca8096145c22e4783656f28e458a30b11464f86c94e9b81ecd909e873294bb1461292c2514a524c64828d871e2256a29621e23d4a299e0a51624589b8f6244244f10ea1e44dc679331622a29591f2042044ba526181e4931922c4408950932644a45899a12631c911451e2294364c72524f8194638f1102499ae1621221ec4fa8e0a527cd930c634d44e49891d27a0930a51ea31c9f5bd2d1ca0b14f422c96a0233c72a8a19eb08498cf3c435ca387312d28a9b89698e23a78ac608e9b24a5690933c44ac2cc51a6e4a52d0571e21ec5d89f18e0ce1e49692651587163252514cf0a10932b452901395350d917630c2ec9f4240a56156f09693d2c52123e4cc35c584c314a40833d611cc0bb24d3d2864ac4f8428911928085999e1ae58a8a2ae51c294569ae1ae95a5219e28c33c6196619e5689494a0ae264b14dc14610a5e98678aa238823a5992d31c9991f0ce22cb19371ca528532123d94314626a1294b445946176848809ca1222993e13e29e4ad2927a2c66c84f94729c23d0108493e5d89e96f1b24051718c27a9489493131c5a51f13d13d2863289893d31c27a4c8a53d52d16323e3d4810cd1ea2944c8528995b431d4323c0f54054327a28e0ae19d1f1b21892953d31c4b46391f2644f51d10228a0f2b786723d870d712920232894a662c2409ca0ce262394d73c447c47ca513d3d44f48faf627a47d434249309309e92b3c48496f26e4892933ca9)))
(br 149
(k 8 15 0x53c4ccaf86622e22e11a39ad635c5714f66c2be2cc5896b1464f89626a534d925227c7f1291431fc5353515c19c364588fe12e2babe12e808545671ae12e262948588ceaf9374cc2522ba3e2664a4808409455bd1730c15c30d1708b9862cd6f0c30599866babe22e4f86b97616658ca718c2cc2aab987f17629c630ae9781362583888b17c810ae434152b19351367882cd4510628c26d654242044d93526e12f514b5ac67a80fe27a33ace78815c951624081fca191f15d5709543427a4b84bace9488685887920494a2e0fe4d53730ccf)
(br 153
(k 9 17 0x30c94a7227c35d2f07aa5e0aa619b220226a9e91911d0a7334f52aa4d52f0c72526c8a3a8a25e789260aa29a3d49892225e4d86c94a1471e4cd27c2864f86ba5eb583d8a3896af85982ccd928a6b8c18cd0f228c970b363ca38b094359c24c6c93e61ac62620a2a8626d1d26a12a1fca189b30d6313728a4e4f533c122af91d12f26c0914bd453d426a788675835149492623a23aaf9311ec2c22025246ba8a28a94a5eb5851448a3a28a7a8949454dccf09b048ace8e824d673d424ca50a29ea145262589221194c47927d4708faee17708157c9a9666b89f08893e2ee599594dc27c4dd5928aa389891923e4358f08892e2be6b93713747c24d29086a3a514b8856a5226c6759cc35443d43682a50513730c6ba723645aa2e2b251c88857c6389327c57d6b09f1ec5148699e13d2c51709513e619362a23d4868714bc31c7a90d28a9a859c8694524c59d5f0b10c326e5184d99a4f824cc74bc26ccf50c27c27c2d4639264bc9b09915a13e5899a1373d4cf1ae0b14dcaf8d711145cc34642de5154321a4a44bc66826d4d3d45293e26235c7a89f09f33452a2e1262653508c93d29a8b92f14a4d47b14333ca94b418e9886394a14a40412a4da624f84a85ea967a82323d94e2a4cd0a719a2944049f0810bd31cf51191521225e9ae978514448528911365393eaf82950113e11e1312324795231c4c52913151426c638d723aa19268b86b8519370fe26c8cb4e15c5ac9b93e202af98f1511362a29497b09f46435d355dc24c808449461fcc782b46759d4709313e2942624996a8b9862d616b4dc534f14c426c78a3a186a282d56b1467a8618910539027a8f20ad4c52933ce5)
(br 165
(k 9 18 0x14a6b89a89b15535ca78f51b28692928e3c450c6c81ba8e63ac6052ac626cc719c132808a389b4a4e507a8be458868f1252a8894a12498121262528d929e4a4c706759c9318caf851d7319a28e4d8498b11b21469b8588c72521b23ba5eb18949012b6a793e2524744d815c2da3c854a52499ae09335ca293624222c9b9eacc8978d70d74a4e50b305f3650945c26cb18811054a426c1b14f49889b26a78ac6584a88b1a528e826c2049eac648a8a122122788be2ce1522b45f0ad26c26d3742417cb189b0519362cc813d4cf13d26e1b227a67a3a29a8093123e14716133d3123e19e4b93d02fd0d51c1fd312929481fd315dc63c3f97735c212948a3a6247d37544474405290a38c94742fa295434853d13d25251433d6108f3d53157c4c43649084a94333c8289929a9b94521a2ce5149b8d74a5351290670674a5470588ce0ce4fa6e14a4b8bb9ae126126948cf45c9b0cf0b299e9b89ba6219ea89010cf28a2c4395470b14d445c934a44a49a85892928ea2a7a21a63d1f464c3)
(k 9 16 0x13d1cd45101434424f117b15c05db36b3a8a6b8a29661710ae56c3994a1b228a80932202a698e14f1eaa7ade4787aac622c2f40ce15cbd53cc70bd23a3350d06317131c9b11d3c5470c728a25a2da849451cc18425c2f9ea12c488a799aa3b061b219a19ab48b11392d23354f06383194ea79ca28d470a710219a4790d0a50b13348489b9ea5152f29e258638b10a74bc9b91d13125e4dd4d08126411ea39374149b27c64c18e80a9e12d12cd91931061fc9b0b32ec5186cac6af85849ea4227aa29390b09454843952f1452629ca022723563953126eb285d93151c5a419c15c8b16124d8709ea42cc852a1227cd9045a7a4dc0aec591e58a2e131272a3822d470b192d51d6907f28c59a6e5140cea388f0f115ca2a7a03389760c45896932116b8a8e11e1169b8a112d2c45ecb515c5a49f36412115c2b25b58329aa391e4350106c90115cb381acb319c1b24047f08b15cd704f5213649757c22c4f4d914559413d51472a424c50145c1169b89ba8e5bd1f30c2444f4b2a2e11714e4d8d12042b8a892d434122979e20ca14758c459e21169c9510b18ca11639a8a21a4dc4354722e4da3a11d097464f125a55c18c474908fe15c2c48b4dc205170bd12d1465a90543425c22d3722e26c2c53d514c312d08155c30e3954527a8b8a292e51c28a4b4b10731864c89c97a2c626c6195a2d5373d4cf)))))
(br 139
(br 161
(br 132
(k 7 12 0x2544f8c93645089495a12e5284989494521c2cc9f2ec1265289916610e5682593e768498ad0bb27c2522b89d843a5227aa29761762525f9265284489889f2ec4c8529b2b284989f12215a4c85f94a2cc27228a3894a254204ad2eced18c4a4294890c315a9e82942a8949ca244630c951431c4792620a12c56ce527cbb26c2cc4c87697e10e568c90a521a61a3e11214a12e242a592612640a520a526c4784197a2524f8932eca9)
(br 159
(k 9 16 0x2945da8a14ab684a49315a2c4484bb09329416a80ab27a82ec6323e23e49a3a0962c45f99a498a28be20c162668c612e11a488cf1cc33427a8ea8a4382fc9e89640466a621453b4205591456644cc9eafa12e20c5f94b12616a76a5213e6383344b4dcf5017c9724c478948ed2fc9b88e93728acb849a661268f94abb8498a2a6613d2a42fd4518318ca513d21c24c6783190e09321cad0a29225889993e23e24c24cbf0bb18ca54744a418ca90932b418c2fc932d44dcb13342d460c9f0865ac9984199e28a33c33cb51cc2ec5285d9161cc2fc8306b23c2ec9f0ad33c6314b0372fc2045a90e31c25caa9732fa399267ab160409210bb2945acb14742c420c933d42c44999a9484f8ad137192589590932ed5b12116b16b31cf51925644784999a4346044ba8a8084758308324c27d4519a998474ad0472ec474b133c4f42b4cf2022fe23c2c4bf1265d820c931624dcafa6698936126126548408ad14b24c9f139242768569420632a4498832941b24793732418c18c9b0e621c0cc932c4252106252a598e1cc930713b45897a1620388911024c57d28a102aa96118c4f48329419d6b1265d9ae21a15b306ac99e0b533c2fc58ab2b285148f4f44651f0a29622d4d909316a94828abe91f1269481c493162998d9294c3)
(br 114
(k 7 14 0x20211a8f98e4dc475290678679024c452aca19a4c5290479862d45da021760bf24c5485e976b28a12769ea8a2c21022ec4f49319e404404c351463aae18627c20c6189b33c16a61a022ec1ae4f474ac22ca23c5954552c52c6b94519a47498a5211e2a45aae614a2d44d98e49a6627a31c2fc18c890971c4a530c468bd0c327c56a521862b45a99e47c0f25288d1422b50106b89f57c294bf11e24c35c832ed21)
(k 9 18 0x126369ae16a9884dccfa3a4c41b45ecd70529228e9310a531d990b2922a28869373348b039a1aab8a91da30d4711228e5a89305fa624ec6b886b065d8cd0aca8e588a399e0874749d8c319a8f84150d2aa8085f9015140a5262d295531c685451553353d61c4f44f4f518627a988b54cc2ca3643b53d0874041cc9351433d0d16108f2d4b4898af6a385282951d2c27690131c434b295510d52d1f1192621524e4989ae1528e83599a1521064f8a526c0be5285a8e63022a840458aee1ccf519a1521622f45492627cd70409622a467936a28255451311e412663a960aa24c4092e14b2cc588498f247b160a92327a827247a7a9891d09b2d41ac2cc5a92a14a54a8ab0866827c914744da1a21a364364868aa0bfa326748f033a32cb8a52aa0ce2c49b5144649c8f261a66ba847880a8a26c5149706312620c5684990e2f44689f31c27c529450a52cc5e90a28e584a28cf1472c42c2c188728a15c678932b6768514f52c280861a3e34a14a2f4c727634a6849da8a9e863827cc735c18c870c31522b8af8e62524089497e16d4a48f09b19e27c6b8574ddab06313e112528769011011dac18cf5143b4810d914a2da2944989b17e768bd31c27a648bfab6404b15d4061224a517a1025982ec9b2841b49895a0da2024f5450bb4a4b108091d1cc2948e90e10a2c4c30a535cd96648b10512516a98955026263a7ad289eb0a2628295529441492ab2199554b48cca7a27a16ab6a521012d263ab227ab089e9611b22c46793761cf50b08afaaa51cf51994c44dc9eb0e162ac98624a9d85f53d20213d24c2944d8871ae808529b21ea7693b31d751e521))))
(br 153
(br 140
(k 8 14 0xbe89e84f58b565454fc9087a93f2cad584096230c558850913254508ea8a3d46b8a28a29ae4c54518e9e8a29ea338988d71e4a9063a422acad0b113228a408c70ed4344048f0479ea51419eaca3a55847847a624349b2d409f2c48f2fa1266394504b22215928a2f89711e4995666aea0f52ca4149e8952ac9b82aca95a49490d1011624a4cd2bc30c2ea4d8af0c32d5311ae2ca52cac9850c75d51d0ba94b35c61a8a0e22145a8950ba9625644a8ea2ea5c489334156b486694b5141c55913748455c515754c4f54b4204564156a29590f52b24fb1635d011011d41ed1f0c311e27c4d82ac9b23a548419292bccf0548912f44c8244812b40a91acd70a912c348749221ae4c4b095928a2645f19a55823c17c3388f4c46b9564d862cf514530c4d96a498418932ece5)
(k 9 14 0x98839457a629e8ad28a0e54f457a3a1ca6692b04b1020e2588bb3d43d435c4489f15612a6caea0852ac2aca51ea0c2479290a51ecaf0b0aee564a2855a6206b2acaa94512c112594ab14a554af1ea9f894852a02729060833944c45153d19c3c84b879334474988e50ab0be3392211e0d619c4a9ca20212c790974fcf511f1565143d53f07aac2b98559453953b0810c720ca283a44a9067281ad011414c42f82b8268410d22824f45119c4c43a46712d752ac1ca1b94b1e41210dc8308319d3f35c930498c33d423a548479ea29a9895e2d452cb99370478ac956988d72bd3919a5144c456d452425a425d3d08355447498ae628a2aa534b14dd3f10d12e1cc5148111e2aa4fca0ac213e24cc70c71ea23c408b2a1a4454b0639310ce4989889343461ae623a989da5a8b119c4c5210a93d42c4cd131098ab2b99052bc2c433854a0aa287a93118f514565210ac962668aa55aea15617c418a2a5230c17c27aa58c7131122558ce498ac882956514498ac8c7ab63d46ba962b218e98ae6808bb3949b0ba9ea162a293f0599ea1cc395455dc1cccd0ac91e12e27c3b8731661ed370e913d474ab21a578604d92aa3d44289c9221561561dcaf0b327ccd1ca13e2ad4535c13e26227d370915149496228a15e23c3996220cab0a28ce4a44b98611e1292c47b0430ce558488cd1ca1ca5a8988f2618558559ae418558d71cd010af0af25a19cab1310c727c57906156259da2ec9b0af0b34a46384da1a2022ec1ecb117a9885d847962ac80ce4d88327c599ea1ea4a45da8a08f08d1129b88ea1a57857976258578668af27c5989b05720d770a51920f5166bb883364324409621ea514892ac20c1065281993e80820d6b14a204ab0428812ac3b89f0850ab254909066c85297611e0664f8ab2c4d72a55f))
(k 9 19 0x23e9084dd215ccab8525734e4485451391212bcb30970c9ade5596109712d27e55ada12e555451210478814b4d90af2126791f2022ecb3097212242424ab28abd9522b62b61dab7ae630ca28b30ba94523e1566b9262ea598ba98626e1626195e9086783356f17e498c70cf4dc51c678558735bc63ae62ec4dc5155b2cd2d4644842a44f52d24a6c89693627a4e5010d721a23a96a322326784346c94a4743644644d90d474554479eac587a95e21a8488e91947c3244645497a26c4a4af35d830668809ae4ec7a9565544056107a95608f1b448a7a4d84d90227a52435c484a9404c70c723a202908558d72769e88111e4685bcd716f2424785b52123a23d6110131d1903c88e8d94fd2f23242496a1a12156c28a4848f0f520426cc723e27e35c8492d4356d11f35c7a98e18eb998b2b6202555450b29ae1aeaaa5212935c84ac22b686835d452022026386ca1a0d731d1f5b4a912924258448496a8a1223b44c89f31c86a32c192613b08f2bd210af2445b4d709e9014e49499a11657d4512526e12124c1747aa5a0d94842c26c8ab12d24d392953d03ca722c4558909268086b91d15a4ed1f11d33ca902f8d74b44b45899a25a5786ba8a2451911f424b31371622ae5352113f5842d4908912022c54521a165395290b108f5141e4cf1654a488a5a1ca11e9c85283188b22440a522523a8a38669291e4404b514726e51440922588508489626788085248f4a4869264d986a588086b8cd13b0554d70ab4c56f276398cf5cc4194508088633cc309b8ee20c9d9452a5390b321a4dca28558cf1da4d8a388c87933c8f8d930c14a2048b10626ca94b41cc618a94252b)))
(br 157
(k 8 17 0xf117a2c4ac8cd12229482882ade4cc9482842847117e788b4ade071485052520714842b5054dd35028d291c5010ab25227a9b8f142425240410e63a124e47126e3c543139099872adeb4a6a54427e4885595e52cf120214a4d5291214dc4cc9495126e829432342b44a458cc70c728c9b943424554bd9433c42ad390c74fc5bd330931564fc2ad33404a90cd1862bc2da4d4930498e62acc72529f8c38d74dc4dce51370ab4fd510971ae0b52ac2accd2963943d98e99826e51d4b14b24c9a8ac9354fc9101ccb554457857946438a88af13d11221cc72ac1524c8b28a926a5583a9352c4d73c519)
(k 9 17 0x28c4347892627e5585596633c12908295651a5ed18678d75ac3c486a8e10d51cc30f10f1272a386bad64dc4dd2f58d5104198e58c05298ea3a0225a8690924c13c63a5e063926b18f629e0614249e9565982cd0933ca9028d83162b68c70f124494ac68e89fab24c431ccd24c122498f6a38bd8a78558ad16a4396331d2f0af12d2acb308715e67825d3f10e252a3886b1e2ccc34643c4334c708335c232a393707f15c15cb31095bc8693f30c1474849690927e9488e98e1167890e09322c1fc5993f0b34dc1c5051374644650d30d7710113d1620b55d4a890e52c96878a6e30d1921a678968638294c714e498a942418e499ae09331ccd0c72cc67a5ea186684b91935c3d84651d43416a4b8d73c42322326b9635d414a6b88c92e5786ba5a17723a9a86b8ab8d72ee9f88e8d72cc4dcaf4656b17526a56425d6716611d434434d710d5ecb3829d6762d6b08699ac7aa25584fc5d4972ca2ee86a3259c25a5993f2d64355111963c4353530c464bd8829191194753711d22278861a1a67a6607325c4840e69889715e1a71cd1d4cc25cc310628c28c3f95712eb195612925c1ae4cd0d151424ab15c252b185189a8a34e4909092ac61d4316697825a8693523261a8e11d24451caf21266c408418972ac2bd0d10d26a464c333d2b))))))
(br 97
(br 149
(br 119
(br 93
(k 8 15 0x2742450f22e2aa444a688ea6a494a19e21362745596a0bd2aea9a1e5343988125443d3b16921e8b824ab49352755f09a89f49c8395607f136878b72a645c43c4eabe112244a287f2acb10a6a1e2ac2dd5f0f50ee8383f89f49ca308492d28a4e85a55f20420cf10fea3ab224e25a514514831568b855a4a07115a8493947c1220feb0a123c51d083169554518a1b0e2ad07048a124b49c8a38fe888418a313631e3f82b8d74ecafa1e9e85c8a515f0f25a8af90a2ae9d9251730b714349c8f96f252b5894a1ece878851abe10a5c945252a382147aabe2869494d1512de558ac9434ec51d2d5a451c7f4842e44b49da324a42ae4fc572ac10a2d490ad628a4b4ab08351d0712957ce9)
(br 118
(k 8 14 0xab89f8999eaa89271310895c4a8a5a1562d4b08d512a9089a85ea72272af89e95929a2a6a88a14b4948a98b126a21ca69595145649694525290809e9ae2b8875bc8b13947d3b43c21e174910911cc4f8439472d4534a896d49c2d4354832d44ea8e2de8784594755c5bc2d54728c20c9f4b42ac5888110e1569d87f4841463549509d8f25a8559629ca222761750874ec93a225a8a893a0912c4438e917ea2841848abe4ed390b795157cad855d1151d2d41c4b43f82d65592a0fea98b95d416f47d3d2622ea968a12942b45c8a50a3204508948a32a63c8529751fcf50a512925a7a93a2762845e89113aa2820c7910e27c4d8569220fe5c88112a146244a155509)
(k 9 20 0x428af2a21e4294878af94755c5793b4843d53914511750ccd050ccd27a7a925142515090ab24e51c2125593b0b6a12948d51291aa8791212707f28c418b743c5b48e92d0a38fe9e8950d75550954c52c5589e912112ba8285574b4204b52728ba3e1591ea5d48c94527a494908949174748390f2253301c52d1228b8d7254a12fe534a1a5a49c12a335174c463c565195149e9071194d446435a4a9984d54927627a7a89a9422b22b250d3d14a96a1e25a3d457a1227a262a493b1513d427a7aa122624d4af092a1250a5225a55ca3a2221e2a69689990f4f430e9e8a52b25d427a8ba5a39842493ab221e5b911276c88204a39714b446451d2d212a89122322de2d6ac8cd43d3510f25a25a4c51714d4445d5352d51f27415f5446b276252ad8aca662528f8a29371724a42f4f151c1ac21c3594611221c339452dc17ab58fe0be21c3f93623e16ea887aa7623e5095f22d0f15119a266a28579e28e82d55109116a8789e9550bf51cf108729a908aa8f126a4ed3913d2425445a9568884d83c4a29164a55515512a578555472be51844451c4716f43d5521c51c5788b10e28a949422ac4d45a93925274835947266a1a0e119334474929e2266ad8999315143353d1451565553923e28a4e52945cb1)))
(br 131
(br 77
(k 9 16 0x3d48895b099b1e1674cc3f25217eb788754412d58d0f28a8786b10f43474aa210d26687af62dacd8a99564dccf13f10925c29a29ab492e10e8484cd492da59d9b181222aaaf6252a8884890af621aa8a6e10928a9497ea38b393310f2ce4cc1e55326e56ccf49c2cea38bd93327e5bc51cbf17b66d290bb21c4f8a990f33cc3a8608e21e1dc18d6727c0b54cc4293e0ee6790610643c8b187045b1e8785590610603f2ed0f2f62ac5444359ca38be1294f459c879622ac6716d24e56413a20486a9a4b4bb1165145a93e4a50f10f2523385a89d122214ab0ee358cf82427aa8e998ab13310c29a99b1e4b8348a39b20fc10d5b2fd6b0668ac9761565153d0a14a50913d2024a5390bb14158d2d059575222bd96325a99a2e116139212c08ce0ba4384392127c24a909022ca544879272144e4849211a419e2ca5d942404770bb0ee13d3c484965284668b510a2727488ea861421dd555245a45a90d28610e2da5a88093e908771011014843f07710d50ca310d43d2d06789e17e3184fc84a8e22c9704f1ac18c5d83c96a4f8588bf21a338294f126e146868ee6c85ec354791766ad2113d23a5555112161c3389d12927a5245a5411212aaa893942413a358a358c364364528b14a44943393a2d25da7e1aa28c5a8bb125274242a197216a55a5a13a54d0f3d55f)
(br 56
(k 9 19 0xab2a64a42b26799a2744ecf109d2723c4aca1e0832743a48b2eaa289d9012be276ad91f14151c99a5a0bb4ec10e8492157c3385c8908cd28a4fcb11210a3a126c9464b84b8238ce11f2de51c4717c358cf22c23e4b8d918b1295bc4a4b795347c5bcd922c5146b12d2422f4a32fc4249092d30e0a32ec570d633c5d48489725a5ed471214cc9f16105dabe21d590bb0bb4f48fa760acb32b599e32a5146791f54d0f08f9291b22ec679471a42989e8e917e21c679473b445c678bb5141ccc388b54c8350c28c22d5317e28a0f2a98a520c22c7708327c0ee518831160f2679320cf58cadb4e08333c358672ac0d608e19d6721a47c6b95615b69cbf09515c33c4f49a84119a5594507919c47cbf20c08e15e4046b2542ece91334849f08b23e4cc2f4bb1dd6b02399b21e678bf156438338bb0bb27c438438a315c34ead85fa8a28a879371ac2fdab06b2ea11c9b88b28a6791f4ec2ec505650e915617650a7a17d2eced13513524a4e53b1694b49084f9b2ad89b8a9ace4e4a08a0aca3a49a90d33d5f49c5549b84b88328a9484a4d92fc20d7302ce2c4999565d82f86b106b98518ad162878588f267897132c7823e12e3ab2a1462bc4b9561dca510e12a6787691d28a4d4b28e94a55306b112578bf15c7311f1022f8579062ce33847c9525cab0ee07e43c5591651c073254ab1d24f82eda715e25c3b88b1d41ae3a48f9561dc54c644aaa66c78c788343c2a6c797e12e2223649912d12d484ab0bf20c22c7769c13225c4ccab2547493eca84488f97e23e5885f9b21724f8e94a4264568af162254244909450669069995609f2550f33d6b0f517f4b43d48e93525a6b8b38b225a13e274f50ab146428d621258c3649919aaa8939d225a86abe2860bb4f4aca1e25c9b8445551431acbf1562ea28a589ae28a28a9b9d221e2ac50d8734e2e4244438773551f4ed51)
(br 147
(k 9 18 0x28ab3835a9a54c47c176508ad13a0ae4a87933c54d9b20c1dd3717e0ae54c588a30a61ac5f86710e558b98b99624b41b2ad84589d13e294ed6ac295010a12825444f5611aa404bb0a11d21aa3c835ace67abe03c8a643819cbf22c1514fc9a93a2845d85da8a1e49b8d626e3ba76033a1e2b42243c93e358af0428891ac5783593e558ad8af2fc2b69b8ee0a10cd434748cba862b8458ab2662ec3f08b1012844cd0d27c5f85595e0ee1b86720d6b08689d16527d631461e259c8728a2ac2925d8274bb2aed19512ca0e95242ec3f2caad8868bb58d5f0ac9069994315f66c21c204438d526e3c8ab1611565d81e45d93e338a29371dc2eca191647d3b08b0ee0ae9d91f1064cca509985720c518998a3294558870a522d530244af0af2243c8811ac2ac0fc6b2b60ee2c4571a747c8b04e87910222c2b4ed0892ec6b2661d21e49094230e404998ee19c9f0514a163c3342d484942b284e90155c2ec86a5a21a8f906b588e15f03e2924b45453b2ac27cafa1e1564b4832ec65ca1a021062ec5f8d514a20c5c8ad15e21a559760d62bc9d0772c5510e90ce12a2ec7493e2fced0bb15e286b2a7a2ce2accb9434056b2a62be2e6a88bd953222b38af9d22e60832550d1161163584184f916244e90e90d657ad62d666cbd8b5ae628d4333c17a4443b82745713e19c8309f2bd6b4cc63)
(k 8 17 0x9d28a2ce13a12aac9455443ca1e21e5a8a899a5d44a408b285294ec868ab15321a489454e44ec4f4a11062765f95928a7885145347509510220c4f956b58254830ee1722848b0f2678870a315143d3b080a1e4355f4b44b43d44052d43c25aa29592a69985450f28a3c49c92d5bc27ca9b3621e4e443c86a5aaf87892d4ec21a9693351c2c5212f45717e4f427d6727e19517ab3a66b58870832a66782522fc8799510edf85899e458a312eb785e8f51e2242b78555294249687aa66a384583b41d94620c212419162b82449093e10eb78d6146146878b9ac66784b490adea382b44e90e09d254a30872244f89097221e484529065dabe1333d45145d8951622fcd90f1215170bb10930e2b44718743c5ecbf10925d3b50c63))))
(br 135
(br 175
(k 9 17 0x5b81fca307f1ac1fd3307f2ec2b9ae0d62dc1ac670b722c3d53313d06b2dc12a2746b1fc0ce9e9166b96627c2ec5947a8d6438c585733c2cc1ac6704a8fe4ccb70ae21c5d8389191291fccf20c26613319c949ae33c5fd270529ae3d47f2cc5fd1710e4d84a44b1ae26c14c18c7f5bc58c4c4d71ea5653312933c97086ac641a4e45cab8b712e19e59867ade0ab966b792718b45c58ccf1ac2cc19c5b822cbd08b1366c8f51fd6f0ae0f52de598d66b82a6ab8cf2cd7f0b1b0226263cbf866b02564d925a1ae7aa660cf1ac4d8832ec471510b1a62525590b752c3350d13516f3d4c097d292212605652aa4854309a9ae2aa355595ac1ae5982c5173c4679294e417a59812c7697a524970869365081fcb345c284ac96e27a1668b89e92e2c65b9b23d54d06b06b35c1cc1ac949ae5989f0832ec1ac5708333c4a46a8b316f35c9755d970ac8acaa24b8f524e1b218c258969362aa4d4968e65981067697a0b92a6599ea02b0ce14d0ac976acd91fc438338338870ac3f84b04f26c5944d8bd0873d4968a311c1623396667820c9690e5d89a87f0948fe4d8a310e2ec2869992e6b8274a104709d19c19cd73648485c9ea19e4352d1ad67)
(br 139
(k 8 14 0x13d2224e840959222678b3976296b19ab364365971312c426c3647f06b32415ca54042729e9012ec564262be90d5949e99ea18aa94d17f5f4b288696559d330d91634442c2a1a122b2868a68b2a8616550d632de4ecaa878aae988459094e57b0d910d28a3f83589893d2223f8bb274594b10598fe28a1fc8313e99828acbaca4f431ebd86b136238a98fe15320c4f44d8feb399e13a276a28a2a1a80a4e14a948a2899ab25342d42664e9ca2c45d8aca5ab29294645bc5bd011110734047f05bc265971ac3fa7a4e85085a8851ad290598fe13d52cac8d60fea68cb9066c8a293d09e906a196f12d55cbb16516a2aa9c8cd1691b2b194507f1067292d4ccb7)
(br 157
(k 7 14 0x728bf1c44589f04f42855715535094aaa358a155c2651f1c447d1921c338b31211461222f64e8c78871469ea6a06322c4f4604204bb5bc4e90e55d430439624851935c10ec897b34e0aeab92e0d60d617f564a11aeb7a6e11619c4386784397619e5185d93e35821d5347d27)
(br 169
(k 9 15 0x5f8ae2ce26c679570bf5bc8f90e19e25226d3308333c9759cab82ca8faae2b88f85da8626c8754425c09b2ec8717d06325ccf59c2868f8ae1369bada17e17e17f4f4a1a3e2cd570971292664244cd590bd5147aaa21eaa1ace1ea19eb690d2aa9b8fe0ae22c23e12e99aa223eb68bb0f515c7113631e2ae2dab7852d6f63cb381fb362fd512863f82c47f088aa25d92908147c8735c0caa3e4a487083285571661461632c4870872ec15c8b0b7a7a3f8ab96129a32a3fb1e6b84b4bb23e176419330871fd6714d0871635351f2664a421cd725c5f420c3f8b355ccf07f0ae9ba6a17e23e4182ccacb1e1b28091f34e21c7f0831461fc57023823936b38a121a0f259841a3e678c79674cd2706b8e64382b0968f8b30c613213a949712fe2594d0991cc59a3e4584a48f8b79466b8ae17f2cd3308f8a5a9a4a4891da23e6c88f8ae418434bf07e13c20c28a6b8f52245c4949112fc4b0832de1584b8a62e2116949663f84c93312e20c43936096a8a9084d85448915a2844d9ae9e92713d42426d592ecb7)
(k 8 14 0x8359c9704ba9a12eaca3228a27c598974d413520c4ba622848c8b32ceab8ac83f823936b38a104747c870a10bb59c2b44e84e8f24345d9061068f82fa35ac65cc458a5ace59825450ab251411d6726d270991e219e17c4b8969066685449f1ae20d6705f478962c88b891f0d612728c4b86733c5dacea682e45145c96d544939063c5211611325f8a288f9672fc2fd5716f0a312e8f9670b1aa24649a962c884284d9b247ccd09b48417e98935131534a296e9483394d29232220c9096755c55490a6e07f1ac59c9f0ce26d270f113359cd715526a544b797e8884b94324e55c555370a8b2e59c4b5331515bc16e868d547c2aacb96d4dcabae22ec8328a434788768bb634554435513642ed010d547c083354a2b2e4dc93a66a6820c5714521a2fc8f8fe5bc998bb2f420c3f82a2b98d6cb8671631514cc972ae17c25c5c93613649c9aa6e24e2e425cd547ccf5656b)))))
(br 143
(k 9 18 0x4ca2255c2aa2b89c8baa1a6b88692125d6b05c8ee678a990e30e9d84b50d51c4cace2ae438d712e15a26452ad217e2449d0419221224348b2d2a387a82b9472bc3b94614a254224b94845d4aa89d3650907513225a4e88712d2ac6aa020679095ac9710951c51cd710e10e51d3b0972765aca3a022124f48e90d25221a9ca2ea182aa8685aa7214a5c49ca5254c99a2e0be55d5116710952da7167212c784cc4b9210c3b4e84aa20d3a8258d512aeb6ad61214242ea112aa87aaca8490154450d0d51c7f19b2de404a9843929087355391391391c50d28e0a68e651c55aa60ee868d74b425c9c9471fd350b2a12282448a58bf10e2222fc7f0bb10226a5946794d2748303fad61768888714a558598771560ee33c2b88720d0954c29429a3594b106c781acab30e5343b8679062fd6b0acad63f83a5872ea2fe5954b0cf5cc5ccbf51d0d1010bf21c598ab355270a686aa12b58b912714d1450d09f8a6a4e049295094340fe849724c8355a71095c4870990834b41064c8c487914a5554b09925d091092aa5444cd1d5c4554545710e68882a2939552650d09092720c86897296a6aa614327a2a2a0a122d655cb1939554a3855c9ca1250d4b139405290b1a5a09d4245a54352c5a813aaca9620d33159262474aa92912d52c9e89ea864cd570e90a5a525a8d54e5172dc28c5f8b114145c5352110e16a50d470ba852d5929a96a2e51c2ad210bf15629a9085ba5a25a4ead6c58534568f21125a8990892ca4283d5512749a8238b70e61dc438b51464852d3542d42d5511222ce58ca59414cc27e50c1fd4d5acb485aa8e13266a4e22e2a2a3a5a868a696914d55c2fd6d4a519)
(br 147
(k 8 15 0xfe8884394228a4046688727428a4e8e54f4334a28869451ca808912745c9451421fd3d0a28e5404504808a14f48913454c788aca8a204459622621fc6b89b05793a13a2fea6a22525331332240da4c49d0b12443f9334f43349c8e528a59427286a224ed0118c11c5ec2ca3184e906b3827cbd25a23b5a20215b28a59ab217359d3d0b98d6b2823a8ecb8558470fe20c9b33c2442d4a384247f095435650b52ca9993d18c2964a8558af594494f165c61ccba8a6c854d4705848311ccf1614cc6a901072afa13327abea9a4946a8444d924a2867289ea12b0826cb127a4c52d2747909b17e20c56c3f8f215b3341e56512a4f4d90791b22fd470a29061b23f86a8ee22c4d83f97e4ec55a020ee26cb129411c54c7715f1ac20c7f16521c2be6a84393a13a418b94f410914a4eafa4b4af9530875140f23b8872be40835972ac8888811064f46b95628a2a6af8ab2c4bb)
(br 140
(k 7 14 0x1561568089d1592ec5e9caa282c472a962022c44e99915ebd878aae5a5470ac8b39762c4a2ab635a1e4c08c09121624e8ac976a3a5a28e0bd514b09653952904e9ca2c25a8ab9611455d49683ca3a14518b5949d1611e55952c4ca022ec429691222ea244579113024e8790b49ea4749885da8a728448791769692a0c92145d4791452445148692d22443477334102679593a45a44b56528a0558d6c5aea28a5c9712c533)
(br 91
(k 8 14 0x43422d450651629e86688b1452d43ca0228a132284d94a4136c397609484d8772c45c8813d54539427a27a102b29751e4d90794e48897558c205590988f26c91d0a11b2a296a1b25d4aa8948f2514cd09891114252d4d16536409b4c4cd4f44dd452742224180d6b293a429ca07710639898a1a3540bc9d0869062f8972bd3314b09d2b25153d0832ec2ce6a95913d2ae2629993a51c4cca3836a7a58abe09f1762948b1311e4434830f5312409b29686683f94a0bf1663f84a818d3d3d48692d28a3583589b12ea393a0cd3d4294d902a912358a10669ea1ea358a115e4ea521065643653d2ed09)
(k 9 18 0xab50459d292925843643d49d4f44f4c093155caa8b097614912556d4b252788106bf9ca16ab083baae58c435750ab9ea4e8358ac966668f14cc1cc2c4225292f4649490d59815d4b284c53d294d94e42cc4f47295920c4b8f1165202296999295141662953d0d94a45da121ca52c1ea364b307aace4b86b04e90d3647a8b3a8a3c42627a9ca41a661474f4364b29454a45da12318595451450e52f40d6a590a2ca2f55f4cc2f50909714520cc394b0a52b2176a3a127a8262528b3424d91fc2f42a64349516221a3c49156420c1fcd92762eca50cf1b22eca113d3253950c27230ea28d22868489884889496a9c89c9e2122848b197f06761d45284072a629990d274678bb13327aa290a16950c27450c2ad75394316a194d27a2accd4cc13aac987102a29ea4444cc2c4f51671625d8565334f52d05293a4449c89ca52296515470a39452c52d0cd1e22d2c0888a72272274791814b4296c0a8a4a4cf052a8a445010b3868d872de9e88e20cac976b684e87aa224a43d43489d2d42754523a4a4988588ce50c4c57514129a888404988b951c4c4812b2a282e92e21cf5394514a1050a667882ea7a99e28a94850cf52ec13a9ea22848588809422ec394a299e4a4b2a7219e2224e8f104c4f527459529394394bb0bb514855ec9b))))))))
(br 153
(br 139
(br 119
(k 8 15 0x25a5ecbaa4216a8693d25a106478f15cc58c5fd2d43c13952c892c64ed1f14b1751e4b18931fc0893d4a294b4b52917317315952c9c93b47c56d292bc3d45a85a92209cade479450a4a724f48ca96ba82dcb509b1fc49ac61260d64a43d91e579620791810f29693613624d050b310d26ccd0f50f65883387b56c43ca5a7612d2dcab84ed0f24c20c3d90225a6489e8992446b274272564a2b022be7a91f15b33696859c9ea5a5842d53943c1e44b53d0a125a9090627a2c24a5212725784195958cbb)
(br 140
(k 9 20 0x20e20ea28b08472224790728611c8f8445372cc16558488a6e2cdaf1ac514564a092127ab99062ea1eaa1abead850d5f6ac41d9b02cc3d907111286478774dd5b12ec585cc5c4809661122b459a6ead84dd5b2c45b13d0b2a8acc811ea1aca514e517334a664b4921302434255455844f42cd612bc1cab293d55c2b2b8a5a16a4749e92d0f511d1593956150c868d506b1012cc5b8ad962a286487296e4b4d71591aa35c8ea3ebaa961e2514c08d708513a2cd6109f162bf86b94514b166b391e2ce5cd0723e56d3b090a3e2c42c480859a3e1d21228f9065855915923c565370428812cd7d15941c214d70d50894144a8e528a6487a9650c91ae968b11ca25a9ea22558828792b22e4275291310b5594b195920a0b55951d08f51431ca2a7a4985cc930b9926b09011623b84f4cd20a17d192ba8b1ab24a45853f51478a921292146687916a064aea565311e24e92117f3a43c490a0e13a2d4b14b41471e44289d25a484ad1562520f2474a2a02274b509096a4483c9452422cc8114b2e4242a18c5aea5884e881354f50868c216a4349d0b507909b96e2ac6b2745caca132808b296226225aaca7a8893617f20c2ce514ab12d5644848316758d070f505b4fc484832c614526c5e9571261ea419caa189e9452426b841858afe1594b4ab47cbb)
(br 147
(k 7 11 0x14913d2ec8317b0792ed0f0baa9217d4f5571675954b05a9361364a99d5cc5594b2c6a4b224348294b5945253d0a4aea2ee5ed4b2fea1886abe0a14f4a4ae6ad858486a962969e84049eace23cab05d5ab2ad7f04a57f5344a4a68bba96868baa8a2b22eac8a7aad82c57513a55c52d3d17326cb1a865984ece50989cab296913d5f42c57529212a5d43c8b12745d44e8e51315942750d5cc12a8696558cd7)
(br 91
(k 8 15 0x52c585371372e64f4b39662fe5d8a5961145274728bb26c6b8d95942c426ca29123644e8c19765085daae17f26cb38bb24c52d1f50c1612824e8a113e988a0b023a46b06ba625d87b12917f25a9897326c26c535372ea166a1ab2afab616612a27aa295952c2bc8883947752d370274d952cd70869d219a1265a8b113ab9877098ae64285889d21a8893614552cad84055b1369b824c2550156c831ec2be6b86b93d20c365432ec1625654b2c68fb2e32e09b1ad7f0a2a9657d5b04e8b15cc498c0a962f8a1ace22224cb28989b21263651d28a21aa59ae13613658ca1131444578d94dd7b)
(br 161
(k 9 17 0x9f1b224c588b304f02fb162d86711e29a2b6278855352113a434828c5a7a514a10c70cd27444ab61a4a289d12a5a8cf12907896a1ca3c57324c474cf2145c849962b28988a3ac6564498b1175336a28baab6a485849e8429ae1aa4a84184f56ca0a422145aa424f44a8ad1722c4e513127a4e827495334204aca8a7a93609093d1e413cd723a5159903c9060f22f83c9ea0b113c8f05f275750a28af98eba8f119c0f516a2742d5390713647928acc88693d06716a47d391b23345c45c4cd1ae4e8ac91d1e57512c59c26c949371e45b04e89326c5948f095089404a089e955484f509510a0e2498b993a4186b97a1eaab91f3954b0ad1ca1923c8a293a12a16a448b113a4d95b0ad8851324d8b109b2cc670e62e656c31d4b24c1222849b09b24c1c4d90712749f08309d162514b98879264d872a961262a86309b1267a8a589b0712844f4b91452d55923c6b00d757cf523e9084195f3649c8f209b16c2be9e84795f484834fc26c479651262f4ab82545285d3d4408c916724c5e95720c8f9ca0d91e50f2c65d8ba89d0931ea0965a85686b19a2d4588358f2ba83d45aaea338a28d72754b07a8a2aeaa586716cb185a8335753d41127a8b52522c4b28f20b53d49d17516c1545949d21428a5dcb28908b53d54b0b620c789264d8528162ac9692525844f432a022b29885ca824d9ea24cab8bd23e7284e55f04d89520c2d9ca336b190f2ec7f)
(k 8 15 0x23c3d458cbb06b2962c4bd35c274558bd2ccab8275311ae2ca2ca988ba97327aad9011734349314713a9b894a0e2b21ae9897512927a9f8a2ac62b6c789e93a2ea58cacae6508ad8bba1a4dc1625cd4d4c44dc8394b5945dc66a7a29a87a2214d56c35955584a68b493d262a09ca27a19a98aea14b56c56d4d2c2a28444e5262585671111535d52109e955484ba9451633344ea0e09e8f27289d0ad8fe274b107f484d73d44dc4e50515b1aeaa8b1a1a2429e8b0a8a2c25fc9caca09894556c244d74044eaea2e628a2fa51cd7594275372141ae56d552ce1ca4853104eac25653d09e92156caa8449ae2b635cb109d28eb3aea1ca27a485614dc204a39412b2a69ea2624dcbf844a7a4347489893d1d2588275312aa43444aea96abe4d91f))))))
(br 131
(br 119
(k 7 12 0x252b5878947172ac8b9a4e13ea284daa62d8b984d85649b51d9b10d10d26a515190894856b5154549ca695924a28e5152d15929a51c7aa42242949764181eca396312127d6b05887e3d44349d2524d8b5ab69b8b9827c5b4653b1690a4a4ea89992c628a4ec9e9354644f45d8a693b60c5649b4b50f)
(br 140
(k 9 17 0x514494b28cd0b10bb2f466a8aa38a095612d58c2a2b29562c65d8b1af6136c5827d292ca51d811473358304e8cf17a31c8317d1e2b99450cf0a88b2a1e5d8545672ad830ab4fd8b1011452ec4d9432c614327d4766c1e252583183444484bd31e33c51caf5ed59055b1aad8a398f12a9681f90a2c449aca25cb98e919aa389a94125ac78b397aa283388f0418d6b18c90748cd5149aa8e9f826c3f19e3b8282a2b4e12ea39ae0a3ace4d49092a2526693e20a13a13a334912ac6784a8a28790810f29693a4847884e9225d8879632f41564e9371e25881c4b12e559067ace2ca9e89e886aa2c78868ee21a4f827c9d515275ac4045ac18c9484f56756c830ee31c514252ad9064f856b160b62bd9b094962878cc9494dc43c28c5b15e2a2515375ec6b15915917958cb0b3644435c3348327aa48568a36bc5149692108f5ec58d4921a9b89e8b2a525650f26c35c9e92d20a33420480a8a25a9a88f85d4b2aa24b4c9564ab5dc2c6bc97508f08f12ea28829aa25a544255451622f85948f3c57305b1e23b8b188e16128a2d8ab8f128a5645655114540413ea29514b4ab09314627c5148f43c6b0f118f03593e19c274ba88eb382398e4fcab56d3b)
(k 9 19 0x2ee9494758c2cea3a1e2d68f84a8d705dab29f825467ab227e0c633c82aea7a8f22ae554a6a5a90827cbba424fd5b07a9591394f45949ea220d547d3b0cd434a28e221e5149b11f07710f26cad973156c7888866a1a4f82b28f8e226c888b19472b22aca29062ee94826d590a34a50f59d2d12d0831564dcbaaee12a8293d2aa1ae1065d89bab625c1c4ab3d52154429a5643d511137106bb8f251449466c55aee5157504ba424dc869111565153f04bb1eb190f15927e5d4b98cc8acaea7aa862ea4f4a69731ae555510b11554842bcadac651529276bd8a892108312a968954845c8a12a22444e8f127213e9689ca4a43d5912d0b115a3c89693a1626683ca727a88786b095554b98f110f4b4bda762424445652d0ab0ab4842424a9767a887a76318ac8ab2a22b22ac564bb4e44e8ac9e22d65542ac419595dd2d19a1291065d95b12e1292ec9d0a893a5583ca722b6669ea24a1aa8f9294ec710678b38cd43c7484996296a8a9a81ac2445d860c6793b544a30f2b986a9292bc5b11e19956c6656b28a6bc18f13eb590d24ac18ad89cab25e85d85da7267ae62b6a9863c5dcbb6bd7b0cf1631492bcbb12921a4d4a29752fe5cd6b66c8315328a0a2ace47aa250c0c7ac63d906bd8a311127c544518a493e9d84e55928a534a88a194906b292b393e5da1e04f8af1ad6b2a61015dc4045648093e3596b56d370c91ae27c9c9590514405751acc70888d64f8d72740910fc6b03b23c13827c8909d19a4189108323c472bc16a2746b0632c46718319e09d106b58af2924f8b3aee4ec27c35b1e106a9aa25582849d10516233823d391e443494aa21623b821ea6ac62a6ba9512b250494a9220233c20d9b14d4dc4dd2516b2a6544ab16543d1104fad22d44e8b18b1a925ecc78b1aa6d292128a12a1764289d125141414a528acc84f937544d926d27)))
(br 135
(br 114
(k 8 13 0x2dd372ce11923c49c25a4792750c50cc716e1462ce589ae0b731caa9432a28f8d6b582f8638c5a328c98e5ec6b095232a8a6e4788090613725447cb728a4d44d5192cc2ce4195f29224e4791f50c18e4984996657c24d5306b28c4648f35d4b02d5732cc498358d39666b89f4ec50c888a99432be63896a8e22228ea1a4e286222bf96e23213e2d8969291a40795949d21413a5ec4f87f53454cb144413e3294d3d40e22f85b0fe67a6e129232bb84296e1624b55f35c9b)
(br 150
(k 7 12 0x27a5684aa2211ea1b062864d863a3e35d6b14d1675fca195f13c35c09e6b94759c9e88fab211d18ea18b760cbb047ad66b94650c9b59c4dc338d711f2a6b59621375aca3ad659d432be3bccd0b115328e11c23c95162b397615117162d534f46514323e2863bc8f13d1626b97a0bd088a8e4d8b32a29b8b5a3e29a778f60d729a778778d72cd3b)
(k 9 18 0x24e4f48fb1a0aa8e89491115947c23e9b9614746d049a0a9885551f2625a89b9432aa142779353d413650c9a96a5849e9b25a413e23ec69653343d4d91350ef232588a30a34c4f10d711149c9882553112926a4c426c9549cd906b5147a86ca3ecc93a0ef5fd3b02742cd111262227a93647c26e16e8fad61122324d98e4ec6b33416256482943106b585656b26c94a8a059a763584987312e5889d94678828e3288e9112449b06b4ec8f8474af936a19b21112c254d3712726ebf8bdace47c7b58c162a589da7a21a5149120a1320ba5ed3d04da8a8290a09f1361ea59a960812c4204933bcb506a89a8d66b90a4786b1364d4a32441aa2f45c84d94a519e23d417c1ea778d61764787b2761324d88f8a68d64c44c50d0b34749aa965a8a6878aca4f4232b29224d47a96215a2141fcb341427a9d842a0a16a4da8a1882ccb10b51ac1ea2ccb119c8289e90a254d913b13d23223259c6b92648821491524232488ad2f4475390850b114a498bd3c47a86b96744450c9b8730a5214d905c8d55ac9d81aa9e911244b58f554d1f0ef14359c5988c9622969b854d4b47c47c8cab212a2c4444811365196a2a854d8d047a8e2dc8f847a4e5a86353d33a554b08f52326a83644c4b552c4449b2aa9b8478811314dc8c8d52142ce5aa523c86b9650b712912a6c83190a4d8f509e93688859a3e1223bd3b0ef0ae444a191f24e2dc4a49391f59c3184793e5d84885b87127a26c77926306428534912768f8f507a9834dc5951f4446b07792a2d654d1f04d91111e9b8c62924448f93b2cc7b27551)))
(k 9 17 0x1734344eca09291734349f34e1354359b04ea1ab58a28b9a76276a58a2a824d4a6b1e33663d5314b26a494435730bb50ca295951c1765e8a395128a8c89b0bb55c2cc4fa768e89294748413aa593b26e15963c4e89f5cd050770b5ae65dc711771395642ac5ca3a27a5dc7f13f31e7aa220389ea1ea9b94b445531733bc17688888ae65050d18e21a5d8ab296cd852d4d564a98889aa9385cc88886aeeca8655731d418f524acad6c181fd775343548699e9a85cd1d50c49c264b8a3a27a0a6ab6265775cd112dc2b6b995124e9d84b8ad2e62e615aa889a9ea0ee0ab3d5532247114d14d0c74d57315b264b715114b1567a8fe1370c720c5cd355ac544ab296cb84347715a23a44a4e13717656c60d4b31d434041cc5589721a2a61dc5fc3fa6e0931aa9e8f52764baa20b62ce434638d62ec59caf0638d65cc33c8f1ec54c284c72ac4f43b8ad1fc564c883ba1a59a4e2d62429b95b2760c95448692152cef077a6e25c59a861212844044b89d2cc4743248691d1ac3d91214b2cce507716b1ccad0ad1125d96e8289b8d51512828686b85992e5586bb361561dd8b1054d49f824c9a95a2967291d33c5dc4e92d05c57556496896acaa589b8b916e7285258158c594ac8f51564b4bb91e2b235d3f11d2c62969688e9ca3db062ec25c2dc589210b728cb91591594f4192aca5a25ab2a6e26e26eb28969564d45993a20a24258d3d151594969aa0d70772ce25c5ba3aa889d28219a9a92d4356b1751ae59c14b5d5a71a75fcc712e5dd3b4651f))))
(br 161
(br 135
(br 93
(k 9 18 0x2d418e8e91f08f49d3911f1170d511e9085ea4e2428f8da1474e49a91f2d42625a9b2cc8c090a2b223a54d59434a992230e9eb4a2c5391395a4154f103d48417a4f44f4a14e420248a0a2c424c478a113e26d211b42c4828a9a7aa28bd8ac8f13023d4550828b29429391d16b47cb489a97327a16e7a8b6a3e908da1654f424250893405451b2cc89e82f4b4957485ab2148b08288093d49d4526a2327891f27421c7895929a4645b82f47aa9a13620cb719e55c6ba6247c51c4743c9312d5391832ca21a5e8a3a3e16127cd903649f5ad672929387891f28a23a47ca4842a8a9382153d08951521067a3a9caa60778ae90877a6207935d1d16f47c2a635c57292938a2a0e9daa20a54e4828aca3e061d532ce8eaa25a43c4a9a729e84a94d09513ab28528bd2769e8d50d5415270a38275611729ea4e8b84149d4c44c49ca8a1515342951d13b514aa8b09452be4eca6a7a90a1211610220ea88a111e40486877ae2518830c714557c4d4cf2a610657c9a95321c306b6971302a38a38c70c733c41c9f09f5156b59c35449cb998b3022ce84aa64d431ca9a3a1629db220b8a8a5b4ab9392a2a9862553262af8bd19e60c5c53b4f43065ac60d5f27aa298b08311e59c57c9b54c16a63a8e14a4d4a394d16a5c8af95713e51c5a9aa11e14d1127793d51cb388705710e6b89a85aa8e534b5a0e2ae60cb715f26d6f4852d)
(br 69
(k 9 17 0x2e628e8b8a3ac65fc33d5f15f1fc3649b94525a49c51d2154c162a38f14f51d11d4dc24224272b069a8a6a622b217a9e9210f12c44d487464306b285897a9385c98313667823c571075bc2dd1d0b723a4dc7f083962438aa883a3a4d54714749c136c099ea98938285214042749305ea6e54c788a9a7a5884c49e89e91ed285290a274d919e8baf62f52d60c9e9714845ea1258c1655c53d4c44f49099ea38c1b3613d48496abe23e4e4988514ab93960d210839454855f564306968cf0cf4f4a38a3a3e30614a5c8e528a3c4b109089cabed28c190a51c969b28e86c93d1473b467855d3d13d51c67a4227251c1fc5b4cf28e90a6e29211e9ea3e121306a385f96e96aa608e8f52c4aaa8e2746782b86b0fe2ae4e8bf99e9e8365371423d43d53d0a4a72394c09212ae515314051762c5944dcaf876a4e4c54d17d29a448f517e51431d3960c988b2a32ac8c18498f548460cd94d427a6c855c870ed35c41b0626e588638b921a8f88f92e03f60cb313718ecda3a13a24226e7aa0224c4749b9b28b8bf8ac8831272cd830b345c4d99ea585c8938bd2c42a28c94523a1ea9c88ca6a1874dc93a427683d52105f97a2151d2622ca938789263064e8cf51c13a7a831d6d48441d2740421a8e8bd0ca24223a35d3915447485262274d90a31831b20ea2f4b12fc678c1b222da2a28393716e90a5a16e14b29a5b8a8a0a2c69a8ca1270fe2b9220aeb68238572f431c4b82f8e267833c5bb3e5fcb7aa63064854747d6b15f0af8873b422ec1962162b785988f4042fc599b23584646b87121c61d070873bc3651713e498828a8a420f51b22c46323c17a6b9da2422c4c19de24e5bc779590d73b455c9326a9e861c9341c5709b8c39622f65c8d52de5f89693d23225a988b0a4e2c25352123c3b49089c96277a8e09a1423c8728e25accf0b4a6e61c61cbfaa217eb18388439deb793947d3b)
(br 77
(k 8 13 0x9e92d16525a57cb10670f24b44e94213a404f510d33c4f4989b20fe2b22c54754ca392d16a214d91da28e10e51c98b364986c90d24e1caa399e12714a3c85c99e0fe58a2e27845c2c51d3d42749890a16e54ca39312be6c821aa38d69688b91d24e24e15ab290a14749d2d0b1364cf14715319e51d2d29a4149e91711d25a9c9263289687f57cb789f07f5ac49893a8e6c9170528d94841fd2728e22e9c92d40413eb594712157ca69da0a11e449d4910d4b4498d933d6d0a3835a2e33ca111d067aca9390a081262589b227a19e9891724c91)
(k 9 17 0x11d272769310e52a2908a38b720e8084dd0733c5ec5089f49c2d4318b710727cd912110d59c5c8b117e18c518b74b416a2b45c92727c484a115927451866a8e364c70cf2e23bc31cb70c092131d4747c13e2dc544b196a45c5ac9d3642844f4f511d544498b3ad65888b83d583564464931924d415c93ad68089089e935464212c1a3a7687a85b98e21c59a3e26e106728638e547c3399b15945c47d6316b544cf1971011633647f4dd4549c7a84faca2ca2caa6a324d427d1d1372028bb0613926ac197f2ce498938ef2ceb584f51724e4dccf09e93723ac19392ca16e86a3e258779270ef27cb384d4d70b313e9b82cc7931c2cc4faaec18df81fd372aec18870d91ca63b36036a023c8e545c5b0c713d3bc4848b91e35c23c2b92e0c70f22746b2cc65cb399eafa960a9a0e4983187693d3bc5188c92e24d4705702b9265186705721c9e89735c0e28c92725a678cf94730e5bc4381c55324c24cef47c5bc30e8f88fade4382c4ef23ea388f8e615a2c45bcc395735c8387786714c28c5f24c18e8f92e0d925a8393e2d85bc5709751c45c931b21ca8f97e12e45caf817c793026789f2cc17a3889091955c5945e9572da5554710718e51c15ca3a7a9681da2246ca422c49e8ae51d6f1532de4dc8c94747c8f0b11452d43bca29262b42fc56ac20e65988c94527c51849d6122e4b445d4523c08f464989e22628b94527455c4391f16151c5189f22e5c828ced28a2746c91f31c15127c47b0613e518bd89f51c544bd8b3055604cf4dc15123d7b18e13515a2fd3718e598589de47d6f1ad3b))))
(br 131
(br 93
(k 9 19 0x4f50908911e2528ba722ce45c424d92123323cb02908a28f509548484a3a0bd2128eaca10947494a9212145d57232af8294a3a5245c57d1d4ec45d1f11d09ea1214a90a5247daf0cca722528493508baaec384a5094ec8fb363060ae9d89d9b20f2a491f49c19e478891361d24f84388f18e10e90828eadb02b38a494527c4648eb0e58c28a4faaeaf8af89aa4251c4853d22d2d014c9f60cb584749f2f428a4fa0a2ce9d833a8e14d5dc1c5831454648289fad64ec930b9146438bb8938a3a422ae2ae93a5a0aa4854527c4fc26c7917c24e55d2d1834fc87074a5a338949671474b426c2549f4841729090e252a28909275650966c21a3062e51d0914642f52727c28c4f8ae21213e9392d23ebb821449a525153b13f09f1369ca2ec38b619e0951e43393e0f24788b1811ea4b4750e647c2b24fa762765189e84052d4642445a88125a36480a3a23a9a84289e8aa9b23029c9734fc4fca2a5a1deb7826c3c9ea12a8eb5609526c51c9f4244b418c5297a2848b48461cb48c3a1258c9fa2eaf83c849c9f92d28a4849f0d64483590218727c850c393e45c731271392524f84fa5a4d84f9172eed784f90e2d83e0849362d49c90e4d45145148746415a438b94741292fa324875dc5296b49c4d419e4a88749c8b91d564424424a29ea364594c1a4e55c49cafa5a4d4514b2a3247d3d0408b51b24d8bd1261271e44590928a1ea4d92a27a17a4593f145424969351570c72b22788f0ef15d5f2844b46545f2952112715a2e448451442a5a18e499362b2242a291f05749ca113924249ca53a483)
(br 77
(k 8 17 0x4f83f17b30645c6705309e32633abe12727c36451abe1161f88e3266ac870c18470a64f8af91719c1b819c8b0fc439060a316a4b5552725f88e8aaace334f51424749e9394244e5172322aa1125ecd5847aea2945a9b22022c4459ea908cf82d99359cd59b70b927c4848b4b44f4434b3a5a4e56351c0ce94829a421215ec252849212fcafa8e2f68eade25248476890a6e09f3b49b9472d4484938a125a5882f95f28c2c422c409b23d45a97e26e2fc5b1ac3643692116a2a64189f12d31c31c1e49f0852b45b24c28a74813cc72b44383f11d28e21a49d6315f28e9c83e24228cbd96311c2c466ca396323a244a30a32f65689f4dccf)
(br 157
(k 8 13 0x8b91e21caf8948f12ae54459d2d51c57c9b91d33c4749715347c4984750925a25a8c88c8c38bf49d5b1092728b84b92605f4dccf15347c8b09393909ca4e789da5142852d13915a204428a385f91635c5715551c969464485190e28a4b8508969092a2b29269489389baa251459c9b9454b50105191f22428cbd12727c49c95127284d916c23a2c69392d4dc2124b4ad19b3c42125692d4dc5e84b53725447c8b927284a28b61674a49aabe2523c44e57b12d4d4a284792759c4e5172fc6b)
(br 69
(k 9 19 0x9089b8e230e2aa8f93709ba42162c390d08711e8f8e213961c61c712fa2729ba4e08317eb19214640ae9b8bf3bd770bea6e65c4704f26e21c11290894a725f94754c2129493f1094dc58d8705f4715549b90148517071066a525150d0ac96d404c08bd4848b91957c24c24c890e927c484748e24f97a1126689d0bd2443345e8ef2644b84b46b0969da5e866a8e47c4705f17a4a84fc968404574846315b49c4982a93f47c3d4ef29428a488238678931c4bd28428e9097224e5544dd0128e0ce3651d2c44a44648f89124e4857709151c28a968a397aaf8909b25fad627e4f447c6795f21a9c92d051d634e49f87799a0e24fcd71e219a17e5185fad24f4294d9424405454a44b4588d912255ca89450bf0d62c53f06c9221c4a881ccbf2c539474474aa8d90d919e4f90116213e14718cd7025ab625418cd72b47782aaaba8e47c67b360d62aea389316233d1d09316f18d012242544a4a1067ab2588ad28e0ae52a72908968f128a25aa392120227e2445ad514751962c49cb58bb96b2de848b29532529c894894aee9b9350570d909526aaaaee66c20ccf0cf4042f56b4848c82c56b19e8e8252a8a123c42b25a4ba97a55c808cf4848ca8e27a4842b29c93d3648089eab62aa948a512127a3c4ac8b29754e54745d7b)
(k 8 15 0x2b45ecc728a19a18e3647913a4f827e49d7b20cb509493f27a419271974dc8fac61420aa4f8678e2398b1163048a322d8b19de4982d9631475ec3997e0e6106bd9370bda8e554a293f4a48f91924e4783652128a4244845a8a31629c9171214045151928e17728caf851a8e4fc13c7793f58c27eb194545c64851877a5247d552fc94a7245c8f86b86ba52418638ed04f92614a44a52aa8529b215a24c5297e14aa3818e569062842946711715a49a0225217e24c1129493ebb83884717e2b849a8e17ea99461b2438b60c191ebd85b17e19cb18730d924e4845c8a31291594244251707119e908a2a6a14658d271ac51cb1a324fa6ead897)))))
(br 139
(br 93
(k 8 14 0x23d4513d3bcb185ba7e1de9c877a4211651426c5948f3944744f59f424ab86bac64e426c5149b5249da4e3c41ea4d83992927a7793b4244c49393b1275a48f2ae14733c9ea72c389ca3e238938f12721871e4729361ca90856c9b2524849ea1213666c26ccd90e0bd3f13947c2524d8d610961c56c9f3bc5b1312d2294284d913d49c27a4a89eaca21c94872a0227ac1a8a3c42545a4b2898a8a9e91f4243942aec3a7a9c847cd913d424b48c396949c5849e925514788b293d23e9cab20bbaf67a8bd8a2b3a84822c1e4a5212cc91960427a6b88f4fc15a7a82e4f52944a89339462cada3e11e126728204e52955748483)
(br 69
(k 9 16 0x14b07120c508908811e25c89e9661452ae284a593b2129e84253d56c17f4f48549c14224e84a7aa393a08151c9e85085d52127a7a91e2741b4242a39ca5c8508f5126a282325ea8e2844955b1267896217e1992252109f856955484710fea9835c3995962c509129083f8b74244e866aca6389f8848b68a5aaa90963224425692ca9b82969e91227ab29ca0894250d048a4a3945295516e2963f9210a395a316528a131c28452a1a9ca3e2720b951c668909391ca908e92047895a28e509121212e4cf09293d51cbe93a1ae03f95a6ba9621a598ef12e1551ea594ad28a274bf24c11d484b696324ea39452c4424428f123e5141deab83fa3e3d4a2a4207f47ccd13a0fe498568a123e3d4b129448435844890ae28f8528fe1022645949d24c47cb11812d2242a594508317e594e50b191224c2caa093a849ea5ba521420f5514499ca24e6682cc9308915a8f8b0a7626c244569421265ba720f51742ea7a9572e652858ab214a9d8509921125b89317314a1eab697547d214042644989d07127c5089c9210c90bf4e4712c408f4e52113d58432847440a427a94a05705723c4a8428a9a42418908831fca50c92fc630d702e9121124289e932418214831c447c418a51944e4ab8652cc5144e832a3a20c504c9162484bf2dcd9)
(br 77
(k 8 14 0x13d16240428a9c927404358810b528a49a5217340484a8e2429e89d0b52c43029c94533ca10a399e5cc850c716a0ce4fd4509d19e7883c45fa5211e1ca32ebb96752c394bf4e4296948c72722e6988b54fc9314b0891ca27424c4e9e213a93a5251c2b4cf2144a450a12b28788baa8a12633ca3a7228a24c94a7e425490c70b151418e102a29ca4e8948a5a7e5a89e93f0e54a4cd051529071494e55a417b56ccf05a8f22aabd8b0a3a12614a5548928272a5212916c4a458af6a383c8b116a1aa5282d97b5d5014843944fd2928eb1825c2947f19a0bf5b41c53d2742dc6687f59529424f5)
(br 165
(k 9 16 0x106528b70418be30e1623c9ae55cb383f88e8e525c3c97e49a5227e1ea948b28f20c74753d2b66c81fc49cd919a24c565391e420ce54042249c8948d527a2b49b889424ba8568a516212120cb74fc20c2244192e72a3e0972245081fcad24c5c82b42249916e8f8d907f23e4e8654a47885b83e2742dc4ea3e15c932fc4f8294224bd17e2b4424990bf2747f0204bf1fc9307f126429ae03fa52449de126204318750ce13e4288092e5982145f8b514917a3fa5216e16527422521272c5884a1a8f858d5b27a27a8f9b216a25c4e87f4043642fc9d10947c9c9210bf3c44092613a1fc5149733c47c2129489d04ea023cac20e55944a45c89d47d3d09d0fe7a85a89d07f47c6c97e2b9061423d4204ac99e19e9e866840aae9489d1572026c83652913a1ea808be9591ea67833a7ad58ac89d1692da5c4ba94a8f84e8d9202648909010710fe0fe908cd4a44351f24c8f12c4848c94d2821129e863a3a11e9c89c872893404404499124a44e8448933642b4274b31729eafa1261267a8be99e23a6c9020e231d1f0678ce0e2484930f20f24089393a1024a49ea12d0831c8912a27c1944085098e4f49313d1ca47c9d11d2c40fe2d48313e274d90b8a3e9b96e1421426c88c86c9124f89092624a4e84655b2c4474849712aa4849ca3e272142938e54055905b94223e568b10bf3644f9013246b)
(k 8 21 0x5145b85b9ca42424c2d4788e623e275092fc0e6498aa90117e1fc834842fd270509065b8911122541024194a6c86c8908892944a8ad1fc5fc15a909ae4982b5214041e44f527212598848893bc0b724c48501101364831ded782b53f0894851f0d71665886a8528cd132948b127e2523c8a29221326c97e2d82eab89556ad5f11f1095ec0e527c2943649f5ed2128a2d847a7e9b8a291f26e1b293894a12b186791f28e49c48424d5326e3c94509ea8a33825c5b0d647ce509ba8a33c8f89358c202b98b29471cab08bf23e9c89386b27414a2fcd91451472753d05f9b247c934253b)))))
(br 143
(k 9 19 0x29a11d5658b2d214b4b56514d27e4d4ac8c913524e72ab618b1ae2cd2d27e4857715b0a88f52ca45a5aa386b9271224844845b8398e508b35d694fc49cb50b524259ad627e2cc224c70d904708931c5ba72272a891618e22d2d2b61395ac2ea4595b17ea8a4e1595cc5f89c96e19293a968685ccc710d041a3263a8e5dca997626e4a463a762b652c6a89726e43456c4789308326e15a93ad621c56d470a111952c52cad09928e1265b87f5ac5b31c4853b0832ec11d3a52d2a22ee33d270d792d3d493ab64ed53086a4e1272dc9c84786698ea394b15321cad04dd392b465141051cc76645ad3511d24ea985ba1a9686793b4e573175056a5ab28969ca8c8565351190e221c2c4ba8872dd2d19a544f51591735b44b4aa84dc8954cac89ca6a7a8ac93924ea389ba769091680810d2459919b23aa9aa22a62ecd902dab613a5ac668c89513648b1769f86c8668d94fd4b094a7e2744ed371270fea994b3942b64ec6b8b72b25ac5d8e62a2554a9847aea2da54c77b16282534a9ade16b5545ba5244a428282fc6baee31c5dc870388970fe2b8c18c890d504b712721c4dd9b1de0ae106938970fe1665b82b8b73bc4b52c1dea581fcb72cc4fc872ee2824dc2cd270f53bd6b0274b75acc71ac31c1372b45b17eada8e10ea9828223b162d258c5b4b1b169b877ae625c1592247f1eaa587798b28eb9b0656c570c724255d9b09713d26e3f92754c51c6387119728e9389e9471fc4b8bf5ac2e2a389724e3bc49ca39531ea2bb7e2421928293d1292fc2fc4f16f31656c570bf26e1061fc5fad666d270b925d770b7856a5266c4bb0651ca985c97e4383884a831c832245ad3d504106a9aae2aea58594aa895504ab97e0e60ba26429481224ad2dc8b05190e0815dca988335c63820d412dc5a49e971181485472ec4dc4dca317e2ea2e2b79374844dd4909726e49d534ed09)
(k 6 11 0x212a892915a21a4184aa7a25a5151d2425d886834a7a4e85293b13a0b65ccbb4145d42850d15a4f48e9213b42f4b1)))))
(br 119
(br 143
(k 8 14 0x8e87515a46451c26a4752723251c9154464454c915a416ca599a2e68b9562b26385cd6f56ca894702d9266a844a964a5210b10d53d45bcb9a2e1da639294e458c51d2113a122a8a6e16b48404c93ab9a9a252bf8488bb07b1764eaa65ad5119a2a29c821c8b16a26e35ac687831c5c8938c72ad3d0c72e621c73052a1e2ecf50f50e64e863a722963b8a991718e13a23c8b8930ed21c3b9395bcad07327a0e676a6e24254c9b83289d1052ac5c9372442deb993731c5350f22509)
(k 9 17 0x17326e4b44748c8a99714b4295211122c6514b14f42424c4b112d2426b82944989d35c35c9093123c4f9761832c537090b464dd475442841429085fa5a2cd370b31222c4428848b34844dd5108f16696a7a524242b089d1474dd193b414231d612be35c1da638969ae1264b49ca6abf88c86ba7aab89aa6e0d65456b022c932cca51371a34f5474a428aa38a38bf20a0ab42487a7a4e8b388ca52ad8a38b3a124e91910956c8e92121e2f2a3a7a3a89a827d354a46b13d35627aad8b51194849c8c1a3a14a4f50511951c4152903594928ea8a1e5882b6ac93d13d4b4ab12528a56c5ed3d14954d7309eab25250f2ec29a9e97909e94a849752da59c4f55b1455249289293744411ed383395b11e9b929464ed49c2942bcbf0ab0bf24c4a46b2742d6948948d64487882ac9f2725552956c0932749691e3a4aaaa214a3349e8e914213d4644fd251422ce9693aa38ad843d3d16356d272722a28e88ea8e28a9285789ca6a24c87a5258851cb9a8a28a11d51d095844d4589e224e43c8e92d1e2a883c52d0969565152712d57d5b08126a294878931569497623a24e24e9b91d252a888e90f24ea288e94524a4a458a7223a514aa8a10a149c5849542435443c5a9422e4a0850a52142a28749295449ba5a76a0e15b4844250521e60c56d6f147087a8eb78aa90f2b678892a7258822c57a4243c2c545055a625c52d055a5a5d821eb093a4c4aaa1204ea1eb796128a2fc934f517))
(br 131
(br 140
(k 8 12 0x1591220812ed450ed2a2176a296a28a28a8095b23e4a4cd1610b5252a89690e92522b2a385a962a2856c24d51514910b13353f13516a23ea894509d28a6b8a48bdaa247a1e2c6ad858a8e4f54504735431d110cf2f29b8498588c0ace40a5228a35c3345a8a293ab39374045e47488f5452d0ad0ad1ac58822c6b2fc24a5f9454fc24d590ad25a4fc5b44f4911ac4f89f85a8d6a3816a43a7e5d851c9117627d4559c16a2b4acb365142ec911511674fd470969464f8a8a1e4782449d0ab13a7685692627a5d8a30889021dcb135cf1)
(br 147
(br 49
(k 6 9 0xee4f84f8a69595ec5fd3f1ac2ac5ccd70b114c4d4bd8d62b84e9ae254a284f956358a28a62c25e5730910a54f4e92ec13e218a28a28d65d83b0bb5cd67)
(k 9 19 0x1730531371dc5b09f8a615cab0b99055445cd090bf36423d0f18e3545452905fac65a93947c4a43c89b91e13923cab2ce678284514489092723b8b621e4785148f2acbb0ad09e28c3b84315f14c3d8bb10512961c4a5390ad12ac88f116c21c5182853923c27c519ae2223c56717e5584048b10e23e3b83a53923c5149f05b28427c5f9ae0f62fc55962b984fa6ead8a092d0ed0bc9da928a696a4d44f89cab2788af8bf156b084aa1e09f2ac4d4bb05b4045f90f51422c47885112948748a11095ed371ac15126ad1abe5ec515872d62b2b18a2844a52b385846b06b4f42a235a6e5241ec35af60b6a981654a5572d2969092f658cc3acec1835884aa658d1f15321e59c21d632821d84dc27d290f21dd8323e0f22f263cb1a3ea98a617610f2be438a311e1d8ab0478763d827c8f10e1ec530990ed2241e4951ac0ea202558791ac3387b5ac0d628d0f11e2ac569026784f9491011aab389a83bace78823c6397621c0d69a83583b59c9f15928c4048b2fe1425259357c4041dc45b0ea98346af8c3aa64596717f21c3597e1e21762b2a4878ace4f8c988754c1ac5097531c54c8b2ac2a25a5012c69bab62383d86788f85b33cb186759c514e922459c6111f2741ec3b89f0bc19e2d8871564dc431a305e2b8761ae61d830870f613e558a615728a5844949a8532c2af8afaced18ab2ec1767685d9b21612ed010a893554c54d652824e51f17b2a659c9a99eb982d8638f61e25185fac65142b22b8578ee2021d29c8a89ae3d86490121d531012ec3b48891613e22c22cbf09117e43a7e04721c5f86705dabe2c49b8ee23e404bc8e922c57c5f8519566b81e46397633c9f4d55b0bdab22c41769290224a8883c4a2ab65853f096902102ac91159c0853c5750c70913c52528a254ed14515128a4e8cd1291e45ed370a131c4dc9109d3c5351ac71))
(k 7 16 0x21e1da9494554c28aaaaf62a68885fd1f2aa9f93902ad5347c6b9452c22c2aaa3a2aa3a53711d4b43c4ad85da1e21e2224fa6e16233d372a259d2d2c25d4668a296a4fc2c2769472a25153947415119a9faa68f8b489c92d12d5a427aab95561c47d5143ca28b4a7e9485882c4bf17227a509e21424fcb549535)))
(br 139
(k 7 12 0x2ccb385993d1d217e4fc6b0ee2ed5b0b31aa5150105690f17651d3d0bf0bf56d0114714756d2523c514a48ad9474945cc5cd472c29e8b08ada7a5d9ae1aa4dca28d760c908a397e35c4fd5b1663c4b109e96659427c8f28e67851490ace2429b89094526e478909ae808a397618e2ea6a8e547d19)
(k 9 17 0x6b49c670ed27a464c71551291769888086c90524298882a929a8b48f117b4853d078962031d732ec514948d6bfa7a18e5cd4b2428c82ec51ac218315c35a7a1768ca4e6b83d5731492e69381acb992d2426ba324785552911d4f4a488093d4b427aa497b49c1c53107aaaa2f69890109714927a4c54716615324cb79ae9a813a80a8e93ae608f08722c6b464bf0c18ae51c2f62b85ec4ba8e0b528c572fc4fa6a0a627d2716609f17ebd88f111111132388c1af6a885ec5889f12d242569162545083649f09f1ccb30f628d3513551c6b03988e26a3888b33c1221ae2cc238a304c9662f8c760c6b12e27c17c2392933c5ec3c58317b61c51d2d23d194dc4dc8284a85f8ad2d42d6a8b2210eb7a1e0d55cc5bd0f4e42fc82a7e0b327e6686b90f2ea51caca422d27282b5554e435c27eb785651c0ada710927e94835c5cc970ad531214dc22c484772a6238bf98f09533a1055fcd71355dd532d62cd0f0ab26a4a539544711751755042425aab22a62d5510928ba2d454d1d0b18a32d5351495d4bf0638ba2a26aa7a1aa2025a9752b44249290514d1094955313d4a44f4d510534eba86aa02448b98ab0892fc87a721da35463847ab211231c94912284ac8d611243c5d50923c22d0110154da90d52123b84248708490f3548f1164044dc808d656813a5d56721cd38b591620a5d487aa651cbf11c494bf23a4d426a88ae615abaaa64f4b28b289a93d54464521354414a095120243c6a91230e224504e50e5282b29092a29b821cad1211b23944e8872fc9ea5221e5cd391c527021e239161dc59a6e2425a4c70d718e9f8ba8d708f175484c709098e8793769c5a45250f2a25ad291051aa5945a8949ca31c5956906a95e908564c75d5274651f)))))))
(br 93
(br 149
(br 85
(br 123
(k 8 19 0x47d3b0731ae1ae35839942c985f97ea8ad622c5714e0a711f4ec7363c1cc9f04a93b10a7685ac7332428c811ac4ec6707321c5b8cf0b71de0e64646b1ae97ae60ef040a126b8bf1cc938870488e680aa6212077ae6978e60e6578a996e28c67828d092a64d483a762982fca310921aa988c8a32a66b8398a49ae978485532bc1ac0d635d7341c4b5094ec6303bc732fd1704ec9f22e31886886aa245c184788789721e297a3221a9c85e93b16e47c50a123984f9460e64389a8af23a4bc2848fa120af21ab590918c808a30af2d65b8cf17323e3c53b1911522dc939a51452928c8a2afa8b8d6b18b988e85ba1a0ae5c91721221243aa617333c55d17242578868579571315245f4a145c4e51f58c83)
(k 9 17 0xb719eb992f0fe05f54c8705f12135c3592f0ce298c786b8a754c11ab9a5e2a69a84252f2a64b44b5571214fcb71cc33c5ac484cf49cab846896aa653849d112124385cd272ae4fc4fc4f5275acb720c1fc0be11c5b8d6b58874648492d13d1d25b8bf0b755c5388486b8873c52f1cc13f2dc93ab24f47490608349c20cb733c4045652721225a78aa6b184188699e2d62bc528ce54c0914649527a5380954448caa24b5a735c0af254749061fc358a30af1cc484d72dd330888c3ac60e6b995321c5385191935c54d274ec17e244578d615e588534a4840a8a8c83591a2dc7311f27225a28aa69270ed2529cace09221459caf0af19c1ac8088121c4e4a4a3e28a4b48f8d92fd5920c42447cbf4bc0712fca90bf57c21cb708349d5306b17e08d524a29671cc424a292754c9e9ae0f50d92bc399061069e89f09124e0d9152578578b71a44892a2323989e89e96e6b8d60ed2226b8238e61fcb14cd1708890e589ae2be5f91a28a0e296a6a3d471242234a2a661fc7315126627c93a223d4908d62b2868999d21aeaf8c615107f47c7306b49da704d551242aca6635c8489aabe398a924ec788483582f92a4f52717e3a41c49988d0fe3985f87ab1e57893abe1d2439060d63a4508428f51426b87f28c1332bc908e920c84851857828d6717d21a99a4e4190963c14251abe6788f83c51f24e4b417c939425188face3a53b0d745d0703994247c6b86b892abe49c1ccb712f12a2be6b92715f2dd1112709547c398a8a5e5151958c9d81da5fab24bd17035d1125eb193b14c2622c48bab22625f8d70889ae9e8544d74bc4bd7313d111544949d23185089e888a5e1225f8e616a74888a3e25e12aac8834242fc588fea988888e9211094b4b72320be1fc17c3fa222828c89893e9390728cef))
(br 157
(k 9 20 0xb98aba1e3b8a70af85449514eaa8e626a508519d2838b99de0d522224e8c8469274251f20e1634a55f15111f354968409d20b62a80cc471d223e9393a4250f0a52aa47c7b8878bf41c47c2fd0715543d350aa8e2af88386b0bf0d68f83b9ee59c8d0b1a3e59d191cc870ef13e465171271512be1ae4d58715149caa91721c7786b91717e7b84395e2a23dc5688790249cb394e14e074aa2838ef0873dd7322e39821c4b4d743c59d09035ca98ee3a48714e41ca392f54441d270b3a0e424f728c2523dc9f04721c1ae3a50757c22c41c3b48b8da20ea290e2d46c8a32fd6318c16957c938424838b657ca72322ae57c424938ad0732944094e8791705a8224c928c5f12712110ca70e68f841c8fae6192878d6165272d592d43d6f29e59ca382c52d28a4e414a879453a4b3b0e3dc59d0716f30eaf8b1a2e6b90e2c251c21eb09022c24b49d18720e21ed08b99ee595451072be43cd5084a0e3dd2927c0b90fc690768da1e28388788799220e6a8d20e61870aa20e968c6878b621241c8ca3e0d247cb294745c871465fa860ee17347c3594608b0d61ea43a1ea199e11611c59c27a15c5b1023b84688093d18cbf07743c458cf45c1094bc8b8afaae3c455c7743c34e87a4e4a49f11747cb3)
(br 49
(br 139
(k 9 16 0x2ce6c8aa8b62c6a48b393d2c64b4b2a8a51c2624d84709b3bc202b38870773dd271272cc6baa625e4f416ca3a92a1849d432a613359449c99a5ab383553d2bc24e9e90e33d3112d49c7a90917229412aa995e28643ab228628a5249b15e7b852852a4e5986c8811071b209b15eac99e4a88708761c948579873dd6320c58caa96527a1314446c8af165252b186ca869c83653d4b407f35cac92d4e44e4d92cc29259d6528e4f44184f9669385786c8f12c42ca57ace27435ce51674b45bcb4888a7236472a7a99abe0398ee3f88b2861166b83b94321c212938d60cf22c4e9090cf4b49b15909533c33d3d20c2a66b8a190921d9307a93a36435c4349b4b533088a723644e85289f4b41dd090868f23f966878938408b526c292364ed2340d27690e51c12751c9ea5a36458c93896abe51d491312aa8896214726c548b193a6481fc4b50f28a2bd532943b42a4a508d2c43f84693625a364812cc5942c4d950cbf)
(k 9 15 0x2122bc868868af212678bf0d70c920c5149391d20d7333c61c28a41ae65b85cccf17a868bf51c2149398707714e2d8bf5ac3a4a19730b91362bc3fa4e25a748470feb18a32ce25aa1abe15e2d87b943090a861067a85e8a1abe84852a8a438a309b4cd4741c1dc474a490113f46429caf5cd2f1090f522442865051a123983650920454c419474444449d3bc3dc2927ba5e13f24e27251486a5e7b888a8eb987488e14eaf823a27e90a861515656324e17274823946af8a38b68393e1365647492153cb798754c93839abe08b12a425911534f42dea98afae6909ae2be3d457c8493615f2946b9432d626ca6a4e5181cc25a29c7a8e659abe266a78b98b349c9f0849ae57c294e924ea98832dca79671531ae51854c6b9272dc57c6b9673d54321c1aa564b704fa12b682dcd909d5cc35c4897a5253102f53d2528485eaa2a2a5e10d28aa88910d53d44c428cf52225249d16f0d53d52d04889b07f59d2716ea98a1893ace43820c8720e2dc52527424424748b309d3d421d430b3a4e1dd3157c2dd2f33d0f))
(br 181
(k 9 17 0xa188b61d392124cc9683f86616227aa19592a62be12a41a663dd2708b2bc20c5f95321e57c4e49e9651ee43d431434cc7309382d90726d432c61070d926d4309b2664bd1757c28a93a1e0a196357d172e623253899826c3fa624bca72ae50c1dd17212878252b1abe5cc998b9a1e838e6099abe3b8ef28c4748492916712d2ce50c9cabe4bc50cf745cb327c06b43c8b93612d43cd71170fe43d5f07728626c15c28aa9a5e6b87a8da2b22c4b392127aaf843d3114535c5791d4cc4cc9687921235c5b03b84721e3a55361c48426c7714535c97ae629a1ae8788794e8f88e8b9a127b8e62621ea26687a9a1b28485297a0d716c87a5213a0e925e6b8a509d26c94a1eaf94629a2e2848968951aa8b9291290a193345c8e8e635493a7a3a417a848d5484252849de1aa204948a346449c8484aa2e868a78989091453d55910d49c2549b1d2879065b843c879368483a9ea1024882453d13d2845d050a7a35859c879360d224e409224a8b910f10f49c1fd074841022dd270692e4e908face4f449d071d2484af20c20c4d82b85b9363d50f28c0728af26d171173d48f88897323e3d457a4e2b2167545271d2878b920d330771730f759c5cd5716c49d1708e5981dc3385715e2dc8357ccf)
(k 9 18 0x14517e47c7b9390b71cc0e68b93d1d2af843cb713e13d20c43cb38aba2e4f8d70d91ae3544a4a52dd5f4cc0e68789f5cc0873dc9496e27c8ba8e08090e535730bd27c35d5f10943c8ba5e0b395745c47c2dc59d2745cd7ac651c2c63dc4392763d7320caf826c8311f21d0f33c45c31e26cf716345ccf0a716345c6ac5757cb309c8528ee5986b8459663f80eeaf91a2be3f84687f35c778e615f1de3988b2bc1fc55cef09513a5f92720c10957c5b51f12d49d171ee22e5b4afaaa3a449c418514832d255c20d6723e35c4e4bf45c4250f50c5b46b829529202a1846aa228a9a8848fe21245d1f1872e67b8e62224e4b191d28e424938849ee5190e27a4e451d0910947c8090d24e27225e84b0e05aabe09eb0eb395915f2c52d26625e4f5091cd171172ae4cc4cc98a724b49994545d6709b15e98a2e474a29094f44cca31593bc74884a421172b6b38e92429390612745c8e857a1a14561d0912721253420d0d5ccf715927a10d4e49093529a9385390921c2aa849361d2a7822c22c8325a528a7a12a282c42f559242284568e627a10eac9aa274f507907307322c4d8874844a8ca98b302424a307312d6449096207325aa28a33a454484a5e0773a4519514ccd743cb70770b347c4d82e51f24247450c93a2e13945c5a4b74244743dd0d5cc832be0be2b21364191716e28d091450f528c870438ee21a4d9172e42e62b8418be59c11ca29360812b22f8a8ace3f859ca693520c8749d0f33d53)))))
(br 157
(br 135
(br 132
(k 8 13 0x1265689d14a224bf13d28a5390709e9e24741469492d2f68389e8b32862868ea3e3882a64853d20ea187711eaf828aa18a18bf4bc948bc96916690a7a2a63c4b78a747c51494a0e09520a8ea0e2b4528b34f44f4a712f29a4e82aaaa16650c83a8aa891a4f447a9e11723d431432fc598b0a3a23a8f88f9433c427aa1abe18e4b4a2a0e548b091f1665244a4b0a7a23ea9827d070a645c584a3166524a9a869380c7142b98e617a294b31ec18e54c7b32424e8292127c5bc1dc9083b97ebb9290773c4555a705714309115cbf51c286528711522845988f31c4750724cef)
(br 150
(k 8 13 0x549352868389e9072fc0a554c47a8614683a4e26650c4f89eabe5985184e97e988515070bf2a631d432622cd1d07314e29e9986a94614f46453c9eabe2de9896611e31c224a750c21cbf07328628a74852946839721664f42cd17073284989430a526623ca18b32e450c50d451074a441c9d24c4a45c93e778438932c48f0a729424c9f0b12e424c9d021c712fd450a9098926528b793e5143448731c49c8c99e1262fcad8b32be166998a715141cd53d42aa41ca30a54f48c82949a8c6112a2880831a7a3a55350c77a7a4eaa627a2cd2907114263aca54caa8c725274863ce95142944f5290895141b47791e9089089e9526a92613528c13a9eaa62e690863945162474af9663d859877ab627aa993345c24e4055b0b7912a19194bcd7)
(br 168
(k 9 15 0x1624587741c1223b8472cc122a185c8a341c25e9984649123aa194e143244ef08cab224e828a1a42286519ea0793d4222ad8ee12f5145c922598aa8e90ad8ee5982743c8c6538a18793bc9794a4f8d7054cef49c4f45f8772cc355070a70f10a7354b309d3bc838b98ab9665f94a17320e528e616a17e41c9147428a4584884489128c788aa11928c851330d613e518b3274b9047d531722c454cd50850a51542049d1623b94617a2982c48d13a2023c4a517a1026a9666b8f609091d54c8f8bbae65f85f87741c2865f8a1a0e3588391e2865384840f253a4e47483a862aa23a14e938bf242a18939d2b988e8408d550c154b114e6b8539071ac6308c92941c5c48ca3e0c653829293a8611e838a756c154ad84f286204319ae5190e0be11a162274409de1c41c48c8f108b0c68e90e5f88f1661ea2324c44c51d1e25f88f038aee8f8475830f15cc26abbaa6778ee0ae2664a4a493a14a60c9793d0890ee589e26c8911292748292f2424c48109d2663c4388890c893d3c43c905154d50d52141627791e25e22c4ea8a6b82e62f90e2e650c3d51d1222864397ea38555451aa14a78983074b4656c47a520d74a53311d50c35d1941c93)
(k 8 14 0x4754322e49c0a6a189a88d2a639847d4324d39031a4e4280e215539244b30a2a8620e1d26b92609133cb32a42cca996918e17eb789893950cd91310d52fc4388f91d143464b117f2869e8ac93d514f109f1271ec2fc3542fcf118ea19071291e2779261a71eca192727213d56d5f07745c4e4cf2cc31c5f95316f1172de29e43a4249c9c89f50c636ac4a455d3d0d2a322da9491f4d44d49488cab22028282cd292869e8939d228697894ae2a2835cf12e4528b34a4a484f8932ca1cd450b345c3c449a3e28a9789491f28630aa7851a6a26ab289f6ad69078a3229414a949521664bd452623bc166a2a4ec693327410e4849c8cf13ea189d09d0d71dc5f8a189d3bc9c88f24c518354528f6474474930f533c4f96624e2947a93523a26a23e4698d24e2a650d693644d4b507a90154c53c5985aab6948b99352862d4ad92931c3d4a191f3553961c79))))
(br 131
(br 85
(k 8 13 0x13947c4fd5113f2ae0c74b4d74641e2969de5142bd3f25a2d4a2a32425290bf0530a95ccd74744b5170f70f147c96878a321d28e85cc5f0e923e5f857a324988e8a10c747c8d1cc4642129493525a0bf4b5111734648b9261ac6317311f1ac12a318c74f44b48c92759c272578e5414444214224d728a24439a327482f545119252298731261ae244f12c533050a725442a24f96749c23d091514cc54519021d572b627d2d2a24252905f2ce2124f8a53c455c84896a4e2124e9732663c4464e531ca3)
(k 9 19 0x21c5457b2320ee1ac24a7b955039a523c46b27c678d703b8c62f235880ae65547490eb182d4aa93e0d70875146395558c6319ec984e5611094a44e51d11d5448c854894a324d427cc74b4a304d5655144b427d094a421d1950c464528870638d628ad19671a30d64f94722e0e94a4aa8731e2438c62a2ad83d8f124e4a4af88f19e1cc4384f9271e23d98e17ab083da521cc678631291da3c46b894ab643b4613e3c4530f51ae3594628a0b390e849932ae948439570873c51904586a8b918e3188f27c4a4530530be244cf0e628d8750c4709f12956c584938d52a28e92d24e4f83da8ab988e92d64c2b612956c9f2e624e2a24fac213e78946c184a4f51222c214678ae6514cf22e028cf14643c49291a25a54854a4e2a2a28d55cc870b90c756c43884ae63c44307309e2e659cc39290c74745185ca321cc9f10945d4304785158750c2e4a288c8e63c4584a35cc9f04247350c5387e28a3d8a612728eb98bd85c8d728a232494939aa23278ae62ce2390e45c11950c7782c8ee31d730c73a42244727c28c2f2545452522e54322ec38c62d82e424e2bc5327c6786308f12d1526a893a8a15e678a894628a5c81eca53c57316c8ba6609109f354a28651423c4531ae3bc12a2b8c70beb984fd1908ca7e578f528a4242b44faa245c7791e0a611e8491923e45d4324c50c3c48c90906a8e21544691625ab38238234fc1c4469675cc13a2346b1923545288b92725a04a93d5a56359c3c49caf633e5dd5150c14aa28d51e20e6929275cc6321c298a307892d4d45148d12918e22cb391756c8c8af9de04a94a2445b11a364a30d62c6298298a50af234494538b1152b984757325449ca30d6318f625a45c8f82349aa3e45d5b1550c74a48e8e93bc25aad8c71ca1227894516a8c88c82ca523a418cd713f47c478a628a1d23989aa222a24d51f5cc5148492d1450790713c4a51452c45aa5228a8b835d2d4654324cbf))
(br 123
(k 8 17 0xef4c43552514d2a6156a99732bca4aa24fc28d2713a14a54a3e2a2484938ab39454c54ce525258490a3a24e4953913d5141464854312553c25ea988728624c5cca347c28c49d212fc534969250ab09524c4f8b67782a62342347354451843a862a693a3e29a98850d533bc1cc5bd430f128d252442e6585435150904856749c4754f07356c28c4e5630a88e624d730b9a42a9a3e23e57c93a8680856cab0932b61312a651448926a197e02bd672aa50cbf58c6b0d197e56c771870bf1e22bc7315624c8f078a862ac50d5347d17)
(br 119
(k 8 14 0xa893e14a20a4fac22e4638a4aa6b98425a728e5f8828b08d72a659c632ac23249c9ca0a232928a191948413e122498a653c584a796627a3c4a9ab625a1269fae68884982d8710f65297e639270931dc3245c8a529c54d5f15f27c1ac5089293d0d65392726255a129784fcb19560932ac3d9535cc24cb31511261514fc9095682831cf10b62c612f1cc93aa62b224cc72ac5cc9d4241e2558b309f9e24843dae612699a328f8769470b194556c9e86b8af24c3595625a9984fa8614a54cb189ea8651c0aea189e966498485930b34b4a295714558d5b2fd17)
(k 9 18 0x8c8ad94549c56cd70f11cc16925a1aa6b9192124e58718712d0af61d6d24e4cd672cc5b0a493d2ce445332a624c152b692756cab08f13d13915b11c8493d54c49c848849392cd451473c449c9c8f135d8750c48415eada3206328eb3822c468c60f6a38d613111d5b0ada321e298926b189789f8e6a985241aa3da7a9383c43b94a234a91261628c96604e9da22c4f4d9064ac2a3843aca2cc514a518c13aa29630ed4e47310923c28a849572c6394514f11474e49350cbf063893843a12ad9462f628d4314345c29831c84ade49c6a9190d718e7885bc789ae23c23c6ba8e59c932ee2ce978465212721e2485352120aa28e8caa20be27e6b90923a3892721d730d7484639870c74e4848d3a4e598730a710931c5cc7728c49d3302945891a39849d87173152848f11ca5190e17317c35c870d561c1e2b991959c2bcb305a5732669f8b39663384fca18be1aa47a8e07894a5998e498c389345c5b1191113c45442a24d5113c49328610e15126a49a222a4a1a7226a11a2223c5354e48c8a92a63d86b8498e568456c599471055ccaf0a523278a4220a2a6519632862cd270a189d21c3c431c8d24c2cca19520c728c59a4e848849391664fc4e4849191432349345cbf1331661014e417288858a7e78878a12b9859a5212722e2daa62520ce5987718ec38a18a326654c4733c4142124e56313f2a2a99272fc19d3307329c28c939191264781cc849392a229d6324e118488484d715917b2fd271e2425530e608e518545531ae4fd330ce298829191464849387889f8d74d4579274cc49d091335446b0b78849e24387889f90e29d672a610ebb8544445391e2498a994627e999ae2663c43c50931c17ea988b10e4e4638a349d732ad1f)))))
(br 135
(k 9 19 0x93a1a52852a3a35454cf5050a9a5849a8f513d4c42f4554d71550d73557323e2a67aa722a84c4d70c747415a679553d4869351aa3688296529e5546b88f1aa4747a92221a35435c8e8d51ea3685f06d1ea354690f5294a90ef23e3645546c894a3a9884f9ea5a84147aa3a4d434ad21ea5643d56517211725e6b90526225274882882a2e7aa8a1312caa28b91ea508509313c44d4a695347c8893a0910194b928cb50b54bc9f1531ae4c4a39260a99ae4989f2142d42145a82f9aa4889b33c14a5a85290a1cc6b96e16a19e938a99222624bc3549496e24ca516512f21454c8696a2451d0a711e31a6a9ea1622142146a96e6b8f251415c528b384d87a966939111de5844d94929e938b9222a390727c6b83b8d72b650c88a5e17711d13d47c979ae4994724ea9850c778d73645e89ea222a68f96e23a10d26d271724442e51f20e1aa1222d5451727a99e2a84984f90528e7a82148f82cc5f3d44fa4e2623b87a9726792f13d25e6b84d84c51f2e66b9112dc9d5444f4ac8af96b28e98917059a8a97815957c9f4c4a992f15b1de8b813d56d3131c869292a6262a296e05bc9d2553115b514cf04f4c721a98917085514a526c2a458853a5e31626cbb91d27c2c46794d4c44bc58a2e53cb90a18b4a8e4f850d4d0d11429a8a296251ccf0c729a51c58aa61de4651716b29cf516b14f09eaee53cb726aa984193d0e63555f0af9532ee9ea2e14907126a3bd5324caface14324cbb8112a28ee45cb71434752f35d2d)
(br 119
(k 7 15 0x25e10d35cb724e20a4f9071391492445a4579621ae908988f54b44b52f45c4646b82b4a517225a4d89696113a26cf506312d2dcd706c92d272989190d925a4e4b0a7a578398631662624f94358d1757c2dc9388e9470cc35c24c8eae265493b322e4a289393a8686b85c54514a86a5a10d35c8e8b958c23aa2a0a9788eabeb988c85ba1a54c27435c9506ba5a908a994513a9e812647a7a1262745b92a484af0a516e5656345c83)
(br 131
(k 8 15 0x2bc5c8f51462a22bc7a831a4e28ccf0d728a0d54849491f3d49306a9ea8b8b63061ae729d2ac8952c624e484f513d514cf03f0cf15cbd14ab582049b1722ce568578792745642554516713d50cd708d2bc5151945c2bc5c9d23187a9210d728a12ab191915e8b8e924c31ca294f1271a4274b922e2947b033c6ba9e27e33cf5172908a30319ae2e4e914f1ec5ec2e5195644851751c8312125a2ce53c4989f2bc2e47328a24249c504e509d0a13953525a7a85c8f504e9469389395120c9104b54524eb98f50f556c13a7a8e525a121254af0e63582224a8e91ac59cb111e6b8a8886a8a4987a86b0d706b49d3d28a1612bc49ca516735c2a4319ea4a8a28b39ae7493f20d6b01acd706b3d4a945cab)
(k 9 16 0x5156b09b09d5ac9c93d6646049695e0730732dc3307aa4e2bc96966adabe09f16e23c5b0a28c61aa14a638588e633cf51425241ea55d5f2cc4788e24d4317f2322aa5b81e47f11ea18468234235392cc8c8b72b63b88f07f16e08512a7a94a4d8b10b71223b92d18c471631423944d84a88d2bc2045b89b56c2347a91e19abe24cd70b72322c44fc9685b15e35846886926338464b113d59c9091e2323995623a18e2cc5f5434c450c969ea1ca4b5190930811e22744784e9caa18404156b18b713a869ae0c6a186b9ca23296ace2ce2bcb3254514548b70b2a8a5a454a862624d849c364529aecc89b1e41a5364d72bc5149d0d7079664a2a721ae2ac528639362e4e504c4b735c8c8b34b53d0b71661ea16e4d85293f04d8f27ab32a187aa4e23a27a554f539414d2dd5b4b42dc5995e12a354604354f52225288113d262464bd0e514109e5795617a2945592d1524649335d2120c0f60774745cae60ea2f4d74bc23859a2e15e1ae2f450c8ca2e354338c724c8305b1412222e6a695317a45cd7052852a1a5e8a9a9a27a8b90633622ea984190543424c2d69f9aab989f93a5796e1525444152708e9e28c82ce41a1a5cc23448883354af041ab62ca8c92f2e4336234c708345c484b92a67a99e2c647453c9e9492a61b22e65048295227a9095e0d75a49d5ec2dc4144957b172b485b93d3c44f5214fc59c828af16354c4ea4e179111594acae614a2e45787a8af445690af5042427aa0a2d24ea6a29e40435c565172dd2d1670d731c3d58f2ae5049f8968b3a7e50416e9faae5246bad615e2e48e8f51ae8ba320be1061724356b1ae3386b90d20abb835aae1723d4244868d74645dc978d7234a71110be0fe414a754c54c53409d6b63c2a682aee27220aa999e938988bb9ae27aa991d095153484a52dd512ad1f))))))
(br 149
(br 85
(br 119
(k 9 17 0x648424a70952426c9ae0d7254908bf3b44184ec6b9191cc20d173dc21c55c4e52f1394eca88d127e3996b47c0d935c2426b9da3989eade3dc35c9d96b25ece8b795162c1ee8b8a712e21c9d85ea5e8f8861214749d89a97e5146b9d225e1594bce923e26e9d8a615f14e4bcd71173dc57c544955bc6303f85f8d9145324f70a51aa15e5ea3e8b8acaa229c4253d0ed1ee5b81ac8b9daaf82a276a3247c4248ea5e1da12e12e4fcd74f47486ca5e1394bd1f4444b4a68a69ee29a9c94505bcc92545b9590c93dc3dcbf3642d44e4d92ae3dc2950928a76a2e3989e8d723e3a47b8afa122a227a9fa5e20c530910ac9175bcd91315442123591752c4c4bf25e0fe7484e5111271aea89172c41b2a6852a8a4d49291d21229a4d49d9ae7b84e429c489ae88888a5e4ec8e8e94f46358c2964f4514f735c3dca112725e157294418c93dd1f0bd0d147c6c8c92542aea596347c6c92917e3a4830bf27a17231857a522624b8873dc4f4a58f75bcad8788508d751413ab795b0a547c768ac96a14a6ca5a27a2b2a287b91f5d44aa121ee3b43fa7239a2e0874b417a7693d0fe21d0916a1da9c88f89e92f35cd90528e63a5514440e650a0ea985d464cb9aa2938a89273c43d48fa5e2dc9092d0d10d62747b87a97223e2e42dcd15ac4c45084384a96e8f852a5e5e87b97e848b18588ed5bcad8a8a3aaf84e849cbd0b91425b8871ae7685e8970832dc6b8bf3642e4689628883dd5341ca3)
(br 123
(br 139
(k 9 16 0x13316e25a5c8b2857a665245092d0331fccf16b0b60bfac6b29492e63192d33415e6686696e3985b85788c9412f4408b50732dc1ccd958c2d6a292d3025c88c8e65e81ccbd2bc4da6616523ebd88f92d2ae8c8af16b49c14515eacac60fe5b8214af2e64b49b18c4645b88112a3999a0b94644888c895163514730af18c54992359530464730b68e64685793613648ac622c1cc93aa61b22323989b1fcbf0b921210e4f4a49092820cb9012bd4b136acae62e69882dc7315226d2d03f8d92dd390b7514192a09592b64e4a4953027ae62bc5297e9382ce9399e4644c46796e2b216e988a52bc6c8398af16749c54992998678529720b513c178d514a5794905295e5f8a494d2722dd1f0a507f2e4a112717e15e5b9b213a2a4428af12229439992b190604196e16c2b8974cca982f5190b92a409f12d19334334b708d152848b694ab18528810ae27c3f8b90a52f4244bf0cd2344245c8cd12a2956d1cc2d62dcbd040922b985ca5a2941fc4f88533416365c33ab218d490910fe5fa4e0428fe67899a5a12e1fccd26cb3)
(br 157
(k 6 12 0x3242e68f97e23e9385385797e909524a4b393925a15a5285451d28a4e492ae6146318a2aa616754cb9a4e838518a111f2a69397b11f23a51551424544849270f147d63)
(br 181
(k 9 20 0x8e8c613625a31a4e17354447464a4223a9a8e60af1ac17e5451d24e518a499a24e578d626d8b1452ae28ce909a9460b928c8528a2f4d70d719e2dd2d13f26a8f85c8b1a9215135c5f95e0e958cbd0d74b4630a28e61ae4743345c92f1452dc731ac4b4a887318c9386ba3e23e35ca70b726d7305e97235c2f45c9272ae488514d7214244a4842a5a6689694926a1fc4d56347cb31650668bd0953245ba3a5f41925658b5d55104897a2ca6b8b35145954908515e33410a12aa88e219235c4d9128e864902968b28b2a8a948594d719a2bc5249b16647d4111f4d5334642dc1225e8908bd55c4dc2654125a2dc939b2524b30abaca5183a95e2c60bf364a328a12a514b30810e23989e9454a4d709501cd3d2cca51aa5942a66b87f28c1cc33ac68f84a45296628ca142449c515210b347c1cd4f05992d4646c8488850fe2346b059a9a4cd1f3343a45cc648b9848a32668e612217e254af28c16e3585b936325330911b225a2dc0fe529b2524cd2cd1d40419c388b28938d714e5e90a0994dca88733645091f0c095114549cbd14524ec792d05490a1fc5b84f8e2ab89b95728a5445652d36450496a3e598ac8ab93f25a19d191520e64b49b0671aa2f45f83988d35c67aa206b28a26c5f8e65b8aca4eb989a8b706ba9a9385a9360bd5049397212d504cd05e8cd16ea882dcbd5142dc9b9b28e828266b1e15155c9f1b233d634cc1b2204a707135c2dc8b1352fc1fc5b85b8ca2642663f8e25982dc730891fc1b22b9ae29c630a708535c4c8b725d530b70bf244282429722942fc9686ca3e214d728d0d)
(k 9 16 0x849b2252868544bd15133458c40a324d414a9a97332447c29d73151464b71cc2122e6868b1a3e524cd0849026b85b97a2528c9660b935c8f85c8d743435d0914a51823a9ab0249c49d211271d20c66b8a10a5a3a8f94a16d1ae166938c654423e538a112719a59827aa8a3e49c83295090594a542428252ada2dc9aa5223a14e354324831661425b94a25a5f88f9271aa4889388d1522a25b907096aa28f9292da66a022c628a5fafa538af07f25c4246b91a20d51152c782a4ed19211a106388a92945707f0e23545086c8c60cd15e1ab0229694a6a19a2e419ac08204cd13a424a51145457d0d92bcb705e8631fc16e3194620e4e48b49c2a49a89a8c697a1aa98604b32ca5644a55314f24e418418418cd1592157d057906a0841a5a106b98cb94f2525989494608318c13cc08b72bc94aa68682bc51a1a24420c48aa626d011531255ccab84da1a97821a4d492a6625c4595e2ce4cc9aa5a1ac25a4a4692cc97a320964d41331358f49c49c9b41ccf))))
(br 131
(k 9 17 0xe921c2858b1512526b8cf57c8f83d4849a24a59308f8cf3c4545091372ce969274ec23e8b8579524d4a885794533ccb88629c8f85f066a4e0be578e922d6b0a9202438768e92ce43419ccf57c2a21c4a2a6a23e65c8d0e90d547d3b0b145c484235012b61722d45f9daaf8a71cc2021ae334b110120d5f23e33c5307499e1061ac908bf276a88b12de0d717e399da29c6311f08482fa76688371066783d4969093b4688cf15149d5f13b29457c16f5455f3b46790118ca35cc17e3f85799e29c11c26c4314e5f8cd43415e6784aa425091f11f19e23e57a9615e749061d24345b12e08f94a345270c62c424e8f93b2fc748d722c18c578571a22984d85087134414247d815bc9489392923e52c830a129c3f90e30e28a5bca8a7214e47ca2aae0c3ab65bc3d47f5445385795126d211211921ae66a12398438508fe14235c5726a20293821c8497355c2ea438810fe2ce62cb994a93a3e24e1ae24e5f88756d5f0af23ab78938344632bcc092927667946a985cd271270af5641a29389b10c33ace0be51893831826cf50b119a3faa235c5f4af59c1622bd671671fc6ba6a18b24e2bc5505f2b4a318b1362bc6b92ea988892102f45a8d62854d066a9a28565095435270a11215657b02ea5a92a2c52714a3a45d4a892d21a669814d42424d89094224e3446b0b393d2924a4908d64b4cd0218be2a23347315e10693a3e7a86689ea4e6b82853521a17a74a8ab584f4c09452527a85d47299a5155945d33)
(br 143
(br 169
(k 8 14 0x15105aaa2788a896e52c2d24583f9413347896917cb1ad621c2d4b18b2aa252a4e2ea2d67a93d13d2952114d0968e66b86ba6659c4cc6b92e26a5384d5332dc5a466c4187f4d44454b29a93a1a0ba94a4e84315122c3f9695ad2717529a908968b75bc4d4538c8a4eb18968baa4ea585d52709699a5ba6680810e969332a420cb745c1731aea8ad62522ea5944aaa25b8484d512d3d44a95227a1632dcabaa22a4a504194a175172b599a2549088749c1aea88989412dc54b022625248e81fcb74f422d2d34509)
(br 153
(k 8 15 0x4b456431667a32ba87aaa253445c2b25d5170d75951924e534a889e874a9a544335592dc25d351342045b87f11a5444452726a6881cd7b2949f8cb82e46711929da722e2dc6682f82c47311922eac9722329884b55929a544cd13d29a8eb3e06b1cc2dc8096e398ac8be3d44baa22a422e2dc7313117c7aa32c588c84b91711912e35b2e1171ad5714eb185c8488b920c2c47f14d151434cd09116a2dc5d4b91693166689d1ad2707312716e418404b71ac11a3985b9068b95e0cd0cd544869170a899a8c8b71cc2a410a4e8435512441cc9f91a668399d222416ea8838a22234549352542a288a7a3589735c15c434b715e20224e868d621a4b8a88b715929a29a86a4e1595449717c3345c8af12e2a45b9ae13123a5b8d74b423a504b705baa2939490b735d1928d6b)
(k 9 17 0x2d29a8b706c8b53c45baa20d90fea889e96e8491908cad62dd3f09e96e35c19a534aba328b9354b427e46825d9f30e11a6baa221a2fc6baae29a4252f14e14e8c84b96714e4653b06ba328b83345f10e04d45c4342d46690962d6b1093446b09d2fc4fca72dd73064a2e22e47466866a4e268235634fc4c49e9412943a4678874a42e46049c9091090fe52a2e4a458d3f2dc14e2ae5b9171cc2a5270a70b917c5f8b722c2545f85f8951cc671172bc25266856466a4e2dc1b4a71ac19c5b8a74f40fc5b97e12a5351713f12d45ce958d6b20c3349d8b19294bc530cf8ae119212c582f8af212cbaae04d46b4e49e94115c5f8679062dd270b725c2e65b87308710925c4d425ca568c13d224a594d10eb996e2f82bd572fc2944256b35d2f173040486aa293ad62725452f049d6b5cd0963c61c2326b96715125c84ae60ae21d274ec0fc29ac799e294294830fe2521514b56b2321515ad092dc33c9710912e9d843488b1e2325b9ae21c2dc0be5b88d0fe9c88488e3c44383c5512964ba5eb19462761755649a93b49c234a72ae25c0b52724859f59c5049e8a8a72938972ae0ae25d0d5ac4252f10d2dc2322f93b29655d1711705baa25344bd575ac52d8116f4ec45ca535c2a4464a72443f8ae232338975ac29d3b54459c15c338bd90d1ac5047f5ac5ed3b49c2e48091948454425ca90fe02bad6ac9512821fd2719e84849c6b8735ad2d12d0850fe9396e29a1529695b45c24ea68ac90945d4b6cc0be2ea4f46725e6b89688ca5e538a592e31e29ccf10910952c8c8b7a5a5b825aac92929a1fd4b2120a52dd391195251709e9e24253b09a9e23645a85a8f133c3f8a6a1a2dd2758cb3)))
(br 153
(k 9 17 0x2962bc7485792a152224214d913a28a399ae039a5a12d1cc8521a4e87f043575214d915e6686c89514a2e426241835a3a334af020cbd1ac1acb919a09520cf50cd17ca90399b2274549ae22228a588a10f502f87f4447a99a35c17d451424e8588b91ae3384444688086493a4299a0e65a8669314e42d4832bc2626682f8cf18c6b8c90812dc338833949b5ec0cd67c58aea4b47a92e12e398e913a2c46325a6689688e13c4f8214cd12a2c42795e1a23386887a84ea22668fe4d81624f82dccd16239ae61365786735c26243427cb33349c89117219a19a7a8468669eaba8c926c1ea13d274cd23aba8b9ac608eab8e62c62c6262534a0aeab99ae16e10d2dc851529685b82748518c26c21912578d60954c42551d0c926c2f44a9ea2b2b185c9d241abe0b911d2bc6b1ea17c324688a58d64d9310950f5172969662622f4e904a46b52cd70a297a17a7a8af17535cb10245490ea4c4275415d48e87aa8a0ea9699a8c858ca696252c364b39392bc162b386b39432426c868a10809069892a0af106294950953445f0b114a5984d9ae16e2c45e8d6ba85093113617a3584a9661722bc2f46b2c55903d4a91222bc950e52c46c84a93a9e8988d71660aa0fe4eaea2822eaa684ea7a4e4869451ac1027a835a2235ce508511a35caf33527)
(k 9 17 0x1da26235d6f1011da3587f28a55c35c3b49b1572dc3fa120428d69e8359da464a982d4ed26d2d08d16e1b213a564b7162b78468b73b48087692920265c2e5451fc1a280876a124b49b09b08719a2dd450ed4b55b58c4e44e46b9362024a44bc4a5670954c44c4b133c7484a8ed35c3f84445b4245651a4cf16f14b3b4f50b51652e4648cd13a4284295e06bb125b4afade2bc2d4678b7594d91450d94249ca5224e334a2a0235ac60e610c20298821448a622bc2550d33c33c8699a35c7493619a2b87f54c630d90d92a65147327a24ec9884ab625ab997e1da16e0fe948cb9daa58b292a40452c952ce2ce439492627687f13a4042a452d2716e6cab60ce08e2bcb704709895e5b89b2542842025b92aac99e2023b42dcd92fc4e4e912709116a768bf81ad8b65c5f9b22322545788d06712a5b89b1d26781391674f4cf564a4867a969395b405730bf19e0af33cb70cf15c3647f12721c74aa641816a27d6f4b4ab85aa9619a848a292d4e469ccba4e01fd6b0cd122ac91114a9387356c08b3355b21249cb736449c33c19a3a89514a8494b644122678939169c822cd94b41ac3f8e60b71cc529272224b49d1629e86b92d12a12aab86ca7a16ea283f94532e255090bd0d61366789e8fe9c8e90bd2c44b43f852a125f9da1b23344893b066a822b29c91d09d4f5270a51273348b0b5a4e2945b963515011630cd28a2fd0911d212334a49451ea55d4b16a212335394a4b3))))))
(br 139
(br 103
(k 8 13 0x2f8774b48794526c2583c90616b58c8b1e226c8e9520f72965b9720f72dc3549b4244b4f5624564af08b2729d85c8b1ace4f4b90b955d4505f0fe13eb199a2625249b08b1368e84d90f3d49da8613e43d2d3d54b27213a878849aa1ea4445792a15352443cf525aa29362760fe4a84c96a1026a9520be4187a86a8f51745148493b3b4434812356d0af0b914d2bd31099ab28e85789f33413a9689499a7a858a8a332266ba84195e51412cb59ee21e45b161374b47a87aa1e25a3d54526c2de96a768c8b195b16718ca98b395317d32eadb5e1491024257d18b18f12d645672dc65d4106ca9a888b1899b1eaca961674cc59ccbab616e9ea1e2124b56b0d508b3dc4f8b5b2e12a9e93315326c65d5b5cd27)
(k 9 21 0x2664f4808689b20af2fcf70f72e4204204d113324e4e4a292d081274cd0910cd364f70812e43344f4b92028896219a252aa8398d128a428668a29066c93b04dada3456f0f519a3f8999ae1ee5f8b92944246b8a512d2c46c9da12a4cc809aa0669169c86ba661ae2da6689d0953c43c5450d51da8488485797a14a669ee4685c9450734747a83985f29447d3b0768632444e84c92e8489c9ae1ee4585f84e92217c7a8b90b928a2745f9ae1da0e652a123fa862ea4f44f48693a17a294d90cd16b2f42c55914a7b8528d54052704888b2941fc4b88d1744ec810b149c14a258d723e0b69d8af2fc3b4b91aa548ae2120a28f12123f9da1da8c88d2f421458a521d24e90108ca8a2b28e94308d424529ee0b10f71d4bd49c58c3dd2709150c0e2a18e66c88084b5331e42b28c9431492e69385cd2712eb58813dc102528b18434f71454cc9da8614a93ab26c83f8f74bc5f415e7bad6204a5a5214a2e4b13440808b67b8a4a52688b11da4d84a90135412e1cc232444733d49694d12a514630791dc488939029993a21a2747507508111a4449d1acb787b8fe25a5645145d0fe2725291112d222ad96221a4e49d8879ea5349b812c9d276a2a020853dc3d49d1621fc40a52122254429592221cc29a8894514a3f881364cd27c0f51cca288b157434cd1aa0a98c210a335454b43f88492928412e5c91d24e4b426452895424bd3dc17e6b8399392666680e63f94b55cb4a124b51f0d71420611724587f4243540e2459ae549da09b12e4dccd0f52a43d52917225aa29620e62664f83989f5148f81cc4d9451ae355331164f48fa5a19a4cc968d723e86847ccd0cd1335152d3dc3dc35c990fe8493a07f0f222ca508b12e14a5d49d33449c26649c9d2524342754511666852a3a42893a4a19a1024e9533d428a52c4e9751fc1ac5147321416f5153921a1cc2fc9d22c1612746b05b27c458a1204d7364b7))
(br 123
(k 8 17 0x4d4a1a1a4049091d23209d464868b911a2a22944695528a9499a07311aa886ba8616a8c97a23e19a968b917a03c93252861ca54a42855512a848a289499a28a49c9d4042145c8295294248e89b09697e9389699a25a6c8a28a8a4eb9a1a13221a948bd17214f2528691d24e668968d91553341425297a49c4aa12a988684a4cd47c0f212e3f94b424bd14b0cd8e62daae13223e3654d17ab9a5e5b8b985c85c8ee29e49caf03353755c26d734bc2e4bd14f2b2968b58bd2e626c5acaf14d4b59b0831e25e95714b2bc52d3528a15e94b665cc53d9b0b994529e2dad6c7a320b19574bc2bc9b896d98b18c625e2bca189c95128a26d6f29ecd85c85cae626e6683c4b919a2dad686816c20ccd1275cc5ccaf0b94dd0d54c15e8ca4212212c49d2507f24a978b9ad60832dd5309f132234408ca2d620475424cf)
(br 143
(k 8 17 0x3997a21aa68992de169474a69554a4264424b90a68a71445e9aa2aa0e65a53d2822829c8aaa42948b1a020d742417aaca9e2b2535271394bc66a1ab5814f444a899a35c8ea9a0a28084ea1205135d0d0d70d743435c730e52e42550926429c3990d1213b4294d92f427a8495515152c58d0f4a553067c8b2824f45196749c2559f2ce65c4f4f149c43415cf170c0ee579aa418b1a5229e58c3b8af0ce16daf16724e2ce49c2c4b9212788b3927354354b712716e2e50d05390f58d2963c08ca9e30a93ad643c83296d381dd4b4bc14e99b360a316e2d84f15e29c17c938af12753c8b14f0a926a53db316e2e24bd631572bc7754ccf09a93d2ce7892912929d3b)
(k 9 14 0x808ee19a3584dc6b3644a425266a922644692129c3445e86aa5a17a488f50670d64b44e97225258c4052d3342c6ab85ca4e9d827486929334434bd1ea1da32e9997225818d2726d5f0b12ce4dc358670d125c2f42de318e60ee4d8fe12946416a3342b09e12c6327619a4694e978398d714513a4f455d2962c364bd06b2b64d94d09b09eae65bc6b04b1732ae6b94e172ad9320f51354c55114f4cc35c53cb93160b962d630d94344b13335458d2908b096aa93d08b49ca704094e6b8458d925219c9b0868a712c29d291cc2c45552927a274868fed98294d91814a46a86c97a3d472886a5a0a69368892d1ea4e8c6af8bf98714535c61d4f24e15f3346b9451b21b293a662661363b88b05e4d88b13a1dc990f557c11c22c318ee6b8735bc264949210790b10f2458773644a44c9020793646692120ca70690a24cc3642b0c6534364bd05d29e1cc939061721164f4d719a3d439abe3faa65b813222d2763cb181b95712722c3babe25e1522f65b92f58c58d371631632e466abe25a3d421aac94563c57d4d26a938960a73d424e48abe1292748692f334544468b742463099943096c595f66c22c9389a87724422c22c5f14d49c5a845a727a85a9270e9434b907724e66aa60868f22042f12f2a63b85ba8a2be2a62745b9391dcf504a94521a428729311e437040aa62dcafa4e16e28a3d4810b705b8c6af92f12754c850ea1622047f0f528a4bc5b8204f554c7711c1dc49d531ca9b93605cabe2649b89b8549725146b29c4244713713708e4f8a307914e45a4e0f2338605530cd4dc774eccf)))))
(br 123
(br 130
(k 8 12 0x22e1ec498a895e1228b8ac93e938930a5a1a52cb5a1a48873474bd0a89223640f6978af93e5e828a68a968b94a13e13ea289322e4d8394a287128a49d6b25e53d51244244732ac0f2344204d923e5293123a5b85788bae62a2a484c49b1221ca8ca9e15615e4d8b18913652709b22e49d450b72b227a46493474cf14b14f2ac5ac97a8a0815154b45c948cf058a325584ea1aa482749f11a2943883d952578a189b0cf4dc938428a89552924d491434d908692610d58c568a7aa6558b747ccd)
(br 128
(k 7 14 0x435273449f12745c5585148693549c5b8ab3645144a44d92f4742945246c8a92a2b583651d57cab0ab54c25a07329cabae68e8a293a25a9496e1b25252705116b16e55875153156498292938974bc5593e29258468a5286854cab47c2d427c564850ea25a862ac4f87f0ab16c4d94a13e5144d8ba2ce2ac55d5f09f4647b057abe28aa191a0ee588a28ac85b12ea192610a55cb985592647cb745ccd)
(k 9 17 0x5cc988d109e9272f449d312942f4b98ef23e8e82f45b89f5ac28a8e956286a597224e56c2e4ef2bc4c44f54316e49c15aa492d33c9b0688af9225053d093a962924d9de2b2ad89ea860b68f82fa3dab65144b99b05696e1264d8baa4e55a6266824eaf8a29720812e49a9ae26c9f12610a2d64892f091474498a2972428a913a244498a29024d4d72ac2e4a29a217a10a5c8a2ac68b8145264bd1ca5c96e28a4d44d4b092f1514748b8b0a8a4f88b8428499591a458a921ae2be72aae0970fe49a3a12623d2d1494d48f95615626a10a5592617296896a8a47cb73342d69b94f17309524a578b5a5a4d8668ad07913a096479caad84dce50989ca4d9451452c2668505451e2489710cd1222bd1d172a584b4cd292514938b912d474ab33d19053c2d642a325592f35c4991707509f10a1734e52703b90a1e45aa3a52857c771454645292223a5784a86c89127c968a50a9aa24649335c2ac1fd5f15315f4bc7b0d912e5ba9e5e8498b193145c20cb71731721cc16c3d94a2bc0f6ada6224e16c23d432624d8b5a6e4f9a210613622e22e578f61365b94a2c24e44a4b70771b2288214512869783587b09116c4ba2e10a4c4baa5a4f85b8b594b27c2821c5950ee978a591f54c930e90a7a3a429312822a214a488e22a210a489411d409624c915c4b08b094f14f12655c9691f54c8304088f8e24b8a50a515cd704090a4f84d49107f2a452a725599a15e0f62c64d92727c5ec9ba3a15e3349895b4e417249c9a93e1263651d0cd4e4ab33d0d)))
(br 119
(k 8 14 0x9d8b594b2b28c86384f8b8a5a12213e5899a8c85ca4212e12e8c92697853ccd242564a284b5194744b94b2dc31c5b937058cb75ac25d3b4651f06b96e0d92ea6b86c84daea55d1d14b49c53d2d09358d2f43426c57c214508529b24d96e60c3648fa9625a2a6528969721b22a66693624c938f614e2743d46caa229a9696327c1221ed512c629e31e69d632722fe9698e18e4b8ad97349c49c9f1a72a24b49c9ae9da1e0d912c14b3b44b15c4c48e8911ed755d49f17512c364a5a4e12257878ac6b584349114a2bc6b95b24c0d620c3989d2966b96e28a1b21e48f1452c423c579263c53b0528d715e769aa0d510f274b71624d83f8b113a5c89d89b04f9b29684f84b926ba8af0fe07b13eb884fa624e84989d23427a6c8ad07b2744d89d92652825d630551fc5d44f8f20a29eaba9362ea4884f86b27427c4e8f64e4b133517)
(br 139
(k 9 19 0x2aa56c5544d92d27aac85cc8285593726d4d0ac99aa0833495554096b184998e879371564d93d09b1cd5b4c42aca588317519ac0866a5a2f545039855ac62e64dc9b334364bd4742c443c9d2e447c665312c635458d6109b5544c427a9890d2ad5b03597a12620cd925aa28ba94513d47d4b35c1cc9e89f21a1562aa2acd72ee1ec2729e90d52c5dca28549eaadb320f621a55856c6b0b39ea55aee1b22626ac5e9564446054b0339527a9aeba828a8683993e5b9774b426e6146b2aa25a3d898ae6b187a87a93a0b74044055b080956b987a9da2757510d0a2a627aac60c74041fcd70e958c5886b8f216e4e87b284222137334b11da3986a96a4352d26d5f09f0b72ea2449e94513a27ccd04b2f42640ae4693e7a8aa9721390d72151d1ea2d45dc5a95914a0d76054519a3d57514114d4a43350d27a4ea960f2434a48988a48b98b6498975d45d45a8e928a0cf4c4769221266b9422c605b27c24cc75d4f510d1ea43c6b93a4d88784e97535c2ea2dad626c5dc59cd709eaeea589b21e4989bac6ada864ec50c2924c563534262b1834491534a4a1a20a2d26654d2745845acac97d2ae585434741b227457cb9a422ad9919a4e53d04f9eaa28524ad99e2927a827d4927458c5f45a93a5149c86babe28a58a62296a183344f93a35d0d13d0d72844d8ab22219a5154909918e354244ab3d5015d5270d11aa2742748d1b211a768ad82947b20c5cc5b1364ec5848694927aa5a4e5789e88e84ea7a1495a5051693d4cd13d66421a66905604434b511d3c42bd210565491053d49d9672c2b1a8a28a48423a35d452422025148e96a638b11272763d44f51d28a6784ed453444143d4ab17d16313e8293a19e6389da3a1569e90d04293a4ed45335750a4a5e5ac58c8e8d75d42b6b7866a92b8866a6e57c5648e8f515a35d4b19106baea56a7a19a4a49e89d162a2898963276475574b519)
(br 143
(k 9 17 0x2e429e8ea9658c31ca996f11d202d385b14e127294538d397287852d7b24eb3a762ee14b31c52d53474988b386388794a2f42bc4b9aabda761a209658cc70d52f4f512f17a079464a8a766b8a592f0bd93a9d89d98e0b68699a4985c843cb920a35c534cd0d60d649aee4bc28c978cd0cd1ae8085e8994640d69ba0a20a2e4975ac0498a8a1ab5a3a504c192f35cac87285e94a2826ba4e127414978d72a66685ca9ea585e84a96b47497804b28c85142234bd13a5c8f65b8879270b90e549c4155329e24c43c8ca762d88786a92711931c244f12aea590d26e25849a22434a997320a4dc53449a1e16ec792f0f11724dc86ad624e9d8b652d5b1051052a65790d0af24e8c90f17221a2e49b8950c724e488a78af24e2dd4b4747b33c24eb18ad0339528e8ba82453158ccd0cd14e49c9b94f1aaa8820ab1a4e1352449c9413342dca992f151294b581228294b5445b9a28e8ba96b2a652c5052f35d0d08d0fe16a3384a8672dc2dc4d54f17b2e68e85b8cd27635d3d0b91373348d1ea0e653cb18fea882e6868b529ea88588ce938488b99373349d4442a26b84aa6a96806b54419d2713a6892207111a2dd511522a24348ea4e668d71350baa824d49ca4e0fea892d3d50100ce544912f45c85888513a6b84b89509d2144187f3356b04890d5ac5acb919e31c19ab586689d29e5b9aeba8ba8931e21266692d132274d117113b4048f464ab)
(k 9 18 0x5144e90d2f631c6b0fe6baee1452dc1622e47484991135c828a68e9334b75dc2dc499271ea978961511512e47a92712ccf05baa239449c9499e4b55305caa213121a9387f23224e2e46683359f1ccb712717267abe2aa1cc4656314a20a435274bc49c978b392725e5285452f1ca5c8978979ca668b19260f158c4e89799a3942e497aa24dcb7139093ae69e84f472ab2b3898a924dc4755133d7b05855b49c3b97f093ab6c593729e26e19a2a8d92dd531ec22250d5f09393e09d49c6b9454bd990d709d1262f45844e9b2cc8b90d9334b707a92704b1351ea9393a475990b12e449ccd33c56c9799e36433d311272f49112625e5b849c9f11129497aee29a4d55905b94a24d4f0bd47433c5e9720ce54c3b89725e7a810a6c8bd2dc979aea88978888cd24e524cf14a13a7a8b90f50cf1ecc7063a2233cb70cf2f45dc978b729e4985145ba5e57cd73954b0a798e2e62c69384656328ab385a89d06728ab187724c345510c70c71ecbb8d74b52f0989ca102968851532840e54c4a28bba5a4a46520a18e9792619a10224d2d0e512a889d2332332829b20cd17f57d2d0a7abe3943354d2a6888a10a513941456d533647b2dc0ea16e1ea979b21fc589a224c4bc4b55f15f0b51ec488ee6693e2e654c18c2751125a102a989e9da1195dc4e5275653718f59c498b38ada7a4344c55f145464445371dc0d92928295f15b3d563105274444e50e5464605452722be96849a8663810a6ca6e1268892d0bfa5a10a6c88e1ca0f6428ee50cb733c9b0b113a24c6784f8631511eca70318762eea788c93136e25aa78a7afe3d98e25a46413eafaeead8514f519a27c9708c9611355245ed3d1ec26ab088294d56c9f49c232bb89ab4e25aa79391451aaa892f35d3b)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, true), (129, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, true), (129, false), (133, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.result
