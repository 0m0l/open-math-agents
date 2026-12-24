import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 6 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000300008c000000000000000000000000001, 0x8e0010000000000000000000000000000) :=
(br 137
(k 9 22 0x12529e12e4c53d09158c061204770870a63b4630870c61dc7f2b4a3015ca19da49496946418254488a114c53c8326211e2e4ad0ee14a448eb27c1cc4f4a79061d63b8ad2dc594a695928249451519276136948b38aba8230a62d0113e15a4d9552c61411d480b520c127c50501225672de96923276286514649554949889485e99214280a7aa985a5412765342b4146294398934b5010ad4f55347c202a0a4e63829a5ca6228694850d512b456456a5a2864a431c4994b4b4c90949469d826cc702b9921022be648ee15a4d8438c9244a308b2dc0888a6af896aeabf8299924f89489893e27a64906a98649535ec54c62cb3a9a45496882a7ab18a692d4042d29286a8c74b419248d4323e565530d52a647cafa622a6a88928d553c2dc8293125a9483544ea5a25298a9617a3245b88b4ed713442dc6a85b8c117a23c4b4aa83aa9a5c840a52514304ed27c3542a6968aaa824a49d94527d8d07516e1822a65e85e9112e49494527c5ecbf20c17a19a4493e2fc4d86a94614527ca95c422c4a49f18228a4985098e12a1f424ca108b20cb70832ea4d8bf0750bf5549288f18e354a30d50ed514a90a917a528af83548124a1e45294626cb93242342a46389d96e6486384f9821425b8754a46a8a68d51a233c658c92945acaf97e80a420c14b4988324ad22c294d10c926c26c6499a08b4c41ad2d1454a4bd0c90a52e4cf0769015145c89d1012944a4ad2fc2fc4a4968a297e5692615514d2b46b2a613d29a9492d15b2aa938a09534c49b0a08ab9922624094d2b41acbd15b2fc2b4a522c2a45f926126a193b31c2aa27c2f5290a94b456aae05694259d451554a54309495555c98863a82938a69550c3b265ed4518e17a39a7665a2e1450814a4bd0828bd4f49192724a18ea18be8949029d95a2e4e5)
(br 143
(br 81
(k 8 18 0x17254c20c548a8a864b41cc23c21d3d07514ea7832906a98ba95308f294b913c0814c4a389e6a9292f43540a6282adaa64b44b4d52ce5e8ee0bd35453c4b4831764f4568d516e32466aa64a8554830b94f44485e8d50bb192408648d51535d4a91532ac2944097220a9489e1aa14f54cbd1922325c8ee9082a48312214c4392d14f1f43baa61acbd19a3242a6324bd4845f91625259c1dc6497213b0a651d7524a534c58b88b8a765247724e4a41dd2d2866a8829162922442445295a4045c8c954cd108f252404e513b098ab62929d953286b48a393b5d40b39aa2f4ba9115249ea624ec9494358c5342654918b51ca18734b40da1dd532f65252716324e4f45f9430bd17e96858d3d15a2255308f4842b4b399624e4846b3b4c7)
(k 9 18 0x17a398c703981ac5688614c8707325c5f98e17e4fcbb15929ceb14f0a718e3447332c1cc5da2e18e03b4cb4eca1a9205598ec589e84897a65a7e22c18e4fc9e95650c478a7116688c5a2e39ac612a0c717cbb02ac4498e2f8748972dc1565d8e620a3f85690e2985d8524524bd2ec7306608cad94e0a71cd430bd23c52412e23c398a62ecab10c0ea344ab304468cf1922a41568288d222324bb048956324bd05ea0a3b4679111a23346494e1122a46687d12a5b83b4912b45322d531631da0eb2fc658b72c6354474b29412aabda7e192334538bb54c4fc4fc8b145052a8a9f9473a42ac282a28a2ad27485592a53c2ac8754c17e9f93d29e7597a10f4f44b4a2976554112a98952aa9f9270ab2a65d460c64aaa29aa291124a2a6b5a9e1125c4a7a8e9087493d05499617e5e8b702d65eaa2439769fa860bb0b93a45fac62b6b58a092d2aaa994345c2dce520c2945e85e85f8a7524eb0a2a7e658535452aa152a49160bd27e2fc65a8a1766a92a2c617e2ec65a7e63822cbf34433c5d85d8a2906106399752f4638d154c72a462622aa5145154d090a9ac582dc398d614c2dc5f14e82a7e1aa9688293129a51c21d450cb18ea0843a5a3ad5b05589e94e13d43ca915a344c1055a0a2dccd0a73242422f8a4a0a21c3b9760ee10e2598e2022447354c2824fd9329e2a6a6a520d55245142fc914fc9682a698a0a262a692d34441468a7a29a0ee988bf27e27e658658ed4f4c705d98e514e514b20a94ac62a618e4153f0639694fcd11ca16f21c2ed772a6908638bb17e8b819a54854a0a20a68a7e27e72a9ea184fca90bf31c688e948c93))
(br 101
(k 8 15 0x9e84da429e95b1214644f54f14524280a7e2d2484ab93d4b4192565011024452924a2ce9e9012329f89f9674c44fd2917f27e40431d4949c4f47692746c0da244a2a7e20a72893a92a785e84f4bd2fe9f859d3f31c8d88c93153c7308c92d4fc9485ea4e27c8d8809a23948358c4c439453d710a78e55f4ab0ab56c495670e52744a4988ed2e2484b398e9d8484c70c762c4e92949ca3074a321493a428a8ca9e9f9550a2a92ad8a7876a429892548c27e27e8ca422ae94888a624f4a789f863a5a27e9892958c262ada362324c52324c3b4479232424fc2f447490a7a5a472a8a14517a47881125274728a327c20428c9310527ca28a917a4842b4e54a45940bf5a5310c11429e821d3d4ec94a8a27a4ea2e0e94fc4fc9e92a1921da8bace22e28a25d3f122192245670912b4bd090a2e4fcb395234472a3626213d59d1d252182ac82551917e1672953d14928ced31d43)
(br 95
(k 9 16 0x20c9189322224e4944946a94548c88a921255244992926248c55498a7e6885153117513d445a324a90820d3d26212226c14e54916a284954523c2aa9193a222474ab1aa0a69da0614614624c77127344a392728c4992322c14529e49d2322c4a43b9465e89492523649c9198e12552493af611625249a2e20224cb18e92229f91648c8d848ae23ac28c28c989223ad5509195a4989b0ad23622e49ac624a28c4d8b893f4c445c933244f44448da7e2e221d2324a4190140d5b1491494c49e94f0d952c564299412524c4c58769561023649b4fc1162c68b92149c58c8a9311633a460c949310b95553d4fc1a22f56353ca39062a25c8d50ed31d2712712731d5b1271aaa788ea4a1aaa58989255c42926aa7614a24ec586a9722765acc74844f498a525188c94b13f4f445d31045a2ead95f13f53c20231ca305f2ac35a760489369f89fa760d6afa3681afe1a214a9091b22e27e24c94917236b193b02525653f276bf8bf936b189d9475d4888c61191454f4949061d68db06494494494d511912d4749298e3262e52129e2c63554b2525185d49892552c9f85144893628c4fc832e45158b14523c4953b1252746388e849a5a08b4ed253544f4ad82f5652225c5311314fc1ad3b46d0359c2f4b785c9a224a6a892a5223a1721ee6a94516f1aa4a89da36909290b925212224a64ade1d68d9a212520c244a323623c4397ab38324489362363ac8308d09b254528484872a4bb0911293acd111b1023444e9262f53f1210a514518cc993b16549459c8f3ac3ac2f5252249189314663846c9b0499062b531098ace5d9292768b81325c8c58fe2743548f28c3acc72365145645649110e3b412ca094a24a338988b8a4a6493611923621cad0c74744892617a49457cb3a362364384855f14f2f4b2a8a23246c991255c417a928ad2366a846d6745c8340d43)
(br 161
(br 65
(k 8 21 0x20615a28c5287327c4c49086892149474824a819aa1aa908e50439aa5348e9a226448d2928c48457d0322e25245cf727a649721a24fc9085c8324b927d0333440ca98a98568752e54f1a20d6329462a4b7851a525149f0ae19c488344b918b12140c6a89e856a4aa992328c948fe09f0a34950323c4843543a55328c29ea989294527d312520b940d3d25cbd0810909d6328ba88e9723a8a3875992928a992a6086a92123a4a44f42a646d4740c594ed2463a41e4a52f446c9489f8bd51424a439aa093102a2853c933541d525484c1018239a9e9083982e52525a819462324a4f727a1a22a49b32440c689211523945299a5383988109b0a53453f0d5146548bd07524a0734c492aa651415492a520e626c8127c7296e1922946a8ac91b0b90815153f25229e4f55308c9aa1aa2795214e123354a918d21046d214f44fca289eaa67485b96f1aa10e8d92959cbd13105e90e9ea2e394bb)
(k 9 18 0x12229454c57c36a9e58c21ea98914ec14729e9293d54d8b10e0fe6a97a0a51aa688769532f44946aa06242948e52e462c9d8ed252182324324d13ac6b02b4c127c9309090e4c49493b05c9d61d65685690e2f46b2460464998e0f20c92463b4bd0b940c2325e98e51827ca1304498e625204ca7a54823a54a7a8d856887a7a3343aa5a202948948ad13e98852a4a6388c93124a4f43992129e0612a4a30969325299204787f1d4c91292641d4d512523a4a44b91a1da439812625048d8e924a4755f22e4844952920421c5351d10304b21c1523f89f1ca2183c8a31cd5f13145c28c99294b908e9022421724847927c4fc5c44752155c4fd8309293d55cc1899252b3890a8219cc713f13f1e451855d1d31c4a5672a6688e52dc0fe0a521c8116e90824a64a422a4328749724a49f07f27e23ab38a993e4a82a521524484b393d1aa8b8254528d548459ca32b216e284475674f44f52924a638e52ec9b035afe06492a295210989aa548e522e25a2b42624f47510e234410da11aa48a697116e295250d54a4c709e91931c9926c5f09694520a4a44753d04090e1cc489a2608908d51a22dc6695239415c355672520b94f49492d0d127a988aaa4616e92aa65182d873252182a293e0b49aa2523986aa4254c8d839a8a20a409821211cccd4fc2a65c98b2361321da4b4bd18246c7328a8184a4c90c92e4484d50c90c92e4d112917246c5189d09f4fc54c8112a394b726c12112a3998227e54c4f8ad0989024a4a32f451460a060c11ccd103597a4a44f93f206484b93ac35428e8d8c293d25a53d5314959cbd04f98b18c8d929092a9e4f55309f29ea28af85b8af94a398a3292b3a4224611b21c2b8c614a4d8528d511221c254c10b1a7a464bd0a52324f8e69f8e52eca7))
(br 167
(k 9 15 0x1263ad210e6242918909d221cc11411054c50309884855340c294e922cbd09898b40c4843189093e34481aa60f754c83129206498bf9254ec729192428183190351c4a493ac61224197a5589090315310e3a4818e52acb91210a525214a6490534413e52875364364ab0d12062a4d506897224aa48e52b413154ced25249424249d532526c8a989193140c752f4a305189392956c29845a4614648c630a31cc4a47b1065e8ab1726783b87294922c4f8aa91924e4f53f0eb59c2e228e4a5210bb242a4946146728555014fda312625227a10698a7e27a8e9270a91a2a488c9cab185c44f4a6a7e9089fa221ca8a90f1014a45d4534e92924952754c4844f49893f2e43249295a8193622218357c5e4b38a29d240c74b0a2a4b94743b4baaa62423a5191114553d0b911d2aa454d513d54d3b13f1ca27e306ab9211ca9e9114a428a8ca461552cabf9751452c64fd151714a445553074a8a9185553f0ab40d114c44ec4192928a05d8c94ed69149515530d12a69182e45a4a4ab69d94540c564e5494a7)
(k 9 18 0x40c46567096aa68792713128c414a131c0fe989aa0c728ccf0c733452c4f89499a22e6787699112540c4c49f2c628cc72b415254d3f15334428cc70e945c7288c8afa4a19298a065c827c548d11ca5c8a398e28e45c9f9265593b3543553127a274464a39112e4948608d524c9f91b04c4928fe354a291b17c9351c46c9ea7e1462d8518f61214f498976c584fd3124d3d3164955308c5dd8313f17a344c5ac61ec46cbb146318474a488d93a2e44eca33161189340c27617a75972192a292912924c17a24c43a068d8a289da362e42e4a360c6b0bd0889824986b0b940c2fa51a760d68d9531cc54ca38d528a1114c5491314fc9484c4b923a484a28888ca27494a7a2c6172aba322a62a64a46a8b7192a5a4a24251ca29191532be988a387349494a364d844451d2d2429e8ba93f40430696a322ca4fd3113d4a492854c888c92ca9e8548d117140cb195f4c45152512151c94a364184452d0eb4fc4653b0a31475d44154914540c4b55317f4fc40c3acd1445310919a2524a38a992351448d190b3aa69ea3620a2a69ea5217a3ac21e2a65697a324a30c915a54c2f51b40c54c819062a621c81a4628a09b51d5324620c9f1113952556ca7)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000008800200c000000000000000000000000001, 0xe0090000000000000000000000000000) :=
(br 113
(br 97
(k 9 16 0xab8a39334c44649a94d58c51c5088e9333053d1252aa4e49e9332c693892877a7aa98a998350d592424f4bb963060d9750cb1ae65bc464a188155c4e45651928a58ca188c94317d58d3151c14a17a58a8612e21ca131e13d50c2429893527218224272a7a2b2a6a8eb9828e49d735656312924e1ca9a931272abaf6458192a4a665dc50d730f5116ab8929452724cc948b9a42a38a288b0b11829689990a2842c4f554c55c4593113d4cc1574c45f51d111431272625089e9ea1eaa38ac8a12321827aa6624e0be98939252ab89e93315519a2b2494e513d4854713d262aba22bd8648bda222621ec4c499af6292ab855d7b4a43248897b4555913308ca924b49894514555ca1b16c88988f123297ac62423228e965252142648908a4ac64cc9ba2214d4c464460a922529b88ea8625a9c86092d2529099acd93618a32660c97ade22225e62ac609b58c36488ada9986290d27a4854714704b9655bd3728a4cc4bd631455fd3546c0c11fd6f16f4b4bb85fdab0a51fcab89f50c5649e84f88f50d7b0608fe35e4d85255923d5304da6e51d1b0525435fc8d94709f11c872ec494a382c52928e2aeb192f11e8c8a39291574653d0acac64bd3104959758c908b19195fcc38c192155c51d3150d0b)
(br 95
(k 7 13 0x3c44445289d236529e230421a444a532412652852ab2b18444e5242464b14c44b48714524a17a445551491ac2aaa4ac629221d4309d1aa294244bd4c4b905884c8b12e44649c922a48a50832f4216a192618296a3a14a2225251b09923446c889922d64983d915242ad8a1a166681cd3108f12121c5288d2ec0e5152989492c45c9211ac484a3a362d61dead95326e4cc30519444f5)
(k 9 18 0x19a25228a9c96205f1da2945b0ee19d2f03d4c13b54315300f23b89617d5322c4f445a4e1495642c55324e16266ac648c4c52f02593d22c359630c6a1b160ee2224d8a507b2c65c81593049b64416d234c423c5299a0671ec1e49b11e4841dccd12d5b13d28a5541368e8f512f5256f2c60ce1dc908199361ec978cd56d1b06ac9994556c3448cab2444b923a2f6528cd26ab185ecb921c7b15b15b61c96963286398668514cd15a19a5aac60e65882e473286688c515721d6b054a62294888888989ea4744e4c5058a229499a2b42226688ca5e598b5040911334b90889ca9085887299a4445c8ac8b15148e9a24d81ea364871365c8ab98a458ab94325a10e9a8c3a620ee56ca4839ade55ca1a5e8593e02c49b4c44548699aad8528869212226684bd312f49f0adac627c3049b3d427d1d24c2b43c4a50a115b4bc0a556d2f0c926c774c42949784d452a5e3ba8a09b474951111b27a87a91e0ee28647a4e25a2e450d1d27c23a5253d2523c48889ea323d4870479de222244a18b28ee55d270e613d1dc4f43f15b4bc2384789e4d89891d25a3d44d93e1572aa939110d93d48e90e5883253112d4742a449cb113e26c8704d8ee2844f97209f1726a8a119925a5891b09b12a284c10c106922c4f8508962363997a7aa4204f972c38a51151b27a84fa3a0d150c5488f2324388e8c926c54ca1a4e398a911e2444a8a11313245889f06c97f50c8713623a54d2709397aa29160a562c438999534743249b24e968588ab9924e87a8778319361625493524e2aa438ee1523f898891324c1564bb)))
(br 119
(br 97
(k 7 12 0x1ea514b125228e9c8f64c42e63da7a1eaa1af6232998b18d655d5951cb7a5224a555732c61623d44ea662a61a6a384a5535ec28e88ac62c21429ca668a84448f4f49b0a11292744453d12127227a9489c9295345bca3a8a2329996221a444c552c23c50b169985b87f26c4cc950f52923589b91924a0feaa93111e588a38aca2aa189987ca8626d3d040a8e909762de2625254714757c4b425ac5a924f5570b18d6a584c4a12aea188c9312f50b)
(br 102
(k 7 12 0x3b8688d62742623e5630962aa50c8724c24c8a8f515b4c42b698aae22a869360f65dc873047b56c1ec6b2c64b55b16a2b47313107350d0b11d07f142949391fc5255b1394cd1512642c9b27c4c41b23596e21a46c9309e9ea4d84da52524970b714a4d88a932968770f63d42654912921a4997e2e6162142b99360772c426c931152fc1fc3d8c527d4909914a24d2d34c58ca592927a0961622d89491526cb1ab62b616e3589346cb3)
(k 9 17 0xa49112c46484a53722a216a39335643e48a8ad9929082c455d7b0f91cd5b2669e8a28f91ca4440f22fca3a622629ea5a13d444534b13644f4112968d10d32a458a8a9094a12d48412d26c7291556426d91094a2a58852a42988fa18a438216c885fa2a51c1f2a39332162c55907315b5dcab89b4f5312444cca38b32424f4a585991623c24a58915058aa64cc9b2420fe5293d2ec50c524a1a2a136948aca662664a54b27c27c52d2922a4f4a390e9384f458a921665e89491917b4f52722228a438938a2966434888a2916a58394a4a8a364509114844442fd1958c14a3249b12e27a23c484c92ec2224d94917a5f87c90b17e2c4b708b1361e43986b27d31060a920991dd1509e9151dc2c4d36041dc76ae610e1e43246b04da2a589421211b434c5d89f454488769822d44c49d14a8887692103993e2c49893d4544448a9666c811e25c791ca3d8d31665eab25c850d3924a24a9495526e2668c93114926c24c27cd90528b1364bb12d0d94cc949a22cc1cc4a9150f65eab20a52865d8b910e1162f4ab9732dc5989b4f44a430694aae2ae9e96322a42c58ca1a665f80fab595f524b093d16622aaa93124e10a08b2e4d9126a1a428e84ba7a3642d85bd4b20c4784b2cc2de5991621c4f87304dcb71165c81cd5b27c6b1261213b4454999472c43053d26c1e48a823c7914a4dcd908f2e44d88b13a1f22e468a7a3044c49b9331772369e84dd3126cb113d0a4a3609f26c5b9829b95f0b955c2c54711650c51d2714314946c7311b4b5212ec46c4f48d93a27a27a5897628e49826c399452ec2c49325a2624b49d56c474355194cc2a45886a8b1484889da172445152fcf5)))
(br 95
(k 9 19 0x8e8435151da3d8f526223a1724c4478f69e89aad613d26aa592f1e22968693113d55c6b10d0aba5ea493d1250b121a9892d51c4bc8693d24c9b1632a68d8314728c11292753d23619a1ca7ca8a25213d565112e405aa165ca4aa484789992911ea29254643345284b1110f914ab091b1115246493627a9184449b22a464731890a55947c84d885292949232d6a2852855d2926d474c42e425aaa9f22428893324a0b75846a9454c44854912d266266a2931464f556c2042222fa6651c2d69494718b4f47f1761dc3d83f88891a1769489984e9653c49ca661725d94a2642ecc90bb13a9e936b684a49d05b0f66985b52d1ea5d9520a294a699da2b60b365caaa7a51c65d330b33b4b704458b4cc2661ad49159514a3ad61ec5acbb18b27a09b62d45166ad82c41fd8b30c30cb352d191290b91ea768bb4d42cc30c5d91e166236618bb1fc2c48c8c91da25a9489686b474214b71314449b3153701fcbd8bb4f4868bda4a1765b54912d42d532d6216b189292d0c5119129192c4a8a9889896517b54cac91b4f55b26a04dab61dab1a92464232a49ea1191654c47aad65242ca8cab6a288894954c4445c5314f533161094aaa5956b11b58c5142ed295642b294a923169e89987b176a9a6ebf865d8306b266c58c5aae2ae9e82c43c499aca1a6768d651d6b0f55ec2662d6b29471ac8aac61221252467a8c3a3a438274871ac5984e91e30e34cab8e61e21f23c47324cbb08e91520c40cc116124c17a3c98620621d870932064ea1604c54512c27a419312e44c428a8193a39b163341cc2ca35a622cd6303989617620c22a4e8e6c583587358cf556c474769590f1182b18769a62324845951d11d3b44c5571924287c85c8b110eac8aca3a24213a7c94a172768998a2a4a2628a9928182c53d09e962ad84c4b123a998a38a52ec5644ca2a232514ed3d41022dc7314523c474f116b4349326d43)
(br 155
(k 9 19 0x9a84f4909530f556c96ada25a242259523acbb07318b2b65d93d46428a2598a0cba96242ad9533ac36455450a7a54c7308c8e6999632dc27a5d87316e69875875a7a4588c93525c08d12c6a9ea08d3d5772620f50b6172358e652c6681728cab62ec398f622c9f1d61766284f57306b14566451d6352c58c62c8b31427a52d193ac8d8bb0c527a4848d05949cb16a3933296a19864782da3065b5630233946b06527a2c46291609d464588f62de7591b30c5f07513a2dcad899aca12d1d44cc9d133224305651e454c4a8c351c34c8c8bb222948609da131444a397365c768888b94ccd30999a65d9a516928e5151913923a51c4e4ed50c24aa182796ead96211146c139565331192b2315450b7ab2b986055951caab160a15b55315518aada7a2322322046498a18a5882d23f8b927c5dcbb3b458d290bb25aada5e1a60d61fcb12b6252192ad9112ec2922d4b1252a385b8bb11d34ced48434c5b8ad829288b1614d4456b2ca51cd31432dcb10c35b4444c50891652925b44844f85f5acd32b62dc2229689eb02524c54a4cd26c4642d86c8ee13a18627cd90a291d4f4978771621b226c9f3142c41948896e668d62b244430c758a58eb4f44751b364495630d92740c31943d8cd52c4d8eb0c554d290cd04454b4a4232a5a7a61b062223644888899a3ad5b14b23a5b43055923618a4d96328a768fe18a12c27c27d2d2224d82593d1dc56ceb2ecb3)
(br 161
(k 9 16 0x1e4908274c34f4768c50871652ae3989f1590f94f49894530e61a162b23b46282fa16b583d4b756c27a459272c6598364832dc4b2c621c4f8930b322c2f82b8d7a6607aa66418be618cba16a588585ba965ac52c2e48b17c2e55b0d925c4986284e91624a4f4d91da1da8a9660b908b296618e510e4192727c5acd31ac27c9e9762b622a5b8b08b93d43d4618ce13e3f8698274408676bcb70b72a62787f0bc56c4c44849c8aca628a85ca7acb96621c1ac970b91030e634d1506189f18b2c5af4cc0f12c5151153255b1590b92c5470409623247f04c56362ca9860a0655c39a1621a34c4e4b319276830439ab22ae90860a7a35e3d48b1a65d88e21624a2664b8465571ea5b87f09ec585b97d1cc1ea5b89e90e1fc4984b8b710eada8a1252c4f112107f3d44851523aa9afe0ed65c5253310e12f08b51c65c98ac6c5852840886a8e50af65fc4e451d31216ab8a39ea28ea998628a434930ed27a598be4d85984546b0ed18a4db0e1310f513a49c6cab2c397605d93a096a5b5642cc30594f5166258731361250afa42988aca72d598613d4e4c3a4e5148b15b08aa622624f8619ea186938f213e4e82d8932cc27a3d42e55913d1ea619311e44844e893a324c4a29625d8a39311b242c4848c8d94f442d451213d48b66419a4d89898a0b12427a890a2a1165e90b30c499ca1590cd0a11ea589361255650b30c292ad9661974954b58c8f)
(k 9 18 0x514948a29316441eaa290d3344b55911917b484cb8ac8cd4c547159131335330f906b394648c1145262688949111f2aa8689423142228d87313a55c774f421a4c44c4c50c119a3d5335341827a9310ed2e46685c98aa486688c9312c43052112955c62a8a4f82ae4ea2a222909870479924c52d068a5a64432521514444b693d21a8d85c91907f0691dc64a62434c107c8a292113a27d312c49293307711116e68a7a09d30439ab27a976236172354b115f2322963d42e53d16346c8c84d54b2a6759b2b788d8a493d3649309e9193649d05c9611573028c85ca229e9313141114f4eb25e1724349ea6211e3ad3913d4d44c49e9268a88d8ab8cb8b67596311e4bc2e452cc517c4bc3053d26ced13d1211191632dd2d2960969783fa7a7a85dd3d058cb14942748da7aa2825a5e5ca9a57ca28c522a46424c52a421ac4a88ca7a27a2595904b4bd311291113144f88d0fe2c65b99a2624bc908a2ab20ed514305594f43b48a89693d2ecf510d14945424c58a7a6693624a2961b23151b13a0ee2dcc14f43d45a9252424552f07716e0ee8c88f4b412f55c3054b4644652527c11b644b12425645252f28a988a58cd434eb56cb3))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x20000000000000000000000800800200c000000000000000000000000001, 0x800e0090000000000000000000000000000) :=
(br 119
(br 93
(k 9 18 0xc11fc3d82949f18694832a6e31e7183d8f91460ca38cb117c1222249f186294649720f628e13ec3aa64ecb591e172095294c914217a17a4885a9860c60ca38c408f2528fe14a14a3d9661862f4a30d62a64e9491426184b0c92924cc7b0ea51c45428451aa215444d2d1a6408bb9472f48f12910212a2cc4e8be13a12a2447f18c3049b9291332865ac508be2746b0a128c22a61d49147292a891e588299370b62042443644d5514dc3047aa8a358528528f61ac1acc34a41a4888f5274222584344811ac226489822741ac8911314cb9068895222484898a65ac5aca48d62661d91e4f84e0299531757709b182829130be09617c2396226215a2947f18c0552c47f11a3582a2bb8fe598b997b15325abb91e0464a2922a88c12c49682f9421422947f1522664e8f605b1591ed510c60c61366087b0b6908909a64b44e82a6a8a6e26e4a53b18b4ccbd8cfa8626eaba0a26a1ed1327c37183018a9a91d5449f2aeb997b04755709d6b0c794927d3317326e9d82e6c3814cacaa23163d86ca66cf829b064f8889490a2962c889c94660c28a8fa0ac788a89f44d5313123e08eab2445375ccc18889451593648a882a72146968565bb525531112a2484a489f4ec4ed7b5dc771591461ac252182909662b24a8aa9434149f1734f4294b9a8e538484104304791da5c90512a4f93d0793245cc27d5707d235130608508d21b23e8b912a4f93d09f44cf512526a0f28e8f91da13e544545111a22a47ca0a4f441488992488a89152d24c4a29590a29a63041e55112a488a8a2616a9e97a0ca25413744573292159444a10ca4785c84089123c5a86492a285610c94f42547f30c1ac1ac3d5435aca9949045aa23044ead2122548a183faaa2aaab8b5aa253ca49531f438cab9112762ae4eca4a8644d590a2a924ec4e53727a5541ec4782f916a384587727d732c457)
(br 77
(k 7 14 0x1722a29b95315329e949732d24e51114f51c51d1518f4c44c5511392ae51d291372623045c9b2b58b9977139292439c60a7b265249f1312d65fd8f28e9985e5532d62d69894729c3e44cd2911d0811295acb114a2667c8ed6444e51116b4846483b5211f232547060a8e27c54ca716632499a0ac58998998ee26633894aee38c1c69c90e1821823e94e26607f53ca4a5229d311594f4192304a707b19c508aa93127a4848f02857330c8751d7b)
(k 9 17 0x2e46285c8c51ea5884d49d334a318221c4a42852112131e8c9352c2444c30c31ea698a394e10e3345e8b90364c91e461cbd0c93944e85548720a4a4c129c54c55451d4927ab995730c55c252a9a724c49e8c1a9e598f6129162444c509f344698a3828d290a3444a498a16221c4f9a223e27cd362c3d43583d4abad62b9820f618251c4a49e98a2d658cb148ca71470a125a918b58d26489485c88299228e9192929c4e48898abd89b84385726eb991328610eb19861aa5dcb322c3143163d85307b2521d85b1fc4183db0631620d33135222544444ed1493142aa5c9b235b16354ab83c8c790e3d83b94f08c438c11724447b5cca18a487b1b20b91ed111ea2982b8a490e7180f6888d91ea6081a488a923d41ecd92c45e8b518c2f4a985e8f641826427cd92e4a38d118a2d46b29c2325889d05097255cd5054d11292a898a1331c6a897a11e1ac4389d2d4669460fe13e09f3047f364544c515718a44426a359b29483d86b4f41ac4c4a2b1e0d927d350d94f4a717704e0ce2624a49091123c4b38cb31052325242f4a49f24a45cc9484eaa22e6768bd887242718b096a888768d58ed1c610a4e8feab986a5822c8f88f8f611658c6b23c2244c89d0a38d63b40ed1f2d4224a1029a3e5690e0458961ad1f0b989d47c6c8f65984649091e21cd32661372aa524a18d61572d635a524f850cb102ba7a544d51922f658d470b112c52863d7314a3d86087b18c2646b0b9916698365732864f8cf83651928a5548f93d17b4a41ec1d93e54d8f14a5982b8369aa0ee6489c9293142e4292aa9825ec7b08b18ca98a99a61ac8729d3b)))
(br 124
(br 143
(k 8 18 0x439469d821d530a620d0b0d610b28c8f087264358b117a1ec5288731619a2e443a16518831dc0873243b5ec1ec5195333c1aca997b2dc4ec1734d55920a485530874a44f4439212a65c89093930ebd97616b276a986b30c54ca49392860b55cc5a57715154c2d478ac64e53b29e0a999e0fe138f619e5388313d23c354675ec5b96616213aac8a8a0a29a908a6844922122b58a505e92233c52aca0574ecc316b1869ca6e0694d4728b10a54f4b90c30c3284588a91a227a5c8a54a42e42e4bd05ba523445c96b33c2f4a53c48b)
(k 9 18 0x4c44453b0beabe464b0976296a4aa217607299e3555926a2ed7b16e1e25145d17b1764ed2305d85da46af91e1aa515394f42623d88b0b103b9225ed3d11921c444919ea5d84f4859631cabd96b0c92622dc324b91aa08f294bd22c62c859a626a17b4c4478a14f4bb29c2e65d81ec5cc8b57c344b74f42ed290b1252a587a87b364b30a126228a16266a921628c9531532cc9b53c12315c8f09116c23c5327c2f97613a4857b04f9764cc2598605d91e4f96528e358524588b92462949f12120a27496a8e10551c9694e10e679160cf52c29c8b20c5442ed4716ea987a94725a2a6a8829c9f0b296e458b9af62a2a992d33c2c65ec9d3649b13b1512a65886cb062a61029d8a5b062dccf02091d2924bca9aa205f5442399e5d9660c35ec14a2dc6485c97a5385e96223c5ec9d9864582757b0b98ae25a4eca72f6459760ba2dca692325e598b28789b228e7a92d26d3d50c27c3b8524889571fc1b23fa520fe584a6a7a598588598fe1dc8b09f252364678a89291b2598d61360829364faca2c655d2904d99ea98358b2a7a14a9484d99e45b1612d54c19ec1aca4a4a71a30ac8ac962364364194cf5949493616333c478f62ca5393e0a126c47aa60d633c14e6792926c8b66c2e4a186789f2445283589499e4f4b30ee23d3b09483b8d6b2817217c8b0c627ccf29c20a4849b36414d5647a94520a4d85149b2a63b83649f1ad335ad37))
(br 114
(br 189
(k 9 19 0xa19310a1a3a4a4284a790e2f53d23e2224a4b11310c34f51325e1161069e92911e27c22c2522e8b129c6287899e5983c45c9291ec2cc8f0a720c2cccf16e17a32452898a0a254589168f89994714f4f49b05999a1861745d17a2946482eab2458cd0672b24da7a13130c5392918222c21d1952c4a83388707b1dc2cc8f14e2b25248b13d26cb138c16647d29232898565311e24748288e895465436943449895917232492868a325242cc8fa2220a474b08a4859a3e94859a2223aa18b091d2228c8c224a172a48d104cac28c89299226247d111e41654c48ea3223e4c505131494a908e9252865889e88c94e4388e92a2528f92f09f0bd30d133c58d09e93117a23a4d9e21353c5610f127aa48a48e332427c4c4b344451d1915914953c89a521c685847cb32869da2a07b32e33d3d0508bd4c4b28f512f4654305393d5cd7f053a924445b89e9661624d89a947222b98999eaa789884c4bd08c97a3c8a11ea9e82853d1ea4a8564cf26c50d830f52b243821cc30bd29c6088892a23267a962524c4b138c0cf2f5312528989e889ada554624c8a928fb3228651c1ed1508313b3c4cf11544c8592905892923a54ca3845a865383d89b2cc2b2a4895222619c6172252aa94913514e554a48cf08b2dd5747d21)
(k 9 17 0x4f51d4648282f5195642148c92d16b10a89814e4596b21c2cca547d2909b9621c64a4929552c23c80479364fa6638c949514dd590e34651108c9594745091f0a523e2cab5a5223e1622cd59444464bd3c42464448b1372665899e4d8679c613b4dca729e1c6a1b36ac90b085894a8e564a711f30c9d8625232b2598a395926628eb99369e82e653c9f166ac93d3344445384cc8591e29ca193e10ec78a184c4a738ccf0cf159252474e30bba2233caf9235449e96614e1dc47992a585389496697a9214e1168f91314f0c138c898718cf14ec7848c7727a27a5389898a222948cf2cc2525994f2264f894a8aa58284a707753c58cb58b1a0a8f89f42c0ee8f833d372fe16a27d732cc4449491f29d3b4d42d6226af91620a3248e94d50c22d590b991f1c62528991650d5709b91638d9b15f33651c5654312926eb593627a2f214e94a6e47d3b11f3164ecaf96b42c1629e8598b594e4f52928e42c16a538648cf22c6185991e71a96908645110b153cac84589b18623ca7ae61362e6a596604a46291127c9b1fc5983d9790b914a2d64da52538545291a23c4908a11292cccf02152959426c27ca71861363da2299833c9b16671a6e242444484e329e7a85149b9362cc27c8b0cf11ea5a262a21a223a7892126c9d96b50c2dc14c4149492129258cb69162429d96b07b20ca708f30c22cb347d53))
(br 154
(br 113
(k 8 14 0x2a217ca30bd1dc28c870a994618ccf0b28ee1322344bc4e8ee5984bca30b31fd5309d30c2e6a990629e2a48752c2f45c8c312d2b24f56319e1721ea294b31521464e8b292130c3054552c8b06dc875cca394f2cc2f8a517c9513a28c2b87b04e92a2a4870812ca5cc9c8eea99232665d84957326e25a3647aaf208b4f47a94208716312d8f176176d587b0b942d5517308b52d3116325e33cb329c0bd29c50a4233c1b2538f22a429c9d04a8f618621c554f522cc108715a254508a904a94e2940f23d9422a59913a5d83d85a4c122d6303c86c8b94f4669211ec2845e89918623453877304a58254f12724848b2cd7b)
(k 9 20 0x1e220a9894b22c22d3d0758874949894b0871e29e83d96b57c771611614544c4f11164e57b098ab20f64389505e8f6828f527c414acaa62e608d29cf11763544e8a78a989d49453d3114f4f458cf1364564b19871d61aab0a7a4c49298713d58cab84f4bb53c0b94946a94e60c6794f52c33a61d2554d735441d653c0f2759ab25e33d310d507729e3549f2ed732768a898a5217b55cc78a893d1aaa589ea5e2f6a7b2e2c629e5ec8a95f15f2ed730f54ed7f2cc19e4f47f18a0fe6c8365a718327c6b17f30e30e5cccf4ec2dceb11d2ec13d18a364b70991ad651661761212b25d87b296a88358829766c93e3b85a8d18b2aa62d4b708b276678254528f64144ed9327c27ca892927a30652c22ccf5946b0cf13b1292ec9f2cca74dc5449c8989511212a650a2a2a67692915f0a52ec678b70d615f2045c89913a33c7b10e2d652c2048730c2a6619066c96512922a22a5da5a13d4844e8d90529a227c2be5d99e15f1da4f9821725eaa27aa260be0438a6548d112a414908354872eca716e0b2ae660d4726658c3c57b13c1fc41820a3c44aaf6484a71ec6996b0538f69d83f96e30c2224841fcd117c3d82f8a618a89976a983ac8305ad370ad4a4788b92723585c9060a920d7b2dc4f45698610e0d65b8b908e5d85d8c515a2e45f09e9593c460d371590a33c5532521525449ba0a20aa2878860aa664455d391575152129c8b09da8a13a5c8a28ac905242a99761392dca29a6090aa65b85da8a538989114dc0fc539aa12a484f1045aa63c4358788c51725384ecb75146a8648909aa2b45289d2ec8705b8a53c49b86448592a0f65d87f2d6a988728c771691591592a6c8ae658c4ec4f45ccbb1ecb52ae53c29c3383d87f1160d554c33b4e13829d5330e678b193b2ae16922d5313a5baf627663ceb2cd1f))
(br 144
(br 105
(k 7 11 0x1365d93b0549da4f44d8a75cc3b4a2ad60ed23c4749b17651d8b2fea48a494211554c97861a8e27d731530a129d3b0619765ea8627a3b84584ec8b5cc5d90b28617317c5b8448f628c1aa7a8a529c22c7a906a98565531dd1f)
(br 96
(k 8 14 0x1624f42469e9aa172584d90b90ee4bc4fa2a1da204d927a454b316e28a3543553d2a653829c439aa28a409531725da862c2a196b21651c8108d2225c9532524d85d85884f53b50ca7252bf8a687a9450872ec20cb720429c1acb74a429cb904a850c872e6539766a84a8a12a66184089da522e46a9668f81624094d0bb3b5452c22e43b48a9aa2ae47d2944c0d612a2f97610523aac83fafa444b31770a12cc771770ee4d84d84a85d936d095323a5b84143d553276a88365552229484d9da4f85e8f516e2e46a8b59834744f8b593653a6e10e1fc41829c8e8fa2e462c8722c3588e8f62ee1622aa6a87aaa64a48e94ebd8bd8ed10e51c5ecc926c4c50b0f5354a70a72f4474890c917a4a85e9662b41b4514a92c41dc5491a1723d4a106490e4447691d10223abd88d26cbb08716610e568a130ce3)
(br 168
(k 9 15 0x15902f47f1ea1125289b2c48896a10a26e949492842940ae618d52845e850828549129344490c31646123214217a429124582948508b2842847d0ee29c4d84154508b2148932411a428bd04f2042dc77089149474474589ea4448b0753d48f93761c21519246454204b507b2cc9794627cb90a111e26c4f84488f0a70892945085988126c7f0528fe4a4478b916a4fb4a6c85b88b0449166189b08b29c224c31aa4084099218c47c7a9a22f43247728c1fc3b8a726e4f87a8b7102284ac8a527627c3ac4f9b2598a185c9c644d230409421a24dcb71aa11211e4f9861a25e891889324224599232225c90a13e3d4508bd13754c16d47ca314e9d8518a51425988f94b17a3d8a1ad61c68589b2d45513111326ec29190d53b4a488895f5549e91d0648a15cc8f8b92924452509b8e32c45ac528892ec2f4810812cc474b92227a85185c8d56449185e93e1da4bca50a51724485d8b90cf27c414c30b9354a11053444944d95f3248508729626e4f829450a96598d50b3136688618d10a1354a309f1da3d427d1d09f1665397629a654aa844afa5e96a2a61027185097a4a4284d50b309f3542ccbd0bd54c354772e44c4c945479)
(k 9 16 0x2a6a3a864f43b51309ea262ccd50f52225c9291592aa53450d6947c272828ac9614448e93d1554a53708fa0a142768aa9624a48e84a9554f43b4f51b415554cac9611aaa18a1a7a2b2898a38810f63545ca3e8a854d7315914758451c51ceb5a45842e49f5ac26c51c8f54c9d91f0b33554315344c94829d530a35aca483b51d2524d88ea769bb0e1112c29282e458a3a7a8a59474f45f4b9aaa14354d150a98b0a3a5549b216c39571151256647688aaaa1368eab2718aa88e93b584555492da5345b476ab228e63c5858b11d2c2c18acafe1c648d7718b44c5548f93d28e27d7311318547d6b55c4755f0619c633c5394311327c54c7189f5cc2cc538cf1c64f53752c21c276a191f29c4ec8f9662761727a9aa0b914a678d513b12d1d564554a522248ca72be5889f3442769b9132e6444b715f2b25243b56d29a14ea28b712514242c9b32413c50c9b96b47c2247b16644c1ecb69c6618a68b487894547d4726e2ee598a388333c898b4862d475ccb69c6173514a98225594dc898b69c67690b2f58705b8b911130c3d03d2f44f4d50a6a3e444aa88289ba221728f88293d2f447c5eaaa17a6ab1a1622e464a8a172654d28a9a8a57c94861aaaa48c20b10a51a45c97a3244144493d2525082c4ed1c6888a29592aa112a6a3e2a8448a4962204919113d4344534b919256429a64a3e12a2b4588b92aa3d54908294e5088e93d29a162aa97a292af8f20c347c6882b54520a648648ee24a888185050ed20a3d9550b929ca10b93d46a8aa8a99555f423a5cad22164f56d2be16214e448775643b49f2f46d6648b))))
(k 9 15 0xa726e20c4148f5447189689c9694748a8b6943544c10b12a25c85452522a64855537058a3a514a8a3e4e4899e21ea116928aca3e15525a364b49594dc5351f23c2b22ee27d514dc8f8ee29e4183b8478a35645389ba9671a221512b226e9491f1295150514d4b420a9ca4a05490211f204b14a4204b912554447cbc8b99435444dd293651d038d432c253cd92a28a8aa86c9514748a86ca4a2864a89da3e23e455133c42e61dd1f09f14b1fc2d45649f2ec2d51f4dc47cf513753c2daa59c60e34dc948c5aa253d39444b3034d1f5145155526e50cb08c185e4949b20d9565391395853712928a8fa3a2729285e51f12547430a82a864dc8993911326e9492d54441463c9c947494969ea23a2b28f94308f9469292f0d91c6899e211f3642745649b2d22553704cd694949499a252608aa8f51c69c84a5371c696a226888c9250f51473c4535190f11b24b498a52588609922523651d0bfa521624652d1453249885c91d3644a4f15642c24095309b2e4788304632a61dc8594b17671a5e25a4a4cd11d0e3544a5a8697aa247c6687a9191e2a6915204264474b11e29184654b25e3347897d22a48d290e31454649885fd154a4928588589b2304305294742542c52913e33cf15642c458ca995947c2e49da2a2b294951151252a582528a96222a4f8cf335112cc186478cf11127c3d49891129c5945155f53ca1862847972246a88a396547c51cc10ed2845f4a69e29e81dcbb0e328ca786c93e1e25145c8a99862e69b91e2f614671a3e0f1232478bb106a18a285197210626eb994328a75898a5a53ab21190f14f4678bd89da7a53d1f09e9e26349694522a2e4e35645647191152cb30bb14e1c6464b34bcbd1651193c43c43c4814a47a8296c791f19a4093d095182334aa8b50c136492ab28e8588b50cd4e51113d28a494c934549))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 0 238 (0x20000000000000000000080000800200c000000000000000000000000001, 0x80800e0090000000000000000000000000000) :=
(br 129
(k 9 20 0xa74948c9310a73d40bea994a2a615cc31252422ca988a50c354d05061ab227cb294f26288858cab86c93d1da4cd591ac2ae97aca16519d1109f54c58c7c89992154c69d111fc2e55129253c76a224141594c44b4cd4453306292d4cd531511533b5211454bd771651512664f8909da131544a494529a2225b4cd14928a8286c81a2a8a0a535252324847f5dc27d2f66c0c52a24f84fa62979110b109f3b49e933172ac94e4d8a88ed2421fc978f651c1ec5641ec1eccd1cca788c8a78e62d82b896c18335252424d8294648e60d31de1de5c8e64f85c94525c4942e4ed1192b2335330cd3644448c9321652fca286c99a464c526c1dc2e46b0bf12c534444c53bc0c94cc7726ca303b94a2663b49b1192425c8cd1ec262a682e476ab28886299a59aee18a29e2b82e47b11926ca704d94e4b83149b1211ec479a6a3ab629e28c15118a2b94613ea796328e47818a2b84e8f60ae0b151d591ac8f06b27cc306696205f3144e9463b86282c4628589da3f93330c13218a51a221da979351acbf0b906088d152464b91ec7a94e03591e6189714e0a751c51cc314a2f861aee14ea7823cc327c8b07f0c514d2b2988b9544444909da11169d3d0a756c544364444c530c4d4b919a222ad93d0b928a768d659a962b64142fc4155b11115c56cc55442c464d5b4f42cc1724449f132358571866c8ad9da0c3a32479771a625a484a8946a38829651110a893e8c9721729785887607618c359ea2324d47b1211325294e9d818a518ee26a6188f17729a4ec146a59432ae2cc4da5e358a684b8a311ea98bba76ad87685452f2c44e823cc3364535191fc2cab99772b68f823e86946a389a89e98a234234a30a620a4d4b28d61cc47c9902b9532f451ca51322425886617a2e42f5351a23d91929ceb)
(br 119
(br 91
(k 9 19 0x5d9ea2e41ad630731ea2588d8908e6146b5a3a06b52c4f87a97661823a5d8ed2524cd591114143d48ea420f2494909b22b69e93614a2628884588893628cb92e614a1368ea5a1da364f505b0e615b27a4d9b23b4948735dca194b1aca98576bc29415c399ea54c5dcb9a3a5d89e17656d3b14d11d614545451212721eaa29511513657d12924229ac2ad619a1f29e8d12a24c48884ed5b48430c4c53b19a26a6ca96b486893d252129304ed0c32c43d49b094a0a4ec9e97623e9988293d474484d912927a364cd0c11b262ae21b24c40d6599314b4264f511d31413a988b50d931511584650f903b84b2ec4b83594622cf508b1661ac56c8f9211cc1cd1b2e44a4a584ea362b26c92133417652c07ea587aad6518d613e3388b30d830d909e9767a8444bb1f25286c92e2cc0e627c792e4474a32f41cc11cbb13b04b2a61cc9d9763b811f394c30ed3056b29656c23ab5ac612e1cc3355b0f52ec2525d9869d8d62b21867a9310c51f4b194f12113d1acb90e60c316f66c6b0b79ea5da761765291d06b2cc8b1291b22ec242b7b3662c5c5631b356c5655326d57)
(br 43
(k 8 18 0x21a08f1222624a9624c51b2c48f0e622ca113a7a8489722042e47b098922648162909ea468244b10b117a54a3a5d81314453b08b484b90909723985ca9e29e0f23988b1214ed1d0888908e62b6a78889514ec1e490b0627226260a0a24a484b12ec4ec6b13b22cf527c18a6999a2961c6444a892903c972768718fa20a628908c12249f0f609512155c4c49122cb108b16227a5d84f84f9768893a12a176162242769167a87b0589164481acbb1167194205327c2748b1fc52c2d44f8a62e61329ea761312c465045ab24ec9692122452c9d88b0222909422425aab25249c9760b1484b93d48f30c2548d87b1521921ea11d2223d92211d1ec8d2c4bb0e60a585b222bb9c64ec3992e274bf)
(br 79
(k 8 14 0xcd0a122452a521192e4ed05b3641cc3386c8ee4d86698a11d172628731ea13a284584c50a5b06769862764d46299a4ec908b52e47a8c519a1192e47336419c5acc31b223a669363582949b2525bc5cb360eea99630f92a6adab20d947430d295ac525053060a1182358d90f6a5a6630654c14a3daee58c314730c530c52c6b06b5ac524204d92b65441744cc651114a4334d91053b43715b2b23646726c19c8b1fc23aac8c319a4a416a0f25cab20b919cc30773349b04dad656d21090ab63442e4cd1ec242b58d118a458186444b91ac6694f52ce315111d54cb5809b54c82ab2c596b4cc464bb95356c5acada422320d6908a8a0a9d89082525496b484d30d14142d4828aa0ee4149d1052422b27a8b93044ed2d0dc1cc90b0605c8f229e528a78ba14235ab2254306a79464ec26a9d91d48456d0511cbb)
(k 9 20 0x1ad6b2aa12ed381425893623cd305f316096a595b0ee25c4d9460fe69c4d94f2cc1fc47858aa65d82384a54b19c1fc9b0675ac1ad3b0b32fc07f5acbb2a62d64787b2c62d69db4e6185a8989623162d62e6a58c9a76479860908fe23cc32a64142724894f1a609117cc116a29e4e9625d825862cf502599a518fe4ec1624f4bb27652c3582ec7f28cc31160bb0f654d8b2c6176b583da964ec64cc19631635aca583da76618be238bf07cab20d622c0d6458bd14a2d462cb152c1ac458fe2963d82c55926cc30a597a5247a8768f91492c49b09b5ac9d97e33a8e07f2c47682047f2d60964ec3d84e8b11ac5cc9d91f2648f30c2929e8c284d8b123aac8fe1861862343d5491fc398508a91ec8ea4214a2623d48e9451fc4ea0a12d5245884e549414ac91e5d911176b59512a662c1997318616221a768768d64f4949360d61925d8c606b25a4dab60d62ec5b1631cc1ad4b2765f82f47f13220430c6b1da23a88858858a222646193615b0e52c49b5644743188d8bb53c47d0d0961324794a27252466826d391294658b2764744c866a9e0cd1fc768bb13c2746691e3d966076a1a5983596a18c2c4434bf16a4d823a2596a518868f60f523e5191b27622c890bf23e4ec7325c4f42644f4a891f2c42e4d50b13141ccbd28c4781523d9052c40b923a9c96924258a2221a414c90869211eca50b10bd16225aa9ab213b54490a0a1629e8965d8970a88c91625d88295338c58d1d1552729e84451d314bf1dd77))))
(br 89
(br 79
(k 9 16 0x6c9110915443c8b6678e30828f95445452f105445630e319e768679132a60cd58ce34a42324bd632ae4a42b24bd7316d6f12510519a948a4a5e2a2909532263f85c4314cd2a64d826d11097936988cd56426d4501365c8b6ac898ac620aa282e46c98a66aee1f24440b6c1a5205b2ee988cd56416d5311928d4f56c232b785447b13558c4714650c2b22383426c92150c3369a8b098a19b2451911c544b75bc6b05b9623646788298a1728cab61724bc5294e9d85cca1ab225250ccd0cd54c1290e2679191ed3b0f921a41454ccd25a0b63345ca4221a4a49d882a4225262a62ad854c9b44c0a32e53b05ba6a2766299a2763348ea8619a2a2acae660c1ca4d8a894918a9891d16d18a66aee23a252668868c2a76ac85557756cc1ac60a8a6ab79832c63b5131adab01b2314888ed2a23faa64c42b29c89ca4225a66aee2b6c99360b8a5e4148e84bd714a49b2260f926c19e4da1a614a4919564c18a8aa6b1823946c589292f1134644b45bd1322254c9b0910d92226092d2768e84d91d2263e82d89b2761b22384d8d65c818c44c9b54c1b24da424d4a5062ae614d4c4415450a54ec9789daa6a88a8a9e60c2a621a9893653c9dab61e2898ee5d82e519061a3a7691319a608c50811e26c96313a14a2b26185ea26a88fe14a2e46ca762321ca2d84d47b2c69d83b93b2744ec5c84ec911ec6051304730d5133c2dc6c83c8568fe394102769822741e46730c0fe618fa23a30c4ed191da4886085ba766685687744c6b14938d4b)
(br 134
(k 8 14 0x1491fced15731454ca889689d4a4ac83587f2322e61fc4a43fa96a49dabb83ac3b54b55c52d4917a5382941dc5291d2f5772ec0a13b4ad91b1fc1fc9d1290ed264ad8d62325384d9769782fc1dc549762363ac7f0a9a422fced19a19a62aee4d51f06b252252539512b62ae50876ae62b62a67697a4b456d1f2dc3342644b0992942c6a492d14916c4b42923f942604a129250c8511c13cb715125a3b84bd2d5cc4a4a991d0eeab9362264745c85c89b2263b97614e2a23b9211864588996928a58cad95146ccf)
(br 90
(k 8 15 0x244528529363347f0950fe338a306325c1e23544ca52524294a8a421721723da3244429447c9918313d58cbd47447cf91831c661b4e0e326c7c9491b23fa3612c7593b2b618626c3f8971ac1ec3b49b0fe2e26883fa6a3e4671760f95145c94e978428d914919c61826ca58618d62f8768f919c5187894923d510a52a426c358a925c334a88a894b30c7f11107f47c56ce31b22764a48e9da8c8a482593262aee09e2842544c88e1325484884e98633446ca51fc1eca704728ccf)
(k 9 18 0xac8fe0d61ed4b054549222a582944da228daee23c2f4a487c8fe23a71a963ac4451b5dc8f8ce4ec4842943f89b5444793554c54446d630619160bd6ac2d8fe36430c6b06b33d4b11f4ec1223f88f54c2706b13b1ec4daae23611d62c3068e8aca9223ab8ac6a5825aa623a4654506294a2c68ea763aca712106b5442923f9da364151232618cd52c8d95738c1ac71a6a17a5392e1b219c364cf0a50d93aca70970d92147f0a51d65e83394211d29c29c674ec8f96e15333c4a5511532fa1dab188cab24d54912f0909861d6a992f1f2a888291d3144751916319e3ac4ca6a6c83e51b1763ac3b43aca71c60fe2923d99ea58ac9353068c97a0bd1a22966292f161464a71769d8a585851d6ac54c2c2459721a419ca529c30d8309b33cb713d0a498a948a8a5e13b545211212925c519052a4223297861a9276861d3b4d429419a9d8c31ac7589b2dd5711c1fc3aca708e96e6c818a2d8948fead89d94e11a172538528fe5b9ca13b5442dc66a5223a6c86c8cd14eb685ca327c8b1aa61225445c882aee5bc76a9208ea764586691d1fca98a894b32660ca29532c61ec58cbf8fed38a99d69a8a58292a598abb95914b5445dc9b0e556ca98c1a6a718b689ea922d2a99832ed4f09e8ed4745351b0ed222a58236beae652d2f286157474ac86ca52444d10969050ed495511253c44954322219e0d9182d292d1da62a3aa98a588b14b5b416e8e92f5cc2dd5b2a616e16e8ea861052dc888f223a8d9194842da47c6c94a2442dccd11b16e4d88fa86132295513e539))))
(br 79
(br 77
(k 9 16 0xac8989ea1292044bcb11da8e8979593343650516d286ac93924aa99190948ba19e54ca193156450ca547419aa48a8ab230452a0a2dc54c54ccd2328883c82e8a52d44752f1191ea5885d9114148985899a1e26082ed3313356c444669053644488294e3c4b75c4d105c9431e4a9982538e31510e354d1319e0a15acc50aca624a48896229a4a45ac94a3a614a999a1514a488a0a11d2324442c52919eaca927280f26c8cf5642a2ac9111a22629982055934c2d4d92c49485892f1b24a867833d2d11c2869696208e6c91116d1dc5b99a2a24a45b95b414f90ada5e3b49485152f182ab814297a623045b897986b2897860a3a25e6193152496833c5da525442849892d1e24e4a898a2a276a262522622a23b8a130430cf9292828304c50c10c12842dc62a5a9499a869294b4a88c114317154c34d6b33c2eced05c8b11cc78ab62924784b4cf0b55443c8c118c2d4588f60b123a969111421543c95138c3040c4bb0b53943987a9a60e2508fe2320f23c4a491d5e469830441111525511dc2c42c4205535642b2679f21028e85b442902545290619c62eca88948cd56c2a6568a9142678ba1762c43d4cf1432a26c94a2862a6b58a1ade1822ed6916b33cad9da23862cf505cadaa98769115ac3d4a50b120a98897a8a0d362c5bd6b2528e94e0c1142768988ab943474d911d2b2949512dd21)
(br 83
(k 8 13 0x1352f44ecb516e3146986b054a765d89d85e53b22c3646b0bb1822c41626c9514ed31244252278630ee116a782422c4888fe2ec9daa23d94a12211125e4897656c47482a762ae4ec6285097606e3b94a39822c4c4cf4ec3598b2660588d91cd3b56c3448283c9054d44ec1b239ab662d212ecf50238f21734ec8b0e523a4453b52c868f91623583c89d8d6978a186c8d69089484586ca963592f14c22c3589d86b2dc4ed3518a3983989d9194844ed2f2ecb9)
(k 9 18 0x62866834c948ae3156f4ec11c528cd1ec2226885897a34c66a661b2276628ed16219a2f4334d908899a22452873232628398518d9544728c52e55b16c20a15cc317307912a6985453b50cf51212e430c4853b20a2397617231428c4146730c668d607b53c0914647b14a17a3045caa22dc62ab65ac6987a9350a3434a497619e3142e44e8908484b9544699623d8a488e87f5450525a314698699625257716d2a2979352ec3713516e5ac6b0b71720b73648c82dd3114a1620d6ac972a88679a6ad83c50d26a6284351d24223a5c94926a07f0d92dc4e9ea3149a8b91a6a99763981c55b16e34c3042427a8f1222a88909a62428c9490f14d4bb0bb2624d49d05ca324d426a98aa2152358909762626999e15b394b895326a62a763b8458570c30f1182459da4ec3b82d83d8ee678c506ac969da2742e44ea5225250c8c982298ac8829a22529082b9022dc9a88c9532422e69a8eea89762a21e24c4c514310d314bb2324787684845099e4c5351355441429a89aa76948a892d3144b4314768cf25250a1a2325444644ed2931426a4a490a76679ca35a260899ca113394c50b930c88819ec1ac631458c8899a2324c5134d430c5241dc6bcc34d4b9088ac666850a26a586197705a87f30d4b0e5335211ac2e4b89532423348cab618618653d352320d154c1e52112152444ca9a6a0734855b54454c1cd1311130d2d1130f50d144ca4935544968ee0ee4e9761a70a90ce18a2625e85e9722386b5ac0d6d5976898ab8e62d63c426a238f208e82814223ad69082b826ad797a1f95752cc322ce3)))
(br 169
(br 154
(k 8 20 0xf51831c66186197f0f6b1894a260c30a333c5f1212dc1922e57f30261cb722c22c630459ea1d8d316550c1ea1d94616eb9830eb2916678b98b91eca70cf08b2dd130d31a747c3d97e9d85185b0c312117c898678ee29c8b29eb5889844cf52da39834490a263e8898898da52478ab2244528899212e444d1d0c9a4259460c8689db0e5cd6967c242898e330c44d4f2ec30e5d86289d1214f42dcd91dc1762747f2fc242b9a8e1e24b44f4a8a422ae14d2929ceb)
(br 182
(k 8 14 0x3048e85d8c11b28888ea5a2920c14752d2a4474a88a93c4564565112264bc9e9510c54b48288899272888889a0a1aa19a88a5a20a9783e896aaa22c728c11a62aea1a3a6889d87b11613b2947a946334564cf08faa2618508948d95549b13d25256cb90a719e11e2852934cf9097a922c61a6b48e52928e92d0a8a5a688594a498209b20426cc31a62a52d0a919ac08ac9135452943420a6c85c90a2a218646a0a3d42e5512f426ca89924588f8c355447c538c31362fc22cbb29411252853a8626c548c94b40ad30d0514e0bb224539ea2d2aa9820e328c4d8a721a4f4e511f0bb30c4d93d14e13629ca5252182544ed34c20a4592d12d3d44b4ad16115a6985e8529867299e0b094aa88a89a61a676834c7b33c2eea88c11811766998625e5dc9b2d521)
(k 9 17 0x5484098294a1a4b46045e92d4e43c4d90d912d4a47890552430a4592d44422c1fd2912923c44c23a2d96e4d9ca06c9ab1823943656556482aae5345652505a43d57d2e6448c08b4ae686ab2155605790dba4a5546058723a4ed712c223aa48bc8b49495f557484524a38908399d6538a391e2e20ed224a490d5a4b096522c474c195b2ca4ecf94b4434aa8c38908c1ab22e6c391631669a4a2aac087a8cd4b42f276845aca33c364b293638d1d0bd12d365134e54311123e4149e9292420e505f5cd250d9222bc97d27a4ecc094d2e447c6284455929a434525212e45342dd251363e83e42f5112e4915dc18b494b958c1f29e92113b176478868f911f22c892762ec9994323c29ab217a4ecbf05dab27182b233ce512d3e58b15966c9b30c252868ac84c96e6888693d484788c2a0a8985e89d9772b68f88f485a1047a42729391a212d27ad09f224a3441862e48f22c3e42ec9caee3b8bf07317653822c7733c1dc5f86188b23d4b0d156d8b0be9a2316ad8c5a96998bb8928e50b548450cf962c9b0ca858b1696a927a84b4a71a212d344f512f4142b2968f143425a68a52286434414186449ea17e26d0d05729d8b105525213ad51)))
(br 69
(br 219
(k 8 16 0x4156b18b55ca71862ae89b4e2ae3b8d386b25c44c2265d85d8feb68772a21acbb0be4689885450552444d0d3147c85194f1d6129355130bb2e53515950c28c5cd5934c26a44c868be1f24ec4457323c7198625c4ec4d57313d28ac18b59460eb36472898a721f2a2875a861eaa8a0a0a95acb99512861526a8b10c634d5929c570b98e317c2f4314548ae2625187b0a334c5291e26c4b8c5862c5f136525591353ac5853b15128a828b7a362b259458a86252b585658b60ca7060d43564b5862c8d93b23c718ae1364b986a3858847c629395ccb798317362d3d0c35ac66cb584958b13921a3b85892e4d88c8d326a398b9b0610d25cc30a4a6247d3b564544a291d11d26c6191b414cf)
(br 209
(k 8 15 0x16211d2c4f91195144748d9ca53c9a88d9630d32a2464d108c8c55253b0f109da3a8c8c914a14a949cad39472a253c58d572de60cb98eb4d430a1222e5194ecf94f4868a38a48a4aa29d8c1aaa5bc3165bc9da8e4749aa86276286b8aae2722a24ecb721ab9a422ae60c30d1b242344f52623ac62d4954433c5e8c107ca623d4b703596e6191d58c3e490a7614a5489d8f91d61c661a6a34a434549353142c6cd85f51d11f5c43d54762c758aba76a1a0a11d60c6189ab4e25c4eca30bf86b0a924223a689769d90d09a90d595832dd13)
(k 9 16 0x2325b8d31514ec82ae638c415430b726c4654b04d8eb464474d31ea4a49d9052c42149da261724a49d8889ea5944644a5591e24451d22629c9105f294b2a625649b11d136448989193d44a44a4894ec898564b11514a48891906b2dcc35c42dc0c52dca75cc898e30b926d4f39450c344b0912364a88535191632e6a888ea86588a894528682894a9617f62d3d13109d0d13d48f96e1a65285291d1221a27a9620a529cbd09b0b11ac4648f30d71034cb11724d8a292d23a2769e90529c1721b27a8d647cb7614f905e98a1762b2678c312e29d1913b544316a28989ca3642f5391528286788caca2ae33d0528ea182e66294e4645cc2f4e330c4754352d4903f8cf1362ec18c8c89b1f25385388e99e5491225a4647314314e4c434e9da922ee1d6a39a72524458b5444653902393623aa18b9a766983e81643e8f92244d94e4c48f9131592ee1cc2b4c3276276898538bcaae34c9ea3a3596e9082aeb594b16b44c6b11358c1863ad5913d58ccf98315144c0ee16e53ab216e898b5b06b988f8cf226a181aca728644cbc8c352d650b917619e619c613b29c5ad1316b38ca18e605b94eb991353d350d10b90e52a5312a24e43ad2d0f923e2628c8f12541ac2dcb99760d64d8b5986898a29290a75648e894aae908525392de50c50d212c628647d4513113126c7587c98644d5141429c5ccc352d0d)))
(k 9 18 0x1772622e62c2594a796f26c97b3617628e538b70aa96e5449b13d53c4bd3107f1365fca398623d1b0b28bf2d28c9550b291b26ccf93d16f48430d2f5458b0bb336a1844444551182364a39362fc9a829c3d4cf26c608bd1862fd2f0a715526d3d0728989f24349b0b723628d1d18635ac6236236868a892939426d210974d4d58b7b168985187a8bb05b8993d47309aac617a36473474528b1a865387c94323d3b04da3610d0bf4bd6f50c9d9d653d1b2a24bc8e8eb2762faa48b285baa24d8bb8b734c3c4828b885d91127682aa2276474b717134cbd0a317609b2fab88b7171136889a28c820aa4afa32434cb70c92922dca6a32548a890523a1a631531062936132699512768888e93b25e8c897a927284ec5ba9e0a30cd55d3b3061632dd1b0cf2ed651654bd3508fa762365348e88d92d4642f4528c913b2fc678ad96e2764bcb954473131236474d30b711d4f44750525e4d89da6a7c84b8a71494bc2623ad5b1494ec4daa2316528d30b12a25b89da221a655d1d26a9081ea5187b12e26d5b1d63163142ae4d8eb28c55ca88a8a42524bb33661c2ed832362b69da5e25e4ec538bb4d44ecd3135434969351b2276b2952314a8853cc92742e4b11350f22765cc3d41cd2f56d5105da6a4e84ece529e5484e9d65182ecad8962a23153b10d1cc53d3506ca0a484ac9d65384ecbb23c2e6cd9592b62ca4d4acb061462ed2f15b5acbf1731110e6ad9a62b8c185d856c971ccb5b162b63d856cb98f634d3b0d315b46c3588d95b62c4d47b29c2ec172a8a1a898a481a23959b5ccad882ad6b28b5a4216b262285651727c85ac999592265ccc915b2ec4bcb90f95450d26ccf6dc77)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 0 238 (0x20000000000000000008000000800200c000000000000000000000000001, 0x8080800e0090000000000000000000000000000) :=
(br 119
(br 91
(k 8 15 0x858cd0b617b16c9b276316358c59761764ec20c9b126358259460d64d89d33452c3194a0891acb90989364587e02f22c1d8fa4349897b2164d81d98a13626231b1610d62c6b0cd27628a7a92627822d4509d05b1164a8a130c274931731062963599a24247cb915c296a28a5a7a316968bdb062969481ad8b23e25a85a2a18a47d3b21c0c32eca310621cbd8a791921a4cc565310a9ab294899a0a2629093d26c4f48f835a62858828f514e0d629c871769db262b2334b18871ea53c2d93b0ce1451154344c5195644c48693928a55d291154144b53d13112d0ed2126c04f3352909499a3d4b09020ce4e84c4cd43458453ccd0961f45724d5b0cd0444872e429c29d3b3d48b0cd16c1153345b56c21ca329620d23)
(br 83
(k 8 16 0x17622c3d8528529f2304858929292c4324429264d8529030c911125a528bd1aaac82c5034142fc9353c18c4984b1762e63d8ada529d89a81a46312620417e258933543647294a1ca1b2929152c53124427a7c84da4215b26ca7a6212117a1f24294a2444851f10ec58908f94ed451312962fc52d6314b21c1ed4f13608b4d43c89090e2425f8b1121514aaa7607b03b19d3b1761ac5181987b22c28c4ec8b0f6258246459114ec8708b1731ec9da9e26d3d04b2a4a78a79821829d89d18b1e41a41346d21c7b0a634c48c4449c9623548b08b2ec1b4298988d213c1ec6710e4d84c89c96235ab25c83446a86a9824586ab1638c2625f8bd24c4186b0c591f1ad6b0459632769186b10ea58529760fa1f296849a624f43593603ea724c49b0d31aa9d8bb56cf5)
(br 51
(k 8 14 0x5c92926c1ec8709b5ac3d4528ac97213643ab622c9d82d49b23c21c4182f8f62522749b07b11126c42ca553c26c7a8b117aa284447b1332224d94b2e416234cb94ecbf04c5111ea0b14c4508f562c4657352c4d82f62c698a16d198308f52c52d731192624a53b0f950d3d115129262434929423165281ad8b2d4216c588b0f64e827488a4a28a8c9292c428a142998bda524e4868b1a62c590b26cbd9152962c53114b46432438cb14944553911604ea2a99898a963d8a4a52cb943564c3)
(k 9 17 0x2c44f1ac858488f62e43345893a1624a82247b0f51aca130c2d91e0b212152c8596a0c3284bd15241811e4889d15923e4d4969321ea22471895162509862a48b07194204797a5085e9527a8325312745c87a84e48f48412a4796a4f4c307d08b0fe7a87193d30c24a488a89152622a23c9ea16a4e91e28a2448a88f2e4b12ec3d44b49c9210b12d69892614b3d48309d10b1fcc30b53342625149d90d2444c8cd1ec2c4b92fc18a3f8bd0589224788b0a517a518b908f3344b62c2ec52a9e2c4408a522c47c6b0f6172334334b108b2944c45c83d9925db1614a3f8830c91463d4668a523c5f08b11e9d82ec7f2766984a85d99307f12c9d91e52c62cc994620c4588f94b2064ec7b03b1c61ac294509062d660c1353d22c2d63598b28c33422c6b15328c4198368ca58be05091e5d93b0bb05b1212f67a9161824182c48b2845f50cc304284d1ec0f6529761ac334528fe0feb18f50f514b2f4969864ecbf11c4d84544a4e525a4849c99a23e6a86698a035ab24d8ad86b12d2424d99a6983149351426c24d153d49d87a87b02b52c8589b0f52943d42c4d312d295450f52e416a358588d312c1d87b4ec0b94a4969321824a8b11361323d4589522d97e2165ac9d856af6242508a309095a304276969422e845a860b15ecb593b1592844954b15928d390910b12544c89b0b13d44e83697223e51860a5a242454929424484e49293647c42d8b2d650c9d826d210eca587c9110a1484a58b91acb530c87))))
(br 129
(k 8 13 0x674b48c8648974c40f652898886ac65c89d9ea242524c914a0ed3127a121232869264d8444909722628694513a758a29311533d486a5a5384b46715b1330bd46415d3123ca309b21c21c519261111629892325a1d67a896b061615644d8b91628c84c54525a2a69c82c5391826285ca229e94ea784c44c429cd356d45096a164d55304d4988f6538d3126bd890866aa6b58908d10a7135484b913a7585c89094630c484619d66a8758b90b69352e4a315930c66a1a8f826c6a8b956ca985655b0458870d65ca16192869262c45c94f2a64d84988b0c652858898ab24f4969d608b2e44ea765382764586329c4988333d43)
(br 69
(k 9 20 0x572ec5cc519723d4698a50b90b111c8290d0ce4d815ca320c25a3ac6c89e5b87a83950514cac8ac93d6ec2929691912d4c49a8688ac9ca5249aa4a25a4448c862a4a9e8989234157305ed31236524f52aa3148687d0c121c528eb0d55cc9329c2dc274679863ac25c4f44703292e3ac435314849b09b53c3545e8ac9310508ae9098648cb194f090986564829234ec4849892e26c8f07a90d26c4b4f913126a0f94f52d24a0d555d2130c26ccf17c48429482b1655c4d93b48458a621611e298b0225ab6852ac62464344d91924aac8195310cf26c7d052a7aa784e4ac8cf26a2c47293d4c49292221c1ca5890d26a1f248d3d07ca624349a93b484b913d09eb025649d90548449531098a429a85e9212925950d25a7594ea1829c9a9d658c6188c9ea5143443ac618b943430c444b954c52486a322a67a8618b92763d4f95645144943c4d15649a8ac8b93e456496878a725185c89516b28ca2a1a18b1f21a2a9ab214c8767c1b25e8989e24e4a98a4a5a5143c4a28a29722947a953344464618f11ea7284a49d1e22325c9f29e82f8870c590223c2dc43a367a82f8ac90e5dc5cd452e4294b99451ea9d82f8f12765153103d4b1126294568ac94521a5e885972538c93ac3d425cb928a15c8d869a522dc4ec858d316e5ada715911e9c90d30d2107a9832d65dcc596311214ea7a361ea4e90d252242a29314151f078a1a47c314588bd0ae0c926c5e8a533c2b4394a49212c4136648d509b2c4c11052f4a704d8be294bb4c426c4b826d3129c354a314558c4389e868a22a78908e51211ca8c90b564b91351aa0c115253962126568aa8cf2e411a908b10c1524bb0a70a762c338cf2f4f504b5492f41922b411cb914a4a53d12d2542f69896552c5248939454c2524949b39485ab24341361124b89a931285570a11ec15cbd0472b52130ce3)
(br 169
(k 9 19 0x994151f0f94b4555211211e22daa8939434484688c49e292826c4b45fa1ac587291e24211eac834c7b10d24a4d97eb989e8438b72ecb594547c38c4849293621a8fa8661871842c8315c6987b11f29cbf16e27a2dca314921a4d88f89ca7a4389e9252c456c2229c9332ec8fb06a7855d3d1214949c88fa1a38ca79730699062c4908972f54512f14950c9493d12121a544484a89ca3446c868a2229e29ead97a928868a2a4a2b6a185da7a42d1f564b910b2b647c4442f9061463f88d8a323c6987191f30c1154d49c929047a5a7c9214f4394a789695208f2c4d14941c620d0b2368f90e05b38c4349a91117c5248897e24aa1861a3e4b888825a86936a79430870d320d1f2dccd14316e1a207626c50c7f2ec4b4a305b93628d0d04d8bea78b98a921a3d94e1a20fa5e8b9a7a3143158b12517aad896a8624a53cc59431552865ea921e24d42f53925228696a1a5f9d602ecc30bb38c688be53c2eccf1a64386988d8a18a49520b67c85492a0ec8705890e319760fe46cc32fc46cad89a9d65b85d83543e5550d53442547d2ec87010ead843a3e5d8d362c46d4f12c1a2439d65386195b08729c46c258d12fc5cd4b20c30c30c831731a6544bb12d2a2718258c30be2f54318b52c8f04383448750c7c89092f2864cd552fc36e6ac5f11c1f4a712f16d4b446d3914210ea1ab615214e909c60bb50c8f26cf5)
(br 49
(k 8 15 0x9a93a052c8163cbd9eaaa89e91e17b23d4908f2aa584a2a4a28a988a4861a4a78861915176868538858eb176c584949d11e24a5f8cd5cc3ac2fccd16e41866888a624d829d3109d5544791b3165394a04e9767a90b2fc0a74c53b2368284a4bf33446c830b720a4347c8d110d19a5f84a5552629e936d1a9e26620c9d8a709d13b2fc1ca3e49d2924849b68c2320bf3d49d9f24e8a75bc1ca4849726c5e9862f65f84b0d642c2d91e0a48bb1265f88f5ec538ac83057b2929884299a16c594eb1264da1a1864ec30c20c609d62a25d88f5ecf150c63c5d8cb88694514e23c29c479ead194f46c232439315cca18c7a165ac0be3d49710e24c2f4bf04b29d4b05e90d2864d4c31251ea1ea9092926c4a4a1ada09d23c42c2fc7b1524b85899e24c5d84994e0c9162908648c12a4444d1093121162619ca4da62252a78888889822224a4909ca274cd5ece3)
(br 39
(br 199
(k 9 18 0x26cb91e23b4628bb035a762f64d8909352924b4eb3165381e44996e868728a285ba6233475a5209b2dc810b52725c8759e20c9514344a4a521a24c49c8a92e42c6a29551727c8949022c5211212e44a8bd05c8872c4a29a22521027a8b93e43b035ac67882e4b292d17a9884da8a262488a512d3ad0d1451493d4788258bd90e908699f225a51475a1ac585950d0f5262a28869722529d9ca53825a868669f215221a908f92e44b5311451727a8465290b91ea929313949b04292d085262a28a49723649b1451392e4f529c1ec518874ec4701eccd1d619c9b0fe21c498528bf1267a90d09b20d1b56c12a618909763440da21c908348b290a3d4cf26c17cbb11c18b0e52145f16321c4728c136618ce08e5f834458ce5131524908b1a164d8831464cc2624349b1eabd94b0871ea5d94e7180cc670259d614a3ac514f524c42cc593b2c63594e08d19c7b0eb21c4ec8d86b0f66781aca710624cd311b0953ac4ec470d620cc30950872b421ca504738c5f83d8d60d621ca72ec276238c306b0f65c829d3b21c4b4eb28d1f)
(k 8 15 0x949a2464869491314d49789d87a93611f1ec689229c8949b2272252b48d11352e4564689c62e22925a466a628685b85b8934c4438f50a74ec61a422b26c8a4a1a57caaa6205cabe9ca9e1a24348f9d6262b484d8ad1721721267597763417a868e34c45aa42cc8f205ca86262b98428d52f4204989c69094f090aaa41410a6a9ea7c88f8a796a9a826d7309b50c3d84ca3e1362e47a9762621725d9c66885b8b923e30c758a78eb1725e84d92686aa20f12a45e89b0bd152718a4a5223e0f52ece317e12626ca71112e494a421d64c44984d96e16e5c8bb0930964bc4c49b29e5385d9868685e826ca726421cbb16e689820932fc1722928693627a9d8f129c21a4d9c609497e4d8f61365b8b994330d630bf0bb23c29c529f211e09b3d45e91114ead8bf08f09b29d732e42925ca9e276242ada520833d429cb90b923c24ccd47cd3))
(k 9 17 0x434a188694e30c478e313609b38c498bd18623c8a85ea1a988455690f94f54f1350b74c4868c311f3e49d0bf05f91e2224d87594e1494f54f1e443852479242ac9722b64ec494868494d10989725e8c31e4455491312727cab21b221a9c8439c68281ecbf4bc13a5f8b73342fc478930bf26c678498eb1ea2e4a74858709916e2b45382626aa3e242718618ae20d210b14142c4c4a92a192f26a1363d45c87aa3e286619f22b24154f20447c47c9128617e618e30f553c1ec418912e42fc2e4a71767597a07f2ec438b70bb2e4484978b13ac2e42dd311ea4d8a78bf0a747c678f668aa21364d426d3112f27a1f221aac833a5e5c94e3d421ccd0869366193b07c9365b89d8869362dc9358c47c1aab9a7633e1f29da8656c2fc478b753c0ce9d94e07c9724a4470d11494a4672424d9a615b17e244668f616c29ce316e0bf1c629d5b0cd1ec930588cf4c44c4850b92842845b99a26249856d291c68887c933069494989ea4d85391f11f1ed3b08c92124a4a4889360bf38c7b30ce5)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 0 238 (0x20000000000000000000000000000200c000000000000000000000000001, 0x180e0090000000000000000000000000000) :=
(br 129
(br 140
(br 104
(k 9 22 0x24c2664dcab4142543a9052c442c21456a662a45899228a5345152d10a7c83b8931461aa1aa9594525c47cab95628a2fc6aa2e30e17e2b2a18a7956bb89987713329ca1aae2868b93629623eab85dd4f0bf15a1ca5aaaea2855a2e12b47ca19aa43a3a0ee2ae21d454ec2042fd452ca1663a85388597a1ec17e868ab24c67a0a272514608b50b3264438cf04990d25cbd053b4e13325c394a75dc3041d4bf21c25d5f2ac1d4bea2e8e84cca29562042fca2a622d4b49f210a4e44e99228a204a388f13a5f49ba7648829c1eca310eac8cf15609d1ee4ca821aa1463aaa23056527a1eea293248442cab10e33d590e4072a2925165364b105950d14f35453d450ab0f6b193b51cbd02c49d0e4f912528a1b4728b54743545146a9620d62ac2648f1465e8f901ca3aa820ea858a0a8a2564f48f933274679323e421cd50b31465e83a8a293a588ab5640d327426647c9d50467899a1612228a4e9f24c91d0d90b3514bd07523e6a88e94528e58821c8b9b255ad6258538ba8a70ab3951d0a74942f54517528a7b84899e0a32f4d912507d514b120404ea8a16642a822823a8a709d1ec990cf47423a5395614e484678d92f43dc5149d3e46a84588f1462744c8909aa1b24e5252c52302643895128c264a73946a8564a3214395392421332fc2747c94e2426784e962a28a191726e53d25324b911d14f08e94555ca7a3e4dcab05faca5d44a85fa8a10a4752d26429c10e4eaae15747cab0aba8a5c8a2a9e14d56423d234dc5145f456d594dca18565372cc24d5757c2cd172c424a518a28a32e44dc514bf24a559921461fc1594dc8f2865884d9261464f43f8ad9572be50c9d94f26e45cb113d24cb3354eb)
(br 71
(br 163
(k 8 16 0xd515e9d94f0d72824895928a5e825a579626286b93610b28254857962988a799e2ca54418a4cab24842f46b94550421c33d213542428a8488791465e9491165897210617a4ec6a95e24c35c9b09b10e6984593b33d430314bd0bd4cca09492e44b48a94512a4c8629b20b54dc5f51528a254b130c35c26428cbd04893256986121354af15214d30cac84ecc3264578619f25a8cf16418a588628a587b27a2c4bd35c4382629e9652425e9590b127a7c8ac93d1624c9721620b91462892111b2c4bd2bca709917a3e46a82665e9564ec8d96209d1b2589722b26789b84997a33c4dd7352c3bcb98265714dc2651f292618b092d1f23542e4618b15152105792633c6989b1332ac4e8d9414f5)
(k 9 18 0xcf06299e2acb11590ac94112ccf133204b91261724d8af0564b90d54eca1b0e4389d8cf69c33c9f02656531433cb11592e428a2e4cf3e42767a95915148c2e4811a72bcbd29c1742fc930b948c24c48ca713627634cc18bf63c34d0b13b4cc2710518a1dc9989d9690eea59230812d42c4b91464f8218a71ee24c8735c52c2e43588b2c63ad4323606b4b458a5a4149ea864849c820c359715ac12c409f299840b1e0a2a169293917217228a618bd4cd7d07b18f28a272be8d650d3b0d915217e588a8885a664ecbd24cd709709d8f533c4ed5b126a191b61c20c498a28f64ed2357c17a4f9411412c427cc303e93b30d5f0b13142f43065d55f1ee58a9a18a4cc5143d55126641462abe3dc1b282856cd95047b93e2be13e62a9a4085882d5252ea398f528658abe29c4ec56c1ad3b57cc50bcabe31457c9d4cc3545d4b518a808f705aa020b92f4b109114e4ccc50b93dc9f5642c4558628488e64f8588c557c7a8d7099abe75a469b84c5050eb534a08968a756429ca2a46090ab25149893333c970918872e4579ee4dd1f05a8b130c5c8a293216262858d4525a4842d97a15e26e17aa5859a867c83a87917a2fc990a29224c4c510e17a1ea6a85e9ee35c3583e5432fc354875ac4dcab12c5145f8d718a18615217ea296223e2aca297a26262ab21b23157d0b11526a8ba0d72f44e8d916a17e4c89898a2c49305d4d74cc5f857cb129a9b8a2a86266266a198a24a286a292d266858ad94514d4dca1a3e1252e4f72044dc6a89e966131514c514b2fc354eb0afa664f4d748d17))
(br 60
(br 106
(k 9 18 0x2864b94717726e619170c321c4d89e92d16a14324c85a7612628c28cc510626d470b12c6276608991f410248480892962a4890a9a24a4555111f28e96aee6b8549212a223e5889991726e47cc13ac116a389e889101264a383d90147c26481089304c314318647c870ada6e186a3861a6650c9b15710e30e9b9474ec2d44dc8591f3042cc6296275ab2056a8e96a6a61859ab24ec1dcaf12c35d230d70e24983a8c51264d8812644f48914f11f30c484d7159274f90c51212bcac887136548618b30712d4549d6c086287112d23e55d510ba8624b42669c8da48cac8be95927aa496222e40826c4989f2c48b8711025a826d0b12d3146791f2a48089e923062aae404930a8a72564b1a3e1362d50b09718615725c4c88135c35c9f15126d333051d06b9821822ae14626d332564dd511524b4b10b11fc0fa58a8e0a324c8906ba664e84a87f1122744c8a90598bd544b147c4ac418b312d264cf135182214ac9751752c4a889aa42275013d427a909510ef1361d5590972b212e8f93722e51c4185191f19e43851851224458909521592c450d0b26c4b03b88328c45a4627c159484cf1469a826d47058a2a22a9293556c2c53321633c27c67a1a47c26cc5204b9)
(br 134
(k 7 10 0x18a8e83497a1d64089f09095e678242429392f44749f0cf4d4214812e410b13e408af41418a5d551474204b297a09335c758a893e13e2f49117228982041122ac82f4911a43e8ac9362ca6b85a8629ca5d4314610ea0810ee4289f4ccc12724ad5147499)
(br 141
(k 8 14 0x2a252c25c96a8e0bd1ec45848c7b2cd6309bac62c6a398628e2ee162a39ae4d88f835d395dcaf01eeada9a8f858a6e1eea5a6226aaf8544d726209148cb12e44dc9a9492961354844ac6ba9627282a8e2f226a598bf57cf50b11a60f65e8c31772bc9e90507b2c5471866b8bb96633caf89317e3bd3b05f9f242c2d5892e2132b28b90599ae3d45a49e94e0d23e4224912bc364b92f43045ea9a1f24149899e2ca24a534b29220d21ae4c44d8da20a28e8a922b484d87d09135cb50b513b2fcf509b364364b92c54f)
(k 9 16 0x9887c95e08130cb107ba5648c8b9661866c8a39ae15e2c4b19a60c3264c50a793b143276ac830aea2567295126430d0529a1862d4598d70f5544f906b92633cac9ea5448a8c509aa2a4885a89998a3dca8a3a414991152f44142454d26a3d4d90a89ee24c4149a91d17a53829c9f0d742c618ea26235c1d4c3454154828f53644742a28e92635c14e4989142cc53042b450cb50b52cc5f9f240ac21495642b236845565525230f524a908bea8e0b625653c8f89f22c48d3d39539594909511ea16506b25d474545452515714e14ea3ab21384289e9ca3d428c5449745424242ab217e35d2512cbd15905e9175652520423e3d83da6227c90817ab092233c42c4f8cf22c75021690ac2314bd1a44383a89f0d2618454a71152b2678538a313e30c750cf2cc484598a33645d51f159314814d433c1d41d49f48c619511622c2272919592d25444297a1621462b24b862ac25e88709116a2a4cf0b097a348962a22a23a8a894e2a27b8c516240a3a5c84f430461a0a0e68b85aa8e14e2cc5fa464c8619020734143dc6c9022cc5a8c31724f861a9a18a095122618619822e47506c93e408538bf073182618f50c327c994d42fc2b24c49d28e13a8f84e902619f20bf17422d2317d30c564c51332d44c4ac93e0d748c988b29ea328544bf0b330c9d04d9821865a8c51eaa38968c31f25f45645655f2927a83ad2d15ab88628c316aa68a8877151315052044f448d252e4b1090b2a1863e94f0a69ae408b29354c414627cc309722c9d8a71cc4cc58845aa21165351f1127a825ca31162cc4f8e524414e9181ac9715127a53a8e12e9a89995126a408b293527cb92f537))))
(br 49
(br 155
(k 8 15 0x504973ac1149b4cc6a97e0ce2664b98628c4f825cc317e27c9184b89b51c51c8d8fe0eb262d58af875aa222e96a6612ea3b5a2b217e565510fa3ac98947286cb8ac8d728e9e9620c31162a4d708b1ac3b85a8b10733244e8bd28c0d6588519473249b05ca6a4f9b207d09d1ac28cd730c2c46a9821461466b9922f235cbf4045dca393b594be9592c435d050c14d42fc6b9f21ae3d86989a9822fc6c90213628e484d725652c242565472e428c2a2b29721b248a766481165c89951c6c9331ae4f4bd1592464d49f29c2becd94f0b9b0266cb195f35c29d1b0b952cf7)
(br 139
(k 6 10 0x498811aa2fcd713a5cc1ea5f83550b35c52caf50c35d33274bf13e2c44585f8d6a1861a8e17e7b97210105fa664e8499621025642fcc942c7ba8651c9b)
(br 163
(k 8 12 0x3bc5189315e53c4186193614f2e41464c93a46ca714504d93aa7877ac246d7913314e1062ca5b49aa565c85e8c33bc17a778c32fe5cc2045e8b297226c61a56b0825cbd19233c61a8a98852ca70c90b933c538a34ac192a797326c2b252d2b30d0d04b9060765384b93610d22c50467cc926caf50c25d3d2f46484d48129ab0890a8a12346cb11431862bc588a293d132539722ee2d4a2a1a12b2e4a30958419724b88b0b128c22caf09746c4d9ee1922f458864a8a17a8d943414d7)
(k 9 19 0x4cc504d713658c12e07342ca72e45f8564b926c2fc4d95e2d624aac94d51428a858b59726ba8648c8d822d43136b981d92b058a56678832361465c8faa58f646c858868a34ac0ecbf0cf20c4db4e34e4f84cc2bc2e49894e95895936c791b3dc19ed38a31361724f8ee25615e1161ec7d1365398b21c45424c9d97e10662d0b1360812fc5ca6633c52c26c41a662629d848d3146c4745929c2fc1069992329d0d0a290d52c8d89b3dd770a70a73dc4f8419361ee1ee4d88590e5fa8616217217a9e89593b1362468d9625385fa020991361fcbf1068585f92301b4bf3553b24c5c45185f93b2c49e89f4cc5dcb58b9a3663cf735d4f085a622b25f84c5431726b94b23609185ca760da8da2a162488b514613a8094e16228c29cd30b927c3384eca72fc47450cb921c2fca890535d0b14313e46c4552365c5dc4354b05cb1e95853a3628cf7123177216a199ea7b0e3162167785fa1a2664d8cb84a8998932bc3ac6b236418771793bc22a959331de8689b14314313a4ad0b060a862746b14b4341cd332fc970418bf1974ac7792e3384d820caf0b926d433dc1822c24f4b6b2eb58b5afe5ec584a295142ca784757f3ac4cc7b824a5c92e22c4989f42c17e4089326c19f2d662c9709720c49a161924d8bf1d6a2a861624842e458a664542e45885faea4844f88b42d2b07b11627c5183044597227c6b05fa861ac930bf05f8d6bfa8a9d86c8b11263dd2335d5f))))
(br 38
(br 192
(k 9 20 0x678c503dc4998a35467a6a4085aa8209b11255852cc52044383592635467a3a08b1f417e858cf24414b2046b2826b8729462bc9088e8d73dcbd056a6a15a17e9a8a34546290b1ca9a93d051a8227d1509ca82488b51d433c28c35c9ba429a8f75f41b4568f70752164cc6793d18a275351144d48a8504911d42057d1442d44f49159407530c62a6a0f7204cf56409f21c61a6a3483dc911022b45484848b29c22ca31150d748c9f09a9024b97a05f9120ea544579468a8cf152314d52e45645a8a908924c9a88e922808204568a913a9a82049f314204cf0b907327c4c4ab0ab4f42e4a713128c35cc32f430c5ea0a18a1565ea3a6c8a2817e48a36568244c317e5585a9aa1ee2442bccf18624c9d0358bf2446b97a0d52f4558b506b17a2742e97e548474ab09d30c6b8d31aa33c810750459022a4728b51222746b040a16274bf040a1633c5949aa3e438a28b50ea7b9727c82a4c505d04ea564dd610e24e48d92d394be80f65783d97217e758c35845e43dd3123e558a3a3615a2ac758910f612e618a70619ca484969469ba6a25a544909aa25a4c4a089aa721aa90a1a1aa13a5c88f8d504d8a72042826b912ba9461aa568c492229e56453cd760c3acb195927631e21abb88753c4e48d92215135c4b9430d54ed5f2fc2bc5c8894842bc564a184ba625c88d8ad0a32e45e9ae7ba2a15e0e617a1b4ab09b14e2ac811394349109a9315849d1351514c4ad414c9)
(br 181
(br 95
(k 8 16 0x2b62ae6b84b9525390b0c922422501055a3e4882e496a3e408ab83ba421b4b11524384cd5730e46cb08ada8a1f97f08faae50c434ab8339aa585331574e496945276bb89990d27a778c78b195747452c5251f2b650d770bb8ab2e545035a3e498af05b1771cc519ae7b82e41f88f90b5dca70ad90d5dc7703b8935dc3f84987e6b83e8a70ab2364d46aa3e50c274549ae438499773dd4f046ca296242c970c920c20c8586a8fe0fe619ae13a42ca3035d415449d95724c1ae2e46b1467b8c5956af86b96108147412c439aa0d65c8489452ad17)
(k 9 17 0xaf2624ec7592313121aab8a391d1452b2628aca1a15715e90a62958618ac98aaf84f8c315628c42c871212b2af8f762c51c2623d5211462c4aca56bf827c4b89a91d21c7b94714e958afa46b99171591623dc156324588b91f42f54512b1063acc502e4c55251b29c1565387720a27c244498538ee5897728e988ad92b10627d0d53c45d171d62bc5ca42414588872ee17c20c4ac8753c33c8b8d61721acf70970a734c4987a906a3a8612308125c648ee12e10517d571ee45cab0a91261cc25c5648e8b921c21c7728c1dcc305f1f2544ab3544847b8a31068684b87a95630cb184ba628d88b9222ee4b85f10e58c2e43dcbd182ab9562744c51b11d43451cc317728e518d610526a8d8eb26218a2f51d16253a3e17a1067b94714e5e88746c46cb111b1466187b93e2748294911b3657d26a26a5c882ad20c346d15204454a888324c17f51caf91723e3594f11b20c13a51a56d3828c8e97214d274b120a13a9e861a36c582c49716a2a42445497a0b95d42c4870b90b922cf727c27c1cc6996253834cb124d450314b928c548a0a96414808c1047ca321c578930b627cb135425c2a4930b927c354649461eeba8ab8359ee5cc51a960a730505434d705485396227c544a315e5e85a9aa14e1162bcd50a39aa5586b93e07d3d46b962608578a38a710e558d732434c5648593e12e1ac47d4708729cab09f2b2474112a889c8ea6a8bd28cb9042d5728c4589d23e116a387f0ce23e4ec8730cef))
(br 214
(k 9 17 0x6b62d2b1570b151cef18a25645cbf11545440a8618a918a1a6a4f4b90b914351c8b8a38fa5784558b1752ee56c25cd530d1f08a9412e44e8b515286830ce525a1125a85c8b11024e8a74dc4942e5150c330413a6189aac2434e52d2488c9584548c12d21cc47cb4956156d485592223e1523e96946c304584c92b28689c8e523e2864d4a08c54541229a8fa2a222aa093926a8688f98b4f4b953c53c959370bf0ee29cc5062a6a4f4b911b07d3bc3bcd515f4dd790b926e0751025c94ea1a7630e50c9d85894e13947c5f94314e266afaee2b24384589d1595446083b93527a23ea08d51625caae0ab04899282aee0d61025fabe0a91dc4d9aa0a31dc5dc8130d3711f0c94dd173ac4ac99825cbf14f2b256c7d13b2ee77af21590fa3553317d4ec5652b26aab8be8ab906152a789b0b12fd430bf13350d1704389b50c538a18d6a38998be90162c30cd928e9b89187c88b5644e451d690bd565371262864dc9d1752ca564d513529a8da3e7a8a193b1515049e9352d24e42be1ca5ca56152778628b953c182ab85f972102af91750d6102e54f23e5cc7d2be5e423eab8a7a5629e998a7a9625aafb1655853c55d1f0bf50cc10c12a4d50e51692a49c8175544bea664088fa4607baa29992660a1a8e826d571de53c53cf722e2ea23e728aca7a454b90454b92662b2b49390f725655a9e0c14545449d272a384da2ebe8958a714f5dc4749694d52c2a24e4c918282882a420a89022ac9112b286578408c526c29e8e9727b8539771b2778b9905102242a68b4a6aa384da2eb086485c87b92210260a9e1562f46786498a081474a6941305571772ae548548c517a136608648bd152578519861365ca8e86856c7ba3e29ebb93b17752d1b0b90c52c4364534ba9622b4c30b9162558758910a320a4d8729861ca594ab8a72acc91651de29cbd4dd31)
(k 9 18 0x256282b2848abe2c29a81eec59565f421cd521aac89693d236156828b151ca0ab69b84710e17c5394610e2ac5197e0c9504b29ee2c44d44d51f4f42fc9e89e9430998d68ab161474547d1374d44d59d0c5a2a5d44593547c3248a9353142f4648519213549aa1aac97226a26aa49471375044dd3d1372561514dc9598a26ebc8bc84fa6e7789ba3e24218a9ba1aac88f8aba5658c2fd5f0bf45c27ca089ea2e2caafa6ec582b699ab221a242828a3aca9baee6184e86198215a0a590664905244ab18a08308315a26e4f8d628c912f43149a95213d244b10a3a563bc8f91723657841442cc91f22c49109146c558588649569b94e26a1169084d5575d44349a89f175204a3085a2a7b8729512d24e4baaca1f214e5ea7a0ea589729888d90d1472824f4365352e42e5690b29724344356916946c910458968f66a89c93d46ca088da462369aac628e5448686aad21aab2899afa0915951b1332725caee2ca54452c918a7a6a5050d16329e8da626b8538971522ca5642e5351573549f13521c21d1f15914f48c82aee21612e9985fa464ad5f0c91055642fd5f4dc35c9ba2e758ab91709a93a1312acc1095aa25e9435f4564b28a7a3e4e42fc4fa864d4b90bf0fa17ea1853a0ab084f8c106b1621d68f98634c50455d1f1de5587797a15653858855a3e50cbf4dc4d4a38b113527282a360bf3e4274b10bf07d2bc2fcab13a608a197216247ca9354f50c50bf2b45e8859520ab94f62cbf0834ac7786094e14f30477afa5589985391f09f15f1ad2b5645444cd595f43953d0d716129c5fa461ae2fd390bf4d4b90678bf2a42e4619ca175205510a92f420a6b8771432465385386b1eea585597e60a1a03b86b9125898221c4cca90b14b425cbf3551d))))
(br 27
(br 192
(k 9 17 0x1921721aa519021aa3e8892020752e4f905249926a1544095a0a3264c50611022766a9461cc5381546a9461464b9022bc890f7264c90ad2f4102568518ea1aa3e84f8448c913e2f45dc7b8d714e51c8128c2049b0d517a20497154b94540eab08648993147a8414510c216446c5d102154ad24a17a0eac685d0b918a2a85590d0554d4c94e446c4142fc82a363e8598ba10552433cbd26a5682fc7d0812b42e90534c102314559321325c8539923e4f75143dc2645e9412b42049e8f711f5641ac5044f9ee33c3dc892f4b90c34142648298a17a2ac2e82725e9723a82e90264a2a4885684b91d2f42f4c30893144d45e97226a324618ab1352e45680fe599560fe5689713e0aa5197a489b20bd46c29c2245595a7c830c99204204c5051a62102618bd03a9865585595e648488558b314e27c4d9ee5d40f93dc9111227c858c552c0aa17e3a922ac82b4910af1363aa7a1224389891f11242ca38a70bf1acac8154913140d65e8fa51829c7d0c22ca4492e5c9ca13609b14e648cf0d5262514c504d9922cc6288943413640887202224bf17d24a2ccab17409b204c919e1325f95a15a354b90831022246297a18a16625c4389f23e33c53a8a2246c85e8c917e5585589f1929b8185050928681c42497a5c8fa5482f4990993e42c28e8990a29ea7c89591f11f2fcc31474ec5147b9ae11f2644fa6e3ac81021c990bf34c28d3716158c8127a145474f712404f166a08919f24c84b89920429c5999e18a1d4408a719e28643a6a1154d47b8991f24f97209b1372cc959862f26987d06b1665e9561020d254a1a22a1d447c890d32c64b50b19e13227d01354b5)
(br 203
(br 141
(k 6 10 0x5385e94b58d470912ac832fcb90cf28e5395651c418a72bc2449305921d4f09b96647c47cbf1ae6188f859491282a7862a6e25d3109aa6e2f247c6b90551c5e44d4b357cf5)
(br 106
(k 7 14 0x3ac5c966225150b10f66087a85f8b31d6609261264284184997e21c5996a12125cad0b10ee2cc498eb2bc558ad86b85cab621c7b2562ac2c4eb27d512665a4969390c217e2bc618eb454a5860a7a2d420c5f86116a4389185fa664dc305394149905c8a8a2a16222a5c9021ae448aa2824847a90a0c93ad2d0eb1ae2e4b512b28e579461d621c418b9166162908589ae28ca9)
(k 9 18 0x6790e1ae7ba8625aaf8474bf1862be5dca313e9985489914e33c4f82a8f728c43a4614342c4f85fa662cc7ba2e10e4846194b51c45c29c3e826a9997e48ca3906a786b16607f48d7308708751cef15907d3dc6184b86490e1eea7b162cd2b2ac27c5e85ea9e3bc35c3585690e2d43dca315b1d65f8538ef17e5589185592b474a091f286a8902398166358851b25582c559182408558588c327251c4e4ab2ca4d4910c31eca5a6226a3e862931256398af858a46246648608a95649a9173ac0b11ac8f9461625f8a394e27c1ac5f87294e559ea9b8678ab13230c5986489129c1024e5753245e8f92b22a9470c90774dc8f94708925c1eca707b1562f9ca23e51caf28c214324750690ea7c88a92526a34c8112507d2b28a9352f5210d909c9225d51d1594943d5210ac902282564891322b248a2a588564a311f1de2625385389735cbd06b8518d6af8cf22e3b857c8f9171ac588a32cd3d11521611242cbd0bd29c2bc4b96222a42c7299212e0d68f9862ae45c9b8a92acbf098963192a089ead645c2ca9889948c26248d6526618a9291f11524aa18afa6e2c6454678ab2a29eab208116220cb309929c564af12b27c2fc9589f2ad1d3dc48c55d2b06b17e27d431431b21f51707715e25c30c8115928c54a3e4397218a24c5589893e33c4745485f95e3ac618cf07b9662fc398a30b3146618a89d6629321ca102549120a58d628c474f7264b511d0c306b2acbf05fa6222aa897a2a22f4a31314d42ee5f94b5042664c51d08119e27d413dc21440a425c84743d935264474ab1512f49085784c94e14e5589f0b315e62a0a2161662ad1d0ab504bf02fca091f28e3dc9115e35c75aa217c933043dc2e4e50f70a73949c92222a0ee7295e22aba92d057a2a908224af30435ca93250d)))
(k 9 18 0x8288717e45c48453cbf5dc35c42cbf57c2fc958a896635cf71051ee21c518c351c1d65384aca71cc52c2fd3b1751ccacaa2958a7ac6ab97f143091a9e4cc29d4320477aee1ae2e662c6294320459abe1a610256cbf1668b8256678871deab85455735c3ac3584390653835c97166af859a2e3281cca70a71ae1fcb305b27c438bf8bf94f35c933dc25c21ca70629a620c61902a3a8a03594e8e8599ae2d44f83981aca73144f8539462d44b41665f9826b9321053044b851cd729c16c9f09128cbd09913e28ca398614e1826b8c33242be51c49b262c648862afa19e3e95215126429cc113e30ceb43457c8f85194f3dc438cf14e186a3855ca38b618627d2114e3dc5fab60cf50d4b04190e3dc1dc5dc830be5185194e11714e2a26490621c6197e858544579921824c85193e7584845497a29c488a310e1466186085984897a23e3b8962ae4cca191f4d424472a2e2964f5471591514748b8f90bf5049a9024c82043b93217a518ea0d221c4283a9460e5244813246b04c9220ce1f43a8810aa1c5510991cc2f42a8734e425d2114924220461097139244d92c4b9020d1f24c47c990a914f17e3baee0875dca313e26656c9596325c5dcef0bf0b353c6084b89594624c28c8347c12e2fc4f8cf4ac75b160ee23e4bab658d5704193335c1066ba16af820cbf15e12e5982d93e8b85c8c31de35ca5a8e6a87b85783994e2ee498f70b31066ba9e29eaf8ad94f08335c958c351d1b0bf1333dcab8a709ea46a79471de14e4548097f11d17e5fc579ee262a395f4acab)))
(br 181
(k 9 19 0x53d0514f52c9692110b2fc2fc8726625a5457712d2668b8bb94f3dc454988f551c35c5f9861de53c51d2b12311f4cc9595f0b15251f2824f46c89e92627a8b93355c65c0d6cba5645c598ef25c2661f4bf0734ac53cb310e2bcf762c1664cca78f714e4c52b1debe95623a3dc4e5651b21ca3dd152422429a87b97e2862429a91521c27a2cd15272075504e51650ea5e8448cf1ee1229e9f20ea364565152042ac17d1524264828ce52ea5a4505570629161d4519330d69ca3ac583a9391f25881aca08619824c8bd15611627d210ad90b266ab94729e29e51caf0c5394a309e9ae25653c9ca3a484f708b139244484d92c57d2e40c535c9319e11635c3dc6b1065385a93e12612e588a7106314bf0bf3ac2625e84b855c97324d70b134c4849f0a733c58c6996a15756c998a71ee5f8e61731deab8399ae51cc306c97a18a5884899e162568778b130c1de498d31865a8ca0d71431de35a964f4122698d92c427d210489622625397e2561431cca70a194e4386b93e2fcf72e445c9589892b28ea78959de55a8a09f55c2cc5f8a304b1263b8a794e13239a3a146a389c9410734cc2cca7a962829082f94f28c28c558398ab29cbf2e42ac29cc51721062acbf0c124c2549f3ac2ac5189f30c106538a308f9462ccc30a91462f4599262964f85e8a916a13e498b3099a96539473dc2645986194624cbf35d0d13b23e42c1cc4182394624c548ab29e23e1a64997e2164ac4993b3bc8702faee484b192e22a33c8593357c22a2e42e4971542c4b510a2a425c498c53044ed6312b22d5715b266106858908eb47d170c323e2861868f9ea28647caf51c25c618b30832bc3148b15218a2c4438a8a3e5182c4b310a10a5f83e9464985888b10e4f9ae6a8116a59ae0b33dc498cf0cf20a2564394e10e3dd7753c17f1acd70d74ad470f506b106a39311312ee51d5b2c615e2fc6b841ae6a7a3e25651c514f757d1b)
(k 9 17 0x3245f829cd92f42f4265352d43644f84c867a5a5a84c94e1f25f83dcd717e29c6189113664a8a17e1321f27b96a2f42f5251252a4126364b50c917e2d467952ba85f8679521ee8a8459925682d5591592a46c9b23d4314a91d6166314c34d4365050ad0c5244514969520d64c4a3186648728610ea1ee62872aa28e84484496a1d4a89f2b086295b28e5443144f8d616a3a85a8c917a6c835c489923e44f8b517a5386b8f913e7ba6e4082644d4a933c2444997e3141ea448389320e624c599221ae6c97a18a3644498615226c10e6b94e30c484af0538829152bc3b244c904b9ae1ae21ca71663d43249b08b12225cc32051b0cf091165314224af0c51526b99227c4dcc309102518a5497a17a5aa1a1020f9244549592fc24c9b94714e5e8418c33642a4d307b8fa1152246ca3e1ee868759261b2358a70d914724d3132445420d0b2023dc498a711f364b52ac0578e28a8518951844b43889b15e34cb518a4c92104aa422d44c9f20af45451830a426481849307742c678c52a4d50c51f21ca116395411524841ac988a310629c29d4318a5e83887d05b31559061282484d551c19e3889106b14e314438fa11614e488484519ae29c485171754dc9f0af16a20c871d41d4244e50911846288a8611c421cb5265350750f617e5588a8e526435c9f0f748428a8f8d721c2f44c8f711229ca348c1754849a8d51844949a9452d41849104fa6a244514bd1352d4d910b1ee728309120489ca358b51aa628564910550e67b87b92e1a63dcb50538aa394a345481055145081154628e51843145845527245491324b9))))))))
(br 124
(br 143
(br 133
(k 7 14 0x9e96329e14730d1b08da6a58c4d569155484545312e429a5593d25a17e51d1b334504aa9ae2b20c35dd2d1515b44b56329e2e4d504b4832945f9522b4588b697a29c3985e9166b963083122ac94f0bf27a4c41aeaaa425c843896851aee45cbf0e633c29455c832ac20c8b33553)
(k 9 21 0x23a7293d2423dc83246439225f8438be558972b616b10e55cab1ac0be55916c581cac5a3a41496955204156c594723c4149685ca7a4e82c6ac92308f4ccab13210569cbbab69b82aa66a423d44c4911b28d8aa890a4a4749ba8620a2742bd2d0a88af3d5213542ac62c14c8b11c2ac832e650c50d5b1731ec5051b54c4aca98b30214f519a5589d2aa1aa9589093d199554b90ab20aa98418d74742e44e8e51ed515ec35435446c970408a54744f454d411027a95615b54c458909532ac8da0a2362365faaa14f475235440c599a558c598646c102344ab28e29462d1b3d46baa21771ea5355156d371fc33456c2cd2b1167a84dd2129a28246ccd2924f46b89b85ea362ad390f52e56d08d8ab4e4a694924ab186686a87aa369ca9e2728e826e66a0a13d4154f0a0855ad682852a5e51cf513d0a51472f4f516d2bcaa9751ca9c8a685e8cd28224c529473d52109f8d114a2fc1accd2ad1d0cd13a504b95448d1213321513549d19a11630c5c8bf0af56c55cab54c2acb1a6e0d93d4669312428d84a8618d52b446c46ca51aa4dcbf0a513730cab0c30bf46cb30d52d44dc20cab166668fe0cf15e8d86c859a6e6689c9862362fcb50a89014e43d52114f2d4d515125a5049b99915116a8d93a12e4dcb9173055906b591b0f726ead9431511ee2acab8d75ed531542722fcd515327454cab09d2e43d53713715e2e4cd0f52423651b2353505054362c3349099e08312f2ae4c4bf04d2da1954d14f23ca0b164fcab0cd1724b49d1210a7a7ec4841a6a26a26a90890a821069f92d22c3d85fab60d74948e81ed554c41063d8ab4d42ac4187b1aea0af61ae20d4354c1632ac5cada0f628d5b06b1166b81ed5b4d5370911ea1ee5c84b8b31266b9aa14d4c4a38a39ea1aa33c7a8438af2fd6d17210e1b298a6a26e4b43b8aa90e1229a8bba422bccd46ca9))
(br 139
(k 9 18 0x3642a5011361362668085c89b21630c57a4a3162bc2e4cd09b30d3d016c4f93624c5788361cb99234c55b04d899a0249426d3156c8f05f0fe0a52e451cb10b93546493605f2cc930294b9514ba9694f48092128e4d8bd0f72cc970b909899a4d8599aa4f80f552cb362c4382d8972424d91ea18a18d306b26c2744d8ab1fc56ca196124c262a294904d84794a2864ea8a4c52509fa62554a493d4b50b0b31534c41569889b5cc2169e89b5544c54313128647427aa1a8a9281365ca4a0a542c4da62ad9ee1734f42a4b9a622be5cd21098a42186a2ab64e5012fc30c334988c356c4b4166af896945272ac9232c457cd94f43d41aaa293d27252852ac62c6668a695b5642d44fa8618604fb164dab22fcd31452aa64a022c62c68d94b51c30c2427a89e9625149893699a6e2620f651cad8a38a3a6e4d96213d286494988a3a6e1374855b2c47f090890ada26e9c91d4f489056ca1962a296124c186272599370b350c7f11a17a2cca93641861265f8b11374f54517558c14a9ba72286a58a2a3a0fe28e17e3255f1e4a188b15217e698af485010a995f26e4d8afa862be26ca1ab613e30d4b4cc2862fa9e8bdabe909692c652c51490a8228a28a98a5a1b2484968bb95f51414a5fca197ea9a4a13e5153342cd7)
(br 141
(k 8 15 0x5dc9582fd011a624a858cf2a22623645dd01216126678eebca464a95109b246588989624bccf34c2444c5010c9554bf13125e5a50b125414a753c17329e8090e4ad3f0ad9252cc2950157c4c4b98404a8b2e9584ac98a02c39770b98bf40485a5e4b82fd452764d4bf84bc2955b1364d4b317e98842c8114a0ce48945156a88930a8b1e5f8594911b254a625b42945f8599025555f53c56c54419a4795231e5f8c7936a784d94f4bc17e8e8cd12d53c9d89b57d0102cd512aa5042ad2f2d6a79354acf70aa88f40456ca7155052a5a19aa2a024e54f15529e0b534c5e94e2aa4852b3d5470b315229c335350c195b136af9860a29554846697d57d010910a7306a284c491096b06a29625a42cc2b4b114e9085383f9352cc4d8539920a51dcc336551131131294295352be1561a2598594a52fcb68b90b90a55555f5149d8294b31352accd3dc26c2aa264a72945c8cd0a2a022024d89d08f2c4c351d37)
(br 142
(k 8 14 0x3346b86ba662fc26449aa230c5380e634c4196b53c4594e1024d87b8a72666b855d3114b3dc9e9012fd530c58d6538bf2aea182d543162a78a1a562f419a26cb10bd2a448ca70a92fcd709aaae6184fcd70a71362fc2fcd750c35c53cf70d72aa50d574ac7305a9ee2a2589332042d6524b0a560a555c538484a51367ba7a1b26885443dd574ac8120259a8a2464bc998668bd13f2fd310d60bf17d26c699ee25c4bcaf94f17e2ae53cf762c4c4a794e958a58f70528a592b3347f17ea784acf716224d570979a25386c8959ee919665583953d1462fc9085489e9ca34d2f14506b0912fc5986994e26ce51310469ae5653d2866684689b2869989e92f15155c99a425889a8a714326229e539354ac2a4b333c2765f8aa8d6246598909ae1ca2a44ed210bf26d310cd28a48429419a388911442e64289119c19c8d0912fc14a38ab2a88aa9212a44fc5554f26d2b3dcb9)
(br 144
(k 9 16 0xaa885b2e60c555790d556c564b315320c53a865cc5589d97e2c291aa21455345452326628aac8a295542d2b0d7276262918a889da7a56c2e452a16a18a28858d75349193b4ad7513d13648c11e6989b13b29d431435cc55430d4513d0a7554a2972136514d54ac54c204a185e8c9186b0a625dc5d457a7617a4f42f4f5354256548b119230d4513127a2c4b935d4702e4972da1427a93b13d62c59a560ee2025f9555dc12e26cf51aa54c12542c7a94725c42ca3a765c8cd28aa18ba95516613e2024f4b350ca88cb97eab89d89da7a48c4ed331452764489e8a2912a1850d3d0c3584d91431b24ccf50b6a169584794507b3545985297e1361ccc9404d757c50c16a5fa8a1929885990223c4ac9e9453544acab0d511e2acaf10b26248ca3806b2257750cab92328eac89e8afa4a9d8a28aa9255649da565c869850ca08b1564b90bf4c49586aa8e4d82ae98ac228e5c8a18b31622fc5ca8a2664ed531435fc17e54c584c94c46a9251412865caee0295454f5431434042b692a76af9ae7b88090b1432ae4ecb30ee20212e8585c9ee4cca994726c14a2e54315e3d49d94e0af972cb84c5512aa33c858a8b2eab82fa529555149d8a2ae67b85d4b9262515474ad2f09687957ca18a28a286688b12d1e5b11c43d49d95aa886d1470a51363246baa25383c8415512c40f5544a396250d2d4cc3344d45288d09b324514b15445a8a39512f43242d4a51363c8ac8ce89aab2a89866c85149e9250a5544b134c1860619eaaa9351e4a1b3226a26c295434b44d450d2d61c2144d4ad1332be354a55443d4a293b155186ac85aa6a69a0215b15562c3544f9364c4302ac85e8b1102a294149457ca2a761925656d27a5c85b41dc4dabe23c57cb351417ebca764cc2fc69a62528295531472bead8598f61455452b0bf26c6042e2c698157cc39794ecd73dd37)
(k 9 16 0x14308714529d4f0b4a9e2eea292d2fc2c45f97714b047a8a5895214a4e8528c315f324d90bf4b4d70e526235c5645dcada9663d450d74cc35d3b072972514988a29ae16a52a9e7b89895517e14529c5fa869780d75f5572ae6192f17e2ad690b92aa2fd614ec559595453513d1aea2866abe29e61c9795f27e2ad410f70f7515250ab1ae28e35d454b40c35145ca8e136998ab06994e28a5599117e2a2aa8aab0e14e2ad3353c29ea2a7e28e96a62958678688ab19e32426eaf95927e619b228623c33d3f13d4dc1ae9b9ee4cc1367b9aa26655a728281fce50914149593925a0a74dca792b106106172519aea382a22fcb11569892615135c9b83d94e1ae9aa6629e4b495835c5382fd0528a28aba962a88a94c49a8549354949d1351ae0cd4ec5b4d70cd525370b31354dd4115b26a4e4c58ab1351a6544a3a5612b35c5a8b9525450a34b429c668668a74dc1c4a28a912b1fcb316128a4dcd71a22a22aca2855a6e5f84dcbf34c152aa9450a534cb94c428a4dc4ecd757c2a4b926a0bf35c29cb90bf4c4d3494f713715126a5385482a4c928cd714524c2f49f0a8a624943347f05193e9a96619a15298853a6e53cab3643d46680b35153757c5c93919a468bf26e26e9d94a53c438af2622e55128e2622a22e48d29c2be4684697e0fe26e5384e97e4fd5119a2e4d70e526e35c2e49baa229c2ccd94d415e24c1ed5f35c558afa5629e538588a751c0fe5f8a74dcd34f523))))))
(br 128
(br 141
(br 118
(k 8 13 0x9728e5a9391514749894e2629b8488f52cc4dc9585aa5a2d4c329a50428257a9e25a8eaea4a8244c5192a281366192a474a2b0611d28a4d8a71661ea8f81ecc51362848f88f53c11e2cd5f0c34e53714b1651b5312c41ac0fe9b93618753c3153729c13661a5622e1524b92b16119726d372a259a5e09b8da1a696ad22644884a8ba9324dcb51662d2a28a39371669c8b4aa29e89885154756c25ca3a562628b85496628e538988619ea4ec325514dd21)
(k 9 17 0x4ca820a126c23c5799a14534c4b9ae1a64dd3b2c451435c1b49b2c4504368d7234c30628d32bc61830c950f63449b35421c6b89c93f2fc47d2b02a4832fcbba9e57c2fcaf8359567b8474bf2b64c5170cd1ae282618cf11f26e1a630cd725612e4ac6b866a6e26e629361ea909621a6314688368871624849b12b0a135c8b3554712c30c52ca492b0ad53c618d74742d4488ad0b5284d5059a5e4ac6b93b15123a57cc31493d49913b1ae3d466a9a2be4ac26c95a5e06794e3987713914e3f88b11e27255a9e29a57d372c41426185057929a4f4c32da5149d8f518ab486185f4d726d390b517957c6285aada3d5492c42d45686b9622ac419aa16a1ae2d4b12763d49951c30c6684ecbf14e1864585388f2ac57c9d8c52ccb11410d32166b93217e53c958589ae1325dc4394e30d1d0b115647c598599ae6aad62e8ad9170af2622fc6a91d26c2fd8b08f0c797e2ac2345fabe20cf71771dc23c8753c5dc21cbb92d17e2ee9da3a4bca394e29a23abf9172cc05fa9e34d412bc354f5162242234cd47c93096a425149e8122a28cd254b88272a2b46624429522722d44e4d95545a454a5a12a9e84c8791692a4aa9510854b50d594122468225211226189093613730ca89b209da72599a21868584b8909a22bca914b35c2626c8a9122484cd0a90f25a4284588a91fc2a4d93154d13d1695141ea3ca4218a2fa5a93b14d28a4ec9131209b6256d18d54539354314678cd0549362be39858a9e5f8668af97e4fc8308b96a1567b96610e25c2d2a894e4fcafa562e652c5146c8b525aa793b27e6ba3a5284d84a84aa426b8cd095554528a79b229e3341164d8cd5149d86b12d20c95abe186514534b4a623f85387b94b1626b8459861691b4af16509b2a4bf31422e29cbf0c319a8f93b0aa94529ca0a9e14f5d49694b11748452d472824ecd742c4b4242458ab5148a857a8214d22cb2a6224226cd1544c9))
(br 134
(br 142
(k 8 16 0x2fc628a883397e28c314f7544990c51a4514890c35249103088512545264498a51591792b24c8ea1c4564d1157244b51790b55642d4991e422ca88895a4294978ac8892d5210910d212224c791ae0852fc4989f0d72d4619126684bd4919a5d4a881a4c509f09b29e498ab2140d66291a255690914d45542153f2c22ea9a92f14325ec4949264c101c85d27c27c690f61662bccf0f70d25581aeb49450cca512606792a348f70694848b28231250412a358d26684bcd4975514458c1264a9)
(k 9 15 0x1454bc565390ad93730c54875982768534eb14530c8d1aa0a535ca694710b4c44c54304dae6978aca6e648315791525a45f8cf5143145f94a30d350429122a42fc99624528eb1829a9392d2099595891a43122ca4c94a3a89794318a186294508794d5710a28a39864c8a95041464d8bf0cd4dc15ea794e0a93354513714e28a4c94a1162fcc30909361365f8a095e2da5189b94e6b992968528668ed29a4d4334a558c4dca130c9a8669920ee4c84e8cd2955902ad413254f0c519e2fc6185a8b317e324ab06794a45856ca52162aca099aa286997312e22c08ea38bf12e558cd2bc0ae358ad9862942d61665f8d6498324548d62587b9752423d832461ad64585f85fa6a5050b35c186a68468994d44d46bb1e1ae528ab93756426eacaee14618aac92119aa382a4559772fc4685f986335413ad1f05f9590c34bc9907594526451c5f9862926ba6a25e28e6b855a9e6a829cc112f30c26caf17e2acc9454324514484c913228e8a8b55644589f05f2ac598a3986a28a28e65282fc5f04bab24dcc31455a4910b4a8e2b25446193f2b655d4526c51d4f1470a712f62457c41a8e11634c5199e2ac4f867841a8e29ca553caf0a2ab22a451cb6890ab2514548a50ee55c9b9926685345f8a90f7334a528227276828c7ba5e136ab85294e15cc90274ab324294a918a19260a8e1662846699e159192a39869883445f91a29e51c59559264345410c3a6a5341ad4730c3049f3ad2b))
(br 138
(k 9 16 0xa09320932645d42c8469821e45886292f256324995f415e1e460afa18625e5f4eb2641d64cab29a93a058ab2ad94719226622ead8192afab621ca7a761924d97e09b27d4305fab65ac4ea3e07b1434ec7309d3aca70c319a3145f850d8718a57c5f96247aa617e1ee2d66993f2c43dc256b59a65449f86cafa8e8244b51b29a82d4991861324f8a717e23415a5f9925acaf9a613b1b56906ba72be8c9063664b193f2c473166192132618930d227c265351222b2588891352349d05f9621ee4c91ea289583585f30c4782c52b33412a698b526a54466a3e30426c4a95111a1329a97e1634bc9f91f2cc1b44d47f324ab02fd590b34ec4bc9d9474ac1354e4a39415cd1f30ca784887bab20f72fc478b34ec2cc7b0bf2ac4bc9993657826a5f98626a488c9162a282864d8b31564ac2655123eac93b0b323e27ca18ab106b589d81dc7d4ac5451f28613259a6a29e47ca19268e845c9093528ead8a192114f4d4a3a760f65144853b324324a394117d4749b35cd5)
(br 142
(k 9 17 0x47cad13615215a6693e35c1ae4986b8d326c4b96213e0d66b89709347c106529365a852869ad6344a70439da4ec4889a95229424ccd0ad544bf11f22e1b2ab98604f93514c4d9595fc2666b89d94e34c5fa9e0fe2162c4d709eaae4b4a710b11667a861165ac16a418cd42d1f0a516215a1225f8d234429c294c30a52fc564b52242d423e5a8d625c618852642b46184f96a29cd95147306b22e13d52c65c5f8f705d1ad2f27eb989f90625e5383e85fa62a7828a5fa5e54c57d3313153c9b0a730e3dca793f4ac27e858335532c64b44595217e2a5450c14d469821cd114e27e59aa28f9561120bf3149594323e4881c44d8b32644ec89193564b504c8688688b23a84d4995f4b5116ba8314915ac52893264515352b21842fc711a51e46882acd1225510915a41435f55915722c5245cc429320eac4889544564265331222d4544999122f6635496643144f4d70974cc9792b5a4c114b26a0acb323c841a92a187715513b2ccbf04bab22b2a18b31ee9582c424d491e4d7484d5)
(br 139
(k 9 16 0x17cc51a23245f88b027ced30426c599452c42c4c50912fc11e4f8bf29426c4dcab32531052834d375648fa7226e47d4d0b55044dd210b50ee2965855923e2725fa6a26e2b42953d2aa3244dd354c42cc324bf16211f17cad89aa6e192beaea15f4dc8f93558c47cd309aa965fc4d88f8b362c8b514c305f8ab0ab47cc32bc9a8ab304a289a9452b4548af0c12c4304b31351822cc5488f91a6c84d89e8b130426ca52d44d4a48a4a421825994535427a59859a426881ac5149b956c989b8be2624d4a904926c3a97e7a851d4114747c505372421375342aca99374f429a98a8a08b53521294136a9847d69282a28a2ab61435145289d2cc11e514a1a822b2a68aca7a9b96217e54c9b85f9372acc9334121294294b128251c64aa64d411219a58a9a1434c56513d5f451d4113d264468a58bf14a9a8c95142b69a8618bf0c323c27d352944d5410a92c42424da8e0e664a6e12611a9a8c0945264588b894a0a52a5310a0af61ccc927426c4597d27a52430d4528214a9086093917e485350c50a530c5a8b151c514c9354d7)
(br 144
(k 9 16 0x5147a89c97556416a4fa6a19a4689a8469126486185a8c125c5387b0eb2346489f3b426a3d42c5455c41164f4c126a514ed0b1534650518ed13623461830d5b1ea3ad354dd6114513635d5313b1ae5395b17e4cd570f715e162324d726609a9aea9ab626a5f93b57c30d2b052aa62a6588ed26a8f88f92b4bc2b450caf94a2a60a52fd3514e50c4d99227c26c325352341426189b16a15a4686093e112529da1590ed4b55327634cb14dc7311f26e534af8528af9ea4f43dd4515f28aa69622c24dca291a15347c2c42c4b514a27c4ecbf4dced23c2cc1423d426d3151d2b16b28e28e9a94d0aca8ea2a3e57c324579ee19228a1827aabe2a2ac82fd591529a85389b11e11e769a69b9560b32945f93726a26e1352842854d5644ad8b0aaab264986050a564dcc30b34f59514723e4dcaa89da6ac08a68ada6e4ed770c91422d49b0324852945a8b15143243054d1354ec2953d0b1514d706ba8e286958a3a3e13e162a3a6e2fa2729b94328e4ad5f12b2f6166a195128a978a1a760c1565353d4d5)
(k 9 16 0x4f45453117d4d4968a784b93a2a2aba8a1872ae4e8e617b4c4c393f2be25c5395627a6a8859512722723dc96a9a216ac8544bb90ea0850461a6a5444d4f515133454466a621514c49f8ab5cc2944794d1312ad690770a351c294f70f529c29c5f9ae1ae5dcc34b55312d12d1433b58b2aa08d1a62a4ab5345645f853559544a1ab61511562d4a50c13d456cc34d4264324ac98a192a088d1522e69a853a864bceb4dc51c5f99126a5d4294a526e2a5a913a4b4aaa5e14a30c192588b9a5ea08ed26a24cbf2744bd371471624dc8f64c0994d4bf1860bf4d4b30d132551056d374d44fca8a82ac82fca51ae156649ee14a26e51cb12821869a8618c5162ac86190e2b2648c58ab3dc8b06909f956648968c92aad0834d692921525a54d19258869b2a152156648d350424c6491a564cd514274a082753564ca49590a794127426491292345511591ea5d4c11590f642cb50872e617e30c4dcd716c564528bd95e3d846956515393551f)))))))
(br 144
(br 100
(k 9 17 0x14335d5f2b21ae2fc4d85454555c33415aa383faae6b8a993326c811569885f85f9452866b8669562bc2aca91453542251b47c4c4a3855a8a1ae408a390b28647cd52662761166b8af29c30c51ca71562bd613bc28a448ab04daa2538538c34cc51caf9430791ae294608cd5444d8a295f4e4b10890c31dc4d4a70a750c2ac399362a4d90a52861ae9a8a93dd371432822b257d2f0bf12f50caf8a754c54d3b0bf1361362bd172ae3dc26d552fd5312f18b50d730770a19724dafa9884687b0a8a6a5ca3e1420ad1fc46a3e1262b26049d97ea19aa08d5544c4569ee29c4da8a07f47cab0469720b95649d825cb957d0b13b09b50d2f042ca198918298afaa388589794726c28d3b11a6a855d6b11a5544da8a95a2a0634c47785185150b11a8f8ef0429121ac8f9420a13bcad09512e23e5197e61855c9c839aa651c4bc8b9455ed31145156ac8a10af50c9b057ab652492851a564dca180e656a6e12ea289790e2acbf3aced0a393719a518a38cd2ac548ac94a29c22a6689b2bc0538ea4d8928f7053a86baa1624a42c8911f21677ab25c83dc6695633c618b914e136548ed22aa28a38538af0a994e4da8612b2c2a394b0ee2865f95b42c42cf70ed286ab84da6e17e2ac5787687529cef152988548a092328e49851ca50612a50b10b22428e5284995228d1f03050b22442c9b9361529194e13642d1535d0d)
(br 108
(br 141
(k 6 16 0x23ebb9eac291d262558668b917a4788f99e35c17c9a93b13735cb311f26e6188e8ed26c09b57c4e4399626188e96a2e4538bd0c31373bc3889b2cc7d15b0b335c9ba2e0872ac21ca713614a598d72a42cc93)
(br 96
(k 7 13 0xa714326a6b853a3e1ea27c4d81ea4fa8655561256408584811944147a86b9052823b49a8e67a93e1ae5e8b693530c2c53d13b2353704da5625e3bcb31532164d446a3e4dcab0f516b2ac3d45088111625c538ab4d427c348958ea2ad1d0ab234b9)
(br 123
(k 5 10 0x59a562ccbd0bd47468a8a2864dd3b0cf4c45ccb912b286538b313e2a4bd11d2c44acb51266b89b)
(k 9 18 0xab4dc3988110e166478d71262c24f89b13123a3d4ab1fc4742ccf533c2344d85884792a112528fe11a5098604f234598bd14a5c8618af9ae58454cbd0c317a5582344d93541468a6e10b50420d3517a294b928c23aa293b12b23e6184accf09b30cf503e9869b857cc31366b8b92d42b233c6baa62a62a6af98618635cbd0af97a26a61a6e17a1ea56456a6a10a52972286172978a192b1aeafa3a0831cc4791d1ae20a474d11661ea5a88f99e08f25626c39a6e42cc313723a1867a9020ea2f49a8aa9352a64f454d3b4749b97228628e8285eab20b33ad355857502f53515c7789b1370a1a6e584bd186398618b097a1869b90226a1535d51d081136136528bd23aac858a922b2205612e417254d4327630c4689b23d871e423ea9835cbd09f3353714b30c52c9b9472be5c89b8a39373b5611770bd45c2f4afa6e2e48fa7215f54c5e84791752c4aca39562962be61a6e18645c8f93711a254234d11471434f48591f2f42f4ad514246a293528e5644754b2e5992ae18616d30d372c20ef2c4ab15a23e598618eb1ae57c8e97a2a66788f9530a4a0a9b91d3345b45e5350ef474af90b28e5cb0e16215920a7a8a50ab474d115a35c1cc6b8555472be45c6b91f3ac50d3b2621174f44f557474bd04da6e51c4690b10b47c4f53530c1de17d55c9ea868e8aca3e4d4918a0a6e51cb95d48b0345451ae8f8a9a8658419e4bd9d28a27caf8e2174174688ab282ba8a0a4a588558d72561cc4794530c2cd6104799a56857c9b15523e9a83a9622864685694a5c9ea0668d15645d0baab2be82e4815041742b541234186ac8b929430c52a6a1425d4494bd1a23342f56116282a6e075a6e1d69594326223cbd10e26c3d43e8b304da6e2cca10a123423c9b97a12e52986768ba9531de1ae18b5045657d2e49584acb95cc91aae2a6af89e92b2862465249e94355d450ef15f4acab47551))))
(br 104
(k 8 15 0xc49aa0852e413142c8510b2d45487b07babe9794a1ee19e5289b1261ee3a9aaac8a88eb53455c678a1a2e216bc857d0b54455c2ad3d29c262ac8ef4cc4bc544a4a562ae9982e5574f42e53114345cb147445c2f45451d162ac8870b95149d85e8b12167584992f23e45c9b9473354114714e0795645397a2668e94112f23a17aa09121aa28e2351f0d5504930b50a88f25e8a19726785c83c8b9474a49890388518969ba4a3c8ab28a2ea5c83888925a66ab208b25a495592365485184d88e89b8eaac9471263c82395227a919aa0a3334ba88b504b13d456404b2c42c4731822ccf50479ea438f216628e589361626681c87d1793342467a89199a26c7b9625482fc850a6962312bc9592a42fc54ad2528514bf18208f334b11565642b25293611f2ac2acbd09b156588cf3d43bd1d22505)
(br 96
(br 170
(k 7 12 0x2bcc30d5157434811aa52cd710d56c56d1b24c21a25e8f9263549b8b954426c24c6a95317217286a3ea388fa7a0ea23a5c82cc5c8ea4089317a4351502bc3e9525e9350934bc4cc9b93e13525e99a3a538a096d26a2928e854a6223aac86a9592e4f7)
(br 181
(k 7 12 0xa70ab3bc29ceb0ef4ec4c47aa56a384f55b262434b988696662c2e4564d50f714e2e58b14d28e86886a1695aae1ac7aa564cc224b915b27a6193b0ef1332169593b55c4f4f728eaf85589a8a1a2a988eb1151662fc589ea8b86a8a99ea28e8d8cd152a09de51cf51514c42a4cd11a4d4ab13d14362ceb0890aca8229d152e43ac538c34351f)
(br 60
(k 8 16 0xc33b44dd0d13d286b094925a4349e8a8915354544bd29a6b89d9860a74dc4dc4dd474348f9d6ca847cd52a620a9b89b90523e75ab226e4bc9b26e2f4618869262c2a6a0a4f451c9b9622544dc544b11794345847526a4f57517d15320486a2a9884f84589b4dc22c9f14e9b89b98621c5451b1267682eaa9a9214354c5aab2454b090213750c9e88f9a60a75a4a99612a4bd1371532c422d1f1262048d961414136a88c193d08317ead89b3b43b44da8e24c3b450c9312e2a454450936998ac89347cd513d153102768409261266a85389f4dd353d41351d43548111a8a97208bae69e8524498b92469e96135c4cc9e9531155845ca861ee46c8a93d026d5729c5f89e9aea988a97298809f544b9149454810b10b142c7b8ed3548da561da50c4ad0b055d69545334351d)
(k 9 16 0x1432fcad93d2562ee2be7a9de4b83d4971775651f0ed17a2c42249ca0a538408a189b29d2b4743e8cd2ee25650cad89ea3e1de538a195b2a4f51151ea474c30f50d54ad3b04d8a9a86348589522e53155c50c2a4564498b950cf514322a98a2e2b25349e895a760a92cd1d3dc29c4348908950c3d51f0f5262564ef27208347c50c5f0573bc3bc6994e3484b8ef0409ea5395210229cb951c41458577081312988b11311612d2ca9da0a8b2a584eb2724f4d503a9aa0b13548117aad952b09792a24e445d690c315e29d471474f4ed0b11aa2e57d3d46548d82c5371127a87a972a082d2a5a2e286978428d50d55245a4b91235855714312b21aa48b9aa2166b093d57d1d11d04551d1ea4f9724141da51c589ea0ed25d2b1ee1dc8f9aa0b11aa4d90507b3ac5d4c34dd5913111728e57d1b11b52450d5908ea925857d09b20a14e1366184d93e7a88d19a13675a6e12e26c524a184da6e409521523b42151d07594e2a4810429122a45a9262725a4548a72f44147591a8683b89e8a1a9215295a3a26ebb82c51b0a926c959ea25650cad9373acd507b8a72041024f8ea23426e4f88d4d43dcd52e43765c1ee9886b9430d70d71eea988b97e989023bc57d3d0b54ac10ea182c50b35c09b4f55f24c2c51708ea7a7b87d35451c524d727a256988539de8d8a18f70408d62a24987b912998afa2a12e768a709712629c7ba5e0bd35c668c31d6a3a1a1120b129d4704f9ea1cc9d8eb09f30ced0c308920a4d854c9b3b5330f50b135d3d0d73dd3702d43927c1d5351432343dcd52e463))))
(br 88
(br 60
(k 8 14 0xf5272023d314e4a4a2aac8a512b27214a2fa8aa622b27a8a59574f44554947412f2faac8962fa5248149451c23c578cf1a6a187715b1864d850cf51574f43ac5cc96936988af91e5f89e8409ea20aa39ae13d1ec4582d9ea35c85a3ea984d892847ab22d4c32763ac0ed5d5690af86a17a57c61933495590ed5245452d3d41da524779ea9e8294a498635d054dc26c82845d3127a8e8a893723e23a2f5312924f45f9ea8d82e47b12b0bf2e45989e94335d3b13605092e2849b0fa23c5997247d155641f4a505f8bb9aea497f0b361435d73085a925445ca8628655d7914305a9aebc8b34f51d0b907f2cc4d9d611f2922a2928a185ea4a51c8fab2d28bc84791f16618c5449b2e426ca15d45442e4ef0b350c388ba9369e92d3d4d5)
(br 84
(k 6 14 0xa490b2663dd1d27695851c9da8a5653715e3ac4accd1ae0a699ab69591d68f84eced49413647d530d3514928950812942fc8f26e46d310af1372f4a281c5474b48d8969ae23e4b49997e354f5)
(k 9 16 0x1861da40836ab22b2be8515150530ee26d050ca20a56430ced2547ab12312204cd16b30a15334d1524a0c27a88e99a19e1d630d6b0bf48ca386999a8283dcbf1a67695a25a10266a9a0da0409363697e6a86994911a1aa5086983f92a23423caf14a11e508c20d52bc6d0ef11a26c9b94623a3bcb68778da16647c5091a17e4148ea861164d88292534c2924a88d0e228c5088f4544909da9226c5096a9c823c544c316b11e4b8479511cd450ad9861868f8d354c2bc234a706b87125c46caf24a2b4bf0af1ae6982ac6b0a9ab25151f1421026b9863683bca18d34ec9c88a8ea28a17a7a94d494b508f0da6789b8a392502b92565d590a511613e9ba8a092a6e4daa6a8851d052b254cd311f0479369b9454b45789193746ccd2240e64b84927212e14925c812b29285989b3544c44c49b15a2a66b8929120a63547d18c50850c4daa62a6678319a62a6558508b31366aa2a27a2368294d1694555326e5153108b3d42d2284a549449447575153454a28f56a44b47b87aa3633c2fcaf07a9864584a89b1ae474929a609b22c3dcbf515491410a495a4e4295254148eaf2308c48a1ab229aa48d51360e23a88e93b4e435c9b82e9ea50829d590bd3d42e8a5494b511f0d754c4783b8b311ea2877a3613e9b99a348988d51362621de8f8448f74ac47c4d92b08f4c4af08d1366985652b23e13b3545688d5245653125d1507ba624e4a50204d52b25048e8a525d450aca864c450d3314904da2a9888a86babe51d2b26e318da2ae48c25c35547147504a88a3a468a8ab94a9e8a088f8a892e1433dc6d06d34c1a63b86d2bd594940a395e204711255642acd315a8a99a0970811844583988b33451caf246a0821d7507350c2cd4535450d1d09b9430e622c54525335593d4b9)))
(br 92
(k 9 17 0x318bd052a3e4bd35034cc30698a9564bd06d2351f2242f49aa7a15605e8f29a94e14e57a6625611aab895a8e28ead8a716628e9a8a19471aa2822955947ccf0a71393dc3c822d2b1861ee29cbf2142ac51d0b1ee256678b51955154109c92528a9588912b0a92244c50b214214205250a95154110b10b214bf2f45442a54523442c27d4325e4d8a190b2fc1027ba5626ead89590b51c3b91f0f70518ea9587b97e2b83b95b28e47ccf564759aa8681ae334a185597e408aa0ab2b4d315e1592fc6b95b2867b815a40a86678538cf0a314e2ac4f9611d42bc53a8603c8ea4f8a199e98a6a14e28e4d4a989c93557da12a223e286a38a1a6aa08959350e4234a8a4615a0f24b8a326a408be83889f50c9aab20a120c5f88911a15e4782354111e5688f9566997a0cf07955cb995f23eac86993b14358450d51292514810aba56918a283a89b5645183a902a3828c550ef2862b24d88d2765783a9a6a08858ab27628e958259471024d8ac94147c42cd73dc9a9aa8a81e53306109b4cc6994a5645641e48154455c55c9593e0ea4088927c5289735c35cbf0959862be6b89f1dc544871315dc35ca1a2e17a17a4594e8585655122e50c28c4d8ea1362acd30810f24489593b15626caf0234bd1e4578d329d15052a7a5641365fae615f4cc97a1a1022944ed3135c2aebe85fad65049da567b814aa1abe14a15259aae2ae50ca733d1d)
(br 80
(k 9 16 0x48c55a0a4d43d51b0679ea6a8678bd12d30c3d4ab1aa11e759da15220a35446a9222466a1a0f21e4c30ea14a679054c414c478c32f46b8b50a511a668b0a762723b41e4679aa1aa414850a90f2249ea1c80c33d430ccf0f52d47908b335790ed1a635c6a8cf19ab484c48a9863ac6b88a88929a668b50eb355490294791aeb48f52f42f40f25e9ea334334b52a48108909f224539d635c184f52f4454b3034cbd2248a8b4a160eb2763d5693b4c30ed2d430c27a769122a646ccf0eb355790bd0cf0892f41ea5991a308604613542246a96a077136308f710d2249e94a112368618bd0bd0ef3549aa2a3ca7207d2f47589b15e2d4679520cf216454c4a0a66ae215a534598d50f5054a625785999a67834ced1aa5a823e44a0a33c1d47a9aa4d44dc438970ef11a2ccaf0791b44ecb53b4c303ac7f4e4b481d6295691ee1546125c2941156922c1eab49391b4224b501fd151da3d5690f54d43b435d1534c790ed2a4bd1a41572566a9ea15e668ed01dd0d2cca514e19a5493715634c3341a6409ea5a895838869a3e6788aa6a2564d87789b42c434858d64dc3bc8f92b26e44815cef25e2cc9584287916a9b844856d3734c4b9352168f84586a8f22ea9b89b55c1e45a90e769862c24ac448a70c34ec22c3b450d151e447c2eaa3a6e6982aaa27a83f82cc9713e3c8a70692a4eb2f559)
(k 8 13 0x2f205297e335790bd1aa5e48b1fc4cc23e2699a2f45e50b24c17a4744d1662fca70bf0d508e94a5faf221a5e9ee2c215e47423ccd134cf04588299a8f87a93520a474a711f1474accf0cf1aa2f424c6a9ae4ecf7334828d517e14a678a713b3dc4cc67a3abc85e814a7ba0a5f88e96a8591f15e35cbd14d3345f88f8b333c2bc53ab604792633c5595e99814a6988b4350b634610d308291b2b457857a3a2344cc8f94a4dccd0a50a54148e97e08b35c828459d61ae50c4ac8b474124f507aa569d87aa4a5e9120f521c47ccf1d61562ee2583c8ac88b29ceb1434ec2765395e15e4787a94a5e83c9362cc0fa26e469ea26e7587595e26c4ec4950d28a5284790e25a3dcab2fced))))))))
(br 108
(br 122
(k 9 19 0x11f1752362cc12e5598227c534a53bc4d85d4a697d2ca58949544a1850cb11668b835c5999a1668f8a726eb08a123e2c22b5410a2a46978a0a5615a1c5512e413f2c627523664a898229233424cc11668d83ad1f30c30ca18cd0618ee9b8598c335c0c6d289d305174d42c29a825eaaa6a8d92b13547d390b326a07106891aa09622b659861ab28f8a8a5e11f4d4c10528b3544538a909307f11a26d4515257cb1093304186a8a728da0a0d741426a136529021422b28b93e156a09722a622e4dc4dab25945c85cad24c42445c93f136275410a6b422e4ac985544b11490ab2045296a091b0645cb112f11f2c4a72ca1622cc2c44d956a684d891956a085895115256452a0a6885987125657c3f84ba8667829450a6a1515048114b45c4ad5f0b15244d986928304ab146136538cf1661362ccc304d9722ac50c599321323f8204b30812ac518ad0ab19a5c9dea08a08c15944c41e4a4ab225e4386192a0b95d4a33b408113ea097228c678c32340d7166af85c9de2a64d94352454c204b928a4c42e4a9a92ac89e83bd2352498ae21ae47c334ef0633042544ed4950c3bd3f504b14541ac8f829d1f18212635877afa6883f89793659825d631825a82acef13627c6b8588c11352aca754c678598409364ac8f9860b996b1572a2afa563585395f2ae14677846a82aa8aca9e13e13e22c6b136a184eca712e55c549172cc1c45ccac8ab544b48aca824d454a3e3162cc8f843a869c9721822a2688ab0a8aee57cb322e35c4acc346d1d)
(br 130
(k 9 16 0x13546c35d3914f1ae16259a4624699891a5e14f46c2c48d9ae1aea98599568e83b8a896611a538a91490c32764d94a618b335c26c4699aa882c261a8a5055f1392a51b09c94e1dc27253a362cc4f4c313e6284ec75a46564a08cd1869a855a663060c31a28da8a2366693b1d697a6e08e94e9e8b326a4bc85a861861332864d8a095135c53ca754c26c31433c9d1862f44796627635ca75842cc56c678c50a929d4f0b34fc6189b1770cf53cad8c357d1b043a9e23a539561223346042ad63564998a0952282a18a1a721592844085eac26285986199a26a528ab18114a335771851853354f0c3135294688a717aac8598c51922941dcc33ad514dd251412da16b316a88b34742cd6329e0a50bd2cc588558b3344294d754464a8a1a22462ac9b966282478a08a92d25199a0b88fa5ad5126a4f4c310b0c51668e8a298627a27aa28a29a2186a995604a91261a6e1862cc2cd3715666ab21862ac8d94f0c35144dc17cab18a26e2acb307730ccd0a716630cd75251f)
(br 138
(k 9 17 0x2e5252364d447835d2526c2e446c9a8fe2be4d96605509b19cb9066a4a478c12c2a18a289a93d35c4d42e4ba8cd48c9794353c335253bc4d4a189a94354c4d5452368f89292b0813ac1de9286692512510639a9e12e9e89291e2b68faa61612044948f51427a4fcb31474ac54d1f1de5582052b08753c4d51f27a0b126d2512b08147c9293d6b409b4948f93d5048e8ed162cc8928b0a6a2c44508712b4d48e83e962c282ac711465d4428afa4a5e972ac84fc9982e4ef48c58ca294f4949d9622da1868d8a0ac254c48c5045054f28cb29352e49daea10218628cab08f90e1da3c8b12e41625ca3a2aa2aa8faa62be49545276ac9450f21369f9622344c8c911f2ac9a89a94722e8d8b1877a36a0850d251363bd530ca90209f25640a6a2564cac26683bd6b16b236504498469828e94708d1862aca9a6a0c12824cab21de57ca38930b948c174afab258a7aa485882c4b92c29f851c9b0b11ac26cab0ab21c2ac9558c292588c513d2f51b11f11b2c6a792b4bc554479530c92ac2cc558c346c54c57d1b11e142559623f8a791f2b223a46d3d27e0fe50c8d89b2c4b51351da2b26189ea3a35c9d982192284589469c85e85ea8e17a8b842ca19623143346291e13e6084798610623c9e97aa9827c588588a753c51d2b1434f428ea195a5e89b0ac9da5048ea9212e20c25c5cd591e4668ab9469a9722a613f25cb119a4bd4504194e26c498b119b35c8ba3629e27e8f8339734ac244609de2922549b2ad31)
(br 142
(br 141
(k 7 11 0x918a59ee45c5392f27a166678a51560932cd313dc2c4315310ab4bca70468c529c4989b4f45548753c4f42cd3105394a2648b14b30c20c9b35c08b52c418ab53c9f95f4ac53d4f5449ea4620ca710e1626b89b2be0a7966539312acef)
(br 92
(k 9 16 0x9a9415d453d6913113d4d5511434e45a49c8d752431ab193f2d214a9c89f96231a0eaba9a29289f98d2d21551c442aa20e2ac83a8b14e42149ca6277822d591494ac9ea964ccd10ba9a29f9693422964f4998acad250c5651f304564b113f143564564b58b352c57c5653f5544944dac6a0842829d4f2d6a581e53325eb493f14f0a52155514b09f15614a429ee1e458ac610a42cac8ac9363bc9a8b595950c2947789b26aa7aea9885943d1eecb8632aa4fc3c8a54942aa564812d61569182aa929025290a1551594943d07d0815648508550d9d04090a608b595aa8b3229215950ca7ac6292b483152b0ed50c9ea9629645c8f9575041e4608a0aea9985653311750ca494f0ab0ef5ad570f718aa5877a463b42162a44daea214a54c41aca589b1312be7b8c10a523e458ed0b19165d4a5a462925aa7214b2049887791f2565294917748c4ac48d5f26653c4d8ce162182a48852ea2044ac778a70d6978fa25e3b4be96b50c1c450c2ea92a564096509f31418ca556425c528870ef16647d7704594a538538ef48cd15458b09e89aa826b841a625cc42d43143045a8615699a9e5388586ba66276538aa9364fc559de10614e5584192e5545054308b0a72ad7347d531910ad2c417a294d1162ac897848b222c5390a4962d08778d715947c52c7ba56a085cc68a3e554a79431594ac234488714f42042569790aba89183ea9e1568f92b09b29ca18d749447c25c58a862acad54545)
(k 8 14 0x13d15953c7b84da5e14e9d9171490ef15129c6ba4a4084f89c839aae5390b19ea18544409060c33b442885aaa4b845ae68f82d45687b97a17a5893e23e6786b98612609117a918cf5445894e17a2c4d10acb52171524b4a562c64fc494f7256b982f525256a0866a9e0b9a868f9a225e19a26ca796619a9584992f2f4588598cd17a68895986a89020a734433c618a71a2a4848d495e44e49d87b91633571056ae24e5690929ae4ac8fa8216212e102528b12f4102528ad292668294993142ae5298612b3dc668c35ac2ae598a734551195450a797f2ccc584fc9791714f514b309189b0e245cb362d3d0ab9171eeb984d8d129d310544ab88e5fc32ea88a8aaeaf859a9ec58c58a8a6253a5618210620cf712e21ca5514182418d628a4485e8b32b425c5146b34414a344438fe4d4a70bd0d129d5347c1d4a285297a10e0ea48c52a3e5a8b33bcab)))
(k 7 14 0x29427c518eb0a19d65988f0a292228aa8851a625284083ca625397a2c44384e87ba46564b3544479eea0ab24bc1f487146294a9055a6a2a8538c61172cc4fa860f720c4791f42cb90eb32426a9b91f10e6185c9430814bc8d8b313730c9b)))))
(br 104
(br 122
(k 8 13 0x1620b15451f054a3e6a8565492c2355230558d547c58a822461375348d962504678bd04e8ef0c4a9a5496234c2a23c89128a5e94147d310b102a57b2925894317a98896a828b8504b102c5595042c4a92728f89c8b117a538bd9432be998a685292f06a9722cc588bd5651f54448ccf4943349b8d324a156a09452922622922c5452c25652304499a1e4494915440d554415122499956a08a947cc108928a162a4a368283c95729246d394bc9194e57c9f858858972ab872a2e11b29c934f45e455d4f0b5aae7792b2869985c8b333c089172a8b162ea172a892d126a0855cab15729d3903caa23049c9aa1565055347d1d)
(br 130
(k 8 15 0x2cc588595492661669ea8a2ea60a3a0a924c2929b9755043ca3e494b10519624488e8a28588a4acaa0a3e4c84753326e4bc8daf2584282a3ad217e08728a8f93724a558b3564cd14a29a3945f8ab244598b10971cc99021c539565f8a4962448598f211247410d2fc89166488850ab17a2cc7293210a6494a0f20872ac8903a8b32449930414e9e91b11d4bc92936085844a3a5297e2b458949166216558598f223e156a291b28615628d3708f95648c51a1a4c99a0bf14e8e8b326e46d3b5441332ad5117a33c588a894a26e548245610b14dc2a4528c9515230790932a50d0911521cc3e864845952a28a29473342ac5485594a42c29c529a6a983fa6e8f85e8a91363041dccd0bd0a19622f4811e42ad4947531)
(k 9 17 0x4685c85c88bb1653c4393728a4ec98ab21722924c44391e919621594cc27429c752e44393b32425e2d68d8ba2f41734bd3929455c9314f48c4c9564c4a18a50a32e42e48d8d51e450d451790a750cb508bab26681724baae25646c7f1d629e4aca306514aa2895a5a0ee2cccd544b10ef0ef14b0589362a531286a794e1572eea88558b11269892514f1365ac75a865f8af8564b155d2b4cc4f41229e94e4c425c2e4a70a74ed430b312e26253a566785552527a17ea182faab90e9584da62286525171490c14c49694e85815d5712e2a217e448a91de438969390c1544a70ab2a24b45cd590565575442f2a8aee91955048aa2565410bb97b48cab955525450a89020755d455d7316aac8aca8a1461dc272b195129caba460a92869c851aa252852aaa5c84e4ef09117e17e24cab182a88a895542c494559526a84c52d2a25cc5ac2fcab5055347d1d137075a864bc2a4cd1a61a65ca3e0cd47d5b0b919aa380ae6695625a474959462fd0b04c8a91265f89b046972598a33dc678514990ac9452fca50ac8cd2649b15908593229cac97e0ee6688f96613260a3a09d11a23e4b49906b244bf0bf13a3347916619a609d62465ad2b23e2ac47d5924613240a8233c3943dc92aca528214a38cf24629d4514628a928792f433c5288f92e29d1d10b0913dcd52e55108b0a328e1aa5283c99231a28e3aab25c8698be146398458b91f414a8fa3a23a28c1e5595443dc648b9a3a29c4994712f23a34ca52444bc7b94726c2eaa88a914e2fc5aca5a6675a720a728e2ac1e4bd42c2162a4a73245dca395b24c334648a98a7a165048e97e15250c14ea7a16a5a6623a2e4cf042d6529a236a9854a5e5287b12d24c324810c9504f74c50d)))
(br 100
(br 130
(k 8 15 0x48c35c3ad371363983b5252ac122929aa43429e92861a6e4353325e51428e6b8bf2761562fc4d95153c9b89ba8a8d9150a2848a4628a66a6e42c39448ccd43421a46ccd09f9865554514f19a57866848a8a6ba3e2361de46d8128a9c899829c910a79226baa23ac9d9590a99622ac8f99a14e5a4a949418a99856a6a8aa9221635c9f8cf029d611aea7853aa617a9faa21ad0c54d45eaa29b8868b1a5e2749f8ab26e5485e8a98ab2445c45ea6e21a2aca94e4244244a32763ba6e24c514cf15e2ac2c4628f714e24c9d97e14e4dd5b0a715e53c24cbf3bc1022c55128a146a39ae91829c55a9e10256829cab2fc1565f8bd8368fe3157354c2b41fcbf0ad17eada6e8f84d8970b12fc48826cad26a4e8bd09b29c13a3b89b5f42ee55c4ecf72fc26d4323e0f60c64d94ea9854c5391f53c4bc9f9532fcab45531)
(br 134
(k 9 16 0x28c2fc9d09924aa29812745197213647ca194f454608a90ef06b2fc3b85f89d0959562fc6b0bf3dc519724888f88f97e0e522a489ee4cc3dca32bc4aca18c1020d1f53c958ae23e5f826ca917e28c7705c84c9565f8af3dc28c6049d0ab3dd373342fc60ca91332bc2fc9506b1722bd4b13328c2a44ccaf1467b9ae1421422846d2bc3c851d6128272850877a66548b6982a78c089f91b172172c08a5ad2a788a9824885193312525e5c93617e56426c8fa2a304c3177172a283b85f9433dc5183b8f71fc1fc7ba6e26c2245789b2c2a38578a30a32fc3b9261466799a16112552ca09524b44d515123296608455753343045f84999a45445426ccd28c5854560c3348a92d3dcd75244cc5f88d91f0ee2fcf714b2a646c9794e14222d4714114612245847c8b24aac8a99350914bca12e4122494458a153ca509b17e4cc7692b22a08b146ac8bf47cc30bf14e14e26c5f94a28e61925152a2808d28c8b14e7b845aea0a73dd4b0a79ee2944d92b5f42bc51a2a296928929352fcd74e435c35d3f16550cab9470c528628ab08a1aae3bc585470a74bc5326e1ae1067b88592f12a15e2445314b12a3dc8b29c1ec6b93726a42ca30a71ae1de35c410a71ae33c5324c3bcab53c1466289193329c978f712d42c67853a2a3b8548ab053850c9b94ea393f2ae3cab20ab2d2a78970973bcb99374bc51c294d726e66851d4f25e4dca326c14e8d9431653149b8ed26625a2a68d9ee1ee42ca29334fc4cc52d5310b4fc4fc7ba824dd772ae1da918628858f20f276853c7909b50d151152869f88594a9797e0a925455cf717e0c54b453d431473dc20c55a665145a4baaae5356516928aa0826d894fc5f45393f1ae14f2ac6b851936a3a160e60d6558518ee1da42cbf0ab2bc51c539369789f84ba8e35cc34ad31)
(k 9 16 0x1395645dc2e4a742c4dd331452e28f85c93954415e8f84d91742c67a8215211f4dc56d173142fc4d96226e47d5119e29c99a6226e3acac93f29e2622e2245a517a9c98d0b95d42ac8509f95a27e48a8a091504ac9452a414e9b87928a2829f8a927452c314f7098a3e618216a393730c9291756447c314b4a36a789292b26e17e98a7618621d4511f0af156a393724a26c859173ad2d3b42845dcac93b28a2842b250a9e4fc2c44086329e4fc9152415f22ea49552fc4e443a9e29c0ad5154935d710d713f28aafaa214f1555dcbf17b2be60c53d7535c56ca18a194515b35cbf45c53ca1a5e162306a2a7ea086684d8559122762767ba9220458a924d4b89421ee0f75b549544d514f1aabe89d1572762da9a8b6a5e26c57c53caf8eb66457d8b524b923629e0b92927b95155ca392f5152b055a9e56cac8a795928abc835c5c8af3dc64cc597728a9786a8b90eb28a4948117aacaa22a23ac9291a1725155506b0bf3ad431591aa146284285594d4a19510a79454d45587f3dc54c5147f286668c5953236081555450919ee6a91aa480ee519ae265411620ee5086294e2342f4912e42fc3155930c2bc28ca8972254eb15146c1723acbd12a559454e51f12b28628626c5585589b544205554bc50c9d099936a082acad97e0bf26d4345c2665ccd708590624c20c5c9aea789f84093a4bc4a93617328c4b8a78ee29c53ca390626c21425c578b15d4518831824ea560f70c151d2b14e55afa0cf17e216538b91567b89b13f17e29d2f12f5454515b0bda3eac8695592164d54f0b994ea18a188582e5ad56d1709747c9f88f97355cbf17313553ca18a39365552f015e9d8e65f82e4bf28c2e49695a1ec559733dd5307baa614f2fc3dca717526c9fa160bd5452f0b11ee628b2856a2e4fc978f74d51b4c515)))
(br 96
(br 160
(br 134
(k 8 14 0x6b82aa8eaae49849a7e4dc978ab97e334891d6126a78b693a061ad62d6499ae17e4746baaed38558b5a0a112668468a924d77057a9e97a3e057a0a8f8cd11f24d470930ab2fc224cd0cd0c32649d4541632ac2ac6751c4f83349f136414264bf35c4746b94b17e4ba160be17224c4f0eb0974746b1371372ac4b97e272829da0b94542bd3923a15e0911728f92b4755116315154c272a891a3528a89fb2a1325c9ae0be9028aa621121265489593e0c61124d8a909b3949a9320b624515334f7)
(k 9 20 0x23eac83593f2e4998a8a7e55ca9a3e2be47ca99ae19947c4acf755442d6115f23e15942c891ee3b4aaa9211617e5586aa562ae85893041a3e2cced0b33dd4f0a9a3e2e455d3350d1d15914305994357d971ee1662fd1714353c5a42d442d575ac8b95f246286499ae11a2a62e5570e55446aa3e8e84caaa9e93702ea5ca3a23a6a91b47c959372aa395390a79431da29e7b87b83889e972554750d63551f0d724d1d13a9a842c2c49323e1ca2c4f71351d42ac45cabad29e89e8752e476a3a98842d590af50c2fca197206b524498b105f1a49b1430f72ae2aa979172cc51ca193b29e4c55b0f715945cab8318ab4d4554932fd3d06a91b0489aa5ca7a17242c9da864e4d70a4a7a0d72454f035c3a90ea786b2e44f4c305f922988a4859a9e50caa89b186172245315642e45789511215e4c86b1532c4cd3bc2b216acc87796b62cab0c31aaad853cd51ec08121cab1a61ec2acbf0779565783daaaa989894f46d1f4544ec53d1b2864e4979330b59352b251d3d13d5543349ea9e8a82756115954d310ad15234c564af17e0f66a854cbf08762c2f8438d62ccab0489ae27e5456d19a8da3e13946c5653f4dd051512460589ae8e94726e998474969364d5171172744e45c85caea54cb4843a5a768458b59564e44e4969aa1569b82bc3bcab2249caa20ab5a45a9a6112274b947c26c2649d0b591f1acb92a613227c498b117d0d32e46b1331da4dab64ec1794bcef1530ef5ad1f262106598979364ccab454f5))
(br 156
(k 9 18 0xb915e0d6558a7136468ab14e2a28f91b11f354b313d11f1d6b991b0d5544bf11b1aa2e4d70c512ab086b91f11b3147688faca27a5a93552427a314769333545ca860b546c558eb2b22d28e9374b418a9e8b939429e28627c99aa62e4394ab4744747297a988988b305989f1569b8d72c291835d31286a986b84da3a1229b9aa14f26e4749146d050a393546c2864392b04ca365393728e76853a6614f29c4ccd51332ac9302ccb911676869a7a1ae3bd331269184c822c4d2ac0ea769aa28e4989a8a39228da3e7a8a38a3ab647c4f49309590e558354589ae45ca9891a8e172538154a72ad3313b1ea1aa8e89dab20a9a9e5388e9ae45c730d508727c4c9721de5596a13d23a1aa27c769723c84f87b8872e44a8930d71724d8bf14e14e2fd531cc1de1c473136234ab55c4d45e89f0b22b25944694923a3b4b92760ed2e57d15b13627c2ac5909b18c958958ab4d4234bd2766a8414c52be2be77895a6a5451b08318628e4d8a79561561cc9a94e2fd53245150990773dc262474c507ba3aa88474c54cc8f915174414a691d2241ee578c312f47c0f65798aa384896b25e51c4749911d414a70b315e29c5b4c514f2e43dd1d4d44748f86a9050999ee468a888d17d2969988b2d247d1d53c2a2999150bf47cd711d23e759262a6544a58a789991f3dd1d05c9ee51c5f02fa9e4c52f14f4142a6a891d2fc4148b3b50d)
(k 9 16 0x11f2f40ef2f454a3e48ca713a23e11626d5315929a9b855a4627abe8a8a36588bd8102bd9225c9572922c409d4b53312217b5844d98b55d5908314e102b08489332acbd4542922f4629790912e68a89d4d4b2a1a2162a658862a5e52c53d3d09315131454462a6614e2f50b0e50e5204b10b147c791352ac29c2665398a42c7bac240829c812f453c5394324c1f4b10538a7902a9afa26a17e4ad0b0a734c2049b2ad590c52365645584d48a9ee47c85826b1a126629022360f21f5511172a647cabad60f2ac9230812acb10810812c4454ab16946c454930f743469524162408c51ee18a1ac3150b18d3dcb28629624f84cc3350d3147b8b12ca47c9312f46c17e9991f2aca90408d604cc4d3349798a12b2046b9ee4f81a6558c52049186309f4d43d94e18a20427c6ba1621618ca7117156458ea0ea619728e81d635c931629183150d266266a983da3e13f47cab5a424d150bd1434749993e314a38f721622a5eaa62662fc9d04eac2918a393321617e8a89b2ac14e2f55347c47c4f8c513630d3756429c3151d0a754c335370af47c4fc4d95654a0a23a45c544ab04b14f17e26d5317a8a88aac21334548b92d2749b8455350f22049b92323617e8692d5e455c8b91f1652ac2ad150f74349ba9221a157081244f71574bd1517e5c85f85390b136a785f8a71592ad1f28e0a9a3e53a5a25a9b829e47c9325a5393746c34c24c9b1622cd170bf11d27cb95a4ed)))
(br 92
(br 152
(br 138
(k 9 14 0x58825cbd4941f51d0bd1d42f4850750ef2ac1e433c9715a28c5f97a2b227ebe8478a192e728b5a9212e5e962258b285646b5a40daac84786d28a18d731732f4b11595544e435ca31621aca191e0971e45586b20c23c4b94e1562c453a565eafa17a26c11e244b11d54151c1ae07955ccf1d44b8bf0399226185f9560f20fa284970e20e212e358a324425cad028c75244bf2f53517d051ae69283a8355a44887114f1755cc5186984ba5e25658829d4f28d7d0711a65f8ad2f425c51aaa19a2fca1936588a32ea2a91b27e28d0b19e14610a28c75091334ef0d71622fc26cab19e7b84d9a6a081b4628f2142ac830c6b94619e4baea0a314f29d612fc28c710731221c4518bf1566684895a9a85185f95604728ca70a725c0e24b9492b2588518cd1224fa3a4085e85684893e2045189b0c327457a5e0a64ac568a389730c40829d2f1364f8b489cab2678f22562b4b984d92e58824a5e92e0a8a4a4b9621025185893a2acbf0711362c44f90b3dced)
(k 9 18 0x315350912464e49a89c97e5a4ed2fa0794e56503dcb126a72a820e53148583caa22145497a2942a43dc3c9160c548c548ed17a48826d251da36829483116ba828c52851a5e54833ca55645e9521d4588ed1023c8548ed1024884897eb484f8b115a4096516b5244943a8c52f4910f25545293517b5d55106b8ea155204f718a125524314812c46799a13e2ac29c4589107124a4b89caca588488b14f48b829ebb8ee13e2c4a722e6282a24d8b12fc4f8c53dc29c5f84096230c2fc4194a116a9a3e72a3a0bd2444092314aa284d48e8978ed28e33d731ac5cc2cc3b99e2acf703b99e27c29ca51e45cc6194619e19e474773340f75cd1d2ca25eac87b9da51c9b1590a31ee14a53852a168e94715113e9a94113928a09f204cd25e6787b8a52ac4e4ed0594a91e451c97a725ea9e0ab2162f4a711d10b14aac9ee1592949d0793b4bf0e517514f28ea88a8a7e15627ccd56429472b120bf1eec4941514514314538a7a168e862a8e5049a8a394ab49394ad0d))
(k 9 18 0x47c56cb28ac8a747d3508f9220a790e17e60d171463dc5395227a3dc50d170bd23eac92208d2444d848a2e58951494ed135014ea59223dca09510bd2c5253b45aa360a885e98a91853a6a9289914a7287b91f2fa1ae2667791f2c49a89e8f71de4d44cca714333d610b58b12da5a42f4549355651f50423e518bd9334d49f83bc8f8961ee5e922a887b8bf16135c35c53a7a27a7795707b2d61ee29c438a92ad1f48c13d24454ac210e29cef17e08750c7ba8213f29e2345f8f75051f125292588a4891286a89da2ae3949991f1622d45494a8e85f8a389a94628e978bf09c7b8488cf0cf5449983c8a90d50555649128e7b84893515951cbe91d3144b0474f72449587b94e4dca392f097a8e13e9b83692528a7ba821222a2ac8f224a5445a97e7683c83c81447928c28cbf2b2a894a868ac94109b3dc2b2478f20ef47c8713d28c15e3c8ab07703d93220cc51ae5184c94e0ea47c256ac99e438518870bd29cbf4d41228f96210e28c28c55922284264bf0358ee2fcab15e34c4d9ee23c2be7b9460ee2be7b9620d31dca11871de34caa90e2868bab215710e5f85785f8cf10d3545e9222ae1364396aac89a8f728c4948f962a081dcb30af20c23c5999e30c6988f8ef2565582f4710b131477946b587795b2921626b93d09b50c56456d4147d4712c57c5cc51d1f3ac9581626b86aa5647c8d1493142fc478d708f3148f97a4889588711f2fd3501ec912c4a38ab14e21c5f9de0873bc628bf2d40c65a94534c1b46287b9472643a86b8ab98a1dea49350ef51cd50ef28e5e94691821c8fab210e2c4c30874bc2bca3051a3e434a1a8e45c5381c4870a72562cd2f33c28e5183bd2f22e48844962162a197a0bd1c42448d12b26c519ee04395ea089914624a58855ca3544bf3b515))
(k 9 19 0x15e1fc604b49450e52b46d1021a61eea99451452a63b4a395a1028da2a12a24a1363ad511fc3acaf14662a928a90524a20aa29370bf2f42fc2369d92a4947309517a5592213624c26e46c7698a3bc4d9221fc6d1ca17a3944a87d0e6494a1046c7f11e4a8a31421d42543f8da22c0fe4d83b89b22c474a515e728929c88286d04da0a534628aca4a4741fcf51464099a2744944891d29a5d4204a38618d32b42b4910ab5d492a2a0d32aca991b26e51ce512522a4b4394a98c4a2acc892a6eac8a2891076941245250a292e1b45789108b92e8d8779568a855856a3e22a8d869a2e47425d2526e72ad207f1262542ac7b91e2bc36a2a1da45853d3b1161de45476a36494494ab1254dc4954524412a618a995e294e54e46915924a286314a88ef1434b43151f0bf42c3b4c38a794e35d251152863bc8597a22a25a5f4ad0ef2a28eb3a23a82866afa28696ad25640da8a8ad6245448a92d0bf09b30c6284799a35d69494334a891f1caa690213950c8b89b06994ea78d709b1a66688aa3e24a47cbf0d718a42c4d8bf4b4730e51332044b46d27553013662a723945ea0a334292828eb1da5451f22e1da9686692d13617aa89ea9b88a872939244368928ad8a797e54d150911a62944d9653944745e9530bd2455106d4b5691151512168e8f55251b1e446c17e7281365289298a4084b89b2fd530cd5d4255390cd5f43344d8c519e3dd1b47448d370ada46a284796b11d08f294859392d6a9947072aa63351f24615633491afa2a64e8928cd23e9b8488a39370ee668bf1d626d454142868b8918bd51c8e92523628a15e28ccd1668f83352323647cd711f145494bf3d4a9))))))))))
(br 128
(br 134
(br 87
(br 139
(k 8 15 0x1944ac6b9122565f83896628609ead84c9ee564958bf26c3c42d51d26244c54a6699a622c68995531a0d535cb509355d390d5132255150690ea4745d4c914a6685a91d05296a6b83b4914c45489589b1922a513099272254a49e2112324948a5334335157046111b09f96aba8a909492b335572661922aa9991b27e608225892b2524f10c94559509f1f23043c9aa2842847513a2a5350c3264454669920a933413e62a7213a9a94a0c53244ad354cc256ab866a6644cb71dc152244d709144c608b1848a2655cf109a9828e8324d74548d09484d9474c57b0a3ae62b28f95619a32444cc156c44c979592ec1525f88f92b28666861a5e9984b8a1a664a495a9613144c3052f17e788988b70bf0a54c4a946c254284d52b23343345b94a9c81b4c945569)
(br 137
(k 8 15 0x9f0a18a93244b424d2123a4ac24d296cc4fced09326232495abe17e354648992a2ac8ae28650432452a5626ab9a423b4484c913229416d354fc4a49892b0f6ab89a93f1864f88d92115f4accf08b13f33d1f25c15f4c4a092911aa59350830419d6af87693e32422c5705b2a22be459262353f08b2b68f9ae15723e116a794324c3549888d12e17e4ca6a2be4d4a5143115504a689694b2be9a99226a2f6a0820d4f4aca199e1432942952928224c4b55f14b4d49f3dc2ec55c909160ee758aba5631230d5b0551572d28e90553c2ec8d88b2b60c622d4f5cc33cab89f864a624d9431462567b87b9162f68f8a095b46c0eeab969146a790612b1169f9431363ac46d1f25c2ae9880ee90a362424d8469d69f92d046a7e1dcad9154d41922a457090ab63b8cf14120d2b57cb71571570932ec3249b4fc2b2ab8ab97e9c895b0e26a25626d3f0f64b85a4af9da3244987746c35c9a8774b52f)
(br 141
(k 8 16 0x548d24c4998598bf3dcad871a5e1ee8f813d8f53c3383b8bb17e18633c5f89c9ee4684b85595b3dd510690693dcc529412697852a3a53854895abe29cc9062a5e5c4b28d50a54143254d2826b85993f23e53c31446899166324d73b456c3e4b28cd1334147ba9e2aa414414475210ab3ad4d28256d3f0998cf1dc3dc4cccd0cf4849b14156d5f2dc16d20aa799514ab489596a09695163d4f17e4fc63d2b4cc2444bc31855a722dd6925a292999ae1923e43699a2a290857d3917e4b43194116d4fc5052b3ad47)
(br 143
(k 8 15 0x94a86a7a8e3345f8668f935c35c67ae60a55a45196e9c89c89c9762ea3d84a9e248475aae272a884bd4f14f4753314f14f51c35c7b852a8e1474e55124226a51d2d5cc11c5389758c8b0950cf16e51c8b2421562e64b8b7334564eb0549565f8bb09519a53d5b4fc2ec2720ae549da5644c8c319e2943ac5f926b996625e25ead8a68bda5e4fcc914127e4bd590bb07b25e12a67af69a8a78909765b8b98519212dc8b0ac94a758ee0cd1461468e96e51c2dc8d05735428cac99219a2d24b45ba8e5284685716e5584b54730c08353c950852726692133c5ccab8ab1e2454565214bd2b)
(br 153
(k 8 15 0x25e2aea19361ae558e310553c5d95b4fc57c6493514a3b820a98a424bc354d729ebd8758698ab3160b64d455c9352c759ae0d713120a5baae4d8669c64f850cadabe1ae6497105193e3dcab93f4a455d350bf4542247184d95227e5f9434758105babe4d4b794f1292be13e9a8990ae0a315cc9098b3657cb755c3e547282958a39692ae2dc8e87709320a4c4528c928e539150bba524d48e87b92953c13d5713514f2344da8e12953ca90991dcbf12125e3dd5b0b71312da2eaa795151c2dc770518965383b85193e25c4d8b755c5f4a39ee958a794716e29e6085f86a982988cd18671b1e1923e43253513529461858ca7b1e4ac4aceb27ea3857cf94c52d)
(k 9 18 0x12105489f35cab13f0bf2c627e559261211ae49af60f722ab9ab217b53c4b1213b41dcc926c4fca689709b1c626a2b24d8ee25aa7ae627e09726d2125a53d5f02345b5cc448499362ac2ad472622e6a689f8a922a4d49711553cd756c11d1dc5f83d91d55c1dc4f97b53d7314f29c559760c91264b419e909ee4d94f17612e53a861610ee25c7b8a72cc44851a9e27e11a598b9a6a5f85589f0ee28c2447b16625a9a87891a6b88e8aba6a26a5489f38c25c538c313ea1a9631e14a4f84f98a2fc668ae324c7898ab6ab8ab851ab638cb714d26a4741063b88e9410cd5ccb712e9f99e14a14667852d3515ca711d11d13eab8505592dd6f09a8ae2625d4b70ad96ec78cd8ac8cd1465b99e19e53a9e07715c5f8354559570e44c875a6a26a5f92e19e4d44c94e14e484668ab8ee14e5f94a26253c5f8cd32456429a67a422d4759572dd5f0cd25a19f4b4ac896a961aaba855aa214a7886aa2a9884a8528c95645488d4842942fc4a9862dceb1692a23343ad651594554f51c262ab826c33d314fc90a8e272a789ca6a22a0ee1f5313243c49a93f4742424d8a594e136ab8a398a0cf2e6ab8ee242136668f12964549a92eaca5e1f2294272c498128228ec794b1474b44bc2b87c96e33c31929063336c08978b72945553c2b2a593528214a90a3a23a51c970f90a13542fc6284199e52855c9c98a106678c127c52c5192132428c26c3e454906ab9412dd313dd2b))))))
(br 143
(br 117
(k 7 12 0x4fcd709f8a52fc0961ecbf1464ca8e28e25c9306718217e6b8a726e25cab045a562563684f31e2cc3b98629c772cc4b9322d425c9315623a2accd0930cd2acc1020ca92645384c94611a598bd8f60ea544599565f8264b3146618ae05952d64cbf0754845042951d54427252ab207730c30cc528404b2fca508e8ae25cab0ab5041dcc333577)
(br 107
(k 8 15 0xa92dc8d85489119a152649561132a429c5b8a9314294628973342a4ab05b916608b509315b23644ca913227e8e9165b8b512e08b2425b9561f2264c35cc6504e854c9511a5496e2945a86994e1163344146696e5583d841ad62f6ad8ab064a5aa9946a782dca503496e4e86688b3e413a4599218624c558c91a64a84584596e6084f14518634c668c11b4234214ed1f2334529522a62a4b52241ec5590b09f9472162828d90628c4b95217b28c4985495646c4b50b1b42ac11a418ab1465487b02790625c6d54c23420d1b12e1563d90b10b1562d8334ab24c9509a849aa23d8a916e27e46d6b054922559665f84187b12613a0d64c8a515246cb311618225e598859924b8244a5133264c308b0a51ec25e3dab651844ca2a825342f6aba722824e54f17b0a556c55d534d45cc5ac6b0492428da7e2b646d332dc77)
(k 9 18 0x9c9221662fc5b8c52642dcd116917e44822d052a42745499217522445c3ba5e133305050b312e45c42c772fc5cc5b8bf0a51dc2fcb308920a45a8a14a14a5fa566189089a8d3242ba8508d32d4245630b55442d54513a19235458c992a28a89c86483899e30c1323b98a27e1a27b96e2fd45294a7ab211610aa282dcbf3c41667885b912a887905990a5a84d45dd51179504990d2224315691522a2a482cd3f5641a2a88a93e43dc8b24424420a5b9523c43544296a2a2092979823e8b48489f261a3a17611712e4981dcb317e2b8ed24416c418bf0b33b46a8f612223625cb32641265a99e1371dc12e4c8b5344508bf2dc6484b8a115217e598d206511245877304a796e3540d620cb73241ec6789b96e274499762d42dca306aa6e598468d50ea1522dc9909a96628c2e8f617664846cb716a499a23e81d4859512fc1068d96e2ae4dc8b8b72ec2eca90d51a22fc8d8b72cc2dc8b2941125b89b97e12d2729bae61168b986898594a9058cb30ee55c930570a92ac9bad6156a385598612e678a795928a5044e96e8283f82ac3b85fad69f93324c27e5483b90a254b705a8b316e9fab233c61a3a1221564cc224b74749c9291d416a25cb713a29e548274b715225a56c8d9632cc930859222a45b9560e22dcc33e42dc28c950b72ac6249d0ab28414c5247717e29e24c34945254a93240b747442a7e2ca30ca3a5a46c4a52106905bab24488e9520e264a8a2a64753312928e18aac92f4e41dc2ac710ab214aa9212a24b84b49c92920c20c850f747589294cd)))
(br 150
(k 9 17 0x1423524c410a28cabacac48790584c4a6a214a95e42e646ca390a2a4214690f2b488984196a4bd3929428c5e4850c52a43ad8918612b3aca31ae4bc35c4997eb686bb2a0a55e435897ae60ee4bcd75145085a85590b51435d3358c51c9793730d350a305a9ae9a89aa6e1d64d4b72ae8993228e2364ac8993228a312b4a5e02dc5f986a2899ac60c3274608a344c4cc959133ac274c48c316a529320eb264794d5710b721650c9784ccd726e4bc27c55c9316e8988996d06917e2dcd72646b0aa2266246b94a2da14a3145b9aea382aaa3842b12528558b75941aca398a1d4cd1471321362fd3730d290314694a417e2cc51cb51912dc519ae1ae314730d70492fc44c9b28a3486296d0b705f96e89a8a28e519d606d1a4c3265411452ee2869b8b70a1a8a1355144c93a28c90989294112264458c113628e54a8a28d6d16153c4ac619651470bf12a4d93f42c13662521296a983dc7129426d414c425457c9b0b71dcc496d05b9574ac718770b70ee5fa1614a2dd430f70712942b8528ee2dca93342fc2ae4dcbb15c4d852abe26e2eccf15f30c0dc12a548ab93a2840ee4aad2248548a14840aaa793728cb709317697a261522942dc5388314a27e2aca91120492a49b1a4294558b71462d88d8a3a1626c6302da1646c8991627e1369790b1164981ac458932a44e8a993f2165b8a99463b9ae6482ea4d8a90a959531061936bb898ada17630ca529e4bc1322ea6193a2d42ea989521472949790aa2828cc31ee27c558b30a52d428ace8c2a729b8558b328e42846c9f9473dc5987ba5e4988585499e27d5705990b294648c31dc2a6a796912b55c2944e88b16a2a42945990aa296e6684d855a16216216558648994dcbf05fa5e598c30a91869984181c4ba99a264428a34ccb735cf9)
(br 164
(k 9 18 0x156828236559171751d0b53e435c4c9aa22a304631312664a49f09f33c19a7c8d511d25e4cab2060a626a8cd1f22654713125e1215151d05f9ae30533121266759da06a8f91da325311324d88291213627c64897986154e304855727e4d89122aac84148913675826c75a36a78598ab13e1564544a9926694211d0999aeb589109151c8511730c8d0669f22426a89909f0a12341864744b2656b0609322ec1328e98a33418253d1d1d635c304cd27c46c17690a5e67826cc115225e6b91a11a224334909426184bd2122a3144a88591228a4cab22e85145cd390c34cd171d6455350988a91ae908cd117454c91dc122598ac9861aa5f85599a1564a4469524d8c10c135c23a6091a2e6668d507898aac8564c533c1523049c9322724697e0c11332fd6b08b9824d86b91a42cab0afad645cc30669521aa304548cd1412fcab0eb29d471740a95148a93223a46835c4dad62fc699562d645cc30d511526467860986a38961862668a91d1d69a84d88e9820f1314d709b1325f8999d6166619da24209b18a548c135c304c311b3342ac619421824c4a70a7454c91a426c29eb4a5e1761361223b45a51d1a4949820d23044298a3244a88e90519254a621aa2a28e8c916a3e84749b1223254505fa662667b8998ee25e4b84e4b50ba1f2488a11822a43e5410a91a4555291928b83051728e8d99a26646ceb062a6645c4a46495211d314cd11d25219a978909294cc34d173042aca890b2fc15266826d2f304b335c93)
(br 171
(br 73
(k 8 14 0x2cc66ae697826d2f4741364183b92f2fd4f121099a9e8ea9625ea384bcbf29e2661063b9369f854454982528a914e1dcc509b2fc5acad96e05b23427c9b1525988b35c16e29c9b50c14b2949897e2dc5d9430cd15f4c48e8a58bb2fcb3066ae62625f9368b84fcd704f9ae948cda9e75850d1d03149f52cd70e327e56ca7906242af8538d725d0b05d86babe2b642c9717b1365f84da729794b28611d17642d3f15f50d2107190625e45d730771c64b88e8e352c2eca597e988a58a5a722fc908974a513)
(k 9 14 0xd719a23a6089597e2ec6a82ec9f13213244c8a9aaac8598bf23414e4482ec9f2a45e4990692829c8f90995645d08e9a23145f8628959d635c9904ca3a608cf4d42ed132625989c8a889f4acc50bb1526788993a2722ec548995144ac4e4b323a484cd05d8f652c8b8eb029c9712d2b2fca512b12b3345dd21060a423348b9361768a8549ae1520f65d89b11528d133253129e2747585f8d62ecad8ada161692b2758c4a9e1824d85f8cd6441cca2a42958a284da62475170ba9594744aceb09b484255314dc15f4ac176a6ae64153f09d23a29a52a6212aa08d58cbad63ad370a28c153482a728996e13e16e3b42ec5b9153247c8d54c40d29888d2441aa3149b16a2ec48ab21360f65982dccf18a324174908b71544ad8d0c53353116a5282352b1313044a4cd22a7584a48293e3541226089b12e768a684c9da59862ab2166528949591293b4bb04d8f66489f93918a252988a98c54dc3b8909151526496e8994227d7911a354354a0ad219a7c89089f4a435c5188d19a3145d89619a2ec354c50992fc284314bb0eb2d41364c97e2526687213225ab219a1764742d45099aac99e1292644c4d551c2ec7894515235c2cc4ad4533c4749499a1322420f6a29a20f6548978ee5f83e54505947425d290e65a94a17e1662664d89594e0665443d97e8e81823c936354528ac9229884dc5d93e1aa0fe3149f11c4dc908f617e2ec570bf25d130c514a30429c9f3ac2fc474c535ced04a49b131475170eb1ee45454d2128624226e758bb2b69f898a824a5130908b4a9e5553f28a858828a51314a426e2549b29e42c484bb4744848595b35c2543b9153ad3305d5890995651d01a5752cab4a6217356545054a3a3ac4689094aa689f8f73e45647b9214a52b2dc85))
(br 178
(k 8 15 0x9a8294f144c758cd09fad220a6685493f2b2789514c430454a5225e14316e64a620b7565354541132a4d714a3ac45435d3f18218266852a361171769f91b22a25d134bc3044fd170cd2d246c335454bc4bd4f0f150d1d07ca2e1222d25141c5132a41c4f111d3053f0899928a889aa216e1e46683c982312548669f227e64a3698833445c6d4fc7ba524987b95922e33482a8a5647583acb717689a7e17e3054b060ad23e489ad2514c0952334334b4aaa19a5154146c1dc7caa214a3e4d119e2ad4518a28a504a914d2a23dcc115923a3e4cd4ac2a48e95912615223a789552825f8504a92ec2fccd049a3a60a5e4542940bf4fc62ad227e414c10c1152315451a414f27e414528d2b48f25647c95122a9889b86688b89316e608609d69f8f74a485)
(k 9 18 0x9545c8aab20954aca891b4dc908908f10b32446483247c9394ac8b986186718ba90553c324a6975252242828a326d3102152912b2529c94a26629e8da0a0b6a0a98915324cd04d94f4141229c8a9242a6895ab226e949d62b21dc958af9924d426a6189f9924b86a85a8e34d4f71371292ed4f0a90d52d45d89c9868b84dc5aa725a457c64a42256324b4a7e26a8a96e8989886297526a2d53f131454a5898a3a14b3047b9661666b8b628c6782cc5b05b2a4cd19207726cc516a1665d826d970cd17ca78599ae5586486b96617c9704889747452ccd11d26a6b89b2fd2f09b0b6a9626c9f8bba8a53d2f28229a0ee66a722b616e9f9d603dc9b4bd4d16e1228b8ada82544a58598a09365453f07716ea78eb4c51b11715b35c7b8c48908c918a2ed4d2622624754109716e9a92f15b0b622d174fc152a689aa2ea58dba9e898aa8a3a725444e53729626a12a2953907752d170a525e4dd210298bb166488608a538c958a392f09545cc305ba8e45c182908f72c69784e52f2d29f95103da429b84854d2be5444bd5346c4fc64a2a4da622aa294324295175644e45d1391a44c50533426c26c9ba36a789593715151c5449f9692724854d3ac544aa8b5a722a698890abe25657ca784fcb72be9b83245296e90a9a15f4dd2f03054d1aa9c92f27e27256464a628b85189c96a304a89154d51328573)))))))
(br 124
(br 141
(br 100
(k 8 13 0x19a54d812ea634998a99b2545310cd4ec4c54f55436453d750cd152988988cd5448c87192b11290a9a14f1d41a48515529e4cccd08517e9d82be7b9212144da6249c53c42c5ba6230c9d8baa4e4a819a4c4953641a46d06d2156509587baa29986c95249c13698a4252a5a0930cd4c5650855242fc29e5b8a726c26d27047a4e438c306910a52898a569689b8a910a5e4b99554ec2a2528a70712ac214b70710ab215270a523457c49cab14e4a8af84794a49ca936545)
(br 91
(k 8 15 0x14534c9989d1a213a6183592b12d5545091f2d41eaa2818cb54b41e5390d32a42d49d2c41c635937145152aa8a791d28226eaa9393641dc6c9421391429b9662828fa0a14a0b315f554a55145091f0d94c43651d10e2bcf71364fca995514a988a994530c534a2a562629b869ae616b2e6718b9a564dd1d15f2721a6a38af8d323a9b869a7e7a84c49b9868fa4226218647498a5a24c4b4a282593725a4fc5a89f90e5484fd2928e54d390b5484f52fc4749989b88fa569681acb55045d53109f97e2669b94f23eaa8bc8bca6e53c26c26cab2b64dd3104288d26d5508325a4dc53435956152aaa3e6c84e47711d4dc418bf23e4ad211411412a29888ea6e1b29c9660bf5e42fd5513f06b62d3708d0b2a78a3a5607126c428a917e255310f715349cb3514cd)
(k 9 17 0x15e4886785897eb685aa8a1424d84885f9627a85f83d4b126ccd0568b523c5884aa3e11233555142244a298630e19a23245a6e2a6bb834cbb9362bcc38ab4fc29e5891f09b33447d2b49c15ec793717e2ac3352b12b54cf70bb19a2923d4bf2aa0bf2d47b9328b86986995e09e13916a4c88d09b2c4f52765f88f99a0af49c4d85691f334a28b533c4dc71896a5647c3d45aa4228a16a7a97e61a8e2585a8bb09b2fc09b2cd2716a4c4cf03b92726c509621221a24c88d0b534c234a29aa7a8568aa8b323e15c479622fccd127059a3234c95a6e6186784d96216a2c4f50b13344842427a96a1c6a584b99a1ea5f84584d9ea58986a386c8989420c3515270d9474142619221362ca568a916a66816a909860b530cb1059962234cd3d57d1741275cc53cad8a720aaf8a29ee2b647d2111f2acbb16214b38c56cb10afa0a49d3707f1629586c82393642c4ad2712e4a882a3e0b30770fe4ed3707f4ad5f13b28ea890b07747d2130c106578a78832b6478aa92e11e55861a6e1869583b8d910a4d83d89b23e23c274772cccd12b2aa6c8f71274b49d84b4f72d42447aa725989695a25c2ccab23e1270e25989b3342ccb13444dc9485a85a9ea9c9310f50f21a42a477186152578aa9754c42c282a7616a2a51d48416a58a5a2aa15296896a16276b2a8a1391667a93123a0794841eaba9522d5551472564dca893123ab29451fcbf2943342ac9f8d10ee8f853cab26c5388f8f50b9a5e45ccd12f4ec15e66ab65985a8af3545d82bc59a966781dc9791a51c28ea8a7e1fc1dc9794708712e9fa1627e4d851521272474554479364c5170a8a5e28aad93b2cc2763b8b3464bf0bf12e08712e5fa8e5dc2624d8bf0874fd4f13f28e8b8a734c93)))
(br 144
(br 100
(k 8 15 0xa50a12ea25a5698626e2b4cd1270ab0a549c590591270b25087930c1562c99a0f25388e2ae116ba8478854b44f4792a26b8458bb156578428d703a8ba19a5685694a15e4291e13b0da2bc5291eb084dc5d10aa28a68a515a28a4295609b0daa283c8755645852710a7191229aa692727a29ab992b23e14e9a9561ae47c5faaa29a15e559555845cc22e6c92723d450950790fe29c104612941e4ad0af2845cc9b35426c9393b38d7b0a907f2ac2b28f97349c1aa5289390aa285285f9aa9d8b093124e5784587b26e1524d48c95611623d3b35cf712b04da624bc6b88592f25666856a6e9684d8a50b735c8513325e4986b86d10a26e554295453344ac5091726e61aae1422949b8a68a115a2153112b26e26ea293625a4ac9b82b489544cd04496e6b9b22624dc11e52a8618650a7615b35c9893b2bc73)
(br 88
(k 8 17 0x8b1a6116618390551553d454caa9475d45d11d2760ea26d3104b2bc464f55ac1dcab22d312764742e89509b5156b17528aa389caaa3680e330d753d49c85d45d554a68228daac8698475451c64a4bf24c26c254af1ea35ca903ba8a143234a2a0a3d44a84a55515538c9b865154b70329391371e4bf1865287187311e11d0733d5590f54b45587aa8aba98908faaa9c96a1ae0774ecd30d34dc3d49b16647c1124dca316a136294730a51ec2b4a29269684b46ba6649cc391e25615a26c7312d23c498479ea4589489486d35c9595e15e4b4134468653d4564752accd)
(br 84
(k 8 14 0x4b44e51f29423d3b12d12d2aca293f19419452a521569b96e6b94a35c498ab16617e9688b3d425a529361350ab294bf2bc1565789f13f17e23c8712626c5145594a5d8428194a52fcb50498b54a44ac4a4d72dc1955304e4692dd3709323c26c254d706b2d4ab34c47c9d8692621364ad1d1272625793733c4b43d4a28ca12b2dd370a511647828a859064ac2dc498d64dc2944988726c45a7e12d12b3d4b726e23c174b534c20a948b094a5784151f1b23d424c8f86522c534828a52bc1c52d2accd)
(br 108
(k 8 14 0x26e5144a8b30e323e5cc23d5f0ad2aca297607910e1cc498ab3d42dc9b15e5a8328538e62a68f94a14a2ac2844fcab214d702dc5d0eaa989990b22e49c3a9c64dc1dd430fe4ec8592723e4b48f073514585372941d4166b094a5584a8ba88f1745d47513528425423caf0ea9c89b127071a6a26c479551e455475584164892d4c30458b0a8a32832aa211f25a5b829489544544ad16a398b09374fc5445a8b315a16a9f8569164789395e12a27226ca510a2d41c4ad2accd)
(k 9 20 0x12d15e3d423e23c164ab29411e528aa0b2328348512544ec8d04588e2e8578b524c611391b44147a85b8932d45f91f14a5685a90a16a2c215caa96e29447c9697e2b416a3287a92d2dd4505b8ca248584b512e27c234af15a2946ba5226e1ac26d4314314a958aa849ada20aaca3e35c7309d91f1365288d12623e5f849d430fe5691e66853449c5a9c64dc4799e24c528ab0af0258da0724a8c225c1148b1370c223c5d0478ea1745504daea4d41cc5548f34c4d52d2d411625c578c25298626e1861ec4f88d126718a51565985283098612b38c398d309b4dc559ea0e31744aa625b84b4e311e24e558b51432a62d55f09b34cbb03d4a688733c3d49a93b0d34c41164a94a618b5184d505f0af26c568870572dc5a8bb14a4285987311e0c25584295e1b46a828c458770ab26c28d2d1841b48930cd728423e50c26d371cc6b8b306b8c31dcd723e7a8fe2ea4d89329414a7a93e18617626ca528c13547c9389b25430c8f1ae5786b8c30d718d2165d43daaa5293b2fc24c5547a93b26a2ec4994a14a939666a830c732241cc6b96e1552ec5290a03906a84b2bc750af1ec2bc2585d1a44989390e29c23cbb33c528aa9351553543d49b98d1aa154968ba26a2b24a89592722e4cc5d5d4a687aa8e0b31d44dc6926a1c698834a4e0ea34cf512c4d48592713652986071986988a51372526b871a4e5b9420f51261cc4d8a509a9ea17e52a766a91a0af08ca3e584959732ae4ec5798613e4dab22964cc9d92b26e50c42a3a23e9384782e93e14e498bb13710e6984384f85d10eac84b28e618a53d4b505b8969360ba2ae5d9ea1c621c5b95e67811e238ea3542dd350691434744dd310e33d4544d5174c313711f354354bb14e194a50f511a0e62168f94a2dcbf13505d3d4b52b479)))))
(br 133
(k 8 17 0xd75249586b9262849d84ad3136414a0d94c52b252a289494147d4d2b6584a28bf25650c17ea2a620b750d3d2aa66a7e23e4d49793326246450cc31ae1314ad455444a4988d728a4654b0d70d751435d3b071a761362fccd15735c4d4c34a4988335430a527e51d4514228e51426d3f4c52b1290ab54c2da6690e13f28e6694a1160e622c41aa61dcd70c8aa698a3e96816b5146688f59485142364ab82ea98a8a5f4a98a995f0d65589e9423552b052a524d44b44d4648a52ad531aa8f8418a708322c6a86695623c13a5b93e2922ac9b0478a52ac5b99232e4b48f9866b86c8a10b5524515310a29569e85589894a2c45b8cf14921c27abf92b30d2d38d27)
(br 139
(k 9 17 0xbb3d43d4a90c32445145782b28e868a82ba9ea34cb50a29862944988d15e2ec2eca909e9862bca094d1ae2aca296e6c8a18d33024c47a91d28a55413a35c9b09d50c548a295b1365b84d95615669aea26e35c524ab23eb18478771291312acd723e5799a1ea17e474a69550b7504989525a96908f50498847a7a2d24e8b4aa614b17e498b296e2945aa52169474b693d16a5588e93d2925642d442a52d282ad4127a4c57533429a7a85596926e9e866aca2d4474a5b0227a23e8e9315d4d91310c90931ea364b735c35c8f14915b1269897e282554989c630656c9ea6e13a244224cd15219a6c82149b10e5a82dd6924c6484993d2c5435153f05a85889d4c450c55d5f2942ccd95142a6a08bea625541569591f4746348fa5225626c4f44da862b63b85991e1265fa8a668ab86c89b4c4a5855a3a579ee16e52450d291754c462c23c6b9b2296948d513f38c0b3664d92d21b2578669ea55c9d056afabaa7a19a4c4a916a1ae4a45252b0b338ca1a3a19211e05f2dd4326235c5990a0f750c9f8d70ab186958ce93a6c82be6698315f4f4b71612d45d9ea1862ccb5aaea2a4e19a1363a89515e25647cb298626e988d51810b711f294c308f23e4dccd0cd15eac894ada2a626c71a62262548668af2d55509114715e524aba4e0a10a52bcab9225cc5d4b12aa988488a10b114236ab20c31ae5284a9662ecd90558b794a554d7098aca9594326e66a7a0669662ec23cc33645f89392b1dc38c598bb1a62fc930c5a92594d716b1433653751539)
(br 140
(k 8 15 0x9a8a891f474b51ae0ba8d5544f527635c9e93527427a3d49d5a45482c4f51763246b8b71265254505ad6928e23a5b8c92a4ac94927a2b21565649128e1745a84e96e2b264aa22560d75942742f96e0bb26cc92142cc5d8c31623253b0a39a633c52c6996a2ec5d4b13d45645aa92a2a4e09392216a8eaa216a2922d5272ae24d451ae274549ee2760b3274af09d26a6b8559ea0ab4ac999270934bca3b162de47aae93a9e23ea394b12750cad86ba662861624cc9aa9e4f82d51f2865993b0f528e97a52143474a3833cf555c998b69472766183d54749ce3165056aca618648b735c214b504e9ae9a822c4fad62d49a8b73d53703dc9b4742a4649ae2567a84c8b130c3dc2e9470b513a5b8b11925d5275152d)
(br 143
(k 9 17 0x5a45bd4114d1ea5ec2acb4a3a1ae9aaa635454d550a6aa69b8558bf23a5f91d414baad2554988b4a8254852b12b495529a558aaaf62aec496e11a5a56d0a6a52554b6b4a16eba84589312ea199a4d435c4185651d1754d4ab14123c2ad373644142ec2ed5327454c5b8b52ac54c54c9d5645041c5531532dccd0828af2445a8ab3542ad375453f09f9922bc598d111d2d4365630b716a998a0953266262ab9370c08b755d293342fc4786b8d915308d244cd2ac3249aa6e14a344d511d2d5513dc20c2ea545351354c49d16b2d24eca4822d59474545354dc2a6ba96d1531415456514156410aa9959474a4813a6caa69a9560acae65047b84893119282aa26a822c2aca914a2ca8e99a19a5ad6d13a2d49aa529382dc5d42a4b73d45a87a96b5b4564a515b2de58c9f927594ab1650771167aa6e0a8a6ead89bad64ecbdaaa1ea0cd17e7aad26345a56d30a16e5a8b294a1661522dd8f2f6aaa5214f2822d4ab0f5555350528294552444a8994d42825b4a68bb2448d14d4dc3f83f8bb554106b99552d4d54e466c30c2c4bb4a424e58cad9434a45cc418939662fd5311e2a82aeb5a4e9b89a8a9ad627e958a52ac2c6558a992f1544d5375445441865444b5ac2c45299a2a217652ada17e33423c9494a2e8a8a8e1662ed430528a9a4e558a991e50cc914324c146274c31a2364648bb2669a8e21692824fc4d54d2ac5bc8f04799a16c2ac830ab2fd530b58a52fc1ac9912622c5887a9661ea5d8ad0bf2d416ccf4a42fc6686ba6a2ad372a412b54c5d8661062565bcbf1163987b820ca913a106528b5133214cd09d2fc17c4582fa56519561163dc56cbf16b17e2d8bb0a316a55a520c1916a98c1a7e2cd372dd2d)
(k 9 16 0x538ab0b326a9b8e327e14e4fc50d6f29e4dd450b9a6a1364d54f0a750c1266694326a6b89aa6e1ae28a5f92b1c69fa5e2be2be4d95f4b56b0bf4d42ac5da5e26a5155313712f365630afa6eab9510d70ee4dc718d317ea584b4a8af25547194f0bf35d3b09b1452fc2fcd72aa53c71a7e19a5442cd2d1514c452c969373649f89493755c2ae59a8a959ee29e1a2538aaa8a256948948698bb29c6055750c2faaf93f29e55830c7712d1a22be6193629c19a4d8a718655c9596e0b74b4d34dc16a688a193f29e4acb715e1a22d52d0ab2ece30b127626c364ab09b1312ac6c93d26e55cb715f26e619ae99819a4189b50c5a41ac5705729d37015abc8a49369b89b94e584948d616e4dc07f5acb093610a5386c96e5f54550c6506b0b74acab05295e3564a4214a71561b29996e1b21e4c335c5843dc96a6e244174990b125a214ab2cc62c5d85d8b550c1326c89114a688a18d930c30c4c81ecd9186528b712d2ac5145aa6e2c4b338d27)))))))
(br 104
(br 122
(br 143
(k 8 14 0xd54dc43a862ad4315645c9b89608d545470995642ac4e49491a498ac9431665282726a91d54420aa884e9aaac8991212947f0ab0b31472c49b8a39562584385392e19a5592617e529520b128c6784397628216cb308f51c62454d211694acab49c28c474bb04897e4b4ab04e956608a914a27213a5f92d2645149c9669a88e851c5d2ac564518ab2644744c8bf1d424c8d34c2823649c8a0a5a272b293210a24ec58a6a364688283991a28a264ab15b1325c51b08b4dc2352908d2b25c58b0d316611a5184c8e60fa45aa62b85a89695224e46d8b132588224b1082a8a4b49912d27252aea25a2ac1769fa6e15693929474b7)
(k 9 19 0x54450c55d2b4b45fc959434cc50c4cd554dc2cc9b859937584544d50b54a5272aa5649aa6e23c5989485895935455ab61b2b5849c4f4ab2cc3555b26eb985f9272b64dd4b0bf2b623d4709ba4e9f85f8979669d824e4f9622d426cbb0d516b23cb316ea182c434d292fcac8ac84fa3a35457cb125251d37011cab9364fa869985b83e96a2a45294311a16a948515591894a4b111d13f4a4b3025cb32c4d54ad210b709489ba9a51c9793654c54c8356ca78316a38971f52b14e0d614f5c4a48ee1aa4753f2a65f8af853aee49c53cc5a8e20a2c53723c0d32a24ed372b613697ae251c51d4909d94d2dc2fcb111e0bf474a693616e56ca50b751d3f0a3a6e4585f81824ca9e2c45289e96e5389b2e6136adaa6aa84e4a716e2424fd5b09314a9785ba562724aca4a4e59a361291ac56c5b89995b0a52b62dd1b26d5507123c4fc28a2d52956cb313f25eb988d8598b74f4a59292825152b02ed5515546c0e6aa8aa9369fabe9b83a8bb19a1365b8b350c19a949452921669e8b4a56166a0a4e14351493a6a16223ac483c9aa0bf5b49f8b4a8612e9ba5226e1d45988f13f0f2588a5156aca428b85882b8b9a36252ab88da4e5b8c39732ec274678ac9351264f8828c38834a4a993706c9324d96e0e65289484d94a5a82e8a512623a25aaf96e0b72a43c93258a8625e4fc5f4acaae2ae2d4a512949c2fc11a939769a89493914f4b41cd3f13f46c25241a4e2364b55f2dc4fc4fcb711b4bc5155725d790b708dabe1aa438972a6294471572fc28c5fa5e10693893a2e05b916a18a54dd8b02bab211a4a45d12945c9a8828d50991aa9aa4e24c24c97054abe2ae948850b1124b72cd13))
(br 143
(br 117
(k 7 15 0x5641acbf15a2b2598aa84b0cd16a5955923a1669684ca8a14e13aacb1e5888ea4e4dcab8a72cc29c8712e25e4a48588e9665f82fd211eca50519452c45f828cbf11652a8e1372641322753b03b932a884c8731d42648d2fc5d84c9669a810e9697e2a426a4e9762a22ec47a8a1464b99212e12e12e2b8a72cc93135046ae610e28eb997e29a47a7e28a0be9aaf614713ca70a693517c24ca722c4dc5252713756c9a92f2ccab)
(br 102
(k 8 14 0x2b2162234ab1751d43f95915625ca2855a8e588558ad17e2cc750ab0559628289717e4385f8b32344b0a3959414948b11472aa2d44290528c29a8288e962468ba0a905f4a4d311e2fc23cb313a1a625c59a3615221c21d2912e55894855a8a4751724c2ac2ad4514d4b41cd1d09d1565988ea5252845d3925a0ab26ea69591654a44a50515caa89c94d32a564b29291530b14ad8b15127e828a55141125891b2a61d45589c94aba8a68a691a08529a46a8a2940e658ab2145504ac921415330555272a2505532564b4156ac8891412a46c9891454a53f474b7)
(k 9 16 0x504a28828754d41452cd052642865d83bb0e5cc23c6b04588e5384d49105aa6a5d4a4ab227e22d45058916959561e22ea559292dc08e3f84888f26a559464389a84d4f14e4b284d4bf4a44c89aa0a5342cc2a69495915950c225651625b87b0c92b23644c8baa42a885b87b0b122ca907b1161165b8ac8c92522a49597e1e229c4e454aea5583f8a90d92dc990f70d52d49c9669aa8a11e12a28c829212ac2a63f9661533644294e1621594ecb31dc42c5b86491a2c48b49ca50d50d52829a8a889aa664c86a9260b54fc3552756426a9f9593c426415a4ca6a565450a90bf2d45141acb549c2dc948ab3044fca29b22a256429c51a4e15616aaca7e0b54fc4d5452fcf10b996e24c5385b8b12fc2c45b9569690e14e1161b2538a32dc2d4ab13f0993c49692916a1564eca92565f83f87b0ea1dcb329426a5589b8a2a0a2ac9496e1451dcb10b706b3045a8b1564364a509d8d62ac948f124c304a28f125a2d4b31f51d0a90952c44d4a324c8b86710e2448d8a89352ec2949d9462a2294732fc4d4b34d4858a911724c4c8549760731b45f96210e6783b8bf28c458948969e2598b617614561c2ec4fd87544cb90e052aa25faae45c2ed275cc0e65f8f10bf46cb703f9660a91325b85b94a3248b17e0ae5193b01cc8d2dcbb06494a3d89093b1769aa6e16a2a419252aa22a667878946236598b701ccb74ec8d84896645c6b01ac7308d2ae3e8a52dc8b25d13)))
(br 108
(k 9 18 0x286c4a6a214669550a1a6aa28c4aca236286275135c44841213acb309d44c27c5ba869a890aaa3a8ac88d1743ac176a28a28a2955334b70ad2448d0eb2cd410a29552cc9680ea4896621d3521646c0968e62869a8d62cc1ac5f1651f5130515135049b2dc990ad1132641164c82b49307d27a0ca2a23e9324846696e229595145145508d05b91a2ed432aa2cd3516a0f22cc9f27d591f44990629c1e4872d45488911a24444c9903e87920c438a71542ac0aa598ba9e24887190e1cc3ac3c48726ea1a6a2e82ac9a96623426cb50ab2b426a599752640d616a718771749a82e848a6a5993e15a2cc6094f14f2ac8d9260b55645649b09b44c66866a822264c96e3aa3a13e11d1511748bae20ba1ee4293d5645656108562444c909174e40ea2ca6a5a82d48f2ac4ac27c9781ed4545c49d3d5649684852f4d43dd1b13513554d130ad29a0913c45d1321228d83d9561c61fc75474b309b94645c9683999a4ec4752713d19a8d866a163122368e9454841c6a293b2424e4264b8a5a4f450d35166898958399534848b842a162163a88594526a4c83987d0ea8e84747322455ab25b94a16607f1453dca512629d1b04dd1b2ccab09b9661324782cd3729e55a4e27e14693a260ac9352424f8ba26a4689395624cbb04da6e171514a52264ec46c504b8a6e1c653c2aa9f84d93e9ba668e91926a23626c55a4e2ea6248e855889565212dd05)
(br 73
(k 8 16 0x25e909332cd594845f95b26a50c99a8a2b62b690a5217e8582f8e345c5c494a9e5282c93f2ae53d7912f554bf0a7aaa5289f91726c3e8b30ab1361e24851714e27e16a598599368d89fa9eb9825d1b14e2dc4fd4f13f42c5ccb591b2c68b9c60d345c45c831c64eca792f10b29c12929d574cc16e9f93b2cd4347456438c55a5e16650d1d08f1214a53b097a421564a447a7e1669da0a06b12d1f4a1a528582524b93929225e7b96628e3dcbf15b2dc2dcaa93f53d1b08d855d5b4a4bf094a7a554b317315f56d490a4956156b985492e718698b716638d4345ccd0b325e55ca394f10b236539d613b25ca585da5e16e20c2ec46cbf16e2c90515724211616d3f25c3dc3042c52127eab82429f85f25cb71ad790f7242c58af8830b60a64b82ae4bafe4bcc38f713f33c6b136a180975fd431acb984f85b92e3ea2e25a4a44e84282284e91aa28b518915a5284b8aeab85fd3b46c26cd52cd13)
(br 59
(k 9 15 0xaf8a91a69d89da4e2428589da3226eb283354945c42c5351b24e9689f8a4a2e49c4b446c938608bb2b69d91d127464e30d508d3248dae656cb70b128c2c49f09f52c4ba2620aa48fa14a5fb3a0b14ec758a508d9c61c6ab9492e64dd270a6a369688da0a0eb524ab8b995949d2105b8cd55ca282c4cd26a3245fa928b8cc93713712138ca292d0b1335490cd2ae525890f13325245249aa6e54a3aaa85ed2f5148584c9e2514a90cd1e51d55c9c8b2a324d42c83f0aa25e35a2626e26a89a3a23a9389aa1616e49c9a8132a296e8982dd1332444ca54fd2d16b16e8d8aa85b8a51334140b2a291d5655726a908a29352362fc5ba2641446d0b26a4c8af8b1484484a7a6626a26e90a4e15f44c5153546413f44d452a22443c921099152132528ad4b414a899373351d4ec3ac2422ea3a216ac92710b4d464a92bc87192726c758991134ec4283a89f20a668ba292085182a493204d9aa3c89d2c55909d9223ad3516e23a27a8d9132b65285295926e28244d271590a9295210b11592266aa320589aa2e8489e22951d0e311d4dcb7093a3a4ec565211373ac8ca6aab8a685896e14a8e8a2a8211d265354b4b3)
(k 9 16 0xe30e323c484478bb1352cceb0e61462dc4b8fa26a488438eb42c1669094a16e0ba2665ba422c45299a1c61665b9430a316619a5b85ba7e9582cd3f2ae5f85fa9e1669b8948a911652a3a1872ec1f4a316627c1f4a18c11664d4971431669b8a295126a7ba2626a44c4d42545d19e1322ccab0950952643c96e8e817e9a88e96e4ca5208ead62a8a188911e3283988f16e4a9622e648416620d732a42a859a2613256856a1652853421c651652d4b104e9652c42a51d0908ad50c3d8a189b0f62fc858b354d292941134a4a54d451450cb526aa089a13512a7582da4e0bb1f51309d2aa254550a311622646ca9294c94b4136564599321ec4ec7511a0cf93e949412b2091182aca0a2b22824a4b3113414991741364c8eb11a2364ecbf19aa3848429c5189f2d429c1749b09b14eaa8910fa608525592cd2713d44cd509e93208baca4ca8a2428289e95905947316526c99514828398874b513105252252898a9a5a3e84c84384b4991f5134ec15c2aa5952923448505105224415592826696e19a27a938aa8b33c466a525a42fc66aca8b8a195716552c2cd3d44c8d90514507b0e6448a948442ca2893a7a0f14a5131594853b05b8b68ad484136a9a3622693856a169488d932226b2a5a5282fc47a425b87d0b721c4188f15a28c21cbb0a3295270a2a4eac85052d2161368ca9e0fa2a42ec3e86b07d27eb282a65baaea1a8a16e1f45d8a307d07d2dc9b07d2944fd4314354d2d44c2dc5f85d8b71cc0fa8990e23c10e47a4e9d84e852a5a11b2954515a11a09d44c872eceb32485))))))
(br 89
(br 154
(k 9 20 0x2a43d5450990a944d2d0b525a5085b88d13e12e61a420ad1a447d4529213e9689094260830d3d0794e454861a5a0da2848d0790cf2a49912d5141b4c50a12d447c9d94b2ae4fc8b92727a60847d131272266c95714247cf724444c6093e1225a848a760b093e6084f96e6b85482d51d23e4c8a291a758a89450954842264fa5a61a6e2b8a509f85da4e89830d3b126285150628a29864c95111325a608578c11228a83ba321e449c829b21825d93e2321e444c7687930c304a2a5207b2bc1ec712641323894a5a85f8c114213223ec094509955c910bf2bc0f61224c98a24c5b9b214b24c4649914a6b9ee4e8498a5867a5619e938972bc5f85ec90a4e5acad943276296958b709f4dc4b98612b27261a2e09f22eab92b0b749cf50a2a2e22e6c927294e30c30c326449d590578a925a27a6ca4e0a51825792d0489866c84595295a3a15f475430294d949d3f12b17e24e8ea764a449c24e6c94a2a5210474990d226e61a568c85f817c6b9ee2d49c87e18a3048d08d69c2345702a4bf15c9905288d4ac8c87733c22cad9592c649c9d96e8f849cc514b12a8e8bb1ae09914a2340d64f8eea598618635c264af0d724c528ad96e5fa2e7888f88f94a2c67a8eb02dc830fa5485f93a25c5449135c5a84888b93724e6c8959ea14a9784ca3e24e274a130c0d94c41f52724425a47d273ac65c9b98623e948f5304ab0550bf1464748c9e213aba9510ac94228d150955144642522a81e85529498824c795641162aaea2b28a9422b5210a507b1261fca12d40af484a122a2742722a8f2514690369862260468f22fd572bd150bf12e30cf128a1155ec9d0c30a12941ecaf2d4990b522612156412a93a7612a8e8468b525c9895e12e24e2b8771491fc1fd1f113274c308994227452c930772328f8499134ecd701f55948493849a7213918c99127274f5304d5)
(br 144
(br 118
(k 7 13 0x26c1f44587f1a45b89c91a4642945892d10a388234429e25681b4f529222e4dc9b0cf1fc1844296e16e1b55913d0d726c2387112e1fc5b8d250825a949425a84fcbf0a51ea9c84fcd715ebd8969761745a8414af0b70fe5299e5483f81c43fab20fe508b228a468b713612626d3915f3549707aad28b8a708d2dc26c5bab211a9b846a7227c6905590a26c6148d0ea2f66a857a0a2d5290239ea1564287589b1749c88d2a4c1)
(br 91
(k 7 14 0x54c54c5d2a43c91905292b27625658a362568f878aaea687894d15646d170b1095069294f10d92ad590ac93e26cd90d2234c111b2b45282aa9b8e31e4b10a704aa362b9520d72a42a4a52b2077294d93c4304214d90d92944dca92ad1d13714d0d92729f9370a74ed1b2861422ac9da4e18671a0a23e41417e46a724b4f52a45547511d1521823488d13e428828a91e42aca50a93c45685547a8ae3c4b10d7106554428429e20ea618c128529)
(br 82
(k 7 14 0x9b50c5689b0b24785351b18429a7b8678bf23c4ed370f7474a90f711e3882fd1b4a422c548548f71fc6b8a717e5585f8f225225255855a9a564a1096abe0f22a47ba3658807f2b4b110a1422a8f21161fc6109b2b25a9aa2aa22ea681dc8ba9a348a2a4e05d534a10cf1762855907f1765885882f94d176348a69421c88e8e212b1a48f92d27649c56a52095a3a5349d99e5483882f93b272348612fcf1)
(k 9 16 0xa986a895962ab84694e57c4753708d0cd182588c311f2ac4dd5f0d520a67a4e23a7b83d48e9568b822cb1095a4e5084d9271270974ac8f9621623e833c752157b0b10508fa4da721827b84a4751561aa8e96a15625425433c75284284b504d83c8fe5086d0f51271363d4c12141425a8fa02a942bd9391a4182618850a12bc4d87d0d24a9aa07a9aa23c790fa12e9f89506d3047b9621cab21823647912a0a256a3a23433ca906c98623a4f88d5c423427cc15344143c9422325243c8b51426a8508c119e1ea9da5203e83ba3a555491e41e450a722ae0f250a9a0ee8c846cf54a41863358709711a608afa369d8a92c410526c6699e30c26c7a85096a116349aa0e31e4508853642846a92a095474254e309512e13e428a103b8f51fc508979c64d87a94e6a84fa52608f21d47a8cf28a2543683c9394545d83b8f50fa6a83d48b3341c44584b8f21ea4a84a8fa0e22923e89526cc12c5590828968459ea454b10ab3645499a0ad4a44544588d05b2544f9620fe24e2f91f1ee2328b88c94e5598226e4741dc47a4e2aea6849c770ab47d0530c2762a4949622eaac84aa9a10a1427a91523449c7a8459868299e09b2c47a846c9b24e4647711a2142144584da4e508b509b0ee2545083b93e0ee27c2b9ea1ea539826aad62e82764bada56c56c22a6a92e1625f856c9d9aa6b84b956978a194e16a3c4558d50509aa6b88d86a93635c788ee27650c6b94eaf86a91d2522a26baae14546cf706a9ae4a428a2b86b82ba8626cd555c4fcf744c41425cb114d2ac78829d3b1ae0f2a89aa1522b4a1a528f87a8cd1ae1623d5292fa1ea4a466ab21d41529487a9622266091a1b233450cc11622a51d45c93))))
(br 139
(br 156
(k 7 11 0x364579325a8a9b0a2fa294d5162be9425294236932ac87f564b4962504505575542bc47d552ae94830a6cab25048f929292a282e8b1a8213238d59454234335851822aaa483c4a5292628aa97528a314a91454a42568f878aae2ae4a8a10c3524b11aaa68499310bf47c47ca50bf2bced)
(k 9 17 0x6c86688fa8a4f545282244aca7e3644a49eaae27aa5ada0d94fcb70b696216eac8d5282315151492528c86c87aa8a5544f5591292841dd571595252707f095564488564b11452645acd51dc4c49495921476849d69252564a107731222a4f4a294b5b4624b714b46452d2755c256474a5a4e077474c5232099564a98ac94a5b9413641749f82e8b59aa939591da2a4528a99572825b9193d4470cd079175304a28a29762e89596e3644aca506bab636411e2d93619a558608d92ed3f11d1b22aa669191572b25254552c2aa938ab9495144fc9b92744c4ac4ad1d18a5248c9372522854b3c4564514a4a561623553125e1aa2be50c4da565146b8a194549c4c4aca7e2b2a086aa5e2e8979268a93e27a16ea09552b223c214d525228a5485553113138ca086ca3a3543352906cab62dc56d59336a2a7e0c52a42d27a9731526089499a0a9a7a8e9b28d8a695525205fa3e948d924ea28949574fc25444d451452fd313c40f21a4468ac9222b2244d94745643c9623551564424c8a830c4bd1518a4cab23545282c295a2a286a28a18bb1369f8a94748c8a48990bb50c50c9f9b2464a5a7a2961263049f8995143c8cd4a41364a45d18a1325488e8bf19a4f4930cd15557ca546c1455245d0719322ed591591b2a083d4994a4474948ea2d66a8ac94a9396a0b14c40ea488e347412c4995e1620ab244244aba322a44da3a11955c94a26159162a4a4e0934a4af30417e4985149113649cb12ec4c43c44c91d5642598a28a26244d572dc252788ab8c5514a51491594c4a0857c939568e88e95223a514589411524689e91d29429414b50cc1514548a5b029499a0d227c2accd16e3144f43154d127474a511d1d43143aa8223a31499364f7))
(br 149
(k 9 16 0x252464464b11aa49c5151f0990bf38c558d54541d4788b8aa233471a3a1b22d42649514912a4889c962a08cb899454a492955ca091d26e3dc26454d1f49c55c55d3707949c7ba320a717e8f95f26e23e938f70b11aa8a82b8a724e0ae2d5371272ac29d5f4756b12c145654f104ca8255849d4138c12244d4518228a7884ca2a5889fa5223e454428b51821e4d512716944c5045054515f4547a93228a25a4657112723e3dd4111323e2267ba9a2768a96215744c668f54a45148989da2a3d4304a73541563f9194dca8ade157564a8a4e47c7189389399a1b28984f9367b86294e12a1462d47d1366aa3ab58588d50d51522842c55955c5148a91d2649488d9450a9475490939e222ac39291271866a8a2a6e9d88a861a3629c475271aa7aafa2e81e2aba3e29a47cf707b9e23543b93f25e57d1314527a4b53713b49c3dc9b85a9aa1621ee2fc453c42b27892a13214e6c95614b17e1dcf12a51d29450454ca093228aa688d11b29414a6c8991c68e84ed1d08a8f2264570588d22648d91f27413738d1d09b93a529b222a2651904d97e33426cd92ad7111d055a3a4289d099156528a111a13223541164272588990619c68e88a88a9c6275590b15049504ca8a214668c14a419aa092909510a2948c91f534234589293d4514bd8f7474a92dc3c496896896a6e1e2a88ab92d2a2a2a3a1ea9c89ca5e25e18230cf546c26e75a7e04b9e2ab8b711d29a5053f26e27e9d85b9374b51314d28a4b49c86189755c30cb747ced)
(br 164
(k 9 18 0x2862a63ca2a244244f11b233438c668d5475271451b29784653b28a28466a3e1374746a92923e464b507b8468c52fc9ca3e0ee8a87ba324ec23a9388f84651f49d7b08ca6e28a475270c547cf717b0c52328f8939ee8a83548ea4e4bcb55644b23614b0559ee979434749d815c772323d41828c9aa2ae94a4e8e8c318d334508d715f28a5453b13123a515691223ac474514d549c5a83d88295628a414993642d4939ea8d822ac69991821aa7888a9b214b4744549eae6a28a28c122a8c8455415d5270cc94b27e38d1d2ea9787b93f28a50c93a3eac855435d0525a8f8668571372528f8d51c650d1d07745428229c7b98a4fc29c668bf16252c334f757c57c7b91f4643dd5146c0ee8f82d51b4dc4fa76b58ba1aa4a4504979592d68f95f08f9aa3c471aae45423e8ea8623e23e829290e34753f0e30d52523c51f4ec156b99191432d68f9153dc25e5a80bea5a5e58cf715f29c4ed1f13b4fd1b24c38c11a5fa3e1ae9c93711f4b42fd0509796a3c44bca9464ed)
(br 159
(k 9 19 0x6284d8c53641aa2ae8aae62763dcab9c63142746aa8627635d5b152978a1a520a88b750c3557317338c3c46aaaa2ac4f4364a516e9ba3a1732fe33d6b26e2dd0513b2862c48e937565270e309756c20aaf85ba829b89384b93d16eb997f049d690794c4548d95ccaa8938975fc5d0b756c282454ad96e244a29aec8835c938cc96e16e768d50b7505730ed1292dca0ab613d365374e419c4785287a8ae4bc991da2766a8cf15624cb546c3c48286ca3a5848d8d531e3144744c8264d94dc55cd50d54bc365275644bc65d1b2341ea58878a3a414a904eab226e828f10f15341ea4ed392e28d85a85f9e28e8988a6a72514d529455c968d90d612a4d95b27626255c0ee4f8bf4b49d0d91d627d3715f1312a24f4a09b258454d6927256d1b2dc3544b8aba5e16e8d855d594c4584979524dc2652d3b5130b89624147682dd052b217b2dc5ed5118ab88564a55dc67af62f6284b704692e498508a51743ac5048eaf641499614564f70a094d157355854e4771391da0b5a4e5889911a24c771b43b45b92a26e5143b43b45731e1dc67ae60b64eca50771ae23a3e95714a5b9521ae13b0a5334a9126276629595dc54cac8579da2b655c9315c1c4558d511a2940ae388acaee24446926a88544d712e1aebd8a299a55cb72fc12c1f8a512633c4a44a4a915c4a4bd96e0572dc468992742fc4b91e1062dd2708d354f50a90f75143dd2911d4b455d41093a8220a5b8a9a761aa8e8548f74a57b04cae2a885ba9a1da24cb52b51f)
(k 9 17 0x97aaa1271c6968565275545554147428a52c355392a2b98ab91d38cbfa621155cd3d071a4e9495b05382da3a22c41827c5b61c3d50549c9c9291eea189791d09523aa1854ac222a9e9391154c496897a5256d3b05b93b2ae1e2ac8a90c293e6ca4e176a186c96a2ae7ba6e23a4c42b45145ec8b5cc5d8a8a760b7504ab0ad16a9ba4e16e1323b86695a35c2b4a53dc2440eeac8b749c49cf52c630c25d3b454294c883dc559165b85296a28676a5a13b454a88a89373dc2dd2d2fd1f0f70ccaee2be14557ca8a62c88d70978aaa0a9c93149c4bc295272d429c29d270be14a6b9ee17736497a7ab983641dd3925a4bd5f12e35c35cf756c2dc504504b749c3dc5b92725a5285296a2da3d4ed47d1b0a8aae3dc93825c8b0eb57c3ad272b614149d1b17b0ad3dd1f12d1d69b867a7619e4d96e1b24f425a3b92927228a4e52761425aab86ba3e1aec3ae20f51aa9392a24e17e6b9520ad49caf8acaa29b87891f2762be4dcab9d646cb70948a94b45085ba3e4f4568d93dca50bf2be2ae4f4570d761c1aebe92e8f9512862846c9572be7b89ea6e15f4f44ed3723647cb70b716d4a45488f92e364ad09f16e9381e49c9622b42b4c11392845e493939264474829b216e5484c9271422dd591dc1dc5d8a119e2ae49d2d12e2dc9b14b12757c19e93b0e4bc49d1f2ae7a8ba11b1322a55f12e2be5453713747c5d4614549822866252d099545573b513)))))))
(br 84
(br 139
(br 122
(k 7 11 0x4a9454d4c8a3a98a529f8b72961312dc5152946c5a97e1c63b48e9ae294b717623414a2dcbf2c5210a289aa425d9b20d22ea2caa295523a534b70ab1c62fced0ed4d44d4993040934c424d4d2c414d24cb10b10e4d097d5143485b94d1262b424cb14a4cd)
(k 9 18 0x2ae24e0fa3b8bf2546ba6208f26e38d39334b102e9922bc24c3e90a5f5210c94a42c4324cd504272c088519a46838d6d2264c84c4e3192252be8b71293340ee71a7225223d212941dc2ace316347c314a38a526c9b85d8719b20774e4579621c6ab87b9e21373651b052936908c08f14a531090a6214a2ec4c4af3dcc90a50931374e4c50933049094104494a315290669292bc2acb12340a51dd312dc484a09922428c9ae27248416e24d650e35546296218216e6691a19a16e988bb09ca626294a0853dc9f87b92a314c944d4d1292da1195b4aaa4e5344a51306b8855b493a4229223226c5f8b535d393b414a78857a7e2443c45254b1c61c63b852c83242b9a4e12a13a3b9211215841ac90a32156978bf35c38c38d211b21769b86c93a89a6a12f17e4c84991a2c424c2dcbf44c126628b717e176898d21692c44699a08d24c5b85d0d2264770d71311164284d98a5284589312917f24d3f0e323224c5f98218a2fc2c5312aa13a648eeab83356516524c9486699249c1c693a6a2364d494864a626b852d2715a76a9215a2fc2ac42c51d5b2dcd71161ae988910b72944ac112589a60d65599a8f8a089b932334568438d732449c3248c9ae334ab13e1ae5a8c50c90718ee484a52ecd95142fc236628c115e2d46c93215e2149f11b2c410a4a8b511f514335372dc9a84484f8834ac3b8578831da5f89326a2b85f96911f2921766ca6e26e9082bd650bb364a489346c26c26d370d34ac62d130b72fc594d71491768f8abac2a28ca0ee10a136499353041247697e29410a5f96a10611646cd71214dc48447d452ae42c5da262361acbf2dcf10830af26c4c44c5492fc1aca2857a668f89089f97e5245ccaf1621366682dc852d4d72ad1d))
(br 144
(br 100
(k 8 13 0x1c6669852ea25433495a8a0eeaa825c7d44c2ac9389721c6b89a89aa5e0ab4d4a493b2544d5550a499a4c47592741422c1ec770c12c5450d70d749c8286b8b08fa2b5351271a44d46c9d6a988e13638c554a694523c9f99a14e4d87d11f256558559ae458334e30a49564d9822aa136718f22624149a95e12726c89822d053344d4af4a57b03c83b95e22d7b2361362e94a11f4d42529a8852bc23ca50950a55342955520a4d5310690b71f40f6969552764dc8525206938c54d294d452a26236254aa84aa9a294534b69560d24bd3535cf7)
(br 88
(k 8 16 0xbc8abaf2a2b3a28aba8baad21755a52d0951375e55529215f2ae0d2baa8a3d46755506bad23343882eaf296ae207d1ea8d8e315623abe8968ca62c9886923e153194194695e45e4935c48c949514c11750449ea6083d460979514713b42620fa0e2329ea2d4194a54b4769496245145aa721a61566086987f12a7a8328d260824c71112cea8a0f557d1906d1c6b48a9b121825157517926e38d550b593b125490cd17e27651471ab650c938528694dd3941407d554cd049a0ab6849a3a4b42e86b92d05d1a44ed4718547c47d390e324c5fa8a0ca1a49696e0b7126389ea23e3d44996a07135c5f89693652a520ee5144683348f07926c6505b12d28a329121194b48f8a52ea2dc7d2aa0a28ee4d84687d38c23d1f4140f726c3b91323e8d8e315623c2dcd72554d)
(br 52
(k 8 14 0x5792623a8289513151c214932bc4a449849a7ea299e2ac15a669a64d44a424ea295625219471a6a26aa384d89f14e828559051c646844d1b15629a718719ea498498f526e26c7184695e08a15c9f3b4c113915e14712cab10e1c62ad352fc1311fcbf1ae2ac4581dcaf0e21742bd39334a509f27638c38c9514222c1ee9b89609b27c34c8717426ccf09b09b3dc93045a860d623caba2626c7189c97e0d327ca73b40ee4583ba765297612a4d4938cd0771762ac4d48317e5288f860a6a214534a55141a64689f3d4534174528f713e9684f8f15144b5374a4214255691354e45d4f509b9eaa28a51531062a67a88e08526e6b93e7682362b5134c455c6bac21ae418a717e2ae11c2ec9f13126aa9a6e262584a2a560bb28a3289ba523c543474b7)
(br 148
(k 8 15 0x9b12629d4516e16e428b50514c117e8985556d15e9384284295e8e85f8af3ac5147d0b733451c334b71762725f8853d48d05b9ae1568f85fa7622c2fcaf11f15e1eccd12633c2fcbb29456ca594d4b48724c468968c12148fa8a28a2fceb11d2bc6b826cc11f433c4ecbf294514514d325a10a8e96a16e16e9681c43c96a1b4d30d324e5d9ea22647c7a889a5a4dd353b45b48e88e9364ec7a85b97e17e7582b46d17e15a4488d0bf2dccd0fa0bf1261ed5715747c23e498b7554af16d2aa4dca189b29505)
(k 9 15 0x2aa1e2ab96e5245585b90e3ac364cd1365245d4140ee365055f455c9308d19a21424d1d53405a26c42a0a10a3e8951754745a857d4508d4e4ab9493d4ed1370eb07d3c45d1c63d446a6a2720ba4484487111646c3b8b21f41647929414a14a788baa6e8e84a8653049c91b1a6364a484399e26c34cbb4746688e9822e88f823ccd254aa86c8cf19a23ca50bb19e34c668c117438d3553423c5146326e28a16ead85297e5f433d371dc55855af615e71a0a1c8a1847c508da9a844c9523aa688d9ea21429a1f4584988e27885914d18417633435d39534650d723e9a8534d71352fc9595623ca50bf14d46c2929d92725e2a69893547ca189a8669262dce34149788d26a54cf5135226b684791b23e5784284f8d33d5270850bb1612dcf51f44fc608609ea7582dcbf294584a4a3a17e2c24e4a69352dcd73b5891130652947584f9ae14a9b8ab0aa95e184a5334698668a533c44c528d32ec514c10a51ae9aa9a17616e14a2ecd91555a48c9355345a8a69822e8469ea0d610a788ab1431942c87d038a6e1760ca5f83896a2565ba360e23c4850bf26e4acab2940ee959311dca295526a9b94319d5e42dc8505da6e44c669b21e24dc528cd2362ac5a9ae2ea3a17e26e8e843a8a0969888d860a5e7a85b8fa19e12655936126126535470fa2341dcb733419a1f4a12ae3648e91f1742fc2aa5f93746c2fc4d8ca23ca541429a35d8114d29412a3eac208dac2a99ea042a9a9f9331614ed6d1612864fc5853747447c6b8f52262269ba6a15347c33c5d8bf18242847c930a533ca9a5a256234bc89f3d5453b571)))))
(br 149
(k 9 18 0xb58950ab4d43d4429da608a50c10ed1acb1052c9f8d6698b114a50cb50ba8a750c3593133c4c47693b14a5f8358a717e28c3649913627e9489494a12952c5289fa5ea28873145341564dd7562c54d312864a4b70ba96e2945f92f0b71a616296857a820cd20cbf2753525e4743254d28e25a52933041a5aa98a388716e4bd4514523a9f85294526a54cb5a4e5583d46b1695142fca6a7e3dd290b113b13b21cbf0ed23aba8a525e78a3e16e2521ea589820b71293045d0608a096e3593216e0b73d4c12c476b160d66783e93b16549cc91410f147425c33cb728e2ca6996252c5d4c91ee4bd430b71d65f84ecf119e3243dc4594724e558474ab2dca292947c26a8e89a91d25251c991da2523b43c45d2c46498a8c8348a58b134c51caf96e1d65f88e9293343346c99e16229a7a899a5a19a948949320ba14527e365752dd1d0f525a768fa07d3ac939920ee528a68f50cd4b4a10b114228e668ed1273242eaa3a8a106528668589ea16b505272dc2dc648cf22d1f05786929c1924a4a721c4c8a50948c92bc8308319a324bf04b0a7324324872521922e8949322d68e8509da2949b3140972bc5f94a16b5052709724e6484a47184b9165894e07d2c44288314a15e3248e8cd14a4a87597e2667b96e1922fc5b94f0a549cab4c51b0bf1574cc334474870a519a29d3b13126d2d13117e13153cb74fc51458a4e0a513653c64a6221c21c21cab0ab2dcaba3a2622944b4ab8d94746499a28a4b450498aca584585570ab0c94fd4949d7513f27697a160eb2dc254514f526a6089b1b22d426e9c9293345189493e0d612e2a69b95f15720cb70cd28c324af62c25a649352841427189b33c19a8e84f83e96e589350b29291f44d8af3243245b94a09b49c5199e988528b714614a4d8b12fc27c10a2e8a526c2b8cf0832fc3582e8a115e2948b09f28c55d2931513)
(br 154
(k 9 16 0x16e274a28a7878a66514a712f2acad93b12f2fc2bc979c613e4bd430d74dc52c53d2709fa665594325e25e3dc26452897a8a628b5096a92608b71560994b4bf4dc5849514e9b95509baaa3b8830b525eb982dcd72e629c6ca9e2aa4bcbf12f0bf52d3128678a3a2965143d9654a408b29c8ca9e2326b850d57474a386ba5e17e9f8509450950d66b83048738d2742c1266b835c98a7e53c9396e2fc4fc9792e0d951417645a5a122a5896a7608b364eb04ca5a2342b93b296518508608a54b47b4dc60407d28c6b14a968a7a8a9489f8f724e0bb2dc3d89327649d4514514535c9f042cb71262ec5fa8a9693a0a310622c4989f4b44b9390d93dc4b47b90e0fa2dc23452976939310d92bce344c1925188712e2bc5d83e95626609714c7a8ab54c9c8ad2841323ad371371325149d1e2294770c91762bc5cca795624c5fa7e2ea17e9f8a28bb1dc0ee6b8f52d62ec6b0948579e249c5b5ec0ee9683b9e209d21d3f42c1ac4fc8313f2fc5046b8bf54cab2dc20a2fd4526e3dc515330bf27e789270f74e53b0a091317621d4512716544d370ab28c9484fc4c94514619e52aea78815651aea4a4899372ae226a2a5a29e29e4a93a0a719ea28ab41414a6280d2969b226eab9922ecf722d1f)
(br 164
(k 9 16 0xab8a2a5e1d68292d1450c953c968969da93826e96932127182514604f712d5ad37045a165f5291745acab17325e1572c6938bf4a41ae939567682ad2f2862526b9268e89392911d4b4a293912752c1c65f462a52515330b6a5a5347a9411ee4dd471391c651494a0a28a1ae51d2d42c0d753d3324e9d851cab0b13c43c4931920c54b5291c697a3204b2fc35c7b956156335050ab20a4385586b1162668296208f2526699e2821624dd4d12d4a422c9913f55482a8e28a14523ccd0b13c45148293b15728a66a524984bc60d7b0d754c3525fa7e2489694215a459053b44b4254cd0cd4a44a54508f4dc2846690524e28a8c95664a3e14e2966b93719e5d47b8cd0a2932828a795f06b97e9f857d3f4dca99621ae47ca78f726e22cab14e33c5f8bb0655f426c972c48287b11d1ae46810a6b9363ac4593224e13c35c66a7e22cab1741822fc7a9320992fc66a0a19a4685a96933c24e3342fcd70c6c789da7e2d41369f8633ac16a8f86954c2644b4cd1824fcf505d22cb151c5147a93125e1dc2ac698970ee8f843821ccd23d4f14738c47c719ee0d32bedb94e4985d54d2d207d3652d14d1fc1ae6293b0af5553314f3ac3ad051272a657c9486ba9627e54d2f20a24e9da8a0d925499893905514cd3251b)
(br 137
(k 8 13 0x20c570469ae284f114525c4148f14158419e4ba3612e33ce318a2c45fa8a2369c8988cd6249da72554988a292e4dd050c519e2ed4d055cf10bf23c71aca2d4a6a5a0a299a22c6526e17e78a3a5285145153b05fa769690b5944dc57d2d28a2954d08f89390ea28a2a5a28a2c48d99a4c54104b93747c2bea295b46c50493a7228a988bf14138d050f11454ec2a641a161e25d85f9d62f22ca98a360fa3ac57d1b13e9ba3a5b866438d69554c29752c2262b2842a9a2622f69794d0e35949d86683491a2f66b89390e10a4da82a28535431c61c66c95714f2742ed374b4c90cf26e0a2a4eb28932ae2f29da821261922fc514b719ea0a3e1761ae49a5e1450fa3d46b16a04f976979532765045aae6968628418bf3c42dc5f9ae16e2ed37474ed)
(k 9 19 0x5b9c614520aa795549c21c4152725e4b421d5b12e4d8ab89716ea18438b72fc314988d70a699aa185694f1835cc8292f2aaa28bf8aa94b25e6b82949b17ea785d8b750cf10939ae1ae53d312ac0c522c3347b9361361764f8eeb58998458bb1dcb70b72fc2dc5f9da9ba3a1a619a21c470ce0d315e2ad270f534c5d94b1564391e29633a9e1ea4b84b9471ea35834c4d8bbad62954f1dc1263b8ad90e49d7316e12619a4d8b720c5144a4f50f528eaa93b29e2765b84b8a54c4bf07682d4ed192b0aca5b45854d1651ea948a08ed1922955512f51429449cb74742c45d4b71924cd3135c3d44e55515533416eaaa4e24ea283d4af56c4a4a0a9e162294aa8c94c4e315f14a1b21765283d46caea5ba3a2aa4c8529623b46485f8b10773354115f075a72a695528a2beb886ca8282a6e8d85784599e2ac21c7685597b2162ae43a3a1065296e1da28e3b464931504948234f50d71ac988a29565b93b044906528a987711a8e97e0d324c4b8498d62ac4587a8af06b35c5f96e17622ca508b08b1ac478359d61162fcab126c1835cb70d734c478bf156ba96211e4b426ea6855a6258846c9ba9a4685289c8cf5358902ad654b4c9096962162a283289516a5b8675453244e5550b50cabaa820a50d65589308596e5044985f956a29894745147a86b0f528a23483056a8a2ac6d1454744e4a518a2d52933422c2dcd317e12221cbb05a9334b4988458a50d92dd1d2acf70605333342bc53c938871ea9481ad293342d647a625d4aa94d0ab475690a08ee176359b213717326e1f46b2dc1ac9311e19a4743b9a623a53cab0ab2fd454151f)))))))
(br 79
(br 154
(k 9 17 0x1294844842ad59252618234730aa176718d545449c5d86a94a34c538ad08ba721371dc718ad1a69091530c1c624e9b9861a69496e3c8ac820cc322649c6b8ea0e31ec44d2b35438c89867a5649ca52d41dc6789398a30c28c1868a9392bd2b09d1ac55844ca897630c50a6e18615e9c9ae19e538898454532844996a488454e3069a5a1aea293922a284b705793a22e9c896a8a28615e718358af2751530c0ee619220b7274c50c315e35c968912d49909d9ae12f24e6b88c922578389c629c5249c91912a2744c8a51dc38c93083052a56628a70c316e6b8991a41861271dcaf16a4ed2b12122e6b890a6e10b21c6ba9e1561865a8b717671942788284719864dc7308338c4e89b8e325438cbb2941ac719561061864ace32bc56851841aa649cb509b8ee12b20c5d89938c4e8ad2dc16e51828c832d44a81a4c3294284af0a12acd70474a52ec5089d15a264a702852b3c412a61a6e50ccf09b9861cc45c8a84ea326b8ba839a564dc2954513a3b88b849d171869591523a46483046a3a5398a6c865c20cf70dc3187925223a20c8a94525298898894afe2846b0968eb23a2bc7a90654c2354f1295fd4301aa61a421cc8c861a3a232488ee9b80ab2163148753c9ba4e1cc454910a190e4ac9b8f547422a489294c44cc9392b3aca705b0ee176579310b724c4dc24c7702a9ea399292841422995a2765ccc50459ea1423b88e1ea2763b92715a5cc498b99424a46b0f50f52843acaf20c252939371422b45148308354c514774b51303494e3d44e88312913a264b51222fe0f6938f50992dc42d532540b68a9451062548d08a91314c7a9421e22641cd450992726a89d1dc29c20c350b71dd1935cc1)
(br 144
(br 118
(k 8 14 0x893c4a52dc14a448568f26189386b8852dc36829a568e31293d4790494b44146d30ca10f520a534284f109b214bb1451aa0f2898e314e23c1e4a29ae58828408f5b4a1165590b15248c9390a14a4b503983994e4a43d4d51291ad431274dc1ea3aca711a28429c7aa4e2fe49c6b4ac4ac3d5370d51124a43494208522e14e9592f24e7a834a8a355311690bb4dc3f8a71cd531122342ae5b8a120a9485888511a284989aa0ca93a864d8348871371aa4d86b28a4a4354949062624dca295a2525148944cc1)
(br 91
(k 8 15 0x112234c11b22762b29995b4dc284e315308d51471a9a05656b3053708511a398e31e225626e4ad2b4dc850ea608e622426e3991a3c42562e9c62b4d94741c42c83b89b1e43c4538d71054dca10d71424481e489194a509b09b06927266a6e3c434ca70f126e4643c53935c1f43046911227624d39514719620569063d5432762661ae8bab610b42c968af61d43041a2ead9272664d826c892b62d5610ab9ae538e3032ed789750d5727649d130b5aaa2b29d8b5a5a56d371451ea2849b94d4ad29)
(k 9 17 0x2ea19e9c8aaa9a1274ac9b9a6588850ea0ea16a9b82324a8e6224b1156284c10c116a9483685896a09b2bc554b52841e4c303e9624a82849b09b2bc9d84d9ea12a2844c49b2563b8a7304d504789b2c4578478af3c433cb50651e415a668af36423cd70790b5284d508b06923c508d50d9256398578e20e63c9861b235426cf10ca0d9544508ee5d94a0592845882c4d51e44a4789121e208b334b11763483c84599a2d42ec5aa523d5390770d73c4568a691e6c823c4a9621e423c899121826b8234c10f217622626cc119a588568cd182448550fa4ecb10b11551e51d29a18244905524770d52d20d753539093aaa94894a0a524a10a8a3a3341dca50954142ac9b9826c8448ab19a11e568a116a2344641e5492c42d4a50588f21548c9aa1492aa668794a4f55f455c50d172760ee304438ab27e3dd2b0c12d2465130b138c25a5344b5370794c56914d294234d9232b884d8b50b13d4aa85689396d3d4aa85096a668bb12d13b50c5a8cbaaa60a520bb364224cd0aa912112a487916a5882b5290ee26e1dc731432524aca71312acc14740b63d4b109b173554989822e250856a526aad61b21c63c808e5d89b19e828b51a650878830c8f364a51552d4719423d43b88514e2944a8bb354284cd0478e31361dccd2ea454368790792325a83347729214a508ba9ea6784d93b34cb104284d8589191dc9514220c730832ac1dc1cca11568289b81dc9510a4d8899424ac2848335409b4dc508e604a9369b9aa0873552b0bb2aca713b142525293055917442c1dce31ee25c8b84b88b88b9c6bf88311ea186094e09535494894942294065224cd11e3c46a9626b815c4a4c11aa28a0e6608ee2ed570cf1822be9d9ee2528b82c4c11192bcd744c93)))
(br 139
(k 9 17 0xee628314990f24186b0f5284478789291552da9c91528a364d70c5282454a291d095a725299a1b26c8c519a2d4234c1474365150534a528a6c9155642628a94d0a51aa8e8f21b21ae3d5450b70e30eeac862a2a8e93217f24c508af2ca1767aa522968c8504b11822d223a788cd28a449310cd1e42c42c5594542868e898a8a23a579552ca3d5291332ae8c8295591ea2341e28ea9a12b4754523245411a5ba826c862b889593729a4c4a08474f119a4556912b2ae94878a3229a23a52915232504d90499c6a289789499a7a86b89312b49c24d131da15e35cb71153d416a9c9591454a4a50a516e66b0a173262aa91d22a5144bc20cc12267a8ac9292824e48a9552bc23aa093136599164334315991592524c4669422964e56b0b54742851528ab2856477142ab8ac86a9827a8ba1694a4af0c50ba13250afa1a620c478579ae1e25889f9311574a455d3944c719261292d42b2a1931252608c52324e4ed1b456426249caf0e3285590d73b539282aa89c8910cd2bc60a9a16e175150991da428464f127223c719265141694748511d49c1dc9b92b4e40ee9c9691e249d310a14544c54515b226272a192b2bc2bc2bd274644bc4bcd70f14c4478e324d6504711d08e35483049936bf8bf9c614258449d550993148c95b095a72988eeab8a2858a2a22a23a60ab2112938609321828c9ea14327218aa093224c5349c9451c6529b24a84784d99a02496a28466872132948314668f10e4b156428a669ae0b1564264c338c1b24c8304934a48e9391aabe89f9150bb3d40f55f4c11764d82c4c125e3dd310b994309b57c8ead62342c4c53340ee608a199a3143044cccd26d590609062ec4ac9b0bb2b247a4e2b22fac384ac833041e24e4998a126c71a5e272458cd08a932ba9862962ac5882c53113249ca0aea156979ae1ae0b64d8e3176498ba28a4745a850c9b49c49c5d9ea14326caf12f0f1314d73b549)
(br 159
(k 9 18 0x939590668c55a44c95926ea08a992f1ae55c9b8b74e430a629411655144dca14ac3b4305592da1821e4acaaa2caa2a6214a2aec49411273b425e624ed276534334628c15c4a08448cd1531e4368e312b4dcb15a44ec498758b52945b5414e42b67695315a28aa09329682547195e55c314578855c4544f5099364365490d2514558b533450c95982286718609331272d4d704296a334c50f72ec0852ed570cd06b305491ea0d65a89b8e3365591741aa898a193635c35d290d72aa7884d9c6498678cd0cd1ae2d4b118a1c6488a18bb1ae3149b9b25289b8939061621ac558cf1432d52b0ab35c5d8e33b4066a6e4d89b9ae2aea1a661e2938364c54ac4ec9585aa6e1e275a262265e44c9590f7365450d70b218295a5238cb74740b74a44c428449a523c54f61caf8ab0528b74a449c364939574754f20c19a4d8b756c3141cc19a5ba7649c6b14a2ac14a564871292dc21c66a4e4182e9271452dc2dc73129294559369589684187755c20c930cf25c3347889698225cb744c174768a523c1624b844c97262294cf15a2ac5b9c685844c939362ac26c89a9e11ea188e9c613b524d50c51aa9588e9272ca24ea08d512b3dc2265892b1e21365a85891e1824ac5a93b18a6a84d9c6ac8668b114f304ab14f15724e8996b0a150c719762e83dd1311e19c2269d8bb1dc44c972660d61629d89b35c930bb13124e4d95b28635c9c8d91411ae50c82a6613a958e32dd15)
(k 9 16 0x628af88e9ee23a9395e22a6c8a11373d59908eaae29aa59512624a41ee949135148a8a68990893043c962b88a69450c50f75151d0509aa57d1511d335490a6a5a30a26250c4dc891623157147424e9691d2549c8988a10a13345a89498a8994a1861431e22c45aa3a28694ae22541b28e98a162162858cd10b49c49c6aa2a22a7b89133449cb51693041acf709b9ee264c507725a58838d751ee4a86687b98aa4a3a26e5bca79512be2322d2609511854e494aae18a25a509ee89ad618a26e3146b07918222a588a4a623b88986aa2a508464c116a44c8a8cd3d57d1511574e45ec8c94351444cf70b50c3364668b4931304515431490f7364c54742ac7888e9aa938a48ba95f29e9988ea4e858988d51421861ac6c96a0b530458a3a0c150c990b113262a2aac8ba0a1982314b11ee50457c9b8aba8a3dd131412329389694524e8584a84c57128a564b14541ac514898cd1ee2c814e9ba5a26e998f70c158457c6c9452b253c9b8f754d711372551d11326e718668a78f7515292dc0b142d2d0a49822d44b4c5474265131452a208b2a28e94555c948aba322329688e8c5524850ab9514742d53911949c1f493a264c4f50c4a5a2b24a531284ed)))))
(br 74
(br 139
(br 108
(k 7 12 0x23caf2944c8b50a53141d53518211e3c91b1164c89e93911e11e9088d93722ca513a14a5798611a1865293504699a578b52ac1743c47191f26e5283b92611e5587aa825d8334ab10e0e32365288f08f2ac46c90a6e274c309d0a52ed130892824544e8a135cc9)
(br 164
(k 8 13 0x244508990a115eac9321452649ca6a28e2444e4b52c43d49a9212344e41e53510a6a8cd0e4458a134c568af15611e5d82acd7136474bf0ab334474588f52d4931ae6babe2aa4d8b526a464bf0464912fcab05897e6285591d262b590b2b25888e94321c2ad271425d8ac88da2a1622a85d8ac83b976588a130423c509221192867a8a12d4c317428a2429b9862fc0d67187310a4d84d99a24e55846c9b9862ec55927136988334ab1212c4d73242ac9c82d45db2a604ac93123a908589e23d4ed)
(k 9 19 0x309811ea16e504c090a11b474c105ba3a16aa09e219a1625b9150b71e2a082d53d3b45042dd3f2965342dd2127a8e89094129a4f4932241128a8851413c44e8910b7334690911212944848a8850c314a488cd1a42c44912114a4545a8cd13a448388528a298a348349422c42c4493c430c284578ea22450c719626082429b8e32942942bcc11d4768f21a62fc0a12d457a2a52c1e52728a6181ea284c338c398af30451cf1265590ed0911e2a08850d32444e97e1e2908c30a29e25b89093d29a2444e9421862b25da2a14a1265099a3488a8f12b22145085893a334490aaa4253414a50a7a4748a8f20d51e44698216e35449860849aca6b833461a1649c35aae12655d4305298635c162a1982286484428cd13a5b9ea0f10a546c4f54735cad913256504a195e28a534454588932b2a08ed0f12165ed1d47c895a426c4acbf1760a516eaaa260b116e898e30e32865281fc98aca6b85299a498294c305888d94a61a7a0be958a68f12dc4f4a19352ec55850cc30c32dce328411ea18cd1435643b4a1a622c662c46d811554c42ac2dd1b1aa9e8788ab2aa2fa9891b5cc13122cf1296a19ae16e5649a8aba4e9580f252891354788b744caf14d26a234a282c48b0d32ac5d9122b214aa2a561562dc6697e17626a788b1a8a1a69b8ee8fa7219a284126b9a422e63342f6b99ae2151528a0bb0b744c9d09b1cc44c49c9b14a334e30958bd9363b89d30c2ec5152b1365faae18d5044aca0a8a28a9a830cd511e2acaba4218635d1547cc90595432ae898bf933474242305433d424c8988e8bf55c618a693d2bc30c484612d22dcf562c18623c474bb51430d591592445348e95e1213042ed453d51f0b28d51564285b87d1da5788f0c13d5270429aa2d4498f10d51e25789d31519)))
(br 144
(br 100
(k 9 22 0xd72861369584ad2f42c42d770bf13642d3f0a9a6a65c54d2f4dc21c97a320691b24b8958ee2ae898aba760c12c45f86195a2ec44ca11569b84d92b29c1dc5088b10b29c559aeaf83048d96229c2dca30a514e26c9394303b92723e365375543b09b0871ac9b8618bb50c538858a735c4dc53a763984d895a1621449c6d2ac55454c93a864ec55513143334e32242dc2c4518a715c554e310b2ac11a35c4387f06949c234538ee368938959562b4d90d715a2842850b14e608508552dc1ae5b83487d42c85174aaa8e1dc6b9610d754cab92712733c2fc55ad624e2fc6b8ab57c9b8508ab2ae4ec9b96e11615a8d9271aa608a70a10eb1dc9591b10e3f88e0ee2c21dc5f8ad54c1dcd54d42923649d92e29c4bcd709d91342c3f86ba6aab86089a8aa26a4ec8d1356cc4d46332e9b8e611e30c9387d12b47c3ba32d3849ce307325654d5708f27610a23d990ab8e6ba85183f94a2ecd516e0fa2ae899c63c8ab14313b2bec39132ae2e624e899435d45344ecaba8a2ad2b19947c8b04997e26c9385f94a0da5883b9572ec26cab09b1c65b84d92716e6ba7e2ae35c5684994e2842c41f4d714229cd505ad5730c9389b19a71982bd8a18a496116b26eaa95f49c49d3b0bb17e11a5681cc5528c3e88d96e8989a85f9ae1f4558b74c446c2acd9294f7)
(k 9 18 0x9b14a5f8564d52323dcbb16e2b49c82dc6908d95e2fc8d14611d50c1eaa19da47cad2b20d72165551b28a5642bc618bf15347c7311d2ac7894a0cf50c6185b9ae2fc2951f2b2555052241711390846045114947438c9b8ab5644b51f224ed26a5a8bc8d502946a8ee14a9e85ba5638c668850e5890ba5345357527a176a49da29a529710a98795e53506195e29a5da0a0a50d32bc610f26a8cd1a42bc5d8a503a8f211e1e4ed077294c301d4cf2bc429aa0ee66ab20f25a94220a089474ac9051422e9471270ba25ca38284751cc9b88d4d44744145394511b47473085a362b844d3538c9313910b0fa46c9b8ea07511a624a191205d38d5947423e2fc9b8ae1424690b137475052dc12e2e8508970e44982b22e89224e5648e8b21393d43929c0724d83aa3249c14e498c621c0e4499754d44695e6a98215515eba823cc327ea2830842c4d8afa3623ca530c30caf0ab94a5d849982a682bc2943495930d4d1823a81548d14526e272788419561765794a11f2945795a12e1ea578a73045aa6a19e28a4dc8d8ab11e52838c8f95e23e45852a36618a2937305053640608ee23a6aad653413123a3b9823d436afa2e80c13d45d23a2bd7b29aac8369da07219d0e423d1515e092aaab21550e3514390afa8a38cb74144f4ed19d08d5154d14a9c8534550552d4454a28a296aac81dd451b41b47d03228a9685a8ac835872524829827aa321ae14a24c478b72bc1cc1b5370ae1571b4870d349c5b88e9ee5d82e8490ed1b42a92e0d324e3dcbb15930c5b9160b725c34cbb15e8a8d22b225a5651f17122a0d35654550c515051595348e8a2aaa20a5348e83b9266b8ba85785d1494740775245d5140b62a85d56422c47c9715e5b8468e324cc16545289c8ba8da2a65f9da1da15e1c449ab24e4b5224b1))
(br 154
(k 9 18 0x30d450aa8f138c4c5451594ac6b83baea9383152b2aa256528a72b635c5f9434b42945b8bb0a7675736647a9322eac4853a9260869149244264790359325a813260a921a41462945ba6e38c791e20c129e78b1216abca5a8e90527223a5e40f14cc3c477314274628f14ecbf0630a742d430a70a718d2f0f525e3dcab9c60ee52ca2a6e1b2079314519d64ec48896a3a3d414e10e71a862dcaf15695a3224e1c626e27461a4e6c85d4578bb49cc105a9c63544e9a50af1b260a7e0bb1862d4d960417b24e22ccf95e2ecd50910af5d4a50c315e7187192f24e518b716a9c8578604a792f24e2dd5328c1cceb0519862fc568bb16e1ec2eceb4dc24e618519927188e96a9685b89d83b8b74b4c92722446c8618bb17e2dc9693b2942dc2dc8b264262648991b25684c96aa2a261592323249d09d24e3dc9f9b22263d45bc9d02fcc92758114a9683ac5d8508c928c6ca5a0ac982b2a4e0ae7b83d96a9b8508648bb2ea6c956132464d50c31821822453b1565bc6c88b0618ab5ccb79422dc5aa7212610e1b25697625c5f8990649765384996a0c31762fc64b2652810e5d8a724429cc10c9274264b54ec558314a515a1b25d85299230415a6493a4582649f8ca2ec5589d0c13245296ea284c54f0d50bb5cc2c8508c13025d434a9eac8355591243045bb122b23045093f0ee2445281b4a2975314694e414a5b8b514f272609592645249c8a51329586286795e2b25d9b21322b20ee9c8d2524bf14f05d9822651d1d68c9e28f83988f88317e24e2d4ab846942719860e6146618af1766782d4264c130c4b8bf14ea28f10eb0994743c4d70f71ae898e324c4e838c8f9765583041429590625c5f9c606b264f111927435cab2dc28c4e89f9ae1ae22639a8a25e0a15ec9d30c1ac2ae619422b228527286718a29533ac4fcab32515)
(k 9 22 0x6282fce31274f4a288c8a14dc55ab2234a68ac8a191b1591ac988c615e26c55a7e15e899621c655c9385aa8a31631461a6e8e8488ac9453049c9aa23a272ac8d906a912087354c10770a122c5a8f52c46cad61e20ee608d923426c26c6299e2d44c4bf1312ad3f07a9360ee25c49cb130c4c4a3099162538588d52fc630a30c5131194464e31aa2d68d98618a5fa262e86681b4568d21dc6c937069274c30ad33c13a588bf26c27a60861a2a4b4a10731c635430c9d28c4b49881e5314549d94e21619a49d3f2325599227223250ca9a8a53caf8a1a7a584c48428c1464990cd1a49888c8f210a47c60ad28e81ea26c618af264b51372366689d5045085083e82da86284e30a12ac4eab20f528a4c45149891f1948e9593042327a8a12d43d444cc14dc21c3049738c5148c95929a4e9620eb22630c334a312d26c9b93a18a1652d25058b1413148503aca293326c854c420ca123e8d85089685b1f48a9c610a21c42c5049fa3e669566496e0990c32867a8c5055aea8f8a12d430c264b50b507590e0ca4d88321420ce32dc21cbf0c9073214a70c919e30c4c94610a2d4ab4b430c559221410c3534b0a5a464ac93a1aa34c678c53c4ed078a9e1d612d534c546c47cf52761e2ac84b4c551418a2dd1b11b36446c7315635478a6228a4b45951f2b24ed2727a27214d4e4c50648f22b26c8fa0e6354788b74c43146c927515130d919a5344b5452b219a365311e28583152d09915e788cd474a5))))
(br 69
(br 139
(br 144
(k 8 17 0xc30fe41897294588bb0a52dc30c23c8e8f54a4474d508f3c4af26ea18358ee1ea16e2c42ecaf14a1621aa609eaa183d45283d55555c6aa86509362862a63d4498d92dc5588f5fc4dc2946a8ad26e618af11b2dc55ae60971365b8d514a0d52bc4b88f0af26c5299223a57c9b8af11e6687a8d907b2ae508448a52bc55cb730c294789371ea2aea28d52c430226c2f64daaeaf86b0b123cbb44c55c564648a12c49b87a84799a11e619372ac0ba618619925682ad372ece30535132b2529752624dc44d3511951417b44c892e6aa850cc31562aa4683296e1429a9ea8f8558af0890b726a42c5588f3646688f9922bc3d94a136608294648d51ea618c1284d7)
(k 9 18 0x2c43c89c982192668508aaa3e3d4a59271fc2846688f0cd47c64ad223e324668c15143046685d8c151557056a3e13d2724c8931823245584194a6b85798a284d903048547c23a6084a57b0c3514f11ee3345b08546c5649485b55c182325451ee334ab8fe15a1434f4328628c95053f0bda7eac95714552c4744c53d46c20c578ab3dcd913f13f2b2608c90f233416e528f518a6c9b22945685b8c3224608568f71868f88f9620f747cc90b73d5451650b726e4f4d946c46c3d54511b3642dcf71fc4c42dcd911f4fc8c87ba52ab862b882d2788439133045b13a15e23a628a51ea4887a8a11763f82d8b715e1fccd04f51d46c50452a7e11b4f47ba9a19246c668f74c49c9b21276147b9390d52bd570938d73246986499a1ea6189598a19926447c9d3043d4bb08d0c9664364b718a244ab94a14a11f4dc9596e23e5d85284196e25d570ab3d585514590ab08d24c27a469421ee5681e53d1ee6a8618499824c85086195a2965149e9821766285599a2e8668bb09130c47c629262d2a39621314e42ac58a8a18a7884d9767686682344c88915a60a8a1e4628a295719a4282152715e7b8429b264a9210e11a6686a9ee5644c8668a10c52ae52430d1f2c4284668f52ac35426cb11565d8ba2aa2aa6689591f2aea2992162093a26608d70c547caf1921c61e28989ca6e5d9da2261dc252579ae0af35d430d31ac71926368a28ba9c644c13a6c85788f95627471aea0b7176899375153f0911b22bcf703648996e2ed4504894a6a89494214a7187b9569c893857a965142dcf73c535))
(br 149
(br 91
(k 8 14 0x18a348c93340c51ad372a651485a260c5264594c93dc274a2a7a23e23a62ab213a28a3dcac93d324528314772644f43b4f530406b2743b83594662844a3e1393346290618a538628832958516447453842d450cd28a2ad1d4fc8c858a3e4dc898ca226398588ad14554d0b13a1628f83149d46428cab4b447444d4511d55c2bd1f06ca8a1b289a5a2a28c9ee226a694128e53c7ab165a42be6ca622623f91f11f5151b5c45443dc2acd9226968898f75143653907d07f44c9e9829a80e647cc115a2c57512923e23e608b115aa2827e608fa2b4f50c10ad32458a621122628d9290ca2ac3e8b12945642b45893f23aa28364732947a8be8be8af2952950d21)
(br 100
(k 7 15 0xa883ba266188719e2bc538ab4b444c4d8af464464eb0ab4fc44c545351354c4275411354f4a2896a32232a4a4e1561863b8518ae24e5389742c2d2a488523e25a578369421fc7582b93d0ab3dc4f4a73651b0731561f430a578ab2141cc4283f956ca81cca50a554c1fcab09894a38c555d42bc518a71562942ad3114d47c7513b0f744c938a6a626a86188f94a14a2149b19e08e47cab51521)
(k 9 17 0x1321aa2344c98a14228a3e91f1211d41e4f50a712d26cc50a29212623148f99e24e69a8e58825c3d4a3136588c53345681a4b12ac1dc3389716b0629629485883f354a702ad875ac4684a4a734c1c6b595e26429c9b12e438a5a6a10e1363d4b10a48f52c49a9292ac26c8d04388a2345595e10e2c49951cc10a31422143188d4843644748d5c44d90b1215143f86a9271649a99e06919e1f86a93529c364671460a33645909b264c50af2b420cab2942d6285370b5850a423b8858ae2424baae2ae5151f0b129228c5ac792429384b82b9060a208d5ed2117c11cb2a3ea38a288e91f1134dc8d88da8eb884b95728e49c1e4d54842e2898ce5285193d29644c49d394d4c30a7071a4246453962142558364ab0ab2c4ad1aa19a2acd30f51222842849a89394e19a9495623a568538d512e1567a8c52c420c358ad0ee2c48d0ab2641ea1dcb125a214568871322849b30429c2424d86d28a1369c83e9e2136668514a7244b111918a2943f946678668a112e121284d51321ea4d8c502b8774dc5594613118a3b8a2a5a2b251c6913928451c4652123e4dcf52c409a284471472ae21c5f06aad63b848a6a264ad03f8a389717d211451e212e9083f86712e6cae22b21066c9394d455caf89ba4247c47d271dca530c5d0c114518a28cb108718a2845287915a0f2079304690c547c50962234a703e9ea17c47c9110e558a590b12908e3587f0b590e159285af49c52c672de17c274970a157c464a291b0691423d52151c62c484a10b131537097175242a393924e0be25c8747cc30a70519865089933ced)))
(br 137
(k 8 12 0x2bc61a4e1622b86babe1627b8294498b12ed5f11a26e5088fa4e2c4c30a51624b83dd3b2bc7b06195a1ee49c6195e15a6089b9762781cc7894a2244dcc909b26e608325312b4b70448669b25b84d84d91a608d50af9365d826e5d9b2304ad1941625d83548c95e2ec931371aa528224b115e6682b8508a5354949861120af28449982182568a50872ec30461962768771362bc7b9aa25c1aa578e607e718468f723226c3990e176252578b115cc9056945364948359da1262b47691228a1826c8ad25246825c7329451450cad1454a49b99225226eaa8a511d514b12dd57)
(k 9 16 0x14a5884d97619e8e82ecb59571dc284558a611e2846b044aae3dc9b0772a62247bae60b7162608cf069324a705703f5ccab90e08e8e9590d351c9b0cf23c3545d8b11a60d5284cf0c91626094e09b8ca4d8249622941124294e5ba869382b2a585645cd47354565291591628e8ba15a1aa234a14d43d44d8b10b49733545895e0ab5ccbb0b1142619da0a12aaa994709b10eb99353252738c0c135428c64986192558214c12dc1aa6485596e276618648f252a4e6b86b8b70d71562dc2251951c35ca71ee13b54435458a329b826cd957d1b0a598232eab8d78d754c55c9757c25c5855361c478acb2e2bebf825c6b912b7a8618250d4715714330ce3028aab96e4d8e31762ac47a7e2ae0a5b2ea49c62ae38c3053b136bfa4e8582946c8cd2340af142b989395a1dc8d3042524691b15664846ca1a9a2d29d9472d61e2ac846aa215a3d5576241574a4a2a8651c5596f13746c55c9b91b11e2ad6b0ab5ccc31470c3a763595516f5ec2dc66a7e29449ca390613f20d6b1592d624ebdaae2322da56a86858a19590a2aae5642bcf54a450cac8aaae65ac25d5751c1743e87114a3d4b4a761562b4a188f2e64643b8f7534b10c31372e6448558508ab0ee649ae1125541562dd73514cd0f108529a4494a2e60ab324a50a29065ccc314d1926695a0c32b430ca50bb34c6786199a15a5b876876956608608792c4f554d1f))))
(br 154
(k 7 13 0x12e3649b8f128a1e24e490aea52852ac634c1065087b0a121c488ac932609862620ea5293709c9227889887894a4e89c9c65f83043c93218250890a6e2b67884cc6c8e642c9d2dc09130c314c116b2b68a850a42274d512f14b2b65f8ada561827b82dd5b47cf12bc2742951f14238c5f82353f4dcbb)
(k 9 22 0x2ec6688f1592fc1ac5096e1426484dccd137474c511307313a5b8cd14524c6485d94a2bd1f06aa721623c8a50f1264a285282654114a5b9b2266649ae1692c40f258a2a23a608f1098962a28ac8f122a1e21e4c318a23a514c12643029e94b2ae5042bc6186a9ae8a82dd1f514c913f44c9e8cd12b29426e9ea365b87898a3044e8ad09e9422b4bb0b724c4b85b85ba36579b21e28c8ac8d519a0d53047891519a348a10a513a4f46091511211e6696208d9628a8f22ea13d4cccd2820c34c4578d74544ac8fa8a6489993f27a03f9862dca55148a85b8bb15e2b51d05691aa088a94513d294c93643c5190c5710b714217e174d50418732bc274b711e24c4b9920a296e16eac9822443d4a10398d64e9320c92bc5b893139226509762e232427ac09b223e2e26ca8a1b29889e9552b24c5990d528a36466a72528b22e21322ec468ba12c0b11cc7882e94223d5930c4c48c93914b0babe9aa15e11a35c93a2a3042ec61a8a648568b5a3e56c719131ae26c508bb24c6d0d513611a30c508c92ec498971592645f88e8b59aa0c3334c92b4266668788618618ba8a8c119aac88d89b24c24c24d45093334d3050ab238cbb039a2a4dc2ecd51c608d514cd324b10990d5324ac95ea489c8d711b3342dcd917522a0498b74e55528aa6816e6ba9a2726694a464a483d493624b1052889aaa5154d2345244651f0a110b6541b44555426c3c9ea0f11554d14523e5cc5fa2a0e325c750b70791e2618cd295590438ac8fa5883c92612e4484995a2aa2c48d044a6e2fca509310a2241ccc135d1d0a52d6142589aa16e42c30c970a123435c9311e2ec2ae5b8608b138c478af9764dc9b1450c323cad0bb2945785ec9b0a52fc52caf0af2ecd532521))))))))))
(br 130
(br 108
(br 144
(br 155
(k 9 18 0xa908d9362a4b718625c30ceb13328c28d3b05b9365d84749a8baaa28d85185b8e62ed3b127304a70eb15162c61aa2564545330b748c54861a3226693aee0c12ed570eb2b62ec2dd1d5cc31a55ca28c31825d98b57c19e7b8c916e4d839866ab63048d9271d614a49c6091d1d65d8608bb2b63ac8d9861ee3049b6dc771552c255cb696b1454d4a087b87a8c313667ab22d6304b09574ec30c5dd3b2aa5aca39592822c57516d2b28e87583d4731435dc55c9da3a17a2c4eb29c3d4e319a91852852a763ac358cd18635c4789b57c8b05184b98611a214bb1dc558399ae1ea2948e9271563aca715124e1cc8f1360be92a60a721495b44d47322c12a618c114e07329c5597a2a20fe6097622c5491211e35c55855a4e0fa8e9eea9828461916116514b70b72ac294bb08b304174a90559520ee6184596e6684d94525c2941dc508972dc22ca90d72ac57c558a923c12a648a51ee6049b2145dc5dcab08b3ac2349c88930c5b4af8cf2b6152cb9511ee4daea9f83c83f8b08a73ac9508529438c35c7f0a51863b9421231dc474a31862466795322c22c5587714e2a4528a307f285390668ae5243ad5f23c54c97067a3649c9b022d5335c9391d1361626089399e7b96627626c1cc1cc770bb23a4d88f29422c5589b1826b8ba8b713b2ec609ea27622ccd0a526a3b4c303c95130c1e51d0ab304136ce855479186304f509b0ce8f25d8c1564850ad9ea1864d91d5d42dccd4cc01f5791dc3486b2ec598ae62c0d25d9020c116e1825d9024d85d83cabe2a29991e19d2e6ac9792a25544fd6d2ae5854b0618cd5645642ed515cc305572c22a4ab49c9f)
(k 9 17 0x758cd2be29c26cc32942dcab15e102668668a532424ea991b2de58834a3e8a5584bd35c46c4ed2f2cc15149c7b9662b68dae62a611e93a8616e5646185644cd3f30c32a918971669d82bc8713325ccd0970bd4bd1d50ce30ad94308f5cc68aa625e49d612360b31865142dc97a3aa19c6aa84d824ea292357c9796611e51493a8624649c60432429cbd2056116228e8d8ab0af9472f49391e6b82bc2c5474ece346454c49d4515629254d1b15327652c9f91e23625e2389709fabe3b9330bb15346c978929622aa6094e0ee2ee9793b07725e9189727e59ab614726c2cca715549d7f0b0a4e20410252d272cc4fd33093a5291897aa625e18293a8a1cc176b993330e52caf89723d4314514354c28a58a4e25251c4a5270c15145596e14a2ad1b03896227c4585894916e4088511266826ab7a5e50cc335c5542ac6192f334494b109f98659855d3f2ec2bc58a8e13f46cb738cf50a52361dc4789499e252518519c62521867195e0d746c46c8f13b38c2ec45af6b984ec3d94e22c61845ae6a285787b85ba365087b94a1c6bd86784595e23b360f717b51c5ccb738c14ab98c11622a545093ab25ac29460aaa9484a48f052a52598649c615e6787198614a2a54561c1dc7b8ba84795eb98bda8ea98b610b0b7929544aca765ac50ca2b1621628a5491e4584788b2d64a416e94af65985290b1dc30c6b87754c34430cb71927192e1ea2ae28e4cc3054111a7a8a515e2b66bb0a16ea2822ccd0d74fc3345ccd711aa286695e2da2eaa294a2b626aa99eab78c29572a69387a94d28a49c5295215229422c609752667a8478951125784390b12e61854c8949d592ad1f))
(br 124
(k 9 18 0x11d0598b7176a293f145564a789ca769184bcb312735ca59430f65388b1662749c8598249ae2c4ab07ba8a474e348c49c1aea28e348d3b11d055a466ba7e15b15e5389b11d38ca1a660a79669192f2ae4e49fa529e91b04f88f50c558a19760bb15738c334d748ca7a7228627291a760d728691a7e24638c26d434cc47448c679669783354f0cd24e4d4b30b314e26cb705894ea484fcadaaa2cc2dd5f24e5d8c346cf50b116649c68822ca727214a334b313b27c22cb71392ac1fc3b85194e93a461ae48d3f151272978286344294c326ca5a3a2aca8855a4e9989a89c84d99e588bd0b114a4d4c30718890a529c35835936d18a12dc29cab17f14519a5293b066b0a5e5270a52f42444d92733c19cb7986598af9510a929e26d551429fa369b84752f1ae23a50cf713f4ec9b82945096e2a49a89b13750c29c6ba769c86ba1612e29c3b84d95623c2c4478a1922344e30acabe2dd370b715e15e4d8ab53d330a90e329e57caf1861362dc6883f9222a51d0b714f26e5093514f2cc549ea8d8102b48ab1414dc5a5911624e8594a11a226e345592145a45089b9a2d28cc85e9aeb0835da52862c29ba722d235c19ca7ac20ab54ca715327a534b32822a58d49d250718ee1574d5532f61c65b8678af08b23c2f4324d708f334ab1512164d4c30d7186112458a88e207730ca12dc214718a4a521c6918ab085474bb4fc5ec4fc2ad5115e23cb1aa62d2504625514a42a65593a16b1ac2cd3b4dd2709b8a51251514f4912825e8a987b1161dc5995e24e534a499224e688578a89662dc24e59956669ee0b7504949490474d430c6694f0cd5045349aa4e558b196d24e5453746d1f)
(br 154
(k 9 16 0x9d2ea302234cd28429cc50a11921425d8cd0cd315710af5042ec60976938ee30c6695b29e454a12860a72ec6187138c26e9191524e19a38c4ea4a29c8c98a1820a66291912322a42c9385b8a5494771252324dc7105326e49c8a87712324e7a9426b93e0c347c8983b88d95e0ae4884094a25c4f8ab35c44c529c608d544544d71190d753cac852a7649c2ea929d64084955128638caf0d71326094e09928a6b8e25e87a8a50f72443d48118129a1c4b08b0a4e15646d392322a846d39179564c10af186092a0827ca73049d0244a732447cab1132f4504d70d723e50cc30a717660a8a14e2048d8d70972362b250a3e14ea28ab13b0c321ca294f22629ce34549505ba7e1562662651f26e1762dd1349c398c08a8889af2d29430a75145a4a08559762dc4ca3e7a8af8bd099266d288fa8a52852846a8a50444cbd182ba8aa91307711a8f943334d10eb07aa5e5394f27e47c5848d8c329e4ec9191f13e5b8a0a7e2528a9232728988a93913a8c891a9e1d697853a3612e8fb0e2a269c9c84f99b48c48c8a9391135148ca5e24a13a8ca9e09c8d62462b8a72444e88b0fe8d8a293f29e46d1f35c29e35c7594550444cb19454bc6192313e9b89789793724646ca513713746c26eb1a462822bd1f13753ccd058c6561429250d63584a288fa9e0655453d12f13e2ad1935cf70678c31fc254ab09d28c548a513727c6885649528454444d532521ea57c4aa8213a6290228251449430c8da7a4546315623e2b29b94f5349c92212229e2b29193a47c4a5150f55149949cb3)
(br 159
(br 104
(k 8 13 0x55492a82625852fa5c49e8c08b35244f49487d585993125248e9611825f49e8928c1352aaaa21590bb16e949ea0f52dc5eaa22765284dcaf97613259a4e0ae38ca08a8a4a8990a1c64dc4dd250b747c4751b17d2b28996129211d26c47d135042c68f956ba83889715111625c5583b9522942c5271265985988e8d64f86053711f46cb08a0a4a1369496e6689192f25249c1762ad1b09f2cc565274dc2cc49d3747448c48ce311ea18938598599362dc58aa22865d99d12f5845454144c1ac4387711e03eaa250ca096e458cf0cd0fa0e2488a50b72a4b30ab2ec3354947d45)
(br 94
(k 8 12 0x27a6a45849caa226e2c29eb022e25551d16150416e9e92508eb32b885486185b9ae8f9131554dd411372924f4acb025992725c55986122479131664c89305723a5589f35c2be92892a3a528a1838a4a3eaa24285dd1f11f53c11a8d8a94e4a189b859a822dcaca2610246c2dce326e23e23e718a09594dc8947438c9b9235243148f18a578c31231025989711f2ac204475412dc224ca875b22a1a4aba88f82dcbb46c4f89308f2cc2cc8115613e07d474b738d151371c62e649c2dd1f0894dc2a4e350449c5651358426e71a8624e9e85b92726e12229455a7a16638d43049a364782ad232362fa9b855a3a6b84587d12e2445288f0452ad1f54410224c9191a42c474a952545)
(k 9 20 0x5142ed372445088e8c0a3e176604474ab495490a791e29e4dc9b0715a43d54518114271a5219a4a4314668aba261569bb0209299ac893722658a721231752368992f4e43345d8c547416ea2a3e1ea53c4d8e327294ae219e11e558aa96e08947c5248f2ec62a820858974a46b92f11e4e54309d9c653c3b8ab48c93826c939762ac27238cbb11691a6e16e8a84e83145d90211e26c389492c44f1492845f491893a721761564094954491040922b0876a829293e18224e4f54519145426e8e8389022858111f11f1948112a55454b2238c5654f11f3d49293709f12622c6281c90a2444a82ac8149c548b2a087194526e45416e2ac54a3e4dd410c14f57113d1235142dd251414556108da6e15f4dcb9a3a50c2c42dca9494899271714f41f49188b2548aa722c22e2668a90973322c2928a0b024e8528cd2829c8458b88e218240a8a1022a48522a9485087127209b2842be5889e0e230465132504451550911c462848848aa624c2449f6145c56d0b75042264949d14a10a2451d09118262b322c88e8194c107aa8a295911425844749918acc844d1b0c547c9bada2da5852918323a14a328c549449c18c8e8b226c4956123e09f494c524419a35c47cf52dc27c4c95949c4da8240aa212526c4bca91373144bc92a520af2a4628628ee9191509b46c2ac334b113230d1f524b3)))
(br 164
(k 9 15 0x47c3c91d38c5d51f2bc2c5372b211d0af3144a9c623a8f83d91e48846caf057a3e1026294e18a7185891e15e4dc47922a78544a723ea289989ba3e1628d84cd375f447ced11f24aac9860c50c548c9994329c929d610246c4942644288d5444dc8d96226e2245851922a4948129c4643995e23246c5791e1231cc48d3727c1162144486129c4a88f216559ae23626c1ec3e83029295e4e54f2ac948810b146ca191f475a51370c946c494af3ac46c29c719432bc9b855a3e2364daea3d41627a8204bb26c4dd1d13733c46c7588f2f48fa8a26613e9191d23e11e2ac4dc9b46c1944947d23e5799a54835c8ca9628a3b93704d8a5a6e8e9430d71374751909ba3a514b18af040a326ba4612323a514bd0a93351f3dc2c41ee5ac912a28e93b0a29224dc55a461c6509254e41ae91a2a1222a45089909512229e588f51362a26689b99e264810810bd25e8c95628a53c7a8cd1ae23a9ba4618a3dc9346cb3014e5893746ca19251667a859858a3e48c16658a366683e8b3474d1)
(k 9 19 0xab4742ea335334dc8592f0c148c9e92902dd1f4cc9b94108faa29786693348c94a8a23e4f453c4a51f14d4dc57d2f3d44a4cd09eaa28e89b85599aa0a361414dc52d2944c24489a3216b1ee4f51f11f4bc49ca2a2624e9289e8a88a8a3e3b59113d23e2e8a293d3dc49d4f46c49d1514b28a29e35c7ba3645444c8f93749c2aca593d28625c49d375ad2904c8a916b152b888d92a2e85488e91b24a589270772a22c8a1127254a511b24a76a7226e544a291523e17623a9b8c29991529282ec7747c4dcc3a9e938629272a224e8f9eeac89b9da4cc6b94729e49c66493a6e24e89a82282c885d5591374cd71058d75505250c52be50ca2a7a26e44d81093a822ea92ac225e55c999430ac9454f49d8970714cd1f11b44c44cb9a4e23e9b89793709b9c6998b99850ee93a4a23649d6154454492892a9e4ec8e8e326625e9b91513749c4dd4315726e16130aa8a4e89a725e826cc11254cc458ab88fa4e23eb59372fa24ea3aa22a2b08938a793358ca29475042cc544a0a3e4f417a4cc3c8b349d250a8a4e50d452160ae89ab22824a4939ee14547c545251514f4898599135051b34553))))))
(br 124
(br 144
(br 143
(k 9 16 0x2f4578c326235c2fc810812542accd0538f2529432764dd6b26235c204cd0cd1ae4982bc712944c4b72c4554989371ae2625b8a197a5085e8810bb284588a51ae13f284ab05795a6685291e45a6e5688d12a15a3885b88d0c94dc4a90214a2dc43937137334a919b26e26ebc885aaa4a44dd352845d0a513b2a2588cd27e5f89d96b08f355292c4719461165384595ec38a09352664fcab05b8ef56c3bd6b27e9b8718559ea2946b893986a982bc950872a45189f91e5f88ed389f84a4a914aa98668811294fd5b0cd1525b498aaa13f4c49a8e52841d54d0cd5459109717e19a17e7a8d72042b4668bf0cd2bc2fd3b15349c50a5210eb984b8498974ec438aca4e2aa6b8bf35422c2ec5b9ea15e2a643a767184293306baea9f8578aca7e544baa6a0ad335412ad7b03f97e2762a6504aa97e55caf1512f42a55916e2b254d270af17a39854d2714a4389d8ba85fa6aa994d2aa17ead9ae7b8548b10932fc5b85e8cd055ab26485196e618ac94a0cd27eac95e1554a42a6b69022b69b89f9566b8648c39473342f46692e2a66b84b8d730c56457857aa215aba97e4dd3b05ad375644dd510a92b25585456d4a43354d49c1c64dc4fccf19aac9292362d65655316d2eaad8618ad19a2f415a2c4cd5b42dd3754410aa095617b22c8d8bb16e4dd553d489)
(k 9 16 0x2de5d4a88d3176252614b092755c2b44ed6128442cbf0a3926285731292144ec6b89b09d8c3225290bf1ae28a0e21fcd72f42ac324559ae2cd270b31ae8e89b3dc334cf08e92755ca285e5514ec605390c32f4b14dc13355cb985ea6e61861a762bce31812b22bc2f451c3dca1162b9a4e2362ec35ca18a194a859370d327e2ed5b0a74cc22450cbb08d1125f9ee15e718529629da4a2862ae09f224bd15a28a5898614e4cc598e32bc1665793628a2142f4429921ee5b4ad06d2c4d74642bc20433454a76bc854aae2f424e3bc858936345e8428ba8a95e45e4e50e4a10ab8a95e43cb420af0ab2fc5b9522142ac5d942179284c30bf33429c718d717e5e855c9504a97e2a53b20461017e3bac21572666695a408af05290242829c38c25286568618c9214498f213715e3c8c30e20f25297aa88618cf13b204668498568ee26c1aa5695e276408853241769d86a95e5cca10a887910a568528cd20450aae1921e430c6a8da4a8ea1ee0c31dc6b84b97eab8b9a862da4dca897529a9d8a39232f42fcaf13f1732aea29260932ae2fcaf18671962988a88a599e1629b8a394e2ac50c50ccf14e2865b8b34a43bc545432525d8588ad5445799a2f456cbf0d351c2cca593b38c38c52cb314e678a38bf13f3346989495e4d8529569784fcbb0aaa52588948d724c53824d290bf2ec2b65d94e1de45a8e15228615e5497a08d2f4ad0bb284598bf15528a5885596e71a46044aa2588b30a9a8e5384e49b15529c5993756c9482aa9793b2f4112aa8caaa25b4b095b4fc2f45fa6e71a360953545591b07712e2b25453730c548a7098986554af056aa214a6196214e3bca19a61c61ac4b9310ee1591e48d9514dc2a29b9752aa4784f89350cbd131058a6eaa84da8623630c578ab23ccd4ccf5))
(br 114
(k 9 16 0x14f059a4e9e8989c65244ed430e30a993638d314cc33433cb105b9626184d97e2942449895914a5ea6e11e25298855929166a782f49d9662ed430b31dc4a4ab93f1730bb4c4a4a8a28aa79432fc5249d8c90772fc29423cb12f53705b9432f4ab15a2cc5b8bb1571225fa621662ec4c49f4ec29e544b317e8e89889897e5785f90e71a4615728a4ec61a7a14e97a161412f48e858a724d49d826cb10b32454913528457d3346c0559929882ccab0f71329b91b0b32627197a2625f92210a24c9b12f071a62998538b349caf0448bf55c27d3708f1664dd2708f1292cd1b30d1913f08b15326e48a6219a9d866a3a1293348717527a4d48e92917e5289884fce31669d87b1165789f95713f2dc42c971354dcc30549922cc2ccbd04799211d276a883daae5f94a21c24c2fcab9c623c4e9332bc11e458b3334f70c30c314e5449da6e2a658cbd8f62ec598122a8a6ec3855d371022a647ae69386184d4cd2764649113526e9389aad2186244a78fe1225293346d1f)
(br 102
(k 9 19 0x4a42c455a8a28e4dd3914327423c23d37024d7b4c4bf1667b8276a39de1de9ba6609b9ea2cc24cbf514a489a8a2a9248824cf529256d3346c2729b8779374a41524787b90a98853cf546d270cf24649c8d93714f26e50c98a522e648c2b44d9ae2fc4ec2fd492ae9b9ee2aa15555d370771371264da62136a1a668e87b84d8489492cc5fa361ee9b810a9b9ee9482a42748526c2744c95e08526c578a49de4485791b23d3313348d0d024d294342a5310ef4ec93a160ad16e5f96926ead89102b5372dd330972a43bc4b946359532f60c325c2fc9342c1ccbd8c32664dd3b16915e2c44895122c17c264248711751321c4d10b721656a7e23cab16629e50c30d9b2e61622cc2a5292ac22c5593a1565058b0b708b5ac598a0a762ad3749c24c2bc8b0d62dc5985782d8912cc5faf609d2dd5b05694f2cc2ccaca4e0fe5f81fd5123c17e3886b55c1b42a49111e9f847a66559ee28216630a525b126a2a6c69224cc1734d456c55b0a166869492455146d1f)
(br 156
(k 9 20 0x4c48d93628626d1d0498d21363f88b09997a508890e221cf50f50a10da1425648f162928b30a098153d0d05e96211623c53c9518453c6d4c4af09b962162a18499331763dc71a6252818549d371ae13735d491761ae5255b1331c64dcf50bd0b10d32acd70b149c578a11713d53d08f26e1763b8509c629c5d45949e9aa4dc38d4532438cb30ab0e31eeba93707751451d3d2fd3148c50c2864c4b11c63dc9b97e12f2fc9b94a14a618cf0f70f72fc718598ee50c8687192a26e4497a8e857cbd0f511e1c69889f9562c43dcd70bd1569ba460b2a6ec597b1762c4595530bb2ad270e324e1c65bcf72b654d3b0671a61aa938ab0d329c53c868e324e2acaf0b14dc4ec559ee99a4a1422f4598bf15f15149d3712538c4dd5b059abe545490bb13711e5f85e9667a85e8af94a23a579351a630d0d46c910c31aa2a42a4c90a12c44ec6194a16e6b86b91a14a29c4cca121a2cc29cd71625e9312846a9510e25e87f0bd2a46a8411146489e9510ba4c8b106a14203526c6b8a7184494b129417a5089a2c214a388b123426e1429ea4624698899a364a8528bd11a0d44a92213316635c7182dcbd4dc9da3a266928778d70bd262718d548c22c6a9310f54a5270a9aaa24e9b90d46c25634302928509ea0d748d3725e133285291294341c69985e9ea1869ba362462fa9b90d4c4224614a51852f51d12314a284448a8a4e24a5889b8e34f49490d05997a8e8ada3612921a778509491ea9b89b89eaee5ece314950c52498ae299b4a12727651d2526e4a429435c4dcb315138cbd4743544786ba6e4c44a4f50579512f4e348c5845c5252aa19e4750d46d8d15443453c23a5e94e4c4938b71869984cd1b2c414a5389f1362bc48cd50bd2c429cb311d2dc619c621a15e8d99eba8244988d714e5e84cd2711b30c5b8af19e35ca11232366489895205ba3a9b871a4649c27a8ea5246cb11b479)
(br 162
(k 9 18 0x14113314f49c8d9292944cc9391b102236589ea2522951d05d9ea4d838c529762f45593d3dc544a49312c4292a19312cd230e329e4dca193f4bc48c9895b29e2469b9434cc4741c65e89313629c648c34cc97a1a42c53c538998aba6250cf713351c5341ae7b97a9b84cd3142c9da321432ec2ec618ee2cc2824786790b1c423c99156354bd05899e2ecf549c6741325e93546430d4912629262c544b30ab4dcf50544a52f50d46c910598c30b349d612822624ec2cd272364342fc6ba323b8a18918d724e3baca2620e26b8992524ec85891a324cc4cc9b236498a18918b71232cd271194ec9b861a664bc23c244b326e8d9ea4e82dce325233c474bb26e4c44646485da464742323b852a6e2625397a26e6185389b1865ba66292143464778c34cd0b05d9221ae1265982cd3d09eaa25286b93d244bd14314a464469762625ba4626c9485446b8a8919224bd474f718b068a7a35d7305eaa25945945ea62a78988d1276a189e9de2ae7a8274bb16e1225485d992176244bd17b5042ecd1464344a8a6e93849d1914a0932950d09b9c6618948bb16630cf546c85)
(k 9 19 0x1251330bf47c4cc2fc94a3ea790d159464af0bf1294cc9a9ea10d4cc4cd292968e8a09252320b15544654d16d4a447d4153c07f2c52926a7a8a7a3a14f244a0a1a8d894892894a3ea0834cb16452712315321c9196b2acbd92ebb95b1750975ed870e31aaa3871898aa6ab8354ad0ee1aca988b071224d715b4dd1f05597e23e23e8e97a2ec98a1a2869784789195b29e98898a6e42c1c6cd853a460ce1aca78a72ac4fcada6e8f8618a505da4698a1a23e2a69e8ef2fe43433d4f4742b48f8c3097475434cc0689aa5d4325192fc48c8c97629247cb31752c42fc8c95a9885042353b2624d51f08f2628c90d2bc262649370c94bc85864a32059102558d50d54ec919372165f824c6a8732a64dc52a3e26e355232f44650d35c07f2fd531364c44f4b30a997e4085f92f27e17e9d93126615a5d9c623e86a3a7b82f46487610217a918a69924d5370ab15e11915a5597a1667aafa18627e1463ba3e29c4d8539de0ab47d8b11f53c29d372866a8a1937056a3e5f4b697328698aa6938a781c54f2924644dd2726a8f91d03b8b10ad2f51926a7a89385f9ea4ec17e324af1862944ccf547c8f0f52923dc9391f21a2d6a0893a6e2ea4ed352cd1b07a9312f65d45d44c4ad132488af47c9786b93b48c0b35645293109b594a30cf0fe2ec28d1f3d42ac9d8f513248823c9109135c9887a8fe24659827651a6e244558b347d8d08c93e594a793d0a79568fad20c32166b82ac8947c3246b94e13e2ed430c31ad5749c3d43d51f2d229447c47c59a322769a8f524453d0d46c122568bb0ab3d4244579a62dc244c914a0ee07753c7795e1767a93608516418cf513e16e5689b30d3327551))))))
(br 104
(br 144
(k 9 15 0x13b464928ba8ab060aeaac855b168f9629d95225c892f442d492522ae499270a492f08b12e2a53b3bc874743bc8f8509561566083e8438ee2925ea3a2a828c564609568f8be10d26eab91f24e192224a10b32369d84ecbf11f2c4508c497a27628c559453246104799210b23c890894342fc99a524289491f05153b2c581089214a92942f45f89b9624a456c779370c9162a291f0934c442d5923a5288e90e3980f6324ac8a92845643255112f0933dcb109f4dd494c44dc524934744dc3245e4a8a662664dc534732c4266ce9373dd312521294cd1d216ab87b86a894a6eab84dd572ac11eb98ee939361c62945e48fb3a494a69628fa365b90d28638d890a2a3e2368597e23eac8c49420b747cc122406d284b112328e44869a3e14255959126a48458608b60b65882c51f5241168f90d23614a4494911b42c718ee23e2ac8d90d1662367189b24c564a12a45242924b8b70ef21c9324e1129b85689f8c155c598a4aee49ca105b91238c2b4b105b9de49a760a398b5e5452d628aac96926a5545654947d2933452446cab92719e4bc4d4548a28a52251f6240e60be22c7789b2ac47937225410cf0d551c2ec6089b2ec9f0bd2242f4cf0d524c5289b9569986a854c6a942608bd12a0ab17a0fa5b8ae448a547c354a95640bb51c9b856d6b26e2d2a38963c85a4713342ec4d83e8f223e4589ba3627ca90d52aa1c5232c424c4f85391a2242ec6789315629ca10a92fc214a50a11551b42951d2dc2a422c548e2334b14a4f5)
(br 102
(br 148
(k 8 15 0x4995742c0bf55d0d24a24a9da6649c44cf5135135159055ad64caca6753f3168f84c8aba922768f842a465297e2ad5712e1b845a4e24eb489391d050a4e47c991ea23ea48fe0fa5191b042b62126569250bf10d24cc109352412650cad093304a114f2b69d8f54cd511651611822648d82644daae25c54a7e1329992612e09322c4b8b623e3f8a30ad13299aa21662ca6081657d2ca2242dc995448502646d24c16e869474cc89ad2728858a994210b2b4224c10c11c63bca14cc136ab9262a234ca98b31271c6bda762a67a85ba3e13e2dc2164dc9b17eab817e99a1a4985457b47c23d3b3dc3d51b63412e3dc931430bf44d570f70ef5242ae4ba269d85ec8b06b16e2b6499a60d65f8ad9661792821acb71a609924cbf4ec58c5b97746c2febd847a4e126ad8ada3655a3e0b724c1f4b10b7224224853d545)
(k 9 15 0xa2860885236c688989a94527e8fb025940ca46849ca297947d650e317528a3285b8931b447d472c4a9071a7e46c2825951f4cc15ab291f3dc28e929232ae246a285151f47434c54a3658a922661629f8c5a4e2f6a28a296ea093547c868a4a4ab4813ea289b91d22646c49a82175525252c44cc43424c4ba8a8f92726e5b82d242c24d1f2dd412fc890c696942c7b871a921e56114924e0aba8228248a7e6345bca98e34cc52450460912a292747d5908f9432c42c4a107b90b2b43dc499660854349b96e0a493e2dd3327e49cb48ba8fa24cb11e418247d5930215927c558a528abc8b213324c23c558559268f85091f2a685824cad38c1e43e86346513324e3ea9a12416e3ca4a1363696254a6214320448c69962234488a494256413e7b9660f72cc4f92611b24cc110d17909b435572b25b88990d1ee52450d3302d96e0ea4585b95a0fe518359568f827ea081f5655151f08fa1a8e8ef0b72368992638c286389491261d427e398fa588a126421a4c8f71ea28a55c28a5b8a315629589099204b4a3e1ee1669388e852aa642d1f564276599c62c80a31c51f24646c8e8a2a9a2d29296256444c1334fcd309f9a6a0a3e27e9b8999de5b847c398852942949913624a5197e09f4954922551))
(br 114
(k 8 19 0x10a27ca9099a62584a29512522044696e2ac514c9038c8f88fa525ba3a49c5593224e544a10859262328ea3a8c9272643d838d512924696610a678a11462a433cad11913328cbf0a493b11d38cb31522249f049a6642c9395614626254927049a62559924883bd4511949c16e8e88e85da462fc4b88e8b61ac4989392322c4745f88e9765253b2b6a284985da8a9f89147c19e0b625c9317e27c93a8a52c5093f44c8709e93526e49c22649a62b98988204774745145fa2649d5708e9c644c38d45091aa29b91b4ec474265450996244ccc9262162548514e313123c8691b5a51f05b82d9664c84c8ab10aab83d8a312716d1d059a3a264930931314ec5588f4cd2929426202dc8515927c64a6651493a628c91d08544d65021a9982dd0d4dc55a628c90b13f10b49d1304dd0d4cd1d08697e2ac8990b094a6627e1dd0d28a8e926ab81c698a2646ca111d5249b)
(br 96
(k 8 17 0x1ea1890d6558b349d1f11f44c2644489347d791794cc49cf71275954509daea594a90ce88fa4e44c871369489389b226d2854c89a3e2f29393d2ca13315326644a3e7a89391313694b3212946c23aa0a66c685653324e5149e8998f55e494a6212751426647545434439354640ab47d27262153262434a2a3e46491047d27252ab93b28a8984889b46c145504a995947cf5127086a628c82152924e4d8a09ea99ad209d92e2fd1f26e27c2ed571271191dc4991311311929c850ab2848716912e9893313d23e1660ab4fc2a6558d549d1f11f4dc1422145e8b224ea98d54c55905588908951486a3e46d690a71664c8508b30bb27c14255c9f16693a2628a43447493464910949272142668c877a4e24e89889877475571132841569391b5cc9b08113d2764bc9b93314549c24e55a8213e8991d224284598bb0a714214e408854cd593d551)
(k 9 19 0x4b8bd17623a55c26eba9134c44744dcb31e41e5235642942944f8ab2f45d91203553d47ca188f9530f29893b5653301366aa3a4ec98a7e0aa4cc815242268f82cce34743328e8bd4cc9911d21a2ec98a320ef29223e42d3f246989190cf176899922d215344cc923253ca48b49493d45251d46c23e9a82ec5399209347c6a90b246ac849a32989ee1662f454c21424a3caa65d8a50bb2a65e8519aaac848c9f14613e528a722450c599321572ec2eca115329c54ca3324324224649351694fd1f09f4dc32462cbb3bc598992ac4dd1949c10a4d94923e14a9d84d8a54fc252999ea14a8d84c44d8a510e9f8b744c54cab93b23e4c4236449311924889494a1292ec589ea4d5272a424ea8813eac8d528213ec4aa244814e14a8f912a897e0a89aa4497611d23647cd5524568389660a8956294890e41264744ed1b24e44c294568469668faa224627a8ea924c81c84c8ad544544bd27a594a4a3223e1365d88c89ea625581c4a51765e9920f6999122a64c9372620f64cd0d1924bd51059a3e9494a13248cf51360e31922fc4d8b3544678bb13d2ca98a2612f2e64a49f85453d54ca51714dc8689ba260b74a4f509b166325491295051b048a1a525190ad1292ec648988678f7176a884da529f834d1f29c324ef49c8505b88f9626986988fa3a2440f68f94a0d348cf54cc4a48b149052a3e59499a3a2ca9384da2623eb8886ad20a547c9192756447c588b2a2698852821d1f0fa8e93114928647cf513694a7e1292143b8930b11327a84dd4926c488a4a325051b2a545)))))
(br 100
(br 144
(br 143
(k 9 18 0xbb4cc1dc21c3049554c2bc8f27e5f8538af08b12a618549462fc4983bd511824fc459272acad16d1592a252457a7623626a5599ac284785b5572ee6694716e0a130d5905b9869d8668a8a76439c627611e28cc315135c1dcaf4642c442cbf1772dc4a9375144b8b70ef14522d5930c1dc618619de29c5ba7615a30c508ab14e3485b8ab14e3e8618619de438998ef2940f6948ab2a646caf10b0da4fc54cb6850a162b894a7628a8d8949566b82ec9da6e26eb59691452522045b1592aa51440ae62a62da3e94d1375649f9569391208931249460955334a68b695513f56ca99ae0fa1566194d14a1da9fa8a86815657aa25cc53421d6d29256d3b0af12754d591270fe2a43b94a0ab21ca491916ea28578ab27656d310b9a4e1dc56c7f2326b9ee0bf4a415eac8b49594a527127294294aa9495142953108695e1dc1dca305195a7182f8a12ac28c2b4811525f99a15551424e3d8ab2766a84ecd528c2e65591643425ca88ab10e28c3f88b0ab5cd5335d7b)
(br 155
(k 8 17 0x9552417e9d9522ac304a70bb2943bc29d492242ac528a722c30c6b93b55c22c9b0a9aa25ac98aae136ac9272ee3ac54493aa6998a2ab62b6ce8668c31d6c08ad9515cc5445da7611e7b8ee0eb5241eece8a556452422c779272ac548a55140f6a8a62136524518a914aaa8ab92f035d51224ef1ee22c55d3f5b435ca18a908b26c938a4ae6a98ab92960423c4b8a51522dd3b21455c55c8b0770b122c550bb8a333439845a4e0ee758d71fc4a4a916e1521c63b9512362a64088b26c2dc6b87ba4e2a44cc9b4fc26c668c095930c4a4769ae1869d8b9a4e7794213f35c2fc8c8772764d4548f64bc5dd270ed25e7589d89a87f35c1dc6ba4e266758e354cbd)
(k 9 19 0x668c31d64ec26d25055d3313f0a74bd4926c9193b4c41aa4586a84590e938262568e652898854d2f0974fc99a922ae5792726d431430a1a1a29d311d630c4593b1ac0a4a5e4fd3121a5149b29627e859232763b829d231ee045936508bd15e1dd0d24e27e2be4cd4324e928a18774648f09388150c8d84092315646ca71431ac8687709389397630c4da8646c49ca723d7315b2c25cc6aa763dc9184da5e9885cc4da625783ac9890225427e98936a48a984a8f715229d491262bd430eb115081545312f41dc2ad332a64bc4cd3f55c2b65153114562c4794302bd4357c630ee8c824d431312bc5e88dae68697e2625cc4c4b994255c44829d272ae4944493b22c09b4c4810408bf4c50b524149454b09530b993b204a72ae98a86028d2716e409154c426d490a5a6249c9795742c770568b9aa62fd31076a62b08978a8a62a48584730fa2fc47a861154c4771125e865cb990224e46ca28ab2f4ab84c4d528a4ec77123236c089d84491610a5e91e8c87b90b0853b4304b11274549510b10b28aa38a9a3648c9f89f8bd3b494a1a6b8408850a13945488b14942c4cc22c4b9574fc8d92f30c438a482853f5dc2c47288b1314fca1aae286438a18a90a126d4733428c23cc34ece31570b110d09b3553109b16e6186aa4e9989c8aca325557303552551c948938a14cc5fd314ec1c624c5daae5cc51d3b50c51c669591ae514989812765253f0a516926c2fccd1311435b4d72e62e6a28a58a3ae69389493317638d3b4bc16d50c9a85d56d182979ae292ac8292abb2a3954506ba92988284b712e2ea3044a48908b23c23d5135c50c9294a9da1613b29c528931ae2dc5ccab0a752428e5bc949621ae2ee50d473b4584116a393135486893a521cca70938f626249cd54ccaf48cef)))
(br 152
(br 119
(k 8 15 0xb095f1494bc9d93722611f27a4a4349ca1ca4988513d2f54511f5a44643952f38ca993d2864ec9ba724a48faae12315744c8f9ca272a985ed231ca2154954455d13126a884ed57292718515133b444cabb562b62a2abb2e2ae9e94709742c5b5290559c64f51f4fc2d229c4e8bd0fe15e5db1e156ab88ca3e13755c9b49c15e24d4703d95ea78928b4a8e4d91f129232ab8a28a7aea4e42bc6aa320af26cc114f2d257d2523e5385ea6e49c49449d9b26e57c859762162bcb713723e232ab8b730d33)
(k 9 16 0xc489dafa1cc2e6a98a9982b498109322a13aab88faf22aeafa8a31449c514ab93a23e4a4939ee2f662844d572521656056d12215744c2ac58a3e27494a8a1c61561266a8e31624892911f5b454c38c3ba3eabad29f8b29134e4a905a5652461371c691a7251448d7913342c5a43354547c4e43552326e47cc5085145335292a48aa9215138c9b867a8a0ab48ca2a721568a8a291547c898a7454a5889a722be9989ca6e22651d0b1514946345451515251445a3e0af53cb085195a11e5593949d5314524e1025145c4c115e5d4bea2a1829b85485fa2a558e34d41dc4083142bcbb1dc5691e2fc23c9305d8b744c2945ba8a1769b8a1a6622685848a4a3984889314a22c5d8b738c22a544a2a3e42c929272ad3f2f413a2164894b5d444c99b0255c2442a51313a42c27e2bca92ae275335a4266ba899aae52c2529f8bd5a4c11331332f4ab89ba92a2860849957464f7048a3244c2321dc9114297a728685254f11551caf88aaae15326c2ca4da9e1dd2712924e38d3f27614e17e9488a89138c93a5e4dc2fc5388f0852ae4d89997a4ec266b89354dc4bc4cc9ca1a578579372766184da4e8c824c2aca10772ec5b9c625424c5e871a921dc9391e21a578ab939157252bd8c797b4cc24c5587713a2ed452fd2315b06d27414c9e85d97ea982fc91204152a98a993a49d8b08f14527e5f92714e948458a31331f45943d85dc914ecbf17630c5b9c61535445b9191514d4a287b91649c25d3f4dd1f04daae23ea294b2720e309724c5b0d612e57c9b1769f8408a293a03f55ce321a3b8a29571514e451a6e07b1f46183e95e2524d85d8cf23d2744ce5))
(br 140
(k 8 12 0x28a2921744283ad492058118227208f4e4af11528a2a5350850f66b857a5e514915444f4c12f42c218660a6a2f49511f0478a89ae489132f453c244eb2a57109b88f986a28488c34e44d8605392bd0d12914e26c4795e1dc45a9e23655c55d3944c55c9da8a13a4bc3b8ab8b757c10a45a6e1331dca28a29168f9861822c2a1a4e728604d729e30289889a8a47c4ec428bd07d2bc514bb11e28a8f853ac29389b84d96e2be51cab96d2b25785789c91e47d3b28a0f630d274ccef)
(k 9 17 0x127185162595132862e29288d85f89391e898ab1c61273ad3711b4542bc52a4a4bc122a8a7a8d93715726e8989b9522268a9430d2aa226e44c55ac293aa65e8928488e32f44a86791528a2f471a269a85093b1234f43349fa6e49c8d84391b0c151449d3711e26ea1a26728d7276604668a393d515231132842bc514d72f428a91a6a24a3b42bd3d05e95ea88558bb2845453b28a939570a9a4e55d37089a8a33493a5e27a27692a667782ad2517a5ccc088986b86b94a5e82a4608af922a78a7ae62fc8995e142668afa8a31229e6a9268d835caf22697871aae8682fcbd0559de6b8a902ad7b2667795e1162f477a8a1de0a12a53733425e1de998811164889793b053a9e999521332c4cd4941de668559c6728918668a7a4a99a1a266858489350b128a548312a792230c2bec09d64eca281aec098a9aa7221a1d65155f3341626189999a728488489d65155146c30c5485488593d24462b0215e728bc8e528419a9296219a27635cbd1ca17aa2aa28f847d350559ae3acbd0bd1393148589b26a9ea2aa48204c1081049ac29f93313328411657a72668272369422058104599a4e847c57ae20e260857a1a2146043029ca1a508508759574e411e2b51f21ab488fa8a9f83345689b604428af07b285492a44bc1322bc9c8a79828699a30ca29270e34ec1864ece32142a24b8a18a2916ab843a9e13621447a4e898a4a6e14a0e31f4518e2071544890a52c45385793214e6084fd7b2864d4a88c12fd1f3942bc55c23c55c931362ecaf153285130499ca26a9d94951430c2bd691ae5145146ba922da5a4b092529e9d847cc311f35c47d4529e4ec57aae9f84f4b495e2d21165693d47c55d6113623e9da4e26e29229c4e58153c63cc0ab215eab8ac9862ae4953b28a49d333bd29))))
(br 96
(br 144
(br 143
(k 8 15 0x5388b152214568a127e558a39531daa99775b51b26251c4654d0b5931544a69aa1a71ee6a8b71124a5594ec5cd27022ca995917c892acaf02ada92da9391912712e769450ad4d4254b70d51169882ac3b83b95e21c5b91225c4aab26182c47703f9525657308b12924c5495a15a2ac2d2499022a415e9491a5f84983b96e08b2dca910e1265684b9861165084ec970ee5785b97e4499a27e5140d28d85ba1ab484489706d24c1124991611250a520ee5a4a992709715e94aaa2aa5a4a69311e455cb6a326b83f84595629c2045590e1191aa5d87925455c464a714222d9111925c1e48c8771195043496924c22c5d9521622d65594506910e2dc5897627e2d6559262d627629c3fab214e5d8a8956554d55ec07924c9b94e2ac1623b92e1622a6569160ef1e4a10b10f21d4951cc51ca98a39560618eeaca6e0ab54c54d3750446c4b93755449ca98770b14fd45224f5)
(k 9 16 0x21a1166b852cef1ae1de458ab4c414724ea185b8c30e69bb3a21a2c257cb6a321d644844a864dcd72f44cc6b8a592f24626229cac91956c578b32f4a192610d3bc4c4ac9271ae5e9292840a749c61a8614326d3104da62334bf093a6250c465232166b897853a464cc57853a8612935c24d430ee66855866a865146b92f2fd0d04d86a97e30d3310d3344c466a5e12942cd702b52952c8ca4e778224989292c22b48c9862b2398aca3a2f2b68a149d591594c48ea6656c1024f8773dc284ed16d2b235c285274a49b08d16e2665899a9baae18617627c5f8a75e429cb319a0a71792c45d861a1624e15e619127798517ea182252916224e7b85bd43162116859de286ad9ae0d22c22fc5a4d754c2c454861ab29b84a961355310ad9d62cc57c3547935c8d8a3a6e24e4dcbb0bf1cc0e64f93312e2c4c31310d535c50cb32bd194ec1aa5143ba622ac50c22a9895135417a989022ad272b60d54c55505485d89356c29c6b8af51c35440a2a10276a621394c5554bc26ca888aa5e24e5649d8d751c1dc6b8eb48c1ae408f70bd15e93ac21762f491a8a16655a321ee8d89782cd3123a2fc27cd73dc35d470ed48d0d1270a126c1865d822491976acaa217a4ecb10939da538284ed2b230d6f0eb13635cacab619aa380ed55c9f26c5591d2767ba6eb9854c630634bc4b898a322a2152aa85154349c15654a6206aa4ea88a3a8a8c8a3ab61128d83c9474dc5c422d2748cb115b26e1529393f27650c0b335455a4e4dd51055c7756d232ec56c0752b6538b135455a622a614e6aaaa272077564750a7232a88285592aa448a08a92c5370589022acbf0bf13622440a8617f29c934cc26c54c26d4550c2a6aca6e23649c9794e2625f8b33b4f5))
(br 140
(k 9 14 0x3b93355c1ae8fa8a1d655d7304ea66266a28a391f46d3b1752bc35c9897a15614535c61a760d727d5714547c44c204d71862acbd12923657a2a18a515390a39694cc1d5393d42a247c9b8a593727d7f17f46c24c7584b0af2fc8f89b4cc52c12ab285e89a2254523eca899a7209146ca288da162dca395759418caf13e29623a4c42449f5942155729c5ea6615e4cd1f5a446c55c8d9ee48c27c5f89b0bf136ab8988c356d3309f17a9b82668e92235c618b747c7743417e4093513e11f194c312726c44d1b0911262664d95615647c9493521c24450d2712747c89849936c284493116647c9a8948ca57840855d331264d85b8a18a89224982ae4da6642a3a0ab0f6998b71761294744c92648caf13730c51457a3e869ca0bd0bb5153913955c4280b74353129eab93b4cc26253898a8e2529d89ca462ecaf097a8e0751626a86a8590811ac9a8c32749ba667a83d43d4bb15730d331ae21c57a3e0911865155709744c4bc919ae2aeb98989451868f89a95e8a82c56b2c22a25345890251c51ca912f152559590bd1512c4a393322a47cd50d710e26d290558a2a7a53835d472c42acbb0ab15955d151572b28f84ecb323e949335ec1666a91513a4cc5653707b26e8f84fa5212223e51cf517a2bc538b32ad8549cef)
(br 148
(k 9 18 0x4f4d71313bc5450d09caaa564a58930d75bd1316921a48c1394352f27ebd8eb12744d4f09f1de07695624d4f12e12e5f8a7435330b8a6209b4c4a91ae17e27e27e5b84d8bf4cd6907593e136998af5450d13114f14e86853a6e2bc13f2ac9b24c12e4d84da6e48d4308695e21c98850d3326c9b97e72aca21a3bc89826d0d59459486a72454a10a704fa1a2d253a9e35c4c46ba862968993d03bd3326c9f1163bc939122b42668697e26e1d615126d1d4353f0bf09b434a927a428408869de2b44589f152a98a1a3aa88989de9990b26c4753d24e15a13f4cc9b24c438ac98608724c568bf44ce50869ae9a8868728a92fc49cd71333bc29e12e77a6650c939364f450c5c4ef03d8bb3957b0ed54c394a91394343949344caf0454ef0ef4d49b9131364f826c89aa215327c5599a868435391b42726695250aae1ae4dc2bc539ca26a4dc5ec56aae898a994f24e4d49b9660aba2672872a6e548ab8449ca14e939330a7a66859de1262cc5694f1de35d3f4ec262a28225690872fc57a7e0cd48c938579ee1691169f92753c51457ae219a3dc93af61ee35c5386b97e4dc5149754cb3035c5652761425d3d5a45641b53d51422551055a4e156a28af2b4ef0d70af27ea88c30449511422ad3f3350d0c30cd2cc2cc21d3f2bc24c234af0d216e6697e17e2bca73951f)
(br 152
(k 9 17 0x2b625d132ca51c859331531de17e9fa3e1134fd4b11314ea288589e96614e5e8559de9388f89189ba6a2557909f22a47c3d49da862f45e4670bd27e758bc92640842ceb0c54fc55c5b9794cd0d1e40eb1eabc90243413672826c810ab4d47288e93eb490d1a44909f1ea5c44983551328a4cc8685398b2a62fd1f1514756916413f44ca2876a1a29e858a2a3e1da47c4e89a95693ad2c486a8aba2a1ea5586a8ab1662fd3f26a2ae4fc99847cef5d5371373942ae5447b9331335a51f11f42c1dca7a4e1424f45fa26a989a93f11310b24e44c9f09747c47cc354c584e509f1da26c544bb13329c23e9f96e23a27c5390226629c5d8ed2f5371e42ea23e598bd4fc4f4ef11f24e9a89a8b31de2c25e85e89b1022ccd50a116626cab45426649c8a956728d2ac891886a662464cceb2162169388e9ea1690bb514f547c2bd1301dc8127c4985b93a166514a996227e5599a2661629f886aca44ca292726ca908993e0b144c29d2322a6a81626a9220e64a86a8ca5e82f41a4ef355610f50b12f4548935144fc77a6e1662f42bd23152474285272ac3344d8a391624c4a889a8a7288986943539)
(br 156
(k 8 13 0x12744cad94f2862ac27a538c546c9396624e8988ea861ea5487a94f0994553554c2265ea6e27a17a4d46aa261574742ed234dc2ccab15b26e3d41da59a7a8d83549f17a2cc54d434553f13d05ba7a8d8ac8bd1429b8578a12ac4754339444c13329c58a462668aa8a2261132449ea463d4d50f54dc14291956778224930f7076916348498f753c7695e29c910af18a6685ea8a26e53c668a72851b13755c14f55c9ba3a2f44749128a13e29e5799a285330bb26a2dc4bc9344d0d)
(k 9 16 0x939da42c868a386b92728ea989d13f55c51c93a8a8f88593d47456c7794321a9984351f17a21a5988fab61669e859a268d8939351351c45f859a7e22a166489de2664fc9b09113a6284e8898f527c55953061861a7e8f88f9ea4ecb31150971568f9de08fa7e599270ee1452cd152f45909ea2a72ab20c54d45f89b05ba8a4a84a97a23649c26a48a2a1227b9660329225989b9367287a8558e547c4d4bd13624e4cc455613bd7b12f26a18a2a21ae7b9668d88fa662668ea1a22a46c2fc49cb347c47d1307a9662f48108d95547c454af2ae3d5350af2e62ac0ee25d1f2cc2c43f97a3d56b54c4341dc4988686d2fd1f0b744c9b83a8599151dc2dc5597e166628b20b216e599ea1452cc628598c51dc4344342dcb347cbf03ba3eac84a9eac8889889a2ab08435652ae3d49b4fc99057a4e4349984354527644c3ac89ad28d8ba8b4ab224ea282acbf12627e514369662b4cd1270588c51c4cd13f236898d28f81c53f0713151d2a5451cc911862bcac8d515617a2dc93a260af1565e92753c23e565451aa7a81dd594dc0af35c3b97a2044a8628bd5642bd4754c0b708b25cb48ab47c9797a4cc9bae2022ccd0b7126a2a7e2bd1f28626c47c5ea26548664a8a6e44c16e3b88b2a628a2d62a25bb122a43b46688e96e51c51d6d5a53f47c55c1dd1f4bd0d12727a44c7a93b21a1622ec548af26608b25cb70aca7e558a28b987b54c698d549d1f04fd750bb4cc2ed4547d3712727e4352f3bc89))))))
(br 140
(br 88
(k 9 19 0x24c1f523049871a469c8811692468d9222be0fe91a2a1d619e8e8d71b446c918af92345448d390cf1ae36a8a0d71e449454440a2a4889d8aa11e26e26e1c64dc9148d1d0a711d1b53b11b26e122369ae30c236a8a2a9c846c46d3b16b4cc9b8810d74e49113913b35cb58daa297a11b4ec0b35143ea367a89793b1eaba91d12f28a4dceb08f0d5474a289b9d638c2bc8ea769c9520599aab581d4d518c5d48115624e26255cb686aa4e578579d61aa0f757c6335c6d13b13b1ae3684ec758daa48a2a3e0da5e8f50f451c5d55f15f2bc4f91e14157cb4892aa209b1dc35c9323e2bd310758d72043894d5b41dc5d82ecf72542ec8f07725d450bdaa22bc1dd1b17548cf50f51aa2ec8f8a4a6e34c4e4718b730c8b18408b55c9b09d8fa50c504a6ada0fa0fa71a62578eb0bf0950ca6a9ea54856c7d13716f2be29261a76ca86a82a9aabe87131a6555124a19eba826e97aa22a28dabe7a86a9d608157c27c919aa9383d51b1c624e6a9250d51ea545955a411e9da721ea4ec5e8ba9c6988b787d13b46d4d1e521071937244244f523e102bc86191e4c42dcbaa8a132354ba92516e548a28bb17a0bb2045eaa29385e88f26217a1868e9c617a6a830c650da2764a86191e2a224e559452765e89b9572264c4619c6488898ab23a1c6989450bd1949b8d50bd28a479529c83d4790a68f2c683d0d549c0faca9231571ea3c9275d41ae5685faeab68718790ab5346aa6217e34ca90a9176a284e47d17e4c4a28579aa35c698aa28a49c6b8da9086194522649c6b8b311e2522bc55cd54c41f41511557d4c449c7912212e545452f41ec2ecab2de5151f454ef)
(k 9 16 0x8e8f50598c54d41a549133434911332044d4a48913ac29655ca193b0bf1dea38b74cc5e9354c4938275330eb4d449c75a824344346793517a98867891525451411411412bd0d0eb1225e42764898a9a81b4c552423c5783d4ef2364889aa261eaa48eb0b74757108689316e309654c539067a622044d9130cf21c4cc5b894894a625047199e578910af2cc0ba5791d10e44c9d97e0ad2442449391d1024e4a29121712247d2f4e511f06990e15e558931361ea449762cc26238caf33c2bc4497e09f3d4bd06b25e2dc5589f05ea7638c8d8ab13e5786790e1569389b1d676a420a95144745498a0a92453922a30c4f8604b28815147baa228a9e8a2a1623e27c7f08114538c8d92607a62922302548408a29228a861a825e8504314912a42cc5b8c309f087504489522f5450e30a727c6049511315e30cb311316e34c7589798617a62ac28aa6a0a495717a48a721b423c9d10a18a5484e430b1a2dc3685f93a2bc54a820629225143151d09130c18cb590a998618eb4dc1f5290911e4474baa72a8a1a2a217a2823485e8811f51500f2718d31ac24c4dc47a664543f927544bd24430ca89272742449c95277823c47caf0474e3226a88539022261c657a2a14e2bc4b9123e97a24e4389b0e306b1452243083f922a48a1af60964e8aca1a1229a88696e6184dca289a9867187b9261d45388f93a2dcb339499))
(br 88
(br 144
(br 164
(k 9 21 0x2ae99899a6e0e63351f0a18ef2b4a68518cf1562ec5e8bf1868f91214e55c8fa1623e23ea190b5ec9c81f53723e7b87a88e8f51d621ca91ae17a4c4758f21a61d65e8da17a2a8224ad0ad1a62499d33422a1b43c9ae0aa4d89b9d6334236669252241e4998d53d4334a2952d08e35455b1de34c54d6d2e6978538d75bc22cba8ada7eab89784b9c617e538d74ecaf8758d724a8586b9333dc35d1b0d725219aa993b47d8f075912216988f52764dc4dda70a71128d97b08947c7bad6408778b4a3e50c6695b26e15611e2accd10b0d34ecbf35c4dc9b01a4bb4e45f84e49b1c622caf0349aa38c579373dc0fe2049b97e6b81f5393353117b3ac2ea13697af60f22ec6791233445866a367aa8e0ab0792f4d51121ca5686a9a65342b435d290568e62251f0ab4cc8d99a0d21ae3d4ad2fc262a39331c646ca1a72498548d30890612b4d71370d70496553b2da2a45b5312fc2254514521c2725f9361ae2a25f9d60469521ae3caea2ec4fd453d40952fc9704592e3c88f92f21c1e4479ae0f29b93930ced13709b94e758871371666685493138c0e323c2f4a750c2627195f2fcaf14507f4dc3b9ae0a906a235750923345d41e47f11a569ea14e34c38ccd28e19a35d373bd23)
(br 68
(k 8 16 0xaf2fd3b186276668bd0778e33346b8a93d43d4498bd0f56249c85f83c8a93d4389a6569de2bc538bf4ec9ca521cc5cc4ccf517a4792504d9ea1a616d272162fd5313325e2f46194523a19ad585d88b5cc514266669eaab8578cd2f65a45f5534ece350c15a5153b2ea49449d392aa28a5559d08ea7615a3b97511d4e44752955c33a9c97a1514a4cc9753d5370ed16b6145b85ba8a2945e4c29711ea30ac48a986d2aa2956d252157614aaad214a334504f52da555510a909f8aec49292aa1b5451c46254d2ea08da66668d70972ea9d8236669752aaa08da0daa28999ea2ea1b4792b456ca9854d27102a89554951f)
(k 9 19 0x26e4eca197b30c24e8f871a6219e11b2b5753d430d371274945daa21372dca99ae23e46cd304bd513d4d511f2362f22aa51d8d1795d4f523a28627c33aa1842c93a86928a195a17a75aa624d315a4a689285e454cd35b4728794c48d91d2b44c5750a3a3e4c4710ba8da454a39aa14a14a1e4ed19a92ad2534a28d224a624282bd92333415e9989da3e29c49c35471a3e15e9988e1022dc8593e1367b937246988988f523ea2847c26e9f91b0bd554f51c4ba8a0a4a24aa6823e71af627c51cab0f513e9b847d892eaa28aaa462aa57cf709f1eea6a62d4819466b3a23ea284ec7a8cd5b41c48da8ac4826c7a88715e4a91f11d504d508f8d51c555011e9197e1a88d0f21a44c46a94519575057caf2ea47d310a53d4a0a4abc9521de0a38ab49d255cc284a2ab624e51555047a4a554a29c60a13ac9391d28a674ab8ab92717a3ba6e08b65c4dc4d84dc7d1dc558d52843285b97e2e635c538ef17e2e65595e17d19448c7717e5e8a9a760d514eb98ef28626c1a4bf0e5514930a928623c126979362dce34c53911b2464cc578550551e44cccd0e309708b15c22c2ba4e24e8e8408a512651d333d41ea9392f24657850893b0a3d4bca76a183d4a88e2142568a8a763029ca6e1a51ca388c5a8a354568514711b41c55547d29)))
(br 148
(k 9 17 0x23e1525281c4a90ad3348128e9991b1322b448cab91f126a2847ccd0a948c499471b42b4810a7a4a2cc791451452a48b0334a948c9f079545492724544c48f848c9f2d22462cc6d06d22c5a44f92520409259899514cd0284ad334929230a2899274b354450cab9374e44c492937145035ad28ea3e2769c85f9250bf4c44c49b28657847d453d43d471937292112c48448af1363d525272669521aa2cc56a2a9f82fc2944da863482253d2465789182cd1d2ae9e92606692654d570bf4ec33d4f24e8989da6e11604926c528d21a63349307113323caf4c422469811266932132918bf16e11652b1229c3346196614623c578d316e0fe23c4988715e5f8b31c41321b4a499a16e618a52b51f3942ae228ab89988a2049393a1814e46d29217e5a4628939a618a276494bf16e998ab91324e15e474699554eca2a72548c09690c0a82266495692aa5484489d95256c645571429c951157057a4a998f515ab883d44d8919324e4a92a29384fca95144944953b23e55c15a9f8921a69390228e4cc28e99a46a499a11306d4c58112312351c85a9204ba66a48b717e126b8aae2920d75246914240a2a18627e186a2a3e11e11e6189b2bc2921accd06b186448bb14e9d85288fa8e2042b52334c0ae21c5685992e668bb24c2668e9131332bcbf394ef)
(k 9 19 0x934cc91927394a889f8388ad226728698a39ca8a84cc7594354c334e31432a67285685688f4549297a3cad217a23e55c5089317a7284cd690f55ec4f9273348a83547288fa8ab494d1a49182f2729511e48a89277849d690492ea2f6928928ab0528811dc4b92728ea983892517524a9d89b25e16e55d1321671826c8128e6aad29f855d130999754fd1f246a289f90b1470e347ca288e53c4f9230e32a64dc6a84ed255d44ed0b16949c5ed1f11f5145d451a46999de0a547cab85ed1f3344d8af27628aa58294bf0bf48c4d88f99a9982489b9691c51d11f0bf55d13038d690e3624a28e2126baa7e14547d270352f4e52a44ec508a984fd1324e4882855311e44c23c79454bd0950930f29f89197a24a16e899235c49f1471274fc4fd132a422c4789b09b44c8a92714724655849849a46a28b88bd1429b9ca0ab28416e9295e4dc1aa2dd331c62ad1d05f926898c0a462a644c918489aa9d95148caf8d717b50ca79532ae4fc48d3b26e4bc4dc91a3a1568a849a265e891a4e77a72085aa610b2f44f8b335442d450ed1aa9da2a2a40f74cc8117d4fc9c824454a664fc2a4cd51d25092aa22a438ccd1ca42ca29474bc9b8628ef2d255c7b9330719252a57507b9022ac459150e34fc4989f9666684fca928e34c499ca12515a3c89319a395510a9902a2a3e1c61461227187797e13326e55c911ae3b85e8ab9c63c89b95733d390ba9522b69c8eb1aea289b9451451f47789f0792cccd1330548bb4cce30599c62845699a0fe334ab077514e548d49)))
(br 72
(k 0 0 0x0)
(br 144
(br 84
(k 9 19 0x1ea2dc5782768d96e27646ca50a534c294af2fc2dc930af11a1a41365d9026a8a1937137136cb8e333c19433c8133426c668d528429c2ec4942497a7a88d97a49c7a8ab23c2acef0bd29c5ac559c657822ca72b650ceb0a197643823d1f2862dc4dcbb29424c9b145137474cf1450bd2367589b15e21a5247b937474bf11b023c7124caf0f612640824a7195e116a193733c38c8d14a0933bc27e698ee23e9b8f52dc34c2d8af2fccd22417a9d89ba4e26c2fc525373ac2f51d0d33d4524498c496e294cd169147052b128faa62e6af84ecd31eaad80cd5cc895a44c4e3534a2866aaa4dc28626c779764dc71829d371c65e87197e30267a72c688f8a68d50e35153111f17a17a98ada2825350d0bd0b699a5551f24e1d68691d5a49b83ac4da6e56c9d87b9375cc5f82ae989552bc4394538d3907185dab69c89ca6647cf508e83695e2b61dceb28a5e88714526c2b4d309319e668668ad2fd496844c47a8928f72763d45b4baa365f824a5793b23e1767ab1a6988d88f9a65b824c9b1311315d4af14a474cf08fa361ea5d8cf51424c4dc4dd1f2dc1ec568cf2bccd5e4610524af33c286478918a1a7e2d95b1560f550c3d55529256c2bd1f34c2947aa6e5d88f9372dc3bc2bcc49c64dc6249b1ea1de38c67843a3e2461c64b92623e5b84d88b4dcad1371ea10e71a726688d8aa96e14a698f70f755c4ecaf0af19aa497e94850d271362b613949d433d45b91f0aca3e11e38d4305b9c60fa5387191f2bc49c8f855a6e24e4f91e7a89b90d2867587a94a5e8b30af33c3ac4393b0468f62942249711f21c4d89995657826d5334c1ec758478d32a67a89b5144a4f72fced)
(k 9 17 0x49c534b6a3e584a588fa76052aa2478e32da4342b56150c1d4528988d211e938bd87317b1351cd890e327cc30599574c44c4ab976b88988f52041c66193b2dc2166188135c544aa9aa15350c409250eb12f3d57106689da6e56866a4ab08b893723eb686689b986aa912bc89785444489fa2a4099a276578bb0b314e5e88f88a8891232623f97a26cd70858ef23e234ed30c0d526d310ed26212e42d1530c7584dceb2f41da5e89b22a6b8bc8bc9c633c8a99a34a921ea0c5a6e7a98113317675ae20790fa12626caf8ef16e30ae216e3aa6228e54c4cd5f4543345da762869383d4bb14a2ac538d71351c6618618cf2bc24ccd099aea07f5d4892f42ea98a2a34a7201c4f51da266759151e41127a9271b4bd10a1de47c2dc448768b74cc4d83b8e342c27c2ac8949c850ed1430779ea26d374cc3bd150779123543a8939768f88aaf250c9894955c3d8bd17547ce30d542c7913716e1128f84dcef16e49ced11f1de8a847a16369861332162dc9b24e1128f88710b24e30c4794a21a5783488713671836856c9b8a71e4578bb4cc27c4490a2a60ea388d547cf533c0a51c69899e2bc9d9ca08b15ebc8579c611f2cd5107795e47c8591215630d1533559013e3c93527e2dd3702b9de26e5baae13e4388692e23e59847d5710e46c9b87b22c3bc22d611334dd2730c2cc26a8f9861020da8f84d93e14e599ea678858518ab916524c315e6b826c6b9272cc1c69f95617d6255111f46c112a18a19de2cc8f8468ef1361165584393e7195e1020e622449c6b27c6183f8812ac1cca504fa1649850d6d0734d4a487f1a4ad33529))
(k 9 18 0x4ccef14f0f622624a44d3b564322acaae5947aa721eacc94908985f8b72951f18a24cb28a794322627e46d1f2bc33cab8bf18a9c85f85bad27a8594ac8f54e4a1292b882841f4b717e3d415e8e8509ea9c849a8ab88cd1843948981f452a3ea28eb19a22626c7592652428a669ea284810c291d47c53d2526e11306d494af26e9c82fd393d4b685f8b351429e9d9130bf1134ec66af2226434930f707f46c8ea3e0fa44c55ceb13638819a5689f97e8fa8a23e27c4995a1667188d98a1f45f99a08726e29cad4ec4d8eb10aa482b4cd1662dcf5204136a784f84d91b1c63d88dada2da204ad10d0ad47c7793955ccd1392ae898669d62724d4f52858116b14f23a4cc22d273bc15716e57a7286847d6932a10ab68214af16d4742dceb26ec0a7e5242bc474499362fce508b11f1fc438c689915a4989d892a9231a49902302a384991210d4cc2daa9a4e19d224409254fd6915728e28e24caf4e415e4483f96623e5f96e668a782f2729530499129fa3e23eaa99a3ac3bd130ef26d455040d249c568eb0fa38c4d9762944cc539273144fc26caf24e514524579352b4cf07d2dc51c25c4da7e514294b72fc15e26e928ad4cc34d4508115710210227c4995a10236b0222c55c7d11f5153f04d8bf23eab85082bd0d0af54d814cc9f9ee1de4fc9a859a8a9399a1c615e214b31760fe23ca289d8f626c4085296e5f81f45d1161fc498791026684791323e2143482dc852bcad39531))))))))))
(br 133
(br 140
(br 107
(br 144
(k 8 15 0xa18a1ad2504a38a1a8a26a262a38a1a8ab0857cb09472de27d2b16f50d3b08d825c4d9626ab2a1aa276be97222a988f2276ab85349a84babe27cb906cafa51c9aac212e27a0d55a5492de14eb0aee27d950a3ac22d2a586aabe989570ad0b516f5342d55f16252c9710e22c4aca70b927d6d65c17b2869aaae0cd98755c6997246c6aa762aea3a4a4f4b794928a504b89432da2d54b0b928243422c7ba9221a968988a1a926a86498b5155f0811aa3b4354c90c90c92f5890893e44ec998aba8a1eea3a6ab0b020b10e62d49a92e15a4086093e13528a409522fa5349a8504c929a4d4972e46aa261435dc544126cc95125a28a0ba45992a586ad170ed27c49a86af8504a289352c1624fa86b7822c969aa2e20d52e5695dc4c5611615154711b0d61a60d6af8af93e2fd7f0a8abe899434ec8f)
(br 150
(k 8 13 0x3bc2fcf90f92645e8779566489f2f45b8c917e4c90a2d42f45a91d1e4514d913517e548c315722e5b8890f713a4ac2756d28a648c236561097a8e2da7b96117144c0eeb089aafea584ac8b13e2f47ca860f722c52ca913aa28958b69f21de6c82f48532486aa2388b88959164342f4f913e1651aa7c8ed29a27c9d14d1923e46a95222e6ca6229a2a4a59450ab17a11ea8a9213a2a47714916e4f82a41149d514f909d0e657c26cd51569596229217a51c630bd22c4f8a594728a4c49ea2e14d1d427cbd1aa27a44ca59927785146a9622fd2b0bf26a12697929434c1)
(k 9 17 0x26a1363b81dca392f63cbd04ba5e2a4630770bd18c4bd4b4341569e88721a27a5bd3522c36452420d4f1352f54b0974ec1ad1f04b8f626c53cab4bcef11b0d50bd514c115608327ca922ea585b8bd0bd2d55110d2924f4c11e4524d9027c8352c558d913c32e292ab93e1b2604b294945c28a8b9574f4a38d60bd36457c4b98634c1cca70811523649306c8d6558949361f2a8a5e1510b5474d90d90bd545251491de5dca79472bea288ba7a1aa1de9e91d55c2fe3584bb469d96221a0c1434979475240c95252516e2923b95216e28a568a096211720ca908f2ac5444b96a5e83050d17a498d1a765fa662c257c4d445d4b27cab91b14b0b127d450a289d9824f91b52445852cc114f25e55d3503ba6a9988b1332968b82c54925e8d95254406b55ca8a9615152d4915147d0d3ac18255c24a5a91b52575092848a565e89596a2564f85c8bd0aba664ac94982868a69653e5511330b909d324589f22ae3b89f26a1220993e44f8c92152b0998f90914aca090a2c23687ca4a4d45a8c12f54504198218a1565c95222c102929350b908b23cab2f43244cc9a97ab8851ca892e2de4f9332ae26d2b364f70ab8f74d44a4b10959b2b884ec7ba56a482c4a726a2925684192226a498568930974d47715626a44c9f16512e5887310a13e48972172618bf16e28a538244b92042c4d515695853d3b28651c7b91e5e8958b915f29e51d2f0770774bd571511e42f4bf1475250d08d92928ea48b712f1625c8ab98224c12e2ac4988f2c46085889792e2e423cab4f424d132f44ac99889a524d453caba5e51cd93bd15)))
(br 117
(k 8 16 0x26630455d4523614e4bc5b94f04e8ee2dc3197e44ca18b70f255c60a9e50c9791f23654a6a23e14555ca7a6a458ab89b0ee44ca78b714e4f85384f88b50c5dc1925dc7707729d5b11650d1f09711f1dc4fa5e2dd2102ed1308726d5711e10e8f8bf0ce064a925f8ab5dc2be498af90a126a78770ab2ae1564587747ca73442ee13363d4f11629e4f84f8ee53827cb917e4b856d4b14b50c8faae060aae538bf14f1dcb74342ac4b4868c50c10ab0ee968bb47d5724225a478ada5e57c55c514b744c31447a964cd17)
(br 92
(br 143
(k 7 12 0x50c3e4868b5a3a5141a2a894910d1d47cab23b4265351627896b5d4ac8b521a2b2b69411314d42d2a68a6ade9d817eb4a769e82869aaae23c5d55929a2ed454841de1dca4a765bcb5821c7714529c5b8a29492fd5b07753c4848b08b51d1b)
(br 108
(k 7 18 0x51d4f1ee484514ef22e10289a2a534a28e31522923b8d122e20c898898f716212e5ba5614f28ea49172264782f5454847d0a29de44c4744ad330811de2dd4525e25e89b1622e44c8f1ac9a8454908fa1135151711734445d3509097a17a9a91d2a5310b717a07528d3515213a8b98a0f70814849f09f4d455c5489097a16e6893522c28e53c5896e2ca55c22c5f25d2b0830691024b85b9622ec3dca584d5454849f45d43)
(br 94
(k 8 15 0x16508126a296988915a44acf713525e5451b0568ab15430cc513e2ac9116e17ea089e94b4c4628a710242834c51d1b2fca9226a284b89a9311dc214a70998ee4782453527c28c7b92f43446c25d2f2ae26253d330ab27aa39de12e3dc4c4850a715125c7b89f1e425c3b92212e3dc28c7734d2b4541466287d12b25ca189f161081514b713529c5849291e06b4f4a58a1a5e3dc50d130f723d5108f11d28a4ec6b2863dd413942ca5f9171314f450c2dcbf4cc2dd3b0974bc3dca38a397e958a4917256314ed050c7d25c2fca192222c286369324f5350ed44cf113d0a3aa28a8ada6a53416b1dd2b1772ae4d49594e16b55ca39c62824d4bf04fa8651c8f5144d49892b5b425c53864853a86af85f8e325611ea1a8e27c13ea18a192eab8688a18f25ba7614345c7b851aae27c5b93544d21)
(k 9 17 0xef13538c899451f44d48b98a2969e877a660619066295f06b25d2b1331454ac908a79412b69788a9aa8684b8a30f62044384746888ea2e5ba862ac50c5151730c2a28e8fa22a4ccd51451ee2564f5431434543e99227a266c297b0e54ac3dc8b1526284093324228a14eac93225653ca29212dc3547b0d52ad0d09929e45c1d450c4bd0d0871574bd2b02592e8b93221a5588b8ab3e5591333542a48b8f918618c438988d2286a08544319ca22c7c8ac9a24f49951c29e728a91a21174cc34a3a08aac94128a9586d25225645894850d594ccd108b9ca9e9321a64c4869431a27c96e2663444acf722a2260914ad59394c95948508a8f7504b494507ba2a28a998a2862aea5a9021de5882c423cd521a5355948410e4c9ca1da2c4f10ef0ab95f4ad2f2364cc958d31152fc6b0bf53d8b04954b29eac86a9024784952108f3948a9922ca455350b104c9227284095246c8a8f131418a4c8d54347714d08112135455cc35ac24240afa0bb91ea792114355c55c9792e24a8b99229e3246aa8e08aa5612e9486290e258ab0720ab4cc8a8992042ca788813e46a840840a2a908458e51ee22a488d13255909928a8e90aa4844d4b1de28e53c2426a8324aca421de8d8d23155f1352b6242959a65383bc9590e23cbf14728623c9583e9de314a789f16c4842865f9211de23d4713e2b638c484ef25e2b6a794329c47062a2614e7195b02d93ea185183994e958ef55c22c4f88a9214ac3954f1313bcb70ef0359de4789f25656c0d5454a6a4210a7c8ada6a988b78479161214ac8aa8e116ab89f50c971872ee3249a8b711317f55c1de44c7d53d9d15b1c64acc50454c94c4454908e528a40abe1923bc8f1dd3b))))
(br 97
(k 9 18 0x1022424ccbf04b45ad2161c56d1b17758c7711630ea18c39454ad1f06313b44c2152b12b3642fc20458a8656c22d132f456c958a31dc14322c61d2b4848da3e14520c9f25c4842c44ec61d2d47d7716e7789589688f8974843bce521a2f57713e2262be958e323e2c677b0e0d55643545e9022422428d9622969a8454d51c6434c91dd2f06912d2ac428832b622c4ac484b112a7182d4718fa0e52d458841a56a192e12e05f25d2b26c14322c8705ed3b21ca6a562762969693e25622cbd44c62c4ecac82c47d5149d945204ac9353c46aa565e44ad5b07894628a5898a13527c27c991062544b89b38c7706b0fa132718d53bc2d44ad2d0e50974854547c38c7c85c54b3bc504ac8e30fa90862a6a1ca27c1c6564a293e9a8f950c5151f047c9756425d3b23a116a2a565baae0429322444a8792fc3946089538c2be38c4ec435632fda30875fc6314332e5fc8691623627a5644594513c116c7a428f8968435312c2c3957276055a6657c4baaeac88f83052d56425d3b67c2a298a5e9583189702695645862cb68b226260a561e24848f1152964cd7f041a2a58c4794b2ae1212fd4556d7b1571595148a9330c10b698264844aee28a5a86a9329684b5592420ceaf8bf5242fc47a7614b23c5184c8671fc4197a77a8e17a17a30ea185e89ab02a5a8a296a491f14b3642564f48fa8aab8a595758c2ca418ac91e4ac3b8ef0772fc204a38a197e4d44192b2f450c2fd63524514d94cc4c42968997a26aab94923e2ae60420c2c513364478bba3e192a4a8a908948bba9a57ca493d15f4bc5649794558c2927797f4cc14947cb083ca564f5592b6136bb8acada1495651d12927aa28c5a2613a26458961315570c51de18a89889b3a11e86a9616927aa284c8f118223c58ab258d474b517)
(br 137
(k 8 15 0x11553c4d52d1ca17e778a5a4262cbd16a3041ccc908722c3054307704fa963e85b10650c930c926c27ca598a2be21cbb55c514a592b11d04fa9620d210c51454b44183bb165352b0a5af262c1f4833bd572dc514a18688d908f0ee5ea9e1064ac4faae25617aa797e0a293ea1872aaeaf80fa969310bd4d49f17e2dd4b3dc2869a84faca4ac48495aae0bd16e13ea185b992ab88f4ec4940ee9d88f4847789da56af83bcaba2a4d52f25c0f620d2d0832f428a2c52d0a2a5a4844d54b2f44b4c127c4842d45688b0bea59262ca2965f92e14d4b49b1452ec15f4b41f54507d52c4a54327c286af8330b620c4b936ab84ad451e24d49893d0a2aaea196908302647351441a56968a29574841161dc7d13d3154b2dd17)
(br 72
(k 8 16 0x21a998ab1e21e2a197e2a2958a494314eab8869de38c8f82f56911b17a7881f27bacaa886489597a4d42f5470b13bd1513552c1e24b9471ee38c8b9b22a28fa62192474544f922e156958959473644f477aae5249b095877a6626678a3a47c4ad15292ac852cf12c22e24d51b23a1de999574ec2a28e93b10d0988935946c9ee52420c55aae0930ab55d1d29c435470988a69da660a4925116538f10ee24a5fa3a23c7793b52c3e42f50d2928d84d423c3397a3649da628aa9e27a17a7c94d0a397aa085ea6a17e4089e85f97a33cc91171ee6c8c792b22e3e4b11432de57c718ef0d917aa7a3a256a482ac67a5650c7793555c1ee50d3107caca5f88e94e2622fcef2ec4c43953d47c47cab8bb4ed45)
(k 9 16 0x1452365448a8688d53c42fca29f20f6608999711a222a959920d51a338cad8b190d3bc45a8e1de1de99877ab622c4f8771473dc242ad94d46d5f09f1ee5dc5b886a8ea18558d389095951ca294e1dc564b71ee958595472c21deaf8a38732c6ad9591334f45154d45d2d0bb242152958ed14725e648589a26c89d9571433444ad170d94d42ae358a2a3e314e50c517550c3b862a2e2fc7192b55cd1534a28aba9212aa189597e8f8a1ac614e9d8b19de968678c529e1dc539ee18a51499aae0c12c2629ee10a869314ac718ab89585d481435331b25254f133262434ef1491452669683dcc52664f55745c59425ac3abe2ee9985d4b11335649eaae1574cc4cc932928ba864d8539431c6a58b09590d1159081584e513b51434439481264514b14cc514ac8e50e555c29e99a9647cc114b3645145dcd11333046caa22a22765f93515150ca695712a23e4cd590951172fd450a72ae45cb10bf1c650c8ba96788a58b10ab9e2584a2a5638c5f8a29de12b55c2567796eb78ab85f9debb855d4912b534a285f89550d1f12b28a2b247c3b88f906ab89b1de2665f8e32968ba5a0bd29e5f8a28a683b96f5142fd510d953d6b0bd1b299a560a705146b2f4b70b72ac6786098a1366ca56ab85fcbf52cf71f51d)))))))
(br 124
(br 152
(br 102
(k 8 13 0x2422aa4cd2909746c11724d3304997e8d826c934fca292759413a5049d2b42dd450a34342b43ca5246c324ab59419eb285596e50cb921411b5d54127e8f8428a5126328329620e24e8959222562dc8512aa28958a0aca254ad12928a46d550ad12727c518958ad2ac50cc31412dd353642366c8529332dc5f89f0d72b647c5f9561622a4544b69592aa214a513e90857d8b0ab47ca39461562665d4594a52dc5fa1a1ae13d294c30a512a5b84f95209335c26d2b2c42a4bf5152d)
(br 82
(k 9 15 0x43414357d3b4842fd6511b47c2422c2aa8aa1ee42b020b097aaa91f2760ef4854b2cac684853d2364944853b11b47cb2aea2fa32430c7b9222fc4a85d8e312652d3d24435c53a5e1265f97a485450afa8a47c9d12f0614845d53b08347ca9042a8a26aa5813653d455f57512114f296b095309b2964cd632ca3325d559494176a786187328a2ed612a25646856d0a359456abe29e18635c8f0f74a48f8338f746c4a52b11b38d5536417e408af9625943248515208e27c47c7712b15638d270832dca304d0c916e4289215238c5144288228a418b617608220c8507b8bf2055f0852842fcba95f2c42ee3991b1e43dca912b5644fa4232a51877176b68caaf227c1e555177494325650f72a6ce871ab212b51445ce35d4d91171ae5944fca3aea2a6bb9630bfa7a236aa89eaf22caa1abe565334b456c5f85e8bf674af94b0bf6041068f84194e23ead85c8c314e958364a126c2f4518c338c27e5457b17a23e46ca58fe0c2909452fd5505d9ee50c7183f9451225f91f2b228d651651862fc2449797a52d0d09d8b61dc2fc910bb24c3dc979420ea9085d8c3364a2a6a0830ee5e8e30a334428cad12130c50cbb0a30e21a4a28409762a4bf4b4f1)
(br 107
(k 8 14 0x49c5ca7a12aa592f1622fc49a8a2a224c514853dc54c79049a8a4e85e9521290a949d4b1752aa256a29624bc4acf736430c548a296204d8f29e8959ee21aa599228a2665153d21a5b8aa84ea8a5f8a28ab3652d09dac24d4152b0a9a0b96049a93d11ead8ba9355b41626c8a397a4ec8faa62e2514a59510b8aa6ad8649aa96847d531773260a93557556c544545475ec5854b0a3afe99aaa0ad604605471b227a364a29921451362acc91aa96864a762aa5148157d21)
(k 9 18 0x3245f93d0ad1422fcf10af93aa886aa421e22fc588c95242fc13a5f95612b28422cb115a274b713e1ee1629385b9214fccf1aa16e24e518a91621462d8ab17e10a4f5450a72be909922423bc519452660b74fcaf947266a1976968908b70ac99e51c498a292e2dcb113e192548c392725e24eaf8a2a8e5d85b8b12acd90851455245098123e0a4a8a29c4faca2852753c3dd4323e5d84995a12728a255751514f4bd0678bd514b10b12a424c53c3b89b32428cad1a227c1925499e17a5141dc53427d2553c5692b33cb1092ab2136a29761769a9b217a2caaf88daa228aa597e17626c498958e327c558a709e97656824d4523e1aa8d97e047c831c65e8ba564408a726a679e2488354912a22ca0b73dca592f5145195915213d2dc559e24286a83a9e21e24285197e16e29c4fa8a28a5882fd652a4bd11b2aa4d4a105452b3c53b0bd0bd1b43a85086910227d8f0bd2a42a45087567417ad387195b5ec7b95921452c5649eabe9da421653c44d4a0aea08b27e9091b55410a78aa28f97217515f2c452cbf24417a48a7a2362142922f49149c8faa22363c8a291f2741b410a5193a12b28c9e9422ee51d3304093aa284e88b09d5145188f2c4274794b44f449c49d3d0a356425c51a8e959430e352c2b4968bd13a5f9e20e3136ba851d2d25451ca314309d4ac5591f12d38d5914714756d4b36456c3024ed4315f30e9592e27e7782552d2dc93856d5513f5dd1f096ab61c66c85097a47d170bf17a0e32c250b4e26d47484c3))))
(br 134
(k 8 15 0xa78c9040a5a106959252fc5445f8a8a5a5e9570f10f14ac950c497a4b52f03591f14e978b49490993c4a285497a5f8ac8ab8854acbd5148d94914528292895a5e4a4f70f128cb903dca2aca428931421023c52d26c2442d44ad4556438d1b0ef1c62b650d4552c2564fc48ab28f8788bd28a16a5152d15108f4b51f2fc28e9693328cc304fd590ab5152b2364d44d5570b70b755c53c854a42aa2aaa88a7ad25d53f06d2ae2d52947c294559570792dc27cb504c8b554422559077aa247d7909964442902145089544b71c41463b8bf11716e316ac95f28e958c296d3bc0e2aca3e2daa1a8216e68a5a668a08a592f29e9995105e92d2542952f5144a4ab82dc714b45c99a0a91843c97e02952b2f54519a4a42ac515410855452d3dcd7)
(br 146
(k 9 19 0x17e11ead92b14b5e52d0bf2f44b4afa86908910479b2b082fd431b25884b490a5617e15f5144855329d4312b12d50cef16947c12d51d7538c1cc7b9690bf07b29d2d56d3b0b72864aca39774cc38caa933136276a198b15b2848fac62d217aa2a9e52821c5149117a3644d91e5e414a6c8b09531aa1a22424b4a52ad2b159122294a728412235854cab1af52c5389d92d28e518870ab26c8f38c10ea09631472942c4ac8549222b253c835a51f49c10a3456514128627d3b12747c0bd505273023dc29eb4a365484ed7527447c1165882248b47d590a18f723c4f8ad94e2a656cb0a56236718b4a3e9da42296276276b0a6611e57d270c917a554c0a422924ccc0ab2728394770a70f72fc57d431474ad3b1412424285388f14a14aa1890a7a5545897aa297228e08351cada5a50c50d630b1a5a50d1f14746c25aac8aca8ea586c823cbf13a23e55a5a46d770b794309757d592ee998958ad88bade50cafa5a25aa3857d2117e2865897a14b25650d17525450e31212ee1dcbf0b8aee484ef23e9d84e8ad14a2c48f96302d48f2f6a59632c2bc8a11364acafa4e6182fcb114e1222c4bd05c8bd2445d4c95244e852c79097ad29388711f2c45f8f72a41922c22852f4cc9385e96224e618419272dcd904e8a93245b9810c92845144796209d2c4a54b41b2b0851d614ec2c22de584c94ed5f04093ead95509dad2584a504babe34c9399f31626d5314732a2dc25a478a19165285290216e3983995614322cb91612aa7baee06c9022e4a517e14a64857cd92a4364b10a94b422c548852f545484d7)
(br 144
(k 9 18 0x528bf51417a21c4fa8a7189b025cb5364508ef09f4b45f8bd30c5145f99a2ae2aa514d91854b4d706b8cd24c294668d736438c21ccd4b45eada16f14557c5f9de9d83bd5715713305b916a992950d575dc4b54b0adaa63551717951c54c2ad572be5ec8bb1605ea8e25262d5722ebb95f63cd702e54329c2dc2dd4325c62cab1621c6172295431172ae6b97a1562f49315752c28664855cef2b64481cca53342bea19621922ac214a50732c4d74b5450d50459ae1dc8baae938a38bc9473bc05294e64abe2fca397f50c3dca39571a6ad8a994218628e4b9c614e25c5fc6b2b629455d4335d3b4f4334564938d90cd4b58b0cd2864fc2ac968be98750d570a18d65e861d43365450d91720d9564c318b0d555c12e1dd5730c1066186196e6c8871360812144fcd93345aca38b5aae968a38538970ee27d572e54555412eaf97f04b94e57d8717e9d830c5ca9a604534ac8a54ec5656d19d0d54ed2d09f94730c2e4b71eeaa9421562aa286abada24ea685e8ba94a3642f45d5575542f45557d1b24a58f51417aa28b0a8e535810ab16f514a3a5a02393e51c4b9162fc51cd314520431e9eabe9d9ae958aa8d51514d454c28c9a8bf12e106a6ada4f417e20c87554cd14d12d5649eb160875541065687717e25ac599a5284fd5516d30a554cd27a16d27a669552957704fc5aab2504a69434b415a5aa6a2d627e5a96f0ad15b46ccd5549e9862ea26a29d6d0a52d229cbf1694f53b1791571aa9e96d2b22d65a45ca9a938b494d16d2ea9a8544a9ada106295291aaaa8aa8d51e42ac4d5290733552d35d1f)
(br 148
(k 8 15 0x17e2ae45cc30a54ec52cb913f16927e28c938688b155d2d0529862e426ccd3942dc55cc30c34ecf10b104c962618851ae0c31c49d19a2945ca8a9e86b8be86caaaa793b1e2276555432aa5249e8c30a54bc850cd364364d7514508668aa85389b1567ba9e35c508c314628a58a6627a28a6693b4fd2b0cd0a919a3654513f4ec52ca29490d928aaa853a76998528a193d35c15ab69453344f53b4b4ef1551b2334334e50b2a82ab8aaaa20418b53354d14a2fc9a866a7a9f84b92727a7889f8b58b730c26a61ada17e52821d6d29a2aea8893a822c42245f9a2668978bf16222cd74b51f)
(k 9 17 0x28aad8a98d52e2514354a12a26b8559591495149d8cd14935cef011e2857f052aae51d8b49c49d454f49d9c650c1863c55904ea822d6418cd55ca389b2be2beaaab2c594316f28655c5aca195730c61d3f0b59323345489f0d526c53aaa2a62d23dd5528e59429d59295450c3aaa51c438b48518b634c5f8a1abe5282aea1a8a28ccd4ec15666a4e14a2da5a5271270a9a4e5a8b70d513a1aab783c8b538c294f130d592841a62fc9d0a092a3dc9e8bf51430c5f9aa0c960457c4394a558294f728428a3984a93a2acb135d2b0bb03455321c21d2b1534fcab0a527ec38529060a522c286718b64f4274bf05087196aac91b17e4186a9462b2478254448b55642d48108749c529566185642b54d27a2fca095620c2645f88b1412a241aa616a16aa0a366684e8529812ac55c9e9aa2fcd747c2aa1aea88f101dccd53c554d74cc50caba8a05592ab4a4e1ae0b55646ca4e50a560be94235d2712b33449c619e29e8958a12862566ca5e0c3052942ac8cd28a0a9504a89ae1160c3564a149d2b4b416e16a5a4544c3564b1a7e30e2b25d53f14e9d82debaa825a4cd1591594fc668c355c6b87285c85a986718a08ab54c565871aa16a28c2aca50ab2e4f149c21c21d5916e51c5b4d708305b9531762d55921c6b8a88f1295270a89061064e8b19271415b4ab3352d47c0bf61c156b699a13b2fcc316d2ea93860d6958d1f46d35))))))
(br 120
(br 137
(br 95
(k 7 13 0x2f45049493d4bc4851f090a7e07725c3447b4ec21c8512124c43468aca0874844b4d121a8f84fc991525eb0e1a22f658d1f2045c8a518625c2149b17a4ec49a7e13f2424daa65b85c8408a91a29d8bc9654749492b14504d9769085d89b57c294a34b428290852a5a4acbd3dc1651aa9889897aa28565455544fc98a8216947c5a94547447d292960ed2b224d3f484514294890a58f62dc4189b2a41d4bb14b274304994b517)
(br 91
(k 8 14 0x90a8616225422c9926225a1a2909369f89b56c22d3f12d55451543061aaa9083b88b14298a2e1c626268a7653c1dc3b88e0ee439160b929e3b94627e53ce311717c13b1b25c9162984f92114608e45850a1a6181dceb0be49a9666c0b92a53f21a23e8b89f95730c47c5083591f2e4bd25c30c1ac8b1570a94fc45cbd04a97a4588faa64b94f05297a1869f94f2ae3b86625a052a969693e47c5ec8b29e022cb92f55349c5043651d1752e25e9455948f8bd0bd3653117b454a68988d14f413e8aa4e14a2b28e86ca822f4b08504d117aa99710bd5348fa420e628a6092114522c548cd9b296a7e12111d55d43129286a2890a3e2aa282484ac97147ca688f955474b0a7e14554c5048f8bd1653653f2d6242515434c42a698a4e252252458c11212244c82948555c1aca90a93652d45c83)
(k 9 16 0x1592622c43952917a0d64c49494f52c4c55f1290f74c4359066283154b2c4a90a91064c43b92e2b42625082444ba62434bd23a484b90c512b17a86872a522e49096a0ea22c26c174832144b82b44da5a3dc4b8b629a434949152625083952d24c4349897a172296bf94f4ecc10a116a1422d5590992e4284a510216a498bd3442a29589382825eaae2ae5c8ee23d5f12d0ae07e15cbd0c521c14aab8ee4181b296896a4e5e8d512d24e6889398aa582394b4b4a08d10bd484988d50a52e47707715c4eca094b10643b0e2a65bca78b514f14f4ecb1b360bd50498b0e2a64ec17a3b8b518a4c45c88eaf9ee13108f2de9d85453b55c4552f23e5e92e51850c5685155f0a52fa24cac8af9b29f8ee0cc564528c3aa650c4709f88e16c9b45c58457d3127a0ee2f423a421520cc23a5a27e4c49689fa865bca78b622e949ee02e8ee0ee21ca511c1fc3b8a617c2daae5d82f4ed1312942f52d06d56449c8e8b4a624b48105acbd49c0fa5e92e24e4f85e8a52b2ab84b8b4a6255c5651515f4b4949029584fc9f0d92f571045845a76ba8baa4e0b53b43649d90e2949381f4970971aa3baae12727d594fc1164389f4b5210a5a4e1021dc9e9294f4958832424a42e485102ac88e94a50d5702948504c8ee51aae49d2d12f03e8ee4f49494355c0b61dd574ec5e92e7285e8b795f5950d05c89925a4a455c96962ac82f531296474908909b2242ab84e8d91165852d0429ca9494a0ad1dc50cab9422f4514d91592e2252aa894ada57d2d1294c48145cc3)))
(br 143
(k 9 17 0x22c5b0ac9a2558609061523442ac5a94e31467855946152418304ab4fc3442a4832dd290a70bf2a42fcb50951162f45496224e5185b8d11522b42dc255592ac588d504594e12a24c8312e1593449f956608bb0b116a2a45d92d0bb13f2868b8aca564d5452a25f90e8e84aa620a34d4a38554ac9212da948939214d53b0645355649fa5a2ca5b454493aaaa790d0a93b46c85aab2909512ca2a29a969051d6526ab48b2af225eac8b295925490a1a0a917e8b8408409a64ad210a915715a90a7e10e2ec8b090b529a8678aba4272a52a284a8ac97e48417ea29550b725a4855904eb229a95217e1174bd4514694842820cbd5d4569b29881dd590ad2c42c4e30e326a518ac8a320c04bad241a7e4ac29d3528625218b25d695140eea2854ad228d630a917628d2d2fd1d2942825e85ed594842f428d8911a24217a51aea21c608994d422ced05297e3b4235210ad2c4295591214d5450b48ed242988e52864d53d072aa226a1622fc4b8e55455313555c8b8608ab28a5652b03454128c5643b8830a31ac565754d41a2aca7a1ca58a4e1ca0b12dc6b10e0971ac58ab22d212e5e8b48892a45a97e9fa3a0ee1ac21410aa297a1064c8ab05dd3f20cb72fc26aac9462b290a1a5c85e42fc5dab29f93b1592d29a85dd3f4f453d4116908b5645a4a749c27e5647555c2ea9f8594e30e351424c752765f8a31634bc524a9a3618a26a51a4e17a1594d5691a25053d4c44bc515352925045c9570a08a52fd3f4349105598210ea8810668cab17c2ac9391e1ad3f0c129c51ca31750ab1211521d48706b4ec47a7e09561cbb8ce2ea5397e04a890906538968a8ab65f89e15625a5f8ad94e33b1e25c51c51cab18714f20ca70ab21c29c6b08350c27a5392e45861c63c2fda756ca72ee49c9785dcbf4ec2e5570bf2ec20c49a7e3b8ad8909061ac3b89745ceb)
(br 149
(br 97
(k 8 15 0x4a44f49a92113f087242ab91728e50ab227e509020d22425093e1474848b08b0b925d31058ab23b8b793345d49149041a924bc5f92e2e48b97a0ee242242769554c4ab8409554a40994fd59454565353642beac88727e61c565474b426457cd922e2be9682d29f94d25a909611465640eeacaa22869eaae8e88b87190e63c55d2f27e22c31ea381a4e555c5f09710ec381cc312a695962c5557b55c2ae4ba5e3b84fc63d472f48b9492fd4504b4bf51c2f41f4e513e4b88711617e0a125d5710e28c4fc8b1dd3b0b10a09468e8b4a7a4d43948e85193eac8ba8bfa7a13eac8bfad69681dd5927a9886c84fd7b5249d9470e555c3656b48527)
(k 9 18 0x12d18a25a5492110d1525e9690cf18a6c86ca5229e1023dc812a427cc115a2fc2d26095629e5ea920bd2fc4db0227e0f73049b28412117e5497a5282fd1730e3dc5653f15951d2d09f0bd07312e4f94a26c53cab19e6ca6215518aac8524b5484484d90a4a2a365452820b15253d0c116a9a8548c1156988b4851a622929e92114e5e85689b0a2982538bd2be2941364588714929cb10871622f4ab051c87314558bd191294a34b5270518bf2442f410e9689f252718d30a3a5a4a4bf0771cc4594a9d807d3dc9e90a608609620f726cbf0ee0fa0518d657c4a9322fca7b12121294264588e649d692f422c1f45283e9ee5e89895626c484d13642d456455c5390a25a349821dc5f85fb0243827c608cf1aca782a4bd15a3b8a795f18728cbf4ed1d09707312122c20d2729c4749a8ee29e244bf0398a3a9e1415a5312f42fd3514d14f4d47713d26a14a90ab2c082941a5591da4d58107347493b560a389653c12e86931294bd2b24282f51526a22a0ee9aab225e3dcaca8a4f428c588f72b209b564774745645a51d16224e14a3997a90aae16224253cbd2824f446825cbd45449d355240ee5288e92e0e61d4348ed1622343b93612128a528ed12753c9f0ed07325c2f956098aa25188b4d4d905f92e1cc4d45293e0d6458b4876a2a28427c7ba62484a34ecb9))
(br 134
(k 8 16 0x12d56410a5d4bd20c4e9721632f49115924c2a52d09152424429240a2e1dcc34c42662a69694e4fc3b83593f2625b9d622e2a29f8a8933594af8ac8bd54c4fd4b4744c4ab87ba360a54c4498a1292978265590c15052d11b1314844d5590bd14a968a3a8a538a28eb26a09f29c9fa62418af9571314bc2e4518aba42186979363b83445ea624fc8f56c10229698a665044c54715311d5d42e48e8bd3dc3dd412968d82f410a5f96e23a7ba6255d3f0bd22a2a25245b97e2853507703ba3655c9b4bd4f09b2b21da52416eb097a51c20ca9aae908aca2e24296824d3117a4d44849894a4cc969ee1171ee53c832ae24c53a9614e29425cc34bc4bc1d420cb72f41865b85b97a8b85951d24c45d4905ba7e54d2d2fd4311725e0528bf1a5692b217e2364887d2a53112f26c0bd4c4bf1454b42d451cbd4841fc4d8b193e1dd2f30c4c54f0a78992f42f53f474e3)
(k 9 16 0x14f22c12e5652125e12125d2923a9f8438bf14a23a4d8588aca4212e8e84ba6a4bc2f4bf30d1714323a11d3ac458758c32522e5432b69087589127e0c53ac5f8e312125a61a924742d29f93227e5049085fa6a0975551d115242a19725e8a2896894ab2274c315652d2704ca7e4d93b38c38c910bd09b4a54f0512b20b7454e326a5c8bc89347430c8e89311d172b28b497a28e9693b50ce50ac8bd2ae8e9472764bc564eb23623a93850d1d4d455c2852729223a3ad3b4a41aa759274b4d14f427c4bd212a62424a46a85b92e9f85c8c50a4a5e6189096e8b86787709ea7e6895312a27d4f12f28e0f74855325210a284524bd152a7852c2f57527a1427ba9e09156c52a5e29e49d7f4d4a70548455492f46893d0d11727ba9e17a4fc61a421868b91e0f712e4d830c7b9362dd2105b08e11e618b745c2dc2dd170b727e4f59113d5942554f0b751c254628c12922a4484b93dc830909161169a87b8398f74855329d430a50eb1364a825d3513b54c6453f14951cbd0b934418a5e9524a42f4b197708130c4d8aca5a055986c9a928b8688454b727e5e85ca6a2a2a48ad8b74ed4f15912d0bd484a493529c4753f0d1042a7e454bd26a484b7094a7e4844d44d951524f7052a4222a5e92d152a38558c315b0b91d4bd1362921d49309d12a26c4996e2425252d45d7f02a4b745c1654fcb929253cbd25a2ca52496aa64ed432fc14949cbd28e17a9789f0515492f49495215625a4754b05e9729e84e8911265f89f4fc0a549ca325e4fc4b83ea8e1525fa6a26a47429cbd0ed23abb92f05c97a9389b48458c61830cbd17290890ab20ab4bc6b0a90528911a4bd1724b430d492fc4bcb195327d1738d31)))))
(br 134
(br 104
(k 9 14 0x2dd3f1174cc7583349351c4cd570930e555d8117a172302156b499a4744fceb47c0bf274cd23e44c66902ac85649916a448a90429822745a8a926c5e8c94b44b426a75ad223a669890790f74942d4baa3ece9251d624a52a5a35447d1d5644fc9fa564751311d49499851ca51aa2f52d14712d50c4954127e29e999d64484d44d4b296e66856d2d0cd47d5905b99a5289689698275855c9992647c5ea3a4c89592526a1ee51c4c97a0b74fc2dd411568f972a8847cb91892f45045e9892b22ae6a8a095732513025eab972ac8aca2615f44d8929451ccd06b1892f43ba3a9085f8ab90a1322dcb90b52ca8989fa3a28445ceb08b1694fc3ad5747c2d247c75a7e1261269f844cf72dc52aae14290b1205c96e14a6690a31aa58ab9422da554ac8a0a3e908aa17e2dc6484c89b27eac8eb0cd0a544c554b43045082848995961c2d8ab5444fc75ad219a19a4d89a9d644c9316d16e16a168552ee19a2fceb089a6a3ac7d0a715b2dca51352a2aca5a27e25a5b8a747c814a41225e8cd0c90c9605210a924c2f48508989d5a47b87b9820ea294cd1133ac14a669512d25d464a66b28528bc9aa14a355652e25045a4bd4b531)
(br 100
(br 144
(k 8 16 0x50947284518b723e1dc5d1424b986051a5a619492ae4a8a715217730c538c15b42867285b8970ee669360a39575644a497334a50d523e5249494124a5c812e524c31261264d9122f45482be30ac2529151752e476a8a1da24a508508791822a452a5a27e5251517a988ad85554155c30a584b723e2fd43089252a5815d575bc131604a08c125d5f15f0a355cf70509da2ea5b850a2a12e2b6a095f55d3f44c2ae998b4845926a38a59291522aaa3a5a25aa08a3a3e0892f45c8549771dc5849351435429cbd0a92545c82e912252454c1524d7)
(k 9 19 0x22645c4fc8b91b0cd4bc4bd1324c1768b8771592dc564398aca5656c732dc608a9286668669456042ac50c8b986b685591714330c3bac614610626455c9d1465b84d952898558c10772a4d74b40a344c4885ca9e35d151134b44b4a9091304bd0bf12d5644fd4f11b25a182555450ee668ad8bd8b71895a53f05ca7e28d5744c182969570aa96e2ad4535d1f14f125454565411330a34b428d1518261822e55ae2156b088b9823dd4505f9814cc29699a8a3dc4d492a2a152979411414b426c5392d22a2fcc135d4911b1694fc1364aa2a3022ca1523353f5a42a64ad692be255152846545a51351459457c5a4a12a65051528a3b8928a909793605f94e8d922b485a54512a52cc1053aea28c7b83b97e57d1552427e52c898b914646d75089aca07d594a951425e6b91309128c35cbf0971465ca2a5e81ae2947916c18a548bb069274bf11716e8984545097551c9f99a2265d444cc103e97e2ac49877274a584589d3354513f2c21dc584cd1613dc50435c5a49b1ac618a52fc15620ccd1ee0a91acbf4ac35d4b4cc284618b715613a6b8a914b29c6d1471c605951cbf0ee29ca34b5310abad22ae2ae3bd33060a662c2c09426684d9133944c46042646d285150e55242a616ea1851a968997711719ab1866ab215622c538c087d2a4d704daa652c669421de52850d7725e28cc34b44b44bc4b4cd12eb4896aae19a2fc7187ba9e2664d95724d3f0d71521e44e8c099a26a608e547d29))
(br 144
(k 9 16 0x5d844cb70bb354a0a5a1ae4b44a49294a5f8334a50a5514252aa94d1f42b65b8ab12b54c5f9ae0bf4fceb47c474bb85f88eaee44ca50ed0ed504aa876a922aa2825849729224c6117728a4489693123a5056935c1ae50d471472fc1dc8b1134fc5051f3acbd00aea3ab24a41dc9709f894a3eac96e6183b97a25a0d2618892525285a91f2962ec2dcc30a92f430d5f44c08929cbd08925c3b8b708f23e619d616a16a9499a508528448a508312b22c4b4ab25213e5a9ae3546782dc89252668bb0a31764d952ab89f83b9aa25694895a9a23a1021dc52ab213656c8992b35435c8e852ab22b26a8d22b242a563bcad95522635c4acd54a557067936204468468eea0850c33c8111a12e0d2539473549b0d53bc1366a88d1de4747708935c29c564811ae1466189491d2ac4697ea4810aa097e0bb90a5fa3a51412e5f8a6912504d70d72625055b09f96e8984756928a102ab835ca8aaea689fa829597a1452b24489f97e3543552b04ad43292aaa522b229a2de5652522428eaca561455bcb69592d65fa828f97219d152c484c4d512ab489584ba262562acb91c629d512d244ca094526c23a9499a04496e26d1314e38c9312b28a504d7057ca0a261128eb125a4bd55c14327c5b92b44c618eb262509aa4747b95717256c3545c91d11d38d770b929a2f48e94162c4745fada17e28e539d626225cc307b95727e76a8a0a73548e8a997a22ab086aa522fcd75242dc44d411412e4204a299a2827584b8a935c53a3e0d70d529c5e5471a4394b7044d292dca38a7151354810b6862553514892925a4bd4b4c1)
(k 9 16 0x7b8eb0eb4fc5944c8c0a3e584cd0eb0aa902669421322826b8b085aa8219a4d48117e17e2dca544c204668a15652d0508cd4fc99a620a5066aae14f09b33489aae2fc55d4b604811511c4156ab8c085fa9e44cb708996e7b84556b525412142dc4f8f753c8b93f0d53bd150812d416ea795208126ccd15122a2d2c093f2669594222a5a44a4cd29a0a92942951d1422a276851854ad2544d5085085454a28d2b28528528979aab28ef1ae14289853c5b8a50a556d6526c14a508295653dc999454ac7714f0769ee5651514126a1a4a90ed5154905648103baca6a8b70a9294850a290a3497e06b2fc29c0ee51aea0b725c489412fc2dd134544bc51cc5133634a90b290a17ea7a8a12e0794bc5fad22d29fa565ea6217e13266a3e5c85d4a92e2126768458214549aa475691a45a46a89515250854a5a1aa0ed4bc690ab0d524cbf06912a12a5fa3aa48314254a89aa634ba9450f73b48a92d5248112f1652548997a2864ac8991d15719a9793112f28653c224549ae2627189897e44c930990bb4bcab8812e41caa592f0e56347b898a2aa485acab93229224c9884ca6a8b82acbf1ae1869785599aa38448a90898d2226668a285fa26759322d29896e96825c5f8eb1869f830c994b430c950a913f0975a49685a513514b714530c4fc4b95666896a5e8f844c8a9322ca548f725e52425a898899ee4bc892f5411530974fc4fd4b0cd53c2d252cb71265f8bea5e0b9504a794b1ae7b87b895a3a18d504cd11544c5084289996e4bc89ad21410815a54f1c656cb0a962d29a8a59430cd1ae3dc8986bad252d6105b99a1caa58f70b744c55a9e27e71926ab84fd4b06ba96504f71ca4bd490ab8a796e66a3e1d610258ccd066aae0b755d432964bc4d51744cb68a717717752cb68a095b2968992f35d2d4a4c1))))
(br 118
(br 144
(br 108
(k 7 14 0xc389b09f1ae28c4d90622647c4d83e91f4ac972be54c9b17a6b92b2a647c970ef23e468584a518212e22c4997a2ec650d71de4ac9f152a281824f8b51462847315c12e224bd08d28a4acc31532d4608af97640835cad0a32f435c9f13613613e449862d444c45d432ec8f09b0548ef2dc51c9b35c30d1f46c5dcad84da8a08b35d5f24e56417aada622ae282c28ad1271d69f95314a8f851cc324e4fc528d74ac12d29657c6135c5d8c13bcab)
(br 100
(k 8 14 0x9714611228c4aab22dcc326a5b8bb0a316e6185093616e3981f4bf09b2dc8faa614626cab9aa22e1f4af91e8982da8f986186a182148926d4505faf60735ecb70a311647c4a8b730c5254709329c30c4ad4717e1f48b8398c32dc53b4e14657cf74c40fe2be4798629c23c9b49c15947c5f2b61564b8b713110247c54c972fc49c8b91e11244c9b2867584785397a17a5683c92a2843bd1b0632567b84b81e44797a538c09562844d91628a2548a8792240f2a48a709597a24d8108f2848f8fe11b25c23c4495611e5f85596e12a508448a126c850958ab1362e8f72a4d7)
(k 9 17 0x8506d34c1ae1b471ad214a3c97a0bd224b50929152f408135cbd11e38c69524ac8ac9aa1432948989b2ec564494408d522aa4827d5925a2b2458812364284f5351690dac4845ada12a22d4d2f20daa49591a45243488923627cb504288b12e7189f1021de38c959aa08322d1b1e4c30d313650c898b709588fa365b89b35c35c5b95a23e226226928fa28a08f584a28ab10292840a566b84792b29447c6bad208f15a6b92b1c6a497a13611ea19761612049a8b08a393b2a6479594944b469a8a11d4b4ab1c65f9520da131136a989ea36284494e309d97e6a89f5a4bc8a288d1420552046909b14217e2487d0ca3688e8ca86d09738c6925414e26c69354186348a297a2fd15524153535491aa5a8a487187114d4ec5096a27c1c4bd09222c4945ea860926b86b92628a494ada3e285890d21f48e9690ab17eac8da4482fc22cc349414a6991308f35c4d84789b2fd5317926227ab4a3609730ce30bf1492049691f116284d51e42949591b1aa1ae4d88f1c62a65245248f1561123dd251c65f952588a99270a2a869e8136a9a86898b69420eb2151f13d1de25a22d131412b68f88993ebc877827c9eaf28992b0a747c988f223ecc89884c4a716227c354a11571aa2849b1a444d1d5a421c26d6d28a09b12e2ad2b13e2fc71a3a142454a2a6208755c28422ce317a4b83553151c4f84d8e349cc315b14547c6a9d6a48a489b096936778930619c654ca123e12b35429ce30e32248b13113608947c4fce322c77956ac849c8507190a898429d60814ad1d071a269a83dc8714326cd52a4c1)))
(br 108
(k 8 15 0xc90972f42a4ab1625e8bd23ca31762dc4daa60f72f48b0b90524b135cbd1364f850cb905c9435d45d4ad2f435ca1159175504a94d40b14cd552920ab3dc2b6aa97aa895f0acabe93a5615a5248d94b2b24ad1713311b2f45185e96214b46c8995928a5b8bb3bc49454c30c9d1028994915350c3dc8b91e08f8d72f428cef12a32847a82c28a48bd0a53bc44d412242ac2c4c30ab5645284596e08130ca30c320c35c20cb744d2b0a28b50b11324585a93eb8877a922044a8a49524da5a028a89a7e28a61a564594f11735c4d84d4d70c314f2e46ba561ee2be588ab26c9f11f0b94ac899592a42dc16e9f9592924c4b91561769691b3bd1d0a78d71065e8b887d32258a922b2989610bd5d497a562569a85245e9620b920d5945c4ac4794325454c9f92b15323d1315327e1754ad492041ae4c4bd0bd27c4d86b9561ae5a82451728e5d827d872be25c4d4a4ab22ac2f460a625c828c731412f4b73bd15)
(k 9 14 0x5652b11d11d5a444c44a8a2c23bd791355652d11f08ea3e11f4753511d4ac7790e2564d95210226a5588e9c6a48898a49de8a8488a993f1454b4bd0d72a40a354c47d452f52512d266116c0896aa22a44889691f5152b055a5a25a4d84b54530c489353bc55471895826cef12a618eb055916284d74b428c8a9591155442a242a8a92822cc33044b41ee22ca2a5a6b93b26a3aca9524c90971491a42fd1f0910a489a92b28c4897a8a9925c80f24589f05f97625645a2e0f25ea5a25a1e49d08fa8a13e5089d2925c88b8bd0a2b221e5492b21421c6284bf22636861584bd25d4913e1429585e9de3dca313a2d29d9722262b4bd1623dc409725649d92225515061c5593b159524950b92265248b92f0b71562fd3f2f41465e8912d29aa2a2923bc959350971152ac538912f54508b16e0bd256429562565184594e15f15f2f53d27e39822ca311317e5e93f59444c5656527435cf74b4c91492b223e2261164d84d97e96a2e1535944ad49149514454b927c0792fcac9134b4488b91424ec8f9de14e2c44f91529644cbd30531)))
(br 138
(br 108
(k 9 16 0x4fc26c5643e9462c44a4a107f2ad2b15325649c2aa5b8a116223c16c9b1769fa261461e4564b130e9283b8a485583b96eaca56162988ac9430a116a2824c9862565593138d1713528608d2b45d8b503b98628c4fc974d4136af96289816a61a862ac5da2e0b5564204399621865185aa6a2ad2b25428a9893525e8b9492aa56c494ada426b84c5171874bcaa9492ae7181ae255354c54f13527e55c475171451494a45c9ae23c48458c9f823a2e4b9c6a184085ad212d22a698a3a1c616293858aae0732c5175642e42a690a3a5b8b8aca2424684b4aaab24c8a79570b91592dd694a45d45652d15661d354ac9f05892f08f2ae27e3b93544c1dca4858a2e6ba821565d52b058a862ea6b92b0731562565ca5e28c2b44f9c62a62e471a26988898898ee26244c585431e41e450c9f156718b0857ca3aaabaa562264ac719820ab38c30c2b4b944c5c52b4fd212f453c27cbb28e2046b8b70b71cc2dc2ecb106b85690ea18a7a5e4f8208ac94f4749b06696e5644d93225250cb79ae4f8bb0cd2dc71827cb709f10e4d8bb2e59b14f28c5b0474b10ad2e4899761362849309b22e1622d6a091d35c9f0a08ee51abe13e1ae5a8ad09b23a09b1cc5a87715a27ccd14126a50c20494a9e8996e03d2dca305ba265e90614115ab18b714326213e2aa5b8f25c824cd7172131584792f435c6704097228a2e4949ae6084089b4fc971211214c45185192f1624ac2dd4f2e44d89505ca9e35c872acef)
(br 100
(k 9 16 0x50c136aa871a82a48ac91204daaa958d71dc35c9309fa262a2524af82e912a19251ee5084fd492be9884988f0a715a988989c60b14c45388d14695857d3f1493dca102847325c49a869d890830ce30f209b1cc449622625f8f7524524ac9294ac564a48669c6ab8524e324c2dc1369897e38c95a5a1eeb88a12be2ed4913128a2929ead20bb54c71a5a15560496ab217e14271a422b638d4115b256ab8ee8b8ab854ca2a5638c60893a82a4913089849a7aa0a6a17e25a204398ab09d156be9454ac4ac57d532369d88d9755242fc13a2ad7d4ad3f0ad05b4b42565590a2a63b896926285174c41c6a484d91319aa985654914930449a8a22607f38c3b986142668d755c2ecab4849518b0b292e35c758bb9225f85c8bf28c3ac35c8518253c2ac51922097624569729e8a78518b49229597114345c2453f4bc5144fd5525e57d13057c7ba8a2acd709149c3dc2fd7515f4f4b925a17260c7b97155428c57d3d3ad491491c60bf2e4770970bf2b45b85c94617e758a1922a98ab02453d35c244e32868b8a28911132e4a4a7ea0850c850a74ec518b784d56f25c2845caae172afa2649c45c5c8508ee4acd70d717298844ca18aa17235c793ad212f40429729595524aac9130a1850ab25ca7615623ca19862ae4d861893a3624e55810aacabe554b95241124b8a196522656438d3b214565491134b4334934a44ec93866a9e25a29e9e96526c53d43504e5)
(br 144
(k 9 17 0x388d20f2988479412d2156ab89e89ea8a186929552f48905f8772569d893262ac8b48349595bc495450eb54c5e857c205552b51d0af97a24c778af87d0b517e6b9026aa921570d70d29588f4ecaa9494a454c2a692ab22ac27e1029da560bb584b486191319aab93b50c50d552929482b529292468564b52d24a42d4b10a496a779aa0e34a44c48993b5a53512b28652429ceb0692924d4d7226224bd284474ac8aca762766a82b28e90a0814ac77a525e4b095b093252898bca7a16224c2249f12925653a76be84aca1a3a5654904a52b2264f5572922549a94217d22435461a7a4c457d132f450c5e93b0a1aae898a4a7a35d413041028e9472fa2b6354b12a651c3553f0af962a48c12848eab22c25246052b4a428640a6a2b2a08af840a8251c16292943282ac85255f0ef0b51ee409aa4d4a11a44a423aac9292d250410e3dcd528230d6b14151d492141aa1c6ac84b89b4748104b902a08a18c339425c5d569089902a08a1897394690f7204585512924fc60a52234226564813549e93528416e162ac9352849f05652b22635d1d04b12b292409aa2aa4f54126a3baae12b2dc2b45a4e31694ac4ad1d092a5650c98ab22a25f9492042fa5645ba5230e4c51d26a4f8478ada264f40b64fa8635d4106157d12b564564bf0d75048128eafa7610a1dc1ac3994e2fa29c1cd4123c5089f03bab62fc958ab13e4bca304191328d351410c09061aca4841ad2a187711e28653850cb093518c4087735c1aab593b0b72041aeb4afa1aaa3a561612049a95744c972f4b9)
(k 9 17 0x9693e4ed1317a14954d430a1a7a8b84d9ca132214ac84497a524266a49727785ed4926a29212d164812ca1a49da821de6a8bd08b89f4b447457c28aaf8936448e8d22d63dd4116b5d435453d535642d68d8a128aaa85ad550acaaaa995f1e5490a497d25627c44cacaa63c877830c9b45c4f92b28a54c4ac8b85ea9217a779aa34ad25881aa2b4810f71624d8ab5244d4a1053c5ba7ea0840840a928e9351592849f0588d2162524a110a77829d3d2c44b853a5e28a5ecbf20449c959465944fc1e57b0bf5944aca351c28cb709112e9a84893e29cbf0812c42059129e06b25c730971e45089f14f0ef51c979461460da4ba6acc83589a8b72fc214a70812844f87795325e4aca304ba5654c4f89122e58ad215a204282519352aaba8a08a0a6a5fa925e97298877850d79204a09311412264989894117e9d9490a18e516a899494b40c52aa899ca04093eb497d4ac29e12e89aae45c93185093555491434b4b1050d692c4aa92d04093f2c5570a79de44c55cb10731592045595108d304aaa5649c3bc9aaa6162a483057d4fc9f0ac8b4a4a13e988aa9de58a2e50895820427d574ac10a40a7e5081ee61d2b1c64089591328635c972a69d8102aaa2ea4850c9894f12b2848993e525351432562dc4f850cabaa2304a090a282349493944bc05b61c8dad22aea893f15709aac23057d53ca128215128555155524ef2e529))))
(br 142
(br 108
(br 113
(k 7 11 0x2dd5345c48430d1750c28c5ba3e23e9d91b29609f25c45c4f8b891619c25c528ee6197706b2645289f20c44c931312864d8ab15513e3bc972dd3f27e8d93621c778a597a27ca296e28c55a9e0fe2ac2b25590e2565b94b22e14b524bd13648527)
(br 119
(k 8 14 0x35c5655716e20c1365c92e10613e2dd5115725c564a88f213657d633342dcb895f28c09b4aca1955081136a2827d4314a94b0e28a252a18136b796ea98931312864f8ab85b9712ee4c55328c8318f28aafa5a0ee2a2a2941334988a296228aac8a79870b625d532dc13125c11ccd10e2c4af9165c853c4196e21c4c49726d3f08f8499629f9452ac08329e5b99a136af8ab46c16209f2b5293342942faa1a8a2664aca293f5549896e16e8d8a49562be5d82ae4ba562b2988a28529aeaf8af92b27c558aca9211a29427c4ac5692e13eaf9162ed432e521)
(k 9 19 0xafa625b4a2898aa60814947ba9210e3dc29e9899a9a82b55f48435c0ab4fc3451b1ee5254f4c4909362be484ab9171172a65bc2b53f2ae27ea790613e45c6b09f9a24849b50c14f08b514b724e4d8a30398d60938ee5c92928c1024f85549f3dcab93611610229ea295326c27ea19554849b29e242938b62422ae4d94529e3985c82da8a3b96e2de61b0e27e16f2ae458a926c16e9093f1ac136aa9ee1ee8b92e18a0e65284d84089092ec384f9825cabe0ac85ba425a4668e6ab8f707345ca79270c31412862294f2d25541ccad16b525450c30cd27c55c939175643344fd411450d2305592dc2b2a09ee28cb905b99a19a9f8a311727eac8aaa429490615715757c6b27e49ca785b936558558cd05589b3352d096a82545750cd25c55c5596f12e14a2e55f48414555427d535bca79571352acf735d2b035a4e28a54c7712720c2a4458688d616e1312a42a48120c25cab3340bb5144b90219a5c8ee15622cb14fc1162dc6b0870a93348312b28c334518548ab1a243aa616254c774b51f12d14145c3444092b55c57d3115f5442dc4094f15f25cf715552c5ec458bb12126d3f0aaa820e62aa45a5630a8b9591852f228616e958e6908294484891322aa9596e2565a85ea9e2565886193622e5d9020d72569089b0651dca79592a54516d29650c47cd10bb0a53445689745ca7890a569489585296910e2864c4b48a92dc2dc54a82256345594fc4c5171452aa2eaac852ad612e2ea428a1b3a304810a0af25acaa8ba8baaaa9f96e90815a5ba7e45ca28a8a9e28d352e513)))
(br 104
(k 8 15 0x13f16e55c998358ef1c62fd210e349c3e9312265b8ef2be1214f49f84fd654c429cef5dc0b67790e14e27e90a9229644c71a2e08327a52c485134a43bcd5156ab926089a7e38cbb889a9e49d3b09fa42172718bf524242898bca7a2426a89993d555571dc2861412458b0895555126213e29c4c94930462c5c94326222e24d49484bd0a9aa22b24d5752525242ac5f9291821d6244abaa212610e5596a9f85b8a33951f0a09562c46a8589325442c2899430d54c44c5215e4224b28a709f96f67421d1f4ac4ad6d0a0a3ebc895ac25541e5315645645f8ac9022b2779430bf1563551f0ef24c304559c62f23ad355242dc4855727e29c1561ac8716e29c5fa3e28652c50cb711f45d1308fad6565494a52d)
(br 144
(k 9 17 0x5a8b735c4489b14e5544c4bf15f0ab18b514948d630a5849494935c68494aaa4c52b0bd14a17e40822c8125a19a116ab9174a49f1492f25a844a7e355430d716a1ae40849827d2d3352919e2ec4b47b97e1366a89f8d51025ea260a0a7e4a5550850a29aed08515554a4ac8a28d2958428429aa45d3d16d2b20a722c5b8a91debc85a902a18ac853852c8b0f2ac9aa2342f23482f2989aa50c6b90a27c134ab12b5142a26a96a40a922f2af96f2ae15f584d744c7183d93128229cab9de5b435c5f8d54f412eab8b08a55bc2055f15f4c52b0ef1314ad4917717d5bc3955f17961d434ec25c2564094314355ca70898b4a56409461ee224a915627c55caa9694d426a4f5550b7aaa9587d13f4c45bd432dc2de9598b17e29c5147d0bf4c40c2aa84f89735d132865297a5c89e827a5caaa28a354515594ac7716d0b95549e8d50d524cef145252a1861840a9a29aac84c4770691f4204d72866a877830c77174409432b43bc6b8bf24d4912b1490c34acd70e3172525311311c626289af22ae0f22d4d74f42fa30ebcaae57d434ec2b45e4b6856a62898a19120ad1aa89aaa29c4c44495f0a9912b4a560f74ac538d752415289854a6252457d432fc4fce34b428a3552b1c61ae1861f4988d714957d2b1c60e3525432264086b8a924cbd2c42da4a47d04292d14e2b25b8fa10e5f42523548508716e2ad2d1f427d6955c1ad5f4ac5d42e53b1594b4a484d81a4b112aa48a49722a4d526a98813e2dd2912b5645146a96114e49aae2aeaf88b84baae38d4909ea8a2a471871a925e8ab8b714e9da8610255c55d3d1264a44f54309316920454c5e96e57c9a849b1e898959294b42beb4a621aa1164089526224c24c94a7a2d216d2c2408b755d1304fa52a1a7625617d2c4a29025449e92915724d4935cc1)
(k 9 16 0x13f0af8d74b43156b2b2968ab49c2be6b97a4fd2b12b53c9e86b94f55c35c6292d5242ae96a861c612e2fc5c85faa29f89f8971a62b45d8bf54c2dc54cbf4b410a458bd1524d4ab05b9752e2a79692b22ed4547c3bc2042dd1f334b2840a922ee5e8334812922f485024a921e4bc871ab217a0811dc7b91f2e42454954423e4b48b9026696209f8d52c4b286aa5ab48a994f17517a5c85a5534ed33014aa789b2c4b2ad23dd1b09f8b114a408ab2ca47c4991b334a902a5335d48d89ea7e4b422e38d2d0955955909f09f2e55104aa5a314b2a920a0abe9595312b5442be958a99ae12b2f54f4cc3154926a52c38c26c950954ac5e8629522a64fa7eb49829885044f4a29de2aa95aae1022d45a4b09ca16ea28428e5286a8a7624e2822fd3f47c1327294552415727c9325627e22d1f2922ae2a68f835a7e50d2d12b11224c25c4f8ab0a533c47cb938c1ac8f8aba5a8985b89f1466285c94e13d55c4b92d26ce50c5055c9724c8f99a524ef2c44f498896a3e50c4c499a562864ac988a292d524810e311f0b71694f52b1c64589f1654c53f042a5625638cc52262263e8a293b2922ae9f92d50c27a5b8a747ce5304262a48a48a7a62428a5a263bc44c9f89fa86584a4aae2d22ca999454ac2ae7792b28628a89a7614f1855054515a4ac5f8172ac8870a52dd690a0b0266a7e5551f02fd3f224568588ef5544d8a695561435d610ef08b0873348327e52c4fcbf50c47c3bd592863dca58bf5252d2a529))))
(k 9 19 0x2dd3b13b30c9389b0cd4b425c558244b114e28527055986a287d14130624e9e8a326c28c28d2f0f22c4b95242ee51c38c30d7b49c5c94f524969515640ef5dc5b8a71ee9d846c99a765448513b32450458829d4532429d5105ba8258ca8832545102b49728fa5211b2665c8a123e4b44ec508b91594b48fa4e1928984b48f8a12c44689da52669a22762d444cbb19a28649c8f8d32760a14ec8991f29415a8f8a29291564488f0a691250cbc92916e9684ac71a5a50d5916908956438d791dcc30690a11b412911d8b05f1461454a46d38c25d1b06d1240da4b8ca44877a66089256408ab57ccd09b04baee21cab8ac8a08d2a3838d5949c0ba49c89514c3524b107184491ea291314a5e85888991f49c52838d1326c224ac8b73343342b453a5244c52a7668825a8994925647c871431595249b0a1a924b42553b05b89f4b451d49156112428d62924ac4d8fa08325c4f97a2825a51f30c22494845845a52968568b74ec5085ba3e142ac99a6085093b0a344c335270b129228c38cab2c2618238509561dc49c8f29444c38d4924e2848f84791f156528898a54ec28c4a8a10a12accd5ec2ac295133dc4d82561029299a23e4b8ba0ba409865887d0ae1864784b982162508bd093abe5d8a708f29249cab09e91323c8f94a4499213e1928985352b08ba4e44d3d11350d5709e93544c3e94314e4acbd04597a1352f51315f50d450c3a2649c4d45b8a7192294a6a8a0c314689ad28f8a08be992a481f4bca2652455c5e52538c7793d0b718630e45853abe2ed430a192e5046995f4ac16a4b8a747d3b0a107b9422d52b0959624a54909a94289838ca18a149438c771de1ee8992b4ed592e521))))))))
(br 134
(br 150
(br 124
(k 9 17 0xbd0d12dd571760a7594b88519922ed330a331234cbf1331760a938cbf0bf52c2142a64296e6249a83448517e17e409a616e4c85b84297a2ac648d31c4f70bb10a2a45d0f10bf184955140bb33c951331a69794b0b52667b82d4bf1123dd510f7159544978abada3883689d06a92a3dca90412d5410a717e12a679e214b2f4678294c93dc1b4950f70f21ee509510bd192a5a6617a2dc678b32465185188caae5fa62578a384a8bf4c41dd5b28251ca195f1464cca8a627b868a5e17e25e68951262b184a85d9ee19ea09532521a25052f53c3dc57d31151262a38a3a8a28a9f898a6e28a28a7ba2eac93619e2ec102285592745645096a28e999310a39c64a54b047c39a6eac89596e4c44dc3b8b74cca305da2e5d438d4b51445ca385aa3e11f2049d1324a4bf30c2bc26c77a2e4dc26e4d96e16e1c44c8ee0573bc5b84da9e1dc51d4324c53c2fd4715b45c28ea8a6e2d25ba520ab28c998b512b2dc13a408896044d41c454ab226a1525aada13211242acaa085b9a28f8618255472bc2bc2a4b355c26aab96a1514ac4ac54a622041024d9314cc50440a3e5b85b8428b72049c9314dccf14513a13a4d85b82049d514b304196e0b32dd570ee23ca509b27c55c528732fc10a4085b93255826253c8313129e4d91f2dd330a526208912a3893555caf05284955ca906990a26c2bc428a950415129485344b53dccd09b13e2b626c930992ac2ad910830832ac648c311724c92a960f216e3249d0b293a54aea19a2822f4934bc2745485b8ef1520712942fc99544cd2ea29e54c2955b4bd1f051ca34c47894e0a51525f981282544325310ab5142a2ab99a25e4d4b31511922a5331511511e45497a7b86683c871294a08a94a4d7)
(br 100
(br 102
(k 8 16 0x8992f25656d6d15b2a651d3509b3bca183a8cf2dc11e6787512a3042dc9d1312945084d92b2bc490989472dc504a7a2616e8f92f09535c2dc771314dc33ca09525187b84d85593a2a5410a533c1c5590a9525451150cf1562944e8a94c42a4559422ca274719820a54c44c4b70af284594a956425e7b8e358410215d610ab304304b70c12bc304b0942948948a9a6a4554904589d2dc56ccf17e1521dc2a4e52bc2543949b2ac51a82ab814a98ae21a9594c132a26d491de2dc4e8a52cad0898b020c14c579175292b4854d315842041d4990b727416e3592a3bc5944e9520af4ad435041521463056d2c6605411429a8548b705f9029a9430a516d584ef0a9285294cc25228c8914a25416e2948947c3a8a90a938c4a46087524d21)
(k 9 16 0x1841ecbb15203e8891544ccef236958a30d2256b692f1570b728cf75044a4a51292fca70e256428cb72822827bb020a34a4529591ee146b089a8a529646c2a52f4e416e51929604a11a91421e41cad497e6095ea781e45198a50c28c4e9893dc3125f8499ee28ca908aa2e14ea393f26e17618a3485b9265f93612a3542a4bf1461ed750a126626614715241a56256a18a73dc256ac9152b64cc2a4f71e445428cf72665f95e0b8aee918b8aa614a6a94152c25452891953635214c425eb185d8bf0bf2bc5d5311b40d62549d09b4bc5da662622dc9794617e13ab482ec6d1692749506d15e9786291525226e8f946ac897897a6e52c52d313041d447c1b4bb5652104d9c61824e84598a1dc1dcbb1212954530c312a99171694d454c97ac255c2d28b862aae2ae56d2f26a50d7114334455cc10c117616e1863593a22e548625691892b2ab95e18626c5484596e1ee95946a082ca13aafa822bea98a09465b8b2871aa622a136718c55042dcf755c54c1ad5b45c9ba6222e55c2ae508e62dc104a308b942618186369422745505f9de2da2daaba2e3dc5b8458449de5095e1525944c87526a3e87794a948152a19ee28a2a6b88a9ab2112a09292dc136a995f4dd2144c594978274af16e22c0aa4e9460b2254184628e254a820e20412742a8955043cae228215e2dc1b48b14ab8a7228228254a920629460da459121f45049d0792941deb0952948628594c509312b29d475d429c54cc552c2551509598a898a99892ca504f74c424a5489489b2944a829c948ba44a4216e26c3e8a709a2245049893a4a425515304d7))
(br 104
(k 8 15 0x57c7b5449d28a2cab24e45944e9322b297890b2a25e564989395c49a94a4a42d42d5352822a24e44497a12626c6783e8729029480d6ac90a448a893a4c8678a30990b54a42a2ac85aa529a90227216e0d6b296d2be2255926a5e8e609f1452daa9ab2159132a8a6a4bc1322b6419029482a573594a544c2fc08515c229265b8214ac96e514549ee2741a62dc6089932a14672a520e52644e8b5504810e30854a459965054aca28e4bc558934a4bf0ee2dca509f07916a498b703dd29584b48992b2504814d4cd06d10210260879129262428b51292621c444ca92942864d5132522a82824c494936b69352322f833c5da264a444d4326a5448c8e66a89989909b24c4a51913750c4a5650932be4dd510a351c1365f8bd2244d48c8464932cca18bf47c56426ca19aa13a24d3514226a50cbd2ec232948bd1aa56417e408a51321e53529ceb)
(br 120
(k 8 13 0xa38eb664a893105fa8a3dca392f0bf55c51ceb624979a63145b8628e24c46194712f2a5790eb19e2dc6796e26c7185496628e2a4bf04d0931021c9765284c9860a95849c98aac8a48a91d65643dc8a8cf264264564b285f9d64cc6927426c4c92a1125645498a069264448eaa08998a38504c4ae6ab95e12a2a460a8a16d2645284ca8a2a4d7052d190d225447d592742544e98a17e529d69a85492112118aac8a31232564bc519470a34c49095e024942a482cc814649c89930c28c5787b85796e4c855cc51a428ca0a72272a18629528989991f22a1151c45bab22b25d8508348e2628a89470c547d393acbd)
(k 9 16 0x17a389ae22e1c4eb13509d1c4c304acc351c5b4d71d6515510c320430c3481e4751892c2948618a8a4a2b2c491252830c89a5214a668d32040732d4b72f4564619490c34a4988eb354a106a9ae19a4c87d16a1945849b16917481081147354a10a59de6b822c5b9ae2ca2c27299aa0850840b123543345f82dca552c6b92f1aab08498cf1322dc6a881505134a40c51aa578459ae9485099a2f452a7210217e33433d59177514a50668b5205410c49ae564bd1532821266b95915e4a4d54842941475e521354355652829895209d30c9784991508992f2a69c98a2da4e875aa24c82147294909a4543ac2dc899355a4c51a42ec2dc950cd454628b5224334629350b744ca90d70bf24c4d86b8d625426c669120ab2245f84a8cd2dc2a49d47c1ae349630b33ac3351306919ab6889a8a628226ab8998e666a2a4ca8212631418a10a4499a266334950999363152f1690953344fd792fd4107d29d6507d1860fa7582dc9b13a1662a4930890ca4549a89d0730b66293e1662dc851566683acbf1ae44c3ac54d135b41122e8225571d63e8c508110a2249d334186334628a71aea38a58ab24d2f2644bcad85b9ae1a935d4b06ba5e6182d5530b755c498e509ab2a2dc62ad2898b68b54845942d59526a484eb1651655842acbf1c613e22c651652241ac3d8ab454594850bf0af2245a4b2a9e7299a34a5226251451c6b8719869784ccd7186a58a59d63125142246ba824c521045489152a09311534e5132f435c29c5d89997524ca58a39892e290a6214e2a2988c52962243c9d6262314a092944c26c5d895069252498c51122089886b97e0c525446c932bc4fc6ba961ae1dd2f071a5e6188c9d60d74a455d390ee4c447d3744d6d354c1)))))
(br 143
(br 117
(k 9 22 0x5fa7e12666830d59252a08eea6959126176558a51731ec468d50a0ab25f85da52126669521aa4a446aa21522aa504bd0a54a4a881ec2b95233461ab244a422445a49912b0572e635c5393728c44913099334152234894844d4a89591215349189088d2464d466a823b8548a891a26a488a0a425f81429cab2334899210929525fa525c86183f95619a5543154d5d41269c8a094f09d1263b9662725da26049165334aa9320772ca4caa25f8ba8a099a19aa7a9230615520c9b8ab17e9ca5214508d5554125235456ced0a2aa2a6a426089a8a90bd0bd1fc5494614613f25451d412f42f481145294c51491720892947f14750c628248911721723a840aa25e81ec55a4a5489b92b1524fc4ac9c93f51ca19325f89c82f44fc954d5752342f6ab89182b89355d3f09196b15d370a888d55c9ba3a13f2a462a2e159544504c54e425d4344c2a42562fd472f446a427885e8244a297a4a45651d075265510a32426a86a8998f6474a504844e8b2aeaa8ad617ec78558a7146919170a892b2fc51a8e46829cab24611a4b9260a32f44c8a512135412e59a862a24848d1c4274ba8538a50912ac0feba932274bf09c8fe6689b95728c4e4a2a8e9a84a466932156468ac8a13542fca512119a294932a4d1151060932354578bb25455820d41062966198a19771ac5ec7b1512664dcab2fc26e50cbf182618314618c125499a2e2ee2eea69590951526aa4228d19)
(br 137
(k 9 17 0x598d70b31a20ed2cc8d0b3354648ae22e15e6b8b308d544509261ae1dc4b94625e618cf069d412cc4dca08c39372ae29a1dd216144e4a19372256b1c615b30c6789b93f2dd7309709919e2dd5b09728cd11ac3bc7b9151394bc9a9450c3a4612914630d8769ca98cf54455d2322e7892f125054982a08cf51464848d5134454c2b6a09ee9a8ad9171592e2505574e422e9ca52bd855c5b55b2a2a08ad9575645054d25215955d394849b8f626e153544f70f12a625c64893186a28a08c4ae616e9b96311750c534a89869c8578ab92e30d2115105714624c35e419372dc61a7226e4e419a4a8b9505215ac9f82a2d390628a0ae27e20cb75049485b97323aaaaae1e25cc949512427b85b82b9125ccd70564a0aae2bb0e28227e55c54c29a425b92e1691413c4aca7e4a40b657a728b8648f10f10d12cd4548d7b22c1ec18f3dc9b8f61382f4774bc4e4284548af2f43c4a545c1ec1ee2a69b8f61383ba5e11e8b9920fe1dcc311709ca2e11a7b97e1e2919262724fccf01cd4148c28a918a53c49492103ba7e2a29089fa8a9b9392dcbb09ba9a2e612216a5082457316a608d153539011a4b8ae1694fcb75cd212ca0a8a7e90aa61da7889ca5e27e0549aea9817e4ba7eb996b0b59512cd3715c15d5b0a6ad21162d21816dd3f5ccbcaa65949b8c0ad62e64fd5b2dc534a895b2a66792f02dd533665b5b72b664ccb859ad661d4f5051b)
(br 107
(br 144
(k 7 12 0x30454a9a0935545a8755042f4529da14a2a4c94fc9793726651ca48554b954424c44a8260452ae64bd5b1410ab2fca8aa60ed30a548c12a2173224b9232a6aee0a9192a98204c10972e42dcc905d16d2f4a9504325711554bc3b45c91914a30464a9aa28449530a54ad29)
(k 9 17 0x514489526043c5710629e2a484c98208b3045b85e9f29c85c54715b1a6a7859ac61928a8a795b2c654cf114755c2e435478a7223a8c8a91f2ba85592b16e9994628a4e4a98548f9054a825b8912729f8aa8a4a7e55c99ad61822f6788f62825149a89fa8e28eb1a364e4a09452a651cab8f14ac256b5a660b74e4ab9531514cca29292ac3022ccaaa8216e51d6b141192a29651252a2a98c0a6a8db3e16d266266a09495ac4cd630c4aa22d6bb83b8f9292b29632aa126a2a7e0a4ad62ad7755c156788a0a361ec948f954d9114527217223a8caa216e548545195242aa9c9f213246c9587b09d2ac2ad1d0ab24cf15d4bf0a0ad21324fc8d89fa8a4549495104e89926a474b49512dc8115b25222c9330445494a9226a1168e84ca522d24a4519262ac52a720c15249c85785b93a25c5184a95624a254a9504c908513f504ba84cc991332745584494aa88a88954e422c9f8ab244f93342fc4d4a6956156538a314f2a64a47b0a506715363c529292ac16c770e62524589995b2bc34c4492b31e1a65594e17b554699732324b84e2e65042e655a7e4cc9305591d4fca68a0a9227ea285988b28246c9f8a6ad60a92ad1d4e422d190bf156282bda661164fd2912927ea9aee26a5542e44e4a93b4156a09512723e53f08b0b908d3c4ab0ab2a42cc770fe1e21525c946b585f89a9562725199225654c9fa522665cc1e2558598bf2e6b5a7e498ae7b84e44998229a12255d3911b5244e55511953d971331554e4bd9571392f6a782cd1b5a43bd45504272488c11195244e4c91e4272488aba82266aa9f20a795651ca49551552659715524ca29e20994d4549791f232424478a72528a08c14a52f))
(br 142
(k 9 17 0x11905f9a2265510995045443e5751820a8a826082ac93176688a88ba96a7c97e1262ae5b8c31691413025457b0a55148b0a8926182a09292ac0b53e5511a22b294a5666a7e1574ad532c6a284ad4553c545430bb4945454126e1562dc2a52b1769f84c89a8a95a434d594bc184448b70ab0b72fc3048b2562ec5d4894fc951570b94d44996328cf11290bdab2122a09e209758c24d4f2d49793526e554f11ca334a48c10c14a4252c6a822825246684dccd3e42dd196055709109fad65ccf113f1553e4b9a564a4a482bcf10933042e4730b91566685c922a082dd2b465510b931213212b29458cb95442e6bd839a562ed593c4a4824cbb465453dc2d66685fa4619a5445f8334b91ee1512fd99305411835a42ee2f24acbf5aca185da8a2a258d691710812eea8a9e1754ad57051aa2a0a320b5244304a894e17e4a8a90d317e528b7151156244528b71527b8408b728c5ac7b8a525e4b81ac5ad193dc26a3597e4bcb93c42bc4885452b33429ca68b72ac3c4b49192e44bc669a2256678b495130c5d9f2998b185e8cd08312a598931460ee24c126b19662c69f97e0fe2dcc35ac24c5a97b2c630c57ae614f2dc678a707730c5185983344b2e65b84c8e629e5382b8ac96e61ad62d633c5197758c1824a853d4133453d7305b8cf334b9aae2c651af64585b8bd8ef22e578519a22ae9f8c319f06b17e1ee8b85994eab8ef0bf4fc2d2a78b927e5b8c35ac978398c34dc4bc33997097a2ec38abaee0b95cc8c8a33dc1223447f1da305370f11225395158c1a235a665580ea11a5587b2fc528c30d68b8a78a7ab20a52fd571dc14aac8954dc2fca70b697958c3149aae60ee4987894a97861ca71565cc4993728c3445496e0e55445b85e8a50c12242445eac6788544bd3e4304a906b2e4f72ed39)
(br 102
(k 9 18 0xaf17e2525193228e33c599f217e33c4d4a33241dcb295125251ca508b1ee498a88a098a34d1b16912917254c5456915c7b95607ca6aa8840a521474e4c10b91476b4c0af6ad851c409064584a96654c5945a4ab4fc2052b0b546d411411465a43b95326a1167c89faca6896e09cb12648609510a3aa268861992192a4a6a1a62ac7b9552a222c555394a40ef525810814d4225390b31566884d4f7544f958c90818a609321352a42ad391353047ba525944e40b951cb58934e49908315e132618931562662ac5451b204c15041142e875484484a504a935133394b4a821121223a8aaa529c89aa2a22a4a49a89fa82a48555290a950521324292489411412529c87b8a527e28e9caa27cada1264e42aa5a416e5a4c4a7e2ac993042dc449652a268830c994d42d2554c12ca1829a952a08b294a027e55af60baaa96e16e16e22b125b5411522942dd650c14d44d549325450b70f90893244c8910b954450a720932bcc2a421927b8599a21373e44e4a893f192b585b9322845489f85ba7256cb90a1102948548c948456c1fc34d5b2dcd11ac3e4688518b31422b6548648a94844dc4b89a97e7c85b9a2358962820c54dd391211f24a419290a82c5848ac62424d494aae0ea3e490aa22ae2e6c59ee1412dc90a7e14aa284c8b314a68845c5b9474e4948a29a258c4e5570d15445a42649ca82344ba9511775153f0929924a452a42bd91616b16b5a4514f70b71f2a8a824a48a8ce85b90a9082dd410265412bc28d2f5cc45cc34e52b0f904991e2bc909521527b83882bc7145c7ba6a1ee9b8a08a09215cc688264d138c970b4a6a142a894522a2a2908fe152344d309c85a9a24989d2a20c95049c9ee1028a864929484b72ad59)
(br 97
(k 7 14 0x14d464729690bf1474651525222e1464bd374e42324a929304a8a6a28cc516e8aa7251aea5a4b913a2d428464ac61462dd511724b84b9422725b828d4112eb78b78c90d32853705caa2a383b88b2b61de64b0e90834c45a42214a889d4a41226482dd6b25656d214fc5442245f95109128d3910a274f91472a212e325212c68cab228e0a52e44ba42524488978bf16e2942e5214e42fc990ab1395642ac52a4214a9799212a26451cbf46545)
(br 92
(k 9 16 0x4d4a48a3a723548c81ec9c9334d4a98a89392361ed471535dc26a2ac57252505571531351f2ba96e0ae2a64d4b72ee2ec772fc2e62fcab8f609e4ac2047323628c4e47b29c29cb30bb2b62fc55c8aae62ae9591b1dd2f0559474e45b93303bab629d2f27e2a62ac20d3f2fc5048b60c18a648478368b628c399da2a25282fc7315622cb70a52525042f4559da17627e458ab2aa454c9141141534aa96e0e6978aa25e4e44e5412a22dc99a362aa5442dd41204f71752822dc3dc3c5410f95346a9251754d55109d2b65ec5d4b509d10a2827b8264bf1b42fc910ab2d4f10948f23c4a0ad29f8488d517e18a494ba8488f11429a8da146294358692d42ea488558da0d6549ee0d5256ad8b995b1ec354ed14f0ee3483d9a23c8508c91da15e4c8894bd391250b9a721462fcb71571228c85fa4aa08b9897a56146a79422ea286b294154455c464751191ec559411755445b8518bf4d42f44bd1917e4c9e28a83a8ab06a9de4643895625b161022f42052f0ef10a558e62822326a87333c2248c99210a19e418f12942aec597b2a63d8c689baea22c648a894a2e6509255dc24aa69292824542148a92554c54ca52dc07b1dc8c9aa2dc0f6a892b11922c4ac5596e5e87785ba2a6495e90ab206b29c17c295392ac244b312e1762e6256598d617655a825240a9235410a0aee5e8a0aa629a6492f28e9082753513259476aea1a21327885285e91219e408a704494a5d8c94855902354151c0d24489d2dc304810f12942a49284494a1125b88113a2655912113a648398a8ac69a8494a90ab2dced04294a234408ab2ecbf14114a12b2645f89794e25652ab214e4684acb317e768c904599214aa69412ec2345051919222c52823cbd11a504409a655854cab95b5045cc68a9a2de8b868aca157505191191562a65052b0732564589d564b73dd45)
(k 8 15 0x1324cc2249c9592fc5e52f02fb1620d210c50690a8a6a51c7b3160f65d8728bb2a2264ac8ab54c9597e0ab17622c4fcb75644d5512f222e9c8893dc225210e50bb50c5953517b25629cd31392b262a5e7882e2b197e3dc38d2f083484c907c8c9604aa849a7e2ee2ae978ee1465b84e44e55925429c3b8b728c4acd385cc775dcbf17309cae6bb9190a54a45b9ee15b0c94acb9a720b65cc559ee4cd2f0a42a2a09192b24a42ee9c93f12b4544e4a73241dcf912314e19e23497aae7883e55908b3c45196e305412920b7305291e24642345b9293e4ac82dc8d4d4a983d8ab05b1dd2f3dc550d084a8b518239541232bd8305691f2524948b8a32b1851aa23161464bc5faf654cf11154ad4714116e232ba85fa8e2a61dd2f46caf))))))))
(br 94
(br 138
(k 9 17 0x2bc3e85fa8a1e448c4e4a38c34ac2724fd5344ca115914344c30d1928a504890719865449111912f25417d6a46a54153c655192bc9089785c52f54ca482bd2f465311211214c545097a321e498824d2f4e44e4952922b6909ae2720b74e5451415444b95713f272112a0a422a698a266082ed2f099504a193f13512f4652b14946c4bc14e97a322a24fc27e2fc9107738c53a5e1421f5175642fc8d921266a4a625142842044c8ab2fc4bc4c8d615620c478a151c2852114728cc31570f715754455d5f286ac84bd592864b8b744c4ac2fc99a920c63485f831a564c82bc5913251857a4229e15e5444caae899d67884788912a2345b835c4c4bf2ac1e4a3244264484a10f72421429c93128c2dc691ae8984e45508f1a4ac9311131ae2fc2fc8f1124643b9225799211a0f7204970ea4e4388a10970bf07d464991421d4389e205b9022a87a0990fa234f11240811329a8ef25c448a11841ac7b8778d74bc5f9a609089094e23248d5125e4088f154248154810e21d4610aca5628e9c92325e4848c8f105451925e524908aa408491f44e4464f10fa4c94613935cab89584c89f8958ce4f8974bc6b015c7755c15caf12e518890468c52869c895897a368c9ee2ea1332ad3924a25c518991ee5f922055a5651891a321461594649128a5552f2260979de518a38812fc89a822567b87b93152445c4ad471474bc998564f712c5b851a46788558b315e15e478a094612b25eac94e9090a0ed2fc418892bc4688f1662dc5382452b2664bca39460d227c5b9429c8979022726485a4852722562ae9c828d2b2144ad17564215751571532dd1309110a5f8a995922e4bd254c43ac9891312f0419aa23297a8e4fc3542157548c54d13565211e4b9)
(br 90
(k 9 18 0x28a4e4e32422ec514898c79472928d99e14a48448460a3a35c899ee29648426e4884b1ae54a421f251571153304484cf2241c68e844a263acd10f924224260a8207f5641423496e7886191d112504a28d7465b505c4912825846881acc0a82584b8a324e44752117154c894cc09c852a8a489613e44c81f52127235ca913950489089939224d11e2308928a7a362361ee52a8a48c2447b9374745085f94526e1d68d89c93326e8e8a793744c28ca2a46788448919595154907105b90244a321ee60838cc12320d7224719132a5216841128c89982145292226e61a8a7c8a2982246296958132308ce3dc60a8a16e8d88ca660713dc464e32668e854aaa1d623261a9278846cab99e4dc33d1322e0a533d2f11922e33d4714b11d12a538cf0c328c5fa6614a256474af14730c34460a2671a72c684ac2fd1b24235c8e94e02fd194747592623251830468a72464344bf29c53cf92429983c4b744c17f2a628d1d2ae2fe89899839946a796e0c12bca70f915ea38999867188d868891182899211f25240b2225132923e889a9e4641f448895a3214f4acf947446c929350634ac8995e232484d73dc1e23451d28a1591f49ca262262249c94a1e2618619f22929099ea884c84e52f3040e20e252879071104ac8692a4578c348430ca10990951462fceb1592442b2759212a41221a4a92865444bc9916e8984c95e0a14ac909860eb264388910eb294a289b9869c875a9212f30d193c4ed)
(br 162
(k 9 18 0xa7272c48458d722614ea19925241c4b9049551564b48b904597224a5589914a38d392921723153105594338c45852976234c90c50c52e44ca3211614a7192a1332364bc154bf14a718a89431512862a8d311a464225253dc294474f728e4a87b9231434bcbb3e4910bf05d8ca172a387c94a448449c60d62fd330d326638cba96311322d8d0a522614a5faca0208bf29454d13292908c92827687589f0934bc35c529411d64c4bf0b944cc52a4172a08545590b71472a476b5216e1844489311b3b5730399ee5f8e30a39128ca420bf2e4979130b920490a6217238c91023a7b9335456b2642822825b9124c412b3dc59565132425a4248529124c415c294cf1324cc538892e5510a09652e5190b9184d10a39331c64c468a5e5944bd590d70b738d4b2a2122544184d10a524a4ac8906112b5451d0529a2504a38b7072072b28612e4f73e485050c5b9ee12622ca90f734ca505288f3dc5d91305f9862a48987312f26a50c1dd63116529c602dc854ccb925e48c4a8a1923294a75944d4679331c62662929a9ee1c63dc3dcf92e655ca4853acaa184dcb314e468c22260e32fd2b13309f1892b2189214468992e4454aca484c8998fa8c9eea885283e844ca925e52b1230c488758990f7242528a9a264dc29d2f5642fd6912b1169c891a9226a1c452891152264b93b425428e204a545c17e48a6214e7585c89794a3ad2b0694644bc45ca530c2e48b92325e4c42b27ba728998a7883dc3dc6512a5b88b0c32267184e448824440a3a8c8a90e35258d13429c30ce32320eb1ae99a961c67baca0b5a323e8a09ae1c62245da2623290969292a88908a98a9132898c32922444bd693b4c1)
(br 186
(k 9 18 0x266b2a620a49aeb08eb182474ac87188d98a51c3154b0c918299a62548a49130718494f71123b4b956429e1ee95a3a1269886ba467c89991b172a48c1245510a3a623b428e5c88ea66a88990c52264cca119217226e899a21da4cc629d60af5bc5c8a13242e497a8e264c51f21731922ad172a2314e313534432446cb91132bca3864864a363454f0459926b8f91591268e9ee17246cac85c9ee4bc8b8a30b913e928953b49105c961354584508b931428e62a621f24c45ca4a194a907bb1a51c26ea8a6625438c99865224474a71da60a721492a2324d717e1d623a9b94716135c8d9591572be56c9c9510eb54c2bc5cab29582566aa8e28e6b91d48c51d2f29c1aa15e48d5925e5c868a3a16e4dd1308530ccf0a88a897216e9ca265dc44c5c8c91cc474af29211d224649470a92e4d712b0b944c354429524bc8eab27b8684a91530a92b29fa261824fd1d186718898254792843ac648ea154428a98a690a2c2214d7137564215132a45a4c13b5210eb26a2b2959310a34bc2fc5195e0fe55c2bca312b15e10a61a42678474cf24c8985b8a19224d44fc52d3127246c9095e226a882dd3f123226a792f47450c9a9867183a8850579394ad4f0f926a2ca5489918d4e4484ac8b72e44ac55d3f5451d0afa6e234548b713750d133dc172a792b0c3061a569aab2484135564909394ac4ad17246236a78bf3ac56454a267689883ac1d648a3648c6911b53c28cc35248984ac989220d27588b8a130c0d2a6a260d240ab217e262262a69221228987b92f2265795205654b5349f9812a29589791b4c44bd2314f14d4ad132e41592e428cc32621da75b3612b30c988eb17244c2448d53539314f1)
(br 66
(k 9 16 0xcf14e2fd69071a5e132524a5aa26088e86b862a3a314992d657c2656528e999232360af3dc2667ba3a30c98982a888e93129a504ac8f72a51904cc8e88ea5648c519310f756551244f909b92b07bab2899310a32ec4c533244b48eb3442242945b8928559ee44844c495593dd510f74cc1a48e94e2a24697211aa481ee29c71aaa448d50a08a52927688995e1ee5c8a69ae4c5252a4172a8a320b70f208254aaa4c4c148429e4654b27eac853c89a82a89331d60abb1aaca3a1ee2b2a88e31514cd4d6141c8388c211329e0ea8e9ee266524a706138c23a998f72264dca494754555141262282ac9492327681167b9721ee528c31d64c43dd1309b8fe3ad1b07711b14a4c4a7098a327184c51955c9f88da269784a8a3226918474b923252438cc31194c44fceb4cd6512b02c94d4ac97889a46ac8979132a4a88979c529a98828c5953124448c9795e0a3244c352426246c9118111e57a3214e04b4ac9994648c28d2f2262dcb9314f1)
(br 198
(k 9 16 0x464315310628d34cc6a87b83888d8f7294f9133354012cd51c4f71d4b90f746462aa2488b88a3972284474f91a208e85d9d6688a39723c85c8509a2309aa1725648e88d951294345136144a85c84587a154564a10a0972309193142645f4c90b93b48c88cae21528e8c0ab21721748992f12f56446d4711d24cd50b9a3a46ca386891d11d3e5a51da2266294a2b2694628314a53249524444c508a91721d668951282aaa722821c629e35cf7038c894e52f354544a0aaa4c4139474892624a854cd544cc10ac8aa159155392822a41a65c851cac9ee116758af2a42847507d1726884b87191624c688a11845655135422454454a3a30c474eb2265b4989820eb284474c1254174388490aa2e4688a19922b232ab09552a4a54840fe3087ba861223f8b74e4549952b24c4a514b26629e4c475913254a8aca0914e58511d095094650348a5952988b9050c899521a4715042843ad61524a881c4491da5f4b88ac89517107a488d250539102628564989f24841c5692a22c212a38a320c5244b90a0b0a9c8b28923a85089c92f2943ac9505ba7254513554f1)
(k 8 18 0x67a42464254aa9920ce9a2a896d30a0f26a8488c9314aa82e5554853909c8489ee294aaaa27c89885292f3e4226d08d0aaa9c8950a79ee4bd350954644c45c9133b42fa9c98a7881eea89554e497895242464c11190c51523225ca721527c8d11821a229260848a323e4b6aa21513544aa4229e3048c8d11f21823126886a9f2a885486b85197244c8caa20c25084747d3443b43b52b0a317e9984ad7328e7b876a5e1c63dc5ca264884491d0d5544c14e42c252951147142152528b93ac0faa68b914d15252a261392a56d23a254544d51829083dc91076a725447c8a91725288d1651943ac9509c8b21863ac898d2464548b9314f10945248c89a91b2665c91d232a88610d73e4508c91131ae2e414aa89f222668919244244649da9c81727ba9e3ac8e85c4c51728982954d26a474aaa5e7883b48ea7225464919304524a88ed2aa47521155a5)))))))
(br 87
(br 171
(br 145
(k 8 18 0x17633d3f2b60f12422b94316e4ad510e30c956c558eb25646515095a2a6b82cd1524253c53c485130e322a4a52b4fc27ea7a920bf14e5d92b0bf14e398a88a722c75a860c5242a88a8846a422426b9da33c1dc3552116e7182353f2821266291925650d155cc2908a8f153c5444a45b9515dd33242ad82dd5b156498eb35c1e2a78eb24222ca716f14f26a8a8a7ab65452b0eb1154acbf14f1e23e4ac9c60c1504648789724a4504a88b74851315126a524172a8a825647c9190ed48415c5049f12b45c3ba2ab983b4f1094a265644f976226ad86785b4ac4845089122c22ceb50c550bf14e0cd20c75a5656c484e307b1266ba8e18a51c718bc8ed0ed51d211213046682e47c89156551121192728544f13ac38cad8b74cd31)
(br 137
(k 8 15 0x27c8e9e205b8d22643dc8a91a5046aa723b4c10c522a6485a5410ad9763145fa721ca2da6a8ed2b218aa0a2a22a4ba5e11d5cc4e45baa626c5d8c92b260c354e34fca69395ec176c0ab61852be2fd4150c3b54b0a69ee95a420f745c5054f25650c16c32422c2b96e2a87b1393bd870c10573bcbf1431d64b872850c891de29a628e318f24d390b71de908555211ca4ba969483048e9261215645c9aa18a54494959129504b70b70e318a549511424a4a50910855a42d26094218a7884f8b72e4ed0f70ed1ee3143b8b61265d83bc4d1ec24ca597e16e958948ed0772ec9b32531)
(br 139
(k 7 13 0x15b13922a4a4ad96611d18a3ac16e7ba6241a5611d4aca187bab21eead9362524ac9995b33450c354f712a4d87b9162ad311d61366689895909b3241924d99a958be11a1155cc286989ee51c19239a664d8668a3ae6a58949470751362342f89a8e67b8574ac24cbb1471ecbf0bb18a17e7695905b4bf4cd292b62b2182334aca628a8aca967783a8c912b2b64c45f98a18a3245f93a1de5d85f84ad1d2b22a8635734c416698ab61425649b3dc77)
(br 153
(k 8 18 0x4b819a4189b17e4ba861353355b12938c2ac498eb2324f88325c4d875b2e12951d8b09768c4847584d92e56d3f0ee6b84a42dc67a3a4b84f94735c75a5653c1aa16e4fa522824684f9da2823491924224409f23472a5211a9a850d295044645b52935429e50d391295444ad211291a42fd411414651d0909362fced3041566b95b2864ac09e3692f27ea78a78ee648a58ab11d11d20d2b1c67c8aa090ad26a8b48b492154cc91da256a68b88b8ad28e8c889f4a4314648629aa3b431571252252a1a9616e7c8a389f1aa1727695f03496e8e9711f28c8769530cd4fd414c42fc668c90395694c4c0a9608352c2fc7b464262504a692ead826d9b262908504bf2ec19a548f9474ef)
(k 9 17 0x988b9454908ae0bb16cf712eb98769192520f662a9612604696613c4f84f8ee7bae60c95cd5b12e51c9b0ad8f625ca70b31210bb4543bae628ea597e2e63145f8cd0ab62c65c4d97626a2e698ab609f4654b14b136a79c60cd059a969c9ee07b52caa9e24fc3dca5a422969489a8932724845293f2ac3b42ad2956c4a43055b1562b65c8559928a9ae0f711d1ee3157d5cc1eea7973324474a796e1814553505705b33c16c2a4389ee2dc628e3077454295642425ba524e4c92a2464294d50d51195354f1193e430426cc908b35c52a523ac2951d08a9ee56c3c49d0f95441928a8f1182538a79c62961927ba520f719a4191d33d350625291294d54f0f9474b70c51212840ab1d5352e433c13690a2a6485c88a9928c87b87ba725441ccf13e4172388a14a55915408b35ca589799a948f91e24844546a8b4a52244b89511f246478ab2a3833ca3a7e14e33c3355b0cf54433c53a8e908e31d61924bc9081e4b917eac8949353345ba2a4b8ac831460a52142678d213e1522ac27cb9564305473543c433d350ab0d54a4679350cf1ee4f9723a83dd1d1822a452d292dc3dcb28a8a6a13e6694716e4e4f90ac8bf3c42a5391691ca948a8a42528a38ad88b28e7b87baca0ee0f25c83b922275151694a4c94c52b)))))
(br 164
(k 9 16 0x9891d5a451d390c6ae656cf728623231a2ea9899a4fcb48948bf09338c538c939424c9a8c91da9ca9626253cac88d2723e4f102e494936ad8c9159464354648949ae4c48e9521aa324354d71c61da38d1d5cc1266491d18612e4fa8609750c7191a9082525354f5dc6b8d3827c9b35c9f9de30c11a4d87b1563aca592e2fa19a32417ea0a62485772324d4f7026c26d8b35ca192e53d2f05f48c8d4a9ebd9412ac5f4718d709b242505c32aac5855862c9b23224cd725c758a088c9315ec26d551d60c9485692fc2fc90976a3a662422be8a898a6615629e998cf19a909315ecb182a5213ac788558eb455470c51264bd4b06b91518a38c678eb176b9a7e2b6544998a793f454678e31dc1ec2343da424cc3bd4b1762867589094b4bca748c2be4a89197e2be9a9210cd17d4fcc7866a6a33caf92e32e2cc5f8e30ee978978a997e504264a799a17553cadac63ac90a8e182484272234c52426491508b224558a89326b89a8d509112f23249b1a23a24c9794f2d435454cb551c4bc4658d3242325454f4cc4c424d1d484f746c4544c4454c1244a588aa7e0911734c4a3b1a9c8f10f72724546299a1753b49794b0ed51c56cbb5a43b4ac876ade1daa392915b2867b84f98a24cb504aab635ceb11b044893334a59de19aa195b0953ac5d424cbf0f9335314cd17)
(br 185
(br 139
(k 7 12 0x9f8ac8a53c48d93908da5ec08f91433c4565194ac988a5634498b7113262649594e44ac8c94325e5a9ee0c51d69c89a92b52d471190c93149d25e50c98897862a269f89b17e788c92b20912e41667b9821825f86b92f1ee50c2acbf3c53913928e564988f7464ed0a3a622344c89c9222723b5590a192b1b43189b09b1dcc91d62d25645c8991d67884c53930515)
(k 9 16 0x5f84fc56d1513924214a9f9c60f6a58eebb8ad897024ced25cbf14b04e57756c8a8ee59b2e0aa93f56d150649da9082d864afaa588a91931427cab35c4848a8ab1760c68c95b11553c464e351c4d427c4fcb73140c92fd1527e19290a8e13f26a136a3a2a97835d512964fc4bcac8cd146544a5a8e4e8564b712f51ccf4ac19c9c84bca38eb454a593f2a224c6792e18a5ba860f12dc2a4468ef0e32dd210aca428a89793f19c4542dd3f1151c656c97a423b897890a7e1e2484608c9454d748c52c2a2305310832a2668559aea382dcaca962951d1590a551c8ea42147565151594e41366b816cd724c45463072a9626d4f026cb3132324a9a2a5ec9594b17c1364897b192192518bb1dc4742e4d511a294354469762ac64a42979ee16e2426b91512b35cc51762b619e5b9722dd511da38c8a9820bb1c65b9154842566b9920ae1d626cb761c1da5454b2b64544d86499e4ac974fc23a4ac38d4d2b2909350c54e56f0488a8aa69c94d2be504f70b715b48c3dc2e460a3a3253914b4d54f1410931ae9f9394bd1312f12f33c48c528474e319e4b8eb097335770c90932b6768cf0c51dd5f05da423345dc12a8e9310c944ced0c94546792e05f25d2f15c4bc4544553f2a22ee7192e33866a9e03ba3a71820c5f0c11dd132560af8b55049a93944cef08ea7248c2e541262a785a8f92625449099a5b81ecc50b70bc152768559922745715b25e1922ba2a6b84e418a9caa6368a08b54942d52b0b51922945585a85f24d2f02e5392da4654f11d52c3e5510c90d52ea57d3953424c6488b13954d411392a29292b06314f26c4645f0c124c3b8c94bc9113916e56c29a8ea5e25eaf8a69514c5213dd1b))
(br 192
(br 139
(k 7 14 0x1f24649889898a3b41ca2b666a7e12e7ba522b60bf4949a9313b44d4f73c42fc136a198644c7789352ca992b4a44a4958a989344c4a89599ab789485f91350cbb0a985550c899ee9c8628ed1ee5a466a361de19214a5497e5d41e4b51312324a8989ee0b94a44d4ba9922827c99a9984cc1c539324324910489929886494225650caa83cab21227b8cd2e450c958a199256c325594a515)
(br 123
(k 7 15 0x2820f9545312424e4067946a7a7254490aa631e5bd4b14f2c256d7d3e4908ad8bbaa652d3111d464aa898a82066a626b89b17e23226d4f57d331330949414ccafa626254314f2be2a208b3253913550c50d5f15448531098864af62a8b552d1311d09b35c668aca560c933416d2b12b2d54b1512968988993350c9715324a23257d310465772be474912a69c835d534cc3252b17729a1222cd5f057d334e55353c5bca99334d51b)
(k 9 18 0x32e09499ab48bf2b2141325131152445a8a08e319224c504699da2268a9294841f2718bf256998a191b5dc9702626291556c5049199e4cd2b12350c2b6454c915b1925489c8c91da484b90ed3c5131130b5484549c65b8998c90ed2369082d45f8893b4ad8a0aa2898a0a560c9505151f22624842e4648bf4ad2911348cd715b08a9e2485130c919e4554107596e48ca5a864e416e4551318a2f66785052124aada7e2262424fc4fcc51d619ab2841ade5b8989ae23233c7caa212133ca708c8c94d49c93f13554d154ac4ac19e9f92b44c484b313f454226368ada423acb717e17e4aca70cfa62bba3617e15227ea192b1ae9084b8b72462729a9722ee15329d5b2562a62829f8988a692e959ae256a199209b35c668cba567ca66af8af8afab635cd757d4109b12ea695106babead86ba9623a5388e96e999590adadea98ad871a96bb94311b15f286909292728984855f2664552309896e09b4ccd709899a3243254b17e2b6b48498ed2b638d2146c2e42dced0ed325134fcef099a4614a8d8949531354644a5771f20bb4cc788c919e9186785faa68d94e0c957c564cf4ac8989a84c4b92a24fc998cd4a48d82e4959424c48da7214222a988668a32529589c854942899920951a51914b095284f90919134a44e4a90b53e48c93108d9723347111315219e274cd325411133c4b714b0b92564640b927d4b4a5331e245463c99a7e13f2665c8a0a2a244648a90b933478a461412fc66866aa65351b35d4f)))
(br 178
(k 9 18 0x28e758af94b44c28e628ed45c35c61a5e2ea2ea1ae97897b4a48cf10e55442268b9510c535c4ac972444a433460aea3682544c4cd13138cb717e05496e98a260ed35d2f09b2562b6678a0a2617e7685f91338c970c2a862fc4c4d70ed44d175a445c9192b141334ac895a62a3844c5f9e248c6092b0bf4a4eb4fc18f2a695895a6a50c971592a2a3851d2b4c451ca092912950d170669ae3c471a5e7b88c8b92622560b93553106d3244bd291e25044ad4312906697298a2e09f50ca094f44d692823249b22e564504a7a3254417e97a8617e9a8a0a7e1763251324613e3548c8c34ac910ad8ab4bc32451c64a324a42e5512be28eb7a5648ca311924644c8b9d68a88a94116d0d70893348aa8253c2651d3041868c88ca8ea884ad4111930cc9151147256668c33e426c30c66a2e19a56c5b8d74fc2b64b8d74bca7a521563242fc6484fcc9244508f90f2ba8559522ea4a81a5751926081e44a9f222e3247c9472a45088e9821925c99a18219251d190b91423e5510a7aeaaf8a3a827ba629983c45c8a09522f28a922324a88979354642445451d19a7c8ba8a9b1a1e29f889aa2988788a592f4742fc4bca94c43c5130bf12a44c9d0b70a932417e989820d54c5191f23684a853cf112b4c4265191c69788b94f28e464bf0d71e289922b48b691923a53c5d45f8f74c450498898aea7c85dc7b8ee2fd514cc12a2e5312822828c8c13ad1b)
(br 152
(k 8 14 0x1aa3493929a14a44c97ab2034a668e85e5213544855926a1ca2669299a998ba4d44cc3d8a597e528d55a5292a44e41ec4f8cf1d4454388ed4a416e42a3a20c4f98a2526789c9da2fc558d21ecef1d51503aa2ab4890aa21429c8559521424f9aa5c84d42ac3d8a88ea6a84f9da5c8a50d24884e4c50e55643144884e94a17e5ca6a0c51a49c91909f2e4ed075122254388691212a51d3c44a431418ab4a523495122a1151a5350999262eabc9212724543157114b26694894aa26a838c910931213bc7b06d2ac6184996e15b3dc9f3b4c105f93a1ee6a85f94a1e428539099b1a54842895079294cd023652cf728e4897e33cf13e42e2c6897894a563123b5135a428e9f87ba9aba87b89998d2d25c8ed52c19e4cd691225d51b0bb98a45c498ad94e2ec44c959192967b89992f51c232489da9c89981d4772445189a9892322d2564b91b423c488f20c54949d4540ee2dc9594229454915484c9)
(k 9 19 0x13f5a40f71c49f1dea881aa5853f266b49521321ee388a9394234264a114725612f25c77951284b92c28a85457b0a5a561ca97a7e1ca5a8a59d628e296b48b49552a26689714b3bd330aaa6627d153040d51d616e6188d4ac8da8e17b56c958564a91c6a583dd6d54c152aca8e978978f711d57ca38a39d69988a8a89294742568eada2562dc718618bb44d5911d17e565770a92521928a9ae12f152aca8e9fa4228e3ac5a42454d46c28e17297a9e8a85c5694cc186a59472461ee4a4a3972a8822aa7a6a05fa66a8a3a0f622a6a91d1694bd2914b1aaa68a6992608b6864a564cd2146429a4d51b0b54fc46ca12662b22d29a9220b51225f93314656412251d2b3dd510712364cc46c24c5dc714cd51334f902dd1349452d2b2b214b44c7ba9a0a35348d861a32495470a6a362a6899230d751c8ea422b60c55654b2a61aea394f06bab623a51d9725638c2d54f226a689f98928e53ca5aaa978296cb9ae0f747475a5625e45d590978772a24acd723256475ab623a23a979c628e52c9f98953d353c453c34d5b0f72b2294948cf4ac4ad1708d0bb2dd1311312f54c4bd5b05ba265453f2be2268b85389f99e4a453ca98a33dd2b089a5626c5d8bf1567ba9e5dc4ad4b2be2268b8ad94f1ae29c55a5ecf826c498bf15669c5ba9e45d3315426c5453312f4646b95f2960a8af6a798b2965f88cab62b69f8b0a2ea383dd4d2be4740b90c15355f3dc57c57cf72d2a9a9e0b352d2f15314f52c5b8a58eebb91705f95f1723343195353ca5a8e29e4bc29a4bca99222fc559213dc5f41ed4b51cd746c4ac4cd1728e44cc308d94b266236af96e14b44cd70ed2662ed1711d29c52c3353315f53d473bd39)))))))
(br 164
(br 73
(k 9 18 0x15f304a29ee8e94153c4e4474a28cd3dc56c3dc9b14e9082fc9b15656c9092935c1567b8cd12e8da5e1352beb1829c66a3aa78609ae324f717e3b49486bab626218a669c614e16638c7ca3a35d4f4bd4b0629ae3348da8e177334335211761ee3349b28aa18bb8949ae0d74853128a46c3b47b8e32a2296948f94753f05f8a78c555c7c99a19c8e827e55d1d22a28c911dc11528cc91e2544668ad98222a4fd2918a19a549ae2964c48a87ca8a2428e94e9188d9d6064a9e2fccd0f929c19a7b92f28e2fc4c54f26c3344b8a71227794504d54f29ceb06091913622a9494e3e4304c919a10a314314cd0cd324a913f2ac3046697e6ba660e34744744d9ee2544c44cc9b2fc3154b0608c90c51924d8954c4a5ac61154c55905f1f213671a8a23a3e85a8a91221229c87c9322841023149496612e718a197f2d21dcbf30426c4d4bf324cd1291662544d8c90a94bc1826299a19a5585597e6b8668599821353355b3ad17)
(br 52
(k 9 20 0x8a8ab1f22a438c548f722a24a4e4a698a0ee22a71942648b30c527c12f3c4c51291751ee6a9821da3145497e156236539590a922a90992252254788f90b3284538548409e26299e4d8948b5046a425f89ca322447c82cc4d88b3b45384d88938cb2872a526085f87b871891304949661825389c84fa624a4a93151d0990812ac8e8b691d4844cd25097394428b51322849a95645490820cc11532849f12326e67a5215633c4c8890ab2fcf906782e9653949a8952a4608254152729227187192e224bf324cd04c97e3b466829cc11126a846c304a72524c82651b2ccc512327ceb04697e3546681ee54845a324f88d3142725a5190c5244990bf3e44842a4f71324d44685a89b314334315332422247b93e24294890a2a60848418a5f92114e9288b1213dca90892ac6691509b116609926b8949151331dc3046494527e454949352321daaf92e0599da4cc779294bc4bce312f35d4b0cf50c2529084646b9569982ad334fc484a151c14294935192121284ed18a0f92d5194dc56c51ce31ae8d811a7898a16a7c8719423344e4669920894bcc125214530478a2a8b98623628e1aa5f8c91f299853d3306aa8e90a5e1ca0e5225214a45045046aa421e515051c9b4fc4bc3c55911a1824c8c91ac11525222c811324e49f142668538f26288d8aca7e2369b9332462b6125266a1897ab623a8d9364652108f1664dccd33c4cc1ad170551821e42253f4bc5155903bc99304788a92fced08c8bf1361362255914e33c4c89611a5646a8aca4233c390cd27c28a8d82ccab4dc1566b9451aa998cf13eb585a89b9312821526b86aa3a465211253343e460a8a2364a5152043c460845a8a28a454bd91a13e5a84d88c93e998993b42acc93dcb9)
(br 66
(k 9 20 0x3547c972ac94f159464a286aa622626b8152ac8b927e5aca59ca182a285489b48476a3a04fa421214fcc33546688c9323c45d49f9590c1394252608a10d5564668d7484788ba0f119aa583548eb1a03cafa504b90b947460af2908564e318a56d3f15519a949021f2a281aa8e8d7484788608a130ced4bc286464b94846686a9574c4b494f1ae978f12c6116a89150e32e69f8eb51c55c3b4f126e25ea287b8ed4c4948948609da7586a89917309b56cf70c52fc152989c651c5d8a08f12243c4ed2529f8608264f72e492a2a8b89083acc111a0c119e90a3a2e83345d3e419e3dc8aa8219e30cf907baa238d1d0548b95e4488eb1216345a898aa2454d520419a5a4679155047c91d26430c6683353753c2e4baa5e19ab68eb242a3a3619a2423dcd50cd30c504504c129a1d64c5291742d67892125253c8d0619455ac174cd1762d4f908a9555044644c4669190cd53cb913f3ac54a520c1232be9321822fa5c85ca326a8668f128a544949f240829c990b918a334a317619a2e4cf028c9919a9b8e31f21f24b9862862c64c5371ae3ac58d190f72ea3354f2042e48d1150c1504b29191861822ca5c9aa5f85c9510d52a41826aa322fa5044a519264252a791a55a8e14213e25c46890986608991472a42a46289935ced4cc3b46686695626216a7c8cd2446784c84c94e17e8a8810812ec224558bb11528c909aa132628cf2e426e5585a8c118a5383b8b92fca189f3ac1728e91a077a66314d50a34547687587b27c132538ed2ac3c48d35d23)
(k 9 15 0x1364089a9721524842a42e51d1e28e933314a29ee2628a94d3043c4544c117218275a6a4093e08a982334519022e4c306189a972254f117e2a48e82ec7b91d27cc108e9869091a19a30c679f205f8f74c448c98a2a5c87b92f1529c89888e8ba1543687d11a2548aa422727c84e44c57112f5045d0e31754c43dd1512f484810812a259537062a2e4dc30d2f23a9a8909151c6919826a88c838cc11ca8c9393dca8a3a182182999d625e28cc30a93344dc18a60a6a19aa086687d204b90474c51ae8c8b948c2a472ab23e4990c50812ec22a9a919136314a30b92642e48d11530422e6687192214622cd711a5489088a9231369894e648408f90813545584d82989b1c6558813244a47c9210bb2cc6093e15927c1dc5707713622aac8f61463dd1526c3c95116a4084d932234648f74cc3c92927e4dc26651864959455230f71928da9e13623464a425c86289f91b2964848aa621c63149513326e51890894a7e4555930c13230d3513327e18a2d49914f1828aa524844d45d0ab08f3dc2ac549c60ef38cc312522a2549a87f33cc93341122d4629aa30c4a4993aca1))))
(br 80
(br 185
(k 9 16 0xb4a2626435425e53cb93249a87b94a1921927b8a9a6e2aea689596e27e9a862a2e8981462ba2a0da8a9922d4629321322e81dc8ba6a348a53353912b22e48c929153ac18625e25e7b97222a324a38e345c24a5c92f22e9b85c89b99e454324f744c4dc718bb1ee51ca88cd345395644e40ee1367b972226619aa22a30c4fc8a93744c44cf73244ac0b75353f44ced0899ee2267694a22a564cd07726e2eceb48425e9a8768a5851a6a1374d471a5e484c30f71864c897936ac87b93553c30c30d2129418aac8608c31511725288b8a516e564c55344fc618b48c11869b9da265130ed062a26a69592724848a9d6788619f20d21824553506789b18a3a8691025c8669524e42a24bd3913952c54921534544394a50a89ca9c92122aac84d515051a2a22a7bab20a32e5691154e43148a9513042e44985c9ee2a5213544bca694b27e4d49d1754e4244729693155b1391133dd8d1232563dd470ab9362a6af8aba6a51c4ac4da2e176a1a2a2f62f69f8a31132564545b9475a458c8d9eeb280ee4da2a909921ee2ae678e318d18d56d3906193aa384891b146b29f2122274368c52d209b0fe2dcf711325626cc312b34c1a4ac98a7882e4c505d354428898f25447b9153042b24bcc31829085c89b182484c93b531)
(br 192
(k 9 16 0x4e44a4f713510246c91a9622a394c91e23e448c9a828d2353c3dc9b1650c94a44f855a6a09f4a4811f23b52b56416e2724a833d3728c2529fa4295894a662524cc4e49545cc30628f753c1ee9c8f10b54a44ad2108530c3951712148d592944cc1a4c516e78853d331da5c8c32a23954b14d095a6638d4b4e445d150c314a2a66a94d48406292264aa61925489b1430851aaa99f21929a84d8a7aa65c8a8a527ba621a212333c5a8c51234d42a2928c50a918ab086790a408409260812a45d08122e558429869486889ca525282b255a2a1392ad352424a42ca4a95211738c949866499a03146b52c4aca32e428c28ced14a788950c326e9084f8b9242668d13ac26e788ed0b94c42aea6a421534848a9aa1262dd390f11da8b8468d548c2ae6a867a6e4e478ab20b74e45448aa629a856cb2a6246c4c54d13145c91854a6a152668c68e556457c53d352468a85b9370bb1372dc54aa6152a6a426482d4628b7186a59510931ee2dc9b8c31929c8648c396e25d151570d54dd214a513)
(k 9 18 0x1aab4866b122a53103548dad29888d1326089f8c1097a3627e899ca2564fd330e319e46ccd11b2567b84a8b705c8e23689a8ee28e4da2a648325473257d4545a5631ee6344ac4d5155d4324cd1ca1472e5510b927e9b9234c4a5ab20f75440c334c628da544cd07b9820cd3044fd4b1d644d6927c1b49f8971862d219236a628a8668c69ee4589885ca96334a94a429430c44c30ced1a449424a8991252ad214a9887695214d44c2947711353c14ac4a625c8919155644c86187193229626e519729a9e20bb1332e44c54f15930cf13e445c9194303dd2933c455212a22ac7684d9922721e23598a9580d53dc5652326694aa24bc154f153c56426ca79eeb181fd3905d992728790bb192545211350c52946a86a9820a73944ad692722b25a5153247c9220c3ad225c55a5e22a908baa660c54bd170999474844ad2f57c45c949ee1ee9b936077246519210a614a29e678f225e28c9b1373dc26c9c85d49c99e3c8998ed252a588a8d50d5314a314d48452cf74acb94c418a2ac5c85cab24c9312421721022e46084098a4f8b30b313625c2cd3733c27c9301b47f2645495609f3045d07783fa562e2a793e22a1069a966152558d29482cc90a525284c4cf06792a5488b89b26e2724a498a56559926685c8c50f703f982769662523b4a503b9821292cc529a22a45a8c5136498768a52ec24c4c92e1821551aa608b54a41d4b90909aa7184a44d9822e4ed1311820b929a768a53c43048aa52628768949a229e629764f85d89b8a31dcc909581f55514a9491523410c29aaf89726e48c732964f8958f71c652d5313113f3256503ba464dcbb2dd130539154e48982dd2b45c9183d89315627c408b74c445c4b84704d99a52c9f05498253852cc12dd293ad57)))
(br 73
(br 185
(k 9 19 0x18a0be60a2a3247c8a9156182718609ae22a3e4b30ab1365fa621aa1822a4d72b29082ecc9242a282ccf72941568a99a0ed2d46687b8cd2cc3dcbb17e5942eccf13131419a7b9c68e84886285f8f62acd70910a89566baae0f12453109151c18a22c3c4bb1dca515118a33c305153342ec668d72dd23163090936334b725e15f4e44fc2dce3484a5856cb313625d2f12f53d7704c4b323abb8668af9652a2988544c14754f24205593609153ca9232598e34bcf746c16e8d891a7e246a7866aae51ceb09112f0a52fc2cc5f9ee1f4370b317e2ac5b8be0d23b42fcc91412a43446494a0bf3dcf926c58c4e4699ee2dc548ed0bf08938cb289c9da608d11193151d11b13923a50c564c6a627b87caca56c4d4988f951c4e4c504c9828a99a0b73c4504c50c9454505310ed29614a2a455a5e3353928e6b88c862ab618a6b8cd22a75a2e1c633445c5b8f705ba465d87b8b72fcd104d96e4c8678bf1571ee518335311574e4b71231ee2dcbb1230b74fd213242fc2d49b0d12dc548549232ec6b8b48a0a4629a9888ba72629e209a99a4f8b51172fc1362a53f2ae4d415d232ec4747688ea6211a4753913145c4fd231512629a857c9c9364d4918b4a6235c3dccd504b70bb17e35d2f30513)
(br 171
(k 9 17 0x911de9895b05f26c8e8cd05f35cab18b0cd1ae4655b25c3bd5f0ab1de26c454bb2fc2fc1ca8e87c94a5981821dcb33dcd70c129e4f83b898860a3a334304d72cc5faf6a585b4cd0b726c62c4da3a2ec156474bf14e15123a5f8ab4c57f09b29c4f93f14b1dd1d14a1067789c93109b4a4a58f93354f182608d6a59a30b762c5f82a4c593e53c9b0c90bf0be5b9562961524d8ee12e16cef35c334252669ae758ba8304eb26225266a960a713cab0d725c77ab69985049f9364745d94b50c0f92fc5285da861927795b4c41c64b87c96b2fc262bf95652c2fc7c8d150c52d5b33416c09cb16b18be3bc999562521e23046482fac60373957b2d6988a1a8a5f855ab64d8a585fc3dd8b2d65594317752c3e4bb2fc0372fc3bb164da3a19a75a2e17652c528485774c417e5148aad652d4f07294a718a892128aad815cb314f0c127e949312427182cd4f2dc2dca78bf50ccd0b73ac3e43b8548c11d64f88a9662da3ad3f0c11f24fc98a9e6ba460972d4628bb0cd2dc47453ca1a525044a4eb1692825acbf1452422529c89ca2e5054b1414bc4a4718b72a2a687b92122a3b55f14522a1122a52126216d4848aa52918768a0a2a25e9492e608948f7098a525f82dd310b738d4b25e2964fd5f1512522dc71a462524b9a207713125eb48d22345651d11d4e40d2314910e25282d5411da4845451d27218a5291216e5489194123a25c993c450428cf72724542965ba4225e45cbb12129a5144fd6114156498a4612e2dc778a0a2e4bd2932513)
(k 8 15 0x609590a52a438cf158d314fc5655b13f50d350cd28a7c860a2a1e235d4b13513150d19050c98ad29f8eb22a9484a4649362fd3112935d3f29e14b38c6b94f4743c54506b97e262608bb0c9335154bc3440973dd4b4a47894f27e0c90c92dc3dcd112e9f82a4b717e2ed174c42fc6b8974bd131451e21e251c94b1228ea894b0a7943226c4a7e22616e45ca39ca3ad3148c19a3242b6af8ada7e5b8464b72acd715b29c35c9706b09f8ab1ad7f2fc16e668a5a3a04fcb74746b2fc5d88e936a185157f18b2da50452d192a26b8eb51c4654f0a533e50c2fc648f90bf51d7505597e6b87cab61472fca30c917e3e54f0f90713245f8d10c9304cd0b709b2fc648648c115255826d9b53cf74c53309b1f23c48c87184da2e3dd3123a5fc56ca70a3b1e2628b84da7e5f83e4b48c94c48c845a8231e9789885b9f29fa9e12a7587b8a08f129e5b92f44d1b)))
(br 171
(br 59
(br 153
(k 8 15 0x1351352ca19a7c89b29aa787c9212941a43345c8bca9a4096514d22a2429185da2e22e2fd41324324668679522ecf94c43247b891a9e2fc27c5f99a1725d89194ab182d8afa562a40d65c92e1023249b14a25612356ca5862a563349f192518bf13129e56c4654b2422629596e6b82dc5f87b314314a30c52344e43347b9365492b296628262628792049a97219a5b93e17e3145b94a1522e44e48c93116e484a89822944dcd10732fca70a793e2dcbb0b916e2eccf47411d06b264c52dc26c2dc789392a24c94e2324d42fc99274544789392342e426a539824f8bb0cd294eb)
(k 9 17 0xa7a5e4d44e53713714a102acaa22a22391712105d0f25644e8a314a3555148c5f89f889aa24bd6512b13f5443553914b45c9784c456cd727c529e226248c18298a56b298a28a2b606b5949ca5648cc51212564e55129c15b33426d654ac514ad9392824fc47537484242ada5e6789c93f24213f25e529215143241e2c19392b652a2e1174c49b0549aa3c45b85b85b9366085b97e1765289f89896e16e9c844a4264a2614a2264acc9242669c62321722dc758bf0c518213e23442972408cf05ca5e0f63ad23265410f11d619a4c86686689d1463a8ac8cd2644684c97e5ca6a18244c25e9894113144c28d392e42265c8d7262909aa2725142825ca2e22e504cd29e2569f80e65197e25cad89b05c97e5385f8b91365da5e16e6b8a294148c2dc5f8bb0b723513325150b32b62be56c08d2cc33182b993617d56cc593e29c38cbb052ab22ca3149b1e230490b162b25d9350bb54d1d0c12423e56b0b305da620750e662a3a4f8b599e3251911956d3712f097a3a598bf0b327d4b0a911d3046684c852a5e6286091a0a32e4609aa0812e4304564b92cc464548b90b9564c527c29c29d2f3245f82049f0b928c598ae15909b294409722a46482e4a509d3e44c89b9525999e95812ca911d2cc4ac4ac3d97e5cca52b6262262bf89aab65d83984185b2b64d93e8b84749f14107d544474992041fc68ab21821025c8bb3542a2a691d1e2172a088a9514e48d0989a23343349b07b2fc5d94a0bb2a4c944cf7))
(br 124
(k 7 11 0x9d35cf10b94fc2e4b509994635d5113f51416e6787f055a664a49d33414e4c4f10b72944fa5633d451592620730be52a8aa885c9312444c49483f83996e53c5d5314accd0b30a799a1cc5285b972958a7474152544b935cf7)
(br 120
(k 8 13 0x5497105d17eac8678ac9ee5c94a16517e5282fc9d5646902958953427d591d4564810753dc4e8cf27eac93322a2464ad512aa4c85c84551308d2e49898216e1ee4c9a21ee2642ad152fc204ac8b931426ccf50413228c4f8b744c98827c2a49b44c4fceb11a6285494a0a94accf04c49f2a26289096e6b9da1da1ee5c82a84ba7e39417954d3309b4fc4c51709b4dc152558a54acf72fc10226427d193dc3dc8996e12e514a89313b4c10a507b9664d8b733d1d)
(br 104
(k 7 13 0x14548c99aa24c49084ccb7066a664c8bb12133d4105719e13e274cd0a893f5653f1021f44da9e16eaa9320c12045ca622342dc39521132898669d694833c53833d21564204f72e45a42625d8f7485131333acd50e51315448b92325e2629f83dd2b26256545266131564a38a299e1eea69334844bc0831fc5b99a7b86344c88b15116c1fc833dce509781eccd1fcbf09b2dd3316d484334eb4a4a5)
(k 9 18 0x75a5205b8a52fc3dccf4a4a68459aa5d5310cf2d2a083b51d14d44c23a40aaa1da35467ab217e9486aa629087292208b48497a8a2a217e355410f72dca687b86296e3551d04cce55943943dd5114e31454416ebaad29985299e8e852a9a0e54545594523a33d4109b1de16612e40a2a22c549aa9888d08e97e2b22b24591d3542ac394a314e8a889055a8214e2fcd53dc29426cd52ec2fa26eac93623a4494133d2116910214a14eb49812aa5f8c5204e505f9028a841066a623085a5311ca3883353f115274458f707b96e09b2acbf395410810c50ea133634aa9652fcb70bb14e2287b0b7234334cf1331ee528d55444746691312b354554b697e90a525c839440826e7bb0e1373dcab2b6a88778e5286309725c45442e54123a3ac23a998ac8bf1eea09375ac1ca8e8eb4a45054507b9023ca324c81e5690f72a45a4266c696509b3b4544f7474a696e0a71763b4b894d22a4095605faa2c491508b1c65440d25fa66b49aa13145c8994522a2269b85482fcb72e44a8cd48c394a284c9721ee66a5ea0898835c768f20ed1a51319ab489891d2a423a4acb71aa2ec474a72e41452dc8e9da44a4211615690859aa2485372dc988a72868e9152662d24bc8e97e2a24c4f70204f74c54f26c48c132729511027b85f87b1e453c7bb061563dd4b08117e978554b72da9097217e2344742cd152dc3b47b1693541cc9f44c07b8fe15c458973944e9561664f82b8aa9651ac2fc448fe274b71331322664f98a66816ea59135a418a66a6675a520264b95f5410a0a625145d06b252b294d0395292acb489493e2d25149482fd2b544811652d25143dd512651d03d97e254a586ba423acd5464c1)))))
(k 9 20 0x7ba2a16e4556b0b73945484fd2b2664dca7aa248cb913f0cd08d18aa58a79453dc76a562560b946ccd4dc3347ba2e4545142dcd71223ac66a4617218a66a5e0cd2569b91729e23a4ac4749b29e7b82dca5a3a53c7597e4bc91a5260959091a6610626c9989f9d6b482a49991b5a42946913f0a54cc1142ac693dc30c5f8ea728d52e433ccd15907722628cd50692dd150bb25e4cc7ba8a2d21895d4a925230c17491a3a0f71a4b71693b4c10ac9510750725587b06aab26197227c768a50ed1a4914c45040692a5291aa264a0a6629a8d830d410771225c8a794128e98a2a2522fc51c4c98617e538bb0991165584c96e18a4f85c9aaa887b8a58a58afaa253d334749787ba6251ca6875a8217225e8a8eb354c103dd2b26e48d1d2b2256256b5a82a2a322520b72642a24c88d2e42dd1326216e2e46694a7b84c91925e4c4918504f725e46a8a0cf1aa5c8cd0b9264264a51415642a53104b9724c5291293ad3f05145ba825c85d9d6294355190971d62dd290f70ea252528cd4c5333441322dc558a552c51ca312a2a20960ab34c294d1514564d519e51c50408aa2a621362944c9a25b97228a5d9ee2825145d9520ac972172a399e27c2560724d8a30d25c89911d25644929131274b703ba660fe7b94a15916e7b85caa217294956669f209d146294d71313dc5144c51723648ca58a194f2dc528a795614a8d86ba8e7b835a96999152e42625c9450f7474ac99e05c91d26c6b9373dcc10eb1363046792a0564f7266234b926c2b25c82794a538a313e2ac294d74bc4dc6885297289844c9f19e0a32243dcb92b25b98a0d728c18a3b85287735ca18e34bc38c264b71da17262a266183dd1d0b711d2362367b94a998295534dc14ab48c4a624651705b8a54cc990a5132ac8a78e314b2f6ac8c54bc3ac5292551c4547ba82112264264a904da66558c314a4c4ed2fcf1)))))))))
(br 137
(br 120
(br 114
(br 82
(k 8 20 0xa316524e71871aa21c64984492d1ee3d91d2625481eca9112418225292a2274588f718c4a493094aa22a2988fe2a2af897a860aba861ee96a5224c589365f84a49c9652fc4a47b1360bf0f63e89b474b50a913b07f1ec11b4a47b2a4a197e8f82c4f72a227431e7b9574a4b30e309d08faa28e95928626cbf04d97e9c9212e42620f755d292762744a43fa3e5987b92927c1fcad165050c8555c9d8a8a5a9491d1292720f6a8a3e5f82753123a146719726883d83b8671c41743890e152af84395726c55c7f13945c24d430a92f41ec5ea6e5d8478a191712e49cada522523f85c8a8a52252939391514745152d38c25c3393a25e45ca19370ce0fe26c472ecc3)
(br 145
(k 7 12 0xc507d1822bc2debc93155ca793727c4698a94827c1f4b330424ca90c12d41d4b94742bc244122458458f65798a2e41521fd1f2ec598a32c40f62c471883126608ad0f715a599320911dcf708e23c2be7b8ee4c42623d89355c2ca4788323e8b95e1fc0fe6295b12622e1ece31274543143e87b3dc9f07b9721228c89911924c1fd5915a2c4989661462844f88b9212ae578a92ecbd)
(br 46
(k 9 15 0x449690589122a5712321325e48ca3a2f415a2d49f18a2fc58a5218250c4684d8c52c42c45451d5a4474989522768c812e8e9824c8438b88b355c4ec27d5710e10e97af628a56ca694b2868b84ecc123222ea192e9489d91729a1f4bd24c22a58826c9f0b110657962589361f45148d304314931a211724cbf4a428a6086912230c990991654e40d6b29525e84f83052d2c4468d10b128a628af9862325e94d5c430430c50c9b2bc5483f8931625984f8b334424c50cb122e4ac5497e8ead62720c12bd1d125534594c0a521822522ec628912bc42894a9a0ee58aae1822cc5d8ab93e08d55c8c98616262a760af4a45a8a18bf95e8e84088d314224bb0c52c49304f92f2ca45d192f57d03f9822441361825aa3a2526888e9524984a8a92ec30426cbf2045e425a474a9304b105789b3043dcb326411d0fe589192642c51517615e5a9861622622c4a90ea1522c48131427c5184c9ee0fa2864ca2a146408bb18a1025888c95222a4f44986c4e329a4f5311623dc912f559)
(k 9 15 0x7516a3a95e719823dc28cd113a4c88a87ba3a23a7193e2ec348c50910971227b82ccf72141467b8fa20c1ac518ea0b620c5f8a315127ce30a33141f4bb2f41d4464991a22a5290314a11a44c84d8da5882f65fb0e04d90e2ed8729a9f812e8e9214ec25d2f1874a51f2be0ae2ec57c2c4bf4bca582d8bf0ee22a8e8b14ec224418775343045d85897e264870b309b21c4fa5216617a4f8468a94fc9755c23447c991621662ae609434a43053b07d2b24645488c9225e8a682da3a4a4bb11913631e9497e7b820c9b1291f42322f8468b13142c48b0832f4af0772ec286948bd1c61c65897e8b9261362a45081acc11365684b49f0c11f42c49490e5d83045a52522a4c48c826d2d2769493e6285497a08c9ee2a28a97a4a4588871765185184992926c48826c628969525884d8a9474870c11792c5590a907d464bd2fc56494827c28c5b0d29491d55c2b4770c50ee58828c45cbb26c4f8c515a2652d11915a264bd30c81))))
(br 139
(br 150
(k 9 14 0x1572be29a9b89b96309f55c23c4fab657d451890bb31475a7e27e55cafa8210e20c5d85f2dc0ea8c8ed16d4a4464d90a2a3213a6c8b2ab25b83b5191ee36454abe25217e21ca913a4c8a908336494875a825b8a0854ab226e948528b7364c50c314d2e2ab95913216e565374657f0d40ab976c48c6a96548acab63126c822cd92b626e364ad850a465d8ab95b47cb70a90a91766c8b10a93dd5f05f8bd3dc2ca588bd38c2ae7196e36455c5f845a9649a323b8af9166c86c9761623644098a1613648906c9452b6b09322724d8a6a52075aae2465d86cabe2ca3b47ba965bb120b298a9c861a522656d1572ca584595390f71da4a44ea9628a5955b09b15a24c4ea9a8c8c20c338cad835c5f883136768508e35ac22c5d8d928aac87194a5482a4b69310a91b2b894a2e62da988d909f205593141da54abe08b57c4d8af9761c647c7b8af976c496ea98598ac8ac9da26c6cb061650ac9da5498a2144e8619b2358628bd14527c5b89f93617a579ee2da2dab1a5238d27)
(br 146
(k 7 12 0x988f71420a1594c51769f85dad218a2fc852421721165ba96514ed0b48d127250a521ee284770bf1ee5bcad83dcbf2a46649c89cae26285f85fa7e5d8a58a94a4af05d95b2a4b48aa92150c4fd410b317e28658cbb129315451434e422c5d96e8f82a4b11652964a4345392422a656cafa8a152b094a08130c54a821662eced0eb2be50c2a47b8459453b46152952c62c7594b54c2c635835a7e5155b0af94a284bb2dcd9)
(br 142
(k 8 18 0x17f305571ae2fc2bc35c4dc6b88b1ac68a86b2842a625b8b298614352cb19666c822cc315e2cc9f8948bf24c4db0605c8d62526baca2caaa9120b314a2d45c8c33644a4932aa1b26b89b5bc2ccb2861a522f426caf12924cb11292ca1b2a28b2aae4fc4c55f17e5d824c7d1654c4aa9c62962629f8989b20d955d4513f14535c5f92676815e2cd4b2aa26d2b059a56a28a0a421769f824c5d8b91668c8b096e9c8295572ca4e43653f4c4f70a2aae4bc9b9390ac9165942ecb711a9f83ad3f272b682ed450ac9169f96b50d1f)
(k 9 14 0xaba9630a9c92714315914a9c85fa96b28b4a3eaa850d2727214a24cc295952c52c9c9422aec085482cb0a57a9a08b61c958ce96356c2dab19435945b45daae09761c56cb19762fd1f08d0aa95250c5ba3e1525c42cd1f214c109b0d12dc938688935b45b408d2dcd150d650b7364f75143dc504ac9654fcb485e9722ae9487b8b29574a54d0a697a29a7b91f4e42ae7b8e30f74a42fcc51650b72046292604594a5488108b2dd1f0b28599a2528952826c8294b716356c4fc294a92fa47da9093624364b90e34e4bd5142545f8bd594564c50d95f53f05ca7eaa8a1a4e17aa6825c5b89f2f494969514ed4c414ac689c8ea22438cb10bb1c6b78a1a520a14e4548b91122b647c579620e2294548891022725889c9aa7b8458a195e14aaba52aa82dd1f15b0b736447c2b2afab65da7e1b22f48b030cd94fc3657538c9481ec5ec6a936ab8acab647c2dc8b09b1432f45b97616e56cd93dd4514b0bf4fc49ca18a92f42f54d12711ac28949aa29a5857505b9b22fc50c6c97a56454caca3ea29da90862871862aca13e1ec315393dc4e4bb07509315e4e4c52c43dcb52f42f47b9022ca55ca5a52252314d50ac94d55c302629aa09a11e7182fce32c43dcbb1651653dcc503d972ad97a0b28ee5e8b124c2a42a49330a1ee24c81165605290931621653dc5948b2f4d951424ea182bcc52ae2ae15e2454b2f4498a59aa4854d3b519))))
(br 144
(br 159
(k 8 15 0xd908712e294c31662f412ebe95907b91626e5daa617655d230d75354307726e2ae5988f2861d66b8468d91da5649708d1727babe2be21c49827ce30772ecadaae4dc0d26a8af97e364f726c1aa1763dd1d294a69410e31b21b259a4617e1066a8b097a234b49da0813543b47193e2f450cb15643dc4b8529a20ee5e8d724ca90aaa823b4a59610bd564af85794b48c2f49ea9a1168fa4e08f9123648127a5341b2528d229a504751791453645293d234a195522425c45af22a45c4d91155649c8ac95722a50845972534b11572be5a4618549b21d62d5532765644ecbf17676835d7917e22a718bcb562be454abb2e08115222cd92ec35c599432627682ccb14f422c5d9ee8e8768b095255416a5783b94a6c84ba7a27a5353911d2e42e5152f4b7)
(br 147
(k 7 10 0x5e8d59da17a8f8e316b3b46c8ae296116619c64548f95e1da24a2828a9552bc22d1f2bec38bd454bd23ea0847c752bca68578a93b43b45e93d22c55ca685789b54ce35d5592dd4527a15f2f54d095aa6a08ac9414dc47d4308b11f2cc2f46b08b2bd6b0d926cf70c311f22d29)
(k 9 18 0x1730a0aa622aa18578b79169db0e17a8d8578ad87f0d626c4b4bf3b42fc931830b356c5059715b1dc0d6458b34f4504a99366c88d89ea62554a19452ec2bc2bd3b454b711d03995e768549161863b4a08930af1412864ec8b2dcd90529b21da54a5a2322a4399626b85e8ac8a1454ad93d0893b45c9190931362f65b89d89b1ccd90bb25265c3b4588a9a522cc1acb72a44a44745296e5189e8549b2af85d9361362a65da8617a27a6a876ab28ca5a1aa176464b311a1862e49f09f26c2ec4d96e09512e8c89c91a1765b97a12a2762dca50bb3541aa76aea38c3b4850d54a4a92bd570d70d756cac82bca1a82ab857843ab29d855ca9286a9822d4117b54c25d3b17555cb747c4641426c96e26c4f85e9c617a30d5f0b313e2f4409da28613e8c89b0b72a4294555291da44a5a17a2cc5d82ec572344f827cc31764d850c5713e4a4a92b213e8c848d3d17525a4eced57c25a514ac9da23a9e8b12824a46ad3b13d2f48f96e458a585e55f50452d3b46d370d50a34ec5b8b30ec20c6b11c4ec418f612b20c9b0b916c54c2e49b2822dd7309d952354464bd0bd1fc5b48d0af50c5ecb748c5cc5b84c5232a48c89b2862ccbb09da862a44ecb72fc60423a3553d18150d232ae13162450579172365530bb1ac4d85cd4125a8d82dc470892fc5e4ad9612a42a4459ae17eac86351d11a3ba76af85e8ab93617a9c93b13d2a64ed5f16129a564a99292aa5489c93d46455ca6859a46116a98498b09169d8598630d626d5f50d6f05c96b2b64ec5f8bb50c5b49692526214a948a9a765482cd41098916a98a9a7655cb747c55c11a6c8b957c2945892911a5482e4ac95f22c9d8bf08d2ed430a91762e44693e17e5049494326c4f5194dcf7)))
(br 149
(br 64
(k 8 15 0x252252aa89fa2a2522d54d093a9a92813e2fd151c65455705898217e2a4f72cc55c3f8b1146618ee18617e17e598948a6a326892926c3a8549da13e398e30d66088a986ab84f83f9662fc6198a428ab82cc25cbf55c16cd718613a51ab611945455d2915909f28a948ed0b3475515bc454a89c614613ea89ee9d84d8d11271666084c98610e55c9398a23a3544f8a698a14661a3215b30415cbf2a52d15124e0fe5185098a0f724428c950912cc4583e92e8c88c88c92e6183dc5147f454308ed2643dca92f40fc2b81f4bd159244948a52cc2949b1623146b89294107f4748c92d11a0ae9492f30cd9)
(k 9 21 0x16a2e4508d91aa1aa6886910e314354548e31293146893e0da2323149bae26185148cae22a4b115715f4542a29ba322a44dcc50e349c13e3e8518d6232598628e610a5783e97e7b88e9310ab8fe8a8a89b24b97a16622c2be4c49caa24b4929b22b662869c9725e0c536455cd11fd2903f8448d15c41fd593649c8ab855d4525c6b8b6a6e9486ca5a0ce1b25152924a62ade10e2529b89707d23421cc524e718a692d0c50bf4c5590a9ae22a6688bd4e41cc9895112d2a445a7629a355250a69a223452ca94a42f44ec949522351d3dca50b106ca2a4e48c94d5c4a8a8a9c8c512e2a54d2a65549e9150c54c4bd1151ee6a8989395042a42c51911938cb493d22a17130cd94742cc25c548bf55c4e53713722c354d14a45443645145aaa2354355290a8a5262aae25a5442de718c5464304a8a529b89e89e98a9383b8ab92e0995448c97a0772f4950ab93e439274542324c8a91a22fc1d4d518a152284b107d12225c8a97a7bab223a1a218a2ae3f89b1ee8a927564448588895a4315251274c44947ba722b229e56c2a28a8c528aaba763dc28a58a9a8c89d8ab98a22c2c462966345295f41525f8b5151224544b10a33642fce30d930c2a42a529262254c51391b21fc6297a528ba0719152f49f15717a98825a3baae4dca10c121c2ae608b91526b83dc29a5e8a125acb84729e2329b8399ae4f88731418a438629573dc254319ae12a3dc770f72a418a7b9161ee5e95e2de17a7b88d0ae1724f857c7713e15c5496213e6284dcbd1fcb348c22c22cb312a464a88548b31573542a49498a0b355c4f9313045c4c3214304464b10c52cc2945484d9321365887190e5f88c9869683e8450b212730c468da2a452c9f9270a94b44fd1506d4c49f12a5085888d08b1121712cc5930c4a8a936420c2a49f0abab2988938fe24e28c5f8acaa28a85647f25c29a7b88b14d5444ed1509f4b5192f4ed))
(br 159
(br 142
(k 8 13 0xc11724682548d2be102265511c43dc3dd5708b4dc9b04b89b1ac588608bf24c1722c4569b29e84d9ee12e8f96e09b0989368a8ab9552e6a89822963b42e4bb26e618599691725e48d0f70b73b42dc40aa21512c4469d66b93e2722646c8294d92362ec364eb2dc4e45984b9b2468918b70b712eac8598b7234b905ba9617e7585b976a197a0ee21c7193d0e316a24cb70930b716a4d84393229426c5b8a52ccd914317e14522c5d96e2764ba3e6885b96928a2149285b89316454c9885bab2a18bc9692824683ac1ac92976438b28a54ec2464382aa6c916bd8970d64ecb70b709122c9347c5d8b15049889daf2594ac8d906b166a589293616e234ac9167b85784488315a5b8b316a10e25cbf0ad17e5d8235251255044957916a5c9593b4a9)
(k 9 16 0xa902942f5592ecc531250c2ecb707d0b75642484d88716ca96ac3dcb695f18a9d85642dca92ec5055b15922c2f26295f2b216ec4a76a285d9270bd314514528812dc4d85948b1766885e82dd610bb62423d3b12f2a6b894a2c27684c9592c4a09526c854c7696616ea081da458932dc3b93724e5e85b8ac9da4f9d60bd24c4b89b12a2a23144d93e2041c6a29522ca348b712d564a931228a6897d0b29c656c8f88fab228aa897a28a4087b97927a47c2ed7d3542a2cc822cb928a5e8599b20d25649510276aa617a0772a4564bd5942ae549aa18a7685eaa29d86c97d0d5165555590a917a4982dca92f22f247d5920422c6285b97a2044a865c9f49ced505310bb16e4e4c28488691da169314891b448c5b8ed1641b4c2972286b490e5c4a55949194d2821766a88d09f09f3145d85d8569ae5b8bf3b4a90972822e228418a56d455e4a926223e1522fd3b5a46c9512042044b88b3b4b72e20ed5048d096a825c4b10ed29449cd518157c2bc96a9a12e2b65ba760ee2dd232cc2462a4d50b316e534a504b8b32346ca821b2409a29282e5410b546c2b6a09b212d2aea0ab21265d8264bf4ec27649a4618235c5684698a3b4488988ed564304629621766a853d5924e3545904d98225a6192726426c5d93b2e49f08316e2e44b83645ca823592309716e9d8ab9271722d84b83b8d649d5907713e23cbb2f515))
(br 169
(k 9 16 0xa32940ee938b72a2ac8314458fa5483d88b2040ee7b93212a0ee458b73640ae9389f08b2dc8305b9c61daa88b29524f42b27198a27a152718fe10622c5785b94625d1f1372ae5d8978b2aae4dd3908b11f1c6938c0aae0fe4b896a6e6ca6227a26e2dc419b22c462caa95916e7b85b9c60b75442fd452ae2ed1f4741fca186287711a27c4195f28625c544608feab82fc7314620c5d96e13b5642852d07b264f707f08313e2bc5b8ee93a2a22a2a22a52911549c5451d1252b23fa2a4a45642f47f47c49c9e89b26e628564c513730c569b20fe24e6c8c55f44dc4697618a2fc22c4b8912f45d8948f61524689f3dc5d04f9ae1fc4f427d2913d25c2ed3125aab8ab93125a9b86b85f8ae69c9ba3e53c4a4588bd13e47446896a2a4c4f73b447c9b8af9b212d4dc4dd3111c1fc8fa4e042a6e23a520ed162228a91b2254d7054a5227217e949590c536454a5a4c4f729449c9b88a8770d94b447d2924ac289693b1271dc9ba9e0d74a43187f0632a4ad12907ba5aa88a892d4c4132a8a3e1ee2f83d93707b35c4ba7615135d252fc810759152f445822d5f11b20c0fe75a4e25c6ad373642824f51b17e4dd1f09b91647c7ba5a55c9d89b2dcb313d2624b463c4a55904e951176ac8d92529693124a4086c93124abe84b5412ca27a355590d527a9497d0b553426c47c8726e0ee4fa3a4945d0e30fe47c9b9b24943652d2b64a44dd1f13a598598599ee2f84e47f1122749389ba524f85a90e23a4945152925c47c4b4515313dc9297e5288d89b91626246c5048b24e4e4f70968f722c2951b4a4284e30989c61c69493610e2e425a9b8bf1cc4dcb308b28d1f0730468e69b87f0be21cbb2dcd1)
(k 7 12 0x13908929450ca91372be50c1ee2ec9f09b0aaa096e968968b711a9e84e4968a89665293d04da5ab686aab229e1ee4392f0bf1668f8970b312eab8ab852a3e5ba8a11a2946a9371f52912f0a7976c395f13b0935442ec4b4b336412e59a3eab84f8af96650d3709e9431ccd917aa296512a21c2cca514f0d64ec2a4bb47cb74742f44a96516526438c6c9514742052513d35519)))))))
(br 140
(br 139
(br 150
(k 8 14 0x1aa16b38d654e42555715726ce325e57c1595bcb12741a25fa5213155c769aa1865ccb7a6e9e9350419c658c5cd5b15b2c2af85a9573dc58455d735bc9484a5690812de5a8b797618a71a6ea687186289f2deb58619b211656c5f9ee624b71262525f8c929a17eac8f730638c49b162caad8eb20c22c5b85baca16e75abe16e182c49311661ca4fad6ab8af85da7a3dc59557252938c38c5b062cab186b84f966b7a6ea289e8b309d5945c4b0a5223c6184e8599621023b46486196ec584f8813155b04e9292bc184b30409ca628768c94f56f09d0b75145852918a13a9e86487513e479260fa2bc2c41f4d11922fd452521b2325613dd4b)
(k 9 16 0x27cbd0bd0b9594c517d0bd4d4498abab2474649c63123d4b2a522d22ea6084f45c8358ee5b8a08b71625985c9292bcd90b718210a5d8b104caca628b295b296498688c91629e8f50548812dc23a49860962598504b7162648609766ca8a7582ae2caac96150c24c4c8c94f427d311294d4e50e558c26250c9e8e355c264c515734464aea28227a2e44a56109d4d54b16103596eb28b150c505750a0a96b19b21a22e40d6499320b14ac9884ca520be344204be9822824c92627a3145fa3a17e6484f91d2822c4324692dd5711e1dca18c5244428c11ca2ca4753d08b06b2cc399725e85b859a3a1662e44797a116648b691d2ca589b2a29ee2862c44985e85e845aca588628bb2bc5bc934f42bcab8b8a7a2e2b19610b116e05d17a5b89316223ca915eb29b216555c584b2855c9f136b58b2ac6a2822cbd16a3054d0bf24ce302fc64b16ab871ad6165514b7a5630ea188f05f91e2dc57a961b215e4c8478b30d65e8489925c9ee9c82753d18a3b46c84d89496627c768d596e3581324e8bd4f44f4d50a91ea39430cd94a44a4ed0b314b30c8f1fc2ca948f5165364768ac857d235953d15f27aab9760e55942e53928a2c213ea282c5452ccbd0b316e6c9ee0bb48cb197338d270af28a14356c5343253d55cbb1230951725153d2f415b514bb24c9b848cbb2964dd6f0c307b1869a9710c315e648b69622b6a09b2262262ab8a2a7250455cc5a7a2629b88f38c2c4a68ac94d27aab85ed435049a855c7d0732c2a183597228257850c6b0b92cd5f2f4f713509f14d354a90f54dc2bd3d14336456cac94b2864dcb13b521))
(br 119
(k 8 14 0x25a3e84d47d2bc354a30a78fa9786b12923c6185052114b5141ecaf8b9a822c51b15b15b46c46d634bc9d92e15f08116c474bf2ec4ec4b52f38c1aa9889d28a9e88e9b22821794bc505315644bc4e47d5f4b58a0abe8a8a28af9624749789f13d28a2e22e5414549755c25261986959c60d6a091d06b12e9d98355c53c4a5310a5aae598a7a8230d5b05fa9e29e4d93b24c0faa797625a0b32c45da8a2744ad153161452e6455411621769d93546d5f2dc2764984592b276af94b474af92925e58c8d9ab27660c498d613e4a47f0614ed27a242af84baae9d9350c12aea685883d9da57c4389f2a226a6c860a52a5ade6b8b096305ea962c6968a59eaa68a5841b1eab8bca9e29655c1fc7691506b6ac5cd835056b07aa9615952d79157584b68abad62961f54f4a42ecaba5e07b52c3d48b48d27)
(br 114
(k 9 15 0x24e9e9432762769b8c325a2f649c5c9374bc314618aba5e958608b52bc619150c30972cc9d115304718599a20f7244c52641452653712e5c8c3871a6e13e7b9029a82b2618619025c84298a1026784092610a2bc9687b89f24cc102b52d2049d9653443dc31468aca0f6938690f514b4b4a293b26a4f82a225a40ab24d48730c21d2f04bcc108130d571653dc970b290a0fa968691ea9b9329484b84dc4f52f097514995f44bd650a8a2a3dc4ec22c4fa6e4c4e311eac8618519321a44ec7b20455c25c8da5e498a888f1262445947b1374bc1ec23d655c44dc718a889126412122d511224c4b927d231371823143149914531227c245653dc5ca6a5e8102548d11829489b9c606555c4b85ea6e12b55c9b902a2871929145314b90c50ab9824f89699e18209f38c409321165c8584b92ccbd0811c653c933dd1d0152488d226c26c4c972b289095e28c5944ec1721facaab8a294b3dc55d290b2a529384589b19e9b8f60ee0eebd84ba56978518c5093af69484d976274274af30cc9)
(br 144
(k 9 19 0x13eada4656495827d434d450458a9a162499c62e4534811750e3534d50a5a9a5b86754d3066486a871a9a768bd8a2a9abe838d4d286b885152b564534a284f8a69312c4a09611dc4545d8a09522c4b917d2c2518454c12ea2bc304bb1166aa461660ee1668a8439da4f4d507706caea4390228a5b8588af1522242dc9538c2ec8a93e1aa2c45448b15b16238c9f27a5c8a88a0aea3043247693d2bc974ed5703126a9712b22dc0e6458b72c45ed414ec12e9d8ed27cc198f55c52c2dea5a76a69355fc0cf2e4c90b91451ccb10c91413645885897217e498cf20455ca68c5a824d455c98a8a5e455d611dc13ea18b3116262a884f8c9186b08a188a8d61365044fab633cb92dc18c3d91e13d2ec2cc989792c4c19aa1da0bd23cd90c915a2d45486c982408918b7a7623ca69622864ac730304930fe23c51a2a4f415e5f4931465888b1526a8b78b7a2a60cb935c5442cd4126a31ea6a3629a0c95152d27a4d43028da8255cf757c12a27c27d595146a8b69da4f45e45c4bd19238c6a8514bd2e219e6a8c95bc324b8a7a1162ea478973b53b0bc8f72a2a28ab86a9669e862c59a8a13b17259a7aaf862cafaa250cf550428a718b59ee15225c4f9da36413e768969ee3655f27a2de1da36a969aa6e1155ac578b59b21721065454515e28aba88a8b35655713d15e5145b4bd12528a6cabe1aa2f4204718d53045ac5ad512da55cb13d452c52ca197a2a2ab83553d2a2afa9a0af1ea4583dd5f1ec22d43071af6545570ed1c65454b09f13155caf9791662be478ab95e50cbb48d27)
(br 149
(br 107
(k 7 16 0x16622c578a30ed2724d416d4b0c55149f15721c5143b4b595f49cb792905e93e14d5acab96e5bcafa6e3f8b59733244c8b12a22044b4ed22a22a94aae2829392f05cb2eaf8518c95bc45426a9b89d2be9696f1452ae9d93e05b9163f8b30a89da4f89722a57c2e56f2f46b15129627c21c5f4a296622c1725149f47494aae282534a314d49c13e39816c9f2cc2e48b4dcf7)
(br 98
(k 8 14 0x2b2549029693e26c214c30812fd5708b15233c7191b2bc5cd2f21c17a5f85e8c30d626cb312d28c26ccf0398c14b4a594527d3709d12a1b4b997f09b20446c254831461cc5cabe1390852546b4dc26e38d2d27c12d5448d9391ac1fc1ad5157ca294f22c2e44c89f282204bd2dc514544b4a9a57c2c43faca2ca4b4cf16538d27060a961355bd4511d54448d5b29a17d2e4a296517f1512e498971475571592caa08b88504d95945885bc814754f05e8e62cc0d64f8fe07e4584f9362fc4b4cf4dcf7)
(k 9 18 0x3042c4bd24e16a474f714b33c9485e9da4f8c912d1b213e4e47b9152f40fc979921b26794608b4dcab91530c5141ee545575345454124e1622a224ea09da33d370d126e9496e16e4742de969da1452c4265370d12742dcd90d94bd5115112f46d290bd2de8a83d49694503b97a8aaae2364556b15752c22aabafe0a321c9bade11555d2f38c0e65788b1361575fcb70d10b72f4a307197a4dc4093e7b8a88ed49c48c9b9270d955c1165b93719e48d4508daca5648a95116f152a2a524bc52c97a7213e28c4dcab9ee08d97a588fe1ee28a46d651ea678648d518633c9d14b38c2a44b4bd3b44dd295358b1f422a3646725a1b2454968ee13b0d548c77106ab8a8915252cb915272515a756cb70a894555c970a296e57d871ac46c8a9291fc6786788313622c46c7f06aab6aba9e276276ab8d529e33d6f04b9354549ca5e2de23a6c83651b06b4b4ed15112d5bccf2529b85887f0b5a9a678d949c2f43644c8a89728e86c91516f5140fd5709b4b4b101f97aa084745889b5bc5bd37181504cf0b92e249c28c5caae5b8488b905b2bc2e4bd27cf72cc27c3b829a3b8d555c0eeabb4e2960eeabb1e18f276595575fc4ec20c4e4a312a5bb0e2364544a54525d5b11b22a12e4555715f08d9b2ad9151154a4b765c16e6c9151fc5444ed572722e68da5e1511452dc27c5baca25c25d1555c2dc4bb0e7185b99e29a162a88ed22a38caca4e03f192ab85195b15e2e26c8abafe116b996e33c55c9f14d14555d4b3dd31)))
(k 8 15 0xa884955146c0488ca71aca49426c3c9aa9c89d13710a2dcba89ba3a6c8a182c49f55c59838d571dc594b72be2b27b8ac88508b146648b717527c22c4faca35459a6e96856cb915b51435c1d65c96e13e25c6ba768a860827cb7276b084f9655152d056d652dc59a3606c972a2822c4f96e2cc2dccf0cf1b23ba5a1722dd3904f96e2cc2dc774554f13b13b4b44b54b23653d6f08d9ae5a44541ed7b1b213e7592e29e9c86ba5a9782cc618bd07b53ca19322ed6101f4cf2648119214b5c4d903b99e38c6c9a21c6364c14b42cc176b29b209d1f4e312d3154503b9661663f85992e1cc33d650b296e45a369b829e365614b457d631c603d99ea78b29762caa1a8a4e422c5955f07b4a54b048aca166a094d28a8d8c7853c4e867a3656c7b2cc5151d0d907b5141ed155ec2ec5e91628622c52d7b5942bc6086097a4b42cca327d6f0b508b23652cd90274bb5145a8a34b5373dd35))))))
(br 122
(br 144
(br 139
(k 8 16 0x5a4a286a891b125d8918b128a17610e9aab65c89a95215f2e491ab22460b92c4c4a7a2a4acade08950450a862a42ec5497aac88d2d62822c45d96e27a4dca51aa26e35454a6a8f8a2844ab65845a53d24c35416eb4962136ac82ed692b22dc1e45548926cc109fab24dc9a95215249c358bb1454d4ad88e9412b24d9727181e4449350792fd59026d4509f4dc4bab249c5153d1432a627c9b8b35a4c105f90238c38c1ad372f42f45d91e17627cd52a4ed0529422dc22c578791125d8578a9102668d50458e20bf1c4570b895b1c4af0508522e838a3a116568509aa5882d2619162aa26a56885394578c38af354b09721534b4be842ab25b4b0897345290b11022e45cc418a0a7e474969752dc22c5b9260499165b9820ad8b62f645a860d65b95f0a54d4c308f14315a949611725785f5532de11a4dd61049a7e27ea2943282af8a293f56c57d572ecd9)
(br 147
(k 8 17 0x14531227a54cd50a99822be5486caa25a43553d3b43356b2ae57d8915a2ec204234b71626c85b88115f15e588d93045e89b9a20b118244ad211a9c85e49f11a2be678928ad2c42bcbd2e42e4d550427a6a85797a2940d66c91f1c65b82dcd92cc52c6a99e2be5449f1612a648caf8af93d35413ebfa6e5da6a2462864f5691695549b8688cd9535456d16152c20c52cb318728c1ace51361624583448b2dd6b02cc589161165d94b6ac344e555c26c52c3558722c768bb2bd29)
(br 155
(k 8 14 0x508c28b495928454ca095962c4f55557c8f845a5213e2beac97d205755645647517d234554b75045c4a503fab21725b97a15362c57c4f8bd284ed1531622deaa9614a55115f15f474a99552525484f87189f5541b2c5aa2112478a905491e30433c23cc33644d9da2e216154ca89da152ac854a465082c5591528f84682b88d2845f8d10a126c2c4a94a56d0572765ac8b1d617f3ac7f2dc4785b93611d26c3594b27e67862c8b29633c9f9860b760c15d5319e5d876abe1415a419a394b6b561e43b4b596d2c2969994a42c41acbb16f4ed5106197626ccf27d430a31232a45283b9421422a46c92a0ee54c458fe1424b83585099e2a42e4949c608b284ed27d35)
(br 91
(k 9 15 0x25a8d973176a98b5a8655422d5905cb2ea08b49411165453b05ea6a4f44d44d5510934ec54d4127a5989d8b913b52ca993d153505790bb30e5055515b141555450eb06b1cc1cc9b2962ed4357c2862a67583fa964ac9d839976af92904ba824ec8b5fc1162ec5ad1f54c12e624b10973b426cd90c12f42f53915223e2ed5951422c52c9d8d6286c18c1a7a28236458ab61168f97215e2a452c5889722c9186c8b10ac972458a108b1622847d08b2a5870cd0ad364a58419529683f91d28a6889d97e2ed290a12521ac4a5232822a21461623989f0ec52c6b4ec48c6097626ce355c564448162448cf54c22ca91351625048e9b24084555515947d41204768bd1a22b20cf2255f2c42fa1826c8cf1624088d09f3b4365355e44d4a95144747688e8b09da545790ed56c4753d0c30a954c5cd1d2ec4d44d55347c11d2d4d915258a36282159364430459b22b86c88aa3a2f49a8d64f45051f0a123e2cc26d4333c47c5795923a5897217e2a45e420497179254549821024d4549b20731f4578a90d65888d8bb47c2f448cb113e54ca138d3f)
(k 9 17 0x2b20b34fd2b27a4a4b08a5a868e838c768d92e29f9590d957c4fd434d45e4afa822b28f85c8c30409422e46a8d11432fd292b24749182d456986294548930cf26c304678d92bc26cbf044a3a2d4399232c53f02da82564a28778af1862fd2902fd554a4a2af60d50af5055b1d646d3f1591755453b04710624c56c2e48b2bc5fa868f84d4870a8a765c4ac8618cf4d41c6aa9592c53f14306b4ec9a89a93b33d5f0af9021da2768a8d913f33d4508d38ca189f9dea08a08aca76282a895509aa82a18565411454d48da7e8f82cd432b256c17e439de9492ec38a582e4c34745e8d50bd1aa20ca58bf0fc26c28c588d62b25d8d557c1022c45ca2a56c7193e15f23454a461a71c6a089d8b127c13e5ca3a07e0a92049f0ba9482c49b57c970c30d527c544bd0719aa1aa4683f8948b950c1c48d2c523129364618b31aa3449517a1823546892927c1fca30bb2340e238cb117a354a11741290921c4cd09f304b10e33542e45497a1622cc5188a93e618588a32fc810608af2844a88d0c12cc28a4b8a31aa27cb109f2a41aaaf85188d48cbb0c12fc1fc5497a768ae17213d2e4ad83f9023548f8ee4a41dc7693e52827d2904d8a8a82112a187f30c810c11b2768a989f17e52828c5f90227c5d8a52462a627c728a8a8a3f8a195e12a28a4f9821724d9621431da608b11726a8688919620ed30ca11724688e8e30af0bb4b45fa521762fca1a761762e427ce348ca921d57)))))
(br 148
(k 9 17 0x11e3ac9c84b4ed16c21c3fa3626c1ac4d84e9611065b89f16124ccd0a52ec2b4d51150b72a44dc6b07d236458a78a291509f54d571871329396619a0b720454a5a10293a2e19a09325c5ba2a2a4057204cd2a2939de294a292e2044987795121c91848c8711e0389264397e0bf55c9792ec382ed451452fd1726e0cf2cc4d8bb49ce52c42e25b8b504f88b8519ca2b8c58459de45cb70a92bccd2c45d89692733c2940fe25c8b89b3948d92b1163bc8130c11627ccd264891270832dc2768a8a8a964dc9ca56143454938a93bc15296a2e0973353528451422a514b72a20cd4d4a2a4e25cb308a9572cc8109ca6ac28938cd272514ab95230a284408a7957142a89351529589c8a89412c2938a296e25e4b9570aa941204c2923454ef14530224eb4a2e14548c5f84f88b14626c8110e14312f5ec8122e4dc5153530c4e49394a729721372a428c8d18624e24e0ae2d85b90652cb310e29616e41aae16e9baa62a228211655d4b2465b82d6cb96ec396f0a925c25d2f05b9524d4408b2aa29ba5611620c1529688f2ec4b85495e30c30c8108324e5b44b4a92864d449d232cd1714b14f30e2aea591f2465b8918ce2724385ba2e1722cd2718716e24cbb12e779b22ae13e30e8b855c62cb121c4c862cb11328b9ca25e1361ca4fa2e55c975145b93711f0b155c2ae7592e2dc9baa213e13e9b9351aa33c19ca50d91762d4870b524c11219755cd91264595118758c62ca1a6e11a504b493747cb74e42a4102b88a88a954c871de28254c5045851d2a6ab891a3e5b85ba6a16614b1acb726a8b85184c93627d374b411d28aa79511de4d456d2b2a65b96f25e8d84e84596223e1fca316a29620c9196615322c3582f9065b83599e0fe106679362464d4bb49cd1)
(br 108
(k 9 15 0xed54d2d0abaa68e8a791f25e25c53d2726e9a85b84084096e3b4294abae22c4b34fc081166af8832ca14a53c97b129a89f8b925a27e8da3a23a0baa988ea4a624b13442a65d88e82051d4fc57c8ea5a5b85c88e9352dced1264bc2368e9627789f82e45999e24c2bc5993230c0ca8f8a892720c60c334994fc1534ac8353cb74d4ab9370b89521760e65b84ca363125c9a20692e4b34753922e0b74fca98459866942dd391530b8a729b8e31025443444dc810a890a5c8409372d422c779c69fa3a1724d53d0959354e4a8a4a09d4d4254810b72649c957162a285d83449f9524ac4d96211e5983bc993044d4cf09b30c0e68b88e9de1de4e850a6a1de4d49590214f2c2408a326a5982b95208326aa991d344b74b42e40b754c8e8b13bc42ae211d09925cb3077a4a5890225625e7792a8aab205b88330e8a854c5b902265272cc23aa9ae20b724616e8a893057cb7494939364e42051d2cd3f08124a1322c44995709b2dc5da2a0b32044ca4e7784fc810b94749b8bea8a49cd101162ed1f2dd3f24e8b85d84fc5a9021363bd450b7274b30939664a840945344136408ed08311647cb712a13223cef54c16e59a5616616e8f89d11e49d174b42bc6787194523e4c9061025c84593a5b88b986186304950a32ec23e2c9372c22e4ad13f272aa85b833d4514549c48d2d20420c9185ba9e4e83f84e96ea98274b72e4b34d541)
(k 9 13 0x1ca3bc67823e5da6a1454d4cf2d693867a462a2ab9370a12dc4fc48cb31233bc7285b97a8a87189385b8995151f0a29272e4515593b42ea9fa3a13a0ea33a769721728e89f912a88265274f43bc254b884a89f22579040ab259844a862e24c8498891322cc22cb747d2d0a296e49c2dc2755313f2e49389f93259859ae24b89b24647c5b92705ba7e28ab88d62ecef05d9de2dc47d5324e5ea2a1724749393715126e5e8d504c8fe3542a4890d524c4d4bd47c3bc8e8bd15203692a5b8a94d4e313723a2f49388e96e9e85a87f0ef23a29e5eb0e1735649194123aaba2a9c9820bb50c1625c8992cc2ed790b31794fc9b92733c50d6517b28a28a9a8778b74b49384fd3524e1662dc459534b49947c204474b10274a51022c52d11d4fc2f545564304528ac92d2362b29b96216e4685a97a13f5651d22427449cbb04ea6a678ac96219e2c45ba3a5caa22e43f94628a5b9370bb2fc5989b89197629a16a8e96e9e8438b756c2365b937544172938439352ec9b89696e6781de4391b61c934e4d1))))
(br 118
(br 144
(br 108
(k 9 16 0x1125b8bb0950fe5984d84d92a2c45a8b094a19e12611d2948b11a5b84183e96635c6792e1164d8528b30b326cbb514651370a311a295850850bb2953d04596e26e5d8469823285695211a2ae3bca522a14a5a89a9524dd610a91822cc508ae948b7822d3752cad9531531732dc9ba3e2a21122d4831264dd3f0644b314254c5e48d2dd5f05055b4fca891f21c2a65b96f09b276af8afaa2166585373dd1b05ba8aab8bb2b226eb084b937282af9160ab96e4595f4ac25c4188f96e19e4d84da6e35d530d726e3185b8c11768b84d4af0fe24c26247cb726a4b854cb72945197a15f2dc25cc114227657cab95e29451846cb72d42dcbb3bc7315b17145c45d6b1871eea0844ab211a2a477a7609527a5148d0ad19ea18578bb49c4daa619e0bd3dc9b8ae17a9388754445c4b4bb26e33c17a459ae12e35cc30a949d5f23c2cc4744742ed45286328b59272ae5052b26ec586191210e4d84dc9f99e18633c9715721c8b8438c1475750a91372ec4b82245528c2a29587d2cc571510f754c2251f1532569f82a487136ad89f89f8c13dc4bac21668b90619e1525986b8bb12b2cc7f13724e45c8f08b0eb4ac9712726e3dc9b57c81)
(br 100
(k 9 20 0x9d97e234588bb0ad25c5082f56108722e568bf2bc51828d5726c2625688d08d1f4af85e9424dcb703e9522f4204c10ef0951372522e9ae08b2b45f8931468f81a48d08e2b2514a923c255616a455c718b108f2bc568931469889887789892e23caf17612e5b8b113528c26eb091a398778a92764a44ec21ce31754dc38ca9a6a12a9e88e2524683bcaf12e17a5b9371cca169c11e34854ada2762c88d0ad2049e86b8e626d5311f38c94b5215aa186a8e30d535c9488207335c6054327655d610c297524ace9351f424a4d4692da4544281ed611b42bc63cb9adaba8348730daac95106d1151a4564d5304296718d52524d47d28435cb0841a3ea2849cbb11533c2053523e58412e6087338c2148a9aa26aa2a62bd84188d97a28c24c22c8d2b44d4154ad2544c4b109aa7a2b4b094226246c50839aa64a4b714d07d12ab08349aa26e3555908f5b45b4852a4f705697e0f623ca91162ec33ca10d725226a9888f28c22a468508ad3543e8548ef0692b48a91e4c4af48c0da14260aea20430c25c4d8ad1a4850bd4542b23c8348e3214950c29592da4288d1f412e1de5690aa284b88b10226c518b089b46c5b49515489)
(br 96
(k 8 15 0x51446c930b754c54c9b1791424f84f86d1024685085057927d2704d916204ab89f5e427d516548e88aa62534791310568ea12e0d64d88d9664284d9aa08a09b2ccd528426e398810ca2149f1a45b48e81d48b13e20575225690b08508e69b8b0a8a2fc2624f9360b5284458931622f4e30b109b22c498b309b0831649f35426c718a5a4e1169b89f225590a18b71429b85b84493e8b89309f09317e4d85992e28a454ad05989f354a10ac9613548a95eab83e84589f2845b52763c55c15c5b9663bc23450a6e9d83dcbd8b52cc5b4a10da18617e499022a6564ab94522d1f4a421c498a28a295a2fc4506d236284af1360ae46c2fc870875144089b0a996e3e90a0692842bcb3354a9)
(k 9 19 0x24a294c30a52f45a89e889054c790d54d49f12a0f22cae22cc5aaf20e34c43e90201fcb5534929152249a8d21ae33c23638cc32bc1cd1515a11616e55c8b8da5d8a9871a4e4dc2dd3b09b96e9a84094a35c27c4d85d902678f215e22c30c793542145288a96e44ad217609a8ef1e4c3116718618e316a124a197a17349c678bd23c2244dc7196e3983bcaf1661de2ccb53555908a8a533c1e48a9861861868a9de0c327c214b335424e45c8315e5a85d8570c320c810a51760c26a88522c26a4dc8b8b72aeb0834a7a214585151b52907b97628c3dc8312d15e3d8929360d2494a2a4a5149a87b1f42044794a0d2a08a1ab25e88e88d21c38c9311711e0fa9b93e2462947b9662762f44f96a0d60d22fc578ae11f1425e88738c4b5292dc1ac5cc4dcb70bd20c4389746c03593e4595b2f44391e24c0f25f90204194a5b8b54a4d705090e10e9689b8b326c5e91f11b16626c26ce32bccf0530b315e4d8e325610e2bcad12d28615e478af8932ae2bc9b16615e569766a95214a30a4945f89297aac93d14d1aa5b45a85a89b8f226e5093d6a41aa5a8e234849569057c4fad25452517a5347913d15a4a827c794542ecd528a98823d432b24dc1b45a97a1ae5b85153d2a65b4ac8ad2fc27c36ad244822450c712fca68bd143354a909e92d1e42243c9860e33549695208112a2cc710a28e25483c9aa5f89d89f152505255e4b1))))
(br 148
(k 8 15 0x2b91555c55cd70549ae8f89689f1365b841a9e0c14b46ca6e23e2e46c8a911b2dcf7096ac20a138d2717e27c27c938204a94b54f0a911f49c8b12d13e365370b4a3626e9691513753c30433cd93dcb34d428aab8c11370a95bc5bd1b05b8971167b8bfa6e2aaaba9613630c5b89717155c97a8a6c85c5571b28a88a85c55155ca2a7695860860a8a11f514f70a91531527b8598a95144ac81364364aba4e10238c4d4549b22fc354a999228a2dcab8c515252c4d8c496154c93836a7a60a5a8b82ecd90d9304a285d852d8f17657ad22d68f854aae2aa2e256c22e548c15bd45142a994f14f26d4f17e30e2d94556c9d8a55a41aa369355842a6a589314a6b4b889b09b16e24cbf55c52c5b8bf28c5142cd3514a14a5d9b2968578870c125c1724b8b335c106a7841a965ba362de1694d4af0b73649786ca4e172ab8364265575c4409821822852d454ef)
(br 108
(k 9 23 0x32208b4ac3bd3525e4fc3dc5b96627e172a98851752042451b0d723ca297aa885e85eaa216f5444fcb94d430c816042a21022dcbb3bc8bad21ee17a4bc2f53516625e77aa2b08514bd0b30a8aa62fa8b97a2ca9a95a1662f5611de26d310b089d52ca90bd24e2363dcb315f22c2e4a9af617a33c458b118617a5d8448bd13a5b8810b729e59a7e2be16e9f8f71592ca93a561ae2c435cc90af25c4385496e77a820b34d42cc831ae0e25988f136a98564b34d4264c49590994d4ef5441c43041c535565611352545485993525640825439937116ac8a91021f4a10acaa24fcc284ac50aa24fd892c44ec7792f097aa23bc4d9272c22b25baa645d910a284a8b356535152bc8ac95526a1662644e89b152a28ac8a9b125d4550c3584544a55c41424d55915729e5993f22eb4826a598ef514514bd0a2936224a9153255410af8b09de11e5eaa615f5c4294bd4ac5842f4ef2542e25945e96e8ba629682b4ef0b70a09164c52b16428c618bb2042dd171591451761768d9de0ad2dc10a5b98233d2b5c411b28a5691617677825cef2e53509a92b0b91769fa82604b89520ea1729284b90a172608a911b2b44d4328d71722045149714f1724b4f717155d5108524a26e9a8b94c42a45c935564b347426c1725b84492e49cbd097254478ac8938b91822dcef09713f35c2b42b48949c35d350a32dcbd5041de4fc6b8584d74d541042a825b96625628a4fca195324e2dc2dc5ca565e89b143032ae25b88d8b94d4515572cc2dc11eb097a2c4ef4c515)
(k 9 15 0x5e8851de12d15a42a8a25a4e80e24a89d4b53502c5453bc91027e8f90ea28912b228aba84fc872a6968a28ad4d44d92b2a446c4885683195e2a65197a3022f48145416a9a89a9522cc5e827c59aa62b22b262a7e5c5a90ef24e16e13a93a6a54c4d8b4966a285b8ab92d2cc4f88f85991616647c96b061724b49f2a29fa3a09112e5e8810ef27e4f87797209d5644f8b94d42745c85caae59a2a0ac98a968969664d45ea5660812435492ad2368bd12217a1b44e9691e42a6b487917a8a89f9451de1e44b5170694d42cd15276bd8eb2ae6344d5690d52e23bd2d0a10e64b4bd564314135165155644d4795e4c1026a929651024893b2aea8855c6d06d122778eb35c9124e4f8759069a8284ef2044d4b315927695a2a0a893f2dc4885849135c4ad2709155d152f42568a85f9de3049d025c56a2a5ea8a5c84d44e9570ad46c9f95317e5b94315349c2b4515734d42e44189392f28d2b2f44da2a22c8b8ef1710ab93a2e2509de22e4084085b8855c52b11716e16e958939464a8498a32f52d32531))))
(br 138
(br 108
(k 9 17 0xa18508b95d41e5350a30f28f8282af9361364b91f3042e460a4e11d17206b2dd4126c5084d9762d4136389629f855cafa820bb14664864aaea98304c956433c24e3b9861c6578719460b530c971452366ba6a1270ee6193205daa66084d95e176919412c41ae649590c949c324971310a349d354ac9504fc75a861fc970ee1722421763faae2769a94311eaf8c50bb1461652bc568a34c41c660b1215f0bb58cb5aa6182bd80b6579769fa8213f256ac8aca6a48d6107192a2bc54c8f485270af0ada6a3b97b27e2424fcc309724c959ae11f1611f48307318c7589a94127e358a988115b2e4a3083132224af03f8850d6a088d9064c4ad145236498358aba564b96e5e89d83b9022dc2fa9384093616eaca820cf26c5d91b47423cb091b24c91823ca78b608e3d8588fe2825647749d8716e16e2ae1dd4157c2369384c96e4182862db0e55c7592ea9894825cb12be5b9591290b15142649fac2408938b70972e4bd0a796e5651d4ac176ab95919e26c50d3f11d2862faa993b57c50d230a292b204b085049b23a284519722c29496e1412f45052916248d2748412e5e8a315a254508cf16e1421ae488ea24c4c8305612a624216ea98b9194ac85ba9e4ac8107f2be2dc4fc8346c53d294d4b30c513625c0ee55caf12e60856cd724c3042644d88f2cc7b0d70c12648108d93228c4d90e11b2561ec4d95e15e628ad2345c89f88f18246c504810c10c1205292b21025c83d83d9669196202d8acae6938932c4af9352ec08355c4792d28c2ae5192e24e1594ad572365789382bae624caf97612e26a5783987524c23d3935cbd11f2be1729f8518a9aae25c9f839ab61ac4d55f4ac53c20d870834fc1cc4693157d1b04c5414fcad94f1412b6af8a096256438d532524d8b08ad0fa2824d8330a311cbb2dcef)
(br 100
(k 9 15 0x54cb105ba625689b13b23e0aa3dca30469824989b22449c5695711e10a4b8429365c89a8a9a622ea5cd3b2862da468a19365089c93b24657c4c48d85da8a9a89884c4b71ee9a92713955d531310a9a6295ab202b5311c6bd9454d4aca7e23e27e358b75042341824693517626c5ba8a10a08750d3b0732844ec8f0b71ee8faa612e26a2dcad17628c4d9c69092a2a6286146959ee35c55ca996e14255d3f0911425145c8d74d44bca9854d5f0934fcb72ae0f62ecbd93f49c38caf8a30711825957d28a9aa6216e5ba3635d451222ed3f0632bc5184d4b713f2b44fcaf15b28cb90911821723d93f176bd88f9431761460ee57a4e1eeaf850d5f25c3ac5daae14620c4b96ea9a8208d0970f715e3b93f504b90b90732dce30568891cc2b4b90b7304478bb51423c938b70b71d61ec9707596e508b99760e651aa69097a1c62e450c4fd551435649585ca6a4f5530a111a9d823421c5c98a26d570af146234f70f723c8da7212e1571ee50c7114331455c9b54c12f28c4e89b544e309b1532ec54c958e35952709d1729a848848a4e8da6215e1ee2e54f13149c978aa94625e4b84ac2fd555445557b24e50d574a4e5)
(br 96
(k 9 16 0xef1ca13e27e2f45f535244f70bd23ea285151f2dc2844981fd532dcb50a2a6a27c5c8515351351aa8f91a2c42b66a97148c354bea5e2a28e9ae0b35141de718b95643bca98aca5648cd51730b9ab23e8832465e85c8bd4742e4e555c164b711a354164934fc24e4c8bc92226d5954c54cb92045acbdb320af2649513b05b9328f8514991aa1a5575c454c4889303996e4c893840aa60e65bab223654d392f44b44bc09b4bd7d5cc4ecb996148c938b09534b53f0ad1aa5e93e2722f6514166bc9325645149c8992f51f05ea4e35d731592e40d65e8b91264f83d91b4b53505ea4e55c254b88ac97a978b715b48c2f53511b2b65643d820d1b0911ecaf16b30c46cb70b72ed1f09b2b22b62ed574b4ef5041ee17a47c7f1411622f45047313b09b284d51410932f4e355c8f8bd2764094108117a7189d1620a12f44f9aa48ab22b22dc2f4acaae16e55ca29620935c45e9aa9c84f88109127647c14293ae6ac9454d413b4d4a29571532ae4093e12e13a77840936618ab96e5ca6228610224c4752351450cbd1432f29d8c4aa628a28a8f84f8a296e2bc49af21362f4499c6a0838d3515f2fa5c41d53154c5891d1e44ecd5049a3a2c45e89594505b92e4484c55727c5cc5f92610a24c98936408bc8aaaa6b784089f9452f5610a109a92a5e8970b726a4989b38c2864f8a1aae176938349366aab227e2de4d4f71ae1c65b87b93f5cc474224989621c65e85989f1de6aaae26a12a2354147d3904eca193e2348115e0d65b84093603593e2dc7512e2ed350bb09f55c25cb71432a29da3a13b27c4689b13b1365d9aa5ca421664844844f8b34ec1872cc4fa769792708102dafa59846a4625612615c5b88317e11a919661ae2bc0f691906276126a092e4fa42242a98be8554b324cac85d8bf2045f44b93e27653c5ed43256919ca04f8af142be8ba2e25b84c90277aae0ef55c3bd530991de16ea99662a649d354b529)
(br 92
(k 9 18 0x508af059a3e15b15b2c5234bc4d53f35c4acf714117a2562cd51286ab8628bd27e3bc56d355642bc518509661465e96e1622f49a89b062aae519ca0af1ae41847c5f8ea1442bc5e8cf49c5692213e4b83b88335425c2f47500ea3b8ad49c9103a9ae418974d42f4275351a424e5e8f71274d4d50e44946a9620a115a5e8ac9ca2cd7b1deab8ab8ab9369f85892e0ee49c5093e15955c4ba5613e47c4b8ad0a32f49da6a13b27c25cbd26a3984d49f1de4741d4d517a13e2fc4ed2b2c4d70ab9594fc4752b1ca7b90216213e9a84291f1424ec8109f14225cbd2dd3109589f1de5b84ad3b097042a56598c39deab90216624677b0a2ca1693bcaf27625d3509910e26a4b92704398a2bd57081132429ca9484f8938bb2845185793b35c33c9711d02bd614d47508f09b284429aa1aa468720fa5881c851a4e5e8a98d525226a28c9397a28249c9f90a2862f25055316947410aa0961262ac842a52ab85195911a4d411aa08ef1754d4971692b51f0f7085179474ac975544504acabe4d53b2041ecad93b17328657c2bc57cbb1469d9ee11a1062045d88d27c51aae19e27c8715717693a4613e27623ead94604ba762bd2b0812565185610608356ca313b0a097aad96b2ae4b8d610a2bc5093618157ceb2dd21)
(k 8 15 0x13b0399512865cd592bea9838c678f21c618640ab24e456457c732f5351352344fc9e9351714e42d44f89397a16a3f849c9f2bc48cb35640d23cad26a84b83e82bcc31aac38234c3545570d53dc93a521ae3dc5792307b89f8bd57c23539077564891895443dc6951411f495590b490224aac9121369c85795723e5b8ac8a1a7250aa6125564564508f21de9c9aa17b354ab8b712e494908969652aa3c97d09da36af94357cc78d22fa9791f1872aeac92754ca28ab927355690d525e17e499452a62aeac8a296e9ca6226412e97862aae14627655ca1050aa2514812cc4ec17e4989b19d2da40aae2ae4f8af48427659a9e49c5444ec8718a15ea184d89f09b2cc95aae1021664992e49ce5072ab22dc968a10690b7284b305b12b2842cd2d2055304994f6042b250c9755c24cbf0af48cef4a4b1)))))
(br 142
(br 108
(br 144
(k 9 16 0x15ebf8b90b78baaf24f4b6a7ea98a9a8613f61c6b8a99eea287bad62a6a589d8408f71712a626265d732dd3f0973bc14a30d3f14524c5b9ae12b1734fd6f13f5b42dcef13f136a189aa62c3aa21ee15e1262ecb718312646cd709738c1365b92b3dd3f5540b350c52d35136b585296628c618bb1362042957d54c67ada2862a422d351972dd590a315226c2949705750c4f4ba96eaaa6e26252c9e94128a11a2a55316b27a54d4345c2aa4ba8a312a2902b993107748c5158b5449e8a08498498f72dc4d8c30932ed455e42e6a294b12b25a409235bc2049e85d8b314b1763dcb708b1662dc9707326d455f412ea18a31362a465cb59752dd37093143126a28b694a15a16e9593d555290a909b246a88529de10229421d7550c25c2a44b8d60ce916418959667b87b9365b972ab88d8a31022344b8ac9722365485b9571573dc9b07f65c8d8b52dc1365999e16a6183c81acb70f719e4d8a3214b903497230c8d14307f1372148db2e2345789b9465e85b91b2a5751590bc96e348bd1c412e1369e8f72dc4ac2049b27a6184d88b2c42e4af3040652cd7514330448c4d8e61312aa5ba3649862c5985e9ae3289e8d71cc544c292b2da409796243dc09735c2c4b3514645432623286653d2de9b8544baa625149b8a99450b74dd552861466b8e616f18c52826d751a4b92b55f)
(br 156
(k 8 14 0xfe9b8bd1870b34dd431631664bd7b06b97aa882f42f49346c4d85a9412a6548548cf1631525b82a4b71dc2dc3b97a9b82dc7738d3f11f16d1dc35c5151f25eb985e85c952a78e34d40ca598629769b91632ae24d44dcbd0af224548328ee16e2f4528930528ee5d8e61732625b8b114a5c85b8bb38d170bb03ea9e50c8f93f0a994626d5761c22c4fd6d4dc4dc5c96613224d17059b5e55c2ae5e54f54c4761c166a7a9648c46c1f4e34fc2a44fca54c428a9195727e8f84c8bb45c26c26d974dcb734416e46c5cae611621c22c991262dc28c548932ec4db0e07b24c2a48b0a796e8d89b20c0f6ac95148cef)
(br 148
(k 7 13 0x16e16e599372de1eeabaaa5a4a794128a16e8d95212e4dcabad6296ac816e7b8a353c979372ae4084dcc52a20b73dc55d4b14b4dc4d85b92e59aa623652c1534bc8761c8f82dd2d55c2dd3714b25cd10a093d26e5b840a8a344204c514b28a5485b9374b4a1a2e0bb236c382dd1b20cef)
(br 152
(k 7 11 0x1a21d62ed3f0ac8b74fce32a226ea58544e31d64b4bd896951595530a51c67b8136a9845a6e24d2d1cc0d24d46925c4889b17517aac8b14fc25c458f710a5289faae5c82eaafa7e5442f424c4889b4fc2a65b952b289f9de4bc4fc9aa6e0af1662dd353dd1b)
(k 9 20 0x1662a452c911623441363dc5ba6e0972244d8ef16f4ac304c8ad22de6887b8eea28322599ee3454b20417a7b9351de3444d44dcd10d11362c5450b73052d1cc1022d45e8711623052d0459eea59c6162304b90b30852dc5d8971522f247c1168f9832fabf84ac975bc5bd690f709747cb7aa64082f2c09022c449047cb73041c4ba9a22c4b90bb13726c12e5ba5652ce34fc2dc27e5bb2e27e6b94f0aa9622dc5653f3dc2e4b8aae15329e4092d0ad13f57c9194f5142dd1b05ba36236af9230aa9ee33d450812ae5ca560af9ee35d1b29e25c265450912e5352cc1d62ed3f13f20c6b8772e2b994f0c3176449021cc0ee2953f46c17f29e3e96e4bce312315924a4ec9e96e50cb91a108b0770932dc4b9590b32ed452a69f8e35ec1ee8d8629c635c53d451592e5350770fe25c2bc5989727e166679ee0ee918529352466b84fc518e227e409590e3236a795f2dd2b2f428a9692b17254c11a2044ba8a11f176a289b2dc18259847d452dc5d9722f247ce34fc4ad1b34438c9a85985c8ac9711267196e21c2c4a9aae1166ba7e0912944d8294bb1662444b4bd20435c5b8bb12e498928bb15a58a8a16e16e418cbabe8d9dea882dd4f09aaa245c55d7923ea2854422d1f4b55315152c5c93711715f05ed5748c9aa8a564a985c9451a2be8458eb4dc4ec5d9c6bc82049715928a24cb70499955155704ba8a6b8b6aa616e71aa205ba8a16ea991638c7581522b477514a99764dd1f4fc2765b8a90b315152c52ca90bd4ec2dc499369f85156b26e52d351510b74fccb9374ac2dc59a2e7b8a78bc8af8bcae69f93d1533dcb709f8ef29ebcb0e049af29f90e16e6b89f9350b757d3746d41)))))
(br 104
(k 9 14 0xe319e53c9b8a88bb55c28a2dc234b955cb94845947919a5883e99ea889b85885c96e2942ccd555d3d13725e718ee15721c9ba5217e2a45a8bb16e13e13ea889490e2a4514b72c42dc45d8b2625e42948738c2dc2a49b05b21ccf04a9512ec136a883296e5885d99e3ba5a1c609fa82a89652dc9492f0a8a5aa783583596e19e2c42dce30874a4544971f43bc5b93f12ea185b92f4c587094ac22caa28e345c065544b13bcbd896a2e25c286d7b0e2e2a088ba9648498a521de08b21d293555724c50c38ca8867912ac838d5126428a6797211729e71867a6e9c8544b711738c930a893219e9c9590a32e53d12d2a2514565210972d4484b92c412a9089b83996e9c83e91222e4dc912ecbd048d871d62dd510bdaae16e17e28a5ba7616e5daa226e75858835af25485d541116aca7e286132bc8a295354454a5a2a64b4ac9514c42869695116e25d290779170d528a5ac7711614649b0e22e5f8bd8354772ec1dcb355c276a284ed2329e719292dc50d374e51f)
(br 96
(k 9 17 0x2361534fd1f11f38c2149aaa22d24f4c689faa227e544e50bd2aea588fa5aac85d8e30d51572045b9ee27e8f97225a126628f705c93755c54d2d6348d9522ae5445b827caf3145e88d91724c17a5cc72a7a5885c93f16f45ca293513b3551f15722e122545530d52fa26d3f15351446d353dc15121c3f89b3949b8b70b74d42dc4da2e71a720b753c5cd3f1621125e8bb0a99554fd5709517a7189684c959514c5145224718ac9aa9f89a8d54e45c85ed451aa4dca913f0d555c515552868b8ab8b98bb2769faa68f93d0bd25617a2a4ab93b23e9f862a721264e45e91f45c1768fa6a7ba822362aea289ca6e354a895915217d15909f2e55126eab89e9372dc55d172ec2e64b8872de26e8b8b709313b25d5138c1395bd530b34fc1cc57abe26c4fc5649cae649854a6e04493628aa8ab223454cb709b2e49c86a952ab8548b6a729d9ee9087b83dc5d9665791f2764b435c5b92b23e25c8b1260af276959390bb4b44993e05489b4b4214b74dc5f4af14316a2bc4283dc5d96e205551aaab8ab9551ae50c35c59a7649a421aa2a65b97b18a16635e2a4154bd96eaa931081315570c52f615722cb747c2e25855750d1709909895e2764c44d93e2e8aca5a12e27a50cb0aae4c452cf722e4984b84492d26249a3e1571ac24c7d09693e6285fa3e4c48139529)
(br 92
(k 8 14 0x11f0b1102669572963dc4fc628ac9372aebc84f9ee22e3dd3d23e728729694a447c728ef09f3dc8f9021ca918b70f72953113f2f42453554423e544e5514334a289d8b546ca8847d694fd4108f95155c47c47d171ae9a89a89ab0e3dd3b1172ae26a8f89a9aeb589a82a457a6ac38f726e162545575640f22a4a526e504588912f415727cb988b17a9f847d412a455c589ca4c44ecef48c55c2bc5899a2a433c7ba762ae11254a3e13e1125497a5ba7219e1ee91867a6a2dc6b8554578ad2c45eca88b70a935cf70f75bc28a5883b9769e84b8e51592bc7ba52ab8554b726a50c2b29faa21ee9e8a196216e5449eaae33cbd16f0af9522345b9ee50c2f27b834ade9e87b9512ec61c5b99e2622c2bc9c62c22dc55c7b94a4dd294ed21)
(k 9 17 0x11b4dc3584d92e0cf17a14a46a6e1164ec8d8b754c33c5a8bb15a6a83e9027b829657a361ee4b4b08ad16d46d531372ae47c49a8229a25aa594114b55c555450cd3dc5853945c2b25795714f14155d872aa2aeb085284490224c5da5a7783dd574c424c3145f90217e4954b0cd17eb0855d434dc3dd3139426e45ccd13710a5b89b96128a24ca5a7615516a498bf1ee2ec6aaae90a522362f29f8369434b45a446c24d6915355ca19ca564394a1a5a25a47d992a225a5e8f209516e50d171663bc50c22ce312646ce50391575449197a9c826cf713f2869b91b2a44b47b8d716e25c9d8968969431b455c3699a25a40896a8a28a4b4b509b1252fca945c5fca797b13622e6284ba862869b852d4f17e4dc5ed4317b4f498aae72813624c5bb0e2fd392a219a4b8a2a367787b91b2a25144ece54ad2916911f25a1264b51716a16e5492b02fcc39529c9de94866a7ea08a8824ccd4a44f4a889a1744b4a516e24d290bf0f2b4855479564711590711ee4a59d1a44c4b4a9a1555a47182bc97296949120b54a44dc2d5293dca91851295b4718f71532aeb98578bd2e635d3d0d7a522e6a9af214a38d310b697a9ba7215125aa2985044a5aaa852a62568aa93d1434a42ae4b49b0fe13e5aaf2272988948e33bc3dc3bd292a4d5484b1)))))
(k 9 16 0x15915328a4ec51871a2e6493517a09690e49cc911f0ac89121c93992588bd5443243241d4870a34d46185e93e0a348c9d8bd2c5392e449c5349aaa213549c64a3e2464e456c489921925e9352b28b8564b114d2b2408ac8812a42c4a293e2e4f74c42bc2bccf13e25c48ca296947c97853d3b12319e097514c947c33c8f93b3dd870918c30bb3251f0b4962a588545d290bd0bd07b97aa1887136a9824eac97a4a45d88127c5348f8528514812d68fa522f4c309d98629427cbd4d447c0794d4a533c5345c8c4a725e87b85e8bb2042f48f1721794d4e3564a108d8e3112c482b48d11f09f0f69694a948528e319e24c94ab26880d2b49394d47189a8b914227c7509b13e4085c8579c6ac84f94d26a26cab8ae9b93b27c24d4526a4682cc8d1363d81664f95e3a84990e15a1262869d93e4084084fa5a47cc34a42ec6193915e27cbd30423423c49c23c8d1ec5c95e26c2bccf12709b08f2bc5291a5d84dd350952b6469460771f445c9b0bb2943dcaf624252578cf0af0af26c4a527043936ab97608d28ce304586323c5c89508d25c1165d94215b234a33dd5305297626c5784291f12e28c57a52176719866483f88d23e246779431431768b88b93913b246778ab9861de43a3e4ec9194d08d324ac89b92d12694aa212ea18458ef14228cb915c13e47c5e8a115d2704ed452a64f4c92461022da4684b55326c50d235c417150d5723e4b52904dae212694aaa1de50c93ab23684ecc10cf1ee262a8979137284810cd1945cc5e92d23c4dd1b0bd2b228655d4d2e55f12909308b4a51f09b2e412626d2911a17245a861c698850cac97250852d292a21769f95f09326c23e8ba8624a2552723caf2c521)))))))
(br 124
(br 140
(br 107
(k 9 16 0x99a52252928a58a34d42ca2ca12629aba8711327b9223a8f715624c479372440f7614499229e91d214324d50b73d404992242a7a122b291d4cd511830b12769e9470b293a2629e8ba93b0bd276ce8489ea524b14cc0c95d53329c2c449c9d1269488717e0550bd5ccb2922123274498bd55ca485e8da17a10212c409324b88f2e44d84493e2742e4a704093227a5e966429eea2894894a962561334a54b54452d312ea1921eaa8a5e25e4c53d0429455446489d2627b84e85487b0b71e53708919224cab0f513a1b52924a1291b4308479292a5452c52d04cc1ac9893aa593d05156b1944d9252c4b70990ab1aa2a51f0991567b847d3512b12b1b52d13d5449d16528a494495472c4bf04a52d2741dc1aca3a765885889113a51c9ba7a618264558b74f42144ea6628e2663b9622ca1569189595e24a24642a92132a39ee27a2a25257528e8f899a6a5c9e20a90b7172a38c22662f45c8ea266bc899aa21612a2539120ad1512e4ab94e1aa3ca7a0f551c1d4a2a7a55c23d511371e4b10b91756043ca3e29a2be55c850c9514588a69472f4929353dd21)
(br 143
(br 122
(k 7 17 0x55ab214e2ea2ac9726ea88acad24d428c23cb12c44989d15653ca197e18114d4a55b2dc30c8bad626e678718cf4ac30c33cb129e1565b91615626454851cc34acd50b113a2ac6a85897e5da5a2662a29784ccc35d45442dcb32fd1b0969625042dc544d55d4a3a4e09350413b1745596f1aaba8baa824dd5907115a1621862e85c9aaba83ca5ea88225412a24dc978175751aaacaae51c5645ad370e32363545aa8e2a2a1a5a1722a42a5794d521)
(k 9 21 0x1e22865f8a89761562fc9594f28633d2d0b71593245a8bd88b33c2d4d5068916504a88772ed2714348451d1b0b505daa28e8939ca4848da7613105fa3a29e559375448d9ee4ec55c9e93b3c42c45186794d1625985a95609528e78842aca2caa88a696a394bd1512365d8c949c17a7883c4bd474678b51ca1ca6485aaea1a29aa664891722c418788f622e48c4b0e30f6a387892116a39825cf110623c930e53241224845a8935351b13a4a42ca2f44390a2542b69894f23c224b52ac2f44748916a0f24a96e0853243dc99a4611223cab2ec2569688e9590994f4106aba5a7887893b48425d331271629491b33c484788ab2361925da6a22e28e968ab8969ca5a45aa9e0ea474122499caa88a8a421511515dcf11c627494a7628e8d97e2a20e2968ca959484242549752a2988a795127649c51d2109d16d26490a7a789aa578488204ab2d49084bd3315929a90a6a21416aa68a698d2b21d52135449c7baca0ea0b75a4cc9572ea1ee999513c41d5210c928e6a9354f42d43dc5a9330911945baa22a22b248c750458eaba8b53c42d67890a2d29aa3a04845185193225ad62ca544b70f60f6479472f49a88110e312214c9394b9135055b16122b28d515917e534b55442cca8a3627a14946d7513d4cc519ca13155c5d4c88409aa17244a9a2ea3956d1472d44ed350ab1aa4d442ab2908a891d0b88e2ac8b19512b240828c810409aa4dc3caae9881a4812d41d45a85a92a588588b51161622d4951125b5214b4c3))
(br 89
(k 9 16 0xab82fd573dc1ee3c4930a2aae4dccf4c451549051438d513dc4f4a29e28e97a14526a49a3628a9d8a889d0689495644085ea4617a5155738c1ca35959286a88a196b3c4514b11511d4bd3dc17aa28b12ec08e2924791b1593c4bd10227a5453b33d2703ba4e0f213a255450cf2a42b2a29761529089b92f28c5aa5a0610ea2ed2d2144c49326c38c4b4932362567b84b49e9510911169389938c46c8b8f70f749c49d3d23c38c539e25e83a93e12e27aab917176176938ab92629cd506aa5e1aa1aaaca4e3dc2b5290939224ec4c9e2097a961dc969ee0f6938959064ec9d14b1264d51b33caf0519aa3a89124e6a9022ac4c9c61234853d12f4a4214f709f2764e84296e0f72bc55d2f14b2424bd3b0b5524cf05189f16e14627a3b8971167b8d627a0aba7a344f725e27a9090a538cf0258394f748c91125484752f41223b89d17a5897217a2b655c9397603ba4252d2323616a0f290a5e4b44b45889d45c2a25ea4e7189691b24e948a795728625e11d3b2961021c6968959430815cc9794b5445b8a1a429385d5272964854533cf509baa22a27895b25a15722e16293a524e83cb1ea593712e34e0fc4baae26e4f84e96e2b25357728608f49cbba7612d55ca18a1a425151712709baee5aa367184e8274bd8b15642c4b58ba1625ba4e9e8a88ab89da962c49498327a296aca6e50cbb84789d97d1742c42444f97a2d44e92d564252349022bd2733cc3)
(br 152
(k 9 18 0x5895127454aca09528a5b8bf3c413a214214c915ab29ca25e90811b2ec95344254d50d516e4e8ab04993a5f85d85da424cca914f0a38da275450f24cc255211451942ec752c45649e92107345cc905ba562c49b92728d2d0750ad17a429370bd46c22e4987baae1265885897a12a5fa8a1269a8214ab17e34c2fc5197a27c5385593a1526788d8bd2b4e50978bf0bd28ce30a333c548a713a13d2fcad13328a46cbb3c49104e9921924889710213a28c7b93e2dc484b11aa04ea565b87b9c62ec635943dc2ec3599229cab0bb1563a8810909466a90a0b2a8a428f124213a5f89f1a412e9084899e2c425d1b0ef28e23d331211ca53829ca32153b0850851451a4594a929c3944292210a1e2538ea0d6678a29625e9720bb394474ba8ac8a89754cc45d3d5948523605193a429e210a4d5210f10ef4cc8da762ea55c908bf162a282fc1cd4527427422c792c412b28ca5899a7a4e90a15a4f84091b1624aa5a12a1c67284f491172428728f2127564bb0bb146a38b12f4c304e8851c6355750d51629082443caea1921c6485752144cc9d4f48e8648d50f22c43243c8ea96853d2d2544b44b479172214214910f72a44b4d511b2556508dabe3dca3871a5e9a855c51aca2f42e45f8bd244274d50911652e4850d52a453c9e92a04ea9646c908951c45382fc9d14e4883a9729a9e214e14e5c88b97e15a1524aac219e29d2b0930bf2ecab09e8939225e9c613632447820c3baae244bf05911e18ca30912549d05f9522a22a49d172949ca5784a833d752c457cbf13323614d634b297a2b25d4978bf2745d5450ad1aa42aa21452fc6785698617e30ca290228a5e85f8bd2a4e50a58a312a6185699e0cf28c4e9452c4548ac9762fd2d0a296217651c5f952162568588a94cc17e58830c5f8ad2c4498f2a88bd484f5)
(br 71
(k 9 18 0x53a667785fa3657c4b446d2927a4ec29ca38a39ee99a9e45caf09b9ee2ca51c779370adb1e9ea661333dd171374ec15e45c9d93d494b09512ea5b4a6a4217e8d83c47298f16a8d9510aca4a2864ed3d4cd4f0788d210e42853c9b943214f72422c44845641cc6b1227b87b91233c5897a27a51c4f5332b650d3b514b915f29622ea19370ba9de2ac69ab665c7189728699877a9609d4cc1dccf4dd590718ef4cca1a8e29263d1b1334ecc312929e2ec192728b116a1764884f8d519230c8552428e16d21d2953c61a5a0254bb244592f413e67a762a22747b9331624a4af15f13e17b21c9684292228e2c44395ea794e0c89774ec7711605b4ed7b04589d30c5a8a30912ac30c870459862b26a95ea59170a7090b3abd98b1652da4589d857af6ac91751ce304957351c4f533092a8e4cc9496d0b55849e857a9a27a515514ec2445a89eaa25e824458885515490c92b2969de0589721862ed7b13e9d834448861972324850b90c33c4a28d2b28b594709f56445c4f85649f33c5d922122348678489625c97a13e96a86938af94f18b14f276162bb86b13b0d6af94e25c719434cc5442c54525a0e34cd211214ec38d1b11b2fc4cd4351c2f451d4f286296718d51472ec29c584e348450c9d94b09b276bd84085d22cb994708b38ccf49c1c6162baa6624226661927296a187197e2962fd2d45c2422c42c5174cc2e461a5213a22e588a751c2424cc9f33c4a4bf4dcf5)
(br 161
(k 9 16 0x2766786a9762dc484c91a434c4f4a289f2ec4c8345652dc2ec9105249b2ecc921433c9794714521c2564a5452dc1364093e968bd49c2dc1626996a10e24ccf0872ec3c4bd0d107293e5e8439767187888725a5f8a489392f19e9688b92625a25a58a664da3a08952c5695112a0f1565271e21c65a89495a117564bb2156505a8ad13a2ec8555c51521162041a8a93893a5657ca3a5a1062564b8b108b93e7197a12b38d3b0bd22e4b42f4969625f98624e2ea3954908b3c411627d3b09108b264f11522d838c9f15a2a4458a748438c5947189d2ec788a706892b2dc22c2d4871994f4c304da66648d614e978789512ae29c12ea28789512dc409a612e648bb3dc26c53a4242808e7192229c4f41acf719e12130ce322c1165392e12e5f849c998d64197a5c85c85c82c5271274842c52f26ccf1274a4514cf274b11523546989b93e2425c84c8b12d49b12699822e9492752cac92109f1471614844e8b930c5ea6617a4990612145cbb09d16a27c25c588488b527c6199e24e45c9785893e4d86196e3545482a5212ec1334dc9f09f2ec4983996e5e812e459752a22c52112149ca5867a5e1522444e90e5c9c62964bc485172fcf5)
(k 9 19 0x4d497923236484af13705a9c62fc8d82fd1b244af4eca28908c328a1513bc910914dc2ae619c6938448a79e226493a5a0af2747294515915e2fcf10ef30c33c5f89a9864890e16a3bc71861a6e16a5f85a9a28e8504bf0892ec504a89210cf11b2fc4496a28a4c8a2922719ea11d13324e12733c5b8bf1929b9369695713324c2fd3b11d26619e939221de5cc3bc55ca3a5a26d3317e2d60ad4b4ce896a426053315959537056a4e2fd3b30c52c33d2f26624e4ccef1292fc2762a2978772fc5da367a83b87b97a1ca788b50aba662668b92f0aba9a4cca89250e322e9e9ee1ee3c5372142f52117726e22eab89d055c9996e7b87b9561ee948bb2141924288ba921ee325332523484c8b71c61325f8cf13e1225897aa287193728a0b59c62ca4b49d4dd3319eac9294acbb95f1372921c64dd2d17a28a5fa8e0b28bd565330bb0854a5451591623c4a285d9292045aa5a1c64cd2145cc309112d16a4d8689720ee1726996e16e5d8cf12b0ee3bc5c8a389138cbd49c4983dc5fa8a17e4dcf10813945485885489b1dc2c43b9869685582acf734c678d225a1621c63ba5625a9b96e1290f72e42ca7ba66958bb1de38c8504aab245c2d6788a910a5c84cc2ae95a8a4f5591450e51e2ac8a5a668b872a5e49c12cc0a6e4889593326e5b97a22e3bc934745447782ad170ee7194703f8774cc4b5471511574cca395f4ac4e9861de51cd31470ee56ccf0a88cf2c45b86797216a698a58b151c2c44b43fa6661806e618974cc9d0a8a664b5294dc1568b9272ec26e09d16a8b9472c52d0b148451d1b2fcf562c6b)))))))
(br 152
(br 108
(k 8 15 0x9b8156baa421868d8f756c56c9ca5611624c5295b1392f44b85fcbd19a4f8c913d2ca14271890a8e2669584f87f56cc30b311e116398c32c65da8615627c23c2acc912a528b312114a12a488af2ec1ac484ab1661565889535c2942cc6b92627c23cab0f6669521ee23662c9114a5ccab09114723cbb052956599c627cbf85ac6b0f66b83f88f0d6a18618bd162106528254832bc2ac9f0a527a5acb34ad270850ab2f44f42cc9e97a24c910ab12d13a9e9211626b89709d24214a9e8b112a5782c53327c2544f8529626885289715b0d62549f09f0f52c4529666683d5872be2a646c9528a11b57ca513d13d254a28a52acbb3bc2b428a498652a45284f8f21ea294a111b2561ee5593a0ef4842f6909ae27447c9e8f72cc2746b08327c8b08b1061ee958668d64b8998558a98ab4cca2a7a13e9385682893a6684fcab0d60f25d839916908669650c356d1b0b314a4ac9391d0a11ccf7214b7)
(br 88
(k 9 18 0xcf8f727a15327aaa826d370ee9b93d244244e31562668db4a2aa122b99372aec68aa9252a624a4889527a36849d6524a24a528d711b2bca90bd13327a3ba8a9c835c4da8a0af256524b29734e51b07938c27a17e2cd4548c4cd1b14727aaf922ba8528498712beb294d26e4e85d95516e1eaab95f24e2ae548152a3aea1367b82cac493a9ea8a1ee6989186b937136af82752b34d334b419457c4f45d8913d448d650712f5451551a554c949370775153f16523e194aba722ae5152d0bd49c2dc4d89b9a61c6baa661864a49b96305f18650c9b92b5149c8af8a12523dc175451264d895a4e3f85d54514556c7b8ba8b74cd1b3941cc3d48b0f62f64d8ab0bf23e5d85c91f3dc2dc329270bb15627cb914726ce30f72cc166af97b139156b9845a465553d137171554af8ceaea2ad3308f15e2e4618731451ea2e4619760736744f8f70ca4dab628e1ea26d450f54cc284f70f54f45b4a9a3e1ea30cab1fc0ee26c77a662fc1ccf52e615e918e31ee8da4227a1555245153727a3b849ae628a28aa3815aaf89356c698d725699a5a1722cc9494355c1dc1847289d0ef1d49b08f35caf12b0e624c4e43f9165d455a3e0e20e23294d0930ca998aa91b28a49c96a5655c4882454d5d426e2454718109f5153323628a948ba242244ad3d4cd)
(br 123
(k 8 16 0x47c2ecd10ab15215647caf3242ac2bca92fc6985585d85d9026a824cbf13e6884795a1265784f9664d82844b4ad26c648a913a5b8718bb25650c5989b1271366883f89c95250cbf0309a21fc4e8bb14247cb70b70bf2ecd32943129e96e27a558699e24295723e484214af13d28423e528c9274354b29521924885b8ab11657c9389f28626ce52e42f65cc9314550c55d2b2b615b2ac0c22565cca18d61722faca55cb711e1732dca19272cc850b709d26c5688f040a8a5f8b34b41569588f1662fcaf09487f2ac2ad5347ccd)
(k 9 15 0x3349085b8bd1849e943047a86b28579230c916e55ab61262cc5c85f8c25940d73c5650a999a2aa9089baca3f96e27224c24d2125a778908934f51f0b091f3bc156998909662fc7f28e3a84fc2b53309f97e7892614aa2a520da2443f896a8a2947a99a564358952ea998ab93f2668f8618f10c317e969450b70b74cc3caea0b9514514bf0794b53d0af17e27a0c624d332dc2dcc30491b11c4a50b747ccd5944f430c57c2dd3d2549784d9452fc8f9ca10a3d43d455a6655cb981e53d0f64a49395e47ccd1e2bd855d9f07aa8a2b696a7a2ae8f81eccd4cc4cc9691b1e5231450b707726e23cad99a12a5585b8c317235a664bc9f2744fc499363d54527255c77834c9b4b448cb313f25a08f5549689d3bc5949ca863c5591391522b25ba3e4fca38ab24650c7531a2e21de3a98d1550cc93696ab6998478699369e8ad9661564f51f48447c9e855ab69783c91b0fe09b344a18e22b4f124c5c88f0a51ec2944787b35424c3f95612627a4a88f3242e44d90211f3c49e95723628ec09225f9762ea03f9ca5eaca0b74cd8d1372741243bd334b4b9a5a2ec5c8b99222725984296e25a5589993a25a50c5c8bd07f2e69389395615625c30c7f2dce50a512e2ad454f44e41fcab19226c5d89f4bc2f41d4ad1522ec4d8c914716e0e25e87919214323c5089b13e5b4ad30c13eab8bd1425ca4213a1522ac2ac8117a7a88309d1025c8a191e12d20493054a7e4e48d8ef2442dcaa8b91de50ca52fce3))))
(br 142
(k 9 17 0x3dc0ee3d4b11b227aafa6e0d94dc949de38c4dcb194b1c6928a585489b14b156699ee0965e869a660ef5ace30ad17a6c86c9861025644ccef2be49cb107baca564998a5a6e57c52d571714f42f45bcd916255d452c25ba5612d5b41362dc9e8ee1867a9621866987315e9983b83b9a619a4d9ee28a1ad294ac514948f120c1ee4d8c30eeb989292b12d4dc3353d1765f82c4908cd28a9992d1262662bca491b28a4b5293bc1374b48d896ac61ea9981ac9b4fcc30c30fe294458932f416c9997613d48478877a5a5f9c6aa8a28908c393d55c4a5452727796507aa4212127c1e2b296e6c8439264182c2c39631e249c9c9454a4a49360bd2c40f519a21d4b4a4789262ecbf07aa961623652b06b24c34cbb1291e26049b89b9624da662c64ac30c5e85c92e4589312b2dc08ec397603d49709124c6b5ac9597e025d8727e7a93327a6189eae617d2b261aca24c9b38d4314b0f52c4968af05cc934e42e5214f44ac9eaded595a778b71ea4f49589b896a56618af15249c1ab4a5391e2a19b22c654c22d2d15326c97894a364ac60c9ea8627a939c625e54cab89ea9655417e2e4a916e29654d27136958938812bea49ee17e494a18a1a7a5d96612d15e589651565849b8f509595e25a13e224b0a427a8a19265252903d521272272252909371e4a29620cd595331335853d13d2a614a558a9ae617ab684594b0ad27c16e449561566189e92d2cd370ad162928a282dc992c4788814ac2f549364d714d29216e11a2dc3c48b5ac1e2419520bf5645657b1592ae5b95616e5ec564a90bf50cbb4fc1de4b85b90616e558aa9e22aaa185b8ab4dd3302dd375acbd8bb1434a468858d43143564f10a916e55c3165bd575cc2dd4d29255a721e2176344ef0ef2aa388b189fae64ac99855aa61569b96e5242ae549552a65256d4b51f)
(br 144
(br 122
(k 9 16 0x14114115b0c322d7538c38c58a8e1169487185baea4a56105e8bea5252c8b27e0beb0e9fab61362ec448e3395450e32c29982b4b155c6b8bd2865054714763428635d472245145d9261de50c26c779621626ba660b7334548bf62c499411435b435c892b42b4a1976044ab66190a2aeb08d54a44da8e5089496e16a44986948751122e45b95a13e5485097616a2a44b97e09b30c569622862dcbd38d5514517a09b56c5f9761865642d54515b2ecd90d928ea08be822d435042f426d4151c286a98b15144fd611595a42cd5b38d2515513e22c30ca11362ac2dc4a452d4330c2f54722416ed098b36430d5f0ad98635c558a3abe58826c6b8a198657d5515699a6e17a26c4982dc6185b8ba354e32846682fc77976528284b715f2ec254cd36448c5b82dce30e32853f085394579720b592523c48d43171284712d2554284284b75d42341c4e50ab33422c578921e428575624156389725885b8a51552c4508ab0a50a52c45b8ab30c214929721625e87797644a7a0bf1de2bd5b15227a2a44f4ef5ac2d42ae459552b644a860b92bc5faf615b50c0fe45aa62aa4b49bad65b8aa85a5432fc969412ec4dca995716b2a69e9332ad1f)
(k 8 13 0x1a66341ca5e91224a588b9937136286a6a86b097625a718719433645ccb795b47d2530c34d4726e2869998616216e71871a6e5e857cb14b4286ad96b2f68faaa0d31369285c9de5787789b08fa6eaa94d11f50ccd0b908f95b30c6ca862bc16626e14a6c91e9e94308f1722a6ad9371568f8a6a520af47c47c57ab6aa99ab68aa84b5290a52c45ca7a49429a5555b2f6116a1a3e30a33447d9514a14a9684dc668b13bca1a7a6c89b83a92312627e6c8a54f450c54a3e2c294856d1f5556d35c25aa39370b93dc9484d91e5552d0b135c59a7a1361369b9c60c338d4312d16650c6b9262da56c24a6b8cd6142cc9bac22b63dd4309538c2dc668969ae9e9b21c62ec6c8f72b61de1b2598b097262c294a58bb50c4385999a0e51fc5b8ef30d3d55d4502965791e2ae2e6a59662e65083dc71ae63645d89b50c5fc779562be584b99ae9e89e89e97aa28b983c85595e6c8a19ee156364e349527))
(br 146
(k 9 18 0x5a85e858ab25e9222844dcb18ab47c2c49e9b29c85e9ca162364f10a39633bc176acabe34c57cd94b42c4afa362c61594dc25aac9666ca966185882258f2f45248513a0d32445a85b8a92f4a18852e42fc524c31413dd9d1472522745242f489252274524852e45649b604604b094a17628e3dc71aaa4f426c8f0af93d29454966968a18b71624f4302a18831a25843b8b196e57c57cb31de529b2a28618b31362fc2e55513923c15661a3e578588c09b22523648f848a7a9c858850d1f1b2b192f3c429258826e569852c2b18488b14e4585813654b0b1ad20b7654529b2968b08b10b151c364969614f43649d0a94a54535c2c42c5450c59621626b858a86a38508ef065d6552c515832a658cd714b2cc186b2a861ae4aca1a8e6c83bd4708f594bb15915916c2dd7305d9624f48f1062ca558a99632cce30a39422be564b3050a564d9630b338c478514bd14b364a489c8d90feb2a867ba4e2961769e8a393d2c4186c58c09592e2a18a1abe49c5091f3942d4bd8a084d96aba82ecbf162b48a393d13d56c51cbb5143945aa961a223e50cc313d2ecd94fc0b7364a38d611e4dcad8ad9292cc5a4a12c4438a297e8d82845dad21429e8891621522144ea8a15b2c45f8e30ef47cb50ab17649c5a42845289d564b70bb2a4d94b4f5)
(br 148
(k 9 15 0xd312d5b42c5430b747c2ca8f94d11f5540ea5893d4b48faca2aa6886895525a528aa90213623e9696ab699a0bf11e4f4cd1de578604b499a4cc5a8e52e414a5b53930216d554f11550a3adab4a5a0a55b4d908fad21fc6cac62ee4e46c8bba5a2c2c0a964ccd7035cb5a9655c71a7a27abf84f4e35b42aea196627a534ef09e9b2b08a1a92938978bf8d708f0b90a524d4309335d6514b55d3d1de0bb0e330d431ae27a779b213d24cab94b25a3bc4f4d956c334428d114355d5505c9de1de5882e4d114b48cada7aa485241aca499a19a30d5721430c669b230e6ba56a292b27a27a6b9372dc5c8bb0b70ef286a588130c0d950c5145da7a9f91b0b73944f45d8d14b48709e9b21b24f4d11762e828ea59863c8c885aaca514b71024b42ca4b471294c30b728e3653d13328a5c8478b34dca192b23e2ccd925a26c5a9a21272dc2dd2d35cb10968b3093256a29a29785885b85b96a0e254a5a0b14b55709d52c5ec5849ea864b4aa9ca152274152b4a862aa50ce5292a2851c5c545296aaa365f85545252d2ca1262e569504c88a494116d29a958a0a3e2664fd43604302d482e9b129aa484d92b0994f4a4b221522462865bb621361ad8123e4484d84ca8a5c84ccef23e4dc225431275244b49391b5b48f1372d25c4aa92d2da5696211e23e9f855a3627e5f89396608910a5b96d4b4d1334f5)
(br 156
(k 8 15 0x1761662ed3d266a1812a6c97a2c49ea6e17a2b25094715927a50c5b9c60e34f4bb0a196e6c89b8719b21c63652b0911b29e957059922a4a8a1375645d8ab47cc30aa871a5a2ec244a2a92619362b21627795e27a50425a959a2166a48344ab47ca18c28d13021a2b694114147d3713d0b33645351f2442cca188d9de47c5a43b82448b47c4f4c29b29b9620529ee3b85588f166166a18599de6c88d94324d4533430c0bb2f4ab9c6a289b14208f156b985cce32ae28a588bb1b2a18599433bd3d1451730b362d3d09b50d4902c54d19a5f4ba9454cc28a58a7a2f62ac5995338c5ac599432b20eea99ee95a4e091244a48f12ca4dc9514a17a525452aa34227aa48b1a6e9989ea86266266a296f4acb113705592aa69550b73c46aa3e14a1536153d13d5942a69e8b6943294b2aea2de2ac9ba9a29626eb192f0559deba9431434f545364d7)
(k 9 18 0xb73d41528f92b27a27ab692a13a9789ea4e0cd47c50b020a916d26ccd0a39a628e2956d35c2544ac14ad8a7a38a8a0a52a427d5f28e7a8a987a98b155514598e20e66b87a8d7284b70e349cb109e85896e16e2ecef3d44f54513d34cb6871a4e688ce92b0d13bc4acc88998891762746c9420b73225b52b23e266699620752aa294a28e226642a7a2664dc4ad553c4c304d8b734447cad9621a2778588559a21a24e8428715bc555454ac16a16299b62089675811b29b99a1c61453dc675474ad2708915217e1122c4b69864082ac5d9de214d107191f2040da4083990a6896e2aa2dc26c8f0b747c2fca91c430c5d8998e21a2274ef0b113a2ecb705d0e22ecd9284f556457cb685142e962698285331ae335331c4a6a8a2666b85a85b51cb10b736537035d3d2747b8bb2fc4dcb30b69867184f5592c6136b6ab62b20e330c3644499a9b84e9ae7786c8508a51b2162aa84dd55334364b3564166b68a505894a30d555143345895e0b11b24f54535d2b0ef16e1deaca3e0da2ec57c5145a89d51cb10b138c5fc4ad972e61c6aa895ab61893653d0d94dc56c2753d176af96e09d28447c610cd3642d48f9a22ec55468a7a7787185f86d47c2fcbb0b15145a847c7126e162ad9b2549eab884d927246564564af8b328e4cd8b0a299a2745f9ae13610a5b47ab161c655d270d92465981566cb2e23c5dd3335d3d0669772b2548688cd176176618225750b53d5591ae77a3ea08a389ead22d45d84f4b156c3d4e31ee4cc4f4958ce98b51c51cd749c1ee51d2b2661ae9b9a615a1c6308509760bf2ec2fce314235c3351f22420427ccd10e19a578a124e35ca29b21aa5153d3bd49))))))))
(br 123
(br 139
(br 142
(k 9 18 0xfe65c31455cc126cb187708da7a5783051b0b72e52715727aaa89394b0774e478a4a07712d20478a960ee4d8cb9568c81525589b13f24d310a94b415627aaba6246cb0855aa615ea5ae6182172988a91314a55511b1315cc4c466b1652d49055a62266c58a2941262b1a3214b5cd252fc1cc2b45482f45c8e64f92e171119584991192a4a0931073364b708a88ca8aa492d12d1725b85c8938a9314d920c3044641e28c8d92f49485b9723346b04b5571cd312ac0b50fa8c8c52aa3c56b0224b73046682d98a2624652d55c9b0608c520c2d88b03154b2625ecb79060f15546284f9334c44d4529561cdaf0bcaf16b0628ab8e62d93e54ca58988d92bc9f18a264528529722ae4d9061e22e48b13307327c970b918228a1622e4a4ad68c93134c7705d4c155c7881365b8c5515192821415b5531415cc62c62d75129594232c5ae25b4b98b292961d4b2fc25a15eb7ad62de3654509b5fc5bd730c108b0b64d88ca523644a4af1e2ab81dcaf54c2e2c596d27a3169499b0b95cc2bd970a532eb7a9618a304788a5945364a9a4e59a5612b1295acb70b70a92e45044fc5b9e25e85c99a152439563161532e4609564fc172558b74cc1723046a82692914a55aae54c4ba564180f657af61069586aad62664fc971dc1dc2d8d31565d83994907351415e998c3a565ccab0c5aae514bb0f1272152948b693d2924fcab5ac3142ecd316ea997e15617e2ad632561575ac8b1532ecb347c09b292b985baaa9f84fd310aca4e5142ad3f3645ccaaa3e5242725049895625c5f91f28a8cac61595b42f5611194f4aa8cb93f0bf5dd314cc2aa26a78827c558b351496896a9a8cad62cabd9274ac3142ac870bf18ab692754ce3)
(br 102
(k 7 11 0x5091f0b9095962ac89326a0b156429298855a3e50d413045991f2c447c2c559304468a1a6a286a0a721561c65094314147c47cb71572bcc945413138c2924d8af50c564ab9451555242856d4ad1523e9488a85b9924a52d)
(br 147
(k 8 17 0x2962465651527aa08968a0a7a8c88c8648928af1aaa693d1e2514515252f4464c923c8b1651b25b8d306c8b720c6b11516112228aac8b9ad608f2f44c95e8c96608caca2848f048aca21c4718722a49459a9211e35976147176698b283056520c21c2789f0be5ccd3214214594f116c2b292915252176a494202d8d518217c3316eb985b89f20caf26d430969da4c4182558811413245e855883068aca4d96e1565782749b1565883b48327d190af0a997327c831a614b65cab17326c26c96ad6788a585356b46425a78ae654c929662864c42ad472a62b2b2854d730ab51d490ab325154ac62c91852a3626c2d8525431232feb288aaee17abd93f18754c455632ec565731061364fc2feb296150c28616c9b27eb99632a65b851d59147594b0859423c32443b2e5fd4d4645251558c17a8ca6622aa992b2ace3)
(br 152
(k 9 19 0x7685f8bb060a6a558d513e0b3314a18932c5151b22a41025d89313e2b427cc50b1a6a2acb33c453447d451455942b28fa661922ec2c49a8f11265141d4812fc2f8498ab2cc2cc9f55d191212721160a99824f88a992418b11192ac27cb74ac1aa50c4acc920d5b09a9920ab324a91761166286a8ee15622cb747c1626283b9924783249a8ee232558b10d52542c4949522864997e17646c4f966578484b11224a46c89084ad57286cf89618ab18af09997e09671943594a91590a69352cc19c9f116628b73641da348d914d484689594e42fc9a8ad13e4ac598ab9a2949e2324152344595291622865d8c967ce503482a4698d2d48a69353647289587b3449c9e22c43c529192166908ed13415529a4d5571575645085dca94b4f11da4848129415e729150912362ec4788c91658854858a3234cab14509d156284579ca18a2dc55a2a6484ac5151f1b4a48bf3b4454d506c95229aab8d109f484a28b2921394a50a10a2aae42850a2a0beb98515772aa2aab19591215cd1f0911822a4908d3524812e455c2ae4b4a489696ea2925062a3230425aac955484e32362425c962165157344e5182948a51aa0c11a45b89f0a1aca2e41a4b287b25eac84bcd14a4a51590aaaae565292042a44e854957204a4862ab22e54105f481524529392526a9e213e1ca083305290c1524811222840752ad4116e5c824d8b07751456d1b1554a4b10285492e2409290b951cd545414a564608d21e2286a4a5213e3c8948612841849c9592c43c448a324f427ca48a4916204b93b49b)
(k 9 14 0x599b24a44ac928b8a722aa2cc698aaada10a47c459651b2a1855543495293c42da9493924a364478b308b17623e6ca863244d86ca7a9089e8a18ed2920e6504bd494484768f147c22c3045b89b3b5290811492144a4b31491dca096502dcbf1cc558559a65e82ed391e21da205492428fa2a14716e3654114d23e2ae2ae8fa82408ca8959435345351f06d1b2b28b2a92588a69571211a4a499229a08b2642ac8f11f2564b89159423c314b3156a08459622464f97a8c82453908936426c928aaa3e23e6c82ed432c5210d927295876a7a0a13b48f9254a426c5e93d1762ac2f426d394942dc204ab2da16e2ed431a68f8305430af2f46489c97b2dc628d31553c4314aba9295a2a2aec49432ae4bc52d4712b5049e9ca0b29321652acbd13e72a661291e25045aaae4cc92b0224a2f658a421411dc3483b816e22c6b18a4c90a2c56514108b5dc2dc458ab5951f09117e2dc598398ab1664b84b87327c1cc8b08b2c4bd51519564b9)))))
(br 94
(k 9 15 0x1e20f14d438d235241569e87187747c47cc1256ac83b949324564a095115928e50d492568c8a79531325540693c44fc9903992e6094f5652b15152427eb9a7217629e2ac5da7a2240b347d593c49c9228e83c43244fa922fc6093924490a7614f4ac24455a920b3256ab84e51f2864898203ba3ea994313e1c659a822c44ac47c50d2b11f4d55911f5240eea483b87156447a76788aa83e82b47350c71a76272324a4a3e56521078878a5697895a368c87183b88d9e2598a713b1212ec8f01dc5b4aca315629e2cc558f69395e0e64ac4ec9594627a2829392b2ac27c4c84f88f92b544a308f8e2236629530be98a50d2b244166488368911cc8d16e34d3924e4eca08d2a488d25e25e9f89fa3a54d3d13f1660e623ca99561da24eac89d96e35a3e1a6c4956ac9552145089f0d30d35649714324456442a922352b3c40812ad410b18b2a8a9181acab49d4914f17ea3851473165162a3a560b2a9e95a5e8c828a8f95614749c6b039afa95892892a722bea494123e9d84485387321449ca38ada464788f83984b4ac9702586311e92a76ac8a293d12711aa48599564ed1d484b906085c94f4ac9293d12b5c41564889f12623c60a7e9c85989f11f2364acc90c14e4324a11452c416548d3924e4749d9412e54912723612e9589f2be0c5a925591b12b5844ad452e2918b2a5e0ea5f5354644f451cab2e647ca18a2ab628e49c97864ae295895a3a0f624d3b484d7)
(br 114
(k 9 19 0x6482acc90813052f13547ca088f9621928d88c9312b223c6492229c4f8598852ac2c4bb52419224549262484a10b14b43244884e8915051f49c3c447d350754c4948fa0a4a8228eb283054916294a4e262959361c62ec304a08989623c4911351f494a7609933c2c4bf049a5e4f42642149b1654a41f5492769585593d27624c4ad4921c1664c9492728f84c495ab216150549244c14740e205b24c4689f08311a26cab3044a4890754643044d85b0c14649955c1493c4988b617e9488f2c40f6ab87711e6484c4b108e9c66091912b2fc2acc924419e3253104188f32467a9e51c3253b13b48c13a64a3e23e4acbf28c2fc38c93982252648588c94c44c51d484af0264ab122ac8428750992ad4109921c47c4d90209b2ad1d06911f20447c4da3a0b647c992dc1d455c14642a7623a8f96e5f88c93e17626cb113913e23a5b84085988f92228c995042fa9c96262808525cb71424189110e23c20ca712b2bc49c2dd3112b464ab0ee0bf5ec9089114e3182848f08f2ac4384494e274bb14929e18a97895a621311c448cb747c3182152b2461dc53d1f464a3324b9095894a626244a4b9129564b11291624084f9121722ac910a186d2e4990b928409b26426cb10feab8aba529c8475591621491a447c9911f2e5410ab4e42563fa522861292cd3123e0ee958be92f2aa4eca0895a4647c5b55cc104c96e2ae5787191b24c3d8988594834ac3588f07f2fcab324cd)
(br 89
(k 9 16 0x16e2a29885c898a3e8d878a5a1429c85cd312ae4b48fa5e0b9a823c55949c4e543098891942246176a0a3e5c8474aca625049383b5311271aea0a3e6082445c89916e8f85da4678a7e2ae24e98a524641274c4b108123250d59172204b13044ca4e24c4696b50447c9c8a993f2be98a3a187187564564ab49cb5a5228676866856455ac62bcb91412869388c855a523b4a09ae23e8e88ea3691a920ac8a0a3e4a4cd23a49c2828f94329ea4846446a3627c9495e35cc11270ac9828e893899236578559ae78a6a05cd3155d2f0b915748cd70a091d52404d93ea48ab305592d6938558ac9728f83049f19e2349395e908a98938b90b9136334b112d2462bc9f5640992e4668af5652f0f114f46449c994d41e21e26ba6a4682dca788ca3e524b91367681a5210f21272045589096e1822bc8d2e4136b99221311e45c96226426455cc119e07147c27caf2e4f147433429e5c83345b2624d8bf0bf4755714f35c3045c8ac932578ac827caf1ae26c5faae50c35d3f2a653d494a52b)
(k 9 18 0x2842ae6aa5e52432428e4d95309b4ad4917312b5653b1412a65551f49c25e64813650962a38588acafa9d85653123e1925252b54c4682ac1ccbf07717e51a3e26c49ca9a86a08a1825ce317e9d898ab624ea485095b4944c44ed732ae2852b13b1760d328d4147cd509595750c50a525c84ac93ae613129c518b712b2fd571494ed1d09d8f60ee2e464ab61492ae9d92626c47cab0a31922ac948d513b4743049b4acd70938a98af4c44c49b1565889d82a6a49624ed712fa1624ed891327886b8ab0a34c44c4910ab49c4c519324204624f147428a525410d70cd50428d491411562ec870539821c4913244ac4acc90c147d39060a621ae9c94229235c489a90c1624f10cf1312bd194d4588695c454d491121d43b4810b12343057d0d750454c558e347435c49ca0a924c4f114546423260a6a1ae508aa8559ae17d35d451274ecc9484951430e31ae908b993b13b09b1594853114ead8aca3217b4c42e46b8af4854314324271a5e14ea9890a9215b1c635d2f1234649da6a1494c49493b04da6250494a862868c95326a9384a4cd28a05899e2dd310cd5fc9b04697f04097f5649b284b90cd21c2629680c64d98242a3a09b2feac91d26209899a948989aa2928e906578358b94ec26cbfa4e12210a4c49b0a12e41a62ad532769394e1325142425c8d326a9d82e462aaa8e85c99a157276408588d35645f44bd5926c174af1592329aa62262146a493f2761829aa4e3b82dab5a521aa408524812d68e8204d34ec2924e48c8b92ca2356d1392322345c8ab51455c57a522928ea461421425c9da0d52924a4c12329a88e93549cd74ac9f)))))
(br 88
(br 144
(k 9 16 0x12eb58b5829d590d23658b23212726c1cd3b57c49c4ed59524c115b28649c8f9232ec57cac9491761cd3f08c8a3a92565331334fca28a8a4e27e4cc57d6b2868b82cd6f4ec2ed2323c2cc4f811711c7f204398a48ab8e656c770598c14ac4d8eb29d5f14323e478bf84ac9b1660fe1cd4311e23b0e2920f250d551272cc7584da5647c7f07728c8107723e30e8b8e60bb50c8f16c26c45d492fd530469123649388fa3216613328ead92f26c7792717e35c3708b8e551ca89270448b55cca48bf54c5652311f4cc8f12711e47cbb2ac0e60e65b838a8e27c28c47a461de2f48909715a1c48150413e5b851a4615a1c4811668e82042bd1723e286a3a829285442f4af154154448439470a32045b8ea92975564b9049c812661024792350c5382d24fa866b8bf0ad0579122ec5f92350c539ca0d618756c99aaa2ec5f8ab15b48cef145056942a19660af50c544ad5b42aea193b28e1690a313ea8871186ce8c58af6257d0aba8651497856a8eaa8a2956147555234ac2aa51cad077ab65b52352529)
(br 140
(k 7 12 0x4ec304494b30c1564baa462be51d1b1430bd1595aca2a760a74ec4ed6f24e3184aa8e2ae2a25e99912a978ab8ac93e4bd294ac1668d92913b2920ee4a8cf1512f52b12927d712b22acb68b92d2a38ac8ac8bd2369788dae2a88c5a922b253d23159246a285254f256544274a4a8a29e978409494cc4c4a8a8e9489293115951ca795b047956919290ab252978ada6625249549504ef)
(k 9 19 0xa185651f5148913b266a489d0939231124cd4923e5589d8394b49564ad8b09ea2e51d4527e09d304565990c118b5a4afb122455312503887f13627409f1462bb1213e60902acaa622e54d1b1e4124c8895877aa6ac87795f24e8d855aea1daa2a92988598891de524991720cd26c19a4d8a74ac24e5b87935c11ea48d712748c5b8ad8a199a0492743c97e2b2478aa933246322a48998ab58cd70ab17230d2b20517092840a5e25cac8c5aae958a0891a864951727e47445d4914349c4742344d88f1262363fa920b65b8972b41e4992cc0f229e5984093a5f8b914610210228d7b062224c31172ec46c46c16d4912515c999021669199a2561121749b17e53c2fcbb0cd46c918c615115e52456d233349f3bc48c23cbb14917624c4c8bf16c16c6116917e33821d572741431d45b2bc1024d87792b1662aea18b646c9712b28623c26d1b5a52b25c5d8b31261022ccab62c62d230c3554156c58bb13646cbf23a24a2b54904d98633c991fc28e564bf1560fe53855a4e48d3308712e2625b94672a5211e27e2289595513f514b89022b20ee95aa65049889595f28648d4909b256938182a28a298646c55a56504950ac8b920425d291290c4a4e91893a36a48a491b25426c46d495c425e4d94315910248d29097129204b724e95849c7713123c102938fe24e5384096ea996611e1ae2dc9f0d718c2055b14529235d2b23e09f2049184b96e23c50446c47abe24e918fe2462e447a86598ac93d0d725649d490bb50477098abe3045d9272864aa2e1875149196d1252525145d9711563045cab24f42e222ad203588f20455b221025ca822824a85586092a988505751432b42ac2f891a366081ad1724e48c5d52b15f46ccd1414944a44885691a1f4929592ed493bcd9)))
(br 108
(k 9 16 0x13628ea18b74ac2cc5ba7e0fe1422049b16e4f84087f1562844f49696e2e238a2e15e10616c2dc8154c1cc38d2b09526cc111e25e559de02899a4f8668ee19a4bcb912a14f2864f88b8b727e24ea48a32cc149304599c623c559de4c82ecad15e2ea5c89548449cb949cb316e21c4aa7e27eb882cd27266a989789399a2dc8f835a862551706b0552ac35956554ac8953042645196e12d1accd060a5e4d9de04b90a5c82dc852d45584b82e49f1ac23eb59272ac25c4fa760851ac9b0a993e4a98290902a088b871850a5616e505172656509f9664ac2ec5c9de1de49c9d899aa625a959460a1182ac93145c27c4a8810a0902254ef22e97861829cc158433c538bb16619e4783f98615a4689596ea985d8598ef13e609560b324e16e4f9821665688d515213b445c2ac4c8a330c50cb51592425b8aaa5613f1e44384da4e28c256409711569781025ca862ec66866a4e2dd1714313630e24eaa82d543276ac8f229c1e4d713322e49d490b724e5b4ada7e2aa95a424f848c8bab204d99e28c811262ac5ca5e16a1023c87d1422b42e8752e26689f89b16127e9389389b2bc4acb7484b30a31760af27c2e4b7176908990b915a284585491492642345c902668234b9156979de9485b81dcb7564a182e44ac538ab3048115a90897840a2e16e4c494a560e3565490731862ec7185a96e1022463c9722aa50c5c9829093e0a313e5c8af0b92ac4848d1211725d85589f15524c5b95a292488993bc4f40ba9ea920baa08499220990bab8a5e04c8f2ac9022522e4409461c62ac3045b8d22e42e41363c8558ba4acc12042a6608fa13950c750792b5212cd1d)
(br 92
(k 9 16 0xef03a9de0ab2052f0651761d4e5035a5e5249f21c2244c8ab0810b32ac7533406b264ef2a65242653f1ca5f8518910bd504438b70a9ab24bc2b28fa822762f6a096e4c85b88fa9e50ca4a3a23a2aea495911d17a728aca5623a1225e9de0ab30a7793f505230a19592f447c9992f27e3954151c2442f4488c16b49581c4ef18254c95b32146599493b5390429ca2a225e4897a12b3045a86d12f2f430d510bd524810bd1de2c227d2f1667688f8bd0a326647c72ab211e48c8f97e0e547d2f505190a290214e12525c890792bc224751461463882dc4acd32464188f2841e4518711a640ab209b3bc598599560bf38d1725c8917e558558d60bf28c7511e12e23e4cca31c66184491a40826c8115e25ccf08108d1c66684b99e2ec2047506b3049f05513e24a1125692e23c24e4087511e5197aa08408a4ab22b2182a488d272599611174f41669eaf207522e61825d3f2dc2fc8d0972f41d4bb55417649c9f22e2dc568bf15e0c127c678b715e2ec2dc9b21c2045b92ea1a3a9089182852b2a2ac9270814bc5183489fa461e434c50d2704fa86555510999362867195b11e2fd3f17d2aa9590209f16ea1853ab62fc8d484292408604813345f85fa8215b17e40a428b833c8108b90a49d2108b8a712e358204cf12e3ca5e13a33c558b70811d4cd146598558909a6133564a303c89d45ca78aaa8e2668d93f0bb50c9197e1512c2408aa9592c29085584c9a6bea5e2820d32a2aa902089205490438ea23521334ef1230872c226651ab228609934d5516697813e3a89730c5584b8d290815e3093209b27c8109913a5b8479566684783a902102559231172dcbf39529)
(br 96
(k 9 18 0xab9550ada462465b89b09b2a6b99c61c6a2826c5b9ca2cc5acef2ac2cc9788f94929e77838d2f156728274b327d1922e0fe4d89530c4f855a4e45c9193b1261262dc4f89b12f2ac890caa922922cd2713b1569193123e11f22493ad65558903596622e484a48e52a655859a761532cc3593106b224b71312aa1c6a4936ac84f8559de5ac4a9491660ab5ac4f94513326d210ef09713e35c3ba421de5f89a2423bc634644fc9984f85f9662244a8a28d6ad8a187286b38c49cb303945d38d5526c27c1665b9c69d89d06b25e3345f91723e55932a0871871a820a092aa985783f88f8ee4a89194e24ce302b92a16661902ac91b1561272546b141173099504e32362ac5055117709554cc49414c42cc6ba929e824ca2a72272564e309720446cb0a320d64ed4112b0691512b28c8d6a72272b8859a822e9569780e69d83987f4ac358bb5142244ac418a71cd531752fa1061ac25cb324eb58539765588b8771561265b88c94e49c564a8927284e3484bd04c413e989022ec4cc8fa82acaa62862564093b5240b222e5991f5642a698895a9253c6909993d484891325585b95323e9c84e5230b74aca484c85ba728f8a98a4a56a8855a5e1768b82628b9ca22e1025b8774841f4951174bc59936292939c625e2725fa368e830d210f2242a482ad211591e417aac9122640a748d215244b1332564c44ecbf5fc2fc5fd2125ea08598bd1212ad3913315929c2b298a2e242a387787f12b27c4d8814bc47cb70992fd530718ab28a90855d211ac4c87914921c29226d215445253149ced)
(k 8 15 0x16125217d34cb892730aa08a0a9e2829c8678ac851a82619ca17e0a39deac96aa487186b2765148d97a08118130d591394bd2b02a8d316e11e2485d45527e272728d25441261fc4ba86256af8479a63cab20ba34c33d231694ac13e698778b722e16e4f94730c7508515a16ab08a986990618699aaa40a521a65a49e8478d316e9c9511554a41de958b2b882aaad82b95e2149f09f54427c5b9a6a1a52204ca834ae24684787908b88f16ea98429c61a6b0ab22ac5f4810af0d349c8b81e4a1aa256d7d2b216ab085da46949da5085f4bd0b708134c1da718ab10261ab21864bd190bd5043bc7286989c8ef30c23456aaa16a409429484f8ad3348912f1412fc91)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, true), (131, false), (132, true), (133, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, true), (139, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, true), (139, false), (147, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, true), (139, false), (147, false), (155, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, true), (139, false), (147, false), (155, false), (163, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, true), (135, false), (136, false)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.result
