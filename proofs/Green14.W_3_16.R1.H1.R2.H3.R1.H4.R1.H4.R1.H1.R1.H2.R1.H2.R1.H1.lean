import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 3 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000100008c000000000000000000000000001, 0x2ae0010000000000000000000000000000) :=
(br 117
(br 139
(k 8 14 0x5c86198e478bb0ad2263585345ea969c8a5a4656c2b54547c1b2a2857a72898a58ad17644c15e509663453d09f57c24612a64835877166b885d8c948468ada123192aa89491f1da9c89c9152b48f03598654c3645d8ee48c89af69b91a2b615a89865912252498ad8578a29728988989332ced15b18e126658509568a857c5787f2f6a989315356cbb09d09d1268a8488b93b428448976599361962cc20d3128aad9232ec2cd372261763f844c9d2242ed6504ba2622698832c89a8a9e84f4832267a8498812cc3d5374a432c1dc5145f24c5589c8a523a598599762e656cb392320d1f1232b62da4849c96615a3249e89f44ced2a40a6926324418c356c919762b6564648bb0b5a7e4185d96625e498baa468f859860a0a324899b212317156cc71713545c4cb2422e2484c917126e4fc911721922e5313b519)
(br 135
(k 9 17 0x1461b52528a4b42849492d2a29e94e025d5b4bd3d04f92f56c1aa369268985d86d494495430bb126968a187aa5e4c9661292ec9b11f0a724647c5c9520a994e5ea8607f2e4a308f97a2744c996172618988a3a4a4f82ec6322223a499662764bc30ced46427c9b52409b51d431ea5355109b0bd29d3d226a98a994b0b34eca39315f447c20c47c53a86a383054d3b4d509da3e44c29c51d6750c4d8a196e2be65a3603aa7aaaa5214725ea98a9a762229e89dafa08d192a69112e407f304a71720a550c6598626c5ba3629a4eca892f3540ea9e8d54a58d03053b0b94453d23e14e0539aa2e483136a1854a3ea390113d4a46d0598a70c91724daa623c51cd51554a52d08991f24c5cca388ea7a29e9494e14330427a5388f2a43d49f1362dc29c599aa1826188f9927682528996e2cc294c308f0a94a4c14045cc1dd4f05c93e54d4316720c50c9b23e1421824689b0812a4499665da8a9081fca32861722a4a989b4a42e46593a1468084e90128e4f89490108d47cb30889662f4d914b081166949432a611a5f48e9194ec20c5e8b92a61390fe5e946a38418b329447ca8a460a52e4598b691a8894e68812a14e9291f50c9689b51c11f3b4a194609b51d4b2be9c861892a724b559092892a86a385ea5aa98768d905ea86538a911f35429cd10d92dc47cc3041a8647cbb11f32d230908618bd2244d8b31a2a18658c317a2a4294d14e51d0618d615b53c56d4702a89d5454b14f57c53d5328c908658bd29a4c5134a50d)
(br 137
(k 9 17 0x1290489ea0414a54f15a15a4e53d0979da4a5013042aa7693d2725c85b8b915a6c84e54f12d15a5b94f454a294d4bc25e8aa6e25e28ac1a8609b504a1ab614f2022652f26e4e815ab68b74542725989496e498b6864a524e87a8b72a41362dc9f27232543021c9d324499392aa9e8a285ba5a25ea18a6a7a0994b53926e4c428454a5280aa626e2a51f31c07f1da5bc5305b9da56cb354c2cd29059aa60d61fc60d532dd1523e5e832424c919531022f5714543244e8890fe11224c3fa721662342bcc917a28a54ae2948d915929a48c548a18b32342fc59aa28f854829ab8959294126638a693a64864a5297a020a6a022029c8518af3245451f4bc4bcd959cd11430c112a6c83a91210636493155052a464a44a9b21022f45485f8b7254ed0ed0a924d1f3242840feaf94b2a608624c24d4553ced1292243b55127c2a41422355529a2a453cafa8a948a5405211510d55047689129a12209129457a460bd2454d5c44545c52327c24c8a95b17222447d514e44b44c8ed4041d4768651121fc1fcd109b93618ea78bf55426427c9d5c42f4ac8931322e454a7217a2aa6a8bf57c555014a50d)
(br 141
(k 8 15 0xa723e23e6585051f25241b0611d4f49893714d47c9dae627e9189f85090659d430a3a92a984c8fe2dc8a9292fc14752483246538cb12914d23a9e8d90d95254314354c13f5b4832a211a6194347cbd0b38b3a3e1554e4a4a7ac197309d91125e51ca4a3e6192309517e4f48fa860bf2868f8aa91251c51c4a4892869e82a48c856a7a418ab26e06350ccb3b411a2a51f0ee32c934fc2b6286bf9365cc3b84f54359d5331c1cc498b391128e4ec1269f93b5cca4a7a1674f54324628612a53aa613d23e52417d3f09b64ca99264dc91a5e16b14a51d1d0a3a3aa188a99228694851c8344428e5392948cbf3442864fc9c85fa6ea38aa9470bd2fd23054a3e22a9ca821370a71a2a389514a2a4364992fc76a3a868a383a8a189b51cd91262867684182bea3906b38a3aa65389e89eaaa5443649ea921523650d4742a2a38a39062a51f0a11da1369b91f0ed32c47c9332521)
(br 145
(k 9 16 0x8c8b75645482dd0d232525750b752c1765b9194842aa252909ea27e4647d0d1494244a39731734fd0d0a9232a489490d2a24658b076a9e29e5ea625f821aa88a90c94645c4a753c8f11910609f4a4a310d23c08d5bc5d93e31ca984857129d4f05da420bb0a15144eaa25946c8aca5241a7e4bc1fc518d118b1a213e31d210a729e29e63a1a41851aa6a3851c83434948735ec20c9d14e13a29c76a7e14720c9486328c14a868bd93f2a4bb0830bb494c72fd4311910d2ec538142868c2444519da13121a38a5213a3f8989526584687710d2ae23a3b5752fc51c2ea5f8fe29c5da920d168c8689498e1dd590a894e55c5d48a92aa982aaa9ab25ec3648a88a8a9aa25eaea51894a7e2a20bd29d4307714e6c8a88baada53ced0a71aa948b78ed5ad211211712fc5acaba9232ca9a5e9b8534a595229ab6831ca950ca882957128a464525510658a75c5433445442a4a2829c41af6a1a925e817e638ac97a4685fa3214222c534952a424d4b4fc2b2538c71862a22344c84693a286234a51525f8618a719624d4b04597b17a2e5510ee4b450d4b28c4a45f8bd145534bb4351f)
(k 9 16 0xab28cbf2523245c852c9ea7e2d652d1d2cc2643a88759c5ac50494a968681ed010529065da423064a44c8618518b33457110d27663825c4194a14643a422a24a447429483564b5a7ea18a59430bd52459c3b88b0e624cd10648a5484c71412864a463c30d6718ea384a55156d0d0b58b58559a22d65e9b316b4855128c31d830519435457308e88eb0617e97a865cc730cb24d7b1fc5c42968e93f091166ba9a22544fc618b313f5ecbd05e91d52c4bd5b28ab38c589ead65cc9da420599734744ea9606b0be61893106a395b43415a344a31761014849c89092923abd88e8a5434769662d60b32849cb062e29d98e2520b34a5832d62a28e8a74fd4313d26e15b4a4a384aa3a9f86193f1914e4a88a8a525e8459592ce52d7114326e176978aaa96908a294d28628e9f91d25286ada4682e69face2d686921173116498242b3ad6518254a152c2b29c855851932a083b8795349496610229a4bcb30ed52c2ccad92627eb989c90d28c2cc8717e2cc459734fc90886946166a58638d524d6b5b4166539011769d8408ad15b29629232d3b28c15c4589d8ee1022f84c95a599470a089ca8ec192920c554a2b262b21065e8ba851a729dae6bd8418a29210a321d3b0b31214ed930bd10e10ea49420a120d3f50ca90a490e1d42b6518b3354558a49320c956c59ca490d24276a9a14625e27251ab61aaa18a294d4fca4864a42a08ac8548d521a0ab3553f5acb294547430cb88a31521aa132b39452cc2042556f0ed2b28a8d528aa4864a4229a5153f4ed19))))))
(br 137
(br 101
(k 9 17 0x1ea25254a5e80827a3e4544d849824d5f4a49d882ab215aa68828baa7657ca52462522b4c922213e28a67852aca316ac8152ba94aa6854a520ad41452abe15a6491159cd104087b8a299e47c8aace3b4564b5aa248c7f23249c5497a0a119224c5485e8a933c9f24a5146495119e4f8b3152b885489f2542a46494a1293255513b43c514528768c91454a53b4052115f17e09b1667b85f89b3b42cd01068a021d464a7aa189884e8f75543b426cf714524d4314357cad04989f09d15a404488f712659a8657c6309d1293b42cc52a02204478949ee0d6404c749c2025984f93a09b99e2249f2f433c514f71da56a3220a514ac93d0ad4a48f84789113a7b85282624794a648c703e99259529404a945c1322e2224ad0812a52929a122564918811322a4bd17d07509d2864c8c7094932a2863a2e499594040bf23c63a02528c909144454428ac7840afa5648883f89b0ad1365494324d291112d6126294a91122a22d69b8fe2d62954314d25293a3e08924c24c9908956450a2a0972b459c508fe2cc284bd13a1a2284988812a4cf414e50689661462cd270d150c3f8bf04e8bf1222850126c4040a6aca978a6a2e8089d2949495219e27c9c97a15215245ca504ca82598325412725e8598a953455464a527b8a689b17a1025f8b33b50d)
(br 97
(k 9 17 0x19e13b2dcac96517a4446d2ea2865b9670b72b42b449a868f9432de4dd5531c47c9521e09d22c4d966a9823ea095a2aa444205714a41b53d45c224445290ea17a67a421231fc24a408a894a2f42f5212241712052927a4549909b444e513d06d26c09b17c3b84f24cad0932542da49c49d7b554136a9a722a626c9da1e2b4c702c87f1732455308a8a554cad2f412249c52d3933c50c56a3e365170932b228a4c42b49323e2a28a89bab248824c4ea8a4e44d93d294126949532322442a64e88f4f45451f264295113950521a11222e2f4a9829489435392aa0bd33c33d172b420c488ad24c54c2448699e48551044921554868bd36431caca2a74822c2b51b1fc43d270478c90c946c9b92a3d42f54514d295211552f61ea878bda7a08f5ecad09311691860a42598ad85c49121e4484e8ca28212298887a5e4a49b18912f5d4bf434ed16706b56c24252d291454ec2dd4122c2822829bace4bc27a47a764a84683d5292844eca508b14a4a4c72725983d4c715a2429484c8c924209331c950c722c31d292b64d856c132529291464d98e2d94b08f4ec1374f48b0b624e3b82d88b2b4132a08ed063274949360931b5392cd5305d04595a26caa8a107523cc90c724c12abd89327426c31d4307f26e17b31c9b2549c8a6a4218e27527294484a293713a4e48d14515a5942cc4592694a2e25e2b624e1124d94323c978a692f4dca527623424eac93a1162752939426c5eca59451434e49892745c14a4e4ac8c945d531512722969892d0a1a5a4c8969512964ea821da12e6483d92a29a4e85649b2825343d8a09124c8ac94129aad82247b0a313a4d94a272514bf4bc2752943501)
(br 89
(br 77
(k 8 16 0x33d4103aa2a22a49854d3d15949c9b99e829110a91722fced0ad4a445d0524c4a5110a1152768548a995a27c8114a1425b8829b224a0da888a51ca5c8bf0b9355a10689262220e62750533c24c8d0b935433c5690d2423545f9da578509011a22025f8d50b93b4344768751727b83a8910a52b4d90ed01a922409411aa2e4244a908128245cad0829522724892608f28c3c94a2728884991114a7299eba83649692910115b2026caa663880a2e3545f86c86d12f2441b5170d52a45185688131ccf0cf1593650d12939499)
(br 69
(k 7 11 0x2a22a24e868a8a4e5233dc304ed1294048d08e1ee2464a8c12b61ee8f93d202938264f71021266c9011173b51909d9053441f45293a11a5f8569aa5480da608bd0d92044e8e624c3dc35501222152769050f72f47d0831ee18e4ec3552140413c24d2143c1dd0d1a43641b2a0a023b431d3d0812b4688f7294b7)
(k 9 17 0xc61b25e8a513e2f633ade2a44045705489950ca8a3e02647327d1911915a478409526783e96e0638414933457b21a97893919126235171451274a45c88c9591024e4c714518e8b876a1ac1813e769412b222e49a861da4a4ac91154463c45c6349d4b0d12dc11aa68ac8aca2e5e86394526e19e9ca0a17a434ed10521a13e9091950434493a22b589e84052109959cb71892042dc27c811328c8688991212dd5111513a36427d2910517a8f96f08133c4caf61822f4ed4ec6b082a8627a50c345514bc515190b915a1da5ea6e0e24046784c82b471047aa6b7a867688a8d910f3b43b50146433c808909da3448d4ec4345c8c749c1227693d25211e808678ee25ca90808b3a52a1894aa20b3a2ea1848aa27b891843c931c45e8a53643dc54d0149c1a2354930ae5482b4a913e126a18d52a22f45f9da13d20a5489f0a6a4e4889391a2de4044e48d0934f56d046ae222248aa215227ced04095227d4533d4b05f93213e7687694a3541ca5289133c1d43455115127c3050f24c48c5e88089127c3a9173dc8293d23e1d46c901294564a89024452713b25e2229c9250b91a29484349114a2bc5c8488a51722bccf54445c808cf49c8d0d113224448c4f8478c75c5171ca2e51910f19e11e2a676ace1aa4147a8af14a49876a7610d24c4c4a5404a956c5b03a942254528a917224e6a829ea88a933c53cd5434152868a5132244bf028cb74349397a0572a42fcada4e14b2a493a7a8b84c8d51052a42c68b97a2c64e8b946446424c468a52a45c8bd394414464930a89ee4684a4f72dc414a90a51aa14d2946a929235013447b)))
(br 81
(k 9 17 0x4f48d11f15b36423c3b8a13dc8b0630f72348f8cf4ec22c3f8cf52c54c2f64aa3e49c8c84691924e08d54c8b56c2044a4978bf0a22e55b26c2cead8cf4ec2045c8889292dc5e8d663820a6792912943c265012762d83b44d0c23b49e931252458cf04799e2daa65e87b10525214a809365487b82dc3fa523246b06b21e4052f1064444d847c531ee27c16e1d83b9ee9d8458459ee238569361ee4185b93b4044ec6c89f0b922420c4d8a933c2b50102b8ee8f89316d53091a86232246a1a5a2b648d2914d24a4544bd29246a78be8a1aa6a8841529246a58a5a6215247c7b8cf22a9c8489391ee3244a50107727d3709b89c97e1dc4f9ee1526782b5291ac295014ed713445c42f45c8d53dc141354f703d906948639b2aa83655517a3a84a51f43c21e20cbd252354ed0d508b13d4dc1063d9aa2825c9ee4a44d99216e2fc638d50a94a501484272bd847cb8ad6a796e12a549435042f650d290f75ac6793612917e80a961414a45eccda6e50c1ee969312a2b594b126af82f4f713652d5305e89b2624a5411312525783dd412e55b09d26213a1722aa525d54d1432829186484d95e0f626cb707b2fd2f0a914d2e429a4842a529504938a7a5e6486499e14348c9392f2f42e46a8bd09b2dd310b710622c265012fced4342e4688a50a531c5f8cf08c99e1fcbd0cf4440cf4dcaba5250c9e9360d615e15e8a99a13233d2915222a47c9497a136638448930894a4bf4142fc948c7404e5)
(br 73
(k 9 16 0x5146a8950951ea26c4a51b07709f26c54d0f12282864a02638678f622c25245ccd0a589ca0a515172366789c94325e4f4a6899394ad0548549366788b0404c92a49f04795a6694a14222c50d05252404a913a27c459190d66383da2e0a131cd10692b4c10688da3945450d086af65482a4d10a19a246423c8d1b47299211721a368a91caab84c44d919324728829a24882b4d112a6c8234c909499254a421163441b49f05b236548ab8988da728689b209918c3889b4349099a2362a412a6aa424644f48d03d91e20d17304af12914a1a220a52aa21066691b15b22c45c990889a24349d0829ca16cad2fc29e54c35ad647c9488b1672868d845864902142324730af15a26cd506b2ce22cc7053136a985356713947d1b3442524d93e1552820f6a293d5ec35431c9b5ac26d4b1291ac43c8b0afa528da422960a917c688bf5ec4c4274368be13a338b498e2341549f26c2bc4faa61364047709793631c688771ac53c5047717e4591b434b7)
(k 9 17 0x1028a9170f722e09145c0f28b921204d50f73441fc768750f2529112e445c484ed22a6487a90508894120443427c8121e76972041a1a27cb929421a5c9521024a4d10a89292624f911484284e51451172b4548e50a9294c933c1171ca4c9210892348899a1173b4d51113442ce4dc9f26220a1aaac91134423454a421322624446513a7282e8549da3950d33c0ea8b90d13e0ea6892509f454729925786a8978ed121534cda1a46c2ae4588693e20427cb919a3582aa5ca1a354f710d54c4141123584f9ee948d9153404d12dc29420c3f901484192909522445044890106aa527680febda0297a1a22a404889ca0fe1ee4486489894a808888949aa4e8648a915722ced45cbf11708354c0812b41d4b741515142244ad1023544c874a8221eac8b9192444152ba94a6785c8679061068a8994a41729491517e06d4a4b71aa26452912172414569b20992a65acad1aa08f2b43e89912a2744f8a13242a44c941294ac8648a52fc21a2ea35a5e4a4b7404c7))))))
(br 141
(br 101
(k 9 16 0xa52223244641528292650c50ca519244493a3e09fa7a474af92627a399432465389793b04921e8f9210f92442845384995a3f89d54450c4944949eafa48c890329523040fe9894323e56854a7a26227e8f95649849854a4227a3f9432464fca70c708128a31c204a93d46893a948c78c786358c2be21d6308120d7d0f917a4a5231211233a48296727aa18918811d41364ea220a19363981c5512b64f48308349c24eada46528908a897e47cc915b13a6388717e17cb3a862862de568fe1293d55f1051d24843b85bd0514a58d3d2a44151913f23250d1f07c9212945689d544932ec544525690e514b3e4c32646489d14a1fc730a90fe4981d24dad28b84c4978c620a3948b9264ec294c343c394b29251d230c9109314b2c61f2ad92f6249da8a2be24c2a56f484514294a2a1a4848ba460813a413a74ad248c49824d4b1d2489214fccf0ab17a29249cb1a2224e61888aa227a4bc3455127e4987289346464893a468a85048b14b06d122a184c54357c2b49b098936a2a2e13d2ec5688b97a614951192be52c4355b23e21a9893d63c29c558a5056a868b88ba8a1563f83f97ab88a185da2e22e4a95117a1fd67021cbb14e2f543061a964bc9ea4e4653f057c7f136a584d9514bc15a3f85689126c4dc3fad21b49507f04b2d24894550cf90408a894d1e44494a1364f4a1143304254c948406350cad1432f45584f4b395a2748304395a9184e92624624ca531ced)
(br 97
(br 95
(k 7 13 0x125274f917a48444a52244414a293f14a20a294e509d1122955520a38a8e3f89d2441fd69544a185049913a5b9f21713e41fd4143420c648934851f09117a17a4088b8ee1127290d4542ac5790d2420812aca38992f44a84c8af3e449486917274d9)
(k 9 17 0x4a9670e90953d5171175c445d4912522e19a989f22ce3d48b848a724fc4e54927a4956f07aade4f42ed3139433c5d8479da8681b25289c95a3b83b8a531c2982f0bb21c4c48f2524987489286d08d524c70ed434728a59f23384f49089509331c3d44e9f2434ed0bd1023942b4f907f45c90a52242224d90639da8c8828448810c690857cbf92754c494af892aa6b384aa8e7c8748a99673b50d07692a33460d210cd242a98505212524e44a4cd51c28a769d22824853d31c1922dcbb4fc27a5d864a528b9360bd3a450521232232a893d08e8f921a1f2909364f44f4bd2326c8909ea27414131ccd22e2f424c44a4259d2911913d54c3d4a2967484254630bd1b4136909021ea5d4f9031936868514e91414f45b92113a639da41a860bb14a1763faa215f2ec8c8ad56c2ecb70a68d92845689922e9e89f90d22e8a88b88b33c4c4828a49712421727c8a20793e4a1121095242334f95bc4e4204529128b86c9051672427691750c12a534ed28245c2352f19a8693607f112234d909b11a678a4882a2e4351504849b57ced0459d23349e90512a0ea0eab7a42242414b39f2a887ca4e2921d2868e524233c31cb394951d1911710d3b463a8647a6e09e1265bc230a9aa2ad8c595b5b456d270a50b762c5c8bb09356c508ad03faa207ec58a8ab6b78ee0891445bcc791e5ac6494716ea896d0994658b07aaa24655b11c0eeb785092625c558a609d49c8c87716e1d82993d13d1773d4b7aa61cd431bb0c92320892321db362dc4687f68c4842b45324c2348c8395192dc24c770e54f456b1616e4641416ecd79125fd5318e18e56a862f854cf532e27e2825e87a9f2a883b48d5b44a428a4e1da14d3b59b46431ca993f1292343e55124c13d3b53f0c73e44f54105c5551515a4f5322505531413a54320d1f))
(br 93
(br 95
(k 7 13 0x117254732ce31c9d94a27e408c9095544aa94313f57c3e54921a39ae61210732049dae651c648a608b0ee59c7312945c63ac612150421d1d12121a394a51921ca31d11088aa256c4c54123e59c57d473e458ca19214a44f4b1a2e418234b390e4d98e4647290d28617c1c4468af136274554ad3e423e4fc912624346caa2079294648c11129092616f50ca384396f24ead8aa947292b195108d4dd23)
(k 9 17 0x1634546c951414908544733a42a29096325e91850a7a16e2744a84a8bd2bcb1845d8349c10f45d3d1f24384fc5449ea9a2d2949474842044a8c61da484c717c17a9f8b295f31c24d472a62a2a09d2a18b9951125126869392ca1aa594af3b47c88106512651c4394a27a244c9017d3d5dc434af2dc8359c24208e0fc17c254af18ced0bd51c4f4c90a12dd430505431672bc63050a6e2ac735cc6b02ce49a7a27a4e45452712ac18a39d248c8309e90629821d431ad5b10511a1cc2545948691d28a4a49c9da415831b230676844a8e142b68a92522a6a08e548543063a86152988b6a2212950d2122a5053d086ac69784748720a294e90e92ce10e1f21f93d1d2418af854c870fea1a0a02855f29282a720c727a9c8af10eb390d2620ba4a89c9d24980bc63863ace498774bd5b26c54448c484bd2924347302f4e95256316d21a58caa9650ed20aa984084daa6294e91534f42a27c9052522443e4d90e9087365234fd4304da0a153415431533a428e749064bc91ab60d621c4fca53a47287e21c7cb061d23e5532524184b12110e9d87b051c8911922c4397a2544a4a3952434474b70bd2fa7c823521102594244a90bd54c7c85ea1a17a9c9da21a4849e9923185b90d0b72f42f4f90b72a2528c91cd6729c29c434908f91cc2f47c9562b4548a992124c1cc49810e3faa6a891924ea487494918ea181f24fc735ccad9470a69450be1cca8a5e51d63163524938cda86c582dc5491913f1cca1a422b6152a990e2222f4e92c61f221c3e553252b392720d1f))
(k 9 17 0x4486c97a2e4678688f929208692a4bc9e97a344728f958c08d21d5356c4645ba7e538a38b98afa2e51c9313d2a251d2727608727a22a579069f89e84f13d28e458a4a2e2e686ac61161229f8e616347448a6e5f828e6392210e569511522a65245489c8913e4869210cd10e9f84398e498282b8a7e4444fca489fa9ac182fcf958c19a4854d2b621ab1a8e1ea4f417aa89272b4b1aa641817e389221162a29f91a13b22c9fa3254c54c9090627e5b8e68f84444197d14a6682346334422c8e8459065b8294cd097a225c8e60e619a5b92624a0934bd0d3242dc0c951ca707320a6cac61928a8b199e1170632dc414c758c4bc4aa1a484ed0b90ad172b184bccf31c534dc14c988f90ee25e4f4752ce10e2a4a113d2949308f2b4c70810a715618e4a4a924c24caf33424c9282a50d0a931ced32423c7497219a4a4a09021f24a44b14110e76854a8e0ed4e4988a124cc70cd29c364af1aa0a712e1dccd3444f4c920d5b1171161b24f49485048ba4eb184490d2c6a38949632d6b39060831022dc6493a27a5383e4889066cae613f4546c92919351c8c90d4bca2868a724c49e88722e2629484793a1fd670a531c932fc54c344484cd05ba7e5f8908bf1522b4810fe0ce3065b881282638c94a43e4a709e831a4a1a29c94e31c11259c9e98e5a490a52a388685c839a0a409530d121a3184e89f97e324569f215a0f25b98e6c87c90d06d2dc21c549722ce51c59c9527a15243ca3a42638b89312422845289319213d31ca945ced50c9b))))
(br 145
(br 101
(k 8 12 0x8684fd4322e8f8294bb17aa8847c6508694a2f5512da6788695b49c474545114544344355b24a2ca286aa94524a2a52915128cbf166112252a895a2a25d817e2b48b544508fe0cd554b284892a28c529528f9f22860a32a42fd452422863fa5233c8a84dd1515b0fe948bb49cf50992747489091e434a299e28a8f867aca5442b2434992822f51546409518421cc7146a18529734342a25d8a148410e4589b93e3f84dc86921544434a318c525311762b45293731c5cc5fa1a1422f44f8fe19e9f8508b597690a4e13f454a4897aca25e4a85397e15aba84c461a1a51921464ed)
(br 93
(br 65
(k 8 18 0x3d45bcbf10e1ea31c869455c4678bd11921c2fca35ac4854d24aa7892853c8c9667aab211a4945f9ee17a464a99d216e292548b317a4342fd3f2425387b83ba7e17cb18468515392a4bf13f464282b685faa2464aca9e0bf53c3f8a7a32ad8598a92422f45154f29c2aabe859972434a98bd49d7312911915228e4a4f5126224508a7484438579532f65145dc5f0f922e439273dc32e9398708743ca394613f21c5b8a50732f42a65698610d2545295349ce9031d732a629ab5886ae2306b7a424a448487121644aca9e2de1f22de31b0614f2dea2ae20e55bd290f945c53c7c92531cbf50c2a48b8bf15921c54c54c5490e2e42fd0d09d4a45649513967cf9039a2e17c438489f22a4f7056c873e47b9462221532dcbd0b70b72f45cd4317e8685050d46421ca93a51f)
(k 9 16 0x2a21735bd1d151524e90409d28a849d3f1270912a549173484f703d9522621d9732a48c9451a32e65b85091a3b88c82f4a968c46a921465445b84a85e93b1944dcf725e354729528ea3e1ee0f75243dca31492325b4a8ab28f85756c252498a490ea182b6868ad88225a514aca42d088c9731525783e49687ca8a25a9083e54f15c1cd0d6849f83993f2bd431830872a47c93b2e21d25e874a420ed2caa19472a20ea8f8aca6e86a3a0a927c4844bca18c66a84eca89aa56cb888723450c9287aa6e06515aa191f29e102ada8a286868409aa5ea925386a92712523e468468ad0762a210e9393b5cc21a5c57322e3f8a8ab6a48a485c89d3b5190a48c721c5248d102294a9021d51151525732b610e3f8ad973292548ae30624ab991f09d98e2a2a2ae213b49cb6a6e2321f25451f21d1d04ec318a2a42bd87c840a4a6383988112686b420a921d3f13f1ca484b883193f10e7c863a768e81cc5387f2342b4930f933243a921592aa524f92768ba862e650ca888b94324450cb9a6e0faad87c9b25797e2a254c4dc928ee50c7a8a89372fc1dc7a8bf56c2840e65e8938f63549511613e2f49105f232498349521aa152499510d549c570769154dc2846aa1a28aa68a782ba867a8a7a4a46b422862322e67aa4256c1ee9b959244234498908f225497a9e0911ec4997e095464d92bc29aad9150bd50c2f56d088a4e355510ad24c54476a32081354a9056c4097e8f85cced4dc3554f0772b450d250912b6444f52354904656f14a6c89b846ada14553cb7a862c68c9da292554929453dc49d15051a1a2fc569730b94655102fc8d5441cd4329e28a8c87c9524ed1f474b3))
(br 97
(k 8 16 0x28e17b2de126126769161193a4cf22a28a5bd3b5ccb306c88b0fe5ad0d2862741ec458a1a1a769292fc2e25f8594aaa2e55c9fa520bf2cced2dea583b45792920c5194b1430e92347a8748ed464464458cf49cb30ee22e22ea191911628aa48e52fd5b049cc722e2cc33c774ec28c4e8890bd3b417e464ed0ed49c8f15b2cc142748f533c5bca88ee4582cced0ee1125f82fc519129489d1ed37051a961fc1fc5b1292b42f87722c24ca1076916598459461262544c8b91462d8c385b50c52c28cbf1ec9d91a16f13a4dc9490d3e4a9874a7e1162b42fc4dc2fd6f252459f254c7f10d2355107718b27e21a7494b1664587c8f64ecb711721a524a893f074916275454651f)
(br 81
(k 9 17 0x2f419456c29c6487617a29a3e54853aa249c11ebd847a3ea188f9660c627c3b48f8572cd4f07f12917a278631665f8c78bda860cf53c53ced2cc3b825a3e0f52cc3444095a33c7691e1ea4386894e14e598772a4544af04b1512cc33ca90ee10623c63a86388688a498e39412d0d46410d2cc9baae4b4a582e50d5443ba9e1ea08f4c4a195126ea987b86c97231c23ced22a33c6aa9208919e479371661dd0d49d5b16c2a29b88f2522cc2caa19251551664753713756c4f8773e423e3b45f8773e4c70bf1511dce5059a4e17549d3715b5442a26a92728e4dd190f750d4907b9aa5f49b9294853b05e9ee08317abd83b841a3263a3e23ea78ad89b81cd1f4a43647697abd8948bd31c31c3a48691f5ec9917b1da9d8948ed1ee31826e939ee24c772fc25e51c3447ca7211f252398af4dd7b1214ec2dc7729c07156ca792516e29cd905b93a8f8ada2a11a2a4ed0539da47d1905789f17a49d3723e4a4f72cc7b09d97e21a51c67a4e1b23b4a482a5292cc6388c8cf1ca8688ca8e17e7b90f11921a525270eead828e4c43e95210ea891915e2a29dab65382a55b1b22b69395128e1522dd2953c27451ca707124a2dc3f9752326c85492715e6789085f88f0c61c4af14d2aa23a90a4e27c49d3b3dd37054453ab6468ed15117a3f863a322529d825898aa64349c92d1394a4a912d29654494a9e252438b747c8b)
(k 9 14 0x29c47819e7b91e25825825a865445b92616347c14a579493dcd10a8ac63b84e88f92924c3b97e17a24a678258bd19e8f8538a88cf24ced0930f24852953c2641cc7d04e8e6408489d2678469da0ed5bd430cf47c5b03c99e50c1d2678b60b68f91e16f3a47702d9d210f23d2108d254a714308d48453c7923e152274bf12d3b02455114b2a2478771062584ed431222bc5b13b0e923c7b88309f07a93e6787b8791dc3a48f18e2da4e28a52468a6e4346389d5c4276a4a723943a5634642963c87697e3a47b8488ad10231c3b4c116c8d04a8e916c5389d0ed4ec3a4cf1ee17e94952ad85548c84f96e6c85b91924c36468aa223e3a4a715b1828a92917309ba4218e7491a544485190a92324a9da12224e6c84191923a544ed0ed4a42644aa2a5f8262ad925344182a48d146415e9b82653758c9389ca961cc9497e1822dc4dd191a21cd1f3dc7b06ca96232544514949511264e85b9b25f84899e13a4a86ca4211931c908a891913a24cbf3b44645f81dca52a22348c92533c33c930cf14a5388c8bd0bd2dc529b27482fc3aaaa29a5289916e33c5e8548154cf0e226e469220d11844e87514a56823c912f45bae22e615a9b83453728a26e67ab64a5390409191523653717e47d1d3dc8b)))))
(br 101
(br 157
(k 8 15 0x13e2423b4bc9514dc63851a525bc2cc51a5e2b23250f1210b3175132ac84cad63251f10147426e519ee26e31c9e9293e4294b32423951f14513a87a8628618e979291434dd5f0808ad96620a4e8f70872ec4fa8a8b8e22924b49891d24221e2cc648a34a414a244a34dc5ec638ac93d29ab78b1a6e102a2a3e0f723c5989714627d43043176102294679662b2b7937067966b997b45ca909d0b30912b4ed202202a182cd5b2ec3b434505524ad96929a545371375643b4204b316327aacade0692cc404408e630d450a33251f14508f2f44e8c918e87a322c614a5988a8b314a59859ae652456cc31464e8ad8639da33c7b902061ab63dd1729247afa15b2fe19e59afa2e67b95627e948aa8c70c728d1f0e550c17d204ac8ed524688518bb13e23a61a42292294b34dd27)
(br 161
(k 9 16 0x9d12c2444746d242498bd1050a346481071242768828a926e28c8694a0870874a459896bb91d1f227aa08948b8a8a9792612166c4a5592824bcbd0bd05ea1a518b35ac0a31cc49aee2cc2cd4f60c0fe56476a521661fc9d07f4dc4a44994682af611d11d5c4438e22a432476a529f8948cdab21d4408bd0bd3b45284a4936cc1cc146439da62c4fc9309e9da1b33949317128caca9ec183a8a78733e45ead663821aa897656c21d1f20209f1212f464cc7534ed0811da94894894a4282a4e0c756426ca515929c5d84049918e498811921765e88fa3a28a136ad85e8a74f4564a693d47cf911f1454f50543c5343448ca5e23ea08529361a226421a4fd2f24c9089797a3252912910d4bc9d07327e5ec4f52f0a718d6f0569262cc319671291f29f93d51429a4a50d1294fc23cb32d693851829c5e8bb0fe29567146398264632cc1225e88f1660b319ca512c2ec9b14149d373dc11d2943a852ad6808438bb24c40452aca1274055b07324e26ced07310e8f84184f4a50a93244f51d4044f8871225d88114ab284c56709b102509ee0812ec7bab613d152344a147c26cc28bf1672b49e84d94276a8a14540410ea2a7a47c9d0a91662ecb2a4ea6af625c4992f2722924e498b1a55ca285d9367b82049b2624645e8bf3b423cc585f0d117a398bf1868fa1a2ee2ec8f8c308f1cc2ec9b4dc3d432615a50a8a4996514b554264408c9840942a284c9ca2f5590bf1452b44d99218e18e4e8bd145304ed4a517)
(k 8 16 0xa321a2b42fe9492f58c438c59312420b347c4eade16347d0d07f21e275290c34dc30d3f0ab11f1863f9374bc4948f9eea8822c5682b4c34a50f17e2ac9f93726c19c4e8ad840a522b6679861ee3b50d17b4dc5cc6197e8b81924da1e23e09e8c687a524b5632e623a2ad4f13d4142f886a828f843c691ea9489b24c63c26d7b29e18c51a5e1450fa9485149493d58c5d4b5a9e8f82b2948be979661664853f26e12623e599ee17306726c8f82f86762cbb9268b95219e141098946868e527ec7818ced27d631290548c686b462fa4dc3d52909d4f447458c5451d244aa9ee26e4a51f08b94a475012cc4a4404e527e2024a51706b2b64a43b47f13a47d0d30d27)))
(br 97
(br 161
(k 9 19 0x4b90d27e12221a4b8b623c518870fe16e1cc8684983996e2d643a7e1262787f1463582cd1913f2fc5187f56ca98a9820d3f2dc3f9760b354c235491534853b0568a31ac64d1913727a4bc4085e9d2474bb024c5b0e628c6b05090617c4397658d6b0e51f254ca4a7663852c5d851a762cc72a921422343f98ea38b307f3944088f13a4dc2ec5985d8870c8ab65198e2f69b9f2cc84dc9b17e20c5997b0c723c5ca422ca31c9ba7e17b3942dc829f2102aa8bdaca0874153f4a431c5982f52512a554d905e92a1d4aa8a509b11220d4d3b45449d25208f0fe60c9b40419c4185715e1fcbb43455c2ec41b5e26eb991f0a383fab621c9b23d5349c23a8f82d841a021fc12c30e3f94547c2f86715e21a4b8b352c13a2550126ca514b4a425231ca28b659486821a4785f0f92fc4b07121a35a9612956d7b0ad14a0ea27431ca14049b24c10e4d81f241a7a52849ace4dc4091f0d65d82749493609d56c6b059a021424d8bf52c52c5f9b20bd1452954b1668f80a13e53d0a53d4830339424d97613d2cc5f88f26e9dab227a11e2b42849b4045144d97647c94880a1a23e9c9928b83997b0a6890a8e4146b22e54c24a35af64785b0a290e2544e85e8509f29e85b8a50be909762de9d8524b8a762fe2ed5309c98e2f49d9055aca5a3e1260e68f90d272126bd89d8ed126359660951da24ab88a6a42474c70569da4094909ea8e0b95b52123a49cf913d3944b4325010632be768b6823c632454d0a32650d14d23a126a98808a69da4352f2cc2cc7c8e541421a8086b0872ed1726d0f)
(k 8 14 0x116569372f62dc4dd1917f24e4e497893af64dd7309e9152b69b890a023b831c2944096626e7c92149c8f2ce2b2b7ace4a4a28a2a420ee2cd5327e1014e4ad08d16e099404e50c93e4334748b7922364aca7e0b7534ba93d4842b549544aa87754c6a53f1215245990115a4f45d49eab2938394474ba92a2f5452422ea1da63881524149224e5166484484b1ace2eaaca6e8ca3e23e5bc23e809ca24e7c85151f4fc49ca2a422f647cb39214a45c459d212924fd2f2fc11e28a202aca3e1025f8c94644044648127227a5296614d4dd7b0bf23517))
(k 8 15 0xa95648e91908108d2a5490a98b32f44f4989f206ab12a79452329094e0be14a4f8968a493a4845c91d13d15a2324fa8a2a66a94ea19222bc9489f1f2394a48b18b3121354555292fc205530be8812c63b54916b4841dd534dc0c72941dd53102598a48a4af654d375cc4a45ecc2a6e10e5fa86938bd8bf2ce0b9aa65389f50c12d484bd94658c254af8a917aa182fca4a8624254ace0b9a423b92754d373dc0c758c399452fca9808e76a321dab384eab22a44f4a501dd5b49c8d07313e9b84a89f07329543143204b305e96623427d271432fc6b45c31c49d5323211a39854cbd0ee5144a8c71ca5b81dca32a41cc2a4a750c534a28a90ea0e4b3081043a8654856aa22b254d270a1952b588284556b3545ea3251d49007e638ee21c2994609128cb78d60a61ac28d4314e3984683990229c1025f85f922528bd8732542054f2cc0734fd4526e3e5734751f)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000000201000c000000000000000000000000001, 0x2e2090000000000000000000000000000) :=
(br 107
(br 132
(br 146
(k 8 15 0x2a4539211450c21b4a12f431c6a86caa65685f85492d2ec2ecba91625ab2a8615f50d872965d553134bd0a926c31c15a63a862745c93e2962ae90850ac2242958489364f42f45c97e6182c2594a92f42f49f34d4704fa8a2ac829570bd13e2ad2f05e93e2ad4b0ad1522344897e9185583683c8732f48b1361525c855cc0ac24689892d1b24e80b65d8d32342ec831b21364e8418fe106439425b8638468912ac6185096e10e4bcd517e0ea12223d3d12127a27a9694227a5c8d92f51114314e2e53d17e318318e60f2418a1aaa27450c1cd5325a5146a83c93a4d8a188309752c5f89b246478549960e2274488a105691e25c488ea618a5847a9e559922ca15a1d54b0ab2fc2a45f827d292b45d1292ea2ed2f0b91767b85d86595a1065b86599214b292568bf30c7909f1562a6508bf2862a65483a95a908324ad08b2fc524bb1962a62fcab41481)
(br 143
(k 8 17 0x12e2dca58948b90e51294144a96e0a6a984398ea184b88897a2dc7304a96e4a451c971292fc830830e625a54c4454d073415812ac4a482a462860a6a98bf15348c2dc8313a28654c91890a5a554419aa2c6444409232acbb043a8609931d231292ac45c8332c0e62652929c91905284c7129194bd19a18e548c90c72ec3949490512a5b85b8a58ee334648c71522649d0b72fc334aa8e50e527412e3990f29610548c8154c2a64c8ca5682ed6512a4a44bcba94d414ab0a68ad4c44a54325e20a16ea68ee24215298a5a6a92617e09a3949d17613a5b89309925c4f48295514d2249594210526422c9304c9ca5c84592131c4149d0c75d4ad1052ca2ecab04ac792d62ed6f25425ca589697e0ad4c4a1a0a2aa25d21354c3)
(br 119
(k 7 12 0xc318e22230cb917625220cb73344984b99225a618a10b929c4f49898e0a130cbb1d431c4686197225e25e8894d0ad484445310c91863345e830cad31d2d1d57513d0a14c42ed2b12222e484959b227a3dc2a4a18c348497aae2862429593d4b44bd4951428e54d1713150c0c655a5e1762dc4b4c3222908b189b09d30c18d5314127a5142ed2d2ad2b2541292f5430a0a529e9170a7942988a1a4252505)
(br 152
(k 8 17 0xf2172488a90792f430c61a8e48c4997a29c668ab12d3244b4b912227a2845c8cd594750949422ec284b907313e24cad09f11724622ea995a25a618569263a8a95545bca48b797653c2ac5bd5f2922aaba90217549c4b54b11725a27d4329e48c8f13d09329ab78b2a5a5249d0ab1b24842acb7165324364cd07f2ca5eaa64a8648b709514e2e45497a0ba3dc4a94219212a548a132c1c4548812ce1723286c8bd2fc654655232a64f495594364194a90a93245e85e97233a534954b41422ea92a2857d612aa5342ec54cab09d09d14e5096eb28a7a9213a292508912b414e4f8ab0ab324cb0b082ea7a594a4850d3d0c2a29422520da23ca8b1a568544ad5d4bd414093275490a99275249105f92f24618e56a923b8b90ab4442544ea5a1210b72552d2a420c488bf12a1d4568b92f4d5)
(k 9 20 0x2054328e5956d0ba85d956204951721766aa921752446689d0fe2e4b48d90ab15a614c0855aca2742756b17e2ca5c8b2976b6a82192204594b9056aa62e465a82524524ab9aaaa8ab861899364285651aa4bd291651410b71cc4daa62822849d088aaa172b295351c50c889213543643255f0a9abe8895b2ac5a450a92968ce9572c216e2f42dc27c5b97ab585e9562c25d92a33a2ac5ad7517536412934cbd1362ed671552829685954f524bf0d9286176365230992922e4538bb34c26c538ab176659574bc654469230d32e4ab8698bb2ca1566c9492ae0ee65ac630e48d430d31562ed533dc17a174891964b46a87119215748ca995220427cd90ab25250a42a2816eb585d85b9a657cd3176b595708b50c142af9865c8c3888ace25aaf95754c5acaf8c92741225a4ababe55a5652ca78a285c94218e8889112d5054704e947286b482c295942a294b45c5a42c22ad8f29269869aa215632d6309355c5d52d09518e888a2a869782ed631a615a2e4c30b71921da3195625a1725093a2922c69683a94263a4e16e20a499550c78c79672a682b121454149929a584aa9421052c250aca1522e42dc990c7b1a5ea820ad09316e4c94296a5208915217a56828aa62c250b1e50c0892c2c797a52ca19261ca0539ca448ab24c509851295145485594508f54c950c916eaaaae12a0f2c48a10c712a569554b44ac50850a8e2e5114853d)))))
(br 144
(br 105
(k 8 16 0x1e49d8a1196529023342624f8a52f45882948f0bd32c13e929354ec9695215215323ca114732c2951125ac58408529962c422454953055284bd222be82624989714ea9881161254668e606d12e24c2244a8e6588a509306513e968b72a4152959020812ec5b88b8e650827a3696227c548a532c2842847312e2941c422c652a44a83283290f04a368732a2394892f54512d0b14ec162c0a0e1072d25893d32c41c4f5452f429c548bd14295a5226224c408a51120da444c31112dc6584487309694a24c8b12e25a24c8f0891c4224952f412621c610490bb1c4888da25cb10a51626689a97527a11e928cd08129413b1c55327a112358cb514a92ac45c48c5294724a4d42854d4b42847712e27a4944b845a565349a9474ec2945082dd7d1fc224359521524b97a444b9)
(br 69
(br 97
(k 8 14 0x2ae2aeb089aa8a2b655d7108116e948a1a8eb4a86ab97b17751c5a4ab96152c50c8f89eaae11ea3ab614345cab91f5b4232ab8a1a2e172a3a8a13e51d2720c20c20ca193b58458447c9d9d2448528ee2b6958ae29624e24a9dad251c51c9dae225a52d6d1432da286b7947222a882b44ed3d50c2946c92d4948885c97e112444ab56c2aa448528974f48c855a5617227ab68b6b0256aaed084f84f87511e5ca8e47c9393b089106ab85d31c6a88b8ee23d5b0b94aca517e28e4d84795615717751c5b15623e9382e56f1aa156b0a7628e554bf2b57509aa3e023aaeaa97716d66d430a2ab6a38514a8a8ebd85155b2ae51c94a562b64d52741c2ac56850cbb12b3b44148928455c55d4563c554ab89892b09594aa1afa262504ab92b3b441cad92b63ca397a256256504a5ada1dc51ca198f514d904f84d992a198f1da16d50d570d54ac4c5474b42040ee9e91917e4ad6914340427c6b4ed5f)
(br 169
(k 9 19 0xa78878ab0888ab53c6314f57da30e63468384629e0e68f95728e17a4b42f4ed09710e2764b46c8c6528568b92247b8c625cc9087192ab86495710e2f47357c31c2c25e88398e2389d89d90e4b8238971cd8706c94a324af8bd43c2f4548c90648ed2f41125e9523546310217a4397e1570e62383497e5b84b9690bd1922fc5baea2de8782244095a2846d0ae41c9350c102538b915514f514a91252aa1e4ad0204ad2fc2f44ecaba8647c50cb925c2a4b713d20247cab5d417a43ca71aa0892b4c90b92dc17e4f44d2ac26256892972408da14555c5143a9da4444085457f155152a79921da29e648812ad5f15f2224d85e84995226c47cab41c530c70a914a2b8ab2ea41c2395f15f1812ac7b90729e2ea8f89e8a6a5a878e611208924c4317226c5497ead853850c3986529c968d52f42f45295226c2a4bf04089e2622f8d914e11cab12d0ab0ee5d85499214e156605311b21548397a2b86a844a521dc294b90e611c4a89b12929c53cab10225214a0f25497a25447cab15cb70ab0a71565e8810ab4446c8968bd222528c64184395f0872fc2b8ab8968a90bd43c5d4b71aac78af92e10e2ac5bb0e2984382ad9f0bf4ed5f24e07f14eafb5664c5a54718c47ca78c0b1e10e4b8286abb3e262c78d557c730bb12e2fc2b4112b69561565089714c2245089295a2544b89b1cc24a4b86497e26c4ecab13b444635bd2b)
(k 9 18 0x4d49e8b0864aae2845c86aca91aa5ea961b227a288a909b35480ab613e444ad8bd49c27a5e8d945c0a52dd2914e2ad1f0972b617e68cab85fab69d85fa2e2b68f90724c29ec193b18c2aec191f1cc9584489f1770e6a285e8b714a2b52914510a5c85c8850949022e49e8752b417a5389b09497a4f8ad0812e4890d5254324a11b423c4d8ab98e224238752e4398931aa0c608e5e839992538318a704127c27c8709f11cc761c2944eca399218e14e5c8a39120e651c8f2f42245c93e4b8204478b92b45497e10217a5c8a79aa1ccb75d41cc5488929e14a13b294969721471264145291214a5c97a12929ca90d5255870bd1772dc2f4b912aa58a115c1725154b04f8bd5b5570875bc27d4f28e12666d7717e8380ea4788712c4083484a44b0c73b4bd102298348a28224a7604214a92f417a44a5a14e4085d8ad364630bd10e53cd506aca72f418e5e9da2041125399228e3b46a8c92845706cb560969d85d8ae10e968639290c70972153b08904731c47a5a17a2ecd918c25c63aae5285f529142324668b911e17a1722692911e2982145327621c2b98e0a531c2fa948c711e5e82f4c73241c43a9723193e10e15a6483b46494e25cbd0b927c324811cd5f0b912929c2e49f0c914536427ca51da51c28e55c1f11e4b97a1726682b9760c65f8398a28b927c11cbd05ea9e6ac9691f15cb720d43)))
(br 114
(k 8 15 0x5e8ab09713627c538a51561432046589b1565699a1963c84b9720892e42c48115624cc312312e0a11125e92607927c408ad172618568a126c5598e0652f447c24d292f4888ab95a4798612627c47c4f95a29cc70c728454ca28a50934a4b70b71ec14a618a120c17a638951860c35b4ad32c50c2f4a509747cb911104f95a659363f86585686594a558b71610892ac409862a66689e8a189325a27a9d94a14a668498969121c4bd14263811e8b98620c919432e4850bd12629c4a9450a291e31ca116d1572aa4a4b084d9022d84383f8870c3224c708715c0cc8157c16c9490652821c4b5232942148314e284b91530a98caa2895a464a448caf8a12e4b109314f14c48c8f0409421265e8a520c2952b2acbb)
(br 123
(k 8 20 0xc60c64986b0479264f90a06124ca1855a664b84f8fe1020ea1a4850931ac891021b425c408498d61b48f2ac3c87f32414a4b8348a52ac989520ca2ac4b96208f26642881152294515232e42ac2ac5699223c12c3b93e29c24cb10871025c8e619225c4f8a70932c47b05082aea290a1b4399925590611e20c4a49712611e20c4b8932ac1264f4bd156a299605692e294930bd1fc54ca90ab20cbf1331621452c46a89f50c9b05310614530255c8306329c12d57c6321c47a862862949335e07350c478872becd82944da5a28e4ec932fc54c10239a565582f45452d50cab8a99061063b8a298f2f651d2b48cbb)
(br 150
(k 9 15 0x2862862ea9198e54431cbaa9a09b4cc618b8a861daa6abe29a5449e95614253448ca9354214a39722ce2e2bf981167554ad841a9a29a5fd5f0735bd5306555f252136a98832942be63b0a2a211118457c948f2529762a6039abea183caa6504c75d412957d432a62e4a5aaa18e2ac48cbb4d56d0948d51e4558b911e1b42ecad4f5331360f2a198e1262ec4d9aa10a418a18832964cd2917457cc5863a864f45b49e94355c50d550b956c7305594b2b42da39839aea5542ad514f40f22a53d1722ac4f4bb0ab2b59117ea988f899a7a266a395b13d29a30cb6955106a5842a7a638731862ec294832de1525ca8617e51c10aba855947294aa8ad4f41765fa3ea99120bd41c31cc3061a0e418bb0bd0a70f26396d1722a45d8cd4f45585c5432a25553148d770ad18e0c92142a429c8531c9309310a2a4d517214a3547b0a90931861129989f214ab13318624c4ccab32c35459ca9b4610e958cb0a991e0935bcc71aaa197614a14a1aaa1a7a94a760bd1922dc8517e3165d84284498e0a50bd1cc611121424284d8da5d84993e2e54316d05d90a27a55abe2eaad94b12b172ab82ed5f2da2aaab95b1b52305083086d254498831362941cc529125d85086b1262ec8530c26c2acc705090a224a38d910626cbb14316d2ea9e93124c10a26cab8bd2ec5c89511236aa612b13614a2dd432243249f13d32c112a182f48918427c6d0209124285594332c930651432624ac71032a7a554bc8da2be3b8d5087215232a545)
(br 60
(k 9 16 0xa699514a554b69291aa32a49424cd520a27a4a4a51290ad5b555154266aa899a9a4ac9496d60419624c31ca517e2dc23cb11553104454d1a4256a69052fac08a79955c4528a19050bd15aa6a62143495690cb1aa47c88a7a2020a531ccb0ad29e294d91aa2f48faaa428c6898ada04a528588bd15a2c24a4a51540a691e9897a2b45290a0c3294214bb1362f4569aaa88584a6888aaa3029298e19418e9896d1cc4d98e13e9187b05298e4982da5298e554c31061cc414618528bd5545ba5218e2fc104b70bf20d53154154276d2b026a8618619aa2769484f56148c4ec98aa61534c47363412652c2b4732466388316e27a262aa9860e631d5304d94a6a90ac38aa96106194225464854d252aa5e91123c555291553546d09316124a13329555262534810a18891525e86195a09f32ca7088abe25cb10932fc26d5323c22414e498aa97e5281261045b21427a4994a548c30939862da9e86ca625684c4ad0a39533649e8cb2945493663824ca913b0f626ca535575)
(k 8 18 0x8f1722f429425661962156568cb04994a18658a221625e82f43d96220cb925c2aa23cb10bd1b25286c93e0955542c4bd11e1aa31ca524c294830a50d92c45693615a2f4cb1fc0d65688323c4f89708f15c294ab0e6204c30a510230ccb1aa14f20254ca19050e65548915a6484483595a5b84792a1d24f44c4d92f423c4b8449565c90a0408712eca511114a286388a792e5885d8e623e25cb90b1097294bd05ea8a23ca98a28a54a415a3b844aa6444970a51560e65883995a5d9b21615548f85699612e2ac6c94a444cd1550ea102528318711aa204aa83897a26209e528ad23c2ac529721d25d8528b93348503f94a2f42acad1452c4294bb0b115a669b2188558589111922fc294c31962f430cb925c186528888889865889f15a26c514cb1fc4a424c4f85f936192528b70a52f41cc4795a3f9b20810932ac204d52941c4bd09711e1aa55972428aaa88a9)))))))
(br 150
(br 162
(k 9 19 0x8b2dc558bb2756765c5e8ab176869a90a9a563356d2f213227d5506692a2f4ef05b8bb4ad430aa85599a2fd2b2a43252508517a2d64e80eeb393a3642e48521c2f45282f4852646c8c92542ec428e214322c3545292618434c992f4658a497242855992364f70710ee3645d97e0b593a4a4b70bf294274c91572ac214b9119534cd1891de50d2f5441de979072562d21324a8bc842ad22e87290e9e85d8bd3dc50c9ea5229249457c50cc314321ec483da8e0bb1522ea4a9e865929176112aa89993650c92a5e27aa584c9eeb88728458a913a4382654b0e61567b90a1b43dc5d604a119331654c53467c5d56f0ab3655319d58c5ad474ac14a4d821cab08917269a566a45f89582e52b34c54c7310624c99b0ab38958c2a8e3dcab96b56c2a57908b0d95d56d14d0a51529296d2b67784bc5e8cd2245acb907325e4c8b3aae49454a1a0a51722ecf7099112132294b921c2ec7b93a2ea4a4a90bb1862f49509913a5fa0ea085b823c852f41924e84789327a20c4f452c93156429523588b94a1aa508156548ca0ca0ee6caea4f49503b8832a4a68a692a1525583890a2e4cd02be595754ccab12648ca99430b95342e4bb3dc2941165e8ab2a436424c77274bf4c42544e8cd0ab129156b3b3a1922dc5590a11219a548955345ac54c712fc2fc55863a9aa584994317122465c770a52fca6a5e1565c53d05d16e2544e84285592a5c4c90539921da5588729a4486194aba81dc9d1521525f8939b20771ac850ab32c14e194a91862ac5f98e4ca020388b49960e24995323c369520b390e2024c49514a2a4651561231c43d91e5d83587b07b48c23c9f274494a684994d2462649d19a09189924c1acb713e329520872744908795224c6191e13a5c8ee13e1320e24989b1b46c88f15313a4a891895a8613a6749294d59c9793d2ec1dc0ba4994d194cd1cc3940e20ba358ca2945595229a2a8388e6073194cd224b1)
(br 152
(k 8 14 0x16f0b1494aa8929552e42f45c858a4aa98a3aca202434951529e8bb0bb25434c23d4b0bb2c56f19a2de2deaf86aace4e88b8b7abe5582acf7162334b7972282136a385ea925450d059d8126cc897727a14b1564d93d5fc2ad2b54d33028654a7a6a84e8d52fc23cb119a083294b943c22c19c9b13315a478308e64440af91e26ca592a998ee0ee958478c32fc4ac4ad33126444ab08315623c1565691109d494aa97e15a23c4d8e6a985585593a2f4928a9434d9061a9613a5c8ab1262a415632461a7a4297524c8529ca58539162964785393a08b4f4a113e1521335d4c394b29452ca126c48c32458c9194329426d534f44f95a3c83d82b44e8795d4750c91564285492609f2b42b45494a0a51c4ab5941d555334136a985292611e24d43055926918a92fcc7)
(br 182
(k 9 16 0x2c41d4588e51aa258889321ca8083c84f46d284254bd0a12641b4b11ca33e394b90a38249863c94a2522e45599a2820951b4b11424ead21ee28654c648d515a538568b93341ccab0931564e822cd514b5bc27d2930c5ac4bd5112a28620d6709310650c918a13dc2e4559012a2162888d54f4bb55c2eca18569291aa14a2546a9769e8294bb4bc1e4bf0d50bf1c4978a10c94049d0b93350f089111334508a592f27a7282fc528e21ac4398105f8cd1c4c0ae24e89e8ea22ca10d524c4f8a709e95a4d8569321c4334890a12744a42851113b28652d913021c4a51e42842956313a27c2fc931761261acab0a750c0ba5294b30d0131c0a11629482b4a120263a86434524ab0958535bc4982acb29435bc9a8e6142176808aaa22638b3a5220254488a1ab1852850a522ec830c9045956444bf1621112ac528731625e8524ab17e638558b12ed530b110d2546244caca17e1622aaaa4d4224a511f1754354b30cd9)
(br 147
(k 8 16 0x20d851a614d282252a8ac613eab8948c356c69887abebf86386d1162157914d0b147c9593d5ac30c3684e98eba94118ebc863aea2aec895329a18e18e50a92141595291492ea4f50114915325ea08c33222ce50ad2157252a090d0c32a6638558c317554c94a02d4850899444690d30aa51c5689eaae0951ee419b2136638ada460c74f48f9250c759c4192b21a6194a1291563184e89e9564192309513243cd30a99366388b3342a627aa89060c75046316513d21ea89a610608b54d5114134d912462a22fcc304299a888a108f2c4b9)
(br 187
(k 9 19 0x2e29e850c52cd92663893b27a13250aca332a68a191922225e5090d5a4286ab84aa9a2525a553404394124951aa2b442a922ae1ee5086a88b284ad17e26c7913a2541aa508c20792846c97a2a26486a8951362ac4e9351712847104381c4952747309d23c1cc79112588534a11628889481dc9d192a98c721a808aa18e4041e42a855a02a584c97e28e18e24a5ea961525f8822cea88b39533dc8881cc559760ca5488f13327492962c08bc8c70c715654ca127a2c41aa2cec48f22ca809793022aa58a5203c89b26632d3d17e6396f08735486a2210a10a878d32661672ec948f23641dc5f85d90e2c49d14b43445aa209b554ab94313365ca986197e51d692944cc1065b8c70a9aa255aae1511c46530212a29511059d0d27a9988b0ab16cb48c729c2665b90f34c252214a517e21a5b84295612614e558d3275010498f22a624c73077274559626682144eaa206321c5f97614e28e478a892328e439a60429322955113a1b45487b976418a8850d513dc5f8cd22c0ee998a117ec083a85392f214264cd1428884388f08f2ec21c9d2c4b9)
(k 9 18 0x13314b68cad82948f0b110f50c2c49d14a5d822d4331c624d354c54c2a6639266682a24585694e2ce5daa627c6197213a17259d2b11e2ea64ca98d356c808699332562e51916917e342ab8458b911e87a8614b4945f888a3263ade2ca2a6ab8a512536455cb7ad224c2844998e2d26983595306b5bd332ac0aa0e252b2a0935c4b49422a25c88395160464450a226a8ad8bf1672668383349aaae8c8618bfaa634d3d1570a52ae4d5871692f2afa86948588890ca2661e48784a9b21da24cb15442254114b3242551114209eaa64e84ea5231c86a022462a6398c712f2845bc9f1674a486a6a17e5c4504bc9714f414272ace0c6ba8b293b27a524a6855d655059109a9521864e854a1a2ac5d929404285111922dd970d52ecb584a4b718e2ec8703196b2546b0ba969254792a6999011aa43c1328098e444264a14f455ca196929a31e59d3d4bc31ca08d952c1c4a194904c89d36494a825fb2a3480bd284104870d663863a02a583688898e2d2296638824cc50d0f0612025face14b0f22fcc721e4cc5506b10e2fc88aea26626a3992910f1544e962c084393d25e2fc17ea99011624e80f621cab36487ade10e2022d2509114f45bc9e8a0b16978bf31c4bca58a8a7a2a2c897912f27a889aa17e3225892f2964f480a5212a1e4c89511012fc30d4b434a509f11210aa8810acaaa231eb28a8a222853d18b10eba81acab11121ca8a5e18ea58a097e08713a698bb2c4b914113b13529ac492f1de51c9ead21362464f89306b34c4a4830a72e41ac4acad27a55a6615a2ca4e8aaa520b14a53d1552e50f08b155162399290bf4341c4589412a640486929274d90a1a821472950113d444c733563))))))
(br 135
(br 114
(k 7 17 0x2c25ea5eab96512f4eca9a7a554a7865a8628691933091a0aa48284c747c2dc2dd1f27a132638c315314331cad1729a863a2222232c6188b27a26d2b09e97a2dc2565b8bd59428a3349918e1a65ca6a27a27a6394517a2e4c34641962024991f294264cd08f99a5443895a2a430c30d1f2e455c4f51f1164acb70c32762766989b2c418658895b021451c425cb116f2e5512f529)
(br 108
(k 7 16 0xbd4c4588b75340fe95863a6209b24d31154b489499a21479131256c382a8811291cc478855442a29496725e2154913117e4590155482894895895a52b195315308115429456a52a881549331c2522a92b22c22c5a49315152499883274604cd4d42ec294b71352c511)
(k 9 18 0x21448a3232ca789aaca4042e49a8d54f44d4b094a1aa2e422c6994aaa8584a519653cb2880a7a5346a8a797294820c398399269a8852222a6478429352e42fc2fd310aa4444282aa7a6a8988829225b45c824d312524d565048926294618b955c126408950ae0c35248b0a50ad24c990b920c524a69052ed1f0a516124ca98c29354a53b09b09314a5f8d30a526a4c4292499625d88f96e0a52fcb91dc9d5444ec98919252152a682a8d29622a432c698da9a88893121482b0209e93b162b18bd18759c48ce925e4983b8a11312f44a49322c59c748c4a7a6589e8b704f4932c4cb0b728410ea692f2f42053b34c4f4a88a1a5e45c9385c84d89e9672a249850986338544bd155310a5a624589392f1168083a55127a8c8294c312f31c5c4bd09ea62548b913b22d631670a74bc7490120a6990a2621163a49eb0e12714348d8741461d010c09162569d8cb2ae524550548b119c2a93346459ccb4f48c98e498bf17229c4182fc6730c4649592f26c4ac8b02a8d524c4c4cb11652ac61864ac5344996214a5f85f9321924d84594e1625e861972a882ce9aa322ce535311313a448d0525e25e63d3d14d1d24bd2b34c9113d0a14a4938b8a5648c2c4264930e92844284681cc7709258976a48a99231861322c4918c35242b69191924d8f04393d59cc19190d652c2ec14298a4e4a505119252324e90919292324997eb285d8c312650d3b2754509b0b290a0a727a638b132c2dc8326ab19451312741e40e62c4794a458c262b1a52408b4852ac62a4c714d27a4644152926a4e8b2a8a4989d8a29312765882044c473252274b109d2a49317227a444b488c931604b734ccd)))
(br 123
(k 9 25 0x595414aca4a1a1271dc65a6a24e34d3d2860bd4353312626a97893949276988829652ae2f424d3548c085594ab16f414594b90bd12686a321421261c4126a496222425249836956509760ee5c9a65295629c4d89513a1ec408408529722544e90e2344989f05ca626a85593217624a48cab20a508528509566589e82ad2b4c42e51913e648095504b2a568693d07146422455824c8929c5109593318ca18930ab48c610309729297a428a48d30bba464ec22d2924cbf03ba622f4ab8af9652762f52720e50c196a485c8cb2862eca6a622fcaaa5617232c5ea8217e2ad3d0bb24e4f42fd3113d4bd050bf19d2ca4ccab9812e24bca497a32c49a1a0bb2845389f0851425589d97e0ed14ad0891a9214a9e97a2924ec5e96214a4cc2c4524632345e8a1a7a1dccb4942fc5d82e9252c42acb90ab1265e81dcbb55c65898a7a8c922a28a91231720ad2a29492626293813e8c962214418499232ad570932ae2c45f8ee28a4cc938a2a864f44cd310a2aaa55d2b4ec0e64ac94894902588a50b12a40c69782a53d4acab32ccd0958779332ad351230a2a46554bf29625699a622622fc294408930319265f962162658658bf2ac1262ac5291e5ea520bf2ac958bd4345842965597e2c42944ccab32d250ad0428ad4c45e8b097e262a492b24a55a4e6c82463b89b2525888b12324c48c9485da7a4aca5049a524f8b189592954c418c28671522a649a464ccab09195615648c2ac831629293d12522c1a5292e44945d8295530bb13e25d434a40e2949261265593312912b2ac478929450f64fa465e83f93d1294ac9985e8ab0ad204a2a320ab4cd2532ce5)
(br 153
(br 114
(k 8 16 0xd314c4184e9760bb34c5388318c20c9b0b710657c4d89f30c34c9492324c4ac3a5252ce0d69e8a6a2e2ae59d2f2ac274658444bb2053d13a32c548b294a5585d95a13e23c9116222227a529472f42ec162479565c84d5292ca1568884649f32ccd53c4641568c8b94f45254d222157464b288c99629e949114d417a488ca98613a5b8b09722be48c48cbb15658a4abb8584a495f4949e8be8baaae584a8a6a2f4102be96124a23c63a2214a4d4444cd5942f52949c33413ea598631c538bb1a62be6584d46b12614a659569d8919190bb5241225e9262926194710205e9d2ce93d19a254cb14917a50848c4e9d22a2948cd12a4f56508093559c59d474ed45)
(br 108
(k 8 14 0x2626055510a2c2136c0a4a17a868a6a2224ab282acc70cd324cc89896e30c302a59411ac4349892a181494b12742c5451de1e483a522469882accd0f2b3833985202938554a2a52534b122216232cb384b9862ec30a669569584ad3120228a868b3a221566692a0bb40426d294bd510b716228a2fa4b92512555427425ccd5056710d145145254a0ace24a5f4b12ac2c55f0cb48c5545555112a19a868a69621026944ba4ac885349a8cd5845350d2aa50c2c292a9e5444049294329ea2a5eb185f4a094f5342622c51725ea29551552be9183c9172546694f14929e979572ac4c448d452a45149196e0952ad2b4344ac4accd1624bd3509d25e1815142a639a9258835897902b085b8c31e452caf865a9e98a4a04a8b127ca98a518e49819c65a5629a989251312c497956256618978c319a2c49b0cd1562c4b744575)
(br 102
(k 8 14 0x4a49a9571294ec4449729a4984990615527ccb0cb4f44f452981252302a69562562ce55a6ab182c4cb09b1064e853c9a94d27ab1956b482dc9b1062222224b95519648c5b821a4bb02534b492620d631e424665849acaa28b8a324990d2aa2462ad650931194d53b0214ab55c534b2b0239810a254552ac4f4a74441542ac5b8a7a22499060f22621569ea22222c088b8932749b02947911925cc70a52ac2a8a296265aea10d14a5585590655432c9b1111960a72144889d2ac5108550c8089191912332c9d8408ab444935444c429cb90b109714e2be25ca99512acb90a72951109eaca53c589261262ce4acab0ab27ccb0cb4ecd3)
(k 9 18 0x931962ac20417ab28559961969d9222761264b94a338558a69413a58112514a4a4b29811e44941b465a6a1d24bc850cb2549e8a394a6981acd325e5c8428d31061dc2523492614ac08a79421762944aaca2e49d08509494a49852b02176a480e232495102b28b10ee4f5311294ec5c8be89eaea12652895aa62fa1d2a991159454c5da6a26a50cb92aa1362543c9aa0a52545c8498c33a50d02c89f24c9d245510950ab2c417a8b92615645c5393d12a2f4529962ca5086a89199612ab2aa20ab1622f45d4d50ab5446752416245d49156162498a499605d524bd1541325c9651250ba2c4bd0bb17a464930409560ee4988d27a659a61074948c9511a69d85950d2564c48c89da7a17a5442f45c8648b95444f855942a483a4baa329d8aa1561425949da7a2765252f13d5441922f4ab0fe224a512626c4c8c930c538528812ec509d2040a2e4acab0932dc9519c27624c618cb3a45bcb916e13d5946b06b0912e43897a1862ac9514f4bcd32143a4b393d25e0a511724d650cb0b8ace4ad652ac19674855962c0aea1622969899d08c9252625899624a9793d12a06b4344ace92521d298874a322e29eaca17a4f4c0942698658d320e9d85e8cb1950eec084bc5597a26c508ce9964a5631650c090632c4087e1624bd2934c32c83a762195219213e2ac264e92964644c53d0e929e50c45c9527a4989e942b28699620ab2142ac649d227c2c4698e924c2ec7752420e298498c31ad3b27545))))
(br 147
(br 105
(k 7 12 0xb089eada1025c823cbd1352e491092941494851424ec9484f9654d5692625488894d27a1b45945f89f24456c4d52b4eccd1111651722fc910915244a53b10d2621e4244852f41dc9d5444f453ace2629e94b2148285b9013345f92904a9761765888b9721625fa9225623c56c9f2ce9d82ec910991ac4a423d31176548869292242acb12f545)
(k 9 18 0x45855822cab1629a8a596e948af8ab09d1b22acbf0ab1aa829762be2c4ba8514bb1927485d8bf414a591e1624ac5588f1111652225255f0b39b2c393620a14e7485599a45826ccd0bb364bf09b12b0e513d544959762224f82b45490a4d84f5515255f17e08e0b12ecbf08694926c26cc71dc3d8af93e6c8b4885135394394b49414444c4bd292122a88548910ce214d92ad6318c0c6339511ca2749506b52c52cb909f334ab06ca8a4d49e96e22e5f85b89497a26a1ca9eab60812a5691512fc4d48f88fa7a668358a10bf0d6ad8815148b1570b71352556717e0ed524b2855aae9e85f9352926c97605f32422c22c9499a5b8e90f223c4447494e16e16ea58a71162a49b09107f26c3348b08b2a44e97e0f25442fc524e95142fcd916723e72976a982445daa227c4a4b713a0da2445f85f93a5585b8bf5d447c1ad4127a10d5a5472625489e941252282409ca17a1364a85489d2fc59cbb135334d958c8308509d2aea28839ca122a882744311e15c23c548b619d5b03ba9e5d828a319761e44e8cd063156728a493d2ae2fc7713e418338a7976156419b29185e91121a2fc4d4b908f12a2929e9053544344292b13e4e92909112b354b092955c27479048aae162a496105da9227a4292b54429418f164a52f42f4b119c244a11871571644c4bd22c20aa888530e9d8a89311420d61fc3f27494a8a12514555d412b628a4949aac254445d2917d26a4a5491354ac8891f0b118e4a4224ab11f27501394514588a28ce2c249495a2e40413a8092a16156c515072522a28691f24a2c29aa0a08f2442044a93a1e4bf364c3))
(k 8 15 0xe919a2c50713b0e9284658b7986958b0a860b1275810811065b86395725e46942162618a3a760bb18691a9215265848cb10b151c48ca3a7a27a5b97a9289d8a78a1a0e1dc5c45255116250d3d48d050cb40430c5b8328b39729a8a199a0993345ba56156494bd0a09222240c2a0932204224ab0cd176a8a4605b9263b9492764ea3225e1d250c2651927aab827a47854981224b10610e20893a52b25ea88468b9132a097a2864649597104c926a088c90219a8093d5942f4a18ab8ab9121c4934ec25618e8094a0fe4c8409524f42accd32d29))))))))
(br 132
(br 143
(br 97
(k 9 16 0x1062e49185292e1064c81dca314a2de1469693a19627e4a9562ca9483983585f0ee51839a425ca562aa2aa2aaa48ee1722752d1315349294211723c87829b0e0fe0a2518a390e071294ed2e41c41063894a24c1a43f932172294b74a4444528a6ab211e4b9560934a48b9969e8508831920e211e5d4951d425d1715c4945551720c545290932b211ebaa0a5284a4a507907f244a8a7a1ca14aaaa0a0da509321322844fc4892a08f2544194a5585592314a4e809a4e83f932438ab0a1484b938c13a4789e89912925a274831472c6ba94a156b684e896ada6a8518519322441c43f92908145ca50912465caaa13d2940e2528b75544c4c90992750507f0a504094ab48ab13a418828ab3242e438ca50a5554910b90772566a92928c14a4c8a308b2dd0f59413a3248b09d59c20477494bf08708716e45cb390622e10e25a3b8b62d62947688ec38769562ce31d0f029a1e38c439c643cad8e610e4788b95627a28cbf0c70e655c77090aae0b755c3baaa51c2dd0f04a96e21d4120c4fc45821c8b38c8b88f0eea58b595b27a2d6a685d5575040ee2fd5b5bc106ab90f256b3859d412d6116948b8a2ea58ad95508759d3b09588b2fc6a84188b45d4711da70a0a9217531d7125618e9f843a8e171504b7049aea262828ee2aa33eb8a4a9188d92322e1269488b95628ccb2b4274528aaaea0da2aa5694d28428e2b57512b0ea254274bb594122568bb28e528bfa0a2d6aaa8204a8ad176b685c89d59452a82132294a68334755d42a8528ca0ca55cd51cac090215728424455a922b256cba96568440840b02302b3a4a20a15a7282844190212920cad1675ad550712944f4aca4a0ea254518ab13d28e236aa94a39575484494728728d21462dc9909d3545e83547714167c21cc716b1469095a1562b4cf5c44fc948e52824ac4a44c871aea2821dc949212b45d4d555438ca097953443d3d54489)
(br 57
(k 9 19 0x2465188f0991265384f4a68b90a333c1a228c6b0ab32c3b97a48d6305392e27a0ea2956913161c29d550a141563246639222dc3345c85586a8a72dc28614a9e946254b397a14a668968bd33c2ac9f996b190614e14e488488cb2ac5b89d5c40ed25a519aa25a48ca99561726684593d0872ce25c6a9462464b4a72f42842ac28d2d2aa38ca50972aa6a96e9585e8c711614a1467688b0ed25c870a329c0c710e9e92e0874f4a70a528ccb0639461464099e0a725c6888b996498a68a9a0a20a504a50cb25a334931da55821cc715710e5587708719a24ca748c4b44b53d1210e327a4b88b10648c66aaa0e31264b83595628691a0a29a55491a4a5b95a08e58c11c7894624c242a1b365244152315927a4842dca309e96e5644a8a554c6792320c4f4a486a9064e8a98f12920be12f58c9f94ec589090627a959232acbb04994e14a13d22cb394e5e814a9e9161168296e27a5c85b90616e678a9aa6a8a0a594a493125a25a4797a4a4294b91312866a84a8d553416ea999a0ed12629cbd19a5682dd5333c4eca69432d26394609520a27a52863a5a5e8ad32c54c9e8a9a7648c21d432ed0f)
(br 67
(k 9 19 0x2363c4638ba15a2385f9872ec2dc5d88f0a6a780ad29c638a64589754c2dc2dcad2ac6593a2e44a8a11a2294668bd0bf15a638948f1172538274bf18e3b85b4829252b44895612d22c29d471ca3d8284c70992944fcab0ab4accb0a48ad12a2a4411e25da4617a17a4886c8bd2361b259d532465d85597224a2a6aa85da5a6a8548a5334274cf12325214a8d8a1156659060a5244aa8e50f127a568bb0ab1aa29c1aaa989d2dc2ecd109d2522accd14327a5f88d996a78788488c72fc43d290aa97e8d86592e1222caa38529762b44f50f50c0ca9484890f3c42845f98eb18888548ee6a84f4b717616e668c71a2a98ba32a13f12cbf0973944ed0f063aea53497ac63263b855d6318e96855cf116331d3d0b7aae17e6383093d4844f50f50c2dc6688798e18e558bb54c8915518e08b6552d0ee54c32d0503ba822b4a49293952324c34421e479550bb28e28e87b4e25cc71712762ecb19564ac2e45d8ad2f611225e3b98e2924b52b35450c918930a196720cb713d2d2545a10b914229c87840906172329329486a8b714a11e768b19430d55246594b14b59d2d055aca9e8499550a22a4e53c42f4918919722b44acab2860d52246146510f1dc9593d20c2b4558728ab2dc1dc3c9472f4530ab0bd24c889230d51a24acb75c428e5e8cd09317c5d84f4bd29c7f54ca3052865893264518d11aa18e6795a2562566a84b4d5146418d90ad12e638528a3344345232dc58c29468a5614d32c5295a354ab0488992a4558b394a22e418444ba94a3552b02352155435482a9249c2aa36a521aa2952d1752aa9e845a4a5697e0832944acb719e25a6a82387f28c0b61b49195a244b18a12ac48ce52e4e3)
(br 102
(k 8 13 0x48c192538bf1431292fcb719e458770b72a632c970d65b92a4c85b94a16e5689d07f2e42e49717e15a4a4a719e418418a50ea2a64b52312e25a27aa9a5613d4fc20ca5324ab05297e08914e5298e095264828a72dc12aa995a1321ca2b89d98e9482b436ac627e294c92ac2945690f1943945688321e4e92617207f0eea9ad634426440aaa0ada4e4088d16e264c71531322a69d8752941d44b89594a31cab08911a2ac3942dd2b12b1d4990b91562dd4d15a0ae20ca54a4a3)
(br 92
(k 8 16 0xbb16e05ba4217a264bf19e459061652f44ca4613d15a2fca79232c64192f0a91ac4b95610625c354ab0c90a933c4f4c714b2246b1652aa3542aa6a9321061dca50911923d97e7181f87507b1dcd511e4a4238c712e252528294bf12d354991292dc3554d12c1fc9485ba9a25a4c8be0f62ca4a47684c8fe23c5287512c59425aa214e9197a1aa25c17cb72ac1322f4a50ea29a112969aa29a5b8b49654942ca648ad1762ca95956938aa86a9da1aa1aaa6925204324adaca2d2594ab4eca3)
(br 82
(k 8 17 0x17e5589d98e2f4146718961566585f92328e17e518409ca3d85f85f8c71ec2845e91615a4acab09112e1eccb26429c65846c912fc4f4bd0ad2ac6a85f88889da82638389964c8538878ce1dd2d24c22c918aa84898e2f42fc4ca1e14e7288299210f31ccb24c54c8f0e22242392b62c94863a7615331c7707749c3445f07298e65946256256918932ac0a30b6276554931564897e32c4149292d22e648e512b2dce315c4c431c24cbf554ac82fd554a414631d5550425e5d8a395528d2d3c44aca38bb8ee17e12728c572f42f4c90bd29c2ae2b9961412861c66592117a25a2e05e9462b86719629c15cbf05f45cab03297a4a48b8ab2ec12b252719172fc28c7897a35428cab2dc83)
(k 9 18 0x4b85d96e1924f4958ad04a9762dc53a1e1522ac972960971aa5384597e29e5b8c70d617647a860bd22c4c4c91292fc1ec3b976b18a617e2ae5584b4951565b8558bf1ec20a2fc8b31c49429d432ed230991921322052312a18e3d88f1566585485497e0962acbd1aa192678ad0a92562ac3391732c2a44c89e9561564a8d52dc17a2a464a7a35455893851564354a092d48445cbf2ec8304788d12e27a4a9923544c89d0ab28412e5595a0a93246a89912e2743d8ab2fc2845698e0ad1069694d1ca12a9e83ba4a5b9c617e20a2fc1dcd519229cad09d0a913a6a97619212e568d517e2ecab11117e25a6a8991ca5b85589d0d52a44ecbb0d53247298e49823c2a4e30519552fcc732428c6388f2f42fc719aa1964b85f8a926423c5e8f128428c4191727431c50cbf0bd2ec4c8830bd2fc5698e26431c8f0991942649d0993c4a309191e1dc5f87b0a6256419aa27a4946385f8832b411ca338c3945e8750f620464996258638bd0e529c0f26387897a0ea47831d3b5546888285f2ee2f441527324a315c5346a85d8a915a0995249897e155550638bb1d4aaa7a15a18e28cbd3942b4354648bd58c5485f86898e518077354bf58cbb0c929c2f8354bf15a27a6486397a2ce5d8719129d84b8a753d0524c4f412e718c72a45684797a32c2b4830a32eccf05953b324918ad0a312648c5397612329d4f0bb49c23cabb2e0bd52c264a6a0a1c641432c954f45f8829aa9f8ac8ac8ba9265250514b5340a758c934f41469299248cd12ac91)))))))
(br 152
(br 82
(br 65
(k 7 12 0x5d87913a43c6ca5a14210f4b55f1b214e498ea0ea2fd1111b0ea514cb051a2216e6c8a117724c659562ea1524956507a1544f4a592124a2ca5fa8a2ca146365750f29697a165544a5865a7a674c092517a3643649ea8a9485f8bd2ea4f44f4cb2420955947b8b297e28465a8a1ee6c8555611aa5d5811412aa1b2485754b517)
(br 120
(k 5 9 0x244ef2b60ee9585f9c611b24d65554594a592f2845e8254bd17ea28ba97904f946b29550bf31d2d)
(br 175
(k 8 15 0xa322e5953d30c51c9750c28ea191756c698ab0a331c1b22744fa561ec458bb1dc4ac518c32b61864ec6394f0e6a188e09659ca783fa5625624243ca2a863029185e8fe458ad896a565585e84f4aaa765d8459454b44bc66a2213b4acab18c2ecd329c11e1464ea5a25625669a760fea185d4b28ada4a5147f2f4bf04fa860e6444a314329e458a995613d50d3b09713e146458638a318c1cc95956b184792d17e284c33bc0878d23194550c5591109694331c5d54558c0623194628a2866390f30c286318888ea4940ceaa95a25a23c339566c854ca189e5143d9424d82b87b1461dc31c3d8e6061aaa514730ae2ac9504aaaa29ebe9651da2ea928639414b41863ba8a40825853a8a46c514ab2441744a9051522fc4b4a323ccb)
(k 9 14 0x24a948bf09345c55aca165514bd0cd077514b299612617eb29252aac0826a2222e17e4a8bd1569682fd6527a17a1566c8cb51451855a5a2422caa292d24d9f11713e28d8d19a514cb1051dc285811554b4889021563643b8cb0cb514514bd27a30282aa252d3d1963642ad650ce97aa28a59411d452cbb9474ec4ec595432962765955b28a2ad2d09f0a31b223c6a8c751c18e538d35dcadaaa12332cc0890a76828778e307f2fc2fc930bf34c38c5fac650d1705c8815142ac3083097a3f83f99a0b61fca90930c24ed21061065a7a3a96531c184718559366c824cf717a1965f9170ab2549d88b8bf5541dc9da0a4882aba8b091129e14e32827a618ca478538ef1dc4449296110f1dccb0cb0c956c22e61a8e53cbf0c32ca2a25f53d09510296a5611751c829c618649c30cadade5dc4145eaa24ec38c91a9e14e4ad530c7b1260462545095a8a4bc66b3a3548885ea5ab5856cbf10f50c3dd2b1462766689f8c4a8a9e86988b97e28ce3595b70910cb3dc2450504f122478cd12e12b286b094f14f12d2f44b527156ad829d652c24ad5316529eb7b3e2c24a43a92d16128a829022c217a498a794332c584d954417aa292d0cd0bf6449eaca22eaa85ea0a18e2868b996b5b1628e5f92253c30c559de12245ce312d50c122aa8d35fc6585f94315b5542fcef1963387788f28638c48d4f1964f82b66197e48c51ce319620aa7890a86648ad82ad655144f5612a253c1469d8d95552b5d457))))
(br 102
(k 7 12 0x172968ea12d4f4ad152146688ca5c8610f220424c3a8e24e8a98968d11b25592a1264b4a95942dc2ca968569b216e889363bc254cb5342b413e28cad14e102498ea2a624c9511b25231cc316e2a55509f04999626c5395a27505)
(br 97
(k 8 14 0x9d0d90f21dca303b9462fc911022f41b2908b2a5a28c36aca15a968ab13a9e85c89152c28c2e4bd0790bd1fc1e4c709328cad5d47502e86b2849e8509721945f8910652754509588f28c4e84084e92225a5697e6a81c64f92213aa28790e35ec136a18cb28c2b457d6715f49c146b28d913aa397e1422f456a4292859d6504eacea697505f91e2ad2d1615542044e9672862aa958913541de32d6107726c2dd2b09d2fca596751444428ccb1b217e4e8ad17a13632c56a9a3f83b8ad93623c2dd430ab2fd1b0cb28a28a32a7a4a84984789491724ca29422541229f94324eb582593a24e9183bca111e2765685699638c48c3293a3c85096e0795b432cad13b12726c9132505)
(br 92
(k 8 12 0x9b1b426c49496a424083692f0ea5083d8ab2445143aa7a09b4f4a589b27cb28b750c1ccab053ac6418408c914b2dc4949f12d28e4ed2138c2dc408bd34c6b0a1a4a2dc648b297a13e2dd5509297a2ac29c3f93b17a1dcc91d42b40ea3b9022441d43b8e34ec1da408488ea8884897a6a94629a0ee51c768ba9929d856840906102478ad354678b7156458568a31d45489d4b43244e8648ea509ee0af9aa2aa594768a74ec810ad324558488ad2f40ca40a22274bf)
(br 57
(k 8 15 0x4bc7527e414a286494219420c26c658ef06d29c4fca11112462854f3241d47b8ba90527a3dcc922e4884f4911926395620a0ba494324698831544e888a56508649aa5b88285389b1d41d4d528a1956714e4b44449f1022226c8a30ef2ac28c4d9260d224c9d9110614b4d525413629c3b89322248848a0a20a48d0f09328c9d09f06c92a648b704d8ba8284a82e9263249e8aa13619c538c725a2044f8ea14e55828cc928a43c558b7274a12ec2ec13a5d8a32045249d9a23646783a871902102678ab16e638a18959b24f429c9329e2ea4bd4114225638c38c558930da53a766481d451892902648414aa89125c93163146559965689689ea8a4f4552ce2e89eaca0bb585052220c29285092520a5d4369a20aa648519b2165254585052ea3c8b28b297525a4a8968f23a8444950954f43bd0514f256558ba87728c9102446d1968294d0790794f41d4691222a282aea14e2552d1aa175365252b4bd)
(br 77
(k 8 12 0x324c70689225582e8c912a5d87896e0932fc20a6895619219224c952ec324b720424c32c9f07533c1d4c719225a51831c6d2dca10bb16e3245d51125a6a82ecd52be5d94f324414cf0cf3dc07e5394612f324ab0c915624cbf0f12dc9d02052d33c1451752d13a648478cf13e2ac4a99619632493063aca6a9522524ac1923544f8ea7b94d2962acafa4a1564a9554b449431d551463dc2749536431c4989f156a4846c75117126aa89f12f11750d051752ac50d2532cad)
(k 9 18 0x408514491262045b89f1050ea4f4ab09514e3c99212a21e0c2a297631c25455821165174bd031c4b5843894d4144447507716f286a7a4a5084f8cf05594e1dc958b706b38c4999220a0ca3c89e945254bb0630812ec2ec6a926126718958829025597e4e8389712c253413d3245d0712745ea0a09f23c5d4bd1061565f8ca14e32c678b29921565f85096e1652fcbd4942dc6492a0954b4256b28bd27653829cbd276a784a8ee29e2f29089692a478649c66a95216b1266c92d12d3544e8ed05f8ca13a4b4a717a14e65a4a4f432c5083192e0fe558a483f956478bb05b4c91b45f9262924ea0a17632c2ec81254ad05399232c18cbd0718ee3dc2fcc714e498788e327c18c345512ac1aa958e333c14233c514a72ec2eccb2864788295211e4b8a29e224c6a97a0d524c5497e2222fc4994d20a33c9d0828952f4888979764f85e8499aa1264095a0c9494498baa5612a4bd1111125c829232ad4f065a8633c8b8931aa19614e9e8ef1c6638538829aa1aa4e9172fc4146a8652a4284519051aa5e8aa85444e8e31062fd49354ad12c17e24a6589314f48c8895614914e28a959760f624c5597e13a889aa0bb1964091133c29c4144e97632c24c3a94624a354a9082a9e14e979172acc917c524111324a70cf14e69a9e24a5f85d93d4ac2fce349c534aa965092aca4ac9e94d0bf19227cc68f15545548b9c6b193f15f0539927188f14f2c6558f11553557510f5442b4a794317e38d1b4ec91)))))))
(br 119
(k 9 18 0xbd25ea292d0a9a5a17e529752922e2a28a292d4ec1c6968648c315225a5caea2ea5a4a516f25a5c54548411e2762fc5dac219271a425245ea0a28a57c4ec52945484a4a362fe2da4ed0528a94a8615a2642fd6117e2ae7189348455d450719b2a091b29245c4b53b0a509714aab8529b214555c5c4aba5a5b852a7694a86445550b38a1222979052aa1b20e350555093414555110e34ec2e54d0d9514554a294290817e6c89d9260cd1766ca86aa97d1055b45e85e8d95145554d4a54f0ba8a544451c648d650c2b40e6b3858cc7554ac8248a39c62e57944423c31d67504554f128a96887887861aaa14ab492614a55cbd28a15a24ca2a5a948498b399212a192a28ab18614324c558ba98652a7628e5a40ea63aea2a44a8baa8a968324534b7186abaaa1560f2528b9445214f40bd30d4514538c9684f8a716e3342dcc317a4a84a9461872d2a28a2a7a28a2daa3a5a28a1a46c85b8f72ae51d2d1450bb3c4bd2554318517509f5a52d13d13d4b4bd0b4a8a6c94a2c24842944b545564a497d1855b4a113d0afa42564b88d14b44b476951282c085f8bb07730c244e312e27ca9a76083294294c31a21c654c3a9928885f8ad1a2a484858d284948154b712a2525285b85fa525685b9766caaa95850c4e84696e20c489760bb364ad0514bb2524ec438a39466c94a2a4344ab04eca19762765694a2865b8a28ab27a50c9108714557d4731c4ec554e31462dc488d92921c62dd111565f8a28224732dca385194a14a8885192207328428511122294ab2f453c31c8d89d1562856315f15653c4b49b54c55c5c5471790915553b14726c5154f38c20c20d4f14f2ed4312d29e18e15a4b8ab2ce9d850a8a136978e66484b4a1ade2aea285154b57c57d3d1292864f56709d0a523c2249f1562b450a761062dcafa5613a0d2568a5276296888ab9222842446397a5154730d25)
(br 146
(br 80
(k 9 17 0x518b928e2ce61851c9131c7b92f0c74a43982ec1729eab634ca9a4e48c10ead8b397a4154713d15b34c34d474bc3dcb38a38d317655452ac2a28292b195356c56cd34eca704d93b1a6ad8c584d94756d5324630c8f09e8f70e619254ac61454f4555210bd41451d5954c09c2e8a294e2e4d312f28a91a9e244bb1721766489710e2a61232f4649165385398e17613e04757c8b29c731232dc2f45c8c91ac2f455c344a7324a30a393e2045c8c710e09e5b8a526c53455ca3b2e4f451c9b30c1d454ca39672f4528c095f30c5b8618b927c2f4485533164a55720d431230458972462994e1232be5d8e61721dc4a4bd19e5185e8b734c2e4c30d32465582e4bd0b934c514a396e1a64a4c3181252558d624256448cf70c317aa48af84393a14a5c8aba522ad3d08717aa39060b7204274cf05193a648409861922946197216e3987b8c32ac9b4ac2046188f09d88f63c58d8b08111eb389e25e4f89da9e2ce8d82052f48c4a44854550c2c62ac731462869198e28a25e948f714555c48429d2f1ee55840894a8ab384bc8712925cac9670cf3dd6f4accb)
(br 71
(k 8 14 0x56c51882a4654cc59671592462f4554a50d12426489d9652e24fa862ee56418f294c315a7196752c2b6b38adaa632c326ad8ad861ace5f8b38d332d3b0cb48c4842e4b89921c42f4d10a520431c5c545564244aa8bf1a291a86af8ad9231a613b324e317630c17aad86195b1a69d8bb9c605490e698c314b1452f57759cbf0e326c4b4348d917a24427a5e9a217127c9e85f8d95552150d4713b05fa8e116aa84193ea1832d3b34c50d4b16f2ae919ee19356c55896967316a98324b38bba8e5f98628e6983253b28e28e969c6938a994e2e45d92322c176a98cf20c4f8af9362fc6585d8458912f4ab85f9b21b21765e93e26c27c2956732d43082a76242a28f727a5584e84f95215229c4ecab324324ad19e7183449f15228e52852a7627648ccb34d4f)
(br 53
(k 8 14 0x31c55ca39862ae4aca396e25a548a38ad95f4eca29922ca12d2b4c3069147172968c927c27cd906ca42344b714712228c2e4649a20d12e4b71865ea8617a2ae4bcc9081192569960c92fc276549c625a325430c932c32c4d8c9186244810cb2242046489106d4444443b91a15628ead8ea16ea19721022aa5352d08155c204771571c450cd90649574eca194d32c2ac9117d102a495abc849ca30af8c74b46c93e2dc9b12ea18d304fa86418519112e5490c95644f4c315f51c524d32aa2c6a285c8af986a1a5613d29a9394509f50cb788297151c3b9c607324427c538c750c8d996c585189705e8c32525194357ca5828cc911a2dc4397e0c60c6638649462fc25e5196e2be6184f8e64d85392b2864a4a291b20c4bc518aca8646ccb0b914e172548a334d67)
(br 44
(k 8 13 0xeaca9711574ecafa564a42044aca72242b4aba9e27612d2b4488b951c55c8929e71819ca51212b4d90ad1922be53ca532d492952d1b20b66392d0d25397132414a6c89d2dc29cb909d30c15a6485196e11261851972102a485ca9e718568830a527c2948912230c27cc932c28c4f8cb0731aa31c4f8ad1724897aa18364a50c304194a5b9c610214a6489129c2ae1468893d242719432e41c648871a421dcad1432422425691114314a488c932d7909d0b917a5189713e30c34c364294bd20c4b84195328c50ca29869585b8772869d9813165d85c90634c2e5491692f44091129c46c554a50814a4a28c932d67)
(k 9 17 0x4f47911a17a2dc890cb0c74b43a8bd0d21126c844a8a184a505e8d521c32ca51365484689f3244ec51c8317a57cb917911217e3642ea5299617e91b222e42fc568cb52428e418bf2f4910274ad4b46c8b714729c28c4889f0912ec244bf2f4122528c724627c64996688908b71675c49d82748355c16e689b2388418b709b3246186489d94e2a46192208129c10e57c57ca74ecbf09d94ea38ad8e22be4d871896a8e418bc961514a5040a222224d97208716e5483a9922e43248d08d1225e859c26d212042f4b932214e688908e207134491295430d90c93449d0d40ea6488116e0f72bea28aba9e25aa59472945c4a694b29253c57ca3a561c65fca795b4ecad13b13653c26c772e4224554ad292638c32ae0a54f4ad15932c5b8418ad1126ca422924e8c913b18e54ca484e8ab98632d59244276535212e417557cb1a7a514b4852aca5245a5812f417e4e848c912b4648568e2b8831cacabe13e2f54f14f2dc2924d8cb4bc4b5470518bd29c54c830831165b863996ab9a2a182f46ca86122274519761430875241ccbd1214b4bb12d13a244830b717a5188129c2ec568c90a32dc698ee1062dc4f8a313a2e41dcad30c244ad8971a61a69582455b28c18e51a862925d97e0a54b418e9690259444825e68a5a4e829521112186408569a23242dc9d3646043b9212e413a2e44089f524364d12449b03094a192688518bf14e324810d12f44bca1945244cb59c47)))))
(br 149
(br 170
(k 9 18 0x2be909593221126a84f9922e2344b713296829d7534d3b14725a5182641e5754ece32fc0875d44f8a70a710e4ca765c89f93d242568b60b895a2a4408b913209ac4a5ac0828c50c0d65c9c69d8b6ab850d3b12955d651750c310296a9216729e57d752a21325d461a92484312baa7a604525650b8aea3c52d04396e2422dc4c8d513e1aa568a330c30c358d52e4204cd55c7704084f9e221c21ce32b45d8ed04384b8bf4ec8b9c610256d2909d9612522648105925d4529426c2b4733244fc3c494abe10621c28c7714325d570b09412951730ccb038ca292930ca50a39864d851cc32a64a4a31610492945693e13238c9497e13b51cbb01e483294568890cd264b73642dc4d89f19204082da8e32c20c5921da714717e9d8a38810b2af94a1752944d97130c1c62c8d524429448852a4227c4d89707f12225cbf1465c817e69a8e0ea5c85f92e30c658d92642e42dcc91ad11043a8a18609dac2698b09865c85b8b91867187195a1172dcd10993c53d2921862dc5296729e14a9d9454a421ca28949452ec6583999209b2dcad0c92e4f71290c30ad1d44393d252b0894b3a908968a3ab22642e53b028d2d2e4264b759c4f521444a1)
(br 80
(k 8 14 0xb919625d3d0a31114f4acace3dc948672d69e88132a0cb4f56d13d444444ac888ad22ceb2a5a27a9092a2864f417a3c89e8b38e65d8872558513d154129674810a9186718155891cc674f105d96b5a45ad0f246b085b8558b710e2c267a7e2c21a6678cb186b5833d672762acbb090b12948e20f713d2524b8d90fe22932a280d25e88719e2ac594559572dc64a7a27aac9112422c25ac21c952b248426cbb514e508b9690551ca5c953099286584569574a42b4ab4f45a46c8c30c7ad217634d2f2ca59c30c55ab23dd6109793d1cc7189917420c698c33c4614b0a42a28264ac9813dc1a639ace4842ec45a7a17a30c794b4a5)
(br 179
(k 9 14 0xb693b2ca5141e2b6945252658a29b216e06a96eb89061325386710209a32c874b421ccf8b29ee5e92d14625a4d8e319630d8716508351421d2d0832dc4a443843a8a20c670d91fc2dca32fc45c2f48743c19c39abe1184ec49d411295456524213b25432cbf14e196364bb095099294488890a520c5397a09713a6c96ea28718b198638cad18614a518a29769d96512e3b8831a23245386197d32d570a32dc3c4449450f13443c45194558420cb29454a4bd4f4354518811a61a24198b0b715a0e6519c631a1aa294a33c414e5e85196e16e4d8528d52ed530618e63c427571176a2a5a238ab9851b212932c544265412f44e8b49b2ce93b1113b432c6746c9570c332c9d8b5ae25f545146ba85685b8f113a10e7192a13e5c86c86cad227420559294286c89711915a4d509d176a2a5a2761a2484a50ab8ee7285c85d94e20cbd0a09895d52d0a313a30c71a2217a2f6718618e31cc4e92a2d2545454f4590c315227c5c89697a1862f44bc4a5651da5c8ea27a5bc30ce31e24a85b8bf2c6136a18bd10616e2e24e98617217a5496534c5ad615144ec2dc548a31865e9113946b)
(k 8 15 0x5e9650971472ae5a42f4ab5953d1412ea0eaa3a5a055a7aab83ba921866c89f9652b222ea094916551d2d09f9565e92a17a1a61a664d171eeb592f16b4fc2fa71aae27e27e9e831a2e2fc978f758d450770c315728cbd147444e51412a21ee55cc3852b0a0b7365612d25d4bd2ae5643dc5eacace815132d6961d3b5143dca38a2ab22aebaa9228a09f514324a394e28cbd0e532c6cada18551429ca2ac22daac84a8c2a8a5d5491492beb284f94714a4ecaf9850bd21c5ba827682be3994e2520d6b28b2906518a297e3125d8a389528a294c31592ca2fe51d6930e0e330e28cbf0a9abe5384b88728e28cc35d53b1572c257c3b4f128a5accb4f42a6c38a98cd8cb2464396555c146595573dc3dcab93e1a22a65e9412dc5b4b498133a12aa4a8e28e484878b6b0e3dc30d575c42542ea448cb4f4b28ba9aa14e3c43c45c8659da43b0a5255f4b543))))
(br 158
(br 147
(k 7 11 0x618619422ce968b384a8a3aca414a308343c41ace284a3ac628e6994e2ca142538bd1a62926191e30634ca4862c8f2ce5e95753c2b45941ad8b14959cbd064ace2fe59c6991e2953b05d4d12947887892a9697e15a14e9d86184a8a71672953b099524591674b41dc51d3b1654b46b12d0ad1a4316ba96551c3b8e523c2ac1e4a5161394a785d0e526455cad07553432495284e3)
(k 9 17 0x5f8b1969078996196ab8bda9226d670ab94e2fc18e51996c5a1e1512fc508b394e12a65a2253c2c64eca2a1ea18624b2a223625d4568bfa8210f2b2554a74455b0d10b9444444c72fc31c59cc5a22658418b2a8e2ecf117528e16528e64a2258c28e888a912a5d5551412b4e306898e54d43065a1ea2a5a1a217a5085c850c994b45f88d17625a6182ae1fcad264638c332c58c32c7317230c58cbf2f56b0a12c20cb1c44ed610c31a650830ca12650f0cb0cb1c4e509fac25d89682a942418388479ca276aaa821a22ae508345554b4ad294142a785d8394529065e8504a54b5430a52fc2b455452a5a7196e1552c216e2f55720c2d6a78529962c6a19760c35554d0c30c31171d55526452c17e36a0a4b455cf11a2294ad1651120e265852c5ad5726541053aae4eca192f3c4a79ca2ca2ae17eb0ab625e7894f43c934a41c630d3f0c91ca43d43061ace08f5d54f0d628450c9f8af95b29e5294532cbd0a70c3093555431c60a943ccb0d4a8a334b0865aaa648aaa9a1c650d750cd0b71b44a8c294a1c62aaa1aea5682e8bd2b4619122545585696e29e18e22543294294c914315a5c8a18e30e353ca6942728685431c630d4755c286b08b095f1925294d30a16157cad16151c1c6b49612f2286af8aface728ad94351415a51d4316914357ce5064abe61ca0acebaa76176052af2af9572d615612a5dadac48634a52b4b48af871aa62ceab95b051cbd2be568c950d7505b95714e568294ad30ccaaaa9683a87185096e2eca98ab254468b90a79262fc4b8bd94f51ca544521))
(k 7 16 0x165157554728c330a54d5725210548c508919b29fa8a17e2b49199653424655465aaea08538414ad55d4913f29227e94a361712aa296918c955d2d05f90548d470b38bf4a53b0245451a15242fd4146d170c304995532c2dcd518e30cad096aaa354b90c585689713628c53aea638d50b930c75061996284e50a312d2b415a538a31d45848115528a468b09521452aa2e8ad2844b4b932521)))))))
(br 102
(br 101
(br 85
(k 9 18 0x13d13f4c44c51b21a13d4c5450a894f4cca291114d27a2fe2c53529aba89aad28c9454fc918b394f46c2324f4b2a7e5a4ab95147d630a791921a9994510d28a4d435a7e14696843a4621a08518d3f24653c4b53110d26229d3358c9f04fc4f23610e7b84709117c4a47f13eb190720c4cc62c9995129e59c90a7a41c4b51f14d12122e9e842a5a2424c53513316d4d50713b0c0a6a4c53f4644c54f06b14620c498a70fe8fafe568b189ea6648451446d672424cc4844c53f2668b874a9e15158d1f24c2152d0b19330875053f2a2152968438388851844188d46ca503aa7e0ea8d8b511b2941d52d12d29a5888d445010d315910e9695713153c4c42aeb7a5a53d5112326611a69a8a2ce4b5631451674b498a4214a444364971112b253824559162be8a692d1b210e5890248d3f13d030a624b4a513d10e9a8418872043a48d3dd2b13f0a50c2244809591111223584d52b16567009a4fd33236514910c28c92925a48426a8ca22bc84995209146418c528a90852653d08553c3dd2b3a421c3f81fc590871ac48d4f276838e9204e5)
(br 97
(k 8 11 0x4cc8882b54d48425c98a1e48d2d10239a2e4b94a26c24c4d96222e4f8e55142a228696896a7e3944fa8a47c654ec99abe27d6321e13ea29170c097f4d42c54527a9f821d5713526648c9fa0e27a8ba5a0d62944ecad28a72a5214a14a20e3b8bf20c4383189f9062223988084da0e4c47708715cb509f8ea0ea3b92e27e45c5288b8ae2b43b92610e1dcb146c2945440ea51a5a4c89108346ca284188b8ee1069987f059d6328a9992e5a85a88896925c10625c4996a45c774fc4c410251a5a4fca289127d0d)
(k 9 18 0x2386c88c9231e41e43f88529c4c4811192244688c8b1a0a4d4989526380f2414a89354cc908aaa5a2ca5fd3f101394ad11a94848ca925a8681229a8345354f4395292225381cca74b414e4d88927c31c46d192c21a29495111b2523989309108747c9590226a4a4499512c29e95a0913944fa8a10f3949694626a31c1814d48112b505290a8a52aa8a09292aa4d50d11b12615c9483a98e96820d41119244a8a8a5a85a91b28e44451c878ae27a9f84452d28255420d1b2a2868504b510d4ac8789151446c46d3525a16a8696904512aa2820d0d10e3b91112d28c810a0a5a2b44b49aac609347c9ea1e0ee18d3f13d514c72fc9904994e14e2c8ea236112af8c62648b8e614e2b83a8570e62644cd172763b84b50121c28c8109b06129c2c8990d220c408974a429c0f24da3628c46c9711b0771cc870a32041949888127c46c932b418c2448792b106122438ee2054510f12e0ee418892a42b49880f2968ea25ab489143420c1062b52d4a48109690d2042baa20eab089492d3dc4ac56a421a61a6b092d43c1062582590e10c3b89b09524d1b0630a734c9184b90612249848902a297e27e2aa9d8b4868a5a444225214f42529d8b213f4f4a08a094327e96822438ada9089489e92e57d33404252808889014b44f89f9223028da1a0e615c1cc15d3b2c64984c90e8f85d53f21e1052b6c0ac614357d2d12d48c20521266988879630e64cc4c49f92613e9182250110c2663b88d10e8d8e5514c729426234c930a74041dc879361a64384d8734ac232329232444ac8106b10250c988991691249f14529a29a24c8107929c4384d54d27c24c518652b44c8879330872621acd315f50c27c98a4620e21c1acd328c490808ad57c404d30d32be95824ca743c734a421e2324fca72ce14eaa8d607329c8ba8647c1dc1dc910ea2053110f0814c49b46cb1)))
(br 143
(br 97
(k 8 14 0x25a52c5689697e2d2878a8856a5a31632456a7e25a58ca593f2fc1024390649cab12d27e1514c42ad4b0439569f94d14d4ed6f1574f4aab4e12d5049a90127a28293822d2d4c4205210fe10114d4846a5414b44853d0b54648931c4c9512aa4b4a696a2141065f93a17e21420d2b08341ca51620879264c9230992dc4b8368812c42dc9d0990fe2dc1fc4905f214a52242623c9812a252c22d270c7157504989514fc11282844aaa4d45aa4256a5228656450d3528e554a58aaa8227e4acaaaa227e202a59470832aa4aca3aa217e15695a8296a1a31630e22d5b1412dc25c55a0e16d51c9f8be08b11d430970972c4558a607128216e9494a0773649912215a4389713a27e5a8ab20c14a2789710e27652c7727e20e25c5b9475541063b84b15624d672fd1b)
(br 81
(k 8 14 0x8b04eca520aa8aa65542a29a97231c52c8092b2aa948638b92764a4e508293129a4f58d15321a4a5692820c7534a98a986397e9a93d21aba83442fd0514aa984ad354342fd2954527041b1a2da4c84a441441929604c58aa25262d6958c2a69a8c72aa4f458c58a522aa3b9ca878808ac88b1061cd9f10f21c55d7725219e0ea256558bab060e667ab2265530654c925651d591595344c9291592a655b162e46784c98eb5840899604aa84ca5215519e3a871126648949232965884484395a1065f8438571dc2fc9912a528ab84aa0e15a63956b682ee2559554c2dcc5a9a15321ca68935bc29420c872ac28e5ad011324c4c709343454c1ad6b33c1325384596e1a263891a0e94ac62ce252458358ab0ab21cc704f20c2a286886ad69582942b56b20c6884194e2fd530c70b71a221d5321a3247749d2d)
(k 9 19 0xbe256a989f94e25a808e61ac0d62b2605191ac9686894f27a4ad694fc2ea1052058b4fc5f18b2562b48b92d55ca8813c6b46c7304d48d93d1b47321c3fac60730ad2045f8870feb183f8958e6a98860ad18e122214a71cc2b49704395a41c5f89694e09129c4a85395a4ac7354c5305686b45c298484ad13f1ac8709d22e13a099274868ee52846c3f9325a8438912acbf0770ab2b49704c8b11cc1cc650e5162265290731322542d46d2ac1922b8731210da55851c6b25ca1a36538828a982d53f2ac4fd292b42c696a022522aca8a4229e03995a5aac68d81dd4f14e728a689911b5bc4e858d534a50f2dc14a3282fd3b0a558c5b8ee25a2149484295625a4c94e27e2ac7290f0bf4b4549211c458c1dca50752647291263926063923244990c741c2ca4c50502b563604a3a6a4f4604504995546d0ab2a6a889a85315548cd916328e2b4aa9410b74342a6399721232dc55ade0bf24c56d5328648cc75d416ea18a198e0b7162948da2ac15a368a709525c2fc95956a984ac7341d210d90d917e9186ca862ae498a9a42246398919430558a74044c88158c5d53131d2d04d4ab54c18ea999213b50ca78a18b758c4314f0a717e488528ab31c0a6a98ae18e4c84c8ad16228256cab1b49302995631a4b8e68d82acd10c92fd2722c15a264750ae5344085391a4a42fc970a716a498274539265288d88d82824093154d4d24c2b4294d91122d42d4529021164683288b2a52904492e2a4b921a0b54fc9683f94149c992dc434434b92a6678459211650b50b7222c5a9a4d53f1652825349488b4b42ae96a461234fc48d2d0a758d0d08b2964fd1b13f1b224c24c5f0fe26a58c2b52d2024ac8712d29c29c27a9f91b2dcab8ae2968389f89f9355a496a4e2ae1b2438ad16e0ae53907295532ac83)))
(br 108
(br 131
(k 7 16 0x2b451427d290b13241cca195a2d4a984fa664d897049cad2665149b15528a5292331c26c6482a96a25c8309da5212d5555120a28ea68b692d2b29091105aac656493a1a5184581d4991514449492128c468872fc2422564054512b4a5431215e420aa194d584c395f28a96896906594b09111614a44b852a0a0409462389716a20d4d1292fd670a28814849f8398b3a529689089194a63894858a428daaa28651c9f84455125a5a945434c3)
(br 119
(k 7 12 0xbf21a31c9596e16e5685698e29458a860c72b4730ad0952a44e8a520c2425b8b10b74b4274ad27c4b4a792109f0a52dd310f719b29615514d0f2dc4b8c74cc27c264b72528693613e1cc2dc4087312e0d12749f0bf31d430650e216e6389512920c5fa6217e1d44b49922e4a50d24c274908485554a49a89485ba569684f8b7434a3)
(br 149
(k 9 14 0x971ee5f84c89f2b4678a516229e2a658c832dc2744c50d03baae2dc21a41a8e21a1ac3b88690693a5a2c624e54c832be998b0a421062fd2928c2b42b49f1620ee1ee58c25290a9e43c832dc730bf091906a283a8834b42dc7312e1ee2fc48c8508325438a1a1334342dd2317c18c4cc7b90616c3dc7312e26a4f87f58c2d89708328c3988e05106e4189717d67086a4e1023169383996e51420d3f12e17e7bac609516320d2d0f712aa292709716eb495f4cc6b2ac16a8684fd0d1dc22e4b9235149484a4a504c94aa290d04a899434434732525a89493a418435272ce19722e3592a25cab0810939464fd0d08b12728c9d0a093228cb525222e5597e6182225593162c9480ca2ad310e659c21529132a0a8a2a651494a861ee08e3dc5b877274204b59310735d5450b70cf204af94750c2dd534b41514cd291313dc9f898a8a0e6205210814b555055a5a2645b896ab228e4b4b0abe1754b5450b728aaa8968734444cd294349b)
(k 9 15 0xb53dc4b846d0d25a4a498898a825b8b09862424382ceb89110752a2a1a5a28a998b1a52252a78969471929381dd630a34b457c5352d30c57d5307713f5d49333c618ab15251c7b85296e24c8314d1515945952d14a29a4357550c56c4fc20d4358caa9470b12444fa8a1920eaa68a696a236515750b516e86839aaaa7a6225a0a508ea18a190e1dc4c445841a865ba364440c750cafa7e4cc968a194d4c52124e16a24e5b94325a86a361dc5b9471211069f85ba1a43ca0886a5e21a8882dc2f15f1dca388714d11d2d04912d28a86a4eada024d8554264b709a932a3906106618ab09a9025c49699213f3242da64a5a888ba8264ab5148892212a0ea4e8a9126135222514911651754d4a29925584a96a26a1566495a1522b45049d2dd311790418929685594515b5d53113112d4fc93a1a2765156115b18eaa88689315a1265b8b1841aa628c4993f2ac0f25a8a30912acc359c1265b88b10d2ad4f404bf))))
(br 136
(br 131
(k 7 13 0x25a5c855a7a27a6393512729aa985c9464c89d13e31c4a8a504acb917c29e2f92a5585c92d18b4f4bf59c27e9582b295a7ea69351334eca582055948416aa68c714d5845f53549c2c427e4cd8b24e4ecab09d10263a5a358b295927a27a9992315113a938b693d484e9095a6a53ca596323248ca3851d5156454430aa88a25bcb0a660832beb1828d514d454491a662c6a585189b12a6484c8afada565474b50d)
(k 9 16 0x11b08ca7e4f4b725e16543c9fa6221c12d59c9fa629385d42ad3d2a6989692a24854f12f24e16349c5ba7e51c27c46c9f96e2be93a9e2664ba1a23254c8d8908b1a1e14762d2d4f42bea392f2ae46ca88ab9694fd0d0a8a624bc544b546c57ca8a4e2a29f969434435591190934c53504c45cafa9995321e9e92153c31c9891b464a995b4d4ac96112d2a6b29510a89314b501165039a66969470baac69f90f31a54490a7a2621314cc879214f48d898926a7857c5454f4cc545271514fcac8a795128e5a53513f2ae4cc4cd5115f51d2d4356729c09d59d351750a98a332487a5a9882d52d2762ea4d53117159474ab653c4fca384c49199296896a1e9e82952d12a27e4b5310792d4a7a021314fc2e24ca8e156af851d5f2365049a896a5e19254d271511275a53f59c5449393527ea7a1a5f84b84095625a4f4bf09708526a558a32e41065598627e27e9e89395927a4e89a8b70e60e6618ab1632b29e899951595611332c6b785f85f96e1275944eac21360fea68a32e42e4b2a7a02d5634fd4d2ca29a2b22c65aa7e9689f8d357c4b458c9f8d3266a6a4e55b1635818b49d751476054d21e4fc2d429433c4f97220454cab594ba85b8b8a8eb7a5a16149d354c426c4cc2ad5127ab28b502744fcab254b70be8d65aa9a27a29ab297214a5f8b49274d4e90abaa251c151565651515d457c2d5752fa98a7e0cf26c5f8ab0a351c564989530a351c22d5729c51cc31472ae5ba5a15614e2ca57cab26a5a533116a7857d5127e186b48afa8e1512fd610544ab1445fa6a27e51d5915116a55caf9591694fc57d474b5274352b))
(br 150
(br 161
(k 9 15 0x17214a41c2b4a731c4a42e5450ad16c41c3598e2c64193e17229ccf0ad0e216cb1019b55c732ee41a8a5b82645b15a324264c72425f84582e91219e4094710e0e533c458872dc4bc988812942dc71072902294174890e2a284088728e29431c9f0b518e538639472e4172638a53241ac11c7305f0e2194832dc8509585fa0e43c638c908927c97a8a2e2a387b83185c93e838264794bc439475b45b26c0ea9596f27627627c4398e26a20e408b708320e52a5218e988c719e294539291ac6b31c948a71065b8b512b2e5630b913e31d3121414aab84ca8e2145b853a76a98639470a7214678b7434a304e93e1025145152b21c13e8c89895a0b39062cea6a8a9596e10e21e5b85b26c2643c85b93a28a458a32fc14a555290b3a52b18204b5162a284592146c19ea8a1a83811cad1012424f84c89091228a4c4851024d83a8890d67798e618548b516224610e2dd0f10f15a27cef1cc3bc16e4d88717ea2ade07321c27c3994e14520cb74a41063288794729c2d4bf46c0e6b89294342dc16e8d9291ac8690221e28c4f8b72ae4e842853b1624626c4bd4b5d43883a9de14e9984397e14e43c9931c93)
(br 131
(k 9 16 0x1025446308120c909360692741a47909d20c2045b0c728a3b98610e2acd314b24e4ec948c925620ca389490a518618cf1362c66388712b202558e62b44fa4699a364189530c5f8a70b1a364d84293b28c27c6984294613346c9b12a23640b1616a48458d295bc2244848098629c2b4224a522cc705a91231c224bf14e2a4224810772c5455540a531d630834cc29cd30bf18eaa8918aa95b5bc554a893d29a4d52928c1a64c89f14d26655851aaac5831c3b83a97226a949462d412a5197e23641817d3308528c4f8bf11b20cab59c5913d1a61922b64f94730c51ca3069a7e4ccab1331ca20c4295b4d44096d133394ad0b140451431ca2a7eb18aca7a13ea386391b3257904f98610255855a6628ab185594695818e9393328c5644288308528cab0999562fd930a358c2fcd314513e3021929f9562026389aa521561cc8330d670c313b4a48d84f89951446cc907714e27c51962aa8d609221449c30d4524652c9984acb3a662fc27d4b58c254c4aaaa884f8991566880b64c89f54461a8e3250d)
(br 119
(k 7 12 0x1721724fca094d17529aa2b1654c242639792aa2f2555291755153d0c714610610a51ace6189913e20c648998c3544458a594728c6b083083194639268c8aa852a362e44e8aa92a14aa285ba9a1172dca68a294a27cb50a696e2fc28a529860ea5c8a68b928c1d4c71790ea5aaea9884284e8ba8ea98898ae216e2a4418c2a8e1324f827d4521494a822e2aa84f84caaa106ab9475450d)
(br 149
(k 9 17 0xd30d32e4439a629ca69575142e49f14728a55cc309f9175aca695f2ae3981865ba8a27c830d32be27e999562b228ab48b5055a9a5151714e2b28795f0ab49c5642ad5155d6305b9592145585c8ee49ca31592c6594534af841ab2594ab1592ae594a3a662c655c99ade2744287313e33a4086047314eba9a62d2b184e8850e60831cd7530c21c409812ca55861cb1986ab80e63596e102558ba98626d4d51567195186204ac858aea5c42642dea895a2b2ba972535550730b91020ab1ee2dc49ca320c51c5694e1461465b8a51dd671641cc9b54c10a558a68ab20c4a85593a1270950712ad335945fca50810e62acb554c59cc596330e5b4b8a8a2d610aa28558ad5956f0ab0c09a659c619635145945656329a28a8b97f1175aca395f4cc26c10a564ab2be51d330772d445ade24e28eb7946baa620716c420c5a8810cf2e45290a2a25c4678b896e2e255aae1922fc33cb708527c2148b0852ad7f04a96e27c5a85b90a1462e45a8ea2622dccf08b10a558b485b8b5214815d42da28e9394554428ec5a8228e58d71264264398771752d4458a30a89412248530d0d)
(k 9 14 0x1451565c44ec44933484698529a21454848314554446c4a88dae211b594ab28a5d5311311a2162698ab0ab2b4b7192294498ab0ab2b462d6505595a419754f50109988355ca894716b5145157509da8a1a624d4746c515314644045b8ab0ab34420d310d12622664293e26264841a8e106344309328683b8830e610a2363bac63224a4c3013ca326424d75051ace4f54b0c357c6b052a8aaa84fc6b28e21c1ac7724e80828c6198e54c4186193e06120cb7027aea20c4f92624e4fc5d5172e20e6af90f1dd310aa8a299227c809475d420c24c2daea2e23bb3a14a0ab2dd01129554a38238771d48509f0ea51c994342b4a88a8894afe1a6b58d62422b5552ea18e2fea997528a9882ce56a525d4988a3a8a8c854d3126a51d1b12715713127d630d1554b884ca8e3250d29d5b0930ee45c9f8ba8c720220256af228a9e8ba90114746c40aaa0771d48b8ab1175ac14e3a8ad24d3107b15620c3b89b07124c4344349326420c132538b734c21e9384ca8e5184c9190c74f4275012624989090f28a27451986b5810249ad60ee618ab2b42ac5549314710f264a32be13269a5e1925542624998e1522d89395328c28ca394518e2650d052a621328696abaace31616749ca308b92698844a4227654d0f0752d4484254d116a54498a320c92e41d51b13219229451887126204c7252aa83a89fa5252c31d2728e2529d86385721c4fcab0c32a6afa0214624c132a38b61462644998e2ea3165c4992d50d5fcbf)))))
(br 157
(k 9 16 0x12627a1cc31c5586388c956b19263583594634c20a6989aa6228c4844c5192525149312915a748939292621d287a7a252aaab61a61611614c4d304bac634c989565385389f09f956398d610a21e3b88794e17259d2728c1ac1acaaa8a274214ab25261a5613e1a62424c55309a9a62ad290949561cc9309346ca753c27c5180c65c8c70c706518e909262d91b0348c624c0d6498e6264970852b251c64abe2a646d0f1211265194e30d430c713229c6310e2d89490f181484a31470ee698554a316a6185384f495a4e484a318652859d271ee1acab03d94a3245589a0c30a6bf96702991658d5b08cab6698558264619a62ad674ac30c30cab1ac28a9a91925246c90a863484855b29e50c29c5a83dc6b2ac6d0570da7489885e51929e9a93d5d415ca18c755426a74897a7a4c9265f85f8c70bf16331c63063a1e14e4b85285292214a4c8b515a15a4e97e49850cc725626424c63992398274930934a424d4527c12e31c9308daa65f89f1ec2044cc9d0ad4a43b85698e619de28a464948298b49d22569e82992b4a4aa82991b22e4ac7354c4d4a2929236236b395515507712e9a9294fcc30748b08d64f4ab056956b39554cc4d48c9290bf18629d1b50c58420ab0a4e4a44648528d07)
(br 171
(k 9 17 0x2425148684fc4054513e59ca996e948b189651a4e9994516350c438564439561465b8e622c1565c855ac65b9271aca38a7890a4e5682e56325c830ab12e15a4f8a62521164c8c914a1465688799e2fa5613d48482828d67464aa8948514ab5650d086a4624649d5b2564584fc8b28a0e631c33cb91ca90a862ce53c28c2dca2906a1a025382564186b0919064f95633c2b45598e25c48ca70ab16a2865c8a616328694894a7a2b29094683850c95a8a28c434a293d22e4bd633bc2b428a909290a2a52a18b092941c8305590629855856a5616e4494312920c6b13328a12a909de6181869492324221c0a24f96e329531532042ac1d29490d62c41858cab1594cc6b0434ab4fc4352f246ad813e41a522423993321e48c0e64d5294642dc4ca1a0e663a865389e92909f0834846393350c8692f041a668c82fa2e2422429488c841a9e9992e14f4a50f3bc93077a7e0c34fd0728210d3bc83a660c341c59c24d0d464aa90f4d441d1715b0c592677a5e061a7a14a5190d41c296518c356d270a712122d4f09a9272324842e55528c14a39a8a1460e66195322c2050d4ac77)
(k 9 16 0x25214a6189496e16e918f70358e9404998879470aaa66c79532668d89f21ea78878c345c5d4a295126693a6214f28a93898a2e2b694a1a0e92022a2a2a5226646d0d086a6618eba84889f51457cbea36252a8a620a2a3698a1ea193621a244808ac82ad4549c4051b09f50c27c5b9a22e531080a4e9e84fd0127a5a4a2827c794c450cd11430b94c5514a4a70ab28a19e1454d0cf204b882b48145cb705399e3a8a28a70a72749f45c5b8b799257c5385387309b5bc8bafa48cac95627a156a294a29a1064e85aa8a2acc34c41326789f16a1025583996e30c2de5b8458d345c554a29433dc6b14313d27e5b899ace16e7b9061812b43593129d2904b8992e420ca514e17255853c4c4834cc5845a575514ac82ad3127e53ca29ee5b85c8c349d0d4ac21a9485445a545435811a2246b08a29514144a5011335544a54d0ad2529ea0e094a7e5b861a361294c48693e26218e21c53cb746c21c3dc5153f14f1569984fa1e5b8998ad1328b89996731d2926c22e988ee20a15643d3114f21a5449f89f90f50d231312469a874a7a2a616aa18868a8a625a42b491a869f89ea1e266262c095128a3941cd4327a5a486a9e9494e1435044f535074ac65548091b21e94843d452a245c5d4a2a7e16a25445c8117f22c6387716754c48cab46d312fc93))))))))
(br 97
(br 162
(br 131
(br 128
(k 7 12 0xa488b93a32c1dca4a4e2822752b0b4a4e1872450526a2c68b9421275048c96a13a13a99a520a549c5a8bf36424ca51562c49992213aa48524912846584ed5f1062fcd909d8ee3a46396a8d86c89a9621671cc4489f2745281322eace05d5d49517e5aa5a0b51964492d12b3641c4aa95f1aa256748a1a9a25aab9421751964b46d2c521)
(k 9 18 0x2464f41a625d1922e1064f849a46998a0a4a16727a2cea88a120c58a5a2a21262956727a2c482a5214217e3641c4e92943a49908b254308364bd0851b24f85292a2647704c8ee25a4a4d925a34c8d8891029089097e4183b89f3a4b50a15a414a90a7a13b46cac93d2464949115926645cb15542845289d12127a2f44f4a11640e258ad20914f42f56909697e9daee17a244748bf1625c84b4b91d21129093ea38a198b0c392a4b58b5044399908760427c5594d19e2e443aa213a21d2915509d5a4a88912c44d56159c16920421ca1122558d9167142434b911729411296962ac85f89a82ac89172a08a0a4a2d2b0ace1494b4b4aaa26a2c896a861722f50d5d45945ecbeab2162c49490f14a4b084588554448a7a17a284295291622525a9353a42842c48108b2945586b16a1dc4d8870d917a2944a4b520c20c9502f48b28422ca51722545a93e1422d45ec9f13621c2249708b2ac8503b8ab14a2e489162364734852b0b12b22b2af89e95f1744f547091a5a5445595f15f46c69a4212b2ae55529157484af8ab3a4524a19611432ae90890a560d3175591191215843a54928624e4848f254544908909691e25445d4f409d242508d922c4989b2c59f04a9220d247855d552c2448529b208f2252116313355493842a7a584a11571dc1dcb141411e7484f85555f2f2584a113610220ca54841628c9252441b426c774142c250852a4219e4f89b1212d423c919624a8588f109b4853d13c2462b2b188db36a182d44d91b4849eaaa13f28ec583b93650c484830b14f48f0b113624e5a85ea427490e08f4b427ec594310605b4b5990ce28662c4713a58d9b0e91434851b04da0a1364a89389f1dc7487312612a46c749062c58708328e50d5f08db360be9586712b27c08c4186723cab14725612d21c2381dd3324c51c9991ec5826a46d2112a5083394a21c24c9d20cd359cbb))
(br 119
(k 8 14 0x13f184774c4488438b14ac4ac949d217138c45d2b50c4ac9d167494589430ee9095513f4a420c544c3a42142878ab4ac1065289496227495a7a0772952555c49410a90a7a4d44d4a10c0ae295874a4611755c919264cd8f08c8aace8f10f1284588ce133245510a1122c095705289f1d22a83a49f1063390a0916743b88718e1296748512955d3f07713145c51d2b16b0b15d52324a55cb52f44fc0b11dc63a7e918b7a662c650d0f25624a4ac52c7755c5d4296baa664f5175242be8c94322e2fc2fd2525222e9584657552c5445451925687a7614a0e328452c9b0b527c204535311424e8d613a2ce2565a9424f4214bd14d2865c90e2a2171184892824c438ca125427c5584ac8908538c2249b2844ac2253d29428445844983214950e3232172958958ee5aa421562d443c9593a1061dca52fd2d)
(br 113
(k 9 16 0x2aa2c5512f45c82a92a20212a4496a192588404b1156458239429089a8b158c4e82d83b8a6a02a589d9922ac56c831552e29185b84a93e22c438ab14a95a5a2421629489da7a296968a5a4a0c0ace294592aa4a52b092aaa9184f5290b51629291e18e11e4f84fa424d448d2b05b16eb3a86728ab85289d9722c45f1a313165c5092b16ab88bd11b1ca27a4ed7723c5dc5e89da9ab3a8e27611e5589289e97a4ec969ca32e5d45d4ab8b123cb0a0211e2f5471472ae59d2b09d8ba2c4a513d4a52704b8870c6a383f1164a4324b09472324a4919255dc202bb8ee50c9597e14a2c4244564284b721c8285e8b910a908324529162444d8932c5871432542c4330e50e54949e93b26224a8d85288720a2424a85088f2c54318b2cea38588a19ca9592e1ca40449c22d290e52b69289ea5aab84389546c21c9e84a5575ed2b12b09555c52ac62364854720c164524bb99211eab96314a4a4ab0971221432451b13b2864e82e8c922c4eca18aa96746c1fd632d43645ea8e1929697e8b84989513610a5b85289a8b72544ac9093d1749707304c47723c324a125cb10890a12d49e89113229424e4849596a4f45285a96e4a84f8b196a2e41c4a513c19c5c8b51672dc6b20c17c5b84a84f0a54145891e2d63ba460c924e4784f4671775d4564cf13eb382c85891e4b94d08c91e4acb3aae558b19892925ac2f4b19235dc59d7113d262aa824452aee12a6c823c69274c92521312454318f28e4a52b2fd3f)
(br 149
(k 9 19 0xb296e16f09eaaaba92a0d658a2e4fc2d6cba4e266a384f5170ba93d2ae2551712922e2ae8790e1a65b8d60d356c4d97b49c16e9083955906114217a72a4217a2853d55c56c4a4b8aae2b6ac96345c394e916b49c8302baae12a2c5170b521c2ae728fe658508729961424584197a1ac4da8e238508968a11291fc339561b24f84392d43c27e27d63214551635447289d0e65b86710e1511cc9eb0e2e2c6843b1696887833d6b4cc9483f12d55c5f5435940872845584655c42933286c0833c552426c9063022fa43c50843d6b4b5331b250c4b45589721e4a56326c51c5581749722e1d23386b12a1422648713351c832f44fd3b09519730e4384188b956bd84310f2f633843c6713627c3f8b11172ad3318f05521c8b8438ce39996b386598f043a7ec38254870bb02a8ae4f423942418970908e915ca5162ab84d8cb09b12e87810c8755c13a4389714a41ace13a1369682548310e106359572146c96e2ae2c655d590b70872765c843942b38554b72541424a94a0ac9162944e94232cb145c26c2e44384c8a1164254d920c658c3a76a38be175242ad96b1d258c29ab1ace2ce2ec284528b3a5a4644b55555c254ab96745c2ce394951d2998b3a4e0e655c2aaabad659c27a584b8aaeb18e961c831755bc27eb383987488720c12a41916ab96f266cd8ac8a51622aa2ec8716e2ea3a49915761d230950952b2b393d09f0b517d2856709696e4c85db0e9f812a5ead659d2703692a1e2508b5073244b134c2d427e9093d1740fc398a127e588728678b14fc809d24b8ee2c60adaea9693b2868b96f03b93b25cc78874fc2744589f9b2286878772dc1843a5691721962ca8e0a52f4b393b1b29385ed27524bf)
(br 101
(k 8 15 0x23c3baae13d554488485012d416a4193d15672a2e0ee9181dd8711b20216a7293d45d5f08f24627d4718728e45cbf05a8a54fc2ee61cab94a464b0a2e13d45cb10528b54fc8795718321e57cc393d45c24443962cb85a88da2e5f85e91927d430930370c921e2791e21c4649891e16292a2e55c4948724427e488e62625f84f8fe1621228b88b88b92252852aae3b84648090e11c28e10e484e54651708722e4d8919631575545dce51dc2448b89f8ee4048797e5a828672894a362ea99a2e2ae3b84f48cb061dc5fa7e4bb1617a0a149480912294242528910a52244a8991dc564325170559121cc4c491294484968852853d0528772144b89110e25421ca126c29446c912fc4948d8ab89ea8e3f81fd252023b96223619c46cbf0ca4044949691b2e22ae809631dc1dc92912292136929ca13f65ccf2d567)
(k 9 14 0x12d52c4b5870774fc2923ba4e2ac46c61d3f1ca2ca93ace2be2929286ca422ce2aa8ba5a23627a9091908313e55472a5a9f82623a53f3245ad0149c3f11b1171ca928808b3a36236325174b43647284f4e54b446c8b85b405272c6bb820d7713245d4712d09316e808a496545c24d3f10120c3949f93e11724d63149555290912aa5c40ee8da020fea389128e4c8930912ac6486490112249c9d1ac3248d93f122c58a48649b224c18c6726c4848d8909292925953f24e29651c34cb193a13a8da5a418aa85d5172d44589f93a49c2742f42788b5dc4984e93b1654715528e2368b93b24628e92927244276488932420da2752d125364c914909d3642d4524d90d9595270bb8ee9693b0ab13a13a5b91680ab616152ca38a3a368797e0bd14a8b95710e484484e9012a52494968174a113e295211330b916a9096725a3589692a4485c9324cace2542dd2d16755c4996a17a59c9f0951264ea320e545c48c8ba7e43c43d670225214a4b392555c61c2dd674b53d10f058a4aab88293b2461129095710eb095f4ec99894a9616221d2d0b2abe9f85093f2ceab88b8aba5a87863a469e839424d0110a5a8c909d1ca324b90932c448cb58932f42be21d6722e87a3247821c2393d08965cc730e2924b8176cd8be31c478508d961c46c4992165d3f0968835c4176365710638875c52d57c4b59b09758d670729265c4808808aa9012dac089116516c9e94224a4cc5653f0b55d54945c2be59d2d33a45c2c452b025250f26c32425221d630b555425c914fc2e26496359c126b18b29224ec364c945c61c5951712d59d0f2fd43))))))
(br 152
(br 120
(k 8 14 0x354284ad0911424989709695a4d88516e29a4342ac0ea9e95a2745aaea28e49c87aca10a24e5a93d56425a9e8b50feaa8a58959429a8d60bb12e508aa85b9424281ac852aa5685e8ad3541d53512b25a12b27c9b16d50c9a94a1362f426caaada2b45552b2d52107727a26ca1822d431de56c8c91e1dc25aa19366389757c50c5b84644da5a638970eeb383b99613a4f49a85e9de32d0f07549c5ac49c96abe24ec396f1de25a49d6721e0a132d474aca30a50970971dc5292d093354810a30a324c1d48b2b41d45297a0b53543a8d20ad2049d0ba8ea6c824c6c93a354aa8bd08b06524c4e95a1262f49694a38845d550ab15a2746c8b54fc4fd350aaac68788d93552c2f52707525649d3d244bf)
(br 108
(k 8 16 0xa192725257ca50a1a965a88daea3c8a5847a5a5184b9272542d4b10972360ea638ab48450c4fc7709551ccb26c50c50d591434842944daea0792944a84294665ac210d4b49384eab213ab089694d1e428e96886a4e5192909f8b3a4e4a84fc955d4ab09d0b526c3b9624852b0b793a46c6586392b2841dc8311e0834aca58ca8f8939612ea45ca38ba92d4fc55452d2d59c25aa58a5a4e3589691728e0e29f847a4e5884f8a109b13e25c494428931e4534a12d40f2ba962909c608f1d4254ab04a8e21568889faea4944593a1165b81e44894625c9297a2aa1229286512d2aa4a8949754d4b102ba3611b444790971a417475031a221d42c93a13625d252d4bf)
(br 144
(k 9 16 0x2aa5283a81d48b10625d1f2e4498bd039a3e0755d4bd126588458cf1366346994212a6586a8ab1722365884d8a31d44ac4d947294254b74b40752944089e2aa4fc9684f93604b13d3d116508ad02dd2d284718ab4ac08315643c4f25639895a7625627a50af65c85c91b2aa748aa81fca52465c97a42832c56c8f916aa83a93b4d46a85e93f28682874a4a2aa1552e4bd08532c4153b5d422eaa93516e8d8959a614622c2b45aca116226c7709527c2f4508ae27e51c9ea2e0e35c4b74b46d0752d6719551620e32852b2da1a52d1d21c629a958969275b4810968958ea40896962ba828e30a5a25a9583a9425c84b83b8a11022e56716e31c2f49da2e3a51b1551da4b42b29697225658a7e0ee20c479a65a8c689d8ea0bd15f1dd6f14713e2b8ad96145c2c49724e4784d823ccb58432cbd5f417e22e4d94d59c45d4315f12d19e8bab623212e5f8ad47c45cb746c2845687705a8a193e9693615a8f98e12b2c41d50110625a4949f0b72146486393d27633c9395a24e4ac4f85089f51cbd38c79)
(br 150
(k 9 17 0x5c8a128c1ac5f9021422dc3bc519024a8999252c42542548f11620c490b2ace2942fcd50a512aac85296212a9ea1e08152c194388569025198e055a564a84a9963bc236b3a1e15a1754ad2705ca4e9e82ba8e0eeb38b728c3544f851a4646c71851a1aa58b282ea4654323c4349b23e1729e94638cc7214093274bf0472b42b5275ac2d6a384e8a149d2b1362045b9462d6284950a392a28c31a3aaaa3029296217231a428651756c44aa7a142256588ad09b52c11c3b8b728c62d3d4cc06750d6729217e66495ab24f50f0aa93611e26c26c8128c6653d1c6638da1652749584e95a2fcc685b82b91e5182f49195a13a8f8a59421dc52847a7a15a324af8af89f50c9b09b3bcc7057cc70c747d4b1622fc8793346c04fa96554ad17a13b52ca394a17a9198e18e929c63c84e8b1136162478831722144a869058b325087196d0963c829a8f96d2b431d470bfa7e47cbf093906718284833bc3bc7193e07931d430ef2362fc8faaa4054b0690ad0b59c6ac847936296498f20f24a852ce30954ac3b90224e5c83b8b728c2dc8b8812fc45c38c770bf28656c8f0e349cb164409f1d44e8b108f32c4ec2c51724c810ad0c21948506110611e20c4f9022fcb90418c24a8408951a418c9d87522e28e2b42fd1b1c62c4255011944043a98e10623c5f89513c51c4f8832f42752b1e5750790d63bc418cb0811dc1e52b0d515a254a11710831422b4791567183a8a307522e09620c5d89e194958f22545593611e20445c93106102348772fc17e4788507720cb908ca362365f8a39c62acb159cb5)
(k 8 16 0x2fc778ce95a6634c11e9393a4ec8fa9a15f49c8c8f212a9f89194914d1de8893b23ea59651270cb57ca193b15f50417e38d2715a51d4b4944648f94717d1c647c5fa4e9a87792b27e27e22e26ce32c44cd4b202aa82749508c89b2556309555426c7501e49d52c3a85d1265688b87513f24e45c45c3aaaa4883a95a5f89a9553a42450103b8aaa7e59c26d2714945c9120258a361562542b4a3077146658659292fc4ec9492611f2dc3b92715538c17619d6724e2fc5553f16e8d8f21c621e1d4bf2560ee24c9b2c423e3a83590a3a4b909385a8d543c4ac91a6a0ca82a3e2924298126610f2865184286124e4a887a3e2fc1950559451c99a764e8a392b0e312b14b19cafa8e9f84653f11919d670d50cb1c63b8bba3e8d819d67236878bf84190f47c2ce958e317e4142b45a9aa5e871a929381dd1f27e16a95857d674cc4ac8ca8e0c647c9589f43c9724551)))))
(br 147
(br 113
(k 8 20 0x14d0e525abf95704ca7a8389114a27ab095b1352528084048705b4f44f4bf10a2244c8911291fcab04890e5f8b713d156a58d60a58d65b8ee27a4d8a49072964fc65cbda561354ac59055c595ed3d20c1e44f44e9060d92748703ca5a4483f94a2440f29693d2523649b11d670670ab1362955917e4b525094a020b55041b254452a569a9290951129688089112aa492159c26d256744b43489e92d0a5494c911124425aab8558a525a52c91a7a59ce50a52eea38888b38b506931d2d090a7a4b4771b28091e2d24f44d4d91591674f42549e99251c23c22ca52528086c8b54ad2d0aca56405212845e44aca3ab22fc4847292527a594baa962ca12558c90b22b485889d09d22c20c5b8770ad21ca113f2ac644a50a50ad22d2912919251cac99123d2d47c2d4292b38969514fc3241dd01122a597e534202a594929a2b29585a95114a9a92a2ee2fcac823c9692a0ce5f90614a4589b51d0d)
(br 131
(k 8 13 0x534a488da822fa9a8a0a022b210a2928692213aab93b06a8ee0ee8696a0915a4bea222ae1aac38869691465f8b51568faa22c24f48f8c922255c4fcb58b5a7a17aaf855a82958aba0290857d2541433892ab2a089fa1a0ce565490b0a0a2c52915954424aaca424044149290d2fcd909589eab25089589590e2456711e26a8689a89aab24845296308f28c9f1292b4f10b518e043a363c4470419922043595626a2045448090e94ace18e528bb8528c915b48c5ab1a1924f8b49512764fcb59572ec524295294048f0558f15641625645527abc8a695918eb38564bca7a3484a4649465c8ac94a5085f85f90e0994a48308b10e4e8a516746c8314a354458ee31c518649012b647895858a7e22c28cc72ad1f11117e5b4ad949146146565514352d)
(k 9 15 0x27e1e29e8a3925252a49110868ad20251dbb0a4a02d485fca12ce9ea5a25a242748908d925a23c3ba022764b4789494f415a928968e93244b42256331a9e8ac93527e5450d0b51292369692111b3650113d43d670f113f4b44f44f52d1b25245aace1b29281e29e8a316a968a39b225a4f4b0834a528091e105544e906325216a2746b06b4fc3b86489128e298888f114954448833a8e41a1abf97e1166aa422e45589d1b23223552d01dd352c49093d3c427eac94d0bf8d95655106b29a518ba94d27e3ba1a27e4845284a83b96b06b2aca121e09f90e50906acb3a09511c438670ad13d5f49f88895765c65d331ac12d534a0ac64f49087f10e4dace21a51ca093b02956359c9f956524bf1170e55645f890ac2142869d2958878791751465a8d908f39423d21096a021494047704ca5a23d5124227ea095a08f52d970a891e5a4ac89f8c714d3d0c70e515a28e394c70ad4054b0b198e87815aa5a5a405290ad0ad4a4ab21a358a8816a5597235a562521122ce5453d4b43b8448ad46c1dc4a4894044b52b16556425a4aa1a418275352925044fd052524f45044793a4fcb592914ab490f09d25251a5a1aa13a2451b1e42c4518ab2526c8929751aa90859d2d27e4acb52fd1f)))
(br 172
(br 120
(k 8 13 0x14116a3952b4fc9d883a660a13553d043a7eaa8ca92b1572a2b39550a11ac41a5632c2ce95a7a2fd0f4d44ac9aa1a06927421c8517513a9a85f9aa2eaa69514acb293b1434d450d332d42d4588710d22224e89589ea66429728c895a2e11e2fc5189e88707528ca10ba8ea256aa84ad351b4b109b394284519aa0a32565093d0e24282847512b21426d551ca246589721074345f85fa562844acb12952d14d2aa32c2ae528b90972c453425d5525a50850961286a3a5626a175204b525a2e43885c90a8c82ed2d2864ac0ea528999624b465aaa1625553541d21)
(br 144
(k 9 16 0x4949682a9121c67686aa0250823e2e946254c9175155584928731074b46a94a05191218e928ab3246345543a94d4fc2248b1da08923c20e9298e3542dce34b4a1041d5b55426c51d0725692892a861128f94a2320ea9295506b15624a534a312529429a8faaa448224a195128c4189f94220e558e648cb92141d4154e326a294b10c70a105094663850ac23a828c8f254284e303c89538cb10a312a404ab0aa92b2842dc5d9472569288f92a142718509564280e647a0e11e65883a8626a80844a3e2aa95888956529b22aa4944b41a63a901284448bf23c324959012ac4d4b10b11029289f2c2284752fa1a62289690a25a2be9591f55427d352e410226cb93546d12b0da2c44284942e52b0ab16271a5a2ce9d9121c62c48092a276a18a50a50a52accb3943bc59c3ba3e2964d96d14756c2e447cc75541729297e17e3944da8626a8085c92508131d1917d0a3b325ca560ee2e42e52b0812fc23c7912b0d250c9b09b2565089aa026a89289da8e4640eaa19475544d4495571254b4a68a6aaa728aa8399068f90108312e12eb38ab16e51d2b38cb5)
(br 150
(k 9 17 0x1110b5554494a123e2ce51d5115123e958b2ace51cad883a669284fd1f4d41a4a512b214728b517f0a14f451d1f13d23c41c52c87a3e4f4891250b3a7e83936638c089e91f13341cc7162aa859d2b0959028f838a0e4444cc8396d14d56c7795514b4944ad1f284444aa8a1087912b391f4f4d566431c04955d1f2746045b8a513e23eab90a1422dc588f213e11f1249d18e162728ad89f19642ad21621624e8b709d2ac4ac6454d284116588c88f2494a536445c5253f12555c0ee322ab9068f8e509f2ce4fc5b9574aca396a2ae1d42d4ab91716956c8313f27c56d2315722e59d2b1cce30508f211e1c69d91728ebf9121de4d8cb1421c6ad967494554684b89416a51f043a3e5f8a497f2ae21c6754716e1c62e55515747cb3a5626648c27e4d97610e0bf4fd1f282524b39554aca389595728228257c2252b65447d830b145cc941d6f09590213a256408a6947544470a5172888204a3a4a4ac388955042ac4d8b913a5881369e94d56c9282ad172467181e438c9520c59ca315627c5b85190e9582ad3f0ab4ac31c3b8874f4a3a0e5082845888c8e32d53f2661420ab2545096a20e51a560852ac2fc830bf3241564a8389064f895a1e4e85f8c709d43c588e351c24a5083688526c28c4396a16a4f84288313e4e97235855d3f117176558ab90613d2ad330bb34c5f8bb90748c48c31d7751c29277a1e47810e508274872ac142b1a2e0d52857111751c8316222e55c21c20c5face146545574ac45d471d40c75c4a09471d4214639561128b99210e2ae2d9711062ae4acb19565d8a3a1e8fb162b657c2e450a5624657d4715f28e5284488cab623e518519de38d4b0b709f1471d4418d638c9596a06d284408892a21240e2509b21aa428449352d49505c84a96a2824e9025c42d55109d444224d92fd0d)
(k 8 20 0x46410a9584993abd88892355c544544aa895a1a889171950975d491981464b504e8ab24655447a2232c719172862468c9ca23216abaa6a2ce0972448320e20a2ad57091095aee21c5f88892eb19170832dd1930e51ca0888aaa5aaea1221acc747c25686848a224f42564ea320ab444e50bfa3e9aad214d2aa8894915550447ca894141447cba85fa1a9a9b231a1dc5254305ba5645c3bb626644784e86b1722caa18890b91dc5249b14308e1dc4796aba8959115a431a959992d2b389a94327a12b5949ea32a882ac8b8d613a2ac8311e069156929366c8b385351712b59cab08f0e52ad6132c12e2c44a92b2226c883246222698ab1191b23c8c58b908f5bc4e8d52450709296a77a660a49b221a2a2306888b1a325aaea5a51f1194cc728a893514336472a4628692a96095a6a1aa8c93d11f14d444b29050834d49d5441112ce4ea5620c5c88f08f32ce505849d4d4a48c73650f))))
(br 177
(br 120
(k 8 17 0x2e45b45ca562b45289595123214a9490f12d4cc3943b52b2224ad1121e45ca0aaa2aa8d84088c9269490e11938c7792b4d4544a3a1a11112b4d49d91715712b4d4aa90f4a431d2d21c1351dd2b34c6b59c28c3bc51a92554ad851851a5a838afa1ac184b50d26a4a426a7783bd2d2764d56708350d1910d2322324392938d4b15129a151445672ea256a488b9674a44b44b55f12d34c28d751554444b92341c61caa823a5a52cbaa861495d5191191574ad352c405aace9aa3228e8682d452aaa94832a3a955364568aa9722942b441cafa5651a5a5f86a9332ca1ca10a28c638e518b5946b0d5284a1a5a25a244444b95542c44e92b2aa0ee508509729a82a93516d5ac5b85e86b06b284694a420e508cb48d3d)
(br 150
(br 92
(k 7 11 0x185411b42d4e509934c5d88514110f4449d141444308835049d156358c89420d6a8a7aa096a8389b0775444f440a3e95acea0ace47d511415d416e35a7a42895a2220e59c9593d284a316709f3bc87434ef081464b52864f471851ce316a36808513c8111928ca0b021928898ea58368449460ab2468f88b9574ac8390f22c23e4593a58850422cb11910752c44e90d5a4878da5441dca30a08ee26c274872d4bf)
(br 82
(k 7 12 0x1671461c6a5850d010995053d1432fc2a2aa8a1a025049497928e4d89f0a31cc3b88326a27a112ca883b1294ace2386c86a8e34f458858a5227aa594208317c5f84c92b2dc3b8bd15651c4fca5a2e8f831c5f87728c4a81a4bf2d50d)
(br 182
(k 9 18 0x1572ac50cb514b136274c185a9423c88b887a7a4a8958638d52529e95720e5185a92b2864f4aa8e52c416a2c5070ee52c8b9472fc1328089d0892d4404791022362ac4a9112c42d463b02286a0aea26a604a89111115c41429a90220226a112c7b0210e889714ec21a9f8c7176a092959c55a965084c92a28251c8916728e808b3947544354a88f25a9690b396a4f55706a96a8785a88095a0f25084383a8f244832a7a638719621c6282092948ea0ea8684a9561941625fa6a13d2245093531c2c4808791425a8889aa3685a84d98e15a718b3956444e50991891323a8a08ba4d4174c49912d42654b1011675057510d44410e518b10952d455cab222329b2208a584997e306c484a4b118714b40589554654aaace2522b47127a15a2c4559ca142888aa8648ab90f4441949365428c5a88a204568aa8ba4a821e41ace2c421cbf29651caba6a112322408791421129e9aa2f24045ac3ca221b2c8840a9228659d41063a024442244e90215658b02ba8aa2862e263c505471924d488ace0e307931d1f063ad6358830c726c444ef09f50c38cd952c38c2845698e4a46aa7a0991b2275411412b4389012fc69)
(k 9 15 0x890c62ac0952d48952c07754495324254a10888a12a2a58f214d44425541202ba8434772ce1de41cc71074ac4acb728c1de50c31ce352c2244985b85a9da3c850a224d5671110e2ba8444b513a306509b24382b45090a0d52844a8f210e4ea7a21e13a6c83096a10d23e809120e24fd412fc13a41d6f13d0d341d290bf46c224398b538cb104fad21c6a09491da4d41c48697507196e8085590d4444aca1254444508d952c18e3591f1111e41e4a121e5e53d10113f504bf09e8b52847288e2d44085a9424d4889411350f294ace23e5f8364e306ca96638b89011e431c439561714fc3ca7a26a16e9e94b4a42825a97e3585a8bf1b25a50d6a4691431de18e4fca39c60ca8f8c6841d912d49996229257c5884ea5651829aa5a3e2ee45c83ab6146c5b062922324ad3528e21ea8850c928b15257108915aa0ace162224368588ab1aa434b509b0cb28c419021c63c85688931d750c68da0c2204b504e96a588a4a1e5f8448a1041871875284b50a12b420263912a58c90c70b521c990a120e3549490d0cb1872524dace0ca8f8b3a56518868448da15a3c97e0ab22c3989aa522d27185596a588820d320c6398715643c59c31ca18d62848691f52c21a368790812d4275012fc2d42b638cc723ea58a097e4cd751a581))))
(k 9 16 0xe959525117434aa8889195044354d1431de9a8a38869da1222c48888fa1a3229d895a66a68a4aca10d5255504ea222325b4919da5554111f3025f438d41119434a19234d53f0a1947504918658a0a0e9994d11f4d51b048a0e1d2a3820c4e84e92e34d0715f2467788689d16e2822749497159d2b4cc1914ec9109117eb4a3e0ee2864ac8394d2aa9991f129256b393517e5a88f95f52c4d42fc4b9aa46c2ce2152b1de26a4149ea3e50c9d1550bf23e9a9112325aa1ea888895520a83a661054cd4126a27eab883a4620e14259d3f1062c5290ab917254af8949624fd2b14911f4d50f087ace4a49191f54423e9f9412a24a4bf086a524d49192512938d4b0b38b3a2e5f8a110d22420c51c63a3e17eb0a861dc2cea38870ee6589293624a47c9a9470c74ece308288e2824192312916a5fa0e8d9b22022828b88ba86256af9472ce32c38c9e87193546425430294a9609124ce32461814a48347c38c4d5191dc2929493627a47ca19962224a49e8972de95a7e0831292251f08fa9625c47c9a91645c21d6710671852d1f1dc50445d2924a4d83b94732d1b04a4524c71ac4a58b04395a298459068f8b3835a7a25c2e4834ac444b393612925ccb43ce5)))
(br 92
(k 8 12 0x1192f628cab8838e917e1d2889195d45448897e9f96a26a4a56914d15117e50d3527a87843d1f27a236a192b39427e95895aae52ca88838838770772fd1946cf126627a0974f4a197e16a50d250ee13d52ca895b1475351f052a7a13eba9430ab91627d353bc1024f8ad0972ac448a3942718b09671252ce51ca6ad295a4228e59c9095a3248784094615a5a97e1463b821ca10b514214ca30519564784797e0b166d4341c0a628ead91e26a2d44f8d6284aa84390f50cef0c7147274429c614321e3585bd692842864397e1dc5a5554ad2d)
(br 82
(k 8 15 0x1261162acef13e12d3bc8f15128e83817d2d4a49293d23ca890f1de13d23c3b5614844844b8a392d59c8b91b2fd4305a97e3b851d512865bc4fd652ce236544a193f5551f04b5170ab41ca389717c3bc6704712a4f828d2121e4fc968ab2fc59cab93f2de3ba560bf30e54469a42242ab8e507717e23d3f08f17e3bc324d50f12be2d45f8ee11e1dc7798e1de15aa1ade96ab6080abe908a093524a3956f25227a49483a662c24a50f0bf15625247a5a16123c5f89720e12e3b8244bf24d1b32c52c478a59051575049492527a4b85a97e27e2d88d94126a2ce4fd2913f47c9312d2ace3)
(br 72
(k 7 15 0x105464a69652aa4d4465171554453f0aa9e29592505f9555fc478438a89168f84790710e51d3f15625c498772fc532ce1b23c4728554bf5a4a8a862aa1dc2d5671d22b45882b44b8a61dcbf11e2fe41cb39512accb03188cacea588291124a4b850926222494bf38d1b0545355bc9e88f92b3544d4f12321352fd1b43c3c44648393d32d33)
(br 182
(k 9 19 0x4b4ba97b25a588ad12d284672ae52c19d0f083a5a9f84489515a7289a8569ca364cf1d223628e968ad5441b43b8710b1224f10ed26a24c56889095325210d509527c354a313224233c5195a15aa88719ca3c85c480a5a53452d490f1464a084aa421427683590f1de0f21d4bf0ee34c932d4694ba90509fad2728465751ca5a827482a7e36494aa255c09d46480a3e4449a8bf1dea58275512d22fc6c8b543c284b394b27a0b543cbf1292b4464893c429a15a9a96a2042d4f10ad07916a95aea27a26a4a8da26a8284a9ca908aa887a322ce958a128617e312b397551c132658951429a8224c71c6274284d53241cc1cd5509523c65a229685a2a2364729351111022f2296b394738c41cc71421c6aa9432de9689a8b3a3243cf10e51351da5685690f47c47ca18a138c3bc9f063a863a4509921c6585014842429f89face13e2552d0d52844b5352aa9589a850caaa6a9693f2a20cb4d47490294851c5f8a623e23d430498952d4558ad41c41c5face0a11261ca4b96a6584489513a2b42b493095284e346c5509d0a123c8f90716713e9584e9351d24442746c8c91ca4a9561ca3a4991011925f8a389f2f40f29e8638ee23638c50cc7394ad0f12423940d6308e54d460529023ace52c908bf4b44844d4f1089204772d469)
(k 9 16 0xad0d925a484b092a15a388b50b112e3c84485690a1e42b4a30ad2542243c96a16a9a86c93a1c64d48d9291e25892629a30e48535121364a1175121494aa8e51712f2554a8a5a6488784aa0e1aa5bd1f1072845544aa56162254559c613a2f6388792fd110930c728c47c970e312b2ac951432ce2249d0b516248447caba1e4048f13d2b4ed0254c927a2fd2d0a14d427a156b0992192508bd48413a649b22822429a96a0a14d4f103113f176398484951424f8b517e8889089d0a4a565a8ad3b43a45a85a84ca6a5592b13e35872a3e16a2fc9d0b53a53f0b51e41e47889696a414a113d2ea2744fc3ca5a1027288f87724cad046d67142d18b3a56242748b4a3e5d89a872aca9489686395a4a48786488795a42896ad218431c9d09d142788559b247b52349671d5211aa4144b4b51e25085a92e12d284c90394872d41ac931564c85a8972fc23c44844a9628e324bf2740ea414a11e2364728c906b2745a93e19e18e2ce679434b44284087193e24ce52b4242584aaa9a2aa4acbaa22464948a18ad94d5e460ca5aaa11b555751412aaaf8bc91914250c80ace9685889690225a88895a421da8d8a5961236a38569ca92864a0a19617e5a8908b10771e42c4872b4584a14d4550ab09293e3a441ca31560ba4c912222324770969124a4719620972c424c3a8499c65a8ab2fc28c484ed0449462e83ca6a26428c9312d324ad12b24a10e9089291625a23692a8e242498c920a4a42ae368791b22d4958d34d4a110581))))))))))
(br 92
(br 162
(br 94
(k 9 16 0x298a72142dc1b42dc854ac8312b24458c3293e14a4cce50830a12629588f12b27c152749ca91859c6b0853bc3bc9114f23c1fca717e648a38a39231925388308f09111a2c4532fc51c678f70e910f20c54d4713e10651c9eac63243a4419ca538a39550a94c47497ead84c5750bf1ac43ce90539424347485f8e920d5313133e51d234ac17e868a112b1daa98b194a0bf54d4708f1ca434394e91474ad2341c13b41ca793e224c91da2a44683294a0835ac850c926243c4f88748ca706b31c20c728c921e4783987494f20c3dc530731ac4396e0b18b720c20d4f12c43891a1e132488489924ecbf50c8b042a8655450842850c8939422c5594b27c27c910a120c4f0468891325b851d4b27c6b0a11ca2aa2141aca9122a38cf09f31c554ed156142484a891b25a20cb70f1286284a521c152458a70a9234488990a9294bf0a707b2442444c8728e24943293e13e399627184b8530ee20c1061622589f8c7a8e3592e2952b1651614f4214f725e48425d312dc099464929550e52849882ce448d69596e718a391e1063c44884184946b1141ac65122548a52fcd3)
(br 150
(k 8 16 0x2942dc9d09d26c154ab09089d2ca5b8a52143dc928851625d85d82042ecf70e34bc855444288716e458b508320e50c959760bb2d4a912b2ad210214a710e718429162aca10959ee1529ea626a87289d27c0d622c7b89d10e2d4830a693616ea1a1e0814ac9a89aa865d8264408ca0da2a85893a10621cb513509d564e327c09b1ac5088f09b50c8526a6499e10a13e3244f04f876a864d8878ef2dc50c52c9b27a484c91ac50c7790e0e5224294c906b214439c6042a869087890e5d98e10e10e2144e8a914214258a0e1ee0d6438a12422c416445c7329ab396e02f8872ed072ac21c5588338c1a42884e932354528789421ee988c095920435452852a4a9084596253829ce508359c205550a751c8791e6982644089b09943c55883192368589e22a450c4790d2564c4a518e089102308558da06d484d50528e2588529525d84785293614a438992d44c41dca519226223cb1274bf)
(br 157
(k 8 14 0x50c779166484ac8b33c484c710f14333c234c925641ca188522c7312112b50c630e51eca706490f05bd2b2aaa98c64597e2aa878ab1de41c958e6252a18a197e20e3d829cab18e2565f87718d63020e5fac613e7784ac5387758d6718c3bc958e60b621c1cc9094e0b62f8ef090a363dc8f15130e878484788d25fa865d8d19072ce99822d5b08b8ee5952b0929190ee4ac87ab6538a391e69858c9f2f214a31c4f9ca181292b38a532441ca109f1ca14ab1a8630e13f1ac3987709727c1cca759d2b125554e3)
(k 9 21 0x24e10d4ad5312b2321d29a92f58c52c1323592e21ce30e916221d230be96328e9e85584099e51ce909ea5258ca392b21c4f47499204d92e2ac5641dd1734d2b10719e50cbb06996e2949196320c58c959aa08f34d470bb14f2acc93dc4aca39630cf43c1aab19561553dd2318e091a560e677956274c90f710d11e5584ac7321c4e8408873a4bb12b19e2442423599221ce355c8506782be989d2494c91324e8811e23026492222c26c8f13a06b324324f72b2204970ab2344ac8712b29c20445cc910e5d89798e165122184c9074a864095933c102a89321222044bc4f27a21cd52140f70b24c44c48f0c92445d95631c564a72522de564cf13135443c992144f8b62c43543544e88d2ec0d33a4b10c62042c48711a2324c92222e878748994ac4944cca79764d41ac5f4e94ac3a50f33c4c4928b527c1252fc5893a354c91dc544638919622ac274c928672a920ab19222e1026788d9567ba62564a593513d4a42641ac5d955494156b0a6a0c92146aa6219e94835a7aa48e9092922594948f121c494468992c49084a5211c61ac54c998e333c43467b0612521c33d2159c214c90a38c948429d0f12959c4a53f354494438bca42ac8678429927b894894a42494e90c913a5889486b0f710e2ac8b94d17c5385d9291292ca9594713a17658a0e1214ac135075842dc588ee25209a548d505b9d24e8b153c2c4949c669b020298b192b33d4322c3d84f8ab0ab58c7310f28e1ee64845a563944e89e9251e2b19061d24849488716291814c8ba8627e58c7312120c41c94a4619e7b9761472aa9f895a5258c4e855899394e355ca1))))
(br 147
(br 150
(k 9 18 0x568e528e43c958ada1a16210e5f843a5612b0c92568697e21aa988f20e4584c9691522145a88f2ac2625f8558b4a562563245d97eb183b5672d2839363184e84392516359421d691ca4d416eb19692fc6d0870ab58d5705297e8785d87b9565a85256710e16a9885f9314ac17e558bb47c2d4f754c8309890f22c5da4611221ca482d50f15aad8b38bb4944a432487ab64d827d5b43419227a5e94e418ad91e1561d420c448f61674c4630bd5244c82d85d8ee2f50d058d67504688569e20ca98a7a5f8408a50ea20442a62329351325a44d4cc8d629a20c76a62224408768d63288706b2641ad6962c51d0d16913250a56132106534b70574a42dcbd15b1d422c4188f3b431ccb8a51764a47b15b30e3b4a588321c2fc6484595a4ac21cbb2ad1f05d8c72042049f0814ac2a24099209f30a4e89b2a213e5a86490a16a156429022a8438bd14132456ca4a464d4ad41ca30a32b651c7290f05090d5a48783596a16b1dc69c6b15617c53946958988b3a7a478928bb0bb0b51a57f2b608356d4721e28256c98a565f888858c87162b48544bb2d41569594616a72a0e6983248b13a1064285fa8e146c88a39571464d4ad0ab14e72826ca90ad22c4e85f906214344568c894a4a4a30c462c2ac5286793a8f847c870d6b382951f0d11ac2b52928c4fc438a5252508294a318e98aca075192519250bf31c52c344a30a354428cb117e8f91218e918978bf2d4e3)
(k 9 19 0x9283488523e27647ca95043450d03dd6521433d1f4c417e0ee6992228d110294e94ec17a4ec6314a2ec47a4a0da24aa0a3e0da494a113d21e47d2921ab48c894121e8f8e909d1553514d4c48684f84089d10d55c2751f4d4988ee2f417e2d5350ab154b685aa9a1460ea1325a97e86a2211f10e294770e955c9d88f93a2f46114d05da1a444be9852ca5a90a23e9e8a6869a6a26a0a34d51f276445590ca214156ac8cf2d41468f8772465d4b291116a2f48697e10a10a98898a6a4ec5e886a221468f88fa7a6a922a8842828d1f3545448f96a1aa5e93b0b54442a4918c914a45c294abb0a15751c9d8baa3e48cd54f423e5a82fd3d5d56d0d506d41c1b4bf29e17e564baa3e27c5d44f95223e5a9314d451c5a45f97f1534ac71a7617a11e69b1e2562eca108516a16a27d791628885d48b55c5d4b4a3e92a4216e48c144751da4444f4484b5262a681d5116142625f94a29a2ce3dc2b4bf05eaea2ea6c4854f53159429ab18a8a8e5644452b05294217a42a6216a2fd494341d428c9f0872fc47c8305f8ea142444831494c420d1f13eb18ac8cf11f2fc2fd0d1a614a27d310d32852b09d1161468fa1e9a9e220e24a4d49494e19211e9295617a47c9296e2924d8459210d626cc712513b4843a54124647cbb09aa922762d5251212f421d6534ce5))
(br 157
(br 113
(k 8 14 0x28c9727c648d315a51c46490a7e27ea88648959a626a9f89d152b481924b8d306d2844a4a3484e51315544c43683591f2524853f146a589f84386784ba963598e12e3d84b8871625387289134c0f65386b0c925cbf46c262ac8a893151c5285195144429643a6a17e4b895aae2624d53f0bf46c4aca387293e2b44d53f484f109d01aca920ea58a593a1cc9f0732141ac59caa90e29c2d8648e61ecc708110a51c439a610e274bf04bc7b28e4289d0731421ca2390e15a51c64a0e0bd11c9f05b0d62564a5672aa449462b641c2144485690e1ad6708528429d312ad2d)
(br 105
(k 7 10 0x4fc87829c87a6aa78f714f51c12151d4f23c23224451d0f29c4fc48848aaa0875dc9894743cbf13f28e1dc409caad84b84b9421ee59ca30e527e2b24f5511ee24a90898ace3dd5327e51caaa5a538224a30908b24b86a878aaa45853c5921cbf0870772ec518ab3a52b)
(br 93
(k 8 14 0x554bf12d1deb388d9d2d18a788f12129e9897e538ef2ae2427baa612525a2c8e941c41ca790f1cc8f82a278a0e30eb390f07747ca30ab9ee1ee4b4ab27e1e22aa59d2d1eeb1829cab48428c28ca743c28c45921087116545532fd2b0f107310713e518589160ed11c87058abe47a5a1ee46c192afa5a9087b91b1210b118c438c716a968a32fc2d29a85895f4b446c57d2d4850f0908c618e459ca12d41c7885faa61e287887a920ae90aa2a1857cef12f0e941c4f483aee15cab8838ee2ae41cef28e2983d87759d33)
(k 9 19 0x12b2662c614a5689e92d32485099ac627cf10c93940a69587695a266358e52d44cca908daa24ac54458cf12563dd53047cb54fc0d6a8a362b2788e629e29ebf9674cc41ce52441dc48431cb3a5a544878f7111232484464bf21e538395332a22529691941c41c4847718e3951f68c04b94e3dace1926386306489615c8f14704eabe53afe2ac24447c99102132b38909922427b8ab2fc4f8d624225a4f52d24a2a5551ca3dc90840a525389090f1563589f09d21e3dc4f8ab23c2c6948f11ee8387883a88111210f2647b4b423d211ee25a2ee61d0f1dcbf56c0f123d9f08761cb787b8649474b4788e518c394aaaa62cab48b3ac609729c47aae1474855112143c08951d2d121394438729e258cab844a1e63823c878b64fa8616a15418c438af9671dc449470d641d2d10f2744b84b4c93941ac294bd3c41ac27c648d51dc18ca725290854c3247761c558973dc3c44e8890994b449496a4221e4897e9594609f1ac46ca720e12b0873bc83a5a27a2c4f11cc18ce91312aa3c4a88a92fc23628e08e64a42af8398531691e255c470bec384944f85397a3552125c29c9112b1223c49a92d33c0e63a427aafa425388f0728a64fa1e2423947891b1752364b44f8d643c4855931c5a44949a8a918c2be909071329689693a3c4484c712228e8797ea18748bf11e029d312fcaa88f5fc5313d0c3858864a423994e3dc63abe45c9f90721ead83c453122394aa890ad22aa9f89ea1ea791f15f16955415a909512fc4889a8b6a5a8785e8c7395430a894e3c49687b8a1931484bf0a70e687a56a982449a8851ca1ca44827d692a50f09e91f23c5f92b12b17e3dc630634d4948a194a9089883955146421c7ba56484f1023836aaa2223192929c4ac5f15f15f2ae51c87a86478958ee1631ca63a0e1922241b4d512b13a1ac3a9112644acab0552222a4812fd2d28c8b))))
(br 152
(k 9 18 0x2928d90a19ea5835834c6b4fc5f8a344426c558e908528c67a6627e8f82ac529ee33c748811922dc559595948515513a0a34d4aaa1e146a6a3e2f41922be3ba921aa5d44284f9231dcbd06794d1592ac6490a7b8a690f0bd5549a92328e8f922a882ad1f2a450c192a18e313ea588315634c51cb10ab2962c53304f8a52c50f0ad13a21451c15c324c712c27c770ca3a8a68c613a2941de6389618e3283ba560961943547b16253abe0ca10a2ea32ac614e20c29c868b296e4289f12c14e4289e98e1dc4f8e60ea0c48f2f447c419565185584f88f07529ca30a326cb50af863156368c70294bd156549461564d8648b114a4e82949b13a5a82745a8a31d45e9171564797e14726c0cf2d4559761cd5324616a698958648bf2563a95f15f51c5594628627c558a193613677810a26d655fc51d754ad333dd2d13f25614a116aa97e0e671822d5553c928aa85dd550b124a50ca16542aa50afa0c22c5752da1a62c54d0ab4d58101847524a2aa428184d50eaa896d2f49a8c68b55359d0d308f2ac20c4787728c2941b4a11521065a8ad08b2141d41d48508b2f4a30612461ee428b515a47847a9a258a89472d6146ac854a9a0bb1067b90a0851d52317c2d49f0b5a7a10a2d55105a9c6ac8a1aa62d62d6958b75347305596a0b519eaf8ab2142ac5aaea1b42fc8306d14d2d59112b28617ea39ee18e4f936968bb85190f1cc1165f8bd946418518b10971b40e65190a2a41cca138c38c5195615619e7196a29aa7a3e9083a8b193e2425289097a2424d4ab15526a5953d16e08b27c41827cc738c1d42ca4dac613e7199e34c3b49a8d32ac28e428750a591634d552f46b08314a0b63a8568318318960b71cc572142142181fd4722c75071106194a52f438c25d2b27c47cab28c18c3a8a10a515a9694907727c214ab0b7256679ee1652f429c751352ac1dc8f81c48f12e5e85e92d1a4a52fcf1)
(br 172
(br 150
(br 77
(k 7 14 0xd50815556554c27d2f11c57c57d55155535474941c6a38b7a663c5191de092214788d54f40eaad8889da958928f114b26624aa4aaa4f5790d50a927c718a30e6146b286a9ee2d4a109d09f55458c7506494642863842992998a589f28e2ace309f2d44cc649ca358928a99464cc10299947322838af90f1cc8f0830a728297831d6352c59d5314b2be518a9a5615f106b18a351d0d)
(k 9 18 0x12b12b2ac1125594608928c4288b1ac28ca38cf16e2fc8309d1ca20c2ad2b28e718518811de38c8f89f1170b72aca6a561064ac77a1e23e14e9582f95623c4ac9f0d510721428c9d3244ac4f9c6cf8368b510a0e331c4f8eaaa8e60850c717e3a8a68c65181d4a338c534d30418bf1c69f92323e43d830830b734d170a31921064f8b108334d5f08329a29a428274a510a306518214a3354a68b11d41d4a690210a23d1717c2ec41c47946204ab08f16e2ac4e83a9462c41d4418e327c2745a9211624485383a94d1565185a93e0da358b12042be5548792b28c5386490f2dc5590a39b161aa0a532460c830a520420c214c93546313f2964cc698d50c90c929c29cd510f1925f8c715313d4fcbb0c917e47c52916c18ea1332ed170891160a31d43191e45cb1058946a685d91f33c47ca696e0e617c214e50e529c2ecbf2b63bc8f956bb83d84096209f2c4bb10a0b129c718ef2ac1b4b490f22c4183545894e17c978ee31ca39072be38c408f6162a68b707727c62c958c62aca30204588da2d44e8ea11628c4e8c91623185a8a545c1b4ab2fc1a6106518da0ea448a90a31565a84193a0cf2ac2acb721420429ccf11f31c5b87322c6b58c354142428639e23a8428b2224214cf8429aa13e4e87e24634424a588851aa1c44188f222c48da12b624b50d31164d44e8a906d4947285b8ab21417e6996a3582c47515f1b44282695f2946a88f92b2d45348caa22cab4a8e0a32946a845a1e2ac4f9de09590a20ca506390ab2842a4a4d42323a9aa0754941d48502694e6a9351b41b414c750a25a83692b232494e520487))
(k 8 17 0x368ea4ac4e8e915535448499a9a45c4d44ea46256b289aa1a4f40554d31b52112b2d58113a3952503dd3328e21c86899a964fc8b886a56b282d5654945e4a6a42428a68b392f2464653513f12b3c50d0d526a23d211354f42d4908e54944cc46472a561a29281c6a197922c7b93f12b544494e548439478a7a428928c08c73942c5211e21ee86942ab8b29350baa6a5a90f06793a2344d4a10cf214f1033d751425a86c4e54cd2552414d4d5511510a94d44642ed35274256558bb2d53f03a9c61562f63a8890bf08933c8b20c2ee459460d55549590f1cc19e9f8ab2d40ea5aaa290819e9fa1a5441c458d7517533d3527a10a909e28f826c8fac62ae9594b09f5541769186989d2ae958a6a6621a5aaa215525e51c99aea0772d4d311f4fc95895b1a12534cb12a216a4ad4d484214908a896a87829a3a92f5d433cb507559419e42a7a10e0aa58aaa27e54497869a424cca53c511))
(k 9 17 0x5345ea664fc1d29290e163494aaa962aa9493d25e0bd494bf11f43c17e8f8a5a2226a978869ee1a67488f85fa1a4e8bd03dd0d0e9594b52149e84298d2fa5b49e81551110aaa82ad1f21a6a88f9334d4915441550bf4349aaa225e7b92211b10d4ad511114cc9d0a8a1a1494cc5251b4949a83a5334444bc7baae095a92699351dc27e558cf47cb55d44cc649231c619ea18999432462aa324e33542c29a96d095b02aa8a693549432487a7a5085483f8324284614ac50ce30712a48b0a134d55034d471b4549692c25352508f09592522ca71564286490f08351c2fc548e32b4a1a7a5e85f94e15d4329a21c7185392e26a22c1fd5508b494832f422d4d08321cb708b33c3d89293512514d26a569c6558534558cf20cbb050cb715638c9297a08338c879aa39a3e19e2ac1162a69faaa544929353545344d5791625456f0752a25a8bf4452110d22210e9e8baa6a0a92143087514a9088f85d92b4849e8959ee6785a95526a26a54a5e0ea4d4c2890aaa58886890a6a594d30e313f18316e2ac8308b50d1f2364bc10e8fa4211122cb18d31dca48aa90d30a21a529652f4bf3c41612429a93d2842643492914223632525135535490c92143a43a529192b2810c8f0ab20e298b70458b712151c5329c12927a5448b1525384848b11e4f8c60508855552127a13e929c61dc2a24a52127a2ac8312112b2dcd32f41212dcbd47ce5))))))
(br 82
(br 147
(br 113
(k 8 16 0x4787725a20c59ca321c28c8f12d1dc106518772a4bd1361466a822d2d0792d45589695a53828c4797a698518439a6588488a304892a22c4284188f28c5395614610d28d2d14e5e84aa2e6482c8215630f22565a8d92b217a54817d2b51c1e49e94745c8307f2b425a68a0217a284e52dc0fe1360fe568988c61dc7911e15c5ba9621a07758cada969784887514b4043643a95a5182854b07711e9e91f21c43498a466382d55105a9472f54509d5a4434989e214726a8692526288859c958b249416e51c830ee86841a6221c324a38ad23d2d05b85b8fe259470a323c244870b710e2d8438ad1754acab16312d51c7b47cbf)
(k 9 17 0x20214618c0ad59d3d262968bb086a5a6984b531444bf0d31412ec57ca9880ac225a9e8648bf27aa89460d33944f9015150715328a53c21c4f9a62eca70ab1415442fd5328e8f843cb715a2c4648470b71dc4f8c720e2ac1a21628390f1dc41c688689622d46391e11f1dc4794727a4486387706ca5a4795a1d259c1dd2d2220f68f8888fe132244bd05b0550fe5e87723cbf28c15c1ca4b4a717a2d82d97e17e9d82da0e69ab615f0b643c4443a53b2fc27d3318c08119c0feaf8c6538872ac17a539162be0bb6442b4591dc21c5f0439aa4ec5e8f116c3542649da3e25a9e8bd43c0be8395615f15f28e9d8c62dc3c4bd1565f94659c969110652f44290e2dc5590d14210e2be4084395651ca705e97e5182c4a722c2043c8bf17a989a69583dc8520e12149498a222624acb39073642625d8c71564342fc5450d0bf23c98a2208799295895816d534c4bf20e96831d0711e404515313646316713d56c57c3b92f21a2b641c8f0754c52d12d63c4948693144410e2388f364a326c34434c34ca12d426c438b514669a5641d2d0b707924253a22146ab85b9b20a32d4ab0a12b48f818ca702c8a28ee6c89696522231834d3f15d0719509d57ca2a5610246d1f08745c242958872acbb09f09f0a91942450d22c3a44f4958ae2823a4a8931194909763c429c8f0a91e216747d2d21a4aca316709547c5183197510e9588f88f90e39483a9610a3953d2425597a07528c1ee3a51b13a21a5e97613f41c1fd2b1071b2478488a905928c9097747c5395617a4f84acab1768b9920b62d411e2d87916a968548968b625a5a89d6742d4968f1242d58a38b705aaa24b5ab09116c908869e28884e9452363c428d0d2425945e8ee13209e2dcab0b74a42545590e51d1f2fc83))
(br 152
(br 120
(k 8 14 0x26c5b8a125608796eb29a216e16a55a3e1c69682ac8f4ec0c25b9b209f38c23d210958972549095603120c68838952244a30214671843494e5e8458488a314e5e95a2562525b93b12f38cd303b97a1671dcd90d917c96887a760e6484484832b22565192f47c0ca4a8a2a9e22e2f47715925e1dc7ba5677859cbd29c1b28b8a297a4ed4312d15f3648b9365d87791f13617626c8789f4843444587711e51826ca32b426c4b4a338cc712905da2e38824c4b88792a2453510f59456c43ca309110271aaa0931d44087b0ee23c694ec1c43a86121e0e210649aaa0aa568878d207131aaa8ad2ea0e2a29225e826cbb01dd2b1c416c8128c5489d4b425a5183f851906258718f60f612d6307b2ec4b4ab0751062ec3489116a2b445c5d0e34ec9347cbf)
(br 108
(k 8 15 0x46c6326c3babe28a1deb0839a560e656a2e22e94811e7ba52136af81ccbb45c9f1291765184a4830831dc718a19365b87789f0d12d44b8a34ec2428f8ef1c623c4d8952ac1360e6274a357c1dc8d97611e176958e315a4951703997628c27ce34ec1462f87b8973bc2b48f1c626cab324584499431a238c518718a32425684cc4b55f15f52c7912f4a457ca3018d4357d211212ac9b1292424798e28e3dc4b8518a29624bd2909493623c244ad31c25c244428613dc484c7048aa2519560d123c958e314618e18e518a892e568a14ec12c3988f1dc2ca99847a865147189f8afa8a3ba2e6589585d8ab25e28cef15a0ee28ce300b29691f5d4a894b28c8f03491e908b389f09716ea580ca96ace5183991f145236a188f0b72ad2120cbd)
(br 144
(k 9 16 0xa715523614e47abe11e828aa95f1360f28298e1a627aa1a2e10627e809561551e41a4ed0a7184648a9145156414aa8b50a1a8a41485143494a126a15b5548d8415472aab093f15553c1dd4526a65b021332f431c538bf48c5dc399462664d862d23073096af94f11720c2f45589b28ccb04785a97e5e89b0712ac17c3989b29e6587515b2aa8b926c7829c831a624c31c2045dd5323611632cc757c4b08517c0ee1d43552b06319656abe398a995515528a11663abe28a2d6aaa8e23651456aa25e82f8731534f49595608f1265f85fab61264f4cb15a8b8418a98cb31c31cb528e1dc7b8c61964fabe0690ea3b55f4cc2fc99a2e0a757cac9564da5a0bb97e2a69e8ad29e49851ca98ae31656d7728c2fc2a48d8732f4558d522e41a3e16f12d296b686395a53cbc8a98c7565a1096aa69e86993d14650d750c95842564580f2214a722c4789f50c5f85395617e698b08c72366584b4cb2860ea2ecbf28d5f0ef13d32c32d4f4cd3b)
(br 150
(k 8 16 0xef09b28c32c5fa1a15f2fc8121e21e2fd1b0538bf59429c29c8b4f480845c9b1167688883b4712f49d91724cc7053827c7124c4089b31c3b48327671823ca317e2764a89b1064cca284d87b9562fc518c757c4ac31c6343c5d44cd651754f45d58d17e176a282d9622aa5650f45c2fc2ca38849871906baa7a184bd2a43a91729c45abe638639762dc27a6399618e5e88da1e0bb3245b8bd1742dc5e94552c5589d815cc7075096af83ba76c38718639261923aab62dc204ed0ad2aca30cb1561565b85392b2865d9ee428648bb0c928c5b8c70998651266387725638c418f214e26cab08087523c3c83b902102a28830631061268ba1e5f93a0ed13a4d83a84995945cb10e352c5e8588a59c69d8ab0570ee1963a93b1562dca303b8962be45c5594326c9d9ee0ee0d22f4830bd24c0ba49a2e14e24d3b0651024ec3a8a923c18c3d89315345c9b2fcb5)
(k 9 16 0x1331171114fc4d8a793f57c59c38d3f4ec2f46592b13699aaa2ac11b27665aaa7b891aca13f2ad350bf23e4ec4ec518ab38c478aa936a588d850d3b13d47d0f02c4934a42521a2afaca2ac851351291c6355554ec2be87894a362520ee8da762accb029d2f2144fd751553a4bd2d414f4ecb527a0cb1a21dcb5192b28bd4cc08f32c8693d57c4985f9aa878cb28654c7185dd5546d3b1670a72366588da7655905086a5643c2545f92f46c1968daea5e8aa89fa0a2ac59c8794b1568da3e1964bca793d17e65432d5f20a2a69d9233dc915440e223c850ee11e674c907490613f4f48f2a43084a8bf1c649454430b3a488718548bd20a3b85e8bf12b1dc5594f2441c68b8612142f48b9052be2564cd0f24615294a7a0e22042a48b9051dc414850bd0951dc91674cb02e99d244929611962664294205a94e7485497e324488324f71221dc2c2828c22d4a116209b204244af9051dc1dc8290a65b021562a418575048afa2fa8b987117254918b0a1e2753d0558d32442d49e97a20446c48cbd0d343ca9071274bf0cb17e57c2a65e81c4bd1dc2bea99568d855a5617e54c9ea527485a83b9421c44ac9d102063214c90c227a1dca091b24629eaf8bf244f759545)))))
(br 162
(br 150
(k 9 18 0x55a826042ed290e640418e839c60aa484a8a7a2042ec5453d3bc2ec4284194e1cc2dc659029582ec4ad2122440839962605251631de20ead9010c724a658bf1c60aca4a658a894120225408354cab4852b04e9a624c5d97e0ab404e31de1b21331dccb1a62f45a8c70b52fd0759c5e480a7a2c869a52624419593c45652554d2341c548a9a8e20e408839b2908e30909022143c4713bc181564810e217a90a562560bf41c699ee60c979215442521cd070810e61c52b2c4214588a91de28e90a7a07332c5f9290949122f24c98e252718d9405550409361cc1cc8913d202b386384499628e9e89e94ead8809c61175ac4c989181494365694ac59cc09333bc27c394cb15622c2428b89ea522acbb18e2f50728416231ce513d49441c9e8e520c2f4728a3a4a2c49f09ea42284389921de8785a8b111b2fc62c318731c64ccc7147324484d94048f0b10c929c4d8b516e10e13e43c809531ca4d880a7a6384097e0c620e2548b14e0e22144a811d0714e448e611b18c428448b63644093608e2542f8a721c27c4f4a748c1a42d97e5d819c2b8a990e4f44a4f72ec2ec4f4bd2dc4f87897e4186047898e08b544bd17e7184f4bd09ea1e638639ca4045885e9920833dc46d6727a3bcbb0b513a5f9260e35a45a52b1694042142aa7a312204e532d43081196324554a1a5e16945c5d08925e5e85e8405694bc92ace18e2f54b0810bb1522e9252fc23651c4097e202979320c22a42dc8b2550d)
(br 157
(k 8 13 0x92853a562fcab0538e65d82ac5f8789769588e4ac5e8c717e83ac616a24a4ac3b89f324494c756c4844855b2ce25256d0724c24c92a660409769583a44ba562569297e6981ca5392b20e5e8638908e529c43cb513d324244bf24c6149e8b190f3bc61d2b12614e2f84997e1de78857d2922e4d424c8b97e30e95a0e5da861671434853d048a7a5f84d5432024856113d18550d5513d2c628e698aaa669284954118f4149e91726a04b8e6b189f4a4554a08ab2ee99a0e09327e9487310148458d2512121e69ab617e0c65386993e21e3b8970d32ac554c39690a743c734accb097a520bf4a501063a0e1922aa5fa028d93d0f1175504a18a12aa9581ecbf494e3)
(br 171
(k 8 15 0x3b9165b853839929394e311e1dc8b12120c399c643c7287192520c53845a865b8a184fa5243c9e9170e34bc29c72a464997a2561061ca48d2b12b244bd2ac5885384192114e494bd22e0850e2958ef21a494a795613e2ace33240baa18870949231cc729c60e538c7b15b2ac252414a72423bc48c7714b2464787290e4998e24a1ee91848c4722e13d4a46c906495430ee0b753c2dd6320e2a658c770408ee438558d917d2b12f24a1569084184fb0e5552b07757c879de0811de414731062747294e5d8a894324624213e45c7709092912c8d117246498469560ee3268392b21d3f1010c4a8690894ac62453d09f0bd2864a45aaa28782423997623c1dc8313d2ac20c933dc4fc4849307110227d4310120e8b849a6a27a71871a5e25291858c8312938d2b394cb)
(br 192
(k 8 18 0xab434932563a494842a020429122c8e5072a0e5b41355524a90872ac210aa8872a0e4349292b12151c779121122c8908ca308265293c4494494bf20a4897a25210a809362660e92f42ed1b0e94cd0d20225690935141242928ee1924942f4910a19927289590a24a6a824cbd2d440448c4847341c92839a8612520e909362024398e12b21c4a50538c0bd54c72a0e16a5390d0b51764842ad0714e958e334ca114724a50c46c1cc5da4217691aaa32426c99a02202494589c60774845889b4ac2ec2ed172522dc558b51432f47b841cbb202439066c8838b0a1a2669a857d0748c2528093312150c4150d1842ec554998ee51d2514324626d2b094a024cc9189fa421521a650d214944050d0b112121c495294ac21caf90d11b4045592246820a86a361d2c3880a522564a4d305da3692ad21214d474891a0a2429584092b10e948419291c650d01394cb)
(k 9 16 0xa085b430a828684ad414a4538e310623c23cbf1ca94923129504f1078b1a214828e5584286948bf25e28e9181dd0d4ad5101cc8950494a4a11b5a49592508da02949590d0a1ab088b897886a66c592950446c1c4749252ac26a8d8a0a4a43880932282544bd24425625686a5e56425e869ee2d2748a089725621ca3a0231a0eebc8892525a5250f721e1014bca0a361ee94923414850f70a0a022c4772a24d4b5080a5e2369a92b246202949ca6585552f1070ab46d050ab4ac27c284bb11e20d292461de16e32d2b2029a832cf7494d916d1335845055b29e266a1814e55a6a2fc59c8717a9590f13513553ca1851d0d5044d52b48c5851727a0e521e9591b40454c50474a561caa1832c508bf10a3a51b4043953d4a5650ab02ec852ad2b25220e3251b13d45c21a428772dc4a4b518e2525f84344b10714e99877a5e27a9483a4834ac58525091877a661069589194e8684b8a9a0e94894a7a12222c94a4ab184aca9a1a5044153314148c3bc20d2b1d29493d1292c292a9e14e08323c50a0e15214e499d21065f8bba4a14295a4212f266778e324a24aaa95b0e34f490829c9310638d4f09516125c749214ac732f41528385847743443458ad22d21dd2508b8ee0ce2529f847a3654a021521264ac614841055544950d2a43991a04fd2123c2c4e92a42a4bb0e69e84bd1b11b404a793d09f4ac505230ab4d43dc8b8b11569292220a48d071674353311b0f741d292563165845552b13359ca7a5e0ee4044050525274891882a2e4a53d14127a5852505f29e256918770e69090a08309734d2110127a3a4a7a6627a38d2f080a7a94890a4615629c5d89b4ace532c2f426494894a42958e3094a422f42f45d8734150716712110645c59121285010f70bd4852510719224aa7831d1b4048f3658f)))))
(br 113
(k 8 16 0x2528f95111f16a2fd350b527c568b15545f85f95b23c28cb38b390e27c50a561472fd010c71872eaaa97911e59d3d0a916a28c2b8a12ac27c60c572de4bcb385052b5d5430a303b8ab28c470e607728c28cac98e2da0e051a4aa392b0b559cd34b408f49441d552ce2ad2d12d4d49792952c2d2549511b22d4b28b48b4a869a8728b51b2948b48d949451cb38a3a8641d2d46c4a42565e89f4b44b4d326a2562b44897e2522fcb50bf2964bc52d1f31cf1)
(br 101
(k 8 14 0x8793f2c62c683933099a5a4852513f29e2422c650a5625a638564c72a28f8b18e521ea1ade1671a69294f28627e8f93d23c4942be9e8afa4a28e9993520a9090f0a10a12ac4fc8f3642045090f09a942639433956115f146ada1e24a698d915b54456d631212be55cf70e54fc1a483a660ad20eada5a1693949692127e29e99a5e1b22029082b5013944fd2b2ad290a721e2fc49849890a862beb3896a6653d010970bf24c99a0e15531c399671352a2b1a3e25a484468478735a43b8478974cc698ab4951b)
(k 9 19 0x1672423d94653cbf09129c28c92848a36838bf8c73bc2aca590f12131d1f1252ce2ce4944955f0772fcbb0a73bc21e43a3e2ad63092a0e14ea78564f147c8b04849490f29cbb20e23d3308b9212fca788ba0e1353c452c78a428f83c85f8be27c6385f91e3bc5392f4a459c838ef10717c5a54f23e5586387897e17e47815d1f29cb08a893d3bca7a1e4989083192e31c324ef11e13a2d43c8912fc16c9f05fa5a2c29e8264bf18e27d351e28782fd2125e4a425c57c8f49443c43d5347c0a895a27d8720294a0e5181429e90f10e968394a708e23d2108794e14e968908c71214a4b0a7a47c5189693e1468397a2c40c6538318c757c12a3191e18e338538be28c29c9f3248b0e514e08eb488daa22fc13e21c470470c65384989494631cbf4b407910ab498129c2f88d92d2fd2113d2c20be0c6538bf4842fd3543c2fc8392d0933bcf12ed430d112121e6385397a12215329cad20e404ab13e1472423dcbf09097e3b828263b0e0474b4f11ee18711d63129156aba0e0c72fc31d3d43ca3051d2d2de43c7b95123c17a5385398e08e5191621e5fa8615615c43c51c8798e25a329610c93544b45a9565387791f1dc4b40ce6495631c8f0b51555442d44ca1e23e4d4f11471de2b43ca5a5f926ad8538908a9a1e4fcbf34c27e4b4870b38eea995125a3b95325217c4b47b97e0af8eea983baaeb3840a421027484845747c3a4aba1e518b196729c0d529d550c928c8b0a382d8ae5f8670a321c0b641c8790e04718ca32ec3bc9693e1762fc5f0c910f25a5d94ea185e85382863194eaf854ca1abe43976096abe41c9088e0c62f9460f71534b4a31e22d855c3b97614e28c87050d5f29cb191645d0f12d0b64f8484a70c928c5a92e398b18778b3856a5a5391f1d23985685f28c28cbf2ac4b425d21146252222788b50b54b5550a125a59c2849689face4092112e1622d54729c204e934d2b))))))
(br 77
(br 152
(br 108
(k 8 16 0x11e4a4cb1c6aa88daea2be4a52528a5882c44b0ea444498318931471eccb2d451c4f8b18588c6b3853d0f28e4984fa4e5d818d5f22224c24c7b2525f82a8568ea24c2b4851462fc48842952274c71251420a24a46890a25204721e19485144b50710ca58878933274b70bf0b169c43c7321a0639755547513a5944344e92a099a42aa97521454c289615157105108317e2c4a18a312c254274a91432b44352b17e2c46308f13a31c398f6af99217613a2a44b0869521524289d1252c4c91752ca494ad04f9522b42a55931c12a494b14442c422c692dccf0d114f324978bf1c617e17eb18a996214f2c5330c938c5aa4e17e10a2d5593dc32c2b4f71111ee5a8979922fc9311119e32c9706b2421265f8b29450e6a993331c31c568d12dcab)
(br 150
(k 9 16 0x509aa21e2666389997613a5f99215a43c9f0bf2c434418e4f95213a0ba2544e9520f251cad3241e43894721e2fc3296216d8718e18eaa9752dd4b18732c1ecd51e44289d2924cca59920d52dc6489d0cb1aa5490618e2c42d49d2365150f144909762c4bb10a274a708f2d45f85f92619221e3c98e16a4f8d51d57105d8ad2045f8b508d9a251423cbb1432fcb10a913a0e628c5f8b11ec1ec8509d0bf1524085d87717e4a8408d52b41544e962319920e22fc5884b13314631c908434a30830a7162238c643c9d324324324c71ec7503c8bf8ed4844853331c58863885324484568951626593eaf816a2a4a335431c4ad332021422d48321e5b857c3c927143484c712a4f84ac7896e1026a89f2ec2ce4f81d49f31c5a9961961a24acb508b2ec5b962a686a8a299216a514548b12fc2fc9398e19228a2d4bb176498349aa2a45b8c91065f86a8c94842b64998ea986393e256162594bb97f27a8782d49f17f2dc8304f8b720c58ace17f4ac2c4cb57d330831474849e84f9522b416cb138d170ad0b52dc4f82c44a93a13d51485242648538b51ee27a3dca932c2a4bf09eab62a62d52117e639562be5ac9f9272c654c19258c54a8a192908a998e0c949c8096321e51ab624227e5390f14658d7f0a28ab4cc5195b236658b7899a1a3c4558418b5a66a2859d6b2fea9a5616531c5884e89524a14e548853247b8c390f09520cb750c15aba92715328c3251705b12752cc738ccf)
(k 9 19 0x9f156428908c91462c4368f619e3c86493a0da5156d0f724428a63890992548908c72d428a908b54ac554554d5129514f10f705da0a3dd450f12dc3dcb514514f5447b8a885053f5142fcf746c13aa28a94a417ea293345c3250f12922e1ee45caaa7e17e8d85fa1e789260952dd2b21e57c9391b324284c714e13a105254c9082992488409425d86a96a13d03392a0ba9386b32431c31ccf156325051d2a295225649c2867b8e90c92542044993a5d89594629c0953254509d12b325332dc2ac6495a1a22acb55442c628cd509493327e45cd121e2acb713f31c2dccf3c4855942142d45faaa2528282acc70ab18e6a85a96233c414c917eba8284c705d93a6a84149d04e9d25d85d14f09d2aca185592b544950911565081a49d29cc902a992284b10559223a44f8b11765a824e4093a1225a8b12fd450a10498a24f8499761264bcc70bb142678274d52fcf152423c998ab0b10c0a9aba82ac679222be3aaca252aa9055442d50f00c65a95627c2acc95448508f1565484f45d08112a6788503b9622544f8da11733c42842a7a648254b11922ac1742551b33c2ac9f90a1920934fcab1629e9521da0ce23c3f8771420ee4a9625aa8a28a07311ea18a32c471821561236152a28e33243247b10f106498c7040a8623c31d3310638c9f04995a404718c911720cab4842a4af89e89fafe2fe8d876a5655824cab4a4284cf3c4cb0afa661a2558c72362fc4cd4b133354aa82ad634fd11)))
(k 9 17 0x691015a53d29a434a8832471a0218e86a8a27aac80e35a45aa02266b0a8a063a8a548f14a44f454d0d2663945aab25089e9675042b242a4a14b17d5142a6a2abe58c52c688b15d4245412d2928404728ad31c324689622eca88bf1e29e840a5217e31ca385f99213e5da1aa48ad892ab22fc1565f90d10d4aca988796b0693b458c86ab2b38c61422d4648bf04aad20d25f8b54348304ad0d54c1422a28692554c54d4159d451530ad354788c715916a2566a9292842fc948d619e3548f04143454c56463942162478a89aa4a44a50d154a30cf10d10d344b71aa2ca28c869453242c420cb72d416e16e64a96639c69689292d0c7534ab16a56ca792b21a282b49610f11caa485aa4a1762d54d14d484691490b543421a6aaa21ca9294d2442d45f82ad072ca2965a94253c2aca991e16e71872a020cf176508d54ac7489689f2024aca3a1aac82fc648ea3942fc95132344274d51421ca2544b4d52ec13e96962b6a2209292b2c45f8b521eac8bb0c717e76896828d412b292855a42648e31490a89768394f0994041924b50117628a9294721ea98b39014cc8f05f883a4a5b4b09492b6b186785197e2dd2b149404494e328a4cc6b10719228a99820d2558c51483aa629280841c5aa5a18ea69052424a4a3055a4a274968b528a9584b50138ca10ab16e33c12a444ab16e6483b8c918e518518c3a564bc8294f2ec18c3d8991565a817759c958c6b18318ab2561eca3aa628e234a30812dcbf434d9))
(br 147
(br 72
(br 113
(k 7 16 0xa887696a365311315947282f4678ab4c453a8a11e192558a718e1454c4bf4f4534a88bf050a9a31ce54444c4b49112aca39492f46a94505e9566988f0ab324324a70a71466389889795628e324558d55244c5111472ce3d97e8685048f14e28c504589562fc2fc50599364504ac8bf51431c364ad16231e54c6c8649ca514ab1451565d4bf0b117a51a9625611e648d15a525)
(k 9 18 0x688a994e33c18cc70c914e15a63a4617a41829829a661a233d2b09586aa665a84446331c688319513244cc316478c63455329c56c56ca708f62d2308898b1492f41ad2b13d48c6309994248c5888898e3445341c22233c5093d1ee21d070870ad254bd14e0f73246c80fcc958c21c9e97a54d2b0c93448304a84fd632f4649063451f2ac26a14923d5309526a2d2b1a7e1928b92320c32491a8a2c69589289fb3631c4fc58951276b18a60835447885ea8a0ab3246a8a624647c888f12c48b2fc20eaf8ab14e0bf47c29c6354c2f42b46487709d4444286796a2f55120c1012b2958775443545586a93a538a8a0e99854c5f8a60c69581548d92a21c2acbf20c41ca7a666c8a78a8906918a68b112b18c5f96704ac7bace3a55314e2fc8308348c8385ad072ce66533514bb02ad631ee5f45250d6342fc638b12744c451d052fa5b4b282aa6a17ea085884c8ab2fc9d12b23ea6b321ed53264478b588f3245597e21a838a719e23e11f354868ab0c920d2b03b9aa5f855a0e5d83548293d2ec16c6c95617e27c55a1a6884188f0d92fc3b95a2b25886a8bf08d434bd54422c9288fa824f4635312a411f4c4a691617e11f344889162853508b18e8682645597e4e9e25180673b4bd2ac5a89f17617c14c13ea284faa25d8d513228c5e8ee0bb1dc4945a8524a89452d48510f2a45091e2625884349f1063545597aa78a889896a3444941dc4089290d214b511a1022565a9aa33c4ca9228a2d4a10438a34ad1112b4ec1dc889625382ac851352d4548156a29765085aa2214d444a09232f42f4889628389d88b1462ce4387b0479474ec21d11264494989112f45141d2495491dc4d51117a3c4b12fcd3))
(br 162
(k 7 14 0xbf0a98a713a5d8cf1531765f9062a631841c2f4e92ecada460e929c3a4bf2562848b12b2a24049d1512d45e8f1524478458a916a5085a8bd2141768382ec854044d52b59459c9e8ba907404928c995328e95850883a5228e9f88f08f5455b4b44945f8a9a56176b3a766986c8b114222e14e5ea8e2ac48c23ccf3944f4b70a5a022fcc71974ace3)
(k 9 17 0x1531072ac5d88385a8b747ca30a11762dc5e85597e418a48bf16e6989aafa09511e20e41851a3e5a8518d327c2d4bf44428c4784e9062fc699da28226aa4883a7a91828cb10bf3b4444789211cabd88f14223e3b46c8a12244f52338c20c176418a71532fc9596e1252dc2dd2b34c41c2dd2b5f41124049596e718b185a85a942698b28b738c31c9f44434c788959c625a2d269a021c6908719067685d8e91075e4b085da7a15a71a461b24845a8e52ec6785d97e1e4831160bb33c5e8c711e3182fc990a398e5e8969211325382b4c7222678409561421ac9292b0e547cb738c4d4484b0a7a56c2854948c1525f895847a4a5e85a56525a5b83582ac6b4ac484a124a3a4b534da91a413a588b712b2ec78874a46152584830bb35420c8f18e202176202112b197e4185d8bf4ac9195611e1425a8b2aa2222b4895a42121584494b52a69d872a9227a4ad2d12b3c4d30d511f1dc4ac83055a3e5d8c707707747c63ab619e2ce5b8409622eca711f18e2c48f0bb41ca305885492a3643f82ac831e24e97e2843c44e9a235416e9599e16e7285498e71ab204844e92d2fd5319e31c5e8a122c29c5585597e9188f8b52224184ac5f8839b2b184687697a29c4048392b15347cab0ed2748308391e10674a465d859c50a7a2a6284484bd4ac7484acab0f226a355290ab31d1f15b0d940456d2d27a4783b49a96a25a5ea0e51825ab38a12229589597625a4455b0909354acbf0b109d2fc1dcb54044b4284b14f42425a8bb17ea784447729e1ac5f97a0bb4b44d4949212d4588bd1654450734c22c4782b5650cf1d46a90128c4a43c46c9a223cab0ad12d27a4054b246638588274ab132b28951513544b4908d94d4bf38d6d)))
(br 120
(k 8 17 0x27c1de5349f0e23648f8ad2ec4bc9aa7e13d4fd2b24629a9986897f46c519562662fe8da760aa3dc8d8a316a3a99629658c2c6558d622c5198e0a90f70ee5a99634c32cbb0ab10a68829c9e956569260834d4a28712fc2ac2acf708f14e5d8a2a7a13f47c950bb1262acad10f28c28cc710f23e26a8d89e8ea51446d5f22e5f9aa1452ec254a914e0f728647cbb4d4196b1865a6a0cb205430f74cc4bce32d44d44bc7b9769e87190f31ccf09f27612e214a697515a2ca2968f8d62ad3d09713e2ec6989e95613e9192a195284184950c732c678a7a7a2b448c774bc147126308752d412cad1565f8256998965d431d4b28cbd)
(br 108
(k 7 14 0x4ea56564558479552c413a29a55aea554955d4b68ad1755045d49aafa60427c88aaa25e42a7e29e38c2ea4aa561565f842a5ea28719330e31dca28c752c11732cab0772ec2ea8b8772fc52ccf0ab1522b471848cab2fcc746c4fc2ac1963baee8d85ea8ea882a85f8ad31c4289a93a8782acc917516253454a5613f2ac58858a561dccb0cf2b468848c55893077275751551c44d4ad0ab286928a32fcf7)
(br 162
(k 9 14 0x38c2acbf0e32564f450c5497e1c65889617e31c558419c625e31cbab3ab186752f20a1c6b3855a7a3982ec7719e26638d6728ea78a38978ee5341dcf70c713d11e24a3b97a2324ac9e95626612c39a2e14f4cc9291b2d667859cbd13f45c5d4ab38d8f32c14f1543b9624140ee7b92b1c6414a10ab2a22c4bf12b14d1d23b83b9ee12b4cc7499e26a5f996c084ac498ee12b1dc59c9594e5d8929a624ca711e588c712b2f42e248caf96a32457cbb17708f59cbd53c45ca994f19e256414af94e558b1867a9e6582e88289d24c9283d8933543a46a95624a2c4bd2fc46c1628baaa52c919c6a484f4274b3a32ba84ea5629ea88958cb0a759cd312b14359c4ad3d0cf3a4af9054fc4ac34c7494359c828a1a7a8784e88ba7e354bf14f0184b52f454cc91565f85f8bd1dc32ccf0771921565f9d28d8274bf1190a71dc32d2b17e5a854c9593d2ac57d232866488d8a717e32c46d1724609f33d2b0cb534bb3dd65)
(k 9 15 0x6793b11122e32c4189d91f1aa0d558c41a229a94303a8ee2c4e31552226982ad115942224e888a0227c1d4d517a86a7e1a632c32c53a1a31c6a825d4f14f32c5395699825cb113f2ce31c5348122e18ccb0bd0b126a5f92615529c17a4ece317e29c9311e6982fce30f713b2fc418ad24cd507191e32c5399e29a18e8888f0cb2041acd115a48c65c56a6a55a360e34ac12e29c9313d0e35552b5eca195321a21a20abaa3227647c54d0113d4adb10aa86aa1a5386a90d196a38558cb1de918868d559d330cb16717e6a85d9920934eca69622ea2d45697a29e2be4d4a712e14e999232a6558cf0aa9621aab38c797a33c7709309aa7e33cb39961d259c49aca47c2324b8bf95615cbd0bb0b126a658d513533c775dd1b11f2765f8458632b44eca707721428cbd3545885f8bd16233c3554d2d44f8af86a8975dca385719227c8f06485d9aa0ea5f84f94e3b93a878699490ab12b354bb14933c29c559922c45f88d95505694e2465faca4989e83251b5949a95517d27a5352b21a658aa92b2b650d3b3dd51))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x20000000000000000000000000040000c000000000000000000000000001, 0xf2190000000000000000000000000000) :=
(br 117
(br 132
(br 139
(br 155
(k 8 15 0xaf83b98a2f4599191562462ccb706294a1661ecd50c92ac564b9949276618514aa8f6504b738c18a618629660c3314cb1361864486193a08f30c32cb32ec5c430c719765586295f2326cab61611ec314a593954c6c8504b70b731ce307198a1fc458ab48d470a99595b42f4a909b2da2da46a8ea99312421c626d472aa524c517b2dc2eca389fb56af9190598ae23c3192f08d2ad9706b91307b38d9b0e35dc5992f5bc48446945232ad9da2721561458d342528d09862dc1225d8a10c331451cd92f432c9d8bd325610a28bd27e4e5615642dc3143148d0a51426185096eb08a96c40c66488c9561de5e89796e1195645b8bb30cc1030c295613146489c976508b09b21424eb025053d17129250411ab6a8a6047785b92357c38c584bb10326c55af62dc91aaa57cbd9312e65acad93b155282a38579412c2a986196d1dea4aea0c308f57c7795e1de568b30d50953249b1560c3284b74e515)
(k 9 19 0xc548415685a76a4830c629de9786ba462764842929d9de718315390c532ca395b1ae0c532c54cc92722ce4e4659660a124c4e89b15e2dc54cab1666b8ab9391921566b8c53bd2f09d9923149f94738c126224658658912f4ad0d72dc2cca5059c91584c514d364548488713242a4648b715660a3a9e824c6a9232ec5986a98a05f26c5995609d3bcc309b1ae3b42466b9572dc454ad93d13f2be8598632c1763498a508488568e622ca283f98e509ae1ac3e8638f21de3b85690218a598cb2f42ac9e8ad9762068586b98a17c26c770d723c4f4b319613d2ec8589e966314ef3043142553d0ab1de4d854cef1dc40cad0ab5cc1267689d2e631451c81a2a48c9e9ae1366588a840877ae2ab8484a15b46289138c196568858ee314314ef2f4c90930bd3bc6285e99616e59831cad1662ec0964f5571225b4c913d32c629c654a623265cc5cd4b09356c4ec9e9733bc56d030a59262ec24c54ae6658558a293a32c4ecbb1b2314c30b712f27e7689c8d94ec4e4b58489da2dd3d09f15a4f45dab659832ced18a2ed231572463143243656b2465588e9310934e4b716b2cc5c45fcb8a7ead85592327a4e4bb0c51573242a4b71222542a49709c9524c89893a19d324989561221569c9669d9c68c82ae2ae585232a67194b4e427eb08c1514ad835c648bb15f364b8835d615945c45eade1b211a76adaa28b0aae28aa985bcbd96d5153f2b64e52f035d0b2ce2ed2f09756c584d909338d4108899235c9c94b4f442c2dd6510b10b5953f18a2a6718b495f1112be2dd3f4f43244f8d51452f55b0c50af4fc5e8b296eb985e8a99924b8afa4619609f3242a4cb16e7185b9da2f424c6489d1aa2f44887b315574c513))
(br 144
(br 162
(k 8 15 0x3d4818cb0568a8a465d84f9433b49490b2f41372b46b9563b42f4b72fc21c9b87717a6181dc3fa6e22ca50176408925e85e8b7624ac85ea5217621c5b89730c5fccb0a4af26394226e38c5e82ecef0e34dc5e8c209b8da509da1da1da3f89306d38c5da6217a949193242ec40d1929e50ca48bd42c2dc684c917643ce30539aa2f2b89410f517ad0a8e308a785ba8615a9b9da1372f44f8bb1964487aa525489195308d2462fe7a8a3a6276854d0f28ead84653b42c949820d707732446a6e0fea486b9ea13e8c85e8a525c14e26e4a88113e16e3ba463d44dd192ecd9)
(br 54
(k 8 14 0xea6185b91d2dc812362366289f1921526a89f956a381aa98a8e464930578c09422f5370a117a7a9434a42c25b9550c92866186294351c28415a9b99251c2aa64952186a4a462762ad031230a130d0f38c1423049884fa922a52308c943584989921925f52f06b9195851b1430c34dd0f3b430c35c4b8c51292dc6194230414e1ae2b45f86b205312f415a928649de17e29cbaa6230a5d54f16115f5d54316750427c649475653b0e30a10d72f4b88a5ada555312922768c92617a102608649de1313242b4d52822f54f0d757c2fd2f40d0b)
(br 186
(k 8 16 0x750bd35ca38d517a2ad3729250c8c86aa625383b8c917e29c6b89f1372ac8c9b20ad1ae9b8b0a7609f1ae18d6150c8c89b947524a69da0a728ea18a3a62192284638559529b9c6918324c50c50f2a886485098a304750e328e3f86191212f2766292628e182544325590ad5053729213ea19da28e3b49b8a5156538929610c9464718649231569b9b281854c89089314648a91261920f2508a938c2b46b8c90c92a4ed0c323a1426b8c909b9ae5e9b28d8182bf91d1673253b1193644ed4714f1b24ed2f17a5542b45e8d752453ca18a1a8e544aa95314f40c29eb093b4bc544bd0ad525250a51b2156608ad14918a38ca950417a14e2b475304628a94c50b)
(k 9 18 0x6087b14a3642b8a710e26e55aee15a6a8818afa464f853d3b42c57c9b9291ed8517a18b6747a89b9b21125682b5432f42f4c55b42f41dd850ed534a90bd1aaa4825cbd0813043a87d14315a17a42cc12246286285baf254a4a1794dd1d08b0bb2844a4c71aa1126282ec42cad224224d723a5e85085092522c8c8a517a64827c5d8d7284568d50ad3242848589b9125e8f215a1423b47518a2b251c8e94d23411eac9120a13bd293040e22bc9f16618a2dc8b0a11f44dc5597a142648449820bb4dca514d234d91591c6684494c52f22fa988adada286768a48ed53426e87a525484a1255644dd8b18a5b432e62897ab651d6118b18a94850a9a26250c29cd5252af88590f5242be509490c9314284bd11a26e5285e8a52041eaaf94918a2f4529b224a44aa210f1da35d79053a4a53547052a1ead8628c938c5849ba521564eca38d52a6192719291ae85af61ae304284888bd3253f14326e8e8aa28e14e28ea1a7611e9889d9aa13151ce31591864745447b13b54c2f6a1a8e9b89b877a76948988a693114e2fc38d5551c4c54f2be05bade57d4315551c989ea2628c851caa916544584b78ee2da54462aa61ae4c4b68ceaaabd85e96d1472eebd9512a617a61a869ba4650450c27c49864956a78988648bd50d472461231eca38a39561b23b4c34dd0309d859cb751caf8a9a46a1857cf54a4a08b095f0b72bea196d1232824ec61aa21b2325551512ad370c90c92b51946c51ca683053140c11e314ef24a18a988929429d86086908140c548a150c50c50ce3095464d91472f50b13b10b09b1668c8ef5341aa85a9e29eb685bd6d50c304ad8ed5a4126ad855a169884dd7b0ef5a5470951122ac6a8f50c92164091109b1963146489517a6c85795f18a50aa21de4dd410ef1514dd294bd8d))))
(br 129
(k 9 18 0x5e85e8204bd42d15051463a8e8a93b3244eca39152ac27c9fa2630c27d4544c5fa6228a3254f29210ea18c73b44e53d064a266c898889ae254409b515133245c4a89311311a9544c953c4c4a785e93e778989131312ad3915f15a2ad3d087192a1a2a1713bc5fa16062a9e4f4a1a2aa3a5e2762a64ecab03fa5e61a6e13e2fc3b435c6498a14e5146ba16a78a885298a08f314558a715c2aca90c30aa9865f8ab11e35c07b4e57729c7f15506b8c51ec9c8c129d474dc1864c4c5030c528af15d375445489b8c529ccb09b88d0bf2a4ed0ab51cf548c30c3153909198624685853926568d713f1864e49f06193227630cc51c642cd512315115629e919432b251498a2a276498518ab36427c559431814dce3143276859928c84e8122bba6e594a589f93748c3243da5e2b629c9ca766289f050d851022f4c929235caa9b20bf17532462a762ae4ed430ab4fc4ed3738c19214aa98d50a52f4a58bf50c9e92304f8c3156ab860a9e0bd204aa8a52b4102ba94f17e64a7618a081584b89de18eb38a897e50d2f42d2512328e4bc1962fc4d89f22454899514232a299227a5285e87789f14329c29d6712335c7318b31d5309da3252450c9fa4a408858b324a6a85f92f1251f45995628e59c12252a7a28e4fd4338d1d)
(br 119
(k 9 14 0x15f23438cafa821311312822629e9aea98a9a7e0b69c9262a64387181c6abaa6948bb16e2522dd4b27d3d22227a9f98d13d5a4a285d8b093b324b89112742eca184ea22a382845e8812e263c2745e8ab28aa4976a884b84998e2a68e892a6e11355c9d02ed254f4ada76628a98499021021b42049d444041274c15c424c5b8c317e186449ea17647464a7618a3244f53b1ea5481ea50926a18bb09327c3e8498bb2841acd7224284b30a1314bd4a42ac2ad1113e1132e2ab9432dc5113e142988a9ace5149b93d04c8a2b58245410bf4e49e9452a2898a2a865ea2a9785b8c3049a761265b85295708d2dc9d94226e4ecc30509922944e95509d1829ea2253cc54ed8528e4dcb693d13d4c430c53d53514bd4a44a438c30c71b163246294954c5b8a1862aa638d4749424ca48bd1472a2a1822448a7a28aa89294ed1d43c50c28431c5b9262ac518559869791d0a10a118e40850952152b884498294852ca7a62454a394d13d55c2852560427c2849782e95a618c5126265490c325e38ca184c4a91022aa18ebfb0a30aa1a521c62dc38cc914930c2fd4349414a2acbf081122254c9186524548c54753b12f161544ab9514bc55c895149e94927618e18e204baaa69281766749890231d2f27a122a9a2a126262a99561674f4928648b09022c2a2a864fd1d0a19122a21aea08a8a864c8a8a4a4f414e6b91d13e3256104b99227d3109924a0c692e20ac2508285130a754c55d43305292f50b)
(br 159
(k 9 18 0x27c638608bb17a2a55f13d2dd310af15226c28a5e9761265989e98e1832dcbf0b71922ec9f4bc27c4bc9d0bf2dd250a39c62dc1425d94e524305190b695538c38c47a323b8538b89c60ee2ecbf0e351c3d4595254a424cc52a450c5b8c135c1da4f8718a92dd131430a71922dce31ae13a28460952314a392a062a4a24c509c614d3b519252524c712514f286538315251266b8a88ed44cbd48c14e2525e894976314768949c614ea8a4630d370598912a412328e629526a85494a2fc2fc9b9920b32fc649562a4b5a7a594a8829cb35bc2cc810c52542e659926226c188ca821412a42a4ad192474e328e5b89e8af93b5cc29c3bb062be27a55aa625e8989d9c62324dd2331c2cc2cca4a6e6189c844a5209914ea88870c3284c528e11651c608c91522253d06b15f286768474731662aca7141122628da1ae29cad92909e96e6c94751453c9e91324cbd46c30c29d2313d246232549c61192524fa861c650ca4a622ca2e2978c706ca8a2aaaba468985393109f12f31c4bc772462fd132f50b)
(k 9 21 0x27a1268c9251c61654bc2e2b094f454929392b60b8a8a5352f04ba5ea0925272aba260a7136988e325e4954713b1394642b68ca5e25e4e4a3a7a25e8992546c176898769869b83147f2b60f6878629262ac5682952942c42d1d4f442c9da4a2869182eca14c423a2b5234dca70a32161dc499371672ed130af0ae2465389708714e398438971fc458a79132464c43f92615e2eca18c625e558b593123a15f1cc5692344c29cbaa4a859ae08ea7a30d0f24a50c9b818a49a1e9d86b93144c1aa21e6192e15c9b8bb1ae978ab2cc12329c48ca79252344c50b0870bb1dd1310b10b10e29a8628a29c4950b08594e4b8989566b8499512ccbd2044749294f14f10f2869286ba1614525e28a769ae1dc42c9292e14542d5744cbd0d724a1dc53d2315f44c2cd2f1369893e0a11252049893729c4e4b325e1672f49b95744c2f45789b1aa2ac608c946ca91890a2a7aa794724a26e4c44c49b8a729e54a4613748c97ada059a522ed6d09d0ab926718bb2a44a4979233149ba2629e4dc8dabe28a4f49893b0aba8e9295f42cc754c24429cc715a2ac364499662be618a78c50c54dc24d4707f57c3186295228ea197a28e2ec2be76937050a72a3850a2a1434dc4dcd7262a88fe28e35c5383297624c4398a1c60a29762053135427c628bb2f4284ed2a42ae14e2fcc551c5d9191193b4465151c663a4607f30c628a913215149451c629431862cc49a362a22a28d9114f41b2929020a14f5452621512e297a6e5ea1e17e1261c6918ab95b2acc70911312a45098a12331c9f13113e24ca989197e2622fd4309f0a14c4a293b29c24a508a317e24d3d2f41565f87713e38cc342d49))))))
(br 96
(br 162
(br 157
(k 8 17 0x1190b74cc919de20e48c29cb31193bd3f17f044a6651d392023642668c91d2469f92a20e4dc42c6b9332728c95110712a4dc59841d9546487a021ae41c5fa529a89f92928e5549e8ed1925049c98e10b14b4cc4dc55ab64f519135564a0a2e186558a712a364448c9584324ad1275cc54cbf15928e1125d9010c3156234d906316e64a6e17651cef1610c34dcf516f0b1176a8893ab62be2c436a0242d1908913910b464b109f11e6c8568b73b442c43d6b29c1de4f84f92323c568b314216e539762da2dc439924a5434840330b62ac23cbf4cd192aa1de9e824d6b1335cc23c8141c5549e90723aa983bd1927a9185d8278872fc2c4a71962424787792920e4d49193ea193708096e24c8b85ba1e2b445cbb2cca90ada721de504a395155442cad849d394cc45ced41c24229d594dc35c49cb33641deaa8afa869486b9592c2544b39174f4bd)
(br 185
(k 9 16 0x2865448088ea6e16b54d4748414e21c730bd26e16b35cb315b43c5dd4f2dc60d4308e95649846abe2a24344e50127aa9a360ab4d48d93923a03993e126a396228e5e83653f26e618a38469760b28095690a0e27e4646185da1a4744f85ac591924d4b70c957c779474cc0b1204b306c9015ad5b27a2eaaf9414fd832cc21ab58b34cc1dcbb2dc18e2dc9a8ef4cc7b01993ea38aa94321c23a2669cad62b4649530b323a3253f13e1924cc8f0532ec4cc77a8e5589e8659073b432cb10bb3068082b9831372ecd908f2862025993d1763bc7f15f04fabe909831351768685baca54c15c3bc7f1961b23bad6ad85950d17a2b277886a6a999869386389a9ae08caa25d849cc923a808989da0f69993e2722be3b52721c4dc5053317a1ec4689fa4e4d44ccef27a5b89f9530a7926868c713124e4f8434b74cd9b04da4e4749a84f8ef0d74d427d0d0f61352dc86926126a9abec184d436466d0111d4cca0a1a3bcb75ad130bd1524e42f2a389315124e58849c8f29e29c9b88d17e7687748499809f2dcd743421d430bb1ae29d3709f11a6582a28694f2aa5b8ee16e2ec588bd44cd906b83ba424d4d90ef21a99a3217a4e49f8ef4f523)
(br 171
(k 8 16 0x8095329e5c454cef26a94a1646421629a4e2168792f22e2161568b94b11743c20e9eaa6498779271672f42f5530bd45c2f4779374fc252778cb5c432c3b89ca0e9a9860d92525884f917202202858324a14a47695225e3bc9c9295c44a44a454d01324c70648ed27c498859ae216638cb2f42527789f90b2a452d6712613e6389f89f89259c6c97a29627aafa2e5b86c9011313b485a1a8989b93922643427276a6253c4c40f66c86c8e603bb6a6cb1286aa24a41dc8691746523)
(br 178
(k 8 16 0x948949ae246989430a141c42c8e823c932328d88389b91e61846d0112941c8e894a7a20e9c93154c42c8c90726ebd8859295c49198e23a50c2528090723a85861a6e4cc50d2f0a7983404b09372865445e9411ae8d8999434c40bd4a54348d3f0cb1190ab1869b91e08f4641ed391264d8998d908f465070cb2b64dca1058a3226c162659521521763b5394dd311231b24c448d190d954cd745c13e4982f4d72fe939372860c349cbb36435293a6646d5109f0bb28e54a6228e8789394347416b2145589f05113e156409769992311d24c2244a98624649cd74640429daa9a4e30c498bb96b28e5e5374050d)
(br 199
(k 9 14 0x30d2149d312024cc8985051325e20e6192308993e98a6a22616298a2e27230c91a1a1315442b449ccb3b45889c9124a44cc5850b1da2669c92944c768b130c5d854c9f44c538ab0ab4cd0709991327ca584fa462cc44cb713316641cab53cbd12126a45d191512522cc2b42dc8944c4c56104c55f44c0ee98a1e48ccb0ed06b9123b4a897a26d0d10b13148c2dd1353c43c9090d40421e468a926a57c29cab0ee32d0714f4649312306ba4630d2112129ea98af8afa424cc5fa0e23253d35093a3253cb30b32c241cada2e2f42dc45c978b12cc4d48b9161665e9530b1255132f45b8b322645c2ed2316729e55893aaa0bd4cc49c8b9232ac2348596e27289b2e21611a5b8be15f41c6598626646c898b0a2e29c54d0724d0d3644fc46d3511b29e52d3913944c46c9fa3228228e9aa2e27e988879134bc44c4c4b491945c464ab2a618e2b46353946c2a4bf4cc51c6ca4618344c4050f28e52c2025b9512cc27d330769164cc5da4613341c404b317648cab49cf5)
(k 9 14 0x12714b2862868796e2ac13e9394b2d646d2f28e2424bc8c9261832cc9ea2e2322d24c4aa94145c97a6610e0654043b52f27c4d4b714145d130b596d2c2938a3a62464998d91394f5230b49624c49c94726e449352465d856ca09764649d0bb0b113148ca70d60895049ca7251c899692c498ab65e859891a8e6589c9692b24349a84d4f550422449c7798d504272b39624c4bd1232d6565194cc112909691924c50b0c71430c314250c50c6b05b29c56cab41c89887a625ea520952a6b393f09c9ea46494a6a08949c5b89f1862c449ccb2169090d40429c2f44652320e4f88c8bd10244cb31231592f49509b9192044a8b09372f483a2eb093929e50c35d3713e324a390109d0e28ca6a2320ab3d5270ab40424693a6e26e3248095346c4051d1192b653d0b09ba328b84995309330c50a0e908a69670d09352645bd894e4465912da2ee4d4b5953246bc89c9475842dc5bd230c311d2ad6b15351c42c9194b24d210b096e51c4f89b96130c44c934050d3659d))))))
(br 186
(br 153
(br 163
(k 8 14 0x5581fcab31c9f97e1ac21a3593e1aa2f413153c9290d1ec9f0bf0d6858869672dc2ceb993507b14c8195653854c85a9e0ab4845089f14e8386b24c2dc5045384fa424c47b09f18c5cc7f3bc4fc4e498853ca149c27d114344dd1710d40c45d7109ca1a778588c90ed18e4f93717326e31cd509f93e18c5495690b524354f24ebc96d2ca20e888b2a4a5542ad010a90f29884989f1aa484559115646d16924e98917594495572422b224abc9ea126648988c923a8182650d444324d92049b1350ed43445d370bd31ccb)
(br 79
(k 8 17 0x1da898cb26a8b8ef27629c32c5388c9351172222356f07c55449d011dea98ad853a9e2626598e08f26c1e4b31422244983303329c2dc4ea266a845c9b1de29c36453d0126220653d3909b2268889a9394644448089d1941f434a990d1aa285271b22fa204f517f15359d171de44c5050310d1de1361ad1306b50d5711d5f0a695545c8594f2ee29c555070ef2164348f08b89b20eb98a7354a98b61192224e8819073545e849d1108f46517048a029a853c9b20e22e898cb14e6388e8aaa2e29eb884753954426a5ba3240426c8ca622ae4046ca1686849c92a0e3bd5352c19655c8b91e11923c8693165c53c4708f1dc2623649a91953cb994e131272939173bd2311716624e65c0fe8b96642c8c89a1012cc4488ca2e31859a7e05721619d4f06759c8b91e1530b25456711e2ce9f90d1424d50711913b08f54d2726a21a4d90b29cab)
(br 128
(k 6 13 0x498b721686abe5548e886a62565990858b731d851135c41328683b92214e49a6a086a224d52723aa9885a7e0cb31c42c8f4841425b9530c71569790b2a42ee57d271622dca98931114bcb3)
(k 9 16 0x4c85b8a92241022324c94e136588d90a72a61523b9122351d0a710223a31c48d552644c4a113a272478ea07b15c2bc63086aa6272638b32ac2cc1dd3730c1ed5524420e3988f21630c29d232b41365f8b715e1ac4dc5b8f613a31c7707b186479921aa20e57c930ef10d1dc62d532244647a8ef2264c85784996629c5f82c89b4dd1d0ab9852aa4c4595c4b32ccbf1de159555312321b21328ea2626e3bd710ee9b88b966464564ef09344c98a720c74e48ba0e3a83bcaf0479de6189395629c434bf1351193bcb30bd1aa42d131412b224c6c9112328392216226e464839561565e8838ef08f2cc3b98611941c899265689288bae6232272bc9de1deaa86c9392a60fe90a6e2de3544e83ba6e988638b717a1ed133259b07a9190b3434a79430b729c45cef57c55423c5391720e9c97152c5c4aa8770c7186778cb48c2b4838a894f05341c49d5b4e4ab0639262bc5b8a99de0fe23cab28632cc90930b72862aca71968e8962b22f41653121a11746453c8b93f18e2f53126a5688694111322e565315c440c354810a72f45985f9564dc59c9b86aa2632d170a731d1d1134444ec4c56709898e26288a7e18e4085589b26e8193515526226c9aa2e26e5e9920b345c5c4c28bd16e9b86a8b13bc40c939564d430c488a5876ace555170932dc45d31434136498ed0d5314474b70c53bc314aca6a63a72338a590b13f27654cab10b2962fc23c9f95649c20ea592710729e5593769c27065b1e1568384358f2ce9397130c1191b285aa2534a09531274e42aca9a76bb830cc707b21677842cc716630d2711d18624d0d10d4dca991357c4fc5f9271de23a89898aaa2269c96e09332c3f8c709b1de5b87796623c239371311661664e44987b19630c8f0b31fc5b83183396e4dabe16656cab45d7f))))
(br 147
(k 8 16 0x21c27d431592f24e52312313a1eaa98ab0f51312f4a9aa61e45e91924632c888c94849aaa21474fd652c44c42a53b07b28459835c772dc6598a07b3244783d98e26a1426398626a2266396e14217e1444c96e51d0d0598c32dd3716b04da2214c59aa62a6484f516b13f51d7313730cab40418e2fc6326e0bd19631a1a26e23cab0a395b2ac6386310e2dc5315513f2429b91148c27e8894144c142838bd21a11618e47a6e21a65986768869012ca17a35d231254ec4051313b30d0b)
(br 144
(k 8 14 0xf51190b151c162a385893e28e5684dcb135d7914323255450d0d0ab4dcd91952da50c584a19ea76a461521372cc5089b0ab29cd92da3d4d915150c7b4dc811aa2ad4706aa7648c5453746426ea3a625885452507b15f23d3708750c869da1622b2355390a38f66b98a81854c504f526e6c82c5032a624c6ca8e32a11226d591ea76a2e40454c5cc55aa245c2da5655313f24c9cab61561012ac9a83197ea9a8e2a227ea99862a2404a38ab4dc2e630cbb93527c2024fabe2be30c5e96b21c0c64fa8ea1a0e27e2826c82dc589b2a198f08697a498b095315623c538a191d1cc464934ec3bc8398648c2cea191709b4bc3546390d51c4bd9b13b282af84ed5f23c28e53d3148c2c4bf15329e51cab40d0b)
(k 9 17 0x618a08632a2839434944eca3a6a13511127d2544c42c9da62262316a39431714d5231134dc1de859232e254d2f0535193649a8558a38c623c89a821b251d1145c4c449498a8e544246a3a2224a7682c488aa28c85e91326e1ae4989f14e5846ba1a1ae9a85397a51d230b089d44c55a5e26e2324dc585595bc4955b28e8b9b22224d48e8b096e41c5590d26e16e98a0222e4bc3651913b4745452342d3f080a264dc3bd1923a4941ae5e9430539da2f4499474fc51c3d4ed2a449489a6a0b7314888a896277a4609f494619350a926a558930c74748891341c244a38a3a3a3348891926286857c5e8ac90d2dc9a9b21662b29b8d4a1a769310b70b32344c89b962354c545d390bf9114948e82ae85a76534a19370d74d42fe9fab68c8b288c92542c564ed5045054716108b8b142c3a9654fc62a620ab2c49b9410a38ef0b135c5a54f4c421a3585594e26c5fd4f46421a4fa8685885aca2324955b119314504ed09a9112c292864a3225ea08408ab474d952c102928c928e42c44d111592229a8ac91148c44c92a3a10b17a6485e8f24d5311610810b3474ab1aa1569ba3226a27e8e93143551024d5126a2f4d90b15944955b0bd1625393110d26223a53a8e26262823c928c34dca794326a4bc3d523222434ed4e503))))
(br 144
(br 102
(k 8 17 0x4041fc8590a05921449c568d2538a910226e246479290651124650308f11640caa89a1374ec22cb31a41c44488b0e64cc895e4b48b48d22a4f509493e2fe8d893a6e65841c750ab4a5112c44a4859012841625488913e4a42c429d1b40411e568d713e8c90d24c1628089323416413e9da3208d24c8909f11b2c4f51614a4495110538934ec7a9525b8127225012845584495a2023f856962196166b392642cc309f1261264789b0b112626c891331dc2fc584589022ac9ba061262023f85587f42c94942444c9)
(br 54
(k 9 21 0x892821649aaf2162aa88893b4a442d190a1126464c902ac4ed2524e16b53c9db0abca7228e31626d611372c24a4ada4ebe97110724a4dc6350d5043b44dd8513b50c5e50d13728694844a4a12958571654585351a4584411011376149a8998ed19642d2518527c859474942ecbfa3223230e92ab616e21d431474dc2ac4f8b3404a086a8932a64cc918a193342ca74ec1129297a082aa8859250935845f8cb15356c54c43c9355424c99a9e15e778999534044cc6aa322c256c41d5524a3bcc363c1e435449a6628e20ebd891ade24a326c2a665d851c99a4a53ca189ba1e7689ba022d64044084a9769a86aaaa3157313712626e35875125224aa89994e14e859470ed3150356432c224b113b2ac32c579921dc35c14e9da02434658b58cb41c93086b1e1929d94219230c5d88c96219280ae618a29c858b140c42835c892865e817655855a02ac89da521564a4c91292f4410bb21a2b299a22b682769b89994e448751392c48582ac4f9922a4aca021614dc838aa97a94a3a22e48c768c918609f3b4618b132c404770ed21a2e61dc8f1333545588baa64981dd2311754c6595e18d5cc4e4ed2f454c2f52326614748caf1862c2434cb04b1175fc4d88b9962ac3b88591e54c9363c1dc6ad790bcafabf85843b899a32be9355645845650b1daca8559375b442cacaa69d8584a70ab4346b8bfa6e2b642c99aa61795f42ad390ab564aaa8e1dd034c448c24cd52a626e8182a4d50d51d49b88f11224e48cab2ec272355550838bb6341d4a71532255906a9760692acaa94e30d794cc4e44f861ab21569a82ccab24caaa0211e2a6b889a9375644d4a19313125e59508daf2c68acb0a5044e5613b4f5)
(br 198
(k 9 16 0x1554cc9b8b3955494112aaa8216b1b2a8a3228640464ac22aa9481aeaf933464929414ec26e5a4a68a6a4a2021ded69892f2a79296a4a18ef62caf901050a728689ca0e4dc2169db2a276a1ac2129614869371472f6929435046910725e2325853b1712529b8948a8a0e9989486c98632488aaa29e2529784f8c950c48c9b92f55435c4dc6bac29d89d92325e4dc4a4649422828391154413e3245eaa22ce4dd554cc555b435494865c47a062ec2dc2a45743c675234dc14145cbb0c942d191231de4cc3650322eaa840d3713748c3bd0b53c53c2be47a1e4cd0114714154c136a9a7230c3545e8ab22299899a6e0d52f54341d590b9a8e45c23c4353317e2663b8ae03ba4645d334dc4cc8b943053a9e2b6a3a16a9851cb10ad30c1ec5394728422e8193e0ee45ccb0a72f58b1230a8a468682dd2308f30c48cb14dc1952f09991e8b95e28e4dc8b840d4f25e4dca3829d032845eb161de4dc5f95e5584084dcb7284c54c454c5f84da6e1564cc9bae61b23b8ce9122a2b6848d3723635494a8621626ea1864aa24a5611331512bea185cd691292dc558b4929544a0a8e2829b8774342764dd5f1564bd011290d950c50d4126e0d25582ad395cd07474156ac9610a75e49c8498b15a42aa58aa650c50c8389da2e26e9197616150ca595904aac29d8618ab4dc255393642aa8d81449530c588ab4042be50c6909f204ac89da7222e989da10f11b57d3b14351c8183c9890730fe12a3c9b25548ca5e41c54d310ac98611e55a6ea888392322e0ca5645396d27c0792b43aaaa588af95509f5b4bd0589de2b28c94330c2a49c9560a720e4dc791792ac24d19107565514ccf5)
(br 66
(k 9 18 0x768750ed3244cc28507286bc97642c4c4a19da1426485e4bb4655902ec99af228649c16e4d8f2324ed13b42d315a420e55937286448838839ea2acd9169069069224a713720e6c8649191121b2a3ab61370d2af88915b324ed0d90d91a4ac90327613b57d3142d610aca0e21a4dc50d0758529101055a0221a7684d9b250c690658f64643a9994c54d10711726e2dc43d430af32456d273b44bc4ecad976bc8a98768c6a389882ed2714729d594cc1313b4ac8c940c838c315929a998819422f50b0a193b28e1869b8811332ad5918b10b41c2dcf5584a09b2928598a71261072ec2ed370838e623cd956451c24e3a8a71269985b9b27a833a24d07246ac8aca229485b85bab23d43d4930c927d011014c5550ab0ab21a49855a4644427c9b8104509765589d9074055909f21621a5344056129e13ea1855a6e209da20e3641fc6ca6e464c310110b41c50855a6e64824c599b213ebc9330ea1924489394e14e858878c93b432459a02232324869372ac5504fac217628676986186998505332b655855a027a8324a993b4044cc2b50b13b4047508126e5642b827cc90f26389194e76a62b6841c4da5225253898a660ae1cc559590bd1964ed292824482dca713621a4f84da52126a085ba9a26e559b21121b28393142c12a2345b89f4cc31c41cab18c29d4308d2cc11626cb710e2344f8c92b241c730b721641c934051d)
(br 30
(k 8 14 0x26217aa18a1a9a11e25440a7612f18a4a8ad0f522450d0754421c358770a71a491a7e2a623c4387a912204204bd0870872b46910118a3b9521541d46282c4c90c91072c4d92224a83a8d21625e824c648ae42c2866c8c957c1a4bb0551ea565070d909b42d1d2040e27690b0f55448095a13642c2045e8964743b912398b11da4047a8715b420e7a9120f5225590b69123d4388ed10457d310bd08957c690f50d2104838ea137286949510bd42c80875474162548893148b)
(k 9 16 0x9310e1523885686923c4a41dcd90af17e26c404771a42a56d2342ac5e89f2060ba549120692241a4870298f62248d103112358448ee11e24c3d8e214222427cab18e3a8b616d114268690a12f42a46c82383b2241c4ed15a2e829c690ab224750751591262f4691372028e8508f6152b691a458a189317a2be34894a3a23a23aa394f1235644752f0ad30c2256d32c564929072da888658a14c41da3a83a95a174f51fc1629881eca11740ea3d882224a913624a4f90111e468888989421c81dd590f61d46915a0d22c4a71371591b22252521a5e841d830b129c4a4bd474186468948ed05d564a10d92c48889b90723a5eada14224c5387693e15a5888d8c72f46a9ea3c85e85e84792a588c90891072549493e17a3488f57ca735c4a4b30a74742c8589922ac4a4269070ee4f90214e23c750751661664a49f2342042245993e1264685883b9665e85992a09f23a588ed2023249b09b1231b2498598954ec888bd2dc2cc7683a8b32c4584bd29c790a19924a46b91d18a2522b658a7209f3646baf211a22427c751927688d92f40411e9d8bd42c6a8bd35c204c91122544682ccd71d408257c7911e4a48e88ca7e4f85ea6e1563248ea0e12a80aa239821c398808feaf843d0124c18680a0e0b7192af861a0e6c82dc4fabe538b09590820e68393129a8581d4d5314a10c913e20e24650cef26e9484f83d8868ab27c8911a2f431a8e14e11a8e8a193f2764bc9193e0389aa4988f1126b850992a886c89f03c9aea392a11b255012bc55))))))
(br 156
(br 102
(k 7 11 0x1371560b7134245512ca0ee2dc538ef1d40b743493225331de648ab0fe32c0a9224ef4ec888934a41272acb30891268688990d2dd010931124ecc51270931651b53f1072324c49ba2e1234fc8b89b9965485986294745ca19375c41cc8d8ab2329a8549293bcb1)
(br 54
(br 122
(k 7 10 0x93923093156a38b713e2466a8ab4d457d6530a2caa99032ac9a94e156ac84d493555330ef11324ea98ab0b31524fcd50558ea9a9761560a3a4e5595531c9f9354042ac2ac4d93e2868185398e2369a84891b2cc2ac4fa4e4791b16e21c5949311b4bc50d232a4ed)
(k 9 19 0x4441fc44c9b1473bccc8c51521862ad0d5f4ad87694729e5ccad8a3afa92892a82206206b08bca229e851cb112609615b49d1112655b0a11e1424d82c49b246238af9ae2464fc618a997a45d270b1315651531272f46842659115f31ebe82257d5cc355895546354113b1da2324997317318644c49a1a4d456cbd5844cc4d48692622e23649a7a26a5eae22e2296b0829c76a7a51cadaf617a434a0889ae25558d40c232bea2220626c6291912554c2329b8c4a0e8b8818c51266388ca4e28662462a7612724a4497ab2840c6657d2ac349252322c4ab1325058505588f5946393e434aa8a3923126b087793d20261857d112062be8688698a4ec435273b41565d9271da5eb524882f476a0e3148985cd33554c71333bc0ab41cc759451c9d8ada229f8b393f4f42ad3549c1434fc6155349c555330bd166879350a9ad627d134a4818315372aa17629d4319644d230ed0ed08f2ed3d26e18e6291345c284164628778c5284690721da2dc8b8f2069284bd06918a0e45e8cc9da4685e8a193e0b72f46aace2464f44ed2926677971224286768c540c2ad350ab0ab1a4478209aa54a4aac8634bc81a58d2ed251621591711d58d1472c42ac3bc51d032c451c930ef2ed7911728e2c56f5f431c9f851cb140c29c7f22e1361ae32d172ec29c5d93324d650910a12dc348349652c4c50be95680859464a6631422cb10a94055509192209b24517222122938bd21a76844d531921363bcab0c3156598b70ab2a424c5597a2a616b23c2ad532ec628b11da8b82a49322e25e45c8c9561425b8999921666198e9ea6224628ea990314722e0ab4f55321a2ccbb08da7a4348c92618e2a65e8b321a948b115f11732e988aba4e0895c50d0abaca8c9434cd1d))
(br 198
(k 9 19 0x15f15f29c9b91308ea6e0b314e879234f429d072622e655c9ba265e841c918c30d727c598a72f5430ab26c29cc509106194714f2ac9146c878ba41c55843c5d2642251b0ab1a42ac7104fa8e2dc4997a1612647905ea8e488a392a28e99a3a0952dd131134c50d0bd05397a34832b5209517a8ea1a21a988329231567a9521774348886c92a1665e8a68534695cc5e8af99667425454aca20e465116a423248a761192451310715f4dd590b88bd21a2ac5993d36424d470cb0bd1969b9134cd1d1470b7314548a988f4f4465334c51709493b54c4f53328644c918ac850ae62c24a53b044a5245c918b12f5a91a921a8882ed332264948c85da1a48c48ca71624885f8a113623c548b10a117a4a875123156538c54c444c9e9470bd4ccf53bc15a132478a108f164364998c514e4a84f8a72f40d25895251d530648ed45ca392f0ed0a926c538f61624cc769869b82c89ba321264d8768b12a47781151929c29cbd2ac2bc4648e91324c464b13546a43651d262156538c509baa65acbb95f28e2a4ed43503)
(k 9 19 0x27c4d8ab0b22ec6ca4a0c54957115349c615290692f4a105597a448938bd22e48c9903b91a9a814287a524949182c98a224a90ab26e594b0929091a4e15c224589de2644f55f05d2a43bc7518a34b5221a142628b89622b42c4754c42f46a8c71292a2b88ab1471644f41769eaca3142f5292a451cb8846aa286a3a27a17a448991851323a87695a4d4549ea1176146a82ac769252350d0559121dc5097a0b34345382e8b32ad3515a166166638ea488508bd494478930d51562284792a48c364628ed45c26e4a97a1072f49e8b34a42863bd252249aab230a11b24e9e89f24a66c6a9420bd2469e8b72549a9ea28e28425464aa22fa808ed27a98826c4f8891a4b1079039114928d91da2be1124d4af1a48d10d10d5c429c5917a2c51d0291922c4314d50ab4d4928590b11b251c28458a7a5e845cb326a2f4ed244550a917a0ed2a4628bd1a43a8b115a0d2434891272540e62ac6a92956455095095174388754c43b46145d0548893b4ad0bd2543a8d53d44a42c8538d91743482e8e212924ca905b9322a4c51621d51d0c51353b44d44d43a9b25c4588c554cc58398ab2f45c45ea6e1561b22ccbd5846a8a384d9da1da62901434354952443d))))
(br 180
(br 102
(k 8 14 0x22e1155311e4f952988a9a024748c89fa52040aa6c2a220b32748c89f14e20e94a6a2162022b22a5190a950488935274102779354a4b70b715322258840c9b42c23d0109f152949920a9a6a41d332164044d52930c2261262148c88ea021022324cc854a5570791314749288ba8217e53c87a52b283c881444b71291a42dc10a5ba524d48c85ba224ca1a27e17e8689394e14e8188191e266222809291274bcb30b324a2b447859a328b84fc23d0d27c5491741cab)
(br 78
(k 9 15 0x24e3bc12683a6a09326650d29434505130d92824ed251350b24351109392513345c8984fa1aa0892ac228222693886a9e3bd4d0b2a2e9eb5227a2a4ca90d4044944fc44c9f1dc9d90724a8b83b89331d41141434435010ab1628c82ac3f8b22344d8ef0bb46480a221612aa6c8c92ae1dc1dd412229a9222824448084d51743c8c93f0808c742c8993513b3bc598598ef43d2905fa525043652522e4444051911720e558ef4cc55c2082cc692865f53b1293641c46c9350bb50480aa616e3b8949964442cc9995693ab22e622630d0f1734fc42cbf0c3226286b28a191355c5951104d90f45c858aba264989a91127e9dabe2be52cab94313f2ae9789789ea2e54cb291149c8588ba1ec58594a997349c49d6717d4fc9d82cd672262be464cb45c1471925faca8589d8bf3bd330933153113122213f21e2c887a620b22dc3bcab49d9908b9131412b2928b21328cb0a2a205943ca5a62b880ca55d174c44c51924a5481668d91322e6c8939131a450caaa661552a687ab20b345d3115526428e3493344435d194d4f5)
(br 198
(k 8 18 0x87a4a17a94931266266494a08d717a4a42cc8112a8d8a193111d1195dca394f46c9491308892283aa21512248ea82282349550b2a1698a6628e54ca1a1e2ae21ea193326292a1a1251334f51913d56452c23d0b504878465331da42d3115f46d1712f15344c8b85e93b42c4ec4ec6908ba76988618ee13b27ca38b713145caf11728eb989497a3d5330a7444276a794b29a4f4a394343cef06ca7a4341d43b54118a92892a2227a4951911d24a4342ac8e88b9aa8c9534cc3241629994712642c474a754c8c82c4812a44cc5f8a712553c778589525588588517a216618ed4342c4c54c503)
(k 9 17 0x9295928e24a9d892a5e4f41628da6a0c91c56111d0930c52c47102f8d223c991021d41de5e85e952434894a44fca39592761229a848a4a4a5110450b11aa408ad11b1ea5649502ea3a5490d26a8c82a42c8891229f89792a27eb890d40430c6481749f2041d4d50c92542bc4a43aa3a5583a83aa6a354b10ab095354a90a9abe31c57d8b2b4254254b1315310ef1664d45e8498949522cc2f53522e8d82f51b26ab085682c8b317a6c859a22404475292ac0d2228388ea2341d45923c0349529488a4647a903222164474bd35428eb68a6a7e4d4445251a91a44a4a392547424531434250999251b2888a182ed0d21e2a56d1665c4565554a426649d0d27a18e2aca92b2808559594641a95954121a24a434aca2222224e76853d27364aca9a127236a08c94f449d0113d4a425292961125504889016546913329e50c8d8b2a1a44c1114cd0d534aa84086cab20811662f5271de88a4a1de1268b9591922553d10d1568084089921a8c92227a12a15654855902055a7a4998e8c95521a51cb0859d6d2c244c9290d50417e51d5518e5844fcab2a626686a0220e27e5045fd33296868cb4a51d09e86ca3a46c5652514d24a88b3212a8088eae212a8c89e9527a816e89abe3bc5d8ae3b444d5f21629c57cb315f1766185d956938af8ef2bc51c51caf21681842d0347415c45c62d273b445c7695e29c40d470bb47449d2905ba26808a18bd31e316475032768585b5011532261d4a1afa2ae2f53d1435942dc7697eafa7e16e30c2ccef13d21a5d90121640c1669ea2e878868ab1262e68b89d84995f45d3d0ef2a6bc855827d5f45c4456d2862dc16e3c947434ed0b724e2fd2915321a80827c51d0d49c498b71de538a78558a740c29cbd14f2fc50ca38a7a4e45d6542d334c485))))
(br 168
(br 102
(k 6 11 0x4a5332e248c5592927d3f1252e21928ca060c9132229de09b27cc91568191125212640c445591669f89d8f52527790211d28e55827cab4a44043b84491323648c3b91124cb74343245e49925256535)
(br 78
(k 8 13 0x8193516613525440889925032abe8796620e4f9b23bc44477a5224e43c592cc8112a4949f13f5c427cb889ba1e51d0311110f4f4445193bc4949e8c92029aab24340e43645109f2041865992a0d94948c911088aa62ca062321322c8c93bc19449c88861a4a48c499b22242ad194341942acbf2c2164c48ac9321dc64a6a488648ef08119281864ab2096cc85093d232324590ab434204b2a524d53109a9130a746c2ad272cc24a8791340c16640d255647784f4d92544bc9384fa062fa2053f0c3165190d5224f5)
(k 9 18 0x15a61438971082434232564d91592368892a4d42521dc44ada494bd1191291b2868b318a1d4388b1103224365710772f51d08d83a9626c8399022248885658523a8c8bd3d42044a84aac22a69a86c9352329b82ea1a3540711dc449b25e9220414a45646c919079055ab2c288208d564bd114142ac8b21b22525ea3a4d41043643ba3a2521348917a2850d08ca1a0ee4dcbd11e354b89352441d45e88da6a7a84a2521d427cc91622b43c8408b26645089526a9889e9852f4c89b21cc4a523192126988892220559661ae4a857ace6c90104a9b223488af2324949314d424e4d488aa62f464889041136225292324f891851c912329382ac8113e9488c92950c286494d923228694a3a4d4205314342529d8af0b1095324ac83c94e888891591127a8435114642c49497a7784f8aca2216424c889024d44a8b312943414248c5793e24a888b363c24cc49115cc3bc989851422224a9354ec2324a9ea2b22c29497a9f8ac848d37364448c92261b2315251591929889e9132864c486a3a1ae1563551d26e3251940c5509318624632443d3726212689861a860d724cb32f40fe538559664c48b0811321162f4a98999292051d1331dc59453cbd15646531043d295b4a111912326e6c922102264464914450d10d0bb46464844c6caa62244c8c92f4951311291131192fe23283ada998a997f50c3648c9220814a48ca62868879332cc9f13b21a0895b49893d2825e85eae618a2f49189194e3b89484c97a2664c50d192508989ea14e4f49d92f1192c5113bc5044c9250b12241374f5231254bca09111532268e90d364444c911d14f3253104cc81354868b395621a3554f0ad4dd1940d8d)))
(k 9 16 0x1474c48091910b50454c61a520c545c51c5fd313bc88ade0c34a481a1a18a5e42828696142c45d5911d3241deb0a3231e54c30d0d1969488692944454d0152c2f28691922e8d891827d3126e2dc559592a43bc98af21315651110d404614be9594642061dc55d174c48891932443443453cb728e41c9f15216e2aa51d3b142324ef4a53309a88ca6e14e5588f1114345652952c4f4868a69594d52709493e156598bd166408650c323c18c479564a54b08108f16c2ccab26e4a56f09ba9a49449d2943429c50895049a3a598aaa1a8d847517093ab242d5312716e88892a1a2a680826c9f4a445d194cc8993727ab88b09021668088eab210258519119254948ac859a824a4bd1292aa86a7e4289291125226e8b90d11714144cac89aa6e1594f523141494435291614644d4929192027aa7e32a4d4245412c24048c92913d2264dc94b5228624a9a94122248c94ab224a22ea09193d54b03b88113d5c44a9355642dc5e5354444d5012329983a966194318439ea9a8590ee09f26a5990213e4d43baa609f2cc951411654649ea2e1225844d59543527274564282464ac91d40c8b92955c2a64dca1a1e86823aa0a2e4f411945cb34bc4a8bd2460b2a325c5174dc5048e95923223c9ba0643427c57c869662f4aca52a58499172e22825e8952ce4351b634d9)))))))
(br 108
(br 159
(br 102
(k 9 15 0x5f85994a1025b8618b30b70ab2945513c29427cab09f2dcc9024cb31112924f9620772dc2dc9f2642dcc91421c624c4d94a09b16e4f90129c2cc4f93530c7904d8ab27c409350a713e30c5596940c29414e24d1b2ac23c4949b94a2ad170328ee15cc32cc2fc598a70c327d0d24423c6183b89f2dc5f8ab13629c13e404b704f9ae408a18c623c538bf1868684f8ab1862fc5387740c18645c910aaa4e2e28b93e0b1141204b714a226499ae12627d0110113e559664e81231f4409c64f8859925cc818afa864f8931ac27c9b14e294204498bf13e21c1aca72dc21c328bf07126c5095620214a2ac910fa599520a717344cb70472cc44c4d8d720e23c53abe1132cc44c504b32dca511316617c508a711e1c641c5093e5885882c96e44d2305ba2e48d370a091314342c28e5489d48cb70b721c48ca72fc23c1dc8b86b0ae2aa81a6e0be9190717e6184651720615346c5b9172cc91843a162841a4a72ac8b)
(br 78
(k 8 19 0x4444c871021ca92dc2825b96616e2585ba22808b1010a5594e8689b152a382ad031322cc910b32829391315621c2cc8b28624c918a08b345cb714e2825285b95e16e45c9190312a589ae0b324421a5b9ae1270ee5ba026285992327c17e1c68b87192327c2324f9372cd7112512743497886a3613e41d1109148d5530c40c4f445c4fa4a4442fd352441564889f0479225892a04893e4d44aaa2156408a49622842148cae213e8084784792a22d1160c0ee428691011f4588812a421645d693125644049294923244575123232675451111374d4465230a94a58155cc9)
(br 186
(k 9 19 0x10a5991304c9661323ba2e1269189191221a468598ab28419c1ac3e9261dc242a19331264441711e48907d12320e3188e21a498468d67193e11d12612618c9f38c8996e06b1268e84991d19c44448d2127ca703893e0d2214a72ac24c8b84e4a092f19cb711727ca19664949b888a2648cb708d2bc26e5b8f208d24c558e25b429c4687108b1dd3502cc714d491055a4640c22c1dcaf44c46c6a50d1e454d37544a19ae5e81f4bd0a741c9b85e966464b102cc8890a4c86543bb2e5248b058838a424588523408b2dc474ab1644754708715623c348990ca8095216624621c85952488548859132dc16e31a4610d1ae459561161ae5590e2869797a5f85589b8f5232b884f94216624a48850891222868284e320e14a4793eaa82fd1b1562322dc558af4dc50c56d372064788b8b707748ce30bd14a83a7214a13e21a4c8a5162718ab0771169b8434af1565f8a19192cd1d30c2f414a408bd2dc404b305994a48848824d392ccaa98614a05710e52853926285391392f4294d7137236434b70b722648c92aaa24aa3852a024585285e90d24c4388696e14a3b85e96602f54124445d591429c88dafe1c6b898657822e5994a5498a16e2a64d8a993e2ae2a627c61a0e24a30d170a944c8f055cb7204528bd5842465785b97e1524d8c30bf15e5ea360b71dc5784cd1723c4da6e09291952c3588f06311c18d2327c30c770a926c0fa2149f1262845489b2dc09f48d9526e54c3b89b22c2dcbf38c1642049b14226e1c68b91e24624cd72acc9)
(br 66
(k 9 17 0xa513e5c45f89b14e17e35cab0598b229a554992dc4a88e9521912c24885490b524224244bf15616e59a8228294835d3d24a8897a13e2dc30cb3284050a869190727c4083e8a70e327c5597a13e294564a145c24e4f9661022f4951525d88893d24a554585592924a424ab09292045088ea026481565497e4742587d1ae5b96d0912a452494a165e8a105397a42c4d8a91665289185385397a27cb709f26c5491915324644d0b2ec1c61dca90a92fc859191362524649f32442c5b90717e2f44a8b323261b0217e17e35cab0e31022645650d2dc204bb12a2b225249581052a52555612e22aa88892a825e85e8ab0bf0b74048b2a4494205292e22528884fa0264ad210727c6b8448d72dc808a10a12e2404528808ab2a42acbd3245c46b86bac2404a704a444d412dcbd13e4045096621a474264d710d4042f495034a02548584b7324bf1490a117a525610a48a4a1a508b08bf20e408ce123284548bd4a48c849c9f14a2a486a0213e2f5412ec2525249f1713248c8648254a12ecb89555848e85e937504c3514077284b712a12a27cab14e1865982cc630d621c41c932f429c3244d96e2466b8b30a519261a361522542a4c92fc5d8284b704094224c204a51661264a9761422cc5298610b1dc5b8a710e16638c932f47904f8ab14e2a44da3a51c5987516e4042f4d70a92fc2a4618bf16e26cc922d21)
(k 8 16 0x5385f8908716251d0bf2641744ca0253409b38c9f04d93e4784096e12a2044395612a4999217e41c17a5585e95210212cb70bf2c45284c83394a61a3a28e14a5b8b21292f4239072f4e314e284478ab16226c5b93e13e2ac2f4b30ab2545284f51b2862ca8996e284d708997e42c4f88d9568085b880899232ca8b88e22264658929a5842c4a192a252b489b97a202a98475894f4c922c12a4386b13623c2a47707723450841d2121a252509492323e88c852a26a083b857d070a94352110d18b20e50aa22b220ea894919c1dc41d21184a081c6528a49928083e90160430241ca1204948b995b2162ac91a4214a2cc41ca9107205416745d0a111a042448528d22262cc919021c60812925088f45c49d0d0a52cc27c9511714327cc919c0ee27c4912319cbd0bd0951021dca514230ac208141c59901081242a1826c8143422e42ca90859024aa322861028390e2164cc9b8ee1c64dd23534bb)))))
(br 141
(br 134
(k 8 18 0x29e4ccad89396645c2cd370bf51c09c8ee808a28cd23a22d510cd4449910a2022022056722e24645899a222863193a14515488981080a3a1f49918a4688e9660894044288091a26440952284b708e95527251cb70b74d49314f0d71164ca8a5b89516624c558af08d13528a40b0228e35ca88930baa3a51d5521e908a19492664d43881f5755457106ba8eb085f8d744426e51c8b95e2cc214ab24453c29d530ab45c2ad470ab1522644696e0e22ac90971515392f451c25488853a8a222599210534e4838539125e88b9967680ce26e3b97a26a4c89d1265783b83ba6e0ee938932cc1dca10b31372fcab13717e2cc4e8a12dcc3)
(br 144
(k 9 24 0x29c222a896220e528ab17a29e51c4a962254528930813156708132461832c9518c1625f8c5186a98ab1671c641cbd0c316e8b85394112626c508eec68284752cc2042046b94a2c41ae589962546185b8a11860ea474932cc2ccbd0b13247905597a2344789b12612335c951171865995e18621626c599392945b8508752c44e44998a22264850c51d2926a4dc2dcd70c549464911544c38aa23a4e44dcd724a324bd16112350c50d3b28228e5054d13b282928505254dc155704a994a20246862b524647aa72444494948c4a764dc4ec659231234dd6108ca76a694106111a254504c508d284284c90a52c5390358d22c29a2045e925222a886189c9621624088919212a628aa97ac687a16e2cc58826c529ae40829cd71265e85099210208d314b71661965885998612335cbd1923c83b8a714223c4d8930932ccaf04b0589366485b98a2cc538538d72f454c5889297a55848d4304741c0f22ca6e324498a9a02528588c911a50916ba8a494d0690ba2fa139325491495347d0212342ad250e2c082e8c90ca2345282fd5326e45c4b0658bf1648e8bd07b3248b04b04588f1f4c903e9925288d0ca14a324469551644f5d42daa687a548294771362ac2225888794a2344990229c23c448a18ab11e4685b92623a234b109b3242cc3b887294a90a90b7404508468a12ac3a83a96216e2acc91ae04741c5589326e494a522ccd02a65597e2c46595208f2a4499662042c4d71012542a4a99921925e86182c89ba0e26e80a3a05b9522ac508a516430d0117a20241c4daa69c85b89b97a6b88c992458294a9162254a38528809522c4508960b723a548b222e11e224558a126e2945e8c254cc90c917a2fc45cb335c7f51407526c6b83b9665b8a11961661665b8ab1426185597e2540b74049197e474a910714149443d370a3a6e54cb694129241d1d2f42845289517a0fa196259521862fd5332485)
(k 9 17 0x938a71ae0a1a1e53841caf0918f6538ab2fc2ac314a708b50cd7055aea50429c85494494a19661268997a0ee44c838a70932cc8095214e1025ac9197e2bc498499963144e457c254c529c4c85888e902244a908b0c61523d95e14e35cab1265e84bc539372acaf8499625982ac4c8951422e85992626e9190730c2fc12317c478439361acbf20e246658439562469b95264a922260b20e359ca914750c22d552fc2fca718a0ab2fc1cc559926b8ba8914bcaf90f44cb996110f4f459d370a75244dd2312350caa889889ac2554a49254e4bd0770af90e51c2bd2f03596249850cb115e6192a6588789c96e08b0fe879862ac2dd5508793930c4dcab2444bc459ae59a6a2a62be9b96118156c56ca9a4a14a4486ba0e23c12662a8e126162648509861ae5e85891d1222f46b96616635cab5245045cca095f2c2598a395335c4dc8f0afa6e2a4cb05998a4f5490a08b74dce313728e166a9a4a26e83a721564d42ccb744517)))
(br 168
(br 129
(br 78
(k 6 12 0x4d48891921a4443ba3229c859372aa51c86a6606497e9b87713729c4dcd710f1ae9ea4610e24d1305f8b3292434c313e2ad25)
(k 9 19 0x6728419cb114a31419cbd0e314e2cc2f4a993e166868d711151cb088f26e3c87190d2264d49e9190c349491861a6e28e4dcab22c23a5e85599231458891a6e08f35c435471674bc30d3710c38ca989ca6e528a30f42e207938c9b8b32f430c8f1561371f5490b317e31488a1a1669a82f5250c918aa48592324d48b094910c306baa64444bc5f9c623248c38a6e5889e93721a2a68991d2f430c9294210217e55ca385197a718929566484085e926284284c9139294c5154246c48a1a3a3124b861a9a286464899922fe5542f4d728eb086491928e44c4ed1d22d4503f93232447486b125344444c88e9921025290d18a2864dcbd12f15335ca3861a6e2187a28c4dc8e89ba464585884599214a6290d10d1166184f52f21a17e9b9132f49111d2724dc435232320d74f49ba9a192b0858a222be48c8c88ca9a17a2c51d1373143245e8c5584435111fc4848689ea462729b91306492a8c88ca224582ad232c242c9790d22244c15664a324882b91d07b10262a4a2ab1a24a4dc86911226464484a18619ea2a69288ea5e4dc889130b1464310a729650c8982ad234dc32d471430ab47444d372aa51c4fa5e1254bc8994324629c50d470c908d30d3715459c898ab13e52ca192309709727cb3a9e29c50c919ae1862ad370cb51c311fc17a4f95714e286bf9391394dc29d471ae089294c90bf15638d1d11327c648bf17aab97f2be162a7843aee0c930c55a6e081294508448a53247714e1626b8628a193738d47154a330c9194f28a4e435d3528e2469d90b0aaa468691d13b26ea1911061a6e928648b10b14dd192264584f84f91d29c38ca514217a6b8cb05298a6488c8bd2c421a4f96630c51c0ee6189917a26cc94dc795d42768c94f055a32998a79534941662ac4f9554952f0a5192a187aa8e25e89861a1a232156929234dccd))
(br 134
(k 9 20 0x23a48c9989397609293a5fa16099aea1ae31835d752864f88e956919130a349c2ea5587193e858448919221e82668588891d48c7d1562a82054326e1229c88963448cb0a8a5e848c51c99a524e48797a49814e2bc3d0d724e4f891aea1ae8597a27448c45897514126a98c52cc6589190b0ab51449c999451ecbf19a4c85389309121649cab11a14548c488ab2644f85e95e2842465799621e5982847d11a17a488952eced15713e918b32ce5cd2725228a9a95f08d13249d370bb4e4514a1ab628635cc192352c0bb49d430b34e49aad628a0d727d2704da4ea18a29c611a9ba8e0bd4744c89d13913aac8b343c13e7193714523a13a66a4e2cd3303d92366c48cafb1224e4dc9493324ab282653324a4e491a3a8984cc4f86b8bf13c1dd5726424e6b93a28e28a6b838a3a28e5f97a24651c8b1428596e0b715350c535372468795f26614331e518a11560c64e86595b27c12227c7d0e21dc13a4889513e3f83b94259a4e42c1429991d05daeea189993e43c28c4f85189f2ed2741cc3)
(k 9 17 0x8992954c24ca48c31562dd2f29e2a6a1897a7612f43d372660bb27c254c349c4e427291961156505372b60934e44e4d71434a4a089ca5e4dd130c4a1e2729191123a4cd3d0891222052517326e26eb095b28644d75045a1e21e204c50bb94f5d47f0baa462a90b5241668993d26e166524992c249d45071a1e2222268e9271130f2205251135d4a2aa6b397a24624649ccb1372a642c19227452a5e8985f8c30bf2ad2728a2aa9192a13e25e8984e93d29253c9293748c2dca28ee6b86b86b92a44c8109522c43c9389e94926e2ea929ae55435d452f438cb093712a62827c9d95343ca29290c34949983294126e0b73d52f2a68988095659a6a2860c922c4a8a29762f53713729c8e843853a6ea3828e238a729e7187727c5141024aa6e2f43b9ae1561eab08c4a022be9ba3251caa9432022528e8fe0fea69111530b328c62c9f17a9284095319230c5e9290b74dc7904098d58423c79222534102c68ab26e1e52514d514bb49c0794949bb4a1c4888aaaea99825c9f07196e30c5d8bf404324811331dc4048b0b128a5d54906b8712c44aa32102284668a50a122d250ba8fa29e51c4b8d750cbd42c38c1e58d0b13d49b81023c94a5652514d08f102b08325534942c45e9c64a49b8a98a99161622f4e32524dda51550f08114a1922ec4a44cd5327c196ba94d51cb11531dc2825893722c266504a28a527c9393730c30ca29371374cc9541d21)))
(br 195
(br 144
(k 9 16 0x29c1cc55937294468648b728427c50d2325e4dc2945f8c5192408b31372f48385589f0a535c5988f45c7f13713748c48c9dabe0c9205470810ee4dc59a5e18a4344fa1613e5e90728c29426e5b9ae16e5085989b8e61669488f1c621e5898628c9520e1f4448b71020aa96e718812524f88f1362c4c90a50b094a40852992192618154a314e4a8618b72ccc50c90b312f16d1035649191d50ca49c64f830d4341c25c64a6e21a4dc50c9bac224cd72f47914f28e21ea192529a2fa24aa9a761ae4042ad490c5565371374d451c2a6a08538cb58448d2950c554a0a4a23229a929594ec5b4ac9554dd8d1231254ec48d470a750c45d3717928e8182fd432c24950b11741ccd14710750491829d230bf1ae8590310b41d4311d292292475532529d8648bd14a29ca385715614e918b74dc850538cb48c14748d43292a794127627651cb38a9947276a195f40c282618b71569b89b94141c2acb09531254d43246ba6e8baea23a45c6b88b9922be808a98a18a130ca7a0e22e48d375148b0a70cea86246a4a524949a861a824ec192318719862ad370771962cc4dc8f45c48ca19374bcaf)
(br 129
(k 7 13 0x1221e4888338b15244589a864a9219256525097a4a4f56113525e4f51123a19211e58a3229248c2f5252c226a4bd110c34647909d25e51d4152ca0a4a2828e92334a2464949d09d1928c89296944445ca1a921862c47913d2764dc9a89a8c54943249ba32c0892a4a5053b22251c89892a2e474918a49134bc325375d5570a9a7a4642f4e315618618c559194dd15)
(k 9 18 0x2262dc634343b86193527c2029a9522cc252c697a26ab382cd1320e42c97aa61535849a91920224688b4a0c94bd490c904e9928c91d13726ab889a91d5645854909d15654c47a828b822e2828988ca6e249292741ae4ea4611313548c48ca3a521c69d88ba6e41c4350b2744308ba6e42c465130d74944351d2520d72748b84ea1a91b4a26e2a45990d21448ca490d28e16e46537092a269a8f2c089289191123a5e8b317126e51d0d12310b4348993710b404a3a6a1ae1265851921a2e2494b320e1ae8995b1594dca3a2eba89792323208127cd71232821c644c83a525e88c91359c2c46242a5432be91935232a486b8b72cc29e9a93720e44c48d194344649189194226a167474599234648993d2c44f571135232b088c8bfb42585370b8a6a4f48e85ea6eac889865a3a51c294bb11ea0a2ea2850850a8a45c538a50b7246434a190210d30ca193e04fa8686886a8a59886858a8a4a8a291122e5e82ed4514e27c918809669a86b859859a022042cc772d22024fa6a2262cd1709f135404a90c314528eb082dd451452ad010c3232488a38bf4450d27423c8989497a2544f8a99012cc48c8890116628e5e85b89f50d0d0b099614e9b82744cb3259a6a3ca4e26e4348b89a9a91270b74345bd3556413e9a859a5e808b8a5226a8893a1712c226e86a5244424a88a2ec689294913d474868a993b4a42269484ea922c488a6ab4845c9b89d9664347909297a1169a84593743422d1755c3385252928e4944a53b26e42b02878a485252926e2dc57850caf16e718a99662acbd12308797a42d535c42cc771231495d4166a48f2408524bd24eb385252324e4a8a98a08a98e328a49d072f49f0599620ce4c88992e29c2f449cb31624a84a8b31325589484aa4657851494a324fa6a282166ac89b9c626ead8a98b0a7aa48a98b32bc2bd0745d15)))
(br 186
(br 139
(k 9 15 0x5588b4dc38d0d062996838558c515b1194dc7198651c5e861aae28e8a922186142434cb11216e1f4508a397a32ce31195142853b2824857f0a932c6b0e31963b82c4cd0999626591e1494cca595311956cbf84897f2a68693b24a5993e16614a3f8b107531418a599220fa1225997a15338c86848d6f28e9b9072264585e88c96231417a31491142598459132dc30c5b9563384cc5dd4b4346582666198a4645ba6e21a23d1315657a7228a2ac59ce308d16e16e598a94dc122668b11028c82bd4144c464549961225c4aca1a8e88989aac223227455ace232ad858a9209d32c90a4a24a4cc8991e13e4645b89d94525c31523121162a484cc8f2ac2dd1314271823caf12e0e323a3b96e16e5fc8a95b30c2bd5304b2a655a6e29213e908bd10213a54a0e6484d5490ab4dc8c9230ab1254ec24d2f26e24a9188c8b89411dd3552c26e5e8c523223244d71119524515350bba9654d0d4e451ca4a2a13e2c4529530b74dc478459532ac54caf484d7)
(k 9 17 0x9293514b2f44d451d254345252f10d51417a99a3a4541e42143c8a5324204c51522865e8a1825d43494a08a3a7657c8b48432429292939057a7252455a6e444bd14922a514811370285374e4a7a924584e429d252f4658d727c18ab88b094526e6b9394d458451ca98a7ade19550d772aa14716ea1a5e718a39195241644f8a99ae7a82dc7715e1025085e8b70ee53835c6490214e4594611610a649529ba421730d753d350aaaaea186babe51c28537048937524a3a664442f414ea193e13e14e32d4351c3a8d74850d48c49450ca2861a668691d13b071a769c9370914cc286a4a2a444bd0718934e41432f53927c858a18a5162a084f84fa16998529332a6266ad94530c2f53748507088a5e4949b88b1022724dca90b315f2dc6484e49317a6b8404b74dc4e4649529a857d1d2664e48595324686a260a54dc558811d4ab94621429d470850e30bf204a30a34dc4dcab3242c45e8a50ee29d1d0bd1372c4d7055aae1662f48508f1ae51850ce34bc4354727c30c918324c30a122a55a6e4744bc2c8bd21ca38a393e0bd27ca708c9622f48693735c7f0c91394742329ba462329a82ad3b24650c50537142928a18648558ea9b91d14f27c32c5e8c951c2f49b9ae909162c22f454c649023d4898a193509f4ec978a1a8e474e30b146417a99a1a05299261a6e3c828a8c91357c5152f12f38c2f50d0c92ac46430d232764bc4ecab4dc23a7190d51c67088a4a48c4d54528e2469b8899114bc30caa88c9ae51c464928b122264aae0b127c46571119444a08a0aaa51d3327503))
(br 204
(br 78
(k 8 14 0x26e8c88ba5e48ca38a3a522924d48b9921354bd014bc9191935d1712f5544d5470a093e6188b92212550429d35222434b70a5117244c52022064bc40d23119246494a90911111dd1725264a962862929a91113d4a4284949491325848089a92520e5651152c49450d912e240426e8b923089a6a9793d58426aaca9a4456f43c4644a44f89129aaa8aaa4a444564465112aa14127c855c42dc2249f1352fd471190b74440d688a6a1422c420499524c9113405330c313e2020f2245610bdac2ac889a82534585250b3445351251964f46b81ecd744d170811172cc2cca913eb38b08990c32842c21dc99099564265354044051143527)
(k 9 19 0x4f420ea29434a49b925123055a8a9b92552449569169252868a28a2a469a84dc6ba8a56ca984f54551cb7a2e2464dc92a0629a52428ea4a524d4554564a3ac2246a68aca5219535c8ea82c683253702fd4748d4328240c51d0b0b745c8510322e13e30d073122869189a93758448d4d5152113d14326a4dca3a421492b290971174a6890a4a24e21aafa221424449e89ea9a524325254cc2522489b8528bd192b092520464989484bf94712f5842dd2538c38d0106b44427c5891e22240450a1aa5830d270b11474451712a11d2dd0d0a9a525e8ac90d202444444bd08f2b28ba1e14a1922342cc51c9ba4a528b717ab0850c80b3a4dc5d097ac28889794323a4654d4858d1610bd09f58427ca11172dd4b12f44445c598b714930c0b2889492f42dcc94cc8082cc9f0b72ec7684f88116626e618b72525288d0a71662246b8a192f0bb14e9bac2216a497a1ae0412f49f2024a84f82249f2f480839929294c9484850bd1356746049919d5c40b72cc9910a808aa84755526a192b6b3a5652114962415550ca39374844c862a02132508524bd20561083932588979012524d4a3a228a8f2026488ad213d57c719734cc918b0a6e8a98d0c5092a424048894a112294c91112c44a427d110ba5ea963c891937514431192222f4869492020b7284b88b120228e88897ac28a88792f5ec2145e93549c45416ea1a4ec6845c5b93d26a42ca1913159147585230b146451d295148b19c28691891a9a5049b83ca2e21a4dc4344cce326e9184351741c89848d4325e4dc24d175ec552d226a52450d8929a28eb091927a13e94850a4a11e4351120225e51c9294125220ea99372260774dd1712322e4a50d6354b12322645c504b08994dc2645e84ca2e44533454af))
(br 162
(k 0 0 0x0)
(br 213
(k 9 19 0x252494a926e2dc8589a88527647421451d0d4a5690aa2b24dc8889ba52c6a1e14343c9a9410a1a1e59d3b04f94e43d47050a4a8b88ba6e3461aea18a19c6858588c341c4ec9289b925634635472aa53451c9da5224a4dd4926a50451c9190f26e45c4dd410bd41c8509293745c4dc9da9e206a389d94742c8399ac0a4211913d45c92886a5227640c4ed5326e27a8b855a8ec085acb744c2515f28e5e523091a6a45c45c50d3556454d1d21aab85b891852a2e718908a919445cbe91e24657c839534a4474549562c25e827ca91428686257d2be464286818a3a2e22e9191365c910b11422067189b26e90afa1425f4c517d45c28661a1a2ac4dc9490d2dc2944355f2522dc559260b74dc478e322e2ac18650a1acb8648b14645563420e9d89da1e51c57ca3a2e22e9b9232aea489194921a41ca393b26e2ac2a648c9bade2beb2883a8e8b99a9c84444bc434a191324a4453513516694ad287981117232444949531195249285b90113e2ac61a1a22e59829a4dc9114d32483a2e22e8885ba2621a948648912028c925605330770a3a1a218a949c9d0525a52a459889a6a0ab13754da528e8b822ea492213a8884f9712225558120286843454cbd41c9793511326e1372a462aa61ae55a2e0656348b9351c691a725bc14921a45d3317e8393725e2a645d13050d532924d53948d57051d070e34bcaf8558b74dd391374ec4dd1709188ba664ec48d37604a192f1232869c89996141da52de9089b86312317a9082ac954d44bc918ee13538c5593e09518a478ab45c45cb3454af)
(k 8 17 0x2228383d97e5cc7195f1569994315f22e8992f5a4c08b593b22e90850c9f2a619635d170a197a8388b90d23c48cab083a8e7185e8c31569b850ce34bc1d421a5e922252649011ae89a960ac96129a91a862a61c691a720e34853b07701d48b485234dc27271a5e17a4351305715654c4849b91e434a3a2ec682e251c6ba2e24a838a7a46a58524898b352c35ca3a2e17e52d2f5a49d05e8ab11ea989188997a41c6304d5132f47713e19626ea489ba0e8b85e89f2cd15)))))))))
(br 128
(br 144
(k 9 19 0x1ae2bc5f8cb0a52864dcc30ad24c2b4a38b71ae5591618614a6681b43c8851da478b72b4558bb27c2dc184a525408731c8587b29427231ca52b452424c4d98e54421663a36558af08d059a4e41c9d93e1eccb07913e09f2953f15e2acbb05290b564c5043ae62b48791b14d12714d5455941c1c6ac8ac87941c565710931a471025507564c510709f50c225274a429283a16618598d712f2166386398a0f2565750952bcb728409f5d4c70cb17e45842c8b2ea5b84eca50a542c498508932dd3f0bf0b720e458b3087292639561661072ad5325e51c858ad90e09510a499da133294bf14f1262fc5096e15624c1dc4996e6685098a1125cccb46c2364bcbf2bca904583a98618a2cc7186195e258458872b42845796e166318108ad32c6b8bb09492732c718bb27c7912a0a722c1163489552422c5992609730ca10c32363024c5392bc38ccb0719964f8da21646c24c6d0f509311a8d88d94a28e2952716e42c8b3341162fc2fc694ec096a4a3627e2243886917622c9313f08946cf50930a746ccb0cb13e196ba8b71763c846cbf19657952588879472660a993e71871a1624c999730aa24ea883695f22ca110f1c63c82e69f9421424590a2a228e1c65453325e25e638f222c50c8393e2fc63a1618e99838d0b24c42d4710e10a42c998732ac13e63a5e9f854a6e1c651c1e52f08b4a49ba1ea485aca89564a413e2a26b91647845a6e09395242c8f1e4718719270bf2dc6ba7e9d820e7193e4a4286a38939864ec8b1475d40ee41ce314a23d5132c50c6195e01fcab22c56a921562dc8512608b30c26cab16e508554a1292638a195e07b5242dd332865cc0f65fa760c6578932a430ccb46cc9)
(br 134
(k 8 15 0xcb26426426527274215490bf22444c5f89314226eab8a097623aa48cb2a42ac6384296eb2849cc755c46d4915e22643c9397628e659522ea628236af91b29421465a52549114cc879272622449d5a449c30d5919652432c244c3264274790790912645b98a09130ca15442a65291b28e12607931ca115e444b71272ac50c9b82851149cc34e449c244879261272aca90ab2ae3145fa1615614257cb327c44824527127112508a4a6e42c49d0f30c1332244eaae282428932dccd)
(br 99
(k 9 17 0x5949494d0f51968d9490930b394a8d852a7e24e2529f91b2926489384da7e4f8b38bf1665588996e4282ae89a7e15719699a3a5241daa4a3227e9386493f4c5750a9a4e06310ea08b744c4bd1926230a4fd29274594254214595c49a81448d93aa48254851b41b426e8d89491914f46c9d6049903db326493a2dc2b57126a1965289518446c5950b11b5248c93524e1190fe42c9393a4c8d213a4648d8abae23884c8324978990c946c38c1b5534a48566425e10a859922a694ae211b2154928442c4bc4bc4faa62dd1312912741c27c4da269f89aa321260d22844997309b53cc90931362ccab14a1665ba3623651c9f8a51569b829c59ace55ca4a3a54a8a29222204994a2c942ba857d1b030ca11eabaa4e1868c913244a285084c89f1424889395636854d070b99261261265095627e5b94946c55c4fd6716e899529c80d22c9196144654914a14a4fc8d825d1b2264989f2a42a4948f224e29434852a1614a4989393e5088d90b24e6187a96e266252ab9472624dc8988ca5e25244d4b14d46c2a52709315f21644ca109f952aba8a236464a2a92226444c288e8932a4a4ad26499a10a1544885591325ec38998499860a126a558b715330d2709f44c9d0939672ac264254c92dc1925bae2156a48c346d15)
(k 9 17 0x64885864a8a8c8286a293a2a645a1e13b4653923a1263343344b1392fc2fc29e5f8f624cc90b126426654cc92ac2c4cb46c23c8d82c449a323141628d8fe1dcc30af94346c23643c9714e21e6b926a984d853aa644ca18a9a764cc9f0294d74bcab1391522fc5088513e2e661830d591392b6888a51529da4e2dcb3119282244a4855cc92624444893e0da0da588b71110b146444d692525982524cd8125e266a893e11332455ad2b880e64f88b2ac4392f126a499a0b8a162e6899922cca48bf113192524598bf27411325e4a57127ccd51405b3241993e166558bf0ab927262648b32744892a23204fb0a66a4e16697849c5f9561165ba3616e27c9509f44d3914311b24e21c8997e093a8a768a508f2ad0b129236498b30e30771ac5588b10e5b89f049ad22345889f16e0da9c8ab2ec44c9390726e20e9482524fa0e2265b88c8ee2ca93b0623a14359456d295142ca8db02464145595694f4515496642a6939135b44bc8c91d2522be38d0b55c16546c9791d514a491924eba99208f13621c49992126538b311308b0ee21c49a361ea9b96e0ee2cc4994a1162844388da9224cab334a94fc113514888889222a2878d88f526464b32234ad13249c44c65a221c5510c32449f0b71131ae32c5d8648bb5149f1223b8658c90c949c16e59932132a891611324e0aa889924644892a09f15354459a26c0888856a26226599195d49d0a98771ea4ec8997e4fc4988993e2cc3d49d8932dc4fcbb097ad6659522521622264a4cb18a3c89104897549cab16b515390b10ab2bc4e87907716e2ac2ac0d25693a9d8a994516738c930692628899228a04e8c68398628a6b8b789515a04741d5328a2ac1261a4ad2221c44c85b8ee7184e9ae6493e1622a64dc5f9864884f83c96e07f49c9b9862acb345535))))
(br 100
(br 144
(br 138
(k 7 13 0x2867185ba9e1c653c9f0e3525871292222c4498bd11228661c99a9283835531112254a49070205313342da625311e48395a4455106695a09530c588bd0631365685e96e544790d52853702f48916226241c6a84b88f4dcad1e450858a7228c38d3113131c41c970638eaaa94205594298949286428a98429c644828c890892c45084289711255a6e2aaea0408aa215750cd2b51909f15a214508890892ac2acbd0ee23caf)
(br 61
(k 8 14 0x10b2240c6449da314588a54445192a224bd0952a42a4a49362921c69896211252826ccb2060c53bd4904f9122542c49b41c10a44a4acc8292588c526c3bc4f912152204cb5d45242c53123c7905e8619964ed3705f96232c81a8e19649c32d033144a49309397e2a632e939034dc8c9da0ef29e919530a91569b89ba06718a79531313022628194951c9386b8ef0bf16e29a768591614a28c4b82a44da8e48cd50ef17e2845d8d7136224ab0ef23c266558cb17e23ced0b096b41ca793b05348c2467789b14654c45a6e9495e17a254308458fa262ba84d89ba9e1e48394a0a49623c88914a1c65e8aa14217aa4a8a14226e52827ce35cca48b13342542843c94a33511544151464bf042d532fc4da9e13b54ca397335c3b4464e326a266af838cbd545370b128e26a4cd0b1c630cb989341d1b)
(br 94
(k 8 17 0x17e3e8bb0d608b2150b18a0a962caa8c5059c97a1e48c8709f21c9190b22c1e4bb09f2dc5f82a946a3a8618e14327c508931f54f38c1e44287f07d314d70318fe2ac518948508d72ac6291625c3583151d25e38c518a12dd370e31230b7545370c51c69989308542c770c525228ea184484998aa986289493e99850c9f15231c1e4bb07928c559c607f2ac358bf17625c1e4a314926a4a49342d07056845902284ed0815d442c9f824ce3102ba98a26e5786287d04b8fa7687692a31a568f213e254634ad54531)
(br 39
(k 9 15 0x5dc2b299b1a0ed23cad9493b4588c522c292b0a16d594f4cc9789aaa609f4cc4cca92c44cc6198a22e4bc9b9272467683b851a0629242a16ba8398c51122b65d89b9da2a62ce9d9c60ee1c65094920e2150b4fc20e4dd3f15e948514ed0e342c42d2310b54c948524c71862fc578ab2d299a361751e413e3ca921462bc4f8a51568182947912a20e4f99626e1dc5899a24a19a7785ba6e41cba94224a41d115441121128e8aa2b42ec5684495610258a8a0ada8a28a45a924942ad372840a11fc3b8aa514a50892068d88b27e2dc4fd0b38c5788c8a4a1649852492b2a564c09453b44dc3bd494a48511115e2ea295251750778fa2b4b152426c5788f4dc23c658658d224c88b1a1c64a4858af16e428f214227c27c568f21468c8216508932225da7e26e4651b0999de4a4af1b59909f09b5cc6b8cb1172164785b87910a4fc57a9619638d0f08593638cab14b27e1c65cd672b22cead95f08f126a789989310a46c4cd0326c35ccb4644fc3151709f4cc1424f8af51c5cc879330af52caf92610a24c28cc530c0c34fca89422150b41c4942ad3b1255cc24c38d3b13b42c99a32126aa883ab612617c51c7f0c51dc6b86b93631c354af53c2ec284ab0ab2b448ca914f15648c4496215e62a9277b0608b27e2bced1332c44c4bb1613141ae919270d74c5510d709da625f94929e85929093099a6211e4c53f45c4394f18e718858a115e1622a2718a8a163144fc9da52a4897a662be52c9f9512668c84fca8a76ad85892f216a79de176196146818af2763189d9030e3162508af2ac4a4a8a5e9b84cce32522bc2bd3f0878af54caf9261628593741d6d)
(br 182
(k 8 14 0x2c2a48b0856a061124f8184b1204cd05099aa6883a22286428559422b4e302ac892150b1da31458aea2a4252558c51622ec2946686d15a062429260852b41624795610a4a8a892927c52a760938da5d8858ee27c438c71291da429420810fa768409624a4429529f8448c6889286858858428a130c4f9da1c63a87688ba16588478c331433488aa218e25c6b91111149d29042c8118454826e309da3f8a887d216588769262864452913126e62843d230811562c537091a6ea78215370ee9f9c6069161161360fa769561233b4498b123c6289baa209f41ca1891a6e10a9992f4a4af08896229457877858a62444a484cd8d1628381a0752b4948a4ac2162888da13f41c858449c620e07244a862523b54903595a9890a0c61d4214a51621da544ad4dc18a478a9a6658430c58a6e31c112568750fa21462862946162549c6137162a488915a53ced5d479)
(k 9 17 0x3e83ea06588c70ee0851292bcef0928f22ac57a0644858a8a24e2921a4819116541b42dc85474215452542142bc7718e254a113718a42c1dc77aaa26e8183c885494a513b12e07f2b4428548fa216508718ee20644a4a0ee22e448a19c64782e64f899a06445251264d82ac2b4e317629685842952315255242467184f92e35ccb0b10ed1762a462a7e40c6587189d91e32c42cd724e459330c727e35d1b0cd13ea8a32136398c71563f8588d6136a3aa22c49a9430b14ec9f9c61c613f38cab1d41754ece30b10f29793f24c578af93f15e5d82c4d54cc4ec2c51115e1332844b87d162a4a5212638c5b98a778aa82a24f939266498c70931dc2ac8910ab985d8568bb5442664f9621625484284285d2852952428e31cab14f2c5111171514a48d99628e27ca89332bd071350ef08525454aaa0a13bc2ea779121de588a892a24641ca952426c638ab20e16e41da90795854f0951361de9d8a9196a18448bb1562162eca517523654a4a0b146c2ac5b8399629f8a32a28c82ac479293bca188394f2a4af0e583))))))
(br 156
(br 102
(k 7 12 0x23ca888ca363bc2a52924c11e2924d49f5442523c86d07d1cd3f15245c8d88b89b0a13bc8b2c431c157465176acc323227c4d88c98e50c22c8d952ba8448a109f126588772529f8888554932c5350ad07727c9aaa2718a48589514d515)
(br 138
(k 7 13 0x2b42449541ca191304a8e2ac94505798a50c1c42453d5455123a122c08ab28aa491115328a5082450729e50c605494d454d312f40bd4dc7f0f226e1568d92226e5784dc7733218a54d1b4f42f44f8954c51711926e6042ac4da622b22a62ad311592623c86b8b11862fc6a85095648aa21463029bb320a888915c5089b4dc2fcab2bd03021c499428d846cab24441d110914c4c7)
(br 84
(k 9 16 0x4988b871a8a458af2847696518a464948284e322c3c8628e346c284769290a124c2ac5083489124d1b0f213d126232629223b49495e3687688f0ab142122478464509c63148b6ac2848b9193543c9296344a44a51b5143143b43f86b0c524cb2922bab020571565d48c8fa1031f45248b89346d45145145146a48da1a50af36236a924886582bc81a6e28a40d130a9aea8389f8af116208fa2ae2284988722e6281a438a8a2f23693f2540b3a3a36a0e43c4f454d0706d38d170bf1c64f523525810af0bf1072067189b5e44793f294b10a488b5146289494527e1b41ec4f49346c314af2ea5087909f86915e46c46c6d23218aba94560471149038b0a315130b14dc8c9451f42ea2ea9b8c297527a899451c41c49b93d5e49294a25228445d9d099923142c0836ae69e8baa4aac81dd490fa1268d89f89318a3888d94213d4fc49a320d61da3e8c512323c48d430c51c45095e1c629251d2323228e8b8b9a7a1c650c9e93711e768a9a3645922b88588c50e31f43b86288b94708b355a5117117116d29c6d589f88bb1a3c8718c51623694501c9c60791ec8b98a4fc40c938792c5750b112631450c8f2bd31)
(k 9 19 0x3894a2b4448bd11d5245646d06d0bd14627c5b85e8da544e30a53145dac21492245284a4a558428c5297a2a8a484511d112368a495710713e13e718da3e84484d8e35241b58533a2a83894a58841c4c88f1b49e89517a294a4a220da2bc23c3689f9c65883695a9885884c84494a28cbd11d262368448579de1c68b9990a5262a893e2e24c4cc80aaa997aa892ac68a484589b08f3bc989622f42c4890ad171294294bd22226c4c4519112dc116369352c4e31813b426a528b107145c2bcef1164c4c55d41e49f8a317e718c713f2ac1e97a6641562f45d8fa2fd3512a18a0d52c49517a12507a5e91322e254e31da1563b53522c2c45e8584bd11711d2f49fb0a718d50839762c46a8c511d2a2718b8a62a48769072669a8aa20624e186629171da4585f844c8892338d5112f22e9b8719371de22c6b9072acbd0a98a32f4479171e58d077a922f42c4584ed2661c53514923c315372bc13ea48bd1461461033bcab14224c28c5f98a13e40c38cbf13d45cb122c22c3322fce326e2acb1142338458ef11922e2fa2ecef2ac1dcd52861233bc8f2bc2bc1da8c95628411e8b8bd17e6285791723227c9384f4ef2ac9a9760fa292719551275f4a9857a6e1cc38cd52c53f1b42c41562bc6d45c2ac44cc508b2fc2bc931c6284bd18e8d8a485791106b4b11c6a88c5524ef02c4e31da3143145c294c708ca2e3141f424cab1421625f86295e7788b9da1da638da0ed24c11b1f549286588c54d431c768a1893146838bf05790746c15d373140bba462463e94b27cef1322945f89f891aa25584fa8628c629c65eaea48945))))
(br 102
(k 9 19 0x2ea77953206b883e9520ee40c6acef1ec38c99a2e2064882b48113e54c8ba2a2be2062161ec488eebaa6a4e82c49a838d572b4215275d42c424c9d2a440d151e449ca29160b122c22d0b038cb143ca584d94b42c938f209b1de7183b9032a49a92713b2068593a1171e4818639032751561c13e284b116551c2c50b0a91624888b9332162ac15ab2a3a498b28ea2ea4cca38911334949d4fc28428e558a30ab2fc2fc5740c0d740cad1de4f82b43b89127c27456a069aaa209f3bc3bd1723613345c8e899a4626a8d88b91b514b10b12243bc24677a6646c9310309b8569de588bf48c83925236a884e9512361814d4a8a0e26e20645c2a9235d42b4791035447f2868a84bc7f058a060ee9791526c494589de0ef61d0f07793e31d2323605693e224b11568b8544ad06b0590d6b394320422a56a622c43ba6a13127427517236069274baa4a2c4a938d4901dc4295127413a4f94515231c5591b24d33055cef6146391713327eb88a90619431469d8934d50b0bf0612a45184fc932c428c5484f9629d9c612213a23c9f4544d49884ea665144584ea7e28a5884f89f9522c4e309d1228a82b46193a2c471843956a8a068c883827c9b083a925884d96e2fd330bf16241d4712523226c4c51738c4c45b927236544274c74540ab27c5b8fa45438cbf4d51102ae4c89b2dc548b10a9284ef2220932a5490588e31120d6a894224c284851074449f0bf0bf4445b8a515222a0fe2a581284c709324a1511f5114d529)
(br 138
(k 9 16 0x2a27189d2b427511107604b6945524ac9191961cc54c932b4275111569892a0bf444910ad26412646c8c92a0cb2555115e3884e89115326e2a27188893a4a8ee0e227c2748c83ba6228a41c7191327cad2041262b44a89115e988a79370af24462826491216a889f13750c27c8594213e42cbaa62a481dd3513541d110a8a26123525371432624dce30bf1c69489ea222222850754cbd12f12917f25e49c27d134c44c51127454d9909da6253ca39535d446435c3fa462664d8ba84ea6615351d3142d490c392a2620ee4e95a1ae88a6a2e226e2442a6a7b02a4847a5228488a36638b6885b024ec57d3718a26e9a8d09814f454c1dc9e8b895a4e85b58709d554a2826d872a6a49c60ad1c60e6aaa7626aab94707713e2ad495d432caf4c459c54d31131196a392725e16e9d8a3898898996a4a6a292a28254711629ead21c626c5787187196e15e658d74f412a9aa0e8882924d84f91e17a658af4c44d450a0eaca2e08989b31c2b42845693e28ce3071b0ea994509d0ad54c2f4e354453c9d95325e5f85d44d9511674bcab9c625e5f9561365f4a995e988bf89d86056d524af9430a9a929a84daaaba826c7913aab85d49d8ab15a9889898628e1fc55a46a88a8a8a9b84d54f2861335c55928a54431ea789f4c42ac57c9d98626691a6e8c8638e344503)
(br 162
(k 9 17 0x1755245ea6218861236664684ba845b322929f885a3650861d2322e52422c61098a2e48ced236c082f47110222c2f53f0815248dad228e71a2e14352523226302859270ef262262859274fcba84c4b49da29242d3d24e4582ac50a922a8918e32868dac22864f55904dd9924e2ec9fac24cc9e9314640ee35d2326a4cc978568479624c44c4951994d424644cad5c41de48d9912a50848d99544391171171de4f54914954445d0b1491de8791324eab82ac5d8baa629192710344c8d8ba877a92a88f610222e3025249f9174cc2ed3b5fc9a92726222e4c53d4649d0164ef3544d86394232c3bc3bc2ad492845249fa624284fc9890a1c626c8cb324f8a193d2924c4bd26a948388ce9796042368989fa865093d09d26e4a4a182ea6395748c61d0f23627a97917055a469b942a48a486909540c388931965884a4b11571624e85893d22c24c428cb46d191871232a645ce317542c45d3d1351573bc6351729206938c3daea4e82749eaf6232a784d93e59494a7e1c61c62ec6908b1f4bd4c4a9)
(k 9 19 0xa79951652452522e4f41f4b11176042c51d06a98d13a4d4b1044c295431c59d2aa4f414f1c47d495714a40af5c4658e21044eab21623142167191302590a2b4932660f644d7527413a9a92729254c43d1722c32c50c27492a924d427a71a2e878a1aeac3844c3ba66578ba95728e07943c9db0e45c5595318e818128b2aea17e42c8516538c21471a7a2a64bc26c9ea2e4e82b98a25e49d294fd3109510314211d3547d12a1569aa9229240850888850ce30e342d25524bd03e84d83b83e962779aa255490518ab5242924a93e284e30bb15609a4f90216152488a6a23a44cbd154204464464950ab4950322224e3128e91326e4f48d97ac6871838cbd2224649b91b52405e9c631525232a4ae217a18844cbd54c07b1269890b1565e98512f27e49454d3326e24698a9215e2c5193bc2ac4989897a1dc4d8a313e408524ef07727c1dd314d5750258408ee8c9292624449385547d2621964a84f8af1dc41c7186b8c524ab089915aa481dc659131c63e85907d20e4aa229a832ca489f2229a9162461252bd3515329e25ebb9231954dc4953152428e98a1618a4d4a492514a8789aa2603ba4a99a222462469b871a760ee2469b8c092e55c2fd594cc2b531465031191491034bd532c20ee9893d48c0ee81a162468791324e1028c89924494847828ea49223e8a11951651105347d4644881442ac910bb205494945084bd3f27a4ec2ee9794f4d493a221aa13e578a4955444448a14a58304aa2246443c771260fa5088c9734cc28457a622162669782ac9148c48d0f119252c0887a62a489190f22646488888919262588a540c445271ec2528589ea1e24a88899a2627e0d699a324bc46489a622221dd2755cef27551))))))
(br 136
(br 88
(k 9 15 0x10f3d453c245132364c848a4e13a9185989f4641de09a5e87aa1e9791b065881275270bd48c35d191e426a778811492cd2904d8da1c65e85591e4f49526a8c88b91941c1de36a626183e8951754d4bf0ef07f0f2988952f42f4d52442f40da1351b47d5e430c38cbd4c4796042ea9a94a9c83c8aa8ba89497917aaa8f22d22486901e92a1e4baa927a8718da2522fc2953913e13e2847914b2666580da3cab60daa497621e61a0e90817a988725444886589897634848d511311769a89893326d4909ea6226aa789e89b26aa48f22649481863e92a35c27d210bf204354949272f44cc9aa2e8384d549087a929889a93229e979230550ab60448855a621e447a7220e52449d4f14f28e54d0f0a8a92918ada5e949de8a86b903169206879391291394c4898a48d746426a94a1e598a48919074a446d47272908a389496640c9084b22c27e48491a924a41245244a49b26a3ca622924c4e309aaa24a49fa2607d4548b853a4e2f29489c95148418c4cc732269fa0e15638c9a845ce327e9984793a4a51927ccd)
(br 80
(k 9 16 0x30c44c718ef2f41565e8e3236266868b22a217a072a89c62bc2f49f9761260c224cef30c26ca886396e0a54345949e98e23cbb053cef5645543bd592f41fca521a949313bd2f52c4d844c8dae65b88990720645c5b15143c544ab9170ef2dd2338c790c7027c918fe0f69397a3c83e93114a0ea48aea0aa2ac6d11b2dca74e4428ab186434a785eaaa9482c9293b42f430cef52417a2aa5da5238d390ea1c60af27d291da35c38cc31764287a85b90f20e1aeaa87aa7218e3aa5221a4e4a897618e30c8692529a3482ecef524610a71760bb3b4499960919ae1c64f8fe2be5d831ca71ae13e5da4e5e81c65e8d55643e88694a5b838841d293bc2ece316e618f290859828e3f94e558868ab24c2a271986668196a88d516e8785ba8e077986a89221de5d8aa9475d49d02dd311175d48d9514e40ba95f4bd3122e48ca8a7277826681899a2e9e93b24e15f1392dd1714f49d315644e4990ef0ef1312f54f4a455c909390ab9533bc3fa2e4cc9d92327a46c4a49eaa2a488b8a985e926a393b27a49c27d3341d15)
(k 9 15 0x52438cab12610d524bb081274176a483388724e4e90730c17e4e88697629c4994a12a1863bc578a49664349d0b31ae21a44d331761262ed492f47904f986186598bb46420e618e307692a2ea5447d2360fa12a779c607738c8b83f9da49cb32f453838c590ef2f4bf08b0f20b24d45eaea1b4c707d0e3254539aa9c830c4f4d509895612a23cc31a441c598d51e42acbf2744d4a486b8b312f38c5f8af4c4246a4a7a0f24cd0713d071a460e34c52f21e778bf20e9c97a8a82945c49d09d2acb317e156166544c31512344d9c61662721a4ab29226c4fd1929c2cc55a2a668aa848877a8e1de558aa99630c9395530c558a716e4f93a17e1f4bd0bd09d41d0f1ae17a2cc7a8ef232094525750a707797a7185e9da488948da9c885129013e3e8f25e8c3146544578bf15683824c5797a2ac0ce1e4ac84f9225e8af0aaa5e49cb315631cef53d150b71ae2742666385b93e40ca721e09494e868cb04ea1a5f8a8a9241d4709b0a530c544ab38c45d1533499)))
(br 140
(br 88
(k 9 17 0x3c99a3686692213e3e8488ea3d53740c4999a2dc544c324222e65a9a22645cd515119638848427517204498cd1212dc9f88b9aa132534915fc122b884fa2a5146709f97e45c2fd2111732c204910951de6184f8ef33420420443a0616e4c5210d22ae0c28b8cca062a290a8a1215447912145440c619222a226e8189f0a891e779173358d091048aa25f8a489ba068a890890a36658d50912623d49d1510691cc458790ef1132cc8191727448ca8a6e46ccd5c4ad151087102544514610931b43c95a2a43d415a30a7e2bc5487948445c2468b95217f274515694fc5247a87927628257a4207948459aa26a85983ca423bc57a2a5d8ba89f216216a6832c7a86aa924089f09193a9f81ea4e96e7789189d13e42c498d540d511491b42063bd510e24a48126a5249d13b25c2869092322e2cc36976a28598ef20648812e9d8af48427a91a0614540d351031235241e5212ca2eaab8da26a32ca490327c2bcef4544c413f4855112e1b49aa8a08a524a293507d42c9d0b34dc544ab2361de9499a6b84a8a90c3152ba832a8a1b45d47914d28a5240c40c4935440963894d2a4cd47426e18422c9fa7a9191b0a2ad29a88b9233b42cc7788b91b3b4242a18ef48c514b71752de1152ea3483499ab485da8a9a8a34ec2e650d2326a1168b85d84599a19a4f8d22684f822cb73541225489516e62846d6b053952919352fc48c8b9352426195e1da2628b8549491c646cb889508b13e5152148c5987187199a5153532c2ee9b855a7a5ac9a827eb5896718d528a8185d84fcaba2e4bc40d4b38caf85389f11723c6ba461524841b4793545d54515f2462a490a3616645cab24d39)
(k 8 16 0xee1746b11229d1d1ea2bc558718ab4e408738cbf18e48848c6928a2745b855a425d843813a55ad25143c97632c6285ba3a2448111d04e95a14e2cd1d2dc31c9117632c6292616e4a41024e98e32c9f027e628bb244569261224e44e4e32464f8a096e0a493e6385d4c70c54e442a7e22c31d1b15a2bd210bb0af4e4bf3b42665b890a160449c65b8a727a9c8948b70934cc85a3a1361125b93e276474c518111721a0815a4514774fd3113b1022cc8ba820af5053913f484bb35428254827d1528213327cb082b4a921aa0a8abf85844fafe668768525152b46292220613a3bc524cd04f98648866a1abfaa2034a2a568c519a0d20da8a94513f335410868ef334a48818c219a3eaa20b3454618930ab38c1265998a0c72a4ed245391390185452a541062a7e2ac3c99a18a2148105b99a525510c30a73342ccc52451d1352764a41c4cd0cd0b728a85a8224412642cb7544334c52721224e4ed35c99))
(br 144
(br 84
(br 141
(k 7 14 0x28449824ca70ee6a8499662946685098a18a6585b97e2ac32c2fc25849996588919432661ea5b94e05941c21d43166948224bd0bd41d0b04b19a17a1e98a8e85889348c3d91725e166499c612621cc5147294276a1a1618a6a8b7022cbd166538b73b41aa164934a50f0408449c65b850cbd42c18c3d4c726e768508cb19a4982dce3354ad)
(br 87
(k 7 14 0x4a451c51c8907d41c3b8719964f810e29c8393738cbd11e568b705395a6a8a385e95a5f83298a246494a19370ab41c3c8f2a19370ca2242fc7b0ee918aa8b993748c55a6628e50cb5a0ec68998658e326e1dc254a1aaa918286b395951c5656b41c2fc568d524aa98da24614348d4726645c7690a4bcbb)
(k 9 19 0x16e0da16e6a8bd0e332d0f0c70539da2c8bd5d4149494ed20e45c890a121c3e8a718e19438c7720e1c69497a272588778a72dc6a8162ba923252719964f84384388f01ad4938c4793e768b30bd1da204b7196354ad04f91217a17a4f8bf4a445c6a86a93e534b10bf1aa13e2ce27ca72f50b044a1656821c4b1aa1292f46593e2c4e3050ca72e61ad471492b4ed0bd1aa628524e310d51ca19c61c69292926e1c6658718ee41cbd09297a3544998a2cc3d429ca197a5b85883d82390e5e8b72fd0f05298a2fc2c4628cb0b687a5e89b94a1666a8af96e8789d93705f8a717aa39234e441d4d2868e812cbd17e17e1ad291c617a7690a17a2dc4395a0ed21638c41c71a525e81969c8fa588b71293549f0838cb27c474d517e3142945911d17e51c4b129076ab2a193706916298a1e0824c4ad11d19614e294bd1292fc41c8b9c61ea76838c86896354c54e58d05ba3a2524f8949560a4a722049f0e2588ad335ab05296242c2fc4b0b71da2c8718711171473b49d92324e42c0fa1948929c838b12f45b8d527c3b41125149b896204bd196354ad5d48b1760354f52c45e93e18e10731c9f17e2f52905b92f2a6948b314948c25283923166498a484493109341cbd42c24c5389b0ee27d334744e4718a717e22c4e4ab1622dc5e8b33b41491c64dcbf11e0c6638b33b43b48596e354ad08b0b21aa19a8e9266280faa4a521aa7a83e9422c421c4997a1dc4dc23c4d8814a45888390e1dd450d517a294c5145083a8638c9b97a2b45252522414e5e89313e17a5884396e2ac18a3c89490e2c43b9aa368948539da354852ed3f)))
(br 80
(br 60
(k 9 16 0x50cb090721a4940c52f4a890209332c2b4bd186314ed035062aea6b883a9a43c5d8d506d2b4b10568da3b4ba8c086ab0a5d5151a54906190a1ae2465d8b6a1ec482f45d03a9864294955432aa49aa2e21431ea5249f1ae2ed8954414a4f88398e3146a8718a3a0e5e85e8919ea32d550cb15e20e5e8b735c4fc1a89f90a5dac29484f842a2a2b454d250d70cb2945c41c4b1314454bb0bb1255c4c31eaa885b8c53549489d9810ad1472a25d86ba5242ca505295a2ecc30d70d21f47a9aab0824d3113127c2b4a19861629b85d94a2e2a79295b415a76827cad10f30c6296224c314d552429415aba96218e4f89b96e1862ec390cb0853d529175355555e41665b8294c70998e318a4a4d52dd551071ea38c63850d150ef42c71a1e618769152f42dc5e8c704d9151d4638bd3554717716e0d22dcbd09354c31c91a1612623c1129b9de42c8b9270e32dc639865d841c0fea19c65e8bb0d549c5783987791e1266a84cca593b3bc859c6618208e320e1c63885d9366585397912720e4cd2931c9f5645f4c316e2f49ba5249cc30f61125b8bd4cc2945e94e2525d83a98a09f1f42a84f94a4c4b10ac98a92898858a0e4354d060cc317a718730c515e4786295935456424d311fc62825ab25e87193e2622f4b10c33d45b84cc73252528ac9aacc8b89290d23d51b6341ec588bb0d227c38ccb09f1c65e89487b04f0f6478b7236618da06392614e3aa660f630c5b8d517a628999072625889886a85d5641c8690752c45e85e8b727ce35d417ac08b71aa11e588c08af4a43bc1c65ea0eac8718c316e2c53145539)
(k 9 15 0x7681c63aaf22a8bb09f22c354768bb524590af04d07198e538539961fc9f21e18e30c5989f1021ecbb10f46d290ef07715a61830c772ec4586188b1761ec9493e1866591211206909f2aa1862cab2102a48349aeba85583a8d25789c8ab16235c408b7196448b088395e948aa8a88a8618bd3b41a47518a1862463488b2b4ba96215e8a81fc693b46282e8c51654902bcbb22a38cc489238c589164546186195e15e5d8d20d23a85b815e5dab22498a9c832cb11563142ec454455072bc27c349160ee8d89730c1543e9451ea5b8a493912718a42c8b0c54fc2ac409372ecbd2242dc588b305b976b0841c499de42c4688d96e49cc30acb0a654b698a0a193e838f508b1ea1fcd726e2ec5849c89bada9f97a948da0bb2940c32b54917a348390719862dc116448af2a21167695a1d42dcd71711511515244315e5db120692b4b10ad9762b63683fa363142ec8d94538c1a4718c71862e2629160b71fc1fca54cc8a80ee3aa662ec71826c691b41a5152bd3911b14920e45830c51a722c8cb07f14a63826cc70bd286458b11462bc658b735c16e5e8c6aa20fa2bc9f9de28a639762aa544638ea948c21562b4235392a215a224a893e08390b2ad2911231456a7e03491256894a7e0f64fd3921e6180da459124a44a4a3845a7e9c9512c4224618b31262c42166b95608126cad46ccd))
(k 9 19 0x1c4af4e42bd29051a725445789f2242f41411c45d5550499031964595abc91211250d890d22ce52ca78a99450a995e83832d0756c5d4a28af53c41d1b1750ef24e348b71732a68e865a8a09b1a45bb029baf22e60fa225a9302aa832d7918130a24849aaa38a722460961161fc2ecef0cb26d7d2aa515390c509b15e5d9aa0fe1a44faea2362fe1c645a3a1160bf186459121a44daa611b42c9fa8a56814e5694721e458550fa30a15e44a72112ba946a48568d50725d412a3495517628c116a995e11624a7227229234a7e988da15a45428a3f81e8368368ab22cad22a08b20491a8a24865a9aa487111b13b08b46c49af24fc578bd012a658bd51c6291547422d455242bc1ec8b4c426c6183a91615e5f8bd0fe12a4c44fd492ec694e43bc2863a835d233bcaf0518e230c3548b1767a8529960fa28c41c932f4a48814a4610b48d22a6126459490a4a361161c642d7961cc49692b489051c5246922c9db569c84f89c9261161c4f54fc0cb22c27c891264fd394a41c620410241c8d93707a1c438c22c73144ad5e494912112c4840a92a899a0c540c4b86d11e18a136368631d438c838c312e23c2bc6189b14e18a38d031ea3a9161165249d9150da40cad1021262b4b30778ea4ec4996e0e320e4c49b95a6581d4af11d40c53c932923d4d50ad10715a32c870e32bc4c49714e5e853897943246658438a18da0cb22d550960e25190e3e89c8918e2328a189c97a448524389310c65e95a17a5389b12e7185e96624e4787a9073540e2a196e4f85e89313b0932f418a98a0650c9705e92623caf1471024d86a94628648c45d3711e46ccb1172cc4dc9896e6b85e89f93e2cc2cc6a93115a0f55e551112554a6b1a2463bc43d071aa4dc9884495a368948449314e4a9951137355152ec79)))
(br 148
(k 9 15 0x1ae1c45d8878b71ae5989913e3544d4b882465793b2ae7797113d4fc6d4e42aa3e8d48aa3624484f571284bd1850bf10221e5988b04d4cb35c9f1aa4e8bd54452420ead8899075545f94f085a0ea48a3881246a19312f420e658b314f0995249b97a4c41664c97e9a86a834932136524839420a127426a5b93e205571072a22fc2242ac711071126a8308792645db0e5e8918d70991b46a89b9234e441cbd1132464f95e77a2a272187264a88811162a22cd394d409941c9f1074e53f04fa7208b27e9c94208a22c4e84593f1b45b8838e34d49909921e4984c9ea7799a1314fc4f90f14346c27c710b12622264ec8590722c16e899072bc4751b0f411e4f8bb08b10b4fc5791b5c42f442c38c9f4fc45845a1e22657a621072265789ea3a22c8da824285e8cb1332bc2f4578bf3bc2768790d22d8d0c719628644c215330ab494bb065a1ac68638bb554a38988cb0bf19658a1e4e883abe5d94717e26a65817e8597617691a7e2868593f20e44cbb28ec385e9161de2929f81c4b14f454d1347444c524bf16e2cc6582fd492741aac39de22641d3543c41c20e58a1e51cb88c727e4d51b5142663d43288927424c92a1e14b4ec5151d15349c4ec49a1e28a7ab0e23a3d449a7e2924742585946c5099a0f51b454c20e5e8c519a50877a821812850d26a4584f85286d0934754106d284af15b10715617a5389b1662fc66aa68d8c082854324a53d711230ab06b2f4a123a368c0a8214266a7e032c9f6ac5e8499de4589a91d1233bcaf044a3a9f89f90f46cb14e4a9)
(k 9 16 0xa99751032e26689190f4d43544544547109aa2a1968b95a22aba8d527409d455350ad3342b416e5699a408bd1e418634871aea1026a922b48ab8d71943da1e4e86d23a45c4908b93a42c8ead25d4488598cd061a1e48c8b95a28e4cd4d1470e314691aea10f2b5691e45bc20645c8593a08140d5111726e3c95a0f222e9baea17a1021cd173551509f0a884f93a568d54549182ec9d27e5d46589b45c4fccd515490ed0ab24c5d81662a8fa1425e83f8bb25419c6d0e40faa883e87f2f419c6d0d208f45c34a7e0fa45c17a3ea920fa1a46d13e578629160aa1163481c8ed2bc95244524491230b314922c77a6e0ea18a2cc8aa9227d53032a6e24cbd05b8ca36897917186126628a491743c5b85b8498da8985e95714e45c5ba46718f20915245d46d13f12f15345c91a9214e4dc6d1e4cd4e45d40964e84d4cb27cba8e213e6a8ba92203d93a6a9762ea1c4bd89f1968e84f8a482594932c4f8bd1aac3832c9d5d4354bb0bb4fd4518713a13a2489109f8790d48eaea0963899a11711649d470f228e9f82ec57a2e11e878a727e4985786597627c718628bd0fa14e718cd22c5cd7508b065244bf48c2fcb74e4a9))))))))))
(br 118
(br 132
(br 144
(br 186
(k 8 17 0x16104d9426285598204088f94a5f8cf13730c5b849cc322c294bd22450ca49511e42824388112633c5e8af1360d32342369b99e2f4692a423ca189190b5148f8558c34dc30d4d15314740c2349397f2a685893a861869ba826095a15319e9188b91a444206b0aa632d711c6060c9b57d9b2ee11e3dc59aa6bfa6e42c18245c6989b5c46188b9962a6858458cb0cb18a71871a169186989b996bfa864bc4dd2705dc63a6e56d031c608b38c558a748c85a8e4f84bca2a062c223d431861570a74ed4338c2a627c630a11820c656ac22b2b587915318626c8f4dc42c24c548752b51932411e9b859a46364284859020210f25e9120d20e61e40c2618bd23c8911b204ad047949224c5061847a369b919324d7)
(br 162
(k 8 19 0x322a186084d1928f85e8fa1ea38cc48a517a3247f0bb2a43d4c150c27687a3e23ea68a1ab62763d56114f112324224a7982d08ae1ea5fc2f411ea19828786093b47ca38c49ae286648da1121122f41fc38942102284c10c12a42c25d91a2b860860a1e51c284d70b73246d08d2b5370811921c43247d09f17a0cb1ea4f982368a515a988608458988b08da6088597a64827cc15c448c69a8e13e4dc8f8609ea548448a9294284305370a547d0f0c91612f4d704488147c348a91732f42f4a11961521823988b3d42ac6590b12630d570c30e624c30cbf18e308608a915313e458608a914e46882568619310c14dc85976c58a78a19731430a12f42b45d952304f55b4d483bd4321640c9dac21de5855b14313e13e91832c9f15a8182b50330d3712319642d3157c6a45fc5d97a0611162a48908d1520a927d7f17d54c8105d8921fc32c8917d2a4692b549)
(k 9 20 0x36442c294bb0890893049f1aec28c90a1937276b082044989ea695a3145e827c989822f40f527cc11ae216534ad22415a348d917a648568e23143a87d5b42a63d55917a5486084f8ea0ea34b0a4c4a884c48b184a11511112b2508f20e23e8888ad29419e625852a42bc0a153d833bc0f2568a147c2b5192c24c4284325311ec4c4a55344dc1f5612f44682ec9b9820c11763a8349291742869491a508bd0949423e8a6952182684ad5b42501d44693e4fc5eada2545286b98a16129a29a5192a304c908914abe8aa0895346497914d182295312a20209310a109e5685f53126c0c2509c64654d2f2111284568c2992a889894d5a494b4a50425292ea8978a0a9e564948a7aa254c15b2b42b5530eaa0a3e24656414271aa250453ca8a3611e81a6e1512d69ba622521ae508124a10812a4ad03195a13e4a53730431291840c9f54c2b44f90b246bb91713757c8f021caf5ec43d515ac5844a44797a1d423c951520e61fca11312a25856b3242b4284c3131324628bd1e44dc584624a15cc124508c1674584f51412a4284d92ed43056a824a41c69d8a0a365849192753c8c8b7969129564123284ad54427cb4ac2a1846c81a8213ea78a1850aee2523d941192a88a8ab29bb0a26e5645a5470a10af5848caa21692042f4c9147126544a14c57d06589b3045787907b25449ca1089316152579c628625eb08648a14c4324e33bc254548c595a224508a515e8f862cc90692a457a32232232b091b57d4d6342c24f842c4fcd728e13677ac25080fa3f8b71deb099218244807d3242249f584ac97a8c88c9521424454914325226eb885a4c13245650f12919220443c3bcc90c950c3a94226e14264982b0887a9210b305410bba6e524d76146d)))
(br 139
(br 152
(k 8 13 0xa295719e2ac598938bb0fe6b8b706d3141843697a19e0812b4b309f1566386b94218e57c578952942225986d15e698528650c70b327c6d09f254c502cd195841753d10b16624c5595a1ea888b096528a9c97a4881d4ab0ab065136488da0da42cb715f2b41ea368cc9362b49f0d3176126126af95a2fc17642d8b2ac8109d09b0bb3d49f15e21627c3a87f2b4246c584889b42c579562865bae21662bc6584895a0691cc369425e98216cbb1fc54d572ac8a8bb31c951821152549d1ad2842549115e2c212a9e84a97e38c5a4ab1b427c818b4a162bc27cc1056aae4e84d84d87f2b5530e32457116d2725a4a28a2a7a1025f8ad2f4c9)
(k 9 18 0x6348113a97a9a19e91ac26041c650d4d06593e9b9655c51908fa861c69d88f9611362ec6593b1429b9275544dc6084d91b0c0a768fa9a26e5352324e2c29f85dc9fa9a4ed5925e8884dd230cb38c9f93b081ac632c5dac25bca5a6e1612653f0c74ec2bc6cae230850c658bf1562ed230ad17626ca91421195853b05498e32c5e8bb09f13a6c8a121e9b902042cd7274ab9755845850f4bc31438ca11034bc5a53b44549062d6d1715549d9491426451f2c21715b4524ad9552a469835c4eca497e5d8a49c62e2304d31960609ea32d7129259a8691817ab69436445943045f877966226594bb1133d4811132f56116d2a4176b0a92978b68598ab0ad17e3250304895a2fc5d84d9527a8449963642a5495c44ec2f52f0bb0a138c65a921664bc3d85f91a2ac5ea062762c64ed4919640c2f44fa86bbac20b35846589b09f5c4c14dd4505853f18952c15a488bd2c225569161605a504b97a0b31644c8890bd2b44698205b87f624bd2841828f9892a426459a9226e594cc86ba5eb0a8a0d721ed28aaa9655ca4a221550cb35ca390f2845849105e8cb2844893221e584d88e21661612cc468a155411e5789b24418ca915617e6484da8e608ab96160418a3047515524438d0f11335d111b53d11b0e32440c271ac206d5845e8a91651962bd714645855504c97a17a2062f591244549814f415a514991762f5491632325241225782bc4698a2ad031921562ccbd1760e250ca49960991859d585371a90a54f4a4a2211e13d2b2585732cc4dcbf11b11b23c9bace0c54f4cb13d13d584b8a8627a26e36943152aa8ef30539))
(br 119
(k 9 19 0x18622a55823cc30a12ae25d53071a96b584e8e32dd1328e206a188a90311530444c314e3284a494d42c18a28511182126408c90b742c44cbd2929d85eac22b4888c117e2ec6490205d8ad24c4f9a622a818c354c2866193a0b313e2b45d9020c9176409ae1761426b8399991025685e9922a5450ccac2534a88a92751313b17642cc74bc56c638c1155182988a99314553905e83e8609568893b0bf30d030ad98613928e27d034452f4dc2c25e8b689fa2653ca595729a6485d89d0933245e84988997a52417a40a76be848949175504c74bc4c53d2720b74ed374648782a421c4f8bd34c9b94b0a29427184ed3730d0f28607a91154cd317613d2ec50d454ec28e69a969784d8bb15716721cc312e07b13e4baa61762ae4985e9869d8af84d9921924f8bb4bc54c5152f08117a5082f557224d708d0bd1242f4a315528a1ae325691550bd3246baae3689da1e13e4bca09525ba26948b185e81acbd0a12ed3b09d8a14dc9513b56c4ed531292a6a598609f23c5f412298aa65584fa862a69d85a54113b5442f4c1222949a617613610f27cbb54c4e887044a522f42b8a991e61a26938698a3a7607b2f454cd310f15a9d8c916631c9312f40c31c6985095a28e9d8565032c608f2454715a608d719255831d0321c21e948a2a765b82442447b16e146a398a0ad0f69d89daa62dcc70a917b2dcc901f4c915c4b88716e559c60aca0638cab2260f62ac4f5035ac25443cbd2929d87a84995aad88c8c1145284a4b2215a23226e9d92213738cad9422ac7317510f514a69492821414dc8792928a524a6ae22762545588b2b443cb714329a284d7224c31452924645244fd4128a0c9604a2a76d38d39421229e8558a314a27451471142535310a9b4e2824f4c330424c6b8a30a3a821564897126243cc702a4c738cc513127a5b856982bd8718548c11329e848a32c885d5451455349794906d28aa0854cc14f48942d1f)
(br 129
(k 9 16 0x1c45084f8912b4244245610822b45f97a0912f4569020bf42c9b8568bf50c578a3936648488bd1026084b82fc57276ab84fa6e898369860ae4a8cf28e1224f84797a17a3e8a53142da9b93f28469a2204093627d371395cc4dc40ace1924dc4dd6350c4dc34cbd1962fc29d4353c33c9d21c812a62ceb185faae5693716327c26ca284089d26e988a9325130c931c4f44884dcb313d44c2953958c4e469a622724c49f2928884d9370c72628a8d351d2f13b16614e126858a29a614e59a9e29e55c6399615128a6497e09f57c2348b15614d166b88c12a42fc59af61920fe6181f4d914a2bccb0bf2355103e93e0ca658658a48ca4582456130c4e48917e62a6e27211a2a537161524515313d52313b0a39220a951d2f1475fc33e3694518e9c84ec85a9e4fd5506589118e4c95a9e84986995f4ec9e89d95648c4e432d3d4bc554c308750cf518714d0af98632545286b38c3a8225e9f93d44c0f612a2f4c31b2a886155118628e9e98a0ae1ac538478fe51c4d9560c75149c9412a4a1815c32c7f2b66189b57d3746c091982aa8ea524a28aa8c114715228e608cea0831c60a8eb1825e1329eb222b260ac6182152a2aaa13f6245eae21a631c60a9a45430c5e86990b3041165ea8ea092228a6042854d2aa26e525710c33041cc498870e2224274aaa92102ba8698a92bd411454f4ad0bd0933045f8a51861452445154d0c151cd30698ae3f8658bd28462a620548e229c569a15142fc568c31562bd313251f)
(br 159
(k 9 19 0x16919e54c9191928e29d2316e2465d9152627192902f65248b38d234dc2225d87a922938ab0d74bc2ecf70e316529298850a2611929d2f24e3650b10b226016cc12ed1317142c55889a82a285f91b21644c6d0c49391b4a29c609f4648f941171514912a416e898489232ec558aba1608d48ce305f8da0da649520e344d691b24a84584f88f91e20447c22ca71cd0b09328a12689a7614547c22d1348c09ea8a53a168d80da2bc8f14e4651b11f13d29c919190914c458c6b42c5f89191935cab08594550c29d5b1234dc21c4dc398875ec13e35a8a28a478579b2898918a2a26364d72ec26e479451691ae2246c9451428d8a2a4624e25d0b0531ae216569450891ad1f0ad2725f9865e89d8718bda762322dc549568f8bb0e31262be6194f0e348c2dc8c9568d92f0c3246938ad8989c62fca49231311c648d1917128e38c265550931c6648bf0718e630c918992b51f42cc709319e29e13718e67a7226e11aa18932329188ca768d89b92323235cab1190e650c31c6ba466182a4ab08d1569182bc6292258ccf0ab35c31c6b9868f88f85495a35c4f5392765b89f13d13d4e52f09719e15a5b8498c335c4f9370bb1ae91a2626e2f68c91f15536422c274d9524235453dcb3)
(k 9 18 0x10e718a0a322dd3b1862722329d89d92951c6188cabe8d89da6209b2dc4f8c34dc46c8f8c343c16324c56c2943192235cb31912ec24cc346c18a49a1e23665a5e11b30d2709d92649c24d310538d724c4da3223e4644d9862324f451d3138d0b09d82cd0f50c858a90bb21e639114bc15a0fe6b8bb0c22c643cb358426e38c995444f8a295208d17a2a537284204c71374452306914210b284bd0d70bd2b5410a93025c42b5412cc38c9192f28263862a228f8a88a297a98a922468993b15630d49545112c647d231233645250f09783da3e3a86787b43c3145589c99e2a49107b2eca703f9860b230c91132122699ae12623e5592e1512921a63153148c8a8628569a635d1f2867b96632414634c2629192f26e50cf70f733c6b96632481024644d3721e618a193d292454d91322a430c4c98a0559229188a9326996632495087a6e26e9786ba623dc8583dcb311e0bb2cd37053966718d72269192727c42c42d7f0974dc50c9892744c8791b15c34d4f091a8628698a8e12944c9892e09f50cf71290b1976898f72462ad3723c28c07f34cab12633c3146992730c24c5595a1a628d0b23d1f07f08e0fe34c8f9ee13e43c97091314b3055a7a43ca192710f4dc2ccad94329e91855a3e27a2c29d92742c1b46089c8f221650a62538222264c50569263fa260ad44cbb12346c4f42854315a27c4b8244ad1fcc315615630d271272461454f4a1a362525051f262698a08b0a621614c52324e859ae5e854894a1e0a0891276718ab2a40911ec4c9c6628c347c0f630d1f1369789da4e03153d24c9b04f4935cc4bc91ada152244c52cc3d4d7054ada2da5592747d1b09e8528d72ac71a3e28a87824d1f46c9189b13149d0b31d53))))))
(br 108
(br 137
(k 9 16 0x21e17e6b835c609262462466b9862ed3f09133c2a29f91925e9b835c8b2dc9121e5441c4d71460f6938bb12e2be176939151325d424d071fc858464bb16e11b24caf12e15e0d623cbb14a6186b8972cc2ec6b87116e42c42cc922d3f2f443c27aaca7e4a427e4dcbb504a904a8bb2f4544b11612742362749522c2c44e902176254a905d12a544a113712e0bd24c6792318619e9b92227e46cb70b725246c4bc67ace1329ba1e26e5d82044e92611b244c309d25457cb109d2dc104a10630f62dc9935cb34d44cc9b96109d4d49284d49d11e4dc4dd3d4642ed450bb49d170bd12513f2da9394316522299aa221eac82dd512b243ca1ac21222dc54cc096624e43d591612fd3509397e0f6a79331694bc618878b69554cc9b2c294893848aa22ae6096911b585454341262fd551332be2244d89788723e0ea2953704492226d672aeaa986122b1824d51055c9d544c326e0a3544873242cc64859ac66784f49793b25c30d5710e4dd0f0c945d03)
(br 97
(k 9 16 0x286af8b39394fd3531c868ce2725b9662be10d57c11cc759c8f4fc5e8f52ed211451368689c9664d423d3b4dc21c4dd0d0c9484cb13a86ac22ad2513627e8c93d2ce21a26c5b886aa24845d5354dc26a458bd16659ca9a866b82255914311b2669aaaa1432456309517e2244599210d534a0859a6a18e484c90b31d5190aa8b31d4b708d9664fc6388da1a54c2854914323652c50d572a6909ae8f8aa84497a2aa638c905735c5446385e90d23e9f95326a8da4e27c23e908495212fc31d610ab18e4d850d1b0d71629085fa6623e9fa321214bc93893a6611e9f84a97e86a1613a14354c54d235bca49612a64a535033ace2a69b8b74cc35c5ba365989a94927c23ea9838859a6a9e8498972fc449492f42cc7a8949592729b91f0c112a9a94931c46c2362ba6e62cb382be7a8b346c23c6b96754c938ac8a993b15d3750c50c50d4d26a8f85e8a11372c48aa929082fd3509f13615cb1a8616350d8b2be2a28d8aca923524a4a4939302252b68bf4cd0d43c26e4a84e8529412724544e92a28cc70a15242aa43c22cd71374e44faa62869f8b092323650d1904f9614fd0b04a962a497a0b698223248891a22b194509d09127d5109f11b22ca1099a2213aa8848a722842854549c50c9493924a47d594350712115f4948d826d5b27e0fe2924949b1252369eace18e9a9661572369292f0974349e9961922a68785eaaa266868a2a7a5f89a8a297e5044d55914128a85a3e24a5144bd6313313646c1924d90f4845247f5b41fc1fccb19b0b119c5293617f26cb30c92fcacabe1594944ec485594441363faa612357d3d1a11115d426d5f56c48ca497523646826c9eab299aa215632c59865ab227d354dd03)
(br 122
(k 8 17 0x23c9d89b899a0e35c2a4bf45ca494345c9c9263dc2ec9f19e2728c867a3e99966242242879160c131c9093603dccf2cd3328c22e2fc2cc8f13649c8fa665583f8285370e6292a99292ec4842ed3524e5585992128c286274b31761665099e2722725d982918608588a51322ac29c930ea4e41569c922598951521662a49b0930a3936558a716e126272488750a79264086096e2acb331c2ee2c44dc8d484485530a94fc48cb30d71668b85298e10a10a909390aa4a9768d82ad3724e4cc4848120e2cc918484a39162044849546c485490979261265598e27c28e998bf8a49ae2ec46a4249c49c4e9334651732c2645582ac8f17e0c65384096610213e909366089c95209c9566089f15f2942ac8d12523e46c908912a4c70878bf544909492c422c5588f23e14e528a133c4d45452114750c4853325e46c46d390ea27292827d350b12351732d03)
(br 107
(k 9 16 0x13e2fc9090d1811193251714917e4088c92731c1ec448a51222c44f97a08ca765e90d12312121a27a5eaa222c5ba1e27ea184dc50d3d2543589194315e3e89391e24650a2e5d890863a0e22a8f94626c45c9b81ec7f09117a17a3f89327a9a8244bd1262751907b1322c45189d09f93a5597e0ce272b18af27e1629a9769180e65da2e24643c9313e2dd432cc17a1532f56f0ce26a18c46a2e2dcab04d8c614e9198e26a22c4c88513a5baee27e21a5b85ba6ab5827e428a12dc9ea5e2a226a55aa60fe4f48c94348c1625ba2e09e9329a8a50fe464c72cc27a5888392a588a748c5083194a0c69d88c9174bc4f48388691a15e9a858a323d82949524227ea89352322325389b21c14e5e96e2a66841ac4795e559768d85b80b64f97a2c42424596e1cd4304f97a2c55304a9622f452976046d6349458d2718c8f88f8e655849c5d97e918908a1a464d4869268584649aa7649c43563046a721f4ba9632a2918b192342c20429cc70992cc2cca10b32c42c4bb5144d42cd1b12627ca395f11948c8389e9472b646c9195f28a26a46a2e2c626a918c742d8109a93244446c8112a26a524b109b9621364aa4222e47c5993d2856d0b09111268b827d4326e908b3294cb)
(k 8 14 0x33d0d16e0914bc46ccf2cc2cd2313f23611e5e95632c32c9f0b31965391f16119447c8913732c32c584bb17aa188d936a2925059a8a31c4d89c97628a6586389c97a2650310a9e863885a7e45d072944dc8f90711f24228a658b3089136998bb21652ab21561565f847a360ab2721d49532c1d4b311b22e25454847956488488a10ab26e41c95047a860f25397a236484c69392a424cb32ec2ac538a31761462168ba0e0854f45e9661765b85053d0bb41c5b883a166385d8aca2e4e423642cbb484cb2953b0bd10d29ca193707d2fc41c41cbf156136a78558a893326c90a1a18e122a9a3e8582ac838c650c91a3615126c2a6a1a3617e8b84da1648c4dc2dd4324227c9d88daa628ca708c922266858c712a21a548bd27e83976232232408409171826384f92a18e2045d85793e9084a8870954f53509f26650c52c50d1b2662668593621651899a8a48d0d32d27)))))
(br 96
(br 122
(k 9 21 0x4f8a99350b318e8fab22a646ca91355e434ca9a4ea288f9252662064cc89ab21de93a8204f8ab49c0d22c5454cd171331334f4c711f1622dc4f9274fc2a627e89a4e0c32b4a3a3ea084fc44b325c45ea4a13a24ebca6ab484cc17e7789b2864ed1724a13e2ac32d171368186991719693ad248d3115304ea824c559236a884c49293330a5c48d86993f1de49c8d8ab16e2c8bd5a45e551042a2e31c1331649d4fc2150f17a1e44fc99942ac805d49c99aeaa693288824d532fe21e21e51d790d3186568bca4ea290114326a624ba9311e410f2fea29010bf8ad514a3af2449611a429c5d8ad2a62eca084793e30c851a45e83c8822c41e41968b90f2064f8ca10a1c8490b30692b4590da12716e1fc851d447c81912b48808bb0590711e49f16e206558196a18d327c51d030a743c30c8fa024488f827c712a626c2ad4740c30cbb0bb4cca15641b417a8781ad3727e08f40d432664fab22b446c2f29194349c126bc89f1762ac4d97154c48c54d1b62427d5951431c50c9d91e46d692a52100ea4792314e5d86b20610334c8b27c438af1350c72cc3890724c1b45e82cc5708f27c5905940c2cd352ac40c24d1b26c1864f8479a632c4986195e2424d86196e24a20648c5926646c9384dcef484164499592f448c8192127cab22426a698cb09aa465990304d8da126598ab16e14340c8b46c24c40ccb0b72ccbd26423c1e4438e646c9783988f13e2cd2314113e1d4ab03487523c0963887522c4383c9366183a8730d223c448a720e43c932b424c5d88b11211e136498c70c7236818da2cc24c4788908f27cad081847a3648c4d8b31b4ab2a539)
(br 97
(br 172
(k 8 14 0x2242ac50a3e4c45095e26c1b5113bc44c4d9662722262528f9113bc9f90b5c409b2cd0f09b42cc713327a2724c48a88a939125225335c44dd1f40c2842cc9493958414ccb27a9a84782cd0311eb0842ccb2242062986490315e449de1372724048949c112a182848f4dc284b343c0b715e4586d0ab404891668f84784c48f42c23d0309b93e639369085ccce89baae9a82e657b3255c889de31d070448449de2728392210f164348a193341c2ac4e48f2424a48927c27c9702391257828a7786d4a4989212842ac5099608f9229b8a12ccbd)
(k 9 17 0x1754d48885a56121a4f4aa9712a2948a88649011769da422c220e50c20647877a6eb18478224bd21aa1a4e26e31c81877a6a26a9395a13b3bcb31369c82c8795444e51106d1134349aa0248816324eb4a8244849c6d21a20646c19cb306b49c8397a20e9da723244a4585216544a45a54144c48446c90ad244420e5349ead2b1890a024a458c8385689d95e2664f9de2064da7216953458d412424a446c46a7286847d210bea72534ef12131c504b29392f49e8778ce2a653450a1a18e80a4e34b522f21515e52120e4348991f504435612aa0692f53d26a54410443c808d226c44a4220e26d115a44fc4448f93f11286858449cad3bc8f89b4845c51513b4d4127484852a207a448a12f529042a5223e1de27c4da8624e9ba42434c95b447c9a84da1a0b49272f54111f3bc89093889505792a21de2b44dc9f20290814349c8915a908b9b12121404779362025cc4d9535c41369097f5849e9692a26483bc41c2acef5cc5997a2a6b289392355c15a778aa88f41d3b13532d3909f10113e448cb155202ab8a19361de2cc63883a3e55cb89212b44ec9f8ef19655d3d4a54509f1de31c8184da2a11f2164788684f95a8983c9de1de5984f8ad32c31c1b4868939762b46926d6912704d93e5151315a4cc9191f4a443443445a264848f8c71de09b284658710932b5030ef4f4c912326e24ca183bc979222b49196632c4d9274e531))
(br 87
(k 9 17 0x20e13e65a6611e2e65d890a1a32d2313719654c32c8b50c1b44d8ab041c635a49146c176908484598a12ed291694045a42ad3926a2cc584449412f4912667793722e252838479221294cc4e5232cc2beb493324224e48a360bd1de4895632c49448537139245036a41532828d85d9deb48779535448191526a0cb32454c91976126a188fa0290ada08f20e03da4ea99de2ccbb0b345c8f8b289ba82156a9a0622e65ab29d826d0327611b242819260f625249a6648c2ac46cb308891f5a424d3940c9192213e2cccb00ea599268d88da760b34a5230890f2282548c907944503012664a4281855a364d83189f32d6d0b30ab13b4948a91f40d5953c034a02868a95341a4aca7a4d416d29e9994b43416e999de2c29aa5221a4886495920624613248a1a4d44a4bd54411b2440932249143413e44adab49290692a4aca82044ab22a49aa6e2824790d086ad256426c99445750aba521665ea2a898348b10692f424c2b45e91e0f25883c93ea980cb27d2117a3ca6e09f09105d90a1949f1e440cbd5a45a4b74345582064da4208524632d211229b84849b12255855a6a0a14846d17a17a1367791e0da09a48a1a6483bc44c6d05d8bf3bd3321410d27d332462b47904d9de2cc4586d2852909f0868ab11e81922081a1a488ab11e36840c530ca5e8478ab1d42f4ad4e531)
(br 137
(k 8 16 0x162324bb05e847942324bb1a60532ed112064f8434a115a4988884c8975a42755915a5988b90f054a024c8c92a621a4dd0d4bc4cd17086aae24e515174c4a089b91740c21ab489b90d1e44bc994449f03593e45c2064fa663188688baae21a98a1613328a28a97a2e49855d4526221a7796e4d88a88109aa822f4504c488fad25653f22ea28a093554411eb7a2226a8d84e91b40c8709f13613b4d4a90bb1965e877aa609f25e9984f8b749d0d4a43bc1de4d83d9665b9071294dc55c4c4a6935404ba898ae21694c4c92b22d288a2e11734c4985697e1a617e27c932dc0d221cac91e284648bf15a5d84f8b493222eac9669f8869531668d84989f11b21c0aca229993e4bd37069a628ba0613127c8584ecbd21612642c9f5fc1de9491a26281826c9f16641d5345473)
(k 9 14 0x24c2c455a2e28645d0323e166588bd12620659ad22ad4f04fa06444858a7a3eac8a791f11e649531ee4e52340c858a64548b885ab20c540d6958442c2ac63a461953d064844424d2322a818a594542d711694d4a70c93125089a8bd10d0935c5392cc4106327242c5595a19624232d432162ac2144f91117a1562fd17143276778658bd484214888bd252879a60ef0cb1569ca7a2a28392148c47c18c4c44ed0123e85898a4617a9c95611e29e858f606923c3bd1117a21a538298c92840c65e95a5d823cbb04788f9de448992ac5688691f1113bc9c88fa6a539a648a4e1031ec434811a632c2050d45c43427ccb42c778c711510d19c49454cb106d2849f15a818f224208f22e81850a66206858284730470a11348f18e3693e24214340d6917e13327d1720418e9788196942c2722d8d321a2fc50a2e498d24a440c14342d5f48432c4848ba1631c2ac408aba2e26e4f84e98e435031033bd3332414334d1707b1174cc5588b90d52d1115322e2722dc50d454351b04793e2aca106308121a9894142c564a989b8b721621cbb55c42c2b65592528607b4c48145c3188b91604c95699899855a164f88b0c650d0d04fa6607f4ccad31ccb49c9b)))))
(br 144
(br 84
(k 8 17 0xad9a65cc8588ca461a64a54323e08509f2f4890852cc0575150f15627e5d9012fca50c68d31e4368568c946c34c7b1662da254ab16d29a2da5e89511a34b1a0c553501035869634ad1251b41ac64aea9d8558718bb2f41ec348b353c6490a17e4344cc8f0b6a52434d30bb2ad270850bf2326486d1035d417692858a329c847a9e1a63245d9174044f864836976938fa03e8f65d94a266232a188b9a627c53d0316638d592bc093325031ee42c0a995ec097353c81a3626634d2726c14e5e87194626c23d4f31c5689b0bd29c930a748c08722ce311e0852ea53d0331c9f0c71ee5582ad452c40fa4f88f2bc17a8d96e15e4fc50ca9a364cc4f8479ee48cbb11b29e1569c9661c611721c21cab1494ec2ad0322c15abaa4615a1565d9ee17648c5695e5f81c65da4a48c5583e81ad456353912609b1b49f10213e3884989f2b438c948a2a365b8a789310e2ac1c69c96e1c62dc5593e4057534cf5)
(br 100
(k 9 20 0x3c842a06819c62c49b92f2a2162999271de2be61d0b1e450a62216ba881881a162924292722ca291b13b0ef48c719032364382fc53c8f1963bd2323e196a58988cb4cc1b4588a10bf21418cad05dd7f4dc4dc24c9b54d4f06d07d1e50d40c26e6590d2a61de2ae5f8cb2ac4d85088ca465da4e2062f51b0bf142162779530ef10a1de478bf2ec5184387b146658a983d9de29c9ba069d95e1530bd1421121de5095e9191f2aca188f83da469d89304d8c623617e1164f91ea18a182f54322c7317510a13154ca295a1e4479262b655c22c9884591e12624a428c6a98a98e65584985590a91a1627647c8585848f2524dca2a862e68d8559512362bd2332c4c487887a861ee9d91f28cd707915a28426c8504c485284568b211e25c7189b1461f4276515490f260429244ada1a45b47518446438c7915a224b10568b20aa2f8518d607a3e88f1364c48505687d10a49c610e31ec174690ad124a122c15e568ef10a08543c9f9331961169d91226e25d0318c0e611e3c9450d249cad07d2841e4890aa4f8a49030794eca291f31c2b20ad4c48f91b5a42890a09b215530bea62534310850a19310fe42ad254c490b72a24fd1507915423e9885507922ca303cb3261c47d3f0ab545272542627184fce315e0b0a8a5d4e322c9394212a4281f4b11422545304a916514ba8af1752c4bf0a28ba15e1ae42a920ab15e28c2158449d39137454891b4c3)
(br 128
(k 7 14 0xc31844286b8ab0af33c568f51c64589b30c1867193303c9768593e2dc1b49484da92599420610da30ca10f24688b90b08935c4d88f30c224cb0aa458678cb17e428c7166528524ac8da19e428ad25426cc508b0c323c8f861a6e21e27ce32ea2625149c88b9275d47189c8e343c6d0c32761c64f94512a8584ec6d2da53c32d4d46cb1)
(br 88
(k 8 13 0x124d71121c49886b857a629c84c5390e28c90f1252622faca9c634a4a24ac2945038d3b1a5110d75d54904a8d24d88d46c4a8d21ee2bd315e44d8d75f471975524388349452622fc494e424eca8938d70d74ec7d2628c8a486b93b06949d390c30c349c18cd727ea29123681f45e84a95a11729a116a2a720d35a4ad1a44e442c731026ba6228a388618af09b2b4246514bb4e47a88a83683d03f902568d25142553935c092a285515334d0f5244947784e47d2ec0bb2049b0bf23c4b8b69164c4ad13915a4aa323085289b046cf532c871a629221c939862dc3d42b4c30c326e34d2743c0f54dc3d54725e42c9b38c14738c43a0645caf32c292464859c62a24787aada4c4bd24e4f87782b48f2326185084395e7189ba4e19652827d372a646c9b0a8b1a7a9762a632d3f2a61129c8a9aa2204bd0cb1869b82b44489b54c631391422245d4509192051b1252364dc6d1373bc54c9f35c79)
(k 9 15 0x6b845a1ec48ba49423e6190f1761ae136389115c430c3bc9f1ae2467b8a1a3643d614a4988948a395e09b1a4bb0b23d487822c9f0af2ec3a97527e61ab217a3146186b85313630c45ce32ec4c432cd70d730c9f034a761f4ac8c2a9e4c54709b1ae87a9221e33c5687f0b708b09f2dcc3224224cb1112b25d8810e31121c8ac8bb08b0e343c4493f2366184444690b30c2ed59524591270cf2bc15a6594a3d449c9d8f52ec2ccb713b2e22ec879270ad51411687ab26186188da1e3ea524281b4568bd1a4878d70b217a1866b8c317a2dcad47c46d0f0ea161634a294910a5d8a28f516422c4d4f528a3690d02ed3f10f22cc315638c5b933246176579de948578c314535c35c590a4a8a49c30c8f9ae9489491b43c2f42f4ad0c313f3bc5b84b97a6b912c48c21271ae524a8935624455311ea2622166b847cd7262c4862a7649c7ab5205c4ad30c1c65699631442c7197626e186a99ae989750f52364449b81683938c568a7ae21ae0854c4cb18a40aa20d74c5495e454471851a9e26c2b432d491366b8528ad12326650d6d49c0ef30c5eada7aa5213e24e658c30259291c61d44f9862dd0f13b13326c4350b0c338cbb56479)))))
(br 138
(k 9 17 0x13248949282156988488e209115930ca4a222dc790ef18e9488890222213e579452260f21c628c599320b21c4839194e4a08579032664ec93a6248849c99204bd14924e5688909ba9216d524d71514ec276a4aaa1224c89b94f1ae41c9d8914e455527054cef22e2f51104a8d24d45e95a15e2226b89b0811ae11e248790e62066195aa488190330c5d8819969b8d304da2e9993b09b13730c1b44d97ea984d8951224ec249332ad394c435c52440c859650ad0bd51488ad2988711a44dd395044dc5996d0488a4a664e4bd11f32a599574fc4fc9b8b1a7249c49d332824c4275133bc35c35d3b0b8a6e89832d131692f51b0910b35d49c9864c5354644e4892c427c3bc40d3108d41c19630c59a6622e40d372364d85b8ef2bc2bd4f0af4ec4fc77a4e03fa46a49ae2064cc91444a10910619430fe2bc4da922453704f8bd4dd291351354e45244f9172c4939591814a44d55141c8f8508399352f51304a84aae29a95129226a2e24d42f551244408b12924f846cd72b230c9398e8c88592723e2a64ec5d8ab11338c618478559c629c5fa169f842cbd1eea483889b8a495a4a83688995a408e3056a2632c718af27d3513b09a98628e4bd0b1224e92710b4fcc70284e30a127c4a9362665593b0509362b50b0bf1c6658a189b24457a2e28613e1222ac9518e2044e9364d42864dc9b5440e64b89b44c4dc4d85092e1366398626e2ac4e9352bd034c4c9)
(br 156
(br 84
(k 7 14 0x7d31d5313e7a9591c4c082ae5288d9ea38a8a24e9d84358d2bd2913b24e5889392213e0348bb4ecb1136162938f56a421a3d4c68a7aea5f5912825943d5712441751ed3b2ca27c4ed410913d5814644ec4a455a4e13b49c4ed1729e578879ea09f8d353c999172bc156b3859aa62ec31cb73d445d3b46d01)
(k 9 21 0xbd23217a5244a9ea07114a2551160432c52a020d748c8d84cd372361867188ba02d485e8634bd3bc2f4e30d713ea482aa060ca22e40ce31b53114a588528c3162464b89121ae1628393d21a21aa782558d08693638c550951b45683e97a988a884cc9b18698ab26482ccbd08b92a1de41c4f4d723653c2ad2722e5e88da6a5885594f2864ec38cc324c17a2ac4ecbb1867793503697a4d51b13b38c16255a2e434af1353d41de9182a671a465e895036a460ad48cbd40c2f52706d0e328a5ea2e0aa17636838cb8a4645cbd4653111907f4cc369174647a9312ac15c710e326640c698be8bea32127434beaa21869e9562c8989272325189907b03da323c95e0595d4435070c3262718839ea29e8c8fa0e31ea4c4590e21de8c91721a598478b30b327ab881648f2f4a50d707d07d464bd0ca104b10c30be91933a2fa9890d2aa2aa8397a2466b828d3d236678aa94a2a92a1171714c4262bea7a5546d08393d6642cd1916416c9882da3241c5543d2f438c9b84da624649508ca0e4bc2b2c6a0616626ca789314e8d8498578bb4c459a2e8698a8885589a84c477a4645c8d8da4985d8c31c64a89d85392a34861a1a15623208f3bd2322e3691b09f1de9a81165589b1268d88d90730d0d2bc46c20e4ed35119544d724e4c4998939312ec4c4a309ba2e2325584f8bbaa6918a338cbd0a729e14e14e988c35844348d8af26c26c564c328a4485c436a622548691b38d0332454c8790d05298e1b431c9503d98a24e444c34351b12721e9a8638579764ec718d30bb0da4d4b11431261669993b3151740491))
(br 162
(k 9 18 0x26a859ae10b274214859569185843bc5687791631c8513e918214ef47cc31130bd14c5f8a49361132f42ec4112327c284931765e89738c6187790b24e0aa869352ac4d88694e4888183da9a26a1ec4907b2142ac9114e4e88996922e13630d4926a12635cbd2b53105692632c5082b4c31422049891311326c851132f52902ec5e8c913521c4d94217a93824621d812b42849f1767a8a513d0a9a368f9432ae23e13e5e95315355d130a126c46cf50f52b5710a9a2646c2b51f50529122548308409ae45c4d81aea48a49023d449061935149204ad1923487113553415a2f4368d248a622244c8a92c414222e64845c9f1662c8c713114922c1764fa7e2cc63ae2428699594d4244508664c71222dc5f93252464a1a2523242fc8911a2c4214991b447c9893519249c2d24fd130c94c44fd2f20e29285897a1e4a4214348f527e9393e22e1322c86907b22ea4889a5215a5241ccf517e8f91b2cc30c4c864a663329384c92246cc7047cd714a4c85449924c3886908f8d2488429121925081964caea93a1a4e82365e45a543594a0a4e4a44cca11270d345d3b11b24c17e528b347c32421699b0214d15a5d89b192b2894aae22e5f83d8bf4ec24e45d6526a5ccd30679a62cd1f13519219e9f926899490bf0e30e34fc21c9d8ab1364ccbf45c69869a3e10e34c4f8b10d32dc5da2618e27e45cb746cf52a501)
(k 9 19 0x4e97129e564c0844d3527a5653305d9628d8f5038d1321a57844cb14fc23c23cbd0bd4fc4d4c518e9d8589ea48845c86b2293889852a7694843416621c4113642857a364fd6d02093d2149294aa089d8f5524276a495922649cc9052a3e1332bd172a643c2bd1b13f4a4214910b389d8ab4fca98c746c8390b21ea782dc1c622d3f296a6a1a29a979572d642d0d1c64ec8b9554cc33c998b38b72a64fd2f13f4ed1b13f4641c69fa7a21a94a260c745c10a99a7a47c2366388da7e949ea1734fc9d917157434b288593f14134c86a3e27e7a9192aa1432521a65953f2153d49d010578fa07793f3d5192061021964f8f215752535132589411594a432ca38524cb09f4344343bd472fc990b32ec34c5990343d1100b292886a4eac8878ef4a5111295241e531284292444950cb27c56446c992cd010499de25410a2bc5084fcc321ea49de2041012bc9f1969a849c65892214951f449c94893a32ac854cab857a4e778495574fd3110f24a24629c5249b4c4ac89aa268199204cd130bd49c17a938694c324e9288193a31a868b2aca222c42f440c8985e9de103494494bd0ef48ce31732c29a93d089a0649c95092a064d9924342ca620baa6a24e86ab22cd0109e849d9909f434c50412f444d59444588c926448c30a91a4e34c5988897619213e9ba6626e2fa2fa5ea4e164c30ab1ae1a64f84f98a32461824624cbb44c2c4f70b146d7121613e264649161112cc858c315a2c861861962186698618932ec859de0c9584428779560c344d3713346c718858b3264bd4fc30c30c938a09ae5e830d3326e1469398a13e4c90b4351924551))))))))
(br 119
(br 100
(br 113
(br 132
(k 9 18 0x4a50f098a528585b53145c4fd132e622e11d4e57312942c4a53f14f44c9314253c9e8a9a8651c9f824d0b18687a5246414f1429f824d2950d0b4842ee2e26189f0ab54d312428b9250b711330ca990f2163b8a9a6eab84943d95744c13e2eab38b744c5d52518a98827d131869484fa422aa534ac93d09f514b49390c318327d2145c2fc27cbb16e2ac568a747414eab8911860f61224997e0b65b88f07305086b55cb70c62ae3d92e52c1ec48494aae2445393e05b25c25c6911d2445089d2ad0b4ec16e9d9571570ab4f42ae98a764e5170b753c2dd4b28e13b27ca99394dc48430d2529e52c9c93109310e27d4743d110aba1624a5453b2225144ed1327e15607b2ac638bf13e3153b11151c54ca3a16988464ab09f1754ed254dc4c42b4508bf1562a53b09d93e9b84f98a90855561272276a18a7a424942ad3f47503023c7f28e21c9f93b05f10ebd84f47f11e4889d2ac5ecb18871864589492625c2f63d8931866381ec4089111e9d89b9862f68b97615606923c5d89625c58c9310e1229d9ee12a0f64389d12e0f67b8c32dd1f)
(br 102
(k 8 16 0x4c49d1392843dc55d491295b454539039aa29095a2622847b0a92947b10226c18c7d1120d21f479139284284499031ac43c25c7b1dc1ec569391b40aa0ac6b0692741ec971161162764497515a36aae5884941b5392c481885142294910818935445484bca8834a422528595a3083e89d4c4488a491d05b0791ec4d89d90f24c45a7210e1b4458369265685a4a9a0655c5d53b494b109090f2462747b1232524e48b0e65094e10e2a426c5489d12122d0b09d1ec4985694a2622068589c92924c4889889148c22ca10a9484a731c1421dc8b1321fc1dc22cad23c1f44786d1172b4638570ee4989c887926214509362a24849f0ad2624e8878ab8a10ee9893b09f136998988919269f94a6184eca510b22c4484eca52924889909da624989d0970b61864590b2b44bc4390f2462428588593b40c2b426461122286a883d8fa4c49329cbf)
(br 97
(k 8 14 0x1849ea320f698892a222320bb1564288e892a1e2a84f93a1762ac5d5244fc9992a4889f91f0bb09d2b442c9791f4fc58a9213a8c89f89f91248c4fa5227615a2c5490850855241ec9d285335141a42ac18aa48a4962349220b19564884a9628884a84886d11e254b116e27c7703e8bf244930a2a4645c999429c83b81265b90a10a5584293631d3f09f9762763688603b89f23a5b90a26c27cab0fe2c455047c892ac1dd451b4638872845149510a1624d85088527c474ad22c26c4ecbb0932c4794841fc254851172fc10a4ecab2244989d089a6245c26647a3e18e116989262629d83da22528458ab2642149b9112924d89895113b48426c7729247c8897612a21410aa89112644dc999365b84989b1112744849507108b255231392240d4912c4e5)
(br 137
(k 7 14 0x4ec9992921e1269f89f84f8e62ae1312dd332742ae4fa0626287aa22c2157275311532164ec23a4296e09f2152f08521d5110f17e2c4911311a243ca91334a54509f1262444e89711611628a4f95204593e13e9494a4444896226c2f4c70998f627cbb39417a9d92f2464f9222fc5684ec9f17e1eca911613e18e979362760f69797613e8b84a4a92dd39)
(k 9 20 0xda588204a70498d504d1f4812c45084649f2ec27c979a212321e4f84f91e42c498bf2f5510a29762fc9d1030f715112c29292a06bb89d94e27eb495618a4fc22d4501a8da589520c6ab62c49ea224ec4350326643c40d250a8a920ada924cd7533a634aab564f45447baa62a65251116f4ed2309f14211e5d8bf0ab2c5174e448cc68bf1521d44bc5152322255848cab4f44449d16272855842d294fc13e45a1e4cc27e549691234f42f4ab91f30e4ec7ba5223e4e89e92217ab09595142442f408f27c1c4ab0c61dcbd2442c9354c49487913aa888f8a28a99452768b8a5a1e4cc9791f4c41c498898aae4ec8fa527285a487a620c6a59292a28894a22247c9281568fa8a9490e0973945ad2107b2142fc4f8a194e45c8f91614539481939242558214e50a892e9089098e4e53b01e458a0625c2253b12a90890aa213e3324845eaa24c4850ba899544a39592522526893908910a909313947d040c499a21dc388558bf0ee26653a6228ab09ca5284ed6108926e4f450cb1524ac8b093d604688bd43c5288711624c4c86886890e558b110325c1dc4397e2620d6558588ab27c81081a621566894e10a0d65592a09a2c214e6a8aa2c2a28bd08921549544224264a713107b0baa28a48a8a6217e9da0612e4f453a7e5583d94a2c4e508b06d24c22c6285ea764f84f92a26427a5443593f2f41fc9309f4ec3dc9da060d62f4872ac6383f81ecb197a4f84a9625d840c6d1434ec3b8931494c43e895093434a74e491474058922122a883ca42818e51212144bc8190f08518ea3855a7e49a3a1562a49489d22e13e4e4b1090a921228b94216345c9f8a3a1e316a994b26e4cd5701d50d2448789d44451c4755325e13e19cb112f0f64cca98a88ba53a069884c48b93355cb991d11d5240ab4754726681ab229209d2a45384e9629889890f216ab8a392115642c42d2511d1694852f40c4bc949421223951153c9b)))))
(br 97
(br 133
(k 9 13 0x232608349ca484932249b2c44d93a23e4a83b8952854514a23e15aa4a3a23e84961284839424791f1171421168f95626c5848391f0734ec930bf0a526c558b140c214588991caa489e2aa58455a422845fd4b17e9d83689086baa24284cc850572849d1caa485092f14952c9d8ee10d11ea589f95643d1f03f93a434398ab1191364ccc713e81b06292334988b1149285452847723e4ec21450c8b13b5d4d720e1422b4c74842b45583393e26c47ca130447d09052a1a354294c70612ac5889f40d6d08694a26c5f8989492c45249f1452a25084789f14247d091032124fca8884a2e41cab244a195a1269485320e212558770c14f4a288c8d514526c43c8f1452ac9e83953b1295141dcad95a2929e88e232232358ad27a14cad8e6d38b882c5455243b8951ca19a254a48e54645688f4a492847ac22b22b91d1290e6a28458e516115cab4848912f0b125e8c92513b25e515210638be1162b84996e1fd295ec10a4489d1612ac2ac4e95a1564d8559290b73951913b2524781cd211568387727d57)
(br 153
(k 8 14 0x15a24c5b89f56c2243f84495e1cc4f89312c55c8f26e16c6389f52c498ee13e1d81fcb113727a5792255c40d2123e4f422e57a924484e88b96b2bd1909f15e8384e8b72fc6b15f0671264794a162264775ac294bf0932dc671121dcab8b9a4e41c5b95e10a2bc6089d20e50841caf29240c3b89316ebd8a48930892741dc1dd212525285096e2ae2dcbf56c7b03995e24c252578499aa274bf0568890ec9f0c72a614a3d8ee2b62da465210f615aa283d9822548f14517e0e65b8a49455bc2dc5fa5211e838c71ad3b06390d13a4c48789124c484a1121224275491391395244e84ea8a5883c95709327442a524d85243989d22447c2d68fb2e9b82bc9ca6e2753d13712a274928c109d0c74ed5f4642729b98f3024ed07094aae5243045b26c2144e89d982878a4850ab2634bc971302292b495128a26e2748688f46425e8684d98e4dd395ccbb)
(k 9 19 0x4642acbb13e9d89d8ea1fc1769d9129389b94918a2768494545c2764fcbb24e4e4315094bca58484a540c2729b9431565881769891e4d45cc62a1a2e663a2607917e4582c48b276584509229189391928a2328490329217649d112740951370c45726a12a399220a14dd210908bf4dd0912314a4ec4a857a424785790717e21e458892741fc2248b0c111691890889a7243ca182929b9161ec87845a8a4ed2323c12a6082bc8f394491490a112a1f5111194c49d12327e4bc9381ad031f41ad3b20e5596224213713a9da5e1834dd2709d91e2229b89d43c4bc50d2754c23c2753124e4e49793544c49c475072acbb54444c43d1104eade2229b8ab28a2b6a496213a35856d492ae4484ea8610f2c410c358c73943064aa129d811ea4962162888fe08b0bf21e898bda7613b43c9fa464e93924c4d48894927230236857981424c504e89d98e1fc558932544d89391e21e3989d912212a1823d134e4bb4f449c5dc8b0af52c49d9b2a657c0f69c8a1884a7a544a28b896b4e42fc52caf0bf24ce555d1314513a2c43fa462722729193d1355442fd5727e0fa31448c9d52d11049a4256c2da90a0e27ea285fa5e2be878a29caa4866945053049d3758489089524284448932b424cbf48443c1cd3f2724842ecc14d42ac3e83597e13a499ca9da520ab2b4524729214ec4ec55a3210f11c56a26145304b88b684aa32a882b88f29a7283b8a899a276a28e55242ac23d3b2529091228a524534ac92912244919434112b993d50c0eea894b0a49192453f131634a28b993d15a31c5ba1e1124643b93f14d514e548d1f)))
(br 93
(k 9 16 0x11f4c42a61629c873182988ab93e8b92f0878af14525eb993727d2710d1510e62a23949327eab844844a7210a9297a0e65785b89347d1d1330e62c2465391ee2725448c93e2522ac484730e510a4e5530fa4f98a29c731514e46387b9511632a2a293f2ac9103e8ab5cc2992614e24c544488e6a1a3a15309127c531560fa274244ab18c2454349c13e498988e650c43c5b85a4a293e978a990f1ec1dc978bf1ee49abe09554c47c9309150c2542f4a71cd1d04847327ca981cd731ec1cc93315090bf09327450c8f2be2a6286939094dc24ea9893a3e1cc1cc6b1265584e89291f54c2ac632422424993311d1cd732bc077474930f62ac13e888a88e6485731294cc14e4f85f926a1827c838e60f69483b9260f6638ab56ca54ec22c4bc57c9992f11eb381dd2f17115c5155f55c2e6938ab8aea98f626617e2b83ba1e0b6b389b16ca981f97e15c9991d15343cc708e8e68389c89c97e8b819c8529a4441cc8957c931391172ae4ed330a9aaeb984ed5f25e5148ba122e605b66d5349c17a938a9aae1822a6aba768793e0732b655d0f05453327e0faa293a21eb082147d21e9483da12af88793628a424afa5e5ba260f758c50d0f054d0f27e488e51490fa50d4514327690a3a13e28a62c7311d24aa9858d312848f8688514b0abe13e878bf4ec8fa8615649a1209f13b18d431432423989d94310a4994a14958ca9854c5b21eab93614a2a292852a7624a55d1d091305330af945424ab84995f4fc10a4989b1571ed871591812ae30492abe998bf44d0b)
(br 129
(br 73
(k 8 16 0x13b0bf54c9184889889d98aa994514517e2f4274ad087962a99021621212c45fa3a242579aaa88c70872ac048ac2408adaa66294e14e136162359560ab26ca1b3606ba7658abe2761ae4ed5b13b1622d829d5b22c55a4614f2765389098e87a8e15727c538a987b1cc1dc5f81d94e9d825c9f44c29c5f9362ea284484a50bf26c2fc9d31c25c539532bd330d793f4741569c814d3b28e90a9e0a8a76a993328e9884ec9f035a924c4ab4bc3554309d9434850912116b4cca1a1a09fa9257cb6a8a27e2ad8b1452d6aa9530ab58523055a4651c99a327b85252313327e988b0922335311ae23aa490916113a4346a8c7464530a4a760710c63453b0a74fd1911917e998a2a1e3584c54519a9785288515635414cad4842325253b09717e43d310a7a8a51d2327ead8a8949086a3a988b08d54844c49a9aea18a793128a4fc8e85fa662668793685810e3b98e29c48caf01da3a10e359212622bc2b5092ad1f)
(k 9 14 0x14e15e3141eca294e15e26e25d2114e2fcf74ec4840cd4dc9d96227551072a6e1129d91d3dc2c414c58a422245686aa3a0c68ca8e4f91f0a395b29c29cc50af26e7b85390e1aa5889d1f45688918a29c9f0af47c26e3197e9181124f902182868989092746a83989f15c29c5a4c128a294d70489aa584548a713a434bf42c1cc23a9998e23a8c959131544ab9494cc14e8ea7e1aa434a2a420969789794909798ea59572a62624348e94f4cd2542c51c8704d05b102434a70a72249b8284d52c49f26c4740ba1b43ea122a2359a228a568af0485511371acaf28a1361525782b8fa2fd3123e15a12a3588c9511f451d3123e8e96211f1ca8e827ea2a3e4dc5793b5444e91215326c10d2442447d10d4851d07d0911ad3113111d4bc90936a391f09da6247ca788faa254c53d2f424a709113f18c52845853a3a17c3989885f159232538bf2444ec928c5a624fd0908c27c3993f13b09d8faa293123e51d1d07d23a23aac88912f27e5f922358a285d54b1494bca9a624749f9368589d83e8bf04f8af1f453a32988871390914bc2faa79614ec5151f04d0bf2c5310b0a7647c978d68e89093726247d0915114f2622fd212b2424a53dcab))
(br 133
(k 9 20 0x15b10904f8966b8a723a2dd4308514c246b09576042b69184289150c398a192135d490770c72851303dd2921e18ab084493a51423c4e95a4f89488789f1cc122478b65384249f44c43c8996e09150cbf18e0a12868488ea1eb1a7607310f54c9fa9213e0ee5882dd312853309f16e89810a8e839a52564a4a6610c6b94521214925c87ac610a2983b89989492e5ba26ab9362f40a64f51d1174c49287b9452969489da7e1171ee4bca493f2a225ea28e6b19210a59312f454c9885ea4a8488c9294fc5144ed3f2149085456313b5154918c142a293112113d5144e9ae919560a716e12329c5b90d50c559160b744c6b0a99563da3e2522b46b9130cd4c448494a8a262485090869364cc31d631ae0ad4a54312944caa93d13e8484a509514425190c713f22694a3a19a9a814ccd12229489a6628617cc594f1754cd210a1a426b92e08496e2b4478e624428624450d092b65389617c54c97847486a664fd9b26c25e61d212126b856a262d858c94a3a2c613258ca7a3284894aa65589492143d5713f12214e244424488be23cab0a90a92ac9aa8a1561cc6aa420a72c5330484732ac8998e09994ecd8428cd1f4898909ae2445b15707d14a4a49f0b71cc6a835956156488909ae1426387b857d434849f8a2a6607350d0915b464a725c2ac15668935244484a29aa31c6689d2fc29e9494313d2c253ca1a62286394a8a4287a762320ad25c27a569510c74c47313d1fc5a4a893d265091511e41f48513d1131ae2b4214a54a4b091906d425451521194ec35c4faa22a2508a2a1e1562648ca124897a21e242334891211126b8538d748c24643c84af6484c7163212224ab13f4351f02da9d96964c56d23484b184bc9d05590a91891a42a28a190f24424414f245452d22a4d510a4853109d8c5a7e43c911ae0fa9084595a04595a908e550d1d1311314844c5452a628e54d1d13158c9b52493)
(k 9 15 0x2a29389da8a27e1510a522d2114524421cc151c4fc45922a395908b56c4ed511829c94e28a0d74e422d2151c9313b0a8a2293898a7a0a48fa348439264f51d0488fa4c42a293939242a38479265785444eca8a72488a8a426b89d9452a24842225093b49d5b2c41f411224d2153c1f42bd6d49c54c9d94a0a55ad450af4c45445793935d2909089e9222f48f1391494853b0af122524a108c93749c464911f427a43a8a0ea478b108b2fc4e95e122498a107d5253112103eaa2a48bd05e8fa4881f5632a25e4b0a7607d4e4a89212bd1d09da622449494a085262a283093d1191124f45153b245490a11b414caf16108f0fa5794d2b61cd210a493b126488a14e42844993a6b9ee13f2446094547c2dc5785789c9aa514544810cd28427c9991e5888b93313310f0e69890d2525b93a1224445884c49d5a431ce508793a245510d54e40d521a48a722a44c50f04ea5e8498a13f4c416d0916b2f68790d1128f88398716f48c5f89c88b13aa28549692ae6385684b8ad13b16d6902da5e15a2764b93eab93917e8482a6848851574e45b5442b69195711623ab585149eab65ed5315726c22c848e54ed0f4a412ead84f82a8cd1ec5acaf0e65b81ec972e62a25fa5e2be8b856d1716c4bc4f85b10d45c55c57abe22e2dcbf21e4d88c93907b27419c4e96720e9484f8b123c2dcd511d1394bcc74ed3324d13))))))
(br 88
(br 148
(br 145
(k 9 17 0xa2aaaa1808b5249daa2a18b8850d510c249d43515551aebb93327eb685ec999115b4a28888bd91628a9daaaa394b05ea4a5b4aa91153c5144f84fc9342c5c4ab296a989c9110a71462263da9613128a3d9115444fca38a2a964447a9160f552c28d1153c24ac091f42c51459a7615130ca78f52ad6f08b08894a3347a8d72cc44c459a614922cc31192f64e4a314f1ea4c48998928a28c3954314930c9ca961ae1ae598e528a1869c824cc350c898485112864e4d34ec494a494342d5f07f182222a891513d28a605391395c41275551314244449c5ba6247c4ed4943c22a28a5e98628ab680da6190e34843a4e121514f507f29427e4789bb0214e7a91f15512122d49334ad11308f1266184984f53924e3d9660448f6a893919a51849a160935148a9566b8194d707119c578ab1161265f85b95a1ae3f835c7111f1941c4bf21c2948f8be99a156a291219a186a29130ab49c8f3956b0a4a2a1ea51d2124e4ec484c090f0b724243d5110f16e2b45bd5551430d3324e21e0b6a292735d6b060aaa2aa9089da1e2924f5810cd545071513021ae3d4b686ba92908a4a2a888a293b0878b744c8393d604604cd4e55b)
(br 133
(k 8 14 0x21c38ccd1ae16e6185288b15611661830c90ad618a30d7d1caa482fce315627661a6a3481c666a6a0559329aa2a0a3334a89451764548111512e5b8a18ad19a528668c316e4e9420ab35c23a1f4a317635d6b0d74d411e3f8ab14621cc32f46449d8b4a7e5ec63c55d355141868793f2dc28cbd8e34842dc5191318618628ca52251f05fa3a35c1c46b86b95a36a421e4514a90ad4543946b93215a6686b9aa448a884e88b2b422c5695743c2dc56a7e1364545289606a728671572a66ba9e0d74ec9985ea8626c5284b99a7b84d90f19a35c26c668b60a61c49727c93)
(br 113
(k 7 12 0x4f8b728e9985b8934fc44d0f13b177222474af1861e4b72ae54c498aba22899454e41f48eaa223a4ec41c2ed1f2bc4749b05694747c979ea90a7227c4cd4723a04b27c40a7611630cad09f4bc272978a99ee47c870a29391424f8751ec4e447c8995a498a995b14934d0f33425e908c347c1c4a55144853726653c54c5156b43c4ed110712229888791f1451329d84ca5e276999430af4e51d05793b59cab856a6a08b55ca52221264ec9744ce5)
(k 9 18 0x49a9266866a762765289d9ea2a61ea979361ea9384653b2dc4cc3184e460a662045295b2224f83d83d94a4e49996615a292909332724982393717ea18a19332dcbb0bb0f515e4f946152274609212725587282fd0745455d211574dc2dc22d375ec22490a3e11211652a4e28a334bd82b55143c5ec879ca16e60822c8f95a50ca48bd9ea24d210a507b1267286096e44a7607294a4490f52c126445074e40c143d0709c8a569d372ae2a64ed272be24e9789d96e9998607b1362ec810d70a52ec1ec814ec3949da2217e41c1ca5f90e0f64ec9715320e55c5da1e0e52248a89da726b85184e95a10e334e50ce2ec55cd74bc930bb15e3d45e85daae4bc3d45d94b2be304810d71764e53b087abe16c41d5715f35c1c49724c52d1127c4e48721ce5272b58bb2961ca9d95f1161ea2845f8ad27430e55c878bf20e9c92608e22ca50e517a4ec2f49cad6bd852d3917e88839443d571b456822ce52942bcbd224c304da662a233454515182af849b0e0ad274c388b1822a54517e1454ec454a113b47d0f0c12a22ae9d94552c4ec52cab95e4bc1e4a12229c96e898618af0af2ac27c43d494d419a2bc27d431a5470cd2041eca5044a4215e4bd3308aa92a990f24c5140d6439334741029794335c93852d272bc2349c88144cbd0909474bc4bc9312f2ad1f12711524e98893a9627289a2213a2b45388b0af1334941ec578e22b4a516b30c5583d88b27c9c89993925e5ac22cab28625e43c8712c0ce4f8ab28622616c870cd2b4810e513e49c47d2113a13e9ca222b627e4cca288fa42979390f750c934ecd3))))
(br 140
(br 113
(k 8 16 0x6989297a17e5c575222488929761222ed450a38f519c2ed45133147246a293e13d2649114513eba9520aa15ec689b05530c4751307d5d4a8b4a17ac688eb0a5a444c8e9475c4ba85ea8a0552f5492441545f47d08a988a28c20bf244122599472ce8e9450914c46d09d848a8e2bd312462dca285ba2654a721471762464f95e1aa7a81d53930d2113512151c4e563246021d6b292b193b12c4bc4bc934e44e547171272919220578da2587709929c4e47512e2d60c4a392248d1d13b04b2bc4c50304b3d42763d47d07d59c988b34d453434d3924c4e52327ccd)
(br 106
(k 6 11 0x13b49c28c908a39a628e8195e28e23c4d89327d0309d2ccf501e4b33d4ad0ad091ac613b27d7f5143aa2609f0ea5784990e0f23ea7216609b2a459a7247c859454742744d93b13b40c44c8192124c858ab12328cd7)
(br 85
(k 8 19 0x9f88b926126a288898614752c51d452de2769e85152724222251d3f47c49c988be9274ec305455448a815293a7630d5b34c45430d390f5304262a88ada4e2a2a39151395149ba723047b89d15149c3698d2ea454a2ac6488938f515128a5e8d127c1ea9395a07d27c1315453928e4fca291f2451d0a5818cbd5449112751430921146274d748c4c445458cbb35c12249a3a48c518919868586084c4af1312fc544f51510c151c85a76514910f517e5685e8a927c2b426a9b957244c30beaa22725494705693f2454547503)
(k 9 16 0x2fc910bb09135c1b4b32425687103692221645cbd10e26c7a98204d3054d0bf17a182369520933344884fc9b1a2818c10688cd12249a260cd22e999132460bd18c4f9821825b9661272be9d82447a982998488c142cbb08724e4f96716647c538bb4ec0fa9d92629224ca38bd23e8b84989393e2cd2334c2764d49119a1226087f30c650b70cd08109f35c1dcaf2b63da4622c4d8a39172ec2f44a8ad8a348c4d986166a58598909769d8444c307b15b27d230b34ec26d4709f27640a069b85d82f4a348c2ec91a762a226648c4f5174e427d1544c2425d8a342c136668bd18235c26d0b03d95f4cc102afa265d84f87b22e24e91966a28a48244bd48c272918fa45c90830926254c309998627c2224f8cd1868183d49f0cd24e598d711f09cab63d9862429da4628e204889769b91e1826a46a4d70fa2064cca38a897648ca48a89867a89f851d494cc91859a6a26613e9a90b5a49399a19a182b4812260902a88ada229881829ea062bca89574541dc2ec5992713d48c4791f2b43042b46d07b126409ae18242c5d93e2c65fc30cd71c45446086b8e240d470698ee186186baa3e24c81a9aa2834c5990b16e28a5f8bb11f1ea60a66146ab8998b70f53054b0c119a2ea488bf9471aea2a7e2261228592354448c19aaba168aade14740c2446187b16b35d230b315123e61a762a230cbb4dc9d))))
(br 136
(k 9 15 0x48d273943950301a53f47c9d94f25e27e0d2718aa94f27687a6224e34a6a50434d47098af68f94f14740cc15a413abcaa22964ec7185a53b20626e71af6206a78a8a469084c5034541ae8a9311ea08a986878909ae13b22a369763489d09d544274478d717e13a53c2fc8184dc8d4556d03393a2fd31124e50478ca1b4628be93a4889185b52335c2da9192f2423953b13e1c67a88791510f22a4f9234c4394454bd53c795245e4609490a893ab480c32754917aa889a9495a49109f9862469d9131134bc23c9ba3e49c719ca1032bc61a2a4c89081b47d35c15e34a7629e45cb193b35c7191525e53d4924425e4dc27a55a46b1883a76163246489c66184894749c38c9e89144c6144d93d13758c24281a9e15e41d3b071a46898916042069b85f95609123d3d17528e6a81b424c5597a1c82aa3e89192f5d45397a246578f20f25240ee3c8a11b4c30489864d8a68c3394e304da0620630c55af65ac5d89bac656d154c539)
(br 104
(k 9 15 0x49d6905b0d61c440c578ce27647c66a3a1255a4bb2a40ea23d810ad5a49918928a5a5150a2b1229a28ac49796042a5990a511a29e4cad21a6939ca08e8f28a823a3ca3e44c9b9275e41f4668f50c21256909299a474878bb2243348e8bb514026a8a448cd5a40e20e2a2912bc838899624264ab14d0875141351d13228ac489272aa20b4aea494cd29a5441ca3f8770f6a692a13636827ca55d40f5194351e449c2ec4fa9a3e827cb48ca1b455a4a0da6a952455310cd0a55b47a945394a29cac491d1ea38827c715045e5750e5534928a889b85451d29e3d4d508eaaa7193126abc8f215515e2467a8f2504a693128acc8448a78578f219a9d9c635455ad228a1a68796904a95e1f54d282176aa84dc34ccd1943e8f527c5146a90b474a948445c9090f13e3953f2252108926c4c89f89b1e4264354791f41121f4551151e55110b2a4264e547410e6a84089326d450718da1aaa28a69ca9d81e4194368969084fa2a20638c671252ec2622494d12323e4ec99394af0475034845d9ea14615a1a65190320412456a8a2069b84bc4ed1f246474e524a0a321cad1252464f88e84fa668b89189f43ce333549)
(br 144
(br 156
(k 7 14 0x1230bb1a624c650a130c9d85988a9861265d8919274cc8f1371ae23c608c340c4ec5acd329648c619562461851f4be9a64cc919435e51d24e23a524870931462acd71495140723ea622064d8819426a84584f9231561265b8bb18657872a8a15e43822cc326c1dc0da3b9ca1125093f14706948c8b0729231b469a762465799a051d3b5a4b7a922864ec14e3c8895245bace0af2fc1e4c519a2dd4f474e3)
(k 9 20 0x29626ca7835c8f29e23a718619ea1ea6088e8f53555527618a30c0ad30d754dc40828661a464ec8f1553056d0770b34747a8989435bc2dc2948193b48ca38bb4dc1547a87a95a71aa226e15a61a6a0fa254126668ab1c43044aa622941a6718bf176304810c313e5348f036a3a35c569aa13e15e4747a8bd9867185ba9e0fa35c9d8a78aaa3abc8f5354795a43d424c3346191e505430a320634c49a3e53c92815a3948b146668490cd2bc5d8791251b4e309328a48cab061a3e2de2dea091e156be9250792820690da5699a19d3354d0b7494e35a49b84785691d38c40c5d9820e33348e8da18251c30c85ade1ea2486188f2863d57d07138d510369c619aa88c15a44ec3053729e558a181fcd717e0da6195a12e1b47108b0e33941c6569a62162499a047a76a1982a289d8e30e354493a4abc9120d70d74746d0aa0918da56827cad204cd0718af3345596d0fa1554d14310f1a62fce30894dc2fcab1aa29a474890cd234e31161fc1c66691e2ac6aa8e1a6156258d55f43347a87715e0ee508448f615e156508d51b52309b0d723a1ae6a8da13e28ccd10e17e7a90224821c6d24c4dca28c49251aa1f4d706691219aa69ca1121b51d11d1ea1f4bb0e41b41265d8871360fe6184fc6d3340da719a61564b95a0e351d250ab05095e26c6188b38c394bb53415a2cc6d3546902d6718962b691986204494569a616f35c8e98a07d1368e8f515a2166b9aa3ca9218a1025f851d4513138cd30d51e440c514d330426226c5595e1f43494506989338c608af26e23ccd0a395e9d869a4e19a304f51452949f04a8d20af25436a62514304f506d28a3e8a52ec28a389372921666a8bb474a9))
(br 152
(br 84
(k 8 16 0x7aa8e1b45782dc89a1e17a1f49f14aa281a92231a2744943d89324448d450e314a8192349438d172161368984d8e314687927049182a293e6689ba3a0a56243d4c12ec4748f9332061363550f0329aa4882dc5da2e12c4f47b11721e718ab08e9568188e0a9a164d89990b22e7194509b1c6878879173d49f055a164cc19c2dd3327e92892a5e24a87a9e17631e47d1349d6912308b9360e20e22757529a718528ee0e224622ed4aea302a68a683daeaa48ca668950a50a515e3d97e19a5b849d4d2ec26c48caf12a6084897a72824438d3b206918348488e34ec6689b51c1a49189b0ee4f84596e043ce3194cd0e33146a8ab176498498d526e2467183287d2ac5b95e15627c17e22e71871a463e87724429c932f539)
(k 9 16 0xf504099a11e72aa61ca13e31a664e5534ba93a08199a3b8e510326d370c49ca5d4e30750bb274204cd5442ec5acc10c113a1822753d0ab3d47188e1351ea6093e24ea785d8d315e1c5150618498bf5ec5e89f1c4a7855945304e510323e13699a4a11f3942ed3509b12553c8116f09b54c8f09d09290f0924f97b3344954f07109f5d45e94f394e31e56906183b9ae07f48cbf274494812464948b8610ca1b435c9d604b49453345e454c2ec496242ae43d4d1c624627d25071a4aa8b0220609123e669174cd7511f04ea6a14b4d4cd4956913717538c4d9ca3c824a2a1ae6a89a84ea9a26c8e84d94f45426c6aa8a4946952423c2bc38ccd51c458950c317e3352314f13611722654c9307b48c54c91896478244bd15e21e22e1f4699224984993b48c21e4998612243c4988184da921265ea3a15351d2512ce31e41429b94507938cb70668558cd5247d0ab2f41f48f1ca022a7a26c8f07b0fa24643c9338c79048c38c931dc3f8ab2f41762cc570258be926a48af0a32f49d90338c558da093206d685f88f0a61263b97a23a206a38935243544ecbf15633a71a463e9221762469b8d511e0ae23c7d0912ac3043e8f64a87227a54c24d4526e3544ecab04b1ca718618d313d1fc394af081a7a6084a97e9185583683b97a918930ca2549109b97e1764d8ab0ab28a6989ea4617a1b43149138d471a539))
(k 7 16 0x449a9156226246478a7956266a98d54ec23c9d945334226a2aae1220d2514890c31c4bd091246818839472d6a9834956b48408a95141949922a2dcc8840823c6915a8f92f2160bb2046aa2615e33428ea28ab49ca909aad292af210e1131cab49451a42a85499a3d47113510351c5ba721452dc4793715624e3344d8d71764091527211f34c8590351c895040f511323e5a4810f511f514bd07a9025ba8248c891321e551)))))))
(br 104
(br 106
(k 7 13 0xa725247cab1ee122448539162424741ed331565144751524c24c5690f474488c121e3d94b28a4ec45a261314cc4c51526c2245451d2262bc0ab2445faa22a49311d0af11255849a268a8608bf3dd031152762a24fcab26222a8988996e484474ad08ea422425089912257857952718488244244ab2fc14728c53a2a5e8ad16e48454a3a07d4749093126d0b)
(br 91
(k 8 17 0x8ea422b4454e503989f1cd1d15607350d5f0be848a18c110a2a4f51432bc57c55ac61562bcaf9265d84f8af4cc5148e93613621e4744a49f48c2ed371152aca59460ea08b21e474894a48f8548949451b48482bc33454a8a8ea661334a49f07b116518c724c0c11361f457a661824553f1292a428c27d454255f0545454ec4da1e21e63976898ab93b26a2a25048aa3a48c28d311092844845293b036ac628c9e8b1a768489b2ac07d26c9d90a1465085593b2264c493055d3f26649a3a0a32ae8485d9825e88794b2468fa5221e0d68f89f8e64ec136ab91f1564ecb192652c9991324663a1613b1524280e55053b47c9195e2222bc8aa9e1212bc8709791755c888af26c2aa585152b227e94852915544544790af11290a3a12e2142524294a2a5450972e648ca584b8a929699a2626e12e1b47b91d15e9d93f04ba762ec5591d13b5acab89e88aa3ab1a3e23ea584ec9f44c16c5191f14b2a50b424e3)
(br 94
(k 9 15 0x1410129754942ac4743dd255d45917524a3cab21268f92723a49455ab20ab474565252258908591f24628ce30e30e3474409264c88e88e8f2265490718a31264c8ad0ad2ac565254641f42643ea3e50c3e9235244fca88d34a51d1764c42ac132518ab5242a63cad20e315685a321315254f24e48826a24c996248c92944c153226399292ec4a4d320638c918488938a4a3a449292acaf45413e13e388ad1fc2ac9711314109f07b34c1843d9269494a4284297617e23a08f0fe8f9151c4a49562840ab564499232924488aa324f88c95a48a8a1ea2ac27d130449564890b14e0545272455907322449d1909f44c9497612927c898ab24640caf3044544f4a32520912260ee49a761f454d3145c8f94927e2a29b8e613b12639898aa61f5452eca589d84ec9f05b24cbb50c1261464c41cc5692640ac213128c2be989762968f8a88bb4955305691d2e24994711d29445429d3124a2768e9025581ccbb12628c23e5190e0fe52a528581f4ab15e19c5185289315e1e442c498e64ec4095a1461511ac9293b2ac9140c47ca28a29252244749292f2622ea1ec9794547d5111707b23c2ecab11f11e49a7a22e47c939430874bd1510f23a0e61fc9f09f2b52934d09)
(k 9 14 0x8192e29cd32144087527c40c40ce32bd3b0931ec2bca30d314538c2bd232064589488f1424d81ec712a448c1eca283da264987b847529226498a74ec24c5389b26e8197e25207312922c3d94e1264f8ab9360772b4a333454a16049a0642d090919261ca4fc8e93338c425134a44a4729320ce5482469994524222d290e526451c7190b22684849952bc82a42a5415a43949fa52252a287182390f17e858a2a0684a7a6384251d11d2069d854a46097a068591513113140c8393b22e49898a464884bc91a2a72842c9388ca0648851c8aa0622240d3b10308758c2454742d09098a064d82852723e1cd230d310329c2244f5092444f9233d4c114708491d4bd15246081922a3a7604251d1fc4988486b1d5032768f8524e522a0ea4c48a82d28fab29ea120ea2b69e88491d0933946b4ed0b12313f47448d3b4a4c712302450347c9491d13e448e312657838c31aa89454ec8588ea2a4880e6b1a1656c1c6508d354c31c932222922924889491f4753b424112112a98a949c4ed093d447c7182a6b9a4e1c683a7645caf2ecab))))
(br 96
(br 97
(k 9 18 0x9c8579ca13b13e0fe5597a2bc45a4655c21eac8ac96d212514ab97a2585089195e5b811e8788748457850489232488394af254284990d7232394878752cc1dc4596e141224ab0890bc951225232b51f03b86b05b2249f02dab248ca11232b45b85982c8bd26e26e578b716635ad62d611e5086b1322dc394af1ec10e565032b611e47c4448f8fe2b450a465585082cc5b2ae0b64c4a156c1acb71292bc24623e4a8af2cc9a84cc772842125096e3d820e999421325983595e2b44b0ac91f40c509563a83f90326d1503491e11e5589508f10e5089a93e2dc42443823c8708fa4618d292b44a89909115a48c8b05d2464f89e872ab210e9195623e5b9121212848193616e2641122348393e112878ac936508ac88f13e394ab1ac15608f1b49995a5e850c8b95a8f8fe8582b44fa523d414214226d290e44489f5644f447d2948c4d44d4d71032444f959464554b8a1210a22c4484292a26c21e9e9ea0f65089d909234b707f05747c478951362844250f10f45448d2913e8893a0ce11a5782f92a1372bc770fe0e62424a4a111222a1b457d332bc2853904e5214ecab23c2849b0a11ea55c8f8ab91f4a450caf0f526c86824283a86286398772661ec1cc2f47a91e4f850c8f2bc4dab22ac4b1171175644c44c539133424bc92a24ea891f27a225590a1276b5a6e26c1cc22aac9511124f8b595a26d4509da4e41c8b90b2ac5ac5ad394345d08b079139234af0a12441fc3b8a11220ea4595a0e64e8ab08b0730754e48c8792549483a8ee2749f4d41d43d88513d22c2743291a1ea4d83293713343477046a52142a289d145434892dc44c23c9d1562845bc9e895095274a988493d2a222e485592329b88ca529d8948a992934c9b444bb)
(br 106
(k 8 13 0x2725798a26c13a4d91544c35c8789b12247c81a1627615e0f551d031d44844c8a91427a89148c40d1514e9c815e7b89148c8a92927c2450b2ac13148c4f8ea07307b4549f44c2aa5391f3d42750f09194e4a41ec6295e455391152061fc2524e85ecada2a3f84c93925253a466b88a936598898b315229c544ab13b51410a8c9290d209f27253a220ab224bd23e93829c9f26c4f491a324441d521111554ad84ea62232a884c8a94f4a70ab13949413e2ac254754e5233dc51d1f3d4d3)
(br 91
(k 7 16 0x51458d1f10a26c4a44e845a168980e6af89cae64d86643d1321213a6b88995e50c7a85cc5389b95e3982d84fa6ea19331452668986ba1e9d8a18c38e68597648c08ca5299a762742528891f44c0ea1ed2311f1424e9ae22a47d0913608b48c7b9ea5980d60d6848f514e5da7626c5983d47548cab)
(k 9 21 0x24645c4cc9f0f508c9ae43c5149f1ea9194e2a62269787ba2e4ec5707b91527c6b113049c5d1134d488aa62a69b89aa862122269aa5e0a6a393e0af0af1ed3d13e45444c8945c2662264245b0f7266af889a8a3d88b8a70ae8783988891e12a0e6488855442bc84a52252096479124f8634a2ab24649483d8b30571cc57a129ba7622611e28a539ae2528784087b0fe1cd0942cbb12f24621a53a0609507b1fcb31322a40919ae44a521124a4514d751c2453308954424a7a899a3211e93844a12212949ee15b1cc56cd74549f04b13b45c3d92e69825250c9f11523c890d64383695308f17e2843595e15e14e8f8ada2e41c7313b05321c398508578ad0fe15e1fc12d211d48f0811343a9ea242479512524f89d8f611e3d4448a10a11fc870f5262399ee47c11e2848723e1cd150a29ea4e82f4494f51394ec509ee47c8a92224e14227248ab22720c6ac9193d4a748c11e318318989590ad47ca38a154d0913648d0b1151191ca27c22d3928e0f728e0d25390b2444788113aac8a94c40d657a761ee438918488908ea8f81b4ab8911474844b2a25fca99ee2469e89893a7a87b94714742c4bc9e9ea4d89789794e1224e82052525e464909ee15915ab5a3e13b5650b13b0c64f856521090ab28fa8e84a0623e51ca2892a5253c1fd151191475049e8a8ab24e44948893920611e47c7ba764bd0908ca4e1755651f51451d1724447c8b8e613e12213e4eac6122a3848a720da5da6225e1150d68884897a9390e26213e8893609ea065392f13941c4f52713d28e246a59271274eca98a98a91665152f3dc11ea3847ac62b51f18b0a724e9d9472ecf534cab))))
(br 132
(br 97
(br 76
(k 9 16 0x11f4dc979272842850b1493028a8c0a524f43882d247cac9274f4912321c69c9291432764fc9e91d55447c2453b22e1429791d52591474948a317a10b2f497942ad90b0bd4a443ce303d272284935ac38d7d044a4eac88a8c51c642c395292dc3145e8a216e2544e48e9192524985b8e312913a499ca38818871a3a0e54f4950934a45e8a129424c6289e855a3a85871a2a48ac22864bc4a48991724c1d42765e9262b51f0b5aa6146639371562e827e63ad6126948ab42c2fc22e23e2d9265693738cac89485906d4dc728c712a5b83889791f13738c948c21ca12231c9308f91d1fc489c69e811c710e3254488ea12a4494a23e122a489522a2ce5e8cd315410911560ad24c8fb022741462ccc505d2b431423c931944bc9d524ac87192923e5285f4ad18a13d47c9494a1885283d1810a50c4e52b24549514928456407f2451f22a478a9afa11eb08478ca18a47d3709db1a5f5292165e821c45877394b754429454c8189e92944c8b89ea5e49843d3d0e513e9493a09f4ec9c9271494bc2752912a6284d90345426e87913137137504a493d45c45d3938d11)
(br 68
(k 9 19 0xa993b0bd14285b22142a889bae212271842c9118a28871038d572b5210c51372f422c3188d08b244ad0ad2545189b0bf0ad5bcab14914d272349420af3144a4484692846986990b1c6568358a12f42f45112d6b04e46d2844884f8ab14215b245392f418a578a31442bc518ea13e484bb1ca1b44889b0af11f22a284912f44dca323c4ec4ecbb22a42cab02c942142909c62e817492855976314912824841b4a30e46745e8ab2541ca578a1062a6e4a4a333559056a8a1ae4787a93b23e55d2913f2ae4bc8f8ee0732b447caf1464382848f90e1dc879c613e23e578ae0bb2b443c8f27217e71a2e4982ed25274284234124c5142948570a29427187192a11a2549d2dc29a2891d0e24a44a48f838a3ab8821eb8aa29285787718a049184bd0e523d6101fcbb07a23ea292a1462c81847f2f54108f88191f0c43bae208f314858ab14547cbd0bd4f42b42ac7125447c4e8ab11d38ce52442ea584bd28423c5d51f1434a4928ab0bb0bb494b0862ab64a537484a5)
(k 9 15 0x4788e26c398952ce2ec4faf65444ec73028a62494e31314548fa220e627c9317108798e23a8b93709d9ca389c61c642c770e30ee4441c4349114f49507b0fe2764989d8e6274bf2942d62944d07711f1ccbb16b11d294348fe1c68a83989ea3a4548c839a3e4989d2b42944a86513a039a22598a31170621b4af03f86911a8893e051444951571ae498718950389c62c94acd80e68893a2944f8164670af1c48f833a22254439c622227c38c4e9262e2528ca26213e328a523d6731422a13e2b90b1fc4dc4648f08f1dc12c3995a5d8928530572fc4c48f27a1dcc50a315a6383d8ad0fe14a8595615a31c932f413a888484bb56c4451504b42c0c72ed1317347c226afa7652c2be9f92f11725eb094b42c2b63153b0bb5448aa6e3b84e4c721e28690a5222613e2ad0b06d4a45d89d26c286a89130931111851f0bb13917689a522722ec4a8ea1764e9ea28a0d23991503491e4985b85b86d19a21c934a4176908ea0ea0ea36949274ad10b11322236898a1e3328b81228bb329b8554a5b32544a68aca8a8f84dc3b94515621d1f16328a43cab93945d4908f9762b25ad0f12928a1d4adaaa2b688a4209d45c8a8444bb0ea28a48a3e4e49538ca1)))
(br 91
(k 8 15 0x9b8730878e60bd11a398924848913a31c092449021265482ec638ab2f44bc7704491618e518ab47c22d3b02691216c43c770892f41ac58c9b276146a19423988f855d870a617d5725c878bf50caba862fd434fc4fd5513f4642c24ca7a4c5932ae408814a5431291cc2f54513a176558c74ec2fc4e85098e29e5588e8c743c98ac649a1615650ca296352c598978a10931462be5d8978979468a9021764fca18b0a7a5149d9312742ed1f14327614626d570b31162ec470bd5142242850b136a582f4ad0a327c9706d28a5484997e9489884f88d2d694a1e1760ea4b90f31d130ad1832ae22e4dc6b0a11ec2854b09f42c16c4dca3264c50f510b16ca9055c5b13b2a51f1422769b84ba266385051f22e26e449132ece3)
(br 94
(k 9 16 0x166129102518f60810d70b62ce3da5227a63a5e11f0574a47b07b4c55324c0f68fa2e1734bc8780ee979aeaf88795f27c5142453d45cbb02d95712231c4a45f9514e455d0f24c504934a4a111e142559371022d84984493e878ac90f27a4c4a095215a6242b5512720c222e50ac214aa089c8ad2a545049942638166479131ec44c771261cc1346348f18a2249f07b31c3dc3983e8c624cab244bb4ec2841fc47489244224a90810e610231c630fe0e652ac606b24440887a621610c24f4629222952512f264264408ad4a42b4a128c122989611424a4a3122082948c70a135c4a4bf21e4c89f0a12242322fc9123e4a423ca915122422435c772844ec9894343c5d0448911cc4a4a10ca23c4ec812b49313d1121125089111f2865045453d07f11e4889da925681a44b08929457c7308f02394a3992225e11294850a624084889894255ac207a9297685831d2f1430c74bc98a1611e4f82bc7b4dc42c57d1910b27e8e83987b4bc4448994215a1ac63a3e49827d372cc0814746389ea8a44498885a32499374ec13e2724946b276449112620ad47c9d94711f24a858598c4a3e9e8568894549111523e2b24e5250614c4a12ad030770c21294ec409260e63589498a0d615a948fe09715ea98578930934bc2bc7b4a44f912088a7651c4f9321124091e06d4a4478a308143ca9044a8215a4093151423c2968b92704947c5452511f4ec892ac3dcad84ed5120449c27c9389390e6291e0f624d1f13b09da4e478478935441dc9e8aa5d83dd1d0bb4bc23d1f5142762b4979124449289312708f47c928a993b4f4f711f25e45c929452ecab244d3)
(k 9 17 0x12247c4e44891109125e45c17c4848f28a549760ae29c9934c47c9d0811520a94ec5784c53b45c9f9c623a4c82ec9d42c276494e326e2d64e90b09d4bd030b308910e8190b1225697e1265082447313a24c24447cad07313650a162522742ed532a44548e89d0812b44549109d18d0331c2fc45c5f85f8af51c4dcab38c4443d9132ec0399131ec1ec891565d89314526e2ea98a2e21c929222ae899c65fa761565149b97e9d9530ab4bca385449e9252425f90e156598908f68180f62ed3b07f2ac5184a92124cbf0a355c8f8a142c11f2cd3b13b047ca94ec7b38c28c54cad966979130a9098a1e7189d89d97689858c8ea7626c59a5e12251d0324c14e8182450313d2651f252284ab09113b11c818ab91f09113b2eca913b23e81b2212638c4d9420ad1268f8a10934ec43c239c617e89af623e102514a109ea8a2849524239a166382ed2f08992a2a4908488a916649a762268b81ec9328e0888f64a9174ece308e9214ec51c49a5e8183d8a325e4ec22c932424384a88909524424425ebaa82548538a318e818a10b0a5290a166282c840a1e07a4a8599ca176252498f50c51768f83d89312a45caf2244c4a0929049976a281c529484a91451122bcab07b07b2ec888a713b1452ec9315e23c45c38d3b2cc2cc939172ac0a72acb309e9662b51711224c57a3e0b22ea548953149134ca5040c43c9092924cc510328c284ad0b0a765d81ec930c5216458bb44c4d85684a88e9252445d5310a393b4c48b9292a45098a7194a09d98a26ca5176598d705d912152579032222043144c49d9c61c6818af1ea18a4492217645cab34c9f))))
(br 136
(br 80
(k 8 17 0x718baab21562f4618bb05bcbd38ca398a0bd5d415459545390898c31853d5a50bd4c429c518c75d41861868f87514e1865daa2488f224e0bd18a5445d9551646a853a2630c579c622630cbb15b28e9885e96e0f538cd51e409118671a6286a72c6844cbb15530c4885d94e176a3861830875244e318a3685282ed492721ea949861865585d96616e30c28c598af4a453a4606d315030af0d506130cf538c2ec3d4bb2726186196638d3b0c329414a6196e18618663a9640c1c6618c748c7948412930c9182527a98671a424288f88989b2ec21e989392262bc5d9c6728a8848d0f30c9d03b931186ad86b89b9864c47b20e2ac4d8bb08b85d93e17a4985e9562dd310d526c91826eab898a7243d630b1a6e4a55311f56491986718aa94f49d15)
(k 9 17 0x2ac0f25e94f16347c9792338c262ac8b1957131246a995b27ea49862b22d23c8af1868189189f9232944f840cc34949d8274a521a938528c32ac4f4c69251275d48a97a08fad2598388718bb22aac96118d664bd0a52d24e85e85e95e6a8f20e325e5e82cab24d58907b0e318a27435d3b30c30d2f13727640c9793e2ac13a579aaa4aa20c34fc4fcbd0bb49d1912317a0ce2f44c4a315e7182f51527c53827430c694545395613121e544e323e529ca0a8b1a2068a8598bb4f42068a8fe03d0672cc4c4a316410e22e4c45915445c9d9a655816698a2a5442553d08728c7910303948caf13d0aa1b44f4a8b1a2bd1938cbd14e1233548b85785797a4989d96629c4382f4518b31645d8e32624f84989d95e2fa4542bd3d1a41a41dd512de45422ce327c38cbb086aa222ca330cc54e41ec49cad9632f45b8b195653c4d85595e27649c2f4d322604f84fa921562c8fa5648693a2c647c879150bd38c9130c43cb71aea88618244879664e8b705593a5f84797a23e6b94a09b0a538cc313e28c38c9492330c8a8e32264e96623238caf1ae29c30c529a613b48c718d72dc27e948e30c24541f47f14e5e9ca0e313b24c24e488f65289f16e45427424644c9792927caa93f08b276878ad87b454194d754443c4910f1ae4546130cc50a4a6e23c868a897a18aa3862a7a1ea395290b3028c57879394394c30af1b47d12f27644c15caf2444a4f52f42bcb738c13d5644d9868a8ab4e499))
(br 140
(k 9 16 0x2063d4bf08597e4a51d216358d227a7197e24c409221c631c4e96627c38c4997613d09659923126204d301750311d48cbf2bc5041fc72893282388a0a8a22617723c912829e8729271135141c6428428e32bd3d0914e5311591412b2a29251595a45c4719414e44e41c648ad2514515411c450481224bd19a2660fa898639ea13915a498999461265999a2ec13d42c5da3a4c48997a1c65049095e5b8a28b708fa822165b90e28a2cc9b13127a9c829cbd16e504af0b7484d502f58139418604995a618d7127474a399a23a9cac23080b73346127219a72ac2288ac8b084fd134558127a2a49c842cb722a668e20bf4f48a8c711526a668750d717d2c24548f90d0720c0a6a4f41a559395230b30b20b28a9266193a11338c0b338c6b07f23c38c934f4bd2441ca618b71472fc8e80d7634579ca0e2205954748a96d2b25e81c438c3f82894625ce506ab2a428812f434c2fa7287129a618bf2747d05124c8a9495f4b08e321a1262049b859a1a1fc4797a1151ac4e87514e4f85695613b1261fcbd10b4344e8ab2fc9102dd0b17e29c8186195e8684cca30be8fa618ad1224e8728ad23c2dc8688f27c2467289f38ccd54431c30d151aa122598245152fc5b8c6856a2a35c11538c429221b46b0719229c8718b093708f38c6b06b4a4e513922a38c30d511fc4497a0f74e4a910b14911e31a4e50d26a618c707538ccd50499)
(br 72
(k 0 0 0x0)
(br 144
(k 9 15 0x25e42c1560bb50c91a526b89498a10b2ed592941d41e44ecaca16bc842c9992648d2910e14942c4fd2922a40cab31c2bc22cc51c62cc5d93e10b31c5785789b2ec4fcf513b0bb50c1ea51a466b96e16e16e4a46104f95e3c85795a0d742cc707196e2bc8505b8f226cb33542b486a3e0e48519a1b442c8f89d98e354790919ae2a21e50f5242ec5150f38c515390bb1c6454d71764fc928ad19a4482faa4976578a49251490eab6898a2a4d4a68f2266454454af05d8c21dc579c69c8d227226e448cd1151164fc31426d790abaf21d4e322a3ca6225e2ae9c9ea15f22cba8a1a7e1549ca8ab885190b22a1b40478f28a850d151547507522a6283b9c69c81c65799a1c64587927c26e4589f889266ad89f8478da332c68f21336341a4558da1c69d95e5141c63c8ab454a8976079454718a897622d0f5642ec9f93913b15a2da6b8f228633426c5d9ea4ecbb50d0716e31c48c27d6d2144b6ac2dc4392320e5783490f0b2145214368692ec6bb2a0a89261ec4515b2a23a8af28c2b227c4b2243c85d90a1ec3e94a0f22949308504b184d50d514a27231c2b8d712c690d72165191613e4fc4fcc708f4dc41caf09f21c4eca296e468a894313b47ca593324693a52618ba821c9c9269f824d1d1ea5b85d91d1332165b89b0f721640ca50919565797e0932dc44823a8596e458af334272558891262fc4a415e369452acbb15a69815a948e322c698368772ec9f1250c721a4dc4c46693b494ba929604c509f98e10e5b8af11d06506993b2463d88b27caf3144a49b354a9)
(k 8 14 0x4cc2f455a460bb4e5270d51591e44586a93a8986a9362bc66855824abc99a2f54f0e23d48991f5141c447d45069a768784d8a54cc89ad22f2b68669425258120428a558929492f45ea164cc1ca43a2655c710ab26c44c4982ac71a8a44cbd07111d3951f2945142725ea4616e899693d4226999232bc48c2726a8bd44c5794216e66ae211d20e53c85ad223a9985a4d30a513e2acbb49c4942ec69a3a26d390af0b71269c85794a49d1304cd072945fd3b0d344c598528d347c4da8a08fa3a4993b0b72bc9c8e515a524cd5042dc2dc85a662768783c98e25ca51a6498579aa10b43c9f8af2f42bcab10b15743c9f11325e9386993328e17a35469a1e4fd4509313e66823a5597603f90a25c1ed3b2fc4d91f12652848cb73340fe05723ce31765289f9332bcbd39531))))))))))
(br 123
(br 85
(br 108
(br 133
(k 6 9 0x11d17e2442448f12126c6b84d93e335631ac812064d97e0bd2fc4f9ae25428e8e8d732c47a321824949124ea892648953334bf2b61224784d94709b49ccb1450734d44992f35d0d)
(br 129
(k 8 15 0x47c7f242a893711a2460fe545353251f09a992869410bf4940d24889d0c958c588754644649f08f196a399a24a2a26694927a9d84649799a4d89192f0a4a8e166679622a251cc10428ce65858c9a9235244ed512fc2a45f8a4a6a3048c8cf4e43044ccb327cf50bd19226e8c89f0bf234a389b42411a0fe324e30d6a88408890bd38d191520bd38c7108d1ea2a4b5a7e4cc9195316b53c9d922091464cd0b5a322ae4093b0c63987a8cd05ead62049111f48c9daa25f84086695211a5288706328ea8996b88690915043a88104f47f2443aaa20d66084e4652c44c86685046510a489520fe0b29e94a266544730a9086aa21529e84f56b4649192238966065a1aa38b326d1d)
(br 113
(k 8 18 0x48952a3a2e4749088b8a9101484bf0a49524889f08e97e244b111f2464ccb310e7a859a121191514749111721cc90c91522cc9f94a2420912fca913e578474c92dc1522bc9104cc4fd1725e48ca38a291221d1913f12f2465988913b18c4cc9d8d6a892211f21a4495e2951d2f44349b0ada3227e4f84fa6a1024d44fa1a24a1928f92311f54c54d3912f4344bc1ad352768b84084f8f62ea4648f11a9984e48f09f20445a7e5481ed631632a48c83587510211e3889609f58d3529e10227c9b2cccd)
(k 9 15 0x54454d0124a1d44044f89b30427c8c99e26a8c9222024888f4651711927ca68b1a4a1223a99a2025285449a929153564a0ac616b45ca992f4044052149c26c8514a24453ca916b4653f09f9822945e88692f2455114b2b25351713748424454848a4ea9a3a18216745c614ac8b39595f52714a4d49292206b334939529c814a5ea3e26a50864a4214a2644590a9b86e12c54458d351cc915451d294398a29ea4246711d11d5449a8ea23a1ed270cd1ea47429c9ba322c69393e12746456d3d0cd24e9ba725987a88b89da925449a845a7e8f89b88e88faa62129b9224e49396609107b58cb323ead97e17a2cc4641c4bd19a0f659b0a48427a5e9260c648410a24439aa2494bd0a8aa6484939664fcbf35d2311708ba9628d3504dc8faf65196724e5cd2112f12686814a334b352ca90a356c15259c434b31375254b58c26c1ec5289345c42823d171c445c6714911724e1cd671924084d8908908a510abd8672a49a8408214a94750d0ec1ec3d4851121362a48113c4742a48e9ea23a5288eac60e69c9660f519c648752553332c29454c648d748417ea9826d1d19a35d6b4342fc298cb136548358d72f42bc35c810930814cd0d0bf093255530954d48f95b4ccb98668bf23ea9824d3b2a6b389094a48ca90478930d6578a9a3a29417ea99ae5e89e2ce10207f112b19524d424d2132c254a709535c15323cd714e5e8c628a32c4cc266a49472a624cbf24eb3849ccb0a397eb391e11eada2e0a62925f84694e0e20bf2dc11aa99ae398a55cc14eb98c61429187a8d723c4991626a53c0e6488754e42dd0115316e23247ac62ce49923102265630a953c5ba3a1511fc5b8a2a6a5282457f0e64f49c854a3a53c4d454aa67a84e48b8a2a02d083489126458c868a7aa68ea4e03fa3ab59771214bc23c909411d4339360e212319c1958508b3d49ea6a09119c4ea3226c5ac48d3508f8e2a989b2fcd72cd1b))))
(br 132
(k 9 18 0x24e24e2f54f091a5e504988bb47c23e59a7a4dc24e9b93e0919227a8cd38c13723d231c65488fa7642c27c1664f8bf48c9d8244ad34c4dc9799642c1c6489760a94ec0c6a8919046aa2508409529189191f34c4ec5489293b08f47cd309f1a68c9222824ec18d2f12f48d0b2f5490a902fc9147ce317a23e59846491119524464e30bd2f61229295747c4645ea8a2de0a92f42a4a127c93a6e918bf89895353d0b4fc1928f88f8a9131304d3196064aa254d1f23e54c71b1a51d5b11f5e41768f89f3d449d610c953ca48a8a620bb54493a6e9d817eb9a62142ad85e9ae2627a8a99510fe15a2848d0bd46449c8c9821825d4a94dc2fc8e85497635d4948c2626b8a794e2fc6589b0c59262f51942d210b317e27a2cccb1c60ada465f94b136246598d321616638ccb46456c2a4b189dab626ce30b297e1c647a4654c2b654d232cd3108c91e52448d3b1a632c48cb30a494d58ca293d0a90d35353b16355ce30c4854ada7185d9a6a9a3e8b832429c8b10b2755710b0c9464469462a42a52107d14213d2fd1f1a625e2a255d1f1ac9d84f51d2420cb1529ea3e7189e897a2e47c91966b58988e30c9514ab89e92510b1269897e4dc26c1225dcbf17a33c60a3229e4948d152598ab84f43aa3a55c43a3217f46545157234244a947d3f098a9e192192989c62464dc9d97e0bf53c4ec649c6bc84752f26e658c613f28a2a2978d32824851f0894944848f8fa26c47c7189b2844bc9c89fa4a22e1228ea7a484b312512f47c4d864a429b81d430aea0aea88af4c4a513926252c4c421c8b95a8f8a084d94f4c42a456a3e4953f04b48c29e9ca7618213223242c6d27656859848d1710e368cf2924ec9158c9b89b9191374c471a8e17a3049f23d03)
(br 128
(br 141
(k 8 13 0x3245b90a1274346d0a7830ae690890aa61b43f89122c2fc14d604cd27229a126b395b2a69089e5484786586b24c3349b1ae11916e49ace49c17e49aa613b24c54d47266299ca26615e5cc9b8649ae0da65a1a1332bc9d8f509b5cc2a4cb1ae9086689314a4ec6b933394630cb16e23c4ec484cb2a4938b19360e63d4a4ab68b8f55054924434895034922568711392a2524a113212123ab595223e136509290cb264a512f06e16d45c9b24c2847a91f2dcb3)
(k 9 20 0x16111a26e1275cd5318c2a69a8e62a654829854ae64984f9462dc5641228b9533d44347aa3e08fa3226c244f517416b464911363d55905d284cd15113923248859d6323e6692601b8fe7a8734d452847ccd2dc4d4ac8b72a21ea58c938488e61ea4d84d9262928fad622e4845ad1f15152459c9354cbf4cc2cc9a8a59524844bd0d0478c65184bd0d28a2929dac604d9265154b45c2cc8b921146ad826d0d03b11939425e1da4212f0ecb5a1abd84e449d0d242548e559c26c4e4e52321472c4978a6a3a4eca0826d7d0cca91192760ce4d9262eeac87345c45c3987d11733445ca50c11523344647f0a91f42a4a55acb34cccb0a92420c148435d3b1664344eccb49c19654cb345c54c94890ab256c9d86087a96645d3516e8f82cca492204b1524d4b307d484f527626c524b10279172a44848e9666586591f05d117564b316b4344999a2dd3334c7a97e908cd04899a7289f5dca788ca6e23215266a8e28e2bd310bf54c8684cc90a8e28a4856b09aa66295534a4434244909668e91509b8a11372bd2123a9d84d8b58a14cc9da7e14727e8c864a3a485070a499a15286854aa614e9f93515b4845b8d517614a21a66992978122a49594cc2a5531330a4a66668335333d42923d4a91a6a98961264cc335310932928e8a10a12942a4f558c192528f519a1525f8999312440fa5b94219a2948f4ec4bc9c88f22a48487056ccb4cc909391335aca393f2c61ca588669662dc9b45ce3))
(br 100
(br 152
(k 8 14 0x48c0ad40c6b11748d1f08c84dd232a49d90b23c5314953c2448c93304eccd59c59c910912a63354f42c4f481a4612247d271352425294e16317f5250b0a90ab90a728930a548456d1748c28c4dce52fe4ec9c9574cc15245ca892723c38854a661acaf0c5a462464cca7aee0fe0e2a8aa62a69a835a7606b5fd0b40cbf08593e22c4d49392a4fc869ae52490890a9ea388ca2e1fc3989992628c1cc51a7627a52c630a51ae8583e85494a2a25f91940ccb0ab83faa6394cd09a99a4e47d0b14645b83884787d1421c4cd2a490852a3a23210346413e1b51923c40c429521392a4a15dc434a7244e3)
(k 9 18 0x71123236549171670a3266a9899a2e9390305855349c818e32668685796e15311b4cc91855d2312328d6141c41c9d9c622aa7a6a1151629a859cb0a6a8d854a7a20e8e8246255072664bd3523627a8eaa209c99a474a943417e4888d95123a454979ae15127e46c99a7683a16a489a86b87f4549c86693515e4ec6ba462728e89193349d37099952151334548fe8f84d4284a92bc5854523a12315e9b8a329e4cd2704ed274dc859ae38c47448cd71732664e49fa4e1ae49d0b41c4749b91f2a235c3fa921ae474578b710b49d0d4844dc1f4a889bac259ce51ae26e4cd3f151524474e305093b1969ba6a1824dd4f0c114954466a3e12312335c99a6e266b386ba9253c71a421ae10a2462ce8599a49c6b89a95e4f8524aca424e45849ca6a304bd08ea4249c604cd05099a9c8a52a50713f2963042fccd2720c13353309a99a71a1a94824447a4621a8d88b8479969981522f490a3657903216a7823d232064386090317738c6b0e2a89032fc206a8a3e29c869222a40b38d65e82fd6740c538818e3434911969c84882250d04888938c998d69c8b11a42063584894e32c73086a6640c9195e123584998b3862d032fc8391f54427e215510a8922729c62c42fca91f51d0bd2662662668192313347c658254a891f244b08b138c59c73054444893244bf16138c394919392c2538b11f51d514122718244852367288b08f48c0b123ce31392925fa2e0d623c2c47d2a45249193e42c0d68f8e30a729e1c635a661794d423aa894929e9997e4dd0333451c2d65dca38c68d84892148c17a2bc428fa4f85145454948d4b35d19))
(br 96
(br 148
(k 7 11 0x4347295701d92759d0d4cccb11d46c27cd312108f2f423c4d9ca1ca9190d10727caf0bd13e398b309b93527c8f84d89f27286824d0d13307f24ccb26e48ce511d19627c4bce52cccd11d11f4fc9a8a991f246908a79ca27c87)
(br 140
(k 8 16 0xcb20615b32c55d6723e988669475b4335591672661661768bab647cf511b53c244818368ea27caf1172ce29e47d032464fd1d11f12f34ca389fa4641c58c91ab61228d8598bf40c245452b226ea0ac611e4f93f18d1ea4c4a2a8e1628e8474a3a0627d510d44c4475452ed9502f5511514fc8ba3a17aa289a8a94c53d5053940c9b95723e4fc699632b61a640d4b0908818c6a393f4cccc93929e4f50328a21abd862c9ea062a4a28bd59c4cca2a6a266564a2a42099a0626c43a3a9fad626628e6595b45c27c26d1d26214e27e4d89f0ad23d030cd21c2045450d086aa2988bd26a48a16bf88b97b04791f11d32d0d1ea1225e84fa422bd330b346c2f5231234fd27053d03059d3342c9b1961965784892f2cc918874742b248c9123622e6588749c136818cb09348d3104cc59544bc87512658423d592820b21d4454505510e49115a2a40a8ab2359231264287507523c99334e5)
(k 9 16 0x23c659072f440d3f2f22044f849a2e434394470d64348f8594744756d03511e2cc9d85997e0c63292212247d4506b17926ccd11d3d49911d1071ca9393711e494495170bd1a632c81a3e1ea47c2ea8fa6640cb356427c66821c894745d89988daf2729520a38a3a2e4d91d5d45d8669ca15309aaa26692727a0915057522a12272ab22c8728f515226d790498c623c4f8bb2bc2145089113609a394508194b12a422e488a91364e8729351d5750e509d34c12c8e8329ca54b1a21a24672af22ae2451528a34a6211f2342bc2848f8b31d52723a2f242c27d0326c53c8f8b228e0da2bd2704fa6e9d87309f26c27e86937474890408ea28423c5daa22b247451d031021a64f91215b20e4f8bb5e45e5273d42ec34846c1ad3b2ecaf04b26c1624d93e54a421ca2ce4345b8b384da1aa888196621d1d107059907475511364d49108ea1a26a15e86a9e2469b92512355ccd0d326aa285450710728447a7624646c908a983a93b484d30d326c5b80b281a3aa88495510ea2cd353d434c40ca890d24445c9b07f06d23ca916e9888b8bd0a91222f443a4620e6984852307f17948d533d411e9095e28a20e514bd46c0ce999171a62b25999615341d3b49d39)))
(br 140
(k 9 16 0x91a06274912fc4d82fc9d1227a87295e1966b88a951196698b70635bc1ac933949f9350b21262fd0311626a3891706d1160c20c224c9b11e728710e535d4113e061434458a88b20fe7286313e4899a0af0da9889190b35c47c65a4e3d44d4524b38679668e8919ae49c9881168199e2ec6b88b8b312340cbf14938c2b4938938965ea8a12633c272318410aa5e89513e17a19ed185696b2fc4f88e9a626503544910cb17e35c1f4cf24e1c49d05e8b335c5251b29e14f2bd0319519ea292745426a0fa1a54912745cb308b9ea1663d5351170d2ab8af27c2442589ba461229a84888f51c475511172a21f47512326a4fa066696208eaea8182fc5d0694c4af13132c1752717a26226c26cbf05d2445b8bb0939225e881214504990910af1652452702ce35a065f8819a632c4dc83a468e849859a0628e5f8cb4c53913148427c224a4935262485393d41749886d09923a3087112213e19427c7d0e25884884793e9c89d334a9)
(k 9 16 0x8b8a48d21a63345251727e1c67297951c0e334d391ca918858d3175454a88cd20448c8b9252a21ca669154d42724d8499660912cc2cd391c63183199619a246599ca09b18cbf07a9220ca49ce527247866a7e1ca5d9521810cb4c50d27e5244f8590bf13619a4789996621a4082764bc855ec9a927246625313943887a93d20e2c6869374e419a10e7aa721f45788393e26c339421661ae8f89189a9492cc26a4f8811f449827d251322b48b33426c599074544eca98d31462469b97a23a26a6683ea925489b8b31372fcb38e329e729629489486594a4c432c5fa4e21c2f40ba2047d09492e528af32c0b23e869059294bf14f0b3a669b90d2622fc4b049886a064c4cb1a642c9b1332cd1d12312723c15e47a6e1ac272215232162b65cc52a7614a5197e0d623c3e84588f2bc989c65d848c578bb41c26e4483e95e7189b27c13e38824824c9b2b43e91d1c45d91f2922b46ba523085244ed270e24c4610d326d3913922426c3e8449ae23a2166b92515ea48b313524e2bd1f0cb1a62ec85a622624dc4d5252929c8da2165244d8871232bc599313940fa2cc26d3110e8e83491d2621f4af03695e24e8ea7226a7a84787a9c626c9f2a4b10112369ea394bd06933c1ea5991b16e4d8598bd2942a43988514a5d85b95e1661c44d8a98bb42c2ed2335c2bc568d70d74a4215592722a4cb28521)))))))
(br 103
(br 101
(k 9 19 0x232a28e51b24bc41c9311d2724c49292f26eb984dca50a3063081126bd93622c5989794a98827519056a6e909393d42944046c9ea2bd171391ea2c49b14aa289c95e28a5988709b1fc1528b9673645187a8aca6e90a4ea1849c97a965148a886859a2a286939454dc3951d58c0e6528b3045a6e2ccf507345c9394b56c2522ccd91294e42cc2f65894115747415e8e89b59c2bcb34dd2109313612a26caf39407b26d271ea4081368e8c929404b2a51d1ca324af0b315e93a1a121252528a39ea4788c8989924e84284295a2cd454cc3242848691a50c9a8688b32bc5149a9491f4438a294312645c9b03193551453cb358c26e909011623642a4c91213141b2528b12cd1d063d6318c434a19455cc9a89a88b93518cb349d1b0a92661921365da8a2669385294614a4389981dc9b10e5286c8e628d1d42c25e5254b16749c52d1742424a8488b90909d465450b13d41172b509584424af23a23a4f490864a328d85788c8d14c4ac84c5212942954543503)
(br 131
(k 6 12 0x10d18c499ea474285272843ea4e4748b28c2b6a9a4e5191e11662a4615224c9b29614946c484a489c9ea24e4f9672ed4309b4cc2446c82ed451b25289393614654c91a3a26a66a1615223a5e8489492c4d3)
(k 9 21 0x11d0b9a625ecb195b48c2bd5309889388749c519393d4528630e614a1767a91642c66a464cc2ed1b126a184fd252424cca3852a362b4162988f519aa187b08b97a236a79268185485e88098a0bd4250b266a78bb34c49c0da939761cc27c5dab646c99a6e4784991b14624e6990b1ac23a4c4b114226650ca90a4a861023995a0e6364b714508e95250ca2a921012bc404b723a868588a13942bc8ea42093a86809332428ba3629e4984594626223a28693a3628c4995b2ec2124a4909522ec0f6988772c4d326c2441212c4f51421ea488af2ec58ca28688544772441223ba12398a491e10293ab62722724591d36409d13e5144b11d22d8b04b286478668be286938af52c22c12c9c84e48b11a27caf2b617a2bc8e8bb1ccb1b020bb13e5796b057952c5a929b84e43d51905d8e658d492c454826e9c94554c2ed3f09b9162ed49424122939452923d42ed09137116579a213f1454e48e9166cae608f4a44a4850b12442c46c93a048a32a28af1dc56cb393e23a9b8c79730f50e53442bcd90d11273649152c204949421622b66c8a12929b8b61372bc4a413ea4a326691d098922272578a5a3ac08f615a252929390a93943452707347452d1724209f284284d115286850898a4212214a4f9b21415ad4923a9b936998a48588a50a54dcd90809b247453d292325254506ca92068a8614a809b2a294f232488978a2a7208126c868751494041dd172a62c69a9b21b28c9293340913642a48c8ad3454f0489528e849a020ad23aa7a425784044893528a4a4a108e8fe4d4a988f1366c88c8d90f657a4e8d84884e4b11020772c491a6225e45d0923aa490110a153424f534c1ec6c91911626a46498898a124549792113f25e9189ea3aa288b853c9109118a9fa1209f3648ea4625ea1921109284244569a2b08508669b23450d05494f1268e88e99a1b24f5452424651b40cb3)))
(br 106
(br 129
(k 7 13 0x2b43143895e23611d2bc9b1a66085784d98250826c4891d4e4a906b992494b10a923a35c568932726b8f528a474b10931ae1ea4d84da3a60842c919625f84ecd728a1528e99290835c8e8a90a913257982a080c91c4910c94845495e28ca28578ad26cd10c90f551caa94925e474918ad94b11626c8a8314649162fc324a322a9d84da5e9b85792304f91e2465197a11e5689b10b2fc48cc149445c4992f47d09)
(br 105
(k 7 13 0x9326c4d8794849c97923e8e88b9221172445450d2422765885f9262dd010b117a948990a492713690821c4da52087484b73d44895216e1765484793e1ea2f48692212227c53a3a15b29ca189492741c8b90e14e4a4484a94c45949789089f3d45950d22e4d9820691b44944ec3d8bb16e8f97a17a4f88e89f04d9521824a9763142dcad17a908718b713e23e5f89b45d09)
(br 113
(k 8 16 0x48c4049494f2b28a93921a1621621a53b0ad29e50959484242564bb29e244a92bc22c4289113a12222e58831464922548b74e432468a2a04b1171dc9f1262725b9369885d8648bf2445b8bd5142a427c918ad2a44285494e1f43889b2dc40854942908a4a2e122264bf0b10b11214a4a91225e9ea1210793141e4b728a5888522a2024889909f21a4844384ed2121a5b9928e8554a686d262242a993907b55c3f8912a419215e4fa429b848c9d945147524bb16e6889183d5230e626c9f1269f81ec499522ce5b93f0a916727e5b9a28f83987b13e22c4d8c507aa4647ca183b88d136a285b2ec2dcbf45d09)
(k 9 15 0x1172425b88b8f6204a385ba6622e9788b90e2124e40f6848a9192a4856ca4a12454d1031a6e11e286539161925f8d70f51aead89b8d117e3da425185251f1091a25f8d70d117e50c34490ace8d828451d6711d4351b4cc93060a62262162a4a724dca1a622b283a421223989b86889d4c47d1315142bca485794e12254862a0e24e5f91f4743444e4c104a854a8631817ca924c50c8d16e909ea0a328a45c8f0be24a24e7aab609f1dc57c2bc9f49c2f8ad8f629247a6e0f624c50d172fc1eca993f22e8fa1221215e90831962242245490c11269f9ae22e484244d116723e84851840a4232420e4fa7e23e8b98a26e5ec4fc630d72ce4dc8faa61614849e8d148c8ba4e02faceb987aab623e2996e1023189318cb10873243d49f48411a4797b0a49265f83194e6885bace21d094dc5f91f5644084f99223e49aa61229c9091235149091e116318a488e47d1750c2929b893a3e1229f95717309f4dd211174e42729094312355c27c9109128ca720e54a761620f5514489a21228684da2e2521ea6081e5792c423a4a8b10f29c87a90109513658a92908498489272bcc90474af1393d44da4209ba3a90b0254a365d82fc9115214e9082fd430a74c50912117a6b82fd210c12426b90d12150c2c42c45fa92909ae344488a94c42a468a12498a18930932fcb708115249417e1a2a4a6211e5e90d2444352712121a8e94608e848a62a493b2fc484152428849261229da62a189090d35c2c44748712935c48a0e5d854835cbb0692fc6086baae9082453114222a499a213128628d4912124d0926d0b))))
(br 100
(br 113
(k 9 23 0x8193e1523952321a17e8f84fa2a17e1c45492613b27c2744b0bb2fd170ab92308b24648a7247c1260ae8b84793e5486315b1fc5d53505da46a89ca06c87f1ca91a8646c8f898a2e1312745d87f0a73653509707f12245c4297e0f64f8e2a288d91f53c2a29a891933091a0e9aa7226a9887289f2a62c52918a4bc2a46c87293554498a3e0bf24c4b8a90a927c5d8c545d3b2941624847d27a10e809310e51015146c8b1464364215192424547309714e16e5d8b112121c2dc5e8ad146454710b71fd7b2da2942c45d8ad13d09f464bd2420bd21c7f0bf27e2628187f1b22f4a510313e4ec730970953944ed212dd5100e648cbd464988b127c4b8a307f2325f8a724412e11626e9d93e0bd4e49f8772ec27d172442651516e13945c8705293e524464a30bd5445b9b213e9098a8e89d8518a115a90848c94a425489da3e2761522ed233443141529da4251c28d1923a47d030911262a64e8991422944b82a462a464f84f95a1222b42ec31aee4ec8e8932fd1712108747c5489f09f45cb74240fa2444c8c69d88110a2844493e15c2f8398ee16c4ec6b0a71fc29c1194dc9f0ee548f62460ee2463d86b2a42848f9ca40c8b90e06c94e2852328e45c8b0e512312923e46d492a48691723c26a2a8918c60352724f9521c43f85b24c2524f84f96245c9709f12615327c8b8fe56850d030f6126a383fa4615a8b89d8358ae1eca92fccd)
(br 101
(k 8 15 0x1460a510e8e8d724c21d4313317b0ec318f610e459030870a324e90849893a6a126728d211f4d5770875944842a4e54742669a8999ca5242a4931334847b4ec14a15f5ecaf4cca583b90e13a4a4a305494a2763b83b90d35c1dd0910914a2792623e15e4853714e21c51a069782765492627a8d85b48a95e22c4392f13123c6310e1cc4bca505f94aa28b0a122b84252f24c514b150c14a2bc8b12e21d0304b89d9265292715e99a2e1332768e868a7a14aa28484a509d51531040c8513a364a51cc08f58c6308f4cd27121024c51a42b090313a45d3125251458424d452529ea122060964b89089721a4988f35d0b)
(br 93
(k 8 15 0x12f0a72dc8b847926126908b99432c208e10727cc523c122408a308f50c31a6e0c62dd450838fa23d2908f17e47c45c4fa8618c518a512450c47a362ae244a288ba1228c9d15b04f98a9b86297e26e18c45cbf50c4750716e39a761211354ed071274c429c15e318549354eda30a71312a57311e0af1cc5790954410a399422429d8ee23c9f1652e617a2e65793e11e2e62b9422e69da4e9b84389da1215349c9d9094dc0ae274772944245297e2422950756c23c12698aa62924654512f4dc94a3e11e276578a50594bd4652714917c23c15e53ac24653108dae611eb2a7a28a8f84852741c1262bc6327e23c18d1706322cbf50d231650c5926b38b293d08494521ab285fa929885394aa181f5271294ec484a541d0b)
(k 9 16 0x9d84844255329d370ad98b1374eca715e918a184dc4b4649d91d2366b88723e45c50cbf09d97e59c2a50d0a592f0a9a768ba6246d430bf23a2bc4f94f46447454d352461fc3169190d4644849da866b822c5faa614e2bd4b11943453d1b47c9313b0c10a69989721a2764cc6b2463984890214a8394e2ce5b84a4414342b0ce608911a24c86695a21a5b8e604b4c43e9025380e69888c99a3168694e35a8609120424494a12274668488cd434434a52fc27a9d85f8a94c4304a723c0c61dcbd1350b190223d1927c4d55316113a50d030838e62524ec8f14f2a6212a1902908484811032fc40c771031215249f0948da5d4a4a6a20617ea992a9883054b26248497a1a0e64d53d35c48c1092a47d10d3344e846ca913a4897e2922862742755313513a8d8908b71cc4744c5092044845e91eb089195b2862a65d53127a2e84f498a122626695a538484484bd29c25cad0a724c14cad88ca8649c9f0bd2065f9ae45a1608ea9e2423da76276a381523ba6e29d2f07b11908b50c4dd3b35c9f10e0a712c2f89b95e23e438294ad91e13e838b623e14e2128fb1617e29d5b20e26e595271ec0e69ba3a1210bd89ba6a5f89d254818f66b827c9e8d74a450d072e656c40ca494320eb086b85784f9ae2ea5891d48450ce50d73362c445a6a40d374ed2309e8e608f22a434bf14312284a6221a2c2434bf47449d0715b0be11e3b84e97e50c988b08e5434a542ca3))))
(br 94
(br 132
(k 9 17 0x4849fa322329382ccad8bf13f1dc29c5992135d1948c1b2598bb24e4fd250ad14e2ec494cb4ec3146b86ba8620448c5ccbb0771462ecd347c1029193d2cd53058422c994753d2864842cd2313914348d190a515a8f84a84f912184689762822861768fa462921967aa5e23e1222ecb0a869d902091891a3ea197616624248ca796734d6b090a46ad88f8d311f27a59aa62ce2868fa7627665815a8f8bf45ca992f2464ed0316716323a9e8d742c7351440c3d89f4645d93e13e51a86919411494ec9e84f9472764fd2713f28640c9da4215b48ca3a4a10345c9d88c94348c2b49da3ea28276a39452824fc27d431274f48bac213f28a8ca428582868c95b48c9c89fa4a2ce5253b22e4f42b45da3eb7813e69a4e08b50d2313b14948d1f216a991e09317e918b317635c4ed4f12f32c14e9f8bf14635c598d31430aba166b8b354c65a7a1662ec54cd31968f83693f495290a88f613e9384b18a18c56c1cc4f8d11ec9d84fa4227650c6328c0f64bca70672cc204578731dc244448398a11dc9f0a293e478a48a193e13eb38acaa69d9760ada464f8918f650423c29d231aea986ba8e1469d89d94b4bd0310332d37)
(br 108
(k 8 14 0x14302c4bf21a8e94311e49827d4309f2524988c84ca52588a18e66b8488a38408912fd1d28611e5294612713e5188f831a6e8e9451ae91824c27ca529c10e24c8c94e1534dc11225a3224c9192527cd70498d71f424c912fc2a6538a997e23c9b89f28d0300a91f43997e45a3a294478d709329c57a3605654b27d272061452949ca462456724c4faa22425b8488e60f69189194b2944588c90d40d1d12713e252246a9a3a5789f80e69eaa228aad89497547c9b83da4a91852d2350cd712f1231264e4a512315318c8ba4e12f1ec2a6a892626e91a3a27a2a2a987724e26a4652f1166b84f51d2dd1b2cc48c2468d89da4a464910314911522bc5b84f9469d94a12220e4fa8a08524c45d5928e03da3e91827d0d51c47d2f276a882353b24626e4faf616612121ca315e1324e49f08bab29298a2f628ea592307d0b3244578a35ad1909f10228c544732e25045792112121cb7474e3)
(br 104
(k 7 11 0x389264888c8f62dc2924a51514928e9083895a2822b2525512453b0ac91b4ec54c224948ce1c64f82687126447c89236a892225230a8a1129094a0871464f828c872b4a1a8ab296d4a4ac8948a2ab2a8843832a8a28694a425d85d894a425142144a51527c7d09093e5285d93b5649190b069ab244aa224646d1922a48a4e08f18d25228a30976908a4846c9122494aa209f22446c910811e432c99304f5)
(br 140
(k 9 18 0xa883e93711e42c1e84981eaa2c686b90a15a3f81e98a488594e30e2224a08da12227cd71662444b0911dc94829c4890b28e2dc854f416635c911b47a86986b9669393951429c1511c4e31023e8388539026b9410599c635c91059d4738c5452309f4dc4795e0af4cc8d923122939ca15e23a31a7aa7249ca912745449c564f548435c5792709308e84fc7735d451cc35c8da720ad5448110b28a4782d6a5891aa2272a3a3a1472464ca8a7187a94622e9392212535c35cad2721ae5794514549d2107b0550f22b44885d89328a9c9ae49d1512723a3d4a92c42cc2a2868b3a8a21c10ea593316694a3a23c13e4888d89195e2464897616623cd31969384890b176246a28cb1cc2ec2cc2ed4548c2cd0309191e2ccd312f14545ccb3d42ec2ec4d51b4bc0f6538b11a60af18cbb0a716243a460bb2529189f96628aa58cb16140c930a394552c52c94a464f821a48b2a4744856d16509f395450a192f24ca71034f50b35cc1)
(k 9 16 0xc08438aa8fa47c92a3a2924dc9f8599ca494d72a213723a3895524a50c44a723d403481b4e321d391c44e4af5c41b423ce50e521d4111d1ca3d4b12a4176839271ea47d45021c938938fa548a54e4a288a9ae5085684492909291a5d8ad05da52309ea1272162dcbb12927c4a4552942b2529393944ec116a9a0648c5d8a98932061454a5430e6859ae13b0872b44487d3d41265684f8d640c1a51b2bc4dc949072944a40e327d372465789d94a0931554e52911e4dc2349c9127a976292206b38948894345644a4852ea2ea9c8fa2ea26e429490854a41acad5541c4c5474a912529e5b421ca991f24a4dd271075145d4569394744ec5d91d28aa48569890ad12612638a5217634ca1a722764bca4a3e0da929ae23a176c494915a2a40e25485527cf52c521122087514578911ea23e23c1ac6594311e49857a362369a90d16ec4823e9996640c9b84497632d590af23a32ca914515e176598af46c8189310734c910e615ea784cc912ce14ea792526e41c65a3a08f15e83a761962869190307b2cc2ccd30d327c48c9311d13b2465daae6b8a98a993e4d4634999a62a2598b705794f2cc3988f24c40ccb3d53908f1122b20894ec91976578ac8874742ec24e5d8cb1a62b424c9f224f508593f276499ae11a1432ec2ed2716e16e49903224234b304f9126989ba2a276494b14e42ec1125d9ea17693844a3a54a420bb5642cd6d020e439769185d8d62463d90b1a632d2709dada564919331cc166578d31968e8a18a1a1648c9f93b0cb4dca8856854d670bb4fd3d0a123ea78710ad1261c432ca113e83a8a2a648c27cd31232cc5bca2a4227628a6994b14542c936a424c8d90b1662a62ccd3474d74a4c1)))))
(br 88
(br 91
(k 7 12 0xb348c698508f50890b34651f09326c464919b223e9da8a1b28581369289da628586c9431ea59829e50ca74ecd30e50cd2aa474d347d2911f2765d917474af1213d4508b39b23949b0909161ea4ed6726a5391f0cd07f3d48e87aa4e2841d48e9b2598bb46c14a4c51f1262842849b047489232908a9272394af03a95e294d90a90a945c365213d4e3)
(br 73
(k 9 21 0x950b34e448c9c9ca2329088c93142c4848382052135c4d9a65d8d909922a2741845d8a4a3a35c8aa320488d2569154c44641028189926a48aa213a948a49191ae4a44648ba3a6c87a8096389b28e8a287f11e4a4399ae4045d84087306a2bc4d8448e236a421121162b44da52728405451ae4747189d8719a622e4da6228a38c8da329c97e23217e1fc6984d91d06d35c6c87906d0f25d902908474a3a424589c8ad0f223a3684c93a2368a8af91d3651704da022429c91f262474a91171ae599960f50e29091509f3641848a82949f36472899514252364a507294a1e5011322ec56a76052931394e30e327c3948d976579a21222926c8a0a0207d38c4889188f5148da3208e8ca98847d315248eb026348d8f251427c524f53642466caa20ca47446c7911f23627e8ea925150111207d38c4791b4654d119141262515010b339440cd71b23892911d24646438c1312a4599c691a922329a8919ca29648c698cb45c46445c1b4e52a680a369c84888c9ae1c6729322a22a2948409ea0e613a48848a3622e3448d8c21235155113323c94a3216634c3887f4e450c4e4710b31fc4cc45d1f34d0108f091465312b4cd11f0f512147c4c90108f4e4234d951423c3ca620a74c43648120e13b34d1f13123c52d2307b2cc1123986ba7223cbb0d942d5309927442c8b84d8cb17652c8592320428a4d82cd352066b8a09453d42a4cd27422e6583ba4642c8191e8c8668d70ad0811b52115215a27d3510b39426cb34a44842554311e2a4405171ca47c465030ad1ca2ec46491136474b346cc1)
(br 145
(k 9 18 0x7338c4585f8d942c57822c5714e69824e478ae2bc4597628c2aa394479a20489ea668d72cc236488f530423a394e32fc5cd030a742c276719a606ba72249194845487d2bc5289d07d514488484f52ccbb0b30e5344a318c206538668579a2718d711e1a25184ec4855528683893ab61827a868a3e13525441ce535c7197643834c8b11e26e818a71ae15214a689460ee12241d5b0770912b65f88f2929b8a10ada4214956c839ca6b8ad85155b4c494a3e5d85f851a322be26ea99271ca348d112523e12557cd711f474938a51dc4c4464d719a345031420a897e6b91924a474939b2598464152a49171ca988bb24443853a762522769c8d11b25286c99a718f621629c54cd30c528c3340a6519a28387a9761452ec56c4e48c8a92ec2bc7b13b31481a6e34c7705151934c9493b2166b83b90308e8ee3441dc4dd1940c7b03b8f66c8a114b11956c8189b9b22d8a49762a62ec949ea5985784898a0f515e3644b08b0f6286318c554ccd04d4cd2422a41ccc56ac1dce54ec29c5247734c34cbb38c9f)
(br 154
(k 8 14 0x59a3e68a725f9071469d83352f4cc17e9d90709494a35d1f34c34c4ed331ae28a4ed4b32c1dc518af14e32c9c89ca768185d8cb1a640d4711b2524946c872897334e30819960b65145d8d338c2ed1b0a59c61968d9030cb35c46cbb0cb20669a8e0d728c1cc65a3e0bb47ce314b12e8d9030e334d3b21c35c2b64cca99271ec2328195352cb30c5031a8e2969799a7182946283b99a71a7627626246471a062b6939a626e34cbb27c2ec2fc2963d95b2cc2b422c6732c2b63d93e2325da8a1493d4484cb46c34413ea4919272668cb0cb0a54ec1dd3134c5d8364f52fce345c54c524d313128c34cbb07b14a5f840c4a53b34cd708b0e529c51a8625228ca28a29192925d8bf32d0b)
(k 9 19 0x4391b2a438ce527e28a1ecd12060e32cc439210d118c2cc4dce31dc2cce527e23e32c5994340d2f0669a248481a1623640c71aa624233428cd71ca34434432c7107136432d2718a34c87087292484a908715215a908439ca9486990e10e65843a3a1825684389b2ed21043a425046ca0624a21c1a66baea06d484ad5249f8669a239426c698cb1660f648867176394a94bc16c57c7b1450af9823353740ca988b0cd38c20662a7628c28694871a4249c8c9a61a65d93e2861ca54c609251b215547438c9f484a90d96642ea9887193e2ec50c6ca4a2b54914512734c658a2a421b271a328b88d9410cb146b785495328a988be89128a3346ca862621aea4a5213e52447493a4239468a0e23648413e94a3a28c28a65a628ca164082929dac64cc51818d1b45c1ec23a3d8632fce31332ce1367188b04091e11b50c630f68b8a332c4eca989d826c6732d1734c09892126d371ec47811e7194545ccb1ae81883865a864ec4789d9451a623cbb13b28ca984d8cb46c23265a060e533425e2d94b32c11cbb11931449490881a3a699c6438096065464cd182515032524d81ecc511d22c1492068c8961423d99a206699c6045447a6e204a1936819ae08f1c68194620e38cbb27c5bc1ae3193346c2924889d14954ca2a62153504a193f2664ed070d714540c8d8a313123d1942d4707295118a54ce319623e6989089ca4a818658bb1ca1ca7188f929272364b31310e547c92a069785148d8d3484a98719ca4fc3444bd2140c146102a19962a4719530cb3446993f2069d90e19a24a276689c6137495030e51a29489298a18a908819a60f52cc6ca4e2ec9f0a98bb14d38d312864944c490a0228615265832d454c41a6989672aa7188da4a9c8598a09964e4d945c28234525092a3654ca28d94841b26892512527c5495327e3952909d0cb4a53142ca5)))))
(br 82
(br 108
(k 8 15 0x15212a4392f11b0ea4751707b4cc1d49a8cb38c3449314607716c9f52c8d84fa4622c4d892892a2e3d88e8998f614b1ed270a2a8652c9b8c66582a543097a426589b24c49c24a0fe8f8f60f68b9220ae1ed010851232a40ea8d8fe26c9309993648c2044d92752c4947b0fe4f9a25990b09b04044f90a1fcb307523645c4252514351c9e82d83fa36809c628e45827cb348cd11461a28596e0f609d2463d84dd3327c4dd032cc40d3b1232a621c9d89f14645c8b01ed2714f4bc8e92313d2dcb346c20440d2124e4742dd1b26c4cc4cc4ed4345c1ed0310e6582053b2461664751716e2824d44ec4bd034948b93e718b088b20e20e5189b42cc5)
(br 128
(k 8 12 0x5b85b9ea509ea90945152688cd24c4e4a2a2e598498a12ec45c4bca287aa7223e3d966488215210bf45c4f8e51529d85494609f09d0b623ea59261391421a2ac99a8b9661665b847cb313e6288d89311b1ec24c599364ecbf4cc4cc126a2849a6628c24c56c8d0f690a7621a3942a4931a229624cb30b318c484874bc16624c8d952484ab84ea8a2424cc39466a8a9c852d771ca4844e5415651732c2bc2cd1b11b2dc5d8cb13b2fc2b2a28bf13b2a428665a728b866891474e3)
(k 9 18 0x26c3f8b309fa829c86713e2ec2dc55cbb12323e2829d97e72813e8198a42c4982348b069394cb07918a40824cbb13e48d890399231261dcbb0ea27c2ece556412627cbb4a425e659662dc32c9490d16e1124dc214bf0bf1842fd292ec18c214bb1662dc3d0bb23632c4789316619607b2fcbb4a428cb716411e2ed39126262868a7a3a5d4d302769c89621d1d2ea0f4216869372ecc509b13b1dc9f2a5211391413949912210b1a6216474cb01e88f90226ea29125d8b34844881025d929484489520a99471ec5ba422628589d90b2ae244a959c26c598d313b2ec6693e15213e4845998a55c55c9d28a3353f14309334c4f4bf14532c2764888128a122ab8af19612a50a624842442b4cb1767a8474bf15a22c598bb14532c54ca584ca8a69a3e8b82849899a28c4892115222e10e569962bc4742724c4e345c4ed2513748c4c50b0e31251369b826d2550c9f137038a6e4949f484c509113b24c9190b26e5fa068485444492927c2dc0f67189b2162bc1fcb31d42cc9f42412455c3fa121c42cc9f0a08854a44faa2aa84fa121fca291226427c5644fa6617eab94516413332caf28a4243f86597ea399a28e334a908927a0892162cc71b122c61632cd2324a4ec93ab2a888b90b07b24c27c9191727a59a120932244c8269666685f9521235448d8992bc910949660bf1292cc850bf51c2cd091d454a4210b07f2a69782c93ea889d89d99a32d4506128a9084589724257c4dcaf8fe514518af87f1242dcaf42424c8592f2644895a24628a5985fa2e42c28c48d510b756424ea899624e5993213111e48c939372369e8498c25485f8b348423c2dc919c626648cb30b346c4d89ea161262cc3188721665a5224220645c28d232fc89394d1)))
(k 9 17 0x608da364475211211264a8468a189e282319a21431cc8b0b299a474e51391432647aa2e8d8a306c8d12c622d4f14629649813e3999a514908c10a2a1a2329892124c205091092841d44249f3654342c42c10d33543296474930732b617645a461ea8d81824989490d16d0b1ea364364344932423d445a364d85d9462764fc54921024ccd212234d11214ed450732767a84253108cab61acf52041527a93a19a869a6538b983054548c948848a283b3443453f0d122c3351712a2a43349d34c48c4e94619a23299a1a46d1f04a8f51022ca72982344242b388b3643444291710d131344434d915a4993b0a192645a1621222e47c868a93344d49093f12750cf534c23e9d91d0fe42c3189d9261ec8da4608b48c858e528cbf0608d15143344744c8ada324e454ae68684e9424a426c668b58cd2b617e4e4afa4e86810a275271024d860a3aa29b20e62123d95b48c5144591d3d40d9304364d12629982b299a3e133274549b2668a1a121a27aa9615b48ca585690147c11652cf549c47c91a3a1ea849a60d91ca668a10e52968f823445d3d4049c8ad121474f509a9173d5270f51274348e87aa2e1267292126d1b2cc2b45491a1f44088ba1226420227c991524e8908359524484f9767a845c409ea6c89a90921c1f51d1421b210e4851d09f4ec5093131421227cc526c3643150d152394af09191f28448d4715a2464f89b0ac9292840e6508a3136848a94c44c89d97b1811331f4ac93118c11567054a624f84a91f424af344e3))))))))
(br 122
(br 129
(br 108
(k 9 16 0x2461662122aa9089d10a5049312121cc71962824646384bd8b16b59d4912f0694f48f9660ae6093302c99619645c8f14248431d1f51c14a9d92105faa24d4a4a3616691834a329c8a8826c54d1f5441ac8f89b464c109b1211a4a90912345446594a8e95617e11d085244ab2a42ac6889b2cc609322762ac28e5592108f28635d172461565399619a5988c89b2460c69a859a2e6093e28246c2ad1f15113527d25246494a393e35c35d230d728e8d892a1ea489283e9235343a87128e8c84587121e51c8da4210f38c204488489168b92316626c1942c69292226a3a95607a13a48cd71224997e2aca388ea364843a925544a288ea922a65154115143cd108da3a45c8784788735c35c59a4611a1d4478672ac4644953710f4bc26e8ca8e1568e8af8baa8e90840a2e26e5283e8a30ee9193e6581c450481054d791543891b4d55119524a1144dc9508112aa69411a513a9aa3228e1d4458931472541563a8954d521304b1095292136162475495b45b42aab6a66908ac8908b15b47112f08b962b68a51fc196528b114246c25431c8da42139484a50ce4d85f8b1099936528c62b64849989093624c4f4951c414a4a84e49b94a255211623f84dca290f2c42c49d5255f11f2420e423450ad6254334608ba0e25884b96716626c6b9260c6a4a9089091a6644845918d254a55442c45989f0a32fe4e82acc14744a93946418e5fc8b9662aa9b89ca2613a2c4bf0bf13928459a1e18e11a4fc4aac254c8d8c18afab69b850a8a0b125549117264d71551ae8fa6a6184a823ca28a332c27c659561563596228432ca509f1625380d64751f2acc712614547c514cb14e458528b114256c22c5593547cc316312527c43c4fabe4e431c57d6722e3f858a3207f45d432cccf)
(br 104
(k 7 10 0x990c117a2654712102ea8e8494a1212826a8a093214e52851d4f08929cab4cc116438a386aa423faa638857a8ea886a95208f2f4d324c26442467112c4a8e224d30892a44c9221828e9568f83c8514a38ce5483c8a94742247509921e669620892441547908e8ea16447c598cb43d2109107f11aa895f424cf)
(br 132
(k 8 14 0x6b986152528484484bd09f4642ac2f49346c5294ea3835c6991256869982618a90d32444c9470a3a3614b12cd31232cc518618549462cc5b35428c2b84b07611a359222841ad4711b22c2d6459ae498498d70fe6197a15a0c11d41acb192228251cad23c5049893d06b51d6b0a09222b4a52ad1f05e8c315e8f8a294e2ac3585391f2842b44e46b13e8989c96604b07f2cd4b1a609d2cc5e91618e166a28a11ac2bc45cb32ac9114513a6599e0c70912fd3b2a651c17e8f93217e294638529968b845cab16631c9f0bf22e1512fcab13e6a86988d19a2324e824551294484a133ce3)
(br 140
(k 9 16 0x47cbf18e08e92228e4e541264538668a947ca88892ac2722a4ab14e4f84e4911520e3242204a928a244a0912544bd13330c67867acabead64e9250e219e6a94d067922a38544772fe9984899e56833c9151c22e6593e23e6ba8a1335242b49d9022a24faea1470cb2049d1262f4791250cf51451d351512fd6904584c8ce4741e97a24451c5eb1a274ba8d50912fca907923e0f299824d5135c1e445a8e2a21e47511f28e2a8a897527c1f4a94842a2b181d54d141265471452c629a29ab4a8e5444993e2364d44d44d49d0a8abe90a8a08f51d370870e21d4ab2b45149b91f35ccd2c42ac534a08c72368f8559233544cc6398627c4746a89f2241563549319627c4da8e0ab5449b89a8358a19262faa3aa228ead857a3e9084d8ab0d61568f891a6eab8a88a88961dc8f855ad24885944ec26c479561029baa24d57f09728e1366a8961aa0e2499355a42b4774ccb10204ab54431c5fca3a662585f44892326a588ee4e84d8b588f2ac2ac31d1d0ab27c46cb15a43b92329cc1)
(k 9 14 0x11724611724665847c32d172f56923a21e5f952145524911751e42464f87128e24450c548921251f424a6a15221e4d8a19022f29a8f266830d0f09299a292878f22455116908ead25d4b10a908e952558a99a68f8162549590a95a4a1af69988789d0931e42f4b154424a475511535a42aa4d9472d223aa8a661512b238854cd32ac24c69a861329aa3ea08548ab04c49b0c744c9192650c9aa6626a34c750932253930430c2b24689b22430875151112bc8638a715e2b299850c8b33d390564754d4388598bd186a888909326c790af08929c13e13e56c872f4224ab38c12687a3e5480fe46c4595a292928a48926689a88b1495d469098815a65a92baa8628eaf96d0c35d4a510f33c2f54709b1964f8ba90208e8e25e926a882aa6a3c81f48b0f243c8f8a48514cb1c4668d551c8e952588ac8a91261315a43c8a9892a364dc4941c53b2624dc790554d55104faf25a4a92c413727c7909b26a50c930989625489b89322424c1a44495653a660a8986388559a61a628214e699120f29a887ab249824d0f2a51f30521)))))
(br 139
(br 132
(k 9 17 0xc30b7304658ea23632d0f11b35c528911560d748c5a54311b4f465850d2327a32d6513d0ab2fc659671474dd3b0b726e8989d947226b783545493e2ac618b349c548ab14a28a24e2a9421524e8598d72345711b26e44d8b0bd13e29461846c7f4dc5f86193644d5f14311226c548ab232a4ab65d85582b51904e8a52245b844aca2824c890942a18a18d72caa598623259424d3108d15b2cd4514555415a275452ae15a4c47f0ea618a29430912bcbb48c28a26e5b9760bd5149308d16e61813a56aaa16e5d89150430caa85d96e9ea268f8479131372462468f97626c5bc8f96617a2465d8919662ad5b09b246464c312313649d53061a2624659a960ad27a4489b32ccf1410bb15e242529862fc2ec939962462825296614548c9792108f2764f833a32498a293d2924c84889ea4e464cf05351f48c3f93d0939ae47c9191a55847d2318650c598a3868a7a8d9132dcd91310c317e2cc5da32176508908911325685f89e9662da5d84495a4684c82249195a6182444a89f3545097618659a861aa1964f84f86a91a5d8ad126264a908fa824c42749e952528224c32624f428a5691a594224a3a820a90c32846d0895d430c9955428a4c53b13b4849193e0a111a14244882364bb2dce3)
(br 144
(k 9 16 0x514355690935648517a2b24688114a0aab42524a923230823c8f8aca4609556cc3061a3e498aa9410ab12aaca66608cf1c62947513327e2bc7189b28446c56ccf28e0b7564e32661c6aa848c2ec559c65e8718ad10a4995231217654a3e19e09f2ed232361962ed3323e68849846c4d926514c30b717a47426c498d211e4f8839565d982448a28669121c44591b1a4305550c11243085d45d5430e34cd551e4304ba8c69751e5315a40f2998a29751471260fe918f2a18568569366243f99a0658f25691a19628a5dabea48a193b0d54cc0e6a29861aa5989995615b2eca3a461761d4e346438c38c3585a5471c649ccb0409c64d93e1822e2928c4a8a634aa96d2925d8a4859aaa8e9525881e4a516b3542fc2946aa661aa5788b0b1304bb2960e62cc2ec9309326d43059a665582c47907911e2a62aca28a1a6e4eca15645145893b464a485d5370ac9490729ba86182a28b69454ec559126186394b26a584ad8609492aca28608ab4ec2c54332c1822945bad215f5245b8618b750c89055a92548498ba8a9224a1a8a5841744ec9316ec4a362ea14244879018c46a86a495a1261e4b10ab1262dca938d0108091d2fc54cd702a4ab12a295010b735c8e887a461354cc9f11d504b315b23618246d4311b2cc2fc284771661626ba462b22349a9414ccbb0c72b652c918b0a8618ea9863a8a1822ec2eca114a1764ec7915e2824dcab92322c7308d2ac13b11680a862ea9991e11a2c2b685296e2869a8598d75151b30c10a5588d15e1564485592a0852ea4692726a528564a52a4292a397126a514878928c12ec1c4a49ae589960a127c524929752c42a42848f88f234ab38cd9)
(br 108
(k 9 15 0x564b30bb525231190a096e25e49a021168e8214cf162294bb44c524478d715927c17658a3216e2349aa8218e4eca1a3a6185b95b0bf22c22cc305494a2925897611923c4d4ba9669d9c60a0a8656c33d1332c9d88988f2c650ca988998e5d8659562865345156148d2711d1423045b5491456049e85b5495a414d2c54902ecb3525814d42d212a61a8a3029e86184ea6a2ad59061932156468a95250114523e558c319629a5d8af05daceaf827c994d48d0bb2cc44d2706093a196baa86a08126c2a82145304810c12545486084f91d5d4b11694d45d458a928ca663023325c438d812665a53d1370e323aa1855d812d24cd3d1811c61c6cca4aac830cb318133219aa69892c54943c166a1854846ada56c9b95610a528b489791d5c4b717127a28a5489923ab28c68c0ada2dab485ba8a15650c915344bc2a4224d16244086b86899623a59ada11a0a919c8e9962ec3f865a6a0810be5496d1631fcb30b311a0874d4bb1351fcd72c426a35c919626185485c4b122c11e659021625985890e2ea498588d12654352411e1326b9562ec598a296e28432ca55851b)
(br 102
(k 8 17 0xab244548b1524c889f9494c44c4a49a2122c684058d624889410999822625150156456458c5b53f292a28c6a9629a93a322663442c5010549234c4608d11495c5a92820d726d1113227e19630c55aae52c2221528093e32c498ad2d648cb10b318648d6352498a66162644a4a8a8c85491b62433c71901565751491332928094104fca938ca9854a669880eaa093240448a32c0824a89a7e51450c898cb1c69a8588568a927c558524b130c2c4cb4c416e8094749c2ac718930c10ab2445488d126598990548d12ac274c111938c9f0609451452accb16b2de5984f887a225158b09f54c2768c93515211127d4738cb110109f4444d4b1135304c34cd69)
(k 9 20 0x4cc12651c9d85da7e54c938baa6624e558a39aa9891b2c4ac85d8244bf2c48f8b324e32c38d132962b235424cb126a99a3212623a8d89d11d09316638d3d24e24e989560b34f49891d2dc2e21c62ad750cb1c53108e90a9e88ea9a52a02133099a9225412a8c9494c4a096216632c989022249d0e32665893eb185897651d1905d84fa668cb420989962625e962d484cd31132684b4b3224638d89019c4f9629991f2042ea4fd3121ec08999311762049ea92196b89592a45085485482664e89da7e22cba95a38c51c9fa9a625190a93542f49913511926a99a9246cb12442241355253328e47c4c421cd52eca913d11224c5b90a564245413442fa2c49d1121a21610c3604369324e8a166424c55c9d0b14d5490890b116e4ead21621a49a85981a56d2ac58899a32a48558b10bb33c890499662c4992442ac2826193aac85b85d88b44c17e5b9c626c0e4cb00ca3888932c5b8bb2c46392609d32c7189b8cb17e2cd1b26a2dcab2a50151422628661a7e0b74fd01059834996988588895041864d8a9564565430bf8b12c6a09594653309b0b116e808bd0405711012c4a913147c46c9897606d24d61112cc899a820ab40450ca09532465d8af9352861869ea662868fab2176c485d53315b09f17a2ac6585d98617658a66bf8ad85f5335fd010658bb4cc5850117d51d27099afe8fa32a285d91905555b2de9f82c53d0b751449a0210122c5da3e898a19960bb4649a831a4e23e618ab1969d888947202a584981e50126a61840461a86126ad9532ed0f0588c627c2c4505352be13a2c5192cca18464ab26c2c4990b59111cc27c9b1566a827cb31565e85f8b31564982753511135449a2605722258823ca29624982a48511e282499352accb04dab2262a18aca022be2f45fd192864984ea6a1431c4515355044d44da2261a6612723a24e9e849a861ae2ccb71434cd0124a4d51b5a4c1)))))
(br 137
(br 154
(k 9 18 0x1071220795445898216e18e6188111a2442ccb12726c85a4791324a48c85e438d0128454c9115320260a7216e3444a450a7213e4bd01182604a9055284c71a20ea608529161424b89c8cf0b88c25292a2a44cc8d927072588c49611534e48d13715331c910a50b31d499365a506198204f97a8883a9820c131d011292a408d4a4a92dc5e4cf4e42a429694942c08809223685b8195292c42aab4929122265111514044cd19058a52464a905b86098649432c45ab28783289998680865901266a08499226c93a2d22525b85b9b2054d295a4b127c0f2244b11b2a8827d3323631c8798616e1426ca722322c421e359b26799a0949765891f1c62522a6464949624e49309988ca025444653b2c42c5292a64f880a5e16291847c9910146427d290c14e44048f9293120ca5889ca5e5496e0a92020b1284bb1665b89103396e4c9b21662d62d6598d638c6986c9392ec2cc69a9632c4e99e0bb464265010bb0771622753323e544c1050976176458991664e4d930d45)
(br 159
(k 9 18 0xb11333549313b1a62cc7186085885d90e25d1904397625d0924cbd109166126358a5424598a12322c4bb12726c23cd908495a3648133c4242b4284bb3044b8b88468ee23c4b89b2cc4e4304bd1b4c30b305d93b23a5e9860932f5530bb21c55c9388748c8b1191a638c4589396613b59c678d920e4985989397655d23109272232424ad23a364c32542b46084f46d15a2b23324ca0213a1d4d906c9828e836a725996e0a14240d95b4c310e266678618cf4bc5293613a24c5e86c98619e80a3213621d270cf0ea4bc568bb0ad89b4bd010c14743653b2dcc70d514a2c440460969264304214b7246ac8a299e0932dc678b10b72cc16e26c8d1625d8ba9591755451d3642f42ecd514a142244cf424d10bb2b214a4f48486ca7228a4e51913923aac926126918a296914d4649e88c93d364365590bb4245c4609014e4b72a4464284588d104bab68499e22c9d84ed250a2aa693820e88aa25155f23a212465372465d89291d1624bc4249ca467185448ca222dc54d3923a0b718e4d85b4bc5a48ea768088091119a1413444c8b113b4456915909d102a88aca02136889822a425e26ea093619eac8a8a762d25451112f2762d84dd112ed194cc9f)
(k 9 14 0x1969794a0b34bc4d81529c9414bc8e94a4984a8424a11b2b68598ad464c309792630cbd05495a2ec8083046ca762e6979374e420454a3a49cb71190a14a42a4e317624e8093e12224e2ec5949b12756d091454a459519079404166508a51452ecd933c0ee12697ace15c24423e448439272ec49a1217624c589825e849c9c9272ec4d88121e6c96616614149c1fc772ec4d8a294126e40a122724049533c1669392920e10149c948939114e449c91937424bb047a1249c8b1392129d8478889012123b9364f84a428a4f976848d902845197a948bb182365392025486c8459110792a4404c14e425e3685d9524dc16d1f2528485e88094a8d84bc9b17643c46ca909ea1e13e9ba12b682b4cf14a12926c871162cc444529769398ea981764f8d62362ecb327d8349c1fd3709f21c999361371fc998c615126c26cb723613e6584f966978514a8a5e4742a24fa520afa024751b296504b724c5145448e929091514d912725e84899884a8a4999e0d349c4052f26621c24c9119e43d6b0b31a621c5b9091330b746cbb23a9d824e5d90921c4d8b30919292eca882ed272c48093e1761514f4aca1e51427c9385793627a5da126788d88720e31c9354c28a9184749b93d46c50cbb2465b8a98932464dc5d93e0bd514cf0a295216e474ba951364488a28a542433c4d93e9785152f2a25644f51f151494425230d94750f5c4d1)))
(br 131
(br 144
(k 9 18 0xa88a19515dcad857a8e9b99e4fc6082fd472e6498448cf26eb584a463860a6eb684aaa24d41765083895a2244786795b1ac27cbb4dc6a8a091e4a823c6b0c12ecbd0a51593044a96b26c36414a9491f5dc808448932845dc5ac892c41765ac9a8b59429b99e45a86618938a90c34d42a5472ea18230d512ac36426ca115e136608b117a14a17ead89304711e2b844a3e45855480ada0ad4dd5110127255855a6a99aa652c2526194b0a78be937545332f615124d7351c24d5f13356c266a389999e30d6b32c2ec2ecbd0bd2a615252854982498a98a38ad12a808a991220415c5e854c8922c408a99526084cca9a02474304ad1672ed6b2ac15a6093330c679a61aa1aaa184e4bf12e34c34c5f94a4984989488734c57c2a4d32ecbd13509aa8e5d89ca0226a8f95105491d2a24d49caa62ce54cd30549a6545474a454428ea894f59c4d4a8aa62a22b45dada9995609b94a57c2ec9b1266c82bd5313615aaf9393043652915315f26cb595128425249a6a143112459351962865e96261a361422c40c65ec2bc9f50ca2843854845982558c30559124fab62aa152a28a2a92589760cb1862c44faaa1569c82a53726a564a3860ab65248d8d32ed331490a311611e5d8ab28430eac94915e6899e0cb554508b68a12ae5d9470479761765897a0bb16234c568c322c8907f35c1c457856cbb04715e564ab2849f0b10b12b4810ab0a11625d9a20bd1962846693e11621c3e8a12362145797613e3545795a54a5217615e1764594a2fc608aa8a30c12ecb115702f9164698615e46ca936523)
(k 8 14 0x27649c2ac1cc5da4e558a28d933c499a2999430c728a5449c92608d2a268a66558bd10e8d85045d894a8e559a609526cc327a4a51b17a4a49c95146cab0c150c2548d9514cc30523063a3654846c46d45266544ab344055a6668939304344a934d530619b22a631d1b28a4cc949562464048e92511b09f515292c4a917a4444948e9292360cd48c878558559232a51b5b446c46d4557c2345d866962a889292924669821ea2a464cd43345490bd17626c9d82a4609a64ec16d16d3b2ec930a51422f4c304d95113330d252862a21b261a3a49c9f4fc13e3c85d865aa294894a0225209d9422f5294453906589da2230c9f33427c5d901050a523689d0a13342025d92311b126658d3514a902365d9524fc2a4d35143c832c8d9622d29499a252a89a205d9569985e9a624c5451b17948c5a41d539202544c330535))
(br 135
(br 144
(k 9 20 0xad8956346b8f213e23aa88b712617aa491614315caf94942413e29c6316616e499820b34049b85f8d736422ca9aa226c8488d12a6c8790d92ec2ec4985728422457cd909b2ec2b98211e2f66c8891494dca296233d430b72861534ec892d6276a5a3e6189785899e0c358425ea8a6e6c830c8f40424c24c8f51c2c46c90109b8ae6194752c16297850d3733d5b01e5512c42c44fa8e4046c8565370c726ec386ca125286b86ca6e61a76658292588588d528a5d8bf15f17624ca751c14e5d86a91624c284d7166166678cb1621762ccc156c2042048b1826ca4611e0a72864685ba464bc24ead93e30c50ccf5140872a5470a2a768f95113b404d504fab62246186091f54447c9308f23e2fd470548813548f94e1aa8084499ea99a61a61169d84e4a5052a8634d4726a4982b65296724d2f0a70ee2ec21c9b0cb2ccb109d9760bb21d4715347cbd069a8e14f116a3996126598438b156d2309b246116a185f92614e69857c8e9b253cb315b29e166b993728626c69aa211627659a3e5b822c428972942b44a8bd1663f8809261123651f11f0573644994209b50c9b84a89b2242b48f15347c57c5b9425d832c8b0892f422cd90972cc2251f2c4c346c2244e49794909790e27c4988b224a90895440bf21c9a8c4952919510554551e432c6caa24f82f47115a4996210e24c21c5e89325e2cc589521524f8a89426a826e5892a25c2549b18e2cc2b49f17a10e0e22b942618524b10aa09bb1a4d4b117a3c830c6d09b5444594234c4dd0933ce3)
(k 9 18 0x51411e2c5471454f46ca464bc365610cb52c6a93704490908926c598d92dd1b08f0bb4cc4ccb313334c8dace2a232c848b314548ccf0af87193e19653c9c89f1c65484f9361c6438222719366783644dd095b44cd5f30c2eca5a4eb385996e4ecc703c9660b3154b48b493a24a262b494333424c2b53111b345450d109d445512c4176849511c6246a28849a22c4bd05999630c5144ea860bd1fce307f48c3648491a058966a583ca6650c9b10117a6999ea4892846c7f17656c2ec9348c30d3b0934bcd7035d3924d67012cc124ca70d914e25e8099e246938998538e312759cbb12325e49d5b0d326c2ce44460a6649c24e5da4634c9d8ee4f9660d356413d24c9186190e8f88f92324a5d89e99e84829ca392626e6345927a6099111224e5089b93d424304a92ec678e34e427a545091522c5492f42945d8294b31368d89f1091092a4e309b1b22ec8099e09ba124046c9495b44055f30c2ed2731c28a13e54467a6650c459664ec212918aca762c44cc5999e5d8494cf26c8d81665d97a29cd33455307509c89310260aa23344e8a91620e3514609512b2286b4a6201255128a33491a6246cb1272a482cc9d0bd2443482ec911862843340ce598a12921c4cc93a588f2264266b48b498623e4c9820e3554a4a728884c87905d8cb2c4a905b8cb2b2a28c3304c08999431c69ca020b11e427c60858922133544a109109f3342ccb160422d3912a2a89b8cb27619654533059aa69185252326631cbb09312a4e44c846a928d85889913e2a2529c6d28236a898648c5445389f38c0b130438989544545251326587189309f30c52c4cd252cc30c6591619652d236649d36535))
(br 141
(br 97
(k 9 16 0x1350bf0bf21d3f5b44b8888d3ada48c9a8574dc2ec4f0bf2dc2dc4d8ab0c12b44d4a135c38c8f850a722b4264a49ae1e43046d11115a4e9c6a496240428a809821c630459272284404d90ea14940458a3a0b747c4d821d4357c57c5284dafa0b1514b715b2da91836a6a445372ec5443f8bb20212350c4455126a9b8a8a3e6ba424a86c8274a196e918d70b71625f86b92e10114a1623f9351390ee49ace1352726c9012865b89a92eaf8888770675dc57c931010ce2389490127a364ad87f1554d4b70ad8ee26cd709323a404974bc364a584e9562862b82653525c2963296e8f9661a64dc8c82c4ad0870a12ec4dd1d1e4284d70891b52109a976169232a889aa3e0975a5334842ed110bb26e9c98228a149224bb05d9121e5510bb4f448450a528497a1554a42b51922225e4f49ba021e44056529216e4dc8c8adabe84860849819c8d5b45c49096e5089d09b2949a9b20aaa425285b9822b4404c19351c60da19cb7284304bd4e4c7)
(br 91
(k 9 15 0x4a46c89ca0259849ab651c5d9370651768f8ba91d08ca5e4dd9938c0da71b0619a2a2609291010fe166369520ea28a5da1229e63a5e2cc9e94328e166a68a893d4749185996110a949b212629c39a524749e839847404b328615136450d2926c24ca1a8e15f50c1124da6e2768f88e94e5d81d48d1764043f9a6b39a21090a72ecd10bb2a4bd05d27250c4a5231c62522a49c9112341b29c9454bc3346c8a292948cb14d4095304304b31093446d10a0c11b49d1291c62cc5d8d1232404a909d2525882e2568bb2a4424a10bb3045885d85da526889496903396624c718d32a5010d518151c2c501465450ad8652cc5d93729e47c4a48c90138cc706ba460a131c2a4bb38c49838cc726c22c5dd551620853051d04ca5e8085488e9169c9666ca7e1ae50c598a109538c448d31561c64b89490915a284224a91294e42aa3a9b20a938c1163e94e2cea181b4d3286358af93726cbb15f12a1a25988b1452e25a4aa9520ee57a024681b234d551d40772a45ea7271838c34c6b2a45988f9425689491f0b3364d709b07711a598e34052f040a3217930440a8a284aa868a520ad90e5387705f1554a43b9452b4a90a91761422544d9c61d41d4c10c1405393542bc2eca2a465d45d4b30ad0b34045dabe1552cc6ba9e588718528c13640c10a5204850a55d4d955436458a521665486089d952b48af86986096638d4f4e42e29c8e34dc3456147521)
(br 85
(k 9 16 0x1291b22d625e93a022ea4ed1911f2524f51109491924d47119111252a3a6627a51c29c638b353c4bc4bcd347c9b84ed3d1274bca38d323a1b24cc0b34f4d94755122228a2d63686ca8e3352959cd109127215122488929272465710bb2a4bd0c70d335cad82cda710e276c786b86891ea3a9e16d2345a4a8a8e28e2cd1914734c9c8d351c409291474cc20432d474ec43952b38538d71b22a52303199608099627253ace638bf17a1a66b835c910d7364568498baa228086ca3a15223488a7259a5e28e2ce3985ad674cc91a6ea48598a2a3e0913344a50908f3642b65f94923e292438c716654ada2724a42243f8a74241226b96612f276539a2a8835d5b0d751c51c28e35d495b56726c1092525388fa22276809660a747c5989b34421ca934c5cca78a38a391e8f822d1f08b2728094f2cc47c871511663f89b0808d728e45ab693aa615314714ead8539534bcb9af208d51cbb899056a523649c99626624cbf0bf54c4e4a2a5eb38b187d4dc56c9b9421513649c8bd15331cd712f14927a49cd912f4e4b30a6a32514a886b8b8b4e176999b21b22a52947d3506c90159c6b96110156c5ad1912914e2924a45496214e9c89c9b214a4cc31cb3926808699aea782b55115135c998d08935142c42c4d74d406d4d4b4aa64eca89332ed1f15126611e91a6e266266278c71162324cc6315112631c9b14f126549350531364944e53554c2a24789b14e23ea98cb1ae1822a56734c4652351d21)
(k 9 18 0xa1a42444244d72ec0ee6c91132c2ccd11210ee15e2ece309092a22c484a90951372a549094a8a484d132c2aabb96324e474568bb09535cb32c4166588588d132c990a908b4844ccc108b344d51490bb4a432c4a4b329c484b11370bb29d330a728622c11e90996a389c8b10ad1769091138cbd0ad17e51c3042a5010c119a5694e152304910c128e48cbb09a8d13644e8911472ec670c119a344a392e04d88f276639532a4698bf054854a72638cb1392fc918a72cc27653cc715e31c6594357ca397629c918971a62fd2105989b364234851474243648492229a4f41fd292a4d1121272286274919b29a94a15a2a42442453b12f474970ad1522764ba7e0672349e88caca1225884b8a796638c65877054a428e8578bf4e52f12f23a53ace14f14e598bb0aea98608a931c06b1c64692f23a54cd313931c2722b90912e5f89094e2865d8588a92324e460996a397a1a622c2a4b302a49da425988b25c29c29cd307d26c5d85396614e33a7e23e16647c2cc6989b4fcaf94e0a792e5989b4bc7711f05e9c61c6698b32861a6c7a761522cc5d853936af8538d30bf1dc2cc6892125d2f59c2344eca915b17e2b697857d2f59c9b23263831cbf0bf34c5546988b1425385f053a422425f9c6a39aa4981b25d8a91169086ca6a31c13a9a9c634c2424a8c732c2464fcbb122334524bf0e31ae2445148c86ca462a4bb4d414e35c8e85692a658608ee12338c8b07f12e22c9b0a1a7648ca397617654a4258814738c8096224c698c12a4990a2982069a8e5d8810732c450a421422a45d98e6a89184784fc8f48d432ce24653891ae614e2a55b0b114718208b51d230b12ed211322ce849962122ec608484bb2a4d323e23a2b4286a495114228eb393518e3c85a52929206d4a497a422464e4bb2a42a246549244e32f487))))
(br 143
(k 9 16 0xa2a6a1292ea9d96eb39a611618223c68868932182448479526987f10e33d532860b35b423c48c932a449ccf06796624c5eaa21a21769389319e698398c719e232498a888c99e4ecb5856d2f24c1fc9394b54cb31c619e202559a6b3834cbd0a1159464c730c54c31cbb304ac9192022fea29510752022a22ec91364ab080a8a97828a4a8ee1565985d8ad0d9404c730c55d2317f15a67a6a99829628e5b9a616ea18a31232cd710af2ec9d85d53b31c145122b893b09148c5d9a230cbd0409a62ec678558cf2bc33c33ca715649c6b9660ee6185d98e15250c9d8568949ae33cd303b9a65d97aa9a122962f65b85457b1592dd3b14b33c51424d1d08ca12364a2a46212a18ab94511d4ecad9432dc33c46537246999760a54242cc276569525b85b96216e2f448a3215e54c8b0b748c16e848a5a3267831c6b3642463b9767182a4bd143071ad2a596e16e5d8b48b49012a46684a4b496ea284a8d117aa8a7628a9188899e6986c8568d72661ae6c9662528e8b6899a6a464c709528a424266639b25d8ac9350891452c44ca3215a468d32f4c34fc54c6793b024c5b8da54c99a7616b4dc4999e5d85042ed533049a97515e2b44041b4999532eca38d72ea9d9560cf16e5d94606d21c5ba862b60b711e458459ae44aa25b9ae4d4809430d7514aca7613750c0da9da021166b823956a9856c5e912aa89493b2ae514b58608da286a99762da4045455509718e9a9431014640ee588932b42ec2ecbd2253304997a286459a71aea598615619e30c5b95a2942a66182b48f176558559aa0ea2ecb730424c2ac8915a8083a82acbd2ec1769496e156529a2112126949010b72ec5595269855455962364296aa94216e51c2f427e5796e0962bc4394230d4b0a928e4585b9092ac2dc3c9625686982dca10d52a45895a9d8548448bd21c6c83f94215e5889f93b2dcbb38d21)
(k 8 13 0x51c2c48ca8a1526c8aaa6a2a646415754cbd2a4444b31b20e22ae50a6a9c8599372ae8485c4a90a913e515090a924442450c9ea725084a5452c42aa5f8bb0bb27c4ecb70ab93e619b29f822cc31762ac4a8a296e11646845a6a19a9d93e28e21cad0c31d41124296e27e2bc4587f2eca103c97515ea187126a2dc8c85693f334b10558bb2842bcb71752c4d9010e11e5797a31853926568234ad2dc22c658cd16e4f832c79116588698388d52724f9560b14dc4f8ab16e1852bc9fa7221c4e5470870b71562c4af55cbb2a521))))))))
(br 114
(br 91
(br 133
(k 9 19 0x4288c89ea3a29694a8649c4a48484e90d14b15699a9e4f49088e8a18ab53cbc97f2ce99a322329092727a24e8090aab8435331263b89994221a0ab0bd59d191424ec252484cd2320fa1021e50d26c932aa9988493b34c3348c9460932662ce9d99a2944da0210d24c51840852d0d1024993642452a8629e2665284256726ca1a7a5384d82141f4869268c82968c9264d99a29425224d6530c26c868eead82766989321250c919511091569e849a021514644d90d2029493214e126126a19366084ed012c4484a135c5141c4808850ee12a1191f551242648b130c30c9b14215226448426d2924627e4a49d8fa498918ee2424f4a14241361f4c90d14ec424a51628e8515191193245097a718264d710d28a0ca3343345f25c53c4256323aa58a292921a6b92612e3d8bb0a58a513a4a8a59622023e8a588caca5688c92e6186390928c0a68494312928c33428c7731c2b4c343c2025494109fa028d90d11b3442c5210359028484c8d719a2a45293a0cd4fc618d7116949a628a3344651d145286848aba5235d230c91190d14747d24221c528ab84fd570994a47d0971eca08a51170fa698a08ad30d0938d1f)
(br 141
(k 9 16 0x49c6b84c859a4e0992ccd740445459871a7a59459543424167474a1a52334c083ea325cc3354124242821ca080f69996629ccd03ca020854f490a3a4d87188e92f4f5095cc6185f89b0a18a91829e90d4744248c8a11f438c50c848be2b63b8bf30c4045f99ab292629e5049095514f1c65950113323a9e85053d1c61672cc5ccd71c680829cb324638d3709d16622d4f1dc1c69e9012842145984294ea18668e300be61a2e718bf50c2cd4f066a5e19a3d8719868c838cc323a9e9269d89b8a50bb42442429ca91829e843a32182264d72f426c3354f24e30c48c4550919a19a5989b0aa96261853ccd4cd3713923253cd704e4a0a124ec2cd4f10926c4ed194dce303ea4e18e528cd2662724649494d282b1866a9e29e9da021393345352718686a2203345f514b183b93b2826694527a458198bea783689494a282a2a4e14a2a44c87b1f41422a429c9953c3da121012649d96b1212841ec3c9626b96628a0fe434a794a49c6b835a7e1ae1ae4c8ee0b28d6468990b325ccd34c166b1829a5999aa78464cd0cd2cc258848aa9d84bccd1a62f88724c4a452c50d6527a5144fd9111553c53ca50a95050938c0994a480aca099254c12121112324a8908fa648888a2a32484949090973059104ca8a3250d30d1f)
(br 135
(k 7 12 0x9d8bf1ae14a23e6690d0a54a42a4cf14e1fc8689d2944ec274a9135444ac89da5266a6621a4a4d72cc2a294850ab22649b0c114324635c4a54b24c22c2fd6b47c11717e4d8a89669991f4441824f89310109d1e4949ae4cc4cc9e8b12fc2529aa3e9d986093334528d70d72662f68f8f6222458849470a92124988090a2f54309317a35d6b0808a92742a53110209d4056121229e47d294ecd3)
(br 139
(k 8 15 0x6b82c4d70ed23058a46a18318d626c0c62324449b4dc2bd1f4cc47c47cd707756c1ae458bb50c50c5897e1264349b93610947d4b0c104c9ae1ac9d0c92fc274a2a6e31d3b05f0850ca274639360d62624d858aca2bd3711f0988ca2c5370c9136a28ee1925fa666182fd332964ec6b9562761012a44c86189d46484a3e11947d0d0a2a3e2c42c50135c559a60d1133404a90a9142ac84aa720ee4c8344a51928e83454523a464870a1939169345311433248c89923a4d81f41fd3117b4dc2624dc7d12c1ec5f58c4393d2aa4f4a694147cb093707d4642648e94a14a98a761420b64985f50c28a50ca12224da122662c42641dd594042c43ca724c49091913b4242223e89b0992144448a8aaa424a89c9312c4c930ce3)
(k 9 17 0x4f89929e3e83e9a22c42745085453b4dc2763d89f4644ed4313b53c43a120a94c42529d9a22b253c4ca220994dca7943424a513f0a89572645b0772ec3d85d9626184dcd10990873445887115a26e26e3e854a1a53ca192a2d8588a927c17c930992ac2aca12bc0c74ed0915107718e84af62ae4594b068929232a2858caa9435ed0915109d424464848c74553b1092524354b2cc28a2da7e0ee28a12f1dc2d91d52c304588989412a4cd0809195153b05494a3d9662bd3301dcaf14a9981dca52765184853b50c4242941028ea1213a434af2b63b8d705ad192123b85f4fd232ec4fc2756516f02656746459a6e2fd3309daca1654ecc131c4644256552c27eb2a521654a45949d26ea18a189505983a8ee405332642644e9928689f8771193042769f93228a58855d3f4a42644ea12919860c5890af645a8658cad884a7649c9f8aa94352c2f64843b1669784c45492912927e8091913b2656f2740fe1169483fa024c9212120ee1f4a911907b4a4d10a8932274b49211622a42942f8d74a435d192054508c952544888528a94a480a1a698258a88c9474424870282548a15ed09054850a12bd9332947b0972c64c4af13f162264c307d1292a22bca0a1229eb1891a8a2665a5512523e9091922c51d1094c4424a084a5452468e92f21c528a29310af4243c83b96225cc352c344848c9142274514a916506b0b68e92e23a5182123b8b612ca50a52d2109252bda8a30aa8884a2a14129464a664847b14128a5449a85051d0548f684af621255515242438344548761a624d3f12326435aee4245288d13a1a6548ee0ee254b10358fa5e8a12bc2c45ad232ca61a7610e4242623e9522842c4a50b130c1dc848a12bcbb38d1f)))))
(br 100
(br 133
(k 9 18 0x1350558c75253b4750721a1761a230c58a928f830c8ea924d5810b12a2b882654929e334a28475514ec4352f2662929aad210725e26d4926ab0848848945042936344588498ab2451d52452a7a1c629250d2326a2929992756414638cb094f334a492714a26c50c938284ab33455c938a1a92182998cb26d070891c6618124a10a50c155c890ea86a420a194a1624f4c338c4f4ab93627617a4ed4329c1612953d14326c9399617155c9e92755447471a920fa15738c4d8cb294214cd53c1c626d570fa1c6528cb14b30c5854924e868618a30851514744c94a14666824ccd29c30d2747d2905d90211654c5149f14f1454bcaf8a2aa2b394b0cb4cc4bcc704b8548b138d450c12244d8c714f4cc6893d2c2ab86188b1362f5274a513038c302b391f286a2a764a49e8718ab0ab09138d511769f86913f0c15149b055ace12a1f44ec9129c53c7719699a3a17628a2ec9b09d1524f8c71822445184a47d18e13e478a32f5130499322061265383e8910c1122b3a7627683881842a524d95614e51860952224cd04ed2138c658670e31f438c911761562144893a18e5191f0a318e3b9868c84ed2911730c604488990ab1860c2528910cb24c5eac20cb46c3489b24e50826cc30a932c508a31c53d14507d2aa5145d1814f44749e945142388c09320e330c5daa28f828468a7a27a25e5dac218eac89eaaa17a2ec93aa227e4bd15155157545230b88d1126549611612ec5ea528985d85e96117629c2ad7554428691ab212a9093d46509)
(br 77
(k 9 14 0x434a727c50c99842a526784e915286222588639266195311523a4845244c5112c4484c30659862a430c851624452938c4641264cd5f51c939434749b93d109464475431432c49399e10a1261a549060aee658a4a226189e88524e444a4aa68d82867189091b06b27d3733427e272a39c62be4851b11b54c52471a868e846c5591509f46427d11335330630ab32c8da4e8389395b0c72ae49831c9321c27ce30af1265d84a48a89496225226e19c47b065d93eaf8474875ac294244608ee27c28c4f89897610e5944fa524282e294931294608a332c38c4989997654d11099a225898620e54c9f8a9a6e12650d5f0baa324999ab289d4c45943da722141ed292a457d1104e911284b10238774cc8389703da6e949271225799e8988d813e455371268ca8e47415f24d3950c4dd3f08aa6e22a26e7193e2a214e474ab09f2c426e55a2aa38182868489c65389d15e1225f8ab24c2ac58986988474e316d23a2da8a956139222558c146427250d0d0ab53c9313109f4442628a9115ec4c55154c24d5f019d152ac19c9d30d3340c272a185d98627a08927c67a8630ccb13108f1429e8cf0c3274444b144c46c2ae5d89d236a1a8e2364dd151430ab1094dcaaa2a818464548ab162286a3a721432ae284cb4f42c450c59d5b14351d8b081a862aca38a68ab15227c5ecb155d7513d474285154c41624f88909ca224c49e90f5ec40d1909f206a184f8a918643ccb4dce3061956304589422142852115eb98af8c315644c286989c6ab855855a3a24c304c311d4844c48a82da424f99613a24c5d89f06189f182ac9b11594849caae126474af46438c38c3a915126157454ab4c438d1911927503054d315c4cc9210b12629c8a6ada1965ecaf95b20e44c9094d5a5114cd17)
(br 140
(k 9 21 0x18d3d246254ab0f622c498a314e2468f85f84593e1c63da0649c4f51b083a464382ac40ce314646c38d1f2453b07b17a0c24f44e95222a27432d0306b09f97e9888f38c4c95609f40ca70908d25da1217628c28d4b11f48ca19330bf10e14f51c29d3319655a06161224244244215612241ac952ac214bb10323e4bca3043a76538439327184893111234a3a0358c121c4893e09110eb286108f4a44e9520d61ec2a48728623c4f9468984f90310910d474a712904c4912262269497a22c4493e2521844397e2744c48e94e7184249d08744c4984489d14354453889a524f8a92ec15105393e81a624bc910cf1760f627c3484ca46718979262f50909ca462fc5dc9988b9032444387f10327e24c5e917514e309d9312a28193725e49c1fd331c653929474ab1f413a2a49314e1522fd0313b23612f28cbf0912a4e307f0ea13a3d84f829c9f40c3492f1f493848a2e1261ed1b0a713344442a0e23613a9985449d48c0d68ea065f84f8488d2479566685584f82747d48d0707d09f2ed131461768f84289195650c5183ea2622d3711713144c28d1f2866584987b06b28c32c9995647d030bb10e2a45181ec9d13e47c8507b2644589210329c9188199e1125d83da3e8681372753344c17689a4e0f6918ab4a40d2899171564795e09d10a5d84489891110a2fc3f93a4a88f1262444b89912921a31c2663193a06b2750328c47c47d0d2521460fa4f891274af1150bb45c22e5fa6e1f445c1228197e358ab84ca6e2664f51712a06b25491099a2e449c622e1fc8f0bf0bf4dd1b2acc3)
(br 84
(k 9 19 0xfa165174d14749e8cd524030b029c8fa2264a8852842ecc1048d451650e35e42953d44c295174e45140e31f56522e9c99a47d7109e8e21a2a4ad22262729eab213d09517e1dca50f211e254518e25253923e114b113319a4e813538c49a263881c638a2629e578cd5c45881f438a3a0cb1163e83e93224d1313b17e47c3e81c63d8e2214cb038a8a4794a2762661f51315648caf34412614a5e8529962bc714e417466885305290898fa0411dc5f87d2940cb0f66785744c4b8898f6718a71763e89313a2942511309997644c9d09d40c5595e19622e7185790a43433c5d8a71464a89315629a2543c8850491f45393a1c84792309d29445c4e51354c13ac4a8a0388aec4891a7245ce30bf1c655a7a19e07d1c4a688503587f071624a1aca0fa1c8ba7189310329c9105f85189327640c71069254a515627413a1dc692bc534911025888f93308794a71838db148c13d23c0e23d97e5289395e1a2266718bd1f51318294a62206126948175451311fc51498a7228cbb0611375e453d290cb2362853d33c24c514508a2a864c428aa189107d4c56548c2450327a1392a66253d45c14a6593b132948a694527a1434f44fa2e4a50f09146ce308f12a12a71821cd113d189515310c4a7a5145791e2045d25227a10223ccf0fe21c5784394614633c948af1ec710950518ae528af24c4ca3e1815341ed3127509)
(br 147
(k 8 14 0x2364c4a785fa6e22248448d3941c53891852a362747d07d27c27ca544c41c8b8cf50c2953303b90727caf11311323c5390723e46c9d90e3e8770be0fa3d82f9070ee5282249f2bc50ca71565f9370ee50c5391f22c13e8990e2a848c7d10e2941f5331fc2a29b883a6658c545732a626e9d845a8627653883a363197626e27a2bc2249093127a8f9111371dc8f0bb0478912bc891512624a48894a08911c9d07717327a479628984788893a11e47ca51131164ecaf0ada364c4ab2fcc30a12b622a27aad8879454a49d057a2aa3843a3e09d09d23c754cc13e9488f91e46c408a11292ac4e9120af2522ac9f11723c3c8528af22c2bc9d33c2544484f9168987b0c60824589f0ee224a511e11611519c4487b27c1a48f2844c4319092224e976086a4647c7d10950c2acc310e3f84f8cf15621c3191b29ccb)
(br 63
(k 8 16 0x14e2ac5d45d4389c629ca54c426e818ab09190722e5588ba6247c47cbf38c53c55a66668cb0e319640c9993d23e13a32c9c97e618518cb13325e0ab1dc4794a2853129e21d23055a124bc29412291aee4bd310bf33414a5d91119661a6e71838c38d6b1966184387198656d2f0474872ec2b64585197661843996918718ad986212658bb24d1f1370ee0aa9862c5372665f88493129c45412287a62474e309d14d4dc71a3e8185591d0a79332ac488a538d0754417e0a111e5da468b8a70c332c32d0320eaf810e5d8cb57c176af91f29e5285f8e323e61a36013e8e97a7191f14e4586785f9268d8538ab96323e5288ba6223648d090be5d823ca50952ec2f94623e21e2528fa7a23e29855ca523e7188f885236294bf30c24627d090be23e618a732d43)
(br 154
(k 8 15 0x1468a8b125246c1463d86382b97e2524091b24d130bf1621dcc30570af454409960a128c1dc931960ae5799e14a0571624b88b2fc4f84b8b113e6184f8a52f430c9907d14a509c61221b42447141c7d4dc3883e9c6a88790af9154c48109113138c5594a0e31021c6508ab5446116d0ab544408a51d4335452724cc8d94a10e6087d10215657888986bc829cab22619a2853944ca48c338c1e5310459422489ca36089a7225c9093129448a8a2424096207532c21c388c338c35822c4989744c7d4a45513a15e15e898999511374a5552921554ec2acaf0b144d071450e3334454af0bf0bf27424cc10bf2c5135e41a4aaa7a276484578910b120e66894a26a184cd130a5111274bf27a1dc2748a9966188985e83e94a718528559622044e97e04594a9b94722e30c5799611527e544a290f40ca74c463)
(k 9 15 0x5ea627191b11b30c1c6878bb15e5388da76236998718718bf22a1c64549f0e322a67a624cc8da06276236112518bf30c5d8af2061c667a6e10a2c4bb1125e93e2fcbf1622eca493722ce30a505e93e9b99614732c5891e2de518af48c28c2c430d154dc9986599e24d130474bd38c4e51323615e276529768386183e89d27c8185f8bb24c4785282249f2ec4e91532c4344e88f2bd170bf17a28a2944f96228c2ca9988b2d247c9195e0b12fc15e659534f42f52904ec9f30c458a308b91e1f44a4a52f44f4a108bad2589c69889489889897a71ac21332524988b09332c32ccf1c60af116898669c620e51b06133252ab91b0a538cc3057a628a8578a52f5390bf0a312627c509c62bc2bd1542412633d1308128c204cb1860970f6252aba2641c0f644d372461a214a5fa525184295e67847d29224498498fa21c4094532c4dc4dc8930c5708b11f32c2624451f2526186589f98659c2c49f07b54c244cf11689891a0e4782b8910d606b27c8f09f24c13ec494222c5882949f19a4b8a188991f3349891d08790e4749b97a4244894654c8e889a524cc9787713124425d1f09348ca51166184884892654d311454a499865a3a4ec8186195328e4ec43a3e5283da4622c254b12fce354471))))))))
(br 97
(br 96
(k 9 16 0x10b15f24e5e88f2b4a589710d2cd1f15e23eab8cb098a2a2c485a0643c4fc2aca188091e8b863a261669484d88f2ec26d0f05593644c47a16ac86391b1562b22ac7f0ab1192b45649b42c2ad0b4648d93721a1569c9121122445984bc8b9965589b8c755d0109b21a5641364ec57a262b5372362acbb23e11a2b44d85695a47c4ca023f81fc8d96631d150c70d68588911f1365d815d1f2bc55ad62e84c93915e09491b23e4c8ea12e08e4c9620ca468468b11fcb30488d61292f44dccb23e3f8349765681fcb32ac464194858bd1fc3b8558898d64ed0109915c2cc3b8ea2ec9f4d44544ec4dd1503fa8649d3d1374cd3913721a4cc5daa20fe11e0febc9629890b23e0fe1122b48587f0ea13d4fc459622cc8f1432ae4dc9f15613d15e4782ac891fc658b326529056a3e26e1323a95925246c55a2a15a2ac1d4d742c27c448951565da329188088f88f24e4c44dd132c426e8d8479010ce9985591b1fc4cc2c47f44c4cc405131ac9b09515722e46c9b2462acbb11720211e272246bc88f4dcb109947c27c55976b9846d0125211e2acbb4651113504b90b2241ae59a7a2b8598ee2b48c84393609b1192cd1b0b42bc8d93643c6d0a222e26c671291362a842a3206d58c4a51328a5650b08f8da23e9084d9172329984fa1613e878f209b1e47f0670a21e41c54311327a464a28aa42d231172722722be94a260ee8f91a4784488f1761ae464b30b31dc4da1a0af92f23e8c88691a5989b31c93)
(br 88
(br 136
(k 8 13 0x1669a8bda9a544aa83494d11313238c879555ed6904c50f4549d887a664bd3713138d7b236a484d84d9174dc6b91309b1dc26ce31e41332fc4d91324ebda520ee38c898236a49794dc44d2926c11a3b92912a2fd1f0389320e294aa22924a454cd313338d310772f22629484597e93aca20211e8b8a89730a8a6e4d8bf12717e4784da528989ba9224e34c55a62055a624dd172a271a722622a25f84a4bf44c4c54909497e8f85255115147c4e5315cc45c2353738d23)
(k 9 18 0x22e25c9b91255427624c895e426e7190b52429449c22ca52ea534a493b08b5141c4932251f15713623657c2f5174dc93a7215a0e213a2ac44ce34d469056a1ea48568921c61e4a504d4ad0e226c15e2494a3484e89b045a6a7188f1e44703f8932b424c7109326e126718f20ee24aca0fe0fe6b9371c60ad12a3f84983f91e3c9275e523091aa222ea19270a510323c4f51754c4d88b9260a891e34d135bc26c6682491e2265d850c938bd23c8b51448cab091a8626ce34e53113226a2f222e9ca762bc64454d651125151f07f11a0fe276b489395e3485689b1e46451f0479391dc5791f224a5087a2a13716746d6b04c49b17eb5a1e25a9210e0764b91704caf60e2448ca2ce2864c43c8ca9c84c56515f4e44490b23c44c9787122e42c3c89923e46c9d10f045a7243d1724246c2250b38c934045143893b01c635c711164489b0228652648f166b592610f1ae21c932b410e286899269c8a589b099544a18a1a728993309746c2ae4493f42c9326e0872648e8a547c14a8995ed989d88da7a38c2be49a860389c649a1610b59c4d88b1661662bc4789b2951313b4dc93afa2162b64cca1ad62169793724e29235ca1a360e31814f41c4bf166b5a3e12642c46cd726e55c9382652747cad09324e9c89c8ad15e5289609895a50d7b1ae47c59821cad0bd2cc472729a821d1f26e03b15722c8944c1329e88fa7e6b84393738c49cb30931162625784994a11f1249d2fc55c55c9f9ae27693847a6e09f90e22d4547cad48d29))
(br 76
(br 128
(k 8 16 0xcb0cb1f41ec32c4b089a328896647c32ca308f1964984791349c8d90d22e3b88984483c9669d8d212e22eab87738c43c3b93621e2ae8bb0210f1364988ba7627693ae607912e8991b24e45c18c8b12726ccb1292a20e226c55c7f49c4e41dd134d5110bc90d1dd1f29432c8f8b31c61334d42ae99a2289849c49d35296222a8893a7289838a2e5295e1662a64391f09d1131a51707f1dc19491069a722765241fccb09d24d4506923223649b020d2b684bc8d92648afa05d1fc578791221c84cc23c9345c4cd0b11b4bc9b83ba4e47c4b1670b3abe18e97a2629244d371332864bd0b13b196938498cb11e878a994d2525251f5ac24c8b8498cb24e85821c578931ad131371dc22c3b8932cc22d1f4d450c658af16623c1fd1f294ad)
(k 9 16 0x23e0e214a3f9264a42ae8990d22a4e80fa9b89996647c8993a4a4650a522a4d88f91b22a23e4e447d3325e0fe1c5130a543d5105991b4dc8fa6a22e46c4dd1326ce308595622e1165788f1131dc4dc9b38c4988591512651821451aa24480fe658d61f4206ac93513523e4896611f1c64ccb348c38c4fc2469ba6647c938972cd11038a8a4cc489260d610e3e8d728c13340cb30e326659c439571268992713345c8f95e4e854448a2648c4a41c4b31c6498488a894524c88a3e1468582bc1c4439c621447aa225c8911b0fa1c46391111e2447f2f42166684983899a1261263fa8a0611fc8fa6aa085586384f4a08ba478fe0c246c930b323e1ac19c4387f24c9d24412942c8fad604393a48a4612209119c9d24d512b51910b1361655151912338c42c568528932741668f9c626d3d0e308f2160fe2252908927423a3892938ca510b59c5b4fc5b0e2a9a3e23e8990f24e13f47d295ac3ba3e1c41ec9d0ea15a9484ea1629215c32c9d2522ac7f03887f4dc4387738d2310b27a1364881449d4655904887f057254598ad38c6b85785112225c518ca0fe4783282cc514649d24d5110b26e38ca18544a19c62268581c50b055d0b0c47510b18428c8913a9e94a056a5227444c2953d42c7108b9c615a3f8d312926c2f50b18442c71a3206235c9124c38d5958456c2b250c8fa7a5248ca16454294082ac9964e88b91926e32232d1f2367182b47187713d1c4a517428611e35a1624e50c9792926e2de50d1f1fc23e568a50a542ce31030a523c22cad0cb2cc9d5ac0e31c43b87f15a34d1f13625e2168f92910b46c6989493623e2b48e92f2362cc714f423c5b53f1c68c926a081951f13938c275490a51292741fd150e347d3744509))
(br 72
(k 9 19 0x16638c22a5597e13738c2ad5123e8c8464e325c1e42cc6927c464464cf1374549b067a325185f86992708f0632cc5fa322880b259a322665f823d1f14c1fc3d91b38c464869363493a119156a886122a135454792f4274ac9512941c45651105d05d112ac91129417449d110e215e12a528579414cc8d91f21a266a2931294710bf1744c44da22b488885fa1ea48d2222222ac9491e40d24993509f444ac8bd8a28c81c44bc1c533514ac94d1a438c504694441a41a5110e41a5890a09265ac5d5111415844448faa21674cc9d9275651911f11f1a48da9214923e59888ad22928c8f23121a4ac8ac94a534893345440e443c276a293122a9984c4930b61751313b46c50d1f1a41a48f8f2b493511f2162fa23642c6917443c8f88f90e4988aa6aa48b5846d6b1a446c4e92614559c5991f4d5192b50110323e0e32cc5f91f48c0e29195e12307135cb30572fc931511275855908d11523e93a2227a0fe24cbf19e2cc44c8f9272363b847847a3e50d0b0ab8ae13b1c5170fe13b47c9b838a46a888d044a3e4ed0b2227194a11e27a448818fe25e4dc9d834a7a38d7d10b10b5244bc8da064ec718b78890b612d1f5ac524525511151a4554a28a1955525710ab4c52306911724647ce304d35c3b84ed1723e2aa43a3617e4e926568478cf08f19d2245d0448ba8585286786a0968a89358423e33c8f052a3e18e91a1611e9b847c8910f33d1b1262acad1152a233d112f509)
(k 8 15 0x15aa2a4623e94871a7228a33c55d2915547ca50ad11a24c24c4e8e213b55444c8f08f4f42e24a47150ca52b2b08558b891a1565e8498bd4a44a47107f09f1c43b8391432aa47d71294ac811e2163a87155c19cd329438cbb0718585574dca52325249f09188ca0647db10a5584a484f95e4e82ec8f15e5e8a2a881268595a11e514545371372acbd16b47c4dd2912905747c2528faaa52845c4395a71a420920ee32c8f8a31562bc5841249d29a4e55912c4a8288718d20692b4cd13615a389260ee4787f23e03b2ec6908b1267184791f1266695a25c4d8478ad28c11e349565645d02b9571dc2fc3ba8a1ae26e3ba421131dd391170e31dd730e30f69482b81e8a323c22d1b1562ae4f49493a65871828c7115c55c8f24c53445c93a724a42ad212bc0eeb48c4a1a4a51f29501)))))
(br 103
(br 88
(k 9 17 0x2729b8af0a29c653d570af14726e66a920af28ac0850caf0515435e493942ab8b497a28e29e9184e5474754941c0b31a4cd24e514a4a3e1360ab1361dcad0e223e43d492460fe1dc4d84d8e2528d238d0f23a47c8b8a4a461228992710f2264d85091f206528f21228194953447c710d20ee4d83b89b274578bd03da9a4a822c8f14607147cb317626ca52a426c45ca515e49c22e52a0644d394c444c4d94908e9122824c4a92bc2a45454526a4f431238a824c4a51492623c9a214752446ca109b92f21e2582369c94252a8a14aa7826ce30a145d31059a368f838ca54d446ca18d349c38caf05994a5ccb289a95e89a0214624638caf13624e48c1121a63894a4d455c57a468f8ab86690ea4b1223e1fc85866a4e11e8989b14a56826a4389744c2bc6914549c8e9312f444d394a424698826c26d694c426cd31a426a34d491366684da260911034c53513533438cd313322646c8b9363c848ccd0a31362cd1311e1a626d3114f46d3904dd231a6839130f22728da4e0e340423ca8a260d343c71a6216634d1f4a511)
(br 104
(k 8 16 0x1fc5289894911310a9480fe949369389484993625d0904c4a34a43b94a5681ecab2a44744c4515892a445c9ba12152938fa07f4243a8ad11a10a26c468932a41528182e90f4c440d0923209338c9ba3e23a8d88fa4626e8988fa4e4882c9412a43a88532c8181c53d47c2a4390924442a23f838a4e2a447c91424444a08a70fe24c8fa52529661264cc9b8858a311d2627194e2929191308f87510a4888d11b22647c1f529294b306b10928c4c4204a126c598ab11f1425295a6388585692911227c1f4a91424451309f15625221c8d9525351d081292142c494d2222b50911123626ea188da3a266938a190942c17426eaf9020b6498a6a22899365d8548a508911308b2a4598bb0f69b8ae112818428890771162ec951223280ca2949f10e1ed130872b5290b8a1207129529052aa24488e85ad752b2504c49228c88c89194b4241ad3f2665484a53726ce310710746448d2722e1528189b2acaf)
(br 84
(k 9 17 0x569712bc6915a3089b1c4514ad0a24e826cad205310710c2205351310bea5e5c48eb629e838d1f126598e211424424c8d8d224e4395a19a2bd3505795a5e8568912054105791328a1261ecb31c410e335452b42bc47d450a295a668c488fa8a9388d927215410859451c48d90f10215e2264d94111f334ad604295451a648d1f22617a47d2707d1668784f89319a2665795a98a525344a444c87a622ca4898929a5055911d15e3342bd19122a482543c8b88e29e8988578d230824c955044482265788997a46c714a5391420aba6e9c8bc92f5b44dd6709ca6e4bd5b09ca6ea791d09c9651c52916528a8c89b8a15241c4514912ca4744fc535375240bb5c5452041c52947c17a0d24988a08a4e85685d2453d11f2ca14a6589b1c64dc5983f93a0ad47d290ad29a28c1c4569229ea8212617a1f5651752041741cb1a0fe31a1fd530af15a718478a98feb285e9031132ec48ce351438c910ad1c6878c2093194578570690ae174af89123c49c7194a0af40c509272ad3d18907f2b426c59a1e4e84d89e8e210256838aca94a6284822e47c879965284dd1f44c32d27038ccb4c4ad03ea2624c272a282ba2647ca508994a9897607d1ec1134c49492f23e0d68d92642c2527192721cad04988738c69a8e2ac24c8d14a6681a68ba7247c4e4b48a544c93824ce324432d572bd01)
(br 128
(k 8 16 0x32c488349662bc2328f9492cc44869069294911492ac5799a0bb224294598bb1a4a4857a524284484484495e5291a1192cc4a4a51c423e448af2540ba3488711a1691a446a8e0e31962e869a8e2ac469120ba3893508712208f0d338c6912266855a62498ab84711e47c1a48d90b244a52b41132cc91098859a9218eac8a52449493911a1a65699a2ec7908913d54429535262236889450889215e4a293d1a44842b4658af45c978348af99a8d8599532229381a4ad18e44427c3d9531264d4bb15e89a7209aa0e71849caf26a15e9b9452a631d1311345c27e898468a549ca9854c3da268b97615349d0b564236668871311a4468af524a1)
(k 9 16 0x2cc0ca5991f26e136544859c65685291e12615a8f8b331c206598af2ac47c9b88d9371dc46cb311326e47c8d90314a26e48ca31232cc8f2f42bc5583894d4c44788c9272cc2acad18915e8f93a0610e2578a88d311f2ec2bd6129457c810cb4842749114e14a55832c1a51326e2264088d1ac484590690a32041a649a428f82ed2123c4895a19615e8982e93d2261248f14947c12447843902244ad030aa29c97a448838e30a31f427c7713a879c69891323e2266384651f21e9b85451323e28299a4e2928d88d9311332368f84da26a789391b26e9196611946c818e311b34c4d94e20646c40d3121249c839560a538c16626c650fa1ec9d0a52acaf444044c9b4c4490b324e488d213616693827d4d44c49c27c9b14d2265daf23c83daa21662b28982cd27294a784dd132bc41c8999a22611726d7b2be98a7219a057295794d448c8191b10e2364d8af5242626598122253c2ec49ccb166ac94529220e1d449cacaf224e9c832d23224a50204ad38c9190b1462165588d91f2cccd03495a2f487099a1a22e48cab09188753c8f93138caf4849ba8a524908a4a5e1fd2f27e8892312323537242a88a494d2425451f2624f447c2352f2724c49eb121962a22221a4e32bc4bc9c93127a51434966388204918519454dc1025da628991b57c38c22e4fd132a698856a1e11738d212364d88d9532462965d4a68a6aca5641664885d8b32223faa20af595391894f51349c2f42ac7194a27a8988fa4656448c8f9212050b424a1)))))
(br 94
(br 132
(k 9 16 0xa08888a31fc0d62950b2041fc611662521025688f1661511dca508f2bc9310b081146a881949318440d1129c2b44f8ab22a2acd702e8fa5f8569151dc454b324c47c44c55926a884c49306995a8f8c21262cc2acad11e9e851493166644b284649ba062768da2a35824c48cc7156569430ab14544c7d11f23d0b2445d8a192712322e46c9393123e50c9e9760ad47c9309e86944c8d949139040a064c5512922b29ea2a20650ca70930934bc8b83d93148d1f1fc2c2a28518ab09346c93a7a16b09924ca8b128f92113d12650d4942ca10a28a2a1628c1a4438fe204105295042049314e0f627a4e45697628e538934c41231a5391262045694207f47c49922548102242ada320c656d372ec4744ed1324649c87aa20cb176508ab12611d40d511229e824ca12a22ac44c8105d2451511301fd19204595454bc9d9271614740d628447b4214422c994f44bc2851b28648c488a891ea485584395a90a1627a14a0ad5844c9028982bc4384787f2951354490a520af0991fd5115111a508528af244908a889211e21c21c8112f24cad47c89)
(br 136
(k 8 15 0x27d2907f04f8fa438a338c9493324c20aa24ca2614244c539824c446c4e48c95129c0fa4ca520fa4c5150a4942544409292ecd704983b88992918c469c64c824c40c8711a718bb1561c84d4359c62ac98a2a126388612bc1c63f80fe7191f5441f447a524c82d861142388309592524081dd3925238c792941568a86389995646c930af13344c44d192621848a9c6488488264819aeb4835c9f1310d75b49da461aea78875241dc4c95e0d74c5291314e4b1)
(k 9 22 0x9338c5f82c84982b9c63891e0e244813e4dc7144c8e9270e3051ce343c9393e48c55a623e83888f8388e30e31f45f8890820e230a26b88478bf5048711f0712668995e04cd31214af07190e3888109995e10289a5215a21610a718934f49104a5651762ad311452449c8811f42264892723a4e4a287d1024488984982cd1d38c4792213e1fc518932263e8a738c2448f544a086924e11d4a4a888ea82244448a721c1ac23c7f12629cd70718fa29c93824ca71160a712c45a16244d711d14e38c5184792214e3e90e4082448f26e2261125453b1161169184386724ca09c629caf265192420d314925c5d9ae49c4e4a48892bc4d4aa8c0a7a47c23e1ac2a48f44c9ea8a52444c858c09a62ac604bb0368a491a568711321664ba8a6b8225232bc35c2645792611f2264c90e20435c5f8b31c51d4a40932a45189f1c43d8970348e24a48b05692e21e1e49c8ab24cd74c429256922588558092564a891238d8901fcd726238cb14e42c449885a8ea4a422a4a111912908ca162ed4511958428559023d29515510cb1452ec63a7289848c8997642c49a0e29c09332d131768f841cab216126464b3089166899220a723e10329d1920e43841c24d1f1964391210e3b88d96610e8981ac871a51d0a7018ca74a428a5383193e8c90308ca8a8984fa8285828a9ea5244c4c829c63a1627d190c74e429c47a0623242d2324c12e3f8484a123a4489492626428a4e51328607f12922449a8a8c9372620d24c51527c2162324e4550c64991b13140ca732c4ec44c9f07b13e918932cc23c948234870892520da9892626e4c4632b45984a50b29c4c434951242509766b823ca189f4dca993b0bb08f11724c7b1168982449991e8184796604fa264ccbb044a2623c9193324d2913312341cab2bcc1)))
(br 85
(br 131
(k 9 18 0x23caf0fe99866a4624c48d1d13326c0cb124a10b10d7159284495242845e4a133453caf0a135d3524e12669a7207f32c5d88a98e35c590cb2b224e588d32242f231c6b9424088588599a47443858a461765784fd1d24cc14842fc23c658939362765798223a4ec2ecaf2a5410cd089294224529422461969391d264514931231232a69391d4ec32c294995041764552714123a484ac9a65780fa6583ea764c88715e15e588910cd2842bc48912a489191d24e549a20cd51c32c162718acada34ccd0a55146ba420c693890aa615e11a9984f8530c693a7610a4ec529211962ce9994942c32c19666a661c69d871a6a34c2428592626c34caf13535d170d713b2724cccd13b2945b49d9260cd524659a619693a36808938439260a947448a760d6658808991a428a49cd11f449c9b04ec688d66589d976246504c123a578568a79271fcd110e6583a95e15e3e89d10a4045484cd0b3042a469091a924ec9133442c49844a0219a2649135d191231271272b2998938a79629195e0d349c9b0c72442ec8094f2943445880fe4f96b07f5953329e2b234c31a4e266519962325649ca4629e56411e34c4da92132a8935232998a7a727199a2466b8a48990529c69c9531394640fa284af14a9988b8e30a52a69991a2a2465230bea6654d274ed11)
(br 129
(k 8 16 0x4242fc848489092b22c4cd234234d110916d2a28a8a3a364d89c9593042c48d95222219aa49594d422a57860a760c11824d8912645f8b334442ca914a29a304b14744bc599370a92fc4bcd34242fc608a94e53d00ca548a115a2ccb114e668408549225f89e9510bf45469a1228e29c9a8a932c0f64d8719a656428448a920e3424931520e32a5330af1521d466962147424a73441624d93909b12654982988338b31312662a28894e2664e82651d2724bce311d28285a1a1820c12cc147266539828e8e324427a51d1d26e45c9b21229e6984f4691121c645424d3314e4888713326c4cc71a3a5f89b83493a26e7195e13604293a548c14c426d1d13126e48ca79172bc3448732c10b2b4d10ea1a45048514f07f14738d372161c68b8930b5a664ec9a94e4c8a384cc8513e2668e8ac93326a8594e08f2651530429c8b88727412642c5d132274a933519)
(br 133
(k 8 19 0x24c2fe9d9412765054710e4bc8b897a1235996244a789b1331a619a4dace14e3e88f09998e29e474c10a51a2117424871826584653310924e6888e9264da7a1962ec093081246a29964c889464908b11426b828a23d19117424cb2422c4e30d31422c61c624c5193306724ea794a28a439965240a3344ad8a1294a785294e9d82ce9d94e14a1ac5499626c0a7a8e5492132c7d159284cd0cb19a12650863932112589ae8084985399a53c29c29e5384d94f112ab92623cc10688a8a329992f2424a458c94a3a0a92a2465332524d84c92949ccb14d14f484a111935c464548a15250d)
(k 9 18 0x9886247d0bb1fc4297b21a5488d26a0d12a4464cb1760852a4bf14f2344f45787d1092224791934d4708b15a2c419a4f96619c53c27ca12ee3f8548a127607d5448ca122bccb1112ec19c252549091fc458b12fd37084aae2c45092f29e43852432c9b44493899a4222a49d0927229251d350a48cb3449394109b30450860a721a649d094f451c24e4d865a122953d12226e999521364249392127251c49c848d30a12c4246939829e82252926654a9e112264a394927227293860952868334528214a52a4294a38cb26c5242cd3b26688ada0c62522ccb0852a7288848a76514444a114732d270b6a76152669261760d72c4cd06332c09149d112ccd340424432d7722251c2043485f9522446093359426651d3b1230cd10aa3a9226e51d111ec4244dc6399a21cbb9270cb51c8685bcb335c4ed3350429c1ec53853926668870b34241ac274a7176224264ad35d2f4651b05f8af2ec4c42248d91a2a44d9190cb21a4d48c93d52c930bf13b2ed5304049e911262465672e656cbf0af4dc4c44e88889d2641a449d390429364ca02098a02cc84ead24e4409592a449c8913d4d42144c8478854051909b09b23a2b246ada4d423d1924ccb4cc2c46b8514a92b24e49aa6e0c14e53d1594341764ccbf26e8c89985953324c4dd1532d23099a322ec5881acaf0cb35c66a0215234458a621314046b865a322c49b024d0132c4ccd1112869a61674ec2760914ed312a49a97e24c888b114213723a5d9a222a4e4909330a9232424a388aa6e4849c936232136988a509d4cc4049e9094ed45097474cb1391a61649b827e5688d132505095b42c41fd092a42a43e93b126284a90c22442c8b14c4ac9374044dd35091043a7624ca9141265190998a1246a28a2a625649c93f434cd38d17))))
(br 82
(br 99
(k 8 15 0x3093d58424e5989b44444448c84a5242ca08e212122647c26c9aa624993d0e34244381a50709b1d47193e0934f489921109226bca16508bc90908894e504991234848109311f11113b4c49d2cc7193d03195a859220791354bc9310e1262ec4d93e2b2858b492209e94238ca0a162c81764f8932848585e54d27a42c9c8ad1e4b48d24a443c9792932c8f88b146858949c61c62cd1b09b10b35ca79261268983f90e45c9940428a80893b125642cd41090a162c84909e93242c80ad213312338d352261fc8d88793614e9389a89947c24e5393b23e44d0b4a429c8f8932be27e56c9392f2b248c9094d25244d0b424d1)
(br 95
(k 9 16 0x4792932c5984e9460ee5d87f0bb05897618c7f04b1964b850c4054124e202469964786584ea064da2e2a68f95b34c6593921249c4049ea66212444445290a2a12408e314532c10238c868ee2d62ed5317b4255744c444698889c623e2a4b346c2242bc1fcb32c42524487528c658589112125d815d570914442ec429111dca39c6918408a70811125d8698cb133176176a9a26948999232268d82a4b104910a5d9660572a64cd1323a46cb388da8e1754251f1674bce34ec1525d89d8869968084251f27a434d3139152588698cb26c2224e4b106593b2a5010d3424e345c7b04e83d91711154cbb0948812ed3b0c6898548b10bb41c9e85d8c69180b65da2611e5791b10a41c344cb34c4048782bc9d952898910af1554ecb122224645c9e91d4244a44ed0947ce308f9c68188990326c8709c9464a49088095e1364288689a91b1010e28884ea623487189191b50c4c5510a38970fe45c4387738d1f13a848892444e4244e30694a41c48907f09c93650c6923c0e23493a5888688921211f42486899899a7628a9189da36948ae28a40c8d843a524248f34493)
(k 9 18 0xf69d82c47b4bc53c9ea46244624471624dd010c4a36509412b211b2853913d1361dc408a14c416647cb14a446c408838e30ee58a225d84ca122762120be9489b2eca9022d1f14224c989764248095a1622a44f45d96641c35d170949ae9190308738caf04849491223ca310326c09b1eca311127c49040d7b4dc4a44c8e34bc5884ed2927c0ee0ee459c64a44a51f48c9396626e0ee9187f02cd3b1c428c598512623b81eca347c30962214a913316634c8189789993e21ce32bc2c45785993e5383f8538912cc5783b81c6a091b1c438c8d9134a446889262588852a4930549c620447d2911e8588488f859a769495a6888084294225e13746d3b2261c6818f607b38c1fd092529191f0790712845492309135c931411413442043ca62484448478791462cc8da0211210e6883ca029495a0e248c6884cc9b1a2224a8b521521e5012424441841243891d2243489894d23a3c8a783b93e88af228210e09f4c47938c38d11111204404692422024c5451172224848f14529a5448e912b483c91724614e8d94503c9c69b8449521fc38ca30a9a2648c5091123d3911315a0e314e9c8ad1669d91f0a7445292c448c4ecd31130d347c9181d8d74ec930479a641c7b07b1114cd030930772a4b30770891c40f6389a20772249928c24c5990308928c8b2bccd04440ae9da0229c991ec4f83b9260ea24cd10538459268d9370871011e44246311621427c6938c38c9486113129c812b44ec3b93324625e499521a21523b88991e212113404a92224e88b89d2240f64e90d10e8f81ec571332753713b0d708724e4cd2f12f1524fa261124cd234a440ca704fa2647c9188992315284854a667195e0b61441248111d47c5144d94223ab484394602347b1369b9424348d9294842344984f9368882255f08916d0104d88993a25e7193340428d3710146c40824c9b07b38c9c8894a4a92eccb)))
(br 102
(k 9 18 0x2245793904591744420e9188b14626caf20611345c578a71669d92f18c4dc6988992924e5787194e0a75ccd713522246c948e313929cb31311c62069b91b0a31ae224444b315e89a5e0a111e89835d492724a48996638d230af24624688a0e2364dc26caf09ca26478e31161a638c9745c7b11d22e46c51887857a0e4bc4451734c28d230a9121116514e32368f851a06438136a3a4243c524d324e45c59898869a76285131310a1ad25e54740c4c49b88995a29c598599420a94c4a4a069a84c4d31392528984e5134bc44c44c9b1a61a671a660af936898b349c44d0709c8e324e4d5131a68b82a6b4a2e81a221ae23c5249da864c434c4ece32b422ca109ba9259a464f8448b49411c6a38812464d4504d118911f1c6b4a421c65144c89d1215a55108f91229c55ce313694a1613945c0d31c51723a0a740c6984f84d8b4a1e8887138c790e348c1e4136889c61c68794552422e3ca721521363ca5298817c9706d29d0b11728e8d81c43c88919411254d790a9912b49292042bc40ca323c40c9190b1322169493a26243c69a62388892a21691c5212920d421cad1324a434d1138c2cc1c42f89d8ee6985994307734c85a9e8da3e0792529893909d09ca627191f1394a4d325e15345c53a662664bcb309b0a91124a49c9a627659a3628a224225210c14a50b4042a44481e44c88957c7708589b1524e47727c94845529101252a291d26a13e989112364b84c49f04fa6238d011394444e4a29368b8989392220f69482252942cd744c93)
(k 9 20 0x11f4849495e44c988515351454c420ea494d4845cd3b13148ca994311a1e46526e11a8da7211d4e44dc8d9391244791211e2269ca521232264386303286d51448d2124c42c49a822529c81a6349269895a6b84988f12a1ae3b8e344421c4988ba0e49c4f9132164d848c770fe1ae44c48c8191f25e09d4c49108d922888f60914449f34c4a49308791327c9b2cc10213e949ae13e224112409ae81826a4c92213e9184f42544f8ca4a4d71ec44c932cc44c8706d11e13922d032bc1ae23c9f23e1265390342c49c47d2911f42c8391b113126a282d87711f1ad3b0468954e4948948368d2499ae10e4a51d0ad12a98894891a265782bd230a945c2a49f4dcbb055c93252898af0b3098aa62a69491744d11133088a2e9ba060a722e4991146c08ba6281ad25e49c9291262ed4710342c9b30447c2248106b12647c888a74a44d427c5d8d655450851a3e484e30bb1114a52711e1034c4126444e326e5151724e13d24c3da360e34750b0e324e4dc8d92915325288a264d8254bb13222c4d844a2608944c4d9234a449c8f08f40c50c246a7a0e2468e91f26244c4984bc8740ce32bcd105d95e38c25223d232762466b8c62442369c9490fe2044b83f9124a444c8f0b324422e478d32bc718f6222139444631112049b025cd71161c6579120bb4c40e2478e32bc17623d2121e40c9c83f93a6b8d22923044491124423e8e89d9232262264481fcd343cd71369492620e24e48d1b0af09eae656d3b13952441d1106ba0e4a52334c44449a3e13547c8e9172367184993d40c4445544d493a3e948a90d728a9c82ed2323d1321cbf)))))))))
(br 129
(br 100
(br 102
(k 9 22 0x1ac5521618c18c7707d11c0c63ea8624a0fa3d9120e65093e1c410e2d88586352c53c8b0b11161d43c88913a3d93f1312c416d431e42c8770d21b43f8588ea2243f0ba28e4bc9909d43c2329d84d93e22c2ba6e53822c2165089b0a1204544711252245509b274b12125189a8b10e22844d90d29414542c4f94722e4d88711604ea621ec9f02da624d858a324844dc4fa122621ac4c50933c2ea9b9163e88789b1324982948b28c0fa92892a360fa9f87905d5d446c6d0792744c94e5489885a53111c236a499e10e5182749f14621c8d98e10e286abac210e27d5103587326c54a6e1314948a91d10b24a5888e9255448d94e14e33c9d89322e24a4385093127c4c53742409346c3f89b29c518539162a21163189b27c0ea989372a284a4256850854d370d65dc2f94715c1f44dc9f45c1fcad0371171fc9b04293e22e3f8909172763e82b84f8faab85251727659ca79572b41f4678978bea388b9362384c84c8fe2440fe3193a27e42c8b1365389093513549459c92a76439560438e24653b0fe15c548498c60fe21c54a5e12f21c9d93706d1165395612629422cab04eaf65488945c28a9788ba765449f89d93f29c29d4303e92622d4f42cbf)
(br 132
(k 8 14 0xfaa38aba4a4c40951ed192a69b831431459136b888d91f23a4a8d1294314a11192764fc44d3109db1a4fd252328d93f22647c1574c5754956513127451431d1708127d371454844ba4a28449559276554489190abaca22e51d750cf122928baada24a53c7b4c409326d55484c52a447428e45c9d8e213e53a861fc4849895226227ca991d2424949b13f1152868b91d1314848f89d9314950b09892113a4f9514dcad06a96523a4988b8c627e53c53ca1a3e12a908a1a4a858a191723e439372fc2628b8a8a2a2629093923a13f54c9d83453b42d250928e242c29a9895227ea28bba6e21d1f07d17f4e4928c5a7e0fa8b851d794dc4fd1f18b13a2a531464ab)
(k 9 21 0x444315252a22a446c9289f1569c8929750670c531a1569790b4948c8b4a2e5483a88b0b131521139154484850ba95a31449885156a88a9887a5e4e827c850850f22868589f25e56a2a17e26c559ab28622e51d1931a13b1b4a484f8b11366294361c4940aa3e82a98a2148106223e494bd0bd0bd31519055857174429a2a88655252ca31458a7e1a22f426c524ab13e338508a71361194e4ab4fc2ee55ac61e5150555515248693a1651f436845ad204f98a3688519ca924431a31a9c85888b0fe18a2c5250f642d752a42a84345e98a116549221224948faa22a24289d2953119516227e549170a95a44cd530a893e071544b19560ce548a71162c45349d24447c4fc275170915444ccb1a1e9890d15156450d3909726e8d94a26a4393b51429c50cbd1622b45442c4538aa0ad029c8b4e4b16949b1a52942625e89894348448458936295751e42c54503e898936908a50ab46485058a721431f5211b44ec50c5389717e15624a5e90ea881f54348429c9b0a7294204b13642b42764f89b17e07f26ca708728d4323e8a8a18585452668c899ab24c413e5884a92f21c4989292e33c42c4997e12e4d86894a0fa254a711f2321674cc21d1f25ec588f9aa55aa20930bd27c388bf146a18989431fc12aa193126c2ad0d11714315129c9fa8e8c80f65e93e126588a33153909b14615646ca723e8a9228e89a89f18e2629b89128a4545494b29e4fc9f12661cb389a91918a13e5492e17527cc714f2fd3b09b9162b8498575ac4d42a49a9574ec870a30a31263b82a4a31364384998e0e24d4548a32fc0ee658638a926c9f4bc54c27d45136232549111454c421c21cbf0c1a6e4fa728b89a94513f2ea1ec28c87a7254848a2226261cb384b98aa891933d13)))
(br 88
(k 9 17 0x2743c88e925222274b6848ac61254747915744d191191255253114727633c4ec870cf2bc8989d9354442265e84f8cb2bc444cf1a6988a51130be8ee1ec8b8da27ca498a988a385454747445d1311d33c0fa26e22d7d2f5310932fd1911106d5244a93631a25498887a92699229c81b44e4bd244898244264bd24c2728ea8e8c93514a3454503e89127226d1905a547464af14a14aa2825852831aea18a4d8af27c5d5470af0baa8e4d8ce28e0e23e832c9f29545036902514910c517a11924c4b0932bc3e8678488ce27c499170c526c1264d88b43d4709f11e1a64583b92252a729895214f14f14f5b49f2bc878ad0c51962bc0cb26cba8f22a49f0409965684f8569363484d8ad1cc0a95d5470a393e9c90f1f5310a193b2da5245690f53c870d35144e45e44e56751c136b486904d8af51c51c629269ca620d5694a2854cb3a863546d5251d48412617e48853871196a384f8929162448109ca8e156688a716b32c5f84bc7124a5248c9020fa4990e28e32c5589f1264d85183b99652a3a08b2fc2fc9313623a65a266c8a38499474642d2a4a221631e458ca94c4071232a089908ca425e54d22223298a8e3a80fa98848a32a687113148492ae2152528ada6a9294d1b222e85892a2607d1b2928a4a2ebf8a889315717f5a53546445c24c4d51706d4451925e292464889b21491dc4d4a4a2e0ee1268b9522228ca62b186997f15e54521098a322329981f5112ea9b84d49950c8589894d2228b92f1434854727c24c538a590e23c28d511163443c811e3ca2e4dc538934c429c992b41dc4c42b54924c5288ca8e093286a4902262286a485ec795445248911710e24d1934408726d431251c4598528811263b8a494e6c86c8a8a925a5214741470a9286b490b26a24d311b22d2888f251490809f1e4ad29a9892526a13624c438a29129081e5472a6889a62625149d43ccd)
(br 94
(k 8 16 0x151125364115464d10a3aa222e8c8ad5a44f836a722841a64ccaa9154e431a8c98a8888d9252622224c551152529220992328a88a847c8726e09953d11272a8834d114c45044fa324884c5392a428e4ec9f484af034485544a08a92724c434c214d90d1264224a92724649151413d4654511928e16719c43ab2a88ac94709113b27ea893d2b2122a2a320d154424515272a09324c451d2109f11a264498892ac8b0e2a384f92631c1ac3397e1262c68b9661664c92211f21ca30a391b116a194e14e27c7309c92521c494811220a35449907b2cc54c52ca191951c9f08714e2964f9263e8544c5097a863f8a8a16529b28e84f9170244b38ad21d5128a464d126213e9c8a105912523218e2a24f8629462bc634d311746539047aa24649924511087049a8a8b95209328c9791704998e548bf36513)
(br 106
(k 7 13 0xa191f424628af1264ecaf0c527c314a326e2ac912420cf0ad4844895e09b91f24a48a122048c98a54820421c21d672ee55d3b26e13720455a2e849212fc4eca1034c9109c9266295e2cd1109903c92257833c4395e568599092a4d1)
(br 103
(k 8 17 0x8b0ad2a42b46995a51ca921e668a18750c51426690f5642a545484528a392227e8991d1194e42bc9084e8fa2ea4848799a22e89822caf0d24e43a942295310a10464911569992f3344643c8a7a2a01898a48a7227252a6214227d1344415a9f852a7a4949882b4a124247479111242464a092527c0e2284c54e44fc92885a62408b889f83391f59c8b966166538598d32b445cab08c84598a9f8ac8a515a8f88fa8e5789f859a624092215a062a2e4f84989f2b489a621312b53d0a08892b4a2a4227e928b194b1411b44fd2526224a47d8d1315149111b2ae56c2ae24d17464a792515944c3153f4e4a942408c926489661665089714728c244a70474b3424a510f15a44c4395215a43c2a49123a2124684f50942cc70a508a9224851d1474245695613f424908568a892238846ca951c1d45483588b2448aa8612224c51c908ea2a5192bcd1)
(k 9 17 0x8a92f6254f5ad5126e45c4754511d4ecd122248820410a54a62488ad10e5f811d4ed4f3442451f0489a28b856a6e13f1322b5170914ec23c8713f4744eca7854a7e4dd392fca3a1226245c9b09903f9422742723395298887056a3e52c9c96b424cb121051d1932ca909d97e848d3147344af0d91024241026c92113722e27446a224249f1a214714e4c840a12344438854744ec9b842c8b13a6c88b94712522d192621a622cd124427c4c8908b23648494213f3641024e93e5488b8a894913f4251f24a09b45d311492444248b9424d442434a425699a09c9229d85440f69c98a4889944c2ea638f21224e81514dd592449a8ac932668a888e94506996648932122449a21a2224244cd1510aa88f15668937286434cd2642449d272a08a8834c5f93d0f21653913a889454c431c6988f9255445444e8e29e91f24a504a89220c5244286a0a724dc92b3228e4f42828ba6e44c504a2a3e1220f44f463a8a0ab2fc6388747d1d2544e445ca389546c92a221a698863818a4aa2e9b91f262508334310c545c09f164445173146392218aa3ae227628227d370a38ae9889da3a18e9290223a22e55810e51945474474812b442cc70a32bc31d471511a642c5792268a121312cc5784c49298a0574c48d91f05745c4c8c516427d4711f02ba2e2168f97e31427a8ba721128d81ea4a48a1243ca909c93531c31c46d392a48589293e13b2cc879132861369b99a21627ccb023a3d92e9d94714b0f6978474cb07b2cc49a2e24a8588e84091d26a9293921226e9d93e628659390b3474ab364a5))))))
(br 135
(k 9 18 0x434689172722c69a996284545570d11524d52909d10b3244293e1633247b033c6922d2108519e499390428428ae22e99ad24e4a52a404e88b524274c726c909925688591706933c3d893151294a11391390fa1263894d2a452434c6d4844e4a526a588698598a92fc22aa48ad0b26785498e434914c4484648d50a1a8a4d43c8d92a252ab228a262485472a6a7850d2f045c9f4c49792909f25e4e8a98cf09313621d1756d8718742c45c369491171923d84c4a542c24c24cb32c4524870a496618e9490d15267ac60525454bc33d295b42cd43145324514b11290b14850b46c2b41dc27254926444b1266093222589292664f9a6668669350bb1264d443824d6d26a6384d59927c434a989f26c345514bc4d44c4ad21a0948f24bc4351b2a49a98e1965899e8985990d15313925e46c9b894aa66389986691558d1708ba664a497a1a4d846d6d16d22d211210ac916b58588b354c868a2845a4213e13a52996242ab84988a88b324aca922c65645d9b28ba861b212f524b3116242a984ba1aa884844f93145c4848b04ea8a3649098e8589084849cb32166ac8f21594549d04e94232d4505252f2624e859a2a365510bd9b20f68a94521a32d634d4c3)
(br 131
(k 9 16 0x52428aa1986889622865289358c9d8ab45ca98ac94514b44d350a926a2ac69a5213b0a29529a93e0cd464ab0335672868ca92145274c311931ca987713e2f66393632c4784f93b19628a4d4c325c4dc1ed632ec2946693b2ac3344d8b395669a2e9991d0668d14ec3450b14333c524c713730c25c1864ba765cc30c594bb4dc4ccd345d1b0c313b1335249b9a213331c55aa615633c15e3e8ad09f11a509869a82845589ba862349a98623a5684dcbb1564d53b0ab3351745414a14a5acaf04b14a58855ab26682348e95626a588a52ec4984d93512942cc71511b245454c9b15618e8e8a48ab0ee292638a9334c94fc1424582849f2ec588971512ac30c4f858a8e29650ccf1265782b222cc3284568a916224c6494709353c9b0ab0ad1522e89f0508ba618a69622d611658833cad15628e524b151429c344ab5644b13f1622a450842c9f53c42d1b324cd0515432b49f8948a499a2523c96210b4fc4fc9b32426c578c90c93653747521)
(br 133
(k 8 14 0xc912f23226c594a4a622ae2144a49d9525282c53119e488245652928ea8a09b2a455d1314a25e9d854a3227694848a3ab484bca523a6c85f8a71560da31c2b5452d294894a321451b53b0a6a768e824c50aca4ed31334a594316e53ca39360cf1dd3f2a4c92926489331c5b936988870c722e6188e9b22862a2112baa8a52d5703e9a623aa893f1529d83426ac50a52458aba5e0cf25c25c9f04b9922c4a72962fc55a7e0c915a2c53f4ec1522c53b34ccd48418e4344eca92946c9210a58a598e22e5fa5e22e9d98614aa78192a4a4213b4849313b32c4848509099229432cb116527648a8a16e6ca3a2524ec3b89798e252688a28bf4341629d8a5897285213351b)
(br 137
(k 9 17 0x2fcb389b8ab8f632e2d2ab8bf2ce9796e0c7364ab98629e55d3b0d323209b5a45a4c913b2dca92b21962b6ba85b9a658d4503d96e2fc5d88f3651710d0cf276a78638cf2a4639190b198e59d355cc16e86b0e2ae5f89a8c754d2f16b4dc33c264791b29b96ebd9372a655c549360da1265485496ec4858cb11522dc36537464266565732c64ed350d90aa1524597e2762c4444b734d174e44cc26a99a5e54d511372aea5821d2f26630c9b8b3859c239514bc4ed372dc514cf344152978b98bf2725b94b12e0a6b1234c4b95b2dca88c359c17e97a6686a3607d23233d670cf17625c53cb709d992365370a131d350bb09bace4ec9796e0951f5352a62b4d14543345f8c70af025c7d34454a762944ec730548d12e61cd3b2ec5cc9b18e5b82a4c754c0970668d664ace266ab8b39a69d864a9654c2a48b0b726c4d41a65b9574ec59d2f2ec9f0a90cd1732766493727c2c4d313b12622cbf15311e1a64f9761b212e3583b9762722749b2dd17028498aca4d8638b708693654d7b316b9860cb719263d1b11b2bc24d4b33d3f)
(br 141
(k 9 13 0x484952dc48451d713442dd2f0a921c26e458b5a7e27e4899e0f6151344869262668b84bd6d33c45d431fc5488ba721cc4b89d08907b3448521a5ba8a1a20da0d12a4b712a5b8a916d2c5212bc2d2688b3524364b6a2e1521529090e14a17e8b9229d8b28489a622e3245b842a76a182cc9121aa887909316e3542243c8a794351c5b9620bb50c428ad09b2dcc94843445b8a48d132433cb30b731d1507f0872e61329b8bf2dc2949b07f2442fc8d151324d94744a49c815252926126a889f8b12352f12121c24c11e9f84b8a7344b10a52cc51c4990e9d82aa69962126294a909c962a1a2e2924642254722e116a195132427e348775140d6a29422bca913f13728aa49661395150d04995e2da544b095b0b1192a7a929085084fd210934a4a92721528c93731ccf33415e9b91d1160ba2d62da97a920f25b9661674bc4dd2131c2fca58b7434242a196f16d2fc2fd632b625c2fd3316d14950c4aa762862c6a483b8b31166c9110b34ed3745cc3)
(br 153
(k 8 18 0x8c8489591922c47d2421a20359325b8fa6c834c54922122588c916e9885b85ba762747307709da8a9f832d451543c85b83dac61764ed3f0f26c81ed451354ec9d29432c2dc5286996209d1a62c4ab0cb294a912116d292548a4a2a274ab99298869a3a1313248eab24d84c844599111565150ce93a13a4d51129a6c8aca424e4524ab8509434dc56c4ba224ec6c84549b5cc1223b8d92fc4ec9c915119364ab58c324889210ee222274ab1592a6bd8a492156c56d5705bab64d4a19b20972b64d93709b5ec56d350712aca194213a65aea6185484788d0b59525644689b4fd1127625c6589b0fa23442865952698a113f3242a49d2ac234196a4859a72888c92c42448889d1424fc26c559921525681cd110b688f122889361a69d84da8e5893e2aa2aa2356d286286564649115d42742ad63464c310d0f21b25a4acada2769f84d8cb50c50c9d294cd)
(k 9 14 0x2ae648c71a64994705f9562c464ad62dc2142ac932944c53b1570c9292988a4a3a1a69d826cb5864a8655d31276548b29692322d6a495916b31e6051d11d4ec9151426ea19351371f4294910a14ecd90a484d95297897a3250c434a484b8f21562b64d8ad8ee0eeb593b2a424cd30b5a92595434c45048c9434dccd05513522cc396b1a655cac8698b1142524c30d324c5b8a5049a925883c996a183348b09334c33c598cb176a18b7143294a94c45d53124d43244284588aa0f25292233c5b849962294a909b286619222fc548ab1b421a2a49109152452a8a0c34dc5f8ab3642c44646248b2ac5289b8bf1561568caf61161424da8615a126589a666ac61195242c5672aa50c50c334a94c41268c9112b2618b7049af65286ca6a9da721622b432c5ad490cf0932c45b85b543324459922ea3c88508b2b55b0a4ab650a620f2ac93605da864e47915a2c46c83c992a18aca6a458a1a5e1b22b222cada869b82ecada8614352449936a99862da2a46993f4ec1922c4a90a11524d858a724dc13e64858aa616211656ab609b56cab4fc2c45b4ab17e9d89d84e465a8627ea48a39672d69d9626999a9084f8325490da0f2489360bb50c286488a14c430e5ec9b16e4d49b84ea8aad84bcb31372ec558368a1a922549b58cc30192a18c61762753509a932484b730c9f8d34ec2cc2865987926c648bf09d2b46999a13f5249e93b09b936bd84ed552dc6985b89f1861493245b95a2cd4347515))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, true), (131, false), (132, true), (133, false), (129, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, true), (129, false), (133, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, true), (116, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.result
