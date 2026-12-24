import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 3, false)
on 3 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000040010c000000000000000000000000001, 0x10f2090000000000000000000000000000) :=
(br 114
(br 97
(br 88
(k 9 16 0x8e86444c96e8f82a24493b47c9315140c2764889912a17644897136898276488b71dc2544990e1c42928584a9761ec7f1122652303bc5b92a4ec518ee1fc388bf15715147c5e845a064ec890fe3045792a15e16e6087f1dc518444918fe468bd92e08d0febd9232440ee4aa722a2448ca9b85293b08b47c9f8bf11d28a2fc1b4ad1321124b8ca1131fc4b96624e4d8448ad0ad23e518a493624a520fe4a41fc4d89b91ab292707742c2162590322e15e5291311c0a524e898935148b9150c914a24d2922426e898afa2e22693a720fe56c93917081a8a4a424d4942c3388b8910ee19cc109152c0ee3f8524ef2069b91721622e9391611651844c7f2165da464784a89489e8fe23e12e4984997a27a8193751424d5522419c5146d15f2d249c8b13514a2864984997a3fa722924449d92213634c24d430d32b44748d594137554ad8fe26e56c5f943126a289ba6629222c9d92291a360ad5247783f8a492222cbf03d85e91d1fc8d12a26a48cad4dc40c9b0779514dc890650a28fe244458d22245ea7a1220fe568654c4ab)
(br 96
(k 8 18 0x1352b4558b713b0b755d010851568a89da6e2767790309a95a8f81a48f11d048cbd42d452024f89112a2062143bc8b2ac2ac971362523bc4a4478ab45443494a3e5791210b32d452ad0b2364f49997a22e2669b91e24446c5e92e1dc454b312a22e4d91f02f46728645c98a461011dc5588da3e2e8ab91f4d4ad16e3f85784691e2543b89b12f2cc144ad08f0972cd1b18e11f254b724c194868448868ee2527793e24c8d88989f2464782e89191e24cad15710b24c9b0ef2acbb)
(br 100
(k 7 12 0x572ca266514cb2768991b0518a28ae4484487792255a160a314554421ab895e448b747c1222bc244ab2251508f0ee23e5f847d0325250ca316e11245c8d95609191ea88a895615647c9142c7f09713945c85a523bc4f51f0ee45c5703f89b1de99851a261468591e1228d84a98e12a26cb724c11322a9882baa24a86115123c4447d1511564348d971224bb)
(k 9 16 0xd2236276b582d0935141a53516e3082d6348fe21441011ea2932308b68f2b080ba0d61fc995146110a1055110e22455c9b26a0da498d21442242248f1842fa3689311b2245b92a2da0931fc5b88b1848d0938a2a3e45c8d9160ee47c7f11f2241949326429234894a7647c5b8f28088991f26a22e5b84f88f1162ed2306d10a49a620fe2a24044051f1741743f88f91e26a55a160ba1363487733c11623c558fe0fe2ad5148c22c558a8a464481ac8fa0222a47c858fe18e9189b94323e678558692244b01fd5104b22c6524c9104da7a44ca1822c7721a2fc8d93d47c47c8591b40417e8fa5217e26c8da222ae038aae2aa5153b4a486aa221632c2269395e1569d91b4042469e91d2664882a24788b0914054523a4f422d2947c8907708917e1dc57050d1746d3307f22e22e8f86705110a2728b8d34cc4ccaf10b28c8f11722246c8e90b23e48c1dc5fa5e4a50d24c10128a26ea899628a5451f2240e2478809129e88d9660692143c95a26642c8f94b11646c11e4ba8a3b84b83886945c1fc88a4e1e44444ba364d82b81dd1f23c5992267810146c791dc1a43b95a2224d88083389246c559125d94a1376049493908cace13323c27c518f25d823e28a94ace188fe988578c211e4a42886124ca881fc23d0b544948858c24c8b0844c5144dc7f23c1f46554451156448498948a51e430a2219e13233c24ca54f451467aa21840a31f51917e9488185f83fa7a5288d08f2644589b95e8f8a88528899375c4af094ae24f9122e25448c8a0a7a28d0b1c4bd))))
(br 82
(br 93
(k 8 17 0x43889ad226c226b48a191342c9190716c2868f88ea1aaf9291261ec4a4a8a5e0f6a991f2761628ea2616112f2251315a26c9e93509b15a4f52909d47d0b1431312522bea88ad44c5f91f48c27a8593b22621a9193541d45034d29152979372622768e8ab2469c89d91307b16e48c48c4993a20e89889a16a284da3a22628a475234dc4dc85aa6282404a88a122642c5051d43429c7789b16744c9b9234a455a6627a41c44c8f8b12a22a21e501157444a093a1fc266d89610a92c24c54504494226a88947216cc87920426e50c4d9392a25151307f47c44ca992317eab84449b14e2b45fa669484489ca0223e9482fc3bac2408aaa220a2112214a15450d49c57c48c48d2716757c898fe4ec2c440a3a08932c1ecb110b1dc1dc65a020a24049307d2f449c5850b1365085e90110112f4e4a11fc50c6989347d4513b0815144e4b109344c2ad011012e2509114cd1b)
(k 9 16 0x9182ad0b23e28c5988f1569e8478ab22423cb30ee46c93049a164cc43cb31112361fc5450b40ca72f44d89988896e5393a8191f11e9e90713614e568998b72bc4988934c28c2cc1fc7114e2544d88934c4789990246cb1049844946588274b11468589984492657849858a165384cc8910b29c29c779424c44c48f2ac2849891122640c9b32413a9193b0b61663d841c59a6650c9305496624c27a59a6a49ca1a361264d81123d93948c5594611b24c2bc4c449a2211b24d1f11f07f514891ec1464488714e11b2b62b9260c621c9d4ec24c9b34c27a4ec24d5b45c8890d09d27656d2313b46c46d1f40cbf044c8f4042fc4f84f95e948811560714f417e2b88b45c2a41dc388999034f4b311226c7b10e2521dc9f11b13145cab2744042253d1522f50b087a3608515cbf1132624790d0975142343b8632741dcb31412024c4a904c48545c2151b2ac9310f2664c44f8878d34bc2051d07b13e9389789347c4448fa061028594e6582c2a188f2a647c948a7a4625234c91865a7a87a6242c26c26d070ee21a216948ab32c59a3a11611685847d0b10c32c630b715e6989493d21a59a4e0b9a7a5851d2224e423a3fa824d51b0879961965583f88d8ee598d311b196998598cb11b2f5270b319691825ccb42c32c55aae246112698cb47c2f469a0ea2851847ab617a8d816c56a4e4dcb31a61624448e92926c16d1f21605b2bc16c9f1521371dcb310f25c43c9314626ccb44ccf))
(br 87
(k 8 16 0x133324cb0f622c33d3711e13e34c9b0d724c13711e98a6618c499532ac07b1669da4e24c518d315677832cab2862fc9ba5e0b74ec4c8cf2dcb74eca988f15333c4397613a26458a9650c1a645d3321a4a4931162662d650ccf32c2dca347c2aca584e84fa865d818d4f27699a0e1760b34a48f82d92628c9997a4344c42f51723c4e849c9d11554c58886a6647c1c4938439272244d8974a44bc5195327645d3713922e479920a31669481c44d4a11522b9962525d85893624c4a42c53522224c651310c94cc8a864a32262948888910694c55909b24c9d11f25e49c535332525450d33d1308b26e1334ec9d0498ef1362a28c93a25e8699207b4dc448999265e84e88a9624f89889b898a66a382fc6b4ec4dd2f04da6632d172ad03)
(br 107
(k 9 17 0xd213b41c810692622462ec812b448813a56a4646cc71232642ec8d846a46508498a12cc45c918a28c746ccb04f45748c1dc46d030914447b1560651ec4383b8a311e2844d90211f194519120ca24c204a11fc24c2786341c7b07b23c2162d90e26c23a2d912216067515231263b8514a1a464dc858fe4a89189190226c2050b085a8a3b84e8811072547b04da8a4a48f90b12346c87051493194409123697607748c4a45d9262524ec24d1f42c4ed1b049a461dcb32062164d98217624c0da4989148c5249b07b15624cb31530814ec0f6a9a3e23e8b89d87b48c13a87a5211121c9191746cd3069a4624c4da065f96207d2742525888f9451162648121a127123276a292906b4fd1f13b43c43c47c9d92f5148b9264e9a626c09348d0f142444b31172ac06d246a28aba3a2869fa3e49cbb08e84e84e89f48c3f8c114b22d451292468792609f0810ca49a8a2844d8508fa0b15151d50c4bc9493d23a0995151f09d2b69d8275452c4d342cb71231264c49a91144c9f14e46c24cb315615620665a8e0a72cc465032469e84988192e22607b48cb32363f8ab2c414e658a291314532c9316e8f82e8a190249c9e8a2a6a0810caa295a2645081953525c5b84084085892e28415a4b89f1954509d9028192612625c9191e09f2463f88509f25c24c8194e658204458a1514919568585085714e07d44c23d531622cc7b0c611e438b715323641c9195610205b204329312b45987d12328425e48d452ac932ecbd)
(br 77
(k 8 15 0xc146c51cd320644c930d327c9494714e2c49f20623a8d8538bb236a993305d8b146c8182ed1d54c27d1324cc900d34c48daa649cbf2c42c49f45c30458810a409828e844cbb16293a1608f32c5ac9494715313359d0b10b4fc77859d331628ba3a2a61a642c9341c51c9f8658b10fe8ba0655846ca10bb32c888548b147428e49d1b12742ca894550449c14293a369f865850a0e9c885a5221e50ca494f086a4e5250b0b146c83a660b329656ca18cb43d310ad08120e57c2166591149c3b88890e24cbb1112cc444989392c51333c09992924c58a3a85931117444b7)
(k 9 17 0x8126a2844e8458a111e6489c93119244480854912192a89291111924e93e2ae41c3bcc724cbb10b152142458678514cf4a44493e0fe1ec2529891127c4c45491e5d84f92916531c2a25092e2649313310f33c27c32867a329490b28cbd029c6125203cac294b021c409717629c814a5712f40bb2265e8518a913e408ab5948a9294c41024a489ac2448558b09025c4548712344a8b093217633c51440a164a4898948b09131844a899604388658bb156989928e816e9d9a632c33c65865a169188385150717e1969ea46246858889a647cbb091a0e47c69aa617e1520c62723052341cbb14e28c2fc5d85da76698cb1490a92ac4985f824cb141cd31968d829ccf0449de112838a994e5e853853a3e60829c9319e34c6b09197a2465589ea3665a168e90304649d2ec15242cbb16528ca891f0a31769497a10b0bb04ba8a65a52449822848897a4548089d27c0ee4a8a9094a462748888127c4b8329261766489c93b28c6996215212917aa2976126285390934d46985089394527ccb139252518a291117a31c5086b4fccf44c8709f08594e1ac40d312ac10249c24d0329c1de8589d94e1de9888f2acc90a728c2369d9230ab40c4996609328c24c59962054a0622a9a9191153bd312ac2922ac64a3a8d97e0b313b29247c2749308713e32a8a1310ca5f893a7647553049a3a5249a9112268d8ab2c4d30ab0ab4cc8998e2621dc48cb30b346c0ee58859a6269823659a2255c8fa4e42c2b45481a4a12cd1333c91))))))
(br 138
(br 129
(br 97
(k 9 17 0x16d2d2444369192c215a2453d0778da9c84f83695a244648c51629882acc15645454504f8498768d256b261452449905f32426e9185f9924e49f89ba620ee8faa2166236368568a293735d511314e46496208d35c48cef0c747c8d846a6e26ca10b315b35c9ba76a489889330442c910911fc2b4790855f44dcc90c12343e89b98a1982b4c91b21372b4469823145f046c6d0915145688d0ccb10358ed08d95a499221223c87d0648624484891a2460fe115372b60aa8982aa7a2460ca246a2922a496226e48cc50912ae608a28771928faa21660ae778c713727c1ae2289f23426c57d1b1b44bd0b2857105985d1361553144da221312c4ed24448c144ed1233ac499172b43041a531122262888a127c46c15aa4a4647c4dd312226b8544a31731cc8d8ad18e2ac1dc51a320ae609924a8ac85088d8c5142142a2ae24ec26e598515711dcbfaa24881664ed3723e0732c4bf073284579221821664c8a12ad63117153236438af07928c4dc3995711b5147f0ef1665588b92631cad13911932c1cc658ee47c2448d8ab15a5f99215b1569b8979373bc514cb13b44c9f15711f514b08b1a3628a9f83d87d1511fd3735d35)
(k 9 18 0x27e5444ea622662bcc10bf18e9d92209f0c72b44aa6254415a99a925149e92f2724d8155752a22bc3bc5f93a7584d94527604e93e23c23d373ac48c4e94310b4c453c4f9432d651d4515122e27c23d474dcd732c32c40a260369ae8b95125e2ac4f95e24426e1668b92321648848c9124c0da5789313624447a8e14624d5311343c4dc44c9127cc5040a2e26a858989354ec35d110630733ad230810ad3ac9d8af1354e4ab0d70d74ec579265f8b684084f8e64d46b8af05c53318a4092215e24c954c42da4c565544c12c42cc27c304b30c110e58a26182578a789b13e5148999615e5f84f98e077a622044c4558af54c4c49b1534d44d48d304913b428c538ab028d3727c8d8931370a724d3b1352acaf0ab51446c53cbe89f09d09993aa49562fc4f85f18a408a78eea98a3a8a28e45cc7099a8e2a685855a2e314954c4102a79392a2254b69454bc9b057a9e276a191f28a4385782c493093274274bf27ea28a303da462864f9174dc4d41ed1931c31c9b04d8c61ed1b35c54c32c3ba6e2a609d1ed372bc13a3190b2fc0636644a9621192a24e95aa284f8a131c18c2742243f8c65f9567589a89893754c15e27d5128a1362bc56a629788d8a318e4dd3b44cc9))
(br 119
(k 9 17 0xa3a1648c0913ac9d15e5f85d87d15e5991e75851a6e10221e36a521468598a15e4e8ab11328e34c8585d90b50c919ae176176578eb15642c16675a2248c42c772fcb10bf0858889d62acbf2c46293212f0911ae9193a4fcc709b89113a588629660932220da579626993e15e2ac8f982098a162ac9389f2ec9181024d98225e498b344c0ad45c91a921272bc4097624c4c51123e304d306b8ab48cc73b453c3ac35c5149493353c31d13285810d71331ae50cbb10b0932ec4da262a20934bc9493326e4e8628f225e31ca13ac57aae0d748c5151347c27a35d23444b708903f92aa28948a312a3684a84a9111fc46a6e0952ec3391e1765581dc9a8624441dc8892a4889c87712317628a9c91d1942486d1392354908506b23422626e9997642c7709c8da5249b06906d26c91008e36a524dc565271454d4bb055ab212a938a2a6648a0e096162189125085b89f1224c85b8a10bb095184690951291b4b1047942578508f20d242842842a8a1e551067091a920e65153512aa884c8a11e42ecaf244ad0af0734742bc4dc9a96248929069112244bb1310512449f3142ae50848a3e26e266508a895947d710565131dc8f83b9424a8ab82ed5744c2ec94a662acaf304c3)
(br 99
(k 9 19 0x13648ca395b18645c2ec618839562cc44d670c345d3b19624641c8b9d629227615a91a6a1590a15253328e29291856a768b85ba3e1922442aa509d62629d8c51544dca789a8aa186a9a26ba84688e8bb10730c4d8cb0c31491845d5173ac1927593123a9985b935050a6a9d85da46898ce218cf27624cbb0c656c3d889aa625e4c49b1560b724e4c49b1562453319613e44c49cb73ac315490eb48c3ac2dc2dcab1969e87587595632d3145c9d0ab10e2dc4f8838c90509568f89911f22e5698613630c6b96615647447c559862cd2303b86795a4d93b09b10e136284cf05092a204b70c51362149f2ec3646192327659a269f85c44d89526a20e9d8b8899a6a26aa9a3e23e9198609a8d66183596e2a62dc9305b9269d89d89311a0734ecb72cd131966087588c8d717728a9a95613d2725592f12f35c9b09199293809b2aca754c56855a6648c59a3a1762b5130b315323a5249b0a99762cd13156678234b30c125407726c9a8d22144984d90e234a10a12641dc2344ec7723c33c871171fcad30d1b)
(br 139
(k 9 16 0x6586509895e196618ab4dc2248f09891e4dcad15326e42d070ab2a650c9b0a49361614c4a1835cad9562aaa197e23a8383042fd494c4ab8a126649c9b42c4d52313123a1312dcd70b12fc35d070d747cd306ba921ae9893716e7590220218698844844996a185b4894dc4c444a3e21615e698eb05f28616e9b98656850d612921a656c578c354c56c4e5492ac524578cb2868d9361862b4498c515642c49ccb23c27c42cab15e34c4e4cf1822aa324a48932222da46d35135564c341c9505bd0b4ec9b9530af16e9989d95334c32c9b0a49ae918a484ecaf34c508990b126c4749346c2bc5b9d609b54cac93507317c0d32c5531372bd3b0cb5f411a9b91f2844ec9b8b7a7a2aa9f95f050a0ea9a362dcc31dc27648cb113333c4ccaf19626a2bd1b15615e39826e9d9622dc55a3a58d372624fca189a88da6e56d491372de56d3b2b219656ca1ac227656c4ec7354c24449d1b0c54ec3f91e26a25c428ac8fe5598609d32c9d893102272584a194948c30c1a6a493d26a0fea19628d84d4912acd708d94330c2bc409494749382acad9732be999434c49b04998a27a4dcb70aaa6e15aad97315b4ec5648892754cc33acb3)
(br 89
(k 8 13 0x2ec33d271d61b24b933067a4e1862ac9746c236588cf1564bca70cf4dc1b289a460889225889319e1628e86787726c75a1e09335d3b13b27c091514b148d0f26e4cc678c309b1a60a148c1ae3d8d34ec26c6995658853caf33c2464ec314afad69b8ad1ae61a36a485ac6195f46c30d3b06193b2228da5e2764f84d89b91d46ccf04e9365b85b91b11b30c8893b49c226475370a713e938b70bb15629cd748d3f1510f253cb132c4a9822044886594226e2b2a7832ac26c8364a116211a658ee26e16ea7a76186276498cf16e56a262ac58c4ed3712f276d483d8c312625d1312315a266b888997635c35d3f5b45fcb1a4e093276368584d912e15a5097357c30d490ad2654546d35)
(k 9 16 0x898648c3564730eb041ca1564c31ae5588c95b20e8d8b08bb161245370590ce0c3284bb1ae2d254ca894f2c4222589223e889844ccf58444d3716135c324eb1372bc23e3998620e30c4fd1f1d655847c9b907524525672b62c258d5315351c5853f46d6d028d3747c40824c731025851314942c42cab4c4083926698cf2c42c46086b92e16218c7f073264c304b8cb304a103d93b47cb705b9ae5384b8d72ac10e544b11420c32c4ab14e0532acc92440d26181dc7b2841ae41cc3192498658d70a623e44c404c31dc56834a320ee28434a0e1071a46588391f5245c4d921c14c35c898ee464839265889394e2c21025096e1ae4dc838cf2acbb5142b24ec2ed5f05754c9b9860d615e67a5e4dc938af9452dc24e4daa6314bb06511e6195b09d28a9da2613150c10c2d82d95726d130bb19e252648c614361c5b8e611e1929485b30c4ba1615342c42cc32ac28a8992734c07755c1dca116e1766193b0e634d1315629c6ba4606532c29e6593b05da762e650860996a284ec7754d1314317628a8984ecc354c324eb41c2b62ecc306b1732ec182a29961221e4a344d370618c141cab13b060a76618988eb29c2c2619420c341c7707594ea48cda2618234c55848a766b86194532c11a2accb3650b4d49f))))))
(br 108
(br 162
(br 129
(k 7 16 0x48d715c49b5247d2c4264ab2440ba4894217127a4891f1394d4a507715f2465990b14947c4d91958c2955530c30c9f0588ab13e9c9961d616608d8ca489626189d2aa5f85289b93e3ac8997a1d611f27a27ccb1365291951c48c9b848d192864dcbd2162329a9131231662165ea362365291f13f23e0bf15f24d350e242d231360bd2c51930cd7)
(br 159
(k 8 16 0x588cf062453a3e8e84642fd5346cd71365585b850c8b0fa5f85592227c2a49b24e2862f4a542c26c6383388b2dc5ea2619e24627a48cd723a11323a4899e15680a3612e5b89f2cc0bd16248c4faa644c8b0ab2cc48cb71010ab0b72ccd713e4e82e25f85f96217ea0a3a14a27d5528e10a8095214e2744a84593e13e5889993616e5988d9232acc13ac0fa35c970ab21435c8b0d74342945593321a4885b8ab31c2321dd1324e13619e3ba365989b8a182da0e4dd272464f9860b748c9a85ba862464eca91ae2cc3ba46152678ab1232864353513530c8ca3614a2c46193623648c33cb312350c4fa4e23612730d3b28e4cd0715328630c2f48390e0a535c9b84394e9185385390e2844f89b2dc4dcab3ac29411c99a0e23c27ca18b60b68f8ab2461625fa161860bd1072a4a518e4385441dcbd21c3e8a92c430ca10bd162478528458872a4b70912cc33c21ca52b22dc9b44cbb)
(k 9 17 0x13b24e0cf46493a2624e44d1f0c31022f455a3609f2aa5e9d6244b193948c3ad070b10919628390b2c62451d097865474a9186544b10a913b42cab05495657cc711d33c23a42c42cbb2c4474a910750c35c3eaa2102b097a8d91f524176899d65d4b19410eb544609132f40d72725e9295248991f22c1863ac4da92464899272541d6a493e13320e49c9198e1d6459520cf24eb3966bd8af8142544eb48c8e829d5f15f13635ca19662be63850d1d2a42e69793313d48c858cf53c2ac618d2a469ba3647d49226b886785d84d9270a70a949ca499e8d96624e11d24c85a365887593221655a925f83d8931566085982fc5d9528d91f22c46c9398624e44c8f92a1d642c9f23a458bb1073048991f152236c082a51b0713ac2a5135c444d4105497e2925586093e4cc5da1628642d510c11661825d8a905f90aa8a4e5e825e4d9335b426d7b061a36af826ccf17a2ec304c313a9398ea989386b85d4d72c6b09390a49d6b88a4aa22452308094220259899ae216e2be5989935c458458b1a665d5390771514cc352584650a94655f077284459768982a4cb048d731dc8c8bf2ec45a3e2821864e4911132725857113946447c9b83babe2be8c9492ec186488811322ecbf11951c29c4c8a89222843ac9b9432924a847cab186459ae8da6a2ce53c16e618619568f8b885ba0226e5da261762cc26426cc130c5e88990113a6789f06098630e5d85eac21865fa16938618a19764cd0702ecc31669391d0bb44c5449111691889850ae29c85d91929e4cca38a19234749c85ba6e41c1765b85daa207f544bd09f17a16e409822aa4ea4e21657c16e5ea3a1429185e93254d133ac2fc548a10bf2642acb30b09da6383acab102608499760850ab254d71761161aea891d29c2cc991525e849cbb28e4042a51d33c0e24c85f9561664d8bb0450ba24c4c907284584608932f4c346d0d)))
(br 186
(br 129
(k 7 12 0x1493ad3f1d69294f1254ec8c8618a529e8d861a2e186186528b207748c295250ae1fd5126a92a6e26e8b8529666189b0c34649f0bd06722e52a260a7a46444eb23647d4706097116d5249a96213e13527c8b1512cc4b8932f46385892322e24cbf11f2924e49d85906514a9a88893513544c9297a1322f50d30cd7)
(k 9 19 0x9a84f93548c9d90726e13535c4ed1d24611a1dd3745c4747588c90d14a8993524a26e18e8394948c14a1265e8b744c5589d8a195e28e8e91332c50c9a971143434a498603b8a9156a5ade2d62ca898b7a469b93b10751c57d5329275a2e9c844d2527213726a9c8b321a91aa247c2dc204bf05b9ae5645f91d12342cab10144c44c4dd1f21623e5588891e26e6b91d22c15c4790b1dc50c9f1232aca48ad8ab2729aa2e10b27c478971222bc5584c9428685b8ab31cc312526c2de545251134dc4d53b0d74642051d08b10233c53a465984750726e06b96e295132b61974dcad89f30c58415c772cca3a2e42c30c9c89f0a72ac6b94748ceb4fc2829b88faa614d4dca98c116444cc716943445c23a518c116539029513165550a50bf1968e8c751c4e442cbd0eb08f14243455a728b88993b2a40ca8b96655416e2ad1711f2f45549ca1a8e88b91331c6705a4c12ac4c8af2262165491718a33c284b8886a6a6184651726a2aca488ba1a54c919660a130c4d828cc31328998e4885491f22e44c0ca4c9860cb45c5494a80a660a51562a541054a821fc5589bae22589d8bd18e0ab19626ca7a828e88eaaa0ab1472fcbd22e2cceb2262e2618ce1561165e85884347113b2a4a0b0218a4d46909f9628e8ce0fa508b882f42cca91444d4b8962338a12942a40ee5494a1f4a88b29c85981525597e5782c4869352fc8b8b33ac4fccf0cf44c6382c89ca92139142599234d42ac59a1a31cc30c71711434e4529528e9220c32cc5051718e13286855a9214a8ea020b330c2ac9d05049aa2e61881294274618559665f83d859a2e0fe1dcc32c426a1fca5162116264b30b310e53852a162924d414c4591a116a889c9351cc54423d0b214ab2f42845e8468bd4d4c735d1b))
(br 198
(k 9 18 0x6b92713912729449c9b99e898ab18622649ceb1431024f493840a5e4e449c9546c305072864dc41ceb24644c8f90b24e8e83ad1d216545470a1a4e0ee9b89ba7247c46d3d2ec3aca19511510c350c544ab46c858598bb11e2bd2735c2a27591d26e49c4f5110a724e17ea890b4a42c4a8a728797a246095102938a197a7590b27c48c8990724a061ada2a86904fa86405590992444051d49c27c49d2320e4749b94323e32c85a8e226978a7897a960b73ad47286878544618cf2329b94325e055922a8a4a8d847430c558b72845d0d20b88aa4a95923a5e84895923a54a728684653713d4944952f1535041261667588e986a5862aa6186a186ba469c89eada10d30c52ceb065a9615291a6eac8a18659233ad5709b82f53731455d1916e50d3924a8996310d113196b0859aa612a434c349c13d5b54114727ab885b537594b485b53d122b089e861a869382cc529024f525059a3a314584a515349c2cd434e51b13923a1ae6584f52349c1114f49c9664344e5253ad0f45c45c23e57cc309145c4e52f44c2cd0f28e21a4f84bd135b40c354412a61a329b94d125504a193d141564a389b0254c3244a394113e52ac625ea789185449ba469e887a4a27c43c8892528226eaa94713e9785885298a0ca548a897a2b26090d4e4eb14d0b132c5f8c30619414dc8f92a434544aa94123226e918498a54e4bd35d03)
(br 78
(k 8 17 0x1711532c4a484fa22404494aa8a6a324f42c54924445c54c86a4e47c89ab227e1852cd250b32a49e8938d728644c59849d011ae30a9ea821529286b9132dd1729443c43d4b0b321e678cb153295330cb50c14a59a4621a51894a2621a85a4e21644d3f20612916e878ab1191624885b93e2c22c48894a27a809d624e1172cc869d644c43c9392527aca8758b74fc2cc8b94a40cd766461418a18a9f94a564b3123091a7e59888a26b88599952b24a8758759822441142c97e122898114b112a6ba061ae24675a922b22bc564eb10f44c6b89143551051c629d6488658910812953b13d22e8089d8eb27c23267a2613f10d2828996e22e22e5b96616e2cc859172fc27a204b116624c4f91940c46cc735d81)
(br 66
(k 9 18 0x1ae52492ac6564495130ab14e13e3c86096632c4744f98675856485a4626c5985ea0606b23441c9b246464304b0a16444c31362fcab1522645d85e93e17a528b308d2165848c91130ceb04d8a5474b095523289a7e0468bd564c12f225250d9108e9435657109e9828c848a92122889014cc2c644480a7a58435d5512944c4652502456d30c2f4d752414a2ad01102304bc85ea528ea36092b22304644d0a3a27e889015648c93d13d5852705589394a2c829451a4e30c2a65da2632a24a27e9e94a0e2b69ae5e84fd11101504950266b684c92252ca1ac6564c30c30cf5b448a262da6ba1a13f43421a93886a528589b92521a8793e0a116627cc317aa484f8524b30594f44a89b93e5056327653c14a48a26166294284c117e13e294598932da5e9ae81aa206712322ceb13f41c41d6323e0bb09b47430c52a3e17e91a7e8581ae918919d62a68588c90b13661a7eab88591f5442ec6182cd3f2f51315510d226b1826d63524434598a554426c3c91d54c50458d1d45c2ac5f8c317a29426ca911322e59a7e9985e8bb21626c264b30eb27c5484891333c45ca543c1864c90d166142468409222544745f84997613b102a48bb244a9043a3a29c5588e936254a78c333c2042eca92941ae474ab0c323c4649517611a4743ad5f2325389910b2941c4a92f51b6040859564da3a2022082acc70ab1ae5f9321f431c0ce5f8bb02fd1d2ac2acbb46c1265651d102679524889995510d23aa484530c464951252b24f4a08204a0956156b8892a1a8e9820609865044087304094e43a3a1662a42cd2710b1cc618820ab474474a72062cc0c9ae2e2444b08fa5e8505710cb176548bd0bd444166a084d04d4748129569)
(br 210
(br 42
(k 9 16 0x294d70aba4649444d3743c21aa5a5212952440d3d21a27a9bac613729a4949e840a92b18534a143458d294cc0bd16210259a5223a9b861a6623a91a924942f462a7a8d84dcb1252a495912f535031ae2a6889592029e842c61a36a18a1a262c25342f5492b28789793d11b50d1d58d5911e3ac8997f13524a2c2102c0a924a4d70eb24a1d66b91b12c5c4608b22524f51d12927a444b083acb15250f13518680a962b250cb093d0a510d24415ea997629680a6a938ac9252522e29a8aca1e29a8e83ad114f44f5010b1302405494cd99049a6a2c22ac91049d352da9b8142528ee4451b2324a94911108d4f4a483887911a565352f416e1263b942224156a692a12a1f4388d72f49aa1a058a6e26e5289335c14a9b91e0519626b8a518aa986188f24430d610a143435c538a51465e8292b198655a06a884a9611592c281858a9223654d3516126e46d17046962584bd0529072f43048d1420fa2345091694844d811822442f51d43539)
(k 9 16 0x11252855922304294811191f426a48a1a0ce46c868af1828e84088912a2061f4474a51822184c85e96228c4489514a16248a4e091a1ea6893a862225a49ea0626a136a1a6623aa48ce26a4a48f89a94d434a4899a0e0559229987d45caf1652e25841ae4c91d1a4448950fa5b41628ea928db322e22942525291d2b211d1c57119c29561095304254910b088bae29b84cd172265c4b0aa64a45583ea1a5782c47d14a8da720b104fa6e26c5594a14a27cc50953042946ba368183882c935244b32921292da1c44a932868528712f551057a2e43461c48d3d1134dc54d3b13b2462528591358d0f0929194ec43c234d713e9b89e91923eb1a062ca0ce2bd5929a17aa48b190d14a2f5294cc4a4284808b1252a4854a7a2928e85494a8d824e57840c7358cb0aa609140c8f9332ac5249aa3626a868ac91d3056904f953294294b8a065241044488d2f44a47d0509011f50d092889a6a59829535051164b0a0652424e2e8c10a286922a88234c71222f45889116e89861ab253c4d85089135c2c4918914741a41f4348af962c0a921749a88b91a314910ab22e4a5590bd21a2ac2ac91475ab22c41c479351711529b850a522aca50b8a0614a9a9490914345eaa222e4649385c4a117a868b89172924d4294bd0a14347315321a948508b70a1234548bd31c4cc8e956b18c295911d5c49a84497a608284638fa2f43145891a26a2f4a50eb0715c4a90bd0b12a42c4c14751b4e425))
(k 8 16 0x16335c1ae88a9a2bc6b840a4e9a911232b09252520d708d2f481ac620293a7a17114a9aa26252404405275542c5490950953b444c9a89e9352f414930d632761ae89a061622f45088912a93b2a18532a818fa18540c4a481ae21228d90329e3b86532a202b0a6a0f25e858881a224a94a12286aa229a0ca5844a94d29448971058ca554ca4889865ac28b832ca540c2952917a4358505eaaa14a54c86929615910fa9c845c9e9555c4c494d0a5404a09494741562c4819ae4ec808d7234a494d58d710b20ba8693b2aa618598a144c0928b354485a9245cb12324349123a10245ca511321a4649d886a9a26c9504a94a20430c9316e62844cc511b29e4a50b1135c48c889891aaa4a44fd1954455494ac21551c458a7210f2c53d2f581)))))))
(br 96
(br 162
(br 134
(k 8 13 0x24e85893085a4e2164993623621626d670914044488f9165584990b2dc5e8ab8648ce96e4d8c924c4f8b7284142649961da8f8a98772f41da4e4324932842ccbd1a432440850ae647c9144c44c1dd232163244f8538b32f4499ae2662ae2ca509762ae8585b94724623648c9a9262a65a493a165e824d19137474919561335c5013ac0ce16e80a262a29385092321626683aca12f5cc2850724c544998b492742c0e625c3fb1e5cc429da5e8858a132c13317340571284404ab47cc3)
(br 119
(k 8 14 0x93a261da91897a6621644c998bb1232245bc224eb2b29482ecd707f2cca993e1cc919d621c254768939332ec4cd0b30c14f48ceb2ad8f09985d9862c5131d61d61da618ab48d732f420e618af85ea5213e978b10c33b41dcb744c55835d2921e4650b55c4f48c82c52327a4a4c311942c4f4d712943c9786184787593e5e85889197a30cd708126a488698c31da29c8749c2849490b0a13b45984785b90b2a24a96227c2549d15289a7608f324488ad03da760f65b89da664bcbb10e1861869d916122112508ad48c21e5d8c342c2765d8c334c244324872ad1f)
(k 9 16 0x730759562dd3316613a4051311f22623e769861193ac46d1d0bfa52898a395f15f4bc4ed074cc2a51f21e4985084cd1907346cb111b3b42849d8bb13e8984a8811130a946ced0ad11f1264a84a99658861832a325ead213e2555102844fae64ed1340413e9d91f4a42ec9484991f2be51c61a36039a0e6191f4cd7f058a3647c0b12545089730c2c4911513ad3309788713330d1313e3ad011dc0ee2f4b107729c254ad0568951863f8569164f820e27cd72c447d291da408a903d98612930c9f0d25082c45998621644c9f24404730d071131dca784a99629c5f8a895b48c8f8d321d274d420e588588d724e30cb315622649c9f08122624e9a93d4ec49d570870b13aca92ca0bb25455a3e28649c8582149312e2162e6a1832a7a5d9ae08e35c8586b93e1cd131132cc5584f47b17614e4385392614e4f8b989f12953c42d3d35c29d0714f2ac24cb33ac23a8391313546c2ed1f0770ad2ec0ee2388f2252730cbd08e92321e4984da261da5492711347c0aa758a90eb26ca709b1564e98ea98618558b728423a558b12a448c42c545272849f04f90b1422a565162ce848c63aca34848c619422c47712f404918b11da54c5495b44c55894a0e22685aae2da22459c858a8a268c899889aa23b5730b292ab085fd1956caa864885a6a2ad0105593e30c2a22d92a8388c887226404a94ec42c5d8ab091956548588c730d1f10b11d04722623c44c6507720e23c5b2ec29cab21c59844cbb0b747c8d9ae1621625685883288b11e5697615a2ec3b9422861ae9188f0ee19c2855922423c5589711327ced30c13e589330b11ac20e4f8b742c558b30ee23a2168d85b88b1569192729c41c50d0b09f1735451311308735d232eceb2f53f)))
(br 156
(k 9 16 0x1751622fa08d30c234ed14286876aea2ca2285f58d2ca5d4bd1a42c42c4659732061da4f8b99751961da8197d30c252c2a761615f4bd1a46d09d9263b4ef2062cc94857893434c30592ac5b8489621564a45b90d614234bd12a2a83b45d12928441c4497a17a26626891142ba82a8948618af3b53517a468ba9521372c22a9172541d69b8c313d0c345d3321e246949131335058d10720643c3bc9f95349c8b85989f16e30d1313b12927a918a992922692876a2e3988b8ef21e48c315130bd0bd30c30ced49c3b4619231263150323c25226c619012844a8808ed244c71b55905d04fa0645c619da2e2648a917a0bd26e26c2f43291e136548e226e489621522442c46d2b42ca5b8b11924a82c4a90b8869164912ad310c721a13e4482ac892b25e8868fe27a2a44885e9125381265e89f4a45489521a5d85e8499414a4548952c42f411a54a7ab28498cb13f2ac28244a1a1568b89498ea3844953252089434b2a362ac236434932761265ba2e27a29cc74cc2c42dd173151d)
(br 168
(k 8 14 0x8526a2762c8950c94d48d97635c878eb0775048c97a1d61192f49aa76598494eb2c644c2f46189335c4dd0f40c49c4ec174eb2ac4a826e899da1449f028a7a5c4928768b1ae224d0d0a14d4c31032c44d4c924427a4285393313a4f50321571071122778274a161421e42838a4a13e4689fa522068c827d3711e2465585598615349493a524497a1654dc4649d2a64a84dc89975284235294d559048aca2542558d03ba1a254648aa31a12a2c43c85090f2345521a0823b52907112a225412f42b216643d290953245505e8aa9e85e861ae25641ad4fd570bd4cc15d0f4a4410434bb15541061a7a434912140b2a09195d56d0ed04a93f215590950ac92a4288a0bb1560fe6190a1c4a390f11f17d2ea8990f624bd13b03c8ad54c2bc712f42664aa0609b2544889d156779921652744dca984a9de4fc228e2246489620e22f53504288f27e4d4a984295a5e89d4a531)
(br 186
(k 9 14 0x22e08f30c4ed531268591316548c48cc510d4043ac48d1708ea76698c308b3061dab795b18a898b58619da276588bd0c32ac474b70c310e898aca468f826d310989134ed1d030d3b26abfa3248c44c5b88708b0b12451d0ad30d1f42d3f0c921615a324af32456892a16434284a393148c5649a941464eb0b72b25051305b4692b43244989b4c41b5592aa434c31131131868b953135435010778c311331d251692b230c44ced2029a95529a0b326e24cb10b321648cab0c331c2ac2acc732531244152a985e9562cc126204504ab59c5bd3b16e8b88b91f31c216555692325350d4753308928e4046284655929a58447d312824fc9d2b69d91f09b44c4ecd30b13ac22cbd16628261aa60ef4cc282619da40422465a3e9b86193b23e1da4d8bd16632cc71790914d4b09194352713513547caa8a391f16d44d412460da504428554641a5250a19374946287689b09b42c4d5132466494109d0c927c61a3247ca3ab216222ea38594a38b14cc930c31568f84cd65162858858b10b1266258998259d6558998ee4e8c54c503)
(k 9 18 0x5d88b91324c9385046190d0c45b53516d4f413e2ed412324d4bd0bd4946d2068d9590ab4942da9e8ac90a63899aa60bb08d4f5596a447c2ed2517ab296108524a275550b7ab2a690d0214455642ecbd1628c827d5918a13e58a6a1622f444c4d50324eac8aca32435951043b49e835d3d2b24ed1f0ac863a3e9e90f27644d3306d46c27a768811922c527057ae24ecac89d9020da134b10429021e438992928258a690227c4990d1861751900be2b55309f254329620a71b4c9156188c50538da2b4ed4d49104a8ba1172c4810b11c418677899885a3e55c50c2fd3345c89aa615323d4b0c5296b0844d6f43d8d0c531c1c420648881081a3e1228ba66c69560f22442509e8bb2665582f45da7a6189f1023244cc26d172a649440d0b1764fc2ac618c947c31d0f59445c55a020ae1175c423d130912053f1362bc42c7791316545d3317a18631d273b4850619de42c4f861a7e27a31445ced58447c494ada0627e8586ba2624a998769330732c51717323e93aa62661263150319644cc71b421427d13075aae8b8858eb0c74cc4cd5324c4fc858998d317e8b88ba1e9d82c5172662ac9399622635c6486b96e1de55a3e4ea620852f40bf2ad0b11b4cc4cd011628b85591b1122345f42ac64a7a2ce8090a216214814fc23e09b4f49321462832485404c713f24e4cca392528210a44a1a0b30732f5530bd1663acab13d46c11f225414358d01cd1f026d412c50b20223e99aa613329651d171175049f82f4c31522cd3d46c16eaa84cc895050d13b19647cc71b51d)))))
(br 156
(br 84
(k 9 18 0x13115617e2a62948f1962f4b108eaca2b2988a69250ab475714dc4c4c72020bb15b315530cb47417e32c570cb33c5b8ab4dc2769f87931c4f452858a623b480afa128605011428684743d0b1404c8858b0219e508474b15c51b0af0bd45c44ca508b08b40c5e845ca52bc3caa610e40c22c6992217a528eb08ba0e3bc465032bcab0910628ed40c294bd13d32c8b2663ad171032ac4f8b717a33c5d88b88ba66658234a1a2e54c5ba265789882bc71142b88f29b83ac1a68994f23a52a822842ac911411daaca1ac68508c0882474988508bd1f49b84385b8bd3ac918678b12cc8189b4fc32c4788ea6e2444d8ce0eb5c4808510bd4c4790678b74dc23ceb08f40c2dc6795344caf0cf2b23b50d02345f962c0853c53d71282c092733c5e8a493d147604604bd2828ea363686842457133c2bc9d9da0da13311b1645591219e276768e25282b42d14ac085288d15a31c5e8998c724d1d11318e32a820ac8ed0b4711812440998e2a0a3627c5c4a0aa619640d37294c50bd0cf564a106516511e5e8a50bd0a527cc50bd2ad31052a4e44c98a02051a46478d313732c32c9b85ea2e75814a4fa6e81840cbf19e22e4c49d92332c48c7597a558404eb036a76122c081f4913acaf0eb49c5a450ceb2668e8475332763ac489032951b2c57516514247433c4497905292223638a7a206768678eb285712021962f42f4ab14a25417a77845a2640d6306513b40c5588e97a338a48939de196918a520e276898a3a066985e867a922ac525350a524c26c5299628e81a36588978a51d647422645a4e116594498cb27640d1b0930868e241ca510321cd350545)
(br 72
(br 100
(k 8 13 0x22e1542e94513328a3b462a060b1266515030a19628b85d47d28a08f2c53327a7789b91b31549055236588ab40c2ac155031a45443988f1dc22e2aa9213340d451424a809326d6509a3bc9ea923b44a98e2c254445cab1131565291b0b1515351470c08fa7687718d2842ec99912186818998ed0a51549311b26653a1a17e13e628cf0870872fc1cc9f1462364996211723c45d1b0ed4346795e2841625191b29c4748c877a8623c3bd3f13d1426382850d0ef23c6393b49c3bcc50a146c315352ec6d)
(k 9 16 0xc7174126176545591122e844c5d404c30ac8ac98e27ab88da25420e2ea6a67846c8b8ab40453831c6d13e4d4bb027c9b1b4a499e34822cb98af5c45447712a5993533c86835c1ccb30eea993f26a5d876a0614610f09da668b92659899a065f80e286a0226a0ee8099e26a4047f17614245c9293f2245c53d0b32767684cd510d34f50330ca508d18619e8e89a94a0c3404515350b329431c819da29267821d011123b49513308f33c6390126a368d227a45c22c2ec67a7a618349561864488b94a13d2955108d1231de619dab895a12a2b21b42c9492340b2cc98526a5281940ae5782ba065288999e1032bced4dc1132bc8194a4785392622663ae226e2e22c89526a12a2369a9da0ae1cccf0af1352068d89f0bf1cc4d815c81a365243993b2ccc305908b30c9a8ed19448c3684f9da12a40c9d94a33c8f1491da29cc71a4c503ba2e2cc2acef075a2e2ac8d8ef2bc154be89ea8a8184745141551746c930a88ee29c6b8479514dca29862acef0559de49830c69a668ba460fa3149f030c69a4646c55061a7aa28d298a8185d4ef51d4904998614328aa496627c2cc22d1708ba928d876a762bd530c33bc23650c8c8e651ca2a061860c548ca3a92246ab8af1033b5371b445c1dc3683b8fa0c540c6119e0c234a462762bc40c6d3b41662a94a29240d452541669d8af12a28e8194911311b206618598bb20651d19246276938cf51448c928a2a3645cab09da4a53c46c83a8a2b6938808cf44d534d4b1))
(k 9 18 0x2f5612ca1330ed1c494ae2133142398bd0bd43441c3b8bd1422baa217a4d42ae678c55449eac25289490d22e808584a109e94226ca51a430c5b8499862dc7d14a50826c8098634820e498691de508a52f41048d0b891a294c515a3258104d4cf0bb30c4f46197a5088911a16e2f4950c292a2f4c50a126a1c41da5e9ae26a80859080a268694a071294c909a90d10d4a50113d129544bd03894ab886b85d97a0a52ec2ed8130c41ccf129404a1095181544c96945509507331427c254628aa38a3a18a14a14d4dcaa8aaac223c95154568c74c43bc86901017aa99422a88d1921de4045090d1a5810af1420e212f32c678658d280849cbb2842bcb743420e35c7106520e2250d12721a5097a20244c5e9812c28b94a14a27c254648c554c59839844c8ba6e4a97a12a4785e9de98829c4f97a32452931161434184954758d06049530a3483495a0bd4a413633d2917a2dd8109b1741369e861877b0230267a5218130c4fa023494232428819e5089511ac08c9202388769011472f49e89e95a988224714746d08f0eb46c46d0321a31c12611b24ca554430ca10c74c5330a495a0c2262618538a31f4bd0bd284544bc94a6785e8494a55c4348c93b446c29446ae20e2648692c24c4c50c30692b4628a540575)))
(br 162
(br 84
(k 9 17 0x5b83b99e1fc4f9422f42f4b10810772dc91a625d813a5bae234c4ca0216e0612ecbd22c2065889a99e658224810bf13b23e698bd11f32c0ce9f9565881765b90b236b88ab0d319658a028e85e97f21e4742dca109f96280a4e07b23e1b47b0ca5f9030368f65996224c4f840cbf23e091a7647cbf1268e95611d20246cab31c2928d88b14934c2ec9308da925988e9560772ec599020ee0fa1dcd3166176899626792208621e6389192f26a6788b0bb05fa465591318e8e848c54d472f44991308991f2eccf11331d1b09d8ee17689885126698678b10bb2f42fc17a89976a086393b4043bcd31429390321c42c89810f4cca998e2668693f1965651333c21e1628d8c74f424d330cf32c4fa3a19655d271132067680c65ac9f8b14f449a3a10b4753310b40cab26c19620687962156808ad1261565988e98e3324fcbb09399622c9f13f1330bf4fc5d8ee13e508932dc16e3585388916251c49849a828d83b9762369e8408ab17651c46d3d21c4741948ea1617e29c4393143c3e89f22cbd3ac11f2058127a23e10f2fd0312628e659352c41362485984497e48ab207710a5f88f99e24c2fd030328558e2448389da5e89a89e93a2c4cb5c451c5d88184599634c5ea1e1969384cc9b19e898a3881a1e2ec176a6a668fa621662765b819cef11b23c22c772f447c598d30ce5f88191d13e6582742890a25434c46c510673bc0b633a7e4483b87b19423e32893196588778bf08917c1447716626c812ed41046cb32fc33d1f1262262828d8b11665c4cb404a5)
(br 72
(br 129
(k 8 15 0xa891211b1dc5597e5289f01dc4d4bf544a5292464b10a52cc1665291f34c2d649a16539261ec4f89b32413a5f94a1625682924597e2668c9561565988c853a4614a8f94734d310648932c499a2613115347c8d84f4b348cb102c5352624989b324d70a49331365598e0bb95748c48d371374c45252f03112a89aa212a8c82b47f0950ef1a6a486d0b8b221cd352c417e4984c8fe528a147c29a52815c32aa22464a96244811e4b84fd7725e3ba3e10e47cef13d27e3bd5713613547c4397746c46c4d4612d24f55b03287347c8d9ae8584483b89aa264ec8c9232c48584b9269989b9352362e24f48689ba46af844cad13699845a3e13646c6d3b4c3)
(k 9 17 0x2467796226d0b17e13b2fcd321a1271ec544930a542c24c8992703d92a9d92f3bc3bc43469a4e4f88391323e9a9762ac2ec4f84a89a91627c651231072c48f08f94a14a324bb434c308f9233bc69a921762264ed2731c41c2fc648bf2ad1f0779566389f19e91943136047d233bcb111f24e7686399e20e5d8464ef0a541c1de58a6a246a48ed4ecc305884fa762844d9862b4678c708718e4342044d99e27626c9f1de5da2617e0a53bc868779626188e93b246558cf13e69848c398919567790d15311f162295232fc2ec589a633c08747c1dd570ab4ec509de0892950d30c292678a190704744cbb14320e6189195629e6993e85a7e09e86baa69184089312333d490b119e8ea1e4641622ed3b44c2a24049ea769396615932225447cab4d45d4c70ac9421de1de61a3e12647c85ace0b118649b021672745098e595990bb17e13a44c5598e0b134d352041424ecef11f34c2a28f94f4d5530409364ec5092308f98677855a6a9f8588b98d318617630d1f3bc3bd3f0ed31c26d655c44bc87913080a6a9d9660649075cc4e9261861865d8529562d264a3e08930c6494286831d1f0c31232c4ef16614286867a1e42d494cc07f1a63989da46588a10cf153126b993b1331da9a81fc24d512c45395b176186808919354cc67a92598559650c92ca9f8b2a924f449ced18154c30c938ed0a28085095f5c424d3531c2fc3b4c30bb0d22ac584a13242749908084d4c35451f0c3284a54351b))
(br 78
(k 9 17 0x1d640827c81091ae64ed532cc32c6782ec698b744c938931963ac9f25409191327c851429f865a3643c8fae211b2cc4d8919d6a489988c9272542dceb0ab1331924aa361133ac2852712743c8fb3213b2828c89da4e0bb142898b31d65b89992711944c44c9b2553f11312f2dc9190f23eb884ec8f8cf49d5303ac7f57d4931c0a732444c6b93e5686984f8d311942c9e9ae26cb109ea4647cd725e51c51c9f2c45fcc914e27a5299614a1161d62b252a1e85843cb121c2949185892321c4c9ae2861ac4d92f2762e25292624676848d0b23647c528870c6464c92fc3b48c98e0812fc698c91191924d89f2ad0310f28e156698639ae1262acbb07723e5b85d93e17e8582ecb124634c4ccb311f11f2acc725422642c7715154c9989b24e648998758918a9a52899272842ec4990b1568f84cc769021d65589894a09b3244096281b320eb43c19287a4647c13f3252320612324d0f26e4c442d2f0b11768f9aea489193f1234f442c292949d650d0f0c740c48d3326e13d48c87a621032a21d6a4a469785d85da1634d1f0b717323e9788f9231334bcc905d9aea98d318e89ae277824c7d0930ee5b85b8e66489f0b710b1cc812ec2ecd319612610b204bb26c13e5b89b31c2dcb30992c21964d86488996e166ac942132a8a4e16e0772dcd320632c498a717609f2044c9666b84c8c910224c659560ab4cc35c638cb48c4cc9313e2ae939d60339021dc4990f2fc4f8cf0e2071266204cb2cc22c3b9332dc17e65899a3e5d8c91571330b349ccb08b47d012950d)
(k 9 17 0x5d8c70bb04087d2ed1333c3b431cbb13209b2ec9f30c3bc32c3bcbf13e40824644c87ae61868f9573bc44c30d1f4fd710ab08f8b261824d0f2fd030770cf32c05f204490b25442c22b90728450451089404bb0448e223ea889393e2ec27c2ed712b2509862c23b442c76a82264288890858a2a89012fd0d29444c5582990713e6192a08740c0ce988a88545713bc30912284c307797e1de408952ac30c204a511f2acbb0891424f84499e1561426789312719e348768a1126619662262466190109b3b433c870618d24f851d192463bcab08088a5098e5681dc40976224232408951424c41362b45592a8098e08593e4bc999294fc8791b23eb884d88d9d643c8f951216a48528528528fe8f8408ab1862fc52a1615644c5f9da818508950528a218450aa207f2045089f0a12aca88bb5249888590310b4fc8793326e14a98885a5e1761769989995a898558bb15a8fae27799214f4a442cb4a7a22429e758a5226c09274a48113f1291291c41c43ac4fc714a43103394a35c895c5b10948ed205911810ab5a45988214408b3ad291842241841852729c1651849e9192269d82b4558c2978116558c29192742c184cf12310b2868d9dab088189991f23a8588f9de4642952711b27e276778cf24e948858bf15a49c6112723a47c2ac6111b11b294490a50f632c4987793f27c27e859561884f8ab14a1ae8c91644a820188d21c50b1760672ac611030a523e3ac89a7e113595750cc5d45508f93f42c47d270c34647582aa26b381ac538d219e408498e215a309162e259c8194943d3101ccef22489853827c8594a1ec2ecd702394a13e6b916448b30448bb294598ad30c510659321ae558c24c435c22c5d8499ae288ab0ab184c910b13e10b27cc310313e6584491625442c8191b2ac24c294cb1869983f8932cc71544bd))))
(br 168
(br 94
(k 0 0 0x0)
(br 72
(k 9 18 0x11b13b16444443c593ac4ed1313b49c43c8991b25435c46cab123162276629861111628999e12332421488818a88a4649497ae20c91dc255112764ea262224ed070444c544c444d310730c558eb16427698a164fa7e16608513a8882c4d748d1b12322c8f82cd2328e325250b325448d315241da5685f8499865288c9620bf35c9d0a187154c30c45a6e23e5591b32430c275131d6628568c503bb4a2164299215e17e5593a1372a62a97d2360c935c7593a5b498962a4826e5691b0ad264c30399864f8598bf2ac4e846cd308f9250ca2b91b3145585993a0618b346d3d2624dc5597e528b20572c45284d9da46c59848cc314a6282b82a93a23ea98ab23664846c628aa9862a88513a8892a8182ed1118a1444281cc9b94a2ad0308187a24e4293247c49c8c95a0bb2663152510322c5d85dab253d2525e3ad3712523e11130d3f21651c42d3323c1644fd252ac3143158d0478ab29430cc929e42a7a0ba8ca26e2acad0ab3243146571062a0647c2fd110570ed24627c558932320494891ec55324311131d688ae24e8888b31922ec58448c888ee246838ad23c4c46511114a3984c4b10553249d0eb20e40cab0999922fa5885893a8c92a1d60c53ac2c4c348c85864a1e2a69989d83b8ad35d1f0a998635c2ad4f4942fc6489b9531266289d4c5493bc56442d6311f2929893b0c5176898839753ac30cad82e689b4a5d94b1750bb48d3b13b15b55c4f97b40c4ec919033ad3709189547c8890705510b16247cbf40c42c35d233ac4ed332ac2921625d5232222ea509662551b4d40e21111744995941c2cc8d08d584126999362e24487730c4c8d317e126088976919ae13348c3d9a617e5586b93e17e8582ec650af41c8f8268ee31a5841328f8ee3f88f97e1ae2ce9990724c11f1dc7f1262ec85125091a3e18c85224c32950d)
(k 9 16 0x13b16487875a2222627c2bc758899232cd854fc0ee758af1530ab12675966b88888a991314a16e759664c48b04644455927d3f02c47593e42c8fa7e9892a04c4b1154b30b3266c0a9203ad0f10b35cb10d724c1d62c94a5f8ab13e13e0ce26e4f8989ae588c090e264ac8165372664c4a51566584f85931424a44c9db2a6040c2c0a32222529590578f212a588594c4c940c0ee328509530a1302948fa192192c08a11849b93d43c998eb1120552c4648790e2c082288983b9ae588509923eae21620ca6b8c91121a62fc558e2528388a1564126528ab17635c438c099227c4ec75a222c93109183d8ca93324a3e92f324629d61760aa649ae05d8c21f4b107916264a62a482dced19212313647c8c94f4c4189622842aa2463e9928892a77828413e35c7909997667b022acac88a0d31d632c4117e16eac8398af33c8d065ab24c84fc678389964f84d97643c32cd70bb164448389321554fc8191b2660c65da821ae32d012950d)))
(k 9 18 0x13b0568bb33c4eca515e9889f9d610b4644ed2513f47c33265a2e22e4ed0f1d60fa09f34c41cbb19627e8995e22649434d1f29444ca49173ac3ac32c47cef2929891343c9d5bc45c9fa4e40c4c427d250b345c898929d62268782953b26228e578a0a3e4044c4b149c0ee47c8196224c24c8193e17e2eca50c52cc0bf45d31058a1e1629f9074741dd2734c23e5d90f15a1f4bd13324e1228589fa2643ccf20415e93867a260679169fa3e13147d3b16d14a4c5330a55344cc8fa922761768f9172161227585889f40c42c244cf4cc87a4a47aa611d0c634c42c8f9072ec494eb1172cd3f0cb0bf1492cc474cb45c22e8e8b72a617d1f15353c47c5bd174ec47c23a8093532c2dcbb2bc8385f9d699847c8597e27c6588ca8e81956042a668e8cb1330cb4c49b2061074744cc81a3245c939d622e41c8f90f24e40c758ed24426a408408934c412667a822444f90144cc709f14144c7593311302953344d412ec87857913244112184504814cc9f92f474226a6949014a9f94f47d4d62415eb689994aa08eb4043b480a4e86841cbb14a14a2929ea022da11721e6594a1b4b114114a126368c721e43840c808b31562823190151c929551042ccad14a5790f53c60456899a024d89a8fa0854f4928524598a397e314af53c6453524410e2ec34ca9a8eb68214bb2944d4910ed14a14a9e90d405270810cf21a54c6384995aa09550bb4d5130558c50c5404af1262924284298e0a543ccb0b12f4eb0b10b10b1524930b394f1b41b50151c51c911490b1604990910a4a7a498b113d13d2c54733c1629d8cb18a29260547266408404850b31969e89997e41c929562022e29e90d24a528a9824ca3a7aa492510128e33c49a1a44d414751b))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x20000000000000000000000000200000c000000000000000000000000001, 0x4f2490000000000000000000000000000) :=
(br 120
(br 106
(br 132
(br 149
(k 8 16 0x1022ea3b8c352450d292a57129c29d5918648cbd0bd5acacb3a2942f4ab06997e2b25da3e2b2186be9360772f41165e94e17a558618772a64d869a3ec785585598e10e618bd55d4508317a27e5385d8bd50c2ea8f88fb1ea285385397aab89b13f2ae3ba3a1752922a22ed1d1dc2ec458970a917614a458eea28ab1691692f65c440aaa0894757504b94a2aca3a8a5f825452a8a1dc515755653b040aa24a4a4a2205196953ca384cac21761f54518a146a185f8831229897a17e3dd492b22928882f4a30a31dc51cad1569da2a15617e0d321c4d94e15a618ab1b42946848908b264608bd0cf2a42a4c55142ac4396717e11618a43a266384c55513b34411640a9218a548409322e25249d91214e20d4728d2d)
(k 9 15 0x11904990e8f8eb2860ab47d5711f24450c988c796b2ca28aaca3e0a32625da9a0bb47d5552423e0b69d976898a494f15a28a8989b094aaa98aa608329e4196e8987714e0a22625d88352428ca58f723c25a4097e08aa6215a2eca7106a48518831768984097eb38a798512352496a3e17e25a5145451d29c47c4788b2b43dcab0971164c84394516544ca911522648a7e5e8a188ca5e5540c54b49da3248c93a9228624650d7525e98898aa62322b224ca992a13f24cbf093a924b4a325e8f82fc2ec9893617e568b70bb48c48ca94fd130bf0934bc57c9794d26c28e9689696ea185fa7609b50c9785189d9265f84992a988a495740414611825887926ad8eb039b165da3e20215226cbb14d2aa56a26b398e1554a42aa5fa7614759c50c538bf12a5e95514d2ce96850c5197e54d3b4c428c812fa554a6a624bc93959246a4853c8f0979474b4a7096aca55ca493b0a72f54313b08110e9697e8c82ce94a9a13f5945ea620ad13a2c856a86102988b790696a260538bf31c5baaa22648c554bf2ec14a2924897e48ca592616e558a4856a5aba84fd8b15314c31ca9a868ea3e68850c9693613150c8f0a4ab620cb289897a09b5149895b4b413698a865f810eb390610ea584b5752fc2ac5b8e64bca1a3e0a54c4a284385b8ee26c98a5e15294852cb70b72ed1f03a96e2942943acb72ec21c1d4b713a10616c892b52d44d17))
(br 97
(k 9 15 0x3b90e489131131b49689d95908144c9ea8a43c0ee2252721e51c2f9460a32744b4ad2fc2320a3464b51362b48108108a902568bc96aa4929024cad4a4509112ae1dcac8e214a23c4d8bf10222a5a8d2908568a11192dc528990bf0a113217ea4a5a2d28e8a48bf4c42942fd494842d45f8bb11e3141dcad0852644c49d4648112b1492fc899211190bf474988a5a924853b0a4a424a4a105697e1021b5131494841b52b4b48b45c4b4438908bb15a9e8a3042a7a484242808bb5245248e92146448451a624d81749709928c4389e851a920ee9782e90e16a4b5210974449b4ac9fa525690112255d4b08ea9614a96a2e28a26259d4b04d88e8bb0e27e55c4fd4b4840ee8ea4609b55c9d8874ad131131215645648c850a924d44ac608b515a9e8ba09b2ec57c5d91e27a0e6384850717e28641c990830ee4844b89917e28d2b0772624f44f50708318a07f25cb50bb2ac6952420c264bf0478931c45f899145285074a41325089495a8981c44c95a15a5f88b11e07508b1fc712ac10217e3a8692d44c92e0bb2563b89891e51a325e85187f1312564f44f53b0c11428884e89e89d2ac51a92122568b22224d4969210a113aa4826c4196a2941d4ab4ac4bc9593d13544490ad23489685fa3a2ae4b44f53b25e48c4f4a1a2a4988e9154d42ae8e8fe25a2149d26428c1d52b1361422b4558a51c455c7f0519424e887982096256ac85692626a9d8a52464ca5203a8e255823cb50fa0b2499321320812d49305911e3f95a16a16a3e89915a5189a88f099102b6899851a5a4d56712d4c49d4642a22d28e8a684ea5a1f5192044b46d13b4a49e84f5190ab0a355d1d2522525084188ca8e4752d5c42842d4670a120c2565f92f0514f4ad25224549224ef)
(br 117
(k 9 19 0x15307350c418988a193143c23e68a3a6089a89328e6887711616a524489de43a7a1290c1474872a424cad24210f0875549e9de106908911292425498a14523a94845ad2152498688a10d20a620ca921c20c9908328ea4834899254bd1230a918a2d4931211cc21c524730a92d25253d2f44849b029a8e474878f6588162909162b42c52d15112929c898770b092947498a5a5e86884bc89131464ef08352420d352d410f21cb509951c22494947344488ad12a2c49d28c1115c429c9889fa3e8e94711f14e23cd122e5a822c5089126220cad05d246348a92525e8338a390e4bc29c4d88f2c4c12ac18c48cab11921c4a429d591d40b22ea8aae222c989552442aa55d3d0fa09529d6704a94e9884d88b08b29d430a5ace2243a88b44c64c9d96747d1d064c9515b54ca704592164c5848f849b1622d233bc4c53312d50d4731c4745689a84f5292f42a496887ab690828cbd0bd4854329c1368e91721e8c8a584844726245c9b12d262aa88c95a23a91a26112554465812522944a5592622d20eaac88951c252464470a31592ae9e8a1ace2c828c475844a55513b4c44d8aba268e846c5193b0a31cca9ab648c4a58b0bd2222984495727622d4343cef2dc26627aa78b3a42538a793612648c53c8311e8c8439291362f417ab393f20c31c8f08728e15d49276a18c995905e90691853a8631c978c9ace45c50d2147c2be59c9fa862ce55859d8315925451496a4228e9e9060832429995f27649a0e024c5b5f42ba7e0b68b85282f92657d671670be1998711f25a2f4471430811a210e5485717a9f8b393f45c830932ae9181dd2307745cb744cbb)
(br 137
(k 9 19 0xa90a124c5684394a2d87f0cc498870aa498ee11c15a4d91e1522b8252508bd152498a60a515a8091d16d4b0a51070b6498ad18c16c7309594a2964b4ad1192f48b0509164752304d93a12644421d2d2424587f1112445e88883a90124c24c29911244b509488921c27aa1a325684ec888932c47b049a021268e8910911eca52fc1d44d88b20c2fc478688bd1ec0ad24d2948457c9083d9a22765f88c8ab9265e8ee4ac12d2f4770beb384752d11663927127132344488a915a2425a83e97a4bc2745884887d2f56712d15a2444583aa4e638c61de25a528a585b2b43155904595a3bc52c5b24c2b45e9061228885653b0ad4b44bc5b063a5a2f493a9620c8121c4a4548c50a52fc5728c10e9585885188714a958b589114a8b852a425f9a61024b447cd117a22e908a9081242528a991f17a14a90a621361212a419d3b0ad0f74c4d108b31c2d09b09b122252569a222c31c950ad08126d211d41f422c771521ccbd24c5642a84183313b2a62d88b0d118e5f85524c2a4a517918e164518ac852a5a535212d24745a4891594545148e844a5a5944b434d3b2aea6a324089089fa5a4f51121c21c5688c8b11124985696a18e1124389128c24c2046890e2328b93a0c544431c930ee4c49b0fc274274ac8d213b4c44ec8112110e459521462a43ea522b97611226244490906152345290bf16945c15241a528e82a931404564152969112324f42a5292424182c8a30a914a254831a68e8474bf22c20c518d340450c484968d3083464810aa12a2942a88e5d90e068a52528b113a24c20ca111717a274d31cc4748b8bf08920c909551550c52424c501089474851192623b8948c524c475110832844b4988aba8626244450ac60ef4a498aaaa59360d30ef24c1cc8b4a49881b483116548509362861cc2f8989368c8a52b4b7)
(br 142
(k 9 16 0x9e8548a75a48f8a18a2a3ebc84997e3160ee8f88fa563bc0fe5f8b12b42fca70bf20c2fc51a864c82f29d82a49315628d1f5c44ed610ef2aeb49120ee2ce28c698698a31d51f1162861568f9264455909913b0bf3120895553b2b255c94a562768088e08b1de9681c4ef24c2fc5b906a182a4ef14e2fc94a622a2564264950951a2448ac8b12a42a42fcd14a51f29453c2653d2560bd4f434cbf2322ae224252a984b4a32f49dace958969de2385e89d9470ab2dd3b4f4a78bd3bc0e65383b946b386084083a9de5e90617a34c20cab4ac1a6538449261265597e2c82a41cc8b08b46420ca32f408c1645a97a4982fd2b0bf644264449de96816a464932fc5d8a34ed430bf15a2a4532d418e299de16a5383b82f4471de1dd2d28c18e2dcef0ee1125f8b616e0a72dca912a4ac8b8548a32f483041a5a3d854ca70ad28c7304487520c398930608bd20c3a8bf0b714d630bf4ec25444aa212d3bca32ac58ca18a31260892548b8a915318958d6720c12aa18832fcbb47c870b113b0772f4a31572ac1564a85e87728c204b147c08928cb51192c42d48314c5a494811a324c4304464bb2542b29584acbd1114fd1926245828d1f31c4c52129c08c97a4988c916538458a728d43098afe264aa898ace53c44898a5209310228a5a94714553c50d3546424c464a3162b497a1620ea14e58a320ea4c9590974a418c8910a95828d2b14f16aaca223164a49d8588a631614d6325612a418449560bd544a311734c2f2a9a868f97e16a2422543dcbd0532c4ab13b1191562992b08950c8897e0912fc638f60ab2d45f906058862225512522567b9460ab22228c4897e459de3e84cc53c4cd2b59c470fa0812dc43a86121252a19260fa24cef07b8694c42948904cb2212a398b112b225190d12624ac3129595928626631d1959c31c8911c2fc948b118922454aaa968a1824d434fcba9511ee1324c4a1a5ac08779194449b)
(k 9 16 0x9a92909492d50cef068a522b688a0e2222aa948a8ab650c90a3e1514b4544991525a42c254a42444344322a8a6a94a562a645caa8a920d650a12b45545f8ad16b455490aa89ea86534932ec29aa4a020c5554a89154ac18e568af8bf2ecac8778b2a7e45d63081152312a48ab0f75652b4b415a2754915919e8f8a10345594eca692613a142acad2292454ab17a18a18a2b85d8a31ec67877a7a18c554a691f2764985653d2ac28c9e97a5488f843c8ba6a4ad6905e97ec487ba9a12b4ec2ad1f5644cc17e8d8539764ad35202a48ac94945469244564a68aca422ea4a850818485142aa94d4a42764781dd3547c5d84291f20c3144ea5626ca905d92b2a52d29531119069524525212522841025d952102958c282a69aab2968c49321594b44b477935584a90a7a421528faf223e4850109518a4ad3110f2564ed69077a6a0a122c38a4227e12b41d3511f6149698e17623c21c8311254a52528528549a131205d5a4314595692024a8a48b4aca5f895a7a0612fd891a4314f74c491514404404b18a609697e14e9091154c678c74ac0ea2b2408ad1dc4ac8f88f8fa5382991e5184784d55328e23e958a6146569560bf2ca8088f05e895222224bf14f1ee224a74ac25a405450a94848895541cd310123e23e25280ab6202318224a34ac4ac5390724645814e9588f22e338bf15a6994a051a6a34d4908f8d32769a869aca525590c4a6a5255513551411e558a70558d25f8ac84e8c55248b0d31565485f85497a51a620a34f4ac9312568a89a88a955146a4a224884f5010a6a9298845a422ca2625684294540452451942a984a55322e2b24f54922ab1880aae0a683aab2958ad28c5249887554d2d0914442b2989492522564c5012424453326d27))))))
(br 103
(br 97
(br 113
(k 8 16 0x671014842245081dc349ca09720450a425245d0a111e1424f8d65a82844649893e0d64c96aa584286b204488990e62243b96a1fc4da5e21c4e8a48a091d4842744f91d4d422c4393209f18a959352428897213521c52c8308316743c2152112148c262388b92923154b27c2964f91e20406b58c8312127c22c871430a2a4245833a7a8794214b1ac2848716522a4c8919114f4912f41cc11c7f0be1dc4349b29424e8090f0aca024d45250f23a4b517149048a929e9432764b4e513d11d244bd033942116524ab92e21c9184b9569584ece517a22c99091087916958e5444b1)
(br 131
(k 8 14 0x13b4d428d2d2664b55b29255ca096717d292af850852ace558ea4549093512121a4b4a509094926a4596228c4f4ba8659494d496956ac85a8910969061d291916106292bdaea0852dec08ad96b4b4a489134d4512d2b61d255a7695825aa2915276958b392b31c2b2a2a2e28a4ad0d1672663a45655728612b2aca1a769a8a293512b2869691b484bb0284a295125a958a522c0e90ee5286d11a34c5aa8a9084d55125a514a4896a424f89392d034a42a298e8089494522a44427d5b0a31164f45d462a5a2928a8b3a8a10e4449e85f53d4545249ea5a28cbd4ac4cc3a441a462b65152b43414a5952d0bd514c7034c812c44cc8345d63)
(k 9 16 0xa588bac64f480893a1a21a4f5710ac9291628091109f20d210809624b48889913a27e529ca08c86611d6712e27eab8a5a2e48c0870974f4b51769f88b09745c4fcab90d2ce45ca113a08bac274957294830a110e1ca5189914a6386384b843ca531d2108b2b2a48638da17655c9092d13131c811172925c49faca0a52148b9ca117214508d925a2be25cc74349b50c4b416240a2e12f1fcc710e21e4588a8508ba25a5285292d22a4088712d18e238348a525a72b220a125c438c714d12d5148122412e9f92f0c757c93a1a14a21c5088b27c58cb595b2de0ae1762f48705f485570870974fc0ce458bd4f421c4cd2155c21c9088eb382397b12156cb195710e59d2722e15b444b38b5b1e24ea497f2de24e1ab25c6cace9f82942f44b25c5d82f8aeab9d241863859c9f43c31ca30c710f21ca110f1fc14631d5f10e238b18c71464d819c6391143c8b92722c45c2cebda4e12f27c338408e52156312728c2844093531cab08b0a2a2e26a939421fc5aca310e698238508ce17a8b88700f90e15d571572ac831ac2deaf82949712122a4cc96abe638aface27a5098e3a4331492229792e20c438d304ba760b134ccda2233628a69ab22faaf8a299b2956708748d3f0b116f1ca4243e95925c1fc12c2192e4249192d29448c4849725a4f84189b2ec5f4a691d2b24f55f55c162508588454b16045246312f2949714d20d171dd2b0991d24f49088887291a2644088688f12715c4ac87274a30ee1461029084749108310e4c84c91e03491d4f45d05d4bc14c8725c1c44489928ce52d44ec10e518518fa3881f52b2041dc9708714623cb5096a7a1061fc438a34ac8c87493d1dc991190994f4519225e820c4fca1833ace4b53d2f44f4438e905f28d2b13f2029087492110e4f94204392223cbd2c4cb)))
(br 132
(k 9 15 0xa2ab61ca17a4748894e2b649c834f4314ad8a540448c4756746428c4a491ab6295310889311d221c6989894648ca723c1ca508d122251a625e91124e1a29d8408e534c52498a4647858d3123a4bc918ee1d228ca4aa60bd4f4988749425244f51129d4f0911412225c8ab0b9294518629522b222227a5093b28c9198e2762c2969492225d8b18a10888814ec59c4b24e518a789f09724e519060c622c4ec971dc4bc584f71d228c2a45190e5d89793d29cbd4ac4b4344548e518a1422643a8a91021cc24e2887d244bd28c1ca5d88e9a221e5488898a25e3a4132488a94f428c28c5ac8317425c48a222052b2f563055d3f3a4156748874ac4ad3148ccb0b723213a29c548a14ac31c5c8ab0729322a4b70c516e4691d12b4453d0d11522ac1fc9896ea584ecc718a1ca5b94671821ce5159087146524e55942645184ca9696853cb3aca524aca5e2b214e1cc2ed234bca5a8a0529ca4acb6a824c4a49590e50b29529f9590e54bc95957514e90c51d20b7394a29321ca8e862ab29e85c89914109e922b2847a8a5e85e8d14742a55910125656472843a3a52aea25631cac8628bd4f4252505652925b4e54451f)
(br 92
(k 9 19 0x52c71886886a5a4649a81552138d590ab4ec3dd330a729e9884342954526a2f4989d22627b8454f73442f48f92d2229e88702988322c5248693129c4c4868a926c22e989c64fac614128a4d48f93d0754c56324448c3124c52329c4b84b9c609a84f9627191125c6b04d4e314f48c8b2662d851421d2322c38c9718c12d57c3315925c2983fa222beb183a4b114a21a888c60b110d294ab92d57d4326c25d4d2824d91108b49c98888a2a4d426c564a0853897214a50a1a9e5e845a229093d0971ac4382344349694a4d9ee4184bca71622645acbd05894e458484a729421a53a2225a4444b90e6984c92f10616a1d43910a1a44349a89aa2a46855ce91ee9184583aa6a5884f89113522c4348509f2d5110458e920ca52ad2b09703591612e2948347c44425c5590648c3ba561a227c26a88888a5650c21c514489d2b28a188347c8b1190874ac98898a429694e27e08b1dc468b10a92ac514970a929c4f48314a8f84449712729ca788725a1ee9da56698998188f70a90f7435651572625290a14f4c43444c44294a958aca1a6c8958215334351106b042a62959434b49b13f16248411658a5a276438c29432b29e84b521276428a19312b229e43aca2ce256a7a220d610e4b8b11568f9c68e8918a1906121262a291d12b2469a89e850a6aa194e1594844f5112622628e9362b245456422d2153455ca48a8a8a4453513d49c8e8508bd4c4e304653513551421d2322d1f43c21c1dc438989ee0e29094a1a426ab090d23e4689589193e20ca18529368e8b112326a21c5651d1351354acb10830d941ca553429a4749894a4349a88a96274855d0d13e26a83827d574ac47cc7444bb)
(br 142
(k 9 17 0x28c698a79563183892e1cc344a332c32c770851a2254ab32c458a317a2ec8305899647c5a94e17a1063581a28f92b1ac950831dc25c254ab13127c2644b90624e5184ba866584c88f9d253a6a06596a18e8f8b15645e9c62621d2958e305894ea1853a3e9188f85a9062563582ad6724e16a4b9962567189593529d11032d3d1ac22c4b45e9c62b21a28094f32d6705d8aa1c64b86b4ac2545d8bd1622dc638a90cb28c25a2f4a722c26a5e9c6a18458cb25628c25650c952ec20cb70850851dca93a42d42465391625c3587b2a60cb2f42f4b11cc254364772ec2f4830b712e718549468f90e1a210d364b71760749334ad1109755c1ad2d2862426c9620e532c6c92d0da12d31c850ca54936054a56136a191951498868aa225658832c689561525d84ac8ba8a0da8a8951525884acd90a912221c4a99612e254174a347c53c71854a56364852d559051957286588cb0689564c8bb04ad1512a28c8c9322325897a14e2ac2accb0b12ece91192d41a63b88f96225a2c4cb0b129ca94d431c47cab94e1891525d8d908720c55ca726295829c43a3e2ae14ea793f2be9593132c10e5d88b08b146538c750c2d45e8b138d230b119626c3644b9461165585e848a7e5389589b2ec21aac8ac94d2a28c96a888fa0a78432ec318974ac29e25c4aa860d92f4a31560773a44488b92b364bb05583f94695848a625a81453a4b7176458890893942f4870892624aa3e41847c8b0950cec581cc890853a5432564cc4ac5e844a5a318749060e92c4d329c43416e9089f18e344d90d915253c850b10d931d2b0e94441b2958a907296e2a422c398a910e638b10a9255434b49b022c8712e4c8891461125889591f1469493138ca5)
(br 147
(k 9 16 0x53d6316229c5488da922d4e50d359c41a0e0e541c5ec3188b18e7194f08332d3d0c719622cac8a347c1168f88f9c68783185390f38c222314a734c6585a90621e51a5616223e5b8e31061b2518cb0e331c5aa0212922234438c639325588b13a0814cc4198a28c4a4215010e54b4988204a120c6c8b2a1e444b7083a5a4c44c4878e52029484b559264a914509d1caab8394e32a628d2d1153642b2968564e35142751512d535490b1a0e1464cd2b444b126c18aa49611b21624ace90750a32f53103a4e52b2838c727e1492c45aa5617526aa48a497a98a9a26217a2629a90758c264e55942f487a8a1464d53d0d916a27a4ac990ab25688874895a22538364524e918ca99232c438ca497a15651a2a1321329a8c516a09956434d352c5012441468f8989c612d09a97a8f90721a1465a906b1853d4d26a4886988f08341c262419364f84188f9a641c41cab08326c47c2a52d21a4a4e33940c628c639362224b4558e914536428cbd20c20cd30a318e2ac5f10f1064c4559c62424349693510a4444c94e9584184193612d4d44b4d928c10a5b82a4b74b45a8969624ece3404a5)
(k 9 17 0x15215262810a5489531c1428a97625220cc5204204b70ea0c52a40ee19640838a3e8c9491420d62ecd914e06a548549d210632c5d4d4292a68d224624627c71a5e52c17452d49284296359520ba05d10a548d24653d1465e9229889a8e30e329a8092d12d156478558e314626a94a0e0be38c9092d0ee95847cbb0bb4b44b48f9ca25e3dd2b21e08f2f44ac74b0a1d272a5207294162417674a1a4485894140422496901242bc841863a4210a3a42852122c16ca10e2418a711e38cbd08d0e220d35083097a3e3a49d9121164d9ca9489a8959010bb20274a1a16290850a522429d82c4694b5591544b42b290a3e29a5652b1652b2a1874a6a0ab9064ec2fa5611e21e398438458733a48318934d1f1332864d8698749062562422f4831365d84193e83a5209b27c2dce511f0ee26cbb0670e609e458b520d0d20429ca78558c49068f822ce5202a183b8589360b129cd327695820c21ce54a4869c64b81769492341c41d211290e9143484bb47c1063a49097625c484ab1211062ec9b12d4d52b0b7041a8641c3a52b083256b097629e558908b726d013654514508fa8a9794b24229e11e8f8319331dc1dca59c62ca4d95211f28ca285088123e97a5212b1dc3dc8f080a5a4d8b38a11a21065e92b4a431c86af2a684ac484691c69689094211e38d3b1211468f9295642424d84d88098e22e26cbb08328c26c8f50c09520c9797628c4b49b4ac26aba8ba8ee20d1f3641524d51f0d923e2769a89b4ac26c8f96e12b246458a32f4e94c4a5))))))
(br 94
(br 117
(br 170
(br 150
(k 7 10 0x28414a389162ec419420fa3445094609f28c850888fa2fcb14a445424d290851ac474568c20ee2fd5111d126458b12642220ea545891322c48b08b1624f851d6514e4d4888bf20cb90a503a92a21c12c9a9065185696e07d28c5285692a2c4bb0591722b4588458e21464a93e0e20923e873264d9)
(k 9 19 0x2962968e93122a23a4c54511d077a5e8a9b22ce22e71a4e22e21e7784bd6922e5c54514b4d493a5214345438d3113147c16e71a4e22a12e2442449f2e410a9091f1414c4d90833a4550338a3a426c8a91328eaea25250c9885b94a28cd90d921c4c4b50713a41b28892a07d164748b125c25cb911122a4c9de14623a58474a6686813238c930e25a85aa5e9a81f4a31262b45d89f5242520974a4a107136425c7d12a77874a1a2524548e91f11d4343bc972642647492f4d438c6883e9112fc56a923382543bc9893e294d91492c40ee8894207f38c29cd14a42224a8ad14e27a2b4389260e2419d2252524970970ea222509352e4555446aca1a9e51c8eb0266474a7a2f694a4214154d1727630e9a81b228a4244d310a51992ea3a8b895a25224d4547c23e16ea194748429e909474c49aade2524d44753b262b482fc41b3210ab488984181f97e0ae53841a265188392930c29c56d2938d870a91722657549c4449489e9d216b28d1f262262222a3851a3e514e311d50d0f14715b27a9393b13553ca19135448b1311312cac489929a132998b12e20a516e89887162a084fa5e2ca1c698a2e25e9a8a08a1a6a8f82c4a90a908b3644d0a95c4294b91413a5210b12e29e8b88b11d2116a893d04c97e2dc4c49f3641b25f8ad0854f4589528e84c86b1762842ec9f18e2dc538418e654c2e42e51309f3648b11324c2fc41c830a51427798688a7e1162843a4a512a14e14e2a5210a721c0da214a71167489520c4c477853a8641d5f09315f3bca788323e14e51d43094ab614c4aa0e4b8988a1874a424a49894e878a993328638c4a96e1064cc264489c654c2ca8e90d0870ea9a8a390626a2e91610e11641ad61c61064c8972a68884b8b115a6183f8a393f10e4194a12e22cb71072d649c38d4f27657ca3825c5354c51c5b91620c7b2fd1b))
(br 142
(k 9 18 0x51c4a46b38c1b2534e34844a8a91d2151594ba93f12a4d44a4b52fc2d451ca31d2254ef0e912ca98a50972d4bf2ae28c2fd4718e13122cb70b728e4d46b16512126a7490915f4a4a88b0aae53842457cbf2a2c88518a7344a38b70d91465a868a46123544645091453a41cd412b4424918e9584ef0b728e24652c990d94fc949c6a185f8a19de29c20c5f8a194e3493105949aace2d46b098aca5f8428b521248d432a44c455d434a424ca19651de4d4328538d61c43b85ac8894759c830b12fce94f45840ee4c8a313f3a45494e1326889893326a5045d54516b28ea1845a7e0a30fe4c897116a886c8ea5f8418a28ee1b22a49f891135264bf151254519de0b3a6a504991512d29f8b392714b4d4d91470bf24234a621b2a19c686838d6925a1c61c6434bf18e24c4b4a3246a5943169296a285a54725a42459d4514b4a565060c9e8ad29c5d90621250ca30a364c498a1a46ab85f85fa8622c4b8bb1292465583444517e2b4a31292124993d5451f13f0b71169e8c10b51991995856512d454589320b2a5a45499262c48af9170bf47cab93d16e9485289693128c4585193124c4b84b93f2fc2622aea195a5b9b21160ad2dd3f3a513)
(br 135
(k 7 13 0x2a25b47d2ce519692d659ca3851aae29e90a3e23612a388c10e34bd3114b242a183a4608a98e353c55d1f4a429677a6a50c52c748b3a5e2a2a1871895305311311de47d095142a2718ef0990ce0ce71a9e2d2545434544a474827d21146988908e350c3bca78eea684c551050a922a274a224a44849a97f1310833a450a524448b14929e56cb39532a28d8508b6a525149898229a524889534253d)
(br 163
(k 9 19 0xa30918a347c4b89f1864cc8303584349e89715649b2654d6713d14c28c29a46098ace3a53327a418594aba4620d1f08691607d2ac4b92652c54ca3106ad8a98a324613522d2110659c25cc750ca708b12242420c4b448498a1a4585056718c4548698ea193f020d1b18e1569f92d435330558a311625d0d0c5ace9e89893d56c4354330c0ea4345308b242a1812e6c8eac5829922a997e22a22aba94921a4c575182545351494f4a593f27644445d330a493e0bf264a4a1a4f52d111262978a1a3e282524535311315148a8baa5a10653ca1a7a919de0419d22fd1b1492828a93b1414f45045053d26a27aa688694f13eb08a094d5252111529a4d51123e1b2282c49810852e490850a9296a0e1754b4b2849d314d4839430b90a34c51f13525aa4891898a3ea28be94d16525aa09352e25253d05c5754f4a08988a94d44f54514f53424641ac212aa48a293525a5249f48414a8f89094b4f496a2209397e4c8d90bf2a496848a9223e2929394b06caea9192d25420c4586ca5a5185347507527d21434e3)
(k 9 18 0x54c46d1515322e9684caa252446c2e52d12229445d1f115424748a9a622621d2a9a8aa083a5454842d68a94914947c988e94f44c422cba951182a28a5212be816e719134c43a5450d91d29086c94a2429e8a19131311d5095342268882c4990754246c9494b42c42ea839b290859451a4e44c4cd510d94b444c96a8227e505214342664b4b48a6ada8396516d44d29089ac212944cd129e25a53a6224e0b657d3b24229e899334541062144c9611654c450447ca52ca6c9494b42a4a48e94f43a429474949262a692d48425452a1228610e16e5f82652d44d412425442e53d18f26250cb2a928a95abf8a9829a7626227a539214fc2ac2ac534cc8f853a8615f12227c4744c53c44cbba7e27e8f84b48750c44c9f92145c830c314e27e27e908a8a6648c8f9060ee4cc2c2a28544835341dd654fc27e5b841a0ea795f44c31c5b90710624244c7723e29c5366c57cab9673651321a4f44ed0708750c21d1f1675244cc8f92d28625a4a50719c27a7494e07744c16ea89de2ce2ce3ba5a20c4b49da0e0afa264f4a49074b41dd2316747d5710c0ca948752224349e8a2a5a254c113b25e47c918918ee20c29d4308715f45d134258d2ec0554b49514912d3645489e9d2a28226a28c2848a48d9113425151151154bc8f94b0b397e0ab454ef28647c2550d46c89886889a2a2a8869164fc8492215129a8490d27a4a41a2489b23a84cd4f02dd3548c9988aa5e4b43a4689454a4ef1151234349492110d4b49f9c624625e8484c8d64a44a4a106b1454a44716712e418848ee2525481dd453a51327c4544fcaba3e43421d430ef23eb3855d2922a48c9083ba3ea783a52309550c4189194623e4384f53f484a70a88ee57c59c8715710e15d8712931c1d2918952dd132ed71)))))
(br 97
(br 131
(k 9 17 0x8c83a4a3a6a2fcaaa7e252888aa92927a13d51d354541ac749611464f4aa8455472aa5f8974cc294aa93511951c364bb0a327d2d0c39154449e92d2822f65a5351154a52b0a48c1242228458ca21452891a6648c8c9621d2a188312d1a622ca1a422929e9760d363491090b1a4f89682952d2f652469a52aa87485cace5044348cada5549e8908c127ab084653522ab4a8e1762929085f9b21212b4484a112127c6b0a69b25f49a8c5252748b5a7a1420918ce239161165f822c6725c25c7712258a56a282854914a0a31d21d29f93e15a4d5495fc488c38a4a42252a28b12ea4f456c419d211628ab38afa7e5faaa1161464f88727611621d6b0e92ce4f46712157c4f52d1352fc2ac2fd2125aa0a569384f4b3a522945c8e91652ae53457d2d27a5d83bc8ba5a4f57f0bb25a46456a7e22213f36445a4211645d29042b062652d554116748a6a224f4968991612aa6c8a282fd4522c9ea5295a2625a23299915167049a52a29152221069692321c2824a53b1412c23a89491625a295672fc24e888528a34b5750b523225aa28a09492228a8888aa92b5ac499234a4b11272662aa525291295b44cd6528a2668c89f8a4a4e14299899aca869d22ca2ce9485f424d6b4a53f2561064cd111491268a894a862525aca4a5a25227e49894949594bf4f563)
(br 95
(br 163
(k 8 14 0x4f41462ca22292969190d922a988958a309e9323f84554923c4ac9711623859d191714f498a1eb38e927e554464a4a7a0d62c641a6225a5249793d62c7189aab6b289093522a0ea14a9a96531243d3112744451462474a6a25c88a3213f264528ad9460b24b88b4ad7b08b94a25a518ad50c4442991e18c85047ad2358a51261224c82949908f14a5591b1fc2ac8b04c88e2443a88b11d15ca30a2a5607f474989452e2b388b25d0d0ab0ab1fc5248c9220ae5183f8a34ac4b9963125243484b89928a4f45191146447498aea1432ea4444292e21a4c9b20fa264594a514624c19d3b3a4b5)
(k 9 18 0xea09725c88ade959632ca256bd84bae228a8684ac754d5870910ce2b44baee25615127a4552b24212b63d1d25ca497757c4249682a893132438bbabe19cef17109155421c529060ee5682445681646b0b515c2d44326487156295870d90434ac418a512214a2626c8ea2e41d29591d2c450cb1aee4ba7e0c614322c871433bc22d2b43c1dc12c4447726a096528ab4ac2ac870770b1ae24ac971564184647713f4ac88858cb2a324ac87212488b28b2b1e28ab58a52b408d9263babe21cb285945a90e25caf8a54fd1d05b0c625c595430854c412ea29554ad0f0ad25643c2362ac8716326297a6a0fe21e2443a92e23ca509592e4bc8d94b5ac470629552ca165464a4a6a4884891e222428478912b44743292e0832049a891097444b504a53521a474475112d4514ad06b214990848fe0964889491e2ac4194a33ace2561561569a96b0ab4449111e2d4244ad16b2824848993d2f659c86895a921d42ad3528c2d69589fa2259c9a888a1a26a5953d26420c57ca0a5644c948b2a62424a549c2b40d65692215a5547f055b1e458459622d42525a9320964b845422d652b41749110a25c8688c8e911b264b524c23ab288e9435049090925a1451fc47897165215292941fc25cb109922c1b4264b10e24882649310624456ca192e5a849894932528245630e2294ab4d517))
(br 113
(k 9 19 0x2c6878b94d49d9414ac8e92d28e15a4b5430ab04c9295149f0834b5190b949c49c8684f9324a477886929262a489684c89112635843c9690e0b2a3872aae4fa3221e2e2ab93f50d4b055ace50c2e4ad0ab088a922225ca96364498b510d2642e4ad1ad7505091125aa48509114a451d190a12324a4a196a2524980d65a8ce11e2849307f116a193228e50c498992321429690e10e4b4b91491230d69489697256a7a0fa122358a111104449110d514672623e88d10a0ce3f93e1cc52c7703389e16c3587719752c9316b28e52c59d0f2462c6bb8b195649c4d49e929514874bc1166381291f48b07d1fc3ba8a28a428959421474ad1d16b4c49f1291452624f91e13e3644096a1161ca4784293e28a508b508b1fcab119252498a1840a920e2285292b52104788b08b11e6c94a1b24989184194a5c824c8ba5223cad04f98e252458b5122508a88b510a2964888b4641069583ea4e22c55d1725e2969f89793d1575444593f24e919328989188e9264441acab12917214b2b46b091314156338fa0a29554a4670ee5091622e51c514912aa1168787323c07d5148f07d11e458478651292b43e90e6084f4a289123c3b8a12d4b1)
(br 119
(k 9 18 0x4549192f2124741724c83a4832d424ca325a2ad3d14d27a544aa9572ce8988e8a31722c54312d08d14939529058a928a8968418874a45051544c24664543474524295292664b55514328e2524985ca2a5244a5091474b53d2b42144884247713d2266383b8cecb89f4c40a31449691712d4f421d432e4444919151715154912f28626289824d2f45c4452d1434750908493545c86898a4626a8884fa3a7484d55111d22e358518c2146968a88434611dc9e9260ee15aa88a1454995843a41f4470fa244b107d3145152d1630863587309690961c3992350c8716b14328ab785448494311c5252351c418a1a1e3f83e92d286ab827ce927a51c438ae2be10e9190f1063387481f55761c9f92f15757c918ee0870a11ac51a5e08e8984ca7a6382446b09610e2444711315c338558ad1fc30e1fc471dc878749068ba562261351dca312307728c3e88309921c1f4ab1fc4541fd3d2442ac23ca32ec1dc5d82e8ce45c1d44d496ace4393e1222962ac8f0a326423c830670fa5a84d4770ce16a8b93e3584387711e0ee5184795a4981f51507d4d44548f08f067245452c519)
(br 101
(k 8 19 0x24cb3a2647a525184cace4fc4b8469561d2588479221321067494212e132518911dc3a44fd291a4286348a1a522522c4930772656912906d28448c6952420c444509221ca558488ea265094f43a49f1212121134249f1352ac2264f93226a13250ca39ca518394969474f54909f1321323f8558d218424ca118a74ac210e12444c591130a09229e8a31491fd0908a9224c95a09f1d22643a8fa1d21c4ab1090fe24e749060e52523887525a424a30989431fcad03f8971225188310e2b41d49f1dc4a4899092840e2518570a31cc3384b906146244338e927cc50a11462443f8748a12acb14ac4b45dd3b26650c25d2b09312e31425c75048aee58a7e10e4249887f13e25d2f21e27e1321221c44192618a4f8ee0ee478c58c54b427c9709f87121c47a86ab821d3f1320ce4884394611e4987f14325c11e428991224849f51d19)
(br 137
(k 9 15 0xaf9464fc2c463aae10e4aca10c71fc0feab8509264f81b22047d5f4498b7a224b808e9592e0852664f89715c279670959421264c8a508892e3149f09f09f21c574fc2cab081752b5f43643951924c4648145c14a9589587527c9ea4e41859c7f0bb17f1262992321cad0470fe0fa24c2be95896a4e161444aba7e11649afe1322044ac40942238968568ba204a184f8ad14d1956f0ad24d6721c0ad5f5650ba2d416a2e93e15a2047f45c2842be9593e2b82854b17214b204ad03e9022398e3584f44b8ca12e63848d3d49c20c6395f24625a9395a0a590220cad1268b8ab9110c72b44b863a7a298638b38c727eab8970568e520420c9345d1923c1c4509091b2232232568b11422644fca89b214545d09204132c8a5a5c4b294d23ab085147d5b44bc3eab621aa0893a624f431c939574b5230811b22623486ca422c227e22d312425c8364e950436499117191514a0a121723652d2942faa894b2761cab083eaaa2c2a093d0a113e1b252a5a27a4b52f4443949795105525a544d902a90224438a321ca1ca59ce91b23f8218e510648c990a11324648b0bb1423950924c77)
(k 9 17 0xfe2ce0974fca3839ace9e84ca2e5a84b84ba7a45c14c872843a4a509e91719c9088b89121cad0a58c72469f84b88b12312e4c53f13d10f4845689197d464c757c4fc31cbe9654655713d242a3821221c63926252b59474f4868a590f1452caaf8b592e21a3945aa8e8cace0b14649093145c8f0849421421f4991461222647f1351675ac3a5171292d628c96aae4f850856916408488a351c0bc5ac4089f16213e74afe116b385a90922a0b51224f8a311609650ad614222c81091314470a18459822396751d5f07f0fa15a46857099922338871460fa1fc4893e13f21c4d49f2e4304468810474545189a9225095614719c9383f88b45c2b82e85087e438a334c0d63388728e246a192d0b185a8e61d46989118a2ec870438ea4b8d91431fd6704b95710e49d9710f28e49c4701f92e21c93ace90849c7f16706749c23aa207f49c8b0a894a2b84c90e10e2a293884a2e4f89884722e3144cc570c21fc970b51760aa4386112e509d24185883e88b2841465681f4a3244468519321fc234bb0670fa4b9022ce0a13a445c875f48317d14212e58825c8113e9093d12c2ae2a2ab95b2cea2b0e3e8a889792eb7828c7d49c604162268bb1d25558745c2645089f27a418b39a610e27c61ca34b53512705188b12eaf9573a428c28c8b90925caface1ca22c3652d4842827491729a418238974bca510930e27c4188711d12e2e28493b04b1f5570e92ce9389396f12759cd316f0fa97a222be05daa24847d07d5148492d55c2c6978b156c58c870e92a25056f07318e10eab93d13d20c31c8b4fd231dd2b)))))))
(br 92
(br 113
(br 136
(k 7 11 0x21c5b8ab09127c34c7309aa3e23ea388face51c8718e10e8f8a72ce9591947455495a4e11f47455ca59275544654d0c70a0906518939160e642a5a898a883e9462a228c4897e0a610e41ac60fe2aa28c8722c146a88439164f85185f8aa2145548b29c5244bca746d4f)
(k 9 16 0x1ad2d2564c49f08b2c4698264871225f8b390f13d53cab94627e4845953111d4b49594e2a250c62450d6159428c6385193e29c214bf1169885f8fe29c5590a31c1fc870e613e21c8b0c712d21c939468e83f93111610e968518e6a094a14613e9093b25e49c0a712ca306b14a4f8ab4c42c451a32be85355528a13e13e518638d6146538aa97e9882a4a78bf484b2a7a26213d2aa90a9ea08c485248713127d4d07510624e50c8b14aa0a5a2ca62428a2643e89127d4d1434ed1914f09690e10a2b8969ca518a789888e50c53c851465384395614621cc713b0754c49f1672aa146245311312c29e85fa86b284189588b28250c870831565194a8ea8e18e1424f8a708b09f2a427da11a626423e4592d1326386291f504464a492d2825590e13e1cc488a72c5230ba84faaa2aa42a623941ac4c43f955132898bf10ea284191911a2b44c94d4f451cd0829c8555521051a622645148d504286518a10e52aa4c88d099146a0850c8d1325685193e8a8528c49421ca2c651c8328c28c9f028d652a2c490a96850cc49462ac47c9894308544c1c43288328ca508327c52c898a1a7a0d65f88c9464c88b91f13f50c8d474b702940c47d28c3093d2422fc3690631c1943688d0fa5489088d0d61a6394a317e3f829e24b120fa5f92127a28a5881a8a50352a449cb15d427c43d1715649c3b89398ea68938770a913c3585497e31c508e2458528584610592a42a4e509794629454aea108185752825845486a0a90c2c48690a9504710a91411c46d06512d2942c2968ea0ea8a83e85894f624e51451caa68924380631b519594ba92f0654f4a889e8c711b1a61ac878bf1fc51a2a065464b126535))
(br 105
(k 8 16 0x1fc48c9a8ee51c1dc8313515a53ca3a0e1111dd1f0870ea2262b83194a4787347d6310e3593b2b60c6a783e91711c53c41a0e13f20c53d0714c47c959111dc3dc8f0a512220c8fa264b83a851c8714f23c93a0e1ac56d352220fe15c1cc9747c28e838a6097222358398fe9595626a27e52d650830d6518b1a5e0d69084fc8b87547422c11a358e625c2995a0ea0d6545630a2a2e8e95515515c4848b8c22aa3f9068996e28a0d65b822cf751c2142aaa3a2a3f8329621463a85ba1a1521d45682a898a2a1d44b08515a0fe418752dc2150d50421ca08568418ad5047f29410611920c6b26423e358832a423c0d68a8652644295a24451c750750fe424a559422c54828d612442821a92e2c452847c6b22a4ca6a0a55ec3a83a8914341fc44d0d25c244b1444bf)
(br 81
(br 136
(k 7 11 0x2ea0d64297526a8e94722a28a663e8aa8da4d441d1558c43226a895513b27aa3853c89a3aa589e93558c2fc53a4e45852a3a8995517e2269e90710722686a5a047a9e28e539162fc77a1e13d3bc315131155248fa120311f43881e8da2452b)
(br 154
(k 7 11 0x1061f43688c932256438938938da18e24eb1a3a2ead284ca1e28e53c3689f4848b03e91d5d4475315443bc5f85d47d132b1a2a13e4ac47c585194740e28c8ada4e418ad91d26441c5fa769683b85310618a41c2c47721c838530ee3f83e871132418a08eaa783e88e9321d453c8729c16283a7608cad647d1d1ace5)
(br 91
(k 7 12 0x11620c2fcf713b27a7290a2841c4a50e51b4294a688e90a3946511912d4c48a87795521a8e896842a3a4c5510751131de42a9a2324ece56241c4528418ea1ec3f8a22a62944b48690a23a5444752d39444c8c91d4544348aaaa2863bd4d26410a3287711d1d408b1d4851ac0ea7783aa3ea383dc850f72aa3a8b212d47423e968ee51c50caa8b3a3a45844d5358c830a51321d49f14323e4ec47d4f39541)
(k 9 17 0x28607550d3123e30e1eea194907f4c44c5634ac20cab91f24217e50ca5856a3e8e828a629e8988f74cc1069591f4b42ca988aba5a47c29ca1a6610e95a3211f4c4a78a7a56ad83087506106323c77a9a214424aa8855040ee23c7503e9b24188993e13e77841a56968969ca03d2563b94305697e4c47f0570571fc8311f2621fca183fa6677a3a0830ea4292d43425caa8e51a12b4988a088f1064592d484a505d5154ac3bc5455507ba5642a3a22a4f4aaaa62568c90d07d09f0e52113b27a4cc1f52123e7288a872454aaad21271d47f2aa5d5312324354f1192761de8e88b2144246512b23a4bce51654b58915114d23a90856a2a464969620b210e3287d1061ac1ac9791918c9916318b25e56c9585353c938bf1634cd4112b10a21e8a8729211694f51d1154cc215310831d42d25051d2664ec41c5fa5a0751de29a6247db3053d4317e3bc9da3a1ca3dc5d5512129589e9212ea5951f08f95a50ca09634b58716325a47c9092b12d14d48495a76ad84f4e507b0da10a318359221c4264655942b4428994544b4750650d6a683698a2c51912c11c424a188ea3e4192120e23a1d4bf0610e249d0d0871062fd2d1312424b48f29547052aa227a4743956524210a22a3947d545a113d4b42b54906290a2a23e8424a5144968e50eaa687297d2a2454968baa3a58822d3121220e30aa38909492b52d0ad454454849ca2862a220c9395753c53d130ee2ae8fa3a14754450d2110628e96a56a081841dc7ba3a4b4454b13bc51ca726523))))
(k 9 18 0x474a502148712e1fc3912b1cc0e64294a2fc0bf214a512217e3f874a6a41aa610a1fc15a428831cc4b96e06c91e1ac4b8c60e9294830da0fa9a8358a52a420c3192213f244214a51cc3bc548830a7a3a4b48c931214b758c2fc418538b190611d29d530732c69590a0731f4971070e618c41922888489070e624241c830594a520c2948f2fc1ee4784294e11e5f8a6039a3a2c69892759c3dd3b1ac13525c6b1ee2fc444a70f751c2fca54ad3307b1064ac2345312218c4f87b91e0ea5884888f1b42dc538e62565484f88391927a4c4ef08747ca7877ab614e9583191e20c7f48c28a5b8a593d11f59c5dc93a7e53854a9e25a4449a887a4e5f87484b1072564f8ab09e16211d28a5894e13c47c888d63983592d21c0d65b8259b25f85f8530a3ace4d49892729c2fd4f09a97e9583087520c2569a8d631ac620e4349889884b87329c2fd07222958471310fa4b55b04ba563b818a7493e2dc0d27487d25a5388e85b8da09653d3d07527a9a9112fc830bf13f4d41d4b713514f4748889aa5a4aca712141c152a78a790d2fc21d7f25641d4714d531450ea2c40754754f21a1522656551c26454a6a2ca0e615c1cc874d490a9e4c4968a7a6a10a868f70f710eb2847d4f0bf59547090a3a514878e62594e0914d4c71211d223c8388329461ca589aa1e1d28f8348751325f8a791d0992fc7485f85f87eb18208e6046359065ba8610623e20ca707494e21a2c48f56c31c7294741c3a54305694e9583b83328e9115dc1f54f29c50c8f14f41c56d274845dc399ee20e4ac1472ad0714c212514a718ea190e91843856d2d27e53c9593127c4b4938c71062444ca2213e4b8418838ad18e478870ee5284c8a28852a4474a50a513214d5513e13129475010c650e26c83b8ea0a62683a8c20fe23e4b94b0ea3595a5b83f8610ea2c4bf44c8b))))
(br 82
(br 108
(k 8 16 0x45858ca3116a789304bc931569894f11d28cef0478e611e51a3e11e09123ca316e2ed4309686328d2b08f1551de474a317689841ca312a16c256518c61763984891e0a341c7b096854d295150722c41c28c459761464785b88f1cd43091043916244bb44c4c44795623847417611a622ea4bc932b677849a0e0754745689105ba5a16e9f9512ed1304752d28c2ec8ea2625c2ec7347c56c48c4fca294148496a26282839160f70c612a9694643c4b8c709627c15c8b4ac7706296e16e5687d11323c1f49307710e4f8439560ea25a3b8a587513e3e83f95a13e3bc8f15651855496a222b4a289113e4a9c6a2a8a8f8ab11e49c2448725a10ea58a18ab11e9089311f2424b89508b06e1cca784090e244204952ec21c3d81dc969161fc1551d0ae1164296e23c514970b755449a262260fa8e8810990ba474288814b40ee96a6225a11c21877256b183b85ba26459462422a43a46927c83)
(br 116
(k 8 18 0xaa89314e24e53c4ca1a282a283e8990e29a84ca124c42ac5691e5445088b0ee25c2ac830832dc424a897e3f8408208510e207a408a2a62142a886920cbb07d08b474a881e902538a88479524989a0a94c44c4a8a9a4842051d1321a49a872169176a282c6a9a8a4cc4d51b0b54fc5f8714c42ec4c4bf0690922544289929c2fd6923e10689a3a28a4c5511450bb4c45153550444c27ea2a3e2c253c1fc694c45fa12b2841cab08e8ad91650d4f1432b4a70b706929c831452fc3bc1c45090720c5683494e25620c438a7204bb0bb0651fc47815c7f1c4a30a293219420d0715a49a52051a6a54831aaa952a09290552045548b0815341c411694902a281169485da62a29351a4c5)
(br 132
(k 7 15 0x2c218e98a5a5f4b49291612ca4c54111f5441322b51f05db2215a72a263229582a52950c2544389962441a5617456856a2615a3b9422a233abe9650bf2960ee8984aaa6c48b2a8628217eb2aea98848889acab0a8a25647cc88a888faea6885184b9451f5610991753441465d52b585434741634c44bca33bc24425a3b9421235848f1a22c61dc28ab0976117184ad4c5130830ca284226418ef2b423cd150d4d)
(br 148
(k 9 18 0x4cc4fc17e998a75552b0a3051a66958fa2a20e321d4b1572969fa3e045a9e2082aa519c629c418bf0bf26434b22485430a71c62961265f9de0832fd1f0bf082a19071522865fb220932fc2fcef20e38841d6747c2b434d2b484a58958a19de29cf703489920c538ef1c652ca154c17e24c5d8e229c11c264a710f38ca1184286418979c629c4784987190e4851f395450d32b60a356d1f0bf146484830a315a17e13528a43b0a23a2b56d0d1142aaa3e4bce349c28a83828d0756c1ee499de25e0e25f8a311e4854302a51f20e4388fa5e14647851a860ea2b4bf38c21c5150718a2b4508ef0518a921ce34ad3b08896a694968ad0a6aa6a2850d4547412e4191d1762a61848b95ab28b294d11e28a7192b08f2b4e50b528a08f1c4e55f40a16346992b2a2a68b296b6941163085688b15147495aa6a28a2afa0fa29e478e323a15a38d6508311ea69cace8688a1aca474534132a894d28d2d12d08f5953307d07d1c424e389062b4628b7a3e1ca47a8ac284b818d2d2b425c1c4bf15a8e85685faa6a2815c3f8d20fe388389263149f0832ed6d08f08e2ec418549c60b738c4989f176508a18c8a6638d850ef1c625c410a10a30971ca4f8fa14247877952a78548710990e23e86382393e50a5604120c3a8712fc1cc20c990bf1063895aaaa2612b44c778b3828567534e3071a26a586891e29c29a284e30e351453a5e23a0e2349550719060ce3f9525f844ca12b531)
(k 8 18 0x18486886896845a8a30838d431de4ac8687d4756122215526a4348e8a71856916510a5144515a2542885f89528a328710a31de1dc6109729d1d01851d1c54113b23a44c86a2216959caa88ea1a56c4354f4d41de4988b0771064aca34b551061095042aca9885950d2fca685f9650ea28a98a6a0e226213420c752fc2fd4b4742145d86148569145116534c51a43bc4788e87d38c1fc0ca8e91138cbf08529c09f51569099474968d2248a092f15531286898a8a11ea68504832628e841a4222643421a8991e12628c44cbb0b1a267192f4c45841fc8eb1621cbf59428c3dd1d21a1ee908fa1751c45050d05d5655a4b094d282a2825c51a620a34c43897e9a8a68baa82908d48645a94c52d314a9)))))
(br 132
(br 67
(k 9 18 0x545610914f41d41d41d53f2a69e8e922627a8c94916108c93e32a5ab28418a713e2225942052d27a284756144b4304751140a095a2c9821843482c9022445505d5110418ce24c505431ac69a7a22216b2649f8bb475510baa7a50565044d6527a638bb0c29692a03a46d4f42e95244494828e43c95a229e9292ca5098a11f20ca881d2a08eeb29611514ac47c2652b15a9489593f46423e488a152425277a9a252898498770ab0cb226498d6099284d30911a654a7a728c0865ace644cea56a88a393d5a44ed2916919d19d34c479675454f0bf23a2a29ea865949685f95350427a9589ea8e53c1a695a5e27a9689ea86286a0ac2062ae2ba8b59114f549096a865042ce4fa9e282a4855a7a7789d92f1714ac5952d27a50d1904baae29e5184a56759496896ac22caa18568bb09928c4fa821429ea268a85f88f96d2b4c2856a86226b08395654f46251913b17646450c932262ca1852d185081142a194f4a447494a7ad0853d2f1de2ae0ba508c519d5d4544e94aca48548949269e9195f425234c9711e1966389e97e196498bb0bb13d32c4f52d2b40834accb23244c478ef27d6b08316727a5849316d54c6989ea9ea38232418ad0ee8f8a1a9e06b47ca70a922e5f89e96128653cef08308b58c5da265b8a18cb0bb4ac4782852b1dc2562eca710623c8c8cb27c4acd30ad19627c5444f97634d1348d45)
(br 57
(k 8 15 0x26453851898a26226ba8baa5e14628456a7a0a15952d1131462849eb0a3a8ba8a8a764fc1463a84098e14630a5a23a5451106b12221e2aca09265ac24cd34f434d2325406b2844b8954f428c913144f4d31ac9f1132dc658a72642648d0ab13e3e8a1122204262948348958ad11a949422ea408e91542ca1284fc204bb08144c53d6563c205a12d648c610934f4950e90a1174c55143bc35877a321762441acad1674753d11d25e5385084195627c1112ad2f1ad2b0a115a0d614265a5e29c4109f0ab14e40831ace2ce46493049a829e8778b3a56888baa464a864c1dc264a758d2b08eaae57c16e77ac6a1895a460b759c2dcef4bca30ef0ef4f4a785da8627e6584b91e2920815157d0cb5ac29d234acf709114226449849849ad620c9f0970c75acad12b1762b48109f48c28c508930d31acb744d15)
(k 9 19 0x6141ca4644aaa21cab0851a528e8284450a154422c7b8a5b0a2aea78958549ca978bf4a447ca1894a562a2899492c23a57108117d3a46151428a978ce8a2ad210233a4c8a15445459125a13b22225c811423047ba92958c4850a8a126b494950c1460ba50afa2a2b892d44c4fca394311d514a4ac2182265190688815f42057518298a2a13129ea291905d9422a451a2628a32a9a04b8b89162e9615149498a050a9a5044a93d0da27a475a52223a8318750a311107528c9515a9e89eaca1134c54d5d40832ac50a7a2a82ac21e22c9d95ad08a11841268ea7a0c2b294d132a28508196be8934f488971584b281461d56b4f57531411e44cd312622623c958174a94f40964b95a65848d1327c2569e83ea5e5588e84b8834f42b8268ee23e4788ea9a44ca33942460ba8999623c3145f841a8618a3e85f82045d2229d8d6276498a093d2223a9460ba28c888832ec19656c5fa4e26233aada7627648c8f0519534c54f13d444ab0a2ace2929d93d26216728c5d893246a095a0a359c5c53b2324c82e895a2250a2a4883a48991e20c07727a2e90648c9782d9ee0ee5249593d3a4a114d1061749109e942106474e925448c48d1312a0fa7493e4b4a294e1eea39130ba1ca4083b9222643dc899521ee4b85391331c2a42e8992fc29c4a8b18d614e3b89f97e44cb712b11331448c8f14e3a49f22c27a418549130a120c12c9393eb587484fa262543b8991529185090212f48ca732c1428982a51325c4a89905d22623c44d2328e4f8898832dc524958959325f9a6077a9e2fcb705091553c4a841a4e2e8729152044ac0c24aa9e1ee8a8479ca49d230d32a69d8918a106b2dc752ac69)))
(br 137
(br 67
(k 9 20 0x6b474544a0832c5fa5a20c4892628240895a3a12d20c5696e12d594a96242d4428c54848880c74b4a894d27e50d6d26444444454a7a1329184c8c74b51d12345490b3225a5046289f92d22a2a5992222c896896838a824f42dd612a4625150854846916503895a2e290a8a15aa880ea568994b451561122a08b884ca5a5055514517128258491a7e2462c45525a8a84b47d12d2eca08910915b5110d10a31262a52d2220ad68488a762a2594a09712222ed3f1432ca50523474d90a0a2a27633aa08b39514b42c6a186953495b0214216b484968b1aaec0a7a554b18c71262865f8cb2b42aea793e246314b38814ac2dc4b56b55416e418c20a954cbb0459852b441a4e0ad12ea782c9021768f8931912fa61431c4f8cb5ad670a90932642b481554e50e52fa48c2b4931062dc2b4bb4f54519d29a1062ec49c7292327d4509329a204a8955222c285ac394815144b58522a28aa8ae23e828c8305196a5d828c8316a50896838aaa2042563885faa617e9385f8bb194468a9902a281649328a204852b412748ca9a8a4ec8893eb685b48116d1c424c5f8ad29ab7820ca30bf24c638a18991266589f5ac0e25182a48d2b40b24193234c2b497049aa65f96e8ea5211655448d3f05528a126b6a822fa728c68c5534604a684f8bb5b409f1f4e510624c308a996e49d454a424ca683ea7e888418cb14148c514b712310632d3f07d444514919268e9d22ca4b45f4e5059ce5122be872a56a28b294d28c5445ad4d12d25e4ed6516b2da7287296b176a28a68a35f4811432fa3153d11d28a146146a5a5a12150c77a7a1ca4848e91711d59c488bb4ec4f448a5e2a215abea7e4989689f95a2ae4eca194527a4fd1d0772ecb713f0e55144fd1d09588b1dc51a9a25eb293d13d50d23072aa24fc4fc4fd8518aa6872ac22c63bd3d44519)
(k 9 17 0x3949912b23a14672883057c9747428ce5106498499310fe31cbb0a10a12225d8ae948a88af8aa871a96276b68ba14624c4590624e256aba4611758d3105724e888458a91324ba524f863825d1d2c24c410a8e91111d5c4592565188b90628a2a2514aab121c4b08572225d9b20631ca1ca4755f25e518c708b12a28cbb0a307ba5a7294529a20c28c26497474444b124c5ac1c458a224543954514527e4c5230b69620fe3288b1a21444b85924c9f4641dc478a89ca16141c1dc9308f15c15c7f2ec3948e8729464b8a888b2ea162a28458f72c65c45156d0b510a395514a48691d0a928a4753127ce909f9331616251d09992648c8e98950450450d2321a21aaa96136424d3d02a9b28a8728aa9b28884b8a30d32a53105118b18a50d7129a5b43dc9e9261714ccb39175945f4c491d1671dca6a8a16a51448d6527c3948e9115844549fa628c9222dc106a2a5ac494d12d5049e87d1220fa51448a1a4445ac12eb5858a224f59900fc652664193d0b212e1fcad2dc2dd23474518fe4c4a12dc4588f1621064b88b8972b42dc3e92312d4449f06093e38c9308505d284214214711424f84295a142478519021ee1ee9192612b2844f8ad0fa4b8b204b96e568cb14223c22e22cb720c3e92b0b725a48c2354511e12e3e91127c994a42569494325a2529184f91d0968d3116418970d3285290a12ecb705a942408d211e0bb246498ee12663849a2e1164b84985356b45c24caf9ee31c8884991125c4c463a464f83a8810832645684c93d0ee2b4498a31a625c6b093146a18c52dd19075146234b720c4a8c711e2d428cbb12222c58848c235432aa4c4b717623c5195a2461232ec7718e2dc930909461261263e92f262a884184c95a5b92e6c8c383149f2aa4745688b25c4accb09f15a5b824c5b2ec24c4849f96e22c5185d9ee9184b8bb0a3090a7e459172dc833a473))
(br 142
(br 67
(br 140
(k 8 13 0x40a8a9589fa4652c9d8514b14d44fc4fd2d03b86b3dc5f8589c695b160659269fa7a08351cab07329d63052c8329ca308893b3bd4f0a7ac65f8545634ac4b4a294d2a227a13e968a3acaa58949514ace359c2c69a94729616b17f2b44fd1152c4fd474f45b4146a5aca9685a93f28e48c2469fa2232a16a8892a276b2aa22964f44f563246545571855151f0a70952ac2fccb04a96e418918bf22c51893072a76878958932ce53c47c6b13d29c65aae748c285aa9a14b4f535032a5a4d42ce51a9655c63917594b089e9672ca28d5116751543)
(k 9 17 0x1291215ac0b74a49945c5153521e51c9185194726a48c45cb71626c89493b12927620d670ad14e24c38c4a8e620c54a8612d50c548a1a525184b54326a4ec49aaa77813538c919321a5432d2b082b43e95614f29c51a8615a28c4a90628a65877045a9e594418932fc50cb2ac208785ba8a4d44a916a18a3126146418cb554e905f8e359c27e658ef0e319c2ca5b85aa8e444bf0aaa6a17ea38930931de2ca5f96e2d6c5ad20d62dc42a864c834c6b06b3bc585432a416550c32cb2ace126abad6286296604a09452d2b393b16955cb7052d53594b88c3a76514abaaa9481144295210648c93165246a1848c28d4329d4f045aa620c4997e1462c44c851a76659d29e8b08af9555445f86114538c5386b12d6b1511621c65383e946b48b193d1612d2345151629a8a891520444438c444a345428c611024f458b520b12049a82ec39102b39431a42d29e8b12a4242a195705fb3a34c45ce309face658589670b5644909022a22a6a296955458d575ad2924613f0ab25c4f9de2ec358a187b9461469199615a4584597e20ce94ac0911ad9113d2a225aaa89ea7e2c85a8aa9464f4710e310624c6583f9462c5691910c20c238b1234427e5b8a71320a722d6b13d2ec69010ad48595c53d0ad5940e2728855a4a90519024f454845d4b27a2d47117e13d55c58d4b08328c52ce314b50c5c4b797e5b8a08b4a7a54452c1ad3d0cb12620d3f59415a718a594e32c5f90a28625aa593d5543443896ab5a5207728c558419c6106156718a9a865f84d4ab16a68828d550a7a7eba92d0a896e504b8a8a2d6399232b4d91691432ec36448d4114f0ee2fd352ca2e29ea7e1454fd2924e0854f4a79472865150f3a51f))
(k 9 17 0x8a8ab0bf2645184c9620f72643087508554451b12071ac24cc9a94328ab0aa24c9311a21c87294512a4542ac4c8d224828c718930a312a539322c82695211629a518971321210d62c65f8999ee0fe51a560960825394b2422c5430a317e8fad60a888b28d6b4c41c431c539c61627793109f344934a40ea28a7b89563410251828c990a3204264713941dc77a8a10a5f8ca92aa88534b48a896ab585fa8a12612e519ca13253451945205292ce254a595729eb4943036a6ab8888a5a5445a8b4a8a116a69628c84ac51c4ed1738c9f0852a42fc9709f31c1ee02caa24bac624cb509d93154575133276428aaa5a1554b5150f70ee459460ee162499211065d9b21611352c25389a9463094d0ab0a7185450a595728a255710b8a5628a8f89aa86ba8a1ada14b5c44a96d464c083291f25628a4a94f5a422d4d2c422c5f8931466c814e50d451ca27d6b0a2a32498b5ae24c4b6a52748778638b0a8e29e5c55509362c266a08c7836932b8ace9e8594994342d659d272960d609aae2ba96b2fc4aa7e8f83dd1523e2a422a4ca82c482fc851464d4b2a621628884f4659521565f82a4e528c588955a45842d428c5f8714d44a95759452d4d09aaca7b85f898a9655c728f763417e3956512a3dd4503eae25a42d54d2c452ca1947045a7e3dd6b07155c2d54d11f44438c4d48897e28ea185f85f9ee49ace9ea320bf2b4083214388a7a225f8ad2ac4f8c88c88fa2b48c9620bf1d4a30ad2824645149a93b3bcf736491))
(k 9 17 0x38c83a6a1b29692b12b45452445409288a92aa9291294b455483acea49752c2292348baa565a428c991070834ace90c52a5351f4264548bea92534a091f00fa54a9a95a422ca2ea95a5a0a34ac1f4e355448c519d21562fc554e30ab34c51a0eca82c5491071290c751ce30e521eb192b0c6152418d29e813295b12554554b0a42364b485f9d21b248cc4a924f44aca48e521e9a8958959c64f51505b8beaae5ad3d13d55438d1f1551a683a52a288f92d14938c10f38d292c2554a7a6a17d2d634c2b5234a49a8831ca838b19230ad4b4878a4a8e3949aa7a0fa20c3dca317e34c91a421410a35252d2d295847c71a6a29a8388f8e93941f55503e932958588ab2fc4ad2d4456d13528a5546c851c919b20d29a89914514d5942845f8a913228d35135555691750d92d2a6b328684d52b62429a48c2fc5d4e351d0d29e48c3dd4720e32c5fa1a47d650a3a1a47c28cc52aa9a9891624f5491351614f419d691b2a083884f8429152ac518b211f4d4aa88697e28cd944428c4a8baa6a2ea16328e5fa2a1349aa8253453cb4834c77ad232c27ce31352463ba5e09f5a42564a956b383b8e352c174a1a7a13d2144a8972fc6911f27a1fc4ec6d17612706b34c87aca1268d93f0a30a31269eaaa428ba8358bf146429350918f61a45d535126388c09490d24bd4d3140ab4bc5f8349694f485116a2825d3d17625e2564d53d19c4f53f2d4a90b528a0ad205152960bad69950ef27e9e8518b3a96a682fc2e8d2296ce9614d42868a8ad1352fca689a92a28ca5b128c89194309f0e32ad4b09559c1564aa5e1560ab595a12fc38ca58ad17625c26a3595622e23e339431164a82ad351472b4174932fd4111f28cd94c491))))))))
(br 97
(br 114
(br 101
(k 8 14 0x8110e22413a14695874a1a4088e89d2244086b0ea6092909d1a4304892143044d5010e91129591a0d628c9e922558a386305703593a2388f0a325cab12321c3b93212225627c8d3144ac46810e84a82514534912642042124090e9495a232242434810a2902102515810e21f41c44489d04f26c694a412e0d24ea5616529a3490f26c51c9aa32888b6843a32146a18aca7a1022f22cace11226c49a528e84384acb390e0fea388e1d221c358ae0c69f82b84990e1ac4f088a4e10e9f91e29a56457c4088e1d2419352220fe44d231dc2244bc8d8ee0e25193f12b21c97264b5)
(br 137
(k 9 15 0x8b8a595f2ce9993f27a48c57c9189708931435a5e252568a685c54d4cc9f894a2a25e8c93d0b92668e90a10e31448cb915a1434a4a683fa3a5282b45d0b148c4245891a1ad191625c4a68af94b2468e93229a564589022be4ac56d3f099514809091674bca51dc4649093d12114a4254d2523484bc990994cc2648c89b13e28d1d074a420ee8e94a17f52c59d1d29a0fe2b410ea5841af65a891976a2846456a2ea1877a7a9481dd4b24625cb124d5714d17113d5ec55d4d24c8b890962126b28498499628e84a4a30932d410e448972c45c824d292b42c45c8ee242a6afa23a584aab1e1822d45884c972ac89481f49738c2245f15a0e9514a88ee12e8089595929a8483a5452b2535212953b048c51932ac94d1452b40932b5291464081610e4992e51d12915711e2b92708919c5647712122c2fe112bca9622c11d8717948cc7094aae26456d670ae57c1dd2f28ca506708722e4987712908e23c810a329423d2308718a48c55c8f564b14b42c4a68a5a4e1062aea59674cc14b1f44baae1dd3b0aa92d29a4d8274a516226d2b09d584545194fc4ec9f9554bd11)
(br 119
(k 8 16 0x2ec5196e3589b0fa20c4f11e27c3f88c90f09c09e5a98e1d24f45705b12b1172948311957cad9550acabe26649a7a52c770245592c4112588d216227421c8d4a54911d27a50c50d412324a4a490a09916ebd89d14a0ba2dc1dc932b41742389095a4582f88715a558515291292c421c2c49347417c4a4872ac8904ca32474b51291354648e93e9d828c28c6b26448c8509b25620ca51292044ac59cb92e2534890690fa29a448a090a0ab1ac43902608c509494a56a5a0e910f21d2b095a7e91848d2b51c9796712b56ca5895aaa2424bd0d09fa3a4d49689d46416a3e9612b65541f52b4ed11)
(k 9 19 0x27aa492d4fd2922245426452caba528c8968e91628b84fd2929a5648b9114848d84f52d2ae43429a2ea9221a88a4e04f15f2e2478908b09d222458a2e4985c8a51122b4475190e911e27e23d3d11211e4fcad24c20c564851a5650b915a294588a34b423458a9208f10a8b96711731c2dcac8aca321722948ba3a16e23a57d3d1173a4935942b2498c74840d2948b152419c1625353f2dc8ea5a4d93b50c22425c8308317c1a40ba0faac8d22349b5240be589210991562c48715928d2d13f24e43c14a7484c8ae21c8303e90e2c49d09b16228cc54449d88c8b90409562644e84c9722b48504e9620ba4d44095613a26445a76132968d216a16a488c51321564bcc1093936588a34446b0a303a54d07d1d43a5172955701fc449d24f435aae21c1352955728c9912f4442e4c5135121204888748892944043a93d264b504c92d534ad0ad52422c34ca30a318a4b8295410995655f4ec4d4524408a5191564aa93555c4d474959102294aaa76112968aba46246889623ba5609f2d42444484ecb508f55c8889f1564c8c513d2b45d0889321564d81fcab27458c9f0832dc23a4294925a13a9a9721564f44095a15724c9f89f2dc4f53b4a43b8304932529a886a4e17224c9da3a11aa488c88c982888558b915a96a963584084649f3144488d1561365c8ad48406b26cc108b88b11e8c93d122558c513e27a568408ad1220ab2344b9823144ca5608ca764c92b13b25a8e9492e4870958fa434a508909748416a4989711694825c45a424d477089044a8690a76474252c8895943224a4860a46969112c4e3))))
(br 119
(br 136
(k 8 16 0x284204b71222e42049f13b1748c982204348435752645089123a2461cc869724283a45d2c43045c8ca13b13b5548112b48c978868994b42f6aa92b4a42aca68aa96211694830a5a9094a24628e9e8aca562aa4acb789ea8e8e8a889591d2fd3b0ab13f1069193b1074ac97ac607f11e55aae2462e25253b43c48c3a53d52c3a45ca425a89089093d25643d4d0a34bc968918a69474ac48d3d25e1469690e09f48497843a5643d3b0bf12341c95855c9d1629ea5262847458d231634bc16262a8e55c90a7a27a48d5b08727e4bc4757155458c5d491a8ea48ab9610871d29e82853f5544fd5115918ea481422c95165428c50ae2a3a568a8ab84faaa2ec978b690d51c59d0f08310f4649792b11925aa5827c872ad6309ea1e52c43cb114a2845a95b2562ce25a838c707d2d4ab12b2fd3b1191512e42d4b147535)
(br 150
(k 8 13 0x2fe2ec4e8418ca2244589d27c4d52b0b921428c5caaa2b4991712422e51d50ca39550ad4a462850a425342ac448428ad25290a3a1261325088915a474264ba982315711592aa8684c82747d16322c559721761464c8b92844acc105faaa94824c9d1828ca6a3a84a49d13222621cc1043a5212ca10991842847712928a2aaa695a0ea10e9588909f274569462aa50d1d2042262785d0810ee28244885126518408892fc1c4348a08458d25c8285292142868e92b2c25348948426428a4484490a265410c713a28d59434a5)
(k 9 16 0x4541a521115115554b11331430459629fa424254d1151594853506914a9884553f2965444554314a1024fcb8a8a1c650c5652b4d5290a2931204a68aca3216728a4fc5bd2b18a4093d4a413227d751560ee5a8569675142aca54742a24fcab21e52c4a4bf1451568e82c47d1722ac4a49f09d12228a4996a8ca6a16750c475132ee23a8b889a5e2aa50c50d450c14f463a522529594709e91d2d51909907d0b52ad1913a27c27d2918a285355c428a5853f23a28a584a09590b14d5751750b14654d058aea2ea56a7a90a7609ea828a88792b4a4265550752120ee2b51513f2d442a3a041a260fa2c4a1a5615f514e94755118a454a2895a1223a428c127e10a304e94a42aa8e83b9594ac9789d8c52b247442a522a2564a094345424ca683b93b475196b4811430e912b2c51d11d5045546089d058a7e8e94b29a8984a4930ee8489f85893f26651d2b0afa2697a2a29a2d4454b10b12ea8ea32b882aa839421dc252498774f4284948304a120d2b04c895a527495527c4ac9ea3a07d27c49883465351190893a4294b90b9234214629020fe5885688311e10a528b108f57c4ac429569f82ecb126a28a949592852155c28409660a8a5343053510a2746282b448cc14a438c949211d28a90d12153420c2ec43d2914522a959421dc6282ec4fab25ca6a4682248a85d98a3054128a3123128a85aaea27428d4d1d23053513513514650850a2a2742755518a28a56a52408aa84ea5213f4a460a8a2564a4c512150428a94a7a163182a294d0ad5d5190a68c143c558912469a8b182f92611e3485da7e2444e90f0813041dd510b19d22b49f89d285152c549)))
(br 99
(br 137
(k 8 17 0xba458949421422dc990aba564f4a184b5412e29793609d94a2052d28cb727a2765a89114223a5697111d294b2847491554ab89984fa5a15a554364b2a3a23a888a54fc2d496a52b384fd5503aaaa9684a52d2b45650149c10a5a92d1611025089695a0812b48b0aba86554b709b24c50cb09572ea52a2ea588889fa8209f4fd2d2521554fca2a4e14559c9fa7614a2ca8b89f8a522eba88b9715144fc5691755427608159d2d27c90aaea58b6081252aa89f9092444ac444b912b2d45912f1174ad0d0a114a90828a6094228d710530fa59c3b89b09b45d1d0b5109182a293340422c16c4727c9713f17927e50d1d11d4341d45bd3f14d55c284874ac29a5090d13f2565849e94308e8e93213230423c5095ab885352b4a523)
(k 9 18 0x1464683a8bb0812b529048c874f49910d2940ad4f49fa522c6292aaa4e45c15a40a324842b29eae216323452a1a24214a948908ea49c4bc994044c4812b4489652b46c8a34744692108d2e41d4aa9152841728ea1a2ae242948692925a823a4b53d1b44b50d1024c8448a125a5944b4812ae52a864449b08892f21e338810bb2663f83fa4209694a4f441050a7a2e916123174284870a111a25e21c9914aaf85092e1122842949b1232ec4445296a28256a423b82e85657f0ee4392114c0ba4d84d90e294558be2121420cd5f07e1d41d41f93615c26c8709a88e4583b8a61362f9461b209eab25a88114610256a520b50ad28d5f13e8e8608ad14246851a6a44410a26c4589f304234445352e4568459468786086090a1020814a545284214b50a144410e4bca14d4ab1ad2b0559322b29489324625658caa8994442ac4c95512e9a8558525574b42b296a562569193328604793e26a5d8ad4b4a4a762be49c4a52309195f4b4a558ca306c8892945a84d8ab26622ca195f2465d8509411450d9564a52222b294a560d9294448969422d5014850709314a14a26c7713e28a43d670a496a1323052f12f11527645c3a92d56442446a9a444a10a12b44349694a2e89784bc1829492623ca11162225ca1e21e4f8205292b427c2d4c109893e5c826a9493f1d44c48111a444a113103f96e949492b54b1ac51c568a11415549591d116444474888a491a27d750a113e2252d0a122221e4683a88d27c4b4ad08d25cb9484264264a493628648c484a49151025692b2842850f12225c1424ec96a861429e9190a15249589487d4d4c112b27c286cc91906d4ac4448aa9211a9084ac9f4d4b921ce3))
(br 134
(br 79
(k 8 14 0x1c649c9a91d0e34444b51716e3054b1561492d44b4a511713f19cab07748ce34bc12e9f89aa8a1dd2b0ab12e1dccb20e07724e6c94710a1512ce4e8970ee25a6299628e5049a89a855aa29589aa4e2c699a0e0aca0e46498a8e59c9391e51828aa68cb0752848d16a2b2534a50d91c68e8508c5445210a3a6a52c8b865835ac61dd2f24614a32d2711109f92e2be939b251c28ccb0d945d2b0a8a56256a293522e26a8a8a2a4226a4452741ce90698274891722653313328429531246b2857ca517214a8b8ac932968528aca5a9385199606b4fc4fc4fd2b5345052f44513)
(br 59
(k 8 15 0x25e4acb9234234b726c2445c95f112204a30918b71228e84b91909726a6c90252418c25d4d44424c5b86926cb5083a6a1353a49791345c25e9a8a32263a862a2250810a44a5a2620a24287f1228984297e28c62480a5a449595941d483896a262fc4b52b2e42ec34a2211d2468988b91324c4d841a0e0c688888a567494a1462a24fc8a9450b74749a8a136428a445550692da5152b1594044882468989f9452fcd947446ca894513549c24448d2b23a9f9965a8508a34b41355547523a1469583fa225c83a8aaa5a4ac8091d16a17e4891129499)
(k 9 16 0x2f94951c19c508ab09cbb85dca3a8a12151d592be19c444bf41c1429a89925a2951711d24644450a4e0751325f8a50bf26cb709894249c132519354b44b5210e35245349092d0bf1328e93536428e4ac8312b2e25f89b2ce38c59d13445ab04055b49c48c50a7e1c6a3851a0e1325c4bf16c12e8982dc992fc294e324c1072949389718c4d45089aae2474528ea1550914bd410aa8a34b5591634d4b88889590cb25c93a5602b8b72d53f474990630a3274508bca2232cbf16e122474a30a2ae2508a52642aa4c93511d5d4b28eaa388e832c4b99651a3a17ea09492d44d81f4992741a4a50a52855f09b0930bb23a4d85f05b9363588f65c464cb1130b74bc909c60e929423ca341c32c5646c96a29412e6c86728441c748d96052b5342fc11e2925f95b136b1a4e24e958bf92b09138c1ac7185297e33a8e28e2422f8bf0e919d0712b1c64b8338970bb41c5f8b611e24228c9725a11e9384e97e2568385049d28a2845a8ce6595625a14a348e905a97e26c5da9225e3a4a11352561328e9b22ca38c4790725644c44cd91312aa5f85da922562fd2d6ac554558a394a1b28e8911762d84d8b522616a5f92d0b52845d9268b9022ca1654542752d16aac85a84d98a2ca4e8a12042642aa594479321324985a996ac8a11d41462e4a490716e4ac65a82468518349960ab32c968a112d12732ca32644b4b9117524264e94d42645f84c89714665a3a17118c474990b95941464ea6a0e34d48389596a558c54446d)))
(br 79
(br 149
(k 9 16 0x1f4508969495148a83b83b972aa816a9495528465a6a0b52045089a972628b54a484850a5a0d69d8509990fe8889b10a1222ec4287322234c7709712d2ac4d50f1027184b86315665ace2b21494a43652d22a4d50722209726a2944717d131204b3abe34c4c5230a5172314839275647716715910f554b393a2b420531077314cb28c58c4d46728e26a5095710e52421c238b38472844a4339b23584094926c4549aa2214231428d5508751415643a6a658aa941131534144a522222a515350a50aaaa2454a32224b8ee978968408a127632c4a55757c1dc57ca111c4b4204a120c2845c9570ee28c6592e16a314aa92d15534d110628a155c4188b48c26c2194a8984c8a5091a8a295290b528a1b28c901534534a884fd4d3151106caea10aaa840a8a8e82760da50932ac8a295920432c6ca3a276a485c5512aa276a4a228a8a28ab93b2848884188b36419ccb083aa255c698ee1b218aab8bb0871ac8bac627634c56c8349d353a42d425aac9452944680a26295928a4689f8d591655c5093b2942ea52a020d90d252a5aa68968a50893641b2ac96a2ae4b4b94742b4698439074fc20ca50e355d290a694238c8e92d08d2e45295544521)
(k 9 16 0x40450ac24c43a5191571562b6518ab9550e961c3a44a4ab5fc2fe5195514aada7648c55d3317551d070508821dc10e939512320c18a34a45d9569694726683ace2ce13c4a44bca3a3225e988d607d2e45090e41ce312f1d25544657111115922222a74a4e4cc4b51914528a305492da2955917f56c25ab2843a8ab3a522c20ab1ac5d9d21d2aa835843906b3a6a838a38ab0aca461ac55a3225c839c608a929232439312ac568509d26582aa5b9324644544b599071932b8919262ac8b892d2fe2c28a81651555498a820992d42ce8c9311d25685b9728e8429651551025a8a6919315110e9295134fc1b44a49890204ca824a48e8da28a4cc55caaa524645652d08910a3051d5c423c5085a8d60832d4770370750d62d95a408224e9295130968ac902a09152322ae226a28ada7e94a0e094b06ac9472764cc234514aca5251d5b52420caa8e91591ad3508aa6225e4c4a39352ac4189fa2623a4a44ecaba261dc971351494c50f38d1709b09488d56c3b85291e59d010b538c474568cb102295310568b9176968ab89745c25a8b9160a545cd311149c0bb2345aa8215a8e8b91551794743494a18a88a7e8985ca3216a2ce266ab92308551d2d24e13644caa95f12e2b43988509aa8a2ec2355951c5543a96a9f82ed3f14126a5154711149c8b41d21))
(br 139
(br 64
(k 9 17 0xe32524d44d49492128a5088491d24223d3b0e30b51128e85aa6a514d90294e94743a55528a1d2565152120e92fd3559456c14aa19d256471871a762ca13a948948e94d4bf14217e96a6229a13b53423d6523aa192d26a14b1d24b49309736490906133594a28d90912ca2645fcb51569a8bfa5a5f8588990bf2b47709114355ca393b25a1624ec96a3a1474b44bcb5594e346417c438abab228a454b11d21575342c6ab909514a08ee0770d6ab90a159232588bf4b423ab185fa6a4544bd450b1274458465455d4969b20ab1ac1125546b2c49782b4871192c47708b3a417f2ad810ee0eeaa85a92e294bf4ed2b12d143143554969594a49d8aaad21622fc16294ad2a28588b3a522b28a8e95041452b5291628c8ac92916746451ce90832ecaaa6a28a51caaa42838aa899a3a2844fca595f2b69684b565364a69571454cca5a525d45148cad22aea08b2aaa28229494a121764ed310b3a765544c499aca0eeaba3a0b691294898aca3644a5414b5c102855510652852976232554b118a23a5d45d96a1164b4ad48424242494aaa2645554d14d11aa28a295a2aa8e85692d18a42842891182224628d913aba8c784ca3a2844b5a15957144c1d25343a5652124844842b4bf45496a8225621c4ac8389b11a595592964847484297e9483a46455945441d4508d50451d4d02e96a31519095a9a948af8bb28e2b52d2c40ee3a4979421564185a81dc672c4e304b94220c5d8911752d5070ab2fc29a3593a08720cc14d549)
(k 9 15 0x8c92b5d42c45088e9264c494aaa12b5c4d9049a524c4b8aca0b1364585132565542aa838a5a264ac628da968589551594a5490b11092b22c44ad1d0b72ca948caa5ab8a8a29451c9b20e5d4448ad0692842848d0b694a58a9a1621d4b8941252564c505589b13c564a512908d24d6d052a26698b6a82a2858849a9220e44d2d55444c4d8e317e8ea421b21491ac968d90509622f8e94ac2861f496962524264b92fc514294498ac8a2a5a50b2230e5d48d895a5a9d8a393b2b6bda0e10e2565581b43994221e358c50fa588bd97e7182acbf0a138c14aba94b3a5654d4145564404b292b155665411652829693109d92d44c959452628e8da212202a2915113056a269da3a13224d2d058a5a8c82c51d2322d55906445aa8a4b425d3b564a0a56b88a509688e87495aba8b3a8a14ab0a2613b4055b05ca2614a7492d55456422652a9a988808bb4644fcab8ad2025550748412d0b51755915a534b12ca162565412faa485f8e915b1154ac809322b60ea24422c994ac4ad550bf524b105fa024c4748832945342d49710621c749421672646288d162294295311425242d55505d5452ae4ba5671811c4b9622e42c4bb1491d22ecaa84bab6508748b12d5074d477))
(k 9 16 0x2142052d1312a24b4d91310d91469685690a0ea2c44c9710b11753b1292841622157b085175115544440da589710feaaa9214d0bf474aca760872052906c92e142a38a38a3a7663d6716743d7151426c444b909122225cb11111112c4a10aaa229484d8969112848107728cc50b10b125c41ce91361fc43c3650728e2f8a32941494a4a11452ce9d89da4e07d17e93a2208759c888b18a14ec5ad2743c44450a8e12e51cd91872ce28c939471b296843a469a81629e92d1d42251d05893b4743488d2e44ad110890452e4404478478fa43c1f445089126234ad2c42e4850949072345344a4ad17643ca388388712e1dd2b2c4a151428e405070a138c5f85088397651cb94d42e423c2e86d14d2242244d8ea5885c4154a10891b43a96256aaa0891d45084391a25c5345082e91225a3a887a225885888d26cc512d07716e49d130be15f24e48c7713b25ca3a5628647855847ab6176404690a38bb202c0a8a2229a86c89594122423d292b2968288751dd0708912e49c4a50726ca515514d26a5d8839311d44d488a2a1164b4aa85651510a88a561760ee20c5da262fc11220ca2aaa2ed070238a33a426c850751c428c5f9122b296a562764b53129451c4ba26112aa85da929f94311d4c48c88ea3613f44d110444974fc51a565a8438b71350bb53495911284284970b72141d4a3838a5643c5d94a26a2568896a6282aa3aa262aa1c68ea86464a484a43a9421424b43a91210e8c8a69295242944d8a31dd2b0958ee1161dc5588715523d071365d8a184ba56879620e92da5554d14513f49d2923212b515490a5093a5214a74a8a5254126212d4ac898ab8aba5674931474ad20521)))))))
(br 91
(br 92
(br 142
(k 9 17 0x9f82fc853bc3bc4191608d214a915725a728ab83a9b24b4d104f1ca10645844952528779570ef5bc1de8897e29e1a25fa3e1468cace18e345131de28abc835ac228aaaa5a10a4443648cade1b2444bf11355c1c6b78a09468f828d1f1352ca5451911358413289aaa9690e1b22821a63490a3945295209fa3e6883a8853bc4b48b0853943bca90ef1a21c69f8428d21de5297e55b4e0b38d243877a3e20c7190e584aa89b21a0ea98ade2ca0a31d4434ab36413268a3e5f8729190ea3bc8982a24ca321061a24ca8211658844d452ca348418a347c29c8f956b38485135545045d4694c52d654a184fd4318e2624652d12d1dca789083598e344a996529e8983a8a510a7784d8ef0a328626c3bce32149688693f5143bc1d531294d914f2b22b2428429594344852d44431c4b4999de20c344564c726d575340854cd131592aa52ca2a3e13f2aa50c98a3e10a10a5294536444c44c6b0992fc77a5a4580b24197e3bcab11f26250c5f9211622364fcd925a71859d2d0854c486842aae26248445a861dc9b45c25c8f95329e226778898a09de2c4364e950c3b847cc71a2518364ef2ac12e26451916146358529565f8554751626988b8728d122e8f8ef08fadea784c8854649e93105292e2fd4338d3b)
(k 9 19 0x28c1b217eaa90f22c7293a1163f85093e04241886843453d3527a7794314e21a8fa8e28e1429e8a3a1a5348308ba2ab1842450c9da4228a3a48a9b2a0842a3e594ad13543c8d043434d551d468842877a7a72a5a08561427d0d13303592f4f499ace434a193b394115454641dc4cd3f1de0ea639170bf4344fa2a1594349e82b477042a2a68aae2aa8f8554a2a3e84872a7615a1de9e856a3e12747c779ca2a6a18aca1a96a8218e2147792d042a3210a32955344728214e51571d50d53411938d3b08710696853d4707555421c5189d39487a3e18e34ca14d499068a5a12d1b232a45c8510eaa94748427d450978ea2aea383891727d0d03aa42878908868ea72828e868d11433944c4ad4b40ea988e521aaa82a52d4242624348318e27c434e55156505e4aaa3e908638ea2b49693b4844fa2625a6888b8d925aa18aa8e939411447c3b9ca84854a622461ca44d1f0e555c9682fcab11650d4712d27d0d50438c26611217d43484ef12115a898a18309a23952d0a918126c2a47715a04f1d422c653441dc71a7698850851d6513a3a87791355d0d53456c41877a8e07155474a3e0754c5630c50a309e2fc7550c28c7193e0aa5144ea1e1463a4e54d4a503f86995a3b90f06d23229a03a9b2a095a90890a1e4589d84da9e2327191327c4b410e969a67296209190d1161b49a886a7e29e4352111f31c7551c0d905322d0d04da4222610a5188b434ef09b1b417e869a60a62962d98e3aaaa2464349a819458c7544c7794710d5554d14f4ec31486a321064c93e12326a779190a347c4f4c743d11))
(br 117
(k 9 21 0x13d12622209b594aba96152264931160d69682b54b2ae5085088509b2944588e902254470a10a14f498a4689823a449552d44fc548670ea4a84494a13651ca11131532acbb0991412248c95a7782a8ab89b284458528a588926c35a5a29629696aca4ed4305552d4a48493f2847523a204285470a112e26ca593e13e468554a12544fc4fc849424c84f95214221a4bc9b12a52884941112264ad38c21a3bca108917c4345310d10d1de508d610124c35ab611220271a9e13b3bd4312d14240455d1d2228993505a90223444d1d26a38851ce313b1265884993b47438c52d1344495055d432324f49898e22e50c950b10d611c53c5b27c22650d1d43425486a021025d90f26c56c0d649a7e28427d2d1353bc2d29aa2215614525499434a73041dc8988e8a522444cad13330e43c9b0ef50cd9096a421168684d8a531c3b809714a77877a9622c90a523a93512920258aaa08b61c12671a96296998a311b25ca1a8e14e3bd231871362528989994e50c50c89a465d813b4f52926248cef06ca6a3b89b11645c22d2143cc50d923a10e9d8ab0ad95215336496a8615251ce30a928d350408b122c5486912d2524283a8b115a6c858a229088a84a55522a12f5652d0a79135542ca223a84c4a19b21b2448a50a30ee2144d96a16a88852a5a8e850d3b0a528d0f08b08b474ad3bc264404d9052a0296852a22262136112559b21dc4cd7106914a2051147425a0ee529322ca448888349321432651d36475434bf)
(br 82
(br 105
(k 7 12 0x4c43448989493155448c44a1a2524349a84a8949a298942b28988f65144a8d113343420d21146898a294e968868899c62fd110a28a344c4c4bf15517e2fa760bf1fc1fc5f0f61352543944aa42434214399a21383a4810e538c484d10e32545fa2e0f617ca90a917f28e8b90612e2142d82f9762ac538408e91cd3f05b12709641820c6708c19d130a310a16c4722d1f)
(k 9 20 0x1130810198a3204833bc4f82248329e2263b9310ca1122f9521de4d8a1850d1d1435148308326c20c20d2d44d2104383b9d241a6a1361364093510608525a419521dc25a548849452522128f92d2868b825c429521dc4b4954fc514889de71854894a421134b41dd1d3bca32fc26c71896822c5da261d2989028b82ca5654545c8892d25442425531081534364849594b438ca6a5212a4a5453bc4442823083a46514e26c811132248b145252222968a2a9a5d822cd925227644946908918bb0508a19b2a290607722d2d0771cc4b8419462fc28ce30712753531428a4043388fa3a14616c348ea1ec1de3a93623e8b82048523e23e548a3a5a5597e22c5da1a0e6364978898892d42d88712a2fc5093321e9890928248424289aae0850f6989b24742250d09909f202555292b24c52d26c47c98956262262899430ab47c7f05f9131ec434832a438c7788993121438c428774ec3bc3ba3e0b62623ba1221e404610a88ee4749487b90a42489021d430e52044d0ef47c3bc852621dc4a4614b426c7783987f0ca808808ee4c41dc2acef20c4c49f364a30a710a23e3b88313624647d13083077946448a74b4224779434ec4c44191f07744c226ad9366c9166885195b2c610e918c385352310e4ecbb098a463989792328ca5a260ee11228c27e91a3a8989710e12c28c7b0a30ee39844c472ec1ccab3bc2028983b97626255848c518461768994347c5f01cd2d07316cab88512f2526ca863bc4bc8492728c10252c55c9717c458218ce0475149085d8754b49993f066398848aa9313647744c9b12f0e51dc2122d8e625426c9711d0a5a2623e8e9314b447d0914b49ca30971ec4752338cc7))
(br 77
(k 9 18 0x349452ca132869110991460a159486a021a231cd91d2ac89492d035955564d112d31c90a7a1294b4455411212028693d0e91570c75548aa521a22825852121a6c8638b12229684f82ed674b4b0880a1a4f46965418a9096525a3454d0555575548a90d1a2a7a8252c434a6890aae344638aaace998889192529e82750d2524645552145c1a459d29132968908909b2444748991411a49e91906918e96a7ec08624b48e950459c1068bac618aaa890a022b52906b2022b44193209f304b10c73641b22421de94aae5942054d20c5897610222e4c8b12fd451112524b4204284750bf2c4364c70c71064caaa1de3448688a98e3389f95712d1324a57f29e18eaa822cc516a12d314c120c9f0b125210a4b8d940412d45c90890a7e27e3bd3320cbb5651305092d29a4c859c8118a10145c72acaa084f89e84ba26638aa9de2ca6884e9ca948a189791a10115a2acc712e274454c118a15a28660ae23952902ac7531c72932ab87788798e395114241094b41768b86391713a2b52912917e20c879a243455aca4084545543649e8a115643c5faca142364b53442b46288a94240a523aa6213227e4c4999570e553c254394868d621d4306b21a899822b416a29663aae2ec588ee0aba662665144a48baae43d4313f12a71841a266084c860a861a29890d2d42ca2d44f4ab9823589921a4c4c724c45402e8d6264e54641ad13304988899311820c28c8692541823586089511c890c723244cad1192c52d08691927a6094f4440814356525a254264d10448d1594b51112c4bf0224d1132188688991dc2b41d4d148444ca18d12042d44c93e132204c706913310a194992622350d3651d)
(br 67
(br 132
(k 8 13 0x51422a255171153bc17cc70719a67293228a1134ec3151f45c2020eeaaa3e638629ca23e28caa8ad126264ef1170a2a2eb39431453bc47cc718a96a8222e4542b4204a10971d4ad1822651f31c454454c1049aaa5688d3445484f4ad0ad344e507118262a5211220c6389914e0e345c950c71164fc24d17176568e509f92a20c34cbf04a98e778e52a453c2543bca917455c9d8ea276468b2853881254548a30952ea5684a91a8f9a28e8a0851899142304ef0a131c55453c8344d11)
(k 9 15 0x96935146252a289493f2429e820d1f2fc514698830e547c5149e95ab382fd2d5840b39468fab20e51a231d1f38c4a5455541554a51f08f906a28949c64454f0b3aca2ac4184c9290d22aaa28aa912718ac8d928a55d4f1592524b4ab94e0b18a6458ab0e520d1f4045045d85da7a2ca8084fd3d12d5344fc3bc99222418535292b40ee2a8471065db2a22e4a42fcef12931d5508aa52176535210ef094a4256a7a1621a52d0b11574a50111f05090290aaac083452308e2d44e863942254364b11d44caaa0c72424a44caaa4b459029aaa2fc6712d252284284304ef4444685a9522aa4b48a9324189493d405590b0a2e3bc2c66388b1022c411a459b224cad13f34c2a45683b962234bb0ef22e4842a4bb15a17658aaa129282548548992424a51712931d01515130a31260ee498a31644a8ee6391708e89831d1f07292643c93226638ab254698d60d62c418e609127184fc9525a8b8719ca156369822a43b8d920c26444824c952a4ef0770d91131ac0b225c4c9b2718458ee6395a050d532541264aace608609162ce47ce504a854a32608464c13953f2423bca7055c35a8613d55ca706b38c7792622659c304e3101126aa87789350d3b0519de38c4544aa261021264c8a32322a5431435552d0a908d0931d4ad07f22a4c9b20d62465392648c4c8650d6458919c615a238729462a612635835a2614e3d8a309314648c770c114671a9624650c4c8a343c1fc504ef0d6246539568f9a22a62869f8b504c8951fc34c4a92e12a428b545c2d47716514307495ab28d345ca78aa8a9a868991621e1fc6c88916a2acd104b95a3444a88910a2d52106c8712b444853c8b2c425c990992145a9de0b1254358d30d3214418ab1122d4a92fd1d))
(k 8 15 0x23a6893218228c444474969333449920c5889d0bb14d2c66889f27a4852920c5891128429a9f91713f2344c89f66c11f20cef0778ea1264f90d31420d1709498a434a105904708d1ac328a11d44f98e4b8628a1088890a52509764745889d0c711534499071a9e3bc3b93127d2305da4611a4a48c8993442344592e568568969425a42345542847520427cad4842344f9160775144844851f0814c4b0a7e8b8888889428684c8a1344d307789527c5088793a1161de368b094f1133bc9893e22a28a44902608448a112a38cd313d14272844c952a4116a184a8a623e126a18d623e3b8919c610125c4992344cc708113d2a44749f92a314bf0a12a615a1268993d1462244691d34416c3f8d10d122e27c448a11d4c105690215a46899142a282ae888ea0eaa69451114546086088d2242263a8a2a5e56838cad264c713b1de222b8860838cef11a508894a4c51cd09))))))
(br 88
(br 101
(k 8 15 0x878ad1350910874ad1125a0c64d92125421c4cd3510124658c27674a6aa4848d3541c41c9b0a348421d4524216c51888922122aa9a626c21c22269922122518c64cd2b27c0d2808a29221029492113b4d4a949c2d45548c93e13e4a8730a91f44381d2488ca0e94445487490e2642d4156749222ec6908d23e3e92a13b4649f4d41942863a447ce321c47c748238c655858c408c62ac9b2545541d240874a8e4a8fa1b20632ac719330b657d670d35540ee699230fa7493e958b3854a7a27c0894eca68fa1124da561522b5014851d05aa7e256a289312b11512b554a289f9029389d9522562aa4fd5f55c9f0bfabe2a571088a7e2b22a488843902699870aa91d28a4f895a5a4455f59c48c4449b0470b6318bf069a3a48c8c92d12d49c8893e25a5492a0872224a8568c615a12a2b4870f70775145a97640824683a5a0fe43854a7e1549f48513)
(br 95
(k 9 17 0x772221a446487474a482d8690694cca988ca867581fc7d0be20243932222222349221d650cd914a049132524d313625a1a41a48c8fa52421d3b09b3644ed4318c2224b48738c8e8e30ea4d49112908ca5a6990e26c4d44c95f0e321cb90a790ea184a945163364439490874ec0fa43a2231821d110871f51322c26c2e44888722cab4ac2944ec464815d425a248932545b44a54512d1b28e8a083a8965c893081294ad0e327a44c2045e49512625c52af60d2254b509aa9e5c8a78b50bb255494452106909d4a44a459cb92262944995508712614321d770ce2865d5471ee8e856a429d82ed2913d10f4d4e31361c652829eaa9c65c84fd4f09707d53ce316a8e89d9260955544a47d44d1111d0489c68888b13b24c529131dc44c8c889a4222a948b90959022264a8915143ac1f5134444a446d112429d85c85c89753c7b87712621d3509083e8f72049b15a2ac21c930870fa4c83b83dc458a638c812451d364ef1151134a41323e88712223240a3a23a2e535045a8a04aa7e52d7513f50d1d14548421ca2a6a28a1329a9728f83a53517224c12ac88b55654908ca8a1162ad3522a28a51c10eb3895ad29a8448e955459ca18e9282112aa9228e8265352e42ea3a51d24252a760308ba21c1748111e5d87713a0b90b93647505d2ec8b02ec8921c5295a96a2e0305353ac49cac935122a28d208b10e9391d10712a50cba8a296a10e122a1a6a26a62843a7a34834c5b12e0f64794a14a34c4387497623a458ee9d8a98489c634c50d1d0e329489a3e0814a42e8912ea2329a92104c96a8e9b204a8fa8e85145d29436440a2628a304874b4a9)
(br 105
(k 8 16 0x13ea29210b644429c7714928c5082524b81ca839762f84f9c6a28a294e52813e629c69d844527093a2253d3527a4649108b9c607d29c1023ea224ed2b0ee8e8284970811a45291121c9691f1422f87701dc951424387e1fc2769083ba2e1ca4b8f610e51821c49d1117f24e9693b14c4ec9688e11d3a4a691122e3b93e8982ed350528a74b44b477053a5a9f8909422428f895a3a0c51b45544b94717690a2218a5154909392d4ac4ad550d625c4ad4712b47448a6a14a1c69aa2e4588a89aa9214e2ec1dca34b43a47193d4ec25c90a2647c47d1d394b9)
(k 9 18 0x6321c3b89a8a327c46828d352441464f8fe26a0a62843593e17c3b9160ef28c8f06525c22c1d49f26c48c4784791f19c18c4649092323ea394308b21c9588e05b10e11d672ae4d82667781f5574ad1d09f1330c67792303e93e959723b818c39a56464a185c91e47d171631492562869087592a2384a54529291823a768383bd5f11120e90819d5f2a424c16c8705d11c7718912612656a2e2424fc43a46899760e624e348548a1a3e23e9e91d3ac26c4ac8ca3a3ad2d0ef11d4ac4d4eb1ca8884d4a993f2542a51d1ca4983588983951311e968a691d4440ad9ca89a5a4ad4504aa229390f1335249b0470899363588f0ea45844c80a8a14524d1908f44423c359454b425a25a8c93b59d1d06b1d29a9d64f812d24d5f08f4ec21c5b12947c11d232228984a8a91de25a8b94d2221473bd3d11f09f3bd353ac50c55c88a264ac8fa3a5d98210e10e57c9192954c205330a291652813d48c8b444b90305331169383051326c9187316d2d05b4ec3b84d81ac338968d2458458e6a694211317412122ca10ee1cc48a9a29a879c611605b2852f27e16c4a54b26d1312d05b22d5321e29a4b53314d48c2464590f38d1127c2ea20260a922468f92d3ac4d42a4c12224a43a49d80d6b38ce14d4b51744c9f24c0e649824c9f2940a52849f22c2224584f8f65c83b9363ac9712b07b07d1844d416ca71d413617253a223686b22c3bc7708897224e968a50971264ec90a2608e0b69388722c9f09593e3bc244773dc05b1f4870650ee5286d119244a913d09da420ea969721d25348890e2264d9ca5198a11e47c28a4b47785a93e25a3a83e9014d4eb04d83f8d629c4047d07d23c69052507395110a947d2704449b126358959c614e1ad1f11712b14e458fa8e98207526a7788b0970e322c8d2e4ab))))
(br 101
(br 132
(k 6 10 0xa11329f8ad31c2ea4e4449889598e8a827a889414ac4792a13f254a911513d4742b24a9154fca69a2142204a69455240fa548ad2364a53d2324ac991590a94f449a3a11d4ac81141252465230e9444e5)
(k 9 18 0x274950e50ea2d4958959eea6a1a4049e915262938b19230d13644648d92b2044cc8128d93644b4883033ad2b193f0cbac6318cb8a327e20d8716727e4ac5389f34c58d2349c1523645f53313148d272763a54f4d4292988e502687527a989674d41674f45d53549c4d53323e46d010359ca4453b0988c74f5151354354107b84f4e527e4c9231a61a640a4ea285a87512928a408468e30ea0ad2c6395291744ac4046cac64c84b4909315644c458d2d504949029384bd630a14ac71a220ea2049326c13a4b44b45190158c1a231d630e5565290a344459c72827511135344344a14ace309aa0227c9589aa8e26a4084fa22698a789493e91a4e4383dc9313351c9a899aae46c9183a91903aa1a48d614fc568d126a17e3aa62132119344750b38d6548e94f420c18c754ac8f8959c6b184a83f9523941b2339573454f059d592d29e868ac22ce71886935404a784359d2229581fce347d2704f13e2666392b0750e31ad3f0a397e6889386718e3184aa2227e394689269d89f88324e4ac4341fd671d29983a459d31266be8998e91634c5590a94345d1271027180ce688c724257d31099abe869261322d51126c4a447c24c6b2d427c7108c8d618e8f9121ca4286891a1ca1b22761b23aa7e0ea4495722a6892206b2d43451f25423e40871a8e28c4984f51f48cad09f11a7490e1361591022653f1122b49515f10e908095464b38894fc9594f15147c8703656711a43a6a0871d421c8126a539a22ce266af8b19574ac0d64389e92656488a7e13f28ab1a3e638e61022240974ace52526083a8b514663828cb51126884ace53a43dc7491a27c2249112a1a21a251d2b0d14349903592e2763389d8ae4d41747f07f48ca91f51d))
(br 96
(k 9 18 0x6904ad151a4429024044684d49f08323eb182a497a8a31c5aa0248c4f4e54a41232a672a0e2fc71820d5917e95a2223e0bf215270bf2329689305f92747d4f10d4442fc71a761265396711120d2b0e51a2256949c622224cbf12b2760d138d6740459c1f471a22a7838c932764453d0bf256748498539162464d4d10bf31c54a3e43a3a13e10e27c6b08723e1ac9e8e929c7308513b2a64549325a98818e4ac1a50d4444f480a5209ea520d6808ba2020d67291a25688931565271271292667285690a25a49d452044b4448e30851c6b2895859c74a56428e32621ca4c56521a4089e92b21a88a3a08ea622628689895242868a2a23a5a8868e93949326c1b4468a0a5a1a42647504e03592d08f1b48f83a9a24c872a2a1c9315641ac3a83a90a4b51d045851c752642a8710991b447c8d16c4748a88f92d1d46905d8ea264a14d44d41d44192d1c68e8729329185d89a89794229ea38bb3bc0d69785090e25e4693e0531761fc8722d112e447c7193d1a25d410e71a9a2822caa688f8b2a9a948a2a5a22896851c918ea2051f07524d1d08ea3e534a493d15451463896aae22e49846a9225250a2a2560a131c3189590227d15445090e30851114f41d420c4da7ab28778e3106475451742ca8f8b2a3216534463a7a2221c6949530ef48c8509491a25240871a3aa290e1c621c9e88fa3a5a80d2b390e23a16721d0138c0d24e88d1522e53d4d408694eb3a3a1de475290814d44d48691a2d4e908e9021020834754711d4448509910127499a6a1de31c998ea11143447480a6a1d4e32fceb)
(br 99
(k 9 16 0x17526a26a2990e1cc4d45d4a50a2aa64ec625631cc950848ea316a0a5a5949d9292949a94627a88840899a4e1a20fa548ad05523e39413b58d1f4fc914742842848f91128c284934246b09312923e84ab62b649c4249a84d52d2944b51d13d4449512b12b1124a4a54844ac4889ea6624c6b0631110732543ac224a54858b09356c9582c648a3a49c6b59c1d6918d114a24c1244c88522239852a5e07354d211091ad1f29c11c11c1164a9221f5271232662469592727aa28405532667589a88114635a0e26a12b262968a32962629094a11110a3991504a94a96848c734842564aa761269ea3a07312b1195e42c69fa3e29a3a4381168e8a558c242528be1262953b05d94a2b49789127a3985286b21d451231231161189798b24c2229194b1222b4a98a62a6ad9d614d4bcac84bc96ac622aa493124c132499114f42b28f88fa7a4c5531630e60be8a8a510e51a127780a6999220a64a84a55326656842463264888ad8319534b48891f2565280d68e9223164ec8f95b2949303a911244424224ad92b4b44994a5197e16a1522ce348548a54cd2d00d6568e5204aca66102398398808c65290a2b623a2ce9695758c1d5170989229789897f20e999262ae0fa9693d08111a4254909694a9884753120e49aa60d6256988408a52628e90d3644a44cc8113221c4cc4cd272122e83994a14a3949328427c4cd2b0a13942651d4449b)
(br 95
(k 9 16 0x6c8930691262e4850a2a4e2427589121221259c98a2a0eb454a2a1a09145426d0d22e2b5652041d61a44389151c499311d44346891508aa8e244a287d096a4e4d909264424514812a4434b95640ba6888f90223e988930d211f2626c8691332647504ea325242545d43893a6c8e90d20d21226c93220e549d60933444e90e1224cc438e314613222c43a560fa0ea34ac62ec419729a82144093a2b2548264eb4d41c44c8ea2b5290950428a32444395217227e4289505c916254ad1d4364990ba9523486c82157f2ea12210a549b22eab203492a54848869264244b90711321a4438b91526ca6a0b91353444c85192a10a54aea8f83181066c9226889a84d86b214a912a2a6244ad056aea7184886c9ee519020749de45cad07113227a8a895136689268e80299d69a8488ea4ea1a17205f28d070e329c4388105d896a8e75909274ef048a6a0d94d45517224e4ec3e89d1d64748522c14721a4e8bb3ac9584ac9d49c8e9092551111713513138c95a7612a514931310718f60c651a7624d1d03387195242a1a12a58c408a915113a4bc49d072125185489521a71a3e07d2a42b4419122b4951472a4438569022d87505b0ea3086704494620cbb0e31a420c7593a13a1a23bca321a498418e314625228e869de152908bc9311c6434812152d13514f51c1de3e92f4ac3bc95a3a28e49c26440a3a2e50d444a5)
(k 9 18 0x26a4a49891d09508e9de4389b3640ce8e92926a24c868908a74c4a503e9d64c5490499de4c45290709323c95a760e21fc3388c92a122358a70eb4349e819c930e229d1d47c244474529231d417547d350e52945b0894b448c2445185a8911064f88b0870870d12443f8e208748d4d47475043a464284f8a690d0e34754722a12e22a4b9d221d6326620c4ac8e9c69a807514d4f21c7192b1ee9191a0a90694c483121131344750349060fe3aa56529b20488d628c5b2641329a8a289926a2443444586b1d52b08b29423e5388fa5a4ed1d1210ea26422d1d07529468a8e0a1264214a506b08541c4c88f08529d2d29210e25d3b394d30b1a1a0e30be1fc8b0754d48a8a54ac21428e4acef23e908718b39de27e8f8a54d425628c4d8ea26a4889711a22d0d365112e41ca4c88d08d3444b46888f8b6214a507ba461ee28c505231d41c8a08d10c6529b225210e24213624cd1364252498d92562968b89547d1d1325a95a29e10e17ca7a0e58c53c262529424b44b4ad2225387b91710e11f2949491129c23408ea294a83b162124744d4b912114e7b89aa0e29843897844929172838be5248888e88ea220ce1168f91125a528ad29c9da5626a11a14c234499061292849a93b23e3a9d607507147d352e42ca4552942425a53883474d10b90a322e17c478573bc438a896324623ca9a3e11f1192a46890e3bc23c338870e923a444ac92147d470aca3e4851720c47415cb902f8ce25aa39172952b364bb)))))))))))
(br 119
(br 106
(br 136
(br 138
(k 8 12 0x8e8af8b217e174439222fc9d30c474c51645a8164c313660ab208135cb10a7895a922fc59162b489f850ab24f49792106ba922acb49621860d757d4915925a43982348759462c45f92217eb689b095923524d70eb0b517e48a9e186285590bd12e2dc35cb14747914f13543c524d74a44c42d5471592c24c4b69510bd90ea3a56058a626884897a10a246518791222c8918c335c30cc54f42ac2fca705a95643c870ab24438c5592e0795d410a2c8b1942cc83eaa2518b6a522be4da9e09110e25c4d95147457cd715f18a35d2b524b9)
(br 144
(k 8 14 0x12d2d49a85a962524690b227635cb10951d4b70b728c35cc70878fa5f89a9863c89585091355431c6186d0f26ba5207d0932c44aa3a44cb48a50eb2269489595505947494ab26884581c65389551c6b9d61f44d8a39591361fcc30a11368998230213d2ad1d11a18616130d2907f2aca88c529435ca708b2aa5882c51d524544544a52aa29e9a830a5a214a13241b422c3c9460438f2518ab38c608c504388e8da53ca31822ac7507187d3045194e29610f4d41b55553c3254913551c28c55a7a3f85581e4c9296252879c604b1e4a31ae4b84b5612aa2aa3989f894aaaa7814e95a3a35c2ad3b29e4a4474c55241fc23a918ea1568f8d7123146538ba851aaa1566ba9e08753c4b98a9e8146aa8ea35d0d21426c12b21c7528c0c6474a310e2aca72d4b9)
(k 9 18 0x13d2b24d45649a89a96211d3453d2968c89e94b24423aaaa3614b1e455559262a4851821d3f29c1d51b13127a3f97225207d254c902f4eb186508f235c2b23c9024741d429c810fe5c82051d0b55249487599205a97e4988b13628c23a519d63c8d71725882e48d85c8f25a9291553248508f4f4979230a75544fca595552429e3ea6a26a869722d40f62ac7d03e8aaa76bc9491e44750d2fc35c4e8b15a41262547189d1e4c30c317e23e35d3d09523e8e92509714e2fc92ae227629e55a6a6485c90d12aac922a889785b48f16d35d3d0fa27a4883ad25564244b90aca0643d6902ad1b4c44a53f18a86844c758d713124486ad22e53504d8c313d122204eb172a890d2b2c689e8b913d44c6185e47914b26a64864a3227aa49693ac32a9faae13d4fd512b209a314a8a1a25e35c9d9592561629aa06ba9820b697a3c89189d8a31e55909a9265289490a0751e4b50248b5565310790ab0da43c9183997a4284287510e2044f5232a24d44ad470a38ea3c9460f235c51ca343411e21c9e94611e558369365a972034b2a14eb68ab5a409b51cafa628c887a5212a28e758509861424dab221a21e40972608609130a31d68c8a39364745284e96a26256569050a262742f4eb23a3c8215790a74f4b913d106949a20b9284608214c12ac498a70da27a3143a8a72a22626092a18e344a51130e630c5286397e4e84988f16e1724d8f20b91e50d3252d)))
(br 140
(k 9 17 0x18429cd108312614e1c628c7d156588419325a8850a2a3e14e2252d0a340ca903996e2fc2dc59c8728c20c8f0b5146264588909923ea262564742a4b51893053115a4748684a91d24244cc90a911e435590a3a6226254a8a969492064d85151d1510c21c443c23c750ce58858a625a85c4550a713f25a558a94744545451d2c427653a1e6888789d8ad21a5492d2dc2b42ce969312765b9510b74841c624ca90c2274a883688513a969561452a45b89d2c4c909d92d2dc3f88f0ea21c5fc9e95620c38ca7304eb023c86aa25a89d09693ab08a8a2a13226c2ac890872744a84d96e60823c26cc12d45189d112484790b5021c5f92d2d4518854746091513a4c90221a27a3043f8950c25582f84d96e2fc9d0c148428a4b4612b4c930c30c43448c712d424cbd02dc4990eb085ea622629785b88b44ca906909321c55a4222613123a548bd186b49152a24845a90213214e4788b08b25c29c9b09b2dc26ca90852064e982054a5a898539820612a44f4a70752b5211314bca89920973164984996e0970f223d0310355c2d8a4ac61dc4849326c24d23031ac648cab226589ae14647c5393118622c4d89893d1155644556d23e262868908c15344c48fa562b20b52ac4c89994e28d470ab28e26c8696e968ea10a12d4c4b513325aa884d8b55145444c52d22c23e434a31363c8989528e85b8c31671e53d2524ac9a88a93d58c4581d444a3e968a892d4c4a30a39c61ec99855d671292be989460f68f94e04b28c8f43c22c2049191e2b614647a5a1461b428c7947c2c423d4d08f1a4d093523e90828c8f2a4ad0bf0ab0ab4b48516206112e24653916156478851369099214e1569784c98612e2a4790890fe898b135cb9)
(br 134
(k 8 13 0x3699219254a5a2445a8bd22a1823ac3dc3052f35c8a91d5244c5592a21690bd544292a7a2a1224749b11516a5fa6226235d2d131564609722963042a53f0a944c7596d58444cc12b22e450a5a182a88a4a2a94840c94863a928e8949420b7564a39311d42fc538a356440d1d1d447d4d11d11f25aac95623a47c969494a4b914f0b729a54896949136949ae1312ac534319ae5c4948b93042e4558a5136182618a492f28e6b84a4b953c4cca48952ae8e93132521)
(br 142
(br 104
(k 8 12 0x874a4519551521334a55905f97215243a921363c8bc8a485191221d2d089564b504b5295842c47193d0ab1352fd67246a4a2a081524448990539722953b2062acbf0ab2f4224a324410e8a8b70912fc7903c88913251a5a0932fc5385e91f292518ab0a713628c48d1f07d0ca499120ee26cb92d55109eb1213b126588a198ea19629e96140d791032764f4c925212b40c5a893564564589293021924a49355456464929152192294ac89529d2d028cb10249165c8558872a46d0a92d408b28c41a062fc7952521)
(k 9 17 0x691492d4a889d8af82049110a9d85197a47d51055a9228c4da2a07b8a716e429462ac204a508526c5aa5a5c85e93b049a364fc266a7a76525690f74b4a904b4b71c444d3114a26c5241432dd2d0bd454a4ac25c82a44c48a84daae49ad247ca496217a04b96e5e972a883f85389b2a44582aca90a92f4712a24b42c4b910aa2a520f648c126538a30f625a24c9d90e2064b4a531424c5196a13d20cab053c6524c4b4a70a555cb709e96a4d82921e421cf728c2aca52142ac9713613f0ea2929590214a28ab5a5248c3b83aab2458a48bf12e2ac4d8d214e25c3d8c31c69d85f84389990250caf95928c4acc30a52ce5589b40c2942149995725608121d4328c28c204a50e32ac0e64ec4389a1a4a7081246a484ecb74a444c95ab24585b84094e4da5a5c826c9308107f1e41165f85c92e1dc518daa485b9492a410e26d4908724cb517d2be2e438d490b712e38c45ad22d53b04397225c22cbf0bf24c17e5aa8627a4d8ab40cb14842fc295310c21e427630627e5f89fa7a0b124c1f4ab3dd491490a72c4524bf4d4910b11264a8610911e5511492d24f4524a78ab0e2589592a4958e308b3dc418c31672ac4d829cb11f42c4558ba488850854f427657c24caf94e0fa559224b4bf0ab13654a8a0831364b4a9038962a2a5214e2955512a26d2d094aaa26d571554aca894f1430ab29440c971365c8ce94f4ec214559290772e42ea31a5cad2604a8a769e8559332a24b457d2b28e48ca78a78ab24c5450312d50c35c22ca718a093314772869dac21521564ec4d90a24c53a620a72c41864595a12e3c8638a71565484b90a26d49484c9))
(k 8 14 0x4889d0812c56328c5f89fb125e8488a14d4b91265642d2a78931362fc958b192b1ae5ca9214731e5655f21e608478204a321449840ab22742e4a12e29689585e94926a48cb925a12d1465c8c343c09325c558b92f49694935c4c45c90f0c335cc14a44c44ac418eb13f07551ca89865082c4eb43c2927b85b8b51e4d7061a52568106508ab292619311ae40cc112b29e142c085849e8eaab828d4327a53c2041d50354460a1e2bea484b8a70a130cd715f2b4b948410e14e18ca7896a52264a316e14753ca48f6262559721724b49b0aba524b498a2614928c488a38a72d42924395610e638a490f2c42ac544a72e42e5210b94c44d5293acd1)))))
(br 100
(br 134
(br 144
(k 7 13 0x14a2ec27c224a5126af9251a4818afa5a27e8889329c6c84f86b94eb8853896912d08d9182b88448bf1863055f089294548a214a628498a70ca88896e4a84ab0612aaf8929124d824a5ba2630ca11112e431a889251412b21e52d161334a51d418292851cc329e284e5152222584a78a908f28a3094a1264a8d90a51863a8b92ac44c2aaa791344453c449ca15914a8989f99a31444ce50a535c4cd1d5842dc5284494f3948f9d230529)
(br 150
(k 8 19 0xe550431c9982fcc72b2529632965a46c93326ca1953282063a062ea9995326d952541b22743e97e136364b4ab2928ba89d2e462a6200ee4a9535c45fa624bc9b2c2464ac9350f72943144489b17230439a82a288c81b49525eb184c84d0952249498212a988a29690558da63ab22962624a850ab24e84c48893a5f9860a95841595c4b71526c8c11421b249452852a8a45d3109518214a458b9152a0830450a6a1d47285094a50529334222b39612822e24c44a860a824a54b04c547296224951e4514988528a95049499a28a1c4989413dc4cc524a0888ada498a0a8a18261a5e6b84d8b08508995c4b71522fc2dc608bb14a2a4294610a93143347517a17626cb95040c55c5532be2d2ac860a82141515170c51b25ea622ae17ea184bd6155431d811614cc50d350aa96e4d4204bf17ab889a85fa86608b0a829482dd4b2be4fc2dd691ae24652cc715355c3054144513)
(k 9 19 0x6b92918d13a9295505fa824c4a513f44c504950c25e44d8950c51c54114208d505612b213523ab082e4ab22e11a5ea8223a17aa09714949101124aac248a3217a504b88b8a4a0a92ad794c440c45c4bd25524625192740ab604b89352445e9413a5450604811522f5450a29815248c922077274aa8e95c424609d2ad0351424a5497a989115d440c14b252b489d4945e8245694d53113312540c7b9ae27e4cd130ab0c31ae818bd28aba82254109d4d48c931254c10710930a09269985ca6a4943dd291820a54a499942ab85a52947c5144641228ca6a3189a96914a5549904d8bf2944f84c972a084d49d4c46349885ca323aa06668474888fa2225645651324424a3e817e3049d4d41d58d0c6a364a84f8ab5d446d250bb4cc910ca84aae22f42e9221f5451251523151d4c463428e3aaea494ac9492524744cc94aaa18218c55a8a4d827c7b94b12a264478972f4458c113a0753dca292f12a5585593629644ca296e6b8274988a29125b894952669b224a11d2ac3b8b9524584a09494cc948066ac27ba5214f4a48ca665242442dccd504a2aae498abb022824a42828ba8a8f84d8a715629426cb90672c21dcc340c514a1052ac653c44d1d444e5)))
(br 142
(br 85
(k 9 19 0x2222ae7ba5a3644fc51c9dabe4ac4a56113d59c4f481aae1491f46ba9e9084fd210bf23248435d2b1d2a08365214c427624d212229eaea1ee3642ce9f931485510bab0a17ea4844ac21ee8c87ba9e0d61f4b1149172908489d21529e8ab9635454905ca929097905ca42b085c83eac68c8a996953c31695949089584242b095159c9497e2565e455d293a446c59d8114958458c58d1b2a29d89f9632a2585574f48509f9d25451f5140daa082c4a7a824644ad61514889311ee2aa06276ab85d90a2ce3dcbd07d4448f88ca8a4885da5aa8834575424908276909111b48f8888688da35d0905da422444453f2a242a7a106212a99232064b4a92542fc24c6192313d44481a420a95e49488b0e62c2448614b4131484ab8730fe42aa223e2423ea1210642491131089484d90498a8912144b082ca7a908989224244f4a906b8b68fa908c22824ec959313657513d13d5e44a49eace1f49584849d90a2f4e915747d452941062b4d90711215d43e8951622a82fc589220ad154f712a167244255315d490aa22c22b46d16723e179245192923a4b09215143dc90a5a9a8a783a541162a29572a215214aa888540c2ce4c4bf3641ac8f87d4252509b18658c5244885458b46455c4acab96d292ce9114847d1511221f49515113b53c1494ed0707d53c8c9eebc84892b2c40894ec5253f18635a7a06d1031ac429720fe27cc31261864a88189129c244830830fe5288191b0894fc9b1291ee2442c67b925544888951f567041945126ab824ca74ec5154908b12e1fd1b0974fc1629fa2212630d213a4e5)
(br 148
(k 9 18 0x388235212b41f4bd0d11d2242b081655748448422c794b4234d95543895a1b215a909620ad484890d90e9514bd1544c84087d24254827c4da825b41f4a929253c4b4a1ac23641f4a185cabe29e1fd494840b925c9e9512dc3a49b1511d226c24c812b4504a908d27a2ec4f4a915a12e26cb94854509b12b55ca7943485450a4a8a8d9331455a45152d18714328a56aa213e26c618bb17e2e41f4a914c46ca88bf1ee3faaa4286c8215416142144f5450fe10a6ca421450e690a7647c61471842a42089484c724c184a88514a890a389312f4484d10bb05720c4b8bf12d26c498c72a4a5027d41214514b10f25842a58104f90a1cc46d3b27e2c2186c38f29089088513e264d916110a2a444a5a2c24850931421254933085162a295108511f2a4cd0589022d29888da826ca4a28638c24c5287189329c448a193e258498908bd1f47194953c22c3d89711924c71a7617a2ec0ae5292631d130990b1224548b7106668528bb08b27c25c5b88b14e7184ece32663d97222624c4847d05b8d64284f9d24d85c855c7f06727ca50931065b83a49f26c26cb130ce5)
(br 139
(k 8 14 0x8b0ae0fe5d889136056aa6669491494840a518444aa6968a98b74f42a65b8bb3644ac35d611411b2b395528652426c9109116e9e85b8b39434f42c24ba7690a8a3984984f8b10731065b8bf54c2fc8b11b09327c398832ec618a9941054aa6a493624a4496e16e9586295216e5f83094926c3b92b17ea089b24224aa4962302505190b111256a8a0c31ee628628629764f8548c22241849b0852b5612042248b1222642646b30c22cb712e1221622248b27c1164f87f06925c6305298627c7304f9122344589110a5d84292d2924d972162294214b70e6226458484b70a096e46c8485f9269d92e12b4b48f93b30c20ca98a3883364364c3a5610f36543121524262a994325c4253b27c21e9695326ce3)
(br 94
(k 7 13 0x5f91b25c2dc538e64243e8912042dd6f0bf0a74f44a88931c31c42473122b084b8a518e42448a364984982868496e4b8498b725a6386c84b926568585232a4eb0448bf31c2948316e29ce30730732369e8e91ee1ee538969450488e65146394a4a9760f754c176a8a262ce44ce31723a49f)
(br 157
(k 9 16 0x3145c94318e5b86394e16729ce30c70c738c38c3994e498399030c73ac286358334a18e613f55d1322cb70b917729c638c62263d8908b70b7053aee2dc532046391324c1625c845a8a59c0864590205a4993e0c62b429e4992116718c9f94e2420fa2342344aa82264348d624c3d96e10959c9093e7192e172053314239723dc3991654c2e4c327c2e48c844c775144a8408ce46cbb0448bb11c3b86b31c50c298632a625450c8b29c1452c4811450f75845294e46c29cc724c14509f484b90a91724091b22c18ca70a18a72564587b31c27c50c3592129c8d8c724c9757c08129e908b91313349e8a60e924c318bb09722c1d25b8a71cd430b711624d1b044a86638498ab96327a544a296e31c1e44f952112588b91a235a1e0a60c6718264e32dc44cbb04b9c61c63d94e30c28a2e46308130c899162a614a29c48a1219ca8ad27185c9760ba9c6bba7e1515848b09316738d1b53c176116538c66389288518a1c64a84b89294e63819cc72942144586b2e48901261ad1b2342ec7709105392249aa62365848b20422cb93dcbf)
(k 9 17 0x24425c850a518e12a5385f9369689f94926648c7713f17e43c136a9a361c6a7829d3f48d1105cb0e48c50d0f27c4cca78292a29552fd3f14543c91a0617615a6385697e26c38c9194527cd90b096e0c212a5384da7a2246c98e2127187197e1c64f8668c7153364254e32b4548638bf0f72a45b93d46c1ae758951ca31442ac229c810a88d90b73948126c13647c968d92056f14917e266a793d16e8d89994730c25644ca49161124d8aa94e364c7081a820b747d3f05699a29c72a6a5246145f91f4f4e369c2828f861aae11955c505032141d272a9210a888898c51ee1166184597e27c3da5a1d23949b2e44f45688992e19a2a4528718ae1ac22cb92fc2864b93335c4448194e14f2fc9b0e30bf2e4c3087a66292918851b24fb064c8568a294e15326c4f8a509b0bb27c4ba8a29215a9694e30c730bb1022b8b38f706922253a3611129c498bc9111b24f4a50ad14e484224bf27a4d98e10224aa4840a06444b10728ee1ca3489689b1764284f8a508926c58a062428897213e2664d8928a1aae36450d4909f14e2623a4bb0612a42446b89f3156120415241cbf12d0811125454929c39a3615a08b48ca71121124d87331c51448840c8b3944d8ad0449362ec852e43f07b1760d2538850a714a2a25685d89b1572b44b42454929d451cc27c6c8a90911526285449f2b427c5698615a5f8a88771121266294e4086182548123612a5397614e5f829d1b2a45708912228a4581a48b2944d9722324c4889491b20d9224bf0958a7126448a908926d21089254c714429c29c1f4a915a408548a491129c294d931c0ee4644b4d722c2fd0306b4443d8359365c84b4950bf40d1b2655f))))))
(br 132
(br 146
(k 9 18 0x668a2a422769eaae252a184ed5754c46ca18baa76b385c455aae59c90aee27627a9594311b2526691357c5149d94327a9789089717e52ce307b2ec1a4538a122c55a760c50c55553b67417518a71a7616e89b1e2763b8a99432261225d8899065e8276b08a161409744d852a694855929262d68c193b48444c418912f4d90971591770e352d3b29c4d8ac855a765f8294ab4bd03062a76296aa94726212926c40cab4bc5f53d08d156294a9aea88a9e1514bcaa8ba95154c4bc8992b113256948a89312e2a9a8a16755caa9454ec5144f46195531c55822d2119a7195351c2aeaf8a28afac25553b0e30a14849e8cd51c1769e89e9c620c55aa615630d2f11c62448494aae27aa89550a99672be89828a5e4854516118566c44d5f2a6256559554ec730b0a7660c4f498ac62be5f49da062765f4e313128a4f553090a761569791327a226a9a220c54eca985f4b496e89a52a7b4e1c64a44e8948949c62748d1562f423c53c5da262524ece308f1c6a58528bb1134a52f12f252558ba14525a1869d8c3ab2a59512765ea2630c81a96276b384bae211a9095155c27689a561c6a1830d212c624271a8e1573ac818c3156978d60c60c64e91115713a40d5f1b21020bb57c9d11e08271a762f44bc2d8d917a948f22620ac90251d5f276234b8ac2136a989d9c604095250a526693e22620c618908d10d14bc0fa9091e08f4845f94a16947d3d2ac4442ad0315547d7108308f4f427a3caa61634bca98e62a657d132f451caa8a9a961854f55f2e256495818e8195630d2f1d452c2f422cb704196e57cbb17e31d13073176a989e95614e23eab91138c4f4c34a45a428e2384f8ee206638bf07329d5f1292bea58af9532065581cc8b2a631c23cab186ba8538ba93e2ac479c61c630c234b714e16e29c4791606757c5b8bd1ccc54ed7b)
(br 150
(k 9 18 0x2c6c49432424ec5044445dd435a4a513d1114fca1aaa1c627aa98a193d4a42ad4155c978a18afa562a69d92f5d44f45b8a98ee38cc51132ae32a9092f05592a4c53d51429c4d9451522840ea4589b152aa85593217527a3a91e0721b22b8a914e2ec444b89411d41d423caa9c62ed3d254344908a9a6227a4c431d554445d5412944fc2a6af9571612a69e92a2a62acc713a38c38ca74ec9794a2aa255470a516114a9ea5212922c608bb13aa28ba95505fad2a2889aa6b8820c950ad16e12a5584594a3a8bb50447045932274295413145c488838d5748414a98a82156a98c29413344853f13b60c2229895b28254c9dace0bb16c142264b727e4195f276898c395f1569785c84595a2ac4d84d8af90f29c35cab254654c293a18e48454c831312ac8794a13a2be54c952c2a28538ab90f444c54f47369c1ac1ac30456b2a2f5450a10d912f4a5451743c86c99a5d41e4458a92f20f2948cd161274a506c9821b2668a19532ec124655111824e92a1211ac2749525e29616c41a266293e0568b62749302d85dd551b4628a55845042dd575bc1b52922c2a43988f1729084a8a52ec0eaba89d94a5585b83995a2525f8459566c85d8508ad65422c4a8ab4f42ec5597232a4e953514f7)
(br 162
(k 9 16 0x2860498bf675134bc9e8ce96146c8c86093d18a2a2b0a6209e956b199d22620d2b2d254cac8c5a8255462a5617a2565a57104eb2ab59534c45051b09888115a1c56b4a4126b185fa269781425a58518a9489f8296509822b5294844a8978a09634ac8c8b4a864c5170bea624ac948ad2f45a45a52b2ad9d36414144d1713d57c4f40d29eabe5c44f54329e908182bea2e43d2b072a56558a09512e215a4994f2565e8a09710484a138c4d8ba2f41956a4a117a608498d92a25c420cbd2f25693d4a41721b28ba422ac5ea32ab844d752ce07bac24a55f2d2a1895917236aa8255214f459cba97946457c57c89a86167226af9764a46147d1852845c5551046744854309d286256c29422b2b39792aa08f2be55589189275610c2a52a08da16f4ac389612e22c29084ac7314a23c8d9215d4c54ec1ee1ee504ab2b229e5fa5629e4fc4aa360989569594b2be978ca8d90a55441f4b90a50ad3648d18a90a061292b252c5ec55a824f55708d92a4f48995a2964f44f4952760ba5ece514b2f420ca5624a183b93d4bd1f)
(k 9 17 0x32e5bcad86c9112069f91b31a55c8b8bb8274a0a26222584af8a0972ba8f74ad5105d8c3504958a8a7652d1f0d9102296364ba92a2226291f1713122e252c89a225d47504ea222e26cabe06392a2a2688d95d444ca8abe2a41c6a59695c412ab091b1525d4c54ec58c8da2e9884fc1432b497222a08ea28e46c30c4aa7e2c25054357c23429d3f06ca7e56941152b88b8a622ae15a8fa2e9082b6ab9532a28992b0ab9b21b2614bb8334d96754f0628a5364242ab9421263659d27c336b885689f17e6c9eea19310991135ec5ecad12e4c4a5a3e14b17e295312ae484a8a220e52645f8564a59675a4ab98a57c5c5510abb26ada76948ac8555290a1a423994f09757c5591924c55416e399262ad171551ae958c28e52563486285b0d14c57d1a2be94b1d424d4114131575049ab6aa8488498b72645489d14a2ace50751222ea0ce2b4a51ca4988f13456c15298aea14aaa8e512130a628baa323b82d2638e32361892a1522b4654ac94125448456871182c28a591b314728d29d89d8ba8a994329e9da3644c8c855863839a3649a5e4ac295290911567297a1ca614a88aba8259c2ad5309918917459cad55420c52caaaa614a31ce30ad24d7b18a8f8488b91310a7abe505a72544e86157913153c53c47aea274a514f0a7aea528b912229e4a89d5540daa7891126274c514f17207f2fc2fc931762be6386893a5284a94f2dc11e528d70da274ba956bd8bc94111b14a4ac90852a82ba85286709724d550b914ac28538a515627457c3689d24c46c978ce4a85b8c294e27419c97314734453d))))
(br 116
(br 146
(k 8 16 0x23c39ae20ba5580e2529569a82851b14a10a294ab2620612ac554840852951b2a64a479065489214129215951f40ab215512922a89a97d1024885884897e21440c9b4c42063e881aeaac9820630ee0eb15635c98aa2229996545648d0a15f440ca8aea2949d09b122266899ca2a640c54d3b15362c4cd290bf46ccd0810e510a2894114114a558ca8854a4538bf1762ad710a71ae9185c5535f43055909b1aeaf8af8ab30c2a25089d4a54909e9532465583948909721452a521dd1f052abe162294618c632e294b48e52ac5c55540c182c292117e2ac292558c28c293eaf9555c4315411412953b15110a2942152918a4f4308e52f545)
(k 9 16 0xf76349d91f15126655c9d27a6042aaa78458931869d84cd5544ce51512b23349e99931a5b442982126544508c22044514a5245592e12eab93b0899762ac529ee4289884e825c8528581282368429231868f8428a13345242fc3508554c44c95a761762ac61a3e4f4c102acf712e4286d27a35c3089e9d62e4bd09d1021f40fa5ca9e2241124fa261511c4a094a2566189b3954509492e0f25283485595a1612369d89da521ae30d572942249b0a5156156be9724282953b39429eaf97104284999a9483994a226478b791728640cb955c13e75929262a48a886b94914a334a7a5250aaa9eafaa49812062fa2e424ce52ac57c5acafa923185284f55f5f462a762762765253d0afa7a4ed7d7145f44f426d7d2144f49314b47c5f4a794227a394a54a44ec7291f0ad14a5ca8206911f224e51422157116e2a8ab14a3141b4308fa27a6083097213e25c4a451294c31822fc294b912b13b4f48f949149184ab2141dc4492a12b10a1b5291872964495f1292aca1655450948e62042fa2d94b4ec3484089da8a3b8ab0569554a455907226508b893b15650d0311347d354844d42152113a1864f4e5135334395511290810813944e8911212153b0bea76394ca8ee055912428912b2274be8e540c20c9493b47c4a458a6a10a1dc7297aa2819557c55a762be4ecca84e95681a8a47c5e92a8c84ad750b95542369a94a1290b714e2aaaa2525d44994a2540c624ca513d1725d89494227c8527629e14a1723687d4a53509d90a55a421724ec898a527430c5551339511))
(br 136
(br 150
(k 8 15 0x17630c2ec6194a27631c214d705722c4f5312ac2066b86b8e34ec4d94e24a9894125e54c2553b24a41d6712f1e40c35e4628d90ab2944e92aba83ad5f06b08535c989562564185c53b1534acada1e9e86185b9d635c35ca713f26c3ac4194a90826cc716e106c385dabe898e628e2ce98887a760792da718b911930ca9817a3c9c630d310c358d4b12b1ae24a75a422da35c4a47d14a2e52f153131282af8838b610727438cb752c58d2f05ca96aba264f82ad3d0991566187d0c362c4f4b1b02186bb86b9720bd1e42acbf10f5c452cd94c40935bca998e41c9795f44c54c57d4b1772a657d3f0e32a64f5473ad23)
(k 9 18 0x8193f0bd2e48d889ac294b2a5b5a5544978ea57d4114f46c850898c52153f1510855247908b0b14fc25ec3a5246c6d4844ac0daa08ada7e90931236c08a491b05249f4bc8f923282a88a4a524c58d0b894f4fc4fc90a461493ac5c52118e44d2f11b4ec31d2b262ba825e1ae8d92b2455126229e94ad209b4fc38d511514a452c38ca540c2944c49b16214a91a3612e2544f8d714a2c494a426c84fcb712a0eb2549d8b907d0758fa4a8a51643ac46d3b52429e8da52a893a13f30c8991b15f484e506b91f3ac3ac4c44c53f5d4c10254915450f13b0e635c609230c153d1b0429721722dc2e4ab1627582c4559d630c950918c217648c618ab214a5018e52a26aa97e15647c6b8b12aa24627e949612365292612a2941b493315210b39315d42555514a3149d4f42f4524508bd3044798657c5051313b2aca7853c6938c2ac7d484b1811e2ac691132942ac7d4855711339453c908d72c624289aa20ab3049105e9d631c6b8639862824ecb18c32ad0314b18614a186909634f50f175040d6952452d0f17a60a629284a89da422263686c94725e81852ceb2742750f10309d43c911311561d64e98214a156908d71720bf6049d09d244284554528979552e4b393a095294d913f44c364d70ab17290aa22522522acb927e368989821c61c6275031033042ad3f242baa9e1535d4ab90304f51b2442549793a44d5109523644cd915143c4fc9d8554878bb14a2ac41b065d54f0ab0ab25cbaab6908e61562766191339535))
(br 140
(br 154
(k 8 17 0x3ac8994516248444c6198228a3949109d9033049310627c254a715a2c4cd0c73940e6669220c12dd130830ab254569b20e627c27d2d30d79091242274b916118140c29e9f91b0c740c49858a42ba9450bf1062c41dc9d3645ea620e50399c6969212665c8ba92620c13e7192d0953649987190613e16e398ad29e4999a2ae09d2e4304b112a264e30ab24c25cb888317e99841a9e7585b93b17631c20c9309325c2ecd90d9172244bd44c1cc27c4ea5a0e649986b389189190630d1f048cb72742b4204b125c5d45692917213a5893e17524ca712125a55843c930ad13a2c5031632ac24d2314b44c6d09f16e0a715a4b90f246498c34cc12b0f71ac61226b0881282244609321822f45589d20cd7)
(br 146
(k 8 14 0x29ca285699a2a4514564a0a564bc99897a9228a5654709b1862442ac5490a0ea7583195f2526684889491244d3b5e46b1790c12422f2969035645e55113b2a2b88998a8ac65c444d5f25e2b2a7861a8ec58a89632b213e244274c12a26189d8c34a5491f4085484ac94b30c488b10afa0e45c30c9984fa961ed5744c28aab9592464b44853b1712de999d647840c2ad2d30c5644e8aca264d8a586197d4cca38bd51428a618acaae3645e92253c23c25d130c31caa28899229d8a593d32a0d69d9453ac31c9d9451454a43649d13b40ccd59c54a422b44089d2a21523e8a89222825145ec1ac9f23ca8a9612297823c9b11b2acb1031ae26685b8b11162a45f49d44c2f4588a913a33430d3b4a4d7)
(k 9 16 0x4e91b2ae1561ae2e48f8beaea9093117d274548479313048506b9725442363aaea47ccd055afa38c22c5d4c117d236a888999a9d86691b0e35451f17a4a85e8909334ec668669260a93357915923c4a45ca3e11223c9b17944ce5038d6d2c2b89290bd0ba3e81b52917a5c84e89f3344f44c44849893b6245c45ca7a3a9495d4334484c15644845c8af97517229294894aa242890ab2ca86545d4b09571dca3ae22625c45c59528eb68cc91b18938d3d1955440ee44ab24a84f89b09f1320c705d55cab224c304c87522c5d8852e42e4548c7334e54b43644e8b595f28222eab8ba2ea9d822ab22f253c9889fa424ac5d53b5f4544a097a27610a292b3a7658d7d5d42422288bafa5455708f0a910aa4ad61ae122c497a5644c5294f44f41629e8ba504948c21215244e88117513357c214baa9213d45c0da908912ac94aae12110abaa76be825c852f4b90ad08919a4280d5032544842c29090a1674ed4907f2a457c18cb39b22ce9d92d2545249d92b45d751751491f4548ba92aac9290b911725627e5455f52423c44ce32f4624d90479b294ad61621122443e9561ae25c5d8911262922249b21424ca71492b44fc919292a435c5c97a1674ec9e92a8db2a0559129094105d10312655aa22a25047119d4a40ab22521122274bc84aa82c489d8c33044a49da3e19a2544eac213e2e4bd39545)))
(k 8 16 0xa1891943514584930850bb50ca29591c6284caa7628a9a871871a76ac84ed3553c99ac25c82e53b1a42e411252a8a3e8a789326c23d492565588503488555c831451fc23c7716e24c5d4b08850774eca508f22e4d8968aba9228624d450ee28aaa93e6185c8b10af916538b70b720c294c30850894b49b040ac22249309b12645ca133423c2be6187d27c5085d94a1162ecb911710727c2ec7726c252ab92e12312e528a131d1304a45087d27c63a2624422425223c8d10a4f84484093b10a9095615526c1dc8f2c438c559221492c4a893a6184843d94e2525b86189494e26c8196258457c94aa22522dc1dcb150420ca133525)))))))
(br 94
(br 136
(br 132
(k 9 15 0x478498eb29c20ca112f27a44cbb13d30c47c4789e92b23e524c72624a4a307f27a1943e8a707d3445089e91e1225f95624a28515524a085094b4b44b4951321a29e89e9692944ac3c8d127a282584a51d212a6089e8a5252314729321886284ba2a5cb220ee4c4928b3a764bc25a4947744c27e988b3a7614a4951358459c519133445a4af95112f2ea545250aba5e8a92d22695823c910a32644b8950952ac43c454991d2304a70538ab1447592d2e420c4c55f2b62be9585ca5a52a7a398898c70c71424986388f0a14a423cb930c0f65c97e14b44cb712f54c638b91dc31d472564a43f88f15318e4a45c90e5181ac950fa1421f48711f28e4186397e18eab84396e27a6b86b91e5584948a9422ce4bca30b729423e4383598e25e6b9560bb35c21ca312b31d5f13b27a878e6bd8ba93b0d726225446ca511b17262a7a28223a9e8a113d3158525208eaea9eada2ce1769489ea3a2c698a9a29a728988818a31062fc9e95627a4c4a38b712e5a455aa614a2ac5fade14a142519534a5250d2a4a1729e9850a30ab1461465ca5e21d7d2d21461465c85b906a09290bf5bd1553c14644d2d23a0ee3441cd534c425474868a96558928d14bc3a428c748a12ac979134ac28e989130baa62a692d12f25a44d2b2e44c49d94b2a25b4a692d4a49f)
(br 138
(k 8 18 0x298fa38c5b8518e60fa3b85b94712e3d8288718fa5382aa3e9465f8959632ce55851c8720e6188382a287894aaaa79720a78f24b4b921c129292a79723eaee0ee2ce28cd908f1b22ac970ab51c638c30ba9461752d2488f2a48618ab1622fc4bc4ad4f1752c6a38b7a1e4b4a32e44fd294c4176262618489269794905c92953c2e52b0ab30c4a4932c43643643654f2569892a0ab2e4418951262453d35c2a651c53cd72b69a9410794a41e428c4a96727a1723ca8e54d311551474c4a884888197213e71a9e2621e4a7ad2978a38b9132968b8897a8e504a485ca7a918a493d09114e2ad4f1ae27a41a367589e8bf21c5c9550e31ac3e93214f264aa87d2625189e92a146254558e217259c8113d624688b112214f27a5c8d70a7946988f2055962c898315327e1ac54ce359c1643585c9ae9ea920a31e4558a49621754ac995a42aaa09670971469884b8b113528d2b3651d)
(br 150
(k 8 15 0x63a2641d2912928c5aa1a9d94a252758830e51068984298620d0d18e4a41ac394c544c529462264651d11d14a5a9324c44a444c948a518a4c88ea324c4811512d22ac9484f51925214289ada0ea989820eb4a44a51323a4c44a5193441e429414e48c7928c8707523c8e8c50c607112c750d6518d70750e329c5194a1464785195614e28d0d21414629c3590a4c81e48727cb907193e13221cb717e13e13e7192a23c1672d4529d644c6b88f16e4184a91307325e4f8bf24c31c4746b96a5584a84194a5d8a982dd310ee23ca503998e0e65b94b1551f5131722261f46289f28e23c5c90e08321c4f8bb113474988a58a3a1a20e948b9554eb28cd9)
(k 9 17 0x8e85ba4627ea093529613e2444c93f52448c9892b29628216720d3d46c2ac618c21064ad3f3a41244745551b14a4c98909928456c4348d8ab3ac9588d92b2462acd7186256899d22de1568da3213d29414ab4a6a29e5a85fa361355a4c68750aa04a4a8b53323c81e555154eb0eb2d44ec8529e2364fc1e4b54745d45a95535c43d25524146236558ea25e2aaba9351551c6a48aa1462ac852e44745a8b0a4a43519245511490994fc818495491254648989a8992da75aa24a42969292f12a2c49485887d0b1245355a431ab48ba9624f5313040aab885a8838a896e2aaaa2462a271a8e20e21c51838c8720eaa8b892e13e5b8f216e60824c4190a10a474529561222ac4297605db02a995121a23a5596a01f50d2dc5288f24c1724b8eb074a9e584872ac1265298ebaa7e1060a79325fa3a2446b85298e1625d859d1d18e2a61cc4192335cab46c16e27ceb1130b74fc3992e12e4fc830835443ac8e956ab84b85589f4ec17e5c90e2764883385298e27e4b82b9729885f8b10ce1724b8c713e0f251a3a12f4949d892a6a48c8e84ba624fceb0a0a4620c9589735d030a791b29612638d630b5664245711555b4b4a622a24c45fa3a2765352914b29a5452513b4ac69420c4bace29e5f89896a9aa1e6c81c64c82c4870e31f50f10f24474a3a0a51c69da361562768792310f58cab9510479268192f35c1dc7188f0872ac4198616330d4b226058a3a4649317624411e559864a44a4a54fce5))))
(br 142
(br 116
(k 9 18 0xce1768d8ba91b24c2ed3f1721064fcab21e28216e9f8a0a3609635c4b89310e0ce52902102195710692be185810ee464b496105f94e25cc520420451055ae23884942ad67092448d88611729498d504850a712625c194d710e58a8a2be11216e24c950a93154114a1452763084ad7514116958545224810a51451853d1814950905c8c208514ab0862a62236b89523c8156a4b02040abec0a5214f43d8d11b5d48c90905548121a2ad815a41f424c970aa126558a55145d4a28a294a1c4aab2210f2624f8ad04f8f25b8971312ec0fa9990928c5d4aa88515216ea29022622a6a2956b884ccf70851769f85fa3627684884b1a10644c25c498ad081294184a92dc9d85caaaa287b852a3692a8210f1fc0923290f25c5d89f24a266519626c8948a2a8246c5c86b8c314a12e5b90211224c204a714527cbb1091024a487946102152418498c229c1847d0812764495613e2ec538a31861ae30c9195616928cb92c4e5)
(br 132
(k 8 17 0x518969e8a312a20c5596e2ec4986904495a264d90439462ac468972e4314a90519322e44486295215629c518990a32e5511444ac255431061563dc1dca312a585512944ac4a49d92d1295456712b2a24a81448911b264276b38c517218a256b5947126afac22a53d15115627a499ee03a967364a30872e4314294a32a4106b39120b9264548225431565b8d601d2b44c84c9264a8519671ae7ba823085183a97214631c4fa8e2ac2e4a38952b42fc146638ab4f4930c74942ae17e9d89eace20d6115628618eb3aea15613d5d4732c2a8820c61a8a2ad252949105ba362e455855a5a25a949a210615624c448fa1ac256a394114f50c50d290a547c92946094a8653ca31ae2a28f8f214123e4ed7523250c6146ba9e5144b515175224950464470e64185b8731ac4a8bf0bf12a4485048353c28eaf9410874b43989550d6703589362cb38d73dc81)
(br 108
(k 9 16 0x28608e55818c4d44727c5b8c738c2ac38c2324c2ac4996b1ac1844689496e38c2dc2a448956a985593e418b7132132638a190e9695129e15128296a8e40c20c8c92d09757d3313509896e31d3322a2624ad690ab454638aa38c21d031335445ca821261020872aca5132a0a5aba81dc50ca54b455d352c653c91896aa22528a81ac971061dd3360ca303f8389265d88a90e1ae4b89f03b93e21c43d2338c07f47c6b95a5581d44548728c1ac912e4b10ad1330852e44a5150994b4a30929464888346c25d5104b9064095308343420d2904b8b750ca390d28c25d313ac1fc4383195a16e518b138c1d6518408fa2244388d12214648ca91621464c8f621a1229a94f2462dc16eb390e28e4b4a32ac28c2ac85162122102262589192521a8fa624244711512924c816c9906b2c45590e0fe25c4895a4997e28a4a40715552d28a4fc9aae22661725156b2864ec2dd2d1554d49189a9234fd5105c4b6aa62ceaf9574b4a885554525231d330b908516e2ea2aa7195a2a92d4541265b8e308731c5da7ea0858d330bf50c31d2d2a20932153f24a98a2611213e244588fa1ae568a096e16e2c45697e102292868ab94d29e525290c550450426648d51214554a8aea4b4b928c25a48d4929e1228c828d2525ab3824c919aea090d2acf7)
(k 9 19 0xa88c528c5584094e9690a2a42442c2206428f216e969460e24fa2a1150e25c8b50f22d25494929a588266266988f21432fc2ac49ace17ea78b4a7a8d81c5130931562fc892925552d0b10b72fc57d3d4fc294f72a41c49e89992d584a08618264891566b8a72c41f4b7081282529ca29224d510eb10230c558409268a8558b4855a8272871a8a1ee2dc43c1c4a3394618a88b15156b0ab4b428c5389709912e29ce50a34b428cc309714655855a8a4085187f0e21e4b486128a1c64b421c7b95625a5190a528394a325a514a92e5290948b905c8d61fc712644b853899946408ab54420c1325197217240a821022e4559121612a21f4b92445045c8911022064cd612a4e502fd3f38c2fd0d1525a81229e8518a8a7ab39ca4949a8955a427c4884a5672a42a51327a255451611320fa264812a228a4d4204852e498a5a13f1565a824aa896aa29628c85d4b508911b21e38d890874641c6c4892a3220452479244294990aa932968489724a55109588d81e4e32ae2ad514f5890a30a312227a55aa25c84088314e0f22455513e24c448518d610f1fc9907f0992fd4303f9323ea9214e2ac5f88712b26650ca34a44a531454d1))))
(br 132
(br 166
(k 8 15 0x4c48b84ba361128f898a5a21e4ec31da125a5d89f05597641831d3143c930409762ac1f4a32dc23c47d1918e504ba93d5ac4bc8f88ca5a2ea55a8e4a9291131a247c4b450d85504a78308bb14227c634d121e948544604616953d0a0b1a4b531050d2d2a256863a361068f89793e262a3aea52846cbb10628c5a4ab16931c2842ec894b42ac968c751c51c968969b26848112914b3057d0d111252a4a1761260d927c35cab07f30d4b1ee2eda11410ab4b498aea2ce25c60cab04fac61566b8ad28e978969ee08924c8ca26c5894858c8124a2c252a5a51c98abe2963a50f0b3a0628e1cd1f14122414f21d6708944d2905d0bb2dc408a54942ec2ed130892a52d20d4511314b27a8d84485c8894f51f044ca16849ea4a2860612b5512821329e8a199d14b185614a4e5)
(br 148
(k 8 19 0x930674a11122e824ca116b5b4a154c6c8b9112568449895c4176b58b73040c250aa212f4ac5fa621821545f8ad205450930c11522e456a8a2653d0ea05092b17420c6155f2b54513d5f45152d13227a2b495ac25284c8c08990b95146119d204e513127608153c5854b5f4a193d072902226c7a8a1614f4b385f94b20c4bc9e840a96518a5a261061ca51a865b844986262256184a12952514f0bb14612621c1fca359d432624ac3ac4c4930c38b092ecea862ce968499869785f5510ad504286b0a5a0932b45095f51513051a562dc618932fd15)
(br 184
(k 8 16 0x4ad8f0498c215a1464c5753642b4891824a8448c1089254b717551c0e63f93b2b44b87d16e27cd915112f2561269d95a0ba4f92216e2b45d89f30453ca910f2362369d8c10568c29782ac4f98207d304a90c2328174650ab16e60a5a44a8a22647c47d3b39415223ca285d8a347d410790953a531122628d08224c31d2a3823d473143046896e11224451cd154468428d51048aa21a8ba8ea113544e525a40a4a27e16128c244bf081156a78c12a69889fa260a351ca29534945045fa3609894617e6190203e9463dd4717e55889a8a17e44cc74ac5045f55728e262a294f0988baa82146a790218ea38afa8ab085ba3628e544544b195f62c5455b0a315f58c1f50353cab4bd15)
(k 9 17 0x1d222413b46d610b918e2ad2b2a24885584898a0795d4a50752e414a288693a53105389114626247aea688c112f2320ca23d3d12f3644ac9eb4214925644d3b1674bc50b2212f10220d2b2ea3a43a53d2322568982453d46d510409d23143a4d90e905d2a460a7a0ab46d4b19d16e27d134c5450c10ab244146ba85598912b0d753c8114f2852f236a889e89ea5e9f8244a31630910f22052f0911470d640aeab08a882ac91142978ba0d75451305183524411e558ba9e8c14c425664425653c5d4c52f0c14f545454284364112508a3685491974c4688b49532ae5b82ad3b584122b096914f4c4a515f2c6314b08529a210660a7a3424f46898126211e19d6151c2242ce58d47051a9e98a2a54c2253b13152ca289893b5a44bca29b25248149431451d2f17518a8d820d751753151f16918a958224c5028c7724446c8f92b2257509115a5c8ea23e35c95b0a0a305d2944ecad244248518c72642b4c12542442a48712e24c8d883156122479ca2c29785dac68995327e56ca391b13153c244b3a324ec55cba854d515b4b3a3e10325c6385293e1565f88997611f544819060bb2acb74ad450bb0bb2b42c25285d481075254a30898a3184ad36428c14a519025c86c85198a4c862855840946529520872b4558b393e12a5b98296828e4894644c5f85c85c93e18e518499569784993215609128cb3a6226459cad1755448116b0c711ea3841926146468ad1122644c4b94f424c394a32622245d8c12dc364184ad1322ea2dcc117214958c5d9472052d45541))))
(br 134
(k 9 17 0x44c4a897ad24f89712f2ac5a4545611c60a353c244bf25a5ca620d22268a9512645a45c94224a172315312a43ac898296758f727ca913335caa8294aa87d44c60a5a1525c83ac9f07ba9eaa8d70a117e98a2a9484f8c312a1155f4a2841a6a48825aa891530c9902456328e35c215314542454525a5c85c89116a54a322522523e8584bb4c40a34cd755c4b59475c454ca793e8a8a3b4254492a6255417e9888a9469a9221672e248a8a2620714c49f038a6a489721022e228a5b45ca8ea889993f0a8a9e58535244544969762cea78519c64f8670ee25c2544b95607d27cb70518b712eb897e2ce5da622962ed291351222921c57113558494aaa7585b83593e13e41805725a4a49f20c5ba963c84c8a944c5d8b192f2ac57c4b89289326a559ee07727c2464faa215125a989564a9ae6c8514a896a169514c105ab0210630d451cc28a27c6098627e30cbb5b43486091313e3e84f84ccc324a544831132ed63099976a78538931862fc5f4aa8a8a6a28e545411252aab89064a42469a82d5511b29286ca524f88f899a4a4a4bb3ac26a44c4caa20419d653d51504b08a8821421547152a0912a29292945c81c5510a2a82448225450972daa8982099504612521824a47909312520c5b8bb0972ac4952936414e544498a54cc505253125f45c444a5e428978a0a66494a935ce9)
(br 138
(br 148
(k 8 14 0x22e41cab9623023022ed4115309f3042b44f91aa28c0ac228aaa84b85096e27d3144c2241261fcb12ec29cc113e126304a111320c4c424cb1079284c30d92acd70ab0a31f45885190229c21e6c97e28444858932262689d613e1ec8711e2fc538fe1864c85387f0f663844ce30f2398988619322b44790a13e29ceb09590a0fe5695606bac27588515a4b8286b7a9e50458412ea187d53ce514114f2faa1935292a884ca5a2aa43ceb08792e2dd3128cb9)
(k 9 17 0xee53d311a20692266c8d15840c715614f51c9f16e388972c214629c398cca9e42a6248cb904281e4a32e4348559b29886ca8a1b292868a7a0d23649e8d117258ad229e11e126988609ae25eaba7a0ab245250c3858a363dcd713d2ae608b5a620ee89842972a28a7897a622e5610a7a6255c9f841898abe9594715f4bd514642a675a6223c5a49105d11e344b118258479053c8111e5891327a3488913225a59c1224b96b18e0e625ceb04f8fa5b8a292f2926b83448f156a3a626c858cb122627aa382c4d753c51c56ca393d624ce94f2c21624f4d74c44f4c34641565889f94712d524a79a2226618c128aa8ae22d214f1c61dc245612d26c90f0488975d4b08368389221e56921e5ca6229e4c85d4b39b22846084c5693443652d14f48d4914f28a08324460a62167514989722626184f8830ab25c59c589266ba329a83b8588bf091214478a30389624f8b72e411e488729471130d64c49f12323c569721511c68993208f2e4589452626185bc910339862ecb112e20c499ae8c8524690691328984c861913464a4922352a794508c922989821461224649888944c0da0d64894623c5b858c47a62558852e417e1224f9725a428c99091224eb34428c8d8ab0bf13e20445c5f956b1855a9e0b71768986b1561564a85b92d28c730be860ace38c91514254254ab0569265885590612e2dd1335c23c638c09462460aa5149325e6b850d7d0a31569a92f1c64949125a43808990a5189f11e2ac555d46b8408e316e25c3982a8bf28c91ac61568d851a5a5c8a292306b10e1565faea1568d9130ab2c42652d04387716e55c5528ceb36541))
(br 140
(k 9 17 0xb7156549892c22b4428735142dd2d0855342ac4c8914d45349a848d4525a534515352ad6307d1caa789a9460b913d5f4399295140a33645a9229a8489351f4a692d4c407d2a49a8a68911064997613e3988712e2fc5145d9612dc2ecc717205b952968c70834fc20cbf38c4cc9e8545294b44b54d1334d44a45c8b390e26a7289152ca344c15a2e44a9892c24954508117227c4894d24a2648526a14524aa88a2a9a4d4b50f20952449aad2048ad222e9ea8a5045154d16925492833833a8a21d5126a60855855a7a13e9a8488b393e10e558339d2a289314614138cb08892524c9ca2d2264498b90814a4172265294d52d30c4949693507493e24454a8a4f4514a70a729e2a51b12913109f15a6c86c9021ca27a32952244194b15141d24291e14e639261121ca4f88b88b93e1f5450e524c24a489621ca4c8a296a1263052d30c20426a4987b8895144895a20c12c514931225484f48929cbb16308f10629e54a3629e398c314f1ca9189306312b5145147288548c4949a9b2296548a29267b824ca90833652d2acd7)
(k 8 14 0x6914502dca92ec23cc135c28a58858a4661a520898ab11ea89491f42564f4d727644c1ca55986c0808340d6350423c214ab544a507311e2ad310879d60ee5442953d0ab53cd70eb2fc2845a4a52ed1b05d8c3226588408a792b5a5813047f30c4283e8853ac30c7596a0c53ac5d95244d710a1147544588449515c4224c153453c538a510612e3b85290a23d3105d89f20c35c5f95614a544449d614a61a82a2835c27ceb514494c313e5d94a2ac54ceb0714f44f4c306195a5c875982a290a3022146949294a5b4628428c697231a528528a88f728c294931542c5a5554155350ad0ab0b72ec4f8ad54c4acb9514d90c30b128c3f89714e27d4f2e424c418ce6187d182182438b912ea2810629545296618498a511e5d84092e097514ab35c55c2ec5283f93e3044ba8a286518afa6628aa5a2672a527492d)))))))
(br 97
(br 136
(br 85
(k 8 15 0x10a24418271a4208b2852b0992c22845a9d213a13a488a52fc16a30838d575448a89d2543a420c3fa8e23d3d2968c894a924f44852f1032448f872a7e09d1229f90627e2c51d04798225a508919721741344e98111e4f823c912c4464748c11725aa8e17e4a447ce30b95844f55b1631d25a484884ab64a52b61c870489594fc16243a3a27c27d5b12d1594fd2b2462a213e2ed2d16a9da0e08b13621c4e9221824087110912122a4d52b25a26ca11321223f98e0b9142908991220994b4b503597224450a2a16f454b1095424d7)
(br 135
(k 7 14 0x8f8638a584fa92aba5209e9aeaba6a4b442531038c9f52c2d48725ab38b08a5a7a16a9892d58c5643598e2c45b8639722a22d4d713512a485574f48f89a8e516a8c822c43aee2d4bf4ec20cc594b1514a4b796b48c1c65853d096b4e48c9926208727d351991994c4ac8425315b429684a7a55d4d0b50915bc4c8a12c238d710bd98e5bd3b51c1aeb189e96e524ac8acade17f2deac98e15958cb7a7629225a9e8909ae1ae27d3b55d2b)
(k 9 16 0xa508f2845a85891626c1ac274e30e3242b0aaa9d93525a3baae1c69788706b11eb382e44c9c6262b084ca32a393e18e24a4d47192d27c0b519d474356307194727c27c9913b2d451caa98e16727c9f93521c60d0d13d0572744c9091823144d49f142b892210d31413e6090d0e3314b714a1c65882b2bb8ee13663863a3218e8993b2d4e50b529ab098a4a49918205b94a5d9361822649d10e13a4348c93d2d53f08394d13643426d290a8a1a3ba7e508264a10e321a528b710e20e4f84349929a21cb551c10e4e8608a138c1fc4e94a2ae4841caa684ea2a9f89f4a421cb54ac18a458868fe2444e85098211e5aa964182850d27a136948d6142719821262524185092926cbb0c109d9425d92a0a10b738cc126427a4285093b2ecc504ca5228e50946122122212629322a24ec4ed5725e4f81dc9f09f4d44284f98aa5851c994544549b2e41152e57b1c6174b116c2d44e8629d20b14842e52b48497aaa172274b0a7e4945849f9550b12c2a49411c68a8b88e552c5445a8ac97230490a7a4388a93d16327a4753f0910b72a25a88e9512aa728c11592922929ea2aca89f8c11ca2924f5155c499062862ac21064e9322e26084e8e32e52d0a582e52b485471474b48f84b54741c2c641841aaa1628e8b0a5613a638958c73953f5344ac9f8a59ca2de4c49f1ae94a4610203f8ce4e91509d42428e8696a2464349f915474294e32640992950921a4544385449910e4ecb5244554719212c424425655486aa22aa8a92d26410e48a7628e4ec43a3a5c895895a2a2aa8492d4a4bf)))
(br 116
(br 171
(k 8 14 0xafa4a998af87294a90ade29a419092324848a845c9f4d5611434ec27d1d14ab09251622c2a0abe13357d4d060a425845bd092324d54b20453420c09e58abe47935095906398528668e55342be728774ec810b10812b45b8a52768ea8a22a27a182a68aca2a2d9212762c28b8a08a512f56427d1d0774255f12113e2128ba965c89093522a142b694d26a0d2a293e0d24d89a915234589824746295528a13e9a8931872dc4d4c14848b0cd22a2144d49954415c20cb74fc09f224d71171fc4181a49f1461fc4704fa3a5149d96e23c22c5849f0a591252844abe2b9ca948d591f2b61026084a51510a2d47291d13b4840be5285091e84a2e22a17c9f84fa4223d0708b06b2524f88c91527a4a48f14a6b89a88a9321ca2423947f2942951d15cab)
(k 9 20 0x4541028aae228a334929514a44a50d08121aa6909052a9a4549289fa8a5c4aaa421411dc4848a91d1324a47f1154fc959472468e84ca82132455350814a44544291a5c894945304454b509494627ca298a132494515291154d428a94976508558484c127e948ac88d3942e54116a3149a89915f454690ad1ca4fc5a891a2a22a4888a94222a2e45148a91e4fc7713f474b11612664c4908459154a45a850a1a0994a486aa22522465891d5142b4978a142493524584bd8b492159c2e547149226b7847892ade15ab08b92520d65b8948849124948c93ea588e84083ba42b088e9412b22942c450d1d14a40a8a28a28a9291e045942408514811cabe883ab224d2957c2b45884994a2d426a4848b2e4bf14b11d1822153f04490e27ce516a252a886087311d22c1166b9762d5210a511723a44887424ab4ec232758126728b712b295454a459cb1a3a0e552d0d13d04396230e51d1d1192dd4508719a39529119141224559294353f0ad0ab0d752c9e87715a4aca51455c41022562e4a5156a68b6a7a14a868ad8b3a962aca38935154117128e4ac8d13d2329aa4224a17639492ade4745348e8294ab505454251f02b52f1451568f8b0a4626a4949121c4bc9f971125119514872624ec2b54d0ab1ca9aaee17e9589593e25e59c5888e2aa3945705f91959c6709aac20fe5852109aac28a884826559454b902b912132b089b0ce868bb83394a5349aa8aa3810249a822e44688a9252c415f2154129424d3535d03))
(br 132
(br 142
(k 8 15 0x9e92b1361265fa5214a7189f12b0874a4a309b14a638ab0c511f20c5f89b17627c5592203faaa294cd17e061544951554f42aa96a2a07f10e8f87713d24c81957244122b393d5249095a08e47c77106528394a524408e5292a2765f89b09d94a2fcb70a304731c5f86d16e4c8418484c728c4a85b88f9434ac929021325f8948b727c40c498408ee5445d5412425299a11a0ea5148a8a520447c11d2b11f50c1dd3b31c1068f84738c29492a5256851d030b65591216725a438a3a7a13d22c5196e28e2dcbf14317e528a392b13f1614b49dace115224bf0ee408ab92d0a50b6a1949484b9)
(k 9 18 0x8a89511555425a3a8e24f4a882845143341dca349521224125225211a43c81dd451614b47127a27a4c94a0e52562564a91f294911552924ec8f9190894b47284483357513b4b5251ca242aa9452945149109691f2245093a40820c910912645242454528452492a3e28a9091a12a454a493d305254954919a254908ba9121124e8908a1184484791721424c88faa24c427a2248d125194ba84c873254254464991d4c1097897932ba890aaa2767284589d49481028531164348e50a10751a5210a11e455c254e307f2b44d86520455c408a12c22b69091225a47c992954d0ad15618e2ad2b08f18a908cd10328e2dc9d97215a28a448ab47c40c9591f292534a298213d11f1171dc968ab17e5ca4223e18a9693d2544ec8191f0955d49e9221221228f9ca528a289104488d5145143aa5a568e513b0bf2955512d4540892344c54d5d4a48528449462ed2d1ca27640c28d1f55440c96a2a5c86394d22a668a484f816c9f2e47528a28a558a49360b64a9824084a8a19ca2ce8f9490e331456cb7871a3e55c20695a7eaa8958a1a3e5548b9195d44ac2869e93f47d6d17510225e4ec952aa5244bce50954654d0b08ea0c24093d08f2c22ac28ca5254a48c54b44b4a19492aa8a932a08ac8908832dc9289295128a296aa8a2a42408908c719a5285b850cc115aa28c50409713052509955424a40840a8a508448aa92124a5094a9d85086b90f1ca534285550e515a5542250f4f55724c0a12ce408a596e9288aafa14252892a9a22ab693d13b24c1262953d2da2868a835ca14955760450caa84095566459dad27a2864f450c5caaa14a62a4228651424d555c52d0990a30ad2041ca4c88115a1021b4832dcac84094a2382744c8ad2dc484a515518a2949e926564730569262dc7289094a1ca4096d1714b45acc50a54948947d29))
(br 140
(k 9 17 0x15922a434a28274839152424b4998ea9a8b08b72824fc9193521a8e81dd1d08e96a4b47508eaea4288e84f96aa289695928243410e8ea8a728518754d40ea4d56125a2b442a2a23e2b2534585354b4a283c90a949020e52e4428968baa9a1c6ac8c0a6a4348a8b92d41ac3e93a27a25a2544f48696aac8c08b8a5229686a6a3880c25ca5a15a2548699a1ae434850cd0458714d440a5a5349d086a6a8aac21724096a5245650d22a25a40c4993b3945359509d87725a24cb511327e2d4969724351d11d147395610b53161c64e871a3a4357109fa3a2b2969154a55105657505596aa8a3a2a2868274cd4d42b25245593d474718a4ac24349a9ca13f5649e95121a2b2a4a2a4882e46384753f38cb521a2549a88693513f1c6ba99a05fd7555d3f29216a33a2a21a2e49489aa7e2ae565150b921a8189fa3e4ece55049908527613e06516ca28754b4a08a2a3e0ea395030bb2521ac4e87525a4285c88faeaa69020244872ac4ec3a93e2545b13a0871d5034d410d40c8f88aa5a1154d44dab2214a69022e81d6a69572a243c99915252428a3a5a12aac93503e8b73944d5471561720d6948ab21a4f8b62c22243a89d156819326083285c88b90252c77252274718ab10f0ee478488a28fe19c2448707d25238c931452ea4941a51523c24c4e8b535c1a48b15109116a4754513f38c7752421e194122b48478ee408478c125424c9d51411e9f92138c4849a97224210e9f95624a94a7613a24a0ca2d240a8ad386b84090e1dd8b0ad1024849a8992e45d45c887a8a296928a3a46478b3843a8e55a061212922546089151438c2b54d12b514484d75d4244245454744fc5d54521e485351450d61224388792628c5149d08f2acb547cb1)
(br 144
(k 9 18 0x2947522a13f15a8a8791164b4a6855ca4a2a428a6875314a28a54a450ca893f4d45140775356d24a23a11616c3f887a3e524e50e51b5452242b2116479493946904cce55649193b149534790930a14542949d94908924ce509314291a5208f9462a8e50e520e458b52ac16a8f88792310e49843a921269d8a4a3a719620b09ca2855927643a825343c93e10723cab13528c5149b0e513e5055914240829a4d4e52046908508527e8a87929a46821426c509021a51512d13b05b584a493e214584ab11328ce50349ca11e8f92d0ea568525152352909b1762fc4f90728e35c2968f85351f44c47d452b22ac2143ba7608b10a948a68855049a895ab2969ca5282394908f1128f852a7615a2b281a2a1ca28c45a46588514ad0a355c55c5a93622e51c3a95618755c9f04595627d3b057c771840e642a7618c3f94a0ee167286728c516a16c810a508148c9490a26210a5285f88728c4d816c7127c564771d52d06b0ad4ac2825149d9792ceaf8aaa624f5750afa5a564a3ac2276aba068e9721361d427d4503aa46558ad1421290bea52a296d39444c8697528a5c89dab24089484283ea7647ce527a468a19450a11232be34a9222611aa4a8240d1508d25210a204252409594b49d894a3e72a9a15a26c2545b09547c8196215627640c9f12a14355ca14d4c1)
(k 8 17 0x818ab1491dc49b128a8a4aea53409b4545fa9238d2508921e2b21ae4c448d59454a295123aa4811ea29ca4fd1f08124a264a10569ca9da521360914d5150854b45294d2922b2968a12928a84b49da3aba88aaa22942154d13f1414549696a5149a90229a2148192d4345884291d0f20ac8b74b443d1f27e2a250485474e50a12624e84e8aba7e5045642c4a1524214e5085107524abaa22262c2ac82044fac29aa5a8a84b43951f47448c85515292e41122523485a93513a4ca5a09550451ce347c4bd4902bea2a525444a51f4948182b294a4aa4894a6a1322243a94d26a5652d3942e494a621621628189789292326aa48cd226514988ac88917223c16c9912a2152d06b09528eac88916281a821175244b4524e521c4cd1309f226ab8ac8a13345644ad574bc48cb111321529454c1))))))
(br 88
(br 136
(k 9 18 0x1152e471a3a534b95051d28d0f22a48d5503c85b2e49f1154948109f0af94b2e5071150ca2944d90e9082d92a13e4b8a996a1152e4ab10f05190227eba851a2a1c6116918a3484b91325b82e42dd3127c2623a4439721dd4f16a9a838c29cab1764881c69a94e43c51c9e96e26a1ac9f17675847857d151565342528a94d204ba86d12a988ba9d64d98214638c116408e31468e929226294038d4f226458975549e9151b4489726281b4b9125524cc9162aa2e5870934fc22c2e46d4a40ee8e8bb16e8d8b54840f25c8e320616a9f91b0a352c55aea0ce4e88e8ab07d2ec4985ca6211d252af8b91564d83c83c94e2743391b3ad1513b24613e23c8708747428c7712613e4d851a5619c1e49188b2c655c26d3f2360eaa596e1c613e45857d312564d93543c08f57d152422be9f90f2ec2744789f2acd905591f14a8e894a26729a22be2e4558758bb0791823ac558299222ec5d54c1d6aaaf61b21313654b1252aaa89c62624749305ca7e2aa5449d44c43caa8bb12644d2112526a0632e4988ab1033ac5da2a20660822c439b2718122274e32523e8e95442a24885da2a4983e85bd3f555130e30e3252aa89307d21e81a42a784e83ad550872448b0879223d8929562266081ec45aaa908948ab45444c989269188e88793a13a5d8eb0d62624d824d1d06b4ec758bb46cb52fc2264996324640c122498609362ed530b71368d8818bb01fd2348427c911234547b2e424ca99232acd7)
(br 142
(br 108
(k 9 17 0x1362344987d4a44f8770810ca24a3b89f57c23824a3babe0ee9faa615318c2049343c0c64d87f10f1dd1b1565d824cbb099126328e31565a81ae2054526c5684d8814a42dc4589346c27c4d9c666821c9b0948fa22a5186b14f26c8112917632816a90b0e1169189b08b08b50d0f27e718af849a468d88b83a8ad22a47c872acd10eb12926c25c4383b92626c651160318fa2442449310e328328ee22d450911161d64b80fa749221ac5a92607b2444ba4a0c621c7b88aa524d90209326c239170d60d62a4872ac12e43824411c872b48b0911ac244810912463b8459251f425cb538cbf04d8319352da544ad19455426c0fe66a424d4ad1d4141156a28ca748c68ad0ad116a294a09b16d58c26d3f2b448d1b091095a924c4acac61569f9d28a8d281e89089b514a5292a68408c88a889f3441854109f4c4750ad06b0b61fc558ea03522c518e20a31d4a18ad0fa30a420c2a284889b1212b44687d454122a2890aa212e1fd411a23289193b11f21ca181c43290e10e5b87753c50c9d92e08b1d4558a527d355d4b9)
(k 9 18 0x9b484345130e53a48c9452a61191592f290a8a2641362666b8b643c35c6692e0ad29a6691518a27a53c4b9ca43c654a408145529344931561c60e951431443a5246c558bb0e526c1367294538c930a18fe25c3a432a8a22a4092638c910f2544286a29520d25a9212fc5c82ec931726b848c1ac4d9268d8c50bb35c394518912425c891874926a28988c5242718eea487189f16e0b922c8782988b29c44cb706b1ae2e49703592e718d20ee26644ca18632fc28631a1e5d84cc8992e12e718458e32fc27cbb16c1a4091204bf1a2a99561d228652435d190653a5451a21a209f394c506515a264cd4a44c429cc51a22ed1b03c9190d63149738c5582ea3c8b54848c8a89223a49485d519242a297e49a761260e53347589494e1233148b176a28a31290974fc5daa61465c89485198b54ca285c9451ac918a8a86878518cd38c55a3e14e484438a1a8a29e1021f49096751416a71a865f9530bf2868d83e86b2ac29c1d4909460f24d44854514a454bf075264b905f8971568d8408ab54c2ea5f8ab24a7182fd7514a5c94d4c426246ccd2326b89288d8b91c6908a6899172a498a28622a2a2524e52e421c878e52422d4e30e324c2e4719362a65f91b03a8e522c3947f07f4541264496a2a4ab34503))
(br 138
(k 9 16 0x17224a1ae6b9691b4204cd13ea78628cd146ad8a296954d2912954414f495294c4315591a211e3445049304e926515191130d724ce90b726a45cb904c8e924d5908c926348898689ca26c568bb1d614325c9a84ba9e4ccd721e9486b956099172b482b479187204334f727e1aea884d96d22668a5226a74866ab250aae0771765c8a19ae06335cab056a5213aa288f2462ac1553a45d8a798a98922344439261820c10c154c5ad1b5c4558304695053116b13335c5fa52252565451724d84983449366408134529126a897509346c2ac5d8d275a9217623c6693108b902a987595613f3a4ba87491a2423a9721a20d6205631826b9312aaa284b8bb23c58c918d72ac1549f88d0908ea569722625545d8d746d4109b09b35c514a49132ec44c26d452922a67585fa362262be6b9764089594613612246ceb1ae5585253327e2628c9132364848f5c42e435c3a458c4695a5c8c15242fc91a361725149f8c123699851ceb0eb50c2e5310a33342865c9ae24650d1b5d44ca6a1d608d61cbb0bf46c1763c8d719a498ab08d92648c4788d9362ac4f8fe067126c392e12e2ed3f0d730451a526c8518879d61d6a28cd07d4643042ac754c42744988735c1264f86b9360b92cea79462fc1acab1472c698a821471d629e9184099aa98d70e91b22fd4509346c2fc68956b883ad530eb2aca28408a333460c62c47897136af8e91322c643cbf0912acb956503)
(br 140
(k 9 14 0x27633423e3a8559aebaa3619a2c6ba9c627618281afa2764a95925212a1d6408d1136255753646b87584093d254c10e32363449199a5240ee7188114621e3044089d27c6b86ba36182558b791b2ecb553410338c8d92933440cd712115913a66a762c635ca0899a76266899b20bb35d49494156ac8b92d21dd412765244ecc10653342043b9ae1569e8ba3124948f8478cd172ac871ad61c647cb70a39632b62369da8247ca4926ca86c89d99a2766b8ac97655c33503292be84ac87a761162b44f8bb36443d5723e17e498898204d917d4ed3324647cd74a43346b85d8e3102152b189536425cafa2648c35c918e347c35d03535450276488b55142e5032fc3a5690244bb514d70931c611612e498e34ec27c29ce3172818718a347ccd0718328e3514558b623638d03304266266a3a762b42e4bb0bb35c1b4ba8baa8a46c55a0619a35c5c8e347d2109109d2e42084089112aa28558d70d748c518758b91ae568b79450d72e49f0b91ae9583ac9f38d750d71d628a5d8b90b928d3336535)
(k 8 16 0xe351440cd10d723ea0855a9208b4a455a7613b17626d29142898a18a697217649821d1309f06938ccd09335c558a793f14d48c959592925c94204da8a4485091338c558ac8a1226aca9a13e2ed172862acb90d728aa49290cd1ae2ac691291452244d850c99a5257cd70d723c4a44d86938c558a524d570cd14614652c4ba262521fc5d8b935d1f0690c544c5149312935c8d85249f2663d85a9c61c619a4996e1264cc334e329c2e46b9762ad3b48413a2fc9109d0a546c1f54511e5d887133116898a310317e5585f860a0655c508989493643051326c1dc4783649b13a6084d96e1822ec7b09b46c18cab35c23e60854c5593d15326cc114224c3048f84f9262ecb71721d608a4e849a765f8c551414324cbb29247c4b87f18218226c49a26314146629727282ec810529722fd551592a21aea4840b1a9282aa6a08a654608bf14909f2045d9720cab886b89d2562ec4faa61764ad35514d94a4e9)))))
(br 85
(br 99
(k 9 17 0x910978e6848ad90e10e47d1d262489d628e848a3976129424e511521213d21c39a7e8e88e9112526b85d5210a139426235a7e56c4c49ea129d8bf8eb10e4ec4fd1d46d9324ca58a384c45fd3b147232ad89f93b46c9364ca592b6cc27617526a2953127a21d1108890e2fc4445f4d14f46c8734753f0d708109344452a621268ea3612b4ec98868828ca536424ca90d94451d05a8d9444d74b417e6c9110a6a3e232968aca924c493088af223a35c6326247d3d07d07d23e43946276444a0888ab247429a688d611d5645292f21c4bca30934f4734256311f23a27e09695a848eb47c25ab18d9474730912b69d84f51d25e2129d90d18c4ec8f9aec1875896915044952949311670a347c9889b3651d0d11b2928c105247d3446b8a1394bf31621c39851d3117c4c48393d1c4164c594e0b54c4398a623a8f8399421429582d53126c2646c89535d111470955e4ac98b14256c9894903992a5bd2b14728c28c5d455ca31cc6b8c4a7a8f84aa7611f12d4f4531694ac5089b1ae43a12a981b29894a25a1261fd6313f0fa254488e62224b46c92b12d47c874744549684aa222842852112d2a4d715f1ae111292af8a654cb788ea7e22247d4704557551c909771315bc978a3abe10e9fb1675a4613647c8682948893b0a55044ed474244c49b4ac28a505090994644c5150b522a4ec84a220d64653524446414d47ca54249a95a09508c1d4449214ac4ac4ac4c9a22a444a7a12b1cc969462765f8af90e2564c44c54721a4d8548910951152aeba85a89158c8d92d3446b47503)
(br 96
(k 9 22 0x4fa222324348a88a91950405d455591692eaa593d053a7e5fa22489294c44381d52d22ab391f2625e4b092d2a2232ac872a422844642ae81a2a2ce1acd923e3a4811210ea3489691526427ca38bb43535119242123464755344549181d5152424b53509aa32232a285248190e2fc3583aab28a8525154c44552d1453a4810810e52150d50453c4ece905d91f50429e48a6a8685d88aa6a5349e94523eac91a2b210213514cbb2fea987508122a47c969232b41d2a9a5607d1491ace538d2913b09eaea27c97843a5ab184f86b4541c63a8b526a45416a3587190eb1898aa629e27abd9312de5b4b1a46a3850896850a2aac93523e0d62fd314ac5da225c888847887282968bc88f2620e68fa9a08108147c2041948336471a821761315c48325694a8a2b210e13e1364894e0c64ba221765b813a5389710e8890229638d294942be1229e88713150511088aae968a092d27a4c8719534a51542424a4683a54d08d174ad1322b2949111224d421a4f841a222d427c41a4a5142453513d2423a88691148c56ae2145504234a9a4a1d44c874a6a20610a49496935121434e319713162ca796d2929184396a88a8e0a60a2888a6a41a7e4bd832eceb)
(br 95
(k 9 15 0x4ec1d4424a54ac2562129694a3648317614a45491881a4a22a8c93121a4885283dd03424172a2a3208d2a420ca515a928a2a1a1724252d0911a21724c881a6214f3647591a42515504344364235150ad1469088a88a8ea488519213a43a50d06d264b912d0d928e2744c95a28e488a99767588694a9a8524b910e0b9524bb21224c528a9a5a1c69d88a94514a4ec8495a94827e4ec9894e4e909246688ea4e848c832644948a9312448510e24426248a2a4d4b905ca1a4d85c891a2a4c54f0968833aca794a1c69d871891425470b705296ea789b08b29c51d3b08b2124389da0e9589d84e8a529c14675a0e2e4bb4440a50e95153b22a4886d0a511528e4ec505452e48514904fd23214b91a22952106909114a49a1213526424c524a8972264852d214a4f50904d89190e5ca2a88848d4512a29428c9190a548919412124644c89f9520852e424519212344a70909092e422cd10b9214548448d643a063160fa23242852952958a0ac20d11f5491470a946579054a322325c91124234428d0759c5448aa6296821c750c61a44ac7107f0d24884383490a2369295226c115244590d64c4d10851490d61d29589592308e2563590a434811412464ac4d51111b5248d0632b45d49591921a1229892d2a2262435351d4b90a790d244a48eb0b726c993651d)
(br 104
(k 8 14 0x9d8264a30d912d23e5194a1ca12120ca52a51d13612658c234364a528c24cad0931463684988d14a54a1212a12a0e6a689ea520fa8ea1222a2a64a8a98e620c519d613d454ac88ea6a464849225d88a825a5d83893e888365111352228c90275898936222484a5040c871223582e8a54f421c21c870fe519b226c21c488d6b38408951229883648114a255110a487f40c7d03a90e1fd1f0528894f42323e90e27a484438fe49a3a5a881846a3e20611d40c7f11158c3988f13c2468e891a423942b2ba93f2324850309094a2d52d12125a22d1111d2224a42228194a8483983e9091fc48a2a4384ec910913641fd0315223a5a86c9031cc16a8e8b193e888d60d920447436444a5a4441b252a12438a391129645495a0e0d91ca438892dc3949928cb9)
(k 9 17 0x14108f26a3a84347510aa388484fa2a4348d2520b527c21a4f91a11642a221150eaa08a488a93f53c5d5194d49113123e5288c9091454a496822d2d4444b4aca2a1462d274a6a9589483192d29447c74a9a23e9a89aa32246a495a14a15c8b85188b2dc4d86b0a514f28c9f92e11a24419495a6a51442853c592942dc9b141242569d21165b8ea48c568510d21144848d0a0aea4c4651192922465652b5142c63f96a0e94ac4d94a7b88f838d1f14a238b3a9e3a410a2b4e914c4d8718d604759c35a3243a3a11151c2125b93f1094ac54d470458932dd633a458d1707590614a4aace0ae14d2f05707314a49a4214a0e625a1068494a5b9465d8749192622122648c93124210e3a490931205811191d29a89d92d26226491874aa68e8204b51b2888364871323a45488304ea9e918568a922d291111b221c21cb50d910e5489d16322ca50549ee28a8491108305490684a7a0f61492048e91114cc5854cd92ae4a4a491108daa68f906748a3829a7653d210948a517c2b8a091126ab1a5e0d927a3dd6308e8e6749214acbb13515f26a9e89a9d23dc4b52f13508a9d28889a9114bc63031a224c8a51350b50d20e64acd914418d171520e64f52d5044ac9893525a1ee9490913152c2a28ea7a212438969094455309690e3a4242968a13dc244d90430a618c3a43a9512423996a11e2324391d2a5232e4d7)))))
(br 136
(br 76
(k 8 17 0x21c398bf4742a23997204b8d62fc63a7e8982e46b17e848d7063a7a4a4978bf2964d84b4730eaa984284d86294a17e849162d442486982116116969ae4185f85f27a246a788f93520496aa617e8d92913a31c87063a3a4d88ea7617e13f2fd1d0b520c1d50944c22cd724c44c2549683647714e398398b69189b0d60d748c933ac12b4744ad5921a9693d0c727a8a94b11d21ea781b52d10f2a24e97204348355c97a5a8989492f27a2550928c22a8d88d9b222a758c1075aa2a588d9ca23a4f45044ed5547c5449e8529555052b13d13d52d29424e3)
(br 148
(k 8 15 0xb94848491a3942e46913121a3949d0c11f4434a10a324238ca503d94a2ec13e9191634429cc108b10f2e4970b917e4e87194214235c5f9262b8978bf27e1028a9230bf4b487b1627a10f3052526a10f345151ca17217268aaa18248cd71b42266c8424d10f428ca115329e4f4d70d7234454899091ae284c120c4844855713a1164ac5197212b2e444d591f4959723043e91b13a3949f91521ea785ca6227e4b44e90f2942344ed55185242508a7a2a4b49e89094a8484589335cc5)
(br 58
(k 8 15 0x2aa4a839a1e8487285553108118e9289d22a25696a12083424294c5484a894225a10e13120c87936688ac93a294424d717e3c8439463c87322c4d89f21a9681cc29ce34b41cc9b22628c850a30a317e3d8a1146918a5a264282fce307b14222d2311d17e518f22b244c7189b1a236a4208e9165faa20c528d09096a1a4e9721728c85288313e24c4b84997e16a1ae419362ea2ea22cbf0ae4e85285a93668821a409360e6428871232264581ec45a4643ca506b2424f85545545b2c64ac5faea12d256ba886a4245523095a4242448d2d17e8e9465c84849b0572748d09f1c624c20c3592e2fc4b484890972434a3314d904389d13e284b904f91652c5fa2612e52c5f90f2463d83d8730a738c8988b3ac38c285131ae4188d90f2ecc1)
(k 9 16 0xfa4c427a564c13ac364d712542416426cd923224a8489aa624e86c84c4d9424c510d3a42542550922668824cbf16a1cc4f8a504e92631c5c8a50e960c56c24c531761d239aa6878474e305c9c62847314a1427588e9264b825d1d13e2ec71a260e30972264f8d6294b1953116a5a761c60b92349712a44c27410a6c96a25427427446936254c11a22120732346908d9ae418e928413e469726b9466c8d10ca20c4a84d9821ae5a84d93a1ae13e5c98a4087e22652840835a32254304792123a42d4d1040a1250853d3518a5c84089311a1ca184a109b1424e8274a125435cc51723484a84b98a35c314e908334443cb92942d02552d5e428ca5851a426c8498d12d42946b9d21d26289d04eb2a13a8483c91312a424bc8fa1c626c62883564c10a326a19438c5194a26c26a2c90d27428cc52e451534142848a39d6294b19130bf22c474a30d910221e4e84f50f2964d843ca31ec52c8b090a3a8988309d22654c9313b46c20c4ac92a122d28e8e513d58c3055122a1b28d872a9671a9e0a7946958508d909d1165c8d143c1ac970a5182418419ae398294a30518b94ac968458a32945909ea9e4750f0c13ac2264e8ce394294831ae9188988986ca3a1cc758d754c29450a3609b284c72d487))))
(br 142
(br 108
(br 104
(k 7 13 0x19a25a534949462a4146c388d073176568469521382d42d48728c9d92909310e568a914c918872aa4c89f0871323e8a908d2265684f88912928c548993357114d0909163a84589f234b902986b1d45a84c8fa4949893614d2e4568b546425221ca313622ca5)
(br 144
(k 8 12 0x16b12b226ac8534a68eab58a290e91838c8729aa08a0a522de9da9e10653c87aae27ea793525a4ed6f14f514a381d4b50b92044eca554461c94841a8a30ea082e4c2afa4b90f55c5342febeae24a55950c2b428c2d845aaec384588e38d8722626d411131292362b5431c64cc8314d0b966d4f1452b24c44a47186b1364fc5444a55744d412664b815a71933504a297eb3810e4b8a69460e25489b14a4099506b8f214a408a90812152914f29a0b221c56ae21c438c5314329ea2846d332ae15a33a4b88316f2fd4307115aa2a5246856856a360bf4cc5f455cad50d290ad18eba850d2935c25c214ba8b928c4cc9f0ad295a70948e2ca840a5a214b919a2345a83b94a282568948b955d4d1d555)
(k 9 18 0x2769a88d932172294b512e16a4485190a2e43487b8a32948c842945554590b90b92953503991b1c69a93218e4a45c892a362364c9552a4264528ad0f726c16c5908b08731c971190b24a4830a515a1462ca4615a23420c6b9321c68b8b911717252a6a0ca1ee8d84498e2e4a91854109943415242845ca91a43a84b8ac93e2a4b51360ea5c81a4a926a35c4d94a1521ae5284297226d4d09f12e12e52a769881c62e8612d45483348d136136174b50948ca548949192b4710b554410d1c428ce32d41c4ad14d3147509d8e226686884a360ee718c71154a49906288911b2d45689a9320ca548c20c516a309c6a0ae225235c10a4c99a0e24a4b903a9721c652a9a29a1326b96a17e35d3b09b0a31061066689f91f21c74a9a25629a38c38c472864383154d14d2945c8eac385c8a510623ea6a4613608354c4d94321c9709b2fc2fc628b913e2953b0891ae4c833420c4cb0e25c5fb2226c8c84d9720b9514e94a446425c8f877232c28a9a4a112a192b17e22671a2ea088b89988728638c35ca68ea5285fa7622e28caa8718bf5048c8872765a828c669062fd2914d0cd17e28a928b19d2a0838d4d56410ab489f0bf50529314286439170ca2fc35d2b1414ec4ed190854a4a91332364cb020a692e12e7498a11a2562149f0869265a88b33416a4b4cd28c10e4987307335c3e8eb0bf1121f4a308aa824eca894327e4243e9c64c8112a096a3a48c85aaaa214a908a932214a283a8855549b5c481)))
(k 9 18 0x434638a18898a31ca3097225238845ca1972408a9026463a6645ca69454642a684a7a1ae089424394a93341c4c54a4394568869610cd4a499072a52628a0a9a25218a4090d45ce924c0834a543097106999130d703f286748a1a1218e3a9262662e4a196145d210568e60d64d87d344256a984c8749194345ca6644c34517044d3f11c44c5d8a34ac1cc9089345c44c6895320d8709eaa6878ee0993349082ce89943143282909161ec2821ecc738c4984a84498a132638629728492e08b0b64b84b92654838c24c9942422c909720a65497e12650c15a4997e2ece90bb10922c3942a54f1431d284884a7a5449305f9022fe99a321d208491958440926668e619a2d4a8a620b7ac2a194f4850f043d432661cc5b0bf252464931c668a76286066a329f93113f3a4970a51521413353f20c4fd51169089106112a184b9c6a09910ad12e28c31ca95c412a51aa21c668a1212618e8c9451d29189e85c5091594a4811724645649e9a22b2a88a8a6287a3e2520834a420c8f9021434a4bf129129224c705f9028c830a62548a28c70c712b5848112b106256aaaa60e6112638668a92042246395a1465f8204cd17e31c9950c71a12087a8644c9f92b61c54c9b0cd902264a98299162d82648b2fc2629993b0bf54c7b0851367184284394d22c4ca4614109f50d2926201e90a408c5534286286878ea07550d2321c205191192641841e94a519720a3454ac93b2262d48129a4c4226a89615c447d411715657904a90284820ce315a18e4a8994641ca265792a429a5184394e0a3464991365c84c89523e1265a91207d50c8a84cac244c8f9554a447c268ba877224a53452d))
(br 148
(br 143
(k 7 11 0xa290d50483282a299a4b8d73943955506b9068c86b95b2aa91886841a264652d044c8935c21a6b9065544ece51131ec51a9614548c35c9326252c9d866aa626251a1e1764ac7289e94312eaa84493d0b5a562249e92ec889e8ab9c62b4448a19aea585d8d718a296aaa5a19a2a45194b0932b4394aa97128a4ba8227a126ab93b2962965c4a343d09)
(k 9 16 0x4242129598a29e20c4d9762b487844d152424cca5852a8a5349a9ae0991ae6291aa79021324b84f9120da1e48308112e20d0933418a7493a07d106264cd3441ae0b666897394a90b9113344728a90959726084189326644c39519334528a59d60b94848ca8a4284994b43c61c55475a1a25c61c53c5a54328a8995517213e35ceb45430486a96182878494a2a5635ca58688d7256aa90f424a155c25c2b48c8d71ca3a4930f62ec0aba129e9261265d8499511cc5153343c4242e418a4b843126848e950c3990f04ba128991609094510a4f95515a8995352c256848ad09913e12e848a509924ce538d3b0a98aba861063456744c5143a8bf15a5842653d1614544f45d94a2863164093b143265550d7117141286b390615a2ce6ba9628a52d7117e89a121724ecac8d73942a4608609d60d12a24c8e51521326099a296146728ad18b43cb914b1674ccd74642a42a4cd0b888344cc105fa265c820d1316152c549ae05cace898a96042aa75aee13228454ab286a5a1412a42ae958ad5145a42e54520426242a9a4b42663a8814d427e958bb21e2b41e46b8b909b3049693e2aa4c44f9a2073564314eb0d22aa3e8554a32e427d450b935c5649694128a4fc9b09f91a2e4cd20515115075083294554c524a2c9850a50568ea3142b48d5542aa2b48d15529545484182234529066888a9322aa0ea4b8bf0609c62fd8b15522a14a928d111533426cc120c0eaaa8a5264814242742aa9a93211613e9a91523455c5fc5d92b4d422d4524a26aaa94a25622c518bb12143c4f0b794f145194a508d14a5c8b893a11a568b21ee43c6653327e31aaa852889aaa90890a6a1724ac41895aa6a284cc9b10624c5d8a3454813a42e45fceb0bf1360ea668428812e5551590851526690614b2e44da6208326c20c9f08322c499ae0a113641854ab24c4bb434d9))
(br 154
(k 8 16 0xd91027484ecab93b204a53a4ac8695848d8c71c61130d927c1d52322c22c4b89f1cc204e30a528cb902651329e688b49421260e32e4a1484a195315953c4c8e6236132408ad33427d450629027589584695a28cb90812826b9b208155c438b922e153364993a51504f89312e8a8365712842e53b23e988508e91b29282a26baae020c8156413241aa26685f9d62a20ea4e9ae6c827c20475364b90399b25082ece930447c96a8213f22a54475126305314342fc6b8951b22d44c4d10d93043649d035c771264e866a3e25abc87191b4f435c4ec4991f33452caca5ac087584992d106669134549904389191625a5197224c5d466a3e1134b460424c6133438d411821828f9321726884c50d1c60cd1c46093a2041d638c3d8875d45d4a32e4d91d519)
(br 160
(k 9 18 0xaa9b22c82e4750d220d21063a424ec4854d28a2fc890e325431ca90751a238c418a939492842890952868484514d919418a22521276087112909b23988ba1a7482266c94f2128a856a3e23e72855c8d828d4b2262951f42468a7a3a42122e442a9a3941ad150d724c27a718d72468fa3213f01e86d1cd1f1ae46d091722ae688399d2aa8294638498c754d09236394334d14b425eab875a5a2ae6b94f1555650d26444c1d4a28a792e52d13172a691748451519093454232a69452aa1cc4986ba1a1c62da5e1d22a525092a2e3487191915b2562fd452621162ec718e54942b45d9451ca8482d893262aaa7606894624a4647355c2a4932145345553f2363a498838c89a9a0e655444a125652124a12144d0d1090bb2122b5530d752cc188ca46a2a3e0b9454528990448a92b28b8751328689da422ce50c988668c11764a85694345416c4c4cd0b93047542468a5a1ee484484485455340b51dd450d713e5ca32242aa92d020c4baaa4b47503d1854b43492f2942e5454242646689b0ea27c24d451d61328484f9722ec26cd7454d92044f489838c4f52116ca58bf1213a53b0e9494428608e9172868609094541d29082a5135144253d22a4346892619104c92e20d550972965a53d42474872a4a1828692347c2e235c18290a8644c45c814548f92b010e534b94849daea22a629331062655511b16744c53d2111b5542b51f17110e8aa8a14d484e93648d)
(k 9 19 0x4943452d23e2850926243421a3aa4214274818e50a123a44251f21c5445089e83984498e968e34248681c52d12d4348f8e309d31c47cc127a8c8d126404d98e38ae20c543420cb525618e28e86a2a968d12a210e4844ad45043a4234525262529b2093113294294730a538d091d225a8c9312429d8418e50b521a42462886aaa1d63a4554d913f25a4bca1a122e51514a4c821e398e3294729194ec2e24251523210929435a89a2a4c48ca5a115364978a117218a90931434425251d42323952d0832423a4a52865149892521a455172041754854527a0734ec748d11429290d0868c7365152341264ece928a3ac8988988f982075364b91d22666ba1a4f42a40cd0cd274815a49090d3a5251a2090a7a18e54c7193d495570729551824b8baa9609346d0f4ec28a9095536443c25c2b48321e3989291252d1f4243043088991227447d3d2a2364434e91510d712b1824255723eba8a88429823452d12d1a2334950c12d5192641421025c9612ae6c93b23e225213a424a4ec8114247d590242399b2274e95446881a5214f4484484d94c431652c4c48321e3b88f8d217650898945069484ab8a2a3e296979b212e1ec2b51309738c5da768482666b8c54848f9311312850d0a589b14b38c284364d120c5650f424a88424834852d2954d))))))))))))
(br 117
(br 94
(br 132
(br 137
(k 8 13 0x14b06b09754c4b8ee518ab83592e52cb706b262638bf2b41675fc9f22e418b391712e2fc6392212e262918ee5b85088e29e298b382987725c5b94628a1dc8a897a4a4f84b91720c3144b97e6484b53f0a630e4bc9f841a823b841a4622eaf9760a0a5e4b8534a2abe0f622c27d5f4b45852512d4c450c94ade2beb3aa609f57c5f4b69612cea285855f53457d3d48416525aafaa62be97896a968b9ae0ad2424a9250d14a49f89681cc951dc4c5150aba5a6b850d5749435d2954c08ec394d15348c2eaa092e2fcc70bb15a25a638b7354102354184c72b435459cc72a42a44b4ad54c54c9f51571)
(br 143
(k 8 15 0x35551052b3a594c28b2a92a684854d30a9486a9432524bc9082053f5256d06856953450d51252928b285351b192b494b0d722e948c714b1553d087a9a106106206b4a9a528c52da4746a84a5691495056514d2de91b1a0ea21e9e8d5098aca48c889891235c49493d494a08da282292a691b0a531c1a28e9aa20655818e3c94e28e5c8ab5a4206a6a46ba8545692ca508ad14a4759719224287971087a42106618bf4a418620ca550430cbb05da9291856cc190617e819430e948d3f5141ae5589313f08b344484a52461e4a70770ad20cc312918e264558a52fc30c919432ec35422d290b91dc818ab28d2d)
(k 9 19 0x2e44392903a45352151cb910e59c15d4527c2ce27d4709f2464389ea7e618495210a316127d3127a4a4970ce0a08a559c9f90e5d828d1523613f515212520a51471d2baa424b4455111214a53d10f28e9284fd3d13d4c45b5210e948c8a8878ad9834f451ca32960e954d2315348525051afa5c48894b28a4849189194b4950353c4ec4549091d0b94f4a30969154c451d3d13d43c4f51d24c1ad2504fd832369e925262418a385154b15a90888a3a10e92a06b38a28b892d48c4b4b728e2ca8a8a285dad225c112b889f28a8794b17148c3a4b394b5952525228e15758492a462c25ba3a2422964852529421e57c8918e23a949470a528e40c9faca9ea86538b284b89508b4fc94a8a31428c25c4a95a8a85592217214631459d4548459cc70a352411641a7e2420cab39860a52b488a069e85c4242a1a3a51d450474a946cc514f28640c9f94a748a18b3ad252c9182a2a396546ca292943c51cb297117140cb794323628ea292953d252fc4842843c94758451c328a9abe1dc95091b2e50d2f1752964bc514b8a422068aa9e14b1ac102a28bb4843c92d14d030a8ab883baea4a84a9aa454ad1432fc28e62caf94f14c43d5b16b176a289091725243cb38baa9e0e629c2987762c9307325446c54c1943c86b51cc722e474949212a651d8b24c54c5364c3162b5530d631825c8d8e62dd8316512d21ea99850879165c8c0a42a185085f58329c5594920c1cc51c51d21286638909724b488a069e8979490954c450cad8a0a9e2628d8a1a464bc2a22ed23262a4a8a2ea206a2a7a74815aa193d296a989e94313e52c50d2153c9785d94351c62c514525752e2a795717550d230ab94f52448d4320c28aa793d0c950d03494d7)))
(br 116
(br 144
(br 186
(k 8 13 0xc1514368458aa1e41e5550790832a45b81fc64972518a083c8b91fc5b95a085294ab0399ae4989188b2e45485c94a6b91d039a46568288c12aca74f432a4c4790a72945b48d0c90868f2a78bf1f4554154c90ca5c81111e4d753c5f8e2a88a09611712825f54508d90a1cc5f495554554a29672c28e846c5f8972145b81c8348c62a49f8c12aca286b8a0a3a328a3a4a9e91220e141194504b90d21ac3995a14617ea382fd412b4498399862ac8308390d50c3b93e0f20e64f8a196e2fc294ab29e2e2282438ab57c494a0aaa07327c584aa96e919ae6c85b8a914629cc5)
(br 162
(k 8 18 0x44827d1314f1ae20d0f10316b2ce879072dea193b23e08527c879232a22dc5f89194e9391616f2ce41c27d2722c35c899432ec431521b225c20c6193b29e48c27a27ab3b0253d4314f44c30c8994341c8b08791644d1f61c142308b71562945384089a10735c41a5212a294c398a30e2768ea7a0559924a461544550a717e14e20c4384197e30c8516e10a4f85b8afa3a192aa8605535c48b03ba2641c2a43b9062ac1dc9f14e5da7e15f27a9f90643ca729e0a6a99470ee47c2b50704d54322ca98630ee4b81cca70a720c1ccab35c35c21c39a861dd23043d532465388323e49825d0730c30c459432ce24610722c530b68a63daa65fa3606522429ea491f4f44f50722628624a50c4a54935c525070d744c41d3d54c1ae41c9f15228427c7b10e22c3584094e2dc2b4c349cc1)
(k 9 17 0x2b46c94a0fa929550791848e97126a548af9811fc4d49e92e5c8c935cb89521e454d1d2aab48364a55451b3321710a5172648b093d35c568f22a414a9e92546c5443d61c4942953d14d2c262862a9214a4f430aa20f44ec952aa08356ca994329e5c48e9554d48b0a918a18a3c8648ad0792eca52aa9f85c52526a6089a8172538f209724ca10a3073284830612355503ca524d4c90b92da568a693d43c0e6aa90d2522ac40a3a0c909735c3643648355435c930ad29c792945544a88119214a8e8aaae2628aa1724f4508ad01f5295b44f44f5552e424653a369a82e455236ca860853d3d46d251121354f46505c94620c5390f176628da0142649729484bcb944423541154c08d0a622525449e844479554a08d92941540f2282aa8aa27cb905543455827a528aa2ad1b0b08e62ac9509e94d154656540a71cd5305fa3a4086495546cc510d3058d0c51552944f89f8584a518a9489f97218a408aaa4a17155492a1a14e2b428c648a72e44f88e90227e86820d3d4a5871e41b2928890b94f48992912905721aa0839a7a4c41ac444a72e5550449b224c11c4493b29ca50a312929c4198a11213d554a718a9f91614a1163d88e873029aa687845a464cc1cc3d89f8ae4948329c5549512324c2fcc307710f12635c4194e4b8a392512535c8691d2ac1845f53d0d927a8e9712b51b13d30485)))
(k 9 16 0x24a2aa53c4c41c4a54d49fa52a8835d1103890629d512ac4d494812652a229e84aa6214a4c52546c29e1262245387729412e4494f14f4a56d16d2fd511332524fc91b02868988ba8b091b24a4f48fa3a17e47c4951b2ac27cb90812ea4fc5588ea366353116108950450a1ab495217e4f4a0889052aca8688d88d90d2ca8d8a198a40ac21c4292c0962102b888da828e8a38c0a3a10ea093d2629f8989811531494c43253f13f5c52915309f4a5412c22e22ca4fd491672aaa0830ac28e8a48b2ac228224cb498122420571434852a21535440ca224a7aa210f54ca4a361769fa5220ea08a6824d51504b8846d2324a49c8943412e948934c4b55142aaa985fb325448b93f0bf34a9a82924593535c54cbb14f5c49fa8a2a25349a840a924a454446d7508b2142e4bf15328ea2a821462ac548a793e2ea45a629285f854d292265541dc6b89197ea4b020bf4fc205492264d57105595a23e5f95511b35c54d4313f52454c2dd4544c236448a9a8a27d075044a4558ba95a98a3a12a126ad84c8a32fc53c4c4d727e254530d71ac2a64c4d71dc4cc81851d352fc9f9062a252c9fa261754d51f11d41d110d70b75c45d8408b8a661235153514549d610c69029484a5711c4099144830990e2254d70518e2224bb0919ae4faa227e554a68a8a664a44cd250baa3a5b45ca6a20e4fa22869b20a71f49484493d654b6844861553286226a79074a4495411274fc4a429ca490754c9fa7aa285b4a8a525a5350a725220cb093d4c410228255855a62ba84ab1a0a72ac9e96111f1cd69053ad22a66b94346c9489492515350c9e8b085892927aa492529c24c224ab06b30c4194341c29cb49291232ad1f0ad44d4547427c5945c54523a10a2d54125244850c4a48927c27d13089254558a11231121129992725253ac21490bb5149494e1765585393e16929d1f226a78939331691169a8a2a824a507434c1))
(br 136
(br 108
(k 9 15 0x27c5585ca5e2a235c4a5552fc08cad85186b95641ace12e358204d709f2e47707d1462ea0f24288b09f2dc27cb9122aa84187d294559c612a1ac97a4e5592a2444586b0b925cbf0d70532ac40c6b0e6ad827e4888b2fc5190612a28c7714f0a351c52c9f16e146939c69882ac950939462ac4b97e17e2989f8d71dc2642fcab16127c5190615648414728c830a32d45b8ab2fc28c9094b14d4f12156c17ea38a38ce28e28d270a31dc51c4f8772dce343429e418b388338c2ea9f9225584196a264bf0830952fc7708322c5d84592e21a25e21c52d474844b84347749ca313f29691a3e12a0ae21c4897622c4c89f8bf2965b86b9262962469385707707d52cb396e0c91229397e14b1dc870a892d15c1dc8720ca306b12f18c3b88b0d754c9744c2a699835d2150451d2d23e0a338c205610a59064f89984fa5a504b959c4749492d4fc1067184fa964fd550998a5a5a27e4cc96a424f8bb04aa664b8aa96a2fc51ca343507)
(br 138
(k 8 14 0x1492b630c8183caa65f84a45c94e27cd12c22662aa5f853a06a785385f946418b08bf35c1569783c90f25a5189f38c2842ac5f9921ac1565f8518d628459c318ad9ae284972e412e5c8d72923b828cb90a135c46cc920c2aca488794671851cb9079554234d706b133524a115528e988a99032c4a74f454427ca89922e429c4f8a14b41f40ea5c89f29c2e46b0a720c2065385c93e6b8aa848a6227ce31e5250b92525a457cb49351e453c33a8213b38c63aaa13528eb493d2aa2e52d0b929e2d23c95f52507)
(k 9 17 0x2649893d2c43a8ba85c85a9324a4bf12929c48cc28868b510621a9197e8f849d0d38c474354554554972e447c7199225e48c8d9ae17e5a9229e8694792523241722a66483fa92488a75d5251351533248685ca7e2645a850a5289aa22142c41d41e4b124ab48a593f4f429c990e30b12467191d2d53d29c2d4d707d2ac5d89f12513d5b54f524434a793244d5109f1426484c56927a949821034f41069e8d713e4581ed2314a42816e538f244c21a0ee9e94a428ab10f10751ca31420f228c9f1d410727c5f8d71e4b10d70c22fc538b12aa0c2839321312a20ea838b11e41e4295511821d50d5a415f44c29d5b13d2fc27ce354c5ad3520e4fc44c99849d5552c9fa1a9486b8772462522dc49a2615628c5b9c607718e89889ab6226b389e9ae4944f471a623985852912938c9f09f41cc94b40c1654aa8b12543686b8b10a713e474951e4474810c695524a3c9420da634ba8fa2da12d284c68528ea31a6888e9623c8855a41ae25e4f41e52d5543694214a4288116d2c46a858a6a26a60a520ea434878a114912921410a2342152929c830518a72145b8a11d55504194a0a52aa4294e2c4509ae26a4949f0752a22922c414e458ea6b8a3b1a12eaa83a8a526a5549f16d1aa5349a95524a8785292d25e27c34a4b4a535c428519aa13d5550f11f4d5291e4b910710727a6b82b8d747c1464197216e28e1fc8323e28ce304294a28cbf0428972ac530792a24a8638c49c62e47705c93e1f4428950852fc27a5c92e31c2fcb70ba226398d60a51556546127a1b44b4a893d2da3a89692a494a132521)))
(br 134
(br 144
(k 8 16 0xaa8a38429292fc51ca72e41f4a3ae20795a4aa8772842acd1083850c7f51ca3186172634a91122e57d08b4a4688c129c2149497e34250477055877364112a3942b890641d4d28649cc48baa7e0ee53d3125a1c6364316448e30e350c68afa145534c4a0ea38365a155451ca29152aaa085245b55514a83835a2614a454a715538d290c10a11c61a56925228e26211220d4f38cd95c49f11307748c246538a92ac1dc294a707f51c832ec2c2312a191320e2fc2fc8d94a5480fa48ca72a45f8955240c229c5f9524a4690c134a214ba9552923c8528c113f182286c4a8a5d4890bf0bf5143b91313f24e28ce30afa8a83841c9f0a6a52518a9554d9189075364d14742fc5588b16e29c1e49f042862aea9893328a504534a394128a8d8d5a5254894a5a04aa8a214890a7544949820930a78f2a39230c11fc48c7327c5d8bf16e28e24c8b12e252514a9364d7)
(k 9 15 0x25cbf033a62485594bf51c27c771332a49f89f4fcc6a96b48b525a0f2a88294a9264296549429482fc51d3114b1e451ca32e5491150854b454a82081224594a8896945226448d626a06b27d2d05a51d1ac98a96948a88a111223a25298889042a62b4838d315254b1e45d4102a4913544953042645c8664519321151224088a9325c5690a311518293b123122e5135440a3a5ab48a38b9454a3226172a5a6216a29c22c49c8faa25188b85da4e898bf4a4d10e311d2e224a5597e2ec152246a397eb08b0a9627d352fd6132225c4f899ae22644fd4b09f1e49114314b24e9a840a5a51827c6b92a2ec254619322acc103c85589a93e4a9c61768f8a3871a6a4b44b49a871a4e4194612e2e248c48c9527c559ae11d28c488971ae2ed130a394623428c99019d1d28a4c96a28a4a851d2525c1dc524ab12e264912fd5104a9ae0a31445ac912fc51ce30d744c22c558a592e1ae4a8a58e327c475131a41dc1dc2acbf35c518a792e17e5b82be5fa2a52c1c64fa5aa39135c531049d5127e22cbf25a2ec1a25faaa24e4f8aa8d712627c7911d0d727c27cab9c616e35c9f97e1724755552c25c5b85baaa2ed134a4d9))
(br 138
(br 152
(k 8 15 0x8d8ab0d515a539132c46884085fa9214e8d85f91b2c428c2156938c2a658569284790a117e948239511545591b1fc5f84943893e3c84f90621425e2065891335c5f8aa830a825685693e0f28792e15a05713e4183c94e5054714755421440c834b453c12d6713540c4fa1e5182b4154b3aa20aaba83ca6ac485f9515242049aa364897210a17292825c69252b08afaa615a28ce3071ace17e13e71a5e2c46716914f38c51c244d72d2524b903a9720aa4888b9c6a08a3aaa156afaea10622649a5a0bf2ac49a366c8c38972be1561725149487729e4f90629e28a4a49f27a12e12e6389313d5148d95a2acd70b916e20457c62d5125a54c9494615628c950a89722ac912fc214878ad1062fc27cab020d671dca305511b244a138cc9)
(k 9 17 0x968792e22360bf46d81244494718a3a8635d5109913e20c27a24cad1566b8a30ab15525a51a0e0b928c4485182a91a12e4195a24441c5c9320c62246b9565f8154a305527c4c89715524459c59d535451350427ab89422c2354b795324a2ea28ce312d4f454c7184895617524438c9f1541fc1c64893e0a34b4bf2e5410b91c62ce5388393e12556c3fa861725f8f21560ee5389346c27c43949132518a1b0e48ce3143051ace8990613246cbf0e324c1dcbb041ace5588e8b90551434745ca7a264a7544d10a090e2dc2eaa09452362ce96a0e25a53ca295544cb8849d0712d44d61071a5e122524bf2260f25182ad4112e27d61494d909a94f2c255427658955142a485faa62aa664a341c2fc3c8d9192285250a9aa22c2ab94f12d5c43ca264bd2911d28e0a344c9e89ea92226648aa11313d52450d291922a8d71cc5d85c92e28244cd495126a352aa8a393b4f4b93125242e4a187d2044f4a49621926885c8b10e31725187193e2acd9155751812c25c40a1972c0afa31264a7a4a450d3511d27a32a4d4b95a42c2a190724a1a9284b88ad1626242e2569929eb0e2aa44c364a196958435c648ad16223a688a78e62d26aa7a28e554b8a4aba88e8b12ea324409891472e494a9215f24e53d3d24a44d511e521))
(br 108
(k 8 14 0x262a991b2b44486b8a1ace418988ee2622365448128a27e9484fc2dd674c4ab2fc28a1472ad6721c3c9290ab2c4246ba92928a50cbf1291472fc3b9468f8615411511511ae2fd5320415154d451cc15f50d452aa9093112d1a220c57cbf4a5130c8a4212628a9090216510a49481524504a99255bc4b49f862a425a42a6a4a8a49428690838aa6aaa520ad2fc2fcb112615290a368381c4ab0fe4d4a395648c59ca51622644990e1dc532061e4b88838fe23e41d7525a10e12d11c7726251d8711f12d49ca390605688e20c872aca312129655429653531055a62a3ace52443c8717545c3244185152152d0714b14b51d2527c4849189896752c4fd132865b8a38b70259162dc1c448885242439311271fc5195a0a32ce4196a13221cb111f11f59cab2fce3)
(k 9 19 0x9f8e2b889e8d7214528baa8a10a2955512944c891352264f86ba460baabec49232aaa1a4215559c9291f2864f459c9ead25d420e90a36a0827c1564494522c5ec44aea27a8d86ba469094158448418a90a3648c9fa920908f24282152122c5a93f13d5d53103545b4ad524388524794c44491348451448c989aa54829d210790e22249310218a354a94a4252a684b9122d6389752822a4b52c45a49114916b2c4899322262d231c55a7a1622ace30ad10727a214a28a1a4a2d48908944c2249950420c56896a82a4850c28aa1a9271865c3588335c48d490d728ec58538891ae1c641ace312a1a7a2d24d4a4861855912a39531450f2499430892a5072269084f48716228a41c3e93123e38c930a1a9635c2251f20e4084f4d71c65b8838a1a7a908514a992689a526086285b8d62fca189527a0e212aa4aa24a4155311491e44a42fca2ac227e46d411315d4a91610448c55048505f913215290c54c4a884f8409460a635d291e52d07915a0d64f8568a093e4a513056a624f4953041129e8a32461565ec918558e627c2b44a8a5224d708909f167514d72aaa48112458bf14620d3d50c4c45b9430ad10a4f8ab38c25c9893d15f45ca58a8a7e0972254304b91257d6714b585131671295ec1dce31262f65589f09f1564484aa9283a42648594529291aaa88991211e424414a495512aa649290bf156484b8a92d281aa56a923680e33243c899245515d429c4f93123e44c5f83549895315138c588f24a435435549192369461924a4bb4b4524388a4a9a4c41aa495491c62d629449a5212552479226a88494a717eba96a0811124842924492a2524c94e12a5689f0a490e4a4ab304d1)))))))
(br 106
(br 132
(k 9 17 0x2dca3a422a429c61a9228e81868a225249d92328654c950d152c0bb29cd128c2553f22e0f6514aa8408c51922e456a5a90a6203b8a7344a993f0d125490a6240d4f0870a70770ae29ca188728cd1052c9718a2962b650c971361dd5725a5188740c2ce51c8731c2e25654f2764449686b8e328626c9d94f222a3a4212135c8186b98e0a326c774bd25048cd74bc49490a8a4c420543053a8653c4fc5351738d3b1672961922dd430d152450caf92f48450c5b8ab14e19271a7e2ce8b8909ae9685c54314b146968ab88f4ec9193f40d1904397115228a53d59043952aa89e125324aa92d29a29a4ecb91dc2e420c1dc9729648c558909762e4a9524484618ab4fc13a418a51762a42045d91e25c324549568b8ab9470a3946718518e621c498c1176146538558bb146918aba8668851c5188e0c3156a3861aae2b8670969463b856cc321c6b8928a1aaa4ba0605316756ca192a04761c4389715623a8c9235644652f043b0e2ac4ba4263a3e14d2ec24c2ba7e2625b84b4bb0a347c6ba420a515a2dc5c52f4b48882b52d47c2aa9fa460b7246648d715aab98e0c714a27454cbb0a557c458830b752d2d45d13)
(br 136
(k 9 16 0x27a8e94e23c475693042848383c8a99826b84cd6715744c4f46baa664a5a2ea0a72d5492d24881e44b49d0a5a0e4892a10f0bb2c4464a7254558833045c8b54d44a41d4b50bb0a307544d2d2e41465c83c96a488af91325218c559828686490f083149175464b529c4b4274c92acb48538b531c56454c9fa262d48f94f2ec10e9f95307929221ab4a8e176c685dae20ab1d51d1691768798268805523d3d26241cd109d9a214ea78e320e0c93445ca7ab38af8989624f4c89235242c428d3127a9aa2a21e1626b8558464b135c9f92f08756c9b0b114729e4bcab38d030b10a72aa25c408af81b47f0a722c7551d5f0f620c4587508129c434ab35cb913d25409b2e447d3f1254b48106d254bb1071c66182acd731c43c1ec45820c7b28c5288f13610d1b4ab2e48e8a987714e23a51d3f2ec1e45298e68822d3d13d56cb082dd3d38c4f5491360ccaea5c8a553c1869f8a8a6612ea994b28e57c2ad7b29e8385d8b70aa898aa8c747c5451532430c4588d0a123c5c8b70b71ae4d84090d2ec1ec5590d0fa4749311d2541423484597226a3e88112a27a8e82854f564a719513d524b130521)
(br 140
(k 9 19 0x1950c74c52d08709328cb50551e4155515c4d10d25144484d46928a4c8a29212a445c204a71212dcb9098a5a1a21025396a45c8a9211861026384596e2a42045185496e5cafe0ee162408204a722e6089694922e3469d92323e68848d21081514a915943418621d0710724c3b88388722e4189695729e24c9793b59c53ca70c347c18316e9face5951366c57c41c6350c2c457cd114308720c4b55f1654cc50d3b204258539132dc59c898558aca269f93b13f47c935fc45c53c20c7723e24c24d1334447ca194f4844fc90952b89760ab4840775144f2a40c72ac4f4f44549088508b30425c459522e82744c4bb4b4a89211353045149e9212ac4843489ea8a5492a049aae4b455c9b2ed130a923e274ab84d9820ab45d450d145425d031031132865d88b4b4b10968b8aae8984da8653c5144a84d897484549c65b84eca590322a3b896a6a2a40ee2a91f11f4b445a422dca332458444c8389fa8647ca90f203ca7a1d444898952ba88f917206524b12d412a648588b71e45586484d962568850a31365a856410e4096a688c729c2045891215629c20cb51a22c44d93296808129c519a2264b5206a889e8988aba7e4cd691691672869ea8a0a60b752ce34ec4ed5109b14e226638588a72552d0c740c10e4f45495631c20ca194e8f9828e8a589da661692365d4305452a4968772a2a484e8a712e24c96a6a22e5248b05888a902348a48ee25e53c9190a1164991f0931432be459334ed2104992352c5c498a5e1822a53d08b126898548c1484c70909514cd0d03c9510c65886395230425cb50c10ad24c4cc811924d8a88792e50335c59c55c7195235c5bc5152d50c51454a3e14e57cad850ca729e14e3b83148b35d3b14526a0eea6a3e9085a8a916226a50ca892d27651a061461764382148f90e1ec21c7729cd10e345d0f)
(k 9 19 0x27a091524c71620b14c4898a3204495032a264828e8184f5035d4b91515244ec81962206508204b712614261843c8128c2e4ad1761c65243b8928ad40cc91492c479484324325134a44bc48d491692be17229d51064aa22e447ab61724d54f4f44ec4c8c928e524818c750c495290588b95442845c8f2908284b1242838ab92d44c146284589921929d8a397213a2be58975242a48588519924f489a5a989a20d74846b9494857b10648ca189b2262d48f89884d8a945c29c8b13d0815249684d8b722d21206069484a492a58823ea29524488f9222642a42c24c438d3d5a5212b209341c9e89893638c50c48cb126212a9e8991232ce50c4195253889524ab822c54a9220e50d3b1134b5290ab40c31c98a3e608588911174c42f6a49522068a89888b9629484d8bb1292dc558a491212a136a49626081e42ac9509b2c49ea92a882553d1152b44184ecb713d2aca19c622e4d8bd9511261061dd2d41c2c4569292be89a4264825a40cab11c41c530ab10724c830ee043a9648c299561dd1f08750c15a9695744c5241dd2d26c1dca183ba2610350c9b31c07188350c8740c498772260bb1dc544b547ca31430b64c44c49312d55c554988ee2625245248913212694a761592ced18b5a4610ea1a3e539a28e828e35ca7a625c8949420955d4a8889a52608554c71332dc1d42aca691f20ea38772e4314a90a9147294558b735c1ec5b8ab1268e883854a7e24c2e4792a225a8f9761721562a42acb951c6b8a69711ae988629512528e9829082d42ec489725185d8f2176475290c71722ed213450d))))
(br 100
(br 138
(br 129
(k 8 13 0x31c57c6313b2a61722eea2a861454bcc72fc18e978ee17e5f4a290621e2ce979172aec58a3828e4da866387714320d7f1470992bea1857c974ed5b03189717251945131262494ab13e339570ab15f0ab4ccc18c64b87726c2e45590617ea1a9e16208cabe51c632e41ec9d121041a2e0d69d88cabe5c8989432c49f0989212b49315113a4d81124f99a2424d89531c1065c97e6b845ca2a4a2aa9d94904baaaa7856d3b2ce2765ad2f059d3b25d4f4c428c4ec9750ce3)
(k 9 16 0x15a2ec898718c60c6235451311712764e8e31dc2fd1b0889312fd530b70e328c990838d718cab02c55b12920ca186b41c4cc9689993a2329194335c2ce8392f2867189394f2528993e09f4442762ac948aa16b624308812b427c4a8f2a489288d12a29e4f427c9495f52427c929b215318c771e415f18c948ab52450902cc825d3b13b13b2b44988527c558a109509f1e51161c2e257c255112924ec254a98812ac27c88871a765c8aa2fa15a9294906317212e9d95f27c4eca492a3caea90825a525531cc419570b7a6209693698a660ab4cd3d1066b8749350891422a64fa921029481b230c8112658a821531e52141c0b74847915605f2accd0814bc2aa54d312ae5249f0b74f4142a492a71a2e0919ae38d3d09b50c4784d84a5714bc9db0e7194313d2862867192e358558559ae136a18e323227a5091125406b57cad1412ac4a8a1167445070ab93a0772748c9314ec5084ea2213b60424ca12228d82e44f8e62dc3d8ab0b71564a8934b4cd0c389759c5084bae21712dc424971434a55717148c24d3544c08926c4b84089b2743b88489d23c6309694926c7b04e88d11e428910f61dc888952765d81fc0c64c4852224dace48cad9565f8568ab2229098e09b1ac4c88993e04a93a1fc9f09f214ad12613e5083b89313e0c64a43b93b2be5c94715f08f0ee5ca0e5184d89d09328cb10a1ace14318e3189326c298318be13326c7710607554c9484f98e8982543f89311eaf85b09d14641a0e5d893823ca31621225092141c11ea98988a1126a793612a2a627ca338cab07716724e518b10550594b92923193a0c64c90a0c62a64a4b894905c4634c4790ceb29362ac0ee518594851325c83b8992745885189d2ad2d04c47526c54cab1072c41d45589515f53d332461561dca30a3265112fcd1))
(br 142
(br 85
(k 8 18 0x6722e0fe112639671523447f1471ec8191f27ec58428ce18e4581b2818ce47c9188928e4197e23e29859d650c722431d0326c09b5248522255c9d84b8a62423992d0688a913ec190647c54c4289f28c1cc9341c2468d82bea2a9225a83842a7a2942948893b2542153148454c1b44b553116448950e648c55c9331c294418a94d424c1cc49b1626c41a2e6b850493ac22fe2dc8ba320830a321452ace1f42144892a8384aa7a0fa92819d671351822454722e4953109512d3444fd0347ce3)
(k 9 18 0x41c8fa2e0bf22c4da422322424d8a1a0e20e9f93e14a688ab8aba260fa2242a48341c22d1f04493e294d71a22ca344bf15c4fc25448c359521ec5713b29245c9708b30c50c6b96e24c18c9b46c11744cabace2ae8f859d17276928929575244ed43077262494494bf149136494a1a0e0d945c45d2d17e12655d5f03ea5a4ca26a985154908540c4a85692a26c7f15227c50cbb60c3448193228a2548915f31425c4982dcbf1ac2fc890ee1528386b93e9d822513113184838c545d610970f630c1acb109735c2fc9b16e8d8428a9119286a2842aca2322149f05ba2e2245184293e928d14a481011cb745c2dd3f0970d61365ba8628630c44cbb13641813e9684aaa2a193b12d3448b85da7e46d071030ad57c18c4d9290c195a4fa4208327d171172dcd71cc4b4a98499360524968c65d8b726c0c24d95aa18a181fd4326c950af95a15a25a4f8969868389f96e3583490714c14d1f09927626c5b8ee2120fe4d87b11215a1172be56a0627a2a49b1ac4583c92614122c54893294d712913e12e568b708b23e26c26c9308b4b5170a916e2b49944c1fc4c85d8c612d222319492061fc9b0ee4ec4b82591604fc852a42a503594448d65f98e06397e4d5a703396225c4c8529031325f85f98e13e4db0614b12e30e26450c4ca968389aa8e4f8818992fc052a5a22c3fb062924289708090ab290318cc72b44d4a31070ce24c15a4fa961dc6185690325c2da504ad31c1ecbf4ec4849f8a393f31cb70a313f31c5889f94a29625c4190f27c68a5204725c15aa985892e28e8788327c12a529671472c425d3b0ad27cc30ad10f1064f9360e616c9e89514125cb745ce3))
(br 132
(br 146
(k 7 12 0x14344c51d3d1712864ec5face8f92d15322c10255a8e3063b97103d88b5d462a762765489e9470e663838d3b1564fa420632761d4771562766388f8bf2e24ed470b8a8e54c3b95715c2ce8895720cd112d2621315c455a9e25e18d450638ea18c4fa862fe56cb3852cab8bf38d4f4ed03)
(br 162
(k 8 16 0x25d1327a2eaaf88091916525a16ea185497155cafa2607760c8994716e5f894a7a0a918e89a5e9f88f89e92f22623e2264c92e23e5f95f31c25a226afa7e2e29893b27c4ed5359c0bb4b4814b5570d24e8c50549369493144c55ca109726235cad9b22c2254685574f49d896a320ab55c55d7b47d1709fa3e2329192f17125e98a062a62b48f85291f2e44a4a101cd894b53d11a0b3942ca91f11ace82a64591f45c318ee2021845ed1f2a23158f050b2a0c657c8b91a0ee234b892a31e4c5533642a4628a116d2e25f4a095a2825c8a51568187187194159ca191f4ed21)
(k 9 17 0x4041415d4d92064452105054f484638a0a2e52c4fd4344c5c431c519175044fc9928622e948a0a768f8548585035c440c9511354c47cba91331c28c8f8bf2ea68889a2e12a28456a4298820d1f0ab4bc25d291750c74448fa4215615548454d5f18e3069f91b15f4bd112ae47c46c2fcc711f23671871aa69d92a0c492a8f98111f4ed1716912955c2b4444953024ec1b47704a8b94443baea28e63a420ee2dc254aa98e5953f056aaa18947c952ea30aab98145c2225d8889360b618e498a12acd11d40c35ed172a623e9098a9e84985c93e26c31c5c8819463a82dca11f44c41ac518bf584688898754449d0909262ae4847513e568569320990c722e48415f4848b504ad15311e558819463a89f5d4226c284c85d25e27459cbf0f26388fa06226226c287945c31c5f89b13e908949a252838c44c978c3a7a63898aa63326153f1d4b889f1a2b2828ca5b4e0ab48451ce322e4fcb3b0e2acaf98e9e84f5132be52c558e3286a98a991313b1dc9f1032a6918ad8aa93109f44d5313f5843448b9c612613e38d530ee6387184fa2613ea18e6226226aa871a861a28fa46b889e87307344c44d2309d27c55ce344448c8f955232ac8688e30d15843456707515628ea994315f4fc44ca19322ce9d98e15630503594950a50bf146818b8965254505173152d)))
(br 116
(k 8 15 0x8c89491f11323e669492620c14d51945c46d511195144fc4d51113f4a48c897929232a289491154c252a29355249285252513b334aaa2e4f847d450731512745585290a1e52515146417226d2526a15314a929352fc2751123222e2fcab33449447cab3050308188b12aaf87311e2be40c2828189fa225c97118c3f126be90318c57d95282206b891f0d711e2fd3b5142dca4a2e2a6112b88ba8c54ec2845b89b45d2509290318c2149f1252040c6a28aa10aba84294a254ab093981149214498a1a761568fa8a9488f82ac4983195a2e44d90a2a69284998a1723148d13b23e529169e82551112620e20c9f03bad28f8810ab0a3315034d521)
(br 128
(br 154
(k 8 14 0x22c5d49f9c631c22cab0c724c63a8a28a17e9495215a4f89f9451cc2fcab3044447908b226c08458559822528f88f93f51450c71a762fabaa421c6276908ab54412aba849cab11aa2855aa61165485144f8ab20c2b5491321562944caea10624245952719b21ae51c818819563442944c98e1762acd3889aa61562caa29c6156294c725441c718830470a31ac3b95a1c64ec5592a1826b93e9682552d2065148782ac40c471160fa6383992a9682544711f55cd91130ee0fe5f91f515a711f0ee22c25473206a885641dca5262a884a951664548a89033042a4a8b022e22ac4c9295154f0419511ec8f9412da1c647d5717523ecc9811271c64648f9135141464a8348ab2a4d95ec4b41e451906106a788888890608e879c60a938c7705690625aa5a2612a44cd727c9d)
(br 150
(k 9 18 0xa2857cc2a8a1575145291e8984787754c558568ab38c9482b84c4ad91f51c18cd72ac478718ee1164fc730b3aea2dc2ed3d2ac5188908938c35c8f0e6584950e31dc35c3b94ac485b8a54a4624ca8ab0aa32a2625592a4a42ea5b8d751423ca527d2104d96e2b6558ad1420b61ae559551d407e23c4d95a15326c4a96e09b1d4a109b1162664e83992a5588e0752845589915a0ab1f49505b8d62ed45174254b69490955c41563a949654aa860a8a4a4a0822cad1541743a84d96e2842a63487d2665590a448398558b22864f4a59470e610a94a420f24a94a0d6334898238e32140b65baaa15aa585698529419a2645b08e4a86b9564f8a394b226296938a1aae13225410ab895a15ac28c0856a8a369472629f80d2428318ea1864a95a264498608bb2841cca99562265b81e49529567594c705d8aa9622b45503d8aa428a38611291324294a688a987328a047146a385738c19c719561c62ac5f91f31c2745f8c735d03)
(k 9 16 0x66b0a1492ac568a55d4147294a11434ed211812d2b284ed213442d29d98113b2940d2b484794ab295217519a4c4528a395f6552118e1314fc66aca44431d571a24a85b9272524653f1ae292c28b713e13f20c3d8935ac05d35c42a9225c9b2a438c4fca99272a42fc8d1b41325c53f23e4ec7709f24e55c5b8bf06b95249cab854962a491f22c4cc978b2a7e2e21ed3123e4a8ac863d5f15f27eb89b22e231eaf99d12f2ad7d093abe2fa4bc9f956a482926b8b7285291851c65453b12947d2112912955c252669132aea984c8a50bf3044fc5a57116954c17eb8abe27a2a46d09e85fabe9fb324288c92ab28afa422521ae50c5fabe2caa58255655a425457cc115abea92232504b4a3e638a191f25e2ea9093140d45089a7e4c48f91b2521134fc8892927c13e9f92a30215252494ad226255c4bc8fa8229294a8a638ca8a0aa26885f8a2a3e8181d5750d911f1757111b4a41d42a48d8750bb1457111f2369490a1522fc8197557c2a4818a50a24a41b2548a557d6148555)))
(br 140
(br 150
(k 8 15 0x28c478d70b0a2e544b705db0e6383b9060c741cab0ac8ba65417446d951464a8b88c11712b2304948ba428b389493d1754512931440c8b99912127e27e8b9c61c645d71236182948ea44818eb893152c484c7262b893b2f2ad8bcaae2764a45c53f0e31712254b18555d6d14b09f88e22ac22ce48551113252a2813ab0a8a2e2ad94b4d5a704289915605cb324449890a304c728ab3831c344ab59c518b72541023649504093a639111829a828aaf8c72fc50d1f0c715f2ac9514681aca0fa2b44c816e9a89a972358a319a5149d04e87d4d45684ea8a0fa5888a1260d64e84e8fa2041c4a29621252e2ca85d2245509d1073642744194b2a2888398ee2b6878889821c62aca3063b2aa192a1c62b4558519122ca3449d031d65254bb2149f)
(k 9 19 0xba85058545c664c11a2524850c10afa7e29229eba9163048523e90868aa201a57d524ba9714842426089d4ec4889d99a242a886257555c8892a24218e18e9e84fd3d4857d13d23e27655d7d45c2facc93f151485030a7afa2fa584a09572ea8b8beab22647706085590a9e9511b215a3089096215aa095909da7a549291742a2818a58b3a76908a19675241ae9995b2768b8ad9312ce5844854122650d3f15b47d9551445c5489927a2424f549054a429f8a48548a093d48451a7632a6caea40cc50b084a8afa922a4ab98e15f5245d4a940d451a2b284cc31d57206489312c22628893b09f09f55c8b8aba06c0aea4e88b21e1264ec0ee4f8498ab31d8116e9f8b0a361571c61c6a593f226cd93d30465440c4f4950b093a2ea9eb024a48d99a548cab3213e2a42acad0ad1466048893a0a92743a8ad1dc2a4c508baea1cc6649d1752ac8d92a6c85b51f2765646089da962dea789f94f5852104ca762924989fa0647c6c83642046b2b42fcb7176131274a90d944c908ee09d2a4c503345f8c25848993a2c45d456a425c81b2988b0a4230458b2a55c95515350a914f40c44d1719a19aab8a589a88893a6683e935047a7663866a062968b98246d75027541102c28a0952524654c151450c99aa22066886c8448a192f214818a95d45853b14909f56cb087530414f40c9daeaac89d94322e4586c9030ea5c55148525))
(k 9 17 0x5945889d1554c4a8a2625a4cd0713153c44c2dc518a1156428588975d42e5551ae9e91f1d40ee8f89b29427a399234b41552e4851361724685594a285250af875156838ca820ada1c627e5599a27eb085596d5d41fc3c94a5553d14b1565551f25444c2ac898b71ae9687729e38c2ac6c9514949f4840b94f4852ca09f4855500d246d950f29ea423044e92aa48558214a110722639839a4a14a2852313e908910bf27415629491a7ac084c49089d4956913f13d0daba8a089fa42c28a592325412a6053d594cd15315706b2e25553f44c26c3589335c2a69e95538c5c45fd5f4c448455d7149455c5554b2be8384cc838e60e67189f13a27a20ea58ab2622e2254bf1714956504f9720d65ba26b3a5a6388d855a4a08f2942acb90ee9e89eada0bf1072749508397e4289889538c1625fa7a0a11543593144c4c45ca4a10a17e23c9d22652a5a6885f859d2f0b9156a78c7068956ab85f9ae928bb93114738c51d5b1ae96a0608b0831b5211031dc4e85f98e34423e4c56f1ae41c2ad5311f16e2ace30cd31c951670d640c554b39c60d68385195147c40cd707b09d22c2ec7744c1b0bf2ae4f45d94a4c44c4a31312dc9525225a264528972e420e4c4952ac65cada060fa68aca172242334ba841d4b2ac9892a1725d46689d1b41764e8ee34435c4949d1c681a9e226106838d71571ae41c97083906558ab8d727654d0f1cc2429d8668e353c19a71a620bb5c44192944c226948e30d74ec59c38c7d1ae55841aaa12d2e45d8ee1ad0727d35)))))))
(br 97
(br 113
(k 9 17 0x8e9828c88f91926416e6092d16a808ad9552861568c9b22324042624188caae14a8792f36451cb927c46427cd91728a88c84651d05aa3241841a122125588ca464fa7e23ea39272ac5c88d22220e498a112e16e2b420e469724d42b51d2224f8508ee11d2ac5b90f13e14151c8a97228e5089a9152b48103a94210f22c808972c44f85088f2ac569152552114909f4b49d84c49f4fc62d4504b9292c44c42c54723e6c89f9492c259d1947426a9f88d92727e8e8aaa52a085c88e9829288e82551d11e2b4b113e2e450a422b63644f5572762444c8949428a85656704aa769e85caaa51c4f557121252ad89ea922fe2b25353b15955c62d4747c98a128b85685691d4ec93901087316a382951d20222e4748a9312b4102b896723a2385085088e9088ba8e11624d3f61c27c4b5112421324451d05aa922b44d4a524280a9625228eb3884a3a5c426535135404405492424b85c5492422324449f1092b45ac939434745248492151d2331c304252444a1057264284b70b71dc9084c8a127c6b0a123a5584c89aa8e2448e8489820c12352112d4442aca5893a8a46c90893a5a50d012545282ac2ac4c93e6c8c1202097264a11350ab51ca0a221274044c929294cd09d09d444554365472641dcb70992942dc25c45a8e245012fd0d)
(br 131
(k 9 16 0x419151430873a4588c1474585472aa1822d424c9d156808488990472b421c668499d2418b90771272324195f0834a42b2334888a29d241a3a9f8ad8a49111424188f2ac46493860a3a2c25443a50113a44455a6a4a93e22246480949080855a22cc88ea929e83ca6a0914748a8a113b1325a48aa220b66092a09514a8099a638408589b2099254588969450b6a7e4ed1d2044742768ea8a9aa320d6132474830ad56d49047d1d3045c92d11d36494a8211b475250409628a820d1d13527a4a51523274a2e1561029687918228c2acb166cbb083222528a692d1d411aa38a50834449f0e922a2949a95a2b228a948a509f51c156a3a22c684a4a514214a31d1115a2c55506087511f2952928e2523a46c8528f22b54d14d23422c4996225a9aa0213f0419b22fd431d25289515a2ac2b4c10890813054909317e364b10ab4451d4842ce9984a85a8d69f94112d57c22c444830be90674921083534518908e912d444339560a3504a185325c56496855a825f84854157d4708d0e9222528948ea28a3645f85f84192a88932aa823852850947484830952ac156408a1121294e91465d8a386ca3617e27c2fca50bf2ac6ca7e0a33655f0a514647d434750d)
(k 9 16 0x13e0ad2928082950159c1a450ae26390f08c858a42b89554fc18c43c9696727c4b48b05ca326c8a392d0b95244a4a10a525d2109088126a4384f8ae9f90608c88cace23c9725aaf88c98e2dc59d474342ec27e849450a52229086ca1aaa841a0218e14aa2a3a052a128b886848a2e21a4189722c435031090d6638529011323b886852a120c740487a5228a524a3a4acb88b85288ba1a3b8438974a4558c74748921e5552128215681828495444554a388497663846c954d418e84a522c422ce90e90d631c41a3a9e829431c52a82808504e948451422c3b822ea0a4240d4d1552466391a10312f31d4d26426450483295090265454045c91718e9a8438848ee10e4f4808b11823a54509520c55a3a5681dd450c5aae56c5ca0611e1023b8974848682058b12211e15656ab628a8ea2e2ea474b88b515608f2d50109513a2acbb31c18e8087505c90231cad09509326a5684396228d1d0b1252878d60b291d204514991594a51712122c45c9508d8ee23643856a4214560d174d425c8ea1a41a328f8558b111f36436447c9d1568094322a10f1568da321622ac3645892911e15a1d4b906950c8b14a15a15abd8bda1e15a294949112e2c883a5914748114748c20420455a3a1025c4aa91d50422c8fa5244a4206c8ce44427ebb8bdabe51d275fc28e3f96e25c4b45b8554b750c65d4722c3642aca38a519c0c620d472864b91107f1165b8338ab28e9f8594ac95f23c55a4eb384192711e28e5dc4c91625d1f13f06b106b391f15524447475167404b88ee868294474771722b235833ac24345589792eb388716128aad84c83ba8a3164b84391e2024e84ba1a2ad1f40cbf)))
(br 88
(br 136
(k 9 15 0x5d8b71332fc2ed1304c9821566c9c609744c53883829d354a42266b9723586095b1aea988994f20e4785595323a5549b0879552e4e327c17e2961c6878bf156609154d5490254c10bf3645b8b94d44d43599a4584985d85faaa13e254d723a8984d4aaa3e7194904b9721b226a6693ea58b92be19a55a8e13e4d4c112a474aa8559762265fa0e0c122aa482fc8eaf2524528f24a53d48421c2ac23d4f29c15623cc113e7182623692115b4d4a733456c4f43193111e4b4b90adaa64f896a3221e4d9ae13522a4749714e0c66b88713f20253cab2fd030d91330ab4b45face1c63c8b39132d41cc719132461c66692d09493644c3596a1c64641ad1327c8709f14d09f136aa9354c44d44c88d8f2808438ab38ca48518439c68fa4e1492d42525aa7a0d60b54f53125a0d69a91f3342d42b6968f2aa84d4cd5a41e44f496a1e4744fa42538b385c8baa924a4a710314e3381d55314e4ccbf15521e4783385c8f29ea2a0a9a968e8508ea23c1e42acb5404aa85588f57c06b38c47a964a423cab27c2d49a84fa2a4742d55529c5548091d2265f8999131332fcbb41cd1)
(br 128
(k 8 16 0x13b232a291f1222d44652d12d23e1b4a48690c105d0933043a95526a538a50a31266287197e18a5b9169081742a6908b728e96839aae28a9d8899534d414e2d89d12123c933042842764b5454845546d03caaa51444ae21162962ad3f25aa999a4f89f8e30c50bf28a3496b26a24cba8d251c9e94d23a608b55244cc7194716928aa4850cc117e9a8a28e327a47451465069254628a18e34d521129035a7ea289fa364d429d2124d3b13f17614c559431468f95213b3342549326a2aa23e4a8a511d4ec47d354844d49d1490a49c64a53506524c1c69aa8e25452a5a11b23eba8499492529696a6888c84b855d1d29c4846291ea984797e0a71cc4588c91f2746285f91ea284b848496b165389b28e55890811c9f21c4d4968608a497f286a3a3a5385388f34414e6093528a3384789790e5f89738d03)
(br 116
(k 7 10 0x10313f5142ec6ba6a04aa8a9a8d94744fc4fd1f11b0bb514d914540c2fcc551427c6515646d1d2a41568e88e91b35d170ab2ac5ca0646c40d530bf12a368564bf1034d4630d745c35c9f45448c455170d922e3188b8da28a5548b0d94d529)
(br 140
(k 9 16 0x15929a28a2866c8a28a2ad24f4a92ec29c5d8c55c427c910d92b54320e44c2d4a911638c1b25a9022fc628954745d425287a8a2eaa691d09114d2ed3f08e89325a608b91c635c9f0488a1a1e27ca925a45a9213a1ae1944ead24742ac9117623e55c286b4a1e475451b212d50c2382e4d71ac21ea193315648ca72260fa7181acd73649f1022dcaba3a2442865fa1e1825389f0bf2ec56d1b11d1765592a9a8a08a0a8a2548a8a684a93e3148aafe1162044f8b718ab891f0bf0e613e7187194e14e38c930c528d0f056a8a15f29aa28ab41c5b97614d0974d4a29b247c4cd3b1354b44d46d060a8a549ae90835857cd73165fc5ac479ae2754b17257c55ace998514a5a5a55c4b53d09f2e513047a5a11e26c9356c8f85590f28a13e8e88e96e71a2e10f2d4a68bb23a2b414e21d3b12d25414e96a2a2d88e8ad1760ad22ca32468f8b8821d6b5345051526a0872d42ad351368e81ac9a93327c4789b17613323c8f956338aba460e32ad173644c438d1d0ad4d418d1509b14e0ce41c919c64f8a791f24624689976499a213535c23ab395714e47cab05c8b5a6a6b8a313612e5585c94e3157d0a715a43c29cc512d13565c4e951141286b588f29a6ba8a11d14521d4b14b0bf21d0f14556c9d88ea7e0ab1229f94e19a4f85c4ada7e8b95738d03)
(k 9 15 0x9915a689594b4504d905c9a213345c27d534a42ed590694d5070d902fd4136575276909030448d1079525710b906895a244a3a06a083492a5653d0aca42090aea4f9b2284968a983ca42a48939710ab2fa338a994e2ea9a8c4a526884f8b894e35c4b8a997e14e54c2e4d74ec4bcab40c27a172569ae3448184faa623d174c4117524d7081931132538d950c25a6b8d944c4850704717e22e4ed3114e17e4b49da862626b89093b41c41c41cbf10750d4920441c20e409430e66c82825a4a8ace60a262a644caa9490839b25254348415aa4a7aa2819a838c14849888f94ea9a0ece93f29a23e4c9a21ae09727d1323e8b8484c50c529c47cd11212fc315450d12948b03298a2d45288b1825488f91727e096a428395723e29a68a860b541c26cc1524455312052906c86c97e988524bf12e83835d3128611629d074ec14e988af88750c5fa5a1a241c9346c3046b8a90a71a29888193b25a524bf053b1668c40cbf47c3446b8819312fc9b12d12635c8fa0e55821c5f91617ea18cd29c28cb74b4a493b0a0a3e23e988524a74fc112908989023154740c2fc43843a4231822c8197e264a48c11b40ce3e88916e16e4da2e04d9b2a183ca624a44a48927c2dc224c52542949a93f4b50f296296989b21b29193b2922549f0a593e4989890706747c4f9561031e4524891435649489929cd138d1d)))))
(br 85
(br 113
(k 9 16 0x12e10222c4fd4127ea3886a024e84049d2545c8869032945045292926a49c21d012a4bf08d27c4043651d0bf424ad0908a927e5f9172dc106244812021020835d53f47449c2154722c4651725e102464870810364852051d12511d10e4291613d474928ea08d22c22d2926a8088e95a9083a93511f2fc26a3389a89a91a9ea7e28e45d210a3a229785f91e11123c8740c17e40443a8e10e94952608474c12d44043a8235014d492888a422441f44d51f2428e89396a2022845a8910b547452a7a0d94745a9092b407f445212e416aa390123a49c438204b92b4a3081254d110d08b484319061068185c8593444848884289115260a1a10309d34486a223aa8e4548c844443453a5a2229088692d49443a8ebf8434d90a72642fc40c831324a44a44594e6085a919132688954742524848b04398224450a063445484691d5144a89696a0d22a4968d914252a0227e1b2969511721a23e8a98b94c44750114225a8893e11f3640ea8ea62404908992b4cd)
(br 77
(k 9 17 0x13e608c71494844c8d10e92943044cc9f12a4844c4c7131106688434c118e3449344417453aa649c3a5332221a29798225424a54d47484484749330d9434484d12e45b83649f93e2622846c893344548998998b740449c2953351cc1a1a66a9e2a626218d4712113131d3324e1654c48c94911d4cc54c96a7a9f8594a4a02282a381b24a8a9a8e868a39a288a9e2b221a8881651a29894f4447483a46ca628a8b8a4a99a8e27e0ea1fc8aa225244cc830894b4344318a93651d59cbf13f086833a7e8e825a418674444c460860a8e21a4ca3a26213f4c51124a4894e23a4c4ad59c0ba3395717e10113f27ca3a224845294e25d4f40c4c44fc989292222a610692afe4f8930495535044548d14a568548c71a21d24344453124c4f88351c19c11e688a954c12154c9892f24cc70e620c20c9f4055b11d10109f15124a86a3a292404a9304204ad16a15a5c82849f1521429091113f434cd0a49331263e90d222091404498cd284c70e910d444434bf1331332fd2115322e27c45c4cc890e924c6313325a9f982a3a0e1211211b2668632044a8b50950c61b2274812fc4849f292099863364bf126424a90cd25a5251711d1262844088e9321524244b4a989318d4112d14746c84a22126126a98a9a22948508809322a4a531cd7)
(br 65
(k 9 19 0x5d0bb25406d4853f05aa7e294284cd16714a28521344444688a112117f2ae2e866866ace889824f94e2221b44085715f0d129d4f09f88551c9a881364868a50d128e26a6ca2212a3483f0d92156719c2c24355f49cbf017417567484c112a102748968428a3a222849f33459c5bca3b1e5f8242b3a8e63c2fd7f2ae9fa0e1824f474a2e2422ce51d0d09090d59cab89e1268b82fc4f2a44d45c92127cd708099a26a6085d8668bb4fc9511d26aa48254d709f4fc63060a6a444508da1ae20e4f84a8bf5244fd1f2041829a8bf22c2846c883a361168f84594a42429441c811b220e9aa7e548a4a3a53c49450a0e4d44051f3045291117f2e46c8409760812e46691f0b94d42825ca226ba4209f2e42fc2fd11204508b50e922209d204bf3041114fc969025d86b89f3343348f8a4a0e2be41c2b97e35d1b059d5f2fc5dd1f13e15cab85d88f2524cc49c6313e6b9b28688a821c81142294ad8408a52fd2d159142a488382a89a2041f8a144408f19c19d0d2fc439b268b0612753c15c43a3e2968394728c47cd1846435d2904f4d40c11768689e35c90a22a78a5a3ec784a4a488b26a8f8d1242bd843454866a9e6b8888368a935cbf06ba9e33819ac7a9e938c60b529c5c886886972524909ae28e6893e0bf14b0a92fd4713521cb8a3e9fa46051d3d14f49451d1d26a608608d1159292888e92d419a2b54f11151cb929c27a282908ab90e4d4c10c58ad21c474470fe15a5399a8f82824444c50114a33822a888ce8eace15c4d48891d05711609e409314fca72fd03)
(br 173
(k 7 15 0x11e2fc4449a9270bf23c2224d48741c4ba0208b2fd470bf15351c23d0105fa022b50708f27ca314729c6b821c244608889a22b49494ea98d7097a526b98e0ae5b8b518234425233415cb735c3f85e13c28e484c709111a688ad0c735ca764c8f845d531ae479261ae13f27c838ad05bb024d44251735c35d010a714d5314647c73)
(br 41
(k 8 15 0x47424c525534844d4a93045c89997604f0c118d3311606094e86829d0115a90aa612e54866a46a780a93a4888a992322286982a791e296202a98ac92d296a393f121296999a214b2fea998e13351c266a4a0e2fe9f828c7d4d42c2524a895924e57ca5afe86847899b4622d4f081090a9e28ec58a79768884450116e62d2926a2ca4fcafa3a18b51c80880a765250754c2b4435472229197e0888ea5c80ea94942244c70c74d453c7486d15312e6688916a1d24e89343448c4a4bf434434cd0a7a367489d212a9825d210973345a8c626654d351271290d92fc5b8cd0b92852126a4584851131c8109d0949161029091d11d11e4d494a3629284aa618e49849a66549ae0a7086a3a2a4a39822b40a951d3f2fc27e538ad2de55ca391635c4a428e9f94b444b7821cc11573445496f474c748d1f)
(k 9 21 0x4f8ad53c8e84554f4eca711e45d0313f2061164fca716e5f89a8850e911b4053b09f445070c727e07b0ad22c4349f29d4f48c26218d4f13e4bca5831852a2e10a838b7123444a7aa620e2a691a6a6b80da1d44f18e1824582787e2b4a705716e6b87f0911ae2ec5f24c34452cbf09f23c9791f28c47c15a2ec8f10e21840d1f24c344639231cc25c6308112914a4788e05f54c17c1ccbb04a8be80a6628e518398a30c6142a988e838138632944716e0dc1f8c709e15c18c5f27e19c28c8f10123a0fe218d925a998a3a460c608663a0621cbf05490e27c1751a5491234b42e4448bf3643651118c48ca988f90218eab863b1e1025b855d334447311705496e31d530c74bc53d2307496e0952dd1718e9984a8c73349335c1022546884498e21c2f9263061022545dcc79a227e63a662022ce9fa0611d40d1f0949ae15a8fa463994e10149c1cc12d40c9091f25239a7e51c13ea794748c28e688c724ca70c711151c28c81a3e2ec5f0404c7246318bb12228c28e688a911d48c28a49d5331c7f0c740c4797e10d28c28ca39a22a4638888c60c151c930c11268b8445534fd0708d8b))))))
(br 134
(k 9 18 0x52c8898211a508a51012a423a6096a172628468e30a5936a19b212324c204469b22942d51135c28c16a204429b219a364909d22a24d4c14444484e91a50424c468469b22428888984f87724e55cd748c35c38d4709f55d4b534444a51444749394326626653c9f8a725a38c20419cd726c38c6ba8e25a51847467096a264f89393335c718d6a584446ca6644c10c3b8889c6358969160ee404969465f8718bf25c07753cd71c61ae282a792651c5186b8e314e4f88e87722d23264284a686684b4991c62d86ba4625c2141ac44c8b264a38950f217151c812fc4b4a144428e968a14c41325a8cd0b52fc4b45f9128089684c91d12eab8474991ae2ec264bf445190c51721722464589a92d26511081132ac813cab9328e84b94b14b35c71a9a03c9362d92312311c358e327c2964e845a6a2224f88d0a34744449b14213f2fc28d2326438c51a9a3b9b23a82e24d93e4fc296a184fd3f2aa6ca86286a593628d8708b44c26c9708e98e364609c635c5c427cd72aa14ebb9131c69184998712e22c52d3f246b7844d711135542c289a3a25c538e32a222c9f85d91d0bb23a63854c9b1c64f88b0e32fe4753f61c13e969870b0a96a988b35c2ec17d1313e2a66b8e348d570a91161b29f90125a5f85f82988097e1166b8b494b2aa4da9e06b1364f9531162a2554bf09f53caba262aa404e306ba96ada4e9486c86b074a264d84b4609262ce584ad9b26b8ad8305291d2365131132ce9988e0e61264d95316c3a48c8d925c504a38c138d17)
(br 99
(k 8 15 0x4044fd295d4b3a3a5052d11551c2528c91512949411d1d55c4b94b50c4853311924c8880d6888535fcaa835835aae26421ca9054a7e29a3a0bb1214044fc4a4c1474a59362ae4f88e2ce4448b88895523a4055725c1762f84748d1308e85d952284246aaa120754fd210a11328888ea02898ee09b13f11cc1222264126a591d2124449f14b2b42145094b15226488aaa12d4449093151c26c949574044c4948aa94748451d110a966c8c8264c115a8e8cd8a9132808305470a09828ea962d8848ab921222aa8b391151c4451d11b2428092e1712223a83993e1828e94748ce3)
(k 9 16 0x5c88e84289326cc10ee2d88e95244c25a4f91d0898b510c9b14e24ca9a961827183b93b10e5f80a65f86ca26548731264588885491d44c5f8e348c38c4093122a22638c4ea2213222638d1108e9c623a898d7202499820c1204204d73a448cad83b8c1172898182999671acad91335c4b41cca750c7193e1721cc9989314348c48ce33641ac13a55c8d8e34644c4c124c182ab9d225280853c51887a8656d190d71452fce91c618280a7625255c2025f89f1261dd3f1c62324e843d1946cd92a53508a92618a23a13ea598225c52ca91722841824f91d3a42ed0914b176296569b28984989788e8e954d0f2960a09974654b17f4c533109049a32232504d91614a4608a11194b41ad090771092047b52d1335c46442411cd911d3044751961c4b9c68b88d8c5062a7a30e53d351874744d56729614314c59cad94f24c52cb3a666b8878c087935c7711d0ee0a62528091d54c146a99472cea19332fc14e608a115a474629c629e28c9987308129ca54ec31440843c4f9020e627c8509f24c2244748126a5383a8429024f495304424ad094a02528408a52e4204a14b408d4d42390f12ea184ba2648ca522c2e426ca511a4f81cd4513146d1d08b2269482349f38c35c898e314a4a4a909b09b49413e1d245a866b84d4d746451ce30d744c4fc44d671c68e9026c889844cd92525284f88988b1d429cd72e427c8989289f26cc1035a6638c409421ae24660a7a1023a49544521)))))))))
(br 123
(br 132
(br 106
(k 9 17 0xa695217e9185fa2ea48aa87b0a79532868a92924c24d4d34414e23d1528645c9094d4ec14e0a92ec2a4ad50c5f8d7484484c91471922ce40971344a2a5a0fa0fa818819614745b440d5733a14ac8a8a17a344a2aca145242538b0a3a9d8688c117a314484558bb35d49165146988a297528c514bf14534c5da76206908baa624a4b285c5751592fc544a3ad655d491672a655cb75541564c4690a340c18b2047317e14eb197a1566ba461762fc55855d552041755553b155514a485397110e4ed430553142cea295735d610a31652e454a6213b584aa84095713b28d650834c42f54913b564d11612d632aaa9890a95642a5714852d4ac286348488c51dc246488970772a42b48112d28c2a4a72f41a5310bd2b2204c10ab176246518a292322c5249194727650ca913b152aa82f45191214654a5a958286c69763141023b9722562e4564c514a0a525654a862b52d0b91025e82f4d328660a420a308b1434acbd29c22cbf05f9463b8a7853a861225f843a565d89695712b28c8309594d05b50d2d26cd114b29e08f53c23d5b4ec52c8325e25e4d8d70d714620c4d89d97e2ad2b0811592fc57c5f8c52954340d25055c4955f28c454a294d2eca5898aaa15a5ba7609fa626889da424988b8a595b2621675acb7a56256a9a8a4fc274d115204191624cb755c59c16eb3953344a694615204d22c4a85691e5d85d8ab952498408ad16e2e49b14d2a60ca554b8a861923155728d214b42464fd4d2765b4b292b1430b7535250ad093176b092b12135d2d0bb1262dd452f513)
(br 100
(br 137
(k 8 13 0xe6262484a554c2945d97214a4e84e88f2541d52917531449c49d171412764f4aba562ae45c5689593e94829439ac22b42b42858154c2b4b91610552b49e8a54a5215542a4b0aae2b49d1761a2518ac96148424c22c731760d11cc5689d28d5304fa423442b4a54a43642ea39866aca3a83a92b554254ba8aa4083a8c509f2945d9729689f95312913d0a11dd532f41469593f2542525689113a12220cb93451516104faae585232622dc8b1762be5c54312953c5853b1614fc15a45971196aba4225a08d24c27c5b916908b0976b38498bf0e62c250c27d5720c24c4e9962869885688b1962fd291432ed1709711613a1dc9f176a982fa5ac9717615c25cb717e458458a11b2418cb4ad45)
(k 9 18 0x9197128a50417eaaa2e14145d2913b0cb206b395b13b5d4a78d728abe854d4512322e8188b996b689f89fa4eb28818514bf2a68b8c4a4214e14e3a95a242242b8a862ca68a5a1171532868195a11750cbf0bfafaa785c81fc732b454c913451509f86ba3a4a44a5432f44a44c49694a2545f51534428c12635c8f54c4fca98e62a65c857c47aa64a44b5451615544a5410a52825ca8614629ea9956908658ab8cb129554a5a862aca9a2e9e83e8c516305128c285594545d458c5094a2ea51868a2a13a62a7a0a117a54c419560e665a8a1224746842f4c2aa25c5451454c4b0a0614e4a450cbf10325c4ed530a18a74a454cb08aba529d89d1032fc2745d53b5c4a3081117514949960772846597628e2525c4a309f58c8b8c29432ea5155317140c8355458c39ac25192917251427cbb1162c209d2fc5ea8a818818d72ac2a42e45595540c831632c2a18254bd0ee28a41aa6a084a8b9051972c396f0b92fc17e5193a17229c5b89f0e62ed450b28e628ca28c5a064181cd7f05289928c0954eca31ae39b0ea98ab818cd754c419032ad2d06785f9162dc538be07755c9f8ad9065bc7317627e28c28cbb58c14e4c429c9f942398bf2ac6ba469585c828d035944853d14b0a31cc9e92a172274c50b092a8e83445f49892d40c20d411765c84fade17a316819568a817aa18cb4ac9693112b17624d23123093254409434841160e69f89d2b4204bf04c8c627e18c8b2e42f4a713f2ad0351519))
(br 103
(k 8 15 0x730949a225a8b89fa42418a79461652e4811061065c9a6172458b705c88134c21c50a465d83149d0d94a4a316324e5582ec94906264548ad0812dc5f282244bd1424b4558559061a62ad030d322c4a4a31ac2ae2844b8a09563656326d2b0528d11292f48189d94b49490881a32a792323c2f45c85e8872b40d66981acbd2b4b711e13648852c9b14511e5e93e14a4b4628ad0d13648309d1062445689f0bd54c6294628a28a504484485452952d0398ee0572048f2f427c34caf8ee29447a765da260ad1322845da8a1529485082948192ea28959465e85d88323c1b44941f4a52a48b95609b2ec2eca31322742425d92529425ca9048a0655825cbd28a2ac96a5614a2f4a28929454a4ad204cb)
(br 94
(br 137
(k 8 16 0x90843a5a4541764549e8ee1766b8e625622a22aa09212040a11ccad0a32ec6ba5a1ae9e89d94d49561050a5a494534b0892afa2952112d54c4fc5d89f48c8f0309711763988717e23cad06b2dc2e256902908909ae08b2b4224bb4b4488a98a695a2c25d88b1535c42b45da7e9185089193e1a65b8a517e24a584bb05290e65a56a28a08a0a5625c6b83197e0ee2b4a513e1a628d2305314627c34c6b2dcb902254527c11624d5335c5289e814c2ecd754c4085b8d7176308b908b4f5452b42a6a1a2a0cb12e2fc5da8a5052b16714506d53d2b49529)
(k 9 16 0x14d16148423a4a84a9960d748c6596523aa2848d1d2fc51cc552450d5b11d242a78558515292421d259d1d29c2b49114f51c2e42e5412522863489495a244bf07315f12924247a9e2bea197612758c2252918b25212258d452b45142ac9314a3a462a3a658a59270a3972818a397d4845354314945497890a5a0b5aa6a2a526ba7a28a1a6a68584d7146be813e5cace146b887334423d630afa42a1847a462760adae29d8d75f451440a5e50c58c8e94a28a91a0614717d204a328a58c242be9a664451d2d2960bb35c56d4528691a922e294a4a2ca25a8e853a2a35c4bd250810c548429aa1a462de9291e11e4957d0c11432241cca1a7a1262ec5693d23c484770b75044949192215a40a8a13d4fc242a791e1f4242a797e27a5389194535cab0538ab16ea78b291d2fc25c244ab2061cc52c8b35c0ea1464f8a71aeb294508f535432e5190d313e29c25ccb0d330413e6097614a27ca1853aa64bc911dc9f05d1ac529a61631163596e0ee13e9189094e5d812c970a092e528a732c7308b17612e2fa5084b94a2dc7315c32c9684b9035f429d2307f10e25cd30a712d2fc919161ae29d530bf1762dd412042fca793d17624645852a822fa65a522fa4b4918968455231234742aea1a5ab08b0a820928fab0afa408ab9234a4a30d70a2a824b425d7d40c25ca704b2fc5b86baa60a092e5b88108112e3b8c592925a5f85257d25a5394614928c5f855c8b29d2309494125c28e4b85705712e5f8518972dd8b0b72840961dc973141325045148125cd734cb90318a2996be9290b1a524fd8b13f1571469484388132ca1246153284918292be9231cc318fa5384897e0c623a9f83f99628c514bf2a648ce906314f2a61a654c815f44bd230bb0c610e9185d89710e604d351c48c5849195328240a526b8508659d229ca52ad2b))
(k 9 14 0x29493ac64ec364509031264d8bb56c4889b13e2b46985f9722ec8f10329c2fca0a6214a9289da3a818bb05fa064a85291d2525052108f54c23a819214fd4f12527e14a27a8ea062542b5210ad1574751732c27a8e8a92526b8549230d91d41b2419022324a462d2d12a4c8102509252469491a13117254d4514535c4a840a5a1d54114932d7d0a74ec5f53f2823169685488a840a8a608ac99a2523a4cb0e92ec5d05d94654c81a8e17e1b274a461b228e968cb35d1d05089e9d22a4cb1722ec1f48197e2fa4b41062b975505312952b04986b11320c4a49b14329c9f0ab254106204234364a52e5431530a529a408a0972898365550832952912929c4a4bf0bf4752104092602f9064988b50c284b28bf25a4d8594a11452964852d09325aab8358bf4ec6ca268b84d8538bf14d20c2055929414224d5525a09f44d1506d26c62ca517e14a55c4c4d925a4186c8b3a7692a52688be85f85b146a08698732aa8e88e84ea8a262528448b9152908528ab1025183686984a8c528c5b2652d16112559ca19554a416c314528b29a218a8ea5a4a55714322a5141a620529040a2a4f4d118abe8948518d318a25565276aa855a5a25a4c94217226c14559c7316c9b2461463593e45c474ac84c9610835154115512e9495311348c8b0929d228420c8b2ac2525181cc40aaa4b49b344d94acb7)))))
(br 134
(br 100
(br 107
(k 8 16 0x1772be1724b89f15f13e5484c94e1221fc4b84a8d52a4254549821212a4a52a45e87912253c3a86091213552ca2a324bca70a50a5264bf24c13e4989d1723984985397a2945f8f61324a45e8d90d50973144a95212e4e8930c50a62744984e9725f8418972942f4968a793540c27d2b12653916030a42454254d925c4544c4d91195243648ca8a0e6a09224b43644a82993e4e8968d91262624a8a528214a908a49aa548a48a08bd1222ce6c94511b53c14d5754c14ea99261069382248356c9591655857ca909917a4b84b5352825588a94e121504a504a9522955508d514cb)
(br 102
(k 8 14 0x27c106548548b714c2f85b9122a6a7a261dc102b292d0812743b97e12930498894a5a5385497e4b49890656ca784f9714ac4accf09306b2642ee4195918c9894e1ed0309f0a716e498e602396e898a504c9b22a4831721dc40c4c561122538a793111324c2652d0a9364bf0a72848b18b09314c4c52b045a569684fc7314b04f8e695ace2569384992b23250414e98a063654f20c2824b52b10310358c26a8192d29d191ac29ea98a79064ac464d956c20c58c6b13315f4c48c9410d6498ac84ca6a12aa79b214a4552914f4ac9686ca4e5f89a92d41cab)
(k 9 18 0x2c294959394185453024c44f89484597a2344489548417e4996e29230490952182264d9099ac20952f43aa422422ca6c8e54a49a84f8b724224c28a909762652d14526a4b53104844842f4b711c2dcd928c45b0e1764f8584bb2742c24e8284a31325b89f1b24186598217a0ee24c65a422746c8c125c03b9424b97a22c22c9f57c7344c3042b24ad45282b38a09593945148b29226a4ac609b2296b28d90d952c3649526628d7530222e2a65595f0eea28585453142fc458771d46a829c7508c9465589f30e0cb2ac8189f5f424c55abe15650a2a9882fa65a6256452c41c2ac8b20c5d9331965f4aaa9211e20c4f9b22c24c4a349c454ac85d8bf514305310a936513244067ace22caba820912756109d2069888189228490a8a0aa1434841dc712f228545062a4227561252308aa9292b23c850498b1a548548b0913484ac9290d509d1611e4a30a9484a2a6249d2d05d8e91415854524e28a5852112d4a44a513394a505f957504504a48d50d512b5650328a14627c4b8ab2921465eaea908a29421310ab57caa942524132518792f412b284a320c19e988ab25e242146989452aa95a0609094116c41aae2aca49768a8988e92825d44c8d5244206a09493022842ad21252728688959450e6a083557548450c2757512b156388369aa98898a4e09950428d3109f485134b4b9)))
(br 106
(k 8 15 0x14b3041022be20428d2d59445852896902244772e44982acc10c12441025ca2a10296a924a53108aa62304969422564a4594c12a425640812b2a5594b53124e1368e8b095535c17a2be6286b97654a921529497620c67875156284a6851c8392b56557055a925e853429231a3a4088eab214626c5fa8eaf8aa91326251c564a8a5635d2d0bd25a949720bd1266b92b29e44c2d69485c8bd252a8a3a2fa98982908544c4a4e0a3a425c8910b94b5590938aa9482a92144c0812e496893594489711422caac9294c4d1)
(br 103
(k 8 17 0x1131292f4528a8ab22a46682ed292e428694a42514a4844c992524d4d915928698833427cb958c729710b909b2e5432264c5631ca20e44d1d08e956658658a7a265aab22f41a241d630ee4745448e9361314746899616a3a4689ca52827c9b196b5abe1ca25210a10a9589f17a8a97529a10a2d5512925c81dc4d952136939131291495345e8a68bd27c55d1d2e52109b121172528518b70a12ec4d8b944cd1049c53cb9285152a22945492123a2526689097a7486689484093e2628e9722dc5e9b2be84a52b1293349884ac5a945564988b747433498a6a071474bd464242529191193341525e826ce54741762742f4852945ba8a334e90bb09926cd108b05288120c56cab58c2043692d15629e8184b97a9588194947455c61c55945081524850814b4bb2e541)
(br 94
(k 9 18 0x2fa524a3081584d9132284548c1051551242044a82a988124e429d2264484a90993449494a04a55114d28e909462ad4f12524e11953d49282488be890a9e4b48c84cca74a44a563282958458a7119245450ab1464f972119172504a30d313e4d4771162ec58c5b9412ac544a494608528cb9364365450972d416a4847d2aa5485c8ab1a45143aa821252ac215192c21b2a48a4952504464b9244bf0a094608128d6316b34c24535060a6a4a49341c3a40eaaa9512525c849982172398408c1464a71291d2096608608a92443999614d15232c514e928290890aa252a3a0b71f40ee23ca30b722cb91a20a3484a1094894996958b21b24985a93515124225cb914b0e6504b70e90e6498a54743a42a239a425041f52907d1822a8698d21d25283c9724f8908d118223c548731451822a9762822fa146af9b248a2622a08b2941844cc852ac1534a533129116a7899a9a266a3894a825485288524d211322441265249493e08927c971322ec5485d897926539822261212a5531261cc3d8b50930714a454d210489264b93e0a3a66a592d121133204a9afa1cc1225fa6a11223c932acd904b8a9956a88448850e2584266af85a85d94aa0893545450612043c81c4931610814a4a89566c8b095212623c538bb3042ec2946588b25c24cab0ab2fc51d8713313351c89849aa61511dccb20622d5f14725ebea42748a59452522969685dc4f9a626a29c930365652145a89f26a55945054926102538cb12d331954ac9782664993e29e548ee05a8d92ac632062ec458909521264cc5593ea384c8a70911212043895627cb9464d7)
(br 91
(k 9 17 0xb955cac8ab94a4d429e344a2828d3f2825348b9067283aaaa2522ad2b12b514b913304da66958a347452c4d8a31761461723045520d1355c8509985f53f53c129565430e553c59d1d3344844a54b44d5717e498a093106099a2648ea5214e50c5f9d213a8984a9520fa1065c89b14a5084d85494223a4c4c11a4151204988813943946d13e608a794b61d292aa0834a4aca820b913660932284304a901d4b954444d4112f5642824c8a53344a5270b9152989a24280692b29584c9ca1ca40972429451510d30ab10229e49a6660a3a8caca0ab2e417e5c94a4d43345c9430b92fd292321195649391317e504991292840a52e5591591594a4810932b2294cd129146938a0a6268a5a12628c17e94845a3a10208353c8b4ac106959565c82564589f20c132a197e17e47493334474474a91322aa5185181cd354b52b11711d1069489924d130474815344743452b4a44ac0ea89a3a458959431434a49f1472564749926cd9)
(k 9 18 0x20d2b07526c5399a1f43a4910a9294b505292d2ec4d4d914724cd706b9521d25289119a6982140994d51926228240a064a49699a0fe4b49495219a54952a388d091204498a493f2651d0a5a3a2a64ac54d4f3349392d4d425a4c9362c64752914726612920c319334d4499ae6c8256819d252852895484bf0a528426a27eac99a1caa286693619a548958959524d440a3a1ae19a5485490249d2912d4c412b2a44da3a1cca284cc9593693851d7f07f49ccd09989e18c9594735cd9020ca911a4d8a505294d2a49488135d210a9049a3a4c849a524d4334a8ab21491745449926a4885491a19a394909021ca4ac394cd294394394b3a3a2954504d53359c318999634acd73a44a44d87494a5099628e35c40cb292108f4b4508549414c417e90ab2528428959b2a68468a50bf40c2fcd94741522144acd95649684f9429482154714a2b2488a12643a414c54a4a09117eb281cc9b0d629d1d1ca17e5d85f9ae2522524d8530e629d2b21429c4acbf4b41593348525aab8358b392b58c39841a9e14117524a8e97e4da0609f256949422522526b8bf2560a89225f9211ae4ad1d364812e411a9393112219a2524c92612939481949133262b28b28394394931a5290595457d0930a9afaa49032245f4d947453c9385c84189b3349926229232c2250312b59427cd90728c6a888c89b12b59c4490717e9f8bb4754709125223454427cd9475350299223349585054f02fcd909a488691120ce3ea3a0b929248a62334371310d91491b2949721b2658658fa25266a4e08513310640c484933951d0e51266685251d5142153109113e4683952911d2c66ca4e4d84992b0d910a5c849a0e13511a8e99613e2e49b0b933473204c1))))))
(br 138
(br 100
(k 9 19 0x919262744fc08d1acad27c9719e13e5b883055c98aa6286a294223c15f5147711e4f86893a5d827d2113b59c4c84b89954c4a4a997a1a22de90a9e12e4f52b1231062dea98cdace53c54c974d4a314f27655457c2ce55a829e8a493b3a42a2555494ac2fc5085594e1565185189728c5f8834ac33d4313b54c33d0325440c538ee17e2ac285430ee19695a2e05594e9588f27c0bf57cd5236176a986a93a2844f9a2988354a30a354c28c23c632ac9185088392b2ac538a320c2fab18b195665a4e0ee1d24a85189f54c72850cbb3442fc27d35514478399192f46aa26488a185fa5625c4c51714357ca789593113e678a708397a17eb19230e627e4189184b8c620d2122e08341c2f49127c2ce8ca0613129c5f8214e91424189d8beac6358538b18d64ba5655825ca7040a42344bf22620e4b45e88f1064f844c8525a2847289693e2f553047a5a12141c8c86b2f42aca189d89da868386b1a21a217aa193114f13b50c359025f90a0bf554485430bf4c42f51925a898c615748c48c98a5256c4a57d25e2b24c5190aaab69d84ca5a17a59c9893b1424b4ab4ac2f40bd2fd13504504ad92b232968344ad92d2324c8358ea9e868a624bc56c3192f4ec77053d434642a65fa6215950ca388ca9e2fa2424b8bf2924b53b4ad0328c14272836831877394a30e529c8b8354810771d420428c63214d10479ca558388a72261311c4958ee23c9f2ecb904f84f93a898254ad2fc5382b44997e2fa9585c94e8184f82b49f06340c9325625c8b8cf0a72dc73027d1324c838bf1ec254106749031034c496a562624b4bf0954f429e17153d2b40c40c729268c8a98a9a52839566684989f04292318cab0ab04a956318948919452b49f0bf13e3ba6a12e0b118c57c4b93e13e9192613d5149510612648cab0ee90853856c4a5631cc358a78c655a56083464a092d12d24649846d714c49d92b40cd7)
(br 88
(k 9 17 0x8991223aa49430a4a0e3955911b28a9289f92b04095926c126a49531a63ba2e11727c2044fa565c8408a3a924d462d5928a13f2eaacafa8184889b11b474954c40f24f895044932608b95442fa17626d412e452441d4126a9385c99a172286a093544c4b4a4a6268832d1d2064ec30439823c9f4946aa2622624e11e899122b2838d703eab2958ac93b136a1b12206988ac8938a19ae1aaac86aa3aaf8b7a822d691a921aa959368195f0ee554204bb0971564f8519caac81aaaf8e55654903ba922f481a3a07f4ac5d8a3286918ac89297a2b29d840a9240d412e5210899264ec674a1113127256a49311210f625698a762922b48389924a5093e09f2aaa192b45c1a457c35d3b44c959ca1464d483a5a0a144c4d8b919a13e41caa9714b49884da92688aa97d126658505132aa1f427c92a8a1028e8519252e453cb393b09f54c9f9350a32e5070b3a3a35d4907313e28a1a4d70d71f40c640972a18898a29ae28ca182e8518bb205550b95249a86ba469597a9481315c52b0baa76545352540988ee35d2b4ec25641d3b2629f89313129250c49abe28644d5727c0935255f2524d423c5d89b11d2ac5cab27284c457cd75c44c53515f2e50301dd2b55c4ac564a10eea489a92640d230d30a10954ed2b22e24c45ccb1caaa9d217a2829893529214740c96ae212d4c49a9495dc2064d8b95b4156988488b940c5eac609b0b9244a3a0617226c9f5642b2a490317aa281dc9f0a72ac498819a21a21569899609355d2d3344b44b4d126a26a65833c478b9514b897a8984ac525351354b49f14311e4a48d83c87324c408ab0d32e4bd0a29415f426d1b1412e50335d19)
(br 106
(k 7 17 0x12649489846a560a39561dc4d9721472f44992352426c608ad1252e456abea48a30a34ec2e4bd10724c8111d0be94626ca4a562b46ba069085c893224488499321ae1592924ac810d72f444c4a5452b5212842921724d82ed591455252125a40a6210e28c51c9b29e16d286948991228993109b26251c5b89897d14757c9194625694857c810814b4948be8ea48cbb2e4d1)
(br 103
(k 7 14 0x16127d131135444da324740ad2843987d2f529129524a089384d4a144c669022264893108f12111a2649f05f4a14aca48b088515a90a522568e8948a08bb50d1706d2822628ea0623a11e5697a5c84c9292622e40bb2e5410b94c42b45a84d9729490208111e5197a6885685c88e8ee4d55701365c8bb27d29048aca9a94204d91d57cbb15f1231564f972a4823a4d4bb44c5585d8ee23d3b11d32ce9)
(k 9 19 0x19a0949064fc4d92b27ce922e48422e226ab90205b26c9f0d317e9d9822b23a498899060a26949421421424b49b021481484a314113e4a42768ea423697212b4741d24d919334508518a12765c9ca2264b425a5ca82232132899264c455ca1053aaa5053b09923225a1312b45a9261134c43e883214204a11192652959419a948669324653534423c988b193613d474988a7a6a2650304752141c4852b153136988a9a06408292a9a0e23a9e92b2527284b48193510326a9589f141254990814c46ba3209f25635c8ba52508669310d710210227ccd4a40814a44d49f33498ab2072a6a27c4a881252668958bf48c990e513b13d2564ece51572764f849a926089909f2b44a895a468e9d213e20626c40d4f2043944f93b41c484d7062d034642fc8c88f48c3952d107232a09321ca1ca2769590248c204b70d71ca27d2112b45d2909f0e51574842b290a9245c2fd03090aea4b4749494ac810e912135d2309592d204b7474b92ac14344c44d2b27694894a4e246226aa89e961146be814c5f90718c2fd2b204a30ab2dc91a520a60a62fc2463a89f28e478a3a0e51a8205fa76518aa9294acb1903226358408a493d11312b29c47a525188e92948c44d411cc1ae3e8bf0bf0d641c8981425ba5645d254a414c35913504d32e448848c7d11d17d35c57d136240ad514afa265241f4a885948d514d70d714e8ea5222613e6ba820cb2ac9130420428ca1840ca30a317e958770a092928c958c614e2dc7307515a69a9e5c8214ab12226a4ac5c93224c5da8a252514c10a192e15a4889307d1022e4a71451a64f9ae8c82647308cb024088f25216e24651c4c856895afa40844d6527a8c94615a0fe9589f4a40ae27ca3504b9344bd)))))
(br 116
(br 140
(k 9 17 0x2c4a8a9a4a4648658d94d42dc394bd1570a74cd4f28e504e5054a662fc439b226c3954b2ac1369985fa2e09b4cd2b4a43941822f4e50c12ea6589a9b255a7e22e2546c84cc9faea958e68e85349526a1b24f84f89a96704face22d2b244182559ca8e92117a26a1262c45e85e981394136b392b3046ca3a3e89a83b885182958499233948709a8c92ad0351413f23c6589495111e5197a0588ee25cbd51428c5893226a1cc246728935145888127c32c9d05d8ab92611e5e93e12265890946648548c915a31e5884789f12e2425197a6785149497a17a22c549b22564e96e8982dca289d55c22e4999225632c4f93515222e498838a725610e27e4ac831294cccb394ab13512b514949b228a29e2542c29a8a78a726a0c65fa8a534992ac4386493e8199a10a32c40ca286c9454d4b114512b2ac990832464cce52421564847288b206498818ab27c29c46c8b08d92e3184590e1163d88191e12e3984793e2be48c549762c20ee28272a8a12e28a608d94a4930319ca0c69989326a266b38a293e22c39445a565597a0cd4d457cca83b97a4f545324d7)
(br 142
(br 114
(k 8 17 0x14914f12629e9d93324a5389d89dac6494484a31292c2999961332aca99491626b828d2124e2c22c229a768382caa794d2c2949590a317226d3327e8982a69ea0e20ea492506b90626d6716353c2ac9ea6625226c27c4092689a96252296b086495330495860a424fc5c9562a658a9228c898518b11263b89588394954c41c930b135ca78a394627e89aae1ae29c2c51314b58444d210b3aa641cab0b128d3b0c909d9264fc5fcb394f2c2295631614acab22624251996be85652b0a30ee10e5583050720d491262922c4d709344d230930d629e4d883094afe27ab388123649425c49a9e514cb16318f2a6a292116f28c91865a6695822c5315728c4986b10625635c4986b1065589d88329433c9b41d41)
(k 9 18 0x2662a65948109a9022a4584bd2ac5c848d610ab0c525226c814ac10e48cbd5c4153172948c52f5410649022f42f42f52b504a493e12527c65961058a6a12a838cb0b5afa324a98aba4695a92488588930c9156256429251264f8b71671290955055324e4f46597a60a8a13622e14a2fc514c08a2a4655a564288b88ba264982d86b9562fc4f54512b28ab193322616e29c559a622e49a760fe45c9589592a6599a0ab35c27cc118a2566785594f2264986485d8b92146294a04297228a608a92ac24c4191624c24cad14627c850fa6483092a1292e44aaaa19262a9214e5b8ab8a32ce29c2fd4f0cf30e2dd1314f0a71752fda30c944d5f4ec46c2be504ab0e64a4a294a3144a88118210210255877324cb1530959aeb396d12b196a78295450b392ea9a2652454c24c21cad13e898d70930810816046ba262a4970a71462a4b90931465f8398b92522244094aaa889889aa62269f849a9251c4a4a30b0a269d84eca99261562e4a34f428c55a66af84f821cab41c28cbf0a71566b83b8a344c498b092b05325683895a7a2fc539162dd232f52111711619e17e33c8b4ac1165ca420ca13633d1b2a444c26c9f22e24227e5541cd234ac4ad3115353c4fc9b12b2425f9160b9204a92dc17e4842054526aa493105ca4222d2b04d4bf1ae26d4929e4842c452a6227e48d2b2a42b45c8891364f9561261268984aca394b2664b849a926b89d94f07d24cbf0499ae3984cc2aa95a425c85ca2631a2b43ea521725f9460a99ae53cbf0d74acab2f4d9))
(br 148
(br 114
(k 8 13 0x15a5694f594648a5133106959252acb90aba864cd130b9524850c135c13629453a86182335130b135ca492611605c94ea186789f44c5b2960cf19229abe2ce5585d8a50cd24cd74ec1165c94550c4392729c2865c82054329429c5b8a6a786b25604b8ae21c479461724f8bb14a8984b84f88f24c3584b8f62a624ca703192e20433893116558294498fa2241f48705329c479766b97a163334528b39ae4eca284f4cd090956528514a51465d8c111309ea8a52819d6735cbd1133255f02954312644c5197a24e4185299210628c204a52ac66afa15f11223c4b85294e28cbd554cb)
(k 9 15 0x1066c86c82ecc90b926c35c8389b2ac498508c915a5b84ac85295451454d4172a28550932dd554845549a99a19a2aa0fea893f0b927629459c285352e2668528b91072ac5f85f8ab324850b913a48d4951419e918bf089a465b820cb72aeaa93f3652b05296e1b21b228a4196e214b90a1145276528a29066782142e4a129224d450a797249d550ab055554d726a27655ca53252122c35c49c4995105caa250834d2b0d74d53b30424c7912b27415aa28c116a4285684289327435cb560405ca5654d452aa4089593b091a56b29555c449850a2e142142558a89269a99a2760c955c55c931434ec285070b90c935d49514a68898369aeaaa420b92dc20c1564199a9585c82ad634ac9093619a8388f05c9566b9b24f865827c8f41c484a70ad2fc484cb13d2a622c5fa56a28d92942a649c9594a3e816a256a08afa42a29511b252a7614f22c4ac10256855992192a090a1164fa8a13e51817e64a8a27ca68514a70a32fd55064a8a55a425c848414ca32b42b450ca332410a90890a8a2d49f0a323c1ac1ac9f08714c9312128a2d4cb0871960e6298399122045689091e5da2609296a5549aaa225611e5d89f0710c255a8a28a4988b0ad2846b1843e8710ab15a32889943091956a98931554503254550c918bf4f4a6830853c7d1b448d454d42ec1f4ab2d40fe5a83c893154a548422c156a292e23c22c9f05505faa60ca8394f292a293524cd935cbd))
(br 146
(k 8 15 0x2425c85c854826d2b0a92ecb913a28d412042e42e46ba8e1575048199a282918659ca46ca291725625681a8220620ca687d28a4c44da424095625608b9b24084085c9b2958e55045096e0cd0cd2349895627c5ba6a1414ac5d8850ab8919b22b250a562569d9161dc2ec4ecb703e891a566c9724f8908909564c4a906c97232c284b70bf2ad170959222565fa06141262284ab2a20409ae55a429a94a06ba922444589f3643652b05657d14a54849d2b27c4ad7112745d750b9544504c294908b5c5451312a2246b88a504da864f89d8b94ac172a08b8a8a136a69ae8186b8a8a369a85d9270ee40c9d8564a144c282629592e4e52c416e10a22ca504294a5da8a27655851853ca322629ce515128a4f97222646c5ca4e08b51436473145204284548a513d29c918bf1768d8528538a550cb91331491474ad2312312351439a82484ab35cbd)
(k 9 15 0xb744c6b8a68b72e4aa85681726ca9a5b91a1075144695626210289a6a13e282958e5145081504bb0810e55049eafa27653c514b7a561521024c4cb0a92d4818959b2a6956041941514d91425b86587295631435cd94d43655529423c1ca2c295a76554a513b14d394aa89da825c8534a5072a825ca9e27a49d350409562b44f89a84f50712b50c65afa256a094a25632c731072864983e92317e93a8a13528c1855506b2dc23c2948112315a3997629a1422b54514a2e49a9ca0735141cc771720d62b48f27d1317d2461ca498318932064cc9194a0e6286be8a50a55042e22a83894a4785497d2e2408b95542947322654cd920481840a86be82fd5351c4f4839262fab889e9612ae50c958bb0bb2045d54148d4505289720425c8f09f1cc5c89e9332ac2ac50cbb15291a9a1b21b28d8ab1952da9e88113d29450d4507d0c21c5514d4d72f410454c550bb16e0e65084595aa28cf27a654a090a0e69589e92b2fa9d84ad7d55425d1329455422d3d18a98828ca549c2aa2864f45593b5f48513d10a6285f5553942fc184116a1a7abe89e9412ad452e429427689907156a8855a7a9a817e2aca513ea082aae204190a528ab5f42249513d0c608148c4597a4ec4f55f0a55042a648c398891534f4852ad4506d0ab1853535cc9)))))
(br 114
(br 140
(k 9 16 0x95885265590812469481747d08359c4d8874ac4184087d29d0347410648c175034749aa9216729c930a904fca3b16488d626ccb0b92ec23a8182441acc115265af20a740d6703056729c931031f42a52d3342964193317210a9189335c47451826d591569984a4b953c29c9303e98212914f13359c9908b106a1ab210648d1d2e453c9355c133564b94b414e49a8a28a0b91d49a84da3a10626624c9b26557099a5a9599a5b81464c83592b3047d08107d2ad07083956488488c532c14c06353cab28647850c812425387708711e56c518d617750c5b8a324618a439165c848c8b17610e518930a19722ec8108124428c4f84fa4625c8f44c2064b8930a188da066094e27c548498a72ec2ae5489122c4cc448b290255850c8990325c1024594e28e4f9232e4d72f4266658a28871564c832ca325a25a544a2976898474a926c26a5684c96e6699e0bd122538cb0a7a660fa95ac207d58ca78538a78fa9590716332cab09309720d2904ad6329e558d216328c5d8a887f2ac5384a49e95614629c5d896b388f11d41c4cc5186311641d7705b90a40c2ec4b8b751429c8b50c4ac20651a8628a538be106256518ce8c609097a55c8b176a1855a061065ba9e5c825a1ac3b93e5c8a903e8912524f89919e32c1224f94625c8f0bb1724ea2625a25a558418a792b2ac58c9f40c2ac93334c9)
(k 9 15 0x9584d99655ace1568385c9ae2822c42cab088916255855ab218a408408b906b06b59c4ec7d2ad0703e8b924654d4905f58b25aa48814ad5106b18a065ace29441956315411592e53d3248981accb0a50cb12e54828cbd2e46089b162898b094e2a6102898c129e2c4d709f93d2a25044cc7d21455d3b07d07d324cb15335d2b0d70fa12b35ca917232458a929482a541040c47847ace558b717aa098225a0b72064b4811032c54117a5c829c48cbb344518cf1562f5490a30c1123276588d2182428609960c127635c58c5493332cab204156668658cd2a46891a10a2869d93e27632c6899e16709b286a7850d7d27648d2b55cb714f08b29c2e42ed231166b84086055735c3e952266146146539729d851933474604224b10a32e5131131ae6097a94a4a09d933286588ab14f14e5e97219693827d4326a20cd720c5588f1a22765089b13b21c4cd270659928e817a324a70c920d4314326cb90b92521824a422cb92f4d74f424e4482acd70559ae5e86ba9ea485e824cd75254508929433c162a4a4eac82c51b10209f8fa608a52ad1d1410b14b42ad491231412ac12ea1a9a2825197a0a620c968a309f48d1d12529a2ac52ab25c80fa9386b1425591b11e14328cac88314f2acb9325070ab2761562ae4d85f553324918a310e15658a3a2523445084ecc92aca50a11232acd71290753244b869062a824a44ecc92044a428d3b29426c25ca32462845d9621921ae9d9491421ae96843a465586491d29e0a61f496aa6156998a4a8616e9197a5ca5604b9260c12049490e1264a49b04fd234b48f06291623c4b8bb13624aac9725886882c4812ec658b929427a9181acad0ad2c45ca5215a094a860c63e9465c9021263048914208124c5885294208114a53c49b3647b125e85c815c8f28c4a85092e24c58822cb90b94a49f097294c944d21))
(br 142
(br 108
(k 9 17 0x3996e1231cc14c9308128d130518c54ac4094f1dc2829589335c4fc4855508b4acbf04f8e635d4902990218a5182f4932fc4185e85e8992fc67916838a68d74c41926b84d99e162658c518222627645d2b2dc2566b92509344cbd07d24c6586093649413e3e8911361a96226452892822d412aa48d2b2325b85f8d72f48104d96a2942fc53cc515a5248b0b70499ae458504d7294bd04099617e5e840936588caa284989b1462645285f96e11926253c4d96e17e58820c4d96e28c5c4bf4ac8b13f0531469585b93635c9f04d90a2ca3282c94a35c4ac9fa6249435c5f8c9524a90a50fa17e0751f4398a515a8992612627c24cbf35c26652414d2d12b4647d10e2941ccad28cbd4a410648c8b04597e498a50bf4c467867898a064d8a796e8d8568919522464f91314a0811622986b0d744c9712b08b44c48412e3b9234ac464a094914959d0703b8ae102246a087d18cbf05f902096958d65e94633c4c4928a0829e458a69093f22e14643a2627c28c6b022cbf12e0d63f9464cc11635a2648d2b2dc4ac45825d1313e3b8958d641c6b8e604b10e1165b8cf4844f8a92064d828c810ab96e12e33c91a5652444d1722c8182dcb1a562044d8d727c2564fc98a5221c8b952419722624844494909f95240c4f93613615959c6b09f92224c4d841916988bab161526b97e10320420c3581849b17e1c5311ae5499613f2a440843a2e1461632a494afe13f59cb93165f8b38cb1034c44da9e29248c999ae8c8c58448811224d56317f2eaa789b05c96e1cc51c9b1924d5671532062e25345bd7558c5c9310a6a082aec5a6654d2d09aace5c4c397b14951ca796f2ae6b9234acab)
(br 140
(k 9 17 0x5445497a17aa58a5992968a885e96e608a08611410852dc730b50bd2dd5106524416a5e9020e62265d8328fa08b244c504949118a3b9020da2925a9ae58813e5e8bb0cd2b4244b11132dc7319e4f4c909fa7a45c4f4b713d25417a6b93e60a8a16a30422d451520b0a5a2fd4b0bb192ab842a5632d1705aa5a29230440a8a9f8438408fa304a28959ae5ea522924fc5245aa5a25a10a4b4a4a564589f93309f1362fd2d06151351496aae8b810a9696e5482449712528c28ca8a5a0d754428d2d1453148b2f428a5e8a31061622a2518991065f85f93617a48ca70518bf214c90b114727e9590e1921ae5e93e29e59cab88b33d032e44d453d03040afe14e3997710e17e4d8a890309aa062a57553c28a5faf229228a5e89f93e26d071f421ccb0659074fc4fd0312b17f3244acc120e5e47d1ac51c2045bd4926621d570cf206acafe12a64a7e3589f97e0d6a385492d10217f305031032fc9b4ac0951524888708119221d031accb20e081a562f47d152a7b1610326c2065390613640c26cb1906959070818b226c1928199a28c5c97e17a4acba8958a70932fc5aa8a2a416239a5a19e4d8a885e86a2e4c11f4544608a2ac62ea9f85b8a318128a5e8648a8ac6818a2aca19a96a5641c58c58cbb8b940ca705fa8e14e498488c12045b93635ace0cb5448b895a5a2a253c4a86596a9f859d750bf52c604a7ac62caa8853c5aaea2b2a8a7e818b193f4d53112d0852f44b4a9054a66b3851cb519a2ea548aba464b52b35cab)
(br 144
(br 100
(k 8 15 0x57c55aee0a9a5a5249face53854cab2926b835a762764fca399614a1722ac5053b167524bf0bd085152558aa86b2542ac8b1066b86b85291b4cccb4f41614ec65abe55c81949282a782ac5cace25255d6740c9f96f2ac7324e2ce4c53b5f422ca08b09572acd709d916276294a319e20c55cb095696865828d8b16d2eaa797a08b2f4d7554156c58d748d2b07d1ae15610a24d572aa156a4aa624e14153d3f60c55c5e8aa89312b2ac6baa29185287314759ca341c33a11240931129182b08fa1a42ec519aa08b2fc4a4970ad1024f9ae19e0c528c9f13b25c2c48b14532c55cbb06b1065b93108b13e2f427cbb0a8a6a518b396e53d611cc2dc17ace92e27c2f42f52d2ae27ca32e513)
(br 96
(k 7 13 0x1291522628392b27a65a564cc9e92355cab12a2764f8a295315913107d16aa9afa504ab0ab48d490a7a621562e52b11a21c2ac9f40c27a5585a89895640889a522a44a89893e4988987d0b3a928389e8a92924a4919ae14948d2b2f4152254d729e1022a45ea0e17d4f45f8a759c24c4da2609521c4ba560be962a4a626a84d93b15718a106b3a26226a793d2622f4b7)
(k 9 16 0x77097354558b894e95ab212b206ac97e4a44a4cb0658a74ac5f8a392b26d4906a957236a492935c4c42f529292a78554bd0b532c28c6589322424c51494aaa4ad2d12d12d1b55904a8735545a822c7d1361e4d509512626c4f9aea4a0e1535640932b44dace0e20e256aaa0e23e86ba9a94855579262102ac9aa12e2d4569128996a254a99551aa3141f529067936204524d54c43553d0408d529c5585b90626c871230c52c44983e97a17e2f46589b2ac2b2629aa8389485e8fa18a6aa262621f410759c7d29e13698898a7a5583ea5225a6a83e8b234844cb0af212d5e5070cb29e1aa89a622621652b0cb07d1dc2c8831312fd670bd25219698aaa2062066a98a5284a4a49022c44a4a50d325220c2049313e2955304b97a10643a3620e2c24f459d31604ab94f0418ae22c4394a26654d2b08516f2554908312d22c428932ec4b45aa525584992d3125242945d89da9251c55c53926af853a4610e20c4d956126949aa6b9522924ec1a640d8b35c51c34cd719e358ab90614a2aca70ab48c2765f96e2064d89f84288b13326c59d032fc52459cab35c1ad3b4c42ae5ac418b74f4a089b53c33c5592917d5642aeaa8ba88548cbd1232de15a3556b1235345f56152435cb384da8e55459d410cf53d0306b8d55f46293129a5d53b16129a0ab59cb696154c2b5472ae28ea48a48cf29aac829c7310e26c358bf5ad2d4ac292a381f46baae958699534fc13f2048d96b28ea4abe18552541033c851aabc8d70d755d2315f15f34c524a31560c522d232f42be534aba464fca381f5451aea49674b50705694a25c4f81dc4d8852055719e157214b70870a315210e4d85189b4c4569aa1526785893e14a10a4d8a313e5ba5a10228c1846b95a2764b825cb71acbd44cb9)))
(k 9 18 0xa29031991752aca28399ae4c855d455642aca913b3142442244b4a2a2e448cd6147317e28aa7859c4ed531cc2762f5455546ba561670c54ac81a8a2a44accd0bca26294548d74b56116141c4ed3d0890d65445453d15132c8397916120e4f4d72acc90c90c14f51b08b0528c515642a5618a9682f4915442149e99a08116e5593b304b9055d2b16260409a93e839220b197d2447d2aa95842a5a35d510d704597d5ac58d611829594f0bd59d453254904d8be996548a91aa27c558529025a88b046d672aa564a94cc2a4a34b4236659220ab26c16a8d8ee6684b5531e40ad54c795444fc4084f88b8559524d88b14d28d2d1672de58c2a445a7e54c4b5174ec48c19a5595125a28c4f9172042a25594a25a2a4cf40c25a558b1524b91611614d44ec2febe9492ad2b13312b28d2d0819172142fc12abea5648aea27626a4f4ab22e12a2042ac9da6aa98409726684cd2d1aa5489a85449140c8ba36648a989f22e2e4151324ab1628188b99601a49b2a62fcb392b2ad030b1a0626c9f055a0665ab22ea4fc8d88da662e46a8ba8fe548a59231922c4af8d5524c14c42ce8388393619a19255d4513110a608648b118234c5181365c8bf3346090a2d48114552465a5616216232d450cd324172b085f9321962fcb14b44c41f54913132cc145c07d59ca58a59ae324a0a8a226495512aa16a28a44c930c112b35c812c454445972065ace898d72aa172a48b14b4bd13f12622e4fccb2aa2c2524a98aba7e968c12a529))))
(br 107
(k 9 18 0xb5018d35264918214992622e8488b51754d4812a42925491608b2644a448d4529a40830a6a9582d53515a2e52104cd2128624d2d09336424ca293509f55c81034d3517224c9f52425a4f8409729583985bcd327c77065a6a0ee32c498d952444c989494b41f424d4f12d4c5212a42d6ba8266af9571dcca94d5145158b12323c494a294126a8d8b940cb10b510a2e4538cb264558b10772d5451510b2a8a24c4593228a5ca922a41f4a2859d452529e92b30408128a9995650c9184cc27d232ad2b08524cd906996224c3885c4b12a2a3a5a172204204a8a4a51c9e9332462c2514a6a5a29a11ea293d24d030a912f266409410b7a9aa796d25a4f450c50c81256a28266ca9562fa5c854b025144fa8e28a2ad2313d2821dc934844842c5451b22fe948909451b24086c8b515296834a2d57f3644cd2d28a55860a7a9a97a25a59425a548bd2064ac40c27d2b594850265714b4c509315f28e9082e52127a5586549f17a958958a1a42256898ab22c1065c8ad09f14e318b29852641cc5c8911265ea06a2827d6f25a0d92742755725a485610cb46c1026c8cd0934b52911b0d94a427d1322c0e21524195715a6c8b0a5a4849e95603991624c22cab655454d4c9)
(br 102
(k 8 13 0x24a54a824d4044c8b2dcd91672565584c4ab244274c14d47512d0b95452d252958a69293441162da6a1dc55c9306b32c28a4d4ab0499564d5611721568d8418359564fa064c81a26c9362ac4984e929156658494958ab36465aa213536465a8a2fa46c9a89a89a89f4ac32cad515030364a1afe4c4b893e13e568989a22625484e8ab1355152b4b4b109ea2e07329d350ee0548ab20cba8770952fd350ab9454d4274948ab2a245a566c84f84f8ab4d44c5171354ad2d09309346c14e4f8bf28a4e8215452e430a9594f13114f2fd350734b4ab40cc9)
(br 137
(k 8 16 0xa289f94311e6595707724226a6c90e0812ec205590b928a95a5a1b225a22ca298a2e4264d31cc3649695726c1729684d9b24186c89aa5a51a5610a22c4d4d92b4514429765b80c2409061cc4e8a6847aae58828aa696216e9a95a1824b499135244930948a32c45c84d90a28a2e4770b11824993e12128a2525684ba6a6589f09b0b112e65a5624215a8b8b727e27eac8589295c42b5350a2a7e5d8b3899043a8a5884c97295a5a6782469fa9a302544b6a5216749561050cad1414ad252e49e894a6a2ca26a50d2917615a5b5610b72e4172409354ad2d0cb0932b42b4b90b19a623c9f0b922c07d1dc5c9a632d2b09119e304bb514bd159159584564b09511f43644844e8d95853509aa5a9483e89694b4d56504e9b248894a7a0ee13e1962ec771cc204610cb13a6784c87713e2563089d22c33c5e92222e2442b5214f5451650b39462dc8513a48413e2dc4c96513a4584ea5a215452e4c9)
(k 9 15 0x2dc4b48119e0954b432cb51b231415f2b52d5d4818ce890a5a45c34503534b10658d928a9a85489525648c5497d5d4af97136446d032a233a18a81a9a5881434fd7513f30535067a6a26ab289aa06a29924881a52a26c921494bd0a3ace40c9f85ea4217a9585b93f25662a820a917a345254a44ac0fa699434845b85185b93f50c484833654d12132406919e40c96a4a534810cf1491a2969322a24b49096e1254b42561b525484534c52c4344a889d08548448992ac864864828cc916aaca5a364324b2a06988408968b2b321566ca561921b229a96a56c28948ab0452fa5949f524286be8b1061534a0a421922ec2c4969361dc18c558b71020812dd652fc0ab21434a522c420c8b0852642c4771432ae64a568b8588409591142b240afa0cf5056501224199e2ce55a5608a13a318565672acbf0ab29cc940c0ad4846d05f99229c850c927c27d63123266488838bf51c1ac122649231cc4388b08731425c5f96f50d2b0850bf1654ac9134cbd514b9))))))))))
(br 116
(br 128
(br 100
(k 9 18 0x4d9550ab0558bb27d3f09f1dc4ac9510d12765452889889b2a13e52a565f49d11b1714c48f93b1ae30d030be93a30c5f5031b49aa8a08b11a27c22cad236618d713512a3e84fc8f2a21422ed1b08ea362a69f835d1d22cab11d5d4116654a54f447555052a7a2ae25d4508b555292142840c31b4a11144681cc569161dc55045a3a4a48508d3146148423a12a22eaa88515a39862a5226247845a7a12a86840c730574a48694a2529aa423c84285588e8455b48b2fa10a27c50b2a10a93a8a5d42a93d4842dc2149f4ac47517036a4213b484a2916252a5a6a1424d50d13f2565a4ac99513b474ba96508e926868a5a6a4a88f8d71368198224e252169254ab4fc057156428a52aa1564aa7e4584a89892727c9e95554c15c4a84a55724c5591f09514a14a39a762a625477097a8a4ec8786093f1452152913b2acaa93e9088e93118146c555291565b42ae45a7a13abaa2e10617e4e8989212ac2aa53a36818558a10558499035a5450ab5049092a4a42a8498c317eaa83983f88b2ac9f89d0f22fca5434cd)
(br 103
(k 8 17 0x30c832945385196e728a10b7186186448a14843145b99a26a0a7314234ad394564b102a9422c41b4728852b545124514728c52d62946588e962162294c32228d898854a7a23a5894109a8951741a4ad1a630c771354ec8f84f99658858841a6a22c990690a92645896e0fe2562442ed2126a4184f8cb44c3646313530ca5514888618515132c43e92114a1ca3144c8f22142dc5299a948ca2220b718aa9808b5f54d1a54511a1495f5294842dc1365b94a30c58a2e0a5485351cc132258a90e52c44682a4b109f0b1395291292645d0429451143b89f27e16436495089a7e5484c49d9862a462a425291123c1869088514514a2dca908512129517111121514ac93e0a516e9f89f83496e8e8284a54848892a27e9a8949590c32c4514348a127652861a6a2dc889ca5582365d8a28aa334a50529763344c9520d949c668508995149096e12f514a88979454849393530d0d)
(br 97
(k 9 16 0x14d27a9990323e0e55552716116127652a422564acb10b1504e512b22c2d49f12b13b2c50304c94149c8f93123c47c40cb11cc26a9389a8e547c4ed2b09da5640c732943952112b1222c4a488b0e64851d51451429431447c4794a458459451a427c3148d34c28a4f8b53052126626a2aa27690856a4e248c08888b1124aca9616a26a2dcad04d889194b15145284cc9913d07d1069594a0fe28c5a899224570cb1261268b865a4e47c8891e72a5216a2c451450477222818a5077164294818c622e2948b13116545c9511d045a3a23c3b94a90811eb294a2ec468b295a27a23c8f96212632c4eca523e948a093b444e546c294364afa662d4294534954842943649545c474a293e12a9a8b3890a8e1450bea384d92e116b3a562568f84391f25503135132256484949351a412e28aa3a564d4979172ce23d030cb1061a4a513d0994ac132359969d897a22729560d923423a2e8a12443489a85b91a284349822aa52cb50938afa8a17e9a9553647286d0baa6a514a0872ab2244a891b2d49903ba06222938a2a361451dcc08b1a065a897888a660e2a0927252728474a0abe2b28b929334535212950d)
(k 9 19 0x254528529520951a5211ca14a9a8458d912634c9906c94a26427c33460a3a4853f1414d415a90821d2b2944c8468a545c2424752b2225049f890a624f85149f4d5531cc14a9e8468aa9ca2aa52a82444264264e512b12b4fd1110f1ca52a9a1325343488986ca561a68fa82a293a0a54845a8529ca08b48472a8a27a4ac24c4ec8b09e276b2852a7a27ce50a145d0f026d453944ec9f5041caab893a221ca9d8a15552904cd1d45c2885f94a4444849f9334a45444cd6928aa08514d724e4ca1a0a927a262aa82a44aa368ead24d414149c98aea4a49a96a0d325412c5b93a0931953509d1352553f0ab9492269384752b24e5642d5412524d53f27c1c43e88e89d12423aa484ba6a2dcab84ca3e1a69d8931941ae8d91f13b504a691e54832d411364d41a6a6a6226a2fcd740d4513d09b4a48985d84d8492aa9493535c2524389b1290771363289335c12632a262954505da4e1272ecd723c1262825b92935c489110bb2949d394b111714e304a785399a26245c4c51b147484cb0a38ce25d2b1450a28d2053474850d72349308ea8aac89916219a8883296e1ae2453502b4cd3642426b9765291607219a2e823a608b154c1a4cd19640c4756951414747494a7e4848516a2062d51127c1aea08504214650a7afa23ea0a8a2ea3a0fa9a8b508e891214a68b726a4685a84d91d1ae2361268ea7aa296226246c5a93f5945d89310a2ca65a7a4342426c9090cb35c5b8cd5343649911d51413d5d5332c654ca591f1335144ed1b08543453c958849968186586717622419c850bb1c53f504364658bf4d4a52a4132848b125244424413f4452b2664bd4d28a4f419634893222948658a9504cd26a0a314745c46c6710e25ccb11e0ce5a9071212522d4a716e2eca51351454a44a52f0a094a4a51b12948458899929444d73940b71a4cd14a264888d926a35c14a6b88f9b21a488976132334b51310d72ecb1254ab))))
(br 129
(br 100
(k 9 19 0xa291b2620aa90abe9724ec10a5c8a1aa6d08ab01723f90a5054529450414f1aea0aaaa1855a62c68a988111f46c5591223e1e53504f8c307328d350b9294c50618e524213106326d4f0974ac44b162a25293b2ac2ad990b10b113a9885a53124435d3b1511225284e88104894e5599aa9848943624bc9692b24ece50e52c42144ea822ea5a462d51334988a0a425c853d69048ad2988afa762623947f062a9e2252146c2c42ce2fab8a9e31831aaa0c62a24f8318d72c55f05455f13a2c4632942fc53a7610a224bd14f04d92e4c44bca765c2244e94a13a395572ad454945948d8ba8619ca26cab13a19a5f44eca8a36928af84c88113a242af8ee0ee9d8af95619633412e95936728bd515190552aa2767289d08ca6a669212622a21352e4cd18609d53cab090972334d71214ec98a4a8885f8244bf0812c45182c45f8c64e8ad5c454cb484d84194959c54cbf2564895615728a51ccb0c59569588bab6618514a991b2453b0ca95a15a5f853931286a984d8b391929c20c5717e558418bf0a794e55a3613650d1733421e11b5c46327657d451812765c49893a45c5148d91709d57d7d35c0f6a78a19061494cc57d4325e484988a1a2e4d84c8c310614e2049b2762ac5ed172fc45c12e6197e6b8564a31362ae4bca78ee15927c5f8a316526c28c3ba9eaf8a78972ac28d3b1ae959728a85f8a7052866a2a5f9452646084c830a825c853c29e5397e6685f9ae0d7504889212e46185c97151c19a5f8d704197e1ac4e89584d93a53c7712b1166b972af8c61122fc244ac82b8a73344d28a17e28e668c623e14e66b020d606b47c51d2b17e66a7e05f53c4ac53a8a4845f94a14e12e358bf2e4266a295912f4942e25953325e4fc274a50cea781cd594ac9b2ac26a6b9452f50d)
(br 94
(br 107
(k 9 18 0x8c851c528caa8827d6109f464d90a913e268329110e69e84f82a47f4648f1612622b89e8c21195f427d511ac2848913d11914a8f96714543c4c49ea8e2420ae9991253826a929232a4878992a20fe4c4505212225297e18ca50b927c194ad1320864184385c890a1a4f8aba222046b09a9721cc4090d1841f457c6b15c5049d86b23c232418fe1512ca9290f0cba6a9089aa3e2624d4ad1652a28c94e2d62949a94310621c888538d61fd3d0a2ad6294890318870632aa9a9522b428a5490d5ac8897e4585c891a8a21a0feb094557c1fd6712b51c57cb094711221a5152b1f44cca290d19c4643f85710e8f82d4515092644785a92e1411fca52fc4d448452a7a11e8c89ea4a8b9861254644247f12b1655144d07f5442d4548c224244492899a322668694e2c44ac585210a1a8a8c91212e10f5148f14e15c2d6a28e69e823c3fa46246438830a508753c5449ea8e262b392e8d99623e13d0c247d4515528a4784088913529c4f85697e28a2b93d05093e29c878e626227aa791ea9a42073262a9a2226a15121413e418ca22c40a8a2c2194e5099a8a39a3215514a908a8933514515190c14d44d51f43493)
(k 9 14 0x14e10f4f40f25395a156a792b48446ccb09290612b484ab13529c29ccb5144ac20ca2a4a4ecbf020cbf196a08b4aa2868a9853a628882a295a8a282a092b17ea29514944ec929414f427d6509d8aa97e5152125620d350a39554d44d49f0b491721e5fa4a0ad17e9089095253a6213e2425f8584d94ac53a222824ac5394713e17e29d4f434b9028e33a8a0ceb184494527ccb1192b458c27d310671ac544a694709f0ce9d891a8a3ea5624221a04b25c36467131445674ac8b97e6184654d0e5262a78a717e29a485430569535351f1514ac4ec9189709728e28ea7a620da39430d4709720d1f0970a727c730a0a3e0da28e41a6223e729431fc0d617d27c8325c5f84b8cb186b3822d572ce1fc8728e958294832a60bf14eb28c52e41f45c8a147ca95142842564c57528a2a46514e2b4156419432562565f8cb17d29ca294a06751c2e52b3142ac2ac830a532c284a705123ce54f42ac544889ca2fc32c9f14f28a5449e891aca5389e89eafa5152b49509))
(br 88
(k 9 20 0x1229a89a9ae8d89d2a22faa683149110f2ce544be9ae12a6184acc31ae12245a6a13f2549aab212235d3b51427614e4ec9f26ab197109b11f16918c4d4ab29c3b93b2b211ea6a9e17e8b9229889a89f2e42e414a658ac9a62c6b8a8a87857c3b8872e42e53b4ac51428a54559058d45565492449a8604b484097d246a2922b898626a0b94ac26d4511747cc314e0c623d4f0a74ece517d11b28291823eb895748cca93b2bea28a295f2942bea2a9a22e9a86197217108f3049b54cd7494266409490a3a362e45a4914d44d44d4d95447286189b25635d4d0e527435c245514f51112b28a524ad845c5595313eb4869a1e0dabe89595b30d3111b2fa5153b01cc9128e23c2044ac6312a23cab30c29255a62262a9853c9b14e0d643cbf07709b30c5f8ab4ac4f972ac85254f2da4f452457d2515604dabe2acb94ac2fd535642fc618a74ec58ca382ad7d4ac87a62888a78b495f5144985a54520457d471512624e9110872be5c81b4af898a8ab8afa6b845cab9ae54c0fe5f86994e5c88b97f1492366b85f97228a51d2b30c53cab4d515)
(br 85
(k 9 16 0x4651f08bafe5f94f0cd0a490e358669b295827cb19962e423ca3a9e2425686584ea4a728b38ad2fc30c3950912133433460a8e10e5ca56a08a686c851d154d4a092121261860a9e2129d84853d12b45421c8ba4a27e8f85f94e6681fd2524243421a3592110d3653512129c53c4fa2a5c91a1190a3ab258419d194ac2b51f30c13a3589b2ce8a8b491932d4717e2320fe9a94e28e8f88fa2e668ac92b2e44ac8f96705844d9964ad4711929ccd0cd2d417f15d2b2e4a78bf4342fc5152b23e256514514cb27a25e4aca784099a72ab223e3354d4249909292129c39420d2528e658ad10d0834944f5212fc32c2442a2929064d44f53158c534ad0a08732b52147c564515511475040cea089743459ca284188755ca88a2a8225d251474d425d310b495f534b3a429594a0cd29e27cb504bac609d53ce51091ca4cc1caa7a5e59c5653129c13a988ce20c48c1caa795f27e25d2f27c58c59cc329e4c54732c4d44189f2e459c4397e10e18621c4b82122b93e21c409723584b8c317c2744b93612e10e53c98a8e0feb39961025f8b383656730c658970c351c674ad11)
(k 8 16 0x4244853546c13e285352425c84ac9f1462850d12b13522e4f93524545464aa94926212a5150922a56855509276518518608d922a5cab215a509021ca4844690d16a23ea2a9a146232568204488a096a23e9aa322845fa8a040945504ad12b28d0915b23e4d48a8a146c28a12b1ac4dab226aada2a47c2ca72923504b914717e5042d4a29ae59ca68a88a15dc1722d46c8bf4ac51d230b51b22451f5650d26446c2828da4a47c9589289da369884095f0d714d4ad2112147c4ac951ca4f428e90a624d5450a293d2aa1729589ea364c895abe4ec4c48f95945ca6a120af92212b57d5115f484511471122565f8c628a25628ea08bf08535c7f1224c82651f1ae26c93434a508d90d59cad9470b38972e459d0d28e172aba5617e478b084c96110e4b91b0b514a5f99612b1f4ab89913e0fa5c89317e16ab38a135d11)))))
(br 132
(br 94
(br 162
(k 9 16 0x811066b8b885590220c7d0559125285290e1ae21ca493d2620ca0ca52a4228214e9d93d262a99262422e42948113e224508394328ee294484a48c62424f9262623129eaa60e62e4408a14ac0a51dd212920ee1069095214a47454a7e14a958b296b0e55f4499422422249f32c4fc398b714a112318932ac97072aa25842053128224a2a2a4ae214a1968994159c07724c72a262264186591e29455a421561022ad6316b50c89a560a50a51452115a2544c9310ad14a4084ca9209f28e2889712a264254a1902958172a89322ac6130c7f089045095912328955a45946c92b112a9832a7a6082a2918c216148c27e30aa22942845d5944ad1d12b161474908b2a925a44857d0d70aa0aa30a624085f50f151394204d70559ae2dd2b151256ca81ae40ac24851d1445f4cc9211631654ac72b2218221e4ad7d102a4890a3a13e48c2d68eb2a44c48d2b58447c98a9a348226afa424ec8f89891f27aa984f51d226ab93f030aa2364a9a562a623e9f83046bad227ebe8c8aae43d2b595890959612dc23e41ace126a788f12b27e5f80e6b18ad1725b85c93e8988f92b35c16344d2323eaba820971949f15629c1ae728ab14e289120a24a87295a2464c84495212a2ca54a6207d5946c89530422429ce52057122c2b9563088f1861543994214260822c478fa4f4439522b42845494a0c20c26c92a03b84923651ca5224558ad0c207354c1cc558c22dc95152a086083288f9564481823eaca11e629522b42242892ab885ac918ee2d64f8ab0508ce5285708351c292b29710c55f4484a529c104308c121c2ce142958e60a2899430988e65396e3486185c4b0aca8e85851d18450c878ae10f1840872a4a55948311312350c9dabe0a72ca5a51d11d2ac50d5f10f11f4848322431a4c4615242941dc5b9121f44985592a23cd9204bb)
(k 9 15 0x1462563cafa284a5095a5051154368a08690a5ac25046085494a3282ad2b14e256658d75f41fc555d4152988b71e44388f11a2944c97211e1b42e4a3176a0854a4262854c8d8f21843688d0a5265111431a55307f2e44f4ab0890812b55b29e089106408b944c22447c9888105544cad28e29e8791e27e484cb13107d2a4518811315d42b68f843d1f262478a988f44c2eccb29428e8f8a519635cab07f2e4650a4919694c6898a2e32a9088786c93e35c23c20c91a3e50c2b4d72ec44aa62465d45d52127e262a9ade11f18453c2b51f364449192ac955345249e820c8f85bd751852e52b504242ba8a9a829e812b28654a821524ad2113d1e575584585652943044485d451d495842ac204bb0635d541079224b28c24a8b48b8a920b963490ac22362e454a8262a3a2fa1215f450b426244081e4a4afa88848553534b8846d491850fa4ad5327a2e5690a192b54c8d97154452436418d2b1522565447d0654844aca52ac051c81185814ac1e51113d2229097228e4846ca360a35944ad510ad9469e8479562564f4d754d75050a7a08d4f51126231454d711532246d4942ca50c899191124089392f12150d4d1414f42ec5384f48b23c16c2046b92b22c8304090e0a63e94610e35c47926a9820c47a8229ab089faa25241fc87aca4956f13d06b12e1063fa5612e28c3f91732c5049784484197625d3d1526b88e91924a24a4094e5589e941056c830ab30d3d24650c7f0448a14f46d09312322d0f052865a2e2fa499434f44f541292908918812e292a36030902504618538832dc2dc6b246458a09430810c26192514d544186a4861a82b28618a516e9e8fe0fe102539561424f40fe4ca824949084844d204a32e4e5))
(br 97
(k 9 13 0x3c9b25149889393627655c5551144c19c2ac9724e65888865a3a5044eca54eca532c888529b22b450aaa0ad5042644089e95a8e84a94aa284594717651d5923a5bc952ae22a51445a7e12e22ca52ac474444812ca18a4c83b94a2c24c5152a22fa92955444204a527c0ca154810c5525412e52b16108f24ca28c69472aa35d6f05c94a254a2a8628a25628ab394a23424ca194955446d3d5045bc234aaa9a51462ae209518aa48cb052961204a28b915f4ed43089081276a28b915695a3a04d23627a478ab29424caa94212a6284089297e5ca2290827a524ab8cb55455565504ac84855513231611e20561254134b08931b2156448555214f4a553423d1513b13b46c559190cb4f41413643b9029586c8a52e415652a3e8ea2e23647c2048fa8a1125952b0449024d8204204950a322561334328958a5196558c504493d2b627e8994a27c518ab23c2aca085154115615623c9126451428a8fa9a4ec81141047a9a8f94a5688e83ba7650427a52aca0eea494314503ba46a681324f47f295650a54751f2e4e5)
(br 103
(k 8 15 0x9b09b152a28cd1652e455cad11a4f42742e4a911a244669022b46524a152234e5534066acaa092522a408c55642b4a28534652e48a89198a0628d94ad4114115347ce52dc16e16e4088f3942a4c5564990a911f4ac8b8479ca55c4ad3b0ab1672eccb08ba76364ab8830a908f39434c55a2e8f8989360a92ec4f8899ca65a9a27a1452ac2c89f4ac32d170972a440840917535591211592a52509113e1890cb4c4a91452052b095a628b8408ab1412ec2ed1b39565294172a4820cab1455242926c9729589092b4ec2e56715317217122c54a8a8f82acd915353ca49360972946284b95229e8d9968e89289e852a5625692892a9213262895a7e4589588993624e4acbb14e2ac1729598a14229a494a518a9093e0a52ac8d85b93a23625628c9d2ec23cc539511)
(k 9 16 0x98a2e24a4594509928a1169d89d8b223a26426545222b886ca2e1125146d4ac29414a44a822844743148d05108328a458872942951754d2112b0a50e52b454a8217e9f8a112b304988528e523a909165d8a66b8bb17c2b4a708720c4846b8ee1ae3651314122647c8a9252241dc5c41ccd322420c8b02fa7621cbb4ac50c9392526210e9586b9324daa613624c8f8d92628b88a88e834d1d4ec5a5450871328aa5610e23a9da4206ca424ed4316544c6ba9a12a5942fca522a365170832861426b919395612041328b8315170d227e4ca82136528a689b09b132a08a539429a494b0955395111110bf48c898a509917e21ca309d9161ae4c9171cc5d8a794114a4da564e8728548959ca1b2a6862a2e1c44c94a04d9021448ba9a2648d13b08b94a6c89d8a69b246844d3b2641329e8a510214aa6852a8a8fa821b214e14695a7645c50452a3e2562769094d22e468b093b2651d13b14a07d21c9da422645349084da564fa225c88e93114948c4fc4fc4f51d5142352514a5486b854a7e494529160cd2469f8bb25405b2a53f1aea988a822d450832764088d5042049d8c655c2ec8105bac69fa8a1822e454a4a1ae2ec9fa2a8e84588aa7e2ec1166b89718d1104191632ca508a9761ae8e86c99a27e6592a95846844a3a2a64c49594a0932a465a7a1722c253d1d1412949ea8a12a1aea6a221422345349f12b20452a4a90827ea4a3a19a2dc9517514147c2fd592c256c9093129424c34ca54f4292ac93d455170d70d70d7444bb08e92124c4092b2222844f4a527e6685097213211e4f92b25e28a2445389d18c20c275234fc12e9593f2942244ec9345ccb394ab))))
(br 97
(br 144
(k 9 16 0x2865e93315528e9e8c9123192286292ab84faa24f5292662aa9fada0a39ae1ae99aee8880555b4790a12d45dc9535d4d1672462aa9995b5045442b62944a49335c64ada0bd5b55528e9a83e86c90207710a528bf0a524d41027ea69b2528d22ae11650827d2314a08b48c22ca52ec50cad1a48f84f9261ae27c958cf23e40a5223e50c6b9474d441b0e9591f286458ad9552ce51d1b11b4f451c9ea7e31a16746cbb2565549fa52047a7a259413041ae4ac8b27ea68a3a6a5ea8a045a9a50529055d434a49993f55429440a8a13f554a29412522829191e094902a28a5222324b9088a522e53544c167292bea8a5044a53d14125213e514a519aaa834d675345256114d2925150d0a30bd2b45297e29a29a1825e9292ec4189593f27c53535094a8a4d4d71923ea4e172172518314b90b928d670871671dc5e95a27e3049f06089f2ec324b909f23428a4a89f2b4254971871a6518921360ee6c8791260924f86c92e1022148d9ae10210a5e89faaea289529410a9f91113f364cd09f09510d27cbd1822361ae948429022540ae44849102a294a17a10e4087714946cad0bd1411dc2daab94d364205492225c91627e57c2f5470cd09f214458c155c455492ad1d)
(k 9 19 0xcd534292a28c14a49a8514954648b82f4a0a8a3645143baa20bd514c1155334534949191455042555116528a554a10830ee91ac6868ac8558b1182535291295244a53d2a209f204d91625ca52be84ed2b2f2525690c12525e84a4bd4f5450815540951b28e8b497aa288e9822d65a9515042c447435982554a09612a29a85a89d8a397a4f5452c228a9485fd291454d49f4642544f8489555442eaa69b22765a89e95523a5ea2223a5442ac304bd29a57d451452a25a88e9350ab47c595293344ac584bd2b22b28891f0853022d5293650d4fc26ab09550ba99a3642f69f93b2be55cb3a8a8e88f060a8a11d5153f0aaaa29aa522aa155155245111694cd51292142a28c11452f44ccaa8b4a7e29a475453650d49c3046c88c88ea8a2d4a8a6a1b22cea28a2a9210a305191352d4bd08f87751448860a9218250821445897142a297a28a304931513342f4b511d3650d13f11d514aa8608a296aa48a2a6a94a362ae4fcad93b13f2aca18930cf2c257c9d89d8a12ac2ac9da22958604a296516552529060a522e51d1295448885f529222b088c956142276544559451f4ac8b0a8624c2b29f8545874eca1a529a85554515628a2c255afa276524aaa22064a92af87312e20cb904b99b55c4eca2b0e1069f89d9562ca584284c0a925455f4a52b27c5549e855d612928e93b0a12769a8409650a1902be840aaa4d52945c4ac649330a12ca0d9594ac98114640955266142a49514a4149176b494224d3543515))
(br 103
(k 9 16 0x5e85893b17a8e91f0a543439488888a6a4343346c8a294f435690d928a94853d4514f15666a469989986690657c19a7291d48c3344642c51d394ab55c48c48d330ad1628c92954411f5145052326a102889caa58a4858495a22222a49415349e8a48d35142ec24454972205350ad54c365290aca8a28aa68b484194a5153312b4d50d49c51452455a46295452768e8a2a660e55253d13b05ea1aa28a91b2a082965ea3a9a9510bb22e5449aa522768ca360d32946494d13e2b49a84f4e503948d94348ca51a65d808748c6994a5d8a0956958408ab9532949b5143144acb90529a65449a976081294e513532527064a7a4a44194d0c92521929e95a26a4f92b13512b4a5453340c94d45da22604509451b28985185194322c2948709b17622c13641a8617a5182e4531061dd2355c23642857d2351472a9217d2962a6a0839a464591b0b95d4d906c97288a3a9084744097214216c2925c9064ecc90b92769a9110b91a65382ecd32c426a509110a34ecab01b2a195729e94b0e1431025c90628a9a85091134c4d4ab1574f416c55a76be83953b46423a255431ca53c252a1a425444ad271574f4a28728be8e52ed3b1491565150d57d15)
(br 100
(k 8 18 0x8e8498908408fe9489491e4341e4b911d52c9b27626627cc12a22748a92613629813e49a522645e92e05b24c24c9718c27c45c90936359ae0c513b1295449327c730b91622f47b01ccad0ad2e44e93e2f42f45c92e418172afa4212672893a1a4d4948bd2765388b90d17a5f813e2e440a561ca9aa2a26a93831840a529089092a050b028a85ca4286823c50c59d4f2e429513484bd28c45429e2928e902252898a54849d81b4489720b957d21095a2a4e84d8730608b640a522a29193e23624210a18d1d2e452820d8326617291a4e03f4fd130a30b916c46c5cabe9d9ca11139428515434474484a52f4bb0ac9494549a88699a25245447d35484474485510999ae2a69d89a951335152542449593513f2522144e8e64842743f90628c9193e17514f295212f429c4786b08f0ce1fca989184628c49a9e0fa27e444cd17c26627c6314624d3b0a12922a68e88ea2224c9b394ab)
(br 94
(k 9 18 0x13513e28a948478930e527cbb0ca538ae14e409162544c89708b2c40ca909291624449f0539164988692928d1d1612844d414e8d85497e28c4fa3a23a94894a229d828a9da3629e9093f2465587285d84590228c28c938bf106478a0926908479214448d89f822d5505d8fa93a426042fc89a8a948395194ec5584983148b0a75d46093f062a42948e52041ac11cbb14e1165f88351448424c299162a41ac448a71067295611648c51a4e2a60538a617ea1a4626a55916286b3848ca712a11c498ab2ec41a361762ac54d3522244c46c931469da3a4383642ce8688b51454c20c519b21c45aa52a08a110d252b089f9752668889d9412224d45053d39422c318931060bf2524985d8a713e14e458e548c22c835142ec2865d88f08b29c50a4611e1dc9353c15322c4390627c5fa4e0811fc4a894a4e394a30458bb4a44a4c7a8a2aa47a2612629c418498568449ca2ed2325620d452ad212943046c827c10ebe8ad484528ca2522ba8a2428684390246c49c8991e0632a4bf022c4f8a91ca305451429084b8e52045050d081097514868a14cc2944f91e49823a1529092946c2a88e945214224b554c22c549262522ceba9214cc09ea4244aa623a4d49312148c99850a227295612726a4088f2322c21caa289308f20c204a2916908a196312751449a522c68682d8a14cc20c59d432668d815f4a54526a4cca3b4626a898c0a8624221d2b48c18c4192b116559766b8505272d204b1e44fa4213d18a909ca0e51533649f06329c25623a29aa65f8242538c6135474530d935c4d4b297e13e86a8604fa3a908e50a1853484a748c09727d2144c2265684a4d947450ce525649ca322c28417e3f89393e14630818d2111d1ca2594e0d73645722c830ad15211b1fc85030a422c4e52acb9)
(k 9 16 0x119256163364b924e2fa95a8a5549e89d9524d53f22e39427e60860a360bf17626d2b13e0f6548628d31dc5249351409319495a8a172529b214927e5c85d8d30ee5241dc53a76a289d92629234d1b3951d06ca5613e5a9350d324e7282ece51724a5334444ac44c44cbb2a6af8a312e4d449824cc51462be5d8c1394524514bb26a24c95047549394d303b8a126c9d89345c24c9d97e8a82d4564851354544ac2ec2052b5242049f4a44d4588812421829494221a26a90a3e1ca9d9112e4126428a31222564fc8b12324254829d5313d48c48c8b95324c59c18c53aa61ca918a9872a4645a9247cc106714e1cc3588a97e2ec51a761612e44ac2e45d8b114c4986b5241cd1f121444d34741ca3f88e8e52425d91108fa8a544bf16a4eca512b12323a4ace51452ce8d88691154428a8d9512fc184428459520c24a8bf0bf0bf214ad4842ec6989d4544544ac9513e126549622224ec5496a0e606990e958548c65d89f1165c9ae23e2342849906b92b28448c9f4a42044f8992142425091f0a1434a512114753c4555944445427e42872a7a538518d647d1d0548d645ca991d12b1cc51828c9f4a53b334ab))))))))
(br 114
(br 128
(br 97
(br 96
(k 8 12 0x1762ac5b859545525334644f5035649925a15616e4c8ad1a429a1c69eab23a84c8524ad0992d4e309931c59c59ccb17655a6a11a1264d89a9561561d4891452b4514224b50fa25e5593213e16e4d8499452564d4ad0392ac694a42240ba0ca44a92112948d20d62ae479261ae8188d92947c5b4348328f24a424cb691214938d4d25696894a6a5885249a90661c9680fa95936878254b138c26c9709387d38c5448314726cab0ab0969362d55b23e44d4b0ab1652544d49146511)
(br 88
(k 8 15 0xa383496e38d6914d0ab4b499093896515490a68d25293623c9e8b493d4b4aa84c93d5149583289691e515490d72ac5245248b0f2718ba29a29a25a88ad21035353d2824d423c71895a2240d590488ca27a4b4a291e2745585589991eac83b9c64cb2205b95a2944788e1265249b4a4292252959131ac4acc52aa0d2222939412662229491e077514d75ec5144449a9591e45b44ad2d27a27aac9110774d49911f2229496a1564841752d05245249db3a2eab22645d5695145249d92b08f12418c6509711671855d5923ea2a9a0d247c528934a489)
(br 72
(k 8 15 0x534424ad1194d4534568d208f8ba1742c9961d43bab20c6a38a293b2b24989988ca8a31d352d4a688186323eb5a820c69a8c7047a064589a8ee0ee4989aa2656821c9d28c990558691328685193353446446495895a1e4c9512d49d85aaaa13a19655a6a88897824c9d9032645341756922423cc08d20e30c75556511e84a7a2562d24bd4d43432c4ece311e12b5150d13d08332d275644f456909084996938a19094ac50c848ad4ec1c6389272561dc5908f14620c99504504958b4a1a8f844c979321c63489d8f228295a221062ac2b4c74d4a5)
(k 9 21 0x498bb1560ab11e50c8f8772b44e91a1d42543c8256aca120a29e8ba1564ed2125a06391b4f4aa9511748692162431cad12d23e1614842ac33a56b488fa1a25640d3d13324240ca291f21ab6865ab218e8485f53d25a256a2aaea682083f8792b45192b4a4a504f54927644c4bd0908b212a295a06923e5b81943695a49a5208f91e38c0ba3b98e12a5b84792612617496916568970692754107727a0e313a21c4504e90e3687191611663811cc71dcad4d41fc1a4c712e1e42dd290cb22640c9d27c605110e356440c0fd2b05710e21e9490d12e65899a2621a4d87718e5181a4889c620c2745199626c6b88f2ac104a8835cc71c62ad350c744494894899a2204f43c4b88732c31c7712949c4350356410e4bc5e5134d44d5a11352264bd950358c20ce1fc35ad6256368a18c64f438d1311e2256512d0b395a25e71a6a4f57116526a2a22c8368baac86581b56518e164279260c69ea52a296a21e1d42d82d9061c609391f11c6131c44c2124a93d514251dc20649c8daca9e8818d226a498ba4448f84ac8f8ee25e47c9310d40c17430a224a857d5708310d57c93222898fe28a1fc1fd1311331c31d2f19c51420c8d9294f44f48f0fa4bc9708498e2aca30564c092d4f45d0670971841dc7f44c4484d9465a83e93a22647c9584707717c24c7d03f8fa47c6b8c727a9488f8cb46c22cad12b26c1272aeaaa7a52c888aaa6a7184186327479294990690a325225a26c8f8ab9266384f93a0ee4782ba565282584e94a46820d8917427450c22ce307731c4b49aa3e0b7274168d65683c9412520f2258b727c2746392928c2dc94a2216e2de22621d454d4949112d42a2128968c2047a7a27a4bd411fc5188d92f25c28c4b4a0a7a5aaca08213c24c3fa7a28d290a1a7a38c9689698e3c8ab886aa28889493a0cb4f455ce34d4a526471))))
(br 103
(k 9 17 0x4d41569a8489c634c9908f92212271962196564b5a5228a4d4ac8fa25a5b85a92f0f225458a2208f514154ac9454a42444c88b1527185d98e0ba27e888b746c26ab195308f16e7195a43a4e1192525a88d04b90e4c8949522ce50c4888f23e56896896a22588264948a30a938c8718e16a3e83e9769aa2605bb12504b0811e2e8b71a4ad08f4f462a522d631c31cad04396527aa096e4c82e8b713211e2642648fa5256850ab2a6a120ad16b2a5292222421360a1484969c625a9485091f46d6b1295041424ed4d5644a4284e34444a4ab2c4234588a707926c4196e6692f2269e847a7ab2a4e47c868afa5a25aa08638b753428d35127112838939132640fe4482e8fa1c4588994a42841e4e312707944ca298e21a4b4890e34241122b853abe112418b14a424eac9292be1125a909106478aa18e05096e718a91452b25aa5647c4792f12b0a32649a9561369089d91f0b720c538419969485091f2c4971430792120fe50d291435e4e309f14331ca10238d25591f1091324a48f2b450c4444594527621e969c61c650c38ca12224d8a1aa61c681823c4b96a658af9760c626cab46ca5)
(br 91
(k 8 14 0xe32662821c64c9290e314120caa90f55c2aa4c8a8ab20fa5552944420c6984ca5638d2d23e21a31c20c968ab1427191f29527050aca0c7594990c714208d24cd155c29a5288da8228a2a52913a8fa12099043932849a607b38ca51824cc21cc54ec4694e2ca3e82b8a52145688492a03ba8246824ccfa9a5151f235292a41ac4ac8308308311a49a3e348429361c4234948a51e4544a694508556425c5384993610a4f847c692a5293042224d93d23e55412632a5a136a289d2c4cd05589924c4341f44295655d3328612924c484ab08ec382789309345c24d530f613245a1e11b09f4a4a298229429443849932234a90a92ac2369e9212848313313d14146c991420654b42764ea82588a793d09946535054a3e23e538b14a42c51134cd7)
(k 9 18 0x344334930cb05d334a90a903343354532c638ad1757d1a42345aab20d6334256a28832ca12738c871365645d126608498cd2b22b460850859ccb142908d635ccd12226c35d092342b2948609263aa9a0931365488516a2b41ae658ad234164668979ae43468922a08304508ea0a118248487056a4e4891a9a813d32d591424b421427a489964b4348ba4a44ed351351f52712f12f51c639ae06b35c93035926174aca124c84892d132159304304691961223045a8c721c5652914b2646ba4e0638d121c4a92d49c9b0d74ec4fc1a44343ea522d29698214d11a949a221a1335346924430519335110548ba12126c83848493222284d709b4cc958a331c334ad16703aa3620cd711b0c62142b87b4bc1065499a1523344892e2d2264448538894bc4bc164cd565470891590f6488c709e4389988348425a3e94610e56996044a366b97652826c4a421c94959344a294e136608968478d2444509562224d49109993613e4383a91e22cc50d31365da4e0a293e96838c94a6a4389d11e1822be5d9261a64889f8871290c123d2d2b22444ba22898a292124e99a66478889760c63d8a726a25c27c934a4444d316b03a94b0c64d89723c4a4bb08934d5306322252c4b90311134d1b051d2d26c3d9110a3a5a819351452222229489a93e2ecd30a6a8a1765152924c6509a8772ec9d11128e24c9a9566b813b2a4e30a34a4d113a528b4848589099952b896916938d3d13d5545e54508d94d19434241c890f271a5a04d9c60ee26c9d09b46ca9504169534794441a41a4e313b2255912d15255813e898aa94e14527cd724c1262eb1e0b64b41262252d29c24c870feb58959550932b49693d4ec276305452aa5355923e112528628a744529334b1))))
(br 132
(k 9 16 0x4ed2527a25e5297217295853d2513f1112852b11d4f4a08a293d282529960538a29969591f12b4fc29d3b21c10e5c8a74ac5848c90223d5129a10e9194616152c28a53a7650d250a32560a721cb38d629e25c1f48732c32d430a747d2f0d717225651ad61aea392e236658a38a129c29c5c94a08746c930b58a12a28f869a82478958cb2ad3d2f414623d4112314b4944953b16723e9785282951f23645c8f4f429c146979029597a2d648c23d592226289e865a4a4ac9d9566785e8929ae13a9582ae4e99626ca308daaa5282249e92b29422c48c44926568a347c4f49292b2ac0774ac35d411444d851840a2e8f97261829c668a347c46c50c518ab2b653ce32aa9d82a462c1f5752ac6192a2b2156a39411751552e55128c2ca718a893a2e4b09550ab504cd033ca9186b08549c62e4a28a759d2b05f5514ac2a25b52b2cea28a2ac22da585434bc0abac297897ad2156a895553c2a2a1a9615929caa84e8a794e2aca309d1220ee519c69d945494c9)
(br 136
(k 8 15 0x1960ee668ac91d0b499aa794e19625e7188f21c2ae53ce34ec4cc9b0979966182f561026559274c317d09294129abe89959c10e3e8ab84fcc359c4fccd1ad8b0be99225e3258b0aca3aa494e10e29c528671365095617a2c40875644c9562c46489a94729ccd07d28e28eb3a3a71a562566b8658ab0ee14e2d424455c6090eb38d610e53c7d2ac2ce5598614e62a3a021d2b1acab26c29c958618b559c38cc54ec30c6084d44d57d2ac26a718fa192b089d23653846ca7314cd11e17a6ba3209714756c2652b30c648c129e29c2664d84aa5625e6194f2ac136618c916a52865827e60aa249497855a5a5389692b0b6a5a5399230c3b99a35d0d)
(br 140
(k 9 17 0x1acb904a90228c28d610b94351d05190d1368e8ea097182274d723e9a82451b14b11e358478fea086693aa288b9352d486859d171268e8a58a08b390248c8713d4d4b912b12b2e4514cb5640ee26d611960974750d23e5193208b92b30c99095a8208f564a32e44ac28a1749694e45d5912648ccd13d19a0c126c0babe843ab251c6b08708759ccd4ac24c9eace53c4fc873044345a9a221a66810e40ace5c94e296172a38a394b27a608a399a718998812561028b830d7f10ea3843a4653ccb47414e53c41af204c9723e9c610e95a6a5585581f4ab3444084889193523a61830c1ac912d55914553c990d11329d8618a90ab2b42651d03b986a099a6785385ca9e23a1455ac618478b2a8a6b90e28e24453ca31653225f421d41204b959c4b42e4a31e446c21ca392215614e71a3a14546cc311728e21c6b8358e309735c91a8229cb94f406b29c439451864088f81eca2902538544a72c243972172558594a746c30c2e54523c244122478795845044889711e8d8b087926a10ea29020991ac4b83593e1e4204a72e4d714107d1412c25c81f4a73051d14151413e23d47244e352cbd01ec29c9f1c62ac8f972a581364094e2ac8f825cab38c304488224912ac5492a15627cb94741964a986086a3a38c9113a15125ca78bb83babeac84ba8e2861c64ba760c6132a894e5c82ae958ee2964d89592e47cc328c1ec8b84ac71a8e5584d8ee2566183e98228213e8b8ab2a42646092525a28a244609251434d5610ab54451460859cab28a1564e8e324486ab226a2369290d5c4a7334c9)
(k 9 16 0x618b908f0591471ad1d2ac1964c88f2f53d03a9562e458a561c64f48fa5a16915626c6b06b30c0a92049b2c42466191e06b0ea4089f2e52509b15619a7189343458461c95a864d8cb19a32d1750c71aae3584d8e35e42ac4ac19d4f65c65ace30e5e4af94f05cb2eb38ee0a933453ca35552508b883196a18772aa9a8ad92b4b428c334518ab12a718c309f1dc6588b94326d15071a3a33c244cb07730d1f047cc329e1723b94627c2e43a93613254820c7507712f25c5c93252862495106136358419725585591d3050d0264b92ea958ac84c97286832c2ae9597238c4ac5c93629c4cd67564136afa9e9285c831897aaa92a8a0a74953b0494a7434244e309592a558548ab28c1965598619e4ec5596223e16b244a30f2544589728ea92648504564a088710229d250a31624c82c525125504ab064ab29697208a912264b10ab0204ab2e525504cd14a035a7a6585656738c1624f5670ab51d2b0b150c3251f0718d60a712d26d6725655858a860772646497247c2ac38c6b25633c51d1f172438958faa482e451c7f0ce5582acc929c4986494a192294cf05c8fe1c61723591f28c256b39565884ad6727a60aa28e85042651d095a3aac8478a72e4ab11d09b2acc9434d1)))))
(br 128
(br 97
(br 99
(k 8 14 0x2b53548459c15a2954355cb7a5a2ca55c1074a4aa94290826ca11168d91109085b21aa183249088e59c52a5e4ac435474b58705baaa2cea494749ca694214ab392d1b250a6a26ca485293224e4e89a93e1474b425a509454d44a49691d524ad0a495a9083a81dd272644b49f0751324996aa58a382852b42412a849572949a94b01d4c155d211292425a92e28a0a1594c92aa03a9266089512e275350ad26a3644e9322964f84c96a1425949a84aa5a5284b4954450f)
(k 9 17 0x5445146c9822d43b8305651b21cc2325896a9682b83190e24e4589743c16a9687910f27455c8792f3649f10f0874d4ba81cd675142dca3a5a04715696888949142938a397e14a4b825c19ca125a33c43ace28a93a1e14a2c411c438572842854955c8b1090a54b4774f43e8a129229a25a9a93d55ca3893a8a2ac28451d674245f8b392e2aea184b8a6ace49c508888a121d0f2552b04f9160558ba324aa91650851c498a122c6a95a1471422384992e21cb112b292564a697520e49c5f8d516e3b83c91d2d44b4a68b705ba5a1dcc91454d44b4930968ea234a69b224e51d3b03988b2841dc4b9621165684b93e12e5aaae2aa4b51d2552104ecab9352d46c9322425089a8baa422448d9620a2a124bc3f87916a26a6cb3252825c7909714a848275451092950f12b0b5484a39062425593e192286252ab92635424d352aa126b28a512726a5245f8ee2ae1aa3254512143cb486a94d26aa4890aaa19a4d56514a50850895956294d922c2d2508485090aaa424d545050906554b494149c24c9aa1eab81a45d0773244241e484a7a50935126a48424ab084a4e514608b614d61c475094841923989346d3b0a51212ac5a9b24aa2e0b74bc2dc558c3847895305474b4294504b50772dc4ba360b52fc5149519a8b83048f0fe26c4e84d4772522945084c9b24b4b50334a52844e91609d254b709498212a8b8255491b251c2551118c2552d1474ac334908a122cab49d0d))
(br 91
(k 9 16 0x4349f81dd0d5d44192112127c1f42aa4a92913286894a4216a55d1718e12a1a43447d1355642a42a4969a2aa89a8955144d4c721d27090a8e4852d1213653f0790b631d530c713c4347713d45c2424193e2ca0b696896a864a893868a5a1b29087712d24e6390e27e0ee6389f2564ec27a4da2e398192a292a111254968d130451860ab21825884a9590952c4b504a8f225a608b510a53caaa42182344564b5146264d91f51d0554b3a5e10e95b0e474434a290634c10e688a91a616534d4526225a2624184c8d35147d17e9384a84a9423641cc4e8358a28e62d4d30a120c5f8ee09911a398398b520c9f13b0e655c9708324c4b427c832621068e89726d3f04d9b20c92524f55710a4b8a108e92e1cd3b0d091d4ecd30b109534c4da5a2fc2a45aca11291822e29f95929a2aa468d555c498549b20a14fc9384394d1b2ab86c93614d28454a623b90690a260989522248daca13e9d90a55d4513a27655cb5068a7e2544faa21a24d4d903c96a169252429572a42d55113a1064d4638ab3652708912a16751c9895230e224c713e1122a4d11272264ec16cc70832a44f9b29694a13d28a9d8a125a2945543b8930fe28a5082747755c6ca2e22e0b64b8d94fc276474aa92d25456a4222e04692e908509a6275450ea1a60d24b92a2949f0959320d244cc914d1575049692a2ae4eca52a42842849912126c15a448a513a27a4c87b11c3649595712b14a5092e12d55c498a1254c713d12924c554d90c6a3a9d8254c90952952d34509)
(br 106
(k 8 15 0x559a2498971363c85894e0b1324950b12844843e90a1360da22c87142568819222742541e49b14aa8824e4a95628d091510aaa124bd030874d45551721a11b11e10ab293145c4254926a0a5244558ad13a4250351421d212fc3443447d13609152490a1a1a252827e68a3a0ee9384da42a889a93d24226c48a060da0ba294498ee206959350b1485452d44745590911d12140c26d2722c0fa81a6a4c41712525389922c22c849272ac2224592e95855859d1d11e8188197e8b84bc9094e2d240c5f9212ac89a1a13b244899270a713a849a204887d10e8e92729c435111360d34748989b2364988e88f21a5f92a0ab49c8989b284c1)
(br 103
(k 9 19 0x66853432c9f2929495a475450ea25428a335295ac4c8ba10d15215a96851a121e4cb294345590a94d48884b80e62963fa8a8493e3443441e49f21448427c8507325ccd07511319a23d4526a3685189710a19a2146b06923c95046d6521a669270b099a2125689908b0c64a92709744d4503e9962848681a4954b49b12720e09b52d132146244b9650974a428a95a620971c43ba820b643d2d29444d352a40ea4d89514a14a4286d03894a14a428952a42544b52f1f45844b48513f12e1ac950ad1d4254458a910a5299a559920ea10a5943c9092949a8a58852544889914b192324baaca19225589189262a6a5a14aa082952d12e9488d9324d4a902544299a648878a58b61cca523a28a4ca061162425145b26a24e0d6a595225a8485492eab812a648992a54914b24e4d4a493112288815ca509b27c3a8871325088e84b88f09527c1362d90f08e89f26d4b2141fd093241a48704d8cd3249090929a3a8509320f22444b5091a25283c9214d4ad31c4ec21e549490da9688890314a2a4cd0939524a86691d4841369088b12105d1922286d33423a2e9220d6155590349224b4a50262baae22e8a510717d17452d6b53432cba992264a951452c9683ca4e28a4851314a9a9621322521062144b87919a8e89917427c1f51d12c0cb10aaca3a2b24c9220ea12a588994d413f2ea1e4595641f44787725a214a91412241c442a5212e46c99294b5)
(br 100
(br 102
(k 8 16 0x31c1265694e2341c45696213a234bf0a130426c9f0d25687118232ab083687d4ec8b95220645c5853f2ac08a9684997e11d2b5210ad28c60827c630da22cab214aa8162908a7554242aaa5a5d4550a712d2e256824e51d2d22d2b22e2ea1142c95540c17eaa8c11622ac2b455a5a908ea15509d2224847529c1d4ab1822a450a1a10316415c959292a4614474a0929514aba7e23a0ba54a2e22e25a4a4a90ea638969111062fc22cab1295841ec474790d41d4559460932ae548e28694a0499825388897e2b40b22ea8697e14e4b45712b304568ea0a527e538bf12e9d824cbf45c45c1ad3b27c16449d0d0938734b459ca187d2aa9d887a225383d94a07e4d85395a06a4f8c613d23a4b4bb8ae49c25a2b91727e869070908ad22ca713f21a4849709d8c626c9f2ac95)
(k 9 17 0x952ac2549708527c6385889f89da5a2ac9514f2521829d8ab484a702149693e568c709313f25cc112d28c13e20c3d95222e26a4f92e25a0c65498e2c47d44c24253896956274274b1152938588a28c60ab9524354545c2149910d1d44a8639211ec1b24a87510a558b281522e8a490a9789488552c30442a422c54503d90aaa8aa8aa2ea434908ea9886393d0c720e9684c8a593e9f93125e13e8b831a4e898206429562261acad1462c429d550ad10a13d25a539824aa3a4d82fc6089486d2765683481cd2127a2426395a18e608bf08f2ac4551413e548a71563e82b4a70c61a4a71422fc5183e83ea8e55aca1561881dc6318e14e348ba9562e84747d1214f4aaa9e15a2ac9f01f4a718c4c92722e2ac3593618e28c284264a73047325425414b4b4950c71369e94e2ca5583994627a0c70e696aea568ea8485f8990cc8b22ac850994d44a8264971634c425e9f8e225eb08aaa3628e46d3b11b2ca4295210a236c290d12a13145c28a9f9574a432c98a4e0e217e42a360e29d9522c23c9115a411d2145926a0a0a2ea293d0cb4d455c65a4e54aea332275510638f624e2b893a522a4254c192918c2b5451294742a44e95632a98827d1d0ab41d3b4b425445c25a3c92a5f84acbf2524ec28263895265850c7079254ad03095a28cd109506128cab12b1554c4554a2a5212e9d8989474b4a942428c254285350954bcab13e31c2a517025d3531c4f83188f254ad364a5))
(k 9 18 0x42903244969491362246c92913b25249ca51320a55646c81ac5c5313645095a1422d454a52234cd0a54d42a44c92904690a11610e4b429d212151d081a624b497843a421a2948ea2124c84c96a4982920d64c4a95144849690a948939321d41b24b57519a51440c7d03e916429310854351d0912065a8ba0969a229e9490e4c53530414b25e4b48543407d18c4790a0c623c7540c1d4d115125a9aa22069474889351321634ac4bd3f06310e2d218ccd51d030a3a068b85348d121212498a0a8e2122829393f1474b44fc9392d4a4a509314a4c84b93d4d4a9097a7e4244fd1d12f12b13a52aa21b208f4f56949c90814ea394a9686687d08f294b50a514149d353444bc9f8baa4202e99a26c8d51496896a221b29a93e6585d46512a0d9282a399a08b10d24d1d1522549108198212a4884aa12ac848a224d442449c969521528b854a06528498950d922c5485494a4397e206136a4a3a25cb51168189083ea069a8a492d51429c4d84c8fa23c9530424c771271a644ca914a28a0da9d893a9212240c4aa3a12a9691309511614a5492d06b40c872225f88989d9224f84e8a296a28205d2d53129a44c5345a92254854a5615244c3e91d10e908aa84d91323aa293e0a91261ec43a2e27ca51450a527c27d210968fa54a6a29215645cb526a13e5288713528a0da908a503d94e5a88b8ee27d1d40ccb0a924e2928e849d751e44e84a935095043a6a51a3a0a32f24a5352ae89a5a10f4b4a508e894a5a3e851d75052c7917438a3a4d838975294b534427a368a09a220628e29a2343b8ba1124987104b304a917515a3689093128213e2fa54a520ad4a43bae214d182b889683e99654ad222827d075654505d04925a2a8969214a44b479152aa8515192aa4b45049e92d62411724c790932a44888912eba8712d43451108706a1369884488e284538970a1614a5334b1))))))
(br 132
(k 9 18 0x25647c4b531051a62aa92114b29e928ea1252fc4948d14628614b18d452a451c75125304554a185fa8a47c8a9252b42fc4f98ab885f89711923a18ea0859cbf51453d474ac9906384761c11cd38a7aee126555471752324947b05954724d9b29c126484a30c607b28c79062a9eac8554b48c64a92e2b21dc28c358908eec394706315a2ae18ca728e2393f27c4c4a295529e06753d2552c1a70675dd4f09759c6314629e4997e9d850ca395318c2424d87715a1cc5b0fe2624b89313120c4842e5192624f85a53f2865fa2e2762769e9192925340ad5fd3b494a089da962629e92b11e1928c83ea3ab288c92a5144aca551c47492aee13d4740faab8a128e958a2a629f8b488e95931614a98a5623a535210295314ec47a4a13b11e9293152c28e989575054f14707517523c9fa824941023a8cd196a684b4d112e8e89299212e594a995709590e25d4108705732466a8e28abb94a8f821d1f0bf58c525211634b42e42ca8f982325530a51924fd311314ed172ac4941025c84095aa088f88f95749445c9295a52815a9e94d47c990cd0ad29454cc718a2e51d14109155c96855cb952d11059d4f18a4b88e95929c8f8b598e0a91692ad590971562945495918a2b57d55d2b0a2a3e52cab95b13f25a1cd191312ae9d898a9e23a5449894125a2d6a2a5614b4c43453b494c933c2ac54843a5a50c2ac51cb3a3e4eca309697232456a422422ac53c87025d4f2ae5c84095a2766494692855a7e0ae21c0e6ab95910e4b89f95610e23e558438ab182baa8e146b386299e9584ac8727e2acbb91713f4ec5a44c86714518749487056ae224a9d9215554f2fcd5)
(br 142
(br 88
(k 9 16 0x4c415636467296b38b399e04c4931dc55aee5f89f0a6a324c4608a50a53645a89b25c2d6238968c12d29882ea60a625147d29c22c4985593626219ea197217e9888e2546286c94a1564d92e28a135364ac85654126a90a861b24847d07d5a48703681f436982b4a62292488ba96a51452c5a531484a753c53c29e9aae226a485592a253429e98a9224aa28b194d30e5653d2a64b413e564b894e0d925aa892113e53c8712ea1a1e12d2ce5146889a99a3046c90e1a622c678a190e2ad770911260c1464488d921c244ab2fc1ac21c8b12610e558ce10e2945c8439b21b23986d06b2d49747c34c318a50b92ac2624aca18a7a9a2397f2764f830e4fa9a26412e239564d85149597929e3e8b58b489a9922e4acaea9894927a17718c4c89750ca70a789b5a4a097b21e0da4886a87926aa89450c10f2968ba9b23388f8959212245ac44a322429e868921182a183e96330e1568f94353c59c5394f0791f45d51f5ec30e43d431434649f03398225a518911a66590ea38968a695310f58d311312a66c896824c26d594fd75175292a296709fa9a514a384fa86b1a320b1b0ea195314359c9e82fcbaa8654cbd866ace988a9a3ea08a39671474c459d491452d64fd3d24a54c1569694516b4fd1f5a517)
(br 100
(k 8 15 0x25456aee3389d94605c93218c7709924c4ecab2fc2ac3b99e27c47c57067a7e4ec4fc73067a76b389b1465c8a512133c5f8ad0c12764c85fb06a78528a78fa26cab23e4b8a193f13f2764889f99a4842d29f93b59c4fc9b07d12a15149491151262564a4943454a281b5313344ec5a53126a90a9e538929351634c4a982949347c4d93b31c514116538ab17290824d4b156b18b19222c66684acaca9e4c86691f286484a78338970bd29d315dc3042ac172b492e908988b952c528968a52a2518a8922098926538ab08e66a762624da8e24209b286908911325c8c10a4a42568a50952ac50427d432324841564fa621564d99a0892a6558669612b4504a52fd17)
(k 9 19 0x4558909e96a4b519048a32888454a2932b49210b489ea222223e93109aad29087329c4885398e2b4c109090e18e24221d4722e4f8244498a7a6a5697e0a1b0e43847d352764c5772ce14321c5052151ca33642422320f26c8a192d4844853512d444a30d929428c910bf2648714f1210b5a426c8518da2454727c2b427d2114a8b828c3987b15a428a090e2344889910f27cc70519154c426a3483a9350da454810730f642a424644551127e539721212d29094927a2b29894e2eeb398217e4d429d112e465cd904d21c3643e90d26252859c87043a96538beaee68812265a2213d484244204cd4c458d1114a5c818ca70671ac2b298a7a21a6689690e608988a310e30490867364634305752a24b43349514636421c4aa421b2528b53454712b0a89822e51929e28e9e860a920bf27a60a620832d4d10bf3653f17f2761194fd632a617d0c14f53b2b2b38a487d1634c54745c08c2b24d4d91473441d4c121d1f2ac3145042b5212a224426a4fa620a753c4ba2216a529722424486695116a256888ac9115049911525a4845a8a7a22294d133c26c438304991365c8a894621a09153d1525a0872acc144407b25c08e4b4a321cb90c12ac4f49b4842e4244c116a33c0792e55103c9590c25c8ad0ee968a7a2a2d4a3344d5)))
(br 136
(k 9 15 0xbfaae6c94f1571755452b0bd25a9e8558929651624d43aad22d2648bd0558a52440ce6896209317e6397a6c8564518bf53c1562fc914bd15028cc909b2c5474b5310b19514f44ad4129651caa92f2425fd4b3125e85ea7a4d5550438a74d50f28e28ea489295550414627c4397a10e5f89716733c1f4ab4ad4f12b06098e0e6538b393d2aa18a8c92e2fea588c9252ad570c92aa1462aa5f8ab14e95a9e2aa13e8ca8e9d8a393b13d4bd2d0d921e51c324aa96321e8a85190f18e96a625c84b44ac98a6a0754d47707d09121c98a4a58843cb1314264c705392d4ac2625399e19e87887852ca753c9692f27c4d5472e418e1dcc52945f89894f27614f4aca39251794648709f27a4bc51d2b1062442d2a3ac628e52c58d4f4c4a708c92d51c9588314f13d4bc8c90eb38b181a44d4b95f48ca5624a4f94755cab16721e0bea382baae24a4ec2fd3131c51c92a9e26a26a4eca58285155c53125a3024b51916312d0ab4c4b1a8e296ab83a851a6aa79214341f49890d494a7324cd)
(br 134
(k 7 15 0x28c51d2d0712625642649d514508d12a22a4558a30a351c282609021563a8a093e5642f43a8ab28a33a8a85385faee928559826484654753428a6494a98922131294730b881223aad2294a99560972ad4129a9893608114e558a3855a32304688a3a824c85394a0c12ac56422d2109f92d2ac60a8e2b8c71772fc27e5f92f1dc1561b5312e20ba488a113130425e9289522a1d521135264a7324cd)
(k 9 17 0xc71492ac4f8cf2b248845c55a4225e358538c12442b4790ab2fc17aa897525a519924d53109893e08713e5e82fd432344ca6a256558988a092126221e0aaa792d28cbd13227c4d44848704fa623599e4083c84ea622ac10255a8226559053c815449e94514f5649a9493545642fc51a862b24bd2104f8972a2a18b3a922ad3b1412b224a5052112525ca4a9e15754427c791490ab4eca317e2aa14ea8a5e95833c9d8ab5649f85389f18e9781d4a30971e5210c393e2acac92145c27429c810c62acbf4c4c92e427c4085ca421314d4504812ac2ac9908b85d5172c6a1860aaea093f2ea5a52f28a56ca184d8c393e2ad170ab54c5153f4c44eca293f4ac5544c460afa5a4a0a9e1311dd5102baa24c521324cd027a28c2a4bf2f44f92225a29a4b4c52ea0c5a9a1b491514b10a3a9a4544d9564d45942a448a8a3144fd1526a64a622424d48b86490222e4f82a51708529ca397a22e51cab16228213e43c489622ae10ea3858a6a26a5f8ab13529cbd135354624be84e8d52c42c490a6a22e4d43197e17eb2992a2855d3516709f2f46aa8e2ae4d459d474ac51c2057d24411211555ca3604688b10a752c5153f13f2fcc94ec25643c21ca31366a89108b10e20c4885450f25ccf0d551c43c2c487a6a51c9f0a910a28e5a89892212221c29c754ac4f9561255444884fa5a09f28d151750ab2143989f484c9564b9058d3d47c51c67a5621e2624f86c8a393247cab4d4534a185a92528a2641d44ca6a53858c3582e9361cc9f126245171590b64d44984f9a6136a588f92b29687824ca90da488ee14543c2869a93e0da928911751d4872c413e162274a8820c9f4fc45514564a89412da4a8a2aea17527c4c8baaf61cc55c539069a8a189a853a76ab89d8ee14e9fa2a0835649da4a6499a8c8a5))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x20000000000000000000000000000000c400000000000000000000000001, 0x24f2490000000000000000000000000000) :=
(br 119
(br 136
(br 138
(k 9 16 0x6b8c50fe10e45c8116213d3aca78a3ada16d12b244a30619229e921091857a565188709d12b284eb56549051a463ad7914f12b564bf0eb2565649791b17eb48b20a123a4b4314a7a8e1d68f87592b1629eab206312b2ac6996230c10695854cb524e758ac98634c8712b485491a451c958918b31d646caf0ac942618a3a4e23629e9192b35d2911711738ca388e847cc34ac5644acbf27a71aa627a0a335d2b2d653ca3a460314b94f5232621c6958d356c51c4a49aa9e0b32c5310abab29e868a5a1351e428d3d08511e4f52d2e45b4234b9079344588914e44aca98a7a46091a9e5091f51d513ad0f03985595924e69a5624c26d630315594ac8e96330c474474959561624f84f52b30c4983e8d317230c9b08724e564e354c1475648712728e90847a7a07924eac85ca7aa984f8879265892b3ad070758bf5b4588a48eb1a41472bc6909d091922578b2ac8274508b228e5249e9211a44aca4982618205490a316468a3a0349622854935c27a4acd70d752451c9b0a130c4b49e93525e7583e8b513e2f45985e9228e827d2f13d51c91850a564fd591e4304244c50ab0a492621d5f0ea588608b12f424c4d88f34421c30cab14f5645e9429c827c4797a2447b17e26c2444f9463a863011e3a8f6578a113e2b84fa5e30c28c5883a9364384783e92214721ca78ea2fc21ca32ac1ec26e5e93e26c618a790e1369784da362a22a2a38d323626eb19563f84f84f4b12f4c515302b9564ac4e5374bce32e503)
(br 143
(k 9 15 0x399721d64997a1265992631c21caf1512ac9116e0fe2ac539723453904d07f4f411e55aa216615c952bc2542ac872844e49112e71821d390872ac750ab2c4c10571561d43f8912524286b81cd792e44ac4185c8fe295290b929c504a393b26e10e2ad7b5641825b8b914e30c304ab4e435c1a650a7251c9308715624cb148421c4a5511224e812227639b4e1262dd7b13d17a4aca3a46246a585c93b256464b554414630ceb23624c9595b16e1595548e93d48c2daac94b4ed39030d5526a43861a7a24c5b89aa7690a1e0a312324c3a88d96e45c770eb0f612f4e4931393142dc9c8b51d44e517156b98305390a32d51902acbd23630c9124e4845b8c916d1222acc138d0d12109daaa48d752da5442cc2dd3f2ae5453d0950751651d12b24e48c2cd3b0a3a7a48caa92b3ad4902c97a4d45549d92b5b444c2aa489d69e82d53d276ac828c638d3156508af0932cc254c10a12dcf50bd0912c44aa3a9c82f53d13a3d4958a314a17a126aa8d316648c4e51324a2569a9421ea4f44e96294856d352b216221c55ada1ae9e89189d96216a4eceb0b14ad1d464f1)
(br 113
(br 96
(k 8 13 0x928348a3ab210e55a5a28e1471d55919290830d5549c1cd3b2bc21ceb1364bc2844789b0a12bc3e956818938aa8ab40c2a281a4a28491091043a761224e4ab40c2844d8851169697217214e14e045a4e53a9e43a8e0b349d1713d0572844e9868785fa622462e29582455128e938284c343c4ac21d270c310e87893a9e54439ad22565a45a4b746c1063c8590ea079555590752e4a484b93b1562543ea569083e88f2e22844a8538ab4ec2545597a075284b70ab11e2ce508951511f4874e4f50468854a44a4b68fa12a4a5791294c4628559221295b45b4c35450d)
(k 9 21 0x2542c42f26494a3d5352b21928c88c9021ea325490478c51561f45083c8478baa49922041f4b90b90a1564a497a434912520833d421cb90f51ec7f28c45c8b2e48688f27c5549b0b92bc2524f87a942618bf07593e23c4d8932cc30c9516e1175d42a2156685313d4a483a893aa28697a0b24c43e97231a5e48e95127a61869446d752f42f53d09f0eab89172766281d4ad95127a634bd0752e42f43d89792621cc518645d552442445f8b7053a1a558a13241465c9a2051a6a2cc478bd1e45583ca7a0874745c82f5552441b5350794f50f2c5390a10b908f5249121a4287595710e10e8781162c8f24f842843a5e13e2ac6d28c55c554ab96d26242842ad217220ca31474ac9c8564518f28794229e43c5652327412a1727590a1712150f0ab14e368c096d21e26a17e8794a4c49d32429c5c821c4f8932f4a31421724a4af1562745b9a296848caf1132dc2dca307523a27cb308e8fa5f85092a252618c091d3243248d08e90e10e9a88ea7645c4dc87a521292355504faaa1544ed751d42cd3d04f91628c4da5a5c815eaa9425249e8a78c913d43c9594911724649c97aaa5c90d1290af21e4acb9292254f502cd3d07d544b916151c0c6bc8810f25a5550ab5242e4c54748501f4a10d2ca8c090f2c42ac589921a22dc628c910a8e84a44a555284388851552344e46904e535284950b11e4409ea308aa9491662dc618c50ab16e648f50bca6a13953ca49474745d47d25a13e628318a389b1624389194e07965448d2927c4b917554b91b521))
(br 98
(k 9 16 0x6652d08714630d2129212a9c8b10bd1825642f58d13a524ba92229e44c4e4c313925aac9e212244cc90a49425646080d71ec8548c9789109127c61858a761864397224652c1268382c49340c53a7610e22d2b07b46cc954452457c43a721a62ccc1061a06484b9098a728786199215928412549061a92939210c34ad59164878c9095a722b29189d93a13e6089ca428189c81ed5f484b9093a4283aaa0d24e444c256788914e56d16d324274a52621391b4609729a89c84e4b9192908c117a45d0d06914210a2423697255c87835c695a44ec8984a8bf126819921429c85c94696ab616220c5c88b09f09124c4195e31c2765789127222e4ec529922e44eca107b27443c8730c20eac8508ba11d4f498a720ea11e9c89daf2918578a72e440c9ca922924f9a613b30c438a72a648c30c439a629210e6190327c53c834ac48c2722bc9689d48c7b075206458918b952c49cd30b94aca351c03eaaa4283a8711465b52d11a25a529e20c31468790d2e42342428792b2e4235391b4186429920a79420e2899e2324a893a1661e26996204295e598d710e09f2ccb930529)
(br 148
(k 8 20 0x5289a9551134340698c2aa9133d44d9071134352112f4e49f9472467a9852b65249a889a0e788294868f218e8389b1071852d28442848c9d94a17e87883aa24e45091b3244b43685290a6881d64ec50a5a6489f2d214214261a1e1422fc989133041b4969550a10755549693d5c428c6089f5241c450a6a788968b4a266893a2e421ec686d14f0598da0da5c83a8793d46943894a0a31b47d55434d490a53021ae2aa7a9086b88f0bd2841fcb30fa1b4f10acaaa4f4b6a721e24d427ca4aa24e96213a2764bc3d46b9562a635c870aaaa64b49b08521e49a3628c54c31c2ccc1484484d10b352c3c53d0bd1a25184f8a32e45b4c686d2c4eb08517e294ac868a7a3045881543ac9d90a9e8ac9490eb5550d0852aa7a843d610d7554ac8aa96f5452d4844ad390b127a2a24b4a33c43249d48c24e6089090f2a24e4609722621b4b134ca7)
(k 9 21 0x2a60fe172908a888e90d49d2f0b925e6b89548c2848712f31ab193b0c127248c3d49893e2725c8b534c27e3c496848aa29193b20e43c9315313916a2e4d326c0b94b456d3948c9784ea4e21c9594624210e2d46912b524524a306924c21ea79534e4179484958b24c486890a921ea9ca461465c9d616a09da4221c852e421c698418d316e3a84a8eb48cc10630872e4910b9182166788f61220b2838489822d4789561ea4b451c68a321842fc710d21463c83c96a18248848aa212312a4ac21d490e2186488b20ea2b238a327893a08d8713c4908b24e4345190f24985595727e29c275510eb43c909393253d0c1059aea43c5d45e9ae11e2a8f20f248826c5e8871e45249115645c4aa7215626c4989caaa4c4b513a1ae2b29c95516678815c6b8c60b31562444ed0f53c9c85596a8d83a94612b57cafa564fc8d92720e4f55313914649cab0a360c2b65187f4bc1ec4792b4ec15649c95aa62dc4fae62362929c887a324fc4e52f20e4988e93924221e3c83ca5e274b33ac12a3d85b95f18c498af94907543ca309ea1e5989e8b323a9d83e8af1222e4bd11d1222e46b9252ad2300fa8ea1e49c7911d5242763e90f46443cb934c19235d212da1ae92812e598f25241e4d74742ae4745e93d1e539092935154524928bd634911351924649293a81aa210e4fc23c8789385e46ba32789392acaaa4626c21c3d88793e26c4582992f2ac13122c3f8ea2f4555171551ec4f4ab48ceb07a95627a5549892f12141ceb24c2e4a484851d21e23a929551723e8a10a4b169393134c21e10e43d1d1823e96710f4f41463d89b09124cd716d2850351cb1))))))
(br 134
(br 100
(k 8 15 0x524a09170a115e94850498952284818e325e558448c545c8d9ee4bca391757c23a55ab218644c57ae223e2bd410c31562853524413654a529c8458a915338c45d47099a824c42a51348c978a48f22c20f24d8c30c338c31cab14294a5a0934a46291f26626c16e26cb59234a5131c62661167183fa52618499031c64a461a5e12944ca7959172a0846cf70a524c628951c68ea421861567b82dcc31560d22852738c38ca708d1211f42ac618af5b5290e34c4c1)
(k 9 18 0x11514125e9c92d18425212aa38c2a88815b43e84d4b528e48c94891aa24b55907196a0f2a8a3a0751474545aab22ac1d64989c95618a4f875824ceb11326c7910a5b818595107226c095930d2904dab229498a5e508a48a58af2cc63a262965ea52b4959292b0851c6928444d4105592651c1814a4758822528ea8231a50875ab29c80c21aea094a28438c5847188b44c5595e26d294b425e25253ad22d27188e98a3dc45d3925a9885b86ba5e0578eb2dd2957c3ad471131ae4c42bce3034a5253a4616a2525b8a48af29d1d042a9a12d5643ad1d14a9498a90952244284488ab17e0f222e4898a47c5389789a8f72ac2451d0bf45c4b0a08a0a5e818c317ea3826c51a8222cb708187b9568e88e9862dd5102ad152fc9985198a3dc48c9789aa2a1462463d98a2665f8559eea788b9472661fc539369889a85ba3e0a894148ca34545447908fa8229d2f4643dc8a85659508111d2dd5f061a5ea38ea25e3154d14711b4748f9152ac173565470c50eb51c1d4a360c116ac86357c315330142a38d71d5151fc5cd4d1562aa28ca748d21089091875a8ea08790aa90a3dd514b428e2dc509521e42dd514e443c1ecb714144c13689ab22269784cd472fc7b8564eb1a644c792468a8529470eb0c50ea8991f2dc978ab1a620e618b5896a0e55453a4618648c2aca72fd214a4b916d2622e4a38f714730c27cab0628899eeaf8b908a8b927c27d3154c2ad4711f1c661a6a1721d647c26c71a264c47ba525b84f8c31ae29614e598619c62586982dd2944c818e30892526193646c24447c949721c661848a4e51cab4bc1fc29d31112254242242989d612a6184187b35d470d71294c47d0a49ae5058d0c3226b18caa1e55428e8c8c509f2c6554c6a8225a94894a2ab683f86293e47c448a72e4504a492291838d192522262728f8bf2e48a8f70b9272628315391274549105089513e9c838c5fa928a92d0f74a53145cc1))
(br 122
(br 129
(k 8 17 0x25c4d9462044289b38c2ac568fe0a338c2ac7f27c46c27cf71d4b91261520ea5c93903aa72b88a8ab250a4228e27ca28a913a2449e9412c4256909551215242c5472724f4c10c10aa9ee5044497223e51d390a924c2724988913a68a5a0a389f156719722c413e18321c9d9c65c8f70b118e498c31569084c93a2442ac3dc69421ce3544571a52d25893d17f274c14d42ac4b5191470a92ad3909c9a22a44f8b94cc34521027c9da422ac09b21d21214b91122440ee5c859ca393523e564b924243a727182aa4ac9da420b24f890956242b391f2e4244bf3dc2a4a495109d9722764f851c4989b484d11e4a091912258a3a1423444645c8c122447c7f0a38f23444cd191522422ccc12c44649d04e48b0bca42284a09565c8b117a26a07d2ac41a426084789092628cd13dd23)
(br 131
(k 7 14 0x1562f4589e25042e41d45692b2ac1d49f4843449313330c2c42c49f078a661226895124c1f44c8559422e4a705917e1264c8a49a221eac951274274c34d42ac9e861a668b8242a39621a67ba3a4995aa991328611b24d5513e51c51455a7609310689a6615695818cb117a1422c49313b31ceb0a385ca5a2421f52b2acaaa460af21c4ac5691d2ac4984997e6984842788717e7887913228e448b930d29)
(br 135
(k 8 14 0x9d94e96860a9a24d3909e9522c44b5594c42be9e83b94738c1d4a393d29d210d32f25c89918271827d794cc1fc53a3e0a747c2e4e312d1e5510264614649c9510a12be4eca8a42498b1878a361c627cc10e322ca88908f2244b11211723c53d1d62cc21cc33c428cb11591860ee8c9820c2a288ca62132232a384fa6626613e619473c5691a25449d4d42c414e1165896612661a760b122c21458a7a1a2968224b11a2245513ac30c9c9191212c4e304f4f1242544a70f1242122a896238d1b4744642325996209a93d2e48da424b4484c10b917e3042ccb15a42424f8909862fd1938d17)
(k 9 15 0x832dc2525b8c62e250462cb3a922a629291a622e428e91a420b0a8e9192b4a4ab0830b948c9594322c504588949522ea6085b8bf09f09f55426c559452b45051d2e52138c27a2c4ba98211f34449a5a1232e51d2462a49a9c62469e860a6605097222d2326a7b89305f8b724c918919ee68a7224e09d4d5171865042644e97915213eb38b38b91529c88f38c4b4549268c82dc9d09d09d45c31c934cc21c9d859a2e2dd1f11f27a4e48bab616e26c23a9693328a4985e89196e9c854a2e7b9e207511d1367b8959c647cb70499ee1262a4b109f38d3b11d276618bc83a8aca767b87ba7a56ca787b9621eeaf83aa4e9187b83f8f71625693d0e347438c23e5c8b127accaaa8ba420871452dc1425151b24c4f9520c70a12dca91352c427cd12742c415a5b9232a48eb0205b95a5c4a904c8e28e8509725042dc8e88e92668826c20ce30c724ca95552d0549ee1062dc9d0c716e1ee9694524c588ad8588bd3ac5544997f4ec2c4688a926c9f56c5b92313b5ac16d4b24c9692322e49c8b13b1692dd1b0a926cad11b0b74b42a68d8b71162d29d9268e86189d2aa2c47ba5678845c4294228cb717e1572bcc30b91e42dca938c45c9188d92b1365b9ee13e0ad2dca08bf1c43c85b94231c474d124c5548e8ad13e23a5485689f1e42a5452c52107904fa7630c3dd234840919c64188d1165b9522642a4d10a11a2448448909061066892317e1524c9260da12630c164b70312249087f2842bcd10a11261f4bd03692648c993c5394a513))))
(br 120
(k 9 16 0x24c12661a7623655812689afe4ec9988988730c9f153276096294c313327654c8d926aa8558ac8bd30c30ca5276958758438bf30c49875a864cc17e61a760d3ab2619a61a61166194aa382ac3145f9864ed2b1261064ec4994309f30c69a8e0b6a52758911a6242acaaa9a834ca512114e3144995e1268982e8948ac98a9098691869875858a269489d0b10eb0a544d294cc10e758b12c68a8a28eb12934cc545c05fa3611646d3b11b294999264ad2911b2768e9170a311d0a344d73056ca31ed1f17a4ec8da4625226698898a362362664f53b4742952711f1231625b89491f46c8b8464b112e9d84852324cd70b71291ec1825b89d4ec2749f0d724d132cc0b12842dd151214f52309355c126a38b122a8e88aa2e2a213a498b714622c839422cc44c9893d24d811829482dc5995b2c450d4713a1ad0b56042cd292dd3d097046c934a4b73153b15b08351c4c4931912c40c658853a7a16259913146948a8887146265152f429c94853926126918b30974ed1f3ac2e64d490a8e2422b8428a393aab851a661fc28c758670eb2745cc8b24c25224d710b54f44f4c51020932525f89498a9a9214ec4644644caa212b21c498ce0ea6097a61a1e0f64746b8ac84ac991128e828d2b12b54caca6a1469483e8af24e0d26ba4655835c578a397e2dcab20c2362bca4891a3e558d724c264474a190e69846d2925e4d8988a48988e62624184e53123e28ea4aa60e614a95a761294c452a465585f9162424744749117e1229885093617e529a68b82bd2324e46c4d4d341c17ea984d94b11b13ea9a520ad57c2b45fad652c57c47d6b15346d1d0514ab93d25aaf850aaa949365b85189c851ab63d88b1261165b94b057ade4fd2b48c4744744c8bc9232a42453924cac82fc931232dc4fa520bf2dc8b4ec17a4f8872521622045792d14a2dc9b09b22d1744cf7)
(br 142
(br 123
(k 9 19 0x20d131a64c42622629c95909b52515069244524b51032a44e575131544a296215215269820c9f08714924c818a926cb50a922a246899462765383884d8d710e5495627a5684f881a762a42c52322e2acaf03c8fa13b12c9312e0f2528559365f826d13057c9b44caf0592a4558a322a5ba4207d4549929e4ec9e94703696247d230c55844d8698b745c8988ba629c8a7847d232c4b0871a624ac48c5ba362264da2a2ae5e4ba947133146a6830ada22eaa89cb22524aca5a0854b4548ab0a392313e8188da2626d3913923628cb589b455410558918c644c91136a2829248cc692226c2acba855a9227c4da2a2dd3920e2055108904b4e32ac9589b45425aa09312142f5510aba2a9c88a84da5a3c8999132a529053a7616b44ca30871c68189d9a624624689843a062562be899071c64f8b722e45829ce346c0da1031b43e8962dc528579031848b916025a8206b8ae9e8a71a43a91625c40ca5252428459232064f88d9231fc0a51f5030d74ac872ac09f4c51325610e8d831a064da425c85788528a2c44a5610b115ea08911211ae548ab92d4c40ee9d88713222c94a7224244c27690a2e14e22d3925a718489390854b4908545072424c51b09daa291890a565582a4930b10b118a9084592b0b1245510549aea089da724f89684389d93e1063d8569269088d93b4e4af0a887d2424997e1220448fa47c910da07d244855249696108511f59c51459152a085247d484ab40cc9)
(br 129
(k 9 19 0x8713e2262bc911ec38ca3a7618a4582b84491f0fa4384894738cab0d30e327c598a31490a321c9d8f613b5252303e9221228f9565889b021cb556428e5a89b0ee2b46ba920b513e21c7904d96a38c998d2bc89791527a4cc4f4a893309355d3b2465f8a894f2860ea10e3fb2e14f1568a8a7a5e4ed8305893e0874aca303f9625589b51c1624b83c91626c1d4850612953d13b13699821d2f0ab27c1ec4e4875ac4f9432564589b51c4b8b3a767197213b1ec12e0ee1f926162528951e46189f10a62a422364ec5584f47b51c17aa886d09b1568a93323e1365854712c51ca4a462825a93203c98e2c43f84984b49f1a62564ecaf0fea3896a6662a4247ca90a30c32645484c8a92ac23e5a9470814b42d4224bd28e2cca91414f44b55124c4fc25a43a8e1392653b38c2be4ed391c651ca291f069a76096498499d60c65589b2d434a188bd544b14642ac2ac1163e95ea38244a38fa3d8a3936147122578bf12e1164f98a17e28e10e4d9622ac7f0a9077484136a88a8a4246450c53c56a8e465392c49308b0368fa488a498a4b4429120d71362723e890aaa50c931392824484ed21121584a898a9985484195e25c21c4e49330c282b392d095544ab47c4ec226489212762149793e15a07d244b124c2829685249154410e48a720fa909561564d9c66484bc930fe1361364992b0af1ed470af0fa28d2302a4c712e2fc9309328d33147025a8e51883851d3b50c9309326c454518f658822c9590f0f620c4989b51c24d3b0c3a5626d2f38c15e24ceb12e4ac2e643d4709690e9792328d1f0b9090a8e2544b83e915122439c612328e8a9121412c68a88b16b46c7f1070fa10716444a2a4983e84b8931324e51507d2d451ca92c4282ba94915215e2453913928e48d15189172a88719514b51f2acd1)
(k 9 18 0x51c2047189fb0e29c3f8ab0c54d44a8a924438d2d02ad492d412329d792ce13e30c9ea862868a84d8e309b4b4751492463f8a48af0e350cb12e41a630cb91261723c98a18a2ac3149309710a7183694e0c22153d32421c4ad4715654a4212d16244d670b11f5190a7115242564eb02d47d2ac59d152865884fa26242055972908792bc9d85ea8a15e9684f8b1156484b51531568a9c66889391b0b9141324226b39525652d0b916721c5fa8a2c251d1508a9572aa36945049a2a22aa397a28a9d88aa92588898b39131430fa49a2a25a549a222a4b5510d315622e718b589f24c38c558d3256a385c8a512661a42948286564e31432c24e4ac8e348c94a5a44c1a68f84e4538b30bd4547b38c61921090916262272909622668c889a5247c9311355d7b0549392324c4a8871a3e2724c52313323e898f624630e8988b1a62268c8548c9485732aeb584c4bd153242498870969c68b85e92d2a25ba3627a16a10e554c4aa24c49f05aaa24b55912e10e5397a0f68f9a21152c496a5223e22c9885ea365484288995724c30d1f0ad4b4c916b1268c82c493484eb0a716a14e4a4b713e0b70c64596214e2a422c2a4a713e25cb12cc2724f4545213ac968598989628d92612608d95249a5214510719220e58a524991625a31d3323e8989893d11f4649489e9720ad3252130c14e5c85ca5214721c538b313e16a989620b52c48f8a946429c4e49891914e5892924cd34ed0f)))
(br 138
(br 123
(k 8 16 0x565490a11a42bd3909789b2c42c5174c428497850a4645c7902bd2326250c8d8d3256588d74a41a65e912292488939132641564887192b49c4acd31390ac922719432524ac69a621574c49493609f48d1310335cc112f1291312bce30e349c9190302f52313554ca0a722365ac95a5226d1334425e9589185e89916e21d2b28ca3891a824a42dc91a3612921cd31450c634d1703fa5212128e47d2f12c13d23d475f4a288f0ea23e3f8a14e418d2b13958d232621394ac4f94925228ab1947262060a72cc9311314844e4bd4bd591310a114923c39a468b83a831a5648cb72ac4c434c50a2e51c9488f26cb9)
(k 9 16 0x1535fc4acc312b2b224c38c49c5252b5649a8589264fa520a715e948958998f661894849883484eb0c326d4715308712916275a8e25225250a562fcab02c4eb3442ce51d450eb2c4578c34a414727ceb15a9096345c226a989e9211269188990e126a391712111f2b644d3917a4b53315b1332dd5315324c53d234a430c2e52351c4e498a2e4d51327254c91951127186909472621132f42f4d30bd30c2f49311355d2922eb58f62be172a985e8aba5226aaf98617230c9492148c4f458a2e9585b8a88a8a6a4b48c9720f651c26aa893927cd10bd4c44e51708f9171e41952857348d2109c9471e454c59850ab244cbd0b155c968851811711a29685e8791122642852d544a30d1275293ad0f25e04384f8c31fcb907f2ac1ecad8a11d62ac2ac872c449a7214230c30c21d5f1392acb90b13052105c8990d72c4871471ae3d89314727c35c598ab57c2c24c88118261a322f213215a332b1972a085c8a1a82b48a3ab209b44c558559a22b215623e43a6a34426a55a8e57c21ca397a5c8934e428e29e9c8bea562c2ac9721724d84e4a38752e428e5c8f234412e5c95a172589d690a5e26e2ee53d4703c8ac8a32e53924226e51d1930c31aa392b15653c46c95a6e5782ccb114234448a8a1421329c847c90a8e0a32829ca6e5c83a8930a32ac51cb118e689d608caea4f55f18128a6541d449ac2908b58588a7a32758a0ab646d830588934e424d192f4d748d03))
(k 9 16 0x1332422c41f4b389996218649a521562663e8c34d44cc17271933126a294f0479861869685fa6624d3b05ca8a91a8e26a0479d68b89e8549c69d8948e34d438d474b451c9e88bace9084d52129a2747d12325aa89920d122e484a0a6611e5895112d15294861847a46a395a1364ec48cc358c4f4ad84ea662ae4b4938599d62ae4acc338c132bc88f899a8a5885153b13313b56468a5a4e87f0eb29c45c2f48f89d5aca59c62961869da8e2422d53d4d447c68957274568bd11223e6485b972a28791270b735c9d84f53b23e7589e972548898c307d4ec9e821d3d2142c45384fa762744ec61912a285b8c347cc10ac8bf4ec56cab9470872a57104cae2a88b09351525c8898eb1862e49a9821d638cd14b52943c12635c58a8a51c28d4d18d09d35c2da6b8b92c44dd3909d51d3d07514d264498a39391eca28a89568f8a389686b87727a6082086ba5ac09452744e47f12d16a5646b87d24c47c7188f8c26488f83fa7a5c848c35d3b4cc558872f227626e4f9332b621c6b8fa4f435d4714747cb14d503)))))))
(br 120
(br 136
(br 140
(k 9 16 0x592562fc2ec5983a93e12d4f4c711f45c13a8fa564a83a89d04e92a9a8fa09347c2549d2144d44a815e9e9264297a17627c1f4cf13a5a8958959252740b74fc9f13f2cd2d04ad1d544ba9652d46385aa2e1eaa482fc59cc32748f85f96613a4a8d74d45445451d08fa3a3a97a4080bd44d594b44b5650fa1869a98a06d2f44983e98a12a3a849a3a4f51f1ae1f42687f0ea3142890a23a17a3a87d2d42da2093a15e1d65388e859831c9347c53a7a4b447c35c7594ea490a2ec3e81f5593141d69a9592745909a92629c268498ea26612a7a93a14ea38256aca3a2b2969352ec5642a98a409821d64e46b9250f50b6a3e43c4e4eb1f42ccd7099a3e8ea6a44c2263ac6b9352047a83d49f1d444d1d0bd1353ac7d03498a1f48b11d1d623a3e85651327c25c5a46d35c9c96628e4d44f844c8f9668e92a9f8628518fa24633cb31361560fa3192a27651c918cf22c0a71f4599d62724a51327d2b16507a9660b33d49f1a63ac5d83e9aea48578d709d0fa7aa6a11e2cc6ba5a0fa1b53945cb1)
(br 132
(k 8 13 0x504ac84e8bf046a3e51a920b24b4164bb2545284e89f91325a5988f92a13aa484a98ebc8554c50bb41c8998a4f85f9022564a9472746296512b4548fa920bb454a488f92a638aa8ad98a59434d1f0bf18a8aa2e23e22aba83151f524315612da17e8e9392f49106291645c4a8a4966348bb2460b28998a2f456c255470bb17a34d1f1d494843a2a0b71664a91f2523684a82cceb4fc1651707f1d6a4893a564e851ca712d2ecbc8a38bb1a6a4827cd30ba8a84bd4926c8104fd2564445549234c10679021b42dccc88110f2fc9d05789d1649108b91309d4ad5523a14731d2d25471)
(br 148
(k 9 19 0x24224cc31213141d60ea15507564b689694a3d43e91327c2bc1a43e92730c5a88a09da0e618a34d418a57844c51916618b716427a4ac611151f40a88aa3f8c21743e9ea10621c8982a9ea3a97a2463ac314731161d64984993610624c4298628c22c6289b44c226458fe6383d51b13608525a8d93d4842564e9860fe4b844c7b16e5196613e2f46990e6189f2844789b1666785e89f1d45d8ac93d2aa2b23496a1ea16e2f4599424981869090a14221c5787d2f4c50bd2344945f92126a5285993a08996e1ea4f82a916508bf1661f44548d0550fa44caa8155130fab6824ca13d4214bf2f42cc24c5f89f44c9d1647113d1795640eb0a130cc7166348650da27446a921155647d04ad130fa2f4412b217a9e84ac4ad3527a438bd2844f54909590a5fada60818a538650fa23c3f97a0caa481d48b0fa9085e8c60750fa45a2e13614e3288f0f52844e87d27c35c4d8da0a52843e89d2cc45c4784f51b12e598508b34d411650a420fa2cc6d1a4b1)
(br 156
(k 8 16 0x2420c27a85d0aa5085092b4d43a88d03e8f52844697a18a36858850a5a4a81b56d11aa4844c308c29092629c679ea19e5547d0f54d4ac9421b45b45089f179474b115527a26c2f4609ea1f48e8ea1621eaa493d1592da18a3d54911f554bd0c545c1621625fa92292628a14d4910e444c4f42dcf518d2f45b45515e8f89a96d33c154a7055186629590552aa3a83f92b1553144f8aa8c31d623e9388f93d44cbd063a3e33c5d9ea45c8e85d48f98a9a9221ea0ea3e8ac98a0ea509822c822c33cc54f49686288b0953d5350498758932ad1f0eb29c5d8cf050a5a6298e0c7285210a512b226b6a2e1331844b422d352c462843d5f1622553d2cc69)
(k 9 16 0xbf0b32f45a89509399e15435c67a2a1d63f82a98a508ac8bd12a5d84a8bb09a2b28a85789b314454c68fe608538813d41363d45d8b30f53ac3d5592042045d0ca0da4a9620c535c6189d9a60a34952711f0c349c1cd1b4d42c634cc30aaa3e11f245a54ec1fc9dabe13a17e244908a345418648aaa93b2a27a2aa2452726a75835d1b1864cc7589988d9ae23647c5d9d69a818c9d28e9383045096621c4f8a345412747cc55556d04888711a4e8488fe20446c9308127a679ea14634c5b8b318a27c49c47c8998a4889f8ab14629c45a7a1224a8aa83ad2d0b34547a9024e851c9990f2dc9584e90734c34c4e8b312a8f84ea4e18634d1509d13e2cc5798a6087515e4288d4f44a883a2a5e85da5607d4549b8952264f85e89f12a12d27c9ea266287a92b17e4e83e8af186474b304b4752545988d22a12a4fa423883ac51d3f4f4908758d34b43ad2705528e4f4af043c934f422c9d30c34c578b310f2926189389d0fe75a2a0ea21e4ac9fa7a7a942ac8b20b1a669e822c4a9421866287d23e9589e8874540b743c969134f4b302c98e22a2c42ad532cd1d12d18a142314a398e22648cb323e45447c2c8d31151c51d4fc12b2851533a2c42c4f507516296a4215620c20ea3986106758b30ab13a23e438c508b98a618618d316667a5606749c5782cd2b3d4166339d65888b88f242254254b309b1d61365987f1a65888b98a15e8f97622a22e57c9b11518a93862893a2eb2847c8da7a31a58ada0a74cc5d88d27a254f535c142838950a112a3152b0951d68f85d86b8bb2c4284cf23e1628a8618bb31517245491852ca2044555f1ea2ca93a2e31c4ac9296628e2ce8aada25462a921420d34547aa92295211155644ac2569994e16535cbb048a92588959494544acc51671ae292588a141d3518d1624551d5a469)))))
(br 131
(br 139
(k 9 17 0xa188088950c474d42d97626c409861fc2ad1f10125646c9691518ca58a591b2862865d8409862967590618a12d4248d9761fca59a62564044e88d99e232758c511b12d58c20c8ca665d85152d10947c999011094649a9a64a82a44cc91a6a4644d8d72ac26eb1896945252918b3a665d88c8bb13509f4653313318ceb08934cb108d8832ec525230ad102284c314710150d4504d97669850d4515534ccc94a0ea23ec692922a2c4629d611b56ca994b26618a7592314511b2667a92d15e25a9188b2ecd74844cc47c99899a5a2864ccf511b0f65782b68c8e64cd3b13b252529760f513699899a3654cab08113a2023148b30c2945788f95525a59494a126997e109404174505012424657d16214a628a292125ab584f85505525a5146994a2ec2ecad186948314c314d2be484515610d35945156f2c655c9697691894858a5a5044a4549212c252a661090a91ec8c8c51361764f85d909232274c356c5fccc9210a15a53320513)
(br 148
(k 9 17 0x850b6176368eb27652487861a8a43962558850d31766788d18614212e3898a1861769195a9080d2314a1484a512b1561472fcc34fc2bc2fcd315628450cb124c3145d8538619424384ea7a1422e83152b093284b10af1767b84e97e9a826cb1058ace959231862a64cceb0b125626a918609d60e261ab22a62ec35c56947176919ee0853145089b44c314314af15a186678bb0899425a85086d0fa58a424f824c9183399e6983052b0832d44cc9f1620d26b9562761ae498ab10627c43c41ab227a5a849a427584d8b393b21c5249193511e5889591b26a7b93f08d8d748d2104491a276b484d99ec4849846a46568b39350758ba4fd3d12d27e55cf70830ab21d2b06d0ca58823c4f84192b21cf5096916578554f5564a28eb485472ec2b5132a42d4cc8ad14a614918a90bb2a644c958cf11348c61a7a0559534fceb26630c9187585698648d2d12d44d2113b12b2665597e63856455829d211264f9d648c2bd1b09d92b21c274af2ec12b21cbb59c2b4578bb2768980da7a88708d44c579350872a4bb3dc2124e8a38bb2ac2952b2265f9a2169049a76ab845a425d853cab46c54c5d84c8a111e0fa4fa461332ac91a360a92ec830bb266176919267a92709f843a565d8bf4241162a6878a9ace498a9a7617691a26155484236438af12b2ac3dcad0c69423a9ea17e849272266982263893e2b444ca109f15e2b4508909262786786284e2ec2d4419264385a97e61830c498558a194e2990e1f44d41755920c284538ab08327c27c8d8af2a521093093314999432c454d133acbd)
(k 9 17 0x29c2b27a93b1ae5585584f8831167b94b2268486bac28fb124b50915208f8c542545504a68a88c52da2a296ab218a928ac96244c4b53d2ec44c8498624e3d451d0908d4ac126639ae24a12511abc9433d43dc958c735c2c519023423565514489ee1ee5487f424bb0bb0951425e8af0af4ac589a611a61a921521565144a85592684863a7a44c44cc354c1eea29790754b4588c50589ea31a3dc6ba8aa482c5431a62b2a492718a35d4d04b4cf294588969453d42c4285595345e4c52a40ab35ca91869e8a28d70af1ae5253d4652104185f9ae49d1b08d2461ea47d3b1062b24383eada1ea4889d94a2a2295450ad9162664f88749c2c4d74ac24223e9684889daae484af564455690915241069589ea4611a9982fd3325aa495513b2465254313d1233dc908b12a428624d1b2aa12a4f458a56485693d44ec498aca868c84e81a4955242c52323214321c48c9e94724c20c38956549ae5d8638b517a27a13b164879435642f4808a1ab23490e0d29084085aa424f5190bd15927c9909d1152f4bf30c2da938a52d20b3a920da4c92a4845e9ea0bd47c9195125a2568a88b1010b290ab24642bc10e4e9ea548122b29ea30c0cf49c954044ac5494a46446547514d307326613b21e4a88ca7a54c51d2124c1f4aa88328e4849f02d49359c31cd7041a7a25a464952ecab05aa7a618a98b9a8e2a62a247cb28b55cc9313b0e6a189f047d6b23250cac97628e5389313e4185d8c530c873ad35)))
(br 128
(br 139
(k 9 16 0x1862661562fd2b2860fe2344a4970b1264b303b90e27c5985997e6184acab1062422fcc30a117e598729a91b0162a491f0a29392ed2b1dc2c42bc9912a2744597e50c2fc8307d2cd3534c2ac2acbf12134c4ec55861a5618697850a429a84d8ab3dc2b49785d9ee26c59afa15626c34d2b236438958832a64cca184189b46c3dc5f9a611a2fc4c8a12cd6b12c898418ad06d224ad122618d318a14235c4c49b226254c1139077266a48a292112a7a8628d328635d3b2ec1dcb5068a7227290949095464b309513e2562e6419561ae1627a87aa56598489a611a256509869a81627a88509093e50936149266514a995614289a5610a2624a8ad0f523422c9b07b162509660d22765f8ad1362862c44d9353d425456a3e5d859859a261622b4bf08526cd35ac2324cd2b2762ce4845f98617e69a8e2e8514951a2161484a194511d286515311a45343909a8b322610a7a859a3a4c931242cc8958c31361423dc9faae13223413295a6a1a4af17d2ca5342ccd104cac24ac28634b229aa761662ed1f4e446c2fc8d9660aa4c41ec68936898b388b2ec2cc4acbb4d4284c30af1ea47caaa429485982cc5d92a7a84895e2868f8a19274ec26cd1424a509ba7612f17e4842248b4ec4189b266618ab04b8b109b2fc4a860a7299966129242458689121123b84492a29a554b30af27643d091551554ec555314e51b15713947c13908e3aa422426284e9663442b49509513a989361361124848b2666185f8909169d84a8154772c42624a95e10647cad13127c4e8254f515e4d9768985785d82ed674ec4ed1f13754c4e51b1dc4cc8308350c22c4a97e276284b334cb7)
(br 142
(k 8 14 0xb32bc4a44c9813440da9584c92a4fc26426529344f50ab1532ce5984aa7e9d81b4ad0fa0d25288516a2624aa4226616224c678b72cc2dca312f11224c958cf2860bf34450cb34ec5b97616613b2544ca6a2dcd347c14a6181734dcb387223257d575649f0a326c9491927c3d87a91930c3485990a47c5d08c9861769783f87718e27d5308718e4d88b24c344485431794fc69a76112276598a31361a24a88b13327c24c8d89b0692ec45a7e08b224c70b512a294194b109b12a24c69484b744c0a72ad2709526c22cd304c49b4ac6993e16a29422c3e8690ee5889548434c34d594d4f7)
(k 9 15 0xbb27c908d32660a533c13e33d2b04ea768c9761ea4c8598f54cc1ae8c92625613a5d946286242458484b34ec21d2b048a765f986878598d38e612a6786390e151276b59530a52dd3309d0a3a322352b28c15e67855a6614a5b85289d10e2444642727a8a50fc2dd592624aa765d85584e4914ec244cf0952bcd347c9d88b44ca29ea1eac288990f4f43d54d4ac27d49089a8a2aa7b87a8a29424584f81f469514b10699422265248b5341c430ca110a9ea4221e27d3511354c8f9495542c454d13049a2690a8a54c5baaa2c42952146c44d4d1130ad236909572924ad3d04e9a64ad351532ae47c9a81865fa6a4ac4d53d13d4853b43cb311f11f2ec93852830c9b54c26c9f1534ac5142c96e25690a262269998e2121662150f05692b0f628d3b47c2944d84e8a53d44854d46c29455c59d5f16647c932b22b2294534f50ad514b70851373d4b293b09b15aa293e8988d814a5fa364ec909ea4ccab34529054c2e252a5628616eb39a28994906895e24d1b06893b1ea89836962226849669491514507116213f34c5d92a9a93b059a6a1ea5d9133442ac9a98e8fa821352765d82e28f91351421d354ac4d8a309ba760a155cb996e4dc9b0b60af8ee9f89b2ed130a521217689a1e4f84cd1f027c5b92a2840ea9f8da4d88483bace4fcbb0874ad1331c26a26a4652b47c4f9560ee26e4d88985086d26c1dd2b31c31d35292484c313d2ca5551b05f8b702a8fa4d91b44c44c9d88995e15b1f4932aa21ea18898af47cbb14313613689a561262ec2ed3b25651828d2b11b2fc46ca713649cab3452f)))
(br 132
(br 139
(k 9 16 0x256256628bb20c4789593614b3d459d4935c20c558a99768f82a4eb0ab34c23c34c919062b64d8b3314314698ea23e204a393a131294a388116e18cbb2545142923d49b33ca1896a522562566194356c25a949431861368aa6e0e61dc55a3e2521568f84d98a1494aca19762564f9ae9781dca516610e69a8e2ac4084d98a1a613159471102529762363147f1470ab4acad91218a4e8698b713b1ec10e9d8d32ec55a3e0ab16e22c9693a14a5d8894a42ec4d8a18c351c46cb7454bf0be8ba29a58ca1a461369689d92d2945044c56517a05494a16e44aca2e2b7a5a6289d92306915e6293a0f515a15a55caf1529182b4f50f52a42a4af2dc224228969a22a4a50a915a5ea52166166418d303d98a5789c9762ca1dc3f8730f62745996e17627e5b90e8fa2605ba5a16e7a85b95e5249b23e1eaa193b0832569189191309d94a2ac4ac9f07aa265b8899431ea4da8a0660ee50d2309b1cc3187a8a4a56419225d8a185f1432965f89b13925a8982a4558da25aaa8aa922958968bf05f17e8f8568ee2564d8968bb16e1768f8bd44d4534cf7)
(br 151
(k 8 15 0x1763ac8d82ec5b89d27c2a44a98a898bf06988f92325a5d88f9d65491b5245d8c51dc4aa52544989252bc315491512b2ba91f0ba8c327cf50d71752551d0a888918a4383d43153b5c49f0c320427d4951451c7b91f13a33c948928a507727cc50bb2aca94ac2622628a8ee1491dc95a3e13e44c44ca307747c558fa05d9223b98a176176318731262ac8d94e2364acbf2f4049a3e5fa7629c4ac8fa4626c558c30d715b2762ca5e97627627c24d5b1366285da5609b3d4a78bf2569485b96747d130b3a2a3142ad1f073176958499291764d9d66382524482b48aae24989d13947d1304d9268d88d88f92628c9195612626ca1857a2a28ceb16515e0b747d6f07714e5e88fa922264987585b89b44d2d07726e26c5393e0b72a28f95b05f53c2dd3711f4aca18488ab2fd3b2ecd1)
(k 9 18 0x16e24c61a2649c5f90f08f9ee1711450ad59d6b2dc2b25d8ad57d1308714728ceb24e28e2269da1e11329a52cb728e8d9a21461668f9661ec4389914a1662b44495226c132439261ea26cc309316e2f4448a927c1fc23e448ad1525b9590c310e27c5494a1ea4998e2d629421c9309323e17a5d8468ea13646c892dcd144c1262f44f85b9762a51315634cf754c3ac17a21c6d46c5ecf74fc112898f705f90e9d85f95612e23e5583dd454ec50c4babeac8698a32963dccf04b30c21c52ceb1a63dc4c48f95627c61a8e07155427c678ab3443d58511317ea282ec558a321d1f2952b149040a92a28a28a9a3eba82ec5b87547c68a5a17647c968c52ea95895895a3e2544ac9f12b2a41ec5b9662566385e83b8ba93b2a24092547c2ec8911f2a5490a4a3e4acd10b6a568794628e5943ac4b5590ab5151f4fc2f40be498d74a42dc639372de5d863862a4ead93f1530f617a15f54d432ec9da2a0b35bc15cc30d72ec30c45462aaeada560f631c6885d96b2964fc9d96e8fa261131132ecd12860d32f4538bb4dc2f42f4bb47c6b8a18a197617a1a6548ad15e0ee2b45d94629d3705d97a8f8d70a92ad4908b02049f1522dd1323e28aa18d72ec559574fc0d718c2ac8d16f50c5497628c1f49f05d94e2acbd0a4a762f4c513133d2b3dd230a3a3e1666988fa6e2a614617e5d8d347d3b11f49c51ca882f4a1855966ba94b24aa9a4617e4951b1230518d314ea997a7b89491b16717e8a88a8bb15629c5f8a351c2ec54848c2256b544545472ac2253b47c20c4399e08321c35c1c5512ac47cd305e8fa4f89b16733cf74ad1d)))
(br 123
(k 9 16 0x2764840ee9d91d2f44dc9f068a762769089b97a27635d4328c48cab13608117a33ca310e0a711a1c4ab27c23a4f90615e27c8e95909f2444497609f4a49b4ac27c5e80faac97a8e9a625213668a360834c499ab616ea18a1a524e418d2723a4d81069a8a924e1064d95650c20c25ab393126caa94318c26c734ac16e286418772562fd1b22c10626ca997e11e1165f8578f520d431632868f818d43062a924a49c8409632a418d4320c58c5f936959760af4ac7a86291f2b6262a488f952095a9247c9ca622922869487d0b747cf520c2a423467a8647976918244bf098a864d8938be96b26c4b4a512d4742a45f8a52929da5617e2561ec971562dd1f34d1705e445aa605a926bc8a34eca909ca765acd313617a4e425441952224b70a30932fc24c5f96e2ec17e22c4f89b57c27c5ec8309f11620c4d95a2365096e16b4f4a28932b29da420832be2fc4f89b24cac85f94a1361362625dabe4ec5f8830830832ecaf85197ea996e68810e69a7695a520f60a91ecd10bd22c564459290b714528458a7218a6ba42112484345291214e4081534a1957484a917a5d84f85e42c8ee11d4ec4692605f24cb72ec16d4b11d17645a7e17a2d42b89c98a14213e5e8c50c522cd317695a4614a2622953916e20434418a9ca4629418a50d390f6448224832dc4fc812ec4c892892a824741745b85d9025484d84d96e48d39132c48aa8a589f1762fc4196e13117618c9b09b22c5494a2da50d234a42b44f8a11454e48e9312422624cc2ec91242548990aaa5a2848f8bd4a4d345d13)
(br 135
(br 97
(k 7 13 0x89820d351134a48b4ac478bf08a97e3d4508408bb21c4a4509168b827a459061ea95822529176454d70bb23cc70498c52842fc679024552109d8bf252129236a9a264989d9132a22769e8aba524e84989d8811a4c508533c142458c5484b30c513533c628bb2522ce4990e2869086385d90e8990622e47889a6e26a484629132cc26649838a520972ccc52fcbd)
(br 117
(k 8 15 0x2f421cd105ba7a5884989c97a2c52109f2ec14e688930992f55122a47c4844dcb70a311b4853b2cc9e8970be51c92851d3d2ae538a3a6e1666baa6948458a197a16e1165ea26286484d123e91853829c9f48c43a5617a03baa648cbb09d28c4ba5617a9b94305da566ba5e08329c2465391f1ec2541ec9d0c129c4184e88321c255512ec2742dca71622869188322c2dc9708f93a3d4458bd28c54c8a93b2a24a4b307a94e13a5447714720c9f0b3919262538598ee2ce2463b8b347c4189893d1664549489da3e544459ae49a6a2b64a44a4b304ea568a831a6e51d17)
(k 9 16 0x458a54a45b92f0bd0a54ac3141dc9113b256528679ea4584a8d127523047c2b42fcc74a42f51554c2529d89498a90a261ae29ca188b4d44d53324c129484b746c25428691a960c64653b11646c3888d8fe12509d55d2312947c47c90a7626226290849a3a8d94a11f52c28d3b0fe27647ca51169384a47b23e1629d847d3511f46c46d2108b2669d96e2462664f53b12954c9092622a4a51735c26a56c4ed2912945c9991f2942849f4ac46c5ec1dd1b4ec4f4545352dc4f81fc4584c93a52d3533c46c929592561332745891f27a9a867a429182c53317e485173d412612694aa625222c54d1b2dc3041ec35c934a44f88d98a9d84a462aa61fc1ed1f1531165892b13a91a265984a51312b27aa6a420ee9a83b82cd694f51d0692268c854a520a935c5f83b96649a76043a528984a5131f42a4912f423a9e95b054a422c52314351c48d133d40d20951a4499229881ec919532cc9591735c2569d91f12610e68a2626208733c28e8c91f4ec2c5231174cd353d49d0b11190e22552b0714d4254891022f44749788725648cd154426a4a88c96209f4ec4d4694744743ea2607744c4a444d1d3443d53521c2fc3d47d10e8b88b92313e9582cc5fa3258a6a9d91324c438b725e12a91848c9784aa769a9521523d44aa2e0f521d2b35cc111309ea6a28e4f52111324c26a9eaa645d3b11d14e16e8985390e5e824c8ca6a44c5eaca27613b4c53511324c6794747c2864cd172a24e421d4723227a44cb70a924c46499845d3328eb49511514e53513948cf546cbb)))
(k 8 17 0x1521d4419392dc6188e92b2729189c9594b49192108b96e8c896a824e41171dcb74ecac88b8ae12545c969212724f89356c13950cb71528e9762724656504ecab8c726e2251d24e2749f02c51d5a42751945c31c934cc4bc5b82a51d139624aca7631216654a2e16e2f48ba468f8688c70c724c27454cbb1161a29d96e17624c4e4b748c2945e89096724c5d8528b72c43445e8990b128444852c484588f0fe17a31c930b718e4484d89311a1c4449762564e8aa1211522844d96e18c4f89d14a16e25a9088b24cad04848724c0fe5988b0b315320ca918d2425a4d12dc2cd2746c256b88458da22e598528a131c2952115f24c284bd30d29)))))))
(br 117
(br 122
(br 132
(k 9 16 0x1061132a4d117a26416e3488d2a42a5294844a54b0932545194e1210994a421c51936464a725a3a88d894a8e12a2429490348ca091725e3f894aa202a52b4bc21d590f228c2f41554144d2922411252c5183c9523452911b44ca88952744844184855544409d34454ab21472a5214a456565088a564849b89091141d5b12d12908d56caaa422424aa2e22e2828892315f2dd13095a52a897614712a46846a5e0e2438818fe25e25e4487130c1c4244a091229c8897a15a274811662542449917246ada2d651c5188ba7622e918919262462ad2f2a44bc4bc5998648d4308b84a912618ab0b35642ec95a4625e49a328f8152a385496e908b89122644853f090a2652c27c79113129484559522429584ca922565244692a918226948812dcab855a6e09311691a8e1dc43aa627ea68948a320621c2dc40a26a08176908a310e548b320647c186ba9514ad3b052c792cc2341025c96e2552115124511010254a42bd84f8951124acb712b4645d45d12121cb68549751e4b893b282a294d23247ca48a4a6e1472dd2d0f24c42e454a42b381fc5d96e26c2ec5b93e4dd1345ce3)
(br 136
(k 9 15 0x204a4a324a406897a4989d9762941c625e9493e5c85090e23e2845d9869c8b11e44f45442843f949634bd1495d424c5dad217a5885d91f09529cc70e32a229c589722749110a08104f962a48f2284ac857d2b27e8c83c972226578b71272844d8ab38c1fca89270b318e8ca3e16e2a68993d2ec0391b43a92a4f4a74e44281249527445c938595275242743ca6a22e9584e84e96e38c9384e936a38b69552142ec274e30bb44c1a4b156c1e44eaa209d2964a8b1226998a388ca7244c9285eaa21492c489a66c6ad20a3a564bc9b0b14fc5645c93929299895aa208b93e47445d2b4cc4ad4b13b23ea8829c4f92a9ca322a229c12a9591738c4e53d2dc2dc51d4b14b21c4cc9f018c9b4cd5f0b12ac29c71a721c691a4eba98211a27a2aa1fc938b74a4a10a12944089505988b26a9496214a2f438c5d84a31a49838cb915449caf87126a12b27d5109b4f423d552c413e618bd0871fc93858abe0aa4d9421c624e17a58aa257c2c457c7f4cc57c48cb124c20d1f5d47905b9270e2948692921e44089505dabe0ea5b9272e48517524e0791069488d554e311e47c554a70468f22be40af22aa5ec9395f1d4b912a368166af89f23e24e27ca714924e588fe0b127c538ab1c62f64e49326c5e44e49527a9a82acb90b307f30c43c9393e2ec79544254898a385caaa3a83aab62722153d2a22c4b730521)
(br 129
(k 8 15 0x8f8a9172544488a11621232e5491195044bc1dcb311d2ac8b84e4930a08d724c91917465330978894e44b49c8a924ca882ac715051f02052d46481282564549472d21c6a493d4744b53509da32525512c45049283ba6a5449d304136969512722468f82a28f94710641c4d9268e88e8a9282589a222e2a29a85444cd351366084753325e48ca9142266ad8a790723ea39262a2151304931d424c9aa7a11711727c9d92f0ad4d47909b1a427c8b9721024d519023a3a45c4f859a6a524a29521ae9196216626a55855a5e27c51c4fa2e22e24c439622861824f5350b9544bd38d21)
(k 9 18 0x2ec4f827cd125629c5987d304166608f228d350934bd3912f0ac98224c4892a28d3115927213e689421a24c843854c25413e36aca9a82ec7948d3908ea729e92f30411f4d48b92f2b260a8a5480e34d47925e9c9720c108127445c54ad2545311314744c52d060a62ac9622b61351726182c54545ce30608b14d51f464544544c10c14b40fe5989783fa3aa896214a2a4588ae29e2462c4d724c11d2765b8874f49a94e1860c14749d88b2dc57d1726a172a881522c51d4f49192f24d6f059a5e4f49dab60f2041a9e548a117248c4d56729c24cb126ea382a47904591b2a4a897a30c22e1b49f2e451c618832844bc24d4724645c61982718a396b06d4ed1f4842241c64cc9eab223ab49821120b7224c14b44888f9321c614a5d97225a588a98c104496e2ec4989f23e9182a4e34bc24cd14e422e18c4996b0b0a2e9aa662dc9792309796e0fa4d52312b17627d1711e71a3213557c1d48b88712616e5d8608b122e8e9354f414f2aa919270b159c9b96e16e2c51d1672b623c5084d8b75551738c2ec3188e93527c49a6647d210d12422c4126578588f261c215450909722c52d0fc3444844b5392e44743c962514551522742cc57d871068da528982ec8eabe04fa3a5884fa66a9821ca716217b20cbb0bb26a5581e44f4a94d493172a389a8a185ea6a5d8a130c2ec30d470b14cc8fa2e11f2a209921d35044949474b109ea6a8b9821765ca8226a23aa9854d1d2ac21c5582753520c26a90926a385891d28a494a092d4ec56c155525354cc8fa2e6885884382753528a11649962266ac9132a428e5490a26a29213e4e9629684e8589a2a880f25e9422bc5d85d88713e588ab0a70bd24c5882f9765489584f9762acb90a130d214a507))))
(br 129
(br 136
(k 8 15 0x25a122a89492322b625a4849ea9e12a4f4d726a2a216a9aa0e16641c4b8d71928c835d5f44c2549293d0c94649a88ba264ea6606b9391223253313d51c932123f89682cd1d25a9994f35d190b35244b48ba262a2b288986ba0e9a89a843d075455b13313318c9192f27656c43a561422566ba8e0b31fc2cc9b09535c2e5350b3464154878911ae1fc8f4f4b10b914707727c5b45c8791229e89e8b32748d04e4ab28e1a2498914f44e9360b94ad3502c5331264da9212b25ea8a4a26617553c0f25c9ae2ea5989d1235453d1fc15602ad475d5211fc9d92d57c2ac2343f8ab2e55113309f51c959361ae0fa589794d50745426c26d2f22e2da4f88b8978a3a5a4356d2ac1723256d1c422eb692f1fc2bc518bd17921a5584a87d30422a4f96616658a6a2721554ec4ad4725e5c8284b92ac2e4b30b92c426c558b93042c45183047d2acc95443045581f4c13244b4b9464e3)
(br 142
(k 9 16 0x8312e1ec9192f07b1566381dd1930c324a308c9ae6189508321c59ca91461511c52f47c13e99a2641c931130d116725e8482b461aa2648849528f8fe1062121513247f26a083146b387f21e54a3e26d470a91a21523f8b389c8d11234651f0a935c909269e823ea88893244d8839091663f92112b20e44c2cd1f07f50cd14541131f49b0b38a484849b59d4711c1fd3d41c28e558931468f84588b8fe13d4849713e5982389f1462a64d8ab966a18998999393041c4182ba9454654123e454a385251954452444d151364ac8f93909b149545190952a4c91491474ac998a4a7a15238a426b9621ae192464848a99369e91f23241c4195e44c9325e1ae9180f63b89b2bd1708495228e6098e232484849662e644c51c831361ae499460992128f822e84a3e5292110941c214b330cc501b47f1472f44d8154a312f26c4896225e6090e28e18257854484a9620c7104e5471065787712e62883a3225e4d9261674bcb30b121222a24484a821929c858a42464598bd27c2c42c4b32328b82649b26a13b41c1f53524a6489f93b42425e51c9b30447cb388712e45c45d330950fa2cca893f4ed192ace3)
(k 9 18 0x26c4e4c50a11611363c849af24e4a2a5e162a8858a460f29a8b485085e8f2ac94920425e30cbd0c3058a6a4fabe2be3a89a9474ec4d4ab09b2c22bca4a2e2562c29ba462821364bd4705888d1328f9134d44bcb389aaaeac89e8558af0a31dd3708f07f28d1f09f4ad234e4b90c516757c60d350a49620a35d535504898bc91f564525510ba88fa82564a31492c5230ad14353c71a5e22e246488b10770da978628b14d41dc9aaa29c811a20b0226a2be2bd412e431491ab2514276ce8795442a2ce94225e54525292909920c910e27a4d9561364986495b2da8b851c649362cc83889859a6e4ad2f57c51d431511269d847a46688a283f8b14544e85e48f9924e4ab0ab21c09d21d1f21e21e8388fa6e4acc3099abe1863b8534c914d4e431cab47c4f84f88f95f28c49899a422bea5828cb10b11ed3d35c3244f44f49095157ca69aea792b48c41c9b93d07d5946b9232b65440ad3246893a1c65c8890b32c5150599866283254f20e23c628b313938cad92618e1266b8cda0e59c47a669d8628588c51fc23c23c64a0e44c13aa28fa0ab2c4b309d93e6b83d98a998324c313ead84b83f9562b4618908b13243243b93d21d1f17127243c648458c126a10e6489992e27cab38d174641a228e35c35c93485230c507f2265ca7222a2ac47c99a46146a08c34650d00ee9b907166a898624c91a9e4dcaf943143051a4657d371fc25e3fab254c2cc89b060c54bc9345453c9b92f286a095b09b9212566b92f51c14d4849315132e61852d512da558a0a562ae0a950412a3caa2ba8558a31514e41dd2b2aaac849892aaea583b92b4bd23030c498711e4548c15d4545590aaaa2a5861a5e21d4747c4bd3b1c625e18a0b33156708918a468449672a51f12f26e3f88f8324c54b490ab60bd9125b43fa3e26c11296a0e23e4ea8e1722cc484ab38c4dd1545d09)))
(br 132
(br 148
(k 9 15 0x8692343c9894327621a48d531234dc5445ec59a1a8f92b0a18bd08312e2764455f4ac87895a3e2a620e878a195f4ac544a1a3e68ab24382bc95895a762de8f886a5a12b30d3f5645e8115590b9435512223c89f84449f0e31663c83c8b72a45ea560bd51c968974349b8958d10a390e54815cc32cc86a3e0a3a3e6885e86d15e2462ac61859aa28f92d0b74dd0d09f05eaa6444870c630d2b28c4dc4488723e8ba96136262314a1a560a91e425cc51762223f88f92616e519660bd10e4b488aa612e5985494624cd74bc09b4dc20d2b2a44989d94a16141d4d23e31a1176351f0a3a3ece829d070a391a95a222a247c935542a49b80a95ed471868f895a22aa854b0a368549231551a28f823eaa91a1f4c115529a5c8c68b90a1b1a8f97a12ec0a1a14a11f38c8d20e1c641ca90c508747c34a5612b23e688c89525ea8a19207950c294c516e5ca5a908578aa8519aeaf83d98a2da498629361125b84f8b750c24c2bcc108d2f427cb90bd26457d1709b0e32e4b7152c485984355724c4e8528529129688b8b712127cb905b9465e896a222a84bc5b9172bc5551110d24c2a44997a9889795f46d13)
(br 139
(k 8 14 0x48c59c598afa2624261ab609b51c9c93b60c48c30d5b11144d6f147226b284652d4bc5044bcbb1662824e9110870f62ac9d8bb2a410e2ec8119208952d234644645d8b31fd1f09b1062625d844ca50578f69189897612a44cb75944bca588311e12d242648979212955b30c1ec2564a82bd2b52c9892120c4d90751c0f25296619251c5c89d1522ec302504b8986528a5a46176898529668f98a25630c54c7906ba5623ca491f21c4c443abe16621cc545418a4653b0b711696862a921668f91109c90e0b32542744f96e10e12aa99369682556d232a482eca909f0bb2a48725ca9464594952aa4dc9896e0ce05b2eca490e62a761192d61769590e1fc2ec8f12e2cd1f0954456712d14d25a8c89d8974dc0f662a924445aca6a3e9082ec4d85b98a9682dc548bb1dc9f1414449b91f44ce3)
(br 136
(k 7 13 0x254bb1c62749f1022cc9084e55124a4c47f01fcb95445502544e9761668aaa23185c89d1311fc5eada1070bd0e3324484b913a95aa22aa27e92a3e0a717695895a0eaf91a27e28e9592f12f4548d91326c48c07d38c554bb51c2745daa2958958e34c410295a2a44cb7)
(br 142
(k 9 18 0x7716e2cc244af05e84a95e959072ec41c7f0959760d72ecbd2240ee95a7620e2728692618a18a5e862a762dca703484d0ea608184871125e8a348c95907123524a29512861ae26c7109593696851a765d82a4a18a329c568aa8ea14e28c891365b843c12a53a4624a419072f47f05b8a72f44ac6b8a72bc4852d07b26c0912bcc341c29c51a766286b853a0e3149351c18e5492b1461fc499430a70772965488c9462cc5d5512869d8464930f22325180ee49a7654a460715445ec9f90e0fe519560c721c24c3f843a324a84996628cc308718e2f4518d10fe50c1dca91511a22a45596697859caca8e1cc4aca325e2929184ac579451464a828c772f4c316629610e4ec771464bc933151f0b311f3442dc49841a8e46c8f83f9464dd6705185b97a95ab20ee4dc4d8d72862a28fa5e8a8a392b27621e47c91843a56ac830ca48f23244acb321a13668a9629648c46c91a9224c5ac5154b47c52c635451672dc629514ec4e4a28a4a56ac8244af16e2cc224c11a2ba88392323e16e598a3a569692a256256a390f28c50c16e4a8ab12615e6289b304254c90c9544344ad484e3)
(k 9 17 0x2564f84ca1a31c30c629592f4314389520e30fe35c9f16e2ec810e32b231c2a4bb344a89452864dc8d23228ea486115911f1555653f1dc4c42f427c3b86317aaca8a29696a5608cab25549694d262ca8a59372563b88d43454456495a8e32a2aca69c6a9818a958ee28e1954ace32a2a985e90d2568faea4a86289b8a72f4a883ba2a27c29c8f9a20a78ee16ea898a1ae8a91f4ac47c578134513141dcbd15524c4b4bb07b0d12f44994e8694628e1dc51cd711e19251cc50c51fc12a608810a32e45494e0c551c53ca724c2bca48a725a25a51c24caf2dc53c50d4714e9d88794d1dc0ee9da6e71a421323141ec5b97660c3f855caf5bc5bc4555727e4985789f9264ac9b82e49f12b2dd5738c504499370c54fd1f44c35c5995b15e28aa4892a761311ae9591359412687a5a26ea383b8499754642cc5c4773444649098e04e8bb534449512ca8c87f286a484992110ebd8a885358712e8c8485514dd670b34ad1f03ba8a07728c5b97a16e6385d9522cc44c2f53112d47c933144dc1dc44d5312d26cc713e17259844ca7ae24dc24c55a3e13e5994334413e2e4518b31dc688bb04d93e2e23b93b16657825cd70810c548c771662dcbd0c347d2b4552f)))))
(br 136
(k 9 17 0x7913d464508b90791364d4831649d10a1764a8b111e284c90718f25c84d4e349c13d23d171a20d1274478b14fc2753513535c1e50d4652d0791361c44cd2724438c5944e92a10a25412a8c89b4b455ab216938ca391f2520ea2754b21c2aa8b95344c4ac5e89f22e588ac91d6649e81fc86a32154464968c625a4d88d6344d44f52b1474b452c4753538c2329fa3e1c69382e649a762328b88c906126618ab4cd7530424426c790508b559c4f49397a4389585085ca4e5eab20ab49c23e5c8998931f4a9a6a22e4d9628a851c8315652c51c49826d3d2c44fcaa92d0b94f52914127a13e95a2a27e4f424d472564b4bb57c61814b27c7d11a29d7712a11d1f4b10b944c27cbaa9e1620c24a8b90c9162192ba8fec083c94a9a8524949561752ad330bb57c23c5c8a513e61a4e9083c8274c911d524948b94d4458948c30c11e45d8c917211655a422a630d2b04556724264864a9608d304b902e4d74d44cd2b0c1484b10c1162ac89fa3207322a51d5f1264ec4ece3176276619331e44849f890a8e4acaf93b15954d2927d51)
(br 142
(k 9 18 0xa48a99430c524cbd1594ac8b88b1432a4b10a94f424c54a2615e2f4498458a70f62544982549f11345cbb2c41525e95631c1e424ca922e628c34842d25489e9622ae515592c21268982248708947c126a391f2c46244ed694f45152950422494a5a12928e9691f27a515490892525255115f0792f44f4a907d0e29485ccb11c610e628c7a524f4a895e1c618aa3838a529685d89f07d14727cb109f2522aca714b15357c930c328e9ea929098223e25aa393d0c7ace8a8a90e302bc5893e9aa2a3044f4c704fad25d449952a08968c722a2d220ca94a42560c1296589675242ec58a6a2549f54427c4a4a8a5a14a24c62ac20c54b4850bb12627caf17b03baf65d8e30a90af2c48a93e29649a929099212628a304e317923e968a48e30ee24c8728620c3cace44d150932a41c6238950e307f50cb115352d4708a90e2a4454a5a92b0838cc11624b5591470a38f2ac83ca2a25a2bcc90b12a5210268ab21c2ac3895e18c25c2c44fd1f2ac5da760e323e558a71763d8a393b0710c6578578e354c2ec7727c51c9d95307f1f43190d24d5112704f962a185e8b11fc3055922627654a526884984a85589f3042968b90a22e9e8608f22964f4b511f2a447c1569f9c615649962b58af8aba7a8984f84f90ea18498628c121c38c2d4499a222c8b96218a5448f92a22e24c9aa7a23e4f4a94ed19)
(k 9 17 0x5a5210792824b4c904d92157d4902449f21c54d130504c92f2584b490e1e451d4934456429c5797290827d2108704727c499a20e68b9629a84d4a8a9228a26a4dca89692c4a09a25653b0b90a18932a65897a1515652b05249f2f42f4af079545210c91352f51718e2862925d90f25651c90858a6a1622e9a215f1451549f44d29038cd12c49e838c9f1169a8952421a25642ec10e5d9c647c8aae650d0f0b390e5582ece32864f827cb135d3509331c2c46b8b9b369fa7612617328622a4fa1e2766b88a9569aabe0c107727d3518e21e9098619b2be9a89a986a08618254811452744d89083da262ce9db365d85db1a23e2bc2145789b4b44e8c13244ec32a9687d26a99830cbb23c44c64895162484e32524f820cb9a92266a294d2be47ca593b35d174642a42a4a109710643c14e2b25eabe2865c8ac853972a98c127c2f45c8a39522a6609561c631425cb912629424cc130d2108c93e9a9171192550d))))))
(br 122
(br 136
(br 132
(k 8 13 0x9f51c1b4e30e318d4849f16645c7f4a48d19e17a484750cf0a747c45c1b5212a2719020aa5d82691f11f54433c750752a61469589f12145ce30b31461663f89f17a33d29046b1a154bb1e413e23e5ca562565d8bf049ce327644cbb11f2e5170bb12747c44ccf31c33c4ac8f9a616d44cbb2f49103a95524a5d42ec9cb1aa3849cbb27418e4ad4722eb285384e8fe12a598ab2da12269859848aea594b69268f85f8a484d916438950752cc1d4bca42719821562cc554a3a3613a89855844c7f2dc554919268f85c88114a2742dd2333c2624a8b911a08d5b45508d21e46c48d6d24e44c9d2ecd1)
(br 144
(k 9 21 0x4a427c4d93518d2cc22c1943e8fe26d490d71c4790920fa1a43d09c9290b29a82dc7555434c1e4cf1a621c790e60c23e8948ea1c4bd1290f216433c5b8309a649c252cc0f29e822c618c2aa8920bd5549f6340e2458598c307f2dd1b0bd1861a42c8771666987a5082dca705baaa7187912933c8507f1362dc564710cf1391ae3483887d0932f44f93912a272272698ba3c83487a5082946111a2c826c792157509c89e8418725e845af25081c49a89b38c22c4d4ac97a26c33c5e93e19e588c72841424e4bd15e2fc618c713e518f208b2f48d1791294f4851545d409b52446d515d4ac8ac949154b1079214810da1622726189f28e22e99858a5211313e48c1369e9865091f07f23c5999e0618aa508af13628c4d4a893e7184d8a310e1c64f8ea09f1665288f0ea5d84084094211e28438d5122c2051f046cb729c71871a3a23a6785ba1e0c65d9664281e55508daaa5841cc2668993eac81c6aa853a363aa72c6847c8d0a711f1d44f9021026784591b1a64d4bb04389f1d48f8cf26a3caf20c330e34c51caf12e12e8d810e8d91a25ca7555291b4b90948a746c24c9b09b33c0ea3c96233213613646a3612a5797613f2ec3f8678b32562eca3936bd851d791470af15f46d55113585292d256457c555a54e41841669ca36ba8948aa27214e5c8951b4b71690ada3e555392922925892949c44c4a44e51309991b5e479695353444f4898aa8d30d32362ac7f0950a14f49a9270b334d3947c1665c8509561721d44f9a609a23e3a93d2923483685091f1d43ea725383a86b83187f5545b90a10a5444d8fa2a24d49508ba921365c8952729e97613d24c438ab14722e4d812aac8a11d41d4b90754e42cc5e8954f4b704aaf29a8aaa4e17623e41821c812e41e50f292a89c6034936a4827cb3032936c68551e41e5751552ea525592c4c1)
(k 9 20 0x5648c8bd172998464b1142166948b911f2f41ae5e8b31e51b0950950b92451b16627d2702493a2563ca0e04a8811e4458408a12cc9d17a1765ca1e0fe0d12bc1fc9a97a2cc4fc19e5ea56256578b316d4d4d307526ca109b13e23c5985189a93e2cc4d9c647c1fc2848b10e23c5289b166679720a10a14d46997a294930528ad93e5d9011261a228cbd2342843692a1722546253d24e2ac4f95138c1d4a8aa61fc544932f40b24997e12b4f4bb05d93e15147cbd4fc2f448ce35242ec5f8369722f53508085094e5591319e2ec8791f31c914e42044890a25612a2cd490699491e4bd09a8f2bc84ec951562362da8f88f2f42ac9f91b2cc2cd494640f25997215943c4bcb92322ce9393e2762668b8999174ac4ac4cd1752c7188088ba6613b4cca095530d1305548556cc18809622024c4c193a1c62ac4f8d3594a884ed732269994749c22e4ec631592966182ec9d8c613e59a4e17630c7f0959765b85e843a5669a1e2a249c9b92b12b28e4cc9b8a8a9e8e84d83ca962fc58aaa149404aaa620e62ec2753328e545350a483ca6a8b84e92a2666386d5942be4cd3544d1b5a422e202898b91c64d8538bd16627cd302ca3e2e4405692dc4ac274ac91f1629f9490598b10b127c2c4ab09f256a0a6652d174640f28f84aa32a8838cab25612b45c4f9232cc2c42ace326c4051309d2d269a4eba85d82a87197a5084ac689423a80a1544792f4344871f438c4989b15617a918c713e4884d85989f4cc618ac97610f30c4383696e71871a464f42f57525424c688c706195e4a8a707f1860fe2fcb72cc1d43e8912ad1f05d8b3a665c443af238c5b4698b72aa3a826c870952849a850a768084a8b74f5134e4c1)))
(br 139
(br 132
(k 9 17 0x1662262fd230ba18e274a509d24630c7f046c9b2246192b1665b8a592312314a0894acb71231fcc305b44c0b625e559121564ea0613a50c3983f96e59a3e0b8912618ab08308908952c909861863f831c5b1564850347d4702cd2b44c4c45d022d61464969291e444d2707912b2cc1742047930c9b1132dc26c634949729099e17e0965788d93624221c40c5d12a2fcab0ad44c2fcba8a398228e2548930c2866187913a5285296613b25626c951a22ac598255450fa1fc4e9825ba020b60af07d2dd130b7252a193117e4d81365c8af17a2fd132624593b0470fa958988959364ec8f8bf2ac2ac2ad1f25650d233dc4dc51443ca2986959630831367b8b30318a388730c59ace26ec1a86156294bf14714516e50d1b25a908558a19ee2dc2d8c68469452a456d2d4842aa5485f9722247f14328e878a48bf29a4c42fd45245231210a3a8656d4923e2ce8392b12b1dc524b34ec252534a525a5042354516d08f1664f827d89554274514b32aa2b56112724251456a8628a1fcc348c2022247707757c50c8309b3445496e899762862a43e88f0633045989125cb726c4587311e2cc07f2948930ca48a3976205751522445c89f175304a482d9764384089f09f2549959c12aa492925a3c8a085548d4a42c29483888708d13c329765481065caaa3c8b892a1724083a8a2a0260a420bb1365684848123e5c8a90c329427420c9b09f12a5d8319524ecb744c0b24f84d84fa861229389192a286908419525d85487f2861564d88112e6083044b92a2e425c4e9020da20ca90fe5b9ee0a518c51cab09494128e46ada14548c7f1272042ccb594714a116594b912214a5da861562ec5ca3209d304b72fce3)
(br 144
(k 9 16 0x1a150c6855f13f13350d1d15f4b42145dafa4d46354511d0ea0eaaaa820d2246a083094125a1e4a526a9e8598a292d2ec8f8bd85d9ee1fc719350bb1c63dd47059b1a51c6b8879c691a7a5489684ba8a2a425d412ea1ae1c698ae20d71352eca91a42e4792c48088189b0a90b91d450ca3b1a135262ad9624ecbb147226b7889839b1a166236a182acb930c4753b2ec2c4398851fc40d754f423c598548c126c0d2be84fa6a5d85da8299850c9a8f211627aa189ea820f2478478972c45997228e4f4a133c27c504aaaf627a50ca392712c2a49ea6a1525b8c486928426c9383c8971529a8b72c4e3050830a7a1b4692aa0b11561624d8a11a451d55305015a42c45d84c44da8e4ec919ee0bf3dc2c5230bea465dabe1560e68da020bb254a38ad0d22341767b8474b9204345236342ea13e38d471e40ca4f9522aa91962a18808c69012ec408b349d4910f13e28e09510e23c91952309760fe8f83099e0c14b4a08ea10f2cc2b6879c615a55856a2626a5d8a3a465885246854528e6083b8b10f29a8ad405190bb246588b727c27c5b90a10a4683c8b12b41231e471962142898b722c2c4b30a10a149c48c7f03c942142aaa6a2345b97a04da5a5084f90a52871871a460b726d1306d2ac26a45a362861564289f14a4d4308b391f11e2363f9551e4bb1552ccb908990a5b8af11b30c559421552849f0a122c514ad08b13e4683094a0c3554588f28085d85da2648c214b31566888987b91304d9ee719760419ae5da36246558b32a529)
(k 9 22 0x1c616e40c40d472c5190bb4f46889aa2617638c9e9315242c4898e31669485989aa82116cc9692529a981089a6aa0971292588504b1204448265350b316221c5589aa26949a2292256b49294c42042acd11125081c630c7b97e3445084c9629a85b5354a4448c0a8e09912d192d22560895049aa321132252914157cb740448c5985993228216622d291025c85ca7a4c45085985d912095464cc929129284b72923444ca024285d881ace23ea5840a260952ed311612e46888993f23694894a9254a8a08f0bb2a44d8449a23422fa26aa48be9354c4690ab224cc89a932808c4899505451492e49101221624484496e2e25049d5a501080a62a48a951438c5491f19e15230aa09310b74049d08115258a32ba85d92716629a918810bb26c275350bf11f1422fcf7133246266719622362ccd10554b14d4b885b9520aa68a26948548bb08919e4cc2925c9c64084589a8abae24e8ab09d2265d8a92c42cc4789913527438ca9176b0a320cf1622745d84da8e6882ccd12dc9aa822d212a548f7292204508549a298a5a23e4049e961081927624588588e32ca47d195040ba8093d28ea482a4999ee4fc1c648cab16693a622c2232719752aa4f4b88b8935172a093308ca66a4a5a29223247ca38f723a5549e9715d410338c999474647bac22322dd0163426a17d49caf943525010c497d0b11c6405a509b6454927a29215258b32988b9189135265410b30e30e34ad1304fa265d91f07722631a598ab2c451c51ce31662ac1dc971868082ed132e51951417e26a588ad9760b71763189a98621e438ab0ea17e259c62ce40cc194b51d1927a28e27a9a8a19352c47185d96ea089b92b12a05b8439122cae223644c951a20ba9422c8951a22ea7a27aa382c45d16eaa89393d52412a5c45d16205922450c952dca3a8a1451622e8b70b7535194042ec2ac5d97e1522ccb10692924d44d4b138c4045b8c3255315a4c1)))
(br 145
(br 132
(k 9 18 0x23628e28cbb05598215628e2ac8f09350c6b97a17a518515430912a4a097608d2ecd13dc4e45c89f176718a09453dc5151f252564a397646c514a39c615515a51c4e97627227c5554738c15a5d9475157b0a18b727d5709f2ae61a7e13a2ecbc92f1551572828fa7e1274fccf067a7e688a0a5228cb30bb1261764f854a8a14b1568f8bb07924e718505134a4b30a94c4254304f70f72eca38cf5242c2678911760912c2c589b9435246b9ee0bb44c28cf74a42c68986b88f3dd41044a824a51f2625e843caa8b615b28ca589c8f744c8b2361372867b85984990689976252559a2a985e835cab0951dc3dca18559ae4f84a89117a4186b844a3e51a820b728e2862e4f75043e9162cc2ed31051a622cc244bb09d2aca90a71313dc2f6a09c633c810f717a2ec38c4e9861765b85385b8ee22c5989892a9d95f083166559821662da6784487310622cb704f9ee13ea284692a2b2519132ec559a295850c9d9ee2aaaf89d8a751c5582e456d5525a5d86b8beabe31a9d86b97a7b89a08d2ec4ecc113b2aabc8ab38c38c2a555057c81276caaf22f2a29a1282308a39a11a26782b42dd5515511a5e54514535ca914708d51427c1fca506d235552e5291590f70b365494aaa06d25a949a12e42e585185504be8ea9085587b86788f9122822f4f709d16668ada46823cf707724c3dccf0cf23ea385697e2ccd3095aae2966b93711f51c90a3208f95635c579ee2cc4989d2a503)
(br 129
(k 7 13 0x11929222c9e8318d311f4643f847cc12a41527b97212267a720f72e4598a111f274548b15142e4a0a5a18626a9c83aab21a6518ab13e23cf70bca0e9a9720f20f25e92646409f34cf727a1d48c98217546435d3515622cb10bd0bd26e4ac6b9ee1ae588b30fe54a4204595e13a2c4ab2a425a2c4a95b4d1)
(k 9 17 0x1450d14b42cd2b0b90c12653502c49a966968bd027d452ae2a4bb3442752b4a41c69fa320ee1a27b85d96e12922c59a4e0da13e608a917334448a7e09f24428448952344106488a91322b4509ee28a60a6a1c6182aa87194228c9e9290a133c304bb16695a722721391dce34f4a920c5789f0b728c59a56146234750fe0954acb10b30a311e1fc3b33c4e49305894623c3f82e4589ee4f8830cf2cc2bce318624c5b04f8af09f2f45f8b13dc13e5c8c10af2a4509c630c4f455cf72dc4991616e09e96e24caf13e6083f9272324285991a07527c4dc519865c84f94a2b42aab989495a11e4f9521522b4b99625da421624f44f4c11355141c6509612562562562ecb712b27c27ac69652f42cc933042c207738c2551f5e44f9821333049104c9c612ab29429a85643996e26433d53060a56c488f83c99e9a9a29c82e4a71391892a4236549629e84a84f4b0b1255435c538c66b9132dc6913ebc9592a453c53a8e13e688ac8969452b2549620a751c9e9725d853ca70a72e413e3a94217a50cb109e97a5489ca4e7185c8509a61721e52d0a122c2b2598598f22b2519a22c4cf4850f09a9624b4256558a1852493a52a285887d12a56496a6a5d9a225a2c42ec2ecb14a4a909aa8aa08145265352eaa09820be6b95612a3b88f2ec4f87f14e1ae2f42f88b0d72ac2f4af24ca90930952ec0c627cbb2a427c50842a7a5585d8ab29c2ec254791d4c104585f14e23cbb14208b2ec9317e1524ac4f8bd2ac61a522b2116bc8ab33c4a467823559292152bc9292ecd106991d3dc22cc30a129c50c22ca5143214468a291e1d411e54a7a5d9722520cf22c24c1f44793e3c84588f12a549760d72a43a87d2acb148507)))
(br 142
(br 128
(k 8 17 0x2be4382b5431662263f99e05557c9d97524c938555794d4b1175254790a49124883c8da2144c846d1b31d7120627c13681ab2428b10b703aab23c92ab48b88938da254634d12244f4534a8a563442250326ac48d2849c6d5a41b49112a2562cc5450313e42849b1aa4851c545332864ed0326a0b140d3f049b1a8f9274644c86892b2263dc2d2898e34fc1564cce31512242acb10a1a9622c559191a649a06ba82ac26c9305d27c8506924e2763c89511b16631cb75a41e463412627d7d155492c434c7b92f2864cc26caa8b326a50d0315307927c1e4c344d59484c1)
(br 129
(k 8 18 0x14909b4e5512820af38c47c4d95627c9989da6627d1906ba32a382ad1947ca483a89f15626c12a3caa29c8891394f4930af13e2a2559ee60859c4ec4f8cf50c2e51f4e491096896a3e8c8309224f41d47194711947c7b8b49394f4c126451c1066b9ee47c4881826b87722626c599268c9522321122768c92613215f4cca3a324f83e89b2ac09551d695242b212ab49493043050f146968a91225883c815120d43244cf0b330424d2d1521334b4a09622a22ac3f9391528f9a202f4d724c59a661593dc9e867a6620e33d4707913627c2ac8538c184678b32940a338c870f751c9987193e409721561ee10a2a53d2a24987b8ea09512e5793b13610a559c6608254cf14a2a49e9a212a0ab304691432e427635c9306b9264ed4307192e678a187127c46d5f0b327a1f5350d717b21c5249f26c790439a2524a92c521)
(k 9 18 0x1520932cc2cc548bf2ec7198224553151095304bc8a91329a9310a92c414354446d392ec2ed333441521022652d1592d2588599829a95146438c5e4790cf13e46cb90e330c1e45c8619c65d8529a60792ec5c8cf14e9d89e8719661665d89512e27c1c4b130446c5c9593440bca9e5da7651c29c9e8b334ca948427e4cc5a4112baa66a098d304488d12521262c49588c9691c647cc10c12e463929179252688948d12a52d047c7ba7e4f4c10a9464305530b317a5c82968f92626c5b83fa5216e54cbb14316e679a2282244608679a29aa7216e2762ec832dc3b89f0592b44d85b9665485482a65d9525b854926564710f710e1624f8c31e42c4810599761869985b85b936718549ee1ee2ec9f3044cc2a529344254c4826c552c4428ad33c4d4af8af9ee10e2053b04d9c66182949b33c2ce7b827d3b2521d5790a94f43f8b119e5b97290a26022458aea47c4ad510d75a4c15044fc96952176236968c49592924a52b0cf44cd1094a2626a7b8959530bd24d4709b25628ea195327c2142c4c10a99ae54858a965582b4a89672ec5599e026c4f8f22e4c12ec4089330c14e2865c823846c8753c554f714e54a8e2ac304c30a533cd348507)))
(br 151
(br 129
(k 8 16 0xe34ac2e4ab2369c8b113a514a4851838d3913e6089c91334487a5a2a250525059a722b24d84689c8ab2444294547c54424d1327409b4e51330406d1e5393322b209d4ad9951460a1e2722caaf95146d011770b95145e4a38a3a5a17227d550e32a5951791455f5a12e20855e425c4f858936408a55045ac71aea958933425e44ad8d09f5541755f4b91525681e4b1405490a78ab5e42c51b4d41534d4a095f136bc9613426341c6d0aea3062f5554e4136a390f2aa2ae2c43ca021ee38c809514ac5445885594b51c9983aa3e15657d0109b3dc38c5599ebb8aa8aaa8e4e4878a8875136166588a94ac26d01685594841f4a88ab08930c5186895624c3f89ba96a882a56b5b452d4312b2962ac9b9a68f89b059aa20d15451f09326c2ad5f0c150c30521404172a189315647cf702e56d47c30d370ab53c47d7912b59c26d4351d09)
(k 9 19 0x2420ad4851f0d70c134c0ab2cc970ee0b72aca08e60e643a3e0689568f8b328c2e4908a326d2b1511a654c9482723f96e2a2499661292cc24294956538989361262f247cd351d1b02552b07f2cc0ee4498e25690a3e618508b11a22e4ac8c105492928230468ae20a10ad2cc9b58c31d554b42fc9682b4a926e9486886895226a50972464a087193326a60846c931a648a722ce54c4e51b0d14a424c9b27e4ac2be4988956c4a44dd2b2742ce958b3a7604718e3456726c3451f0991a25999e84a2616630e2cc518b325c5388716e28d090b352ca2884884966559214ac1a2484b326a1a254cab11931d3308c8b713654c2b62da6a9c83045f8b716616656a72166a2a7e0b717e6384aa56157264b312929a2cca29a284a260d11664da4e25627ce304a9c67b85b8ab24228a484a4986142145284b70b72c44c88494a28a49860a7259818c26d332ac59857cb32dc1124d87f30c2dc57c9b24c5249c8a69828c98e2920952dca4a1213a4252914d4e45f521089544d146d01051953266898d31861a69080934ccb318b48438cc312d4b1531822322a684a26266618564a983c8599829aa967189082cd5329cd315b5ac424265011a248499a762d82dd091624f412e8084e5511712a257d012dc2145449d33cb30b312115b2cca734c2cc4245999e618908bd27214627cb918204b0f21dc9f0c65984e8c130ce34ac0b318c259011011ccb712b2324d4e306094e2fc484b309c966a98a9a262e644c2cd6731c9311918e13524cb311354c21d2b07f484c346d0f))
(br 154
(br 128
(k 8 18 0x132cca564c44eccc8bb47c9382651f5e45e48f89d8874ecb58c34ac7b93317f18689ab249cc10b32964ac44d074a459d4902ecb15fc4ec8985d913156bf84fa6610e958498c31568f98210e308cf4645248997923e48a8a12630c22d0f0a10a144c468aa19e5548f8c369419e8986793b49c24e47d4534c8184f857a2631d2b24415a2cc6d46422693887a5616e4ac2dd3b0b72ec55a3e166206a388993e13e618b71568c9829c85e4b8942059a522724586195f1664ec2bebc99e3c942d29450da2ac10e2b29d8d20d23e8a989d8a38b713ebfa320da24e5e4a98b29c92a0bb30c0fd5f09f4ec438f228a5598214546408b13e21d5915924c551e4b14842ce5652b0cf0f23044e8274795651f061979176d2a4252551)
(br 129
(k 7 15 0x9691f0c12263dc8d85594719e8f8718f70b92c2b29529c84ea922c4af9829d8ad24c438c319e17a308184e30790a5184cf2e45e4aa8aa972a88998cf0fe5445484ed79184a10b94f438c5989da1e5c427d470af8f2568d71525883dca927a2c4ab4840c14ec55a661861469984f9824e824cc318427299ab61863f88fa8e1794ec4385ca8e7184e8598b94b49099e13e0fa28ccf0cf2cc1dc7191626627c930d751c2ccab2c519)
(k 9 18 0x27633c5c91b0a30bf1721766886894652d790718b71261768d8d304994227cc3305650550953041823c8b94b5514e416228c718932a42dc6189f304a8a621c62645d834d4716e27ca909d0b32c4274a30f222c5d8b59331c610ea389f2a52d0a94e45c84e8bb08729c2b25b8b31322729d8ac9868f86186193a718998bb1c6589828c88f8699520b88a921d5334c6095f2ec29c2a4b8a3e8d94b06d4ed7909d94223e684b933c11b2a45690e27c618bd046d476844f97233c609c61762e55115f0b346c52c8d89f38cb10b92769ea4213217625610e5d93a4f4c11622e41623c815a59a8a4ac2eca29a24e84982ccad57c2565bad20872ec7b8508f72b52d07127ca94a44b42e29d8e311b4a4a90bc9c66086089d95f59d3313b1522769684384389f2ec28a9496eaf96216628a5d8a309d12d4ac9917267a3223e1a2678b90bb2a433d330bb0fe4ccc10c138c0e43c8c11422a4f706797224460b421320da0da67972276344a90b95148caca15214a0872b44f88d2a4a11a294a7210e2b41064e4930e31552be948a99ee4f45896e2e20fe9c9868d8a98c32762369ea1e15f5e49f15b058ab65ac29650a726789f06396756c9b98621e4cc588ad4ec5b0308932b48787193e1b44191610628a5e8bc8da4dc2dd290872524f8a193326e25236a7615b1622aa9493d0a950cb7049ab6b38b30792e64fabe172344cf12930cbb485131211212c4608cf12b0a12a42a5210912e46095613a2a44cc13e9995228ea18cf22690891045a422264f8912e4bb0bb0678bb4848709124c2a4a893d3042a4908c12acd304a95b1263045585689511a5da42274c3030c9d0bb27c5585d972608b15040954cc52490a365588d82764e8f2a884e96212d1e5210b95044ec2cab20712c4a905589310e2264193a1f42a5214a4bb34507)))
(br 131
(k 8 16 0x9f1869f8618b91625445ea5652430c5d94233c618bb2025548b0a12f42aa4f962908538a2a02424c7090a564ec998c4a8644cd1143071242404c31562424b53305da1226655a7618642496a262562f4d35644eca90a919e34454c21c5d9534ac9d91b22c46c21cd31524d84cc84a562a68d89589097a2a4d32ac4cc2a6484ab2869593e13e0a128abd85d93e90889090972a489097a61a8e25a2c254830c22d4718e9688993e61458433c61a5a27d8d0bb18621d554846894a0a934451cbd0d124224254855841abe2fd1b2ec54c4193b2be1a25fa2612d27c44986017d4f2a52134c93)
(k 9 19 0x4588717a29615f21c57d6b5e5472a657d5553c55a424c4a90bd2fc5044aca9024c7f1b4832dd55276176ac9521725e81267195296a4205ba8a4b52131d1f043a3628c99006d46ca91c4870bd50431ca322434c8d8909c6938aa84e85989b4842da5f91f2a64acab46c2fd3b10e28c939a22761532e45842ec5ca866993b28a9081b4b71764c4908908c2a825c834ca596e2ec51952958a09212f410e9595f1474dcd13dc48407933ca10792c45d0908ad2842f50921c484c3095a120bb1864b49f484284c70871061064f9a22a4a50d10a11526389d858a9e15a54a4206752d6705482ecbd59c871673455f054cbb272688a90d159c909ee4985e87f18e0fe4289f057caaa422be959060be18c4387f17611b20c931165681fc90a36599521092f428c4ace313e26c458429551d52108533c24257d1b1fcb90830aaa829583997a12b21ca9172126509120b34ac594a6a7210aa281b5394844e52d04990a4f8a90891525d9a213e3444aca92c4b744c5c495a3208731c6882cca144c24c8986887b92631d1b0b113e10e6396e4e85985784590a1e40f2aa93e23e2aa8d966508458af1ee14228642a361863ca7a08b11b2cca10da1e48d0b32b458a4216e5141fccf1861421662a88d1212945686d121236458f211b514c706d224554d14e416e1864ca5613b1764e9a2068a3e518792365989592723613a5288995a6392142501))))))))
(br 123
(br 142
(br 132
(k 9 17 0x1730832a65b92717315335c868c6106548122515532923188f8c516e3983e84bcb094e47d531552e695aa257c5b8e69d8a395320cbb0a924c58c5ccab15e4d84f854ca92d65585596e2f626ca8a5e33c24214eb984a84f8ee958bf2ed3b28c54c318a2ac6a581dc5b94614128ca909f2561223186291f0912fca32f42a53f05492a2ac4ac834845cc20e2fc7d2ac25455a564581465ea3e4983e9730773145f8a90a2aaa8388312135c35d2514947c2dc2dd551220e623e5b8bd1f42dc3b8bd314548d74acbb48c62c21d070c54dc838bf2f42f48113652c17a6291613b2a4955242f49f0a9a4649c978918bd4dc5e4809734ed2108397a13e3b8930b725e8fa1a17e8b85f8c505398a9d8564c513b5ac4ec8109d93e918ee2a21023b94b4345d4a3aaa14712cac83b8bd1452641f4873141f5230c55541f4c6902a482425498a2652d05395612e1464196e8fa5669827d2504f9ae14733c8308913b3146786328c20cd310d2ad2b09707b28c558d347c1065c86495634c2acbd1822bc1b49592527622c4ac30a425489185ca823f82449f3150707f1a607f156a88459a69191718a5f8a385295624c2e52f17e28e1ecc522e4da0625a2c223eb194925a8b92311f16e27d530b8a5a1f45c4c514545c0fa10e6292a0c52aa3b93e2f62c26292759d3b06993e21c55a922a62aa8b84a9515ad1f4ac23e0e2579561564ad4722e2965b88f93924d0d0b92a207327cc517e0e2578488d328a304368698c6558a30fe26d030809921e41d41265792a6089b12d15e6285b89b0ab40c1e4af1374ec205492e42044f8930f2324ad484e3)
(br 128
(k 9 18 0x24c5589f0a52dc27c12a3e92b17e47c6b956294c905fa4e26c990c92066287f2a2126528a88f645cbf13e15627ca703f9565686295e2f231431499127224b103ba061363154533c1e42541169589f06945d45524bb2442fc55c2fd03515751450ab091126a49290f21ae4c93e0594d46989b06b932164aca8a0d326a2c89b2443c835c9b2250309907192226d5916e868498ac8869324faa25a82bc4d87740c29c4489893641c6b93e0852645c44ca922dc6492a29229225d3512b0d35249f09f0d31362ce5d8ee47c649572c28b92951454455c8199226c3245791f262cc84f5891356649909f0ee265595d4c107d0d326a898899362564ec6b9560fa5d8989c607734c7184fa9232517097864a76bc96723e2766b89b0b114662a068a84284f8f224c49c6906909f2d55909593e948c492a02bc499162ce315035642bc27d795547913b1c640c3f840c793145544ec1c8fa6984d8d324d4909b8fa1265548b0af0d30d2498da949620d72c441849c5b9623e89d81f53b2dc4292725440c7f0790852064a81dc9f1f4c50899031e45381848b1f44a8852944c4ad32521)
(br 100
(k 8 14 0x244389562625da562461dc5da6e4f84d4454bb17e1dd2b45c4dc27a9d9490b747c4b53145c10e60a6a17245d2138c1c617e4c5492568b84c5174b42a49095e24d1b11b0734ec54c2aea993b27c54ca92ac4b49d84f89a8c62ac4ec55a56a8a461211525d92626a2a6908ab38d070489764e4a912d27c5e53b2c222a98a6a27695828c6305d9529d854820ca91644d5310fa4989a82a95a2543e93e9085485d90e2424f84f9466284f93509f2a43144597e8b822456926106224a30b110e4a91704392628ca92dd13057854cbb44c524ab0ab4cc2528994609547ce34e463457d2924e2dc628954850d0c50b1302245350c506d5052d1153044ac6286b9554d42ad1f1352922acc15441c41794cc3ba829695226a1568f8a911f5e42aca8ace23e2ad4f2c226a152af8c51828684891f2a2a4a7222620e2c889ae653ca88b91135842a462a1a1523154907713b3152b48503)
(br 96
(k 9 17 0x45c4d5894f4589515d4205150b923e2f426c5b8932649aa3e55426cd726226626c4f5030fe54aea11227a5caa2a890d15220e9385d48926424e449512623a88b90307f2a53d1510892a4869720a923e8190d63422e4484da060b2204b94558950444c5e90315320627c95a2a256c689885ea06a8ab210311759c2053113e1125e895aae8aa9217a38c998d327646c2924c55f1474dd1522e1b454a5227622635c41c6b9134a4bd0bd4d42f52b095b124a88f92945c2564ec94a0e2525eaa21a649c4da92a289e82a4bb23638c8995e0f62a25589b40c5e89588555c4ac4ac4f89b40c5cc54d0344c44c958a9aceab855a6e2ae15257a6212e2aa5397aac89e8a74ec5cc498434d354c54d2b10d38c24c71a2a1c68b81f50713e9188ba7609f31426c5589f34c4986b90725654a06a482a5492ae09f21455d4715225ca4a1a26644c718711ae5e93b4a52107f27e46c2f55326a4844d82ae9193b4845e89da6a152a9a260bb44c2ace30e326c26a3b91f2fd170898a886d46d9f0b9a36226499491a60ee0ee5794938d8d0d30af126b9a66296122718b9a668f85daae8681365897e06324c45c9b2bc48426cbf34c4344d93e10d26c26ce30a947cab40d39)
(k 9 16 0x16420c4d89f1266b86b89b3142ac5d95311b4cc6989792b40d0d4848f88fa2e09faf233c46c81857a4633c4918a1262eca98558630f68dace15633c5d8a99a62aa3152322d212768385689185b9792ed1b25424c8309f3144d8ad13b1ae94862ab29084d8bc8ee20c628892c22b448a722051309e89e94a1566b89b09d96a12a20c44c9b15735c5397615e5baf210a2049d8770f662a422428ba621154ac34c8997a17a8b8899522264ac8b13922e12d45c9c9515249488b92d2a53120622618a44d5907941c30aaca6e2b254838c59d031671528d92341c35c518b70931291f4bb1360791f49f44d7904dcd34549191b1c640c24c3e89b2060f2699671c683a921262ec4d854a4646c292a99c60f21520af54c795e45e5231735651322eaa889889a7245c45d49139093564a494f14e4aca94c5212c419e27c6251729296827d9913b22e408aca928a8a3a1a2922ae9f88f8bb0910da7189993616e5851345c28e4d84d97e27a6b91323e81840d4714a2dd0d4e40ee0b25247d15a4888b8daa284f823e4888693681847cbd634ba92d12d1845d42f54913e8aa7221a40aa212d45ca888aa5625a44ca90711a650454889a720c2a28a3962544bd21a9484d85b8af84a5574acab43415627d0d2ec1dc969a62567184fa4612b2ac2944f8152bc91655a4626c48c559c61562bd2322c2aca4a561a64389f1271a6314e3236a9a0e1c62628da2e08125c4f9170d721c45a7608103190a5b9362f40c65b89f10e5785b95a1025483f84d9532d65b88728c19e9683b89b45c16c9f2942a44ac5b9462ed23069a720a928c4f85196e2be69af29da2611619e2bc4faa22364ec9595208b27cc509710e6989d889abe544629460ea18c4393615f0fa838a525620c7188693610d215512ad03484b9)))))
(br 128
(br 139
(k 8 13 0x12109585d8e34d4a194a091295554e48a942525494e49151c4553516e26626caf05d92238ca5121182649294c42448f85f85da522848f95721450842a06484c920c5592b1362565d8e34e4a5050c91256bea9218a4cc50c994ed450284d30af176a4a864cc2e64d84f84894521cd309b22d2b12b15e284ab11e1764cc6997e61cbb1562143e8a5055a92b98a493611e11e43856c8714a3ba76156509c69382b53504e94126221545324305892ec5b91f15a2846095509b52c214c096a948948509291545685da6215acc857cc9624b9a420fe3145f82e9161365783497611f2065285d9034d4508418bb2bc4d922135514c102b4951e46096e9ca261222aca284d8b70b747caba2624e50c45a760ad5242dcbf23e6985d8c917e1dcab8b738c4e49792140d09)
(k 9 16 0x10d1ae0af434908a103b8e68d93610d54c9d8319a226e4f84f93621d731534dc5b8ab4acbb0d12564345249b23ea18136688b6a1a47d1b24c12a55a660a71361dd2b26651849855a2a1dc8d80eebe95949d2112111549c1dd1b21a68813690a624544553b27ce30a19c61264249b0e3136528848ab51446c3b8c54ed0302ed3b48471855a5643428c28433c4ac9f524d313920e454908d34ec23e48a66296294a49c69388f8a509f454908c94c426e2d69592f23e819310bf15641c8fa7649c49c8a89ca86276ab8a1a425d895a6627649c5044f95926e8a893a1a116989c65784a84e43da7609317e9da2a47d030518834544c88b27c524ab1214ccd709511609357ca689954c296a990e0931652ed5f05515f56ca592b40c106498a12dc9f04596e26e57c9f312b5851851a0615f20ca595e2be52c931592725d99e0a11922a8b50a109162539182312564564911324e5150528b0af2625210914545f433d874e59f0d330e4dcafa8a2725688aa629da269a8a281f4af1550af1b4b10792941f49390a2b42ac579429089d1554244242ac23424cc9424424991b4428a10369922852116a868056abe9aa26a286b8c14e4514aa88b1762269b8899a62267192b1611c64ad3b4842aa578578ab98286890a768493e13b4848f91b15f15f11f46c56a8a8984d82d51351426d1b093274a51652769c89089796a304af0a592638c274a2a7647d0934529))
(br 132
(br 139
(k 9 18 0x17e24658c47c5b90695898a7623c44c47c6748fa5616e47d1317a2869da8a11f5145152b1dc276a297e17e27218a9d89197a8988a9232aa5145fa5610e18a3da3e4884ed430771a228ab092d11e2aa5f85495a89a425d8418534534aba625794514516e2a4689312d64852d12d205130af2ac9b04b8bb20c5585d8a92921825d89127c458a915a17a524971dc03696e259068fa5616e2ec34a8625627c27c5488b1dc9da2625612d20cb710e1ec458be12d2765288b0971065b84587f2625697e2962622042aabea929594326cd306992d13b2bd131132fca48a588b13e4ed4315625a4da060558874ac5b1414848983145b4c41432ec514bf18a349215240872dc6955c5243f945141454869552ca55c4d03d98a0cfa9220491149262a29212ec34c9713126c2645297e2da13e62aae3b834d3b15509716cb70b190621c2aa4b8e616e5fa5608724421c52a8a095514b7155484bb16327655a3e15529a90a060895045b8d10c50d32944d85d96ea284d84d93e2aca91021292a451cd30a93152106d17e49c514c52741525596d17e315574b4e3)
(br 145
(k 9 17 0x23e126898bb0aa922122c695e55c38c5d9454b41165795b1271dc5351f25a5186286058b4dc0c69ba862266b8a887b17624c5ba3e1ae515072f418a5d8aa9c60d109f44c9b8bd2ec344e35142a49b91f2ac08d24d131ae2ac44ce30bd50c9b85594d47c9109295647c4ed1355d3f0bb0469722ac5683695e33c6286b804aa68ca4889d2eca901dc910d22bca91021c66092a1520c5244a30a38fa1472449c8a894724a3f91e29cab13720e29c9f0ab2b4544d7055a8a2b454892883aca0ee8a945244204a709128cbb2f413917e5196315907d20450d312ec6309114e27c3e8ad15528c8d15268a92045af6116a29a60e622cbb1461464a48315e34c34c771169d8830e32640ee9d89928c1dcbd05193117b5247725a2bc1dcbd2ec29c7185e91620c6ba524f8ce976468a916e20c5548b13b15e27c5bce3106a184b55517a698a1840aaa5184c84897a6b8a2a62318458bb33c2bc0e619c5391a5e8830a891a17a6992a09547cb71514c45842545eaa24c4969160c6549569585d92627c27c7195e4ed430bb0afb1aa1a2617b13ea1a8e2ea2b650cb9a8e9883d95b35c2a460a920a517212a4a4af2b64584a49315e3d89894914d14d0ea57d8d2a24a4af14931a3b976aa8a393129255863d294ac4c45c9572922f438c2f4bb34440824cc91fc14e5e48111a25455982a2831823c6309f2ecb90c924c38c38c8b57ca495509350c978952ec958499ae1ae4aca32a423cab0a19c6262555132565b81dcb912a11e2e4ad25669852852a8262a5a9083d94b07b0a34ec5588b4dc0e64187715e0cf2a24ecc528c698ab4ac27622c68cab4dc35d8b0a8956b984f84f8a34dd5b23c1922a2675472565589312511a11ea88c11524f8d713729a4b4af0c91512bc69aaa14727cc541c18c28d2b1374ec2da4692514524aa89565f8245510f624a17a2bd512ac1ec5e8468a92aca347d03)
(k 8 14 0xbd0c78af54cab9561532ad1f0aa89595f514bb10724c2eca34ec21a3449596e2626785e85e8b617aaf856a425d850d3b0b9044a5a6888b2dc5489b85695e20c9f02996e5e94605d9125e89b11628a54d6511628a9d95713b2b55f04d95a2252d344242568832a416e2a8bf13633c1555f14b4c50d24d130930f621c48449d0d13e23e9595612763c4852d03695e5594512b13eab89351c344435270a914b3451f054a3e44d2112d2969f815eaa9a210e2bca94ac2d69593e5b824e41d5525a4dcd102a4af5552b2429d9c611e28a4ecaaa562a68f85e9524b41612b4a3a5a4ac51d5528a9088f8bd0bd30454931434d306323e23e4dca70b70c935c0b71cd730a72ac54d372ed2b05f12b29c9ba8624c2bc9b09b84394e16e8f976256a18d71365184f81a449a924b4a91252565d427640a8a4b52114b15623e5d824d4326c95a1a2f4d305c85293e13e548ad15e28e6288695624c9b40d2f)))
(br 138
(br 148
(k 8 15 0x2261565c92b07d14e35c4788987196e2d4a111215e4c9310af11e49c44c9b073136988d7304112899071371ae958e3324484718898909c620e5da76136868898578559429189b4acb927c2564f895a628b8a295a41c284d717e29c1e48f09314648c7d25658883927226ac84ec69a461468989589193e7184792309f38c48d2b2ac1fd1b2e444c25c4f812c612acb90bb35c5091207f14611e699721ec4993214544c2ecd71232bcc12f409095ea1a7651498816c9f2e44d8a312d12d12d324b905b14626d2726226a9b9c64ac15e2562bc49a869d89ba4e91824c9a8ad0c90f65ba7620c24c5c4af46c2e44988915a274bb2560552625d8e31064f827d6b16533c9b44cd1)
(br 139
(k 7 13 0x770bf2ad3b3125da864ac8f88fa82595391430bb0c69c8b695627269a765845041366853d24a47c47d41514b0a420c60c54ecbb0bb34c2ec83064ada5589b524b9069a86176718a1a421766492b1230bb38c558d314726c95a9293827d5313b50c2444d84da720832045b9728d84191b2ac324558c11421369c8b707316e4e42dcc917e2ec5597271840851d4926c27d3934d31)
(k 9 17 0x1412e243454c9f8a08b91368185ca1abc88182ec95972688d76643242ec5ca7e23638cd125623ecca620d32e434c7193e2f481ab207198215e958a10af3255905da6256413e4c4e31360ab2a21365bab295afa192a09722566ba420ab43417d2ad2b53ca2824caf28a2f51b07d1222e638c9f126988988d14ec26c26cb918a8182ad1b35c2e4d34e40a156444d394844889910325638c8d95e16e89a725440912bd392764ad59020c50a26aca42282a484f895a929898213e1762dc9d828c5089f4ec5da428984f9134ac2ed1b043a2671848821d2b27cab13b09da7257ca0a261392929d9ae14255a0664829e5d91b2bc29257921272242498a34ec4e42ec2e25da722642451b1394ed8113b5b513024d3944c4dce3514324176648cf245313453506893926c558930276499ae8189594620e20c6b9769a84d8bd0bb34481a3617269a8e2c21134e4bd0bd4fc35c57a920d32f455a562264086ba062060a14ec558a98a99564ac524e314934cbd05197a34c5d8ee0bd106488ab97634d3f05f85f8fe47cab12b28c69a069c97215a0a34dd031031dc40c8115f0e34ec27cab4fc27c0d74ec9f5445584f9029599220627c15e608ad0fa898324af49c4089c8c92562bca1103176142518ab35c284a496219e14e9589588f18c20c9589d9c64f8235391c62b4418d70d74ac49c9f2ac24e4ec5793e5d97290808f49d4323e5d85ba5624eb684192758c15e524630958c627ca30f640c27c2441dc9f11e578958a4a865c97623e49a761392ec4e4931435040f6498a1976bc85049cab65189c9415851334523)))
(k 8 19 0x16d31254a822052d1425c4ba9811472362ac5092204895ebc9a25245a93102ad39292bc895aca60868848ab24c551131069a62524b91413241d43b931054a82344489312e42e5271ae1762ac2ac4f9c62dcc94e42ac5c85d54949ca08d7165126989820932ae4d94915909b13e2ec3b9523044c4a119257853cd326209b40c9f04da565597209b38d2711b35d214bc4e4908484a7a5638c9712b35c9385ca26172968648959271922ecaf12d1763244f8484ab4acb912b35c1e4428b50a12b22942dcb909f32521139305131544b44ac24e558a796e27ce32bc14f544aba565c8959aea384ac24cc1545314a40aa122938285132e438c4787f0f620c16e89936688244b90bb325314e44c4689712c22622725c899504a4852c554a42ec5c8ab3242d44a4d126293a5a2722265c9412522921022a45c98a4a53130517)))))
(br 129
(br 142
(br 139
(k 7 11 0x589162942864596b50c8d90e5f83999e0e60ae8d84c89659859ccf06311926a4397e10925c3b9669d84ecb310e12e21cb114a22c7b05c92107d2c47b07b2cca1851c50cb1202b59164f85c95514327c568bd9920b927cc50972d42024f94a286599361012cca393d05f8fa8c89eb160968f8a391f21c54ca393627a1821164b44aa8e8c8a559cab)
(br 163
(k 8 13 0x122589261161192c47d13b1648f84aa1a558a78529262d44589b07d21a47c344c12ac9719c5a98a34d1b13626428c90849962254ab01c4472325593922c12e19c931469d8698c512a2e424c258e22b84da5e578498b12445a8a51192e47b0a3122286484b122c58421a3144b46412d5552c0b488ea794b22c338974ac08b15c338591f46995621a41c239364f81648f8e212a47c5c88b34c2bc8fa320f22d45c8488b524238ace0992bd0d119222484485093144ac9da86678bc860a3e13e238894b417223a1221411cc14642ac15111cab012d21544af59c4644853527abc8609190912bd1f1c4aa82384592e0e24982f49f43c2ce9d8b6a1819b50c3688e518c10d12ac9b0a50472564e47d13913ea184faaa1792e4a185c97a1262acc10c15554f34c87)
(k 9 17 0x25614b47cab286095244a28b51629f90f13f2a628c4718c5585a49b5b44842bc471512ac710712fc1369093934d2f0bf1361a6979131435455321c5e4a19551792aa17d21d4353c8c83ea7e0f662a7618f33c97a3e13e4ec26d2f1dc1ed0f61c52c4ed3f23609346ca78a1a762424599e1624f89b0a31ec146a790d2ac2543d8930ab54d1f13326a878698ab0a889b1a64ec7d2aa19e1469d825a962a66989b50d4f15125e29ea18a1aa65f892a1e0a0aa64bcab47c8709b0cf16919e2d53f093202544305254bd4b0f646c4fc16cd34ec8f8eebb8bb88c9210fe2e4cf12b314a189b0ee15612e49aa614118a4645592e1ed3b04998a9789594b16b0974642fc7f2ac3d85791924c2ad3b0cf15e24cc50cf1269784f4ab26c670bf04ba7624c1c44bd6b2b254cbf50c4bc7f14625e47c2e4aca862225899e25e2ee8f95613947d19012150d9b28d2f1824d90eb384882c4b38764b818c344974ec6985b0ad17a4589f9364987b13b05aa76b38a88b3a76a588f93553c14f15d6b2769f95626a2124585048b48452d3b15112e20c3250f1ec2c49d95626c9f03193b14327c4189616c3d88b0a546c52cab33d07)))
(k 9 16 0xa38e22c41560a34dd3b45501093101272a78873044dc9d819e80a9ec08a395290823426d4f46c4d55909108730421cd10bf1dc4d5374540ce55a1a9795e102242ac8409a2136315390a31512acc912b01ecc94dd3b0a9a1e4ad590c92ac3254107f13214643a729a84094711628e4386313b1ec43c9593928e678ab464b904b89f4842e49090e40413746ca194a22a9c880a6a4b4325250b94852f5143249a8d109b93e90827c67a6a26c69a0213e86821e4989d93e83887465132121522644f8a505c887464504a508d94a2e4548914e4275350b928e9692504b95b13613634d474652151409b2d42e44588111e1362e4c54649f09f20267821d012fd13026c8713550426c4f8c94842046497e5ca2a18a3046485c90e1062cc5246311b21c4dd5b13722c2ca8c9565f84d8408c927c4ec4597e8982042e4610b927d8d0aa9723a826c9f0ea6482acc94045c4c54850945c33c33d330c12a24683056d524bd8508c14d427c25ccf31451c439374e418251cab26c27c95a8e256438632f42fc5ea5e13e3d843b0626e1369795107d256a395624224458ca3a6a1fc51cc52726789b813643a5aa380c643a56978b19391374ac1f5472ac0c54ad150854b4cf5648b9722a2524a88792349c84f947464af0a50a528414257aaa14a59a6a0a3937284af34c2a2454af12b4e4648305354647d0d313d2aaa89221620ea608349224e48c8c93144f41569e98249490860a6a26e26ea889ba7a13ea494145421c5189f4b4245392e53b0a9a6e22e9785cd2f21c2448bace55c19c4383da6e19e838b48b92668ba5a12633c8b86288b27c13e8b9369086991710726e54caf30513034d6916931451a5a5248d851d5529204f8b345d551569ba422aa33c33c871474ec55a562722a69ba2a276276aaaa2062a6ea983d8d34ed2542511))
(br 139
(k 9 15 0x9b2429893514512f58cc314a2dd3913228a6482fcc95d450452ad29389092746426c624b70b72729085f94128a938a2a328982fcb309ca4e52a120b894a465450b544c5a53122a1312dc4885b90e484a296e2645f89f1312d42425bad68986494aab90a28e17d1662e8c91a43247726a24e09b1cc5ac915142fc59a2a10a5a8a99434851d1452da1dc2548687749c3044ea6a22a27490992618568770912fc9084849b2153102ec5d5aca382e90d0ee5fa12a482dc5592a17608e34cab0952dc554bf21c50c5289d12212a4844847d0b750c5b2624b84a8c914a13f212a28d24789f0bb28e324254ab17e0954749896e2948509508f0bf264c30b74245284847d214b3069ad625c5d93a4f8972c45a8c31669a85a89d12c27293909294127212439762124f8c314a6485296e3ba7613625e4f81dc485392924d84da5e2e8b104585a9491753110e1e44a9861314e4a506712216e3b89a9162423241dd2f122a49929088b0ee2249b17411650cc313e4385a96219252452939255450a189ca6a2dcc30b52953b08b19e1562425242355522cc31211622ac6493614a1dcb705b8a52769c93513226aa49292cd2708b26a2d44d5450d310d2dc2d5351169c84d44593b4e49486199290834c2dc7f4e45145a90a2449f05b9864aa26508284c912722615549c8993b29498a7213930c5f9491272c49113b08a92210d244a9955272baa4e1228980da8993d26c5889385d9362c4914c4c115526a24e2fd1527511)
(k 9 16 0x5d884a561570fd3b1351ec4d49312133c568888ac9374d4c30a2a6a2665b92713697a6a9aa9655c6986996e26a9b84dcb50b1484ab8f625e1374ed3522255c4dc58a425d855c9f96e4d8285292222ce9a94b0b727e5ac889a611118c3b8a14dd2b27c59c4d52f0a12ae1dc176b98bf4bc26c952dc2dc2ed2f49c4549989a95349ca5986868b5849816caf33c5915722224d530910e24fcab84987709316c3dace9d82bc5d8b71644da5e0bb27626caf0b709d4d4ab8aa5b8554ec9ba3a49c674b38554bc535571dc4a485135444498fa1572dc33c2e69796e57911126869a210d26a2569b9865ac54c8709a9864449f22c2766886893f5145a52113b5542dcb30498499862945b9662925952b05c4a696eb996d14d5945b4499315250d057ae65240cc933452f09925615e16e499a222a86a8212628e6789590e1266184853f14f5346793724e16e97ae62aa5241ec0ee608790b73249548424c294b73453b09f96708b21aa392649c33ca50774bc132869492426189389521c3042552b16a0d28696e57a3a2d24e449c9d826cc14bcb312b22c4e45251534416e9c8cf12f2e260a1a88a3609bad6898514cf29416a2644594214243986159514b493910a2624889a95744c14610a5d90e938959869784f8b321233c22c4bc9f12a61a9a1314d44bca151c08b30c5a8b3284848c090a0c14d42950d1a224e30521212aba520aa90e4d52714a25622c4d45096661a228782748c84ed13192192285594553522227622a9aa924a432451424c439829a9112543044f9160f2292214c116a1491472bcc113e9485792a09313e8e99212722c49d4529a5084746492630c1162ad5913e50814267ab257a6a9085290911924c484af127242aa84f8cf10e30245433d212bc52a6a1134d54110951c2a64982d47712e24c53a762766784ec932ac4ec12a679221265a8439561569089a91951caf4744551134507))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, true), (116, true), (132, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, false), (118, false), (133, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, true), (126, false)] ++ [(115, false), (121, false), (124, false), (130, false), (118, false), (133, false), (106, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1.result
