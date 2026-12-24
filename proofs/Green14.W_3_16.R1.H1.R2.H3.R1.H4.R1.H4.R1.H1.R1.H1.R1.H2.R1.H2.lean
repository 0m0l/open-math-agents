import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (2, 1, false)
on 2 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000440004000000000000000000000000001, 0xa0018000000000000000000000000000) :=
(br 104
(br 132
(br 123
(k 9 20 0x4f42cc6595a1964087d07d2e40ea514bb14632c63843a7a0da5794213d276514bb12628c1d4b324421608f244244752ec65a7a515492e451a562469b85d96547c5256108d12f5255d09128aac88f8a4a2e11a91aaa09347d5111725ea684082fc5d15aa8848c4d234135790e30e31dc31d231d53124e0812445f8489760ea568469729293e7c84684d8b33044484b88d2844944ad311234fc4ac9d895946a789f1de16615a698c11b226257c91976a29022bc52c4eccb116276b984bcd324c4d8b317623e9189d865a624f50b0bb2bc32c69a66478958d906b0e63123c88115a698698fa26242ca30932464d8998810813642349309312f4ac988fa5997207b47c85824d63093196b98b293d28d2b11f1469189f84fc7512f4f52b2cc27c1d4ad12a6998e0bb29658d3102b51f494b394f1212ce98a7631a4ec448468a13642856515726257a560ef15e9595914b5aca3a7a14b47c4b89e8d92ca95a7e13e2844a87515a2e2548aa9652e2959594cce32dc2b41522353315e5988b13324c2bd230b315a11a489362462bc6594625e11626c1b2929669b892946196122a4a7a4c50b14926e11e658af2eccf0578bf14627d490a48cb47d37246024457a76a48b916e8f9c649c28a7189b19d11f11f24d492ec254cb15e95838c75151624235591929084988d1820c24a839891989244578b7544254488ea0c0976a89022a53135421e3bcbb14e2461c64a8a98e314c38cb70bb23c0fa234bb514514c908f304a113318245c20459a562426483bd2b2ec9314912e304508a79462ec49cef12338c2ec9d94e232648ee21e284538b716f1aa33c49952232514c932c2462dea18a1aa62469990f23c5949ea56262544d505d87548c95899a1e0ea3e4a1133244e32bcdb)
(br 119
(k 9 18 0xaf2ac25c2e43995e22651cc70af50c2ac2acc74ac31ca324c24ca386398627cd302a4c91170e6618a296e49a661a611e2a616e6386395634d1f24c75051d2b09147c4995628ca193312b29617299815631c5b2342e8874f41262d88f90e3a85089115e648514a5a3e2ac99aa26185589991e6d94e14609714627a63a3e445131b6678938b0a424ccb69550914c44dcb7a4a2422b69d851d3b2aa92893a9a29a2768f827d4d51d310b79862046da861432bd3708f9551555f4b69714c4465594cd8d092ab212b26e8f9332b6a489dac65342763364dd33286ac92f484890db12709f51c8fa6215f47c4c51129297831e9391e4bc51c93aa611a5ca662b2325375e44c49b88f9132049089294909f19e276558c30c91594dd5347c9108993347c9da5e23e5249092526e16e999432b414330c4093347c32454d4544c276c4a5e508a4850925204895444ac266478db2ce4ad490db1272ac5b8c94ec2442ac7504895664823c75144398478479562dc892bc2be3985b8a991e31c5c986133244cf0f913b15eac92b2ac2a4c90a497224417267a6640a3e09b23458cad0db25417246aba88a7a5d88893d055a7a52450a8e5455315e5da7a2a6a2861cab956a38a9ad616e4f461a9608754c51cb715330d2b47c34c47c524972ec30cc703aa4228ea89572bc2dc30c55a3e98a7615230c4092b1721864ac9e9228c85789e9522242929d95a15e95a4a14736c47cc350c2dc6184ac9711615a678549568fa7e2d629a564b71b633c25d5328e99849418657a7a5342dca3a7e8f9190db15729a5b8cf1869989ea560ca0ce28c8d0b91f427c5594214b234b70a3af24f44f95227648a628981ecb7156156578578b72ec284555114ad370bb1591426189e9314442ed4743ce3)
(br 113
(k 9 18 0x2bd230618af44c61d0b4fc48d4f10b11b51c25c9f93e1361b41b2c5a7e9189191b2bc15e5e51b18b2562bd2353cb709182bd2353c2047c857a228d8958af4fc07d254af1232b255d3327cb7046d752dc5394942c2bcab4dc244a38af1374442a451c8b05493e262488ad2bc2b4c748c4dc65a162220af2a451a8e1312bcb29221374c4ad07d53c15e98a7e8999e1710872ee5d85da2207d2455915951cab05c9aa4982887916f12648c91075284c309d9472ec2e48109715a2e425cbb0b1976a39f215a2cc1dcaf48c4ec3b90225d8f09113b25c19ca927eac8bf96f2ba58d3712355c2e42c64097615eaca8e5589d94724c254508b94441cc2ae9191610e5d85092e15e499864f85c83a88d17225448cad09f25cac98615aa398e2360da4387326612e24c548a112a13b5d48731c21ca309734c21c2a4930e50672e48d1020ce448728a325425c750730d324c4389d92e568be12a2b4548870e64781523ba664dca38398874acbb0a90959b22a4731762ee2669d94725c51825d5752c5dcbaa6e0e66993e15a12e7284a93e51c4dca397626210e9ea565796e0439ca15eac9521d42e2564af14651c910af0b918e147224af2a49f04b8ce6149e833a96312549452b4cf47c31c25c2a4a316b2e51f15a1366584cd2527a4c4918872bc2e51102e94e2cc48c2ec912bc568b9091a3e524365592344c4919422e20a1595491652a69e895444c309b97628c5791135423e234c71112b45d83a8d52bd4714b28e4fca294927a15e928578971124f52b36d0f)
(br 109
(k 7 14 0x46c5382a457a7a0a723c4f53f0a72fc24cb295e998b28a72251713d49c87850c5989e97e8b893a4615e0af4f4a292746d2b093a7a2ca45d472a2898a2911292494989271270b316e958bf13d24a3b9134cc44c46d3d2569d89293d262a3a1e5d8204a11660a323ccb15719693850a2e24e46c6a94e21e32cbf11724d0b05792224cb314559c2448f4cc938919131f42bd2511321e988499020512a489149234cf)
(k 9 17 0x15911716e14545c9f17e15e15e5b85593e8f97615e15663855a3e2565b83e8ab51cd91330568e68f853a222bc11a5c9b210e4948909f2924f46c9f20bb4442ec3aa3e1765784894908d2e429c95364c314727e51417e5145144fa6e11a1f49b2ed331372624f4a894511f2465246caa659898899a3e61848cb30b33644dca352c4445985f8b32b6a49450b3494244244a311a2241cc8b16630d1f46c1764f8a913127a518a996628e4f446d5113d2a2a9854ab2578354af1521524689793e25c4f49b1dc15e48831d2527a54aca15e26cd944ccf03d8ad136224cf2ca19e7c86490208933c26cad12a5b8d518665a1e1ca292548bb0ad122117524649529e897933176b2887a621660812b4bb0c30e629c9103bac654c6395627a4bc9b8c928c244518b922c49424443c39891564244ab4f49897108927aa484899254a3e0978ab4948983a85d4dc910911f42b25d8b914644856537234d90bb14650c639270bb2ca63a5655c8792123650c46c4a8ab4dd491372b2594525552a2998236a7a6649c2dc31cab4ec46d430abac2574649590ad545374941568f827cab4dc93a9a0d50fa23c4997621e3982dc479762aca10813346083549b90f184a91792aa524c74c449c87864a361769b86495223649cab0a717e6084398e9e99602ec4f0ce51d1f2de21c4788fa5e13e13eb792f31cab13143c5f823d2f15947c5651708f89f31c31d2b17e45c9330c49424d3d1b222e6584c56f16f2ac2b4c713d254204b947cb734d0b)))))
(br 102
(br 88
(br 79
(k 8 20 0x19616e1ed3122206b364810a29027c835a32171464511420c623e3b9120771f23d8b94cc2b834c772245b08112e0b62248b8af1ec5f2321de166798d31c61c6658f203d8f27188f18c444224e311e2ac6b05323239840879284550e31211ac1ac5b0b90d9154810c61b22e4731521e84c40ee2a9b21963c9024640e632c7924c28c8c90e0f2478a91144c48882221a8f25c8134795a44c4f9232284ad1321762cc2cc5713732c558d30990cb0f6a386593522c22c579260c69182f90f13541c3b89328c8885538c126908908ee2aa578d91215a438d110f20f2989722d21166c9021c607a7988c87b9510f4d91421e638c99156222698a90a28f72dc791cc7d07d11711e42c658f71deb78398bb0f32ac40aa60cb3645e4909e61e67c9191de9b8535110f248444428a3248c5a53138c75)
(k 9 20 0x8b16323e438a726e49c858578439a632cf712e2361ee5c9372dc83838c9d91f21c1c4a99372bc538c316e7787b84dd032bc46cbc9a623214e4c95612323c4589720e3dce305793629c5b9de1ee41c778e322a4843e4778e34c55509ba06132719071ee3bc2bccb11929c5ba563a8c097d0e3624a2820698a8a594ae9353e42aa25832c4b0f92dd455e40f22e5311a6b48b48ea26288a1e06d20e0e638d1f16e3bd5111e1d41452628f91b5e4b889293116eb484c4e3444791031024443897248425d411312061967b8ef3e434c8b822ccb41c4b83c91e166126698399967b85c9de1dea0a3256811ea29712621b5190e31a646c892da4c579484a098101129b9315e521282515a914126a36a8c850c9889a114478550c22863aafa23e3bc44a8aa888108f1212dca28921514ec9a941262112a2890892c487190b22e1452250721e11277ad207b04723c438fa1de4081e9123dcb910b08c951282579c641cd913511e262468611311de3dc8108108391f205351431d5510750754c430a9a1b40eaa88612ba5351905b90211e77849996a284d55111e449f25d81963c8d34c48889290f14113f4847ca6e0f21f44dca91269884dd4f0934fd2b13708f56c4ad4547cb70a08cb16e6c892b125e432cf90b903b9267c8a112e16e54a627b87c84b97209092e5c9a61232048708f8ee7188189892647c8f18609355c2e53b1570bb5145152b47cb73bcf3))
(br 91
(k 9 15 0x11a6c98e4f8ab0c70469964fa1618e1168595a1f242d2b13718e3e429cd923444a0e19656976027d0b234578a932d0f08d1074ac8797e0ac9b2464a8a0e6189791f15a4848c8ea2424492b41c2244684688947cbb08997647c8aa2e0a74c48f8991122b288a1e24c2c22b48113247c4ec62d1f2e45051b42cd314725627c234266a09123e42151913b236a89762262645491713b41c4c50f454214408879961968da166d829cdb08794e618a309f15a22a2b48f87544c9308f94628a899121f211e44846902214504545192b4bb3bc52c4c53b1232cc2629d9962626d898a4e448791f21f2989190792b4232699324ac6ca8a0a9504b8979141364655511512342648f89a95a7ca361b211e5484696617f4c4ad0ad46442c9931c2b44c4f9112b08859310d925645447d0f2cc4ac9891915a699727b849c235132ecb29510ea4dc27c49912262564a884f9722642344849f224b288d8891d4224bb0b911b1569a9f28f89d8565574dc2aa9baca1512b29a9211374c51f056a6e2a4559962de4fc4ed1b24d0b027ea8a8a3e51f24a0469f29897223e8d8a09314acf712514512b46cf715f44c478505252269f8ae9352824ac28a4f84f8ee17d5508b4fc5645489f2a2504b314524a47a6e1354948d913222878ac9352ae13f55c328c491aa28ab855a6a265111114ad1f364f3)
(br 109
(k 9 15 0x23611244d151764cc4dd0b0a7141224137595492b214e8ca6615e0ea2bc5d8a74dd152168b85d8a727c21c17658c44aa2176285470ab1432ece323c08d2148f29c22a2255704690a24440aa230477089284bb1470ab38c85a9622a9393e1420e35447c89a92142cad53c14256a7e838a98a29371531594dd8d2ec4cc899275e410289933544146498449492ec2a45049912323caf45413b5449991722a4794e14b27e5693314e0962564dc9f12b2b423d232bc2b4a3077142226458af2ece33bc5242bcf90f9594524524991528a858c57a62264ac81e454ac651cb28508a92bc9f91b524e3038caf5248a8c122419698a16878a4892aa22324884692622a54838c17d1b24c3e4a991e14e0ee2f90f061126478f615323c8103da923e48c95321cad1151311155241d477232568931524f84c4b3149132a894212554424d790a95042b519304504204488890772354908f07727c56aae04f912c48938a756411a4f9f21f256a76232498a492524e4c4bc9425d8a08928f60ae4f8b19331dc1dc454a91327183d83b899464a087c9268d89b83dac60e32243aa6626ea889193321e4783da3625827d1909b943464a493b26a4c55114926229295a2a22a8789984ba568daa610e27d272bcf7)
(br 97
(k 8 16 0x8f14e14e0ab465590f906556449d3148c14e8da6a1c6498ea09f0d923d5314646c1a64391b29c2cc3bc8794e7180d6565032fc364a720e558ba1031c6088c728a26218e52475159544790911510a75e4ac8f21c8518639562065f88f94e176839b24683648391a489111d46c8b25248c8490f24f8518bb26c2444b89313e598ab15e3e81e440c77a324898215148ca083ca6a4444645107124c2464c4bb14e0871d53511724cf92b459452418e3bce32a2b88f21644682e82e8931711e645d35524d9071af22928aa225089a9192a213b23c2bc3c98e25655841d7946ca715114e13ea095942c2ac2fd0b11e5145141ccab29c6b0a709f2566385390343c2acf336440c40c8ba3611e7789598e498568931352bc91857ab211516b43d49232538878a710f31c97a221dea085382ac5d2bc7988395a4bd5138c99)
(k 9 17 0x42c514bb04788d2ecef08f04697645c85889204d30f72e45785d9072266386395a14e146778504bf2167b842ca734c5c86395a4c828c3ca1618e2050710f20e5148511723e449962061026c8a39071d42848397627c2341d4991528584595a20e1b2858750932b4cb09710714e12e4ca3e21c29c8f11727c56454449932579a60750491021023a90e0fa2b8438d64f820428c6b15e1d49f0af2654705193e3b85085193e244568579769782a44889915a8f91e23e176478af0af057976ab857a7e4fa0e11613e26456a3e23c13e4c95e14715a8fa7e1029584ec5789147c5d93f2569b813e88a3e8992e29ce32ac3bc2165184497223cbf0b90b92fc509ee3647184d85ca8e12b2fcf707ba62478478bf246778918bb2224845f90e25e3bc7b92e04c97e5c8f709a9462c67b88f22234c59a36166718bc9512caa2a3e4982b51f04bd1f28ce30439c642c3647192e5445196628a6095125c08b2454921c172222b7ac69b87c86549c3043e5514cc05558d351451724592318228a112608b95655721e5d852444a3e24c8592f15a698544e3048ab20ea54444a6a125544524a89121d48111f24cbb3bc13642d2f098a3e5243e447c894d4bb0aca3e938a4a560d94d42e5594942cc9385991a2e52308924a2b4d33dc4ac6587312513547c5d0a8a3e32d2314511f2e49313711f4d50b2225f93e07310e8f8468912ec24d3f0bb4dc1321323a8c690210e1d43b87328a444d90990993655147c9f2acf3)))))
(br 97
(br 147
(k 9 15 0x2824c436c23cef464648c7043a0e1822e49f08f2dc4f4e517e20620e47c4789f1d4c742c16e5189091531c4b8c20ef28c25654c72956578578551191923e8459ca2469889723c4c5450878889de5188d12e5c962276192858819963c8ad10a3324c88d2e43043047710a6a9572b2554d5206194b095e12e2324895615d464bc89ead25549a9611f28d819cc11034c545048d032629e90713d5943bd1510742cc729c14e8f85389895947d0306094e878578a736c4d8458a18db4cc8591527c56ca190b09994540d1f23c27c9091f08f13e8c94115e83823c488852e41462d98e11c31d0f07c8da41cab1612bcef2ec354246444951111f42acb105d2451904289656b120e49a81cab22368884c4c7234464911623c82ccaf12a12e27aaca3e159174851622b4255353e4176ac93517526688972678928358a19760b62fc5bac623291891aaa4ad070cf1ca898ac9962b22e50f14114117424aa0848a7a2e55911323ea284ca460b157d1940c26489a2208e28a25c6505babe444b915607d2e49f12527a4641e4b723c16e3588f15650c514cb11f4ad333ccd9)
(br 152
(k 9 17 0x10b0e314942c3a98e2266d8cf0e50ab15e5f8a740c2c4679e609f0af48ce309ea466385799e5241a69da1618e42c1223c99e2fc5ca0619e79a5e1764fcd32963542dc4fade14e6088b0a499e5d89f94b31d0b12e34e14e2a657853aae9189712331c2ec18e5daa62e55903a8bb1dc538ba12331c31da714d51425d5324d031961761764f8cf0a112211e3b8930732dcaf04694223c5ac2895a6382349f0e52e45892e7185d88f09a9763b85d84f92e28ccf04697255c4ccd528a5384b85da8a38cb73cd1f0d30b119c608bd8670672de4549988fb0e4f97628c1dc2c4e322a5784884291f0a111e2ad152bc2c45790322c3984f8430b1394244469562764ac8b0b11f25784f8a1162339760ea60aae1422bc38cb11723042e4a32dc3e4608a1162234488608a31a62bc718f226626634d2317640c5b0ac8f22c5210e51a62ec5888d2e4a7048c8d394255150951d40b2468952ecc73bc2545088d0d51c64884a8a111abc9691620b316f42c42d1523c5147319e1594f429c33d4b216bc98e09f116578910af292639c60af38c25d452c4790a716209b12e428f61f4488858e317629c5891a31a4549f16929626aa28852aeaf8bd9150c2a49722a22ec19c5ba1633c58869a8a21633cc70610ca2c4b93e50f)
(br 137
(k 9 17 0x11512b42c7988d96238c9917610721e9989993d45c9d8718489562e4a282453d2ed1f10f17e33c47cc719d45c9fa6a10f2e4488879e69285d84891b24c63838d0b4acac8af92b2dc79a826c8698c722e2ce678af1172fc5145cabe12b4bc5f8f355c324a694128a50c488564abace282ae9452ec50c50d452b5070cf1765e431c578b138c55cbc8af4549e9de07d1622b4a18b324c4f4db0e5564454c913d48c33c7193e9fa3209a92222e4955914124a8384da1e6c8c95841c695943276bc9411354fca693b46c15617671a82998b0a462e41b29aab21332ec266839c62b26793f1628c85e5691225743655947c13b2858115a5645042ec1d4d919e5584b9c64882a96227e5ca4a1235b45c49118e1763643c8c710aac88f8b718e718428c71a65ca7a13f3645f89f18e13e22c8d9761a61769ea1e33d453e40e34bd412ae25e4d4ef0b11b29f84cd1756422e5d8af27e2466785ca66a68ae89aaf214d1e6c889a9335e4b90b95651f047cd92ec468a10f215a4ccb90b314295828459a564c82fcb73cc2bc5d992266aca7a8884f8ad1592344c819297a0627c11a8192312e6789f97e23e59cef04fa3e22a5792317eab85d95727619250a0e5589a864a4ab0834c8f85d9b65b834cb70eeb38978f321e4b86c8c941c43ccb10733d1b02e8488359324f95e23e568f30af10e25c58a1e0852bc4b9ca0952c4568910b72842dc8c9351f42442351f564bb38d51)
(br 157
(br 168
(k 7 13 0x14348cef0a1a4646d0f08d9421b228a8d92f0e3454524d5554ac891a868383bc3bd2f23640c9f97f1e647897a868c8a983985d91e17653ade558579aa0eea99de42c65869a360b71874d5450b746ca98ac9aa2de514264d5324f311b41c13e2dc8389730e5d94b27e46c22a3b89115a4f4a995e1222bce538d1f)
(k 9 19 0x4fc5788f90e1deab87192e25e47c6d88f9e642ca70870a73bc5655712e8786991b2ae25c3bc8a91b2bc14e658ef43d17077a3e48c8d91712b43c8598e24622a0ee5653309746ca1895a7e57c31d2f41c18ed395e63a562dc6c89593f2441d44892e29625ce50af2ece30e30e325d1b47c4550f1a621e6d829c9721e798578c71190c747cbb04895652c918c738c15ec68b14cc4acb793316f47c579574f4ef5ac25e46c919c63cc9f93323639446cbb38c38ccb14e07325c909a614e8584ace30a4a167285bd0b2b4ac8c917663a3e15928a284a194e14547c8f0d92cc42ccb43c19687a2e21e6d8a0849549282b28a0b1a1842b24b85da8248c879b21453e45d9621752362363e891172176a2a9243d1505d9c629c514b10bb364594a0a2a8ca0e29a09334c10e6994e1764583b9822de5a4ab95e15e71a7a0c14f424c55c879332bc2ec8b159395810aa1f4156538bb1c61c4911d411e394bb2461726990f11f22cb13bd9f0d31e614543c25c3542e45992eb79532362dc564564b7514f347c34d1710f36c15e2b25b8579220912bc8709f0ad142579768f9c613d42c38d1b04288d38ca29591428f91711f43cc711510b1b225c5884892f13e1f4a4976b38b284684fa32245452ba2a68a9350f9494244568c95251f0718bb59d411451493e4a10af23645487a86838a18b39613122ceb49814f42eca1ab614929d330b11f42346085392222c524b495a122578459628f8b08f92925082ac489410ab38c8cb1a4f9de26857857a5e10b22a4f52f31c2bc99893162778538ef1665650f0c70ef29c45d3f56d03))
(br 177
(br 131
(k 8 14 0x284778871a643c5c8698a298e568bf06c9a658847c730d54545891b28621e7195e2be4cc8f92f14534c9197611a21c2ec2c45c9a609e638bf24c4cca49432b2504a30a49411545247d2b2578438a3071ad624c649232bc5f9221154ac515230cb17699863a163644bce327c4d028d1913e43c34d174cc534575414bc464514a0a664fd1510f46c31c2bcd321e2fd2b0a29b24bd2319c5049085da8a4949792333c46492823cd308f42c2ec879c63252f14548c2444f8498952bc574a317628a6990f4cd51)
(k 9 17 0xce24d030d94fc24c589a628c22a1b29191b4f4a485d8a3494cf12321638c33c5da5eab89793e12f0874550319e38caf12b10b4bc7996e095a16484929194bc4ac8d9c66393f27a19297a0628c24c8597723c33c365572fc4f8519a629215a2ec9592f40c2545699e26a4f98e0bf0d52bc2bc5d95619e5c86ca8a818a2935056a069e89ea566390e13e13e30e5d90e1112ec4391b116ab84f91e15a2224f987146679e61e628a5d879a3628a69879a7e2bc6396e07336427c5597610e16b11d872e608f122564bb2ac25eb996e578214af33c2de568ac88e52c33c9513215eb598e71a3e058a4a6588a9332165f897a8617e42d2b0991b215e4788b1227185199e23e42c1b24a99e2169588889a92f4f4a292511f27eac9c66388f8a8a1627a544d92c22b2365250b12169596e0bf49417292a8627a718979434d438ca4a2a2169182fc50a1615e71a560f35ac564b589138ca189fa0627a3169a8e342ca294b1114ad1f21d0f06712211f15b48c979331dcb104f8ce7196707733c2bc9308f12f5445c82c4a31032bcb3a3e11f2bc4c8b91193045185c9268a821e57a5621e2ad1f2964bce30a333c87133071a7a156978a98e325e9a8238b9126998ee50c57d2b2ce5d85148f92b2ecb08499aa072a464cc932e411f66d3325e2bce32dc25e284e324627a9589312b2ec38c498990bb5e4678a28cf48c5247c8ea8f98e7788a850d1f1364ad0b1151b233d0f0aca822828c89fa9208f47d4525e818242505336341768f9622421432ed4909915657941454ad8cf3bd17))
(br 172
(k 9 19 0x539211072ec6782ed171172bcef1b238c0ab664a28b945c9fa0613d3bc45c5d8be94e8185d8e533c2ec67a0e38d190ab9033bcf309ea2e27a67a1622e88a662f21b28ba6a0b798b2869994518e54d3d43c54443d3d11750421e5c88f0a8a1e7186c9075bc43c5c97e1726795f2ae1c64f4ef4cc2ca4f4658abaa2878cb9e64cc43d0b17e33c264ef50d250e31b233c8b88b8444e31b229c8f1c60b91ecd959c658678e3196a1a1e20614e879de0e33645c90339429cc9053ace5da7a1de27a728bb1c6ad82ce9f8db21627e71a7a1432ed1713d3bd551330a2a7a8b9572862e25453f1c68c8879430d94cc5dce3087a864cd570b933c33cef49459c5155516531a5546ca8632450d0f1554d50748c24a24a2e55710f514494d30d528aa5a86484246638b794543c54ca2832976a88a184bab61b2a99a61c612e799510f32a2a2aae9a822d450e34646488197f28652cd91191b23a86cab65243cd650d95553f1031821e68c852d19242c68255532ca3a85d8f32ac2423a967103594d50990993045c9750b797624c3a9a6bc83cd65182a28a29530a994524446976232514d55445445d89711a2642ec9138c5548185d9c65c427c1145c94e1325b9573cc23c4d4b91c6694aaa1e6ca661760912bce30719172ae5daa613f2a214e999572443895621e254c7085a1e2a629c719573cc99099aaa14679865a1e12229c4a9766a87988b1961565da8a15e06d23c6a97631cc9042c45176324850459565548d085264b94f51f)
(k 8 14 0x12620e126a9a561074ad350c8a7a9788a84ca6a5946ca2e2ca26a8aa1e27ca11e446972244568508b924c2e451071a6a41c818f32651f12b0d34cc9e9b60fa2ec29c5da360ce8b88fa2a2066399212f43c23697a7a2369a88d93d45434c5d8d90991b283a4609f0b13ccd912616e54c990d3176a484cc2c4d35e46c83648d10f265494d417640cd90d92c443c9948c2ec2865d9de43c8d8973251f5444fc7793d095a1e9986c86c9714cc40d3d45c0a12ec9989141c1b2a1881a566987198e3bd233e422e95895895a366c85e53326a8a8ef5041ca9f8778cf1c69184f94109f2645888388518256a6626620e588ad1230ef23e9992a244bb0db13340cc90ef3cc5945387996e1c6638b11652fc2ae8a9de23e6c9174ad19)))))))
(br 137
(br 152
(br 92
(k 7 13 0xcf0f319e31c930671263ccb70679021f4ab0932c415e4dccf12e12e55858aae17e4985d98e0af1a62c4ad1de15228cf30ad99e8796e398779622bd3d0b74cc5e415a5bad25651f22a09d96e778b115e43ce30ab8ababe0b25b9de16e978c724c47d0b0ad1520734449b12615e2ec9733d7b0bf0e32dc778b199e19e578408458fa234b148c0934546783c96222a4888d3bc6385d8b12ae4fcf3058a3e8582c4811791f41f454c814544888d38c9f)
(k 9 20 0x678db20616625c4f976354558af05da6e4f4bf0598ea1aa4888d07924cc10b7067aa24f4af2542dc638c11660cf1cc4695a0e636c579c60733050b0698e62bc1cc6789f0ae1265787d38cb10c70812b4468b2b4851436c2c4cf1e69b827ca31a62842c44f95e7184d8af0b727cc71e57902dc73156c481cc719561766d8798bb08d1768f83e8c25b89b0559c65788f8bf18e8582ecef15e4984687d184732545187932c2ad0312e24c2f83e95e2144d99ebc81de5b8e616e3bc9307336c1412b45d8e66783bcbb2ac2cc5f92218e19e6a8499c60bb254ab2bd3d13e0ba51c15e3d9b61564984f85d07b2144999e12610a4d89135427c1de42a821f42bc6a8114851cd712dc2ec5f84295e1ec5189508526c5145412e26c6d1160a39362b8b705791628c5b9c63e8790571564688f8bf0b743c234cf1cc4f9625489793f1c61362c4568a933c2dc4d93e1523545897e0f34dc2fc9f19e39881827cab2fc7192217633c55836c913042a42ac950fa5b84cc9b2c4ef0a913e1f44f49515a6382ecab22a156678454db04f96e2b2678ea9b84888538c27c3a83c9c61ccb10b731c5a45488512a6a95e8c833c43c778e632c5f9460b134c9b09109b24e5f82449f3bc49c3399e0d327c6592e1965b85441dd6323eab86599e15f2848796e3997612a075254bb03a8ab0e64a8790f622c4996217422c2c49712627a4a8da0b7284850214e333c9b9512b42ec679370db38c912bc27c8784d9762de568af31cf9))
(br 136
(k 8 20 0x26612a5d84a99e19eb286486995e3bc9995318e38c678ea1812c5650795e44fada19223e4984c9c633c34c8c838c992bc648c08c21e4b11f43bc276778d32ec5e4429c610a6782bc286bc9993bc7d19e5897217223e4cc4dce319ecdab2a68d90a68ea304c68ad2ca1951f4b103e92f18e7180a338d991f4249624c84bcd317e31c1325b9c612b4dcf30b133cd95041b24a8254798af3641d4c910ec084c9790992c43c8fa1022643cc6c91a3245689f1625ca6a0579b24a85911a30258879015a578ef192c0b321e42c459a321326c88204bc6b5e51917932419e568678bf2c464966236a182fc5792a6c88b86495e31c995b450c2ac57a3e164598608d92ed5913308d62c6481792dc8528c4687992e33c5904b84b976468f313225e428978cf3251f0cf27e3128f95a1764ec458f350c33c799665c88b8552853d)
(br 140
(k 9 18 0xb70874bc27832c6da0e1968b8c717c2ec4cc9316221cef0911264f8a093f10349c9799e28226622a4cb025444cc21d511474f46d8c95b44cc71ab22b233c58a9a19e12733c5d8ef2ac698979c613e32922578b58ab8af51c4f49312b25e25e4289f15a5b8a38cf534214c92b25c82ec911924bc4c89133c648b70912ec4bc489c61c65484f8719264caca0c92444c8ea0af14722cbb1412a411657aca17649828e778cf5cca30cf40c40cd32c42c436ca3976176b88b28bb4ac2a45909315e3a8518af2451509717e21c498c709714728ccf0b13ccd90d928e264498779622ca7184fa761322c5330ae9625941e65b8589c636ca905d95636c915044cc2a4bb5659d1f421c2144a8bb0ac86b2a44a8b121c1912f19e4d84a95e0ea168608ab0ea32449cb11542be53c12a67a8e41c51c994cc1b65783a9322c431d030b1365371031621625789916e36527016eb296225c42a82162a68952ba978544b13242dc798a2a8e5c427c3bcb71e6162a3a821c6454990ba1452ec58992564a91f5790d30af04b9030c2a39562a42bcb72c46d84f95704f9b63bd3b2060d34cc4ccdb13725ea884dcdb09f3bcb2a8e5797613e6384bc639562dcd904a9560ee6d87b0939563584a9b206b49c36d3f0bb15699a060912bc9b33c2bc5454717615e15e9d92341c1371f44d8b92dc9f0a3a665049d9de16213e264af05495e2ecb71222e52f08a92a264c709784fa7e4ccaf0af1527299e71ace1620af17e6d97617e34d0312628e6c827c853cc1aa5f8af32c146b28d59761b65786d87b12728c49a062ca4d8a287332ccf50c12736caf11736434cb70db1265f8c712732c49cf30af12224e28cf30d9122c799e18e4ec3e45199e13333c5d9371ec33c9340cb3)
(br 124
(k 9 19 0x11f11728e53d711422cc286b28d904398e5086c8a1154166568b10b15e44a8818e3284af1431422cc915b4224508cc95105b942b08aa11ab882b551105950d31922dc9708528c5589947c5ac5b8c91652b58b0af1a6598638428c92bc1324291617669af212f097ad24ac9309948c6490a2258903595a2861a65990a28644ac224410a34c214a3976b4891234b904c9431662ec4288d1041b6b49510b32dac085992650cad0cf22e28e2ed670bf2364dc56a8610333c4f88d95e45cb32441760d6578b336c2442bd8118ea382cc6c922408b71554105d86aa4e488b716631c8b93b26e127244245230c91762dd33091176a181ac244b32140c48d0b35a4b91432540af33c911662dc1223cc890c91c44095620615e559721762bc9547d3d5642c25086c83395e1cc4f92a08392a5d8a112e28c6382a8a118e1768f90e0aa12a399b20512542a22089315a264752bd810398d90d90ea5792aac84b9270558d912754d59614ce85585f8b315eacb2211b11f2ad510cf4dd8109319d365412442b448848969234b94d42e22e28d8b895638c912d216217651d672820d6568b392222e5991f142c0828446b2ab08a38b38851ac5988d05d8b709b33c8513e27a4c88d162b482c53b2664d5812e45941729e9923641925585599e15624e6795e0ab33c5789f2cc54cbf17248858d3d235594942844f81664297267846c2a2438d626c0e65889b50c951661922c48906b1622cc4289b2346041cc6110722c8d94217923426c851125c97611210e10e8196214332c9b1322765c89e889214d30a89760a12ed3d11b33c9107317e51c4385f843a5e5d8699221221665d99e16e2ccf336545)
(br 168
(k 9 17 0x8d1dc9284f94613e5f92211f244679662dc2c45b85895e5b416e58869936a2838c2c5455c47d12212228a60ab23c85d82dc3e89aaf23959516907d24d6d2c420604d21c3e9761764b8698f31cc2ece52c54512223e284b395636c2accf244468b10a10fa0fa58b2a05b92326a8f96217650a8ac482a8268fa408578e3077965206b387d17e558156929732064899e2ce38cb704895638c1994f4ab1d4a28b747c304810ab235592240ea0b75141d4ab34d150d342c41c930ab3bc1465f90b03ea3e5b9e609f47c43c1f4ab2bc798bf07d3bcb102147989f564b70b10e6a2827cb70a387a578e51f4489c64c846d1f09b8b74f4f314740c40ccb26a1b640c4547325e19e19e8392f23e3bc47d032ac33c19e3d92f2443e8bf1968d95e5142fc204b115e1462da978a5a66559ca048a36a9848a8a07b2444389f0e69b8224398ea12223e9a8fa5585589113e12e598779364083a85528a0f621ea28fa5883e91b0679664087321415e48c4f8b743c2dcf309f1568391f25e12f5149a9533bca12ecc904bce32bc28c6984385d9c65788399628e5f96214234ca385d87d47c9b90717e10723e5d99643cb705153f08d4f49a9412dc979e61372cc4985993625c21c9b8b30b324c4b8999365d846c912bc5b84b86595e28c48c5793326cb10174b3244a38af0732ecab33cd9)
(k 9 16 0x8f90f18e699531c611a11a488e50b72ed4511f15226c598b710f10b2ed3533c2dc9a92628e43c99049d3533c8f90f3cc19c5d85d9c605da3e4695632643c5b99e1171ad651653cc33c79aa69e8578858bb2dc21e2e47b33c2dc559e627651ca1aca15616333c5792221e79aa6928518489821225985794506b2862d228649ada6645b4a28b48b296e3e857a6a0fa49af25885e4a2943154b69820af19c5a41aca18d5304bb0b215e2ec4293e3cc3eab205d07d2ac2ed67133355592448910b0db2564484acc71d442d3d06393e1126d8934540398fa5b95e126559c60c0a56579621620ea6395a0a32dc162778e32bc4888a9821b650c6997e0fa0ee7189331d470853cc9912b10e16210e9e9451046256d1172663bca393f5640b5352663bc4548712f1ad4515ebc88d92f26c2b20ef2ec4fa8abc8891c65b87198e10e27c469761592bccf59410e4f840c875e436c9b4542dc0da5b94711a3389f2c5670af05da2ab39220b119eb48b29221aaac85e56d4dd430db1262f21c90b0f32c4515152cc3bc234bb0bb2bc5d50b0af0d616e2bcbb06b0872ec395941765796533c2bc67196a385b8cb4ac1c49f1e616c2dc679030b4a8e5787a1c62bd352c40d65b846cb713e2bcbb0b22c63225d971057976ce9b60db5a5471228a84cd590e317438c7786591a11a6d82c99e24e46cf35e4b68b12247d2a420e5885595e1562bd2b043a0e25c558839c631d470499625f819628e698ce0eaacace1c61d42c42146751c7d0a310e2c81f4b112f2a4af9761a65996e1a64884683d85588d564498b70b719c8d8af2ec2a4b38b715e2ad470ab0672cc578b71d40ce4093506751cb133c26e494cf2ae16e9389390e25c26e59a7e4bcf336541))))))
(br 92
(br 66
(br 100
(k 7 12 0x2460bb26d0b15e23e2bc2cccf17e29251490a2a2250305185197e8f851a1615724e4d9761765984b99e7988589d976225070af07b2ecef1814ecb2889524bc8858935843cc9d8b34f4244f9044a4228c4888ba92ac82bc5988a4c8a48a4966a289185649711628cf3040a4e2bcbb0451f24bcb3464f7)
(k 9 22 0xf7077ad29e90f0c71a62d29ea8e092448910999a62ec5641f2699de1a647c859022cca709711e12e22448a9214604534ca7176292599f223e5243e519204908229332161a62cd1f564f71592225f88f91117e0a495934c8c8409667b8236518e50731451acd3114444ac8b2538878a31de71834cef1ee12e598bf0b249a7a14e2fc89264f308d09eaca1a6469e625e15c4bd3315e7182688a8bc8aaa2a28a858f31a625e72b16126af8719529e8af4c41ec554bca5e8888a079aaa5e4452c2514d911204834d0f06c9ca1a68790b11442c909e613f38c4f4f31cab2889564234234e30930e309888a8f92e28cf7079898a562290f34c24caf1127c8bc8798698e3595192aa06128c28d690aa9ee1ec974c43e498a8a1f2b09210699b2888538a91b2468b288fa7a2a46cab22242101855b4c4a28b28b28c28c848ce323e24c21ead9e60ae7784c58b42c6647c9ee15a57c34cf34644c442c72ab299a7a15a0be23cd321643d150e321627a7992f28a1ee1ee97a322b2839b24081a6a29f23cc11b29c46493216b498110f5e53d1175642761e6ac8934f51111925e15c85a2a092449325b851c56a9e126a492107b1e61ee49a6227a484a494521c29c498939312bc5d9f221e26c43cf715a24479846c6b10e25cbb085ab229e564a7079903564971235843cd113648109898d2ca4844d081a623cc262b490204d4c4bb02a92216420ab20672ec2ec8b1ee244f94f451440c85ab26c91a6782bca30ac9762cc46c9b21e25c41c8195e6782bcef2fc1de2665b9460914acaf0a312229c678b21312565789119c2bd0f0af0f65d9c627a38c46c22d0f0a749cbb0a33bc2a44099e2b25f89e9327983c88f8ae847d814f426965524524cf2041089891a5e4b088716e24647c4494556438c5149894e2924d8cf16e10e579f20af524524a3264235213dcd5))
(br 86
(k 8 15 0x6053d0b719e1ee64aca0f2c48b293e11f34c5d96216e3242ca4088a27c4c9890712c4930cf0bb19e38c93033cbb59469902102be834d1522e47d3508b325491491351ec4f92f0991022288d0d32c440cc95a426a95ac231211f24cef0e622eb295627a6489f0bb4554918d4845885251f16e31c5d9430b141c14e2ed1f16e79a320994f4248a49227ca761de0498f3524a915e678818a331c2dc2dc4792627a50cb1093524d30798b49f29e91526a554a29c622a11e9294358445426a3c96226a38a420f214938cc71463cc60a22a782ec518af5a41ee5b86498e33c15633c812ed192aa2d29a858a421f2b089a961445270d302047c9ee498970af8a724c4791a798c7038d7927a4683dcbb0f72448133c33c7193e10b204b70728b49a61462ec6987a40851092588af0e307b2165b8f3040b1a4549f03dd791114f4b719e46834cb71c605ba3e3dc879a62691120633cb11e531)
(br 50
(k 9 20 0x58413b4bc57a1e26a8d89da4a1021324955908751c5d4ac9454d51f5242ed2104c88708756485a924846b03bc9319e10255a62534908798e319e2565bb32a6a3e16e9384fa1e33c42c792dc5584b99e27c450a2988a691a159534858cf2444443cd5907793e34c718cf1ee408719228c84685d8f3565211340f72353124a484888a91321c88f912c68a4849843d2f18947c38c4c8f34d41ec4cab2a484ca46a289a89949c1844b8499aa22c48c176608719528f847c3952417c932344f8ac8f29883544685d92621c3908d2a44f8710f217624c894841c6a389f0b713e7984c94e0fa67a22bc849481033c611224085489113249947524c0979127534204495495841252343c891524919275643dc3dc1f4b73cc23e799c62bc3cc5b84ac4996e7b8c70a907b514e319c3cc3e88133c33c204679562a4bb07b8f22ec564f327c184679228c86094d29288aca1c633c33c4ca8a17601e8c49228f9c66aa76276a3855819e2dc498b3204970b72654512229228a778f727d192c213233d350930f201dc9f38c8194607a4987917d3dc81028d491ee409220a3204514c49084387188125c262409261c42dc678f226a4ca228a840828829e53a924088d33c204524cf1c63ccab07d07b204b710321626a3d8204cf3cc33c858e31e6558878e51353cc8396e0ce33c2dcf31222ec204ab49559049d353cc8792b444d9)
(br 62
(k 9 18 0x12f2361762fc6991226a1ee3252f0cf1592ed1f08b24c2ec2ec2495610f34c9915244a8a08fa8abc881184176116224f31c6bc8ab16e13e2d29d9032560b74acd30b4a765d83c95e5882ed691842ac5d85d9aa2bc728b71621c83080930f4bb15e4784b96e449929087984f9ee31c3cccf59417e27c578ef0f751c3bc4789f15e2fcab52446c9994733c5b8b145423e126678176798cf47c8184989b96e7190710745d59514589b20af38c0f32dc49caf0a338c6788b53438c51a6a58893855121079a9a485275e427c492ec13e578bb13b38d150879151769d9a61a638d650a315e24c2cc5d93e40c2aa564b738c679b28885a43dc9351429eae88734c3c8939462bc11f3cc24cf72dc718338f31326989d8778c25d8cca221a638caf53423e699030b731c2ac2449f22e34c579072ec2dc564af18e15947c2443ca0e4f92f38c24c13e798a22044c84f99216e579ee25634c718bb28a2bcb1594176588b311f0bb4cc81a8a52440d4f0389221455933c19ea482acbb1261322fc6384b9de958a91221ee41c7193ea2a2a0f327c2cc22b1212658827cb15a42dc678f330a62423e2dcf30f32c4678a29c6c8a9a0f72c46794d5b42fc1c6a296e33c2c4f3122b282cd230f712628e4f9474acb73cc5f89198e2ec1667b92733c6987ba6640c2c4e308141d5d0b30f333c9da926ca321521e41e635455a422a44f8795642ec24ce34440a33cc9308b27c5109f07925c5d8a92342dc25cd518427c1cc9304991e126458cf0931ec338c210f0f724cbb0ef1e65b8459c640ca309309322c2dca334c07a5d86710f27caf023c9328c27caf1e4b105190209d9ee498599022bcd50678e318e4093e0af43c27c812dc1cc27c5b9462bc5104f9262ec2eccf4442bc24c4797634cb145531)
(k 9 23 0x988087ab279976146718f69e87916e1c63dc4893e14615613e488c95248909e8f20f2888892c427c5247709f3dc2c64f8a290f3cc56416c3024fa3ea49ee5d84c4f70988ee718ae90b47ca710f13e524564879c65988589e9c65b88891f2061e44589133c8104f98e40c2062a9a605653d47c5a50313d4ec5529a4943022a979514bb10b06095947d3324e43c48c718ce2ac6985497625c4581c8e6097134c107992e3ca3e1de38c3e4f321649af22669d860a061e655c1ee5990b17617642ccf18b38c565330998aa558598a294e133134ab3cd1f05ba1e1662dd5f2669d8ac8b495904d2ac5740c3dc5bc12354d8951447d5715c99b029e8b482468f84d206698f22d25d89d829c8147c81b0258a6213b0b4a623c9e631c608a902fc4d19eac9760bb134ab89327d212ca1121a61e6159224989565d8aa0f26385f88f1661e410a7a18eb2807b47c4d5141ee598299761ad3d24416624c0e4a38f3126678a254a921561567989f09196212e5b88f14e12e2ac551232ec43c2c455176399650a70f2189a612f38cc702b9de13613e2fc933ccc14442b271838885a3e41c8799e13e43cb709aa3e79855828e8f90f33d591595e424eacad22b2b083396e9e8b10e316e27c8789d8a791f2dc2ed273cd113648d)))))
(br 87
(br 147
(k 8 14 0x4dc919432ec4391b33c4aca30cf22c504146a08534ab4cc648fa48c1aa99ab26585d89b9968782b28f8d6449962cc538ea678558cf32433d1911150490ada1965047d1374c4b11321472c46791f21c2645598e8189189b1232622866593307c976959aa2324ad530b9a4650c9d84399609f2c44c9369b8958d516e51833d3713e5986a8f90cf4644c83e96e8d9ee08a95647d5311f07d2c4a322e2de146455471ee10e53a4650c0c6559234ec998a385893348c2249e91f2ad033bc15612a8896115c0ae33c871322ac50d615042ac7b9f2087a6e2867b8ae1333bc7b8b31949f0570990ae7b88caca3e455877a2eb78878634bc8ae7b96507b93e998988bb2ac2cccf54c1222654112b3e4928a38f722a8c88c8914f51b09913d152262489761762b85da660ea264a713d262594f7354db)
(br 167
(br 152
(k 7 15 0x43c8ca6e244a193b0ad494879b64ac3dd1f24634c31c9b9de08f2c5030878db2567b9aa0f9244122454790cf3e43e93e1233e4a107909b1f44796219e5482c47c8a109711e54ae210a26d2f2dc0da256429523e447c9124ce3)
(k 9 18 0x908365912f21b6395555043648aa221922a5351351792a2649155242c5190d30a39a6132364752c42a4e50e51626789f0a8a062068d8ef1513dcc915122a8784dcf72660f68d9b6099152a08448a948421e58a2271b521462cc818d303a87b9262251b0f9236464a736c4f80ba40c7b1f21d51b0db0b346c8f8ae6782245499e50427c27d251b648cf938c264c48c90e33e4d524411e1c43e43388f2544d4c92c43dc14e5987b9266d8648f93546c82329e9372820da15cc946ccf14111f33ce32440aa15c45503324548991b22065886c9f21f2719421161ee8d87b8cf36c2564389138cd313236c3e4589c6236484a92062066488a9215a41365b9b2aa8a48c9162192908f92843e46a8a74641aa40c678b132c32d1b12619e19e458990732dc3e4569267185b9a68f8a98818f62926d8d92a22a2a089191723e7c86d8e33545c48199e13d3241ec91464b3104444276a894d2644554113b282b492109322a22a7ba920e32644912b24652428271a226c846d41242594a90d919e13249a323eb021170731267b829d0327a6399227c1ee2468b99658865a0e20677846cd90732c4d311b12148c888f938c0b34ac8ba9227a8d9230b8a2a46d510931174ad410c90e35251110307d3bd1935459c8383e9c620622271a861c60e324481a365999e22e1de4988da6e2324cc3542cd1b4f44cd2129c232a993b28250c959171370ad1228c92b46c46d0f3dc25690867a3643ce336d6d0cb1b63dc4ec6d9c61322cc4648b90f36c2547199634c970d52321324a84a93e13336cc1053a32648e619e1c64dc48c8b9b647c6a9324842451908919e0913553d25432c4ccdb19e6490a1194fc3248391f4cc4f52324223e38d0f05b9966c9521921c64991f1f21c66a8658a9122324cf40d59))
(br 152
(k 9 17 0x156a89112842547512f1de48c8788a84b92f1227199e16e2b24f9ee1ee3d86792623e1cc95871a1e3bc7b9620ea32c3d867a4624d030cf095aa64dcf709722a13e569c619e819b63c83987b06721e3e83e88a21e25c490a20fa20643d232543c88186797629a565792ed230b139448cad1224ac2c46da1e0bb2c5210e41743289110ac68878450cf24c33c5107b0bb4bca096e0b738c43cdb2a62829b93e1711743bc81872176368175030daa095612b23e43d7106d244d50790da58a2a023cb74bcac8db2827189191f0db24d5305b90a638958b70ef0e622c508771743d89135440c4886d2ac54cb14f4a91370b715138c3dccf0549c6ab93d48c9d8d301d5152a27b93b27e6d8718b71aa2ac6786d89199e9ba661622765b84895628e6787199614d38d230b134d1f025cb138c638ab1aa1ee6da561c631c9b847c5f9221f45495623e1ec47c9319e58a0607527c3d84a96e2ac6a83e87907d3543a85d91e5883a8d521438c1ecab244ef46440c9d8a3a66266266a988ca5e7b840c5d8e32443c88515a0f21d4b10e31223bd3308b1762ac5f8cb0f736d5748c4cc718f72469583d87907919e3a84a8478b73dc23ce31260ea3c9621c627c6a87199e4287784f9c6206678932451f12320628e7193d04296e27c558bb0e32c448d0347c1d4589333dca10f71b62a25b90308f2ec678b143cf9)
(br 62
(k 7 17 0xf70bb524b48e323e23eac9651762dc588c947c46d0f10748c625610b32b29b9412860bb1928fa92a88224e31ee24c0ab1422e9125d82eca92c43a8e50544ab2ec25e5d9ee2a66d858a0664a4216e6c82067796238c16ea69b28885882a27190f5a431d492642649109baa2484a48f20b72ecb489f0b1282909521c66ca2a1de05496e7289138c1d4bb0a09322451502a4bb5343a8c90ef09338d512c40932c4e336519)
(k 9 16 0x1ac990a72aa6481ac992142223e4aa8ea5881ac1ad192aa9e8389b22c4a902651736c818e32cc1d4256a09112d25242c4f9554950991521b25447c9622a24646c96e12a4acab0751321b4c947c2c4214991923e49094212a04b1e4b10554b113eb48512247c87c94212a2acd9115077956448819626481253d0751f2508478a894226a7c8444d9254b10cb11e34c7190312a464710a11f242b022a9152369b8a4a8645c8c92b13743c23c558932827788b8ef40c11f544a49aa2a236cab04cd1527aa481dc479ee3bd510ef464c92ec46c8c9661432ec36d1b34c1562e9470ef36c23e7c92623e6a9c648840c4dd1f2aa50c4949094123c2ec6daa638c8908ca6e47c698b311e22e47d531072ac3941568f93e7186491f1ee23238d233549909eace266aa85da861de1d4224bb21e8f8d925410a9e86513e0524ab27c5d2244f4e5099a7a648448ab364879520a736c152919ee0ef1ec439370ef2065588f9aa50cbb10f2cc2acd308ca0e3dc8f843903494e32455908d864a424acf720612150cef0a3a324550714943c18e2c5155543dc4ac978b138c38c559de156638d6151292484f72060ab40c8d92338c48499951292779420a13241412ec6d2a42a4650c91b68781b4649421e4224c12063a8ad07b9172666d91b14640c698e31171aa3e46d86a8ba22e2acc90d51923d82e92321cbb244156778bb0bb3dc719621552c44881c655ac64dc2c49190e1627c8db1aa5d8888f91b25250f1548f08b8cb4f49592f18e2a29b864a0625e27ce32cd6d)))))
(br 147
(br 67
(k 9 21 0x59859ab228647c959762b26d8a08d92325656d05dada324365590799b260ac21422c4264a31763e85d88f9592cc5681663ccd95646d8c958491056d3b2eca18464f748c778598bb3cc42d030599e619e5d8f720e3bc5faa627a5643e8c132c8f05b95928e54d1f13623c47cb311f29c3cccb0a740c6d8bf0cb23e838ef2ac504b08a091126abc8519f20d92329e9550d9584535110cf2161963ccd95040c93dca122290ada2823647c91124220840da905949f4659919e199504d90bf3e42ad612444849a94d14d36419e47c7b8d95351907b95233c32c890cf1ee8c85e56d16e6ca82192b08fa2cc7b8a309929c2449f1523241b242cb33041b4bb3cc5f8ef10b10b2ec214f322267879a0610233c858599ee444db11f216364779561e642c7b8678ab36464996aca6e11a2244a89912116222aa08aca7a2a88c88927a5485d8c113d2a44110319e3e436c23d031668c8a11194456d05da82454518aca424647d0ab0bb5048a9226a82cd4124628281847cd92d2584f30bc8658db594cf11f19e0a93950320e27cbb22a176176798458aa1e4b10bb0b30b72ed1f0b132cf70589962cc558bb206176af9073651908b0a10839769d8799b27b86da067ca8a0cb23e8592b24606b33c62c2a976305030cf0bb40c879b23bcc7)
(k 9 17 0x2561deaa85d8f309955537232a084c84c86393719e2566d952a0888a2a2227782acb10a9505196a43bc8a8f30c742c7ba424f5611b6454ba95d0fa5a4aa8ab8859921e6888a3a069089ea3214740cab88ca2207d3cc818f736440c549b6a0b2a0818cb4ad4126e0a12ed3d0f93642ec5885d9de33c6d8f708f13e65827cf31622ac5b9b28c8798509f21f2408b71b6325615141b6a08f7242216638858a6a2248436599111584504f94dc28ea6933111454a29411f2778308750a6a22588db22a1e66c86c9ee8c820647842ace2cd190b2a32bc9692c228436c285653e42c44c8ab3653d5b422410a44a063dc31d3d14324a4f4cb0409822344d063a8214142c878f34dca29030539328caca44443ca990b2061373cc9905750c40c8790b1ee54d33085494d956413e16b24665962548548b12843cd110db1473cc6750b5a41de2fc55962818778588f340c5b8db0659e6678f74644f454ab21ee40c639f29883bc4f4599e623e6787c9b6988991923640ab3646d97e3325bc5bd6324a19e6c858cd94d43643e53d514bb02ad450b79e6929b240c3dc55a7a13d08156cd911f51455892a06678db2cc2cc4f4bb2ae40d315641373cc27d0707c82e9124f8cf3dcbb13211a548ad0cf2ac2ec0be5da0e33cdb09a9e622e42d030cf3dc6d93b2cc2763e4bb15640cef0db0f727c40ccf06791e6c836d031de41cab2fd4104f89794e23e7b9661233cc8382cc778a72042056536cbb17e23e1762cc750bb0b336427d1f204cf03cc812ec5f8409b61026782693e64879877a0608fb1651d0316648c9985f9b627c8399e1b62cd3b0f3364ab46491))
(k 9 21 0x4988c93e07527c819f221653824643cf928cd509f01351927c810ea23458cd50d31ee5144988d16338c4bc8f84eca723e2be4f9ee38cd53e413e8f847c9f21e7c8478a34648199e21ea49760f62fc7188d13e14e27c7b9aa5488f8932b40bf08f3e41f2a893e918ef13d43c2a5150f7464bb091aae5248199e6d846453a3e1e616355c9ba065f85d96305da329b9de2160a713b2069ba325dab252412f55c5351f2ec9b9f25586a8ab09314e0bb3bc81824cf32fcab09336d193044ec2b28f8db2921230e347d510ea7c91527c0e32b28f87ca924f91a0f90f347c810a70f725ce317e498a991915940c3dc930933e41e48f8bb52426e3d88d2a4cf11f15215247c9b99e5596606789f156544490c71768aa9218e5b850ccf1b6102a199e0a332cdb16e1462882898e1d47912656842c81915134889821264886a81d47936c558b728411e38ca310325c38cd310312332c43d1150c38c518fa24cb10cf15613e2c47916e31c5f8d50a42143dc6392621e2fc0f66599e6d86d8718ba4f87784f8818ba8a82fc5d184ab11509313e7b8a5a466a89986d1c6023c4b43c6707d22c7b9962463bc5fa061ee498a38f2589522461266086096e31c54ab212329e4bcf702c52b2667784ac919767b8126979372ec126589521024b9e6ab87b8c70b14dc959960d32c62ed2327e4ac3cd334442467787792614e558c71b681a320bb2dc7785da1e25c15a4acf70f74dc859230bb43ccb09592f19e4cc779764fc9315152443c2c4bb40c4f45687531cf926d31))))))))
(br 88
(br 97
(br 114
(k 9 20 0x9111a23c4988f88f9c61b23e53d08f44c2bc8f97e3d8a893d12b504365111f22e4771271272cc8b85c85ca7a4a5430909dead89eaaa27a74833c94a1e24e43cf31d640d3104e88b2fc67a262164f4998798ae9d63bd2909897226294a1e2bc4c45d8d90b94f4998ae0932fc878499de29c578ae9314a43bade24e3bc8ba8a1664c4749569588893b1312528793f21617e8988899e71824cbf0ab29c24e9496627a2ccef2f244c4a4938bb50c2ece30772e474862bd85148d92b24c938b7095a1e50ca28bb12e5ac9d8d324c938a285c9165ba3e948949b2036a528f90f13d44c819925444f4e908f1d250d411792aa23ed4913141604b68914456504a5271c69e96713d544aa873a4213b07752c4ba5e242998578e749c24d034c44f493a160b93a44ccf92428b8779291ce4bc2762d298a528784e94145d2b074a8a4f46c8879f2192a889884e8878ef55c8ba06498274bf1032ad3512f13143ce344c2441c436876544748bc929276252b49550f95344f5510819d215a2fd295144ed211c60ee2bc538a316e25422c8f0a716e39c934c5a71311d20e317240d3d29a7c817e4596e9484e8770710ee5c8955ac25418438895274930718e21dc0e24e9729ab228f88e1ce1162ed1717e17645ca58eb1724789091725613d23d1317ea9889895b024c49e8b92ac0b945c8b0cf22e5da8a12f1ce3bd2b4a415e9592f04bc872bd1319e1269f87911322ce34e423c8f8d31d621e46c2bceb13108b56c8f85ca56818818988ce1a6388459d64e97e1d65b8478bf1392bc16e7589895e15e5da5e08f4c50f38c2629c8bca224a44a51f09d27a146899b22167499e13b4e44ed29047a52578a1a422521c657a622f21c69c871a621c6ad89caa24a51109b27a54495a062f25442e5310b74a51f3bd23)
(br 124
(br 54
(k 8 18 0xe724223e8185fa1e48ca28a2a2e2c65149da0e21e42c8f9352424e52b13b4941cea9879a3e988509310bf4c42b535544b8aa65a454d75131494262a8afa131544a9b0259448c24e4daf24c42ec9505f1de50a8a2624893a2162da2bc49849afa14e24ccd12c9d8778934c413143c73926a281cca70a74ac5144b94213a56a6a13d0bf4c50f12b47c859272dc15e4384acef21e498a123e91a5209e907324738649de1d8678ce19e39c578698a315e778671961165084ad911968fa6a07795e32d6f14e4fc8fa460674d45785793524464841c939572bd232fc2e29e92513d4e4a2a2e5585ac24d1f5945957d16e14320eb2a8a5745b4a2aa2554659230ad28615a89832d7f21e5550711f13a5f83a47332295a6a14219abc8a1ada4ed21025b022b65b92312292a3612e19e398338918ea24a4c5392bc285450af0af48c9107796e12a579232ece3)
(k 9 18 0x8712a15a0b4668931dc23c670e61c623c9116c7b0be16c7b07b17cd90b70ee3185d8d64a814cbb1e6514731543647988a246272c896d0c0a6abc8920e618c4c4cd13422c438970e65084d45097608f0d6458578f625410e19d19154912744c82ec43c798e6244950ce10e2843248f073254528c60be14225421c47cb711e4e8cb1ac19e35819d0728440c878e323c6582dc9d26223cbf08f1964a8e645823c9d05f29421e3194214224cef05094a278f612e24416e23c9508f5443384aa36244bb14620e6983999a08a4c8ee30826824c23c3b89619c4d1c69882494a0962a85c4579391165294213128c5084d2b42562b53114a2449d11f08f3cc3389107311e568e30b3275191e42b41cc40c9d0948b928a23c5149543c3d24c2fc2b42fcd343c34c669de2bd2314a0931de2fc8b0c64e9314ac22d23093294aa852a72126568ce0f60a118c973cc0ee3d893095a4e0bf39c670be3bc334778ee272578cf22c19c4e91e14523c4985c9160f622d3143c4b14507721e4fcaf08f49c8b88197e41c779923882cc9112e23e49c95ada0ee10b2fc8b12e98894a8608f9b234c41151244a182556f0e32de28c9708b32ca184e97e98a6a0a312e50c2cc734d44799a0ad91e5c44b89526ab7847a7645c0d923d4308f2fc23d1754c1424b88391e2cc7788b4a432ca893546c2fc3193a528838899031c622e8f90f1031c6459272bc38c818911631226c8d32fc2842ac948e32bc45d1f3bc22c27a3bada254488cd166438254af19a53a46176142578a30ce25c364184a512217628c311193343c91e15645883892aca8d8bc89220e23c458e61422449d32475))
(br 119
(br 145
(k 8 15 0x2445188c8a9a525783c94214634c57a3e22e15e5b91606727455a0615e15a324ab0c1514718ee0c9256608d30338f23247703a8ee518ae4f44795113d4444f4ad92912928cb911f11e8c8649561d671916166324c09712a21c61d5192455d13908f4c42b44e85588f2451903b91e7492a22a0b947c9ea6238c47c47c8b1814ec22ca11532bd2908b08b19c488c912a4e8495290ab122749310cd38c4c46493aa8a6a2f20aa9c6578a34e44e44e99208b15e28c66a729889c893a7a21ea2851aba2765696d179302116b69922ba5b52b4a4304e91b44a42323a9794e412d551192524e45c95a12b5bc5b52932411e2ad394c521)
(k 9 16 0x13112b0da3c8992a22e4116ab86d15e16e7385d9272ba8f895a769484595d0da2ec83821d294ac5c4ad0bb2624ac953a43ac5d8a315e4ec2ece31572769484892a1765c8ae9560bb2549d4642e42b48fa521764e8a1a0e1723b9191294ac324ab0b713a24ce34841564892b093824a8a9a93d2e294847929504608156959d29883689487d2641542ac7d1227480674ac7d265110c42ec4ac1764ac31087185290bb4c448a6a26a8897209d254ce89104c89108f24c7d13a0fa244950ea1884aa228cb2225213a4985d879444648912e47485d8c11a62224590f4a4324ab574cc8a981e531274a2898a822228896d4ac4ed0f12b5742745d926948e909e93a6484f5110af4c4ab1b41725b9111115bc50c88a5215a4985c895a52648a694126255855d2b38d2115715d156275190b71b422c498913a42ad410a106d2bc24ce72769485c8499460da4e84e8b922c324ab09338d2111c2221111a56916e4e88c956282464991d24a85c4879274a45044a95129a4f51104eae213a888c94644442e4e91272569482ad5312651494a3222271aba0ad2e48385ca562825457924a1928ca4218af60eb41c9d85159105728474a564949e88893d49c276578949160932e25786121e22cbb12215e8883c8af48443c889464785f93f3321e49089a8b18b74cc0eeae98a1225694609b15a3c93b07d11a2651108724427694916698358339422443483d88b0ce23c908fa5d9722a208f2ec6785da6a4585d9220e92ec2591927a2444f4949922569895e0af4d44889aa06276459a610e39c1acaf28c4641f4bb27a1164a88993d1b41429587d2bc2e42551924453531444ab1071d61d64884992112a0771f4b726a16f4ad112bc3350f07b0ce12a5b88791e244bb38d39))
(br 89
(k 9 15 0x47891a361c62fc678e608f17226433d292749ca1e0f32746790f22c5549588b852cc147c9c91611e11e60a4e17209d4ad291165449c93143ce704c50f39c4c475192276444738bf23e7992e1d21d23689526a4e44b9220e71321ce8c93a0738ce45cc12ac43c8d92e26a5c8678bf282a2a060912744648989f9e643c7d07d07d43c4b9391143884649114a17eb68ea07307d16c910ea1221d48b12e4a8528ea1f44989d10f2444aae225c53a5606739c2c63e8910674ed0f0488a519d2708f0312ac5ca063042522089116e254970bf11f39c48ccf22e1ce2728b91f40c2550f22d5d11f21e252bd92703997e1728791f40c43d2319621e2744599e23e43ce30488ea9ca6a6c81314bd0310349c3cc8b33c1e667a3e05699e81a2e1c646c5387309b23d0f10b21e5b88792e668af88f043a0627420645a4e0914452f2fc1552dc9da5e4b85588f29c3249c8912322821928c92e2b414e2fa568b83389f92f444939552a250422c48a6245c1e494a421214ac9792750c2e49e9314e40f27988b12e2563a8ad049862544910914e51939ceb)
(br 129
(k 9 16 0x2bc46ca99452fc236959251367389893943c3a48c93147c1923886703397e3588f0bf26c43ccb09744c4f4ad90b24e47c87a56ae89e8a2899067131274a98e20fa8d8cb2fc0e63591319647cad4d42fc2fd1f12e39c67a4219615e22e5f9920fa5282891e2ce98a7245c478e725e1ce9590f0a733c43c6489709734cbf067a724ac87a26ae82fc95ace32c11e8cab615e98a4224a56c4f4cb26224e4c4a294e0bf4bc5790f4ac25c6783e97e89a6a318114e91634645049c8e91634644655326239848d1b15c23e4e4af08b33c73864a2e15e5f9560bb19a8c9132625f4364a523c44427e5c849a3e0c13251729c4cc4995b14e57ce711e27247c464911132eccf0d304c9722ac6588f2365148b14525cbf57423e3985197223e978970ab1132e4cf1ce0b59165c869a8a5f84cd2b1514e4af0488ad2fc89aa60e656c1ccbf22648c65a369a864847d170fa2fcab12523e47847cbb2e42c68f93b1968da423b86c85682448f364698bb1192754507309309895a3997e1233ac2ec45a3e17ead91e26c23d1354c17e9185451f3a4908749234c41ec4ca321e615e9584895a2ed112ac16347c5f853a563985799617691893a268d92a17e0af4c4a88b4a222fc54d2113d132bc84d51319e32c5385797e9c9561362649d0ab25647cc90698794c4a89395142fc34d4514e2bce91410f215e2fc2fc538e632c919d24844acc946c6d)
(k 9 17 0x9115e25c19c4d50710724c2e5111452dca99a623c3a469a3615646ccb0970d919c5682564ec674bc8f907119304bb39c2b4989390932727189ca0e2fa0c413a5d8d220e5688d8e33cd190568eb1cc2ac6c92210715e559132ec47c5050741c4c8bf2222459124632d1b02fcd920e32c89a3687820e899569c83a8579764844b9c60bb1b21ce568d22449d4d415e9c87105789d5a415e9a95698834a8230449c4e45dad243d110bf16e2ba5151f09d49c1cc21cbb06925c579ce8c8978889ce49c4990707195e878a703a8e25f9b21c610f444730738e66c8c12641cc24ce71561561ccaf16e74a5612b08f4e4878479226c89d13926a2dd690489ce12275a222c647d2114519e2744446295613a2ad1f11e8c8489d28b92a28611b1b273a3e1a689847ce90d24e50713938c39c46c83a5256c83a361d6ae9391c625cbf05da0e20e8d88d9c65790b13d49c46c758f3088a360be9485f92614a24ce339c25494a0e17e85a7e1962e432c2ece73a4648d90b5ada5a4aba8a9a8b5aca52d2902b5693a49512917eae86587189a9ce948948f22c66c8c90e728a4c4e95c424e7389714317c6984b9c62fd110f32ba2ba49cb89ce8ca3e1964e47188f8579c69889caca0e716ea296317e28a1429aa0e32c58ce30e74c5290bf1c63650b43d2b10b02dc4b93f3cc731962b51f17e24e7582bc4b8bb47c918cf38c2c616e9fa3e23e8c939276232196959252aa2ed1b12949ce716309fad29588ca8249c1d43caaa1c64a53916328649cbb41d211650b919ec58758ab19e9e8ad93a42c33c41cab47c226c591e2560a541cd31073ac48ccf192a983a4c117232442d211073642fd1146c4e433c528bb0bf24d190bb2dc5053521e3254545c8b))))))
(br 139
(br 136
(k 9 17 0xb927a2bc6688d9960d93349ca6e0cb2ca4f8930cb11e55887065865adaa381b4cb11eb295e2722d69e96625c32cb295b1165f8678b926e2fc9c97689a0606aa56538cb23e3341664888b4e44f9691322ba389561564086a99909f57427c9f8d512e40a320468ee5784647d33c4d8970712fcb90971560ee6785f0772324fade2d22de4f5191724ea26698a793d15646c598bb14f32c2ac4dcada0615a5d8b358c1335349c859a825544cd5322a95895ab6256a784d93350d2739c166918a197616614a27a51c5356f2725c9a61922e48c9392ed3b14709ea7257845a9615751caa9692b64e49e97627228e5d95b1574f4a5aa625c2ba2ba8c969296a393d34c4f40f623c5b2ec0f60f6ae9a623c4d49c95e5589592e2722ec935bd1304597e2dc678b353cef1150d316632c3bcbb047b022bc53c919de1169c9929e86082849d3242756904ba9e2aab4a3635427c6aa720d326aaa8555475342bc77a7a25e22d3919930240972958b78b929a132a09391672843bd5b13929a505330bb172172598369353253d44c3bc11e409392ba2ea5996d4cc2ec5985d8914e423c6b13959c5742ac6d3253d464eb)
(br 140
(k 9 16 0xa38579aa1cc4085793a2e4255392bc5988712e14a4fade2ca51d450872de2dc579960be1222ec2047b33c51c871452dc5f85c95e6c889833d1328658caf1131132bd3312e14d1968986599a58cbb11f14a2825349c9451968989c947242a78658a2956669a626e9da0e14728615e9e9361ac8f8b313b29e2bca716b2865f86a84582748b49d4504093e8984e51324e578a2937334cb14f2446487d176205270929021922753344c324a299a2bc2bc1ad1314f23c53945196a38a285c8ce2b46594a67a060cd24c578408998674acab07d1272049d97609f2569385d8932e4b312732c4cc4cd270b91632044e9760bb1cc9388b32c4e44f8bb27a2b503294e70930a397151d3924e5bd132bc44d3b15b0d625eadaae1262bd472768989293d276a992b2ec24e5b49e95e918498e72cc2765da3e1ce27a5785992e15e304a29370af2e44e9769983e8558b92bc4cca983a5a151d3b05ca8a3351f34cef04d88f58c6444aca7a72a98a78bb0498ce2ed5d2e454cb1a825945345cada2b60cd1cc19c154b32e52b0cd4cc48c5993612b334ab0812ba0810f62dcd929427ccd34c50c4791f0a54cccb5141965595e0e719622d2b2a626c5586c8b90a09665589b196998578cb2ec5342acd948d273dc4dc9785da764fc2ed41040a825c4478479761269c89ca46b2895a8a0aeb324ad4530a1a15156d12b594b884b88f07d2dc24c5b93e196528599221825da8215d28a69a722e2504af4cc28a598bb139282266778b9a9e5149585388f55c930935944e4af08f166659ee0a51222ac2deb894e628338ad0a52bccb0ad1725b84993b1960ab5cc5bae26486084793a2bc23cef0af1acbb09c94e39cb34f4eb)
(br 144
(k 8 14 0x2ac4951b33453c53d5d4dc5bc23d3715eb6834d071921929b9d610b19692a4e1d62bd3b0a78a52bc6684d86593e13627d391272fc2ac3989d073334ad1a45a4759ca19d1cab48f213727caa99a2fc65a8e14a9c96d1ca2b4f90af24e3aca91c407358c69857aa615b46d031272ad250a9ad2665430cd1533ac2bc3accb1763351b1672ad07069aa62a6578ab47c153324eb1393343253b4dc890cb0ab334a9875a6e35441c8fb1215632cf90ef1952725c4a695d08f5b4eb06132c495270af334c92842721a62cd4f0ad9d653d0761456ca79435b434d5d09f2da2765d8e515a53c9aa3e10313e3525daba394569394dc5746989a95d2ed250ef1d61333bc759421d6499570bb39c34d1f554b9)
(br 156
(k 9 18 0x2060cc94a65a8a2062fd1305799232ceb0cb0698cf2946c8698cf20e66a8a2bc2ca5789b8af33c25e9e96f34d130b317e33c918c922615a5daa627e514a98d33ac730ef0b32764dd330bb48c39c7b99626e24e65a060ce3645787311624c598bf20614a65a2612213641c74852942334489450e5224c93ac8f0578d917e2ec918235813bc6793d15e9187d099244d344c44c9306ca2651d4512349c314eb1071262849294733424e0e934d131dc448bf20e4aca2a6a18544c51537065b0a9588904ac7d604e901c46d0eac0a7a19a929925582dcab1d634c458458ce838338ee3e83ac5595e16534c6c89199e458c91c409319cab23434c790ab0ad03d604d309f3ac604c91a411e11e3391a1843497628e48c64a062760ceb18f70364932763990334c308b985da7a4585d88b3344cc9e9220bb3bc3bccd19e36450c678bb40c2ece70a711e27ceb12b0a28ce698eb12b2ec929eed0869834d3d13b3dc8b08911a154bb0c213b34c8185993e3c82a922d8aba2565a42ae59c51d13615810b7ace26695b2228ea78c8a862ba929554d440c27a698a522c1844f8bf0892b4bb15e729721122e4c885c96e51c1d62aa1dc1665daba9187b9a13245b9721b44a971302c28264b91222a4508954f4d5)
(k 9 17 0x2263e82b5132e49389da3628e7585c94a12f26a7589591b4ec93a2a0e52e42e5270eb684c085796d0d32e42e4d08c92953b4f460553095ade27c6486493b2ac3251b0c954d250699a12e4c0a9a08924c5b849ca2891225990e210b22450d4706949451cb3a7ab48468598e22246a46915e334a904a8a52ec17ea292751c7284a91314a23c32c8108141c5148396ec88a399149432c898a508f2bd3d36440c2ac9ba262c62bd3b103196938838ad3ac1a41a52715a2bd5504f9d6196938af4ac34c55865881a6e3bd1324e16e26eae9353ac28e658cf46c670d30c13ace53a5410399a62d28d8c914715a4ace91412a464895ade4f4ab0e954c6aa262821532367494d1924d52b1352a689839c57a8232c50a7a75838a8a3342bc1456451319aa09b2b884ec59ca18b34ac93a8a28a5c87785ca4aae99108724e24e4d8c909d09d1c46985d903234b91032bcb6840819c552e5911b108d2e4d094a9e8738d3095a8a6585ca7aaa8729911960eab68cd5344f454c4f45088f5149291b29455c9792315f1a69989e9232ac32ca2ade28aaa855a9a156928778779034955344c10410555335710b684682927623da9172285450ab8a15149daaa53499937604f9)))))
(br 83
(br 117
(k 9 21 0x479962842365b879a4642c2cc4accb12346c5f10b0cb4a49f04f99a5c85b845996272889aa2ce5584587999625440c9f1032a4598e523d27017c4fa563941aa95a4240c55a4ea38558669424dc9d9111269f8af04da42464485370909822ce4dd1928a2325ca0613f484a89292328d824c90a661cc4ccf32862ccc3845855d874a4a28b927cae93328a9494708b594aa93d1331669893923628e4e5214fc2cc971391822e4af04b8b32ba9491527219a305111195142bcb90731722d9370af1291724993727690a9e959ce27213e2862cc91a524fc4a4af4ac4dd511372ba5544fd5f13753c5789f12327695a421362b49584e5212f291854a6a2ae4d4afa523944853f4c4256738cb15e13e4fc65abe126b28958af48d193dc15539ca38af08f2b521049a424e52b0931430b927e3983c9267389593332c334a11564f839c9f2a42e47492739507048ccb4ac3cca90a90a92863cd2b39c32c4c4e72a21969c891a324a822ce73942ac7187327c12a95898894a569f9211ca8885c93f123152a285ca4e2462627990b26a9b89f9c68197e2be1a626638c5096e11112c4c4888889a638c9311121d474ac2e6908af41c24cab0ab49c38c51cab40c34c2dca18ad262256a7a4215a9991920e15693a761561192523a44526221c930690da19c3d95e1a62ac578568870ce49a762841ec4a49e91924c1d249b022322a29c894aba9d823caf4c4334a10c140c5b0bf1221b43c8a31a615d4a4a8982888ae8aea7216e0f6a188f27c8c88889c8eaaa82dc9f4ac1a43086d2b52148cef)
(br 147
(k 8 16 0x14626e9c847a8e2468d8609568182ad034ac204948ab484484558b73dc4a45150343ccb08f11b1964ac559233dc879661565f8484548cd32c32c354770cb4acb317e8582bccb08b46c2cc65a16066b1655855afa0cd4c42ad19196a28928a2a324f488a368199e1221662444d9921523142e50328c4b80fa5997226cd90a2a061f26c8bc9ca1ca948515034c440d11137484cf1192622424a48713660821cb335447c9796b2ac1165c8d52bc3049584dd032525489595e1023541f4a915690996798478cf12314247c889664ac18a324572ba23c314b90af2ae47c5089714615e2ae908f66a94519e7980ae2e4af3cc9b0f32ac33c4cca393d19e2fcb9145166408ab40cef)
(br 157
(k 9 16 0xb334c5bc6a9ce38c22c4dd2b07321c778b34a43dc779c605f1cd1b34c1ccc50873943149112e1966494a11909138c5583ca36354d31462a4648fa0d52363dc40cc528c40c0f27396613740cf31ee6c8ef09c9b27281aa8f8409ee9085152b23e3e48b10b2cc47c859ca1392523e49891605b2dcb326a0c2574e543c2baa2a060ee0771e6c78338fa21c8b03388a21c790792cc4649705312e57422cd5484ef34cb907783d8879166a8730d532c21e658629de479e64dc32d1b0f71e65189ba0625e43c7790334c3bc468770f3139325211034d43cc8b1f2394b907d10732c6a9c657895846cf913e23d0f2421ee5b8ab1662621cc8587c9313dc3dc7c9721ee27cab23669846ca29f22a4958b71568388784c84c87d2e4d33bc43c57a0626a11e21ccb1564fc7792113e2869590b17322c2ac484a32322950339c2a43dc8193e26aaa827c3e93224451a561253bc4791126240c9095a1126441e5312324447538ccd)
(br 167
(k 9 18 0xf32563c8c93641e619e4f92b3649c87b99245819ccf1924883387917e7282dcd90f932c4646c8f21de3490334c0cf1a619652902a2848c911033cc65a6e12e28c60859848a1669848ade1f2948e60e52446288198232c8f08b15234c2949191133c659c612633c738798732fc4842429b8f72a4948a332c3dc818a338c38c949a64d84d8998d33bc624b896909b42d2b355311750b3206798779c639c20428cb31de7b8719070a33bc3bcb717e33c8b018a599e64d4718e71de5189119e3c81373cc8b1ce27271a5611a1144448140c1c688a6a2ba0fa4087926a599b224681aba2ba949811033a42953926216640c9ca6a15a9087788b14712b22d1f0c51192650324c2944488d1227c8818f959440c599b26982044b95a1292b43b8c21162a8910ad1b23c9ca5c87182a4ef23e798678e340c0c121ce717e48c0fa5c90f34c22d0326e0672fce30909a622c4e4e33552b0e307334c978f71ce33c5b06a9a61521b4398951ca0e62e4f912b354f32064dc33ce326c1923e4f326a40c908f612a2463cd2b0871c633c38d233e49089ba066584a87995213d4649291124281871a7e2ca13f21d512aa4949b892992484f946caf0cb21e46c21e27c7342c59823267a8a27e51d1b25e43c51d3740c1d465895a3607732d0b3dc50c1cc484b924c458a310f13e6587c845a06479ce21633c3e48ca360e6948488f90f92068797221e4f9a60ad34c819450b92ccef0ef2564c49c91112943c44490a062a24ac43c919de20612677a422069895a0ea598369472a40f2218a90e60cf40c918ef20e4fc8b08f27e8786590334c9f0989521b49138ccd)
(br 152
(k 9 18 0x17e25627e458909262544f892922698798739d26085c90328c2fca91352561351e49f13540c1d5210753e43e4910f91221f28789f1b41e4a93342fc678b90b928c42cc11212f22be859a62061a68594a2064bc858f70f910b4fd0f10f4accd0ab1a62f67182cd2b3dc484959e61e6b58738b90a32850b0e511134ca50e30ad42c30451a5623e6999a19a21e19a859f219a5992132c5f67c24638c394f3216488718f325642cf71960b93dc879a615f21652cd329434c7187196648439cf90ad42c39c7ba566681a64b9f211f48c659d24e41dcaa9ee28c34cad2043d82a91a5c83dc97182348a90e908f2a4484b91350f74aca31f42e4488610ea1149c9210da0da19623c7d2a41b4308753e4cd12c81819e718c1244568798ad122698518d31529e84897e0ad242698bf2942b41b53f13540c9084f9521431d4f933410f55d6b1a63dd2b1cd8b0e50a2a062528f9a6166266739371a61ce858a285f8e64dc71a062728892207d1023dca31211212aa8f91134c2069589113e9a8e52e439c47ccb07340c918818ad33c47c819a62562ad0b0d32062ccef13f2163dc9592107b3bce333577091a561ec0f728d2b24c08b38d2350c998779391f248455435521172959510b91ecf3079a5638cd30459c681887887a462527988fa421e69589ba066595e1333cc1e6999de1e695871a0625e8a8ab8999f24fc81a4a1c6206978979722ce12632d5b2ae3bc9f94b25694a1e2062068793f1ca9b8958f713f39c81a161f2216718818f74dc6a824c8115e5c8204d526e5481ecd50d50ea298cb06d304568d2908908d30af2ae7b82e4bf40c32c818b91c655d0f10b4ac55ccf0b3871aaa5794b3bd2310f27e3bc38c40a061824a8e54449b)
(k 9 19 0x3bc4dc9f1295743bcc928e4548884cc9ba5213ea5a3211f2461f23bc71a8e11b3e4ad4a41f29787ca6e48c48d291668c9110a103686256a4220e42cc95442245c8b4877aae4cc5a5432ba1dea3a522528ca560738e32164992319290aaa17239c5989b0e90a5324294bf39422c72822d391f44684644087a21633916464408d225ca509f12a19640c29474a3e20e8c9162322948192e2a832ca521c27a46495a0632c9b0da09a996949032a23e48c8f2698154a50b91f42323e8949192049a8e50c919e0951cc551030c24687d06120416c692942fc9f936458325511f2464790cf0a52e497364548c108111915a2a24794a6040ce529f25c40d948cb922a14a8ca7226c91054a5624640c48c48c6d574afa3203244fb52ae8458a96c46a46d32295847d5d232598ae8c88da9fa521162b64ccbc8bca86948949923653505487d07d5b464a562566c9555c45c5510818cb11e448450c22644882591a2f246432c891b4f933545))))))
(br 69
(br 167
(br 87
(k 8 14 0x1233bc79aa63ac8f0759727b8778bf24c41ccf1651391720f92e53151c7b9515f5031e643c8f8f719e818eb19e47c9591354c658ae1ee1f254cf31cc60c39d471470ae7785b9233ac7b8cf4dc4ac878bf12319e838e71de43d4349c9598a27e1525c4ef1f426ca113f23c8f827a879233e4cb3cc4dc51c4ba56242839d6948898bc83bc7d464988da1ee2e2949474ac256444445511272569c88a25236b0a1394c43489125432c25ceb1191922e46792b40d210648690f2628912a4d509112b15254cf727e3e4192658931222fc95a061ee8787b92323e43cf346c27c8192647c9c8f726e1268798a2fc6688d849a72126878958cb048a1e9c93e13e668b591f21e81a8e1ee47c1573bd3915232d0f3cc4a41294acc52624d5110a526a92823c7512b12c4c4d54842d69590311e5f9ce09740c7991b20e4dccf12127e2524dc9a81cc5719a98aae21e3355148ce3)
(br 103
(k 8 18 0x4b852afa54d031ce122798f70a993f3cd37012e719525284baa68f8ab9232224d88f8e705740c4d8f348d030f25a5312824e47488f83389c91e81a324dca50658f72952951426a15273903246488919290f34c4908e32950b1031714fc728e946c4e447ce541c3944640824896614c779e60a52cc1228c91e1aa77a062161228183e4913cd1f081952274909961192445f87d4440d2388348e72546588891f1963e9070325032746a97e4382a43150b222738a31d216b3cc409112cca1894a4655c8d8cb26d270b19291d246451c55cf31927c93a4e440c24a9c9226989f90326a6c84f90348440d112e438c50c8f05ca22644a08624a94c4b8848d714647c92227e28c38ca3a0634c38d0b27c2cc8f8f70b340c479924e442c39d271030a95151f0f926e8d881a4625240d113cccd)
(k 9 20 0x932ae44424c2363b88d936ab84ed0f51ca0824d294ac51d2708d8729723ba3e7990709b2767b8958668b93649d89322647c83a1607d3bc1f50f11247c3bc242628cd38c870ee23c3bd0304851f25642ca5811d1f40c20662a1e7192727c11f1dcb71ca1c6779033cca3047ce311e0b726c479e611e38c9f206668c139c27c48c42c959ce41c8984a5310ef1f449c8f444314839130e620e4ac5324cb710722623c973ac2d6958ef05b92610e8892748c2e50b23e25613c874e52b23249498817ccd2843349485b47c1b26691e7b8508b749c47c23c7b16e11ec1843922878439de7982a25145c90e77a061262a67b9230f747c779c61272dc7b9d605b8d50ce2785f11e758858408959d6444c526c488d905f0ce1d24c4910eb1cc1228890e6084794a739661e608f3acb708f8a39d695879895a3e939ce14a4ad0f12941c4ac1e62d88c9ce2f849d2b13c0ee2dca543c479ee28e38c47ce724e1ce758f70e71d63dd2b03b9ee49cc94844c443d130f733443c83a8a26244ce310f1ee8d9f21e621e23ea393727d0332c0772e45291347c5144f1074a40468ee5cb024e43e91343c6a8226338b72a68f83354738c51c9b27c41c41c9320620e9f90e2a642c3d828e5c8cd47c9316e4ec6c90325c36465865a7616632cb70930b92dd1f0a9a3e3649d92e7b828e499724a421e4993d25221c4ba7605990e8189756c4ecf710338cef34c24c8f8e31960a93dce70a992239c91a061228884acb324611e818859ee46c40ccb49c39c8f86aa1632c8704854711b3dce313f48c3dd0f2061c6858719de05ba468f890871a3e43c9320623e859a65c83648892719625669a8e28e498444e348c51d5309323e5b86ca168988586590b13e9187b2ae0718ce9195b4445149b9292365b84dcb72522568884ea6a51ce73acbf)))
(br 181
(br 119
(k 9 18 0x49d0f38d3127a9a93b25689898a4a3a4a88146669c68f89391f27a514294988cd4ac245253e41768f871a1e34c758ada4e948988b90e30b940c8399a2767584b87725641c40cbf49d2113120e43c4f52b10f4a41c69893b47c2564f53115b4a5270959034fc2ad3b24e8c88992b17d4ec27666a523ac56c8c93d2824a5270c59108982f9e65783592619a7382b96e23e14a738ce24e6789392b1763349d88fa2634c484e31dc44c69d3d13d5142dc1769592624e43cf34a428d3712b24e5585d8959433cc89a3e24e6782c667a6241c879451d644ce306c24c50caf057926948ab9c61e65081e6aba5643c93a8e15e2acc188792924c44d514ec156798e339c4ac2ae9492b3cc28e668bb38c89a3e23af609593b08149d4d26e8c851d6914749c5089d9f2a28558f94d44655111926e92824d450bb1e634d3b0f349c75a5224e25628e2952746449d290ab2524dd255042527985b8bb146958d320603e9e693956286758958f34dc1e6498519ce33c759c6909122421728c92513f28e4f4ab090a06444e328a0bf51c5ccf31761e66786aa7a93887a5224e9b8559291ce1567189316e4f52b05f8932e428e5c9e651443c43cf32ce7185f89399256c444439c611951c932ac172ab8af2765ba269c834d3b0935144ed0f24a47c19e5da4e1264649d9273acf707b9a61c69891314a26c938889272065f8a1955111262c189313927e7191f1374a441d512bc2fc670770eb24c44d1f14a26c2569c95e15e0dc24c8f8ae6696e15656c4fc930d33dc3dc49cab2bc2bce315b24e22671a222324f5030af1c623266a3e4389891111149c56d4533d23)
(br 103
(k 8 16 0x26e8c852a6a1574e48c90348c196529074a421e444731530bb3cca5a3e21e658878cb1222865794740c4fc3e50f4e440c728818578b94d50f10f1365b93748d3108da6e50c1e68f90311f32ca18718bb4dc50d0b13748d3112341d6311b2424d8bb4dc8592510b50c9889fa461e64444dd0b2cc8180a914d573cc8185b5031e6648bb1228f81c53f16d26e1d448d314848188192226e9c9c626a8399a13642c988858bb0e72cd1f09093f1664f498a3e0b35049c96511f55d373cc8394314326e47caf1210f32cd1109e95e2cc5f90748c252798d528a2cc43c79a9650ccb1190a2ab627ab396650c14c449651968f84e8911aa2e4bf40d27)
(k 9 17 0xf32365b9132162c652c9d82ad5349ce72061ce7181e67ca4e28649d291294ec4ec65a427b86688588591f4ac8d87b9665b90320e16e75866815a5599a3b8628eb2cc2ad0707999a4d9ce0ab3dc334e738c41cd34fc2e65993f1960b34dc8589fa567389d8e725c8983047b9662ac3dccb12e93834d3f12132c10e4ed5f1967b85d92e1964fce741c3340ab4accd1532cce71462561ee599e644c58c988f72267183dc8732c2c6668cb24e83a3e2f87389d8839ce5d90322628c0f95e4988914dc9294313122624451a3e7984c4b938c1ac44c7713b21cd307d13649c4d47c89d1ee28a38ce7206529968786a87b821d3b246948d532c8989d8908f721e959132365b851c488ee4a53127650c9fa3e4ac4a47c90f24265895a2679865a0623e2728783a8bb3342e53111327e4c42624a48ca3e44c4721e7989f93711321c0aeab9374c52305c8bb47c13f2ae798bb47c2e490a5644ccd26e41cab38c3348d9371632629583cc9b20693883a767387b91b0f732c8990320e7595e10b10b081a8a8797220e899a621e26e26eab86ca1e89840c1cc9347c48d0f21698843c859394c4918579569f9c61ca7b81c681a6242c8d89b39c44c28e8f88721e11f51c879261569b85c93142ce314541c38c8199610b4c48f9ceb189191315642c8182440fa9593a598cb11f46c4f42755b40ce7172938938718919ee57871931226a385790721c21ccb1212dc28e0a67baa61373dcb339c56d0312711b39d0b3acbf)))
(br 146
(k 9 19 0x4fc9b813e909c63cc6983b83baa26784f8af27e94a3e1e64dcb70bb16e48c658d325683871871a8e1e638c5ba3e77833c4fa3e2dc40ce72dd373cd2348cb933c40cd307ca6e658658f323e40ca90b92ac4dd0b12354c7709b8ee244411290d32e47c95a1e61e61dc659435ccaf0a193f3dc4850b0ef40c40d0f26c48c42c81a6e54c4dc4ea6a1ee5c8b72fc2a6c78f708f9524a45c9390b926e7ca8e1f24dca50272b8a7e5554743c52c87a1614a2c6c797d40c2ac679552a62c6818e71ee15e20667a1e0cd47d0b4d41f29c854aae32d2338d3109f1e61a614a659ee1e63dcb70958cb27c4851f16640c3348f0839569f9ce19a0cd2ec699574a4ef09499a9888f8e71ee1de598d324416e7b88f9a65c847cef0bb3dc4fd230bb46c5187b92332c32c4851f1de799032bd3b0598ef13d47cf311f2caa189f9352865050319626a0ab484692724c45789a94a24415e7988199e5cafa24257c9d83dd552eaa0842d413a46483cd792627c8aea32232b285e4a516e9ca6e0b9a3e6792b16643c144528668bb26a3e8bca8e739070e72fd530e70b29725a4489913e43a5410e932c282678f31034f4a38f74651b49c4fc6986990347c8382a44087d0a9324ab3bc4c4cb0f316e8d8ab9072824d427c27d1f15e43c32c46952a390b38c2c646c9595b09aa8e87855a7e27eab9c657c858c916e5f84f8f324e1c6878a39572fc43c47cf32ec55d0354d13)
(br 174
(br 137
(k 7 11 0x1e623c1c65147489a9128f93ea3972758cb2069195722227ea39c624c0aa244f91514d438d1147c44481a4e42cbf0d91e619634cf90a3a727189d95312674a1e0932ec5fa2255c24cf3276558a3869a2247c6653d2e42e4559515f448c4e49ea226a8498a3a561269191f38cef)
(br 117
(k 7 13 0x27e24c6580f31aca3a565b89e89fa32598479960b74ac9f39c4dc6595b2aa2cca192b12b2329f89babe7b839c938e34440e673a3624e46c9099627e4dd2312942c42c38d112468197e09493ea394327609d9929b95515f0bf1ee2dd474ad2123214713d5551127caa88f15659d3b0ab4dc2fd4311146451d031429188894749cef)
(k 9 16 0x139057d392ec678ef1a612b1f4d948c5b43653d4a415f2ec748959a63ea3e091b22af8d346446c9b89c8bca6e918ef091a562567790b4a433a948658d31d23e53d26e878818e713f2567b8af9de8c82329eabe2324f4718894a4252658b31c62ba3e5284dc959760ee25cd30959e628c558d347c34c0ee69a724a4f70ab9e623e698ef2dc0d34ac479de32c5b87b8ef2221dc44a1e0cb3dc77a6e2522245b88f1661ee6585c9451dd1f05d9de16e698cb4f4a511f18a28c4791b2422363e490996738878599de166698e72453b077a8e39c57c478b713e2788199e2564dc4dc95867a6a1c68889e26a4dce70bc89e948b747c48c42d2b11947c94a7e0a5aa62be9b941484919192222361475451f0778f751d2b09fa563bd4110b0e32168f87199e28e73a6e94ada1de16e8f8505371964489b91b1dc0949a65c8b73bc2ec4f8ef39c5f53f4ad3b09fa324ec9c8959de50c51c4652b3029b83dd2b4a41293bd2b1914649ba460f33e424464a3250c95a361e633a9583086d38c448799636c458c959532be51d1908c8fa6ca3ea299a23e08c9963e53d28250cb340c9b89091b23232d1f33c5b85b8b313d33c65887a8610333c4dc949968c84f9191192424442999e32c2e4b747c1ac16e4fa3e25c558b34acf30678afa7a81947055a068f97e16611f5a49492128255ccf256858c485fa7211f485790bf2867c94113717e948558958bf46c479651028c9ee1ee2324f49c92912942c90a6e2165f88890f0b34655b13532c4d4669190cd484465110659453cca516d14a5987992212274a3e0cb17c6a88c9114fc8788da3e1aa5f89089f17e55a567386782ed4327a9d92b0e724651c6788ca7a28e5591f40c33c8f8919292225986789b51c47ca191928a2ac479372ecf33bd27)))
(k 9 19 0x23e899a612340c9a89a9d65f8608b71d612a5fa8a11f1d46095e0e551452cef5b40c5114f909d4a49c83d0d31f256834a22234b911128a206939291523bc39c4a4f31de34cf91272329c99a0eb10b1c64a53f0cd1d6a3a563dc7793d0e913f4a53710b4d414a95a0e19642c7793f16d40c272759034dc7391120e4fc7b839ccd24d6d13955442d634ac4dc4dd792940934a52b14740c5542956d4dcaf02be95a52b6a76908a287392b4a49b85fa062a638d111d298817e7b8af4ac0933dc558e34ad3f0e74ec26e28a6684997e2b69593b39c67a0627610251d371474ac7b9de13f3ad07464464958908afa5616d4ac71a7e232ad95528619e2329f8cb15e9b99a28a4acf713f11e1ee5789596e758af8af19e838738af0e74445b9632fc26e738f720e9da361d638c818f30cb12b2fc5788f12b27d0707197e40c8589ca0e222698f34fc4f47185488913112b5149f51c3553b1474e451d353bd130a520632c738af0599ce858bf0818ef4f49c99e0e54f579052a424e432d193dc42c658cf1313dd3516d0cb294729454a446565062a561994ad550cf50c5cc595432da8c88ca6215e898b69432aa15e899033bd47054a8e4dc26e798af0cb44d5f2762624ad692ce1e6ab88d937252b182051927eb296e1131dea382649f1de32cb2ad24e428e33d654651149d41)))))
(br 76
(br 102
(k 8 15 0x25c9f1351521294d44d4a91b4af09f15e51851821e4dc7d27c224508da57a5627e27e8392b3ac28c444af40c444a8939095a222324450312636813e368888ea55aba1034641b4932a4e70ae86d15227e13e608af236959e61267b84453f07d2a4ae9d609f3ad352dc21e8888c91111947c2244da524f9a612226a578a79262a5690af4d4ae88f06995e4f84d4af28c29e7996e948698579c623d5108f0a94a5410d30752bc3acb71728c9de0312241b49488a1452dc8d04d8da1a64688f0770d6114062448da5b8962442249f01b45f2dc478ef1a61ec3d09706d1cc488710f2568778d31d4f9)
(k 9 20 0xee1524d8930f91ec11e1dcbf0f60ea4d8d204a97e5782fcef0751824d8579e63146928a1825ba4e1cc2fc1362ac4a4f30ab4d44997e578c509f206699451f40fa5983e95e51412b3cc18ce353ca288d9365f8348718fa6990e06d0fa8c8558c15049c81268d95ea78e30739112fcb31aa34c2ccc507ba72a29220b71ce4381f4b3314558558f31c65783e9a69d84a85b8d53bc2dcb30ef16e6282448898a7180fa4aa721c62bc489f209112a7189f1262cd410f93bc1f4798579c61a42a47caca8c8718ef0912751109315615688a065f84389720e1661dcb713e0ee778a3a0613e0733a4b747c21c3bc9709717ea38b74444447c84e439a564a9031ca27caf34d1304389595e27c51a4634c4989c9451525b8314b316e16e0da57895a6a2ccbf1ca9482cd031562dc6985ba762844549495e74825613a4fa6a2564d4952fc1663e96e0870f62bc488952fc5588f3bd1104989b0a9314478d25349a9510368d225495a22252a28910910828c9827583e819c3d1ee1227583e9a69c8e909f1de8c9110a30632bc13cef0ef13e518519663e877aba10328cc511a9c86112e3a44646993a0b495e34c468973bc2fc9d1669483bc699462fc3149715e2344ea22228718eb07d4e43bc4e89c95a698e90ef1a694a6a07706292e13a6988a3083d13e2242748d15a244f907ca0e2dc57939394b9))
(br 62
(br 167
(br 89
(k 9 16 0x22a2233c8c95106789a97e338818f60cf204758c923c910da1ce1226c9ee19648433c3ca520f25e4d50b899e8c8454819254645a5272fc06733d0317e6c89a9724e84f84a86c93e26c6709e10f2dc5f8ef19e2443703399e13644c9f16e3b89c85c9b27b85c90e6981924d902234438648f70ee4982a93e23c0e64f84f96e24c0b92dc931366489489f4d47905b11b1ee34c7b040a063dc8f244cd04d5790b8ad24d5311111aa9c8f21c620639d3926a4c4b928215d0874ac4510219e3683cae219e9aa520b74ac47c5b93e39d2109f11e34c7b84f13940c5b840a565c4d915d0b62ba888ae84fa066c85bae217233ce70e7485191392563dc8186a9ce1b26587b9a63b94629a07a5c5150f67983150f19d3113b5a419d55040a322dd4113b13110223ce70e74d4910bf1ee2626244d9ce17ea08874ac2dc9d8cb0671cc47a722e2604c90c91969089d8cb09b19c47c659e63252905b0910be678678ce2fc5c4c9364a9)
(br 119
(k 8 14 0xe32747b0889032fc5b9360b6498056498648a91263d8792dc1264e93e244eb05c92627c4d99a12b2e42e4f31854a444c959aa10f2662329d8949527989da463d8918839234a4c924c2dd151191924f8949527583d824d511854e4a09aa4dd0307b1aa0f3324498a3a46355291234dc48c9b96e3349b0d519a09124c4f8674ac27ceb0cd26ce32bc2dc9095d19a40c2bd351ce10e10e5782d9ce1265b8c2921444e31212524089d0b90579722843dc9338c2bc48ceb1114bc48d2b15d44c4c50f2dc2bd030b939cd511105b40c38c819191394454b08726ccf28c2324984c4d51722627195e1722bd2103d89304b27c4da8e15e2748740cd3)
(k 9 19 0x930cf15e2fc9b09b1267384ecaf19a7186689c95e2fceb0364cf21e3ac7189c9232bc9b16e1132fc2fce71d615e7187184d95e678e65487593b07742c42c8734c09393a2bccb1131962bceb0cd1d65184e8cd0cb2bccf27c33c44c878af0cf28c2524087927ccb1d62526487590f22642cbf2a410b3a49f34c1eca09390b91510a358d292821d68885493a152196668cf2bc6993e254e34d409d1a4bf0931a68c8e91b213a1e6579962323a4b711f26e39c15e39c7732c718eb0af06495e798e726c438659465481365499628c69902051c9326e334e322628c4d95e15e75828cf30919c65792721e42c38ceb0eb26c2162bc730af38c24ceb39cb716304095238c6713a1c6578859462527599609993a3ac7303393a6589b1260ce488d92fc2762bc8fad2604c48690f223e8c9410e34e4514719b26993e9586581d665952648cd146021ce328ccd1d42dcd315e25411f19a4dc334e728c3c89d0cd256579c62fc0c67387724649c9b87915e2528399623e6982bd0710732c8c865a561962bce31a61965f9d64fa421113cc858e30988ce21e6287188734c3d0ae1e4888d923e274518a3a26334cb10f1a67983cd37246355271d64f8a09312727388f8e30e346c34c9b0c52562e49d9ce1aa2e4f309098a4dceb021e7193e4dd47179262918f332c2469b8eb23e24c799925780ce51c3da627182da262264c4648d932c46c34d1319638caf0cb146262888890cd38c2365187b4648f33c38c32c4844f8e616c2549b27426c9b88599613613e65a8a2627191b2a41cc4792612613a938b936421cd30f31ce21c49849a3632caf2fd03)))
(br 153
(br 119
(k 9 18 0xee2cc28ccf17626c958bf2a44a83b88f8b6246818e728c5d8d313a26c810811362bc6908f25428c6d66416e548f215e0ee152648af23c58c4aca31812bc4ecd30d364409344d631ee34d5d09f11324c27c51a6a1a6ae88a5c8918911232d6988b71634d4e30488d3574989aa9c8a2819e2fc6715e09f2fc9d2a42a44e8f298ae21394c49291328aa8826d312f21a6335391391765e491aaa654ba93558c2354d0a3574b91920cd2e464ada17e2bc5184e97693813e578bf51c2bd230c095e5b9d63524e53b4840ce2bc9f8f7081484a9054aaa9ca820f61921ce6791e0a31352bd392e44c4810839266985f892aa217ea28c9274e90759c6282a29571ce3325c8528a893a0b940ca30cd39c55c9b09423c334664b9574931312bc514528a89262dc6685989199e39c5786696e16e5d91e11313667867aa22dc8115d2e5910c895e2ec69a768c8758498b31c69d86709d55c16e7593b1e42743397605c93a5b942126518a91ce1520a3aa639c5ba62b88c2a723025b449a8219a5c5512bd29)
(br 129
(k 8 12 0xa88a899638c54411143d3732c51c44d2f2ae718eb27c19a32c7710f1c6a3891a6e49caf09f1560eb2ad67091a62ab8a08649d64c45445454526291a6e0c62acaf15f1568982ae54c9f275271265f88888c859a263b8cd0771671728793f4c415e8caba71ada1dc4e4a8b0a21ebc83b8e34c513286a38668b955c28a4949893a1963c8af49ccf0cd075b323c84c4e316667838ccf2742cc2accf4fc2742954509d49c4997e11e14a9b89b8d62a649cbf2bce7)
(k 9 17 0x558b910711e9499a1261c64d8eb2bc22638c758e62e49d0b734c3dc5f91119e648718d31366c82e489a2238c494892a21d6648b3a0e5043028389da4a94a6a1c61767485b9a61133a4af13a1a627457a7e3649519119911523eba88fada988af21e33c858e74c475ae23a42ac8982ac9f0cf244e31d68c8c9065a8a9a93913b23250c9b82bd714c46050713126d292a42bc2ec24caf3a48c88c9ee15e738a0873a625f8499b20b73cc758bb07742c32c32c772ac41c718989e626c7595e19a2bc24e5b8ee73855946548af9530e751c5ba62548791121465c82acb9262888518b705d99a43d4516d0bb39d310cb16e4c4af1073ad291713241ce838e30af3cc16e719ee0e72bceb1a69c85b8eb1a61d65f92714547c8989892723e7985f8b709d3ac718ab15e334e74649f4ac1b4464bb1a62741d68c8f320e3dc28c479ce1ce3dc69972408232578a3172334f30d32ec770b73242dc1292748d9965d85183b9961465b86695e2ec26c5797e7983b8f715e2ba8c9925484d8a31760e74c46595e1462bcb90579962ec32cf349c4649c9a60861c647c9590712932ca32a216e9f8658e31ce578d333426c9584e9112625f8cb12f38c39c5d8af12632d073ac9f48439c11f38c771ce26e6789b0eb2fd531451d6a1839c7ba722c694a4a17e8987385e51f38d310b909493e3c84f89d3642e4911311b2548a889ba5264a7e26e2a634c2a68f8939b27b89d8bb39d630e727e44d710eb32449c738932224ed394641c65c8f71ce2fc5d81dc9f0bb39d190bf4a4548938f74e43dcc94840be2ac0be338ee7383ba1e12621e3dc4f09317c274e70738be8f96e09113a7388f9a632c39ceb27c4643384e96e4a464873952364bf4acb3)))
(br 174
(br 102
(k 8 16 0x1632a4648909191212324f81e48f102738cf04438c4788126e6c87388116e888245192f25a415c24c7913e0f727c7307186a488779469c88d8778e71e646ca303b9de69a425c8a68679471cea092328e39d190f2d48af9720ef465893425e4c097109fa32b4858cef12b0ef46432c8c9667b88c9a69c89f8958793dc5d9b2a285b84d952152478cf16d0a893f1eeb6a3e26c2dc51a5610b1e68faf209a9c6b18f727e9293e27e2a5190f712b2dc32d1f047a3e7188f99e27633c5b89b4941b27b91f464b30f30f738c7587b88f2ec47ca33bd29)
(k 9 19 0xe32563a448d39081abe8c91b2ec4443cc0f7484c538c7390328c206af8e72ec77a760ef4ec9104387724c5988c8bf2445b8a334cb91520b71e42dca91370cb3dc4ac9ba1e0a92562cd5f0ee8f8909ce3bcbb05f8c90c921e659192a4818f70e92321e4d30f319620667833a3e2528788f91b232738ef12b2dc364d30613dcbb51434c4a4f716e40c738e328ca50f71e60622428f96626c4ac9099611123c23d030891d24a4cb0cf2ac5b89491b3146a8464b32e4a309b2a4611de4644d44d4611de3385c86213610e4087b9aa2ac6d12203aa06338ef6643dc749191034443dcef1541ee3cd3721640c4851f179206a18479de17e3bd1958c2fc40c9f09b9962726a8b739c878ef4ac5041525fa322068883cd191ee5992946cbb0599722a48c83b8a923c2a49b1223c87b83ccb34fc5d8cb0599721662ec39cb721e3cc7b902958678af8ce28c26c5727e2323ca066ca4e0c513918a8c9410cf3a43548c8b9444a304f9d24ac549962fc19e5c85ca720ee10e88888888abe678779262dd1910f13533ce92ec40c27e6784f9de749410e92dc21c9593f0ee47c3bc95a8e2724f8bf16e8889f821d113bd1934c2cc2fd3f0cb40c28c9382b9192cc5493f33c4fc6996e6ca261ce0e65b8c90d22566582cce71112324e44fc85a06222a887b2fc910ef0ef27611e659ee13e3bc6706739c4ac3dccb11e166888a0a060b34dc778f7544bf2ec0933bc8c92726e4ec5096e3dc738cb28c17c4648893e1225f8ef34ceb))
(br 160
(k 9 17 0x1ee0e934d131c60cb15e39c670cb15e15e758a19ce38cbb2a48385d8e722449ca2a7213754c54c42c6c92949ce70e723217e6c88ca724a4f72cc4d44944d52742c464eb1e626a4948c9ee22251c5b8a9a6e55c93a2641c9f0af1132161364a42bc73a627982ac6719e28e47922548d30a92723dc92873a621b24e5291131ee226b1a3259833d270f339c838f70f723241c19a57a2671826e939ce3a46ca161694c444d192166993e9f8738798439c62acbf0e32dc5185590b0e7364bb0858f32fc2744d95e15e558a332c2ac2fc9310e41c2625f9ce0a92fcb70a90bf16e5d8d31b22f87387ba8e38caf25425ead89fa1625e9483652f3dc3dc9f9ce2524646c9112fcb30979c626e798e7111232759ce3345493b1124e4578d93dc2dca38f74a48389f85d99619a6ca1620e15342ce71e61e6b7889a8e2227585f8d93dc464d549c9f4ac3cc3145d88597e93849c5f9763cc4ec9f15e658d30b71960be698bb0cb2a41522ece72225f85a4a9976578658e30e355451d2b0d317e8c93e7588d873ad21c64ad2912949c8c8af335210d513f03bac656caba6225e2e2aba26226196988959d63cd372fc2d25e4cb2ca36527059893a728c95b19a0af46493a620bf36449c34a622f29c88916512751c9ca3228e4e53f44c23638ca91124e449d19494cf13f17636438c9899e19e4e4549662bc2bc51d272766a8988489d62625d8d908c9d64e8b290b49c5797e73a0617619d5744c9f9272063dc4d498855a4e5789ca760ab2fceb033a324887584d8bf2bcab1d640d4709b2945185296615e24a298670f715cbb09f204a909c95e2ecb7052a0628c88854a4e2ec4449f8671468999e10309f2bd191454e4448913544442bc38d131035142ed3b4641565d8d20da1d690912102514e934c12b20494a6215225694a4225651519334ef)
(k 9 18 0x15e07b38c5985ba7e19132d2b1e6948799923bc81831e4f9c634c27caf1922dc47cf30f30f3206478b710277a4212b4e4409b22e2545190b71a639c34c919ee2062cc858485373cc484f70a339c2ac819de23e40ca99a63b8798e7216484818579a64d843d352066584785d8e7103246578d354c2a45e5394dc12354d7126a4849b887ad24e855cbb2a29484f9725f8548adae2294b584f8b904f9523ba6a13f2a4812c655ca585fa7e548e70d31e434c578d22d69c9de15e55c55cbb27234d531351524e4b30cd1a61e6578698f20af27cb927290823c791572a4295791725449ca0671a620abad24fc9f152192778b49033a45a5190a90949c6778958a9206b2a720e347c8595b48432448569232ba83349c9030e32ed6915298854c4fc55d3538d311b2aaa761e640c12132d751762cc5e4a34d440d1905c88115681877a762b6958a9a1646d69079152324989913121963bd690e71e65c8d912126a9caaa1024ac40d39152b2a4e23240c50c1cc81a7e2867784bcd92cd512aa0579523bc8185bcef5c48f1070a93242a5472ac27e5b94713e718819729c8244244e92ac4e91b1c613933cb94d41deb885584889b11e274ef1965487193f20427c408e91562e4548e316e9a8b30b49024d5034c513)))))
(br 146
(br 41
(br 102
(k 8 16 0x32c5d8690f32e46483cc659420734fd691ee5c8398678e75bc4d5434a4648229b22d2369020d23249106d06d2dc1ce5c8e34d42887189a3245a415551055484812249f06d16e13528413e959b207936450a7e7b8948389b2679660af08d38d3524608927c488d947c4785689f33c4dca189f20464a061212240d2478489921684848f0dada89c84491e48d5308f124484989372043cc5d82cc40ad29da5213e13e5189711e1434a42ec89204e33bc4ac0f65044b0f311294844a420962ad3923425c4d89491236840826c8112e1dc6d1120d49f122324a9)
(k 9 21 0x274818a31b209740cd309f1693e44e44b84ea06314478b91a42361b4670ef1d433d030a113623c779e625632c4d93ec080d2368c926c658e311a5495e1031de47cf31461032e48d9a639c2e4e31664884d56f17e5d9220bf38c5c825a064b82e48d2ac3bca3034cf91b43a93e2842445c4f92740b940c368ef25c690b313e0da4883dcb919e39c5b9f239839cb923c1b4629521663142b4b920417b4dccb1422468193604d9e633d3f2461ee54c9182aa5491f4cc9c9e639cf90a195254c5d879a7211e3aa420bb4d4678f32468184b8a31232342fcab13a1234dc5492926c479de0ee2444d93e57a621660ab1463cc2a503314909350c52dc48c4844797628c2ed0330414246931242262549961293cc909925787c84e5472bc5b88734c25c3145b94613e578b311a2745d85b9a65ca761de2ec3bc9b0871364f84e8af0971b4a90af1122044789b40c1125588d0a12743248f0e7046d632aaa39572163645ba8240c3bd3d2d2206b29361822dc598738ef3a47c91909f25619e79a4243b2a09b40c26c629e613640c9a9969882ed3917e040b22ae8c88c89ceb2854a722caa0a32152989222560a3574b29f22dc234b32064d4234811552d22fd312e527048a6a27e7187313f5c44655d04b9c6a989f82453f13f4c4e32a438c549074ac34c34cbf04c54726a5799e0a992e236a39e68f82e49d2dc2bc554d341c4ec2bc3b97208f41d811b20c0aae2aa3e2ae51d310bb1472fc9138c55c41d1b23e659f20cf61c2e52709f204ab86599281828c4793a12255855855922a988f95723228e989c61121129a88f0753242ad2316e274af0919562049b3bd13))
(k 9 15 0x558479c69f8d913632c1465c84d88d2a41024d9961522e4630cd262368a14841ee8c8d92622746680aa5c919204464548bf29469a4224426c488da3b82eca513a485352848f6048f8478cb33c12ec097e20e4d85091f0d31ee658e74c46053b08749c1e65f8e716e3242fcbb11b2761029888f32c6994a0ee07b59439c63274508529025c83b8988f649c4d82691923c5c9227c8558489522ed3123c43843a2614a9385f8e343c1e65f89b1462ac9705f90e6982e447a9e0d24e49a8f909d2a5310970971dc5688f04e8ee32ca78ad59d130bf19623d2733c1566684097631438ccf09b14a5f9ce81840c698a344c2a45f8c91a64d8718718ee4ec5d85188f47c28ce70d2284a50bb08d2dc204a30bb1464799a1a61924d9312ac0f65f89b09b28c2047c91e2b4913bc1024b8598e923425c6906923c23e5b8748d31dcaba620e2558e2748d96043c8a90552744087489188146423d391a4870678cb0bf40c504f31a4518b349c3bc1a45d93139c1a69899618225627ccb44c1a4d910f15344c73873a4e819360f91dc13e2a90e3243649484102fc8f3e5311d438ca90f92624e817ec090e368604ef1f21f21293a49b4c43a448c5ba62478a923409b25c47a623c8438314ef1924848191e1964f8d2578c092b0d33cc8d10211e5d9f215e11a4b89b0bb23d030339a62ecb30b328c40cad0204f725c518d91764f88c84383cc648c22d2c09311dcf913e1e4234b31354849d2e411a3b9030f226c4a4ef05991a5481e4a91571dc32cb328215290898a0647856832c7923c9f12b04d9e677825a06252878599761292ccad0479231e49f12b2a487047b522ec568b497219d26ab4a6259419654931504a887188f1661de83851a5613e4d8959962a5291652a21c4c91413648133445))
(br 153
(br 48
(k 9 15 0x628529960cb0cd39c930911ce1f269946126334bb0e717226cab1dc07b4ec34c6694639c204649391a65d8ee7785d8c509b20e2267789d91312a17279a3e6985c88f98a5581367797643c7b9924b87b90f040cab1f2668c539c4d8668f32ec19a5d9de1ca276908ef2061ca739d61ee10f28a528cd07739c899f213a81996478658cd094a422422e5191d2409350bb0bb12f38d130a549c17665a622e42e4d30798f21313cc811a6669f22723e45485494a34c9503b8792e4549311760eb2746c936294e50cd0cd44c314e30c926c334bb04ea462be4a4b98b90c92744b8a3a46498648bb284eb3bcb703d8549964d89109b2541c6488ab94f2224d8ee147464395231391214649494a0ee4d881a224788f8a509d14a5d8254a538c38cab1961964da8a07b1564783e48f28c394a191126c26ccb49c1021dc9707b0c64e93f26a0771ec4789b3bc2624ea065c848823c913e44c4889361561e50308d91e26ca905491e3648d3341dc6986c91e38c47ca315644425c2e4a897611e558a340c0d3444749ca28a7c93613646c4e8a532d1333c4f4aa97923e4e4e512a484a50529522449e936244a8975275190a91ca7492909b07b4a46a88f15625c1dc3d8d524527094a621521eca51a61264b8818a91cc2a25c53123248a9e262464262394498955e49c81eca946424d292941ca818a91b24da8a1262069f89ca5634c9a8989193bc1b2678ab12224ce544c1ca478bb0548889ca4848f27440c152818e523c4a93615223c910a8a064b87b3ac39c2423ba0623c4885e45d9211dce52e4bf)
(br 117
(k 8 16 0x931962cc2a64793f1968381ca2448f3042cc2cc973146684bc672ec659ce2760bb4ec973bc34c4b8950479ca3183195206341c89a6a26a4dc49ce51313dcb30d319a2a53f08ca7644c2a466a467789f8ef04f036abe779261d41de498d619c5cc738b31e657c5f0a91cc594888e725d2b2dc18c5ccc92e691831b1e16e9a95716f123354930a926a9d9de0ea12a278a91e61de254bb4841ee778e320e12a9aaa61529f84a88904692a1723c8752dc798e74ac2ec948e91722a49c8d339435425d2f2ee38c47847a6e39d032bc2222ac5b8e60da1224a8579112062cc5b91a4d85b92e0489ca4fc818b31d46483996e47854ca90b93bc4a9111ecbf)
(br 102
(k 9 19 0x9b8571461dc2ec67867aae478678ef25c23e5d88f08f2ace70bb1e65785c8a8aa61420e27c89b9072e44dca894f5e45e4e34843e4d9073a0688811e648915451904d9de1de3b8779662bd3961411a0e63a83b8b7204a30cf2ac3bc648f31024b8a10e72442ec5b9131462ac679071ce38c8f08f9de59ade0f61a43984fc4b91312b39c731de41c3490205191e232719121924e4730909723e4816142246d0692440e6889412ec39ac64c455098a521a4c1204204608971c60aa204a3224204910889025d4488da1e639c71a7e0da0c9224692bc5dcd35bc2624093f2322bc4d45b8810e32bc8912234c7527c28c1d42d8168e6244319121e44d84882e49127c5b8af09b1b47b0b314626a578b72345107b9a62be40cef08f22226c5788893e7987ba160f925c4088f02048915e284bb27ce70739f22bc28d3527e0c9204970bb3bc8184789709b1b46444b9312049f33d430bb0ef3cc9191b0b944c8590323e0ee242464ef28623c1025da3e216a79ce09f39c2a2778af2ec3bc1dcf32dc81aae0b92dc8d88f15e2acf70369ee659260cb1ee5b8e31de0da1564989708912147c9891a0f20f22286923cf30368813cc3d04d8931b41966290223c1146927c25cc90e7244a9)
(br 87
(k 9 17 0x4bc2dd5f0d30d53bc40c6797223c1dcab2362fc2349c95525671881996a3816ea39c633d3712b25e2a250ccf064ad65b8a08448ef3a47c87ca322c62c6779654e54741c3bc498ab0b732d570959135b48187b86aa066584d84497626a1ee659563487b97207b47c3b88f1212526584ba862e4f304b28e27c2ed352467784e4ef04b4648892225628ce749c5cc23cef1351413bd1311322a20e9caaa1f22a47290311154cc08a98e55053d11b1ca3bc6056f2be4fc3bc71aa6236aaa3e9d82ca79a524dc7189b8d51c6488d49514ec274719291126583bcf31461469d8959c624c4ac4d9a61363cc818f611a2548189b8ee65b022421429b8e923223c444d512b13e94ada1523027c92b46c1227c84f8c94841a67c91a40c5e5351ca5ca9e1aa778733cc919371ee33c5d84f99634c2ec3988d38c34c0ea7997e1e66591308d13e2a4e304fa8e1e63d84b9372dc499233bd9d15113754d03077a061de8988197e47c6984d99e2464f45f8cb23e7985f8cb3dd8305b8beabe2fcf31a62567b8718f33bc2fc930e31de918b8a06a783988d0e31ac5f8959261de40c8f39d31)
(k 8 18 0x10b5149b8bf11e7390311f3bc8d9661ce51849cb31ee41c1669383a9ee5f956222718818e91633bc9c8a91f22745590b20e23c79ac65049890727c5f88f0753bcc10553e52709f1f2a891b2ec4642cc479ce0f32ed1f1462ac7b9071c69d8324718932165d8498e32fd130ef1472fc7b84aa0e6982dcf719622232c7b97e17e699071071ee55c8899e0bb20e3cc5b8bf364ab84fa2232c81a4e09f2ec48cbf12658cc089b947126a7898a8a17e4c557226779360c51763cc25ce319627e5fa622dc42ccf0cf41c2fcf710319e3dc8393616638c658b720e9d8e608d2764b83bc8d13e2442351b1ca5d8d90d90ee444d31992224643c89111251825c408793dc4889d9a662811a5d99e2fc4ecd3146394ad094a6a40c728f9232332988aa89a8d353c49c67a9a4c521274b9)))))
(k 8 17 0x38c4e4ab0e32fc498b70c52267985d87397e05f24c409960c51a68c88c97e1a67484c4bf32c3cc49ce744412739cbb1ee34c659b24aa561133cc34c2744a91b39c7ba5612267aa6095464528cd1290cb19a4ed195b4aa85b4cb21614a758cd5e5210498b49ce989110548d3255792723a4514678bf3653502fcf708f17e11e559ce17933cf349c9d8549d6276699313942324887194a988870692722a4eb13144cbf1aa13666829475898a2244cbf23c2329e8d91aa28c66a4e34c216939961760bb44ca917936450d390910752ce93893a8a2ea98a3211e2a4cd33c2fc42ceb3a5030e50ce2621ad690bf0d62051909b4a42a4c50cd1630ce4549095212215a5588111e3351905da769488e25210e239d2087514758914e41c65f8a91aa14634ccf08c936668699d2146244c553c4ec464933dcef)))))))))
(br 136
(br 108
(br 113
(k 9 19 0xaf23e10f0b92dcb30529371324a95e25e43c9f58c2c68784fa3e6682bcc316e29d3b0bb0ab2fd1310f06193e2e51f22605d9714cc27c9da9653c2bc9bac68f87392325e4cc3b89e92e1ce52d1f26e87966a989788f98615e4b8a704c8cd4cd4d58c8493b5742bca6a9e2c6aa85c94f4d51f14e4f84cc9f17e9b84f92f04b93e19c5756330d0f13b0b72122ad1f14e43c8101ccaf07d27c5cac617e2e443c9353ce70cd2120c325d0f29e13ea386189f2fc539370a71632bc3154f17e7391611b4bc5f82646190927c2944f5092dd1f0a993e24c5392325e8788794f39cb34ac1132fd2f09597e4d453cb92c61165d95939d0316327644c25d0904fa3e5786184ed1f2bc9b82865991f30c5394f43c9913715e17629a5b84ecb75740d24b95e1765752926a8f88491f26e53d0f294e509d07b0b213d4ec9b9231374a50910f25e47c628c21134bc95897a36a08a791f13921e2bc8710f24c8b2941d4a790f16e2729e84791f44c2dd2b26413708f53c8b28229ca51324f88485f8b32644243089929443c9b12b2bc47cb939c39c9d8a589a96f2ba9d95947c2969592f2728782bc4ca564ec294bb27248c4e52f4f4394254bb25652d1330cc7)
(br 121
(k 9 16 0x7330c67a3e32c47d4329e08b2bc2e65852730d130a09769b8938ae84c95d15d771270b92368f98652cae91524e334578ae0e74dc7d53c46d4112711b13f2bc558a7a4e4dd1f13f24e23c579ce12e39c53d3f14f4ec9c94324e11e9ba1ea9853d0f23649c39c35c4caa630d1f0991ce9b82e53d23e4eca74d4b303ba6a26a4ed4f0bb54c998618618ee26e9983baba08b14c9da9e17630c4d47726629e1763b83ba6622d8554d1f13727e23e4ed3550c49c5d93326c23e93a324f8a78d727e172538af0a70b747c618e70a395e2ae46d1f35c450559ae4fc5794129e30c30ce717c4fc39caf29e498938539ce13f2acd711f0ab2bccb0e73049511f0bb93b30ca0a7e27e9b8a79ce52c1ce3e8a7186505272cc4ec11624e9997230c6693b1374fcb707d13a578a693f12953c29d3b13b4d4aaa3e0b949c4ccab15e29ce705789c9165c85c986186558578a7a7e9482e4715bc166ae94f2649b8a72826b93e95865867a9e4ac4e4a385dd2b4fc9a895a766b89193b186878598ab12e27cb093349c09f14e959272e44e88f2a617299a860c333c29e679724ec2e46785391e2bea79ae24e2a69c853a6673a322b214e938cb0b1a4e5d827ca702e48b166c288f13ea784fa826b85da1e9ba060b7ae64ecc314a23e4ed192564dc27c57a9e56447cb696129e252584ac9662562755512b50c29c4885b5332946149c8fa16630541087136324558b72653709d05b93aa08a52728ca4e18649c4e48f26e24e4b91f44ce5)
(br 115
(k 9 16 0x11707342458c8f8e50ab2729ba4e12756d0f093a6614145ce527a28687854c9a9224fc878e518e22d1f30c4f423e599374cd4b09389b94310f4f5171172b24f4a8a3e0b358d3513723272a665d82ecd718a55855a6e14a2ad532869385b86b9562bd630bb0bb35c73055ccd14a5d91653c2324084cc9f14e2acb91322b64cc4593d1765289395e13e2645b83ea524dc49cab35cb304a4d716313353cb92cc35ccd08b2661aeb197649854c59a4e2ec5c9360b32e45589d18e11f1722f863a1e54c57ac609f8af534a0b3254d2709910a27419c9983ea3eb1a5261a560c72bc3348b12b274519550a508f91623c958af30c2ec930af1765388b8e507129a958a091920449d352ac4d45049a9ca518ba10945c45d370b89862c649cab13695810a6b8bb13a959271274dce55942fc4f5170670bb11629cd70a59165049a99a9589ba1239a36938bb16626c2a2c2935334172aca7a26ead89b94e1411725b54114e4389b4dc6189a99a5f8b1ace18613293aaa26e27e2fd1b272282939ae17624e5f93d0bf22e49cd709f3354309389c936ad94b1261ec45a9e0c32e426c8d93713327cbb0cd09f49cab12726e5983e8a093230c4988b2fc538618a713e51c30d1b26e6b86053753d2b0b90b90b9295372562566189b99a0ab335330a389b976af8c315f4e4504aea6627211e3e8813152746503)
(br 129
(k 8 15 0xcd32c11a6698e5049986111614f0b345cc713d31ca192b4bcbb1171a68788b90f11731c559962be10e46c9ba7626e4644e49fa7a54d1735c1968c851d372a66b85398e18e9593327ca51170a394e18e8b863a1e18e464479ae528bf24c35c11351c35d3d21e528538d74acc717e27c9909b94a11711728e4fa6e14a639ae14e53c6393a64845c8f13b4ac4f4a595322e2769192713d4cd0f11b2c64ecac8bf24e9f84ed2b17e9785f8998c549c6389993d45d190b911e0974fc97a2e25618a9385ca5e17299855aae5f89796531d1330c2665282944ea824f49f893a7219a99a3213349d4311935c24658d3d25e50c18b2153d4e49a97226a14a51c4ea825442953d0c30a531c1f4b94e42e45d84a8b32ad3344ccf)
(k 9 19 0x1169f96e2bcb319e51c272315471351d45bc61a564fc4244589c9862c98e1668f8638529862bc31c990852fce505c94a1165980ea5ba961cc9d05d0e64b8389320ee25e598c52ad17052aba25607b2cca50b747c1661f4a52c24fa7612b22e16e598994f44ad5508f50c29463a3e27d090c709d0c716eb1a561820994ac5798e9e9862962c69191b0b31a62964f4c347c27e8d97e18b45d5b0aca7aa1859cc726c2ec59a6e67a1e11f29414d4aca793d0f64dca507312e4e89b92a23447cc343c4f44f427463a262acd312a8b9961161566184c8af855a8e458a515d2dc22c5ba8211661a5609925481095a5e12f4253f0b95743d8a08fa0f645824ca517e13255aa615646cc32cc4e45188f15e13930c22c61aa2264a518272822c4c94a2ae4245e43993d27e55cb293227aae8ae92f1794d440a8209328e4c95d1169c95611e4ecab823d6f4bc55d1f12f24cc331c13f34d1911f12751d2b11b4dc594c894d2ac8d95328e9582ad2b236ad865a9e50c9b89f8bb0a694a2bc59a4e8c85285bc5d94a95852a6eb0a8228626e132a69531535bca7a562329d851d850ab5741ca2e4ab595134e415ea393b29e1a9294618ab4ac534b923650c605370598772944a94f2860b329537061af627ca7972b0a6a057ade2a663a72272698528c30a512f2cc5f8b734c42469869916558538b316e4ecbb574116a185589c965574ada269f85bc3995634c59a369ea2e0632945b8cf0b72eca9897854d2f34c658294a70ae94a8b85296626445cb712926a61a762a614e9a8c709912a2bc53ca71668ba369e8a184c8d313f30d3b0698b998652aa626a394b70b333d1f0458c708b1268b834c5754c45c5d8c652818e9792634c990a513214a5989b1091a658c5989322cb7047c359162cca50850fa538730c724c29a528ae2aa4b85292a2e2254c50aea522ccb7859aa610a1cc5398e1c49930d2b43cd7)))))
(br 100
(br 103
(k 8 15 0xa78d74f4524a793d4e46b9e6524912cc6384dd1b24e6d86b9614dd1b1964cd171de2368b91b0af1ccdb23e6da1e5788f1362ed3305d9de4cca78e53cc6911929224e2ba06bb84e823cad19a29e4e856a121f57702152127222c9e8d22924e9722288ba2626e24e798668cd53d1b0ad35c84884a1e26e59caea4e6d8848e515a53c2449c8fa898b910f22647cc705ca4e0fa898a740d6504cc8195e4241ca4d47d44c4786d8f320650ca7077a4e44c9b2742bc4e8ab0db2069982fd1b0e62ac3b88f13a4586d8e542491023cb2a361ccdb21227446d031de1b66395a02cc8b5249a9e631c274ef11926a8190910344c23281a665c8f621e1ae44d1724613d27e8989711331ca59433bc9988994f40d2f10f1374cc4fd231b646450cef1191192e463a0626e14d4cc9a9611f4584a68b09225b50916118a2751744c9f)
(br 93
(k 9 19 0x4bc1332369b92b49c4ac23c7723215e9e89997e8b9b622e12229a4d52711e0974cd1736c5ba2624e45c51d0331c8f89591f0ab0a72942acc30914e56b1352422ae5293945c1f45383994a23d5d1172a6558c711e21448819c7d11e4e98626c0ee9d94a22e9bac626e55445c61a9a28e4f84ed6d4a427d5d1222569a8bc9194e527097a06186958214af13e122b18a114a1165747d0c32753b2e424ea693d13d4e44bd5144c26e3b89b25612b554a195107d5349e93a23c23c3d97213b47c1dd372864aca1122849de1b60fa4dc4790327a9d86d93528693824459aa6534a8a1216b4ec4f4a995b45c4a427ca4a3e4f44d98618654c6d89e9852c29da1277a1e28e464898999134dccb04dc7749c438ab92e14349c49c7b13d2943bc93972594a711927627677849c8c8fa5caba15e0ee8fa6626666913089a4e2ca8f85594e25c24e77a1e619e617e2dc2752715115e2dc1dea88529293955d1f42728987792f2725941f5294ac9982955d4f50905584ba569792711e6185785091e32c4cc9e93944c4f54913d27215b23d331668c81dc2749f1de4b95f07748d2b45ceb)
(br 98
(k 8 12 0xee9591b23e459ae036986958cb43c49c29d0317e7983686b9224f8488992cc12b30d0f14f26e5088d94e264939b60a140d210770ef4a4b29190ef21245d3d05f9b645c2261b4733bc1b52714d40d99077a1e2aa848f32060593bc8187793e36d135c440c3bd3b29e2e5490538ab12e778b7093a6e6d8819969093a022825d2b1b48b08b524d711327c2e448827c910c426e1a5491424585c88a1264dc618f319636a0617223630c5c92232cb308b9ae1d44e84f87b1ae65a420e654c45d2309f29e2269192616b5dca9822d2b07348c93a9e7984e5232cc48c9b8ab1235450304e93d1b44aca513d244c33bcaf)
(br 83
(k 8 15 0x18e15622d1728613d45cad92723e21e21e63a7659845d0f18e22e598ab12e8d89f13d13d29e6b86ba562fc1a48a8cd4dc55494a4e1ae13d48c498d21492444e9aa27a6191945c4ac9389da7a4fca79374ccdb0a3a7235d7717e53c51c9f13959497a6e0d751c35d650cb27461a560d726ea38bf50c2caa3ab626e2366baa20cb1363353714726e27c24d4f35c1ae9b83b98e9d815cd750d1540c08b55c22c9ba3640cd70d710326e3da762768786b9862aa28e9c89b88caba94853d1f4d5273cc9d95663a5627a8794b09f40c9182ac61a5648d6f0c356c43c91aa205d15e618f315d48d1f13b15650c598db42436c81a9e28e5542753527256d2709d0c10b62cd0f09d394398798db186276398798c34acaf08c94930c24d2b31c5dc2e493a4636c6a92b22c3cc974a4ef)
(k 9 21 0x2bc4c9b61b65f8b7196166758d70a7a6e8186b90303b9222b4db0992cd1716d10a2b44c92b23e63825e8c90f27eb2937181172424ef0eb0b29d65ca921de2fc759274d436c958ef53c15e2dc55a2e30c6583591643c4248b90e1cc1cc8b30c1acf315626c4bc8f0990c323d2305953cef05790f2845f88491e18660446d0915745c2fc911acdb4f43cc0d522d131563cd3d0be9de1de9584acef0b71de8b92f4f4eb11732d5b0e509ea5e0594f5233bc1867793e1293bc5f9b6a887592b0899160eb1b5090eb45c3bcf34f465a8e40c1e625e758d61864d8c09964dc1dd4f14f2fc30c8f04108f10a5c9328a875822e758bf52440d51464798a793736c24e6d8a6a0625e27d35292bc8558478c30b8a2e579371562f2164bf36c5ba7a998594b70ef0f32bc3bc8b12e618459460af27cab0af32c5f85349e986424c747c9d09f98e2bc44c1652311e29e978cca127790f075a5e2ac5f8c345c658f314f18e3bc3ac8994f45c849b606195e09f36c971ae53d2b0d71866384656d13653c28477826cef2dc2843e8508a52124589916128e57d4f35c3bcc30c3084942638af09735d2f4aceb12f13b0ef54ca494b30c26c4785087d15a6b8b31092fc1422652b5242644e9de6d86b93d32d0f02bc47a9e4f43bd2b3ac5990f17e32d230a78b331c4ad0f1092fc65a3621e35c4ac571de79a5220636c45c31c274959b68789da066181664b8af13623cad8cb45c45cc71ae7584bc4f9d640c65a9e22ea18818bf0db43ca78f31d64ca2a0a785ba2e9788b92b27c4649e92b11e579d63cc5f85f89f05fa7eab9b622e0a136d2b28687a661654a48d89d1ca2cc878579de15e3ccab17e1232dc6b87712e618ab8d745c09593b30d233bcc713f13d31c8b8e50c74d42a225d7b0af27cef44c35ccb47c93)))))
(br 96
(br 83
(k 9 17 0x2440e67795a23e95848cef0779a6a3933040a8e7589b88c91f5651727c4dc3ad3d23eb284f4eb2061de49d3126e47c7b0989de4ec8488b9a69786b8bb0399729184f91734c99853d0f17e8d87288ca522eca395509f09d2e52b09f26648d310778f69e9d65b83683d9350da4aca193d2743290e1dc6908c8b24a85c92b2324cc948908638da348f212b40c7787728426a4e92227a4d41649a84b9ae43c6509ea561de8f8912aa21e6b8da0ca72884915254991090d21e4424a1063a7a4d48a9512642f212a84a7a4651b174c312713d08b22e879a61d6488232759026388d8c31d616c4b9ae1d650845d1921235c8792a1021021223ac5908115d48cb9564a88758b913d1a5790814ac1a5691472568c84ea52779aa2b643c43c8b99618643cbb1090e513d2ec4f50f564a7887a629984f56d0b31334a461a6226e6582d28796616699a9e26255a5616d1326b8bb90e30c488af1722aa5749ea128d84f5591ae0b6156599794c4565190c527aa786b8bca9e0b927c728bb56457851d334c5370871864e82bcd746d0309fa3246c1769ea2e0930f220450a525549ea562562069e96f28e14222d294c4eb39c13e2ac692621e44cc3bd3d2864c55916f2622ad1909926a1223c93d2328d890890a4e46449c9b055ab23944da629b85084acb32644ac4dd3501cc872644e8a13bc690ef1e45b48112b1de1e449c9d15413277872aba48440ab209d5a4ac895ae22964584e92729677893966395314a42ca4f95505b8e723eaca422524855d0a38ac915205311991029e9552ba2b290a060ac84caba439311942a849c4a55d286ac9552622b24088a08a5689d09dab2909de13e09f1a49d0871e440894899af22285513d2b5352e4f3)
(br 93
(k 9 16 0xdb44ccd5b53122649c4dcd51262acbf12751c1e6ac9352a64ac4982a69bab26da1e12b43c8987292b12a8c96e1372323b94313717c27ccb15e0e60e64884f97259825475119244468909725f9ce2a62568c91347c1363491912a284464910e70911634c434a6e06ba32a395949c2b25e5373bd4109b90f36c8f8f304089d464878af0a11a4e70db3bc23e2f82bc691dc77956b5823c5f95621e6a89f2e48b091091534b2848a7a2b60d28fad20629022544ea3212a23c59a7a26e44c27c4ea3209f1dcb727a2c85597e26d590630ee19c354590d20ee2ad591212740ee26c8115a234452e433418a2c93d2445656909b1241042c89b142348698d72e48b45c1644ac3bd3d2e41a49b07793126c104999722b21165c8ee4683bc5e569262348b28b211a5c95a24217925290839a6a3487791f27a4ac6d0b2174a10b90971722c92209d1651900e4554644649d1194c49530c13d28e6b8ab13e958979d623e49ce70d7166ae82365f87724e29a999ce25e95a421475542ac8da7a4cc35d5b06a9aea189993d47c23e2fc598811169e9ce1ae266aca6e8b811e4689513a6185d13e1d44086189bac613a959132dc2344ec95a42174409567785550f16545c7791312b2363bc4cd1711b5753d36d09)
(br 98
(k 8 14 0x464db1193cc8782bd1919a7387990f5e45040d2244590912542482c902ac826c248af4c42c89119a8c91619a244164912cc4f86d96e13655ab22b22448b0d2285171270870caac88224e2c8898d2c28664898ca488284691226b88c8192042f28d9b627c7316454481256c29410ea66839cb32b24a93203bc692844c855902b5893893b0a3343a88106919a4c97116d4854f127098902264cd15e99a520a79e6134559021592dc6513a2442aa56494b0a08a2b216632a9e66481129065165790bc8b21e69487a274990ac8b209f564a6955205170959029081592cc590b70732ac8139c908d34ccb911316e0b74ac4f5170a135c2dc4f4a144c4f8bc86aa6214294a1e6d86d9a616e1472dca3166778778992ad09)
(br 73
(k 8 15 0x12f13143ca19860991aebc8639720b74bc1d48498e22a2124ba1e1864248f0b909944c8497e4ea7a9f8eb2362563cd4f24650c25d0f0b946406d3aca7a5648c4f50f2643cc25d0f4c41968789f89f25e2da87a562566b91930c52c26c4095d15a35d3d28648c1666b8509b618e2dc6b9d695a12948624555090b35653d2328b8898818f32fc4bcaf0cb16e2524245fa5623c3b94743c2cc6584fa2656c2cc84a56186a1a2e1534c44248b9960b94c48b898a06598989092fc0e65f8c311732c3954f05ca0659a3210f30c17c579d62fc4654f061a521025ca62959ce9985748d2dc22cd717e1ae4f84fa667984ba1231c4ac4f9861e66589589f11531cd302d9862fc69a2e11b1326684a48b35c5644ca6645c45cb9098a66172958998a321e22c63ac6564c3095196166998574c746d0939d1f)
(k 9 19 0x4a9171312445589931212a2657909f15e2652903bc4c52b2caa58568e6464c30989869a875a9e26a4c8988958e62ca2049742422e53cb89de31c7384a89b14f1328989a9724b8b785709525c39c6b30c45d4f4ad0912330c625172ae77877a5e13f22c8d9172fc2b43bd2b1861de7992e256738e60b1ab6458b90cc9724c84782ba7e4bc879860b92643bc1a4c730c738d681a7a2ca1724d49f0ef2b44dcb294f3cc564b28c34652709108c8c34f5595442b2458b92521292e4990e712e8492751c46c4acc305b8e669861a1e12739ca78a1a2e4248992e10e2accb08b08b27c30c9185ca2ea5822cc316f28c7308f061a6a5c93222e4b89e92b424ef0b5a4e11625c4f98624432d4f0c35bc3bc4f8b729e1351649917e399e68f88b83396e3cc19ce708f93e3cc8b8758e71e65b8e60eb5bc8497e43c21e45d091720db424e709d9727984f9864b85f88b86d12b2049f0e72cc30c488bf08143cdb12a0e728d210f31b630c971294d52705989943c7382989a9325f8738c32e417e4a881465034cc1644c82fc4aab24889b0c30c32ea9a89a93218622eaca425c89581ecc34c5294549d)))))
(br 92
(br 144
(k 9 18 0x48c51d031034bccf09f2fc4e45d92f1e6738c517e2ec454a714f22c6186bab61ce99a064a440cb093a13339d1b1471332742fd5b027cd75842dc1aa6b92629273b0a16e39d7d14f25eb68bb161275290ae8499aa3e8498b729c2dcc3454eb0d71ce274939e629e58ca383e8c32da5252f38d2b14f0a70c512e29c4ea9e30c53c618a755418aa4a12978758d345c31467a4e0cf49c9d92f27e25eb1a4624e13e45c6197617f4a44a5391e61762529cb1a13e4e94e2462ed6f0298ad17e618810c327c27c499aa8a81aa758d329c34cbb0af17627d150e7275470d318d15a4e8ac97e53ccf0328d315e3e89d176204c509f2b228e28e91a9e1aa9d92f212176619c6a184e8848aa93a2122754738c14f28ec28b69a6ae8af0639420a727cd709330c53ce31090d529c28cc350d61075aba14e6b94f5244ea5210a1864e89f2ec35c5b80fac29aaa784bd552c2272b59752926183c9631a6aea2a16e0fa2aa519aa0e25284f90262a567785590311735c2945589596e22e6b8409766293310329c4cc13a9997609d4ccc51334a4e711b33c19e46c9f99a28c1e4a71332744a48b3cc56440c95881a722b54f0811462744684f97e2dc2cccf4cc2aa91891a9e4ac9d8a7a363cca705ba5619e5551b424e34dc1ec558a495d4ac2145188b35c38d550af12b3bc56845cbb1466b8cf09785d8f6558a519e1c65b9a6bd88b829a7794b17e34cc313b2ad2b1490cf14ab695a1560c713ab98d330c528cf2ec73266518af13a2ec5f8314ab13a276598bb42438c8b14e0e30e32744d30c30cc70e31862eccf0a335c8b93e04593b27c5b9c61aa9591b53c38c55899871a121028d9762aa46cbf28e09d18e6184fa4e95829d2b53c46c959ae738b68cf0bb0cd1f4678459a62fd5d13a0e62fc4f94e12e34c22c4f8e628c2b4bb30c2ec2928a902275333cd1f)
(br 154
(k 9 16 0x558668d30fa3488d2ed5d29e23e61827c934cc2ac47cc32661c89904918631ce31330508ab45c529763022ac1255d294bb0d73cc35cb722c234528ad0a1073294bb11f1e4c31320c717e30c8b01ccc730c7926621e31c9938c38c99a9e9e83c94f30211a2049b8790c71aea7a7a3344893929c1944584b8638931165289f1e41444f8391f41e4a490215a4899e14e1f4ae86b94a2ba408c30f353c55cae93e2c62bc47c3e91629c5685b95d234cd1324cc26630c6797d34aa4822d3d1de29c28d4f13e1a6ceaba0ca1f41f4e3584568f22f250d394a41de5b8698f21864f8910ae8ef0bf53c7d3cc15a27cc310218627c7d2ec27c2fc45c778ee27c5991a204ab0910ca4c828458cbb30c498619562dc30c25c490f2ae85ba9e12e3344e4c715e28c9938c20412e27cc31e42dccd081a6e0fa1e4451222a85ba9e30a5e42bd4f4e4a70ad12f4cc4384092e2ac4cc9f07195e1762bc9f09f2cc558fa24e1f44094e0fa6199e8a81ec3b91a1c61ce3b84c9de2dc7d0a731c4fc8b0cf0989272fc2fc8999e8188988b9d628c818e30a62ecc709717e0f66791618e24e6796616625622c5b85992e878898b333c49c4597e61af617e17eb59330d345c22c3cca722e6782b62c9de2cc21e598798593bcaa8ad1e429655c69206c087790322c2649130c730730f62cc7194b2762ec2fd1711611667849cbf26433d334aca493b12b3ac6791317625e43c899c60691e44ad494a42ec34a3e17655c3ca661634ad031226193e16651c798798798fa3d840d572fc16340ccf22c2845987931c454998c726433c9153c9d)
(br 164
(br 79
(k 8 15 0x53899a3e12b47c81842445a3e4dc53cf314f40ce31031d647c488c729d6506911a2ca22c848b2a660f347c718ef58c4d2ec102b2840c40ce3594791226788b87597e25612e8790338c39cbb0979864ec998619c68f899a8e13338c8785d92f1754c50333c9d0958fa154328718a723422cb190227438c38c779864cc30ceb0cf14e798f294887851d0333c7785dd0f38c7583ac779aa1ae4eca99864cd2b12b26615a71a3e18627e9992b0c347c1f54f0bb29cf30ef2063ad1711f1de186274e30652ac99454069334972ec45892228a301e8d22ac31049354062519323e835ca31321943385d95e31c5112f22e0f638ccf0c326253c9d8bea12778a79ce4e86383cd791541a8d528466458ccd204194339860d4a785da2e2883d1aa16427e269021022a8618990511767382885da66798810bb3547d0e319e35d09244c5)
(br 139
(k 8 15 0x3e858d4723e458c729e0348fa9c95e25c26c738cf1862049108716610a1ae9c9761763acd509126412e284bb39c30c39c6b8e6498598771cc1cc6b11e284bb03129c425392ac29d4f09114f21446cd715a6789c94f3153d09b99e34c30cef09597726e398bba724ecd704b98675867a9e8a823cc30c3244b08bf29e13d1ccb08a7afa6793a15e06346c9f9563ac46c46c58d332ec4cceb39c39c759861861ce8d98e10230c4dcd72866786b92b2860674aca1a3e2fc6a8cf34c4cc5d8bfa5e4e42c6628cf27e4f4d740d65)
(k 9 16 0x57926798bb10f0f347c4e9a62fc2c63cc61a3e43ce30933ac4bc5391b2124cd0f23e678879862ac4ac878b1899a125d85d95e28ce712f18639cd709d15e1ce6b9d61ae39c2bccf14f10f574a70af26443d391867996610f2361c65693229e958bb0e304ca562b51f27235c1c61c624c97a561766baf62764ac7313b4e48fa1e61818652d0f2724bce316314f4251b33c12925e22cc34aceb31c43c4fc99a6210f30c498ab1ce9587193d2ba9789794726210f33c618e725e999370afa5643c979372644dc998959ce1ce978978c331c2745197e13a3142653d2bc315ec4bc4bd2b0c751c6793f26e17351c9bab227e4dd6315f26e4fc8d8cf35d650bf0f34cc38c67a5e2bc63895895a664f4e7067a664bc4f4e718626695a1e1154ac629ae1e69b8e60cf24c97897a661264ccf30d726446c51d311e621c4c88d29c18a2fd3304998a4f49d09d33c264e30e327a21e9992f28e2569b94e73a9e25e27a6b8cf2c64ec30d3112f22aa789e9315e42561cec28cf1565947d0ca0d3264910c3284c50af0af595334e5030538bb1f52922a2bc4c9261944584c5792145682145751f4f45e52f25223e8a897a0646853899204164738ad19e4e8578d313a21e4ac9492f30c27a488550faae88a8e31e635430c9319e3c84c8ab1aa156958c322c30c30d2b1ce33d0907913a0ee488a32ec1e903129214314948fa10f30c3b8ab4556b09925ebc8a582756b4ac5e51f1764585586987924c58cbb12b25e48aba25e27a2ed1f18a33d090c57b02ed2f21ead94712f1c66293d23205d8fa27a458873152b05ad5526261a2a9c9d652cb19431e64e481861a1e4dc4a4979321862e64c8fa23e4bc9d88fa5623e8a830c794a55d08faf24dc9d8a5a520c35e50f079a529591612b14e9e89d09d2ec4ace308f92f30cc51ce33d091cc39c18e739c60f34a43cd7924c24d1513a07b39c4c92f31440c29d2f3544bccf53cef)))
(br 174
(br 113
(k 8 14 0x39c34d1f0d32dc6693e2324b8a712f2fc2cc61a1e19a73a5623e43c6785952b2324549f1dc27c13e8f90f4ac738cf20427a9790f19e4cd0310f14e2fc6790322c2ec4f82b8bb22c1dd630f21d68497513227a4ec97084a524f4a303894a022a725390a059294678f227a14e6a92f2444547d08794a2449934cef09482652947d472aa4e42c68f91327640c53d1b14748c2ce91a721ce48c619769e8a3a3209f27a13e43cc316ec390304c986738b2a329584283ac9da720b219c878ae27c9913929c4a4794bcc7)
(k 9 18 0x1de18618669a7a27c6247d06ba7a2451709f13d2764fcc331c1ae6389187593b29ea389e8d343cef13f1ce0970e2758779a6116669ae0f2508758ef1ce63a5614f23235cc72cd290779ae46c5f84fa1e18644c14a24661a7a7784acef464c70ef2441ae27cc725c166958a339c35ccd09e98e13d30c8c8af9161f4a68973bc2ad1734c4fc3bcd33cd1f0d71ce0eb4ac919de3cc4f55b0eb53c31c69a1e9c82067399a13e4fceb10327e5f84b9a699899834ca3a7235c59a325545bd1f14f5e4272518eb06b9a60795848b0791dec2a561de8c8810cd27c43c958cd2720a534c792cc0b24ac9c94a0f28c98e94840ca30aa859a769591f34c554c71228a8458c714618e528810f30c31162766b98e0c76051b1394fc6044a53b10f26647c79ab26990a21e40c6188190f0a7a061668794a6382cc618b21866b9de22e5b8e70ef256798818c318e3bc40ce728c790870c310e22c3322c9de204d30652cc910bc91a1030c33bc45095a0648c998b64286a9222041ce45c99a7e3bc46c48a9e599d69e94e04521c4983bca716622c8d08191a1acab01dd3d214a51421664889391f09b43c2ac8b2345086902c91a528738478bf22c1a6ac8e743c854f43bc27d1f5344e4949650a54ad4762c4ac8112b2724a47d089a5e0871669794d45c51c63a4e21214a979de1de4bd29022b4a0d743c6690e5344bcb31ce958ae08745c29ce713d28412e6a8739265988a9190e74a49f1191667989c84e42496621c205094f4a557c4f48d8f320622669a665d84cca190323e21e40d3d34c45c5284f489a2e4287d0d32c6999762364648f91619a19a81a7e19a4a49f091a9a10a9c891a7a246948534bb25cef09c8a7a7a91853a0613627d1331ccf))
(br 64
(k 9 15 0xbb134ac8cf1812b23023bd1731413509026ab2266244c54643155508b89fa4622e99ab221e46c998489663bc95b0225626445d334253d09fa7a246778c722e8a8b286991b0c7176b1b024cc4dc3bd3d2864fc2ac4fa5619eb2a1209328c3bcd33622c2638f294845c2b975266a68b0a6256460445d5913322e8c8354d313146491095a9a6698a29a8486786994e2da8483c8a529c29ccf5ac3e85b8cf2da848ae0a7604c512b18eb28b293213f2cd334a427c639652662062669f8c70793bc8fab2264aa917455c104ac48b526282648f88f8c553c594a760429d614f45846053d4c438c604c719e0aa628698ef18e4fca71656c5291610ae0ae9e82ba9a264ba89f894a56b2a12d6819e0e65389f0fa8a8244a70d34ccc52129896505da2e1562ca678e31344cc6389906b8d316e2a8c745cc55344aca993f0cf16524653abe2120eb34c79a7e2b8c50852124c8598bb1e63ac6989596e33d330aca7e2de8786ba3616675875a661ae4cc4591b2ed174f599)
(br 194
(k 9 19 0xcf16510f10f4cd8114d0bb0c74fd6531a2cab78b2a661ce71a721ae3551507913f4e5294ac2ca18145cc553418e33d4d5e431d29079a5621e3ccbb27e0bb5e499a061ae8b8918919c663a729b8294bb08b93e2dc638973144e44e4c738c53c31d4d33c2dc6789317638c4fd3356431c71aaa89822c4250f4ac738cf2661ce35c5984c8a716669a2e1a60d734d174fc2dc29c458970f235c8494a1c645c7391514e4c98e0739262fc4893217e7188b08b2ec1e44fce729c45ccf26681a7a1812aa6286287399a9c87193322a9cab2117455a11534e52313949c999595e4b6961069a2e26e8185b85b8758f327c13e669ce9ca56b281ce62b0234c7793f2728c8fa1791de3e83e9c633c0931443345906226433c25cb71247d02495e264693154d0628cf1195647d2aa09a33c3349589918e19e698a3315390d512e26467a2a3882aa95926115154ac9612ca538e30391c6a691a0fa09f1f4638ef60458495a12053caf3bc7d0d74ac598c74e446a521ce22e9984909322c16e3bc7398a234994f43bc668459c613938c24c4d89f33c7111a56869834d1716627c7796e2f2564e708b04fceb21e499ae34c43c539273bc63a520cd3ac798d34cc14e6b83e8a73bc1de539a68a89982b9de2563bcaf14e2dc4f4669ce31ce30c722e40c3bd792da15e31d3d2c2534cf1e445)
(k 9 15 0x26e818c551ca9a264fc8baca4ac1debc8999c61c66284fc99aca95a9a25650c8993712b56c7193a12b35d751374540bb1c6b28c567438d4d22aac88f86193f1ae6389f94e18658d0302dcd335c4e5131d62751702fceb17629c67a069989190f2722c677986878eb17619e4fd0348d87045a722ec75a2e1462ed3710f15b45c275031d62b69fa66ac89f9390ef48c2ca9fa3e4cc274638618452ed1711b0489ae8b8ef4254d0ef0994e454c75a4646c44d3304ca8e13220661aa64cd635e53d0c512b4cc25e5995b2cc45a2e31cb38af96329a7783bd6351c4cd034f429c5d8cf4dc11646c40d630bb4253d0eb455530939153bc4f52b13d45cb289f206a1848c9bade27a999275656d061ab22a6bc895a9a5d42ea2693d206c68938baa7e4e8535390c316f4253d17949c4f49d053a7a9f89faea2b8a685394d274564a683ad095e53d57c18e1592745730c29ccf15f27c6547d13f5d5150959660bb33c738bf40c0bf19e4ea065f53f4cd31)))))))
(br 80
(br 132
(k 9 16 0xc301266398695861a362565da1e27c51c2bc479760ee628932ac2ac7292b2ac30c7b13d45c2ac931025d89f0bb2dc4f46398a898558398ee2ac9c89f2ec5b89d23e898b30a71312728998e0bb2dc09c8ea4998e2bc5d8498a33144e95695895831c9347c2b42ad5b2560baa89292ec1763992b2524e83b8908871469589d314c33bc2745589f12b166272949864cc2ac3bc4ac7789f45cc316e538d704e89594e8b99627a50ca48a4aba4c4909292764cc9184bca51472dd2b2eceb02046293959435c9304fa52538949769595104b8af16e16543d394ac5385593929a8b9434cc54c94a6213f44c584478c745c14e6b8bb0bb1ae4ad1746c2dc6186198a2565da1e9e8274c318a2865d9de6d843c4cc8d93a2668ba7a1862744a49e99631c31d1b47c2cc14cc315e1465b82999a1dca705995a1b63b86da7a23e36d531d616d0b698eb28732662661dd2147c27a39a6e23e65a361ca2cc6d8ef13ea187588b93746c9b2ece70478af13129a4f94a30c2bc29e4687b4dc0e626e9591331c9f11e5b8908db39c12aa995d151394958578579662762b49598e0b218a4f92a6183349f1765584f8658c7186278639661ec489ce12e55c5d8a592b2543d8ab2dd1f054cab16e1764f98a23e2dcc713125652ca185da524e4c3062a6231c618a79474ad133bc54c638338a712e54c638594b68da2d6a48b5aaa14aae8b592a9598618ea384cd3d29212e31c628cb1862ed2b0770d2989b613d53c9994928619a18e618b347c5545e5494c4e743ce3)
(br 148
(k 9 16 0x13e50cae8eb15d4ece30ef24c294b30c735c5b84098a0b1a5649c4f9761766589d15e1762cc5799a3e815e6d8d21262bca502dcaf38c4983a9663e81b4ad09f1f438cb30c26686593a3154f0c71270daa795e4c44d86394a628b306b926126738eb0c26685685298a3585788f9ce256778558a535c1ae9b9b65d832c9c95e15e638bb05789f0e72ad1f049a3e6388f33418aa7a1e3ace30bb24e4e91616e0af43c9d8eb0b74c4939b621e1d67386a96e334b3021e6692f38c1f4cb18a5782992b10f25e719763ac4dc629324fa6618e36c0eb31d3d091a7a6d89190f3bc3ac77877a8e1ce2ba77a1e18a79a9e208638d705b9963c82eceb1f4438638eb29439c7599a14a578a78af0c73ac2953b4e413e3ad6116153c1f466a9229e4cc57ada1463349d84f9d6aea4295846ce726243c36c439e612b39c2cd1b1b63ccd71330db1ce21c5ba5649ceb14c15e5d8a50a531c2bd311d67194e0af1768f838c73a3e9585da1e49c484d711f13538c9592f0b3a5647d0f1d635c9f08f9c64fc2750f12f3ac2bc4e9ce35cb314b14b0934bce3097a9654cab9234c429d3f24e16324d1f071ada2c68f846a627383993935cc708d9ce2da4f40d295ac68794303ca5648d310bb35c939b621e0e25744d49d2da0631cc874aca88ae898ac291855d311d67189393609d1a4938a52b43ac16cbb27c1f5393bcc3)
(br 156
(k 8 15 0x9985785793714a9988b32c4ccc315122a66828d1515e9e82ac758c31a49898e13213e4593113128c488b7045af25c46694a027a618aa4a8cd02b98607e4f8da3488b898916294618925798a26e098a6e579962dc39c7599a30c334334eb2ac10f4c44fc8b9d61b6a7a7a12b30d150ef2064dd4731c1d6988910458914c4518b26a94e1494f448861a623345742bd3322e11e4acc354c39ca509998d2fa988cd16545c45d6308b08f4ccada4e27a1b699a269b8978668af22635c771031b69888b84f92739c4bd034ac22c57a2a5bc7288b26e3b89ba8e544ef06b8d23bcad0978e71a53d2ac14a27a6196319c43c4789f1de458e531cbb05b857a2624666a6e23c1e69ba9e12b2266184c4c303c8af30ca529e1352944f9326385799a97813e2bcc514a3550318e30c22ccd39c29e6289d8919223ac16422abe8da98986264554d49311f42623498e7782ce6394d1462bc625554c42bccd43ce3)
(br 164
(k 9 20 0x770ab0af46c4ea566189b0bb14e1212ecc335c2a69591b3aca78b285944930c4e85d99627e4cc2493d09590f11e4e840c9d1c657823e9593d30cbb58c10e61933092628b58959d635d2105d98613a176618d74849e8c54ec690275211a462a9ed4845c758592ec59853855a2e0d26295d16627cd71aa06a13447859176454164390e323445cd50ef05793a39c4b94d4ac27d1f08b35c3bc8782e95e27d631a4c30af53c9108789ea564847389d9de0c74ec9e89112e28d1f11f21e99831ce31de9798653c32c10a4c89da2a619792ca3488d9aa1d430ccb1160db31c4f8d50eaa79c6087aa25bc998f34ec36ccb1aa5384f89097927a348752ec09f2446d09229e2e8750494ecc52bc2ac8b863a2a30c15e0e8c50db0db40c798b314c31c97863a3e6194e23e3cc1868fa1e40c31d1522e48430d2f24c2042ac7d15312f24c2368f92f30c4f4959b622a908d25d9ae0c34ac77830d2b24c978578ef28e2569e92f31c4cca893d2ec1de619c675ada1572ec21e52ccb29c1b687a6609f14e4889b09f2bc35c57892628578cb1aa3146387d17329c29cd706da664daf21c62661632ece30bb15e8faf20d22541a4610af244c50790b197624a2a09221e2ec8a8d2638878399de47c234c72743148a9330718ee8f9aa618798659b6116638d553d311330348c22bcbb0bb47c4dd7903caca262bc9261ce2ed51031c69584248a89022642049345420646ce70e729c31d4f0af29e9b92f09f15e15645a3e1b624d0f0b30592344583c93e23e234c709f2ca5e46911f1d643d2f30c2bc2c93271822c0f636922348811170c224899314cd)
(k 7 12 0x26a7191325647c538d716d31c6286d8a508b2bce314e668669ae19a5685296e1952dcd50a708b4f43a89d0e327a49839c8b47cc70b314e27a23e14e9ea1e298538ee26c5684851f25e23e4f850d3143c50c759de718348319e61645693a6184f49a8d20394d41e4696653d22a63831ce32dc04aaaa618f21b4728fa0da2a22c8578ad4d4cd0613142ac528cd0554af4d45b8e51f44926579)))))
(br 76
(br 98
(k 9 17 0x5ba2626c2dc538492943088b05ba26294970899a64881d4a531c6b85b959156668639910a516618695a3e6185ba263e848a4e16621e6392b0913bca521251849ca509128c4f8b717e458398d71241462945987a0942944913e4b843d091131de52894986146294d711b153272328e3244d316412b22a21e4ac738e66187393d2442569394a0e68983989f25c30d030db0734f5091649d6640b74246b846c7d28c4ac6b8410fa4b8518c22285186214a1562949ca261de849a62442041c68c94d27c9c8a69194ac204f312266831d031030d345cd714716e7189f0d70cd31c5184b89f2dc31c6b97e6d83289f1c615c35c5f92214a398519162722dccd3cc13e25c5b8a7334e7165850cd08494e2741eca30ef4ec29cd736c35c539e607306531d0912e07335c7d146040a56b68b6916256424730d723e31c8bac610327d3b3344255915919a4d89d2ac21e38c778c7424b308785f93e13e4893a1664b8ac86112225c9494e0fa2c64e95609127c4589c9566681cc4387d43c3bd1f28cc3524117184750ab1cc4f8818a084944c1cd0910335c67095a7a0cebc855a920770ea5baaa0732ac6b89f13d2956d06710e156398a55643d0528f31b626c778c713949c4dc3e9ae1ae3988d8ab30c3bc63ab21e90928c95)
(br 102
(k 8 16 0x898bf0ab40c23cdb0bf1491d5191195e423d4308111623d1f0d731c40d510c708b47c35c879b64d52905b8fa2723891f15a0db13e28c6388192b2bd490ad4d4754541d64f88ca062069b85f5192a224611e81a6e2564d51b36c35cc70e722e8f8958959d631c7389392b2366da525387384dcc88a721e15697a6a13547d85061a322ad5d09597e2b54927c39c8104f8ad1494ace712f1ce5f8a4a1e81846caf0af0ad4ad0f36c0b29a92947c3d8870f22364b8752b43b84f97e28c47caf11326c23ca731ce3)
(br 86
(k 9 18 0x25c9388b06b11e22c1a4973ac25d0914a0b24882547103da9e23c8492629c36c9a8712743a95e12213e718a70ef09143c1ac1cc8f10f1ce3389f58c4d477b022c63bd0310317e8989a92911693827c538e621e739274249d0ef14e28628217ea4a561228c88a92322e49d5527419c8b3ac1940820e8651ac8486d21c104348f62449d0a746c39c24e4ea1e48c8f09ea064e445c730ef4548f9262ae21e11e399231de438a4a3e2364ace708f29ce32bcc3075a1209d22c0da9ea121e4c315e294b710908ba125b8091274bf4ac598e33ac2745ba2623623c2fc4f93a0da274274790ee424a730cd3034cc329c2bc27c778b334c4ba5214e3a9ae0c245426e47c2c8861845549a93ac08a71ae28e1863ac590758b28a8d704e9868f85e48f08f2746108f1d630c8f8d71565383691f0db23c6b8ea3487589592325247c4a47303b2364b9c609d30ca74244f428229ebc88627a129c62525a426a71af230875294c7)
(k 9 18 0x10e10331caf0b708c9d64ac8998e42444c732cc244ab0c70e3424438af12218e5994e0eb2dc8f82cd1f44c7d0b714914929a55443c948a31192dc6b4ac16421ce512e2564f872a328f88f077a3e2dd131f45253d09111f1de1ca5784f92e39c7d12b43ce309711e27c27cab1c42143887d1ce77a521ca93ab24bc95817c9715e3eaf619c5641f52b1cc25d0907192923e72872a9a4ac9e95548c38c8c83ea564a41951f12b4549f08a95e24e4f8e7244b30a4894897a3247c719cab28a48e607d0c436818a3248839c4ad3f24e4bc8f88192743d650acb325248b8911cc5910307d1223ac734d49187182345912295895a3e08a8c93e5398616527e504ac9d65449e8910db0b31f451caa899a5622a48873a9e75875861a5247d5952412ea093d12240d1312b1654a5270f31790fa5a5131a90a38fabc889ad2938910ba9494ac13ea38fa3cc4bc93aaa75a6a12e1b61deb789f525092fc4a46389495e07b1ae1d697a525988b8e70af23c638638b33bc6b9860ef2cc6b86b88f1291461cc479de618878c716657835cc334c39c6b8d32fd1f0b708f89a9669591930c23e9a97e1a6638a78bf4a42fc2cc1cc43c8f30c544ac97ecc8814f49d12f0ef10f2cc51d0331c758f30c709311b2cd2f0f66b8938eb2fc2746996e17e274e709aaa24a491939059a1e2549a89d1e635d3d09d1295752b30ca709d01e92a2ba48875a065f88b0ef25c0ee1e84b12226a5f9032bc48c878778af47c979ca1de24672859a565b89b91912909517e3aa3e0ea9c8728a3a524e42053d23c1ca7789ca5e40c8d89ca261ca4e44bd794dc51d1f16447c47c3b4ac564a785bd3d2565350910929e47c8f43cc712f048aba25c4ac4798e4d48197e2ac8f8af13b12f3bc9591f21e5987291f2dcd338ca5))))
(br 132
(k 8 13 0xe523c5449504aa720b2a0872a625f8458698bb0338ca5396612f3ac9505597e2ec5985d95e77a7a1272624f4b315d2ec7509391613ea693d15c672cc4f93e1cc9394e2541448f30c504989552bc1cc4a95524e5f83e836d6125413e3e84f90f0f64a88f52433c4108d11e2c9764e85182c84f92a5f8584958ea2564e8959131c66d9512ec25422e39c951b65d89f2ac2da2748f92b2eca895e22e679aa03bc9d30c5d82ecc31c618677a7a348778bf1ae34c5d8b324c38ca79392a273838c38ce530c3988115646845d3d2a22c26189e9a65285b53d2a24c41028b8e55245999e5688b843cc317607b2ed1735c1aa8b95329202c9aa9586d13922d0f34c1a627447a1e5986185f8a509f43c498388970b319cc34ac47ccf38c0712bce305123c5449e94a12a9b8698e333c13e288a519e4e9de21e274274b312a26c49c4394625c0774ac9f17e3bc27c970d545cbb0d509d46ca736cc5)
(br 140
(k 9 16 0x11f1cc558b28478ab30c30c6133c1668d89b881986678ab4f4408204950d32362bd3306145c0f6204438b239c8b08f10e276348ab30cbb0db0bf2ac2bccf1ce30ca7003127c49ce723c3388191f176579862882ac4a8931d44f8592fc17e2cc410612cc3c9860ce458ba8fa0b24788b8f62882d0598c344c578ac97614e30c2c8a59ca988be81ece51d5270e4cf0999e649c22ccf11f262558d312a3583191e47c2547311626647c9f0b26181dcad0951ec186818ef23cbb0c306d2b4611a433c778a703d99e27c2c96639c8127418638ce512a186778538518718ab2ba7299e35c69853966204750810e612a29cae8ea5d86788b97e22e2066192a0b230cef11705922c6196619e1766b9029e8208328b22049d2941160fa29c36ae22fc750b2184a48678e709b97633cdb18608f2ec9f17e47c2ec538390d71b47191f2cc2ec718bf1661862e8a51655133427c45c678c305d97e6d8f610224c439171ce23e45c9993e25cb309d29c45c254bf0690b60da4394e1a627c289661271b65d8e72048f09d09d1ec71858d0323caf08122e23c23c1cd85254a508b87d1865785912a25c5f85f93a29e1cc4b90213a53845c810c3164a519c22649c9f15e13e6b88711629c6d85983a9b66789398605940c6182c8d74aca528cc5)
(br 156
(k 8 14 0x618cf1769e8a70c22de5f43892a1c63695e22e6998a18633c2bcbb1a6568af534a514e9e87522a1862ec534a52545685d862afa36a6226a668698cd0eb2625f8478e32fa5d86711e45c679372bc2ec194d30652bc9f13729cc509599a4f4ab5243349a85986184ecef1d6558538c338cad5241763492a17d2b4a48be92a988598671a60c323c1d4e32bcc50e43141634f49505798a2fa53ae2554315494c4d50e30cf334334a713e19e578538cf08799a7196626e0e24c4e32946a8f20d718656821c73a563bc339865689f09799a599c60e6335370a709f38c6506993e2ecc50a72820bf176c28c25449884ccbf0bf30c9b8a71ae9e94a05994a718528a333c294cd03495a5d91e1860f627c438bb1a6524c535459)
(k 9 18 0xbf2ca29c12a30ce319e2622063bca52ed3d22a0da18629ca091525423d170ab1272fc09f14c3b92a11e5397698830d310bf14c728ca0bf10324e6192a3893a12a38c8f8810d50d52ec27c9d0ef1b614e5d8da13613a5f8e30ca61853902989171230a74c493ac20523898a18629c11e618778ee30cb89b62547297e1768b85d88f87327a2ecbf22c234234d506911a1c88129c17613e5f8a23e830c468a234c234bf19e0e4498812cc9d1310bf11730d3d08b18629cbb2940a097e8986aa4e4f836d270d530ca31131865983553d29c274a98e3294c516458423e4fc1b6a8a6e2c9176149882cae2574cd09d0a503d94d274a899e0e633d3d22a5981943682889f2542c8e52743bc25ca51ca7198607d274d50a89664c4cd1e413a2bc22cd533c2cc13c8a96510e56818cad1cc38c2cc9d23423c9f0af3542e9860e319e08b33c8b8ea11a27c2987b454b315a6682049889d2b475835cbb34c21c7388793a0ce4f8d706baca4685d30c2ec0c24095a11e199504ad30c2e99e0ca4c41cc4687590e0e49d0ba5f829c5f93a09d4f4bb2ca2628a9aa1de0531f4338a21ec28253ca314e6b88131422e2ec4b90230c5f88a966176544618bf27c53846ca71764684f98a668b21a62ac4dcbf08f23e4dca71330e330c2665d8a09334547313d11b2ed1711529c45c6192f26634c8f88fac62c647c4ac58d3722a4fc8f89345c5dca735c1c6619d6b284f4af09323e66853a2aa795a17645c8f8cf14e6a85386188f2fc1de5942fc878e66195a047a3e619a60a7254d50a70bf4c44c4ad33c14e618bf2bc3ac3bcac8478cf1de988e60ad4c57b11f1ce3bd6317b11e9d83d93e5d93a11e13645c2993e13a2625d84e9860ca6697e06986d99a3291e1766a86729c11630d031de0a64a833c8b0f624d4f0bb27c21d152bcc51a549))))))))))
(br 96
(br 132
(br 109
(br 123
(k 9 15 0x9495e1665cc55487a9e35c2544d99698849d3321e45c918ee16632c2cc9d8cb2744d86594f2a446a4a12e26c4383891e29e26c8d14f1d44a832931205431652ae25428c62a7632c578658932a44c48d4ac31409ab28739651d4811528c8998348d24f55706912155c8d034ac2b28174216841a52913d256649422de2a6938559291292253314d48c5cd4312924245c8792355caf087a9e26634c398a34f42ac6b0630d69585096711e13a23d311dc27c478a30d6a1a761311948c93d0ee166a79ce09d2a45086915e29e2bc4cd0f1ec324ab32c2921651d3d2764cc35d271330d74c424c9ea1ea789d93150c49c8789390f2bcef085a6226299a4224e42ca1840a662869d89d10f32c27ca1942235251332a650d190224af0ce21d4324a1dc43c9b48c08d2841dc99956ab893094942205651552ca286b785595349c4cc39aae57815e448953bc55c774ec43c504af32d2b14c4a421e948579ae4ed3d1431ae27aa7a4e48c5942bcb2a525f4ba84aa8a1a94a444aba28ac88629732da59457a829584f5a10ef0ef286e0ab2645250599ce5942bc7718a25623c9346499)
(br 133
(k 7 11 0x25612e2dc1acc710f23ca127a5091b28249c929ae25245d4306b91313d4944a54309713f31d2b2844f42852b43d5713d25631c25c6392735c53c4f5450a94c449c98a9a8799603d9526597e093af210294a6222421e9491b094942252599ae4cc32c6ba4e9e86b9431432cc27cbf28e28632c890b8966274614b895d4a54f494e7)
(k 9 15 0x8f0a2a2651d0f25655c464a192b10f39c1454ac5f25d170732fc2848d8bf06b0ef19c146126a9a5614693824c6d4f4d73bc6989326639c5b4a2965266a19230b4a569293e44835ca10b32044aca79520a91c450a622ca1422a53d2c2152a792508f1ae409128782042cd2b43c5085992b46c3bc39c35d612044ad5d1271ce1028784ba569e895a42448ea9488d827d2b35c12e95a1e50c1964ec51a1e35d311ce0a14acef1432ca93893849a5624e1668d9134fc1265fa2e09525c24c7309f99245ca923c2844b84b96608f24c658b3136548a343c276269271521ce349de9e83b93b07727a4ad1713e0ee5f89e9ce1361a50f10f09723c5b8509de2fc4f4e72a432c1149718617e4d8244ef28d274cc9d14505782bd535cd0f22e15e9388d9ce9e861446d3d39c8b97350c4a43bd170ef49c2c6779ce0771de2cc47a7a2568993143c4ac87aca9d85f8878ef2525085b85bcef44c9390f4ec254909230d746c8784a92149caf11b1de1ae0f65fa864ec879cea383b9650770e65945485489522429a9893d23423c2250f12ab984a922578b991724c44c44d472ce11e8b92709724e45cb34ec17e2cd2513d4c48c846cbf11225277a8625227a8dae673a665d88793f22e2844ac49c585255946913d142484988b28d2b78b994313f17e35d2b0b29ae27ca124e3bd2911322e10f4c490887a52264a151c59533131126246505650a14cc7712b031d53284530988ee919431a144c2de5f89f4cc2fc23d1b1ae50c9891322e4cc9355c1de1cc49b461de31c33ae628e2a69ea2621e44c5309f16e31c938d624e43c7709f50c1d4498878ee5983bc9f27e49c8b81ac9743d2b4ec35c11224d2943c2ad17047a1e5053332cc5)))
(br 115
(k 9 18 0x458ad47ca785992915a9e84fa6e1664f4a78bf4c41225994716e25d270910ab1cc2b50b15e27d3308f90b25259a76216286949d614e2b51b05647347c879860591762862868f88f91923c47d2f24c4c492afa0978be49ad60932ce9988c9ee091564618871268f89291f30a1169ea1625894856a6227a1ac5d89d1b2928165592d24c427cbb47c29e99a4e1ee8c90259aa623e0a347c9f11f15632c1263b88f93a0cb1d64fa9e2fd550a32253314326e94849d33026e519964fa3e3dd630a327e2a62052504d2a698a160859d64f88f9262ac22445a36a38a384ba8628eae94d1dd2f09da6e4f89b95e12551cbf0a19534dd5513728609d49d554cc24eb98bf4c42867b91b1274cd190af8bfa529d91b25e2c69b88d88d946a385f8b30af97e4fa865545cd5309d0bf14329a4fade29a1724f92e54d3347cbb053d3142c54ca191b10b126a3a3e28651c49d374a4d748421e8d8499963aca381ac43c8f4f4598bf26e1d50b05fa1658c4995327c54c30c548812747b95a6385653b26615d4845698550c2fd5b14553c1965aca1a66aa85642ec7747c22c8929ea6827cc2ab20bb4cd5503bab2d094d4dc0bb5644cd554dd411432662cc22c811a15045385593230c286659412364cc9314316f49c2ed335653d09f04fab216613e999022fc578a19265d8b4840a7a568d74651705b93a122408b58ea0775cc51c51d5f09f55411a4647b27a28d590b314514d6b4cc0a34cc9f58c4ec5bc4cd630508ce978e65b899897146ad84649494727d5312913d23425c2b89f08d5643984f90299a865d8a99632ac4f428a999532ec2b5290b71d44f44655927429d4330cef)
(br 97
(k 8 16 0x931b22ed0f23e11f1b2898a745c4f413e8f88f94e9588f95a13e43c5684aa5665a1623e21e42c25d1b31c2de9784f91f286514aba161b247c52d575c40da2553d0bb51447c94a9687a562ae44c2cd2f04ad0b24c42d1f31c42d27236ae8898a6a3e2269e9294fc4ac4a8a2ae22552f29a5048c9b20e64e8b286990f4ad0b12f2ec1455bc9327e2dd1f047a7a5052745c55c8b88ba3e4a52135c2dc25e9490b31c52c5bca595d2b23241cc9d4f44cd192168b845d2b2eceb08fa4e0b747c730c92844cc56464a764a44a4a108f0994a4af04fa960ba9d89996e12a95a3e5389981d44695d56c1dc954ec1d5290b74f408b3244a96b11c5b85d15f27c57c7708f13a27d3305bade39a3e27a484245330a14a4af2ecef)
(br 106
(k 8 16 0x1768989f9172428f9290bb0a2a2e8f84f8af0932ed134ac43c25454c9318e10224cb347c4d88b045a8ab2a1623e2fc639171212524c52b0c723e8988f8ee23eb282764f9768784a88b14721e6389f24cd312b0539522ecaf024d2b5cc8d90b35c2ec629294bc1ae2bd2b16f31cae84ac932a5570464933142a4af1372ec7712b27e2526b94359415529aa395e2aab2a2e11718e9b84f9552525989ba6250c4c45d8b098a16e94a569d9d621e4a45cc14c9f1463b8a74ecaa957126908176b0a4235c4849895b23d530eb1a6a7855c85a629f9170ab8578932ed2122ea181d44849d11259453843d435142a52915725298853a6610b35c9924c2342556f2ca1769393313155caf0a72623153b4ac48c2ad3b1452422565653b13b45cbb26609f262958810754841cc950b745cd347cf7)
(br 91
(k 9 18 0x1172260954ac4ba3e2164f88b8d92cc2046688f1662e50f095a3e90824e45822d3d44c364ab89b1421cd0b0752e6284b3034c8b42c42cb347d2b049a164f8264584932364dc57a8247c42c256b793f47c5d84984689934c5d9b2a288d89591f34c2ec23c8b44c85a7a8b8a58d315746d2135c3643a89512b12b1cd0b31c09b42d4f23229e988698b9a4613e998989265986c97e07334cb594b13b48c518919562425da3e1122742848f8b321c1b46305993a0da558b918e3588f8871360bb26c43846972498d9204284538439662bc750d63648d0da1d413e6c93a2a429d3b0aea525085990e2bc1ac1b4a717e2849313d11a1429494118a4c84091239a567b89f92b1230c51dc3dc858e60774ad3355c4a442c1311cd2b4cc45aaec7818e948f72344c88b8c7256abae62264c44a49993d4ac13ea787714e23c8caca2562f2ab83152b26451d1327a9784bd2b22e6b813c235234fc4fc5f13345c35c254548beaf88b8d72be47ae6498246909762de9583b86d2a4af0a727e26e478aa853a8e11e24cc953c28c2352312634d2b155093324959669d9d61364ac4dcbb2ae13314e398a3894a66509d60bb2851303992b2ec4cd132bc1752dea58b6192b99472560e6b184cc731332bcb18b19425d851cab44c21e1cc468974cc4cc9d27a59a7616f26e398a30b19132ecab05d92f1cd2b05d8f65149792b4cc1331353d13e464b347cef)
(br 85
(k 9 17 0x51c8b8ad897a264dc5388c937176226314af45c4f9d622e8f84f8af2fc47ccb09da5e24c14e4fa2e13e51c25d210a6ade6389ea2e8f815a8fa424f41694ecc713e23eaba5613e9b84b95713e8b84f91e65849829d5b26e9f88f13e7586586598e5fa161d612542c142aea464ec5398e16331c69a3e32c27e8fae207731d5309193d2964cd1f08fa469f8649b219247c4f94232cb309d1372b4464578ea27e928204ad4c42b51f08f17e2042a51f2ec0bb4dd3b17e4fa4216609f34c99a3e08f2fc8f85f966ad88c91f32d1714e6388709326c2a4770c73142a4a10d92cc1dc9084c53b15d4f4c715212e21c469668f8468874fc0ee628a594547c5093e15210e6289e94547cbb0a98c7126359570bb1dcaf057a2e42c47d3b32c23e4685489d1463b89f1362cc1dc9912224cbf4acf70b58988c554d2b22e18a89854c8bae613251d2b17344ca112b15e44d9d097a5618a4dc9383252b1cc50aa618a89aae11351c2842b8af1312826297625e4aca716b1761595754704b2a4648989029e8314d312f1cc59a5218a18ca986292b34c51d313dd3b0448a397632440a2652c28d2b05dab2398b30a70ea5645d84092217627c3a8ad2563483491751cd347cef)
(k 8 15 0x9f13640893a421cc13aa2839a7a8b84984f51b1268b824cd907b13e4ea260931a44f99609594e284c714355c9724e1266382fcc75742844faa645845a2e24a2964f4a7a3e32cb342c13a50d0b11f4a52135c48c35d2b035ca729e8591f24c5788597e0a293d54c4a49ea5e9594b11f1ec998b6a165984e84e93e2cc5487512212647c812ec2044850b0c4a7a27a85a2e659ee0b34ac4a45f91713d31c9d0508b34a4750934cc4f422663aae4ed0b0a91230e62324998e15e2326b93e28c484cb1232fc4bc9b93d2ccf709d13725611ea29ee2bc5f9767582bc8f93b2cc4ec751162742764089111f0914ec9d07b1423a9760c717eab9292762ec2ecaf3acef)))))))
(br 97
(br 108
(k 9 15 0x1295b44a4a12b211e2525c83a932282488621591d427cb908d2843c8691342460e8ca04f922a889d0d21d4bc82e8391921d5192822c856420e4690727c79ab2464b90d22524caba2b23a89d11416429c690e21e43a81a43111f266ac91a14554447d59053ab28b92b161504915c432caa8f31ae19635c3aac250c5845c8b08b921e3292310f32d130d70cb43c45c5f15e27ca187483989f172ac84fa528fae62061ae3b8a889113a4a4a11591ae3cc3289d05d264b30f332c234b94f421eb0846ad22c2a28469452e2585294ad3517309128a26d1303591aa1846a5614e43c5788f4f42daa09291d4244711291e421eac9231451ae899291452528f9412564c8558650ea23d190b72b248cb939447c35d3d13f10f4f407731d1f27a5853507527447ab21591329eada0e710749c99ab24acb6a82133126b6a321e62a26b824c730e21dc9f0592ec16629c544a11cc9e91922e399072561c43b92e142458ba2a25644d91a1591e64ac732a21e4995145048c845c731071ce2824b8571ae2bd5317114e5051b1744e88f24495)
(br 93
(k 9 16 0x2094506d91e3a89b1260ea2c823c6d1440e636c8f0ee08f3a423d2921c55836c8f1d448ca708721e4d8d208b4a4988948ea3284f9310af13e262ac8989362625681cc9191e2b52104cc838ee2768aa425c8d206b2b43bc8f1369491a1b61b6b8898ab211616e778530ca39c358da6da520da6489e8ad159504538b20694a53509893e40c8b8ef2e451519011eac8ea9889b11a10e20e478779362b46908d1de0d64f9729093a0db0ba20e4f92b05d3bc9a9d22365641943bce95c427a29ce9164ae8989594d4690e92e41de479920d2a080ea6486557423c21c4789f164514649103aa620b20ca0f6188a20626a85043105b91f564a0a623a83984e8d51d44785524d1908ca62b482b28a862514e907528a28a74874a824559d2541b41a47508f27424c3bc7b13d1261dea19161540da7788f0ef27c2c234a4246824cdb1de3aa5208f15d41c9a84d507136778a1a42948955e40aa3bd6125227a2a264869073916948da2c246c953a408f48422c9d2c23a411646a52154692e4a1)
(br 83
(k 8 17 0x115284c920e8a8790a11d4b09791a44a810e34b2a4e825c6916b26a56ad224a47c2550756427428a23c1a4ad5e47904e8488ea3489b13d0e64a81d4951e5594c41ae3cc4f8ad4846495954408190e4e82423d89f275311a41a4791225c899064aa2594236649455749882e4a29ca13a778d55641321d4e520609912232aba1aa0eaac92a9e82c95d12a073aba40c652561d42e859265150399221e43a840d1b2644c4514992541e6a2ab28fa321922443c89881de47881a3631d3d1b46909115413d4d4498e61ec3b86d0911e4728a88819421dd1b18e2e817515262544953a42b40ca7292118e1327786909d2b41b4a11ec13e508e515a4984d49915a27c3685689f2422464e8d22848704998e1669a92b24213213a9e8a311e7789589089aa621c89912718e4846928423cad12327c104e51d431c4d81b4c72642649f166484264739ca24c0ca349721322da2da639311d4a11e529)
(br 73
(k 9 15 0x8f5049790f025c9f41c2dc81a7e15a7482c932a08b908f1592745ca3216341ca1a428b8cb17c57a568c95b2861725984aa0e2322327291e7390f4cc23c4ad0f0c711935c91881a1e39d3d159545314cd595e4958ad2da0f2324ac8d51d46549d27608f1e439cb92b234c35c2bd5314b31c2e52b40d310565211e440cc9132a8839ce52425745749508b8e6484aea0e14b35c5793f2b24cc988c740d1905089531c52d1b04f11eae86b8e71cc564988d718e8184697211a4b9d28f840c8faf21a42642cc568b2a089a8ad2e46488fab226226464aa21ae4ac41cb92c22c29888193611e56a4214541c6b895a3e46c23d1717274a1613e0d23a44a85788189b23c794c441c9891721e5656113513126a3c85912aa888f8aca0e35c5692b4844c427c56959484b9056a42514ac89d3244c81d4990d24c456a820e712a4e8b91322451945404ba6222c59a5647c52c36ccb26a6b852cd719647ce543c35d2f056a3e2cc21e55d2b0a11662b51f09750c9888f8971ca9d9ae2ae21c6b9968582cd2f3ac1b69e839456a3e8d83951f50c43d3102f94232c5690f16621ebd8af4ac8c9ce13522a5743ad3f27c08d27d5d1614852b09d0ea26a569b60a136c6d04f919574399150a125cc741d29)
(k 9 17 0x2422a65642cc4a95908f2b5215e414295850a62142838b695a9484892915aa082c8951424c86a4949426482b259aba1224a84aa428c84ecc709f8b62be18e9d8ab2850704a5072846baca10e65835d3b2ae12a65a1e0b92de5b848a6a18e23cc928613eaca3e13e1929791f06743d0312523e4ac31cac8cb27647d31282262255691922643945988f88d13b23cad043cb32344f99626448c31d6d1662da6d88fa6250a523aa161960b913e34a6a1b40919165c8d21d4590db5042cc9909a93e16e5988f98e1727783286923c4d8cb13519620e73a82ac84caa21ce4ad650d747c4f88f9ceb889da6a1ce65835c5b91623c284569b62562366b96609a16c3493e398594a10872b44d86588393e3bc8fa6a16e48c8f49c16627c5e4874d447a2a0e719641c5c8a14d4974a423e3293d12e1cea092a2b2514c91031232b24a86b15939c0a24a8c92b28fa3202c68fb52aa883ac25a447d311a4bc847864a0e5844d8658d2ac83cc47c7556464a3206941cac883a3e2b495a5213e07335c5692b0ad48c21c9f1363481a4871163586b8f31ec23c27c8b11a26a9491f1c4b94849d)))))
(br 83
(br 140
(k 9 17 0x5590e28a5ba4e16e16e45d4511e13223cab3ac3ccd703296e204206408e52acb90ef1ee112558ad1260ea7283a9ae17e47c578ef08921cf30b712a3cc5d0b71ae1762acef1e6408574778408e52e4a29e64c8368551360aa31caf05535c3bc7b99a1e6a29923d83b91f18e2766988d8c915611f2dd3124e7b85987796e6b84089495d4ac908ef15679a5e043a066588f9de4c49d8730ab1a632c8199a059a4e779071273dc910779025c86990335c1329d8b32862464984ed59059a7655a66276a8849899a2e12695943594659033ac1229383a96e0ca24454873174498b907594f5649d853d1526e47d3112327653c9baa218a9485649b1d6065564b94cc49c9b92b266a28a188fab2544a2929574810770652e457545264f327c3bc3cc930d70c712b16c6b8bb4eceb0810931029d849aae268959175942a42e4992bc4ac8b8b31a624e798988af3bc770bb1512cc21c224b93bc8b8c720e13224cd30409213ccd747cd509f1762a427c992362ace50f340c3ccb309910e9583993e05f2042253b2625d8ca1761122ecd51261123284f8f22a8518452b421c4c93a2b222a314ab2621cc518329665c83290e27440d512043a89924440c9591b1292b23542cc994ec355312bc2ba3a92115214627c993342de8f8f3093176ab8459451ca8d8a2a2e4fc2864091728e24c8da066b8072438ab5ac498515656241d42e8e54a4126949512645449e895aca28a949312dc10e9b93313e20e1529989b8b940ce509988f395171172ed59053d2b0933949091713c5d853c4f40c4dc2788b16645c39481aba2a48f0a7a0626613c8f2be0ac4fc958e615a548bb17c2ca9594f1335744ad211334fc9d90713b45c5950327c813ace7)
(br 116
(k 7 12 0x17213e24c950ba204134794ec17565142758d309510224e758778eb51424c42d1f4c4d704ecad34cb92044e8891222768d859a6e4cd3d09f4a43bd2304889f205253ac3bc4e8205233ac3bc914c4ab04ed0321c21624c9109140d310bb15a1022c8550c52442b46913a5c885892a0646c4f51735ce71270ef2bc31d0310332c22a818166a28914d50b1de0cb4f51735cc9)
(br 144
(k 9 15 0x6bada1ae4f8eb24e09b49c256499ae3ac6909f26eac88f82053723e4cc2fc9193a4f97209b27c4e84089d2e53108b1032527589b26210326614279a4e2b29884cca10ef26e818b49334eceb1a42522846933415a27c49a3e03998a25c4504f1163281cd612b2116ae8278c525c4d0aa408a12e4ab07ba624ac2ac2e45485c8f24a43a8b64dd3b1310812e44984990e1de66a3e0a92b225e5ca7641c4ecf30ef176ab849cf347c47cd31dc35c758751725096e12f10319626d4f5b42c29d8d21772bd5909d04e88213a28c5521c5085d89b08f13a658c71a43bc6388f2bd2713b08191f5dc3490b654a7844881093abe34834a5eb69ae11b0e66b81125d89b3bd2904cc893bc8d91e2accd3245644d82b2b3a76284eb034ab21d45095e23e1029b9ae1570813ac691ae1e62844a8752bd3105a49d88fab2628ac93b17347caea2a408a12e4d512b1e64a46a89303a89310327c8905d0d25499a0d52a53112906a8b22755909d25220850d292042e9555b423ca1925564890893341e5310cd04526eac8812625484e88f1261e423ca904d2043a85589f12644841d694a4693ac2842756929e1e40aaca89599a1469b91210208947c9b92b14294ada26e989ae09a13e448a90f220421c13ea18811ae47c890ab25c6505d85d93e09a27d2b2045098a10e0872ec21c7711e348439122dc9d2e4e7)
(br 148
(k 9 17 0x28a22427c8109f127166ca90e13e32d5909f1ce2dd311333cc558d709f05b264b31944ccad04f8ca2b48b2e41124f86482e93e5089b8d2668598cb0b339ceb079932578558499ae1ae51ceb024c8fa166b9921ae2e53531c3ac49c224cd0cd2842cc66a620ca28e988bb11275824cad2e5352a402f9ce1ee4fa16498d718e48c45850c9293e35ceb0e71d65588f93b1ae43cd30f70d509739d0f15e3acb88750e735c2e46b8eb4f435cc92cd3f079a7a0f329e5783a8690a11e43248110b2244c89f93e6b86a92326675ada1d610e1aa458991021aa4489f35d4510b1aa15232c9b16939c42d331d61e6354af4c419413239ad216939ca91462cc264ab33422c10e4f84c92634824c4509339c5b8f215613e6c8634650558cab6a3e24c25c4987313e7382a4e72b424c4f8aa408204d71524497295828a7394335c49c799361e69883cc8113208142c1329ea36154e72e42044c89f29e32ca18932564c4eb0f32bc1263cd450574e72ca408799325c9310992bd1f0992622247539448c7982564c9e60bb2242ecf30c922c354eb284558815cc0eb1566aae6348648eb15621e79aae1525749590705cabaa79330f326615e4ccb31a6878648ab4953b0b905c9662ae6b8a893b116579e61e65d92b04b9aa518d304087326a5c9312ad1f10f07b2964ec2e53323e7988b2562ac27cbb39cef)
(k 8 17 0xf32e51f51439d07040cf349c5b85c9ce9e847ce523640d5108f82063cd1f194b910309193e79a6eac85c95e122514d74d435c2dcf30b924e55849d3528a4fac205c9662ec102aca06738206bfab251c9595692847c87959204478c70eb1362f245442c811e41a43c8f3245370b21ca4789518e24e4eab24f8758ef04d8eb3bc9f8d221e959aa1363ac2744a8778f2395591425b89b8a29ce1d627c3cc9586d2bcd50eb081274b72a44942042464e9253ac49c9e8ef22a48832a6aac92b2ac24c1348a84ac9f1de629022742044ac0e695926629252f24f4e70194b30b33bc8110b1a4508409526a84984cd230c522a4083c93524cf31aa3d80455a52b0c50ca599021a61653f26a3945484593a284b708a8779690671de4fd5931419459a7a40845481266568a11ca55972988206438a28811744dab235cc9)))))
(br 69
(br 108
(k 7 13 0xab10e43c4f9a62440b22ac879a627c5d97213e818cb11312b13753c2351f11f44cb73cc0b947ca79e65789b9072363cce70959e642c2dcd30649662fd5d23e2bc39d1b4ac63869a6a39864864a1e13e2782cc4f3cc13c638e611713cb708593e5ca9621613f514f3145324348b925c46c8f91911908149495851a36738c90d22e5030b714225439c8d2ecd7)
(br 133
(k 9 18 0x958d739c31c54ce747c17e2b2738a149c49873a564ec39c6ba3ea7829e93a0643c36ca123e17e5a4e74941ae1564dc8d92b2fd030639569d89d84999a4c4b7035d2717e9b8b58569ae56d1b13741c49ca79594941ae9393d2cc56454a621661326b8cd2622a52b39d411031ce47c1e4b2ab22364c8a1544648929251726b96722e4f86b91e4fcad89297e26a4ac4953b2aea7824c53c9f17e6b93f50c0d740d4f4c4285070bf1592c65b49fa0e1ae2a52b0bf4c435c4789d53ce70549ce1ae4e8ab0872b217635ccd17234c798c954c2e46b98e8fa4211e2cc24cbf1562ec24a6b8bb2624f8839a60d722e6489293e2343ac29e5f93749c5044dd2726217e2ed2535d0313524cdb0759261266b89b0d747cb706914f12b4949128a1cc4c44c55114524c4489d0890d2a09ae7384b8bf17635c3ac9f2e4e9041cc539c5f8b314218e5c836ccd55c16e324b18739766685b84b99a172599e631d1f0a10d62cc5c8d34ec47c47cd306b39c5f8db18e9886d8599e62b617e284871592cce70f32e52703cd3739c838bf3ac3245b84b85c93127c2e44fa0e18e5f8a789743c9306d15709724c9f08d13c55d0f14318e47895a4250849c5b93e16e49825c933251f0db04993e2986d8d656c54cb32421667284985dac6959ce6b82464dc9f15a43cdb11a1e66a8c926d29)
(br 98
(k 9 21 0xa94ac56491054a4a27655889a6e3488b8b4a566682bc798cd594594a90b226436c409221e6348798cb1cea3a4e12b2a451c798db1a4669791228d80f4b89520f6368750990ea228408af0eb11b504a90a78ba21ca10b4196938e70892bc152a39d6ac8409ae13e2c6574bb1472ac2ecaf0cb1d6548798db26c3cc3cd3712341c3cd1f0872463acef2862863cd4149c690d30af3cc7587596631c5749189d9027785790f12627c3bcbb1d6549721412a45053f0a936c9288f94f28216eb086d8e74948108123e39c799de10248d7110712b2ec2dcd71272464f825d2b19634c59a3e16e39cef1e6ae99a948668810db10239c5b8ab1264086d0af1d4cd13a0ba50a521242c8a082a61149493e4099a5487906d8e75b4410890710af19a44a8e28e24879082153334590750af12419a9b8d5164bb09aac851cd51022ac3bcbb1232061026b93e5ca420e70eb2ac6905d9565c8913a41142c839c650ba4481dc5d2a43ac194a908188b8da19426c81242ac9121123a89d0b40872265d8af0939762bc7b0b73cd5908917421c798cd264410990994a4d706513223e39c478b32049103d8134f32064f90213a16e23e79875aca408478f222827a8189320420489354b94641aa548b724a0f207139c24d531b62ac9289f2a45ac739d2b88750b956417e24c63ad639c2a4db03cca92bc898b92ac40c4a4db27c1561526da4a43d791a42ee5b86b89335447d251e607b3bcab0ab166738a391f1ce4f90216e16e759030b70a90a947c9f3cc3bc738f32061ce40c810a943c43c9336c2a45c9592324a4d553c1d20af3bca944c36c6924a4a42dc659571ce4a52750531)
(br 93
(k 9 18 0xa22545942e4890654f481027d37564751591721564488d96e2255908949c3353b1362326b877972a386aab6908668d71195641d420519225510cd0911b4c91450c90d29e83486d2244a9d216604f8ca448cb11e2cccd09735c548498cd2844d877972948a1840ce71de0a19de94a4e24e83a422a60779029b8779563550313b41c136166578b749cf30ef4ad190348cb1362dc4d4af49c1b6348af35c39c8395f5141028c92226e464cd46c2dc4dcbf05babe2fc558f349c55d071732ae13a2bd03196a389e9de1562dd5b08d89aa8a26a090f0438949ae878438d71031aa43c5f23eaf83b83f2dc33420e47cd72423345f039a3e98898a1e73835c35d0336c879070db51c8f84ace926e49c35c49a324842453119a739230db3242069891f2acbf06b91926e8d90711954439c83a4248c4644649b8b915648d3d20e93898a1e0d746c799074a42624d4ab11a32c498b721e41c6ba3e578a190325611a7991f0409724ec958d31190b947d0312255847c690a1a7640c7b19a6487996e77ad60ea04e9ae3483490e28e89857a621072245699a6d8818b72040bf1a46b8cd36c4f93125246827d3711a2041ae8193a256948988e6262599ce20647c899070af36c2266d97e1312fc7791f39cab05789d36c1d4ef3252506908f5a44dd5904e9372254708f1dead8448b713e56459069136514a90514bf21c4d8af0bf11e6b85784795639c910e756c5151f0ae8ea66a321aa5c84f9920a18cb49d4714735c2ac3a8aca6e6686bab61aa224b948517)
(k 9 16 0x990d24c4103196a08e71e643d275642262dc87a62548a0aa232440c324bf079a0677855d2729640cd506ba4e738970e726254a320910d2648591022dc5484091a15a24483956102739d20c91565085c8a10b91423492e0b92cc234a12a427c878f332c3cc3cc2a4eb0e6a2893ab2738276559de0a333493a3624628d0f2bc839b61de698558af15249c2bc693ac1021ecdb0db27ccb05792135c659e619a0db33443d1b28cac8690a32bc16e2bc6b0a319a6b9d61cc1aea09793cce70571920ae0da6493e39c1b63cc9f1a41e6368e714336c759322563ac83956354a122409f41ceb1e615d3ac3ad1928a1d68d9ce29e4ac83a1e1d648c87a621b627a0ac53c9714b4ad0f0d31ccae8399d627e53cf335c2fc6b8f3246669269488c8991923cc8b8692061273cc1a5030f351487099192564a892244c2442dcb586935d3101348d0b25b8510d226a4c97213229e5aca89ae48409d9466593e244e70579e644c334d71a62e4b709399613e4848b8488908d24e88135c15e799de1e65b99205acf349c9593b28a7789117e0d2898e711734cab22421e5b874a261ae8390319620e2bc5f9561572565b89f13f0a7a529590335c4c55109f0f68c921066a52ae9e60913cc4fccd14b0ab334878c712295858d2146ce724d1f)))))
(br 139
(br 27
(br 116
(k 7 13 0x13d1411412265589122a49415640a3214f16335c898d2b89696a4494aa9352c245409d36c224ab1b2315411a424c758af0671ae2a86bae29e855a320af4ec39d27245950b30932dc628b493a1d64f8859612acb90d31de3acc71a613e6589389f3ad4704f9a6b195510b0eb24ce50a38c5216339b61b68786d89313e488578879720b942c9f1967385588112213a2bc8932559)
(k 9 18 0xc708715e7382ccbb0bb27c5b9722068985b9a616644c579961ce1120b72255b1ee1128a93d624112624aaa8a5484d5892446684e85919a2bc2ba5591212a28a4c96e08f164455451131d64e85798a3342ac892a5a90674552ec4ac5148913285889847a8e17e23c2ecd742c3ac578c5a269e8d235266ad20711a40ee21cbb204ab11324a4f89515e09f11d352241ce26e2e912548488bb1647281649b97651c728488e2584db13311320e4984495e584b75640932dc5d9ae1ca4386b93e226558448952bc2cc558d3244d95040e50ee759921d6b4824cc935c28455a4e23e08f9572748a8d21e44083ac55224c909d89d9ae85857a3eb4b2a1d65542bd152a42769293713719613e5984e9de0e74cd07039cbb1dcc53ac17e32c628b34944949b07390e36d4349c8fab204f9122ad590895a41d64499211e20e4b89f26e16e8f8ea2a449854889314cd0558e72242b24691509f1564497623e4982162ec972043c8d73140bb27c5989339c9d2e52106d86993e1726a889a82a384f9261ae274275591595153d05513a1ce324910d52242a69e84a922334750ef1571de39c81a7a27c810479d64ec39cef19640d5b2ec09b57424c629222ba2245499aa089d1721965f444a8a172176489451929e84f93d0f61d64e8a08913143257709d54c394e70af16728639c9f0e72043a832d6f26e50cb3a8227aa9976aca660e728a5d8c712b35c2dcd320619a65a3e1d62dc3ac5795628627a5992615e8f8a09b60f6334cb02ccb949cac89310e1664aceb15333427447cbb5142ccaf39cf706d8e70c540d270e508f5144f9d60c539c9104c85d95a0ee2049d514d708f8c52a43a95e0652445149305d8ca448478194ab1dc1147b0d31ae2f98a1a64e972b281a68992e1a6488d706b9024f8648439022449d12a2bc0ca22623cab204b936519))
(k 9 18 0x28e2ec234bf10f2cc2fc65a4e1ce9b8af20e1ca495130584ad9251a427454a16b4854b1233411e1644993a45411e5d8a90b29692ecdb1a5a905908f21cb744c591364e8e50591d44689505922a54ab22b2161564690898eb564593140b344c8109f35c44c5993a2bc644953654119205f2ad4d1364098a2a45683146c90227c650e2274b919a04098a2a43a8d9574a696550420449cf719251c1cecca6616e6b91f09d0f21284784093a1c835c4e9022682ec8113e24c6b85d89d2e44a9b2a2839cbb192164268635331d44cc5c85d93ab2836d4307513a47a8e13e0f6818d31761022ec4a9b613e7398a08711e758cd0e72e432c9b13324cf704d04f902254c50ea2751f565191590b48d247c1d64089556412e172499022d2334ac8ea0e72ec8d0f226847d591592e4f76342a42a4eb1924642062ec659d625439cbf5642ec649360592ecb91ae0935651f2741a4b088f8cd56423e5597235d1504d8eb15eac85499a04d92e408712e43c83c9ae10233475315210c515a1715049d02acc52044a8b491929a4e915154342929720871361565493e14142c878cc91928240d4727449862887aca9985c8af47c26c49a2a12721c234b915e6c8628d9255593a42cc2ccaf0d344c564628d93521ce645450d20d22ac5749a8558eaac8958499ae2ad452240cac883693a24c9103b966099b3a4e8891ee455450d22ca822845c8ac847857aae13a739ee13a9e84ea8e13a8f85589d11e35c5c91f2241564894511e35c1a66ba3e06d224cd1724982ac6d87393eac8d70b913a488244e7504c546499))
(br 76
(br 140
(k 8 20 0x27427491059314668208ea1d6059926c881e98a4883d8930e60ea488104eb39c8fab22da0daae9ae048a4e1d6448930b716627c731b4228498ba2754505d06a92a3a86d2bc4a440c6d89f11e4484507717411eae828d5d1cc314ab1d4cd040859991574c52e4310e73126c4bc99111f15e1e6ae90e79a7e31c810f21b640d471144882cc65164c509f22428e47c89aba244750592743cc1cc9d0af194a90751721ce44893395590a391211f57475252b6879862a520cd314751592744a45655d51d690a9023ce73dc2dc44a3e27465126a28ae893062aba488cd5059d07723e0931032fd593ac2ac2ac1649d2fc910eb4ec26c4983691227545081b0a13eae84fa8a394d70930ea23e244e52bc1ce4488183d87389f204645031141e98a18e4e8e52e565)
(k 9 19 0x2449a84d47312ea29250ab1e626ca287b80ca859ce0ee26a23ea28ca204f313a5985997e2bc26c579461ee2bcab49c16e2bcf315640c5f85b9a689827a729353cc5f8e72455914505f8d24e8af1453dc13a5946d24408a3498a146126598c50b327446c1dd2722a0ee8985992216e3ac93514312274912da6b86d81eca92265f8d22c87b99a36449c5584fa6a0da578ce8cea1615544c6913545426a4f9034955906507593eaaa8a10b2aaa29a935c1135749f1de2ba5152b2362bd6d12b2364949a99a44893839d0b26621649a562aa394d906511b09d49c628b248855a4a216199245255642768589d98a156998ac8af5b424c85a8a1223ccd944c66b220d922aa284d8d706d95e26a394d90641b6a29ce40d271371ca8d86d8578a94542fc57a361de758579ae08aa064f8af1261d46b8ab9e6898d20579b62ac691d612736caca8e35d2509f0af4d45499abca8202269a93d2cc4111226d593243ac938939520ca26c5088907aae8598ea12721c498e50933ac18a75821e6c90e2bcb30d926c14f21c4d843a7a3acb31de7288209f3ac6d88f8189de578e513644ab235c4f45b9b22fc638db0bf39c4e88906d285270e64ac1ce3586a4b33644988f11216e4d85993a1ce3644493e0931b4a135c39c498b306d284eb51418a6d8a18c511e7589a9ae24c4d88909b2ac2b24d43cd65224b484d86b1ae112479257043dc1ae6d91224c3586ba3615275af2052225412bc24e12b24e4493e112778c70ea24c6d26a508d214236c3cc9b0893bc95834828c891d428423c36ca122492827ca123ebc8518ea24c6d08593e1ce4491aae847c5cc8f9422fc49af29a824d7911a548738931363148133409f0970f327c3bc9591f2cc8118e2284d87a629351ca2245741e69a95d1448d0ab1ce1a68f83488f8b60a3204e727c47c6b9ca0c2ab21ec3988faba738408b659813c892bc652e529))
(br 146
(br 34
(k 9 16 0x4d8970908d2478349ae4e85d99a11a09f08d2ec4d87598aab8ee2a42bd6508d09d2e434c5d84e98a28c771332cc4b84789d2a4314af4ec3bc4c4d30d3484484bb47c274204b90ca2ba0ca9aab218e3a9b25b832c8d0cb2a42caac8691652a4469762324c475027c692ec57a5209b1330ee2d84d99640c810870f635c3b8bf136348ac8ea16e21e548f2628ac856a760592ca464811dc2b46915e252159594af066902659522622a48d3dc5643493e4089710e10e1a48f2d25045a46483acbb22643c7bab20eb4cc565472829d8ee0bf1a49389b59417e4d8398d20e66b8ac90e6582fd0b1554c45656110f5e4a08acaca1aea8a064e9b607b10e94828c4388f18a3c9722b208f564eb08708f24e6d8d20871a44b9ae0bb21c2ec692e49d0628cd1662a86b93a2b4334598628cd27c4eab211e25c658d21ae28d310838599ee2ec9f0b32524e8ad05dab28c9d61661ac43c5d8938b326642c2cd0327cc51291b25186291e0d656972408bc8b90b30b34d4a38328c7564958ef12b10b20e758a31961724e8bb27d2913154423c5c84e9769084e84e9727491a7383483d8478da19a1a4872a419c5689f192388d90ad2e40bb1945490e4c444c40ceb0871cc9881ee4f90e3b8d20871a49b274324464565131663ac9893a3a85c8549760d69485d82ec652a45c9ee0824c45489f2745684d0491d48d04d8d2067152a095144c1b24644d8bb21c0d2629032662ec8f8d944d5907b93e1de898754c418a23ce704f98a658989ee324cd05da520f74ac5d98a1ce838998bb40c13e95903364b90ad0b286923c818e72ec2b4b31311d411e40cbb314eb204ab)
(k 9 17 0x5483b93e2cc8d07791a21c989131ae8f84685d952578d90f71523aca1013e4489d3bd5918e3a844c8911e2e46c8364f72cc35c9b0b33ac3ac15ca315227c598ee4082428f93e0d25650708f0bb2a49f854a561214ec9992327cf70f734c3dc5b8bf2cc2cc23c579527588f88fa2627a3a451d291ee47c245314ec224484748a923412c488891a4af3bc1d427d131d62bcc72ac08f205591211210eb1543ac9b18eca80e677a260ab3bc819d62064d83a98eac8349ae4e84d49d09d4649113b2b428447c948eb2248599a6480b9224bb09a93e5584f91e13e488d20d24389a8ea1660f2156448449729a95101721ccbb0ab42c7b93e9089e966ac88f9d20892e21d47b8bb1de9aa524682e42e42e48d0ea5d8a31964f8d709a9562e4ac9223ac244ef51c1763bc35cb32345096e0a989a9031724ad37159484bb0cb42c9f1371724f92911e43ccd0cb21c488d728c758518358d909a1d49f0c509a5446c9220d63143a90e3acb301946293e5c85c88f2449889f92b334759562322ec448752b48139c4ec9092910e2166b85d8919332ac2754f136758908aaa82938468a10d739c2350315e13e2353b13b3245e46b9691213acb0873893a0635d4125208f2ec4495e0d7504315614ec696543a42a4749691a4a885da328983484a4691364e82bc692842d23491a2084e8f71472ac2ae3bc9d14f28c2765d9032aa479d61d6548858f72064f84f90b26643c55cbb44c49ca3893a1e4d85d8a3849c898ea5d95521e324890a09764cc8d2bd5902b5792a22ec8d25211a3c8949520754a4a10a90ea4a423c4f8d24e83d89d0368d21e48d26c1ae4784ecef21e4e8949522861cc9f0c51ee4d9029883243491e1025688d09baf254ca88578a115d10273a52448348a91415641a440a52464f7032d592624a49f08953c4c50f42c0e61123693e26c518a9171284c5334db))
(br 87
(k 9 17 0x1ce8d84a9133646688a85c90711543c559d21564d51f11548c1b29aa26ac872824e448eb4dcdb27e0f71d69b97153c9a90714314349c9d8be97126a5454f0690ea3256d3bc19a2e56516553d2b4a439436c778e75bc256798931b639c690a913f23d7d073a2a2ac958e90ab47d5308a9b61b6ac8e716e9b86d824c5dab222a2ec7b85da7ab89526a80e21e445079234234652a4b908f08d4fc36d5310f4ac23c2ec8d3bc72a52988224ab0728ba2a4e70498911746481f86491e368f61592ca368ea19a4a44881563a912ac93127c3143146d3542b26a92a8c8aa9314c54329eb88aa8bb0ea34af22f239c4f9532241262f234aaa5c883a6a172a69511310a10ea3485c8938d244b320a28c83a8368751543bccd0f235228449c891a4c91514a42a636c36c798cb23e4f84f88f9560b63d86daa63b81a4ef39c890931123dc2aa9b9312ec27d070cb47c2ec449ca4683483d8838e65d8499e62246495216e16e39cbb1ca3cc95565210731ce46c2ed371371d644c9496e12b54c2425d84aa260d28aa6e2328d8499d2090ada44a526d89593513536c20e44a4211e48823d27394ab159354254468254bb56423c358d20e24984f8933144a48c9312269d89896e1262327b99a0cd194368938ba2dc892a541)
(k 9 19 0xef06597e2dc11e9b8ee6d8204558c9514275910a30b336c3cc9f04e88f2ec6d8b34642ccab5641de599d21ee3bca317e6d847c4e9d2498519aa0e736c599560b20ca629151ca4f85d8c508124c4e89f0ea8ca620e746439cb315627c368e5142a885d9752b213e1373bc568bf1462cc558be1b209f39d191d5270ef4ed41026e5fa06282ab8931426d89714634c55a264889484888d2fc838858f325c27c5f9ee21e1b65f824cbf40c4ba6221e3dc939071a6478285732ae13e6c96e0bb27c649de4d84ac43c4dc4d93e2fcf32dc224a30b73542424acf72ac42cb309340c4dcbb13b34c23c5985996e1572dc770bb40cef072935286176838d4a565752912949c18a9382be879292052b4c48d8838770f70ac98a4f9661265f8ef0b323d1909f0ca23c12c1cc9493e468508812ec2dc8909f1661767788f3152139cb90348779a91ee24d41077af2b89522360db4dd410a093e348aa839d3750420639d41534a2b524495107b8409562dc4688a8c51ac5e4932a53112313149c4c4ef20e43c2a51f28a1b654c7981767985d96e0a32ece72253704f8d255a42ac845454ab20b70932fcf34842421372622c68393e409762dc4992b121534a293539cb910f26e2dc23ce70f350c36c5b84f8b739d2b0e72625f81372ec959ce2ac508509964fa0e1ce2a423ca31360a798a24ea193111e7393e77a5225236c11226d213bc484bf3242ec2ac479b62dc1464484491e514558732522e41b449875144484ad1524f8448f71b624c819928c99a09d1dc568b313611a1dc5d83cc7320e244ab13616641c930fc3382a4f70908933dc819661ce9389b1de2424fc5489141c69828412ca9394908c913b3bcb715724e41cbb23c176c793724e57c24c29e258671b6478bb39c4acab95f0934fc41d3b0b339c2ec8f2dc594a0824d3f39c36cf71dc2dcef17c2b44685d88f15a7382e4e724439c8c92a26c2ac9d1960db23d032fceb)))))))))
(br 144
(br 100
(br 146
(k 9 16 0x9784bd031867789ba0e4fca191b12f10346cb78939e6089544aca9216f56484996678658a18978979d632cab9094dd511631d6a493b2ec1732ec9d9d632c3151b06285d986758759ae8b821cbf40c46c45d432ae32c8399e0bf4dc6793b27e79ab61ae1b67785f9d60eb49c3ad5314f46c658a61761768b8cb15346c838eb18c3145786b8eb41c2ecdb10729c5246599e51815e7792f26e2fd7323624e2b29d89394246c9794e52449ccf19679a8e0cd33c9b8a18cf27653caf25e2ae8382bc9f12741c8493b32c15e938bf20e36c479860af36c5b8c327632d1b0818cb2921ecbf05489f5246584f95e8382ec85142314b73ac2bc678a72b215e938cb15952429d3b3cc3ac9d85b8cf1271ec49cdb1e65c48189b27455c5784fa069b8a4a5e11e5f4c33bd330a885f9720ee2fcc309f0ee6b85c9372920b9275632b45cc1724297e2b4b4a4e19a2a6939120a1aa64588d94631c65a9e8188d865a668384e8a59862769b8c713740c1769b9160c340cab0548a6599de15a5ec2ac770a10c6ac6544772ec2a4bf07b2742b4cb0b90b90af2ecb7ab20ee4ed63057a8651caf9552a6938458bb334893cd1f10924e4e99e2a42e26792e1b65d8a8829873274d708f1ae6184298e10a30c4bc6b8c717e7581ae4586b83d9d64f8c727433cc52e453ca1ab2a48b19510274eb2e4a8963524849271491b62dc59a9e508998a31761332745d8a313353d27127424cb0b90cb45c29ea188ba6a09d4d4afaae6b88b97e2ae638204558aa8bf18953c9d4d5270c724e53ca8a5e818d09892d254c5a54f2962c65752f1095c442450cd729ea88a19533165bc63ab20658ab35c5c84f9864e82e49d22445a6a172a4a3e0a532c53849ccb2dc32d5f0eb53c5252f05299652461a3e256638d0853caf8c75d56109d1752364b84e98ea484e961314d74ed0b)
(br 143
(br 170
(k 8 14 0x348f32ec89206112b987997e34e4590327c58d070b7ab2658c695a6185f8a9a5632d631634ccc310326a196ac8a72bd810f30f320661aee18e1865c9375b42bc2bcb319615e54d03216a7861823cef5bc41c8198e1e642c5387d2e48d84591253ccd027453ab21e644b2a2ee54c57da118642d6d0d52a63cc858c30ef1e65c9a963421650d6f5a42748589f0f330e42c8b0b70a73cd3309d1422a6478c717261b3293824c518bf0b930d330b7a164dccb42457442c8b1963cc1f4b30f328c51c8d8af9273cc49d0b10b2be9a859a5e538d38a31491722845193e13e4b8519966184dc8b27e216638af45c32c9590b424d7)
(k 9 17 0x18612b12b27cc312b53c8b8558974cd8103ea56284a789da2ec483e94f5a4146624d715133417221466850986948214f74541725098a2a5815740ad12e6b88909d11628cb903e8a75644ed1715953c2e5812bc32cc34d4c6949016e7b92e448a319a2360932865d9ee10a28d0316613e6185f8973ccb90cd2a42e42cc5c8fa84aba0cd1872363ccb91524255d5a59d0c318d29cc49812e208b1aeb884f9862e28b89393b22ec684782ecc31f4459176243bd0953424cf7112294a88c3081424970da19a1e69b9162b21ee4dd270f7424bb0b91025188a95231d5d14f0b91862a466aba6642a5815251905d9ee32c5790b1e61ee3bc32caf0a50d27995d29c3bc2bcf34cc2bc65a2e1de32c2bcf321c2cc998f303b8f627ca52163e814c518b311740caf21633d4f0519e611229c22d4f46c46c8f13b1e6b78a895631ccd09f0bf274578cd18e23640c7984a49d42c8b09718e2bc519573cc8591b2ba40c334a35dc40d4f26a13553d7118729eb494e15e18e81a2e6b84aca19de4cc5183b8cb0b34cc959ee0974ec678a318e2966ba1684b0a16b4ac2a2618798c32bc84a66266a5899a4e2169f8af94d1862923dc84a5e2ee9993f16326618aa6b322beae83cccc912315592e42ba9d85c9334ecbb186256559de1564ecd70559ee41ccb2162a214eae85ca6615a2e4c33cc2765d8a32163cc28cd72056f12b1764cc618978d70af2a299a060849562ed2b3dc22c2e53307530c409e61332ba2fc7b9e647aa605316628c9997640c3dccb15322e6b8564a70f75742955115919a999e69b85183aa060ef4ec8393f30c57430d4d29e54c4f9154ac29230a166383cd2b04f8c73dd3b1962ae27c4ac65ad61ae2d67baa64581126791635d0b0cb0d742d4f09316624e42cf30f32ec42c6b8448bf3cc7b0bb27c6594e18e3bc9f87790727cc30548a150d094a56d))
(br 131
(k 9 15 0x19616e24c5b9261eca19ee2a64f9d61ee6d86b8931962dd0b0cd0ea2e429e7585c92625ceb0eb2a4f7196948558cb0cb3ac890cd5455d0a904e96e13e57851caf2a46da9e6282845cca19ee758cd0f749c8d9760939563e8669272ec126478a108f1563b8bf1732dc142126b9b0a3025cd552da13e10a5f83195e24d491f4eb05199a6783e8a39d66583bd271271432bccf0af32c32c0d548ccb2bd4f12f1561564bcaf0bf15ea985d8ab42c2845cd551965b9d6292544578a1334534cc34a360d26594321636c49857ada15e508498bb0c728cb90cd29419aab8998cd52457891996ac8aa8a1aae246578998a132c19a21ca115e51a4e5384f8cf23604dcaf4cc91976ac8b188aab263885a9e2366b8348d714242cdb09995e6582e64ea2a2b64bc9315351c6290b0a10bb5245b84e4631262241f49f2bc65a6675a2e0a89462ec4b9262b427c758c7246ad91527e4a44fd592a213e99a9249c9d023d15524770bb10a14927e8591531c2ec2465d93f266ac8a498e13e9393aab8454ad0fa2a24a46294a09993e7592924e31c27d15274af04990a2bc2464cc9593e266a493a6588589790b27e13e8a92958c27462856d6f2865d915216938aa9274cc2aab18b1a92a889493325e5d4ae9550ab4fca1856cbb18aa693913f544eb284c3)
(br 119
(br 164
(k 7 12 0x17b2e4a88cd4bcbb1b60c314f4a42255d4bc459d617679858c458d5574798578cd5ac15a9489d18a61836c9353d2b13b0ac94e15e29d4f0c7575470628fa3355116b15d51ca897625e67a0611914f40caf25e1662ec79879a7615e6a8a7a5e5c85c95102ec5faa297a5258ccd0db11e1ec1ed2f16f2524f9d60ee2e44e9869985585da7618a13e499d617636c558a72ae4e8b309d1162bc2acbb30d17)
(k 9 20 0x2126d8939861852ec5c4ad4cc5b42ec91b0a17612eb595d21230c3dd9b2beb0a760a122c2bc5d8f309f3ac890919ee15e2ec598eb1869387b926126998a611215e499330a71667b86193a5684284587324c6a842893274bf5cc22c29c5789997628e628b5ab65c95101ed594cc5ac8b27424c4e9aa8182bd2308b2841271ed2913313349c9d03b95e584d536c4ec638999b64984bd2326c48c9992f0935b42cc9992f3dc0fa918c0a663d86a8b98f64ec4992f314eb0a394e19e13e3554722c3555112f0af3553340d4f07baba0f733a614bb18a166a78ae92f16e3cc674bb1dc4bd6b4ec3acaf07ba46246558f31661ac5d85b98aae83dd5d1a53b15e1ee15e1563acf719e918f35ac8b0eb0bb246ada2e08b3cc3dcdb55c4bcb189da862cd090bb0b6aae604758a16cc2855b4cc2cc5d8f3025d512ed5d0c5116a7a069b82bd230c316e2bc7b84794e24c9c8a8aba0ea59a6618655c4986aa06ad89d857a0624640cab1b61b699a8e16636c918f333c24e9d856d3b45c4ed0310325e9b82ae4e8975f423d512da157564a8a6e575332ed190b702bd6118e5396b0c553c1d46292615e29c55ad2152a6862aba15e44a8e30c30ca388490310349c3153b29e5a451d6f29ca693a28e2be618a1a1228eb785baba5d86846655f0a7a8ec0aaa2aab596d2e24e418a5c89d53533055ab629a276a38aaad649897a9e0bb424a7ac62d64bc51cdb50c2bc27ceb48c26e6da667b824d5708b2120eb58430d095f4a10d72bc2ba4f8d51432b661a761762bc5849f1735a44983e8579726ab0a26e50c27c79aee4ec4fc9993b30c53ca18a14bd6d4a52b))
(br 149
(k 9 16 0x66909097a9257d0913e57431cc355ca79ae09d93e53d5749c5b86b89f32c5f842c9794e2fc27c8584e94753cd70af2ec093216a79ae29cc514714f42d5b1492b6618618af0af1866b86197e8a8578c34cd030c30c535c4a4af1472fc8195b2668d86b84e8a6a6624e8a9292bc35d3f13f4dc2ba6ba5e0c335c998a72fcf31470579122da49865abaa7827c932ba31c5f91610e24c9785b95e628bb09f25e17e4bcc51372e64ec2ec54c97152284b695e29e65a528484e8b712f3145d92730c2ee54cbf15e24c4f9274cc2064ed2f2ba53d153ac4fc27c5dc4f9d622c1f47597e11693aba02249f12f2a45b8fa28d5d15e9d84fca989f3ac49c4b89315657a6615e28c25cd710b22c42cbf16e28e14a859290974eccb042c7d284658859892eea4894a5e59a9e25e53c5f85593e17243853c91ac2554af04b93b13eae89d1462bc61c4ba9e6b8b5a4e53850d530af14255d4718f2e6b595d31233ad0832da95c46752904f8755544dd295b455c9d89f8a1ad632a9dade54c50c5bd3b2a6da89d9531574fc2846598550d290b5a7ead81dc184ad18a1f59d29e29e2bca151d61424f7)
(k 9 17 0x19627229e9993b065a66618a398e0c54ec8a9ae1473145f835d4714750ccf09d4cc2faac96d2c22fea695e93a0624e266355170a3a0667835ca32de629510a7454db14706da9e678978cf18a6ba3625e30c9986b99e029caf50d471472ec29c575732da8a93349cf312f15b24e45cc50c50721ec9d025caf0af4ed2f09d17e938224cb0c52cc4ea2e9985f8c3454eb0eb14f172a48314a924e0ea528629725987597e12f524a70a7a926b86b94f17642557075a5e2b291897a1208b5cca7a4e29e8d8ac8aca9e50c538c2a72545332bc0f6939967b84789d9aa28632cd72b628648c5d99e28699814e6b94f14f544db0db3145d8a7a668d86b827cd70a717736caf14f07d2bc9798e1ae65a8e22e5d832d17057a2e27cd70af2a26686baba8a848cbf1aead857ca79592bc6685794f32c2866d97e99a060ab93a2065d972149334cf053a5233d2727608f1464bca735cf303d91e0f657835ca119610a2a4af25e948558818b345c2ccb72661032bc6b9092663d8579032fcc505f89d4cc2dd0910931c1528492f2bc23c5b92f45cbb08b953554605390d511e1532d68b95e2fd492ba545153ac14cb31765084bcb32bc4bc36d4f1dc5584b97e15e214ab91e27c14a2a42a48f12e1e66b8c757457a7629e354cb15d27614253c9186b94f4ecf907b3066a83d88f2bc284a319e1b69d8b353ca4aa615d5649daae07717c67836c772bc1eccb0cb2fc4ed575ac35c9f22c49c11e528af4ec2ed2f07c94225e348af35ca789393b087146578409726a848c5da764f94e15e05fa924fcab0478a6578cb1667582ea6d8b32bc3e4cb14a16675a9e2e632d274cc0a731d3b023d614ecbb05092f2ad7303d9522a25589d9512864585494313e4ecbb1465784f89189f2bcb32ae0af4ec4ecab32d093dd37))))))
(br 124
(br 92
(br 48
(k 9 18 0x3bc29c47cb713a25ce30f72061de9d9a616e7382747330c584b69552fc50c494938c349c91a86286a98b1a6a2c6d88a3b020e746d33052a4a3bc5cd1f4ed5d0bda623dc44a9a2f608e428679022863989593a2765b54d093af227692a6ab483153b0ef57c5f87b8a39de24d572062844ec8f13533d6104d08b215552ec1767b8e315639c48c73986276699ca19a06525cef2044385b90a12e678bf5ec2044c44d96e284678bf11c49c46c85142538698e31762fd231312767b8a90988e62fc11f1cd3517e6184ed613dc9193a0d2448458bb14e2fc2ed2515d4cca53cc28c40828c8110a538429561a65b81c8692842ac34cb712e13a4981dc4593a9a84e94239825c7110a28c6994a10210a4989709706510a5d94a10a204a70e52842145d8c528c2c29a89aad24eaf62062c240c9d0b716926a4e9a6a784ec79aba51c4e822d6d08b5e43cd2529e5287993b08524c50ac21e6aa9ee19d57434c518f306924c295572062dc24c815842ac53c5394abc955224d7)
(br 98
(k 7 17 0x3bc528538ef2ac578e716e30c1cccd20631c19e668c722c8115e28c22c30ca51c4204a90550638aa409420e240c9d1124f8328529121e84f8930973343350303290322ca50cd1cc578a30a68421c49d0a50c7204a101548122c849126b840ccd07b29419a4092b25c1024f92b1c4102639420e2518ac93a2c827c4799a0c4294548ca29a4e832912284bb)
(br 148
(k 7 13 0x1162125d8719e61e66b88f93b29c47d5b0d741c58d3304b9c635d4f574618a78ef16318553d0716d4ac2b445102194a90870ca4e8a51851024688529c1c6459075741c63bd2b0a550c2da3287113a8f88d42415a8f90711f274428b6a5661ad21ae2568484e88d0e25783548b13a2ec5394209d0e2509860f61ae358af0ad15e398c30e51c4274a78c32ba348a155c50cae90a15f1ee778af057b0a3dd2b4ed61)
(br 78
(k 9 15 0x4691630c1ae6192311708b30c8492606951c495352464f89a8bf19e30c2d58430ca508591f27661822c258a51a52513b45ca79090592356903296914a13314c6182ea8f93e2948b1a53510a03921c618176a3879a6a4f89a98610322c618cf35c690af2dc1dc4ec6910a52ac21081763bca50ef17e6184299e10a5b84211610a5d8b217e26a618a508fa4a19e538b70892fc1cc5f986109e6017e34a4a3cc8b1c420645a2e0d29983494e0b1aae40c7130c9f56421408e0ae3988f30c738498c333c45c9f0c321c6904399e2143911aa68a685346930c24a81866517534d708194d60440d7953c64461853833d3514a458c35d52710a19e2864584592610b24cc3024e34aea2fc8b0a7235354c447c24cd729a0bf42c79a4e45c4ac22d3530ca7ad218626229ca795e19e938850a710a24c92917186ab829c618ae45c51c7b86b93eaf8af4ec33ca78a722e15742c8b8a7a8e4f88b9862bd0358423433c4f8a6838e71ed2514a24cbb0c717e34c81a2e085234a708fa164ec34c5f85f99e5d9160d22ec4298622e23c4288939411e29c4599e2fc1a4c310a79ab218824c534c30d75846916e234a1)
(k 8 14 0x5321212e398498f722c7289597629c1ee739e68b9ae2042048b24c15e798999472eccf06b94f25c2ec8b057aaa584f7354394c321435c2bcd528419a2a8a115e348499310455543495a15e24c4ad4d2b24c4af4cc8485794e1764588106790a4b81252b34c8d02282121406a8ee24c8529c5906188499e42c7b8e2568468d21aa5081ee5d94f1250bb29d472142a84692503b90a538c33cc19a35c8512e1cc214bb1642bc5d846cbb1ae53c851520aa508d210a72810a4b88729c29c930ab14e468a9194395e42ec27c5791f33c698e510b35c154548a30652050909b89baaa1cea1a6628640ccf0af1a62152508111a2148f08135c531e6a7a162165f83497638c9f0d72ac568850f7176528328852dc35c0ca40a060d216e32a3e679161560e50e44283d0c40e44114a0622a4399020ad1161e835c8b2146929c89)))))
(br 80
(k 9 16 0x35d810d74c424d0914a06928e554f724e0e74cc554a713b29a8489da4a57895840d4329ca520e41d5d081494528408a71165590915b2dc2568492628613a9da2e6b85b9365d8558ea27c4cce32bc1741ec2ad31294bb0a521c08b27c3a95ea78988db103262738a526c39c3bc7395e2da6d8578bb295270f71de2ec1ee6d8ea0ea27ce34242ac4c4a693a25c8188195e0ab10450cb78934c4848a52ecd73142ec5388721229429c2ed250bb424459ae598458a707ba9e7192918a458a7604225171351390af5854f2ba5288b86926c15e9dada1c64ec2bc8b58c26c5e4629ee17622c314f714e57a621ee4947288b12528c2ec204a357422c4ba9e18a8b9ae2662c2a19372464ec2254d25215e51a1265840840cd711b2ec6113127413e2950b1d415a9d89393b2ec4ed0b12938c12329585314216ab9aa2624e86b90724c8b0a7a3e4dc4d90713a8b849c9c8e50850751dc94a765287313b1a42953113e27640c859ae5395d24a56c77a8e47c4dd2f11b25213697a9e2ae9f849a621234dc4fd315b41d427cc555413eae9252629d8a784fa3ea6a126389188f92b20e0eaaab1a0da2562588f8e31d4c51355e438c8fa520ea554a709591f424424930da2de20e46c9358c4c41d95e0c223e499160918eab783914a428928a6a0e8b84b91b08f424b1a865d83a877a6612640d1f17642c538a189b26a4ec47d0335c3bd2911f14e2ec949ce41ca3029c791261634d493af23a841c38c4da623a8c22729498e0859aeb089393f09314d5ac1d53547c38c28c93a5677a620ad24c15e399074d458c9889626291891a4e34892838d3153509274c3)
(br 84
(k 9 18 0x2b44ac2fc62a624d81ed3116d4a45b8890cb16d53cc50d22ccb6a8218aa6829cc516e2b5314acac95e1962fca5077a8213117e1ee65ae22b43bc6dada95a121121126d8691310c55b44a54129a2252b06118a224210ad18a225473343348484246110910e6286a95e16e56a56aa89d92703495e49cad2622520d25699a1ee52a72252126668439290892941c4c50c512921c538893352b0f40cd2c63dd3315d09b315090cb2062147195e2982e8712128b862865109234428690e223e3143484a45810a9488114c8b88b109116389260c5204a706da621a45382fc628a22fa1683282d4c4a68294245293a0af035a526689b1442e84fc4599a4248114a4493e0af47c5b84e99e21c5f84e93616e9386788f8cf22c8584a5412242ac554af11e46c2b44da7e9999a798639310ab1364a48b13b2745044593122e26cf711f18e8d83090e23e4948c83144ea6649453a62256948b69125784686110a12a214a513a0bc90e4e84397918447d291a46ac39c94ac63dc9b0aca3e23e4592b09d4c422c47a4a45c5395e9388f85fa861964d898844a6611aa19ce141184a50a6a3e4382255d29a4ac275314ec2242545d2bc2541c9290b8a624e84e8ca2b42824a5c110469424bb)
(br 64
(k 9 16 0x354950c70c71a4ad0a19760cb23e5d94e34c32d170599de938b703aa2e13aac98e0612ec564c707326653c4592532d3129414e1a64ac6591618434c7501ec614ec989765298a19e12b49cc50c724c5446299613118a63a064d85d8c719647c585250a76a43883aa620a55443547525436c22ccb22431c27cb31250ef23e9889313624a7386da862765052b2ec9d04f98e42c2ec554c713a7b88f8cb33c7795a8488f8528d32dc294b324a584458b094e23e8b94a14a349312125d8458cb22418447d1731c42422d311b61b65585994e2942ccd312514a29a8b84991f424495312ec4242ed571ce47c6d847cbb42c6996e4e867851a0621428c8b09d2dc26a555251614c4a88b98ab2bea09092ec45c4f8a51b64a4c72b4031206a183091734c3c94a14a4e89316f1a624c3995624a988b70308309a65289d29cc535c214194164b7065294558c213433c1965297617633c52966948598ea24c28c4584584586d27c498a313625cbb22453c09f42d5f0da8494119e0ef5f447c77907614425554cc14c23c8b22450467a2e5681b45312e29414a818e719626c678930932dc2ecb322c22cab08b0a52ec678b096e2ac61314cd)
(k 9 17 0x2b234847d030db29c598848988a722e424af33c5651f0d724c3ccaf2462324ac9f4c45349289b42407329cf31ae27c6930c0932b2228578a2988ac85a12735c312dc9d0638c30c70e312b47cc30e313667a624e90a06793a5782bd3110e424b31312dc8d1090cb15e91935094a4609685831c4b38c50d3530c4248d0999171861d44b26a5b4cf0618ea0cf18e30caab5211e6a5291a42bc116719964946184e98e989b60a25b95a12a1091ae4e9261312747b05921c104753140e66189d09d31c24c658b706b9262b49498e3943143147715a1c4af0770d7314a308b0639165393e23424c9d0c407b31c4118414e2324e91f30c584275312526389495d32c1d41243885917d5649d4948529422c6b81263695e2145d8b6a7614e6b8d214f33c6b8b710e2086588d84b126678b742417e33c5bac217ea8867a9a17e2dc5512719e0ad49cbf0cf0db2fc9a9ae2c22766d85faf22c267941424691270e517e57847d0910e5049a839d0910a40d430db4ec4d9761272ecb75649d0e723e11611629c690539170c4d70d704f174610a71ae429761a62365d8538d70a322caf0770a739451861424cb0a70bb1cc29c9d11f14e57849c6b976308a32fca504f95e24e5d89705d82bd3b0a549c750c44ec7313645873810559062154af10e2981463a823ca516e8b86214cd70c203b93a5b8188d728c1271d4312bc16e3d8931565d81764e89714c4593e15652a1262839cbb08b23625c22c8f0db29cad0bf26c1ce49c5f88712e06253976212144ad28c1769481b48f29c28d3708f2b49f08d04fa3e4a4478a61b653847a2e0ea4595e06b06b6741468d8f309f4dd1f08f97627c7991e468852dc40c5d88d88197e2dca30a325c1949b0510cf1d42e95e62828c3d8771964584591f1cc2ec5f8af06b976948d21a6998ada1203122c1a4af02c896096348e6538538bf1840b722c4714e08e5d8af214a533489)))))
(br 92
(br 148
(br 143
(k 8 13 0x13b17934c2fc58ce33cc19454c9d8848f72c63e88b38c6193e28e1128d9530c54ecbb2561c634c38cbb25615922cf308d12e214c30c359c46c30d2b1e63ea922b22d63881f4ef055aa64592631ce719e5ac558f60fa718d72ac24ce70a709322cf321c31c4585aca324c569860e20e24993e0ab1e65385395224c699632ac6b8ac9e64582b47330c5649f1a423c22cab0ab29c29cf3077956b58a48a715a574cf097ac62bac393e25635c69a9e29e50d0920442c3bc7b8f32d69d834d5929ea185ad2b30c3dc79a6e2b29f94ab68ac8b193b1c611679aba53c5689393b11b574a78ad0d3564a71691c6176838ad0f357450d7930d35)
(br 131
(k 8 16 0xe30f228e55ca49ee28e102a489346c4dc4dc95aae2ae48d390d72ae58c69a8e0d751c4ac9f19ea491615e51c116ad873aa650c25d1b1a66b86bb1a13e24651c8b58c1c6458e71a69c8ad53c4ac7194716e58c33d492ec578931566342925dac651c5b9162b4a7ad614607d23615eb19522b24e9760e20af2ac7d14a0a6176738af1a42dc9315d2849f0bb2c640855852ada95833d6d14a2dcad4cc51c13ea19232669c8558851473544f85094a5d834c9316d5245795a156292314eb2869594e09f13f1424582ec8b2144b859c9595b4e49a98eab857d2b25e4cc58c50a8612322c63a72b9858cbb2562da6ba9239cc3)
(k 9 15 0x17e8585d9ce1ce8d8ab94f48c48d470a488b14927cd53dc978718ab1660ab38cbb0e74cc55c7394933c6b84ecd71ce48c2bd39123394eb1531ca2cc4f92f0ab28e73815e459760e21e49f0bb35cd51592042bc9999e1424eca53dc33c5b93b08529c316ab9161ee1733dcb1aba14eb58678bb14e2fd3352409f2ac47a6626c394a713a7381c63eaba1c653933284f34dc58caf96b29e1ee2be638499091866b94f18b18a35d5d0ababa5fac20ab584af1ce1ae0af4253f05b8d31c69da9e29e1ee31c25cd74ec51c2944fa9e52d815843544f942147326a79ce1c6276758f31ce4cd390bba9e4ec39d5f0e72fd5d6146041ee35c4fa8e2d61521e4d524c40b0a0d09ae7b86b8bf614ab0409e6be8644d539c2fa49986a487b8c70c70e727c1a4ab0bf06927cc324c0d25f8c748c39c35cf318e4084f8c70c73ac4cc5388b3dc31c850852fca55b52b06baba4fcab9e61a65d8539ca27e394e74cc2b29988b13ea38718529a616e75a9e292292999592c27b855c739e656c27e5256d14a51c30cb69335f52f50cbeaae5ac4594f1d610a798a789b2843cc738ab2bc30c84a762aeada4e16151c5649da860d5186b9a72574b695b48c1d6ae9231e62763ac4e5231e61c6ab84fa92458a48d515e0af2ece74cc4ec578e7425371572921ce4280fcab85796e28c79ac22fa615490a55b4a1028d5d29210ab68ab186c58fa0a5186b683553b6144ed7d14f39c5ac9da92a185b86a8a724c29ca51772040a31e6a4aba3e84f92f1ceb686989353c8484e87d14a619ae0811aab082bc9f13b3540f26aa9239c355696141ce388b7093295810ab5b4c54acef)))
(br 52
(br 138
(k 8 13 0x558d50ef34c5749f18e2bc2ac669e6274568bb15e678126578cf1594fccd27c3bcd302c9de136408678bb2a4d54cc126428429314bc9199e5686b8ab1ec20467a1625e33c698204d32ac549e615a3cc8d0a90af2143ac7192e1026b8409760f325c5d87d34cd50bb15231c7993e5384e4d50bb35c354d318e29256847c8397635c4d8ad33c42c23c4e9763ac9f45c0d73bc9d056926564d30d30ef274bb0bb15a4e4c70479264f831cef25691831c6ba6213ea191f4d4c3)
(br 78
(k 8 17 0x23e9285397e48c9987584587291e6985387b8d725cf31361e65f8b588fa2e17e929332ec2b2698bb1ae8194a21c4cc8f0eeac917116116528ad2460bb18e26e458f6258438b21c642c5d8a38f64f85d4c288f94eac85388f584a6813e29ab2999e61762063cc529166b99e13e05311e5d9170a527ccf07999e5391a19e0bb294294d745c0c71f4a50971ae214298b2554958ad53c0e24593e0bb33c3dce50cf27d330bf1ee33c6b9e649812b53c931ae2ec4389f1f42fc388d711e8b88185d84999e8b8e30e353c524a6a663d8b49351255e4a48c209f35c2a48529ce7049aae49c5d8bf15725c464a513529c2fd2b027d5524c5294d2920930e24fac2d38ca8f307125c3cd5510a34e5d8719caac835c5697e1164785688f0bf1c424d2b27c072256498b211e4589f0bf2c2529de39856c8199e38c2564f8a497e38c8388b13133d0b0ef1ca27c40c3d92e99af6176394778ada322c68392b48cc3)
(br 188
(k 9 17 0xf708515e25c858fa152928499860f322c99845866a9e8585088d063ab23e8793dc24c42c8b0f26189a0e215e1c99e1ca30c469c61ca2a45083d8ae92e3544685792621c4f88f07b2847d0f31aa4584385f9529284f8ad142294429865d820e508f63541ec2a4d507995231c851420a66b87210a41c5486689a478ad29c4941f49f1de53c48c428a50a524c7985586693e10a4992314a679161a6156459ca19e12615e4f89715a46ccd1a614a2144f9ca9986b8f310b0d72ac6791626a568668c623e3b82a93e5391208b2ec7b82148f9763dca50719e69185752308f2953907b03d294559232b463429cad0f74e49306991b5242c6a49e61aa39c92abe152ba8ad51c48c7b939394334428af9531128f84b91e6b8851313942be54c7b2eca50a51e62ec33452a5e3942ec42abec7826c499761547289c94ab58499252aa07a5295a0e555c5d9392aa14a50a4620e08b57c22d1f20eae845a921ca998ad0ad4c424d5504594a92a8ee2848d3728e11623e698799ee35c49848d751ee215474c435422c93186aa84cc61ada72b2a07914a56863ac63dc3dcd715f10b28e6b85d8c323c919163957d06983948d9ce1426182f8ef2ac7b1f42a86195a29e1764588191f0aa448a783924ca54d461)
(k 8 16 0x6a9022841022295a08b3ac5d8e5272428a115a1e4408b589314e7b92e3948b8d74ec8f87315a15a3c9a61022b44697619a0c61dc53ad6578256859021c6818b5a3e2bc334a10811264691626222c22ca695d3dc22d390a118422c9f04f916a78558a699e8b827c8d19a2b43c93929d47024cd719e34c3c8bb0c2408a115533424c1e4812b57d13419a19a1ee539e6408409762bc728578f2ac89c855176152478b495a1164294a0cd39c0ef1ccd310a0c27294a049a667992e08d1267395e0af1ae2987d14e4f8538a508f0f329c5f89715e14a4f9ae45823cd30c21cc72823ce52bc394850d347c47c298728f60c24783190a5d8839492160fa7b82ed1747c214458bea92538af35cab04b95a27c34c8d97605527caf0bb19a3085d9ae20652438c69a8e21440c7195e4e41ec6b88f14a5d88f96b3cc8b33c89))))
(br 172
(k 9 18 0x6283c94e2a44788a2142146aa2a152468a50929c639c498af2ac818f6558e2134e322a16e28c9d1863e83e85b93a24c268ca13a18840c9d09d30c8a8f207138c39c498a60a64d8274532cc454eb1490a661813314c5399e4e9151868184595646845497133093116578c31c42a48d04d1e4d50a90f705525c3dc8b02692e3998a2061c64593f10b2dccd10b0ef1164dc73907112718f728c75839c858b1a06628a731c8106193a0a7116328538c31dc42cbf40c1e8204c54644494a4f88a89d1aa1460a623e4693a19e428234ab1aa5784e9a611a354438a53dc3908a8ca1141ce3293a1860652344f89d1863d8fa13a214a509f26630c459aa2481ec8d08514a7b84f8c514a45823485274698b204d1ec458852241264284291e22c4f8c30c327414c40ccf18627c47861ab602bc850e4771165591a0428723e8490a3194a5051849294294652244542cc851161ee3e9aa18810e7388b2146183bcc308524a6788f95646849429cc51942751f17e214a50850ca6a83d9122083281348191629d8d2661160b61aa329526285586a9ee33d150d519e699025d810a618af0838f24988c8c339c9d05588712e1c66185d88524c390ca1e40fa5788712639c9d5e417c09356c7d2741864e87397e4294a13355c4cce727622c8918d204e503bc9724640cbf23e4287791e2160fa14c719ce4984b9521943908f88713e5b85f9260bf13e3e9864e82667288f98622c85152c6840cad90b23e61869b1a24c790851c413a7783bcc30ef24c5b8fa2145482c8310f20fa3893e8a8678a99124544dc4d8ef1c619a2a4cf17616e69a661a61a68594e19e9290207b29c2fc5388527440c8b0851032324e91f30c1f42865f88b0329ce538624494a0f729c3888b1331e48f853af230c1dc7d049d1929c98824c579de38d3306994e8f89f9868a823e539020f715e8a8fa2a439354f3)
(br 64
(k 9 18 0xab2aa14e6a84643994e1aa7b851aaa24c679ae1461cc428d52aa1464ec42867a92554f715548cbb0d714a08f39c3f08f3545b8cf0f40f63548591619e92955073232539330698d719e2383bc7d1cd4916d48c19ea482154935cf73cc33c1cc10933c69ada19ebea5e1ae7b86986999e858538bea66494f35249a8a4aaa5684cd312aa534e50cf15547c35425e98a1638c6786b8a31e62b51f11c39c354e31ae1ce16e698d529c67a9e19e5d8798a511f2b4730185470e34ec4ed615d429c39d0955449c8f847c9d9aa84a9a1c647c678f71a64acd55354f1375744dd170d509f13b354a715d39c29ccf0d713e33d0910919e39d4f0f723e20667a2e2b85387991f24c3cc9f1431aa7b88199e22e2aa539ceaf89a176554678424cd14d35434d3119e268b99551a6ba867ada0cf6a4464d31eeaea66c683cc27c27c652dc3cccf33409a679762b47281de9d95613b2ad1f0552345284996e33c29d0334c1a6798334f319e39c33c7b0bb19e4f8ca2b54910708592623e4b88fa7614a8191607b1e6458b715a6681f51f0e70ae53873a12518558a31ee3987390714a5d828ce707b11e5589f524d72240539a62ccd518e2ac4b0eb2dc1ee194a90718ab1549710b14f38c819160c49f04b05a5631ec5b93e1331c64fa926684584788b3341ec650625d825c6a8399ce3dc7797623c2c82247b5245b8c214e3c834c478d516e458858308398ab1262a8a1a363dceb0558f66992e2066380e6929172ac47822c7b27c5b99a0528f6308d52ecd73141762ac3dc518c71524faba12b524f316e0e320e1e49f1de2dc1e4cf4cc0eb1ee49a561ae28d0b2461a648d4710b2dc56847cd30d53dc759270524f7354979ae7987b8399a6558548799a6678428731565d85493e538aa95d10358410a5d8ad0d733d4945d15)
(br 16
(k 9 16 0x13a13904927c7d1ec21c790871c44281c427c790d7214274391ec1169a88da8e38c6990e67842a4610a28c4e8ad04b8f63084f8971c42464e8c51ae3c9860619de42828c428ee14e7788b1ca0551c49f51c1f44f87148c524ad00faae94d29262a8e184918852a4ab07284e5551ae256b495d1848509f10a35d150458c335c4f98a09ba5eaa95715556c4acd7274b7194448bf10a17e2984284b1471521c956109266a399e07d2ad2303590a6187384e96e096268894ac1941e46b1124f814c3c93e13a618e20f62929985389626627d2309399eae859935494262998ab0b34948f853ab65b82a43909f14e2dd1509a3e84e91612e1664e88b13e619e622a524aa93109a5691a02a8ee428c297d08183e9466b8d3574892620652243c8554d413b49440d4326e4c535274116ae9330699128b84ea1230d4d11f2720fa0fa4b87307d15c3b83886b9464384cc5f97617e858ae94d47c7b6044e41ec858c322c5346198e2ba0d75749baf22bab6867a9a1e635d391dc851846144ec8f9070bb494a1827d854ad5d2621166054d16f14b286bcada6294a04292e22cab10e0a315e4384d8a704b22c8507127c5486b89f1e547025d47152558720fa18c548790af27d230d70d72145489f2dc38c3dc718a3a2a2588b04d22a918b7234d5)
(k 8 17 0x8d0650a68ca186798f635c9d0a695e46caa835c59aaa4e82dd553dc8508d2241564289d0730d6359563b8558e624c3190a294bb0ab047186146558d52ec468a51f421424c294852ec3d07d14e0aa0ee2d83b8af1cc3584286b2cc8d03e8ee529e616629424a29c8d2ec33c7993a1764286387a3285b89d1860c721493039926126618850ef2dc6a83293a3e84789d294d70bb0539de7988187d07d1dca5224310bb13a1860ee4e89305f9262aca72144b88709d1945288939412e24c538a31dc554ef0bb1ae4e8c709d2da534e51090e5214a50499764aca90e50619ca428a952461))))))
(br 80
(br 148
(br 132
(k 7 14 0xab95b31d3b2a652c52cab9ae51c66c3dd854dc2769f95717d52c939473bc4dd4f0db50c614a7838cbb196315370c707131c458965286906394a28c591761462be6391a9589b8810a32a6959ae0c347c28c9b8959deb08959763aaba1de1b627c0fa9faae54c30d4325e9591f12f12354c738559029bada1ee4dc778568c29768f877a8e11f2041d53735d51)
(k 9 16 0x15e4f8a909331c1c69a847d71544b70738a51ee598af13e2dd2b0eb0a324c71a7216e15eb68ea23e2dc46c6b8335a958c7ba561a958c6ba7212e79813cb30c712e1ae2796e3a82951f16e25625e49d072361e62dc52a3e2f97618e2ac598939522ec2dc4ad073ac2343499a4f835c5d98e1ee5b85daa2334ef5741ee9386d90731c41ccd10712b3cc4acd51b6578938c71273142946d99a354ef1d60bb2ac5282ccd71072ed5f08397620e5293e14a2ec2343cc9314a66883a4e8f85583d9ae07b2ec691aa77aba15a1ae2b42b4e3334294b31aa15e27c5698e0a535c4f92b1ce152b695d15d54c518d53154f22c41c3142bcbb09717613e3ccaf126669ce3dc29e2a96e20e3352707993e08395e4f9561272bcdb0cd2cc6a89b9072565b8739270bb15e839963e8a88cb15a2946687797630a6613e6d8e70b226631c9f09f2941dea8976b686d94623425619a738d512c5d95e3cc51c50c529764e436c5d8a513a3dd2b1e60964e4798bb2bc1d43e8cd1e651a760f34dca18498658972251f1950c716165479b0e95844879a6e25e958d528c3dc9591b216a79ae0bb3dc2dd470e750c798d713e246778af94f0c716e32c9f0c71a431c610bb15e31c8d14615d654d54ac4e4a785daa228eb084f8bb5245852b41ceb1611e61dea78bca8617655c55c9f41c53d6d18757442d1f49ca70568b69c62a29aa3e5842e64cc979233bc2949aa3ea189393613e2bc5b422d5d3bc14a1de4ed6b5b4a58b747c4eca48a54bc0c2b6a7e17d67539063a7e2dc31d871ae29214a9faee11b1de63aae59c11a7798d57d614ac574176aeac62ae9c8a8b1a052ac2545431614fc4acbba92be8939390d72ed3541cc3))
(br 184
(k 8 13 0x1862869aac61ae31d4f1432c692838d431de53ceb04f98e1de55c8f89990b50cc30c714e5286b8c729e5b8528c30ea2747198a9887594f25e6a87586a8f315a2eca693a1d653c2566391f04b15a988989764e8204eb315a902e98a2628a91b3344bc7593515e2acbb16e13a468d50d522a4f8ad4c48f86aa9ebc9522c629445d25133604454294c51aa38c66a9e30a14f2bc7bb1a3142c2628f72952b0979861c628e2ce97895abe538798af9de48c819863dd7d0e70ef28e3dd7d4cc3dcc50bb1c61aa30cc553440d254c539)
(br 64
(k 7 14 0xdb1344487513a25cbb14e2dc5984784e96e28e2eca309d2b42ec369561765985d99a6b825c4b14649c25ce50892ec27c4d0a6a3e4e99615f24e2ac7393a1346d98e0ab1c6628c7026cc56a426629cc56052b1092ec7988495a5485685392521213a42413a75aa26d89b115334bb17d13a2344499613a6a85d85195635c5687512636c05329cd73544f98e06d19a19a5593e1643a84d97635c35ca731549)
(br 52
(k 9 18 0xd71b60f657827c439ce36c2248b1332ac39d0938c35ca701cc719091749f15a0e70ae2e8492721cca50849c63d88f11b24c23cd709c91646c54c3989335c4e46b95e25e4dc3ad472764ac919331c6849561334e42bc44933634548668af5242c2a392b28625644839889554a4a1210918423c6d2923a8758d73dc53a6e41c2bc7b87ba4647854cd72128d841c8f42c29c849c611b4dc718ef4cd790af0bc91eaa8d707591e13723cd75241ee47a121ae2bc3f04690923c938ab9552923d9353bc9d36cbb0af21229c1ccbb0939b627c23c8b047976728ad22453c2ed1f11e30873856a360a51268d9761ce7185d91ebc84fa2a12b0f657845caf2347393a0af4ac29c938f73cc478d708914e4249f1ca559961270a722e2595e6a855d1714e15648c4acdb42414d2ac52a121c6a78a7152da89c83a847976ae9310f753c27ce307305324c53d2305d1dc7194e1474c44bd490e32462c252a6e84af229204f926a494e1ae15653a7226a3ea2a6382b51f0eb0e32bd4311f42c3cc4ea662620e31e641c638ef25ebc8638ea4ac56ad625638c0ee4ad5f42cdb09d0ef11e27cbb24d49058cbb0930e632d6b2762ea2ea925f43bd231634d51503b9de41c8192707927e75893057a2a6388a82351511723c9395e5d81e4c7176ad814e468be8838771d48f29a578794cc2ec8b4e432ca184d9de35c13a4fd0b1de9588b8999433bc95ab60ee1de5692b0ad35d1f063a3e23e738a69de48ce3424c3)
(k 8 17 0x30c6388598638c5385b9ae988ea274790d70988639ae3aa922c8cd0d717613e6691213a36c578890bb3348d06b82e95e23c46ccd2241d49898e124a51aa13a27c6a8bb15a5487b8bb27e38c2ed2f09fa9a30a9d88d93b5751f0618ba2b6234bb1ca2b4184a50bb1b63a87b9ae2f2534c70d715a1d4368a891a55a6231a95a1219619622e32caf224548d514f152638cd066aa21129290715d4ac1123e92b534989761e64d4c302ac4e8fad48858618f34bc30d510c3077986498ab1ae216534db2753119aa4872853d7924a4c4f704c52f5e4e34e439)))))
(br 84
(br 121
(k 9 14 0x7392f1de2be9293723e5d85b89f11e0e325c9488f9ee5799619e26e658a993f2fc19e458678459762fca50ef1f56b01ed1f4948a95e1aa26e1aa57996125294a9848c8d38cbf0a51c66785784e97626e5f9369986a86a93623c1265792f0c27193710253a621aa04394e1dc4791f2ecaf08b26c5282ac2664794a7b88596e29c2749f09d27c55a665045388b11e17d4c4d508b4a4af32c2aeac8658d22bc5b434a3e15e9284cc9293698821434916494a533d2700d29b91e7b8af07d64caf4949d0f7454948892567b87ba924fc4e903184494a72fc2fc9b92b0ee24c578a72dc45849cf72522b216e738a54dc13a5b8a551c51c7babe2521e44593e252579962661ee1ee5794e22c599aa758718a4830a6e38c95a822de4fc58ce711f2dc9389713f12e3ea6613f11e3085b9129284484485f87d19e4684b89b2ac4988f4cc38c3ea4a5782dc2f29b97e308af0b726e3e82a6bca6629244a3e26e2f28fa4a8d88f84a51f1ce7185999e15e2dc8f85d11f204528cf2242250b22ccd)
(br 93
(br 132
(k 9 16 0x4e847c9521c2e86502ac3992a3084a88b194a509d0bf0ba5546113e3e8438308fa4084995e07b25428e3087d15e5589d8d52341f42893e1aa32c81098a7647c32d3307d2bcb710b1ee3bc931592e6266554af36c2164dcb7857a662c68fab22b2b69470449792529b851c4147c36d195749884487d1712824eaaa73b3a11a09d16e2284111a3e86788d0cf32c6a8ca0821945d0778b22768fa520931cc4588709d2541cc8d0ee4a45108fa764dc5e4232aea3e495472da2e626c54c999235c49b847d7151cb6a620b7145551195046109d06591f1842755326e1deaa8e71535b5312526a48160421c5544bc39d372664c579082262a68ad050d5d5e5191195046108f9aa27c6d8f632c4791f17930a9b893a862864dd55564958ac8cb49412750d852aaa68578ad14d47c9d86795532d310cf2aaa093a1c630a8f95d1852ba5b456a6e1375b541256948d211223431c9308127c27c5f88f08924c5786936c23642c175332245686911a6782256f05105327c348ca234184ab5e46284086935451c7793723e4bc32d2b15e1b623e57a360d21aac08db0a21530ac9591615639c613dc1554dc958678ad184f717d4bd7b0770ef1b639a661c50ef6b438d9d604bc830b0a33c2ad2507711211e3084388933c114815f56f27549)
(k 9 18 0x1163dc4e89f1261ee27417c4e8429193bc449291f43bc3bcc50c51ee8f839d1f26e658c209d136309334c449417c3dd1f1663bd3b10a2dc4eccb12533c8b2942745288906b11247c1eea09253148b0cb1a44bc7791f4cc0d2234db1aa538ac8778cb29454ce711a2dc232108b4a2a6d8a4a523e89b8e71de32d1706502dd1f4cc5309d22a3e82667784ea063dc7399514c628a211a53899af214a14e46a4a9895e0ee0ee2145594a1de3e85293614a1ce438d21291a433c6d85f9ce43847a2e1aa2949b08717e23c39d291122524d84398a45ac60a19ce25650c9b9792b647d031192869190e4c41164945347d21430826c851161ec692949d12b0a71de28695a765cc4d81dca517e6582953b0e750d1f3dc0871a44693a224528a18b32061152b25554116e9b92303d9eea988f2523e82988d1120be3e83e83e90a4f8559071ac2249b1031dc47a662ce2aa9294345c39c77891a0e47c1f42aca5224294c522c10a1ec9d2522b26a94e57a4e292256a08a08a08fa638639494944942fd4149c56cbda2e1ce4ec97865a4a45c499495a417e17e51cab1494bd250e729c3bd170691b64787790724e4c44eca727dab1230aca6e8b891af22a6b78838b711545d4114138c24653a522a616e71a4a077274bc9290a522411a27c498ca14e3d86b11216e3b8448b6c689791754c1dd494ccaf14912939c23c811491a4294cb2567394728617e17c5b4af4dc3087399624c1f4605374ec0d228c309b60d249a9212639c9b0ae8cb2925347d2b240a821962e69d94913b2e655a4a1560ee2fc658469ce21c36c918e7156578b706917c408fa0694bc39cbf0bf32c778931856b0a48e715e286349b610221c479aa2765b87393e5385255b2aa495173dceb))
(br 79
(k 9 17 0x1b45914e1e4428428ad1a447c358cb06929c57432d7915e718fa0b21ee3e8ad0eb26c33caf52414a14a3b87594e2c842838c7b1a42c92e1dc458eb20624e1a4af32c32c348c72947d0852b49d01e4a713a75811a5f9d613a3acc71f415631c5b8fa578a48ad14e14e2c99a8a822909039d291641ec9384d82ad292bc5d1247d09b354124a502c8fa4e98a10923c1ac8b07b0eb23c2b86588d14a3594910a5f8819b60ca4588f194429d65f8af0690d6194c7065065294848af32c9d0ee21222c9b0af13b0534c49d1163348b95a19626c3ac49a2e8a810326c8f1b41949310e274c51442bc32c6b0f710713638cc70848f71c66388b08b2fc6b4a40d6849311292bc5288b33c32c33caf24c1246d85799617e84832c818fa52834834a1231c5783487711612ccb0b422c848c715e14c510af1166a8299312121964599e4e816c7315725e4987704b32c10951c8b0fa1160fa564e30ae12925c6b17411f20e719164cc8b92648caf05590324657a4e1c61c62bd0921636c5192321c17e3e94a628e20b20db1564249498a0e315636caf33c38833438d0907199e22e5595e3acbe885252109962dc5d0cf17e5284e8658cd19e4581163299a33c274c514c2744588d0c51741ea122941dc8514489025c8914a1a44d84e8e33accb2522b4424cf0cb1372248484595a66866a2a13a20619614c9d1494a4538fa23e41d170a54941964e88f1361944a47d14e8498e2920771f409b174558fa16c40c6b0ca63933052a068b87358c39c9d8cb15628e38c4da0621638c47d254c451c7391f19e32c94a4e458124a52742944d9310e31dcf731481)
(k 9 17 0xe31ce32ccd0a718a93819a83a520cb2dc6a8e720653865923206678839c6458628a51e4266658db0c74ecf7033c7b8c252a62045a523153f1aa29439c498a513b2dc57c4a4bf1ce4dccb06935426e7398a7b82dc7d262294793ac1b6448858948d53ac4c4db1c65b89b156075a7647c738f72dcb30a70a514f4247595f1294dcb704c4ab1127b91f14e48c5b95e1662364b8ab1360eb53ca739ccb0598ae08d12e3e8c22624d8428af07d1846b12924c16626c558be21221c55a3e10e5793a29e8a8408408349266a94e6383e9ce4248d12e26c518710d213a212234f70cb26cab0b711a6d82827b89d2523e94a0eb2122bc8d14a448858759c64397e15e2a63bc14c5048b08b114af1412a65f95614a4987b8529de3ac71a5e17e85821c2ac24caf1748b0af4cc174a70871f41741c461294e713b0ef10e2fce736c0e324c2bc87079126a4a12204d531432c23e43843a522144e8439b629c4698e1030c636c438852944597e1960c229cc724c3ac6585299a1b65f85f92923409d12e51c7d2942cc8731c3149339c32c6387311a126348638b321cd504c4289376049d0216b888d554a093a848a08fa0a68fa22c9d29419d1f4eb15d4252912933417e429125b8b2958c082e2aaa3e848af12626228e11a989d61d69390b0858c220444929424cb07788124c4499a069252c088d99a0d243850caf26c12619657a6615e928870cd26d630cd49c2923d89f87195e498a085391f196948892056d0578a724a8189b0cb3dc1024da169881ec47ae2524126988498cb184690858f718438c7b90b524811124a442d41071aea46a12678348bf05398e24c33c38c2189313a28a9e13a2dc348cf1262295e4ec4a432c678811a5270af12621c47849a3622c16e288af224cd07b08119e8189303dc7b144af06593609d1ecaf1a5310af10e6048d36cad))))
(k 9 16 0x1ae23e2bc25c25caf27ccb0858db0ab13e65a4e28c39836ccb25cbf04b11e3bc691ae6d87289f06936c8707b2342164cc4b11f51c918a49b6678998cf1b6408204692acbb0590a232c408519ae5b85b82d87707329c5b8cb2ec3c8978ab2bc5185f829c6d8b61745041563b8f60762e8c20561ec9d2ec394af1a41b633c578e716e5d81ce5d8d265916528558a39ae2dc29c4f8af16e5284382c94a2dc4f8d72fc9502744b1263492309315e46824c48c3d2761d4bb11a5586781ea924085f93e102246204ab32c0c2504692945041cc811962bc948a511a5b95a0bf05b926959461ce4b85b94e29414e7789b0ee0db18440829c658cf1a48b2942944dc652520b6478e327c5243492e5d8584ef06908f0a64692f2ec22d2b12311f38c9f2bc6b819652a160d234cef1c60bb3bc48ce32166795a66828c5d89d2dc254af07714636c6993e0574a31d42108b11f0af5b4754a42ae2949317514a9d849c6d2bc65a8212614c23e5183e95e27cb7144310578ba09702ea3e3bc979762d6958d705d342a384224c28c2ea22c578ba108bb16d184aea820ea1c9560af28c51524c5))))))
(br 80
(br 124
(br 152
(br 97
(k 8 17 0x7787192e538e311e1e64e83989190a7787992e4e4af11f2166b8e704e88f14e39caf12e93835c8f12723e57a0608193a29c4983586a95e33a7a252252b083389310a14e2bd034f45305b8a715e16e4a83a90a4ea5615e24cad1368784e8e32863544b90b12645823c9d1ae39c4b84e84ea5653893057a3e48c4b9c648887848c8193a9e88798a1e69485b8a742c3549aa3e2560ea4e8adac226cef05acd720623d0f12b29c5b83b9de498949ce5187792924642c7185ac9a8b747c8992312b24635c670ec4948f9ce2ae39c5352750c5144f5432c24a50f0b190f13e4884895e12e35c5b8ef2742ac1ec9d2542bc7390a24642c6709f0ce13a9191eb784e88791e25c3b89f16e39c2de6b89f16e39d1f12b21e1dc4d9de499760f243c0ce858bb06738c3bc71a464284293e10a4e89b05d94a4582946723c19c252ab90f1ce4fc750720c219ca50690724e92609d24c48c85354c7)
(br 132
(k 8 18 0xaf16e0932165584e8a390b2ec44ca32dcd705d98a29448ce309f2dcf70b70bb44c2ac718b714a629de39c3142dca313310b21e23cd712e8987b88f48d6f0f72924ed431ce49cbb0a397611e25c4f8a74a4930739762524f8b72a41ee478b727e55809a3d8718ba1d4bb2bcdb0b703d88d0a65d9b6294b30959760b24e83098a5c8498569020399c64689708d1c43c881017c9d27a408a60a319c8b06d09f2b56d08c2dc55827c8116e338a513625c1c6b78612342b41848d2a4102298a50531d49313c2c68f92f24e2ac13e7189329e1c66d91f48c2dc4f87189336c4589e95627a62a26ab8478e306742c5194e6385b84997f31c43c338ad13e548bf8478c25d87195e0a547c6b8e721e7284788f9ca458204ab0d724ca309da3e1b624d0f08fabe2c29d9ee18e28c294bb12e4cd0b10f266294e74f4cb)
(k 9 14 0x15e7b96e21e5d8e70db15e3dc47ce311f39cc508f95e1572bd3713726c4a48f9ee39ccb07b9561361968996e11e26c5297613a488354b72e4611570f625c6d8910770ef2ec47ac253c14f1ecc51522ec6389126c23e6285d8db3dc314e705b97226c19c7531c47c3cd292de24e8585ca862862ec6d9ee6b8a60a32b45782bca358447857a9e09715231c6117627c9b32d2512309393e628a51261c65689d09f0d7354b90a5196598314a915e2cc2ccbb21614a2bc14a6b9ee5c86d93a92848c7b99655c9298e1de13a146629ae1667386286290f354af0cb1b621e36c498ab35c2a4af11f21e739760ce0ce0ce42ca55b455cd531d6b22c3dc40d1f1664fc9389186a9662750f10f4cc5147b89d27e49d0b1371560672ac6d89331c2ac19c4998e6b83ccaf3542bc9e8e6244410db172659332068792b0f349c8f88789d9ce1ce818db2862ae799ae0b93cc6da46143206286879ae4fc99a1613a2ec9114c2dc5784089d1726285990b14640c19cab1b62bcc71dc08531c5d94a244214858a5252274b938ca7)))
(br 192
(br 148
(k 9 15 0x47c47caea921e6928a9a0e0c516e578b31b613e36ccb0b29392bcd50af29448c172a3a3663a9e01268f9861854958c29e2a972172a3ada0bb2fe4e432c61a1e8389188798677822c619763645489d17295a8a42c558e331c5687796625c0c2638850d528c54972274364548a313a62858c599161665bc4e8a929c9997604956346c4d492a66a49572720d2b0838c798db55ca9aca13222c9995657841d492ce56c9292b038c93524ada3e20e4ac929b621e47ce70c71762bcef30d3b18509d17632d1f1b615a53cf314f079a4a3dd4b08709358c4949d55ca2a560f325636cf74dc23e4acc31460aa598bb08b1762bc7b9b6878274f71b224a14e9b91f31c314274b909331c4786c8c743c6a9162ba25647d570c3514bb42cd712528e1de3dc8793b4ac1de958f721643ca5a6e2761ee27c8590f4dc43cef23e0bb295850518bb47c9306d2a55d02e54f16e35d2b12b13b38d1f10f4cd6507788797631c918779c60b71844acbb3dd614e509)
(k 9 18 0x11709f42c7b88ba1e1962ed330990752761ae4ecd92042e89d8a351c618a684fb0a555330e313b3149347c24c5ac154813642e5470611566d8c286c902d08368a78c2be86d8c32752b02752341c17229c6148d790b959435c9d0a50a548cd9063a4671a6e1c635c5d89944c42cc309b8f746d0f0819471669b8f71373651702a50746c176839b20e346c2ed071de8986194f08f1473bd1327422e61a92998b08bb02ec610613dd0f1ded0828e8b88ba663dc919de4e82dd4f18613e6b9b295a8a1331332bc6184ea8a8d81850f42ca7838c9d2169184e90b44c1ae95857895ac2878958af48c53d133643245c82ae4ead66b8498d903b9b2b781a473274c309d53d1f0cb18e28a4c8af10b2e436413c13c839ae45a3e07b58c898ef20e618718264692bc0ee8987b30c5283d97222641c87a8a998a78a2a0e13a8f8d729c30c0ee8f8d92660c32bce344c53a36bca6a29258c5251b1572561b22de8f9861b289858d1351c40d4f4d43bc7ba122be1ee9a8a789f594ad90b23e2c644d4752c2bc52cab94f2ba6b8aa90b2461ee31c77ac284a6e13e364424db0cb2dc2dc5789d0db26c528b91026283bd472ec58cc30479de89a6623609a9868d8db06da365588d8cb1ae40a9229e18a30d6f2742125395715a638558ef1969b8638ab15e3bc28c578c52066b8db16613e4244d46d9561e62ccad94a5d8ad96f0d745c77986b083482a94a2144686193a5ca76928618ad8f7314558399b238c4242ac578a69c658d131ce0ab44cb1a0e99884838d13212998a74dc26689a6a051a6e26e578a93145989b89b95e28ccb18618a2ca7b8b7a7656cab15b2c64cc599472ec14f51c9d8a5314538d91ee4dc8198e9288490f02ccf731d251de41c38d3709b9c689844cc726e6c8b58a751431cad8e30e33bcc348c44c39c4ac839455945bc9292b35cd90c70c518e81892976a385253b28a1b289873a12998a792b12b32cf745d39))
(br 200
(k 9 19 0x12b28653d651131aeaeae24a4154d909188f92715497b32bc824e45d611b411f5e431155b10538ba204369172a44c83680e57113f24ed8893aba2a841152caa7a362555252924d49c8ae893ac20aa9a89984589292b117214c313f25e4acd724e9e858471a7aa180639263a9862aa6acc842a520538e54f47b92918a63849c5991312f58d5d09493e9297605514f3dc5c5330554a5252bd390730b18f74eca7892a7e50d61042aba44c4e5255f4ba96d0e35c4bc8b895d049c31175790821653d0b6a7a0850ea92ac2949b25289e9652aa13922ca691b5749a844d392c62753304e4ab4f48da2e4945f45788b1252754906c9561b29296508f156a48b893a53435c2de3a93a2462bcab11e22649d394f452444d3938c8d89990f2722ea8d93d4d4c3057a7a49c8f9aa4885e45e48508108115d15446855891a0635c93ac20d715446af218b621653d0d52445e5351525c8aa8e32560ea11f256274aa96b2ca3a9262ba5548d0932aa2deb28ba12b45c8dafa0bb4ac35d0b36d490a4a1e3bc8986b8ef45c38d230c749caaac216e16e89897a161ae4cd171c64e46d87b825c731722c65d9ae32c71a5615e31c738559b60ea4e88f0d72e52705d0c70c71ce38c7524c468488958d712cab05d1c65b831c6d2645e42a8912951f4f431c39c47cc30f718e6d83a996298638e71965584acab3bc3dc39d5d2929782e8b704e96e8987b9b61b6a19ae9283145786d98e2dc6d17621e0e63a92b0af5bc2764f4c71271ae518da18631c970932ed650bb18e1761b6b7ada2ae4b81d56d49c550165651763a84d0aa4e893877aae53ca193f58416e09f22443aca2e84f8e22b4a910f30a5f5394a509)
(br 184
(k 9 19 0x6da7a1334f48188792b09ea1e99829cbb0a729e63a46123256658c745d4524645c48cc71b21ee9489e9c653c4f52b5153908b14e9294a1164f40ef1c63dc5da464bc8d8a7a2e1173652b514a55b44f448ca189ea2e4ac32c628e314523e6c8c753ca5028a9194a47c5152922c32d175b4870af062a0623647ca522c5151724ab189e828a9e92529477992488999172720638bb4f51706122c184d95149293616718e0b764c63a3e9e9430a1a7a738578e718ea6839cb5a3e0615b5295249c9171de08f2064e8c723621e21e959ce256778818959ce13a77a2ea28ca891039a6677917494c30a3a5615614e9785384e98650c8b94f43d0b043d4b1452ec5793f2c6958f71e640ca785d92f296574a7a162ba52c2ec5dc8b15d30d5329e29630c52d0b31c27e538c35bc2ac594a68cb30c32d5d29eb1a3e9e89585bc5da5658cc30db53c4ac4acc352c53cb184fc971765756d05d8c252a3e1ee256ab830d572a6878a2a9628ab7861ac608b4f55d0b753d0b4a417613d43c914ac4aca50b328a94a720a19034fc50cdb65418427491156b18478c729440d390a518ea7a4a6b86386c8e316e2ed2b12b30c8d8308c31963bc8ba660d94cd2f0c715627e618b72c622e99899a1e1ae9788ba462460bb22d170cb2466192b25e4cc311330af45c35c458579864cd1f25e5988b86d98e4cd4f4f448c35c77a2e186ce94f0c722e4588b93d4cd39085a5638c30c8794b4f438c21e3bc4baf245d454cc9ca9a03098e528a31522ac4cc18e4589c8c25288f08b2448d9762668586553d0d75949d49513)
(br 176
(br 132
(k 8 19 0x10f25c43cbb14608f30ca389e9862dd0f15627ca4a564e427a89a6e10f22c5789e84ea26938959132ed1709d176928658959869488786c91625c26e16695a1e29649c8b0b325c9d14721e5da166b844c51d2726e1968b9291266b91b2461ae8798e1ae09d25242cb78bb4ad0f10b27e4f51310b49425687a362269394336c35c13e5590b4dc6589cab626e59892aaa2bea2892a9e163495490b321e166939174f449d430ab12615e648b309d2e425c5586129e6586494614543c59976959ee04b93e1ee9f88f1392bd292261ee28e4dcc70c74e44e4af48c4dd1b38c05d9ee9594745c8984acf7494256be8a3a4a9388793f2ae4eca7861a864dc30d274a4ef)
(br 97
(k 8 16 0x52a6a15e126b193f0752753d10b0d72754512b38c10f57448d3f095abe56d274f4aa84984fce324e0934f4bb1541543493a9a843d2b24e46d4309a89d1a4b6a9a10304293ab2a162567189384ea469ea8acc9291130639169e84ea6ac3860d3d1434d56311346d0f0a524629649d2929246c8f22e09d4a4ef1292ca13a294b6a7a9f86384ea7a11e5d8ef0c755471a8a3089e8a306915729427a63ada5150b13d2bc276579253140ea3bc6b98e1ae4b83a93e4989a81c8695141b5290ea2525142d2742466389fa36718f215e17617694b522142bc5291615b29c58cbb31c10f4f4bb51448c639c628d3905b55f15e4fc9c89f1542e89c8d72561ae9388d91e22e24e8393ea28154919356550f12b1d435c06135d3d43c43d2b11321611e878af49c18e23cd745c4a4938afa8a1269d92527212331c8d87311b23c6712950d07294d9)
(k 9 18 0x6b96e234438ab0d71724f8aa0aa5785d8d21ee35c2dc658bb2943dcb909f88f55cc70f3172a7848cf73bc6113f0b3176878b914d0c5166859292729382e52920e24e85a6a10f2ec1763097221e65a4624689843c5da8a4a51b0324610f3654d70f72943bd6322649c2e4558690d70b32266c8c7294674940f727e4b842d272266b8be0959ee5d8819131b62b436cbb35c2eccb43c38c42c5f2261d28798e1232e4294c71361b63ccd722677829455ac649c4f4d50a54e4af5ac2525c89c89a9b20af4e5290639b29294a172b68184b919631d4553c8b02ec3dc9c84f976918ef0c743d4513728643c9594f46ca5030a5610a27a30a465c92924a0b5a6ea28b927ab68b693919242cc721e46c4e4b30798c2628639ca25c254af12b0929ee3bc672865d94a0c72947288111a2142ec9d2e53b07b8db192528529661b640c598bb2bc364b708195e638324a51de31d4507294a0c24e8c71022344297293824d2b20617955ca785ad2b29e4ed0f0f75750b1030973cca192949c4a5390611031a452a4a6b94e28e59444c5ccb786ca965749d93f2726b903089aba43cab93b272658939ee9e88382ed4735c256176899ae15e9d8659ee9e94a2da4fc9d8b1a72a482cc558ef13b2bca50f749c6844fd9535c4fc6385d90b295130bb0bb184cc9721ae27c5ca06928658ab0cb2dc41cbb1661722ec59a062561665c8cb3dc2ecef0939b22dc1566c89e94e24cc70ef2ecd751517)))
(br 148
(k 8 14 0x879869eaba614bc836c6a8ab95d154d713215747c8d95b2560d758d4928661861842cd72b647d5d28e50d275b424e5b42f2638af55d3d2721864ec25d2727a27658cd71ee32d6d42c36c612729e859a4e2767198e09da7a8392516347cbb574a5043d5b2c683830c5da9295861ca4a0eae861a8615d246c48575772fe87a7a087a7a638c30a52ed6d0aba0e5257951412e5286a8a51542688d1022c62a495949214b912b035d7925e43d6312713a25c54aae15a35d4b097ada35c95a8a9e8abafa4e422432d371de0c52251f13726c32c738d70f736c55c5d8d742d3d0ef0bb47ce357509)
(br 156
(k 8 13 0x4dc8995b28638c17611e55a4e58c898e34f428e9393b1c6c2aba081a6e928be96544c29489ac62de294aaa7649dbd02955d15d15631c9eac6524b285a2ba2957d6a4294594879331b261821e9e899a0eae85daca3dd271331335f4b59650b72642ecc344c30c4485dcbdb1214eb5a7a1aeb285953d51c41c41d492566c8598a53dd175142a42fa65a6e186a4892aca2664f54508d12f2464ad452ed2b24630c658db22626e4bce705527c1eeab95e1767795627a0c544d270aba263dd252464dcc712338d09)
(k 9 17 0x2ed6d10f13a364175654ad452ba0f74ac7191f52c2be4ed5d0c755c49c9d08d2e43dd4b063aae71835c89a5ea2a7a09f216918f726c49c8925e0c739464a3625e878e34dc778a18a1a1e24e9b893a6651c31e47a364bd071370bb1b2938a3a660c34cd0f1de1ae55d2f44c2146656d19915410730c4d1270e2235b12e41ca91a8a12748c9196549c5ca1e0c749d5f107294172172459ae2c638cc347c2665c863a4e9784c86491613272a263087288b17224e2e4a72a41574bc87a2613752c51ce30e358ca18afa660c92a5571728f89b8c70d742c738db49d094f411a5c82a87185d88f98e728c22260ea47d5d364a50c3030a6e1342a82a86144c36aba56d454d4063a7a3654b0a5a7aa3abe286615572b617631c898309b214a32451c6d9231d5090a510a23438972ae851d270f34f49b8849ae1ce0c25ca861728999559444d554957910f2da46c24ab795e23699839cc321e3629aac617622e2963549d96322e4ad6d15d08b154489572c643d374f45749da4a6b830d3310f0d72cc43c43c9d1b261a560d743c8ba5e18657c87a36a283946b95610b2ac9d8db1c66381969590f1ccaf0c518e4b814640ada274499792fa568408cb0cb5acb310f16b47c8d8b2a662ca47d3b095afa8b9861652365bc27a4094558c5d12f21e3bc9d16d27a494b28ea236469768483b80e44acc3274610c31aa21c22e46c7b8c24942ac5532451c99214125154ae9224682aa12109154812e549))))))))
(br 116
(br 168
(k 8 14 0x4e8a51ca2bc44c2ad1b10724a48d8904935c27635c42ceb04294a839b694822c550bab889a83e8ef29441ceb0a72bc1f4d70e4bb0a32641351ae5287d2ec295033641662365792908d43cdb15647c234e70bb20643c2249f0a736c4a94a0a547ce532c23e8189510347cd935c758af12515e47c23cd724440c578eb27c29cef0932b415e5388f13e24d1f1ae818db11f11f5c4ef0978d71de3b8ad0e43bd292ec4d4236479b622a4ccef15d0bb36c468871de58d290758d927c9941cc305794f47c878618b342c5b9071230bb26689829cbb5142ec44c929231dc499867788783bd2544c4a5070c34ec2ed4536c46c92881a3e03da366d89f1de4bc40d0f29c13a53a2a42c1164e92f24cd70a2a664a427435d494942dc5da464548d83e929236455073acc9)
(br 176
(k 9 18 0x8d9d64ac818ef13f44c27d1709d2bc46c91a12638b92ac2e89d14e1de5d8b32ac49c8d8f614a43d0b08d8ab08b14e858458d945ca52e42745c90e09d17229cab2162cc8d055a562cc6392627cd70bb0eb11746c9389f0a544c949ae43c81835cab0a72ed0b32c53c49c971d643c27275a2e1d643c9a97641c42c83895a1e44c204a392722684811a9e93a2bd170a74a4d70bb13e13a2eceb212638539de5b82125ba7a2bc4489308b91b35ca713d2cc85845c948a2a1e4e89f12626e49c9486b8af46c9194e13a2cc51a166583949f12727a10b35c93a5245893857a361d69194e24613d43d2b1de27a93a125d9b618e1ca5d863a3616ea78af1292742244f45593a2ec2244e92b26a17687a16252779160af46c31c4f9ae1ae8789a857a3681893a0e18e918939233bca702bc35c9d1a4a9893a1615e42c42d533ad3d13d4e51732418e958ef08da8a58d350ef1469189aa4e4fc244af09c8a326a1ae23cc711b2bca74f4276838b1a5627e2bd2710746d291171272464ac9aa0e13e4ba160ef4ac50d1304fa16948459631153bc848af49c11eafa4620e27a638d746cbb02ea0e27262446d491894d423c9a8726b86b88f12b27c9fa0611345c2568b88995f4d4d75c441d29364c3)
(br 132
(k 8 17 0x3640daae8e50bb42c8d29c6c8bb13e0fa5584230c498990364c704cc55204bb0845d525a10d215205d515651454ec9f96d0abada4ac2a5656841344f452b42ae95529ac482053d6c406d09a24646b42196448429c82ec4ccdb11f31c618d2364364990958aa1de1de5d93a2b4269021ae1ae8786b8879b63ad2b0c717618e878c30ada1e7386d8c335d1b0998c345c39c46c95956638408ab18e5485b9ca8fa7a091976176998d29c8858ef0ce0ce6184e93d35c31c9f0b30e731cd90524aa9024ac5d09a18436c9d02a9023482053d294bb49581)
(br 148
(k 9 15 0x14f266958db0638c31b5450a191f2056d27215a4e40c2a29769a8b189a9de27a6d86c87905d902324551630ef1d6d48b91023e826a9c8812ec4b86b9b21ae3c94aae8428458bb2722bc6c94a1b57d1370c90d736d3d1373bca1adad084d8b915a26a3243ac6d887ae625e2ae574d726c56ada192364b968408456a8aa48558154bb324116428550e2528528fa2343ac6b85b8b33241266d8eb16e324bb0eb27a578578ef12b15e1ce63a3e27a176a2a0e618da25628e7382ac5d2ec27ccb0eb30c234b304b3bc2645692609f3ac15c4fa0e1767790b3242641768790b3241de649861332ec538af19630c3e8551a4db5240bb31cb9045972778cb1b618e16e124bb1b22741b63eaba5d8d913a0faa78524bb49429231c5329c5535c36c2ccd72942ec1b4a713a20e779d640b0211f39c294ef15e18e3bc64a9e1262ec43c6d84fa1645821c599b613a8594e2c630255c9f93a16653ca74944f49586ca3e42cc335c0db46cd721606911a6389f14ea386186198e978619250c348cef3ad71)
(k 9 15 0x5c83e90212b42c204d90e74cc42c99a1e1328f82651f2669a91551417491083a7a4cc2e48f9b21729a8324b92da0a70b4234b90c9244132b691746d3d0b905d245350ae972172aba4a6b8454af192156264648ef2e41f4c30578ef3246189e8ba4885d8af196324324b913d30d6d4ec2cc42c61a3611b30d3313e0c92e52f0931769585d93327a2e5253ada1061a3e324409150ab1869788b8d74f48f9863645d89d22a4881ae40a2a3e86391f17626a4bc46cbb29c9984bcd71ce3bc2ec6ca3e6190f11523e1224593d1d61f4998c33254524ab88a791b21e16b42d3715d2560af45d0f0a7a8ebf90f2de21e6b8af0c953d3b0af5c51b4f40db39d1b0c945c77a6617614e2c65da8e1969986b8eb42c4f44e97230c1862e8739026ca4a09d3249d84e9252664acb918628a6c8638b92d630ca385d8cb24c39499063a0e2ec8586b9966485d8c718673a7a8f818e2566189f1a44b17117430c51c5c91ad08619324cc958b90c72ac4f8d213a9d9a11452e22e85c9324984ac5d9ae3ac154b920440c578b317632c2064eca72164ac31c9d35c22e478af13e759928ab020174ab0579b21129b89ba7a5286c9721863649e8bb31da1084174234950da39418e2e94e2949e82e4af0a731c30c9994913345430d2b24a5d8e51a58102c6618e531c4dce70ef0bb2bcab15d15610a6188f295a128a1c823cc31231154bc2ad2b06944c87855a4a2a64f48b0d71ce43ca52ec294514eb12f35c32d4f29c0c31f44ac8b24a5d8a786da7a5398e1172266183e99639c226a298e6cae215d1270c21de3ea6624e619252ec448c087291241c41d3d29c40c538a49861d68b93545422699845a1e4948b88794529c2665d8a74557132539)))))
(br 132
(br 152
(k 9 18 0x5242681344939432c5d8b7055a563bc2dcc31b6d69491d43ac498cb16321e638cd13d4e424c1d42351f07524e5d96e24e48c719561761d4db3941b627a39c6d98e27a558ea4a8394750a9a7a5146d0920ea1f44d6641846d952c4828c1b44a986049664bb1523322a4cb19ac48be92b15636d4917439495838d47087952498ab24663848ce532c22c498548961de9587792a6287784b0c52ec47ce71ae32c9f09f04d93e628d70629ae5589190f1c621e3bd1324e4acbb0e31ee42c11e27d4744c24d0f0a949cc736c36c31c49c5d9b612a77ad62569189185d09d36c5904b18e48c43c478c51c66d8719ce368bc8950b218e36926618d209313d3ac7b8ef0be93aa498e2e442c958e66389717610b31c71ace13a25e3a9de2a43ac719ca5b857c42d3d4ac729490f624ccb0750e51566395127c32c13c27e8fa7a49cc739c66828ccb11625c4f4a901f93a15649d3d10b29c5498e15114c7184ac9188f154878ea07b2568793a10f44c7ba7a49cbb19a6d90200cec098e4089115e0c7204db4f40b2cc8c31d447c31ca70ef2ec1d447d3d09e98e879c67284b8718a731c5c847ce71de36cbb1844f41dc1dcc71a4408610b0a7a9592a15e6294a1de2be6381541e47513a299b62c26053d16d16e126618db09720430cab19a3683696123430c558af18a32c58cbb1a418e034a8a638da13e43c43d3d36c77af20bb1a44eafa0cb2e6a29020ea1b62b48103a8db31c568638a312e22cc31b56d66436c63838c4d92b12b1de4fcab1743eada1765b8ad0c70bb1ce3d8b71569e82ec5d15a4088d2a529)
(br 208
(br 148
(k 8 18 0x10f20448c8789bac225e43d7313b36c7186390b19635c29d5b31c5da1e1b6af8b991b4bc31ceb4f438c1ae9e9265bc38c7d47c35c7185284dca743c9289eabe638aba3e45aba04da6e38c9391f5749f12504ed2f23e9e8db13eae96610b3244f8235372da5142353d31ca901ae1ae648da1541026394aaea7a544a1b0a163063a164bc61aaeb689f09cb0a27621e0d712d5727c4695f2044e4af58423e3dd6d0a94bc87a8a15709933a2e6599ee2a48d8598a93ad2f09788d3dc5b45b9c60d742d8547c55c9794726e0aa7b89b9c64f832c598973dc2dcd71c63025cc6c98636c52ccd0b72ec2dc9d8c31b65184695287aba9589585b57b32a5f4d6895895aae11a9d94324eb09026644eca584f8d754473b0a2b6332a1a8a1572869c85b4c94aca908912f3ac6d8879c61522641324999208d38d370e319c4dca309921d2b574ef)
(br 64
(k 8 16 0x1d4574d915a27423e658d71632ae6392522e878878cb4ac5d8c91aeae88b8c91ae4781a84d0aa728878c71ae6da7a3bc10f31d5d09f1d62467b90f4ac49c45c196648c742c718db1ae8785dd1711746c8f4f41768ba9a28e77ac20e747c97828cc79de2ccc2a4a23e4955d54418e12b42c3950f32c216959ae2567b85d84ea566dac22567791f1370aea765950f1ce22e4792f23e9ea8a13d16633453a1e08f89e63859a1e27a549170be2a27797609a4f4b9031cd745c8583386ba5614e5d9ee18e7584f47398e32c1dc9e89335c448339c68f86b91e3bcab033a568b8e321e11a1769587747cd91334bc155252ca22438c4d27c1242a43509a27cad08d97635c4f885842cbb166878ef13e9584e8c7494db01cd2f2ac5989f0d913e274bb1d549)
(br 100
(k 8 15 0x584958c23685516d1f55d13a2b647ca916d2c2216959ca1373949788f9debc83a8c71160ea36c8f06229448843c8991f24e6381b6b2a1e15d31d5f1812bc31d2f4acb99ad58431d5d23e2c257849a5e15d35d8145c6d03b8871746d92b13a2442441cc979261ec6d2a40da758cb0f61d632d0b3953d13d23e3bd5106108f18e244750fa11729c4ccef0571de50c9b895a5e27cf705595e628da0369b69e8ad0fa1ee36c1ee558934bc3bc7b1841562e98a5484985d9de36c539ca9c925)
(k 9 16 0x13b08d1ee43d2b08d3bc4ac52a3e1522ea8a276a8897a9a1d449c36c4a9854ac1562dd2b15a5484885b89323636ccc8ea12254a2e0ea0ea6d83a94aae83d87906106131c753953d0628da08b8eb4f55d06d4e4b703e96e728558c55244e4369860ee28c938959ca2be9e9b618e3944949389b9463955d29a9189289c84f98a95825cb74f418e38d6509116e2ed3d13d1c6a688b8bc98ea29520c529a549253bc18a31c38cbb0ea6d92f46c6d857a4a2668b8ef1c618e314668bb47cab0d70c74bc36c9ea1e2568f89589b3bcc31450c52ac096959c632c6392f11730c9f5245d12b16e2ba13a5b88f93d28a6184499a3685749c8da7782ad2b0ab0e722d4705d19a30cef16618e1749f0c31ce3bc4b05d19a31c2a89d0926da9228a0fa1342a8db2ec9c9ca1ce14e638638da5491a08b2247288d03c9ca2a8658fa0f20c432c639ca3a85d2942101855d1b62b444830965112958da0620c21249510b1b630c2c6638d759431d5d1b40a71263098e72a7a18a30c66aa21caa685746d11f2a24a829cc73954505943dd3d2b627a4994713d38c6d31c14e3147189f09f6143a94d31c950598c31b4a315112a594af0410188b6368c53341c6639ca9c855a2e47c24d0b0ab28c8d8eb1c61c66d98e1565682c66395624c7590b1b66b815c8589f174c50412d65986b8e721e1b642d170c53bc256879c606b12d1f0ad0a30c44ac638311c62e84a8822de8d926618b952499))))
(br 192
(br 148
(k 9 16 0x4b94f14f2366b84f4d747c5788f829438c9358cab96f4f4af99235c878e313b47c14c3ac9b11f38d470e31ce1ae8594a52a8e2046489d96e878369d69eaba10f4f53913d1861c6ad81f48139c21e8d9aeb398e1634dc9d81cec2a6e1aeb08e354c18e38d3759c246ae95353c57491a4a4f815a15e64a7a26e20446aba27a9c98e5482989b185152a78a3aba35c32451c15e54d6f2ae6ba363dc1ae53d5314f58c2bd570c516e2ed470d752d0f0718f713c3255714e9da7a6d8a785585da7621e71a6e28e1c69da3e1c61929ba7218656d333bc16f43c30c54d0f55cad9470db2bd6d13e1b62a67b829d0f55c3dcb70c916ea787b854aae578ad8f729e6384f4e31ee56ca794b47c0ab54ca7b0a6baca3bc24c6186b86b9266488d0ef0b743c9b877a8e0f727c6d90f52c52cd6a9e35aaf902b0818e7190b04b8a961c349eea78a59472363dcd717f14f38c9b8a7a161ee6b8a38a93ac9f0b712338c6b85b8d736c4ec9e8409b653cc70c916e5485b8db1964fa1e0f761cb99232be54c234a913e53ca5843a8e8f827ce30e32340e2469261851c55308d28c21c518c930cef5752b)
(k 9 17 0xd928e544e74dc7b88da1643c45c56cef4cc42c1a4e32660d20e32d64088da8e9b9ce1b23149909330c156b5840a8e24c4f86293212661a768f82e8a98668990aa184870ab12636c7701f86705d14cab22c690671323a8618db27415e30d6b1266c838c54cf713e3bcab2052b0a98204bb13215e64a66574ab8a98b926e87875a9e8b812d571172642dc1ae31d175dc31cc308116331cdb0811ee36d3b1b6408d710e24c324b30db26455ca5186a9a1e9585fd170b718e758659b616eab8729ce2caa38b79ae1c639c264739b635c2ec95b121b635cc92bc45c638db11751c6ba9e08132ca38c917631c548d221c57851caf18e299b62dc1a42049d996738a98db35d0f46c2942ccc905998e1665d83d8558d2659ee30c24c528254a52642cc2564c87b254b706396e4085d8c3256348548b32ace31170cb3942ecc318914746cc739c316c486185d9ca1caaeaca292a68b585999218695849a1623673aa62a617249a8e1135ec5ac61a965bc57a2e6ba3e9e9230690db44c534be95b3bc0ab2a51332454cb28315331ee2d630ca9a7a8b8e306198e18a0693dc9e98e2ecdb0c76245c8b596538c152b299287a562561333145353d45d370e3071aa61c695a1e29c2dd3716545c4ac348c93dd234e40ea1841ee4e8d2132bea9204a1d47586929227c598529de30a3acdb16413d31c991b61ae2cc1dcc71de1329594e27436cc51b43ac176879b63bca909e98e29e9d8eb1de36c4e82ec6913d174a913b25647c6d62442c2ad3d1ce4ec35c4ecc75244f44e84ea766d84dcc727c4f4a906385b9b2a78559ae0c71966c93e2ca2466c93d43d2b1472764ccef20525))
(br 176
(k 9 20 0x11e36c7512b06396e0ea6d8664c345c498638931b62e659a569e8ae9252a29d9451b4c282dc528db2ca9589f90f085a565b89f8af2ac0ea9592736d3d39424e4fc57a7a48c7789e85d4ac950912720c71ad2ed3918642c48cc5574a682951718624e6d865a560a531c618639560db23cbb5753d24a14745c87863a360338ad30c930ab17424d474ac09d29c32caf2162ed2b24a6da9215618629c628f72166389592a0af04b35c7b9568b8a38e33bc30c30ca712b3dc30ce327c48c95926156125314cd09594e6389c83da7a578478e314e24c6290b30cdb1b46902cd3d15c4ac57d3d42c3947b063a7aa985d8ef063a7a5b8d723446c92aca0ef495510cb1d635c8ba9a24c364658d727c3dc778958f72165b839485a56b2a8a02a8cd4945d93e4f44784f4c719a368929de5584f863a1611e8b8ef236a487b84b98e18e9387284e9ae5b8cd08b89ea563bc43d271249192519a0d24e9766d9021de0ab38c628b74dc1b29fa7a13d3149b98e09718e0ce4594a1b231c2cc311d454c3493e0ae1466b91a95835c3bc7598a5582984e45d11a24c3e9566384983bd2b276ae871a46618da0d21d413e35c210b71ad1a53909309331c751b46154305d88b5742e8626d83346594a13e1ae1b4b72cc57c27c6d31c27c2ec7515327a27cd736c55c35cb724e4ecef06d18e3bc1a4779b627cab20529023c611b63bc7508707122c551ad0b3272594858db1ee32d2708da5658c7311b1961b6b292e24e9cb329e842c638eb0b33dd3d5746b4ef059a36a889b83e8eb4ac50cdb12b35c4acd69de9489c8b292e0c73129eabaa28da0a99650532b69da5246c6d22e4958509d13e44c8d8b71763ac6586c8cb09f3dc9f8859d6598858a7859a7a7b857d2925675893a265343644ea8a1d615d2531c0da9e8d945c2ac28ca70ea3344e8bb36c22c4a4f7176256539de4089b89390f22e28a859b613742ceb0bb4e42ecef394c9)
(k 9 17 0x1d694861a4a13d624255550950cd2056d2cc4bc4f42dc811323251f0eb48c4bd393942ec658c911b4fc9192912921e48c9f6143646b8e31860c327ccd06193e75838d1f3955d047cab38c6188785d9ee3ac1364f457875ae6648c335cb30619664a8598c339c38c4bcd7395530176599027397d0b330d4909925246c19a91854c531ae87894a162ac14c878a79ae8da4a13b29e8d892a7e42c46d3311b11b4cce71ee9e85d8d70d725c25cb727e1ae57a266d88989b9531762745588993325e40989494166668e318651464a3e1ad25e47d6d28a5f4c484dce35743146d8c9615293bc0d9234590fa07d4bc14a3ea56728308da08d47c9592a1b65484a8ba08b1ca0b44a8c216631c931b44a8638ab122728958e52747512b36c15285985174254958a915d35c5691a9e81752b08d4ec2be5b85489113a6d8c34f45ac4a8db1d5550a889d1b408d1b4c712227a5daba2a52504ba7a244a889d0971b43e83aa4a51429c5b8ae9c618e28c5919a2ec4e847cc739436ca923414e1764f45b84a548ba108394b711aae98e35c30c574c725618e729262a25282dc4936c5744f4958c24a8ae92b2de36821c61394c70c30ba4ba8a0b213d30c2ba6396e2a26d8ab1b525072a7a234b918a1511b4cd0ab0e310b174c318a3345c89584acc712b28cc312e2e4628cd24c29c628af07530c174cd36c45c5952b5f54905387b8db31d3d19a38c2a2335ad4cc574a48aa92a62a724c8594751395ac9189193e2be5b8990b7174c281d41d53d28acc89936c25ebc8adb0a3bca50514ef2566184f98a16e24cb30a705328a6189e98535c30d2b36c2da27e54ca7aca55d93087a7ab79271794e41cc9ca8a16f5949c93d234c7151272668da059594668658ef28a0870f687821cc7164db0ce13931ce70b711f39cbb09594e38c4d836d4525e3e897ada4e439c5327c25e958ef12527cab174a94a591)))))
(br 108
(br 148
(br 99
(k 8 16 0xd733a9589bada216ad8b19c62e62da95a3e2768389da4aae8495075f411f5b55d26aa288f8558c330e16b30c668b957435d854ac5acbe97727630a64a0e19a2e52552452420e4590b14930c41c7d6941d52519d0f74953909c94a1f5850648fa654459252041924288d048cc31e4308812944fc839251d43242dc811f55d5845942c85b4594f416545059614548498751ce5149294f156a48c2a72c881762cc294e34ec24a9d9ce1074ecc361c14a2b666aba2169288395730d631072b63dc38cad9cea78a48e70e753c5c843c8fac6618a615e1253dccd0af39c619560c346c53ce714f15d29e8f9ee18685827ca98c34ac9ca0ea28528af85246743c8f9861868d8ab0f727c1862756f0ab14a2cc6710f296498648c31f50b35d810528c31022352b13d16b09f29ca7a567b811a61a5653ce70cd1868588588b1864d822caf14e30c2943e88f93f30d4538d71)
(k 9 15 0x1c65785d9ce126658738a51922bca71071ce6182f82f8339865282f9762165586190b29e2785595e6b82bcab0af08d2e4629ce12732cc912708d2e4b72a41869f93506ba9e30c65a4a27e1ae10266a6a9b82e85751f4d44d53711f0a1a3e61866a6e9f9c610f1ee9f92726c4fc2169f8c32a6718cb41c32c334739762ac1965291a21620e46841c5b91ab187130c30c3348d26c2346189735c53c9b8990e230caf0629c62c66190b20e2166b8b19962581c66695e324324c30c31365d8f754c2043e838cab16339c618ce0aa5b87905929426a458811c4b94ac9f13709396e7b84bd1b0530a54f497a1e13e4950b35c47c35d3d0530b94f5491610994f49da7e27a33427d614dc64429d6149cf308f93d14c998b9a4a7380ae2163d9922dc4989f35c458992bc116579ae0fa5384389333442cb713e79842c3d992216528b713e6585c9cea7821e25ca29ae858af2a627c9192f324558b90409725b9ee13342cc3066a9e4bc49a7e47ca994f1466b86195e27e3dc9f3cc2ec21e339860fa5c9ce9584086ba9230c22c494810fa264579e616e1025d8c339c324a926c3dc6691f0cd43c43cbb0e730c1724f96e14a264af38cb3))
(br 156
(k 9 21 0x1c63dc4ac27ca73cc29c29c8d39c1ca4696e17244c63aba0e72348b0ea05d52410f2352b24e0ba89a6a57449c7530c4d525073a6e10e638b90890f71dcab45c4ac9a9131355e47281d51708b43d5d24a52839cd70c730c51445cd724e97861a261c6186738d71ee4890f14518e28a8b91e0fa30caf08d05d2a4cd0b9a2622eb0843d6126e534a2a5621e23d251172ba12672a0e0c344c959c65287224644c48c93949026aba958918aea5653b4226a2a52522e0ba0ba9287560410748c878c30a2a568b8e3684a793d0528fa2a261a260ab54525031c3e8cd57427aae9869194f21e2de28a9e865a0e8b828a61aba89854a4ac8872c485287511a1f438c83861a561aea292a0c35154902ad131c6639ca14945ccd08d35c3889510e18448d6311a3386b9ee14a428a30a521e4582ac518855242ac7ba6a6688b82e8a194a9a895a9257830cc715e1862bc951f428a63913117226529cad089a92319a26a87852a4a26e38c7d54445c18627d2b22e2cc0ae528959866392a2560ba4acd70ab44c35cf31253dc71a6a18e44ce5604991171174cc4cd150528584d758d171c61631168ba8a28a7b88aa9e0c735c2956143d2b07184f9eea28af19a9186194f0c343c1c66183e95e639170c312b294478ab0ab16630d2f35c27e639172dd135c4081a4e2bd3732c23c939e612b2929b9ae28a2ccf70c31ae0af2a4f7171152a282a8754d47311322e13e9388ba063dcab0c307293e29261a0e26a1ca83a2630258c3ea060a71ae5589194f2ccf731cc9)
(br 168
(k 8 16 0x1894ec22d1313235c2dce706191309335c30c9926659aa60408c92cd1f0b696697a9216e1ae6194f4fc1868788f9ae48d0308f98627614a71871a4623e859660b723e5d9ca16e898264f714e2dd1b05593d18638c53cd747c978e740d4515309f40c4bc8189b91b18640d3f0b358cd706b9662dc57a9e27e4bc81a2692844c6b94f2bc2ec898659ae24a579161666b91317622c7b9225145289f3242bcb70c926424c39c810d71ee648ab11a1566145d84f88d2bc49916264cd12325e14f32c6b8669ce14a79a3e15e35c5da1e1ae9294e11f44c40c5391314c6b86bac20e740c4f8ce1ce19c19c8d9ae3b88f89f09513e8793f25e718738738d72cc35c770b30732ec3b9c61c64fade22635c9330d35)
(k 9 16 0x19a598469722ec57831d1f22e19a7b82ccf722e5c838d3b1e657842d2515d24a42d2b22a0cd264928a746c17722d2b11b2ccf30a98e609958caf12f2cc4993f45cd72ac14e4cc8b9022641ae1e61f4b91a13348110b51d2503b92b45c8a865a3ea289300aa408b9494a2892a9e29e458a629c8b8639329a93e0499631025d8b335c47c9299a0ba5789e9720469762ac4c8b335c6389a9251326683e9252e426431d4726a57b0208d14e146559ae24a4d4af13b2cc63843840a8a4cc9784091714e9a92533424c1f48126a45c309252e5a105d8cd45c5393329e27a57ae2738578f70af31ca289791f23645c878f30c70c746cf73346043e94532c42c4f91b10b21e1e642d1b22c46c6590b1268b9030fa0ba2640e4850991d44bc54d0b22e3e96619a0ab24440ccd236d0a4a6b99227a13225642c838ba1ce99a7e10746caf0b1a568789988da0e58cc735c4f93b10b166a28ba2960ee41d5f1ce43c8d13b1d52b24c46c20e21695a8a49a5e3423424c8b7a7a8f84c8256c490f604b084acb2a76d08ba9284c91b24abe892892b0247c2342c66b9223342c62c6859034ac73a8a08d1cea290f38d7110f05d16338ca1a3e1a561c8594d07310b1dc8d1711ce99a560614ad1724ad089d89d91f24471843c9107747c71ac63a823e2ea8a13e4687999a1d4994d40cb45c8da563cc2568fa061534ad0f13b0cd2c6b0a4a1162368b8c70d743d3d16109f60507324c3))))
(br 100
(br 148
(br 192
(k 9 15 0x10e8d8b953c579ee0a51668d8a798e6b87ba46166166a78cb04983694e639ae08b294619b611654a1e07b91e1d65789f29e918d72ec658db0b335c6386b91e1365485689b29e4fa161b64d4f30b90578a69d8298a733429c18e59a166b8a9ab64cd0f4dc16628c42cc735c28c54cb311b35c9d8a912327c32d4f3dc524a79530af2a4f347c3347586593e30c48c30c49ab63ac2b6ae8ad9869d8ada9e21630ca712314942ca78619d62988a95714e5598e13e20442c4f8fa6b8668ab063932a7827653c531f455aba19a53811e9d8a635cc336d070f70c71ae8f81eea78be29e334a2a3e16e36d0f0f71b65949995e06b9e6a790f0b58a92667b95e21ea2aee2b82dc4c9ee2bc32c8b14e20e998eb27c57c35d0f07d2bc35c8d9b61ae4f8519163cc27ceb30c18e47c4f92615d176b193312e43c7d09f09331c87916097116126638a9146878a796e0a316e8794e0d75749993e7ba16958b08ad9e62ec618b0a460f648c4e8c32b42651f09309cad66185acc348c9984ccf754c79a5617648c9b0ab41cef)
(k 9 18 0x3347b8eb1851570bb43d6d21621e53d250eb2920fac2a0e26e5594536c27435c890ad1865249299a3ac1d655a0e1253ac9b16d12f5fd4f149514ef09995d09715d5cd1f17f25e47d4f1deb68caa4a153154528eb0fac2842c5da6e176929365982b5511364f42169b94523e0ea758b952435c758da10acc8aeb0a9e85255d2fa6149e87d41c48c9da72638cc82b44d8f727aa491f2cc8110b18e50c8f90727c2bc5249e9d6334a910b15d49c21e5293b4f4a284f50f5245749b9ae292a18a8a4a2ba58c4ed512864f458d4941cdb05b45b4c725e36d491844f88116316328aa493d664266b69522dac29390c70f71392cc54a5e23e5dd1b097a3635d5f0f711f42c8b1772c61ae4586b8b93dd0f0b927d5d4ac5b4495510492921763ac224cd15a41d5107d4e426ca912c0eab68ae86b8ab5b54915112b5746d0eb6144bcaea8a1d6548c22765b4a29492e420eaea4e77b42095aba4f46d0d720e2da7786b841d3f1de9d96324e9a85b4c30cd29c9294f0fa1de5ca921ae53d3f21e5ec8d8478e621e4fd2329e0a742c478d50ae7b98e17630c4fc6199a294a79b619a126758bb08b3dcef5746108b634176b68cd20421e53c1666b94e13e92a6e1ae8388d8f31d629e7b91605321e9b8858caa4a334d705319a35c55a0e6d82bd3b1ae3ac669dea8824c7b89397628c224af4d44d4cd0b90958fa1d44298e3ac518cd0daaea72b0831d450db30c1845394a0a535d2519a19635c4bc9b3ac4f435c3ac6b89b31c610f72a54f0a28c214e92a9221605528c5284295e2ecb309ea163dcc71528f81ccd706d30c428a50459ee1161f41d4a312e1b4d70c70d743ca78f736c30ceb1845783693e1d61021162e87d33429d452a42948789299a515394ac29e3cc2745d936878ad28624a17613930d2512514e4faee3543cd534ac3352f0eb15d54c6194515353d2312b12b5151f3bd71))
(br 156
(k 9 16 0x1d691859a5e574528e50eb22a176928d72760e689aa626e41c8989a9074bc44ccd135454a485da4a5587288992206d48ccd22a4948f1aa5d8610e2214490c25284285d897a6e528aa1f428c759221170e24792b17231ccd0c717633445ca50faa2830c75172184115244429722a88a97d3343e87b87b93345c3dd15515491651035e45e55d13321e455490c71d628a488af4f457445c95a9266863b0a3681f489ad62fa33517266122538459170ef4cc49ca7514a904ed2725e83881a8a28a10a5c89b9ee3bc2649da0e91845d2f4ac2665da2672b4222e29228a9e90f29e998a2a2a0c31d69e9632b691822e7594f54c528778d72ac4f4c719a10f4f43dd155152b09a98645443c8b86a9de9982bd1529ece86a8a5315130a997623c214c71ae1de6684794e92ae215b44c56d2325645c41c49ca729e44c2e52522ea38a392614e29443c538da9e854d173941b42945746d48ca7836a4e12b1274f55d45c335491451172e4e512b24e9a9ee17262ac220e16315e778a71ee2262a4a494543d331330758ea13e49a2a1326287994e27a5948b1ca1535aca79333dd2b0a9a7a20662881a2a0eb4544f4c54ac28a9586927a354a99ee1de41c55411eaa98a454af0cd6147b8899454f53345c30c13d3ad1545c22e9ba662b64cd071de20e4f4a70b5a5627c478ef16b1525153713341cf748d81)
(br 146
(k 7 12 0x2bc3bc839d61aeb194f5449d8a90ef1ae1d61d64795e4f8ef1662a4ab18a23ceb2361de4e9861ae3bd03584ef16627c2bc4e91b2ada14ec30c274af1662ec838999deb1829cd71512cd4f24413a488d22e2276225a10a75442c641d510b0b422053b2eccd040b42184b9)
(br 138
(k 8 14 0x4fcc30813cc32d1747c3cc75a6614e4e8a70855146a92214e408c7035d1b196d8a2e1965d47b93e1173ac174af2a428a638a90f7334758c29589d86398650c8188391f22e8d82e53b05997329cd71d6265370599aa15e1226a94e59429d0b0a727c42c5c8c221e2368f89f0ab122579861ee4ca5615e2768f9370eb41d3368433430c9e9660d729d370c327d5111f11f43c4acaf27614e9b86197313b4f429d370878eb30c24d53216958538c34d43ad4f31c4d42ec638af1ee9584ca6e4f8879074cc42ca78859ee1868789d8578c730d1f04b8af1ac369324ccb310b0b32166b86b93618e4acab042a564f4bb0d727a6186b9631761ae9d93341c236478af1ee27ceb05796627ccb45d81)
(k 9 17 0x15d0c35442166ba8a18e2a62ac31c9aa16146799ae13d35cb9055a062a27999a13d58cc305c976206618c71ee0f613a619ae0ad15d4f4c729e858cb51442c83822d431464ccf715b1122b4ef13d3cd3b47c2165388fac630c36c2ccd706d9ae3ac729531727b87b91f31d45053834a7614f31c1a4db35c31c1a4d730c2bc998c33ad8113b15e1164bceb186488428d70759ca4e8b32e427424cf71963ac29ce51520c71ae759b6a2a7a0c74ec4094f0eb2a435cdb41d1b16b2ba16d27e1aeb1ad65749d82ccb2aba32d4547c58c6055d06baba29d451452c64fcb942c2bca291b2caa789e90b10b35c32c798a2a068f8d09de31458c4fd0b41cc314f11f515330b91a12ca47c3426ba165c54518a09321653a7a216998584a293a342664b69711229e89e8bb594628a28974ccc3177061a7a9d86193d42c62822c6298642cb594f54c4fb0287a562561568f8a91225842ac5c9ee13f266b88c22156d095961185451720e63dc8d8618bb1d6b89221d654a7a1994f44f49122430cc507bae21de99861a3ed882e461089081a3e1de9992f0d742c4acf7184275990612e442c998b30610ba61a7aa286b85da5e3ac85819c73145174c30af3544f9221d6216a2952d0840c9e9ae2bc274c315a264274cb4d452c5fc5cd0f2de2bca78514c347c574c54ec2bc4e85c89e9ae27a618ce9a86591f13643c5789f20e3bd3306ba7a0eb22d0b0910af1cc9d18a9b807e4e9962646285d09d10f3dc55caf4f52b60517)))))
(br 168
(k 0 0 0x0)
(br 92
(br 148
(k 9 17 0x1610628a535c2c209f6855d294c70a51a41f41634d45848f93e35c2c98e529860b26a8f224a07d27c3cc8d18e11a77ac226441c5d88b29426e7793d1661ee22c778e70bb27d2b0ab18627c3cccd14626a3bcbb1270bb43c7b966b08b08838879c63ac4294a63aba165390710c2354a905949e952468550d52143089e94a2643e85e48d0638c252a6a13516430a922059109d04289d164a908d10a1f41a47924aa493d2da584c68549491853102c9aa20e15e71a6a2144d46b90227426a354a91ae30c8b0ab1aa27a8f8c31ce0824f45d8a493a6b9661accd1d62ec19a79926338aa1c49f1a4618b708d2641845d94a0a3334126668bb35c8110a0d730c9d03393e2ac738b7186214528992cc234a94ac0b24588510b1843e830a6a11a5b84e89591eb1a0e3ac6baba4e4a511a11a43c42a926181f50b10e2dc81019c852940ce428d711a1f4c326410b1f44d8aa22c298b1986264388a927c38c1541a54f4ac14d250c22922369a9860ce1849939cc70739c63ac4b8a31760fa5484e5230ab98635c518ab4ac798bb20e13b28a618a91763cd0f22c99829d351320d529c4c87d524af09308d1aa5b8bb12b176528ab1ae7b826a61a924cc256618d75149d3bd81)
(k 9 18 0xaa1860aa5394a9e838c43c3952f1553d0fa0ef29c248af1ee8a8716842ec6389a3141f43cc4d09a9ae04d22c3e9e639c22cc36043cc1864788b1541545915262845ce52c2059154c52942f21645519a2a48d1a448c12322c579d628c5494e0d2628a392321e27ce316e1d6499893540853941c6338a38e3294c70f728c6107290a2bc3940c27186194e4298e9e830a2a3341a4248fa14e468c52640c71e5491351ce18a558d51541843c8fa1aa5481de0ce639869a8a9274354126c093a2c82c94a1ae18ea789f1564cce502689985d89f22c6649718e2a89299a2a4c5028d6b0f35243c90b1525385da668a82464bc85ada1664d5552c253a7a4082bec084209a08d2d6aa90b204550f25389aa4a30c99b3214a2c640b5a4e416320427d251861e4c511a28e26a2bc639552343c8aa9028a89d0c2a48309521392944f933395a10c30d70b329c718793949a87d0c212209a27599234164a909d5241522c9490c26a86389d09a89a98e4e98629431c4e8b20d753ce51aa2a46962531))
(k 8 16 0x234af08795e2dc5681a9029885d8234c7176c089f18a7582ac4f99631436c629d634818e6290b1ee18427c8136c4689589f20e3dcab3341c62e82d9e632c0f321cdb2cc32cab1452ba5b8a78db0672dc558b18759ee04353c989c64f98e15e574938ae9b626cbb1f42bc2ac2accd38c1129b8c536c2344295e4f8e7146659270658c52bc9b0e72cc26a5789b9b639cbb1312dc1e6578b709d2eceb04dccd0e33ccaf16628a5b81566d95e2dc9389b2ec7d0959392dc568bb13630a660438e31745684f9125782b91a24c65839c5d09ca0e24e879312e2274db0e30ef3cc4f8672acc50ab2cc1de53caf1d6274658b328a6a89382ac2ad252bc5d102234bb22c1766d87988d35449c870fa5143dc9f8738429aa1aa5ba560478f66d8b72ec23cf309598e4f9d60da0d218e1a49f36c3e88d334a7))))))))
(br 152
(br 116
(br 98
(k 9 17 0x2bc6907d2a40fa1c4a509d1e430c7c97209339c22c3e956548738ab25e47c8109d10b0d25289325e1362745289333c2e4639ce1725ba1e0932a436c9d55434c738ef20614a6d86d96e14a14a28cdb1332ac2e4b74ad470ab19e13743ca51592e53912c15e36828e4948144c579090ca4e8b9071052a9e4089212a2e45104a95e1b44581b49534c85a9e32c6d8a51562fca08a72124e84e9023488489314122c4243b8931163884590219628c5c45c4314244dca9916a781c4408a60e25f89b49409b20525144539524f8af1e44e4ab0ab1ec2124e96e0f62dc6118627c1e4510b886113e4e8791f42ac274691c40fa26649445956898b314e40811e578710c425c36c9d116494539020a70c47905395e28c952942067c87c9a630c25c9589f204204eb0af39cb9065a1e1026d84cc9339c49442c4ccdb1f44dd4108b424a510b12b40c9c9560ef1568190b13339c7b0498e21f41f48110b102458a727ca919c09f23c5587314e18639c848a71dc39c612544d87c85592a24e858558c24584983e95622c3d8a504b1849d1270fa30e34ca70a5282458758a549413a5b84e9b61a6528e74cc8108b05d0fa1844095618e49826c8127c2bc3e9ce2122887790924a13e23e579160fa7394a5484b8778a72ac40c9f18615e58ce72e4bb06d86229c23c950a90cf5247b05d91e29c778598d333c33c598a739c81023c7312a528b930c51c7386d8cf2045284093a49847d711710db204204a553c538738a549410b23c38ae219423c6d08f5245c9864f85382124f9b639cbb08f2942ec9b0650a523caf06d93e24c5784f94e2949d1a491)
(br 78
(k 9 16 0x1762065f85f9de1722fc499ae09d8b922c5f9ae0bb35d0310f08b15e13e42ca740c4acd7091a067299613e1165c85d94e14e598394188fa244bf0728fa579a6528494d71130539de0ef5252f35c4f9762125789b92f25642c9191f2fc44c819960af40c48cef23e22c40d2512544c1522ecef424c709b91f40c69a66558658d70c21ca0621085781889335c43ccb5c4450eb31c0c4a50d718e24cf90499d648c879130959264ec8990b35c42d1f13b23e26c6b9760ee21e4991311347cd310b23e0e626c72a1e0e517ceb09b31ccb20439422829c858c2494999f2234b913d0cb4cc8f8bb21e18e8989987327647c9fa165496e12628e5782bd130f94cc5f4a6a9213622672996286aba1e21e9788993349c3e444cd310f2ec458cb2a61966ba3e21e32c8f84d95221e63a4611654c1762b4564b312c0ee599022fd490a923ec08599968582665da3e44cab9de678424af2de4ec1f55727e5448a8678679371272ecaf4cc28e9384f94b4949593b0bf1962aa57865a8a17e4993b4cc4a48b099a524ac9da9e87843c849964ec32d3314e9188a93313b48c939d61251134ec27d2b2ec3e8770f65d8790e2244af09d976598a38a734c67849487aae5f84549297653c6789597ea49de08489b43c538b79ae28c2cc958599ae9399608d32c164a52fc4dc0ee40a1e5d86b92685851caf15a17617699a1e24a6b82a64cc8d14a93899a465449e9152fc4f4c740cdb)
(br 92
(k 8 14 0x1350ad2a43e90b44ccf42433c8596e19e9288194e1f2998959ce4089989a99e1ae858a708123e42c679352b4450f91562dc5486988f9564cc8102b88f9a64083498617629ce505791a7c89a08d3e4548309de67b1a1ca1f23946190a102184ad15208510a4994612e24c7d04297e538849331ca5684995230b422944687213312f30c84a560e742d2719e1332068790b29c30c266818a3956538b70c70a715677a7633d23081ad61ce26681851a162ecc310b53c0e65d8931ce30c85a1221634c53d031594cc42d2329d1f4f41de55d2315e5244ad1f12b39c2cc6b8cf0a734c5da1e1a647c30c678d752473a160c321422c7d0a595722c21e7794e494811494cc525630310850a75149990258c5685d89d9a65288d3e4524af04991f514e560529028c9312e31c5b8bb30c43c2bd1313342ccf05ba1e2924fc54a160af11a229de186205030cf18642c6929c29c548cf53d15)
(k 9 18 0x6988b11ea09330b74244d8e72ec8a90230c27c05f2ec8789f22c424d335c1a65b8f22fd0b04cc9b0e723e85839a260612ecd7204424af0e730ccf0409261a624c1ec4097653cdb0930bb204ab046a666782ec45873514468af0db23c33cab30c910c704d96e31c759020309371e4c721646831d3d1a63ac9488a0ab2349129c122268af0930c261829d0f0d342d290c30af21e5d85d9d61267385d8db29c2ac43c919b647cc70db33c40c758db42d3d0272579b65d8538bb34c30c4694f31c34c638c20af36c6399e8a8d210a3e4126188f20933e4711ca0713bc538878cb15e15e6d99e09aa3e6987c92b32d0b4a41de9391f1570a734c998af43c195512ec14543ccf0d342c1ce3bc8f90f08142426c658d24597610b33d4f0ef21699842cab8ef1ce498348730911dcbb0779ce42ccf30c2ac2e81cd0b1a4122478b22523c86d8d3204a74f4a509103922a18434c22a618e7184454cf13731c6905598e33c0e607350467184698e52eca78394bb4cc68509204ad25423c5f8e70e732c0ba29a408f9282c099e1134dc24ceb2dc2fc36c4ccab2ec24c36ca716e17655a8e19639d1f1131b60cb4dd0f1ce6789b8aa97e2ac26ccb42da10cb16e47c42c738559b62dc36c8114a5d85d98e08b42c204c0a122bc8799e11e31c24d0b1ce2dca74f432c1b62cc2bcb733c308859961962bc93102073956144af1025da6628a11e6793718e2dca7454a9))))
(br 124
(br 92
(br 97
(k 8 15 0xe51c41246509b0e627c1cc8f08f0f6458970498f60b71cc43c6b8b719e3d8a2328528490a54240a2848849ae498e24e81e8d32562ec9305d866528459561a651839c478a74f4e501c8ca0ca5b93a10f40c29d1f16e38c77a461890a028c5f88f1146392605f8e64987b22c24c852742742149307728c1de4291623c5fa4624638843c850670e29181950f17e3d88f08e14625c428bb1dc2564982ca1e22c478e6528c20491c4049916288ca23c3d93a23e1246910a10a24c5d8a30d711e2149d05f93a2148b13d12633c4e8e21895a10a10a1c45684d0651453d09310a3083589f0e20671447327491)
(br 132
(k 8 16 0x9f24c11a4996e4ec528af0530c48d09211a27c23c9314411443cb713e548ad0b22460512349319430846838c931332345796e27c4893a06124ca51cc156949ce9e8a2164268912344f42c8ca314244ad06791a38c3293a0cf2746106505f8ca39c612947b1791220ca9e81c82a8450578a29e82b53d1942c86206226826834c4d24c91922468c50918c20c24988d13e29e5b93a3b84589111a15729a144cf0cd234930a91226a831c93156be834c8999e11ab0a8e0ab3dd2308d0ab8cf216498a3a3e45877a764f88f93339c58438c739ca528e213324c0d513c518ca51433d4908b13624ccd6845282a8ad0c22fa6689a11f38ce71990935849d8e70b7554b6a7a0d719eb689f9262c24ed3d2fa39c685454a481)
(br 83
(k 8 20 0xa31ee10a698e56045bd610850878ad1ca39c450d254a7a0429a6948e5134126aa83905a0d411c693144f423ca51791231234cc48d792169e869a7e4283398a16f51c214ad27447c4f43d06927e5bd3d1ca635591795f44fd612922c20d2bca8a4285b93a11e1944294a14f2b29e94927e5d4a289993a46b6216429411e4e8ad1490d313aa2955214690a2a520771645f93a46834d290c73945d8a318a40b020772344f445038c638d2498e716e21e2b4cf214628678568d24e8628598cf4f48104989f0f44f4ad13a394652a4310268d51562da166d88ca9e84f93a4884ed03039a064ed1f0a2a3299899a562063cd250f349c2049f8731ca1266987b14a2750f07327e34d0b09b0f64ac40c8b1e642c42cd30b707b2949d53c2ac204b72162ea9d8408a490a4989d13308557c4dc9d8ce23ca53dc24c2ecd51a60f64e869879aae5b8ab48c61)
(k 9 20 0x44c2bd1f17e4990b15723e5b89f9272ac18a898e321652847c798ef21e2dc9daae20643d3f0a549c3bc42d0f0cf2ae3b95622640cd721e294638b747c55d5f10b5d447c9592927a9f831ca5156102678ab96e93862c887985f8e344c2dc498ab19e1ae33cf347c3bc698bb226878a48a512619e638499ae2dd0b5ec4dc4ad0f2260b735c3cccf18e19e718bb47c40c8797e398878c711f3bc4dc9395e918638ef0c216642c8c99e23247c24d2b2167b89191f38c10b524aba8a2bc42c185494d4b098d4a42f2c89b128a5346455905b8c2245890d30af33c52b1a9e88f8858c71de40c719231a621640cbf5d411e27cd715c47c0ccf32166788f8b321634d5f0aba3ea493a0cd2cc4d89f14a302188490d31a40cc9d0931c43bc8789f15e5498aa784f8511522140621649d23421471149246948a490209f19c3887309d1dc3d98a0a2488194ab0524f733c850972dc5485b93a0e3276b094a308136408d315e5b8408c52ac554a9129234524ad0cf2ae564a493a2283d82a8288ca1492fc6927c918b714a0bb584638bf10333c42cb72aa52461035c5f8d20d233c7b274568850852dc4684a09f524918bb2c62bc33c6b92355d290690ab1c42ec638cf204204b7159294c522d250bb0a334c558204489567385249b0652a4cf03d99e4e86984993a2ac34c8f0519264087392e26c5496e27a52834c679e6244568bb13e928244628b314628e5d84f93a778ab1ee0f755c5796e1573dc234af38c2ec2a45d8af31424c85122234e70971ee698818e7125564c084994715a39d750931ce9e893a9a176ab8878699022064e90b524cf14d33))))
(br 84
(br 132
(k 9 16 0xe626c528e209b1445689f1b41c48b12a05d92a4987b0bf18e388a51840e6294712aa254c50bf244408668a5089926678e628a6d86d9222ac194a54f419422c498e207315eb891a2952904b13e0af19e1e46388a0f229c5d24c22ca53142523986515a2445290218819ea68e626c578b9afa4e8ab97d05c5571841857d08f95636c65adad082ea658bf13a2ec612dac6858d4710b514a7af21435b42b53f2762aea39792fa53ca084da8a948a0aaace8368770c50ba3d88b11a0da1cc3b89509d234458a22ea28e4686215a274810a50a519e8f8bb0879b69d85d92612a6586591f11f2ecaa889a7229e33c958bf43c7309310f2945593611f2ece71858109b05d0e7254529960ab38c6789193e29444c938cf36c32d0b2fc1c667833c8792627ccb2b432cd508d13612926c65a1e5549c88588d2b44f98e18e15e2168f97e2b49d023d3d1795cc2558d5344f43087310229c5b0659ce179184f71de27c6dac60f623c0b63290217e45a521961dc498aaa3e85845861274bb09b1232ac26c4594a2766d8cf0959470ee338c717629c31d0b24c33c4ecdb43c0a22988b08b17e38c3b8e219e38c538c724c9f31469)
(k 9 18 0x22609744cf321617e81879a4e19a26c628cb4ac24c49ca50399de31c6781cd57196a292744cbb07394a33ce508997e42c6792217624432d2b25249cf70cf08f8a248cab2a63542accb1c62dd3d06908f1ec4f98a578b185d95e39415e5d8cf16e9e89395728e204c512718a4da260ab13e10f2048f314cd066a8a19619e578f70cf39cabae294833c9b16e0ad0e2234cf1aa31433c8792313e36c9b8d516e234512bc9d12208f3341ce6289712628ca50670ab10f2dd630a512b2acf710f394cb0559964d85b8e711e5d891185330999e62ac56855a062ec32c9f0659e616e568409760e64f85d8771963085f89f19633c6944c3cc4e9132061361e6389560f608a4e8bb36c23cb709b09b1449f02ecad14c3b91a578518770bf25c4789b0bb1e66593929448a4a10b24438ccf10b33433ccb13617e26cbb1131761ee95927216a094f0ab0bb0e738ca79b616b15e52c85a3e49ccf16e1ce3dc8799612217633caf1366aa7a0ad4f4a285d8bf0af21e6790b5ac2bc5994a19e42ccd10b16d49d414a41969489497e25267a4a04b15728e39c9319e578388578e63d88102ac813cccd0cf26c1dc1dc359e625c2bcbb21e23c4dc358ce11e4094a06219429e578e21025293e62823c5994a2265b85b97e26c6793a4585d849a5210a21e4fc9331c1b446863a7a27a7189e9aa4dcaf2f20af1b4328790339362046931419e4d86386295e498b713e3989d0cf19631c5d8c209621e308ad33427c56808a9e879252468468d218a1e44285d0b6234932bc3283d93a2043108b0db4f42cccf26e3344f4bf244a7))
(br 64
(br 132
(k 8 12 0xb314eb792e5d87631c519960cb29c458ce0ce6985da86166092184528e727a5d8b72542949103394e29219e8f96613629c36cb335c31cd509313629a8f96eb093b073544be877b0225643d49087a764f92314d2928f9764e83092914a0b7234294b35bc295431266681b4b711309328ccf0bb32cab22642c5d8b709f32c5bc3dc9333c09347ccb39ccd0a489d16611e718a497632d6f31c0ce6384e9765386587390b334638a895f11f58cbb22cad)
(k 9 20 0xc51666b83cc9d26c5d4f719640c9e91325252816e4aa2631c40c9b1ee4e85d99a09d44c5d4898bb294c508189b2ec628e749c18a5287b8d711e5586b8bb33c5ba1629231413ab089b35c2dc2dd610773142c2ab976528914941a60d3604c52942544d93aa78c21462aa274c72b40a30638ee2dd2535c2dc9b0d72cc9d039a264a89292212906d9ae4e98e2dc6589387baae5d8912b42dc4949b0c72b448a9e10b244cd14c27426c5d8910ad0a98ab3dc85849a26a887ba5221e6784f8ad19e2ac750551a65d99a16e6a825c9b31410326cb304f9225d84d96e4e8a629418a34ca50cf27413a528e51a626c6696e28c1a6879631ca0ee4e9270cd14a8f84a8cd33c58ce72ec614cc32c5984e97616648819cc71765686787394a55c9398a17613a6385d99606713a638bb2b46784e89b315250c51ee4a46799a0ad47c28e6385d8c513a6b8be15a26c6596e0bb18e5685298a878638529763342cc4e98a7784d89d33d6b06695a32c274c704e94a126668d50e754c2753d0cd33cb30c70a52cc4f89313633c6b8b73154f22c196568bb18e1ee2ecc50bb1aa4e86293704ea062b2718879666382ac9710f31c0f4bb32c32cd30428612ec4e8a393f31c564d310f50d0b29436c6a84ecd534c910c70db0b73cc9d0a313a50c6990343c3cd3712715147cb310f11f40c585271a68583cd1f2061662752b11f4dc16e3689b98a176afa3228a858a1a4ec386388191f27431c69966166878818d342d4f13f09d55d2535ca7))
(br 72
(k 9 19 0x3d8930a711e6185d4cf2342acbf0cf0e330c9b86d86d986478be956c6836c2ecc319ea9824c978bf2ec29ccf2ac47c618a70c348ce34f422614624c5594526e8483ba4a42c6115e0ea10a4ecd315e5388b10b05d1562467194e504999250a74242161ecbf14e309761761cc2bc5f95642c29c8f0a711f2bc778479ce719865287b861861a1627c5594e2825441a5090a08ca9e85385f9563097604d8ba6188b33cd511f40c778f724a4cc84840ccf29c33d6f0530cf23e24c8b52c2bd272cc308ad09f08f14c1ae198479b61844a8479163d86b8a49b68486d94e13b2066d8cf1265184587b19e5697609e92a0b23b9766a849ccf0372ac1261851311940c9388192742d4108b24643c8f847c9f14cb792753c2941468192723e0623291a15639847c3b8c22bc819271d4a715129249d090a4b3a5d4568ab14a0c240c71494bf08f11f2fc678778ab8b3a0633d0f19c19c29247c6910f23e818a31cc0e4328ea538136ac8bf54c47d6f11f5d4a285789a99ebe881a469382fc4f84f9263482d0518ca2b4510671263a84785912a1c8a685daa242cdb0478ca529ae6193a1de126458ac82ac8b1d447c42c568bb14c5faa21660ea45a9ed88558c20b318d4dc4dd516c4133544852ac48d4508f2162fc6129c4cc5bca98ea09f09333d1f17e2a6778819cea89450bf15623c538c2618a290b504cd)
(k 9 17 0x6344cc5990916e3982bc53aa24782098e18e3085b98926a5845798d4a44945382bc8f88f94e6b96e1362cc1b65794e26655c5796e15e36c2bc499668499e09b33c498af13e1365b98e19e31c6b8958b30b331c9312e0e625c2cc930859264796e1de49c5b9360c2062818850348c22dc73099a1e9194e0a612c9584a8ea14e1ccf32bc06523c751191447183994e4f9864e824c9d09509d24c274cf2bc274b3036c9d1ec2e8930ea5382bc1cc93274b731432c5accf0578c71ec4948d0750f72348b36c31c9f067057a4a4cc6789d144b708d0971165b89d13e8486d8cf0e31b66386393e0ea6686696e274a705f49d43c42cc70db35c48d1f06738c73843c8fa4624e8594e10a678718a88b7a3e9186da5223e38c4b27c9a83d8578e30e347c47d0b1445396e6195a063ab21a67194324a3144986385783a98e9b8c51a605b4a4cd0c742c5b8ce38c698cd1ce24c1d8b70ae428328c71c65994e208214e303524c1167188f89331c4a47194e18e858823142149d30c4a4274c342419434ca713a38c1c64689714622c4d88592663863865a5229c18e42a1613f394e313a6184e98a30832c6b85150b214669271ca10a578499a62524f8a893d2342149d29c18e858858b31ce35c6587724c4a4c507290a2bce303996629c9d30c1c69e8539434a429c7503b9962b8a18cb3140ee6289f15e31c2cccb24c8b0c4a5)))))
(br 92
(br 64
(br 153
(k 8 16 0x4642b266a7e2122da94a562dc538a338c5d89b2521ce8492b2327787b85999a28c5d88f90f4ac27c47ccf1aa39c949dea48668628cf524518bb40c28c598628b313e4a4519ce1ee13e314e72ac5545696e1aa5d8424ef0ce2ea5653f0229de2b4348851e42ccf70bea524942b51518aa48ac87940ccf2a4294a98d511f2921766796669862838cc50791ee6788fa7a1c681847cc50ef49c29d2b39ca90e71c65186a9d61ce3bc6797614e25643c5d96669b3214e43ce5)
(br 132
(k 7 12 0x1530ef15a5b8e513b27c2ac6790b2561de4ac4ac7294d2dc1c6a488fa1648ccf6846a8c22921663bd8d39c24d6d4bcef0cf5246a823923395a12d2134292d09ce1c8528638939ce11a5b8ae2ac55c31c5da3e67867873ad211a5b8a557d3d0b4a3e23e5b457067b025a55713d4ec59c5b4b48ae684e70575845a4d09610ef60495abe15639cc094539529)
(k 9 18 0xf22567b8e510f3cccf24e3dc919031d6314a918e34c21e718ab94b24e7984f8ab40c759234dc1dc11a458878f63ac958e713e3c87986b99e2ac5b8759ce27c6b2cc34c4ec69a5631c3ad3f13f39c48c50cad94b2c27984590f1ec56a068584989e9aa39ca30cf0ab90f0879eebea9219ea982b58118138cbea6a21eb487190f15a3cd3f09fa76b0a522d20e681b1a2920ab2a439c1dd492cc63ae6276b0827c7714a23e55a0627e1e6a4822c9f40c9b09f0ce2ec8795709718e26c22a9213e2a45289b1569f8679227198a928638b721635c31d3f0d71233bc558638d715a42cb747c47c24d0b1c62ec38c48d0b294314d543c152878d717612e0d6879e617685871a0611f5cc3cd7b49c40d1910f48ccf0598c7152244c5025cb313662b1a21e28c558d716e23e63a521561ccbb0cf48d250e31d608b26e394f318e2ec7588792f38d8f11f13743c730c540c19c69847cef0ef4bc679375ec238818ef1aa39c75a7e19e938678e65983cc5d9664ac8793748c1a6428a495a15a8f8a301e4a933c959e623e6a8b710324c0e6959ce8594eb5831c678f70e319ea4a5211e1c64f863a5228c146949ee3e8518a2a52498a48338fa16614c910c219e5498a19e2d233c2aeac969206c595f4f43944d29223e23e7b86351f33c9d833cf316e49855c51ccf60443d7d5252904989f0f23dc3389728e678c70671e65b8d73148b0f31d628c818c715927e9b8554c54ac33c9ba6a26e455491a613e31c428a90cf0a531c4f8f216e69839d2f3dc43ca32cc27e278790454d54acd308aa928185992b3dc34ca342c4dce529d4f)))
(br 114
(k 9 16 0x18623c10a5b93a27c159274b71862ac1c8fa1ce5643929c564c30c617c29c790ca04eb421c8fa49824ce70a59260c6429862ad2908524603c93a2b84e8f63dc47ce309b4ccb70a7342558274c308504739da10f62a493030c9306b22c9d0e7215291841860eb21e10a638d730c5793313318673926948e20bf1a64982749f08f92673a6622c35c4784298e43cac91e2fc49c2fd2322c6b93a27248cbb077a4624c7393610f08e4e92e0974a43c9331760d740c24c672749f30c1ee24d3312330cab1a44cc739091291c621e31c7788e23e9190f24e458bf12927c9d0ef09627cac9231c63c8388918931e48f08f93a13a7187389f1343b838c771949130c1860f23086191e4e87703093a4596e045b02a286112228c3cc4cc719863dc2fc23c3d98e308af0c349c24e618f715e5d86184997e8193a3e8a207d11e4249d08193a11e349160b21760c724c8513e3489e8f227a47838c930c32664e8fa4240e42c94e1889783d87d15c15c850791451f442abe4cd29024d454a421e7182fd1f23238c9493a069126bc89d89d4a49c82b93338d3d30c0ef24d29424710b71261c64257508538c698bf1ae39c930770c712e38849a9a618ae0d722c40c2391f07917e919864e8738458ae1ce849763dc07d38c8792622c6b8ba9a6a78ba85705b272618429ce1eca70878478771167798629e4f4949a61de5d8619e639c7b83b8931ce53abe10a1792144e97e2da69869a9a0a7214498e72ed33184a5)
(br 84
(br 40
(k 7 16 0x9282bc3b91a08d1944e91624413a458af2063d99e39c19e3bc7ba7a6a88194a08b33c528c211f11f42c8b12515e4ac9d93a5b819ca799e1292344e96e3dc930cf11a598bb0cf2bc0e4a38c539c2ec6287b27c518478f32741ec9b14c0eb2344ec73a7e2992b2dc39c9108f16e26c610b710f1de55c7b8309ce2dccf0e70e733cc524c23ca54cc0cf4f43bc31d454a4a491a244308c50bf05933c9d028c478c24988d29509)
(k 9 18 0x819492560cf5e42148d16e274a708d1f43bc5692b424678e71764988d0cf27c4fcab09d2fc918578bb18a2ac4f8bf048d570f66793a458478c51152344585293a3e828e7199e22c3ac24ce3354354bb0c509333cf30678f324c524d513a4d47b0cf0933149189d27ca705f93a14a62a4a348bc93d13a1aa428790ab13e24c24c9d10317e2ac9f90a3483cd4f08d2fc2fc0b26791a9e8d514f2948b0e71332ac5b89f042a664989d11417522a678468d61c62fc9d0cf2c65da660862061a4aa87b2754f1f40ce468274f311a4f843c8d24c23e7788f93b2742753f2dc47ce709f91a12642949354a704699e0b23cc3d93a0c7274a505308a4fa4aac82947d14e27c498678d514a328524b68459565147d126067354958bb1e61c667838d332ac850f42947911a0a70ae2bc5b53321277846a56c681f51f13511e0f6539ce11a4f89d05b19e4585b88b09291a6790a11e0ce4f87b07194a458d214a424999260f6214d51652905293a2ac21e4aca525c4980f6678c724c5582d88592652a5218a13a07b114ad0fa0ce5299e13614a3d97e13624c539ce11e3cc3389709b3141241e94a558d2354611330853546289d0fa494085a06678ab18a12e3e8bf4cc19e4ea4a0194c533c4993e2fc24cd5156458d22b25286a8a526ad084e85fa4624c48c5784f8d21c6424998349e64988f86942ccf09f2560f31141a473a561e95613e0ca2b4930b419e8f93b24a24c126a2a12528214629166aa523889e8678d504584294e469251943887d5643543918a18491))
(br 154
(k 9 15 0x33c498568c216e33c9d1563129e835cf31a431c42cd721e1de34c818189ae4e83099e5284fc79a3e49c15e5b8a519e87867a1694833cc719a34c2bc6792e2520c4698690bca2a4a44a5891e42dc528c2498528d30e333c33cf3181181206528cf11f2dcbf1815549d1152449f95747ca393d0971a640c30a1e24443c8f8a49ae2fc9d12338c11f51447d033cca38d733c2742066793e24c468ba96e0ae52a1645a9e0c22441a68f849c9f3cc47c6b86ba065293a2060e440c578245591dc5f93a678818c70730fa4f8a49162ac33c97067916309c613a2943485a4a5184bb0bf0c71ae2fc274cf22c17e4e87999e38c27cbb2345586390f25c60439c792cd294944f4568ab08b0f20f6668819a631c22caf2342524594a28c08a27c7907b294294692741e42286915a294930528f62161ec6791604a348ab0a524c2ac1a431c7b1a62dca51463e8c20ab19c5691529219eac9225382f24f49491624ca513e0672946908b2b447c1f4a507d40c22c970d2031164568338a50d24592608b1841c8691ec9d07b09d1248d038c8f93e157164930f611a5982ba064e8349592522b4c70ab894a7612e8f9272064e86122c7109716622c25c4593d11a8783887727c3ac639c608784fa3eb49611ce94a5612627c458d20c2aa85187793a14e4689f5242343495a3c8c489f0adabeac949244c3)
(k 9 17 0x49c4f49297529411a5d8a34cd030b713e30c4ccbb1aa8f89e8a539c10a4e839c48d1f30cc70d31760e61864789999e24c9d40c1868f848c9d40c8b0730fa2b4338c70f622c9f1a411f20646a7a27413d2cc8d15940c3924422a3e828c5b8fa27d1f09f2b413447c9122a468a511527e24e08f30c928e60ce23c3586922c0ca5b8fa29a5653347c9d08d122738998998f21463e8998518fa14a478998e64e82d64e8ae4584ea4a818a204289d1ec30c5391a0a723cf30c42742cc8d0c318c910911764947795611535447ccf038d752fa67a0609129c779252525584acab19e45845440c392348598ea3828828c5122a1ec912522b442c8d0f21764e93e11621443d5910f12f40c2898e5d89140c4ea062cd5933c31c71a8e19e7988a90f23e778f609d2b29f848a5e3181e4c312e244e707790a1a410a349162ccab0a308b1564ac7d1226a81f4d50488a622c4e92514419c2ec9d24a2b4690f205124422a4a44e8621aa454911f4274274491a440c348f2ac93e1590ab4544948ab42156a38d2855a8a9486220635c9d03ea2a4891a258454578fa598771a13bc638722b44e85689d0b24685d4aa91a3c814e8a90a30c3c83398a22c22c2b4c3274690318d21dc2748b18e308638ef022cef29c63a8a0d20c32144e9de31c6108d13a4f8c09662b40c2348ad5f5291151890baa2aac88b2124692223e0ee2064f85d8719de3ad571ce2cc4ac3086513a6398613b21e4ac7d13a4a48a97d53c21e9483089d14619d1f03da3e6791628e3bc28c949ce3dc33cb34cc5124d49)))))
(br 84
(br 132
(br 98
(k 8 12 0x1767589121e21e718f70488713dc9f08793f1de4984989121eab8116939962449f10b21ea489592309f43c7ba766d84989ca2642c8788f19624c3e8d252ce31b642c658e211624d4904d8f612636c298e61dc5127c1a46a92267863a560d26d8ef5d4ca895b1a5e4be854ce30b30a34ad751962ea6d8458cb5f449ae21296053d29417e4587d0a4a3e42c4bca39ee22649cdb19c5f49ea720fa0d2174918db1c49f038d6d47ca389395e4ec5f5492ecab)
(br 148
(k 8 14 0x678c70c716443c95996a283d05927c72831c95a8a5698d0cb1c642c77885aa624e42cdb0879ce14b38c778bb47c85859d0b2466d8b390f32d455e427e52ca78ad39c39ca789999e5787b90f32c18e4991f0bb2042164e9960c21c4a5063ae60db19e8799618e32ccf19653c53a1e7388592318932671a3e3491a739c621e478659161b642c6b0cb1b621e7394e196294930933ac315144ad8d0e309f13343c6795315a578999761530db2fcaf1a443c8f99692ae219610b266a29ce63457a8213e1ce2bcab0bf25624cdb16616336c75849a5648c24cab31c4acd505150f36c2ac7b8db4ac4999624624636c6593e18e2cc9183d89f36d0f33c2041f46d91615636c8f12615636c36ce709b24c652ec2661a4cf2b56d)
(br 158
(k 7 12 0xe32cc478a70c724c23c599026d8a50e718e558558e732c0db39d4114a5f8288a510224454caf33c2ac47c878a223e54c6d9022a6858638ab0ef36ca387796e898a9a56226a0b021962ec59c7793f14e7388992721e11a2da4087b11e639b61ce16b44c9990b1b658cab14a5f8a59530e34cc5d89fa1624e6d84984d95e32d1333c69)
(k 9 17 0x1de0bb19e6d8529de14d2ec950e711f15639cef1b60db0caa684b21e5791a2b4254514cf39436c6391f0953bc930c424c7385cc690fa5d94f1ca0d256aa60bf10b11e678718510e333c931aa2ad1f06d8d292a92036d711f4c71361aa43cb310f0ee08a4f89594149c43ccf32c2dcaa9ca0fa5d8758cf0f25684b1ec36c7315e2dc5281ec1cccf1948d07b32c33c810398ca4984086526c17e0e8b70bf1948b0db16e4a8a208d12618e3d9aa07d38cbf03b92649c7292332c08a3283d89314e126568d211f38c89a8e28e3e872a46234cf07d0a795e3d87292b32c1ec8d08d19e499b60298ae4b82d8f6196458878e624c3b86d0f20b24684984a95e2896e208558348ab02d204c70ab2fc0b223eb898e2fca506dae22166382986d9962cd55354196a6827c690a21b63d84592605252ae22045354133c71274244b88e528a5f43bcb88e5024c953556d12f5f45047393b36d9d1735343bc3556d089865a3e35571534394a689d9b6bd8638f72da95895afac082c6baa5623ea294d42c4ac558b68679c642c7394547d490e710b1ce1b667ade1b61ca5b8e738c39c6d9560e32ec39cbf3bc2ec47cbf19695856aa6c687288f88f926a48db05d1492ac63838d4919a28a6791a1966d83e88d2dc194ce94a355710ef176354a98e533ac48878bb09331ca98468bb5245105d8ab17423c55822cab0db23c4d9761de54c6d9c63e81f48f1362344998e07703a5d85597e4a823e7199e48c4995a34af204697e3493b07190b2fc5b8f747c4ac9d9b615a4981dcbb35462452455ca491f19c2c84991f4ac58ca28879265dae216e0f65daaa16e5698e14d36c36c4b17111f534aa9ca5041ca5289319e5d88fa922922dcad0a512615f17cb71b62ac2acbf4accb27461))))
(br 140
(br 83
(k 7 12 0x31c9f8ef15e26649c1eccb13f40c9d899857a064fc959ce6d8116799361e626c7d19a244cf1e657a566a92b32c3ccc539c30863936334488778e71e6978758c51224092612331c5d8408bf3ac6684dc81314159315372443549d27c25627e27d5926e13e9486a902758409451f4b7)
(k 9 17 0xcf0813143dc36cc509d5bd7509d18a30867a8a16e07b40ccf45447d290628db16e18abaa2a1b6274628cd18e1e6314e716e718ba8c5103274294af33c1b68a88a863aae1b6819c609140c5799e35827eba98a18aab8798db33a8a9ee13a28a8a9762e224eb699d12b515290db1de176818638638819c6338339261ce19c5b8a52ed6305698e2fc9593a24e07b2ec6da06728ba98124e302959ee4fc14a5f8f71aa16319c5698e25665858d452ed9d08107b1ee6d86d89b2942fc3dce712b31c678912ac40c738ab9ee5d84d89711e6585d8cf196498d230a821c63bc8f84f4e724c2dcbf07b2062a640c6b1aa27a7399e27647c5798a0778c23dc4f5272ec4989e90326e6789e91325627c679c64fc3bc49cf313f3dd2912b27e62a8216e14332c4a4f32464fc8189f33c19e948cb1aa498798d50f3276a989313e4a4c553c13e6289596e1132dcbf0692a626c4f99e1d66a93a4588f89f09d1c65f8359b609f32cb709d3541d66592617e08f36c39cd52bc1ecb710227c3bc738e626cbb0af073966498810cb0f724c9b33c0d6718bb24439c4f85689f4a46799a13f2ac11e739260bb39c811aa1e66783d8719220db2444d9024f98a1ce1ec4f99e294454690e711533c811373dc4ed290519ee1366783495e0ba668175150d25f85793b4a4e310c314122558690f7294bf1ac5b88a84a56d58cbb0b30f70528d25f85288133d751752dc5d93a3e82dc67a820b7504244f73342066798a0c53dd530cb0912ac5b8674e51ecbf01b64798a2dc5f94a15a66862922738759aa0a52fc3dccf0cf17e14a738912ac2fc970a51564d84791f24c6914107d18d1ece50bf19e4e8d50e539cbb18533))
(br 87
(k 9 17 0xf256869013a7b8e71ec5b84286d0f249a662345303da662663c8d624e0d63485d8678679531ca3d8b74cc1b4459260ad22c5f91a298ca50436c6781ecad2343c83cc651c642843cdb16e478568f321e458c54942dc5589308f17e2cc8b0bf0ab1264790a21e19e9285d9252fc5b4be84fa4a0a659a6613b3cc6d8d529c6502e8e614a4786788b0933cc793140c64784795617e3d86b14e33c58c1e8ab0b714e7992722c4d42eca98cf4949f0f314f33c7292b27449414ccf17124a718a72347d0c411a7182ba4e1e8ae3e8bf0ab3145682950f1ac58cbb22c4e84bc919762b46d93f07d3cc5a4b18b8a4687a4a1664980e62ec8d0bf1663d85b8d511a4949d14a16649ae208794a3eada1e64ac7195699827467923126355331232ac33c6d93d24a3554f1164d82947d5043cc24c234f30999e63d99e10a1ec4e86d11a6a849c7b36ca71040fa0852fcf32ac2acc718a1567388b12523e2b48792333c274459aa0e705d2467198a06b38c6d99e1c633c9b1330fa4d4a09964f86780f4c522ca08c724c0f69a92529471)
(k 9 16 0x5d8409e631c568c51ca6d8bb0c72041ecd502ec5d15a17e3da1e17e3dc568c71768588788597638c116409e64299ea484e8f718e33c24a48cf718e33c628d25588785390b31c5989997649829e85867a1ea492324e1021e6558933dc19c3cc49d0b14f3dcad17e147494459331268786396307122c9f36c42c4cd0f4ac1264cd0f394cb08592b0db3dc42c671caa085d8e527e538a7a1e18a1768791673843c798bb47c18e9299624c4fc7b89d19e079b6a9a84fd0f176b4865b8a9287990f2e233da509da4aca87187190b32c31ccf266a2865ada3e88587b90b1f54108798a2ae1c66586591a53ca090b33c21e42c4098a4b86291f0c532c314cf27c1e6658bb21606b32d3d07d4acb722ca509f1e608fa4e7995714f10b61c1de9190b52c9f14b4ac8b0e314f39c49a1e21e2dc4988f9460478f2999ce22c4d46da4e07938c4990b31d63099a1e1331cc458b715a738188f315622d5708b08d39d3b0e71562b433cf352429eb48b4a4a5b51f4fc29c29e53845af273873a66494a085682350f24d490f31494951f02c8799335c48d0591f4234ab1020fa1e8ad32cf733413a5b8c71961de22a7b87b94e16e93893a665d85b8f21c64953f05b91e29e7b8478a726c4f8ab97e13e24a5fa7e798799271452be4dc93a16458a2839c79091aae7b94e5042753327e22d2b0bf394eb))))
(k 8 16 0x8fa5639ca49762a25788589513e176a497e4793e35cab92729229cdb0a723e23e5f8932ac4cc6d8bf33c36c9d91f11f1260e6a599e49cb30bb0bb36c6795e4e84e92309d2926d871a3e39c26c59926618728310e52bc29c5197614e2cc33c2c2939de1c6878e739442c42d51254c309ea3e14e5d89315e6987287195e13ab88b8aea062a897e528698a50499ca524bf072a4638c21e6b8a724c52986102394e709e89d0c2729491026795a15706730c499c623c1eca389f0cf24d491710f713e13ea4a566a87185c44994629c5249f0c4db09315e36c2926a8af27c29c49ca315e0d2779860a249c24cdb2cc6d09593e256918aa9490f614eab9b64a823e1884a95e55d71294c5)))))
(br 160
(br 116
(br 64
(k 9 17 0x10e5689f09f36473833c42895364568678679165289335c11334c584d344d171361a644d073646d8ef1d60eb34c931ce27639c29414a4591334cd91261cc56833c97a9625e27ceb073424ab867a7e0b639d27274d72dc24e12e1ae52a2e2f85b91e39c08d9b64e9ae16e7288b33c42c5590327c33ca304a4d72940be4e89709d27d092cc1564e84e96e4a83e8678b724e728e705b8be9589389d1b240c7593e549960612b494856a7a2544c84f4738be2129788999e1292acd70ad27c9d11320641c27cd7364c706b88f047aca348c226c43867a120ef24c525091cc458598758fa13e8484f90744c2ccd713609f09f39c9709f16c4bcab17c35c0ee6ba3618e4dc92a2632c5989b0cb49ccf2742743e52f19e27c7791236449c2266790319636c778e71f419644c4f8b639c9b0ab1ca75893893a161969586784d9ce8d8a293324e77a125484482246963405f2ad2f1270e74249f0972266793a3649509f1963bc0ce34c9f0cb2a436d2912933c10727d2b15f40cd90728be1ae818cf2744a4ef1f41134dd5f0cf39c838949de19e2be738739de4488993e4594a5d832c6986594a24d130658ef19c32cb70ef196528658ef49c4da560b71de9589594a2ac549d611612732d130e60cb44cc708b226528d305994a31c399134ec9f07393644c44d071de24e528838c707d39c2952711e26677a7612f274eb2ecc5)
(br 48
(k 8 16 0x45c1dcc711e26a5f95618672818e36ccf05b30c690db18612e498e719e8588491202ace52264789b109254524cf09b30c3bc23c2f9ae1ae5f86d99e15673926349765686c8328ad17615a72a8a4242a88d12a1f4b70990871f236cbf1961454bc9e90b35c9990310b3e43ace51651ca8497e32cab035c5f14708724a6d97e23c36c7b05f9b67c82fcdb24c6903490e1ec9789592673976063a124c835c72932a287d12a5b8a39091171266b89b90b22e1968994f24e514849b62dccf27406936c8718628c4243391309d8bb36c9d0961f2449561b25b82fd2b0a48954ad090d24c98a0206858819761b26790e2dc65a8a5b5270cb16e1b263832c6733c5686d86390e10724ccf1363bc3e976898394cb18e06da8a4e87d2ec628ab3ac10b09d45ccb2dc7788599e14532c8d865a5624c5d9b60bf25e49cbb11b42c2eccf28e2b4e7424a9)
(br 40
(k 9 18 0x23d3d236498678924e469082112a28a291614554499028c69a1625e2524f83e97e0d277976ae8a89762fc698af13e2a24e48b0458458e65d892448994d41125d92a13d2ece50d315e0d354445ce50479ca5784f916618948e732c4e4848399125d92608b09f1b65d8952246981169a89aa2e4495e15d2ec6912927a7299e5288485d94a04d97627c2a23e90928d5d12a448518848e64c98a0598e517535c650729463e832a924d42bc9a8ba4c85b85b9ae40c8d0e521430c1ae2dd2b12b2bc4dcbb22c25249d0b22e4d49f0618429162c9352cc41c8d89585da0e859ca14530c30c4f87291e6b85d9a632d03294d902991213e394498c51760cf45c5f84f98a1125d85a19e3649398e4955906d46c2341768d8930bb1cd6d09b95e3286298e2089391319624e6783988b19e315170578bf18a8b91b23c2fc9929417e32c224bb23c27c5d92b3141d662833c8b2253706d95e17667836cbb39d1b14731d0905f88499e4485faca13219e459b2113264c7514a9)
(br 56
(k 8 15 0xc70e510a6784f8930944485f8c30b318625619c214e54cc5492615e41c4b8e51ae499862cc42ccb4a421432c25cc3146728d315e4d45499e0cf2bc892941865292a0af1a62fca526411e3953d045c9393e0ce8387c89535c36ce52bccf06b94a11733cdb09931cb304f9525c42c8d71f209f0c4c09450b221675927212348679ca0e51f40c627c7d514b89170a92169293d0e51ce8494a5f8254af07292b1f446cba96f45c0be8bae252819ca51ae5588b88b0b2469964e854895099093294738cb09314a5784988708f07d294a91162244aa7214a2746919c2544e8849321693e44384e8ce164a50658ef2943e8bf0ab0fa5785793b0ef2ad092a52b0898870fa0ef44c6595e548890a92643488993a2e22a4a527cc5)
(k 9 20 0xbb02dd4f0b74fc778cf15e4591223422c6511b30c17e18857a6a2140ee2c9b216e728fa528394d92742944695a036926578c709311b10e2ac852125d8970cf0e502497e424bb15a6d8728db15a45c8d92924a49cdb12731c45c679ca578f60af39c2bcdb1172b4930bf15a113604126c09ae1ae44cdb08b4257104b10931c5f88b9b640ce50679ae44c3950932cab2742b4890931960db394af0ad2fc6191a3640e7226b88cf274224af3142ac214cb0ee314394bf07d12617e4282c93a5d84e84989d214468771124d4af06c98609d394394d91f44a46c89d1249709f9862bc4f42bc85abe5d82bce73144dcef1272721dcb899e4594a3484287c9260ab31c2bc3e88594f1d65f85fab2425490770fa49cb72742b44e9120ba0e72cc7298e10b2ac398529361ca194739661f4579860ca1f41f4e52dc4aca49352fcd90f903d1f29589d314991130cf17e314db0c542c818678bf0939b6579960db1ce628739b211619ccf0498ce63a7211b4245f8b70759092fc5b89b0e68586798e568096578858ab1331167397e17e39c5796e4e82fc458b742c5591222e498c70439ce15e19c46ce72942bccb0b317e36c990af0ef424ab31429444cab10b32cd94ac0db2fc5b9070db33c9d06519e9e85ba1615e6c9ca06c8fa1b41f45b832c7d1ec458579264e89b0338fa21411c368578fa1cc9d21c451120e722c39c890a29126d84496e2e846d0b24e15646c1128dada19e6c8448cf5147d085a6e15e8da7a2364dd25042d032fc458cf274a52eca9)))))
(br 124
(br 64
(br 89
(k 8 15 0x35ca512219a33c77a6605290335c629328c8948858af9ee40d2725616e33c93a363bc8b04e8d949c2753b0d76042a44eab20458be6b8ad1763bc4f94a13248a4a05f35c1326c96e22c544ef13e33c99a2612e65a56698e717c478ef0ef26c31d270bb1b24f839cd92442ecb186ca266784bcd30d90be638bb09533cd70a53dc5245244d0a51d42a4c5335170cb0cb23c4f809f32d0b45d3b19e276979270549267788b8938d74f4e709f09f584478cf36446c4f44f49d1b23351752509)
(k 9 17 0x4cc4ac35d3742c8b8679ce2369485188b3bc0e7334518519ae5686b91e09f23c3647ba2e41ca91090b3a125499e65826c6b1671132122524f91e5484788492938c2ac4d87191e3a8136678a545c38d091ac4249d2b41c64f4ad55442c10a27466a1621220651d172523595a07719cf712622e6c9ae63827ccd0f326c27c67a2606c90e898ce1ce32d2b08b28e22e364d30d34ac44c45cd30d31b6639ae0ce26e44cd725627ccb29412e6b86b98e14a4f88999e4e89386589f33419c4fa2619a2b2739e611734c1671548bb2a6049d18e0aa604970898c245c4594a1161cccd35cab31423c19e349812744bcc51812a423d5908f0d709149cad0732a41ae6793a27c35c4791321c59440cd70a9a4e73847a2611e4b8d326c2364d89f15a668b18d320650c4f8ef2951709f19e3bc478838e613e9d94506705699e26c9d18a6b84b8f71de35c910ef33453095169274548911c634c890d335c50cf729435c9b05f1ce1ee32c8c8438770be4494aaf85491e22641c156978a312f274d70a526c3cc8f49c1ae2924a89b19550c9d152678b0897a566684d895067294549de30835c9d11e2b45283348f1de558528ad1de23d5f07791226c3586691e4f9161de50c50c85a520e73bd272362ce3bc32c7ba2e25e6ba5625e4ec8b9271b232d13424bb062a2625449c9b08b0891361171dc9289b35c9d181254550bb1a62244d835c4d8e72748c92a2645495551432c0c265a324ac1dc184479968992705d9a66b86984d8628cb1362785d9122562ec728d717c3948f1842249910b11e0594fd1322cd90cb11e38c6291b1ae7394a0a2a5632c5694f1ae8589b8d711e9385553718a23c23cad46c77815ac892b62ca291b26e554154c89120c2b0a26668658358ad11e4484e82943d2259d0aa9121129e9ae09d15a398550d933a2b4870ad0cb1dc7394a1962644aaaa2c89e8aa86b0ad35cb28cb4ac2266c8a349d61424b7))
(br 72
(br 97
(k 8 14 0x8d85d0aa1b46a83a9172364a86687513423c6a89d19438c33c9d11e5689291712a236598ac8a523c568e60e32fc4cc38d1b2bc6b8579de1763986ca065f8e71ae2bc7795615646ccf0af1766a88223626646c929c61c641c45c9397e206578d713e4e86b84e8e327c27e49d2b2fd0b02cc9d12c2749316b2b46a99e3884f8390691512b5350690f6b587190b1766d81cc9e88d93a38cad24c2e8990730859b24791b10738c5d89d29427cd51644ac4cd0704ea0e4fd1b1de2de126a991b45c6aa9209d4cc41d3d12709f4ccab01cab26789304e8bb14a24d335142cd1b0e70af4fc23d0738d19)
(k 9 16 0x9d09319a12a3d89d4d4751562344999e1745291623629899103226256858424d93dc2b24ea2e3bcd32cc39c7785799e2747195a2b213e4784793a2364284789f15e6a89311b1aa2e86b8af1de5285186b8cf07b2740be4394a25c8905d06b8ea2aca310a4a82d9de09333c9b01a54733c5485d0f61126a899956478c2236568738d70af13a3d8ab1aa1ae3549294333c2246a93e1aa2ac6d91e15e23cad1de458738578579266d86b8ef2ac2666d91e23211e9384799a4f8a191b10744cd514cbb0930a50b34dc5d13a14a8d85295a0ca5586791e3542327188491324e15d3d13d42c1c49e85d24c24e3343110b104718209aa3a80ae898da1d42c8baa4e0843285127416621c410b31d4188438ba0caa489d11a6c93212728e24c28c590bb0a324c771274d4558a488f36c9d073899126126558da1dccd04c88222436c9505d1c43288d2a41dc226718f7216ce8169122ae8c88cb021a4119514e324e0ee929ce528c215e1c6848b194f23642c35d472b2928aa8aaa4a50c6ba260ab12e1ae5d8e344c3650b16f4952f0bb20636436d0b1ee9388991b1aa2b46c8b221249466a9213a2645d8db1c68c8a612742c2065250b66c15d4dd090f73349390746c2745259b45c24d13093b36928164a48d74dc9c8595390e746ca2a561ae92b020ad49c38ca93942366784789d51c2e8931c636d1922cbf))
(br 108
(br 40
(k 8 14 0x15e1122644f99a2cc1ac6b93215e5992628c2cc9f0c723c19a579122e8c882cc670b717e458729464c8ca13e3a826c334892644789f1760825990a0a335c8492702c9466189b0590d7224b70848b25984f8892bc9d0870c70e619a3b8a32642647b09316e26424e4e8e327c890531d4c5127226514ca96d0449272bc21449c8926c19c448cf13a3cd1370415e2244d831d592144164431a3229591244ccd11309b10e5d844ccf3cc26c9f08d0d25786788d88b4dccd5e4a9)
(k 9 18 0x19612a5789f8af30c2bcbb08b16130c45cab15e6b94a0af39c2ec4594a08b294cb19e2fc314658cf17e5583148b2dc890628b09ae5282948b224cd0b71ae16e6283b89f93627a5598e1a62146396618618a5586286b9566386b8930d7194b705b84998e328398ea598558b72244f0d718e18e2dcab0c72cc46c558c730c5f07b09b90b35c5990322c1266b92e5f83488d88b0e60d71ac771671ae448ba166166618c08972fc4accd1d4af26422c2aa5644513927e528af19a0c538c314e709533c6683398e19a6584c8668965f8d2225c119906594a2b244a4a3340bb17e2bda131ae0ada2e85282f89917e2e89b08990a2284c85d94a3285792725446c22ca5225912a410a09e17c8b0d718e61838cc325c1ae979765284391211713f30ca51265b8b20bf2642143b88b19435c4111e224990994245e48d2dc314950952ec09a97e23c991452dc651351d42dc5f9260c74bc8508923424c952ac17e2dc2dd791124c84c94611616e5f88592b2263ccab11246811e6391a4acbb33411223cf30cf112335130c508f2343cc7319a395790bc88f18a1e64490e93844c9326ca903dd611dc12e0e30e63286b21cc54bc3dc30ce712f35c951961790e69785bac24d8738e31961566b91216ea78449124fd070894ac2ed430870cb5a45d9814942253d0c71121c6628cb16438d6102ca5e2245b062a7e9b83b8951362254f06ba262ec938a7a363957913c2543b838d2514744c838a5ada50c9bb823829e85b4bb16e4485b86b98e1ae618bb12524e628930d7176a1ac21131ae97855a4e17641c9b8e546c2dc72a9ebc8be18e35c45c9388990b0a358471a8e224495393142c8559ca1ae164b71864794a3089d))
(br 84
(br 56
(k 8 12 0x14a73871a0633c294c70338c265846ce731431cac87292b13e528d512b32d3b05990349c49cc726c49a5641c5986b22d1909345c4998a10a2383591e05a4e8d218a17e33cdb26aca84648b93e3cd59099294af2bc5f8cb05333c27c6287189d2bd470448c519c34a7217e0d262a5615e3bc2bc4999e7983083098e528b695a8984f871a563dc1a4499b61b63bc38ce71ee42cbf1aa0af5b444c930c6a8e9e99e25232a5b53727a28e5698e12b4cc39c4f92b4a44ad130db46ccb4242bc5f8ef1133cc3cd0b11b062896958893dc4dccf0252b4cd)
(br 40
(k 8 14 0x31ab68b396d64415c5d8cf0991ac264b715528649aca0a61c84d884926212438598bf18e4c98a19631449c2ed1333c848d54f41768488491a2b457821cd51092fc2fcaf10932c12632936ce83586516d4a4cd0cd19d424c505797e354678930ac8ba424c519133424c5b54716e56865594564852242ec2ed330bb46c4dc838818ce275271168985f8e749cbb1e62b51b25217e92893ab24382b2998c51128992909949c1a48b0628d29295e2062bc8584f8a18939b6a38939e61e627ca592689828aa393233c2148711324d1b26c15a8d88d8af1168999abc80892ecdb1aa2cc2ecc715931451c6d99e2dd270c715a18e314db0bf4ac24c1ccdb2ec3bcf309b0873144e93e089104a296e8985983698a12a36c6911e1acac84a93a224af1290f718a958ad0490e61948933519)
(k 9 14 0x3dc5f93d18e32c5297e2bc778778af4f4bb0894a40daaa88914a71826d252126788e19e0cf11cbb09baca38c9497e0a52fc67996a181265795a2dc36c08533cad26cc709b2ec0d24b84594a23444c9332c2bc2647716521c46845a065f836829485174891ac28a22e17645d594f4851291942fc9905da7a1764291a0ba1c96613224c1cc8b0368ba438890349261323d8359160d21dc9513b0a544c8489b1940e726c5d0692548709309b1ec298da0af1743d8cf14a448ce3021163286d8ab08b294848d211324c6d109224bb05588726c4984d8348ba4585f93210e44877899194f3314674212628ce97e338f3083a8a4248997618a1392fc0f48931a5c59d034b3ab2b8215b2fc1eccb0c6a76594c51260ee17e8189319644ada14a4ec65965112928a282251b276335c124a1122ec658b70b718a32cf344d5502ecbf19e818e713610e0bf0ee4389b06924c659762364bc9389b3cd1309b99617e3bcbb1031ce938659ca5288d913335790730bb24eb68c740c50ce712632c2ed3b11e394a50a38cf1c624c870e506b2ec5b8cb295450498872ec49cbf0cb12a5285298a348818bb1750d2514479ce11e33ccb26c2dccd46461)))
(br 76
(k 9 17 0x1dc1b41acad24c2fcf70af10a1ae568bf224cd1c62064e82064e8af1ee38c499392fc38c6382066b89a98ec093a2241accd2b4690cd3142fc28cc511209e9271649d0ee224b715e3350907393931c1ce4b86298e558529363342064b8ab11634cbf0a511e31423c931de2fc7198612e22c4981123490914a5f85f845314ab18617e4793a19a0ee394668d755c49ca284e9ae1e66689ea1273823c891ae1ae2c81ae4eb3a4f50924cb705f07394a40c6b8cd2fc334ef097a763bcc528c6109b0639c64a412e72a1627c4e9861865186184993a568478c70c72946a95e2d213d31c698620f4b303dc971391ae5194a14a25c29503274126b48d22d2294af2fc2746347795709739d752725759d0d20c4a5126654b698a22e3bc5584f45298e1266989f1466281ae1e926274b30ef2b438c1849c9265f8638d71ee2fc44cd513a5786191723673a1215e15e7b83aa161ce6285790b18a6b88595a668e20ab1ae6280ef3cc892dc2dc9b15a15a2dcd709318a5599a2cc214e509d8528933bcc51171de598b734c2362521d48b3343390309734cbf0c51b60d7314932161131266283397e2164294a0a535c6293618a19cb70858ea3dc9489c98a59839c752b4c70ab1b63cc4a42ca9499a448668f7252498999662aa17e358b3071354e32bc41)
(k 9 16 0x2b435caf09d31415e1392bc69314658628af0925f85799a17e4e86695a458ac8ab0af1a46a86a99615e4e8ad0c515a668a605303d93a4597628c274b70532bc1161695a13613e26c370b728c4599a12614cc51440932ac1d4ab0f41449f2bc518b73145d86595a1ae1ce5f827d3b1ce5d8ad08d0db144af19d2dc9d09d2941440a48d14a2b4cd0cd0a32941cc529a60cd14a2b4712bc314558a319a2dc529161465d8628485789c98a26e6685795a03693625cc50b7254334ad14c2a225c2e8aca72294c50ab34c5b8578a689b14a42cc52ec18a578bb254294ad13915a294cd22c1562dc950ad25c2ec0ce3695e25cc50b71262b4cd0b70692ac569168488204b9ae13a32ca531467823c9d19614a40cab0a526c4b97e17e6685588d19610a39c214cb0ce5294610a1ce4e84299a10a19a528971461ce2149d674275652dc36c05a43a4e4d4a28d21ce8493a10e4b82e86b9aa5189b16e24c6348d06918a354b692a11a26ccd1571292164949599649c7388b92740c24c9d9031ce9785f8e71ae2746910a3bca52ec61))))))
(br 132
(br 108
(k 9 15 0x2ec2ed174cc0bb45d3312750cc31c67392b18e2ece70739ca618ab25605d98e7196e13613a7299e26e8b89b9668d8d30c715e698c72045d849a8e95895ab628ea994345c948598738d3146a38c32d6102256b88e51665ba366b825c4989f16e598638be0b345c9f28e53cd30e31865f92702744a8ab45c9f29e2fccb0ab0c51666992717e24e5b8559766ba56059a8ab089991b5d4c69810c75852b27e4bc2ccb0a2e33a93aba0c72dc5d9270b72cd550c5132b68ac88b9cea4829426ce55844e94933d3742c58c4cc94aa61294dd3f085a526389fa5e15342cae8cb49c42c2ccd31968b84bc31c53cb75d49f93329416e2444f3142ccbf044871b225b93207e0ee2cd2f12212613cd70d716622c4497e5584a95e10214a3142048d1325b8ab1224fa567b816e6982ac8b0b69124a88104dd5d2644e96e6b8718559ae57a5627e6786985b89d16614a8586995630d2b24e14f4ad5517609d2ac51c991026b85d99e638264244b315e6b86b8c715e2ec48956256528488d733c2dc53c4f52f294578ab0ab4ccd345d13)
(br 84
(br 149
(k 8 13 0xe325c38c4d97e1b65586d9ee348719de18e6a84093e13e28c5995644c4e90b0db38c518b331c3dc1a49f1de18e354772ec5bc9e9292163dcb74ec27e1c65984f29e3bc4f98e1662b4cd06d84bd3b3bcc70ef27c3bce33149301c4c53dc6a85d9d6559769491b13a2362ece31aa10e638cd36c3541f4db19a15624cc527c0ce628a9a7a5281f5550f75949e85d9125b95e11257c22cbf0bb1c64a47b8fa17518aa784b8388fa5f94a16e57c8b9aa13a2244089316e3dcdb03e96e5782744497e55824e40a1624c758e327ccb)
(k 9 17 0xa3a363dc50c1569389398e85832d0b4ec39d331274bc39ce31d60b74bc5254714754c2a64794939d1b097976554998913dc2cc678bb28626c49cbf12715a6588d8ad065ade5d867aa611e2ecab4cd174f438c85a1651c9e8c71ca7386290b15e11e7399e2aa9f831d0b10b3ac3acc510b33d1705fa920ab524cf1962dc27c7389f1cc4b99e26c59c5b89b2ec5785b8c53ad174cc2ec7585199e27685a5e08933aaea5213a2ec6787299650c19e72a6627e8da4e15d4a49d8cb25e524f74dc12739c9ba5224c49ca1893a6e9d893894a6e9994909d8b727a5d84ccbb33c2cc2aceb1b662a2e778578db13313e24e6d9762fc36cc72162662bcef02dd3327a5793738c5942cab695e15e9e99e18e27a5784f4930569266789d1c46910b10b31c6784fd3338c770e30c7156314ef4ec2168b84f88b89f4dcb71b61b645cb28c52669386d99e65a2628e24e8d89f91b33c4fd330b30b324c6294909319e65899a768b86d89ca7e4ec2ae67a3618e27e5b8cf4dce313d2360518fa5f96713632c49cb32ec4cc599260a323c4d8cb16659ccf08f13f51ce339c2ec2ec45d393142bc3949f9672dc2bc739372ec2ecb30af3144fcbf4cc4ece33ac44c9d8db19e51c33c930bb0598db23ccf2a6276a2a6627624c5d8af38cef0e71372ac5785598a31c5b8629663ac314db1960e314a2bc65a6e50c8b92f2ec196ae9810e3595393dd19))
(br 72
(k 8 12 0x19e598718890ba1dc36ca32ec3944a88caa20c255c890eb1269e8194951ca5797e17633c858779c623238ce730c2cc6d84f8b339c2e25f94a0e62cc49cd72ac36c394cf2bd6f27d1719e35c464e724e2bcc32545188c9ce2bc36c4dd1752436c530b30f736c8f0f74acbb27413a2367197e3dc2bccf08da562363dc9524e13b45d3704e95e899766a8778d30ab0b334c759760bb24cd70d71862fd0b09b8ef2ec46cc339c46c7391338c2ec7388b8ee2bc46c6990b1c67288d9261de408499666795a1d630c0c345d590d551c46c959b6a487787793e3dd3b10b2364bc67833d1b45c7792623611327c8b9aa236598458b31c66184383925445ca509512730cef2bcc5)
(br 76
(k 9 16 0x6b8c319a3144f8db0ab09598a4b8758db1de27a8588f10e528a31663bce331c102558ad1664f812e9589f2acf74ec1563084e9b65f88589f9c63dc778c52dc30c758c512b2166d8ef08d8ef31499875a169d85b93728e3bce305246113a628cd17e27c2aca30c7294274b33dc36c6b86b8db44c778998ef0bf46ce30c73dd571dc17e4bc7ba7a18e3dd290bf1c617e2ccf71ae8c89c8eb1662726d84e9ae8988b92f0b33dc1ae18e75a7e2dc8b8639ee18e1ae758f74bc3f0b3085a5e618be0da274524970972b46697e9585285b8ad1cc3029491722c5186383898a4b8528b7334ef24c27c51845cc32cc6a816636c671464e8ad1d64e4bf1270e346c24e858f71c64e47597e4586b92e24e42c8c84e8f74dc7185553d13f38c9ba36638619190c713e9b88d9c635ccd39c1c63882b4999264a8368cd1ac0e2718ea0da44838a521c672839c758e31ae7293a19a254f716d2ca2249e82fc9727438ccd524af)
(k 8 17 0x10b0d744c44ceb0bf0f722c3ac7bae6126b28314858eb32c7b849c6b9964093e0d30f70fa6596e2ac1ee5b98a9d81567b8e313e4a8a52bd2b05f8f713e5591b1ce33d4905599619e6b8cf2044783e8a527cbb05d89f2744997e102184ad05b94a2ecd309f3142ac204126738f71845b89f2ec1265d99609f0c25d9a64a85685d94a27ccd04e8c227c314ab1472b45b92e0f7254738cf09527c255492bc2dc32c9d15f0cf274478952ec2742dc9f2fc578cd0ab16e33c4998a102569168b84e8558952fc27c25638d490f71ce9d93a5d89d86b99613a7396e256524af0bf1ce2561ce4f87397e5d84e9962bca50958e30a544c739762bccd04e8516644a84aaae12a9d83b82ec5124c4ac4b996ae89985189f4ad49314db03ba762dc1560b64f97612627cd314625cc508b55c1765f9ce05b2ec55cbf0499766b95a0814ec2dd5d0518b75742b48124c38ce73340da2dcc515a294af05da2e0ab204ad524ef)))))
(br 108
(br 72
(k 9 19 0x4948f256464ab13527c5299a2bc938993dc46c1f415c8b10e6683292622e22cab0a5264d71ce598578799661ee49c8391727c2bc42c9f35c2bc7184ac9ba4e25c458938a52bcb339cc51070ab0be236278af07b22c2949311e6b89f1c62927982a42568da2e49c4d8b34bc45c9f13554457849c9f1f41364f89d95e459ce5d88591b1191491269582a4cd28a49d1b3dc1333dc4399a7189ba0608f156938559ae1569a86b89d24c49d590990bb2a5450559521124649f0b18a9465710a913e146458548caa48175494d4cd39c1166b8b326a40d132fc1665485994a0b3294d70b32ac3dc2ad1b1126684797e0d720649cb303117e10a1ee478392cccd1130652cca91f40ca234a91ca2ac4a85194a3083e95e26a1e68c8528cd4942946685f9452a455a3611e5d8af22ccf09f09d236598156ae8622bd6b0ba0823955902cc4e926174315c440c558e320e42c8b8b190722e22e598d70d74ec72a3610324c3993a0baa4a8bab2a4828cc52d62cc590b093d2cc2cc2fc93a564e859859932328274bf27a494d716144c46c774d449c44d350ba4a845828c750f61cc9508ca361cc770e720e71822c4f8b223644c9527a226b88a19ca2c68191e13314540ce711933ca186792711e8986ba561ae9e89f15e38cb3294c3)
(br 48
(k 9 20 0x30ccd0cf2ec8d05f89b35c478041524771ca17e3288108126cd70c31ac22c8f2641166b9125580d6b0a5631c39444caa8e50bf1021166bb22a2872af223c3cc6b88f334990fa09586522c99224b7061817ebc8d212b2fc9ba8a6b95621c4792a09908131c5b4a38a492b27e4092a1164795608b176a397e17e61851c951325184c96e6287191b10322e9583b88b11e4fc628b722e8985151327a09e17d2b31c4fc1944648b08b4dd1712f085a5e9582f8c545c34d1303e90a19d3f11333c2269c93723c11eb1a4e6385d88f19e4fc69a06ae89322e25c519ae38c2ecd319e23c4ac5d8cf2ac1266788f32c25c1dc2fa5661841d2b0d725c338cf4fc46c8b8479ae33c55a062364fcb786ba2e23246c8b8ce11319c8d8f713c4fc518be10ea785d99e10e08b4e4c323cc725453c19e5d89711e12e34c4587317621641ccf1ee5ba2e1561968b92a14f22c25e9592e22e5d98a0d322c1ae4b8d33153f0b3a5612b20e2c8fa23c6b8278278ce17c4798a25e0e6679766382ec6b99e4bc9f94f0bb32c47a06408638a30c322c668cf12f2be5d8958959861862f87194326e1dc44c5f2ec28ccf25445cb70d31c61a62dc22c44d5f35c719332ec894d435c4cc23cd32dc1ae6986b92638cc70b71a632c9706b8e762c9e863845a3645d191c66189b86599e23220642c8babe6b88593638c09333d452564ec93a0e0e34644dc774bcbb394a51170c71ce2dd191c605f27e63a5621667872858d1725e5da0e1762ac18e958c50c739c5b8e512f2ec3945d90733ca517e2061ce5d82fcbb42c314f30cf50c8390e93831c50ccb0bb0be6294a18e2065291e9d8738b70e713f2dcf304b22ccd05b98e33c46c4d440d1b33c2568d8cf2dcbb0cf4fc2dc8b0cf05288e2169b98e38c38c4b8891965b8719472fc670bf1960ce679560b733cf344ca9)
(br 40
(k 9 19 0x5f8518499662040fa5983e946679ae09b33c899961ce638c52745d816479817ca31f43947989f166939452e2958a297145c9385192727c1d444a6a0fa4081f48524e729ae1664d93a5b85b91a1ca2244595e09f0b709d8732061468992627e4acb724e3e8690499662dd4516452423c65869214a2859a0649ce52b24e98610214627c579122cc4588533419624c8911e1cc35d030cb34c0392144789313a204592cc27c3a84f827c6b0f4a30b70ea2d8ae8a30c44e8850a310a1465d8574a30bb2145f09c96631ccf0ae94645c4ac8109d09d4acb32dc2265991e08728c3988590a0e6206519661a6514bb27c5904bc958bb31c2eccf44c1648ca2e39c4bc8b90311722646d2b35d7112922e49c0b7275450b35d51911921419e2364989f2ed6d394578fa0e727c6b8cf0d745c8986b8d30d333cb708996e6685b8cf32c27c7291e0b242c5d8188fa104bc8d731c1ee45c8594522619e3954f0b71ee39c6789e10a2745f1644e48f2cc22e9a95e4581f51718e38c4d82cc4950310322c4648398e2c9ae11324e41ca18b24953915d13b41c859252864f8206978979ce17122d3f1640fa0be13a979662c98e20e40c1650b2e238c9f15e9582c8771031962cc2cc479ce8c85b51927a8d8b6a16236719ca6194a10235c1465b93e0d72044794a12b1ae3e9ca2fc5786181dcc33941867284504588729e7298e1166b9660ee9a87295e2fc4107995e0ba1e63147d35c1f472986a486186ba6a31425e8990b2660d71f51b24e59af20731462bc35ca54d42dccd29220445cc5224990cf16e3342ec6288991e15e5f89b84524e44c5799608f2944089d2cd17023ca50e72cc49cbf0b32dc628ce3944f8629e64c833d1319a19e5789386299a132579ce1131cc224af11e21cb70cf0cf3cc6689913e928a60294b72bccb1ce15e5f8578a7a364944389b33c27c5b85b9e62cccd22ca9)
(br 64
(k 9 18 0x9f2cc27d2b0bb41d3740ccf11931c698cb0b30b734c65a561a62244f8cb1610b239a0e3e83e89fa562562ec6b10323c4acb322c4dc41d191ca1a62cd170b727a9585989b8599ce25e718518e541c7d15f22cbb4ec13e4acc712b32d250998d341c41d3b24aac8638394a91712cc7d0c7166458c553c4ac449325282dc9703e93645c558c50cf2cc9d1071e65d8518891562cc0bb27c7d1124d9521764ac4ac518b716614640cc7095a1645ccb0cb3dc4942cd1933c7d0cb41ca50a51124ca4e27e4bc0fa4b8958bb22c19c5d90e18e4794a18e18eaa8117274d312631c5f0a50a542c4d89913c54a561961c62f8529a63382f8979525d83e8a523cb70670224a923625c698fa5d85593a678678928b72a4f344c07333c2944f83299eaf81649d15c4a9492cc27c9908b27e53c9784c95624cc70216a59162792713a0fa4b8733141140d313c8b1465283b88914a13a8b8aa0b619c4e8fa0e51f45293224e22cc52dc45c2252f12f57c62822c4b8852945f15f07d4bc2292a0aea265591e5d9ae11e05193e2248ba5611655537191494b707d03eac646c92b2222cbb09f9121168b98a2cc548658bb09b196314ab0929e659a920d7294294c70a51562dcf70a533c2347d584cd)
(br 84
(k 8 12 0xaf0e32760fa938cd39c19a5f83595e348871162264ec9512b2240ce458ca6289788997e599562ce10e2bc4b26a22649839065334cf05d13a3388b07d2751311221422c4b89d07d2bc448e60e307d44c5988a224870718fa2743919a5b8718e70338b32acc705f8ce5b83e8c53cc729320c72642cc2648519c5d8590672eca39030b28b8e51ec132338e5176438559121ee22626ccf0cf0cf464b30bb2bc33c4b8af32c2bc729c63e8668a785b8b219ccb0af2ec19d3f0819ca2eccf22ca5)
(k 9 17 0x2ccc730c31c9710e27e23609e329ae0caa291610a22c38c773942ec8916410a09590a9f91618e618b212e22c22c891d4116278caae833c8b112116578c708b30d35033c9712640c59838c72a5e5d86791b0ca38ca791610a19c4b8cf116638b22bc7d29412b2b23a91230c1125d8c712e18a4fc6785591211b25645d5f2ec579160ea618338cb06733c7d29495057a6a66824c4ac8b8c726a1d4b70458ee39433c4ac850e61f426a678ea599ae11345c7292721c22e5985b8fa6186189710e0c333c2145f22c2cc7d2945915e4e84643b8c705f9ca5585927444855835cab3147384e84f24c0e45799e18a5f8559764a8cd00be459ae6281ae4a87745c33d0308c99e26c719ca5d81f43ba5609335d170e30fa7295e18a1f44fc8b19e12a4d4af31c22c4b840d4d216278498cb18a27e4d8be2bc1dc3d92a12a394cf30ca51a4236598f70a51ca1252ac21c40d3d2946731c6686289a96630c7309a8e530c6292e18e4d4728aa93d2265996e0d74dc8984e4b6a26558b6a564944d5551392aa4d4b712b2aa41ce54fc2dc09e5b9161164a85b99a44845c6692b206458b312e1564286b92a2742ac892fc26e8b8c716618e34c35cab16630c30cf32564a8839ca5783b852a5614a2dc750ab12c294ae9ae1072dce50b309592f2acb7127226638618529ae256639ca18e2cc9513c0c70ea38d5d2cc31cc510318e46cc311b24e314950e527a31c6b89fa26558be0754ac2dc6708b10a25c4e9ae5f822e9592a1268d9132bd910c712b0752cc2bc599e6394c30f31865649b0f312b30c10a5f9566b822e3a9563cccd52499))))))
(br 140
(br 76
(k 9 18 0x2bc52427c559525f85f9e6354256728729452ccc30104b728e2949d165302a48639020c70412dc5293a30c524cd18427d5d4a4274618394c30c32cc274d317e99894a8e3347506b8af0c72ac40ce71e60d2244bf1172dc24416672ab2166528bf30c9d4f417e2bd290bf4cc12b39c97823d4545c83a662562fc83a363543bc3bd2b2ba949860728fa4e8a92dc1ca1ae958e712b3bc83a524e4c70ef28a1de9483bd2915e4785b8af11e548c71ae66926149354668a90bf2cc2a45990327420e618ef19a0ea5992f34c2a46696e27215a206a393a2ccc745427431cab94a0c72a431ca512628c2744995614a18e4e96607d39c4996e758a48c715236c244a516e578a4824ca39561022952b1b6639ae0d7524d30958d70ea27cab07513e5b836d492bc4a449952669ee0e525627ceb0eb2bc2dc4089f18e51d032762bc4e8f30772dc499528982c86049d097394308a68af2ba9c98e2ba3a891294294638254af2dc5f9a615e6a81d4af12e3946389f93a13a41d4930c0c3524750db27c2ac4f8c757427ca90a297e2a491334e30c70be18e288a305991713e32922069114cd08b08b166498620c739c610698ea27460439c9f1f40799ce599d634c6b922122499020ca27e1ce534a506536d390939cea3833891276958958db2767986d8f31c644c36c71899a269d93e1c62724acc712b39c7992654822ca51460f41888993b2a4950771260bf3cc39cc324412261ab215234873a761466b8cd524c5)
(br 48
(k 8 17 0x11b27233c46c6593938c41d290cf17e1ca658ef4cc3bc818cb4ac3cc4cc3ccc517e4d88f64c4589996e738286b299e26652a061750bb11ece881af2529961ce36c678c70bf40c236438e7103294bb07b0db22c4099634a4e0cf0ab2fc628678bb39d2712648818eb394311e5285d9aa2ca294c508f32c2ec914ec4e44e8e30c7314518ab0c71ee36c23ce52ec1dcb70f718e2b45b92611e6a87384794a11e5b99616b2ac12c2e8a30a51ec459ce176294870e51c65b8559e61ce3145d9b65f9d614a2ec2ecdb0bb3544fcc50a51565f8c389d2364fccf0c727633cb296e19e10431c2d14a2449316d1795142fc6794a14a3cc8f32c1b633cbf13a24c6286d8931566586783393f36c5698e2f227419c4988b13a5d94a34a2622a17e1ec3498a1162ac14a36c559c64a4871261125ba5607b33c2dc479261a4ad0870cf1b64885f8ee2dc498cb3dccd)
(br 69
(k 8 15 0x1561ce718b71aa24c2ec5f93a16e24c5285b8bb594669ee0871272949d15e678718a516e33c5d8ac85da8a33c1766594a0e319e4f8ad33433c5291e2885b9aa4481d6aba6e1ca17e5da3623635465a7613a2dc7b839cbb46c40ccf28e2ac6aa4e26e56a7a4ac5d9565d976578e336c4e8930bf2dc598d511b0db2ba939072566588d81f4af49c4e89394a196a299e06b14a17489335290449c60f62b44797624c6689e8a533c910e31392567385790e11319cab0a52ec19c2fcbb36c126579e619a6783484dc6919444ce305a488d53141766d873a0e4ac8997614a448e313a4f8939de24e678ad0f3176598d509b12727c27ceb0c52942946299e6585d87d2dc81)
(k 9 17 0x39ce30ab2242566d98e1226685785f9ce62844ce30e3224668c718a4f823cab12b13a638738bb0ee4f8779030b31c62ece736c811150ee0be7399e0ba0d64f8738eb18e12c12cbf19a55844cab2ec33444c669c613e5d87393b314db09b14744c6686d8718e25788f33c690810d62746796e1de2fc4287b927565331eeba89fae2494bf04f8e2678b8a9a0924093a0b20e32fce52e2bc81a4c713b2145b4af19e9489393b0bb55c19caf314a50408412ac274628f75640814ec6598a226718bb36c564b7040d131a4cf040cbb1ee33c62840827462902438b739d2708a97633c5b89d18a898718c50812743dc4e976758fa13e2b4cd1144986d89b1123344e8358712bc10a3289d0973543b88f24c36c8f18a354af17e2062cc930af33c1ee6d8d513e4d84984495a668f62263ac314af19a2143887596623cab075a8a104224cd2dc32c2dc4b88f3ac2dd450b719e899022263141de558409b62dc4fab208f2ac314cf06b18a6d86288132c20433c9b2ec6912905b8a24499a9282bcbb0db2fc36d3d12b1e61266d98a48812ca393e09f39c3acc715e2261a4bf19a5582587184b1a43948119a67844c33d271c63342ed3b4542045d8408d694839c81276629b610239cb705d87a4486684f8c71ce2cc5b82199a718890409ce3cc5798a2e8fa2987b8bb05f88f1ee244bb0e533c11e5d8b31ee5789d9269e82eccb05133c7b8811aa4483486390212e0f6408911942ec6789f23c09627c650d22562e956354c50e725614a2cd3319e28e89852852a4e2bc899963dc176528b70b22b47289f3ac9d13d0bb1666285d936276498cf1ee1ce3dc39849855a8e0d6409364e811e5b8c727427c4797611e7b85d96613a629d63344504499e2cc14a4497626651c5b899859a06678f71d64e86d86da6644c2bcb308113e2e84f8bb23cc51f517))))
(k 8 15 0x5a52517125667446c208a487d1669d846cdb27638a4ac089e86da4aca8e72eca98f32e24fc95879a8e2ad6d1070c711e2cc6589c92b27e928ef4ecb682ed3b46ca50bb25653c718ef5144ac85827d2b20e1e68d90b53c9b11b0af1b60fa3142fd0b39d2b09f9c64ad2526e24a196bc93e2567784dcdb2162c62cc4f95d2da959ee0f74ac3dc57a4a1664953f12f2567793709fa4a409e666883925176839432661769b92b1667b8838bf16e9b9432ec50d7129e26e79a1624a24a9b85ba564ccaf1070e34ac2dcb30af2ca9c871a8e08f16e928b33cc494c54fc4ac9c85b9e645829239cbf18e26c598498b732c57a568d8c59430bf5e4598af16e32ce53ac29436c5f8cd1650bf5747d27a2953719d27a6589ba9e2f27789e8579dea185dada18e09f31450c7797614a63a762bc59ccb41d27))))))
(br 168
(br 72
(br 116
(k 9 17 0x36c424cf22a59847cf90d70ab3aca2a060411b4730991b68a97e04f8a711f42c898819ae41cc303139c9919e6c8184cf0af0af264274558513ac3bc72a125f846c4b11b096538db08d48c0c441c41c730ca3e472839a662883991a499865680c29986d8e705b3bcc314411e4cc8d95a7c89f1565d84bc6789d8eb46c848429ae23229cd91031b2929660679de39cb30b32366b85995647c569161b639937226494568d70ee236274164731563d9160838d62e87729c36c778f9214bb10b14e27499171021d1b26e2745911f394a71f24d41944287ca8a4d49917126a9297e10a0ba0b2394850ee1e4a70af10a39c47d3d33c42c47ce708991e46cd714e41cd902a69993b25e39a324e4b086c8838e646d4507323628a3e48da3220e91a7a498328538e614e35d1b1de5d9865282645988f0931668d85f8ef13229c83a46618518af33c1442462891923c13e28a6e46c5249d36c47c274990994dc1951b0a22542ec23e4a8651ce3988f5c427a1d69291f2363b87901c4775c42c8651cc494510c4a53141668788795e4bc8f867a1615e8385789299e514bb053a8a5f88398617e17e6188f8a729e4dc4e95e818898af11327492857a9e13a2ec8994f51411e5d853956619de0a746c47c8aa0624a8986796630c859ae26618a2ec275331568c8628819492ed25035d034950b0bf0bf2ac5d89f1269184c89d45436d1b3acc9)
(br 124
(k 9 19 0x1074ec6b85686119a2cc6789e89d2664c89e98617e2aa99a8a13230caaa6a22d130bf0aea5e87a6e069a5e1926ba7a25e9b8e71c613b07355c57a26778699ee8489e84dc89a7655c425494bd0b055a6e1324cc9d8424bf4dc555070bf1072ec5589b966a4a8a2260af41d5517e2cc2fd6726e9aa362ba41c8996731a2269a90929e2761768490710944ca7b0a0c34d4898e3212355552da20621230d55065507212aa976126554778bf50c16438966a282ec5f94a44c1de598af4ec22c5f8a715e6482ce7195e0a73bd3b10f36459d0710f40cc34f5230bb1372fc5ac4cd9128e4e86197530a56813289871a125f82ac7997e1765288135c6a820aae3bc7985f8a535c1ae2c95a41d530ef04794a7982c93a48c83ade1260ae4e8e21662fc4e8ad38c254d50b5b42a49861162a65ac2e84eab261856a126788493307130c5383bd3b1ae44857a9e64a7a3344ec819132ba2269984584596615a558bf0c2116ae99a1762bc5f89d8f32066b94e2c644cae85f99a4c80e24e85d8f31ae3985599a17e8db2209d64549177554c329e9aa3e0f748c33c7ba6e27653cca8b59ae8f8b587191f2fc9904e9452fc5d94f18414a5985297e3255d09d9a6324678bf10312346c9f873a5e1669d88191b47ccd0c911f16623d4f2bc4dc8187993747cd729c1de648a19b623e3dcb3103176578518bb0db324324af29c0a65d9a615e2ac5699e0c914a4ecbb0cf0d32eccd1842ac57932998738719031752c659449a668f8d715f5144cc2ece3064a66a9a0e23ea5856471a3e35d3f0ef20e89838d1f20e44d430b327e23e2cd6346c0a547ce32360e347d070ef2cc6ba760933bc8f8bb16341c4fc8f90738d2330d19)
(br 108
(k 9 17 0x4f4899762266188f8d30bf11f30c9c9c61c679855a5e43c514718578c3465230c329e9285f8799ae2469b90f0669562e6618858d72fd1f4d49f0f721e42c9985589d0f34dc34c799ae928494d726e8d86b96f16f4ec4ec66a3653ca2a3e11f16346c9b94f4d446c9b90b57c4d46b8e72169d89289aa3611b4f53b43c47c8da321ce19a2366b9ee2ba53c325193cc47d0b21e1862ad2516b12684a5ea48858559a625e618bf11b33d130e307b95697846d2f35c46cc912f13d35cf30d31e60967b93e1ee38d0b052d1f23644c91a7a6182144b39c1c6618619e61c63cd2f1231e64f8619ce0cd51489a163b89c88d94b1743888d91e21eae86190a1163cccd13523e8599e9f88c8c915d13d47c47c89a324580fa7b99a9986b913113574990f3087ac6324d72b20d747d134942bc7992f23644c878cf11f21e1ccd713312543ce730cb991939c858529c63dc4c87b98a10f0733dca519e6984c92e13e43c678e72ec6b835d193250954cb306791309e2144b96610933c879070af3dcc911911f4f425e6b93519e898799ce42c23d0f24613e29c579c6618bf39439c1ce53c2668f873a325388f93252a8a21e628bf0a499e13e54d1911f38c2e28c9ce0e347c116a796333c38d2f0bf17673a4a66819e598fa265130408cd126232528518a53242048f98a4585f89e9664c88f94e19e5d846d3514a1769b8b1aa6153294c50c90c942c7397e929ae1ae46c4fd25125266738b9a4613d59d2f15327a8781dccf12e2fc4fcd70bf55d1303b87d0caa2828d532165f86b8bf14e8d8b191e0a710e5f95617e54c4d5455651f30d03)
(br 132
(k 8 16 0x17e073274c338c2bcd707342c7b8e707b9927588d81c69cae22de1b58f2bc9d840867aa634ca51ae2ac618a98d73243147c54c17692a1e17e2ecaea3e464e70bb0812b41262049d33c47c4997d30c34c990cf315492cc18618a3553f0c4a48e72541ce878274204ad52c3099e2bc186a59ae0c26988f9232fcae897059a1e649ca13919e8c8f70b343c13e30c628bb46446ccf11b4f48591313d43c464e74cc1dc44c3dd192bd2336c13355c55d3b44c30c5c4af19e2ac97a4a0c325e9293739c4bc87a922ae28a1ec55d534cc9b861a5e11e9d8166274934bd4913339d19056976176678ac98609d30c990b30a29666981c43130ca50a9ae22a69e861a9262846553119514464618714f4c947cef)
(k 9 18 0x4e97d07a18613e23cc5574288ad0e215d32a6298528a1864e8fa2142e86b8e709f4fc23e61a921c618a5189f13a13e6985f99a11f574c340c13a618bf3bc2cc5f88f1866d83295a2c866839c39c7993a5f8d71a6818579de2721265f8e336c13a5f9663684f8698559ae27c73966408778558e307791f40c29d4b274c31ae7289f3acef0ab40c668a1ac62c2a7a4a454a289ea764dc20653925052d253ad0b13b30c4947794f20697a6a24a9982cd450c30992bd3d1532be9283dcb34d44f44d8bf24c1ae33c8514e4088b2068d829e514f30f335c266a29ee30c8596626e3545585da8a12f266a298681835d55081ac6c293b29e51461a6a1124f41566b95e27a619de8f8a3937083aba2ba1c5850eb5842ad352261863acaea7a9182baaaa4644ca7a5e1d618ab88558a74d52506ba1e4ec3ad3320ea48c294945539023cc347ce509995e29c6184f8a74fc0af23cdb0ba47c8b13a09f2fc27cbb09b93a2fcaf0bf2ac5383b8a70f667a0612f14e30c35c3baa63a8510751541c45d2cc24c618a71560ab27c539761565782693a7783d8559de0f659833c75a664ec494599ae29c9f0759de1ae1267593b2cd2f20436c23cef0f72cc2ac19a998559d64f83d83da9e5787b81ca9e598598ab19e47c66aba3e85183d9662ac46c4795e458558bf0bf23e35d031de308204b31560f64784e8fa1562cc778db2fc2749f2641562bc7d027ceb4ccb30c21ee2745789f2652f05999a2366b89f29c6d08f91e29c4cc7b8a72ba558c3067937286819070c32bc53881a3e14e30c61274e5464c9)))))
(br 56
(br 124
(k 9 16 0x17e8f85fa261de23d230f70db2b5193341ee59a8a15e27a55a6e64a262cd5915a2640f6648ab1661264e48984ca325699a19aa288989909923266936998334578a309e9a65985189d2fc31294226658cd1ae14a272518cd2fc4e4c51842362b4cd1661aea282544e95e264a286795a9982cc579a6334274bf12e5285f8c2a783146587988523e46c4ba9e232819392bc5641922a97e21c1929e9352725782bd1f17e27d6d44c31418a94864a322a84135c2fc35cb30b326d4507b89aa369b93b0f711e9188ca0e42c4d51311b2ae1268c86547ca2855a72669162da13b43ca51de51459c2bc9d9de17e9f84cd6315d4ec9a834ca54e44e4cd28a83a462864d51b0999550d32669c94541c4cc2953909d4d50f1330e32bd570cf14541d1b44c4f41e69eab23244c8ad0991b2b689e88f13d2744b88529426435ca54a455ccd47c39c4cc64a0e35c1ae528ad4a410a5286ab2a564b6a3e19a3a84f89938c2b4cf464c30971134bc33c34c5293343c2646283993a2b2578a50972ad1f12f23e64a7a16626628e71a269c86d89c9ee15a2bc8f9c69191b0b326e26e628c29de20443c9b93a17e1864e8878619ae51cc547c4680c4bf1663146194a185134ad4a509)
(br 116
(k 7 13 0x26a0ca729864c86526a4c8450ba5f84e8fa21427489047caf1ca4e872a124682bc992542bc4e8e50cf20e15e558948850d70c4855c4ae86d8e51de2e2818b24d4bf1f412e5f93225233c21441c9327c42c40ca335c42c24c8f90b23ce530ca50c30452ac598af0490aea521894a14a4249d0da03130c3eae22261328a884a1e4a98a053ce525c3945515e1e423e498625288b0619ca2cc294af21428c224af264c9)
(br 108
(k 7 14 0x13230c0d719221c39a3e4dc8c95613526434c9d2fc12e4e971099254af27c12e57861946324e5013e8f98619a5f867a26558399ae26c49427cab22635c9d0e70cd2fc47cc30c91866b96d28d0308b40c27c7333c4984095610322ce707525c2fc4d4d72641ae2582892611b0d744c930d712c12d1f2644d4728ba0ea2752330c2043e8d321439c2ba879862724a98a013cd71f47982fc7d27a7b945264b6992334b3)
(k 9 19 0x1370e343c47ce71ee35c16657a7e13a5f8898aaa364a439d2536c39c5985788b1466185f93a25e14628e69a3e27a4a89d314ef027443ce34f425d2930ce5091a726683e8b30b32945786b86d86a8fa5f86b89cb5a668da1ee4085f8d52543355d13913e126ae9860ef1ce126478d709314a13a94a3e1943bce330ce54642fc3942bccb15a14a0db27452a5209d594992fc6680c4db31414a5f8ab19e314ef424890458758a32ac5791230c33cad13219aa28858ad0ef0992cc72a3e8482bc991f428c8c8c095e07b91e578890c42bc770c321428c558ef13e8f87289ea169d9032942bc60411f0d6a98933dc67a32598578a98c08852bcb313721615e8f91610a28d5d4a415e9b93b10f1373dc28d072869490b2121373dc9490b21e25291a6644c4649193b4f4db09991233d0302bc61a322248f10272ada0a341c7b84f86b86d93e51a1e46c8991926a2cc971331ee669260a31ee9d90a1460d74e4cd5942cc9d9ca0c328c2fc518c33943948b0ad14a9a9961234e40a62b8891269492527a3144242ad331354949791b33caf067a8e25c6b85598a4dd0360c1ee47c6d2bc36ca303995e568579ca8483687595a4d47290325c2b54504595a408778399732ca4ecad206204cd0948db1664984f8ab1667b8499ca3e8758a331422c2bccd224394139394312bc66811e72b024b83e93e23e062579de40c13361492a529a94a3d82b444c569de1ee4f9d613e5289c82523e8949b64c86795a368778a55c42ac94a6a5788ca0611e07b91e36c992bc458529867284b8af15a428568529de40c232569455c433c9f9562044953533557103454c9))))
(br 40
(br 100
(k 9 18 0x1dc3942dccd0bf1ee518d61f44285248d8ae464af0c219a11926a3942a6a4a52578b71f435ca30368e517e2cc7d19a429261ca1cc818790e52145245d364424c52641d64647d226176a2830c8997640c590b71360d65d83595e0e60b2428359165f88f0a640c40ce52bc4d9191092263bc8c9760eb2fd071ae1de2327296e3eb060730eb21e499de0ef1f48b0658d722626643c819b63acbf27c2149b07c89f1cc0cf1f47336c7295e0eb1491f53313d44ca28464a48fa26cc32ed5702dc8f1761ca65a121022bca493651440c4642b9762322ec870db35c33c9b20e23225243cef2dc7d1ec40c6da2a4e81a877813c8f5743c89913a0e87d023d2f08f22c1d4c313e0c24ea320c2584a28ee7289481d4d917e275794d41e4e908b16d1f4850c50731dc30c4583b89915cb303a86730c8487710e5f813c27cbb2142d87909d22c3b84989d11610a4f8d919e398fa1b230c3648506d98651830d572748f164a5047841ca530c4094610a1d4af0931ee0610f722d1909330c4649924a3982d16124a4099a19aa282fc23e4f8ef30d4908122c9d2b42bc27ccd0e50929964f82b8af24c2bcb709f1024d8a509f2ec7d0af13a13ea283bc8f13a1de2bc9b09d0f20ae5793e15e5b8fa0db26c4f8a333417e668518bb26c5685b9d630810a5d8fa52a660728850e63e95e0932bc3994a26c2bc9f06a97e27c6d85295e5187796e4c84e84d43dcf946c8f9290ae204cd32a15eb6819a8d92924a578811aa2743a447d5b1ae5b8aa10a40c66a8a08f2bc4d94905793e1089d05a07a274bf1f426e4a49a91b0e65794a15e26cbb22c89)
(br 108
(k 9 17 0x3b87d09f0ee1f4b71861161c64a49f0e65f84088926c224af0d710a28a14510a2244135c3947d11b26c175092dc19440c8b10a1f4bf14905d0ca7c87d01751f2464589490a2bce50728fa41c7c94927c27c5f91b40cc305789b0fa798e31862fc2dcd7334990e713e42444c1ccb308b2361943d8bf35c1f445a0626ccf1a60cf35c8499616616641c932b21669182143989f24c27d232b25f98632a564164408ca959394850853e435d352121f216435c9f0f92043e5671290b34d48b1ccb70f90992ccaf2741a65b8cd0a595d2724582046b9462bc4e8851f416e2764248713e2bc6b8fa0fa2248b2ec1f4993940fa7282745923c4d8728ee23241c47c8c9ca4598613e2ed350d711310f35c8b07d1392366b84ea2626cc30d733435ccb0d7265030478a78b2af88f42c5b85b8822bc2a642cd715c2069b93b0731768f9ce1ce067074592048b04f854d130ae6789796e153424f71251466b8b213a1ee3988b176408fa2ba11b33c22cd71ce1ae8f8b2206728af0651c6879862160728ae1ac870652dc35d0b34c798e70e50e54f4c3264b329405954c0f243d532644083993a132a496608793a8482cd0913e4c9293e411e8786192535c30cbf11b0d7494e740cc5)
(k 9 19 0x1aa1ae5b8274412fc08b3944d8af0ee1ac4a893104c307596e0a32745b98616e578428af2fc7d040ca30f23e89d3142fc34c164bf54c978739ae2ba6186984e83b9c6619ca1ca1ae6190a5287185793e04327c578d71cc2bd0315a6683bd5d146ae8bf1162744a8af43c164b3062a1ea48354b34e41664e8b70a3314d709d16e31447cd31392bc9f08c87730c30c308af274e502fc9f1648c83e8c536c4dcd7334334ae831452aba2bc4e9de25415d2dc4ecbb0c434cbf1432bc2c89d36c3142366d976a486785d99639c5289907b14a579ca44a1214635411a1ec4f8871ae5d88495e1b65f93a10913a2bc530bb1844a4cd31427416e4e9ae212354899762bc6691605a08b1cccd2b40ca728d310a25206b4a51f06b9ee1ee4d84d87724c2bc798ad2247304983b11256a366681cca33144e82925993a2922743998a13a4f4b71392bc126629a61914a44a4d7335090b711905727ccd166a29321aa18a5b86296627a132206618d72cc232618d72dc4f4b09191091654527415c5984c93e668208990ee1ac4788912a12a6288493a578448cf04f8e6264cd146274ad1e4f9026c5993a2b51304595a314cd1ae14618a5286981e94a214b30b7334990610cd22c4c9120d73e54924a1122642921ecb319e26c16e6a8db19e448cb2742eca519a8485b8928bb1962cd090849667c866899266494a295a31529204116a281b6a29a63949315e0b734c184a299e3c834c72a8a4486186981dc9328c0c4af1e435894839c659b615e4f9031ca188ad05786210a72909085264bf224a508b00c533097862ae8fa529092ec1e4528bb0c2224950b70b316e0e60ae5194a8784c93e1467584495e0311f4bb314e9)))
(br 48
(br 100
(k 9 16 0x4588535c2325199a0933349b22428c41cc308b35c5385397614e23cbf1125288994502951f22ca79ae4cc47cc319e2268493a0878bf32c9d0658bf25e41c9d3ac13a8c85f94a6189d8f309d30ca711317e3dc4ed070972144dc8b2ac216a293b22622683909099a0e14a5f9d61d67b9767284fc87a0e2867b85583e9ae15666856946156528478971ae618448cf11e5d90a176394bf161145226ab84e557212335251335245251513714941d190c511e43c6ba763b853ca48a1a2a8393d13344c33c9e8e90eb41d1b30d3b46c4d93f14e4cc4ccf707b53c2ed1309fa0e6b8a497e8c92617e30c274ab1452b4224569ee146146464f913a5285f8ab394cb36c3ac4cc97a4a214878c30f709d43c8c8a39d62ec83913119085515330eb266a49260a292e2268c8a49d697810aa98934646aa664d42668c90710a94879a1e17625e75842a2692aae1862ec558558eb0ab0eb3a49d19a9192f1330ab14e748c30a735d194ec22630c9193a2264b86189994a5d830c8b3351f3bc32c25cc307b08f93a29c29ccd24a5688d94a23e619ae18655830c30d1343cbb0bb1452b42b45399a2325299e0851365589914529228a8c8678a71d635c4d4c329e3e93a1331864e95a15a6682c885294ef0d70454c314e4cc9d11223e30c43919265450ab44c10e2ad453ac2ac56ada15a12621d1b09915c22c733342ac2265593a29c7d1391530872ac4ea3246c448b690a514a52fd03)
(k 9 19 0x4693a31456872a92d089514a29277818a6d8b711415a7792a15a728cd0729a615a47c4e98616e6683b871a3e6287797e2ca1e61a3e4cc978e7614878d736c3346daa62464944bc8f9deae89188f9de4a84ea7e12312e6189d3942526b8e55959109296e448628929b61b65f827472a3e61a9216e08b52414a738a70cd524c506b94a34c84945085334b7109354db0d339409d34c4b9ca4fc3948508b1dc35cdb0db1ae22c2751f1caa48528ad23e21422ce5254c30699b628c4249d14a334bf09d0a317e27446cc30a717e4a8e50c3214a50ad3343ac47cc319aa2a068c9320cd1466188495a294424b71e408d1562b4bb1aa2944a8990ad395091961de12e36c778cd1128496e0d725c4e98a40824613a5294e14a518c50a7254c319a28a35c428d50a71c6528c5093334b296e08b274878cd010e51b022751919a4249c836d09524c5077a7635c669a612323299ac64ec9a820a7a4e4a513d42414a8cada0b211627a4e9caa284ea921e6669861ae28a23221ca52744248b0799ae27a4e4c320644ca31455940b2949451455e48c99a1ae156668a3524bf2642943bc8f839c8d2746b976132176849aa109274cf0a50a52eccb04c9333cc4699a09935c4d96d0211aa84828cf31162ec5399a294bf0a4a126291223e1e69990919e13d4244a4394cb1a6528b099a55444852913464b70979ae1ae2868588f88fa864594a3024ed330465332951304ea3e44c2753d424424d5044a66424cd2ec1162a835c4e897464176c08d34eca519a629027c82dcf915a32c114c503949d35c43cc50739de18a6da120d726e214848825f96d0eb17e1f204b36c439092fc9d5149904d44d4d734c9912e394429862ece9))
(br 124
(k 9 15 0x11e0f225cc50b713a25c9491918a40c8f9ae5282526b95a2dccd02dc112648c5564325454cc438ad44c6b8555450b728a4488f95a16e4c85b93320e53ca1a52668a621e12e0b3514b729467854d1f21e51443c7790b09741d2911f44cd712928a4d8524b6a3e23e67847c9346c4fd2333418a2a820eb0a5216119d3d0c50ce8c84f4bb50ca509ea2614a8cab212941ca194922647ccd5743dc6b8b493d314678c906b91f29426e9ea265b8ad08d3354f22c043a865d8ad11e10f34cb30698b23945b82c93d20e50cbb5140b23c89d31434c19cc516ea794a28a28a87856a3e26e1ee2865da3e2868788fa0623e8594a6b84646989199642c8791f18a52ab253827473a3e44a3e34c6c96e2cc658c904dd130e72ed8505689d12e44b1a99a7a46c918528cb19a0cb614ad17614a2b4894a44f55506b8cf21e3dd371de48c48d1327ab089b887887976978cd012a5d85195a33d8f2d619e32d0f0bb334a3b5a12f13b614ad2ba1769e9656851f52509)
(k 9 18 0x27414e274d716e2b4d307907d13e4b84f81f4d740c9d31423e4e90b1160ee07354c5ba3e24ca49a6848528c516616e84a522926682ac7d06d835cdb2925d93a2946985b99e24a2eca499a176558134ef0bb524ad19615a04d274bb06705528ca5395092240990ef22ccd5b4b086b8b31f4166224cd1969289288526c29e4989a9967585ac459251452b4d71662ec1ae8f8cf25249447c4949f2ec8a99a0bb0bb27466a4a20e8d883a2a75a9214f35c2ac5d8fa4cc928928bb25e16ea78678ef0db1de3ea6689814c971071ee5d84b88719628c6b93a07d3949f96e1032ac8b1661ee569d61561d61ca5b93a126599328c847c499031466b94e09d2dc2b49d9d62ac5385b8cf1d69f83589b2ec6584b8ad0f73345d8a72cc0fa24a5593a464db03bc3b8fa1de8c8a712326c9d3950932435c55869852a6a42447c4d50b1966686599224a24a529764f86584d8a288ca12528294d335c648992dc099a0e47c798e751425e3ea1214533d13094aba6b88f94e529767283ccd719a6280a527a9b873a366b91319a1ae29d251566286b813e8c89b09f2248b12f4944dca70cf4cca51330a5494cd2ed0312510329c2dc7d19e53c3d0b673a066b8bb22c22c5713705747c1653d232538a288794e99842903494a509f8fa22c2955344c14a9a93310e1f48c89b2264a8698bb0b74fd0919220644ca989b31408b33d532064d4cd03d2640fa6789518a3243cc73a76335492ccd9))))))
(br 176
(br 64
(br 132
(br 108
(k 8 15 0x949a625234c92a1e27e43c4f9c614e2165c84f99e27e13e28a5ca564f4b715614e649ee04fa562565c87ba760a525685a6e3254509f0a51563e4f70a394a638a39ae21667a4aba81765b8d318e8589b99e2564fc5d91735c166919173dc4ac2dd2722e22e6787b8d73253d13d13745c4dd23534f73dcb913f31c1ca65a6e246678959ae32416e2952b2342dc678c94f44ac6b86ba7a4e82e4f750d2906b96e1f2678a50a793f61cc710b16654c8785c9c64fa4a2b814343cbb1ee23ca50bb33c294cd10f21627c7b8d72e46488b867a263dc6996eaf82ad0b23213e8b91b21e0b946c9291733d49)
(k 9 16 0x12342ceb1ee33c718718c91ae1c667a4a17231c4e8cd2ac31c49cb736c57c3ad530b7172898639c69e8758f72e44fa165d8cd18e15677a5633c4ac1764e9b6878348ab1f24ac6da361aa2ca5c8cf46436c678b918e18e33cad19a92a924a431c16e778ef21e4a87d12323cdb2ec3bc87a5208f36c778cd224858478ce9de12aaa8698ef1b6a19ee1761de5b8478db31ce302aceb3244a4db1c634c36c2985f06729443cd511e1b6648a495a5d84b8ab14a668d21de13a758878572922467597628e1663bc4784f90f1de23d472ecdb0879a631d0b12b14e34c29c779b62ac45c9191e7b87b8ef38c774ec53c17243c648a18d72753d29e9489ea2645c594a387b85b9a636c63a162cc43c36d3b2ec34c3bc8797633463a92216aa86d93f18e1562dcef0c927657c6da1e9e83bca18af9ae5c89d14315f35cad16694a560f74a4638bb1d25545987ba8633c89a4612315353cf71c622e9d8ef19e13a9fa3249810b51435d3d43c9496e27c27c8797603e8e953cb717622e3e4638b30b336d0f0b313731c8f0bb12e494948e327ca508b93a5588b81a527294919292920a539445cb31f29b99e05f53c1ec3e4b743c498ab09b9c64f86b89b9f26795a05249d2ec8935426e9484aca5224cd095856a1e2564f88590f39445ccf0cf36c9d324cb))
(br 124
(br 139
(k 8 13 0xaa0aa6b82ad131a4528525372e4bb8abab219e33d031662266c9ae29448cf71de938bb86ca961ae938778b344d2b05d8d7166878879a623d3b02ec872cc958bb0d92dcd709329240c9b0bb3949d07b8959a66c8b317611b21e9b92b32c18e4f4b312321e5da7652835c9d16e24e5d8b33241764ac8519e35c35c6788998e3dc610c7215652ae5248185252b34c72a7a11e3946789708b34c892e54509397634c18a81816cef2465d8628a2a5669a8e14f4ac939ee24e67a3214a18e13d42ccf2e4778638cf44c21c4f49b1728189e852a7665822c638a7294568c50b32749f9031632ec31cb935d25)
(k 9 15 0x4ed2709f0a519a20e42cd74a48985c847a0e31459a460b327a9d90349d8f13d0ab13e10a528b74a42dc899b29f88d862a4e2366699e1762cc1ae49894a7640ca4972364224c913b24e62a1e16e7b88199e38c40cc52e44e8ac94a0d92dd3513513a514b3093a6a5684e86695a19a5b8338ad18a50ca50b31a631c35c9f0932dc214cf0b318ab497294a9e10731c27e6385c8c741c13a938ab35c5f0ad166a786c96e09714a14a4ea8a04489d2caa2a566b86b8b914a94a1e2522568c9130b349c43c8c91325c2b5230d72dcef05ca52236668a190349ccf5ac31c438b32ca40c294478458529762acc50a52cd3b1361de0ef274364c50c5295270a555d5905b98a2cd4f0c70af8d623cbb0cf2cc564c90692b51307116e1962dc8f13642c639160be598af9765287b95a09d09d33c5289b11e5d8d20f31a4569920731a4184a512e40cc535c1466b86b9761270ab35cbb31449c3dc9733c2b219c8507b4ec8189f31cb94941e626a658478339660ce62823d5d34c494ae90f32c27aaea869d892891a8aac89d8659a62762146598ea7879895a8a2468389ea1e6c94a0b32145285d831ca512e628d51929d821cf33643cca193628608727462ab281a4e06395a12631c650c740c3d15915d4ec4ac9e8bb51434d2924e49443ccf21449c28a429aa0d52153b14a081a7a4953b3141ca428c50d325c63a9e30972256176778f724e10a1032745d8d21031a5270971664aca395727e52a4a0a55741a52509ba0693840d275150b0d328640c30e5950b0d94d4948658d957c5ad3b4ad0f35ca7))
(br 116
(k 9 15 0x13524c628cf1220eb172558b71b233d5d0cb053cb74ac0aea79ca6c8838188d928c39912314a504d9762e45b8c732423249c3ad2914544c5150f22a5b93a27a54c4f92709daa68d91926a13b18a2ec33cb943c35d1b09f3ac1b665a4e9485d8c919e2cc3acc542c2ca48c42c67ab6a288990b4d462818ac09272b25b85986b9b2314a50b732456842cd70c741c24cef0c53acb94a54f1070949ca2765152b2062526d85ca92878638b712943c6ba7e252464838598cb2949186b9232e49399e0c54ec6794920677ad645833d0b2062ae52c42d3b0d750c6d8ef13b41c41ceb4a44dc81a3216b5947586c86b9d62e52910b19231c4a4db0d733d4f0eb4d424c558db216a28394eb14a27e53cd709f94a87a768d842c6da8a43c818ef0a51de9d85d853cdb13e639d691865865aee0eb32c9f09f2ee9d8879b217736d030a324627a81a169394e13e294538bb99e08b2cc5c8cb42c6488595a08b29489192bb86bada1726787786d9ae246b69561725b8428eb29414a6bb021652069f95756455c818d949c314394c916e34c55a769e8648538ab13e758538d318e3644f97233d490d917229e2ad2b2b22924aceb05b9ae3ad3515749d15053a8e33c294d946517)
(br 108
(k 9 17 0x44c2e489a6e2264fcb322c629072de57c8789f1370b927e9e93520e28a5294e918838838f71e622a4e0a1913515170a711345d231f44554f1170ab16645c9e8a3aced28baa0631659caaa6a13b55c55d3510f58ca5887a06c0893893aa621e49d3d12751d994940c71ae5c8c519229e35ca54ac18aae8ae97218a5d8a34dc2ba2ba9d98e4fd070b320e4e8798f706b84798aaea1646c1766b8b90ad8d729427cb95750f09f13d31c6786b96e16e9fa0e14a3dc23cc719214a14a9589f2e435ccf0f31ee42cb709f41d4f22c5742b2878f32363dc4ed072e44dc4ad0f20e33c6389d19217262a9e13d39463a4e16543c799ae53859842cc715627c294b335c648838d7314ac8194a5166668878b711b21e7985ba0e166678598d73dc2cc4f8d74fc35c2950b10b1c64f85999e6397292a5213724e4ac9d93e24612b45c9daea22eaf869a0ebb827d1712213a728c9594059927574f71e653c7d06baba1e6a798a40c22d5f05d8d719263a0e1ae1ae6484f96e29441d3b45d4d027ca998a79822caf9727b848d5d41d2906394a0f60f65ba9e22e40cab047b2a64845c59a6e678818b315335d3f12b24e14a718f713b24e818958959e64fc29d0335c9f49519023cf708d12512543c9f29e798c72e41ee43d253342cc252ac9170b321692829cf312527d4f2e41724d51b5144e99e0bb1666699215645ca990b12628c5d88590f2cc5c88d10b1a612b494f720e40c9f0b7853a2a958598ab42c8d89f83e93e929e60952cc66823445206045494852e40452acb92eccf35d49)
(k 9 16 0xd686783d57431c6114f2447283dc892ba1e609f5255d122628524ef2be3143dd3f5ac8b027cc72069b93f157206938798b724657d2b14f0ef29ea38e34eca70f70d35945d8cf09331441d3b2062564ed4945c12e628e307b1c6594c717618a558a499e19e818628f72065949f4941e43dc33a563bc27cc70c72b416e4d8a31661663bc958e529c31ca50e51665590a14a14a2242950b1661de5d85298a45807a638b3294728fa2161a4a703dd2516cae93e16e524294c50d74941764f8c51a4539e612b3dc8d8ef0d741c3bcc52ad3b0c08aa17631c3d0bb2cc728a7887a5635c48cef14f42c27c1e8ab41c8b041d2b22c53ce51de574610879ae1ae798859a627c678c729c934a443c759221ae5c86794753cb195949466829e85acaa28a3895a161ae628f71254f45750f4ec0b3514a7a169b8256879ae2ec9ea6a0cb35c669650d71ee28a6786ba1e45843cd74ec21e9d94e28a2169eaba0cf51c85a9e8d85582aceb42c6786b98e1567b86b85698e5389e9661d6274bb0858c235411b1cc7b90a9e9721d61d69298a8b8838b30ef21e35c59895a16458598d727e928598eb09b1de23c5991628623d4f0cf1ee5690a29c33c43cd70a79ee2ba6b835c8b43d2b14f3bc176aea0e18e28c6b94e498604d712b24e4d8a79d65745652532d290ac93a1171122d6b2a8a4959925213a628629721721722da949751ee1032e55d54c12694b2a5145c8d718a2dd4f0e523c3dc72a8a1ae44c40d2733c2e52559431c478cf0ad36c29ce50929ae778f614e6a8c223614f2d69bab214f48c8386ba360e524ca74a413a9ba2e1472e55d15b09f3dc27d470b959477a5604faca33c9d515810b30d20bb1a4c507b9562cc7b09d18a22e49cf727c91464c9)))))
(br 48
(br 116
(k 9 17 0x45091922618ab0ab1a6919b64d4d724e14e8b9860a736cbf14933c09529c2ec9b30c5586199e638d20d24a46798113b4248d0bf2520a26186199e1140733bc8b986349260bb21c538ad0bb33c659b62fc424931a41b65f91a0cf29cf903bd4527a4a45f90946c9d8ef1091228b94522a4a5491a435cf92ac9d0228ad186a29810fa2ca225092dc6c85b909122112146489b630c55821ca708492a1767595614e14e41c9517e618cf1a4c51231de1268b8272a490a6185d84e4a490a618a493a2281f4694d429ce5046c45872a2e229232143e95627213a72828aba4d49487d2dc3bc51c4999e30c5b9f25c82dceb19e36c2ad0309d31c1ae8588595a12621ca30eb1de32cb709d15a1492fd0b0cb2dd3d10b13a55877865a4e5d87784ea4e2e4c50ef1ae1969399e4580934f4ab42c62849c2e4eb1ae9e8ab16e554a693a8b811e3bcbb0ef24cb90a331424cad30c19e236818ef22e5c84fd0722e6188191922e6b8918a385fa16818818ee2065183b98632d2729cc9)
(br 124
(br 92
(k 9 17 0xa28d6428448499ca34c3991e2247992b09290a358d718a4b8cd08f0852248b0bb09308518a5d86b9a6448cd1a4324668d31c4ab0679491861de6482ad1724c850851768186518a4d80f48b0d71761ae6490a2466190928c32418633c5b8870f62281948b08b19cd52143b8428678cd1563248b18e0f43dc451a46294e0a30771e6ab89594526a2526b9265b84990313543c11e4fc83926b284388e16e318458931cc2152330c1ec5b851d431ae4389bb1a24ccf0bf0cf0892fc4387b0bf1de358c60878f6358ab90e6383bc6782994e17c5f85f95723c6916e05a29c870531ec2fc17e0a8d64991607992321e198f621c518bf2124ac21d170a32063cca70d726a498ee6493a0d74a4a194526a48c47830c850c306190a6b91612e2ec458761260d6718bb1ae6389293712551c1ac6ba6a10a9e8eeab83d89283b214498af8c316334c43c17c879120ce2382f9253dc9f94f35c4f4c522c1165191e12631c6b94f27e14e2244787e31834871069224438a18339ae4287b91e24c4f06b871a7e13d250c323c35d350694f4774eca5)
(k 9 17 0x29cdb234d711633c32cc511e638950d724c0c729ca525c0f621cc519e14a669360c70db35c6994e24c6793a18e5186284d421e33a465389327466822c51a7625c1dc8513f1ae498274933bc14e879965298610e11a314cb12a1ae4e81349d12a49831ca509b14a4e85299a4281b63b89b14ea284990ab296e16e2ac1cc2fccb08b2dc2fc72aae4eca50d70a219e36c6916e28a3599621432cd714324c424af9174ec214ef294aa83491e5d843c6788788719e4a88f2ec1a440c9d2fc214b73541b65d8b7156156b688b83bafa5284e8939760bb2ac464d74ec692061462ad493145149a8879762125f8aa91a0a3524c5334890468949352dc44cab08d29c4499a0b735c31cc50a718a1121dc4596e1e634c6689e24625248c5b21661a7e0bb22c2ac458c54fc494658a71366384b889abe4dca78ee2f8a193922e24ea293d08707531c3cd0b49445c858ab16e18a79a6e47839891a7a0c548cc70cb4dc1863188398e18626c8b11e948919391ae3b85386b96e30c3ba6a8794a24e4e425c47986186518529272464d4ab08794a5d8cf1392fc9536422622e6b88b9362da5185199a10a9280872ed4349c1cc4799a1566b94e4483152513606290e2064da4a22e29c7b88917e6b8c68bf14e9e8d214e2ae6353d30c2269a8a49aec0817e6195645c2264788912b26cbb023d3b10e348338d70f68187729d45044cdb0ab3bd3b077a769294d1268493a1ee10a9e84f4ab0a723c27a479861de5d8458bb50c32a9298a9d84488587729c5142ad2b2324d4f70e508b274214c74f40d63b8bf2ec2744ecbb315570ab18614e798618f30ab44c959ae6c8558730a321e47845a360bf514f70732eccb294c9))
(br 108
(k 8 15 0x24e1472ac9185b8c50452e4468234b714661844c799ae558234ab0ab4d4114b916e5f89522c3cc19d3f12329a42d0f0be1162dc116879ae1dd352952b0488c52ac324a71350ab14e229720d722ca506584e4cf2eca517e14a6192a8b82e442833c851144888d192ae861829cbf1766484495621e468a397224a67a921563245ca6a14927a6192a8184293921eae9490fa23cc308d14e6682ec9b14e678a495631435c9509393512b30c49c8990706b4d4694e41d5890b184fc9588f62d134e49e91b5c48c92929429cc931c05743d0f4a47b2e46588391a25223d0b1762724649499e52849c11e93a2646c46517095a528794a6181369487ba3238c2353712b2528589ca0e5296e0d717e524850ea224464cf08910b2148f08f2544695614a33c910a986592942ca510f30c5f8b70a510330ca70a51172ac89324e5)
(br 100
(br 132
(k 7 14 0x12b32c8b0f60db1ec5152b27a3b93a0ee3885696e3bcc293a568948e2958a28ad2724f51712b31c6d9260d623c791253143bc2324984ea760ee38b0a5c88a14f5145a53d05189d15a959190a715a9c80be9593a31c77a524984a49d15a9d89e8274f722c518db32c6d09583e8bf2866582fa760cb50ca70959de32c6b08ba6e24c8f274256948ef19e0cb26d0b0eb1b63bd3d29424c9109316544c4ac93a162442ecc31dce5)
(k 9 19 0x2ba0b940c1e65ca56335251031de0c54952b1869d8638618ae9ae53d2b42c2ca2ba53d0f42c1723dd0b063a166bad6a28878878494d721e21e51a564ea6a0a729e6b87d4dc1268594309d1763acb1891494618494eb2769e9370b197221613a5c95a30d3545c21421435d3b1ee594b90b91f41769d8a72444d89e85fac66182e49d9814f47b88b98a758cd0b58b5a6eb284ad6b6244dd0b2ba27a8b835d3d30d451652163154f46c31c44c939761461721724d849ca722e26c9114a5d91618e3c8276878ef24e45c8b08b2ec5298a11322e1175249b14a5d8a358c31452a7e24e44ce510317631c595232262a68b8529ca6785c8919561174ec65a4e1173acad12b28c246a994a7ba72116274538870779161e4b90524b96148f0c717222c7d08b03e9aa6d9122942e42b45588a15630c15a669b631d490cd1863690a1de0b912b1f55314a27261943214539ca1d620e35c294839b618ea498618e5386b8a522c36d4f13b50c2fc539ca0fa2fc7294f0db29c2fc6b830cd743c8b0bf14e2e4c74ac48c276879863acef24c2944e893842d2729c294c339435c52916292b6996948538b2a4a176172a788f35c3dd3f0ab2fc8b20e0c53ac5f8d745c2728199e206594c30f719a2da948c5186244db0959ee56c27547252272619de0538c36044ed4522e4e84295a63a920d22926689490a1f4488a513ab8825c5190a1d4628c3107114818225295255d0c70b7146214489162b413a31cd7122538558a49ae244518ad5b4524cd075a928b8c487b94f595451b41166d89d1e61267b8c722e3bc67828e4a55d1f45148d90329c8993b1ec17213a5b8ab22c5388a2524fcc339519))
(k 9 16 0x252314568da0a217e2eca53944a86788d05d8a26da920a54a46a9260629de678274bb36c2eca509598a2b435c568da1ae4a95634823cab14930c40ccf051292778b71aa2921a41de558931862dc8509327424c618cf2b4450b708a63824c5114729456cc33940a508b28d352062889aa9235426cc71e45d88f0b7103214a493528c5589315a22810e9aa2e26a8184d4c3156a484294926a778458ab15a2282293504533cc71a413b29445ca71e62ac2ec7198624da13953903c84993b274450274b70e32947709589596e289267284e84ac9d0fa28c51525090690d709d0fa9a9860c34e4930ad2944d4b70a482b54930c558d514a2dc8b0568d213943c931569aa560c31a4214214d514aae84d4558d226a61a9212604b22c6190a2b44e835d3b4d419e42a92229de0d743c18e35c85a562167b863a362be4ad0f24c12634c56d3b29414e528722ac4e4c321421e35c93156a49ca949720cf186288d08db0c318aa48618c52953b0c35243d8cf1aa3b836c775942685689d8c50bb36c524bf0d511e2b4c3254690c50c33545686199e0ee5f8da17e2b42b46d17249823ca515a13d1c6959372fce542491)))))
(br 72
(br 132
(k 9 16 0x126458b30c527c42cb5986958cf0eb06ba2e33d0b4dc1569b9de1a61665648b9868788b8b319e8d83a89d09d46cdb04ec7527ad0919027c5168446c4ac8c8ea6d827d2b3554909f11a24da12460e4c30ef2ac08927c510726a9722b413e9d9570932ae288d9294ac86c8bf0c314a1c64f8a49de232524db3143bc528a49b65d85f95626e578ad1a4272598719c65246da5624a8586da320ea8b82bc771269198a2922926d9aa0cf294d915ab88620ab4dc958256a4a8e48c06198a95a9229c524bf36c3ac4f4c3294770c50b30a30f723cbb36c1b63dc698ab4ac898e335422e959230ef49c4f90f30d3b0c31572324b84b8e346c5d92313d18627a6d8f70db554a6a4e14a2ec7185298a355392bc14a698ab10f38c7b9b24a86185f93a1a616629cc30c535429cc909d2ad3b04e97e069274c30692b21aaa398aa485385384f4c328c598ab0c32964ea5628a33d230779469c92618656891864a36464315251531aa22e44d650d536c5954718626e9e8649561aa1aa629c615636ccf4e430c538c512333c7b85391927a6da4e0ab49c45d370c946c8c92525caf1b422e1b2a3864aca9585ca9213744c779170c346d1910b19214e2ae42cb289e0a5172ab92e5246c86195e95a7a22e30c4acef4ec0ab36c29c15a4e95e1dcc31ae9e90b13d33c4f4d949ce5)
(br 116
(k 8 15 0x3146d84489d18a2ecc90ba23455817e33cc92246289588da6a2369d9274f4464d917e8387710733c4ac8c9ae27e2fc67a6e17e938528db43c4f4679de24e57ad611b33c2cc5ca1623262a9e458839370db2161929e8894d4a39655141129a9d653c35c6d8c94ed1b0d31b60a52fceb13533d230a523633d0f05ca6a0cf1a51b0eb48d1511b12313d36cc90ba16626a9194a1b66786d91a09f40d0b49ca70b31272fc6985f86b92733ca50fa12634c598778b31b25589d08d27cb903e93533c4f50b3242947583e9a636cc50cf18a0b933c2fc9d18a13a64a7a0ab99e3ac698bf4f50b22c4dc234b304794a628ab1272fc214b90349032bc72935324a745c095464c511718ab283991b0b910b23c8da4e0bb22c2fd0b4ac40c40c8b8ef5c49aa4624e24e479234ed3d08b867a1615627e3288f35ca51032265248391a21641c5d3642bc9f927454c3)
(k 9 16 0x57467861ab218606311a52492825a2e1893568424c1124fb4219e1124f8c311724d4908b8fa30d150cf4d4514e4728818314ef26a4f44ac93a1e44c8b12753c48c4ec8197d16b595270894d4a70478d513d2ac4f82ccaf15624c8194e36a2e14e4d4594c530c51cada4a27a2cc53c81a6e2ba1ae8584f90b29ca78b289d1f413a878ef20e46cc34ac1cc5ca7233269446c6188d94e4e94f4d427c33c5f8c52ca818958f321e46c42cb2a066b8ac94f27e59867a0e0d74f4478b318a33cef4941d430c9da7a24a1761cd3d2744f49c947206274af05d9121869e9d61454e49d9ee0af27461a6a0578ea1b48f0ce62a2ea4851c7bb0a35a61539053a72b2849a8a11611e3e945059a4e4acf714e729250c557427451ca785954f3dc8b09f29c53cc52ba13a8b92552461a326488b8628d22cc1c867844d1749c34252a5614a9192a22651417e35cc329e3dc43ca54ac81889852a568bae232422645d450cf1ee22e6b84fa562bcab12b2e535093a7a27c5994f186918818d328630d1710f45445c2e42ccbf30d1309c8d2a4e598858c31a6b3861aaa5d5254d414e9a91709f4948ab0a0a745c4fc2cc81a7a53c4d48ba2691ae219e07548c29d3530c62811e61a2619e8b845cbb18a9b861a0e38ca522a4aab20cd4e44e4c305d94a14a598c317e2e26292a2ea11730cc519e22e52852a0eae8c90c90f672a3213530c3a9170959264f49ab120ab07d0931d46b98653d2b5c44dd590b922e0fa26a4e8ea1c81c9590d74d52513723207d30d2b1892b240d2517446c3cc8d855a0641d251ca26e4950b06b8aa1661ae4948b10f30c754d430d1908d9861162ac174b30ee27cd745cc9524d9)))
(br 108
(k 8 16 0x3e433d1709a862956349160af17e1ae24cab3e50924a2ac91956459f22fcbf27c27cd33e49d1251742127c92617e679122e23e87c90a1561ae8b855a122125791a12915912924c1d52327a7c84988b8970e645a6a0d74d48d087a527293a618ae8692b204591a11661a56b893520608b234559f22cccd0ab09321421428c558559660fa4fa5222826d2915628c22c3487927d2309718e07d41c8b0d246820e948cf1148bb42046a7e1ae2ad2b18e9486784695634b0a07190b4a45591645c1ae4e8358d7234c34d41663e84e8f315633d3513518646ab20a330c4289f394b911724649c60539079a4eac81263495909f0f6919864e80c348d393148b1591f42bc314ab42495042a2e1140af1543a85590a4487b99a459091861f4c9)
(br 124
(k 9 20 0x4498a2b46b8428893242346785584ea6a325692e45284e8ad18a3153b24c639722fc678a38e318a5789da8a32c2e5031453356b09327643c93833c4f82bd3f2064997249c628494b92b42b4cd0c464b620cd1253148915a9c86289515a3c8a292913a1260c52bc8911a25413e23240c932e49d6c44a4ad0950892b4628f2127564a28cd15a9ca9e45864848c2ad07214449720f24e4c509d972928a55743243946989d4f4448528b30cb2bcf7089a6e49c9c99e0cf5a433c9328e20634d0b0933dcb9063a7224e9e8b93141392ac3c98a274314c915a13e42c9e89299e314b922d1709307327424c8b0651a64ac6b90a246256498c540c1922b44ec4f93a15a17e4eaae10a81972126628950851352564989482146755c658af1ac3a89e98a38ca55a4126126ac93a31416635c931291ac26c9d13d314a51e414a7192918a2553930c2169e92305197e2526b84e9de1472fcb29ee19a1724eaae9584e859a7a4e44ad2308f1272745587291633438c9e94525d571dc4dc9e893a260c6aae9e8778e327a9f894a8e959550c508944c48c3152b38c51cf70b7a8e8da4a24ea68568919ee38c948c503a95633c898cd14a44871aca9c95e06198a57894862a1e45c499a61864e90b0629a66389493d36c314494ef38c13938caf09536c698628c92acf74ec4e4568cd1393244a49b8949ee314a28578d318e25d3d2942249532d09)
(k 9 18 0x2945781d4d313e28c4a8d514a274ab15a18a2b26a8ad1b42745f8ad394394558cf14a30c9284985114aae8d084f8d22ba15e2b4cf06915e564ab0e31ae246678ae98e4f88a29424c8b84f9174542248b4d445ce50cf069314c34e40934ec8b18e07a18a354678ab22c4686a85999e3c95e1260692744983ac934e4c31392bc35c5285799ea7a6a13e0d707999e5793e9a82466795e0c4b30af31c42a4a0a327c22cef16613e25627c8b0932cc27ca34ec14a9d83d31c146778678a531c4ecb32155d07d0d729424c43c6b8ef4ecc315e72a5213d06389f0d74ad5d0d728612e529ca9492614a3b811450cd54a4af424b9056a4a464574b910a2249a8294c71092bc594528fa212518429160892bc31d3d45c294849ca9c812653d392b45753d0558ad4e51703695a15a9ea1213d0dca50e515d1ca4d48b2242e4395651f4f713d1728586595d2120ea458478519968581169a86048b1b42bc15e958ef1b5092b4728550e51e41e4398fa49809730c7b94a3ac8392649410730ca542c851091262144587d33c08b154114f72bc42c850c70af2cc21e57a564fc9a8fa2b48b10a1d623642d4f3940faab93b09741d5d08393531c729860f718535d2b1ca50c77a12499721161b42e4e522529048c8b04f8b32bc77a521d6ae8499465c8a5314c9))))))
(br 184
(br 72
(br 124
(k 9 16 0x3aa321a6a791b1aa2742954508f99e2bc34c558c9126818678af3bd130568e632426c8f0d32ac2acd50d32062c6274bb514d71171ae0b226c165330d752445c4cd3d464bb0c92322268b9521ae9283891712523e4f4a523209d4954f2920712746a895a8a574a79ae1ee34c5591b334bf18443c29eac89d4641c69ca262269e844cbb5142fc6b86b99209f324bb494530ab27249444c9e91938c44d1b11351428a7b83988f4f4858389b2274c912b1926a85f8d734c4945793933c35c28692a562ba9e85ad2b2362469ea8a28a44c325254e4bb03651723625689a8a4644653f13948ccd22c11b494aa892a924e42753d13d3554f13d09d13d2cc6a8bf164aa8919d212b45c8da92a289790f11723e25687a7a0d54ad3914f4945bd1935ca709297e2ec611251d53913a3648f848d2506ba4a64aca0bf275590d9514494b2aaa5340ad0bf5bc732964e8d309993a4acbb09d355494242cab6845d0b10b22e38d65524ad838d0b55443d4d0ad47c47c4fc2bc9fa9a4e85352b38c5256546428645c9d464b991f2b6ac95529a0e709d43d2b08b8e74655914558c2b44ad1b23e355095253301dead9674cca18d9564aaa46087a8a44c29a50d0f35d2b12b3bc43c999452b225628a8194a8b88b8af27e21e28a8ba0638c77a4621e2ac99855a7e5745bc7309194b5bc8f16f58c35c58c9d2262fe5ad5954c25ce305792a0ee649aa8fa7a2ce27a3bc8994345c738e306c95627aa289e9aa38d2b10f047a2e9e93f1de91a722aa52419255aca29448c3254927415689855ac69e83248f13d2742752319e295530e723e27a529c613a4f447c1d4ef11f4f5330754e559494c3)
(br 132
(k 9 18 0x8faca0715b4d90bb2741aa4e83b83949d24c618548bb48d6509a0e330c678bf12b2ecd964458ca596b10f0bb3ac34d1f4bc3425ad1f28e36d432fcdb31445cad1aa38cc31c61de5d97d1b64e88b88f96f28e5dac61b228a5f49d0e72fa36d532cc2ad0b4cc3425951f0c325e2ec2cd1f2751b0bf0a92bc22cab0d524c3149f16615a13a6a86a91713e49899a8e5d8858a99662bc2ec9d0c52fc1d41dc4998a6a9b609d52c274bb0a317607736d6f31418a6a92e2b4c34ad490c328a0398619c6629451aa43c2fc6151f274bea921b289a6613a91ab205da564e86c84ea3e09347ce74cc6488b88d84ea5613343c9f8e3314db0bf47c28e42c8b98a22e12b2751b2ecd5095a2e46c4ad0f12b4fc2fc4fce305d4ac56a3e61a921b6325235541663251f0618998af1868f93a0c254a922da899235340db55c2a5490d52bd2b07b8c52ca9583a9650d5315490f72dea7a2e1c62bc5bc2ad654ac4acb3b3a1eeada4619d24c314314e30ea578c28a919d3256544d390cf04398a0f73144e93e9f82b4548c5524578618af29464a56156165524a947c1132eccf1561c65f8478e315655c4e9861d62ec4e9921c62a4a495e77838c2ec5fa66779ce0e74cc3bc739435649f89794357439c39ce31569c88f8e706798a2583a902a49669283a830d332962ec38cbea464e89989faae2de8f98a25e1a650c5794745c50d1f15215230c64a7e36d4d12325eae92b0ef2ba928628c95940c32ec9d1252ca5f852c23e52cb3186398bb274cf0733645486187b92b36c34c6196f47cc55241ee6281d657aae36c36d6519e0db315491ce478b28930c91d4ab06786d9ee628e712b594e34e519)
(br 116
(k 8 15 0x47ca7036c9d13d1a68d95e33d4f0a72ec274c50c919e22e698778d31f43bc3e87799e5d87791619e42c8a8c517643c4649a8fa22cdb44c1a62ed4904f4d35252f12f22e8d853c8c916232455174ac9a8408a50a73252506d91e14a29c9295651433cc94e4d70b311b1332742fd0b36c36cbb0bb24c22c9f0bb17e5284acef14a24c9798a1351f41f43bcbb216928929ae21645862a2e17e1668ba36649d60bb514598a314e36428cc90ef14e077315031ce2066c94a19236c17e64ade19291892923226315231b62b5530b42e8628899b2528b790b22abe88f90b2264554523c14a69847cc91234e45291e0c923c8b1535f42948fa8a2b82ec6c94a27a2954506931465045c9584aa325293513548d672fa22c4642ed3d3244d52522a558a486b9174f4538b299e1928a8d946cc3)
(br 108
(k 9 14 0xaf48c8a85353328620638c9fa46454c34f417ec8861a7a45c4cd1510b14530d3544c294619550af14522c538818b330d3d1131868a8389454d51f09eac653c38c4cc8f44c295450718fa0cf1f51313d2ba53c8b10f0ab44cc3061a7a44d171c44ac528958d312b58c7b8e60d35151313323c2545495621e1868988795e3dc739c6c8a7226a4f42752b10b0b346c4ad1714f0ab29c8ba3e64810319c40d454ac4f43aa3e4e827cbf0d74ac46d0b1e64f440d1732443cac9c66188d85389d35c7189c916272454c30fa5783e87393525e1669994f46c8786ba2e66a921494bc9f871a5657429a8f8a6861ad6738f70c32928b84ace757445caf58c3cc46c33ccd5242cce72baa78798c34f43cc818f729e38d390f7153524a7a5650cf313d40c54c95a2e1ce5349e853a8e2bca1a360ab4ac8191b4fc2cc5751711b4f472a5e0f322e40d5311e9c9ae1531869f89c8c34bc4bc959ae1ae2ac2ad390ab34d1744d19)
(k 9 17 0x11319a26629c46c45cab4f45297e10229c2062bd1714e9e99e0f73ac23c7183d04f91e328d20931b6298a21161164794a6288185f93d29419a6d8a539c4988995629a678a685fac639c21cf72ec61099a264949e84fd031cc0bf2bcab5bc2bc0bf3ac8995218a3dc9e94a28c598998f7136454af54c33c4f4f722a494ab1c4a282bd3d35421e454cd0cd29c10a66a2e4f48f85da4a564081a365f8cf1de36c36c9d2bd4f0a708ab0e53c87a560a72bc51a3e2d653c18481a3e45850c8d95e126539031668b84e89f079a9e538b19562cc9ea4a6b89c92b05d8c51ae3088b4f445c4e84eaa62ac2bcbb23692892892a368588ba2a7585148da1e27a4ad1f09d18a4fc0ea8fa2a23e8d90f06284d36d3d2fc4ac5389f23e2fc4da2e27a21e959ae23e21e95829c4ea7a47c62a2e7783b847c9d54c2c63ac772a6564c51595f411f40c9d2ac58d1b27a92986a48478db1d611722619e3bd3323e478d20eb23d7d07d13a1de3dd330e63d85383dc8b9d611e7988b9aeb7a5e24a4ac9794d22a61828c6b91f166b784ea26408eb59c3dc8f1de22e59823d17166898b28fa47c6b83887b13e458678bb49440ca70e522a29cc32ac17e266778628fa4fc0ea299ee7588a99a1251f51312535c2066b8f72562068f91611323c56c7b9d635c5345d0d707b88b524579d69e88f8ab1c5171151262ec5586b93a61aa62a62862cccf12535c35d1f14f14915e335333dc29299a5e27a0db1a54f29c47c538d730d1b464c9)))))
(br 64
(br 116
(k 9 19 0x14f12311f1034bca74f432c8fa521ce6c824d1706918e5382ac4b88f9769482aa5611f5142dd4f0ef18e36c818aa538c094f604a99034f42ec6927e50d250679662dc34a2e4e81b6598349564e8b72342749a9250a71b640c25e59a9e06790a59a2e9e80c4bb4a4a50464b70734a447d152061455ac5252529a464bb2743bc6d98e16e6c88d1f44542b4a72541564e91510329c2748524a13a4587d12e0aa519926b89592f2660d26043e8a51430cf54c2754718eaca4a07d2664ea8a16e22cac9553642ecac93345442d3544c55c4ac928558b74bc9f98e2ae9988b11b29c1474949d252454498bb13f216539ae116116ab88185baae99881a4a1254ad4911929cef09d1572dc154b309d0fa548a509f32c45415a34a7a6483bd2b0b7324c545ceb05481f4a92ec498cf0e44a8ad0b7065a1e13e5b92b1cc33c9705999e5486592b2ac5682565b85ba3e398ad0cb19e25cb335c28a524cf0a91968f98e24a47c28e39c5b0ef19c1dc974cc4cd190db50c36d2312f23e23ea48ef1495552b2ec9d02949999e5984ad452dc638bb36509)
(br 108
(k 8 16 0x1e63cc658b3644cd0e23152b27a47c21e39d2b11645d4909499a4f4a4ab214f11610f4ad333349e9364642d695853d1b21e538648fa14a274af88da862566288794f0c529d494a40a2a5e55a568b82755f0b30c92ac5da922542cca509493a294c547c314256458628fa5296d069a2e3cc54d032369e8afa5218a1f41f4c95251935c2668a84cd91514464998a50c522d3d0c94d5130a509d14a9596d0f70a54bc31c67a7ea69592aa0b71ceaaa8a03999e598bb12a09d4acab52509)
(k 9 19 0x4acb30c727c5b8a49762566281ee479762cc9f81dcf74bc2664793f0be7384784794a658ef11727c0c2564cb2dc2ec9592f35429231427d4d4ac27c92a5224a5d8aea7a14e5698e8c831c9797624c2ae9293a35418e27d173141a44f4a3899a7e8199e19e19e14ab78d545ccb44c52431d2b23e1c54506d8e72ec1ce3e98e1965b80fa48d5923e2b29f92f2ca4ad190510bb33c0fa9592f0526388f85f21e33ccb524564a28e229208a65a4a4e8b28979435342b438c9286da562b44e98e0cf0cf47d3328649443d2b2ed491841966d8e7125196678ad4a5090b30f732c738948599e633c1167998a1661c6b291518a3cd0f52413f53c31487a920fa524459969493e24a1ce8d846d331eec8873916424ad0e2668184ad10329c9492507d28a08b2b426a8194329c40d255249d14928c214998958d227ab684552b5151711753c948548fa22e99a92256a189e87d116176999de1ae1f494a4a75824a4a4cf22a3dc4a433d1b0ea45c8a8f72b54933426a0ef45d333ac8a84d93d4a48fab244c53414e314a68aa6b832d17165494494d709d27a538d211b524a68b29523e86784e9de4fc92ab20d709d31c4ccbb13e266558d2047a2e3bd335640d24e8611769284f848cf71a48b09d154314275332523e9d68c80baa68c204fa5665832d251dc4d83b8cb1ee1eea6a3205932c8c94e4e8958439ee29e1dccf2320a7274ef1ae2cd1f125196514ad424c9)))
(br 116
(k 8 17 0x22a32c5f844d4503ea268a99e19e3ad3d07790f4a43ac53cef21e4f430d172124994a1810f29486190a4683392a22a8b8959964a4af18e126294bf28a3022953302363499e578cb1292b212926652a8a5f8fa07315e34a1224a4cc849560ac9f2165251814cc8491a04fcd72fc692124593a0af4a435c3e8af22e499922265145584a422c899563483495e4e8c33640964784b8f222609f44c44c7d14a25636d094e443d3d05799e36d250593aca90a52124f49d030cef21e52a52084a569c89d254c5)
(br 108
(k 8 17 0x2521454a48792651c9a9ae26c8b26626a5151703e89753c4d5172bc314156958e64644ba120f92524983e4934f412f5349327a8c8a29290718e684a4609f5141f240c45a1e9eab22b22cc4f4ac97e9a9864e80af2753d1a43e9152ba5541543ea724d4a281e655a2628a4d4c35641865149d4249502ac61a72514425550bf53c18e1ae55a72554a28579453e5132348c99a1ce25618e2fd132ac3e88987d11321ccf06791b071a9e4991612644c3ea6645c4ccab2bc18a718cb27ca905984799608b3cc11e3e99e0ba8d8c744c44c9c8a6a326689c8c72524649b03e88b514852a4c9)
(br 100
(k 8 14 0xaf3e423e9e9264d4a2847a7208492e15e55c8f24c1de47a3e19aa28ab4cc12e2bc1853312b1734f455d1930c1de6152b4249310f32c126778851e68fa522322329493d0c70973946133c3e4314598cb15627a514f945c184a2a1211f185293dca51190a54a484853d290f742427a8c8d724c458f714a9c892a121093dd2954c7311b08b4e5450f728a1ee8c9352524949e884a3e2727587b91f139424a32ac1169c9192522526184e4cd49433c57a126395a22642419631c610db1de9e8a290942c930af2122127788b2169481747311f21c5688b88b1530ab4e48ca125784e48ca12528458658c21394f5170458cb4a5093ac464cd3dc23e24a57a5215e19642d1f2ca53c77a1210918494a322125142f22ca84a8a4d492919185130af2269e99e17e2563ac8988f54c3ac21c4592544cab1394f432cd50958919e643caf10947c3accb4a4c5049a3215e45d39454a9)
(k 9 18 0x21d391264a4c52946684e84a4c513627c314971c61364e94a2544a4ad30c186528951aa33410a52a5214a424c514510314a39c2952b23e25cc304b87313509274b304949e94a628cf10a5942692911a3546683595a0819862887b05a2345293a5784e865a2e13a3e8679ee22c08714c7294a36c46c9299e3e8ae13e45818a4590e2944303e93e12e1f47b2752908ba3204fcab9c64f98a4ac8d916498528b286533c4f83484593e1ec9d0cf24c31cd51331334f44599689840c7d129065a5233c33cc522ec09132bc4a48994a0f7495594e41c61c66582b98e09f38ccf1de3ea8a0e718431c9d22a32c48c9789f18e32ce30c724c6a80e327d572fc10e5f9ce1ce5585296624c4ccd50e732c4944e89293e1844998e949d613a4fc38cbca8a4e44e492aca0ab47c1f4af12623e478ad4a49191725e27c738a293a5290b0a2a3e1ac22c9d2ac38c739b65f8558c714a13a6a96615628a28a9592327438c24c454e447c858499b61eea18e74a4cb14505f89f13a8f86d93f4956504f9254cca592f2ba8c84649d534495390a390f14a8f9391394641152515a30873825ce315622c498ad1668f85991f1572364cc9c9c6578c89969499e08f15615e438930959266d84991333c2bc498c2a8615e9293e9c849892a46ae8aea3e09f4948b8a1a3eac82bcef1530c71de4988b4ac2bd4310b1852ca09751d5d28652ce347c47c9c94332d292aa62a120ab14a24d2b12518a2950f0c22b48c89ca2a6682b213a3144fa4a29433c7b89d45c08a8b92657a9e1842144944f8f62ac1a49310e067494a528a0cf1568189f09f32c52a2e8983088b98a464cd09c99a27432d3d23e4949481aa89a7a2b292866a7227a9495e19ea291623e08b21e14a3385793e32d39125574c51170e344c9294759427d5529a25e286b2a8a18a2fc9d0af139494a182fcaf4ac3dccb1430e34fca3a3e1de47ce74a5093e4a9))))))
(br 72
(br 192
(br 140
(br 156
(k 6 10 0xa9364cc8d31324f45f4c935a62461420e264db20645c6d0db1d622e5784c9ce33c45cf72a565054989364514c90d20eb4cc26664a2e51d3d06b9174f49904cc3acf75f4c91850655f49931549)
(br 158
(k 8 15 0x1662269b88fa9e22cbf22e26e53c8f86da661d68b9ee15e45c8999e15e324a78a79032ba4c91735c0bb23cdb0bb35c778798ab1325782a4a7116564a2913176678548549563cc678558db26445ca50a50a548c99a8a20645c6d9ae5f845d172365d83a9172bc8f1521de2268b8a92fc38845c8f1d247c8b11735c15e9d89b9ae46c5494e2a636c5498a648d223e3bc2cc236b395740c838db57454ca59330595144e8af2ae8b8a99630ba324266838324ef47c47d0322eaca9214e35c5f8cf11f45c47cef3941749530c3242bcab1b61ee17e498529c61ca40c2893a2e46293233c1b68d86b94f15e2fd6319e29e33d450548ef206b5aae17647c4dcc519e2e55d22c2fc35d1f16f1de47c990db1de9986d8d715a3145ca9e30851d4920620667a4a15e1525d8b91562643365d8409ae394a545c20e3bc8ba9222e3bc67aba1ae33c779173942949530c7b)
(br 162
(k 8 15 0x18619e574729723e433c8fa924ac918a492b53c8f8c312b1ee8b8e612b53c6191740c45c9597611f30c3985388f1863bc8b9761c681a764e83251f0c911735c9d1c60f713a3d87b9f213a47ccf1c62d645c2ba798bb594e74dc2fc6b88f986176b794707b97e23e5c87298617e5daca38d2b18426ea492b12a5751508f9523240f930c5c8c917e1b93a23640c550618b91664e8ce0f31cc958c90bf19230d650cf25c66aea17216628e41c8b9764e9a60b933c648b319a7b86488d97225c66a2a998c7861ad62042e44eaca51c34c45cbb2d623e61a761ae3dcc90718bb17e8f8cf20e19a7ba461ce13e33c5d902102b285f8d21ae64a6e11b1ee34c4f972334528919861a65d84096611b2a4c94ccd9)
(k 9 17 0x1474dc39c6ca6624614f4dca585f4e74ed03073a764cca5a560bf26433c8112b2a5470ad1861ae2fc5d8cf2e435c6186ba7652c4093a7caca15d19e3dc4ea6e26e5742e46793b5942d69b93aab94f11f29e1729b88f99e30d4b0595035742e54b2aea3819e4ea6e92838d5708b081abab18b1a2e36c578eb1ee5bc45c8f90352c274b1aae9b98a1761f2578cd2ea30a594f715d2ca3a8648cf0e61d48f0da1dc3246b0b928cf90cf18659830cf91643241dc679764084092a4e8a99672ba1634ec9b86da8e54d1715728e2bc2bdab09d3cd033153311f15317351d33186574a7a2aac81ceb5a3e3bc47d4f11f60c39c77ade56c09330d1f38c8b97d13b1b65dc5bc1668f98a60c39cd95ac2a67ba9e064932b594f4543cc1ceafa36be88a8eb0b95655d11f45d3711b11b2de29eb1881a2a2c68ba6ea38719472b6928a98bf1ce56c56cb78813648b97d1c629e45c8a9ee22a1aeae86baaea38a993b2da574274c947d2b11505d563564c309d3ac30d3b19a13a3084c81f41263993e1ec0f6499662893a204b913b22a166a784f84eace4eceb11b334454c33243ac274af09530c1d64e81049d30c699323347513b13b204668c313b324d908ba7613227c11e7599230c498c29b6a98a7a8e27615e3dd4f0af45c51ccf5f4172798eb16630c3ccdb0af40c3dc2cd7547c3dd17564c54cd49))))
(br 164
(br 108
(k 9 13 0x1ce2bc9a89aa0621622a5f8bf5ac40d151153ccd714f3dc1768aa0e1ce1c66189a8e72e430cc943c1c68787d2bd2b1450930734d4c30a727a41d3b1072bc5f9ce0e66b82e99e14e8785f8559ae43c678af3dd6b1450cf4f54f14f0a954c2a53b12a29e7c94712b4d53346c4cc9da3639c39cbb21635c81a6e06ba6e85817e6ba6e818d353c2b28788199e1866b86b9561ae648f74f42ac5f8ab98642c5d8619a61922ac338c313e6ba5619e34c618578bb35c64a0e8b830cb30c92ea102325634ac324af1590ba1ae4082e9862b2a38618d73253d0e327a9b8678ab15e0ab2e53b19a13e174c30c33253308b8adb42bb8818f31c61922ec85a6eac88babe342324ac8e34ec3dc619870c3564a79331754505fa6629c5acd729e45c0825993217e5784e89f0290731049930c28cb94d51f08713328e4f84ea6a1d41721d55930c30c3a9f21665580fa6b97e08f8e35644b30c628cd2641868d85f8c2a366697d11e1862fce31522e8598d719e1ee33c328ab09f15433c852e41ae0aa144b927cc520525)
(k 9 18 0x9d82ac61a2a57d2b12b43c15e4f52b08a92640c24d3345d6b0eb0af13299a8e11a2646186789958d350679171444d04ca2e454610a3a7a9280931647d264c502fc4d885a56a28c21341ee2ad031768f8a70cf42d6b11f30c17285a9e2063bc8da6613340c6190b1de4ad452742cc2fc6d8cf14e2cc2cd3b1332bc43cc346c22c46d2b21e53c619ae1721de2d65395d35c3bc458772962ccc30ef4cc2e46ba9e2a51f4f408da1629e8f8da15e3bc598ea9e8a68578b94ac30c5786d46d0f3141b63dc67862a669c842c61c8d9861869cb42216548c24d44ec5c85c88b1762bceb0eb15e618759ae9e87b84f4f719c2bd4f0558ce3988393e0826a84d8995140e69e93b0a28d256d3323c9d45c3ac3dc759321662fc6b9072566d881836d031e63dd772162cc6a94e14e2649f12b09f0ee8f8879662766b98613a0d25786d9763ac2169b89b40c13275aa62165985f89c95e43c8f98617e2563b9ee13623c8395d1324f85c8350821863b89b35517454c915b0c905799262a2e0bf274204c504e956a389999e30d250c51868f842d2b27629e8f9335141471d65f8ef4ac8386da1e1b62164ccc913333c1cc81864a964e84e4af30c1cc9c9a68b834cb91592c6324c30d317e2ec514c335c42c618d333d1f10b186276276618e60c34ec5d18953c19ed694f54c4ec6b8eb51d1b4f42369d8d711b11b324eb06518a0ee648ab1325785fa8a17e3bc648324eb204678af11a5c836c73a6626636d3b23e4ac3e86d8c92764c8a78eb17227a4acd745c9d454e911b0b9085a8a95842cc32669a8c217e0d71031862ed570b94ccb789da368fa6a28a9b85f91f0bf23e8196329623e998a7a369593a09d4cc0c3555a116695859a6e4e5170d704d4cf2e46181cc43867ab25c8959862593b13535c4093a07b11e6193b1ae26875494f9))
(k 9 19 0x43c99a7a4dc2c62651f18626ea293b26681817e2cd2309994a4aa7a2fe51cb1a3e4dc4cc5cb0a8b8798e72661029e93b10f2c651c9ba2e9289e8b18c8a8a2e52339448c5743ad370ef58c28e53c8ba069188faae13745c3bd1f43d3d13d0ef47cb195515545c4f50f0ef44d3308b8af4cc8fa9a206206ae9330ab51c3acae8cf4dc3146c8bf2065485289d19e30c559de929d209d1ee2bd3d1072262c63643bc9d4f5330c313d364aa86cb0a3251f45411e2de59937081a6e5ca4a0c34942064e97224a748a7963645332aa534f905c8618469729e9550bb1865c93743c704f313d58cc28154b95551f028c652e5250468c32e51309906530c6684f972389b20cf08d4f48b9722681c4d926e4f4750b91860b19666c84c9723989b8b18aa94f2e4a2a3e2ae9e8aaa66818b39252ec9d0b94540bf44ca784e87129e5551f27a6c9929a8388ce8648f75541c4918288d52e41d664a5619233d134f40933251310345c3498a54828a4a13d19424c7d1ce21433c49965234246818c5354354a90a924a1264c87d22a288b20c50da9b8ab054c730b4558e2266478369aa0a22061ce265172562c8c92e4565256144a85582bd1524a5ca6a041c9b94a8b91522648c9509b9072aa91891864a1e958594f719e9284945599e2ec40c89a7a39d172a444c1eeaca4a1154ad5328a9a9b209f13d1b45586292a3489e9523424681b24a8d2494a50af09e8b25c85494a1526c915095036a2e3488ba4a62ab213d55454d85324e907529a059a4635c2651322e2ce9284c923554d9035c654943a8494751aaaaaca20833441134364590d714a3242ec54a260b2618c209a4cce93e539)))
(br 140
(br 124
(k 8 14 0x9a1ae33c9d075264ae8334ab15b1a647cb945c1264e986a696d04ca9ab286693b0bf172b293f07391f50c8188fa7e16530d3b18d49c9d56419e1255644998635c4093a594ae8619320ca0cf22c5383d8930726193a214ae96513209a409722ba66a922ba24c5751f0b348c3dc79a064c9726b8db0b934c2e44599e17615a67986c58428448bb1b617267b164788f8538d740c55cbb19949c9d04c91f2fc1724c89d34c266299761ae6782d66b9722fc294bb29d6f15d0e54cc4ccbb0cf55c2ba8f8f73cc2cc5dd1f11f41c7bac61032ae4995d1b6294d754c2ae9d8cf1631074cc9d93f0bb48cc308f08f41d1338d3d)
(k 9 19 0x4a8c32cc30d031031451653d0ca22472828d4917e2124a86d1ca2e8ad17227409f952718449ce3cc4997e34c2bc10e579ca2cc2bcf333c61822ca91ca5289d0722e559011630ca5574590a50a52cc5d96630c3d89311638ce551410a61852b0a0e529467aba9e85289d5345ac1ce5c8978e320e47cc322e4ec93524368950af022cb30e50e51acc31766c8c513a52839c2e54f1f44594d14930c8b8a918705ca2e61864c719723348d86ca8a7390757416c728c513b2cc394a513a2a50924c28a4f8498a293e2728499e29ea687b05d91652841d5d18a0fa4e84e9ca254c348dd10514a6976448f72921332baa498a18a2a53d22a6d86787b93f2126286782691527c4391e18a36c67862a12152739c62946684a8e527438c4a8e522a1ca4e9860f61864f84e99e1867288704fa461869d84e8b31ca999262a4b95645104e8db19a294512b22547511f27a0a71562ca7185149ea062b29393a3681642ad4928a4e8fa1745285c90a5f87505593a10a5c83689d10a5f89f0c21d42fd6534c13a4985d10a29c9e87503aa7a24e4e85c89393a8f9ca12e274e309e9c61c652aba6181d58d33416c0fa7191b0ee1e82591e2e41c812c7d1041ae3e8a206ba922c93a1842a427c27c739522884f87a084650beaba3a98a4c824e4f9b63cc05b10ea29ce314d905389311f18a7386293e4f427d4d2e46d8538f718a4c89d14a6b82664bc17d172acb90a727cd30459720c52a49f14e2945589d33c0f31b67b897314778194ab35c08fa92b18aea4a6292b1ae7384e849cf33646b93e1e627c1f47b0d739c4599e0ee2142651f1131ae6c90334cb306b8cf2e429c20655aca9e9252b411754c1847b2943dc478ef12b1de6b95613324a45c7b09d22ccf07baa66d8458cf20e4943146ca2e2c69d8a72662749f08fa8a4bc5153302aa66ac827d4507d5653b159494e72ec81))
(br 132
(br 156
(k 7 13 0x33c22eb592f5243ac61ab218a4cc67a4649d134ccb18872ec44ce3077036cbb156959aa7b8b31531530ee4c8619c6354c509a9d835caba2627a514a79552861723149ea928b8e30b913b117524bb2660f72ed7d15338d2b0e32261ee958cf48c930b91aa0e32a42687192a3146a892b3aac87b933156be821c8918a4f5492bc4bc9295b1ee38ce7)
(k 9 18 0x5f871aba8f8b308f854aae2a623e54d8f5bd6508d1322a55d072a3e2a51b16d2cc930a91741764e92736c43ca50a90b90e31ce27e4ad1f2a5650a94f44e8529b206113a9192a0612ca8791b0b927a548d31651b24b9caa289588da7a2aeb592709d36c275235542467c85faaa5d45553b1230bf2a44fca794aae8b28a54f5250618cf1a62ec4fcb347c23e99a2e1762ba619174ec4cc938f711f1c623e7793b2262ae49d3358c27699a2e15249ce5133042c9528a8f8a1a2e5285d93a49d0f4f42ec8795b1ca9188f847cbb4f42752324eaa81a62fc618e71567c94a0bb0f758cf927461cc50cf2a42746293d3bd2556451492873a661525bc354bb0c34955513345c3dc6986190b19e928e711f38c1767386795242c7b9174cd6305d9862650f0bb19e17e26473842c678739768f917564a91744ac175255f44942c68b854a7671a664f4bb0a94fcab8718d513aa288593b5751f0bb1321764ea1eac92f23615630c47d0b27623e9988f89f9527383e4e717e8d87291f17697833d1f1c6778738619322b66792f43c3ac6984ca6646d175ac0af1526a87795630d6b13e95896058cef45c33c73a1e9987282fce92862166ba1e3bd2f0ef0a21863bc8b8b32645482897627c2d65f8d307312e6184e9767c85d92f09735cd54ac1652e4e718631418a618af156354549320512e42e55d0b9264c28678bb2a46ab420d5594f91a1176598264731f21ee5d93a1aa1763e4718b32755947c930738e329e43d331ae33c9e89e8c545c2ec2ecd509d30c14e1f4bb2a52b36d49))
(br 156
(k 9 17 0x15d1520bd96f574a4b42a281072954512a3987385d88b1ee39952c48514731524c8ae822625517574255031ee398678e72a5591455f45745485f4cf186264a48ba18640c628ae9665291e27a1164949e952564256ae832a920d7525252642fc6ba2655854d2b20e25687883854a5e898a9a9a2a641c8993f56453454cb32ba28a9582fd3f12a61a46718679151492341446190f1334d44b04b2640ef455350ab206365170cf49d5904caba4d454a2609944d3d4bc44c83a662761324cd1329e5644f51743c4bc21e9e8e31b2618ab06713273a5613d45c2668b93d14427a365175648d0998a23122c8289520a29aa2a4984989910f4bc164978a944c9389ea2e6a82650330a2340b22cd3d08392627c678a231438c995745645d9330aca2a67867933225350a698a2069e8ad93d13d21471aba6a829cd519e1f427a6aa2e27a9984695654a465c82aca98899b2ac8ad28a044c5651724c512466c8548c20a28a972314514a989a81955911211e62aba5156f2b6529d21a61866c93f0bb13d2fc679164cc132668d72467b87b88b88b33c4f8c31321b25f47b94a36c15e2ba9dade9191e0af25644cbb0f72fc679aa18645c24e9e845a26ac86c93d4944957d0bf27a1274f4a72b62ec3651319e1ce998998bb41d5d06ca76a495615e20e898cf0929232bc44cd930c2fd4f38cf9)
(br 164
(k 9 16 0xab1a61022eccf17e126618db514ac830c6168453c7585588d13e5c8c30b90b318636d1b4ec30c8d833cb92a54545422a4093308d4944c93a12530c408db132628698e316614e8d8c3040cc30815742b2b1a2e8fa7e53c574a791712629ebea5e14e5c95211a2051f11b2ec5f85fa2e2642cc8d89322e618b191b16666a662165bc1728591759453c8baa618645d3b0bb0aeb421568b8b2a165c90295835d1b23e1ae8b89912b09346c8f9170f322e43d5930c43ccf4f4176998e709d97227e55899a2e57c930958c32e56b061ac63cd59073a761634ec30d3f5642cd6b47c47c58c564c34cce30b92bc4ec6191709511f20e99840a2eb1867a9e8da2a1ae33c2acaf18618645c40d332864ed59027cb31561165d9021ee35c4c8cf186b199a2c622c564b30d72043349f0cd2a45d494d908b93f2642064e85c8d722e9ea9e1761ae4ea4a1ae15d47c9924a4cd630ae8b190f2ba6ba7a45c8d88397726a929862664948b8ae877a6645c30c4d4b943d6f0b295a2e46ca3624a718d54ec1bd2c6ab8b1a7e18687a7a4d427a33db10bb4953322e23eaeab2334f9)
(k 9 17 0x2a662a7630c6794f09d50c5582ec9d0a52fc61a8a53430c818ae92358c9195530c1328fa4e9f8719431ee998919ca27e8385f89995d33d1302a4cd0bb41c254c30cf44d631ca8b88184690347c3dc8390f0b347d5313f49c2bc87a2e12a6181049393272a7a14a54c2c6a993b2a458c54a2e07198a2ed030b31768b902929b228a33c5d8af1862ac17e40c8b85497630d4515e6c88ba7a8a85151513d0671a622c2cea2a7e1869e84f8329522c68191aae84f8ab07d14e67842c3299e27c83a2e10745ce720449c51523394d92e44545d9554d40a7ade8f830d1f22699883a4e4e840d27127186a9822c5394a2742de479861b2274719669d8798af53c24e4e8ab4d5252aa5341726786797634c23c5995611e2ac2ac2144799e5c8e329c176538ab4944ec938af2aa1768f9aa1a61765386a9721725f85fa4a2989395d21e24e9d95705caba49d4f0ef17e899170a51728f85da4a45841cb915d47c2ec8193a2ba48caba6a11f41c41d1319e3bc87a661562e4a9a2e17631a4e8b949c48c0c49d35458c23cab494c34f4f9))))))
(br 132
(br 148
(k 8 18 0x1b61ce4ec7d2a49e8658ab47c478d70a928c468479326387786592b1de24ca927a1524d9921325281263693219e4e8a50f709332424c67a1e5496618e3246595a09d3246688d14a1484c82d831d250c721e3dd2b36416671a3e26e1945746da56659590b30c73653d2941cc2ccc719e2ca658b49764e82752b29e4f43bc6d89329c5999227a0e35a4498cd13d5b499266568b213d57495834d1f10f1f24982b432a3e9e83355d39c9904991f0eb1c66754710b4f473932b488f93d276b2848c3ac9590f53d3b13b55c4ed530aeb0a4954b1535b424a4ac6b8e75743656d0e31a68fa8e24a29647d2b1aeb286c869a3e24c194e71ae9e8ae0934ac51d1f12b494b2abe4ccb9)
(br 140
(k 8 19 0x2b254caf88b9592b238c7793a8f9574ec4ed4b08b9534cd7d09d48cba86c98d5a43656d02ed335254713359436c46d49494ae82a56304fa92192ab93a13e6c8e515335c2b25489715f2925d8d70c21d42ecd95f4ca8728ef6342666c8e35b4ba9250919b2aea6e1562366383dc8f9522745c89d9ca2668baca11356451d1f0eb1de9d85d8d745c47c729175947b07ba2e23e77834d1f35c55c8f91b15663871871a66678db54c31c2eca387193b2a4a9a3e132728b31d626e7b8ef1b645c2ec2eccf2ae999ce9e86c8b905c8c75946b8ef2d292851c9f292152b2aba54d2b)
(k 9 20 0x15646c45c2a4176719720ee87a7630a56a3e35c28c8d90b21e45c2b4d70bb10f0f411e5d8e31ae5c8718a32b4cf0cf15a65a6e0548ad42cab11a1de6da560cb15a35d1f08f9561b665a562561964ac7b94d47c46d371de45cbb056a3e46ccf0a91762b46a88b91b33d3327429c4dcad133056a3e5d93a1b69589a06b98e9b92b19a04999a568a71664c8ea1762e42ac6785c9ce598739330ee8b82acf70b90e32cc999ce43c1ce5d8c71ae8b88b8b933d3708585ac7319a8f8b92ad2b3643bc166ae8eb1732d6a5867a262de7385d843cb91cead89508f19255a660b93244cccf1a631c4cc3d976a9a2e22e0db5945549b96f4ec24c24cdb54c1725b8cb55d0f28e5ad2b1650c932c45c6da9e0c722e478952dc2929b9470c945ca999e1966b85d8d72ca32ce706b957534534d90cf1b2a985b85d9b69d82557732c4ece71a71b6a3836cc919e152638d716e2356543d1b04b8bb33c4e831ca9196126a789733c538ad1465c89d61c2ec6785495a3485c9321a61a65c8a30992cc568bb2943bcb70c71522ec4c8a506b1de0ca5487ba565c82a495972a384ecc70d33bcad0ea55819e548ad1a45c99214e2dc6c839c7313a25cb317632c9502c8b30ae4e88d12a0459323297213a36829cb952451cad35d1f4f49185c8a91232aa57cc713a564554ef0cd14a2a41dc2a4b98ef2eca7a8e1727189f0ef05d8ee6393a14a2647514909d31cad4ec39c1322e50b0bb0b914e71a76274c70bb26e7c9b20cb5540cf2755936c13a6584e99e13a2765c9b2a48164f9172b28668ac99e77a660e75648582ccb92b21666786395615921667952a49650ad8718718cf2a4898eb51c5598e2765985c9aeae85d832ca943c6b9b60bb4ccb5855a7677a7a0f707731c5382dcf736465a9e2be6b83646ba8e0d95753707705caca6c9ee17231d4927c42cb28719b68789d8a4a8e4f4ef4ad25)))
(br 140
(br 107
(k 9 14 0x16b2a627cafa5615346d4f04fa8eae91715f14e60c8b8574b913a1aa8da8e2c655cb697d29eb7a6e0d52a6b59170aea2a23655c9d0cb1e662a6e13b2e45689d53c5b42e53b04fada95b428f81a68b96547c8a8594a98f71845948b93a14e2dc648b9176a38a789d96b524d90e74552b19e4e84ea3e3dc3251517613a13eaf9b22b4594a487586ca063dd5f16545cb90a713a4ca6ea28ab91710314545d6516714545d950cf0ef2068f85da2eb5816e3cc739262068ba3e26e67aba072a3640cb953d3d0478628d927c4dd4f19eb294904fa261b2274a32922cab1a8e10314e2ec2744f9b253d654ec524ae845cb9206b2a7a92846cf711b3ac46cf30a487ca9e4e87789f14613e569722941164f98a57d2b15f1de2a68da761b62a67ca0e0ef24c8391b2643943940fa5c9ee31c698bb0b917634c62926ae89d0f92a63243cd5d14a2ba628ad0932648b0ad0d32e431c7d166a78a796b1a61ee46cf327652ca747d29)
(br 117
(k 8 14 0xc716e26e3cc7294e26673839cc52ca1a6a98933dc738ad1ca2eca91321765c8db16ea78b91961725d8c5594574a787baca64831d6520e2a68b87b5bc2ec649aa2f806b3249d1a62e5330a4a0e20e63a521ce8a8192a28a9aba95895953524324aba667b93e0f71ca548d513e18a394990c71ee5688389b9ee4ec999172ec2523dce51e618e568bb0f33143dca32e441c31d4f1530f62a6348aea4627cf71232668b99247855813a8b956648a70c92cc13a4f96e0f654cc712526654cbb0c9354ef)
(k 9 17 0xcb0b74f43bc6596614e45c565251b21322cc54a7a638a38f30f34f49598a2362665f48b8818f9266928b1a3eac96d0e923e9e9761ca1f42c87389d1842cc33c5989d22c394a72661853d0cf1a631c65a5217613a2cca726616629c21c59996949f21660f931ca716e4c82dc51cc75dc59863aa62a65d82dcf31762be4cd0320e4f8598b708b93327c53976739b2a294a0ab8a71329e94b47c27aae8a394e9187b8ab8ae88b14e7b9e652c33c1f422cc55740f4991ca29ce3062aba4f5034dc55c18e81a6e8b8206718f34dc2ae67a7a9288f84f84f8ef1ce5dac633c34c29d1f19e79869aea1de6487985998a12e648d33dd331372460ef20e19e8da521ee394778539669bad6177524b3a3e1a631c990b5873ace53a5611623cc723e39c47c499a64c84c8f32064f89593752426ea490333c3dc919031e6af8678d326e54c72843a4683aba2562467b9030959471322dd1f1ca69a2e09596e2ccd911f166698498f73bc46c7995212e2a4cf0d319e3bc4f97699a8a18e12632459a0616631ce70629522a610a739b279846cf32066787c85290e3545b8f319e698958959e62563e4b713333c33c54cf346c3cc3ccf92cc5ac2a4f339cf70c71e634c3dc8f1de2067385392b2cca353c2dc778c70b30a73bd0303e8861b25386b03395246cc51ca31ce709192522e6389996b22e8f88b8a71664cc8d96339c3944f9de5d87781f4ef11e538b70ef31c22e77a3e6984cc4face2cc154c509947ce34ecb90f313333c33cb310716545c36c8ba66478999de0a39de27c6d83e99e998274ef18e9d8a3899a764f51707505598e2dc458ae9b63ccc50db4cc31ce319e9bab20778ab93e8b9763644ac9ea9e4544dc3e99e26436432d1b13e20e4e8679a61aa27c699de99a8a20e15a2a4db14b28e40ccf0679764aca398e2b27785d53b26633c9f49513)))
(br 148
(br 92
(br 153
(k 6 10 0x67867a36798e319e7c883a6a1762acb1a560a908f33d490ab4acf707d3dca90e325c758559462ec9f09f19243c5d84f8e758cb3047a0e20e6789590743cd303e54934cef)
(br 146
(k 7 12 0xf333c35d0f256156a592b21e718879e638cc719e2566b843d5d3cc8b123039d3b5749f2ec22c4f9d60e348c8790b1ce35c38ceb55d871b24ac9f11f31c679230e318e8581cd0b35c1c68f9e610b18442cd743d6304dd5715d29cc70a71573e53b163246b386ba7a2cc3cca385dac61ae87885aaea4858d4929643c9e96507d1ae59459a9e959ee1074eca48348f926a678d7071a92292598a498e57431c5d9f25951f12b06ba16a49b239d1b)
(br 167
(k 8 13 0x16e498ef16327ca30e614646c7b99a1c621e33414c552cc7792e0d92dc28c7198e33c598c52a428c28cd91e60ae719ca16621434c27ce347c16c430639ee7384b8a331cc72cc1e90a0e66b88f9a60fa6687c95a09735c6524c1ccc526433c4f87986b96633c918eb15c31c268d90f333ce30669c619a8591b1a63ac5498a16e38c7b84f8d214a2dcd90f333c430f30b735c3acc71071ee698639c61522944d99e3086787b8cf2cc33c7ca0e13e43cd71573bc9322c47c38d0f0e5146858648b72167b8718cf18e3ad2309d9f22dc25649a1633cd3059a9213d42ce510723e7c8a3a568d8758f739ca7)
(k 9 17 0x1470b4ab659cb2a7609335cb393555c4f54b13b2b64dcb38879ca52d590a5aae46c52c87a76a485990b26e75869843a3608747cf311f48c6490b0f30f335c3bcd324659d2b12b033a562a51f27a5984d50b41d450c70c72cc1e83e4d30452cc6b8cd3dc21e429c627635c73825cf747c4f8ca0d31ccc517638c8d89316e1c679a1e0be918918a49073dc8f09da1e21e8396516748d2b1572464f841d230b32928d93733c46c5cc9e9532467b846ccf2c64ac4acc70bb35c69a0e27a798bb8c399e2b24396338d1f22c21e3cc33d2361c4ac4ad0734c48c798d347c47c4ecbf9574f4af8af92b41cf70f310f38c61d2b15948c6b8eb1ca9b8598cf2be47c64a36538454f71e61c69191b12303d1ca2ace30e36a4a4a3e2462da8f86ba1e23643d4909f21e7b86b90f57d2b0518931569d9530a315695824c5194531d230e73ac4dc9a9c6838faae82dc638e31ae8786387b9ae09335ce50932cd1f11f1c641c5486b8bb16e878fa13d3dc4b86710f34cef0c71666785d8959ae21663885a0e2b27184ecd71760a54acd320e3cc71a1e0f747c8396e0a938c236a49361360ce54a0e3e42969b96635ccf07ca0e33c959370a4ada8fabe0a31c68784ed0f28a7c9233bc8b05f07b9ae15a79a3e28a21643cd73e428a548c733c21c52d0b166698958518f347ce50919561a6498b319221cef29d6b))))
(k 9 19 0x11f29e5b8c511e2cc2ecf957431c1666caba3bd251694d4ac83655d1deb682cc4f8f957447c6c8e31deb495929c2cc41c6294e54c72a7a0c72ba7c8779a64c8878b70e532c5648f9a6069564ef3a413e43c99b222dc598c51765481de748a71b29e88788799613e3e4f71de14e63a5614e32c5485d9b21526783888f14e639530cb34d070a72b5450a50a284cadad49f21332b4c91522764cc9a89995204b9523e85905ba663585150f2cd2b0f92667782a54f1f28fb22167594ac84ad913652504595a264264c50f915a15a5491e21e1528f8d92cc2b46383dd0736c5d845966648838a783d07798a2cd2b0ca41c1e66c992548fa0f32b46586598a2561631ee5493e558bb0ad2cd25524cd06ca663bc7c8290a99520a29f29988d9521ee28c6993287a9210721e46c73a9292832c748839b23bd452949b0c514a14949487856d6b5a42b452aae458b2856a92a794504690718a45aba0932b4c914f1f43dc6987ca9246c6287391b0f947c9d29c2cc07d25cc910f23e6692639c990abad654c839250b353c2653d05b845a0e528519762cc294cd0b327413e9598a2c8598e20fa24a398990a73145d88d524d9029cc7067ad62c6929760932ca3e96e4e89596623e32c32cbb166528a491a14e2dc2a9920c71a4ad3a4d7041d1b16e256738a785d91e292649ee394a911a29e4e854855a4a7783894a09d49411e5488b41c9f08f1660c941c931ae1267789f06b214739320be0be9b88f1252464f854c9d14a4ad0712b0c748cef3a4eb))
(br 124
(k 8 17 0x18a4d40bb14eb78638f34dc71a4a5289b19a0c70a62665d8aa134b297215308faa642d2b5ac55c7194f2364ad2530a5fcb3877a6a26a6ba4a4aca791752c29d475a4b6818a5c8cd4cc61418e92ace5b4ad846d251aea78e91592368fa7607b8593143a8d9494c28cd4dd5d05693544c4942a4c5055266ac84d2e466aaa10729e4e96d2aa29ed48779a93a44ad6514f36545099a6aa6822e4e82aa4a07749434a3e0c9154d935c184234d933435cc5018e928c29d82ed254cc9b86b9454ac19535046d456844d2e549)
(br 116
(k 8 15 0x40c29c5ca1e20eb3864a9e29eaa91306cabaa28d70b9394779174f48184f53b2942e445d3b53489a3e11e13d2065c91347caaa2a13b4f4878b284f53b574d72aa38a206b2a9e9285bc45a7a11f22a352b293d57427435cd9216a7a8a2764f5170a586b8bb2e56517d42c9ea4a1a953c42cb2aba5f48b9535352b0b9087a662e63251f040d1f674919654dd45087a461de40c534d311714e9197210f5149b09ba2e75829cbb1d6325334f431c1dc51c77a264f4bb1361767585d97220642c0ee628cb18e3653b27c39d550b197222d0f4955901f42ad2529e4e853c9d1364f4a70bb254598990d32b4d710310b11f2acd714f26645cef10b27c2365988d88b08b2ed0b33c0fa0ca929b20ad46cb1a7a16353c2a53b314e704f4ab47c3bd33117216959a65c851d3d0b945c4f52b13706b9922f88f454275250ef2ac4ac9f3ad49)
(k 9 16 0x19e2062361667ba2a6384d845c85454bb028cf71de2ac42cb30bb3cc6790a9e825cf7314b9095a7a27a4e84e8b593d42cc709d09d29e8fa6a1032745ca2e09b1564e85c98e8a842935055454a335c2667b93d20e27c27d2b1de047a7a548638bb2e43dcab0f72565989591527d173ac5dc41c8b94f1ee2b44ca2a0ad454753343340bb4ed070b30994ed3d6442a45591715326627a9db2289866899a268a89d8668e219e27a63a260e28ba4a192335351370c513d47d4726a0451631549f4948b22e2ac4f8e708b12547ccf13d34cbb0928e322c2ccf71a687828e4dd1733a8fb1a117206338478d307397633a3e0ce24a7b8d314e87840d2522e15d4dd0712547c9987ba8a4f87a07ba4a4f873a1eaa84dc9991f22a4f5030a52aa9a9e61ce21e9188ba6a729721172661e839a8a07ab189293e678e3087a7a4acf70f74ec49429d1f11f1c64f892a1e11f514cf3cc33c9291523e19ea391721e4ad4f01462aaea12e28cf74940fa338bb47c10f19cf745c1f5631250a31cd1b39cb918722e07d47c639070b343c8b8aa0e31e6b184f99e9289288fa562568b90722c20ea98e70e72a4314990cf494468cb0b353d1b04ac9a9568f89584f9e633c73a4a7b99a1252ac4a84acb318e32426c4a932a28598c91f41f49e98a2363144699a19e5d8678e70531161ec9f09f1ce46ca312511713e9581e9254f4ab2e4d7524d9))))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000010040004080000000000000000000000001, 0x4b0018410000000000000000000000000) :=
(br 88
(br 92
(k 9 17 0xcd1f44189701ed4f12f27c712741a69c8f22041f45386184e8fa7183e93914c6d0bf24423e29ea1af256853c711020f256a620da1163e83e93e0da0da19c4588334c99176086a8e20644c9f21e22e8f9431b49703e93e13ea38544392ec1f50f0f24e80ee4e8bb1a6368812b44509d07b544bb0ce2d93a1164f89b8712ac7d0f209f176558792045685f9390ab44c98818cbb53c1ec9f2442b440d471430d11ac9f08b4c449c98a1e4b8aa0aa10358c20c3e9e643c1f49f27407725c4193a4588101148b5740b62283d2044e8550419163e819d3f09f45c778ad1e440c4591b21644c618554d4d90b321e3cc45c6711906919c8b0972b4d302f9021ac44c3490622e3880d92051917e106348ce1dc189351f422e38892102569765284c83884fc9922c40c7d22e6680a622c8322e0454345b3348110321a3382a87125c2264348b93e5782a92215e27e1065793e14e698870cd26c10f4f48ca0627a8b90d25c0ae2050322e1163d9223683381ec912726989f12e7785286690208b38c3683d9024fa4262868868856aba8188195d4d40a750c4c89d0a713236820ca70772654f0632fd0306d0f12445d81b4991864e96613a1b4879a29e89d94f13a13324636ab221e62a2e1663449091747c10f2cd3522e9b85d8598bb53c53c5da0625c5752704888b8c32745d8da1f5590bb1a626a4ea6277a2a13e264408484f3216458878ad45c22ca504594f132779170e310626a4589927c9d09117626a4e9660bb5642cd3d344f5)
(br 140
(br 122
(k 6 8 0x10f48c618cb15644d1709d102598ae8bb25d512ec25caf44c25c8124e2ba53c9b9e66d838d570f113a25d4b27e16a27423c4e976575270a088149c574bb28cef)
(br 90
(k 7 14 0x2ac44d5914349c44d3b29e4084e92a5751711b3447988d8574d313f25c2544b97646d1302ec811e246c2ad5d24527041aba29ccd07d0ee29caf36c4c4ae82ec8f236176558a312e898698a321c175205371e21e68d94a1762467898677840840a362b2788b288a1e2c282e8452544e4989570a0a4e4c51b11b66478aba8185d8ef0578ac95d1e54727211e28c564cb294294bb40c5d4ae853caf564f310313b19c51cf330d0d)
(k 9 16 0x1f4ac85d90d1b63442deac8aca1a5786890e2ba15e868d29384348bb3236c29e3c951036a9ecc95e0d6434ac87d3456d0918cc95d36c11e4088d8e35745f87d40d272441061766d84387d40c810aca866885d9170e340c68aba89840caf14b29e4ec9b8989273bc689030974342368691f2bcf3057a4e808188819010624f99aba8558bea0625c8687323621a4584b86d92712740ce310320cdb26239c32c98a0647c8b9561b628e81a362b28695e0719e646c5589111f404af5d40d25789c8c2ab24f4ae922175244654af4ecf104592226c578534ab14d45d1313308f1deb78898af13b45d372363c42b2184c34345f49b83cc8f5bc8d847a1a93b2a5d81a449d031227993a4a84a4c314332c918d32761668989d87898648c43ccb1a62628d9134fc0fa38c29c8320420c1cc3889990223d5d11444c9393b0fac289388129e266ae93b3c40e625d1b15e0ce166939e24aa0611e2744084092911b5749b93b5b44a48314d2ba7893d0d312708334c8193e2525d91b0a893e7885d65403e902458c32ba79aea0aca8e93913614ef0d30d303a916578f22b21595954727453c12d4708a28c4e90615e1511e53b24e4f822caf1a69c83083092e20cbb03ca0608b1363c88f27c11671a722eccd434a5048a0622c59881a7e26244c9f89722e6989f893a061a6898699021028bb0a1c621c4088b15622e4d89f91744c4fc21c7d2bc5d4be99a3683a81a46d2bc5441d539036a724f99a1a640825c9c8c252a1a21a0af434f122e14e25c2284f4f124503254c5)))
(br 108
(k 9 17 0x4fa1666903434778bf08da1a4dc7793614322686886a06b2886886913544810858af1e6ba855a266882ec968558f32bc2bd3b61451c26cf34c458c47cf330c2fa5593744c236778818ef226c280bac28751051724450c5789b14717617651d1f13d43c4f4f330c22eb785792d2ac8d90d44d0f27e18681881a363bc1cc9b15e27c44ca389b15e86a6227a14e2fd0328623649cef23e27a47d172459525427a44c19c459de29e49c7791361432a9e8c2a9a226bea060662457525422c9697d0755d4579a22a8399291de3c42b4216a79e21de4784da364a8bc81f5294c55d13b2368184d9025288d893b0a2c69b8245374eca78939de0e612222e47c952aca18bc9661669b8810a5275130a1a1e40c13b2550f2066182ec5528e2951309911b30c6a53b24444d4f0831661668799a9e8389792721d420c4e4cd13944ca388222657a1a23615e294a713a1432bcd106721e6186884191330c3bca75bc50c50cc319a2bc8b10f12a44cbf0bf15a4dcbe88783bac68d817e3a9164e92298a6a1812524e4a0a6e64412a9d850c9d8ba12aac9863353d04a8a74d429c3e93e15646c579a223623648a069888d8518bb2622d28da4e77a2a1590692548f86889b17ea185b4d14ecc326e15ea784b81848695b2ec9b09b1e45049d053497434c30f32bc6445689b2941369b94f23e29ad4922938b3899aa22a225aa7ada12a30c4e86912e2bd0d1175a41ac8d89b91e25a86aca16f23c2ed0d15626e57a722660ea868ab57429e48a6a898a784794a0ee236a786997e40c8b0f323640ca70770f62ec418488f2275331a244c11e528910918f24e82fc9d14638817e819562262fd0d254c30f3226344af08f08f13f3cd3712727448d0d10d44c48cab10d46c9b4c4e5)
(br 148
(br 52
(k 8 15 0x908ad11e4c43e93a33404793a459332c69087d2ec20c3cc8b09b11e25c538d33bc23c4e87195e34c3cc8143455c1f4ef069a7e5386984d91625d0d2424f8a191f11e43480a2e5284088b08b94326e4585f93e3587a8fa04f8e29f83897908b4f52147c988798bf0cd14d0d03e94e3d42ae7a9062fcdb2d40b513a388813d41026d8ef4c44fc3d5172623bd3745443c4ec3689f9024c49f04099a6d853c388cd22c22c4d9a636c264b50b520436a1a3bcc50e308b26c869430d326c71a1a47c5f8aca022b4c30b2b52a7830c834ec20c53c9b2bc11e27c4088b08b13d2727601d22c718bf13623d4f29447c358b4847ce31e6b294d55c2aeb291f29a5d9ea08f15a116a78b557415e45848cc323c5a85a98a2ba4cca78919862d48353430d694c4e5)
(k 9 18 0x2d439816a1549f2bc478628bf30c4d8e21ca45cf509f3343890638c5f8a70d627c0e24b93616a4783890e1ca4594a1362e81c4a50ba2ba1c4b51844d4a7334812ec57a2a5748687a8bb19a9a8fa39415e4382a9860e6408cd0cd14d4c44d0af1f4c504c48f1ea408578f513d23c7108132c53c1cc3e887204a706192e5f96a09b2044388f2b43342fc5983994e0a73d4334e317e4347d22c4783cc658e522c25ce314e5782b6459330fa388908f60b33d40f5311313348126c5d12103e97643d3522a0fa3889887d0e25a825c9b07123ce50972b46115d21a12e22c25c8f3948b83e86b10e25c389de0fa1660fa5185a8ba4587184b9e64789a90ec38408711171de4d84792e21d2f2942905785792e388a710e26c668da0630da4184d8f621c3d57910214a4f4579150db11f204f50da1869a90d0f51a623c3d9ca388868b51ea45419ca1a6a0c88c2a69ca9893a09d2cc4842b4809b67a8988b54343d4ef077a628a825c8d93649c564a19862f22cc8739449c5185183389d23c1b4971166182b53516a12e7a99a0c323c25c458c329c550e30a626a7a8fa1ea22c598478aa1f4138cd21c14c36cf50db38caf0571161f442c4f45b91628c58cd32862ae21669a964195f2362bca561c1c69389084b8a3394f50e54c4668af0f50cd27cae9652024d85aa1a10e262408972952f0518d31211e67a8cd2cc29e808529c64e42d4e71e6868459311311c6154c315921c29c38c9713a266519ea12e1c4438ad13326c5984194e0b63594a728568619ca33487a2e26a3163d453c873944d44598615a529dead8f21361161f46299a0b3114c30da21e578438569862bce5057b0a8a8174cd0c21c4b5080a6a2d42d47115a27423c4e8458c22b40ab55c8b15e25c5d39428c7d3d499))
(br 156
(br 60
(k 7 11 0xa31b6394668578a313119a4589d8ee32c8b1465285a9321167288f072a264da1a1132d444ca522a13f0da45d85334988479ca24e44c578a5435370af081aba4d468aca30a1a69a8a30af434a5043a4e44c06a48c8b2940d293986728b982652f4d4b28db334e3)
(br 52
(k 8 15 0xf624e1366184a88b136a3a1a21a77849d0d1ac21ac28fa18a16a4aa7a05a9328682650d3951f0ef21a116728d34dc48444d850ab2547286d99a1c63345591617622d3d0ab2d419c47c8b20613e69a1a09f20c4dc7710d30a5588693613751c2d85553c36c55a7a578e219a47c3cc40c8f95e8688f1562063bc48d4321e47cc3072a8647c869c6458434e313650caf05fa065a8bb11f1de55a4e1e617322c6d8af49c8785d9de9b89b82acaf16a26e398d619a0d6579c650c1b42ac9513316a7298a1c63e85d8e523c1cc9f8cd0b5504a79472ba86a26bc8458558da40c22ce50579564a83e8e538c3955d0bb15d3348191e13f33425440cc514a30caf0c534d0d4042d416a8195611614f26629c4a98a5784f8a51ce44cb543424e48c9b8ab11f30c8b0478ab22d031a614a23cbb08b07526c5585592a2d4af39531)
(k 9 17 0x23c1ac1ace30f31dcaf15b1ca34c9b0af4ec8b0733340e66682acaf1a64d83b9163d8939130ad936344564e31e22625595e10d29c8a93516a6685a90d2943348f20c34438ca714a1764d8f10b523c871d42947190d0a523c0aa4385590d10d4c4af0b511e5293e1760a61ca458ea454978a51564d8e215618620649ce522c4d83b9131cc53c5b51323e48c8b827a55a628185526e43c2ac4195938caf0af01ac5d2bc2a8610e27194a0aa2d4529e226e206434a188f30c9388708326c23e5595e106529764a82ac8684195e05d2bc30a622d49519a28c27c788ab176454614c516a1311761ccab26e4349504d4af1a626a519c60b427cf121c7d09892a2b25a88699a4782bc4782e9564a88a8da226405351e238c989221c84354711f1ac434a70b987195eb688b3948a86d5642ac8a8fa3c43946894634c434b530c28c9b0c326a48838c8f8798b65789153c25421ca30af1b430c57a060ea3985788734c4dc8696a0b61b40f4af13534c7d05aaba48a261362ca564af07522c62838caf21a21a628f15b42b223cc315b26c2ac4a8712bce50c52444345796a93812722cc54341ac869b627a8b85aaba0e28a86d0e32861c689841a1a22d3533499)))
(br 76
(br 188
(k 8 15 0x4349b8ad21e15638c69a3e1354348b079a1a22c56a3623650d0306888694f1f47516a3944a95e2360ea0ea9799a4d8ae9352442d448ca19ca16a3949526a086a5a50ce523e0fa4353527a15e4a83b84aa7a5aac66183350d1e658d0d2ba3447514118a1b42bd2d404314aea8e15d11427c3b8a899a8696a0698e61061c680947114668fa9a8ae86d1660ba5a8c52442bc4b9370af26c5643690e25a28e998a6a7e564ae8d20ea1843685d2449a9ca0fa2362bc8196a4aa26282344ae8a6ab221a6285592a0c322c4d84d84586d38c569220ce50c42d4131ab684d89d10d0ef4dc8b12eac8388912bc5655d39450419aa68a65a838ca31220451f49d0af95e8683e8ad3353505351b44c46d4f0e528e8694326e2b52d49c0e32cc558f113d14322c8f0f11f5230254e538c394a088b2ac7889d49c4cca193d27e8f89e95d4bc36c5583ea161660ba1d51f12a1f4e34d4f5)
(k 9 18 0x3453d2664bc9f89e8ef07d4343bd4350447c8190d5441f4489014d43c44bc8d9c64dc51c4ba1a47d4f0e518a18621c1e65a8e615e26c751044cc4cc970734fc968d21ca4884896d5742c62ba80822aca3144a8e63e8a088da7a45c5f4ae8914bc96a06898578a69750b1933534a7ada5749ab221a448a4e10f1caa682553d0f153c93aba2669b92f10f2baa193f0ae9ca4045756314343d350690e51c427449ce512e1e65784ea7e3aa827a819a9a94d0fa7a94f0da1a922e9a88bada3895d11711b13b15e8f8579134bd6d1174d4969ca29e0e20e23349f11f51ca186695a9a95d25ac2844c7a9352745b4a325a1ea3e8af0e50e34d58534411345d350ab26a1c64d53b47c43c9aa4e4bc5b52d6456909510d1061d54710d3cc8789110d069614434e313a2263a9ca16a1061744aa1a08b2544dc5d3944e8938e333420a1a12221a3b8729668991f08695e4a8ea12a3e86d6a42d43d0fa1e44e827891aa249c754348a85a92a11f4546d21e3882d4951a9394389ea15750456d63061a86a590f14f4fc2063bd412269389fa3e16a6147aa7629e1ca8988ba3e998868e51ea97b2212f0c34fc9da1a53d2d0750731162e89d0f212a2d44e8e21662546d4f41d4534950279222ba248136488ea1226283d1a445c5d0f27289b8da14629a2d49395e8682d4950da12a97a7a80805d0b47915e25ce507a1c44b46d0399ea0ee44c818868e2578939363a840caf1f423e0e63e95e1b49534559))
(br 60
(br 188
(k 9 18 0x2a90e1ca4d826d312744c48b09d09d49cf50a324e1cc4591e09d3d410e939ca4cc4c51b25c4c47a879a1a13a9a851aba3e84c5010db3cc5699a27e0d61864cc8f3941c693839a263350d03e95e6d8728da23e25a86a4223624e86aba08b13326c4184dc8b23ce50e527c1367289d1ea1f45a9b64fc26649ce515e1165aa1a98877a7a34827426aa19b642d6f048a4e1f436ccd14a2bd370f309b9b68982948b12e85a1a17d52c1ca98a861a250caea4654449caca5a1ca9b8aca7a21a3bc1168694a0da728579a2a3893937594e304796a345315748696528e4dc34a5d5314fc96868a7a48408b4c4e521e51c2456315f44d3546d870878ef49c3bc878d31844c4970e521e26e798ae15d3944c5352421a289889a9e2622449a8ad2c653cef0ef0ef5752719a8d84e8879661e69b8e616a13630ce50859ca4842b4ef49c2cd1319a4785981f53534412e28c16c9b12222d310712cc574598ee24651c8f3944d449c3952326a58d3126e2624d5473bce31591e62b266898a6a23648c89a8e0ea26c3ea0224e3349aaca15e28c4796a22638c20d4f0459064d838c8b16a8084195d12ea394a11625c22c4ba4e13326c6922672a1aad8ae8262688ea4fc1d4ef5d42d5210478971d50d09b9de2028694a27a24e86aca2ba38ca8921121274f51130912fe2b49d28e4044dd0f048ac627a8794746c51d0d04f90e71a6a9788993104197e1f445877013114c8b15b20c6da9e538772bc27cb18e528e8984599a8683944893a4793d12725e14a968578a54c415e96aca2260fa4c52729e14734ca519a9a85281749128644c34a62729c620212d49d4327a30c2c64389ea8e3444ba2627e4bc36d574c4484488e52621f54f46d03)
(k 9 15 0x96872a6aca87191f2946689092d1cab689088f3d445d3719126ac287a8618f5226728728aa2bc1c69a94d47c3d47d3444b4226969ca23eaea021c62ae1de15e9a94eb584d8e546c2063989f0e322d5d0a723c38c34ccc88a3e89d02b93a13a778478e313546ce52066184ecb7852a36ae88b15e4b4baa9e09713622a3993a3d43e852ce522a3d4a310f1c65788aa0668a6222a2d4728f50d16446442d43e88990b0e536c8f03a93a394d14c480848cef4f56f0b513b2944da161a28f93e226a386684f8af2d468aea13633426c5f94a7983e83894ac285d44d94f4c50112d5942761663b89b29426d270d144ce54344342b6688e621a8086d8ef0b543452cd10d329672a6211f3cc3950b2260a69991725c1cac287784d9ca9890d2029384090d3353712d0868af4c468aea4844b456c4cca71869888705d05d4b4913943949d19a1f414e988968a739426281aba4cc31a86a0230c3886550d30a3e94a2623bc29698897394f538d59))
(br 180
(k 8 16 0xe5485412ba45ca78a78484e30a52ed2719a2ba12aa0872a4289af212a5d5215043e84a9b63bc72890889a2e3882ed2722696a6e2820f34dc3951323c5347d11331422612a9ba8239414a89a42bcb5229e1ca484a1937534ae8a68e55e51f17d22a22a38893a5a575850bb29e22e5e54305d91345d3721e05da422424587d50423d5d49c0e21e6aea4227472a3e7a8ae85792a1765754d25a14ac28459170c34bc2ed1f3950108b10f11646c5d8a7aba7286291b1ca1ca71a0613a206728a736c1368a8a51ea2ba728aea9e7780ee8195e0926d8249de0aaae84593739436c610ab12e30c9d25531)
(k 9 20 0xe504e8e625e8184589b15e9389392e86825c578cca4e334750a56347985289521ac283aa42454710712427a8c293f242919172262429784850d49c99ace11ead89389194743497933242a789388f2421f4634a692128e86a6e14b21e4cc5da6e484f50485851272c686a9a4551f06286292a2483d48f11526e8f87aace908e2d486983948f23e488f121a206434712ba4542bc13a5d84b07a1d44188f88b08b45c9f08b4347110d11e72a4221a3943e94110496ada0af2544b8479765748789984a9e22667195d40c40c4b8bb3bc4cc9b85789d5bc4890f45c3148f8da9e843c1253f04940c77896b020aa5f48f9224a84dd2709ba4e24ea1848a66a689ba5a7289f8999ca4f58513d11325e49c8f956ae851d2d27e16a25ac0a8286844d6f2fa0f324e44d3f11351c3954f43452d1f2860e522c3d43d5332ea3a8711332ea13e578830af3949538c25c5791319a1165285f94f2d5374857908f9412ac22ea0a6e11e1ca9392f1b61f4e321a23e50c52d3760423d3d40412e5a86997d0c51ea14e8a9b615638d0321a4082448109134c244bb3bc1d4488f514aae89b8b513a4a84e849c919c609d38cc326e1c6a79220914dcb539410324ecaa1a21aa683cd3f12743416a86a06ba9150f321644c38c4a89d40c26c7a8b789f92760c2ed3729e4a9b62065bc939153bc2bc5a85a9161e64ba1acc88685a956ae8b185048b49c9984e94f5bc53cbb16f574e512531)))))))))
(br 76
(br 133
(br 134
(k 8 17 0x819026283b96a30c29c53cbf0638e689863ada4ec938cd12e50d2f09747c938a8ada618618bf129334690bf09730c428fa2c64d85a84a4cd1144e9724f81a42fc9a99a17e3e93b24e26c9f14a3a8898d912728c5a8938972942953b14125a61a0211f2824d45b529334b18c327627e27e948a32064b55909744cf30a88e30b3206a78a7a4e5282926388b49c9b12f12f31c4589714612e89891a3e25a93986728a792d1132945c820d3324e5f85f8b494f50458d2933446c9b04294a22c53c5296a7284dd5129e4a49a94d364d7)
(br 137
(k 8 13 0x25a4d414162d3f2ac7182acb3a6e5c4b31b635c731ca998275271ca2d85c89aa4e0c34fce52964cc49cdb25c4dc49c9b93e13e16e68ace1c64dce51271e65994617216f27d3f09a95a16680a6e2962965595d06b0b51dc97ade38c4b9ca1874dc4dd3325e6d9a625a2f2a585354b47cb195d11f4d42baa08aca5a978e548c8096326e29a96869a962d248c4daba1ca2ba80891b0aac8689371652b5410ad4f53f0a688f3948084b50150452cad49cc7)
(br 143
(k 8 17 0x524b90c350c9397e2e45585699a21e538d34a5650831561ea5ca9a1ea3c42e2a58f124e565750a30c534d6d149146c284254917152c7a94f24e35d4d2cc2d40c32d4668a54a42951b0b33c53f5742cc5192a16a6144ec66a7a25427eac82cd3f5342545a893acaaea1e15aa485689e84a95a61ae22121867184a95a4f8a494d404c715912729a438c0a7a0c7594b909d3d4d11752765b4534ba9794dc53c4dc71a76b48a5a5e1c62369f87a8d74dd6508498e50c46d3b25eae853d3b0e34246baa227628ca4822c56943594a798d1c6a589fb0a18556ca5a9a1a62ca638b34bd2939464449cf32e20fa294c28b39ea0fa668c717e5242fd435a44f4b38bf1633342864e9793d45c8bca4e1666ba1e1ea2e46b92729227a614cd13f302545794dc30e7996353d35)
(k 9 19 0x12933453d3504399a31d2f14d25e524948971794d4c309f4ec56420648a761e29f89fa12091106a184bd670b3a0631c31d434fc25e4b48da064894e0c74bce358c2b415a81a862c647836c8195a179334915c458cc5166a788193f14f4d4689e614e33420c5389b50c5f8949432945985985998e18e948979c6ac8638398c52cd090591ad59cbb94d2f29f9665241954bc99ab248d0326a344b92768785c82d51b36c19a8da6a25c46d0335d3d24e0cd1c639866916292698638939a24fc5b4db2b42d42d4b335c4ec6ba6a1275e435c93909524ac8a49591ae6d85254b27a5642de564e31664b5672864d4c70938fa2e4d10b32129fa1e16649c2cd35051a4ea48a78b327e4a8a49a2798a784b96f14d52d0910929226d590adb0a36ca597507d26a4b57904798e30a408c28d61c64bab210e2554949c50c22cb335ce54dc14f4fc2ac524e3504ada4e1569e93b13f50c38c5e44e96635d3512712727c729351ae9b8bc8a18699c656d4108f0d72fc5c8af8d72aca58938a362c2e50f10f2ba286a59c6a48564a493543c688d74f42da594c69752aea4a6e9783c4b3048a7a6d84e9a227e72853ce55042b4a6a6e9184dc25c9b8a324eb389aa9e4f8d705f9714fc6b9162961464fa9213a5fcb188b06920c4b84f89715a5257109735cdb14927e5349a84b8b515a9b86b8979862cd43395293d416d59c46c5585fa6e4887d0ad2944d4a094914931ce30b289f524595371375049b49c1c6938ad936b18938e305257549d3714a24e294638970da57529246ac8879230e358cad88d89698ea188d8e34ec21e505490b338d2730c2fc22ca508f2d428c4d8a53154f12d26e4bc9a90308da929388d8e61b6b789b91e26a5585aa526b8949371272464589490a244568116948a33945996a09e36c3b88b12927c971371374a4d33d501))))
(br 79
(br 137
(k 9 16 0x274b916628cb793708f31c1ae38caf05b52c0b662a6631c31d034ec0b60764e89aa6e31c71a7669838c970972bc5ac718c3276818718b5a1a518d626e2bc2fca31632668690302146522e9b873137204d30af0ad34c9387992e1228193a24e26a819721372665f881972718f615e26e314d324e18a6393618e12e31d7909b98a698ad0972bc314e30af4b4a7ade5749f816a31cc55bd5912718e9c82456f4d4750c524e5e44b85685c4972bd6705335d330d10d71371066286b2d44e4ad0d32fd6503495a15a57a02056a4e1cc4baca12e1069394d5bc0ceb385320649d332744fc4fc5692e58c2f29b9a626e25d3320616a2bc869aea89b620625c52c4ba3e31c8b8bf88ca665bcb19ae29a4fca094b49c534a08ef2964ec49c698ef21aa38a392e47c4cc435272de978ae94b2724b42753324e2bd1708321a63ada0d71a69f8ef23e26612e23c3b9a64344350351c4cc698aca5e1a633a2e28251c9f94b19a9384fc7319a4348f98eb984ea661dc35897ac61ecaf08524e1c64b8ce13aa589f86b95e3982f98e11e0fa1cc670511ecd306692a20c3e85f28c1022f8628e2122328850d61dc3d8a311e2d81cc519ae2447a89b13d670d70e62de09e8b9a625c35c4d48b90d51c5449710d22e35d6303e90d51d332bc34c9aa9621a63814cdb49c272478504d35fd3f4dcab)
(br 121
(k 8 14 0x9194640c9b9663141de519861ae38caf1362e449c49cd711e1353c43ea6a5752929211686a3e27622ce313513b2b422d3f4dc4dc5c9366682748186299a5c90e45a3e3348b23c0ea459de8c86517223e7a8d619a3d96a26c49c698f50d626c5c94e0f543c5c93f13b1a24645ca4e1728189b2cc47c6c8e312e57ab213527e8f89b09b4dc8192309b4cca797e1332d40e6999ae4ec87878825cd71293d44896a1664e8ad49c34c9b094a6e38c868c53342b44d8e32bcdb0c326e21e8c83bc488b95cc4dc2e4b31de8c83495a9389388b14640d4f1373354b)
(k 9 17 0x28ca58a188b4dc9d81ea59a660cd16699a6e1728f89b8c514e47d3b0f550d0f04ea962545fa2e04bd192025984d53b2968f88face8784585b11f52cef12f10f52c1167794b49c172458ef2964bd1f094a968b827463a1e22d3b11735c4da86618848f503d93b43c3d4ef4dc80866887a761ea77a3225e4dc1de949374ec99a3e13b43c4bc8f9ea17e8b8cd50cd3030c459592768f8f543c8c94f21a4dc2fc23e6194334c5194f0a693934cf51720a3a3222cc310626c2d4db1561222ac4582d90e3d4a349cef48c0f60f69b8b92465988b1362ace706d9494dc4054b0cd50c4e4808b2314c71ca2b23349dace6384594b395430e527622ca79a21ca4eca78f55742bd0d48c5247aa6a19a15e31c314cd1474ec69a463d5190cd1ea24615e5984b98a9b83350f1ea4d4a7a5e19a1723da8615e868e74cc1a6979de24633422c6398652c618bf22c9793362c4bc6b06b2c653c638971162bd9b0b917e52d7b26a21e31c52c970c726a45852cb328c0cd58c6b2bd6b06726a4cc424a30cd34c4b95613a266395091ec39410e5c8c3212638629462c6578669a61492b2b3a669da3e7188088097e17221a938b315ea78978c314749cef09d92d43453cdb2026b8638b921a3345fa8628e53c998a799a35c53ca5a7219a918a885c8cd43453d332029d8244b518e0b32449d0913144347d0c52e4534cd49d1902e49da8697815e868874bccd0b94cc4e51938d03)))
(br 115
(k 9 20 0x1de17e868c70ad07915e24456cac92922c56ca349c4e41caada6e848a788b52c13d22d293d4b3028d2710a29e5290909ea527a9663345b1721271ea1ea94816caf4dc5c96699825aa189b25259813658d4317e35c7b13d52c12e99ab68b8ef047ab615a3d8d6578ac98e8c89b0c728c5f89f99aa1847a960491ecef49c18ea1863ad6146358a1ab68f88b04798e166146b38938a33bc8b23e27a43422cef13947d6b13d17e26d4b05f0aea182bc51894aae45ab612f47c51893ab618a458778abab64d8b69198606c96625c4e8cd45c518e515e16647d272ac21a4dca491727e6b93311f1162fc8c86b963434a18434d74fc2128f96331cc308f99a424478bf1de4981ca8c986938868ef18e1163587797e29ca316326e28c7785191622e5788b8e613f3349389b9271aea3a1a4da3618e4a41ea59a5e23218e2864d863a9618aad89515622d4949c2742b456451ac62f652d5d0b30f6b58aea86638ab47c1160ea22d3908b18e4190149d0d08b21212a212598ad57426c45a9628e22d0d48c31c31c671162444b849d2f2a24dca691f28615a9e923274ef05947b28e43cc71163bd1b38c2bc1722fd3725a8d82e54b14648c2d50f15e59852c4e90d26e458bf2b621a52cad8d615e4d91b4fc266ac85993749c4348d92a1865189490d2bce505aa7e48cab845a9613a13a628a515a1165a89b49c49d1b12e12e46cb93bcf30a707b07b16516a438578d6ac9721565289e82ad3d4bca492d0ab13d3bc80859cb32468c88091929c404bf12f25a4649fa1a21a2e55b564c32360b19c69790d2361728c8a791948ccd0b393d4b45c93335c5942fd01086916a783154938c172a38e33bc4fc29ea6a1a4b44353915a2fc434e3086a924e50156c18e2bc950b327428e5049c94a518b917e07538cad94f1ae66a322d609d5f486856a5e19a718f646d4349d03)
(br 97
(br 119
(k 9 17 0x1ca122629150868b648c16d3b27420c3596a16a2729fab227ea3a4608747d631e635c4348fa7655c4a4628ab17e17e4e84e96a9386292913a4f51722c28e919391ae06748c5592758c8f8f30b3a4e8994616a2ac518a58ac84593f4e429d6359c56a4613a8b8e610d17e2b56709d9472945aa3210d51d4908c92d2e414e2da1a48c464f156c8a85c8ab0f124456c7893a9ea061472864ecb501464593b48d4726a4bc6705aa7a2945246111f4d450d2d0b5274ad03c8a32952906127a4a5390aca9608349c97a8612923e50c6112f2753b09d2f22ac4da26143282bc8a692727452d2948ce50a189d5651531c51c28e4ed430913153d09c8914f4568a310e1165f89b59c116a19634fc4e42c847a8e11e7287d4640f64786b0f11f4a58ad94b5e4628ac8f515a5aca58c7276a1a5e062ab29e93b1751ca8ca0627a48c2fc9e8ad276a191945c2e45e439063ade2ac610bf31431ca8a7a28e21c9d44c66444c9a8a362c52c52d3d14b4bc51a521132b4ab47cd3)
(br 113
(k 8 12 0x25e3b8af086a4e13a8796619a40831452a4e45846c57a1a4a825c44c9d4343347711615e4aa6a24e4bc0ee57aca0fa4a81f4a195e9a88506512a4d45c9166888984e84395e29626d0f10a2264bace0b625c770af03388752d0f23e25e8d96610f24ea591b23e1272cc790b315e0c25292a459ca27aa394321aac9092762464bd130b1a9622c1ed3b2b217241a3e1432b422ca189b3942864da7228622d0105b4ec3da4e127574a591f0775249a90d0e525d1b11f12311f51c1ed2722c4d89ea364bc2b2598458e547c394a72364554b43cc7)
(k 9 20 0x27a102574ab0da2740ca20c9c8ad594528478832d4c70b918e22e40a6a0c751c51d6f1792de11ec59434fc4fc46463a724cc9a92d06b4bd6713546c46d1f0830d6275173942862fc3644f49f96a20c732268b88693d08544c544bf0bf22d1b0524ab19c5cc8312a2fc4651b49c3949a92e16749ca314309723689a3e6b827611645d1b35c1632ae5a88b35c32e8da7648cb30d73153d08da9231d01095129246524999661726bae61230d7246bd848cb352d3d202b381361caa596635d330948bea5e4fca694b27a524ab966314bfa761668da321662b45391b0f118e62c8d93b15915d49cb346431cb195926c2e4d717e22e31c09556459af63d82e463ab24d4c591652c58d1b1ae22e574b79594ed3d08b0fa29622cb312f1ac6b89b3d54305653b2cc28cb589d9161ec1ed4b15913d22c9d8d3a96a198e27a27e6393513d28c4f4d11353345fa3614b16722a6390e10e9a8d117e5ca3e878b38bf23631c2c64bc8b9475cd2321e156b194b1e215948d3f17b4cc9691708b2fc091564ab0f652ca759c48c8d91756c9da7a0f12c69e9ae0d14bc48c97ae620235cbf4341ec938628b60b65591b072ab69d818a488e55642024e55b49c8788784aa4eb99661e2434bf051a762fc939ae8c89684354746c21ca38a3ae69784793b31c2b68d9ae28e2ba978978ad1a29c94d086a7e35d2d055a7e8cace15959c5c94d27a27aa585591e51cad82b86727463a2e0a62ce0ce868b91ac6b84b8ab23c46cbf49d1340c55c46c9fa062b646c4ccbf286a382fc4ba364b513040c45897146b9a3229646c25c8f44c2cca709735d270599494642ccbfa7a1723c54343c1a28d8e511b4d43949aa522662e62bd3f1334650d47cf3)))
(br 151
(br 113
(k 8 16 0x15eb38a309d06b23657a1a12715a578b73942e41dc9c90f24e579a2b193b13b434a1856a3e10e93856b165ac47ca4a962968787b11f08728c49c7b18a26c48d0d0ad23d1b31c14b394a52b2244252ae93546c9190f09c9ca21ea490d26a9389193513543c505272927a89c8524f543cb92cc2ba89857ade55ca5857a660ce938a30af19a8d893a1e6d83987a94623617e17e6284e97233a4e2262924d45689ca8e5c93b34c5649391313926c2b44d5392e4c73bc4f456458c698e61b6a199a4ec8090d15913b2bc5ca9221a2ac525012869382e54b05b33452c2dae62fc46c3da4e2bd4f0c704798e568244ab1265c8a306b2bc5acbf44d03)
(br 119
(k 8 17 0x5a89ea364647a96626d7114e11b2cca510922628c4b9272ac46cbf1713145c8244b929e4245591303a9469389183aa2663831d2714b1225ca06a388990d11349ca593b13b136638939b60c52e4244ab40c454574f526a69a722361cc46d031151ea4e82e4931b64b88d9030972ac6d96a16719c2d49aa2e29c4b9a616a0d31cc4a92315d44c2ccb56549a94322a6395a0a7a122521aca5122598970f548c46ca312718e46d1303e8ad4244385994a3d4d32067280f110a558d91cc4da361564b80972ad3d2865a9b615d14f5cca488546c4b8ada4e12e8994328cd7)
(k 9 17 0x2e6156574b30b34dc5f94f07326c16655a6650c49826a8690209715d46c57a1a3b85a8cd15e4a8e50e521a5181984886c8e649cab056ac69b96616e04795a4655d1654e4c713d1ea2e43e8bf4d421c578c51661561ecad3944e4575712c628672a2e69a2626e4342b4a799a17f2ac3992e19a5b8a70732ac2dca35cc5f8b98a494615158d354dc2d49b9666b85996342416a2b49709716a26c598bf34c2ac43497236578b18d312e46d370f52021564dd3908f34cb71410ad53c9c89ca7a5e42bd0131c1092d4970ae96a8d85a8ad16e668236398ab544af35d1302d46b15e2b24b89b44d270b18e62fcb3819a8d8e6b985792634c11b5c53d22a15e80a760b71cc2d4b335c34c868bf16735c26c699495cc5cd3d4cc2fc2664b8b32bc638d350c4e44e56526a5045bcb1a662729e84e5912324f55d13d53c4fd0144d1736c16a29450cb94f4938ab0af057a9e156669432769e927292538a1846caf4f44e48d93b2e4b314927a5f8a78a397212e2ccaf19a868b58ab2726444885c8b591b51c2e48d8ab24579096a1a728558b92b42caac8b8a5a1752bc59cb316aa0863a6a8082e48da9ea88559391392e42ba638b992e8d8cd96b51d3d44d0301cd1712631d1b08485aaba8d92711b2529d813a93a66a48524d740455ca8a6e2764cd4b0b950c918919ea59853829cc531c4ec4a48d9174f49b9151ea5249a9661ea728bf34c2525988c8575730bfa669e85a9660e24f4a346c2d4f135c8083b8cd149276544d71369b9b613d2cca18bf40d0f)))
(br 160
(br 129
(k 7 12 0xc750c778e305194a24643966202524a187195a5f85294f1e22d4638939c64353b156434b516649c8358c2d4bf1271354e4ad16317e2d49105aa7e2cc63863a2e8088da8e8988682950d27a2fcb515a05f87122cb514624e0ccb346cd702d54906b91e2fd1946c2fce30b528e86823d6331c46c22cbf28c2b44796717e5599a24e28e71859d3f0d3156a38b394349c2ce55a7289825d1311b38d4f09735caf)
(k 9 20 0x9b8ad2bc6387a90915e9182fc8b286a589736c29e59847847ac6668bf09b16614f1662bc330b305b8e6524cc8e69eac69b9b62fc4b89b8bf11626c4ba8629e519ae0b34dd0946c56c35c7312eb69634dd1b15e1aeb394336c418bf0398579b62fd1726c435230d723648cb314699817e8d84e90628cdb26622e59846d1926e91a4e117334848f534c232b282867297320208739457ace19aaea4e0af49c6d9ea43484a4628e9a891a7621a2cc6da6614748c254938af14625ce52924ec9c93553c0ad36c59c9516706dace2b24a9ca638b39a29186289396615e2fd655249aa6e7181f49b89b93d2cc4ea2e46c45c8098e57c11e23659aba1b44093516545d3f09bac615e4cd170ad2a29f8a88689175949fa7223634c11e6395a27e2b44fd1b2bd010c70c74e48da4e6d855937236a384dca78ab4d428e9186393949c2bd3304aa4e9aace1674dcae93526615a939b6266869c624e24e2bc3329ba666d89a96626e2cc9d859a362fa4dc5751b15e6da7e0b195e5592745c28c28ccd15e16651d1b13f2fd0d35d130166728d32949c8914ec39456a360a30e534c52d39059946b1859a7e919ea14638c2cc628b53943949a8c54e448cd90718ce46d150a7949232518ab51d2702d4598b728c4f48712e146558518d916a4a85a8ab12e16a519b68d9ae13d31c56d390ab51c48c939c618e8689393f46c49c49d1b35d133bc1b64dd332764fc9689f86c999146a794713f5ec3d4ef1472264fd5d48c9a82dc2d54707321a9b8a344c2dd630bca1a44d4f0ad4ec4dcb30b326c3349f891a9e5784783350d26a5b8ad12e2bc36cbf04296a599ae8d83d4b71221b63e86d99a16e4e8688ef0b7254a30ef1b66b85b98a2ba4d836c7d1ae254af0e3119136404898b62026c851a2a3d46b8af2cc2bc1066d8ef25cad49cf3))
(br 178
(br 61
(k 8 17 0x2fc8688d84b8af35c2bca1a3666a6e42415a2bd4326e9388da1e6d91f03148494e26d1b17e47ca310f0a19b618aa78e546c9390d23e28d330712ac04da6e23cdb3348f90934c2b431c46c46cc72b4cd18a2ac8491f11b2e4e30938668b54dc1cd4f14f2bc24e5a8a315e6b9b622c2bce51352e4689e629e12211e5ca4e23649c8699a10f334a715e2324344353527225a58d3d35d030b905c84dace8b89a95e22e6b8ee06995625d171464085cd3325a4e44b8a7abe2864e496b2e272b382e46d49c49cd709aafa8ba0615e2741a4489092d45445795a7283ccb915e6886689a9272664b89b13a0d72369b90d13a564af0973142d4bf36d13)
(br 43
(k 7 15 0xc711627a9184da866393538c5583d4e534c1ca87a3613606b2bce544c38c0d68995e3d45c9a22864cd0d03953f44cd717b0b7172688728af4fc394579161ae2fc46caf042a665c88da26869e61872e2424559a6156136999ae8b838c558bf4049e89c9432e453ccd13f2662020d69ca4e08f2ad1744c4f4899ae1461ae668bf0a6a4e35d1343503)
(k 9 17 0x578ab22619a44cd307189f9493cccd17e0e689a1a21a3cc19a86916236698b222615634d1711622e5c8da24e24e35d190af40422c0b25c8e353c6685c9ae9e8938cd27a4cd490cd17e8685c8da13311b4b47724e89a0622ca394b29e40456a4615ea483149b44c38c56a3645c2e489849a36818a593d19a87844d032acc708496e35c2dc6984d88b38c8d8d720643856a2609b44c5695e1ae44cb50ad0fa314479560ac9e65b8e31032ac50c5595e359ca1e2093314314ab44c1ad370b738c1569b8ee18a3e8334b71ea18a2751323c4249389126c0ab46cc511b0b53cc8996e25cd70b511b1ae4a5491562742c95d21a5f86984d98e1224e94e06ba363b8a71365781d4cd0ca11334cf50699ea1ea6693d13944c5906d09e31c5785950c1652705909eaba24ea485a1946b03c9ca11e3a85aa7a194d72b4db11b0ae94b44c4dd1b23e69844c3d4a515e424d306393744ca33946890d05c9a24d44349a8ee0a33448f90f59c2bc3b8578ad0d6b38c53942e45791608fa469c9ca5c4ae94f52c49d4309c99a9485b426d1359d370cd21244c47d1b4f42e53531ce3066835a2669a2e032a1a51843c9b2264d472a366b85c8868ab99a52c770898cd4343453513c2dc334b915a36844cb515e28ce5053cb916e2bd0d24e18aa59167981ad2717e4f44f4cd29e10d35c9e8cd1c610e26a5c97e458798cd52c2e44346b06b34d130b919a28693832a2612e6b8a785c9165f8d346d030a70fa1c62bc464a70af1f45fa4e24e4d827465040581194699392ba34850cad29a5456d0c51f51306b2260872b5370a48ea47826d3729e3cc7d13714e524c50c515e20623cad14629d430af434cd0c50c52d45fa1216e1352dcf30971a64a45795a4645f88996a7a84b83b83b92e2b45b99a1944185b94e14e6288d94622e3c49b94320615e8984f55746cb5078835883194b52fcd736c45)))
(br 187
(k 9 17 0x17252d1b3bc40cd726e0b646d2713d47c35c81a2e5990f03353735c8793611b26d3308191f2864dd1b1665188d8ada1e27a9d89da063d4d30c39a605b4e52726628649d03077a9a4349b95d2a24d49ea3626e53d0113518e2fc6290343ce309e93f2762bc57d331a68f822d3f2669b94b25a43c4350313b13735c66a360a63942bc5a87a9664a8ef206939e613b3bc4b44b4d72661e24353b09c97e93a0614d40d1b10f1de4d8a193b2061a69b88190d11e4dc2988b8e626d3324e2e61acb38789ae878699de1992e29e89ea3229eb4835aba8d9b62321de43484a4e272535031034cc664435712d24a51b0699de15a72a3e7188192d127206ac94912a12a08b4a49991b3345fa1a1592dc578a4aea7284e84b96a9e8465331334b48785a8cd14f2bd1b1432725252736cf31a419a4cd172121171b64ed37286698a306da1253c4dd3b2cc26e50cdb49c6b869a3e1a64ec638a324e7788786d8b31cc1cc6ba2e1ae2e4ef06d9ae17277a9e15b43c6d8bca6e2e28c91f2d436c66a1a8d86289c8a74246389397e1225685693611b2b4cd1472363345f91f21e5c9c60c515a11e5a8af49c86846caf53c3bc868d12e415e8692733446c6d9ae798564b30f1236404a190d49c314e308c90e5c8a190d3342b45c94f2767787890d23625cd740c7b)
(k 9 18 0x12740c4e51351c3cc46ccd21e424778799ae40c4f51357c4e45756927a172314668899ae2556d4ec26c94881a8e28e3950914710d5b4ae8c1a72938a589ba7a26ea885aaba4b51311316a2a2628b91853344e51513949c315090b6a26424969cab58628d299a398b92ae31c938a3103335850cd45423e8a88996a4dca795e15e7285aa129d85c92d2b2524544a485191353c8487a27448a7a4041e6405134b426c66a1a6295d0a4ab21e69d89d89b9e65a85aa8eba85c89b2762bc63869a2e36c5d4cd2068a804ba6eac94744caf11324e4b4910a31132bc8793623e849ca16b5a2524f435c9511f25a1134b443d3723e4a89998a25a93862a522324b45b5372ba4a4e55ec4dc31c6289b90a77866a1e0ef25468a3e3983e89d93326e4a95d2523150d12726e47c47d3d45449c9b84255139436d6712757443cc71134344cc49d2d40cb56542064353b087893a868c93b56424e43d5921a44c8b9374cc29e0d75ad3746ca187193b20293850d2726e99a921374cc878798ac9c615e818db49c206628b9a2624e80a2e26e8aa7219a1ca434f31de46c8b85a85a99a18a6b90936c45d670a79de5249ba9694afa29651c5754323e21a9b83e88a8a3aea6689393647c5c4a3959166998ba91f10f4dcaf0ef23e8489b94335c49cb784a8cd0ef1cd1b0e34dc4554f07d1173350d4ed4913329e26686846d1308b1ca798a79b63bd37544226236668779ae9d8a786ba761b6669134dc3cc45cd715944d1f0c516a84a7a1ae21a628c710d2bc568b511311949d592121462d54f4b42d428c5aa121ca579150c522a668728b315e2ba394b544d391d40ea40c1f4d70d11941dc852bc4ec46cd7226424b30d719a4a85589b12249c668d731422e66869869a263348513a2263290f2e425a899370db4cc36c51a4e47c22e6b8489b68d8848a49722544ecd743c0d714d4711b4f5032d54d)))))))))
(br 108
(br 82
(br 114
(k 8 15 0x2161e65389d8f310f50c8591b30c4dd170834cc0f26191744c42d410598f25bc25cb71f42ec9507929d3707910b2cc1e4a710b4bc51a5211628c28cb70b329d1b13712a4083bc950e72ccc70b718e47a9e16e13a13a5b91b18e3c85990e0821e4104872665d46112a28c4dc8484b92730c99a2622612a1f450d135848126c2cc3c844d172120f25398e0d6478871065682366ba02564b094f1de212212598f34dc3bc9988da1e3cc2ec7790f08f3cc95055a4697829e45a3681a620c35b44789114746c17685a6e31d131dc22c619032760c225c81aea0a0946bab2209728c791752764389d94326630c5190359c24677828cf353c8f90322e49c2ba98a1e16e2cc5d4c325a9da962661de699230c711e618738ef2ac4c49694146d2f01f5392a2b28b089d10231c8d9862665449c9172ba30d2f44d19)
(br 154
(k 8 16 0x5e44dc9895a262a78ba90340444c404b31ae0e677ac20ef1962ca32cd746c878b0a1620627d3b10b53c0d76150b1ce8f91620624c24d3d28613144c4593d5055d09310225c47cb092a998658a79614dc20622cd719a4ed3d13d14108ab0a2616144c9ba028b844c9116126222c5c4810e632844cb38ce17477028c655854323e0ca1dc418794041ae20d8723e44c45ccb0670b3196818949e612a5188b8e6175730418e632c2cc7912a1750f0d71660ca65a829e9860d619c3c84a8b285d1e53d2063989b9ce30c4392708b5949d8ca0c32769e9020c3236338ee13b296818579e6a78166418ba5586183c89543c4f8ab2066588b8ef2dc21c21c791222542549f2b4a7)
(br 119
(k 8 15 0x7390625eaf86991b4b4308418fa2461f4898bc8c2a0820d3d45c4c457d3d424544464968c222c95504cc97104097634c8da2e13e53840c8b0b329c29cad11345c418b2b684a82ca821275048114118434c23c9545c205095342828986ba7a0c215c9d8b19162ad2313d18e1728c96f12f2ad5f0ab252418f157440c52d1b11b4b42e294852d2d4c420d3d29c53c81a9a13d2ec8d91345c50c9d91929a0ae20d3d1e20833cd2957446c4f51310652d096942965749112e25e2ac40cd728ea080ba489662b8979721727386988197226c9f07531d7511b1371a4738a7a0648c564b3a4e1ce34d17056a762765d93e17646d0913d44d85)
(k 9 21 0x8b136739662ac53887a8623e12a9884da8242456a164ec2824c50b34c4244e4c344c34c136878979a647d4301dd1f43c4e443cc328250cb314329d2314323e28256a160ae5d51329eae8214a711b2464d84da1623c62d1310b1e62626193e05389b43cc72042ac898cb1864a89184fa3e46c8984fa16ba89e89eb3219a49c7892a1e29684285399ab889889188b4f44f8ad232ae86b90b1372362bcf30c733478aea10943c22ccd1e62ba49ce70e72129e913614b34fc2cc3583590210617624e4ccab19c4ec8b03b9565785d85da261665789f1162d91b11b1161165d9134dcd70b3a6e2cc6b9431370cb50c30c6594e1162766594307746cd715b17112a61883133574b34f452c5d89d85d30c658d34650f0b308b4dc52d431372ec5585d8ae8812ac1e4b308f1664dc954cc56c9b94346ce745c53c5384c4b905386b2e448c8b1969eb320b945c2e4c326620c3ea2608b2e49d1751316642b88324e4cc8f0b32265593126649c4392f2e4a784c49797234c9396635c65898a0215d4c5430ae97228c6589546420c5588744c4f45c91323253c2ad2f0ab49c8f065a464bc9394312744c810a5a7a22e34ca19272cc89856a8253c4e46991e6389e881226156b893ac589793b0330b348cafa9e50c89859855d71175254c315725e4fcba94e29aa7a6215f1cc1132ec56b1635ca1aca22651ca7aeaa0a3614633435d4d24e4e4574953c503))))
(br 92
(k 8 14 0x26eb291316511735d3d2c212ea68275650459174f49884b88b8c729ca6b0a3bc8516413e26c7909b0fab283295a10f31c799131310454f50304522a7790aae89c94d4342cc15c1e53326c2ca27a878f31e4a704889e55816435846d3d35d6516526c650d75d419c7912e2443cd4f1ae9e94e09e558ca0d414c9f4d42ac13e66a6a2a87d030d3d1e4b2891026c5389711455a7a594850fa334604b28cd066a7ab0a6a8a9020930ca56824cd127417e4e91620445c9108b12211345c2fd0310b1e6688488d622e6b8ca17e44d0d09d1f56503e866a624dc9f0530933444895a126244ab08b95a2ac8f13129e30c9b45451)
(br 86
(k 8 14 0x15e688952c619c69a82594b88899a23086886b846d134c4254cd185350af0d72ac3453713a31c7103088da2a4d5311033347906889515eb68d719a2c29aa2e15611b29c4553113f0be92a594615050309514e63835c9522a7784d84a87935c988578a606b95699aba0c244d4f061114e50ab1961ca898d3047a2611e668505130f212a9e9ae47d3304f4d72544b89d1ca2083990619634c8995e8b8d216657430847879091184e52062620cd1855d1312141cc59080848a6230a6a2754106111e8988326a3984d46111e4dc9113a1665783a88526a6686693e8b815e8d86524c4183993a26c4388a0594c721ca31262da2da4dc4eabe0aa41a4e22a44c9b09b4c426caf3445102ad5d4c509)
(k 9 17 0x518bf15661823c47cbb14e1f4c31841f44b825ca330c538419564088704b8fa4c4750184989131d44181f481114bb1564d81d5372365788b93126e4f8830ee28c126308c322e5985594e9a88130a17eb282acbf08128c4fcb31941568185c4b30b21dd1b1352041e49f13527a8b85984b93e20653a7e8a84090a08645c40cbf0a311710328c4d9768d93f0bf22c28cc70f22361cc50413d3328c46c23c7d2440f63984f18e3c89f8f318e27e6b90322e459660f315627cc313613e9a90358c47cab2a226a8691712e5d853c45c61a7a5043d046c590f5510c71e431c9e906146329664081ae8d90b2262266390321a558d20454f4a712f1ce28c8784d4753ccaf254cd02ac798d240c1f42a90d13e618c71a42acaf06944d950c31563485912244c57b2a1c8538910ab20457afa18625c5f8a32262cc5788a4a814c5f8d22528f853c970695b42d0814341a428cc30af1864a88f90ea68598348b2be83494d2fa229ca10d56421c538a097e0d24348549c578408d144c8487982ca1e3288691312720414e409862bc8488ab2889815451a7a434c34d407344c17e4592221d3508b05940c6388108990a8685f8ab15e688869274d484aca16d1132fc84aa22a28c89393711953ca1a8210952ca097130221421e5fb2a5d412233a0698935394510f327609522c2fc7d1a21e657a620952ce40d410bf15e6886890d20699868a6a45d270c715e2dc1ccb312215e40c5f8b71f42bc55a2e898728ab22e344599311de44d091d49d))))
(br 120
(br 92
(k 8 17 0x6185985587b5242cd352d436809a5a8f64586286d23c27c21c1348b1352444d4931ec2d48f1f41864f9350ef40c3bcb513503e93ea497e4349d07d16a4d4710f30b508727c5d9de18a819170bb0b53cd2108190e4790d04e84b96a9e835d1b21690879a4647c87a7a45843c22ce32165389b31c40d170d72727786289d16a8690a0f54844f82748b1212d48521a574710b50a4a7e40c524ef0cd1b4c522a3e8d208f08311e3889710a2ba13e1f4bf0854bd510940d29798a0f321aa79272b221a9693a09d20c4988b09d23c3d48548440c2d48509d1945747d21ca5)
(br 56
(k 9 17 0x4f8ea3d415e4f8a31660a20fa4347527408b1d4953341464e986ac89104899a18a4a8868952d41f4b295d0ea5288b90f3d45590d08a8fa484af10d30c9d12212a12222e4a95e2044e98a18a5941f49d16530ca5061b321434f4f51755844e49eb0a286ae8798ef47c6150d08aa86435212d5590a093a0db274294bb09d25517095334484c309a21a6144eaca45429aa7845a8225e6198ab48d20af3142d49e84595922a4a89e98a34857af20ea12a66869085075254c509f15e21a818b30e331c614d314f314a54e44909a93a30a2424e95d08518e9e8d20b210a2d4638d235cc50ba06293e2ec8715628c3e8519ae22e7a89b09b274810ef0b514652c9790235261421d914d430c8b8b529a9089caba52a520ea25e3085989ca2e6685450d30c458294ba92a30c7d0a517927a4a9222042a249c6b8f52046149c94a1d4272228ac93d20435c7557456428d4d2a22050d075244204952d430c2c8a39de0d24a8bf27519)
(k 9 19 0x2ccf527429c28c9d30c6b8ac92a15927a4a99a0ac92a668ac85949e8d70d73d5290c21d4a896a0cd5b41a50d1362b29e98ad48521560b30b2518db27425c4e92a15627c1d49533419a1a4952ec49c4f432879a9e668c30d709f42cf50ac90e0ee4f45589f33432c20d0b28e35cf51730973d4c31241863d46514d0ba3e87a87d35c30c9e8d73142867a8d72541064f8970fa2fa4a99a3496aa4847c7aa522529b90d29409f49c6b1ae1ae97835c87a5e7a8194690fa0fa27a349163d4499b616546c8192f1031e69387798624c3bcf521c30c6b8f528c186458b51762521ea16cc30ea5183a85b0f3206358c527c1365185449b4bc30cc50a311428c9f13c1764f8c52ca4385b8948d63494a16521c628a51ea4e8a88c50872d44e93d2551903698a13e26a2142748b9ea0a228d1517d25429e5389d19a2544f8b28a262a922f22e8b21ea5a84a89e84a99a3d4590bb12a0ab3d4454bb27424e6594e2bc47c26d17045a7a818539de6289e96522a3bcc35241e646c4dd1b2666d92721e6b9430d72862551718a2168f9031dea496a348a508f0bb3342bcc50af13a07998a9394e1166693311f45d4913d053a7aa48629de6184f56515e0af40c8b8ef3144088a8358871c628c30cbf3141c6be92a93840ca30c52cc5399a174590818798a1a4e9b88ba3e3bd490c5584b509529425422e628b2295395641a44e8578ea194619650810c2528368c30f614e0d24e8b352449ca49020bf1968188f25e9f8ac8a499a19d173140a54b42cc7b3141a53d00e8d21ec9d0ef1b69792a15e13e6b819c9f27a24e3d8c30c319643902102528194cb0ce34846c349020e4a68ba254b546491)))
(br 104
(br 46
(k 8 12 0x3e8a483e8f25784f8af53c18e4dc4090eac81d53723698843849a720f24f824cab0ab27d1944c10e29c42c8f12631c79156124409ea10e13411e4f8ea0eab284f88f14611eb28e24f40cb29c730ea27a5589307327c8108311f27c3e827d0b23c578931e5090610af2623d43d48f1591867185a8a318450c7a98e9c83085220416a899391165a8ab3d446c9b0ab2266188088b08b4e4534bb39416a7a8a70f52ac2a98e18e8c82ad791361c64f89ca7a30caf12495)
(br 40
(k 9 19 0x5d9361369c87aa922486185d87d1b43388b2ac262be81d44e5011f47a9311314f4492b21315f44c4750e28c95e2622044647d28c28c1968790311f24643c3a9c62628d95e21e7a85197e15e31c31ca330c7906392625e3a85790e23e2cc438c31ec1b60e689a622ca4d4f516530c9f1130f220651caf098afa1661653d0750b315e2c8b6976909ea17e4a83c81de909311656d21a728a38af0e327a6187902ec854b52713d3d5655641d42ccf50fa2485d83a8879ea19cbf16d1ea618db06da625783bc7d1ea438b2898a6a49c2ea4d5312b23a843caf2167a8878b2a2a618938f539424c4f87513621cbf1e5490558bb1032bc878aca4eb283e82ec8749c2ce4cd3156cabada5d4be96517d524ac98626228caf3941762ea578ea5f49546415e9b91323e1272cc4793d1492ec2cd7d3d442c9e91323e38d6513328e1f4578752fa634ca93d4c496a124e82ca618b293549c4c4af16d0af09f1864a88a93698af23c8368988b207531c4a89f26223c7909894627c47b029c82741e4954c4b28728aa8c95a12a44c4384e47d32a1c86141254925421c9d12627cac9ea09e1ec2cc32d2712711e3e90e0e69881f50323e4dc40d3104e9662b222a98a6e8795e11623c4a84f93a22a499ea3c83988104096625a3e93a11628cab0a313a4787791324c2924e8712721f444c47821d7d2cc7525a226b293e8496a0bb06d17656824d2f20657a2a0795249793d08722a0f2bc949087605350478930fa1ed151144d45527418e40c4982fc9d22c274af1e6b282fc9d454650731491e4368812722ec579ea07d0f24549f0f30712ec1ec8b2744084795620610e408919e61f4932d4b9)
(k 9 18 0x1761cd1918e2bc15626cbb0e625c46c7195e136a489c89b0e66389216e11b2bc5ba6218e7a8bf1e421c4c4558bb26c1c41c43e931166898898f536c25e5d90e8486589094d4243909f13139413e89aca8c8226b29764244243895e2427a844caf1131ea13e578e223c438c714e1b659821d3713d0971769b9ea434bf5645909b01ed3143c43d5910627caf0bf196196539ea4241ecc70af0e624e4d839a36598f24e84b88c8c71cc49cbb0ca8898954c4978f21c4b295e0af1e48a936424ad0719651e40bb3d4bf05f2cc5381995e0aa438b2a920af5644553108596617e978c709b2bcf51e49d21444c21c9c86da9a1569ea120aa13e3e88f2b221d1904e9960e623c4dc8b1268484fa2611640c4e84192627caf1e41e444c7d07d4c4612d44c44f4518550c21f51904927aa487a80ea3c9ea44cb309546433a921642923c92e20c438429491ea5982c94612a8c9860fa4646d9132ec0fa4a872a320ce7a872a2628cab27414e0c31ea538f207307952cf52cc164bb1564eab22924644542926189b5a4275194c44395a0a70a312727a5986d9567a8ad2745d81469893a72a120f61130aa3c90e27a2160792cc4f4cb43c779471e627d493d453447c7507913a9892d0da98d1d45192d1f41d56510b15a26247c59a1e10f1cc7790b25e258554f447c978a4aca4b42cc42d1f4f4874241411cc9e8398aa0f62747d04e8fab2a268c96a2ca2ca10a228f509312e0d6278458e20e4b50971553d1990b50876044ba7a10ea4a2a15a15a2d53d22a25c792e481)))
(br 92
(br 82
(k 9 18 0x2043e88f0618a734c8513e0bf2ec6190925c42c5d9160fa5749096a1390e610f27c710732364796a0e22c87d11610b1cec292d2da16a7a90a0770b22084f8e21e49709409a93e13e22d3f2d422c464a19a681822ca5a720f29a98e1a68688c886a5a4d48997612aca12610f0e2498971dc5988b10e05513c4390220611611681aae116779331992368b90a1e62ec4fc1e5030e6102358ab9760772ed1b21440c214ef03889e4092e0618be9086b8ae18c1a410445102359161661e442966ae88126a26a438499de0832043b92e06545c7791633819c7108b2048f2d425c2b8a71861de42d210a71de9f88b10f1433bc45a2e08f10a5386192e08121cb516745c30c859168185d95d26a15c21e42a1626ab1897a7220cb334c0f41dec391721439c978e20ee1c50303590a19c8f8d20acb1657c810af8d62768f91b1674bd5d15d4d50f1852425d439d5f51c2d426c79116087aba44c5d88a428458d2485391392064781e53914e30c858618a74bc25e358bb11e81839c71b16a384bca721214e6189311621243a1e5d4590c30c344c57d3b29e2be8495a63a7a0358650e25989ea6a8784d49f08b484869333cc21a428b313e23d0b09f25e26e43da10b357cc709f9e65443c9091362ac31c9098638c8d92e0fa10a20445d210aab6845d6d1c408b42d2122e085484ef0710aa9aaae5d815f574c2a1e4d4c70c321690822cf34344dd170a394e06745cc30ae2be979de69a520e607125e848a731c4083e88110e4598a13e0779e6ad887a5e3c8a89760674bc3b89f44c262c49510710712fd7940c1862cc44d0b10b2fc42d2f07d1172fcbb1162cb321513cc9383c9631e6ac885a5e17e40d470d344c10a5f976868798bb10640c3e8b711e2148708508525c458858538d240c42c8b0b3116619e61ce22c51d0320c17e3884b8f212e858bb10e22c9f4849d)
(br 52
(br 178
(k 7 13 0x53d2309b44c2b51b17645cc711f2464f824c46c8b11327d1735c2ecb18a70cd16331c5d93e12d27e4f91685826d1308542d0d12904d8f28693927a079435493cccca4611647847a363146b9171991769983e8850792042b42753d1ae3288996a9682b51308514e2b45aa7a9c8564b18d74f48d9275242740fa998d72d444cc50c548c13a2d47949c2d5394642749784ea5a2926291943503)
(k 9 21 0xaf4f58513d4cc2422ae29c99b0a9e83e88a90ac690d5e41f40c751ca713644c855744342144a4ad1151e55d1290ef4558d13a5a826c53a7ab6829294ada18e9e8b3979614f509d31444cc686051f11325c53a7a1214a4485392ba6342ec5387916a9e9ea14929e5e48690a4e45b4a49670a74f5292c22d58513a1de27c1e42048512e27c638cd29c26c3ca2e08524c4089711f27cb5087079a7a9093a8a8568909492744f481036881af2114ae8f214e4e881091902274c345429d7509d22c8681e49312e274b509d1f42d0438ce0fa418779e64346149e881114c56b4029d592d42d4b08214b529d2105436a7a242b68bc92943414e2c65a8a75e4999176142426bac29e90d26222804bb3229d3d114ac92113127a4844851f21a9496aae82152904522e0ef604ad0d710318e41a429e84289f1c40cd2425a89b4f40e25aa524089e8f22a8226bc9614849d08d92312345c564ef0c7574335330c730c574b54f42063bc8b9234f4718a5a3e908485612f29b84095d15d1e5314541f4638664812ba274b512127c0e64ea1aba86381e48156415925c459e615f274bb11513a4fa420a1a7acc92909d13e2ec3588f4856107922a4855d3d44a42045a8cd15e2753d2da16a9890d315950cd03bc9091615644d174f42bc29e45c8b26c998ab4a42acc32144e87d0c7121126558638908ef22c1de4fd3d20443d170fa434970298669ae1c52909a4f83cd0d1614849d2d40f28693d0f32741c44ea42ba83324fa7e524428ef08f0cd27c4da2e43421c9d3154d05a8cd0c42ed210909ae2b42ed370d329c0e348449cef22e435852152909f1492b44d13a13aba84e81e5492b448c5d85da269089491720c19a5683596a2745d93e22e879ea2425748b8484bb1ae7786b9394dc164408778f298a2a1ae1814a4a690d1ae52424c5389b2929c90a1813349f083129262409492725a89d3157d))
(br 64
(br 102
(k 8 15 0x15d12e0f61cc5d89a92e1291555d27c3cc4f84f8bb12225d0b0e323e46c5984fa16c38ab04fa1646cd70851273143153127a2ad030d727c15c8314c4889708193e3d8851562b64dad64582dc9715a2a2628e62ec4b89a84ba422a84ba7e4f8398ad1768184996612112e9f8c50b72cc3150d26c4344b89b84dc551ec1ed6327e23c9f16e3ea661263cc42c8309723c40c858e72ac2cd0f09711305350d2111e40c599ae04523cad03d8a24881547b04b8c71ec3cc8b19444c3d8e61e43587703d8aa1ac8f15a4f96a0732cc1ccab11b1634dcbb2461668189b9231364584d9a62ca27ac494d44d1704f8b309f15a43c933d43d51709f08b22e27cab11324c484524d721e4fc5304ba7a388ad2d509)
(k 9 20 0x18e23634c8509b1e635c5389f22c1944292e10a5d842c4bcc32124d87d0c517623c9f0bb2125684194e3684f8ad24411b19c5d8f32060a5966339ce498d30ef29c39c9f0b306724c2ccd31764881a8711cc42c7a8712064f430c9322c3146b8ef17518a15c7125c14c388970ce4196a0ad22a47807b1942984b43c932d445815c8b0d30a6458421cc819e61163cc590f319c34c2d4f30b2a383988b21641842c8b35c2ca2c98e22a1a64287316a5694e0c73d44188b22a43c799360f60ef4542d9031943684d11e09a26cad0d722c9f0b52ca1cc9389e93516a545030670ae1cd1524423e3290d21e35c3692e3c81ec930f52ca4288716509790a4d98e1063cc8b09b0ca4d49f0f321e4346b89f25c4884f8ad2ec26c44cc711621e4b89131427c5392f1ae0973bc86aa22161ce31d2921c4a47a8a895a90835d211de435130bb1a642c89aca18640c7989090322c858a88b0a42558a8a26628558544bb1e635c3392e0ee0ec47c650a64c43cc5f18a4988f8d722c40c7990b29d3d2d44f04d8914542062b4910818a63989d91b1ce1ce5d8ce18645c7993507940c13e236498ce59a1e5a823c4f98636843c5d85d9212b4b509108f2ec4998626c19c1147329c851650c527c43c9306513e8584f88f24443c9b22c10327d1709f24c45c9b0f51352b427c650f22ca21e4d90a6184549311f03d50c8993e5a84f4b509f5950905948519443c6d10320c3c94e63845c18e4da1e21c43c81926618b31161f424256a1211e24cb511707b2d4848c32165588588312f2163c8454568909e63c88364440d6521a0ad42c42c452d4a734c6b))
(k 9 15 0x1151710e176618b503d93e2d4478e22bc5a8b30a62dc478e615e1292d42682fc531e69a93e4584d48b00dc8b1ec9f11323cab1f41cc9b1150ad0d64783341f48b95e4f89b20c2bc31c4d8d330c8490e0ca458da15e1032bc8b097a526386389a45438c458f619c45c14c19c578d65a8358b527c2d44f89a15e2d47d24c18e18e40c40d154ec3d8819161b49f1a64782164f8d306191e4396a568668af22e11e2b4c721a4d8f20ad3bc9a9031162921164f90326a1de5a833a12328818719de4647d09398e27c5982dc2988a2d4698298f69a8a484f8e60e6779353d410e8189b1de1de61881a2e8a8f20934d50d08b8ef52427c9985d88b53c8b84fa4e9a84d4bb4344d48b8570ce16a4d52712721c19d0d40cbf0bb16543440c868da0f614f1f45307d2d48ba6a8993a09d1cc2d89b1160ee5d8631132ac136618ab1ac1661664e9262761c6979190da4d48193e16a5584989d156458ce03b9268b8619de0e65595a10327427cb50a78459de1de8493a2cc5784f89a96635cb519c0c65a8619de5690e0ee29213d574772d44585a93e0da6540ee5aafa598718770b21b44fa2a0fa314ef02f86a07727c4e81aa9e3e81ac5f8fa2a84e9162060ee6b88b07727c1dc2753d2cc27cbf2d5351ec91))))
(br 72
(br 132
(k 9 17 0x4597e28ce50bf3d444c2ac8f1663388f4c45129a728810aa17e52457931166292be9ea1460db3943c9660fa578ea938104ab03946736cb3146186b28144e50b24b4bf1841443a8559ea2b60a2978ab2cc73024e47a927a8812ec44c308698518c226e5d9de1de4e84e94d179594c295d4fc11e144b30e21860d31c4bf05faea3588725e1746106b11e20cab113071a4ea693a7287787190f2366188591611b16446c7108158447a2e9e94a069902be815d0c2988d21697d292544e50ca4f412f4f4ef13d45c7294a568a591b11b53c45cbb0ef47c13a36c1d4ef4c4c282cca6a629e845c2cd3743c22e6ba2627a1a4db09ba3609744d3109d4b4939deb09024ccbf35c618d32768b9272162669889b873a4e2968b8408be93a8796604f4752cc8ba6e8f86b93714b2cd1b06b8ab4cc939311750d75951b36c1a697927093aea618939b625e8d9dea4830d312260ee8f93702754929a47c44d3110f2263bd612363383a8aa93897aa228247c1b63aa625943d4b0a9a43c22c2684593a1ea2ea98898a2647c6749c0d2268898ea4b81c52f23ea88560721162acb08ea2624089e7296a0da0939ca9b93d58432a72a6206110ebe9655241b46b8b51cc27c3d87d1462c83950b22621e4fc8b8ef1330a342d494dc11ea484f0ba927394b30ae11e36a360db166a48e62b62b67283e88b2bce3042ce34c48f9135c4750729c61a638caf23613e4e8b89852c24f439865a925a82fc671b653844c9f23c6908d88da2e3bc59294c5)
(br 140
(br 82
(k 8 15 0x2c2061a7a5989f4fc0ce44d170658c345c7904ea2e4f88f1172b4519023329788b28239c2ec9f4dc44c9f93a38c6151b117574590e727e2ac8d9131e638c951750a30b525a408bb1d41565d8c32540e357440aea9e83b93a11626e8b8a71862c8719067787389fa4e45c5041a48b14e15e6184a98a2be40a361024e8458b2a8213e539c68181d4e72ca27c2ac1049d2821a4b512709d2263a9031a620d170938e224e4198616a05930c9d5442541ac7913a5448b1030a725a4bce326e0ea22cab0c346d0113716622c2cc458c316f4cc8f0750d25589989510e40845933133504e308f1c612e22d1b2ba5941c669aa20d655aea2660c33bd415841665f8198b221c9d184e5)
(br 90
(k 9 19 0x9391e4f83bc525031494bc8f0c4658558e20f320644c0c4ab27c2ac2ac47a3697aba1030c413cab0e6274134791b63d8978999232363cc6991312e47822d7511b44c9d04f2ace506b8f6194db25e1ac6189518425e30c610610724b8ce1d43c807e44c9f1d449c6517518429a1d4395043d8be0db184358650f419429c30c6b1844e93d0938ca4384e8f21d44b03507d1ec568790c315a328750391862ac3c86519c4f0478cb07d19c20644c7b06727d4d0ea1c8aa40825a61897a7a186b290215e34c9f09f0752ac4183e90220647861a367283e84792f097a263991b1864a836c79aea46c9ea9212d2aca89ca1c84086d94e1ca5243bc72a6e2049f1e45d0c509d09d2556116f1943bc44c32d0313d3bc6b13b1064cc389ae47cab09d0290724a8e61ae11732d4308b9b69985950f34c2ed1f24612e25472a26065524f313d3bd371652ea174594e50408a79ae6d8e55c40ce1c44c4812866d8459caae81e6939b640d4915d0db4f4ef05513d0e4308c529a2749546c69)
(k 9 17 0x612a22a22acc3046cc35f49502c98645d6506191715e4a85585588f1841968d96530ce51a42acf506112a1869e82d88718f12a3093722e29ce50613d4811130ef13106144c755c479927113594504149184b35f4282bea2e594f50938ea20457828986818458c30ab13e2046715e6187503a8ce2bc7d14e15645a4e0b30cc0e72cc750d22acbf12a21c61034916226999170289663e855aca2bc27ca705989991ebe8ac828a4eb288130d033949d0438a33943e8338870e65984a8b30af1647b07190313a6193e1663082747b1268b84783e8d311659813c7d0ca0fa40c8f1165184588b8ca57823c9f08f39ca70a30d32cc538e63a8538479862544d85993a10e2cc9f0f64084591706d9a65387b01d44eaca4f91b2fc693142e83685104f4ad1a43141c46927e2364fc3908b18abc89baa210e30afa186a692a0b88c21f44596608f2cc3d8a891b2ec53829d0328c9509f0f628cc508f0bf1271ae59aea28d491d45c445c6d1741766d85d8ab45c23cb30558e32cc5d3d4cd)))
(br 156
(k 7 12 0xb544c314ef0ef49c1cc48cbb45c4bc23c6991345cc522e18a538af0952d445cad36c0d26284a96a1a645c8f0d329456a7e27e22e698bb0f352422cdb0db05d254b509510e294ad1cc22c698bb13628c5f4ad3bd370ad26a0ba9e82e9ea07d1a68999a27a1b622a188952b43bcf50ad1b4690539ea3a88194a558598a503c8592bc5691540c2bc5294908b1a46198a334e3)
(br 164
(k 9 16 0x61832a3619a45c538455372cc15a32c59a366183e8852ec8108115a19a619c608aa3607a569024a815a30ccd01ea369a9021c8595171440fa2889a8c322a394a308125422c4997e0b29864547a935144872742bc618a31021862057d0be8a27194d3142ca61840a2e10f20414515040a2e29cf52742b4e50b31d420436c0ae3a94e30c3e93a4a85d09b8e327c3a81342e91b2cca708b20422c7b09f1c62049a843c8191b454b312a61818632a2e3d4ad3341162e8f335c598951cc658af1a610319409f22c1d1746991e14e22ca712f1ac5f8cb0f607e478ea05d3341753124d1b07a8731743906719623c9d06d93d0d446c73841a0622c46d0f0cb4dc3d4669a63289d0f50f55f41ac2d0ea1c90207323c9381cc818cb11e3bc9d0eebe87a93509d1de93ac211e22c8a843cd71cc5785792a9b83a877afa8d8a25a8f214e30c2ec6d8790bb1865f91e2ca3d84a83286191e17c3b895127164bf32c47cab15e0bb3d41682bc850ca0c245d271173d5651ca12a4bc49c8fa962ca819171de4f44291530cad09515629c2ac12729c9995ab291540c4f88188194e254bf05911e50c8f98604b8f65689311627c6185391f17e3d46b95611e11e559768b99a19a13d08b194cd23c6589b95e0ce718579361370f61163346991e4f97e0d329c29cc315e32c3d93a6289e8ef0c527409abea620ce2b89e89d194274730938cb2167a885a7a15a7795621632c45d632660d60524a8e60f62b4d310b49c174ef0778ca79a6e1174dc4dcef0f33951f01e8ee07a1dc0a23b85a5685694e0ee628a78ad0ee4a85d0ad1341de988cb23e50c628ca2ea594255272fd1b2d469)
(k 9 18 0x11e0b3174cd1311ca0e31ea599353344e82cca519c478349965383e846d03294af04d4cd0e65982166687b2cc72a3619a4f4e31032bc8b0ef0ef46c3495a13a2ba13a3289540c254b311b13e0d74f5032940d24e9ca20646c2747319a2b53505691e294ef0348a512e7295d2a24f4e330c1de4f827c7507540c3bd6f5744c429c6b8c62064d47711e27a4c48b08f15a77823c2e89a216528578670ee26a398a215e2b9668d8878989a649c56c8b1272bd3700be598a29a89a94a1a49d09f04e93e4d411e288f6be83929a4a88d8b293709b8ba295614b42955d08f0720ca3aa9a0ea0ea1955b2069a80d4a50d24e9ca5a81ccc329e45c5386687d04794a4585947d102294c508114a14a8b93a1ca45c4094e9b8328e519a2e8404a507d05f98653c9e94a4e847a2e13a408628af1de45c1449d05da2e52a6eb7822c998e506592f40caf2943e85399a14a144c505d10127a529867185380ea9889f29cb309f14e71881a7a5743954f10b29eb09332cc2cc9d1031668b94a1f40ea2949d11345c4597e02fc9f0652cca512a20481915274478e330c1d41d4b308ba2a2e84798622e4083894a668408e50e224e40c4584e9ca4784c49f11516627a819652041de2049eae244c9393a1312024cc8991e29a4e9cab08334d324e0651caad93d22c3998515e9b84e81ec9d11ebe857a6e4a96a3c86585f8e522c294af0ef1b65d84599a05907913f2065fa6222a9e8988939caa181948f3bc3bd1f27440ccd30c1a66d823c4e94e8188993129e4dce51de1860ca7289b0a7274bf0408954fc8194a628a189b8ea11e2fc2bd370bb5849d2021372fccd0af27a8f8274a71a62fc5798a8b8a7849c4f4329024554358412a1883b89d0ca4095d1ca9881de9ea625581ec458732544098a27a8f8b185f9ca43c32c4a83b9ca9f8b089545c49c8b8db6144c4ef4dcb51a559)))))
(k 0 0 0x0))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2.result
