import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean (@bigdegenenergy)
-- Reused verbatim because reductions/Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean defines the exact same H2 proposition as the R2.H3 sibling.

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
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
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedS : ClosedP 5 [(129, true), (131, false)] (rootF 5) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(vacF 131)
(pb 4
(up (br 170
(br 152
(br 121
(k 8 17 0x16b324a3051b1ab389b8cb16b2fe0f6649522dc598599363048d16b28e578a9b1e6b89b865cbf8b331eb58cbaa66b93e11a2a6508b30ab96b35d6733c312a995709f2d628e4d84a8af14726c5999213e10e1366498f174bd94215326d3765c0f24682bc8d2042ea409422a4f53bccd05587791a214cd09f1de608cb8d7324264c52741361de4dd972e6668c52941ae62a6a0608ea2fa33259cae91a698304d7189204a1156294cd4f46c43bcd33122bc678c11460cf1de608b59672ae65a7a14227a5ec284cb1242dc284ef0bb16e4d8558a132c5d09b19709f26d370ab32cc1334ed)
(br 141
(k 8 16 0x1ae18a1863bccd3b413e2ce6fc6697e17e4f4b730ce50ef1da64830ab2831ab1b36be9e217e3327881165a8408b53c5630810a52ca718788c935d570bf0c955cef66ccd18a0c12ae9e89e8b55ac669da2ca27a528548b984697e5bad63142d66253d2d42245ad5705fac60a511a5fad6bd99a7299e19616a24d572ce5acbf1562ce619ca0659ca14a5f85ccb59ca56cb54f40a555cb597e6699e2de1da2ea5b967394b59a616e5acd70cb9572fc16e72ae67886b85a9da7a86bc16a14a5f9ca31266aae5cc2ea66ac6678cf8c488d2fcb89652ce58cb719271a2e0cd1132845cca717332ced1de1da71838ccf18672aee18930c5b8b9872986322648408e533c26cef33432414e5a86c4b732c34cc7192b38c48618448ab27c614970ab2dcb99961823142dcb5173284cf18d325131d505b93627433d7319758d89171304cd3b43243b432cab171324cd3d553)
(k 9 19 0x27a788618f10ef17e5c4c93343bc0a12d4cf44cb384499a146664b497b05a95d27cd319a5f9da13519e9e878965334d70caa7a1de33c08d33d4738c33ca53341de234b299a618d88daae21717559d1cd16b2f6e484e85aa7a9a8b897b75589066ae2ae8574d315d2ce678c5971335993b410266866a7a23e35c2fccf1a6728332c58b52fc2fd673b41bf2fd670bf1da8f8d19ae7a85a99f0b547d730d708f9aeb98b98b51da698628f15ec5ac9e85aae67284dd8f38c7b0b298f312728ed0e516719f5cc33c334e562cbf0f50679ca5f8478953b4d35ac8b05f9ca0ed2fd8b31e4d96e0953049a822423c8993e2ba11e3697e2e25a982768e539d570312669da322334c35dc13e13e5f97708f08f56cb7b3676823cb709996e5f862ccd97e34c9f04e97e619ca08f394336479da324e345c0973b4a32e602cec4b36654ed322634b52fc2f6cd8cd973316c482f6cd9892d58f4f4cf0204174668c794a5b9ca314504728a918a334f545c19b3c47a9712d42a455c5a98917413d6359b2ee1411569eb1e529ca314cf192ba9530bf8594811654d4c299e9e827a174f133c5c85d4c699e5a89d0cf312504832ea19e4786795e3ec19e5b97e9e94a19e5582ae2d4a515e9e85f8cea7a4e9867287298a2de16a0b52ae14a488ab3944ca7a679ea3241ca34c7896e6686358508919f2fe2dd730c109d16a635850775ccab16f34d13067ae6112c2844844b1a5a8771a6b38ce8c7ae66685a8558b53343126c4b559cf504f8ba13a668229423041822dd330e25285c40a520c7133d410a130cb5069264bf1890504c48c36c4b51ca4082d5b14d4b485a8c4ad21892d4a0b62c295d4f4ed5accb)))
(br 180
(br 158
(br 96
(k 8 15 0x15763c214b70ab51c19e46ad60e09a2c48382eeb0a0d139c39dc16245d286a1b0e798c364cbfa8e3821755902ea8ec486b8e713e5858f6b439c63cb59e60da6183e89530a0ba9096eb28b784d9a62bc1a26b4f31866b8909c611b2ae71871b123cccf16f17b286c483dafe35ab08d8aae7391a5a81652d4cf38c234f329433c7882dcd725433c1664a8c584aad6c79ae7982d4cf38c28e6256116531263c5aaae7382cccc9a535c7191a2ea52a3a19e0b599eb28f31a414634c578ab3cc750ef1e261833cef14731e09f34d89156798e32343cca53344dcc484389b967624b187399b37eac8cb8c4b4a58d6b6145d5990b18da695ad0c298921c6258b26eae8538ef18955cbd96b069887156b595d2c665b1e19b33c2ac55ccf1b534a63cd35ac21d47434ed)
(k 9 15 0x1572d4e10ed2ac3b4e70e30cd07b2d425c4a8cd6243126894a7082d5ad09535a699da0d11a65a8ed172738678468739ad2d4d111d1a24a8b90d131e624f50c491d384cd58445c2d47a8bf1da1a278ad6316b2835c8b13613673b1e0cf62c1c6c4afe5ac4758f4ed572dc05f8ba6b46b8c33c433ce32d428e5ac6786eccf1ad30a69b1230aba96a76815733d892347a9a28d8598518c48cf2ec599a203a8594d68ba6246b485234d33d4b91731ce2ea584c488135c6bc9b88f1570f66382bd8f28e538c58812d66b9c2189234709a61ce3165ed8f2feb396b35a5845fc62cb392ec491a2e65fc0dac797b6256516119b2ce5848d5bc1891475cca723459d5733cd12d42ea698cf0a71892ce698ba99e5a9da0c484196e16eb296a30cd10558b5344c70a70a759ccf2945ac4dc1ded78508d296a3bc4dae68eb1e05990a78aca31e62cb38ab9c12ce5a89b942c48c898d2ea19ec484db1e2ca624bb0cf62cd31890ccafe65cd796663c9b9562ea1ecb585a93618e2ec5ecbf95ea18579de2ad9b334f305b85955733c5d4c32d419e7a8798cf2d4619a20c32d4b917506158f5d4b517217212228410e4b98f2046796ac49da1a618f2bce10813b43b4ab1651653cc1a64fad608934c5a8ab63cc496e16a6199a0b53b46682ad890cd59419a5590630c4b8bf1652d4d1294cb))
(br 161
(br 134
(k 8 13 0x10eb999a153254439c6609de2dc0d32dd6b0a50870cb316bf96e7184f8ba9c65bd5309b09166daf2acbf95e08f2fe5596e718c751c30e2e6bf9772de5acb73ecd50b70cd32c5d4564cd34c2dcc906695632419666866aea5b82dcbb18e334ba85595e6aaee16e2ea6483bc63b32334ab0c5ade69ad61923342acc70af3554738407b5d4c90c90c931cd505a912354d30ba9c60ab354a532c14243843912136899827681eed78952bc0b53445d9ee62d6f04a9923457f0a11923441c6468c71da2ea64afe5183961463d8b31752ad470bb1462adb31751c6cd868b16bf8c98438b338c51c6899709b12a2cce36fc38c244d15fcaf05b8af51d6f354e7)
(br 118
(k 8 13 0x1c667c558c493ea9857a7613eb58645e95dccd0579aa8986aab218938c2ea5ed7316f136dd8c497538c7b0bb1c65285d4cd0a339c2d4d3224564668bf96f64439c66cc71a6e085295e6a92a09507b624146dd8ba66838cb51762e43cccd07b3243cc51aee31265aea408334518c48e30ef17f38d7513613627c23ce3354951ec1732e4e70629aa6384d8b989b3cc7799a19a7186289b04799a718a73046444f8c50719921e4b50a716a09f66c9b3049d9a63681b45a8953342d4cb06389f254d507188a60912d68669af21c4f8ab19a6581aa5a912304d31af1a67546bc53956638519ce09f112294cb1890e7192bf987153276c998b26dcd0d797f6b4564ef5cc5fc35abfab26445fc64aea18232243b5e08d3042aca53bce30b93121128985c84496a325753d571)
(k 9 16 0xd70b72265d45182dcd6b3a44c8d3242e4234d10c938aba9e622e6640956bc48b5a17662d215dc5dd9b02dc915dd590b51561e2b789f54c2bc1c6bf8af5653b19f07b8f527c6b8af6fcb993b1992dd6b06fcaf13b1920af564ab5fce308b3cc1ec9b9ee0f735e37e909592bc2dc565975fcb79ce13e3326b4b88b75bc484af0e3564d304aa266645ac324953dc66438d7f0952bd590bf9462feac9a22a61ceac8b70f75ad216348d05b8cf97f564146428b33241ee564e330599038d7732480438d9107bb5a136c8823d9f38dc151c37ed6ab2368a3879ab22b22a6156a3b3e4796f0c90a306d3dd471471bf39d592bc1f65dcf714654c3045d07bb3e28ebf85d5644696e68ada6a86485b87aaa61eaa389091a3ccd51c26282ad7f15e07b3dc0e31762bc7b3bd7b095594c10c127c2545acd72dc32c2ac27c479a628e579ea0a9859a8e4489b3c4c702254716e789ae0ab17b51caf38c24c4ec9b0d31824dc6493e26e1ae6495e7b9aa1ea17f2dc558af3c4304e30891ee1663dd730519122e4649ea04491e5a8ab192719aa8b806d224d52d45b8ab0d129461c6cca386ab0e66c24d7b6bc354d994737ebb82f6c3b5e30ecc8d365caf064b362e6599e22e65a8a393616d2bcc9354594b70f513628e479561362d4558638c496523ca53457f0c5aca5c4a98578b8b16bb8d98b8b165dc294cb72c2bc528c916e2ee51cab5ec34c6a9c55ad6f19f15635c2d6cf862d9f2ee5d99734c35c5acd314ab7866ccb96a2ad7f27c32c578c113e2ee3d4b99662e6529de7982ac951610c71de4a85188138c7b05191a6885782dca714227c579a644834438c95624344d6aea3124ecb58468d69021464aaeeb08578ab354b3384cd)))
(br 153
(k 9 16 0x6257f19a27663d5717f0cd1ae5fad60e347455c4f8b0a1a474c90669de618718bf3b43c40cd434468cb94a649de19276ad62ea28e2e263d57474e73043b44758f1860b70a13b4c7a2ec485fc2ad8f17e76837e7697e3245593e37e5fc5fcbf1de3851d0bfae63b43b4bf30d6b16f0b5b2e558649de2ead7aa665839c66daf0b9b5ea3855ad6578b895731215b1666198b5ac45c9db5e5f9af38e65c66c7db76a38972a659cb585b98d32e2d62d6dd8ba9965785ece764d731c716632cc59c630a4a839ddb2e468851b2e35a6656d1c706b4ab32d973a6b998d5d5890b70e339c638cb55d8f0ab8bf27c559171ce51cb98484335bb0bf44d6b30c5ad615bc1562aed98c32e61dac4876b363365cd8f45c44c559210b99967b8b996e19a44cc30b99563764f84f9bf30c3c47696e5fad60718ed2fdad0fb1712fd674ec156898f10bd96626cc70b73dc2d45acf135c16d2acd9af60a335a12128c4491e5587b05191e35c578decd93b38c3dc0f67b96d2dc66c5b4ccb5a5c5753ed475fcd50bb0d135c1ee9b967354304c503dcb92ce6a83699230428e564d72ce5a8c55b431e5bcbb16b09f30454ccd9366b85d8af59c2ec1824d8a5324ef1560d52d465cd7868b16559966682d45fcab32c738cd85bafe16ab59ae3bd1d0668cb62c5d5af04095913e25ccb2eacb865afe057996dd8659eab3825c60992614ef3b4f3)
(br 155
(k 8 14 0x6481765ec2ad5331263ce10c79a69d99a39cb7030c73a76b883853b6244ed8f55c2ee33593066b1e6b463d891892dc31eae9cebd8cf8cfb121eec798d4ec6b438c62aba276c6aa618935e37630a6b48693e1da1cead91e372c6b3ea985b8cf98b09f5ed8f0d7af6578dfb262fd775d458c1ad8f3165c463cb1b121761ad6e4ab0bf176c59935dc6182ed8d06197e7686b41ac5dae25f99a0da2bce34ed7f02fc26d8f62ce717f17117f33591316634334aeb1263d3b55cd516307693ebb96f18963c5bc6fd8f36ac98c48c486d4cd5d4dd867d7563d532ec1a6ce89084f8c49eeae98d35431ec48cbb3a6c48d31e625bf06ab1e654c493e13e63c7798954c2dd7733414e2dc3349f34c334ab04d99a59cbb3b58b0c5b1a3d4ae84782ed5333e5dc9f03058b2ec2eeb09667784f96e18f6fd7f3340d56746097629ced4ecf3)
(br 163
(br 121
(k 6 10 0x2ee2eab585d5975ec121234d517b574778ed0ab344b599316b0f72adbb08f4ecb33357f0b30cd6d4354624ab1de2543bc9b6b4cd0669de76af61deb5ae619908d1eace95d5ac1468d973354d7)
(k 9 18 0x70871aa63d47386b8628cd1a223ab99c219a7888f9dab597b17f4ec16a869f619d48432490aea1da38c2e6cd98933c3b43bc7899a618769cead84489f4ec0c938c1ad5cce3474628cd2ac3353b5842ea778b9a3a1611a67799a23a78834d7519a76ad6608b9831e519c665c2ad7b038d8f23cfb061dbf33e51ab65cc17311e7d8d7226c79532dd750e30ceb1eb993b0479ad3bac7a265ecab1130ab61c8f15e7199966c3e2c7ae633a644ccab6ba8c78434cc9ad5ecb9aea5bcfb6ec4ec54cbd95b0b75cd750cc85a9b54345b42e45aa1acd9ad5d5bb6242265ccab1130dbb3e1712bdbf56c19b61d1363c56d7b0e38d763d735d5930b0a262cc688698ed1712b6669ea19223a789ae1663366bb2e06193e31c664d76ec689970e29996ed6f3ec5d5735ac65c334e3066d7533cc484b8cd91e27d9f56c67cc496b44c66d7355c26c19339cab0f531c61b76156b581a2479ce08995e172324a316a738f526c23c4d986ad8112b98f64d9a23584d92a37ead8ad9b364ce72d64ec2545ece72d64ec6695614a618254c709539c5a9c23d4b30519e21ee23a78ad626c3c55b0519162b25c55b39cd71750ba9462ea5b9ce26c1cee5ab60e728d9b01e4b5146bd99b2ac63c6255b0da9561562cc519cebd839ca312116a674384cd121474ab66c8f07c5bb0d118225d8f0f8b3634a6b4ccae6675211ea55848459af666ce72b6578ac8b70b32b2334af4ece30b52ba2ba6746d1e2085664d68665bb2c226c71b2216e3325856b2e67ba3a16e5ec6087196a1c65ccf7226b68dd8c7a1a19f665ad06b4856656d5d4fb5fcd50b532e1823242d4cf38c2cc5b4d709708e96a678bd95e7184496d1c67d9aa3143545a82266a9a61a625c608c73249b0d506a96a6786798218e3048f17f2bce306aaea0cf5d4e365ced01b5ad05a9a62dced44c16e2bd131c635cd53d51b))
(k 9 16 0x31ac89671673b459c2ba5f9da60816e5f99e19e2ba609da38433c4f9653bc594649c66682cc7d8474bb9da5f8688ed3bcc15ac39c2fc38cc91c25b833c779821925fce133425c708cf17e35a608cd2d419a7098a3d56105a8c13b411a2ce8e8b53242b228cc13b4e30ed1de67a360648a13d4688bb84f9a6b099a1de39d7f0c69ea19d33ced185077b7e634f534c15e33cb3335673cc2ac4b8c69ce2ec19a7a873b3e33e788ab9bb3b418678b22564738615bb06b564ed073ab2d6b7e2ed7f0cf8cfabab59ee5f83c4af1a61a661ccf18d19a37e236498bf99a634f10dfafe768f72fd6715d18633ccf8c58c597eab86699f6241ce5787697e1925649f5fd5b04a85594639d7f0acafe1595fcb723c59ccf0b706b09525d7f2bc1b41b59f09314a358b092e23a5b8bbaba5f8c78ae91d11d2fc2358d2dd890438b72fccf85f99e5fd1b0c918d2d428cb719a3765f8c796717e33463d5d62d5738c31e67d6b030cbf15939dbf16756c23a5b9c6bf8b382fd9f5ad5d3ecd5))))))
(br 173
(br 106
(br 163
(k 8 13 0xb597f6c4655b15ac1a6b5b3e18638d776446456d2422e21caca91e2bcaf88d97f6fc56593644908579212e21c6648f11ca66af615316d28cbdb0e0e55eccd19133ec9b1215e1915ac4e96d28c5b4274a367c38ccd0e310d2da6f5590f13357b242cc82cce716d2d4664ed0cf38c7885fc31cf51c6b8871aee5cd130ce9c6908654b53120de5cd713322e2166cc9e211e6999aab8cc8719bb33ebf8166738fb44d89242ae867d710ed19722db11716740d16957164c4848696d2e2c884359362467c5ed932dacc8cc9890b51e209b5ec3364db3273b760e730e5b49f0772bc39473936cb84387d98613615e519ce688f56fc0b3664f115734c7a8b533466cc9873837b36bf867ca31a62945986995e478cfabe09923c224931a62945c8af1772cc2cce70b925ccf38d75)
(br 157
(k 8 14 0x39d7f0e767c5accf08f13e16a67aae2d66644b876afe19916a769860f130d57157624078b22bb89ab12ab83b5352e26643b4e52bab582749f1da39d7f67cbf05f97f1711876656b1ac5fcb58275713325f98619e1ca5f8f162433eb5aba66876866461c871331b16f466b32c399f30cae97eb583b57155c1661da664b19571925f9861da4bafe2ba1993d47897ec48ab89c9da1a61865f85faae1a65985fabab599eb38c28c984cc4f8af30c6783b4cc97ecfb0eb58cf8bf5fd59)
(k 9 18 0x43424ced07299a326376bb9da61867d9b31219b6eced39c5c4868c2ab2312ae8c88775bb11ed884ab1276aa655c45c5d425d175c42ea7683957545d8915919a0e75fce35dc6443599917519ac4ad631208767c8f33219f6eccb8cf9ea4f86459f5bd5350c38c54cac99e2b216a71aee17319b67d592ee7386455957c5d55d15719e574788d317eb582fd5f1990b338c19966d9f39c664665930e72755f5642ce688e48b9b82186332679a278ad6b685ad0d33239c196cf85759f66c38c6195d5dc30c665915acbf0e52f60b5225b92ba64428cbdb32ba85ecb6aea2f6d28b6b222a65fcb5b2aac8618b68665752da6197e54c6442d4e53325d4ae99eb39da9c85c59f1755cc11e7687697ec485656d2ce1ce12627cccb261ce3d83b5895b465aea5fd5f0ccabe6542e24b88988997e1322d57519959d893b45d4cc9953251703b49c91e332674c49960d130aacb261da1673b4bf5fd5f30c59c624768c916d39c325995d55307a93e1ae478bb0d716630e30ecc99f2fc67cca96a358768bf0b5394334f511a16a27c2fc5a9ae32c599e2c48b38cd05197e1965781b4bf1124f9da0bf3b4b50bf1da17e4e8ccada334344c713e788e130c57c64caf17eb9ad69982d6ab867d6b16b30d6f6445ad850c8a2e186b595f5fc6e419f26c23ca339c61b36076b0a30a6798613e7a867ae6b58c296d54d9306c57f45c44d9362461412e1da61abe32225ce75fc5dd6d0e719130d9d0c89da6745dd6d6242fc39d7f5741e261cb51a63ec4eb0a6186bb3e057b0e30ecf986cb827c6bb3e7a8c3913624ae87689f33e33eae85bcc30c367cae9165fad619119e67ca3022d6b2eecf8b6b221da6197eab867c2bccb986b5857ccb33c5b5530af1462cce764dbf07695d5fc08d2fca317f17e2cc8f15e738c48ab8d299f19f55c5b5dccf0bd91ea98bd8518af66d931392f667d5f38d35)))
(br 141
(k 8 12 0x5655f2ee33c16a2ce69abe177564cf0d35aced0c49962b2618ac97e13ab297d1752944c9ca16a3045093e2bcd33b48bad60509a6b58cd078b0a3442ae71868b121c6c3a2e5a8c497d1a5166b59ca67a7a0ccab21bb27c9514676aa618e10e648312dd8c934c3b4f527c6bc31c64afe8ba860f507a93e669a627a13d5f5751f615e394f10e534cc311d1ea15d3949e9866b8af9c61a22cc1ec55cd323a07b33414668975474475772d42d4e538c1c652872b2a2ee3351d27a11d38d7d0719421a28e8e5624f133c08f3949f02d4890a14f48f33c33caf03d99a6384d9920b531c28c6244748f1465a89733c5ecaf38c38c16a479422ae4b89e8ba96a63826ca90c32245a8c127a4f82d5752bcd33b547)
(br 156
(k 9 14 0xb58c508f26a2ce4686993209727559394788af85ad3d159594469ca5a866d6d3145c9ea08d3d4d30f538c2b24d4e30f55b4b50d126a3044d4b596a1855ad3d3c43141a6b595227a5a834cb5564e533c1650ab9468693538c7a99e19623c5f88699e15f33c30d6b4f4e529457416aac819e5296aaf831c6196a2cc30a5a88d33c33ca55ad3d18a708345590acb2a624c8866d893225f8bf99b4f4b50a30b508128c5fc8d5642ea5a899394714b9434e70cf0639ce548738cf2bc33cbb0b50aeb125d4e72e433c55d6b0cf38cbf0bf19132a2fc8934c2945f98a13d0af21c244438448e359c2453d33cb505c93e13a2e4c32fccb1891a62fc2ce5f98616a6584393638d8908d17b16a6189f2fd5f0bf4ec2feaf9ce0b90c74f4e70ba8e32d4d3078986658c50a51c62ce5a99e2ce1a44f8679ce574314c32fd9b0caab218e4aaa647862419663b32af96b0d31ce18e9a8ca96a1b559069b2e38d6719b15724c39d3b15733c664b39592346fc45865abe4f89d8df93e33267ad65f8ac8e08bda1a382b395d62439d994f4c10cf18a19619b32c1ecbb9c66796a2d64ec2bac48548235993156b0cfaaebb99e5f95303a98e15938c38d7530431c9b0ba97f66cbb9721722a44e97e2d4e728ced)
(br 161
(k 8 11 0x2a612223a5a8ba8f655c3359928c38c3850d0e333433e51857aea11f28c5799a7883050d51c4355338c6285999a778ba84f99a7a99204198e5185783d9172a6639c62b262418ea9aea136b8854cb5224d32d631ca997110e698ef08718e3bce330431223d170d327ccb3b428e5646996a2de16a2546253d2b2638bb3b4434254645772a610eb8aea1deac9921c243412a434af344648434d12b221a274c95fc324644cd9925657f4749e96a1c62a46497f3b4a313d0779713b5752b22ea5c45653d13d3b4b5304e7)
(k 9 15 0x23a4f427ccd0bf1924d44ed7d0cd51c9e99e1e228e4f4cf0529869d85faee09f1666689d9362fcc93bc4ec4f42945c53b3342fa9e96a0469162a4cd14a2d49ea8e14a9a99e7183129e89e989254324bf2e28e82fd7d2ca624cfa6a7384f4e713d0e727aa398e1122d4bf19f2ea13d34d4727c13e668e7043a8e9e9862e63123bd3d0b1a7a718bf1894d4cf04f4cd2fc6385f9c628e17e9e99e8b8898498e34d4baaee0b55f467d771675c467d794eced0c90d318a2fccf17319728e4f4d30999925f99a2b216a8e8de86193e594cd0cf4f42fc5a973324f104ecb396a4f42d4a11926784f49f0b50c2a6a4f49f18e4784f93d3bcd306793b16a16a699121a616a9a8cd2ba4cc9f2fced5ac6245f85fabe3842ea57c9f3243d46093e324b98608a52fc3d82fc2fd9927cc297321c1825f8b5624ed1c2b58728708649daba8c28768769ca5f8224bf1a2668324ef2fe35c294bf5cd6b30c13e768c30ef0f527cc91756255305a99e31276838a16739438cb555ca50f1189332294f502a4bf55c5a9cabe99e3842fa5d4cf3b59b17d0b5332768768728b50bf62d7d55d170f116a16a244ab9ca1e21573c47296a678264e521c3951709d19e3d46693e033cbf55ce52943c45a9a50ab9caba9c10b5614ae9da189274528a13856b4f41893b466c61b228b82d472a7a7884e98a16a7698618648410e698e54f49f22e0329824f8c32fc4f4a51c22b264ad61464842e6ab9894f41573c4b515739455ced2fccf4d4cb)))))
(br 187
(br 96
(k 9 16 0x8f91316b5cc39cfb07b3bc8914e2bc558ae975474324abaf62365a9c61e63c4c504f9e63c43ccef4dc2c21532e65595738d4743434c5845ed751ee7d97f07dac28986791b2f62bce30ce95648433d6b5cc2ac3599307b0cd16ebdaba559c60cd2ba719752ec57c739f63c427c669e69b8788e71c6ab9aa089186dd8bd91b38c6c471a265cc564898cd17662c1ed7b4dc658bf3b41c65b8d1aae2aebf96b17b14655ccf38c9b8718c5aae5f89b9e62ae362448d6af67682fc418b90bb1f59f3bccd1971e61f66a8578ae97e29c354fb17b3bd613dc2d63cd9f0f728c46c7983bd1b3243bd6b5ec33c354bf58c17ed89dab3a762b2b8b261592cdad2da1ee2bcd119303d8c9b3a5993a908b697f38c15e689895d415e2ae4f9e61561bce301ecb32e638c27cbb324529de668334f31de6287182ea484af38c12a789a65b82b25597f38c7d9aa06599734c9f0b52bcf30951755fc4842d57506b28e5657b2bc51d6f39d1d0b299a654b98908cd0ef5d45b84395e718156579c613e7d9aa86858c2eccd196b98334cb07714e2e265aeacb85ecac95e19a778368a90af5c421cef5d4e33b54305a87197e3dccf0acb5a16616e5f9a222628c47cd112a0d15b45b97e4e8cfa1a07b9562fd0d0ab564e3069ace1c6ba85b97e3cc5d4369eeae9aa2ba628ae9670a318e2d4ae97d35a33e1c6638b55d48709d0da2fab38b3aba5e4ba85a86d6b4314a92fc29d593b5390ef32e44c3bd730768368b53c4cf13b354bf0bb16338cc593b3261aab5afe0b52b2718899aa1c60b69c6c49aa5f8518913dc2765f82fce4afa5a8354bf2264e9ce18a778d68bca7632cac9da9c89097f3165cc778cb55d35)
(br 103
(br 156
(k 9 14 0xc597319644c4ec6597e2263e9730895b4b313532c1e2658b68b6ace599a20da0792d42cca31f4e306d0f75ac3dcb391a5f8b38bf16b4ec5982e4f72dc2ac5f8b71ad28ce3574d50ef13523426a7885f9deb695d3142646285487196a294152719323e85a9592264686297b57418b2345a96e32cbf15d55ce50b3b1e0a116a3685f9a2b58628a106d2e53509a8bd96e5f862cb76b45ad1305b97e31a5aace0a13bc4d45b4d1354a323435e3c46b4b507bb5e244d16347d3d40892646985b96a16a5385a97e08116714e5296a2fccb0cb55ce51720e32d41965ab5e1c6b68899ce2ce16a7185a96e5f81e4b5093172449a633eab9aa8687a8d799738c3be3bc38d9723e32ca36443c432c891ea1e22e4549c614e6986289d87b29c2dce30f5112152719460e09ea38c8108135a449965aace37614e47c890658e32d56719d5cd5913b0e50972d412e9d9732a4b707aaf616a152a0a76518ae97b55c47cb998b0a959d6b1671860b5204a508914a6a8b90b5264cb2fced)
(k 9 16 0xcd99332e47c44cb9864d131bb5ccb758447d7b0ba9c60f11568fb761c60cd38ca768c2ea5ece365c3268f871b461c6cb96619b16a64ce30cd16ab0a268d8bd8d79c65cd570f50d50d533420cb716d2ad1f1575cc77ad60bf59c2cec7869ad617b3161c6ae97e0e570c324394bf5ec2d4d8ac6b396e1aa16a354e328d610d198b18b18b68cb72fc62ca31deab865cb51aa0b30ce4985b1923d94e10a579c6d7816a7194ed1828dad3765858b0a765ccd46d3b0d18d35acb9834c5a8bd98d3bd6705aace41835e41ace59a76798cb071a7615d1ca6682cccd2345a866a3a0b5234669eab082d4729561c6bd98b5d43342fc20ccd39476ad607d3b42ea2ea64cb58bab12409da5a81c4ed0ed5d4a518d05aacebe8ba9da14a2d4bf3941525aa3a658ba82fa28d7506bc7b2d56138c4299a0e3042992b0973334ef0518519c6615750b519615230a5a8e21632be71aea8985a83e8895d4cd3b42c25cccd0cd38ce546c3245a8ba829c41af632d673b42843d4b09665cccd3cc2bad781567a8e72cd130379731a659ace1713b4ae8bd9570cd28c59c6696a2acb347c1852d51316632e5182cc6346d2d45599a2f6b39c61ee3c43b4a302ac893b4b691d2d43b45b92e658768cb18b4ec335610e30cd1c65eced16eba83dd5d0b987baba368e53349d8ae96e1865745759f2eab3ad65f9aaa08cb8bf2ba31a2d56d0ef13b0cb15f62d912fc90aae1931a68986fcaeb165f8acae62e6cb8b9aae18b2425a85ecbf28ce335535))
(br 89
(k 9 17 0x2fe71992276688ba8468c93344e8a50af23a5a8c53840ab10e719de3d4071af64ed0d324e718a3949903947798634c62932385390ef1922643bca50c92ac5ac6493e0a5434504e518a14a9c8275594d41564f941334e132c2b228e7a93b1a22763bce332444c51d592ce728638af16110a7783d4c927c5599a8d82fc294cd47419a7a91d34c29458cae97b09d8fe2fd0d0379462fc429753d4c938c72811a3c8b7ab22c24a8ab93b2fc234cd394c31591ad5d44e8c508713a564584953945744e97518a8e85ccab2ea15634c25455a822f69b93b584cd3844ec12a6493e21ab78bf13a0932fcac9ca7396e13a1de3bca1959146b0973324788ab13b3169b99a03d99a6bc3357f2deb096a16a137584cd31450ce70bf8668124cd2ac334c550c9c93b13b4dc7f3440b50a1956668971fcd10b08d690a61ccd0cd5d4519927a9e60de2cec289a9473ec394788f34dc2ac9b8669373cc7dac21375ec51d93276738559ea0e75fce311f31a4e4a3ae61c6c79130b5334334c70e716ebd84ba42a185bace175286bd8bd9761cec5a6e0c6ace578c68c696e5ecbf4ec1b158d7f2769a819d5bd432ac9da8ed78c497f2d62f6ba8718b518e16e788a39bf2b27988995939d4317e2b25ac71a720bf3c5670acad62fd355b427657815e4391a15e4c96a1321124a8b518d3346353b28e4f82dc9dad65f851cf54842bc5f89931cd306197e2ba2ba4f8bf0e3644326c88e08fa5746d16f5c40ae97ebd8f22e4e533414a3945c85f912254cd30a5b437e63c8f8e317ebdaba19ac6aea2c239c51cf516b6145f870aba8985b83c57b47c638ae97b2bc28c5ecb717b5acbf59d4109706591b31c4b93b6bc32d1f09f11b47cd309dafe7388fae638c1865cc394cd5acc58c88e34ecbf55cd5)
(br 68
(br 106
(k 9 15 0x5b8e7504bb12e176558738ac96e4883224e96e0be2dc9f28c2ba5b9a62d63dc4b8b709f5fcba9862ba274c709babe11339c7f11307997614673a6e4f8518c309f2ec69828e9d93e17c25cb739cfb0bb15630c3dcb709f16e7da3e5c828e4893b3ec2ec1dcb750c2ec5b85d9ee8f9a20fe638b693e2dcae8ae9da558788e51da5a8768f72b24b8ae9a631a2ea2dc5d55f3b45ecb58b74743b45ed1d59c64cab8528b75d43b5670d3335710b70ab3dc334ba9daaea8219709f5bc3f91f2ac7b84f92e2ea2e6d68f71a25b86999aa1827d7f16b09f5fd130c993e2be5bab235e15d57d7f3dd3532c25c2ecb70e712e2864dcb70ab0e728c658b714325d750b755c1752ac58cb52dc7b8898f716e2b25d89b94673afe3f839c3f8971265a8cb1592ec17f6356313b2361fc870bb12e9b95713713544cb52dd5f38c5747b8e30e355c574ed0b39715ec55d5d2c6ba859c334768b7254c317316730d850c69eeaead60ae9ee3956b15d58c52858cab15d5aced0ed1463621b15ac6b196618b5926b38ac8559da718b995d15d32cb74e4316c69b12c63225ecb99634e432d5707896eb5a6a0c319c2f6719461465ba6e26a2bac5871871b22ab8ae95f15d62d6106b58d4d42dd6313555d7f0c5a722ae518c88438c315628d396ec62d9d0b714630c55afe7687d86b2fe1eec587d9615756b4ecbf)
(k 8 15 0x1ce2fe30cd11ea0539132369c8ac95d32cc33946685787198e2fc10e6685598e5182d4e304396a2bc639a61422ce538a0a2661a360dc861ae221c61b1ac296aba8d893e67416a0e5564af2ac6388f85595e4385093ea18ab9914d41565c865c871350e55d4ab2ce1025185796730c30cbf2d44fa72659da1da3342b272876975504504cd1594d4cb3842864dc5f8e3434564ab84eac270825416a254e35d42ea2fc950e72d56117512a789a20d1254e14743c45f8709a6668f50e315712a36228651d75272236b396a698698f53343baba85a8b21752d5712ba4e49a9961a638c34d391752726597e7696e0af2e42dcd109f0bb4dc57857906668909752ce53834ccd16a34416ab5a824e4cb0a198e33450cba9a28e850c4fade11b29caf05598e708b90a730c26eba99a0ce99aa18668335ad50d751674e4cb3b4f3))
(br 82
(k 9 17 0x669850ed2ce334e50e51c212e2d438c5fb1a30a204a33b42047299aba8728f51ee3bd3505f9863847181026184396e5cced1ea1de719961969a9470e34ed5706394634428c5d4519921de668af0a3214e31592ea15e768e565c29cd10ed3d4719561da8b87d93e65853832ccd38432ce5034575474869c61ea38ced2dd430a395f1de6481ea38d75071aeaa099676816a504ed32ce50b7186688718a316e1de65829ce31de2e8619a21c64299a8d829c474ef26e688629da14226e688b99de668558d116a659e60bf1f6b59570fb51c6345cd6b28e2fe51cfb0bf2fe65865aae5b85cc57d7f32cab8b9a8e3ed932ce3342bc3dc5f8a315e2dcc99574d4e30658fb2dc2dc5bcc764c5d42bd5938c5cc7199a1ea16e688e33dd431851ea09115e4a9c630c1c65b9720ee3ec719a20ab5fc2ac912fd370c30af0af59ce319a3dc27cfb0dd9c61e959c6f44d4c2b1ac883b59158c6359f5fc55d890518c323a316c692255d6b2fd3b0769863dc1ca2bd8f05baeaaf9c61c6c28bd84b8438a35d4ed0f71756151d0e56341e4cd32c38cb387299a4ec4ec165752dc614df93b19a2f6b3ad65f82bce30fb0f72be71b1a2fc6942fd911855d41725f8489c6c69da3628e8578186b58f25f99a4aa826a87a84dc55ce33442ac2d47d32c38c2acf72e4344468559c63c49535431472b3a05c986728e15f429c38c1ac659ee226394b53550d055d7d10d2dce505b9c66f4322af8f769457ce50e555c1ee5b8c58f74ec2747a9af59c7885b9c6c69aa5f8658e30c50af38c15e5a996ac86a8644e52dc28cab8b738c38cc88c896e65853ab25f81766a8a32fc2dc2d45f9aa7185c9860c69025a8bf0ea9892d4e532d670394cb2fc7a865865af60bf32dd538d753b539)
(k 9 19 0x2d4a307a95614631628ce32ec9d9923841c6648d31a23843444aaea0648d15fce32e68683e9ea394394c50484c91a22acd117f3249d92a7182766483e9a271a1a095344e50951ca5c87098a3d561069a76394bf2dc2dc2fd8b55c2262ae539ca344394e71c20c728c146b998a2fced0bf9c6142314689761c6c5859ce34ec5f96e9c872863559192a1850c7a99218a708c5855ac616aa99daba82fced30c384a187698617e62ca196eab83449d16a3145b8b386518a1865f87a93a17321c5f96a7681fce5385390cb9732ae28c5f9da384648b98bf30d3532c15e538699733bc48468859c9091a274699762ea639ea1a2282769960cb3b4b5068a862863dccb2768e9e60e31de648a38b716a192698cb3d4504226a0857859c871469c96a6585d4c734c38c9d87aa8e649da0244d34e4a39da6282e4c316a0fb30cc504e986658c287716765c719da728254a3aea59c50c9cab268a3613926a6584e4cb46c2ed3711b3ec1923dc2ad5932c8d8fb50c50c9bb160b9163584fb08f9f668847c871533dccb0c29733ec952dc1635fccb91f1463dccb06595646d433163169b831ea193e7db260ab9965b87dac65f8a0876876a722dc518504b731c3b4acb1a658fb1413165f82dcfb3162fd3759c0c51a358413a9c98d62cb718d2c6bf9572fca187b8bf3ed3b0b704a96e5d8a319655c39c5b8ac8b69463dcab1634d49b8b3a76bf8244c582dc952ac146689760b69466896abf8de09131a5d86883f83fb963565598b2762ce8d92a55cb70a096e095635750c93dcab97226a1ac2e96aaf82646b0b51b416e4ed6709518f3dd8d0cdb1a46d592442ecc5a4257824462c8e8fb254b70369463ec18cb724cbf38cd5))))))
(br 194
(br 103
(k 9 15 0xe335472816a5742d513322b59960a12d40f65a9720b590e3899622638c2d45199652aea1522ce5ecb53cc2ea16ab399614a2e464cb39752d5131532be718294791122be5a97e6a9da15229459cb985c8d71c6a987b9675ecd54742945eced0d72d41dac498f17b294d998f3947687696aaf8694ed0769325a8778ed294728ba8244a5394428b28b29e2362768bdb125aa82b599636231632d930c11b13125aace1412d56b16721429ca53cc39466cb50699521ca5a85f94a3b56b46d3d17b0beaf68d8ac8b08c108daf66a97e28c0bf5ecb1a3628d8938c0bf5ec62a36778f30d513d3956b0ef10d18a17e728b558434c5f869aba2ba30d6b1666a8508d30f56345a9e6b3a760ef64cb9844c27ca99de2266198221a1866345a9da6587b8bf061a26769aa31ab9ad61975ad894d41c663c2e4488ba31eb39aa17e6280bf29438c5a932369ca07296b2fc6d3157d0d696516562cb5159376cd85ab1e0d99ce5a8c5b1e0c8bce5a97b66c16ab28d8b1e42ac60e096acd98f18f336b194a08a1c2698e514ab5a7a0b90b59632fca535419b1a66aac61aa1aa5aace16315634cd50b53055338c7782244c8c9ae6336bd9aa7382dc5296b1fc39c6bca50a529d7b07b2d608929ca50d51e4b50b307b166104449562fa5a8a7264e543539)
(br 75
(k 9 15 0x4f44753345cb188e98d11d1c22c676a7a1da618225412d4c79da3142acf50d14753357c0a516aa09daa983261daccb36998d9ace1ee56490ac602cdd1635590fb59c0fe6343b5332dc4f97e9d8c689dabe64c276afac6574c799b4dc5b99638caf8a9b261dab998d1d1362b3843553064c9b1c6a998b3b418e38dcf2be64d8f4dc6cccd873b1e16e1dac982aced32d5f0b3b1e4dd5318f076996afa1a99aea6a832cafb1658c0e36acd502dce14745a8e5505531530e32ce6a83d4cb57d330c99632dc5182fd8d5fc24c1222758d167574b717f326275593553b5840629c24e816e63d75574d507093ac681aec79aa38c77a1aa982dc7f09d0c34f4b50e51c2628a98aeace58cd545c05996e4e9c22c60b7434bface2cec68cfaba6aa7606bb1e2755327658c0fe728898a32d46aafe73a720ba9daaf8ba9ca3262fca99aa0b51aa8ba721869e82fce51da15d354769c62ce778618ed5fd3b46c31e8e82eac7a6e7681d44a8a55d4ef17f1663bd3b13d1210e11ae9e8d5a6e0d56353b5fcc586cd3d09d1592429a85aa7ac7996b18a984f47f31a272a9b1eb9899853b36276276cf854dab2664ecc5b1e1ea3b4b723c2365a98b0b54ec908768d74ccaf0ed1c2474ef59cf3)
(br 89
(k 8 15 0x3944d4c796107291e6cd3958c999ce1bf27431a4eb1e5748e81bcd71c20c75fc5a9ce9e85a86cc538bd9b36bcb54f42d47a8d550416a9eb1eb385a86fcb558c15958cc793a6aa6e7981c2ae8f362c8d865879b1e2fc9997f5cc5cc39d335bc2740a7274b53cc7a91d1aab1a2e1ca30cb99891de385350d50d50c36fd99272c686185b9ca3120b72fce51132ce789aa9993a1caae8394609861865b8729aa868688b39aa8e83c470a3a0e135cb50e10c316e559ca1ca69a7a09d27a1325d56f3947987289d3842665749d08993ac69aa1e21671964e8d53851d5056b0990d51371ce3bce52743550d09b8fb1cebf94609314a0c35fd5935462c30d7f2665b877ad65f82ace51e63053d05b8ef30c4e4e10b53cc474474bf18d574d559d3b)
(br 96
(k 9 17 0xae83dd5d57c2ad0d10d54cd507895d354c30c7aba7997d16719f16a5ecae8b3857cbf2bab59ee6a8579863cc7785a95939d3b0d30738bf2765644ed673557f1373cc2fd6b0c715f1e630cb52a65ed75196768de8af878ad6cc82ac5f89d17f2d42e47b1ece32d42e44d95622e57cbf5d4d50b55ac2d4438ab0b510eba8ba93e13e5f996768788558cb16a2ea5f9da628b5afa1da1562becd93b31e2be15f38c2ecbf39c57cfb0e32ad753542fc2fce71f616e71ac21ae59cf302446b3dc3b4cb0f135d6b47438c156659da0b55d41365b9ee15657ce315f3ec5d4bf07b9732fc6bad66aa1a9982ba31c9984496a15639c91274382ae8ba1892d663d5d026c7b275c11b41ee59d3b0ab1c6a98489335ad0d35462a7227239c2c69c9893543bc16ad8857db12fc6b5a55fc2e608f2d51332c7786997eb59da032d135aced05acbf2de2deb98ccaf64e9aace87385a9e609c9892d4d72757d0e3076a765acbf06aad67ba1a9a816f35c3441326bdb135d650af6244dc9f3cc2de57c362b59753123a9ae618af9c65a8a50f117313a2ac699e638d1d11b31216aba85fad622e03aafed28b52bab58aeb1e5bc6c4b785aaeaaf82acc758ccb15f38ced0b796a2c69c8ed39d3d)
(k 9 16 0x1e230c27a2eaa099611e2b28682dcbf2b24e93d2a62beba82dccb1562665f84e913272cc857c3c8af9672fccb5056b0bf0b3a7217e9dafa2d69ea36619ca13d39409e96a38830cb50b56254115927a2fc995accb0b58639562be0f69e9532d4cb26e0c309f57c44d5332c5180f217e1ec712d4cb2dd415d4ed0c705953d2ac2ad412720b795657c4fa7aba876942658c50c714127216b3ed3d1752d6559965b9c227a3444f51d09e98e13d3125a996769e60cb22c0bf30d6b2dc645931590fb17e30d6b674c48559961865f8c6ae6b58b399f15f6657f0bf2bec48fb4cc0f36458d4dc63cb983c5911c2b5a7209118d3942d6c69ee5f8b518d3ed3b0bf0f72247082fd6b1e4c8a8204496e2be564b532c2bc2d4b738c788bd8645c5362a983d9865fc21c2ac95624156639e69b83264d98e05acaf64caf95665816abaa2628c4a96e2be7185aacea0832c6257f16716ea0abe2e6186b385b9bf5056b26e5f85782662257f30ccf97e9d9da07d8bf3dd6b33e59c2ac788a317e1e263aea18e2dc7b89b0bfabe061b325d5672e6b597e17317557cab38c59c7b9f6998bf9670cc97e7b8e30c32fe7da768e8718fb0619562dcbf0bf27c34a9993b1337245658d0dfa6a17e9db32af8b987b9860bb2fc384a34ed9b18d63c17e7b85cccb1bf0c359cbf4cc30c3dcfb2ce9dad62c654c3dc7d83ddbf2ce5fad61363945ccfb63c2ac578b738d39434d5)))))
(br 201
(br 82
(br 121
(k 7 11 0x1471874ed7f0679061a255a7a5999727458d3d13513d33cb51632ae4f4970f70cf59c9ea7211e335972bdbf2a65bc830af25c4fa6665827a678af0bd99ea396615e2726793d32d7304e9ea1651c25aa7a13d33c4f4cb3b4a707a9062ac4d8d112e5cc9e9de0ab2dc30c54ccd18e18e7091e11e6a86385bcc31666a93e1364f44f4d13bd37)
(br 106
(k 9 17 0x26c5bd733b42e6af9ee6596a4dc5ac1ec2e63d9361ee68abe1415ac51a3e7d96e1431f647c57ccb2dc9702d47757c2fe9991326e2e67b8345331ee3d48f0f551c236344cb2e64dc57cfb5bcb72ac32c4d8af9f64f82e65b99659865c2ad7318b1595cc2acd157ccb166578598b985a85c4892accb3b41228e9a216a2ac67cacabe2ea57cf10ab2e6a39360892be06b244d12ac32c9738427464889890b1a558b89da7a8af9f66385988904bb2e4dced07891e26e4f91f26c68825d1f0cb1e257ae623a7d84a85bc3ed756ec26e66b2e4f84a8cd2e65b868859ae6579ca1415ac32c8fabe15f3ec9f0cb2bcf730c51c2ac5a9472dc2ac32c9704298221a234910911e459cac93725c5640be4d9ee44cb52dd5f0b98acafe5c4ba9561264dc21cc58acb1e3d4345372ad5f09b95646cb72bce30a30c51a27882d5872cc898af99613532c688a30e52cc51c51cd118a78ae61ea34426a6598f28eb986591e4b8ac89c854d3965c5c47ba826584689111223d132ac5ecb39531671132d4518cd50455d350b551c51c66c3351b5048d051aa651cab38ccf)
(k 9 15 0x9d9f614734410e65abe286609c63dc19a304ef1962be2ac50c8da8e71992137272478a08b58b596a9e9330b396eab85391f09527d1b0af21a47c4f95f33a2be9ea72728f705586498219668ad62e6ab9de619892ce334c13160b2aae9e94132c304ef0a38d794157ccd1de14738d3d46c304f709e9967a82e62827199a8d8b393b55cf10a316531a5f454d0d2d4788f713d11a7aa7218d5d415f2d5410b55ad3d0bda8e2d438d410559735eccc8974f51b0718b34f40b520c31647abe9e996335570b516729cbe8538ab4f42ad9928227aaba727299e11f13e8d8b397327a9c859d3908d8b3a7243a3e16a1568da2628ccf09cae66284f91b08f33c182224a71365b99a09e982559de0a72d4b98a319a08933cab12e638264af8a0a726385a90d2be10e9c9820b551cab8c4a72272a099e18e19e16a47a722dc4e4c154ce3033d9b063aea4f55f25c2dcb998f0c30b75049c8434b74f45c48757c282ab8619415ac50472aea09e9021c58917d5053933cb505ec6393d5d49989ea72af8678b9a662e2a08cc9ea2f69ead62660eaae628c72aeaa083d9414f58f2ac5d42ac33cb528c50d590c13355332ced1890ab54c2e6728898cd1ca76a822b29a827c57ad60e5504cf4f4312af86593b55ca982827d8395412accb1a2b596e0ab16f2ea564cb54c9da8628254c32d5717b15654c34433541332ba85ba76a19460b74f41da28ce31a20a72ad3d33c2d65a8ab31c15f3ece50519da5593d32c5f4c54e4e1)))
(br 103
(br 157
(k 4 7 0x2d6634cb8f3334608f727abd8b08f50d34f557)
(br 156
(k 8 12 0x13d6cc38c898ccae6cd84f43d5132ac27a5a97332d8f1730b55ecc78d999b645570b9b1e1415d4c4832d3d21a31ec6ae6cd98b076832ced3d4acb36bdace0b9af69e8fbab20f76bccb1ae08f4f47a8b29c635d8b0b547c67c3d57b0f562d6757c6343b57502d4a33b5671671465e45657b4355307b8f5112cb99618a34465cf53bc1a23d4a362c38472a265583449aada0d1122b69aa394be8224cb3b4f10635132eab998b15965c6356710d1ca354b334c3d4728868e534d3d0f527a18f4f44f4b31572da688cf9893d5671c530e33e6589e95634d9715918f4f4635675cc1da634b6ace8f8b993d1c13d5132d56b)
(k 9 15 0x3048db3618278832cf51633b4ab085034cc14348d0c11722a4ed5ac55c34cf32360b5aae1da369a62acc13345ecab82a4ab05497d66cc7aae65848a3604795227c5bb6234d6b39459c55cb3b165cc46c5f557076b12b3879ab2cd85ccba996584ab98963c08f44cb3af60d29c6b09822b26ccab8abafa2aec497532d5f19132a624c59730d71893366597355c62c6c567594226e08e52ce69ad65a838c898599ad1c644cb71612e62ea719aa5588faf60ef19b47c3129eae6bdaae1de68cf3020deb47c59820d9735c34c8fb8e19b71d1306998216ac48d568c71d735ac226b785a91f0e535d611a21ca2ea5a8d74f4334bab2e16a5d46bd5f38cbda36a385ad3d16b3344f4c7ace6ec394cc95f62c4740fa559ea1566685a8e35ec3845f5715ac2d62d6be8fa15666816ccd234e55841021928e96b3c43825c4b5132be8fa2e4f50c48ba8e25c4b53b410e768ba8970912ac2ea4096b2c231e5ac768e2264b54f4e532c3242e4549da16d3d428c2e63d59b2d6196c4ace7682f632ced66ca396b4f4b5020d8b1752c2b59ae669e60b506b9caa385aad69e8b919227a8e89e82d5131c444c57ce316b2f6b9858cb52e22c65c4cc95244aea76838cbd9522e41b4a10810e32a43b4718da1c6638cb840b361c6d69712d5750a39c62cc5acd75843cc8506d10a7299a8d8598599122e45ad131c60cb0e238c5996a11a2d41665ab7a113335a52ea448991671ee6f46697534a5cae21da0f2669ca23a23a518911da11a66b326aa822e62e60d31de9e855b2e60ad60a988965c9e96a055b325b59727ab5879ae657ccb055b2e2d6b984696d31a5cd131c66a8b58594cb08d30457c719732d53d0b51aa32d2155d35)))
(br 96
(br 118
(k 8 13 0x10eba8bab3e19630d1314614e66a6e19a5b8af5bca191323e59cd305655326cc71672664d4cb1cedd832d6b28e13327c3bd7b13332ccd0a19564ecb5855af61355accb5645ad6704b99613332cab27639ca365c1427388995e0e72bd430c71a68f8a70d33bc2ae5ec77a8e4cccd09a9e657c3bc5b55f30ccb5cc10ea38565473bc5644395e1752f6a396e2e22ea55d131750ef50d5905590e2a651a727384e4e71260914e4b390e23615ebd95744c13621d332f610e9c8cb5d45eccd57ce305b8ab57c31c6246d21a332625570914e4ba9a609f2845d4af9c65a84f89baf6668c78625350ab1a64fad610e27d5f32d3d)
(k 9 16 0x23e2e8750cd13a6b8ab9a6788bd855aa663c21caf0bdb1e58d5f38c09b4749513b09d89b27c2e63d89f51ccd16154c9a9de0b0aa65accd0cd4cc1e2668f751c5a8a38f7474d715f11b03d99a77a8e7199209f0af344cd16b09c91a51d0d0b593e3c49d35c5ac254c90ab9a64dc5ec5cd6b2766499a28e0a712a668869366493a19a1a63356b4f49a9de1470f74745ad3d35cb530c1966389b96e13d1a25a94e27a51c468b735c09719a999ae0ca9362ae6999a16f33462afa2de9ea6e4f835a36a7a3144cccd2bc11a1472345649f34c16665dbd09b5ecb2992669de79844d6d15738c5ec28c31eb8ab22fe63c27d6f4854317531215950d712ae2be345614cc9da3a18b1475ec7d87d8bdab21895d47b50c9da3a4a82e2ab93b17b2e2a184857d2e2625611435651d274e709b1ad5ccb886b8cc99d4744cca184cd7357ca9adaac830d3316e16d6b53959c28ebdaea166112368b89ae1a64a99a32e1af2cd6114734457d731731732feac84e96f16127d2167419950d212c2242b98a19595c51d13317350c899355b44cccc828cab51c344cf8cc8b9ab299ada15950d211330bfa8e312c7a862a6b6af6097312a1ae2ba9ce17331c28e4e4d72ce5786ba6e2b22d6564d70b799a5653727cf30b714627255abe2be4f88f8fb2dc57d3b11f0b727d8f0b72bc2ac69a8e4d851c9b23c2ac7d89b27631e4985589b2dc34c7dad62e6a397216e1862d49b13a11e5188695e6884f87d926324c784e8a3266b58d18b9936a39ae7b85ed4326654c2ac9c92631e24263d532dc58ca9a6a2864dcaf0ba97f2ac2ac5fce75ec21a55863cab5ec564ba96a57a8e0c91f646cb705f16e5a897013cb526e5b8871ae4d81dcf72b22da438cd2ac564668871132b25591e15951c9a8acb1e266439372bd5f38cd5))
(k 9 16 0x50c5ed3904d8df8d644c51936868ab50c345391394d450cbd8aca6655d1d63c16127c5ecb1aeac78a195e1591ad7f1cb5bcb99aa7386b87788f96f08f4f4b996e1121962745aa7a4e4334628b55849f3842ac8d8335412dc9a992035ade5849f0f523c5787da3e23eb99aa1f605ba7a7dade2822727da3e0fb4f4ef0728ef1aa4f95608732c8fae661ad61611eab58af16f59c31e6aa7209d344708624a10ab5acc78429e266859c3448f63c5789f0d15acb54f416a7085ad21173564d54d41de4d8d13569b9e61aa1aa7386a8b718726e798579a66684f8bd95e2f61ce29d8d5fd591610f3334ef17f1863bc7285b8f3344384d34f53b0e717312139d7b08f2ac9d86881c63daf64ecc9156276708bd8b795647c4f93b2dd430bdafe17b6742ad0d1872f666ae211f654acae62f631c3d4274b713e558d70ddafe5cc27521226738639a6b786657b1bf4842d4bd99a1561cebda1aba8b885c4ac9cebfa766a86a82d58747cb9ad60ab29c6b8bd8b5ae657839d7b23c1ad2f666992384629de7985bce50f50c313e728e30d715e7996a1c66386a96f23e38d7b46d47))))
(br 103
(br 215
(br 156
(k 9 16 0x71866ccb16e31aa9ae6196b18294659630e546c9aada1968695d17916d634bd9da0d22357d62c0529ca5596e32d7357c1967682d4574d532c8dabe236be865ae6cd8bc95f2c65cc3b4458628e55f59b2f6ab8cf9630b2af2c598711b05996e1c647b5a6457b0e3316644bdaae9d97e0cb5cccd83d45ccd557d8b10d58cf705ece55f4c7839458cb538c38d8d54c1aaa99ea0e30e357432d0d54c3547a96e1cabeae6898cd85bb162ca0e32fa45b36ab8cc9890ab9c6af8abafa63ccdaf617363cbd99518717b665650d8b16654c882e65ab6236272b3611a14a72b32beac69e8b184585f55731a2ec22cf35cd9b0c6b76a9866c3b5532edab17331e1da635530a52fa0a73c4ed1733125b4c697d2d429414eb99da5fb36658d98c68ed31ec385a8e514114a21a5a84c9ca71863c4c9cab0afa9d83b54117e0bf4ecd983cc65ac6cd8658f3376dfafa1bf2dcbe9b35944f466c9d9c622e4ecbf14217e7a8f16242fd5f5ed67)
(br 157
(k 8 14 0x16705fabe0e55f4e52ca2d463d891aac6ace17d2fd8b18f31ab196e2ce2445a98210617e71af60a514e718be8c79de9e8d50be8aeb165c4c12f65f8b28ae8e35f4c799519b3541666aae219a14a6a860b1e5f58959c68c15d504c4a7abd85fb3e2ba31e31ed1b126346ccc48718b35f57b18f19f36ad18cc9b16257159c2f25f8be85057b2fcc4a7ac596eab8179284cd55cbd82fa59af65842cd890beb1a61c3c464af6368bd87898d624b50a114e16a358628cd20c59aaeb39e609315228424cb50bd94e3d8af081152479c612623c14e649deb0829d7b2c6448c88c4af62c65a8c6ac2224b30be9ca0cdae2ab9871575f4644c698758ce308d31635435a6258b3957b1710cd14a3157b3bcbf06c56366c1b135a163755612d4e30f119a394bf1632cd7d4f51b)
(k 9 17 0x3761c6cdaa6086b36d8ae6a38dd82ea668a398f2adbb4f57315f62c57d7b0e354cb71732c61c663c5baf61c6c598232d610c4b36312bd85eca71aeb18bab1651ca99e622616a38c16a718e544d871750608c89751733aa11317eea96ad8b36b1afa6253d1ad2ba44d5f46c3342ba719a332e8d829c5f45f4b19955ccc119b0b539c2e65bb122ca79b16458df9b333657c1ec77b1e17e2dd895ec2f6152668c15f47282e635c71afacd96a2e6ca8bd8c88c5af6728728719a25ab128da7aab86ecab2c654c31aaf95362c17eaf870aa6bd86698f0bf19a63d8b55c07d2f67a83b4a5395750648388389127686b4b89da7a8204ed395752d414a2fce50871713127691d2d55732c394bd98d0bf19aae83d87295323cbd8b88ed32c19a7285f8895ecb70e10bb19a31c8911d265990b913231d5d5d42fc16e2fd7332c2fd7b316316294cd55cd515316117d5d4a9996336192778b30d51ea65af613d116cd8d50be9ae5ecb517b3345d821ced32d730cd0a954cabb167982dc3c4a509316e6a97e1c60af96a71ac60cb57c2dc50aa6b99da1572145d438d611aa11a2a4508a924c5848d142368b09025a8890b99e24285e1422245a8b89aa2fab08851f42141da5a8d510ab984297e0af96324c7b1167185ece30ed14a2156323c376768d50ed58c294852259b3342facd95f0294bf15631254af66685fb2219a2a45aaea72823c5f4e545c2e46ecb50a52fd9b0be8be85487110a5f9ca17b1ec389dacdac62fa5bd474f51b5041aa312312bd8bdae69e82ca57c6a9b322d8b2fc484cb55d35)))
(br 157
(k 8 13 0x5946a84997d3951b065d8d66464467d710cd07899a51b32c3834cf75756b0d50b727a2d6cf85bafa728e755c1aac38d314e2f667c59ac21ea9c863cb896a2cc14e5b8b539429c6988f3d5570a32fa3145ecbeac21ca2e2664d55ac3545c4be9caab97eb386089e865cbf27a8d88dac21e6b58b098f2f260af60649eab085ace546d8d16b2fa1eab398d4e446c608cb8bf0bf182b099a2f69e85986699219a6098d17eb3aae77859d8d0b75ec67ca362cc785a8c159ccb97b033567305712f2ab8bd82dd672f6ab9aa32e61cbc98b1970c8b2ecd877ccfb16674cbb0ebda3630e1ca354634a51eab39794e4e3)
(k 9 17 0x18b2ea0cbaca39d7b26a12159459473a7a2de1ce9ab2a1cebe832c8dadecdb16ab95301e26093e5946ab1622635c2ca5b97e17e508b2afadd82fc3559f62c355131de7a8cc98715615d32cbf1655f5970d713e0ef0a9394bf11acd85f9860cdace5a8f60ef3347a8f17143343051318623446cb32ce19a2a4609de698b39c5060b0e699575953d5ac3161ca23a64af62fa798d55d419f3d472b1635561079af61cb5f4cab161bf23ebd86699a2fc718f55d4c90c95c459c395bb5f41cabab16cd8bd8bd996c7aae33e16eb08bd98b0ddafa3243d464b16cd8bd8cb63d575bc2e45f8428891973542142acd55840d5224f10853bcbf3340ef46c6a99a52842865c5f8da6a833571584b505499a5753d1612ce11a2941aa5299a19a5497e2ca9e9ca2ca234132e088d5f41f4528518f32ae46ae21572344cb3211a0895c4cd354f55ac0ef46ccd0cb0aead6449aa1aaba863ccb38c19a5b866ad616a64ac22f65d4b68ba842b32b59eaa9a823ae6cccd85191363c33672afa314ef1c23947a94107a98a7898a3947a9bf0728a362cb719959c665792fc316cc85fada17e574868b69ea0f51672fd6d314a370c0d562c778cc9ca869796c41ea5e4c50c51eaba98e17e0bf67ce55f411a688a083c47d167235991a66a90d6356b16b2ba21aba85d4d516b23486b1a59d530d327a2ca0a93957d2f25f83bcd318b0cfb16644bc9ca32e7797eb5aae9c8718cd8ddb0e65c33463ce35ec47d57354799610f50e50669aa7aa262266b8558cc9c23d4728788f547dbb19b23e3366bb4617535418ac39572ea6bb2e2ea2c26093d3bd6b19b2c22c28f86a811e66b0e2ea789ae0d32cc6b9cacb8bea2616d72ccb97d19f5ec5b4ba97b66ce346d47)))
(br 118
(k 8 13 0xcb4cc5c4c48c7ac61c626e50c9b66c50ccb09b19b38c57ccb4cd7509c9c69d89c95f14714355c57d391431de99831d3926665aeab9877853a36718c4864ae2a1850ce34dd7b0a72f638c4ecc355c2dc1863694e2bc4dd7b22455ccb0ef18915257a666688d9222d49985a88f5d4e3286316ab8578b723650cab9362e615e71af62a6658868a926a2ae26ebdae22360e74cd576648944c57c22e998e71992e29dafe22e0e766d350c4a66af8665672f25c53b55c2f68b865ace33e5ccbd836b161cebc86aaea196b3abe11a39c6aa769c97e332173665571995d45ccaf88dacec485a95f4e46242d5390cc91e2fd5739c59cbe8ab8c795f2febdb322fa28ed895f5d4332afa722ae2ae51d732ce2aeafb12718548c78da0a9664893353d)
(br 121
(k 7 15 0x50c5f46598e1a6538be9ae1a25b855a8e2424dcb986a8f750c5c5751735f42f65b9371ae5f4a3933334b38be866b320b55f59b2f62cac5a7a2ea23a9082d4a717d28e4d5b13125a9ae1a263a7a1661ac8e9ce0d118e26c26cd7484b39aa1362ae5ecb73357f1bc2cc0cd5843b8909366aa8632c236a39ae17335567062cd72d466a7a57826ebe88709b13b266bd965324cd0cd51c1426694a4d4ef)
(k 9 15 0x6185fc4e4b77144edd717f66c50d1705babe4ed3513b63c2865a93b08f2ad4735455c4e81ae3d99a6480daa3933334c30344b750c9985b85f9a69da3a13b2ae5f85f8b733a7b85fa3a2361662dd3b59c5f93957ca388996e3dcb3ada2865ec63cc4ada5c5750b88da16e35c5faae3129999a6a813b254bd86896a8e96e9e9e209b234558c79751ec4857d18f2ce58c2553b17551c254bd8c78bda4258cb550d1d11d16a55ca5090a8e4ecb389d99a16a2c25d4951612ea868cd57c2ae46899a3a5f9920b51568b8b386b57f4ec4ed572fc51c2fe9d97b1564d4bf2dc17e9d82d53b2dccd899b1e16e16ec7aa61752d466cab51c8f09331e21c30e16a3dd7f2ad470ab2765b95e11e55c55d8f15762c8d83d8cd899ae65591b31658c9dafe1560de5f89315ebd8d284398f2f62bab1937244575572ea2d4b757cd538c2ae9d9470a38cb21c153584ab99a1615ecabace9d84eccd30cc915677855d7d0ab91a5f871afe2ca58cb78b7b2a2e61d56c4e0afa59462c9db2aab8d8aea189345390498d68f60d6c5b1e5f4344b98e32ac3453b5853d1332fe55ca18b7b362be1c69b9330b750d7b0bf97e9d97517f14317f35c8982dd7f2fc9d2ead68c789997b3dc1891b4e344c2fe7bae216e08b66d352fd6d066d7f38c5b8b0a4231cab85fd35312c5816e9b9575c466d89272bd8aba76ae9aa0b9a42a398b2f62f6147336909561261ec9550c1c6035926c7a86bd8a197f1c655a7a13d15e4a9760bda7a718bfa869d858d6126655cbf474e7))))))))))
(br 154
(br 121
(k 8 11 0xab9ae594645531a618a594ba9e228e55ce70609423d455cb195a15919e5f4c12d42b25cccb1591631595acba9ae19633662cd755cb53c45645cc6baae2b45c8598c59ae609ce9e85e53b3056f060adec597f2e627a3263146ac5cd93354b309eafe27c26d936749eade6087798a3b46a93b5fc60d636155901aaceb060b335462b26aca7e1816849e98235d890ad0ad304e71aa2e65f49b27a6b8c19754c59b09b316c98b89a10644b35c42cd6f2fac9a76ab8c98c4ac618d64c314c586a8c131676b0aba831a304ef5d57354d37)
(br 156
(br 137
(k 7 12 0x16b1f631e3ed592a62ba2b4574574ad17e728574b699127cd5057a8e27c619a6ad85f4bc99e17f19eb9ab2594336a3aba0558a333d7354c2d42b59b0bf15d694d50479861425f85fb5e1bb23cd7284bf136d3866da9146bfb3e11e28c2b4a1326678bf9a72bd871930568f664c3545e8ad28ccf1cb18666cbf0bd21a336aeafeb9823c2759f19b64d6d066d6d2d5751ca0bb847b36336c9ada6a99d2b59156ce7)
(br 173
(br 115
(k 9 15 0x33c5c9da15e2ccd50274d5186b695a10e35c4e8b32f25a8728b2b4e2f2af8bc8bfb5e1aa7d85e82d4c15e4ae942cd85dc69d5f15766d6d644bf06b88f734c28d38d4abe66c3c4ccb0a65439ac3b12b6811ee697a3045696d5e42e65fc395797355d0326cd8d391e33eaf8d39772ccd50c98cd91e57cd52d456adac8962336284354644ad0569decf826c7b2d5a715f15f31c19b31da767c8f0ed0af91e638b69aa18e6446759f2b43b4b508f15f4cc6399f2f59310d08f2e444a1a35c352376c8ada3e8bf966574d504491e16a2fe67cd526cbd07196a60834c790c72842f57f2b4b1056b4e2d45742cd6d3543b456afe2fe5e86bcbfb3616a1422f4c71cb336cfb4e4797e1aa1c62d45e4ad1722c416c438b3355910e59de34ebf99f0ef54d730ed1933542bd6d1332f58705e850982778bf1bf694326df98736ebc87d85ea1a2fcbcb3e33ebfb3651aea0b32d416621ca12f416233e4da1a2fe6b8bf9666a8cd8cfb0e5ec66d7f3222ea5fd5f23c191336b696a2741621125aa1a2cc4e9aa21a11e608869aa76861c9b0bf5ccbd28d59)
(k 8 13 0x5e98e778b685aaea564ab99e16b33cbf19105eb4a1daba98e2ea1795d4ed3225642f26797507291e1daba8cb30d9d2fc2f5651750cf0cf9aa7a8c89753b4bf5b42c438c708d48d4af276aea34ac1876979644695590cf9835e419633c718893b5915b419f394bd594b557c3144e830dcd33a0afb3a4d86197eac8186ac88f3558518539a142ce8b35d4bd0a30c195f35c5a91a16a28c9d17a1a92fccf9770d73165f8d49ae4f8b35ac1626ba8e061b325d4bf57cd55b456419d564bf0b59892fd7315f5d45cd852f45cc312b9aea30e5dd590ddaee14632623cb13542245f8b12d47ab2257d6d33c38c67833c71946ba830ca316a31613a6184eabe13e67ada5f84d8c103897e26c33d73315593b4f10a30da2742ea5689d2ba7285a99d3c409d57c27c63a8e17e61ada16b306d2aba6a857461b3e56428d830c19422d4ad384fb))
(k 6 9 0x2fc718c599e16a6a8d71592be7d8af9a60d558ce70ac87696a564d538c2d4d757c1aa2ee76abe58c5dd572fc0ef5d5530d50e32dd5934c57c9f83557558c564518c2aeaa995739d73)))
(br 171
(br 155
(k 9 17 0x30c39d710c595d66c5f427cd31ecc887b31cc91462f42de67c8f30c284bf66d7519b17ac483bc31d6f5d45f86459b67d710674c5b62be8ce877afa2e25f96f644ae873b129d827c1bf1ac5993e7286a4a13bcc360d5b0d31c633e2fc574192518b55d59b0c7aeac59ce98839cc998f0d09894ed833165985f8d32f660d312dc2ba5d4c7af62f6c18ce8b305bb1a38c4ecb316f13e14652b3ab8b2609f11e11e5fb362760b139d9f078b1219f23ce72fc33e3225fb3a61ae21865d430c5f97567d831a1312aeab66a826cbd0b8b065d45f84d826d75674bd3549e857c57d5d354e313b13b13e619de33617126c698e34843545b8b8abe5f93d17527ac482e6698bf28464aba2e266d593b45642855d19d5c42fd7d05706a8d75bd9b05d5312fce315f17e498218574ec5c43366484796a30d750b52eabeab64585693d17b5cc4ece316f16f5d45181dacaaeacfab63d8718b797562c5ed5f2a664cbe85fa7656c6b39cc1)
(br 173
(k 9 16 0x27a728909ea0bf394c31620619de33cb1324708cb08699e07b33cad1210b1324ef186608b68ce8b32fc5c4b6b265d4274438b90a312e5988689d045a1aba9622da116cd93b2fc8f0b505e8da34e62ce518b2d5b1312106cc86a5a711ed8870b2a34ecc9896bc664c48ecb2a868c490d65c1921ca70b62ce85985f992c5aea3320bf675d50ea96216261823ca3354bb99b3542a4c91865fada2dac482ccbf5f41c2be8beb169e8324b333a4c438c27cd31312fc21ccf0cf126599521c23d8bf07b33dbb1661666ecd519b1aa1aa31c5ab4e4391e2fa1ac21ca11921429885896661aeac895a0d7b4e568cd9973125a98b0ad6741663bc5698b75434e56aea32a624c5850b425a835d992753d304e7030cbf27a6786789eaea0c5b629e96a2fc62982186c183b4c30c499e16d33c648ed2fd6b0738c9962b68b697e061baa2fd6d5943b575355910b10955d439c4ea7a27a65824c4b13632c5dcc32fc11e7187397e13e658618e735ca308f0c48c32fc136cf962b68c1b3a0e726c6a48f0b135c3142f5a92fd753559b3c42ee65858977076aeac499e1ae17528ccf1d52da5d4bf35435c778568ed2fc17eba96d2ba6a8768e130c5746457733cc90c917517d5dc5f82b4bf1aab599e04595a778bf30cd305997a19b5d4ca9891a75f53d0d0a7a0c335d752d42ea7697e33e19966c66c61b22b693d2fa33eae8e699109b1de2fd9b063986d48718ef16632a5fb720c965433d9169c352d7afa2de0c3284bf1de18659b12ba95a31264cd539d73)
(k 8 13 0x62ce357c16e3b4b505ece32ea5a99e3261825b86095333c5ac564cb5dcc91770d52ee5accf2fd731911912e66797739c32c3842dcf117339cb307898616a2be2fc27ccb3c42daaf8cd9895ccd33b462c62d9b2f61c65fcbdabe17eb9862d5f17f5f4b996a1731c62be24d8b18b38cb51c62fd9b5cd7d22c17e35af61de2fa5f8b34edaf39cc10e313b16b62cf10d193b38d5f1ae3165acc4ae61de5cc5ccc59e22f62f6be9ce1ce276316bd9c617eb987396b35d5f3042767395f0c89ce1cebeb160e71ecb5ae65685956b18b5f45cd5f32ccf4f41866b8e318b2ca26cb6833c5f9c6bd96e13d30c19e4c84e93e0ba5b8c90c5ada76b226580bf13664b16c89ce0b75d430ccb0ed186312678618b72fd6d0b70b133c5ac5ad892ee1c6cd97e17e6585f9866985f86796d0ed1c65b4bf6442fd8319b5d4c906b86446195a15a2a4c12fc8b0bf26ce75cd31)))
(br 181
(k 8 14 0x2a6868ed0bf08f30c16ac29aeaf823d5b13d2fc33c116a3859a7a778d717eb9851cef06c55b3bd3d5f4d306b82f59d5653d0c0a7ab996d1592ea2fc16a6b8bf5b433c35db14f4166629a6ad9e21e2162af89f82ea5f99e2ea6185d4c33ecb9ab634c2ac1ae678e12c431ab68adaea5749f0b9b2656cc306785eab63057d07d9c23b46bb0ad8abe9e86753d0c297f2b69eabe0e51c29e9f6302b9ab204fb36ad8f6a26c69da574708f12ea6793f1deb98d354ccb0afa7e2a64fd731a93262fc352ba8b8b3a6140bf614ed5646647aadaaf8cb86195d4ec574bf15d17ed489f9ae64c639f60b133eb68b6aca564564c1b0a33e1da9d97e2b219f17f564c89894ecb896d2fd9d19f5d4f156cd5)
(k 9 15 0x44d470bf226484c18435bd64478b322fcc1913242ce8d8867d3f2f4ce84853b086a76c8b0eb284ece705fa767d8f161413b644619876f55919f2e634a30ccf9f6aeab619f574b183edb32e663c64d9b18531a1c6c9abe1762fc599bf1f61f6c98ce9c6bb8186b7b7a6146ec2dce306acab1f671aeec6b0632e372372c69916153b565370afa8eb682fee6aee64c67c86ab62b664d7303c5835dc60c78ab632e5ccd2b261771c6c19730d3306ad992ce81367d8b32d47883c4c53b425cad8b30f26e50d61438c089644649ce898608e30789826b86985696a1ce8999eb986484848f34c69c33e2e46bc4595ac8b7611ec99ce1ae78ab606e4c99897355b1930c6b72c7b0a1bb7545b9a931e64d9123c5ec2ec23d9b6146a5930d75cc34e6bab6af83140d367d5b4359135221a21a738ed18a3c58506b8d3326ad98f0b51e2c2b164fa6ea9819e5eca9ae6738898b69c6af8b6afe3c47d864cd305a9da0b12d4e30d31c635cc957c30e1ecb530ecf91e57c26c324af16631d7f0b318e2bebd8ceb3ec982ccc399b34a478c3b265cca339c2da598d73c41fc5185a8cf946478af88f31c574b68c395a186cb856afe4f9f6ada8eba80b50cf304c91de3c4c8aa658cac82e67899e5dc4f917078aa62fc7d986ad8d78324ed09f34c78ab62e633617b33d730e35e4b544c1da30cc10cd92e30c52b0a2265ec16ae885aacab999e17b3c433ce509f3b45ece107db623a2bd92130d5b4f55f5d4cb)))))
(br 158
(br 114
(br 103
(br 160
(k 9 16 0xc795f62c58cab0beace9d86b9655ac62c2fd671662645eaf62d60beac65ecb285bac2c596b2fc2f6132558ba89962d6318b5845ac5ac852fc5845f95a3bc17d2ad630ab62cb5966b982f6b198b2d6ba856afa5942f6be82d4996856159d2f073af666c59c9d8b3af6316b994e1522ce5a9662f62cc5ac8f16b342294b283585888122c8f62cbf0106deb12ae99116b634262b58b5b16ba84edaf16659d7d2b42fab39730ae97e35c2d48f2fc3887d10629c59916c597b17b2ce2d6b98f62ca0bf5ece30d7afa316b2ace9d96eab85bcba859af62f6d1aae1652ccd1ad635eb082cd751c509f55cbdaba15a2d6baac62ae2f6baaca17a2ca9d96b5858b0bd8d7b16b08c78c8afa3365857b1af31e0971d52d5af5f4c38584ba9a76bd7b19b2fda309931e5ec66da762d63063d631af1a32d59b0b531ec5aea59417e17e4985fb36d7af6ab9c60b51570b2b36b1a622c64c4ab29c2ea988a72b466cae9631565f855ce32d630a574b294ec58594b5a5e2945ada70ab085294b5b1e59ae613228e55c970975ccb5858ca92fc5942f5610b3264b535d1b0b19732beba8b9afa1572ca4c9850992be2e657ca95d4bd0be8fe2fa4895d2be5840a966d75122585670ed16e0b39225e8ad5f42fa4894aab92e26220410aab94a15a294bd0d09632be528b38b1a62569222be0a52d6ba859c852c2d0ac65497e2d615aaf8548c98c7aea5858b32eb185d5632ca529560bf23c1ac9917d244594342cd96b05f91ebd8c7956ba8c796b3424cac630a1855ed672caaf8488990b398b5945e8ad205612d4cb)
(br 120
(k 8 14 0x13b6bc2cc6b9732ce58859cacaf662c2b25f53b57cb19730a95ac23d9b59c5ccb285b96b13124d5762cbf0be87b2765cc5cc418bf5ad57099564ef4bc5d4bd831e71aea0a9162c7b220b1166c78d798b5ed7d19b5cd571973165cd6b0d70d75cc1732f4916755906bae6674cb98b5945d42fa59ad65955b46c5945ad7d0c308f2ce978b3acaaf85e96505eb36be863c3f9522d55f5d44bcb58ce85ed854bc67459ad65eab205a84b9671758f2a57566c66c5a8995642d61672a4c9b1e262bdb36b28ce9812eab98c5abe07d04fb362fc8f2a416a2e92e07119931e5eb3a2ccc5854ace48825d5b19b65c66d7331612e2d6b9ace4cafaab9960d731656c598ccace1b429cb3af62f6ab96217b6a40f6afaea564565852d40b155cafb5e05aaf6abb160d0aae5aacebe84f84b85b91e16555ca720420c63ca396b17d5ecb316523c55ca72642cc23cbf14e134b12f539)
(k 9 15 0x5f58b55c30ac58ab0a91565ac62425d7d62c8f05299ab98bdace17b316be8beace176ba9852b52f0910bd89daaec48d202b57b3465cd7d59c18929456afa2ad8b4bc1224596b2c4b70bd0b191e5485495a2ae244a517d17d24454ace6586245f82eb126b9670e2224569321672f45955b17d55c8f4e42ea5f4ad0c5b262fc2b4c58b597ebe91e2fa11ec69752cab3a5e05ea760bd584568d7acac5a5e05d244b105ed616bc4ed5738c2ec316b09575943d9ae5b830c9c84787d2ce97afa2d6c2ae65ec5cd67316174754d0afa6256117d0ba0ba31221ad1afa3daea16162c5ecc998f59d650adafa6146b8b2b16316b0975032932244b0840aca03db1240aea2a45943d912b397a346ab9965a81ec992360b2966c99675ac6242b59b2d630d5705a8c4aae5896e2c262c58cb998b59cb58a38d798b2e6ab95b46c5acc5838c7b16e1af316479021c64c8ab8e25a8bd4e462c11ecdab62aeb796b15b186b0830d5b59c5ac11ead8f6b195abe831656c8f4e42ca5b97e1752fa9c95a1c60b72fd8b55d5f34c62c62d3b0bd847b322cd7d0876255b17d5cc2c6cd8abaf6175644614b52f634aafab62fa2ae1ae458b31570ab2cd7d265734e4322bd86ed5728ebe8cd856abe2fabda260bf2ca5f456abe2cc11647aaec581665a9321de16a16abd98b10e598bf5f42d4778bf22d734bce7)))
(br 115
(k 8 14 0x1660a3af65985a8cd9a767c30c30da95ec342d4afead8598c34bc2b6bd92f0b35f5570cdab6a191e05a9362e55b0c19734fc6845a85a8bd51c2d45eab2ad8c1aae6b8618bfaf614756d572cc2de24c2fabda8e59a5e07f18f2b25aa7ea184795716f50cd32642ba618a38bab06624c0827c2ccef11e69847b325ed7d2622ccc3036afa5faae16a36ebeac2312a1ab661417d3f2b407b0770f65a9ae16350cab0b526c5fa7e2c217f30c5faf65985d431e5aacaa195d4c417f27659860cb362da155cb7)
(br 112
(k 7 13 0x2ac6b863c9732c5d44bb0a1760d72d48f15a14a65abe09316b15b2f47b35c5acb7a5e5999318546c2d613a9c8b523d5b30c04ea5e5bcc32cc594a52dc2d4504ad95f30cad0c792f2be4fcad8b60a94fc2d69f93a2d615a61ab63f82d69fac22c2ac85ad415746142de4fa7eaf8af8c356c9132cfb06196e0d757c23cc19869ca6e05046156f27c27caf5ac3065ac9118355cb70c993ea39660cfad616a5697d27c2d4af28e1754e55f56cd3)
(k 9 17 0x5697e16a6b82d69f91e1764b84bab615b59c8717e6585acc5a7e2ca658b98cb14a5f862ccb25cb704797e32cab032c5bacaba85b84b9650408bf5d4bd32d570bd96e2ea5cccb5742ceafb0a17b32657c336ba98d12e2fcbeaae614cb295410a38538588b296e5f8b293eab96b4c4d30368b19227d897032d1357cb38fb2d42be9ca6e0d0937294236538cb14a4dc5a932ac865aba0b394a5f88f0d296e264569f610d0b53eca532d5f6144e4272aca8e0f20f2a382dc4e4a55659104cab25acf109128ebe9f60f2564bf1594dc1633ecb996732c684b38bea8e5952f16f0c69870755ed2f684196d097ab0a821e212ed785e9415cc9b85288f2fd5702bc9789f265591a126e35e59cb7a82b084e5592c2a38a093755cb52cc25c2f4f117e1f65ac2ea4797f57c7f0c89f63c57b17b0b32eaaf91e5e9670af1d4528af8f62d6b296a16a1e25e8a52b45f417d60cad4dc0932fc2fd8113e56827d7d2ceba9653c5570b591e18723c6c45ad9f3067d93e1671873c43c5a55ac5297e1750fb1b4bf13606d59cad16b2cc2fc5bcfb1a645c8f5f51b0b3b362fc23c564b297d2d42d57508f2cebd8564b525c56435d753c55f0890ae922b58ac85ead65a8af94a7d996ad85bca085294132c32c8f1571670bf58d414bc254504ab8ea5ec504a516a5baea2b65045952f05fa825cd570b59e22945a859cb513a2954132c710ab8b5ace282698fb5d45a8af0b397a51cf12b53130c05b93629cf108f16e2b4b530c4c4c2a8211e09f56d5705ad8557cac8b5aae9797e16b6145d4c294a30a2b64fc529572fc5642957d2ea5aabe2d62b257d851632d657d3f04fabead9e26582ba8db0a0cb24461ab613e13e618bf030cad6053155c0f62ce61ab6614b534ced))))
(br 122
(br 121
(k 7 11 0xb3aae053972679655cc9b816ec59a231c5d8cd08928e3d9652e44f855d6b16ea18c4ace5c91a1762ac25cb73442bc624b913e5083d8cf13e2ced69652d4d35a40ef5a41b5ad34c638cb16f0d69ae2de2bcd35a435a594a719635d672ea2cc5d4cb2c219b59cd7204cf2d41965acd72c42625d481131254cc85d42bc7790a1deb092a332b7ad20d766459cbd999204cf33541)
(k 9 16 0x6595705b85894a65abe0cb0b75843169f8ad996af96a6b8af9612ae2be6b97e2be688b398b038d690cc97eb2b16078b5e34d7d2d2625674ec2bebdae62e60a0acec59a32e65f8b39aeb584848505d38c47ace18d57c7d0b215f59d2116b35cb506b9026684c8234b334c2be4697e2ce35cc5a825e8d15845ac2ce58c975045595f02045e8b3aea6b95757c5842c2b195f0d755c815041222be4c97ab596a1692145f458d8f2beba868863c815d4b50c5b1e0916742cecd8cd96a4cafa316af84b8c58ab8beab69884089959d9b09757d752f40992d57d04c88128c2c4174992d459cce96d19d594912f4594d15acf132c2c2bd86689755c032cbd5ec68aeab181325e85a97e31665ac6be8b9aca06bd7b3165eaea05eaeab597e16e645650b135e62c17ebdae659d7d07057d31a5946896a302594bd32d573c425c559730b396a2f4cb57d2f0b28e08bdb5a3d96a2940ba4b8bf13e1892d459cd68bf5942ec8d264688ba9426b856d892ca31656d5f34c16b2344f96a35a196cd97a31631663c2d57b344cc8af96b2b65eaca1a22be2d6ad97aba9e29c99e2be2ea2e54112f081504b5063a82196af8bf38c16e32d690bf2be142c490a2d231298afa0cb5a5753341672d53917b16b0ba96abd97e9784bc6256d2d4ba8ab32c55c62cb58e25b4332ab95f6240cb1462ce4796a285d50b1af62f6b396b3160f628cc5aae32cbd5d5410b514a2e44ec2f4cb2d65bad2678b48cb0b4aae17523c98a8e33c27267abe23632d5b2d40c4ad2254b72d4a10bf09d96b5a54304d9475a45ad5b46c56d390b5ad26597a28646ca934ced))
(br 90
(br 118
(br 186
(k 9 18 0xc32f423632666cc78a71edaf1c632c34265ace071a825cd6714162c2dcbd8b98b398f504a70e7081504e36bc6bd0d55c58c8997351c44cb983aa65a265cda1065b428685d8cdaf6d7890aceaf99e0bb322ea8b98c7a2623c718bf58c0ad66d8f55c55d372beeab5e16b55c65a1a10d0cf0bd32d8f55d8b039c6997aa396350c31e06599e196978c317ecdac636a0e366cc5aaebebaa434aface0ad34c678f31962fe59d5f16b0d362465a8690ad22ae352112d0abe4dcb483a8699360ba508851371ce684b49125e8718b595f34c26cbd1b40459ce11e3d8c36bd570cd9936a55f067aae19659d5f684112e69b5342b4a4260817e59d2f0c4b1e5ec7242f57b2842f4c321a65abec2827c678b595f23da317e32c60cafbaa30619eea8cb2bebd86796b2beb38678cd96b28e02057d33c8f17e2bc4f95a6994311719e658618d30cb33d5f4842de50c9c9ce1ce2bcaf9a61a66182b455ce723c578ab9c657ccf19686830d5f0c107732d6b6155b)
(k 9 17 0x10d1396bcd08679422fc9798210d30467a7217f64ccb57c4bd310c106197a8dab657cbf1e65ac8d84bd5f32c3357f0d3196a18a3832cbd061a1ab59a156c5ad2115b0bd62cbfabe60ad208951cafb2219617e5a58b28e0a557c9baf650c51ca1ae617357d6f10d1fd0d317f32d0d5a4a1ad6065943485cb060ad250c9cb46272bdab6c489786995b3121473056950c56ca1a720cb2f4868c48cb50d6b60450c1433045097a20563019667b16305392feaf8cd8e718617ae09e9182adada06530432646c2856b2f4284951374e5c11812d261cb98b98c139d435640e74bc4bccb061ace1a68d865a5e1c15cd6b30425eb390d765590bf1862de1865fd8928265865ace19e0bfba64785ea1a6583125e9964357308999ed7858ccb62c5ecc399359d2f57c18216f304d317e19e30ccb5ad5b61427e4dcb59421695ad0d1390e730543067ae62363046257318938c18e738d350c33c698609c642821c698c150c869212b56906256950c71adaa38c591b0e74bcb58c096950c3c4504c999e3049f9852b462cbd93f2fe60c4bc5eafa2d61a139d43604c2b6221a294564cf27e9cac62da0c2ae61225ed69304376b4afa4dd59169362a0ace06bd7d282b38625671af2fc86ae62fa62cb39812da236c48cd8e7312bd9c617a504cb33c98834c685675f42f4e731217a302c4ae63169b959173242b69821a16c45f4c586597a4dcc118b21a5689bb121b731632d8918930456a42b4aaeda85ad5b2ae2aec083046795b34cc28ad957625730b3aae3041931213058b55c30a69ab62b62ae608f159db118b4e57d1390bd91ead8b18c150c38c608c0ade2c65bcbdab62f6b99891895b55739c1a69c86993204ca1a9c97f2ae50ce716730559060aae624565394dd95))
(br 120
(br 115
(k 7 12 0xac8ac9aebf84c58b1953029d8598342af92a2ca68982bd8bd9a10c15f55b55c316688af97b033d5f22d8b2765f86893126d2f35a4fc7d55b51c2dad2ab26340d15ed5b0adadab1b2a2be1a15ed5b5d42ae57daf5f44fcadaca0a12f6ac8adae62b6b697d2cac2a7231e5955b2ae564b297507b5fcc792a16f2ac2eab48c11695957b2b66385097a2b256c5a463db1322b285fd4731e5956d05999b51c6858f5d4d113f02e93f26d8f35d43)
(k 9 15 0x305472be15f304ac84fdb1322b2832c4685ed435956905598e2dcc108e96e15626c65aca9f8a396523a599e66882dcc12f46183056b27e15b2642642fc56d6f6156b0c2ad660860aae16b6155f0c2ab618556d6b2be9c98611b2d65ba8e2d62d6619572724f863c5b53f2ca9c868ad22ae604b49470d116d6b5592fa08d3445a49535eb29821652545f4b286f2cc9f84a9ad5649918f16925468aea0ca982ac865466cb598324559265853ccd717d2d23625a5472ca2e6ac8d8ab628e2c6428be82f49956459d5f1b32fac597e0afaca5b84cafa2ce5ecb9ab265a5e13251cb2829d6716726458cd7564f30afb16166694b2ab61592fd670b29411524c9ae1026541411158532a4c856db15945b45d1a50ba18d3165ec98b0a4c856d312ceb297a65ad60bd9675f5952ca2ca1975958f342644c69690b3aca62d7d1672f65cce098b35e59c5d065065a622eb022146bcadaca548bd9a2cab62ab8b19592ca5ac2ceac95b14729cbd0979592c42b26597a2d6adb0a3022ce594bd32aab82e96917a2d22d2b6965234c29a2608d09a32b6ca9651f4c5afa2f6b5aae166a38d1abe0bf13132c59ae62f6c5865ab65e832ca928e0cb1973166b952ab86b9af57d8f1a117a1662d26582eb36658978ba2f5315acd7952ab82f56b56c17a65abeb38652f4c597b31e32e32ab994138c4c57368c32ac7b16ab8b988d9c6a38cd9b331e6585f45eb42b596555d671671a15cc63cd757c2fa57ccb56c8112f2be2aeb295b15f2cab39a20cb57c0cb59d5f2f4adb0aba8c386b45eb4a6556d068b2ab984696d35ac898d1af2e60bd57d8b1af59d7d0b3b26326b98afb5e1a557c6e59362c2ceb5ab6b28a382fcbd2b63455f5d45642fa369620a15644bc164c359cbd159595854e4cf))
(br 112
(k 9 17 0x19e39c2ed430cf59c2ac9d8b5837ace31252947504b30c328e27eac9f63465fcc596757c2d6679471632fa2fa56d7b39c33c62c62d7b38cd197f2ce3a22f6d29612caadabe27e16661857cc356c5d8b08910e7594d11a67d8ad8312adaea5f55f4dd39137035d5b60c5e9ce08f1aead98633c31e2765e9ce29d431695042b67393755c44ca08204bd93b176739662c260c30659a8e30cac9f6979461c62c65842cc478bd12a31250ad26383d8a39666b8be8b2b5a2846b858c35eab9c6ba96505d5af38c63cd7584a933cc285d4a10bb1672d63d95e0f659d6f45c5584fa7613e23d472cc51c4fab61c61a355c8995b23c4eca38c2ad65999e69818556cd715e2b669ad616627e6ba8e09f15ead84f966619f68d84dd7514e05d2363d9ae2ea688be89c863dd55843882caea594950daad22d2ba97d18b4dc810a08955844084ed932d2acb5a147306276ab9ce689662ae528585374fc4dcb18d7614f31631f659caf85082eaea2540e24aaca1652546392e07b175850c59611835d47d344102124d714e12f3ec971852ea5097ab482bec298e2a45e8564c2848ad27d817a7da5eaf9a2528284e331611d2857313b0aba7653ace1520fa538a1504152ba96135c1f42ac8f1894ec1f4b0a2630a5096705d1765acd757ccf060cd7316738584e31652c26babe9f96e16b1b4106ab90215f204beaea25e2c24f8af0bfafa6b44a8d15a423c4f8af65475455ca38d15a5752cc2ea57d6925c3445a45a5412eab1859941584b38204b59661ce2ea8d93b3167182a47b59d570bdb5e59d5f33c62c3ecaf3025a43ed472be9f8c09751955ac204baafa3455b02bcc356c2dd5f614ad)
(br 115
(br 104
(k 9 15 0x26c498b998b2ac366c59470bd4fc9dad227e4b8478b308f2e6af9632dcfb0af9261565bb162b21f624cb75ec04b2344991e1665eab632a9d98228e27e5b860b0656c5e946045afe564c118328c56428cacb2a5d4b2ab617f2b2594cdab62f656d5f23c2ac2caafa7e5ecb71732f62bc23d5b6153909b17331e7d8898ba8b722c4fc9b0d296ed08b48c15ecb69f6316c18608b744c9357c16e89ac61733ec0c796e7dae616ec197b5a426d6351c62c17ad987dac2a39652c64ecb30b485e8ab304fb0ab11630e9d966aca5e1752fe2ea5ecbfada35d470408d75cd5913f4dcf31631615cc5856d023cab68425eb997b0930d611e2bcab276d7ac2608c789359463c2bc18f755955b45eac21912fec78b75953f13b1825ec2dd3f5645d4a395956c5b46245656d6944ecd31891a6b28ac83057f51c18228da50972dd8903a8b751d752765ead2a186b85a4b731e182d0b161c62e66b99e31e5a4d096635e68460af62f624c2eacdad24d8d78bd96633c2cc67b2a5953b0bda8e2ea6859556d57)
(k 9 20 0x698b29ae5b85b828257ca3b4a4fcd722454ac211626c3024fd6513f2cab08564a3b4aada864c8595310d7286b4858c5953150caf95b26451aea0d72dd571310a150c6781ecacae651cb304ec812b222ccf16e5fa5e28e564ba81425d5735eccf1a1040af613228d476945ed5956c33d6505cc7b16e6ba7e1121122dc5f49956450b0a9c86b92f2ea57c6b41af594ad9592d234d432be5d4655572c463cd698917b50d7b30eb0aca51cc48b29612b6c083d965565a523a5d4564afb0a2ca51cad89dac22c2ac861aaeca9320b71262d23d95b50c3aab4a8e57c1c61c6c79472762ddaf306b084ed432b669869ab23aa11ecaaae4687b8afaca286654b0b5a2beba9851749501d42cc8d5a54718b2f6ab9851852b6be8c097d139615591392ae56ca185b5ad5656518f2ca174c282ea8e5f5751b41694ed610ba8c49a15a451d7318b35ebe91611e33d7b17d0b36553b55c0ab51c9dad255c28ed798f585430c5ad255cc497f0fb5d55f48412c1acada262b29b869a861472b2a19f631e306306448c7a8611eb19f61572be23c5b916c589f98556cd71470c7aae1ec698de564b32f4c1))
(k 8 16 0x2558f5855f27e5a450455c3053957c57c1c5592fc5cc59d5f0d28fa4d92109f8b99672f662d6530a11a2acc157c2c446ad26896e8b8608cb2365849d8b6811a345a5584c10b2ac235e1ed7b2765b8305af2daba8595612ea658bd8d7acaababe17d62d572e64ec55d5b16157c56d753049c8ad8beaae8d9a605cd7515a584810ad16308155d752a51b504cf0af90d1a2b09430618684b696b18b2d6b099eaf9962be186b5817a65abe1963d99e609ae7b82c6a38baabe5a4e31861865e9f62ce33c2e628e64cbeade2424f9822c6c29a62ce2ce51cc78688c13161ae6b56530ab7862d570b798b3054327c50ca396f2bc1accf34d690c791e1824f813e608c7ade59cb4b165645bc265592c6cd9ae0b4b162d29daae564d14dcf3)))))
(br 82
(k 8 14 0x2dcba90d38c6886195716538ccd1ee2aeaf82ec6093917b55ccf19a056d892ce90aea65831ccb2722ea614c16942b43342c6484cf5acc10c15d456c978b5aea1212ceba82f5756955f32c2dc608cb0cb5d5575a4ed0508ab9de1652be12e24569175142c29c23dccb2f4718624659630bb17e58c855a4196b48214cb2f412e62c972a4558a1664cf5d419642b4a0cb34a978c7aeac29da0e10509da384bd0e304294276b32ba82865585e996ba82fc694cb3b4855a4664ba8ef2b4b299aa085e80e2978adb1257ccb0cb2b42dcbb0b71751654bc0ba48abe27ccb1410aa2bec686d2b4bd38450c709c67d8609390ca9753b47199a34418e9c9c20832d2106ac98b2ea668d13cd37)
(br 178
(br 134
(k 7 10 0x69982046afa2fa619820cf196b5855cbd2fd693bc2be15734ccf304e30cb04a96eb49433843442d25b8b499611a518953842d25f4ef1c6609f609b5a49f82fd730bf62cbd172678c70bd0a3234d14bc18e7085195b0a35a428c5b93f214d150ce7)
(br 142
(k 8 15 0x18534c2b67d8778e10911c213e2acaf9962dcd35a450cb49ce0da25e50da51461ce5b8698e72148d2f45d46f4d291a688055cf335cd31f6b48af96938c95050c552aeea9bd10a69425435cadaaeb497d39cc10e30afad22d213e60aae2ae6795b34c34cb49566682dc952b65a45999a16610a489a619a2cca308d957214ba99e30a16934c62ccf30a42859aea5b819e61491214214810855d4cb2f41a6c289791b2ae67932332079ad22d2599a64a9850850991966982655933cbd2c4199214ba97a5486c4ba92a6881d4d10d11362cc235690d11d4bd0a197339cc385b95757c2dc9f06748d2dd690d72c435cb49670b76bcb99e615f35e6997a4a81b49509555c34c32ccf2f485304f1)
(k 9 15 0x678678b997d304182678679de19670aae1665b8255312fa156b99e618216ea180ea68881384cb0cc92a1aec78478ef34455cb5973574f35a40cf55cb59822dc13e608cf3cd2134c1624282364292f0b30b766444aea679020b7214d112a035d69234950c793628c2243a9862acd1304f1029c5190a2a4484468a93045b99e19e558c32fc304678ad89f87dab6468c28ca0a32be6594316623cd30d32dd89055d8f34d755a40aa5d4b70598cb19d63d755a4c2a82708a19570d119614630c28cb4a5e7093b3ec384ab0990cb985214b499e5f8678ad8b5aae2657d0c7aae32867a8217546c30cc15a4d33bc564ab8b71591632dd430b10d730435c755f4304ab95b30462cc7a862be4fcada72352b0baa13f28c584ad98235e5ecada72146305436946bc5a557574182ad89893f6cc3045652f5a42aeb4b1e1435a45f96e4291a24207f35d3902b66b982be93155c17d204ac99e3052f17350c2fca319410263c5b89d99e9785b8d8b1ea1a8273847846cd32724d8a716608f304d10812be5accb0a70bd96635e3445384c966ab9de16614e8d8832d6b98ab8c78cdaf6778b98af96362cb397e15946c5a4c5aae5990a05b1852146891e34a5f842966ad825c8105998513e9c9223326a4990af8b396955d8f047abe5b8b9847b36ac8ad8c2b162eab38489695cd6b214cb1570ad91e182b39de15246c46cb5aea5f8c796718f15b59d7532c6533c12e0f66385f99e9785eccf2b66153913915b50ca30ef0b356c5642acd150cc11430ab8aa214b317e12e31c3a8951432149b2dce73c4bd)))
(br 74
(br 210
(k 8 17 0xd3304c305592f16eb09c215d2c2a085bc578d709f2de7798b34c34cab5a42d22cc850a3304ba9e227e31eb489fac62d2aca6e798b487b9ae0f61224e4ef34c624b492f07b2824bd610c714611e69a7225e312a08b4ac24e4b73844ec4ecbd91a31c3282c258cd32cc31e908c7304ad8ac8b78af18ea3ad2a1856cb4a865182cc4ba821662d26b9120552353f0855bcc597b2feb49632b21ae9fa8617b51c31d630d7584c12dc2dc166b085b8d112442ad256410ab4a7e2d260a5e7384b8c71821475a45a56327e18e608d3ab6a19e25e80c5ac25b8852862856939c2dcd319a0bd39c5a52f38423434c7d9ae60a1a12f5a45044bc3bc9b9e6b490a13f2d2ceab227e1e628640ad2c48508c5912575750509a60e731c4288d9a6b486392e5e8389c22e4ed)
(k 9 17 0x1f64dc508468304f34dc3cca13341e669937344187584c139c734508b099a7089f89b99a6043355964415d2b4e726e768ab856cc73b44e98d19d1e6669e219aa08ac89c97a1e638c708778978ad384564e72f5691590718609a62d66b86997a3455916b56d1d3c434c15a1c279870b12ae8798bd215691e27681868dab657d910568ef1ae57cbd0e118e1a638d1b2be76a82c2815aad9c21c2b482b4bf18209f50413e988c134cf30f32dc26e799561562d24dca09661a6ad9c213e282599e2668c895b2ae28e0c36455b3ec56c6099139c3055f0cd30aa08166619de16e6b8e31572be56c6c5411412be558618d33ece1036baa3aa38a684a38a21ae2e9822b4e75a43362cc2cc738c796eb4aae0d33042dc7398e16e6685b9a2b1855cb72d21cec2abe28ead9e28e8b4834cab98663c34d473bc182ab95b0c4a864bc1ee3d8bb0bb684c107da8e57c624d72dd9931e57c978a315717b51cb714368462c97943624a15a425c6539c1f66246119a0c2698ad96928431e62569734e10619de25e50c25c6b96e16e2f8891692cc58caba62614e7060cb5b6a624d8ad2614e1504304304d105692f1825acc71662dc39cd11542aec79830c196663d4715b2d2b586095757cd33c4bd07384f8569ce788788e70c703c98e7395a2e434ccd17e30d91142ad8aea820b915b18950ce731c0552b48919121a3c8a134c2dc638bd3841563c4699371ec34c89335693b575))
(br 186
(br 66
(k 9 16 0x34c1de228755a4f333471816e789e6688b49ce0ab91b1e6698508598bf1141412cc812b6ca9e238ccd33c0ef664cd0b4982718e71690b733415a5b9962c4c2865952304679e28e833ce70d369414650c9b0a356caf11633c5b9ce2ac33c304e716e16e868304ef27c659a62fc1462bce71a67dad22ce3345acd319651c55c50d6939d410b31a70bf14ebd8bd9963422f612e65b1ecd8cb17e5a4b9ad6ab8b9a8e19b51d5b05ed7332d5f33c5a4af9470ad89f55ccf34c28e979a2097166688ab99e17b51cc1ab6739e25e850839d690c13c4e312f0cd1e26097e2be1e2ad8afa820813c44b8bf1561e25e8508f111266ad2043ad22d24fabe17a78982658568bf17a1b44b827d573042242accb0228bd22427c812b427ca106d05b97a4499a10d1b45e982b49a62ae0cdac65489096704fad2d298213e2accd57c2e6ab85cca11122f42f4c15a4d30979523225a45ec6255b55cad050ad2609ce1460872845e828cc9b324095a1672045e95e14e3bc664bf15666835eccaae0ab2fcd0ac659ca950416732c5eca72f45085f95b17acc8c10b38a155c2855b1c6548b195b614f133ced)
(br 58
(k 9 14 0x57c614b31850e73c55b0c29a637a754e15a434c738c29423c4c1073847986609a21570ea9c213e2bcf35a42247089f2d2ad9a608920460830c5b982689e2668c483855b6e4be8cd06c46989795f28e63db938430c6e4d139cad5a50d0c11571691472be4b8b48cb1866086589f55cf134c55cad96934409730cfb0f623c658b735c1ae12e65ad212ec28afa6e0da25e51c3692e2a456ca33ec0fb2dc51d4316715719751d8f46d6911b1692b55b15f13e6584f966699c20a197226cc705195f2faad91e26219b31d694bc3c5995a5bb1692cd4715763c66456d690d32d259afa2d2c28c79412fa9895a1575043ec61cc597f50c598d75a458d3130a5b858cad17d56c688a18b311e156688d75a456c650ab16950c1ad7b1f62fa28c6994756c55cd7284c139cbd04d8a709732c4497a09f112698cb06597a4b84498e5684499a14331c668cb2e45043364babec28be89b8e35a45a4d30549a629c2a4e33c41ec38cae95f2aca105e9e25f42c65ead257ccb30457c788a1823c1e4b4a1a568499822d2a198e21a619ce2ae11e2b41824f942a38ab98b142c18608af16918656ad6272af9a61e257ccb56ced)
(k 9 15 0xad8e31ed572a4a08bf0b590d15270986097185504e132c19e0cf55cc2ab6709310ad8bea1a708b15a4d31721c62c4c10b5ad216b2be479410b591b3c4bf33c0afb1e2ceb59e2679961e25049782ce7899e2ad6b0bd95b33d4716b1ae2fa65986778b48285472be186ab84799e7884e44fab616b2e6ab97d33cc198f18f51cef34c57c1864b8ab94334d690619f611e13e57cad28e69ab62be09713e5dad22be34d5b32ce106b93163c4c5471575f425ecd8bb17d2c6c599e61433e50d471820d312e2f660afaab8a356ce72f41867885097a4dc3cc4f8e11962f4d31432ac0af34ce143409f3845e9a62fc78ab623c7083d9c62845f95a0e123c2c6a08ab95b384a108f2fd1b0a128c574f31562ce0bd23c55ca146c798a38b5ab6519e26781a67999e3c4050ad66597ab4912028240a367185f9de678c30be95d13e698ab3cc664569e2063c9799e509e25ea622d65cc2f55f26e0ef26e28e7897a4356903dcbd34d7d304cd)))
(k 8 17 0x18915b274274c104e92f3850d034c5a4fb5acd706507d95ab48ad85b9f6508b5a8217d04f9a6b48650d320c2dc2dc5d15a50ad6658aca5e7082b25acaf982699e21422b678a7216e050b4aaea727397a05e996186ad9e239c264508608ad236ad9a650432c0a132d6b3055f0b5846cad17a2be60ad2698624b59a6d28e711b2d6a0aba76855c304cf0ad34c3222fcb38c4942679522b29b9da0b9982b68608cb2b4f11a20b9ab2b39634bc5656b0ac96b32d5f19b2d6ad9e25e84e4bd39c5047395a678788b498215d504ad09f15f305691462652f12f2b4bf0c112f2fca11412a417aac8b58f10f12f5690f11821673c4bd57c57c244bd0ab2854132ced0ad272718609b10ef18213127c27cc13b45bad22ce15aae85a56b2ce5e85e8cf56d1b0bd4e40c15a55d2b2799a60aca5e78859cf12dc588f30aca5e1692f6ac9392f4e73458505994132269819eb9ab2664689e20c13cd3733485))))))))
(br 142
(br 161
(br 160
(k 7 13 0x32658c1aa6556133438473873ade1473842f612ab7b2628ce71e6b083cccb55cb5aea2c264c45cb5aeab381e23ecd55d415ec99c6528334b3866967655d536a32a59d710d56342c4b3ada0e7584326b09123720952ddb12b4da99d32e685fd0cd17ab095238c31ea9858ce316365db533a5b432c2d4e11a638c9517a6485ec953543bccd585d50cd1616d419ad79c6326c88cb8e3675710891c6322cb99d6657516f69577)
(br 125
(k 8 13 0xac96e276778e30cb0baac214619d3c4b7594d10cb3845645649f355912ce604bc9710d2acaba8d798f33e12f63d871915d5612c61de1aa7386a9c61ce3545b9a23155925c5d4b28688c938c38cd5295770d289b2da25ecb9735642fe11ea3ab258ce30af5842dc15ebb9c634c648d759463c30e30e6bd950a35d46bd2f2d5610b512a2e697aca06492aba8bdaca34a08f5ed6d0e35dc5b4b08b097f1ac695b5068956b9b265aab27398218e3bc2feac8af19128ce70cf9ae35e739260bf946564e727c39c28ca3ada2b2b2b360c91c24f9a55ac2ca698af4ed5b)
(br 120
(k 9 12 0xc896719b1962ce2f4d69992e25889f9771461a2ad967644d51731a9322694c3aee0d12d4588cd946336bb98264c2f46a8e70bd2c55b5d458c59c5ed2f2ee35ecf8daaea6082dc65a5e2f2664cd19959d3f0b722e39c39d2f64c39c254d70638d7254b10a73aa34c4fd993242dca50a50b7224324953341924a88d05d1e6528c496a68b2209538c6892a192ad8da99d3046742ace3295750c114a67c5d55b28c1ce324b51992c4324a564430432cc917a3cd670608cb2f44fcf30851822ee5399266b36b282eece95b2f2d289fb8a31a5ed750e309334456cd55b40c925466aca1325a8529a20aa1971a6b88bd9a233234577694122274d15b4d56440f33049f879956196978e726c22cce89f95b14a6a8bb95b5d469446d9d05796a3556d304d103bc76aeaa3814e64afe5586095b39ce366c2dc2f6ba86b57f23e6a877b26598685750da96a5ecc9b4a342ce8c9ada6085986ab6a2da6d4ec863d9f266ceb4a595775cd59)
(k 9 13 0x594ba8294b2aee12f2ac594c6aa69f810a66a5e2acb33bc6a828ce135c31a9f9da28e2945845957f1debb8c10cd1672dd3f0b2a7e0b93544292e3056d38c51cb588f85585592e3ccef5dc2cab7982698594d30ac8558b71fc31a2c5534fc0d112a635772dd65324e316d27e2b2699da3ccb501565a98217b3057558451c6256d56c27ed297513f3542f6ba84b9aaad8b686996d5d416d51cab0d116d38c6b694c1564156b08b0b1e0b35842deb18578b5584c148414660aca1762ac324b318216f304598bb0c95956d0d52f616a6081ecc1325614bc2f66a89797f2d42d455b2617625ec9864d2f2acc10bb5dd595cc0b74fcc99aa32a146634c98c9ade6a8b31aa156688a3654daaeeb08b693f2fead8c784284296a64d611473365c55b06996d64cadaeeba8c69a50e32fe2fe34a6d4c9af62febb9662ee17638c974fc5fc9fab66aab231e12a2b6518ac98f2d412e5a96e6882b66385d4c69325d8c797f28c9510a0d14fcb532565644e7))))
(br 160
(br 179
(k 9 14 0x614254b31ae32a6687099e18f2be33cc938c2b45a82b4cf169385750679de3165ece165557070ac20c930a708ed21455ca510e708b118633c214c90b71920ca6b8649e25e85f99a0c33bc14671992528448a519e3241924297e10e10a678c325ced5d433c0c933d752d67882e2ba96e718b685c5756d4ed2d4cb0b517512a12a4b85996a7085d4a1057aea5a99a05996ac599b2d66b8569952c22140cb2d4ed0b53357533c063b12ae85d8cb25ce10f135c67b0a798ea8664d0b6aae8b8879abaca83c431e788c95a45faaece8af8b5aba6ecce8b5b26c28685d5061c9d614754956540e32fd850c3b0a324976f430ec2b6a0ab9876f4970bd9f6ea84b9a15a438cc397e3aa64b3a16e5ece31f63cda11a16d42fd6b1a163cd483064bb0ac48429d56555d5843dc678ed2d636a2b4754bd99e17ab496a0b52d66b86797e132659e21632fc614cb0b538ca515716a2fcb316b0b716963d5f1867d8664a50af2de2fcb332438c5982fd6317a16a31d5318f3422f57332c65c718c7b0a2fc5a5732aecd85b85f8cb45c55ccf1e6c5858cb73ec975d4d5)
(k 9 16 0xb4aa61c22f47697b0ed2958505d4e16145a55f5ac326c28c2aba2be61425d935cc5cc2ac62c63ccb25c34dbb615530b6aa60c315a5587d8f7196af8bf6142fc9f89f8c6b0a7b8b35756b35465416eca99a60c5ecdaaeaab8568bd01365e8a33ec4a9ee3066b9aa1722b439c778e12f40853ec6b97a1ae4a992ba8af86bb5e5cc32d1f2d40b7254d70ba92a3559d3341967086585ac6b2fc15665a3e558a313a32c2445197633e5f8998a316eba8c73ecd511f33435c2f4e105e9761eec297512a1f6638c785f9f6519aa1aa5a85a8d533569224196568c293a1753bc2dc47ccb3845d4659ae5e829c6b9c25a86bce319f3ec3dd1f0951ee17abaad218b0f747d5318b57d8508f8b99f65b97e6a83555d2ea0bf5d58b0254e346c658bab161ae6aad26492e17521438c518718f72dc95046cc95d416f2551b1465a82a5752b412ab5b0a7087b88517e0e71c2ba92a2d4bd065aea2d4cd08f8ca98d11f6149560c28e4789f1472bc8f899ade14763ca35d43847199a12638c574c916e5acbf354b300dadabaa5a8518c916a428ba86b9ee5e85d47090a1ae5a99a16635c244c79c60a338c598bf1ae49871a8e0a338c5f8f72dcd533d61))
(br 157
(k 8 15 0x17eab9891aa2d63ed671bb15d3543c5570768569e20cf6543c43b595354bf1c2abb3a1a608f6743b4bf3545f4ef34dbb3bd9d1c26287399d19d1ce5f9aa37612ae6b2aabab633a34aad9956442365f82fcd556c7385f9a6c28718aeab6694c2af20bf55c1c6614674e712130ad29aaadafeb48ab83445b8152beaae678ab966788e10ceabe718fb59c7997f59456c51c604b797f2b66a9ce19e182c0873ab60c93bc2d4e72b6b2856b0a066aae3ccd33157d15b1ad63434c34c708e72f45c873982c284a84a96e2ce102738428b538cad0cf19f0b52dc648cf38cc10e31923cccd6541a74848d8f31f669859c7daba7098a18b23cad87196b2fc5a8c597f2ac32a6754717e7385e87b8b597e1853dd6f0bf59c3dc5bb1eae9f6095195574e717f2ba71871b1a649aab4835ab48be96a0b5604c68b7594e31693ec5fc3555b2fc39d8557d61)
(br 159
(k 9 14 0x354196b2b3615a6156917e61d6b0b585596b355470704bfad239c649aaae81c2b5996b2835c6a87b97eb5a3eb981da5fb1638c32c1967697e38c3b43b52f1164bcf72fe64c719aa64ae61ae2b26a9e23162fe6a9ce3163bc73817f2fcab6ecc59aa18b0d554cb9a5e658f3236b4ada33646c66c0cb6159b1932dd1b0da9a26156b3c45a4b5aba17e2dc6742fd8d18b61432c5a467b0a594f11c29781c62d4b746d930ed6245b42fcc6b0a2d56b57d67065833a6697eb49da14670835d6916532cf10589593c416d3c56b2fc5c4e705646958338ce70c28cb3c56b147306574b59921ce1da3356b16b624bf5a4d515d0cf1c2058ada5a9c6af867828e6b98338c6784a9da3bcc95a40d5183325170c2abe679c65f8678668c90a933c2ccbd5942d4b285aae2d2867b2a0d55658506b8b318959c659aa17e6786a9592d658ada0af96b354bf1962f4564cf0bcaca5b4694d532a5886486b8b3354955a4f146d5b)
(br 171
(k 7 15 0x1752b202b57534d5b05aab673afaa38a3abe33615a2cce109b09095a698699c2ad8698b116a28cd7060d952eaad9e204fb06ad9ce17f1753060951a6c18b119acaab65683c4ad1c134d6b3bc3c40ad62d672c2648e717e56d335a40e11deb48b48ef60d952fa0ef5a467aea648ba9e22d2484ba9a61de34c76ada17f56cbd9ce136342bdab2a382ccef1ce33c658bf4bd73)
(k 9 18 0x32d6716d56c196b38baab61962c259cd504b99670865ab635c2ea59d5f38c2c2ba9deb499209799656d692f25b4f102d4d14bc19e5b4e71821de3ec186ba8c916a738c107da5ecaad2b98af82d56d3c45d41ae788ca8c3aea678d35b45657d0e32f62f6baabe1a512ae08698d719eea83c5752f56917f19a5d55d46d5b06487387b92f3ec4d8d72d6d2816e979f6ca8684d8b3a0c9674674fb754675f15d5690d70c90c95fce30719735a45ccb307197b5a45a4b35fce71770971662e64d9970c912271ad20b526c5fcb49c6609f6b68cf9910a9b3e724d4aea19e1a73ed9f5ec60cce96b1c10e34857f1a16946859d43433a69a4233a5eaea17a21abaada3aa1f639d0d65569067da35a4bd9756245ac2d6b6b0612ac892119f5fcbab0232217b5d4c8ada1c63ec73b3a33abfab22fe2ea2fe4f9f61465fc5a58939d5d56cd50f10b59e21e25195d078afe3ed593551f15b08538c7784a860870a36b4b2a1c25a4c50f735428c19a5d4b699ead8adabe0598d75a51b2b670835d6b3dcb50b991f38416a679c63bcab047aea47c11e67caf9aa32a2b65a57546ce315b2d6b98709ae1ae5acf71de6985ccd50ae92a56417f57583181564d515d2d23057556c3bc2d4e30979663042fe2cdbb355732ace717d0718689ceb69821a61a6428991522e46881a635cb75a4bd0b490a6086082cda10bd5a4bbb1e2fa166739770e75a4698b99a22be71b5a5aaea18130e182ba96ada834c851a230435c71886982384b5654322166979c262830c478b713e7b856d9f28c5cc25ed79822eabb897991306306755750f758d6963c2f44e99d1890c9674644c1ad2605d536a19f5a59568c6445fc2f43685190a6558317f1d960d755a425eea9b105a9823b6b4aea605730f758dad060c3aac1982b49ee16960c5a55b28d5d354fb58547))))))
(br 134
(br 115
(br 156
(br 106
(k 9 15 0x17b56c684c9ae626e61c1e438c5b9930e3264b55cd851a12f656c33c59ae62e609a19467cb996a154996159117b2eec684c95f30e5cc12eac98f15b33e16658c970b72b467d8f6458518f6941832b64ed7f0bf5dd910568af645810b531a245871d5091684c6868c990b7245a51593025a8c795eb9b2ab08c29612b605bb426d46859535246ae62c233ead8af98f5cc28c6855b60da557418d6445197b154224588796e46e4ad9372244cab20c7ae6aca8e2b26856318f30eb08ad8b992e33d5317f2b6af8248ad8970972cc991472e46e4790cf2ee61467d5b31a448bb95b15b33d7b154b51632a619f2f6c8864499162614b556c35eada86c483e8c49472e62b6a19612ba57d7b17b16351c2fe7199356caf96a1831762f55b67da55d40ab146306564b55cc564c685aaf6c38ca9b956c28eb08c1ab6d2b6e32617755c33d471634fcadb6ec88448195a52c45c8c08acb723c8ad94764451c3b4a3ab62b6ac96aba8a394319156c2d451cac8da2b256d855cc2cca38a3ab6bd95e0fb4fcbb99302d4ed21d5b14758c3ed8f57d6d)
(k 9 15 0x56c2b45f90a2645caea2b22fc2fccf27e13623c1324dab228d5b2d41752c59102b6175852c48515a3287511a16661433c2ea2be2bd6d2c415ecaab2ad85655b6148f043aea614ad1731ad5b4ab95b16d35a40840840ab610257b2a2da46858aea518bb8afa7e5b96a688564650ad89731c12e3f97b1463283295b69575173067abe56d6d047ab6d28978689462fd6105baa6585850e69370a3132b9b0a30ac6ab228651c2cd852ee0a11a2b98d733c3299f23c4484797b2bc57c7b08f5fc0d12bc8f214344a356c5dcbf5d4b50b30bf33c245855f4bd0ba8c8b0aa98265735642b5610469862b55b01b4c356c8f0d712e5b8644d28c8b0ab08bcab62c2beb622a656c2dc264264b9ac6caab20c1b2215ec0b2a2fd6108f13754ca19590ed15e5fc1d47b56c56c6b8cf2645baea0992cc2b2b999ebe96a0c3564bb82c47795f2fe1ecc315e19530d5956c15a15a3dae60f6ad99e2b25faf616617e5cccf049b222c55b55ce5))
(br 161
(br 178
(k 8 13 0x14634a28cd509f9462625d8af324324325a531c17211a688214d12f4a30d13261f6b78b7af609b3258b2fe5b82e45d8af3242bcdd96e13644c7bb1615e1af62cb718b6cc3457f5d425cce8cb97f6d559355690d10b49762bcc917f28c16e9f9aa09b1665b8598b718f26c559a216e64cc70a31760992e47b0bb2cc2ecb496f32e4d9929782f53104a8d53240952ed2f2fe5bad2262c7aea2d216964d7f31e5dd595cc1566384c8a307703b9af2dc491752e632e518ba38c639662625d89894606d4fc5987b5cc990c70b32dc4b8c68b72ec51ac24a99239418f28c850852dc5a42cc8516928c8d08d2b611ab491e688718979931935bcbf84c9896bcb319716915ed7862d695fcc792e16e27c2ccaf2de63d770b71692ec4d84d95e2cd3f0af27e5fd5b35591)
(br 182
(k 8 13 0xc75a4b904b8d318e5b86504d992344a32f41a2ca81c4a304da625bb8a1922bc3457f31e0fb3443b8a1097ad24d96e09797f5a4d11a647aea040a7e1665e89f84b95e5b9a212f5a43dc2e64d9469f85192e17656cb33241752f56923d612d42b64fc25c5995b69428c2bc9709b2ccbb95b5d4d121428cac99112f58c2ac2cc9f1592bc2bcbf92ebb82d424d2f18e598911462b2578c592ec98b08ca8ab1ee5dd731770b563d9118928c1464daa630eaca7e2ea5642a6625936455b1131474bcac8912bc519131a10b32bd2f1131534bcc917337eac9361473dc54d2f2e465454cc49477945786fda115ed6851c4b96ec884b8b7564d113f0af27eac8c58af0af3165b8bb3dce312f1af324df825cd11725787b5735fd755a4d5)
(k 9 16 0xb0863cb32d264818f3253f0b99665eac22c2b48b495a1532ae64932132ac96a2c2564e50d0ac230ec78bfaee2e63423242ad931c61125bad2a984bd695c45a55707d97f0af66d692ee16a12ec385ab225a4b3564d504c9922f65a85a86995a2de4fc568a316a64ad219215a72ae20975a4569a227e5ecc9973055a7e5bc572d45ecb70e31365d85d97b2cc11a2543c9662444b88962c16451c7911e2cc688952bc2f65795ab484fcbfab26455b35431c1a631cad1a531a5989f96e5a4519922ae2d25bc6ad731ec7142bdaf2ae68851b022ec324b498e34cb50d116e728c98b7ad22d24b82cc9f1a563c57aee56c1732d49b16616651863cb9946564e316e64d3f355616546eccb8b30d11c6cd8cb9932eec385a9935cc2acd08d098f5cc12aca8c99aac884b8d79f62f61a65ab0e1872d4bd5dd610c928e54c5fd590c766d5b04d8da8ad9125683a97216e2b4953b41725184d8bb2dc2dcad05a9125097a09509b2d4578bb1ec2ec9705847b4bc1763eccdae638d7f28c14626c971661de2e266d2f1ec1d4af2b4c90ed0af2dcd319909715612e5197a16e32ec98a3b5e15a13625c856fcaf05185592e5eafe6886fcad8cd8d799b56cbda8e578e69a11c76b45c5b319337eac85598b5dccd8215991461472dc325a13363d95738d7f0b7326176b1866ccb93632e5585cd9b30e5d98b25c6fc2ad9717659a5e6aad216e5a426cb50518b517a7d8b88cd9712b451ab616f25e6385e9760f612f1ecc72b5630b8ab666d573242dcd34c575)))
(br 151
(k 8 16 0x30e5a4ef136063ae6b18679631aab68b1828c5a9bb2cda15841136545b42b4c93ecb50e12547545cd6d1de1830970b72d5733441d45ecb5324fb07799e31c3ecd166d750fb1a116a2bc66c518972dc2cdc73aa7daeab985fcfb0ab1831732d4bd9f659ada6aad2a395f016e6ab2ab98324fb2c60bf1aac5abe54d6d0afae63ed650bf0ab0ab2fc594ca859a8e2d4ab354594c91d52fc345a93ec3545bcc931e2dcbb5cca98344d99260853442fcd56843ec1f62f9aac781fc4997e5b86a87d96a64b16b0a7e1de2c630e7d8ba8d0adabd9661aa37238e65db539aba82ccd517f1c75cca985ab36baadab493f5642f6a3aae2fe18d2fc67abe2cc166c285a8e29653242fcd54fc324cf64433c729855f53b)
(k 9 20 0x16632235e5fd8b04d9eeb981365a8c91cac59732fc2be5f9ae9f8598bfa7eac85ccd78ac9ae9faa62e616a558b98850caad20c95a57512e5a9f616a9d8e551c62c2e60c928c5745a84f97f1deba98e0a35d4cf56cad16d5ed4716915d0c916a344638bf5a5950698c198ead8be98f2cc62c28d9b4c57505aad211634d312dd37033cbf58416acab2217f5dc5f96e9daae17b5fc6845ecbbaaeb686783245a96611366cbd851ae667adaba81af66caf0d097b35afc8d6b9abf82ad9311667aea1c60af69573051966bd82fe5a9c618328d971d55cd750a32d45e851972ba89b0e32ac578ba966675bb0bd2fe3365cb12136abadab481462cda515ebf9951915b4674d2851ada146695cd0b6ab25a82d48f19b28c5cb221c66fc1e44ab3625c0e36ec5b0cf2cc64946b48b98e689733a66d69322c9aeaad8c997307182bce333dbb1660e360d7f0cf5ccab15732614664ccf35e2babf8af17557d5b18718328c25c4faee1955cc5cd751952be146bab06b48bf8a356cfb58419f1835a573574b187baca5642ecd58fb0ab16eb98718b7136c58648c5b1e316c99872fe10e04a85e718d763c26cc907b2cd7328cac8519a72ee2dc16e3258b57c69d632fd6105a58357460d651535840b52fec992e3025fd9f5655b4fc67c67d652ae5743245f815ec99662ee5bc6557f17f6353f0e333c28c64ab619f5658564463412eacb0aafac29d86d5530a356c5dcb48c182f48f326adb3e0bab06156b193b6d44fd9f5fc5a4ba8adb262b659ae6ac857cba8b313656c31e5995b6556955c5dc2cd752b65a4c485195b55d5d4dcd5))))
(br 155
(k 8 14 0xbb1a6c78ed0ed3165baa60953b55b0fb16e186ca8b19952ac5dc1ee7dabe16a31adc9912d2c1b0a19f6142cd8d4ec6144485888956c57c90856c4bb9acf8f21dab995b0d754c972ee2ccb5057ab66482dc9b1762fc2f42f48912a7083ec893dd695d55917727e2a62ee56cc934aba8c7ad26255d0bf0a716e2be5f8af84daa64f95b34c2dc6a9ca18b304ef1c206a9622cc354c134c5fa76ab8ba8708d505d4e116e13e1b527cb9aea32a5b856b1a769a61952ec559dea9ad20449a67680d15dcb75d4e105d55b34c558bb2760d131c5baee6aab2a185d55315f56461427d5330c2be4f8bb95b08d16a2be478c8932ac865559294c31530a50b55645f9aa558ca8a9b0a16aba8c32dc264cfafa728ad8a11752b6565773bc1792ba4a95930c19156cc30b518d30d592ba6a83553f0d55dcbf054cac956bb859d7709f54c64d5f56cd33b539)
(br 105
(k 9 14 0x16e2d638cc11962deb985755b15d2be6a816ac29c656c1aad29f62b61c6af854895634634ad64457460afab08c685f8585892cab38668bf594cd33c5e862962778b51da60862833ce556c2b6bbac256afaaba761820cb93e5bd5b262b58568e10c14ec1124f8973557706a982564b296e2623bc16e55861cab2bc594ef0559dea9aee156b5ae623e2bc2b4ef1593b42b615a708594e15bc9f1ee1925d4b29deb58b788f0af09547c344b9aca5bc5956b3847185d5773b4b706a87096e0ad5d46a93e156242112ba93e31a5b9dacf8197654c11752b46ecb73b4384c947c65427cd51dab7825427c5688712a305750c1594c93bd535a5430ac823ce556cc309154c19656cd50d53055f17d0e557c9f032c71abe6a95609718215f21cd29c62ccd50b3394b70ad9de57cbd15317557c25425c44ab25d4224bf5dc57c5f9827681c6af856ab65a8af98e2b219b39466c5898ab395f55c22c55d5b2d60e32d5590b554d7333d39)
(br 125
(k 9 17 0x3056104a982b4851d5b0953045aa722ea989ae19616a51c2de5dcbaa8eb0a5e2ce1595ec5a9660af564b395f2945fc4eccd96b67c578cfabe13e2bd830af5ed5b4e4e502c25a8ae92a60827c2d5473053f35ca19921434ecaf8a1a8e28e5b8a395f5d4e30c992e0b68f65a8b92be695612ea5a4c104f95f304b083aad26186091a2d4649a211e654baad2d7ac22c2bb8b0897644b70618b75857f06096e16d18326c16a448975d4b75a426cab17712f2feb4986b9a8e2be0ea22cc9ac22c230a156b0b26176dfad6065a5e57dd528e64d732ce9f81925acbf16eb09590a35742beb58c316e565854ec17705f28c29569594aca5e16a2ca5fc971652940712d5612ca608bfb4a689731922fe998ca91228e5ad6117f12a23c304b914726d751752b5692dc14a12e294870972d25ba5e0874fc5a4b75accb50c16ebb8b9859aea166b095d4e49d867d6b09f57c2c45a8b351c9984aa76ad85949f0cb176b089d8afad65f97305ac7f12f24cbf176b3a7e15932cb295b0b29595dcb750ce515f05657f2be55a7e1465fc1365a8499466b8b482acb52d2b18baaf6162ad91e2be5cc0a32cd6d2bebf8b9860abeb096ea385642dcbf91ea38a395663d43051a7e16eaf88f15f2ce30aac97e9d9c66a8ac92f09f18f2e63241a527cc896932d6b185051acab98c8ad66345ac42ad25da5eb0828c5d93e6a8394b32d225c2dc619751610ccaeab9ad2051aeab9ab29782fe4bcb75a42ea4fab616930c5a4b70bd2cd61355470a30b74bc28c2dcbeab230a97ac29d85dd2f2ea32a16e6ab2232416ea396b17525e5d85b92f2bd690b5ad2c68b085b9aa2d25842dcd56545844295e2b60c928c5dad2baab20851aa5d8538ab13e658c8852ad25b8a90ef14e13e29d3f0a52dcad9460da5ec4eca32bd6550ce1)
(br 175
(k 9 19 0x4ecd516b0c599e6156119935e55c2ac65aee15733c9714a9c9ca18516313a9cab219630432d772765a5573b42ac2a4cf18216e0b7355614ece30b08cb0cb634e50d28b72d6b08b196b5b45ac6344ec5b922b09ca2d616e7b88759cd50c10346d2ac29d85599658cd538c5ac6e44e5736346356d1a52ceb49da9f865831635c4d85ccb732d6118559d3f2ea2a617e35d6b5b4585590b0ace9d85b4b59aea39aa0bf30465838aba8a3ada564b114a5f53916d55c3167b8932ce2fd3f2b2b09752ae1752feb696151c2c659d750bf6945656d4e427e2ce2fd855845fd594ecd538c112244bf2b22ee56cc309708756c1aa34a5e5392faad986ba86a843821d3f16b2fcd50bf4ed6161417e9c89fb1a2f25cc6356156438a2b6aca7ec2835e2f63dae659c3555b4e4abaea679ca11317e59cba84593b4bccf18e38c5b419eb68b697eb58b5ab25fc0e351d6d2b6ba9aa0bf5b557031a6152f17e6256d4fccb0978a9aea56573065aeab38658bf2f259d7d1cd34aad8678b3b520d52fd7305fa7e6589b2b60cb5dc608d538d6d4e4ed2d47085b844cc30c726c6782e66aa7e5f9da14a16b1aa9f9da658659ae0b3855ac235d3f1732daa38b3a766a812e5857316135d3f32cf70bf9aa2da1aa316e2868cd55b53f28e1aa9d89d89f96eb2ac20ed51d7538cc9)
(k 9 16 0x16ebf96735416e5ad7707b8cd655530bb9ee5acd55841aaa9870ac259d2f033ce30519da658ef0b29822b52f0ad5ad534c42c227c4d95b35412e659c235c32c15aba8ca92a609de1de71a660caab65683bd9b5d43bd2f0ad0caad638cb758456c65d7512a58456cb09c62b65acd70b53b4c116109fada7185fce356cd551c354608304cb65c654ba89f15e31cad0cb1753445d5611752b4e10ab0ab2ee5b8668c596e9f853aa67185b877056a5e08b25cb732c54ca39c65acf7045a8e2ac12aba8335470ba98225d536546295a2ea12e31c13eca9822ac95584ef50c2d64bced195097b1a2ae315953b4cf1ae1aa1ae1de33ca98568a366d571aab482b4e1099982778679c63556112f153186708b49aa35c7b82f65b9aa33ce312f09530454c978508e31ec951ad22c55982b49deba816e62831c9b354ed0af1862acef060ac2354e35b54707b982574b682da7bad61ee02fad67b96eae9aa05a4c13bc708d55ac5acb759419638d770e30e354c6a9460cf38ccd0cd3bc18d54cca96a1762da2dccb04c9962b44a9566a85585599633c5baca7bac204c8c538aa99de0f73556d032cef594594659c2b0a5e9f84842752f2dcac85baea21c6381ecc70cb0b72ec51aca7082ac5953f5dc1629faa671821c5b8952ec54c25d3f1462645b44b90e25e5299627e54ce33dc29428e54c60ad22a6b0b2a5b44bc254c11532d6182558568cb4bd695d454c97aca77a86b982d6b483bd9b2e6ab8898b99de978768cb8d71da5cd750bb8b133c5857538c5a47194a60a8ebe81466a83dd6b2dc5ac6352f04cad64bcd5584156bb86a8649de3b56b033c649c6bbac2064ac277a5eb4a7e4ecbf))))))
(br 122
(br 182
(br 160
(k 9 14 0x2c21aa585750cb59c2ce6982bec28cd5d4ed05a9965e8658d31752ca57c8f9566a8a18b09432ec25ec3b161852ecc5aea3260cdaceafaea6592ebb8af83b4afb0a658448d52f415ad68ed16e2ee51cd506a8225a15d4c4aa616e3365ecd551cbd50c2f42ea5e9921431ae5e8c292e6aac21921671b5c130a79ad20bf5ac272af96b59c1e62dcd717a1926685f847cc5972b884b97a6aac29f83557b17a1aab296b2ce2263dc2b57550cb58bda5e28c659922f65a46b9e60da1465c85689d61434cbd355610568cb25e5d4c91561a65e82f45bad22e2639aa1ae79ac6598b192f18f4e458c35eb1baa35ecfaea2a666daf14254cc28d09532f5755ec196baad21752acb597b51c64d6519d2d617a5acd52721aa97abe316326176baaa62d22d415abaaa62a65e9961933129c92f1af5d4638baad2b18cfad65ed670d692f2e25a85f92f324214d51bd0850812d5ad2ea5682b4ab19262c5a8d51b423c558754b917b6f57106d10225ebdb5a6682fc569aa2e58512f1760a3204724ad5ac2d68989717e1ae5a98b2442fd7b0b532c684324ad5d4bd584cf)
(k 9 17 0xddace648f10f12be02fc5e9e24f8d3066cc9b866443c59f59c1e2b3850b3ecc99eb585a8bf19e76a72ad85ad3900a359ccf0b399e2dd915ad393c44e55f2fa5a55715b0ab99e19e978469aa57c72455aee1aa5ed6905698e3363555756cc916b2b646c9c8b495b15b47c56cd73542dc47cd51391aaba99e788ad85a86aab619e13eadaae2b6b499a0569aa324558b75a45a4b596604fa3eabab61aa2dc67d6b33d130b71aa7b9a6a38978d68bda5ea386b56163cb5965157165635770ef16e19f27c568ef54c334f30d51de598ba8bd9561aacda8e1961aaa392eb4827c77aa6ad8156b49932ccadb0e28e19b19b6b54714716f0cd27c2b4f735448431cbd067d7519f2b52127ced1c651c4f8f767cc591f2de5b88f8569de19a3dc9f325535a4236a395b2d6c382242dc658ad2f569027cab196b49920ad16f32c9f1692cc4b859d692bcd5051c669de2bcb7ad259cf35dcd308f15b35c2a6b496e2f415a54d6919d1695d57719d2eaad9922d61a631c2ac5b996bb8bb96725c47c578bb966c988b8b711b0b35ec5ecab51ca9ad20d751d5b354f150c2dc03695a16e35ca3176a9a8605c86286d214a354cd51435943555b03ccb53345f8c5a5e2ca54c3552f63438c689a31a56843548528d611ad0644d1584d518b2ee684ca85bb762a6d696750c32cb39e6b49921960cd35432cb72fc19ab09c61aa09b2dcbf35c46c9783558d5ac64ace1925084bcbf12f32c2ce9c9c6316b082dd612726b96aaf85693913902dccb3dc5f8b5ace6a8a18ad2725ab8619232c049ad6ad97e17e4d86b89b17e5b84f83f96e659aa2722dc2c4d533d9f059cd546c1c562d5350d693c53f))
(br 186
(br 160
(br 118
(k 7 15 0x674c58e699d33c3cc528cb16b336226d0ae6abb3654c54cbb6bc33654ccb5a47545acc5ae2de99e2a611254ccb5dc15a2e444844aeeb885dc89142ccb221736bcd0865993342af9696756718b0678f32d414a65abe19e5f8cd865ae64b8a159d85025cd50479aa558bb97b2dd5f0d516731d53044aa659cf32ae9b8b3859ccf0a31a65baae1126686785f84498ec29aa8f8b88ab17a1b52f433a44ae20896d5ad0cb31262dcd5a416a658d529543)
(k 9 15 0x3245c4d703246bcb559d710b52f65c56133c16267b3216110e294cf3942ce679532c20c897355ccf0c599e6f5615f45a462c54d670a9acec8b7a18b2f6679935840bf1a6ab8c96f53119128662dcd5c44c4b3b3209758423e5846d355850cb0bdac217d31eb0b162a657d1f0a9b7a5a45ed8559c58c65a626789896719e798b08da9615a498810265ac20c758d3133cc96b4ad0294cf07162c5b91f25c788bf0b9abe5ac8f86fd5f59d851b123e5849516916709747d5f664d50b499e33e2beb496b16b59ca39aa0d56655734cad1991312d22621463542ccd31b4b4ae22044c49504a94a2beb4b3256992ce81a659a86649322b45185a4988d71666496e01b49950cd33bc34cc71ca099394395311a6658c588f96757c69416e6591f25c5faee143156588970da2256904b8ab50c63c4994716eb0824c9959c588892ccd506155f15f55d1f0978a362c1ae5b97616e16a28c1ec9720464996b085d85db6a1126f4c29962aebe8cdb3a05b99631ec593237a40865992b0864864b3abd855db530ab5ace045823d7d5ed634bc316c48be8b117eb199616e32c59d7b5ac2e697a8e9899e5e8286699e635450cb189796b1e6b38978568d551c64cf35842ca2e259d9d50cab82e4d50778f62acc917ab0aee5986746a92a192585ad19d286b88a1961089354224cb2f56906aa3e2aece83c85e9921e62b4519021aa55ac219b55cce85dac219b2bece8afac2bd8d09771916f56b59ccf1651ae6b4728ab8851466482244099628cbd1632ce2f608365cc597317eb58e2869ad656aae678b396b3160fa254429922c433c892dc2f63425ad9955c2e2ab99234c33d632ca2acf34c4cd))
(k 9 16 0x3b41deb3877ab664ad215356c31aa9829c658d096b56ccf2f4f10a50cb33c6746445e9993b55b57d390ed13e1aa56c634a50793b4b086b834d5f15f31c4f8d70bb156479aa18e34c2e6224bb316668224d319a59ced3cd6954d371892fa63c9883cc6a93162cb72be54d5715b1ad5841ae6a86ac98b5a35573046c66ac2d68ad91b1e63546bae20d72dcbd5a4c916919a19a3555b06aad25e816e66aae989e22d20b75a46aa3e1531928d8679712a656831459ad22f4d556c35ab99690cf2eebe85c4d52ee54d5b584989a6a38979311315942dd71334594a3b5a1ad2ca669de1533bd8d0d69711eced0cc99a0f67695e07b3b4bd0ed1aa2a66b8568d725c9f5a44c45c438c6a95a0ad3bd8d0cb2f42f46d5713b46bc54ca39de5fdad5a59b1611712a66b45e85e93eb4b0e2ca03d92a5e8778b8ad60f6a98a395e56ad206d15a23c0f2cf8cc9124fad204f912b497a6a866ca382d65d93ecf8e99473bc192568b713edfad27983366fd470a39124785784496e8f8a39533bc0ad35acda8e54c224cb27d693b40568d566cb8a8e0bd225535a58734c2e65a421459495324558599691925899a1c635a1a6989925681365b8ef344668cb098aca5a4d32f42b4528972e62cc31d5b0a361c0bd51caf1b334217aa3afeb49aa78856c2ec64d5b30e5ec3247685296ec5ad2a98a9b36262c785a4d50c91612ac324b72b42ac3d8d53342b4669e62d218e648ef2f458cad9693b5774dd43))
(br 194
(k 6 9 0xbf15315b4e4f105fa7eaf95f4fcb093b2725a97d2f5651672fa15a3624c95a6789d05f4992fd7d794695ad244cf2f46aac23b541)
(br 198
(k 7 12 0x11f0deafa644a989c8c88c94fc1aa8db3aaface0b599219a1325e9e2a9a62192d496b3259d0c92d5670d317a6496e45cf725e1561a66a99a14a1923542d669ae6bb8648cd4c4f150d650b3a761894c4ab8c483c4d5192226b8b9a22632466889ae2cea860d50b59ee6459d3245fa7eb2ad206785e96e3cc97a7e6482fd570b9b5e59d3f57c31667afa5a561)
(br 190
(k 9 15 0xf35a40d79e267ace2b6242678699bd3122d5675a416733c15a6799a698bd0bb9c62ee6999205697172c595672f66797eb0a76ab8bc85a4b70898ab0ef4eccf34c2263dc58c99b5a598d6ad22ee5accf25e64ac2192169484d3236ad8699694c5470624c599a056a6262ccb1ca0f134231c6bc265a12d41d52e6d0b12bdace2cec58d88bd8ea96ac48ad4c4cf4bcb5ac61a63940b532cc90b197b324b70d73ccb305185f91f1ae5aad61922d42b4cd0a32f40bd32cb50b70b7234bf1bd1c54bcad081334e55ec5ed93071b5e16a6b82765ab4232d6705a9956c463da562c63862daf1af6857b58ccf023e5b96734c5acd72f56958418f306598e317132c35e64833cb32fd7b58433c3425ed732dd1f0bf05997a25e37a7299eb091f62c0b5264c90d73cc1323c53b0f15cc32cc88e517a9dac216332c996843423c5af1af5cc2d4669af2fd7b199132b58728bd19ac58b0ac24cb361325684cb8617a15a72b169d8cd99631233634de35ac394518b08992fd7b6f4cf0de8b54ecc584ec5a96e32cbd5a56703353b5a53755d41)
(k 9 15 0x1411714ec1ee6aa861e234c688ad9921a6a18bd8bdb5a19250d71505b106a9661a25b86a98a1aa5f89d93934ca08af8b4a8650459cccaae64bda2862f650c35469aae665410a19aa78b7a0a313f3555b16150435c6a82ecb593b3dc9799234d43242d284fd5f39454c352b3b62ab99d2864e437a4bd8b2dcc799e2d66b8b598f34d6150459ccb272a993b27e33aa09430b399e5ac4c8cb56cf113f11f1674bc59ccb2b655c2765a844cb75042d4bf196b099eaf84c4a1b122864ed9d5a450c25497b4a0aa1b4774b51462e85986d09555c59cab96b33c504a19ae4c89f8698b59aea09871411aeafac2648b08de8deac20cb1a6448b350d410ceace09950dbd3c433a78ab61411b450c9fb4ab989d804b91e5b9ee788d350d69354bd16919e4ec13b27e8d9922be678ab8234c950cb76747986445c59d4c45dcada764fc2e678898a821e21a6798ab5a427c5b86b94664a8612f33c205316245d0c98b712f5cc2d451a7e56caf99228216a3cc8f14606b8ab204b98b9504b733d610cf9610ccb3a5a5735040da19251ac29f85f8c905fa76b5ab60ab5046986a444b4a16633ab9b32624f116b04a8893c4b70b32ac17308d2dd99674c90b996e325ad5a543354cd))))))
(br 118
(br 174
(k 9 14 0x629463042bc668cf18a18aabab619e59c4e53b0d2a7260abe0614cb08f35466c6a98ab5ad29f83054713b5f4614c53768d8caaae16e38cd5046cc5306b6a8eb48b4862862afaab860862ad22aebaa8ead86685e4c519ab4a622e655c0bf18e6299e2ae60ace56d3934c51c33c2b56928e6283056919551d5b0bf2ce2b6a39aa12a9882b4654951673151b1aa18a5cc17eb491f2ce6aafe0d52fcb99675ac46d5f4fc2857532455c4fc355570638a3695390d51794e57556c989ce18b614614354cf5acab8614cf5d433c5a45d4cf3545d585048977354c2ad6b686796b1a167c4fd830c59a628c34c950cf30617e60cd55ad8504b9aa2f45682bda15b46158b5d412a69b0a33d1b1a75ac60d390bf0cd33ce5185342baae68f82fc5b90a3941c233ca118933a569e612e33cbda72342ab82dad090a19b67c3257b5dc31c518f31a15ed855d412a5b8af051aea16e5ad3f05ec8928ccf2fc5a4c9336d096d31262cc299d18b5d462d5725cd559c30a56844d851ca3351b1853cc2b5574c54113f1415d423eba85ca825a5850bba822b2bfb3a2d2c480d52dcd362c32a9d8c52b433ad082857d5ec5098b325750c59926a8c50b717e39c5e53b5a4c117b3169886a85f8c139c2fc63b362ea304c356d570675755dc2e6675772faac84b8c12fc3165f9674fc694baab69c8254c70609855645ccc2ace167614ad1850ad31660aea698b9855d7359cba98a18a27cb389711e6a83048302149b3058b0558a15cc27cc11311824d98a5d4cd3cd37)
(br 186
(br 160
(k 9 19 0x15f0c734c57cc346c31eaf9968f80c347cd5316a9a6e2be47cb6ae60d51e6cd98b59c1aa15654d4331cb9863ace2ce58c57d3730c2cea999601365babe6a86386cd5f2d4519968f847d5f3169b8b597b0dd9861aa5baa6b3b0a5282dc50aa657c1cac8832cb738c25466db52fc54dbb59ce686a967674cb85696762c354b3a3e32265cce871b9a17a394ad0ab0c79973764ab221bb55d9d1963a275432e6ab6a6757115719154dcd0af1de39c658c72f48950c31e225d55b454c35425c5199634cafa3e15347d6d0dd96b54ccd98b2f6b3b0abb85086aa6e30a8f8634ad03bd536d57350c2ecc28c29965ed670bb97135aa198526e31eb3b3a0a19920ad2e6a191f2d4810568bdae6a18cb2f435a56ace31ec2ada0d31aac58daae66744dd85065861abec299d1575cc54d8b47c62c34dbb35a58c33a6d5716954318f18b097ac665b6a2a663d8559c3725a82d5b975434c5786598e2861964299a5e8d50cdb72c2ada448b198b33a3163553723e18f47c62d3761463cb18c917ab68b98daac60c932c5ccbb1bf12f6d56366c66d851bf19263cb1b16b392e23e39ab186a98b4dc674b88cb39aa18da8b19963556711f2be4dc32cafacec294ab4854ce8a3e3a2042b6a35465aa657c1762a5b558d136bc664a98e6ac66b58b1576742bec78c798b15aab85f8e30fa5cc6c4ad58c214c90d787185f9730d538daf58c89b3635e2e6be99731ed785eaee112c98528b515a2f56958ccb0c933658cc79932eec585fad6065b3662ce33763420a332dad5cd536d43246bd630a91ca56af619b31eab8ab97b324ddb3ab383541c4519962b432c5f8ad57d1f1531533366582d6c796a8997b59d850a996a16a0af1c65a9423245ebaa10a0e32d4c5902d6857c755632d458d7b2a454cc5b0a2be1532be448d695a0b5146a9b0ac7a3e2a62f454dd5032ccdbaa5a8658b55a5631ad5ec22632d8f615675b4cf)
(br 156
(k 8 13 0x326af9731e21771826397b50cb3878878a8619d176315770bd305370ceb26b985eadaac81e212e2959116a4aa6e342b981466299e0cf5e55f0bb4dc69acea985a85a830cb597e18673b461ce54d330b50b52fd67394578e3137734c88718af9a64a8a9ae62f27396a19630c6784f8812ce15326cbd31cf11670e72ce788196bc96aaf85e55f0c359c5b577644bf7542fc7542559d073b3a729e20a518a5f89569439d915ec644186af97e34c7385f85f84f92a0e26298e12a2ce314cdb761cebc9a528cf16655b)
(br 180
(k 9 15 0x242ad827c77ab62ce7199206993e3bd8b1d35645cc62c62c9b15a316614d79676ed532ec0d327d8b15b12a47834d8b6142dd6706993e6141e4c72e66286983255b17e1e46098aac9aa13e39c73411e5f9cead84f9e613639cb7090b166a8136c59ce19922cb7186ddaae9b846ce317935e6757316b0c15e5970bc8cd862a3650b325c5910618e766d7f11b0908952b42542bc7d355af0d5314624508618cc9428d88d98a0e325c1f49b18a6ab9a1aa23615e6a850982648cf9710d5484cd9a6ce88d834d213041c68d8e71731c660b32bcab61e218211b326bc99b32e569a616e66c609ad5cd1f15b19b0d346c5e8a9ab6ea97b08fb3646cbd834cad1dd3726084d8ad3555b0a11a662b3211b2048fb5ab6a8e179346dc9b117926c2b56d0a98d2ada699122ee224a9b9a2ee1bb09566cd3196a986fcbc8e70cd3257b2ce57847d772a6d78798cd85e8dd92a2b460aa669838c5692a6484a8c939cef05d8cb2f630454c9b3245cce732e97baa35e625b526663454d790e3af2a3ae63265fcb9b9a0b55fc6685fc953245c9c62a66d4bc831cbc9ce12a648d351cad09b0e319b34c4d8da10a5698218e35458cb699d5ec65cd30d5077b76738b19a66959b16332c896b426c568c115338c07b26cc71771de719920c138c305730d51e64d867d532ce11e27c644ef15ecd83a9825686d4c115a23e5a9126987785a8c14bc1ecaf0c127c13ea98c12d6224d332c2ac3242ac778af304e30e31825d8648284b566c448cd97b1125e93673a421e60d5224f10891212c6569a61122c6569ce0cb6bc7797f32419a638cb17f39c69873b5e1a68fb2e34a6bc16ed29370b732439cab5fc34c738c93bce35c543)
(k 8 13 0x11f0e30f11922d4d515f5e460ab6a383bcd30cd8a50e756c9b0a5182719e20d2b5a0d314ed6b2617b6d46d5a133a5e982b9a861e618a6a84859d19d31444c62899956da93326c638cda4211232e4f95636a5ab262ecc10c917e50c38c5f99719b1ad1ad65dbb50cab5dc294674bb15e18a5f8b519f50d5b4dc08913e2fc4782d45fdbf0c1b565b9368f9aa5e41e26a98a18a50a6e4bd850679af067a3e5cc718678c30af38d5b3c42b6ab8ad9575ccd30ccab66bcbb8609aa73a8e0e76440cd95eea9e21aac3ab65cc2b471863c6547358954daf0b597a1f132521685730bd2e678982a185ccad9131c6678c10cb0c956d3357d6d))))
(br 106
(k 8 15 0x15f0b597e9f85aa82b38a085f96a8f8d298a0f14e42b4579a639c67a264bc66a8e2ce9f878868478ace9f8c58678af47cb3a82c2847c2ad6951c4bd531674fca1b5a2ce5ac0b557cb4ace306aca7e56cab97e228b9842b0a1121122bc2ce9fb0a7884e99213a5a8c2956658b397214756c448a0b0a4d85a53f2b255c275412fc5907388fb0ea385651f5cc44d5f15f59c9984793f0acae644864c66ae6608898c1173564e750c143754d291233cb38b3b0a4fd4104fd5f2b2b59572fd71)
(k 9 17 0x644852661e2b592f1132be2d222657c856254103c4cb12f2fc850438e70cb2fd6914660a7e1570e330450c4d8ad32455c484c115733a266266ab8a9304c95cc4e4bf17334c54cac8ad85fa62ab9330914fc9c9e20f13342b4cb034c81334a117e33a19a484569ad50cc912117350cc15a48565450454ca099e05389b2f4ad8e351c5acb392f17e57d3f18717a25e5c57350c1c62e66987184795673a869088d9532fe4bd85304724d08b8a62282a9850c5cb5a25ea9ad22ce3345fa7e2c61426b56951c3e2b4aae2ae90851cbf25eb98b3b0eea8a1b5a12f17e25e50ccd35a40ad25c49084b95b27e54b2a2ce2f45f839d43484c116b2664bca095f15f4fcadb0ac482e6c498323655cf11855a5131716445cd2f4c41a638c60ad222667897a62a38634b48c314626266a3619eb5833d1f26238d4750447c718979962fd3f0a995a1ceb98b997a10ab8831ccd1a632c2a69095a2427182f5692e615a5cc698e354d311ec39d3f50c30a4bc1960a928442a3631ab5a2667a8255c5a460a8e4fd5f0a98e72b4718484c117eb58cb1533128d8a3aaeadb8a17e57c183204c88af9525fab60c12f5590a099e4fd674e4b500bd44dc54c49f94332c664214e2ae2668335c512f27e65abe2860b26693367450c2864c5532b6e28e2a7e2b6ce856856a8e2e62b55733cc915f4e433466c568ac9692b62ae66a363cc44c13e89982b5a8e0ab13e6085ea6215318290ad2a18aca7269818657ca94e457d2f2fcc5))))
(br 114
(br 178
(k 9 17 0x2f43c57318d64412a7896a8d87387895f32c57c3ec7897a15b2fc33a2f55b3c4cf46c644558b0abe17f56ce716715956c1fccd3c456c2fd6115f59cb53553f0b755c644b382f4fb5843146582f46a87d9ce2dd6119a9fae65f4196b3abe18d59d592ae9785f97d1ce3ec3ec2fd5f236b3819d55ccf055d7d33c719e20bd2fd5f59c166b095f5fc7d96e1c62b27d8af85a9c62cc2dcae9f6b39aa1f62d6c395f56d3b0bc96755c2aeb399e0c59a639d57584c2857d9f05f8bda2659d7d55c2e6cf97d5642fcacab6ce873859c26c5fac2af96a0bf05aaa6c7b9ab981ce33d611612fcb3aaebe833ab397e17e7355b19d5cc17eacb0a7897a2d639caf8679a52b6bd8bdafa17934cafaaeaea721c258c172c885b9a27386a8688ac9aa7396a02ec9f3544bcb73ec63c3459b16e33aac9ce1a60d3264e70d71f60b3634e73540b125ec69ce31a7d96ec884c4b70b725e7d8d317b39c1ae8b8e71aa16697b1ab991a09b3ec66c2c4899367385383c4c50f132d2f1315d44bd67177565732f42dc6a8b314a2f45ccd30f12accd50c0cf4bc5fac22ee05a88d584cf6d56704a8c989564429431e65aeee6a860658d79565ecbe96b32ccf1f52f0a92fc4fc9558419e978bf1622553163419eb3867cbd95759da91754c55d0b909933c59d5d6141f65b8cb0cb0cb6142dccf4bc0b319616e67a5eb08658b350c25c2444ed616d5671754c42c40ba6345bac297b0a2084c4b126c354c282d66793f2a561161067ac2c289f9855ac59ace2d616ebaa625f97a04aacec8812a6a966a18255754c46b44aac22864c42e85984699eb082ae59a861724fd61355cd33541)
(k 9 16 0x618cf5042fa59d3b26e19e3844a8d098532d415845f44f9862dd4714719e4c4d31565ccaf8b0a8227e5fa3628217760c5fac216b16b32d4159c6845ada556c2ce2fd6116e5653735413f4dd610c317533c27e33c4ecbf584b70cb19eb5a821ce2ce2c45f8b99ce9f85f96713b2fe282a9b0a1412fad58b9b364ed7725c57c2ce17ec595aa099e061a8e5acfb56d3902dd395cc5dd7513f5fc57c3169fa6e5aca393b6944fcbb9671bb18b2c25b9a72eab985f99e19eb5a8234a2eaa3ab66a8ad93105f4bf4ec9b8bb93f09732c32ccf505610ada8e17e5ad3f0b74dc6844a86958b2fcb58c2967625411475fcd52459f16727658439c9db4a4c45644eca9ac29b8bb8b099ebe860d85066b4217e684cf30617ac2ac217e9b860c6595a98a82c68ad839d5b69439d3b15b0d539d470b74dc1ce51cb30b74dd7d13b13b08d4e45cd7d39ccf0b10b995666830a6a96eb386156730c584e70b70b092a614b39aa5f86685ad1f056a7657cbab165cc32c30a9d96e6846156b59cbf33d410c30d097e678fb1671675ac7d99698af615b19e46862d7702b56b4e4c599e19ead8ad867d6105995a36a9cace67a76be8668cb4c45f49d99b067a8ead9ce2b6166be85ba629b8bbabe1751963425d4684cd2cc17b2cd772fd610b59832cd732ce09c8994ec658cbb1637abdafa2f6b5856b1e6843165fa3e17a2fc21c4ecbe97e5687099ab099e1831962ce5ccb721438ac68c58c597acc8c5b2a568cc8cd172332568bd5d53150557))
(br 160
(k 9 15 0x1752d62ae0b755d771695ad7317316d5d46b8afb3a2bec28558af9c639d8b0d48cd5cc6b8bf5accf1752cc2dc64b1e5ac66b3a33aba8d0aea39d7330659819666966c587087085acd32cd8f02b4b3384cf0c5966316679ce89809d2dc8962c478479ee3066d4b32fc2e6c7b3ed485996ec59ce32462c970c932c19a5fad66b85f97b31647ad21575d497166276578898bdaea2ea2eac7b16678b48478bf2ec2cccd0ab33c57b5e0ce9461921563799a2fdbb4fce305a4f716b2fc6d16962c5acb7b0a1a30da5acf74fc1ee448971664fc16eb58b19ce60cbf18338da10c72f6ba9f6b08a98bd97516130a30abaad62a64baee0ab54cb9866ad6065aa6b09831735acb74fd1f19b3166842dc79ae622633418b39c2dcfb225750af0af5d4e30972fd7707b8e31b42dc71b422fc3dcaf2ae1cec58b79e6b482e6a9b7617633ab98675732ad9f1f61e6cd87bac662d3f0ab97b5d43165b833abaaf62aec59cec793b1e659a6e1ae1ae15a6592e166698598b18b325c2d2ce869b0a5d4ad2dc16ee184ecaf0e1a76386c794627662d695841922dcbf5ec19ebdaea0cf684684b755ce305dd8b2dcba8baabe7d82ae5999eb58c79a12ea15f6145cd7718517e9d96b67c25c5aca333c2dc684cf1855ad7b0c9095685693dc35c5ac5da7e12e658146bd96f2ca4fcc912e598cf3cd67)
(br 155
(k 8 17 0x17f2ea3843ecce9c62fe5d43cd752c2a98e31a74ec5bb0a2a65dda125c5fc5dd732765985cc5ccbfb8acf8914fc33e5d49356c685571613022c2d085bafe55c272c785dc6ed7363d6117705faeed0b122e20e32fd771e6498b9860b02ab8316a9b424fc3ed772ddd517f30255c5ccabb4267559235cd1750e71755641bb4e479ab2d0857d3f09c956bb96eb983ccc497f635630e762cbd849873aeead85ecc285baeeb0a76d28c784ed772dc315531536845657f15318a4ec2bcb71536845dd7f2b2dd89d98f0c554cd097f1b5565a705bd3b63c31e9d97b5dcd08acafece8c782bd3b2dcd095b0d09aea998b62457c57cad9c61594ece70c7859926304e70e72dc5fb16ab8d09531bb0ceaaec5b1e2fe18addab22de1663158f4ecf35a41fcbd8d727e2eaaf89d97e2b231656d571575ec2fc484b35842ccadaea73854d6117f4fcba9ee1661825a4d70d74fc1fc9716f31c35cf73ccc9)
(k 9 17 0x38d5f059cd31ce598578c92ae7182be71ace2b6c597e07159f5ac5b9ee3258b2fc5995b062cd32dc2dcbf19271ac2b48316d282b44b8c586d305693dc27c368c531e2b6d2946b09f60af9ce1ce66d690d28e33045981eebfb0666d693ec64ada19f34c718599691ae738d096916909f1ad13eb4946c1860d6916931e5fca3060da15a4c13dc31d753ed610599a63842ea518d2afe1af1a55fd131bd33e2fed7b06b49ce04794611e69d751a55ad9f23e0b3734b48518c51c6d2864851b4aba8d498ebf9f6ada8e2c2192ad816e325612be71a76a9863cabb5e2c65cd6d0bb35eb08694bfb3e0d29aecf9465ec2fd7356c19e47d571a51ce488c734c30e5ccb309d8cd98313aa3b4a34ad096b56c342608b58e6b42ad91a7d95f4e456c4ec5b8718b3b16bbac21bb62c6bad60cb0b2ae66bace17f5a42fc32d735842dd6738c1a12dd6b065b163162ec3166596e0b762ce35cc2e62e6bb93b62cbf16b35d610b72d2b39ee64864abe1ae2fe1c6b48b4992c18b499f17307d62c5f9eeb09ce15b2fe5ad9f2d21b30ab5dce32765ac4ec5a45a5770c91469db1618b4ed6b071aee5ad733dd6113b0f75ad673ed3f))))))))))))
(up (k 0 0 0x0)))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hl hr h0 e129 e131 hne hav
  exact useF (by decide) closedS (by simp [e129, e131]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
