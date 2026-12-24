import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f4913899974cb826773031cdde13485a048ba2e7/proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H1.lean

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H1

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
theorem closedT4 : ClosedP 4 [] (rootT 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(up (br 155
(br 115
(br 106
(k 8 15 0x2b58d13f5e46356916f1a61a656c9b09357c26d570bd5a54d16e5ec62d6916f34d4d2a655c5ec4fabe18d2cd6119f32a5a4c4aaa091936136bda9a29aaf8b72c5831532ae0b117aa99575a4b08c4aaac8860c4d8b35ec479795bc60d695342d235abe33a29a47ab608f3229a8b094d5ed5703f89b56caf957041b3ebd84d55b19f2be9d9732f6358b3574274136ae96f1942f667d5d08d5dcbf89a8368d65756f15d5a49115f2f6ab8558b893657c5bcb760d552fc53467d9d17333eb7866cadadede8234234bd67da505eb3e33a26d5764c26c0f24eaaec09330469970bd57d9d0ce97ad2869b7a2be17a69a9ab48c98aba7666c66cb791e0af26c5b8b79760bd26d9762c5a4b31a55e55d564564122a696e17a53465d535a43165a43245b95ea68b4abe1762cd615ed2f)
(k 9 17 0x1a216925ea9847abe1315c4b4aae0c6aae59ac22f611e688c31822fa5faaa4685893513510a648fa13506d16f4d4d33053d02046357b2facc97eaa94d03f9333bd590ef0ef2f65faba2b215767d5d57c2be9f9550eb5645357b19116f2e6acaae13e5655d4d4c90acaba29c29c3acbf4d415d5643257b2342ba5f857cada7a5646b1629a9be6085f86348d16232457d7d0b3584aeaf606445f59f2357b2fcacaaa13b15e5ed5515528cc58c5956779a24e83249e9556345a41a6624abad22aaaf8345d512f30664ac2c691a2aa2b22b2b797b31a6493d067c97af62de9a95f0c5ab2ab992192192bd9572c54d1832c22aeac93d3042ae28cbd992ae93a4a857c46846af61de57d5d056cc5a7aab846aba9a9820c7aba9e9572b626a5f4126c5a7a15f62c5f3043045d48f2622cc9534c1be4ecbdad22be9f85d4c5a6a12a4ed6918b5f55718b1575ec5faba2baad862d7b0bdade31aaba6a2f6aea9a6482a6c597b5a45a55f2b62ccae85ed2f0b71a659a9a6895a1732f656d4d2a615f18f2bcadad215eb7b0607f0b55f4b155c2d2a98a995b2f6abaea31e55c63d6f05f1860ae9422f8b962c16a5758b26d5f18b54c2dd8313508716a2f64d8af63d5b4f413656d9d2f22cc19f5a55b0adad2b795719f1fca10cbade1912ac5989b0ab2242848f5a43066449b55c0a10d6d2ad22349162d591751570af5d44daf62a628caf90e146c18b49831530afaae9aaea2d2a692a17b5352f0bd95726cad81acbca9a2f2ae93a0cfa9abd80d6bd90a275353ac29abd95e5f8698c599b27656c26d571fc2ba5bd353ac4d4a32662be4d5750bb1a610a34c9b146b4ab2648979590ab2f61695ed3b17b3225d5570afab255cb7971157069916b4a9a57454d7562c2355b23c0a3534abaf634cb3344bd))
(br 106
(br 172
(k 8 13 0x1225746997e2cc34c34d6f26c324574d2aba5bcbf8f23249d1a662858cc716367c575810aea7633a4ecaeabe2bec5aae3222acafade6f8558b1095314156af84f95d314df5a431c67d9d2661361be9daae044b3a5e82c57111e6694d5a42d237c4b82355f23cab9860469566683f97a698b495e0fe5bb167a86385fb3e5fc67d8316f62c37cc58c709db3a5faae2ba2ba58c17ace95d55c638326558bb62d6926c33e5e53b2aa5fabe0bd1622ad8b34cf70d285a55f5759d15f2ae2d25ba9a15727c698ab334e3)
(br 166
(k 9 15 0xb086b43dd853c56f0f157460c2f4b15a42fcc58e32dc57462d570136cf99a1e65f8c59ee316c1a461ea5bade698b78b7869a460c4a4663d6f60c5bd5b26c1627184db165bb4a03cd232fc6342ed9f60c674bc9ab15560c559ee5dc3cc0de26cc33dd8b5bc56cb997705d8c362cbc9eeaea6a1e22245ccc199b3167b830cf737c34637c7bb1633ec7ad22e660c48d5b0f762d81027d8367c604cf9362d237d8b4fc38ccf8b99ee19acd830c5a4bb3dc6fb162e65faba0d362cc187b8618d362c9b55d5f02ae4d93e2346982c96e6681124d8cf91e2d24a869b1e2c25a4c9334f519d33e57c5b83598611eb48af9e25dcbf05f85a4bf30cf105f9e257b060ab2fc2de61b3e17708930cbf60c589be306192192294ab3342c4b738c1a613e2bcbb0d31692fcb786756967c2fd7f26c1acc319f55413e61b1691863d692dece84d91e09b5a5792aa62d233362aac19561360c348c52b3e1365a5b30234c327c27cb4936c5abe7b860cf10d169464868ad214a26cf74bd7b)
(k 9 14 0x166c68bf1be9d846b1a5ed9d059b1a08d3dd9d30d571835e42f467d7956ca98ce8694cd06998f3345eb3a0bd6f58356c63cb88c78648c55c53b32aab83162acc1a7e2e29dabec686341564ab222dccd18d60c2bec6a5e6145eaa6b483dcbd0f70f54bcbcb1a0d363c34cc90bd0f24d8b73345ecb318ab085ecf1033a9d8ba4782459d5ec1229d8c331434cce84898a79834c4ed573c57967c0934ed5f2b65ecbb9be18e17e3fa7630ca987b2ae4d8ab91a16e6981fc9b13a6f8699e609d8cfabe4f9922f6559c6668ab97b18b18b55c176172ab97f62c9b2c6136bdabe04fb1217e3125c48d4d57b17155c6a5230f1604b4b3a614c584e8ad172bcabe0b4b3a33ebc83f9691bec5abe17eab9262be17ebdb1e9d9eeae85bc7893a31a58cb49c618d2ec5a8322c79e21896757b19d1e6c193a13b5ec2dcde8892f63364fb3e13e274f357434a5a45ec368d1634ae91a1574d4ae93a6f97e09d8ab38c5f8599860794ec54ce31860de14a4f9be4daf61c60e35748d1ad12a574574df0a55c49b57c2ac16a4d99225426d2334c2744a83d84ab064d96e668068b129182fcab63c48cc35ec8d0a530617b60caea46027d9f48d7b63c5758926c24663cc1857b16b785ed8931e5c55d4d409b30d571575c45bcc684fabacf89195d0b56b5630d3046936618bb62d5f3dd55)))
(br 121
(k 9 14 0x26c5dab262d6f09d98356425450b16b48b4977173306b7863d6f3065dd8b53472cd58cdb1e16ec58c1aeeaa8266316c196e4daa607b07b2ec4d9920f25b8174a127c166648bb16e46aba14d09e97d6fd5b312b48564c5064ab666aba2b207f26c2b4ab32418b23cab08f26cadb1ea98d3860d550cd5659f35eb18ac843808d2fd4d60c9b6ac6ecf78b70cd2aa575bf2ec15a2dc1fcb1192a6963063dad186668b5554acb1616230c31e6697527adfab6b79a618d18d5545557d155275971534d4ac94d0c50652fc5645fa6aae9d62d21692dc5599a5644e8a6afa57467ccd25e3dd8b2c258c16eb1ab23221915a58b2b232e25ec5ae21debaaa6316ad91e3123bc6985a8bb96f17ec691a534ae8918812544489d9525b85a4c596e2b65f8519232ec8d0c313b2dca517f2ee1a6b7956668bb8ef2c65bcae93aaa8c585fd5515558c11ab7a9a575892cc146568c58558b791a4ccb191a5b8b194a16e2956f2665a48d07f2ad8b554186aa97556c48c60cb75842d24a8aa94a2c5593342ee06d2345dc9d2fd552d225e30c528b15657d08d0bba765cdad05d0a3234cd06490a3424aaea09d324d297d5655d314d1)
(br 100
(br 117
(k 7 13 0xcb96eb196f5645557502dcbd564bdad2584ad82ad590a312a2fcb72f6ae8cf96f2d22f65fa9abb811aab95b2fc30c166ce9632355907797b234bb8bb97ab485dc6197eaea760d392aae85ec2f46855d3bc955d42d25d4ef27e4386f93f0df5eca30df13a146146d69752f59154c33233ab7b161bd2f5532c22f6b182541ec9d0bc86cc9b215692f57b5352f)
(k 9 15 0x1690b495a6984ea9a2be30ca999a18a15a11a54ccd34d5d02de3354d2b2468af9570ac8cd5356f30c2ea3faa6699ea2d214d2beb497b30c2c4575592eaa9830c4bc2844e9863d85b8c354d7b09f85baaa186acb0618e5a55f0b72f62f66185b98ea993613657c5357713e1835352f08111a2aa27c3592a14d5ec9b30cbb0cfaee09f2ec376aeaee54d690cdababda76668bd85985993e0f613a19c9b01ad7b60c9993e6199aab85f4ae8ae92a2fa5749d3142345ecac8bdb224eaaa689de066aaa5857b2ba08d5ec146bd8f62aa58c535692b256caa8c53164d95b0cd27cbdaae19709b4d5571575eca360cc305a45a4ab93e30d8b04fb365a58326c62c335692ac2d2c18c196233e5dc9f0c199a0b4936c197e61af62ea24c61ab6af85188d1712d2568d68bda9a0fa28d8d60c26aaeaea13aac82a4ab10628c5385593e0c593ecb84faf613e60d5f17b1bc6193634e3bc468bd95234c2855f1eccd54c57c6345f4aeab219115f5f4ae91a5f84d99aab8afac607b1fc618a70a7306ab84fababd85685698a574bd9460a35743bc5ecaf93666860cef19157c6757b2fa6345645ec5399aae91a1536ccaf97b2b5694ecdf0146a995f2358d2fa11aac855d8353457ca9aea19109f60d310c68852c428c28d7b60d79028d5d5e498aea09f55cb32b45ec4f895028d532be58460d55634be91a15aba85f47d2c4b507784c45a59526d7b09b21c19527c26c7f5ec4fca92ad530870bd9564d8bb95317b60c5ed9b2b64fabe1771831535e55727c2eeb48b4b1aaf96304faf213e63cef57427c1ed570c6b22a995d5ec1fc57c5ec2957127c54d6115f21d572a53b334e3))
(br 91
(k 6 16 0x2b211aae95529a2b411aa68ad2ba7898605dcbd976469832660bb8b646ade0af2354d5a4b88b4aaa1ad1a2a68c1aaab79630810a323463aba54cf130c186a69593d4cd0ad0ad5ec54c5a54d0cd564f534c758e3)
(br 88
(k 8 15 0x56ca984e8d623c5095a2942845c4b493666abe13606717e4d94a2d24682749b11abeaf61562cc5f95230617e2845f4ac971235574d45f42725f46d06d335590cd54c1c16746d17d2f6b88b88baafa9aaae629be2f62de31c99868ad2ac94d0df54c2cc2748f17e2f66283693528468aae052a9ab786393356408b23559097af65654d5a408b5645d57b57c5653b0afab2b8aae2f6294ac8535572d22eaac942a999a7782a6ac86fd5909b55c5a55362c55d7b3bc3c4af09315b2a60daac98a1120ce4d99a6f9a6618e3)
(k 9 16 0x25e13a1464b88d15311a9798a25e5485dd550468da2b25e8bd93a11aae98a29a234a92fc2cc5495f05bcaf99a4bc8d23caa8ae85299a629e2688558ac92f14647827495146628338c511e5742945ccbb9461560de51b16ac91a15914a4685289508d2758b5542bc528a90c5274554a32fc276302af8bd93b15f1ec51b06ab85ecaa93d2e2afade2d22de22c23c37b16ab85788f0a52aa4687b9571bc55cb49532aa5085a5772a657c6b06726d7b6ccbc96f2ea54c5195d26650840862c816545f8bd5a42a6b4854c675995a451b1608b62cbbaba2de998c18b7b16ab91aac99a0a994a408358a994a176ac9423445598e778294792ba09f1691b55915906b146146c18dabe9422b60da285592742d25bd9d04e8f2be862c6b574564be8bead20da27d5709f574a32341835f45f57b1b455c136abb06332b193a08d1b4beab613b234ad97b574bf09d18a1ee2fc8d13d294b905755709daae57cb495d2fcc50c5234ad0a126a1421352853d2744d4ac89a95a468498ab835abe468378970bd8de4684d9264e8ab8ab136529ee608b794d04da9ab49572a603daae508c515216f2244e936528529560aab1658c60caa8295555bd7b2a60f726c35aaed991a157306468ab93a19b1574eca994216f60c5a4abb16469de13a35a0b2cc95d2845298aac99a6f9862b20f6df8baaa60adb7e21d6f15912a034b16b78a6ab61e2bd99a4782bd6f60c376b78b7b165ecef0ab89362cbdaa630669c1ac1ad9d1e2ad97e0c505f98a4686295a18a5cb061422ac28553334df0b50a10f748c1be7ba6a0ae19c4a97e0bf27a54d3523d7b1a913527a5a59f56c2eaad9261762f5590930bd0c517a778629beac85089b16948ccd05e85c91a3341acad19cf71592542549762d5f30cd3)))))))
(br 145
(br 115
(k 9 17 0x36c16d2f54d2aab385e85bc9b1b669aae0bf1aabd8bd0af17e1422fc0bf2343b97f26cd51b12b54d67c5fc534518bc92233ee197b2fd5d2ea17b15913658ade2fe6d85e8ad89b5bd7554c2fe649590bd1aa15a4d8c364428c7f35c61afe67c34d6f015ca3324bf17f17f2fcd526d9b05bd9f1666a9160c930c66c8f04397a3242f4bf9ae2b5751712ea13ace97d2c55b0b10d51863225f4b115b0b9b2a5fcbf3049d09d2e42da5f8cfab60a309b2846b8fe1865fafe5e9b6aba6a1aa2e456cd71552b622c5d97e33e62c19963d550ccb7e68c2bdbb386b3ab6192354bb028c5f13a5f9a20af2fcd55545545fab62aab485fac213a355595ec55c62c5dade35ac38c1868ab22fc61af60bf345895348d18f0bf15917b2fcc95bc30c45aa617b67c5656f2eaad85f8cf9590bf3545aadeaa83246b975186adaae9a8a68a691629a5d9532dd33065cd7186ad81352ba4693aad856ca9a6a6d9822b6564a99850c2ab65a9621350db5749d2e434c34d672ae5685b8ab8b6ace08f2b260c16a28d9959d6d56c0c355c478cface5fc6b05197eadaf6469a217b07f36d532ba1b6166bd8d359c0fe6d88d026d7f36d350c317ebd8d355c19f35c23c5fd9d142ac95d1a55d467d794d41fc4d8a30bf19f35cb391a11a26cb50c791a67ada19e2bcd356cbd4e435434417e67cd11924e82fc8d3541365eab217d13623c619792fc5946349b0a76757f55c33e55cbf0df93a17e64ace1b655c9b5757b15b02ecadb3eaeaee2aabf8bd97f56417f2fcc906497ec885f9912fa3225199e17a274db09d565574d413a5f85a89d55423d871695dc60c28c5faee59d5d0235555a57f2dd3b)
(br 120
(k 9 16 0x59c668254c92ce6986b45b58d2ca668b684099a51829d6d574cf16d0d75d4183324ba8ba8c7962b697f1832eaad9ae0b32d4588b6ab616d5ac5285187d2d662aea05d28c4399132ccf07baba1366a409b2d4d709b30cf73222cd6d355574d404db3e54c55d7f35c35a668b119f19f35c3dc9b16632d573556d16f5a459ccfab699862d5f2ec5bafe6149b2f235c569aa34455ca305fc9b0ad5b4698da2c655cb497b20418633e5b91e6895f2ba6686682bcd33242b466857af66186696d33d6717f09d67c9a85791a3126698f2be1ae2cc63ccf97f0cb55d350b799f3029ab0a196af85bd352dc55cb78772a65a44d57f26cd51a615767ccf2c54d17b1961671862c59d2ea04096a16a4e8d10628c491a63d6733ca30469462745698619e34c275352c56d56c14663c28caf16730cc517533c569575745741352d4cf5d5534e413e57cc30674beace6186199aad859cbb15609759c57c8f30c1eeaf96e18a578c58af8b7312b39831672542ce618af97616767caf96e15f2b5793dcd55740a318abe8be8be98a588cbb1aab8ab99a028cb2afa62aaeb38162be95b315690cd2b6b18ababe2ce142091625673155d33d3b)
(br 122
(k 9 16 0xdb16719e698c699a1b6c7ad202dcaf33e69af6a68704c29531652fa5eaceb785a8b499a0c92cec69a62d26d85ecd32fa1a616f2f666cc9162e0b1a1a6c08c68588a933589535630634a69526d8594a699a10e648669b629a678a997a69aae17e17e54830ccd15b09516611a618469762fe136c797ebd83c866ad23241662fc578bd3348d5b54d3542dac396b2ae1891755b57f54cd74cc57c17e3dcc1abe644d50bc9aaad869ab233e56c2de2da5bd9f2fc2d65bcaf60c7b9aa162a98579772deaca6609b10e5eada56cd31911ee34cc30468b95b4ad811ab68d61365ec8f354bf0b30bf34ccb0ac9a6648644ad9a6678549911220ac9915b49b66c658b697d56c1626456d2fa4e9ae2fa0fa548be85fd7d2a4bd17218d1f45e9921911911ae58ada4e85f573284db55d350ce91a0c317b55c5b4b916d2d48d0c1ab65842d56516558caf85aaea2f6ac85a85aaeaa997a2da56c56d672be12aa995a69816728cc32345b80d156c8d15b11a40ada5a85b815b5b4c32b2469a24e856c8d2a458c9995f0baabe2a42853534a2c2468d58ac91ab6ab632211aadaae2b22bebaaa65e9ae0a9172b6828c5fca134aad97b16d2f6b383f97b57c17b284a354c284b6aae5e9b69c85e455cbdaca0cd56d691ad15f2f666817a3355f5a4abb3a2755935459cbd82dd5958c56d6917d2d21655a4b199a2f619ab497a6355f18d26a1654d57d04dafe31a5f97d31ebd8bc97d57d5736d3b)
(br 121
(k 9 15 0x63ccf8b399261c3357f58c58d731635ac30e17f334db58c6aaf65a4b7a9a3062fe0d52fd6f0d50bf1a6b7a9acf9871591b60bf554ac9aabd97556c32423464ace2ce6682dd9f0692fcb7859c5b91e366176cf97e36667cc5afe156c791a6883dd7f30617e31ecfade19d31a46ace33e2d413acc9123dcc18578b559d6d1ad12a669aa16f17b2fc5fc11a47ade548316bd91a5b9a22d6344c918705fcbf4d56b0cd1352da5f8254af60d6f0ad95e26c26d8b05d9362fd9f5ecd553416e59c6297767c33e6a8c55bd594cc2b22eeae82f6aa97e68ac60c52fc678b10bf0bf0a133c34c6791a2bcc50bf1b6234344cf2942da316468b68b691a679a25aaaab382a4588664bf18319959cb52356d0bf57433eaa8468d127418f624a11832342356708d5dd5d02e97e1a22fc8d05496a58ada62ab69c8ae9691921624e82442fe59cb55542cc554bf5ec8d0bb82ce5dca56348d0c4b1a5ec9d554b89612a433eaa82fcb55f45549d2b219e11a5f97b574c534431e478aa85198a2a458cb72fc574b289f0c55a4db3343325f8bcab618ab38b3ac20bfaaa4d8c558c3340955eccd5556909d56461c2fc2fd6718f26d8905fab69a8578b397615e5982ed672fc62d8f5ed5d3553b)
(k 9 17 0x99ad657c2be4693618b57cab8b5a9a13ec5abe0c15b5571760e491aabad69a97a2e409b0b6ad661a6aab96a1361572d69a97a136a69622d66acbd825cc31561225bb162ba2babdaaa2aa11a0cc98246ad65fcd706b8bd8d622c8d17b5fc136488b506b1364eaaa5faae1ae06b5ecc797e1ad6b2f618f5ccab1aeaa8aa96e26c1ae19926cc30bf19917e2d4d75ad6d55d3308d04f15f27c9b1550c12d20fe4baba5b85b9562d258caa89f0ad17926caaabe5d85c89b2bc274af97b05ed6959cb082b5695e55d035abeab85a4b189aaae106bdb1a09ab1aab830c4db3abd96327426c468469123124eabaaa97e9d9aa17a26c16d26cb5aae29a136aba666a98e0608b115257d352f411aae8aead226aaa83585a9ae2b45749a88d4ed57157534d533c05f97b5348d1552dc55457caa8fe0af97e3faba061989255550bf1676255d2353b0b4abe1572be9daaa5349b354cd022cbf08d2dc18f5a55d1772b25a4ae85a56716962d5f08f0832fd7b2353b3542ed3918f2f6a69a20d502356b2f423caa9aaab8ab98b18b5556f4d462d3934c31e59cb486aabea68588284a504f98230c9d0c12c413a5097a9aaae2be058abe6093a182b183049d55c09b5b5572e659c55c55cc357cbd4e40fe0a16bd8d57c172af96359cbd8b398f0bd57d690aa98d14212e5e8668bd5a55f09f055b162855f055abe1fc4fb5ebd8bd85c8bd57d8f15f14216ebdaceae82745098215257ccd15f30c1064d9aa2f5574ecdb)))))
(br 115
(br 153
(br 91
(k 8 14 0x3046493a192276be9910ef5a4b997a0b513a0caa5ec5ada9f86453b1922e635ab3a7e35cbd5841aa5ecb684ecad2f668acea285a88d15a1a225ec596a5ecdd8ad5b44bcc79bb6356913a09d1d6648b68ad345910eb12f22c63ca30a31062ad870a31aec897aa985684e97a068b164a82dec5b0654cbd9772f5691771ae17a758a9b16316558354ab5ed870d512a176588ad17e1d6354bd04eaf6618599a2b9a9a1922342bca313b2fc14e18f63495324324bf2742fcc78c789d59c5cd6f35555)
(k 9 19 0x1464089f16207d1aea986b8812745f99216a5c8518b90ab1265f9591912fa5884e8588815f42faaa8978ab54c5d2d4534a985faaa0a3174b509d1d413a5790a649a22ee56c9f8cdaae1a21a2bea9a0bda5ea69921aea997a3162ac5185199228a534af0a99925c8bb17d1925e8bf2b40bb4bc588bf5a4b995904eab2aa9aa2722c417e2acbf24d91049b22d08c19915f45bcc8ab210e204694cc9915648918f17731eada726885157d2e42b22b2bea722b66b89f17d0d1565912f42cc618b91762fc5e8c12b4644568565993224e992316075b1e5faaa59c3669fac22cea28c9051897956688d7192a98554c91bb312be8b1061ace5fab65a82ccab1590ab2fc4b8b31552ec891592ee60c564c90bf63c9f15b17615b63caa8bb59cc18b09534bcb53540b12cebe98f15315363c13aa6afa9784bc479462aa534694e0afa4e847966ac82b2558be986aa8275554ec13abea8a2eead84ea9a5f9a21450bf5346f1952da16d2cda51a52e6d6ab20a693aacaaa6a856d611535a4275591691822542763997eaa82f4bb1460b2578c3534c95ec8d0be9622ae5685f856c9d2ea1872355930430e5f55b2c45c8ad8baaae644a68b7aa65e9ae17d56cbc82fceb19b2ea5e55b5b45b451856aeaa9856cb696f2fa5cc2f64eaf2cfa9a02383593ecf97eaa82de5ccbf14d5e411cd727428c538f217a5085789f1f42da4e90a29a2f48d09d255593245bc0f259b0e15eb98c38c3a9a5ccab8b92a6588ad8a698d5545c85ed595cc5b4b98c79892e25ecb9aaa1875b4b997714d5ed59234bf3553517513b15e29a554c58ac8abaaa2fab0a7630a2fa2fc4aaaa12aa69535ec9d0ac97629a578a990e5e9920439920b1234a99862e64ecbd8554c697d4ec45ace5f93a316186bd8b395a5183d8aaa762d25695e2a62b22b2be9694ec29a578f61591ad8b18b28cbd344ef))
(br 151
(k 9 15 0x316c297b09b063c9b1dede96d0b71362da519925e829c4d9923558d0ab2be1834ecb713630abd96d2b5530489aa1670de992bd9a50c917b6955f4ecb997a54d5902dceb54cacade0d50d285db1667cc95ec9516219256828cc78b6aa657d8b0ad0ad62d673445b462cc4ace5ccbb0c92bc6959f1363ac36cc35ec59cbdb061362855f18f0a13ad532f41a5274d68c584aaf65b456b0a648ac81fcbb08534a758758579363162bcbb5ec2e6bd93a6497a2be16e4d85ccaf0b4936c5af634a2bcb48c90bd2756d3541864e85f4af11a2b467cbd93ab68de84eaf6c4830c9d57c2bc2ad8b2dcd15bd4d054cc93bc2a631ab98c496a0d51a21665eb16c8ac22765cca9ad259c625652dc2e6a98a99b63061761a20b73458f5bc2ecc95858b5b43245a4bb0bb2f416962da51a53246896e1730d15a4bd6241925a5830d51832de694d11693258b0599aa345735b54d02e450992183324509360b5325730950b909517ab485e9911fc5a426d6d2d4c962cbb13b0d52e65d826dd30b53242d46a976c586486496a5e8509825b85a4c92e65f822c34a5b4b52ad8b3441aac682dc5c8d127426cbd1fcb49b6afa7e142051ace2b2af8bf9915b45ec2059d5f49d047aa62fabd8bd8c5adab382bd7b3225b8c5849b222dd5f2b417e4e8b317d167274af85599b1d6b6b2212228c674a6857d9d5f49d5ec8d17d0c89a15b4be91a18b24d5f042b165b96a688a6959056aa62b265d7319762c2b4b98bb5ecb71592a615962d6f26c62c2ad530b53162a6bdb2229ab9ada2e2316c28614915646d8c5856af6176b996e0b562c644db5b55f35545)
(br 159
(br 175
(k 9 16 0xb730a1ae26cae8ab0c95358b05ead2ad85b468b1616a6456d09b31ab4b160c91ad9d60c3224d4d51833244d4bd5e45085a83e9aa2f5ad04e98317a3065a93608160cbb35c2765b8d109716e6481f4b517126a6a82443556d4d5791422d2608bd2ec2b6c199b07f62c2b64e92616a26a5e9766bb3e5889d8cfab604993b67cb99aa1aac8856d8f1262dd830bb13b32256cc193a64af215b324b99832844742724e8b55b45e8d595b1762d58335cbf0b682b4df24c5b9822f42da62cc896930a5a85b4c893a284b48408a10f626a5d8b71365a97a2e42ec5a55b304d74f42f42d49d98b324324930d5a765b82b65cc7f31634e5b45e991142b48438952d4c909516e6b97631635c35c35a5a96d324bb0649765fb66b3835cbb0d297a2ac5d8b703f9a21a2d29621e45b45ccd164424c5e9722ae508c6850aae608b39732f22dac88bcaae1bf1fd8d1913064d9924e81f4a68892ec1f4990bb2c40f24a8c916e2c497056c7d1fcb917a0971562dc7d17a608d584f99135c645530bd26c9d354db)
(k 9 15 0x3558331ec585eafeb48b482f58362c1aab4a76ae8b486d939575731791911b6c593b58413a5883558331e5e4d5142ad97e2e42ccad1612d42cc6b97a1691311425197a2e42f4c893a6d80f4508a30912a66b8284db27429ab49a25e8ad0a99ae5a89d8bf0244955345a55d60c6d8244b4a9a589aa5bb1202749b55c2ed670ad15d2c24eb1a0af2b459c5f97ab49920b162c2764e89d95e28d6706b2acd13bc17f27a1aa2f4db18b6058757435454c1ae5eab62b69eb0eb28abae227a31656d875bc1572f4db15d1b66a85a8ad95a36d9f5cc5c4a9864aca16554cb897ac8a6a0c79aee59650d631e6b9624d8518c905197aa68bc8d71793255b60c57463c5eab69e9670a32cec99b315d04d8d72755b09b64cdb14d62c5846cd5709b1ae0a3324b50db354568c58db06b2c4d10a30db2c4bd54d9118f32217a9e9670bd36c0ad55d8f6cc13e5e8d11a138a2b4c909b354354354bd18b344344c953462c4d85e8d1534db60c09b34a648db60c59c34e4d9b760da10ad65424c3053d1792fc6d8714f39360df26da760d8f56c60c2d4c88bd62c3442ac3249b60c5e9621833225e9b6a9ad21b367cc881a2518c78c954d9162c09d1f4d517a6d86d98d19d316a686daba56d835cd6d))
(br 171
(k 8 14 0x2cc5fb422fe1865f99256474c59daf5f4684ac82fca7306be8d537c17a51864840aaa15536d7f1593549d0c92d414e2b4c937c9b060867c7f274db0574d1af2cf97e09d1925f8b10c92d4324ad09d2f5910db2fa9e85e85e55d274beab2af81bc5f55913d17e254ad3042f4c90ac94e1dd564c906b08d306aa8358aa8a126cc92fc9d3bc04f99eb2a7a2c44f57d0a136cac93a0e2274b112a1662d48d3042d4469721770bf6349d2ba1b66457d3245749e85893d5f4c895a2ba644bb861cc916ab2864ae232e3255f17f0c962cadafa27a0b54f57d08361c2c450b2233e62c30d912fe244c39466797a2e22fc57cdb3221b6ae85fc9d1822cc5aaaa33a62d5935535)
(k 9 15 0xd55c57f0b717ac481aa8eaaa06da3aaaafe17d56567095584a9af60c9564a981825ed591765e8ad59cef0c905eafa635671b610e30a60836cbd30ad28df4f42dc6db2212219234610ac297b694bd0bd8c16957d5655f0ad8c609d36c6f8c926c5f4ac91a37c8d2fa32432446ab236c36c6884d9aa3066497e2f2324355550af62c13e6d93d6bd355ec36c5f83e864b6acf827d7b60cb71c317d67c60daf2aa2fa5641becfb420af6bc5559f2dd7b0b72fa36d890bd0b497b2f45ecad17b274c90af1592fa4e9a277ace0cf9927785784ab865b95b0cb96e0cfad2778b7324274469ad5f434ebc8aab5a9a97e0df6843366482b4af5a4ef0bd05795a3043249d3bd7d09514632e5f96eb3aee0df2b42b4d1069d672b4c919f0b91821692f23e9766d84896930a5e5591590bb325673541c55ec2b2608c96fc6b0bf1b617e6a86d97d3447f02dd676ac910c91225641fcdb09f67d970c127a1aa1675ecc916c564912ec9d19f1422f2be97b0b3af2b485ed5917b36da50c58db2ec5ed6732432e176c5b3e0d0b165e57b5649e8beace11a4893a5eabeae82ba568284db15a565350a12dc2ce569590ad5f48d3042dcb90c10af99ebe96a0db17b564574b38afab2be93a19d5645b8644ac98316aaa859acebe91a2b4d10b70bdb0eac8b3afa16a564c38afb222fe59d7d33c19f5e457d7f2ce5085b85184e9424db0e2ce57d7d36cbd4e415f0b16442c57d2745b85642cc56cafb3abe93a4682fa77ace2ceaf8b72b4d104099e2aa166bd8be96757cd12d43165ed5d04aace09d5655f0912c41fcbf2dc664db35545)))))
(br 105
(k 9 20 0xb493928a3c45a4c30f10e333ca2ad606faf6ac8db04aace5f4c8959234f505f91a5a82fa368bf24cc504998a1261727aace6a86f956046ace2c58b2dc2b22c45495d314cf0c595d0a95b4c516d3d4db51428a1426d98a2d416e719aa335550950b73d45646d9673554d57c17d1e29e99e36c19eaf8db51456c2fd8309eade27a5f89e99e7885f9b657cc355c18f262b498737c10e5e8c38c9554ef2e61be0d537d451453d55f16f055ade669390cd33c2b54d0cf4f4f10df1065ccdb54c36cc185885a4c9186668b48cd2ce7a8ae97304499a2c4284bd12ab49b61673241925599a78aa605bb225641362fc4ab2259c2fcf50cd8b758c2ac2e49362cf707b91aacabe6a8ac832e4d9aa5cc2b58b05f8c59ee499750936442b45a8de1ee2fcb70c89aaac9eaaf8df30c19b58c2fa58ab66f858d9b2b65f86a8c797d2c4f133c2b633655cbd8508a959d7d15d2daa998a57c2d25c94d04d8a92e55f2fa7a8af92a6da8a0ba2b25f4c791a2c455830cb68ab3d55f0b52dc2fa629b60a957cbe8cf2b436c1a55ecba9eaaf8be95f55cbd4e51f)
(br 120
(br 103
(k 9 17 0x66b1ab482dc65ac654c2a4c2ad69e86957315219a695631ab3360cd122b7b1630ac0abe3165e417657cc599a2dd675a54d0b98a554c5acc5ace17d27a354a696ed28634beae6054ae6c693d0b55f56b65c294614b89aa29a688a917130a35ab398b2d462c3687d05a9a2468b58b1b1652afaaf808d694b383e84591ab1b5e2e253afa62a8a0508a91ad5f0b13bc9a814a30e9aaca57d570ef0b157d690d7abe2aec8a8a4686a855cafad23362aeb48abb0e57d65234aa8b29672f29c859d692f2a2b3a2c62be3146b42d57118aaf966b387b1466891a0a50f646952a295b0548c6a6a58854ace3142c454830d3528c8d55c4e46283d8629a218a58a8a0ef30404f97ecf89a9865198a18a0de5886297e54aae2be554ad8b8aae2aa548c59552b69a8a2862aaeb396a36afa02fc478b33bc11eb898aabaca0a511e2f2508b33bc332ab98aaa8468469422d62e2c799931430c3224f9661025c4b1081142aa850aa6778215552be5bad266811ac89662c460a6ab28c397d57c664a9035e40abe5a8a95140b557d7d58c059aca61d3555d811870204cd162afb822dcccad29e84886b4912fc0f655ca116b2342340f6c796b28427d973bc0fe448b585f8229563f85d284284c50b295762cb391aaf8478892dccd05589f15b4d4628b72fc234f719a6aaba9d83356d1696340c8ada588458c5956b9abe0c5336be8b98e5afaaf86a8659b3191196be962b6ac615205d2a45ccc55b446aa618a5f4afab6a28a282fd453155d0cd02957d2a5451772a66295f55c5cc57c2c56d58cae8c5aae11a57d5b4e51f0c69622ae5f8b28b8aaa58caf99a2be32e57cab99aae8b68538c5051aba5099a2c4baaa61463145745755f0c556cbf162295390cd96b19b199594b596a31e5acef0cbb1e54aae31ead8336b68b735c50aa69e817eab96d334af8a55351b)
(br 121
(k 9 16 0x59c30d5b17e1632755534416663c2dd63554cd05b98f17e688668b397e62aba2d22d2aa8578cd062b0e2b69a97b2fc3145997b63c192bdaceae8c786297ea29aa0953245a45758917960c23cb6ab62da166b98fe1672cc8d169091049b3e5f9675742fcb999130659d6d3145b41225faba9a9aa04db0e306cda9a3363146584e9d618a5b45bad6ae86259b18a2d45b866ad2b184a86a93566c9d2fc548b51624f4668668b516231eb4adaad9ae0b99835345a55d624575970b502ecf75348d1892d6b38b98b391a6a866acab68b396d04e97eae82ac8d334c53453f0b715d1620975b4d702d56d35d3d09b19616a1fcb71692accd4fd530cd035d871aa324bf19ab680d15f56d08d1aabda8a16d5153f59c0c32d42fe6193a6b8b38bf3245b41ec6193a688648a50528d230cb73341ec66b1e05fcc55acd719a63c9f17b0bf5bc1995ad8d4d459cc504d8e22245584493e3126649d5b4d555418735ca306498f5b4b106b8cb1566247f0c31ae4d85298a2d2156b696e6685b96f59d530c30cf9852c45dcb7b066b8bd96d34411ab68b70a316e2acd1334334a508f2b40bf15a7b8cd162b683698526c2d65f96f4d4d55353304ecbd8cb6bcc50c30ad19a6286a9362f654866b12a982ec538a29364f57b0538bf5146698ab18528ad19a09b3542de5a49b3245485396716718b2a48f3457b5352f)
(br 106
(br 157
(k 8 12 0x1712d263d69574aa96e4d43445695d2aac58a52d64d42b42b5672aa5b976af85b93e2be2bebc85d95f5549b05baba2baaf9552ac1795a45a56757426d552bc09f55d652d256ca28448a512a57c2946249526c0da4d4691672f6126abb3a4eaaa169514b895a19f136c7b56c486ac8918ab88458c91890c249af22ae1844d49f56c6256715f0bd92a3124889d55461caface5b84d8ad17957c59cb705e55f18a2e926b4aba5f82b55f2ba15d314644af91ab586684695f594a294a2be0ab99aaf9360f26283c97e6489785148d25c5f8b4aba0ad1693345f967574316eb9c55c55f2dc57c55cbf4d4c3)
(k 9 17 0x574b72b60b709304fada5bb160bb2dd731712babd9ee3562359116d59d5f16716ea9a8a53461cd295d2c616d16d12e2e8950f762d5d0953356916a1ee6443dc8d05fada1ee60d5d16d64455a6a13e13e5a4bf3145cc16d5cd9f57462ca69635a45a8235a5514b75ac56cb4816ab59ae46c3221167b9261693dc9b62cb7060c7b18316962c9b0b516e459ae4f86887709d1626b8c193607b2b56719a2c45a9ae0f762c9b2dc5cc4d90e12a4f97609aab64f88d8ae9695ac5b4b4ab6498498d72c621cbb0950bcb06ae8c526cbf1b31a321c4d98b2ac1fc558b19163062ac770ab0ee4d8ab8910ab5a463163156378cf8f70b760c26ccd1ec0915e4b716b59c871691ae2fc1fccd0cd62c9f32d5f0a6809b63d9135c5586b96eb6962196136316af93e2d20fe6596e2accd54d3f0c5a9a0bf5558328a1ee07baaeb686659f312aa8cfa9a9a87b8bb2342aac198a4f8558d688d1894d54d5dc51459d6d09b04d97e5cd35534b482d2b783c8c55acbf09d59c66aaa618b582cd732de3025e56b2d2a6853466ad609116ab685c4893344ab0605fb32b58b992a33225583275552dc27e5bcd71961ae2346245bcc326c61cb733432c5bcc359d534cc196af81b58d0b734a17b6855f6145fcb998b16ec08cf96f2f6bca9a066abe9f98d17b1a2a6ad20c6abe569690d695a126c68710a50392b4b70b89760ad5c44798646856979315af16933a644bc85355f614915152f))
(br 100
(k 9 15 0x2de35c30ca9aae18a5b51f18d1851a509d342688c2abe5e56f5341362b4214d1535694bc9a817eb698613e2de2de334bf30c2fc254cd5ad5509f186b485e59f2d25ecbf5dc684bc8cf99ab586b4cdb421debc868ad21a2bdb06a68c59694bcb3818719a4fadab5ab606b93e5183586456f0fe27cd72c416eb68ef59c26c29c619713bc17738c6b93e13a2b4c35b42f6c38952dc26cab33429ac5a5ea9a662d215f59d8d2fa55463455c645652d2468b895f2b4e30950a359d5d1552fc5a415727c9d155644bf17f2aa13ece8abafa08d3155d0bc830c6b5549d2fd8325e758a995f10e19f5a431eaa95f2aebd8cfaba4f8c68c78c7ad259d5d15d5942ceae96557c0a52cc5f8af93eb2813ec79662fc56ad215a2cc4eabaab899895095136b489d14a09f2fc27cb3186ab84aabaaa9de66a760b72da09b07b2d26b93e2da5babe2da2dc5944fabe5f858a76cf85a48d15a2a64eb222da2daa99570bc9652d55f0ad5a427c2ae5a5792c54d04a9d60952b5695758315d27616516e6babeb385a54d2f25c4535654bc1875ac2b43163fb3e2ca5aabe33e5b4cbad24f84d83fabe5585ac3164d87f57c9f35c166594578bf4ecaf8b4a5e778205791691691aea9a66316af87f15f2d4b73353f)
(k 9 17 0x59c2ce4097157caa84683dd692ca408b484fad660c26d711bd5704f8de2ae4e83c8afad665c8d1692dd5d036aca2f2aa94a16d06f5a45c426d6d66d53050b2a6b4b8aaa2de040ad2ab96f54c5a42b46d5ac6b573535330539332e6a98b482ec36ad22fcb98a55ed4d4bc294ad86155f2ce644b488d06d14a167316458549763164b8a714646afa9781ad2f54c17b5955709d2f6be8569575a45a4167634b491ac8828c8d15215e568a56bd675f5450b3b3613abeaba2fa2fa5fab60b733411e6698a177294b597d275550a296523459d8d0f72ce1632946d0872b57d0c595aae8675550bf5749d09d15a294cd57d3b0be8d08b9b1213ad297d5bc5f4c5ac615a2dc15666967235694bd4d051851ae6778870b99deb382b4b58a53bc5b99a23c2cebe9710ad0ad5356914d54d2f1570a506d3142949d5545f55b0a516ea697e999a225e2d40da628a692f29428c9793a29a4cc9d91a689d627a27aab8b5835eb58bf09b66d6d55c5f55b09d2de2ce18a2d4bf5ad550b105f9624e88d5353304cc6f5fc16226c628deb7aa657cd7)))))
(br 170
(br 153
(k 9 18 0x17d274668c54ec1ac66ad604e8d22de4099a659de08d5acb505fca509d314bf3ac2e2b689b112011ab893535c9f5ac9d826d7f1874ec32c4db1e5b8bd8931862ce63cb709b16e32d8304589315e254c305ec8d1ac9f5acbf3dcd5063caf17b2fe6682745baf619d3129db0e5fc1965cd8f0af5fc5fc658b6ae65fad67b9aa2fe7595614d2945648d1590b710e6184e93e0b723461830c5b91a32e19f5ad3517f5b49f274bf0b7ab2a98c18618b72344e8c693e306a692a7582acd68fe16b2a426c9daf64f99a0eb2342fc9d3440bf93a3356b27c1d6bfaa66b83f85b4cd27cd5042ada2ea2ce1865fb1a2a6a694a18604f9d626c8d0b9ad6196c19865f8cc9531a2ac93a32a1532741cc4e98627d8d35a4a831660c9b2dc4f84f8af10e54d6b1830f659c5ad7b2a6618cd9532f631a2a5672e29d99a779920418d22941ac658bf936618358b79362ecb591a2fe4f99a2e22d61ac1ac8d3144d8664c52daad9ae1832342f6469121764c96d0388b796d2f6468cf9835fd3512a4e9aa1593145bcbf196334ab0cd16d10e5ec5bade2decb98708f63c2045f4664beb325ec5ec3f2049d2346a8b79562de2de5f48d21c13ab392617f274bd9712de0c48d646ace2de4394a2d64ec334cb2dc05f28c2a4eb23421c558a33346a80d64791a2ac4984690e4eb1e5f813b59cad97e528234bf31e4e92e6880da46afa31a6a86b4d5102b686a88116b16e4698f14a6683f80d6204bf23455ad624c071234bf5f41ec4694a17d2348705f91a5b8234498a510e5f8b763c2346b4855bcd12d409b5bc8707f2fe4a84e85b4274a96448d12a5f8468ac93a2fe3f82148d08d2fa5b49d2fcd104d5910b797e61953274274950af11a5a9ae0c393616f26c509861762bc7b3bc2fc5d89b1ae5b48d3341fc5a8af0c693a0ba2356d2fc5c426c95334d5324f3)
(br 143
(k 6 11 0x6d9aa1b615b30cdf19e57cbd9ee2bec78db354bf15f16e09d2fcaf9b668824c5b8c33dc6796a04e8a505499a136b68b698a32a4e992a99be98864a9a0c308d37c5598a0eb30c5b856caf97e6d9a22d539)
(br 157
(br 100
(k 9 17 0x4a8ac9be1363bc294bb94e668c184f8a506f29ccd17f28ce30b711a1866f84f93a354bf0c51561fc718a736c12a2fcbe9d623a37d7b05f45fb227582fcdf5ec9d0952d417e36d9717730659c31e4e9b6bdb1a07f38c5f8df33435e71abeb183626758726c13e2fc851532ee59495142778778355a518f16e66861ace17e1463aa66b2259d7b6748d0851d625467c234df0c33ad7b16e16725425467cc1b1e59ccd3bd1d0ef6356909f15b06193a4d5972f60a92f64e91a5f856c9d12e6281f4c511a2a45ec8509b634186bd93a05f91ac68bb991275350df93a2fd5f37c5c460c3f827ca929d7b33423463416a5191a9a97b09f57c07d33ca913603eb0e5488327c27d5f334e302743cb36c1830c4d89313e4e84988e99e4286188d8732358d2fc2fc1bc1bd8f29c29c5999e31e274c18bf17b20c9f18330c13a33e4193ecb99a77aae04e93e758df1aa16e37c55c9f5dcdf32e63ca30631d60e64689f2fcc51aa38c55c4e87592a77b0613a15361ccb95713e629b60c1aee30665d573bccd0ce9de17d08d30cef6656715709f5e55f15f15f18f33474cbf67c37c4744699a11a2ee618eb2fc6a85f89b36c5dcc782fc7932e669de11a2d24a9c6c19675ed5d)
(k 9 14 0x57c9d30cd114533c2f63449d14a6d8574679c609b11aae9be6686f852811abdad27199a09b37c2dd7f2be6d863cae96e26c69426c26cb763cc3af628aaf9ee6a8bd9831d62d25ecae98736cc509b0bd9a25b86b4d12e2af93509b05bb0e2ce28c66b1e0febf9a204694614a549a229c628cd33cf3054814a6b4a958ccd33c6084d88d16e0a5224cd26a6a9c617f344eb2d42ba294df05749b2be6d99a19a678b518a5086d853a8a548a95f459aae5a4ae891060cab8dabe8cc95254b32b184aad255d1d0bb1693ad5d36cc504e8930be95b1e5351570f24989123413a3c84e92252986629be2d41e455cb18234a53bc58d59040ad25b9860a916620d57059aae4095d33c5ac0f24a83c91a285693cccd1972342357b10e758df1972be5ec6344eb1218a2c62cd7b2be6194a1be5584686648d2fe4e9de10a2947b99e05b3348e96e13a17763cc382d5675f48d0c7b1216a5b82d5993156304093a30c1fca52c6bd813a77ace5ac2ccc7af618a5ed7f09d1915ed775140b728ccd5a42f64a84a98a33a664c493aae9e6688469891993149a824c8d1992742b6c797157cc48ac86194abd8598bf97b2753537c58cbd83043893a14a3c88937cdb1832d608d37c5c4bcaf69a8de88913e5ed8f16e31e37cdb5745c4b1846aae2d611ac7aba03f93a55d5d04e95d55c60cb58abaeec691a9a8688cc9060feae8bb883514625692dc1fc5753516e06b186c699d09a906ae91abd81ac60d5d30ebd84d49f55c55d5f26cf7354bf))
(k 6 11 0x6b4ae84ab1a64831a66854b22649be2be2ee5598a6785ecc537c2be5585f94a6a8b5514153324ef5342acaf9b600da46abe618a99566f8b54e40a333cb51b6354e3))))
(br 175
(br 100
(k 9 17 0xbb09b09f17f26cbb31666a5e55c1b62a436cbd98eb196f2ae5a4f51c637d4d05e9766345a85a59d0a96340c36742fd8d5a4d5171594cd05e4c58d155c628bf142c8856833d8b55d9f09b00fee293ecf8cfaaec584d97e33ec2aba2d23166455715d5ec5f55b5640c6926574ad12eb497b59cdf05d85895937c1765e85d92a66ad205daf634eb4ace0bd5a55917b02d93ecf8cfaf217b675673355d0c31792fc142668bf33d573bc1f46089714a157594b49622ae1572ba4d8ab96507f1761c5684ad5749f67ccd1690ce84faca6697d55d9117d0d55742d25897d55d5938d3b16703d8644b73064d83d976668cb15625d692ae2ae16962cbc84dada13e6b846b225a85ac9d8342b6b165a9572d22d25a58b2b65e47f13b18b26d5716b1ec1ec2a56b5b59f27c0a92d49f2d25599a1652542ec58ad20d72f2b68b6ad25a85a862c9f26c27d69335830bb14a27c1fcab96925c534a90bc98b26c2a4558a51fc2ad69334db38c5b4a68bd34a1b66685db6217e36c5d8b2b065b41966b83e9b63f86b99ac684d83f93e13e644a916560d570d719f27c254db17e0d559c6684b8a136cbb5a42b662c26d8327c32c15c9b2dcb53d429436c7d11a2b42b4468cd1420cd0d29622b54d62cc898d0ad61432227c62b8ab684dac6c184b8588ad24d675a45b42b4cd19136c1b162d4d31a5946855d60d5737d3f)
(br 80
(k 7 15 0x1eaa293f05f545276368a917f4d44eca29b64fcc537c17610a5885893527412a5889d26aab8a912f13f27a55c9d047af65497a6d9ea1694ec5fd5729a6680cd5a462a766184ec9b27e5e9de1733bc1793bcbf9671ac55c55cf768cada7613b334489ea678ad93f35cbf)
(k 9 17 0x1655f412cbf93a27a1352fa5893a608b297206b2b69d8a930c0da574c315d15236d4509d0b495724cad9869d93f3145e4b385edbf56459c24c5a5852fe9d8c8adaa28a296d56c3224986dafeab86d93b11e14ab383096924c15ab498a27656c24c8b09326c5591a9f8186b397946d4d1571834fcada6a6a8bc967049b3e59c122a295918918f5a55d05a49112e26c1e455c9124c4e88ebc85757911a28ab38bcad235a7630a58c2dd7347cd53dc0bb09326cd54fc1aa9f8c35ac274df35c11ea2854836945274aba7635c234cd1a233c3342f6634abaf219155c8f2ce9d8c885fc5c8da0dab68951e434464468ada31a5b57112a468618c28d64ed695149a849827d9f0931369d856c9359c470ad17626cb591e09760c25d5b2d66ba7e6a84d49d12a9e96d13d5d5671522c58d10a5142f5a514d27a5d89e8d2ada6349d19435430aa28aba6a4e86a9455347905b4d513f4d49d09d3445485493b16d4fd3d06527a2724d49f8bda7a4e8c72f5910bd8588979a2a2854a7a2f6ab93527458cba83faf60c3275572f57d0b10354bb5349517ab49b67a859c59c3597a668c50e197f3560ad5142b55d2d2b3979045b3e62827c5491633a5e4bf8d6aba764bccf0548ad18a22c0f2ae9570d6668488a917d274ab9a20d62bad585a4d598a499be9d98677863406d63d6d0c58c5ada8fae22da47d850635676153b5149a9aa07d1351961364f865956bc84997e18b18b26c591691f4b718b35c24c17a2f8b4a765bace6aa7e0f74fc6bd3d0b134418b4ed450cd54c9a83781f4b716927c1363d99a16e49b3e156136bc8b196216e6bb220fa35c66b061792acc589316e31626a3e93e35cf74fcd5023cd151406b126c5866af2cf8448b164455d3d4eccf38c2b617d30c62cb75151f3d4b5)))
(br 100
(br 185
(k 8 14 0x6acdb0d10d5234f35ec58c659e6cf9872f65a56d012a62cbb3357b3bd2f2b655c18662cef0c30b7186d28c5ada75862cef186bd8e34cc1aa36c77a5ea985b4eb061b3e2f2c1a9a56c13a234eb1c6aca6a05ea6a53466862ca31912a56d36c5b8c567c688cd1616441526886aadac686296d5a42ca6296728c2da334644bb1fc518a90b68fe629b61a25a9e609ab06c58a996d07f14a29c5194d4d4db05684a96ac18b12dce309a8c554c5b82ca468b2b5a5b4f32fc5745756516d53429a46865d5d594b714d2ac14d654255a931665cb696ea9b062ca099594c50a3644438b696526a2ca6295616d5945497e6d9d6165322306a99562ce644594254eb60c594588cd54cb70594cd5a4f30b4b163352f3bd3f)
(br 157
(k 8 15 0x2ba12a1fc558ac95e2b6d2867d5b25c33ead977574eb0ce90a2b4be8cf88e97d60cc88c8ab2d29be2a615d3ac71959694b7062ccd1875e583187316668c5ab2146b3aba6f82fcc7aba79831e669366d85e55d3ac18726cdf1832b24f97f38c67cc796758463cac86158337cc8875a5ea9af6336bc986c199b2fa17637c1fccd69d672d6306c786756733ebd85698f18308567cbf0af62c08d2fcaf19f15e19a6f97b2844aacebb8c7866d5d0af2f5670bd5fc12f2844aace62ccd5645745fd7b59425e5e8cd19f2ee12625c4aaceaeac231e5640ab63cdf12ec183358f64430462ccd4bc37cbdaee0cd30d6754c13e1426783e88d0f212a5f94e336336c796109511a5f9660a72543c88117e6182cdaf3ba2fcc7ababc850b2a5fc2cd67195142c895a668eb01f4ad27c5084287f2c45384997e6f82c4df17e38c9755cef)
(k 9 15 0x63c5ed853222b5bd0ef334382cb9850ef2558d2ba18a09b614798ef0c29d65ea5e11ac89955b434415965ceb2f46f4ba8ad3bc15a77b1a15a2de11a979e610a1f46289791a758569c618a7782f2979833221deba9d65eada0e35b45b84d85e49b3165b84689530cef3353316f06b97ab68c7862cb754c4f8c30b6aa6c19593bc1862de5fcc798b3bccd1a22b271af62da3362cec5862ccd54cef06759f2ee30c8113662ccd3bc6a8509b63ad7b15334a33a5b413642af22342fe62c756957b0c5ace0cd59d7b0cd54cef16d36cbd4bd4d05198365c0bd584b19974bca98a994d60ceb0b12ca19aa99e615d29ac19c608534a5e8adb3a03f97a758bb12e6d8798d29b6ae8ae8ae9b66f98a1d619a12e6a8bd085314db0b511a33430eadb7e0bf56cb13cc316d58e1b4265cd79a70c198b28dbb0429462f45684b91ac8860d851a2644b11af316316559790bd6445e583335531530b1a9a60c6bc55aa6758b18c5aa66da5eb68b281d62ec55afe176335835352f06096216e30455a5e33662ccd54c3062eccd2a6798c58af0bf0854bceb18210e2fc5d8af3356b3bd3f)))
(k 9 14 0x3bc6d8234d11b6bd85b8bea5e5b5630eb5ac8d85f56d03ad8f47cc556c1673558f0354d118ace91a0c33443ccc55f456a661ea1b62ce77a5e9e8618db55c0cd9de1a230c5baf6668b38db0c35ecbd1aa978c4a3e09798627c5b99a35c2f6798b73445e85b5592d609b16d5ecb991ac78b73553353418a19a77ad61633dc5e44d8c560cd50ef4bc69c10a5e8f51aa4d8508b10851427598a0b918210a629d65b9b61a20cd3443545c8b526d890cd3bc3125a86b9622b4344cb0931850911b4ae93631e2ac60d5b176469aa36c3442344f9022dccd5b43448e8b289f0d72355d0d115b63cc1ada1561e42acd13341265d85d89b244d50bb36cc53cd3f06695d3545e8b386aabac48609d6056d8923cbc9aa4d8ae8ce8bc96717963d5d35430ceb06691a2b26a8b137c304db5ec1bc14e244d119a7985744a84297a7582e9766d8468ad0ad11a2bd5d354126618348de15b1bc5dc574d524c8d17d2c431250829cabafa589b66f98a2ba564688ad16204747911aae99a5b86f8578ac8b115a2844684995722cdf314468f2284448951c120415aabad62dc5ecbfab2669862c228455cbd8af1226197a1762f4314ab9820a159c20430ca10a12b557334cf3bd3b))))))))))
(up (k 0 0 0x0))))
(pb 2
(up (k 0 0 0x0))
(pb 3
(up (br 120
(br 103
(br 102
(k 7 12 0xaf9754e42050f3bca331ac787aad2272b993b54c204ce8779de4ecaf8d36756913b1a64e58d18f5d55728e1025a42055f3029e859d6f1990c314633259a8e2e23829c902ab8cc84d9020c555d4756c0a3664c8aaea9856c7ab32204c08cc8c89921b36648155d3d5b42bc2bc57d2319211a57c8155c57c0b328c50b361a6afaae2bd4715f4ed5d)
(k 9 16 0x2ea9a818d0a11b4b11869aaae51d7d033a51851966abae2272272c6afa4685f4b99dea2859cabafa11aaf8d6825eb192615261865830ca9285975f457c8d4f45f4644b38bb96716216661afa2fac08c6aeaab863d7530219128c28d7d05f8875f4ba986081186ba966aba7a9a8a395b09328eb99810a32345788713d29c5f9262c624c3dc4987f21c2ce4f48d2bcb309e96615e46986ab85f53d28a0b654c438c94d42ae9e9665e4cb5b4b51811574d407157dad010e689462e259aae0b3164af23443cb7865aae146c58645572cd355b42aeb894a42851aae77863abe2445c4bea6a2645084d4a316f192558322588cd966b68abb025a53d214368d105193615728c4489b514811165882c45c440aae5194e2d251c2054519109114658aae59851455d352c4991422ae59c28a599462ae618ab1672ecd123431ab897d2ea528618bb0a39570592bc56cbb14528c8d051aae1029e859a8e3fada5a9ea059d8d28ab8979234191674c58bf1661825c56755cad8458b31a611a57a8e58c1b47b83448d59c1b4bf058b16b9a8ab68ab8c78d15b4a98afa76b485986589d9367b84997e17e26c5d574d50a913517d5147d13b0b5142ab8da2ae2e2a291a0a31a42a4ae8ad95315d51c4d4aeaae518ba33228a2c57d17d152518a985dd6d55d351575747d5d42446748d08d5142ba598fa1be55c878a295758c284d35f4246579575b41163cc2daab9663e84f8a106193b5f48b1b44e4142369455f4b691a5889d93928e514514a98bea7251d6d0be8d20d23eaba2ba4ec575632ae2848d17d13b5745753517d6257328d671393024ec142a38b9a8a4ed7d05d0a95745753915d27d570930b555c1a458a72b697e16914558d7d4bcc5))
(br 121
(k 8 11 0x314a995d0ada7a5b428c2fc5193a2555d0b9adaa99922ba13a4f93e4eaba5f8a993f2ba598314bf0bf18aa298e2ba9fae6498316b68adb3ab990a13a2b421cb332cd1062a7632ccd099aa62ba26d4515d27eb9827d5d0c54fc17e62ad29d85989b15d3140b59eeaeaf656d3b17b1692e233eae98a0c559cadada9f85b54517b575472bcd5066a8e14251cc51623344399616b5159d1476056f0b3a8a302a397e1961675155b167142a98a9a7a142a3b1e046acea295d0b14f4575472bcd3)
(br 127
(k 7 14 0x28c9d9472be13b2fc598ad859aba57815aad95e51433a5f55b30ec18c4ace2ce3257b574b19454ecbb3441455ccd130c2ba49856caf334c704bc9d0b390e568cd344cb12f16a2da57446895344514a515d3144f4ad827d5d4ec57547324eb0ad9632c4a395d0c94f45189e8871463241969e8a330c19657c9b2c4ad0a315b2b45890a1822f6648a10ad2bc8d058ab62f658d4529413eb385896630c514b182bd5d51ca3314df)
(br 97
(k 9 15 0x24cad059cad9426f86f95a1464eaba1420cf9a6ad9472b45aa7a0af51ccd0cd02356b5143353d2bd9d050b0257cba8afac60cd57d690b6ace2ea6693d2c69c8b185697519a9c933059b8e2da9eade0b16346696d5a553020468b4224d532ee1a6b5a8a17b5b416a392b3adab785f5674cc2d5750b127a1a65686f8d15f54551cf5050aba2a634c294cd4e45bd470548a39a628ebd96d2b45a8b38d125e4685794a2ce2fcd51ad1630d159d7d1755b45f55d315455cc2a618ab195f15356c5cd5d0aeabe9c95a2661a254d392746689a854935284b395f4f4cb0af0b495e1dc324ef13e5d99a4f4354bf5740c52bd5d28c176bd825e2fa5f9462d24b9a2628ae93d176afac603259f5a55b28a27a17e192afb3e2fa6246755f59c33ea3b06ae8be9472be17e0d52fc60d9d59c2b464a7aaeaf62f62bac495f192b19be2e25a429464ac61835f49eab633a28c6289a851c69314bf574eb4ec3445a84d94a1ac479a22a45f4a519237c8d16d0d15145295a28a17d314b69971a6ae83a8ad28d750c516a35456c2a440a8a31a5b5712b41be568d55743bcaf96d15b4d42a5910d24e83484095aba97e1be2744d57d31a5b42fa3696d15f19d5b5351a616a1a656ae2c88b8aea588b68b698a18d3222fd6d4d45ad5d0c515a2344e8628beaf6246b684095d15b2e24684e94a9a94613a5ecb597e6885bd6d17b1355f53b37c574468ad0af5ac5f9a6b38ca857c57d235a41cc3bcc70d134c57ad60891a4654ae91a0ee6488114ab8a6e0d656d3b15d4e448c5ad335b457c33657d8b32233262ada5e45b45e5915c43bc69aeaa399a06593a13a469922f6192a98c09534d42da4e8ad51c56cbd8508d597f2ccc5a8ebe864823c9d2c423cad0b12855f37c08f1dc59ca395e284ad05095a469a62ee2ea40840abe5aca399a26a234b54f557)
(k 8 13 0x5688d5a44ed7d043ace28e5fada5d42bc4e81524face6588d57416628d6d0cb049966b6a7a18f5b46593e08d13eaba7a574b313d2da574af51c5a4314274bf57417e2cd572c617b6745faba9ea762ea5a4a9a5e7582e65daba6681464f84e8c532d5304faba18717b59d5d0bea6aab94658c5749eaa69d827ca309f1d62dac8aae2ad4737c26a9185195d059ada66a8e28e9e86295d0a32b431456ace15a2cd3d0b31732accd54c1265689519a589a62be25e334afb3a13a335572a61a615f24669aae2be9db1a1a60d35bd472be56c32c34d4755c2b657c9f0cb17e3dc9328e9fada15e1362fc6fa761362be5ed3b32c4ec34d5f55c2d61369195f2ec598919a69b9530b31a6a3aba19f6341475bd672be56c59c698c684b86f89d2c5912cc24cbf55d6d13b09315e7b9831960b34ed67575350ad2da4bca982bd6d196628b587b936ae82acf72342bc499530af2acd3514d5)))))
(br 105
(br 163
(br 185
(k 8 13 0x7e8ba8ba9fa33462d9158436cc8861aeabe8568be97a2ea8e86199a0f51ee66b2aac836c3acc5b360c93bc7ba3a235590cd3025e4605710cd1eaba986199564b89aace8192669c9674c080db2fdbf674b30c52bec5ada334798eb1ee0cd62d91584be961324678f30bd1616b4cc986336332d0995396ab9535d42e47bb3a2d4674a715a2fc6b18b2cc16aba98ab683f5812c2b38ab8ce98b5b43cda504691d694b69d634abdab2b78ac8ca8b690e30ce11753ac3843845ed596fc2b2334e16bc2b2709aa186564eb2bc564234588b69aa57b1e12a08d2bc5098624c588b7030d813ac6756d2f42ce619aa5f82deac8cd18a6182a4c319a2f4a115919a3244396277a661621266a8ef19e15e4b82b5c917933ac88beace5486451d068b22be85097b6b47e8c5adab78ac91d69545)
(br 145
(k 8 12 0x16d33e0bd5b5670579c3675590c0ab2584f71e65659b59c7158b0796756d0c3604674acafa1bd59c2f5595e4b89ea30219ab097b1615f4b882f59d5e436c4d97d2f4539ea322186e499b67c61ade0db30d8123c644c78c8b661aabd8605b366cb318a19f68c2c5815e56d55c66c618589e60a91532f56d3d5750fd2f62ce5e4c9861af6ce97d3027097a33a2f27080d2668709fa2f4bc9425f58167c5e466d7d1aa1925f426cb3179284e155c5ec5f411ac997b564e108d17d19d234c49c23559f2bd5d)
(k 9 16 0x19f10e694ac8a912a17a3f4db1be036d8167c5aada7a87087e862d6d159674bc9c25e877867cac97a70b0233a5649e8d6aea7aade27a1ea695592ea6057b037d9f28412a509c25ec3f412a61af60c4b4ace8c93027097aae8e096f1596442f57927a342392392c5b2231462d9d2f20cd644588e11b6c08478f52d56d06d8e10c09426f86756b2da64b16316bc8ceaf6ae83bcb11b61be8e8cb8890cd17a66d9116a322bd986baaae0ad152708c1075a364ccc516a3020d26046d1812a4ae9c2324ad14523426aba837ae08da6655918b2ceae98a2ce152ad96a5087086197b23a1de5898a18a468589fa1665a95e04386138459cfd6042bd9313d08759c3847e96730c5ed5919d3ad6f16f5d41de2b2b79861596045656f3853318b18b30cb398133eae97a0ef24c21d9b0629be67824cad0cf2a41cc21c499525a9c22ba2ba10e31ecf8d2cd97a019ec797a322598d2cd88e98a6d8c989704d4c51a44397115e6f86295216a688548af2f4b10df19f2c45c8bf2ea2f21de648458548d26f95a0df67c399592f66282a4e12d43ac70854af210eb78cfaba5e986ab8b784f5a517b564a28a2ace468ba8ba99e2b46916f16a16a9e95716715a345450bd36cba825cbd11a2b4234d1564c33d57d05c4beb16ac864d8b2d6624bc9ab0eb1422b23dd1d18615f28430d7d67d8157462447467cc3604ce8668b12a6585335d41deae82842bc5e99f6755d30c2f55f16ebd8558f31d618616e668e10c33545ecab2d61d62b270b1e578d29612d631657ca160410e30cef3560c59deae9591595f59d15d27a31eb0864c8709530c55ab27083259d2c2564eb2f456418b6455930cf55bd37)))
(br 158
(k 9 15 0x334cf15718f3340c9142b2aae5e8ab96731ead85e96558cdb0db0b33161beb3aca1262de618cf17536d5716f1de5eaa60304cf16e2acb0ade56d8f605c35646255d31a1895bd7515d64cbd9630b78cf1810cd33cf50a93bcc31752c5575ac574b18c798b17a3167aaeaa9a6e2ca24c15d5949b1822c42c4cd1652c6624c797a6d8574ab5ac2caa99632d65bb0e10a5bc10aab9ea56c61c366d798b55cdb0f559c0ea608cf07799a1667a91a165214624db2f437c7796216536c2146d9de648ac95b18936cab0db2dd8f1b32f61653256f1672de5158f19b08d63cb298956cf306698611a254c90bd15a2bc2f4ab23c2ba669e619e3cd8f0ab1e67b86685d8449650a108930c8d334bd08d32417a618c9254f509b1422c43bd870ef65c3bc5e8cd312c79b6b5ad20f55bc152708f51b609b5d46797aab85f8cf56c30423a234a93847a87095b0932a4b51b61de384ba846b4a2d4bd16f2ac514b763c1eaa285a96731ead9e61c20cf2dead95a02b4a92de619c236d5715723455c548b53d40c32d4baaae2ecbd5ad7d0b11922ca2a4db0c31565685942ba50992334db3f45e8b795d0b509323c24c950932b5570a918b08d67cc49521522453923c2355d26c2ba4795a5e85eace05ac8b62da13121522b46ccb55f463d8516f31e19d62cbeaae5ed591892bab29420ad0b72f455942659c219f1576cc61c9b2f411a5e92a2ca5ecc90c30bd2c4b299a18215a2a4c908702e99267c9b17530e5a443b66366bd8489865e855cbd9876cd6523cef0b3aea050ade16ab697a5f45f4b497b3248d0b916a3246746756f30e2d25097a352bd967316b285d4bd12a2d454b122ea2342ea4a9721b41b49904792a324cd0668da5e85d46b2a42b2b797b0951922f5691a55f42a45eaea50862cb49752545096a16a5a43259f59cc33d55f)
(br 162
(k 9 12 0x4396aa98438ab1532dd8f1aa0c50df35557056942708af33c0c892659c5755954c57477ad6ab9860c2b1e508c11572ba272b698a354db08d05095b564384314db58c629be2bc1627e9b63cd6763c3cc8e9961c20a12a40da2ce549c25682a45d1de6299e18f2846085498f1424e4e09992ba11e284df6f59b314db55c30c2e2678b39e6469eabe87987986798a62962474db2843ccd563c1533545b99609764cdb6ac1e636c6198a3443ccd56742deb58d51bf19d5ac3544bb1e7995e172c7ada5f42e48d0c791a4a8a108d1866882e96a19e1ee6a8952b4f55a41fa69c6aa1e0fd59cbf06a8f518aac82a4a115a3d462afa678234f50fd0b198a589b615a36c2b48d3841c25484295b36d1d07aade6ab1e15d38415a70ab218633d670d2aba7b8589de0c13f4474264c33147a8d536d6b0d2ab22da36c5f45bd1d5658f18f61c4e4634aeb9e2fabdace79831ec891d2a430a7ea721575655d15932259d6f54d73)
(br 156
(k 9 15 0x1bf13658caf848c57cdb2f42f55d15aba82f67aabe16561cdb3341b65e457d656ed8f0b285b58f33a70a46366af83d58917b57c6f98630e798c795f36c18643b36b3833c284ab33460859cdb0cf57cbd1b918f24610f33ccd15d1b92f57328459c67afab286795a1c25cc28c952ca1c2b99422465799a19a7a8254cd31457c48c604bd99157c7719e2f666ca32f4c30cd085344628950a10a336c7097a5885ccbd9c23d457cbe99e17a2de7aa462f62e6146e18bd21e678b763c8d56417a0b55f45eaca0ad5f411abe9522f408d2f4aeab2b9b360ad4d45e96215d17aac8bf1910bd564cd57ccf05e4bd5945b4ac8b29592f4bc91a1420552c57d18f1bf5f4cd959234e148c254508ae9523043f4b10a9162668ac85b4651732859b09b2ba33cc787e9632c57d2f46e45e4919422c662d870ae83d15d284bd0b114263cfd5f45e433d8b142afaca6d86cd7d019e70afab3b3664417a575732fa0cd604bd97d48d5918d10f60459d9131617abe97336c1ea668708c519a12e5e9b6095302ce8c5aba5f55957cc355c66421e6daf217a5cd5d0bd5d45e448d650db5d4cd07095aac8b78c39892c2b38aeae619a59c59c8d5e5e10ae8aeab2b98b995d2cab78b98aeab2c28568c798933250aeae6862d670d9ace1d617a8798d62d750c398f31abaae615a1752c65097ac28b98c297a19a1de5eaeaacb721863cc594e10f51ad0895d4cd30a5e8b10bd1b330c312d68b098962cc29c258c79ace5a80ef37ac58c59d65e98d5d41de2f4afaea668b98bd5640db284cd0b52a4568b106b4db58c5d5bd2f57964553)
(br 155
(k 9 15 0x58c33418f6ec6458d334f52e62f5690c3ae6ae8798668c798b2f433d733bc6f8334bd3d5750c90b499e668628b499a5bcf316f3841629996f30d6b05a4c367d5f13354c26d692ba2356b0b499ec79633dc2eaa99d616b2bece8b595f574e12f409996f30d6b19e2de67d23674ad95e1860955bcad9e623a2c4c10b33843cc04a9e6348e1284c306f8ef1e63696266833cef09995f16b5bcef30c5acf70b1077284519c25eb0219e2d2266618c996f33c5bc498b798eaf9de18618e186cfabe708c5aa62a6758ae8b4b2619a69c3558f67c2856f3cd7302bc891366684a8ce9125e97d0891aa0b497ace97d2342f4c909511a0a315e2dd9d2242ac468f266857dad2fa2f4ad1ac33eaf89185a456b3e5d55f30c5a430d335ac11a668c91ad2f5630254cd17ab48b7a6658cd516905e99eb1aa6478694bd04b97a618ad16f0c5ad25ccc097530c2beb1b5a66866aa6509eaac8588d50ef19115d21cc91aa10e70aa609b63cac877862b1e17a7b8e14746cc31e669363846f96216963c9a8de83358f2e6ceab2574d50ad19a31a2d26697d2343bc549625756b0cd1693d46f462d5d56413677aea11219ac89be2ba70aa66782ba70ab267c1592bccfade2b2668970f7574d50ac9c25d5530be979384b148c4cc19ab58ae19a112b599e2fa574548648ac91266865ca11263997b57c56417aac9816745657d2c20c5ab2604a12faae9c23ac5646545656b1596040c96748f5c4cd2fa5d4f50cf04595a26a334ae942142648a957cdf30d57)
(k 9 15 0x2cd6d0c359c63c644ccae6acade31aaf8b297961c1932bac3a1e59cc78758cf0a130c59c439e63221867597ab787e8cb186594df5d41c215a6f99e2de1c267ad618a146c88ba96256433d8b0b7986b3aa637230e648619421ee33d8b0a116b1de30cbd2da3559136c1c230c21cf55ac2247083f4c319ec88b11aa6d8c696f0dbb16b68c59a92eaaeaa6b985699f16d565912de5645b59531ab38cd8b6962c08c08c95742ce142cf8a73f4b684397e33cdb0b10b111a594bd16f31e6a9ee1656446755919315e33c548ce95919159d6f5b41652f4a1604f548c32459cb39ea37ccf0bd5ac648e15945747a85eb3ecd8679620a1172b28c09930970cf92e348c599f5742fca966cbd19f1361beb296b2466286f86f98a589b61ea1fa2f4db07aad66acb78ae82b9525bd9b16b5cc870c5967574b79920ea314df30d7d0c69b6302ac97503f4a115a6f8619712b2b78e0b02c882fc6d91e3027a82359d37c62ada19e324708f50d0aba5f4b69653026db16afaae15216d0f55656f21e1c2322b48ca99a1915bcb4ab25d4192196798bd1d63bd690e10f35a5915b58f54d33))))))
(br 145
(br 112
(br 156
(k 9 17 0x17e17d59d9f2f60af3dd870bb8d2af6578c4a1e2ee6248f17b314b395e19659c2f4db43d6d0ae9675dcc498e312c0819e3125dca32850f16a3c22d4af1952ee2d4c702350f2fc6db4abcab61950a12fa1ab382cfaeeae98f28c5ccc098eb1832c6782f56d31d5b57c694ad8b3afa2d56113706190e2bd0f2c617d166694af16334a5faf61632c42c6cf9862c6bb85cd63234c985799f2febd94604697a4884895a2e6166b397f0bd2c4bb94616232a5097711a669ee0af2542ee66862aba19a4a94206d5f4a50a116330cd297a63ab20ac96743cb7ae621ec785196f32d53066cc35b415d68461cbbb32342bc99519d605f5284332654ce91a60467417ace91abc8674a10ac91acd8599595dd5d061ada19b5b5812d5e1059c62b3618abb8b35b430c5fd772dace850b2a2da59d816e415a518b30af16a66c674d991a6785898e3362ba2c4a332c31cae95905f946cfaee2e6152cd8628bd28cdb04685897a5784685eb66548508ce91a518548a32b40cf59db32d4c35f557)
(k 9 15 0x15943cc3863ade0c715e33e18633e64caf09b2f4c75bc2fe186cf9462e62842fcbd31d6356537030dbd11a18e30c578638af3345cca36755919b14618e588ac986be85984d98e2bc33c5648d28c2bc5197d30d5d0b3b02199302619a95f43dd771993242b4ad2a59b59c598b10b335415ebe98a18a664c899218659cb55b40c91421e8852f4518ad0bb895284ceabaaca6a18e18eae8664ca99156433c548c71676445aada9aaa6ab81860ad215ad28c1912c46194666ab217e2cedf8d52ee14e618284af0a30a36ac5e57b17b59cbf19e7b830d9f0c194617d28c28d8967cbf2be0a367ccf58d5d0acb3a2b2be98d066ab25f5810688bd5f42ce54866b1a61ac22ce284c6861b02142bb8684a12bebc8518af2eebe8bc97b2ee64abaaba760bd58469463cb3ada5f4ce95e0d295ecfab233a3f4c183125dd9d30d9f056b3e1fa1fa4695e15a518cf8469465e833ccd1662dc624604fd2fc2fcbd284f757433a1567bada05f85997ad297d17f284f71862ee2fa6046859d30c6942fc62afac48469aa57ababd86cc6499a5f411a578b7859ae6668b99460bd30d770ad1af33a66b2a2fe2fc57afaac833423c26cbb9665f84d99e7b85995e17e19a2a4cf28c18a0d25999a2a45e459b02618324cd1792a4db5b42f22b65fd812842f6598cf18636d7d1a117f2f6519773255d55d47))
(k 9 16 0xac8aeb1215d26d7b15d5b5472bc19656d3931c19e2fcb98932caae8ae867c0ad2ec8d03c91a55af6057af6cf93619e5a4b757416eaeac69d9aa2ba16f6742355d4d55715d19d17b5740cd33d6d55c9b15d2dc2f6ae96d2ae68a8e7b80cb57cb692e2b255cf713516d137564adade2b22daaba8e5a4af19d1594ecbb354f50b38c32f46085f8c167c67c65d753245d5953f49704d9422a4599ee2ba17d3dd6d27415d12d9f0bf1cc2746493663887866cf567c2cac999b2fe4d847986518cf861ca131e3025e850b3e6950f051b2617acfa6a31c5b8c559d591670519fabf98f58c2747a8ae850aca5e83d463ccd6442757d5b4628cd866aca65463d910c712e17a6aca90bd2c57d3f5570fd1ab55c55c658b29428796315b31d5f4e415b5fc6258f19e5186256308f2be2fe2baafb0e7e97615215f30c4f9653f44d4b29791355f4a355c4d433c6259f5741fa588304fd27c5f4a955c27d8f3dd3b0ae89755c63817a19a508bc98a879fa2b663a7258d5307e8cd28412ecf97a1663f40f2b69362842a45f45f4b6b8219b5b59d19733e5f5793f46ac575d11aaaf92eab8574284bd3dca351cdb))
(br 135
(br 112
(br 159
(k 7 11 0x51ae62e628d6118f2c65cd6d1930cd5cd6505849f2c66586596e16e498b2956b582e6604b75745585b45589f126ad96332d8315d55c9332c2fd731612945b42855d2f4a916509332c24cbd0935cc514ae9426384d8c79651e4648ab15d284cd15d17359458464d654bc314b18a116116d56d7363ca3051ae639ac082ba5096528c3acbf13eadb066d84984bc73126658c19562e62ba24d6336d5f)
(k 9 18 0x1862de17ab6965165062b322b2bc9422f45945e992ae867828cc3051adac58a164454c33ca9986b386a85095a14630cbd56430c6286f94a2ba079314508c9186cd946146142ae97a2ba549b6aba6a17954c2ba605930bb98131d330bd0ceade2e6b18b9aba0e6ab858c672f4cd0ae99a55caf0cd37cc30244c32a65e9d6061aeec08668c097ab18bb8c599b0955dd730bd6755d0a999e674c78a9986ab946ac8498af2ae315614dc126cf8cdace2fe0a367c6957f60c6cd671b934a2ca50b1e6d860cab5dc5cc27c55b06af87d5f457885122694518be8a32b45889505f5676f4ce94a15634a22c5789330c2ba5699e4686b4658c31832e630d852b428c7585595f31c2ce519b618e28cc32f4674664d2ae6ae9420b292a3c8678c32342e6cc95d061b0265c30d7f6b460c26e55aee3365dcc30ab5bc6055f0db5cd9d15b2deca94266ab21b60cf5f4a3032ec59462ce564c333c24cbe8ae9732da5f4a317d30cdb66c1bb564c35dc36c19a61ab2afaae0c51e460cb38aeab2468ae9652f2614bd0b7b2a18b5cd5d312614c685646cd9921c314664cd2b26f98f0df31ec4aca37a574d686d967785792846b463cbc9831b359d650a1126c696aa9a7211a15d30c97ace32611aaead619ead8b596708d0679462ac5b95a314a163c644644ad16218627c33c58d2f14656ace2ee19559cb18b39772f25bd592b42a56b2ba508d50ad0ad284a515d314cb030c9314618665ace16f2ba6197d56430d9105a85f58f2a6518ae942b38146569425f5590a1644cf0629622a44a87e94a6daae2ba3621ad24c6db32629910db15d2dc16d63ca333c578c362c1b3614d6b322a6c894215e146332ae88d28411a52b3aac85f4ae8a930c564a312f32c21cdb0be98d33c5f4db63d6706657d2b4468618618b717e548c71b67e856953574574d517d315795cd45))
(br 106
(k 5 8 0x7d58cb73dcab9531732f2574cb2dc6fa8a0c337d350b1a8a4d416d4d55737cdb)
(br 109
(br 162
(k 7 10 0x13aab9533bc1b56d0a51425489515715709728425ccb64c548bb3f4c10b98cb274d11632b6332b48a993a1525741cd6716730c5a463d7d58ccb15d1792e2588b59862ba2855315d193186be93eab995665753f4b89ad1ad5b4ae8caad219730c6b4cb8d21862a44e9964bd7d5ccc5)
(k 9 15 0x3bc618970bd1933f5650975cc3f4df064b0e18ab28c58bc9925eaba13a2ea19d2e6ac95324c26dab1bd322cbada4e9920b998b5f4a50c95b4c104e9924a81e55315357412628d9b5f465864d7d2ba4f8be9675942fab693a628c59811910a992eba86189b5c4c93f45ac2ba5189709364c21d730972ba59b3615225c6a55d54c2a465c9730cbd55c24c4e85b5892f430658d693f462c32c675735b45a56357c31eb4866b36ab8608cd96628c3267e8b498aad85e8b699ab1858ccd2d26055f594304528c905189f173146b29927e81e464ada09f324fd2d26282dc978692ca2f265ae62ae32cb29660b74bd63335610b31462e657c19267d9d60c7b0cb16b55c9f05998118328cb18b918a50b120c52846a4c95955d4fc0bd2daacace067ca14fd835744fd731ab30617a5ccc1ab2af8c185e9fa15f3340bd62579162594fd284165284bd2da75ab6162142b297d051acab6864c9b1d617d26c5098b1651425f4c528c6ccc58b6b86598c5ae62e624c518b9b5661b3606b30d5f55c31a2be3bd8f2e618a199284ef594cd0c5142ae8328a1175322142499de5e83c85eb222f22f26682f266b6619ac58b1594a10b2942574c53f5534e40a99672bebaa6a1362baaf865a6a4e8b096d2fa2846595210a2a6ba8ce93a7785f8a993658c59857da92d2ae83e963166658af98f0a52d22a6c8aca574a10b695224c54cad92e2c630cb493aab9fa1573bc953245f46155f1754d432cb184daae0dab49fa1811b46155f052aea564c0a6a2a4a11352142ca5096925432c664548cb5f4b19691352849d3042ea604fd2be059b22a98778a92c41fa59b361533f4a12be14261aae16363caf8b3963142c19960c91022259916919257c9504a992ae830e64854c816e46656930214ac89fa50aca668b38aeac6152ab8c18284b7152b18624a156c624bf95d15d61d530a989726c54aae758b488f04d91eab8498bb57cef2f53d))
(k 9 16 0x64ab217ab7a6a17a9c80a1275570cb574c94f45bcc50c5514575830ad8bda7e17933aad9595b4c91591866885b4b099262a5e17a3064682cc574bd5b416f4f45e95d1572da574574bd5d4b34d4c954c26a04ba6a5eaea5b42f45955d4f43065e8c78bd4dc5bd5356433ac19654fcc92dc60c28c2ba9aaca13513e51aaea98af8548cd2b457cc515f1590fd54c3355f15f4d462aca26a5649e857d6f54d572844f413e9e9792ce3155f28a6598611a196568588618870c32c4a51572ca4698215a1572b5533242ce23463ca128c5a455ca2afa234b13142daab8a98b6a7ac78102619424f55f0284c357c9eaca6699e6f8f71592be0eb59412a574eb2f42deb2956a98a9ae633a57c18d734fc565331531775749f92655c2be54c4f462aae6f89e89a93d55c24d533242ee578348af55cd10518ab8478a3565392de2ecd12f4177654b78af0a55dd811692de5d5730b497628cbd564b08b5851ae654d5d4dcab8ab82348f18b644322bb98b2e65d4a116f2beceab22dd391590af97723d571960ca204bd4f4cd30cef))))
(br 155
(br 117
(k 9 15 0xad82fcc514611a314b32f431453846926093314a3093276599e618a25421c2548f23411ac58378af314a30974bc1392f45a53b3144ecb32ae5f9862c21fa54cb1854cbd574ad8c7aaeba88517a5ed612d20bd51d5d2f65cd5d169584ad9634ec30d572fc0fd5a4b797b2eaad8b197554d2f16f2c65a433ebb97b0bbaf6578674b49a15dcbd5741a15ed3b5845fd530bf13b2f6598c30b5186beaae9e825d6317331eb78b4861ade2665a5930c355c2545d8af17aba85e93b2ae16eb9aba778de89d1692ae5bcbd04ab2eae858cb796e2ec518ba197366b989daae3998a2ee54c15e61ade2a6aba6aac9921862b2186ae85b8ba9265fd530a926a798b197b4bcc931c5643155328e18a7f85f827677957324324a927413aab96f2d25746091a2b651c58c65d575644ec574aca8e578be86b17e0ad8d6a3aba508ae9632ae564a305795757575314234f530cdf0b095728cae86193f16f51cb18674c0a8e0ce8b3234bd08d03691a5188506b48d694913140925e9429daba16630d572fc5bd2f02fc598a993b284684c92f55d17d58c2cd611530b55f55702fcfd2842fc5dd632ae528b195b2ba5e818631ca117aad9612ae5ab029e8a989d97725e5f8c918a0852fc598c9139314b79a50c55f48d1a52fa10a648b999d2355d0bea72112c08978b7186b782546959d2355d0bf0ca0b26290a17308d6755d2c655c5dc97ade64815b1b4a31229c8124bb9462455d284bd564e1)
(br 112
(br 174
(k 8 13 0x1aa0af254cd10a0af25409a4898a214bf0ccb56316b985dcaf1a13dc51b3a1660ab565730f7146166684df062b42bda760f72f4578ff2d6146acb3ad291a18e11a628469465ccab97b6745dd872bc63981314bf08d2a43526b4acb3a5e4255813347915909d94631c4485995a2a4bf00da5697e518c715e6285ccbf0d13dc2fc7b97a55c187314b9b3e55ca32357d051caf0ad37cc313f3cc15e37d3b2fe675ad0678c32b40c35dcc098e5ea7a1663cc67851c9d97e518af18e13b28c6397a7b8156c98a98c32f4c72c655c7b8569be2e6276ab97f17354cb197728d591790a32ae2f2b9866d6f2f25dd9d56430c518b189f15618ebb8c3565811c52b2664d2ad6669420be946186b186faf69d84ed932bc28c37c61af6ce82559d1426385185199a0a358cb7ab2b9830cbd97d4ec6855f2d62f2a981462bd5933cb355cc9)
(k 9 14 0x1860518604df60c28c619833355b2de58c6b55f4e45f5575e42f6142b196b604a9863abe1be31c2ccbd15eb789d97d05fad65f458c15256b02679661522d6c08b58704bdad6c095e2fa66ca330d574f43cc55cc313f16f27e578618f72f49d854d912fa19ec7aae5981bec1afa3347545eb4a27ed698a0cd30a648bd0cd1fad28abafa17ad6af2b086f86946b5770bfb5a5f53b28c28c599beb18bb85f53906194258ccd5ccc703cc5dcab64caf98e2fa2f460c2f52f1835dca358c17e798ad986cfb0230617a19d17ae18b32bc910c33346f8668979732ee578284be94a2542ee7999a0ab12a50986c086197a63ade27a5f42fcad0bc9be488c30b331c33a1023f99e21c5ac9f0a106d0e66f9866685acc32bc1fc67afe5cd5337e5f45cd9b31e254ce946ab85682fcb30d52fa12a56986578628c99a52346b4be885302569461de30c28cf70558be91a9c8612bc28c7b90a5e85acbd06197ab78ce851b02bb98e35a2dec78c7b4a0af64cb58c9aee35a11a18650b82b7b3a09533a61aae14632a34a5e8618b79e6d69421422eed6828ca12f4ab604cd4cd59))
(br 119
(k 9 16 0x2b261830ca131c32454cab12626c09331cb9ab25db260ab5ccf70a39770bd54d9328c08d31654cbd0c131e17a30553284a305f59b31e5198a3255709dae660c4fd5f063b2619eb7ab207f8bd5ad594cc0bd5cd592ba55c08d5653351c2e6cd99333c102234cf54ca3051cbf4cc54c56452942638b5a7e79860d590b8a8eae857caead25d8ae8564f55bc382255592d2574a131c51ca309f234258a510219e12a258812848b15f116bd87156f1cc578a9946ab8ab97114758432ab4aa62de5d42eab58a399b11ab78b7b06ce85d5ad03d9422fd9d5cc35a508e0ad65cd8119d09f65428d9b55d594ccc33343345195301e6b79693d44cd8f564a991e19a27647aba0cf18647aae2fa5ec2544e8bd176b48266be9695ccbf0bb1464b83f86195e2b25d99219228d5709f8bb5cc9d828cc355c8d314d11832763020cd51c51d3d0cd5c4b0af660c1763d467ca157d690b11421eac18bd8f551d6f0468509622f66482c415ccd2859717eafaae6186054728c2e2518ab54cdf)
(k 9 14 0x5a42dd5904298a62c3153f5cc62d3b05b8af18eb48bb0694bb33a2bd6916f34a5a4c98b4b3a639332aeac8b095926a7b84ecab2e611a4d4935743145bc7ba6a799aa066abe5a418eb196f2d2ac9861aaa385a4c354c5a458c55abe6782ba33462ababdb3a1aa564b305ecb35742aca364d471692c2565b30ceab6584a3b06578334a118a09b28427a334a115f5a4c1066abe51cf509c8a32c6574a115d5ecb498a61814650ab65bcb1850863ac6af99ec085f4c5061abe9e82ed5f5642e261862b1218554cfd04098658d5f5a458d7b0234b333c6a8c98b32ac334558314cf27ca303cabe5ec33ebd97e08d51ccd15958cc30a32fa57c7e89eaf664aba9d89a8a30ada762cc9f08d062aa62769a94657ccf046b2e15b66cbaa6a2e24d42c465ccd315530c918a1363142348f135284b10b14f4136ac86791a11a314eab3a5d4c6942528c933419abf8cd97f2345fccdb7e0c966d6f1ac1cc68d6f2fd5f0c8abe2decd95b5ecc355cdf))))
(br 175
(br 100
(k 9 17 0x2a5ab2d2398574bf0bf1fc53ac630655c5f4cb2ca2a6c8aaed58d49732a6ba8abad208f30c9fb3e09355d8725c5946acb2ae630cb195346c29c27ab1942638b48ae9634ecbb04a99a13d58c4f4bb0cd13d694335691692ed3f03987f33458c6192eab9b613d55c644c3ac619aa98d50cd0d7b0a5e4b99b69f98e7a8618a92ba0fe1522fc294cb1cd3f16a1654f457430d3d55c5ccb1a7e639c20b7ad25d830c2cacea7a5d9475ec16532ea98a736c1b63992646c61aae18320c36c558c1996398356c196936c5bccb25c13d2ca4b9fa5a4930c18c1acab49732ed3f0b79862dea98588aea6aab83d8931732ad3f31cef1630db27a27e58c4f5691635ed830a115d5a4c316f2c65a5535946449e8be9751914d42753d2845b4316ae8c34f55313d58d571692ba2ce619532c61421756453555c1cc36d634fccb13f06ad7d0ac9826757b2f25c4c3196ab8674675a15ec1866757b5e40a162cc35f42ed8717b6155d11d1aa5941425d85d8ad5c4558c112e1822ec9d0b8b56ad986b48b28b2ac62f2ae8b29855a5534ecdf)
(k 9 14 0x3144ecae96d1652949e8c493ab181cd8313f2ae608ab8c133eb98b28b99572ca62ac60c51ccb19692c44e4428439636ac832a40936ad9f25cb497a7e9b60a51471474eca933428e2b251c8d14a669420b11572fa548d22de2aea389aab62a4a131446c15b4e49d98a6f8a389c825c9d2f4fd0c52a55736cc317917a17636c67ae627e15736c318cf5cca10bd24c13a6684e4810bcaae285470a1294df30c0bb24cb49b60734fd830bf94221c2ae67cb48d213ab7893066aae33cb794245986629de2ba55c9a9830c313b36d6313b2bab29aa0a10cf334478c50a9254c308318655c1069c8658a397a5945755730ccd46c1960db5cc469520db2a5631cd3f0c09420e66582947e93d36d6315b0b10812b4548d232c3355d19a302a38da2fe5693d1fa27633aa391a0c0b3aa38c8adeab942619be039a7eb985cc612fe285390a14f427a6d8c084aaba30e9c850a7a49ac6639c206689508f4f4c317317915327a55ca130c4989eac663833d530c74fc594c316d51d1b384b5))
(br 180
(br 100
(k 9 15 0xb786a8c7862ade75ada0c33bccd0af16f2ec18b55cb19fa236779b612636c5196333c594b797b3cc33a33ab2a5e66c56d5915b60c2fd770ceab2336bb9831995956f0ceaee5955d0ef0b6ade61aae758574adb06306d998f37d3d0322b999a2c6c79b637c18a334f30c50972e62e625db708f0bd284cd3f4db0d29e631e5944f9b61fa2ec2ecc51836952f2de758c19bead84bcb78fd062ada798cd1bec796b5841deb58f316d0db1963bcb686db16b99bd60cb2aba9f87593f18309d36c2ecd10db5740c3274db19d5c4274d117333a4a8428ceae62b64b97a2b65cccfaba758214ae9d67998a2b22b25d8beb2617f11a3455915927cdf1aa067ca337d8718359c27cd55747a8574ac9d679af613e56c314568c59670c18f6234b2ab64094630eb18ad97f3062b6ab89f30c614c7855b06146c3aa631e4bc1cc204a32e618756c9718360cc59872e68e9655753f13f31e27d570c28a9ae2588be8618b156c61553187574a109b142558a737c2ba5958725e5d9b630e166bf8598a10c5061ab6e094634a61cbbabac1850825cdb2ba5189f67c1532144e8a136d9105797f2044f9850bb942ae8bf9669e825c618bd56c5c84b98a2cd2f3acfd05cd2f2ec17e66aba31e126ae97f18f5cceb0c199b574336aeae6306b2a7e1d60832bd930c333424c9755c37e9f89f15730cdf19315737d533bd3b)
(k 8 17 0x609d60db3acbd0ef33c60cdf0599be3cccd05e4bd09d2f4fd2ceb98399420fd2f4930c115d2f4b3049b062f43064bc735cc575653145acc198f58cdb04d9ee2dcd5021431ca136cc50b998a574d10b798a2daae9aa0d52bc6584998ab09e69f8618cf16d0c14f47786298f27a2ba5e9fa6daae15b3cd3315d06aab23ac2d66a8eb1beaeaf605dda52ce6a81ccd5334f71b62b2574eb2dc18317b564c337c1be6951d0c48dabe8bd36c1862ccdf050b126daba1813ac5ed5d1462bc669e66280bb982bcb065ec60c28462b3e5ed735745fd590df08133424da355cef4ec0d23f44a84a85d8beaba3485d95d174c50c52c45c9b618a6781e64698a085234628629de36c9d34458cc785fd3b30cdf19d15d4ec16b5759d26c63d6d04a95d2bc4ecdf13b36cc509316732cb735545))
(k 8 13 0xef61c6b4b687eb2ab783bc3acbf36c1faba95d2daa987099e17e56428ccf5dd574d41d6c996d0384ab2bc2d4f30999673f4e12bc3d4b530c306b087256d04a8c1235a5564eb5bc12a9991d17a3f5612b623aac8b7ada75aea2662ac6a8579c23cc30ca317d35a75af60bf171334ef1c2578a312e618598a315e1de2de598b795eac8b784e9796445bd752fceb05f9d63224b9b6aba8e1593843fc7eaba2ec33e1fe2fd87574c88b1ab2758146708d51de57870ac63ad7b4ec67431cfd30633433a17e758cc99d1966dab619136d571572cc36d8b5b43f5791ad0d560c36c518d69d63cdd3060d1d36c23ac19d6354cb08d2d666c5e428da160ce1018ad4b2e3f5ad5955d0b6b2234a5759b0e10b31472fceb6b438567070b4a0853144a8cd0a328e5eb5a6d8b68f31b62da146d69c29785a9aa0cd366d686d9fa5b5655853f)))))))))
(up (k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closedT5 : ClosedP 5 [] (rootT 5) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(up (k 0 0 0x0))
(pb 4
(up (br 122
(br 107
(k 9 57 0x59c4f82a5571a62ec2181b02e314b711e784c29812f256c9a8af1422444c8770e611c4dcb48b30ee0dc1681248f5d4668431762443a847132784ec991052a09a72662a50e9f73a2734e59c53866dccc97f05e314109351922cc3b89f136104419966acd295b34657c578972c42ea9b92a61c688bf12619e2bcb58910d61943184b08a0e4068792da314498bf89507a0dc1697e6ac255533025e4af95b12e1dc39847266b086d009e5f93a1141882f13656c1b89709a55c0b8110fa1ec3a85b08e10c14aaa2aa669d53a66d4d49a734267cc9981196324588950e61642a8b706d03a06c0793754cc19630ee1ad5553530e5946786fcbf2bcd50e697a634ef9c7382624b58a10da2745549b9830b2044b09812ca6a4578950ca17aaf9b52662ec148d693705a4cc0c9752ca58c6783d12613c2081716e2541b89711e14c089aa15ea097e2da3c8e51969c804e03cbd56cc998f14e4c4cd97d2e25a4ab8e519614c6487519a2c51b)
(br 105
(k 9 49 0x2f5571a2314558af0c61e4358570961141b8d18bb12a1b4458770e61c43785b0ae1540d8376f41b99f1ca66ccb99330e614a98c901a2240b80b16a1cc358630b611c1e82d00e3340f48d31e2843c86d09611412a1ac2584517a10c1482555cad59c3865c47882d33e2cc5784508665ada7342ce1a4038a113e0fc2787736e17c0b96e2643986d0d612c16aaa1ec0eeab9a532e1ccc598730a2ec578ab0f21ac2b84f0961141ba6e24d412be1942aca98910ea154239aa56cbc91b0cc8a914e1e40f97e2b45784f042635059e13826d4d99a10d264cc798730254c788e51762ac3d9370e61542285b032c4c86f09603dd50925a95506a6ccd299d332644c396b2ca584348670c217c788d518a25c3c85108e1057537a55c3a8574e42a6694d199d32a604bc97718a1ec3b8710861e4cb2b624c358af0de2ac4b93719e2cc458734c40c1a72ad8a111e1e43984b0461b4319221441681902e55ca98f11ca2a4648bb16e2ac5387b0ea13c2d8570aa1249b93104207d35)
(k 9 76 0xa9a8258c32845072034be9ff3ba734e59ad34a0dcca9852f63144189f1122142b8530a21e4668a50e22343986f0860912cc518970e210c1e82502e5b9d938669cc49793223445085d33c9a9b331a60454d313462bcbf9772be1dc3a93f236714d59873064dc5689d15626c4a8931161ec9986d0a30fe1dc338510860f40f80b2be0740b80d15e68cd09b12c21741d895116644b18f114a1f43d8750ae12c2282302aca32bc1460640b80f1bc16309a0bc1683357d3914605c4b8a51321a4b59f339a6f4dd9b333a66cca96f2d23245987108a0dcad93706f116184268210f21c42281700225d336fc298b72ea16416b4cc9d12e1343c81f07e6b4cd9770fe5d4b487709611cd783906e0bc0e96f2fe46c658311922dc3288d2ca58cad8b908a04d670220da6697e0bf6fc5d46484506e2e45986908e24ceb88f12e1e4c296f0221f42b84b4cc9a82916e10c9b98f0f6334bb554da85b4bf06756732663cc19812de594b19391361ec3a83f06e07c08adaaf9cd37e6dcd999b26a3c4528574fc2d8b1112154ab95330e1cc046ab6554bf19673c069463c4e09b535668cce9872de5a4b195f1762e43288b0e61c4288450860f41d82303e074b38b399a6bcb98b1051aaa67c2c8430769a99e6a8a9018508602c1f839052084098050062b4cf32e064069962e567136764e688b36e70cd59a50f62bc5589f0ea18c16eaa88d06a05c458750de194318450662bccd0da4e5413d272cce98d2fe5e4bb95f1a2314548890b384916a1842c83d332654c29792ae4e4688910aa14c2683b06e0d41982f0460840680b5553338a6048d87319f56cd39873064fc9b93512a24ce5)))
(br 114
(br 170
(k 8 66 0x2ae4f8ab3aa71cd79ab34657c118171c22e46a8bb0b20cc1681b01666866ae67eccc8990ee19d333ba594b187116a23c298450760d4d98cf32c6998512e244b39791a2196ac9df2f62544988d1161cc3786d08239c354ae855136624bc8e718a264398235992546889f2b234c3d9ae04d8f66696712a31632a5c44b89502eb9a8272cc888f1a270cc296517311e1ec2b83b06e614ae89f12a22d6b02b354bc8e716f564698930e65b84f967066064328d738e6147081b19e25cae9c32f6594af8951261cc3786d08239c6988d11610d532ee56c2ec5d4ab81926caf8e115634c4088710612c2382d05603c354d130a754cb9791521cd370e719e11c628bb13e1440888316e2ac4b89311615c2a83d02e02c3ca6a1722a42789712622c4285708e0a4138210060b627ccd2f68d83b65aab20b9abeaca667344995b0e26f4d898f3162e4c49792d655ca98d315257539)
(k 9 56 0x5dc558d30ae0ac9c99932e5e4688c516a2944f887106204be8730a202f575058b4aaeb3e564698d115e1dc398670c65dc158b32f60a49ba7232c4891b40a604be96f2be3355b36263cb8826e9a93e2ba604708a967cc89b92c657c6a8a55cc73a013e276cca9892d658c528971061d4308330620943e85f07605c6788537a164cc98f1e213c6b8630a20e41b8030bd354ae9a10ae19e659b32f2385750162542240e8173345745a895564bb91b55c0337f4b98a90de1b4308490320242c8390fa06c0a98f2d62ec558055d43c8570aa1441f83b2b2274272e6aba5bc52821d351221841c996614b8963236a9855c36a7254c5c8a90c211c0787903e5f5029e13be644c29812f65c4788c50aa0a4018d12b233448aca0fe55d4115d4fc16f2fe34d572d625c4986b0ca1642581131e1147085700e3542382c46b8d30620bc108190160140197511e0fd57072334458590ae1441599e60cb1aba6b4c29593aa6e4db9af33a65cc999130e5e4bb9712be1cc8d8f11a22e45a8a914a22436819ab29969f95b2a6b3933))
(br 102
(k 7 57 0x1069985308105eb096301255cb49fb36e1541599915611c2d83102201ce6ae6584de99b32258c1b8272ba639971a212a6a977126234585370cb28cadaaa774d39a130e2f45888b27e33ce119246cd499f3065c4b696526235c908c51822fc5c8b515a27c4d8b7)
(br 160
(k 0 0 0x0)
(br 170
(k 8 54 0x3c84d3c210cb98bb1460dcb595319e3141c8a502a1641781116622c42801565392b634c3485102e5a4ae9b135e55cc49910458578652b26acc99850b611c1ea6a0a4599af31ebf8c988f11605c3e84d042044a32b67ec399573b654c698cf12e2b26c4499af356584b28bb0e60f4a998f30a214b18e115319e2ec5c84303a0644b8bf6b41b55d40e5cc69a721d404a8ba1b42984505209d5d4dc5caea738b79752f65dcad8772be54c138631a20f4178a510a1ac3283f0720445aace16a0ac0c817022574498531769084dca98c917625c2d9ce4d45c9210f255c3a87305b93512e738c30f211cb59571561943185b0860457314a32c1e41581f03a04c0880759ce197f03c85d0b614c2383905605c0880116a709750ea5b4a993524210c658c906e2e45b89911e1b45f9ae26d33354ea97d2f25c49891b15229c5089f10e20c40855)
(br 144
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 115
(k 9 58 0x1240d705e03400afe0d55918272c229a530a28c498552b676ce39a934e5ecbb8d317a9b8cf2a663c5688516939671cd49a734a63cc48d330a5ecad8bd15ace8513165b4b287315d2b65dc10e1ac3080b0b60ec0c80f2b65686909e0cc128030ca35c6983711217c188953122147882c4029825a9bd3421e422cb70ae17a9c85117702e81d0a61241e83b04e054b517a16c2080d4e56d02197ab285884907e0ec1b82d026255630648d712634c0f8870860d40183b10a1a4278650660c5572ee5b4b296315e1bc2e8570a207444879574d9aea08b2f4bf326164285910ee0b61ec3886f09605c0596f1161dc2b8532fe01c19f66c3e86b0ce18c1f96f2c625c38a090be15c1191616f0b60f41882319e17c21916ba8533ce6ecd197b08a35c5c8930ee1041780d01617a1742c8250d21142f8668acef8d318e2bc4687b23c0d9c70478b509e0c4078d71821242183703e0740a8135d45b9731a63244e8910b20d40d88d4dcf09b536664c399aa6b4d598b058a7212a1b4c99812e65944b8430a217c3c95d1922a43386306e0d41781d0360540984581d03605409b1e61cbc8f110e13c418810ea27c9caea2742c85708f5b4e39b53665dcb18770e65bd531761392ee2143b9b53666acd289106a61c698610aa0f40999d3265bc6487131a6045d8b712a13cae85cc0780d4dc489c733261cc296d2cabf9aa16a1e43085509e0d41982d05604c5980f14224c4f88710214c28aae5ecbc9712c620c39ab29a99f0a61442283d07607c098110b24e4648371821a42683f574109fb3ea7cced9d73a671c7089905e6fcdc9b7362194219af352664c998f3061d4bc9712a62e45a8a914227c498871062043986b09e9f8a984303e4e561)
(k 8 61 0xba2944c85711a1cc3682d33c3b86f0562443485f08e0fc1d8070b68bd0ba0fc1699e32cf19c136e5dc219b130624c3a8674e4d197f13a1844d85f13207c3e86f0ae1141f83d06208c4681100e0b28075b42e9e29c96333646c698c10d22b4cf38a654b09832ee2944e89b1261ec3b8430761d417aba8e142a77ce29b732a3044e8911160a44699112e19cd88a51261b4af04e98a1242a8430620bc1682303a03c06ab268cb78c90e26a878aa660468ab6634b48bb2ce6ac0f24a8b10da1842a8530860e4148190226b9932be2dc2ae1940685198b3125ecbb8512b654c218111a624c689850a6708ab10a2b21453916a794d536e6bccc99715a5844f81c2264318311362d4c717615c699a73165fc458850da2dcdb9b532a5a4b38d714a6aaea6c4be97127e2a4508831021cd372f22fc5c887))))))))))))
(up (k 0 0 0x0)))))
(pb 2
(pb 3
(pb 4
(up (k 0 0 0x0))
(up (br 118
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 124
(k 7 55 0x17cab8292de32c4585754cb19d338e6c4d69a534266c618970a6604bd8bb16e1d42640f80700aad84284107a0a53d13d5649a8db3d45797d2c23145f8166ce94219c0f8bf0fe16c318b30762143b84d5bc9d42e85507a013b2754dc9b135669c4d9610e21b4329ad352264b28a90c21541c8350660bc0b81501e0045a58d2a660c3d8cb176104d91622fa4f49b8af1222147a95918a2945089b1061ec0c86d38456881)
(k 9 40 0xa555cae95b16e2a4488850c616c2683310214a30c3284d03eb78b32f22e458c578730ca184298410760a4118a513ec59b90b314a27c3a86d0b611c2284107e0f41d821036a989334e61c2f20ec0c80d012a99b3362694cd9992f64f4148b315e4d4ae86f31213d5331261cba81d132614bd8533025e49a82915a0644b8790e61842b85509e1058b2b23644287514e13a5b81705681106a28c168072d45b81b14e2343a8690c61842f83126a14c2384507e084cf13d3a671cd89a534266cc08af12e1e43986503e30cbd8a307956423c4a8af14e244448790ea1cc328550960b41481d03205c09aae56c6c97211e5bc18c2683505aad9d33622bcab34c5e4b297315a1e4a986d01268c294af42674cdc89b04e33ceb9a527a29c219b333227ccb0f62c604d58c23c59aa67acd099b2b614c54da715733a66c2995b2f219c2684707209c9ab326999f30620c528ac92e5cc4f86d26e6d8ab8cd03e2cc6d8cb16e24c278136ab899122214329750b60dd371b62dc0f8b31261341f9b26b4539a714a1ec9e97601b8730aa12c0f88754cf99eb376694d099b2f60678deb18b30362144387357c5b95b13d6049a8d28d91761c44786115a2744cab26998309f32c5298208508655c5a86d0a606c6189308a1041f83b05208c1080d002ae83f6a9ac6714dd9b9362694d099b2fa5ec488530925845f8791962c4558a70912baab856b022cc3d53d02e443875096194248133d553302c583d44c8650fa1141481f036044b912213c1a8191b2ac9a63141c30b614c2083b2b20ac4d3645c8b116a2acc097331a7ccec9b936a6cc328ae8da4f4c726e2940b4af86b563574ec9c531e1041e81cc1d82d04e0840eac6b09e537e6345498326e15d2058737634c5699a0d305282703e004d93344dab24f4d68b12bce1))))))
(up (k 0 0 0x0)))
(pb 3
(pb 4
(up (k 0 0 0x0))
(up (br 106
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 127
(k 0 0 0x0)
(br 136
(k 0 0 0x0)
(br 166
(k 0 0 0x0)
(br 126
(br 112
(br 171
(k 6 43 0xae86f0ca18c2096229c5288505e204268370fa1943180b2f6174128290ae14c1f83906a08c0385898e34cf39a53423d43b86f0c216c1e9951730c66d9611ce9c9912a65acb38c9)
(k 9 46 0xb31a620c3e87b0d20846195f1cf2fe0ccd79ab14a174d48830f669ccf9931021e4c898d316324b588d0ce1542096114e25409500e00c378290e61642a85107a00432aded586d8931221f4358652da1a431853036b996b0b64f44d84f0951b62944d87d0f614c2881d3d410a0dcd363cc18428950a2664cb93d0fa1ac008732da634bc98728d412be09318621c4187d03e1ec3b8610b61542984507e0ec19821036065815756317f08a1040e8171ce2b658d08a0f41679cec9d538a6f4d99b1356654c98b11562a44187931e5844a8413161c47a8b90ca004af35e69cc898314a1a57b0b130629c1d82103a1dc2e84908a08c6d86117224c3585309e06c63c4282716229c528770b614c2083703e0640b8ad95d2a65043b98e23cbf97b1ea2443585505dd8156cef9b92be3d44187708a0740d80d30cc58b981b36d6333a27a2cc568a71262343d85312a1c42e8c719cdd857c4085103e1e4c72fe2e42280d2e65ec208f51222344186b0aa2b5870c398e21c4187b0b654c3986b0c61542783b22cd986515d17a214349412a65e4438732de60456cc784111a74cdc9b735662c3384b166584da9b335e64cc68a712a54cae99b2fa505ad0bf6ecd31ce02f5630aa1442082307a0b5416acc79d3392714df9bb35e6842f98714a6d4458c733a6143986b3025ecbb8f51ce3345c8ab1021dc0e8478ae942804ef9cb3922e43c841047b82b69dd3b22940e8171a51a61cc2a8710d21942d845046075792c218f2f44a88b18ea0ab663408b56cc78810d65fcbe97b1ea39d9f5ccaf4e419f2bd3d31cbc8bd0f61842983b0f21dc2d8175dcc798b2e65ac3e95f1b62b44888d10e1ac318830d23d43285706606382515a0855d4f47a8bd092699832de584dc9af34e5fca997d28264537))
(k 9 42 0x17f0c61440c95f27a62cc49853065d4b89671923045b87d0c22be2fc3785718a2dc4d8a32ce1e465857ca115a314658a313615c1d99ab1857d6354cd08e736c58d412f65bcb593726a2d4578ab1262444688b09c97a1a616c298410660ac1481b02e0442b4cd2da5c4b387716217a9a9b70de6d8b49352be2d44085f0b6648cb0d30a913a1b41b88d0a61441d8b51262e4528790ea1bc26843052b189f12221c4087d0f615d3d146614bc8b715615f15a114be80316e0ecb79752da0dc0e86f0ba1040c9792e25ac269671964d42b81f34cf19853065cc45ab613934cd99a72fe1bcba9730da5b4b38a914a26c458810528690c6124238450861b53d58cb896b16227c4187d0f614d530c9122234459671962ccc3843ae21cccc98d2f61ec458890c6175572ca75cdf8910f25e49b85b15e27440a6a71cd89ad3122dc9e9b934e68cc598530624c3b95339c08b0a60342a91e30c258a70fa2c44885116e1cc3786b0b60a41081d02e04c02d6f3e671cd79732d617a1242283b07208c0e8170120057f0862bd6338a2ac4fa827a977))
(k 9 52 0x15b2a603c1a8cb31205c2397d0f21742b84f14270c6395d1b60e4678a712a24c20b5a0376b4e097d0f2574638a702a57c7c8410460740bac66ecca8a90d2184bf1561cc2a8cd1bb2a64dc7c8c712a24c4585f08eab997694d199731a15c288f91b60dc5984b03a33c538411960ac638bf11630c438470cb18eb19f93ca6dc9b9dd3b2754da9611ab16a2ac538a30ba22c438790e61ac3185708e0e40e817574f599b32654d3d02840ab020d40f81d032024cd196614378612fa54c6d8c71720ec4988f10e1d4ae88d0e2104128212aeac9c2644ba9351762644b96518a2dc44855d5931e2f4c39792a65d4a08db1962ec448c116e25c269ce2ae3345e8b716a2ac5489100e56c27941157406804fe9fb3da7aceb9d306a72ce39b135a6943b81333630c5d83f15e15c2980b2c6384379792da5049a8a30ce11c54c9a8af6fcef8b72b62cc2799e32c4b893018b1609d0820fc1880f00e2f41a82903a04d6354cada0f3da744e29bf3766843b99d322264c09371ce2ac218adb0e66cbd8b32ae6bc65979057b66c693563cd18ce96d0856b4d19692c6594ef9bd36232cd59a731e244268f931a624c28bd15254cbc8b52ea61c2da1041d81d6745c8192d22b4548990121e43a87109a1955b1755056f0346594308db1261bc15b16b48c5b0e8542f81b32283d059ff3f67c4e39af0e20f4c48993da774ec9d1396634a987735a9ea2135269c708bb2ea5b4f99812de32c4386d84d0fead8a987126eab89e9750e2014b68cb06a124569ad12672d5957cf5)))))))))
(up (k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closedT6 : ClosedP 6 [] (rootT 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(up (k 0 0 0x0))
(pb 4
(pb 5
(up (k 0 0 0x0))
(up (k 7 11 0x2fc27c9d831d371895a4d50d533d57196069aea56c5d4ad9964f8cf54c3542fc1ac599aabf84d8bb9532ba2fe5dc9d8bb5fd6f045afeb98b9b26ac84d8a32765ed573553739c0b99aabd8d15fc624ae8c319ead873d7335d47)))
(up (k 0 0 0x0)))))
(pb 2
(pb 3
(up (k 0 0 0x0))
(pb 4
(up (k 0 0 0x0))
(pb 5
(up (k 8 16 0x17317b0b35fd850599b2c984b85caca5acbcb0e564b30ac96663a8e18751d5f17301f5a11a10d2a39b22e6ac96616669aba2ee64c69aae1a6166a38bb54c1b2ae8d30cf5ac1a6ababe1762bc294598b98b331cc50d5ae65d4c296a1aa698c29720b35ccce825c5993a2bd85365590cf0b319e6c8598cf34d534e46142e56953c55caf82cd5936415d18757da11852b24b84f8bf64c2fd773642fc579829d9f6027559294c70b795f32d5b04fab6698be85f5532b6658adaea594b896d304ed))
(up (k 0 0 0x0)))))
(pb 3
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closedF7 : ClosedP 7 [] (rootF 7) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(pb 6
(up (k 0 0 0x0))
(up (br 122
(br 155
(k 9 54 0x15cb7312134ab84b0ba0ae3420fc15817016024bd51cc998312622c438332b60d44b98917e2d4268790ee1cc3885f0b215c28843022015751a229c1e40a8c50d219414ac2744c38bb2a66ccc58b497d07e02ca98751321e43b8711a2ac8ac86d0d211c149e617655d9531a06b5c42b84504a5f42c8af1562544997706a284f09df09e764d88a909a6bcd688735663c5d9b916e1e4289534d4c28910ab827042468ab10e56cac82d28e2bc4484b09211ca982904a0640b815026044584688430560a40498f2b258c2d95f06255c3a8872b6064088a91161942784d2a66684698a6e42e89916a614c1975122aa9a616e2ec5c8270322c44a8371222243684904a1a4338610ba14c1f87b0aa13c2684b0768b97313e3021140e81902e044028651a608f1165bc1795b14a1740e9762143786d0be14c1f8211062c634c3085d0a6084a39ee6cc268af2a62dd0ca1742255c3a84b93322e0544f8c513224c1f9770da1bc219570fe14c268211e637e584ad8712b23cc528830a61341089300230cbf2a651c3a8af16e4e84503205c0880e24893623ca393322e18c0a8c514a2140c8990ea1bc368670ba14c2683f04200c578faaa9b5352624ba8b90af8b712a24c418150fa1bc3484908a0f40ead22c45d8a513a2644888d0ea1041a95a2ea2644883500a2343a97a06181b02a1dc108750de16c2b8f3554579bf16e2b44193a2aaad9d53a26d4d49a734a68cd098930e604ba9732d234c5c8b112a1542283906e0cc1881902e04401b0a334d5)
(br 154
(k 9 67 0xb885d05a1541884904663cef9d938a664b58951220343d86930e60c658a10a20d4d31462743887d0f212c398752aa29c5288506744b8710ca1341e8095549d17a114db2f224c2b42b8550a21141c83154cda9a731a6047b8f316610a1c41282ea213ea7a4da99903663c7b88310a2041c8690a213c0e8490fc82d1526d4d986103a664bd8cb2a636c3a86902e714d3106194278392f45f4b114608702e12c1582503a064169a676cca96f22e32c4299e19e5997f55c62c2c8572ee1041c82557cac93312604eafaab8750b215cd73062ec578a986509a0b438aaa61479ada69434a2ac4985900a1441081509963417e54c4d85d0520945f0f705606c65c4d8830ba1b4288770e60a4039530563dc4286909a5ad6f3d6855049dd3b63cc4b95722c498208970ba55c4985309a0f41080f0920740d8150123dd930911e45b93a1140c817036b1a2dc2e85110a3e84c9850760a4bc9651e627c3d9571b635c108192a634c628b716624c2e84d04a145cd06f2f679ce99cd38a33c5b8971261dc0c8d70bf55dbd43285d089e51561ec5b89f2ee45c7984d15e0043e87105a6c441a013e27a4e89bb16662c4b88b04a6649d41a724109a52ca1141c8370660c40298d02e6f4698cf2a6764e68d7126065ad554ea9b535269cd19a130e2e4588950aa0442fc5d8b10fa2bc4b85304e5e9893022b4d5)
(br 178
(k 0 0 0x0)
(br 163
(k 9 64 0xd269afa354ec89f0ca1f46d8391ae04c684688830ea0e40288d2f4669c7356254288d189511ae69a540a5cc449ad3265bc558a70651ae59cb193318a29c2a84907a0cbb7a5a4598450620bc148b92f45588d96e15c0c8cd22e3ccd388b19e344538c08b91561e4389790d25a4db2c6bea052de3544aac209b12e23c458830e6b499f362644c19732de2d23543684935a36cd49811e62ac538810f21dc3983300a1a159cbe9732ae4cc379171622ac5389f1362540a88910e20c3e87307a024ad3ba734c196f0b215c28aea764e48996745ecc89832ee5cc7b8b315629c4687507a0ab96322e3dc798af15618c22809002d4afa63ca9ac25bc4c9895c452856cba9795f4d69932de55c998ab14e13258c9984d082044628950f21b5613f26ccd09531aaac85f4bb9631ee3cc3b86b0a6b0a053f27dcf99f13b275ce69b335a624bc9533824cc6a8c514a25444b2a744488850376579aa368ab0ba14c218b70a256c4298f2fe20c3380d0f733c7997d08a2843e91a7543197114e15404b3a8650b9e5152294438810ea1c43284d02e8440983545491a75cd986318a1945788509268a1d4027ccdc9792be1a40c8111ae714a98db1120942a63442683d05a074c50d6af665c2195f2b654c3483b12e134c989110a0f43f87d0ee1842e83f06a2dc419aa3dcea97d16a294448871021c43286a8b5132294508871021c43786b0ca18c269e635c4993a0a72f616c258130760940b80930c678548c50622242a84d072284db1611b6134678a11121941c9e622c5843537233a33c088c50ca27c198a114e22c3a83505a46c6d99b2b654c2693317429c4396f2ee59cad95726612c168b50ce2cc578350d2234378650c21341c82f2146a99a5d555)
(k 8 58 0x448770e259c3083918614c2385f07606c058a311e09c2b8670b20756d0fa1241b83505e054d70c6284ac8f71a22ac52899126234458850f61d42d808d01a02cf32a59717613c25849052314a98f71662ac4888b0f61bc2e8531590ba16c2985109a06c0999317627cc79590a60acc9b1a16c4f87f0a254cf89ab2fe67d12a1d432845019f73ce764e29b910610c3a81d30a60c3e8f310a094098791bf314bc85d5ecb495b2ae24c16713e1f41e89b0860848d5ecdc9ad30a32c3f85d04a04c00a468c516625c2e8cb0fe4e8d72ae24c1864e9591e632c3f8610ba15c1c83706a0cc1882900ecb883674ba81902e0446684535404b04a0640b81302201c02803002799a23dc558910f21343d8c55b5553462e4568a7)))))
(br 98
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 123
(br 155
(k 8 55 0xca5fd02a033ce774ed9970a675cea9b135269cbd8d316a27c4b8930fe0ec54c468851061ec30abe6f43b9bb36a6bcc89ab31e624648af12a1440f20640b81101a00c4b9862ecb98f30fe1f43a85d0ae31c2bea98f318e12c5f851176698af0c62fe20c3d8770de12d590bf11618c0f9f10c2754c08f318e1bc2d99d35e6acc798915e14535574b084585f0b62e4349913125ccce9692c22d44a98f15e51d7515d6145ec4585d18e2c45a8a51262443a82f0faab9330378c10da0dc068630c20e41880357c3a8650a6114218270420640b81104f81d0365d8773766d4d899732a5a4a38750da1bcc59752ae4cc5787f0320bb08e014493043d85309a0843269a98e2949b1e634c5a837e9aade55cbd83314a5d40c8972c6584998b515e20cbf554d53325f4b88b315229c518a111221c40873)
(k 9 69 0x3ccc155ca989511e22c428790e217c16e17b1561bc289952dcd799b12622c3283b14a4d9f53e6584178192be25d55442754c49811321540c15a4af8c913e0640b81110a144209db2c21cc33aaa5dcac94d19e2642a98906aae9a31a604f8910c20fc09aaa5b9890ba6043b86d0661ac258f30ce1146983512e0ec678991261542682f23c5ecc885d12e24c2c99f33263cc08152ee194698131922643384906a0bc068a5254ba87f1ae2d4316b78bf85309e0e41a8330320045daf67d4cb8c70790420659335625c49a6a406b5822ca686f09e02cca97901a5d43d8730e21a43285d0a2064af817022574b49611a21d41baaa2d44c85508e34d572c66845c8b1009422af63cc089a22e44b8930e60bc5aace28ea98554db3025dcba9572a63cc5a86516212c558990aab99873545382be05c15af6244ea9af31e5e4c19770ba2744b82f355109ef3ae24ce99cd39671ce29b93626b4d5997322634c598730a5f4b88732d654c638c117e2ec5c8b51662ac548a714a28c5089f13622443885026568a98b315e2b45188d0db12233c3e8670a63241f8350660bc168011161ac0a8132f65dcb795315a104538a311a2142faae0d11322142e85b09a0fc1c82d122bd9aa5e4b99d73a66c4d69a51721a2b09d13725ac5d8a51425e84d46b0525fa013fa7ecfa9df3a673ce69b535a64cc18633025d4ac8830321f43d8750ba16c2585d44988b0fe1cc358670ca12c1d819555473566a46398916a25c1f8132e6754d9987008d7b554d10aa6a89904184b08a0ec0e8115ec1781902eb39a72a635c569a12fa5c45896d1662a4448870c110e1141697a68cc897717229c518a10ee99881))
(br 175
(k 0 0 0x0)
(br 115
(br 90
(k 7 57 0x5549984f0261c4438c313a1e42282501aa98970fab68d71aa2dc178bb4d5129f537e6acd199f30e6147982d1421640b97d2e22fc5c8b30f6054112bd87d0e227cc985f3826dc7999f32e54c4e8451ae25c498870a62e44d9330b2354f99d93ae74ce89892f22855734e60c5789506a15e1c4378511353544285906a9b9672c26d4d29692c63444c947)
(br 106
(k 9 58 0x1f4bb8f300a3446786708a05406808d0820dc1983104e03d5d2bd7b1b60ec1781304d95d1b627c2583502a0346086109ebd8d112e24c4584505e04c9d022166699f30d30ba24c1983105e0640b81101e035350d10ce1943085309a12c1d83906e0bc0d85f03205408aa66355530209b0be13c1a82d03e0540980d1ae0c46788306e1fc3e8790da19c308110963443285308a0cc0c81751c1a2bd8ee9752ba3cc3c86d0ca12c2280926c6b8930ce5782f17a6e4c69652a645c5f8635345356334e62cc28bb00d691a458430820cc1882f0420640b8150260340597e0a408a6a03d5501fc798513164d41091a75ce29b936a6ccce9852f25d4b088309e11c2183302203d5516e69cd19973126045eaf6754e19bd35264c4f8932a61742a8451ae5dcab8b94ccd08b10c98598d61dc3285d0b61141e8350660c41381706315e00c3faaa68c5f9572e654d7b18283cf79d334e56479833ebd9362cce99b94366dccb9893061c45b8772c655c798c134c15e2f43b85b0ae0a42a83d04e0743780118222c3196f2c60545f9571e624c34aba624c295932e654c89833025ccb49330e2135751620469161ec3084d03e0642d8b10f210cc798930a604ba8c9082b789f106154aba15426834f19df3ba71cdd9b735664c698932ee1745c8b70ee0540980f01a5ecd49534d41782fc4dab27dcf2993266264b181daf66a4c48b92ed3730e0d8a8e0cd550f260cb9b3a624ba869022634ac8bb07a2f4388344af534b09af3266043f8650ba2e57b44283cfa9f33de7b4eb9d53a669cc28bf32e63cbc96316225c4985305e22cc59872ca55ca99171ae11567)
(k 7 34 0x1c932426e0b57b0c8ade6d9d32ee035533d268c5f8302a6992999872fa03e9b62043785d076094208b9036cd8a70d613c1880514627c408670be1241c8335f446ada2cc508951531020644a8c11662444486909e0ec1889f05e00447af66dcbb80d1a633c5c87d0d217c268490860244582d0420043285d062094059915b4c39771222245089712a2343080d5cce993355cd89a5)))
(br 154
(k 8 52 0x6441e8350662fc498110ea1542984102a17cca819026574b58d3152294518a11021a43184908e53431635d029e338a664cb9912f620c388570aa11c2ec6384514a24c3b8650a615cbd8bf8670c6174b283906e0c40880155c6b84709623c5f0922e4608ae8770ba3043380b554d52f25c4548a310e13c5a97d2b2ad98114e22407d3042f84d15a1dc348670c61842c84908e04d5729a2156d35a6345582b20d41982f05a0540980d0060a59f00225c49861005a9a25c3e82f0baad9b73aa68cc38b53525d46b979354da8b92e25b4ca9913022a4538891021dd3334e2dc4d98303234c228771221742983505a0046088318e18c2a9bb13e10c1982f02a04c068bf36e24cd498930e2e40344584b55c5a9aa2aa529ab2fa2a4508750599aa1acad10e664ca97116e29c518891021cd37)
(k 9 51 0x56c5f9c53625646581113e214348610820dc119953d2684be9632ae33c598b11422742e80900e004b3a2944e884e09bd35a1b4148270425b43441ecb08751061cccc861146154598472ba254ab88b0ce1bc6991a31c6745a81914a28c4e87d0aa1ec2882f3065fd7729a09991a06cd118e2844d87f09211c1381902e04c0880766cb98af09a3242de23cab93313a1ac3282b04e68a8e32c4f82ae4f8b515e02d331420ec1a81d036054648370f6664c798d2e658c688c716619c2583d35c67aaa0b1534db34e2e45685584908a0ac0d8150025e4208171622b616222c2f84f082a384d06a0bc16b126dcc397319204c2e9672b2344598a510a1f41362e5a500de134138112bc7b51d67026174e29792c65ccd79ad3162fcb099b32661cab8ab5ecc69850a3ab65845f8bb1662ac5289f0c604d7533265cc896b16a01b32bcb351cc99610e6574ab85d19ebd91a0af324598750f616c699571b617452af623c5a8b36fc4c86b4427d4f79ed3a6744e699932227cce89709e09cc9828e2c9921f42e8db0b62cc5d8a53266444786d0d60f40f89f33434d9726d019f3336634b59631ae32c4988b0c60bc09aaa31c0ad23c5f9a65d4dc9b70826cccd9973065cc998d11922d4588a513e274428830fa13537354b28a7)))))))))))
(pb 5
(up (k 0 0 0x0))
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(pb 4
(pb 5
(pb 6
(up (k 0 0 0x0))
(up (k 9 63 0x5a55b1a230c5e8bb15a2ac5389d02f22cc318af39a26c3bad2b08730ca718bd3425c44096515a2844f89d2b6ae9992b215a9a9d113257c6b96b1965cc8b817d57c4988d10e214408770e21bc308590a614426845032b09ce32c6196715a2a4538a312219e2fe7388108a31605a82903200c448830960b4108130a64f8b10d219c2183b17a7ace895d15228425daf3661940e8c599e6f4c106f09e01c028531161ec2182323c57c993022043083f88f04e27c498830c216c2c84f0960bcb739ce399332259c638c3122114d71961ae6696b0eeab8bf05087508e06c23c0a9ce7dc59805304f79d11525a97308632c3f9f938a674cc95d10e1dc338610be16c248450820b409aae3345f8ab102584d69ab31a61cc29833022648e8af1361bc349a50b27182044c84310e2543889312213cd32c21dc3a86f0c21655b0f29e8a50674b319e794db9a533661c6b89330a2445f8b53542355b3562ec5796b14a754ca8a914e224418750aa17f16903594ad8835176664348670be10c0a8a363d0a9fd0e67a43b9c535a20cb084105a2744396b0fa184f336e2a4488679c67d4e49a533a634c395d1a62bcad8c30922fd3d1025f45089f069ac26dcd598715e56c5f8a914e2944e99a5e4b695f5542c24d46b8cb18e2b45488b2aa45c5087738c3269a9e6a9816625c529aa6dcbe95f13eaa96b14207b554cd14e1aa9a989025d552d5673422f4588ad4cc978c5)))
(pb 6
(up (br 118
(br 106
(k 9 38 0x2546593f3f27849a9cd3826a4d29a13326345584313e0b608218a1a41f8290c7aa623d754d4cb42a71cc393f14a4ec46833c5b192b397b0f65198302788b2fe1bc3684d0622bc5587d0a6ba93f2764cc728c314a234428710ca15caa8aa8850fa1441b827046b3a6e3041c43787b09e0546189f0bb12e22c428690c613c268af0fe1bc2283b17c519e93ba60465a153fa79cf09c73864ec608a5122234328224558a511a28c3786507613c9560ce083d26c0e866c12c3481d02202ccb146baa153d279cca97b07e59c728a50920da0f4088050cca6663436916614728c711e2d4349891ce33cdd96332a34c5289308f3560345da6e0de2ae9baceaa855c6584b19228c088790ee1cc2884705e084b5aaab48aa9c137a6d43b9ab3525ccb18e518a784428295743d18258c118b50221e43685f0d2104d79db2ba8a4cd8d31722aaab9eb37a674d48ad302314148bb3aa5bc4d8851574dcd39834ecd0858d5d16a4d4738e514a24c0993b4fcbf)
(k 9 60 0xa99331222143e87b02d58907d2bc2d80d0691424f81a8d61443c8e15d4cd9792ee194678630860ca394318c714a5ccb896705604c5a87f0a20f41d83506206c0b81505189d012664ca98b2e231c5d89910604c002b593e6b49a8314cd892ee734cd8cf15e25c2597e58c6981860ec06a620c40d867a6a05469c2583b05206c479555d50fa153f659cd98e113651aa66599d2ba2ee54c2182b2d21b4309350e23845486714a2443e87b0ea16c728730ae1541fa7e61c5fc5e8ab0162e45289d1322444187d0f61dc088730e218c2b85508606c09a767a4c197b28e4dc738a712a1bc15a5199e89cf483706666436a0138e604b693b2aa294238e51021dc3891e15c2884d00634d0f9c93866fcdb9b53666a4c798d3065dcaf953266274488e103a06c088c90fe0c40a8a72e60218a703616c2b8370464687b0ce18c23a765b4b48e12662743a8c704eb3993007a348012b47280312e1cc3183b0420555b13a4cc528890fe15c3685109e1341b83126c043aea4fab666cbf95f2f65ccb88b913a2643f87d0de13c07a2d4b48e51421240788b1122043381900234c4287f0e21bc10aea1ac139ce144a99330ae29c528e109a0c5370b231e14604cba86b0620543484b07206d912de02c708910fa14421867839022154392634b58990fa1642883565c709770fe1ac219912fe57c33d735d5079e93263226245a8a71021c43d8750920157136a0f20f41c82903e1a41882d03a04412aaa2453543e1892fcba95f1c22d43e8750e2144258910860f41a83103605c0a80b67c1a5312a65e409914a04c4287d0ce1441982d0520540499e18c3b8750e21642684b08e1141e839062075311ca3846988706e08c5f865086b395d32d57))
(br 96
(k 0 0 0x0)
(br 115
(br 106
(br 155
(k 8 42 0xaa97e2c45687b0f21d43885509a316644c98990d20fc1181702a394aa95b4361ece89bd372654bf8b30362bc2a9971531122640a95d1c21344a85d16e214308410662ec5e8fb18e2e45981b15e1eca32c615cb78bf5d4ce97327e854e19831922f40e84716224c3085f06604c0780d0522ec51857076cf9531ae56d0da1740e794e48b30ce18c1780b15e1ecb182ec0680967c5187b0ee19c3182f0162eeda8b327635cb1afe76c67cbf8aa07b016d697f3268b4d99770ce56ca98d15cc7041cabaac854c4589b37e604de9a331a65c2b81b5d42bd5b0b22fd0a9e1386674b188d3065ccb793f0aac489d8a30ce1acef95d3522e45685131e1d4c49531ae24cbd8518630b615c2382f05209d551bf0ea5fc3da1341e77c5c9531c234c5b83301a1ac0980f5d45bcdd84307a35c3386305e074078d319224c3d85f0aa0dcc080b17a27d5b2d2ab9c7)
(br 159
(k 7 41 0x9714666ccc9693064d4378650920dca38b08971221941e8630ba1642a84907e0848b38667cce98f1721d40e8b15fc5858b2a61b428e33c2283f0420740c80b585731ca28c4d8930820bc0485f0961142183d07208c0f80b00eb08bf35e574cf99b33263c6b8b90e2074588950da1d4248c087b0fa1c42586d0d21942a84507e0840c8155ccdc9351ca7d86bb262c2191585733726d4d898f32654c9a8e5624ed9bf)
(br 169
(k 5 13 0xad9770365bcb18b70e60dc3384f35c5d8ad1222342d88b10a1e43985909e0d535)
(br 157
(k 7 34 0xbb8630be1142183904e02cb095935a13cc697b26a2dcaa9b535261c28c06e4282504203c1aab287cd587134662c0584507208d611722dcaa9772c61d458444845254e58bb30e599af1620f40d6aa95733a66cbb8bb16227c5b97e10d7f3262fe6bcd49a3336124cc9932ee0e49a85f2c612c2283d0d22fc3898d2ba3945c895086554fb)
(k 9 63 0xee04c9550da074709c351c2f8d115a114078de12a579b735e23cd196503e58c11afe76cc1af6885079f53e67b4f49dd3a673ce69a732e604bb8971160bc5d89f12614c08f5d44c8412aa0e44a987302594319631260dcae8691a22dc5986f0aa0ec3f8770d619c0d9366b9852c234c07f0760e41a81f02e04c05807125bf09115a24c4685906e0d41181f03a06c0891616d5d4aaa030867a4f39c73861e4e08e51220e41a8133063444685903a3a9dd2c64d408b51c3a9630be0dd7533a0550a9dd39671ce19852ca18c0eb1268c5fcd899d0e2624bb96303a35c4d8570860940aac26e4d396f1a604f9360ec1481301eba826c8b33e774dd97b2de594488d707a34c1c8c70f624c2082f0260340491e88ce19b72ee5cc5c84317f33e04cb98930be58c6886708e10c1c835046074728c91d44685942a60d573022ed5b16d07a0e41b82f046074089970de1a42d83905a08c0e8155643d84906e0bc098110dabaa173b275c3386b3a272ce19b736210c728e113211cea9af34a63c5c8930ea1842895b15a2fe2b40d8150de384c18130ae85c369d536e13cc782792a854bb8710961141e82318e7bcf49e73c271ce19c13462442c8d12de58c2183503ab49a90b69462242584303e0747285f0722543083d15a0d55d3ba0b61942696d0a212c1482303a0d22fe5b9912ba63c0f47503aba9dd086aa8728c784735231c3987728c2181d16270d8940609f0ae13c1882b012344478270361fc1d87328cfd9dd3ae6dc498472b61dcd79772c612c2f84508608c0eac24d4dc9a732618cc69812ca2ecfb3162ae2ec5685304e2dcbf)))))
(k 8 44 0x33c2f8391374ecbd8bd1522844287b0ea1c43253509dade51cb495326234c638bd12e17c4987b0e25ba150660b314224c438850ca18c2784307e0f40f81301e568bf26e0cd8304ca6e51c348d318e25c49833012ac96d1ae0c892aca8215592ca574a98d104e25c5d8ad0ea0cc148ae94624c2d42f8434fc1929d9b73125f4569692ae23c218332fcb731e1ac698cf0c2b087d84c55b31a5e43f86f2fa384c49632fe5ec3985109a0c411817c2197b12e04c0686b02f27cbf83d06a05cc919e0825c86956c5b8892b42b4679c2804de9890e61442683104a9a9992da5a4b09592aa0dc2f65697f08e5bcb69592aa214358e50e61442684306e0c409a8e594a98d70ae0cc01aae64cc59851762bd75))
(br 182
(k 0 0 0x0)
(br 125
(k 9 51 0x192314618bd15a29c4b82b1e44389d0e220428837052554598ab11e20c3785b0cb28c4987d31a5f45d88905183f0720d41381301a01d674ccc397528e30c32cad31e604adac2708a517e5ecb29371722d44f89b132254468730da09328c9a9d5356674b1845266154a387107a6a43284b03e05b28d753462f4c186f0860e411851c1e83903e2b2146aa87b07608c6f3026ac479a92d66349dafe7ecfa9db3aa64cc38cb2de5b9af2be2b40e81ae58cae95b0e60455928e2fcb98acaea82ce69af34a63cc48b90e22b428afe774db9b13164cc65845876d754dcb984aa66344658bf2ba0b627caf95b09a51c9b83d1c21ec5c8b516609c108990fa0a43c8710d210c08a7613e01c008b9625551a531e1ec138211721c45881d16a134c383d3021d40c9832de12c018b30c658cad87d0aa2b435899086b584987131257ca38ad27632c598ab1361dc3184b0565cd3f0aa8711622643e8750aa12d3b1ae32c2197312e57cba9832b61bc5d89b11e7556535272835cc516618c268bd15623c658bb32e624c097b2ee5bcb59632be56c618192762b43284b08a10c0eac2324d52e24c4638a1)
(br 112
(br 155
(k 7 39 0xd635cfa9f13b675cea9c731e60cb785b2b613c698cd14a24c2a8430a309e11c1e833056054c732e4fcc59530bb2c4628950da1641f83b03a004af8c734a3345685309e6a97b3262acc5828c0eab257a1506aba9992fa5e4648a910a29c5089d106204398bf84307e1562ec2c8d742a5e4428750a620c1aaea664c597d1922a4538a5142274408732765b887)
(k 9 46 0x18a9fa0b40a784e09b936a664c29771ca0349d8a514225c4784f04bac2bf9bf33e64caf8b110e3122b45588f11621c1d8cf2ae2842197b276b596e34cb399b32e63cb188d10a1b43084b08a56c3586508e03d8f26699f33664c3998b09a0acb795f1a2124138910422343386507e1742c84303a0440ea2b6bf85309e5986786509e0f41181f1563588b3265bcaf84351cc29811a618ca98b78ad14a24c0e86b0a613c2681eaaa2ac2ca6a21402c42c84707e0841b8077ac750e20bc0b8cf0b609d4706792e459812de5ac6987b0c60255b156478aaace0790655ac3e95f2a63443986d09e1341b8578c509a6243b86103615caf8f6754e69c131a2f4088973166b9a732e5dcb793528e074668ad156294458850de10d3f0ae8cd0ea1c42684b08a0e4058b10f262ca39832ee2440e8d312a0455b31a5ecaf93f26619c558630b210c1ea766a81e4a983328e4d45e813156034418b11422744987f0fa1ec2d93f00e35c528872dc2394e17308a1e41481f1aa824f49e13ba71ce19c137e6dccf9531ae08c6889d09a0844886a89101a21413823106344178a31421ac32ad6814ecaaa60407f1a2c48050f20e406aaa194648c517a2b42184155ce49a934e674bb8b10c718d5fcca84308a5bcad8bd1020c4028750e21942c83903aaba1f4127a4f39e138e704da9a333a64cbe96314a2744884d0422a6684c29792b630c5d8ab0d61941fab266d7334a2bc564cb8050ae0acab9331a62043a85507a3255514e9a95d0b3ad62a45382b26a9f8b498544276c0295d36668caf83105a2a43a97d2de55c6b8c918e30c418810ae19a1e4a982d19235c6a8971221dc33845026aa9812f22f43883905fc1c82d04a03400aaa28c20837056015330f2574ab96f31e5f56716309e10c1b83105a07d592ea674ad8d3584cb))
(k 9 57 0x7109204400aea814f49e73c277cee9cd0d6714d49a7346684ce99b166344cc98f316604488752ca58cae8d70aa104698c51762644b8851061f43c8630ba4fc2f9591670b635c6589f1321ac2b8650c212c2281755c44810232c4181355c5298d2be34c688990524ecdc9b135a6acc998b18611c0199e614bf9771762ac9f9331722bc4e89b12222c3d8772b4c398326e2543986d0f095b0422c44f88f0ea19418825022b58fc95f40e124c696b2b65ccae97b5645c8ad0e2734d79890ab07e0d5473e2754d495313615d10a1f44ca6e56ca387155c0b54dd0c9af3522e44a8750a2044e689332e6ccc788f7e4389990c2644c580d3125acb38cb15a135753624cc63c2282904e0840e80d00e18559d3705783305a064078094dc0e8a51866695d27658c688cf01e40780b5d5372c61646887d19e32c49ab227635c698cf07a2e45a8930f20acae8248dd8af12622c0895f09a0f43c84905603c1fa761a42f8430c622a2137a25c258448d300222c2f85306609c1080f1a22dc678b515e25c498770d212c2282b2ccb19f113619618d5717f5649b8acb221a6564db8733666bcb395d19e1440c842b1264457aea5f82541d82d03a0640780b4ccf09dd39271ce185132e654bd9772e61cc0a96f2c657cae81b19e294c88d11222355306b8590a61140e820ab2ba9e73ba704ab99351d5502cd3b5fd0b9eb07e714ce99b326644c19810ba32c5888f0ea1c42a95d31e61c319631361bc219732be55cf89d53525d4ad953594d5))))))))
(up (br 125
(k 0 0 0x0)
(br 154
(br 155
(k 9 50 0xc28450660c41581101a194ab326614338331765645b8531662f4588af14615cc68650b2ba9c93027845c98b09db9a274388615745d4c3008922574a98c716a24c3084d0760ac0c8b9554d538e664ca971152284438831021d43985d93b1862bc2b8a306a2cc2cd5915d15e24c2985108e10c0b813554cc97117a284418810ea1cc55cb732a2a44384198271cc199261cbe8a7112063066a98af0b215c2985d40d86b10e1cc3284b0620740a9da58cac8c92a62e45b8b32be2c5570ea784e09b334a244be95534c644aa8670760b46085f0422e44786d0a61041f83500262ce39c33666c4d299932a5f4b88d31862bc548a111220c408750e613c079ae29417eac8773766a4cb98930e5ec568a30aa5d4f70b184b0560640880b0d66a8ad1525dc538a112a24c448871062043a8451da7a979013eaa88b02a04c07807304b50c7192064dd9b712a6a4d39a5342184cb8c13122cc3b9831221545197330214c698932ea2d4d530e3b45686755d16a5f43a979152294448830de0cc7a8ed4ec3244a87b0da1842a85309e1342484103a1aa5983f32629c449dd36e76ccc99530e5e4b88d316e24c5088701a35c418810ea1cc28843564f3)
(k 9 60 0x1465f89511221c3487d0f61dc2a8750e21942e85904e15c2985109e12c248390660c412823018c1a95a6985109e0e41285a87913e2544086d0a20e41880d0660a4128150061860940b99e5f87741260c3a867c9f26c1a65698e324184a32fe5cc9987d0b25dc2140e8155d59b16a83d069f90ce15c079832fe5bd009df3b633cb58770e218c3080903306cfe9eb3d279ce39c336e69cbd9771ea2444687d0d219424835354ed0d32cc4e8142b683c8c917a1ec2984305606c4f80d5d46285fae6894f48f50fa084bf84f8bf11e0c467b2276850aba594be8a932ce08b114a1fc6b8830c90c21341a81825a9ae39cfa9d93ae744da9a518e2ecce999322634c295d15e2544988f0f21dc3386109211c2184106a054f31562943485ec59857cc2b32824cb847266c69cd37a6d46299f2de66c5195b0f21665dc5581902e0459d5fd149fd3f67d4ee9db3ae724678c717224c158cf8cf17224c0c8170265ec089731aeab86381d022024028b764d088d32ba30c5a9aa0489ee5dc3d8470022ac6b2e68650ba11402794f19e132a2040c8170225b4be97919231c608b51522844a8890aa0fc1a62d43486515e2544987308209c6783105605c089aa1fcf32e2574618871061d56b5540f3304428790ee16414aaa02bed693a634bba073766ccc98cb16605c52819132254378111633cd7f5543cd733aa34c678c30aa6a9b534e684c188318a5d4ae8bd162ac9870134ad112124418810fa1642b84f0720dc17825089316194ae8d319222c2c83313e28c4e99676cbd89b152768d73d2724dc9972ca2e4438f536a6ccd699532663c5298d2ee58cac8752ae2ac7b8b716229d530c498309e5bc4a8810f61d42c8432baab9632be1fcbf8a113a564998b114a20c3e97d2f29d981))
(br 155
(br 122
(k 7 47 0xf256835c108171a60444b8750320056119a29424aaa4b99b2f65d4b79632c22e43a81919a22c2c83905a0940680b00e0157f3aa254d49a131260cc08551da16e15d5735422c3a859096005851425f4b88b50e64ec548a711221c418810d52763445a8a71061d4118051762345ec7b8d119a29c43895584578a513a224bd33215703a06c0a87f0fa1cc2886f02eaa8d11ae6dcda9a934e684c4987306604b98ad1224ec7684b162254f3)
(k 9 62 0x9506606c0a8755d44c9c13322241e9b53666c4289ad3522440e88d0ca0c4ca98f0966acd28732c615c738c909e6999b3266342c8a731661cc29832fe54cbd9772e657c998bb15e2ac5289d10a1fc3e86f026d533ca1c44896f02ab4a153fa744f49e73c273ce49c13726ccd79ab34a66c5b8af06a564518b317f274e18d71a202adad31e174388250024e8af14a0e4188031462543a85108659c1b81902e04c08afe7b9c71721671461a42987901a004648c710a1dc628b712e2d4598752756130e19454cad026aaa2eed79c73862cc698c314624c64c698c716e054598ab12eb09d538a69cd09872e62b42ab1a19f2745ecf73a26d4d89a734a684c59872e65a4ad8d318a2e45b8b30ca0640b81302200c568a30aa0e41b8316140c70a211c1e8330420640b811006aaade6bccb8433160ec6b8971261dcb18d314655d0a9773aa6dcd39a130e5cc5c8ad122154f3352624c093b17a2c4234cd8c91a67f4fd9f53ae71cd78510561a61742d83534a0640b811655149dd3aa6a4bd8b90b184b07a0ec1881f00628c0c80f0169d8650ba1245baee76c5689331e61c61836b1257c2ecd734231c2cc3aaea62c1ceb097317a2b44883511a1ec0daa6063deb05e2dc2b85302a73967584f69c338267ccd8c32beaa8c51da56c08f02673b3624ce99c712e59c1a95518a30c5e8b315a1dc339892d219d39d3b1a656caf87155c0fa6bc3d8c937e3041d82b03a5d8e71662ac2e4b086730e2b44998f0860fc108d31561bc9f18e35c34c4d9cb392704cd9631ae15d551da1ae4ec2581501eab9e6ae983354548830698b916228c4484b08a084f3276234ed9cf3661f4d79a9346664b39631520ec0e81b02e0540388307a0d4688b734e5ecb995f2b6314618bf15a29c2fe28c408830fa2dc568892beae8b355c3364d9ae6dcc195317a2bccd))
(br 118
(k 7 53 0x1570e216c1399b2fa2f44087b5742bc3e8730ea13c1a8330360ec278cd0a22343397b2e228c4881301a224428810e21a42b833036ab8590625f55d3d2784f39c303a264e09ab2ee3d44e86302a57c1e30ba08c0f88d5ac4c87b0ea1c42d85507e6a9b933265cc89832c657ca38b514a2043e8434ecdb97f106ad8b4aa664cb98cb0cd0ca9980f556d753125c46689d1221c43285104230cb59b531e28c3f996b69b135a2a4738ab)
(br 115
(k 7 49 0x4c84d09611c1b82704204c0780d056bda8e1d41881902e5747b8cf18e25c5d8b51221fc3286308a0fc1e811026c2f86308a0858b17a05c0897e5cc0c95932e644c19812c63cc638970ee1c43785b0aa134a38b5584dc99f33664cc79172a624c2e84314735cba9a130e594698b1)
(br 123
(k 8 100 0x1441a82b1462543186109a074068010910462bc5188f0a21340093a78c329a5664648454cd14a0f416824f29c71721e4368692d2865089ab34666d6b42e7acea9d339a6d4d99af35269cc49812de34c678190222f45d8ad13225c3b84b05205c098316b49a53462dcca83d1822ec4d8970c607c4e9cd4ecaf9171ea1bc4887709a10d6116a101ad66b45289f13625c328450860dc0c81702604533564bf32663c7987d0f61d42e85b0ae13a6b8b12ca154d5342644c39832ea58cbe9792e25b4a99471662a4538a111221c41881)
(k 9 80 0xd69a333665cad88509a144b489b12e10c16602c459963e9f90f27c4e29c130a2e4ab8750ba0942fe1672fc2e8570fa16c25ad666c3a85ad8d28e2143a80d584d6a667240393a6442fccd16e1dcd53aa5f4bc8b514e224418810aa33cb18a9554bb9711622b45086a8b515224c448710ca68c2884f0860f41881f1ae3445586314e23c259a621c06384d06a0cc1782300225c3d9852ea5a41681701626cab9962d45c9610f2564ef9c92f601c608a312a2343a86f0da18c209aa4d8ab11216c1982d05605c0787d2de5cd059fd3f67dcfa9f33ba76ceb9cf3722a4d799f32e19cc998f2ea55c4c8550a622c5b93310e1ac3289710618c2e8450860fc1e83503e045473aa5e4cd97d2e2284498810e617f55ca39ae58d5534e624c08ad12234c678b13cc0cd27c3d86f0b212c208353cc46ada684196ba9f53d2744e49c7386704db99932a6444c8950ae634b796b1a2164678ab14a244468850ea0793555530e5ecbb9732e258c518a110e2dd530ab16e2c4538a112e24c488871061cc338650c61742b8450860fc1e8350660b40f80f012ae9650af11a1a42983706a0a41181d167067c6282b2b6254318bd1622945187f0fa1e43b8170f61ac3284f09a12c1faaeb385fc5b8930f614c279696742e89b0e22ecb195f1621a43284d01a734da9ab2f63ccb78a50fa1dc3a84335422aca724d49a702989708e11421837066b297f0a2154ea9c93521f43a86f2ee5c44a95f10e2045689f0f61acad9c72c66acb49a734a62cb796b17624d613826b4d198d30a274429473d4c998f3064cc608ab1069d8c3))))))))))
(up (k 0 0 0x0)))))
(pb 2
(pb 3
(pb 4
(up (k 0 0 0x0))
(pb 5
(pb 6
(up (k 0 0 0x0))
(up (br 115
(k 8 61 0x663e844835032054078091c3574388651a21aabe95e77c7788b10a1dc2983906d0a212c1c8110660a40c8579aa16b342614328292ba014799a633c2e83d67cb69f13d6754778a109a1aaab9890b90be0c40980909cbb36e684cd9973121540e9812da5ac4988703255c3584b0c2094388971e632c328a1022014158ef13e23c148430ee1742b8530a20f41c8334cc4487f08d0ba15c2884704a06404805344ef88b10a1a20ac118f311633c5b89f0e225c478371121fc5c87717b584429890a26c85953436c3582b02a03cae8cb0e214c2883d0720cc0c80530437a32c5f8910ae0141e8770d61942c8530a20e4198115346d8cf1021c4a513654c34c12e0f41d83703a05c088aa5c85d0ae14c2883906601539)
(br 121
(k 9 41 0x19a30c5089511e234438830f21942c8390c726626c4a87907a36a0ccd95dcf39e32e632c4f88b2be25cb395b19e24c15b0b612416829564b915e134568578a733a5c4b486712222c2d84d5ed0e9f135a644c693314661c588a911a1fc3596508b334d30365333345a8b10815b4ec9892e6594b095f2b63e4678b314e19c23aa618e979a7132146254284d91662ac459731162bc318a30ba16c2182303615e1a4208012b67c89505201cb39d717e0b423dc53465cc2c9a66ec598991021ecb907c97232c5b8a31121fc0a8710ce18c2a8530a20e41981900a1dc2382b21c4889b1812946756f1a277c778850d63022c41980f0a10c21742a95d14a0e4198688a51121742483d02eacade5cc978770d135625c0b8d9056674b386317a2a44683d13a1a43285d3225fc5a96b14a1045cc548a312e2444488d0fe18c2e84107a05c2c83906604407a9a594978b10e2bd95b0af17e6995f334d3a8e2b62e616c1d85308e0f41c83300203d5bc14c1982502e014d9334dc8412a62e4ec9b334a294c289b1261dc309bd05c89312221c1c8330ce1842c85309209c07b16998619f27ad5915634cbe9b1356644588a711a1e539)
(k 9 52 0x689612f65c4b287519e32c5f8b713621c3b829142618851021f42a839016d572be58d8b3d632c5b88734e7c4688bf13e22c36829ac26b4b28833341620640880f016014810b22b41a8a706e58416815002284638cf0a65946888f0de1341422b46682d0561645b8a706e2744d85309a0bc0e98e619b11b6104d5063893302654c898f3120bcbd8991465bc5b8bf16a70c5888715e2a43e8770ba15cc307b15e1062dcdc9b332626c3f84d0960e41981518e0041a4cf12e1946d89f0da07ab0a1106aac8b1334d69a731a185390778bf2be1fc08f05e1fcb90e6498b719e2cc388a908e0940d9a632c4f9b66fcc8869272684c78a513625445832cad86b0720d41781936cc13265ecbc96f16a2c4489f259c2c22844d88b0660940c80d1aa1742c8210a6a68cf1822cc4f88f0462ee2cc4f88b0e2144118110c50a3274c32da304e09a12ea1fcb289b2deac8a533264cc397916a2a4428650726c8ab0c31691420d42a8630d227c438970fe1ec3683114a669c53826fcd59a133665cb395b1662bc558914bc2e607c0d81300a6695712e2244198f15a624be96f2ba3044c895126244478790ea1bc3383702746384d334b59e10a6ab9eb37e6a4d197b17e2dc4187f0ee0d4b7a113ca624c18792e22644a97d11e21c37867082ac81f9a218eb69ab2ea010d9b62d392745d89910603c4087b0ee164208350660bc0a807364d59a731a61cbf9712d22c4568a914e2944888d10e2143f8650a60e4f933264cbc9671722d455a663240ac9aa2944f88508211217c418690ca15c2184105208561316668792fa5d45588f0628c91321ec3085d0ae1041d83d0720cc1481700aac9a2142c084096a779c333e2cc4b8930de0fe698db2be56c2980e64987708206c0980b34cb934e5acb392f51ca98bd)))))
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(pb 4
(up (k 0 0 0x0))
(pb 5
(pb 6
(up (br 108
(br 125
(k 9 48 0x39c3e8474e434c24c214488930ca14c2182b2ce3144d86b0b21041f83b01239c0397334c5181d1061fc398150e2124328590a610c1e8390660c41081902e04c0188b9862551498730a59444982d08d0b7a794b18b515616c0b6648610b215c55aee55d5d04a95e7c8994ec2056904dac266cb59371522844a85100e9a84c82503201c6043f86308e0dc0e8851862d4188951061d44d95f05d04286d0b615c288410760a40e81300acc8b5032698690ca1141c83306216a5f9f20d509a1141881d3e4890b68710ba354288313e49719a26459c599a131e624c19792da57c4f8750de1a42e819614fba7631c2bc0c6bba03402774e89cb39270cdd99b2ce16c1d985664669570323e46a85d4dd0388109b9665ccb38650c216c1f80d2c6104ab86b0d20ecbd977012ae96905785309a1141880518a354f90f631c558390a209420c128e196b06a214408310fa1c42e8530a21141281b3e43686503a4d4fe9cd2ba55d6316925c2546a8c70f6134369351ce20c3f81d19a2ac508510720cc128056840fa064029a6c996126e2e44c82643485f08a0c4af6140991b44f82717228c4a87503a3345d95e5999f4e5592666b468c1d81f08f2662e4548950a20e40e97e0e10364cc1c81d01e5f957574645bd38e2d45087d0b312e15cd18353422d42083f07607c498891021f4388690ba11c0cab263c4184f85308e0dc2d87f2ba1ecaf9350e20fc1d95739c30e68c0e8175844a8051725dc5486f07e0acbd83b12623c4187b2ae6ac9995d1422043e8710bad88bd022aba1a118e3145586f0660a4108e12ee01cbf0a61041d81f2e60b427c5f88f0b657c3f85707e0ece731e20cabac271c5c8a169547)
(br 124
(k 9 43 0x1220953504a8c516e144228310520a64ea723445cc5d8970a2114198312ce9a86a85b0a20c41281d0a6a78c917322e3442e85108a075994525e408812b0a2142dc128b3674b682a89d04a214298710ca1841080518a53d695647086a80559406f2bc5985d0522a44f86513a20c2787d0e21642b84b03a21460a72af9a5135314b69651220940c95e3246082917a2dc318850da17c2e8590a6224038dc8d51129d9a7322614b58a90a20e41b8e10fa19419aae04798a244a79571521843e93e614b18e11aa19409ab60912fc3e8790e64d42c82154c3446083d1662a4478890e2174288351860c4148050b19362cc4f8850ba13c1d83309504a1b42895b10a14c0e83e83304a014b55642fc9a8bd0e22dc4285909e65c298450820dc1681b19cdc99f33623c564ab83117a53c4b8530ae0fc1d99b2a62ac3085b0b2114169a6304ec9ad34e09b54c26d5b2b255c3aac29c96d192194cc9792ce5947099e14f5941f5591021441b8710b20cc4281ea720e4df9ad34a59c5f9531922a42ea6e2d22cc19a665eca3899)
(br 116
(br 172
(k 9 42 0xfa4fa133aa0d41781316a1842e8190a20ec0a6ad9ff3fa67ccc8650b61b4d32c60e46a8bf04193ea984a986624bc96713213a1aa2ecd32f6264268190262bc5f9ff0ca0cc0685082b30cb19570d69d8ada9e474214308bf0ba0d41681d0222e43f8b50a61442283b07206c0c87d026a398326e17227c3b85704a07c0e8050060a427c6a8991261c42b8116743483506214ccf8a9912854cd97912e1441c8d33d21fc068604bf1722d436853022144698611021fc3885709a0d40c82740d8172cc2082d0321b5390fa1941c82501ac985b0762d64ec418650b61fc1d8350620a46743f8650e60540685324cdb9892f24d428839614a78cc8c09a61fc4086509aad9ce1661b4028bf1761841a82f02a04c0780116a3544a8650a20e41684b8033222e45fd5d34cbd87f0f612af098309d0520643a9e1372654288396f4b1ad25742e82b0520940f94f10a1ac1e8372b60cc028c31661d42896b08534cee9c137267c73a7268cc49670ca35e9b9b53366145f8b701ea726a97923a1040e89c93723a0744f8051361f4288032e4cf)
(k 9 62 0x2044a87d012cc84705a2843c8111021fc259a31362644a85109a2443d8630720cc0c81356d0b9530b62d4c29773064dc358d08d300e1645a89b12a1fc3c8610ae0c4168190221a44880516e16c1d82b39d3b33a634bf8772d655ca78970b551cb4aba15e679e13726d4d799531e58c5c8750aa1862644a8850f62043986309251d333a26b4c98bd05a8630c2174198195a41b44085509a0842281b1b95a46781954c5bc0ca2e17954c368670b20e40c80158cbd85f0dd8355acc397b0f625c2396f2c64cc3f8750ce1840c8bf53c578c796b0ae1340b96326e4cc3291717e2bc3b86d03614f684998bf16a2a43d8750da1842183d06208c08ad2af8048910c60d4128572be6c42399d16a5ecbb9732c628c3a8112f26acd39973224dc5f8bb15e1dc30b0212a45c1880517a1ac2587d31660cbd8bf1761d42d87b09a2bc5485d03658d3b04ab1a26c3284d0820a41285eb2a004548850ee114205693e25ec3a89d122ab85e8b51462cc698471822ec448010e2194228390aa644bf86d13a1a40cb0a824e69c714213b2a63e8c110a114a78e0922824fa98d3ca5fcb195716a1655d4e41060144f85e83103227d3900262cb93325fcd097b16e2643884b32a16619c2583d05a074c326651cd886d09a2bd35))
(br 96
(k 0 0 0x0)
(br 105
(k 8 52 0xb5ab22ac4f84d08e12e22427c0f81901213caf81311205c4b8710de14c108052ccceab608f2cc1c82d03a044c54e4709ce6c43684e58f13933ce39872ba1cc2595f37e67cb68790daa983385ca6a764db95d13e1c4258470461b54f1a25bcb291d0ca32c648bf15228c08f2549f17e32c5d8b91560f40c81315e564e187135a66ccb9812ae214328610b61642083f0760ac2193e2d44ea173866e4cd82332e6443a8610b61641091d0820ec629d700e6dcd79571760fc5c85707a0e41982b03205c098030912f4d58af06e0c46a8b70ca738708332de57cb083723a1b4ae8bf1461941f89d15216c24b0a24d3b2ce58c61933)
(br 177
(k 0 0 0x0)
(br 103
(k 5 22 0x1462cc4f88908a1041d82103e0149c8c337e53c9a96d1a232c648b715225caf)
(br 97
(k 4 10 0x2243585d0b214c2883b0720dc34833)
(br 101
(k 6 35 0x3c88f38e6f4d382b2be4740c8110c63342987f01a19c548a101e24caea8e33e1dc2e8390660acb5ae670cb307e68c428610bb0a610c1e8390660a4098f655c2cd5326659c5f83b)
(br 84
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 179
(k 0 0 0x0)
(br 115
(k 9 54 0x1ec934326ecdc9b735a674008bd2f25b4b29571c2354688991221842e85908a0d40a80f0a61342483f0720bc16813022664cf95f2a60ad85108e0b49a9ab1aa2d42c85306623c349a90c212d3b32651ca99b533a66ccb95f26e4745c89b9af0fa14c359a12da4d41998f3125ec2d99b2be56c8b88f306ac87103d1724d4008770263545e8750e2164ab95b09613a419db16a65c4795335a14d392246382b5dcc885739ed997944a88d0fa0f40e80cf69e53c274ce095b16a1b4de9b93626b4ca84732663c8e9650ea1742b851052034b98b90124d45e8550a60caafee79ad3562e42b99f31e5ecb696b16a56c2583906657c57c1980d01218c7d61c5846885108e0145ab226bc508710b99830ae23c1880930a3021f44786930a27cc186f0422e45a8ab11218c2b83103d0da3993a6e4bc83519f13e1c41a89311218c188b509a1244089506e83503a013fa794f19e13be71c3e86b0ae75c198132d663cc18f256c6aa6e1a22e46286b0ae0d4118190261f59309baba2ecc19351721c42a8092bcb685caf6654b0ab269c8b82fc4d99f1a202c3e85711e5e4a3ab20d4578331aa2642696d1c20c44a85fd815950d9dd3fe7d4ec9ad3165dc3a80d30e6c4fb9cb34e474409a514705a1ec098b737eae8bd19356cafa7611e56cbf8572f657c5a86926a2e438855012c685648f13a6d4c3aa62b21bc1882b03a02c3e9ab35269c3483d34a634318bd05e03c008d50ea0d42983902a0340983e8631aa1d42983505e56cf39e336631d5d3aa6e45c9791763661bc9d95e6c4d68ce89b12615c1c8192be56c2984f54d392cc26c2383103a2fc5a875056044028c71a3326834dd98f2c26345584700260caf33e03d274b302b56cd8979176164298390bf29ec3ad232667cc095f0962dc3785118e14727c4795f3b66d4d398d2ee5a40f91717626aa993b2cccd87b0b70832bcaf8c768c97)
(k 6 30 0x15d472ba3c9b908e6d4668bb3022ac3f8512ccec9ad34666ccb8b931a55c4f8850b61642083f0761ec32861))))))))))))))
(br 102
(k 8 38 0x2c4158190262bc009470766855d32e654c79832d658c32af23445289107e084a399131e62cc197b2ce58c689570bacc8bb00a0043d8cb18e314588111021f43886908a0c41482c5472f658cc196b2ce594618ad07e0f400af26b4afac214a3ec458810fa1242283d0620a4128230062ba2043e82900259a0b2be1c40f8165584b303ecc8854ecff8c32b6835039d92f25ac1fab22b6324558a11221c43583f54c6784995731660c4084107e2ac30c558a9082014cf0026c4d299b2f6474ad9d90d22c49d9e535a1f4a99874dca785483910a1642483f076004528216342cd33)
(br 64
(k 0 0 0x0)
(br 112
(k 6 26 0x26eac98a1f4b31522844188d10a1bc348670c216c2c83f0760c4049220d326e22c0987b0d218c249525846a8c51561c4b2833062ad8cf30a60cb894f)
(br 118
(k 9 72 0x54ccb012ba812e1c43085b06a0fc1281f036055570166389d11a20c348670c6154047ad607cd799d2ae74c1582137e63ab66dcda9ab32263cbd8670760e40d9872ee58c618a71061fc3b80bebaab658ce39c33766d4d69ab31e61c7488d05e06c4f8630ce30c538830fe1a42a83f046af9c92766a45f8ab17954cf29330b78024c10be4cd573ca6e49da250ea5acca8576f45e5a51565d4ed97b0b658c55d5f35a684ce98d31261c738c316e1f43b84900abe818d5316e1dc2b82303e27c249766c4cb3169c8d11922a4a78fb12a224021cc1604ad8bb0b20843e85b2a4bc81d5d40245e8ab13a0c4348ad18e064358a70a664c6586104203429e1ceafaea814df96b11a114168090afaea1a42e8670c6154188191ce15cc396329e0cc5b8ab13a2343e87709211c1180d6044a93b2ae65c10ab6224d88fb17e16d393ca2a62dc5f8a70d619c30853056084d0afa69809755ccb2e57114228e1c43281d5b42feab95f09a0346187b17e2ac508830d61841682b05380932cbe9772ce58ca78bb1161bc498710d60c4108e71121742d85703a34c068c30daba8910fa1dd6508712607c2c84105e0b4148270420340380314a014cb2e687cf783331cdd9f93d679ced9d53926d4d495722e2ac5f99d3225f45397f2a653c9b8fb1862544686b12222c418710de1741e8230122243f84d0da1a43193b09d04207c0d8191a64ec5f88d11220c3486339c5d9ab31e19c2a8351d2ac983)
(br 83
(k 0 0 0x0)
(br 115
(br 193
(k 0 0 0x0)
(br 78
(k 7 39 0x629662e4c88931161d4328630822c42c49d89f0ca71c258470760a43c8b53a4389bf0fa16c2f4894e4b889506d15e1641d83130a2c44a8850fa1d43285b0aa0fc44a6a0499ff3fa774ed9bb36a654ab91d1722b45083b10e1755936a094108cb12e0743ca011426f45cab272cd49a722e33aaf8acaae2d539316254254208a54d43083f06d34c5e98a3ec166aea8e644c48851621f43a86531c3f867)
(k 9 49 0xe62ac2681933a598a1132254428498850de0740d81702a02d5d30a27c3f87d0c216c2083b05e0342c8cf3fe7f4ab85f0baac9eb06a594e59bb3726c4d69953165ec5e8b10ca0fc52817202cb316a1842e84132e0ec1b83105e0b55919e624bb9751961dc2d83f0b20bf8b70ee1c42d85906e0cc0b80b5adb32c22944b8610ae0fcab8a62fc0d84889912e2940d81702ace9c3029ae6558650a2000612b3e4796657c5b85b0820b4d199b32e624b495719e2d4328ab07627c3095d0fa0fc17851016ad9ad17a2143fa725b4079116ad9661cc28833050a6e2ac528850fe1dc5e9b934e5c4cb98d22e3ec658bf1762c44b8750b615c1983102202cb53ba6dcd297d2da2bc31a399ab04a07c0daae6c4d69913166143e8950ca17c1fa6a05706e0b40680b2cc2b61f41d8610b602c2c8410360255d2d4f99d33726d4d79ad32a55c9a87f14a0c4c98ad0e21941f8bd51c0ad0fa0640988b2cd353ee77cee9db3866c4d29a33165c4b586b2ae2ec5e8b715e5a46a8c716233c4994f0ba82100a5e81083917a654c69610ea1c414ad2714cc82a815ed7ad24b8590422c41e9aa13e22c5898a15b5fcc798d06e624bc97305645c0880515e6f4e29a72d631c5881907e0f445b266ac2c42c83d0620940c8bd0d21942e88b12e20c268c7614c880705689711e2240b8010fa1cc3182157c5887509a0349a8bb1722dc5586f08e0f40382243581902657c2b9e321cf59ab3262dc068030021222c43a85d09a15c298c709608c0e811016198bb02993eddafe2bceb98f36231e57d532cc1742c84f0861041f86f07a0ec0282a8512e427c1c8293a4cc99518a644cf4e48e89506a84b10a13c1081d02e054028790d21842d83f05a02403a72122b498923a33c1d9c530a0cf4e4a798b23a254b51a1344b8aba594d3)))
(br 76
(k 0 0 0x0)
(br 105
(br 156
(k 9 52 0x16f0660940781d032ac8392d4e09ab34e694bf95f13a684cc98d3025e49a8cb0ca1742183f07a0440680517276ce49910c21a42d84d08a0515a4d51627fce89ad2762ba0640994f09503204c0292ead82900e17e27c274911590ba1541e83902e429330d62bcb30549620b42a82912a0b22544786b06a54c238850f20b43185308645c3892226a24c3481537a6e4bc86109e7f4e288304232c0e9c93c22a4c293e2e41e81ac9330cc11870d20f4398673564d49988b112214b78650ba16429851066094078664188d503a6cc4b98b30a194c09692c653c228c10e217c2e8372d603d6cc29b1abe9f53da74ce099713a21434aae1d4ba9d50932ae3542e84707a0c41081d1120640980556c5995336a1570d60e44a8e29531662544585904a0340c8c986706e48b3a01516849ab65a8650d21744e9a112e1c42281137aac82440f40282d0520741ca6a784a98191aa5a9dd2ae0d4049853fe7f4e085537a684cc87d32a094598710d21942f85d08a10c1f83105e0453b3e471c2385703e674cc9632be12ca795d07a2cc288a30c226a5795917e1a4e483b3a2714d69a532a644c28d506e014be8c11862dccf)
(k 8 54 0x1b88901200cd09b70ee12c039b13566448b86306604c5f83b03704e0840a80f6842a83d0260e40c8b7604348610761441880500260a172c654c6a8af09d16a28c1788d0b6224288410720cc04b0a2def2a7668cc697f2d61ac4baba744dc9af35a654c998f1f233c5c8750922ae604bf95f23a45c618b715e274488890e214d7518153cf382d5355c4da8003a1380b1859d4ec5d8392b686504a013ee7d4ed9d73826a4d19912fa324598890a20bc129530d65ac5b87d06a084f93ba5a94f2e24742f85d08a10c088d519e25c4a8690ca0fd5902ae2543a84b04a0840c8890ce13c0d80700205cb702712e0044285f0860fc1781300e579535c50c9f73b6475079f93c2774eb9bb35e2a44886106a15eafa9e754e59bd36e6d4ce9993225e4b996b1962ec598830ae14d69))
(k 9 50 0x2a61629d8bca8e53cbe8b73062255d3f2184e89b535a2d4528f917a5a43924780f0024d43c8530a21341e835026044048070c20a50460042283703a01c0495d0820941081f0365a55b0528520855305182302a04400b92aba1327cbb85886108a04c1281100e005af2d658c0c850845d5720c38835042054048bd12e13c0c9c5026d786f2e6254028a1076529a92ba07444861052b5e0740c86105a07c048851a4e383f04a12a2143d83d2e4358670ce94a2544487b0c21141f8231420240097d07a07c089a935a0d25c8257f40eca79752ba2a4588031965dc2588f0d607c2283706657cd09360a12941281f724cf01c90a2f4508230ca6044e8932762243c8730c207cae97629e0344b8530aa0d415821032044029571422543884d06203c9a9f25ec9989a8b512a19e23c3588b08e214388191f21a43c8730ca074a51767fcf69c5352684ba8890f60ac0394f35a68cc39831264dcaf08715e5985185302e004a795d1762a44788900a164278450820dc4b81d2dc0cb2955337a0bc4d88b0fe1aca79371f22dc598af1125fa720ba84107a0ec1a81b0129ca9e2bcb896716620c498490662729a93b36a644bb97b23a2d43984d09d9961bc1c81b01aae9331762dcc3169324bf891)))))))))))
(up (br 121
(br 163
(k 9 36 0x234369aa1a44a8071161fc3b8512ea0e41b82d0260458516e1c42d85389912a5bc4387d0f21d4298395e44884a85b0a612422839225029ff3be6a41480305511220c3c86d05a19c348630b614c2383905205c0186685d0e61b4068690ca1542d85303e10c1c82b022024039b2bb86f0460772f621c3d8531855bc9714e57cf19c32d65fcba95307608c068075949984d95f122ae9e907f07d12220c238710d20f41aaca0379aa64aba2544e8e70ce5e44486d0c62ee1d4378590a60cc638519cf0e20640997730e0ac3b9eb16a1a4558a10ea5e45497f574a98a509558409eb29f13f27a4f39d739271ce29b334e67caf9531962ac548a110a1d4688390f2d79fb057aba335853266c9662c217a584458750ca14c1989534c3682b14e6ec07d2bd8713a6143a83911a22c3d86b0ca16c4785308a6a9c92f654c998ad142214409f20659da638d50ea1b431829006344448470462f61d43986f0a61041d823266084bc9612ba0e43c95f364f48ce8bf82b016584cd2ba5f4b31a61aa584508950f617c2696f1021c4c997b0fe54c4d8853e559)
(k 9 42 0x738d131e61cc197911a1dc3485b0763b4648a30e226c4186d1b21f4538a11320a4118890de19c318c587b09e0543c8770ae1041f8230772be0ec118cf0f61bc098473642943f8770e2164268450aebe8830cf09d364cd11a3b5391f22b40af354998fb0da2d4558a5122224428830fe1c41e8390660153916e1842895e784ee9db38a704dd9b936628c1e99919e2dc4b89311e2143986107e5841c9b2794b69a5302344b397d2f25d4b88c915a29c3c8cf8bb85b0865847d8b913e2443f83b2da3b468ade57c679ab2e23245698eac83344384702e1f43884307a03403aa672cd99a516e08d03204c4b83f03e3e4378d902e3244c8470fa1c41e80d00ea98a710e2bc498534ccb895d3be6c4d38234308030a607c0c8130de5c99e6b4cf8ed15a6997f06884d06e5b41481f04e3356934e68ccb96f0ae3b4568b310e204298a514226c4287f0f61ac098154b282901200d69153052668ed15a2144087d01a01c528b31326047cab20d354c4087f0f65a9770738730ca2541686f2e62d44d88f0fa1e43a861082ac85e98731e5cc6a8c91261942f85b0820fc1d81d03204c01b267fcec9bf36234c228ac9f20cc5655f3022a4bb9b204d88b10a20c3f87b0de16c2697d0d61855f0d95bcf49e32a6244324098af19a2dc5a89b10a2043f87b0d616c2483d5a45192e88cef9bf36e6ccd59731a20b41482301a01c0181a10d204405bbe578370a603c009b227c1c8e73c2674199592a65a4588a911a22c438551a21ce2d45489b0f61c43485f0720cc1291e5f4538912cc1d8095753b))
(br 118
(br 156
(k 9 42 0xcd312244308ad13a6e4c097f2e61a418a2fc5189d12e23c0d98eac97b0da6b4c58630ce61cc18890ea18b0de0ec08ba238abc8a9aca60cf28fb10e0bccd97f3720bd54cc58872fe6e4b784503a6a4d399b3063ec54afa2ae9d9a518f2e604d6b06389111220c3c8750e61bc2c8550a61142182b036a986d58c62c1782503e07466abe894618b70cd684bd8d7a9e0a72ac4e8930ca0d40a80f11e0bc1589b02f8855fc5389b0fe194be80f196638750d219c2a8698e72d61a42a8352a62b44d80f2de32c33b2653cfc897564c112a1dc2e84906097e67cac9892f658c028b70e61841781d1530a60ac0987d34ccb9812ae30c32c4795f0de19614c178bf0770360059913a16cd312a6394f1845288903e034618b715a234368630920cc5e4cd0ce194c0a153c24ed099eb34e244389633125fcb594f04e55c4a8750de1741d8a95bcc1ab66c414a5e420835032044274cd31d139ab27619c469a53061b41482318223cd998f31661cbd8c315a29c4a8890d215577)
(k 9 45 0x17f2a6594c384712a2443e82904656cd18a11021342485b18d1422f4698752fc34c5597b126275069d935668ccb99517a2a4188a10261f4c308706208c0e81314a2044e89912a1f43c84d0527d9832ee1ac2184397d1f62143d8cb17a2744d8810ee1d42e85708e614e715b12237a6095f10a2043d841062316244458710d613c1882b0fa668302ad92e3340c96f2d6254378d114e0344887f0660b4048c131cbb8182c79221f4e70850bf19a68cca97118e254d306089d0821fcec93e1dcaf8b703a1f43985d0760a45cc5b83b03e638c90892ae4ec568a700e2342183b0420740c81301a334d332c6043781d0d61a42783d06a04421cd3614345770bf01e004be8cf95f31cca857076614e69bf0c61742d8290bf922699ceaca8e6243c96f2be2546888d10a0fc0b8891061d43786d01a1a43185b08e34c6488f0ce0d4118030cb0691a62dce38890ce18c2283f06a0c40f81d02e739b32ee1d4674d12de6ec668c9304a9a8e794d09893065acb18bb2ce3ec61893052998a99472ae6846185716e29c498810fa1d54f0890ab0620a40e9d32a6ac9810ea34cc499f31a61cba9712d627ca78c75b4e28b1))
(br 83
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 125
(k 8 37 0x70cb9843076024039b23044d87f02224da13ca58c58cb996716a2a4228930c21742d8590a610c1d99278cf09bd33a5a45889111a2dc458870ee1541832fe2e43b85d0b6d0ade6d4d986935e63cc097b2c621c5d8b7126234b096b13916a1c43085308a0dc1a99a5dd590aea76698f91734ccdb9752fa139314c798b2ee5b4b289511220c3686909d2be1f4388290466047c8451722644186909a4ec5a89310217c4287b0ca184178e71764cc1b9b234cba9670c6ab971)
(br 102
(k 0 0 0x0)
(br 106
(k 9 36 0xb098d34267ccb8630aa55cce999326614b39330ba1642981919e3045d8b50ea114d32b254c508651362043d8638750e2154288698d90aa22c098c51562644686b0a20dcb4ac226c1c9992f631c318ab09204c508b71321bcda96539a9c87b2b224c4ed852665c407eb48b72b2194209831325ecb28b50f6644c48750e22842b881136a784da8e4b9ab1a216411e1e469aa65ec5745645e98316a26c55afa7fce99ad30e5dc3882fa69ad25dc5589b54c5086b0a22dc564d94ec639a116530e1ec3a857026b583262041c8374e5594ccb88d10c732623c3a80d0b28930ee16416847086094a99b25655d1723445896151cb306d17615c088b915e1ec2584106e18a5999e0aea9e998d92ca264234509bd3a66e4c78d9032054008bd3c26b4268414e415453c0b80d0aa4e9b90265c4b08d306e7951298f0ca3641c8cf16e25c2984118a134469f93a60950920440193a2ba044a9869234ff96b19e054078d96740cab22e4c139cb78c9)
(br 183
(k 0 0 0x0)
(br 156
(k 9 42 0x2741e83906a0940a8015843e9bd36e6d4d085733a66ccb98930a564998cf1822ec5a8a90ea19428845082064a99a61420543786586f0ba0dc0b80d54ce39ad0ca1e417e044bd16e1640e8133665fc0c8150f21d42b95f0a61045d43c8650b20dc1982f05a064558150260255d0c52c4e39cd31c314af0174b3274068012ba1141683f12e1e43681902a03d5931e61ca78630aa1992c26283c80d64cff9bf35a24c588650b6104169a61530c216c2083b06e0bc1681301e0044b8bd31cc197b0aa5a82d2698ab13e284468b12f45d8bf16a1d4318412e454c418750e214c2884b1a6164278cb17e1b42a84133cc89850589792762dc4c86f03a1942080d0125dd5d0322bc4889a2c45089308a0fc1988b0f60ec1693319e25c2c81d29e6f4c99b936a68c189a133665c128712f257c6586d14a628b903698a4e84888b022264bd0b095f1962ec0087905e0740c81702a04c0798a0d66b4d088909a0bc0497d0ce054078b50de22c0e8192f204cb30912f4c78b9076698ce854c508970ca2143d80f5749142a784d282f2c25f41887114a6f4dc9ad2f20045e8b931cc109d176194608af14a2844986d35a1d4378590aa14c2784131a33a5ccaf87729e14c208b518a3045f8ab12618c2e8453425944c8592b2ae9b5364e7)
(br 103
(k 0 0 0x0)
(br 105
(k 9 44 0xb685f42f4b908eab98909e5cc5f55f0ee2da14405966739c735a58c5f987013aacb3a344068b91621e43b86d0d23643286108e0ec1c8350620bc0980939c2757d17e28c2d81902a03c58460ac28850ba053f67bced9c53826f4db8b7346674cd99731e55c638b50ee1b4328610b61142083f07607c0e8190267397a21d4731a2fa51cba9732e224c3a86105a014b095930a7bcb68b71565fc2daba0bd036004028c92ae134a38c116a2243c86506618c3085f0561641e83905e2cc0ea762dc2d8530a21140c81356c1827388753c01a41081d03205407807002a3ab26085b9666ecca8c510e17cd398d31261cb68750c25a45d85b39d3315203586f06891e4484398272c638bb1661720740380500212c6584307e0dc0c8130ceafad27ace89c73626b4cf8990ca0bd04247a8e7346c80da478cb16a1940f86b01a02cbc84b5d4c38932d62c43085d0ae0dc1781d032c99a72e601b84703a00d7d2bacf95f1b25b42d8ab03204d3b39cdf9672c656c648bf15228d53)
(k 9 49 0xb4c5016584c985f2ca2842d9992a66441d97317227c2284307e0c40fa8e5b4be87f0ca2ca16c2583503222c5d84705208c0897a71cc731e61cc29832f622431809355cc597117a21432829274b58a12ca2c4578950f21d43983906a0bc0998e2342981501e1b4348630322b21143695317a02c448650c61641f83102e00434aba00eafa4e95d1620e40a86d0a211c0c80f17a658a996d4227acf299d122144e89cd38e6fcd89ad356684cd9852f65cccf8b71421940c8af0f60bc4c80b998e4eafa764ea9c938e6844487903205407a8e574e696b56431a66b295d1962d44988701a01c3c8710ca0442c83d07603cb695f2d2794ea9bf34a684cd97f2f613c5a44cb16734d88b705e2e4b09b5344c10063b4259b165fc218270126155d1820ec5f8b94167c45b8a50ee17a575612b2154cca8e5b4da98d364d38238b30321b4218390660c41080f136264659d735a69ccb9892ae2245080d0af5dc264bf362644c287f2fa2c4428630d21942daac81902a574ab85e95d54c2f57d3042f4ab8d09f53e2794ed9d933665cc49652ae0b45b87f0baae86083f0760a41282303e0ad5315d564dc9b29d8a98750e20cc169693726d4d89af35a654c69893025fc3b85d0b615c5b9612d65944d87d0c2a79ce59cb195b19230c548a3))))))))))))))
(up (k 0 0 0x0)))))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(pb 6
(up (k 0 0 0x0))
(up (br 101
(k 0 0 0x0)
(br 127
(k 0 0 0x0)
(br 178
(k 0 0 0x0)
(br 155
(k 9 54 0x1a619d2dc0192f4628a7086254058790e615c08b3a62c5d85d44688b0ee0bc08835062014578950a61fc3185f0ba0ec8f10205c08807674d096b03202c329531ee374628752f451ab226435e3141f8b916a28c3a84b02202c6697a5ec3687330e29c4c8431025582d2cfafaca8112ba88b0160243c8570861dc398710620855963457cb709e0435f45d86d0bb2b62dc498870f21c42782d0ca14c2584703a02400861aea2bc10ab2654c684d18a2641499e698e29a22c4418a39590a2104a99aa28e3543c84d18a15cb996f2a62d4218591761c42884f16228c4f89d1061ec3986f07a7e9ea60c3e8c717e2143546e87f13e2744c8850eac28689573ae744e59c93866444a98d30e614c197f2e644c348b114a1cc4f89d132214418810fa1bcb787b3ccd89a9336147354a98cd18a2ec5188d11221c428810fe1cc24ac22cc5482342c86f3543185709a0d41683259502bd4730e2b44e85d0a66259d42274cd387d2ea2e44b8750ca15c069731920d41782d0266acd510e0a70ea6a9a6634b1867aa61ccf7176564689852fa334598910598410424d9e630d5d)
(br 177
(k 0 0 0x0)
(br 194
(k 0 0 0x0)
(br 126
(k 9 52 0xc32d22243485b086064a98dd0a611cd311627c4e89b1061ec3c8730c30de15c2784303225d572e628c1c9ea3046496f0b531c7bada774e89b73626bcc89831662c4548a51222143e8630ab8c718218c2c82101a00c5d8b31522744c8cd31458575362374518ab85f036285950a114ac69c10d30920b41380b00a00cda9b1336034c598f32e5cc618a51ee28c50aa66d8b096f3544681561142f8590ae1442784d00a55c2082b31e59ca99430aa0cc7a8770ea1b41383a194d18b90b614c1b8213266acd39830720bc008570fa5d4b39530ee1d4388610ba1542883b0660355d06a0b408c3a87102e1641a81d02a2dc2b8511ea0b45a8b10f216c27849042244399a6654f72b629c619aa604af87f1770d264cc48a70e216c2884f0125c57d192334548a313a2042d25f4b88891621657537a6e4da99932a50cc98a70e618c2d81700e0bd04a0343d80b32466ca13be6acc798914a19c2c83b05a02783305a0840e81502603402835016aeb3eb49e93926e45741d88902aca99932e5cc7a8b113a14a5fc4c8411521e41895d5f5573622dc519bb30617c574dd9b936e6c4d59a733200c698212d254ca18b10fa1c42d85907e0d41782d02a04c0680b07305625c308590ae13c0e8050be285753e65cc4e8910721aa18c1e81d02a17c2d8590820e4189ea7b9b60164d507ecea194227b4e59a734664cc19531460ecaf9812fe2a4408850fe1f43286305209b354548a110e0fc408690ee1d4388670b222c2a84d1a60d4168013dc448ab9b65f55d2e66e4d999932e63ca18f515a2742e8b537547)
(br 99
(k 0 0 0x0)
(br 216
(k 0 0 0x0)
(br 169
(k 5 19 0x4da86314558a713225450c398392b2699d1146724bf9ea65cc395b1922944b9af)
(k 9 76 0x6dabe5dc2b83906e0408cd0d22a40b80312e07c5d8870a612d5f34cb79fb36a2c41582730cd999b32660c4f8850c63dcca8a333a22c3d97b3926f4598186669811661e40c9a627cbc8b112e244428650c610cc98db55c34cd198d31660cc09712d62dc5589311e79855c798b334a6997b1465c45288b0d32be2cc57a1b36662cc19731e61345188b10a1cc3185906eacaea2f62e41b8b716622c3d86f0c6164258f72ae5bc528850a26a83143982915e2dc5386f0720840f85dc1382102e034058031121fcbd0de0e56934c2b8a93765fcb98b113e1ec0fe699b66a4c18312de2143e8590a20693d4549610e213c198d10b2144648c11461f44f8af0be2143d8bf1722c44e8991061e4398571891722b43d861076054688852ee1c4ba8770ea19c3285d0ae0bc3c80d00532bc796749b11a1f43a8710ae1441982d02e04c0680b5ecb38f539669cc78c909a0d45a4e19b30a20ac6e8c91621cc2784d0921e4d32e6069b3a5fc3e8750ae1255d1a22c44e89109aac83c8455845a5433545982dc4287b0c6014bd15213c208331ba3444c87319228c4e8910f2164db3dc6684d8d30827d4f79dd35e60c4e9d519a3040989305e5659d42283cf99cb36665cc984d0760345c8750ca63cb09131ee85cf29df34636c3886b0ba15c2a83d06a0cc0b85749b1a663c6684d55cd537650ce39b934e644c09732e23445b8b115228c5088910e2043f8633cc33aae9b534e694d19812e22a4518a111221c4087f0ca18c0a8110a102a04c0089519219c2980b34a6e8c519a734dc9b332e644c79792e650c61b2a2d45280f725cdb1672b6344538310e21642888d0e657cab89906a17b2b636c1d81715626c3784b07eb48810e655c5b8a70f2ce8388b514e26c0989910e0fdc109a2d20f4098b55e4d30a10ba1342283902e334dd3d5029a93222a4b08c117e28c36afa66547))))))))))))))
(pb 5
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(up (k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closedF8 : ClosedP 8 [] (rootF 8) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(pb 6
(up (k 0 0 0x0))
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(pb 5
(up (k 0 0 0x0))
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(pb 4
(pb 5
(pb 6
(up (k 0 0 0x0))
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0))))
(pb 6
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0)))
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(up (k 0 0 0x0)))))
(pb 2
(pb 3
(pb 4
(up (k 0 0 0x0))
(pb 5
(pb 6
(up (k 0 0 0x0))
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0))))
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(pb 4
(up (k 0 0 0x0))
(pb 5
(pb 6
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0)))
(pb 7
(up (k 6 10 0x5e88918a2ae4b85d8c997731d53062aa63646594a2a667853ca998a32c5c9820bb8ce0a6c986099123d532cce705ccc72ae11e5e8acafa60813a62982738cf1532ccd3))
(up (k 0 0 0x0))))
(up (k 0 0 0x0)))))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(pb 6
(up (k 0 0 0x0))
(pb 7
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(pb 5
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))
(pb 6
(up (k 0 0 0x0))
(up (k 0 0 0x0)))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1.H1 := by
  intro c k hk hs h0 hne hav
  have hn := not_goal hav
  rcases hk with ⟨hl, rfl | rfl | rfl⟩ | ⟨hl, rfl | rfl⟩
  · exact useT (by decide) closedT4 (by simp) hl hs h0 hne hn
  · exact useT (by decide) closedT5 (by simp) hl hs h0 hne hn
  · exact useT (by decide) closedT6 (by simp) hl hs h0 hne hn
  · exact useF (by decide) closedF7 (by simp) hl hs h0 hne hn
  · exact useF (by decide) closedF8 (by simp) hl hs h0 hne hn
