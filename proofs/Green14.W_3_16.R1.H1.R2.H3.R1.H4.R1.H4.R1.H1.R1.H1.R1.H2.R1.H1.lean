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

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000050004000000000000000000000000001, 0x4a0018400000000000000000000000000) :=
(br 132
(br 82
(br 80
(br 162
(k 9 18 0x49418e9190e2160f743c52cd345c45d2359448c8b95618e4f45cd650c748c8b8b29233dc9b852d65030aca7b8c48db2669ea1e9d844c48d0759441cd927aaf88391726e13345d0f041c9f1769da4a20e3245d90f48c1864b8339a61c44f4bb4ad95014e3988934c21e27c8b3146484584f8d31e4c310f03d1cc0ce3ca7211a4f8c931c44c224718730f4bb02925638c42c42d2b0c54dc792524b853917186488ba0c51e44483508b1862440f26292e31c5d0639162e46191e05d1121482105d0fcbb0952dc2342ec8912e244671540671961dcbb0b711e19cd91544490218614e3981e96e21e21e4f8e71de27a7b853a5e5d89692f25208f053a5287a7a26e8985d90726e9787a638584c70c74e479087a7a4ad3d1c641c899372c23dc3d1295e431d650c71e49717924431c4acbb394690e708932c58d0726e0f732430c898e34e4488999ca47836cc71073dc3652b13d20e73a5e1b230e5a4af9762264a4c73bc314618b307b2ec13c5391331c2ec25d2b0f64d8738db18e3b8538b709bac2594c72250f185a113f29e43c9781b6638c24d93d0cb0e229c0bcc503bb420c553d7d58c32d37216af84d8ef09b3dc26d0f10b4f41eea39c619695842cb99ee2e6978b9a1e3bcbb4a431c3bcbb08f22c39c912ad31)
(br 158
(k 9 19 0x3424dc1b6d0a524449082bda15d44e58508f9763dc44caf11132a63af20c71c6d09795942ed690af5841ee34c73a6e30c154bb0399a60e65d8c31cea986193916930a878e510b2dc4891e19147c47d5321623e888d093b49ce32540e353cd31ce1963149f8c906990e5c91f0d31926192e0b913c53c9d9c623e948408b917cbb05d9c630c910a726e2e43645d9028784b8e309b1b67b8489a6478b592d0e31cec29170ce1c636c8991e1c69b95e0c229e85887394394db0f2174970972b42166d992216878af06587a22630827a163384389b1b69c83a8770770ce5397613738c54cb296b44c45ccb1292d29d84b8bb42c484899b63498ec3871841ce34fc858d313f3dc216638699ee1ca658459c62448f033a261294b50713745caf09da4e45ce70499960968e624cc7122858b30cb2bc24cbb0c70930538e62ba1611e3d824d2925a4395f12951cd313139d0f56c39c1b69f89da3e42cc712208f41c5b8c71ee6981ee3a8891c620c488e50f73243d0e2578b48e726620eaf83d8672bcbb2ac1766d93313742c4cd07125252654d311311336c6850b5a436cb49ce0959ee698639b641c73aea09d9b65d85ccdb166638684684b30f723c89ae629c26ed098908f5a53b34c36ce703d14e21e42c738db1b2398790538b90f42a92e2445db221a642d115752f)
(br 156
(k 8 14 0x1896448889d85da261a612544cc71967b89794736c184e36845f48f85d8e716e1766d8e323ed089d9964485591f0d33dc5d841c899431367b98e1764955318138c6751159459ca586d9251742bcf725e0d33dc978f26452906d86d98e11f2ec659ee2a6698e3684154beb220f26041843c90f34c31cbb222b28928792bcc50879a644c31c8392711348ca59c618e13f38d2308b0932de6386398a2be5d894a8e838308b50c52ca1e84998561d0f36c5940be309760c717d31464b4a5949285d2ec6109f15469069063acace87a0690f4af165246ad81dd3f15e559ee25561)
(br 174
(k 8 14 0x314c70a722428e638c22f22acad830a5e25ea397625e2269d93734c39c3143154f12326c569ee18a1969d8d342c2766394f15a8f81841ea76276ad83c95b2463a85d95671831d1305219c1ac2dc47a263dc2ac771842b6136978c23c89d8ca9c62c9b298843c43d3b09f14f43cb728e698979661a6658c309714b21c4c4659ee4bcd91b64fcb38ada5e18136d4f262879210989b63dc9092f27c3dcad31c25e36d470f709f0941dea7a4236d3b2ed290a39de34c24c5d8d34c4858899c6595110d32c24fc9892f1234dc2eca38e712323634c34c5da264a59b1631a62b4658919767b85d8f736c3b0f70794a4858d92962ed8509b2ca224908ad32215a51c51c9b6854303b8bb3dc56844c9487a448658ef4a4348710ea0d44a4550ab184f70858d36841d4684612ec225911329789e1861722c88d0e21862a81e8551846b06291624431c31c45a8e3090e19631c7919d25)
(k 9 17 0x21ac0afa654c89850d318e18450cdb07194736c950ad4bc45d754b44bc6d84bd0b05d8c33bd2b23647d291ce44d250bb44413329683b020f74ac4ad6712b56d9114f28e52d1f063a3ebc841d5b0c32b671a86312176c0a1a0a39a6898c48cb52c89a8e4aca181eb227b8c8830a5a6d8c8b3221639d6915b1561763ab620a79767b87ba8e1b63dd4b0f715e36d2b058d851564acada7650c87605250959ee4cc30a7b90712b4953b12512529e9d94b36c56ca58928af4ac870a99ee296ada860db0db0f407a6d9122c85a9ee0af16c3394b12e10ead81e9563a87164434cad8972963ca5225688aca0bb3bc85877a52909311872fac38938d22ac2cda53dc51c9596552c57c3dc3495b4a43dcab4c40d20bb4ac0c287926b2893a86948949566d86d93b28652d8513f44c057a8e50d233dc8d8a3a4e27677aea14b3bd11085afa0aa1846906915a2ec83a5213e61c3d0c71762bcab09f894a2ebe8f756c4dd8548452c9891322e2761b6948ca8ea3246914b56c4c4ab43442c23c898ce0ec2bc6d88f4a42bc36d3f2a652cab16525212b3bd4712b04f9a62c65da8e2ac51d373dc34c63a1627e6db0e20e08f3dc579a631c1ee698bb44c23c23d6f42d5b4942ea32c5d4c31769885d5ad2226284ad3121aca98525561)))))
(br 136
(k 9 18 0x13d43c8f89f887a6227a8f98e2a22ba98a3617e27e639562be2d2565854dc4b44aca195b2a631d3d11323625a9890f256a388985d8538af16eb79532729e8bf11346c4f50b13d4ad2f15d25a1563145ca2627a53a2e30a4e418a878c29b221e51d0b22e9ea6e6984e498a4646c11e98851d312fc4c4b2a9e29e2bc9ca5616548d430bf4b52710b4f45442ec6393348c4ad690ab2a25954b0711563222ad5d4e42a25d53b56428e4c84ba962ba9d8ab4f51f11f13d31ca789e84ca1648cbf13e9b9c611f1d41d53111f1c66c898af225e47d5114b09f9631cc584bb1611c66454b16356445c5d92f0c757c87abad2a2652ca1ab2574b0a7623e8b89da1e4dc2ba87a621761cd2f06284b5852b6545e54f4f417615744d5f1a643c9b8b0a569e834d5d18a9084ed3d4c412f314575316545aa82c6847d3b0b5a262c6a994f2864dc8788f95d4ec2e45d8b7286958aea2e9eb0a1412de5d9591532567197928e19556471a7a9685385449913e324c50c51a61a653a8e18a27c5784ca56256648b7064a26639b22de55ca58a8a7623e9e828d4b4c48d8a3a4e28e4ed2d38d753bc14e2ea998bb07516f3655d4c40ae2ca4ca864cc9891b38c574718438ab19a52c2e55d2f2a881c5515644cd751334842ec19c498ea2ba6ca628f8aca6e11709930c97a8622e2cc5b8cd1462e4558a18b7840aa68f8b92ec2eccb4cc52ca39390872ece34f4e7)
(br 64
(br 152
(k 8 14 0x12d27a5444e86599514632d5d2c218632d7550c3b8aea3e1ce47c658ce10b24630d754b4750f7161282514bb0bb19647d510a71862ec7512b25a47d0b11f21639c39cbb0d2a165d4cb0c71ee96a7a23e4eabe0f747c2827b99615a638ef0979ee7384cc538e339cbb0a08755d447d3d4b4ab15d05d8a2a562b4f711e27c6944f54543c3353713d47ccb4a42163dd7550da11ee66d7532a1ce65543544948a895d16f5d58d13a1a150d250698bb3dc25cef16143c5d4c74f436c36d0f0bb3bc29cd318d27a54432d5d077256256659b606131c5aaea34cf70b915d2ecba9ce3385d92915d252c085da7a27428c6388f13e43c1dcef5841ee658c7216ba95218e18e3bd414b53b)
(br 176
(k 8 16 0x669170872be2acc710f0ab1b630c4713f38c28643cc71ac25430c9f43431c2ec471e47b29c4a85d906a187109f15629c6b0a198e5685aa1a348718504ef22e43cbb18e3b84f4db14738c5c82d9a621638cc323c36cb34ec2dc31c6b0c723c2accd09395f59c9f8b3a1e216479861633bc8797617610e29cd307b94e49c9e9291366384f94623d430a313d43c4384f4d319c20cb711e21e7b887a561862549f2ccd913704f93728623cc729e85895812123ce525c698ad13e28663a1613e5da2e16359c8689993d2ec4352b0aface72a0e12b10e2dc569174fc5d8514b353c479ee2660b2a2e99a8a2ca8d8a189d966958a284cd4545d590a748ca8847a521655150d43ccb)
(k 9 18 0x28653ca98b9614ba859d3b28e2755935217609d2ed5916728623c8faca1766c83a89d2b2618448a91a150c0ee28c892c6ac8a3a5a11f28644aca6382a8612e4b4a4a2c64b4b495912d2250d1654a434c6688f97628a47d3d35a30cbe9b2594388b208789eb0aca97d364389817041a6b789711b2465d87167409e87a6c8e72dc8f8b533a0d94f45a9960ef6749e91f2ec8916f1b233444a520e74f4b907b89d976a291f1ce86aa21b22ec2eccb13d30c9103d08f0e431c5d8594bb0b24b4c6b522ea718c20b24e84e8bb1c4948ae9650c35d4d904d88e1362ec5ba9e19a9f85d88b27c31cef09f20e4ac2ec2ed43256978b39433bc6b0b71a61270f4bb164252a386695a479121652eaa189396e0cb17630c63ace15a32a5d8c350c558be2cc1b24b4d31663dc7384b4b1976394c70d91eebaa5e19634c4b4e310b4a46c8891ee4782ec691ce2ea6c9512d277a7a1a62ec2ec770bb39c3dc5d94532c0c2c692a1ce34c5a9120e22242569d9652eccd43541143031d432249baba5a447c388afa561129d844a86a889d15d23e948ca8c308b1462a45b8d3065a3e29c47aba544894f413d224b7aea5a4aca5a2d2286a8844ab22b24a58125a2c89b8bb2d22ea2ea63822c890c53d6a45a4618d32e41d42a6978ab36c2242e65d89f5649683893a1569e98e0c24f4cb49521)))
(br 72
(br 152
(k 7 13 0x3641d436c518ee27cbb0d90e32a25d94e14e56829cbb2bc1d44e96a11b38c5d8d927a4f4a8a7612c4ec3b8c624c4ecdb1ce7b88788f13e1ee53a161710e75d53b0ab57c91a3e6582ec4e88f8e31ee1268595634c6112328e42ca72fc10b57c4f54743c2ea578baa5a36527077abe38c1d57147c2e611e7191b2a63a9ce23e3bc3bc9d2a64342b51b0e715e3bd5108f21a46d0f4ec49c38ce70ce5585590b2fcc3)
(k 9 17 0xd311324646d930c212332c65a764cc95b3a1749784cc97b3a389761b205a1659d25c4dc4bd330631762ad235e444c2ad1f0d31c632c2ed131866c86185591f0c52b4f430c5f8892b25e50d1650614ab1c6b28e216547c48c5592f23ece91225647d0d27a9c838839064caeaa2ba87b8bb594610938e24e8d918d09697e3245d8cb06165444c939863888b8bf1861261c6858719ee38aea9e85a8e71de2bc938a19672ec1845597e1de2bc47a7a4485955d023cab5953d31a514beb52071ab212d564f7654a895d19902d0cace9a95950d50422e27a21c185512ec2eca70cb2b432caf03d85d2ecd3069a825a8674b2a8a43421c2ad3d21aa097e44b422a221a515a90bb2742ec969b22724b59d04ed6532c61a4a2a20bf36c6582cc5f97621a659ce34c0bf256558c9176b29ee1760d65f8d338c610d319232c7503b8e34343bc87a562728f873a4a618e21ee21aa2886a461c62467b9331de2ba17ea2a36928494ef1ee27e918a2a5e898af8718778e352ca1a5a2b2aea3e12350c97aa2bcae20d32cc21a5d88f29c2ec389561c65682ece32bc2724987307b1ce47cbb2d438c38ca882c93a4c8b2abe45c8680e2329325597e2a20ea538434a716f47c8f0b5165434650710a72249e87b90723e3a95613d5bcbe853a1a39841c85a4a44c9592327a47ce312525621a8f871a4645c9e9166583b8778b30a747cab1711070ef4f5592741de8faa225a42c8991f23c08f02d1c5654b404f8ea96a3eac85daba544e308faca38c28cbb43416f48cae8579768390b14339c41c73a2e27a12e1ce5a9c69389e8e324e0e25d9dea082ec54d3327eb88278479462fcab4946d4928478e34f53930d91))
(br 48
(br 152
(k 8 16 0x19c4589718e12905fa523bc9323e95863a762769cb3a19624c4b89d51424d5723e9495f2763150f0c706392617e718a736c38c879a639ce506194696851c5d8f60a717531d3b13d4a41dcab24c3948791e28a09e28c651564597216e0f25f89489309318c2fc9d14542c31d3b06da7662a1e1c67280ab39cbf0d64683b8cb1ce4985591617e4d8b72ec196628bf4ac65865a1636c32cb30952dc498b93dc314ef08799623436c9331c4ece70470f72ac5f87391a0e422c3d2ec672a44b4638ea15630c5d83bc739764ad4311e1764ac930479ce31c899ca17696857d4327a6344ed712fa4b50f073a761ac30d0f21621e6584eccb2567b8ce17626c0f61d49b1e429c15c3397531c1d4e724c2dc5d87323431c43ccb0e730c44c979764b88784b9ca1cc8f5bc29c63887a8e18e9b89712b21e7b85988f2dc1ecef34cd9)
(br 144
(k 7 12 0x4ad3d152ba869ad25e432c2c8c925aea85d4c2a56495811c55f604be8650e2aeae24b40f65c87128eb49512822b654d3d2ec1dc2c8651361744b4499462544b48f0e23a842d811ce47ca893d394196358f61e81fa3e23e4b4b70ab0ab0f4210c7174bb1ca4488f0ea32469)
(br 160
(k 9 16 0xd91654ac9c8bb674648c517e95895ace4fc6054f11e2522fc4acaea3625e63a8610e778be94725618ea2a6e05daca4a496b424ac4ad754f48906caea4f432c47a5a27a6484ad7d0b19674ad752722fa5d84ad754f4897041c6ba88987b8e3276ba97d0549de2fd451450d35d52d6740f753d9d0c74fc674bf20e658ba9ce24e45c7b85f8f74ac739075941c61753dd2b13b256778a19cece9656d4710ca94f2564a4c682244dd5d32c498e71374ecb4a8ace92d30239428a48c8d8bf44c1129e8448bb59c478711928384fd9d0cb59d2b595a90c70e555c5d87b823cf71c40ee6d849a0eab84cc933bcc902ecbf24c8909c98e59c3b88393f05d8ee77877a56628779660ef1ee6487523d3b10729e4dc41c9b99212953c50cbf3dc18ab2a7e0ce1d49b8e523c0d6236628ce0d629e6297623c8932c50c38cc51661927b8b387b8e33153f04f0d6254438839a62cc4ac9b94342c2dce30c93dc5f1370649ee898648e541c8f0c5044aba226a29765d434d470b3324ef3656109da5e34c5f84788397e28e639b632c246639c61960c75845da8a24c4bc8baba2e29686485fa562ed653dc1929d82fcc924c1dd2d0d277853c4497651cb28f739d0d)
(br 168
(k 7 14 0x25c6493a0c91862fc4992e32d2b13b09739c498cb43c25c8b07385d3246584bd3b224bb12f10f25ce509325e32c2fd3b11e5f4c508fb0a44848cab23eb292f28c47c868c296534c7912313b19669871a3e458c295d2fa156b297623e1c65d9ca9c85d89583dd4550c868cd1662ec9319510b614b2a3e034c79146c28bb67403d2245db3a0bf25c715947299623e10e499729493d)
(k 9 17 0x25c558bb3dc1ee63a4a2562ed0f59417e8f83b847c8713625cbb49465aba176738b283b9ee4a4658e743454c9497d031c4d9ee2fc6d89591f43c73b0ab28c29c64342266391f1761765f82468f98a252b292509498eb983ba1a7b88992323e7189190f39cbeb3a9c89d86d50d594778e351443c958db1c62561527b9962563dcc911f30c1dc5f8a390e5d8d34b42725585992321c2fd251251d42ad3d0c345c48c44d650ab4ac26669a2e08f45d3d08f28611e868bf27a0bf4ac50d0721a23c41d0f59451c9e9de94811e31a465c448c8716510ea38b2a2ea29262ca4343588f12b19221eaf849a2e1d494aae348949070c74343249c883a5247847a7a2cc0be2ec1e9125398e1122386b12a25c31436cc918638c324a923c6908390e0c741d0f09ea1e538358950be4b86d8c91c618e9c91e1c69f8b61330a749c6923627a958448a7166948878c923c2ed253bc36c5387b9563bc53c3dd0f10d3bcbb0ef30c2ece316621e3bc47a7a3ba7611e4ac6953716521627a8b85d823d172a4b8a6610f0bb3dd3b06292e85a560c5216878c917691a8a11210e2252b0ea14e64a4a2264f45d862848cc55943590d41c4dce305488f11631c5da2e494f74e450c1945b9160691e43592e0bf1e49310e0e517626e878ab1ac890e510b21e9e91e9499627a28e4ac4cd3b44c4ac57c52d2b5146388f0ef4dd1708b9de1de41cbb46c57c338caa8645d270b31769182ad2b0a38ce5b83398e2cc32cc913d1533bc59d4f2ed250b392e21c59c9b1162565983583c9661a877853966328338e523c4ac3953d50d2936561)))))
(br 56
(br 97
(k 7 14 0x4cc7324c3147533428c638aa12e1cc62a3e1b694828ce519a858e30830ef26cbb0c51762484b9270591cc3293a18e2624e83b9760625453d09712651894849847a2628d3b02aa7a3bac209f41c24cef0ab39d212e43144e49892648420e71aa22ca4e84b824d0f4a48b8ef03b95e13a5f98a0e68f825c9d39c2bc2fc971ce3bc4a4c738d711712c24c44ec838ef34c63a8a1ce3bc858e3073a4e3bc9d09331d5b15125479)
(br 76
(k 7 12 0x1651650d34e4568f208f3146985197e17e334af0c42bce505927439cab1ce334a905198a6d8668ad2bc7b94638c738ab15e4e82a4bf2cc2fc579a61522749c98e27a72a820a32cc6685783b8cd3dcdb09339c1c62b426cdb4a419c5150f31438c7513a6382bc38d1f12c4b8898db1c609d4ac8f98a3b862857a529284e8e31ce5197e11e18e1de629264945792d34d71)
(br 34
(k 9 17 0x15e7b8b9176272394a28578838bf0ee4ac869262e28f87b85c97647c8703c8d621c9b59409e28c57aca1652fc7938c250878c710e65828cbf18e968d323e41c739562cc578669de156324db0af2fc3bcb910b31c42cd324c093276d29912a2ac92530a12b2bc22e9597e31c698638d32e41ac25cab16124c2ad5132456b2a0c7192b0945095ac22c2649562e5653dc2bc394106559525f8d318e2e4e30e31450d2b08a08a0a2e21cc72a215247cab195484594a89725da7a0791ac57834c4b8f219c2fccb18e11f2fc73097154930c70258558ae658439662e419cc708f18e499ee18e2fd0b2a40732fc639261a6578cb02fccb15e418b918e15e7295271815e439521522bc93092154468972ed290830af21e19c930f712e34c658c71541ec490518730ce478668ee2bc3c83986da0e1de3b85595e2fc20e4f43f1392acc70c70aa8b9261889510e1391b69486987ba721dc10e3ca4a23e48c1e53924a71ae22522524987ba3e1dd510a932aa0b3a0832e221e5c48f02795e438b09265481067bac23385789220e56c20c439961964a44a4e35c4790b89762c287b220794a455aa20af0cb23ca90a924c3ba82b282bc358550a91cc668c71a647832c578c72a4931a4c5)
(k 9 17 0x33a47c7798a30a7ba5212e868f21d418e34cf71c61d5250552ec3149d0c51ce2754509ca4a0e30ca62aca1764e862aba514a90db1c61a619a3b86d90707527a3b98e9d86d93b5940624482d8ea1569e89d0d30d32fc41ce308f3dd652bc13923c5946b2243a8ac8bb0ab11eb2a7a2b615b1ac4791225d2932c2244786388f13e25c730892bc31c9d1a56112919639c21e7ba7a0cb1662acf747c8582bd2938c27cc51761d531021d295c43a8bb13a08f5c4a91a62252d0868ea15623c2ecaf14625d3d18a10e09651816c7509e578a195a27c27c9d02db2a6740d6aca5a092658e716527a67caf2ec890c918a0e64d89507321c0bb194732244b81ee648bb10b3953d05d0ca44832c312ca6289e06510c9d1171c62165f8af0cb41c4ecdb11739c5b2a5410bf0c512a5789b05fa1e3147392e0e332c4e93e1ee12c3153921e27c4e9662b428c47c439762bc4e84a4a30f22bc1942a976274bf0311966285788f10e6688f94509d2ad652242344384f4af19a4789732551))))
(br 76
(k 0 0 0x0)
(br 168
(k 7 14 0x2fa65456c4a41d59524c3149b13b236ba894a8a14e2dc5789f22c790af05934c668bb23422432c73b6a23e29c1ee518f2ae8e507921644ab639cb885d15611232b0a2ba15e39aea26e2ac47a7a908908948b21a64697232431)
(k 9 19 0x2fc11608a4785d3143b8d21762525f89e98e0671064784f9161dcc519432c5d53b041a76718b084594eaf8658539061964d84eca722c4f89e893136638ea2be0ea4583b8a34ec19c28c750c732c933141ca2dc4faba276635a516113e9299108f97e4ad951a510b65429d8d4f46a5450c534214e38d8d1ca24c57492b6a6742fd9511f2762964fb4a2e632c7ba8ab88638a714f2bd7d4a47903d94e194518668bb10645819c631dc18c7309d916146ae8639863a8af92927a33457da131a6441dc5383396e0cb4a50f15a19630c9f03a9c6c8aba21e1367b8419de19c3b8ad98e1a65b89f15f515611292360ee2dce307193ea584bc9311a6383b88fad61ee3387b93639c4b50f1cc2cc6585b9de66ae23c89486193d19642c698f20b715e69853976978478cb18e18e778b709b34d130c70cb29c558b708f31432c3154b22c26c4788d34cf71a4d913d1a60671462be5fa7a5f46509e8ca948c52e40651d4568d21761cc1cd4315e28c4f0ea5843b88f8d21e41e96a23e56c47c471564582dc3d1ac8901e9121245598a112063ab25748904498e1125791621d5b0893149e83ca5a13d2fa128651a45902492d22416e448c31a49d0b08d20d24e9920ba1a4a90c527a0d62fa329125c83a826c4f31c8d83a83a98e3989e8395430ef2cd6123e57461430c63a7a2ca5208328c6398a1ce22c32cd30cd0e6638e50ad1963c8698cb0cb1165045923e2acaf0cd28c47c50c3aac21644a4831591a628ce52825a828c65ab64acc5224116448698e618a5188d2e418a0e6a183495d0ca8f91208a4685d0a71d425a4f4ae91220c468b20770c644831c3d1a4224650ba0ee12475156459760594f4c90c521)))))))))
(br 58
(br 90
(br 85
(k 8 16 0x1ce14614c9311b32c4111f48c2b4518621ca4787b13c2b2279461cc918c7116288909b624a658ee66865a1a4444985990eb08a32ea11eb2aee29c6d842cad25619631c33a3e20e5d90ea4832d1f2243346582285f2b433a621ce2ec32d2b1cc810930739c6598d311123c34c9b0d314c42c8f8719071b66783384b3dccb04f224224444449963d92208708732c21cad0e63348115e11218822c891362884112447c47c3d922314248ad26219c690910434cf1043bcc518e1ee66926082918db16525619e779370e747d1107306b30c669024c832c39a960af10267877065a9a88a262166688f869a164389386599e196838ef36cd1)
(br 151
(k 8 17 0x4b4bb1461a2499ee17677825a525912844f84c95e2928884fa4a698518449762466385d9667381ad730898ef46c8394621a46c46c8110f44c689662b228c1cc811754450b0479022b428ca884792e2448910f344bb046c935042bd2108f16648881179292889a66787bb1ab99711135fc42d672f23bca194f20e1422f2a6a1a1a5535490399262a2a48af0a499e488869a2132348a496f2841494ac89a1e2844ac5394f22657b1e0934a44a4af0992527b8a68a3a9267ae61ee4a4538c739d6d0b6a8641d2d068a9a09146c31cf74c45251111b42c90886ab221a31d2d0490e6205515d45c41129089d56440929494db)
(br 173
(k 8 14 0x1a628c7b85789c92731ce311133423e638cd3bc29e26c519960a746c4088f9962eccd39c44c09e71a4e45c2ece703b8813bc52ce719c3bc57a3e918ef17613a8d823a2634c39c898899de7190b0779022443bca124244c85a2e478699591272be48c69a421ce6698e2a6272898908991223b8afa4e1de39ca319a8398608114b28ccb47c7b84097610263852481334889ce08f41cd31de3448708da965dade8893911129a9392519c494595111444cc658409a6222858e34b452488840a9a484a08bb45c2224c88315e2b420c9d1a207328c579122456b13b22625a7191b0c345d4707188929c4087b8ef2264344dd1f1c651838c8794e6882bc348f22049d06714e1c64787199648ab221e4c4908a58cd2428d88da2621e0bb43d73296266738d12428f8899c628252c4cd1312d4850724ccf)
(br 195
(k 9 17 0x67848850c869223387b36c3dc5906d9224c8a3242132668338e707b14b24c6789e2626686684c88f13c4b0e71c621e6da7211e88839d39136518f224612c888931111426581f88724427c44c9308933c09e4990e338a4849942444909b61062483383c89f0ac5d84f12e112488718719b6274a119a3d84b833833a8225d130f23346d86294944448932348778689c61c6264c71ce17639c778889326686289f14e38c28cf72162043344790724c334bb34c4ac7790e146658a21f9422744b89114621aac82ec7b4b4274328c724c2487b8e332c344868ce1c6314489326d8518890409764784084096632c870659125782b4890ce3483188312623cd10db2364c819c9310e1dc2cccb11229c1e48f1b64899e138958899a60f74849492b36c27c59a161ce33ccb0d322633c718870ef226ac8e70698c74a431ce318a33cdb4e42167b84f8c336c12b30c1ecdb136106718f21b61ec4f2bc30c8589b1b60f2629461c628c344db18a1466789b1ce33a4e0aa1ee4882a89136c36c4d8ce102519761b632c3bc618cb1ce338d30db04f32c4d8d33dd4b08f0811122a8990871262bc39c8f0d126c444991e420410e4084111e2785908115421c511325199a29810eb794219621a46cdb2260ca4385389f174910c308910224c8723c24812630c5d08723ca10d2102688890930e310e36c9f24427c1b610e65ade5098e2a87b8db09e2245093210e10e408739132844445088f2646703d9322526d8349ee0db1ec4c88f24444c6d8ba48423e23c811962646899a1421ec23e4992b32c5990e23e33c85867895a427189492136cc325c3d)
(br 184
(k 8 15 0x7333c638cd10b1174347192324a47c33c66a361b6638820e71c63bc7ba961866590b2cc5d8cb0e7196718599de196539b61c60cb46c879b614738c59a3e4947b99e0b32568d87708fa9e47847aa64392225621a7b8a491f44413629cdb1ee489610738cf186baa6221c690cf14643425cf7164908488db24643c63838c27aa633d6f13954436c31d394442bc4f89348434c1944c54f0cb1a4cf08f0ce34c39ca308b13c2b47192b27cc3022ce71de4789f1ee4d87789d23643a9615324446c5651f25a5848699e23e31d110b3a1e47c778679ce216638a74c4174499231b612c739114843bc32ce709590e39d0f0cf29ca31cc4c45983dc534e74c44c4cf0c429c4125626236a63a22668f21262bc77834c791b615e2c93e21e27c911251de47c6390e0db46c77888a1643c8691701cd1b116a589707943d1f24a0cb47c8733cd1)
(k 9 17 0xce0ee12e49c9914b12ca1067a5a4ac8690b085ada49866aaa4c88213613244a924c448a8248413e508c6885aaa4ca220a2122a0834c2d0e638c259420775552112133c2e68d873a6e888f626206546d111311363c8a09120e7444a132c14b4c49cada524aa8aa8e3216a08a0a42444ad0918cd2bc1a25784d9422264893e17631c71a1619a2848119613e738208e70aa1ce4d89124c1c6578839271de33843c93113284c70a111319c3bca31223b88f94b1c67398624a1ce838ef0a310732c688c747c6290b0c71ce7b8508c30773dc6391b2526990e0a131c5388995e15e7b8578f712b0a141c871132a6638868c71dd0f04f04394257a7e077434b08888e61ce718154a131c9f15724e21a7b8e30e339c889de6d84089d1a211f20457921222ac8879112724c4208d119c5245cd31222484689261271211cc812624452d04388f0ee24c810873440e64495e1a24e8a214e14e6589309333443c9c8c521a578f2186104579326784d8cb0b2a92275111112b41ed210cf0af24c4e8ad13607b3dc338e327d610cf04ba62282329961363d9220a715a26c4ba42504890c509f34c31c4389319c46c1ece7096618638e3176568394930db44457996508698c0a260ef504698af0e712d31c5792626e1dea0b4233c410af04f1ccdb1811552eaa4a22244991a5b3))))))
(br 98
(k 9 19 0x24e4842424d826d475041ecac849d23165174710ce07a19c5127c1167188f24caf06936c09e658578e209e04b1c4411b64582d8a212312645853484ab0af0aa0932ac4fa821c422c310a2518338db22e48c4986d8434771265198627c24619a498e25240c7104365131462266692618423d23292a083347136cab0a31b648ca703998e25c6d8668668db09344cc72ac44c35ccd22c46c0c4ab09b19ca309595631c7189b27c34c8d8a355418e25e698e625c6d83994659a224c8a88991e451c184d90d948c0ce309560c2438558e20f238c538ab24c4844991207190d156578889552ec518e24842c85127c1463c9b607334c34c670ab0ce5184f9660c234ca7264951921861c612a618c75bc898a63395e29c6b89b16f1c623cc30c34a54713b0e319d110af0e630c53a460e30ce44430d232bc30ca721c11119ca72640ce0a62363395e0ce638ef4441ae888c728c15e4389548cab09293d23c4d88707b0772ec3bc6595e26d6f3246d811e51869a0e11e6b89730c7188395604f2acc70278f210727a698e6434728ab0791ae4ec41c918e66386392e539260730ef0db1de4786ba1e6194610e11e43c4b8ef1ae1de399866989f06719224c29cdb1ae0e64f84a82786136c4f91e5d86189712327c439c603493205b0ce3493e1cca713621cc750c09f23cbb02b93e5789304ba522528685d91e6186491b17612cab0d31562ec5386131c25c34c5589b31c9945ca1)
(br 170
(br 86
(k 8 12 0xd707b9c645c779662d648c889967191a9190b226334408a09112465198e0f67b8a09b29193b2cc2cc9314e7783da162a64ac11e6391f42cd713732cc908f8518cd48c3351b31c11e31ca31ee6484e4c712e4ccb304098e102518cd32ce70810d938c21cc72ec1667788988599a6b8e32641c620e3984987311eb795e21654c810af0e738d1b09d90b4f49c821c89a464e451d3d38cc70930af2e2719160aa24c4097613139c538779761766390b334c3)
(br 93
(k 8 17 0x46c9527a10f254db09b20426c579262222449f0af13e448868af12e23c4b498923244e30d226c38c9106723c3993e20e8d86d92611127cc709f1ae24c81048a862224f89309e926339ce1ce4848993d45c21e9584ed8f45c35c71a3e9d91310731c858d704ed074b449a1e1268bb0612569cb4a4247c99a9a2d24f96521aa389e91f13d4cc7182051f28e18e8ba4221e6d89623e23e90917090a86498db39c28c8984c54d36c8b92146c2549084a9ce919865080aa509b61466c8509260a138c248c711e4f91a10e1462bc7798623e468409b609536c36ca71264484781dc8111e4a93e6687784b4ef0911ee57828c9115e16a1a10624cc70920be0ce778af1cc0a70f62448ba0e5090b19636c344509ee478958a39b648c48c6d90d41c0e67794f28e8d81267791e8b90b0c747c4844ed1f256434f711b0531cc1ecc739c8d091204c9)
(k 9 19 0x13d09eaba4e4358f71b43088d83098e27a0c34f4c7222ae863a723c827a699864447309098e14330cdb25c23c9110b24613e1ce13351c9327a13c7790712e35c35d2b24d1f12315d12ea394e11e43c8fa1650846c86942489865184f46388d92a36c889a66886d823e1b68d8d728c4b8e3284c332c1e4468a493222490824c6c8539326188928ccd01028691b47c47c838d723ca313b21613b30c28c46a162166d91b1025398e6486d821a9c897244c311a1b62de0e66c8972726192a1ee27c51c96839d235bc46c2364ac909c6b7ad636cc30d345ca116f0919311074b48d9c61c68f8739ee2de6c94263848811a32d6f23c1c468a1a12236d1b13c14e488c31264b89c98e1cc46c1cc519b24e49e9330a347c4f5171173dc36c88922509920e75bc6d89185125412a479261128b8a0932071254908db56423e2087ba826499a57836cd1063a1614e778e7057a820c2908b7aa2344f73243bc9989c95e082398d113e057a82648618e71b647ade04b99236c571461ce3dc8f54c3246da360969b2b88db1a224d0d1c6488689021b227a6d92a10234c47ca30d31cea58a0a264c847d1714b4b454d3926223e43c56d170c724c6da7616b1263253b1b62d6216648879b621e49aa61928bb2a0d742c2768f98e216538638e738d1110f21638c8b87187192a8f8ca9ee91871861a1645c2049f1ce3246d8278d924d4d284b3)))
(br 114
(k 9 17 0x1410b31c441c8887164492828c4115ea484e4af12e08f1ae6d83395606123c932ec13e2ac4ba6e23e7196613619c9e95638c87071ade4e4af0af12653814c932ecc72841231ce36c4f98e10e31c7199623ca11e40af0af29c5198e09e1ae6d89f15e5d94233c8d012c42cab35c27c2ac6d9ae5d86390e508c320424620436c1c69c92148c4089305f15e5398e2262ac23cdb0c724c204e72eca12240c213c938cf12e558658c32bc19e9b8a10a12ac478e32cc9102ac5189732c48c6d95e20423c718ab0690c2a68812eca114130c9506724e22c24e6d95e21c51839c6b83c99e29c35c9711c17cab0e71b625caf0af12e4f84f8af48c47ca330c44c48cdb0f214e28424cb325c4ec9491f59439c4f86912330c1acaf10e2846d8ab49cc70d710230c284db06923c6789f2ec9d057ac229a6383896149428c2bc518a710b30c8f17946c9109395e0a66185043091e5d85d9464e833c2cc412448395617640831c6d9762cc5386d95e15e13613c579762cce7284c9)
(br 146
(br 86
(k 8 16 0xe642c5d89d204b884ed613242ec9ba5e051986b5a521ee4dc9491b0c338c21c6198ea3850854d69204978c4a161765e5470995c45a49c9929689c8688770e720e3dca31c6ae87bac24b523049c8130cc328e26c204e3196226b590b0e66384d9b22bc3bc6789d98e147584d91ce32c31d0b32426c31c6b8cf0d92ac7399232c970d114230c0b64e8e7204274ab2ec41c54ce31ce52c39d2f0ab0a123431cb31a27ba46b7842c8993e28e738b8a4632c31cb31a21425d82526b9021762be638a31ae27273a8e2a628d2330c2846892132543)
(k 9 16 0x34c2e6618cf26e1ee8691b11e578ac95628615e33c86ab22864f8ac9232acbb05d83148430846ce712f286564bb2164884d8779222bcd10710d71a5613240b1ab22bc1deac8ac99e5d81deb1ab25d4ab34415e68aca5e42bc564ab524989226c819e7b87795629c638489492860ab2be48c912caac976689022ed5f3dc578d727c4081ecbb19635cc90ab1132d253c9f31c3dc6b8c710212255966246176648cb18e7384392318e27a4789705d20e51cd910242c1ac39c524d72b62e8484e73249197661851d071471a631c7b93e18e8584ac810812ecab0ab48c28e868c709b42ca99b620e20e53848d0731c6b8ef3252d0d31862466c82566194e32ca30d93242cc42cc331c2426b84f468a3e24e478ef30c36c8d1652f2648b286dad24f976a184ac2056b1765585d0af1ce34c63a4624639c2ec811de2166b98609e9ce3bcc311b21d470398c71749188127c3bc7384f4e72ec558d70ab47c30c7794e42cc919ca10d7089a7236c44c859ae28e36c8d95e26c28c838ef27a44c858256a189727a539b66187b8d727a2046d88592331cb3284524912e24c85084844899257825e5590b324d7071165324d10db19e15e6894e12213234433cd915e2847304899e308ac9211a236d2712e59821d6f0284ab35d270439564b85249b29c564af31c0f20f26b88725c41c438438910672053d0859aea59211cc11e538af2966d8839461562b614655ac64ac28c7799239c564690811926b8508718e756c29c690a325a6ba8e1ae1429686936d2714b1ce9198615947c2be488d2902a482c8910c22056507b2bc2046d8e21a430ca111f1921dc578690c92846706488119ce70ef08f1de6d83493e1427389e9653254304ed0758c979592861b699a46073a4e2b24087128c908f71421869188708110e23cdb0a13252d2ec9d))
(br 186
(br 86
(k 8 14 0x68855850a7a2826c9920c92364b9961ee13b324498e31ce5984dade5ac969c612e498498e66792312332caf0e719e0e6498918732822469389338cc31131ce08f14ccf0d72ac33d1b0c91420e22a89391b1e4c305338c11b24c9696b47ca088fa46659461a14f446c970b58c950d211134bc9186b88592e9892d059a4623e618e312332c4b844c9751d6f089889a166489da3e2be25e9089ea5a52442c6ba6213b33c718d7504810a19ee38d231cc29c47d1323623e26296a162b61a4e30909c691a4e638a89610b08e719640ade143205490c894945c3bc44c6191b45ccf0c31cea1a8213e0ab1ce408cf246b7a6208123c2569791f11333c739562262a28f885a8248d531311ce33d1b24ccd)
(k 9 23 0x44c27c51cdb0c714611b34c39c89a6648c9092d41c24c63a3e2967789724e518e351c23e53a5624e4f9860c724c30ca735c46c31ca732ca113d18e6883bc739272540f2468991121328894e66846cdb07112d27a5084f451942539862424699222619a28c5349693d113504c72644886692a2c628c13d31d132564ccd70c734c489421a61b2488c7095334d1041c7b99a958d70d127c41c9111206b9462c663a3e23c4f9426582847ba261ee12250a0e3bc2852b0638d92848114d434c92ac2664ac16cd10779a255864a3638c910c325646c918ab07398632cc922225648c8d9b6508a38d122414c8d0d313d30c679320db1c61c620e618db32ca10db0e311e4889e956688490c90db2847908f2342848902e98636c5255925423e509324b825e6489092b3dc4b4d913e1b23dcd70c347c719421b630c9512b2244ac31cd7264730869ee2ac3bcc323647c36c8f98e03392d2b2254c311a2654738c3246b99e9384aca49b209e91a888d11e452489047912a0888820869a9a8b8209263222a288847a7a4347126411a3889311b1e468a62222246389926695e0f74ac2acd708f1e44449f11a18e23c54cb78c74f45851b08f0a091e9e8a98e646c44c8daf24888da5607b93324495ae25850d1026487b8cd11e0d352c938db14b2a24f48f9313dc91344226498434934b446c89a822044cd110a09a64452b14125a9193210d2a6584a49ee2926384bc9329253445d2d19248cd90f70c92bd3d0ada5e25e9992329c46c1966b98e4ac68a3e12b30c519231a631ce3284b3))
(br 178
(br 93
(k 8 16 0xa991e1b654cd10a710723e689561ee344504a30c936d0d0ab24627ca19c62f28d9222be2b6b38639391ae898b5a2ed087a16112d4730c489110d711e31c9311139c31cc94f42449f0931812c22449c9922864f9ee0a61860e6418614b40be3989f24c0d425c35c730f48f14f13323c67c6113ea184f48991e1ee49ce321a46ca4893156489b65084081ecd121c508710439c633c8f0e318e41c4ccd70d71ad130499a2324969410e203f184910d7204f708312e1dc2bc6b8f61ae679430af19c29c9f12d21e1228d92325235c8f36c35c1f8e704994216c20c2d81f8e640814c772450f04b4810e24199e0a214e5089123c4f9464e8cd)
(k 9 15 0x28449c8889b27c6788911114638c7b8524a11ae6d89b2646888f99a0a136c8591b3240b6488c91322041846492e23e31cd1048c94893a5a6d8b095b23e36cd72726388728413b4f48591b20e36ca134c668738364a121621a2769e92b29c4f831ca147c678a611e23e33c5305326c5093a1ce19e48d070a121693883a264ac1222850747d5b11315f4ac54c95a1e27a39c83a5a0a112687a521422751f35ca330c0ce21c9d22628c4e93e4f49c86d88135c4483dd1f1ae09f13d13284c70a118e698698c73442644e99e20e0899ae8f8738d728c35c738f72440be63a7e1ee4789f284cb048a1612283847c912c225cf7023ca32848112b23e226678899b61427b93a6486b86b8e223c8692b334ab11325636c08e6682d8e24d8a708899a3dc6d91e1132a612323e9c94938cd1236434911130974344f447cd11134356f0db54c8d99221a46c30c8f132584888cd1e433c6387388f91313667a2228261861823cc3644911270db23cd112b0d133c618d725c49c49cd10db30c71274066a26a093219638cd122424e604718939ee9691111125aa6832493a5a0671b6939869e8a39111924b9491070e312331c94871a3e338db1ce3dd3909f0898f731cdb1ce13944c38d3d1b66189c92b2ac2acd70e344436c7b9612724b4c95bc32c444ab14730d17284af))
(k 8 14 0x2649187b9b612f36421a38849849a224c95e27c2bca315127a5399a0731028895a0b4ac696ac26da62262888888a19b650a9a1ce1ce444b0a9aad8b08b8a5a5b42e69886dac2a6aa6122ac83089d081335211811b2246535115441112ac6c8919ceb692d21aa088889311139cac8488a1942142739b622266a7a5d844457cb4a9a5d86d8cd4f4d10a11a60a3284a11ce35d6b50c274510a145c45ca191f2a26caa24c4365411330774c54d1a45085091e1ae21c9d4f44c483a360e75048f931142868579c64982b4811b21c84e8a99ae27c7393a434931b213a85827c8138c5a4394b4262898b0a4e29a0e643d3d10f4b53314e1274f449d2d38c2ec9eaa225a859b60e327a43440a5a33438cd91a2ac8968738bb21647d6d2b254439d3148cc3))))))))
(br 98
(br 178
(br 80
(k 9 18 0x5909496e1962dc871261e81e8771166189493e07a27c9d82a14b21c3c89ca263dc0a94956110760423c584874e421ed0a926d813c6390e514b707bac26049ca2e2561b69ca220871e4c0a5226827c9ea2e4ec2bc6998604787b29c5b87e6d83c8b727a948da04a4c36046926405a96e438c088b96e8989c93d4447b85b84398e2d44188b09d2ec9d849d614a41eca936c18636822c6d51c3583d96a4f82b84f264690b41a46b86384f91e46cdb3dc6d8a306d8e68586d96e1161cce30a2a164d85b9ae4c87b0710d742c29c2928596a1ae5193210b1ae4c8ce61847c3107a2d49309ea1652c41c4984990735c0ecb736c13c3985bac616e6b9321461b6a188fa96c084b86b27d29029d0f26416c1dc7327c60434c4f9268583494517c28a29d0723e2164798618657a7604c9ae9e8d313944c31c4c89f3dd170a31ae22e22e4f9a62c26386d8929aed88e30d31b635c9486da361a635cc703d15e4a48f8a938c22e6b86ba52c8b3616a8888d96f0e61169589f32c28e57854c692d46c843cdb1ae5489c92b11f43c6160461c8d8c728a09e2bc9489f38c2a4d725c8717416e274258b0a4607a4981b53d292888d21c4ab12513d21c3686d93d12521d611614ecc091103dd2b43c6ba8a20e3dc1b62e91e9c86d8515131ee3692513d4e42bc712acc9)
(br 136
(k 7 14 0x27c32427d412fc19428d392ac1149c96e4c959139554264615335445ca261462753d08d8bf1a643c13a2c96e4c8559c61566b838c992e4265174ac2e4618ab21e14b04ba7a6b9328580b25b88b08b2e455849c9d28c9938c64a3e02e86544c9c9490bf0db5252b264b5)
(k 9 17 0x47c1c651a7223e5593209928c19a9c9562bd2b09943413a558bb514aa82e89d49438c38c9da3e45c24d2b173494494db14718e30a28e265253dc6589c9b69187192512548d5d12321e45c35d2b51454d550bf13b36c52c7192b24d292a424e3686917210b24c931b633d4714721c33c92a360d724c9d0871262ac970af13d32c4f49308792695857a4a2284ed270f748c48d0f22e24a38d1b0870971c65589f4ac8b2a40ca4f8af0a217612b35ca911b2bc2bc871741b6348650690f49c9564485d83696e19e27a1dcc913b30c36cb72741a63489e93a4e4ab09d0ee5c80fc29d3b0f66491708b88ba7e6595610f36c5591b21c1924e53b28a67952308b55841462ad2521e2664ac8d95245c4eb020c38e2514891722742662fca390f1134e47b8e209ca1e498bf0c221e3b8d94ac24ca28838c28d80ee6d8e20e2878f748c28c558f716e48c0bf4a4d719e3889c9c68f9323241c63dd1f24612b5249d0b528a12b524991e40e60ba518cd26435c838bb2752909f04f9c64e8879290f4274d70af28a2e91228aa20959134eca49b6256919561741844ac772fc174184bf36404122e838ee524b511329e35c4788d88996a6782d48b0e25f848d4728c1cc9d24c27443435c31ce324c46c859b22e8690c25b93224e35c0671a4b515e0a395e5a8a21e833cb51940d208b1a4ab15e1e8e210e24c388cf15615e4f8da06b85b074510349b61442d0724e82ac9d0ba1565185599e0da1ae2e96e309120ee648584684612529e865821cd71ee28a562c23dc30a1a15633c57a261121886d8f719e44c4cb5219e1489e90d127236898996441564b83d8730ee348958af21c1b68d9232164ac8b88b9ae49833c931943946b92b26418e2e8bf15e33c8910412b3dcab0f732c91851d2b38c24e7b9b62520ee93849a5648d0b0c719e4351b0bf0d224c24cd70ab27a578a399e49c33d1b44c712a541)))
(br 190
(br 80
(k 8 17 0x19cb50af14944487021d392d5171261b63c89c87909c96a6da521060db12c9f22e548638e610e3396e0ce5585a89f3dc478514c711e7285a8558e630cd306396e3c83383395623c8b0db16f0558ce89abe1ac8b844a5e1567b893a525d8aa1521262bd290db0db4a47b93e30c0e548c49a2616e7b8479b65584f8f71292dc61a2e368938db0438ab584b48438a936d2512b4443dd1705dac2605290e55144a455a624e831d0b25641c898f716e0ce6189b9390ef46c27c9c89b8a798e46d474945849ca464bc27d11139292a290e24649852c1de549b64bc4b2d21b6938439462d20964f9260db49c4992f0d9514584a32d25ba522521ee44c88869a5e4f88698613ea2a2e2e8349393020874941ae858ef1eeafac224a24a43aaa256a2823ca29ee5744e55545c8899218e4e49191725e1373bc7b9175243bd69139514525111394a499)
(k 9 19 0x2896e1ec094a6667ae632ca481b69891319a11ea5a1e15e958e51449c92612f5248715104b8a89463898124c394435712aa6c89792322e12b1cc5910e5a8cd0e2498349b2a088d92f0b50db1854152408b12b54418541164b70e2097a1e4e53710f4acb3030966a48a496a8889185a8a21390b31e4930c3156644d91c446c95a926041b6308b30930e60932563b8498e621c412d4524d90d71b21b220861051524a350456c8986ba56282b78899414cc11b4bc91a6e13e3bc5aa26a889b8699de31c518db1c6a4a22328444e0aa2222c88611331c61b646c9b8e35454901cd49063ac621c930c7444b5059191126554412dc30a821b2388ba4c8348155612ac1a4af06685d0e52d457aa22922a8a20b726c5188b9392a2558991842ec4f80e245897126558a305a0e45502ec2ad49154ab8a232cb515e1560d25b8da0d92dc3649715e0a24f8309322ea82448c90770932220770933944bd1154465264292a8925184264712621b4b9067a0e5c44cc3bd2b04ba5697a8228235d1711b1b687863a4616638c19448c6d2ac2ac9f06ba824c89497111721625e8d9235041aeb89294ac9355c1142882acd72363bc678439c6388718410e31c46d027ce31c45d2bc48c16614b35cdb1c61ae959235cc930e327d3106792926e495610db50443c6d9234c423c4ac932364943d99227220e94847a6e48c28257a560d29286b8f74c4449561411b42626d8a31c48b93e659521b652c18457a4a36403ca8a95913113364579591c42bd255c417634a920e323648caf0893641ac7114f2ae6d86b84bc512bd2b093112a48d68c215e36445d494dc07322435cd91762886144d4119d0a325e6046d849a922925d8a4a962886d86b8cf5246108d9131c648c7305152cd954436c0f24983c95e0f72bc6d95213e6c8a21853112f2561c623638c95932a4871a8212f54467a261332643bc4caa26d9590b909f1a5314449d))
(br 46
(br 80
(k 9 16 0xc91492649893927aa985d4990875a54725ea38c321ca3a2636c21ce31251492651b1455ac2645b8979263246d8419c6a984f56b2a685b0616160d2342c9591319608f21cc30c31ec91821d4926214321d250971522ed4510f4f4db04ac918e646c872dc11e4dd3d30a24a4bd451614e4c91450db146a49392655f09eb7a6345845a5456945a46da4a13e10e6db0a0db4958108d8ef58427c54a8a1ee98aea2c21b63dd4521a0db585253024e4c94ec296b689ca8a5d448c9b91b584c0a2e24a1b64384ad25242b0857c978db19243a7a2364dd3107baea2eaa492109f494b48438c34f53b12b0e314e1de61a924c83bd4945dad12f0b521c2764791b0af38cc3051a7a2ecaa93932427a21c9c992af8b695513921c9f036c6b8e30b41ea924c8b693d1a68ba2214e1de4393d087b42a285d88735c07a8786b9762d45392617628e55c978b0b0a494614538bb51420e5dad22586da4e4f86b89e9a636c5a85ab024c845d3d30a1769099121a27a989392c26045bd252dd29)
(k 9 20 0x17e1291ae4f8930d733d210af1442244444495e6c8518c21123481270f42ec49c8b5849f1a41cc4b8a889f0da5792a28c7106129c11626e25650467a4226e504b090e4a455539604a885109713630912051224908b2061224692dc5a8518a492104989496e33d3114b24e908625a8f21ca4a45a88386c97e0ee554644412da5a8b494511327aba981157554b750419a2d49310d1dc334518b5144256a4839a3ea8ae217e06729c43aa211b30c46ca7524448c09412dc6106388d9de38d490ef0ef525410a31912d451da512323623c6b8e36a555051aaac684e4b561446c164a497eb689b8e318e9e834cc71b621c36c8f21610625d1b29d1111108f90d5c4949410ef0cd2fd1109f4ec4a4d928c712646481a41ec8b08b27a658a306926c4b99213b1a4871ad09327a33cc2a521ec11634992099a2638c65a8a48c958b6a522728f86490b19e36d255c4710cf60435c778e64ec4787711218e1b66b8e2604930a30f72ec870c70db2526baae1ec23c3b9920f627e4999610e57a821b6252226394388348ce678ef11312f1294ac899b642cd7067aea5553b24d3107711612611735c5c51f0f74ec47c7315e4581348b21c1cc57852034916b886b264710478da2645105b2249f024cc09ae1ec9d8499766d8268e307722413461c895849b8288da2829493e079584c9484a9))
(br 202
(br 34
(k 9 18 0xf20f23892648c38d111b61c65b8438951561762c2648584bb12a558cf0cf03d91e5d91634807335c2ac678c719c694c41ec410734844f49510f19e0e35749ea523c8778bb0cf41c2524f4ef04b8e6839b613b1ccab923106638959c628228283890aae4acd71c4930931213241ec4f4931c4918e310f21c0c43253d126b093114124aac9231c44ad2105053d24c918a22464f49512b1ae36956579520728834843490d1e40b08d22a43d89355424c3dada3ca6219ea09112d424c12b24c712ac3097212127a6482bc438a23c83d8ee2620f63c8d21723242c292a7604b1a53d13147c4f448d1f276a8864a823084a45b5312821529e8a2498d903d8c20733245a959262348b94449d0ceaba5b4a192b0611914a4188d904b0b924c23e49a5238aa22aa9298112310d05a8b21ae21a83897a26389235cc931916044349e9551ca9d8d95042de55d912962de0e2c8aaa664c09712d21720d721e172b68b2554730622d49188d8e30e328c0f4b91c55144499)
(k 9 16 0x1b6156364176288b72d4891412622ac1c44793e22c3d822c5514127c57912348538c936c5583493e15651823ccf324618a74ec2a4484c92bc2a4b923e4446d0ab13e21c0db22c7b0b0a8a252b491e0c2438d22625a855420cb51a622c5d93d1a4518aa2220f7146b093d3242589892936c3d8e20aa98e5b8b5224a109d9522bc8889e821d110a31dc20c4391f15c4f469184289921166c8349450308733253d2841a42a45114128a11e90825a7a6485b8692846d0548a23645086b89f282349122464446184f8ab222348349b63893a1120d26045447114128ab893a1411c49ea222849902089d2a488827c8315224c08687a2693e458a09923881cc691922a85909d2e416e2ac1dc1dc6d8cf3247b0692a49d0e23084187b2d40ef1ec2ac5707b2dc6113e24c0aa41c8b1312224a46706720c0ab1548b106298419172dc4ec948f60af1ec410418639162a8f715e9e8d25081c54128a4f40595b5412d499030c490538d71247b0c214424c6716e3482da0eea2956349520e21071b69d83886b8a2498d95045453d14208b544a095505128c5aa224c81247b0c22a43925415))
(k 9 22 0xa105d8ab0772d42ac449161424f8d236455172124288c90156478e52846914625c484c91723084585588718e508a312e2e4648e2141144a90484cb262545b50692845c92504f9420f71a48312e1b64589894714450450ca1324052a090e0c9504508e22e420c4f912ba864a7a36888844a82494948baaa24c843830887092144c908b0a1324690510db2843685094f184e51512641842846906112b14c978508d26482a46d27c1845483390e364508692ac172308a11ec09f2bc511411a489083072a46444690a136c6188899e38822438aa20e2a0932b693a15352c9d834ae20f667aba25424d6d091aba388b917119e3c9554c428e28e18eaa9232a43c90d5c44ea4a2460934c4b683dc71494c2869a4652c1464ca1ab89554e45c54908683343ca1a9c898a4a554a4ae2c8825649824c69093085a7a34af25c412b43cdb5b451c7b4c44ac872a45c89d0a3264b4a521de156928c721aac80f6948cf0a5926559522dc5cb021a922615d1dc46c9192b24d0d14931a9e86c4db0410974ac9194924c4ac611291c425249b02b68c689c8e55753b15d3643645aaaa4c8678679b60e512f4f55d33a13d44c9191b0bb26220e38a52b692633a9d84a467ada5784caaa5480e2ae9552a4c950430c24c9d88392b19636cac94127a48cab0712bc32ca099e548b70793242ac4e9552e45a8954843243bcb905ca92146aa85995550442c4ed2b16d45c2e5552669e9322d40495549913a5b49544445)))))
(br 114
(br 70
(k 9 16 0xa30af0e347c7397e1c66d87396622448c6d8e31021294c4409ae282439760912822688143d3153cb08a7af217e2e88fa723087195e11e2fd29087224cf089264224c70e30d32dc6c86d8b70d911322e2695e2367389b05195644c6d9451026b97610b1c6ab855c6136419cbb1461769c86c9a60c20c25d8578a31564486c932278518db29cc72844bc46cbf1562664ac409ae25e858b30558bb1266b8bf2dc2ac5d8b738c4ec2ed2320e242448a713b13271844a2624e25d0b31c24c28e9483ca62504710b09129083916e17626c8103c96e5444848910453c4988109a4899e568578a30af1b624e5598e25c548a790b1b627cb70c716e6b86d8d71c62428391f2924c44f9761662c252cb71490c25f8678bf2a41c44092e2621c4738a12ed450a30e341c42cd72561491ce8389f2ec27c55a261762428995e12b35c5d9662921b66b85b91e44c5999ebe82ace316e17e7387190b36c26c578a1121184c705793b36c53cd713621cbb0911122424099e9293a12226c28c282349761b24da0e2362ecbf21e0af13327417e348872ed132864ac0d25da0e24a53867a166d828d230a736c4ccb30a120e444495212a25d8598484692ed1f39cc9)
(br 46
(k 8 18 0xb70499ae98822c4388205b9c624c4d8bb4c4611a419e1ce4397e08f36c7397625217617e719161c65793e2de2bc931c428c478a906129c08310449a82184b726428c5782fce308b0f629c499965492213d2a49b91b0711327185f9224a81c63484990e11eb08d716c9191f1ce107584710cf1b635d312eca918e2446189520419620e1b6438c091f35c73976244a90912525449095e31c891310932ca242538e31e4bc95106da3623c618e311f2fc6984b8929491064c5790989c6a882691e292b299e48814e988f29489511111f1061dc43aa2244949320d20a68e330d3125221d51204b50244a914e22c29c83033d652a47146c2480c2889221b45d86c85d952152678e24782a4b099e3647918e1960e726ccf09125c6389f1862dc2a4a32a236414332d61242544a7204c9)
(br 166
(k 9 19 0x2e44510e27c712a40934c4cb08b33c6909486385490e23d7b2ec65a7a254652044f4186409722cc4d0498ca3c80a335c9f0a32ac548691945791211f13e13c810822a8204cb1512e4911b2071364a48891812e42293232432c15e348349769e8d91325082e48b11b2dc41ca316610f36c2cc5b99e0b74842ad81090b025c83c966638878c719e36c8b1845782e4d71b61661c44099e54844d6519e42c43c978b320e6d88791323e484d712120e46c9b91f38c1a42646527c1b65b88d98e2cc578d70872e54f0af224970db1311312bcc318e2e427cb096e5646485b88fa6240898a920c74f4978738af36c23c870b72554113119250844c6d95e2625b8a19662c24f8638b353d1104ed3d5ec31c8915727c44d5b29e50c98867a0e1668f88f94339d2149c5042252117313b121224979ce9e844a921272249d92f44c20e909271730a14ed3d2521414f52f1075257b06d91e22430d5f50c9882243247b18661c40b4e8f84442508128c438db0cca825a53d59436c242838db1ae47c871ce2554f057c89484889310e31ce3888127cbb27419622289a1647c23e46c25533094a3e46c53d3332ce70c745c46c9092f41c8981e52936c47d0b24c1b6639271ce4e87388ba261968f85b8e709536c50a0e5d8448208909122451f111242d494f03ca424451308f922bc84451358423e88a9213a204488418d2988b38a8a4247c4188f2f28399e13324e36c52d3b2728390b26e02193a90a3e0a5a3e4e8c3aa29889c93b11f4cc47d3124e4dd1314326e47d2938cb5)
(br 190
(k 9 17 0x19e94996878678d934c8d923166a896ea5899ab24bc5c8c914b0b52845c9a61424bc4d8b3089564c712922231ca30910ad21cac99685846ca30cf32c9989395624e33cb339c2bc658d31171b64bc9335c36c8912929caa945292878979761961965b88792f0872dcdb0a91512b44bc6d93a2be909ae85a5614f11117946ccf13e242918b39212bd3738c1425c5231270b34853325238c958a38db14733c918d30b719e7186da528d8584810813023b8569b22ae908b88cb1b248830a9210236c6494285a4a0a91844c86d16a16119425c24c652b29086d1320da38ca12240da9c850a9216aa0aca1ae2461729096a32551033c65aa290939292504ad0651426c82ec8932212b0e2578908e355c6cac259421c648692842854912112135d5115151459c1acd72422ce38c870bb1b64785d8d728d41275070a105aaca9c8cf0284ad16a9c9123644bc4ccd728a1265c9391922225aaa22965445d93a0c336441ccb0d935c978558c91325084489d27c1c44099e0cf3644e95e9285e44ac9b93f2662ec444cf5849d032d5915e5a8b915a284890a115aaa867867a6e4fc2ec5689d35d5148513)
(br 178
(k 9 15 0xdb22e43c2568d933246718a585b8bf1766d8e32b2a294b1462fd1b14152436d2b0bf1b6938a092717691895aa2838b09230bb4cc958678d75445155924e8985185c95152c38c9197e44d1f1510a352c4086b8a30d752cc8a56948d09330c94ac0516452724443c41c858d749c89ac21b6286738e30cf42d4105585bac2938a08b0986998910e7285170db22e42ca08e74a421648a3e9e82dd3d10213d2046048908114248d6f2e447c5b8e70b915650a9612629c790c71720872265c92e60442c698e315130c67a964c93d1c6508cf2b24449494111293852d5114233c910cf0cf1362e54b13d47c71a9650c25d130499ae95986252638388a129264488855a8293821ca0a7a44c610258e2244919410c22829397e4e8a293d10b5043887909d204156348af28439cb9324192638638c92bd391b40d2508e32c211f225511220498a2c88448a5922a883c89593a13a4ca220d250a92093a9223634849c9d16491504164889020408bf47d5103c902a19414a4b5)
(k 9 18 0xe30d313e9d8af13d39c14e4885e45c9229e992028adaa89790f25a84a48127a184348711921922d4309222a8d906d05ba7a27a4094e2ec276368ab38c2a9422a4034a62bc898aa2488678d9176388b08f22ba1c5290711254a4810990539c62ecc304ca8e122408245311a4cf0659025583c838d692f23496e9e95a1474dc9592f1371ce4ac50d071b2a08a10ab2865c450ac21b623e48c4f88899e718ab4c436488ab216d54439d992f210e5082045085111cab0711221e4d916d16d284bc8bca623484c8b72b236c50b229e84f4696149d0408948949962525d9790349769e81ece723e5f8b92a4504c893d1566c8ca2520994a55d0e7089902679410cf42c204bb0812d21a5214f4444989b2568c892110b10b256a08a0a7a47c4454914148d6d042d594852528a4e8a096a22838d51117284154b50919422a5792523640d2949110710bb1a4284b73644445daa20e22ba949025681863495a16a3c8610c31c44089aad93121647c4ac989234442aca10a15844c4d90a993b12720e4fac2928b097956439d290958e32c288aa20578a158525252545850792621c43484589736450a8a4e850864af22c25e4205512e4948950409450c24a8b92524c85d9792a461a8a28abc8a110b117515613220e24dcb0a2215eb6891a0e2169b8e26a427d615043245484f902ac92911b16d24236ce316d43c44cd74c49d1291512445509d033c8113a8881c661a224caa20d26c8678678ab0e327d130bf48c8d8574cf43c2043652339d3101cac2186645554944c41c55d15d205292b442c102908254512740d24e90b5056d2f22a2269292d4150b09590692b254448cb9262b68679592d258479081161185451310b2544a08b96449d0e21912749909484d0c717624c719b213225ccf1c44e81c4b91b4348812b42043c8268c217e1e41e4cf102949520814c4a09790718cf205512525a88a22595))))))
(br 146
(br 90
(k 9 17 0x7192208594233cb88d219e19e2e261b1a56438c85b42488b08e33425c479134408991210f4811732acb19390d11422054901e891565790b192b28e408a15844c9125c5ad048aaa2685a27429c3dc36d1b1a4284584cb186408274274db18640b0205d3025093214623eb189d33c2768f9560bac889589d144b885f8d319613e738438ac9532e261b222b2558c89321ee15654d9133c4092219e0af13b47c67840a0e44c9f27447c4e95613a6d84096e1133dc6584096e112698409b62ac8711f0891dc274810ab32c31ca158c13a2443993e2e25b8cf04e93e33c8111f2ad0b345650991570a153c48d430f725633d4b6041ee2e830ca116508f174cb205610db4e432c5109f26e988509655e41a5714a424446c7188933c408a48678c32445248906da92408ee264564102244695249d08913a13a52481122b28b287b8cf13412b14448a4e25c9d1325788594f1592924e4cf14b29e9193f32c25e488a3849c9127444ab22e2aa8a9aca28e48d810bb4849c93139c1762b4b893933c518e715e9487b8245872b65384f9764bc30c30c63054abe6d89f0f721c6902d13a594810a70550a3174812721ce3492f4a44a4992857d)
(br 50
(k 9 16 0x53986ac9711322fc32c9f2440c319e4e8ab3442b4b90d21c42d22e53d1b2408438f22644501c4cf1b6949591024f44e82444493e2629488109f32c33c44848c9f4a49e97611225a5d9b617e4c8ba5485d84c98e14733cb907b8cf274d109934c2ccdb0558db2745493d10209d6846853d2e44c8ee2f21224e85d95a34894a4638c0ce5598e244a915a28e10263972172204a39ae1712be2acb4949274d1048aba204b885d09d1a2ac93d33c2fc5c8c72651f17115a20412e989212e44c9ce468918678ab1b61721c8992742e5790cf0ab27451c488d730c0e4ad09115a4c9b219e5484e8bb1521326c8d21121523dc910812b49499626215a6c8890acae260430863a424e8234408914c49097273afa13a48c09948c26cc71ae17e6d8cf2a42ac4e9223882ac2ac4c8d72a45d9221220bf24417e489562a46b8c71449d644408d486b97631c61b02042cab32c6788597e548999392ec1445491230d6107718111f28e50c7b93d1766388f9ae408e71225c80bb36c87172276072718b89b6618618a21862eccf07190e5593a20409f174b89762fc13e2e9862ac9134565)
(br 42
(k 9 17 0x6189e91f2ac509a21123dcb708d85244349b8e32fa6c93e324364c30cb26cd12441ac10e9484f8873dc28c4b8c742c1e41e4d318628c28d27364b70f703f44c9e871204948b1a766d83b89f18c7389d89e8c661847d0b2dc27627cd9324bb2845d09709f15630c6b8639c612e67902112488a12e40ce1562164a4d312912b3dc859465b82dcf72cca113b1493dc8393e3025b89493b31c57c559ae2866d9420913451f1ce5d83b97e11f27c1ee3b855a3e4b87192218e738949420f72dc679a615628448c8f0f72761228f8a127c2cce72ecb906389b12e2444d0508e71365d84d99e3099246816481064ab25c4d10958d120c738690812ec6b890869324584b9081364142142b09aeb08d73025a46736c918d71424ac830b48425149f145244b884b87332417127c7312e1a2648915640d29e89d8890e21a55909139cc082b2b38b34eca18ac8890e22054527a4c52d13d284bb0b5950489762e404d34490b2a4c49ea3e181344408ee12273833855cd72dc648604b74ac4888f2842ec23ca11562446481ccd719227c288811165b8d208128ec69595248d08115706d96621c4b99e31c648c09723b828cb710e10263877986244584c92844c45b8a11462cc489b21a22445242f88f12b3bc4acdb284bb0bb29224436ca10bb4a4a2848ae273afa4e88385f9c63dc0e4619ce27c4c42ac4f879344176be8d21761a4c312c5f44c4e709e8d2274c317d27d4704b9422744588909d4846896e1721a4988448bb28448c9113d04d2dcd12341c46892913a1a410e26c710ab22cd91140778cf1c434ac26c89d324ad)
(br 34
(k 9 18 0x1cc28c4d8af33c4ecbb0671ae1ae6584090238c5787b31c20c27a4191e5b8da1021ec5f84796e5d85d81ecbb4ec3199206593623cf71c65584784b8870e208720455c690621c41a47b23c32c5d8af26c5d33c4c44085988716c4a4d70718cf4c45d95e469523641ccd100c5211a29e96506d4a420c6109ea42409720d72041cc339060b22fc870d2262344770d12425c88f068883152a382e54716e308a38a95c43484186112c1a41ccd1161184c90b08d1184349761661dc348949364086d8408d95844f52135c7b01a4689b617267a8e12136cc90691922e4c31020ee1b21dc57906558679661921923096e2c21b6988810810b7584b335d5702ec811662fc2046c96e14457ac20b09ae5b971276908418af12e2ce439a29593a04d8d25481ecc303d99e6485189b12e5586b90e192b88e219e135210caa7a364d10491642625491a16915234428c7b8a95853d0cb4a4810276b08e72929e9024e95a05682599e175290c2b893d1b227499)
(br 18
(k 9 20 0x1325c84f8892840cb36c678b71843c8559a22e217e31c1cc9398633c5d9a209f25635c512ac3d86d8bf1a45b93a32435c4e9321ee1a4264a70f72dc4485d8c327436cc9285651710721923895a15218e284618cf1460e22849f20c45887069942448448a919e35c6c85d821cb728421cc305d9b63889899e348288724e82889d2e448407b26c69584c906c8e25684485ca5233c288508c22a44e8d90a12b4995f40f621c0e322cbf07b26c710af1b6184890678bb22429c33c8921c4eccb0cf26c9ea4213e13e4d8459769895215e22c0ee6181ecbb20c6da761ae9482a44b10d49c3b93e2be5b83d9360cb0ec890af1a61966486c9864384485b9571a639c871863245d93b12727c5398e50818e4396e3242249f3440e618e3641ccd32dc21c858d930c302638c32bca10bf2a4991744842522acbb0610732dcd315e36c5d8b71841854723e4f4858a706d4a4c72841845d8e20b70a71a62ec2ecdb184a10d3176909121a6089184208a70e2639320bb1b62b4730c7176439a213b08718e538c21ae858184e70bb4eca319e2bcc90689211a6d4844aaa35cb90af05d85799e26859a5298898a7619e31c648c21791721c615a67a522526ba6202ed2914e5ba623093d1128f81746490e2ec32463a760c21a4ab04d35c2ec63a525095203484389a508796341c92107129228819e35c38b1ab08a1292988ac9a2036c731c44388f8a26886907b2a44cae21a21a4c92748d)
(k 9 15 0x639ce0cb184908b29025485c8812441ae5499e08103911f4f4ab15e489a20f71b65388b1465083d8578bf14268818cd909a142488a70a11e42361cca11c62ec8730c19e3d8244a721c3c99219218e36c2ec3994e26c4385d8d91463bcc3284810871361766b89e95e2fc6586d85d8f6050ac240a165c435c7790e6482784d90e1dc2048f14e1ec10e308e21024582fc7b1362bc5385390e4899e5480f721c611762524194226210623ca11e41ae30c484bb28451850850946439020a71e48b1365b8ba0d71762e44096947c2dca11ce0c92441cc678bb1cc408af0d714448819cbb2858d2a42ecd11342442e28fa52324a48e71721c81cc5d8b94c42a4910e232420e54929285790570b731c6488112218e2ec35cc92420e6408a9922548678b7176324d14f48d0b90c320421c778f71b62dd2b0b8a8a584d7091ae233c33c40ab2488288398c21a23c99213d102308712ece72562d26b8c91426b8c91421421cd692b2a58398b95241cc40b022c2564a48a11ce14264a4e1421ae3c8911921c4af0578e20e2488578e60e410c810408e62bc4389113420412c7119c204492ec15e2856108b5c4ac8c92a48d0c590d20441c610db0c928e6188f9560b2184bb344324324cf1ce4881856135c3dc204d71ce36ca13020732443c8611521c45bae2b28638bb16e0619221843939c39c35c5da421cea49021ce594c905d8a923435c339471765b8c31213245594206d122468710f211a398a92bc35c6486192219c3886b8e6344515f49d))))))
(br 90
(br 178
(k 9 16 0x18e49cdb1232165f8919861271ec48c992662045c52d25227e8d9ce13a4a49993e1561129485093a10e10e5b9761532524b926878a710f12742cbf1566d89d93317642c644ba96710e52d1728e69848c4c84ba164a493a7e7184389d05f93a2e4508a327c2e44ec2e50b22ea494124c17232c3490294821d2913a0d2409412dc1261dd512822044a4a113a4c8ab3dd2b048a2228c4a42052d28e2ec8d89490b4ec9c865a666784f93b15628c5fccb3dc2fc2fd0b30c21e518448a8902244508bf2ec17666a662724a5230651221565184397e102449961224e45084897e2ec2ec7730ce71910cf12b52448ca38b75c54b033d71524bf0b8a962aca3aa22a64ec4c8ab3dc5c47b8ab1025254d0b917e2e2a58814a43444894d08b285390a5aa212e68881172519c68f82ec558e348c1dc518448ab5451f0ab4ac36d2718329609133c6db0e56c559a208910e11e21c812c61024ea4608338c36c5f97633d1b027443ace9d89595e938719230cf2968d8c595648a822a645c5daa233ca39432824fc3353346c9c8718558bb36c67a4e09154c8d85d142204205a115329661c5595f54438d4747d4906d98e2842ec91282142204489910ab5058b055a9649ca092338c20461cd1099284488a0b4264455ade968264b910e2245087909d05d2844ed8715656d911791a41ee348b903494256c79584256c8850c4e97e448872c2a0825cbb0b6aa22246b561352284db0678bb174a31671b63c850c691562e4f70e72c232ccd2052941c59ca191f0cf29a21c478ab544348a903d2641c6174d115648815631c8913a3b87b9460c717e718f71464c82244e8ee2fc7b92215e15e4e8bb49c266c596733d410a9a9a24e638872842ec9389999e11e9c893067a4e4e91f44513)
(br 166
(br 78
(k 8 16 0x8391639c6d85c51b10644ccf09f28c33cf70b325e878ef10f28c8999e21e8388d9ce19e2bc739c62dc2dc8792f0cf5c4db0e722e286b085b9c621e8398639836c8117230c22521041cc343ca10891026892e2161ce242718a49b62be63a8e19e19e98856d7b2c263a1e19e38c5584f8a336cd10db13e13e19cc30671122cc5199e31d6349c0a647c20e4385f24c21c7709530c8109a19423e448114872044d9a21021c64a8d20812543288f91239c348a22425c8618638e31a4738db2840c6678289b619e40869244bb)
(br 148
(k 8 21 0x11249b024b42e84b8ab32c810890c420439161114268558921960e644820eb694324cc3065adaa08af16424c990438af14636c41c869560ce269122644f84081e8cd224592f228814ccd0b719e65a621610db21c6186da5a4085908711e28820c479269889919448433c126408cb2249711f2425589f0cb26c4c9311a44844bc43451d8124c47d2110f55c50d2d2042256111f4c4b90328b925a47c8109a043d810f45109a44832a8224234824c6521638c34a6254813eb09026a40db39c61a1e32c3dc6d90627c8f90b0b0a1e51c4f94f33d3116313e908699212247908792642c5d8e304f8bb073b0a34a0e1c68f94748434ca31074bc08961d0725e15e7193136ca1)
(k 9 18 0x11136c698b899e41c33c439a2488888d22e4b086515207b2ec85832d1309f1428787323642c43d1f24c938f71e471b1a2e41260d2678db634a90ca0a21b61b67b8a615e1ee7386885d33d5b1315c433d2f0c30d327c2627199e3488788791f20e498659ee25e5d8b899e0ce236658d21a223e888a3a624dc5d5e491134088976142498f71a46883c8678858f239824c4d8f28d8e36344d12a264251411410a134cb715633c07aaa8cf0972c212c2dd552ec33d4748433c911211211266d85b52133c484ab0268825b8269493442eca3af22aa242208d15843913921a196738a090d1cec096111b176236a090f36c32c9109303d2dc478db4842f25d85da3e434479392ac5110d14250c8f83d04b99e2dd470658cf20c590a18aa0e6869492421334844853b24e5043d11f1214b4a492721a5042adb5194bb0484b70f44b4484a10f736c8f88f1462aaaa0cb2dc1964b58133c50a1e4082aaa09062669c90f1424c91228e43434595098b2a2628989ba22434910c307221c9797209f16e98843c68b2a4987719628e869112041de4dd115841641a29890f6043c8912224a8b69322da51c5d90f27244834c4f90b43c3342045c93e2224c8791121a22e44497623e4882050d23e87a6623e1ee41d7326e0db46c8fa1e9d83c839c512244c88f92223e88a72c2827269865912268448ca13e888329a22e422647c47c898724bc930c351c44d112441642443511219481081254194996d551)))
(br 190
(br 148
(k 7 12 0x23c86ac22964bd5b151172a785ba562562cd210a3a1e2c67b95129e9888686da56ab84e8908f222419a22451172b093909d50408a144790ba9895e102126126348478f22584847910d2625048133c15143d372564487b9071514dc9c94128ccb0a38f253c27c878bb26c5c85685c9315444c58108921aa09022a2909ce27212712b27e51c5d9022a89389a0bb6945d11756d611314bca1)
(k 9 19 0x86845cc31b621c56ccf2444356113712717633c910718f2688af85d2854908899e2aa488b09551a539133113053a1a998e358c38d370979a26789902a8cf4343dc2365699e9b8ab926679462650d0db39c28d6706b32d6310726e4787b9371b629eb1aaaa0823ca3a8215b59ccf21c56c8d93f0a3a2e38d370a117628e43a4e1561ee43a561b64ac698bb4bd4912b12b19ea4955142859121122964892f24ebc873821c892beaa8bcab62aa51c5e53f5844fca08bb13e161225471471794fca0aaa8982dc558a11a44085093e9b84395f4ad210cf12f15b33c236174cf26e34922149174348f221e2e27b84f897922678658d219643ca91441c634873284655794c422e4885db4a6044ac59c810db2bc0e61a459144a4a8226e16695857a5e6880f222e409276954958430258481067a922ec91117345590638db1a4a1113296226a3959089504738959421420e72054141c33d374841ce42d49282888b98349421de8881cc791a2b88b78af222af81263c8b9122888af0911a44448133c24e0c349c670e6144498f2a48409569893a0c3484899391492161a64f8b718695855a6248c44c959494bc48424233ca7a82ab9391472ae958958a7a164fc9ca920cf51c8790b4c4334618d348c216a49074bc930c30871741749926248430c668f719e2e4510512242249d053a723dc7184ea621c66192111333c792bc2ac21c91099931244cf08934457cad89cab25c47915926248ca09026589190d2622664c45252f46c0bb20531484e70ab12b2e4172c296653c4dd610ad29e25e4896123c4dc3bd2b5242263bc4cc9b8aa19491137175790899762655544551))
(br 46
(k 8 14 0x9a4b4a914216d077a22baa922a64b44b49b89aaa9312444442c22eaa493904fa22aa8f2262a0842c33d3146c21c8f10b38c56537244312aa9392925089ac688113232216f4849c8cf09f4458522262436d9126eaa95319e488679892040e360488985312aa8cf26448dad0aa8f20e3554991392445548163442c42d1f08712227d2f04fa3e9888588fa369584b96f4857554413e13e20449cdb50c4dd510519429c873865ac22622a46909f06d97e39c678cb4c4790959b65086da72d28409510c7284995b529)
(k 9 17 0x949122a2ac85c90211256436a1a45091f225390db25638cb190b14724ebca920e3196448af504b923e2bc548791611a44c9a5142948256a49392a2448a8a52c2ada095a9224244aa21495454701e5510d290ac22a2ac8508915e41226783c94e8882ac7187196367495867ac244949505750892ea156a0848ab25c494a5a302256688912a248424541142143504bc97110b5252d0ac8cf282b68584cf2b2c29111a49d1290930d230240979242344a4939282b68256b6a925049d0811a29688a554584222aa8ad0cf262488d1544508990ad9c6504b085696d2aaa88508d629c2aa888724080775644d2aa544515e42a41eca11312444c8a095a34834868ada0794c4d49850a1584a88b6ab2408968d11022889906d8790d126eac834a62969412a24893a2664fc9d89d955504554911431432aaa093b23e5d8b69552b45d4b088f8af282aaa560e75b4a0a52102246d48438b1956488b713216e95843aaa969122c2274b682056d5441228f8814440f615e4e92213a5d46909d2053109d2a2ac82c8b915228434a4228217629c958830d219a28c909722b44eada1862dca1069265290988d21371ecac8358db0830e49d0d213a1592757913491132262408176b6a4294a5a0a854caba62504bc95907391f0f2a89311510a19769086913213623c418591e52901e5216745c8991211a46893ab680cf14b5c5311e45d868ab21a45b4989022644ac5da824e8a0a525e52d030c6892aa88b90b0849aa2268f22a44c8548d25e55511595)))))
(br 74
(br 202
(br 166
(k 8 17 0x8596e09310f3dca888d9125b84093e126888779b2668910b31a625e6d85849b845a16668859520791444093a5b9ae13e334d110b10b13335c9d2b620ea88668898879de39c39cd72742ad0b4f427a8789f09d1cc27a4089335c86a3e0af274e308390208a6b8578d2126352889326c98615e47c8925a25a50844a7a4c4b70ab13a8b91b06915e8390f10723c2251f11c930d723e4091113d2664c4979b60c349c25a90a0e1de6d9110872224ed132161ae5a477a2e05093a9e90739c20e4788995e4cc49ce738c54d0f5ec4bc698ef20e39c1428990f36c45c6d86d9ceb586d8d10d2ac88d8e31b63bc6ba221ae36c8787222e10e8390f0ab11730cd7204730511122c2224545071c639c8f93a28447c9793124e25a1c9a24f89d92124e126578ad86da869691f093a82668719ce7b8408a923e364364a1434bb)
(k 9 20 0x558b70e43d820c9d0618512744f9462b41447b24424828c5d85d9863344f4af13a2889f07b244d10b20f66c8a10a91c405f86b96e338c2548288912741ec5d9b215a618504d93340c25d8c313a508d227a15a6b87b8d90c26684d9a2244364538cd05327419c610f71226897617627434c4f4a30538e62dc3b83d8730c21c44f24e434bb3bc9f8508d919a2748d82894643439d2347c1ae8f93f25c29c22e4ea7a19a4989e97647c45cd907354423e544b71450f09d09d144274ab13345c718519b24f986408208a08cd0af0e688a7a0cd504610a315e34d2d0d9514164669910c31c5511524c81ee5b8e3049ac25d8cd0b71c6bc899098af21eea29a2308578e30732ec176b0a7655c739020e688840a3e42ccd02ac5b99a409ee1e41762fc668d217e3dc5dac254843c9397647c186399c63347b9a29e81e88f9a234c1ce9e8d1334578668f20e2093204cd26551028c4718416eb082c86ba825848106ba822045114110290843a225d8868af1e42dc1ec5f11e21c5785d8d715a3486b88711e184578e66180692dc7910e2ac498c21260ce34887144bf08709730c30cab0ab2fc21cad15e6893a04ea22132388612fc688810e70a09ae5599a10e08135cab21a5d84190f0e715e5d8409ae619b22288905fa860e73655504499a0bf2a4224cd55435caf1b2a0834466aaa2626caa21122a4509514848681765e4a917e308891a6142689510399232845f9b2a282847b9761766985497e3443dccd0e71b647c5983499a2fc688e608999a43c930e7204d90b715a344894f48d))
(br 166
(k 9 15 0xd90478d72ac4f8af32c1ee408859b62643641ae65a1627a7b9392ac5499a1961c641c7795636cd11132162229b8939214f42a4668d119619a85a3e1a27b828cd11a61464f9c61022a49d2dc27641d7324e24242c8b8b7a4e50d5f09d2a249d0f0af97323e5b8284ab13a738af8d127c49c879b6998b88d108159c88871a421c641cdb4b439c6d92116e49d1b2ec04b9865b85b9422ac9d0b3364364d10d9142658448b72a45cd1320e498e72760cb276898e74cc274348d146c1ae4093b1ce2e64bc6b8e75e4a109d45c1ce8d9b21712b25a50f4b4bb5143642dc619a216616627cd3146b1841cab0af30c5992210d28c38c47cd92bd4705bac6548b790b1262242dc4f87b89f20e5590651ccd0659113641164999a0b72ad0b0b33dc334890ab0cb224a935d750a911f4dc998b8911061a3e68a5a0930a30e32a424ccd2dc0e638cc311e20446c23c719421964091f2dcbb1847bb1a09f32c27c73976236344a09371c64b4b70a096e36ca913244832c9dac22de5851708f91e16e40a622a65842166585d9ae11e73942908b0a6e26605b9426585d986909c623e284d11612f288a7a0a327c88851d1f236444af132236236408932624b447c96931444c336555)
(k 9 16 0x4f411f5653d216889790993644f5490a906b8c222c930d11025d84c9b2a290d08d8b71b66881c4889b24c8b886890ebc85053d2a555068ab22e2a29110b75049d025a5d93e13e2fca308112653b0a13e57849c9114627cc3030a62544b705d87195e6d8b74f443c5f85d84da5a47c6996e0ef23e23e8d9766185d9260490e49e8b71125784888927d5504f9760f61541766b96e2bc32c870a31762bce70738e649a7a122342a28518af0e32ec39c69a8a3641ce5549d9762a8539229e98614e27639c28acf89dad66197632c2ec4196e21c61284184186518c295e6c83096e4c82453d04f47b10e6d97605d90e24cdb1323088b8b710e2645f9ae17e36c8909e96e16e3485d926244cb2a45d085a1e0d72a4438c49420a13453b09e9427397625c5cc1254934c24c224a92fc20e45c9f12339c6b8bf3642a41c4bb2cc2047397666839c1cca12ecd90bb35c1425d91734c4c86696609e9b6224bb2a456827645c5510e3349f344262b88990d95041e42887127c39c8f8e3564265110d124c2825489936cbf17911f1322842651111121d3d1215c41e468aa2282282af91210d224204c4a7a8b96eaa82cc4784995620c2c89f334204204ab2360224ab184d727a548a11c619a2bcd32dc568444cd34434c1ae559b21a2518af11b11242c35cab334364518cd2644f439c612a4bf5d48d)))
(br 162
(br 50
(k 9 16 0x12ea88598868a70ab544122a89661662fd41264d91760ce0712fc99166468538538e6126132244db0c30e736c56435cdb33c33cf71cc19e3989f07935c4c8689221ae1ae878e730d4b0619a24b9660f72341446ca4624c6891a36c731652642e2544990e72346108d1a24b8468ab114bf09312e29c35cab13e63810e47821c61aca5352d0871dcd10d225a38830c2891e48836c510c21a4388870469225f92639cbb27412e5589309741c538e70db43c4f84b93319642c899ae1cc8d96651c4f811abc9664f49133c33c1c43b93e2ac4c84f89121e4c52d14117146c989ce08da627391a5f84484688213e27a226b899e05d44c931c4126b088d0db1ec6108f13d26c584d720425ebc9411124881744a4bf27a738a3a260ba96a625d867891a164f41ae22ece8c212632c892caa087386946c9689185cd4d44c38d1b2164b53107112315711324646c85926988c215711b39d3125abc8bcaca1c6a1ae263952054a7a1648d131274045595611c4448a489d0bb17e30c67aca126449a225646c91819e99aca9e8d1046a7a9890208d1024f53124408124c3d8711ce4b8bb0d323419c469221220949e93aa881ae698e62762565f48792639c97264b9)
(br 34
(k 9 17 0x8f06b07318e4a4d70c7196479260ab24c9b04d889996b08b388f504cf0419b61965b8ab0972fc679c65486489b0cf26c4acb30312e469ae64984baae2ac1845e4e712b08999e39d314f424d292a436c31ccf0b90c21c44397634c4b8ab1929d840a9212e0bb24c9b0932acd105b93609e389b246849825c6d544a08d92642643422cad48d710447833d291c49e867af220432c45c44d3b33c12e658679368589d92b38c1c42dc6b13649ac20cf2fc2dc6b996989522e8264591920b736425a364b71cc5ca62126548bb09596e3245d94916507707703524cb31e56105b8b24c81349e92b24c3495222e1dc31d3b1ce4a4b29720b70c72a45f8b997249849a9210f30c1e4b71562fd2d4c4610b712b061a1e35c959662ad3109b2a4648bb08796e4ac2663b8999b22cc4b9ae20c26cc90cf1ae4acab0c719e276599522664f4bb5848104b9663bc2e421e598f66783098e23c0e413d36c611ec21c3d9024acbb1571764acbf0db20e3bcab34416e2c8ce902192b09315049d)
(k 9 18 0x810e75f4b90498739ee9e8890ab102be89e82664ad6130cd91121844b8a390f137584c727213b29a4985855f276534c30d0a7a8b84ec934a44f42d844d31534585172dc13c4bd4d0e2738838949b63dc8993e5d8ba5080c208311630887684a12a22e8790509b25448117264824c1844f1563382acd714c1749f0db0ab34c8f2ec1b65d9a223636c918e31ee1562c24493d2564a57306155cb704f8e71b65d9162445994225c27c5585b8d318e2ec9313d28418e4f8ab1222855711752431c5d9ce5c807727a6b86ba265d88705b93e18e6b81dc5d08596e8993d2ec2ed550b74ac7306722c489422fcd906109b0c25b8585a11ae36c2c2d098e10ebc9422e42845d9665441a4598e725cc92342cc4787119218e18631cb31720d25fa7a06913e0a24697e1566487b0a10e2598468c90f65c85991e3982cc810d22246484997e1925c8a125c192509712c21b6409410814c424c738b908d284648c2102284972dc0d14ec3087112325e4089a1122fc692621595f549141040a1aac9314b4508408910e27382dc95942504688710940f62452f0731ee2c28b9731ce30689b2a142948468b74ad3d2ec9d)))
(br 170
(k 9 22 0x30c1c64f9761766d82b69d90b0a6a263dc9892b23e408a69264ec8b88f9ce9e9761b6448ba21c1dc9f1661a621e27a638ba11708927a638ba21d0b17d32a34cf70531ae57c8f9462162664c49691f534bb2dca104504496e38c811865c8184a31792fc5983dcbb2843c8811721223dc5daa26480bb14c9f07b9ce4d8638f72dcb909f28c19c19c1cc291a419c530b709e96e348e70318e66d97613e4589115b0b714ca3022e36cbb1ccb71ee31c2ec7b8c728cd70d70b74f4b905314328cb328424c36c47cef1392a2309762a225c509ee222bc99246823e4f84f92616e47c23e4793e5d82049f1265985f89591f0e746cbb21613b2249328c8d0930a216e39c5251709f57c8127605b90244824cb711230a9a17d2246d0e71c42cc6985ba160f6498bb234b933425c668638d20873dc22431ce31a425c6692645d7d0cd2f2236a89920c31a430c478695f42624442d1a221cb72ec126388d1192228908d10bf10e344bb090af20d239d3d31c39c649461724891a568136246738d713116e6385b93e16e0b25197e6691a1061764ac9b1412fc489922cc2624f85d887234348438c71c41763888d4ec4485f9225686544f4b723413146c8d246be85d91b5342dc81284d9)
(k 9 18 0x28e2566b90d2fc2fc6b9224c9b251834cc309107190d2449e9866c8c729c0898bf111126959ae52435c8f21a31c99364ab0524c354428c5393240850428c28c612fc992241466182693e33c5597624e20c1ae31c6124e2ac23c7312e27cc30a30c236c638691225385385598e68808a619462442ac3994b27a186898f714434828cc310e538db33c1166b835cab10e27c348244691c5270ab1b610d5042b0e30568895126435c0da0964ca4e488c30c62464f89328cf708a18c6d83919e15635c9310e1a21449f04f8e2348e609307912c2f83c9864a42453d2642244c8a2156438c20618724f8389324b97e15114405587244a920a251c61a5a688690458a236d410439a2308184298a21c4912ec9d19a1ee35c35c4cd4d0914f49c92344c45c7ba560451cc348911124f440a3e282398d72ac39c48c9e9564884c94733c244389b60cf1c47186b1741ae4c8c60e22e24c8db13d33c69026c835047b11f2522864ad410714b49f1391560e24fac25f84f84f89e92935c32d2b23e4e4ab04991f2acb88e26683dc558559c65f8e712611324c4094735c4f4968519134cc4f51f06b9028699e09159c4784086917ea189e89335c33c9da266d97604ca462ac8b93b19e8990d24e24ea6886a5a22e44c87a7a0899260e691ae24f51f31ca911109113e46c5d92338c4f4a4a8e05dafe2b6a3ace2be2364a48bac651cada868382ed3d276222a6a2609f9c6b389f20e15b59cf70e350d2b0958679764e8c307b25c21c7b87127c5489107b20430ca30618cf56c718f711131c990910994443d0a316338c4f44997648c25d2b2223dcab47c42c8f92b069a222244e829c51a224084c91722248a7a10b18628d6b1510e20c21a61e93227a4092626673a521a62221ee34c992452d35cb9))))))))))
(br 97
(br 147
(br 95
(br 113
(k 8 13 0x911622944a8439322d446c8f2bc3946d85ba5647c50421cc1a8e33c51d2946c0eea3a164b818c9710623c23d1b08592e2d93a15a2444b848ad25743955928a588729722682e92a15a23c1c44d0d22ae5593a07918c1ec23ca38963a93512948c2e96a1620d22445896a3c48893214716a4893514720c46ce5272679162b251c6d89c9471b65784c828643a5aa3a3613251c5ba52226394a3a461325044889d18aa48e713ab69694b421c67acaa38899432c62c673ab248d19046c974c5350b11162b2489230a39221b278932868274ad1592442dd2b12b364364a4a8e8584881caa0aca4e8991472e41233945592213a4c8729162bcad0418872744c8b91569a84384e9322c4c544467)
(k 9 17 0x27a1dc46c0d253a9243d4726a4649289d2828d91309d4f4af0a711b14e41c694a411b4c4868d24a4a28349e28585250b10b2c4b293d05789146c9eace1624a50f04ea52a189490b41d2d05a93229646c788a5a1a85a2203c94a628910a3a1650494842d3509936ca3845a2ea4834aae121262458389068f93a0ce1172cc9112a27c13a8592e226274a3364d712b0969e233448c8b14625ab98558959e2579494f448ca28990af295290889e227456c51d572bc9496209510e578990ee13a43455a2215e9498a77828c9108b444a294728221a57c959432523944c40ce8da8e5a84c5292565784589d2868f9620af1162acb14f4434244588ce1e421a3393a08f2c44ea3612b4349195e6c84a88fa362ac2c42d93229422c9d045a823645a9310b52c46712b14725622d1b2bcc539c0a54953f24211e3c5391391e2274b0a8a4c42ac5c8b0887ab20e55654518315f585350e548c9d1350c1a6a1161ad6b06b36c9d3c448cb098a1561b62ac9190e2fe8b94e9e823c3593a11e4b828ab58d62ac958a70a746c910b0a7a4d4988f211b1e229c9109894e2c6438f212a244a31172be47ab66c88d8ac8a508daf210eada6a34eb5aa68f80fc22c6710e28c9d0a49672b64ac911312b64ac8b10e7885249f8ee246458872e42b62d695b4e2ad451491494d49f94146c4fcaf8afab248c8f42d0315b0bda1e44c8f8ef1cea194b10d10f51c2868788689d44cd914739d6b14746c28aa993927a81851d1b13d40c20c8da162586c822d650459e2272479531d42445a8b11750329620e1e22e454d4943c28ce750c15b58d6f1722ac47a16ac829229251a166c95710b1568f88faa61b2a591b0ad9221e44388b2160971164885e48b12ea9845956254274795ac39445a3681856c98a3673a6a1061064d8ab11356ca590310f42c50419c72a863d83887928e8d83951b1de458ad91323642c87444cf))
(br 119
(br 93
(k 9 15 0x23c3d88514920c28e41a220e92842149b39c0ee4f8911e63a94227c7728c2aca71731ce2d49b09f0554347186293d2ac45ca725413eca82da4a39c5590a0ee41829a519421024f85090627a4d8e319d6315d15d5cc878a2ab22d673871ab62924ecab11e1b88318e16243c571171dc2946712b39d5715908f11f11d430a4ab250c47ab6c381e6a3ae61295cc88a8622e5cd5b15b25673b3208e0ce41819ce339c6789f15631d6322c1ce33c470ab08e292226c89ae19c570830f62045094e0750d247c4722247845cd72144185b14253844c5731c44c588ce10643c8891e19251c6d8a1125232ab8b49252424653b083294475ec1ec6711e588ac94520450931095332b084d452959444204a15a423c9143420c40840916244b5045a3e0812553b13b28a47c912921023448527c9d07516b26a3a49113511e244b115a12242838851d130ce5098a0ea1ac5882c4834d40ea489b64e85644f4ab5ac4790d08f3a48b92a21a254458e30a12ac20c9d0ab244a52bc2042e8a50751671632ce489692224e8acaf228a9e8719424a8a68c1ab659cac847aa64aca313b2524ace90e30e34ec60d471435142754d0e354c50d2936d2d)
(br 99
(k 7 16 0x24221c814c4792425349a8874f45194b2b629a4f49a8acab654d1310d286a389a9214a42de2b8bca8e56d230b792113a4f496823c9d5653b1362ac48d6b091a7ab189695956c222b589e92d4ec4b55b252a194e16a16a9c84193a2865696333c0a61a4750af1322848314756c4b44194352c48451d132b4e3)
(br 87
(k 9 17 0x45cf151c36c91a1a2d63cc47c435592425853b24636c2a68fa5615347c86856a262d491ab64e8214a514226436c9193a94843c570b0a76478a52329d873ab63cc958db07b48c44c9595b4d49d0b7ad64a8359562de8fa7a10a2644a95b13b1b625436c8517d2323587b27421a4649d1d425651aa60831ac3d83593a4784e88f47c4d5294cc2a64187b1473c4276a391e2ae564ab0ab12323d5b17314d12b4d498aa68f85cd471474ec8ca1a15b23c868954cc4d48ca52588564a4921282b989d95b21ab0898a46282898434774cc2d64ed6f1172acb090f2529e89189d87b11e9989dab68388b855ade156be95328211720cad93d3c52b3142c4ac8588488868aca32588a1246ba8ea25a494ad10a0db1d44293a08f2ac1568888f06720c919422b24598a02e9422b4690674c4284990f356445a6a1e64e44ed4725455c799592940d63c851c834ac6d8318908ea4584a9561411d49908f12a156358ac94726a4583394720cb12d4e3)
(k 9 20 0x29cc5043a464353508751429cd71332de314a389aa3e4f93a2d84388f9631623c99a11e5a8568a714a33c4444d4772c452c20c538b14ec122c89ce23c122c88872b45984894e2c45b0a29621ec4d0b12957b05389b11e14e23d315ec6912d14b0c521d3b13b25a6d93e29644c850b12265086286793e8885854523225a4f4a526228e5152910f27658d3548c1ac4789d9061ec29c29c690e34b4888949ce6d85290a29a89a1a4e829a4789d0b11424384e93e1ce4da8e18a27c4d89d23299818a4c8a10992447713a2cc13a3589b23ce30408961ac5983590627ccf2d4670889621d42c53d08709f0ce23c1e247962a383b8a398a3a84c95710a1571dc671571a45083aa5a27258ce738c23238c8f47cb525212928a5880ca528b51ac254529452c443c58a4603351c348c50b147cc923c14a3388f8ae44c50d2112a6b86b9b614b1ac9493e15b2b44a8c50c92465c8ab0810d25088f96a4393a13a16a4f851c478f32749c96216a5582549d0831ce47cb105b2e41629d9564899e276434434e707394a264c525227c2645899e11e8f99a45896810e8888891e5889a94252496a8e08892b06739d4711e2acb12924b56f0b125aad825688a8e53844d5b09d4ac23d4b14b256558b794e4351f14904ea327388c89d47c51ca74cc4b48f8e710a94823d730a3a1ea48670a12923b8a39610ee56c21c2ac771169582992b27456c4388f19d113142a62745b2962ac52c8f9e64cc56d4914b2667384594b50c52ca18a5a224d52d33ca3))))
(br 103
(br 136
(k 8 14 0x26ce716521a2b450c458c723c579c629cb38738ad9660e74ccad90b23c5f4b085185a98e7391b0c743d430af274568c723c488850f27184e56b28e0c743d431c64d4a70ad5f4b0a0652c23d0b28626c71ace988594a709510617622c8f0c529c314479ce13a72a862e619c5795b2cc2b4594b58b29362ca53a1eb382749528e15e628ac9ca71a3221a6b851d592ce28e59d4d14b4cc38c2ccf32362ed410f30a626c5591b4fc59d3909d50c28e9c8719e6a5871a7250ca3832acaac85a89d17d25450d1b18a5d5410ab0ab26c8c8728ab38d4d23c2b42acc51721ca5d9ae1671aea694128e52d3544c1a286886a322b443ca593b15942cc705698e2bca19c6131144a1a364d51f)
(br 64
(k 9 17 0x2b219a3a8c514d394645350cd1742ed0d1432b22e466aca21e2ec598ab13e29c6389d15a2e52d0f31171e66b90b0d759c56c9b098a5a464869c60d72b44d8b918a8391304c98e13e4e8bb09912927c8709695a518315591c64ba3e2d82d5311312b45c84a8254e32d427525524334c50328b396a3154919a44d650839612b4584b90b3a0e5a8568b938c31ca74ec2425a84c5592745685aa868f8d208f0aea585589e39426c2e4599162d855a362161567290731c23c4f8d710e5d8558bb13a2445a8ce1ae4348d8a39c647c4f4899e64b8692923c45ca7a2442e56905cac2a683c53d12aac84ea8a2b228a9ea5a2c2948b388594e1ac4d8d722647d3143c850728d62664f5131632cc14c358b60b683813c5995615689907047aa68fae618a2e4d706b20e2cd5f15309f44c2b419d472ce478b18f32cc83819c9d35c28c564a395b23e21c9d18e5388e2d641c4f4838d604e8ce538a335c28c538c747c22c339662d689a1e0ce2b28f83d85c9ae3142ec8f15646d130d759c4f419cd715947ca725d030b308e1664348f0ad13609d19c274c711c0e2a38389463cc8f11913690863966a185694704e962869c613a08e5185d0b9594869ae2b21592c51927a4a4a48ba8baa369892147ce70838a3106b088713d2641464e9e21561ae518b3504161504a2a7a43495054c4eab2928244b323e9a81e85d2da4c896889907286ac92a23641d4521a6885d8ab1663224899a24a10728612a9eab2c88ac925147514d10711a2869292c4d9)
(br 154
(k 7 14 0x972c48d8f12443c90d091274a285887194e15e6884895a98841c912d42c44889d13e5c8d1244869130f238c2cc2cc950391e64185788738c1e45188729c9d1311225a8328912e428a6885ca7a1ca719620d12749c887879083274b10871165c89541d5914524a13a5151327a4345c93221e4341668791b2160952cc558971328989e9ae6c8e310d2bc245070e339d6f06888d8b92c51f10f59c41ce31d216213a718d14352d)
(k 9 17 0x418852446882623c8ba9a211e4890d274668ea0f26284896a2e42d42e57913a254274790e51c64c4928b510a488489b2be8be83193a25441c4a8d11b4b10538da1c620c910831e408e898b6a8622839c452261ce7191e1b22e43c8b11a22451f13d09112aba8ad0af20668868a4a314584b51d440c40c8f0bb29641889ab6286b984b88710a25446caf11e2c4e30e329d7d14b08e46c4d823843a367182389b22638d430e322636438ca191b39c46d0323c4e45789c95a4341a4b50d1122b28689432644fa3e13813a8194e13a5185195a264d751c1722c4598f612e364908f117d2e48507b15a20e4283a966488899430588d12544f89112eac88398e0ab2442cc9d19c8302bc472b24e84e92223615e4e92a08e4b8f20b786744c27c23a8626c116519aea384eb58a189996341c50cd729646c47ca19e620e21aa1a1e10f41cb995b23e35d03041a5a29c3955b07935c4b5070d714e41c6742c21e4848691711735d4323e0bb35d0306ba0629ca5ab616a50d1b14b07946ce351c3343c4750348ab1c6628628ea4340ab1c4c55946c8d12141443447507991e0b2539460f2908692742444e8388aa1e41e4e516531438c41ca18c53c438d1f0e32ac818ea588274b31c61c620cb12d55912c8c9c644c38d4309b5bc9995b1ae0af20d070990791323c4c516240cab8d95344645bd7314541d5f08390d5350b14928a43492aca1365851709888c99a29c4d92214e28c5a8f13144a84a925065594d10539a20953456d19a514990e30d90e339d4315b1c64d847a262a63448d8e347cb151c1164c88383da1a20c4584d9e2588790c50cd264850950f1264b50a19671ae136839e21193c5532364e451435cf127a98922b58b283c46c8bb18e3a84a8ca1c6928793446288783a8489161e4688819661763889523c4b44ecaf11f22ce309b1c6248418c53c4b10af24a394a283c98a428478b11c60e33c413465244b55645d))))
(br 135
(br 107
(k 8 16 0x1720408ae2e494a7a4584a48b176244584b942c14a5d89b31c39422e528951324598a18a2ec9702e53d314294a5a524cc8f9460c70bb2044c89492e24478a7a26c3945ba96254d91290ea4d414aaf96b0751350b736c4aa9abd9294c49a9224a44a481135252252534814c44d4488ea26a4c825aa6a6254cb70b6a6252b220ce29298945434122518122518ce1222bb222dc4baca0ce1654f45b8d61b62b8a6a261b64b8338339422142949a8ae519e22162765349aa664a414b60c6d90b19d3d1131b626a4eca35bc1a11ad3d45c4cc2392ab093a14622e31c684c79024d41ec50c3da2e22e50a760a54ec1ed1716f4d4a18ae22e5b89d97b18e58c55d0b256af82cd3b22e948f14f4a70a1a7a29a819530bb28c39450c8b93a3654b14b10214a9e8b09924453b05ec6717f45d3d12a4b44f5492ce8588195344c8f)
(k 9 19 0x13c33a7a8587b0102b0ab23c53d16155c4f44c50b514a494eb38358b393627c55ca74ac29a51cacb3218e2e647aa68f823cbdabe59c4f54d09d55ca98a9a720d12c22b298976a38ac8ac8f69a8a38ce0f613a358a395e31d6b44c12a2b450a7a13a998b109f31413eb390b15e5988189992927a42d6726c214b392d20c2ca27cc509f42c25ca309f10625cbb0b704293a4ba6626657a566d9430b28a396213e62a861625d85654709f4cc9494e11e1622749d25a4ec588d923c2c45ec8f21c2f64792d2ec23cb350c5b8af08b959276a18af29d3d14317b51c5ec5989d25c23c9f16e09750d7f15e13e2cc5194e9884d53b0b93445243453554c568b59592768c8ac96f4f44c49e8b14a51f0b7176102274d90972844f8508c51533648f0a9976578a996b47d133cc09ea863585e286998628d91622cc1caa1a964789d89d8a396212e21cbb2d6a19060d609d9069ea860d647afe0d61654f44c49e9b211ea38b150c9b0c521a4cc5345a5454f52b08b1062a628643a561ec4acb314615920c8692e286274c704ea76276ac92d28647a3e7380d6b388f584a18969432de508539e228a4ec0a35bcb0897284db4a455c9d89693b1132564ed610a150c2848b1229e8af2ec5341464e93d5e4b38a991e9982069eaca52448d290674e4968953642d68192b13b2851f0db0db103246b0a7a2c29c89e9454a4c513514d1729e881a8a23ea99292de27a96847859d034f46c90d23eac9432c507))
(br 87
(br 113
(k 8 14 0x1574a5472ce1ceb1a3612c12a284f316c4457b090a8e358358798c65d84b8b736c23c898f32ac4f4464b11110a124a314b139c4644393d48c20c48a1a2464d42c49c8830bb27448ab217756c2ad3b0bb48c8741c5944d4a38989065892346c34429cb1043a36569b62565845a5470bb256ab84eab209951d5b13f48c2444e89736c27e418439420da47885132244ab44c670ad0f11a44d49089a8869236545518a5088511327a1b68c92208f11c489620a3aea3a8e518a0755d52308f1162b4488b15f45349e90a14227445a6a988274b11350f3314790c51564284e9220ba214e516531a654ba812c9191e244438830db29cb1123314428eaac89a12a10a12e23c41a624e44592d12a5084286b0ee5644a92211e20c45a4203a8abab2458631471dc8f12a12228e3a9065885986b07748c2c419c9d2424189884e9624848f1e4b5)
(k 9 17 0x9705955f1ac3c45d85daca3b84ea66898a72522cc052956628bf878a8e4184393a2de59a5623c3c48d89d0284532326296159425662ade28e464989622ca1564ac478a62362ec7709a942b09b216b11678847976584176479569ea2613d2369594e7982ac54c8684c4b115b3a51b20c274b34ac236ad874a8e21a358b315a4f57f13d23c4f4958274b32528c9210b34357339c48c2ac3c4a74f45acd941c46c1064b42555f46c2365257524256458a3225a2928c8a993f5cc9e95623211954c4d0a9a325a91e232949e68f895895a3208f1d40d6b294e494274aca6a2624e9231e47884a9a209d19ca11232b455ac213a14ea398e9e844c8389191758457d59274a9a6606b2ac57d1b47c51c51c19ca111e8990708f4f451ca70970648ee23c359568f9622e610723d7d28e56c9e850ac211e41c95847931142b091f035a26a993a29a4d4a392308f5951b2ec2845845852b2ac27a388538959163a8ad93d284f11471e423c2ad1308f41d5312b2762469894746c0d63387b07923c9d31503))
(br 79
(k 8 19 0x85274628bb44c53820d0b4aca180b63582b45125a24475256858a726631418e2750b47c6c84584293a42c6c92e23e519ae0db274b08a10a750c9182886da5a4292d27617223d5906da5aaf92331c2743594625c14e4e8b512e33a16042a8285895a922529d8a10af9b69684ba865d8949610bb12e3b94304648159426d291e2428a131431cac9292422d6a192b47c59c669432b24acd909d4cd070c712b3142dd0b1223651711714e0ce13941d590d751c51c4e57345cc510711735c41ca71132ec19d2b4cc2fea492b1668581e5252566c826263a5a5651f40c50c0cd45c43a5628cc506b09d93a50d3335c10ac199744c4cd6f11136444c25cd742c35d291430ee5ccbb022c6b07728cb911e29a4e4a495608f0d6b79764a51f15915940c5cc6729cf3)
(br 71
(k 9 18 0x11b29c57c6c9234e41545c850a361025689c96a5d89d0ab1564fcbb276c789fa465395f0bb31d6728e17f1ca2ed172bead8bd8c7022ea395f5fc972ec55a2604ba8e639592a68f8ad85144b0ba48d3d14d4cc60c918ac8a51592c46cabe1165592d4e42e69995a4fc54d1f41d030a70c912e1929185da0652cc728e3950b11f26651c0bb13d59451d1144c8c94914e4ba2e0972ec9d94b27e5bc8fa8623e2ec2e65d88f8bb25c4184448b52d132dcf3022c914e44e4b50b390231e12a3ba460ce275591165d82164888d8f23389d29c46c5d89fa1641c8f92e0e513a21c3cab21449691b29620e9187289e5b82b4ac90625c4a54b16f12d4e52308f95a4446c88513a27250499087564264a53942529685116f4c4a185a8a75644f4565132954731ce305fd0b31ca1813b364a519c29c5288b39422c9d18e25a2e44e976418a308995b57c44c3bae614642d4b10b11322c5185b97617642d0305d9422e45b89d45d3d0518b7274528bb14e8c87993619840d7f2a610319c7989e8e942c3cd6f63c4f48c82ec672debd8628d90a12ec538ba22686abe20644c85a8e0bb44d4325c2163643146ca2625c670c522c0a2ba86c8ce4b4a314e2b61ca409332165d9566b8465330a09ae2849195b4f4868908a6a228f84b8ad0b528c4d8998cea1828e81afe09b5bc5ed3d50c48c40a524cc22c7296612d31e232a9946274728b313d22d1f2c440c2d4670670f32d4b309d1166b897067035a2ebf84ba360ce8c84f50c2b2458e547cc50519035cc31d1f23626c28e5654343440ca1a7a6c83391b06712228e2948b1662225693a29614d434b11475649096a15a4e4c738ce7)
(br 143
(k 9 16 0x8314e2a63b8a33cc8988708d9061434aca725c4b4538ac9c6858ac91b40c16c558830b997620ca192b25c46ca741c2a64188b05d91b1164192b25c176718a60959064b88b2dc21c458d60a99168885d85d96225d1b11b2e454c5c88ca36518ee7380ee5c94607754cbb16517354c972526b846c770d622c1169892114e1c4a50a70852e4970ad2d40ee25c538751a46b94216e04741c8b06b1ec4b87908b2d49d071a221d46b8d12642e4688a116a0d68190e6384382d9730e516946c971161dc418875945a82d55925c9c9e652cb715f23654d031731c6106a1871a3644c25d0315925a8583951952cc709718e2cc54c7b16e1322545189710b5bc31d2d0bb4347702b93a0ea638bb12e459ae14a1ec4e9761ec2592b25c298b30ae0f63585d91b0ee418ac856565272888c9102438a482b4772ec5b0569061dc438749320ee5289d31c17254d6316f46c28e8da5a1766386b06b274a339c2f0d90b914746d0305596f2525388b11b21c5a9e62a635c53a0e38c2b246c8b1b21563645a92e10d25c8d8a30d623612eb7879ab23b96212e2d4e339c40c27a41c688ea14235a161ec4188713514a14a729b214a284e331c4f)
(k 8 16 0x38c3946b92211335cd910e2465b81dcd91227385b8e72d4670a390716c9188d9562d46b8e740c2264ac8396e256738d722c2ca8190b28645c46ce30771c67385fc799c65b89e9292de42c71a0e1e639ca38a735c1627191320e1b26ba1a1c61c65b9072d497071ab644cb50e33644e84286d93a5388520c9d1b2a192b1c67385392206b4ac1b67393644c870db10e838ce1561acb9aca2ca244ab22e21c2e8789174e49194e2ca1363155b39d0303c53d1222262acd909d4a46735c46cb2840c4f50759473a561ca5fc28295aca718315650db4f45950b32444c26cd925242c2dce30e31dcf30a19ca5a8d725c40c13a73a562367182fe5b9e640c71a2650c25d0722c20e3b83b9c61ac25c35c850ee48ca70729391e441c9c8328a738c850d9216648a19ae4d85691621639c8731c3f)))))))))
(br 137
(br 139
(br 129
(k 8 16 0x729725c423d392aa53423cc715954d1f2b627252c9fa8e514a093b0729560975ccb3a221ca2b2655412bab08499591415f42826795f1592bd65159575191612723c4a0a9a0a399e57c4f8b0afe8c93f2b6a2955063d4b2e66795f0b29764fcaa92e2c2554af4f5330bb1475049c8c513933c52c52ca50d7176a99570b918aa3857aaa9e85c89c95651c6389d47c12e5d49d13d09d584af0b093a3ca669084889f1762723144f4d917627ca506b8d92942e45898a15e5d8cf5945942c463ab208f36425cc513e2eca517418e9e8afaa6554a593f47c33c4ecab95f4f49f8729b210e23c5dab62be5651f11f27c810c532525)
(k 9 18 0x9288fa7a48427a494b123e27e85827e57ca3a96929b21623652b1211612568589e9b2ab9e61022ad0709f87942c6ca6610227eac99e14724209d0ab3156f4f42ad391211574e51f3bc9f8162479611b29f9472ae0c55bc8f95605b49490ab62722752b3cc1dc2c24191e2744b8ab4cc6795e050a4a798b29ae2fc17e3148f0a1ac277a7a13a21a2dcd747c2fc8f92630e55cef2baa38cb0ef4f4b291f2c421a23e2f8929432fcd70bf23cd90b0a4a27aa085fa428586b8508f317e6c8364d74f435c5ba3e2c4364cb0a395b13a928931624850711f42d3f09e8a39b224a858a3a562a64fd1f3cc970798d94fc4984f477aae4351f2bc8b09e96f12e47c9d16f39436433d3b2ca48d450e5246ae872a72272c38678508a0a765948f93a99823cab19e07727a778ab4cc5ec9c9e657812b4f4ad9de47d870418ab0833c42c247a7a7795e1212f62d4999de47c9189f27472aae5d8b98bb20e27e11f4fd4311e31e2750715e9e847883a7614b50d1f27e8584789fa72286494479ae6c83652523e51c9c99e6382725bd650e52de9e8aa93d18a316458d909b52d471769189d8508b90914f5650d627a514b115f1ca4ec5953f2726c8579762de174cf13913b5145c93f0b952c6388393a1765b84f8bf50d474945146c85ba8e4f42dc6ca96958a292b0b752d0b13f2222bc5853b1472dc584c08b0a76a190b48459cb78cf0b095615e3b89710d2c2678f60974fc2eccf05f2ad7f0d92ca13a57a0e0428ce628888772ec19ccf13a4f82e4cf13e3643648889f2ed4313f09d2bcb74ccd3))
(br 131
(br 144
(k 8 14 0x147048cbb2748dade28e5bc55a6627c24c638bb0934cc1dc25d3f11e2fc2849f1d45595f5cc2dea395b4fc9993d60c27451ce34d451c5cd3327e28eb7a9a2b69185553f2721c663aa61394fc919532ac51c274b133caf036d4313f29a4996f25c2be5349d085126a897609325caf88f46c504a69431554f49c98e1591d428441a9a1764b9232bc5bc9c95615e5faae29a1e221caf04f95e558a691628c1c6578bf46c25c51abe33ccb15313304b95e60cafa8ecd89f05ca66ac80ab54d3d66cac93333c27c67857a8e4984d53d2fd03)
(br 140
(k 7 15 0x2c2a3967564ba95b2ae16533c4c8ab306a88b398f4ec5455d14714763c5cd5d199584ab86494759d410748a8ada59d3b0b3a665045fa8e8d8bf9574f451c9d89daae515231470934cc9e92350c314564565471614ec565454cc4cce327a9f840d3d13f5044fd3b0bb28ea289f8b0a76ab86297e1474ecad9574cc59ca29752d240c1c6bf84ea8eab95d56525)
(k 9 16 0x4fcb490f35c588b0aaa16b5546b9e21624ecc50a9aae534818498d715e57d3b16f1e2aaaa22be2c29f8b4a1e50881a8227e191534555591562aea0b065ac5fd3b19e2de2f2c7a1e9982baafaca2c22bebca1e10f5ed3b1962bc3649daa291808f51ccf16f1e22b255b0699857aa61e216738ca8a6654c639454ec18733eb2a76276a894727a5bc6045ed3b1b24f4aab4e918c88ab2561c6aa9452da1e22ad3d535392361692ba9e835d0306b1033a4bc9552c457cb79232ed5110351c678a88aaaf228643c5349d95e5d82ed4724c594a893a0d32ec5fab616550c24ce933d1b2162364fca3891ade7184088d9761965889d9c61762c42e45789724c19cab0a38ce7181ae338ab5fca399e19e60d6f1672aaacae615e08127c5854719c26440d3f24c1ae4999e1ae25cc08cf5bc285435f427a23649b061ae3a4a18acace67a8216b1764e96f28a15e8d84c9722ce35ccf1612369da1e99a6a1a60d64f4294d91629f8b29614cc5d8478cf1764cd0313f31c13c28c55a6610323c67a3622c16c55a7e0a316a278a3a7e6986c8a0a766386495e289571452a64ac54d351354cc12ea9a7e15d584be92315d57d4718317351c54ccf4e56f08184baae46d3b14548c4ed3504fac233d331352ca13abca7e0a1162584a28a29e2bca8e14a51c6997d26a5145586999e48d3904ba7e18a9c8a318e34c28c718d946c4f50311b2ec67a82338bf84ed7f28eab8a3ade5742bcb78cf4e44e4a29a62a656d030bb0cf4e4ab8518cf2baa3a66ac82826ba7a15340cc521633c1d4cb05d0ea2743c8a31222c4d92fd25)))
(br 119
(br 143
(k 8 17 0x51c6b88696e9f8cd05a9162796f1395bc8728e2dc3b8b78d63160eec391621a9f8a39c62a222c4f52c10e51c6ba96334998b6296ab88684ed3f38c4ecab8ab9569c8abaa621a66871a662ae2ae55857cab21c9dade578274d70b795e3b86b8a3aaea88afa662a65b869d5761cbb091ade1765bd3511e14616c5785b89e9ae5d89aae626a68aa62a227a9aa9a0a35bd312720532dd0d43c14b20c52c8714624c5b0af126b582d8ad56c5acad88f14616a28d4b14a43c6b14b2b24ecad8a395715756c9f90f13f5349d926458648ad272558a993b2ecc7)
(br 171
(k 8 19 0x1260ee7185094a2b9221ac4f8528ee29a458a10bf264429c64cc564be8f115f5bc49478aa658857c4713b20c8f0c50b14f456423c7738cab2bc35c5b82dc9292b3c429a9e8ae579332742b2534e30419e211e24c418a6a721325a88538c21415c9311e6295e1472627892b098a964948b2664e8ce098a7a2a29596213d2a69598a878a6829a4c4b551c51d710995544f53938cc7019d2b61c1c44585b3562ad3108348420d250a3a6232a9e89ea4a5349d13d24a2dc4f4772b61d20bade87193e4e54714727a4e420d2b19caf17304ea7a554be8b96f5330af856595534aaa624cca09112324e42be9d9432b251d21544bb)
(k 9 16 0xc715b2ec19c1d4d318e2de61cbb13143d470d70d351c2be5b8959ae4ea661c61214ac92a8e628998a68a693524a5154719c6295b0918ce7180eea3a6a28e92851a4226a6b8c7272b78338535475bc5b98711626611e15d4713924629a9983388b264b743c5fc1164e8cd2dd3f09fa421c69198e1474cc9a99e49ae621e2be9595b03152327a494a693521d6f08f04989d584b721a16e71a6616e24c3b9534fc2720774cd0d2ec4cc4950d272588c504f9764e85b99330e256b7951272246879e21215bc2ec9d10d0f628c1dd6f4cc4e50f63c2569985cd6f0b74fcdb38c2de7888f04293a9986da722de2fa5344cc751dc4856938c3c50f605470e328e2d6458ab31caf15b0af056a66274bb18a2324cccf08324652ce319c2429285152516f574d30c9aba24a578934fc24a5753f22c49435666d251a6544b4ade5d85648b52c2a22326991e11e579930d35ac24cc796726a4fcb7afe0d32ec4e8af1ed3351c2de3a83aa8e1c651c9d1474f45bcbb31c51c18e4d49d4f4588c50b94cc2baa390e8782b4bb0bb1264585ec998a3aa25d94b195545312322f6998caa9a514868c8a6a87845a7e4e8b789d0c556c2942149d4f42945da666984f4a593a51cc735d3b0c3861cc53c54714733c31471828c28cc556413cbf0b117e38c8b51c23c4d4e308f34c6752c51c6295e2f22969e848c5aa8e4e98e15e2961392aa5793d48c8712126a15e33a8e35c38c38d4713133cc714705fa8e57a5612b2c4a3852d2b28e13e9898a13551ccf34d6f08b0af1e29e84e9a612317f4ac872ce35c4ac5796e27a13a958ce628a399e19233ca398e9f85bd472620d75bc63a4230e545392ed11)))
(br 135
(br 154
(k 8 13 0x81a6651c9e89d93327a2dcd710e17e4f4498d711f12e51d6f06b92e9986b93352c28e9991f17e266ac93140c9d147172819672364b88198e15e6984396e0a98f6b7847d5324c24c4e82449315abfa762661168fa866b84f8b728e799760a99474344e95e32c5f90312b27a3065f92e588b090d0a121a13d2055335c1742cca5132638698bf18e8d843497097544b493a6c828a4189517e2be8d85a9964b9870b992e2c2b793d0b592617920c9708132d31049a622368f8cb2fc2364ba8626252c6596723633a8e14520c204b913210220c57899344c703a9222544089909d2e4d70c723659c6896121ccf)
(k 9 18 0x1b630e0b365c970f12c26ba761875445184bae2a986b94d2dc27657d972ca0508f14ed711455445356135d330bc8b757cb78cf11eac9470b71421b69d8d91262fc51caf14732d2313b09d36cc714527615126678a565642dc69a8e2a2a982bc21cd312610e5d91e176a2a461b2638cf4e48d8116239230a58b9aa26b95d28e176544a5aaea98ab88195116ea98cb23c2cc2964b86b976a98bf11e32d6f4f413b206508d12de5653d0d15ac5d88b31c8da3e1462fa5bc294f1654aa89996f3943ccb904bace678af895865a665b96f0932de18a33d4b2be50c959ae2a2b383c53d55c2de9ea3ea688f84f54d52cc708192e4f5572753d1b24cd611575bc3c4af13d13d5848f16f106679870ad11e29431e9e85bd5127ad097118f5349d0930813145b4a513a7884ad6f0b7aba528bdac25c9ae2ae33d1b08f0e52969e9551762da8f98e9d83645d98e2be5b91f2ae9185b87285d8d940c40d7d23c1ca4b816ab088e27d032de4e8d289e98a206aa9e21763945b85d89d4f45fa8a14540cc708f1622064e84e95e2aa6c8c72766989d97211e3c422cb915e274a28aca7e2fcf30810bb0b52044728a28a5c8628b517e26ca28cb25c1765a98e67a8e9884ec5da561ae2c2a3a660b712e2c26ba664fc2c4628b29ae2ec49a5626626ccf5341945788b27e8f863a4616e13f4ecd7058a9a4fccf2b20b5694534c50cf196a2a8e28a4ed511b2988a889b0529ae9d8338cf11628c584af2d247d4713b4acac9534e50d12b0628a99260b724cbb4ac17655d4d1621955353b4c44c46b99ea8831424d451762c2514584cb18e67872aae9895d2ca50d4709719e1b624c2e4728a316119c24c9740c1268199e2c2594a299613246caf51c34cb71474ec594d74cc51c534f12ca31c18a78a76266a29534f519))
(br 143
(k 9 20 0x1721566c827cb29724b93309f0a8b3e9eaa6156989392862a20ad54c8109f2e56f52ca3027d6f26a1263b9462fc9fa1a10d52c25d31011c5b91612eb2a969e93509e8bf25d3f0b2aa6434a309f27e9993a2861355449d89e8972e6a998f5bc50c8b2665d9ae2bc2b41765088514b2e62ac284931dc194a51352725cc991310a64e94305d0a3294294850a132420c9d1651465c85095715d444990a14e53d16513a13a5d9392b4d70bb344c70d71166591b0a694752c9c898849a6a2b6638518c756431c8f15127a4e8bf0a8abe55b322e62722aeb9ab227e56d352960bfaa29a94d296afb1615b2be555352625351b1650c72ae35d3d14b3444f497063ab2296b39571aeb986b97e0c714b5d4ab8b2aba544aca7a4d44713557d5340c2de54c17e4c4ab2bd5730e08692e2d8b99162a655825c9d2e412e578d75bd3f09f0af272ab8b72ec518af95315753412e5fa7e4ec28d4746cf3032d8751c4f8bb04f93122d5716e46c46d3f2660aea8e5f84593b1562ec99ae62dc2dc659571762962dd3f2664f8a385ad312ca4f54b61c17351d3f16e59cc384fade29a4945b96746c28e9eaae2a65dad20b951c5b9332ce16aab89f09f5bc46c935549703b8b74fc51c2ad3f0aca7e5accb2764b8ab8ab1169c85549746c21ca993f0a990eab89d93eb7843891aae54c46d472ec5cd332bc27e4c8b2a76045a965556b27e236a39570bb23d870b908f2955915530e5ac9c8a997648ca58a629a19e16aa6a6216d4c490a764d44c4275214f4605390b514a264594ad1421f8d213a2ec5b841932272528b296f262294ad0a55657131ce3)
(br 159
(k 9 18 0x6293d1c6222798cb1b21968584c58313209d36c8708742c21c658af3cc60c4b84b9e634e21c9aa163386d8f319624d8f0d320621ab2abec38af90b1961c67984950d262cb8ee13e54c2be4b89290ec185591b11b40c1d4439b62b8b29031165055b04c8ae1dc43926ab85a9e6434479620e23ccc50869e6858d90d9090a3662869a162c8ababa24c2624b89315e22c6c9960771965788b08b1b2ae86596512b264ae8858cb3cc9738c15e438670718ba162b288d9264b85886321624c439966da8e0349e64b8589b612e718719b21b22c4d32dc13a85885ade27abc89eaca24642d4708f24c3442bd3d13e4e41d45284d9ca15e419b26984c88f09c91e5085a93a07e282262728932724794a2e423c48c852ae08f19ca12b419c3b89193b236198498b616a2844e9065780eaab88b5e48594b2762164ecb794b27448d651724f9c66384b8418ab12e15324c10aa993559453503049a9aaba7a0b634c418ab12e4f84948f17e27d4721a4e82e44c8a112b2665592e11e22c22c6709314a4b88197e4e8be84ad6f444a38a517e50cd33144941021dca9a4a528a9a7a24a2aca10ab4e432c4ccab4d422c5589306594a4b85592a14a4e8a14c42acab8a14ac34cb712b2fcd935c4849a8b29250588ba32c194b50e91dc2c4bf11e7289890b17f4d49093e4b82229890d1974d44c54324a15e8d84d91e4b9e64e45949280ee88a42514929313942324c4e556425d350770ab1962e4970e32bc9f043a06568439034e56711b09893a18a8d858a1a2065c88d90e12824ab297220619c484972d440cad02d9c632c5b449a36434af1640bf23c4da3616a32c9713e2b4444b9575470b913d2b4274b513b24a445650b924c6c85695e63812e2d93a222558d935ccf)
(k 9 18 0x9eaa62161ca544bb0959769e82ac9716698ade1669990310b2a64582745bd0b25c2be42c9719c2bea19162be0812aca889d5bc27456a865d80db274832ec9323c09d42c970974cc42c8b27c22c1264b93a1161264b9b25f84f4bb21636417625c8f1b2b798e04e8419426d8972465d8931a6262494d90ae93d16a69a16139364af1210db55c8d85d8ab8bb2769188311624655c2848336c27691aba16f564970ad2e22945a94d276a589d92546c8f38c1425d82746d8b50851b2ae91e264e30b540c5f0509760a5b1eac8932fe67cc98136b8a465a4b994b5bce31a640c9f0868e315b1d25b51b0945d8c72662b20972e44e8c71361289897e1d226c5fa3623cd306b2d44e89f1461722753309d2bc65a625e40a64b8673148d88f40c49456cb693d21a9d89093326a435110c712e498999b212e658b0890ace2b43584f98a81aba24a4849892e5a8ad0d928c4f8484e30e34e4af1532365d85c8989355bc1dc9aa36698c396f13152c34d1b2726382d45c8ee0f632c5dace1964fa6626a54c4d51b13d2e4172baa622ea594c740c590b289f34c9d833a3624c34cd926632d4333c42c62869898b0e31c8f09f25c314478c71763644f0c516113a2e42944ea7a13a5d8ad23c0c62766991e51ade27234c4f8274bb55c36d3309711e34c57d3d5bd431571432ec2daa594622c818af83284ea7a2e65694b5bc2ed1923c1466290b27c5f06d8832ec519031330999462d88b12e31c9f10e2649308513a0b6102818a989d52c4794625c274bb16513e5c99e17212625c31467946132274d952c146274d934cbf35d47)))))))
(br 152
(br 135
(br 154
(k 8 16 0x33c33cb093a2c42fd231232ec246b98d117e6c93b255bd2ba55cb3a8639853996b094b0cb5bc2dc3a8b0a76918369232765c89d95f3c53d187584b38c750cb79231ae2465f94727612327e408f132d0b17f0ab97e5bccf15117eb3833d6f50c12a678b092e31c5ba168d8204ad0a3284589610ad0d29e89e8a2a9615161d3b2cc2ba9d86449ea7632ca308b55c52d3f09336cd70830d25146bace1614ecef0cb058996a58d90bca96a4849a462965e5472fd290cf1590ad4a44a53d4ec55c5bd3b13a9185f9e640c0a34ecd70bf1a41ed032e424c55cbf2ce8da3e29a2ec2c53b14e2deaf8275513641574ecafaa2624204818bb9ae2dec3ac22a22a2b09995353d057cb954435d6f2ce8f83c49d9436545acb3a9a58ca2a163125f46755129a27a52cd72ce27ab08b38cd1614f42c2499062fc45b0e2ce302a5a8a0b12cea89572c21266d9491675156b4a52b)
(br 114
(k 8 16 0x29c678b793a14a535452524f46d95a2444b8950ad1b62549d0db14d12e4a96a13652851cae8952be32c295592529e85d29c19eb093d25216a3587514e10a4e94640823d1f1361269984997e53467a9628d2913d12924c24c610ea5288d8c72144885292a09e8ceb789e91f25c1664ad8d12ea68a4a8a1615350314d1431ae4ac53af627ca49232149d09d2c22468d8535612469e92909d51448c1944d88b16e5a8a310229d5d31429c57447a7a1344e95a3c826c4f894a7a3584789491b294ac8f2254166a689707140c9d08193a5f89136436c51d45256274bd8b50e728a9182fc3d2e24ac52cae92b2f29e891a8a948575712aa514a692b46cb109493b06b5ec91a7a1435ec5a89f60c2c5670b15344eca68b10d713d4ec2790324d4b09e962ac857d430f347c958d713a0e25284889d53481829c4518a5348528c524799592fcb9)
(br 162
(k 8 18 0x244314818852464e8c52cc538f20c552ca109d2e42961b6b98cb4a4a8879a8e42ca50db19e2ec5d036c9314240c9d2c427452c6b8a714b25c6119e4a821633d4b274bf12910b079216b1a9614b39d3328e33ccd05f52965c4acbb0bb5c450c94af229c4ad6f19e2d699894abe17d5342fc2fc610615c440d955ac5c95f0cb33d0b17129a32c94a8eb38539292962c44a44ccd714e5443bd470cd32ca18cf4642cea3ac22fa6889497e17e85b0618955cb994b16751c294cb2164e41de31c538a51ce32ca1ae2918a390b05da5a918cb57c2f2a39231753d)
(br 170
(k 8 14 0x5194696a7a5650b19a1e24887995929c3cc5197214e17629d6105b95117e30a364a81465ca7624450828c452b49315111f0a35448592609a5d88d93312b42c5d8c25a82d49193b29a12a95a360631a64a9022e4b10318f3254669b20972040fd6f1e22de2883389b46c48c8d91f1235cc9582884527660d3d0715c4930f32fcc506b8f229c28c671610a315e3393f11628e42d2d23c23e7392b0d12566d87997e8d83393b13b46c25c6ba9a564f10d713d47c42c2853d236538d931c75)
(br 98
(k 9 17 0xa3850ccd15f59c5f95109512b39c818d72222c2b897952d6d095a965b4585470d750c302588b09b2b88a3a72162a8afa0c1a969493911f4fca1881a461ae9daba2fe50c7791f0956445856709519a9585e5190ef4acb88a1236a5895962a6819e29294acebe82e50b28e2ce9f9291475bd6d12b0a3a1ab893f067ada2e2c0a962e251cbeb1a28e59cc8a92b189c8919712dab18b6a969e83229493b5b433d712f2ab87993d2160ca9d84f45c54b4a49184f4a54ec4509e8a34a44f53b13d48c750a32160caa5943246beaba0d35bc9586d94b146146508b119e4f5290b52962bc2c69e916788298a12ae8d8408b12e54d71451c5353d1b627e8591b2c69e8b1a8e4596127aab94b17d4fc534c196746c1ac58ca313d2c451cdb19d9b06da8e5344fc8f94758cc1878aae252664b0a7a498be9471614f4c1a861b2236408b68a6ac24fc4ea7a23650d670af2c4364588ce0da1d458c7113919ca306cada5fb0e12914b47d632464e4a494314b2868d894a7ed8826d630509b629ad6ac2524434beae22e2584a4b1a17d5c5670b0b1a9ea6627a48c949491495f436486ae214213a9eada0f14f4588eabc82c29d866a7e1b2a5a5216e55d2311923e26c5f93b46d5d6943025bd6116104e91f5b44a52b6ac39d1b05fada9fa9623e4a55712316d4a44a4bf2bea884fcb52362c44ec47d4b28c35cdb0819571b23c8949625faba2ae1ae5442745a8f22548da962dc16e5a871157254509b61721de3c8a128c254818af23258a9a111276bd8a6ade29a2daab9612ba94836d5713b2ae8f94b1612523c52b11c57c1a6a6ade2565bca8a7629a2c4af8a32e44acf112b29a52d291cc14eae94b2a239d234f595)
(k 9 16 0x2fa27e858a386d8ce52c5f858d4750d6d272157296948d1a8eb8850c5fa8e47d591470a3b46b8a5a3066245858715f2c2948b6b629e8a58b882751956424d295f428eb8a5a4f533085863a5213d27651a66364670b1176364858aca3e4588f89da862fd1b574969292bea895d23e206146a1a462ba48c9495f2e2585330a1a66ac84b551252ab85752923e544274a891f564af8b08bf1b62b281a169f84989d146232ac8ac9622a295a7612931c35d0b10b23651847d6d20626cbe93a2ba58826cd72c26ca9625255cb09512162862e4b0ab22c231d5f0db14b31cc18aba5218e739614ec2cc31c739611d439d3b25240d234f413aa88af857d430918c233d512964eade09b27458a9a2de1832754b0c193a9f84ea9a5457d16127e5344b467aa247c19e47c9d25648d6f1a64089d94b1b22864ec2c54d1cc29d2346c48c9f86ca9a5644cccf434306544408e62b234c30619e5393a35c698e6b785ba4639d3d2559515d1872363088d89990b1d45cb1a17e31c5ca3e2fa1d579133103254678598ef36c204509462fc9d0cf1b628c2326d902236668bf4a426c8681851946c5f96224619650d47216196948b889708f962738a595f14b544b74ac2c6a68a6abe574a8849a9628ea1a3229a25c678bb14351c94ac214754440d4b129574bf6d412b36c518b117e94852d2b27625c588f12064e84e8970ef2dc3bc9309339d3315106d96e9597615a3bc958bf0c740d1f0bf1515642ce3c89517e598518ad17e8f99e09b19c568a198e12e2fd2b11f2dd0b654b5))))))
(br 119
(k 8 14 0x2c4538529c6276628ab162a9a7a2ac71a962ae38d2d272176b185d94b56c4f45d93b1572ad6f4ac146638b785b91613a63a9612b61cbb0b52bc274274c715eaba3e2760c534c52c9d15e958cf4fc55c176a6871a8213a94a561574ad53133094a56aba9628a0d2ada2e29694a51434c5aa9a95a8e28e6544f40ceb6a5652855d335d463a7614a2fa999512c65745a84892b13d58d7528a918274a507716e28cb50a31531c652a6614e334af08f1570a34b44f533294bb09d31c5741d4b51712ba4a53d0b9534850a30969765588b15e1562ec8f13a4aa3e8c8af92905ba4699899a9650c27c48d3318e9d93f075266252a5894891a6613a5794328c4cd3b1761426393f51d0d)
(br 115
(k 9 19 0xadabe232578a999e13944465a8e9985c9534fc9d85bc8c845a963998714b2de4b8a985c88c89754d332765bc22d4b25251872871a5a22c146ae93332627894b0e25cb79760ab08b1e6a999a3645a8b74fc1e48c98e8f848847c55d531d463847a522ae5fa3215e9da46052d71252a383a9512bd232be1629fa1a1623642b45895e0951626c97e11e2fc58ca74a40e65f88f31412d54caaa565d82d48f17631c23c428972bce30af4ccaf2ec538c512a9989110a6c841a529596f12b56c4a499a8614e6586599e19650c5691e1b22de5884894629c1dca988b33c36d292fd5f0ca9112bc5c82c57915e32cad0af46417629d4357c2c49488b17611625a4a89716a4a4af126958658e314e678418cd0aa91e20c5295e252498718af095364910950750e25883892238c569165faae057ab65f86595a2a64d92b05f8b918a2529989496222b4a129114e31191ca116568578d91ca5f8ad9e638d79066a56554488ad0853946384196715738caf1c41e69aa429f858c5088114e2944f09d92e5456727e2522b65549496b4d433caa92954c28458a9a4988c94612a2b4c383b94623c15a4991113c16e458934fc5111914b38c5698e15f2ec458498a52be2b46c89e28c2d58718e96815a518568af8765d8ee29639826a2b55f0b55347714c658a717127671ade2d62d6a592903aaaa9a8525352aaaf82ac958b71cc478b792620c5c436916a997e8fa361594cc4848daae0ea9188d829c58a366c84f57148cbf15306445aab68daae4eccf0cf51c1768d8c72bc59cad82fd1111156c9b1ae15b46d2b05d236256398b94642fd254fd03)
(br 143
(k 9 19 0x12e040a5a8d8ac89ea5a6399e4fc69d4b0cf4a446d6f0bb11609d52d290568d624c5347927a639ae19e1dc4ec59856c1ad60fc2986591e29a5ba9655c970a51550b516e1e57130ea58aa89695a20ca39394f452d2131c0e64ea6616e2c4bb1572aa578578772ac17e458af159159196a59331532fc97097116276728479572bc5d8ee29a4a4534972dc09d204b514a2ecc74640ee4b8cf2962524449a97e0a15349489497e5b8968a58aa8f24989731d1b38c0a728e2dcbb6dc2dc998ab14e51caf17e1560b72ed5317e38c13a8c95e4a5570172b1abe5cdb70bf2bc949462660a9ab2ab95d464aa92e12e2ac5d85f8bb2e494b0e1c654c94a7e17719e3b822d571461065793f2dc28ca70a32fc2c42c59125c26a3b8a6841a423345192d2dc678a712e2ae15f55d3527e5f8e68d9e613f564aa81465597e19e0ee2bc28c970912fcab0b908e28c6594eacb162aa62d0b0ab97291833d5709f2054d0cf51c25c2e23069c8bb1e642d59246c594723c167564ab0ab29ca594d2ae35ca3b4e29627252d59052b4ea38aaa6a0ea2745aa9a28e52c970ad07913a1ec478931d52315709195a4e54b2acc709105d8d62964798e1265f852d571572ac15aab97e5dc638ee29631d470639466b8b58bb1564b83b8a30a11466b89711e36e25c9a94708f4b4cf15515a6388e1a70ad5dc4728e57aa60cf15ea68ab27e18ea58a5aa621624cbf1532941d53546d03)
(k 9 20 0x2be99824267867a3212647a762fc5ccbfa668184789f16f0b509f5bd0b252718af071a1636d3b04eca723c4fa06111276bf8a18929110a51dc8f0a526c5682896f0d348459d2d2864f8a18a591e9ea162061a6afa566b842c8f3cc34c7997e3162e652c1266b8cb4645152d0629ae56d2140c869431c667a8e46c2422c4970e33ccbf943072a523cc2dd5b19633c3cc7289109d504aa9c6444554d92fc50c46ce328e998a091110d51c698a39c69589990d35c4e85d1531ccd714756c564ab16a14e4b8998b9a8e4f8a99362bc54456d530730cf1753d2825f8678a71ae51ccb0d909d96b33c6d94e0d30b622ccf296ad8a993627c5786c8ab0baac26786b89115a2a69ca7a5f812e5599e65a220d74452b24a19e2ce6c92b09a94155c53ab68da060791b65e4ad8a7394aa8cf1b263838c5f11b18e20c428730bf34ca70a71115c4bf8f323c13e638ae1b613627c2b44f8ab23c46d0359c9588d8c710a538ce1a657c658c72763cd4711b1a617e2ace32563cc6584885b0ce4f8ee0ea57c7985ca9213a6c8274f344432c6ca520ea6385f865aaa5392e15a1a6538538a18e619c27d03116b185388f31c798ba84e8ab44429d6b0cb0c5444568b55f42b4c75c424479879a224b99e0d311125c458930793649697e4a4b742d3f)))))
(br 157
(br 119
(br 135
(k 8 14 0x4645148ca6611e3993a5bc4645396f24ca888c886a5a51cbb564434668b918e54d1f0814a42664acbb13a0c2a3851c6b94a2b45b49d12b2929aa526d866878a722ba334a2a5232a8898a1612924e894a325542920e6b693a31caaa3ea589c8950954d49497128a434515192c41622e8a70a291750c13a8b8a72cc514b0a66252ae88b93335ca515d47c334a18a18a18a194e39923514539b64eae24a431c6684cd7127545162598294c71762b4644b092b2524e88535ca71762cc5bc9d15350c48d450b35846b92a0538e64e88b08f2ec5792918e8fb2a0aeb22584d71664a4918a8969255350cd0bb54c3454518e14e5c84a85da8a588569e2aa845c95ac2644888538b15c457854c2ed2b654698af28aa8895ad22e22c457a521722c4f13153d)
(k 9 16 0x162b98a72520ee99a4617627e0cd22cb78ee0f6a5ae62e69985cc772bc284c747c1232c4b383ba3e578b79332eca58c738c13329d2313338c6789998a102a892958451c998e319c2b2b394e15e738b198e126bb8bd9331594954748c5447192925621a4e89193311e588d74fc16b3a4bb24aab84345a97f1ae51d3317634cf3047873093214af07321a4f53329621a2945a9762c62d4c747d1909e98e34cb38b3ac628ea5886878a569f89e92b0539565d93d5ac428a51236545a93512b4b4d329627a63ade15127a5d85d8c527a558629552bd5710d2de2de156538909ae5d829cac9763984e93d31c2a2b7a4618e246b795d4fc5654b0bb23231c8b47d110478ce0ac83591e4e87b023c9d5d45bd9324427c53963335331cc4f4ad88b55c0d64e847c9d0ce4cc9e9060b15a49096339c2d258c8322c46423ca2a7a484b792b09556d2d07b1211574f52d15722cb19565d84f414a5d89e27a1aeb9ade3d8b787e04f20d3306287916299858a322c29e94725628ea18ce6984343a89d51c4e51f07507554c12aa993a1dd330b791e4e4558f1139434b10908672b611e998ee55c9598a32626655d531532ec5582952309d2b63989291e11e558ba92a17662ade9e95e8b88c852a5204aa663249593a2665a8678a73347316111938c58871ab6544628969171574653d12527e9484f55128e9181cc1cd6164c718284748e6c0854d1724a9c88699a4a5332bc56ca395127a17b514c189e97b51d2526a24a95892a5216714736c59d3d1d2969291955451910d1591194b567252162928254b18b19624195b45c1d25ac832c625ab9841a7a59d7f4cc4b48c88c9e22c24f4a2a4a24a94aae5d84a51913d1569292331d07))
(br 135
(br 131
(k 8 13 0x4357317347c61c54d1f2caa184aaaa232162435512aa14316528d1b095585350a34e5652c646c33d731655b45c8c74b44d427d4716294b0625a4d450ca2a32165435511762bd3511e21a4e8b90a331d1f058a3e4b42c4915555947c629551634349a8b694d464a19450af252c38a98a28a228ea18a1a6a8d85388f2b208729d1f18a9f99a15155495821aa891924c544a2a5a564bb12b2a2464c505daa20b514a28a40aa249852ac230228aa48528d7584a112b2c52936c2ca94969149133464911695145a48c8d8a525882ecb4a8a4d45b55d2aaa88b48b2a52638a88d59692a295821ccaa56b18b49512469a8b1aba2bc9493358424c5a4d71872c65152928e4649995908718e918164c5142554af3c53d)
(k 9 20 0x4a4294a294d22e6289319e2520a2aca132949266d894a966b86b94e0db25ab98c51454ccb31650b10679472c52d60c6695950c2bcb08f118a19331529045a522bcaaafe0cf18e39d7326a46414eb98c74b429d232cc61c48d7b195322a996123218e33c32e919ce246a385da32b88aea2e4d5431652e2050ae2a28c708196f19e10e5dafea9a5a5742945145d9262949d0a54b4b496f5fcc78c92228b86586daa60935fc81292575290529494a410a7289d15d142204574db2e294ac22e2488599e2464a891165c32d350b78b7ae214a5da5a3c4b0a866ba7a26629c24c67a3239c8b8a395916133451896896a8e8ca862960bb18a6d82cd3352d1912a6b8598c71290ca464e714745c0a351c39d1923c5789492e2b267858a2e658a592912d0994a4db12a6bae686815165432d352aa588a30b113ab2b220cb3352906b1552c455c2cc970a335c93049aa24b4bb024d2935d6f09d21a1226baca0972ca4996f0a335cc536c3344f8d742c17b584c397f15534ca194e17f2ae538b321c19cab8a336c40c668509761875154339c334738f116f25ccb17714616355c518b7aa2c88abaf65948b85c4bdb2aa18818459e20a32a2c4ade0a69464988b2ec654515712d2a1b0e1163c4519966b8539570c55fc6595e9ea562362522866793d29c0a333ca743413e7992969c19e49aee0b30a327cf35bc12e4fcf312933c5711b2ee27a50cf32b269c27d6f21c10d252b69732864f4cf165565470cd296166465592de2965684e88f1162e53d1294ace70cf05fd3d1594648115a27a56486992286564a517333a2b53517f4ace70f32bd53043a3214ab891113d2845c4d131c4d4a69392321191722845cca324c24cad1395bd4b17f0533065190e079116444c72e254426ac89712742baa88488aea6a285912225c42e840acaa98aea529e8644659024349535d1f))
(br 143
(k 9 20 0xacad20a3434b4ac6196b793f0cf46c35d5506795a3454b10d2de0ad1212047b13d50cc719625c5786b99e8b820ccf0930b657d634342c686a4651852858ccf434bb15125c09990667a1a578948b12b29f88f1512664e845c9711628c5d8af30e564ab0a315d2a2948972665c85793354c0a315e2884b926658ab2868d850d1b1d225266894851a3650959055a3668850a721a29f98e8383b8870cd1ae2ec8d8a990ecd94714e13f51c53ab225ca185a4c392e236538c38af5cc4ccd75bcf30732be2329f9353260ee22d6304ea3251899ade2d2232232ac9432dea99872ec1cc45a962724644f4a11191769098e1234fc5d94312e31ca596f26a9483b8b999e23c5645453f25cb786784f58c13ca582c5631dca30b78a30a31422544f07729d632ec1dcc7434464604909a11474641628c99229441d3566c274325532ba61d431471922a22ed432b465c659435bd1b39c11b39d3313f2366788709127c13e29688ade2aa13ea58a5ade13ec38b58869195fc799554fd5916f46c41c52c9f24ca192e08f2c4b78b7a7a2de9089716350c604b7843aa213e21d6356459c7396f2868d9762222ee13941c79ac6cd820ca3b368d89c9260b125c9ca7e12e4d49093905d89e60c9cac612299ab211125c5595930e48cb9ade5788684ea222ba9493514a16a275592422de52d3d0870974842e51b13d2947b05aa9a5949ea320f216a9088892116546c870a516a394908bb46458c3955d4f56d31ce3)
(br 131
(br 103
(k 8 14 0xe910d1d28c929096a1a9a8569ae25213a8c98a10e18a51a4a2523c424d0d0e62ae0f145c9295eb185c8ad1622d46710d12a16ab084391727445d451674a4bb09aa1a1768b91924a4586689916a274c720c8d85c86390206758c19c96a062863a51b0b190263abe0ea15e2e8d790228a63899a6a4184cc8324c0bb58c2b4c720646d2d0a34a421abf9294d445d3961c11e5d85dac640c8da8e23846d51086a5a2ca51519252495470914d40874d43913908351c434bb125232488ba5894116b0bb4a48d846cbb2b411659d2d22eb1814686976ac88da6a12d5442751911960492a8e409ce0ea0eabf97f21a3a52d24a0a32ec66a660a68d8749224085d95a4e4434749590868e95fc48a5a9a8458969466b861c999035fc8d8d75acab)
(br 87
(k 8 16 0x48c95899a322d29293a59451cb10832ec554c51b20bb1dd5146c40c29d1b1192369994616216224477146122246519b22742c428c9129c5da1a14a162a3823cb118aad8589b2146232ac899544f10ab1253c43c4a893348c3c48f4f45fc9e9694a422e564c51174f456cd90ab1af39d33252a989189188e54c8d9260993645093d13d29c4f49d31c10d1dcb4a5a16720c464b10951dc1dc9746c2ea59462a32ac8a38a54a40bb5fc43ab29284b4f11192ed3d04a8b3a7a278c713e1dca393948ce3)
(k 9 18 0x10e278c70c71232ec58d1b1b24f48594750c40c78a7a2c6949191295143a51b2ec2ec8d9620d66c831c8112e5389191b14ea8881881a325154709718e858ce1671653a4bb0aa97628cb114729c3a551167364464a88f117b4a53d09e98e85a5a13d24a5d88193a172638a39b227a434a71195444950b56446c46cd906da4a464c50870a731c4ba521ce40c63ab614e25c6ba66232a885553542c15512a5892e12e3b8948d9142738b915a2b22b2668b91d2284a70b115121c8596a35c4f0b50589ce4584198e162558438951624e8588d72aa51c4985d0f22542d4db22e5649717d3f10d2661d50d28c28c48d0d3642668692542c53862833a1a5d8146629e22ecab0a320636c9d0c528e176464629255a42ed332165454505d8a3a061a84e8c528c85832ca34cd6105d9230d4e3159068aa25d8a889f866a66868ab163514334f13145389fa162c6176999c63b8929191463649198e18a18e8595126638cb905c9d21e4529691411425a4db19a15f58c1c4c50932e4a34a49f06db0e28c46ca38bb24656428c4b88da8e2f6236b2896aa224a4a53d2ecdb57c46441892892a7a1b28d85da524e55f15925c57c9ea466389184f468d4748c2ce96ab61ae2b65d8c51753652514746d5f40c40d3315916910666cc19732bea38c90a9897494db4fc68c554a3b062e629251d1b54440d5b0bb2069e886a1618e46c4f48328e25cb9a2e25a2b65cd194cc45d390558a512e519471035642ac871c62aa5889e9b6928718aaaa256c2c24f45ca8e2c25d8a296156d03078ab6518b095146c5ccba9674cc27a5d8e331d2363c8f)))
(k 9 16 0x17f0a18a1afea394e2365542aa8d85296713e8c94351c36d0d38c24aa58d327e858b39192fe2bc4fa062b60c3a8e28ea5a367188c88ca8e818658e342ca199e26628625a25211e90894abeaba7a43431ca184a4a2abe06491e33ac2ab82b4b091eb785696127c25c5c8ad17667a4a04f8ab09f5bd5725c5da568593f1471192b652433692856c934855733c18e969255fc9582892d099a8e4789a92d33d5f12b1262564955725a4f89692b4fd0335c5cc8c85790d38ca188c91e18e588db15e485472de24a28e86a7e27e38c2d27195e1c6b7ace10d2cecb862a3224a7199611e28e28e5448f4647196f0c733d4346c2bc29c579490cb5bc494e346c9ea6626610d4fce327a50cf3045a7e24657a5619e48c8d823d1911933c9f9ae0a0acea29664ad0339c2ccad8cb2860af2fe246ad85585d92e166bf94e819732864788194708c96916681ab24442b2b39965cc32d5b0ad2b2a199e14e6984789295b1215cd6f13f4648d90d015ab3a7a56d6f08b5fc4649e8ad33cb311b26656c9e8a291b33ccb0c717623c8da867393d30e63c679212ecb182c2c791ea5823d4b30e1cebfa0634c25a4198729663852c8f5bc2c2a59191d248465a7e0c720692832a1a11631d1908334ca193e6b835c9f4ad17)))))
(br 177
(br 119
(br 131
(k 8 15 0x5646795f29a9689694327aa381167385da8e718a38409b6a695f19e2824a9765ac33ca6ab6a1a4254c8784fc5d9c636d2514345c34c4c84d99e136ca97d04da42a68ada8254c2924d87345c24aa484295e39c87ad628228e45d2d11727a32aac94728a8c896a9a0b618a254e710614e698af0d315eaaa4228e929769984f46292612a9984a9761a6ad9450a55045455324a2662c5174ac29c628514e70a151c2bcc51252c48704ea7a3149909c95e8b8265a709926c26c57a2e5ad3312d57d23)
(k 9 21 0x272544ab862a462ec6bade14eae8aaa722de90857aae9e85d8aaade9a81625185185ba569e8c75bd4b13d13d55d490c551c4f54304e83152b2bc122919a631c9c848c4eb2a1a6528c74849aa7a51c67a7e0aaa46538ab9c629a5d8cf28e968a585c92b2960b94f52312b246559461565782acaf38c2bca5aa61720ee5582b495b1645895aa65a8c58ab851286254e313d5bca985a99116e5889e953564bb14326a2729e8aaa4663a3e13351ca6949052ace5d4a2a7a0af28e91a4249496891abe52cab829d5115155cada56053a7a24d2326638d3f048d2b0f34b499b1615e27451cbb17555c9faa615e2d4294bb1534cca59c624663a3e8c8a8851a6605309b4cd232d622c5d8c751ca594327e1ce2464b44d4f30e34e49f8ee2ea6b93313329ca18a18e331d1f0b10d70a748ca3a6652c52d3f28633a1a14347c47d47079a6633c730b75bc4cc6712b19aab8275331192861f8b708f96e22c5582049529c4cc6693e7986713311919c929622663348fa565d848c9594b19c79849a863144649285fa865154734c23e51d2d1474e4918aba5617654d332bd170358c506b14d26a49833454cf12e24996f3153d13d29d2b22e12b0438934456f162136539934f523088a46464a1a8e06db2625636d6f4f52d0a3051936869610930519266da324f4a688bafe50c39d6b06709ea9a5bcaf9352dc539174ad330a38b617252c4e8d61721775bd3d16a10e668af14b2de4ea563162d48b14b31c52d0d47d0f))
(br 135
(br 158
(k 9 16 0xb38af16e2ce7388197e2061ce40c9b1b6838b894532c2ee918aa9492a208724d61195222b7aa615316e88ade4e8439e25143c5435c41ae858b8aa6af8b08669260caaee499333c417f52c554f124c66aa616e85a9a958ac85155929ca98af4645ccaf855c9194d58461d691432deaf9654ad3505c4afa4653840d232cc6b94331c48c4d4529ae2bc6586b92336461c958d71652142fe49a962aea296f28429a51573065a8ab29572c4514628cd091ae65946c94a10e58ae219a29ab688512326a55d950c519a2b54914b1b633491aca19aa29e294834c34c815141ae858e628a1b23982cc6125636c9d5bc0d728a50b2628a58a5210a514728a894a5c8c710b1110b9091564d10b96449490a365a50b889d51457d2318e107515472a681a5a29a2563992314b08b32248cb2b164e820e8192317f5748b0d72de41cbfa56a985bd2b2465c52914329640cc7045851a8624cc719a07340c9d0d74a50b08132d1f)
(k 9 18 0x2a631cd12ce126344cd4d44a5470aca6a9f8498d14cc5654308b5cc2ae8d929079a6aa394b2462529f9432fca6859cbf18b19354c8d8e617e35d6f0b12de56842c8d90e2a23446b95928c850b5aa629c63a065cd2d0b2a664fc21c678669e69a94d18b5cd1110b2ae57c59c9f96d4a459d53066a6a5553316126aa594319106dac2335350b0a52a5a9a2522ca4d4db322252a5a921955b45b571053a92645651670c55255515529610e52d512c29a83225b99a23e4385890b18a6d8738a9a3ea58d70c89436556753459ca5a2e888525292a24cc858a713559d451332ce133162c896711f46d810c4ace5c4aa899b2235aa4ade2ce81a5a958998b29335244a4aca8a2ce2ce94894a66585472860cd4cd3f094a66918998a6a3650c5654947c27e94894a925152b41c40c54cb38565652751f05a93a29d3f0a9b02a8859d470a6a5a8f9432c409d54d1f0b124c53a562ca47ca194531414636d8128a0d736d5d0db3c41ceae9622926685887515e28a2e432cf116659ca723e275594cc1466b85ba3e32ca38c71071aec186b98321c18e308f10b31c43148136c60c9594b2c4538a484989d5b4b284ea8a5f82c4793342566d9332922ca588b2a96335910c5a664ac8d94b0af36d674a5191490b0a3628e3ccbf1ae36ca5a6a28e0a3534a2a0e29c6ba660db0a335d3346409b335491628b854d4506ba3e36c5896515e1b699a9a2d22cea8a6a9589583aa6a4cd230244a759c6786545157113e45c32ccf59cc1ade196ac89f98f1935644cd8318322e4cc67ace2a22cea29492b250d6f1cc59c679592144cc2c54736d2d0a313e2c452d6514b2944ad3514b6b4464b689aac2c186585296252c28c8559c172a88529625f88384fa8e162738bf18e35cdb0830cf204cd4a50d))
(br 143
(br 129
(k 8 13 0x2b20995453528e4f41ac4fd4b1762bd531392be4d41269ea16272b5835aa652cc70c72a62a63d8539e618eab8cb2ac20e2beaba7a14e11621d8721c678a713eab853996558659812d2438a999eab8ab94e35d3506595629c83a7e10e55c3cd490e6798b29ae2ae539234f413a45a0e52c41d3f2e43cca99072bc2642754d29652424c5d8a71569e814e2996b4b48108103f24d3505321cc762c15657c2be5555712161cbf0a72bc63a6a20e4ac4b4ab26aa68438cf52c09094e33d2d15e2394b51d1b)
(br 113
(k 8 14 0x1cc28651c9d2fd1b0e711b0e62ac4e97e26a5b89f36422c5cccf08b0ee5f89f14d2dcb502fc8722c17f0dc8b09e2de399ce10e4f89596e4fd4b0a38b108b12a908a389f26aac8ee2de9e83ba0e28641c4a8ab0ab27c871571574d455d4727a5bcb72ec23616211b39c952ec558ee13e13e398830ab976a68b79325b83999e998798a390628ec39160bb51c8312224c470cf30e19e51c8341c2ec0a2b892920cb708311646c9585db0e28e9c90e20e2dd730f310e10e42956073122bb97e5785288588321c4e4272b5ae212d46c8718750c4e4b70c193e8ca96132222568d10b2a225c49d14a30e52c859429e84f84193a13a5c84f8752b451cba83aaaa1022e4851794d4a1484c7)
(br 115
(k 9 18 0x1531160ee5189588b1cc4344ad5352c2ec5185daa69981dd6707728c9588b12b52c4d4bf15331e28c28d772be39a36029d1b14a2ac6599a3994b11b14a24446d530bf4345589599a4582e4bf18f0ad46ccf2ce19ea988d9331dc0da5c8a108732cb11670ee56ca728c4d5112459b25a999290528ad46d531912425cc9e9e614e1ec54c4f44ab16799075641dc26a3ba3654c9322e2a69182ee2b453a5a24d1b0b145c43a5614e21d432ec4f15b12d03b9e620d0d17148c4ac43a865d8538958be28c9d09597655828d0d25648c8b12b13d48d290a352c29c5f8c0a6a484aa896a9a17ea585aa520bb4d429a2792626a5fa5650d1b61c48cb58cb2a617348cbb041cb997662cad8ee146558b30ab29c65a6650c54d4b02b53529a52c968ee2dc2ce96a0e15a53a360398934d44d55346ca183b91b52c1dc872fd6f08b08b32c5ccf30588ab22c4e8bf14e159430949165ba7e286286278a188b17c5985693d52c2b4508909068d857496a364fc4453d1dcc7)
(k 8 20 0x1654a43a4c750c998a19760ee2ad2b1d212a3b89e6796722e27a538b713e5d94b27e15f296568908a18734f4d708127a3584f9a210e3b852d3d24cc717e0ee31c0acd70cf4342fd1b16e4585688714e51a162bc17e31d2d04715f5ac678a710e2be5195b0af98e33c21c5395945cbb1472d65f863a36a1857c8d98e2524f4a395727e2bd6b2b6418968a31674a41cc8b2de46c4849e8af8b58b6a194931ca393f42ca9856ccf14629a33cbb236998c385197e10e5da561a291a0e0a3256538b713e4fc28e4344352b28c5793312d15f51c57d2b2668da0e09a9464ac872ac28cd732c2b48d89990d15e274a9856a36af84d4950bb61c29ca33441534cca385ca86af92946422c5c96f4f413a9f84f9764644f48c95e076518b60d60af1dc8b09fab62dae614612a45caf05d8af1dd570bb0772bc8708c92127a5d91b29c0e64e8b79466b95612a2644f81dcaf2446689d04c9471dc2555313e5193f2fcf3))))
(br 159
(k 9 18 0x6b8b99192fe59caa9490b14f4335212b6444a19ce0cf26c18a798d919e5f817e929e62e629279a521b2a18cf0e94ccd703a49b0ce31cd717e48cad94e8b8e304b49b31c9a88713e10d31c8893529c4f533067a5a14ea1a4248c21c538672fc2fcb710d17e8ba161260f12de859192fc6ba561b620c4a419a358719b64193e2528583583c50b27c4ac6d894a160a136ce320c20c4f10b21c8b11731e51d7306b90699825229ab58b5b067187192554c8b9064acaf063a8642d5f04595e24295895a66738ad9530db50c8597e27214292842c5fab635d2905ba5256c999475cc14e4189d3c44896f42c2d2af94d155564b295b2c427a64c834a49c8ada8e13d3c45ba66968948bf1720852e44a89929c1ae4285f275490f12ea4f4ac89990b2562f89584e96e5f8a3a726c89992b2b6579a683856c858968e74f467a224d49285f90b28e32d2312517e8b86c8c1a7a45ca392d41c0d754c5394d0e91caac9234f427c918c519635d4746503)
(br 131
(br 103
(k 8 14 0x286a389e8e312d50c10239d43504a9a4224250d390b3a5a858bb14624c628b5aca31d4328a286ab9534a41a624d2902bc74a5a19d0d20c16a418950af34d210bb39c51c94ae699851cd31ae266ad95702ca664346b90640c2faa3aa657c5fa4a14714750c176a3a1a968a28a995a948ada6617e92a3610b5645f4565612929989095950c56c56d332362ec930b2aae54c4845052d17552533141514a18628cd28a18a908b14a4485252044cc59d7b31656ca191b51d17)
(k 9 16 0x1430a34ac5b82dc518b790e959a6286a3865a362862ec6c91b14342cc712922e5385d94328e12b22ca39430bb21c2525d94e8d9ce15528651d1b1a60a12ecc711b3648590627a464595292b255c959552a627aa88b98832aaa2862863aaa3a53948c42c2d9291062829188598e45ca18a1842c2952950cc714619651463a462162ed2b0c528e3650357c48d3327c2a66992b15314139d1b2b223628e9692527a2d62a68d8cb09f2ed3308691b534a9a560991769e84ca6651d231471212cea993d25661d296bc8b86991b1ce24a4cca9896862a828db064ac4b52312d15548c48d2512546c9593224646439c9e976364604934ac56c4f4bb48c71a822ce56c428bb19a99871ab2ca84e8f12b64cc71899a3623696890a8e236868a3a32a684cc36541654b484ac8d90648d5b1331dc20d4745d8f13d0504a8b2aad8cb48c4f465a520c7a1a3a94d25218c3ba660ee8b953151117504a496b2a62a694a5615129248425462a824a4e72fe1dc2555346d6f2bc4aca989292d06ca829489594651432d4712b28e56c8b46c1cc32c94946918a3822cafa8e5151b2720a746c43a563386686c8cd1cc78aae2521e2a089c94727a27494a461266552b11b45caf11b10b28eaf84a4a3256b795711b22d4309d10b28e2529193924225642d1724ca294909d5052b3064a41a55f0caa56ad91718b2de19d4712b09e8e64883aa8e4e5234b42444349512522e48c1e232a522463a8952644ac5bc73274d90a89294ac4ad2322e579a623627256d23256246a093d40cbf))
(k 9 19 0xc749450d5725240c99881a564348c9ae48c40cf316e46c0c714755d2542c959032464f840d232bc51cbf038c1c65fa4a32c7494346d470569768590333c27c14e8589b12b57cd30b72fe52c0c54642dd2b52c338c726614e74896a42af8bb35c11935d5f40c2565b850d6525251c2169596e1263d9a612656c7310b3cc3cd030d955c2069694125650c9494746cbf09c8ada9650c5f8a19ae51d2514b1d2a4885943434cf0f30f32fc5995e8b815528695850a525d94719617653a361554ad3304e8ce60c4a4a745c35c59a061331172cc52459ace8c891a7a06455159c49b1e4a51b21a176af90625259d1714e958554a3896895a6a524a3ace8d9c6578a08b3a560c89432ed1b22eafafe21ab789182bd2314728d0d0a095e8b8948a489598a7494712b59c252a08b292151c5055d4644ac4ad355542be39917146a18a99231492ce50d47048a5aa282ac914d4a08b38e34ad0d46c3146c93d40cbf0524a2941266749210912869aa3644425a2ed1b2864e4948f34349e90333ce7))))))
(br 162
(br 135
(k 9 20 0xa89351711714cc4b55129a6d89a885ae245ca696159c216b8aca0c5595392960a5176102628b6881274589b6132a486d9492fc658b2a9610266a522ae153284d7103266b896162d0b585032a652d6716135ca4a662665dafe55d170932fc2ca6dae614b216949960e75c5430d713f28e819731e609b35d3305c9ae5d81a62ed9359d0b0c3852b2642cb7ae2216afa8620665a5a30e34d3908b8870e731c5fa862e6538db1612865990304fccd45ccb48c624b086558917318739c39d7f292b8aa605b97f54c53ae213a4caca087594b8a162fe16e6b8a99ce2caa189caae32d171730a5162b294919655d294ad3d1530949b6a893329a13a26aa88c5524a391714b48c4a4a4a722562ed2d149584aa834d3925aa187982952b1362c55312b0d117f544bca5a998999b6162948958b14e4286968a89ce9185249d52d3d3bc17e9182853536c33c6d947266968a485d8810bb524589b69482de968cb5442f258a520a8a5a4a51b1294aca197616219a9489f1769984085fa36252958872be266a394d3142d69685889b4cccf59c0f1594a9a4627e739492ae13a4a4ca9234ac81857d234b4595430cf4cd3d1232be51ca693304da6667ab28388d859cb14b4a588ba5648c54c26436d4d4acac8aca46a889684b50746c2ed23272a382552d13233c65858a2e196524b988bace668b08669a2c1829c6b8cb59c4c94d4ac4ac779671962566b9b6292a5a66868b58a3a36176a98c198150c0bb535670bb36d2b05da8ebc8a181923148714a5d8bf12d2c45385899eb3983147564a5aca0db5453f1511764acb38db2966042c4f10f1335290cb14719668879ae63c4a585da865453d09e93a604688931e20730ce4e9222ba6986999a16626c6599e09d2542c28d8d33349e94e17d1671ccbc96527446ccd0cd32c6996214a17d344952ca36c668818e70a5594b10cd27cbb4cd19)
(br 139
(k 9 18 0x14b216a189e91939c8184b8cd0cd2145099624a464948459614f41024e8d34cc2cd0314331cd70d320635c40d47236838638858589ce21663a861dc5b816273a8640ca704f4d912e5390b1033347985096e162739961a65545853d41c26614a818914f4d74fc2546b840d5941c1a64aace23249491965252a1832d2515941c2ed6721c59c59cd34ac3cc5bd2b1432cc584a188c9e60b75bd2b35c2dc42cd359c394cb52c434958d31a24648199a4f859c1ad4b26c21c3c8bb1dc65cb10f3103364d10cb29c7327e15b286a59ce14b1e69285fcf34cc9715742c4cc5956135c1ae999232865d86b98e15f4ccac94714b1594cd8f27e342294aca4a0b13953924681a7a1962c46684589535c364e7434176ad82c4a59e632c73a6610356d472521766b850cf31ce35d3d15b4fd191430bb48c9991b0ad9332ec6b89e92d51c25d3f27281a0e4784888112621a1768c868a7a2cebe88c92d564950d11e45c44f4bb3342ec50c869071964096226624c4aa72266119494b10bb2669e92d2722e8ad84ccd32ae56c8191b41c65a8e67835d4312e48c1b29292d27e8582c52b28619e4baae1b21b2256949ce3cc8586592e33d1b0859b213d595290d916e42d2b0d948c12633d532be51c35cb3a964fd2d0710734b4a50b2932a49a604c9b22749fab613a969390910a54946893915b48cb0a7a23685a065f81161953452d4f42860da94b0e58976116a58b69432c24f44ace72922c206b0f6a58b7a561424aa662666789ea523985f84f95b4ad571431ce14d4b4a191925450c9996225a959764e82967394922ccd13327a26652c5553d4b452ca10b9142126a4a52292628b134cef)
(br 131
(k 9 16 0x57c63a5209f4a4bb0a497e0d92fd870795bc25d574ad0b2a62aea3903051d0b206968d332a2ac32d7d42c4356510b13a3654128e097544b09295352b26a9f8b3860451cb14342825d9d25649ea5a4e4aa85d434d0b4fc6693d1de95a662a61b236c678e351c36458a0610e1574a4bf2ea1a62ecdb27a958af96f1492fd0b1471734a49ea661a627251caaa6628ea9ab2928bf89f1ae40c275530778b38cd2b219ccf4cc9f9570d3176ad859ccf0cf4cc27d4d27e4f4afa06a382c44fa524cd4346434c818284d318e1761a69c91e4ad290176aa90321c8f1814ad950830cd4e4990bb0e94a4654aa98e4f8698ef12b27cab0b7a5640c40d3912d4a4a39572fc1d29c89c8d940c2655519755c42cc70e90b112c4e4c52866a422ca199a11e334aeaaa4d4bb57d23048a4a1229694109fa9a4a423c96abe1d2678594971b2574bf0479062fccd51c51c6292914d0974a4a0a7e17e6c8aa99a9584796709291e286b38cd15548d5f0a715f23c25a4d99e29457ca117f12d33cb108f504e92ed1b)
(k 9 14 0x1b214e9e97e4ac1ce9295155ca38c712313f18e738126948ab2be9192d2ae7789f86b8a39a62ec2c4e9266778a39e69586b8b999e539222744b9aea392b2ae2fc51d231410cf29c4d89f13d2465f8a391e14a29cd70cf32d3f40d190e3097176738638e71de35d3f19e1de9989f92b14739c4cc4cd3f176969e6868274e32920ee79862a0612540cd905f8b329255cf314738c5d99e1c625243492a8e33cc70bfa8612326c7194317f28e9289694357c8f25618a33a5639895a9640c9d15733416250d573642742c44c92922d470b88e64a5672fc1ca116a397e18e718cb28667849471ae24348c8b8a5617e38c25d2b0cea32232ca99a524aaaa22f24943350d1d2555414fce746c48c699032920d94351b25216524c16e699b2524294cb17740d2b13d2b62529f84f8a09ca7198e1c651d5714b28e288438e95bc5fa4a50c4953d09f4d44953314714727caf8bf4b4949ae27a17e4f440a522862e52d33d0b))))
(br 172
(br 143
(br 113
(k 7 12 0x14728613a2d432cf32722acaaa6613a2162ac2868593d3cc32d5510b5c4974fc3cd5725a274a3a9614726aab96a2e29c8a39572724f5870790975c473832cbfa96a3827d0b3cc2c45aaaa20e9ca7e4589f8919712aa23279a66246a384fc972de0853ccab54caf09096a13e5c8a531c4d45ccaf13a8c95516f2ce96a6631c4394330e51c2667992d0a9a7ab2896ae218aa689eb2a49448d3555cbb)
(br 134
(k 6 10 0xad9e61e645855a469f89fade18e1e6458a342c17356c91ade50cbb08b4d48b4fc4e95150c50cbb0b5a7e0b12553554c3cccb24687824ab98d117e25d4327e42d4b)
(k 9 20 0x5540c40c852862665a8a693527a51ca19762a22b69993a26a2744d4b543c2442d49727a9f8121295872ae4fd43156272ad94b0a5aca4f4528a5a424e50309193a222a193f2724f41d441c8190a68b323322728896a6384cc40c9f28ca385184ea667987984ea6a8785883893a146328852441624849993a52c2749f09d2068592e21e39c859031193ccb510f26a56c56c8ca662aec3873a5a22e13eaf95b232484928a8a664b44b54940cbb057a0e13327a484af12eb99353cc23299996ab8465511194b47989d39c2e65d9de25a4f50b17361c9f899a4629a4d44e58712e0915e48caa22721734d5511a24848c89d24aab8644bb27210714e23cbb55c79a7a09ca0e2ce3b851ae6578a894e15e9e8baaae32e4ba6613e1928c93d10732e4885aa729f89989fa5aa4a060679968b95712e39c77a96558b285c9652146c8790ea27a2ae27a87a864fc9189712352c4d427d4b27a8193a102484484b92225298ec5827e83a8612e7385b9170b8a32739551a241d3312d1334654b05d0ea1764382668cad64f450d350a8a86464bb33c4cd4b43c4cc2b62ad3311625c27aab9768c93513d13d165464bb04a8d12ed351774cc4cc255355ad0f06b156554ada7e798aa85da7a13aab95106b0bb2ae43d3d2aa27a96b66156908ae857a665552506498ea582aca58bb1ad490ae92d2eca5a8e18e2ae879552ee2aa838f34d4594a49752aa0d15245fa5a25a928bb8b58ab41c5d8f34d4a38ab9332ba5453d09a97ead851c9152c4708b1560bf5ac244ab296359552b69fa06a980b743cb5a6613345d5b1567784e55b05da924f4325712aa4e423d0f4cc32487aa673841d3332c494a493521e858968ab12d12d21ea980d6a9976cd8b330625ac5a7a156444cb08789f3456b10f2fc4d427d5742c29c5fab609d55c9c8ab0af54cadae67989997319631c4ccef52d6f)))
(br 139
(k 9 17 0x838cea721028c93f2de42d21083a8e28e485430b0a8e9c8a3ade282ad89c9b291840c6c8879a631c574bb10339457881881aa6176558c74e42cc9d0e72ca40d3f48caba7a2062caa186c881ab62deb295552c52ca1a9224217ea1a1614b214b789717631cae8af0ef55d4709116212eab86797615357479ade2bc55cb4a069e8638b985facaa9891ade55c4f54316552c2eca58d318ea3a72928838879231231d269a8e246ab93f0ef0f31a63bc5da7a36467aa61e60af11e799072ec9f88b18ead8a3a961362b61729f82755b2e624c8f2fe5f8bb54c63a7a27e53829d5b20e32d4715333d0316715741c9f863ab6065a06c58c74f434d0d29685a5a05aa92778d12c21493bd550912aa0cf0f32bc9f9562cc2ad5b62ca18ef16521e21e818409ca5542be4e9762aa2cc950a515639469a7221e5cac216630677aa619643c655672e62cc2ecad8cb39c2e6aa9953bc2ad655bd3d0528594af2c262a7250ca48b78c6a825953d047a72a39750578bb23c162244af54c244f15541765556f1e213a5ca5a8384e8ba90f204648bb17515b0d6728ad92a176324c506893a315655f4584b90cf1763946985590727c50c83a7e0c532cbe95e43c13a59462afa2e2ba8c958431435887a7a2c4b919517277b1621e27a654be95d3bcba96518b41d530c515b4b45a85890f594f146533)
(br 145
(k 9 16 0x3649ea0e32c6d81729ea0e56c99a0642c43d3f12d3bc39cb786995718e2fc5785889e93a27c598af17e81abe10b18e31681ae223273a7e1ca162aa85babe41c9c87395f50c86a1e0e3125275710af09d39cb118a778a213e14e13e27a4784f8ee31d0757c57caf0a32fc4f4af91921a40d3f15f27e4644649320e778838838819964b431c57ca730e5dca3ae65953d0d94350f0c721a40c17e57c31cb34f4a1a1e2e643c56d2d3bcab85d9532665444f95f21e17616140d0f25a9e94312109520448aaa83b2a3a855caf0cfb2a8389f11120e7785f88c82ea2252cef51c0e34d5952724f492854c47a0e2fce71471951114f49aab631ca59de42d6f13d28642c17eb3a069f85c450c39d3f6553d1951954f50743c2069e95b24a50c8c8a1a1620e4b48c90351c43d3f18e15e77abe438133594969572ec5f89f03bade1dd6f2f622c998b7aa65789f2ae9c869abe8390b05ccbb57c42cbf14e26657a0631c3249c9113bcab)
(k 9 19 0x10d2a6b996743cad8b39a656c73a1a38c798ef0cb4f53f13f52c54d03063a162ac678bb0c1a8e7190f41c41c2820f14b4d341c79a8e52c55c51c7195515554ca1a0e39c778f34fc555034842a63450f07194328e90a0e4353902dc63a1641c0b138d3f56ca9a1a40c50c50d0b20690a6a16f15516f2a62056713a325951d4a195b1792ac31440c9d1951d561055495156428b113a2e54d16133d2141c41d490b3907172c99534f533054c7995510f40d3d04890f1e69e879a669f827a3ccbf4fc4f4cf2ae16687a16968ef4441a62a613a2c423c7513d2ed830c92ac5249f04895623c69a722726785c8cf1462c5474ccaf84e455a662fcafab683851c67a6656c57cc742ca5885a869289f8838a98db51c7194b1de3cd2d28628e54d0f0a9a0e928af86795f2a6818af8719433cd470cf4fc3cc2e450c9d3945a8a1b2a1e6b28738cf16b50c53873976b38789968789e92d14b4945f55f0b525a4f50f17325a2a673b2a2aeba9de21e2ce1dea38c913e2ca274a9a1e2a69fb061622ca43c9117221e4e84a95e27c4945947512a5d99e27e13a5784f4af2ec59ccf2ad074cd19))))
(br 107
(br 182
(k 9 21 0x4fc798528bb50d1705fa7e5250f0bf22e43d0b4a417634d0b2964448c90303c5034653f13d0a9a7aa190b25287836424d031032ec67aa656c34cf309319ea587990319e29c23cc7176a3886a168ba5a22e0db41d2913f4f4af96f176b9894aae252968cb13f39c888bd9dea18f312d15f4f4a0a16063a8642c2e69e9a68b91952c4f43154b40d2108b9391652e25353d0c751c0a54f4c744441c88ade1d22fc5195113f31455d654a5430ab8ba95d2d263890a969e839856a9627a5d8bf0c743d2d42c13a9f9e60574bb43cc996b2522d696a8631c2ad6f1432d69f94b54c0a352cb928e126638b585298e22e2942954b08b146274488a114a4984b8b9aaeb5aa61422e5474f454d3f27281a3e1021b247c28cbb2164a4a11921b21464a428c6d976508508f219220438921274c508f94710242ca15541465543c8ea254ad1ca11610e25c550d31463a83a8a30d914b28c28c5392e628e50752849902a9423c85195a0ef21e4097612e12e40850ade2ec2045fa0636c1321de40a7a10e9098a20647ce52742d0ab1021b2538538f10972ac990b392a4846d9760990ce9e94b1b64841d5750672ca5f89692a3949d12117643cad1a4504324ab1172caa98a09514345d51917528443c568bb0645654b49e919274650a11542844c8ad5542ac2049d13d2b49513d2a62ace524419ca58a589d1e24848b10f2524849709084ea7a4b939296ab89e89721e484a0a7e18a4a4408a593a364a309310b22c1c49109d1e4364811211211e4a134c3c43c55f40c0814f49493943c77838a420ba0ee51a3e5d94a10f2062d669a7a13a5d82ec811269083892e2964881cd0f21a57ca38a492d41c818399de27ca3038a3e11694869a165f84f94d12127a3984654b06559c9eaca29aba888aaa394872e52b)
(br 82
(k 8 12 0x1e611f28e798ef46486abe51c9f8889de27a28d1f1761ce86a56232a8a668caa64348f95711952d6554d3d26a2664a5612be4fc4cd4b4ad0f090a5655c5d8698bb50c87895a3e264a32522ac4d89a8ee1a64789f4cd070c8a5656c928a994128e8c8a9a3e818a19e645a8613a95890a6669850cd319623d4b08b11e3389f91f2b68185753d08f54ca5a1e27a27a4a54b2b6638879768b84ac87a6608b57ca595723e2fd430c712e50cae89994322e5d82852952c5f894a3e9e8698bf51d0b)
(br 92
(k 8 18 0x11f4f44852b55499892a92574464a8895a420a322c28ea493a928a889fa4a94afa08babe4fc879295f44f9ca13d2169285d53d4b4a896f25a4295112b50ca592127e47c92aaa2ea9984ea5223e43c8b894a9642c5ad4339446447c8713d4944cc9e9462c254450a5209d324428b722210a49a4262b2a09d22e728bb08542c2229590d23229628d290850e28f84f48523e43815481081215213141175cc94a7a39c27aa88a8aea8f9192224b46505a478a7a27e45d2123e4348525aaaa9a2322668f8a389e89f4cd0711f44433c88a0614d4cc9f8bf0c5126a5a2e2ae1028b9472561d28f84b97e12e99a16b2828d0f24a24481848a221763890b05084090e2acbb12b20642ca719e368499290da13d43c5fa1633c9903383120445872926146146498bb244ad0949261464c9210cf06b264908359464588f9070aba3e818f124a20e9086790f0e68590e06922c7127535)
(br 192
(k 8 16 0x4349512912923e494d918e2ac991e23a441c8b90b12b29626aa4a1e14622d1f2842ec6395a1421423a9922162968b8b7a664448788b9252164452b04e9e25451912b22e2668891954c2ec5585d4c889d54ca31d28f86d8bf12a869220872042426289094648433a6a3a88b91f11f4849caaa18a11e25c7549420441ca31b64e883847a162aa8791712125a8f8ba5084b43a94214240862a420a14949d1d2428285212224d48792d13321e364204a14ac21a6c8868a125a4ea3e4a823c4e8ea5f419c810ba48843c750518ea8f83aa164a42895a23e2323654b14611f28d3309143c2749718e648aa11712243ca112e12111e4a46d8929d2509760c52849918e1024a4e512b29623e438bf1226c8489920871025d85d8e61ca488850ea5686d8bf0baa3242d4b08691752d3323e22e21a9692a17d584968b0a6a26a585252825352127469)
(k 9 17 0x814949a85f8db1c43643892a26a484c92743c85592107127428c559920974846d9021b21028892a10a3c98a1920e24e8792b40c521c730873253f24a4b4a193d2224a40e48715c25c4aa6a10a2ec630730870e4949261173149f1332c224a45d3d08fad24853511f1768888b8438a343c92a5240885824d292164391f10b0f29e89491f2864b4929461a628d2113d09d42cdb1d4a109506d8ea0ea5d83092a18e3c8c5284154254c52045042284d0aa1d4d90c51762325391f25a4844a8629564285399213d31c3a4bb0c71e4ad0438f14a44b412a8b90b4f57128227a41d210711210f25088ba829288f92111f41d790811e28688b90d26a27a27a4cd0f24a4fca090d4ac1e4b3a5225642c81a42b093a3484989a91121e6c89987790f44492917232788a49021174b451d252324786788f0a73c42a2a988f2ec54439a6a5688389990714942c812ac2565fa1a02acbf1463a93d13f214d93244d48584b533256868434a4a5a4f45c52b43c3944a82546993f1e2ba97d525171172061172fd4b26627a5d87910728d2513d2a25d4a68beaca3c51927491)))))
(k 9 18 0x2a242cab28e59442ca1a220ca206a891154c63a7a27aa48869430f329ab794b18e9c91b47c19631d3d292236a3a325043bc18a545550ad47c294c911721679a7e14a47c798349921a64a8579112b53d14320e9ca421463148f8a8a861ce8895527e4341768690b5043bc83a4205aa8e9fa3232a2ac544254ab1892a25c4a56d42ac6508f0933bc739021962fc7790758440c40ca5057a1e628a19762a28f90754c594f10990ea14a4991f17663a7a9184e48691f27a588590751843486d0752043c841c8790210220e588ea2166051f2b447c47c4f51755c1629ea4223e8d8b884b8bf3cd3f1071dea8842d3f43c45d412721623c4b0a8e5285688f147034a3e4099e1968586388f9022b43486524c0ad204931d41d4b10930c2126408b11e4b5047c8107541c4c96a1021e66c840932528791471474f4839623023c50f3152909310323618a8790b21c40c8d96f1dc2168f92e51c3cc25d0f20621e57a7e21e51c40c8794742ca71212ae5bc9f95516f544a39490ab4e486818ab796b32c57a5250d070a3a324f49490f28621e6288ca3e77824d2921e4fc43c4a45111f2524649314b484a088faaa8d82824ba361369488f85a90e398a750c46c24d3f2be43c5792943466cab39c4f4aa854c931568f8438818e21e4c511b20e222819b210d4fc8190f13f2ad0b05a932314528308f29497e08caea2a645894894a724f4af55c4a4d30ab94a15eba8d35a42ac22cf31de34d4b0af1a68782fd112aa5342052914b43d1b45d2b)))))))))
(br 107
(br 83
(br 133
(br 150
(k 8 15 0x2744f4d309e40c40cc71032a4445270698f34f48b8c2863a7a8f8879450ab27cafa560b9524a2a4e2562229e9254ed890b90a11262be9098e2062e4d30a11526584596e10e2dcbb51c26a5c85c89e90a5c88b1332743caa23084f4d34441325c89d0b325669922172444c712b13664832c64922548d62064441e48512122c5d8a913a544484b90559722ec529224a4445372b414a4d8959222a4127294c71222dc55a7a27a514a104f8a531c5d8ab2b428a9e8f72e531)
(br 84
(k 8 15 0x1270a294545cb732a31ca117222e33c33d3319e8193b142276648b749d610afae228a879372445c51f4f411aa28b70790ba3242082091a5081eea793b142434611a42664dc818db4cc8193d595610a1514c89022c22dcb909f19248a4a10218a18a4f94210f2044aca124c4f51f13d1265153b4a413e3cc2052919eb08c092225e21c4a89d2763cc949429a84e9870f2286be8a388355420d5f0274693245c83c9264ba421b613712e4088d21e24ccb1273cc27d1f0bb21e5b88799e11e21e678909e68184cccf28e13e9a8934ed31)
(br 139
(k 7 15 0x4e89490e1a6ae99e275451654cc2152717619e81a7a4344f493a4a12a11e11e93869a1e40d3d13d3a4275291856109d2442446985d8d313c3245ba1e4a463ae20d349424e929d22545252f03f2064cc5843cd2708524e8790303caca999022be49d4708b0b71cc2dc8524e0792945589311663891176aea7a5086389e9a649d21)
(k 9 18 0x19e9a857c55a7a15f4f52b28415653c4f94219e27cb949443d510a118e3351f09e93b294a78a39255f451ca7a6a1568fa42127176458c71ca18e3c8a39a6888a889d047906294bb09d4dc18a4e8e509d2cc5c8bb25c1ec4185b17627d8706da9e4dc4791f19210a2e4cf13e4584bcbb0bb57d630e52c25f44954526e12155c4b93a23e24abe99e8183d8458a557c4c8db092aae2428f86dabe4f8af93723c9798e2be0c757c4b94a36c2bebf8af96536d2526a0bb57c398cd12e9489b92927c4ec94a9e17d53d2b1372a24ec50a5e7b8888b888b25e9e82e51113b4d52b0cd19e1725d8c713a98a1ea185c89892f23e6384589798e4b84b8b918e7282d8734cc31c47888a5e69831c9f069a9218eaba5e7b853c3dd2b4a44ac245494bca193312b4441ee4bc66a5631d35066a528f83a8528974a53143c930a50791a42143493a18e4489399226a18a6387926a22c4ea7a254928971a42ca4bc1cc5d11a9e855a5621e4bd350b74a545047c4a44491f4bcc711eae8429612aca528414a658ad13a12e649222be26a8792f0bb47c94aa20cf40c65824a93856d272569eac224a3158106998a948c0a6a3482064ad6526ab08b0a4a5449492f142a2831d25047a7a53c87ac2142a287bb0227647d0d13d2c29a840d3d26aa882eccb13b3a42ed3d25e47c4bc748f72852929413a59922408958db0ae8bb47ca7a7a17657431d0f4bc27a5da6625e93a22041a522aca511a2544e8658db126254598cf0953144e8b708d16e40cd31e41565d820cbb05dabe9e94a18a2ec9703294a6982f8b721e0a66793a4085b89e9560572ec5584bc4131c31c8f294a10559a6274914c467))))
(br 129
(k 9 19 0x121099a32b0899a8a13d4842b6909654953702e5655845453753c5c4a8a7e13d484484b2ac29383a54527a27ab085b4c74c41ed3743c28c4f44f5630cb4fcf10cf54424c9ea920cf4f474a5a4e43cd3709f31c7553d3b314a92bd370891944ec9b91e26e408615372746785c47510e27c7983a99e7885543aae2b082957b11227cb902953150c959372c6bea42514484242679e231cb0895afa51433d2d49c29419224d611842c22e8b09d240852823d3736c4cca793f60cb3aa20b92452d0915c49e85285ca8a0db5f4c51792e29ea6228a5f46d89e83299e1265182b46536d650852fa668678cd13e628628ea1b624e6694a7882285c8b8a7a528295855f41745298a18a3aa428ca8e0c193b1e62953d49ca885e4a7a7aa389ea6629e2d253d3d14727d4304ed472bc2e49f4dc264c58f10ea1463c4870cd27c2e44f93a0a926232c48a7a3342e58b2422042e49d33c13d22cf30f332c3da6e13263a3e13d3cd2b11f2761e249c5853b4f473a1e9a89e8c514a19e594a793b2141b6989352424ac2cacca7a166499020a32e46505acb933ca78e627a27e4cd6124e4ec2e51923c21c4acf313e33cb0b1624e1e633d310f34ad7d0a392621c3349f04c9726788c93336cf114709690f4f53b31c26451c870c5654484f312127c25aa7933192314db15112153c9e8db4ed374440cd18e2bd3727690831511524a284849ba3e59d2d0baa92484314528d0a8aa389f90e33c4851f2ca8c84ed214942ca9b94923e4644dc63a5a494e90294c726e508638b6a6e18e9da220a553c4dd3b48443ca3a8a0a531c43c9112d4449089d5c42e631e4450f33d614f517)
(br 139
(k 9 23 0x13712112613e514c70c73353f50cb789f8e6286878af06928a2446684581e4cb06120441867314484b910f27e21ccb574b79390572146683a4672e457a765289b9432645b9a62225943352901e4c709e3253f12927c6799651c4a56316543c9393608b50c4844998e2bd5b05cd2f4f46592704f5734bc778cb23e4995605153b43cb58ab13d10eb7897ac64a4d32b6598b58cb0439a61a687834d6928a4e434d0f1062c25bd210b30d35152d4ec2424bd3b58ca512f1a6558b72ec16c1e40969d8ce8788d1021d413b24c3a8ce35819d6b1cc4f456c9d8ce5782cc4985b8c91cd450e96046684f46715e9d92132c49c878af242418214d91ca0e64e8cd2ac2544842953d4b44b4b712112f294e50a52bc254528ab274bb14517620c5593603f25e5d81fa7626c4984bc852aca18318599562bc2acbb042956224b90b92342ac9319c13c1ac57835a8ab5820d194ec4d9321664dc9099619a4849e8bb21a28a8c96e09d106628b316e4f9a69988784b57534c4e4b718a0b759c59cc521e4386990f15e5d85794310f2865bc9cada2de47d3310f2c29d8a19331760b7286879a6a285d8b916e2ad274f443c39cbb0a4a22252a19a62ac34c579962dccd155176129515631291394f41373656f27aa29a627a4e46995e97a561ce58c13a5d45792f24226c55ade9982bc979214cc4f0b715e192978ce1561612753d15e9389085c9214f48b0a292f116274c515e0ab4bcb909e98a18a9c92a2dc2e52134cf3)
(br 135
(k 8 15 0x4f4afa561d29d81729d8b74cc43a5e33c4ccb594314a1ec2669a87384189d1eca192d15e3d88725e5994a9d854497a665b9760e74ac33c1d84cc851061ec4397220463a764989793612612b57c4992f4cc738274bb2569d9460c52043a88f088a665b44453128a1d29488c82cd294f44f5331296442a4e94eccf13b1423347b0c501055d29e254749663d85705714357c578c64cca509a8cf4cc8884693d26a29464a7618351451a86738b5866a665b99625e18e948b911e25a4ac8705d19619c4b09590e2b896abe18c50c95895a8a12b63c4dc9590e2cc31a7657c9904c84bd2b4a56b13d12b4c55f2dcd3)
(k 9 18 0x5d853d3b34c2ac4ac988814bc4795632434c9f0ab18c4588312611a658a31769d9ee2fa20c598a32c64b44b49da5e29e4dc9692725213b2452f13119612264864902315333dcdb04f93b3dc95a3e25e176959311b67386d8a304ad5f28c4aa662669b895a3e2e24c47888914f4ad2f0988b30c45c8c908f13127655496a5e0beaf91f1844bc4ad3b23e4a4813dcf30102b5a5613e93840a661261b6529262ed431494ac4ccaf1514b424c3d8b69312ad574bc25e2bcdb11628c5d8528a932c214ab57cf728e4ec5ac36c7393b4cc36d470528f71466d84ed334942949d97697827692a5e698948529722dc36c204b72ec494a494625255a567789d853c55a5e9594713b13b39c39d332865d825273a862529593332d1f09e9464842ba1743caf62d651a4e4dc28d331962ee4c52b0af0af4cc9b9b60999724dd3d24e21c266528a3a4a908938af36d3b1ee0f72a4204b927a1ee4e82e4f734c3c4af12528c1e29e98a9482a264aea494494b9125214294d30ae9a6276998a924e28c5798a979e68c85ac4ad2f34c4ad3b23e086ac632c176559374cd1f39c2ed2709e8c5286779372664bcdb055aae12e458464a31564856316f29e958738db0db4dc418ab0baa564849d8db25c4fa661b60ad4dc4193928c908b292e938a389589f4dcd33cd11)))))
(br 69
(br 139
(br 133
(k 8 15 0x5c8514a5a4a252534aeb222ca24c52d2923e9e82b4a385d1929ea5a18a2cc5c8bb524a111325243c7489492921ca490728a4354b1453348125a1662ac748bf21e48b020bf4b42ed2b1920d217ea2a4a3342ac4984998e25a648bb2844eca288fa7a43c2ed2b09313d3245f85da1a51d2d2445bae21b25944f54916551481847a760cf4eca790313d5252716928a53c4f9634ac49c9d8a2a56868938c1a9640c2cc44cab17c1523599e10ea7852c6b10e4f81c4d92065fa4ab084f8bf02fd25364a493b52c1614ed4b4f452c54d3d4b42fc9ba0627657ca7a4e12617c5285fa7a0f641c9f11e638678bf2ed411030a125a40c41ca191f206b193b61c1565c8a598a2fc5b89e16e2acbb07b20e2dcd304b4a541c3d86983dac644c9f11e6388193d49d21)
(br 143
(k 8 16 0x54d3d28e4b49c92b2860f13347493724216e5d859a760bb4e4a1a2619d6305f8ab2dc20cc517218a6695605699a55ad6156498b593e2dcf313732c4955b0bf09332d432769f82cca987b16e32d130ad16e2cd2909f16e788658b34ec32cb1a5609ea26324670b91ec5b9072ad4b14923232a908578c094229457d214dc60460537274b88a58bf242296968b2a322d62d696a9217e3145da727884988397ea9a0615a2cc24c4fcab0b31569e8a184c8ab5ac2b09313e65a2614a5d80ad081194ab19c27ccb44c5d80ce5c8ab1422cc5d85e2bc934ecc7)
(br 148
(k 7 14 0x498c7242a195315e58c2dca296317e879270878ce306a78ad24c29483166126a299654c31424cad166a1a9628a5589597614a0d24e8c502b96614a5b89f18a2ac1ac4393a6c827cc715613a599422962dca18b332c3bc8785293e0b752c4c97e09d1e24842e8710f65faa61de18a4fa86498a98bf2865d9a614227e6985683596e0ef515470ef2cc18a5097213e49a9649c57825662a961522641d56514f5154112b3c45299a27a2744f493484f3)
(br 158
(k 8 19 0xbe3bc5588796e16e4785591316e6486998e16616e699132422428197e0a528a2795f12613b584a29de23c5f84eca1896996196958b72950f1ce15f44c699565d8548bb584504a924e21449854a3240c810d30bb13b49d410a18d327eb099639c818c2141185490a515232455a720a524e408ab1724e5911415c431c15d610f618e439491562c2648549022ec294b0a8e1922957112650869889a7e40c5d89ba1e4ec95a2213710332c3d95328624c31d1307b2842bcbb294648b70b711123c3d8bb2ac1024445094a69a426284ac4897e2a65848f0b33bc294c729e43c5955d1614fc29428e2ed614ad4502dcab28a958488a56453913f1411e623d530ab2842a6a093a31c11e50a8a968a983988f4b463a2231a2da584a6b52664a49691655053736452c9b8418930bb2cd3b0a905d54ca28549212e42e4990b92bc2fc9d40ccf)
(k 9 18 0x27c6592b16e3582a46b3cc6989c96b0571743593e5289f90e13e4c8ab06b2dc4fc9ca228983888115e0ae508f2149444a094327626e9c835a566683597e0810d69592629644c1e2285390bf5842fd41292c1860d3929a2fd110c715e152658658b760c52c27c871ac5fa4a14b1ad2d14b17e9584b49c9432fc438a599a44c9336411e24a5489d40c578b71722ac6699e2262265794310e43c39cbf19e5d89092b09d9761769389d93f4851308794a5982fd251124b490a0610614a818bb32c17e898b30c540c9d1450af17e4fd2125a498928b316e2bc5d89282fd2552c4944ea428199e28220e44d4b28640c9f895a762925842bd8b0af2842dccb17617e43a4a16952d373655b01b4b940c19a7985b8cb44c27e898f352c3cd430669212e46489919e2945c4a940c49d2b05093e21c4c8b934cc50575412062e49c88ca76628a5a564981a6a58a59e6c393f19e1a6639270cf40c9d09591315f32c67a9624a9f8a591331c5f82fc4e96e10e4f8a134c819b21de20c20cb719e1de698bf2ed47)))))
(br 146
(br 133
(k 9 19 0xb913d1664a4412262867497625a50c5098e1761ec2ccc755ca50a194a408a386986c966284968aba061dca521c2e48d09718e2b4db09d18e364c905d88221c6c8c92ac1761e662890a865283d87b9325c85d9b6324364ab96ea786489b95625a5b8a397631c51cd32062eeab8ad94b2761e6a3a4e07998a548ad18e2e41b22892d2dc3dc44c4f1d255b1e06295234ca515a1a663852972226558bb57c2a44c40524b94a628b916e2ed4f23c2cc314a50972e42e444ca526263831cb194a32493889864a424c54b0c726e2e5352ac364b715f12e20c14a899562dcbb47c4a44e8a39ee204106388b914f4c4908548948ba25ca13143a87b9b2142314a51032b42b429513050a265c98e0b9204ab1a61212a42044893a364c915725a364275272dc9f0b71721663a46d8870db10e5b93a12e2e4c914331425c2344d9062acbb0a79272ae3a49ea6e2ecb185995616c41c2e44896658c4dd4307729e79a9611e16d0309a9722066289b25ca933c2825152d24225a9889897225a3249106925a26448b0225a192274911376045caca0c931c275271322964884a5312a433cbb47c13e4dca909913736c6489f2741354dc531325c89b91e8182dca913226253c53d4126e51c530990c22ac388a913a4384e85d192488bb364bf)
(k 9 17 0x194a933c6283484794a2e53d0c51d44f456c8f14f33c4f93a18a09d3c44d4b92962a6274b90a912c574910ba78abe14654c811926786793e8f83c5351922042fc9f5940a933d3513e6c84ec39cdb16552c3c8813146d9210ea1e29e85946b28e4e9e6938a78a599e4aca1835a6e50420433cc506b2946d9414f420449d5313d16153d3b2ed0304dcf319634d4b13750c51d2b3dc0ab3dc5ba56196798e727694a3218a0c51962e4f32b626ea58294f34ec679ee39c778798a317e32d1f12b49c2967b9b68685b85ba6a31c6485b97e0572ac598b90db2fc232ab91f2dd3d0b728e2ac9f8bf56c10eab849c2ac23c559b6aba7a1a117c8757c54c2ad3b47c4ec528bf51c49c54d1f28e5b97616650c10ea197613a5f8ea1562dc2a4a50a92e428e548ab8ab9529d854947505190a08a116e9e8ce13d2a4ad9474ac274bf31463c2ecababe2968f93f13d0bb55c8f88faa62fc23e338bf4fcab1850bb18a2a48717e10e4ca8e1921929f8c53cc30e57cef17e2bcab9530478c632d3f0f12a68f96e6c89d89f8b0abe0bb4eca18f618ca50bf2be4f8408a591f27e9a855d411412942ed5f26a9d95614a2cc294b913e2acf33dd1304f8cf18a9d8b7056cc51612827ba762dc3dc5fad62be6c89da8e8985f821d134ecbb04e8bf13d3142fc5da8e898f719e0c74eca31634a4db0ab1961466296317e2265da560c536c948ab0db51c6791f54c36c2fc6d97636436c7398a27c2a45c8b597e17e2a55329e52ccf0a989d4d4528a9abe8fa061320f126423c9d2dc23cab34d07))
(br 181
(br 143
(k 9 19 0x7893709360c2dc13e78894a1a548ad52cc98948e621e33c739462e65d839d3b1ee5981995654c2dc14c338b717e4987306707341c25a24cf714c1cc49ac65583dd7328c4a48699617e59a5627627c33ccb50c13e4484f98a10228e788488a11473c44b8bf19aa9a6a2ae43cb721a2c6888868570e628e78a724988893e4c89c89c9510954c414d43d514d44d454498a9a5c49d2dc2e62dca39262a2245351474442e47b264126328535392244e8bf27c5113518f14b51c3c53113e498ea1112d24982b5392622969e9e213e3d8c09314dc3dc878598f627c544b915286a760f72ae58c5baa644462d5f09ea969d92713d4dc18e789710734dccc82e64298aa989f4c4192628a586298e9d8b1927444445654e44c4b48b1aa24e5352ad130264b934e3343c4292288669e2afa6a5349f09715e0b911cbf2e2176a68528af1d5530548af51c2fc9d1532e4a68c584e8910bf2a427c3587b2e4f112754c3c4cd4d4cf40c52c1665c8970b9166548528b73146487497606615a3c8528d66385e0b919a31c990992cc5d8c917c4d42226390d13a1ec444b92642b44e90d1d4545291290cd544b72fc4b49484e90f09721e5485f966a9859a6e0d620ca18bf14340c4d4b32e4cf0cd12d286a582998e4dc4dc9a8c72a24c51309ba4e22244cc72065f93e8582dcb30d616e1569ea7e05f13e9f99a15a2e49e8a925c19d1312b09158c8995e0d62a64dc789293344f479055a224a8c88a39e218a54d1128c51c54d311315349a878a7a29a48a269389393927e57424462ae21225088688caa64d433529544f70cf0c954c4e8528499464d4b90f12a61e29a99a8189e85cd3d0a925c5585592aa984f9ee44c44da70c899a5d454497111254c191343454c969350974344f5290b94440af444cd22655b1622230a669313023dd3755cf3)
(br 140
(k 8 13 0x39cbf10724c77812665a1e1266d84f49351c24ca29de25643c9d05ba4e2bcf34a5651e639c9493d17e13f21e548bf36c3c436c81a62276798aba264ac93093a7e28c5589393e2fc24c4ed2943d8327c8392b24e36c49ce709f40c2e47895e15e79a8e62843c5f9ce2066d9432761274ec3bd2b2ac09d4ad0f20e36cb70ef0db2bc5fa8e5d8252a5a1e2a50f1762ac59a7610f4ec43c51a964fcdb1ce3bc798798b717e1e6578b915627a5986d97693819aa0a9e4b42a693a8e52c49c3c53d15353c5949ea8aa184f5274fc2e43c43b4ec2742a4c51222e44fa628199e13733c4dc50d2916515e938678af0eea99b614a2ac4f9a624e27c9685492751ca19e60ab2bc9b85789327d1312915127e2fcab15724e4f82acb917609f2e4930b29512acc90ab3154d19f15163ca79e624e5dca394f17e43d534acf7)
(br 147
(k 8 14 0x1ee95874a1e44483862ca7a1e41c5da0e33c778a9a1e51c83083a7643c630c528621a67946444db15b2624f42ec6285fa7a2941425153d36c4d49f41c50d4740c33cf30af0d60751323cc5b98a2fd4704f84fa226290f17eb289a82ac3d95e2fcc528ead8b085f8855044d4a13dd130bb1372cc584b715325c2ec4dcaf92b226ab9650bb18e968be0a12229b9312c687826296abe26e54ccf1312dc33c5baca5f8678bf06795f5853d17217e9595340c26241911131111334f310d26a504988bf44c4c50327d0b)
(k 9 17 0xab1b251c9e82fc5795f26e43d732b609d2fc578ab9473bd3d0f30a92dc578ab0af2ae52c9315b28e5f8ada1e6ca262ec2e46299e17e29e88a16226a89262229e89fab613e81889a1a2223cc9e90d17e22281a8e28257c9f89e97e83834cab90315727d1327444c9f8e72b618a44cef1131a6a389f8bf40c86857a0e6c8898ab9771de41cab27e2a25147793f15ea384dd134ec4340a6869072ac9f10d27e799ee0d31967b98d0c918a2fd650bf56c5b854c658b724cd91ce8788785b89b90f16e4c95f2065f85b9031453dc9f0cf95f25c878b316e53d5742c4341d4738b743c2950b1565da562a641c27c132a597e2629b8cf42c41d3f1074ec2ac5782a50b0f72ac5b97e1ee42c9f4ac738678af3cc51c858bf10b4dd110e92a632c518d309daa26d8548db42c34cd91530cf32c6d90b0a534cf743c53c9f8a2a0e51c9e885a220f1444cf40d2d14b0f71761ee6da760d633c28c67a763a4126548af15a0cf24d630e928c31433d6317e2dd4b0c54c453cc74ec5f8b721a4dd8310d0f74dc83aa66d82b649a765d85b8f70a51769d8bf34d0f03dc6592616e2ece943c5589f4ac13e7b9e60cd2864f850d5f52c4c4ab8ababe9b87486c99a296b1a9e2962966c8504a59b27b8a5a6e26a315491414b415227d4f58cbf1430b89b2a5854aae2829699e0e952428a748f7052976699634ac584698a14dd0f42d29))))
(br 167
(br 133
(k 8 14 0x15d21e1722e549142418838b754c33cb30cd02799aa986696611e5da2210d20c88aae264a695f4dc9e8ba95b19e9885fac611ea9a0628a30a2753705b99a9889895279a4e14a2e4598bb1921273cc69866a864f89396e1ee8784f8b896e5fa562864ec2864fa564d45d94a18a478b308f3242a45d99e34c5b89354c2be4e97e2a64d4b94842064b9271030bf49cb91692a64e8a98e917e8790d2ae52d1f08798a29627a5b9311432949aa3e0b6a484e8a90bb29450c295610a5484989722d252cb717e3484c46695a2ae13e47d4b3140a68797613d1d28797215a2745c97e15343cb324c2746986d85721e23cbb03495205d2a49f13d2ecc52842fc5f4728c294a594a28c4a6aa585b97617e87855d3519a2fcf736529)
(k 9 17 0xf30f349c6793d0678a598a4f52713a24c2cc4f0992bcf313715e23cdb1260c536c2a4f333cf70628bb54c598f339c9d83cd273bd1907b8e74ac36d2748413f15e5c8294cd12a222222b195e21cf113a3dc949e62ec54c799ce8f80a94fc4fd2b3342cc16caf0af47cf712b52cf31de2565d8d31b61de39d2743439c5d874aa650c24c3a44994b1ce598c94ec24c24c7394a2766482a46ca964f4b732c4ec5289e98a2cc5f86c93d13a5b82dd5f2ecd302dc571764182997314b18e659260c198e3145ba5212d14c939190b720cbb05fa5249aa6296b19b6878698b70d324ca583c53b32c3dc63827d2928e1528c9273145b847847a865d85b99e6da0e2b617621c4d42ed3d36c4f85d92616610a5482a4f12a69884097267851d4d14d4f4c526e9087389ea5a878908e713e3cd2b13d078a7636cbb0bb24c31565121176a885d89b95ea389b9b226267a22079a8e2bc23d4317e6284ac9098a2cc274bf24c59454ce70a29b639d3d0db51cbb0a9090952a38af28a5443a89e9ca2a650c2a4db2964ed6533d191430af196a385c8af1521432fc9d29617e196c187b0bf12c629650b3174314813c4cf065a8e4f8af8b92a64acf347d03))
(br 160
(k 9 17 0x3cc146628af4345d895827d2b15e7994b15329618a799434644dd3b3dc3cd210a3aa6594c51ee51c578429472dc2bccf3cc215430c519e15e79a7616e59862a561ce36c7b97693827ea39e62ec3cd270f324e738b299e88823c2fc5d93a90856d2133c145464cf1214f5270529763c49ba222564dcd940c18a9494729614b3147b8a39769589d92d36c36c958afac640c4f54b17756c36d5712b1ee33d5312b2b63dd3f0af94a2c6c0a8e9087484a53f36c4a54729634c8189493b17ea1a322861b628d3b12954c2ec5ba560db4f50349d070a8a5632462a6e4c4958c720e938959072aa9089d8a91b29489490d1b6264648ab4b44dc2046389d48494a860c526254820cc5294698c70c72b41025597611149c9696e4783148392b1034dca909b99a56849c9b95a34c4998e18a334649562964dc6996e4f852d0725621a4ad4715f4c4515370db20612d4f4c928e2dc88a4e5f89693529655c1ee9d9074a4988838348b1a064a483a7a2c698a4e1292a45f9114dccf42c55c63c3cd5f15b3069f89fa764dcd902ed530815d46284998eaba7a15e2fc9d82acab9374eca513b24c2bc9d93e7b84f93742c2bc2dc931962b46383a976314a183a86c96e5fa8e0cb9e627657cd92b69f9071074f45d84f8f33dc3cd3718b17327c2ecef15e34e27e5b97e2c2afa8e1112fd0b4ac4fc9b8b2aae31e196af9ee2562ba5949598aa38a39651373dd3d12b2ae5da322ae15f4f4ab97656c14a5daa22164985da8e1560ea214c90c7126529ee0f75cc429030ca92aab84f8a911e5293a152222168a50a90a94dc49a7614a1024f8ea15232424c8113f17e3a91114a5598a908ab8859765cc55c5f8bb594818af0f315642c2ec4eaae2bc81a7a0bf2bc594bb3dc44454850c8f13eb284c97e2bcc549d13)
(br 174
(br 143
(k 9 18 0x548934a5312865dc29a27a49a961cea3887b06b1850d0f1ee39c1124f424cad43c43cc71e26585c8b34342b4638bb2861763145c926838ab4ec24c14324c5d90ea985c99e13229426452aa67885c93e0b951d3740c4dc4d4a589ab165584489318a408ab9264d45b84497e5581ee9a9564685f8ea13529a498329572dc86855a224c82ac9316e222c2943295530ab0ab0931ec43c9396e50d5360c2aa9a9432624449f02fd5b2964dc9914b2942944f84997e3a84c8bf2dc24c9c8bb19627c8751c28c434930c51ec07728c598f631c5d83d90d19c3145d8f121ca50f70b915b31c4c4a6a965193f2ac0b918a9b9464f81ec4fa6e65a768981ee9e939614868bd8931ee558568528a13144985196e2e58b09bb0a58ccb07b99628cbd8ce28e54c464b91e2a18a69390c54a458d470b94d43dc4c4c549c1dc65a7e5485c889a7e21a0ca5c9ee19e5989b8d91263c49f95a49d3b3cc1925489f14a2b42a6a184b9260ca5499a14a484c513721e5b8408cf2ec4f4bf1212622842fc5093224c64822490a861324994a0e62fcb331c14a628c70932fc5d8b315126258cb74a44f4948988aba7a5488898e29644c6715f2965f8899531e69b812e9e93117ea59265589b947122524889514350b)
(k 9 19 0x21633d0f27e28627aab819ebba8e838f70ab95f15754c23d474f44f53513b4c44f50742d211474dc57ca6862a6e0ef5853b13b1763cc8585d9b61461d44389f3154305daae42c4dc17d5f3dc42c9f2a413ea39260752b49a8b91525f84ec9315721e4dc23c5faa627e49b1e0f718a9f8ef3cc17e3ccd92dc4fc9b9b61574ec9f13b1b28586c9971532765d82953b1562fcf713b5442950b57d3144c2ae43cf71074f49f818aa6aa24f5370a5444544a6aca0af9ee1eea68cf4dc614628b926e4453d51d191130878b194341d3b4f42ae8993b222172818f351c40c9dab608128eb09031224c44351110356c176488db1e6b299e2925944353b0a13ccf7011eb0843d6120463a7651cb2a7a2c2a6821e9ea7651d450b09529a82ec23cab2c29e8c713e5085493b4844d4bf1492a69884c4bf4450b49c49c33c7bac2c1a7a4dc678d19834c4cb0e71654f55306783596e2626d867966a5ae61ce0cb24cdb05499667ac61262942a4cf56c26e5487b95a2622a42c69e95a4dc33cb332c5ca7608f5cc3a55b2a65d8262126126c488f4f4a54ec5b9a68786d84ecb91322a42fcc516e1d2ad86d8a9166a5a1e0695852743490831c62a765cc24cbb27e276485630f727a6585dab612669a0e24e798638bb18a2dc67857c2cc9e9422768387b9b2528db16ec28ad8ab9b2276839370c5284a90a152426e9a97e2962cc52d5b1ee54cbf95720e2fc9342d29))
(k 8 15 0x4649483c42854b36d0f1e640c34c465031ee4a5371430d24dc498868b74b4a390f42c42c9b8b1a068882dc6b28e3dc57a2654c5093718e58d0b2322ae27a85a222229f87994b4b44b451d3d40c14a3c442c49a222853d21a17b26e4fd115451310b4a51f10f18147c89854c5b947067972818f30b720e3cccd16342d1f54419a8990b2068888f94223e94a6a0ea1b6206a39293c43c5131472524d43dd133cc858678668ea8889490b28453444d0d2325149e92931527)))))))
(br 76
(br 92
(k 9 21 0x6131431c0e24992e5288d0da126042a164d51f2923940f51924419ca508a4985948533c4643590b08533cb49029e824c652744482c98a4a5910518284329ee4b8c707b942698699ca2bd29095aca276ba8854643143dd0b0da18e3945192918a40a4a2743dd2d032a324941950311914524c51c6790b4949a8329ca0f433c6d0652746124581025c998ee40c4d54f4ac40c69a5a21425a699031354ac2066988192e2150b0aea5e0974bd332569e82cc69a562bd2943c4ac4b5030d342d0704d50320c42c4ec9719a2bc519263cc558978f72cc17e33456a6a23462a9216629643d0b16b13553d034f42ac598f34a51f06b052aa610625c87a6a14a2042deb190f2069a9471ed1f0a689e9228f95615747d0b11f0b7a3eaea7617908116e9ea3e9b84bcab167093664be9555aca590b2769984f53b09dad64cc69a5ea284e89f2160ab9265bc3dd3b5ac81a7a95a2619a28c1dcc525a02893a229261462744094a2bc23e4ac6125a204854340ee2043889d2942525184984893a1567b8d3594650970958c27b88915a2bc48824cf71942246d1472961844b93a7287b825093041394610f72244e90a0a51ca2dc611026281e88513a3154d4655104886992e3588990f28c34ccd042aa2232232a38898d320e43c494f32dc594934f45a5351652949d06527a13a5291214a14a96828c5a4f31562761e60b242af249a7a0b49e69ea322944655159424d550b2a2640d251510f32064e8894d51f04949d46424c2152d1274d4195191354950306b15e598ab33cf112f13533425e699334f44b44b4959a605590a5788b92f34c4bc879460af214cd4cc9304f4450590ca4ac6390b59454412a6a14631ca524d1f0a88da25a1e640c89aca0f61ac5595e4281ac91194cf0a899a0ca2164b88627a06b24d2b12b4dc8c8b2a2e4ccd309310325c638ce2263cc9990321e49ca331511)
(br 102
(k 9 17 0x891261562662ac9504988e3a8e6126144388558511b4f70a08821ee1cc710453c497122047a223a83a9362947900e6899263dcab0ab36c8183a8f2638a30830951024a4ad03b903504438812943c95234c28c4d4a88861567b8792220f22a4558a325424436844ca310c7b8c70f325c444791d4444d30f70971463a83c92610d24c7986b15628d1f0a31e634d291125297e0db0850850a210d5107710624d3513d28a3ca6639810c79ac614a10c95a26518b291111142cd32dc15340c4ac9b89c83aa6a55a261121c5190d923d510950ea869290cf27a4dd331332240ea5595326e6ca2627a7b8868b592f1e67b8559b24dc3cd174ac45d290cf22e19e518949e636d270cf40c1c41d57519e8ca8212f0930ad44d335444344642ad2b21a498ea2264ac4793751c1e43689512e2262269b99e9e855a3e2761e69580946909207744c26c124954ac75137294ab3651106d9123cc254449031e611295a3e2064648391711f3cccf0731461ec0ea295132ac2ad3b13623e22e9593d3ccd93c4af09992b21a9c8b1902144308948f7099a1a8f86da3234c8189e8a312e27a36c7311f4341851944d5104cc85ac68685189307342d2b24e4644f4638638862a2518970853dc69a261a68ba8210a0ab58c43055aa2156218e625c25c4f89b9461ccd3444c5)
(br 99
(k 9 17 0x5589d0ad04447b1d44e8889ca204b307504f204ab42c42c888831421565198a0a5a5a3a88b98a18a9491934c2846290b0752bc889b60c21132ac42cdb22e3a8ab92615e2e88f90b4442769498a20e1b689889a2e24a8182a4bf42d4110443c0ba548a092622256a1620c0ea0831d442a2231513111272979170c55049a91944c748bf24cab0bf096952498ad15e818898559b23dc8584e97e698888931ee2243dc8594208c95215283824d0710a558f750450911314216a090d09344c9d36c690ab06d90a232499035042266d903049a822750b2a41412750b2524f4b303dcc512621454a82408f11711261020e64988711e20d131411e269854854a2e818435711133c4495412ccd910b15636c2acd911224c62942a2845c8f8961463d84988ba760ef206628bf1ec1ed0f10f3dcd31170499b28191f07b3dcb309312e4dc504a31a689828a97a1e41c0ce6289345c8193612f41c8885047712612f2145685f0ca27249881141224d913b3dc4e49e89ca224d51f44c44d172ac44457450849a7a59849a52222698575112ac2ac888499112cc611111563885587b9664084dc8711e47c5f91160434c1ecbf04e97e498568bf2cc2fc3dc8712e2f818cd323d4113711e1434bc4f17e27a87936858868a0a1627628249903097284c50a0a3249c4292915e448498b88e21ec9d1431561414645790b21e4984354128cf736ca5)
(br 95
(k 9 18 0x12908194a4e89a89a8652525292e364518e22066d9131e62ac5988994640c1463890b1e42265190b3dc13a4992934ca51844a41a6528b32064b8ab0559190e743441d29294299463644109494a57813a969191842ac4111928a42d2909d2320c51a52910349413a4a52b04e9a68b82752b23e2566da1e23e81892a265288b881a4a20687881a26a28e20a5226518d928a2bd0d5c42265188b95e514194338938938ce3dc57844c8c9264b8e214510c52a064e87b8209b224a4e8920558e22066d91e0e24a88588189526a6c82893a4183b8ba0824682887121ca9016424c773dc36c858b325c9d1271ce3dca90a293a166678a540c2948994621640c51833a8a0b342c97364274274a509d25c479a630a8209b92e1e4d912728c28cc50a30c51843c8972940f222e32a6e42cd34441262bc274971a63486988b83da2615e5584da06349b21131841d40ce3b8ca0971dca38db1c49d05789d47c892942a434c819b2a29e228e28e26d652162ac88828c2ac9f1552cc42c5d364750cf0ab3cc20d131a613e2ac27c558ea21d2b04389f194364ab13a07527c419a6858868f69a82ac518ca1b4194f106b0770863dc698ca4e84ac97514930cf1272062bc9d36c1266990d1560773c51f0710ca42c6d80fd1f06242c592740f679849a162acf729491)
(br 98
(k 8 16 0x27c4a90a24c6d84987b92736c9d04349386ca264b86d889a225191f040a264e869a2eb685a10a0a32143b93d1271464aa2225c12a1e88524c256c088c9ee6d88213e12a4984e82146125cdb0a085a40a8a1292aa534a28e210428ca2a725e48c9911071193cc8b824c9742c07124c9744c22639849a166d8408f306736c4da4e1b610a8c8b6a1a1566050b2267b82092509346486946a09520898d925233b020d27287901ccdb4cc9d1410f30db44c858e610a87a8a5b821a1063b92e4e8772742788f11144c419563cc818931360812164b903364282438498711dc4181b6a09296449e90254836c971262842849b1e42222848189325c4e9a612644455843c8f9031844e486a22a888884cd114dc4ea7a1529483ba4a21a15617d071de1374bc7789344d4128ca5)
(k 9 18 0x429024d49d0571ee5292922225e204515351352442e91102b8f621ca542c1ee4884ad2d42c949252062224951712f0914dc4bcab09127a8b89aa522088792924a25e4ad0b09ca7a52c42d4f25e2bc95a2e5288b92f0910ab2953d0ee8984f5171ee13e42ca0a4a21681913514d90850411365183993a3022149a8f110254820c0d92ac8f8c0a1e9a8e6328184ab214364429021563a8518f707310e1d44f51110a2044f45d365370174d9194f10930711d4328899b64e922032895081214670f14b4a91ee206729510f20611940ca2e9b223419c4949e9b24289aaa2488a08610670e6a88329222049d5144a407524d4126a0ab4cd8118154427a55a228984dd131362ac9109b0f64d43c5110f1244f304114124a3483a9224648683aa226d81cc50581122a98f140caf33c2a42aca31a611f2acd90e510f364698ca1ca1a632a5219e22621c519b2225370f10a90655047311343c1b68984a9565783b88934c1cc3c93d0d92bd11142348438429121e60d6698879b62ac34d3510a7885048f1123093a0771a639c1265490a9992708509b9564ac9fa2645c4d8f321633a6622e13d4bc850f114292839a26698214a11e4d90b31b6284a888943c0c25043c8e91cc6990f1024ea8a043cdb1564e8ce12b06125644c9d54412b5451f20417d41252444a30879522750b03b9561e45195e1120832144ea166989e81e688a66224a301dd6b27e3384289d2ac47d4b13f4ad130b311325633a1e0854bc8787914621c479a614f25e6990f42c0ee448792bcd9294b7))))))
(br 139
(br 48
(br 105
(k 8 18 0xbb12a364498b98b994f24cc08ca9654b49d19a5b89b0b725242c6c84a98a10225a284b72223152f0812de7782f8b925e498628951122e45d8b71422795608512f19c570b34e444a5e252658b929e314278ef089a5e53c3bcb30d65d8858bb43c6384bcc526c444bf1ec4fc3384f07b136282449394bc2145d9de5589087889d2fc5585f0852e40fcc70ce2427792609b0b627e65911314498a386529e4bc9688996122420507364272166559b2156658b717e2e44481aca587b14f32cc713a6289309d1722acbb4f432c43cbb13a1962a65d9b218e5092d4a450432d4f25a484574a7a5e2fc2cab098143d0b21ca5)
(k 9 16 0x26c5b86c89e2a44f4a512a628cf0853241ac9d122558b90559b22dc2545599e59824c5146512a548254a92cc364a10551651946c96e0ca244b90790aa28a2e4650ea2549d1cc27a32c9310b23c5f8548bf16e18a2dccb0cb19c9b10b136244508b913a4182dc9b09696e658e60e624c4e8b185ba8a55496a661b21b29692932c0e696a1659a1e0632942acb311f24c27e6584e91f17e4987310606590e214a508d274448932ad1304089d2ac4d858c21d132ac0c6a193621a32cb3294242478bf24d0b31c24c4e8294639361ec4198a09f9026488709098a2825f8672944980fc9b11e19c6588331c6795210b0a517e6ca8a14a9b8f113d216638788730ce14a9ba3e14f33c3993a5983249d161242498598c71ec508638b3294b940c2dc33d1311323e5296715621c2b6b790b254878b3106b385c52f12f2953312f21c8185297e1422ac2665594a2e53d1470b7aa69d8a38b940c5bd334852d0598508889669e8bf2062769089da5e96943226d582e8a292a2524395f1060e74bd830a2a565248f95616e284514ab14a898908871212dc338ad8c5a164cd2f4b413cbf03d84f0a397e1f840a5e528528ce1522e4cf033a5e1ecab083226284b710c0ba21c4349519a7391316e16e14a24d1311c33c8304f08692a5248f8ce1ec668b71410cf515132ac0e2528b91565f8aab185b844cb71ce1de2ca899563588f89e8ce43c4790e12633c19cab16e4b49507511e2949e9212fc9d0cf0832dc44c48489942558509361562dc4184392616e3482dc8f1744095212621cb90558bf18c4985ca0644ca5394bb))
(br 34
(br 64
(k 8 15 0xa296e4e8ab12a2b4232a29552a44f4b908509493d2cc9d92909b4ac74ac2464cb2a42c22dcb32750f07b0419521567982a4ab23c19e4e8a52cc671369382d87308621e9f9270f26686684989b11e5482cccf274274a50b09522324998a19e5ca060cb29416c32c8d13a26cab0f623c274830a29524983a8294653644e9666385582cd0b2525285b926129294d90b71266684a89d31424cb934c0cf50487a7a09527a514670cb11e438548ba3358703b8d29083585149d16e4a8548ba0ee908154773345240e6558e74bc870670672542a89eb184bc19d2927a484a517216e4a89d12609e559a615633c97835a2611e27a8f90e2ba4f49992113c5145d394bb)
(k 9 18 0x558c715e62892a16095314bb0ea1522bd290ad1452a46488711a6c86683349314ab28548930a9295290a90c70a94a43350d24c4a8ab31410a5288989524cbb0ea32a272669451452a44184990a19a4388d365710a51061cc4388f0c70d92b48512a27424c4a89d11e15623c9318e438731190825b8a51a41cc5d065a5233c6c93d13a4682ec85aca14a2bc4b45297631d3d165165604a299e0a50573943989e926209b2274852a410a25410a528952b45149d11a6c8b214a2a4c9129024d4513494947043a52529521d442c6799204194a24c39c872a4c51c5410578d32dc5d88512a2ac31c6983c8712bc628bb2945685b87295524c5583ccaf13a0e6558b72141944294a5c82e4930710f2628498ba1260e2948c513a5285d88989d2bcb72a423c2c24e85ca7a428b093d2944f55508f13a20c498ea2066299290811a9e8cf2e44d830e554b91a633463a7a1d472842aca27a52926254254528f21726284dc8692a27a0b24387712d24c4194a6ca2216e18a1064a4b295e03290662952214a50b311a67810e3394a2543a852889952b2819ca51192a4c524c0e63493a0770ab1ec690e621c3a88515a3026a4b09492742547104ea4a548568a9234d9047c935946788d0a5314494b094914d4849d2e4f1))
(br 93
(k 9 16 0x12a2222444ac954bc1ac278ef11e408ad88f15e4984a93d2d6b3844433a5e13c2ca444e5266478931332bd1308f25e2bc44d114844e422456c958d297897a4e2c613a9984e9a69083644b4a14bd451270d35153d019d330f6578ce2ac8d1123587b0ca1cd631a626649c2a93a1de23d4544cb704284496e578913345acbf0434a092a0aa2b4bf24c4cc9d9564842345d0a10e60672345097224511090a063d82e89792a13a9e92119a409ce1522ac5f92125e1871632ad130ab4bc5c8ce17e4bc908a292a9688984a956136928752bc1262548125223c5f834881152559ca09125a484950932fc9d33c58c4955d12524eb392d1292ce9c8949655142b425a8382bcab4ac39c968af435672542fc2fd2b0bf40c858a2a66cf8244204671a6598878b60b62785595e1228589d17e9e82fc5b1de08118c4189e25a42851d032bc2522acaf13624c409a61331ac9d4842cc2045b10a484504711226683d8b69450bf156b185fa9e574931212561561ec4989b16c8594321e2225f8c61431c44083d8d626cd34bca5)
(k 9 22 0x22213a0823c4909525b84f43a4b293d19c594ca8f228a4f52d2a41e4a29b20a1102a28690b93a49d21428a428793343346589f1d42cc9509e85ba662c6a995620c10611a998b799e559531269d8b79872b60ada664184e8b658c6b17e4ac9313e2843b84292a1d42148f1221264484983396e469562c63d89b93304a84498aa695618a47996898999361261565b55b1365ac0b6658ab0ab0f615690a260ea4dade27a15b4fd1f5ec16c334b9ade23e5fa9e0ab24c2e47b136b19333cc27a4cc930d958c9489993a27644ccf2ccaf13d12227a4a416e4ea661330d919d2b2522bc4349594356c9d92642c4cccf2cc0a93149315a2dc578858429b259996878b08b3043cb32dc6788f04f46b2a4488598a933c1ac4a93a5585984e9924d8ce9384e91f0a927c0792a54314b2942b51332c314a59360d9112274ada2615e2fc930af15b4bd632a65586293d14a52c47c2324993e2b43144bcd908924cab44d3b0ab0d9294b30bf09f1362fd411412cc2c6978cd17e126899560e224d710811262ad3d12527a13e8f8598ab4ec2accb4850b31c23c2b4668ea12d12d3c4284c70f14e51f24c0c72825289142c4088d4f4192498af1729985f89e98e09f20c668c71968f86399215e141294c709115e504bf24c890a38851372bc9f09320427cb90af3241e2484a90c724c3d8cd13d2bca531414a4289514b27c4186291e1922344797e24cd908d0d927c2e40ba62823c6b2144a95213e5f9261663d8334489262e4ad0b92bc2cccb33d030af09312a12b2bd291294cc284d921604b52c9d27c2844a8812162246289d2ac27c1cc9d2cc19c5587b0ab234b909d1262246683c49d2541cc4e9425b806c8d69e9664884891224c484858859662165b8f21360c71e49315627cc50b5926272958a392b13d4ecc513d3649995e0b70f1364748bf52c9d294d3))))
(br 146
(br 41
(br 133
(k 9 16 0xd328e4e97e0e65685699626a204274d32cc2045f8a10a110234c5d28e628698a91371a64e92712f2ecb712906b57c9d85b9e65c81ccc51220e6504d90a917e8186c92e2e43cc20c5f92e26c9d09f31cc90c51ee2065c8c70a393a1425b9a64382a63a89d195324234bf2b45b8b309691e2144684193a2fcbb0438bf60c23c3dc8310e2fd7112d4c41a420c9f10e10227d450814c421c8d57c28432d314a4a936c27417e4e9b22dc0f62049d2ec6285685f8d9654a299209d2ec7b84fa0613a599722ae3dc12e7284b8ce1d22ae6d93acd92d06592ec3840c9713e2ed5f08711a5f84b85c899a627ba6e5499e06d5f4a095328abe98a2144c4750a118ab285491a2442ecad054a5e18e2f89f19e4e8594a90aa25c5a4e52e411e5d85491a1764e85d89d1cc6996e25e2de31c7515214258d1f13133c3945d9720f7244bf0d915331c4b95a26227c55d1f19e1b25f93a9a8338a904b8ce4e854827c6b2747307510a204c7324ab)
(br 131
(k 8 17 0x10a18e2aca10648af2144b82047b8972ac2dcd30812ec9d04285d1c4899ee2ec818d90cb25d410cb16e2acf111917d13d655612524081b5951955e408aca9352752113317d19ea39290bb4d5812a4314274629296043a94234828c4d9032046d8408d21ee32c628bb0b790e20c4092d2dca104e9762fc6784098a21c710f204390236cab0db2ec850bb0bb2848d10323e2c299840941314508d9324550ab0ab10e3dca11b233c5f82ed2918a5b81426295631c284bb17e4e851c949b626c2349f10e2ac2665d96e54a8a09597626a65956103504c924433c21c5b8cf0f689821d2b13d44c25e959133dc679561462ed0308734cb9)
(k 9 15 0x810cf21c4f84d49d32427c2b4cf1d42666d976192628798a397613a073324f34cc3cc5da521272a42a4579e624e4e8579726785d9ce1021a649c579e66284ec4f98a27654ca289d17267828c811b65da060a0956408ab17e2ec658d254855a8a0d2204ad0bb2442ac2ec7990251c6793a28e5c9ee8c87985f8cb17667a3e1ee26625a518f733c10a18a4089a9227b84cc9d897a567b952558b719218a0ee9894516e2bc3493a778c936c12299a3e39c2567b9720af3141562bc5b93a4bd330af33c2fd1f0504690cb4c42fc9f2a42fc9109f2e4f73cd0d0db16e25e5589d972073594509923485ba8a244594b94f411a6d88157c6d85591a1b697a7a11aa38508ab1ec302156ababe5b9760ab0db284bb1653244f84ea8e3a82a69a9560bb2dc4c457d352ac9d1213251f02ca8ca764bc9f0b49652049991f2ac28c64a8e15e15e4f9e618e2064f84097627a27ca117e6d819ca12dcc513b062a7617227c5dabe2767990228252c4f8870a914279865a769a89da8e7b8c1854d351352a44289128227a584810c54ecab28e16e7985689d1455045e45592225e244a1324d903248316e1025d88f0db1c45f93a0aa156504505612a6348408a0ac257d312b4274c508f0caa8228e98ac228e5050d13b13f5049a8b0a6255898aa613f4ec6c903282a295215e1ee5584fd61594594bb13f40cb933d13)))
(br 48
(br 133
(k 9 16 0x2ecb70a29020e62ec6996e4e897135152488938bb1526285485b93a5c8699290e62eca108f96e16e5985d94246811e2fc7b16e21c408a191a5d82ec8f19e19e5988197e4e8b08438a11a42fc3490628a2848d0a112e2344101d20425a478830cb205312a4db0398831021024b88d12254823c732dc214514a92cc2a45998e2e4c9021d310be47c3f204678e90e22fc9d08111f25a32d310711024895226227a8f94212223c4297214211a1cca91ca3644289993a2ca938979a65b8898bf03393a4b84ea6613a548a298e6495619612e9788f98e18e598b716311f4b47b9762561429e9a61a62a421cbb12ea785093618a2dc6387b9960c66d8318972ac164319a64786584b9b217232cf720631c29e25c6734c2e418a7b8ce34c6390323c4bc23d4f1722cd430a91a696825ca90b331c2ad6325a8f83389d9ee34c2e52d12f2acbb13c32c358b71e62ac5985b8d31b62cd2f12f27a3d8638bb16e32c4b8ee10e1764282ac871761561949732c0cc770870870ce658850d65985d8ab0b334c58c8198e3dabe0ca152658db23c5f121048a82968a1869a5ac08a0aca28a3cc21d370d323d032fca5)
(br 137
(k 8 18 0x284b30c52a44e83d97217e47cbb2a63cc8711e1764ec5f9a606990e9d96602d84e9769d89d9963cc8717e5182fcf318c21d2f1850d313a31461d1f0af9767ba7612e798bf25e3d94a09d2ec7b85f8bb21c2fcf323421423ca10429a64cc9d09d47c28c4198a14a65821c4eabe34cbb2dc1b29a91f09a9de4fc4794a1ccd91356042ed5713f32c8fabe13a50423eaf9461b26996e050aca2fc8f93a1461ccd91caa983bcd92662826285f9ee2a68fad60f727e47ca513a1ee1ee7791f31c52cb908fa6a13a5288f2ec4ac205071694f4c509d12e28c629929d886886a7621a5f4a09b247c2a46c8c51422a68f8e69795613a2849d84ec9d0b08bf275570692a42a50319613a50a7a28e141295651032742ac850a92565098a1761764286295218a25e5d85096e4ea666d8468910972e40ee2e8988692824781cc5d244102558b71941945f91a548b28205654ec7b8731692e25951f274cf)
(k 9 16 0x13a528db09d23c294bf4f46483d98a24e678274cf25a9984b4a50a5276174949520754cc6993a0a349c5c8a549d3d32c5c8ab16e998972520ce1524b8a333c2dcd33cc2742dc5ca662562829397613a2ecc539c1766d89d13313d29e2fcbb0812ca6294a17e648b289d1662e45199e818798799294ac9992f14925e19634c204f3504ab0f313332ccf18104b9022a4638bb2942ac8536cf7464314594a9a6a2e4648a547c34c9989d84784da5e2fcab06918a2745c99e7b8948598c54cc1e4f736c49ce70f725e1ee6da560cb4ec99a3e17e23e7b8cb19e11e11e5288110a6286784b93a598558a52e4f34343dc9984cca30519334d4ab1332943949696e306b58978cf12d4cc5f87bb06ad89793316eb18998bf4acbb0c90ab1925489996e11f1ce5194a658b18a792d4bc2e4252a794229e6c96e2acd30518549762e4cf11a11e5285d85d93a3145f9ce8183dc8f18a25c5188d1921031a49d05488f604969421412a481a8a0c528c4e8bb0c540ca536d07)))
(br 82
(k 8 15 0xa08a913d48438840ca92045749e8338328851aca90b21a4216638f205f8f242d294c42bc710428a31e65c8b302346b16626ca905728c4b996409ee28c6390330240828c6992d2dd210d20794844b8872fc2acc903ba4216434972106106408650d211e1895226647cf12741529e84f4850b290857d65077a7ab09193022c2908438ef08717c0b63b89b484b291f2748107b97913a9084e965584b91650b9274464813c41a42be6590247c204f14a447c712ec176584831362bc1e620c9d1dc51819c8103b90242c8325c39c25c831c4584bb18e338710b23244d8b90d23d81dcf720608132c8195231c6982ac418e2578819462748f09d13625c79023d3b1e6408cb23e3c4388e721cc50c515f1dc2ec651612cc2c88990b062b220ee2c902a08b082049ea26a0840a0e4181946b0f61e44e82090698842841952204f10812624d832c205130653dc7990b5842c82dc8990242d4106990a2087921cd9)
(k 9 16 0x8d0338ab0772ec812e21e50b144b705b8a2468cf0b7204204ab4c40d9074a4902164648aa2fa0b219216e408d2ca85ba6216e16e988f290811e5b8bf3a42c8ab8772062dc5999ea085d8c5524b285b8e91a4816046542ac204b71a440c89a6278820439c7313134cb718e2fc156c097632545274394157484b09024e8af12e3642c2408388275411a4d91e2ca8348f10b093a4088d60413a7b91f0c742c38826ccf3645ba62568b28c50558b75047890a08126c4b84d86290625cab0bb1ee2741c481a1618c4842ed3d2ac8f06488123c1cc4788590a4d99e09d36c558558389b65d85d98a4385049d09d3c4408872dc691292345e44b49e9293c4408a0a1610a6c84093a1c54510b0af21623c4d99e0d94d4ab0d92dc204858ab47c11a2fccf40d312a42ec2147b94627a4848108508199e7887118a051a429e9812049708511e27a28c909022dca90e90852dc20634c899e239c871924e85d88991f4f4858a4931274204f7234b9))))
(br 153
(br 48
(br 91
(k 8 17 0x25e5589b19e47c2745d505190a94a41944ea26a295508d0ab1724988303b8aa448779429a85488d1426c84688990b24c4d99a0739024e98a3986c89e15228a4e84ea6a3145b0e725619e2328f8529de7985055f1410cf19c8f9562742ac77a5689855a0e518858930b999e226af92911323e4bc4ad072ac41c8f9ce4e84083588512a2246711a1de1568990728c4d844c8f8ef2624e9261de47c5090622212f2ac274cf44c4bd0b1556313d28a53c948ef262089295192222a68fa5a2164bc41d21077142939110931067391f394bb13f09d44c44d2f049a7e79897a162520a54a50b22244c8f34c2c252c15f5853d14652c512269585d9d215f274d3074abe3183984e8731522884e8d92cc2cc830c60c61961f926c182a446a6a0792a4650a9594296469ca25a39cb293a0f252a5214b24c659131b61524a8bb15128c4c49d09d26c172a889cac24c4e933d0f)
(br 93
(k 8 15 0x3192e23e07517c34cef4bc17c4e87743c932be18317244c3289d24c40ca30932e228c3b8858c697a7606313644c7109319c3a88109d1dc518ae2ae2ae85885911126478448b1a1a11142d3d2e646496a5e1730ee2a29d8bca5a97a0e2a257c96a3e5584082e56325233828ca52740674456306723ea89560ee728838214b32942aca34b40ea5c494a1e4841d45586747c9339c2745084888909d2cc508a924c2264bc2550f2ca4e8c51524087787788121e27a4e891112a894a1193bc13a2625492612650a1e9683b8730909de518afa26b1817c9312923ce505c4be97944c90967163434a49194bc479566d85988306728c0ce858a0a265589b085135095614cd0ea23e46aa21352a424c9524296814689b029a848a5a4c43492a5f44d4898db10ac28654e91b62c2604be902235450450d2b284aa424e8408a28812a451531394cf)
(k 9 17 0x26e478444d91269f8e70af857d195dc909134fc9d9ee41c0f71dc8f11113cb7a161ee4648390b33c2de57d3b2568f89a81044524c28c4989d03b9ee4794a25625e28c5489d46423d2722214a8f90711f1b24fc3645288c88f25cf708f28a47ca906b1062249d60c08c90a7b94a10a4899a097097364678ee11323e484771464e85089d19e47c931220ce41818c2a94644a6a559920d226c4ec44c4b99626cdb1460d61e611e4484e8ee1d4a30771e609e4b99622236c9b01d44b25c3cc9b42c32ce729419623c4c49b2045199e1e647c29447a824bcf70a539d190cd08f2950704e8a525e4092b44c4bcafa161314344c51314125e8c840a56be825e7b8f346447d072a64ac4b0279522164648989d19c1364084b25c519922151322440a324c4738f325e1494bd272561ee4bc89a1a484db07289701f91e6990a2265183a9420e725ca50951cd112acc50a509d21e07127418ca50f32149711e4989d83bc9323e79852c9315c288499020f32946308c9e697813cf30f34bc3cca50c66484990339ca304e86724c4788333c23c978cf23e25212e17c4789346497895a6a79897a421467388f88f1468388f88f13533c5452f0cf1cd1304b8a614a3886990a24c4b43591e859565c83b8294d304ba5e19c4bcd342c4e84ea3e2a6232232278a0a1a47d2f07e7b9562062ac4b90f1723bc9302d9261cc51819c3f1ee53caf9960773345089314a8589d36c1265c90f39c14a6c84f21e3bc10287887a160ea9788c9567b826a7b9568f810a339022e44bcab24cc90558933343dc4891a12226a6494609124c3b89a9020f24695212a428488852e4204204a3073234558434ab29644c0dd0f0b640ca792626c3dc204791dc9d33cb3)))
(br 98
(k 9 15 0x1466d89d0a307328428c7908f07924c9d2dc1c4428499e60f224c24c891a41e6349420e67385b89333caf03995e33c6d8ea12620c3482748921a578851424f826c5d93a0e52843c89d24c4b89f2042bc6d13e144891460e64d82846d23c2847506d0af2249304f0d636c6c8f719a4084992e11e1c43b1921f81cade11e1ee4087b82527c6907b92f0ec4b0c91d417d1543490212c648db19c224648811b215e9886711e2883683495e39425c8124c8507103f15e27c6b07148428ac28673dc1c4a3090a264f4db09fa2628c9391f17d3dc85a624e956093324858f30478ee214278448da08534c226479761cc54c97204ab0af33c24c5196e1922dc9d0af93b40c0a24088313a798579261125589727cb90a089b19e6d8971e620c7380da2e9121c43b89704f1ee15e3dc5d2144847b91320c10c4e8e51ee408738818732044488536c9f09784fa262627b8b193f3344c48c9b64848104293e1b64d877106102478d247c4ac204f31b647c9089655a8e39c9788fa564a441c81a423bc798558f34344850b0bb19e87851d3b03b196b585185c95e25c9f1568985bd130e5072ade3389d13123c95a1e27e909b6498256ca846481504b898110d1c44f4a11a41741b49d0f2a2921324a9)
(br 162
(k 8 13 0x2848784688912d14244c9d1cc334d309308909136433c4f93a648648d32841b2448d32dcab14f19e4bc9d93a12e4986d94213d334c943c818648a113a93820424e678f24e8334db24464a1a17d27464a32598284db05513a5b840956364388274ab2242749104ea5e1568982455136c8d19a5d81cc4d99e44ccf1b62244e95606d99e4bcb324c0f25999a27c8d19611a5983994211a4f83644b50b1423991e20c21644c6724c1e23990f224b70979ca2169e85585bac6898498a136c24d2d06b1b63a44bc6d9024e97608a08a8990d2324f458c96849a324299254844c7992e12e4e87b8f307b9e6358cd27c24c3347993e4184996e13a21e4349312e3dc2167b93e598d304999e274bb10b21a27e95895a521e62be7ba322be1264eccf25e27d132acb9)
(br 114
(k 7 12 0x5485495e2dc4849d09d1965086786d93a1134f48c8afa56524ab2525d8751541a4ad0f2166428509121424685d8b72a42dc5d93aca844ca3a26508e72ec2eccf09311a598b70899769488d1022324799e27c49c464f72ac36c518e723e5b95211e20443cb70ab2a639cbb0f74a44e95a98827c6d8e71266589d2442cc09313a9da2640c9f12942c5d88c91312942c2269784895e498939074d4ab10b2dcb9)
(br 154
(k 9 17 0x11a142498324ab224224ad12e15e2741d4b30b316e4082048d09095e2dc9d3242846d82748128cbb0899421424e9b219e156156434c90ba578559760812ec9d0810ba20e908db2265b9120a30ea6485091a3642341cc75224ad07309f274324a10648da1c49313a558cf13e2dc598274b705b8ab274bb28c8110d2246d8932bc4f86d89e9425d8509663a828c6490230221643c4fac25084e9e24685089d13d23e22638956444ad654550452a42b41cc579120e6508508930db27489ac64b4859072ac4189705b942579761766985b9521760752acaf0a125c194469526582ac7b86d93a24caf09d2dc274399b213b24c7984e9564b841952648d21761762a8a90db1e62044f86591f27a558ca11113f44cab2b41025193a1761cc578b313a3a8d302a95e2742de578a1126274750af13a09e2bc7513e558a93249102a49711343c2ac8194649896a161122dcd3089912578908979132be559760a913c5d8544bb44c234e91131565799e1e60f31ac9307133c2cc4996e0a215c5b9464e9720499564b84994627c204544498af2e427c498f71ac059154812ec0c4710770e22a25d85595e6c91a0409722dc2e52128c484af2240ee102558af252498518732240d49f2b425c7b89f1210e24988d10b0ab44d411125482ac730ee0ee4f9220448712bc4094627c244b30511225581cc9f08124cad1d4cd)
(br 66
(k 9 19 0x16b0930ba2ac174c954c21a2ea7608a5754705c82bcb924c2e481114558d94441e641c8788f9075dc8594f24e2be898b7a769e8b895310f4eca3a724348d10d055d5144513057d512e52102e5535444494713a585191195257d0551b21562a46909c9521ee8988892d3245e53d244484192358d24e82ad1309309e9083bc932163cc738d6222156498e728cb902bca8872889210ab0889560af484932e42ac910f736c64a7a36424c893354d0898db2162cc648695345c93a4445853b484535792e227626e888af9634ac8faa254c41c2e51326eae8af953464242499791770e958d510c90d24f878ae29682a65d9b62e48883489109d204c9051a2215e205212e23c4cf0b919953423e4648154c2e4f124c44ca8850889a9a889772e22269d84991142c42d532ad3d6541021b67895a0f727c499660a98f124cad15e15e4699a0f32764997225e4e43dc23c931729092d23e64823c869b624240976aa8678ab0ad0549562744b44e99e5d8d215633c2ec8105588220581142658464569021448899213e24c23e2bcab0e623c2bd7d119204c91a61b624cbb065902569221ee2262c2859411510f225d112b4518d30c92bc55c698af2eccd0a68f31134ec44ccf24c42c464f719e2568984ed134fcab2e565)
(k 9 16 0x1563242cc8d3343243249128c44469851992508398ab20634c9d0cb19210211e3999a19c334791b22064e95a0cf1cc0732256f11e4344e89132433c4789d49c54d0305111e668932bc28c23c9e9724a4812a43c84990b2261a48909e8b92a4224549461e4cd13f17213f32c931b61724f9220ab2e433c5595236cbb0499724e85c8d31b208634ccd0f21e22e49d2dc218da7b86694619c19c911764089d12e1cc24c204cf16e478222679023c95a04d8e61363c866946568504892bc0f2349420a13249d11f19224e579220ab2846d84893a334bb1d41520f24987512e3246903295a0752b42a53f111544699021e4cd0752741564b89d08124cb9115650ad08d33443415a169123644999219a40849844c9f206318e72163ccb90f308d3641b239a161e6498859a61b25196e096a9a42c4696e0c6568b91ce5d85784d88f08f28423c9132426c4f99a34c36c4994619a3c427c5190223cad08d1221ce509763a8468751721e4408a911555)))))))
(br 84
(k 9 16 0xab4ac57495a5e2dc81594558ca2742e8329ce1ee32c0775c4439ee9585da065288188199ea2839c9da4e6285d833a8a77a3225619e9393f25a2564bc8c9ee21a949033cc554ba8574c5049a564ec679035d51909d4d49f89ea5a9083dc629b613a33d0310d0bf2ad2b0cf4ec20690a6a1b64ad2f12f2768c85d8969b640d2713b13b51465a528385296508f4f424c24c36c5b9763cc4358c4d44d49d09d594cf0b293aba86c84ea8e9f8798db13a2acc509398a24e26a28a46af26c84ad870c54bc9fab612b24e1766dac218e9d893a6e4bd3d19c2ac678558934d42acc513532411e498b593b2aca5055a6a55455c93196469ee898868ab0969764ec1dc9708f24c9d05f8c927467a062066384b44b44518a17e5297652c24c9715724eba89692740c14a5d8bf0e62ac20cb705b90693ac62c62c69798e218b18294c755c53cbb0b1a763652f2564b41b2418528ee4b459a4e24e2fc67a06338468c909d98a2cc49c9d8ee55c3252d4bc3245d8db1262f81dcc517636c36cc70a53248f09d0ca0ee6288711a254cf08d0ee5f9ee27a0e29492b12b4b449d033950b)
(br 82
(k 9 19 0x1dc639ee09325ccb2522266295640c5b86384485d44c44cc51134e455cb30c62ec22543166859192222ae225131134e442c1a68597617683a1a1789d88ca4e738318930bb28634c9089594610a55d0d0bc434b30959268c9ee9780ce858d312d1a68389d8d925a7b8934bc81a9e1b641c43483883883a765d8338d91361dc8895711150c50d2d42d2f1ce1568990312908536440c4acdb119242838818d30ce858839ce5d88190731c21cc51072dd4f13c10e858971ee17632c42c5d9a61a649cb31ce1a6838598979a67b8ce1763dc32c95ade518938f72624ac8685d95342d2d0bb40c25c28c7b0599031763d90b1ceaf8698cb1ee31c42cc50c51669790ea182324344497634d2f09732c9317c0e71b64b98a0f732ca319a25e4849690d19642c8999218a18a7b90734c44c21cd31466384e96e40c8f0d30598ab176988890d317695a2617696844cbb276315270894849489d91325634c225294644c44c53b1574649492725a484f70f71a60ee4bd13252869de0d34b41a6498db4348c834c2acbb4b50b16524289889889926ab8648858d32451106713a28c29e498389b65da061b649c2ed0339cbf)
(k 9 16 0x2dc36c5b946041214594890890db25e8c93110210b49c9892a0950ce5bc8114695afa24244c450e21023a9561223b9130f724c19d0b2ac738db10e16528c8588c896a1640c89966678599a624220e8c8b293b44c0fd0b17e39cc50811130e53a42264092a4842068992120ea399e21617e9385fa561028989593521644d2f2ac4688591326221696834a5224e8184ac8126a1ec46a1a0e51a52136c17c25e8992a09521aca8e5069594e90749ca465211311c44ac9e922499760f621c224ab22613f2ac226224ab4bc5990225e23c598bf24c8198e0bb24e42c692264c455c44d270e741c24cd31133cc55d0b204b727440c7b8214a897610a46844c8598a234d30899764884688121a25e23c9390b17e4a89591317e489193dcab09124e12219e899270cb4348c9ee15412aca9552143dc8d10b34cb30a88d3111254bb2dc4642c679a2208d2dc5585b98a111544445632ca67a26176818d328ccd08912b2344349118a40c25c1b24284892e7b83a88528c638518852240ee518909273cc41d3b0c521a6d83dc678ee20c4485197e12639a2612710231c3f42c9d2ac25c28cbf10b31c2acc52064d8858889272269a9190754341d555155174a287b91a28a429660f30890d92344ea265190b2dcc9)))))))))
(br 102
(br 139
(br 144
(k 9 21 0x17215e2d25c94d18726e2bcb891a9e82ac8b1763085789b916172ac93d22450c9ba3611eaba3e61c77b4a5c45a4caa7e2e23cc5d8891295a4af0f334d3d2722523249989f216a081768fb2aac832a9f8d895e644b48d34f4c09396d411256485b2a1857d09f24e23c7791f0859162c67993d13d23e5db2a11f196458b1216c384493b13e1c4d314346d5d022c639122164ecd3236162176d08c2ae82ac538892bc2bc8598e4dc69a7a08d0e258ab2c294a08f91b2247995913eca84495961429a4489f9029e833c9e9712d2565950b3534752542e4574f311f10b2862c6ad93323e5d85d8f34e42fa47c9c941097534bb1853cd4717d19e569120bb2244f9192c4112c886445510a0b26a44491922c2251b09334d5d10b02ec8123d1f0f356d6d1d453c2b4e90919ce3cc27e40a3e34c2e6798e715e34ca7926102224cb5b5292d4294224a38ab0a3962ae869ada112162a3a7a204751392522064e4a3b0210b5b422c8150451c9cb1a152b8847d6d5645c4459396141022a86590321645aba081a6ea390b2526993e0559163bc3bcd30d34f441d1b2042be409722bc196458e727a14a39caf07893e698a694146c892ecc50799261cc47c3cd332bc0ea8198a097154cb0891622b4bb0cb2542bc6289327a42cd30579e632c5984f98a1725d90a29e8d823e1dc891025b8e70851724f84f8e71d42241dc812c4b504a85b9e6166254bb13326d630cb18e9f8498cb34c610a9a7a40c27cc50bb27a34c658e72c43cc5d89b99640d1f11f42c44c85903196ad91602e90a448950c2314648b10c71a63a93d29d55)
(br 136
(k 9 17 0x2da8d8a189d91b29c958959372724f4c505f29a4d93e0c526c970cf1ac21a588ee1622ec1ecc52bd1334c4cc5784cd3709b99e9ea1e5988f08796622646ccf2dc29a5889ba1e4f44989b94e1626299605951314e9c92f34c9592323632cbf18e26e26e2da5751951ca0851c53a6e24d490a3a4e4bccf11914a33d5b09ba7e1654dca695e9986589993f4dc1e4c713333d3d40c1362fcbb09b4dc8f93d0bb15629a5255b0bb4cc4e51f0bb4f52b1390bb50422d3d11e9189f8c52b64f44fca714b2c45d8a4a364cccb09b8d923cb3943087a7a62856891a7a2ed650bb4cd0339c15e53499a3e50432c99a7223e9e853d1f4ac30e8f89c95e58c56d1b08f49c564b1a665d86453d1470b547c9ea9a055a7a0d6958ea0af0e23a93d47c86aca11e4f45655b294b113311f4e4a784a865a729b88fa5613e23d412862cc2a65d51f2862cc4cc8f08b4dd3d36447c43ccb0ab27a5d8658bb27c598a39652365049e89ba1e11658cbb2dc4ccd3091a7a27a8f92b06905b1c44d8ab4e4a09492bc1c4bf314f3)
(br 140
(k 8 17 0x1d42a64acb55c45d5591d4534890a52ea31a3ab02266174a697d0b52254905f94aa29221712440cb5c4912940ea2e2558a524463aea5153d18a1662dc8f15629c63a7a1ee4ad4d18a31ac0832ca5514d08c24a41442e8c093e18427ca90d32643a84f4679293bc3bcaf12b12b2bc5d8c91227b89192b39c2ec99a06ca86043086593b2065297616e9584f95208f1ee5299214a48a8a11e33c166b7aa60f7634ab1530c95bd3d18b2de256a29534cc4f4c70650ab4acc55d54101a6558ea28a5ba7a27a5d8ac81d4f723c9b8b91321a655b1a6885b94715d47c40ccf0cf34c574a2a66103224224cf14714a6998a1a62bd293c447c4cd592460d356465886a6e3c4558564cf1de32c8f2d45c427d59314b48ae8ae8cb2d5290658d315e91832d0f3153d0b49761ce174658da245450b484f8731e44a4750c2ce93d294b1)
(br 134
(br 148
(k 7 11 0x594c68314895b4294448a911eca8b4a9e0ba214478b7224c50b6a825246993e26c528ab58c81040a9e09f20563156b2b0215216558ca48b1a8240b22132185710528d31960eab8aca1a62955d0f30ab1a632d650c0b525c55d314126449912d4b1)
(k 9 19 0x488b31d53b604126c69e22655517d1e262869899b0251c314f3132324c8aea17217e10a194ab245650b69120f35747116d6a43cc678b7352c08c0b222daac82047108596e33c890af2565487993251c2249f5f416a488a9099192308738428a192b5f4f728e1a63cd3315742c8901dc9127c2c642c932d43dce71491662bcc910b264755540f632c389760cb6052b13e5282dc698699123cd3312b39c5795e999811ced087784991e9d85b8714ac5cc5fcb1a661769d8b6a56c69ee0bb254cf0ab8cf17e2dc498ee8583d81ec893cc2249f0bb1c42bd2b0af2dcc565411b32c63a1609f16e859a62bc23c5f865a662dcf70af0f311e558b705ba563b85ba8e1e22049f3144ec27c52a460ee9597617f4dca399eb2a8219e2ca8591f24e4ac205551a23656909112b048a56b28c5504315230c55742921c58d14a09153d752d25752f0912ea0e2132b28b294a315414ccac89793328242d555c458834c459e21551a241c4496228656c2c5372d218a91b6232a6849112321634c799e2ac852d371650f342c959a65d48d8f7266c08b48b1302c48479551ee33cb685fa561320b72a4f30bf2444f8cf0bf11e5daca12b1c410295b52628698429e655c5284acbb4ec890913454108501dc61244a512a324628790a52c429459089852a663b842899aca4d8da92353c1ee5d84b9a616265885956958e20f2264488851b268ae20bf24422448aca26464a92a2834c68a6647c22c44816ca519e3887b9320a394a3cae219ec085659d17151cb10a39335042e63894f5c55d04cae2da8d0879ab25b4699711335f4f13142d43cc7b85d0d32548f9121261a22651f1ee0499eea09923a8b15541c4448b896d314244a393329422c344589ee6ca8a079038a8a2e88a0b131499112244aa82296a0ba42862834912be81e4b11160e27886910a2642bc7388f9e2448224b1244a561539))
(br 148
(k 8 13 0x10755ca3b0e14561cbb14552c5b4a483bc599075244accb514d30c5292256b28b69492862924ad075151b0b327c524ef12b53d4529a574b291f3dc16e9594f26e2da8f907069a5630ea1b220bb4ac4da92b186290257b229593719d53c605372864acc55b45b427eb6a6e53c3dce918ab188dada95aca13e2b45d893524314798f715e34d3d03084daca7b88116d2ca6584085db2a7794a0bf09911ad48894ad4550459423c6c4a504494a1d5650d4b2a62a7a5b45142d4b28c51071021b5456a418ab6945225810c50c52cac09720ad912a697113f5a4272b698a2d214ab6a7a17625679879a3e246838739563dc678499a60ea65acac896229a0a1ab6b1aca53c594594d30d35759d040b526443289915a10233cb50691026281e652aca34c5a8678f33141e68f8629de49912b6841ccf1de16a594f31a6a488394308d52434d2b514f1)
(br 158
(k 9 18 0x54c24d491650712942ad6f123266a99555645749f93914b4cc3cd2b1a6133166778478479ee4fcf313333c69ade2cc6285f926528d919e24611e9f92b116548458a5a56558529921b25da8a16617e4e4ab0598d95152b0b307b2ad2307795e14a598d30d92ec2ec6499e3989191317640c294f319e47aa60b348c1e457a062ec5cc89a721566598e196478b999e2fcf712e2ec8187b93f5bc458679a614e33c4c9030b3192264710855940826590311e5285d8a717e2c8214b311e26464a92a2822cb321640c5d85585994a1b25f8993dc2ec599a61662b4478ab2e6594cf54c915c44e414a0b32948f0e2052aa8c5565531655a41c423c208711d40e24794a0e262ae212323e2cc3ccc51d4ab047916116528294714fc0e2398a534c294c551443c2dc57ad215e9ca6e0d0a8ab49725883bc738cb19e459751691e69f80eab2ad269832d450eac482544286587b90a1963a86992aa484594a26591244810c7079956578575233dc11e3ccaf12725615e919ee19663ade0e731c1e647a4e4ac8b0f72662ec4585595e3cc48d0312352c3bd57079a9695aa62a613b54d3334c32a33cd315e9ba820c88620af34c4c8698f34dc6382ecad24d651d4c2869834caf26423c5655b1692e4978a9ae25b856c979ee40cc72140ab54c2c4578ab5bca38818ab31c7516eba8659371261e60d6699561322ac5baa64a84c8b314e1b232cb28699325b811a594a4b625641ad890bb654d309317629c2dc991727b86985b9e69f88a0ab2ec214b717165495514d1)
(k 9 16 0xf72ca5bc2c65952b54c638b28ef5146143dcab08f2a6b286298551454cc744c28a7b94753c286b885c5650559ee4285592a4dc4cb0a2a61a655937045a6eb296a04996ac0aaa1a615614a449ee14ab2a8a488be85b48b2264ac893dc69a8a1532261b2a29ee2569995631c2acb514728a4cd3708f14731d4309593354c2fd4518e3149baaa0cb26e1ee31d1309b98a7988991e3a56d2861a61e69b889ace1a6a192b67431d55595410cb1e62cc8784f87734c1acb895525e1a608b2cc710f72254523e3985a82949b09b514a791f1c45684bca2a264483bc7ba26a985da0e3029b91e18a18a3247115a1542da918ea2d4ab2c414515647cbb58c6593f0ef2bc594a99432aa5144dd4734c59416e398bb16216259a8a47caa8a291e7b82d51f2ca2acc73442dc4dd3f0b32bc22d1f0af2fc314d308f88f8b18eeb69e65fcb388fa9e23ea19492565d8c70264af34c47c699161a655a0e2c609314eb189996e5d89b1162662bcb30b10af314d33bc20e51cd304da0e2ad331372cc4cd1f33cf1)))))))
(br 104
(br 88
(k 9 20 0x4f44788f95629a9b95108f1072ac49d3711f4f53921a2724c48f1394dc408b95644dd430b714e2e50b1710b35f49b8b7a1624d1b11f1234dd0711b5345bc9b8879891553d159435551112620f359488919565a5040a1e27a2046d8ea54447d11232ca88793d6142768d8558b7a362b288888a322b2a984c4db1e634c4c5514344348d93d232a18eaba81448d0ef09309620cb709332c53865a1e272478f20298a24697611a10e09a5b8a711e3c8bb1844c821c4b9ee43c25cef11e3887b8699e60f324cb70771366588190e2565385b89b12e878ab93b3bc6d5140e24b84b8b32dc2ecad0bb2bc4c89f14e0933dc5789f11b41c1c43ca1a10e2354509f15e5599611b21e6586593e25c32caf1563a83dd130f742c978af11b0a748c5d92b41c4bc3a88710d27c4c93b28a879a60ae27c5548d8b3286c388d9114bc22c4b92f0452641248943449c8d95615639865a8a6d847d370519b22625791f1550ae498812768d85d8931a62bcb91571b24ed453bd3509b94e19640c579362861551542923c50c830ab031196a193909b1448b07b25c4dc2bc8f07991e21e399361a64f8478798269068d9260f726c4f85792613618cb711e22279a1a3c8418871460e64987987523c6109705d27c10e4989f1561dc81887a22418989032224790214613440839a7223c4d50d029d3b4d43d0a70cb23c7507527223d4d224b5)
(br 85
(k 7 15 0x12340c4ba3e09913e4f50b31c578bb047a0624440c951325f829d2b2722166388d9768385d8b713e4fc5390b0a74dcd309389790315ea897624e40d3d36c4dc2049311a22cb726e49c2fc5d8a30b72542dc931163ba3e17e1162644689517e8f9274fc42c1dcbb4bc49c368cb2b64ac9b8bf21c2ec8f0811324b823e9792326649cbb27cf3)
(br 109
(k 8 20 0x4b95e1dea38838839196349393304ed1b4cc46d793bc15e51d1b185236514caa3220e86aa25942325154740c15e81a7a5385784ac27686a8e8d90729c8928a9893926a4ec9590d1e640c8d9230ab95e44481a7a08f11257889a368784091b21a93813e4450f34c4ec28cef22211a5383b9262dd1b0950752144495e49d3318d2065e50710d10725687aca04f9de2045ba2640c8389d89790a2bd230af1852aa1269a9de51c83a3627686aa25d898844d571574dc1ac97a2232cb714f1594dcaf89f25e5389aa0e8582049ba165144785389f09f25e5a89943428a9d8af27a9189e8a48af11e978978599234f4b2a7226e9890d0cb0ad594ca8990874ec57a568784a8124952bc254a29220ea568869512a621ca696a8c8578a48cb10a24446893132bc88cb1a1122f29a945102268bc8b51844c44c5552922928c9351d42bc10a5992e2642cc658af2d44d4ad0a995e5b84ec3b29c2dc598ad23d5146cf7)
(br 91
(k 9 18 0x23e25648c2ec8913547c9999623e5189c8469966c85344f91f21e063aaa2144aa624ad7132c5f89942c48c21e42c9513e6586589e8cb48c18d1b09942ca712f10f1325393723644d110512bc4bc9592669820d310d944c8f8a7053a4646c0834c51b13544cd909f24ca32365453109aa36a283653150424d471130aaaae988af4cc535391354f451424d134ac44d2f20e10a11e4aa3223651498a1e1352628d91347cbb3bc1192d4af8a690a1f88915a1b21262a21966c93d5148f87e23e106a6a6a468a88791122be3092a16a1b20d951406a42aaa4d91f23427c46c932b4604a2898a364a88f8ad1062cc6c8af1a632d5f14410a10a6596a1e424c8908790254c47865a362bc951b221ab28c628a4f448d0712b0852cd1919621e6989189e8934ad0b21c11446420c6b1264e45950d2148f84aa6a4c9ee12e33a14622c8d92a146ad89893919443424d1b4ad1f08f89e93543cab89591f49c6b0d332c2628f90a27e46c9342c21e9890d27a2ae77808d544f155c8689893546d1f2ec0a2a8e55d3126a4cc9188f24c87824d5746c42c89aca10a5944ca1a13154c4d51b21a8f8a288f10b4ac869967b8ad84691b554ba96526a11f21446d5511e4c89a91212e2ec45846a3622444c8551451465364f3)
(k 9 17 0x2e40ea5789b3bc8190b05791b3bca71230818ea4980ea8194e2367b9360ea85824c852e414e4290b28c26c8195a638538af0f710308512a878f74f443c8921c3dc819261724d50b34c12f46c8f8cb0bb23c5a8d308f3bc930599ee3bc5d90e13f23e3bc44c778d346c9322243c9707b8871350f20ea5149116a236979662364a83892e16a5c89912b0b1a3e2268da8e3bca324cbf3cc2664ac51c3a8872ec4cd650bb2250f10f48c08b29a5da3e08f9e29188f98e4ac48d3728a44c1d519063434cb41c22c0aa8f95115121a8390f26e4fc31c7932c26e878a8a624bc869a68584d48383c4754648784585caa28f97623e44c5d8b92bcef0d926626e43c93a161662c622ca304315112a2a8871165d85da4e0972cd370bf176434cb47cf313712b43c4dd2313b41c5951315e47c4ac5151308941c8fa7212f43c41d2323c23e9a891a266386993b20446a262269b889a562a23652315e49c2ed1f18e17e31d0b4c42464cc8f0d34dca2a32262514b903b8ea07741c3ccb305707557cbf0752d43292216a4283b9271a6408af0752242fc990b52e50d3dc9f)))))
(br 90
(br 136
(br 115
(k 7 13 0x46c3582a2479621ac67a6e13713727c26e5f8ea4c8a4a861962563b95911e256a19021025c98a0a358c31465194ab5cc568bf29e79854cab4ac22d230a49024dc8d89b91615a6399610211b595491721022e4459225da3e0f353c545231492729386793523e18a9c88f93552448c13d1f5456343429c0e665a6611b29c58c8d9761562ed1f24446c5d99e2e42b4da9020559964883b91e2b64d82448f2564096210212a2157d085634a68b931531)
(k 9 20 0x565372762ca2dd2b09f16210262a6287826659a3628e89a6248444c44d192969b887a7613721e3b8b714e9988ca5e1664dc44d4746cd324e0a346d1f11b23e44cbb33c43c6288999e47c22669a365f88d98e09da1e8d93732c15a4dc53c8b15724e4184592e26e5199e1160e66596e09316eae865a6a1364ac59a9a878a18b70b70ee8f859a4e27c878a72ec19e3c4869222645c97e07733c25e8697e43c21e4dc7717e989a62ce32c59d132861169b8bf26226cc742c2bc898314c712e59ca78a890629e44d4325e2cc29c2dc9fa269999e16e2c40ee26256a261225999e29d370a725e9584c52f48c29c634bc85894359513113045a264e56531527062849a9e2ed652324c44ac534a498a4644dd314cd0f12b26225c4dc35835a264342c5312dc26e8790e2b25389881dd3129e9b84b8bb44ccf10d26ea18a1887a6e4c4c742cdb13321634c26c26e4f9a628c5788f1668784c50b2fc49c8797621e4dccb04dc7929c102a398a1321e45fa16638162aca6224e31d431310d31063c82e9192444d50f29c4ec21e408611221e43aa624ccb308da625f8595631760bb1dd4712728e63a2667a062422dc314858cf16f25c314af16115e959492862cd2721e2265f88585f93333d0d09f0544c5264588792c25b8bf045a3644c61cb30971a42cd5b1791164a8bf33d370bb21e32c5242044dc488cac28abae62bea799e2ae4ac24cad2bc10e4f97e02993e4588f1262ac518af09f2fc19e459662b8408958ea09f2444a8d6122204691322c497069191204308a88f2194b747cf3))
(br 152
(br 154
(k 8 16 0x6585d05d42c29c55a36a884984a4930ee41a9e1dc5b8e70cf24d5109332c8105d05d1ec55af20e720424c818911ce2fc7b2e41dc6048105b87b99e40aa25684f8610cf1263dc812a42062e8cb020d2b29ec090208a174772c41024a4559036043094a14e29429c9112f2524f819626a524986109f0cb2444ec932c4790930bf0f63c4910ee126418ab0a1906588398ab1621643c99616632c8103c93e5682052b0821442c8bf14e184a31d40c2408408678b718454b025e495)
(br 170
(k 7 14 0x11e54c4fabe28c3b9021de2c2698e70599263dc539b69d8858a99024dcb10b116e3083c447afe2769b858aa616223c6124427c314499024289090b5c42444dc4784dd0f564b11592043dc44cef18e4f8bf0811224988784992146c9b9ce3a830857abe09f244498af8f22e81e451242b8846d6311b11e3c90b26e58852465abe126308b12057d08992b3dc2ecef1a61030ee2a4c536c738611372265882e8950c22a41dcb12dd4d)
(br 186
(k 8 13 0x204269ee29c204cf07b90233c7387b9223081449f081106a38790514acc50f70e70cb24563048ac64aca8a3640c4096213f32c67a1610642ca389f16310b2c244c9f13b4ac8108583999e1ed1b23e2c6738810613c49117420c858679223dc28e126959024648d87954420c42c9581943144c8d895827c478ca189064098a21658a9a28e0bf11e488c210b46cb1294244f71ce528629b62ac2ac3c91f14649845818a0646c59a3636c559221222899e0931e48f8cb42c36c8190b1643bcf108d8f72442454718436c2468d90b5bc196a1a1a136288289562c63bc85903564b11271ee47c47d471de2367384798e15a6586784f9ee598678678ef27c518e719612663ac61ee3bd2b20475)
(br 210
(k 8 17 0x528a4839d2950cad8b892621e28e81ac2246ac8b15f43a81d50f11f40c16e8c87b8b743cc50b719e2b64991f46c3dc1668792b46d2916220647c95a16a68b883c83c94a42c40a5214a3bc6118133c13e4083287524c4a8a910319e3c98a147604b99192e2588878c55656d17d10a0b42e87b9222be51c4294a10a948be962122144308eabc8b08228b10c224571040cb8ac2a38b890354c2a579057ca38f2b88ab2b6948a9a922c57d0f719e2ae778e7206172276b0a1e47c43d291631a95f4bb991177584b8a360ea314af04315e58a9a1623dd594cc1d45689f03a98a629630ee0ee8793ea69761d4878cab98a68d08eab081ee49a3643cad07742c812f20f217633c5f8db1ce328490bf16424cf10bf1452904f90f204288ad2e42944085293e252878ad2a423e42c8b27e4885f43aa92126176408510ea294850cf1e458c91184236b88752c55d)
(k 9 16 0x33c7388a11e2dd0f1e44289598f1022c653d0f5c57317139c196408cf6c41e5035f41135f43aa822c58101d52b435392f20511628688156442c9493b1b633c4a4b896e0398650ea4988b1e443c8158c0f23aa720ca1d4bb0678770a228c750311945c8a927c2066057d0f209b1e4510c22e4855742c42a658c3b90214430b02116188b90812a424c3a8f2b680c41940c4750ba144931e45586113e25e1ee8f8c6a3617647c81a9e19e31c53cf71deb19470299031a66784fa9e878498970f727d2b1a912a21625687b023b90229e4ac3b8852e450c53c3b893204b15345c45e4e70751669d84e54b60425239c755442c4698599de42c2c6c099e39c9b858ad64fcb095b28626ea38ea5442043aa52c38d09710eabc848c5599628e1d45590b40c42c94a3e20621e698f71de9d8204751625e4e72956d0910a1b424084096219e0ca53c810c2342489261ce54c2ec2ccef4ec4ec8fa5225e818948bb42ca518d3422a6b883c83c91e588b91522c240a46ae81ee16287a162525b8ab10b48ccb094a4621a958658cf53c9b895a362364cd79242738998cf25e19e858584cf0c75c54715681afa0ef1ee9d87b8a393e8f831c9f15e8184880c4911d41d4850b09894eca79022bc24ca388147ccf02449313e40c5d05121440c7528e7381521458d2f28f8959025b8b1535b5)))))
(br 144
(br 68
(k 9 19 0x19e939071de19e63836ca50c71d4659233bc58d071ce42c23c73a064585283a9b62c673a360e71d5510565031d4738b71962c867867a0632cd351c226da9854e46d4ca89b0930f60e736c6794622c6988f1d41ce4291f27618e39c431de2724a4a093b2864588caa220e69842a5e529761b62360aa678ea56810231ce70e70931d4236959b634c8590365447cf358c16e798ca9b68983aab2aa8a18ac88f94a49c58c4ed1b4bcbb15a0ea798adac24ac39c42ca54a424c1dc478f32955128222622652a7211f39c6daaa0810a5126478c71d423c15c3cc7b12923c75154544498a888136c28c4995947d9d07b14a34b2ab6833d131ce15157c94a560e72ec6789495736c33caf1a627e65a0e03194a2565babe2c44985890e2ae679de0cf44c479552864dc658e73cc31c978cb19e85afa08b1d415c169461261d42ec6b0f428c550970ea2685f88f96e33c33caf07b29c1549309a418538934e436c33c9316e204ad09b83aa3ec38ef0aab0e8388392a18e1a68383aa6e81b020e72a2614bc95947c658ef0af15547c65a267983023028396e39c24cdb5545557d11f2b2c29611030b198e5d85ca6628612e89a3642c8faf20a541d291a53505106b14323e798aa1dc4181e8b21460473cc810f620c650b70b73cc5d85b91f46c24caf1961ec16133d1b2546902bc6d87399e5186791e188ea18e33c33c6d8f32bc22cef067a0e20e6d8579e61627790358c226678b71de6988396339d810f30ef11f2ec658579b623e7996e1d4256499ce02896e838f60af20689849a3e41ccf2154d)
(k 9 19 0x850b798a23e94862ab255d1324c77a3e4ac8388faaa2b4659030c539d9109303bd512ec6d4cf1d432c28683a0620e8d92b1de0baaa98a19694ac24085349f12e1ce94828d1f1de4982a8655440e719e8d9512ec2ba949513ccaa90a19e31cad0858f329a205291a4b90cf12a31441067ac2049ac240b6a1961d44296113694979075314510a50c8aba33c6a4215914a4c29352aa5648109a13e5c97902dcbb1ce19133a5da3e4086148112a2bccf14ea8825c810972dc1744a818e81902a68770ca0e63a88527cc516412a47c2c24aa060872dccb07992a2064795611e73828d1f0b918e8992b24c810408e719e3cc951a41d47980be7385ba3e3bc67ac627651ca0a2653c2dd552ec8514a308a18ac91e2aa3d8628a24d41020750a48f1140a45506a2b2268358771591d45d6a408f1023a852308779591b65351915923225c3986120c529620972042c2948d21063089482fc478e6308b13cc1143146508215a2885c8d2196268359624582523492609331c8108128c31c870c720c27d030c519e102328948d22c48b06125612b41d2908331458825c6916279a3621823644c9316d47c11635a1633c6918a18a408b14fc1061cc61254a9))
(br 140
(k 9 16 0x604a8a562a4f70bf314a38cf1952a25d8538990b72a22a2ae84ec9f9b62dd630a88b0a369493b23e5c54d0c72dd2736c558bf11e7b8a39de33d4120c1de518d317e40c36c34c870772cc51ccb12929c24cbf0ab2dcf74ac12636c62a9a08936d290cb2dc574a543c2dc294614caaa216ea69122e43a9763084487b86d90f2061ee95ae21968fa9a27e6345e571564634ac8a98caa6eae8ac9eec0840ccf2ea12632cf750461429d330ef2ec6142ac9310a2b251ccb17230aa6865b6a7b8438a4a5e4cc9b99e27629ac2a0e20eca85983dd4d2ec534cb47d512442761963187b88f23e32c918ea868698db11f434730ef1ee40d370911ee5588689792317121c1cd2b5d41474dc9d8876b45b5630cb5c5b50612ac19e9d846cef47d955440f2b6830aba2243aa520cf1e41dc5507789f19e3c9031121545d91e28e3a8ab534b10db0c88ea1431d4b106797151c9910f1b6948910d21b632c7790aa68588cf5b456c95aea27622629a5d92b2464ec599de16e4289d9b61de51c9595e32d51033d4d0ef294890c219e34ac20cf0d22154d17514336c75067b1a2ea3a92223e2ea920752442ec818db19643cb1564f1)
(br 134
(k 9 20 0x25e28693afa28e1d417d36d471561669da4e17124c40a5e1e28faea28e17d634b6a362f2978c0a562662c6978ab9634cc7ba364fc9305b4ef18d5851b4ec1127b93b16e9581d4f719e4cc4c95e1633dcbc88dab673b2a16e4cca390b48d4102ec8905d99e48c46c27d134cd9550409b2e61125fb2a525413125e52f24e47d5d0caa820f35253f2764dc93ab213b23ea4aa20690a2152499491023cc4cafa26e0f618e4993316ea089909942c890db2b25042164ed1b13b28299873a5648c931d44ec2ec1dcf70c20ea408995040e65b8f742d5109db428faaa2c444ca085f4c54ac4ac5745785592f2aebea26998634575913025b5b547c162daa4e2762a22951f1610af2c527087ae295b0a1334bc5f52b23eaaa720c220458c8792715e41d9506114329e29e49aa249c29ea88a22a2b8939292be831c26ce70e72049d8af65541032c3a902da9611416556d08917d544b11a912632c1d5790930b21636048913b112d08c0b525248119b10b24c3a8bf5442fd710838b34ed610f71e627eb09491cea0aba0f71021ee9592706143c32d0758458b4a948ba8a48896044c820e58d2907b53d49044a3eac90229e0a3a26be9816842255929264541058da1554c89893025d424d492b278814c29ce723e32c4c922184448a091f605790a90cf20427c5b8cf0c29484981d424c8133c1eca512936d6316e44844c615e41a4658f2b08678ab0ab27c8f8af05322648c3cd2b23e4981dcab32c5b839c9b8a65185585f8ab24c5793214a0a339c8116e2441dccb0531e439c7b03b8ab47c9961c24c3d87999e0cf2244994615e4c857996051224408992dd5b0930f62444f8ab08f99e176738cb20436c99255510208af14e39c750208ea6584586b0f626448861102112498499061026587a0f22280f6538af17625c2dc932241dc9109132c4d2c535)
(br 154
(k 9 18 0x31c174518993c4bc8174cf156488a996232d1f282584958748a893b2ae58c4dc9f25e958bca4e3220b34dc12ea885cab2789e615a638cb47d0b057912292b293f0a34a44c805d8cb47c89605590abb421ee948791a659549204224819870f712b61c81902255910c089914634c53a923097910328610619e81a3e4bc95962102644bc8bc8e61a65c8f12445e4949035850f1370cf0892a2488f116232294a3e19eb083c5491552a2b09de1de09139c7b8bc9de3c5491492a256c749475843bc3bd51162aa86152f2be1eec7b2aa89a92922a27896516225ea0a561ee5e433d511512c537165352684aa85488b5e432e5fd553826c4d68b7aba5cc3dc4dd5b156c28c299515e6b47baf2a8a3eb181e68faf21663a4488678e747d492c20f7504b0a5693a360558c233d6111f604788b2a722c4161555850ef3a5511432c23a44cd494a41768f929246246698db11f42c65a9e2f215646cb111f4a44089c9e22062ec6da922fe4ac4a5672725e56149d070730912ac3dc778bf07b166679220ee32c4946cc0858a6e20e558c707b2e5790d30b72c46110217624c778b719e2fc24d730b10e62e41d4ab2bc3dc5f8ab32c3dc1268d8ab172644910f73a4aaa3ea88224cf1ee126b9863857a364dd650bb19e8182ac7732d4114709318427677aa210211220565165184a899e1b627c5b8ab0b310750ccf4cc26ea884188115ab28a895e32cf758513)
(k 9 18 0x2ec32cf10991332c52311f4ac36d272c20ee54c998cf0db49c911370890894dcb10bb19e51d531562aa24eb2937504314b298e137595610b19761626285d8f356c2ad330f347cf144c27623c2c53f54c6053718e584788628789372c467858a3e2e29995e878b681e5911e210624c458b2912165644b696279832d650f1302b6887aba40a3e584204a08bf25e2ca4ec3c54d0f15b42047b8db1632dd6143c24c579e60c52865894139c2a6b28b2b024e4b6a3e9586d82a832c892bcf1059ac22c2d490219658a6e23e2bab689b88913717e8f95b17953cc49914fd652864acf104093712b47d81534b8829d1f0b72ba6596227626e7489fa56a0a1614d286b68a6a66181644604b58db4ec20533286c8aca30232250d655f4594c692b302b696214d2253906b11e13e2153b1a632d610b0b022da54aba1670db286428658db4ec2ecab584588c219616e44863af250c5f851840976679e283a5219636c41d371ce22633d331e62a6226999de2aa978839372de11278a3e0b736c36d0714d3bc798e723e958a7839caf16347c5fa5628251c4fd4319e4bcad895a9e165102b9a3eb6836d2b58423eb18558af08b17651c46c811b6738cb5b419eb28af0c215665ac28385954f14f47c9d87b8b2a3e1965f995097a8647c935b50b4a5510b096516325616d47c811e625641da50e75c51b067a0e1b6449e29483c43c4db2243c819e7887624cc09021b69c89907923e48a1e10231c6792750549)))))))
(br 83
(br 136
(k 9 21 0x43ca892126a29e9894650c4d88b1669b8ab33c4d46d9472dd1b1762fc26a4c51b31c6584ec8c85bd2f4f426a67a62879a62621b68da561651926d8d92b651c95933176938478544db2428da461668f8a189b94649c1e50f12e1431d41749110a2548b14313543c5fa3623e1e45d89f17e11b1e50f10f13546c55922658908792621269a98e2b21e48d8c712613d31c4c53725ea19b613d27e5f89899e27a878ac8a391b27e4d4bf2629b9a6858a193b13f15665853d0b14743d3708526a97823ccb09b4bc5f95e49c49ca49432624f4db01e531132a38bca6e26e859650831631263ca7a28e4c451c4ca7a5798e28e4ec908399754bc565270954c410634d432b653c4c4bf4d4cf40c5942152308d4d45d84298a20636c4591e1768f856c50c7540c959330991462da3a99548d3709f85d93f1d5234344fc4fc39839a669b92f098a06959561754d43156d2864fc4d4a189a95f32a9b9231354cd5105bd37266a495f2b655c4d54727e266a8aca26a9089993527e27e86aba10d0ad0765bd37544958b6a864fd7717915f1569a89aa7e4dd3146ce7)
(br 120
(k 8 18 0x1461266d843cb132d0b0c404190ab199e458af16534c26e49c49c6787614733c97929262b79b60cb36c91a861b649867848a628788597e2164dc989a68d88584a85b91a24448c4487521e589961464c84c97e11b32cab09b09f42c5599e0cb26a8d865a46246578918874ac46c94a9269a0e26e23eb1a8e23ea79271b69e86daaa544a28a796123e5c4a8a4609319e36ca79274f449c90a861325fa5e2caa48878a390b47c9188f956485590cf246306266679236145f9431235c433c6d8ab13eb58a292612a2145cab28c85c84511a244528754c433c5c8af0cf28c1ecb317e2ec264c711b34c47cab09503515d1d4910db224cb4d50302cc28caf56c3d8598c727e45a4620e69869a5613e2dcbb14921a256579b61262dc2dd6b2be33c24c949b61461326d87b16e9a84c4d92c62bd2346cef)
(br 88
(k 9 18 0x1960bc3591a21c4b88b192368468c21cc0ba4688f0c21cc830610e621a3693221e4c44c421c7304d23c859063c88680b348c6da628d90d5bc9b89491f21a0db4a486a861129caca2de1635949c9212629b90d232ac8aa89e9592526db2a1472468d898a3649c95a7651c5444c465a369188ca3e2acac9075bc51c39d4314315e919590a8a862463dc8fab28c9554342aca1a7aba8ea11a033d1b10e359222b90d17212421c948818d32e42aa1d85c90615cc89310871251b21a36833c9104921c6119108d1242453110e3c832d1b15e34c5e50314343432d590d308b47c578ad99639c818e623e43c2cc43ccb11b34c6dade40c32c59a522b8ea1160ea40c2d8732b42b4970368830be1ac352444fc8f87b2343088d93255851899152092568518750970b922c2ac7791f21e4a4932b42b434c4921c21c9921a36818c3993210d20c771162e84a49c8c90c22de3a8ae0d35e498883124558a19724680e6be9592ba2065150f4c479115351192360824586110e1dc24419640c8f50c50c4906988f4dc86ab23a80a4751ce3982764a5371741791746b0ee8d82e8f61244791a0939221dc5d02b8ea17c174630ee458490e644883824a1e4641a61dd0f23247c2e8611cc2cc8f92320e42c8ca6e2621061d9431262241dc22a328d83b88924e2621aa1a3c94a0930b61b50f0ba29423c6102e8ee1ec3c9322321191ac08a268b621a19e3988f1744c4571e42623c8921324f4988c2236262248a91b48306d27c5e48c83c9394342cc698cb09f1cc46d231b616647ade1de39d2908b2ac1668f8869ce21a42c8799640c4c48ca6e19639d2915d1234c4b295546d431d4c5)
(br 144
(k 8 15 0x1ce1767794a40c8583092a5540824191a0a30cf1b6638490e611a478ea20632c69812673aaa4d42b4cf46c950ca16e2ec22cc702b8d25788f09ea7639a0e39c1d4af27647c48c9ba060e61dd1b0aca0e23c36c3ba3640c8b0c42162388303baba8d90a03da861a48f976214478c2529121061291b44f43495a9a85d1122344f862aaa1944a95202091a164308ad01891a19e5688a1a53511208d54422c8599e19e578a7a361ceaa90a10e214c52e423420641c57ac21b611663840c8d9ce23c0c4c722446c8d2b2aa8ea10b4f4450692a42243a84582c8ae21640c731563d81ec751241d45d11e08b2364dc7b15623c61294c9)
(br 152
(k 9 16 0xb7087a6a0f63a82cd2918e4291a13533c2c875254418f22ac114ad08509587746c46cad0db49c40d1f08518e8c81ed4527618c9aa1e3c94a0a550c5fa1606d24c36c5b85b8f22285d12a1454a48d91a54806524c5587223485039d35046d794d4d91292148d15a2c820d032943a843ccf10f05921415c45035a6a3a91a16e4181648511e18e4d93e06393e3a83a99e5692f46d1b11a94877a4e236918778cb09334d0f10d39c8f89491f42c1d49b8c1a368185fc6386a21e9e82c91a9d94a3c84a4790739031b642c6508d175452aa19e6295218820c3c85d2dc3d87507521432c7919e4d50f06512c418bb10f1d4164852aa468318658ea17e2dd2b2945582cc8194a2525b8cf11b2ac22c40c234529ce8d97619e419b20cf214514ab2e46104aa3249c8f86d89dac68d848c7542c08323443c4699e2ac6509188d2165588599e42a8a0ea27c49aaa08d8e66793b0679460cf46c731d41271d49f4340da5cc48d3d32c959562e45683a92a9a88d8598cb1d432d0d06c8cb1746311b10d32c9ea7610f18cad0568e620cab13b1564284f8ab1b62b48f29491)
(k 9 16 0x959372be4ed0b11b0a911b2944688932417e8d87520c2920f66ca3640cbb05595f46d2b4d44ac85852a7633c9e92743c276236778d343c6d84f46da7636465a0e12653c32d4542c1269ea0628a27a64aaa918498c915624e4cc9183da6a5289d86da6a2152b4341471d42dc5f89343c5d886943224a50452e421e9a9529486284284517603d2a45d0bb2942943dc89325450894a51913d26a28e869190b94ed47434a285590d2149e92926a2462fc752642e489089234831192362641952908d932236948b315c2544c8e607529436c994341cc20d192ac10a778164993dc739352e40cb2945912947c5c90d2252b01947b2244684388d39c14a9496e1d4559761352344487514a1128c992a885bc9ea3225e08f2944ca464ad0f0cf1568586992b2462ba8ca1a1450b324c514bf12f4650d2aa8d8b2874a469c8a289da3e4ac9182ad072aa1a69b91f1231569589da1a9c851d1b0d904d46c1262e8c21a81aa1a4ac184950ef020639af2b1a364dc564ab1d42c68da1630a91a6a0f72241a6998999ee26e8f87518d48c6353b5642e43a91b51ca4a32c0841d2323e20e4aca489aa725589cafa2b24d4b90b916f5645649d9568c813e4653b05d8b34ed1f52452939093af24ed3513286858c8ca922769aa36c888196f0bf0ab47c2e44d53741d23032d1f2569b8b942c1568f93709b86a4ac3bc65a3e0ea0ecf758c17347c95ac65281d92a8d84c8a502fd3746c0d5492569a848d3d23633d0b51432c8f89193b2ad390b317642c95895956099abe8f94a1561d51b0ab0ea498308738c62145c8ab0ef1d451a462650d0a385c87348c97afa28a2360963990a4345594a156168598ba0cb4ec1765290e24c23cab13e33c6503090e10e2946dafa33c4f92a2da4ec2e2b793b5d44ed0d28e11f5d5591d51954491))))))
(br 69
(br 167
(br 162
(k 8 15 0x1ee1ee988678679b2286838934a455d2742c818738d920e27a628b19474a44986d8b71662fd0b48c5c42ec858c61b64c87ba562163dcf310b33d0d12b1ce2566590710736c9384a4e70e72ec24cef48c51c498bf0e753467a068c82fc85a6e2eca3848ca39b255cef12331c838b89191e67b88195749d1314949cc08d92a25d8498db28e949632aa14a49c911491512146c9921ee9585947b8bb434778cf3cc2563a529246b882e85d96e54c818678b73cc2dd230b72944a4db0a69292ec5f84b99e1ee799261ee33d0b4c51b)
(br 98
(k 8 15 0x2c46795e26c859030f339c2948f84099e48c419661e66d87999609d9064ad211111e69b90d29224248d3d12720e4449d888a5647d396142241ce4087b1944a46919614a2241752106d2c42527c25c5ca3677859a3e32c6d90b20634c40ccf0771de40c659ce49840c4dc85a2205336d0d49c83839d110e740c8390b48c13f3cc5d8b94442cc5da1a1e285878a06262a9a3e28e5544ed1f1de23e8587784fa6ec2a42242172588f1465590f71e62163cc870f71766d9270f747c2ecef0d3058a0e6d8cb27c23e799470f320c838f709f25ccf05297620e4f8499722ccc750c2dc4f88191b33c23c9909f2a4bf)
(br 154
(k 8 17 0x3dc544948cf42c93893a2641c15c859071ce918838aba1690895867a4e88815c94af2176a1863a3e09f584e90af0f12dc88852ac260454a1a11223e5d972348444d90b342c2ec14c3895e2fc132a896e86851c5712147c8693d1b2a98678a510b23e5b9e24a8f325620c6989f19e0a933cb30d92fd0b2461e242d1f17930a2e45f8409831e64dd610f754d130ad2f25548f8bf972838bf1762dd0b25648c8988990736c52436cbb3bc3dc6796617633ce71a61ce2bc8f8ef11f33c2e49f3cd0d113246246838b310732cc761c434738cf1133bc698a3a0e0bf33d0b09d9de216678c71a6598cb56c41c658b30cb47c3c4bf0244f147c4c5110789662ae8fa4250c8399e39d03)
(k 9 18 0x1a609947c4d88891e5b89f13d22227a8f95e24224c8896627a2e423c8fa224acbb1212fa568889072422223c51f4e4286be94d11236411a33cf129a23ea9a7a0a3911234f12fa54c9ba724a8564b8a7a54c8d8f110b5842864dd2127aa88888a9a560f34449da3e41d392942642245894a868a091f085a4647c36c544b746c58a620d912647d134e40992545da8247d0d04694d0854f48f97642d211b251c91a6240c8391311b226a0831c8d47c12a4e57d43454c9b9314f423458a422421628f87ba7223e9ea9a2a8959030f147c24247d071ee2cc63ab21ee85854ce72165f86da3631250491a1a15a2042bcc7166498eaaa8205312822b42353d1110cf16630867a7a2244982367995e2fcd915a4a88d96213e15a36c4fa8614353449d311274f48896224623e48c9388f0cf444a996231d5908115a31c4f9261e222246451c8f8f749d592562828d86392657893895a322a69e86c90b48c51c8588594733d312fc751191512627b9112162a24651f0c70c747d3d2957525204ca3e7892311f24e58878ae20d9126858859d22168f83aa0e2863cc858a912652a520535443881d28390b12b50c42d1f4a4812e223613e85865a3e7890a2d2aa8788a19074a48f91b53447c49d075244dc50d29236a0823647a6e48c33d430e70f3524a193d04f99e85a3e1ce95a221ce3cc33c4dc8589d9eea087ba568d9490e70f35251f1111e62e52324e1762c4679270932e52943565))))
(br 181
(br 95
(k 8 19 0x4b84fa6e47c9f20e4f49b95b1929387718e24d0b2464ac42c5dd1134c8982ec94a0e6580911321383749c2ac4c8ee67a0611b22648c9496e2ae49894a8e2ec524ab8d927c41c3b89728e4fca192733cef14514510d2ac4fa5621a838a98b328634c65a32119514b2a5220e9189e84aa324e4948465235651f10d12626d0b08c9562be2bc5ba4627216eaba5651c132959261224f91f44c1568fa4e7b88890d26e15a26e49c2ec5691f24e25647d634d44849ba225584689916e4d88f8aaa6249c679468d88f9271572563dca395b23e28c1ccb713f28e5789b11128293a3641d5303a9460ca5d90d15728a4357148c2626c89918a2366793d0bb19e2654512b176314ab40c4ac2ed2332ce7)
(br 119
(k 8 18 0xb18b94ac789371a626e6d84989d962364628a898712aa6a3e524a286793b4644ac6c8c550439d5b2242dc524959129484d51f2a2514c28a69521cead89093126a4984991f4ec16e7994512612e5d8834a45d0930934a44a4958a89265d859ab61e639c4c4b747c470932767ba361264646c8f723e91819e5d9062c66d893a8648c69a0e1e634c23839cb136c49c4f91b2ec2c4b311b24663846cf324626cb7049a362cc798d3246126948194b324e8f8ae16650c47cf31a648c5f0bb0931513cd1b1462366d9271a63ba1a0af0af2c46984fa7631ca1a8e1470eeab89d92e31c9309196231c48cb756c4e49a89a98e28e5b93147c5145893b09747d3d0a392627c55cb71a62ccf710d26a2a43b85496625c578c728618e25c9336513)
(k 9 17 0x28c9196e0a9906938a992e5585d95328624c918b72262ccf70ab12e2ae1268983b84aa568d96e2ae5989e9392527b9e612e658838749ce42cc70859e62568f90700ee559e68f8db39c39ccb10734c32c5b91f2167b86d92319663a7e1ee49c3cc32ce71564b86d8599ee20e858e731c39c6988399615a2acc74fc3dc2c4f30f315a264434b115218a1e6568832ac919ce1ce65a3e2f80d926d0b1a69b810a869367b90304996e89844d0b1ee6383589b93640ce70c70a8a4673996256484939230db246948ac943544196869b218e3650b0db16e29a5d9131627ba0e3cc9f94b246738a30f332c5d89b88342c24e798ab44c2466592741c2ad0312921a4dc559ee24642c7b91331d1f27c22611347c9311920e44cab10715147c4da460e2599ee2563dc3dd132466586584fd732aa8d8b30b944d1f196ab94111b13d55cf70b711f46c2cd274acf30cb40c2063982944c8931ac6145493628e9b85da0e8d85d9072ac4dcc739c46c899b65788591b11b24e36c888444c942c51ce709a92146c94859a1a0a60a64da2279826c5b87509616448a363ba6e286818bb9272c628e818488ee0ee5584b8ab2ec9d881a3611b40cb30bb156738428c50771762bd870772cc314c38a60ee1064f52740c244ab85b8ca4a9e68f84d50310351c8d820d6342c484d312713b58c47d0328634cbb41ccf)))
(br 174
(br 95
(k 8 17 0x4f51f0a09229390d1234444451b0a94a448c5d94727227c4485b89f2a42ac91132325452aa13d48c15651d3d47c8d84894143449d290919322721469892127c3c49355449c8fa2211b55485992216324a394123623227a8fa4624686839c9115a98849d3123e88aea3a83c8554752066483c427d551d488871075324ad15f2e45501ec4f8b7224388ab1542ac910912a4324518911b42e433c55a7a488f70cf27c498488592ec888559b21a8558c2468318871560d4ad0ab0b31462acc90832a41ac3dc712b42b4bb11422256932226262558638ab3241cc7912214644899103156788ea9a84f8e72462464c8b707524c3c8150891a4134a9099114c5)
(br 119
(k 8 14 0x14a8f92717636c4d49da824d48fab62c447cc51712b64c4505195441cc5da5226e49c56d350b747c47d3b0a516e949122a24a5230db16e24e4189aa7648c4ecc909b554f746c52c8d9272521ce9185da7634d0701dc4d2c44295528a1941265881c4b15144505893627c498c51552ec4c81dd5918e24ca31d424ea38b12a23dc4ed2907724c4a51f2950d13d28634c25cb318e1e62466c891a3e5b879863a869a8a385d9474ecdb0b713f48c3b85b92e36c598c724d13)
(k 9 19 0xdb12e28634c5d9ee0db3dc7999609715a36cf74dc3dd27041d7346c9b9ce1ee1563dc9491b41c7392726e15a1dd0b0f726e5998e20e196739032262263dcb70899ee39cf3073a6e3cc44c32d1b27648cf70e749c245072a41629182950740c2a68c9eeac86d88d9eea191e11324e42c49c8311326cdb1a6093a265b9e640c44d4304289344c9a937085a622269ba464a449c9b92943426c89a327b873937226658a38559472424d4b2a461474dd191b22a27b92705d8511ee918a94a44349a92142d0727c314226364ac9234dcad9072dc2528391b246658839a626e0569265ba2636c4dc86996252839ee2322468693d2221ee9b8ab2b641ce710b20e46c899290ad2267b83a89f3145c8899561962e49331d3f0ab09d89f05f54caf89190e5d89c857d1313b46c54d232ecab3dc54cb30498ab8652ec59898a367b96e0af96e7b8b193e24ccb0bb0b314c3489388f12344c439560ca4f83c46508311e5581a5571dc194ad06518a2996e0bb1a49f8ad30e3dccb3cc18a2b4ad8832dc2ae7989f2ac2b4639762cd0b05d8b116e2a51b246246252b1847ab652c234888a346c2c68d92665820c17cad1851265da3623cab03b98a1565688d91e1564b85d93e28c49cb7196799ce1231e665a068f89387b91e27e2163cd2726c49cab90b2cc1662924c4a29e60ee9aa361924c50b0f34a4225210c9465371212325cc438b340c122858bb1463c50312e2dc5489322427a859530b758c9c8a6166216558a91263b881a862c650d3b098a068d88188593e2eca38ca4642ece70850830991dd031031523283285c8ee26e59b0e79a3e0c52ac17f204ab28e5c83a9321a64d8a30d92dc2645d8a393ea18a941ccf)))
(k 9 18 0x58c58ce717e31d110cf40d3d1112aa222a394d44c5450d05454727a89862ac647c27d45464464226888a8a8e2c6b2879a8a554a6a6e8d824c429e21e6a2a522163a4488c705b9e628a7b84899e8d83a96223e23e79a222c694a6a1e6292888678db21626ab18889e62a48303a9621449f11f19e17e858428a54a440d453c442c589112b41d49149c1474a4678a3a16638858c711b33cbf05ba162bc5f8d319e19e42d1b0cf0aca1633c2dca91969f85b9a62ca19e6c94721616e62a36799034dc0d6314a19b617e8182dc1ac67a169b88593e52427d3115e15289885a56222a19e693832cc51760cf2a4314cb1768d82a51b3cc9390309f25225213e32cc52a52b0278628ee5fc2f89f4ac919261550a94c457d2b28e8d88191b48c9085451b43412a28a6297546c81a3223640d2704f9766597e7383145795f13f12631c4acf33649d82a4498bf4c55744c9b85f95b1b639c5d4a293533c33c738a18aaa764ad5124c548914c4bb863a864fc57d2b1352b69b8bcaa24ecd946c51d270ba95551c56d1b1474f45450d48c24248cc5127655290a50a511224c67a8a5d5193bc5942dc2fe9c95e0964fa562ae4fc9b86288f49c4fc4fd2324eca89585995724c65a8a8c8ab9352ee28a9485fa5624650c7989b15228a3ccb34dc2cc3bcb71562be5489b8e72aa2dcbf0a29763cccf0b719e4da62137544bb9572bc5cc738b9abe524a196549c2bc658a19762ad3b46c2943244f97632c578ab1272dc2bc9d8194b713e798cb2a4112ab8ef27e32c5989f24c26448cab0832dc2dd5f13e5fa261133649b9571434a42626c89b2fc3643653f4ac938638cf4ed0b3dd41))))
(br 76
(br 98
(k 9 16 0x22648c1561564ba362a48106d8919563889710a7b8214559024649c9a608a3c8d324c5f89e8e6899564ac2950d0738e631c2d90228c428621454f48688228a4349491914414a256558a35c4610d3102399b634c772ac5186d88133c4382893e0e719e419551e616424c3d13e5c83bc898f311946c730731841cc798f21191843c8215190f34f49c8e647cf71072320931cd130ee5196e21a4a469844ca315c478ab2fc2dc5587510d2364648313e4baa21b67b87b9ce28d0d17e3bc1e642d3f2a294828cf31de9189ea4e051d4f13e13e959b61d4e71468c8d30549ee3bc6d8678f73cc20cbf08127c69a261ee08f39c5f8d30b195636cf71de418678d31563a95508502e8e621a4296e21a549e68da820ea07b93e9d8b616e8f8818398790ea6d8ab39c1363c9521a64981741e469a1e9c834c2364189f534478ba574a2a324f47709703b8c223c731260cf1746b10e1ee4349e8e212e3c81dc731191e4b704ba7624cd307712e3a88a58815cab0ab2263cc730b71461466d8bf2060f31cce754447c4fce713931c518518b724e798bf10c1cc2dce711e0e639cdb0db43c1371cc3d2925043a8ab33c1d4524f32fc20c8798e19e31c4ac6054114d53c22653c59544b72151b05350f17e51d1b25c26e23ccf10a21e4f89708f07746cbf34d11)
(br 82
(k 8 15 0x20c8507710a39c732dc6981ad1f2fc23e3cc6d9e24cc9e95e236a085f8948879a610e5f9de1e22365f8ab47c252579b611b47c23caf39c43c9498e49847c8188f9112064a4f105915cbf20e1e64fc5f88f9125b82fc8f9e65589790f36c47ca390f31d0b023c615456f1525b8bf2e224c2fd4114131c5787384791b02d95e5597e13527a5788f2822042bcab36c6988c9410db4e4c71c424c2fcab1a636c913dc2ac0d6798ad073102448184f323c3dc9b11b39cb70f315e7782dcef1ce5182ac498ea4e42250f31cd9)
(br 74
(k 8 15 0x4d8558ee24ccf10e23c4446c93e3985b028aa21ce888f11b424c2368f8899265185b0888b63c85590d11e10610649a82204f72dcb8a468991f24c8d91921a4d46d85451b1562881d50d10d1c4224510494f46ca8215615a4991f10f364364f30499ce3aa220499b27784990f20e518ab20611f33cf313736cf12bc1263c4af15642c7b9a61565044f4b72a410346c6d13527207546c859032464ad5128c43511088a063c844878911364af0f134c12648c9a8e27b811d0307990b206518819a66788d9b208e23c869ee0931d4af504bf)
(br 58
(k 8 19 0x2048d99e0e625c9a956699192263cc918db0e24341c436cf126c26d5511e47c19e4d91f444af06d95a63816d0d23e31ca309712f11e15a8f92b2ac6984d91118e47c31c8911e0ef22440cc73c409b31c5b1c4af08d98e519260731a61e60d66995e48c890cf2ac4342aa9c9290ee4645d10f44491936222478db2c442c3dc499b60f20e24b84b9264d4cf0db2c426a8882250d2525893e04f33c25d1b13e518889a6a1849c67a224e44452b10b1394451f13d23e44486a460d35ac24686a829486c91f5542225049489ba161469183c84d8d33c44893eb28ba27a15e15e4d8859a61e22262b8c728d6551c0eeb28899e24344443898e49848d650f34a5a511f11327a4ac8691f1115ac48c9316b5544dd51085a8212678a52b2b2a24628248d1912744424c1ad1142c1ce3cd512324f4638639e28f8a8897a9286aea1562bc4b8831261e22aca316334c44c2bc699462ac570859e2444c74d4bf)
(k 9 16 0x10621a23e2047495a4985c86d8c09ee56842d631ee5f8d60bf42c5c8931842a2518a911f2dc57846ca88af1a6369722520ab23e4e47311b40c36c7995e0e216497544ad1132361ac86a8267828ccf1561b65b8af08334cb109b07999e24ca909b34c3dca88cf09342c5896e1262fc7b98e10617e799560f108f544cf0798da7b843c1dcf31b4478832c449972a285181dcb116e4185e4712b421a4189b1e6a29b22324a44e48f86da527883b86b2aaa0849a2211b20c4485931c4a40511ec892bc6c93e04d99e1e28f86b1261dc8895e518288733dc5152923e43446c859e22163dd410830ee699121463cc2acf736443c1ccf328206255c699292824199e0760313cca081d9b615e6991214620c611024446b0ef0ef18e4187988317c9309f2560512250d0c2204888a290d23624d4113704b4fc778af11143c6b10b1b2aa9365b830843ccf2169e919067aca30a9ea222a233d290811222ac419ee0f3136678c750c3bc3bc114813cc4450f12218e418b28f11a4932e485)))))
(br 153
(br 48
(k 9 23 0x24d1b2ec5c8a908791f04c4a52ed1b28c4188f9650551cc9f95632c244b10ab2a42943bc5c90f262518ab19653c9339c4ecd31660a526c49820c93075244b11722a44ac798c90f347cab3dc2cc7985190f18a1de599b632c6986586982c47746cbb1664986d832cb1294e71560cb43c162658ab1668d8ef2a43cc77a3e49c34d070464db2c43244bd0f0c954caa88fa46598d31721923ccab03cccb26c4a4b31132ac649527b91e11a0c65288510629a4d8ab0892542542247310a1765288595626c53c5548d1366288d2145c881166136588b2844a6a5284d95623c26c9546c32446cf35d458c4308f1369f8799291e40a5594850cb444d35bc136468851661026284d88d19255844972102055204699761ce448790c51762247b9364a8b114455428a9595543c9788f11b3bc2aca6a3e12921444a3211a09a408651720799722ed452153110f10f1de5d82f89b3cc950cb09b21e798588552ec324b31a6a787b8464f7262878a397632c55a26498b18f30890ef2e2498b10b1a1e988f21065182c46c8e62260ca3993524c43c4191226a5184488f12b29e7994a21e4aa360879664688791e554499350f32546480dc9520cf72a4b719509b61426d630a390726c73a3611a6984d895023ac69384a88d3dc3b96610a6284285198a1464684296623c26c950951122cd6f2dc1a63dc204775245b9720d31d44784c462a224d88d1221669a848a8a5880ca4888510f254b302149b1227b8772ae5c8a31ce1de1668c887a6247cb724c44c21a8d88da3e5d97527e34c7b84fc7ba262e626c9123eb189a89108f1d448485324ab1710f716e1664993f13687828d1b122a384d8f20ee11b5848f92123c4d9e60774d4c92a4cf)
(br 103
(k 9 17 0x4454d322909810f10f1445791435c449c4dd1f24258559028abe23e78aa211b50c9b87ba26a086c8895f41e29e9114641d50d0bb1660d32ec648af4f423c891371514f42ac578b3484869721515f45f5392425688984dd112f22254d29226e41c8592721e16e7888fa229e84f93d4642049d94d2361372257d48495614b09271725bc2b53144c8391f09b15a3dc4ba362628683cc950f22de58a220f22245885592a27d1908f96e2e439c4b97d2b4655d41d4286409512820b21568f88d91324e47a2221e4dd292b416121478a7a22286842a525c823d3d282434a908fa7a434b159422650c971432b45984695228c4f82ac878a92e451850cef25c568568ea4088d8d313e2b44344f8aca0e146a187792e2a827d2715a2a43b8af12e3dc5ba264483b88796612e778ab17253c8992623e15a5c85692e28c24c5b89f15a2e48909394627cb10e715e2c45c89f2344348f9564186c8b09024845048f844a42c085b8811668882ed1f22641c59a361662dcf111f1d22cc549564aa6a0ab09b2c47512609b42c559062a424e4194625c42c779271ee44c73855a0e4f83dcb304756c3b88da3e24e89869a0e8784f87b93615e26d5b09b2a439d430b73bcf331413e7b84f8b310709895287902628839561661264d89f1e2544b909f4e427c5590608906d2049f2c425cb713713e26c39cc51272c45b9e60f25447b92723608a8691932412e41d1b2ed45)
(br 87
(k 8 15 0x5111215621a4d88f2a646cb115a24c83aa648436c8f05ca2654cb116f1263a81f86d8e711e3aa6e1e658a42324484930c950441c73937262112a08ea8d81d541435550ad0a3136434b112623d6509311e2285c844813cf32e4931b61ce1449b8f70e26482893e1b6324434711721ce2ed115940f3484b914f3bce712e434930e744436c6b0bb47c234388b93dc24c4f8712258521428c20cb101d95a4981b4932a42a4790930ef2cc2c8e923e23e6c8598933dc1068f96246849879a822369089d8b92c4485292242cc28c5590d20c21a4f9122b4498ea9a85584f8690ba1e4388e72a44348909f09f3bc7389889f1de7996213e1de739030ef3cc478ab0e75dc930899121b45c8cb1e61a45596e6287b823cf724c2ec4988f39c4dcb7047873234750d91233cc41c738db2a4ab08927c95)
(k 9 18 0x23643446c8d2a4933dc6d95634c17cbb14d0db57c559664bc2ed2702343a4952ac549ce40d1f0b31ce878698bb41c126569de0ab47c9d855aee43c658db26e16339d270ef41c699462261e628a58a3641c6589491b135236588cb39c46c3988f9963ccab11f18a126568c91722c44d9ee08da5e498ab1ee5983bd3b0bb2acd325c7b9ee498a915a2c4db1462ac9391f20641c1ec6d89312e3cc519de1510ab46ca30f225c7b9ce166314d30db0b112e7790724e5d91e0a341c7992721e23e5d8db0ab23e10c4b93f0ab12e65841cb92ece7089aae41c5993712e28cef1070219ce44ccb2161767985d9de43d63049cc50ea36c8103b9de41c2ace70ef24e41c73ac65d8878ef2cc2246d8e72225686d9921e6176779720bb3bc3144495539c1b4398409463a9622a849cb307326c9d9132163cc4c45890d17724e55cb312b2ac5493b36cf709726e1667b87b9626993e1b22245884f88311e224c50ef28c42c798ef07939c9707949c3cc1cc839ce226778468658ef26c790e749c3642049318a2244c4224c526a1024a8aa87887946b18778cb1e649c39c0e673a3e1ce778a6a0e1e6938738ef28d7510c224398329021de111204730732344f073946368468ad156ab82792a0aa32c858628868aa77855a0e112232949ce5d88388f9ce2267784453723e3bcf325c1de39c971e55106595211a2c44d88909f3147309895226c3c92621e41c498559ce44c4dc989453cc7792e9f88f846859497194204ad06d2c4204790408ca4483c92a4984a88992e2c58504689f14473040a1e49c8f865a0e465590950ab0e623c452524c410210286aca4c4c28ca549ee1ee2ec448a30f21764a8b134cb7))))
(br 123
(k 8 16 0x911922865d93728a1268688111a5984357114321ca510d2a42a4b713f03f2fc20cb710e55a561969d8a290d4a44ad2712b08d2ec33c9102fc46a8a4993518a5984d8ef09b31453ccb0db0934bcb30b323c2a63a8e72fc21cb72942cc126529760812ec5293636c224b72542cc6d85293616624c5b8bf3cc2dcaa9650db4d4629061266495216354c4f09331c5997e1969585990e1062629596e1e62fc4bcbb1dc2146489b1761dccf0548bf21a7989d9922ec8f2ad1b09323216e1ce8c9361e61ce6d8b72a42325989b1765288d8d9256232499569182946290e0a524c36c5290e5983b93f2ac3242cc872a42049e865a625b84d8b325e6385585b93667826cab14a12b2ac949965fa160679b232c489361232cc9309b1225f84a8919362dcbb0930c62fcaf93b16e52824c5d99e126478c917e0f615c2fc4f11e4895612612a314b28b2a6a7989a92229424cc92a513)
(k 9 16 0x222978b726e0a3244408c514a73851c9311939cef0658364ef44c2fc779e6518939ce25e25e44ccf04f0bf48ce704099e3bc55a4e5d82ece70a933d031ce6291319233c858930a30ca24c549120d91948d06d85f8cb40cbb2261767794a126364678c510242c7531d630399e626e5f84bca3842a4e51844c8c92a5d99e16324e55d1321a778938a30a324e2dc950bb24e529ce17e14725444d3533d031230bf2ec1769e94740c464ef0cf1352aa29462ac68983257517e8598e2a8478b28cb2ac0db314a931c2fc6394a23244c6496e19e152638639561925b8e69f82945597e2cc2fc2dc449ce17e4982a45296e2ac1125b9ce32cd90f342c7304d9923141923996611226cb70488e65599e0799372262fcd92dc858db09b8bf3cc234448853242fd470c521c324595372325b99e32c36458cab126324658b7252739462520e72b64183aa8e6284191a29433c548a50bf42cc931c1de7387392f6544bc0e64a9de44d3505fa6aa384a8a488522527089256b28364b731417e2dd2f12f31c594cf1432ca44c95a4e1450ee678c753c20c5f84496f39cef26c0ee678ab97e19e4386498e598478bf19e12221a4a9ce558a18db17e2be11c5f9de32c4ac9890d1950bf515191967394a5da3614a14a3bcbb1662ac2044496e11e62821ca31352ec5b8ab33cd3)))))))))
(br 137
(br 92
(br 104
(k 9 19 0x2993a14327c5b84cd4326e4eccf1331ad1923e28613a2bd5b22e31c9914333c33c6b1471763cd1f15b2dc3dcc94f43cc7b8d3434a88a186b464850358cf4649d95104ec8b8cf4cc15e87a462ca33c57a4e19e81a7a1922ec3587190f2dc1ac932868c90a2f2266a895921e86b0a2324fc9d92b5d49885889393d2623bcbb04c9e627cf713f25e27ce30b71562625d8ca0b38ee25ea197638c27cc70ab10d2365d94333c31c33cf32cd3b16526223414419e308650b2228534654c49d24c27a17624c9d33c274b309734c33cc70cf4c44c4bf40c21a2ca26cf71a65b87b96621a4e8af82284a9888693216e25e1deb992616e24c67ab21a631d030c91321ee67a7616e33c698bb10232419ebc932b2a7a42a8a03dd512044289d46413a1854d13b54444885165244cf0910a693a8893e29a29a274cf13e8684f830902215312d42fc5d8e306b31c33d0709d3bc21ca389709899e799071312ce7787795619e718a30ef34c27c4c98e9d82cc13e5d81dccf1668da5e56c2fcab16e798c709d09792e27c57cab2ec2ecc70a32dcef0ad13e51c5d9c68f84ecc70bb12667827cbb24e2b62accf16e31c71a3e34d650ab04996a4485915a264274678e31c4af0b1019499b022345325e4e87110288a6a07208d51c798c906d10ab29121921c61c88f9e60850f626d7312e6793a11220447c8d2c46c448a7a11f2c4ac88593a10350c33d3f276b281849d4d457c368612042dcac88faca9ead22ce2b22cab3a0620659859ccf4ec1623695e0c933c5f93b13ea1838cb7215190cf13f2ac4f8a286795626681ace19e13e4e966b0833cab91f2742bac096240c578854c525)
(br 139
(k 9 16 0x4ecab981142062ab27889bb0218ac8a9a1371de629910c534c638b993733d1115b19eb08588ab93f2b688aaa14a142698cf18a0d328459461169205a1055cbf5a45a4bb1de14740c579a633c629629f9431de2fc5785294308b26650d8323c514ab96618e508798f71a640d550a51ca554a6ad21a63bc5f8aa8a51ee478698c950c598c2b083bc8516531c274d30bb0599a6ac96110331ca513329628e3bc79ab2628b2922122aaa229e869833c818639763cc7bb024f48108124436240c310b1b62b28698af1762ca234cf5a4276ac8af07751481b025888f9e21a615e6784ec892ae7b8a10f727e51c5daca13b18452d6542c2849d08f1732ca55c81b169eac292851c6499e2dc4f8ef0853dc4f4678af12540c998a28bb3bc49c9293d2667b84fcf727a6391e1de1a63bcaf0579a65b84bcd30d333d671e62ce34cf70999de40c7991e1a63dcc71ac34c2ed110c713e818274bb1a626ccf0c719e9d85fccf1e631c9350c33c2753327a14a588ab9ee598818f31a633c2147987995e28e699e20cca7ab284b89f18e28e67ab2888610579a65898a8c885831d3f3dc3bd330e534c2c25a99e27e4dd690678d351c7b89d89d98a3dc8f85b8a51924e87b88198e34c47ccf50c23ea1962ac93f4941765f89f9ee4dc224c72663bc284d30d331427d0355447c41cc709f17e2ac999ee1ee6785f8f716e4cc2eccf34c3dc458d33155d0464c54ec3289d90a16a56c69834d3b2ae8ca8e39439462a7e5543145f4cf0ab34c72a66a68d08495a15a413f185693221de31c8b2942dcd0aaa10355422caab22ca865555664294a1892966554818274a544450ce5584176728c8b0a18eaa872ac25a54d4f521)
(br 146
(k 9 19 0x57823c5149f15f51c4389894a5d89195e7b82887b8ce1eeac96e40c27c57a0e23e09947c2ac9da064f8214972dc27c5b8ab08748caf38c38c19c46c992ec90aa64c51b13e2dc2bc398974fcf30a31c62750b12322c22c939568f90711f0b1246ac8b709f2942c5473dc47c28a4ac9f93d16e5acab28e7b8528b726427a8f92f21d570870a52ad032fc2dc9794f0b751c9f82dd211228f89f91f2fcc912316e1324088d14a32441c719030f1264594a127c214b087baca4ec8184c8b76042464bc9d9c6788a393b2165090e63826a57a5e2dc2bc264c751c14215e4395f51c4d4ab0b142c59457a462061765094a11e5ba0e28e40cbf0a50a528451c4c8bb4ec58847956067284b73dcd31610e220454c988c0a8e53c275610a3b020d6b0aca0d6314598909622453d03cd3528e93862d474cc9eab25787b8b52c2244588c396720e9a827c46a424d49e9452ca2c498846ac2a3846c7b9764fc4c82285b2a42ecad0612442ca3496a0973cc5d90a1763a4c7204162578469212ec489613253b0b515b2ec4ec9f96325e0ce58d5920415a40ad61271ac2ed431662b698a6a09d2ec565211675845589116664a06081604d084d5471924f49115d16a98852cb193360559028681abeae8aea7a09d4d5691355652147ccf)
(br 153
(k 8 15 0x2141de308ab2dc598a684e8aa88514d3b2ec5cc498535349f09f4bc27d5f14a5d9de1de59825e9d93e7183dc77893534b70e310723e4f84bce32bc479561111de5b8ab1664c98a2d615e2ac4b8f74ec3bc2acaf4bc23c83a1628e4bc478a78af4ac8796e698329610c0965544b0a8a2064ed3114d2143152115118a09d3153d11913a328c090a27a13a62a224c81dc9d15634c24c4b9520ca448a89220da12e6989d265350b9a7a2fa24e9ea062868c88c8a3a8ab28545454340a3ae649a8a9882e6a390a4dd1105589327c2bc27493324698578a3a062dc7b8d320c5f4a688143cc505da86222868d315221a49caf0af12674a6a298a88aea6228e54511081147445610911632fa908bea22ac8ac89093124c0831a53151c13d1153419c8caca10208151c930c621e39823829a1e28e338f61120595449916724447c811dd352d4cf)
(br 69
(k 9 16 0xa5a462c4488919e240c48d37077a222fc8faa2222a6862a4e1de5450d13d28e1e293937236a282225f8ca3bc798e514a22263a6a0931225f83498e0a8a7648c43976408a6862a32434445352641024f9e60550ef13e32869314268890ef24c9a95626a18e909312a25296a11f38c23c38c9d93e7b8294bb3bc43c4f4ef2cc1e68f96e08f9323bc930989ee5b89b93e1352224c89f08fb0638c8748c2ae4989e90e1123149f04c92677a766383dc1224ca462349311f222a389193e2a6514729560bb4455f16e5f89d8718f71622fd2313f2ac5b9a6ae877877a3e27c12279a1e40c8589e8b30a396e9085589713e2dcef3dc090a8e1a49893d3bc1a4f72bc24c8f88f8932ae7981a4850da5796e20e13755c5592b2bc27cef05593e4b9c66286291f0c619247c8792627c276909ee111264e313123e8598e12e2acd30e31ee11138c7b28e24e8580b29593230643d35262498264932dc41c7b9560b1a7a4c9352068f87b90b11134d5f2fd6b0579264f49d10f2ec4f4f706916e8f9e616e47d0b13e12712e5d849ab62dc2aa578b73dc5153d3bc10a798af0f73bcb320609f3bc2ca7b91f2dc28e4ec349de57824cb32222222c4af13e30a19c4996e7998a12618c439032165f860c24c8f955264bf08718a57857a9a15e799c613524c24c484f74ec27677a8e18a2ed2313e28e27c55d2338cc708c8b2a464848713b42c3bc878bf1ec3dcb734d4f)
(br 90
(k 9 16 0x24d192b2232081464935441024f8559de908778af04f8ab3bcbb44408127ce30f60d22ac429ee9887b8858c624c06138d3526426a4f84d4692941067b84189a8f64b926176889e605489f47cf321cbf0275310bb484a504c9262ed35119222a68909311c63190b0691190a68ce6290218a4c89d10e4f98e1ee2a22ec7b90e17e3d89891142c2bc7789d9ee559a615120418a23e358aca064089d0811a42743086510a2442a22790214718a3dc81534934c41344eca69020a8a76a693f2ba5644fc878a6aba989261515acaea8e2a24dd654640892055d057a8ea684094d54427d6b0870891ec09e3d90212e4284091eac8a384ec7b5349307b2062057d4849daa250c9f96124e4dc90931040aeaca89793b2424c55d040a62584a8afa23647c9faca23e2369f89ba321e690840a622ec2ec478b090b20c598ab49d4d4442bc0c219439091144154591122a47b09309704f5447b2ca21c81111112126408449521de1111348710248848956338a19612a21375446b23e4c4ad09109144440861103604994d4cf)
(k 9 17 0xd6369a6229620652749104489d15e8f82dc5f96269825caf13e4bc9d91f38c2bcef0871562fc8fa060655e4244d315e67aa20c21c6369421ca18e3144d462962c8895b420af5ac6989d96b51cf10a310f34c2c4e50653c55d0b70ab15e1de3dd3b16e6987baae16e8f8aa93506547c5297e28a31447d3533d510c719e0b14bcd30d32aaa8b1229624e0bf3c51f1a6418789e618a87834c452c42bc639ca0d348c9a8cf1ca4882fd5726a40c194aa8e514a8faa2bca7a0c5122bc83dd4510a315510a54d50d09190b13e6383cd1f2865f89e99e2fc6792b23e4e8b10d30ca0ca4e833c4e8ca57425664274310d318e2485e49d24535051cc71a69e86393a2caae90a30206b126bc90aaa89e8c71a6528638698c0a8e27c95a9a6288f834c6523e9a828cbf0bf1c64b94a1a617e5196e1de4288f8519de34cc509793a1352751b33c21419c429a62fcaf545110c510f19ea885b8ef13733c979a60ca28e6987298a9e8bf1570c724c33d030854455d0679114f47b8369623142ca678a51ca1ca628f70a52fd510b310a3154d53d19)))))))
(br 87
(br 104
(br 152
(k 8 16 0x3dc751ec4a8832742754d14446c5d033c950f61b6368b71459506792a13a4f8f218e2540a213a498ea15f5d4792fa6795a16e0671d45baea5088889316e29a8d9620274db1d44fab224c2b23a99e48833c9d0ad27c5b8ab0590f24981dc970f220cb1075284106508ba0a69628d849c571e413e24cbb27421e6789f1263984f92b2ac9503d93a2ac15c5d09d1d4914d42c41cd510b14cc49cf71c610667846cb125415a3c8830f61649d09f19e48838c9f0f60a88f64b9031c632cb11ee18e4983022c92e244598ac906678ea5a8654cf13e1743a824c7504d2dc5089113a1ee2544e93ea693d2140b527c558ea1b427c6d8f20f20f29c96226a1ee918b71b6276236588ba5089104d8d907327c4b8f2156488855640ce1ecdb27525)
(br 72
(k 8 17 0x1764e89f0db13e2a82a9560c610e2ac670cf0552ac7b2d4154950da1560e42cc9309333c2ad230cf069aca2acbb2a64e5351c626a67ab221a0e2719260bf19655a46c889389319e1f85650d1e209d564cf43c0b34f5752ca2369a85d433d651734d42ec9d0e34f46b5645650d1472fc33c599266d8ea1b613e71846c9c91f38c565251474f415d3711b4d4cf09f24a788938db09f1d4499174345d08d833cdb23e558ea26a8682ac868ea9283a9250cf1b693892a064e88d90a64816624cf71a636c7189a8db1262cccf1d499)
(br 172
(k 8 14 0x4b825d351543885d0a2358754f49b8751e227a71a3e2245840e2559b29a92a2321b2225355d4b2842a4a0db1664284505a1b6648228954d428e6d83c9929280e46710614c1e47b1d40670bb1ed3521a4485192a2140f6929351d436c4449f0f60a2558e208532421475164552742724dd65127614a688889ea4e4bc595191ac1652ae1ec754f4a682ed3d6151f0ab0ab28e15699836a72b3835867aa63984e8779568f83a8d30558eaab88f8aa274e34940e21549d09d1ed35025c754d43688913a2ae1e43989d12e2ae93a4a8696224e1e49f93306b1de40cb113310d38c1732c56329a21c6b1660955cd1f4e42dc274cf16432c3a85d4754342745907524c1d421a339c63c44e85936c1641649d1e212686906a38144751391661cc868f20791549510a1649f09393933c2249a8952dc47c7b89aa1a4f89a90d2c44cd1943cb5)
(k 9 18 0x13f1675045891f494544a0aea0a1584a897906247c2844aa462cd3d0508c94950d15f0d9162ab93f16956d111612b62b6b493d05a55349cad8e31a65844ba7e0955a449cd95043641ed1f17ea884e813c872b45d8d30db2a2958a893e0bb5447b5bd350ab8a0a8e4cc51d3b1629291112a24a8c98511b24a24aa38a0a66ba8a0ad205946551042a1a112be8954e404b9623a8bc92a2b4490db15633c5e42ad632be53ca9962324890bc92a1564e8a230e2c84a875156256a99429a89a85524a2d4544285651b44349294d05113485086ad25c42ad5327236ca38f16749b858a1aa8824d3513567486a826342c42ad3512aa68c68f10a14356509912a8c89d8cf1561741dd230ab21c6da4a3a882c084e8a3871a3233c938ea224b08508e30e31d467a720cf2254104e8b5464505115d41422cec2a722728892a0ad04e8eaa38c90718ea95aea6153d05d13a2a248c28449cab18e24e718b399e9c89b89ba72132a0a220b22a235a320cf26422e7b8e31b6509794f47509189ca4e3a886a221322754118b4f4455956d))))
(br 90
(k 9 21 0x2623d8a09e61e2aa886aa22aa398a88754c4db20621a21aa89e623647846cf3206ad84d9ee588478f10e649825cf71b60f12c436c9751c4393a1e61268d8751161623184b8ca8ee1cc25c9336ce309309a8b346c9c9e61c64588d90e8f8558a08ea1563dc8928e2063c41e410a909127b91111f264930a696e0ea4c8a984d91b2dc890a11321394dc908751265348936c1165087927ce308f8ab40c4c8a1274c72660771cc8688b8839569991b20620e13e18d2f09c8d62acb70b7156919c61621c63587510e1ec38c8923623d470b70909812dea69592a258933274d30438a30f61d445d1107883aa06a38478439e245c911dc26c4a93911e2ad510772664447308b1468f9620852ac8b83a9e61564b8b71627b848c9a9560c6528729e618e6d83c8f32dce332c2142843d95928234875222164288931121e41741e6a98f10f3444690a20f11a44e87b1162c89890a077a62a6833ab24e4799652a2284790535410f65441a4f154c908511392b20d2789210f6939125b824e24e31c750a2a08830a093920c959e207520d21121394892224c4ab07b022c9b1542f8ea13e3586707b1741c63a9420ab21c19c5d1111cc44851254564398f25898a12a1260f63a8498e33145bd510512753110e18a274a88d32724dcb6a421654d42758110a07524c4e46909a95a2ce9c8f318a28a821560a224c6b0510b21ca34af2314126718519560d64b8ea14757d1f4848906913902cb16a091f16d434464b31049904aa322324184a8a60f234834a9e1311e4ad06912e3ba220f640c9382246b12a464ab03d9662244183d8ee4e89c94d0b18d6274a6b160ce23e9c8727188f8b790306b49c9c8762cc8724413e3c89893a0ea4b8990772242222a8771060d620c5d254156464719251ac174830e34c4912c4cf)
(br 69
(br 139
(k 7 14 0x23c788ab314a391f14124e24651ca789b4e4bb0c505b98a868ab06496123c868479565d9ee0e911e27a3656132478855cc924e8689c858cf144449d0d27a629de48c9292b13949c24d2109351cf707b9569e93f2fc315070a3a1a47c2ae8689da427b9964dc19629e2aea3ad629ea9a721569d852921272a089e8d941c7892731c27a628bb14747d03)
(br 146
(k 8 14 0x648f713d0db23e1621628f9de648f707ba1a65844848d1f32ce30970a52ec47cc936419227a559121e49882094a1561cc4b8b2a4e40cb1315590449de2ae588588798ef294d905d9de5b8f70ac97649cdb11f26a1ee9d88f8b151c83996c282ec7b14a7b9273cc294871321e21967193e123314ab0ad2dc1a44283498a2c4528913244f432cb12341769385d9c66d95214118aac8ac93b10e23e558db55cc70868f618f48c3dd5f2ac51c2e90e28e6483a823c75192a389915a2ca5d93d36cbf)
(br 167
(k 9 16 0x729961ca5f8bb10d4d427a5d87289a1b631c4884397e718649121922445b9b2348244db1d424e5487b09f21c6498a0bf05897e6d8bb13e3249118a09a9621b65f92232462b0a2a88681550d0ea488e30e331463926324ef444908c72a29d8a69214dc8c85cc9ba9a47c488534f723eaa97d4e41ee648a91b216e6283aaca24541065a6e176868e318e9a85b875135254b8aaa3a4b118e11b2c454c7291210e3a99212a324d90b10c70bf1ccc924c24c54c8917e628a115424424cf71b20bf1d48d089214214a912a2645082dd41085444c51a5810e91b65544dce51b20d93946d98e176498729920c71c64f8348a121c15c5885490e3dc939e615321a54992628398e31d42646387310e2ae31c4ca4624e38c51c47962162869b65fada0cb18a48486aa22429e8628e311b2ec930931c62ec32c498bb3cc3dc798ef4ec2ecb70ec4dc909390d90693154121a27a3156513721a9a9522424449a89331ca509d91f246658918cb38c47c939e618a4349b96e0a938c868f11222c4bb08ca1e24e5d8939c66d838c8f88f1e2434b12fc3bc2424494a51c4698e051cdb2c48f17626e7b87ba3e08923d61058a3e16293a1a2421ee9b8e623e63992151434a08718f12ca3949aa7a1e69c93736559)
(k 9 16 0x5a1a45285589f49ca38b73c48d90709d95646cf726e0d22ac12315d571ee27cf31571e62c64f8ea294e30730c50b143cf11b216e8f95708f93727c918db38c4dcf732c14a16e27c7195a1212948961455c44ab213e4ec534b70ea6298e05596e38c3bd0713931cc50c72cc1474acc5242ab92624e46c23e9ca9a2369d87ba8e23e3dd530db4f446c730f724247c9e93524e638284ab1b69b9921c623623e718c724caf80f69098a24c7190702747cab09b9c611b2c54711221e499b65fad60a509c92b13e839470a538c4e4f331418a51cef1b65d8639ee28e1de9f84d4529127b9924984d4d919614a23654c559767b8659c624e48ca3855cf324c3cc4f4ef3241a4a5314a909f0ea224ef16e16e7998a24449c41cc5294658548cb14a18a448913dc32c224c536449c28e4494a1ee4288d31c49c9b8c71572a228e9b9ee27e4dcd93255903a8a99924d4ab07baae2640ab2ae7bb1e38d3727e9187babe0e31769189351c08d554ad1764d4db2fd41))))
(br 76
(k 9 15 0xa111726a5984e91210f0ea45cb30752544dce53641d4448284890e32823a844a3e24c1171d58105d444d90934f44105093d1d44d9ee1b6718930e53653918122224d3507508f3654110a3484982b84ece321c41c599262d887a360ea27416c5091211e3c49336c0ea449565298e1b243c2726ca5e45c911620ce0ee4487b1512723a81ed1f4941b2aaa8211e1a66c89aa1a21a1b616c8f10d4ac55836c75164e314124a4d4f70799568f8d227a47c588589710d9504751414e41d4a0aaa0ea13c4baa2b68208208ae38c498f304f2ac4d44e8b336c910f1048a7a4448c94117923e9a95127412e8f8f12725049309111b26e3d8489262ac43459859504f710d09aa1a3a83a8488e22c8498631392ac8f08f504e3294bf08c95122e4f4888ea504444594a68ea4641371d56d232a8872a7a2da4445b45b5395448c90d27a4a88686c8eaa08c291f4d42b52510a208435412325c4171254728e210a88a7a23e504365114e41672b54114126d251252ce272888e9125464a6b023484d81d49b1c6274274ad39426c85244cf)
(br 139
(br 34
(k 8 14 0xad484275110e23c40e66c8c5069274314a0838a4a6486c9e22c234879274a695518a90b2a0716a415511e9e8cf654732a45344449baaa5886c8c904a8d26282aa468951042344a90d3a4b108524a254349611e224a90952c085684995219e1e49d10e1521264a95627a314aa9922d229a88847a7207326e38a420824a8a6a1a58ada1b210a3144a8d92ac17e4993a1ca4687b8bb18a364b71250ea21462862885504468928c51c4c909513d3144dd4d0e526e6144a838aca9c87889d15669869aaa12a868778d33a432c418d309b3a455953494b156422249c2c98a0e224e54cc51b29c820cb12829084349d5841c4788792222c56509710623c3c8b093a3643cc698cb2c5250d30b88e219688a3e5044443891e5841ec644a90f262834c7128249c584a0aae5984789d0d34dcb14f4a5)
(k 9 16 0x13f51c678d917627ead89ea3e0c5206a38cf13747c18aa09762da2ed3d48431c5d85d99628e67ade16331454d2519e1968f8ab1532c66c87295924a2da629554f5390ef0ef2ec3d8831262fc17e498833cd571590911423c42444789f2c4751252745b4ad1250915548505ba4a10a554c91250cb554488ea2a42744295a34857d250c591eac9611592da9c8ca88d554e5049ada1a423c9d0ab04f0cf27aa08d24298ae887283483498a2b27293a13e5689092a27d3909f5644455515932423cb11752ca8c847d21266595950b10d208f4e5591929286c86495aa08ea196314648750cb18a3490a064ab20ea3487293a9090d0638ea395390b70692b2a395b09d47d251393648d6744bc7b93d13d3bc16d3f0979e64dd6318e08f4fccb19e34c4fc67a0619e20e639032c22ec2fc63aa616247cf116f4dc31ccb05b8c93dc8191e90831c5b10658436467aa618e5f86c8c72aa314778cf43451c3cd1f3c426d370c734d3953c36433cad15513e5885592a2aa2e8930e52742c44685d152494174950b22758110a1392c4254929b221a3a4cf07797640c65a3e4f4550788ba2824f48d12a19619e9b8468752ac7896217e3cc6993a24a504d956413d324bb1251522744a9b215a6790d063a7a5085f8cb16e3bc638cf47c695a424c3248898a08f3dc79a7a36427c9d0d333cb3))
(br 146
(br 34
(k 8 16 0x4d4a3855a72588ad10a25c479d223c8d2c4388d910a075324ad08f3142c49d1543c82ac9b0e9234a909b0c92b40e2548569921e49701b6479529e8752143a4584c90bf5049d08f13a78854871314690208638c91c4909522423a8d91213141e41de999920f3145412740db38c43aae1de32c7288355c1b6ab9922fc8f23408f36c75157234ab0ab12e6989d823d574e493a1a0bf36c648e9274b15641ee468750a933c388790ad36436c5b86d99e4e82dc9d3141b6ab8cf0671066985597e58a6207923e9087108f956274bb07138c3cd311b217e7882ac4783390e05e798e21e63498a0c617e17e479b60f2438f32c4a5)
(k 9 16 0x13d04ea6a4e433c65adea38bf1352a423eb78a911e9d82344288f18a5488913aa08548bb18a1d4314850b7224f103595213e3c4c50731c65687493a3884388d1925089d1692c5352822acef3cc8191f12733c2ad073244f8d22821572ecef1574bc54ccf27e11e4f4bf18e6d82a4bf1a636c638c948c27a4fc671520d2a08512dd951352aa36caf957050a724ed230b099e2aa718c71552c478a8e4d48f2c4ab162338bf1b63a85d0b111f2fc32cf719e468508b20cf51c9d8568a14d45bcb10a116f55539224550a911a1522348950411a284cb1123642ec9d0ab2fc504cf0b719e2fca095a3146960411a5883ccbf1742fcd303897e34cab0ab48c10e08738d2313b3c48d9622accb1a11555c49c877a8240c46c939e664922244428789422b46389d27c34c8d09d16f2be5899e18a196ab88d48c2ae5095606795a4689b1426d82b44e8ce5b81625d89b36c1eebc84896247ccb0b736463851cdb274174588cf314a914725e2ac2c52305891a23cdb2fd310790b28824c41b64e93d19e4685d2a413a289121121740d25d89b1e6044a4e2fc6936c9d09d1e43aa4210e1742664e9762342a44499e1d45f8e209d2dcd903d91213e2245d246274224ab05d0d24c46c8792dcc504289f2a491141071234478c50f2156428512e2282314a913a13a2a62ad1f09d23c3bcc509d1d52105587e234913244cc4e49a92727a2ae6d95617d2ac730ab23c0c92ac919de1567b8f31a633c11e6493ab783cd270f351c2ad071b614736d57206a983a88d0db0ba2d23aaae11a25cd309191e4e84f923244e30ab89f19e36ca9a722dc9796301d48d1b69ca8e25c4e4a38db49d0d2c559))
(k 8 19 0x2c45082dcb114727c55c8395624cbb0868e31a64f871871ab25589310d08338c5596e6282be9a84d42c49790f554af8ee10d5544c49aa1e26a4c55f234b28e551c2c24e94f2de43455a4e25e5cc57cef55cbb26e6d841c9f09a8f75ac8f87babe444ab08393ea385ad4d2be2be254b2a6e2acb710f36ccb0c527c8d88f0ea15c4d8630908912741a48f0ae4989dad628eaf9de21a6582444b90726e27c8f9965592f07310d1352be5588f3dc434ef2dc8189388f1474bc2e68d92755c5588d90d43c21a4ea6e6d99211a2b42250d12a2224e89a96213a095534e92720e2869111a45344857916226e2c50d6041567487493aac89ba3e04f13e7b8b9a0e21aa3832d4f38c8d98a0a93946285b86d84fa8e4e84e9ee2ad8309515a9b91b4c4cf)))))))
(br 77
(br 136
(k 9 18 0x27e27e5b8d30ac8628d69f8a313342c3248f0c536c13ce30d345d37010a22cc51472ecd30d340d1727c38c21cbb14625c8186295534d2f09990b0d90a793a0d2564b5146629e61a27180349e662a9ea092f2ecb749c13e698970f3544b10c51a6a393d1b29b8bb0d318a8b822cb122e24c5d99628232cb78bb42c8186284c88b2065889310353c859b626e0d31d4649472164b84c9462ec8d8c189740c8ba5e18a2c5272fc3445046283150b2644fd3d14127442c5096a1322d49336ca3845d3d0c551d031032de13ea792725e5d84bc9e93924e51d031034c4d905589793212f2724cade20426452c8709f2054731427255947364d309f09913e5b84f976282568979a27198e0915942ec9509d1312b45b89b9669984e8308b74ccc505309b8a6698912c418a6393f12f24e6c8e514146c1623153725e6993227e2748d85512a4c42624aaea6884e53d1222ec2fc5893a8b99e0bb23414618e49cb30692dc489b22c4990c90bf2645d94a16249c2ec69a8e0e348cb598e4589e85fa8e34c274cf45c2842fc5d92a6883c4419761764e8698b712e2ed512d4ef)
(br 129
(k 8 13 0xcb069892a5e438931961964f8ab0ab54d070cb0c90b51d44f8993142749e85a93e1312a45a8973150f09d20e3b87190e0878672a45589992e274c510734c8f36c16a10e4c90f0c527c68a8e0a9514306a08a09262d4a514732451c9f4bc1324c5470c54f42b44f89ba5e719b6049a7a9795663836c4c9415442752f12f1261312aac18489266da7a1926c831d2f2ecad97e13a1626984092727cc709f32c5953f25e18e478a392e1265f98a13734c5586998a0ae638a393a14a5d8a38bb24d3d16313a3155b09f4cd17)
(br 108
(k 9 17 0x978979262565b867ad64dc939471160698f34bd4512a688344788629c69793729616365467a4ea089f94f13218a49d410c72845c4588bf0c532a555412c229e43c778bf22d8f05b8f7284d148c4bc4789796e2b250c9799e998a08c714f31c5fae216e789592c229ea0a461e224ea0a6e4ac50c509a208f33ca0a66b2856424d474cc24624c24ccf1232ad45093156ba9a20bb504a51231e645814a348b10c51942c4bf22c18d330612ac678429a25ba6216e04a97e5884c820c8d09949cf72dc4ac979562442c4bb1922622e2999dea282e6998d1514cf4340bf26499a8e132132a98a09592a614a98ae25b834cbf09fae27b85ac68ae28784c9713bd2305b8f749c26e5f85298e2dd23266c187b84c97e0d1514ef26655834d070bb3bc3bcb70913443bcbf089093046a8a314528ce4c84c9a21415553f31d2f1550ad93143c21487a4e28cb713f1a2256a79ee0f75044591e79823c34d474cc98848947344a98b6a8218e9799e9c87b8a098e2fc698ef0479c627e7b85f9de14a6990e1321415154f0874fc264ef48c2fc2944398e34d2f08709793f48c9916224e3dd0b08398e648348779063245d87b2565bb2a0a39ee34ca990e48c978599de0f71de4392e1621629197e1272fc32d07324116a392f0bf20c20cef0cb2b412e779922ecb760c2de6393f1c623c9784acef34c31cbf0bf18e938478bf27e27e2de5fa467b95610e24e5b93f05f16e7b92f0c50f72dc2ecef23c1767792e7984c8488a9204204750832dc5885b8e51224e8264b72b41ec15250d95504ac8b1075244c933d25)
(br 101
(k 9 17 0x13e1522ac2b4970ad1922c5371462ec8399e15925cb70648b11672eccf14a19e558679b615633d0b0a3a1e25cb70638932ac5d8838679766484b8bb2dc324bf0c92e22eca550431c69a463084b91b28228e9f8628798cf2b2588558f318a528ad3dc3dcb70ad152638aa8c516227e55a0e2862caa78315072ce1929f85d8a93dc42ca550410e5d8a348c6788114a18c79952236514b107707733c959761765b8b88db31d471844fc4386792e27c4fcb710b1ee63867851d0d3dc2a5312fc5546289f956838a6928588bb20e03194a639c63dc2d67b8633062c49196e0a538c838bf14743c41cb136c2d68796310f53c3dd3f0f74dc4389f0bb21e5b9e6458a3850c5699e7b9370cf2c45585d8699621762ac952fc4f8678a10cf2ecb70ad156638514cf1b628a799650bb48d0f3442322c46da8e42c23c48c8589b90e638970db41c21c18ca51b65fb060c22163dc8714f2ecb70f70f753c25c494909ee9f9e620e2329f89f9ee31c47a9a1624647988c93951c2dd3124687818a0a699a7e7b8c720e5596a0894fc42ca58c713f34c31c3948b27cc510b09723d3310b0e64989994f12b1a6b798717e5d82a4810e61a65588f0d3434b11750974fc7299e1334e44cc4cc52a72a289c93f4340ea998912562ed411334f44342c4a28ba1625148110e18e25c5d8ad2dc13cb0879a7e12e18a7991e2fca512b1734fcab4941761627991e2665585d98e2b5213dd17)
(br 178
(k 9 17 0x929070cf36c4cd0f1e6648d11ee156698e30cf09299e20e6d8408c22648b95628c1a4b50ab3c4c50810812742048b1322b43c44396a13268833c9d3245296e11b50428251d2556415692a4e53419e3dc62ab29c82084f9c68c8324a94f42042644096e5c4788c91a216e4e867952a285a8c248c938cf21624e9ea821c445c3090213d505710a916a788d209f13a36d411e238c6994a63831d0708f3dc4cc0d24098a4f84f90f3cc27ca50a0a0e6484e841069a4a3489128a46ccf2ec31c5d8ab18a10a4c836d3724ea688b8992944fc8b9070b703f11e5e4c726411e93ad216e2c4b4a1e0db41c13cc716e3dc6987ba2e4cd4f4f4176c086994a16e798db06994a6385d9229286388f24a6393324e6d8b11e611e718bb08f45c38c7996e15614a638b73dc2ec1ca639ee2da29472878a4e628999c64f86d8d31ee1a29185b9e64cd0f4e4a117e17e43c6d9071c613925646c4c97e7b819cdb4cc41c5d9390bb10d46d0f1ee0bb4cd1733c2de45c504bf10753c27c479ee16a27a7ba7e1328785b94351d2331c93)
(k 9 15 0x1ee16145d332464dcaa824cef1b621e5b8c5062a8e698878e34dc1d4558c53dc34cc74c420e53cbb0b538c344a79ee16e51d33069a6631c162a28e53dd171312661ee8b98a9c88b8d31174dc23c5b9ee1174dca788ba724c4c7069a2e3dc1d4c70692d49f06116a1d48b8853bd210c70688b789f31cf729e20e5da4609f34c3bcb717611234c7498e16e79a8e0b7314778ab0749ee638559471470ba3149f34d1749434c43cd316e3bd4d51c79831c9f0ee25c5b9c628e7b8719a62c5471766389f1922ed230f62ac264638278ef53455871a5e18e13a7ba465b82acd118a2ecf319c60ca684bd8334c3d9531470c718aa69b612f60d2309e98e5347b95610f36c5d9e6b785d84b8f73146395218e0ba4f85596213d272484c715634cf71de3cd1704cd471a2778bf12127a3142464c84c96e3444c4979232d4e331c17ea389f0a398e5a82d48f48c1066389d2dc534bb0bb0bb16a5b89996b27c919a21a227e5a8bb29e799ee0c917ea38bb16a31c2fcf743c27263831d472fc2fcef0c72aa9e8c52668b926176176344c704c98e43cb704e85d9a2989333dc4bd1733d73))))))
(br 82
(br 90
(k 9 16 0x274ef4ec3bc751564bc7714f1421427792e1de9384f89743c2148190e07792f55c891425b87b88f1834c48691713e7b91e264464f724c1dc719b61e6262718d222e1a49311219c751393cc43976ab90b046c7ba864984991eb28989390751ed2312124cf70a89ee4c851a1645c4389c8929390fc1121e43148420c693cd1f08d9e642c3bcbb4441326da065f83dc8591e13e122264bf16e23d111121a42625b86122221c4f9420bb3bc9b843a2e38c27cf74ec51d0334c484a1126a38358e54ec458b31561ca2145b87291e7184d44c4e524c55a3e11e2849f0890ee20e2fc448775fc5049089d8ee4447512122272a160931a64388b1231dc5f8e50a127c55ac60a113b4c4f72328784ec5088f38c55a720730b319c4492627c19c871561565b82ac6b0be1dc5990a5d98e3a8631422a29d8f30811645483b922919111514eca085053b494494871e61429c8c22728b847898902588224bf1110a11843a92e1120ce508972221dcc703198e4444b9162221163b96e34841c53cf70bb31c4f12eaf87b96e31c8f9071c62f842cc70e32dd3f0b70ee878498309120ea4b87710e28cbf03ccf75d4af8728f3276718b123d8714717941c99821d4708f3cc46c5babe18e4cc4792145cf709197e2dc799c608711223d3713f38c23c498a396e4ed1b2c5191470b117e43a060e53dc1352be728f33dc2245b88f12e1cd0b4fc3cd1f2accb)
(br 69
(br 99
(k 8 17 0x36c78843a720c536c858930b310f284408408d643891912ae89f94729e318ab14715a4c8a78e34dc3dc9c97312e4dc9ea2e09f21e2768fad6879472f2314448d9222ae89ca9e11f4e51713b2628c815a559121764e8c548411e8b847c893c448ca11021de888559712c20cb48ca14f42224ed3d0f745c8f90b4842761f83389f63d3108d6d09d8991021b698a1e2222c86589c90f26262a8e0db43c778ab22e3a83c51f21e3bcbb06b07936410c992b413b204db23c2044493e3284fc49ca109f4c488844a42ae89dad613e13e52d3b1569288590745c27c7b8e353c0ce628204c51c64f8b723c22e5089ea224849883b95642d1f05695677aae22e0b74fc478b219c7785093527227698a1e166728628a11c64f9a60ada7e1d41648f1c69c89c85f11e53c670d92165686d99215a15a3a8c93bc276779760cb314568c927d41)
(k 9 17 0x55af27790b25c2ac8b8449e65b9070d904b9b25d821445cd92dc8589f20c2dc1acd92762c47788f22427ca11566987989f38c21e03f41c9d92753c12eab9351574ec46547142778870879124f842898a1e5b9766d811e879a621e5b91f1e608b90f34c5b9b24ecab8a112647cef2cc21e6c92523247c90840a22146588a1147081093284bb1c620e6d85d95643c970a10d30ca1a86911f49c1ece32221c65193e09f34c1f8990ea45c7983a9c6272558799664782ec4444786c9de798d627c87877a3e41c22e959072622c44f9213dc6d96e62815f53c3148714545cbb3dc3dc8f1460d64f90315613e0e64353b0773cc8d88d9661b24783b88f2acef03bc9f24e5d88f0bb25c559b6648364631760bb34c3f027a6e28a4349ba1e79853cbb0359b25b88b98a4b86d8be0d91765b9171dc2dc24d3f21c29e14215258a8e878879b212e8b91e11716e9b91b47c718a391f15f2ec7185d8a910f28cc50a90c5176a391f45c9f04397610e48c46cb0a7628a8b8be08745d3f13f2dc2850f0548b11429b8588e55147193e83860c8727e43c4794f46c8f93f21e18721c989414dc2be43a8a4344783d8ee18c2628d93f23e434934ec4349f88792e21a8f83ba4a23e4389ba9e14f3148f3cc28a28aa7a4a4fc9c90d24247d170f32724d4959310f311e53d6113143c8f858a1a46cb73dccb))
(br 76
(k 8 19 0x11e14219c1ad0f10f20c19d1111e5b86c88f3bc20c4792e12e5581026c96e0b24e88f0b70ef0792dcd911e11e4e96611e54828c8890e2acd3045d03222698931de43c5b8ab25cc505b9a624c599b60d319c508558508278ee17ca12ac284c5112338629b60db18ab88b29c8810558db28e464858ce7880d32853916c4e44bd3d5c4126629b68784f419cab284e50930d31c69c8e544447c284f72160c623ce310b2ccad0c514713911e628ce09351c3b8ea2cc38cad504c70a893a14725ce312b12b07b34c9c8f33142362744384b9a62c8630971dc49d0d11e31ce305193f51c4b92b24e85a220b61dc7889d03b946718719520f31ec4e90b25c6382ac3d93927e495712a27ba3e1c61c66d8c50ab47c16d1740c27447c8791b28c13d0310f10f274c709d2222369a94523250442c8f8f34bc0f262a564b8244a891f28ca08a593a2565cc45d1f25cf724cbf)
(br 48
(br 139
(k 8 15 0x8c8584970f7464cb16131c32c8cad22fc314af9de3dcbb1033652b3dd611766583cc7792e1de5bad22c20972ed7128e638bf17128e52c9f85dad26982cccb16216151cbb18a8ca4a4445942842ecc76849f8b33247291e658d31de2ec34cbf58434d1123227e2dc13a5d9de0c52ac648bb0489b2599ee40c25c5b9a623e34c5d90331c5fae29e86987b859ac264864ad216613a9e9e63941435b44cd7157c9189ead25f4bb0bb0f32c27b8409a62e22c8798429763aaba9085d8bf0670f117e438c70d91cc559a623c1cc5d87b0ee1962ec6990721c4988f40c7982e242847952658c508f10e24c2ccab31c5d8a79a62e65f9ee9c8a7886a7e12e0ce42cb70b32ecd30889a65f88f0ab12623c59a060bf2ec598ab196196858339a6638648d317e17625cc53bc16e21c498ab32c5d8699de0be364b30bb27e63819ccb23c1dcbf3dd41)
(k 9 16 0x23e0ce628db19634c42d1f21c9d8ab0db4fc6998e0d622421c2f9421dc59a5e16e0e2628770b72849706da722dc3a8911923cc8f06318e1465d87712f1ec4e44b9561963142ec358db19c5490e16251c8f0bb2dd070d30f32dc5982a44b8a351c55855a766582e269a8e1469d891956638b893b1e642c9197618a12e21cbb17127e27ea399611f3cc7757cf70850890ee5d8629420a1314648c74ec3145b8b30bb31d1f0a10bc976788648b718eb0931161262599b27787b8db10708f07718c51a8e6586590e1b628e5accb16c0ee2081ec9111e588891711e64e4558e207b216b7a620ee166799e20d23dd2147c21c484989568197e046ca91a68389321c2465d8b708394f0b34bc8734c671071dc32c0a94fc3154f32c718659a6838628c94bc970b723c2ccb31122c62791b24e17cbb12f4e419c21cc923c42c628e34fc23c23c102658d93148751cc705b8771431664389e0f60ce2a631d4321c21cb717c0ce32c3f2ac4e46281d4c551c2a4559922dc8f0c927e31c598b893b53c933dc36c2ecab1522cc5b8d301dcbb224c90a31761a4c50c5192192638698b72ec1665d9266c9de2ae0ea348d3034d2b5d49a995156325110cb176b2832cb2af250c31c8f41c50c36d3d2b638d032fd4105599610b1560a5a3e5584c47724d3b32cf716611e6d86286292e2ccd304995143c5591f1a65d80ea4983b8f65d8a30932ccef077abe1a61ee34d5f23e3bc6707343c548632dd33))
(k 9 17 0x1592c407123cb10cb2042c49d1653151908118a2ec594a90872746ca820831191a65d88c9e6ac838a8278859465a8a0f731c648ef196a08d958432ca086298e282778a096534d11065a3e0a2a82208f13642dc6398a18e478434f711e58a7216213a5d85b8bf1a66286299618a574c748431c2baa99ee2562ecd306b2741ca0f223cc717e548639667b9030c534c711b2275710c90c70bb394cb17e11e628d348417ea1831c5fa8624ccb16e17e5d8778f72cd6106996e16e658bf11e0d321c4988f31d110b717e1662dc4b9a63bc4649d11e58a7a0205653dc6b02f91f204789762ae1667988718e2ad632ec2ed1f27e34c3c8638659520ad31c810909025d9ee9e82053d13f11e658798832a45e49e97e7181069886218e408548bf3c49d09d09711f21c659021024784784ad0325c438e213a32c5b8d31763498a09d1dc8f82d84e8ee5f86da0620625cd30478e611e4088732cb10810b09662b48514104b881504b720c2dc638834c431c349e20590592ec8105927416132c41902274650832a47887921c1e4b136525)))))
(br 57
(br 139
(br 162
(k 8 14 0x2324dc6495b0ef55c818cb0c719eb284b8cb0bb2dc638c904ecc94949b96533d0b0cf0489964b8589922ec4e8499de99842842a562ca498b59422ca9988c9962569d82e258a7613a428cb06113a246589429281dcd319e2fc34ccb0bf594284c74e4f716f0b09ee24c5d8d333c2c4b7224c90ab4e45d99e2fa5085d8f357d250bb1e631d2f07b96e34c324b31767787b8ada4a5f8648324f74e45d89323c0ee6988f16e32c5f8c719526657c959ee26e67a1a6c8b489c8af9652de2462dd3934c32d552563ccb10c71762a431ca102e8bf25cb10910e2678594a11b25bae2152244509571626482c4caa8610a598a10b71422cc284c91574e43255923428427543594d10cf09d0cf2a4c9079b16558a11651661922a44e8bb63cb75853d)
(br 72
(k 7 13 0x34cd12cc658c913d28447976176678a91562b42fcb10b115665aca0ad33c5d8bf0b3102444ab15929a5892a0cb5942ccd11a6264850549922fc184b11321624aaaa13e3442a45699e1b21a6689030b10ba679660ba48cbf0cf1626588187508f2745588532525092919272678f317e0f358c5593313a5d8b290b34cb5)
(br 172
(k 8 16 0xbb0d31e6928851924e84f8ca1ee5d83286790a9caca2343cc9293a11a195750892ca4f5552a42ec7503bcbb1a64e92a0f325c5d83a9a617625c698bf2342166993f2541d44a93a58832cf309d0cb2ec408d92dc274929920bb274494a92342ac6992a13a10e2fcd312e09d156929ee5888a0a92ec0773dcb108911a6c8930bb274bf18e1523cc4999610a2ec589251b256c4850b20664832cb11e64a91609f1a65d84ccbb1ee25c678bf27425c40c558974944f4952c42c4b709d0ab13e13e4ba4a599a223e0ee8581a9e623e8884189f33c27e6796f4e42ec2ccef4ccb5)
(k 9 16 0x2fc8b1962166382accb1de216638ce0a095624c5dac66786c85b8cf42cd3031c992dc2ca509561122344a89909524c2ec5d2a44949c9627b8339920b34f42fc598b7192465750c95343cd2109d09f2548505b8859922b455cd9206a083253b2e6156ab93f206b08b14941625f87b98e16269aaa232484889552d40972c45d49d4842dc5084e99222458a9a1928c8c28aa9769c86c869962162204ab08116e4ea4a13933c4e479a3e19e3bd330cf1a65890b2d58115427c24a5096e23e558928a12642ec6493a095224bf0831962ec464652aa2ca42895142548444cb055a722eccf0bf274594859a65a8678e23c4888ca0c72dca115a15a34c9905f952274450509562b44c8568bb156648ea19630a678479552fc950bb1611e25b8918d9112204ab0bf1a64e85d89d1b240cc91329281129099e19e8f88f8cf17688867a161a61026793a17647c798ef13a19e5f85d9a63096ad48798bb1a633d250c91a64293a13a4f86495624a1142ed1909d1763dc63a7a5685545ba7a11619e228bf494a903a98e2dc6994219e27a13a8897e34c950d316333c5f96aca8d228231c23ea687ba8215ab28a19412fc588ea2ec0752b5211520bf1d4b11212ec2ed11282aa87b84c91f162445651b29c8558b30b32742ccd31761562a42b4991953d064965141242568ea4e45d99e13e2c41165f8972ac6985f8b113e33cb309c962688548cf162658919112325042741a69d93d655212ec1625d8859a6aa92a2b64849c8818f319e8f88faca1215050b2d56d))))
(br 104
(br 152
(k 8 13 0xcf23e0f347c4fcbf2dcb785a867a3e2dd6705696e27c6798e0b533c3cd1f57c2c457c38cb747c63aae13533c33c9d8f325c4d4b70b555c638678bb5150f0db2ae2ac274bf06daa236d5f07b2ad5712633cbb0a31564b8a68a88a12d46c96e0a12dcc73bc2ae276af91f1265d88f8799265f8498a297e4944b85f8774d41dc4a93e588598cb065a6a588ad0b14ec4284ecbb2042ec9333c0ba5083cca123448c9a8d92b44986c90a162235452dcf70db1a609736c8796a31c5f8b705199e36c5588795a0952fcf34d42c4718919ee2466c8cf51537)
(br 162
(k 7 15 0x1222646d8972cc698a10771661626993e24c274c909332c4fc838ef2ac33c33cab1926387b8224f719e0be1e6679b20ee33c932642a67b8234f71c6338932841066c9625b84e87b9260933dcb1206162658cf09316e6c97e1b633c2763b9de2fc41c5093b43c41c878b12dc4ecaf92321e2a24f84f90e1625baae13b284c708513b27c5984d49d2c44a8cb16e28653c4f9262be48ca13dcbb)
(k 9 17 0x91a7a2542e2778f70e31ee9f9430b34f48fa4a1c64ed192ba16e4642dd1f5441624a9692c25745aa221c612a9d9110ab1765751f0ab18e2dcd90ef27e47c444c91e64ad5b4d42765047512a2148885a9115748685aa7209d2061566ca820bb3bc678db4ec998a0a861569c891a3e928b38d90ef137364ab0a192a1628794f32c4cd110568bb57c58cab0954cd1f08395647ca79432f234ca14d410d15a3aa821322856512a222ae85aaa22a22545aa322a212ac297d085595390ce8ca1321562fc679624a85891a17e33a5a84392a31c754d441c4b8215072dc11aa78cf3dc4d453cb731c284559de1465f89c85d1392dc9aa3e92882c087b8971562465f84998e17e8c89f19e2864a89c8991942224ab0a2322869c8aa1111d4a687b8cf27a8caea14d2768c85da82176176918e34e48588d99e5aada12528c4f83c89307927c9509f10f23e10714c1dd1912a4f88f97e2a64ec79893222779762662ce9291f33c4949a9371b60f74649f2cc9d022d5717e32c950cf1de2fc3bcbb23e2cc9d2ac494b7067a7a23e9c847d3d272434750bb0f60ab1549d27243c2ec4e87b25427c559a69a850c358ea2cd190b7ac616359c9d09d0551ecf70f712eab8b1a0e12e27cd3494b10cf11f19e4f871a6e0ef28c5589f08f9624a8894e41269c8ea19e27e8f8a33cc2fc6783b9de23e2247796e31cbb02753547c33d3321a19e8ca1e5aab213533c2e26c9ee40c8f99e4dc8789709d27c6d966067166679561561d4429920f315f27cf703a89527c55aae21e4387b90f23e2745599e2164ecaf9232820ea8c8aca4a8397606141c47c818b31562144999e27c184772d411f08d1944a99e3cca312526a324b30932d433cdb0f10f34349b93e13747cab2fc91)))
(br 90
(k 9 18 0x4c40b724cc520421424cb71e43142acc717e818408c747c4c41c94209736c264b30ef2ac19c42cc71524c4b70a118e5d8bf0870b731c25cab17e17e79a3e12e2dc2dd0f0ab31c478bf32c41c25c879960bf3ccb70e31762628598e498c20b731c12638cc713e8f8b121636c204499de27c5f92f10e2be4ed0f36c21cc715f25e47c4f9565d8718b71072ecd310b1b64ec5595f32c7709318e0c724cbb0638ab3150717e11e859030a117e16eab8ab12e2ecf305d8b717ea885d9622ca55d0b36d530bf23e2ac5ac8593b38c8187789f17e21c4b9e617e1425b8872ec6594606d8d3544b109f8359e61324f98a27432d0b17e2be6996e2ec284698ad05daa25fa5e13921624c5daca4bcc704fccb3cc2ac9f18e8f8a88264692f24c45096f3143151f3bd114949893b25e2e68f96f056a9e15153d671332ce8f82625696e97b1a25c638545330b149507098902445371311072ec9b9224fc24c26e999315445456f0b326ea590318e0ab31c659371b69f84889892a69869941099922a88d4a7e1a6b69329c83b8c68ce444839370598ce4dc438a8a0e4fd3912e2721e4c727c26e4a82b4a894329e978b784f4dc9fa2241c4449f92631c2ad6512f14b2acaf93747c41cb3863a3e57d0358c2965183bca092f26e4b83496e8d8bb11f19646c1a4b74fcf311f0a6a3e12a564cb2d640d3111f57ca98639374ec26e9d9031315452f049a6232ca88c0840a6254458a9a2a28fa1a0aa4ec49848a5e2ce4dd1f0c740d3513559418e988988a8ab265898a062ca564a89334ed1943ccf)
(br 76
(k 9 16 0x16e3dc7185b82cd3743c4448f13d3bc3bc97364164418751224e84e93e16e558504ad09f1b224656856a7a918931d5650ad4bc8c84443a4ad14234a6a0d216636c498eaaa8a08558a91a4508b3214152a7855a3e42c56a4a0db4e436cb721e2ac4f90b514c70a296e58836c408ea15221e4e4b312e15256893104348444ad0ea4e44292f26a494c70d90ca222494690654d41122824195121e2090a5b863858a1e2a41c4a0a721034e4879192765984d4b118e4f85b9e6a284d44d52521e4e423e9a90f232b38b1885272465370f71d4b3087a6a569226785b828cb71de9c86153933c4b8c70cf15343d1911f10333c50a4a031d392565990e284498639522ac4442d85492667836d3d2224b848c63831d6b47c5b081364508778cf4442d5b41069e8888c72ac3cc272638f32ac2a49f06734d4109307993a20d111411066c96e2846907b98e10a678678b71ee25e638419a69c86785098e2744f4d343c1b634d0f1641ee5b90f1c612e69a560d92dcf30589b62049f514c5)
(br 69
(br 167
(k 8 14 0x13a2ae8789f1426d84f98e3dc799761c63cc8584b84693e2065f9b6548284db0c717eb685d92212e6595a1072ec638bf24c5981e6ab8db3bc25cbf26e15a6390b0830772a45685d91e25c638b317e7b99221e17e9b823cbb41c8f86988f16632c5f9ee27cb10c913a23d250ca0ca23c4991227c324851a43245f8db0693cc4d4cb2a4274a99121dc4188f12627c690c92b45512526a5884e8d910225c3c8891626283642ec852165486c91a25c32c4996208925cc513e1b22fc428932754508f86c9e61b27b952224324970c924c4942a9622ca27a9288fa6a2cc9d04093a2c4c5564b7)
(k 9 16 0x112778d31765b8f71b615225c4d4f72066484ecf727c1561925b8db2fc6382fcc916e478568b717e4f824c56cc74ec4f8f31312dc46cdb3bd5706d86d98e56821cdb2a42fcab16e15a2fc9f4dc1026290b31c5f9562344a8910c92dc1ee648bf0b717e24cc52743dc5f95b09338c8595218e38c5b8bf2b53f0970b12cc18a1b671a6e19215148c315390aaabe9a855a566c8cb1267b97e1e61453dca899634c2aeb886d8ea5f8508f71521ee4b98a26263a1e26e234235071c606a0aa568c51427b91127c13926a5584d4ab2cc719ee0811424d4ab12615a7198e16e658194b715679a3eb58658850b70b72147989f0db08f1de5b89f10f13d41c438f7214bb2a43a85585d9b6364698b70b71666586d8b72fc8d0af95710e5d8cb1664888387b89b9b65f82284496514431875131234c711107531c9f13f0f724ccb1310429b25488591227a4096e5682ec2fc6d5146981eeab85babe27c1353dcbf47cbb10f34c550559ee15a9b88f21e17e4b89f1d4b103a8db2ac4087b88f11f25cb109f9562c4930f73cc2145093e1562145896e62aba0d920ecb8bb08d976b295b21610a2343ccd90ee32c9e9ee0469ee4f827cdb57c1ee558c913e36c5b97e13d1ee5589f1b677aae13d65c2fd830d356c4ec34c5fa4616e799ee1b648ce34fc18a3ccb712310e5f85b9961422ae5698e17e2b45889d0a13149f47d25))
(br 146
(k 9 19 0x438e31ee15a3ccb72a421cc510718e64833ca92ec3a85496234c1921032fc4f4c720c19ccb0f73cca90c72625688d8479621527b8810e211e6482a95a5d8659a64683cc324cf2a4408751562cc6c83388319233c4acf32c42363489a9ee5689598a4b8368750a933c2ac850ab15a4087913d0ea468b70ab3140be9596219e2c6ac99251840867b021926c8568568c94841dcf10cf2046918111e5885f8909de47c2ecf70bf3cd590b31622dc40cbf0bb1e647a8a1562cc5886795a0cf2b4b74c49d09d020cc7284659562cc2765d99e1b65f83cca123e32c6c84686793a338bf2dc2ec5f92218e17e3b8a11b25b8810d2418cb0cb18e6d83bcab13a2766d9761766783dcbf0d914227e6596e7985accf0ca4895210208719e2fcab27450840c9d0872844b8bf36c146448810a1274b73140bf19c478b727411e629450208d22e8a291a548a30999de31c1b277a8a5080be3aa825c49132416e16e4b84e97e1028f8aa13b26ac093933c0b32855b0552ac8c9ee0bf27440c8f06591a274a90db2843dc678f325d450bf0f723c67838d1f25e5b87992e98847922588c227c38c5f8818a78a931ccf0b2a7e5b8568cf1a61b2558bb0c923c31c9f0c72fc3646796e9784cc638970a998eb79b27782b4cf1522845584f8b1156244568f325c27419c2844f98e54c4eac64fc4b9332965ba3e19240c38cc706485596e2764f9de31c8597605b93a27cbb10313f2a45d97e31cdb196ab82c4658d61b64e48f0bb17e2dd5508911a274478ac9626484e8549922ec152648bb2ac364b70a313f2a49f0971a65898a1a631c27c658ce508648cb17e48a0e14626a698c717e18a23e5f96b0bf27e6588f8c548c4085489f15a2849f98e55855847cab2fcf30bf196224224d905d93a6289895a0ce3cca12dc1dc5b89197e0be958a30a327cb10810bb1562b43cc814ec1dcb10b127e658588f3364cf3dc53)
(k 9 13 0x4fc4884a9760952ac498b70bf19e9a9ee3bd631961565f86d90717e5d89789520e5d4cf09519e1b29a9ee1032fc658c70cf5953f19c36c7b8cb0b73645c47987b97667a361ee1563dc678932fc5b85b8b19ee1268386daae5d93a0bb2ac6c8cb2461568882fc951522224e8639966d84e96e6284b8bf0bb13528a5f86d98a4e87b96617e5584e90213a0d21026598a1b29a95216e13525e2a94617e5591219e3dc166208ea4899212f38c558b31b616e0b74fc479ee47c4ec2c4931311525ba1e6585b8c51b67787782a4ef08e0a13bc8314d25e878ab2dc3bd072ec2cc6284a9071465885592e12a6c8254b10ca2cc91088ac61062cd0f0c5324498b716720e5d93a16e254514b3059ac648887ae21ee9c83398a0e223cc908d8ce2c6839765499e0f71924b8f742c9789fabe5b88f13e25e27ce31de0f627caf90b1565d85b85b97643cdb16f0a343c1dcab06495611e1dcad0952c5371071b247ca793f10f4dcb71371924b8262afa760ad25ccb1b213b27ca33dccf14d33)))))))
(br 72
(br 95
(br 154
(k 8 16 0x3241ee19e34cd9194990b31a636c28ccb34442c6791f1965a8698f61b6458544bb1070bb444b2ade0f726e98a963642ed1f11f13e36d2710726e2a643a064e87788706996247c3d8f751c3bc43a5e17651cdb1113221665d9ee59a821ec6585996abc840d794942d4a889947c0ee5aa62302262b991f1966899e1250a3176688a996a8f8bc941132595110933dcf346c2a44e8b11321b23024c8d12cd45065049b063a8d309909924cf719612e42c12ea397612e24c4f8cb3dcf304f9ee36c589111b2afa1a2064dc23e9b8ce11c49c6888b4c44390704c9395ac498afa4a1415ac929b232cf708f9ee24c658db434ab)
(br 178
(k 8 16 0xba1061473c422d1b21a3696234427c9d06d2ac274c90570b138ca3a4a4ac9b84b8772baa0a1a0ae21646c4993aa1815c8d96228c16c9d47c1a64591213a13a5d8f105728c558e2146478ea2b4a281524184f4cf28c4593221c1160a665a8e4f827d1f196918c08cb2ac1794f4991a245c8d9410994ac9c92611e50c5050d36c15627c4591727a4e83895a888ca1275e4174264498b22a25648d8db1e248d434649587888f4e44e471aaa1112c44c95913933caaa3e2a61c64f8872163cc40c9911f33d252d42744f427ce315646c8b1512d42d422d51444e5)
(k 9 20 0x4783096a19624636cb51dc32c6510d1666c864a0611e1b24586122e27aae857c55916116aea622d4e501569890d4945f0e216627438c176869962cd251dc32c6d8ca2621c6ac8c940c3244c4ab36411640c2acd90cf32d3122e7284f85d852d4713271821ce317628d23091a724f49f95646c28c9d1393252547c13e24a1848738c4951b13245c0a61aa1aaa91a045a623454527a0ca86872aaa4984dc43416aaa458990348610b51543885a1ca32b5a255111410db1329c84590d22e6484f83b89f0db26459a722ba555111412b224c23cb3464b508f1662aa3c47b93e0ee588a31562da4e88895550419423d5522d310789629e8950cb08b1a64ac4b867a3249d1108b1a222247d2709325c7ba6208b1a625d110719ee25d3111149c38cf150415649c9d4f422c49c889922a2464992ba51aea1c608f19e5a85a93a9884c4b52a2888309032ba9e88ca2e7282748d9ee38c6789199623e23e123574e347c9882ba1a3c47711e5886593e27451a8e13e07b3dc5588b48c65aae13a47c519920ab0a31ed2310e2725883d897146a38cf08da82649b219281a4a3a840d2513e1124582193216624c4389299e6c88d84b8a313ea08869160db1844591e648af819c728c2418498be2064781ed2511f3cc530751ca2aa23c5990d30224e27c8b1e29288c9715154f08b26436c952c422415c4950d06120c23c952c423ca90ca0711842225891624cb30ba945364589328b86787512527c27c953443c48d9031311533c4930b326e16278a2211632c47c4d2064448f0f31b61963d8a389724ce32d45d)))
(br 103
(br 104
(k 7 14 0x811c64dc1ee518c249c8193a21427a6a26a9390f0ee8d897a6a518750ee2753709d93a10e3288d514b311b25c4f88184f93a22e4dc8d90732c4b95626a089274ab10a25cc903d92e12e4982ac4f12e8181ec5592e18c3b8b30f724c439961024281c8ab11f1de8d88719c24c4f8ba5a84f8a09450aa3dc4c45153523ea890220626ab193b23e4cc93816c932cab7840c7b126a293a12e1dc1dc9309d0ae3da361075444e93b12612e8f91b2acbb)
(k 9 19 0xcb17615a0d6658672ac29e5884e976478568ab1940ba1dc568574944e86513d2224a93710a5983a88306530a53cd90654f42ca6a4e43026c87a4642369a95a27a27a53d352322e87289a89a9ca6ca8a23e232938650e540c9d0102a08ca6c88d162275250770d91941dc8c92526a3888d8823a836c928ca4444090a599321191521949a8504c9106929172ac4e8951321064c48c84788149428ccb0631d425c7726a1562664b92a5888d8329522ac2ac174a923c4a84189512523c8b9620ca53c4a91714522247840a4a2249d2ec3dc0ca2649ba6ac293926212a2667289d9810baa2a322329284e92710324ea284eaa624e4451b0d924a7b8364f71a69ba9e598c22ba13138c478b113aac8c893153492855a721ee5f42ad374d429a9ba2215634c599111395445b5412f22225e449888ab2276c889b93b5441d4a688daeaa0a3220632ca0820d7925c564ab08f4e42b4b34942b45e5071129a87213e32c8fa624649b94116523ea884dccb4d421438c934fc0931accb23e8d92e13e2ac53497021a9a4785349746c5989d40c4c40ee8d81ac9f89e5589991e659ee2ca6983586993712646c7722e49d1162c166698f708f25cef1390f62cc6588304789a32c4986909740c3b08316624d5308891e9b84b8cb06b2cc698888c620c498ca09732c46c932064086d86310624c9d21c46434cab2c63dc03492a2f8611ec1ec8711123c9d09d09d49c9c8f712f2ca47d5154c1ac568ab19624c5987b0930d621440843c811ec558be26244483881a8e4789a91f25e4ec2cc8fa2249425d311dd1b2ecb5))
(k 9 17 0x8f07722c365413dc879e65989f025c612cc4589d1421ee5584295277809d21643c9f1b20ee11b47c9713a51424cd93dcf32cc2ccab1de68824a588ab1167788712e12e2ac1592365592e778408711174343dcaf91f24e798ef1171de788a88ef2ac1dc4ecf70f747c8383d8710ab28cef0a324c9d27cd109709f09f0f63b93a2ac5511e11e3a8a891b2142741c49f4d41a24cd5125cef10d10e11a13b6045651f4d41d56534424c3a96526aa08a2a2e23c2829e90a7b99226a2c4998ad1422be5a828e87a6614714753d0f13941c8b23c938544b513a2ac4790e28a43c868ab11e21e2663bca392f2d4544d146c9388d8a896a8392e13a10d13a3b9a21a205343c4cd571dc4b8b53bc43c8b1332c62ad270ab41c9f36cbb09f08708310e6d8ab0db16214136c55a0e4784388f49c8f8564ef23e4b848c4cd1f3442b27790725c9f1593dcbb38c0ee7b83dc9f38c588878970a39b67785091e13b25c4395602b8ee589ee1ee1ee1ee5a81d49aa76778ee0a646843a5e4449f053c771ec978ab45cbb0194d927a7787711e27c878338970b109e9de6c840a168b843a1e9d83b89911e27cf711740c4f48b84c91725c9ba22599a60719466886897640c38c8b26e0ab3453308f89fa165589f0a0a16498b11761622ec5a9a622c24c3449f1dc3645d91f16a1569b89f21d170bb1330b122c9f16a4786d85891f1472ec8b0c9344324458b11a24f8534db2d50f1595455f2762988b14646c499171525d8aa93315f27e0ee4fa4a45cb104096238cb51172b438c17c4cc9f8d127c6b2ac2ac71942838408558a932443c930932342cc11e649e6192548ad01f8c2558308932d49702cc24cbb17c478ee2ac5184088f19c0c63b83b9e624c558c25884dc8116a15f2c48fa361e67182048fa4a26a5a95623c873dccb)))
(br 162
(br 146
(k 8 16 0x16e3144c8c72042047708140c288d117e102588b7274324638c50c52dca109d1622cc5b8c909d1545d9b205487898e479b611e5585497e17e4c8b70852cc274d103b93a55c6c962228285570a12c431c31c7baae33c9d05589d10b36c274464c531c344e3192ab90a18a18a1e64282146b344b719210a2aca10590ab204688a1274324bb0d32c4d91790cf56d035f41424286291233c4f8c91626582ec2ecc71612e26788197e5484296e08b3148189927c2dccb0e516e3cc658bb0a0932628b099e6c82fc8b20625c4f85b9126486c8d32160ee598599ee508ba0184f731c5886d93a2a4a11c62ec31c5d8bf1b642c588429c61a22c4cb55c2ac5d85d9a218e6d8cb0ef3243bcb34ec4ec46ca91666782e84ea7a19e6d8c940c8d)
(k 9 16 0x1591262dc50846a8e43c6488593b2644bc5c4b11166c961142ae82ed7153c2fccb0b70b250c234b33442e2508629620c7264f12c213268aca918214d106da1e4bcaf8f12c2ab8798ab1766c8678ac9473450349c3dc5b8ef1962fd2b0a1aca1b2595591a12841322c44e8c715215650a461564ed2f206b8834cb118e2fc2ec6396e2ac3dc42966688598f30d92ae594b7192b0a2e0bb18e5d8cf18e265270ef31d8719c2ac629ee34d411421525882149911a2ec5589f1522c450aba0a921e2844ca462ca93849cc504c98a3dd4127c49d4f22c17e23c9e9652c463834c8b1472ec638b2a7a6285b8bb1322c43bc8b15212f2acc73642ac5d85d91e31cf745c2ec33cd91963241b4b117e1a622cab0f708d4f4b309f0992cc5585b942639a29c82dc9d04b8bb17e10216e2c93a1264c8c20f755c65966a08c0851cb28c221433c3098a275412a42ec4e8308408616041855108124c7893b3148b14110a0cf0853dd41314c909d0612ec9d17e2ac59899152a084789317e302ab869a760f7504cb31413a5d8ab1662a5610810c72a4f145c45c818a8aae22e1e4cb276264b108517e13a4a8678952dc254ab0a186b1b41a63593a588b334519081aa21b220612a6c962bc86cac216216645aba09516e31ca90b38e92dc9917e1525982a88b3254104a9626582cc5f8c716e2ac4a8bb3643649d0b14ec254cb3441626886589f18e458639562a431c9d28535))
(br 172
(br 104
(k 7 14 0xbf2544d4558852742acc70c928c1511546c92a214519232553d614a091126a2249d059112b2840c9d0852046c889494bb08d0851124a96e13a4649c80dab28794649e855a723a84e8b29391d51f0d916f0d654c9d1395f428c559020ea71a4a13a1d43c86c881155352c426e2acb12cc27409a1d4552241544496221447c790ab0a32245889d12e9b82088331c20c1acb10772744482e84b9963a86591f5444445510a408215393c4b5)
(k 9 17 0x2c45185f85111f2dc23c5f9620cf2c46d8c71564093a16e27408f214810e212e4495612e5885894662832426aca1a41a49088127428c798ba082469520c50c718a6d8b70c52fca90bf17615623e629024e8104a923428c25c81077956698548a323c24e55cbf1a64e8659d25888a0bb36c254b71022cc18e6c89f1947990212e5b88f83493e5d8a30812cc1263c4718e20d24083490a5485b8f2156156778b7254c50ab059952408c73243143142a90232c5f89507111f32ca789b8c52fc3149538c3142fc751792548c9e25882acc515212a5d8c91621b22dc8f9252fc9d22c13a18a2049f1b25d85f85d98e5485484b93e5985d86395249841c5485f93d1a4c50c52542049d1125589d8c70a78409664ecf717e31c839761668184f996102224ab3244dc5f8cb0cb5bc23c838ab2ec3dd530d3232789620f318e6284296e23417e5492a0b73142dcf317e4e8698b707723241c7b9762fc478cb2c4450c90b712627c16642956254c508c9661dc4a8bf1965885f8a396534cf10c513e2fcc70f31de31c698bf2748b45c5842a42a4c710410442c7b9561764791227439428c7509a25c548850ab0c70552ac8910a1d4690638ea0ca628f20aa07b2242ecb71a49d4841d490885055a3e2ec4283ca7228aa218e27485a2207548427617633d1f2061466585a11e1a433c31c8347c552246341eea093559424c818bb0ee1ac9d584194484893141acad8a39651a66286291218a4988193a18a444b798f0baa76c09650a340c4ec9313732ccf067867aca6586918a18a2ac4f90a246499ee1ee33d514648110309331423ccb15615640c659a619e0ea4193a1964dca997e588464811623bc6d86298e12e31c5f9960c5464693c4b5))
(br 182
(br 42
(k 8 14 0x27662a224e9552ec4f85f86c911314449562cc364ad04e48889f0c52fc6c962196192aa8c71b256916a78598ad284065a22588a122d5d0569562cc508c7044956284c511114222c444ad0812749f0bb15a2ac599921763245585f9a612a598aa99608b4e49e911314b145c2544e51130a6884e49194719e288909b608f4e4b11a221632c6291f2044dc9da3203a9264488c902a08a0939049a7278814c8913a48c6da4223e408d218e32c498db284b5)
(k 9 20 0x36c0ea638ab45c2acb54844c8d12ca0ca0c24a85a8ea0ea628d95040ea2852157418aa08c922e28e36c64a32a682ae8c93b0f1156b291f2d425456899505511171168b8c5117324315231b6574ab0bb15224865137344146329320bb45ca0ac217e5742a44c8bf5046886999e7186d94719e5a844895142142699e21422b4548569920ba5a8a096536c394284c516a4c98e9c87b91707531c1c63c54f0cab2863aba19ea084a8b3344282b29b29e831c5d0b13943684e47290b2cc6515606785f93232aca554264452b450845917097344628a11d428245c4c8d12fc6792a888364ad1ca27a1b220e364448712a417e4ca22a091f196284c50811123a82c4c51422742a433cad1664c8638bf0892ec1b4b116630805b25cb13145486293a1965688a18a132888a115aaa84f4a09662ec568ca08127c2fc4f9623aa9e05f8791d46c8a922c5084e4cf17e4caba1322c4162558b30ad32431c9f0cb0c2508589123a8728bb17e4e8858639ee2255509919416c658a11020ef47c50a4219626541081139324d90ef0f113a69a2262a2e1321434f4508ad2821429c8ea0d68c82c475114d109ca7636c4089c8cf54428ca10c71428f941058a8e2826791f40c4e4558a132c1a69d8409962ae32c7ba462b6508225a147c205030628cf0c2544810f236c5d484b50b41261d44593a0992742648b2fc10422c711023c419ea08789324a8459ca548a10548628cb1b24a87493a1943a84589d595411425582747198e568498a909513a18a549561922fc22cc51524f8639421a64c86584b95624c6485597656a2e06d99e3dd4112719e1853923e23e5088f9e22162826d89d1ee1ee49865a3e1b624c818409961028f85d33d212d469))
(br 52
(br 202
(k 8 16 0x9e80c2364952a423c4598a1e627a5d8918f722c9d0c90c28c88caca4f44498a12a5495627c56a8205d93a27c5fa8208a54a4205589f40c648ad08b365411429a8548a086396e6289f1422825682a4c50549b24a97e4c8b09812ba0db126205411eeb28a09814d48f8358265413145d84ea162f28f87944442c69911284464f10cf0f621419e8f90b2dc42c509b61426988597e9096a1b247c2ac7b96f0f756d192aa0f73245b90b11f2fd210f317631d3d45c47c364a909f314054902839b627cbb14217e1762ca6d93d14148cc51425585f89e9b60c52a4cf14264842864a3e36419c458bb31434ca12dc33c6d84096e11e5f8a12b525)
(br 212
(k 9 16 0x4e84a8bf3144d4a905584e8ab5046106590b1b663942126284f10a123e4082ec811e231519047cc72ac0c26591f2dc13a49cbb36c6988f90b2fd2109daba5945751f06b5849c99e18a18e5087989f47c314ef16133c5fa225a81c4c50d9111314b713e28427438ca1282568678889191b618aa098e3c4b50b50b5284d30554c55048c862a7a2aa47d352fc99036cb5284548c90ab0e313e1acbb06734c282558a10672d4c731465827a888408a621e358f13146596e13a152274c504c9c68f88f96a5f9160d65f9525b89713e2b45a8650c52ad410ab17615638ca906b584710a92c2132388ad23c23c23c5fa824e86289e9762c2548b099e152b4823ca915a22c4b86293a32c2a4b5504810ad0b52ac2b49d08f93a648658bb0ab3256f11f19223cbf06b11e47c649529082a4bb0db13a5f8cb11f2d420e4089f08b2dcc53c5250b70cb2fc324ab0bf0ce7888f3cc3cce5165274839761929385d91618a11f314bb0b71566585d93a7b855a0611f1ee5b9de2162165085598a0bb2dc9d0f1264d305598a56c8f82aa44a42242569612327b865a161762dc558c521632d3d31d17)
(k 8 18 0x19213a5d82fc9c976628629352a417d5855514223e4e87bac29aa425942be90a9a23e9c9112320a39b6a789f17e256628ef5042f2a093727247ccf2d42460ab4d51f26e26e2ac4089aac232cf719e534a0911137464b518aae81528da8226a638c509728417e4e88d98a23e5a8ad44418a548bf15a2d4ae895aea8c93223e2ba2d42854f1022ba2d5614d453d2b0a129e9c8638cb17e9091902dc950ca6286b0b71642d4a79d20ca1ac9f0bf18a77a824585342c9614441768888118eaa82d4558aa92e448449422a431c5b8bf2752119d09916e448559d2a08628aea42282594959ee8ca2e0699b22726296e27c34cb5023d411b6629352ac2dcad0ad0cf2d422ca132c1522ac1844e91e5bd070ab3dc4849f12147c2745699e20e2ae5b91f3c4bb0470bb23c1dcf105ba428f8c52fd25)))
(br 192
(br 32
(k 8 15 0x628628629664c8308639325a8c90c510a54826454a6e3155d32c6c8a08c2132a888d94f2c40ea639a21c65086396a17e33d0306c9de3dcab0a31560ab15a458a90c72655d16a53d1f4d44dc5554f064a9ea6844a6a0a92d41d4c50c5112648ef08933d4108b0c21d450aba18e2ac9ba2e9083082353534431c568ab32412a8b877a6a344b114126a1565896a18a31c5b8a09353643646395a2365886388f99e5a932888132b28750cf16547cb531c33c59cef5040d94d4c753c36c50461063a9e21451932344e30aa96517e63a2e1a247c47cb511f45c5f9569c85f89910b1761568f8f11c60892b433cc717e1424c85596a9a8c51351c658828cc70cf2a4508679c60cf38cb11e2a384e0c533c508bb0a92fc5d0c50990a3314d9046a826585594247c3bcb08e34ac234548b113228438d61099195392dc46c594cf1c61472a44c8a1216638ef36d25)
(k 9 18 0x33c5f8c52ec17eab88d9b25b86496618a2ea8c95622248c95829e5d48915f5e5350a3a6e53c95863a6aaa824c890a12756148426e2ad350f748c4452b54426a55c4d4ab8ee44a8216228455a7219e8c96a050a3e5842041a6508bf1d43dc55855ac60a3144ad225211211d2a0858a2208148c33d37464b55744842755f2c463a6a3142544d49d18415c4d49d18e648629020ce5089a88105f962888a12d42f2588ad22208150ca10b10d3285355742c438ca14e42fc648648c23a428881504274408614648b17d0b0851aa227461cbb12a9a8a896a1614d4b8b0a9181969aaa295881a8207b5451f1434441c69a91f4e4d10bb1391114ac9ba9a0d94e5612ba50447c818d30ab42c31c23cab16e7b85085a91258a422822baa3a328b81629c8a79575c52315515b5f455579232142345710bf58423cbea72a38408bf13e36c6792b2c2af8628819022244e848c7bac25584096133c2ba4096216a33c598ba28e284db4ec55c1dc890ab1466c8ad09d276364d10db40c2248196aa088d8298812066383a8812d44ac6996217e47c8193a20e57c2baa59ee47cab4d525))
(k 8 15 0xad1762ed5716614c770648814ed170bf2d24d46108122c1ee8b858916498448751625a85a52516909d344638bb4d43142048b93a908204b113524c8b0750ab2c4b547c0ce6485315a1928b88b0c934447cb508f205031172f65c4b39695044f55d0838f350557079aae8b8a892147cc509d34418e27447d233446495a42824abca7a2cc4ec81a6a45c4f4638f15c416e1a28fa4ab488596a0db31c5b86d96a1668b88b99227669a42508648610c708133c5884d4ad2dcd108b0ad2dc5f8bb11e16e5185598a15a3cc5b8bf274204cf1352c420e9d94328264a4a2d24f4ba84a8558c94956145cd90a103b951204aa86984e97e5883ca6a284b50ad0c72c25a8c95042744a8a10a12d4b093d13547cd108b17e0ad5045a98e2aa69863976918798ef13d34d170a11a217e33c71868a3e54535151216a091727d11))))))))))))
(br 92
(br 157
(br 105
(k 9 21 0x4788d843a5e484ef1460a74acf7021d4329c3dd4f1de87842ca705a9de2849322218a2bc9484bd2943c4f462877a5e4990b13728e9ea1e3bc9291120621e8d90b29c14e50d3d14327462a2e25e46c4bcaf38c8704f4870772562a29e926879250a89de918a3a1624a8b9d20aa8b556c1dc5aa6e14ea1853a56878e328c4f44a4a2a1e27a9182d5514b492892a2e7b93214621e28624c8f3dc599170498798e62252f0612228b87984c8409e68789592f42c8b9ee48418410227a5090a12443c8f1cc3290e5384bc958f745c9707b84c8b321c24c7b94e878539ca10e7198e10e11624cf727a11953c1ee49ad645d2b0f610a10e5384f26609e4786712b2664b9373cc10e498c711ea38538f72423a4bb3bca504ba5e45c2ecaf0ef0ef14e45d2f1469583389592248442cbb12b45cf71ca5588d8f3077062b2a1149a88d08b294a743c21e244670c22642947315e8b8a192f11729c9b92e2a210e8792321621e968a2a522162b242c7749490890a2e7b853834535116111554971544e89aa8a1350ee3687110d2340e24b8811262655511424c538973140ce4383d92e529de5889286284888f14e818ef1eea3846429d2124a45d03216418858a79663bc16658a2e22e7b9760871611434f4e90c52c45148d29c9a85396a18a4347b8b99d23b8ac8c528a1629a93311145c21cb52cd0f0f72421624bc4394e3bc274428af12662877853916a1842ca724225c438f720c18a4945a8a721c8f3cccf)
(br 103
(br 121
(k 8 15 0x15910223243498b2a16aba9251920a618424a24a3289e4581a44985989e5489d29c4944944f2142b65687b1125454310a2788f1665aa4209f2d4538c91330a7112928b513e908990cc2ec214a7894a4a4dcb30b34f419c1068193a1ce3990f13d22c3bc970b32ed4314d0b54bc5b446d194849e88c8c959446d2515b4d51f11f23616a8c853a4a4bc2753d3148709f059a96166b592f1254841169091b25e5395212122c9e96b2ec4f44893212e4bca585da7a6888894b46ca89652ea8c91f21a2ca929351510874648692f24a5949aab225223ea884b9129096a3582cc2352515a5d8a18b31594946491127424a8691f192b288695e314b109108b08b12247a6e24c4188590f50cf7)
(k 9 16 0xe62d4ef20e2b458c26e648adac627c4dc14c972fe0a63450f122a191685850c8b0e92742acf710f25c830af1ee47d330ef2365a89f11121c4c8c511a27aa28a5a6a13a588a5839a5e10e638e911b10e54902878214af324b310f0e923287a1a21a5a966b988723e4847b887a8653d1b20e4984c49088756c21d4f1250a709a906a39514848384990712e1163588794e9e883a5e0ad25c53962a183244b54720e4185595e16120ca759c50c544ad08b2c44f8214ad21c8f13d0b0a7a5150f11706b43d7f159222b389f29e324b340c1ac2654b24216a15e2a44bcb51ac4cc50ca7484ad0ad15e5888884fafe4386288395a2d68f90616223e498812b24449109f15e15e8888898e4840d621cc742c49c8589889f15a9091140c48421d4b1314bd1b58c47c1435945aa0627e8fa3220683835a3613140c20cb524a4cc8f8a1a3690827c9285b2741b44195e29c48962a39c60ab266838409210c22423dc25c41a9e1d246c909655748b2142ca2429e90a8b8b2840a7a0855948725e2c43dd953440ee748830933bc4f4114b145c22e459662524f55d12f0654b45450d09d214d105996241c49c434ef10f1674b5073a53351434447c872ce4cc3bc8f8389a22862cc8f91626247cad08b244b11030a191677a421de1168390b3a535085a8611e30e85a9e47c4851b28e11e1664191f45c1664e886a3e106968af14346ce711f10e3062ca819332e6b3858a1a838a1840906286a39ee9288194708f8b346c4e9191294b4a8a4259423e20d43166206358ef56420ea18ef26243424c4191e7b8a89311954b4ac88389989320eca883b12a68a89072b26856d2924952f2d4bb))
(br 99
(k 8 16 0x1ee4982783586508f34420468a0e7b97620c22c50d0b252314494459ee51847c8916a24249451a1648c7b87b94e7185385a91924a7196513714685a0624612928d81091946284688f141c7788d9292328f94634450862a222322aa88a7a1ca9784a51b3dce3166081222146a394e12f27c579c612d43d0b18a8193220e49472a0e49428c7b9a24449087b91f14e8b87ba1e5d8519070f724d1b028d2541c359170ad24a1eca742c13a3d9de27a59826e9aa8e14e2cd0b40cc907b8c9484468a113e0bb20c59a2e10e2cc7196a24611f1c6c093d18a3dc81264989ce18a24a8389314e10e7784d4b2a3e4a4a3a3606522c929ee22e2be23645ce716a8f90f10f13e1ee2f92f41c126458f73bc0d67790729cbb041cbb4944c8ac96a45c59a1613d10f3149309342c14e9e92f20e5d89e89928d030991612625d85da8e39425e5d96a29c2d49f38ca5)
(br 104
(k 8 16 0x15655a3649c9183da3e16a2c4524f715e4984b8f715e10647a2e21c4443dd1723e28c9f0988c92aa7b9350ef2c50f0b113e85827c929ee0f727d2f1462ac5147b962839762cc8185a88f8a72742b21ee8f93e2347789304993a9784b82294e3dd3d11b08f1193bd4524a27cb12ec4bc6142cd5526a878588ac92723607b25d6f2ec264a71268f8539ee519e617646c2d44e9461cc465331332a25d93e4fc8da3e29c2ec1dcef10e29d2f0a30ef2ad270a30a312e8f828c9f10e24a58843a5a5d848c48cb12ed4341c2b24d48708524c1b4b108748c5595e1312c44c89f3dce3)
(k 9 19 0x214162578494af29c4e8a33cc558f70ef23e42c8183bd1b0a5434f70f314f3dd0f07795e47c3a50f11f21a7b87b93eb5815e23ce912e14a5892125e7783593e99826a468484f32744508113d13d484f73941de3d8891211844bc671ee5294e0aa4f4428ac896a42584f70ef20e5a4908832951712f0a747d252ec2365791f13a2422cd2510345c5248f9192ce13e5990710709d11a5892110716647c48ab25244fa4a2de4cca49812a2a78338408a50e222885157485172ec494494a884088a3d82ec9088a2449289595e7984dd3509d515030228da2b4a309d097206518604a89211b4bb3941e64e81dc612eca508d2cca739c2ac1265587b5ac21d4f14e2568b9330870f312e77a1a3cc3bd2f0f347c43843a1e6484bcf325649c3bd0f27c1ccab10f45c50d0b0ab41c8188692b14209f49443ac212b435511812b208f48c7795f584a89562ba27c5748da4a29a5a94f4c40655cd1f1de53ca190b22e909ee1de1de3a48b16a41c8b9265d87b8a31232ae5785588a1ee5281ac7baae2c45287b4cc25c3dd251842ec4fa9e13e2ac908811ee5a83944f9463dc9938c3a42046b10e0339265388f13a2bc5181c46b1464f9e62ac1c4b109d0b509f28c5449d10a799321de2bce30ef0873cc4783293e5296608710a5388f1321ec5885788f10a2a4830af25c3dc8193e2560734ac4190226e4ad0309f1caac85494a5585584acaf4945a89938c10a3244fa420ce2d481081264274a50974c45896627a3a4524435513dc10245c6710a4387110303d94aae88f94f256b6852a7a534535174842ac5288113e3dca10811250aa2845a897654418850ab53427ca54c4bb39cc5)))))
(br 147
(br 103
(k 9 18 0xaf0b116315e738839d25d84bcb31453a44da1e3dc16650cc905b8c62cc26cc958c3248b0e751c50c54cc90c9594495631535ac39c4656151c888b1a6a1ee599768d8635531352ec2fc1acf758c39c41cbb4ccab09ba1e15343c8310f27c444a291f1532049a97623e27a42858a5a444c90969110aba6e45a1e27a8f85d93e324b30850c93dd330274889161a45584596a3dc22c8394f22e5d90612d494a7886aca4d426d1118c29d3358d0b0a9a4a2d4888889212621ac46c8c82d58347ca193311f5ec46c25c8b52c6751c15ea390b1474448311908b444ac8b5102488888a38989024449102ca0e47c859060f60d626a9798e2d426caf15656ac67184185b0629624588f9765a8bb21e16aa384515a08a4e8929221624842ed250914c413aac906be841c92afa428909451634948d0e44841ac8307b0832c451c8f8a394e3589e9562c6214b30e45fad62f248427a3585a4b10f156490a3eb1853ca49471471ed1f20e4f8908b128e5687183d94e51c2a4ad0711065fa6217e16348422cb147c9897620e1061071c48b08319c2c429d3d1ed1f43c27419c878994f4b34d41252a448a7a1164389796a08b1ac56a422c450c20cb106b23c41c4790e16a2c4b32ec22c558a392e279022324c45f421d652d429c5fa6a888216a788959c8f85651f2342745d94550c58422aca23e4288fa6a2cc2c4c53250305a9663bc23e40d2514e24a458889034d41ec2248b15e2744783d90a5aa4226e1114dc9e9661662968d9c616a778818852222d49b91e1111a4444851ce2222ed031034954308b2162069a9251032169e85aa3246c564689212ed1f016c41a8e7898a4385490f0a94644841669ead642d0322214b15720647c8c90e2648b0488f62a8a58ce5a84bcb546c5949e9632365d8d60aca4a1662b29293a8184e9ce2bc1b4c522258840842d492144949892139c53caf3dcf3)
(br 99
(k 7 11 0xa347ce70419ce62828ce74a4495470b31ce908839d221cbb0e743c264688a718a51a46053a523152315a2ecef0968c648c27c4c850a4a51a1611ea390e31439d3d13209f57c27c9947c43c5389909b27c49459992858294a71320a32650f08714e294bb1a214e4d4c960c1d2a393d04f98a4d82fd5b24251c9e9762b685a2e818294494872b421c9296e23e23e418591112fc51932116264438b73944bc739232ece3)
(br 95
(k 8 14 0x1562647714a52ca29494b5832c68585586492d42d532861474b48ba461111564a4a30a32865d9de25214916e5594714648cf70bb1ec8588746c117246a191112b2d4bb05e4b49312ed2512526c9489896a2651b0bb11b45cab39c57c50d172220bb45c51a7a2d44ca063062925145e53526412322cb11ce2dc52aba1329484455d2ac2529784449942c559231312dca711f0c639c4c48585da3e5588583c53547c46d4306556412e7894a0ee5b90e928528e72d4e3)
(k 9 17 0xb305892e798890459e64e96e266494a30f312e24a5194e0b72427b95613a2c45395e40c21c8f89e82bd1922eb09ee12d3dc92822cf7294b126a23e12550c579e64d5212225d89a87b9662c23a4514b12421d29a8852ecef05da4a0b488a2d230a4a588565252ba4d4a6a4244415956c418f727a214908872ed1739c23e4188d94625659923057a56156918a193e23e5297612f11f15e839112aca387b12f14725e9289295e53c284889325b9c643c1613dc5196e1425d827cbb524ab855a3e1c65991142c2c40f65192f162538518b127c2625985d95947cf723e2c48892f29c3dc8f0bb43c4449f21c2ccaf11910e24a579c60589125787b90a0d60d647cf114206b52d112742328f933132444464a728cb73cc25e1629e89915621eaf89ea2e598970f313e5d87995e818438af14e0b12bcf30579e645cab0f314748c9f0888af3cc42846c97324b315325e1467989993e27a485172ecef0b724a27c1563094245c5a89902d5593dc9793d1d2408264a113117d4653322ec88978b294d2d5110579424388b8999560e2224af061264b112529a16a408a6a2e1c640c21cbb1143dc4e8a92952139cc50b710b24625648d654b4324b311b216a485ba3e08548caf08716e0b747cf708c96e5389791a1765884649293547c8893e14613527cbb2ac2d45184f93a13547cbb09d2c447c2dc853dcb33cc2663cc9f11a1765889910e26a91826a2d4bb56c9e8f3246559de24a2644bc4696e23e16ea38b121616ec19235945948592325e246469561062d25692b0ab2ed3511b23e4644d5113cc54c4182bd1922210e8fa8e10e9785b9e616e858ab1352d54d38cd1))))
(br 167
(br 95
(br 154
(k 7 10 0x3d8b71762464ac9943c24c69856d1f2ec24c5d819c7b29ca5a1e798888f32467387991f38c43c1a50f3cd1f0f34444989713f38c2644bc9334d0b0534f48fa5e23e2ed230e327c20c4b84f89918c4bc8742c2ed5f0a892121ce713112150c50d250c92b62b430eb19768f8bf96342ccf12515714e8f89ea4644452485a5614e14e488a510624d313cd03)
(k 9 18 0x13e1844487b2d44444389112927c6508b2dc1b4489623242bcb10c23d88916a2dc2dc58aea3244945893e2a87188711b22e40c275592c439c818f332438c6909d2dce512d0b14949e92926424a4a49d03693d274ae8ac9292627296215a564710650d24a459cad6142529295213a5a89493d2224c88a06d2c5550b1024d292c4a489490b6049d0e22a4988f151458c2624e847ac22c485a4a262868aea420d11621625d88591f27442d2f28e92949262ac8688344a4a4a2a9210ca9e8588b0a629481dc40d251254f4948979494358910f12946c8591721a4988b9cea28af9174448d0711e22a24b8988515812d23096109d162ac89949412ea8a221a6495290798e613a8184f12913a2d86704393a224f108913a308e50831031cc499a60ce1ec4c98e2161ec9729c0eea88a8a5212623d311253c49084ea225a84b89d0731544a4c08c215b40c8d87b9a64a485a42176b08f12228b94a2560b1184a8879895a066893a0da948f10b11c43c4a9040cb10e24e96111709d2dc47d473c44885847106121c27c309061a86049196251c362589221a638c8596e19eb088b9033c46d4943cc38c79a3640c11627447c6d2c4348b08c2245173944b45650324625a3c448961292515170f14f427aa593f26e24c9191b256544a2a160731511849d11f25c45cbb152948ca11f40ca48a8a362a2948ac92942c2064c88f8d28c96a21614328e08739d2b27438d1f1033cc6504ca062d440c730f64885451f1c51104e84ea7a0e25d8b54443092525208f9e64a4858c228e25c715441cc0922286124a3888b9125889b892a3e4b4f129565))
(br 116
(k 8 13 0x4991b3bc9592315f42c5b90309292318c2949290e53440d1739c2561668d92621e0812ed230b34cc2ec8ba06738bb39c8188723627c5895e15f2ec739ee1ee5b98a0b9a0e868f70bb09b09b41d650f751c5989291a8d81dc122a49364e8a916628655c46d492665d839a3e8599e1ce1de6282424fa0e43c408872ec594508c909b33c33cbb46c24a5d84fa3e3149e89940cc708b06729c24c3190a1ec3943195f23c2064092114243877a461de8d852a1ea888114212224d2922e48c6129c728611295943bcc520448d25604990a723446c8389789914e4984b51b24aa3825a8790e3bd2310721e858565b1252206c0a2e588508b2a1620e9685093325a8783b91725a5952b15e5b84bc929212ec176a4a161028d89692124aa391733cd3)
(br 123
(k 9 16 0x2dd4d25e16e4390b2cc20c509362bc0b75352b39c45c7397610e1ce5990a2042751f09b284b715210e578578732c42a44594a1020ce22c16c87294bb3cc15e10a799171172564b96612e2367988b0f34acb709d12e858978932164f424c8ba5625e799766488d8b738c24c23e7987992645c4bd0b0c94acbb09329c2365d95e26447c25659a362bcb70b713221c929c6688a684a49914d129264b712521caf859a2e8d98e2422922868d8a19064d826c54c8f0934c51b083126a19761761921925da36598569471922cd330a4a1621694823d371762bc4989b0a915e52d334642525992509b4dc2144991e8d9e667843c498f321a1261265ba169484a45f5255144a55d2aa8b85ba4229a17643d291e61264c8948a12428b84996e252464cf5cc50c8393f21645c9e8b0879a3229a9584652b28a4fd1721421a24d2b0b5a56a88a197623c2ba499e6948528c0a525149e90d28565049aa6133256315193cc4952f12b1e625e24c8745c0814a4928932964ca1628e10a4991a2b2232a389322e2524099ea484ad650c751c9789592624a588a391715343c9594a10f2648b921162a68a388ba9a594cf4b4d3)
(br 67
(k 9 18 0x1665385d93d45c47c50cbb1514f447d35161494f312541c3cc2bc73976818338af11f25c484889762464d823e8d96e14952c9ea1e27c45c8795e15e7385392514348c9491b25e5d9e60b746ce3046cf309d43cb70b725c4bcbb42c2865d89191624c38c9b2168398a12931418a5b8b513d2bcf3136116719de0af41c43c43d4525e40cbb0f308b43cb30af2dc779a218a23e444bb050a7a28620c4d89e96623cbb11f08b8ce5d88fa3649846c3247b47c294bb225030b33bc4bc22d3d246534a292d26a4a49092518340ce331c58c25d0b034a3e5d92f2321c651c38cad1763251b11b166778979ce17614b22d0b14b26e8d88d95e23e465113cc50c71885a9611646caf41c176a188f1474848389ea5e222858858f319292851d434644b49294346c4b4c88a49692b2928408730811a42ec612d425a9a8bb16a28eb2893165564798ca14927a689471e25449090a8fa066788d85f551464b193f0a716a45d21058a4a534a28af0b11631e652c18453a1e42c42c58a2e50a5248414294895a42498aca32c08614a2a5227a4989e91b51c2b6be94d46433d2512556442c87a6aa485bca727a46442ca38a385f2944a4930e548d07085a2e3cc95a7e1264788393f2565782c842aaa107274a110723c7196e31c12e8591b33d65026d0717691852a3233c97ac6b3a5e57c9a90f10f48c6384599ea18a38a9a1ead94b25625251ca994d25e8d841d67252554b292b1662969ea2e0a72949594d26a7785291b24a4ace34b414e2865895f41c4ac8d95e21e798c711b0b54849299e12623c12683a8610a538878e3284598c729414a5d89314327446c4c94e13d26ca1aca42d1740cd3)
(k 9 17 0x1c642cc511740c778628e30c539cf30810c50672d439cf324c12645ce714e528af9512344f8e32ec2ec2cc819e668860c8b8af89947d0313d2cc46ce32526385b84d91b51c859171034ac25cbb098a9214e5784991e799a61362cc40cd311b07b34cbb10742c5b82dd4d0c716e949c623645c6992b3bc0f65d8c72962cc534e339c39c5990b2066485983d9ce0bb4f4718818e745c46d2931c1ec639a608934c534e30a5314b710314d2ec4f4c73242ec10a5da9a4d420c929352344d423e9291a5684699267882908514728b312f2bcf312e1352bcef077a2e23e7393514d1e61e61c4e74cc3cd252ec306318f31352bc8ba060e310339ce50731c60e6838389ce0f677826ce740caf31443c27c4b85145523cbb0419c6579a22662fa8190b1574bc8b92925a20e2668f9592744b92122225a5785992d20e484bb40c2745d96342d3512110b45d8511b0e316624447c974d422c7195eba82068fa6ab284684d88b0bb25c5511f1762b447c971b430240c968af2fa5947b09b12e22c418da2d22d62069ab0211aacaae1c49d181081a622a96503510322d592452504d89f2bc27c711026299e1763141264bc7192b28424c979de0f68592e18a08b1b4399421dc2849929c24c24c24c970ee8baca09311a204a121e22c13a508ee5b8cf0628339428390d25624a8d8ef11b1de4bcf312145c4d50f2bc33c16e7294d1261763953541c87822cb712652a5a24615e57c798974bc1ca4b84ba8e28e57a2e22e1762fa1b44b494495650973144953533c1325387b43d0334cb1)))))
(br 152
(br 104
(k 8 19 0x10a498544cf2041024886d2ac42cb710d17621a5582151f2366791a1024f84f4a399e1c62169e8a98f340d1f04f8b74ac2d51f3bc26a67a1e11f38c33d031de13e8789e89d3cd5921a4689318e2dc11a5d93e34c2349715e1b45444f9020d3204b50699e627a6789e91a4282349f2752f1ac27a5b8910a70450c25b90a2741443cd3510213a4893e1023bc369565180aa8aa165512ec8d0c22d41de4f827c7722220c499e64e8488da5f8a682aa429267989104d0b510a4990209f514858a290a4948d08d0d31573cc3194d214578ad2dc1e68c85a88116e8d88d90a16a8585649d494cf3dc3dc23e2a9025149a89a89a8aa4949d047d552222a93505528e9289d234b1)
(br 83
(k 9 15 0x10b16348cab05d956222999472864a4918554854ace70b30ab2ec585290ab4f4ef0bb0bb0bb2ac528930e72a52f15229442a5e2dc2ed232b27b8a308b2c4579e609f246318bf92942c27d5f31c42c49888826d2f51c9b4bc91ac642c909263dcf30f714a079ac649ae62bd290f70a143c46cc090a21e8892d2dc3cc1633bd2f1ac7488c90b25e7b87ba6e55836830a4a0922043088a20672819c4994262824c61294b134c27c27d5f15f2dc3089315613e11a5592221616e2346327418c559621ce0ee20c3d8c62aca502a48d194244588494b12340c53d1b43089e8611a42445b88327434c1a41ec6125c20c9d11a529e60728da188650e71a4294612922bc49a525f849824c9b15642846c852342224d90209140d0b09a8a93cc20c851352b440d4748425c698136698859354f54343c34c4b9e627e47c8788f9214d44f559087a7a23eb9a5e2f62d65a95b51d030ad0f33149a88511a11a90a363588d8a29a639c929351de47c859d20d22744d4489252345a97e2c4cf)
(br 153
(k 8 13 0x28a28a7b92116216e42c13674a52564a3a4a09713a7b8b09d21ee51485162308408f706927c4789d1225a87384d99e38c20447cab0ab39c28cb105d9565282884b8a319cb718429a718798a39ee43ccf07b9562acf70d62c49f0409664ac9311e738798e719e7782747312e204274af2dc530bb11f1ee40cab0693bc718418f721e6796a628888cf0cf28e14a8c95f3dc33c25cf316e4453f0e32bc10a5b8931362bc478a299e878528cf15e524ef0ab2d4d3)
(k 9 18 0x10f16e0f32bc5b88d8bb16e51c4f923256778518d318329679a1e6285b843cef28c28c9f1d26387788fa1610323e26c6b52c23e358a3a069e84d4f313e3152112d0e30ee4f53514511440c5798a5899e10328a5590b0ef23647d5f09315e47d2904511a0aa16e4e8710672453533c40c48c85877a569aaea08d48c9487190b22223e8184e86996e87a6a3285b8b155438c819ca5f848c698cf051a3e79a3212312347c56457d2329623e9b94319e7988f9268c9ee19e4fd110ef0f716e63877956176678e311f05492e24ccf09319e3bcb73cd1b0f706b1623dc9187b9268d8bf09f15b3dca31232eca18d305b8cf314314bb14626e699e68785f827c9733c33d5726e19ea992340d5d05f8859764f8959de1ec0692743dca531c10627c71903274bf18c24c40851abe314e708314a08127ce30bf34c1a4428811c62fce74a44bc9590f1de0e331d0b063a364ace71a6a682367387790a629030b1a3e48ce321610a18a12e27c8f8ad11ebb9292c64089114a7b9560d22440a910327c7b12e978ad13c204a38ad13a23d211031c642c484810931027b90a1372ec4994713e40d19204204770811941471148f8695cc8503d8ee46430922206b088d8b193e7184d4911024a4ad1ac26a4e8912fccf2d43dc2467b9532be16348cab0ad33c698578a317f2fc4d8e30ad6342c4559ca26aaa9ce8d8a484d8bf4341cc869ce2369193715f2aa2aa5cc58aa68f82952f173564a393f14b48c4353723e7b9e61e617e97896885176678156a495926c2b2969232fc554a115a14ab09ee12d2fc5b8c751c2ec1dc5bac6176798c747d0b04093e3cc528d311f26e4bc9184dd1f13a26e859e65f89787185fa3e54d77135296ab94311f59c47d3f33c52cb192f31c33ce740d25))))
(br 162
(br 104
(k 8 13 0x919c64bc879170a399e38c558b746d0d25e3dc08abca3645c4bd3d137464f311b11b4bc2751904ea4a8b8235594f54913324622e32aca03cc993dcb311721e48cd31c61ee43c4f4ef2ec27a9791b149494cf04acf3594594e32dc850cf0bf1ee48d0d12b21a8384f46145c26647a3213d4ac3bd2310d13d2563bd193dc4352f21419e3dc9992f4344352322e2929e91a28e25650c59a324bc46523194930d3107232328e30610459561165885893a368992ca10f264778cf1c62ec3dcc921595032a3610a959175341762acef1c62564e90d050d2321c5f8b141d354b41628380e64e9621629688733c33c9693725648d0f14b31c2346788caa25f84fc6790e2fc58aca1c69784c8b119e26e16b5851707343c2745d8ab48d950990bb23226e9188a4ad650c718945c4bc9592343c8d4f503)
(br 120
(k 7 14 0x9b0cf2ec5592b12522e698b710d3bc71846808a4c99e0ce7785096e6990f08b9421341b45508a29419e8192b1264692e0aa33c912c44348791731c294718ef1e604bca74f49aa1e4b49291733c40c858a492d1195951734c6b12b464719252562dc29c4597624a67a0e3cc778458cf43c29c95a1625651c3bcc518e8b90e2ca16222822a8e25a5b82292621e4ac698e321614e96892a06112184b2a2e12e4c94a0a54344ad0f4d4bf)
(br 192
(k 9 17 0x1e638c236638d321638ca113733c26439496a2e18a31d252564cc9490208134c468991ce2746492221a4d446c869ce1764952d03993a8190f09699e25a45cbb256648e509731420e3bc8794233c81829d0f10f33d2d34cb106110d24621640d370914b495848a2e4a48b09109d2942a445067234a70910c24c8228a391a29525097038c7346c8189927438c8191643c49494887a8648c95894a2e5d84b46d11a11a4c9a65897e19e19e6984e86790aca94d08d8d343c91943091a1e21e43cd3264528a494e8d9430bf13295833d0f1a648d3341d2913340c34d0b1331565348589693733d0d12921611b39d23206929d220e21695833c4c84cacabc89194e8d84ac4ca9a2950f04e99e99859c87a0e21e2d65fa560a124d49069a0e10aa4887a5640a521a60f35ad1b09f4ac33c4e8969a69989592d29d0d0a4a562b28696145c13a288b28850855440672eca519e2dc639121ca4c89d06510a488c2052912135590bb314429028c85b85645b8995f42048523c23cb10b11141424791a11e3cca502a8a13145889d1224f8448588a51844897e28e28642cbb1491027999e929ee0f333c91896a1e14748c48c5d9034d41572fc77a6a1034dd472be2be918f746ca710b4ac51c4dce3574294b2a2e14908956d1b2961d291883a2e176a188b8f71d227c3a4b397e95a5210b31c6988b8e728e3dd5f20608f34d0710b1c641c8193e0bb48c2450b14a51c9497e0f342ca399e928b788b8ac9229b88b8f718a9592d252122a8833c9118a4a5250448c55649192b24a4a48146487)
(br 168
(k 8 15 0x2564f49a89488d85da4683891a1a4f446c9190f46425c4f4bb0ab2fc1e63996e959260bb3dc878cf21409f1267b97e2dc87842cbb10a67a5a12d33c83a060bf1c68187326a45ad633d0312b0f433c5b8e62d6969a621438c9e8852444b44894910a7b834d0339443443ca3a324f49788d90f20e9497925c9909d0a496534c8510b25c2444f4a510e23442885887204bb09a92226a32a4d47b8c29185fa1a0974d448a361232149a8a54b4122818972c5790f3122122394264558cf34d031ee122b78798ab21e09d4d51b2320c29492e0c227a5288d2ec34c34c67a062064b84b8d33dc5d9020913dc42c8ca7a3a4855aca70214c94649483253d1d22cc718cf07392e5893a1928185984b99e4884e9ca0ef3a448c3cd0f4f443c4887489e67833ce72563cc7189f11e51c978499de41cb12ec2ac588cf34d33)
(k 9 15 0x4940d32953d1de8b92b13d11724ab490e10e4944f4bea2ea48438439ce948b4aea0a3a6e4cce713d34c7784d93d524216a4a5625694821d032928389189f25271a5e24a4a42f292aae594205491227b89e89590f26646c97045d694f49993a2661655a5172ec48c9ba1a103176b495708d2444f4a149426e8d90b12343c9989ea5e25e8682fce3046c7139cbb04e9ce798cf08d9ce7b81b4e7285255e408ba56308552661c49293a2564b8b28bb5a51908d926564949653dc9710b1c6508b291617e0da92a061229687396512b26440c8b10325692852a5a26642cc9166206206594c925a6793a8d8c28b92b25e1263888ba462b29988b8458aa12e22c451b45f44b46d4945a49492523418417e30a4a0c2459290614cca52edb105a5171432f224a4f5694bc2d29e91743d0302fc679475a5034642943684b49d11a4988b849a0eb282a92d1dc4b4910bf05953d5a51719e13a2463687114a928ac97943c54cb59172468ca0608d15424ab48ef1b4a16c4d32c4594b581e6998bb5944dd030bb96555c598d31425252b45c16e50c74a3616746c24ca49032fca71654cd350871de27a21e3bce929c40d1711709e92640c612fc1028b9472e67b8594f74cd231651650a94cc45d2b246a584090e2ca5f85952b19e12b595471a12ca99824cb29ee2fd2329a5d46146448c45c57c3dd23654a38e355c33d590c719e26e4f4ad8cf45c234bf40c2054949561)))))
(br 104
(k 8 14 0x3244cd1904521e325230b720622a7a325550aa9ee4348d19e4297502753326e2444cc4ccb72151906793a4644888108f992429554b41ee2dc4519e3253d59411aaa842c9eaaaca90d222464ba8aa0512244fa3e2a92221c418510e30a21c63bcab2252d22209f10e3dc390419222aa322224648508590d232a89025a826e8599e3cc34c79a1a10f41c43cef0b138c79a46166358bf0bb21c519e62bc639330710f687899a0e0f6778559c68fa6a0c9274154b126a1652154b1654f410ab28b10b123420c58ccf10315f4cc8b9763cc428798cf324a393a1885a88d0da05933c2893a214408818d30a19332ec8d0f71141b49d10258b0209f0cf2346493a40c578850ab19e38c7ba7a0da2148924525)
(br 83
(k 9 17 0x495030af22217628e698f71ce40c6348c31c4842c4d318c2ae2155f3dd0b064a462162468389689ea468784452350cd308f40c5f8598a18812ece70b31a67790e043a462dc630854bce30929ce3bc2ecd34cc34c5d885a0e47c818bf04788540ce71de2162cce30c91de919562464dc6488340c294b31032ec4852310b3dcc716e0f742cbf2661364f4325331032ac9184447b2425d9ce18a48cef0788ab2142229992319c1ca9ea6e27a5b89b93d554a4842cb70cea38444850cea19a68b83d8ef0a19de2b6879a621e4d8ab0a1a0e71843c6b10f22c17e4592f2b615e588ce091214ab11e2c60853c4871021069084e99218a588f68184f8b1a0625e47c5aa1e09e8d64190a27a4949a92225c64a166783dcad90b4bc4651f0698f748458858a3e928aba2224223297845d2115e92a8e11f17d46486a86a8858d4352410223c34c678bb50c50d1f464718a49de9988f8b2a920d3544998488810f72156b0a322c4387b0e72222862c462ad640c9b040a6640cb2ab68c9550d326640cb0a4a16a40c528d31ca55442a429b833c478af1de9988ba0642c2229ba1e10a314544e715d59481a4610a2942ec518f731440d5547c314588629e297840a4a9e89e82444b848aa25f878a7a2251f11f20417e1dd1f434205250d317e918858448bf47d214d4f3)
(br 69
(k 9 19 0x47c19e8f8e31de40d3521a23e8887b8488f347c3cd2112140d1911109d144408579e60bb484a511f1ee55a4619e21613a34a4213e21c910cf2052d08c8bfa6a2d4a199e818f328e5242c63dcf30f32ac31667a069ea3e0f30b533c21c40cf131419e34c813dc294b146462d354dc1e647cb2a6e868678bf44426a8f89ba0e9084dd0715127e2aeb2879a8e17e47d434643cd0d0e323e888638ef0bb23e879071ee40d3d48d5d083a7e43c8c87190f10d16685833d192ca38c8890b3cd3713722242c81a8626e9e82ed0721e40d350b195518e2fc5d9c62dc52c2fc85ac632458cbb21e6786784b8e320e9a921067a0e968679634f5030869ee16328c7b8914f4555211214d4f347c0ef47c8390b0c91ca7babe1c627a7b9560b14d50f0b721e2327b89f1351de579e691ad6062a8651cf70abac29b83b8af2442fd230cf40c274144bf09f0f618e408a51e64488398a8f87b87ba5a41c38c7ba3e3cc578919070b19c62ec79a3e819620e34dc8f943067a863dca38850e34b50b11f3cc1c619e4f8bb17e3cd1f20e81a4292843cb317e0a1a4a4f4cf11f1662fd2d42c4f4928cf0a3a169697610b31d07078a3e2c2928929620c950ca3a428189694710f16e9b82aa469621624e97e24a4f49b99e25a43c48a7e698484969a652cef09b98a0bb3dc4f8ef50c26c779a613734d3f3cd17)
(br 139
(k 9 15 0x4b8549022444f4484891a6468699112c427a649031031924cce71212ca40c5d99e2427990a2163cc42c33cbb1e64293a1622a481854a5a27a6384f4c74444b42c503024a7a889a607a584888699e20d33c49d27a10258a321121a62ed6d1193dc4ccc6ac269450c99b0a9094a0f72164cd211654b49b93d122102589ca25e3dd3324640c2bcd34644bc7116214d4cc699030711deaaa422463bc27c5da0613721cf344410a78a920a9222998738b11a69f95d4f4c508d0a5162102214c56041956513a0aa388a18a1a063dc50cf31a61a696869a6e1a63cd4748415446a7a073274388590468672c4550ca4889e94b5852513d15e3144442665d89b4849e85d9627386296e16e1768f8b0966176589ee1761762429998a48cef078823c9d484388154712c4f30ab1761e64ea461762428f84696242d032fc176818f70c542c40c48523274574859034f4c71191332bc81899a22524465650b1494062528930b72c4162888e22053d34c451a67b8b30cf4dc9184090e2fc9f92f0812468680e51924420442cc0aca2752d08f85d90eb284398a122978144870d31949d07b2fd1108116114733c890bf27452a4a10a19e1ee5d9551ca34c891e6081112818729ce3cc2bcbf1ec1a639c7b1e61649d484b5)
(k 9 16 0x39c2ad2305ba42699490ab4f434d2d05b8e33dc5d87b9a61c62dc27ce72864dcf30e71c634d071de8c879a061ee8587788c9e65350f07398a8883245989d464839032162142faa19372329092d0799eeb290f26a6780c48d081a160af4dc738f76c4838da0b306d2c4cf18a40850c205370b151d0b09d3cc2c5230cf40c21462a0ec08678abac22c27b867a0639c2c5071c433c558559333dc698a38a59474b4a1a1615e214f312f19e57c4cd070c94dd034843dc1441ee34c31234124870698da1247b8e25885595210331c810418810d3234b1040a861027998a4cd810f706d1a6588e310714757c40cf323e0e6858859ee1624393a10e2ac3898a9088a16211a0ee858e30b140c1e64f93a194bf0e71c683922928868a191f065294428694842fc19463885294f108509d29511047cbf3cc31c43a0638c2950f1ec29434c8918a4081461cc3d93a09d1e63d8d29089086918a1c617e7993a78817e7993a3bd110e3085865314c71333bc40cf32049f10322217e79888a6638c2fd5139c2667388f8e7222798d304093e10a19c4b91f3dc464af38c18a7991f3bcab04988587383d9e65d8931ee0f67193e5f8478af2ac409222161762441ad0f19c26e1ccbf47c9284dc5f464912420d24383b8ca3d83d86725a244a90bf034a427981547b20c878929222a233912112122494888a21648f069034a5a4946b0af4847b81c90e4284949a8d611238d2f0338d64cd19035aa28f835a420e31123d88f92f10e33858d0321610327cf33142ac8513c8133cb5))))))))))
(br 87
(br 147
(br 82
(k 8 19 0x819c645886850a364649094e20e25e8d8ab3643cc55a2e1214ec1a4ab08f3cc2c48712b14f1de798bb2060e259a2e13339c838e350439c5da362e88f20e166778439c62ac25246c478e3174f30890f25185d8ef1e63d9160bb3bc1a4508b10f27990329cc511703486b0f24593312b45c838e3314b709e9213bc4f4b30a097639c2ecb149418a2ad2313d146738559761de2327ba360ab5acf32064583bc8b36c3bc434db0ef2cc36c59a3624a53c4e9e60673cc8f26e2368194e6489916a1de1ee9288d9ce27a919031b610e71838d410e34a44a440c7513a2364ad473c48f8598959567b81d54113a889321de36c25e439c60d68194e2364ac6d8358631ce7186da065a97e14651c20e264a348c538539b615651c628a340c40c6c91f10329c8d9660f229e5048b1571395045686d8ea4c8a086d9421163c96a28e36ca738cc7)
(br 152
(k 9 20 0x868b73dc4d9231761ec2c4254b73cc4f8b321e40c77820cb113e2ace7314434729b609d2cc2cd3729e43455855a3e20c25ce333c166678e30cf46c40c9f05fa6a558b711b266266819b60ab38c998b71030ea6288199e11a6d82fd8d0ab16236d6346c45153206564a78aca3e79a4a08d11b2064a43d8db12538cb1039d6b2c4ab2fc5b82ac9b87993624a719620f65999e17617e7195a2846382e8a11561035641c4cf1561ec7984ac7127c1ecbf2c41ec4f8d208896240d5912a3a8b73148b06308d1031c65f89294220638cb107531cdb18a1c61e68d825c7b1061ac8da0603daf67996b26626d0f0f30e340cdb33ca71290e31ee5b89f0998912cc2448da061226d822c8d8db1d4e333c5587390311b33c77833c790918ea9c8679064ac489c636cb107390309112a6d87b2525897e5a826e819191d40ea3392a0910ad26c338971d41d48b10321426c36cb595709519c4d51b1d47933c5645e53548c2468786da562567b8c727c2be38cf70e3534254cf21e1166d96e1031de4a89108f2363bc752acd1)
(br 172
(k 9 18 0x584818c539c64962484a99762cc2dc55cb11572ace34943dc77a461de27a4944d98a38c8f9e617e2ccdb081a0e1de40d172223c479ad6092962818928f13cc55ce31b6a7841c81a4a0779e648d173143bc9550424a64832458941222478ab31471a6610d3bc838738a988fac6558ad99e19e28262a76718778e32cc1de2755336c324678b11ce2ec33ce31b681828e6491e38c51cc523e7985885b8ef13b2827183b93a1c61c68395620e3bc9f3143bcdb11f26e2cc838a39c62accf04e91f3cc818478e92ec599371b61e655992998a609533c1222e9120ba5986796e034a7a4a97e1b61b619e0e2a79c62465fa1a14f38c9d8f347c434e912323cb10412ad2113e2dc38c1042a95638911038c8533cf106789f174a90751e4206a983dd2327a558678ab03f51ce309f3cc3cd3b2c43c45047127623279838a06444693143bc7198e1061b6a98a30ef1ee918b315315353cf313740cc922c2224e83c9210a93c42749133c3c46d8bb0cf4848891a1e6628224c71211213cc6d93a434c91031e61e26d891a1a21a7188f2c4a70215211e61e6246232719031d4b113e628628d218a3c87183c9e65b8911232fc31cdb09d1e20913cc5189d93a31d1f0912cc5590d26e0448ea8c89115624a0d68c962434e333cb50167595070439462ed1f40c4d90d0752cc8b85d8f121a4dc4da1e678a3a460e2146918a992323c8f9de1232ec868b33dc40c5d8ab1de9987893710f59c8c84e8a39e24dd030f7434599b608fa8e08351c8710723e9c99e48c5d88c841c6b23e6788693b48c2742a89521cb108303390d10d4947512323c2753508f254bb0839224344d49524a9c8b52ac1624f49516a224b738cd1)
(br 72
(k 8 18 0x1c61654949e8869b61b69a86da2222c2754114c5391709794e4f4868eabc9391569a88b25a4649c9496c45d41e65391f4d472873a668887b90a27a395170459ce1655e4b149441c9b8db1562748d88b504c91322d446c2367b8b1051a36479ce1de08b46cf72ac1ce4592314e1568b97615695903111075156919c61321c6738ab21c48c9e8559c610d51c719491664c825a3a9c65a9b65f8558569c62743a88d84d9e62366d82c9111667194e1668b8798db0b993746c4446d93a3c4b320e12e20ce30892acb511f0a713641c8d8db3c44f4b311b4dc5e46d91123e2cce305f1c65582cd1b3a48b33c27c27cbb2463bc46d0311b38c0ea4e8e307540c1d50d2366d89a82fc71146778439c62366d9560aa19e3dc3dd1717e3a82ac338ea9a819c7536c594853243c436c19ce31032fc75264d1)
(br 182
(k 9 18 0x43436ca391153c4e851ca71ee6496b06d94e20e9e8e331ca087b8818f329d1707b97e282718db13d2c49904496221a5889d4b48d9492c25392128214e8b84452d2824599e292504192a0a320c745d3d1b6688264504712b4099274790992fc132679b60bf264d944451c1e51929a1165d85da5222e9c8a38959374e5112c431c8b94211920e71871a0627a638bf08c9767b88891913a6d90d344344344a71425e44454f28264aca10d22c3c436d371c62ac45d0d08b154cf07ba461563587886b36c174e30db17610e719421c6479a222e2ac2ad2328e222156719621622648b9ce36cbf055838d412224c97e27c2648891711620ccf1a49504e53b47c83883a9e246868a7a222d69e84fa920a127a6492906d13d1d488879a521e4b129c2464ec22d035ac38c88a9e908839231924454109b13b2cc2ac4f8b10b33dd2b0b5a7a29cf3055a7a8185855b28e27aa790d28291a2e628272a79622b450883923484254449520cf1b6a08b12464c839c6d91629e818459e613225a589c6132a0a220e333c2221569c9625045689922c9088a21e272888b12422420ea889c65384f4bb20617e55855a5631d173942cc0ea818ba2d62d695a3611b39c7784599e23e46ca3256a389595611f1ce4654738c33c7888fa72484f30c72422425f8d11622b69ca4612909c97e719e210d4e4b10449e22c4cf0bf252284b08f20f24e44e50d34440d2136cb5)
(br 202
(k 9 18 0x6484e8c54944944a9b21e44ac23d252c44f421a64ac29982224845898aa693527a50419cb713d3643144e91111f2c4cf09baf246448561119504c91571572c29d82fd6116225eb4ab610d322b49792425855315b1075853d0590e219e64a82928a62f2282788a0ac212b19e36c728f32252122209f1d46d94211924219e888db5345f867a5a5896a13755c48c8ba7a25626ab096925213516e3c51f25296aa619e2d4648c522e22e9e8e353422eb48589354b4192588f15341232ac71192285610b10b54d471a220753145b8b11429eab60893245d8cf0c915a38844a5215a71a8245811c950c92ae256a9895a7e92855c58ce35a45a57504aa3e56d5315b2a6bca6a16156c5b8db16155d3d09d10333c2f24a856aea71871ad220e6c86c9eea09a21694b49e89a8629161168b92308b3246d90f4f4710c929c5a8314a1434284718f30b73dc6d87ba1a92ac229a8c82fc9a8b519e2dc55cdb5843dc74a9a9484cd5708bacea689a8b3a9a47d3f44454c998aba7610754c8fa6a2529f8aba7a0a920e6784599245d4d4841c627c6790636c5852b0cf43c3144851f3ccf106b0890d613a548bf19216e36d674940f73245323c16e324888bf14c8d98a27a3bc92a2e11e2a41527b85497e6288d0a92548b1110949b61ec5952b2fc1acb716731c479321c62fc7b88c90733c958c52d44848386da3640ce950469)
(k 8 18 0x33ccf15611642855936628558ea254468ad0ab3245a88bace16a19eb38c726431ce911b18a0d6818358951b643d330c511b4948b22e192478558748bf0e933c46cc54942a43ccc522c32441cc548c2a4458549928c8918479928b8274bf09b33c4a8919ca4ca823887785598e38c27a629170c72d4b70b72ec2ecb09b613d584a4853ad26494211f2a420667826d6f32447ca911e31c36cbf0c92845309d45c19e718ab0c92846392922c33c584f310336c9486da6a53867840cc75e423e9aaea5848b84397e5aa421c621c36cc90db16a678818e32fc21cc50719424e49505f9326c8a490d09ca1a71a5e23e3252144415626ccf16e2fc7785f88199e6d8264bf19e28e418508cf4e4959c60e313d48cab13e2366785589f40cc513d08c92a4bcc53ccf1)))))))
(br 157
(br 152
(k 9 17 0x3948f8cb1ee1eeba846ccb1ca38c8f99e19643d550ef34c28c3d8a90ea17747c40ce72c440c799262ac46cf73141de39d231ee4dc97873a0612f38d2123e1e65243cd611231ee4dc7984e9b639c3cccf14c234ad0bb18e39c62aaa8da4a13d3bc7395746c9b877a1e3dc8188c92b39cc50ef282284c714136c43ca09960b31ca5486c88d9624a847cf32066299e07bac22b45993715547d1b20692854ce71661de39c878f72ec39d031b618a6386d8799ee6588f90333c31c5d8b319e49a9e458152468752ec628818d3159166798e31b61b22844888dac24a45450d13a5d94a0f22cc548e324c3cc1143b8f21ce34c6d0ef1d4b108d8b13dc798528b09e6879960930f61d4468c52063489d10a14a4e42948d1031264285293a314790db2845498e1b218a3c93d1dc36c670f611a2e86908d25c4a88d846cb343c869265484d47911a2a49d09d2444d41e41ed032742749524a13a348c51d421e4692506d88b4348d8ea21a38c8313724421a3a91b254b133ca70a51562069791f0c53bc0ea719032c42c50f0499c628cf70528a88e64e50f12338c5591b1471c6819a618e2cc558a314a73840c950e61d44589136c14a43cdb10f1ec3dcab32c3c41d478a1e1c68f8659ee2b62c25388c92f23671a0607743c8d90308338c27c458f2274274912c439c718484e340c7b91f1a4cf2d413a6984ba3e2ac2acef0ef21e6d89b8ef1ec2ad030db3dc38c46cdb11b3dc6392610329c46ce311151c36d371031269785689147c0ea659ee32a1d49e8aca6a8799e0e61b42aa27c554bb1064a9251744e823c40c8313e5a9950932aa2282ea4a2b69a8f22a61b68691b0779b63dd6f0db40c20648c8f38c752c4d1)
(br 82
(k 9 19 0x1dcb113a0ab214690f258420e2ad612e218a9e88d962162315031c44bc518db0d22c4f111b162315210b30559922a64345591b2ecef0e741c6385993740c48c4185d99218c498c73dc2a43dc2350d20c5993724665815646c869ee658930cb0cb20cc51ac8f92b0ee41c86820c770d61ee95907314434cb2ec1625d8c939c6383c4c50e72ec638cb2cc41c9ba062283c45d9de2324f4b310f4ac53ccb34d170479b61b610d142398833dcc910724c3248394611e28e7791f3cc81840c4192b39c7b8f311b3bc5198a2464348f91b14f1ee87883a8226e29e879b621e7983dc9eae64dc91a2e6586488f9e621e6390303c98a739661660869eea79411cc1222a50d49432c570f745c3dc5992b54c4a4224a08b343490911124272a089e9424856106b0571dc6584346320c3dd071172cd1b04345d3bc5991f20e40c3d8f33c41ec3b84190a5597645843c81a7a4a47187790f20e3641d49e9662741b6509ee1668f84e456aae34ca088f9ca7198e1dea893211923c5d89d0a38bb36d0d137236698599c610d0ec22e9e91e26e719960db31c4b5371c62d22e24b49b8b34951b10320e38d351252721b6324628ee2349aa1a2065bc9291f2e238d3d10f27a29e8d9074a446c3dd2522e20e9e88ba1a27a87ac25088b8c720610339c8f8cb1a63dc8ba6e18e34c658db1e6b085852513318a1dea8a9e2665451923e8d85b51f4a5210f30734a4b79370c540c32c79a360ce77825d1b0cb2665450d2064a4db13734c7196211b176648779a632c5850f26e40c28e6998e1264bce3444a70588a391b26653853a56698588f30d346c83a5226e1e2639c61c67b855a3e18e1c63b89b85098e538b336c47c879070e310d3dc77139394224a308bade22e1dd392c421c729421e68889732cb5)
(br 72
(k 9 20 0x27c38c4e96a11a538aa90d2c42c51708da6a47c47d0d1c659447d5520e0b10d52510a0e336c7513d0ef36c8b08f13e22c55a2e0870ea6d94e5d80d2448aa1e62cc778f7099b2a6d8ea1de1165bc21a9994e116a09170bb10d3cd251d445c8523c2141593ccef1b68687615148c8185bd0d36d370931490eaa49192ca299554cc11e3aa9e2aaa08850bb45c39c8c8798e7524a0a4a17623c9290322d1b02145307522cef2061166d9561352ec1463a94e5042ed2522e4e99209f2322ac6d9412222325a9c645c2ac2acdb1c68d86d88da1e45c8f0e31253dc5a9175bc13e0ea588a74cc1620ec53a0e38c1ecf74943dcdb1112d441c7b92516a55818d0721e36c7b8b522c1ee64a8228e234888ab1ee8ba1a0b1156246458b541c8d8589e636c26e588db16a4f50f3c4cb07513a2145a9321350f347c9290712526a74a3623e20646cb514e718838e323e5588185994e4dc7491f2741062a44a91610f47c658929c62ccb51327899e1c62ce47ccf11e26a1ecad07885d8aa9a8792743685592a0ab38c10e8f84f8cb41c41cef0773dc818db09f09f4dd0f08cace13f38d1f33d590869762cc6588f0cb20655a2e08c90a7189d24c7510f11b1172367888da3e08747ce333c86891842a6e2722ec6d8f70ea2150d0cb21e3bc6d865aca0e2718678ea7893e2e87183aa3e0ea0ea929352cc9902e9511549a82ec8f10f36c598cf20619e558931d40aa7b88f1464e885324d1)
(br 172
(br 104
(k 8 13 0x711664949f1760429b62a8ea21c214389350389b63a99e09f1c447ccf0f24a84e87107b12a3a95602d2748904347533c2882893a16636c3dc9f1c627433d031263c847c870f624c890b19125596a0f65541031e49d494156168cb11e2747515711f154853243024e5552ea0aa2242ea4a2aa0e687a6a1251cc40c3bd5323c47c4796a24ab787791f20e4dcab0929191d448c1d5115545a9c61682ec8b8e20952ec8f09297638d1f08f40c9d10f0b54e4b789713a1b41753512511624c4b89d1c44486584e50723e719170cb3dc698db0bb43c75434b1)
(k 9 18 0x584a915333c658464465212224f8e70e333ca998a11f242a999211f41c2aea9a3258825d072ac4649191f5bc3bc41c389c620ea0858a6e1333cc3150754c17632c20d2d18a588388a95042c4658c94e50d051cc3879af68696f2a64dcb147c41d030504c511a23d0715743433d0358440c3cc8191e9083144395212e55c6288691e34c7496220e4e81e69c9628f841cc940c4dd21115250ab0c909e9961dcab3dc778628478c512a778cb2ec13d20c83976738214c92cc18a63a060832c4658b334c1ee4cccb0cb2ec4cccf1ce1ce2ec638cb2cc2c42ccc9156778738bb19e8184ccef34c3745c1ce2ac9097636c504434b323e48447c869e21969b99e10d254418e909290f07341d0d1d26788f07521a45ccb0ef0f141cab1071b6a983c50f1b623c558a32069b9620cf156484950b1a1a58465a463891f2a64dc2ad212241e633c778e27887912510d48c8f93713f3c411216a4254848cef2a61ce818f10f132cb131415632c8931c5444dc8f8629de918f710d11e8782acbb11e26e65a2e40cc922c5bc314c71c62324e863a3e07910e2349d444435510c50cb43c1ccf71ce1a6918db12e18a8181de47a3245d6f0cf38c3cc6483cccf49425ce31a624a659350752540ea8c98a869625382244788c9663142256123e206288594844847193723243541028c558ea0ea4985122426e8191908947d211042823148f89093a434891a433c3bd5113a888348513a478823c47cf126e6584a9c60ea38c6d8954344e8399392063c89b89ba3e11f464e30f308b32c47ce30f24dc4e895434cf0892de54c40ce30448ea8688692a274d32c4b5))
(br 182
(br 52
(k 8 14 0x1b632467b02142b889312a1420f758490894855a3650916b589e92108b1b62e2649425d4b28ea3944a8c560425462ac2a784a8c53c41b64a4870a118a4f84f9e223e3a4ab0f10f136ccf0f124cb50314a15ac36c9d0952b43246288b53d1104bd0d1d23dcb51b21234348d9113142a43a99227433cad50414e67879a3625e5549e8950cf2d4e308699e4f4aa8e51111423a9b619e1de5a9a64c8648659561965d8629de1927381cccb1766786388399e818478c719e08f3bcbb24c3bc6596534d17)
(br 32
(k 9 17 0x162508589261322ce2468b90d10d344b11671a25688d9172844bc8b932638db1762c41ee399393244e4d112f1eea08498991a286aaa1a233c2cea09512424488f90d27a464345512c44f49095a0c929c31c991a250829ce319e81aea3a83a829d5512e588710f22a44c88a1562d65883c4868b31c65d9b62aa1c636c55942688c28ab32c344990a722e1c646c9909922e24c4e4a947c47c8d91722258844595282868d133c950a91260f32a44515610d3cc8d962152175411370a953ca099218e3a81b4499521514dc9496224246c9529c24c598d32aa40c434a09112de31c78a7226e90890a7a8b98a22e12e2a481a6e156a98589c61126386988c9c631c993940f736c79151151344cf0792841544986d863a72289121c63dc166a091f33c9906710655820e918b790d45d392c416219e4192a21c5d0db1191414b44344baa2b784ba42142464499230e336c224628a14847312140c38c4bc6da1a22e36d6f121585391d4b5)
(k 9 21 0x32c24cc52c41392c4c51c4598d90f226e2acc903a91223c2c5550893154f03c88a14454c9b84998a2e92a17632c554c92b40f324cc519e0ef224c90c52554103b25a18e4a48d92d5acca9420738ea1743dcdb2842843aac20f2a884e467aa226e818a2051485410679127888d865a3225a9088ca9a5549c9625a84e89e8b108d9624f4a111223c5990d089162aa8ba111254545556542d42d56f21a5547534448c3bc958a99ce2468f858a0e5d88398e20e6791b058a0e1067b996126324679661ce16667a062562cc3153d19633cd345c23c434589121a24e44e4891b2508ad0a3853ad6588710588a14b5551230cf0b13242922248448c2c555655170b147c8699e1c6918479a62726d871aaa444599322caa08ad9472de3dc9e92f1b6688ea16214e25aaa8ea1b2272554b11520ea5689d45c3504e838838a2e264148d12c4568ea229850a116216621a638678449922b44e85893225a5094e50440c8b11b20633c284cb1a68b8eaba820690849272b594108909c96245832489166478448cb2062cc2247707122c9f07113d2c46d13d0ee17640c659165086493a8b821c451921162e82c48b224369521421425894e62853832d171623a8a90cf18e4c86784ea2e31c710c70752ac8b3941d42e88f91922e1e65551b2c41741e48327c5586787193934c99068871877a423b8e52c41e42c4e327c41c778e32ac38c991ee9188b86792e40c206b38e94e42244e5511444648693934410e28c893c5470448f20f258843921162112338d11d4224438a207921c4b8ba1421744e451264db2d42d)))
(br 192
(br 32
(k 9 17 0xab1ce1e25045499e1de47c991a2072956839960678d138c870cf22e3a8678f610e468114a914214268867932558539922823248d87b39d6709ba0633d4724619e498c907b28431c9941c31c4ace347c698f304499229c508c739c5549b96121a47d0f28d2926a9a93947c53d2511f48c34d55079a4a6289a94d4344349590723e49846d4d11f55447cc51554351113523e21a54438d554445552d1552c64b5255d420ead8a995b47c9b8a988f9e24dc47ce353c41ca795722e2a29ba1a1a228c12a7797621a45cd35558310723e2e2928b2a5224a818aaa1a2068884a50719634c7191115543481a72b396219e0bb2a4c51920ad324751251034d49c8998e3504a6864a3e449294842568b92924a2528f8c726e38c48c9b9252c254c9486299e142246a098e838678c91a21a2a895509ba6a5882acc71962aa648d128462862a828d82988b24a2d4324b104498aa085048912a498509a2869ee24a1a22ca17632c54a4a508a7863a4aaa864853a6e59a360f72529ba1e162888778e71ee4a52b0d11922a519058a660a6509410a1494112588a12d424c509a2869b6152264214a102ea32554a68a0a72448508c9434b085089911a176928c5126948a682e98a234234c925290862aa21564949b92d25226424a8d9291b424d0d2c4e9)
(k 9 16 0x4489302cace2aa7ba462526d8b3a320a71d4928748cb2d431c728cb3dc4e49485d3143146592a21a4a42d487a5a40c4344aa36176929b6508a78e92564dc3251f1374d426a4e88f23e1b65086d95219e5a88b99692a4219221a554b09b219e324db09d485111170cb4844849313221a6784a8cf10e27c4cace17631c679b6788aa8e91b265962648db0b155c55d1111f1ee3d8589a6162554e914d2c2465210db0db2c42ecd91a609d4845899e28e62a4a24aa08a61252744a8d904a9035d432481a423dcc509d3a42ac5d8c518e266658659a6508aa91f103494839621b2139644b10950d27488a8b8448c712a18a748718c71463cca10e336c1072ac890b12224a89708936c2ac690b1284cb09b96226651c8191731443d291c669858844ace27434824c8947c868b30b10ba1a49533cb50db0c5284224a311f32432c638cf16a31409f224a1324a09ee19e1426284491f18a649294842ac4a8511e228cd90c93a432c3b83a91e1555449c9292240ba62839996324a112d252494e92c48b05d11f13538c8189507193e2e88f992b38878cf20638ca301749f0f65d8cb2a613e518868cb33cf701d4cf46c818959252467b896a1e6d851d351694b4ba89aaa224643c9292d22e1928d8969250734d537554b134455))
(br 52
(k 9 15 0x45d1159c314444a14bc494db050a4a90862a32b483dcb523216a9493d1ee838ef16a1929e9192229986488c9b633ca70b79291e65a8f71924cd210870bb19e29cdb1421de9085d8cf2427ba4a0c50ab236649de33c8188398e1de69a2eb087188d8cf1a6314918484a7325250ef14e8c8aa90321e38c4cc7188894eada7a14e3243dc539212ec2ec40cc549434d171322d52b0cf12f242798c70bb3dc71a3eb8827c38cab48c38c990d32d42d2629760e93bc6988398e1ee719261374447499e063aaa718818f759c8689e9de4acdb0f702ad1723254a7a40c6d8e924227a40c90a6e64a8218a11b31435952324315671d21523250d2d22824642a4504c522c2b4648cf11b20662a4a568a92ca9c98a628ad1252a56111a2c24a89d45c5a44f46295227ab08d911938c94ae21d22e2639323888513a7488d11b2065688fa2e13a4a8449610e92749496a26a548678cb08da8e8b8a92461966493559c1929289295a0c71d5751522548f4842746c823cc913a4689990a25431c3588f2643644a9412726289ca1a2d5110f720e34c628c90892523148b11f152c38778bb0ab3243dccb2062ca69a2e13a0cb45c4584a48b36c1d4c90a41164f8459b624264b62a786d8cb18e2ea5a4c918a5388886293e5a83a8f707538c5a9325086c84599624a6784793a28455c9789e9166286791f1213bc6396545c36c24c6d90e484b50679412246985a942254993c5a9)
(k 8 13 0x21e47c47ce304fade7788c8ef39c3bc71aae3dc3142ecb10a1325070e340c958ef23eb88c9324713c4588c5142b48568a118a24264ac21b60ef5bc4e992a08b4aaa92839cb30c93bc4bc648cf1625d85591b3dc33d030c909333c5584796220e8188a1534f49b9a68b847cbb166176a08891e6498a130a2c4c504298a254cf0ef26e3dc8f9920bb2b4588c918a9284acc51662c48187b97618a6788d9928b9161a633c242508490cf3c4751d21442c8249212061b633cf12aa19ea89122325c4b089a94d48447d11073544792d448c2243915615127d350778f727c7b0ea12d27c43d3521c2a29a9621552ec878979c62de4f9034445449a89a9662068890d33c41c3dcef0b333c8199211b3bc256a8a1e2ce7b90d0f712d2c55536cd1))))))))
(br 152
(br 104
(k 8 17 0x5d858aaa97aa21629f89b81628d8c65342c4754bc1394bc751628f82ee8f8ea559c62a609736c2e82549795325cad1762c51b33c2ac27a5b8719621b64f8ab23e959370d913a2c4a891f48c5d5330558c624c3d84a84b9622ecb712312b4cc544bb1220ea48ce336d1b3bc4bc28e5a9c625e14657c5d92a2b5532dc3a89a89733c24caf89112a0ee166a98cf25cdb46c15a6789f0972326da6e0970db54c5b8cf46c4fa66236236ba83aa561222363aa6a2150d06da364bd250a695f2dc4f87547c4dc46c5696e15346c4d4bb2725889f48cf702ed2318c2c47b85aa664f83dd1b1a61331a64a9765b89189f1d427a5c5550f765446d350aa9764f49988d8b33dd5f0599762b27b93d1554cc7536c56c28c59a6a34a9999e8781ed23071933494244b512a558a392627a4dc4dce326613aa38498b128e9f85459543cdb11b09503aa3ea3aea13a1d44589710f254b505a8ea4881d4b521447d2533d03)
(br 83
(k 9 17 0x3da4616228c9185d8f60f646a3618a0e324c1ec629ce32ca511a28420638cbf19658840c22c2b49338ca383c4914f4bf09d31c5081ec969425d9b63a825e7191b18e498528c719643c3bc24d0f11a698639ee17e28e63a06918234bf0e32c45a9ce1395c451d235c50327e4dc95933091ae2778639ee2e218e97a36071a464fcc710339c8d8ef1eec18868a88cb18e8d873a66af9b63186987b8b127a9186988d9c69785f862926234e711b1464f47290d36d2911b03d95224428e468a92fcdb03d9031224844e97e2cca513d3640ce508458f262858c5298a2a4788911b25e4908b324c43c5485f92b2b64cc49539434aa88f12b38c10358cbf2a28d88da425885089308509d1e4a511b252589470732c62145d89d14a879a623e23e58852858a52878db32cf313713325c2365989992d27a4d4cb097a364988d9468788789ca666988d89b39c1529791126a7185489d0e738c9491b10d2369782a4c526a879e626a0ee22c1d4f111b2f63d9e6236ad8879964cd1f0c510f14721e7894f2a4214ad2c21527181e4ad46c1111ec7907b36c9d0889c616a7889d2444bc58d1b11b1ccb140ccf)
(br 90
(k 8 17 0x43c24d1b0c53dc8f83983ba064e88d90f4a429431c31ce319634c8518e38c3dccb21438cd313a5b84a4e30d324c878719ce3983989513a6d8718c727c5bc8f99e25648c8fa720cf27473867a8e09311e4e9c619e99843c3a92648cc540c791e21c61c652843cdb0ab3dc3dc9b0572cc47824ca510d36c48cf72fc751a61a63dc2068d8571562067899e268254cf2063bc7b8d32749109d0949c64f89498a1ee274534c52dc27c750e31965294205d1cc2363384f88d8ba248ab1dc21e3b8a209241826c7b07b32c1ec8f0288ae05132ce311e3b8719064884194a08f0e6319420d317e1cc552742ac13c459ce2461ecbf0739c6818819961362fc124970e313a488a136c2a6418e323632c1ac9133c75077ade34c43c43d0d4e419e2787338c22c6da361a632c678e70e72fd031e4b1)
(br 69
(k 8 17 0x54c4dd2316351c55d2b0c54fc55ce70a31c64646d9233bc47c58c32c62aae8c93f0b748cf30a897e25c6d8628949de15339cbf55c3153f0c54dc38c126629e68f86296e31c39c25cf333d1b0bf12b51c51c7987999633d1f40c14647d1b1593cc9b8bf1962366d92b2068781964894a10a4f467852a5254826e548bf0bb2951b13f4acd9054a464fc2a455cf71262fd1b3154111b17e0752fce31b632d110bf46c152659034d47988890d23e3cc48d1b5d4b10931966c839cad1b66389491f18e52846ccb0ad2563ccf71265b8b192b20647c166aaa1e2a28d97626a46c2c49b92a678478cb08f2ec718cf18e7284f4f319e0a94849f1232dc40c48d3710354c869292365883c8484e32063cc710732549304a8ea4a4bf3154f0c703aaae7384ba3e3dc40c8fa6e2069f8638b71292ec6c89198a1522eccf14f2a60a948d552c42a42442a6738db554b10db2b4bf46d25)
(k 9 17 0x26ccf1422442848d891065942244750bb2c5551521ee4e83b89b16640c778e716e1b611a598931373dc588b710f1b62ae779760ab4ace76541628daaa21e4345586da366592a09313a3dc50b2a4281527ba3223279894842a6e8790313739ce50678ab1a4254254712b228c7b9b209333c5b8f21260f624ca38499ce3c8ab21439c8789f0e72ac7b94213611b39c799262461ee8d9560514648190f27ca90cf21a46c6987388f23e25ce3091a367785491b3dc39d032c4c50909e62667392f0468bb3dc799568d8e70cf27c58a6a1532c44f847c9d18aa784ba664dc73ab251c46c46c4188d91a6788fa5e19e7389b93e2e81527b88f2a68d8aba52206999b62dc13a7b86d9c62ae4dc698cb272588559b22366285fa3e918998999de28e7b891a5e25e2fd3f1394dc1567b8a996211e284a99b68da1a18a21420c9c94a18a388798a79475c44cd392c4315030e32664bd210f319e1ed1f0e71b616e3dc2dd550b139c830a91622dc2a4cf0830a923cc53cc1b62dca90692743a8d92b51b11525)))))
(br 82
(br 90
(k 7 12 0xb323624c46c434b107743cdb11b38c818a388f08f2c47b8449471628d88d9c61c68f8908b14a4cb08f092589214a44e8e30e32828d8948b11cc38ce50a71c6819a611e32c3ccb112b274738ef4441ec38d031161ee38cdb10346cc7)
(br 83
(k 8 15 0x738f311605d324db10d10a5d824cd338c21c164830931d43b8672fc1e60ea3186923c7199611e3941a44185d8ea2484490a07b2fc22cc509195a658819063c865863a0625a8d83d93a23647992908c748c9091b21a2069293911b11a94891881a7a31c6706723697836d47087a7a9188190f3cc40d2f4b4584968b4a5212b364a3a721e69e89ea4218e46d0345ca10cb1a61e61e6398799a61ec1dcdb5bc2566d92e0ba1262b8748c61cc32c8f40c25c8188f38c1e68b8a3a0638c142b8a1a365392c440c778958a8a367187797604e53745d030a3a064390f32c2562fd6f0bf4347191b3cd1103d84c8ee3483498e2441248d07b1060f32fcdb1c634c2464498e3a83d8349e66286392f214f1)
(k 9 16 0x6da364bc7388d8b111b1c4f714148421d1f0bb24618a658ac96125271a0e17623e588c540c1267182748723611b38c4ad0324c4ace711b1ecbf05f9262242365f90d2064e8b71ee6d8d912323247c8388792f1b6699030db2067185094146c40d1131c990272389261d43b87b05b0e2448489ee5f8d91692721768f93f043a3e8191916146d253cc1ec1ec599e60b32827b8ef4ac2cc49a3618e46d031472361e2959a62822c4c55052b08347c4f4b32743bc571412724bd0d11f1664ac419071de788a092125e8d847cf140cbb0bb0c72368383d8c52362ec63a061667b87b8b088f27a949e6658909292721961ed3d086ae23c9714e49c9628889e92356420d395c44e4b14a41c4f111b4841b2888f14b58509497620c7107b23c3493d3143a49d1b217632c478ac83cae2419629287491f13a23ce505899628e698f70d324c4f469894996434f30f34ac47c868592ed651143dc4e8599a62722cc889262dc6c8919031a6639328b8418e711b08f10e629c61c68184a8778e3314479e61590f345cc52dc0f26296621e47c8389b9ee46cc70c710d38cdb09193739c3cd2b0bb0869e6599ee2567785d8f346c8182a68791e3dc77847a366d8c732448c7b91f043a468392b11f40c18c4f8db38c43cf309e88d96247d0311e31c9490f1ee25279a2e6591609c89c9621c69eae20db40d593022445088d9594843cd6149533)))
(br 172
(k 9 17 0x2ec2ed1941c7b91123e43c3bc26e588ef0878f6838cf34d5311608388ba1e588cf34c9b0f71de13e54d0f22e5984cc97a324444dc0ea345832e2a9a1e6d843c27d3720e47d3332c41c0e541d2d067a8e9093f1214dd5b0cf4cc21d1f22271838d111de47c1c6978778e74cc38d3f5c413d4b56f2a283847c8727e4cc5453d43c4cc43c83933064d0f594aaa7a20e7289b9471de38d1118c32c38c878ef2c44f42350d0ef444db12627c7509aaae2229692127e0f14f496a1e47c8760c13556cef23e0b13bc539b6af89695712d34c8793f1968ba4627e48c29d331332d40bf1a6968f711f4fd532ae24611e5548fa5a23e9c83245d91e1924889d4956f2c28b81629685ba3e4cc5aaa68789c81168fa7a8893522e4b4979e2058a5e5bc8f9231534cc8f058aa6628ba8e528229c5a93a266b08b288fa5a4bcf10b13022de22e58a5a92a3225a4d49f92513917616ebd95b0b14945388795b51d1f0648b12724fd530c556d1711121e5bc9fa46869e61ce9b8c51e231d3d0c724c3449d1761e68f811d1f0c74f4cf11f25e718678e320e16a73a66073a7a4dcb113f31441ccf06d9ce1ce53a6622210e97865a6e7182753d45c3f07984e98e0cf2c4f147c48496af223eb2847cf154424a45cb10c734422ea993a5a4a8a7a25e30e8f9c6c48a8838c9113a22e4a99e48c54c7389d23e38cb105391e33c2c49d3cc3c42ed1f18e38c9f0d313e38c394e72fe16287a6e13a18a9b8c71374cc31d1f3242c44f4a7097a7a5d89ba6626e718cf36d7313f1174dc9792511f4840f66788795336c7189b0e332c9ba664b858847cbb3cc788e70bb08f8b518a3d9e22b64599e23e33ce30cf1c60f14f51f32c0e932c6296227c718e74dc2aa5952d0c54e41ed211966384f5231813a423d19155484db51d03)
(br 182
(br 90
(k 7 13 0xf11b616236c90a4625c8188b92b4e41ee40d4723e31432c4acdb13934c4e5032c428e6993e3b8959191e612f38d0312f46c4b44b50d272a384b8f14a57f1230f31c634c4dd4d28e7992b24646c71a52588798799e20e6699322561cc8d86892e40c9307393725e43d291ee38cdb54c25c25d19049a0e9c838d2d28223e9ca0672834c23e8191646c3dcf35ac2328190712f38c9311726e65881879a72a384bd472368681e2bca3259c4bd0d36ccf)
(br 114
(k 6 12 0x8c865a2e798db256b788bac222c439b622c959230ad86499681a2e34c67a6e0f30799768b845a0634c8f19e2422ec9d54c26e81888a3e19e8392338c2747193222e48cc7)
(k 9 19 0xa886d8c90959927b92247c71847d11097a224851b17145cb108d864a2e16296916071a722e9a2508445512b46c8a08bf886a7220645d2112c2e28694111f4e490891ade4dc639031dc142a69215a44bcb887ba8228e96aa60bb3bc4acd928e21a7989693926e4ac4c92f38c4bd1f2068886d9112a61268d891a8238d3d2a26042c468aa622e678658db2364ad6f13d26e888e628221a2848ba5a47c55d3d08b9129597625219e698e322254c9e92e26e11b544a9a5a5042b51113f2c647d3d0c732445c9588f3442c46893a8186d8a0896ade5d84ea56176a985d94146c48d370bb1a27187195325c26e5886793a5048b8d140c91594750b1117534a08538ad8a3a364449915b45c5dd2b12b2420995052d16f4fc4b450951222978a99231c69e8e62424aca388ba824f436d2f25c28e9696112f48454c63a7a1174f51128225668a063aaea61417e7392123e13d26e918534cb47c909621164989f04448b47c9c93724246ccf0479960ba5f8284b134c2fce711b33c2749f45c2469b92d12359c8d9a22564b491871a3e4c84384397e1ce6c9171a632c5449c90721a07522d2d0cb1a68b9212c44b41de58a222223a8933443647193e1412fc698e309c97e88932aa851ccf1320e31e6588db12614e67847cf310e458539a61a64c8ba14729a48c535172c44f9961162654112d25e6885386d96222e6588899e5042c48b0679111cc9912b344755d49512b12b14e87897879a5640c4bd1b15348455440d3d48c1b41d48b444b111f08b48c22d2b08b40cc908b2360a747c979e6678889210712a49f04f9072363cc1e47538c2fd0d0571a41121d4e31e6398c70b112a5392627a25627a444f30932ec819ce12b4e420d21079a7a48d292c448c9589b8ae32c4e44852323c4e89ca0664843877256196888f327c1ec6989b19646ccf45cc5)))
(br 192
(br 52
(k 9 15 0x25427447a2e1e68c8db12508f5d4aaa3612546cc54a4638aba4638c48d0d0db4dc62a2e4a46d9231c69591907b98a2fc38c38ca94346d8649d28d8822ce2367184e9768183a421e7496e698749963142dc32d171ce23631c4d932b387499225646c324cb1c64a446c79aa67b851d1b1c6236998869253dc48d030aa9120aa5d87b8bb4cd0f36ca11030648ea8d82d4698951d50d03a9760ea7b91e10e1423a9c60db2d424d1b0ae23c43415c7511e1ee428e53248907b8ea254d90d317e10e2fcbb1b616a74814cb52549d244314234568b513a5f85f9221224a85f85fa724d4d91350951ce9589aa3eba886886935274aa88f36d110cf18a16e0b734d1711a33c33c9959c2529b8ef0bb43c679b61e616a274db22e47c3d97e7882723a8aa5a8ea4a4ad2aa16a15a81a6a206a68e522440c8d0752540e341c9f0ea2d42525ba2e14e16e8b98e39c3dc949b650847c850893949a8479171d44d4baa6608a5399210a494a90b50b55343a8a690a22e728678bf4941ed3512512540cdb27521)
(br 72
(k 8 16 0x23c444e30cf3c44e91b12a1a65a81ce2e8cf10e2f2494512c4648928cf1ca4d48d05a8c649906394a726a0b138d2507199633d370a743443433d1b45c6d9961625d8bf1922aa8d864a1a4588f04694e4e8d11323684683388f0db32c47cf32c415c4789d3242b43a46733c36c748cb27c2d4991dc1e68d88f19e3c42ec571c625a2ca8c91121a6d90a058a4ad5858aa63244cc9291a34426a4584ea4a13a555170c93445508fa6a888648571962ec8507ba6e3c48689313a5a840c9d059a4a8d8599e2678f61ce12a678c911b20613e4a8cf45c2726991121a2063ccc911f2364448b93733c4782351f19e41c9b91732cb11260ef14223d2d0aa9768789336c25a434c91ce25a176869b6155325170db27446ce30b333c499ee2a648c47c958959e68687ba6e40c21a7989ba4640c6d85a15523c8684baea13292a361e636cf108f1e24e88d89ca1a444e32fc75)
(br 32
(k 9 18 0x8d1a22a45086284c9d22fc254b105906396a264890cb0ae196718bb09946c950e31324290e338224a90459122144696e32425a4a9250aaa2249462a360492350d1125882482491a21412b47cf10ec8708d12a1962364684a9e62245d08d14c33c850db21e11b254f32dc57058a36236448d92640ba4486790a3646288d31c770931a22d424c33c628ad22421c49952288c909316a2e839c5d2841144a46788921433cb51d24c85a854cb5224b10d905d17d4e433d3513926a8683cd1f444b107999e4c854cb115234433c9924c0ba43423e438ce5889310a26431459114951251424a44a44953926a58951067a4a448c90c72648d1cc18a5945110626a4684dd252c42a8c90b236468823e9490a3a4648d92b41964682e9b63246c8b12841d21b6508ad21458854c819372662e98a3244693505318a3243b88b1548904515a4c8f611a116be84684584ba1a28e8d89aa0628e8b96221c17446a4292845992152314568950b711644a821122345481689491a5085215225231c8895123411b0d5251ca5882c4a9142628c929c0e6588908c511b2c4639520c52a4e9125434451650aa97d254b290d2c4d11b426a67851d290b7a22a688795521a9c840d2319e9a996434739230cf2ec434d31921e650a5a1c640d370a6a5a2529c90d26e8b96222e0f66486795a2d439ca14843442aa47c71912909260b310339c991e628e4d445c9190d4dc3cd1f2c4264688c724c48c8189322e47c658f3324bf16307b19e39cbb12b2cc4b53314732c1cc464c92524d4869e60e63cc930931ce719ee1472463148911a15a648d113924a4449a83da46588678b11a24a839d2b0d1324324cb2842545a8891c64990e2ce594598d110d1354b4a10c725238ce512b12b21a87896a36236919212064455509925a3452536c75)
(k 9 17 0xa10a136c38d07044ab62851b2320b119e8f95b40c2243a8464891e66288d12a0ea1449d04aa3648cad9622321d2959921962ec3251f19e315030aa8952c42885911517016e7b83a8ba508274819426d8d9090942448508893a42849515325248c8f8a6a3623eaa9621b623e58a2229a6638cc71b62fc498cf1b21d44a819e4491145c4998a06d9034846391243488992075314314c912424c508e918a1e24484503a97e3dc74862a42648b223e0db11e4495a1b4468951443c49a95711e4dc38cab8da07722432ca14ac46c819d21c6554630aaa724dc4a4888f33144e5250954d47308d8f32064486d1ec6444b49baf2052aa88b98a3a96245821c7b8ea0670ee21e9c917242444950f611f13541d7908f2845e5031d4b10b20cf19c4845885889633c730b70d321c770730ce2a61dc678a216824ce30873cc638d319623240cdb09333c75224b505108892a089254b70ea1766484399eb38224b708d93a6789510e7b89a97e0cf1d446c679120ea2244a9193dc33ce311121a4e9b624a48c9b93325a25aa88a984aa6e275352c4d1))))
(br 72
(k 9 17 0x1ee36c3450312659467a9236c5fd7908516aa88595512e2aa94d092966555410ef17636c67a222a62ca8c8a692d2d4468778f30b136d110931b2a08234c94942d4928e933c3b46c18c45c9f07b13e24cf30f33240d4a88b10bb2148d1321b254429c2fc8b4d4154d11322c415446a4a2de3cc6d84b8f32fc4b4b297122e5d9391d4264588d32d42d1171e625e3dc2cc4d97e14e2fcdb1d426c5f82e9162a82ecb12544285996a0f746c8b87b97e43cd115d0d0530d149414c3394e036c97a66299414d41c443d353448b85952d17e2c412d170b148d250d10a64a97607b33c6985117e36c2c93207b33c6d8d317e5a93a02d4929e65f8444f311140c8d99639cb10f717648c21429cba8ea0b14951705d8ea458459ca798919966482c4f312339c990a734c2c451c8b09eaaa4bcb29762643cc8d94e26e2ca26672a321a2869ee6d91e2aa1b60ea23e4397e4585f8f329c36c45a9a17ea082e25d9629284349324636cb512334c4448f89f1e62226d99623621a5fc9f34421a5f83a9a24449911f13746c46d2533ce30919621624f50309f2464bce322e1a277829cb122e69823c2d51f2c4f31251a6468990871c64bc07751c439351d4f30d31e63d97e23240c4bd1b1de2224bc8692338c4f44e4bb43cdb055cf32c654d1f0b2a3e2ca9689ca4a4fc8c8b340c9b84e51f1c683858a2e25e47d1b33cf1)
(k 9 17 0x5a89c8a927a45d5505f9123dc594a94344fc9c84e50738c2a51b3142a424cc51122b4c90b2a1a15262ad22067485c45d0a93144484592a23419e9295a2c224a7493a0cf46cc912527a4a42fd0318e4c84bd7125a4f45c5292723a51704591713a2648f11759c2ed5509e9e638c55d230f746cc5092a3640ce9504712069e871a7e4ac9991b2c24b4949352720a71ee6d84b1ca5a88693225e45c8d92d272d894223636d332744689508f2665684a88a11b36c9a89a99217636c9d29c11c5395217536c55460ce526a4a5072844cc4951b14e8f8548549760ea6491612e1c69c8cf0e347cb516f27213a5da2e0a70a7325472661ce2e26d9c62ce67831ccf13a8f8718c70db33d3d40d2104a99e2066385f93d12a17e4e8799326c84e8f31b68684e96a26e2b49093d13a1b28685689d23c11e9990a11b3cd1f324196998639161ce22c4acdb22e5d89916a0c913a3a8cb16a5394213359c4cd3d25e12a6c84a9032725f98a8888b8cf02dcd345c67867932b38508b50cf2752112928e28e7197e0cf3cc26446cb719e314e34bc47c3ccc516e26441c8f9032463cce34f415253838cbf2745a8979761422064e90f16aa389e91b4a440ccf36cf1)))))))))
(br 82
(br 147
(br 99
(k 9 20 0x648979764ed1b21e51c2cc1d4879462ad230a321e1928d88d956438308a706114e2649da161762848b15627609d5046125a2164589c932518558504bb1b251a36838504a311b11b4948b8b51165d85d822c8b9766284f4c5141364b30d928d2339c2fc2764b543098a528d8c627a2ece72a643c4e4276a197628626d2909b43c2865fa8e91822c538c64dc5fa1612d1415950728cdb04bd3d17eb193921617eb192f4f4ad8a79b21d43250b0d92b44789ea7227d2528e0c927a2b4565392ac4fa3e2b61662ed431411662825d8a14f5170a3ac61111e4ad085a5a8789d2641568f85993717e859390909764496a22e4b442c2647b13e28e6d88c93d1428b8f24ec4b4ab12f46c2b21ed212f2264c8842a624e88f29d0313513127a4d58313127a42d4124a0c55048704c88b1d42ba3c83aac64b5830db4fd391411074e5290a10a394e4944e4b51d4a0a7606d87b2523c93b14725ca710e206a083d85b26456c858db22cad05096a4ec4384bc05e97ac646c610892d425cef0439124a4bf50436c918bf29c36c8b2ec36c296889322862641a48b5045f89892f22242ca709914e47d3b0479422642647727647cb5394e3)
(br 95
(k 8 16 0x28e434db1662821324b9c643c8b85d91e4c44c4ab13120c27c913dc2744c43887b2ecdb09d11e244e30ef3c4b18bb42c2ecef16645c8788f42c3d8830b346c2a4ab0bb48cf70bb38c770988b3a827b8e328d2d01eeb38a9ab64dd0b15322e50485a5643c5050710b38d2d16c2861068d8a09565dc979c656c4dc9284893238c505234f438c5582ed411463088f1250ad50495932858488859c62c49084c9e253836ce32d48ba0613d25214642ca384196e929c629c16e7196a8f82b4959c64e42564e8c509c94717648ce318428d0b5042465d90329c5a9174442ec21c2a42442067193d21cbb5040eaa093a282104a305d8a30e340d41242444ab1842ec8683a8a346c38d032d4282a988327e36c598308b54ac3141853d40d5f11f222494a293d11b0a318a8c94727a3dd412643dc5d8ab0f7514868b4a362825153d45ce7)
(br 98
(k 9 16 0x9b2621113cc3cc9b0f72ac3cd2327408347cf713e43c3b91128c2849720ead94325647c1dcf727a8f9113cc8584ea1e41c3cc198ab3bc1e63dc6128c47caf822cab13b1b228488a2e7790b21e41827d3140cbb02d8a32dc28c7b898a3e13d1dc518622625d89884790227c2861851721e4c4a70a33c4d90b723e2ec7b89f16c5d49ca227983cc5193d21e2ec4f9b2779660ee2ac51855a0e0b623e4aca31061b23c96e28216e10e978f7184bb0a90f3222518309762ccef0f313a0f73cca923c2b28f83d8f33bc4390722c102284bb0991765b92e7189284f97643c28645877a360ea21c558f31323b8a955c4948389f10750452cafa1a14e27d1903ba0ec88519621164cd0f2421252eca14ec22c4844fa0e2642ac4f89727e53ca740cdb08195226250477a563cc959195044e8a09161e42728b93b10e58854a42444b305584c9665484d9166d83bc8b27c2ac4f8e325c2ac13aa09321e47996e12e12ea08a12226c8285252220b31569889e9424588711145c1164955348429ea292b1562327191b1de09d2cc4cc9f45d412ece7)
(k 9 17 0x2f081a4220e50881a62538ab20c5192312d1e6538244a714225a41a9e08714e9696629e15683a0639c25c41c818a0a5aa78e750c39c41c8dabe2ad2b17c2d422d0743c09da32a190329c42c818f3252a78538a34ac8388b27c20c2768691951c5853d1563cc9985051b25a4cc50c4f8a74ed293bc19c22cf70908929171165891e434e711b29c2a4ab13a0b12ccef0539ee1de8b8d09ce44411f20c1848939c22c8b9ee1213dca72741648f9e61de1de1168f92e050ac27b94e1de9782f91f21d1b0509ee0ee29cef10e559760c220e5189b0e72cc3dcab0a0a7a3dc8705d90626c2eca125c4f8748a109b4349b89ea864588d89717648425d0d1562424e94e6d9920e72768c8b708c9ce4ec9688d8a129cef141142a785b8a703ba5a4ecef14322ca7a1a2764bc5652d08553c3bca141c20e97a0671839c9293307929c23d172cc558978f31ce3bc39c9e8888ef2369791f06725c38cb721e1c61dea0a0e3089f077a7a0b34bc4fa4a2ce95a2e11b4c4779070f313140d3d1450813bc5592a27a0ba979c62221227190e53976264d9))))
(br 157
(br 99
(br 83
(k 9 16 0x41c919290e511b22eb190f3dc2527b8b31ac46491894a3642c4f50f13d45c4d49e91724a7b82727ba0e0db4a457d3546c9e90b12343c28e4f47b8ce92894a3221e8b8c2b08a188191b36c50c50d0f3dc4648188ca863586d8f75bc4f52d0f709e36d590658ae27a568b32142b87babe3bc7b0969034f4baa4613d51c9c85724c3dc9f0672362b4db06721e628f20d325e25e27cf72068792523e1762151b3653110b1311e4d30cb45c45d43096a8681a1e38c2c6b0a0e21e32434d0b23c41c5597147c42c40d0b40c931128791f4f43b94f1de2167189ca0e9788d84b5471c69b93d1432464b449a0e4bc51d0336c43c4989f12319222e8793d13eb081268da6272843d4513d4b49283ba1a0ee8d8e35c442c878ab12620e29e87a7a11a4fa5211a4348f84fa1e0c28b8e54e4f72841474c4979b247c4bd0b10f24632c5d861ccb42c2b2c39572ba5d5034f427c40d2f07948c8d89ba1671a2226249431485a361568f869a2e1732ec204ad085102729393dc262a3856a1611e9ea060812ecef0929033423a88c8f74f44f4db13a6488d88d9ee32c6989e91f42c4bc9ba06047a8624c94a3640cdb22521)
(br 90
(k 8 14 0x2842851f242444b08428e30930f63b8654c42ec71a8211e2cc50a4a176125284f70bb2cc3dc8f047a5e4e4e311f0509765988f8b0a3671865a8e719070be4dc439213dc38c8f1d4574a093142da105d8db41c6584788594271852ce32cd290a187ba0e5089f89f59c1c65087726a564285292328f842c699ee1ee498e323d6508127425e1c62fa861ca0f65d88759c50d0f0ab1c677838c5dac651c7790f26e42d0d02ed211ca3c4c8aba2da9c97513910eb2890ab28f88c8612422528793923c89)
(k 9 19 0x25e41c628838be0f717ccb2ec9f81213dcbb05597648d6310e449de0e712f3bc859765985190b1b647818a2cc5f1de5d8ea21a9c81266c96641c389ca26e47c3229ea224d438c8393d0b8a7a88a4628a8d8284ef11b21a71850a0e15a78a5213d26e48c949c61c68d89ca1a15a7789b91f43c83ad613d48c47d1110f27227a88a5e46c5c52923c22248cb321e41c7b91b0e340c2cc38d0323c50c8388793923cdb10f34c2224793920e47c718779662e2a38e524d4f056a0642c8d90d2321468384f4b3232728ef50499062a72242314314770e25d823642c812ecb30788ce47ace4846d8a7a0642c47d0709d4bc46cef0ef23e5c4658a13dc41c2363d90b20e8f8ef58c28c28d0715623c698b31c629e818874e41ee5d83d94613d47ce31de34c34c8f51c610b311210722439cb32ec8f8b088f42cc908f946142a38a391e20e558b32642047b82c9b206b204e303ca164c87b8791d42422869491f204bb067224ad13e9285d8879ee21e3b85588d9233dc23639d5f1e25d90b47c2863c440976286568a10a11764f8a1886976a0a0e15a09310f50c869121ee5086b2ec699de0e728c0d67b9b64787b85da3612339ca191b12628d1f11f42c48c5d850a3e23c3dc9c93e27a51a0e2367783dc24cdb5cc2d639ac6126a986589348c32d4315d262518478cb34d0f3140a79767389343c48c23e4386b43cef0bb46c85966458315030c5062a3e53cbb2061e23146ca1e21e85821d0323cb31ee21e6982ec2ed2339c47c7311f24c3dd0f0bb25a598879a613d5849094142c224858f728eba9960ba23c23c4f91f0bb4bc4f5031ac32c7941d17)))
(br 101
(br 139
(k 7 12 0xbb09717c236b093721a4b8a110e9fa0e47c53cd308b1211768593e26e4dc63204399a65389ba364343b89743c2664b90f23c47c5893314e87a8a16213ea297627a3982d56f28a478ab26e46ce713f0ee4fc64ae627287a1a11e43d5b29e0e553d43086a72494a09454ac2c28796f29e9e84e50d47cf7)
(k 9 19 0x1761212ecf329c29c246a78e3156246538a317c12921cbb2364cca5a3e09e3b820c874fc2e61cc718be10624c858874fc54471a3e23e5189f88da3e9992e16210d58ca30b11c628cbb12e4cc9f41c1464f8d323653d3707994e478a38a3aba55c2b879a6e10615cb50b51b6c3828e6d87b1dc698b54cc5449f82ecf322c314999b61265a899a164b85d89507b0b327a7989e94542d5f1870d30e51ec95126c78948b0ab23c82ed3d0f2a384990b15c2cc4b45d8e54f4858d60630e615cd310b2d434c459767485a88f0e615ca28318730ae699625381664092929c29d0d0ae23c1623656b23e29d370a72de2529b90d28aae85da664fa1e11e2b43b8bb1622ba53c25d1b10f23c839250f347c1923ba1a03b94650cdb23e10f1dcf30a125d370774848b10f077324799522144884dc8798a518d323c498254518ee5889c91b1924fcaf91f2ac43cbb07b25646c908729562568f8869920db3150f08b1260bea09764b8c218a23c2164788587753c3150704f47c9fa4a236236af93f22c870729020ea5089a92218446c2050f0a3434859371c62ac7704f20e47c46c5f21c2163b90f23cb503cd4f28624d0b20e43463c3188d92957c49a1e0c3a1e34c9f84e14542c8691b57c5f10f1261ca4f55f47c1268d88da3e1f8bb91e23653c9f90723e4394e7b846cbb0f21767b93f1251763dc23e9286491e8d93f29e43c1dc46c9714612e7187295611947c8785490f4f48f4cc610ad08111e2a4a291b2c426e518a92244f447c5fd0d24248c5051b15b1ee3b93d2a4c50b9a36064ad646c7743c4f94f2ec8b0970e521a7b88b10f0e64883b850d0f0915654510721e96887ade18a41d0d1c65d94e09995120e3ba362cc16647c7b8be8688fa6e2fe71838c4f28c2cc3dc771c64848f2d4e7))
(br 105
(k 9 15 0x598a18a78ce0ce42cb79334bca702653726609353c9998a4784185a91e438958b345c4dc4bd5b0674ac26ea3a8610b57c41833a661d28d9660872364bc851292362e9760ce50c8d9320b33a49e92f23c0f23a48b10e21a4f4951021d22c49f08b0e64798a53a1e08308350cbb25c43c2ec4b93f4ac4b49b89d10e5d93743c908ada162868b94e17655850cb514e5885091e2667185cd372b610f23d43050d3d43c8694e09f45c0ce53a1e958e3314f70f715123644423d2113a5385388f21c10e58c21d0f3644f89e84891b21e27cd912f4a4a705bc8746ce32cc10e6c86c93e0f627ca11265882365992223cab12e05d29c15c8514213e1cc890db20c2f8c7850a424b88b88bb1e1144e8f624a09750d171c423253886b1e2868b89ea221063891b19c29c878908951628b9665d85d826239aba29e5753d43ca084389312e8b851cf11562848da4a13a2ac9b91b11e9084b85093e29d0d1312a222e9084789f50511314ef)
(br 100
(k 8 17 0x23e3b8429060c23393a11720c4912b1063988f91b22ce708b27c1192ec491747993722e42c839031cc868878449ce3a49d11e5384e8879111129e9211d22c49d09d54c5449784588319c4849746c24ab992f23250496a1a5d8933bc1067394610f3bc16236429cef1cd3313328c22e54c5450f39cbb0479521ce5da1a42c8185388f8ef22cf311f0a712f364ef08c9de29c5191e8d96614e1d21c4bb27e25cab11b0ef23e13a5389692146c20c5392f434bb12610721a5d93e1dea087795628c087a7a5388da3e41c43c9c8a726a4b50d0c51de41d412ec61266020c633bc97841a9e47cbb0ef24c4f88f45cf70a30738ef20cbb0c511b1ce5d8b31413bc3bd3318421aa08a090746ca79ee1de4dc26e869ee1eea191609aa36434f706111e4e8248868ce5d94e0a323c4648b20e1469b92b43cdb)
(br 98
(k 9 15 0x10f13a10e54849852c8b0a946c43c793641ac3c93a778a3090a062066c91b12b16c4e88b2a2878879b211e4bc87a06598274a727c13a2a48190614e959561032ac9739c25e55879a3627cf70f705050d1dc8f9070f721ca312e2cc4f9c61561dc54846ca921c21e3991e21e498a082652f1060ee479ee2668794627c26e478a309f03b91e51a0e146a185483b90f28ca79ee0a927cef22c2468194e14e3dc0fd2b13e3bc4dc95a1e4b9b60e239c2ad2f0811b24b8838e712e8f8ef0e708a0b62a44090e10d28a2848da5e3dc6709d14119cef11b2422747b92e8b824a3b9ee1ee8f83ba2e43c1ec8b9de338870eea2a0e232494e30772a2274b303b8f621c4aa3e43c19cef0951021c64483d9851dc5f39c3bc408770ef4cc818a19c64b8c21230db0833dc970e60c48108892a204d90d921c15c20c7711b156434951025081562f85906720c810ca15630887274a70b320650c7784a88129c29c9d2a228c7193e1061de6d90b2063cc24c4190325c36c7990729c8b8558b99de48c47c2f839a0eaf9ee20e28a7791f0ef434a99ce14e36c21d0722e2e654cf71cea787b94f22e3a46da1e242102748909ee4449f22cbb)
(k 8 14 0x11b29e1c641d2f166a08af84352b1c6738b316310e83a4a0ee0e91dc598ab4944949704b8c21dc49a667789f069097a1a3bc25c4892f46c2c650a0e2e844846d43244ad04ea46434434ef24220e8c8a2840841942968a78ef166a1a364283483bd1b21a40c978b32046729c25d0f1070a325c50c8521a4c481085244a703bc67204748b11dc21d0f14f05f39c41d2f21e274779212242529094210639c5448ca1e4a4b32d44b42e63b83b9ee8d8798d612a27c48c8d9293a450a0e06341c81881a9e5387788d8f714e3b87792e0be2427789d39c2744ba1e4183dca110e23653c484ef2065389f50c8b10f0f31062cc8391612e8b846cef21e21e25a8ba7a22e97897a0e40c41c8d9c65389791f22e43c870e32362c6a183588b90641c7190e28a46c8f971043a86a894e2c69885388b8ce508282a289f45cb339cd9))))))
(br 162
(br 83
(br 120
(k 7 15 0x19c1125da463bc4bd0319cc710343c12d2243b8ce0f63997e0ce4b86d91617e48820e91833a2e5d9b21225887790f2cc364b71030999de5d88b0d93ccc50a106717e204364498ca1122fc4389210e22cb712c26c5088925616e6d88710b2cc850a111736458891234d3)
(br 152
(k 8 14 0x8d877a461232ec659ee2367386391b36c48c930cb2365b89f0cb256859ee2e69788d9de14232c5cc2cc6734c60450a1613e34cbf12687a5240c20697897a1e25e8585851b2e69a8698bb093206878cb081a8e3648798e1b29ca462061b28d831d031de2e6878f748d710659ee1ee918ef0a119687850a162466ca5229e25243d7311b0db3dc29ec0a16658bf0ef2360bb4f50b4b46cabe3185f831c93095a5e7b92d0912fd1b0ef0e54a51921a25e2445da1655834cb709e9965883498a13a40c7282153d2ec232659a60b6a7a5da5a4084f4498cb34c1e4e50d22743dc4e8c22ecbf0bf0bf32c34c32cbb10ab185f8d34dc214b30672749103152f46c9e8f7364f3)
(br 88
(k 6 11 0x4fc8d873a061e439823ce725c32c9116e3145f88392b21e45c949ca508e50a10d42489712a1123989111a08932c4a4e9232364509020524645088d9064e435836435a7238c8b08325c13917d3d10624473174d3)
(br 80
(k 8 14 0x25e21695a069ba5a2869c9071754ac4acf745c8d838c8bad28682568ba724bd2512f1474957912f15712f4b5071de1de2c663a2e25641d0f09ea722ec968aba1e7ba520bb53c16e48c4a4bb1cc4f48f049a7a4b4a192f31d0f0c71c64ac96a3623651c2ecf718a18e9ea4a2562666287baca868948b29eea185d9ce558c514f31c5da060cb1cd334f4868738ee0ee7788784b9ee25e3dc9e97695a2eb889486c92a21c728748224e91746289534c45c8d9075d463831d3713742c959031ce24a29e94a0e13346c839233bcdb12d12b4e445cb8a4a27248c83abe42c46d3504291a14f2ec41d3912b43c614a4f76042369b8929ee3bc236afa1a15f42ca3a0e26a8785990709e98e1742ec58c879ee3082e8f213d1e4d31b2318638bb27255a4605f2ad2b087a460c28d92521c2ca9e816534c5d9969ea1625657c2cd3d123494f70b29a627a658bb41c3dcef45d61)
(k 9 15 0x24c1e48c88919217e9e93a3944283c9961964bc2c8ef21a196648e70ee214bb08b90f13927a878c63c88b88d8f24f4e531c31cb316e12e628658728890ee24cc710f274bf0cb085434bb09e8cb21e46cbb13d2327289313a1191564991731cc902469eabe494b493745c3bd1b3656102c9961071646544b4894f4869761a639c46cd91291124349e8bb32cb713d31412d18432d5910a4f4bb13a1ee25a9e90334c2ec659ca8c81a8bb079036c6155cbb1dc34c1a69e86996627a5da2e46cd90399a61a64288791613d34cf7043cf745c97046d5f3dc8b87b8e943cbb09597672996b083bc3dc971a662845cd3364728428ac8e922c3cce512e6584a4e91e626a4a4f7094a0e6d87493539c465170e922e7789291725a1de9984fa4643d592ed8115928e0ef51c2ed175844b432d1927a7289e8f725e40d0f31c81040cd312b3dc55853ccb065174bb04ca7a5fa2e2560bf1653d43c494274592ca8d88daf205d2ec1646143443443d3d3a42de7b90f0d91966990307932451c8d84f49742c34d2309743451c91a325f82e86ca7a0ba25e8d82ea1e25641ccb083a3642d794b4184358af9968c84288399686976a88af86988b9b2598659b6089184c905d02eabe2f8ac8db1ee4f830a1e232494e905f0c2428ef2ec1dc1845d0348ba448991030d322467061274bf60491)))))
(br 69
(k 9 20 0x2c50f0e710f3cc39d170ef3dc20c1e6af9ce3dc670f33bc73a364ac20d0b15f0db53d0712b45c4a48ba1e1de4d92e21e1b226d4f21cbb0438919de20629e959ce42c42ca89e610a479925987b8224bb16220e949b63cc738e31b24f8778db03b9de5d9560953bc3bc8325626cb712b0771de15f21e359ce23cb30e71de7184e9b61b68385592e04093a73917059a2e1663ccef08f42cd909d43c365072dc24a8192b21638c3bc71a521b67991727c39c50c79a1e2dc4f443cf745c45c7b8e708121c5b89f53c21c21d3924a27a8b92b1561c64f52941c46c8b88ba561c6839de5d98a22e21e438ef019ca122e4f86c85941c13e6c9de0791321950713e49887a06628284f714741c364ef14f22e3dc778a12165d92e20e43c6c91e1ee2522c4a11b223cb31370834ac23cd90479b2838879665b9a628e1b61ee5b93f15f39d1b1194ac4acf309f48c256798799ee8690312b13d4a429e48d5f25227848c8715f39c2ec58a9e2f88c8e52462349f41c2ec34c2cc4389e9a6a79ee0be2ece70a398a4a45d92e1ce3dc41cb14fc3ccb70f30f31ac7390323c2d2588c514b4a49f45c4c42843dcad8934c52912948c4c48c9290bb1a69e9621ee252262a38d31ee5882a5291e66282b9262ed4f1590b73dc4483b8f70d30452ecb713e5889198a1e652c394db1d22567ba52b583dc359021665085d9220d62ec4f4b713e3dc958d32c51743ccb0c90c946448c23c4a4b346d5f02ecf746d4f0ab09923d0d08f04f5392fe5988f3dd170e51b62ac47a0e26e58ca386491e8584a5070d33dc3dc2ed0750c41ce3107143284989371c68593e2463247887b8859b64fa7e08ba7a2ca32c314db21630ac24a418c0d649a5298832d2312924c5d9370931ce59847894ada8586289321636cd312941ca11e2878a384e93d28e36462a4638c46cbb3bcc7)
(br 76
(k 8 13 0x4ea1e36442d3d3dc7194209e6c88f1cc41c4792e0412842b8891c64289d2dc20440cb895139d0f1712827b96613a0ce2a4236548e6739561666c8498d907323cd30590c21e4b7034c6b0ee958e30f720c8792e6284e4315072321c68687291ea0845d3908ba721b683b0258ca10818e545d710142628ce4d819c9b06736c6991e1ca71a8e0c51a618a4d8c0926508c096618a2e634c6d9034f5710a142d0f1070b343cf131c3dc8592548ca793d0f74ac38c9112231d3d0974a434d4709d122126698973dd170969431c44f52b09e9ee30a1e4357103cd0f1ce9a9191dc30ad621c1c54f40c9d08593d40c9104394f46c86881a161e68792e17325cf75440671c440c6111e2ac498c27b8d32749c838d032a41ee42c6713a638a38930e34ac7b92ea084b44ac2253740d0b3c4bf)
(br 139
(br 48
(k 9 15 0x1ee1b27783b8bb20659896813a358e223c9312e2ed3d21625a9488dab61764b4479ee23c7725c4e9261ccb113d5c503047922c08abac2359e61661763c52d3bc24d072fc091282359ee1769e8b88a913a5042ec973141712ec7118a23c4b89593658825e5d8852cc3bc9312e2844785d9566c9ce1571663b8f70f225c2ac7988f1666c8bf2dc13d2d2968ada065f85d84b97e7784784796621c4b9ee1b206b4ac4d83b93d3bcbb10a23c3dc2ed3d2fce70ef12e23c5f9566485985993d17681881a5e23224a8d9ee06b39c3149ea061ecbf1412c28584f5232064e50731c40c8d826cf33dc3ccb70b0a7a1562665b9ee2c53f13f1034e4c70b729e1ee598e50e72a43dc7294731c3147ba7e2c45f13d1623cc4cc4284ccf325cf70971cc394c70c740c8f072850b425c53d13d2eca585d89996e2cc4a4c73dc24c4d8b71223dc479628789e9292160e67b83c88931c4b886a0e18e2a44b87992d2ec3cd3713d40c6b2fccb)
(k 9 17 0x13e21c27a508b339c4b81b29993d39c364ef0f30d939c2753d2ec162598ef11e7b9920893244795615243c9d27c710ce256979070b3106779761768185d8f10bb2a4f30971765598a0b19764ac859071666c85d9ee5b8818b10489761cc1ac7790b2a440c971745b83bc9d0f30ef39ca909d46c930e626c5d9412ba4e4f70a940c1ee9e89eaca4888192e3888196525a7897e27a156272599ee13613648cf70892fcbb0bb2368389c8d9176282ad8a7a8e81840d410bb41c9e9611e28598e143141164868c5142b285f8f1067284c70f71762c4b70870712fc2044e96e17e5889e8c717653c930c70b72eca14b4162969662ca06b2fc5d96227a498a384f9761663c8a392e628a793d42d0312f04184a481285072dc25cc518e2cc2cc9f09f12e2ecef364d3161059048a324dc6b09123c8907718e25cc50c55c427cd925217611e17635912252498a598a24a4ac245073642445c5333dd410970c71650935c4a91711713dcbf054ae25d8b895d2cc23c911c53d09b97127a1ee9496153c1763985712325252cc743c15631d3d2069f88f28421c3989c8e22ec478388921544fc9682b8f25483c93d11a6c844922589960792fc4343c52916520e63a161295c4196948ef504408949e25d8584810598c71e5293dc2041a6b8926102102638d33dc25a54885092204bb4f423619ccb13d166738ef09325c5b8148710b297e2dc2fd031e440c9734c1742a41ccbf12e124868e216632c810339ce1dcef2ecb108116e18e598bf11e4e8638b387885b8b24184b92a2c259879104176b085953d06b4fccb204104b136445))
(k 9 19 0x5853d0bb42c1e4409ee1761022169899694831c811922fc9d1293c41dc1cc5d9960bf32c5d9520a90f25fa061024e840c7725c2044b89d39cb105ba6226241898ac221c4ac21c4b9062c2798ac976408f10812c4d90798bc9ee86873a0617683898a3615312f3cd0d27e1ee959035c440c978cb10746d5f1070bb11e2fd5b1894f458c73ae215660c46d712723cce305f92f2ec39c911b22725c4c73dd2311b1962be3028d85d8db2c27b865ae29188691b10d5c4e3026cbb39c2eccb0bb12e25a8d97e79a8e20e2568d8a90cb05f46c24665a0e3bcbb0a38db2865d85d93d15736d2325e6385897e9480ce9797e51c4bc9712b41c1cc31898a5e5d855c969760be51c479961964885d97e2c2959ee1922bea392931d0b083a4a26239c54432cc528e6d8b746c15f2ec24cbf1b2176659ee1ee1ee38d1b0cb42cc708597e8182ed1b2dc32c5da0e0d924c1768da5a778c612f2ec2ed23125314494e31de1767b85d8719373dc77817e919768385da5617641d0346428e928929764dc32d2b0bf4b50b0bf11e2ec49a6e7197e1766489298e364658958d92dc6b0cb17e628548bb0ef4948596611e4b48546c870958d946c838628db1964fc9784e89710a17e48a361228386c8bf196959ee1ee48c8392f0ef1ee2fc48d0746cbb0971232ece305f9c6365030c9107256658c705f2ec72a1655838c95a0e18e9187785d9ee1ca1b65d90731c2ec7297e8d82ce839761672ec598d93dc72a1694a8243c36c23225a8796e1e6739072ec3bc9305f0bb4bcab06d8e71de5d8f31364b84d8b723c1de39cbb15664877896919256494919ce3dc5b9660464a94a423c7293d3cc2c49143c5d87992925c10a11e8587736430a948279564b9ee21e48d070a3a322ac5055f39ccb4cc61)))))
(br 83
(br 121
(k 8 13 0x12a1943dc3c93a0c20d64594217640c599764dd1f1371e22750f15129e8d85d8f72dcd92422c44bc9b8544bb46c819b61b240c4e8509ee44426e6c9112565b8a790f2ec3143150f4bc27458963242779a61020a143c8f9762063c87284a4e52b24090a1763dc911290e644491894a3e26e819b227a3dc99887a6e40c43c9f25611ea39a625617c4790f25ccb0731030730d69b90b2442525cc819111e4418869372c6489a610b1d4f110b0f11dcbb048820c9140c67274bf)
(k 9 18 0x1de34c3dc39cdb1968c86d92312f2467b8419ce34d1b0bb13d1c68190f1233dc2ccef07b976628858f710a598e313627c79126126508818811426d98e1662d4629ce08198e9189ba3642c27a0ae63a1627d0f08198e8f84b50b1267b8919ce6584e8ef27a36c88887887996a385d98a23e11f1e4778db1ee91840d4743cc705ccdb0e626cc71111422fce3166314123284db2ed2f04796a2ec7291b39d7109197e2c45a8e31de2cc21e9781e50f42c6d83c95a25e7298e39c50c36c811225db2a1de1b65d850a1621e4dc5f91f2366588d8c52162460f65998e2fc24aac8db10b4cccb3dc20c398b317673abe3a840cdb1de081a1e859230e34fcc708da5e444a387b91b0c751d230b317e31c65a1e147444c089697e18e6c85b92f2ecef03c93634c6d8bb10f32c7191b27e2465fa06b88778b988590f236969a610211e42ca131c4348d90f24c1a44b4932fc21e638bb3645bc7792f0d343c8d869a1688838d2f28e36c23c27d3723628e9798e8186d82d50f1222ed0b13546c40d4710f14705743cc748ccb60c1cc0b323c8689d43c9b8b9a5e2168d9a608142c5091b1b26386392f36c2742045098e10d284d317e0bb42ccb0cb364f7069a5a2846c8c73bd5f18c574a8849a7e0db32c57c196af9b68d8bf11924c4f88c9574bcf705d9b2778b191927a918284f71961de91a1a04f8ce0ce918a127a698931de1ee5d83dd2331c2466597e8787b91b1968f8a191f0b31262ba468bf2865445745d94f2a230856d0f4f4cb42d291391761769e89d073a224fc7787390347c4bd1b1ee6c86987298e0c2234bb0c71d44bc12d3d09198e2ec7512d484852840e51d4564f710a658399a61942b45f9764882ec639571c634c55c81aa297839cbb05da7a63a3e11b3948f12b2c67787b8d30959965a84198a31d3f204ab))
(br 69
(k 9 15 0x1ce8f8b71b651c36c59a1e1c67b86d9de13e36c27cbb10f0919de5b83b9662367390b14f286284db57c1464f9de27c958ca27c95a3e5b8598b723c28442c8d9b22b227c92a3e7b87b90f0952ec2b26c96e7385b90f1de4ac6b3cc3cc4f8e316e36d2908f06706717c4e48f39c4b84787b92147cb71213bcab31424c629370a38bb2dcf310f46c2dc95a3e40c7188c894a3650c498879e647c2fe8689aa360b32a48da525b83cd0f28e4dc8d91e7b84990310f3cc8f8b19c64f88c92321a4ac1d50f13723e4787991f26e718af94146ce732c21a4a44e88f1294dd0f0ab12d10f32cb724616e8595f0afa6e4ac9f3dc4b46c91104796a315473bc2169b8ef25cd307b8d948c6985d87746c18a659b60851843bc4d84296632c791b623610a8590211e348ea10223c2049b09b1e442cad18c2ccab0ab0611434f4631260c62ac6728442c55c53c933dc4348d87ba1e2c685a961b247c499460a150c8590f0a124cdb4a4c7)
(br 90
(k 9 15 0xc642c71891871a061c68d871a161ec7510b059926308971025d81422143a8c63087926c14223ce32169484093a0a112e1ce0e31eca11d412e3a9060d22ae4b446cef1dc46ce757cbb0610ea4d8508b74a4db11b0e72ec6d82e93e1cc3c493059a1633922124858f70e736c911360ee588f613e5187388190b38c8f1d41a42c49310b1c68191118c0f709e3c92612634a525f83bcbb12226c4795613f31c2c485a1e0a11475c4b10a3ae2309ee0db2fc4dc970f742c51c8f0db1026382cce70db31d2314711139c39c71a4621e47c8d9eeb88ea08792b42c46ce72463a84b90b11e30885a3e1462164796223623673976af83dc610ea244ab0919b60c724c40a1e102286418a310f1ec1468cabe2322dd4706d98e4988f9567b8418c70a125d0b0f721e47824c418f22a45897e949961ee2522044791b0b7184a110f2568585f8c08612846904d9ee5cc8502c4a110a31a5a2ac2ac2c50f09b4dc0b2948632fc48c85885a52639960b118c558589de8886390f40cd3)
(k 9 16 0x42c6582be8d90b3dc216968a39965f91f20639c8308f08591f3dccb09b34c778e70a911f2369485498a0ca4e8659a65f9e6252638818c54e40d26c8811625689183bc2ecf748c56d530f719694a360739ee1a625c5f9e6aea5e27e54c4b8a99768f89785d9ce17638cbf40c3dc5b89719616e6985b8bf23e5d8a198e8583bc8597e26e40c6c9e634c2fcf708d9767382fd2332c9110d10b5854709fa06206738b71ee9c839c488739769193f26e24638c50c9197616e85a5e1a67280ab3146993f444315633bc4fd0b4ac15d39c2ea9599655d1924a42c5bc86a5a25a2eaaba467b8a78d91a632c6d86c98a166af902196318d907397617e25d5f1964885f85f9ca3bc5d9561de2fd2b3dc3bc18c498c74bc5b8db1ce7185da1612f2ec72a528d829e5d98e1562443a97e81a820e30672ac519ce1c639c970a112e0e7254a31262c44d9de0f32ac5191e12d28407719c8114625cc513623cb7054cbb21e7385591e2dcb30c51560d621e3d8e312d23cb712625c4b4ef34c48caf947085a5226e798ab2dc16e57d0f1dc18a8792e0ab23c7995f0930f325247a8e1564a4970f30671ca948ab2dcf723e1371d41d48f0bb38c2ecf311b22257cab39ccb4cc61)))))))
(br 77
(br 152
(br 104
(k 9 17 0x8da226789314e34c43cdb13e1273ccab0db2b43dc888932dc49c1cc4f9de43c2dc499ee5d88d85897e11b2c4cf13e32c3cca70cf1b6568698cb20646c244bf2ac25c8896e11b28e444d920649c40c9383ccb31b614236cb13dc162889de2225393a1e646c8c84f52b26638c679474449709d15a638eaba8678a693d2a25b89f2144bc4fc9b8bf25e17e24cf30bb96e1732dd2f3dd1b079ac61ee29c5f94f18e1e67793746d230889de3dc6d8c71d41ee5b85b96229c244bf12f11e2c4a30b10cb2dc46cbf1e65d84f98e8586da060478952161cc699622363a8c75c45c4638d327c3c4db1710b12fc788b085893310a9bab279a1eaa8234bf0ef0ef05d9027b8b1254255030b324440c9d46440c48d950bc8b14b54d49c4bc234a0833c85534979ee16e31c5f8db48d0d02ecf72546c84987b8778c6919532c41ee204979766787795612a19e54cb10f74bc40cbf3cd1b13d1b63dc13a918818cb2c42ecb75c427479813a81ae258a5e0b7214cf43d451330db1e64ccb8879a5e504f724609f1426c86792f12f2ec3d90307511e2dc3d9b229cb1027c752ec33cd92445586798e10236c5f83d89992d5c4b114e31c5593a858678a58679622fd6b0cf54c196588d92dc3cc2c4ef0754dc55a468da4a2064441d432c3a8ef22240cb112717e31c88a16c183d87b99523240c7507524c4449f36c38c4bd1b2225b83dc718c208512a4ac611442dc858e32061962dc8f10f4fc24c46ccb2fc3dd2f1de5887780ee4ea1e7b8998e616e3bce336c31c1e4b10f71d48893eb887b88c85da164f83dd1921a4448191b24e5887b98e11b2c41ee8d865a163c8888cb2540a27b88c9c64bc852dd4d0db1c62c4778912acb5)
(br 90
(k 9 17 0x46c15c3387343ccb1290ada523951b24628e7183c8ea23614d32d0f3dcc703a98e8188d9290d20d2638730ea5d83c83aa3640c4897e0951372fc126a383ca521d4f710f48ccb05c4910c529d1b0bf4ac7529a444478575c50f087a9a8d87308b4a4cb39c18a73a0611b32c7b9c63bc3bc949a6588878184a905f09d43c858f26383dd0f25c31c879ce29c1231ce13c888f22a48798e34d2f0c514e216659110c739cbf0a389490b43c8198e14b4a440c9498e7384bc6389113c29e63a1e0a23b8753dc779262222067390f0e728e4a4bf0d310f32cf712f14f32c538ee17e39c888309424b8739de589b615240c39cb116628449d0b0a13dc5d824e3aa921221d49319539c8883aa065f86290338c26611e2892914e25e9ba1e0b1144ef14d40c214524791427b9a618a2921d485853a223c838c859032143c9520ea5098e4f84e8610b10ba2142746118c5f438c4e8c62e22e85c4e71c60635c4f70c742ccb0718c62e662b2a3c81a4f726638c4e88d9625081e55d0498cb0e763c7916227446c49942bea522360ee1a4a104f31c4e8851111ce4cc8d8f20d21ce5090b2ec11e7b88d84b4b10a611e628f210b1e4690db2841e48543ccb534b70610548c51dc4f8830f64a46915a18a0e70a26295213f2a4cb1de34c850c72741ce3dc4192a3bcb10e71d42467b90b244ab)
(br 83
(k 9 16 0x5f8c70c211a2dc46c858f31b621e5b99e3c83c8db2062dc798ab2045d88892308192927c8898e22267838c6d892a160ab4b50331c4a465946408204e52dc17513e3a98e4946917612a2463c834a226c95a0670db234bf19e1b633c498ab2b49108d9291292226983992a1d4bf12f2224b8a304a4612fcd914524a1273cc8d9ca0ea394e707991a6c99e12a26e4a45595534c2352514619e3a9965881e6254b10e74a4bf1261b60da1ee46c952c44f8878a29252c41ecbf3cccb0810814a4c703d8851a42366590221e4985d08112a1e4b133ca902e875214394b707390a1e4559d210f25c5d8b79e648cab19e40c3dc67a5e40c7bac639d430cf4843cd0b21434c2acf710b33c394699e6ac8639031e210a6986d24c8104a82544f90a55879252349b20ab1a43cc3ccdb2064086c96e4e865855a061a646c8b10325c19e69a221965196219e42c4bc91a363dc818db03dccb2c41ecbf0e733c6d8878e724cf32a4c5)
(br 69
(k 8 15 0x31c19623cc543c9395218a738ef10b13a639b62cc43cbb17e2163dc129314859b63dca90f7364698748a91ee1ee5097618a5f93e2062a436d0f14f2ec39c43cdb1c693839c3a98a36cf7036d0f23c1232544085d2a453cbb39c4449f32c4dc879230f727cd30889a67788191b10310d23623c43547222738ea07513e6ca1609d1d4db1230e70f732d0d2a615513ec1a6e23c630869ce46c85a525f96213a0c5176799290ef2748104298a2b4d904298a4b4790bb2224b446c7b8f332c778288cb0c65f9625b8858889662044446c96e24e4343644b47742c1766ca361ee46ce711b32c29e4a91b1ca8896217624a24e4a8e52c42149f09f42ca90db2225143942a54511b1ce58ad68783cd270b59ce878394a917e8d843c8152424e40a220814450b314cf)
(k 9 19 0x1b60a49767b92a28ccf0e52ac0ea8890307124c5148d2fc4b442d1117e5b85d8889ca63855820cc70d92fc4bcbb5142444a99e17e2ece52a446d5508887b902558bf0ab39c1e63dc8591b204204e70f3364b70738db2ac36c7b9965488587ba361527987533cc50284f717625cc507b98a36cb709726e16ea38879ee6587b8b134c34cef04993a444a88752ea408710ad1e4444b10baa2251cd91752a49510d232176938589ee1ee8d89ea1ea288788795a0b343c9d10f44443d1b1627282accb28e2dc4b888a4e6299e0db1e6588b31a62461526d8908879e618a5350b2520772c54732c314d30c52ccf70a29625d825c21e4ea22284c51461422c4d91272ecb707289d25a12d244751111b24a96228c51446c879ca21e4a84b4e512a364a92cc51c51c8112e4442ac850a922258840a926283dc930b14b4518628e512e888d92dc14743d451ca5d99e0b12ec2ec5899e778c29987986996231433c4282c4a332c2c45492e17e4e85b9b215a32cc742c0a32fd0b18e1e697a460d927434d2d3bc7383947995210248cad0cf39c1b24e96e152628968cb1b212e699628d87383a4bf1a658a061270b12ec9f9ce33c2fc698c7176778978658db51c2ed293dc18a19e65a6e2fc918a4a5e39cf30f719e07b996588a11742fd230b12341965890217e204ab18e17e20cdb42c2ec638429b2284b70b71420bb24eb5a160cf27446848952a083bcb754c25a588f716e2fcf309495b2c4509ce0a12dc3bc812ac26e588779561de5b8628739672fcf729e91a3615636c2ac8597e818c207ba5e6989999628e4bcdb0d948c93903081a46738678b11a62844ccc512d2744bc5b8e72ec819273cc90840825c2c4e726e4099e1de33cab0f31562a673ad605bcab2fcf71ce91a362061b66392716e17e6585d84f8b731c364598c713e234a497e36c31ccb3dc2b42faa79b224e9684f92d4dc4dccb33d0b14d25)))))
(br 162
(k 9 19 0x990b724a45cc71921b63dc7188b98a2564c9332ac43c6496609f45c2868ba5e5d8678ab1c62cca917e818bc90324445c5f92e2d240cbb10310b21e6787198a19eb988790d5945b0bb0e3314770459392527287292b04aa321b4bc98a548264a93a4204b690d1c64ac749760955e40d5252722649139c39439cbb28413a1065d846d79394cf0cf3248183ccc91dc36c859232063dcbf0db2842ca4e4e51792a4c516f11756cb2860d250c945d6908b2dabc8868bb4e42f245ab222e4e4236bca4a4889c8868c52a49939da10bca4a23448c95364b10bca9e4ac5b471a161c683853cc517638c24662a0e2fc95aca17e2ed030e32064dc51d2b09d15920413a5d9921761b6948cf1c654833ca78c24a85f8cf19248831cdb1662dc5f8911ee122679328c9ce1520d6132478c922426e4ac4e507224c51660638ca4cada2163bc719030e541ca79375e4d950456427c558bf10f13e638bb40c2b642ca38c514736d0327a64881879a46b9836cc719e428ab0f72ec36ca91c63ccc517e10b2146d99208790a678ab1232dc43cc91e62fc9d0c509f31c5d8638629b664a06b2883892a1619ea383cca71664352329a20e495413641164388595618e8b8749760e35954d2856103dc7792b21e29d2d0ab1b65f8959660b343d492741ee6d94219e29c5f9221925643241b4b11432464a8649229687b8e31222c56514d22e509760879625d8db40c2ec8d8e321e6388d9470b33cc7788d9c648c48d03364d10e310b36c6885948533c22cc71b219e2fc2fd2b18e9f86d8b7162152678c74b4f1)
(br 182
(k 9 17 0xa106119251c889492fc8b0a1a2e11e4599e222284819a217e5393a1b60e316c22ce733ca311119219ea08889a215a4083c9122645098e04e9b6648e309c84ea221460b648a5a588d933c28c7387b9561168d90306713d344db2fc0d240c1acab5042728894e284c71031c61627b886858a2e7384350b2323cccf2ec31c274ab0c71b638c6c84f8bf33ca90a92ec2223c436d411162868b98e06931c8f2b4655942a429cbf0a92644f4ad17645d8503dcbb1b227cb11ce1b21029684ba222864344451b2eccf1562066d82868b9412427385d89d1a436d031b213a1b24e50d444bf07b8bb39c3cccf2061326c9664a84a424446c949392c4909ce12b39c8caca42c39c858bb1ee28239d475248197e23229a2b2969621c65589f02e93e2c4a13442064f90b10e176738ab0a721621e508869ce40c2643a9c66d98e5a843cdb08f39c1111923a88739c8b87b956103274559b65f8e313d216216838d909911e7198e1921522b4691372c4908798ada8638c8c8b344446c2650b3644dc2cd1939ccf3943dc284798811e231d4907b9427182042fd472644f8c90f329cd906908596a508b1282484db0a69210754f4db1563cc8ba061566788b88ba724a427aa488693727a9494d2725085083cd172069e858850a9a48c40891a5286b2208b40d211232364ac9c921504e70a708b4e431c43ca32641464ca921212544089f17629c29c9d1421164ca9e0f318428c9950433d17444c5)
(br 172
(k 9 20 0x628c911a0798ab2046488f17ea093a0bb40c4ea42206364b112d07b97e56c9b9463944b99e19e63a163bc60ce70c72168186488312254cab14f2a640c33d071de50c7397612229e858a913a28639c6296240cf30f70839b242c2cc62a9267833c8536c3cc9ba221b2779034cc530c515b0c74f4e704f9762ac5f9ee4cc524968bf98e85856d0b33c7785988f14f1ce2ac5b98a3bcf345c0ea40863863a166786d9223cc5584b83a9465886792a0f3274b70b73645d88b8cf1762fc6d8b12a440c7984e9ca2863a8a1a42648464a48f11e6364810db1e68188c86944440c5196212521521314a705985b9e613a2323a8e5092a16ad8950a31e6739620b14b4a90ef21650cbb33c26e6792310d2226d86da9221a7384f49d1ce8197e0d24449098e25a15316296a4a39c21692a0628216681896962484e50db2824848532433c0a4a48f320436d0311939c16e428e71041b68187390a5cd210f320638c598db1768882a51906d8ae23c71a06434888f12c4c522c1ce144789030e72c49088ca22628444db22e16248d2d1de176739032fc103484890312a438c858f2216888f131cb504e81929693a3652512d17625c4e8752221066c96224a4682b65d99e27c2ecc716e42b0609d2c450cbf16e4a8558891030b309d59c6ca169284649d5d46545b92aa082dc4f895156288751111de13c8196250428231d03224b510d08d10e1562ec811124e85b8892d42049503ca2216a818d92c42c42c543104a707b90a10a2fd6514325426e7b8ef13710b33c559e640c7190d4941d4b5244d1)
(br 72
(k 8 16 0x494b114e46c6897639c524db15613e21e798ab14e39c5944f9760f3236928589662acef3241d45d86d9662ac778e322239cb51230b327c4f4db09f28e0d26d886a22858246bb9ee558574a98d650d0314709924a6c84e9761ee559ce25a5248887b9ce8b97e1760c92149e815a34a4aa0a921e60c95045248128e929b225e534928ada7a292838b3a2e216b294746c858b30e34f4568c917627ab2a822a687a5a21e9c89785daa65e4325492ba534a3856a828c82a68da4a236969492721922865f8b350416251d1938c87831a2e7384e46b17e1792c49c94950c568a1976045a6ea684aa824e4b3444cf)
(br 52
(k 9 17 0x16527218a9e8b292d5e4315690bb4a422ea488ba4a21e2ec8baca16524a42952192639566486297628e5aa920ce254d91472ca48cbf0c52a4610c716a1563cc9c9290f745cc528448c5953d28e5350358423c23cbb1423a47116b0a95745f56710325abc81aca910211e4285f85d88e17e4793a1c64c8648db2b56507797633c40cbf49440ce91651b60d642cbc96731cb512b0db2567988b92b2367384197e1562ec739c62468398aa088b97317e14d2d4648bf40d2108592936c4a4b52463cc718524c533c36c36c8306290b1b2b1a462c68798e0853145a85a9425b9e20ab39c6386294e42c718d90b715629cc909d33c4acbb09d2ca5f8458c522e2649991e0a726645d4916a1b6525692c24e42554d435110bb15d4a49e8b48a9a524b44653d29a78856ca69192bab4a2204a8b525a9b90d14d464434a74449eaf227a54c2dc88a9a5e4535694843dc28442d2520e4aca1864a1ab29192422fe14e8792b10f28419eb28f345d3d13f0c75349ea0610f4f49f933153434a1886a9a4a4d912116a88ac215213e5a8918569025d85d8bf32436c36cc70c92fc27cbb0c72d4470b719e0852dcf718e0c71ee429b62fc2e650c71975464a68ae8bf2ea9e85faa617554d7912b5a4e73142d4444c50ad31c4086c92d17e5b85b8cf1ce444bb1ac15a5b8d917e31c2045b9760c22fc79933216484c923c1928d92311b4b413a969b642c31d030db584e950595)
(k 8 16 0x48c4b55b16152c2546895b1c642d6906cac26489f93325e5b8c19b6928c88b0933495752f220690aa612d5a46ca521e626e73903222ae8bb96b2325e45ad0b1794bc57445cc54a53d16b31e21a40cb514325612b42cb544416e888a119e998d91110cf192588f14b431c4b4cf16e3245d873a568ba9a1023241072052d10b1b2648b49ce929111ca1b21ce6481768c9ce4089d05599220511314224b50409ce26e464535434444f4bca5a234950d10ab2fc6d89996a32442c9f40d41)))))))
(br 152
(br 104
(k 9 17 0x3b88692e5984b97613a19421a518b34d4bf0bf3bc3cc26a8792f42c1944689d04d2143a9ee1ee8f8518a490f2be7b8524f723221e85a5e21a9387b90b47cbb09d8750d68792f13b3dc2e9de25e2ece30b30f72ec8790b10b21e6996a1661765199609d42c1ee9587ba463a83d9a61ee4dc4b50f14942c28c9b88d24a8f9e623e43ccb2fc9f0bb0f30a28ce24d031de49cbf0464ef0ac9e68f9761c63bcb513532c19c40ccb1de5f94e23e16a778e325c47c938a89de32c7193e55812d27c9d2cc2a225c9683b91e5997614516a1d44f94e13e292284a725a59a4e08d16a4b82d4cb1dc12e49cb529c5188f0f323c7b12e29c38c771551d41dc8d1452aa2d43a9492044d4aaa7624cbb04e8810ba5a8ca8aa23c25e24e5aa3613e53c9788f4342d42a92d4657509d21e1968692f07546d3503b93a23d4509d194b33dc19c4b88c93e2a6236318f30974cc2753b0ea4bc958a2a4e12a515192ec559de0bb13a40c8d07519626a7993e2062168d92627a5597e6d824d5d0ba4b462d9505aa664ec6585d51f38c5d4f314d0b5654be8a38ba8183284092aa2a3226e16aca83a93a166a2a1e0bf0f147cf31964eca1a6a2b292852d750bf49c4ec8f85d8ba4b41d440a4e5a88f8bf097a1e9b96f0d91062fd272869a85f8a303a9566c8478e34bc4b5371372e27b8338a30b7ab25f4f71274d49d4950b05f9270853dca30b197e558ad051a6a1b6558bb32c28c6592f1561966d94e0ea1ee498db0979261ee3b91f0f756c398cb1569a832a8a126429661ee12f29c6d8428cb25c478ea0cb36cab0971ec2549a9752041e45f895274b546ccf)
(br 101
(k 9 15 0x1ee4b8b1053c5f42d2505d89346ca791f0b14441d50f14f15a47d2539c49449458a3e43c9f07190d1561ccb11b21d4bf0498ba0824682e84087715433c878928ee39c5f8ea24a2fd452c419e3b8751022ac4b8bea822fc9507b956508c219e36c2b4e71ce4dc8691a0a25697e19e2b4a308f2cc26e6c93e13e508950ea28a0f636cbf26e4940e64a8550ea494e708f9c643c2ec519ce4f85150f13546c1d4e324a678868baa3247c4ed1b3dcb122c33c39c4990a15272846c40a6a49419e8d8e3394ad0bf27c2049509a95a234429561464f46d8ab1d426a8d87e26a2ad3b1e6368368f21845f467833ca903f1b53513446cad04943f1b44346b11e1e45d02e8d61dc33c1857d26a39881254104752c4a713f2762228f811f17c930ee23d1b39c4cd0f17e28e0e324c25c813dc538ab10f10d3dc719ce1265f9b60bca1e8c9b64b8ee2b4538950973dc5fa362163dc8191b23c46c8c8815441cc8f8a6a3236c4b88c9ee15a8583aa369b89b8ab8f746c8f903216558a08db2762fc46d0321607525c174bf1168f9c6678a385390d43c9b817e8595f276878e31564782fd4711e57c53cdb1561b624d3b3dc3dc53a3e07717e23c9fa3629a53d0f12321e9591f07326624c4cc8f0bb18c55a227388790b0db16322c3b88f46c81885845a36718859062accf2c4b5)
(br 103
(br 90
(k 9 15 0xac97565419d3509793e4645d0b313c2b48c8ab36c1268d8ab2327b8818718ba0d3176978db42c0ab5f4510f214e166289268d89b94d46446c559eec688d919236738ef1c64645345d8e347c8121610627c8c89a10211b544e72061682203b92a2a82b47b8be2889991b05143c36d271ee3383397e1115f48f2741e4418bf12a14e1345f4932b412620c4d1ec38d4d1192361945d10a34829c810db1a614e4982e88c90238cb319c2044a90a0d65f81642e87189a5988308325c4e8f610a1cc4187b23255842c6b053d1f236444812324a8409ee25e3dc7b17e4782ac9512620c2e8bf10a12e3d8d230822c8f0bb0db42d4f10b28e29c4bd1b38c26e6d88890323d190db06b23c770e311929c43d372365389d156126718e719c36c7705389d19c22d370fc27c3384e8ee7b820623a321dc216269c63d87b881ab20f2888770f74648f0359c6429661c636c3984e9661e23d84dd0b236126718ba21646c8f04f8ba2cc45a065f8ea1ce19c39c5f06727c4b810b1048ca362e8e306710b38c4dd19134a70a71163b81ce5f8e61ac22c772064a82e9062320a23b83997e2a62ac8309717e718f62361de17e859762fa1dc8c8259068184088fab251ce323cb1)
(k 9 14 0x28a23cdb0511064a8a30f72ac1dc2cd4f46cdb0b328c23c5192a23220cab11b13542c3b81d5754444997ea083b8bf4941cc4085d06523c468468858ba5f83992a548418550ea02e9668582050b20c09a59a369283b855a324a89294611127451d2512506a3a84b5192548f2c40ca598bf2cc2fca34d52736cbf21e40ce5074966a28514bf11e5d85982597e9281ee0ba468811949296610311a6c86906c877234348ca184bf2a413a1c43a96623c1c41cc3893a1d4bf2ac07b8a24e8f61745f875043d351ec194752cc951350e31045f8468208ba2fc1348311e72805e4789a09a7187717e3a80b6358e738c051234408ce1c62e9061c63b81589d0e553c2e881a8a4786a29e0e62b97e3a873106a78f70fc2ac419b22322fce707b11e3b92a589162b40732745586a0ba1c60ba8d9ca5884e8879032367295a11a21e2369a9622754503508186a0ba8d9622b5250358ba274234ad19411126a308e60e65f8770d20c2408ad25428c238518519c65885895623c750a30952743945d08d90f3944e8ea12a548468810311d4652cc20446c93214a7))
(br 105
(k 8 12 0x1662c42cc2ccb10ab17653a561351625990b4941dc95a4602e86727d2b1354942ad232d416296823c611765a8854642740c22048f1163dcbb09d976538254a72c405d2463194e14e4984dca713a4f82885d23cb543c24a4e84789f22c1e64e8ab10a2cca70a7077254b101744d2324f842902274274931372c426ea38ab13a8896a7785389b93a858f72a238c538539113cc29cd927c274931110a22be8587b9262362543dca3a4a798af9111e622c7b2c4bf)
(k 9 16 0xa747c4b84f8b1222778588f343c28a46c55a660aa4f81dc8d1462aca711b4942b48b39c05523c738ef14225a0ee0ee3089743c3bce725439d554cc14553cf701dcaa8f70ea47a9e878e722c0a122c4f8ee25d35046827a9e10d236469de9a85489d27c4a8810815540a616c9d1594d4aa8ea5388784e8e303b9271c639cb327c7b15a15a5383b9de0f64b854420d1b25c7188d94e2e96a6d84984e8859472c473a4a13a1b65886d8f742c13a589261032c48691b0ad24c309ce1ca1949f22c1b623640c5d10342cb111f1ee4e96a11e03a5a8e71031ec7b3dc32a1a3c4329761cc36c7187319c42c7191e5a87b86714f24e3882396a45811c8b0e6174a727c1ec7385a93e13e40c858e72ec5985d8730d66d8208ee1ace30e71cc4e89f11e09546c8687311e6d9161161ce16ce329cb11d42ec07e1166c94942c1b291a367b81628d97628ce708b0ee2c40ee858a88f62365896a0b1067274aaa162ed110338ea538589ce6dabe08309d1ee3987b4d41c48d0ea16342c9391f11f1b293859ac69a86ca4642d1b058cd946cef04b2467190349408e7788d81449d504f70939ee858939b61c647c23819ce355d0308d9b22367b8e30712ec2b4930ea7387b90b09d0ca718b127c8b0169351b4328364651ca4684a8d21c63a94e5582ba5d90b4d42224e9ca1d4274950ac91b12e39c23c41a0658847cf71ce5588193e2b227c4b86112d51c55a1692838c27c8193a468418732ac2e81b8670e628c750f124c2749515215223e46ce52c4a73ccbf)))))
(br 72
(br 103
(br 136
(k 8 17 0xbf0a68975e4b1038c56a72b695916a10b4cc8d8599b605a88b194b33cc2366d9352b2538588ad38d794dc29e12e568bf10b2cc2cce34dd4916f28e176ad88d97e2827184c87996a22d370b309d38ca1a9e778c285395a4e4162788bb53c2f2589c613238c5a93513542cbf0b2a9217e9b8e35651f05191e2ec5586d97eb289908f17e4e8ea2cc5685530a1942cc4a85893a325750ab1662b44c9ca0bb0ef22c46ca73cc18c799b62ac3cc22c8f13a2ec8311b2cc46c46cbf08b565032d519)
(br 104
(k 8 14 0x8f92e22c2d4ab13e28c873bc9f0d628ca185190628a838838db10728cab09691e2ad1f11920e50c8fa365d823cb50b51342ad1f0b6364428a329c1928184d50b09d234a301c88d40c649560c940c23d532ec0d6b591f28e4d51b0a31761466494750c20c4650336cbf0274872ec204ab132234ad1450e310f5153d2824e4ba9191192ba1e6236b1b1e09d3cd59272325250bb22e46c879192064e4428ea2b2174214812d42726c85e4d927a4bcad8ab42c4dc5b4d4b3)
(br 120
(k 8 16 0x14e1024581849514f4d46d93a2149c8464b30411351354751c4d2b24e48f22c1849a90609a47c8908f254998458b345c23e3a847c7528c22c8f06728a4689529cb106513d364589321464d413522c50d5958c51a06272598a4a3638c58cdb103135272b58db43c46c16c3489938c8f91721ea397e2f213922c539792668f91b1412729294920e464ab079a3605d11e0dc2aa06458a18ce20650c598a391e9d89c8ba859a6aac925045a6a10eb2a928f88391b214b5)
(k 9 15 0x10b20e478b3a6e16d22c42d3747c47cb39c650c2ac59c4cc8f4ec564558b540c23d1b0b547c4b45a9c68c89b8999ce2b29691f2367489b8b195646c4dc42cab04d26a8da5a25a71855a6a38ce50ab22c15a71a5a1c68d8838891c62b83a85d8e51748f40c43c8f8e3055a6a5149293d40d6512523e12a1d5191c673af220e47c7185aa062fa40c8f4e412a2d51f14e14e598ae883ab29ba868391b4b449436496a0ea289510726e9a8a192d13747d3d09ea062b29684aa8e514e35e42744d50727a254e90ab0e941c47a721c623640d1f1562064948f07523e5387192a11e46d1703da3e1c6a18ac86323cb5225a106daca51c3a9351190ea2746c88ca36598851431de102274b313220c264bf45c07510a5199225428c5588191e4e8194bf11a254449520f746c46d4f2061b22fd0b1491928c9392cc6106511a20628c9d1351ee11a274e52c64e4b305985f91e4e97616655859847a6e3bc40c8da86649160e31a438d070bb39c38c38c4091e41c5f8b346c654c69794640bf464e30972fab388ca9e1c69282788b41d0302cd25634ca8a18835944b579214b550424a254b316504eac6598798e311e3a8329b61569a93e38c2cc8710625c5589ea3223ce5055a7a4293228623c8d9760b354c2fd1b11b0b31064e85491e5d8234e512512a394b32727187189a97e36cab12d15356440a0613a8c88f88f2ad2511f0811ac4648f1d40ba9692a11b395350e34e4b122c2ac464859c65f450c9294946c11b3646527226a4e93d11b38c8782da325994e1061b67188c91e2cc36d430970812ec20d0b08b46c2ec999562cc0e4e347c23d592fa46c9a8db04b9c62e8f6055274810ca8d88b0f62645f48f12e12e558459c61c6278d60e313c7940c47c3cd1b20638ce71492b22061ee8da4a4e4852d591))))
(br 95
(k 9 17 0x2cc9193e46c16654d1b13d504434d9064a82a489aa3e1922d69aa565589a859c991411d52d1452342823a94532423cb106912d3249195626a1a20a6a0946564918a092526a599b28589789792312f444ab03aa224c848c99216a3851d0b23612d22d230ab4442b4a709d2648738c1325887185993243858a2e3243649194914138c25511256558918b327cef043a221624450b40c22c538f115324640c958d62069e9e20caa291b0751e25985a949222868968a9a2226e4f5031664ea161163c41667890d42c889622a65148d90d2ec0d114e819631ac919561e243460c43aa648c232a496550d4712d12d08b46c8c90e10e2924c8ee15a2c44ca2205d0e5594871622342caa19591d497a0606740cab38cdb03aa1a2f21c6a3a4a24a0ce55a6a1254355915945c495190518bb1792ad1b11938c2327194348c0d66c8bb40c48d175042ac46c4ac8b2467b8919b22ca3dc9908d9168f8b292538c2069a8db2d59109d28e2642ec95a3e132a08594a08ea254e30d945c2ecb5444e7)
(k 9 19 0x1425043dc85514514214a2a823083b87b8ea27c8b1112829a821a46cef684a087791f39c4cd074941463a94e5d82aca72822ad4f46c86886ab221a9c88da32514a70a71de308998918ab29ca188312308720d070833bcb508d94e888a185589d10e13a4f96aa087790727a14ea19165d8204394e929c55828ca74340ee458972ec4c84f83d8ee5a9626d83d8464b517c29c9f21e13a9993d08588f96214e45d3d1193dcf30a723643cdb10a10b36d1104292d3dc4fa8223224a5891f10a1792c4998ea1025d9ce6489995b06d9767b89e93a26a8f9de598a988cab251ca084aa2214ea785041ecb514e59c771569785390e7184ec738739074943bc929e60c271827cef1c622e7383090eb184446491e21c47ce746cbb09f1922b45894e1ce45c236b9a4a1ce1ee958ef27aa08968ef10f1ce298738b11848d97619253966264d907b8e30ee6d8818870d622c2048309f3cc47cab29c42c0c6a32a484ca1a7b87ba161ee4f9b647c819170a293a8784084285d0ea5393508593a4dc274f70d95149f02d92327c9e88123c4d48d84f9024b8a685a8ba1d427d3521c27c47cf72344644653d1c66d9e609e8d68b90b13d47c4f5031c6559660a125a47cf71de6484588128a099a3e4f93a46c17c5148c90713b4349f03910213e2e87523c27c27c8f21c25e9d90d23427d1f3dc7182664a8a327c27c8d09f45cef13d09191e7183248f3bc4b8998ef27cab02f8330b620c12f3dc8525c8111a43c1dc468753bc0ea5350d0855149f0ef13e55883840a8a2ac7194321cdb2ecd1)))
(br 162
(k 9 16 0x10308f274458a71030e72344e97e1592467398a159116464cf22e19e53a7619e12a5d8791172a433c9d19296829c4c853916368bb13ab284688b92a6c84b8628718c72646485b8ef45c36c598b70b331d250c928640c718b329da1284364a95643cd4702e9523253b0af97e2ac59a060db4ec4093a0a942c8d14728449422ca118aae89a94729a5954f0629762a46485da062066c84599e1122542fc6493a50c3642fc648cf40c33c64a76548c216e42c719031665094e06c9666490b20616e364f30b31e65d8c71032fd175841e6628990c510726e6c96e11712e1b26490a2542f26c93259864881116214324d90d9254ab12b1e616e628cf0611321c63cc559b22887b99217d1d21122de71a0e1d28c8749924ac612ec12b3148395633c638959764093a26e17e33ce329e1e68b8494cf17e11e5da1614f1928d9de0db42c62a561de13729eb292b39ca38628bf38c51d031030e538c798b333d190719762fc6790341ca9504116588b30972fc38c5398a1b617e718b321e3cc40c5990b21e6784b4cf2dca9081a8e4e48798e78850cf70f34649585d9662561b27996e2fc6387999e3bc3cc3cccf1924ac31d4740c2325d8f736c40c638255192ece302c52338c5f85399e1566d8b704a8b11067b93e4ad070cf0b110725623c9d2ec2ecc743cd1)
(br 172
(k 9 17 0x719460ea4f8a90a909d36cbf0bf2ac33c6496609d42cb70790672acf338cab1b6548b30ab0e358485038a16464a30429462a52110b1564b81e44d2c4c51030ab42c5498e1b20b123438c858db1764849d2fc1024e98e16e1692746c8e704093a83a824843884b8a32c4c511409f314b308f14316227cf72ec11e598ab39c40c5988f31c2066397e1e677a2e00ba2689510a5496612a5899e10723e4a97631c1ca588648e92741744e9523c4328588f113a3a813a969620d25492a5f82744f9020e21dca91193240a947c738f3146444712c44e44a8f10450ba548c910a208518a91623c820e48c719562054116127c2acf113a102888d26291604a9763485d89d1b2092921214f706922cc5204224628821660a93ccc508b2fcf10690b086a1ee1e65d98a1d481082648314810f28887b8b70f3206678bf1561ca718d92c4a70db21e3cc33d031764d433c5d919034a4a204779430ab1028c95222e9ca8247c33c33d1f17623e274819e63dc214db1ce2fa85a420478f22cccf23e09d1e50b18a2ed1111913a3145187717d40c5d8e71372fc5596216e47c11f1a4f311f40c53d0b33c778c71032fcf12d409f2d429ccf18e23e5b8b31e47184e97613a5584e92a0678bf2745989716a102458f22ac5d96212d2a62ac7197610b1e641c6d8e32ec47cbf1564e8858e331d690518f723c5bcb09761622d53709538c27cc74e419e204b51c617e4e9e219e2fc7189d13d0aa13a9a84e879494b1364d1)
(br 182
(k 9 16 0x45ca097625a548a10bb36425c5d9a24a8c70a717e162156689762244c8a91420ea0d6284d131d6513711f2acc913b0ab5943649cac22821e64c8a74a4788b12421b228c58a2212a1d4a131429c568b095231c284569162725882b4a95041b2284c70c72826293272842d410891a281867877584788b115b28e9c91f1ce0f14e4639421b6285212d431c5d8d90c90c22ca588a11651031de5fa2e16528c204bb29c752928890713d292a7a3e264508d94a42ed390a148442c6c9650ab5247384ea22a08408a11622728894e0a92cc39cbb1de1764f4f313d31d173141761764b86d97e0cf124ad1b231c508ea688464cf12d42ca38bf14210b2848c9212526d840850a062f2204a4b428f8538bf0db23247cbb0db2cc818ef0db31c7705d92b50433d3923e2c447d2139cb5048d790ab08140d41594a48629422f2152a081c4b11d450a5a1075045391727216a50ac2165504504811928c92108104e97e5884e94e11e648638a71664c8a109922e29c45d2128214e27549315113942d06da822042e92104792a1945393a1d429cad08b12a1651763295a0ba08e6d95213a3a82a5411167297e04c9ca1d4ad1522ec5588b31c1564e83a8959768b88b0bb29cc90459171072ac4ed0b5044c8a088b88b2a5290ab2844f4a703ccab4f4f10a917614eb08a14e42fc538979768898a20623e79841c8f99e484bb1560cf3c4a098a24642cbf02095242c2ec4e8ab08597e638c22864088190b1d2908b39433c4504c51426d96a348568b31760bb314518648e31b633c5f93a2cc1d4409162b5410bb0951422b48b394162728a15742cc314bb0e72fc40c6298e8b8558ad1621562b45892a2cc1d4a11b2688818db0b112d36c7714939c18a6d9420db184314810f24e42249c9e20d63a48fa42284692d455)
(br 202
(k 9 16 0x9a84d4b2af22f2a6a224f42ad2508518a408a68b51c68c8b48b54a42d2928b53c414e648bb16a16a3dd5d0bb5e42d5290b553414e3a86490a2844aa7a908628718a93153b13b42c2fd030c52852505d8c918a9290a25417e3245ba4a3a450a6a10a0f34a49e98a11e2864f90f2ec40c8897e5389e92b17e3bc79a2e23221e4653b2424d433d110cf40cb558422c16e20cc512e2d4db1c61de12d3bcdb21640c25c830b296e7199e08ca460d6798ef10638cc52ce1ca478d92ac18a9b88f0e515a718ef31c1c691871a2224619c459352ac25c4596e15664896871a224f494850d1133c44456a1608a19e5a8e540cdb2fc2b439c40d1b09e9cebf97e24a5fc9e91e20627650c819b62ae50d230bf18a45a0e21645c50c2d5232c616a81a0eb384e83392f11924a4784a9123088d916718858e72a640c7b8e34acbb5040e91125d8c9274214a316636410a9e89d8894646c891a226292e6496628c5f86493a254504ad0bf18a58864942192bc8568c71622ec5f93e4584f4a1aea1b24b4788c95e4ab9022dc41c859b22b43ccc90f32842fd035842b458a3216e4841925888e2047896111f21650c5d93e13e628365032162dc6d942b486c85b83485325a4485b9b24e8628b32144686c95a044a3619e83ade64a82928598778a197617610a4b9666289197e2dc40cad8b331d1716117e2fe5847992b4844d4a191f222ba88faf21854dcb09434a440cb0a321e623e50c8899e2cc444e71b616636ca10891625da9a11153450a5a0c20d63a45d8bf18a34a825a85d53d0bb2824a8b50b54642cc5b8c91b692838c6ca82b484a92f0950b11922389f5a42b4bca822d4baa5a0854f55d06caae56c276858d913b41d6112b2ae56d1f0e323e888445752d2bc85e52d2224f46c8b35053534455)
(k 8 14 0x3dd1b0cf0a92fc1e25f8672d4639b608136c36c2a45a97e8d8a0a7629cbb05a8ad282969112dc648c736c5044acbf13b4848897628436c858314558b736cf719e0c245c4687395233c5397611b36cc720d630558a731422cbf05f9b65b86d894a9e575410c5585072b65d89b98e18a2ecad9ce1b677a4619e1522acc711111f22c39d352465f8358e911e29c9591f2ec2ac8794f18e42c5e4b399e2421323589e90b59c42ce92fc5854736d030a912b3145e4e50bf29c2825499e1412fc568b7222284539321ca2642eca761c314314bb14e458504548f12645088b04597e5386d97608b274444993154f11f12e2ec4c8b29350ad11e2654123e5f8274f12822ec504a913262a4a7180ecbc91f2c238cbb1420e323c33c6b11147c958a12dc23e5d8a9142558918a09b633c5b894942142538718a913e33cf11411c65d82ed652ea8898a12b314778788ab47c47cbb2d4f3))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000010040085000000000000000000000000001, 0x4b0018490000000000000000000000000) :=
(br 132
(k 8 18 0x42c9b8195850aa83ea3e1264a9431763a8650656155305b88f54c43cb926e12f27a519765296612f2628784c4b7ace2aaaea4618622c48cb347c5584c452a465d8879231551868faa62ba5ecba90e2642ba9e97150d1f28227a9692914315548d311231769b8a1931052976a9a4e718a092d27e49c94827d750b1aba5d4a52a64fc255554c42ea51d670955543353f4dd0b13d1434c44f51f1314fc48d3746cc70598999769b94b14d46c4dd4f2861ae1ae55835d1b2ec5994b11b1762b2528d71a95d4205654cd3d45c2e2ca85d0ab1cc31c8792d26e28611aaa8a09552645c8ab49c59cb8a3671846c952ec2044dc938a8a364b4a692a1958513d23650496851ce313e9b91725eba8565272962dc9b85d9272969685ba3e24e5c827a9b9312ec5b8b92ea8d94a7785bc42d272962aa5f8a308d179294bb4dc5748d89f14a4cd3109b30c1669190b1230ee6189497e1292b4bb47ce5)
(br 147
(br 97
(k 8 12 0x5745342e93926a8f84891f22e40d5b1030ba40c478ba4a82e8a5136728a98c74e45a53515d48d310558ee2b64787290f25e4d91f1032fc31c4d4b32ba71a0217e22e206b2a664fc31c831172ca5784a8b3102628594c513625e4885f93a166529ca8c8a98e310f18e6691f07712e26c87a962fc2fc4a8cd2bd2b09513625ca584c9461325888f99a19a25c5884c91a23625c951430ab4bc8f9221ae5189e0b350c564e31032c450d1b296334334a323c2ac5184a9320ce628b3067274274832fc56c3392b2bd0d)
(k 9 18 0xc130a1e49a83349f4ac12227cc11728184f8d71032fc5d9ca13e0952ece526a2ccaf04881ec3a887245411465f8a50a512f12d2860ee204ef2c43bc2cce526a52a821225f9761431ca46d2f0ad52c5f98e1ca12210e4a8b294aa098a1351022fd4121a668c212a5b4305652aa10b1c65991554c2da58858a2a55438ca50751c6628bf3bc12a2cd372329f8254bf0812c466a560b71651e4aa97217e1e4e317628ca512a0a3204479623341e4b758c0bf244b112e10e518b71726082dcb34fc4c5295744dc52c9f16e15e6095d0bb294e504f9760912c45197e2e50d0cd10305f3ccbb0bb38c504aa94d2cc434798f620630a454ef12a1de4f8b2a1a5185f8439720ea17e718b721a5182942749521c94895a2a3ccb107922a4fccd20c1c64a82e4ef6145550d0bb3942fd2b2bc0953cc9f0bb15325a55472966438b294a2b22b24aa9a62859885a062ec2cc81aa652c10b54cb33cc176819ca29695abea78798c28e527230aa696630a3955d0c126e14a7289d14d38d030a095d6443344ea9a13a5f94b4ad331f42442aa5051509b90e4a4e50e3254b32561ca4ac4a95e1224f84ac9109123cab0950795645592f09b28c26c690ad13614a43c568919ca5990e2360ea7192b2bcc70ac93623c8f89b9552565987d2dc434979ae12e1c625d2f15626c2145592a12a5282544b88114f26e7292f2cc4d89f21cc5086a722ba12d26c4889f4344e5035944344898a0c89394347510a5042f28691b20638c42b2a564c2aaa252202aea2a0578d2968478e31f4555592ba143256ca96d0faa092a5f8a08ca94d22a4a84a979272c289f8795745750d334990671330aba56a9895ab653c59499a865d94b0bb28615695a360bf50d2309d0c71068c8ab40c3bc3bcab1ae2865d9e60bb4645588c94d56ca785fa0217e2e52b12b12b31d4b1435642ed0d2cd17))
(br 107
(br 167
(k 7 12 0x2662fc9322ccd4bc8692a60c5f93d10e5d89b14326617e2ccbb0cd43d0b15328c29c5d93513211e8b885a6622e5c8478b90bf4dd3109b99a25449a561263145c899435030c127a2524acaf16623e518519722dc1374ad3322e13e25657916172818a3334f3)
(k 9 17 0x22e09943c43c5c9862bc55a565045f8cd0934f43a89e9022ac47cc34acbb14321e4dca085f97685854c57a5647c9b9e60850bb2955305789492e959671464f82bc43d534ac3cd372545bc1644f49b92a578618f25d5170bb14672a6612b22c644388388389510c3534a09569592a14a30c4ac5f8ad12a458a316429c9789ba2e54c519020ab15e628a315328628cbb0732e4ef051aca3225d8a090a7289792d0a34dd0d46c55c30d2b0a71722fd330e54e4be82956726ea98a6a1a0c523c5fa368184a827d1518a1832b4b39751227285992a9988189ba7e47c8590f05791a156a08ad46c8b0b31161769b91b17252855cf31562ec4f93318f4ac59827cf340ca7053a362944ac2951b2ac46c8191e4a45c84a92f434c34c446c3bd5311f3948185788f15328c4d44aa6e43428d1b0a52e5750b310e20643cc303bcaf46ca308742d6711714330c21e5985da2e9981ccc30952cc1ccbb0a9b224085d8790a52ccb91334dd2b0810851764593f26a1821025d8c52541cc504b71362ecef46d3d051a3e08b45cbb21606750419d3f2861ccab89993154d032fc2ba434408a7282959330958e626aa990d2544fc8f93e0af17699a2e23221a9591b053a7e9ba0666aee1de47c12b186458a32545789f96614a5b8b7937206608b95d4236256558a99664a8438a740c07329cef28c27d0b59c26c24c5d84aa8221e6189907329c9fa562bc5188f85da3299829cef17608528c4c9ca4348b8538ab4ac4ac4a9860c5434779368da5e0ee1164bc8f90f4aca985793e1761912ed2b1e68b879a7e23645c85a1a14e26e4f8bb26a8199a0bb40c598818bb22c40d4108b3cc5c43bd35077916b595325614e8184a9995051b0ab11b40c9f82e8948f2958879666181e457a563cc3bc29c7795310239a3640c669321762cc8d81ccc315621e3b8934ad334f563))
(br 152
(br 97
(k 8 14 0x478ba11a2ce4fc2ad35174454c746c11612a57a563989fa7213c4b96f1cc1169a8ba0735acb7855a364a82d22e8bb46ce514d0e6564c716f4e51f17115686855872a1a0c64a824d1b31c59a5e0a694ab3831c9496646d3f1162ba16631d710c64a52b07318e9a86392a0ba72a1e18e2bc628a304198e1dc31d1f5345748783c9535c44a96643412a639ca2ba94a4612f2ac4782acb9a7e0e512255a5e5983189b56c25e558558be3cca6a56067116244c51622e4bf0c743d03)
(k 9 16 0xab1822ec9516e2c52b05d95e7282552b3341221c6b897e8181628a9751ca0e51d4bf153314912cc5c8558a51750ae9764aa5640c294e509fa066685587526a6382cc932ec4b94a21411e33aba16224c528c511b14a3149f8451d4254ad10a4d82b523123176529ca2ba0e61761cc752fc6288d99a48a823083349104530429e4d82c4aaaa63989988d4acaf17e8d8588cd23c9504aaaa2345908d12226ce50e5095314a51721ca868468b121a2e429a27e7992b2e4a983c9c6394a504bcbb0f2588e526c66aba3e85283045d922334578ba1e62ae26a9ba3642c73095a6a26a8193e12a4dcaba460c12442fd2315e27ce505f93615617e4f9821f44284d90d25427cad04990b31c7194a1362564357517540c1064f8bf4d4cd57443c489350ab17627cc118e0ca23e398558ea26cbf0911266284d95a2564ad4d3bd1b2a651c879372ec3153912e57a6a1f45889515a26c2bca30c727c47c7796612a628ab29418a2c50d2ba09311a2957525428c0be20c912ac4a8a51622bc56a6a66ad61e6252959372460bf2c42969a8acaaa60922071a9640cc15d41591032fce52c4ba93613e2bc5d8b715a26a5899a15e27c4a98a0a331c2c4639c64dc2bc9a88f18e66859aea12a12aba98a52a9e4585c84d4b91162cd29086a526688d92218a4d85d81749113e6089a8b112a6689a9723188d94a0bb2342725d8850e62e4a505f05d12a2147311648840c852364d9561de3047284a98a18a4d87792b2bc0818f252955574b9040c5e54b13e3c972245353cca7))
(br 102
(k 9 19 0x3cc2943e8995c4a08ca843c99534a88578ea13229c9f2824a89484caa25048113723650c2bc25c7717e29d2b0a51569592a17e4591f28627a5048127261835845a361dc53857a8647cbb45c21645aba11f2869e8b8a5e1752d2a6a5613d28695a2e22e94895a7212aa0885aba63825e9e94e256619172864645e53708b186a68a19370bf4649ea66116256a8aba1752544bd5d5050316b2f230c9491725e15115e62a720eaaea1a2060e343c5d8f313f40c43c9fa669e84f84ccb920448c3cd172553715d09f4fc3cc5da2e8f88b8a8a464dc97862a7286ab24d426a14e1e5035d416d0f12e206434a31032662065388fa6a0b72644ba1aa8826ca709317e858f34fc1e445d0331c1571f4f326a4fc869170e331caf12b2062bc8f90d22e21a3e9762562567990b0bb246868246ab9768b8919571854e48b8919766385785f89f42d3f14d26e3148c89ba461324650d10d4d50322d4f14309f47c21d3d07d0bb13321e3993e09526c5584f8e65784a94318a49a5613e256538c623c2664ac9f1dc0fa4cc9f20407d17d2b12b27c4ad1f11e4585384f97611e8f847c8cade3b84795e8b84f8af13723e4acab4fc38c53ca70830e612a1cc9a94e12b27c8b55c29c55a7e14e2e50f13718647a061c646c9b8534b894a2042955d10622eb2a865d423c8bb0a0c323c958e31062c841a6a1325349493923250c22d4f11b5048b98a13d2942554d14d31427aae94d27245d8513d5d49aa3e6384591709126a2144a89929c6388b89aaa24ac9f8ee12a4d4af11e574ac827c8309f26c578a711e9482ed1f0a74d53943563)
(k 9 15 0x58c26d6f0e5095434bb07b13631c5da2a0ea9fa4605da5a71872a521169aa1e2a64d472a6617e2540fa5f8952ec97a5626e4f49f96f0b117e95891a868b838d230c54a49c93510f1234f429d172ec2ed330c527e959e613e1de16448c4a49f0a52cc2c52b61410e968b2a52409031f486859a6a2564bc9e897966256ad8f320620625659a9620610e798f68b843cef256162294b312b434af85992345c4bc9a9172ea55462a060f62563984da1e2bc5d8779467994e27e29e554ef15d40c40c9fa660f324677843877a462469b93340ca709194e868538b30f312e27a8184295631c19cbb2944f479aca022a7ac298a43517564b91030a7236b3833ab621a31ce31332b629d3f059a5ea182ad030bb17c33a364fc29c49a061c663a5e9588d83f22eb792a1f44ad672aa43422d5b09ca56599431392562cd1909596721a8d9c65788d8ad94345c2969692927250d0d12f40c8f11916718e9e831d3d14b2cc31c9aaaa7184d51b25e26c4bd4b22ea180f29494e17c46c9504c893266598ce26c4584c98e2bd2b43c10e8d843826a71a5eb789aa7a5d89585b85b0f659a1e4fc0fc2f82b16e4589991e13d2564c88311a2e44a89595610e4e88d91e6387290d11e2026394328d1f08798e27e136166272a198e2869fa1e246998b385da1e22d171672b62fd034f42ac5d94b09198e43cb32ce2962ed1709e9169fa3e3944f45555315340c4f4c71155742fc2fd2320628687863a3e18e22aa99174bc950c721e40c8b9ca8089492d27208b2fd3f25e2868b82652f40d0d564c3))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, true), (100, false), (103, false), (115, true), (108, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1.result
