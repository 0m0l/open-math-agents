import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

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




set_option maxHeartbeats 8000000 in
private theorem x88_h3_0 : ClosedState 87 238 (0xc180000000000000000000, 0x40000000000000002600000000000000000000) :=
(br 69
(k 6 15 0x990ca1cc3f84d9b64441fc710190361442381708a378438ba2041444085d20c114850c50fe3f43c91210210e3f91a1aa1ec1ec4483625ca9)
(k 8 21 0x25c510571141c8698971d41bc4b8339321ac3183786726c10c308a91d41c44c8c90c6398fa06614c3187307521426c2b8730de3e87109b2a47708190d2647c80649912e348850d30d216c4b8ea3c88984d22211c1f4238e21bc3a8fe0d508e1a47089231c7c9150ea0c61e4389e210a718899290f21a4388e60d211c3b04321a2a41d8731aa1d47720c434268430f11ac5487f06912e4943787104e328f90750fe398f606e1ec258378f20ce1b43a87f0961ec5b1070f21dc731150be1cc690388e63e82d8378e61e49b03b8751cc7588a8b61e48790606e1342d8792a481083071152408858450f23443882e2e87284311b1ac2e82985b03620c4918e4541e4358450b62b83c85d08a548548450fe409122260cc2086592e16c1cc9390618645c4c8d20e244c408fa10212c2e9524383186284d0ea428570b61848d87f0418853e4408e60b618c1843fa260c616c410ba5482d88321c8d))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_1 : ClosedState 87 238 (0xd080000000000000000000, 0x40000000000000002700000000000000000000) :=
(br 77
(k 6 12 0xfe1b41ec7507b1c40ea3f8ee1e4194148fa08a1e42d90222a11c3b8750f21f4830490ea4288288522c2041d48287704c99)
(k 8 19 0x7632c0d8710a60d235c3a9260f61cc0c41f9112747d01ed110e64b8ee0d225c7907707e18c3c83b8690f49387d8378931d44d01ba3e1143b8470ea1f47120c0ee135130670e64e8370418292741b8f61942746f09d16c0fc3a8371c41ac7920411c1f82c86f12c298430b618c3983a85d0763d81ac4d07a184888208e2418299260f21bc811fc0d610c298290f620c9d1be16c11c358e21e48907d0d211c18c3e8f223e11c6e9061cc11d052140864183d08e1443c84f0b22141e47b05916c4b90e0f212c7086308a1841d44287d0be1cd0110e1a61641cc6f16c1343c90246849818c3c83547c8497a0922183281b0322c82d8630f21c42e8de1ec1ec850e321c1e48922c1ec1fc3d9ba0a61ed1508b0de838148148de4080b6098530c61cc458520cc9707b1112121cc1927499))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_2 : ClosedState 87 238 (0xc080000000000000000000, 0x400000000000000037503d3000000000000000) :=
(br 63
(k 7 14 0x2e4208228411b43ec4a8410411142388391f07e0de20c451ac7103189b2546a84502d8d611c710ee2c86084909b0e22c8ba166114838590b71c43a43b8e108a368c20651063543784747c26c45049174324308d61dc7d07d0ba16c20c3e8d626c6902287125418c5d0951343b45b1d424a1d4c11c20633c45905d1c23491106506341c18ceb04b0b618c5d1848d)
(k 8 19 0x19c36c972064542d82d8c606925444c36c6903314436c610f32261345b234730499822e44342692a0e61541c85123422224c2487309a16c2385d1b44686318426c468951a2349060490be1746484b8690e64549520c6b10905712a24c24c970e616c15c398931848d04d1151ac498848931841ac9720c0de16c8d1063ec35936388398b91a206d0e68d9260e64a819d1b2342345907312a10c3582a90624c3042889516c690671263882cc930ce126938730c6126368c204d2e47087126c254848591261a41a47125c7501bc3890b0764984319614c970da09714c1d833086308630ce1261c47d83b1cc10c1d8490e64183c41886525c418328e624e308431ac3448a86d0d22121b47126c7d06492e16445c818592341a48f90d09a136464398d64a88786712a25c7509523e05c2c89b1063881ac1d8530e64b89b1f477))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_3 : ClosedState 87 238 (0xc080000000000000000000, 0x400000000000000037503d2000000000000000) :=
(br 60
(k 7 14 0x25205d1fc8192b11a1846304102a3541a4951ac1d23cc128671fc7889516c16c958d909a0711f42a8d61fc2e83e86d0fe3486126c0ae4a8611cc1661f47f10711f11c328d61344d83f8c2418234348c60fe2d8918631d606c2d9061cc49c378d61c633c3587f26c750d106e1bc2a88d06b1c497)
x88_h3_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_4 : ClosedState 87 238 (0xc080000000000000000000, 0x400000000000000037503d0000000000000000) :=
(br 61
(k 6 15 0x26d2906e44c3184a46881a19c318fa0834944b83b96e3882286112e12e388ea1260be3887516c24c5990b0861843684d0ea16c3286304f12e388b217a1343185b8e21d4768fe0ce0c24d81b9060be3883092e1bc79)
x88_h3_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_5 : ClosedState 87 238 (0xc080000000000000000000, 0x400000000000000037103d0000000000000000) :=
(br 78
(k 7 16 0xba41c6b85b0218a2082194188d6164348610e24447d0130461cc10cd10931c4164388951ac34c2a8b61a44b8349c23a814c379720ba3882e42c9e2384888ea1a47f03887f1ac4b8730b60ce309111e40e62880b8c21043c84906b0ba388248b6418888f112a1cc14c2e84920c254711dc1ac368750ee4348587f0b30751ac3b85f19c7b)
x88_h3_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_6 : ClosedState 87 238 (0xc080000000000000000000, 0x400000000000000037103c0000000000000000) :=
(br 64
(k 8 19 0x11506e0b2174258371fc13c3f83718432c790e61a61ac670258fe10c278670e64541b91a0d611413c7906e0e21146d03b1262543a8fe0960dc611341643986f1dc4a41d84f0fe09e398590860e61fc930e522a17c6b1a41bc1dc5707f11a208eb06b20c1fc1fc3d09a234418951243885d0ce0661f8868e90d61644a9260b22882f8231da1cc1b8ea19e1d46d16c13c8491511b0d24241e9151fc454348831e41142d9090f23083c8da4d83943c8be0dc9286722a174768218ee3d82e8f306a1061ac2d89219c16c2598e0920be3485104616c3a8de06a12616c490ce308338f60d216c5907b1dc9d)
x88_h3_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_7 : ClosedState 87 238 (0xc080000000000000000000, 0x40000000000000003710380000000000000000) :=
(br 66
(k 8 18 0x7310626c1cc1cc41a1e1f41f46f0aa288688451041bc11c2f8fa1a620c551c4344388411821545901c98207c248570ca192234711841063042589b10c17d1b0e6184690cf0b312619439a1e1a44a4470198c14a43984b1bc81051102164124318571843884f0d23a84684d07315c308248810e626c2b8ea3c8194610620e4208208751641b8690690de4084d0c60ea3c8f61923048d82587b1643283a8571a41d4790931c41242185718420c3d87503e1a42b8c60a21d82a8690f24689525c0cb1445f072192228d70ee0f23a8690731a61bc34843096408688811f21a43c87f1ec9d)
x88_h3_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_8 : ClosedState 87 238 (0x9480000000000000000000, 0x400000000000000063314c0000000000000000) :=
(br 23
(k 5 8 0x1d4512020ba1883c84f12e064710890c625c4189337c2241943e9163e40c89302d20c49)
(k 8 20 0x7704587312e03c490730a20be1dc5b0961542d0670833542a88206f0fe588d10fa1d4274248a22043d08c16c0c2148730aa2980c8bd0c63d82d8ba19c08c338921d82044b85a1020c2298521044143e86b0b21e89e0ba1c416c4188b0b41742d8550820ba1044087a11414831893116248460921743b11c174268450820122482d0520ea0b4308410a22983a8f621810224c653141942084d0b241808cc50b21ac7105f0e61e42043d0670c21243b1f4144228470f20a41683b2243f03598a0f61242990607b3f4770d12243904442e85219c169be04900a118298523880f4028460a43e8f60640521ec8900920c459961b85b8dd04b8531122785a1021dc689fe1ba0647b06b0ba104308860e21dc418b21a81c224c490ce4482d0cb1f4224770651c6224659061988483d8732040d43d81a8060fc2487120c18c3982487120c7d0fe22c032448830e24983e83a82d01e3887725c31))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_9 : ClosedState 87 238 (0x9080000000000000000000, 0x400000000000000067316d0800000000000000) :=
(br 65
(k 8 19 0x8f81ec4b83f1547903d9720d4248ff07e3684d01a8491b42a8610d61345904b8f207a1b81b89316c268ca0f61820fc3d8da318918228371941e81e8b60723184d04d164750bd03d2240f46d0331d41b43a89a3f86f84d0278fd12412c530f6368318ea3783647c8c23044982c89a3483581687548c7383a8650aa1044b8d2164710164fd0fc2481383d1ec2245302d08212c738551c49d07b0760fe1946b11125c208d111106a14c9d0318f23243d8e23e8124e318242c1c5030753ec73)
(k 8 18 0x2e41b42a8610c605e174650b24b82745f06724c2185304f06a1745b0820a6082628d7067144238591bc42c4b8931ac34c4e85b0de1447b04f0f60d62746f0930be1ac6d1848904304516c358328b90a21a4359260be164358971ec4e8ea0d623a0ec298470d64481d4c50d64b84b8751647106b0308d60ec2d8338f64484641991217c3187b0671ac970b20332242c89327425c318e23c82f8c50f645c388628358e21d4971cc2f4308c522e0ba1a432c2e8410d24e8d62224842d8198d6464618432242245902082d0ea918730d2388fe1a21cc4b84e87312e1880de1e8be3244b8731ec2321e49d0e6388410350da10c3985705a1a41cc3587b25c448c20e62e8630630f61cc2f8b216216232c338534941143aa220f22e8711fc7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_10 : ClosedState 87 238 (0x9080000000000000000000, 0x400000000000000067316d0000000000000000) :=
(br 59
(k 7 16 0x5f1ae2dc3d48b9270c21e42a92e1a41e47d07b04d0f216c3186b25c198ca0aa1e4268650350924e90613a2f49582d07210c0ce174791947f02b9121a43c89d0fa1fc418b2106314238591c40b2194c107f4947303282d0de124971231121343884920c20c9d0b21fc75)
x88_h3_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_11 : ClosedState 87 238 (0x9080000000000000000000, 0x400000000000000067314d0000000000000000) :=
(br 69
(k 7 15 0x1ec3583d8c20923785d09a12e07b1941ea361542e8f209208e35c6511912e3587311b1647503d8ca348324328923e80ba628f50ea4b82f85516c1d44707514425c650e71bc3c818c493743243487d1fc7106507e1c43983a84d0e606a3083d46c44c3191112483)
x88_h3_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_12 : ClosedState 87 238 (0x9080000000000000000000, 0x400000000000000067314c0000000000000000) :=
(br 64
(k 7 15 0x1262e5171c21342ec908372240bc3c8ee1c40fc398fa02687124c5f0e61e41b8ea0371d44447d20c1e44184d0862421e46f0e23580be629131061c51709e0920fc2e8ea0861946b16c17c3988c84b224268710790de3582f8731dc7183d8491aa4193a04488a3589d0ba1343a8218ee1c47f)
x88_h3_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_13 : ClosedState 87 238 (0x9080000000000000000000, 0x400000000000000063314c0000000000000000) :=
(br 82
x88_h3_8
x88_h3_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_14 : ClosedState 87 238 (0x9080000000000000000000, 0x40000000000000006331440000000000000000) :=
(br 67
(k 6 12 0x97097314448b904511c1142e8a21121c47911b0923541a9070751c4830608350924183c8ee12e224124831ac5b0350921122e8712040f2389070fa4588d86887d1120c823083354a5)
x88_h3_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_15 : ClosedState 87 238 (0x9080000000000000000000, 0x40000000000000006331400000000000000000) :=
(br 66
(k 7 16 0x1c4729a622e414118d71bc1bc690661a613a3783306f0663c8fa20a23844c7b98a35c828274b11a213a388731f41d44720c32c32c7d03f0fe4482484b1961ec8329408312c1886517c19c790fa2943987f1dc32c528650711242081986f14a0de20c493dc6081324e0de20c52a360821750922c0cc2385107220c194238831a4698b208e40887)
x88_h3_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_16 : ClosedState 87 238 (0x8580000000000000000000, 0x40000000000000007200018000000000000000) :=
(br 65
(k 6 14 0x3709212e0b46d0aa0721b40c8550e2278368b61d21c47302287d25c3990309e3c83a8790861243984ba1a428428f923408a4b85b0e61e4870d520e0b43982283e45889)
(k 8 19 0xba2f81f0de06407c148358320c225c250ce0ce174730f903e0246992905242417c69244750910970be6a83b0da122338f206d18c0ac2b8de0ae338298e620e3dc5f0630de1cc338f24282282b0ce0b61ac1288c84307c3e4048c64b8950510d219c2e8951cc1227c8592523a825c450be428868630e619c908f23b8898690361e4398209222143683486b122338f602502e2f86f05219c1bc3392a1ac4043583125c328928851cc344938671d42144a8310971cc328ee0921ac328f63e83391324e05c6283da1622205c7d21c424279152420821ec8503b87b0a6428fa0763c83281903102e2b8ce4483d8170650ae154690631120e417c7d3241ec3c9aa21a0ec29a22236092318530ba359160e21843286910a18c0a61283b1bc10c2b8ce09216c730df1f63b8818491f42143986d22c13c858350aa438195212248d))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_17 : ClosedState 87 238 (0x8580000000000000000000, 0x40000000000000007200008000000000000000) :=
(br 64
(k 6 14 0x25c5b8654441950707324e234368e218a3d81281903617c3b90719c1c40d87b03219c6902b08e1bc1c8728491c46b0430ee25c3382b0961bc3d87485f1cc8507b10a4448b0711aa19c8390e0b612489)
x88_h3_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_18 : ClosedState 87 238 (0x8580000000000000000000, 0x40000000000000007200000000000000000000) :=
(br 63
(k 7 16 0xbb4a40ae19521212298848b606446c0c90709219c630e30d20640d8d60493a431c698e23047304119a1343687d8ce3d88f81f1a60e4830d50f6458909290f60ee3984906f44c1148321441c458830651ec14c3d883214890350aa22487)
x88_h3_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_19 : ClosedState 87 238 (0x8180400000000000000000, 0x40000000000000007600000000000000000000) :=
(br 68
(k 5 9 0x1dc4842d8570ee17c6d02507a0cc438fe1d641c1d82285f1942b8c222637c2785d09a21c67)
(k 8 21 0x10522a2146d0e24583684321a08a3286912a2f88c871119092368248d208615c388b63388b8c50d231819c458910da135150bb4944283398a10c2c8818592546f06312a1bc0ec3189b19c7d02d856154228c512a0b21342a88512a3785d85b09611c6705b25214c34c45053164650cb06644c2584d12a3181b8fb05912a2a8da08618c648d23f83e83b2524741a440c38a2a0ac9b07f2cc2985f1cc0b62647f0c61bc3382d8e60b64143786346c9087c82707227818c3f92a2449086f10417c2d86316410c3183309e4289b1d41644a87311b1361a44aa42242354319290e63f816cdb24209c378ea2260ec41c5d12a868ee22622c8781f85310a198c903509214c3d19a19a22c388b210a46c3889e1f21cc458ba418378148bb0ae3141246f1cc2d82585b1061cc6d03b07210c1b85b19c1242e88522c12c1d88b0e60ce2d8fe4081145316611c3a88787d1221d90b11f2522a81fd150b2254158d220c87))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_20 : ClosedState 87 238 (0x8180020000000000000000, 0x40000000000000007600780000000000000000) :=
(br 62
(k 6 18 0x1e83790a49c3485d09e1f230817845102248888da2222a8348610be4b84b87b10a198669151ac34c188551d41543086d1c62049b0e208517c8f8750ba398228630d217479)
(k 8 18 0x49c5b03d05a3084b83d0c22c8464611022680f4b510f1344a8d20b60f42482d8960b42f83146b0b20f4248951a45d02d8c61347511512e1c239c3a9660921843588a0641788a89716c11c2489a22a25c631b40a21a46d0b21d41b45d1024d88888386912442c2d8ba1845502587518c2085903d8820b45d0aa06a1644a85117c39c8c8da0a21142a85d0b21b43093622e1d46f21405a3086f0851362c84290d1d418c2d86f0d61d45503d1a418c1b8da02d4143a82f08a2544d1fc0ea2d4429623a42e84b8690aa0c225c5b0fe358e207e19a2550b0323244a48a84a8be1744d04d26c1dc6a85d1c4174168770952162f90a3980f6214412461a41d0690ba215190318691043911510a4945502f0dc4548d8b616a0dc3081a8aa2f8428cd26c1847712507e1241d4850ba3987111124a124388951fc79))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_21 : ClosedState 87 238 (0x8180000000000000000000, 0x400000000000000076007bf200000000000000) :=
(br 58
(k 7 17 0x5c8c70d20721a4184219324a8be05d16c0f44a8a604c4a41b05610c4c8ee08a1821a41a87117c2e88a92a0b64b8ae0dd12e34c9505b2442445d19c20a3fc9512e0e43543385b174630690512444b8199320a625c4106d12e244598be3580be368310c24a8551640cc14c5f0ce15c0562e84d0e20e4632140b61ac950a61724884a8c60a618c851bc02c358690ca0fc1dc828632149b)
(k 8 14 0x168369920ba3146f10705e1749b0c90ba2f812a3492207a334168c21640dc4b89912a328348990611324a8ba0ca2444a8aa12e3f46d02892a12e2283b0c20c22645d1210d626465095154670450760de0ec9705f0360ec950690761584b05d0ae318991c42d4168450ca0f49b1dc0d70ae26c2a897114770450ca1221744d8951b46309b0aa3884b85d0971b425c6504b136738471110ba2a82b8951c45f02e8450ec38c308530c62644d89e2521343189b1322a85719c08a1945305f0da218299320a6158330961221dc6b913166318571bc85))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_22 : ClosedState 87 238 (0x8180000000000000000000, 0x400000000000000076007bf000000000000000) :=
(br 57
(k 5 8 0x4042e82f8de0ba1b41b4650c20c61c44c92a3b86384c90717c17c838e31d4850d108615c9b)
x88_h3_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_23 : ClosedState 87 238 (0x8180000000000000000000, 0x400000000000000076007be000000000000000) :=
(br 60
(k 8 18 0x561244112a35812a228822646704c8d625c3303b0660e42b8991dc48c3884c92a2d80cc6b0ae0e46302292a244368b10911a44c8de11912a25c4c8d612e254630339222645b06312e16c6f1d408a3785903b2644b8650ea3086a8670da0e23549926c1ba1bc9716a1ce0ec258330b61bc990950723b89b06324446c4c8d22f825c4b0b60ec25c631363f45d0330ce0962f8570570e20e42589518c1d4198de21a19c9b2141c42f88a8590de4a82551d19a0cc1e90a0ba1943a8cd25c73)
x88_h3_22)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_24 : ClosedState 87 238 (0x8180000000000000000000, 0x400000000000000076007ba000000000000000) :=
(br 62
(k 8 18 0x1321b43281244ca3e35c298450488860cc4a8531746f0428971ee33c5303b2640cc950450ba0e44c8862f80f26a8910b42dc450cb17c0941f8651322e8d60eb07c168728310ec2cc571322421ac6524631805c4503f17c0d42b8ba2446707902d0ba3582185315c2645f0450be338631a414c3092109122a154228951ac12e07c2a8951ac1ac5315c14c670f70620f24c8c63884a8cf09212a19c4ca46085132378b7072174570850c60cc1d897194770691921ac2b86322232c5b87106b1743786726c16a2547d88517c2144c85e0ae19c1986312a3b8169362464544b8ba398398f7079a322dc319220ce4b82b89749c19c4b93212219c3087326c75)
x88_h3_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_25 : ClosedState 87 238 (0x8180000000000000000000, 0x400000000000000076007b2000000000000000) :=
(br 63
(k 8 19 0x12a09614c610331920f46d02488a32869107066066898f718c32c8986d0990861243e8d206a1a46526c2262549089b1dc0cc17113072238ce03a1142986d04b0a21248a8391541144c8631a41dc610451941549b1ac0d226425432a3e11c4da0a09215c3288a37848c4a8ee3548a8c704d0ac7304505612c0ec9b03b0d248c770de0962382286f08e358e20410a20e4d51130e23b8138690721342f0430a62144c88a0410f44a84d18c5905a8950a21dc364451f40a2918852521e882895134910611220b41e87107120e19c2c8911540e42486706a1c4298ca134154269320ce0ca254390a61543884b11c5b082841242254b306e0431541a86f0d20981b0560de2444a8e20711bc1c93612a3dc4d033086134990390de12a3684d18c154348991361bc5b0991b62dc4a89b09a398ea12a096488750b224a3542a86d12a3583587512a2d82646f0aa0ec2544b0cc46c368c606618c3883919479)
x88_h3_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_26 : ClosedState 87 238 (0x8480100000000000000000, 0x40000000000000007300000000000000000000) :=
(br 67
(k 5 11 0x5312414ce90590a61fc7b07f174102254cb07614c1fc6b0f6174670e22221e475)
(k 8 23 0x16e1e47e8fe13c2985902b0921742b8931ac1fc5b0430bb0b21fc2d93a0910b44e85b086214570923382b8930308ce0ec908f20ba3f8ca10a0f28c9091262f83f85b8821862442886b15c30c2c89519c498658560ae1444988e3786389d0b615c3387e9261942f8d20de0923382b03f89614c570491ac1fc5b12621224c5f1c40d66e8c902490724c330520922446f0b61e44e83c8150b61bc348ce0e2184498790ce328f60651441e48c8ce0f22b8429263a8428550c20e22dc7f05727415c7905b19c7708507a2161050d13a1c4329060ea1ac14cc707f1fa214348750f22b90d0be20c3291606f31c868571162424547912109222c6505f0a214c2b86b0de3449d0b70d63f86c87f1dc7d0fb0be20c0c2338ca13a1b9020fe1744444909e0fe2d82ea2a0b60943e83b1263c8258430a616c4985119c17c2d8491c48d))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_27 : ClosedState 87 238 (0x8480000000000000000000, 0x400000000000000073045b0000000000000000) :=
(br 62
(k 8 20 0x1f90106f41417c498d24284289d09e1cc308a610a1843c856079242428530d424890a4a2320a4348e20f20de4289d0ee8881c43f06341437890861092348f61960be42c918930e6648e91b240c3c92e09240c6c8d612b07e4289086b02e4b84b8611dc4844b8f22e81bc598d12744b8cb0971e4670970620a617c590821090e6648c20cc2c42ca4e092184470a2246164398f24581585d90a06a338490ba2421d4498e20c21c4588d60ba458fe0be24c3f8499622421cc318931e44589712b1a465)
(k 8 16 0xcc378610f20de1a424c750f21cc3bc348f69483ca461fc22c489070368cd07e459962cc3c87304b8ea1843c85d0971a43684893a3d8838550d21743d82451709a48c309663f8d606224c2cc6b8971e43980c26292e46c7b048a1a06b1243d85d3148b0c31a646c3a89112638c064309663f8ca0c90ca298928e30ae1bd190d6314324338d2029344628690f24982691d0ba0620fc328591ec2882f86b1cc3c92e1191ba1a42b85f0ca488329263a8398931962cc1f88e8aa1fa2746912e4289087b0e30de1246b1221d41042e82a8da6283d9a20ba0f659a160414a48506b0f24e8fe3880a42385b1c4368650ea067114910348330ea338228e21749704b9ba12c3984b8e21bc2b04512e1fc718732740aa1fc4b88a428628b30d10de25c8517c1c44885910a12248c429963c8918651ec77))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_28 : ClosedState 87 238 (0x8480000000000000000000, 0x400000000000000073041b0000000000000000) :=
(br 70
(k 6 10 0x9e1a43f87301fd29244888299c20fe07c118690e63296606e15c24c4e98a13a1bc369961fa404691c40da598c505a14431817c690de195170970c62c8ee24a0c245832a224047d)
x88_h3_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_29 : ClosedState 87 238 (0x8480000000000000000000, 0x40000000000000007304190000000000000000) :=
(br 65
(k 8 19 0x9202909a1f4491b40d62c8f21442a84b8510da3040a23e8591e45d0134492c48f81e87607c3d8591a40c48784305122c0f47f09713c650930414ac2c83910b0f6218938370921b44d11b1fc850491c23043c87084f194750718d21542885904587f1a45d0ea1b443c651bc0c41144f0da1fc1fc4b8f2194710b10f21643886d0b60521c408a0ac510921c47f0160e23dc1f07d0ea1246f0790a22fa4a3942f422c3e8711ac1282f05110c3a87f1ca45c1c4349a20b83286d0921c41d4e31a24b8e620610c2d8750da0b23c8158350e20d22e8850f2398651dc0ec428750ca0761fd2b04532c1d45b0d61ec3c83da1607925c8c87f0d6388588710a23787e8df0a6214730710f23b93a182164194691960da24c4289d1c48d)
x88_h3_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_30 : ClosedState 87 238 (0x8480000000000000000000, 0x40000000000000007304180000000000000000) :=
(br 64
(k 7 15 0x2360d43d8be0574a43445987b45c1e4cb085434214cf0b30f232c428a205f10c2d8ea3b8628510e62d42d43c8ee1d24643c8de3582cc468330861cc670731ec658fa04f1443986583b0f64b83b96a0f61cc7d0b30730f62a8da0b613c8d1c40f68d8598ce1f4848ca2321e45b82686b0ee1251b1090de929070970da0f43c8f6194274358e223483)
x88_h3_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_31 : ClosedState 87 238 (0x8480000000000000000000, 0x40000000000000007304100000000000000000) :=
(br 67
(k 7 15 0x488a62042aa520b30ec4089d1ac3142785513a1e4650593440ec16d1f0851541d49d1dc1fc728e90ea3883882986b1241e4388ba0d51243a88519c3541e8f60ea4e8fa09613c288530c6194368388c11cc3c8388aa0561249d0490ea2d82c8712341143c87117483)
x88_h3_30)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_32 : ClosedState 87 238 (0x8480000000000000000000, 0x40000000000000007300100000000000000000) :=
(br 74
(k 8 20 0x4b8650ce1a4358318570be19c751260ce4a4298930672346f05f06709e25c188490c23a84b10218219c8d0318931d44088d1947101886125c338491f40fa2984912e0fa3386f0ba0a619c9107d1c46d01d84918c0fc498ae06a1241f8be0923041f8d61fa1b48a8e208218c670d207e19c498ca0d63e42592e3c85d8c30493bc358b30dd1223bc62a0e3f86f81acc146c12e7186b0be14c710790ca3383585f1747306e83d17c348510ca2341c4338f21cc770330590a219497032a3625c6d0d20b232c7910b0ee3986b0972048301584932c46827a0e20e3391b06a0fa2e8710650c61f43687320c87)
x88_h3_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_33 : ClosedState 87 238 (0x8080300000000000000000, 0x40000000000000007700000000000000000000) :=
(br 66
(k 6 14 0x3244d8be1ed1531c4b88a9fe33c2482888313283841c610a20c46505f19626c5702785312e168570921950d)
(k 8 22 0x690fe1bc2483f8cd1551721e1341fc1a4c547c3cc1f82b85b0061262983f0be8d88186112e248da0930d420c3684186d46c6f8fd0511fc530930de144628923282f8610d21941246d10b1ac1945117426c2585f19a226334ff21e2c80ac608432dc6b8cb06a0d62483c85b08a37c83083174194288a601706a1246b0122c42e8230721449585306d12e4188e06d122299190aa0b247c5d0d64d80fc8306a0721445319624c691d42f48285b8f21fa3c42e99231c1fc1f8751ae2387991120a26c5101a9fa06e2485d1947d0758931741e9170aa1341246d11f20e26c5e8ca1e2194299111363a83a86512e288e205641c3283a81f89b30415a4a4442482887d1741943689b1c4810cb22a3141c8550e207f32c6ba220aa1643285b3848281e8c90fa0fa8985114c1f43287118a2f8f60ba09b1bc238ea1541742a84b8ea0d21ac5716c44c2d87109a3688d8511023283284d18499))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_34 : ClosedState 87 238 (0x8080200000000000000000, 0x40000000000000007710570000000000000000) :=
(br 62
(k 8 16 0x3ac158638871e42982f85125c3d82f82d0a21e43a8cb1c41d625d2302e92e1ec7c8560650dc1fc328971e4648871251f02f85d12e3485923e1c41c46585d1e52702e8f21c41843881c4b90e42887548d1111f11f24e5c8d70f68583dc0aa4649c3e45a8920492f4278591e447c938e68989391f06605a1d49707a08232a2e0aa1926f82b0438e24446b8cb0ba0fc794ac3444986305e44c918570493247c85b8c70da454790b91c635c51093194910648730da3ac3c8b51249b)
(k 8 15 0x16426a460174945a81952325c1f8d65c8105270da43c9b03597224e43c2686d26c328be0690791440d4348b614c2d4590ba184369360aa0f42686d0ba35826c888f33047485d0a61ec5f04505a0d426c530a21263485d1949104d05105d0da4b8dd1cc144550971a22f82885f12e3486885321c6582c82a8970da3582a90e3c81c86906d0d224c2999209a6e8470b20de48c648f702e11c31c5f1ac07a3584704714c8705d0da1951924423e3189191f1442c93638808e5c8f224630c498530ba4881e5231b624c488d201ed231e4299721821443485324a0d42e9223285b8f31234640d42e8c610c298298e642414c488d24d8358531171266282485d26c5912b1962443588c8970d231848936212298931c475))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_35 : ClosedState 87 238 (0x8080200000000000000000, 0x40000000000000007710560000000000000000) :=
(br 64
(k 6 10 0x928838be196134888248da1746b11102d08a3d8288971747d02b06a1248d83ea2218a8383a8ba4d8718351263281f4c50a219613c3990e0fa2c82d86f0a232c3e8d617232c7507d26c71)
x88_h3_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_36 : ClosedState 87 238 (0x8080200000000000000000, 0x40000000000000007710160000000000000000) :=
(br 70
(k 8 17 0x408791bc134630b617409a37879102308268410ba3486d04d1d408e2044b9c621c0de3185b1020a4cb1361363a8e22462044b84d8610ba1d4570d709b1242e8e610c438409962260d4348930ba318fa0c21a42e8fe0e61743a8cf0d20da1f49b03d0da25c7114c1c2718fb09135c1a4149150aa364409362c82e89181c8e214cb90490ba1c46a9030aa1849b0409361c43186132c32c2e84b8a63e8be22e4841247512624448c2484b0de24c1fc2f8d262824c490931a41a8cb1f445c6384921a4d85d02912e45c348e220465)
x88_h3_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_37 : ClosedState 87 238 (0x8080200000000000000000, 0x40000000000000007700160000000000000000) :=
(br 76
(k 8 16 0x748658790de2082a86906d4942e8a644c1b50105d0ea104dd05b0fe2442a8610d21d8919071341e48103c8aa1222684504518448c6d09b0d21bc4b8ea08a32c2a90e20e48c5b0ba1721bc5a9023587e82b04d0ea1b46b2220ea4742e90b34416c2a8810d20f2378678732461a4408d64d8cb1c423a2344397226c1c46886f1a42343086b0ea2d8b20b61a413d1d11505d0de398551aa1e41e48126c12e6d8cf22e30c3c8630b2358711ae2f82691d08a21c0941c8611021d43c84d26c388768b60790de4d8711a412e318c30b248c1bc691ac65)
x88_h3_36)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_38 : ClosedState 87 238 (0x8080200000000000000000, 0x40000000000000007700140000000000000000) :=
(br 65
(k 7 15 0xd63989b08a1242683d04522a25c6d04d0da12e1a43087f16a0f405c1f8da1952303286d3041f81a86d4942ea4e3c81c4f32463ec18c2e96209a0a6174b54ac07e1252309a30c678590ca3c8ea11f246348610a212748c711270e28186fa160190e61142b43c0da145230e647d130b145c22a15a563e81d422a4a0ea1943ea2207e1d4d501741c1a82089206612c288ba08e164358f50a23890209e0cc1d48d8810c26683087144c208678511748d)
x88_h3_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_39 : ClosedState 87 238 (0x8080200000000000000000, 0x40000000000000007700100000000000000000) :=
(br 66
(k 7 19 0x154398cb1a216a0ec2c51504f07e25c790cb15c0e4208490a21c4731f40e6354f917a0e42c41282f4341c47504510c1d44d0cb45c4684b90f18414430871236369060d220c3083898220420cc91941c6388228470ea234830d71c6328b202892e4ac0c42888e1847d0de24e42c1142884b13c238550b24188d0d10fa0bc1f4611c45f038a2623a07c608d21761843a8f220445c9386d06946c5926c1a499)
x88_h3_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_40 : ClosedState 87 238 (0x8090100000000000000000, 0x40000000000000007700200000000000000000) :=
(br 66
(k 6 11 0xec2186904b08614c6f05315c4d815c329363bc6704b0860da1a49b17c1142f8ee0ca34c6e89b1ec0cc2184913615c75)
(k 8 21 0x248810660ec3e87108614c0963083b0ba14c3890e02b2cc77840c4b8e213a3e86d14c6707107a4d8334329021b4388b604d12c2183684316c4d8198431360a616c4d88d1b4338c218e388be07610c0f49b0e208e1c45b09b1847f04313a4841d8670fe26c26c5f04e8654849489b16c690450ce274248550da16c3084f049194114328fb1ba4b8668d921e4d87484f0860da4d8278c22f8d60be19c25c6b0a60ca2343389708d12e2f8b63a84a44b08614c25c3a8b621e1843f89d1ac770908470861583b18e14c9486b09526c16c188430921363087113a2f8de0d21bc2f8710aa13a3f8770652261442a86f19c1242f8650ea1dc5b0d308a26c3f84d0aa1dc611ec10c34458a5208c1982552114c484408960de204374950490be1782b04607c048b60ea12a3386f0be1fc9b11b21e3583b8871ec59))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_41 : ClosedState 87 238 (0x8090000000000000000000, 0x4000000000000000770039b500000000000000) :=
(br 62
(k 7 15 0xee13c0a64b84317c1dc590218be14c6509185f2ec598de18c4a44b9090194847306f242444318731b40e66882984312e4882489115c2349519c1cc45463073194338738631b4379360be1dc25c530531bc48c378e60de244632741bc218630ca2348083b08d26c6912107325c25c911191922449d09b1bc6b)
(k 8 17 0xce1722f82d9360be2544d8c602b26c154590c71224546509d17c4a8de0b31bc1943783792a1221b49b17c2544d8598631640865989b17c17c9d19c1942f92e4281b49b11b14c2f86512113a2881981d0ca30813d2902508615c9092a26c8512e3982985f09116426c2f86509a184218951bc17c328590c60c61bc9505f26c4b90a1cc690d6013062268250910be1643185e15c0ae228328be14c2c88611a1143285916c174428650b23988283509b2f421432a3e15c25c5918406e328350971341cc4b89b1646d12910914c3185b09721216c7086111a3993a1a21a24284e9220ec8588d1363384683d2320ec318430e61443789b0911941cc591a41147d8cb0ca2444d8d60e621433c670671443486105f1b4838398851944246f25477))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_42 : ClosedState 87 238 (0x8090000000000000000000, 0x4000000000000000770039b100000000000000) :=
(br 58
(k 7 16 0xfa298951bc12a1940a82314c198ce04b86f2ed2109115c3683692a318468949761947d8e603311a598218fa1cc1b4630bb2424a8be0e625c2f8194b32d42546f1ac3441a90a0f70db1142fa5246432c631f61ac7708d0912cc7a8148661223184a8ee3cc0cc7d0332149b09b1fe0de36c3186925413623857046468688330d42347984706a18c6108d13a1b41a8ee1964b8b605217c3082f85b2344b8468fa0b61847710a10a1743587d26c59)
x88_h3_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_43 : ClosedState 87 238 (0x8090000000000000000000, 0x4000000000000000770039a100000000000000) :=
(br 60
(k 7 14 0x63066076494258cb0de3b88e8244630a23e8318ee0cc258be09e1bc3981c86118c1d8331964a8598770330963986706d091274908c606618c951941f41f4cf1fe1960cc650dd0de4a8d604d0be1bd210724ac12c6d0734343086486f0fa33c208d60cc9b0148410de1349b03325412a318731360cc6b1d41b4144208330ae0c63092a1363282b86519c0cc6b13a0660a43284b0da1ac5f09d1dc5b)
x88_h3_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_44 : ClosedState 87 238 (0x8090000000000000000000, 0x40000000000000007700392100000000000000) :=
(br 63
(k 7 15 0x8623831873086118198760c218c2a85e0f241c398451dc0d43491f0510f2378378791541bc9126c12a0cc4885d0ea1bc9b0ee04d26c4a88a298918918a618c4844d8e63e8688e90750924d8228ee18c590dd09205a41c4d87d1e433c8688a0fa918d60fa4248c8590e64043593a0e618c298298fa0f23b8590790aa3588f8370d21bc3c9361846d)
x88_h3_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_45 : ClosedState 87 238 (0x8090000000000000000000, 0x40000000000000007700390100000000000000) :=
(br 61
(k 8 20 0x8a17c771361362742985f09a3081cc6da3e2ec7b83388526c2289707a3282f8428ee25c26c651440de134b31362a8268550492cc07c1a8ee0721845f05f07a1549b1640a22f8770b625c3283d0450aa2143289b0862c8d20ee0862741784e8520d4268591246d0650651dc1dc318be06a1549b0ef1362c8ea0972060f4399a60de4d86903f12e2984d8aa192194631f41dc18c970510ca2a82a89706a114328c206325c3b8351b442c3283e8650ec2a8ce20636c8593a3582083509a19c368690aa1bc114368691221bc6b09b1a22c8fe05f0824d86b1fe19479)
x88_h3_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_46 : ClosedState 87 238 (0x8090000000000000000000, 0x40000000000000007700310100000000000000) :=
(br 67
(k 7 13 0x8a248794a48b92321e0b2092329720692e42144e9a232c0d44e8b63b81251122e0c21742b1f605d13a3986d0510da2745b0863b8451ac3ec3c82986b0f66680fa1e0cc24895923144208fa20e1dc3580f847124878e306606a1e8959ba08a288278550d22d82786919495)
x88_h3_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_47 : ClosedState 87 238 (0x8090000000000000000000, 0x40000000000000007700310000000000000000) :=
(br 56
(k 8 20 0x9d0ae12c3590716e4941ac670610da4945b86723419c378488d63c83c833a4a38c3581ac911a49b04b8a61922446b08d18c33c9b1f426c468598e31723e8e605719c1e46f0c60fa3587325440c398658551361bc7907907a0dc338970da2747d0fb1ba4044d9222f82f82d8ce25c11c3e86f12e3584b88d1fa1843e8c62424a8ea24a2dc288970be06a25c4e8da26c4a8468951d42c8ee12a136138b90b912a2881a8551b46a8358792224e8158531d47f06e83289703e0ed111fe1cc0d0563d887)
x88_h3_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_48 : ClosedState 87 238 (0x8080080000000000000000, 0x40000000000000007751251000000000000000) :=
(br 70
(k 7 15 0xc10da1f44107d1243ec650398ca19c3e8951a413c1a8550d22881f45309a1946102ea5214c258510c61845904b0c61cc3a8e208a1b42a8ee0860ec3842486114c259120da184224551c2418174248ee12a1d88d8490ba4183389a24610c168a60ce14c591210aa184368ca1823a42e8e61122542991125c5b)
(k 8 22 0x23642448c6886d0aa0a61341583f0351be14cbd1a6174278430da1a61741e8ce308308430b619c2e86d09e2881a84b8730d616c3f8830662984186b0fc2e8b218e17424845194114770471c43492a106106919110ca0d21547707b10625c2a8e20710fe6e96a0360cc618292460e448c218c20da3c41a84f1443041a85d164388692541c43d85304d20c2485b0a21843b8608491a40fe1a4249fe58a4e3a82e8710f60ba1a414434856114970490652262e8fe06b06a0ec9707a08a1986519c1146d05d0ea32d2706d0aa14c3f81e86519d2b1f41342a8cd06b0d309a154288ce14c7506b1f61fc3ec4a85319c490690298ea1746713c1743a88c90b08a1543f85d1ac1fc4716c16c2584d075174298188491942a8358b21a4830708923081d51503f0ba1c4450491846d06100e074198750921b4228ee0d612e659131f489))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_49 : ClosedState 87 238 (0x8080080000000000000000, 0x40000000000000007750251000000000000000) :=
(br 72
(k 8 20 0x19c1a85b0761343481542685119c3f85d0b6092308692240d24a83d0aa1442685d0e10aa4642885b1d419c3da2a3581442a8d62240ec288451742686911c2221ec208aa144348248752240ec4483d0a22e8a60aa1a61446709a1841245b07b174348b208a0d41e84d0aa18634c298ea3882a85b06e3641242988a3b8354278a6174348770561ec3884a42b2121147c8923181d42b8e21dc8d03896609a1642b8a618c2581a84d1ac48c318b61a43b8ca0f61ac3282c8951748d8c106a1c46d)
x88_h3_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_50 : ClosedState 87 238 (0x8080080000000000000000, 0x40000000000000007750250000000000000000) :=
(br 60
(k 7 14 0x670da1d41985b08e1722241c84b089174768ca06a1041d41e84748c268650610aa1948903a8490ba5a8ed11230c6d1f24187692308e08e25c5d1de1943040b8350920fc831641340d4b508a1a4234448ba092328551dc0c6888248ce0fc1061d82b0c62e8fa097444398832523f41cc570fe1f471)
x88_h3_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_51 : ClosedState 87 238 (0x8080080000000000000000, 0x40000000000000007710250000000000000000) :=
(br 78
(k 7 16 0x1b43483086908e1743691204a892174cb1942c8178fa0e11d2248cd1ac0861ac3087d1248302487f0da4486506120c8d0919061063e86b1070d62c8691d408312c2d90902e1942c89243c164348ea06532c898951f410448883234770239121dc0f44b90616420c7d1e42360d4831f61d20d4418d61dc73)
x88_h3_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_52 : ClosedState 87 238 (0x8080080000000000000000, 0x40000000000000007710240000000000000000) :=
(br 64
(k 8 19 0x1cc570351641fc490570b22781d871112164670aa0ce2542084d0b21122484188e2d83985b0ce1242a845174164174430920ba1c4830c70b21745b1ac1142a84d07320c388951a420c1a855112174114470951343582e8591122544f1840921d4831190c23584d0e23683a86d0761c41a8278c209e154670350e22585b0751746503b0860da358448922222e8fa0711cc354610451741745b1dc1ac8d8d520e4884b88323635419d071e605e7482a8ba4e8328d109a1644e8771aa3b479)
x88_h3_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_53 : ClosedState 87 238 (0x8080080000000000000000, 0x40000000000000007710200000000000000000) :=
(br 66
(k 7 18 0x488318610a225c368692543283085318e1d4710488761544d0f918e2c88987105e3e8388610d21f4470951dc0d21cc3ba561843e87f0711d41988a20e14c254772743742c8650e23c825c950730ea3884e8550f23b81a84f19481)
x88_h3_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_54 : ClosedState 87 238 (0x8080400000000000000000, 0x400000000000000077503f8e40000000000000) :=
(br 56
(k 8 16 0x17c4a8610ce0b21a41c85f0b31261a4570930be1262b8c219c3b09305e1340ec498491842cc2f89315c2e8962421342b8930b206e07c2482b07a13c24c5f08a4882b89303909a2789119c12a2f867126308a622e0f21284d0ae0ae3084a92125c338b612e19c6283089138c1262084f0a62543484d0c22484b85d12a13c3c8be0f217c3485320e2c8c612608a24c2489525c17c8b86316c3382d83b1262446119415c348530c61743c87d87d19c19c3189a19e1242f8b61849b)
(k 8 17 0x2b8190720a4910a216426c1d87d1e45f0530be25c26c2f8391e41244b89a0a625c5905f136034158491546f03b0ae17c1243c89b1f41f44d86f1342a84a8a207909a24c9b08614c5919c14c1549312a45c1d24343393617c19c591e45b0950f31bc1bc3c8be0791549b06f14c2d8670962e83e86f09a0931f43c8be0ae2c8444248de1f49b0a60f22d83e8ce3084442e83f2441641645705e19e2f80c42889112a49936484790790920a626c4a8ba164268de07e0be2545d06a14c248670a20fa2c8aa1260fa4a84d05d09a2549b09214c2c8c206126c2c81344a9361742c8de2d8c612e12e2b85f09119c3184984ba2e16419c611bc2d8ca12e17c2545b05f18c24c184670670c23185f1f40ce46c17c5b1224d83e85f14c4a8de0fa3282986705d0ce25c6f16469))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_55 : ClosedState 87 238 (0x8080400000000000000000, 0x400000000000000077503f8a40000000000000) :=
(br 58
(k 7 13 0x12a1c4498eb0950d21951b03732c630710931842a8910950663c8be0631842a85714c2e42c87106117c13c910591e45b02f8632442c815895184248530aa1722d82f8f23782543c88e32c2f8618b619a1f4488a608616c488ca3380b648a0a3343886712a06a1343784a8b617c16c591e49b)
x88_h3_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_56 : ClosedState 87 238 (0x8080400000000000000000, 0x400000000000000077503f8840000000000000) :=
(br 57
(k 7 17 0x10409b3044d0ba1d51b0410c412a2087d07d0f2188921361046903c8be0ec2082b8671342e8691440fa4d83e85e0fa2cc248971342cc8587d17c6111b0920be1f4610d20ba288a61760e4609010b305e9084b87605f46c5303d0a61a49b1c419c0ec710a62584d87d0aa1843484d8a21d424c2b8951c4db03b0410ba4d8228a60a63884d85d0e214c2889a0c22545f0962d817d1b0e2126288690aa18465)
x88_h3_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_57 : ClosedState 87 238 (0x8080400000000000000000, 0x400000000000000077503f8040000000000000) :=
(br 59
(k 7 17 0x5b0f219c17c2285110c1543e87906c0ca2444b85f0d40b6868791241585e0e40ca4244da1a4844d0328b621a4840b8f202e0d4550a62b81bc4d8f21365c85309b19c28869254104298311131361e4490791a4288e62420741884512e254485031c415c3c83d19a19c2d85512e2c84242ca1a2541c83989b0aa2b8ba06e0c64b8530350a608a248570b21445b0ce1221a42885915475)
x88_h3_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_58 : ClosedState 87 238 (0x8080400000000000000000, 0x400000000000000077503f8000000000000000) :=
(br 54
(k 8 16 0x1230298670d21846f22a10c950970390921a4b912a0663c86317c1221a84104a8be104490950f248c248511223385d0498a20c42486112218c5326c0b6488490ae24c1c8498a2122308ca24a1722cc3182507215c4f0610ae24c184298572451f1962540ae2586312e1cc0709506c0a44a9363883c8198570e610c491130d21e41706f14c2e88f81b0ae3885b8530ba2882486507210c670350ce1c4911dc24c7084b0ba19c0a65c8c706a2d83786712a3282585312a388248790e21746f8fd05b12a339361dc59)
x88_h3_57)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_59 : ClosedState 87 238 (0x8080400000000000000000, 0x400000000000000077103f8000000000000000) :=
(br 78
(k 7 15 0x4512612619c398cb2e41e44b87507a1b21a44b87509e5c83991d242628cb1b60b61cc2f8cb0a212e318ba3882f86d85d1c417c7501e85d1c41c84905f1a46f0e629818c4b8e20c625c6f0d212219c2d8da0a62cc750be2c84985b0c617c12e298e21d42cc2385b0be348d705f1ae16c4b8e632c378ca0ba1c49085da220ec48c1984b0b20ba388a612e4442a8b60aa244658c61cc77)
x88_h3_58)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_60 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506bed20000000000000) :=
(br 52
(k 7 14 0x48a4a33442826c6d12a2145724c16e0ad210360ca15c4b0450ec4d8931bc47d0f09518a22e2152519a43c670499212141583f08608524c908a608613c7893612626c5d0970a2338be0be1745b02b9260ba0ec6701b0560ec258911263785f05f16c59)
(k 8 16 0xb21842e89610c1e44d8598d704d26c6d0650971e4428c20f22542e8851649309b12a47c47c1c8571942e81e428a520f215c4b0860ca498208cd26c4a45b8411362390a0434a410c4719605c1189305d05a15c9b092368ce21e17424812c4d86524c11c670971246d14c14c1f87904a8ce1550f0922d8868c708614c4985104d0ae3288984712e1361941f84b11445c4a8b63684d8ed0ae0cc258f20511942b84504b12616c2689b1b412c4d8f23846117c06a13408c652cc658598910ec1e46b84512c4944982b07229824d0505a3cc1c8498a62f85d89309217c1c81c8961222988e09611c2f89302b08e298a20cb14c0b83b1661140b4930e72262fa2e0911b4268488ca144249050f20822546126c0924d90f09114c1e42284d12c2f8b212a0f4368450ba1241344a86d0a21645f16c6f))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_61 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506be920000000000000) :=
(br 58
(k 7 15 0x3f0a21944a9361e417c958cb1363782687915c0fc3ac2b8ba25c1a84b89224c5b0650aa16c17c8508e10a2e45114c2561447d88e32c2f82f82f8a2072238b614c0ba134248f24742881e86d0622445b04a1bc328530aa4d8ce04d2362f8670a61820d44985316c69)
x88_h3_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_62 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506ba920000000000000) :=
(br 62
(k 7 12 0x21e1a4214590851363285d04325c16610d292420ae0a43285526c25c690971d4670338330365982b1960492cc3b08e26c6f06506d13613c6f12e13624825c931843d4328550ea25c6714c0921741948524c1584302b0921844891114c5f)
x88_h3_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_63 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506ba900000000000000) :=
(br 53
(k 8 15 0x1843e8550da04309e8f84aa420970f44d8570971b5250d41071e430a4a4442f44aa361580f42286d12a13c790c312610c114611942445b8a20ea32c5b0fc1440ae5990b08a4b84f0860f22d8920c925c7a832a420b62887d0492363689089112e1246114c25c4d86d0b63442f44d8c22e81e44b8da0cd1e4750aa0aa11c368430f42f42b8a217224c3a8ca0a645c950511920fa329360960fc0a8248a23083a82a86d15c4a8650a224c1d44a8920ea298b60a226c6885b0ca2e83c83907e1442b85d16467)
x88_h3_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_64 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506ba800000000000000) :=
(br 56
(k 7 13 0x8e8ce12617a338598de92825c6f03b19c4906712612219c2b81e8de0ca30a4a1245304b0f21445b02aa2a25c3083685718e928491ac0923784a8ae16c1246b26c1541e85d0bd08e428298ae18a1942e92621224c298da1263149509525c08c498d617a288be1e20dc08c178b61ac06c1189712a0ac358f517c17c8506f0b61ac2a84910a4d87d89114c75)
x88_h3_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_65 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506b8800000000000000) :=
(br 61
(k 7 18 0x11308a3781bc5d0b2154d306b07e154348a20ba08a2584909a07a278550d70d22889084306e1346505534c0623285116409a0ec9319214c3291317c850148ba0541e8550c92140f42f8ca07a288ce17a4142e8228ca07e154851e40f42a85d0920be0be338ca1e45b04286709a26c6f03f0a40f83d0428de248849211442d81445f1261146504d0ba1942a8f2308424d30ca1263c8298690ca2883c8b63a8148750f20f22d88b86b18471)
x88_h3_64)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_66 : ClosedState 87 238 (0x8080100000000000000000, 0x400000000000000077506b8000000000000000) :=
(br 59
(k 7 18 0x1bc3243788a0b21443483a86b17408a3585909a1a42e85514c9703b0fa0aa7082b19c134114750451742a8b603e0d42b85d0923689084d0250961442a8570571644521412e1b4cd0960c48d84284b0a616c490ae1645f07b0de1742284911b0b22f82985b15c6101e85912c1982a87d1ac2d8f20350920ac4b23616c464908d614c17c3c85119c6692a05d0a22d8818a61b40f44b0550da14c570611ec71)
x88_h3_65)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_67 : ClosedState 87 238 (0x8080040000000000000000, 0x400000000000000077707b1f00800000000000) :=
(br 44
(k 6 12 0x24c1fc2b8ca1662ec144530ca24c670651ec2442544886e194258c61b40ac4b8c90ca12a498451840ca488aa18e07c18c3e8ca25469)
(k 8 24 0x1bc2e8690ce2cc124348a64a803a14c630ae1ec4b86f0ac638930510523f8288490aa0921446d0d26b84b83307a0a4ef0530520ec2888a06625c248510531a4148ba3e8124498430760cc7d05c12a12a0c8292441b44904912a1c84a8a21183782a9ae25c77845091097184490a21de4a86a0f90620931445d0923e8298d20f625c6103ea522546d0ae0fa12428855049184348fe1782285111f20e3784b86f18424c2b8338fa1ec298248de2e8254379222c425c378c236814c5116a0f44b8d22081f4209621442491b049a521bc3386a8c60dc9109325424c18c9112a348498c23282542442307a1846f03f4eb22a3e86918c2546d0f10c6254570950fa3383e82d04612a1584907d0cc24c430963f84a44a87d24c4b85709119c0644a8390921a463194470254b11669583685705718c24c5d144248249071841842a84a85119c2b84a89718c2544b8da48824c951944d))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_68 : ClosedState 87 238 (0x8080040000000000000000, 0x400000000000000077707b1f00000000000000) :=
(br 47
(k 7 11 0x1441984d0670da2381d8de1641346a859474052488498530622481684f09125c15c49144324288b21d624c2485718414c2189306f1ec691f40a27c83389306712611c37a4a3484b8921649504112204b2445d91b1442481bcb320e25c498c22544644987b1a465)
x88_h3_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_69 : ClosedState 87 238 (0x8080040000000000000000, 0x400000000000000077707b1700000000000000) :=
(br 59
(k 6 12 0x18c268570fe488610b203e0a21b44a87d1241d82a89515c4501486524446c1e833104484179170ae0ae2a8a205512a3185309609a3d89206e25c2a82b06510c228330ae254610571645f)
x88_h3_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_70 : ClosedState 87 238 (0x8080040000000000000000, 0x40000000000000007770791700000000000000) :=
(br 65
(k 6 14 0xd107f06d0fe13cb14ac6491301d87a07a0ec4f06644c510920930fe8d90b1640cc3cc7286e4240cc1f0560663944d03310c4b81702d0821342a87d13c42c1c8b2308728158f10921e8588634344a92710b16469)
x88_h3_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_71 : ClosedState 87 238 (0x8080040000000000000000, 0x40000000000000007770791500000000000000) :=
(br 57
(k 6 11 0xb107210605f2541f46507d1dc0f42590658a5610613c8989203d42c4a8e31e60ca1dd1b0822c822917126194194198be0be114198ee0be1141584b20c510b312a23612c2c91320c69)
x88_h3_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_72 : ClosedState 87 238 (0x8080040000000000000000, 0x40000000000000007770791100000000000000) :=
(br 58
(k 5 13 0x2d408a15c3186f2446091b1dc0a21252b20c08a3b8831844ac489190522f845c831a446c59)
x88_h3_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_73 : ClosedState 87 238 (0x8080040000000000000000, 0x40000000000000007750791100000000000000) :=
(br 77
(k 6 12 0x1226990b1e60c617c2ea261091e21fc911e644c4911720e1a68d90b1063cc08e648830a61fc4a8c144c590208593ac0f87589215c328c20ae18c3988324a12a2444903614c20c550ea17c69)
x88_h3_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_74 : ClosedState 87 238 (0x8080040000000000000000, 0x40000000000000007750791000000000000000) :=
(br 56
(k 8 17 0x9614c0de2998e06c118096378922dc451070a61fc2486f0ac1147711f20e08a3b8691cc4a418864865244258248de46418411c22922278730d23182448e992122328698a21bc9306f07613c24c228a61dc12a598c518c9703f96244c80812cf90922790620e1dc1843f8922dc8f88326c2d4738510aa1a44986313620c7511d0930f43a46492220e0b8751170e61d44f11f0ea4d8be09217c8e8c905312e2442b869094244db0b50a21a44b92a05c1342b87513c59)
x88_h3_73)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_75 : ClosedState 87 238 (0x8080040000000000000000, 0x40000000000000007750790000000000000000) :=
(br 60
(k 8 22 0x3b89611c2781b8710960761944706606a11c3888313c0dc2589231842c631540bc1283e87e134258be09720c0fa4992118c1342782517c5104184d0390aa4b8a20fc2583887d0964987892112e1f4631840923184f0aa0fc1543288e09a25825d2b21a4845f17424c88897196254258ae07c851126859a22ec609210b120c4a84a8960268d8e616607a25c7d05d0fa32c650391dc1844992a09538c6583a0dc67024c6512e254630511263988e87315c3381848303712a3184b17c6907312602e0cd210128610ae908be2546f08d9063a837426835082194831ec46c1b8fd0aa07a25c710bd0931442292a1663d8b22364342ec499de4843044a8c21d49b)
x88_h3_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_76 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e47c0000000000000) :=
(br 53
(k 6 13 0x3d86187912c2084a84d0ba1e45f013186174218951a412a2e84d0ca4882ea4618a384244268650ba2d8610f24982d52712a0f42683612a1740b8914642d44a82d07a134328510e43a4658510914442e8648791ec9d)
(k 8 19 0x8c670670ba1d86901d8ce13c1263086716c2541e8ae246254690154b94a47b1640f64749d0f20aa1e4b90510aa09243c610f24a8928c12363486783492a2e8be03b254218930f61a83087f07f0ec2542780d8610d22f92602a89d2cd2910c0794a49515c254244308be15c4b0691f60dc1fc3f0921843cc670590922a85d16c4703c85117c46c570950921745b0951fc4d06784303608c4a8351c22a82d03d9962dc4503d1441542283508623810c2d8aa1145902d87b33c169290a22685d0228cd12a5a85145c0d216ccf0b24a42b9172747709305512a218330960931545f0d316e17c2cc1b8aa338170ba0ce2e44989513c0744a83f02e3489084b1261a81341b8791545986287f086348351ec65))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_77 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e43c0000000000000) :=
(br 58
(k 6 10 0xce13c2b89481a92613c6501a92606a218be1262740fc5b84f19424c288be2d84a45c84916c770248b610c4d0932521741e21f84916c5902304f0b62451908616e0d44e84f24c6b)
x88_h3_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_78 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e03c0000000000000) :=
(br 62
(k 7 11 0x2f8f316e09312e5b8771969284989205510c4983312a12e2444986115c3b8ba2424248892903b15c6703496a0f444c2c92712e288550690aa328f61920f44886493a0912741c8a224a1743388c89327432c4e89e30819c611946b)
x88_h3_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_79 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e0380000000000000) :=
(br 54
(k 6 13 0xd42687904b0865c8278350ce1fc498170f6328658178f611c2b813a2f84908e2187b19c7d091a4e11448c3d8911843e83a85d4640d89287d03c2443c82e8b64e86386508613c3e88e2461747f0790e46b)
x88_h3_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_80 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e0180000000000000) :=
(br 57
(k 7 13 0x1661669480e45508a134770168aa114268be08a1341e8d60ee1e4358c30aa17c5d027a364a80d42f8ce3cc5b87b0ba1ac9d09702e8551ec0cc1e89719c4e8953547d07d8d61f43d8da0f208a34c4b89a1ca1645b1e619c75)
x88_h3_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_81 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e0100000000000000) :=
(br 55
(k 7 14 0x22e2282f8628ee4e83d0670f60b28b8aa13a2381592a13a1544a89a2520863d8ca12a2748d84887f13a3d82b09d0560f4278910ca0b84890b07a134491ac16c3381706a06a358491d405c2185f09a2746d00ac5f0ce5c8951cc08a1cc4e8560561ac170ce05f1ec3583587610c2c8731247d)
x88_h3_80)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_82 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307e0000000000000000) :=
(br 56
(k 8 18 0x2f81e84f40c348450ba0ec25c2e89a3982887312e1921445f09513a2b86724c1343e84507317c0dc2787f1740bc2e93a3d86285d06f1642f82f88e2581e84d13a17419c2b87f11c2f8b605f1ec4984b05f16c268951941742784d0fa07a2546703985117c2385d2746b0e30f601c11c2e89e3ac0d8919271540e62f85105e1749d1b417c3288c89312a3142f85916c19c498d63a8628e105b12e3d8650de1920d91705a09a1944a8a212e238628d522e1444e8b21d477)
x88_h3_81)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_83 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077307c0000000000000000) :=
(br 65
(k 8 24 0xe83912a3484a85d16a3c84a8430b508a1344a84b02e0fa2485d07d11c9721222e1f4371840f23083089a12e1e4371940f63c8268951842485d13c2543d83d03d1c207a1f8ca08a0f4490951342e8b612712a2f8068ca12a2d86901706a41c611271745505d186104105030d207a2541545d16c748f30950721543e89a398494888be35c1a81704911c30c3c8ba0d624c2d87b05e1751b1b41b43981642e88e17c398f20dc0dc1f85d0922d88789a3a82389711d3541243e9d20ea1b4399e617434c2a8f64e89382482b1cc1ec0b8da0924e83a8aa3781d42384f25c11c2e8da3542a86a87d22e41c730750750fa15849274710269c20e66782d0951440d21c4970aa1843c88e45c10c5903709a3a83987127477)
x88_h3_82)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_84 : ClosedState 87 238 (0x8080010000000000000000, 0x400000000000000077107c0000000000000000) :=
(br 77
(k 7 15 0xf307e14413c2d8790fa1b44886e0fa39c4a86d0a28b83f9170da0d85b9170ba1f44a8aa06a1146a84d0ca2444a82d8491ac1147d1bc1d26a8f50d61b4728e20711a64a84a8aa0921c47d0ba0de45c3e8910ba254651640de918350922229585d0e245c878ea04d0fa1c4730f21d41c4268791b483)
x88_h3_83)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_85 : ClosedState 87 238 (0x8080020000000000000000, 0x400000000000000077507d4114000000000000) :=
(br 60
(k 8 20 0x9a25c1141a8412d45c81f92a07b1141c83d8820d46302689512c3044f1b412a3184f06b10418c4b12410442c2089318c3a8fb0951b45509509a1543a8a203918c2a8ee02e0ac288490aa398398550721ec0b87512a0d449c4f184236254278561241a83f0d106e1d47b17c4ac0a23a87b25607b074930931852321605a2683517444c4a84f25609a2546103f06a1241345d1821ec750cb1820e41a8490a20fc6a8d62d81281391b1c625c7503d06c13c2483503e05c1f85b1ac1ec0b87506a3082a86124c2dc1f92a2c81e84d12a1641a83f02e1f62481a84d0b22e8fe1ae49c1b8752461547d89384a8451542e86d1649b)
(k 8 15 0x12e24a1741a85312e3085506109b0c22e8660928983085512e2781c8350391740f42589b1243084f1b40e4398498b625c0d42484b886308551131b46b026c4907614c268c215424c6d14441c1b49189705b1cd1b0973ac14c3107f20e2081d86d144104288630fe4d89285306a308b208249c2cc3992748c0c63f8970e60f42542546308a248314ac12e4a8a20194ac918951622361444d8b60fe228b21be0dc12a9588a1622545b0950663189b18475))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_86 : ClosedState 87 238 (0x8080020000000000000000, 0x400000000000000077507d4110000000000000) :=
(br 50
(k 6 14 0x11b0c2082184228b109a9582083905f1260e42285506e2489187e12e28826c3f1641346104d8b2434268a64a8278928e61fc4ac3a83906e1fc2289205c09e1cc7883a0e4188ba0d40f4308930aa1ac7b09525c79)
x88_h3_85)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_87 : ClosedState 87 238 (0x8080020000000000000000, 0x400000000000000077507d4100000000000000) :=
(br 52
(k 6 13 0x46c268561246583509b0fc08a134328d626c1e8f607a3b45e8ba09a09b19615a4a07916c4d8550c225c7b12b0fc4ac5306a2561fc0d4208651e44b8923a83a8899fa04d1ac5d0b716495)
x88_h3_86)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_88 : ClosedState 87 238 (0x8080020000000000000000, 0x400000000000000077507d0100000000000000) :=
(br 62
(k 7 12 0x590e61241e4208fb32c1961e42b07f17439a16024a462547f0e61963c8971442dc2987309e0a63681f8cb0930722e8f29583642b12e222355230e61b24244b8ba124124298ca3082786592e4540b4228da0be2a8f60f21ec3683ca4e1cc9b)
x88_h3_87)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_89 : ClosedState 87 238 (0x8080020000000000000000, 0x400000000000000077507d0000000000000000) :=
(br 56
(k 7 14 0x9238c3f88a8b20da8984d8c624647c9381a83d09b1fc1483f0aa12636897164790510f61b42489702e8791fc2a86912e2c83687f0f40e61fc4b8f2918fa0c20942687304d38c3684913c16a928f91c618e01c0b81688e25c6a8f203f08a1fc288f21543686104522a1747312e3e8228471aa248d60fe16c2789706112e24c5d0971ac75)
x88_h3_88)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_90 : ClosedState 87 238 (0x8080020000000000000000, 0x400000000000000077107d0000000000000000) :=
(br 78
(k 8 20 0x5f0c60d42481a84912e1fc1243d8c60922f8f20f11e4358630632c43d8ba07b1745303d8be1745b0aa079354358e90630f22e8531641ac1342d8971242981247b1741a82785b12e0a6238c606e3344b8f2308444588e91242e8198a607d1247b0492364442e8c236817ce906a14417c5d0fe1c61442e8923288d82083948c2492b03d1443e817d1b2561f45902b06a1743d85509718c611d435409c7b0f1232154248510c22e82482ea56144531bc11c2885d0e303a1243e89e0c216c4b85d12613c7504f15412e918550ea4646b0970fa12c2986b0aa2c8e207a07a308711a207a34c1705d06a255130d50e22c8ee02f86b46c858ba0ba1fa1751b14c1a82885d1c473)
x88_h3_89)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_91 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f8e00700000000000) :=
(br 60
(k 7 15 0x950661f42444b8761ec0961d8330f62f8388ae12a17c1c4570f625c6109507a1ec4987d05e41c2545f12e3185b8b91961263887b0bd0e217c1f42d2541c49709512e308d623e0fc3d8498ae18c25c7d8d60d64882b8631263e84a8be3283581f8c612c2f87b0fd0ce4984986b0f64b8d20fa18c278388ae20a13c4b8d605a4a83e89512218c5f1b42543e8330510ec3d88387b17c0ac0b87b09225c6b10712212a2f87d18c6f)
(k 8 17 0x348ce2f8d70630ce1584902a83f12a24c348be11c5302443f44c244510660a22b8748491a43c4450ca358144308be11c3592e05611c338de0b717c244494319be2382f89212e298350b41262f8670de061494245110ce358378d30a225c5305c3f4254531261782f82d12e092378450170be1bc510c60d72061545f0158be1246b0c609c339221291ae0de3587a46c138378aa25c610358a20de1147d12e1a6308a607a1bc24426867144298971a405a3e84b8930c22446b09a368228498d217c651ec16a0a45f12e1f64ac4702f88e25c6902d0de17c5102d1a61f61e85e8d50be3783785f1a41bc390ca4885a83d05203d24c3684f1444b8651ec71))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_92 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f0e00700000000000) :=
(br 63
(k 6 12 0x12912618c1f424c510de18c368492540c63e84a8aa1ec368a60550966b82aa3e0de144530ce0f6228cb08e358828170490bc1241c85114c1146b08e3281943c92616a11c328a612c41c7b0471ac71)
x88_h3_91)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_93 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f0c00700000000000) :=
(br 57
(k 6 12 0x1140e4b70820d47d07d0be2546d04f0a224c4b83f87a38817c930fe1f46507d0672d446c6d12e308388950a63486e84f0da2543281e8530ce0ce1c44f0ca3e8e90e90e23f8d606b16a3e89509549c5d8cd0f625c79)
x88_h3_92)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_94 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f0800700000000000) :=
(br 58
(k 7 16 0x930660d44b84119c2b86f0cb25638c178c61cc07e5a8d30de25c1cc3086f0ae288691f40e61f83986a05c248248c624c25c498f63280cc398560e624c7d8ce07e1a47b17c1f41f45f0fe34c1f4650de254530350de14c348338fa2441f5110790c62483e92e24c1e425c318ca0f22f8f63582f83386f4842d46989514c0fc3286f12625c630650520f44b8f60ce1542883d0f624c4b8491ac71)
x88_h3_93)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_95 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f0000700000000000) :=
(br 59
(k 7 17 0x1b2484339220de11c4b8c91f408e1bc9112e2546905712a2446103d0ae19c4a8ca1110d22580989718c7906509a12a308660311f44883e89119c1a4248821221e8708b70c6268488aa0d21e40c47d122328488c20f232c2492a3581c84109225215c790aa02e19c690490ce328fe0fa1a614c95063052104348fe25c1a86a89515c7503ca4606c258648651ec2444b8821fc6d03b0b514c3d84887a0763f8e20ce2541a84b8c20c2298710951a473)
x88_h3_94)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_96 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f0000300000000000) :=
(br 46
(k 7 14 0x1cc3a83a90b0e65982482f9191d43481c8691cc950b312e3a4464498c63144a825c5f1cc1ec4b8ea0961cc7f1c40fe5a86f0e625c3d8a60a60de1447f08e1c44b87307112a1bc4b8ea3582c4930f21264882f8a20e61bc3d87f0a2244358ce0961ac571940e68983d0451ac25c750661bc254388d21ec77)
x88_h3_95)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_97 : ClosedState 87 238 (0x80c0000000000000000000, 0x400000000000000077107f0000100000000000) :=
(br 45
(k 8 18 0x15c1c8248fe0551441a8f60ce2e8072488e21342a85d1bc17c3d8b902ea523f8951a436846c188910661247f22624c6b12e0370de388530522121783507b1221b41a8be126358ea0971740c41c84912e3a82a8d61ec368ee12a1ac3b89705d0951d42a8690ac73017c4b0620fc3f9220fe17c4a8661d43d89307f1c432c5b83f1d224c6b09e1cc790248670ee1e43992a24e0a4298731fc1243392224c0d4368931ec650950490ea1547703b8e24884a89a0923281dd250f21244b87624c2124a86912e238c60f61623444b8e51e63a8770f224461)
x88_h3_96)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_98 : ClosedState 87 238 (0x8080000000100000000000, 0x400000000000000077547f0400000000000000) :=
(br 62
(k 7 14 0x3d83386615c3b86f1250ce1c42e8c610c1ec510a61940f63982786910c1d85325c3ac2ed2306d3ec1c47e85344c4744b83b47c1243983b05517c7b05d1aa4882f8490e61544ba2e49819c3696e1661cc71036a42344530e31f214c23877174248fe0610fe1e4f3048a3e2487786f0d214c5d07f24e1a42a8e20521cc298551ec9b)
(k 8 19 0x9a0771a61362d86f0be1c42888a0f40fe1dcb50bd43c4d24408a0d4498228fe1dd270499221fd1f0930fe4d83d1e40d4698dd0b60c6378498911661240d6958b348c8e8939361dc790f917a1341e47c8731fc1e493136388aa1212523c8730731263889483c8931c47b0be0b51ba488731ac3b834c9109116a49c7926c5d00f61dcb51362283d06f06a2a84d24407a1142689b1fc790790e2498c21260450aa3b87c8e24888783508a1547925c16c358ed0ee0fe1cc4987b09125c4d8f232825d2503a17c4984d8c517a07a1543f8d612e2e84d8ca12e1946e86b1dc25c6f244690fb12626c278374c522a0ee4b8550de1949103587b2441ac3d92e24c2449b1e46d))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_99 : ClosedState 87 238 (0x8080000000100000000000, 0x400000000000000077547f0000000000000000) :=
(br 58
(k 5 8 0x1f4cd07b1042e83187d24c1ec4987d0711749b04985f23a1acb903d8fe4d8f207d49c9583d8ee1e497)
x88_h3_98)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_100 : ClosedState 87 238 (0x8080000000100000000000, 0x400000000000000077507f0000000000000000) :=
(br 74
(k 8 18 0x3d08e0c624c5119c4d86b09b1b41247d0670ae1ac6e87d1261221f42a89b1fc710498ce12c1146309e0fe18c570350ce1c41f86316c43c918450aa26c6b09317a288f207f2d41c45b0228e20d4791cc1363f8488e21363e84887918c398488d624c6f0b71360d426d250a60fc3483f8e23a81247f0e61a43586d0730fe388488a2122494498331bc13c3986f0e23a8ba0fa39c6e83e8f206a0ac6f0790da3a8be04996e9283a8790aa1f83f8550791f40fc378390f4368e206e16c4907907216c4d86a16a1cc1e85b14c0d626c790de338c218246c7e87305f1d43c92e12e1e4124358fe07e318249260fe2e8671221a43681ac4d8fe184488de1aa25c338791cc65)
x88_h3_99)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_101 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077707f3350100000000000) :=
(br 51
(k 6 10 0x7222a0d4064530ae0ca359220572449708a83b0ca4888209715c3f8c21760760d43a8451ac2984885306610c5705f18449)
(k 8 16 0x6303d13c3281b84d07a08a1341a862299250378c61c80682916e0e432c311fc0fc1a9250910911945315414c1d4358650a64949125c07e1943585983592e299222081580aa3185f0de158170d624c4ba4a19a0c47b83d01586b48c598652124889714c0762f8550eb0be25c650fc5106f03e0cc328488198aa13c390588de05f2443301a9223284309e1881492e0aa06e1542986f0fe2549110425c0c44a8971220f84b85a0ec2545f0b90761943f926288ba0328d6325230821e61745103287524c3b86b06f06e15c5d24412e48885837144550550822983289112a3f89206524424c7f0912543e40cc7f063254358934942542448e92748c1d8888ae1945312112a7582447f0861ac3b81ac299222545f1241f2158359262cc5d05f05d24c3a82483b0ca1f8358a60ca2445725c61))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_102 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077707f3340100000000000) :=
(br 52
(k 5 8 0x928491fc1262483f0610d62984325c1261dc610431fc5d0970a618c67)
x88_h3_101)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_103 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077707f3300100000000000) :=
(br 54
(k 5 10 0x490c22984305325c17c9502f81a19c91095242318338490721442289512e2446b1210d612493)
x88_h3_102)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_104 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077707f3100100000000000) :=
(br 57
(k 5 9 0x1d42c424c513f424c4ba4a1040fe25d251844942e8950c224825cd506a4945b8fd07210467)
x88_h3_103)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_105 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077707f1100100000000000) :=
(br 61
(k 6 14 0x10307a0e6308328fb1540b4248731b41cc288650d70d29381946b0a61dd231964b81ac970972d46480582a07c0c42904912e1e8128de0aa1ac4b8a202e7886482a8de1441e8530310ce358be2161541d4630fc91)
x88_h3_104)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_106 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077707f1000100000000000) :=
(br 56
(k 7 14 0xea11c25cef07f1d22541b42b851464648d609a0d624c910931541542384f1262481689325c25c498c21d81d4b519216630c4a8763384b84ba323241381f8da0720fc3a87a0920f45114c1964882549109125c308760551bc1e85114c3d46a89524c5f02908e1bc0c4610d31b4338c60530d64889703792225c550da3d81e81e83e0ba24c2f8a225c73)
x88_h3_105)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_107 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077507f1000100000000000) :=
(br 77
(k 7 16 0x1629586909224e0a42883d0923883881687b08e2e86b2443981ac1f9221743489e0294943d8aa0710a2068490e91a46d06b0bd3e414c1fc711241dc570e630824c3887b0a64543481a318958f30d23285991506908a1847b02908e1943d9221b4670cb0de2dc95)
x88_h3_106)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_108 : ClosedState 87 238 (0x8080004000000000000000, 0x400000000000000077507f0000100000000000) :=
(br 60
(k 7 17 0x5a4a83883f0570fe3382f8ba4880921582305e18c7f0b71221c43f92a1863ac2787e12a30c2287f19c308d616606a1441f8671ac908630310ca2545f0ec4ac4882485d2cc1d85b8711ac0d4369de1bc93022851494254670921743303792619a0c4328d61aa1d92e16a13c3583f9f212a8a85a8eb0fe1b449127194679360a21be4a8970b526c73)
x88_h3_107)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_109 : ClosedState 87 238 (0x8080001000000000000000, 0x400000000000000077507f4804900000000000) :=
(br 77
(k 6 12 0x3d913045184238912d5270348671343583509111c750268931ac238410e22a84883d8d50fe9387517448c31c38a4e2446d03786135c868470710de0e46b0930da318338d205b0c66b90714438c878671d495)
(k 8 20 0x2e4858918268aa18c7786f216488668450da1d49703507a1542e46d2163f81149106b0e68f83d02b8932320fc9104b1263f84717415c15c3786b244498aa172244498da1ba48c971c41261342a8d60920d41f87118c0721146b09318c2a83f0e22784983909a08a154388910720fc6b16c03e24c6b08e1341d83784f0b618c3507f1241f83587f1c4511231221340fc228d60920b4488a2338608cb02d12409c35823a523886707e23e3181f87108e288ae03d09a358198ce1fc244198a21862d8198c30822b81a86709115c498c63a8388c703b0d60d4388370b6378d307e06e338c20d60c21d5250c60fc3387125c0e42a84f0471bc0b4378a23680b437a4a37c1f8d20ce37c19c188411241ac711cc95))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_110 : ClosedState 87 238 (0x8080001000000000000000, 0x400000000000000077507f4800900000000000) :=
(br 50
(k 7 16 0x2e46b12609124c1b87f0931b44906b1260b88e86a09524c710450920d41541b8b60da3584989513c3f83f8e24d8114950359262d83b0331261ac1d87f2441262787f26c1a8ce12618c338909362e80ba1d49b0e25a8fb08a3d80d64d92612619c951cc1143a8330b615c4a83d86b24c304759363085c8b30c6254388c30c23ec97)
x88_h3_109)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_111 : ClosedState 87 238 (0x8080001000000000000000, 0x400000000000000077507f4000900000000000) :=
(br 59
(k 7 16 0x2283501a96a3549107a2421c43481c8671ac19c9b0de4a84887c9290de2481706f0d43884a9362a82083484524419c950ae328878b719a122254670920cc2546b0cd12a4d8b609230c1484a88212a3884893616c6d03d08a1543285703d0664a8c20aa1a45d0711cc1c46190b0c23ec97)
x88_h3_110)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_112 : ClosedState 87 238 (0x8080001000000000000000, 0x400000000000000077507f4000100000000000) :=
(br 47
(k 7 16 0x1dc369721c49588381ac510c63881a8490d209e288714941f81b8ce4a80e44d06a0f41c4550da22232c6f24405a1a42892a4d82dc1f92207e4a83509519c3989b1d449c8586f05505a0d41e8751224d8f612226c3d8ca1361a43a811c3884b4946192e1ec6101b90b0de26c9112e30c5d)
x88_h3_111)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_113 : ClosedState 87 238 (0x8080000400000000000000, 0x400000000000000077587f7000100000000000) :=
(br 59
(k 7 13 0xb85109519c7e9110920450b917c8c87f2444a8a612a1220e4288611148c85f16c4a42d9190de2543306d12235817d2303612a308690951c47993607117c2284d8b11223fa4e2460f40dc1e86b244254228b626c2d43889b0de3085501e8950ac4d84519c63)
(k 8 16 0x512442082082d89a14c34c918491260e4470398820e4488de0da15c378930a62892a0390921cc950511261262d89185b1263784d2446b014c248fe1cc104670a24a8218378a606a1bc6b0b60a61ac2e86f18c9105985b0d641c1ac632444a9263283187309112a498670fd1fc6904aa3209c1b85701b8fe2884a89116c0de0f49485b2446b06512a2e49305d0378652442d92a4ac49835a4e318e224e06e2cc268df0490ce1744a8c6488345231e618d2b03f8531f6918331e624c510fb16224c4a8350b612a8f8254b307a2e82d84924e358958aa388208630a624c7984a8ce3493601a87a15c378730a619c950430fe14c1145b0e624c651171230e64a8931e61fc9b0328fe2542d8631261660d49b1c46106103185b0ce14c499720520d4278ca1ac1741e86b1c49103397230c1c92a12a1262886106b126254710523cc9b04896e0d48d8cb1a45f))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_114 : ClosedState 87 238 (0x8080000400000000000000, 0x400000000000000077587f5000100000000000) :=
(br 61
(k 5 8 0x1624ac650910ca3583482d92224c710451dc2445f0388912d4698650910fe1743590f1449b)
x88_h3_113)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_115 : ClosedState 87 238 (0x8080000400000000000000, 0x400000000000000077507f5000100000000000) :=
(br 75
(k 6 12 0x2443041c92a12a2f88c89307232819c2b86b25424c398ca12a2f8a21263e46103592224c6906b0be0b61ac951263882486b026922254330b6122254631dc3cc318f90d21cc7b)
x88_h3_114)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_116 : ClosedState 87 238 (0x8080000000000000000000, 0x400000000000000077507f5500100000000000) :=
(br 72
(k 8 19 0x838492543d80f675897114771260451ec1147726c2b8c20572540f312429897114770308ee3d81447b26c630770c60f62689b0228ee2544d8571841dc3f8aa2d86e84d0530511dc3d8970b62a81a8950aa308ce09700303e0ec451dc08a3b8a6254690248630a24a8309361a41ae0f41a9363d8ba0a205149c4d06a0f40fc550331742d4628950971a40d44a8c20d21e8551dc5f0490ce1741984d17626c134550350aa298498bb09a0cc2e8550d22d83705d18c0ce1444a8eb12e2282486712a2f8ee3282a84d0ca1a4288288ba0ba1343282e07e12430913072144670898690a22482a8350ba2f8f60d22547704d0aa44c931ac1141e81e8a208a08a4d86b0a616c3185f15418418c228fe4a81e84512a3483187f1942542549b0ca0ca2545305f1ec5d1bc1252362f8671dc6d)
(k 7 15 0x62182308410aa0494ac858411250922e81983d0d306a2d83905d20e19c6f1363087e8491347f1231a61bc2a8699230be308ee1261140d41f8aa126124358ba0671848391b0a6174154338be3b8a204106212411451045126308fe03d174338ee3280c4248fe0be3b81a81507213c3b86f18424c3b8a23681b4771a441c2f82b0348960c45305f46c97))

set_option maxHeartbeats 8000000 in
private theorem x88_h3_117 : ClosedState 87 238 (0x8080000000000000000000, 0x400000000000000077507f5400100000000000) :=
(br 56
(k 8 19 0x4981c8a612c4a84998a3780bc950931740f44a8ca134630630531849b09b04d0ba498268c62b81581e92616a0f42e8de1f61249b0931545b04517a24c268ce08a1942a83d11b254094178931745f09509508e7184903a16c45c2d83d12a2f80a85b072134671ac11c1e8338930d66289509516c194551b40bc1d92b1190aa4a86b0299222543596e0652444a8471f612a2289207a7c82384d07a194e31fc3141141783b1363f81e8650fe4a8e601c92a1542f8690fb1141146506b1743e44d01ca2e2546d2449706d8450290aa1941c86917c910690e60732d51f2541225a8209663a49b1f60be114348b1073254971dc1741fc9b12625c14c0f4268551249285b80313c2e81883f18c3581a85d0b60f45f2447b)
x88_h3_116)

set_option maxHeartbeats 8000000 in
private theorem x88_h3_118 : ClosedState 87 238 (0x8080000000000000000000, 0x400000000000000077507f5000100000000000) :=
(br 58
x88_h3_115
x88_h3_117)

set_option maxHeartbeats 8000000 in
private theorem x88_h3 : ClosedState 87 238 (0x8080000000000000000000, 0x40000000000000002200000000000000000000) :=
(br 86
(br 82
(k 8 21 0x6b1c612e24c2d88a8971c42847323425c1c42892a3b81ac9711a4440e64b9423e846431893184208598d212c1cc328e20e624c5b0c11ac1cc2d8630d60fa599423f83883f98216c2786f02506b284268e60e613c3288641824d1b0e64543f87d0691264b83f9423a82344b8e216c25ca11063c82687506d1ac4186685b0da498638930a63f8f606b0f60c4208fe4548883f8611c48904904910c308c10491427c91b22a19612c318ae16e15c608670963987e8c10963c82487f1fa12c8d0ff05f15c9721445413c3d8c70b6454731150d21bc6d0ed0c23c82184b0d60963d8e30571cc7f0730961ec8520420c2e83288312e368308e612e1946b0fa0926883788308d17c398632140fc288b20a21847905310638c1f8fe1d40e4418570fe1ac15c6a865064a10591421e4328f6092448418e30b235c358752048b0c50a61f41cc3c88512e4683388542c40c8587f22c87)
(br 80
x88_h3_0
(br 84
x88_h3_1
(br 69
(k 8 19 0x1942a8418a2172144328288c61047d0630b6368208510ca2e81b5130c6344328c218a10645d1f0ca2323781f8d626c26c268a20d625c788c63886a92b20613642c25cd91ac3081a8e90c63f86c8971b47905108a18424c358e20da3c8ea1ae1f424c2d84d0f2358fb1c209224c1a85d1a21c4752040da0c4289960fa8983e8410aa25c7109608225c5d08609e4090e0e217c13438a361f4298f606b1242343aa464541d82f8ae0ea3286d0728a2384388610ea398810f64c82885d0ea204174e307614c2f83f0790be2043a8d612e8982e85f0ea4d88a88112e4c83f87516c17c2b8510862044b85b2341ac719262c8638e30ca0921944b8e21c63983a8611e44083c8f6428229191c23141347f1fa0ea6f85e8830d63881c46b0b21fc790c92042047d89726489)
(br 67
(k 8 22 0xb25e83947c838450ee1341645d0830ca1dc510d20924446f8451b41643b88309a3c82281884903312e3c88e45c48c3484109a14c7f0790ba164551d420c124751c41a41d90b1f6104708638b60b2254510e246820c790923c42983f8c70ca3587b0863e86f87b0c3066238450fe45c3e9122061e4398490e24c82184b1170aa418248d609208c630e60ea3d93a0b21941fc6385916c16c268730ee20c2c8f20722188b8fb08e4e90207343c208258530e62a8970fa0e2318398631ec85)
(br 76
(k 7 16 0x36c8684d83909a0be1cc4d8191842b8888732747711922218c4d8731f41f4938951ac0b60944ea2226c1cc4d87d2323584a8c23c810d270da0ca4e83585b0e64b84e8c2232184791d40ee888718f326c3988889b07616c398e2222344208d61847f03989d17c1ac750390aa1c43a8f21fc7b027a4e0f68a8218491b43c83b8e60d61cc3b8fe1d24d83987913a1fc6120421e2743f8b62222044b08614c1fc7b1031ac89)
(br 68
(k 7 20 0x126144298e10690ee19c708530ec3c84991308a1e4610931c411cf10f110c30446c658c21e43890606d06f0da7e84d25c1348506e1c43c89612a0aa254290e111c228728451844547916c384419112742cc948790430de4e8e11ac44c2289d0e21e47b08883f20c2986e87610c7884b04916c13a928490f2358850eb22e3d8fe1261c21dc2f86f16c2983c89d1ac3c43c8f62c819c2484f2744646d06d0ce3080b8471ca1741ec611fc81)
x88_h3_7)))))))
(br 84
(br 80
(k 8 19 0x6283a86b22244825c6519a1721747509b0ea368f60f62244d8fd12e3347d11105d1ec6684d8890ba3e82e8ea3786a86d0ea07e358c505f1363d87d1c40be628e519a1f41241d9123b81f84b0b23348788885b22a359061250a6418770fa3980ec331b617417c2d0aa23a328410331f40f42988e2121cc830d71bc8509b1aa0e2418418891ec25c750d510626c6890a3c81941fa4a4443387b0451361bc3e8e239c3c8370472121bc852041022491b07d4442e80bc6508a1746a8f624226c358611c40dc728490fa11c8504d0fa214830194e51249122c14c1d88508617c2148b0b60be1a4830c60ba19c428de0ce10c2d8830c63a82f8e61dc8d041a2a1bc3241b84d0cc39c4683321a808cd04543c1dc6b0cd0c63c8168851361bc718732044443887b22c7f022a0220e388258390f64188104523487)
(br 77
(k 8 21 0x5d1ec358630ce194378df07b06b1942d8671a61bc8902e8fe0aa3d9322462442d84708b1bc690370c60c68a8da09934c3185b0de3a84c8d30de0dc8106505b0460d4dd1a61d4710338990f61c4650a20ae2d8838810ba1ec4c8de3984885f0ba1ca1547b05d0de3a871132204770d520a42c4483708e19c368771e42f41e46d1021c447c1e8d72241e4388c60652243184d2461c47512307e2386a9090ee2c9060e2102888670e63e86982a88e1f411c790d21161043f8330fa1d44487920c85)
(br 76
(k 6 11 0xd119618c3d9151020d116c298630e60ca3d8ee0de2448c84e9a2358dd04b99642c3e8731021964e8e31fe1dc71)
(br 72
(k 7 19 0xb625c3a91212e164648e20be3b81f8d610507e25c2d8ea1c43186b0d212618c850ee3282c8651923e82ec2d8570dc898630652946f00fc259ca2491601a10c3388b1fc23a4442688a44c1785b14a1dc3541f85d0ce359020e22e43b90e0b221c8e84b83b08618c338fa1dc8d)
(br 70
(k 6 13 0x930b23285f06522c4082ca3a24206c4144388112c24c3b0bb2421645308612e174438b64481647099a1041651310e2048309088110e4494a2020ec45829461102888fd1f4424174630e620c1f51107d20477)
x88_h3_15)))))
(br 80
(br 82
x88_h3_18
(br 70
x88_h3_19
(br 68
(k 8 22 0x10a1b42282791309637432916226134328b609a12e0fc2585d09215c268da1ba174690e51f45f05f0ba1242b8ce22a4746382d0c5116228298992322f88d9360be26c5b1bc1b4328728453245990b19a1f46b08507d114828868be20a3144d87d0ce2e86583f0d6134651ec1361a43598e4347f8cb07d09a3283386b0b62b83e89b1224646f1d437419d2509608a2e86f0921ba2f82d8ae3b80ccdd19a49440c198de1d42f8f21320d21dc970b61740b6068ca18a3342e8da1d40dc598ce4083150505a3340b48507d10a3b8fe0610b24290f23e06b3741f84b0d2314408da20625c848ba1540b44b8811d4668428753948302e8970ce6284d19a1f41026584d19420c3e8ea39487)
(br 69
(k 8 20 0x4b83582f83d1a43c8552d404c6f9aa0de6283ac4b8aa308374268f21846284b8d22e8358cb0de0d41bc5f0ba3281e4379324443284c8ba4081146f0a615c4d88103d17c15c4d8811742c8218810ae3988389718c174378ca4281cc3c88108e19841045144898308ba438729210c51ac0a2358ba0a20ec2a88314c3141ac550ca2142c83d17c1741a4378d64ac328850c24d8e21b615c2588104505a46c0b82587908518c408be47c8309909b3042141a8411368884b88505c6f0aa1d21540d49b0b90ae1cc4b8a63482184d8de154348ba36847c1e84d4740b41d8650de828299aa1ae0ec450ba2161343882e08221c2ea2224e47c3285d17c7b11f20e16a2282d19a049154419aa2461543286d0a23ac471fc0b4358d50530ca2043d9ae4741ec450650e61ec4b90a0714549b07124e2f81f86512e2e8fa08a0f40a21a41d0c603c0d8aa1344548887b1f4368378350963288388717491)
(br 67
(k 8 17 0x9a1a43a85625c8a80e4750ee12a168158ba0721544d1040d21c435a2a0b42387744c354168fe0271d41c87705a1988887b14410410c3f8660f64445103d09210c2d8610951fc6b0ee22810a3f8991149384298e0c68a83583b0ba14c671f41a4268510b209a0f4750e21d641c4b8451f20b4610610a21343a8350971745b0921aa14c1c87105a1dc730aa4188687d1961742b8b90e22460e47f1e40e242c1d92e05d20c1d8e612e2485506a0e63484f09716c0ec2e8690b61ac6703488a41c3a8fe0663c90209e0a249c5512718c3887f0761a2394c50d242c91)
(br 65
x88_h3_20
(br 64
(k 8 17 0x2cc2b87904a84d1c4114650d20960b46d1fc07612c7905b096328430d210a3946d17c0b41b44289509a41c068be1662e8e60330962283b0be0be368264430ae2e8ce0be0b44a83d09a02d13c6d0691941c45d1ac1b4268cd05a3784443f8861b63ec730d72522d8158431e219c0d84a8670e22785b0de358ea0352141681d86f2640f5250e21e20ec3483524a264671210f22d4848991747701d8770ae4b89483b0ee0ac670d61ca25c6d07124e19c8785d12a398fa0d51543947503f81a3287d03719a3688e9090e6428888851aa6286a8851642e93607612c3488e9ae0bc0d21f43388a3584287f1ae0bc9b0990ce25c7720e0b61e44290d0a21345f01d1362144b9091747b)
(br 61
(k 8 18 0x4d2d409a2283512e08a4d8c205f21e47cb512e0f47901e96a0c222899164134178628be3484c83f99607a9284d0370ce10c9b0451bc26c5f1941a42d43592242c328c51362e80b49902d0c614c9707f0ca22814c3585a07c2292223a1949b0911746d02f0ba17c7304d23e31425c6d0c51142f86506b1362e8e20970e2328264fb122114388da1747703381d0721b42c8530de228d302d0de1345f03d12e18c7902b0e614c1c8631362e90a0c60911a4429fe1363f448a461222f832a221ee1ac7109112e2e8ea08a34c0ba698b724444c5990a0a6244630610ce1bc9b0672640de228da13225c730fb0da1cc7e8991c47d)
x88_h3_25))))))))
(br 82
(br 68
x88_h3_26
x88_h3_32)
(br 69
(br 68
x88_h3_33
x88_h3_39)
(br 76
(br 68
x88_h3_40
(br 64
(k 8 17 0x3f8ae19c34c5b0431bc1447b03b85b09e308750ae0821dc670791bc950350b709e5c83a8450ba2144e8ee09e10c3792a2f80964a8be0cc3387b0970f62cc5b10e1dc2546f1940d49287b0772742785a86512a2746f1ac12e3a8fb24a17c3d8378d60de258870763880ec9506a0863b86b1d20761ac3b8e23982584304b12a0cd290e60be2cc428770ca3d83f89d0ee3845b0c10fe4844884f13a09e1fc6f06f2546b0551c45905f0720761ac7108e1541142f8f51441ac39a320e6378370ca0d610c871f434c1d81fc610b215c2f86e07f1e4698570e62a81d43704d0b22545516c3283fa2e3241b4710238773346a8911bc9b)
x88_h3_47))
(br 67
x88_h3_53
(br 70
(br 65
(k 7 17 0x248c61a4268510ca12a6582f83309b0f4114318ea10c6d03792a194268630ea0f4208aa0fe1942182185605c298711841828d87f0e2404648448610e23a8b604946c4084b0820cc388e608149c3f8d50e22c8268810e6454938408e21b44f1292260cc288631361f42042889b0fa0b83e89e1645d0d5075404888611122042d87127437432814c3f8c21a4249921c485)
(br 68
(k 8 19 0xcb2220f212e308650971b4930cb04a8f21b46684926c1244b19c24c4d86d0d21e41e44b17c23612e369262361b4670be2982983f0d22048784912317c1a42985d092308278610b21547916c0d42e84f12614c2183d1210a625c6d0e71d2338490bd0ce3c826c6705612410c1d89b1746104b16c6f0fd02c8960cc790cb19c0ae258431b40ec2b84914c3242a85908e2d8ee09a1542c8258ce13c2f8570de0da19c288570be184378a60922d93a0ce08c4d8130ee14c12c1bc9b0a61dd2509313616c3387909313616c6109e2f84a84a89e36c491c40cc4983c84d0e213c670412221c44b8de14c23e1642392a3cc6d89706613c3c8b63a8218c303312c0cc5b0bd07a10c530490a22e88385b1647f)
(br 66
(k 7 14 0x22e24424d1d17c1bc80848853126749131b612e3c8e206a45c0e4248790e62082906d0ae2044e8731c4770259662683f8630710ee6285f1641d4298910961ccd709707232418a9484d0c6488218330964085905f126308628571a42440b84f1c46507110208a17c2384f0a615c499221a40cc630730f220424465052878858590d21e45510f08e0e23185919c9b)
(br 64
(k 8 17 0x9e11c19c6f0860971041a82d89322219c838218ba5c8638432545f04988612e244570491bc398658ce3e815c339262cc1fc2f8862422e84b06716c5903517212e1f87d02e12a2482585b0fa2e89a09509616c2787e0d41f44a8ce0621f45d1944746584709a4e807c348971cc3682b93a19c3782785d12c0ec27447095164888b63886b86718a1221346f0e64240b8430720b6174948710963283385b1642dc7d05a02e0f42c8a207612c3993a3b88a8370d213c3c86987d0711442e8550d23983e8490f22446f0730ba1bc248c206e1cc2384f0ae1bc6d1090de1844a8ed16c9b)
(br 63
(k 8 18 0x7e174410920e41d8238391840e4510b90822540ec218d20ce1222d863096288550ba1b434c750723b82dc930770d21243387606732c288350ba31836c2e9221a4431f4122248410721b42a8488ba1662545c8a22423247d0950921b46114c222424698ee4e81bc908fa19c638928491dc104198791d448c2a87d0de4a89a0c619c3e8318ba384788430762541742089606a2541f87989d12a298b62c81881a88202414822893124298390a2164668828630761dc690c232810523101124858690690fa2883287d18473)
x88_h3_59)))))
(br 68
(br 78
(k 8 17 0x33174218124b311c6706b8470b2258430662f8254164488da15c2446712c12c3b0863b819c970ca0ca198470691c2196328be10a1c45114c07e3a42286917c248b607214c28817c3ba42348de18632c1d83306f14c2d8fe05f0ac44c7496e0ae3a46709208a1f8349050a22985b8ba196144598470ba388d60491bc848d303f0aa1bc3485314432c3785d0be3281e87f1e417c2487716c1bc1bc3f8f21946b0eb0ee388f608e1ac2d87485d3242f84b02f8ce8c8659110f6289020f613c1e8810661640922f8b608e1543f8d61c483)
(br 64
(k 7 18 0x3885d07107720c1f893093055174388218660e21d8be12c12a1b90f15c304388de0751c47483f0ba1545b25c0be1449504708615c1a85d1f41741e8471940dc750238ca0b43d84b8b21d45519c17c3c47d8750fa0f49712412a2f86f06f19c34c378b62782e9360ba3142786985b12a1bd210e525c25c1a8951943342483707b0de258ce308728ed0e219a6485f02f81a0d41ad1b0ce3284b8961ce124389363682187b0c5494878490da3347f)
(br 65
(k 8 19 0x650650f42e86b02e8510be4b8fd1e41343284b0a606a174198750be4d8da07e12c2f83b0791948506d13642c3587b10c0ac1b84310a0ec1a4970970d20f86e81f0c425c228ca2c81642f8360a42984505f0b21b84d90a10a14c2f86d1344902c86521237c370851fa1486f85d0f6214450791fa4d87d8a627821434a160c42089b085144550490ea1940ca8d8971b413c3d8f22d83d8691721741e44b88541c1b44ba461ca13c4985b12e114288ca136194288923080fc2c8650c210cb70ba08e10c3289b2142dc4289208a16c3084d14c658fe0fe44c3584283c91d44c35a4a1243a83a89e3881ec3d1920ba17c330971d40c219875124086248b23b88d8d308604e10c5c8311fc26c258da24610c6110908534c218388c23282287f0e21344908513c6f)
(br 63
(k 8 18 0x1745103d09a3782c8288d64a83d8f20550ba288698e70d607c9501e92a1346f05d15c0542b8f29282681dc1692a154670f68781ec4309616c07c6b0741442283d09a15419c2d8410ae26c5d0cc1fe26c9518a1744905517a1dc1dc793340763783308e1442486589b15c8504d8330b67582284945c1144888510c08a8b8a608a16c3c8ae0911145119404c1145303f0ba12c6b03608c2189b0550de248da0470a2298330861ac124428760ce11c2e8851bc32cb909b1347d)
x88_h3_66))))
(br 66
(br 78
(k 8 20 0x1a23c8430aa0f23282283304d066288590c324a074258f20ba1f4498511945f0950ca3140aa66897184254590fa33811c4b8ce04b0f42c8be13c710498e219c530ae0512c42547909216425c2a85318434c4b8e2318324288be11c2c4550ca1f41543890614c6f07e9211e40fa8c8d707a14c328a20aa254590e239815c24c5d0ce1945107d08e388591fc4ac20c710590f2598ea09732c2985f1ae2cc6287f1a43c4688410550a6254610ea0f22c8398e23b85982e86f0aa4181e8550d245c5f1170fa328530c912e3b8f60e60a22f83787f0e633c8b92a1a639c258731c41bc698971dc81)
(br 64
(k 7 19 0x1d0de1e41991d05d0760d4178198431261cc5f1ae4a88b8cf05e2541fc2e8950960cc3d86f07a9481ec5f0dc3c8ca09505519c3f86f4a4470951342447504b0ca0966781845f45c3a8d708e3b89487b0960e60e42a92a3441d49484b0aa3b810c6709e1dc1984b0ae1ec6516409a598c50da1d4398e2192254698790d30f22a83d8721c49b)
x88_h3_75))
(br 64
x88_h3_84
(br 65
x88_h3_90
(br 78
(br 44
(k 8 18 0x698dd0be0e42e83881706a174730b30350c612418c710b64a83f0951ac6881b86f25c7904a8f21cc6d00acb7092928f30ce1c4298248530e2598388670a617c691f41263e4318571f43985b12e1bc358488da12625c7918408e41c2ea523e411c2e8e225224c7c8a60714940b42e9d2358fe0fa254488488fe1740dc7919405c24c3c87e0d42545307d1243c4358ba16a374710f90a63f8ea0ce0d42486b0f302e0d4358731aa3f8338fa25c2e8228a60e625c2e8e21b477)
x88_h3_97)
(br 44
x88_h3_100
(br 62
x88_h3_108
(br 60
x88_h3_112
x88_h3_118))))))))))))))))


/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp


private lemma fact_lor0 {f : ℕ → Bool} {v : Bool} {a b : ℕ}
    (ha : Fact 238 f v 0 a) (hb : Fact 238 f v 0 b) :
    Fact 238 f v 0 (Nat.lor a b) := by
  intro x hx h
  have h' : Bit (Nat.lor a b) x := by simpa [AtBit] using h
  rcases bit_or.mp h' with h1 | h2
  · exact ha x hx (by simpa [AtBit] using h1)
  · exact hb x hx (by simpa [AtBit] using h2)

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ h3 h16
  have hxq : x = 87 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 87 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, by omega, fun z hz => ?_⟩
      have h := hs (z + 1) (by omega) (by omega)
      change decide (c (z + 1) = 0) = decide (c (237 - z + 1) = 0)
      rw [show 237 - z + 1 = 239 - (z + 1) by omega, h]
  have hfr : Fact 238 (cells c) true 0 0x8080000000000000000000 := by
    rw [show (0x8080000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 79)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc3))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000002200000000000000000000 := by
    rw [show (0x40000000000000002200000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) by decide]
    exact fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))
  exact x88_h3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3.result
