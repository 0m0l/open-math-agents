import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2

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
private theorem x88_h4_2_0 : ClosedState 87 238 (0xc100000000000000000000, 0x40000000000000002690ea8000000000000000) :=
(br 77
(k 7 12 0x790690de18c368fa5b86a8730ce2a4c90b71221bc318ee21406f12e068671f411c7090a3a82784d04f16e2b84b8852740ec4e87110c338338ca1cc7b0909092228684b0e61dc33c398d21521242d8731bc1bc6a86a0b61b4548771f481)
(k 8 15 0x4e8448850851bc3184495205d14c2d86b1f4b70c90532020cc358fa1c46903491f1525b8f20d618c2d82d86b33c648d51d449464897038a4a2444b8de15c30c5d0c312e3182b8319292144b8d50ca3a83487910a0924843ca524083a9210d612e5d8eb2744a44b9523b825c244cf21619c244428d62a40ee2a4971f43c4430ec2522244845f33c570a912b072428ca0910d6338850a91863245f0338fa3a849438a42066948911dc39c7092e4e83785b06710a8e8748330862285d05b06e1e4338be0ce394772047b01f8da074288378b22a42b85f84721417c19c5d0128da1e4548ea0be4290205f1f44293a1ca0ce3948113a0ea4281e454902274428be3d8728c90f60fa224a91aa4b8238448fa16c4e83848113a948971dc73))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_1 : ClosedState 87 238 (0xc100000000000000000000, 0x40000000000000002690ea0000000000000000) :=
(br 63
(k 7 15 0xe63483919213a2dc238de12247c5f89d06917c7b09286b0de214b718c10444c2093a3a83481906e1ec3584b0e609a1981a86d1521cc208be0454743a87308e3782084d0be3188785f1940d21cd1d0ee0662f847224810c90e21bc3445486f2049b)
x88_h4_2_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_2 : ClosedState 87 238 (0xc100000000000000000000, 0x40000000000000002690e80000000000000000) :=
(br 65
(k 8 16 0xfc3389704747c1d86d0c30ce2283987f19a12c5b8791dc0f22444d8922f84ac4e9130d23b91f0be3d826c208a944c09c1f84b12e1ec4f04b87f1044d87b1863c82150d1da17c3f897274750d112e1f23442283f12e1b42f8d212e3d87502fa1a3443a86d1dc5d09288a24210c3d8b713a3b8618ba1ca2f8638612362a44e8ea378548908612dc3d89d0a90da274751f21fc6302a9271c207e1ec410e21f47501d0763487f03f03617c0e87f18c17c6f04ba1a18c25c5f0de0fc5d1ac09e1c45d06e1d41f86f08a21a274398a90de2f82585f0d23b82f8a907e13c3787726c81)
x88_h4_2_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_3 : ClosedState 87 238 (0xc100000000000000000000, 0x40000000000000002690680000000000000000) :=
(br 71
(k 7 14 0x922141fc0e41496e09a0ec359863482384b8e626c2084da121ba26c6906b4047506d84f0b2154750d22f86191b0ba3d83b8399861fc0525b8c31b63a85d0f60621cc2e8be3181a4b70f654843c19a421ac8c85f04b0d63482584118c1dc9b07711249ca90f64081841a8730ba1b4690a918c3d86886d1aa3a83383520483)
x88_h4_2_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_4 : ClosedState 87 238 (0xc100000000000000000000, 0x40000000000000002690280000000000000000) :=
(br 70
(k 8 14 0x1022a44283785b1222a411c2280306609c488a94a4770670ee1520dc40a4a0e69481d8571e210c3984f2147b0cb19249415c7da220e42583e9131224946f07306f1543ec691222683b8730f618c548be0962145486f0e610a2a45f2047f0f706f0ce909190318754543d89e242154348ee4940c63383789e0c62a8771748308508536c6487f0b217c31818c2590a124810730aa1a4309520fe204318a90824191e0de23c3381f86f0ce115210670c2214398ae0b61cc3088518c3b8488850864850d08520418c3d86f0378211040d1649b)
x88_h4_2_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_5 : ClosedState 87 238 (0xc100000000000000000000, 0x40000000000000002690200000000000000000) :=
(br 67
(k 8 22 0x338730d609a2fc690aa0b619c4505117439c2387908225c31c4b8d23a825c510ae388728591a216c218488d630c6f0430ae3ac3d86b0591cc770970661041ac4b8731bc388571941342b8218d6318448530ba1149382a8491221ac6f0b50e613425c6b1d43882ea164183449706f19c3c83587520c114711f41dc20d0b0b21cc1dc6b0c615c9d03ba260724184b0e922637825d130de2e8418e25483b82787713a25c5488a19e38c2b85493a25c7521419c43c379271cc2783784321432c749110624e84e88310a248198f208916c3583f25212ca9204214268350d21f40dc3e9aa3b41c83e8530b60963187b0822288887b0b61c6398ea3f81d84b0860850ed192220fe096548e616c2a4428f60f70868a8449523048307f18c8d02c8e618c154488d606a4186c903234144810831048f)
x88_h4_2_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_6 : ClosedState 87 238 (0x9100000000000000000000, 0x40000000000000006ea8a90000000000000000) :=
(br 63
(k 8 21 0xa214c850722340a6468de11a23a0cc288ea3986b12108d1cc948ae0863481d8410d61c47b03f0de12c7490611a0532144187912a3a86f0f63183d92521a474948b603923e0b4750392341043588d1ec5f02291a20c378750f630820c390691bc1d47b11d0ea254851640c4218672441dc2181383b18414c3387b1bc1bc9292a20e1f42890a20e1bc809223282dc288de11a3d9120e619c598710b61ac10a468750f69481ec399ca46d2506f0e618c950590de1ec369d620c9d)
(k 8 16 0x4889516c2186909d1223184a8f9122224530c31ac1242b81e90a244298468be1c4338790c20d64e8894a401a368d50ce13c728338ed06b08677813d292420d47522e0e4850911110fa0ed2924200a0ec6522443c3785f0fa1d44291327411433c851ce0663a88183f0a6328d504288a17c572347b02543e85f4549291a07d1ac3c8f613a12a468ee07e1ec1ec9291a07e4e84e84f0f63e8ea0f61dc1e8710ce16e1ec7d07724a468d22320f62082147b11a3b83d8711a42342689d0ea448de418274b703789d21444a5220c1e48a8671a41a49502ea2a17c0de8a92520c4a4418f71dc8d08d0fa2244e8831d42364283a8b71c24488d1ec73))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_7 : ClosedState 87 238 (0x9100000000000000000000, 0x40000000000000006ea8a10000000000000000) :=
(br 67
(k 7 18 0x13c12c8d19a1641dc6f0d623612c10c3784b1542782e8711cc10c388751dc1bc6b4540ec2d8278ea1a43e8710de1ac4512903d0ce348450420e41545705b0e612c751e41141c4791ec1e48a84699a13c13c7d03b0d6379060f60d42485d0e237c910830760962691208d4747e85d0ae1ac2550d1130d6378898fa428428910eb1ec2585b03096611a3d8e318c1146b037a2a404731fc0f61081d87b1a41c8511011ac3983c91520c9d)
x88_h4_2_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_8 : ClosedState 87 238 (0x9100000000000000000000, 0x40000000000000006ea8a00000000000000000) :=
(br 64
(k 7 15 0x850ce1d44e81f41a8710be9285703b112328e504e8be1ac2783b0ca4282183913a2242b8428ca378f60be1be9480584705e13c218790d60ea328734947704f0be0fa2343ca4a1dc831290e208a1d84b1062322d819c4298e1146b21c18a1d41ec4681a11a1dc4910a49cfb0fb21e2141684b0be2283289d112378398e321c7f)
x88_h4_2_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_9 : ClosedState 87 238 (0x9100000000000000000000, 0x400000000000000066a8a00000000000000000) :=
(br 83
(k 7 15 0x3187f10a2542546f0f607e1e43a84b10d0fa2743105e3541e41e8fe4083a86f0f62048304e88a13a3c90e1021bc3a84e90e4481f8670330623d86f0e91dc438298310f60bc850670f64183382d0624a91a0951dc3586f10e0623f92204321430c408ee0fa214468431ec18c308950fa39813c4910a3741c46f20c324388468f606e1e4811fc0ec3f8730b61ec10a1d47908a0590e0ee0de4187f24427)
x88_h4_2_8)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_10 : ClosedState 87 238 (0x9100000000000000000000, 0x400000000000000066a8200000000000000000) :=
(br 71
(k 7 13 0x530d61743191320e23a1dc6a86547c44c208928a24348707705218c2422285f14c194368830e69290b1be0c621c258450be3091a1920be4687587321c690e70ba23417c651921dc7b11d1aa0ca11446a1e0d620c3183b8f6114690cd10a18c872041e421c40816324a7)
x88_h4_2_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_11 : ClosedState 87 238 (0x9100000000000000000000, 0x400000000000000066a0200000000000000000) :=
(br 75
(k 8 18 0x9111f1741e48c8330b61ac3989109d0ee3883590623c0e20894e3481c84d0c22740d4710e61dc184538f2318328391a60570ca339220ce1942b86b0e63e87905f12a3b86791220c15c398b203509e1c435895044a71d41228c81947d1a4398790912243b8de2262fc328910ea20c4948e8b714e3586686106e3c8f623605512a1884e8ba1f4238891140b43787b1e4870ff08224a0d41f86710e449070724543787704188a1e47b06923c19c6507929c81)
x88_h4_2_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_12 : ClosedState 87 238 (0x9100000000000000000000, 0x400000000000000066a0000000000000000000) :=
(br 69
(k 7 18 0x1941a84f0fa3d84b8710ae0f6218591223481947b1dc1140ec348f24384b8470ae0d6438138370ae3485f10a4341ac771741248c87708721a15c850c51ec434651bc394868868572143346123423430c6f20c1ec2c89511f1944887386512a0841f8411bc7f0348f60624680d48d0ae1740d47b0d21394e0d514e1ec13c538ba2487b9272424240990a4086491e14e08530c678de20489)
x88_h4_2_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_13 : ClosedState 87 238 (0x8910000000000000000000, 0x40000000000000007680008000000000000000) :=
(br 64
(k 6 13 0x7b87512a398d320612e214490630de1cc550750aa254428ce1ca1d4448d91da2146d06f0be3c83c90e1aa25c8f)
(k 8 21 0x890ea16c0b20cc851ba1d44b87d1cc08a4a4850d22423e814c850fa3a85b07d25413c2c8951cc670730fa0fa0663989507c1f42717c4240891a05704e0cc5b08612c46c730a60c21cc6910d0ce1949712a3b81141d0220ac06615c7d1cc1847712e3184684707711a8591309a11a2d83385b0c21cc4a87712e3180e8970e61d47288d02e2a8de08a17c19c7305709519c898fa0ce1cc618ee0fa154398951d40743a8630ee368248550c2348d60da12a338970ee1cc7112103725c218d906111a2486d0590da3981d92909a1bc348ce08d2243086d12e1a4378b610a2345f07303b19c3689718c7b0428561141845b21c16c19c630d60d21cc3e87b12e19819c3d0d613c3a882082438bb07d10e43c808bb1bc4645f1e40f40cc338f215c4543084f0aa25c750da0e6388668751ec1d42a86d0ca4481a40f0123188d07921c8f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_14 : ClosedState 87 238 (0x8910000000000000000000, 0x40000000000000007680000000000000000000) :=
(br 63
(k 6 13 0x4d0de0de23d051a648c31c478aa17616c6d8fa2060f43887d1cc1ec218630e63482e4198c61cc3d8be0d21f4398d62462248711d11e1b481)
x88_h4_2_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_15 : ClosedState 87 238 (0x8900000000000000000000, 0x40000000000000007690d90000000000000000) :=
(br 65
(k 7 15 0x7706d0f22143896220e0fc244dd19a3483087110a0f225c6d0fa434114431ec0c225c7b0a61c4428ea092154398158490ba2982a90a09e2443f2361223887b1bc1d43e84d19a1b47f01f4c30223180ccdd19a3485103481d18c278450da1443f19e10a13c898911bc44c1d8371aa0fa104491ec670388c612c288428de1ba3487504312e3b4379211ec6b09189118c348510ea2143782682707e1bc7b1640661ac7b0ea1bc9d)
(k 8 17 0x12225c790488a61e42e8650e23b8398fa19c0da1c52b0ba10b0962e85105d0a29288b21422c4b835873186164458ba18c7706323e2144b8f20d61dc2542e8e619c7d2c4254648910c319c0b21dc329924586485705322c7308b1223884b8f20653244a8970ce3e8d20971dc658b10951222ec254671e40ec3583b9222542d8631623e8588e91e639c7085b1923985885ca46232248790e6428de07a164488670c225c1c4398d2214378488770de648cf2741fa0d45b0e20b612c4a8ce0b63784b8c60ce298618950a618c6b0971923983385d12a14c388fd1dc30c678712740aa2746703c8a612c6f02a8a64a4771230b235873214750228ca1c42e863071164368268450da3c82086d1a43a844c879051fa3482286535c1943ca16458618b319e166378731aa4281684d0ba1fa428dd17c0d2214fd0e218c7d06b06b2141e87d06b0fa8993a3d84886f06f24618c7c9621d42c46b83b10a3d83a87b2747f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_16 : ClosedState 87 238 (0x8900000000000000000000, 0x40000000000000007690d10000000000000000) :=
(br 67
(k 7 16 0x3742a8818d6214388898ee0b63d85606922c278430b6228158450d21347e8551fc0f90f4154590b61fc3480a0cc488411e408a7286923a43c6487f8631547d0228960d2174910791642d8de08a1e44280cc298ca3e4718fe0fe2547e82709e398ea0561142c8550ea1c43c83c84f0e23e9060721ac6e85110d4444188c8771ec9d)
x88_h4_2_15)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_17 : ClosedState 87 238 (0x8900000000000000000000, 0x40000000000000007690d00000000000000000) :=
(br 64
(k 8 25 0x258690e20d21244a85906912a164fd23a1fa2549709e1aa25c8e89517c730938970ae16432876344348f605d0aa3984b8be3e82a84b84b1a42785f1b409e3984b0f606e1d82f8d233833819c571fe12c730f64e818825d1d1542486d04a8ce25c8387b2264e86589e318274278e60e225c631d442c428678570a22783b03b1b43487093a3589384910a1b44e8de11524e2542a89d12e1f4318e607618d0903b0c66982141a9da13c1f45f0de254430f70fa274338923b81e81e8ae10418c7503b1648b817c4b98633c4a8ce1da25c0d86b1b41bc2f93a3c8258d91be40c1b8491fa0c63c89d21c07e2c8510be15c2cc4b0ba0793f42e91d21c3682b8fa4340d50ad1d0da4443e8c6458748f30de1b4279061aa19c1544b07921c2141b8790aa25422cd522e19d1d09510e4e87e89d1b47f)
x88_h4_2_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_18 : ClosedState 87 238 (0x8900000000000000000000, 0x40000000000000007690500000000000000000) :=
(br 71
(k 7 17 0x22c971f2494570710ce20c5d0831c612e17cc306d3241863689544c4e8d221e154618c913a1743283482701206c488c913a418328950ba2747108b18601e3881d1ac368958fe318324530c91cc25c8b9010da454630c31223588b84b1fe3cc831d4324618308650d21d4418b224e3643090313a3186d1ec0ca6089d20e1ec1ec7908a4388c8d50790da918e10970f21b42590610a254328aa1aa0f4368d20da1d4c907921c81)
x88_h4_2_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_19 : ClosedState 87 238 (0x8900000000000000000000, 0x40000000000000007690400000000000000000) :=
(br 68
(k 7 15 0x4ac1dc3287d0b617c4b8ba0a23383f8730ce4782b87d0fe46c338b513a36c6904ba1605308a174f306a1244288e1fc6f0850e619c3287d08b0ee5883e99205a1f4cf0851fc42c1c8770fe4e8f60850de4185f0a616c14c428e61dc12c2d87319c4547691e16a4847b1d41e63a42b05d0fa2744903307e12c2b86f0f63388f06711e3f90221246c102158e61e41ec5b08f2444e8588e71fc87)
x88_h4_2_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_20 : ClosedState 87 238 (0x8130000000000000000000, 0x40000000000000007e80000000000000000000) :=
(br 64
(k 6 12 0x2b84d2141a8318710e62a82685706a3685d0de1fa16c4786d0de328134318571546b8b70de3a88907721a1bc7d)
(k 8 21 0x4484317c2c8530ae18c16c6c84485b1164542912518c4042e91e1162242e8aa3680d48d16a0be22c891a407e1752506615c01a8a92518c4287e88f194730851ca23c228590851fe23c268da3383085d0ca0a6154850b50be448198571cc23c691ac10a16c30867114138174550d61888f01a91a2143588f0551746d08d18c16c3986b0c62c8ea03f1cc4742d8731b44746b0ce4347d08f0478ca0fc26a4211e308570d61d41b4358671f47101ac1d4470761b4550be1a444a1a21a32c1983f0ae3e87109a3f80ea468b511e348348571ac3f86d87f0723e8ee0cf11e6d83988f0da1fc2fa2205e0fa358e20ea1845d1e423c398670670ee6481f88f0fe8883987f44c2f83f88f48c1dc3f8b31c47b0458ba234728128da1f41a82f8e30e21e43e87315422c8686d0f61f46506d05f1542d8610e62b83c86d1fc2243f8ce11a1e43f8631d41b4308791dc6f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_21 : ClosedState 87 238 (0x8120010000000000000000, 0x40000000000000007e90024000000000000000) :=
(br 68
(k 6 13 0x18a25c2483d06a0922b84d1170a20ac2ba4a0f625c5d11109216e15c8f07325c6d1250e617c4b87f1540fe25ccd11a22a25c6d19431475)
(k 8 21 0xfd09e4549090903b8e21943483486517c5981284915c124632064b825c6c86b37c15c3ba120d21ac31a2e0d6174d127423c1f89713a1c40a2908971742481f88f0645b0429fa1540e43502f9be3b43198a2122b84942b0490aa25c4e88d17c4d1cc0972dc198db19e2f8218ae18c12e228f624a3883187b02f89d3cc571742ec768f323c25c1e84b1e62d88184319448c2489d1ac6d0249be0b62143710f0ca0dc550971da39c778da12e0fc4787706648c39a2e3c810c0582b4948683309609713a1f8710ba2d84e8d61cc10c2d90913a1cc5711513a31818c9719445c4b86308515c288ee3a812c9d1da3342290f0490f61147711a24a4846d06f8f3196929110e23a80c4971946f0390e20dc378fe04b1343983506915c32c4785d18c8681585d11e3281a86b1c41c4478fe1bc8b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_22 : ClosedState 87 238 (0x8120010000000000000000, 0x40000000000000007e90020000000000000000) :=
(br 62
(k 5 10 0x908970e69283688b0ca18d1103f0ae25c378e20aa2e8274970da3d87702b07e17475)
x88_h4_2_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_23 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e9037d400100000000000) :=
(br 56
(k 6 14 0x2321842682f86714c6783f2344b84888d0e611a3b8ae05f0b619c2b91a0ec478451a411e2b86b0b11b425c7717411e1b4358691625a8228c214c468c608d33c5889d09713a358698da3d816c7291a13a3d8319221ac6f)
(k 8 16 0x9484893a15413a929151222d86391e0821241085b11e328f70350ca318798298ca4641386319c344318f90da02b0be6d8530b71b43188b8ae0ca19c318c2468e601586d23c2dc671a41a42882a91b33c1a51706a06e114798ca4680ac6090923c23c308922b84788d0ae1945d08d0ba12e4e8610ca11e084570970ca2742e8be318ee03989a1dc8d04d0732346102b8c24e81783d11e1dc4b84b0f319c488478534746d0d112211a368ba16610c3b8630370e610c4b8da328368610654344e8f919e114691ec23c12e3686513a44c7b06513a1dc6308f0f61945d04f0da2749106485d1dc4887b1a46b06d09a12e1a4450a62061cc650be2742744b8ba0450e69090f13a05d4841b8c213a3944f20a0a61242e8b622e3391a23627415c4e8f618c910910911b41ec488630aa3084893a06618c650f30f64682886d1922e8ee09d1221747b1ac6f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_24 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e9033d400100000000000) :=
(br 66
(k 6 11 0x13c2985d0c20a613c6d0e62462b8368ce4688591310b1ac7b8468da11a4352906d14c398f60da11415c8b89d0a61843291a0621b47b89d1ec63)
x88_h4_2_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_25 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e9033d000100000000000) :=
(br 58
(k 8 16 0x24a19c3587b05f0ae19c3589710a598428218571ec479a20ce23c3583590a6384e8468aa08f1146112209119c410851ac0d42384b25c6302446713a1846912e09618c23c571541543389d12e358ee1ee1ec0aa469620aa2144889611a2444288f0f612c2517e12e0848888533c25c478911ac6d0888712444683b8da19c1b4258330c63084b93a378218b303131c10c6308512e3b86d06d1845d0358710662dc91033a422441986d23425c9d0ba2d81f88f8f60da31c8d0610de3183685321473)
x88_h4_2_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_26 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e90339000100000000000) :=
(br 62
(k 8 20 0x2483f02a8ae1847712e0612342a8e60732dc6583f2223a84b8a60450c23b8f912e0b61dc751740d41f8b71621d4298c602246c2281c8572440ac730c9049444971bc0ac228630ba1621346f1ec1ec44c770b61cc3184b8751bc7193a1e61ec16c3d8974349082d9de24a0fc2987b2221741c86f1962b8ca04515c1f85d0b313a10c630b31bc3d83d91a3383b8970de12e18c530610922e87b0630ee1bc6587b274454671a40371dc938610e68d81584512e298750d91ec2cc3a86308a1ec5d0b70ae338d603b15c2289704519c2343f07b0c67c83d8cf1b62787c8451ac36c488631bc4547187b2747107b8570d63d90a2220842dc7b0510ee958598c6029092228de04b87b0ce228de047114531a46d)
x88_h4_2_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_27 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e90338000100000000000) :=
(br 60
(k 6 12 0x450c2274108368d60c613a368ba12e2743e8d203586d18c4786925c3e96233c274398b121a33c6f0731661fa23c4b8da0d6318f622a4a46386784b8f623c6d06d18c75)
x88_h4_2_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_28 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e90238000100000000000) :=
(br 68
(k 7 14 0x4884287d0d62e83e8278ba0e62b86d2c416c2b85309d0da14c5f05f19c2cc278551223588499e0ae19c73055184690570570c43e86498e2420e65884b1b4598cf1d41742289d25225c0ac2b84536c5986286533c0be3482d1f21746d0148da04c228ea3782b91f16613c678218d61147b05f0f619c19c5b0450de0ec610e613a1bc629151e60ae06c348270ba1bc671b48d)
x88_h4_2_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_29 : ClosedState 87 238 (0x8120000000000000000000, 0x40000000000000007e90038000100000000000) :=
(br 69
(k 7 12 0x4b83087d15c0d41f87d0e223c398d218a23c4b9920e61942d8398c20e6348711110ca09c258da4682ec2184b08a1b4358448ae5882b91a2e81cc4782e86d12e249620ca1cc368368d2468c612e0aa678c90ca1744047107119218c588790e63086485d2244882ea262221c47285d2346f)
x88_h4_2_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_30 : ClosedState 87 238 (0x8110008000000000000000, 0x40000000000000007ea0000000000000000000) :=
(br 62
(k 5 11 0x7608e2243b8b64441988183b1121dc6b0861cc48c2b86d0ee1cc7584318c0e44286b22a1cc5f)
(k 8 24 0x3f3c41d88f0454941145505304d23414c2684105e0ec478c20a60ec2684a91e2a8c60c21545b1210ae13448c8791624a484848531841845b164164478470861ec0ec478c6348308428954742d85104307614c1985b1542c86917c10c8885f89508d07a5c83318c48c2a8470a62d86c8f71ec7511511e0c623d2111d1ec48429863164670468531141145512305e2f8da18e0441349502e1040ec648b224610c470a6378268cd0431d43783a8ae11e2d8670da09a48c7b04117c8103783b184478450a20951142f86f154368219110a62c8228d223e21437a4a20222c811ac0be2551d09a1a41d47b0da0bc6a8e20e34542986b0220ac2345f20e1ec1d4468950c64782f8c91b4731150610b28682da4a18c1b4428d61cc7706d19e1ac3d82d9b20d62543b83118c12c378a6082438f211a10286826a4a15c434551a208e47485023a42444458da0e614c6f08d21c89))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_31 : ClosedState 87 238 (0x8100018000000000000000, 0x40000000000000007eb0280000000000000000) :=
(br 68
(k 5 9 0xfd06b32c4a49285f0d23d81f82b0961ac37a220862dc490cf0ee17c648e719c12c2a8e30be1a48f)
(k 8 22 0x5706e19c1d82d8de0aa124338851640b61243697e38c4d0ca0da0ca8f9071ac3443281a8de4aa3a1a217806609c2d96a8e88e06a0b618c398aa18a0bc208da1344942586327418c2085508e1a48486e0b6328be08606f474928d62524245b06b12c4502b8b713a3982689513a19c630560aa1cc2f8b612c750bf05b12c19c668c61ac062428e60cc34c7188a23a1d4268450be2b81347306619c388630d61946d0d50ca34a4206a18c909290b3246928928330750822b90d05c2542289216e3f4671251aa4e8ee2224941ac9492519c1ac9286313a1f8928923c815c650e21242586d04b1ac2681b89d35417815c288ca274268be0961344e8410be228f610a0f6214fb11724a1b80ac3748412c2a85f24a2283d8670764942143d8ca0f62c8410672546f23412c2dc258b60ec344630632263583686509a3147b07b0961ac198631a48f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_32 : ClosedState 87 238 (0x8100018000000000000000, 0x40000000000000007eb0200000000000000000) :=
(br 67
(k 5 10 0x6a3e41ba3a0158852d51d11c11c9d04b06610c2d88a0bc39c4e8ea0ce11c89)
x88_h4_2_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_33 : ClosedState 87 238 (0x8100018000000000000000, 0x40000000000000007eb0000000000000000000) :=
(br 69
(k 5 10 0x1242a83f11a32c8388a86f0ca21d111010be6a8234478560f64444918c1142686d23a19471)
x88_h4_2_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_34 : ClosedState 87 238 (0x8100408000000000000000, 0x40000000000000007ef1390000100000000000) :=
(br 61
(k 5 7 0x730be0ae2ec410fb0610ea4784b0e63682b82711e19c63)
(k 8 18 0x561141d84a8a63288d83307a3cc478e916c1cc4d03708e0fc218731d207a1cc3a8b61945507301b0662989483316c4184a91e2f81cc5b0be2587d8730a60e63e8450be0dc14c4d03e8a63288d84916c1942f85323c5708502107e124ed04b05a1542f88a42c484949091061b814426865424478a623636c798fa3183047d03309615c1686314c0b82287e0820b43e8920e40cc2985b0730aa268ca0631068784b0aa17c850c70c61548f184484106928272dc7989283311e2d83f12524223c4b04789643c418370aa1f46308f0b611e318ae3387485b0731065983e872077094028350aa1d8698490ce23c168c610c10c1d8630aa1cc651a424614c088831cc168451f641420c3186e1043ec9188312c2a81cc418520ca18c418851242084a91e1845f07322a0dc308431a46d03b0c74a40c8bb1250a619c5b03324212c0e4248b620c450492362144184d0e514c338c62061cc8a8338c63686c8e92546f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_35 : ClosedState 87 238 (0x8100008000000000000000, 0x40000000000000007ef1390000100000000000) :=
(br 70
x88_h4_2_34
(k 8 20 0x3f0962144781948f10a3ec32c2d8d3042214399620e22146788f0f219e23cb74ac570229230be2982b0510a62d8730861a61cc650720a63c8658188951cc8f07306a0cc2990a24210c3983b91e1e4551d43ac3287310a12a17c2886523c368428428b50b43c81b83912a47c7d1da13447c6d2dc0e68e9090821a63b41c86525414c3b8350664285509a16c3e8ea318198430961ac208908a61942b8658491e60b4598e60610f2658b30e64a8de0e618c114318d6348368f706d0de9484506b0a617c6303086518c1443a8c91b42291e3d88a8e511e04e0c436877038a421f4cf1d41b43c87d0718451f42686d0ee5b83684d0ee3a8c606e1c41d438a520e40e41a8714841342a86d23c690451da0b41f4688f91c63a8691bc83))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_36 : ClosedState 87 238 (0x8100008000000000000000, 0x40000000000000007ef0390000100000000000) :=
(br 72
(k 7 15 0x1287907e10d2521a0ac258338711aa2d859820c1b0663b82d84e0fc0dc2688312c8d11524a23c630b719e0490ce2d91a24a23c6315c3241dc8e8ea09a474550ca24216c3191a348638d112a16c358631bc414338b510a04e134d108f18c7b)
x88_h4_2_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_37 : ClosedState 87 238 (0x8100008000000000000000, 0x40000000000000007ef0390000000000000000) :=
(br 44
(k 7 17 0x12a13417c1f8550b6868ea2460d41d8410d5206478f60ea1ec4b07b16e1342144184d1d4328c602723c194298732541c84a8962b83186784b0c609a3584120c6905b0750da2543185a0f62dc1fa1e1542085f1250822588b92515c1b42a88f1a48d06d0ea1c41ac398832544687b1bc1442288f10a0c63a8418960c623c2591a16e1cc571dc2fc4a8690d60821ac3d8de4883d92b04225416c3d8ea2c4418488c61bc79)
x88_h4_2_36)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_38 : ClosedState 87 238 (0x8100008000000000000000, 0x40000000000000007eb0390000000000000000) :=
(br 78
(k 8 22 0x598144531942c4648288910aa4682a8531242686292708d14c6518c358848430d616e234738c6368125290d619c47847a1234819c5b11e1291143681d0b22464a88f14c2540dc6508212a298c63a814c630d61246f0258ea0a62b8690de1ac710728950ac730158e60e66986b1dc16c299110d606d2dc588c61bc79039a520a2194d11ca0e6368948248a6424631ec11c0cc218731d4288398ae0cb06a3a82f0751dc6307721210c358d23e83ec8d83d0220ac7309210c1890a1aa3247983a86f1a21dd2920c44c5985b0691ac2b8d30310563988986b20a3947b0390d21d4791090860c42490a20c5f)
x88_h4_2_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_39 : ClosedState 87 238 (0x8100008000000000000000, 0x40000000000000007eb0290000000000000000) :=
(br 68
(k 7 14 0x24a0cc8d1a22521623985b15c0e66d85f08611e8682d88f15c648d20791941a81883b2144e84509a2120cc188450a62f88d16e3d8494570a20591cc198431a41ec8d0be2581083990a0452fc8f83d91a1252503596612c104488a61cccb0cb1c635c2383d91a268de08d49406416849082244238de12c83)
x88_h4_2_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_40 : ClosedState 87 238 (0x8100210000000000000000, 0x40000000000000007ea0008000000000000000) :=
(br 67
(k 5 11 0x11d1aa3b41a883835132328328c31aa268450590ca8686485717418c2d8650ba3e80d68e86f1c469)
(k 8 21 0x4f0ae0b213c730350551cc49c7b17c22811c3d8be33417c2c8e62682a8a20591a21241d90a11423c4c89a3582683f07a2642a8b62320cc464730d50ae0ac7b10718e11c6b174154398990854446d04f07611c2b8510c508e43c4d06a1322a8450da2421ac208594446f10f09e134479232024642588e89719a378e207e1ac22a1ec430d66281383f1322688a8cd15c378c609a1aa2a82a91e0aa23c3508a06e0e223d1508f1ec2c84f174368d20260c625c238573dc1088384711e0286186905c1984c8df0e223c4289e17411c2786f1ac0cc098211e416c2785d0f22fc3183186d1ac3d04306618c4b0570ba23c868869320ec591941543284503298a1ec5d0da08a1942e8be13489031a220633946f8f60be09c319151c44043d88912e15c3f07b1747d038a2241c6a87d1071aa13c5d20c4042584707e22a11c630de07b10a2f86f4342788686315c8d))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_41 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea15b80c2400000000000) :=
(br 40
(k 6 12 0x4d12a2143087d09711e1ac2b8770b221432873264096254770fd0a61c47d09e17c4544b8d623c398d210a13c25c1787709a728778711141dc478651647b)
(k 8 17 0x254278590731840fc4a8531f421a6181ac95055194398660d4268198711140cc3c84103b06a2f87307912e1cc610fc0ca278388be16c3987709c08a7d92312e1343083b8731641942d88f0c21ac398aa2b9322462541a91309714c36c3292912e0fcc30ed0a617c194678451dc358918271549904a87e06c138e20e20ee358973240e2618c91321947304c8a61321f87116439c798c91861cc8f0530432541e84509a26423c858aa314611a412e23c6585308f12e2c84b8c20422e46583922248c5719419410c610a6164918732141e4308990723243488a1960446e8451f414c2787692e23c228591340b91943903d09a1a4010fa16c19442a460b91941682506a0f42687d0ac5f0610b614c3485908a8981b8732420c4134591c47b0450b62543144a83d89a2c81cc4b879264650aa0450723d8991843881942c8550c21cc991211ec8503c92a0ae1a85c895194194730aa0e61ec3d0730f6268711a44b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_42 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea15b80c2000000000000) :=
(br 46
(k 7 13 0xd61e41e46104b09e388638951f43b8798610e21e51f05712a06a1944a8970ec278511e21ba2545f0730d625c25485154990410971f46582c92a1c430c5f22619a4c8d223a09e90842a1a24223e2b82b0e2228158530e2218268651647b)
x88_h4_2_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_43 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea15b80c0000000000000) :=
(br 49
(k 7 14 0x4911f0d41391b4742143986b15c02206c2b8f21943886b0fa2f84c8610e215c3586523c0aa1844a85d1e4264710ca1921444c8e64b81c86103f12a23c278d60610ba214389623987d44c0e68e89711e11e2284791d0fa2981f50506223c228be0ae2c8f6182264164478f6095474478e211e3582985f0ca254791151f469)
x88_h4_2_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_44 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea15b8040000000000000) :=
(br 55
(k 8 19 0x1042f8571243884b21412c0b49587132409c991541ac2d85f0aa2287d84c8f21c42289a16a0b426895899086428a203b0a2428208552643c8ba05f1740cc4d08a1322a8b20961648c92a04912e4ac2290a47c0d42b8aa1342885d0c32541ec991842548c8d10b21342285d04b232144470dd17c47c4b8824ac6306185d47c8688282124212e3d863264258591943dc8783888a09a1a86285917400c2b85d1321444b8aa0332642e87125405615499186464388c90390863d8ca3484a82c89712a2e81552112e3942c86112a0ca4c8be12a1851d06510a2644a82d11c73)
x88_h4_2_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_45 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea15b8000000000000000) :=
(br 54
(k 7 16 0x1d214c48c2283f0e21549903f18214c48c9912e3184b8c522e1030e625c4915444460830932318798551142c41f84511c6f02a8921321f8530e20ca4286312c35c11c1f8de1544b8a206f1cc258e71f61042a8938cf12a2f82a8730be25c631740ee25c2ea564546910d0fa1bc3b91d12e12e3181d835042264711ec24612c2a93214c12c850e20973ec398f614417c5d0d22c80d4269171ec264658271943189522a2148f)
x88_h4_2_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_46 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea14b8000000000000000) :=
(br 68
(k 7 16 0x32c1ba3585b03f1b4308650ee4c83e83e9960b2185131ec32c23c7b1442642d8610f22582b83b22612c1ac3ea3e0ca1dc990651ec5d0c70e61946d84b1a40fa2c44ba2236c3488386d0fa2e84b17c10a194df24e4646182e8851321ac4718a45c6f0ff0d21ec2643287b1744642f8471bc4d)
x88_h4_2_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_47 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea1498000000000000000) :=
(br 65
(k 7 11 0x9709e12e2f90d0972243b84789747c5d03512a0e24b82e86d17c3e8268c30723242e91e3481644292e4440da1ac8f12e1842c98603512a4b85f0fa348c60ed4643892b10d12a2e82a8952363b87488a06d3cc8d8711a411c8b8392246f)
x88_h4_2_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_48 : ClosedState 87 238 (0x8100200000000000000000, 0x40000000000000007ea0498000000000000000) :=
(br 72
(k 6 10 0x3b88f0e218a12cc90710352d4144228d71f43684d0ba3d8248710712541a86d06d1541b45d0ca378184d10ca23214c329921ec63)
x88_h4_2_47)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_49 : ClosedState 87 238 (0x8110000000000000000000, 0x40000000000000007ea0a0a000000000000000) :=
(br 67
(k 7 15 0x2590a1dc25c1e8d2164214258770b62e82184d05e10a2b87d18c10c4a85b0ae12c2c8c21fa1fa0ba3191125c1142c85b184938d605e0aa7982587a1647306b12e4047989509612e2c8de08a0b6848730d60b61ac228b24646702b08a4544b84f06b12e2d87d04305e1ac6720425c1144687319c3084b8b221e358e20ae19c378730820cc79)
(k 8 20 0x1250ce11a1b44aa2a3ec4447682d11a4484a8f20530ca369210b22542547917c15c4a9020530763281983b1b43a86106d0ea1845b10b2020a20cc890331f42b8e50310c23683e8ea358428530d60d67e8dd0fa1b6368be057204358cd1ba318448e50ea24216c3a8da21a4086319c0cc2882186b0ea2cc7d1a40cc8f8350ca1341b45d07d17c1f42d8631d4408de19a1bc40c378fa388358330c608e2591106308e188178810ae18c5d10d0ae308f20fa3346a85d06f2044ac5f0f23992e0750de368670b61842b8428298fa928869130753249186f0be4b87288d18c23a4b9250c212e3388084b1b46b0971920ec278b719a3b42f8e61ca1bc2b8e221a3441c8178ea15c0ac6b1740da6d81707617c388f20e63bc464358368e6928970be4482144ba5211a2d8630428961043490f1ac398b208919e18c9709e49412c318571cc1585b84b0c63384b8f24082d8338c634c1ac7925477))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_50 : ClosedState 87 238 (0x8110000000000000000000, 0x40000000000000007ea020a000000000000000) :=
(br 71
(k 7 16 0x19a2d43287511a21c0c48980f4951761ac7524212a484591cc0d24843286b254448ed2021b24046318412e2083306b0ae25c5f1e410c868751191ac2b880897184254791dc0e68486b2424643b86319c0f48082b9a623e8a8399151642344a8860e11540781909717c3b8370e6328da02f1cc0f45b0ce1e44b821a3e12e2b82b8630863683490312e358e207612c4386692e1ac25c5b0570ca254670319da3346d0331e481)
x88_h4_2_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_51 : ClosedState 87 238 (0x8110000000000000000000, 0x40000000000000007ea0208000000000000000) :=
(br 61
(k 8 21 0x36a3a0313941d86d07318c9725212e10c2706e1de2e41143c8734a40bc3a92e1c45712112e12e368450450da318ce12e4a4368de08534422842a1613c870970921d4369230761c4768ee1a23949082992e1c4378b60de1dc948ef2244342183b8ae1b421c6323413432845216234114630ed1ae2343a8da478138d50ae0b63844b82b0e21bc2d08f0b625c4106712e3487310e0961a44388a2c831827867484478590730c216c379ca1dc5f04ba3a0fa868770ce1bc25c6691e0854848184909e1cc478be0761bc2f88f1e481)
x88_h4_2_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_52 : ClosedState 87 238 (0x8100010000000000000000, 0x40000000000000007eb0aaa020000000000000) :=
(br 59
(k 7 16 0x950ce1c51724219486848c3488605a04e15c8d0ba1447303b0aa1cc670690aa19c634940aa435250860a23288d02e9fa2ba521fa08618d2512e1246f039a4a25c0ec1984b0c60e467031a4a25c5d1e406619d291191741944b88618c750154df4944b89286319c248fa0ae1f44b84b0258e6948630971be3793a0434944944b90d06633c2d84b19c2dc4912517489)
(k 8 17 0x4707d17c1782a87d0ea2b86383b0be3389285f83b08e428570ce1246f11d08e17c3392a05d0ce59907047092154208be3c83c85d07e24211c5f0ce4e8378c707e17c8d01e85513a1f83789219c8903283f1121f4430760ac25802c8482c89211c43085096124330760c4570c316637c2cc1f8571c4248b60a210c10c3b0660ca2248c8ae12c6703883b0ac194b70750fc2cc2381f82b17c9d0ce3182547e8208952145f0318df10a2f8fd1d46586705f1c44642f83305c2e444a223780ba368490628486585d16e19d1f02ea3e2c4430958360fc198630d315c1d42085509a1744317c34c8f8890ff1a49d02e1a61682383b09517c3903a85617c198948ae18c591250ce0be888de39811c1f8c624a4442e8be066378368ce06240c1289d0923983b1e497))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_53 : ClosedState 87 238 (0x8100010000000000000000, 0x40000000000000007eb0aaa000000000000000) :=
(br 53
(k 5 9 0x2dc0e8470921c410c3690a0ae3385986710a1941447308613a3189280b90a06612c674a477)
x88_h4_2_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_54 : ClosedState 87 238 (0x8100010000000000000000, 0x40000000000000007eb0aa8000000000000000) :=
(br 61
(k 8 18 0x10a9289d0128630e69289e24e1342086d015a4a0bc208e62141f43593a2b80ac7d02b1ac47c1a8ca3389081993a08513a9082105e3a43e8f71cc09a3985113a2d8274350411cc288ce2f845c7302d8be4e86d11a21e228278fd0be0ae4e90a19c484338ca378728cd07a1240ac918431a642813c511f23fc1d8ce0761a49d1dc4742287091d0fa2e84d1da04a12c771090ee1a4318d91949712908212c9082152324a1a46706511a19c5b045c4d05a1745f1cc1040b86905e1cc3b92e2c83583b0d21042283984d0822b83707e13c05a17442a3a0cc4e85b17c4846f03b25c7909d0670fa728c509e08a9485f87d4940ee3e89d08a9382d83d19489)
x88_h4_2_53)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_55 : ClosedState 87 238 (0x8100010000000000000000, 0x40000000000000007eb0a88000000000000000) :=
(br 65
(k 7 14 0x12512e07525c4943d8da8689d0550491b42e8688971f44e86910d1ec5f04510d0fa2e88c86920e1ec868be33817c67092274274550b60f619c6d06d0e243c4e88e4680ea868354443891513c3343682d0171543989d06d1961243d89d17c1c44e8ea3783883510d0e22486a87524a1c45d13a11a2747b1dc25c6689d0f61dc0fc3b8ce13a1dc4b8be13c2743d8671bc89)
x88_h4_2_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_56 : ClosedState 87 238 (0x8100010000000000000000, 0x40000000000000007eb0288000000000000000) :=
(br 71
(k 8 17 0x2342283c9960f28882787584909e1545f05d0ca1dc5702109e338860ec17c3c84504d11a69826a1225c5b12305a25c2085b0920321044f12710a454068aa0ae2546702489a1544685d17c348c60c60323384f06312e10c550be19a124690ea0ba0741683d12a3347909511a2690605b0d2124428be0ae338511ac08d13c2d88348c1b86886508a10a2b8be1a613c198650b63c82d85710a1943187525c10c1d863154234628d2368195270d21aa2c4268c525c104348c511a1146d0370b613c4b8f23d82584b8b623213c358da09616c5506b0d23cc2585719c89)
x88_h4_2_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_57 : ClosedState 87 238 (0x8100010000000000000000, 0x40000000000000007eb0208000000000000000) :=
(br 67
(k 8 21 0x851090510427e838a1e0ba1ac288691061d42aa4e19a43c7e8de3983983305610a3343e8ed18c419a612b09a1d44184b0c61584525c12e38a0612e31c1064b885114490238c612c4189e03218e0ac7309225c798b60510ac1c48883512c2d80d8d6206064188ca0821543e8c60b61ac591060e6424158d30b61245d19c0ac8a84506308e10c1787709620c3507731c20c3b19e0ee1ac5706b24e2893a10632c25c4e87e0e6888218830d40ac670550b625c3389213a25c5d05d1dc8901590a1ac064188ce20c2485b23c16c3183505b1045c86c8750ce5982d9290cc6786586710a4b85b8e307e444658851bc79)
x88_h4_2_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_58 : ClosedState 87 238 (0x8100400000000000000000, 0x40000000000000007eb0b1a000000000000000) :=
(br 57
(k 7 15 0x7c89504724a0bcc70be05603b1343aa2a42c0ce8a82b09217815886214870268710624384288711c3385f0851663784a8760de2144f20c4542f81590e3945704a8be0be2b81987110a418da1ca1f4629211da45c2cc3e8ae12a5d8ee0be0ac0ac5b24221c9d)
(k 8 20 0x1092421442c8b63241442d83b4644844e8590ae2424a8a60da0d2908908711d40f4551210a618c259220de2c85d86315c2cc5d8530c64ea5210a0da1c42e8158d20da2a86104b2152505b0ea1b44a89e0c60fa38c8fa1a076434218491b44a84f19c21a10c6d12a1842546717c33c8187109e06e13c218490a62684886906e3383384d154434389251846f05b0850f4198908e22420cc318ce3b82440c8950821542f8690962184889a10a1c8298ea16c30865861222368268711bc5902a92119c3b8470be1bc9d20c10c1e90d0560721d44f05321a1d47c90a12212c278c204311427915045214590428c62b8950c3095056394279061641342191d2322546319c2141350d04d0922c895095122308571742448a8e316c1648491109618c4185727487))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_59 : ClosedState 87 238 (0x8100400000000000000000, 0x40000000000000007eb0b18000000000000000) :=
(br 61
(k 7 15 0x7616d0d0e6274909660ce2741f43a85d0851242989d434770398912425989092308614c7715c0861d47707e1bc338388ae23615c6503712216c3083f09115c194674343988b8670820a63b80c8370e63293a08a1d51d1b42cc7c84310e0c22144889d15c368c609621c2985f0871b24882b85307a308488872060f42f8ce16c0ae1dcfb1b459)
x88_h4_2_58)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_60 : ClosedState 87 238 (0x8100400000000000000000, 0x40000000000000007eb0318000000000000000) :=
(br 71
(k 8 17 0x438338cd0e68f81cc43a3e6d90b0530aa11c2f88d8c204e12c6712116c9503992a2743b05b12a14c3d8ae0e21743385f0c216c3287b1642748b8950b215c630430b72743a82a83b0b60dc4e98e06e228228ae18e114470c20822742b8be04e11c2b8c624245c2b82f8c23289185f106464318ce3682885505b1943a86713a18a1d42189d12a368570b20ae3182a85312a15c5d1dc0ec2583b9171cc2d81d84f27431816c41a4218c590950e63083992109d4542c83b1b469)
x88_h4_2_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_61 : ClosedState 87 238 (0x8100400000000000000000, 0x40000000000000007eb0218000000000000000) :=
(br 68
(k 7 14 0xec2185b1b410c258ea4787d0750b61cc338f60ae1ec5f0b31b61cc8704e87321c3d86d1bc11e3388a84f0de3682f8aa22a154730ed04e12c3d81a8ba1bc2f93a21c1cc571dc16e23c770de0ce3d8b203b0923681d8490da17c6708713c3946586710e39821c3398e34c1c84f1541ec2c84f18432c1a91127483)
x88_h4_2_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_62 : ClosedState 87 238 (0x8100100000000000000000, 0x40000000000000007eb06b8200000000000000) :=
(br 55
(k 7 15 0x1660e42782b87d2dc1662440ac7b08609225a4a374214488763b8218770450ee1a4530b312c10a868d924e0ea2b8d64b81d84b0a64941747b08e268244245250f23d85d92e10c2586b08e2f83d8dd09a17c5b091034a523244885f25c3b8488a62c83585f0691ec2cc7717e38c9d)
(k 8 18 0x330961662b84944884b1d42dc570a2358338a616c0fc0cc258ae24a3583692914c338d20d21ac2985113a0a61ac570ba2f84883c84b0ca2e81446b0b60f22f8672c44641981d84f1ac298d206912e3585321206b2dd191d48f03b08f1ac4345902b06a19c4b12911e25c1984b14c2c4618b70961fe33c29a4a09c1a8198971f45d0dd0b61642586e87d0b62e8971d40942c84b1442cc2985b05b1ac14c3585b1743a8ae0534945f1dc1660dc3388f89e928244e10f29481252909c0f22783b52517c3102b04908214c2b90a0d41e8649131d4258949de1743445f1dc3b48591e07e1e42786507910a1f415a4a4a4478478b622892828922122478338d20ce1a44888f0ea2e89088f17c5908f0624941d84f07908a9487685f1dc23c5b2747b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_63 : ClosedState 87 238 (0x8100100000000000000000, 0x40000000000000007eb06b8000000000000000) :=
(br 57
(k 7 12 0x2081f8fa3a80e8471bc4846703e8da3442c8ae08e0da2b8530de19c6906f16613c1e4590ef17c7b0410ce1ac1ac2c8a21b41b42c8671a48f03103a07515c898b20ec4747288f19236836c2c8be14c6f25c11e348648691ec11c2b85f14411c5f8511bc9d06706615c6482b85f14477)
x88_h4_2_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_64 : ClosedState 87 238 (0x8100100000000000000000, 0x40000000000000007eb0638000000000000000) :=
(br 67
(k 7 19 0x3092712508e3743b82d08f0ee288aa1ca076928ca18a1944505ba3a4341c82b8513747507b1960ec3385b83108a0ed2507b0ce1ad111f41cc218530b60a21d84e0861ac7285944c44c1e47d0ae1221cc5136c1447c86b08a24a2c8960b61f40ae2c92e07746c4b8c20fa3389117412232c6b0670621243589114c2183584512c2d8728e63781643599223a164690a207644c8f90d0ee36c5d2744a4218591ee3944a43d88a15c4d)
x88_h4_2_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_65 : ClosedState 87 238 (0x8100100000000000000000, 0x40000000000000007eb0618000000000000000) :=
(br 65
(k 7 17 0x1545889103307e25c494dd0ce4346902e8730ee6e90e24a2584285310e1dc11c2585b37411c2585b3b4638731d40b63b83f24a19c0cc491ec25c2e84b10e2783d99a05a0fc1d87305e13c248a218e1ec288638da1142585d0d22f81d82d086124124168450ba308268cd1cc2782785919c4882f87310542c4883a81e4640e8da378489290be464438248de25c9d)
x88_h4_2_64)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_66 : ClosedState 87 238 (0x8100800000000000000000, 0x40000000000000007eb0738640000000000000) :=
(br 52
(k 7 18 0xf4308f615c7718e16c1e44f12a4640aa2ec4a8ee0951dc4509e2982b89509616c3b1150961ec6303da4644c2e8489c618c6b05509a2742b89509514c4546b0410ae14c5d21c2542586319c18c488870f614c5902c93a0d61ed2106311415c4a88719c4642d87b25c71)
(k 8 16 0x4a83b86b114388388852c40b2218970f217c2143b96e9583885b22212c65844c719620ee2543905a1146b0950591143287914c870488550ce2148700ec2596216d2b10e3882c4430a60cc358ca1ba3b8a20ce0b614c790ee0f216c2983b0820ae3b8512dc12c2d86b0861441644a85b19c870530661ac218510be32871174134218910b61224b80c85f0862444a8971ac22a0b48512e2447707715425c208911741144a86b0ee16c4b8c210e4944b85f0ae13c30c2f81b1c44244b8ee4e8174308713e42c49511915c6709713a45c358591946300ec1893a174329a212e1c4488610ba3b84504896a1e4268651643142e83085d07e4e86518c7b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_67 : ClosedState 87 238 (0x8100800000000000000000, 0x40000000000000007eb0738440000000000000) :=
(br 57
(k 7 14 0xdd0660860b22689d0841c82d0f2085164208490aa1342149d0390861344e8c71841646518c0c6268318e210e4e8a20b212e208ba19a44c12c9504a9f23389281d04e1dc3886748442c298b23482782e86547c5d8310bb1647b)
x88_h4_2_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_68 : ClosedState 87 238 (0x8100800000000000000000, 0x40000000000000007eb0738040000000000000) :=
(br 58
(k 8 14 0x3344425c488779860952ec33877464888cb10e2180f83312e12e3c8628772442444b93a09e12e1089d10440c550b90f2348d605a12c12c3b92e2443088a85708625c5504316a13c848972740627c89519c2e8228951946305f08e1e47e84292711421c4a84e88a3b811c950ee2785902f895274268c60b21dc3186b1745311f0ee11425c5910913a318f62123f42e8318954743442c86b12a14c2109517e18c168d327431c338631a42086386103a0c4318aa19606c2587b1b612a2c86b25c73)
x88_h4_2_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_69 : ClosedState 87 238 (0x8100800000000000000000, 0x40000000000000007eb0718040000000000000) :=
(br 65
(k 8 15 0x13c610b21c41c43c89a15412e3c85f0c20be2387111512e254b70790e2438ba10b1848f87109d2440f4791ec2444e87105d1f2274850870ba2a8208c20c201e0fc438d62542d8d11646307b03f1742a85905b1c4398610d112a428a20f90b4848c306b0b21848c86306418c5504b92a16425c631044141f84b10e1c40c44d11418c2c8a60c21642f8450f23d8ea09509e1648706113a47c4a8c63383a82588e21e1247303712e0f43a8c21542548a8ed0c21222c8c517469)
x88_h4_2_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_70 : ClosedState 87 238 (0x8100800000000000000000, 0x40000000000000007eb0718000000000000000) :=
(br 54
(k 7 15 0x24214c3583b86b0a60b28f8e31742ec2ec698a616e3582f8e620c750229da3641283ca2e40c45c6c89a1841cc488c91d405c4146507e4e8228ee42c7b03a87e14c1843b8910a66086289520c16c418b2192254731a420c1cc4196e07e13c338970913042744a8e63a82689d08a3d8648951a463)
x88_h4_2_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_71 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007ef0f3d880000000000000) :=
(br 58
(k 7 14 0x2585322a3c407c3d8c224e4545b0863f41141042d9250424a8b30570d42cc2187b1a46702b0860e21644a89611c2d85313c0741884f02d49c7e85905b4545506b0b612a0e42a8711a62282b25c0b26381105609c474308692542e84f1cc0c42dc4504e13c2b82291516485)
(k 8 19 0x144278c62cc0445302b0c91542444b8ca0aa20810c8502b25c4889a1222883285116c2c82542b12e3081988e843184328950b6228d622a0ac41c2c90a072134588ca12e0e4268850aa2880c42b12e308e608d82b0c6124850972442185b0410c62a8228631844a8d61b616473059122254428f91445d0154850c2588c90720aa16c2151d1da228868ed24424813cb108a3241c8ca1620852fc2d897114328c91220e45904b0b61cc3585508a2881146384f0c61649104520e2fc2b92a06a104610ca2e8ce09e31c0ac8a91b1cc0ac8d8c220a1644a8ce23614c339220950ac9704f04b8c616cdd21a11c3384310d1222986b114374158730a61ac668ba12e1cc4a8670d62451d1a40329ca3446309e15825c1c8490d216c651271342885910a0b625c5d1147b02f08e1290d218c052542546b0050863944a84f1141141a4950ba2c82781592a1642e84514471))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_72 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007ef0f3d080000000000000) :=
(br 59
(k 7 14 0x2442585b06e1220dcc708511414c2d89106e0f42b03705606e4885b09418c9491922a07c178cd10c214244928561222289202b1fa10c850b649c2984889212a2e8711540432443d24e1c44a4570aa27810c450a60ac2d8948c61ac8c8c21e61842882b07107a2542e86945473)
x88_h4_2_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_73 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007ef0f39080000000000000) :=
(br 62
(k 7 14 0x8a12a1143a8d61ca1d81ac7510a3943304b8561145306683d09e3091518c1ac318388a610a2e87b10c0f613c298310ac228920c912e3584f0450761245306610a174430c62a86984905d15c2183582b1840ec21815a4e1ac551dc3541942192e1841ac490c917412e1584514c1147b16c0f68f81983b08616c2992a12a0ac6b0950744a43105d0f632c1a91f11467)
x88_h4_2_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_74 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007ef0f38080000000000000) :=
(br 60
(k 6 17 0x4344a43290d09a0b61ec3989e0ca1383985b0f60e86303b0c41ec2d8631144342e85b0c218c2b8911dc3880a12e2e41d4ef1043bc4b86606714c318330b63e81d8d121a1ec2d8630360cc5c83a86112e2088583b15c59)
x88_h4_2_73)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_75 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007ef0f38000000000000000) :=
(br 55
(k 7 15 0x8180652b0a21d48507508640c9709708a2486184904525c2c8b60d612e10c750b22e84291b09e16c4b84286309625c5118405616c7502e47c2c8218f90fa2282d8631746704a8470863a851092134328590f90b23085d1cc1cc1740d82b0b63383991b1843b4971a412c6285d0fa0b6868d111f1d42c8f21861be1c46b1960b62e85304518c91)
x88_h4_2_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_76 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007ef0f18000000000000000) :=
(br 65
(k 7 20 0x2445b08e434434530921cc3382283521a308790b21c42a82188a85b1e44b85511b0420fc1a83d1ba14c2c8550e2278731d412225c6121a37424e154910c20b2338950e23581cc4b8820f23d8711d45d0948822444b83d9290cc9289a3340ce25c9508a1d44544b8751341c430891174510154348560fc298672541a84509a0e63a8488670ea1cc5d1bc10c1b8530e212e3082e84519c0ac228921bc19c550d31c62d8688711e47d)
x88_h4_2_75)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_77 : ClosedState 87 238 (0x8100080000000000000000, 0x40000000000000007eb0f18000000000000000) :=
(br 78
(k 7 16 0x12a47c25cbf20e13c2c8a602a8970f265a22258298db0964648486716c4549391d12e09225d110961846b01a4950ac3c83c87613c730cb0a61ac7b07b0d63b84a91922a4743544287b15c47c4a85325c1ec1786f08e1dc8e8971ac6311f20e1d43443186112a4b9150ee41820c1d8cf2544b84b8690a620c5909543425c398d617e14c570a208616c418634541ac398831dc5d)
x88_h4_2_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_78 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007ef0f98f00100000000000) :=
(br 55
(k 7 14 0xa2124228631250c62e81720a11c04a1b82289a1ee454198860846d04b0a61a42e8218da0371f4368c64887684711512a11c2184d1744f08507d1142e89512216e244628d2338464358ba05c2f82e8d22a84a8638453348682d0be0950c61584517430c278411b461)
(k 8 15 0x375250c90c20e4588ce22a2783086d10a4b86184296225c5f0670f2184358970c31ce25c6d01f8fa0b44b86d2c409a1ac3f22a2421f44a8ce19a2549718c2c44f03f03f09e588254358fa1b44b8c62f8ba0fa1141e418c4d10a1743692e0fa1b42e86082525c4f0850fa1341c8630190822144f05d1b4228ce0851242283c89a1f43f02709e0c4228428c60d45f1ec10d44c11c7d49406a1f50505e1ba3343e86d174228ce01f4ac3086d05512a1b46325c4ac8a91b20e0da2e86e87d08a1b46712206e19c7b17c6904f0950c60c63683d8ef1a49707b4941e43186907214c3d8be2583e8611da1a41f84292e1231b42685512a2143086919c25c244671744944b8850d22383088512a3744f04b8fa244268550c2254124358ba09a2546917c51))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_79 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007ef0f98e00100000000000) :=
(br 56
(k 5 8 0x348428a21744b86d0f61621ec4b8693340fa2282d0911746f)
x88_h4_2_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_80 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007ef0f98c00100000000000) :=
(br 57
(k 5 11 0x40c6883391512e5b8ba22a25c4a86d1a409e19c4a8330d22e84705a05c4ac4a85317c6f)
x88_h4_2_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_81 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007ef0f98800100000000000) :=
(br 58
(k 7 19 0x2f04b0c6434768730fc29814cb708a2cc12ccf07b0c43186a85309c1cc1e87e0d40d41f85307a4a8be12110a1f83512a2781a87b0850da16d0d0e64b80a68684a1da2544b0e624a25c3f07110a2788e0a21cc0f82705e0aa2148a86d0e62f89710d0c61ec4b89e0e62389a09e15439825cd50a63e44b0970fc09a1e44aa1a14c5f05f1ec5d02e87149c1e8278c20be1ec970e61a230c551f40e2214359620e66181687314c6f)
x88_h4_2_80)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_82 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007ef0f98000100000000000) :=
(br 59
(k 7 17 0x3b46683d21a1544ac308c60611142d8490e24347b04b90d06a348850e616c3885512c1ba4a8551442d41987107a1844b8ea0420f41987519a2e84344296e0f66087507b0ea2551b1b410a374750a22784341e8951a47687683d0c23d83907b1da2287307525225c4b0a218c12a868351745f04106e0e42384b0c6144218048da07218c0ac4708a1441ec431842484f06d154464319221c46f)
x88_h4_2_81)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_83 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007ef0f98000000000000000) :=
(br 44
(k 7 15 0x8f86109a4ac11c278550e2134398971d40a62383707e19a2543a92e244114671a43b4868768ea1347b075097134398910972544284f14408214c4a92e0451a4398ce1a225c2988e096244268710ce1cc4f10d0ea3b8ba18606b12e7d8791ec4544b8731440fc13809174348da18610a3ec3989a1dc2e8928d520e174488970ce348510dd0d22444285d18c3d8be2360d44ac3f09224a1dc5d09a19c3883387114c19c278e51ec6f)
x88_h4_2_82)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_84 : ClosedState 87 238 (0x8100020000000000000000, 0x40000000000000007eb0f98000000000000000) :=
(br 78
(k 6 13 0x61025463096144970ee434b102b0f21140c8888cb144318350791b409c770be3d87685f20a4540d41f8531e63e8710ee49c7503a90a1d22e84905d19c388628851ec6f)
x88_h4_2_83)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_85 : ClosedState 87 238 (0x8100002000000000000000, 0x40000000000000007eb0fb8000100000000000) :=
(br 78
(k 7 13 0x4b0674a417c2985b48435c1785f0c63e8768530450f244c6d0c64b8828970da1742f8e222617c598de0b125c2f8911ac18c3e85f1cc4349081a86505e1c4970fa12e318ea2421ac17c898fa1f64b8ee0970ee858cf04f1441d83b8ae1661e44507d0de25c898d60750ce5d84518c85)
(k 8 16 0xc21c41f43d07d134184228a20ee14c8c8ca0b50e23b87788a09c6904b01608a1f8310451946d10f0d20fc368652461046304105614c7d8e61861b43886b0ee18c399131d40973b4678da12e1cc919c20ac2282c47d0e685825c1b8570e6768c518c15c37884a4a7b83b8ef0ea0fa22a5205209e18d2304b2521cc490bb0e61bc35a262f90a05306e43476871494076868dd0250a63686325c4343f10d0e21b43e8dd0a62b82686310d4a49287d19c25c25c89a1a374948ee1ca12c1f8570ce25c3b46484b0d23b88b8da8e81ac2990a0d43e85d0251b4818de21218c6084b10b0c6908869210d61d42ba5207d1dc208350a60f42ea3e2f9220c61664281cc278633448592e06f09e19c911b23f45a8cd1b479))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_86 : ClosedState 87 238 (0x8100002000000000000000, 0x40000000000000007eb0fb8000000000000000) :=
(br 44
(k 6 11 0x1b4198530ee2584102d1bc3bc898e60ea1b4398d208212c4b9130791cc4a41d8490e62f90a06316a2282890a25c1a84d0850be1bc2b86712e18c5d0e112e2142e8791b491)
x88_h4_2_85)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_87 : ClosedState 87 238 (0x8100000800000000000000, 0x40000000000000007eb0fba200000000000000) :=
(br 78
(k 5 10 0x690965d8b3484215290b325c4a44b8a60951762cc3484a8fa9283a92e3185b8e119210a2544b8ea2446b)
(k 8 20 0x2581583b0964881092a14c0842184509615c4a8510d23583a8358a214c348fa0aa334334951ba244630328551ac2583b122254244631bc144848470960960f45504514c0de358b105e1d4218c610a0d28e8632452908d87f89519c690c91d41be428159fa378124850d241c2a8650ea3192e0c62444a91d2521ba33c0d8270de4b825cb11b4710850d212a1bc0d23e86f30c58a4a0de18c3892e3c8948430b625416c948970660ec2546b1142442b0950d21aa19c3892e15c791842124885b0510961a4950951bc2424289118c214488f206618c2581985309618c914a42546d8388de1142888b89512c0cc1e8750e23192e2f82581d8c34941948f81ad0d2323487e8df1bc970c30de0b69292a2564841c8908490aa1846b18c18c4a830a521f417c2586325c328ea06f25c2b8791c45d02e86b4942b83792225c1bc4b8b11e459))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_88 : ClosedState 87 238 (0x8100000000000000000000, 0x40000000000000007eb0fba200000000000000) :=
(br 59
x88_h4_2_87
(k 8 17 0x2560fa16c3886b1740c914c358768ca0cc218fa348228430d6104274530d71941746b838853324850712448f84a8618fa2445f1bc0ca1da5b86f0951861843793a428c609d18c2f85303184b13a9592519c38c6b02486118c0ec570a61ac228e21863796208616a0d42e83285d1845b0d612c3183491b2221c4338628ba2b82e89543417c3246b0ae42833812c5f0ce4a88504b1ac318428ae0b63093a16605c868650951ac2f885071206364148ae1663ec7193a378ea0d12143891323e4ac590530960762b8488ce0cc3585b85318c38c3182b8d6274750671fa06c198134198aa0746f06f15c358fa0a22443e8e23681ad250ba03b0a62b96202e8aa104530962cc3582e8be3782381a9072dc6184e8c21746304b0b303a8d9071190ba1b4298be12a338238c6348818b3096096174308c61b41ac318de0661ac9d1d479))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_89 : ClosedState 87 238 (0x8100000000000000000000, 0x40000000000000007eb0fba000000000000000) :=
(br 57
(k 7 12 0x690550ca2541ac5d06312a174790fa4b85d8430d60ae1ac5d05a12c2dc0869592105e1346312108628a524284a82e87925c6f11d0aa08e344318550fc37867063254304338d51090de1947d0f24b8ea0f2474144670950c62f8428de07e19c1bc7d0ba1863c92e0ba2dc348951dc9d)
x88_h4_2_88)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2_90 : ClosedState 87 238 (0x8100000000000000000000, 0x40000000000000007eb0fb8000000000000000) :=
(br 61
x88_h4_2_86
x88_h4_2_89)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_2 : ClosedState 87 238 (0x8100000000000000000000, 0x40000000000000002680000000000000000000) :=
(br 86
(br 76
(k 8 17 0x1d42b85f0d21bc4240ec2f85d194378fa0c60c4238f20764a4908570971bc408f605906d22415c814a41e43d92e102358e60d20e212c3985f25c1ad2721e2347703986d1f4434358f20d61d4468ee1ec0fa8a90f212409360e61e4388810d60ee688570c621e3ec6f07d8de18c590f620e2040891526c1c43b87b2348b0790331ac2082d8be0c2348218e60ce4642f9021164543c86106102c9b0611123b4348ee1ec1cc8d23c344819170894341cc458792042688888b15c0864b85b1160aa398d623c8704110e484928318772344441c8fa0e61a43e82117c1ec6f0871021bc3a8771c41bc2090f22c32c3886f26c7f)
(br 69
(k 7 16 0x2e98e25c4487305f112244328548e661825d1b10a1cc1943988f30c7b0c711e36c631aa15c0e4898618b21ca3141983f09615c3d9121e415c6d87b09b08e2246f1cc318830e511e26ca920420c37881865484408570772a43243d87d1fc1ec592344ac2284b20e0b22a42b8a20b22a42b91a0d61442c8a944c2e89485120487)
x88_h4_2_5))
(br 84
(br 77
(k 7 16 0x3188f09611e194194cf1aa22617c9d0da13a388731121aa3f8831ec3144b86d10a0f21dcdf0630f68b90902d87712e1b99e22a1dc1f8fa20e33c1f9162243f8832040fe1ec419aa063354810571ac678409190c63c8ea13a3243981d84d13a7282a92e04e1ec0c8ca2042b86720a0fa1b42a85d1dc3243385d1d46f)
x88_h4_2_12)
(br 83
(br 76
x88_h4_2_14
(br 70
(k 8 23 0xc2244258da16c3e87109e0da254630d21291c43184a8fa1a4870258530c64885b0da09e4542a90a3783e90b09e1c43488505b1bc5f05304b0c616c0d4531541246904287a14c34916254214778451b4770550be0b64884b0370aa244630cb1bc71812c2d98e254690bb09612a318ee0160dc8519c22c5c86f056114056124630de214c702289221437a520d22445f06f0c636812cdb0fa354e31fc1543484b0c621c354368671fc2d85f04b1c4154770de4e80cc658fe10a4248c91119c19c2d8df0e23b82b0cb18c75020a0a0ec3343a8330b64e87d0590ee2746f1ec1162743f84b3541fc1fcd50aa4281d85b19c2147b20c11c6989d1ce09e3181884913a3787d0fe0ae18c7291607622c691064087989d0348a612c4185b19c1064e85b0811fc7b2240ca17c7f11221c2546908782b07a3f8c60c60ac7503b0b618c6d0590da418168690b6388318f607612c3d8832048f)
x88_h4_2_19))
(br 77
(br 76
x88_h4_2_20
(br 65
(k 8 19 0x21a1441f8cf0960963691a0492c4648299251f44688c83f19c6904f1160c22347708d1b45d0ed19a234214308ee1a42341c8850d22f8c60490ba458468451b41b84d09e16e3b8608610da48c268c637818e1dc2b06a355250634441083f06314c1047b8250fe4281f85f0de2e8ea19a2341fc6d09e1bc710330d22dc6783185d10a3a8f20f219c184429ca0f2868679a20d21c433886016304468da2247b03386d0e217c7b04d1740d42283f0f61b43e8ea0a61842687d18c1dc6f27407f07e6789d1d40ea7684118c14c338711a41b4248731122746f0670ee2742785f0de2e8298550d20de2e91a24e2144887911a3d8b212509a2f83ea1a0e22783184b8f6134cd0de06a1242e8711dc81)
(br 64
x88_h4_2_22
(br 63
(k 6 11 0x274448ae12c32c1a8670e23483888f0650fa9599210a13a738338cb0e22b8214388ae258ea0b34a47b90b04e0c432c2591304e2c88f89d1c433c428da3d8628b520a18a274368b520a3d8658248a619c470351d46f)
(br 44
(k 8 20 0x4e84887910a3184486d0ee1e4b10768db21a12c2b9121c43b8911a44942b84b96212e244690c62e87b8732261a45882444b8720f4268531843885f88f1b425c2b86311e328478ba1b210a184488ce3582e8910ce12c138971e423c7710d0e615c478450ba194891ec39c6783982b0c2094218f614414c2a89721422e0688518c23c2186115c0f2929110a61743d88f1b42142b93a24a15c7108f1dc7506d1b21c42a8611120e21d43491e19c2d8328670d21c4630f62120f48a89d10a154772342c46283d85d1b42b8918912063289d0c612e15c728e61c40ae194890e23a84e91a0f6394771bc05d0e223cb11929591310a0ba1c41f8df2348b)
x88_h4_2_29)))))
(br 63
(br 76
x88_h4_2_30
(br 64
x88_h4_2_33
(br 69
(k 8 17 0x2b823d0d0ae3496212a33c1982709114c36c18432a222b8488390fc8d12b0f3106468960a20fa134690490560d4298392463282884b09a154298651c41542888d0ae888258470b614c791111221c4298551841342286511a2c90e06d2c46a80ad1104214c870418f30ac1951b11d1241f84886514c8391a318324450da0e43b4369720f26582085312c2680b46524e1142688d17c2d4488b91de1b51108d44c2c4838cf045354898e23d80826084946c7e82a82c8921b51104d1ec388651bc20c258269131bc89)
(br 67
(k 8 24 0x4a4318570b63283e8510f4194390820de0521bc7d0954741c8410a23b44508507d4949489223a2542b89a23e11c1687185b0d6228aa0a2222074138560c412c3185b114088c209a1948385aa3612416c671a407a1bc68853194248ed09a0223081e85509a348e60561449590708a0fa194298ae08a348e22520ac2d825445056888158e605e11c2984512c751290b60821f4631e40d10e23284d0ea3c8451ca3d84243ea2a044158530490a2154308961662281a91d02b42c124338e51a42a8c616c10c11c248410761a4268e612c2d8228a60ce474631bc3d91a02a8710669496612c2d8378a618c359090530f618d1104b0b61ec3191a0961ad152440ea1c51524a0de2281844b0b61ec8d00d84711a22831a2a488208f208a4948516416c698570288a69291510912c12a8e846a2214c630e61ec3ac3987b1ac1cc6f2741cc298d30452563785a85513a2342fc7d49436d1311313489)
x88_h4_2_39))))
(br 69
(br 64
x88_h4_2_40
(br 70
(k 8 19 0x4a84b1032422889084b09e348434258d236c888ae0991dc2987116c0b613c258e21dc590950b61142888a8d50aa2547d04b1c42c8be07e12a3e82541b022094770ae21c5d07d0ee1968b90d07117c6505707d3342f81f09e0a613c4c8aa0871c4651844542385f0ae318244278ae0f42c8f60be16c2e90d0c213246c3d90d1942c86c81104e0a4818ae21a1842c8d2002444188668c2174950e513c0b225479a220be4542b8352642545d1546f03507708e3284f0a21744342687b17c0923787b1841ec631211c40fc570551ae1dc592142543d85f10a3641a4c50c212a5d89086f03110a8a8ae3983b8e118e10a8a82b8bb0861490906f0ae2283f0e518a1142b8be0a63184723a0ae1142f8c2368388c309604d46c2143082e0d43882190d1746f0c11960841a87290a14c2e8be0fc41c3788e13c83)
(br 67
(k 8 22 0x5604f0a64a8e21be32c298850991c43b8aa0d410a1587a10a208358630b61bc4502a8991ac378451341c41342b8772541884514431c1a82d07a114268b203d1ac7787109a2545d0b10a217443c2b12e0a22643186b114610428ae40c3991702b08a1cc610511721746b1190d61646f09908a1bc4d0e2328164990a61c40922641d05a2a8350c50ae3284a8991b61c4450450f42542283d0b22683886f1921644a8ba348688228ae42c174591e40d21750d1ca0e22284c85d10a44c591ec2cc144349ca44c14d010950d62151d1134ac0726886b3247d0388692540ae2551b0f61c4450aa1344348e8530e2328388de16610c2986317491)
x88_h4_2_48)))
(br 76
x88_h4_2_51
(br 64
x88_h4_2_57
(br 70
x88_h4_2_61
(br 68
x88_h4_2_65
(br 71
x88_h4_2_70
(br 67
x88_h4_2_77
(br 65
x88_h4_2_84
x88_h4_2_90)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x8100000000000000000000 := by
    rw [show (0x8100000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 80)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd2))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000002680000000000000000000 := by
    rw [show (0x40000000000000002680000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))
  exact x88_h4_2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2.result
