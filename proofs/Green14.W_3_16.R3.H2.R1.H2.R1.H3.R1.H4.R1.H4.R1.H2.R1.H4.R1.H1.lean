import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1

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
private theorem x88_h4_1_0 : ClosedState 87 238 (0xc400000000000000000000, 0x40000000000000002a8aae0000000000000000) :=
(br 61
(k 7 15 0x3b1fc2785f0de15c1b8770341641d8570fe0c4408ce23a1bc2d87905916615c218331a6448530451021ac7f08117c9103aa2a244034338550de9087f09117c9905f1321cc630948430c614c570e51fc7c83f8630da3986512521e3b47290250846c3987920446c3387315c2c8598c71fc8d)
(k 8 16 0xc60ce464259122324443593222a3e8a105b2341e4448992440cc1e8250be05f244990291221141e9121121f44c942091094198790522848112105246a522522161c43b06f12c1c44312908e2d82e8c6232044318711ac42c14c430491ac2581885d0ee388410328ee12c3085d0de3185983b0be18c3c8b64887d0908b31144341c84b0de15c1f92a0d212c1d8ff0fa15c7706207610c8c84b0be1bc812241dc9282d83b4841dc8c8d618c9904903307e12c3791206f2cc7184b0d6408358430de4c8148c65080490ecb34a461919086232258948770fa2841f8a61ca454928b60d2474309211d60a4632347f1290760ae0fc7f0660f215c2583b86f06f2fc3e8570f29481bc8e84a1ac908570963f86722442415c7f25445c3c85705708e0f41f9174a40fc3185709616c7f23403e0763c8148252243b814902255290811424847f26473))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_1 : ClosedState 87 238 (0xc400000000000000000000, 0x40000000000000002a8aa60000000000000000) :=
(br 67
(k 8 19 0xe2174328218de22a2981ac912421c4218489320cc6d06b0e2194484450471b4188fe16e1fc298198532647903d0ca2640dc791ec0a22282c87911237853049264730e31d210c3c88906b2643f87b11514c3847316c1fc2985b0d6086388732164a89485d1320d60ec4a91214c3ec7319c0769485b1211321fc3c8961ac1ac430bf0f21c4732041b46c8f11030da3986705d1023f81c8571e4374379223180ec398172dc4c84c8e20523190b08119e394238310b31cc318fe5081228aa5208a1fd210860923985307316c0f224515242318488791ec8d)
x88_h4_1_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_2 : ClosedState 87 238 (0xc400000000000000000000, 0x40000000000000002a8a860000000000000000) :=
(br 69
(k 8 21 0x2f4828298770be3682382906f184790610fc2c83085745c1dc9085705745c12c791941246282442c8de0ae3c8652348590e0590ca234470a617c630491b648c2085905d18c6b0368791220d4491ca16c258469171043082487e0d6318fe22617c318829170b217c31a363d80c41ca3e31c468648a220a208128651d20e4218920c62341f8770f213c610b20823d83c86108218c7f1f41642a85d0ca1b415c3d8310b23e8610cb18c134491cc16c368238ca16445c4683f17c30c918d61f4288848790da164358e611a318872040f23c4378920b22043c9fa43c9901a88e06a2e86b8961dc494378c20e40947d0490c22a8658c60ee3f8398651ec32c3b8470d61fc991d40d68b9091050511e44888e0e42442785b1540f2248fe1ec2f81acf10de43c8122420a0a4470221dc2a88d0fe21c3447286d1021ac05c7f4542344486b0ee2051907d0fe18d2106308e0fc2788744422a21c3186f0fe08819264a1)
x88_h4_1_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_3 : ClosedState 87 238 (0xc400000000000000000000, 0x40000000000000002a8a060000000000000000) :=
(br 71
(k 7 17 0x228570d20d616c318788910c61948b12422c8c86346c1043187719c1a44883ba361744c8f61d22644a48488b067116219e2116259190be40822c2da1610c2b867061061174318990823f8fa0491743b8198630d214c4c88e0d60d4308ce12c75045875124204670f64484244589236c3d91b05912a338e609246c1ac670c61cc8705b0450fe2646b10114c3183f8e61ec1020851922c4394209e15433903069112184508431cc8d)
x88_h4_1_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_4 : ClosedState 87 238 (0xc400000000000000000000, 0x40000000000000002a8a040000000000000000) :=
(br 65
(k 8 19 0x2421e437c7885108207a3784f2440961ccb30ea07c1b81d90e01e12c438ee0fe2446f09e4a81cc7e87f0f22449517c1e41ac910fe0ee4a8ce07a1dc1b81b88713412c7f12a0ca3984f04d10e1fc3b8690722d87287f12a3391a0911fc9088103d21e1bc248551cc204670911e48907924a4342781ac8d87911c2e8770ce4a84886d0ce13c8706f242468c607f1122051f0862441c81fced1942344f03fa52484318be22e16c3a8891dc8b09089117c1b84f0ce0761244884f102378928812421cc7710e1da0648b2841421ac7283909a1e8cd0691423990f0ea13c8f)
x88_h4_1_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_5 : ClosedState 87 238 (0x8500008000000000000000, 0x40000000000000006280000000000000000000) :=
(br 69
(k 6 12 0x4884786f0c68a9290a611a1b41b8614843a41f94e14e4389084494e44c2186311e3d81f8570de21c3d93216610c81)
(k 8 19 0x7b0ce0ae082688c72441148a8c72340ea0ec3e96624a484299a242834477a5247c0484520c0c42291e11a72820c718732dc1a4928c51221d4cf0661943e82247315c770248a60841f81f83309615c3790a09246c830c70ee12c3285719c3882b91e0a60a64688f1ec2146b1b414c2dc37a5200a0440f82b0969083888f1cc358235252424a4378730ee418418771e49509289107e8d848a0e0952dc5301b0560324181119c494850830e64784883390614c428de24e3943985312111e468f631819d2911e484258198d606b2dc730d311e10c3ec731ec2cc248e32141b4268428de3190202207e1ac419ce10a0ac128de12a21437a160312144788d0da1ee408f65380362443a9669484b08184b112228951ac2d8359020fa0ce2148d05e11a298728d6318158e61a608a2143c8c63d88486b0e61ec0294e43814d210d618c29c478771cc484228811120ec478a71ec99))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_6 : ClosedState 87 238 (0x8500200000000000000000, 0x40000000000000006280938000000000000000) :=
(br 83
(k 6 13 0x691cc254770ca05618c7b03b2023c86d0790b219436a1a0ca1dc7d0770da1ec8d1030c21cc8703d03e0b4918732141e43288d0d21b491)
(k 8 19 0x411661d82084d05c2444688e1be2f8991bc0cc4c82105610c298351dc264264158691bc4392e21a236265210b20ee4a82e85940c298f20f214c348c60910994840ec450b225414c611e40d44c8ee09a1844c8de3289092b18a45c7281c8b20b24684b8c63d84382f11a3f42f84ca2a222254970ca1322981083505614c770530c2194511cc1541c8990ee0873b46185f0ee25cef0e512293917049314374631ac0f2248608e90ee8d8318772642348a89717425c5308d1ec6d08711a0a2378848ae1540ae264770761343d8ba1641323787b0ae2f8678571e421c3d8791321842b8a61da454438e60be0ae768530ba3180d86f0aa18c6b06f20a25c868da4282e86b0be15c298298770571cc1f8560e610c298c311c0ee0d8571be32c2983f2344443c85b0ba43864887194234958f610e4543484f18c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_7 : ClosedState 87 238 (0x8500200000000000000000, 0x40000000000000006280838000000000000000) :=
(br 68
(k 5 12 0xf28283b21a14c15c6b22a0a61cc5f02b8aa0ac6e8391dc4141e84d0ba1dc8a88e21a17c7d0510ae1f4a7)
x88_h4_1_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_8 : ClosedState 87 238 (0x8500200000000000000000, 0x40000000000000006280818000000000000000) :=
(br 65
(k 5 8 0x2784b04b10a4b825869414214298351dc1f41f94e2362142e8de12e29c63)
x88_h4_1_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_9 : ClosedState 87 238 (0x8500200000000000000000, 0x40000000000000006280808000000000000000) :=
(br 64
(k 6 9 0xfc1948c93219a19441a0e056124464398831e51107e8be3d83786b21a11c8503d9ee12c3c92103e20ca710d0fa19487)
x88_h4_1_8)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_10 : ClosedState 87 238 (0x8500000000000000000000, 0x40000000000000006280aaa000000000000000) :=
(br 83
(k 7 15 0x30c1021d44883600c08a2e0ac7f81125d8c312221821443076264330bb12c1c42a86714c2d84a87912212a24436836264631bc2368c83286f15416c319210224a83c9023b815c348951323c84c84f0a618c750910a6174770fa0aa1bc8507d0da408d61fa1dc3e83e84a8ee1a49906d0fa408658672241a22b87d0de428e60aa174158350ce2641ac318ea1c43984c81f22219c388f221209e1c8770e23e82687d0de1ac8506309606a2647320497)
(k 8 18 0x8a81f08e1bc338238490fa0922b86707e1ac8107d2244c83186f07d22419c1d8492044c8f20be2042b91a03619c950319820c4598319b61cc2c85986324422a359190e64483985916615c448532342342d8b30c63e8398890630e63c8672042443c85325402e8c8f10e64c8298378e21f40de3e8c624a0dc551250aa1e82d8bf0a215c3387d22418c3e87905a0940b8712641c44c8670fa4083ac850c616c3991a1be14c33922948ee04a8d616c258310c63a83a86b0b618c7107110a338254358631d46504b0c615c3382b90a1c4248651b436c319322320d61984b0fd1be3783793212a19437885132318ee1760a61dc15c6510c14c1c8990e21b44a8d60de1c4218158ca2d8fa0990da2983b0960a60ecd90661da1b41885d18c7908c87d10c1d85b03ba3a264378c640812c318ee3244c8510d10ae1b43b8651f41c433899067132198510390ae3e87720417c298de092094791cc97))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_11 : ClosedState 87 238 (0x8500000000000000000000, 0x40000000000000006280aa8000000000000000) :=
(br 61
(k 8 21 0x24442a4a4a413c8592e08614c5988a12e1c4208530ca3184849483f12225c4d0a61c4328da1ca0e22789709118c368d604a12c2b8650914a4770448450da598f22562cc4482251f14c5b0224f71761592908a3e844848a42112228e50891ac5f0fd0ca0fc0fc851221fa338448ee24a1341f85725c14c388911bc590570ca0894747d09719c2f87082b1123787726408a5987712118c0bc218730ae368194ef0a615c1f8b24683341cc3ea4a2b84287909e2f83f06e099484108591bc26494815821036928ce0ce13c770991127288484f1321dc3192e40814c4688112e07a3983e0b425c4686621618c3b85e10218c430d70c63683107713221444821902234250c30aca7)
x88_h4_1_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_12 : ClosedState 87 238 (0x8500000000000000000000, 0x40000000000000006280a88000000000000000) :=
(br 65
(k 8 16 0x4340926690d11c10a1ec6d0b218c9703aa1a278494398973b4278ce0e512e868cd06a13c7703a8694342447291a1cc4b8be1e224420831875464398e311f0b2298949251dc6f05f1294343988d0450c61cc278ce06749c8d9210e6378fa1220fc4b84b8be13c1b8928ce2523784b82e99e0ce778e31dc1bc27a0a4a89282ca0e1c43d84f08d19c378868671dc810e310219c3b8338811bc4687491111a32c428e64481cc6f02212e868428770f63683990d1f412215845234a7)
x88_h4_1_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_13 : ClosedState 87 238 (0x8500000000000000000000, 0x40000000000000006280a08000000000000000) :=
(br 67
(k 8 21 0x398430d60d64742b03b0e63c8298670861ca3587b1140961c4910f20964286707110c1883286b09e39a2a0550c23587b0a62361c4731dc4743944d07910a3e8328850fa2443c8671bc3948d18c05610c398a61f21c4318d60621e8ba02d0ca3984301cc1b3b48e88e8aa1bc630791ec494378d60f2064531640a61c43186f0ee1ac9106b2522cc670530ba19c388e64a82443387a1224a85305d0a63987b0e31ac5b0850b34342b86b12a0f42284aa0210a2c82c84519c990d321618414c2a8661043c86884f2646682986b07210c7d0a219642c398de0430d61ec170de2c87c8b60f6424318ca4b81e46692e02e9481c88d434114948de0ce16c4686f1f4830631c601f16c3f0531548183985b1ac2449510309216c129325389488323a4342146f0b63b43e86987d10647467073066104378671b23c83185b0831cc808db25c2143c87329c81)
x88_h4_1_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_14 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d0dfa000000000000000) :=
(br 62
(k 6 14 0x35c958650458791741742b06a1249306b0ba4a81e4931c44646181a85d254730730f2338338ee08224c188590a20ee648790770ce16c458d21c4970790da254398cb0ce25c6f)
(k 8 16 0x9e4a41bc9502451b3043392612a38c2d8c30710c2244498c64b8378930aa2c8ea09a1643886520607219c17c298b21c49105308612c2d86b0c63e47192a3b82f8710ba0ea0ca3b92a24c1ac2a8510ea24c1dc7125c378d20671d42e8710338ea1dc951260531dc498710ca1bc7492e368628658298ce0c6378248671ac9504112a1842e84886a498618410660d64a8931942540cc0f8ca38c3b8b20b20bc3589102f0b21b44885d0b63f4931c406a1a4e905332c48c328ba0c624c7125c790530d60ca0d62c8711e428819c532120ae3592a21248c358710a24980e28d92632c2987707125c6d1cc1dc4882c8730c20d64985104919637c570aa174318f20a63f42e84a8531cc3f42e83f154691250c611c2a8da1fa24c1cc319621dc18c691d418c8281e4dd0da488490ba0ae3a8ca0932cc1c90b0531261b4470970ca1b4348791541e46316c8b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_15 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d09fa000000000000000) :=
(br 70
(k 7 13 0x1161249309525c25c590cb0531642e8630470e91649312e3c84884992e13c710970921c46505d1261c42542785f0b64b8fa12e48c164318a60a618d2102385f12a068491b46f10b0e22543c87d19c3a45985725212e14ccf09143417c6306720625c590671f477)
x88_h4_1_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_16 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d09f8000000000000000) :=
(br 61
(k 7 15 0x3d0ea188730da0ea08a3881c8491b4114368d2226318298e64b86290b07d0ac0dc178c60560e43f0751263a4368aa458178670ca1d41887306d08a4b8631161161a85b05517c790730da1a43287906d1b64588d88b24c5907103f0e42483ea260e22c84b83f1e48d)
x88_h4_1_15)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_17 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d09d8000000000000000) :=
(br 65
(k 6 15 0x7e4b8911c42446d09114425c64851164244378d224a0cc650350ca25c4890d0713f4928f219e24c928df1d41643284d22e42c8b04b05325c328670e21bc7306d07125c4586f1f41221f8c3093364348808651548d)
x88_h4_1_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_18 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d0958000000000000000) :=
(br 67
(k 7 15 0x1ac18c838359963a46a8562361ac490e31264141943b8d62e8368e107234c2483084f1162e8470471bc3f03a8910f2658aa2262440e42b07d0da1cc328921222e84887e4a83b875063194174550951cc104328631e4530c112a164298930f20591ac278951cc1242c879154710249d23544a8712340f44185b0a61cc3fc6d8f21547b)
x88_h4_1_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_19 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d0158000000000000000) :=
(br 71
(k 7 16 0xd4830be184082738631860623d83189a0f614c591d40723a88b0e624e1cc2e9060d62c8ca08e0d612c5d04b03e3980f8c23482786309a25c2e83985d1a42c8e20e60b20c412a5630c2086081f1948c80f8d20ca4b8fa08b0ce0d2308971d422c4b8fa12e388298651cc9509323241c4544b8e21142b8748611ec3284a8d20d26c88b8c30ae488da06b2441ac318c21cc8189507b1543344887512a3690e0e20f64b86d0931061b4670d23648d)
x88_h4_1_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_20 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d0118000000000000000) :=
(br 66
(k 8 22 0x1042681244109a154310390922782488a0c242c13c9308a1a80ec350de348114830d619c19c378431a4498e20510de24c248691c48c8d306f126238fa07d2f47c84507d36c970608fa13424c308470ce25c711b446c388510c23b8378971260f4418451010de2085986a06225c4982f1c448c298711063b8f2162184348790a206a1345522c1241a8d109a0c4288358e21f62a8691cc3a43487910519e25c7108e1621a91a0d31ac0f4930d311a124530f20922a90e09a1c4248368d24886b8c30710fc2a81a87311a3486b07d11a4b814c3d87e1544b86b1e45901ca1209a1f43889211a2c82c87d1a48f)
x88_h4_1_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_21 : ClosedState 87 238 (0x8c00000000000000000000, 0x400000000000000063d0018000000000000000) :=
(br 68
(k 7 14 0x3e8790e61240763c9211220a63988b32c1943e83f0ae08e3789319c0863383b8b621c308931110d23988c89307e3c8911c41d4439191ae1161f83d03a8aa1cc1c88b1a47b02987e11611c1f9ae09a2a9070d30de1c42a8d24281d43784f0b61e4e30e20e2248670299d23987b0ca418348154511d44987305307a1a48505719c1844288b1f48f)
x88_h4_1_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_22 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4c113c0000000000000) :=
(br 59
(k 6 11 0xd2868428630a22682f98a22e36c2c8ea0d14349907b03a8f633c619060ce6c83da320a20e4990991be1062e8c6328198dd0ca43411d1904533c7d)
(k 8 17 0x13c228228992fc6287512318a3184c8c522c154228750a617445c858550a61744d0f10761ac488a20d61d45b0ce2161146920c20c459170ae2643a8be0d60d64285d0c22641ac490d20d21d4e31fe0c50ea358ae2c81646784f21630c1f82c9264182dc4c8760c22d4590991147b0450d60ec3b40f83505a12c24c6107a3342385d1642790e092122264750f623a264488ba0922643d85d21c238c60d61a43d89922c6503f09e19421c2b87b07e6480e49308b17c6111708e208248611160e43107507513c394310751941f8d20690fc1e8871140c4418b71be14c1f84511628821c750a224c3d869075022114308930a617c238ae22221c288ba2c80e4610a20a20fc228d208722c24c6116419c3583b36c7790a2223941345d06209a2c81887b0d63a8532647d))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_23 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4c103c0000000000000) :=
(br 60
(k 6 11 0x24c3d98a2fc41845c4189e0ec1a43d91608e17463194242328350d645c308be1061267187b0cb15c5f85d04717c590bf09310614cc324a10e1142b8931944c9170571647d05d1c222e8c89906618c77)
x88_h4_1_22)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_24 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4c10380000000000000) :=
(br 54
(k 6 14 0x6a83b0921ac2f86885f0ae8b8418871c62441d90d0831242b89a246298590610bd1a4288590f22647d11710d0a23e87b1dc18428891087126124308b226420c488d601a19c248991e42647d0ee22c65)
x88_h4_1_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_25 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4c10300000000000000) :=
(br 55
(k 5 9 0x42c918dd0520ea184348991347702b0991d47d0298fa1dc5903592646421c7d07d1a465)
x88_h4_1_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_26 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4810300000000000000) :=
(br 70
(k 5 10 0x490a21a43c86f0671261ec4f07b1647d0d91f6144318ee08b1ec378630ce196368770631a465)
x88_h4_1_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_27 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4010300000000000000) :=
(br 71
(k 7 13 0x1341dc9108b0c61dc188ca0f60d64c84c861194590990ee2e87b8618b23a82b81b05e434218451f41343a86b0fa1ec1343a86b1dc1146107d0f622c5d1a41d4358450b20b21f4692140ae2647d09913420c6485f16446441a2e132184618ca3686c8f708a1648d)
x88_h4_1_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_28 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4010200000000000000) :=
(br 56
(k 7 15 0x7b12623d1521610a1346788d0ba24a15c4685110e0fc7d13c10e4684685b0f6188830831ca1f87b8830d64786518c1444992b22e22e1444689a15c14c498c20923a82b8e513c16c20c691263184191e2c84384d0c61f41343587d38c1f81f8ae1641ac8f05312620c23cd11946d0498e30ea6886126405a1d4328690b22647b0fd11a23c630651fa2346e9191bc77)
x88_h4_1_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_29 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4010000000000000000) :=
(br 57
(k 7 19 0x3086911a5f81a50b0761143087523e1341946d04d0561145923c05e0f4650da1742c84688b0da3087517c1841242987b0940c42285319c2e8f70a23e83282988f1b424c7d0931a46b0439a219c7282e86718c7103a8a2124324148391b40ea9284b0750d63288716430c858cf1a4389060a2164388288d20aa1c45d10d234174188590d22581c86711e318ee0db17a668d90c64541888791640c308251e414c878790e221c358650651dc99)
x88_h4_1_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_30 : ClosedState 87 238 (0x8408000000000000000000, 0x40000000000000007bc4000000000000000000) :=
(br 64
(k 8 17 0x18c1168c9090860d23d85b02589a3443384118c104e905111a1ec5923c3a44789917e17e0fc3d89908e318ca1b21ec10c3787b2643644c87b18c3143d8b20be364690e63b88b85905f1340e42184d1941145102f8c613c8b8da23a0ca2c8ea1aa1943490b22c0d426859072399060b607e4183b0f609217c3a8c611a2c81f8d21a23983183b0ee394991c40824183d8348670f6418bf1941068780706617c771e409410cdb07b3a40bc5908219c17c3ba421ae5f8750fd1d21d48190608313c778774747d04d0b245c20c2d84b0c619c4c8ca0ae2647d11d1c487)
x88_h4_1_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_31 : ClosedState 87 238 (0x8440000000000000000000, 0x40000000000000006b880e0a80000000000000) :=
(br 63
(k 7 15 0xf61ac4783d91d212228748d31861ac4987b07d35483a520f62342a8710ca16c1ec3142c16c2587b0628f83646709210c6d05984b0ae2f84702b0761ec258e21323a46b20417c2442985f1341746b0479222c43d8ca1f41f49918c0ca2247b1d630c8c84b07b1c43185b0e113211c4488f1ac1ac4c871204a9)
(k 8 22 0x229090ae4641d82c8d242c1881ac6923242c710c90d20ce35c711b40be318368670b22d8178a63e8454590ce0ac048310ae13c1645f0da3a814c318611f4388690d654823c650ae3d407e19c6508e3c86b0668ae19c2d85f11e18c0f2888d6096348e20ce23c8d8ea0ea17c7d08f0e21d4a924c0c42786d0ba11a3186903084f2320fc8d1c40ae4683d14c234234571262f81e8d624611a5b8f912607624c490611262f85206e0fc3381888d15c2344f2240d47386608d126188208490ce24c450430c2484498671b4318ca06e2344882f07e11a2f88283f0d614c571263c8208350e2194194631d40dc2f85705e0fc1846d05f1140fc4489313c2346316c1d41784324a15c3385f09e07e23c6308a42c7d0699120be13c710d31ac0fc7d0c640813c4d1ce1941a8278fa15c24c7a87d0222f9320d61c42b8148be1963e88791211a16c8f2a47b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_32 : ClosedState 87 238 (0x8440000000000000000000, 0x40000000000000006b880e0a00000000000000) :=
(br 55
(k 6 12 0x8c8e10360ac1d84b0409d246c4c8d61ca084258751224645b0791322043289118c164328318591c42f8750d60921d47d24c226598990d63a46282f867046244298b60be14c358fa3d81c47f05f0d6628890fa2fca9)
x88_h4_1_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_33 : ClosedState 87 238 (0x8440000000000000000000, 0x40000000000000006b880e0200000000000000) :=
(br 59
(k 7 13 0x1ac2345b0ea18c2246588190210232c8d1230f23184885d1ad2905310218c898448d23d814c590df0a69482f8f60f618c6507b1d47d0ed0b618c348530da08a1646b23c2cc3d85b0a611e358632641229485b89911e358fe0371ba3e8810291e41ec891250c64687f0eb23ca9)
x88_h4_1_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_34 : ClosedState 87 238 (0x8440000000000000000000, 0x40000000000000006b880e0000000000000000) :=
(br 57
(k 7 18 0x25616c3e8630b708e1bc3b8118510de3383f10f0ce4446685b2240f25b8f90531dc1f8670be1d47d03d2342ea5206f22415c5f0a61c40f4298671f47b02a87147c18c1e8b216c3683f06d14c16c3b86d1ac1146923c4a4908478f64c83395207523c2681e89917c2b8710991ac1d47d24c0ac7f)
x88_h4_1_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_35 : ClosedState 87 238 (0x8440000000000000000000, 0x40000000000000006b880a0000000000000000) :=
(br 66
(k 7 18 0x6707605c2784d4a4730ae07e15c7b0269230e2498571121ec530930f62245f07b05e0dc498470ae2520dc5f1f41ec630a90f50fa3d8931ac1ec2a4890d607b2cc5f86b14c388398b70be3e8de09618c14823454879205290f60f62987487b1ac770b3102474358770931f42a4398310ee388fe0ce1743a85906113c384258be0fe298388c61a40dc788490fe3e81284d0fa3f4338e61da1fc770890e21640a8d609224c8881b8930a63585f2a48f)
x88_h4_1_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_36 : ClosedState 87 238 (0x8440000000000000000000, 0x40000000000000006b88080000000000000000) :=
(br 65
(k 8 22 0x490e204913c478371940dc328c60c6174328f609112487814d1124e2346519c2441747b0c61b446c468ca2f83282686518c2886d06d1c47f04506517c3f91209322e114670be1fc1643891e0ce0fc3f88f24e174651ac4643f8488920fe9583f853434908488110621443287118c6f0e70b21ce3881f91233c868288890923790a19e05d0c627a1a2228b8650fe1222f8f20de33c3d8c31d414c164388891bc268678750c61bc6522e3b8678c307e17c3f88f0ce1bc3a8e60c64841146f07e11c1247e91d07e3386a87b07e2f86a8ee408248e30c60d611c398be0713449086b0921446f0b50be434810371d40923386f11e1c47b1f412c12c2f9860d63788b8c60ee17c7b0330fa1c425a160be4782383124ca904990d13c1247f0ee19c4784784b0a91223d8d517c19c298248ba1c43d9121d45b)
x88_h4_1_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_37 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bca10a380000000000000) :=
(br 67
(k 7 18 0x30841116358288458ae13c308ee25422c1847708b1ac248ca08b1ac4a86514c11e13c4a8ca1845508b0ca23c22c771641849083092a2d83b861174102194911162542785b091164308850ba3180e41488b114114551b416c298fa0611dc238530391f42b8f20c20c27390b0ca0ca2585d19c184358e112a12c3b88b077174a9)
(k 8 20 0x10d1ac6880a63ca4a4148a86d2542544d1211d2244358810bd1b415c1783708e30c358ea32859895164104298488ca0311e43592a2f813421857204154488c722a3a81747514c1d45f05f8952043a86518c1941948085712a4084885f1d46b15206d1163a86b0ba3483a85b1f48f0791f630c298889190a60da244328d60c23191e05b2043e8650da1e4104610ea948928c90ea2b8778fd23210c2986b0720f231a3a0ca15c2691617c0f212cb708e0ac2182589114c358308c6348948690a60e41b48f06118c1f4328d62e84588f25415c3188f06b32422c5108b19412c5b0be2c84791506e1e42788b2a4770348570ca3a87d0478d60ea2d83084109a2a51904d12a318ee48467))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_38 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bca10a300000000000000) :=
(br 55
(k 5 12 0x12911646c7709109145c908751942985f08b10e4a8458c62421d47d04b0b218c2a8d606522ca9)
x88_h4_1_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_39 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bca108300000000000000) :=
(br 61
(k 7 13 0x208670de1161d4938fb1941b4408208651ac1ac570ea478478fb134188918a911e0c47d8a611e11e22c3399207e15c378ca1ea16c328611a2438b20ae1bc3286d97e24e16c3283123c618fb17c0c24385b06b194378458ae0d23a8ee10a21c9088f07717c7d)
x88_h4_1_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_40 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bc8108300000000000000) :=
(br 73
(k 7 15 0x1bc3c8134911921bc3a8671ac4743387b0de1d4650278751941b46b06b18c18c4d0625f8238458da1bc1e46306f1a4338458d609e1bc318691d4950530d610e1bc3588b254a904a8d609222c6d0c619c348458de1ec254328ea2c8378650cf2143a87b17c124668368590aa2a47b0d20ce1a42a8ea4782f9210da1d47d)
x88_h4_1_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_41 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bc8108200000000000000) :=
(br 56
(k 6 11 0x682b00d23c928670668a92042b861036a422a49521e14c8703390221c1e43192a12a298338d23b83686124218c2f8a919a1d493)
x88_h4_1_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_42 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bc8108000000000000000) :=
(br 57
(k 7 17 0x498950e21a223c1e4950ce6183e87112a858478951161786508b0761c4858e711e1ce42c950ce195190590be1c44644392a2b83288b14c22c328950f219c23c511260cc378d206b324438950388951150f0b219c348ee12a12a8583c8ee4081948f06a0ec388438a617c2b8670de11e3e8f6039062598498872541e4328951dc24c438951c43dc3a8951f439c4a91e204a9)
x88_h4_1_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_43 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bc8008000000000000000) :=
(br 68
(k 8 19 0x478d22041989e4587101b91611c8e8931ac0c2194349162144a8ae1261c4428a621e2548e92116c1844788b0b63a45f0931022146702525212c1acc917619c1ac4592511e3a90f12a48425435875176498878e909e428e60be23c338478b63e84143091e13c1b83988515c748498be19c7b040a161ac0ac570d208e498498e61c43d8de06f21e4588f03d0b23084f0b619216c731190961343d8ce2547704a8bb0b21247306f0a60f45b06e13c0343e85b11e3388e90d08216c2788f15487)
x88_h4_1_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_44 : ClosedState 87 238 (0x8410000000000000000000, 0x40000000000000006bc8000000000000000000) :=
(br 63
(k 7 19 0x2186d414268912263345f84108b0f21bc498498c233c0bce51ee11e3448c88e1cc95061863254718bf08e3580d42091e1ba10c9517c12a1cc71a2a3884786487922c45c678d618c398ee0ea18c728771f40e2358d103b0d62543986f08e908478b61ec2ec6486b1ae4841bc9522c1cc2d8530f64391223a1b40961ad190e63b90320a09517c631ce22c5d0218730de4a83985b1f41f46b11e1dc0de4a88f22ca9)
x88_h4_1_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_45 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc8a0340000000000000) :=
(br 44
(k 7 18 0x7b09a174468910c218c1e4468911c61241e4468b622c22c8513c2388d8ea08e1d46501f88d14c3d86304716c7d0850c611c4683e88509218d1d1fa1d45f08b87d0c22145e8634745702b07d112238488611540f42991a0ea22c2288d18c6f05f19c45c718510fa1d44582d89117c1122151511c2b86711b0a21f4468911bc69)
(k 8 17 0x123061122268571fe0ae11c3d83d8c205641c2988d10a11c6f03d0c21e45b0c508d1bc238571a43a88381d4b313c6f8ce4482085b06f124318670d51a42523d86f09e18c4297e1d441c2146f0c21ec338752245f017433a523f87b0f21d41ec8903383f0fe0d47911a0ce1fc7b07f1a41fc488de2284482b8471a445c790911bc3b0670911242f87513c1844890f1920ae11c790ea4581247f0f222c3a8c63283c88910a17e2246286710a1bc4f03490a354448c522c1121bc3d05e12c3388a0ea2fc6288b18c6b03f83f07f0ba2390121a13c8b02987b10a2ec8ea0a13c1083d1240420f43085d46c22c7b10908e428be0921163d8631d47d))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_46 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc880340000000000000) :=
(br 65
(k 7 15 0xba0ec344188d20691144683b0f22d81f8ca08a1242a8de09210a468428d216c32879122318428630f216c5905511a1741bc488b217c328328b60f2194488c62782488509e1e43285b1f4364038550f20aa2144f0b6358688d517a10a2344489e1643286319c10a2786307b16475)
x88_h4_1_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_47 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc880300000000000000) :=
(br 54
(k 6 12 0x468750528b81b8671348590609a47442c8317e2f80ce249060c520c5f1642222983f8488f215c3f10b0c23d81985f19c650e70ce15c1ed1707912222c651ac22c2f82988304216464a1a0be15c1f8c21ec7d)
x88_h4_1_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_48 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc800300000000000000) :=
(br 67
(k 6 15 0x2148b0ea1247d09a3a446c428450ea1b46b05341c1ac3e8ba0f20fa0fcd5194304428c50ba2c836874a36122298268751748306518a092418630b233889)
x88_h4_1_47)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_49 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc000300000000000000) :=
(br 71
(k 6 14 0x8519c3e8630d607f0fa588591741241fc8d0fa3081844904935c648da0631842e88d1a4184368510b20cc348ca0851248790e066444879120ce19434889057214304612321b45f08b8da0c4318690b222475)
x88_h4_1_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_50 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc000100000000000000) :=
(br 57
(k 7 12 0x10e11c338248c921e0c63a8178651b418c3a8671a48f0490491d47d03902e22c3a91706511c2b8628ce2f8478450390ea278850651b44587d1ac0621142388723c0ae2783b08a3d81e8751244580c4458ae1543486b11e11c850ce4481a4778f646c6085d0d619c38c2890a0d6224238850ce2f82487523c59)
x88_h4_1_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_51 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bdc000000000000000000) :=
(br 56
(k 7 19 0x2448085f0fe208948921d40be1bc468d21ae15c24a0a1fc1c8830a62d8488490470c23f85f0b6236399210ec1a4238b30a61fc3588a09217c7e83088a8f803c328fe19a2b82d82911a2f8248ce3688486722a0a21e45b0ea2c86085308d18a3786b062865234268d23180c47f232184608730851ac3686287f08d15d1b10b11a3491e0733149483687f17c2e83f8ea3e842c490ea43c87)
x88_h4_1_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_52 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000007bd8000000000000000000) :=
(br 74
(k 8 18 0x2885d1bc3582386b0fa2f82e8870d63186508d0de34875028a361ac438379be1c4610358531aa0d48b0530c2909070751c45b08b1541648f03285d0b6478fd20e184092418750c28d88785f0ba1d4308e23f821d111121743f86107f11e2585f0df0de1fc650c51d2224378632346707190e15c9086708e17c11e2d83d0ca358e608612c3083fa122ec38c2f88f1cc17c46a4222c1c4438c10a623c630710e61845b0831ac3a83087121623c6504911623c690ce368234889be41c11c469d20c616c3086b1068d87184921e1fc7104919c1bc6904f0ca1bc6d0570de11c338e61d479)
x88_h4_1_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_53 : ClosedState 87 238 (0x8402000000000000000000, 0x40000000000000006bd8000000000000000000) :=
(br 84
(k 8 14 0x4d11a21a3f41d8ca1ba14c46843a461945908503148c8b8be598338870e61d419c79115052154768f622c1d43986709a15c1cc6f214890b31ae37c338258a60460b4108be21c950651120de0e4b306d2546b0450c22f47e887895174368730fd2247104d0622544383183510e6a82388d46c49c1884b11a3f83f8ca4182f42685d1c43486d0650d21b4610dd05216c328e60da0a60fc7b0c21a43991a0e61c4439121fa414199151fc124418872148f)
x88_h4_1_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_54 : ClosedState 87 238 (0x9400000000000000000000, 0x40000000000000006bdaa80000000000000000) :=
(br 63
(k 7 14 0x3b25208e1445f0398fa17c530730a612c7105d1ba11c398d616e0d4770fd1071c441c6711f16e4947b07709a2e82583b0d614c3747b20e429120530961ac0d08619c910c911212c8c8488be194398750b61e42c41c8fa4183b8650be1f4418890c11a42587b0510322d91a04b186908329061063186b2522cc22424416a4246410c489062d82e8711cc95)
(k 8 17 0x21e0c42c80f43587112c1885921410c2986324443c950cf0fa4681544085b0621ac8911a06f154358812152906b0a61641f49483305210410c2b8de1e42982b8790d612c592144642c84b0571e4409120ae0fc378ca0b60f21bc1490a2445f03b8570c61f52924a0fc8d1ec0723582f03709e268750920e20fc2c83906a19413c3389a4888e86704f0de3292507b48419c1945f0aa409120be1e43280e0ca1bc428408653842244506517c4301a84d0ca4487d16c3ec20a3385b08613c7d0c64682f8790960d219c378632343b83103f0661bc3ba360a611a338771941243b2548306d03105a9482f8f62364184906590616e0d4770e914c0e42985b1ec1ac418531c431c852240960b5290ee144418632340961bc8325473))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_55 : ClosedState 87 238 (0x9400000000000000000000, 0x40000000000000006bdaa00000000000000000) :=
(br 67
(k 7 16 0xd619e11c6d0b71d40f63a8351d22447707717411c288598de3883b83b97e38c598f20a60a61bc6b06740c09e1ece91548901aa3649420c490ba1c4378fa06346c11c2d8910c61bd0706a35411c288291c43c9020d61cc3b840966344850215291d21cc7103da0e4485986b1f47f0448fa20c1cce905d10a2dc772340a60bc1d91a08a418470a22fc20c770831bc114698e316c95)
x88_h4_1_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_56 : ClosedState 87 238 (0x9400000000000000000000, 0x40000000000000006bda800000000000000000) :=
(br 69
(k 7 15 0x1292224944900e3340ca1dc4a8b68d82dd250533a46a844a0e0a62544487e0de2e85e83c8be3d8fe0a60bc2384a8be08e1746b18c16c2187323612417c7d20c1148711b16e32c8884487d1ec1f90207909e12c318732540e42787b1f42c86507b20e2f82586320c3b91a0be1141141bc6588d1061f4493dc6091b21249c85)
x88_h4_1_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_57 : ClosedState 87 238 (0x9400000000000000000000, 0x40000000000000006bda000000000000000000) :=
(br 71
(k 8 20 0x4d0da2285f20c0ec218cb0432cc258831c40be309110870ca14c5d1f40610f4778530fc2a8c51da3d816c41a1212c3d9291a4252424258872c4888650da4043487b23407e21c1d82f36c658388690ca2582682f16c0bc348431ec8882f83920c7308d18e3b81ec32a4e174888770770d2398d60308410e21182d4a47f06b2022120bc2ba4a17c2487f2140969491107b32c3648887f1cc1fc5b0db1ac2cc2da124484680f0be12c17c830db07612c2d90e4089490521a0be328c91ce4448b)
x88_h4_1_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_58 : ClosedState 87 238 (0x8404000000000000000000, 0x40000000000000007bda8a0200000000000000) :=
(br 63
(k 8 18 0x318791a69283b83b8d61b42f8650de0850704111215c1dc4492212c1246b04111218c8b0310ee18d1d0ea29822c25a0e14c3f03b8cf116298630631ad1b1290534240cc8904b0921043b0860223586319c44c3b8431660fc698e209246c12c5316e0a62244d0ce4688d83a86d0861ac490610f21582986b0fc17c3b8b30d6338711f422c2a81f8490a60ae388c21862ec770791a6258838670a60fc471120ce14c8d16c23615c258ea16e11c45857194318298fa112244288be0be8384587e25210c318ce20e08e288de20a1346b08b01210c2986305e1ac6d06b1163b81f8771c45d)
(k 8 19 0x38c224908690c65f870838a322fc448f20b61b48d09143c13c2f84888911c1e817cdd1f422a15c511ba3a8808d21dc0cb15c1a8510ea8d827a0e09613c1aa4a24a12c2384f1222483f12514c7901aa4a4543b85304b1222e85f16c2321d4288422321d42885622e1042887e1222e8de09e11c3485f1151e43787707714c8d01fa360f2248530ba3688681f85d1bc13c8d0be3183188902149417c488921d68d82385f0ae18c468a60ea3747888d1741246d1948b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_59 : ClosedState 87 238 (0x8404000000000000000000, 0x40000000000000007bda880200000000000000) :=
(br 65
(k 8 15 0x3586509e06b0ac2284f1bc41c6f8be06e2a82a83703717c18c3789e4889091d04b1122f83706313c790278f20962f82c8a60be0ec5d1b42448e84484b17c1b84f16c1e44885f07911a738468891bc2346319c4644484104b0a20822246f0890b4104430ac0dc2588a1220c63283d2062f8328631e40ec248fa07e12c3188d16c7f0b706f1168884b08b22417c3787f1022388882d0ca12c448a605613c3685f0b62e8ea04b17a11c6792213c2f4338ca10c17433a3e0ce2886c90f09e3783c82b1221222985d0ce3186586d1d477)
x88_h4_1_58)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_60 : ClosedState 87 238 (0x8404000000000000000000, 0x40000000000000007bda880000000000000000) :=
(br 57
(k 6 13 0x378c109211ccb11d0be3881e8650de3386583686b46c12c2b8a64583786d0cb0a6239170ce4182f88308e1bc5b08d06522c41867174236418670e23b83a8610890c22982b8e20fc7f)
x88_h4_1_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_61 : ClosedState 87 238 (0x8404000000000000000000, 0x40000000000000007bda800000000000000000) :=
(br 67
(k 8 18 0x2441584581588932d2503592211a144329168388386f0dd0ea4587e0d60a22348b124164378650d31ac2446346c08e1bc3586541c8d8891fc4943f81ac9109e22c3b85941c1943186b1241fc2ca362986883ea122342a8448fe1f2318ba1021bc2e8513a432c035151b43846982282b18c368910fe2243a48d8532345b10b0fa1bc0a615c2d86b164858488c6888818911a62583783d0a2194610ba0c214c379120c616c2991a3382444b1a644c158698d60921d44486b14c218630ee3881251b0450c23882b87114c184388ba11a0f42346519c730c10a604d1123286b0ba18c9108d122174448ce19a2343e8b61b483)
x88_h4_1_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_62 : ClosedState 87 238 (0x8404000000000000000000, 0x40000000000000007bda000000000000000000) :=
(br 71
(k 8 19 0xfa2b85b09e14c2581588b08a2042588d18c1644087d083234464458c22f83e9150c21061f45f1741fc468611942048a88d0c21f4690c70c2106258dd115106328308be3a83182b91a1941fc4b19c22c418418630b68283711a17c10c7f0c10b2244651b420c8d87d22a174244650ea1b48702d9223348a86703b22a10c6d03b0963f8e21a613c34c3f87a0cc2d8651060ca2e817491106348d610618c3dc238520541c4349ce0aa18c1c8590f446c8791a17e092418258ce3281f84b0c63f84683d08e0cc3286317c1068d88716c7307f0d90fe468bf0d222c77)
x88_h4_1_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_63 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde25d4c0000000000000) :=
(br 56
(k 6 10 0xcd17a18c3083387306308a359820cf0e610c2b8520fc35824891164530c11120d61644888914c1ac4919a23c55)
(k 8 17 0x19c890b618c358358630a603d07b11e228d60fc2785322422423c7323423c2286b19c6108884106a488830d60b706a3591211233c308449961ec358a60532248f027912114468ce2a84888d0b618c0f423c8d1cc4183588d1544901ac772444682986b19c278468468ee2a85b08d0d63184781483f224358e611a244358450ee16c31906288248d90ee4841ed1b0279224181246e87711e488c610605a1348907a11e4691b19c344298e62c82446b0730fc14423c411542243d87314c5d06c85911e3b85307a1ac0561147b1221dc278c216a3341885907a11a278631cc1063983989116449063048a4a0a21ac2c8612dd1105923c1f8490831120f47b08d14c5508303f0731222c87a0891cc4887b0d6184530aa2d82243097a13440c450761122e8cd09105a1842e8b20a62788d19c65))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_64 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde25d480000000000000) :=
(br 54
(k 6 12 0x68f619c20c490d123c2442288330411420c1122e0dc6b0c91060d62285208a19433859106244114489da1f83182c91a81824481a2a1140dc6b1543b4228390910dc124290911843d)
x88_h4_1_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_65 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde259480000000000000) :=
(br 62
(k 6 10 0x564848d83d0b20722243242c8d9494670590594947c83306e38c1c8da0da1061ed1b12409e1e88906114c5b)
x88_h4_1_64)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_66 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde259080000000000000) :=
(br 58
(k 6 18 0xb61cc3d8831221c4448bb1c61f21f4448390f41f84787115438c218bb0ae0ac4f0290c20f623c388aa1c620c5b1dc14c2245533c45c7087d1f6358399150b62c82442a8360dc1dc2ca2a20c6d)
x88_h4_1_65)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_67 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde259000000000000000) :=
(br 55
(k 7 19 0x6b194248530c60a61ac318b21441221c42c8d607e1244887112c23463086308448610761343891b1b20e2318530860fc6707106a0ac1f84911a14c1942686111a338aa08a40c1243387a3681e8492361122c8468a6398218710a61ac418730b219c368ea0650e2164c10d614c42c468aa2e86083f0a624a124338330c6368431f40c610c3d0a61cc5b)
x88_h4_1_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_68 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde258000000000000000) :=
(br 60
(k 7 19 0x2488d18c718330491cc3d87788940c7687687d1121e8388630921ec570570fa1f85b8608f61642487115433c3e87b07305547c179f24342b8a60f61121043d89e0f646c591d438c199230e60e61ec5316c3041f8468511545d04f03d0a63b83b0c624214c3887d1144843e8890a62c90d20c0761ec81a424547683d04b0ca174468ce16c6d)
x88_h4_1_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_69 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde250000000000000000) :=
(br 63
(k 7 13 0x1761cc3d86888947c124288550f20a6388448791942245b065112398760d622e32892849166388148891f44507d0e20e21f42d87685846c2985d1f40f44885d11a3ac6518c1241ecbb07a19c0dc2a8d60ce3e84709a0821f4248e21d46d)
x88_h4_1_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_70 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde240000000000000000) :=
(br 64
(k 8 18 0x4d1ac2b84f0a206612c650448291ac21821896308698bb16610c2588305709e10c8f0451246d12109223c8a8891060fa2252712207223c6d16c4444185911111223c5b12107616c6500d1b4248aa2461041a8610431640cc598432241d86283912c2d86289120c194448831546708324a0cc158350ce124630448561064742112712220c3f06a086244490c50aa18c2c8ed0fa338de2121a610c248da11219c550b2388034158379969281588346c1a88d84d0fc1ac4189202a144710288b220c8e87119c730248b21040cc2d863194748328ce3c81a8891290c63a46508211c268238431c47f)
x88_h4_1_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_71 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde200000000000000000) :=
(br 66
(k 7 13 0x6989106b22638cc10370de3843d01b4229662fc710c921210c7d0bf18c7f03b20a1643b86b11e2a811c288e21dc3588f063424144238331f41548d06b0fe1cc6f14c3e43783b90b2cc23cd30389a6248e30e711e144592043040fc5308d1540f45905920479)
x88_h4_1_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_72 : ClosedState 87 238 (0x8400080000000000000000, 0x40000000000000007bde000000000000000000) :=
(br 69
(k 7 13 0x3642a8ef2061963a46d8631ac2144684288d0aa3b8228851ac5903d06611c288958631e43f86587b2341ac1ac631741643a8b62047d0598f21d42683c8aa1641fc5d0590d63088511a03148c1c9131c61e42c8fa2982486307724418cc90631ac3a4668911648783d8ea1a21ec2c88d1f465)
x88_h4_1_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_73 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4f86c4000000000000) :=
(br 49
(k 6 9 0x3242084d21645c104288590b63e81f43d99216c690370ae0fc2c81f8450d21646b1e40ba0ba4783f0a63e8348f61e45f)
(k 8 16 0x268bd1ba324308878590511848903f0b211e2b85b8470aa11e2281148f2222b9123581dd270bd32406a23c8908211e2c84d1441143d1a4184348308a622649c2b8331542c8f605308e1548901e8d62245a8571a45b01dceb0ae11c8910d0c2298590eb23c0ae4489108e23c5a8d61221dc511740a6072154158ae0d4770350720ac2b8ba0a62d8108350ba05613c890a63080f4690c51222b8148410ae228d608a1120e4570960a62d85d11c0f68b87e8471122b83b1150ee11c511647906b0aa0df06a598f20a60d47709108e1443c8ba07b1042b86b2245f04d02b08e2883901c8560563c8ae0d613c1b8471241f82b88a0c24785a86905708e124790c22c83085b88f1a4224570b20720c22387e2982882b83e2ec1988890b11c2ec791740dc298590ba0cc7b0d71ca03c15c4707a1645b03907e14c0a41e85b23c1744717c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_74 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4f86c0000000000000) :=
(br 50
(k 7 16 0x6b83311b24e1242a8410c235815c319760be23cc90ba348908bb1dc1747b03d85f2241c8610411763243d8ae0890a62b8630c2358f220a48423c2b9120ee23c7b43c344358450f41042884f06e11c1a4298ae23c144478ee2582385d861076908cd11e18c48c448a22c83c8890d60cc3185d05d0d623c5708f14491)
x88_h4_1_73)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_75 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4f06c0000000000000) :=
(br 63
(k 7 13 0x893245a84d0491542381a461061154184348ae17c510c911211c288ba05f0491542587745c288570490f6224411e43941849104b11224479079112348b604109223c691250a623c570a21741847b12112223c89194122478c623623c23c2b07e07918c2092314c3dc898790a2248648ba3947d)
x88_h4_1_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_76 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4f02c0000000000000) :=
(br 58
(k 7 14 0x5349cb503902991e1dd1504b0a615c4885602b374551441e81644b0ae166298658d61f41642b86b224471290d222422434a2a13c2b8b607e12c2d8658d61ea298310571640ae14d2511c7908f0d60dc23c5708e13423c358b20f2298c620a4545a83d08f33423c9103309615c5119445c128598a20650ae4785311c14c4d0352361747711b0924942985d1f47f)
x88_h4_1_75)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_77 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4e02c0000000000000) :=
(br 64
(k 6 14 0x470431d43f82388f1f43d88085908e0f4632d41987891903e9ee3342ca2a244228b619a43c908ca0ca1644b0470ca3d4738be11212c2b86307e4641f44889228812c198630f6328124b317c79)
x88_h4_1_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_78 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4c02c0000000000000) :=
(br 65
(k 8 22 0x4a0d43e8fe0dc4784788a10c268531a41fc2788f08a12413c478aa0fa268c62563d42985512228813c790451541fc5104518c5b07d12223c1b84709e12c3241b87918c590208d211c2d47d02b08a3187909e2e814c7f11e13c7505106e13c4784509106e3184b04f174650278478c60bc238d6484288372042442386507e8692dc7f0ea0dc2791211233c11e348890fa1e44887e0a21942989621a114144488ba1221f80607d3948283708e318be0a617c2d8510b20690a61fccf1742682285107f1742d8ca1d477)
x88_h4_1_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_79 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4c0280000000000000) :=
(br 54
(k 7 15 0x40c908910db08f18c530ba1661923e8770be222418939110c21dc2391f1222985d0910ee478858c309116c2088f0c632a360ae1f4268530be0fa1c81e86123c12c218611944902486949c898c90b61e41e4758ca3d820c7902d83d1e447a360f21844908f17c59)
x88_h4_1_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_80 : ClosedState 87 238 (0x8400200000000000000000, 0x40000000000000007bde4c0080000000000000) :=
(br 57
(k 7 16 0x7908f0ba3b85f1121943243281c8f20a41f8fa0560ae8881082b46c46c17c448f21f8491d223c2e8251ac1143d88f1211da1ec7d0721d83c8938651f41d44784b0ac1121f84b11c1d85514c1f40f86504d0b214c3288911c1f84f08917c3b85714408a1f40b91e13c0f82f0390a20841a8530ca3b83a88f08a11e2588e0ca2245f20c0520f4b5066115164268a220c1742b8be09214c470ca3683c83f0794348a86f8be14481)
x88_h4_1_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_81 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde6e4240000000000000) :=
(br 51
(k 6 12 0x1fc42c770761ac0c4690ae0ae14c3589e0330b61ac650ae408409090e24a4248691140623a83a88112463018c750ee8f86b08a1fc5d05710219459)
(k 8 17 0x14c2d811461029a4a43c770d61743741b86b1641ec2e8c606109a164358f62f92224e18c278910ee3280d61647b0c60d63b9192446909105b46c44c238650b60d6318d2388628d323214c318488c23a817c359121c41684d03307a0d4268d20b34a4112948f614c310c30560ec2d86b0963b845d290961ac3d8448770a2174531140e43d83592214c3a85d0c306a1746518c7f02f8f60f60f4248d606e1944b05709a17c1ac6505112c7f07f0650b22246b02f0ec134328963081347f1222186982306607a12c3d92710c488b6122278248598d31fc2fc288c210c278288b61c46320416c0c42c8ea0821648106105616c8905919410413c610ba14c2f8288c61a43587707b16407c711150864482c8ca16c9100918648c8c819072124184228d31a414c891fc55))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_82 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde6e4200000000000000) :=
(br 54
(k 6 12 0x1044087502085b1ec4089a00a16a268ee0611ec2043d88618c2083d8ba22e1046b1fc3143087f1920d60ce8d87f124710610d60d63f8488660e41fc491940ba3186b0ca10c2985b17c0f6455290573241b85f12219459)
x88_h4_1_81)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_83 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde6e0200000000000000) :=
(br 62
(k 6 11 0x630861941985319c1022f8490d22245b08a06319c0dc5b0f62c86b82f0570f62c8198ce4746d0114c30ea949091a616c34c2e8c635c7f)
x88_h4_1_82)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_84 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde6a0200000000000000) :=
(br 66
(k 7 18 0x1190610aa12c2b84f08a358424711a20722b8c60ea29818c8496e1041fc4d4a41ac298858c62482b88c8c215410c670451ac299120c614c114208d62322b8da08914c258448d63485984916e19c7d02986b3241b8b50962c85984b06d1ce2981284b18c708be232096218532120fa3182c8dd1ac5d)
x88_h4_1_83)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_85 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde6a0000000000000000) :=
(br 57
(k 7 17 0x17c2a8421841e82f0610e22583e8ba0960bc6508903d0963f86114c3b4448448ca154388b20920942885d05d1646d01e8591142e84b0fb0ee46c368ca35818d1f0a610c2c8f70d60be1346d1d40cc2e8752320d61143884d12c318448651646703a8332fc0a8512261a21646d0ce34819d1d202324134591011b43b4808d643c85)
x88_h4_1_84)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_86 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde2a0000000000000000) :=
(br 70
(k 6 15 0x530c61c413c298298b61dd270571024648484b0f60822245b05f18c7f07b1291fc5511520645c1ec7f1b40e43241e87f0ca368531cc12c298630ae1cc670c10a612c2d816c7f1942c8d20670a618c610fe15c85)
x88_h4_1_85)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_87 : ClosedState 87 238 (0x8400800000000000000000, 0x40000000000000007bde280000000000000000) :=
(br 65
(k 7 13 0x1ce0d418c850351a44886288d06a8b83d9171341b42688d10a2c80fe2f8fd14423469082164248fa1621441b4279221a42dc63039164650ef07307f21448a4a334878491c4122128b11b2122218144911342dc9185b1ac2783286319c810c30f61621942587b17c75)
x88_h4_1_86)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_88 : ClosedState 87 238 (0x8400020000000000000000, 0x40000000000000007bdeb80000000000000000) :=
(br 64
(k 6 10 0x8e85f1b417c5b05919c2783784b2324347302d0da09e4683387b42c3942791d07e1bc590e506e0f63b89a09a10c358ca48875)
(k 8 19 0xec3386b0cf0623485d11713c0fc278370ce0ce17c690ba1bc630a221a01c6a8330be368134150694146a9250de3881b8670de2cc2788684b1b4318ca25231410c2382f0fe0860bc3f9f60ca2f8da18a1f4598711142443f83385f45c1783f89a484630268634743386f0fa2791a216092368450762463187d8631c40a21a45f08a0ec7d03487f1bc3e891045404b310108e19c390b305f092318248911b44d06b13c8505f0ce13c1c41fc318ca1041a90d2447906d1661c41bc4f0bd06d1f4338b309e428e60620e459810c6d0e63881984b1443180b51701da2e33c4d06f09e19c7104b1860cc378510c63292209a46c1e8530178634947f079434850630f61c4368510392345b1dc344268278770de388ea08204a1ac868f217c17c2686f1242881b8770de19c650630771d418c6b83d13418c6b09e4289581e86910c06c27a2e0e419c4d23459))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_89 : ClosedState 87 238 (0x8400020000000000000000, 0x40000000000000007bdea80000000000000000) :=
(br 68
(k 7 21 0x4686f0fe0b613c3f8760561224284285f09e2a88c8fe07e1fc5b0cf1e4e301bc4f0fe94819c790be2345908a2480f21ac3f96e39c24a4a06c1983f0b706a0b42489604f1241981f8be2287384289632c4d05505a134cf11921a21469045196124278591bc11c2988524a3a85b8530ce1c48d1cc16c3987f2420a4218910760be1ec1f86f11419c6589e0de4842a83f09e49c5919449c16c398be11c1f86f06e0f42483d91d13c22e2f82b19c81)
x88_h4_1_88)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_90 : ClosedState 87 238 (0x8400008000000000000000, 0x40000000000000007bdeaa0000000000000000) :=
(br 45
(k 6 9 0x1861141541c8710a61ac770c61224749483d867096084fd22435c338598391dc2987b07b17c104318ca2248d)
(k 8 19 0x470ae1ec14c3085d0ea8f83f03b1a47110b086328948650e22f87f8670f635819c4b0b710c598530dd1c4771171a242c1745f0a60ba328c62464a442c919660e30ec0fc2b8da3887d8b323a2fc2b8ee428428b72423f42582589114c17c248e61ca3d85b85b8410de15c0d0790821583f06a0f61cc490a620e338208e523a4287602b9252cd2909614c1ae688dd1ec2dc298711cc31008a35a4a41cb70e212c2b861841174174258572140f41784b1cc7722403e0a41f8471842084901da522882f8491a41b4228e91c41c4158732429280ec588d12142145d03d1dc0a61d8430d61dc672243a8fa0bf0ea12c710d611c1ac3189a1dc0663584108e17c1ac8e8ca48841c268e20d23d83f1071241ac8387b19c890bd1e48104489a3641742f8d20da1ec1d82187b2040ec690490d2318ca0891cc218530c63e8224cf1c212c484570430961942ba2e08614c198fa18c770bf2148d))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_91 : ClosedState 87 238 (0x8400000000000000000000, 0x40000000000000007bdeaa8200000000000000) :=
(br 61
(k 8 18 0x4943184d13c1b81d8390d614c570ce1921925e8ed1ba3b8278570ee1e4591211bc1da1ad2906f484198738a6216318be0820d418c4d0912420aa18c188914a477037a522987a8350410c21244d17c0fc3d4b509617c3c8b24289492106e17a4148b8de1241f8328be0ef24442829066278278ff06e17c1f8651540d41f86549c10c278752522b80f419a4a4840ac6f03b1946706b0aa14c1f81f8621141d86b85510a0fc591e4890630ee1a4298590de17c4641e8532245b01996e34c0783f0720c22c41985f0720be2c8c623a1bc128228ca1641f9123e8474b31a61342f8630da1ea344268688be1a61e4632144641e9120611542d8ca408204589011c43b8e90e91022685f1210c22cc2b8ca0e20ae5f8650430ae2047716415c908c605617c338430923e88282c8814949481f8da07e3c8633141e42b83f09e1dc339120bb06c484430720bc2683287715c1bc6111907a14c8916c8d)
(k 8 14 0x2b0fa93817c531963c85d0cd0621646711d0f21bc4744499e2f4298298c60a63a9220fd24219c630891ac8785912309a1444885912c0bc338890b212c2786b10c850850a63646d04b0230764481d92214c3185b1c40aa24442a321863844b07614c3e85b2340a6929110bd1c4338298b717c05614c9107118449c1e86112215c5b04b05a1442b8298aa08a2442b1e41ac5d04b22e1348c83319c2dc2e8610ce3e9121193742681c4c308e378928aa16a09a1042a8de3587f84d0aa1e81142183d0a2164630563e8868790b21348121402c966298711023c82990d0be4884f05524a14c5b0da071102378b70b2134850b304b1a45d23529))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_92 : ClosedState 87 238 (0x8400000000000000000000, 0x40000000000000007bdeaa8000000000000000) :=
(br 57
(k 8 16 0x790565b83784709e2483584b0fc15c5307909e24a1243b0690de2c81e85108e1ac249023389286706208a3483590213c710810ed2527782907e24207c1f85f0ae2a83d0670671646907214c7b0511be0ac1a82b8511f419c791960a238814c710562321343e86919d291dc112928ff06d0a61543189e05c2fc3f0de2264840f85902e3e81586b17e2f82c87109a1f4168ce0278ce15c8902907e3e83382f1641f41d8408590f2338be3d82b8cf05a1443c84b0710aa318288630aa1ac19c8690212d291dc1f41e4348591ec3b86b1748502b91214c2384f0be1941e82983d1f445c1f8f60da33c2988508e18a0f5291dc07e11c2b84f4a45101d84d0be1bc2384b0ca1dd2918c8d)
x88_h4_1_91)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1_93 : ClosedState 87 238 (0x8400000000000000000000, 0x40000000000000007bdeaa0000000000000000) :=
(br 63
x88_h4_1_90
x88_h4_1_92)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_1 : ClosedState 87 238 (0x8400000000000000000000, 0x40000000000000002280000000000000000000) :=
(br 86
(br 83
(k 6 15 0x8e194870fe1dc1243289722c3d87d03b08612c3d86323422c4690204918c4585324434c4690a2021d43b88b0962343d9060fa22c3d8570ce448398790f611c99)
(br 75
(k 8 20 0x44c2d8530de18c3ac379320ae1848b86b06b22e4c86f06f031265251e41ac848e208614c3187921c48c348790570c24c8631ec0949086b086134830330a219420c5f0de1b614c7b1cc1a44387b0b20c21ec7907b424384358c606610c848ae0aa3ec730de0f24c8ea0d21ec2c86f0e6174308378ea1c43f4990eb0c21746d24c14c4182385d0e620c491b605318435a4a1ca174238390e22f82986f0830e4389420b23446d8ea0721bc771f441c6584986b0ee628728571267e83e86d42c1e4950730620a4631210620a4128be0a21242190618a2647e8632848b07b1a60ca1a44c8e60c20cc2184b0e61ec750730a63e86b8f71b6458858fb1ee4183a8731064a91e17a454368750b213c12c6782918c1ac0f83b1dc4584186b23c851090c624c424218631264586e86f1cc164498f6116428498b60e610c3d85723c8d)
(br 73
(k 8 19 0x8f1110c69183f87511e20d0d07f12c1fc478c30318fe13c7d1741c4378608711fc4703f8c3174188ce06218c4183387f1c43d86f2440611fc3a8710f61883f99e0623386d07f122868878ba4c84a4279224486c8550b63f4339212341443583e86b15c36835a2e0d6338e607d314078390fe1543183286d0ba8588d0630de194fd03708e4242d8652648b067112242144731320f63083d922132244630290c22447111a08d1bc8b16423c3783f90d0de1b8188630fe2b83e8e60fa2381b847234414378310321fc670d706e4590a1122443147f0910ca2150b051116318428630da22c7d0e71c487)
(br 66
(k 8 20 0x570be13d2524203e15c1d8aa0e43183792942c2dc1c8632842ec2b8632340de1e41083b06a9089481f1022184f06e0f60f43c8ce0fa3581d8372840c69090d1ca468ee0a2284318128318ee1f43383b4a40863385722a3d8718432347304507615c2081d83d0d611c508ce0623e8308731f638c6d0210721d4258571dc3181dce107e33c318672347f07f1ea394928e32524344643e8671cc0769484f0c62490600f0ae2984b1091ac1b4358e60d613c830db0d23185907f1123e91e2161f63f8598de0dc298338570a64681c8771f43c90e047072464619251e48486f192072418a10831021ed0b0730ae23c15d1318610e508aa1761ec378508c220c8d03ca0a2048c8a118c8b)
x88_h4_1_4))))
(br 80
(br 63
x88_h4_1_5
(br 71
(k 8 19 0x2291616449c2e82291235822c6b05d1324a8e612e12a11c2e8990c2398c61121646709906614c318891251cc3ac45a321127d8ee09118c2a8470d10d23988a84f1223b8da0591126882c8971222b88b8d60d6368f604325446c4889722a358570da388364848fd09e19c4b92a0d6318188ae12a3b825d110f62c82f8690ee4443d8da3a83583585915c324358da4281ac2c8e608a254530590ae1ac6302d4441dc7b21c19c0ac0d8430c2398218da15c8d06892b2065b88b08b20613ce705f0c61151706a09e1cc878972542148d06b08a1648708719c830258d904b12a3185b25c4282584a8c63388086b23a3685886b21e4587486d19a2548311510a439021b21cc364319ae0da1643d8631166482b0d60da1c50121e06a1340f91720c15c890591121348510e202106458630da48822d090b21a4319191d20da3992a12a1be1d41f264a7)
(br 69
x88_h4_1_9
x88_h4_1_13)))
(br 83
(br 78
(k 8 18 0x298730441643886f1320b21ac4c97e408328730de1dc1c46b1f41942b85b0de0941941986f1f4408f60c60821c43187d3f42043c8f60241b44087d3541750720c1ec1f8248de0ee204570fa0593443c906428348791020d63884090a0821343e8810560fa1c4112647f03a8560fc2485d0a60fe6a87b10a05e0f4299010c61ec2c93243820c2487b3247885103f0fe3c83c9210b2404690e22424091a02201c1583389907e1ec43a0e0ee1ec399960a62051122413c6d85919a0a61946b07b0ca3a883030992898818550464383e88721434c2d8652648f0790ea2041c86d022252484088ee071046658251320446b03f06618c0d8fe0d6378249060920b22241b05301c870db09e44c4386b23c910850a21f446883037863164288728c20381b0e21a420cd91111e44083e86b0f64044087926497)
(br 76
(k 8 20 0x890b615c24c6304f1ac15c970311a4750c9121194288318e525c7101e84925c188fa09723c494718931f4134751b41544a86503312615c8908914c2250b0d2398338338a61ac3990a02389a1848512a1d4448710fa0ea318389223782445b16610c3983789118c818488a610a3586906d0e64a81c8fa10a448ee12a4747184505e0821143e83301e32818c3d19e3241786f0ae0e2488ee1a61543187114c16cbf0310ee11c691e4384858228590762a84b86d1c41d42f8c60921d48d91521e478878e6073194378351e47b06304719c598430bf0f23b82886317e11c328d60923d82f87908e3846f0f10860c47107712e3988684f0ae17c3b86f2242548f20409e488908b60f62a83b81f09e3988185707e3c82b87b0ee368248410fa4288e833092244810910e600c1186d23c8704b0450622d86b0691cc3d8d31123ac8187506b0e61d81d90e214174910731dc7f)
(br 63
(k 8 20 0x2084d05d09a18c8b1121164a43f1a40c61ec8b09a1dc750511162240f84488e474810185050ba45889194314268650ba23c618da1bc06a1948f0de388349250d91126e90b04518618c5d23a488188248ba1dc898298711cc19437a0622495063041244184950e21ec448f20410ba0cc8f07306a1dc2e92a1c4378891f40d44a8650631d28d891873096298918950f22e82686b0da3d8268e22248705d0b61161344785b18c254828530ba23c4b0350ba1f46f0f60f64391a09a09a1ed0b2460691bc288351c4114839120620ec4486b1f442c8707d1dc85)
(br 64
(k 8 17 0x8686d09a04b0c63388c8ee10c1f4338591ac3992a06319c0d4318ee04919c832340fc1cc2c86309e2485e83f0cc0fc318ea4b80fc218730d6268858821d22c90a10d18c6886f8491642341f8661041646b0631e43d48522c0ee10c3590a2543982888d1b4418918690e64b8e20b225c328748972343dc8b1ec0da1949108b0f41984f0e90f62c87289119c3a8728f720c0f6418331a6144328d611a3f47f92a4783544287a20e328710a223c314208651e48707320e0712f44687d19c19c7b0c222c3a44386123c89)
x88_h4_1_21))))
(br 75
(br 84
(k 8 22 0x1c2104650a648c1945d08182f086274498ca45c11c4d0471a4830348d61ec2a85d0c245822c498d611c0c42389d20c24c4d0418ca15c5f1d40ae658610f60be3a89302302a0852309111e2e8e211e17c4987103920c20c2b8931ac1ec3888f14c368e62463781783d0b219c3a91d11e20c4884c86f17c7706d0623ac2a8371e422a17c750a623c458478751ac22c6f08f1cc4542f8ee18611c3983f0c6418338371e4950370e60951cc254470ba2286088b0a6174478711322f83d90606e3c8fa0e90ea4182292a24e2642385d1f41847121c21a11c108091ae4a88c87b1f41f44a8ee23c8d0bf08e1ae16c7d0511dc10c3d8731c41143185f1b6478818318ea2743c906022054318d20a2464468772441f44191621c81)
(br 74
(k 8 20 0x47853023c5f1f46110605f0560fc469023181022f8fa2d80d84d0189823e8910c22e830c2e88f0dc6988e90e20a288ea19e4441441b8ea2121141b88f1be2e82a85321c30825863234458ca1be1543085311a11a3e87519c20c1f88d19e07e4584688b18c288751a422c6183388f45c1582e8671540a623d1923414c2e88d18c771170c215c338530531ba4582f8771543046311a1d220c4f0ca11a32c748b23c8459170520a21943488f1168488b86116438c2987718c3e8d60831246c8234670ba4388f0d60b212c531cc4844584905b0d620c910831643444689e096164468a60b22443c8ca0532c4168e60a623c70a120b61746310e3681f9170721d49584f0b618c092244631a43b8e220e144368530771ac2c8730ce08b1b4358730a23a82986b1f40c4288610d21cc7587116c164298770ce2e8318e30d64883186b0b21cc2445321c1cc810691946f)
(br 78
(k 8 19 0x5888502e88d0d21842291e3d8808851ba24c628d60d618c1ed0b19e38c3e42790a3888582f23e13423c498230ba474468ca11a2f81883b0c619c710250b61b46b1cc0a6338930ae0d2358858f61a22f84c8e608e1c44c82316c35c5d8610d2328fa11e1ac15c428931643886d0c63a81b8530be48c32c888ca0c217c1b88d16411c398611f4388f20909961cccf0f61f48b8ff0c63b817c359233141c47d2163783848e8691c41ec7707b0ee1cc5f85b1f4810b105d0f21843d8ca0a63fc7287b1f4870671261543685d07d0b23c86886d0a62c42e8791cc3a8770790ea1747b04d22e478778e91c41444087116c2c46c8510f21c4650d6022484808810ca09a1947118c12c3b83521483)
x88_h4_1_30)))
(br 78
(br 67
(k 8 17 0x368630f640c4483987b0ee33c2185714c2ec908430b60a43d8fa0ae1f847c2185723c628890ee11214c3b8b22a8264451b24048f8929170de3141cc448aa264590450c22642c8c61b41122a86f4846b0591120d6659071aa0a6479032424181d5111aa194839260c61cc328d31260d61b4298671f47f11d08e1bc0dc4c86f18a358770431f4124630750924190208e14c3d85f8991ac124338891f43b82987b20c19c758d3106478359265481488f2460fc2a4318d61520a41f8fa1fc85)
x88_h4_1_36)
(br 76
x88_h4_1_44
(br 73
x88_h4_1_53
(br 84
x88_h4_1_57
(br 74
x88_h4_1_62
(br 67
x88_h4_1_72
(br 69
(br 70
(k 7 14 0x6285d10b33c1a83687f0d28b85108e0550d2158450a235c8307720233c1b43b9061445904087b0ee144919661c6418be07b2cc868d710617c5304f0b217c6303483548432c6b8a20722e8590be07e1b82043f8591440f8b606e3182f84f20c0cc2c8631b6414531f420c42c330330a220d0f0d71022788886317465)
(br 66
(k 8 20 0x3c8ee12c278690e607211c5d07715411c3b8750f50d2288b211204a1641f8fa2b82a8570ba0771447513411c2b85514c11c2a8be0391747787508915c0ec2b8891546b0590e614c2a88c8551742f83e8c20821846b0d208a164348393048f0228b2134258510a611e13c1c8ba2322f8298ee09a0fc5520c2569391319211e44c511062161f42b88e3681b83f12507e1e4470a608f1f4859061c61ec3c8b20731f41f88f0b22f86881ad092d43c8ae134630570ee2cc1142585f09a144830d216e4646b07908215c288aa05120c631bc0d61bcb311e39c81)
(br 55
(k 8 18 0x3485d1222043180fe248d60dc1042b0ae1448903d0f61143085d06b3141581a8910821e42e8aa3b8408910ee08215c289122382dc8d85d1ac9182506e144318b20d22242489a06b0ac104470a20b2244408aa18c5f07b24618c0be2b85109e8283d1210c6258318b221a18c911940ca1042483d0aa1744083f8a21589088a07e2242e8690561243289117c194268510b21746320c20c1dc2a8be2361743d847164328da0512dc18d1b0ba1b47e8831be3a80ac831121d2288448be19473)
x88_h4_1_80)))
(br 71
x88_h4_1_87
(br 65
x88_h4_1_89
x88_h4_1_93)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ hd1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x8400000000000000000000 := by
    rw [show (0x8400000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 82)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd1))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000002280000000000000000000 := by
    rw [show (0x40000000000000002280000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))
  exact x88_h4_1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1.result
