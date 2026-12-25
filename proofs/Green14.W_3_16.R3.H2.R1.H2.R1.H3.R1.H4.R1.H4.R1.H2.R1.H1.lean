import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1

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
private theorem x88_h1_0 : ClosedState 87 238 (0xa500000000000000000000, 0x40000000000000000000000000000000000000) :=
(br 74
(k 5 9 0xde1e44886709904312206610c010ae458418530ee3c84c853106124458da0b21c44c86f1cc21)
(k 8 19 0x3105e0ac15c770770421cc158f60c21d44843c82f0c23b86b0c60a618c6f0e6428268690560843a8268f619a1e46f0ee04218c6b2040ec3482a86f2142dc811fc0c64291f06910a3783789e07505c248790423d9061ca0de14c730c20ea428790c706205c688fe10a4248121c4843f89087f154308888df0a61743d8f20b21bc418e11921dc8522415c229150350ba214448ee0ae20c7d05711c10c418fe0ae1fc6f08121c35c238770030ee288830a62041ec7f10e109160c21d43586386b0c2378630ce0421bc0b90604205c7f00d1a206a2345909e4381ac4387f0ec288830ba4481a84907b0842985d1be4592210a1ae1748b0590ee22d0f07711a8d91e06d084214730c710a3788a90f1dc0ee0b8090423d85f8e30210bc7f11b23c09e024cd0423448105b0c205e0ac108fe448879010df1fa1bc1722c99))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_1 : ClosedState 87 238 (0xa404000000000000000000, 0x40000000000000000100000000000000000000) :=
(br 75
(k 6 12 0xb21d44882f8770a63c8730911ac2446d0611221e46c8de1c448c3b8791a61cc8106b0ca14c870450f20cca9)
(k 8 21 0x671223583594612245419c319463a84089911e0ce518488c6388328339463c84c9121461843c8668a347c6e8ee2161dc448790c614c919030672646f06b06b1e44784c86f1dc244711b40490a62f86707e13c378f20d61e8448ca1b41468f8cb1dc3d42b8670ee10c2c932398478770de0de3983b86f044a902f946146248d506f41c2243f08914c3446e93224a14c518c60911d48f09916c1946a8511322e8a922c17c3986d0f222c1cc8c85f2a47d0819461dc5488904f0ae11c2f8770a628c730a918c4591a11e28c1c8810790ce28c74a3e1642043c85913c364338a324440c3690f1bc1bc489524181847d0d606206c818da1c43a8358530d23c83c9060ea16c8908b0fa4683886d23c3742186f2a493067092184298e91b21128488d11e24c454498da1122445b0469d21c4328e61ee1243541f8710441995222c87))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_2 : ClosedState 87 238 (0xa400000000000000000000, 0x4000000000000000015ed00000000000000000) :=
(br 69
(k 7 17 0x1d86903788230c2484d06e18c3a82f0754941bc3f0f90e6174318810ea238124288de244144488863f9060b208243469059174374750a218438c7910a3b88591305f20c42c5d0c128c3c82f90208228c2e87f0f2438fa03119a418330851dc2141b8311f4a9)
(k 8 15 0x7d45c1b44089e0ca1bc7706d1021dc3d8e51d41ac5181885d1fc184a90790ce1bc389963441bc13c5485d1941a8cf06518c0e4590631c48324433c7f8410229fe39c3f9230c65f83a8379210ce1cccb1c40b2319060a21b4548670e60e2184408791525f81c9063b8288690c6184104710491963c8638632a4418fa09e4543e8408710fa3b86328c8506d0912fc628751020e61741043a8a31c6628ca05b3445f85d84b0ba3682c8611d44288e8390ae3c81652506a28c8d8852047706d2263a41c8490b20ae1ec791463881d4491f20e419c608c21922c8710f92040ec5d0dd0fe0eca30ed1463c8fa0710fa1e4369de09a2443ca061da1c8430530aa1c43784d13c1c43c8a345c1ec7520c06a3881a83305e1ec378ee05e2147d11f07213c178431221bc832a487))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_3 : ClosedState 87 238 (0xa400000000000000000000, 0x4000000000000000015e500000000000000000) :=
(br 71
(k 7 18 0x650c60da4387b0aa0da21c3d8ba0da20c318358f62c81647b1b228c610488671461b45f1d41223185d0761461846d1fc364174258319461b47f09e0b2194488531d43087b1a43bc6d8e216a1fc518fa24609a1d45905f1a4810518650ac7090708a0b63d8194a30721a4811dc0921c4630391dc308752141540ca2447f0f63485907b0ca2e81e8d91b41a4610a30fe3e8188911d4184348a308a3b8349190a24088522c0470542588a17ca9)
x88_h1_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_4 : ClosedState 87 238 (0xa400000000000000000000, 0x4000000000000000015e400000000000000000) :=
(br 68
(k 8 21 0xa20aa0f43b0c9114328208b210a2e82792508a17c2c90623a0f23284887e3d8868b60921d4238648e50a22282b89e12c4942f88520c32c2482f0be1ec591cc08e1143887e1944842285310a398238b2378494838f60fc0b65e8e2174428fe10a1ec0d214c2f90615cfd22e4342685d0a24582b86f0be09e7e85d03f0b20c439a3a0cc1bd0d03d82a0c4088fd1fca907f10a1ec11c2f87f0c43944505f22c0f4a905f0f61bc590591161ac3d8820f21bc3087f1522e82085d0d622c751f420e8a8d92060be5487b1dc0ca35c208831ec1443f0d607e1dccb1091161fc490a90ee8888e84909a389020c21742a4d719223e1dc228a9192358358c916417c750451fa8e91e0731161161e8bf3f46790d09a1fa478858771162e81cce50361ee23c590ea3e94617a11e2685e8fe1461e4888cb0f63e82a8e50ee2a43f8ba0a641c3885d1bc87)
x88_h1_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_5 : ClosedState 87 238 (0xa400000000000000000000, 0x4000000000000000015e000000000000000000) :=
(br 70
(k 7 17 0xf621c518691c60fe1a4308a3063194bf086865092488590a23141fc368630b22146907b09e19c519024182c9960f619c398339060c2438e20c51e415c710e51ba1e4690cb2047702f1d219c2085d10e28c304329060ce388791f445c184630ee36c1dcd90f70c63f84187f0ee8191e1060723b81a8831f44783b85f0350660bc7d044a90e511e16e3f8728771cc3c8204e91b2518d707f1464185d88310d0be1fc112a489)
x88_h1_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_6 : ClosedState 87 238 (0xa400000000000000000000, 0x4000000000000000015c000000000000000000) :=
(br 73
(k 7 16 0xec718610f21a4650a30823583386b3140fe1143188d0c25f8751c4424388a30de2c86882f06f1466f8850e211a28ce90f21a222c5d1f413c1644903786e11c338c60923e8428ea4182485f11610e1cc3587d28c13c2a8ba1d41247087d21416c248911461547122418c4686b0ce1941f42c8c21a43888587122640c6d0bd46c1248521e0d23a82d8611464491e20e15c46889071106106088c50bca9)
x88_h1_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_7 : ClosedState 87 238 (0xa140000000000000000000, 0x40000000000000000481000000000000000000) :=
(br 67
(k 6 18 0x8e30c6986906212c818839461463084a8e6096204890891e428c2b88916e3b8898bf2a40f43384d1961e47b03a86711228c131522e8218570493b45491a1aa1ec2e91110228c83)
(k 8 18 0x8d1023385f10a0ca1023886d8da0c6184298570be3a9360d30c214c8512a2345488786528c770511ba1b44d87511a0322f8e603305e084811361ba10c8503a1f21b4408ee358768258951523b8470d21743a83b8a317c0ce408951cc1c49b1bc1ac208770f926c1dc4d8d20ee26c5f0410da12c3485f12a04ca30e63c8828690a916e35c4f242136198339020f417c4da26102234a30690be26c6b09b0d21cc751ec1bc1d47b0d31523983a93606721418cd50a61023987b1dc1143b8691e443c1e8750ca518fa05d10a378770b617c3d83d8851ac2ec1c8f2136828158850de0d43d85d44c1dc399464481f438a2a05d19c27a0a2161144282e8c2254548ee0820f4188490322f86f08d28c830390962342081d1e210a124518831542f82487b1463488783d0f220c698a30fb1a4371a21aa1950b0670ee1a43282189b1d42b8fa03108e2244503a3448581c8270ea19c7d2a4214768471bc7f))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_8 : ClosedState 87 238 (0xa140000000000000000000, 0x40000000000000000480000000000000000000) :=
(br 72
(k 6 12 0x5f0ce1bc3d8338d6041354339250aa1940c43184b1d47f1070ca1a41c47504b0be0fe3a86108e2241926c0fe6a8dd1364684686a8dd03ca304aa320d6199090860ce2343d90628c87)
x88_h1_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_9 : ClosedState 87 238 (0xa100000000000000000000, 0x400000000000000014e13b9000000000000000) :=
(br 71
(k 6 10 0xce0ea3b8950aa3ec1743285517c19c1d4610611c51b0650be24a08a3b86746c6d0630573b43b45d92a24245c4a8da314850308e208a184750951943486e80f0d20f4770851b4a3)
(k 8 21 0x278670c23b44c8530be4685d84304f254850228270a2174670e60cc1e87103307a1c84684515c214388da05308a428950951b4750670e20560cc2990a3081850d1a21b4214570e64c8ee0da1cc2f91b07708244c6985906d48c1440f0e6428908d10860ce2b85b0e608a19c6d2647b02282a8764286907322a3844c8452542f8d609919e1323585708630c850358430ae464850ea4a84a8e63780d2318570951cc1846d0f64684c9111aa1844448d0f63a81cc32899254770750da07815c770e212c1144c8d60961d44c8de12a3990a518638668c61bc0ca184770e61b4378a21740d615c770de1ec4505b0ce06a1946f0570ce3987b0ee4c81ac990ce18c2e85f08a08617c3586715c3792a0ce254248611a41cc3782e8690de4a8399321ec7107306b0de4a8ea0351cc3d83d07719c248550c246811c3790a2543b8610611d44448d28c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_10 : ClosedState 87 238 (0xa100000000000000000000, 0x400000000000000014e13b8000000000000000) :=
(br 60
(k 7 15 0x15c3a8530d624618c2286f2143d85c91106247819c6b0f623c188c206d1ac3d8368751bc990951cc2545b8808710da4c8ee12a1ac378730ee1ec5f08523e1b4214751741dc1bc9502f932398fa11f0b21944c92a0ba1f48508523ca3)
x88_h1_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_11 : ClosedState 87 238 (0xa100000000000000000000, 0x400000000000000014e13a8000000000000000) :=
(br 64
(k 7 19 0x13c850f21dc0ee3c8670ea0761c43b89908a2545b03b10c6f1210ce1243c8d6212246358908de3681343b9da1d48e83a8da3983387708f0ee1b83b8350da918731ec2543a8178471cc11c338d61ec3b8fa0ee23c848d20e619c368750730ee3c9091741dc1322a8338991e41cc6d454848be03923c2687b0da24a214268e64680e42699a194368318771f4394428d61d41d4950cf234a3)
x88_h1_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_12 : ClosedState 87 238 (0xa100000000000000000000, 0x400000000000000014e13a0000000000000000) :=
(br 63
(k 8 20 0x11a1949183288211a1948789a09a1142c8be11a348688aa06e04523ce70d248c750e30d30ca478c20ea334928690c71022a9320fd264848fb1da134308651cc09210c398611541152521443c428551f61cc154991ac132234308e61f62f92308d154348da0ea2fc0e86d21e11c8f8de0aa17c238990851bc334628850e6308e21ce2643a85f0218990666790f2347e91f1f41d44c8650992142146d0390ea3e8610de0451948f86d0ea408428e608a2048d28c334768990ea1f479)
x88_h1_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_13 : ClosedState 87 238 (0xa100000000000000000000, 0x400000000000000014e1380000000000000000) :=
(br 65
(k 8 18 0x6909a1642e86f06a1142344784b246104104258de4281a4e517642c47c75026a420c42488624a358da2060c4248f106f0a63384f25445c3788b8fb08a1bc1c86b19c368aa0ce1c42f84684f0ce1c49090a40c2151b02fa4246c2791e08a17c6d18412c348550851743682a8851ac13c8a8ea17c214951e44941f8670a60ce1c4298ee0ba1d45f0c2085134338de398454790da11a3990221645c2392504f0f6688611150ee1c4928de5188a84724a2341b83f06f3b41e44a8490aa184338a317c7d0468724544282345511e1043488a1c62147d1230821543487309a1f4610e51a21b43b9462161a46f03ea2a10c5192b17c7f)
x88_h1_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_14 : ClosedState 87 238 (0xa100000000000000000000, 0x400000000000000014e1180000000000000000) :=
(br 69
(k 8 19 0x11c478a30650b223417c5d1ec1542e8650b244c0e42e9463b82f8298ee07614c650c628c6105d07a28c3087b1a409a8d88b92b0ee23c23c4d0c2518da0aa214484428690431549507716426851843184368e20d71341c81d899194134950ba11c5f87711f1ae2b81d84308e2fc85043146308de12a20e4283b8ba05e388428430e26a83487705e1c4a305f09e1bc2c91b146309061fe0f44283512a45c1dc390c210c268571150aa1b42c8be1f62fc418850ba378e622e254254fd07a1462a8370c106a1c4398a345428c1c85d1dc3bc828951463f48502720a254518c214623c3d8768451346d1e41742f8df14623c4c9020c207228c7722a4342184d0650f62f81c85f0ba2b8fa06d454268390fa3544543690f10c454550a30fa184e50b219a234368f607611c6f06910228c3e86f1947f)
x88_h1_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_15 : ClosedState 87 238 (0xa040000000000000000000, 0x400000000000000017915ea000000000000000) :=
(br 64
(k 7 13 0xc60e62d8338971f421e4a8498fa23a24c7517c19c5f8491bc4a43782389512e3e89a24a0841a86f12e1242e8931641f4494348e603a1446f12e38819c898190b207e19c7917c2888987917e368691ac12e2885b83f0e2378288750962f8288d60ea3693624a33c0e43c86b12a26cb706f1c477)
(k 8 16 0xb21743482c8e206d0a217c9b0e61362c83489b1bc434188610e21cc1945d24c12a9285d2223cc22e2f8450ba4d84d8951c4971e40791cc329190c23bc5b89325424c6b0298670ba364951962f81442c8610d240c950cb226194970951262f9360d626c498e23a8298631b244c13619c9289644c328631a409e748d91c41a4248710a618c790259d2424368691cc1e43186d06d1bc26c368d211412a1c49b1d4194338ba4b8ee0571aa4b8950330d21443797e1fa228778b712e39826c58a26344308e30921a43888e06224c2482491105608c188931643883386b12e184691d412a1c47322a0d2124398d619c3e43089525c5f02b0ce124688610492362b8718611d419433836867164691dc7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_16 : ClosedState 87 238 (0xa040000000000000000000, 0x400000000000000007915ea000000000000000) :=
(br 84
(k 7 13 0x4b8350ba1643885f0270322540d85d0be4d84a8de1962fc388338570ca17c389361bc7503721e12c378530750d21bc2e82f89514c1a47125c770671cc1dc054388d20fc1dc398de0d22b81c8be114404718d11d47d03507306a3e85f07e1d24d87704b08e1bc3b8e20d61c43b8ba18c81)
x88_h1_15)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_17 : ClosedState 87 238 (0xa040000000000000000000, 0x400000000000000007915aa000000000000000) :=
(br 66
(k 7 17 0x254298670960c612c9704086e14c12c4520a0aa2e8410791f4770771ca3f43186712e2785f82084b1dc5712921e0fc2984b0ca09643c328ee3781243508608224c3e8570d24b8811ac41c1a84307d1447307119244c124690c70b21ac7907112a3a4359024d80d46b0de1dc7d81dc630ae1147d0e626ca90771362a475)
x88_h1_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_18 : ClosedState 87 238 (0xa040000000000000000000, 0x4000000000000000079152a000000000000000) :=
(br 67
(k 7 15 0xce1d52b12b07224c611021448c8d91010e63484a9170a60d44b8fb19410a3486106a124208810950621142e8611021a4510e5062104308811b46b0471b61a4328228f210a188fa1a614c348428b71ac858650fa2c82583a85d0d2839151ba04e3747f87d164328730d50e6368811dc2fc1b4770771f4a9)
x88_h1_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_19 : ClosedState 87 238 (0xa040000000000000000000, 0x40000000000000000791528000000000000000) :=
(br 61
(k 7 17 0xbe134790e21543685d06f19417c268670da1c4690348630c21b42e936062358188611dc35c3189b1c4970310ca0d62f82f1f41947785f0e23a845c268411ac1443687d0ba4d8710ee4081d4710ee1945b0c507e1cc328ef1ae428328189de0620fc3e8d61748707d0be1963b87111319617c1387126c3a84d90a21ca9)
x88_h1_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_20 : ClosedState 87 238 (0xa040000000000000000000, 0x40000000000000000791508000000000000000) :=
(br 65
(k 8 18 0x124750d10623e8288ca2520e41a865062144258da0c611c1c89b1a224c610338420d42544b05512a26c3f1e608a3d90205614c3283f0960d41443a84a8be1b49b0923c84081c83f056619130a20ce3c8e60550ca2486d0c21e4770cb23a12c3084d89e1cc2384d86d1023b8e208125411c3b8960fc124288de0a21e465077136388238d61a20e43c90e2e8124550561ba1c88586f0ce49c470c621a4549b10b24e21c7d0f21c45904a8f23a45881f8470ee3884da2e192144248de08a3e47d2141f42f8e50c21bc1bc4b06a21c344318ee0e21f42c88e1cca9)
x88_h1_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_21 : ClosedState 87 238 (0xa040000000000000000000, 0x40000000000000000711508000000000000000) :=
(br 79
(k 7 16 0x2a85d0da1a42c821c5d0ca1b4254690b23b8358650be3d80fc2492a1744387b1e40de1a44a8be38c314658951dc238fa0650fa18cb10c222e14c3d8a216418c6f8f2418254238fa1ec124831c43449386323212a3c84a8e23a8338870e61ac158771060be1f87983f0e60bc7b0551744a8588e24088b8c309a12a328df0b218a418228fa0b213c4a8e24283c8270e20ee1cc2c90a05f444378fa10a1c48104f22a10c3990621ca9)
x88_h1_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_22 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017e4550a80000000000000) :=
(br 62
(k 6 13 0x19631c6787648c1d4310c71221fc4506706733c7d89716419c658c61ce25d1107f07f16c2449186319c4b88e12e07c1a8da09124c358670fe25c5d)
(k 8 17 0x3742e88b0aa1b41fc2e83189309e3a88a8d219c4b8228f65c82686888b08a24c13c228ae3a8488cd1e443c7f8498ea0511fc631ba2e8489090fe34c278791b43345a85510b174368ce1a41fc858450da3d91e0aa1743c87511d1aa3f81d88f0c62444b88b1b425c5703681a0ac7b08f0ba1b42887924c710dd08a15c3c81c4930ae17c338971d41c4318858ba1a48f04987122c2d43091e2445c8971b43742e4478da3d8ca05f1541e84507f1b625c4988b1c449c228bf0b523c22c711ec0d224c8b0ae0be23c7f0f63683f89708b1b4338691740aa1b41c91e0d24584585b09e1a422c551c43d8970c90e2498ea0ea2446516436c4b818c2c86d12e2f84503192216432926126348ea162244338971e42446a8b512e194228590da19c7b00e86118c1882f8da1642285d1fc6b))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_23 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017e4550a00000000000000) :=
(br 55
(k 7 16 0x1fc8e8458970f21c42443a86d24c5f0b70ce1b44b8fa0e213c458ae0fe1e417c7d1a48582f88b1a213c368f60931c43e88e18e1b4154d102709e1b47506d1ec5307d21e1743a9071070da1d42b87d17c5909307e2443487d0f63283a86909e1641fc3c8913446b)
x88_h1_22)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_24 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017e4550200000000000000) :=
(br 59
(k 7 13 0x5d0d21f43c86107909e16c8583a91619c1c9a207a1743085b0f21f4570610ae1f42d89716409649c3a8ae41c3e8da08a1741142e9a60721c5152561a449c2085f06a1a43e8ef1647f09724646c3e90f2121de1d44f04f0ea3d8691230d22c88485b1bc6b)
x88_h1_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_25 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017c4550200000000000000) :=
(br 77
(k 6 16 0xc48b8530a22d4328710d104e174188fe0e23586f06b0fe42c7b0114550b619c3f9a20c624cc704e3a80f4cd10d0b63a8650ba3b84888f0f60843c8670350ba1e4751b41d4590fb08e0ce3a8878ee1747d)
x88_h1_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_26 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017c4550000000000000000) :=
(br 57
(k 6 13 0x3686308a3d82f84724c194752e43c8868d10ba2523a8590da4d84d8d108a18c7f0710f20be1147f1ac3bc1887785d1643682e9361363c8fa1da1fc25c6d0351f477)
x88_h1_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_27 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017c4540000000000000000) :=
(br 64
(k 7 12 0xe223c3ec2589a0f44b8358770551c41e96a11e16a2c8738e20861bc6b06f1dc7503d92e16c2387707719c1dc358750f6398fa16a25c7a8738451c419c6b0cd1da3e87717436c6b8430e21dc4743b8ea06a1dc4b8fa3287f8e70ca086194710fa12e3d8da04b07a1f4cd0b91d42e8650751b49b)
x88_h1_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_28 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017c4500000000000000000) :=
(br 66
(k 6 11 0x3bc3982f08e1747d03797e0f65c863102328498678932043e86d1ac22a4086d26c09e358e30da0c61e4570fe3b81b84f0860ca45cb902f1dc8b)
x88_h1_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_29 : ClosedState 87 238 (0xa010000000000000000000, 0x400000000000000017c0500000000000000000) :=
(br 74
(k 8 22 0x8489204f0c42e92508e01a478e20610da1a4298650b215c8b22a22a15c2f8b643c7513605b0751b42993622c478f208f1e424c7519c4542d8038da0f211e3685b116328e910d26c2c42682f13623c671dc10c3a8770f23588486d0ce4543b88a86d26c7d0349161f44d85308b15c3c8318791dc2fc0e85319c1dc2784d8ce3590a03a879136278350aa2f85705f04e0d47705f19e338458930ea1363382b8ee1a51505f0691dd070770d60cc1e8590ea13c6d0430da17c7d1cc1643485b0df2141742f8fa2161363185b0b23986b10f0c23a84d85f0d23c86b92b0d60f43a8ee3788e86504f0ce1946b0790ce18c770451cc42c6f0d10471cc9b04323c81)
x88_h1_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_30 : ClosedState 87 238 (0xa010000000000000000000, 0x40000000000000001740500000000000000000) :=
(br 79
(k 7 15 0xde1a417c7b0531cc164308550d23a87f05d19a134769021221843542e8fe0ca1742f8e61b43c8189150c22447510a2049b0971aa1fc114348971d41fc6f0e61e419c811ac17c2a86909e0f22446d88126c658e204b80e0ec4286a43c15c4286d1bc2d50b0d23b84d8530ae19c19c848691dc43c750e20921446885f0ca3c8810750f2184358de4a81cc328aa0d411c2e87710a1d4398651bc1e4239190aa4a8218492121cc489361a47d)
x88_h1_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_31 : ClosedState 87 238 (0xa080000000000000000000, 0x40000000000000001575500000000000000000) :=
(br 66
(k 7 13 0x1f5152224a41598a35c2683e8c51dc2c82a87308221c458750750fe6587d0eb0921b51d0ee02b3143e9463883252b06246c1b43f8551c4114510c91be174114a30c63486b8751e41f4590d71c61e46511f1ee3942c86d0861fc1784518483)
(k 8 16 0xbe1148b0ca0c24381b48b12e628cb08b1fc1cc4587f08b1b421c398c24184387711620c20c7f08b10628c2c96a06946c6d8a32460be246118331461a4b149c7504b85d10e1d417c6d03b1944447f2e4358328970650aa1c4871dc31c1f82e91109a0fc518394ac1c5150ca02683a195272163f47b11b1de12c1a8a30a31745920c790a31e60d42e87119608e1a43292723e0aa6592e0ce1ec1c4a31960711fc518670da25c3ca461961045183549c34c2187912328d2b21c134518638970ea6885198a0ea1742f8d24586388723e2f437c65a4e4541e4b12560a20fe328438f22d42083524e519063e81342e8751dc32c3d8d60ba474650f524e3887d0f32260da1c46945c4443e85d0ce05e1ac7148c1e24542e8f20ee1c47302f184114388da4183a87107a1b43283c8ba1147f024a360ee158228ce24e2e83a8e24382e43d8713043e91609a21e3dc36a464ac2e83f8310723a84908a1041a92728c81))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_32 : ClosedState 87 238 (0xa080000000000000000000, 0x40000000000000001574500000000000000000) :=
(br 72
(k 6 11 0x1543684087911621c3582587517cb911325609228c428b24041ac428fe3e825c439aa3ac368671960ea32c7d10a3882a811a5218c3f8711160a348c5b23a1f465)
x88_h1_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_33 : ClosedState 87 238 (0xa080000000000000000000, 0x40000000000000001570500000000000000000) :=
(br 74
(k 7 17 0x339070b2174348888691dc0923386924412e7e861222092164671221a47d0910ce1dc6d05f1223782f8c30d2164750691b643c398650fa2443a9460fd062398769170725183083a83e1241889e0a21643487315428c6d20c12425c3386f2448508591324216ca32041246f8910630ee3381987528c428f20d614c238770811221543c8be1d471)
x88_h1_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_34 : ClosedState 87 238 (0xa080000000000000000000, 0x40000000000000001550500000000000000000) :=
(br 77
(k 7 16 0x5d1cc3b83901c8512542e8651e41542683700f1ec3c9220f62443f8da1270ce1bc3292220c3c8951c4184718f30b20d418848923072348938951c42444a8490620e43383524e3c8ea0730e90c458a3e45c9583d07225419c8c8470ca1ec911f407a3f9150820d41889509e0ee398550490ba1c45b0791841ec388da12a489022261e41e440a1e2544883d0ea12485)
x88_h1_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_35 : ClosedState 87 238 (0xa080000000000000000000, 0x40000000000000001550400000000000000000) :=
(br 68
(k 8 17 0xba12421c6107f0f4174bd09a0f70fc7389704b9d22c8fa0be1241ac7d8ae0923e8d719417c248eb07e03c7e87d08737c2e8da22e39c288450fa1823284888b0a6388591d40fa0dc2a8be0ba14c6d0ea3b8174750be20634c1585320e2481f84b0be3892a22e22e2447d07d19432c488ea1da3943a8488fa3683b85f254a303f80f08e184768da41c8f87503f87a13c308ca0e21ecbd0a30ba4a90611635c658950d71d20ec298cb0ea378658691ec1243e8ee232184830fe0fe3144889528c8504909104e2545f0911d49b)
x88_h1_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_36 : ClosedState 87 238 (0xa080000000000000000000, 0x40000000000000001550000000000000000000) :=
(br 70
(k 8 19 0xf29182a8730721d43486d17c1aa1345a97210e28cc50ae11422c5906119606c6d057174711070a61cc6a8298ce1a43892a12e0fe4345e9e61d28f838a121643ac2c90a1a61c42c86918c770248851c42c8610851a4488951942442e86585d19c06c1a8951c4244a3095146174691f4174174398671f4134710b23ec6b8338851944243c8591dc4a8a319a408288590590ba3086910a0ba388388a3204830b90b21a408c630751c4134278630ea19c0d8f209a10c2b91716c2e80b8670364880d81f1841e43087109a409360c51242f4308c512a2f8a30490e225c518bd1d489)
x88_h1_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_37 : ClosedState 87 238 (0xa020000000000000000000, 0x400000000000000015d4158000000000000000) :=
(br 72
(k 8 18 0x8d01e0ba124698478c21ec339131f444c918ea0820d44b09288f12c0787d1e448c818790b23281f46309e0fa3b4790b23587388f0f23fc0c6468ca0ce1e47d00f2362347b1b41e46782c9090ce25c6100f24c2d43085d1ac4544b8ea126328e21260d63a87906b0ea3d83c8a20f61e46d1a41f4358710c20e224c3286118c3a8de03b06213c338aa124288790d23fc3945d0671f413c33843194114688791b410c710d10f2134388b20e219c2286518483)
(k 8 18 0x1643687b10625c0690270f6184452d52709322e0f623d2707748c4d04d0f4104108510d21341452307b12e958aa24e24c5d10d246164650930f62c4478b907211e358971b47901cd030b244c918710670f620c08962938938930ce1bc1b48f1e40be9587925c7501d4590e20e4248e60ea0e4358ce08f304348348b60ce388c20ce20c6d08f2563c47907506a0d28fa2a0610d28f92e3e83e8164268ee1f49710611e1f4610ca09a0644787d19c0fa338490c23189186512e1f45b0490b6184318e60e30ee338610b625c3048a897194710410b20828b88d8ca0ba0f4338ae07a20c7301b0c24b8351b40b619cf921a0c43187711512e2c86d1e40a61f4670c20623c82c835106368308e625c6906c8591729391512e1a425c7107b1e623c791d48d))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_38 : ClosedState 87 238 (0xa020000000000000000000, 0x400000000000000015d0158000000000000000) :=
(br 74
(k 8 15 0xba3f437c3e8c20fd49c8485922a1a47306a82b1dc3587d0ca0fa1447525c1840c4208611cc234970750752e46b0731bc3e86916c41c4541b906144468970fa0621442c8d61fe40c7503a8a241c698370731ac7719c2343d47309a0fa2346305f0c24b84b92316c6d0c72520ee16c378468ce289030298ea0e414c8d0921a45f0fd1be23424d110a63682352522206b43c670a64b8f219e44c3c83687924c2b86b0ea3883a8650d21ac4446d05d1bc3c84187519c1d5070751c491)
x88_h1_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_39 : ClosedState 87 238 (0xa020000000000000000000, 0x400000000000000015d0148000000000000000) :=
(br 64
(k 7 14 0x511be45422a8792a3c41541b83d09e2542551511b11e328258ea4883141a86546c4a89121208a728c205934c5c8490cf22a0641385f16c37c8b91b0721c46b1151447304b1224247283da2a1cc6d0254b11da868178cf4ac1341443e8e62541b18a10c3cc8984345c16c3e8490da244610510e61b47525c3341f4248e64241cc3192e1ca25c848c2106104808710ca3686589306546c8887b2448d)
x88_h1_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_40 : ClosedState 87 238 (0xa020000000000000000000, 0x400000000000000015d0108000000000000000) :=
(br 66
(k 8 20 0xa21a4328710d66383897a0ec104288710d208a3341b8720cc2484d13c33c2b84d0491ac1c8b206911a3bc0883924c43c338ae07248c6b09a45c728c608a2f41243885915c1c8208d639477034a3a1c46d0b92464a8255171da3bc104388d64b820c4d1e637c3486311e1c43c86b04f04f18c84867076498c21de20c23c498670d220d2521e1ac2f4878c21242546586b1ea3bc632441d691825922164208510911a4308638771c43c8ea0238e623c358770ea228df22e0c6254488f30dc18c2446b06325c1d47718481)
x88_h1_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_41 : ClosedState 87 238 (0xa020000000000000000000, 0x400000000000000015d0008000000000000000) :=
(br 68
(k 8 19 0x47c628490ed0929388b83d1e40922283d16c0de8f92204f2f47689a08e1cc4186918a2a8398910de204358488e21241bc258391e41247e89116c950ba09223c4881e85916c8a8ca0b61c44787906e11e2a8c205f4ac2081b85f11e244790ed0de0e49507912a2e89585912a358da0fd10232855093a2a3c421895164258205250534442487b1cc4ac4a891096368ea09311e16c7902d8421343c8e60b623c3c8370aa308388790b623c6d2341d4358730963847d84788d1d63486501e096255170951b49705b1224549390908d25c454398971941842186d22a348fa0f21ec3986b0910912f463879106255250c712e3a8358da12485)
x88_h1_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_42 : ClosedState 87 238 (0xa008100000000000000000, 0x400000000000000015f1000000000000000000) :=
(br 66
(k 6 12 0x550c21a43583c8451bc23c4f12c15c3784f1ae1f89088b07e368778d724e2c82c92a09e4142c86d12a35c65)
(k 8 21 0x5c5e83e9190960f4530cb0b6126434550b214416c26831092154228a63981e8730b21342a8f207e41c258ba0ba4641342a87d1cc378268961e45f11f0de0aa1342e89e1ca2c8c205d10e3e8288de1be49843a2e22e1f4438e607624c79194092258208871cc17c2b8650b67e92512508e2988f08f16448c9583f0de1641988b1746d0350ba23c7882c90e4140bc438470be23c4b05d11e8c84790510e328ea17a19617c478fa0fa134651071c64989288f16a368718930be3a8d203d0d40b84905114c4785908f10e1d8438fa0491942c8ba0fa368d60de3884083e8652ec9585f0e62563688705525632c791ae1964442f8931d41d4712342d4228750379da1345906f06a1742686d12c1242f87d1cc32c3e88f2347703f0760e67e88d09e1d63c4828410762f81f8531fa37838a2e07e1942c88d09e3684686543495))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_43 : ClosedState 87 238 (0xa008000000000000000000, 0x400000000000000015f5500000000000000000) :=
(br 66
(k 7 15 0x378dd09e10e3688108a0c61a406c6d06308615c7105d0da19c4d23c1b43486f0ce3e85e89318a1c43e83e88e35c084278490d20f48f1941267785709a18c590ef22e1340741a84d0ca1c4630da1de2c8d611e12c46c188d609e22c368ca164338c20cf17445c9585119c3186d0450f2358918490a21e44d06b164124610510ba1bc318791941bc7111303a0cc249023b83c81a9ce11c2081a841126358658611c4314458ee16475)
(k 8 14 0x1dc2e99a3f424c6d10e1ec1148f0cb1c61dc478358690ba2f815cef24c44c44cb917a0be47a4e0a21042c8358591dc4586905f0d621c6147c7d0710b223c8f8650590ca1c47b0450be1ac1188f2c411e2285f09617411e229170be5aa562261a48f8711f47511b0c50c61b4b90498ca1b43b86903d0aa1c40d48f06e1b4b148c194444398610452e460a3e3e8f20c31620823c8450414ac1f46923c3443e83b12b09a478b211c0ec8b83d8463143e8318d30d24783488e3282dc1f91e39c3e8411ea18a3847692911e1f41747908a3287e8d22f845c338860bc9088888f1d449817875126328e206323c1251b07d32c23c5d01b19c888750751842f8711dc81))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_44 : ClosedState 87 238 (0xa008000000000000000000, 0x400000000000000015f5100000000000000000) :=
(br 70
(k 7 16 0x18c2d83c8c219c1b8308da0c21ec2d8670c64081a84115434812436a2e0a21a44099e1041244d0ea3b8888790f612c0f22583721e1a42a91e1dc591192461cc058691c41cc4083f0ae1d4668409b61dc5f11b2022161ec1a98a35c9282c86923c650751b63dc208478ba08f204888b218419c2e88f1a4388498591e47d019cb90f21a47d04d0ae3146508b1c487)
x88_h1_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_45 : ClosedState 87 238 (0xa008000000000000000000, 0x400000000000000015f1100000000000000000) :=
(br 74
(k 8 22 0x184144408ce0490c23391908d0863e8d917c19c2f8b20fa1845b11609e2044787d1163480c42084916c338408be15419c5110d242154690c21e6268ee18c0c43087711621c6512303388a1952b0631163490a0ba0a64287d10222c114770810fa1645f1bc114114850451dc318308de2461847d1ac23c3390b0d70b28a87e85917c6d03386d11a9581b08d1fe21d170430c68186586d0fa234570d707a19c610f505e2c86b1c411a3085d08d062338550ca0923486685d1c44242e8610e21946d0711f417c8481d1a621c8107d164730b1072184348218e2204378658731647507d0610fa7980b0750ce3789090a21a1bc690cb0a64685903b19479)
x88_h1_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_46 : ClosedState 87 238 (0xa008000000000000000000, 0x400000000000000015f1000000000000000000) :=
(br 68
x88_h1_42
x88_h1_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_47 : ClosedState 87 238 (0xa008000000000000000000, 0x400000000000000015f0000000000000000000) :=
(br 72
(k 8 20 0x1143089303e926358358950960fa2c8de17c0ba15c2f88f09e8d9010962547506f0ea3182c8870590de21c4512617c1d46b03b1f4670670de0a23e88708f16e18c751940d618c49885424268448e50cc5b84987519c2545723236817ce711e30c859192040d41782291e0ae18c4088713418c378a617a1bc5908917c328498d62321bc858da34861812c892461aced1ea24a18c3792a17a2547d1e40921f8e710e164348f60be4441d46d8791f48d04a8b212a3184a8da1bc71)
x88_h1_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_48 : ClosedState 87 238 (0xb000000000000000000000, 0x400000000000000005ffc00000000000000000) :=
(br 69
(k 7 15 0x4943b8228be20c2681141e91f46c790cd0451342181e84d1fc710b20be1e4388ba2361a424812c228fe14c4384f1c42e8551841fc5c88708708733403a361540e42e8871247d02883710e0d48284b071184450f23a8384288ca21a3a84d0ba0be3e91208309a14c098590e22283ec228754742688e17a1742687118c3a4728490ae21c7d0450ae2250924e4280e41ea36124288870ba21481)
(k 8 20 0x1cc288790f65e88a1fa3284d0aa04f2f43b91d1b43f48e82987b0e2228490aa06b0f62287a1342387e8831b4750398770f65e8358830f63a8be0c21e42284d0da0ea3946290e0da398de1fa1dc378ba09e0f2378550ee1cd0d0570611ec3583c8de0f62f8770cb0f6398fa09a23a1bc830be2c84443886f3147a86b0e609a4385516c092154288734941e9090550f61cc4508e0e63e84d0330f68683a87723a13c2b86b1b412c591250ee1ac1d84d1748504387a0c216c1ba4207a10c2f0fb10e1bc5903507e1741148512c0e22586f20c7f))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_49 : ClosedState 87 238 (0xb000000000000000000000, 0x400000000000000005ff400000000000000000) :=
(br 71
(k 7 14 0xfe1343087b0611c43687d1141942e86d03088a3886d85909e4581e8fa2f86484520a0c23481b87d174288958650d22587587d1ce0cc5f1e41141a4338f21dc2f9020f70961f44506909a15c958611e4134308ba08a0aa2d8690ee4090e04d0fe2287e8f24280c21b4450f21c42e85921c3284b0450e28283e85917c89)
x88_h1_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_50 : ClosedState 87 238 (0xb000000000000000000000, 0x400000000000000005fd400000000000000000) :=
(br 73
(k 7 15 0x7d8ca1544382a9050a21cc6d0690d61b42c86506720c7904f0e61b435c791740d24188f04e3081a42289215c298332140d66a8e70ca3a81a44189614c6f9230de1cc3a4611c40c2958f506920c810408be1648b01e88b2f42685502498a368628be1d44143990a1ca1d4114851742050d0571bc89)
x88_h1_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_51 : ClosedState 87 238 (0xb000000000000000000000, 0x400000000000000005f9400000000000000000) :=
(br 74
(k 7 14 0x5f1bc2886b0388de18c338ea0a619c498890de398499130d21c22246f1e40be248350ce0de18c710a609618c348e63b83b8730770d43f4670de0d2334368dd0fc2983986107e1bc31a3a4182287507a17c398791f4494248248d60de09c198c6092174770e60ca494398330924990a0d51067e83b99a10a8e8898fa43841c2990a07e41c7122c32c3084b0288d61a43690e1944ac2991721417c438fa1960d4710710fa458770691e48f)
x88_h1_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_52 : ClosedState 87 238 (0xb000000000000000000000, 0x400000000000000005f9000000000000000000) :=
(br 70
(k 8 19 0x309122e4228448cb0823d85903905e0ec4092909a1e47704516c2241783d0ea1dc0bc308e62f83d91b1aa41c630658732245c8fe24a16c16c338ea0762042985f1dc334339251ea32c6e8f618c3743387b1ce398fa0761343e85f8b20f20f25b83b0ba3b82585917c8b03a8591120d52504f11c1042789a0ea39c1a84d18c06e3284d1840bc228dd0c60d4328fe07214c6587b1f48303b9724041ec7d02f07213c830ba4380da6d8670f60ec4084d1141f47910f0ce2f86d83b09a1748704d2064182290a0d21f4438c24782287d0ee2ec1b8658b706a14c830c609e20c871160be1dc8f0590d222c7925435c4783a86d0ca298611f61723ec5f0952241147a8339ae2244a86120c93)
x88_h1_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_53 : ClosedState 87 238 (0xb000000000000000000000, 0x400000000000000005f8000000000000000000) :=
(br 72
(k 7 16 0x22841d1511e3582c8f60fa1ac3a87b095144328be05f09e16c8f18c1ba2881a8611a43744a89622a0c46320c17c2547286d0dc898631bc0be068430ce3f84742d8511148a84f07a1743783886b1fc8700fa229ca249160c31ec31c758fe05e4845d86320c4391a04687d394450be09620c4687b4541ac478fe22c810650d11ba4186b9120de2246b07f1c493)
x88_h1_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_54 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000017f91d1180000000000000) :=
(br 54
(k 7 14 0x318be9091509e061034248ee2121dc8f03b8be454318ea0921843a8478ee358918e70c609a1ac2e8ee08615c8d0ea3389386105f0d24687524c0ee8a86311e17c498fa0b212449c8485909e2e8468cb0ba1f81245f14c730588d91248b)
(k 8 16 0x1842a80dc5522a34823c298c24543484588f1546504511e0d218c2ea4205d0d2478918a64587488b11e17c551dc20c20c5d0478c21041c8c60921745708b17c2e4208510923b81744688f22c691f417c1dc1dc6149c6b1250ba24624c23d131151a48b1d4124208248550822f88a8a62460ea2352b05f0ea2e8532e40ea2f8770ba12617c3e87e15c610249fa41c3b84687e348e6062124458510fa2260ba24d211d44846b0359722c47308b0c61cc6916c01b2e4830a20ca1444686303491a0563185120c17c418570c61dc7d4842ec268349068a80c86104949c8a90f07a4986591305f14c418410d23981747711e0c24984986120c6b0348490c23986b11e24c7519c18c9382352522c1f45507516c22c478ca11620c2a8d20ea1f4458e61250c64187319c226418751ac59))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_55 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000017f91d0180000000000000) :=
(br 60
(k 7 12 0xa21cc498530d60e624cd317a0530960a2228469863b87303f0ce23c933cc4943c46888d14c658234278be34c3b91e0820ea3487d0e60832f4748be33a3e0be33c8f88f07709222c478a21b43908b106124478cf0da3285f8f510619459)
x88_h1_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_56 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000015f91d0180000000000000) :=
(br 81
(k 7 13 0x2a90f0ba0d23e88d0218391a4830691ba1443444786920c4988d1941742882186120c4987d19c1641943083d2e4750468bd3cc8f8748960fc2c83a8ca3c8688691721943c8591b40a63c923082124348591cc0730fcd12321e40f2858ca21e194398ee23e164570e11a46b)
x88_h1_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_57 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000015f91d0100000000000000) :=
(br 55
(k 6 11 0x3682e8ee1f52710f0ba0ba4982c8fa3987501a96e0b22e8308590d21743f22c1cc369150ea33818420a1640c8983904184537c690b25183b84b031082184498e61a44ac2e9162d89283f0a61d41d4a307519c79)
x88_h1_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_58 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000015f91d0000000000000000) :=
(br 56
(k 8 19 0x11c258691030190920fc6922c0fc11c7304716c474610a61b49305f24a3180fc298b722c8a89e05fa421b4288450a6498ae0c615c3648b04b24c24c591e41242f89319c24c2f8671d41d41643490322c3c8de0c249c3a83aa263843c8d61d21043985507523a2350f2320aa3482346c8be1b4138f20c622c3c8923b83585102888606c3086b49c144791161b48f0410411e4104570a60be44c2f0531141c22f8270921d4770d90921442a8d25180ce958390da144348ee23c3788b0e70e643c931461e465)
x88_h1_57)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_59 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000015f91c0000000000000000) :=
(br 64
(k 7 16 0x1dc17c8f0c60de1dc418158c29383d1150de23c17c7707a1943583708f1d20c23482f926468938963382a89210605e0e43a86b47c7983186b11e4983b8cf1942fc6186516432c1f8de3c83882891e0a23586f047a4e4548e86b24c32c7988f1e45b03a8494646883383f4ac3b83307711409a1dc5f42c4446591a1861142091911a2186910d08e474931cc0ea5f919066114208208d223202c478691940c4398650de1ac7707319e23a49865344a3)
x88_h1_58)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_60 : ClosedState 87 238 (0xa004000000000000000000, 0x400000000000000015f9180000000000000000) :=
(br 66
(k 7 17 0x2121050ca5ca563a43910700a99a0fc5888b4ac610430da2461842586511e588921a624c410459130ca588f11442c88b8610ca0d619c3989308e185210e10da4781b88f1141b41cc418654ac8985118c691130a619c3188b0630ae1b4731131ac3cc931c4144328cf2463c8164830ee39ceb0188651dc3981b86119c4ac358de0de2888f05110c8104991308a5c8288bd08a3c85e86d1a41b41a4930d633c7103b12619428845204a3)
x88_h1_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_61 : ClosedState 87 238 (0xa002100000000000000000, 0x400000000000000017fc400000000000000000) :=
(br 71
(k 6 13 0xae1e46d1271022143e8b21b21e46b0be09a17c848ca10217c3583c8da2d81086510a114610428da184691030b6184368ba08a18471)
(k 8 18 0x7d17a1d46f9070410f21d43500b8591223e80f823a363a96e07a1943a84d0df0722dc3a8da1f63e8920e30d2238d70920fa124230761582a81e8da1ac164488fa1223287e1130d637d250b23041bc2f8df46c45430891444244368550ca1ad0706a24a1b4828911241844890e29812c2a8591ae3985304f12214c259051b411c2b8d207322c1d8531bc12c2985709e1e4268ca0de1cc750912120dc6b0fb0a21a4612141843489110a1fa10c428750d217c4b04d08a14c288550be1f8e70b7164214278ca4183e8911ca0914a42f91d22c2d8610aa0be1bc47c870c23683c86d1161443290a2e81144897a4742a8348530aa4584d0451942e8208da16c474438ea0912f42a87517c710c102f4941f41f46d0fc21c2b0730c21b5110b71243f41f83a8be3883086d17481))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_62 : ClosedState 87 238 (0xa000100000000000000000, 0x400000000000000017fec00000000000000000) :=
(br 72
(k 8 18 0x2487502885d09e1f8591bc16c298550b21742691617c1e42f85d1250ba378851fc10a074bd1ca0fa6385909e3582146f0d617c4b05d0b212c288428a61540f42a85d17c1741e8551ac8307d1051bc4585b11510a414269063681446f0be1f44586d0d616415c7f07f10a1ac4b1844942151d0ba3d41165e8da3882148685f20c3e83883b0fa3787517e1441bc7685f1b42d8288750ba3583e8fe3282d81e84d0a25a8868710fe4283587f1941ec7505f1b46903f8b52f42e85507a134328e508397a3d43884f1b487)
(k 8 18 0x7e1243787123a1fc1d1fa2283f82da3e39c3d05f0f6268268aa0710741e84909a2f42d8ca1ca154328ba010a3641c46c6f0be0fc1fc493040fc71107174298da2462e41c8510a603a0f42688e0b23b8370ae02b20c5b8710921446f02b17414c6d1d40b212c308650d21448302e0ec09c1c84b0ee1d42ba460d21d4288e218a0ca728e91bc2686284917435c2983f1c639c6d21415c3a8790770b20ee39a262043248e87510206e34a4a0761f87f07713414c8e8771743a42485d17c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_63 : ClosedState 87 238 (0xa000100000000000000000, 0x400000000000000017fe400000000000000000) :=
(br 71
(k 8 15 0x2c89123e08149c8b84889e184450488bd1444d03c9de22c5a84d1541e85d09122e252114790388961342e8e70ae458591d40fe2445b8ed49416c4887f1c42683f82a8611222885d17c6503d0ea21c2190909e0fe1c83f0550d217c590871023287a8e52446d03d03d0b63c81e4b52441dc488591540f4328591223681652121222c488c21c61a47f1f4194728910c21c42586d07f0fa1e43b8570b2394488611441c4228530ee1b42c8ea08a13c368771164245d025a460cc3283b09e14c690791ac85)
x88_h1_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_64 : ClosedState 87 238 (0xa000100000000000000000, 0x400000000000000017fc400000000000000000) :=
(br 73
x88_h1_61
x88_h1_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_65 : ClosedState 87 238 (0xa000100000000000000000, 0x400000000000000015fc400000000000000000) :=
(br 81
(k 8 23 0x1ee1643687d08515c0da8e83888513c8b0228931d4348590751743884284f1b40ea214571e42141c84f0ca1a44885914c24c7d0ed1163091e06d11c12c3887923c164869150ac2d43287e1842444f16c11e164488da16a3282c85d1f423c3e8171a43a8be0bf07e0e42882287a0c4ed0b207123c2a84b1b4868368be33c1b47d06d0961645d1ac1143a83f03b1160e422c5d1942c8f60921d43f4450b20b2214279151b442c3d8930621642285509a0da328be0f61d47d1cc0f61ac478fa11e0fa3585b0e63a8478ba08b16c2584f0d61d46508b0d623c1ac478ca369020b61e42786d0b22141f47305917c7703c8694743f5150410d28689106d1dc1cc3a8651222f90607a1941d46d0fa4442e85a90b20a3143e83d0ba4790e20e49c2685d0da164848368860e442c4084d0da1646505d1f41643690a21c7f)
x88_h1_64)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_66 : ClosedState 87 238 (0xa001000000000000000000, 0x400000000000000017fc940120000000000000) :=
(br 50
(k 7 12 0x10c2f88d0c20a61b43c9720ba3e83a9070812fc3687d24c41c8d84907d1747f12511a1841b42888d40c4ac6b88111a2682342b0924982885311a17c6920c24c3e8228510ba204469063382fcd10ed2ec3187d1bc1ca234bf0ef0aa1744684f20c87)
(k 8 22 0x378811162343c82687919c3687b10e0f619c1547f08121d290750da1e4338258fe1ec24c348670f61b43a8570de5f8be03087e8e85f03185f22c4709317e2b85f8cb06e31c1f85f11507622c470ae2dc7f05f05f08e0141c8fe14c6702f85d18c6d817d1b2023a8de3e80f43d8ba0d41743783d2044684088a0f62483d89a11a2883e84d11a2a84b08d05f08e3e87b1840fa1b8929151345902f80e8661643ea2a1242e8d510708a1352504507a1746f18c1741a8450468be268938aa08a1345920e08a154174330824546312516a308fe1e6134468858370c62c8d224611a0d43e84314c26851072338298bd03f0fe3e813c4d07d1fc498b219c7908b0792dc24d0720a31c8a86708d35c6d10b18648c1142e9a20d42683790b1261845921c83))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_67 : ClosedState 87 238 (0xa001000000000000000000, 0x400000000000000017fc940100000000000000) :=
(br 53
(k 7 14 0x4748a81745f0923d82f9270a64748c8ea2424241f9151f41f4570258760742c86d07b16a14c3089e3381743f0961942c8298490ba318de07b2f42d87d0ce3c817c3a88343472831a2a474379020d324c778c721c1741245510f0ba2682485d19446c2e8671f47f)
x88_h1_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_68 : ClosedState 87 238 (0xa001000000000000000000, 0x400000000000000017fc140100000000000000) :=
(br 71
(k 8 16 0xf61d44945a8fe12c0723f8472162d81c84d0ea12c22c7f1544ac2082890616a2587b17c1863a85d0458ea1042e8fe1f412c3d87d17c570470aa14c8583d9161ea2f8b20fa16a2047f2021021d44b0408aa21c591841161fc3d87d1143d43a85708e2f8c608a17c298870f222c0d4e709a16c1e42a8871062586119438c2b91f0fe1c68c8d320202b0a63a8570228ea318fa42c4246119c47c7f84d0ff1d422c590351946903f8550ea2f8631ac40c3586309a1843a9191161f46d)
x88_h1_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_69 : ClosedState 87 238 (0xa001000000000000000000, 0x400000000000000017fc140000000000000000) :=
(br 56
(k 8 21 0x3742f83e85d0c21d48b11520a37822c5508a1343e85d0451163a8470ae4547f11d0de4148a88a8610de2c8d62523641d42e9160c21f43b08a07a1744f2021961ac5905d1b48f0d511516a258278f622a1c82687d0f62281245508a0f43e8de41823d131ba11c1d8530d624240c8307532c8706aa4612c2686108b174494228610de3a83e8da4986d8298610961acc707d0ec3e44f0570721343e8b21b4498ce19641422c8308b23c691051260f68a88a90607217c498610ae368670cb1061842b90e4682e8c709e2346d86d11e3287f86507949436c8f07919c63)
x88_h1_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_70 : ClosedState 87 238 (0xa001000000000000000000, 0x400000000000000017fc100000000000000000) :=
(br 66
(k 7 12 0x1230b908224c6b12b18e0d42c84689e06f19e5c8c64182342c8630da4185c8fe2681acc70b218e24c3b0830de278630930c613c6d1c42e44184d0931b4318711de3281c4c70b208e3682e9190ca0bc238c6134228ef1f40e21644087d1148f)
x88_h1_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_71 : ClosedState 87 238 (0xa001000000000000000000, 0x400000000000000015fc100000000000000000) :=
(br 81
(k 7 15 0x5f09a0be45417c630de0c2338738410ce368fa17a3743783089319c828e20bf474468338fa1bc318711941ec8c8d32160be1bc630f21641d4810590c6388318711b46b07684b114388350452341042487d1948302e8551ba234830570da24c7108d1948711f20e1943a87d08b1b48f0238d608e3e8710c61bc1bc318ca20c4787188d21c85)
x88_h1_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_72 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000017ff9b4000000000000000) :=
(br 50
(k 7 17 0x3884f0a60461a42488501a092298e618414c308aa0e21dc3d83f09e1841b8531b448c1c88b8372462583885310a1244f0ba458308550da2b83b84922e0ec5b0bd0da2f83d83b8ba214388c605348c2585d19c2561ccb917e0ec2a82385f1a47f)
(k 8 18 0x7510a1ec5a85308522c0b63f88b096948918350621042881a85712416e12c299761140d42487b16c590c30ae0cc16c530aa0a2104248e62682890124a0fe888cb07621a1fc6589a3c81243a82f2dc6785d0410e6124298ae3482685882f0f2138cf0ea15c348c601d0a28892317216e0e45909a338ee17211426842c2c86d05e3c83f84f0da2d8cf1291142b86384f134770bf08a03a114750bf09216c5909e1847b08d84920e1747f0861b4278c60451fc868bf0bf15c368471cc36c3d85d0b2458be11614c3485f0f21845d8e304f0ee07e13c2191d1cd210b2085474f90bb02210c458398be06a17c4707e1846d05304517e314730c22b82ec4b07311c218570b21a45b05f1c202c1b48b83b4747b10508e1dc2683f0ae1cc2e8c61ea3843486c8f11ce18c7319c71))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_73 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000017ff994000000000000000) :=
(br 65
(k 7 15 0xbc1b9230da3d42289202b0e65d8e708a1c813c2e8961169182782f0ee3982e88e19c710e309e2080fc278e224a154428ce1ec510228961042a8b20410b21947f06e13c1cc67184144308491ce0b21246309a1145f0bf0820cc1161585f17469)
x88_h1_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_74 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000017ff194000000000000000) :=
(br 71
(k 7 19 0x45033056134114750f60761049581d08a2f83d8ba3f82885d09a1d42f8ce08e1ec5b0174b948c818da0b21d414424a564282685b08215c2f86d46c1dc10c2b8da19c2f85b1c418a5b83f0670f6268570761b4610510b21c42151b2120964642a8c23182d8490da1fc2c82a84f1846508183909a3b87b86136c164490531b62f87b07b0ae40c1c8da3c82d8630a60f21dc2696e0ec4185f0e217469)
x88_h1_73)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_75 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000017ff190000000000000000) :=
(br 62
(k 7 17 0x124dd3041747907511b0aa1245f0c61ec1d43c8e60583c83c91606e3f83c87f1251d0db0b21743186d8f249c2d91e0f223c058c318407c8a82f0ae388114790b7164248610721744547119c1d23b83f8ba17c3086312319c2c4749160ce3887311c0623f8671160320e4730671161cc5509211e308ca05b22c3b84909a1842f86d8c71e43185b8ce23c48c458721c41846d88f174690b1116082125270e619c3042488f18423c338e21a483)
x88_h1_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_76 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000017fd190000000000000000) :=
(br 73
(k 7 15 0x961742d8f210a23c6308787d23c428c207d1642d8718c6184750e610f18c2e8850aa13c1f42c91b10a309060c11fc418d90b613c0f4178e608a154610ea2f87a8dd0be1646d0cd05b0c247823a3a454454570cd17c15c4183f1b4710c508f1f44185f073116388791a443c1648b1da1f4858530d20ae1f46119409a478450248590dc2a86920c3081b86914c23c418ca0e61d4368be0a617c308831c467)
x88_h1_75)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_77 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000017fd180000000000000000) :=
(br 64
(k 8 20 0x4b0f63b830c7711e10c1444d1743e82387b16c19e3b84308e1f44784d18c03a1345b84723c610928c517e3f84309e23c164178c211e258be0c503d0923e8590c20584791d46423c470f50c2258ce05918c1645d0c219c304848be4988c8228fe16c2783b88f19c4984288f09a16c498c23283282687f0c60ec2f91e24a0cc770b50ca498d207218419c5f0f60f619c3f8ca11c6d02d98606c498450fa0ee338e203f1f434c3c8ee0161dc710961a41c4470490e217c4d1cc08a2d43e8ce1861a46d03e84b0c6478470be13c3d8671843990624a1ec2c8850c11940fc2f8c11c48b)
x88_h1_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_78 : ClosedState 87 238 (0xa000400000000000000000, 0x400000000000000015fd180000000000000000) :=
(br 81
(k 7 13 0x10a1b51d22209615c4986d102338e210a184348278591d4388348c61b4408124930ba36c3885f15c8f03a85917c1784091119c3f84711e11e348fa029a2e474c50c10c21a42e91e17e23c7d08f0e2408ca0591141f48f1ce08a134810470810da338411c411e388811a483)
x88_h1_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_79 : ClosedState 87 238 (0xa000040000000000000000, 0x400000000000000017fd702000000000000000) :=
(br 71
(k 8 21 0xeb2463b8f715c114510a60ef06e14c750710ea1c84389a0ec590390821241c4590711442985513c0e4228550fa1648e92b0310921447f0860cc07a2585513c630698ee1c620c2589310e2c8728c613c6104504924c6b0e50b2056424630c23481dd232561442c8692262e84988308214420c610571a4104438771c46b8208ba3682491b0831263485884f106308618611c4650e306509a1443a86b0ba3b83b88a1641d84f0550d21f4630750931346d19c1c424c2396230c198650550ca21d1d12b1141843583889e18c2c8651a48107712604f10e408670ee608bd08710614c3387714479)
(k 8 20 0xef18e3888309a22a134228ae1f2288958e319c3483386914c1f410c2884b08a3883507611c2687186914c6304513c13c348630fa0d2298b20c709204c6306e19c7281b8671641244f1ac104289290f231c188590310921a44f1230e21e46319403621c3e8e20fa2c8248590e2298248d60714ac651b40d65f8830fa1067c91d0ae0fa348c218a0d23281a86d1ac8105a90608e21c3386f0e6358768a61c47507286d20c4ac7d0d2092184338d60d2298588790d21446506d15c5d))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_80 : ClosedState 87 238 (0xa000040000000000000000, 0x400000000000000017fd502000000000000000) :=
(br 69
(k 8 20 0x10e09621c218e2093086388a609224c2981c88e10c650530ca1144d09313c3e4438930e6194510ae09610c2683910615c288b20491f42981c85709a3b8510b21943c8ba09207e12c2ba424243c83b85746c15d0f1840dc124288610ae3b87904988e1444187709e38891913164750298390ba1f83709615c49c2489e34816438a3a0921444984d13c2b8145250a615c278650dc13c1985d11c630258ee24c418510ae1742986503b9922c828843126388238450e212c2b88708746c610651061061343887e0dc2b8c60b2348da03a48c1a8248510c212c1a8410f23b88f89324210c7112306a1043886108624c2b88e03948c8d8610ae30c650fb10635c4d1bc194144590da1f248c368ae09a1b43284505644c630dd0da2e86e8510ca1e48791b0da3083e85306a1042c8650e23491e1091f23881d8510da4782386108606e2786f1941642886513481)
x88_h1_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_81 : ClosedState 87 238 (0xa000040000000000000000, 0x400000000000000017fd500000000000000000) :=
(br 61
(k 5 9 0x7d0ca0622042e4610ea9181d87d1a42682b8f21ae1f459)
x88_h1_80)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_82 : ClosedState 87 238 (0xa000040000000000000000, 0x400000000000000015fd500000000000000000) :=
(br 81
(k 8 19 0xbc228630c21230c4588610451fc408ee0811dc3e8691644ac189230c21042c8228d209a164811ac21c73869194154439050fa47421c3787f0f42c83f887116178d708a21e164288ee25638c218511941a4631c41f433d0f24e31c278f10da0c48a8e60590fe18c178451dc08c1791d1c418c458770b22981c8410b21a41bc710160da408d63a8204388aa07a144570a609a2c81242c85112c630631741646104507a3586505d1a43246b8da256184348fa4781ec6b06b164328710ee21c1dc3e8de0a24783b87d11e1445d1e449c1648b07f1b423c650bf20e134228de144144610bd0fa1fc1148f07f1b4308d224a1843f8ba0270da1144b0621643f87308f1a4750550a21bc2e8ee0ee23c288f21d6314958fb1ec83)
x88_h1_81)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_83 : ClosedState 87 238 (0xa000010000000000000000, 0x400000000000000015ff540000000000000000) :=
(br 69
(k 8 20 0x24a0450763e81d23c4542285e13c0e42184b0d405e0e48f10407b3149291e3d48a89a23a1040e81507a114268de1061f23185d1251843788e08216c0e84d1fc0fc3687d07b0352d42391e1fa1f43d8921745f08c87d1868d8fb1c61de11c2d85f09a918ca19a16e1ec7d03728c3445d0210fa0d44785d146328b20f92e42d49185d4842d44784d1441c88c85f0fe48c6d1c41628f8f51ce19437c2485d1462d8ea0d20d42084d02f0921747d0f61640fa3d8df0921745f0e239828c1d43084916c218fa3f428c650ba1c487)
(k 8 17 0x490fb06a0ac3287507549c1e85a83f09a228fe0d61dc3484d0ca1744383a8a23c81ec6b10e0dc2386307b2121d44f07f10c10c3f84d1946d0550ca1d4194368511e42282a87f1a4671091a63a41b44f0ca2d443c328690fa3d8668310ca218c20c30d23685d09a1f40fa5a8ce1140e42684b0ce184650b10fe19c550269621147517c086124758fe13c0fc2686506e3c8870651b60e4438ce07e07e3e86509a308b207d03c2f84b16a1ee11447061072348650308da10c7c85109a4382286d0d217c6b02f0721346316c1f43a82686118e0ec6b06109a1d46d0a20de1b8858350c22161047706909219c2e8510c23e84d08308348c650610ea1fc590e24383b4b51ca0f21147509a0752321f4ed1e64746523ca3))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_84 : ClosedState 87 238 (0xa000010000000000000000, 0x400000000000000015fd540000000000000000) :=
(br 73
(k 8 18 0x4d16c7c82a87519c368630d20b623c23c1c8c621c1cc6d0631a47d11d0ea23c1342888a1a4710ed16a17e4786916407d0ea398a30a316c2c87930444c1c8791b46785f8871ce288478d23586792310e1444743588f0ce368ca08a1f41f45b09a0c61fc478aa1b4314730a216a154368ce1d443c0d43888f1543688b1945f05b83507e1ac790e210c3f45e8ce0ce248188691b4830510b718e5a83e84709a1ac4190e1d40ac1b4a31943343287519c6102789247c5c81905148c134418351e410c6903708a22c3e8691641442f8791945d)
x88_h1_83)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_85 : ClosedState 87 238 (0xa000800000000000000000, 0x400000000000000015ff550000000000000000) :=
(br 62
(k 7 15 0xff11b0628f8288434ac7382c86307f0ee958c20c21a41582e8be1142c8228c61dc6704504717c5b0f323e0aa2c86511b17c7905f0f20ae8f8da2164ac1886108318c1b4318ce0820be3183b1641443d82b0f23b82f8ea93808a3f86d16a1ed170d506a9381983d0b22a8229271d41442c8610d2329160450be3a83f1230be318318ca0ca1645d05d1a47382687107a19c3685921ca3)
(k 8 15 0x16a30c2f89387f1141e85d05f22c17c17cb51031461142f822962938ea0771748f91709a04521c2885d08716a3d85a81d17c1ec4d4ac21c314248451441147b0ba06a1740d43d85d22c5f49c1ee2781306211412c208518aa1748b0b70fe17c438418aa2c8ea3c82284d0ba0be14621c208b10ba938ea0570a21143d8aa0f42685d07b1163a8f230828cb51e60ea21c2f87b03306a1ecb11e40f25185b0c31fc3084b0388630ee1644b071174b54ac650bd0328388a21ec1ec519061742f962958d20b20f6464438650be0f65c88587711f2d5231e46d))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_86 : ClosedState 87 238 (0xa000200000000000000000, 0x400000000000000015ffd50000000000000000) :=
(br 62
(k 8 20 0x3a8390a20ec228730771fc1b8158918a218c2288e0e92364947709a2b85f8451de1f86f82487b0a60fd270570f68f8711a40dc2b82288e0320f47716c1fa4751f17e2e89383187b45c2285503d0d2328be1c61643a8bf03885d1fc36a3e308388bf0f61d41442b8ee0be268298510ae1ec5b05f0e21fc6907f1621f8938450ea2ea560f30c63f88e87e1cc1743192511c1a42e8be418328610ae1743d86082106a1242e8d51dc1842e87e0c42688985116c1ec6a8d238c8707523e4ac3b41c85d17c0b23188e0b6144134751a21e43485d1dc164218750b69383a85921ca3)
(k 8 14 0x1a85324a1242e8e90bd23a1fca305e915304928fd1be0d231c8f9464180e43489a47c1ec518aa17409a15c3f946368be1230a320d2721e2c82b87b1462e420c5a8ef48c650208b50f29583104123e30d2709a04d0c63f8d203a134238b50692461441043481d0425883149c7708e9820922985d0bf0f23d8a3164041a4e8d96a40c651d4114268590450e60fc2f8da0da0f47f05f0fe2e84192711c1742a8c218c45ca302985107721c1ca3e2ec1442ea421647c8439272460961741d9063f8418b5172368f20611765e9210fe1ce10cb50109620c5271d471))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_87 : ClosedState 87 238 (0xa000000000000000000000, 0x400000000000000015ffd50000000000000000) :=
(br 69
x88_h1_86
(k 7 19 0x1143d81096222e02107a5a8df0c22dc754ac03114c2a84d1bc178470ce07a2283f0390922e8690dd1441b82291f0621b45f0e70d2328fa12b2d4768bd02c86d17c3f8ea0591747d1e412408a5a87f053106938ea12306a104269061c61ec3b8ca164124711e419c38c8584d0ee9583aa3e0cc3883a87749c11c7f1f487))

set_option maxHeartbeats 8000000 in
private theorem x88_h1_88 : ClosedState 87 238 (0xa000000000000000000000, 0x400000000000000015ff550000000000000000) :=
(br 71
x88_h1_85
x88_h1_87)

set_option maxHeartbeats 8000000 in
private theorem x88_h1_89 : ClosedState 87 238 (0xa000000000000000000000, 0x400000000000000015fd550000000000000000) :=
(br 73
(k 8 18 0x47c348c106a3ac368588338530828f83903508a1342a8610da279060e647c368b218a2fc4188f2463288282288f13448c550da1943481344f0aa1941a83f0ce398d60f24ac4ac2882887e1a42497e1140bc1b92b0de1fc4ac4717449c779230922f82e92324e3582f45324a19414c2b06a1a21e45d47c0c40dc790aa16a3683688612411c2f8c24182485d0d20ca3c81a85d1b60c45b0aa0fe2c81e8c61843691e06d23c3483f97e07c7b8288390d2308450ba22616430a3e438458368610f29592723e10e1787d88b11e2c83588f1a4a31f41941f64241bc7f0c222a3d48b2c52b00f8870c228d2b0612fc0d43085d15c28c6d8590c61b48f0d23e8e20479f220c3287923a5a83588322606148c38a3a3e8e707d07f0fa2e5271a475)
x88_h1_88)

set_option maxHeartbeats 8000000 in
private theorem x88_h1 : ClosedState 87 238 (0xa000000000000000000000, 0x40000000000000000000000000000000000000) :=
(br 82
(br 80
x88_h1_0
(br 74
x88_h1_1
(br 76
(k 7 14 0x1041ec408ca0423583182109e3882e8a32745483c83c84b902389960f66882e83687f324808670e62ec18c4e9463e88e8a90e61741842d8a90fe5f8cb09e21e2a4850f509e1947188528c1d4768f61da1d451857152378ee05e10c10c750451ac0c4228fe21213c328590e2498858430fe24481152478388690bb0963985190d1ac8e83985f1d440c6c8ee35c1dc8a87d1ec16c308731bc4784791606b4742e8a31fc89)
(br 75
(k 7 16 0x1261e46b0910f26586882086b0a66486886721c3c821c152a47d0274152a4318e219602b4448d8530ba1c46f0cb0d23d8dd0d11921b43c8fa0c21a41c459274548ee0611b4548368b20da2e8690fa24417c750e24786b88f2144643488d0c61e43984107b10a23c7707705e548278871c481)
(br 78
(k 8 23 0x14c1f8911245185d8a91bc890da18c338930930c50b23782c8650561120d9463c8658ea09a0fc18c548671bc224a32041c45b84705b152448339261d47306b0de0de3382c8f21044983383f0e6194a31f41cc0d43387120414c3c8670e646c7d0a337428c651dc0ba5f84709a2240425183f2363586e8ee089204188770da388338710ea1047d02e8710bc189523f80ec1f87f1224483f8911ac1fc54875122388771212261ac7d1ec0922dc2d91222640c178dd0ea1041c8791dc24c518791123e88e87d0ee5490e0730fe448448a317c1ec0a8670e6388548630e63b91a04d0ca339070de09a1bc4704d0dc3bc871260e219c278650f64684881b8de19c630711d418c3788d0ea3b8438630e23441ed0b08e548388671fc1ec328fa1221bc1c9464181bc1f85722415c378d62522687d88d1523e4771fe17e1e41e46b08219c518fa19e1bc3e90621c85)
x88_h1_6)))))
(br 80
(br 79
(k 8 23 0x46c2e86d1aa0ca2643385d1361363683685d2a47b0d51fc1542e8651c43547286a8991ec3587f1cc1546686d02b04e2f85d20c46c2e9070ca106388991dc18a1644c8fe136548ea1e43944c9020c22646b8418ea1dc2e8450e22041c4408570fe3788985922c114a9083136204388a91e4850991e2102265151ca1fa394308ea1dc428428cb2224187e885192334a908522c7d0908c93141b43f87704b1bc8505f1943e83e8c50be3a9121061b4338450b609e3882a8651a4398138391d41d4908391523b83988b1523e8208831fc4082285b09a204892341341e83c9c614c2383908a2163585d0711dc1c48385d1941e4830770ea41c2e8710450ba1d483826548810790fe448158452348706b0770be3986103e1b49088f8710b23c82a8d70ae1dc2646f0fa1cc850d507e14c2e906059214872543547284d1191363a8650da0ca3e8888670e24688985111a1743787108a4288c90b25491)
(br 78
x88_h1_8
(br 77
(k 8 21 0x9915c478488990ca1b47b0b608a14c4c87b0da3884c8cd0e2244368fe05f05603c7b0e21fc6105f0ce0c22648d0d60c2264348fe0c214c4c8b23981ac3186d0b619c911fa264478489031323f8731d41b40f46a8750e22647f0330c63083888d132398ee0f618c3485d0ea264488f22061fc17c2e8990f239875122378264570390ba2646b063132308728ea1fc0f27b8cf22a8b90a10a0fe338590be1bc1e4468aa1b23a8488d20fe388378530b2398728750862446d0ba04f18c1b83a8851e4388c24181244c86a1322a8e3216122378831150ce1dc7907f1a47d04c82b07e1c51521208a1bc4c8fe06610c69913214810fd0da1d41d48b8f21f416c3f92222a4342c90a4248906d0c20da194308fe0fe3886f0368fe398750ee11e09c790650ea3e8869170fe1d48506d0fa4183787d1be4086b88322417c3742686d11e1fc19244a9)
(br 72
(k 8 17 0x2141d4451ba1e43743c88528c1a41a429871146228791ec254858711de358318a30a60da46c32a3242c3886c92a378255191de0f46e82b9a61748586f21c11e4a86f0aa3743743588f1b411c338fa41810c6f0a620c2d8a30d621c4787d2241bc3d83186b10614c3388f254388dd1a62f8338710ea08530c298451da4184194615c3d83d8fa1062f8632340741121d41903a3d82f90621c08a728850623782291e5481c45188f112419130a60e23483887b146468a922c0631f4929aa21c7683487d1943bc850631da1bc7508d22c5482291d23c7f)
(br 68
(k 8 20 0xaa368810d216c0b2428f608d132348650fa21439c4287d086368fe0431fc298be0da13c2d8850fa3584546d0920fa3f8618432146f0690fa1743585f20a0be2148d87f1bc610650de1ec1b4c918a0aa1f51d02b1d41f45f1150b60ac2f91a2147303591d4948983b0610e61543a92117c215051dc2143bc358ea0b21dc4b07717412c398de1b43e82987d17c7904f0b21b41344ca26174928810e50ba3e9460c944c6d84d04d1bc204378be1f48b0770d91468686f06f0d23f87d8610fe28c8d04b11a18451a0a418468279461fa1347f0fa09a20c610f2438928cb03508a23c811061ca268728aa1742346d07b0ba3a8688398ea3e888883214a9)
(br 84
(k 8 15 0xf21ba4282087d039234308f60510ba0e4850752340e8ee0a61943b82e83908a08a3a8572146f08e90a1ec9282f91a11a3b8e61ba3341d4308ee17c1ec3b8de1f48305f0de0721350d07b3340e43d843234810074451c417c7b0ee1e4114850d909a1c6309060ee2148123c4543088110a0823781f48523e0e42186f20c2148f1fc3f43a8850cd0b22685d0450ba1dc7d1131bc0cc898e31fc10623c4518e4690e0e520e3d87104e3540ae1c84d2141fc7388523c8b)
(br 67
(k 7 15 0x1960d61651b0ba0561d46883909a0861ec570d63982286b0ee15c398c20ae0ae8a82b0ea1ac7c84687112a2290a11a08a7c8770430ea184378b23443887e84d0ba2343d8ae5183b8a31a219a1a42e8ed07b1d4570451f47910b23e1d41d446a2a18e344398560c40c4791030de228889463f8518c508a40c8b84d0a3096308468690a62b88d8a316444c1d8a31fc11a254e508615c8522c10a3983109216c3c8228fe22c8483f87528c81)
x88_h1_14)))))))
(br 78
(br 76
(k 8 16 0x1462044b824c710850c6328670850d23797e0d1102868cb0f619c14c2f92e27c0ce208b10661e43689f1cc27c8b87516e19ca31f40ea1143989f0be3e8658e254825c4f8a31f42fc7116427c2042a47f0f206a3aa4a09f0ca3e87b0f24b85704712e5a84090a35835c658269527486504134405e0750f06d12e3985f0d21945902b1c41e45f84d06332c2f8731f4194368590e2518ee12e324708d1176474194248971ac7984f0d117410c2c946146468850f10aa1ecd90d916a3442089f1fc89)
(br 81
(k 8 20 0xce1bc428dd20a1cc368248f21d412a368dd0a2328254810951cc254750431022548511708e1b47f1ac09e15c35863214254289021fc12c398f21741a4750470ce468398fb27c710590732344a8498ea1e443c1e8730563f8be0d21fe428590c90ca374348fe06a4382c8730fe3681386d1e4408ee0811dc388f60511840870e42883987f09c4982f4ac0e6108c25891b0310e6408798289022c82f86708e3884a8d206d1dc1791d01117c791f40953446487f1440cc2f88246c0e4238b21841443a86f0fa27c711131c6414790d71ec49c389021622048d20c2161bc830d91c4126638b71f406a0d83d0dd07a0882c80a0842fc6525491059095106174c51a21a21ec7d10e10e4886d84b0fe6482f93e10e1dc3589f36489)
(br 72
(k 8 20 0x234144810391e49b01c8810a2338434498ce0fc278b20c62f8254df0b23c86520c22a4d8831023688e9250be15c338fa12a1262c8650fa1363a82f8470951643e89b2042545b8f23784241c87912a1b49b0470ba0d40741fa4a4546f115092418e222a1bc454710cb1d2338d60be35424833a4e22a838370451aa2389383d15417c388ea1942fd250ae2dc7f0810470be3e83e8d61940fe6587d1c44693e04920c2987d07d17c3f86b0d21e2388f60c22043a9190da19c124830ca0921ec6b21c0f64d84d8db07e378690ca06f0fc328590a24184b04922a3588e8650d62d42085d1fc1248704927c89)
(br 68
(k 8 24 0x4712e04b0ae14c871e412412c2c8a60922e8ee0661241f83b0a61642185b1b43284b8d20ee14c65865879056928e60e60a26583f08887a13c530920b21945d17c414328439d610e1d8512263d82f84b8531742384382712e3b8bf0923782089702f8951144085d0a2248d60be454928928ee1e64b86f0d61e21dd1d1c40dc25cd723a1b42886b06b09a174368511e46482d8ca4d82383c9290e614c7987b1dc1241f87b0d62f82f1f410e2583f0872346d8bf24216421c4aa0a1542546b89723a1645f0531ae4749b0e603f2047d2a417c5b92507e1c43d8fe1f23146c8551a23243982e8fd0922f81c86d26c3442388a84f26c399521fc830590fa07e3d83b8e60e65482986922637863837092358628c90aa1cc8304926c3f41b84925c3f90a0fb1241521f824827046054650b22f82f8a92349f)
(br 70
(k 7 17 0x4d16e09a3c84b0ba0e66d86d8d20c625c3d90209349424d1d09315c319150410e61a49703f0ae3d8e216240c268410411c42dc7910218c2043c8e61020dc691dc1848785d10f0f43151d07712e2783490f16415c7517c1265f8770e11b22c49b0b20ee26c691940f61944296208e13c3b8e209b2c4328b20f64090605f10219477106548314771061e45490e0cb1021646e84d1dc3884087120c9f)
(br 63
(k 8 18 0x2382f06d1961242e90726c1245b8ca0ae0923484b0490ae12c6d0370ca2e8811dc1641f4670811241589b0d20a21a465032a4a26c5d17c07a248328510fa338368ba3583691524a10216436a3a1dc06c9b0f90da3e8e21c608a3b86585d26c2f86504713624c2085d20e0e4711d40ea8883b8873cc0743782706e9282b07e0ce1444d8ba24a26c0d86f1c4791131aa1242e84d1020561247d0c50b23883885d1ac3293e10d26c32c6b09b1c47b02289b0de1f41583d1cc2489589f10c1890a0863c41882e8c90d62c45901a885164288e605f164288820b226c3e89207d1645a86d0ee388788d1062324374590a24f87920c2fc328710b217c0dc7702b8ee11c2f8450ea0e4368fa0ca1d4d10cd0e60b21d40586a075064178270921c85b0860f41242e87b0161893610a1943892621c1dc2c8650e24f84f8870da758238310851cc4f8eb20ca9)
x88_h1_21))))))
(br 76
(br 81
(k 8 21 0x48c3345a84511d2046e87187912215c498da38824c4888b1c45909f0570be27c498611d442c2989f1bc338690930390961a4750463687902985f1bc2c8e64a83a8210160da5f8d10f21cc4082c8810e61e410c752546507786d13e3a8731a232c0b22f8451fc1b43a89f0ce408790230e61e4951ac1a627c950f222c2783c82e0571b4228ca1641d4358691bc1cc209023b8499230951dc1146b0771e47386521409f1acb90e20ae17c3789f1941b42288106d09a27c6b1dc7b01a84524411c3d06d2141142f84d164164950590fe3b83788124a1fc3b8ea0f21449f0f10ee27c690ce05e0e43586713e1d4218ca3e84ac2ca4e45c1e88a8592544543d8591d4164084950491d44f81719439c2289f214164428070930be1dc751741d44a85907f21408c5d08512a4f8da0771d417c9f0b23e9120861b43987917e0ea15c6782f1c427c6c87b22442c388450da15c6507b0ce27c6787f1f48d)
(br 84
(k 8 21 0xea3e86a8dd1ac11a19c3c92a1c43e8e60951e46a8650ea1cc6f06d12a0f42e87502f2342351d05f1f43784aa1a3b83a86b0ca1dc2f8710970ee3788d1ec1dc4b87122c1843c8dd21e1ac19c2e8e20c22347b0ee0c61341a8771f44591e0ea234378468970de3e86b2440651cc1a4751164a88f24c1243987b1161fa358750c91dc1cc9321406a1a47d0751aa3887e8d606a1d4428ee1aa3242189323c2fc2e8751bc7f0970ee0fe17c499ea2147e88f2040b2244d50771b43e86a8590ca0bc1387d1d4124850fd0ba11c2590d07509c9526c04286a1343a8390823541726c0180903a1363e83e8e210a2344d8071dc9f)
(br 70
(k 8 18 0x25cb91643c84584b863484710ca1f41e4950428974347707512a11522c430ee3685c89507912a3b83b86d122328710fa16c31c4a88b18c32c9715c04d434770f63380d42b8610430be2a8278ea1a4952421141dc6b85f1b42e46b8430ea328338751f47303c92a0c42550d0951d4818db067122354590951b49b02792a1c43b87d10504f05c9b0730f21d43e8651362a82184d0ae22c3387742c4343084305e05c0a8951a49f05b0f21dc0bc228b21044748890f1f4268fe06d1dc15c9724209613c6b8bb1cc1dc7b0972424f82f0410ba27c7f2240fe15c278ee0f24a80b89b0863684a86d18c8f)
(br 68
(k 8 18 0x7e90d2561ac26c3582484b0b20f47306b4843f48b25405b1cc458693f4768768571ea2a8971d40ee8b8750389161dc4d92a8e82b8950d64344582a8750d27e8970930f61ad1d11d0d63b90a1160ca4985f0d626c4b8ba05f1243a85b0d214c057254fd09e3984746b92715c718071dc2548b0d60754742b84f26c4b8da053126269170ca0f44343b90a11645416c7310a164951050e23a85d0e31b44d8de06d49c8d85b0c225c4591e0fd2141e8491211cc368971f42565a85d0fa2ec4543b90a3f8368850b91a23a88b12e0330d6368971f49f)
x88_h1_30))))
(br 79
(br 84
(k 8 20 0x970ee21c1ec2086509a1dc298590be3689184d0ee17c7508702e9161dc4398a32c1cc7f1c43f42e8870ca1fc3f47122222c7d01b0da1841787104e1d41d4368711fc3e9360ca0fa1c49711621c3a89b1e43f41240e85f1b437c7d0350f6454828f21be18c268ea0aa1e43a8e20e63b86a83f8e22c83643909a1c4898388963448720c4648288717a1341062586f05f174138ca1b43a82f8cb1f41f49b2241ec1f8670ba1c4729022221aa1f47107f1ec2244da0e4883a8730330ea6383a88a1923c83c83722c3d48110e4288383087d4442e8919aa2148d)
x88_h1_36)
(br 77
(br 84
(k 8 19 0x174328591ec3986f12611e1dc6d08f09a24c17c4b85d0de1ecc51e41a4958c70654541b4771ca3547f0510da09a3c8348aa0be2c80d8c24186d83509a1843b8971c41bc728c70e50ca3b9150138ca1542283525c810650be0ca1bc399061341347f07b1e44083386d09a1749304d0da174591130b217c970610a60bc711d417c4191f12609a5e91207e11c2b85d11e19c0dc378651021b47706b1d41143c86d25c7d06d0fa4445e809ce502e8383f8590e26a9220ce1be18c7505f0ce1d4790730c2388798671dc1d4348fa09a37c3c86305e09c8305f0ea44872871244950498c70e62482b8670161643987f1d485)
(br 63
(k 8 18 0x490a22260dc1c84d15c1245d0510b21242e8de1a440c8983683396a9587d1d41f48a8958ea3882d52702f9230ee23cb51341e82c87711e2a82f90f0ee2e89586f1b40e43d85d1941ec338ea1f47905505549c1c50703797a3a81e4550ca1c43598e24e1043c85d05d07a1346b0ca2c9220cd0da194370ea03d23c658ee07a174368650aa1d4488c21c4379020a218e1f4711021e61d46107746c204910b21248505d0810da2588b8e71e49589582f0820cc8309221489)
x88_h1_41))
(br 75
(br 84
(k 8 18 0x3585f0ca24c398da22c21c7e8dd0da1ec24c2f82f0f6628cb1c432c750338d616419c5f0e23c88b8610451d42f8fa0470d63a87911321c9502545f08a3e86b02e8be114958e20f615c308da0d60dc3e8611e48f07922e3cc8782e8691f412c328692541b43e8630d23989587d0c22c83092b1c417c3887b1d47707d1960ce1ec7706123c810958872f48686d0ea23c3e8592240ea10c3c92a0f62043091e0ce1ec590eb2063b84a9120ea164448671f44984a90e468388dd0f621c3e86f22a0de2240747117c3188d08f20491)
x88_h1_47)
(br 84
x88_h1_53
(br 74
(br 68
(k 8 19 0x109124730610e63485d04916c14c2485d17c4882485d09121c2b8930b61d2398ca0e6244498ea03f09632c830831be498f21060b22451104709e15d250ba17c0fc2e92605f20c49859122298da24a41c2985d0e92f44986d21a3580be1f9fa2441843aa2207e13d2508709a16c368a61be3c8328ba3781b4468610a613c3990e08a424309261ac1946f1c412c308cb0e622a2983c8921740be4691d0ba1b4378e23b82584f0ae07e15c3285909e9284903b03a1b4248d614c124770e60b23c42587324c244332140fc5b8210ca0912dc1fa4a07e2e81f883a460ac850450ea11c1650d0da2f4488a610a37c78891212364368e245824d1d1da1ac3b8831b20ee88839911344a3)
(br 72
(k 8 22 0x5f23c23c17c8b0b615c7d1251964446305311e17c750832323447902e84f0aa124479061d4298678f215c2d86319407e0dc4788b20c23c790c61d46905f00d20c458da24231c2b8e51de428268690650da1a48b0c623c2b8d90570c623c7528c28c5b90b0ea3380e86308e1f46a82f8da10a1b43e8ae03a424670670c623c591ac084258590751e43183ea164641642e8a322c18c651bc12c1c86906922c378378d51d4318670751ac17ca31c41a43a8808e21ac43c1886b0ea3783587519c1448104b16c1b46502b86114c2a86f0e22c8388d522c87)
(br 67
(k 8 18 0x348771030ac174930390d6388124691060a20d6258831852702e88f0641c849892164174478d21c45c8da0830d28a9170349e245d0710908a6a8388da0d6174931cc1241c8310821442c83a86d0e6348b606949c13435871082145210750921442a8960d2154388e60a2328590530b21d43291d0d62d83087517440c1383523411a8a82e926368ce1131265b81d90737c1242c8691b21dc818e22262e8165231d644c2e87114c8b0898320e4248b90b91b422c8982188b1c4308a21647585c8390b21b52308b22e4ac398651a4850850850d63fc21a2a2422885b05119c81)
x88_h1_60)))
(br 68
(br 70
(k 8 20 0x3b85d11e13c2583d8b605b1dc1e48f15416c2b85d8aa174728fe0b614c164570aa174870f323a23c5f1250b60aa2488e8be0a217c531cc1a61747f04509e1648f10e07f204288530aa398c20c110e308298e63282d83d0aa13c36c2e8c21cc2f8d207a12c2282c83f1e432c4790e0410f21748f13c2b86088f0490ec0d8231dc2985b0be06a1245f8e63680a63988f0c216c2f87b13c0f85d9250be368278430be1cc3da3a24a1242b90e16a8a8e21963bc3885f0ee23c23c3d8871544946588f08a3bc2f8da3a8124530ca17c21c21cb71960923885f1b4134228fe1542787b0370be13c3f8592363090609391e2483086d0ea20c3ca360c21cc3c85611e838328690da1e45305b0c22e80fc2b8da4547124c15c2f83a85f05f2c45a8c51cc3d91d10e10e3f8439060be1d43691e08a13c2c851364a3)
x88_h1_65)
(br 72
x88_h1_71
(br 70
(br 67
(k 8 21 0x7b082144248b60bc1042483515c2a82885509e348074770760d46d84123c2144583aa520721d42b8ee23c2149588a10a3f8b207515c2a85b05910a3487f0510d22147311c2d44292707715c2f47314c48c1548f0ce1641646913410a4542484f1640b2458731a4338738da08a08a8b8ae388164ed07f0ea15d230720b614d010ed0ae3b83b0ed0821444b09a0621b4db1210ae3883386d23c650650bd24a13c478e20e222c4d1da3083f88b09a1845d0e3092164338610db11e3c85505534c1e47c8d20f222c711f40da15c712161943e94623648411c258ed09e144228531cc124218e30b2308638f91ca0863690b0b21746705915440c2486d0491842c94617a4542c85d1a483)
x88_h1_78)
(br 66
x88_h1_82
(br 64
x88_h1_84
x88_h1_89))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs hc1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0xa000000000000000000000 := by
    rw [show (0xa000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 85)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc1))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000000000000000000000000000 := by
    rw [show (0x40000000000000000000000000000000000000 : Nat) = (Nat.shiftLeft 1 150) by decide]
    exact single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))
  exact x88_h1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1.result
