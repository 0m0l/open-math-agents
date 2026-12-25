import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H3` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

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
private theorem x89_h3_0 : ClosedState 88 238 (0x10180200000000000000000, 0x2000000000000000ec00000000000000000000) :=
(br 66
(k 5 10 0x204829ea2646690f03909a1842b90e1541b4408e60961cc7d)
(k 8 21 0x3d09a3585e83516a0f4790e60350921641f8971323c87315425c0fc4b8f214c3186b01d8f2264550790c64d8ba1123381151705a12e268358891261cc218aa10626c448970aa1e45d1a40f42688384b1362e82e8931546103f0e91320b43711107e14c470c722e0d41f85315c7383489b0e615c5d05d19c4b8da09b12e12e2f8ba19625c4c8aa11432c4c8971b46f03c88a074168bd06a0d62e83585f18437c2386113448c3c89903640c268530c22a88a8470ce0fc2a8971b441c931c41141e84d08f20e14c398aa1b433c168ba09b41c4785907e444368cb1c411c15c3585b11e2e8ce4089391f029a3e102238da0711328f845154168fe0fe20e0b41d86d08a2248a88111c1b829a0a18e1741f8ae20a206238370ae26c550cb1021744d8ce3e82986912e41c0d42ea2e1fc11c810930b60ec2f8ce3d83f86b17a47c12c4088a1322a84d0f11f487))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_1 : ClosedState 88 238 (0x10180000000000000000000, 0x2000000000000000ec00bf5000000000000000) :=
(br 59
(k 7 13 0x3c4908e505d86210c4d8b60650e24b8951362a82545f0d226c0c4930aa3381149713612e4984c8932546106b87125c25c950aa24c2f84c8930c210c691363684984d8da1142a89933406a348188ea1c4308950bd2460e24d8da08a2543a90d0da2b81152106d1844b8ca3f806c6d0971323284b8651a42dc3486d0ba19c5509925473)
(k 8 16 0x6a89503d0aa25c7104912a0fc5f0ba19c2f42a895184348348650651ca46c5b0970ca3986b81b869254238971b403a25c1c87124c6107324216c17c6108e4c82544b86e126238620da4d80e44d926072158470931362e8860d21263685d0951941a49b06d0ca4c84985f0ba2646119c7b06702d15447c6d03589547c8983d1841268f88f85e3284251f1c40b4414499ca19c6903892a1541e8668951b4990eb0530e2848690ce2386684b0b21c41ac6908201a124550da0950aa1c4470a62646711408a308498aa1b4388650ce39c9b1fc1fc25c208f617c2280ac3284d1ec2f83f9261c51b03f85947c2e89b17e1c4228ce37825c6d0971e20c46709716c2e41b8690be308368610ce3985d8b512e12e338611363d83989922248c6d87106608e2e41b8690e6195011fc0ce1647f1bc75))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_2 : ClosedState 88 238 (0x10180000000000000000000, 0x2000000000000000ec00bf1000000000000000) :=
(br 62
(k 6 12 0x7c83887507e3f85f03b0be1449307b26424c570b50c23f42a8ee26c1c41c49902f1fc318610ae20e33c770be2221c4931368485990d0d241c8183990f2641ac4c8fe0761b4398ee26c67)
x89_h3_1)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_3 : ClosedState 88 238 (0x10180000000000000000000, 0x2000000000000000ec00bf0000000000000000) :=
(br 60
(k 8 20 0x25c610ba1320dc6502185d24c1d8610971c42c8c616e07c218c70d11324b8d60e51c63e49312e12e318ae0ba1ca4c87b17c2641b85f06b1f467099072076228710d60da7d8fe0be1ec318dd0470d60f47f07b08618c9707b0ca1ac339263484984b87b1268f82c85f1b44944c8671f418c108591746f03d8631a42f8550ba1bc1348392e2e411c7f1d443c2e84c85f0ce938631150ca3e83e86f0ce0c83b07d19a3688885d0de3a93616e17c2e817c389321846892e23e1749302f0ea17c2e936136174328931a41ec4c85f0fa378e61261cc25c698662fc8e8499361a41fc1083f07625c4c8d612e2c8ee2061943a87b1ae1ae1d49b07e15419c4c8fe0ca0ec2f89b1a45b)
x89_h3_2)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_4 : ClosedState 88 238 (0x10180000000000000000000, 0x2000000000000000ec00be0000000000000000) :=
(br 64
(k 8 19 0xfe2a83709607f034651091ca368690f20ca1c410c6d0fe25c5707f0f21046b09517c0d212c2a88e2fc0d2238da17c0dc5d19c06e3c85b07f12a278298691b44b83111710c338f612a12a8382f02d154368598410460bc1d8530d62e82686d17c7307307334c3587b1090aa1c4671f41e41e5111d232c6f0698551b42dc1b8e61e49b03783b1363c83789b0aa2d8358531363689386d0aa1e4670b71e60fc4a826a0e0f20f4671cc494338fe07610c2d85925c7502186f49c6990f0491ec77)
x89_h3_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_5 : ClosedState 88 238 (0x10180000000000000000000, 0x2000000000000000ec00bc0000000000000000) :=
(br 65
(k 8 15 0x2c8711021a44d81ac5d1021dc348750e24b826c710d22540f4751fc0ea43c2e82d19a8d8e50970f4269091841d42f8610bd1022550903f3940fc3d86246c1dccd01f81a0d4158530923f81b87708e1bc4307f26c6d12503d09a13c4a8a609a2544904d21e1a44a87e22e3443582b8971d45d03b8da0b41e84d1c40d613c5d0ea0b46683d1ca4c86d9363987d8470754444442485d18c11c1a8c24241f83085d0da928878972321a42f8372643543a8990d23f81fce10e62e4711070ba1d49b1e41cc1e86d08613c3085a83d0da1842ba120660c61847f0991ac1f8691e47d)
x89_h3_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_6 : ClosedState 88 238 (0x10180000000000000000000, 0x2000000000000000ec003c0000000000000000) :=
(br 71
(k 7 16 0x5e81346f80d0ca1d4732d4668c70b60710951947304a8e6136388630ca1dc408aa3350904d05a0f424c9083b0b61263589b132126198498e62a85d0990e6334358ca1be0dc1cc6f1d47904a8650ea134b504a8930a639877424174348348ea3c8c212a0961644d8991c412a3986b19a3285d0510de06c1d84f18418c4d8711a4254218611dc0e62e8691d42ec5a8710b21bc810810ba47c3a8691e467)
x89_h3_5)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_7 : ClosedState 88 238 (0x18100000000000000000000, 0x20000000000000006ea83aa000000000000000) :=
(br 70
(k 7 15 0x19c2b84b0b612a3185909519424a0fc6d12a0742642f89e11e1d8e60a60ec4341b2321cc3184b07315c770210aa0ec2f813c4307616c3185f23c17c2b88f1dc811150be1dc3083f1f410c338570c61cc2f86984b0c63b93a0279b61dc318208da2990323220418c2d92a0820dc5f87745c14c4a87326413c8093a1646f)
(k 8 19 0x990e308a16418c4a93204b0c64c8e60c642818c510be2e91323c4948691310a08f4946309511e2e83586121a4c8ee0da21a15c4c90a08a10a2791523c09e3685524223c0e86912a11e4c8e61942d818c8f164750288694648985f8570ca3a84a86716e15c730478590ca3a89286911e2e84a8c63b93a0961ac2d8731321dc0640ec328c2124398358359a21cc9908a1862b82987712a4e90a3783989291e0a6414990da0c60ec3b8590da2f8f22461e417c9d1ae2543a8348950ea4c84c8ca0de0ae4e895132398228570a238c174950d20e64e875075264770951321cc3b8ce3e81d84707e20e0b42e8861960ec3584713a3685b82b89a2545f0c904b1042e92312712a2f91e03206b33c052260c64643285710433c4a85d17c06c25863274770570ce4942f8338ee3e84e88c84d0d6164208ea2321a41b8570822f82f92a0be328451131c6124771bc81))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_8 : ClosedState 88 238 (0x18100000000000000000000, 0x20000000000000006ea83a8000000000000000) :=
(br 61
(k 6 13 0x868d10e64a41d8668c61e4206318308da0c63a8338b20e21bc772641dc8f0632341dc368fa06e19c1d90b049076928690de196278908491dc3448b91e40815c810d642c23c7707d1b49d)
x89_h3_7)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_9 : ClosedState 88 238 (0x18100000000000000000000, 0x20000000000000006ea83a0000000000000000) :=
(br 63
(k 7 17 0x2b86949415c168690371542286d0be1948111d08a3787585f0ee11e329130d23a81f83b0ae35c34cf10850961cd251c21f62a88685518418c899031bc8d02d84b0c6468bf07e0726881f8d224216c3187311e2b85f8750da3793224e1024286d0631d47b08d0b611e1442b86f14c15c4686f0ee3182f86d1cc1946b0318810841e8750d63d93a07b20a1bc9d11e17c4c8f20ae0ee4c83289d1bc19475071132348818c70861cc318772347d)
x89_h3_8)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_10 : ClosedState 88 238 (0x18100000000000000000000, 0x20000000000000006ea8320000000000000000) :=
(br 67
(k 7 22 0x24a1a46484087120e1942046308a0e610c7504717e3480a0aa1cc2d8820ea43442a260710ea3991b10a13c2485b144114358618850f2254752263783b83585b1141dc7918409e4083b08a18c671070d244c2986b0ea1dc5f93a05e124338570d63ac2544b0f116c38c3887610c1e4530450f2318b208a19c3a8770ca44c7d0358774349906884f11e158791ec0f65f91308e05a4e8758ea3f82182a89d144114e305b0aa2743099e1ec8d)
x89_h3_9)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_11 : ClosedState 88 238 (0x18100000000000000000000, 0x20000000000000006ea8300000000000000000) :=
(br 65
(k 8 21 0x3f0510f61bc258228c216c338c61cc1442e8210e20e64284b0c22783186f05b1d48c87325412a3984f0ce0e6308850ec1d413d1b18614c3486105d1cc338ee05d1f23984f0ce09a2545f19a1bc811190ea1ec2584503da26348258ee096408da0521840944a8854944551909612a3182e89509e378318811ec38c7284921c8d0b509e1743382e8e609a1c4490c20d23683685d0f441c3792a0c213c3691a2c8255192162161444690e04521c358c249c3793a09635c0fc4e8be3c81d44a8ee104378531030960f4478632347f03f0e30ba398428751ec3f83887b2347d)
x89_h3_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_12 : ClosedState 88 238 (0x18100000000000000000000, 0x20000000000000004ea8300000000000000000) :=
(br 85
(k 7 17 0x23218c3b83790f0470820ec298ee0d6328218e60f23d90a06f0c63a84708a1742f8770670ee3d90208a1943a87b0ee08a1744a90a3e84281f87b2747f10f22e1d412c3f90a1943d91e0e112a1f84b18a1a241c4a8810ee1a4308e61643f84a8851f48307f0ee314708708a608112a61a320f63e91a0f21141c4771a208e1dc9d1020924187c8430f64690e0de0ea3e83a8f61e4254770fe12a3b48507f0e64682544323c99)
x89_h3_11)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_13 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6e09c8000000000000000) :=
(br 83
(k 6 11 0x8307d12a2341e8490aa1b4c70670e22043d88307d26431c0f92a398348731020da1d4990f60ce3e80a49920c790690f21f419cfd0950fa1dc41a0e0a619c7102f2161a47b02e9060e21a4553548b)
(k 8 19 0x2644688302b84f13217c930de0be1ac7d1061dc6d04188d0e212a1f89931c2644189312a2f8254d51323b8408830ba2646f1cc09e468130b20be408408d61dc2343b8da12a3783090319a2ec1342e83d0c23986f0da4186986910220c468cd0da3e8848531c237c2283b8c21bc9308d0ee1cc418198da4c8ce0bf1cc3f46989319c3b824cdf1aa174338fa0ea19c3b9322345b05d03f0ca14c930730d64c8358be0d60de4c834926338770339960ea4c85f0ee418418670ee3e8f20c71c44186c8830c21545f0ae0aa072134498e220c20c9903909a24c5d19c1242e8fd2363786d11519a0d4228550da3b81f8531061b479033a0e468368790ee2345b0b20ba0ba7e90205f3547e8570ee37c18417446a42338fa4581dc2786f22c0863688b0e67080f4248ce2f84c88b1e47b))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_14 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6e09c0000000000000000) :=
(br 63
(k 6 13 0x3e8f722e1dc1c42486d22c1c4830cb07e4087a86512620c3b8cb19c19c8d05f08e234418450471f42343e8ae19c1f43c86d1dc404218791d49907911a3dc3a8f623e1143687d0650ea1b4399022344181f86f264a7)
x89_h3_13)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_15 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6e0980000000000000000) :=
(br 66
(k 8 17 0x278e20ba2044c8ce1b41943684d1f611c7b06389e4942a8471ac1ac0085506722c570278410bc114610d63540e43593204212c4c8ae3b81b8190821542589906d114464571bc4848186b0da13c730531321bc3d8650e60f631c1b8d61dc0dc3986f132338f21d61cc358668c91bc1d8fa0671322786f0611323b87b0811cc7504704106e338278ee09e1dc5d0de08d1767286b086368378fa4181dc12c8b0e627836a0a25210c550d71bc1bc279060d60f43392a0ea0f21bc338550a49904f0431544186608d0dc9184b1721063e8550d4a70cd0e62e4918218733ec20c388770e6708328771f40961a80f8aa1bc1b44c89e20c19c6b29c7f)
x89_h3_14)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_16 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6e0180000000000000000) :=
(br 71
(k 6 12 0x19c8d8628650ea0d43d85f1e40ea7388d22e1ec328fe08e39c11c5520e4141ec3785909e2b82c8ce1dc8b04a8ce3ec3c83b08a13c3b86c8cd06a458228a24281543a88d0ca3f84080f2140526c8cd22ca7)
x89_h3_15)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_17 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6e0080000000000000000) :=
(br 68
(k 7 14 0x11a37c2689205d2ec639151b4092394df1aa0924c87b1fc07e0d41f47f37c2e85305f1063d8f20c911a2647f0f21ac1ac2e89317c3b8aa07e14c1e47b16c324418e509313217c550da4583c86b0e61dc4581cd111fc3b4458e51bc1bc8321422c5d91e09234c0e6638d32141ec4780b22ca7)
x89_h3_16)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_18 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6e0000000000000000000) :=
(br 67
(k 7 18 0x878612121548d88f8690a60a61e8190aa1241a43ea0e1ec8b08b0930ca1d47319c32c388730920e6338348751ec2d8771e40fc248710ca1963381e8f71ec0f61482f03e124a71fc43c6691d0de2fc7f87d03a8f2114a70451fc8502290a1cc0dc248ce16c2147f2340ee3c91e0248ce6383d88f1e4830249090f23f82487916c89)
x89_h3_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_19 : ClosedState 88 238 (0x12100000000000000000000, 0x2000000000000000c6a0000000000000000000) :=
(br 78
(k 8 18 0xbf0ae1943386902e88d1c4369160ba2346b03f0be19c328fa0714542785f20c1f4254fd1063782f83797e154328e606924c3e8731063c8238570ce20c0fa598431ac7d88c8fb0a60fc0c8550963790503c97e3990a07311a8c8dd0961540e64a88d1062f89085b0ca3e86920a3a83e8298832148386711f08a19c8b11a3b86783f0ce1063c8471190e61f46f04a9be1bc2d8be0be184348ee3d83387d0de344468650ee0e61f48505f0d21cc7b1fc11c2d88509643c19c590ca0f2398778ee1a61cc8d04911a1cc338851fc87)
x89_h3_18)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_20 : ClosedState 88 238 (0x10b00000000000000000000, 0x2000000000000000e480000000000000000000) :=
(br 71
(k 6 15 0x19c0f81d1c41bc690671e41a4328f91d43f88d08d21a25c8108122c0f42284d0ea1a4469062121a43c8cd2243341e84d11a42816d090aa1e487)
(k 8 21 0x1443686902f0ce0847702a80501e3087109a1a43290e06714c21c3d0d61a4790550d21fa0f43490e3a83c8670da1c40da0e81f10e349160730ee1a50f07e13c2f84599e448378410aa1ac3a86b84b0be368458870ea7f83a9124684586f10d234878458da4281f8469031ac1bc6920c03b0ea7e9be33c4741081f1063688d08d1bc81021cb3102688692461b4468929123f810e6ba0a46c1543d03d1ac1d210c5507a112369020ce20c078630de21c458d211a2247f02f07a498fa10a264464129030d62052306d0b617c4688211a2646f03f1021ac259060d612c43a1e1fa4146903d0ce46c4585f1f41bc348fb03e3f88183d07e1ac3488116e04a1f41a8651020f8d724c7b0690ee0690c60783483e3986f0e205d07c1782b0421941a46d1e4464398830d23a8159022023f80ac1e42083e18c730790dc258691ec1e48507f22497))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_21 : ClosedState 88 238 (0x10900000000000000000000, 0x2000000000000000e688b08000000000000000) :=
(br 65
(k 6 12 0x1f4348b50f607b1a43e8f21aa2641f44686919c5b0690691e41a4670de16a1e47d11a3082e9290bd2cc2884f0de1d42188c83b1023e8e60791ec1ec668d21dc468da08d12c378410e61ae0f47d0751b485)
(k 8 16 0x772344a8690d61bc0764c86112a3e8810908710c63b8358931f43a8338f621c1f4378710ea1dc438b65a84643581ba1e0531542099a4684c8b512a2dc7e8ee0951dc7109316a2347b11b242254424930c23e832c358932d4811b41b43246890f0490ba2d82fa1612a1b42f0e2498264dd1661448708719a2647b0dd16a1442f87b1d4324258590d60f67288703d02b0ba3682e8aa3a86f2041b46485507b2542549319a0ea4c8fa3982643a88123a3983685d10221e1bc3a9322a85f0c703d0ce498811a41267b83d0b249c2d87521c1021a49306e26414c3490e1d47b1011010f4338fa3c810e218670765988887712c34c1586f09519c334378ee2981dc4b07717c4a8338aa21c5b02b0f20861d9150ae0b619c5f0671b46b02b06e12c8d85f04b06e3087910e20a17c4a8fb10e2d8f607b43c6f86f0da1d4730430961863b8198431bc19c730990de0f46b09521c19c7b1f485))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_22 : ClosedState 88 238 (0x10900000000000000000000, 0x2000000000000000e688b00000000000000000) :=
(br 63
(k 7 13 0x6990e2548a8438b910a3a86904322a0a29185f16646834d2322a4c8598330ee3d4348991cc19c5e8bf03a0f42188d2041724a48d166092194450e6204348da21e1f4398598750fa1b46920c0be1e4b31f62344c83c8e52047b)
x89_h3_21)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_23 : ClosedState 88 238 (0x10900000000000000000000, 0x2000000000000000e688a00000000000000000) :=
(br 68
(k 7 14 0x2a8e505b22a5a8908748b710c2f8530cd18c3b85b106368648248531323946d19a0430ac248670a62a8290f60da2d4438ee3982385d196394638cd0f63c849477086264888cb0ce11c3d8fe10616c218730fe38c16c3787916a3b84c8ae0ba3a8470e51ec85)
x89_h3_22)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_24 : ClosedState 88 238 (0x10900000000000000000000, 0x2000000000000000e680a00000000000000000) :=
(br 75
(k 7 18 0x194398552640ba3b8631844a81d8619fa408204770531323986709920c19c610b63483b91112a204418da1bc24c8c86f132204710672221c47911717e184318411060f21b83c8d212c7b04c8c2194368690de1c44a87b0f23584c83f1021bc3887b1fc0ce7e8990611c41a4618f63a82085723217c378258f60961ec810370f21047511d09a2a90a0550ea3346a93241c12c2a85f21489)
x89_h3_23)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_25 : ClosedState 88 238 (0x10900000000000000000000, 0x2000000000000000e680800000000000000000) :=
(br 69
(k 8 22 0x268951c4368791a21840f44a81e8c2114254590aa1e48710307a1ac12c1f8da4685708d0d54745d0610e20ba15c6d19c234338710f21b46304b0fd4743f46686d3242c8671a40e68185312a0fc24d0b0cd1a47b0770f612a8e8c90d61a618c6702b83d0d42886d10e07c1d9151a47d1230c61ec7f0698530da728c909619224c6709e1262e815c498ce1746b07310e2c82a84511a1b47f0f2408234e507a1442b85d09619c4a8248b90f23d90a0da1e41cc4285d0da1e4810790da8f8510ae25412c678370823d83d8c607e254178930ae12c2c8670f63492e1aa2343c88520c0ce6a91b23e32c19c631d20fa19c6910a19a0ac2387f1ec89)
x89_h3_24)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_26 : ClosedState 88 238 (0x10900000000000000000000, 0x2000000000000000e680000000000000000000) :=
(br 71
(k 7 13 0x2482f869424970410961242f86919c1943a8950cb1c63391b0c925c7310909519c4b8c221e224438732020c21cc7515432c3d89311b20c3a8972023c844c25a1e19c408c922c43c808438ea0ea3982084b20c16c3991222c850cb0a60f63183d8651ac3983d08122c1a4830672347f)
x89_h3_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_27 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec88f4e000000000000000) :=
(br 65
(k 7 14 0x21c408ff0d707a2043587747c8b81a41d0e21dd0f06a20e14c0dc1f85f26c3b8ea03e0d4218dd05711c2783f09b19c3b82987717c5d0590e21843486b1023780de348451dc4d86b1b41dc0ea439150c21dc1d04093611c370721c42048186b1bc9d)
(k 8 18 0xd20d27291b0aa2743383985b18e0d217c670c61a61a4931e448c2a8630b60ca3344e8ce2321fe16c278a62747304999a2745e8d20b90b61e811c5507e298218931a4591171364347121c0be4380d4268650be4385d0df24c532061ac21c388d22746f0570ce1942986f05b1ac31c3488c8691644e90e3a87c8610561d42d8668dd0691b49308723e43c3793207615c184349261b44c8498dd1bc5302f8d246c2983f0ce0a616c2a90e4e81bc4e8dd24c6b1dc1b44e85304f13a43811c2b90f0bc0f83f09e3183899e1864645a81d87127410c530963383389d1260c63684986d14c5b0471ca0fc278430c30e23389d1ac13a9486d1cc1cc3388f8c616c16c6b1d443c8391f0ca1140fc278ea17408e6f86a0764e8ee0d510c1ad0d0e315c9481d86a1b49b01b47897a3c81b4252741b4671bc81))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_28 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec8874e000000000000000) :=
(br 71
(k 7 15 0x378ca2040b2328631023382a86310235845443a323141783785519418c9b03b09e18c9d1c414c8d8408ce0e24e8ee1c61748987720e13a318c20aa39c7d81f84d0ca4082f8ae1f63781f8551740fc358932747903883b1268a83886f2f44084f09d164318770a23483f421c771543886318a0e71025e8408ee18c9b111096348ea18a1843a8711c21a483)
x89_h3_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_29 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec8834e000000000000000) :=
(br 70
(k 8 17 0x418731361361546f05f09e23c16c418991d43186d0e219c8a87a08e18c1941f85515c688418da6b82f8470da19c19c3a8c623a17c7306710e37a3204385620c339ce1067d85b1a606d2641c8590c61f86f0820de18c338650e610c550db23c5302f86f0aa26c319ca1921744786f1064e8c511f0aa1b46710d11e1bc531ac4541f86309e23c378550550b61bd2506b0de23c6508f0c6828218530ba339020e63741641f84f1b41c45f04b0b614c670df18e23c288d61bc93)
x89_h3_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_30 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec8830e000000000000000) :=
(br 66
(k 7 15 0x3085b0ea4386309e47417c6b0e61fe1b440cf72322046f0750c220c18c7123c1b60ec8f0873fc790ff0da3b81d48f0aa2044388c85311e3184186316c0dc298ca10618c610410aa23c418be08f14c408831bc20c478571ac398358531dc9d)
x89_h3_29)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_31 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec8810e000000000000000) :=
(br 69
(k 8 18 0x13223226c7103791a0be3888104931c6b05f03515c2a83f0498be2e82e9360ba27815c9b1bc69040a2a15c239051b441c178410a626c438ce22e11c498df0de21c204590d63c8638710d60be348670408694546f06721c9d04e84d11a1548723a318338710de0ce1e85305717a354691260e20646985b07a4e8338d63086186f824857154368d20aa24c5313a226164338d60bc770710f21b4358c704f0de15c7290214c3b90a0852063784290244c838428571021ac630a61dc07a8683786b2742c8811a48f)
x89_h3_30)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_32 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec88106000000000000000) :=
(br 63
(k 7 16 0x4985f11e0be18417c7906a688114811261bc478d20491a43087911e204328598871d49b04d89218c3a8338d23684d849a1e08e368821661262088f10f1ee2886309b1d41669385308a1d4811dc1b44d8450d21dc9910f08217c1042f96633c4387307519e4791a0710ea4d8650b30a2194690cf234168238218ca4941a8be1b47c874875113102319251163b93a11a4a415c2193a0260ec318a211a0ec2b84f17c17c450ee1b485)
x89_h3_31)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_33 : ClosedState 88 238 (0x10300000000000000000000, 0x2000000000000000ec88006000000000000000) :=
(br 68
(k 8 19 0x751061063948d8e61061d4698870ca2f86f86f8be34817d1b1ac1a42392606d20c328930d62e83a8ff08a2362e86d1dc0be13c8d09a11a30c1b85f1743242689b1b46704f0ae1b413c4c8ea09e2285d08d17c24c4c8ce1023b8b620e3743682d0ee0ce2042791a174630770ea24c2043aa1211c2343189b19c348fd23c1548491d1e413c2f90d11e42837c690932263b8498d61e43388f03f2041344c89309e17c6322c44c9283992514444c928d218c4342290e24a34c898432347f)
x89_h3_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_34 : ClosedState 88 238 (0x10128000000000000000000, 0x2000000000000000ee80000000000000000000) :=
(br 61
(k 5 10 0x711942e86d0ea1cc3481884e9063943985609d18c3684e9024347902b0f24347f)
(k 8 19 0x11219c438831a41a46304e8831a4318ba08a1a4418c20ce328228229120ae1441a8d208a23c610fd0b923c550c511245c408ca0ae2e8de03096e23c9d21e0b234c5d0aa11e14c650ce3c82c88b1250aa1248105920e1245708117417c3c85d18c3943c8811bc7309088747421c478ce1844184782f0b220c570654347107907323a12c2b91e0a21842185b0ae1a8398561fa1cc7785b0de2e80983b1ca3dc670339b21746303f0ce174650df0ce348830810ae1bc3085b0ce0ec318831c4750530871a41bc3489d1c44945d0ca1161548909d0ce0ac2585d1d41d4338691e46b07111e13a3785109d1a423c6308a1941c4838671d44841c84e85e1847183108a1643584e8ea2e83a9063b80d44709218414cdf0fd1be0ee808ba09615c3186f1161e43a8ce0c6388da1be20c288570de1024788789d1ea1f8350571c47f))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_35 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee881af000000000000000) :=
(br 58
(k 6 10 0x6f16e23c40a4249c4845d84306d1840ac5d86123c37c1b8d31764081443391a2d93a176364478d308e93a1bc811cc0de15c9d09d19cb5)
(k 8 17 0x11c2b86908f1740d617c4793a0d218c4689909e3dc1f91609922c498aa13224c22c9d0ae2d8e20711320ae348c922c2784588d0aa1162e845932116388b611a22c7a93a378478dd0ca24c4688f88d11e15c4987286910c7105d0e2494498d63384785905105a2cc2f8c22462cc690e51263888a8b31940ec278550de15c0ec3785519c328b723423c4584688b0c62f85703b0d23388608f1a446823c6911a0f4338d611a1a44585714c9d1cc27417c4e8b722e468314cf08e4588b88b19c40c458931bc6d08d0ca0c26b91905b13235cb50931323687308d2741b4769160ba1cc3286d08b0da4e8d211a1161b51908b0da348aa0ca22c2343286d464088498d22746b1dc3dc2386309e22e378570379b213c0de6ca4a22a22c49a424e8474bb13a1162f8b60de13c2f8b711502612c9d1b42dc2185b80517c274628d30aa3b86f1cc81))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_36 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee8812f000000000000000) :=
(br 67
(k 6 10 0x9186308613c478c205f134228550e5096154b522c1a26f8430750d26983086922c8793a06218c18d1b08622e264349161e618c49843274670298691021248b05307e3544793a0c60c42c8bd19c5b)
x89_h3_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_37 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee8812e000000000000000) :=
(br 60
(k 8 19 0xaa599151071664c810c9311e2e8838c61a4378598e60ee23c37a4608623c3793a0864a41dc378932748690213a154268690810d41903b9322743785b0d26781a85511e20e1ac26932174338be0c61263785f0ce17e19c2f8d61dc0cc3b8670811ac5b0b23683783713211c3b82f8771b48b03485513a218b319e0c22d45f02c8810de17c4d0aa274fd0f720a1643389916c8707309617e2645f0cf1bc37c4e8731ac338258990ce3684789d0de1b4338ba18c13a2652521a19c5b06721c75)
x89_h3_36)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_38 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee8802e000000000000000) :=
(br 68
(k 7 12 0x6b04c97637c848cd1a63982786f06e11c218468fd19a2a8da1a645c438b60378b25d8498e620e2644389e18c368ce22234c5d81c8450aa4986985b0be2e86f07318c438f20790d22048f06d0e61a4318be13c0ba1b4bb1923785706f19c8b)
x89_h3_37)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_39 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee88026000000000000000) :=
(br 63
(k 7 15 0x12302d21a19437a3611b11421c4988115424c408ca1d443032a364343a9660860c21a4388750de5987a86f10e46d231021a83bc870ae1a44091f0671d5290248d2126308808aa0d2378710690e2438478ca1d451034a4e0790ce438ea20221c408931541a42285515c3646f8ca2f8248650821d46d02908e10c1f91b09319c3883a91e0ea204772740922282286a0ce23c4c8aa0e61243c8ca06e15c248671b489)
x89_h3_38)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_40 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee88022000000000000000) :=
(br 62
(k 7 16 0x3f3547484319614c3893a0cf274668b616633c610bb07e1125f84c8ee1bc730b50e60ec3184513a13a3b8ce05e0dc14c7989911c218670de0b43b8da052434718678860ec3281583f0a62243388e07618c6102b07e19c771070862e84c8930861dc731e41aa14c8707e15c21c550ce0ba3b91603b33c16833966196264430e7144368890291962241d8ae2360fc338ca0ea1bc658531cc7f)
x89_h3_39)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_41 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee88020000000000000000) :=
(br 61
(k 7 13 0x6e13c2d46688f1cc23c8b8bf06509a174479260ba27847873264790219263f4838158430f2364250a207a1a4730218920ac398ae4e88b8318bd126398318f21ca1bc9d19c49c1a8650de2d41a4408e60ea0dc378670ba3c83793a3684a40e83c8b22046503d45c1943c8670a21a49d0da0620ec8f81883b274368ea07a448fe13a1cc3383289d1b47d)
x89_h3_40)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_42 : ClosedState 88 238 (0x10120000000000000000000, 0x2000000000000000ee88000000000000000000) :=
(br 65
(k 7 14 0x12121e0f41744689e36422c2345f0f6308458378610ba2f84f0ee3684c8b51161023b83b8da0ee2343a8be21c5b06907a1641645d0f71dc1646d07713c438ce06d1dc224458de11a1c4268ce3986787504f0ee3685f1e4174318610b61cc2b86f0ce22c1bc338da1ec7d0318810ea16487043881124570e51022f83987b1bc40c278590da22c670ee4e83e83508a1b44e84e8de08a1b4890e51d47f)
x89_h3_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_43 : ClosedState 88 238 (0x10100100000000000000000, 0x2000000000000000eea026a000000000000000) :=
(br 75
(k 8 18 0xd20d22c812c1f8da21c24c2e83d1a41746517c0863485d0ca29812c6d10e1d4348ae0552647e875102174368b60ea17c204d30ef0be174431250aa17c650da24a3bc2f8b209313c0986d0b215c2f8d23384942c82d0aa4086d0ca46c19c1f8531323487518c2ec318370960be24c4104c9760c80c8671a46f0cd0924244081585f19c348408aa478768530870be6a81185f0a61bc6711e0ec7904c85d43c2f8550d221c10c2a85f19c6b0bf03f1322f82b07541c404878b31322486b0a620e1bc498ce23c0ec598530ce3c8e603f45c6d8ff05d0ea1e46f0ff08a8686a89933c77)
(k 8 18 0x5d15c1664c83f09214c24c5d1dc6d0531320fc09e928179aa264930990fa23429824853154770598b54a44984d15c730550a611b07a3984687d1541344f24c5f0084930430fc7301b85f24c6d05f85708e4987712424c4f18c13214c2e9262d8454298ae0a63b8730b617c0ee928499aa32c2985d0be318751e41340761cc2ecb3494771090da21e3b8730d21e42d9263382a88d0670f220419c368790670f259a4a3b8398e50531e416c6724c6b0928f20821a43c85b0ce4984c80e84711a598e63780ee8d85f87711a69824899424730732120a624c2b0b50a42483787511a21839859096204d319c34c3787d1ae0a4298928350922a837a0a0aa0ac298350921e8f207e46c298670f22d90e0318772d4730b616a0770c6618691cd0905b05d0ca6681885b0f40ec2685f154155210930ee3985d873126248ce06f32c21c3a8763ec1d4378d624224c531e48f))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_44 : ClosedState 88 238 (0x10100100000000000000000, 0x2000000000000000eea024a000000000000000) :=
(br 65
(k 7 17 0xd43a85d1ca0f431c4b87723e23e1dc5f08d1bc8781484311a268e61252dc3b8cb22207e1bc3b8971744343b89714c6d0d50a610e1d4971961b44f04382506a0e42891a1043482c84f1021e82184711a21c4d04d11a1d85d06921e1242f8770863681e841092174368d63382341d8572642344909314c2e84385f11a3386d16c2dc1a89309215c15c630b707a438878932322e82e84b12e18c4988714c08c3988719c79)
x89_h3_43)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_45 : ClosedState 88 238 (0x10100100000000000000000, 0x2000000000000000eea0242000000000000000) :=
(br 63
(k 8 20 0x19846a4a05a10c4b87e08216c2345f1142dc0e8811ce2581983f0560b63382d86a0560fc2188a12c0fc971a407a0ac1a83f1a4468530d617c338a20731042484312e12e298450b62b82347305319c2f85b08d1ac1ac4521c1146685503a0b44684c8da11a21c2185519c630c908614c10c6708e3286d8c90ce19214c33a4a21c34ccb05712c4542b8650571cd110760a60ac338be3e83e84511a0863684089232c32c671bc21c18d111b63b42f84b03ea3e3bc258de3c8318690330ae18d090ce1e42191e11a08a4c84c8a6444234671aa0f483)
x89_h3_44)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_46 : ClosedState 88 238 (0x10100100000000000000000, 0x2000000000000000eea0202000000000000000) :=
(br 66
(k 7 17 0x868c84120a12c2a90f0ed0961bc2e8c60370823a8390750aa2e84509712c494510ae16e15c630431bc2f8ee026966948e60cf33417c6f20c1f43986d0670be18c1d87322a4c8398de12c25c571fc1341e4338de0d63187f21a0531e4218670822e88787515c8f)
x89_h3_45)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_47 : ClosedState 88 238 (0x10100100000000000000000, 0x2000000000000000eea0200000000000000000) :=
(br 61
(k 7 15 0x828750ca24224c9486310e124b511d0d308e39424869494668668de21c478e60d210e23c24c4c976938cd21e46c2fc478871cc5b09319a3845d83308e2424943390616c6986f1e42cc948e503ea3a17c2e8cd106318768530d63b84189e4283344391a49c1e48f0790be1bc348ca0e6484929292147f)
x89_h3_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_48 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea01ca3e0000000000000) :=
(br 58
(k 7 18 0xae2543b8318510ca15c3085d08627418cd70dc0ce2644307620e0fc4c8c616c4187386123c5f03b0c616d0505b86730c13c5f20a0c81026183713c434650b21184188217618c2d88312c17c2d85705619c3b8218810964784d08f08618c791540964a84c8ee19c4783389911e3185b0bd20c69)
(k 8 18 0x43126086164498ae1261645309613c14c5b02e85522c8f09305f1265e8d30e507234c278a61642d44789d46416c1d8863386a92509e16445c4a85523c0cc8384f14c3d4838ba31819c2985f0aa6f88f19420e2748108b0b613c5d0478b24c84e8a20490ba11e2f9021644c85119c2f41282384313422c878c91744a8698923483389d22a1646120c19c7e8254d51fa37c6908a0d225455055126254228c21941aa408650c207e4e86a8df1163482b08314c274458610d27e8ba0d214c278810ce1843284323c25434893144184348950ca3182f44184f1742282f893194990990ca2d82e8931647709d04f10617c3b9aa17a174308550ca15c3185f2641321751d0fc0c66286504b27417c20c61354124319329288b8258690be154329322dc4e8430b22984585309d17c3b8650aa11614c590c21ce43c570c305a1944e8531a48f0b905312c8c84e8be21218c6919c79))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_49 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea01ca1e0000000000000) :=
(br 57
(k 7 18 0xfc530411069281f85607a2546709201289d06c179022542c8838862e82e817c792dc8388f12a3182e8ca04108e14c2b11e1e43284788b1646903c8c63084e8610ca2883c89d0ba07e14c17c298591748b08112c2d8ae13a4545e86707e23c1ea15c5d16419c478f208c12c3385d1947510f1f215c308e50ea154329320ce0bc3b8490ba264204308651322f9130928610925f8e316c93)
x89_h3_48)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_50 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea01ca1c0000000000000) :=
(br 53
(k 7 14 0x730ba1161162e82e92618c6113a11610c24c5511e1162c89d09e18c690ca04b47c9292a0ca23c4a83289511e3483293213a254631dc19c4e84c8d21543b8ea0d218c3a82488f13a1d42b86549415c318591262988b87519c79)
x89_h3_49)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_51 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea01ca0c0000000000000) :=
(br 56
(k 7 18 0x228ce15c2745f05513a17c530b60860ec478ca408510430b606606c1f91647438c6191e3480ba868dd066458d72642649281f90215c7305b0331a40d8991dc13c9483f0b513a1744a8e612a3b8990991946301d83b89518d190634140ec3585b1541dc691d413a8c9231720b42e82e8330ea348730e313a1d46b20c0461cc3285f0aa4c83289918c7901a9a60942181c89a1142e834a2a1544446f89d1321cc3187719493)
x89_h3_50)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_52 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea01ca080000000000000) :=
(br 54
(k 7 14 0x418fd09214c1a42490208e45c4e841a22124790fd0923981261f84909614c2d9022541d47737c102254df0ee1161e43988314c3f45909e0fc5d07912a22c418750ee1168c89309e1941dc458b23388c8899263f424c5d0a22322b8631c40962382f853174168771fa2d43a8730c622c99)
x89_h3_51)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_53 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea01ca000000000000000) :=
(br 55
(k 7 14 0x9d3f44c80d432932132164531dc5b82e8c90c213a404550ca1a46b91e2364440aa2985f0d61dc9904c97635c8f05919c7908f1ae1dc950190aa35c928691160f217c2a88b26426513126388729010f224c4c8e60990ca2f82686d08c2584103586323c550e31b6264598e624a18c464551e47507711f1de5b83a8ef1ae3381d4ef1be47c2a84d12a1948f08f0ee19c4909d09e1e4530571c481)
x89_h3_52)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_54 : ClosedState 88 238 (0x10108000000000000000000, 0x2000000000000000eea018a000000000000000) :=
(br 66
(k 8 18 0x830f21b42d86b23207717c13c5501983f22c2183b24a3383b8960f21c45307116c10c2585b0ee23c6505b116369020721dc096268392424089083c8d69289185517e43c3585f1744946d0258772047186b274630630aa14c4585b03b19c328fd0d61a60dc2588b1b42f93218616c418298ef20411c308c638c20c2585f264570572324341943ba021442e8808950d645c36a2623215c6705f0ee4c8de04d06a1dc379862320d42387717c09a318430b68286d85d1067084108121a1b42287720a15c4b0772221022584703b08612c6115475)
x89_h3_53)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_55 : ClosedState 88 238 (0x10100002000000000000000, 0x2000000000000000eee81cc000000000000000) :=
(br 69
(k 7 13 0xe61b46f19e0b41845f09504686d434cf20a1b824c268790da1042046f2fc126939071ee2f88e09e1bc8389515c0c22685d0da18c4681cc5f0ae24c9509311a1a849a2e338234668e2104348590c21743344a8cf1b47706f12a1043481e84d05f174470951dc12a878f315c8f)
(k 8 18 0x1588d91a07e15c104348de34c2d47289e10c930930ae1bc3b93202224c8112507e1ca3787720c24a464279062342f82f84f04f0dc2b87724e07e17c3b8ca4983b91e308919051ca0640889304d0ca0f45f0d206e1a42f96a11e20c2586904088f1262645f21e12c349769386d2362d8126698e511a238b711b17e928468951bc4944a86f11a2b8498610ea2345f13223c730408410961a44a8560c23b45f06f12a20c7085f264414328e524c2041dc95132242134830c622e1d4318b65a82542b10f0b61bc3492124c484499320ee104831b40c41d85925218c4a8991cc6708e83b11c418408df1ae33c4187513c0f42184b09e0ec0f4328b217249886906338308750fc13c4149302d07a4187515c1648b90b07a1948f8610ea13c8f05fa4a47c8e90d16c2fc7b8d70ae19c990bf06e0fc27899106132338c610611e2044f07618c5f0990e513414c4c8930b23685d1bc79))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_56 : ClosedState 88 238 (0x10100002000000000000000, 0x2000000000000000eea81cc000000000000000) :=
(br 78
(k 8 18 0xba08e4142541d8d2184254650c64785c8470d29280fc3289524a208190e612c0ec2683d1a46708112a11c19c4991a20c1e83183d042478ae24611c6988111a20c5f05f0ce1063ec5708f1946b1190e60c21e44a8be176348de1a602c0f8e106623c418471f61a4750e10320dc93824d0f07620ccd1e224620c0c8ce06b24c2f8c2252184908831b4770168961cc3845f1290c2208208650e6348b609523c2382b8be1bc11c8384d0be338948531dc8b)
x89_h3_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_57 : ClosedState 88 238 (0x10100002000000000000000, 0x2000000000000000eea81c4000000000000000) :=
(br 63
(k 8 22 0x5325446851022c8d07a2c8468a22d82545911a1045f04a8468be2c85118c2422f8410a60dc3984311a46c478ca11607a1049308d17c24c3518448c3990506e22c22c328ae10c238da0458961cc128b209e11c298da1de3dc23882144308828ca3781b89508212a0c84088d0c22582883d0ca1845f19c11c4585f08b104478651a42044684708d19c478431ac07a234788b211a45c610111263681e8d24c81ac4c8470d23682f81f06a1b41d89311e328f20963845c8690de12a2981b8730be1a4478ca3887e8e50d91c24688f04b2647505b8d724c678378410d21cc69a4a1964786789322c9d)
x89_h3_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_58 : ClosedState 88 238 (0x10100002000000000000000, 0x2000000000000000eea8184000000000000000) :=
(br 66
(k 8 18 0x11c2f8572dc8286889916c1dc2e8360ae1dc3388d1321a82f8368e60dc6f017c61242084d70410925d86b063102648338d30964a8e504709a13c858631e52503592108e18c398be047132598631e52903f0be0dc17c470bb15c0841d83519c464298ee4582f8670e60b61bc2b83597614459a4a20e948648670ee4593a0ae0a62547716e17c2342e8671bc1dc1b8471ca13c338da0ee1bc9d20c17c17c8d10607717c3684b4343948888d0ba8e81f88319e15c9d1d40ac5982352309d1cc4c8be0a21044e8533ec7f)
x89_h3_57)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_59 : ClosedState 88 238 (0x10100002000000000000000, 0x2000000000000000eea8104000000000000000) :=
(br 67
(k 7 13 0x5f09e1cc3dc9482fa4a3f87c883039474478b607618c0722f8111fc398ce0ef09a3942d8be4583e431a3235c3a83a8d20fc3e44c8fe09a458f212a0721dc46a3a09613c28a4a0f29487a88217e234470e522c2d90a23207c8783308e4342d9111ea17a1ac3f8d211a1d48305f22c9d)
x89_h3_58)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_60 : ClosedState 88 238 (0x10100002000000000000000, 0x2000000000000000eea8100000000000000000) :=
(br 62
(k 7 16 0x1063f44681686f1061fa18c6107a4e89289511b13a9082387713c418da0c22742f88d3c420c20c6d0931844312508315c2f87712721e7b91b10d0de1dc9d16c11c4a82393a0be11c4e9061661c84e81118c468ce0ae102274b71be13a3384a8931bc730732642423e44c9ee34c2182385f0ee35c9d10d1323381ad2520c3ac69a3a4288688119e37c2b82986913a2547722c10a2f8d113a3e487)
x89_h3_59)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_61 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eee89df800000000000000) :=
(br 55
(k 7 16 0xbf0c21142647e8e51be0da888710964a8388fd1be8182542e9963a46f85c8e28c84a9050e63d44985711a12a2588e86d0ba8c8ce0c20642f84b0e624cc908d09a1c40e22649322e4a90311f1322b8490be2a8938990710ba4a84d08a092264551ac0643088d8762e448c5503e0ba1140bc2e8aa248570431cc19c4a9110ba368d206e234638690ae19c5b)
(k 8 19 0x18c418990348990e20e618c8388d11c36a3a5f80e61f82d2640990e4168d624c2991a0921324546b1142640d8930aa3884986b0e62884989611a39c24c710951b411c399322e8388950d63188e90d1261b47282283f1320b42685d1ac6908684b454319062f8468829be33c318398d220c4f01064a98e8a84988d0831646b0da1843182c8cf1be0b2398d22b84641f8950960be398268d60a26591a12a2a84985509312a358731641ac2341c84b264498c20cb132469060931842c8ae19641c5f84c8931cc334269063487583510641c6e8c613222e1647312611a2546b01d8551263584189212c6101c90624c6917432c4a8990c624c3485d1b467))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_62 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eee89de800000000000000) :=
(br 60
(k 5 9 0x8e2ec8797e31c0d6264349763782642c8f533c4986f15c39c8385d0ae20c6384c86b0ae3183691d1a45f)
x89_h3_61)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_63 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eee89de000000000000000) :=
(br 59
(k 7 14 0x232099254379191c41324a82d06a308590da18a114258cd06d17c5d06f0561241f8950410e62e8350da348184c30248de0ba308350ae348951541842a8668ba1643682a82b1fa0b42e8d2358469211320da498a61060be20c692321b479)
x89_h3_62)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_64 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eee89d6000000000000000) :=
(br 63
(k 7 12 0x2583f0451d64986283f0aa0ee368931a40d233c368351dc298a23d4082348f515c0e24a8948b90ae24c5504a97e368451bc3ac3c8510da3447a8690ae318208868671643341b8a21842544b09306a15c308be04b25419c6f0e90ce264571548d)
x89_h3_63)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_65 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eea89d6000000000000000) :=
(br 78
(k 7 13 0x498951b419c8e82e8be13c7108d1ea4746b08d1263980fc5d03b0aa144418ce1b4468468e23786383f0ae17c378c61260fc278730ae1b42f87e85f1bc0fc2b85d1ac298d20ba47c2c86d11719e15c1f86f1a42a8530571263588d1dc22e468710d23d44a84a8c61bc7f)
x89_h3_64)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_66 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eea89c6000000000000000) :=
(br 64
(k 7 17 0xfc1c43688387112623a3a43409618ce709a20c5f09e21e20c5710733c3f44982a8250be0e43484686a274df04b07e18c498391a62382909e21a2c8208ff04a08c0d89309311c3684186a0ec24c5f0291ac43459174670338353f48888311d1c46f05307a0d44685f07285915c23a220de3d4868ce1c47f)
x89_h3_65)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_67 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eea8946000000000000000) :=
(br 67
(k 8 24 0x4c84a91a09e3387307f18c264468de12a3581265e88d0be1e84689212a3084689e1bc2542509311a1a84a85a3888c82d0a615c1243391a2c8248430fe0d4b504f0fe09e1bc610b22283f86708d13c378a20c20c213c318451c41c45308d1ac2346f0a21644d0cb0a615c2d86b0ce0fe3947f867234474590c60d61bc6104913214c730c70fe14c711541041fc490a213c2b8551070a210c2789a1262984a84d17c3244a8d60fe3188891b132378338b20a62d8d20c21142985a8d2164254298aa3b810c3d22e3140ac2f89315443c4d08a4083cc4d16a0fe2a85908a3c82a85907e09532c108ce14c11a8a9191ac47c8385913430c5110f2043a46a8f30ee41c2983f1a49d)
x89_h3_66)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_68 : ClosedState 88 238 (0x10100200000000000000000, 0x2000000000000000eea8906000000000000000) :=
(br 66
(k 8 19 0xfc3683581990d2e40fc391964683884c88d184278238ce1322a8de0de2684344191a0d620c4a8de41c4508c83b0e62646f09a288468960fd1324a8278550e61e85321c13c2a86710621c468918cf11a378ae0861443543985f18e918c609618c298238aa0de2b84f04d0d613c2084b0760945f11d21a438238ce408408870871141084387a1323784b10f15c318869063c8208c50e61341bc6b06b41c06c1d84f204318ba0ee1022351523a2d88685704519c3b81f8730ae4083b85705619c2d8de0b64a82989510243821c5f18c9d)
x89_h3_67)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_69 : ClosedState 88 238 (0x10100080000000000000000, 0x2000000000000000eee834a000000000000000) :=
(br 60
(k 8 21 0x3b8278431a410c2684f1842b9260ee15c198434a4194730f70e60cc23c2387a2a83b8e51ae298478932fc15c3e4550ee0aa3085312c0923481dc2b1840d4268a6418278570760ae2184b0a615424c5985319412c771f445c2384f0ee12c2283504f0a63e84d1bc0d40c4278ca09e3e85a8c71140ae8f8451021d8ce1860ec298e503509a418be09620c184298990ae1342b09210614c1d8ce2d88486709e15c8b86f08623e2fc3e8c20ca3982186716c6304506122a46c6505a0b624c3506119614c718431542044d16414c8a8b308622a418478e62127e8398830d246429a4e0dd06a9286716c75)
(k 8 19 0xd6394498388590fa1943599a11112c2191907112a2046b0358592341e88112a418930431264c8690830ea1ac7d4543942783b84f11e2a90904a86124c418530d60d63a86319c24c3946388a0743b83b0e51263183b86325404614c2f82506a1bc228c20d6328770630ee349328d835c2587546c27a2a5a8318770ca1d4698184408d60821ac950b21dc3287f8551c51502b04a1842a8838ce87824c950571542686512445c6886f8bf34c63a4e1020e24a86684f15419c690ca1d5090710d21944a80c85119c1dc4aa3647819c28a2a4242cc328513348d8299a61248d01e98e0ac134158c21c40f42084d0e21248d02b11a3a9061261bc258830e21243485103d04a0b4498b219412a24d0f1e62a932398348d509214c4c88f0aa11e01638d1d0f14943749323612623c511cc20c4984189346c194b519c5b))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_70 : ClosedState 88 238 (0x10100080000000000000000, 0x2000000000000000eee830a000000000000000) :=
(br 66
(k 7 16 0xb60c62cc2885b45c19c2786f0a64a41585b0963087c8d11c61148d12903709e23c530b68689484791a218258530e616c0d85515c0b68d8df0e609a2344a85519c6b08684d2040ce3586f0c416c5988a1021d84084d21a2788d86b1dc7505305b08e1dcf90c60aa3584306715c7d)
x89_h3_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_71 : ClosedState 88 238 (0x10100080000000000000000, 0x2000000000000000eee8302000000000000000) :=
(br 63
(k 7 19 0x6f84905319c1583b03d0c2318298b60aa1c46b0490a63982882b24c2043281a849474f511f1de0e4288590551e4144753443446690d2261a23a8398a2428688390530670e235a3e24c288fa05a124758cf22a1641e4d11ea1cc9904987d344698411ea0a61cc4b0498f20ec188d31942d8ae0fa0de1543e9172fc7a88a1960b6328f50861960fc4c8e61ac0923291503a4983e882092164d11a40ec2585b0470a604415819086398630671ac8d)
x89_h3_70)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_72 : ClosedState 88 238 (0x10100080000000000000000, 0x2000000000000000eea8302000000000000000) :=
(br 78
(k 8 17 0x1f43a8791020ca1a41a4610de07f1244783f17c1946706911e1bc338a24984652310c34c8c8c30d109e328310fe2983443486724c618478ca1dc5b04712a37421825a0e1262882387712a2f8c612614c0c88f0d1374218511cc09e1fc3386124c19c1088f18c2183f8a616c11e49879086398b209311e6e84303392630c398a2059464318f31262f8d619a4342d8490494443a43187d0ea849151ea1dc830cb1864644183b8a610c2d82a87f18c17c418d634c8d)
x89_h3_71)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_73 : ClosedState 88 238 (0x10100800000000000000000, 0x2000000000000000eea83dac00000000000000) :=
(br 60
(k 7 13 0x8a8bd0e609e10c5504b03a3288a8bd1ba2024544f24c0ce14c4523e0420f43109e0b614c398ca2e81082d08a1940b439843174590ae09647c8b8938461cc0862281d1540643993a3781686f09e2746904f0760ae1bc9d0571645f)
(k 8 17 0x5a8e70b60711321a40c44a8ca39a120ba11a16c4a84a8de0b2254571c41743888d0ae3582346f0e22f82185711a31817c710823288c86f1a40ac1c44686911c5b8e64e84e8630ba1320862e8490991447305b0c615c2e8991c42746509d12a132388d22780ae4a83b2742284f13216c0420c42544f4244e8e60b622a074388952746f05b08d2745906b18c1cc1bc2f8512742d86b19412a3984e8de348aa0379061c43196a0e684848c5f8de2341bc650d20be1bc468e215c9d10906f0d64e84f0c61a4551842546485d8650cc108610610822542986516416c2584a9762d4318991c426446846a320dc878190990a22345f20c03217c9506512a2783b08d0aa1744a8c60ca254591cc11a378378a211a2b8468c60e2234610ba194464468e64e82542589331c4e87303798e2545909e18c6904b0c90964682f9261262885709519e12c2b8651742349d1ac67))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_74 : ClosedState 88 238 (0x10100800000000000000000, 0x2000000000000000eea83da800000000000000) :=
(br 58
(k 7 14 0x3196a16a18c12a120ae0dc0dc2385711a2185b86b07e398650d24e83991b11507e14c3493a164274298ca3084a91b06507e15c3193a13a46c6113c08a484bd1d20ec8a84f0c20e63183081f86f2745906f4045504a88a0c42a84a93a2321d84f11f0862546304b1a4670730a61ac2182984b03a0c4650c313c32c378530ae2c88a90640479)
x89_h3_73)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_75 : ClosedState 88 238 (0x10100800000000000000000, 0x2000000000000000eea83d2800000000000000) :=
(br 63
(k 7 14 0x13a1e45908d0be2a83c8450aa308710398b21543087114420c2286b0b27a84e88d18c1c42f8830710aa18cbd04611a2782d041a4a4341f863164750f919e2b8678350c615c288398be3281e42c8631063a8278730b218c650aa2746902591a3d42c8930d21262344a8c619467)
x89_h3_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_76 : ClosedState 88 238 (0x10100800000000000000000, 0x2000000000000000eea83d2000000000000000) :=
(br 59
(k 7 15 0x1a8571e40a63c8731741e4178c20d218c498aa05d33c6e89306a1946705b09546c194670bb17424c748bb05a308a20951324986307915c2646110c13224c791bc46c3c85b05d0b6334348aa1323083489919c2d4668fe3882d8730ca184494498f219c2e8b212616c3987107304a2642189342445c4c8499863391a12a1bc468631ba064678352740d630c5503b0a63086e87119c75)
x89_h3_75)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_77 : ClosedState 88 238 (0x10100800000000000000000, 0x2000000000000000eea83c2000000000000000) :=
(br 64
(k 7 14 0x12706683312c118118de0b4434690230de0cc2983206f48c8c83705a218688690ba14c328be3c88783717e0640f2918371bc2f8258951a42ec2488222e164318c520c6701a81919c14c24c350660ec2d87d83b10c0c8f20ca2345f1540863c8eb0bf19c208338190863cc3c8aa0ca2f88785f1a47f)
x89_h3_76)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_78 : ClosedState 88 238 (0x10100800000000000000000, 0x2000000000000000eea8382000000000000000) :=
(br 66
(k 7 17 0x1f88d24232c430960960c23787509e0863c89d04312a2a88987917c6b0951761e2358a61f644c718810f22d83b85d09e17c31c3b83b1444a8e62461548d82189527416c5109517c6302984f234408790e617c288570de0a21242f8c632831881a120a232c3993a2047f04d0664347a8768ae25415c258730fe2546306312a378ce0ce13a4a8530ba13c254218ae18c2745109d09e18c468be16c83)
x89_h3_77)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_79 : ClosedState 88 238 (0x10100008000000000000000, 0x2000000000000000eee8b93400100000000000) :=
(br 70
(k 8 17 0x104498491b43e8248b6041092368928e61f45104c8da24c248498a22144f06d15c07e2084904910a14c4c8e615c2541a8530e624c5b1541242084512a0e6288550f715c0ac7d17c3343ac4b11b08e15c730aa17c32c888fa3081dc3f09345c3e85718c0fa184398cb07e125250491262983187d07e15d1102b0531cc919052146505310624a0cc5b0961062b81b9262461dc3e8eb18c670411be31c05e20d253942185f88319c318d6043236328398c21b432c498ce0da08c2b8671546f)
(k 8 17 0x35a1a4041cc5b8bf1a20e620c774940dc388d10ee3d51d02d85f2fc6887c8c21f42e47c85f1941b42185f1cc1442986148c1942486d3ac9304b0b61b4144850710ce252308598550863e85f0da4983b84a86d35c7a83b8531f448c5b0e64c82290f10a1f44a87120c0fa1042f926328ae0570e63e47d04a84947c8983e8330d44946a8490a619c511844942491b0ce3682885302b07e14c951943e4778cd0da194850850a20a2338550be1b4219323181b431a3a1dc3992522a0fa1548b8338ae1b4398eb24c1141e8d10fa1b48304c8fa45c368451041dc8592708a1f415525194690950da0761cc4c8208512542483e8e20c23697e3d41442380e86d454550bf13220c6704c97e1b4339261261f44188a1323dc498d11ea2522a8ae0a21f4398930c90724a84510515c650bf1261142a8651a46f))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_80 : ClosedState 88 238 (0x10100008000000000000000, 0x2000000000000000eee8b93000100000000000) :=
(br 58
(k 7 12 0x309723246c8730730c69085f8d14a40fa5b8cb02b1cc8881984b3f41f81085119618c6723416c5f8bb0c61cc8e83187348421886811086379320b632c2185317611a3181b8554840f417c510823990a0fa21a3948d02b8d52143891b1323b8368d11a483)
x89_h3_79)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_81 : ClosedState 88 238 (0x10100008000000000000000, 0x2000000000000000eee8b83000100000000000) :=
(br 64
(k 7 14 0x1662142d90d0961cc12c318be0ca1248d0d60ae194358da0b60da3180c86d1cc33c338d6928868350da0a61ac6706b0e615c1b46317d210370ee1cc318571010660a6318574240822d8230d20cc218630d633a5203319c93)
x89_h3_80)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_82 : ClosedState 88 238 (0x10100008000000000000000, 0x2000000000000000eee8b83000000000000000) :=
(br 44
(k 7 12 0x318398510c67a85710d03209614c350be4a4218348bf19c8106706d2dc0d25d8cb4948e87706b2fc990e5222096104368a604614c9908624a14c3689907a2a82a8630be3391a1720ce46819d290e22b8468be0ce3c4650e6114758328550da349261a224c2989509e1040d23381907a11a2b8c61ac83)
x89_h3_81)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_83 : ClosedState 88 238 (0x10100008000000000000000, 0x2000000000000000eee8b82000000000000000) :=
(br 60
(k 6 14 0x1ad210a61be1b435a4a09214c319254a41660ac338d20ae8f86d07d114408f924c3d424c530e24181d857092354498430be22a369320431262a8498da1f46f0f50ce1ae4c88306719475)
x89_h3_82)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_84 : ClosedState 88 238 (0x10100008000000000000000, 0x2000000000000000eea8b82000000000000000) :=
(br 78
(k 8 20 0xbf1ea11c2f86b0e20490ce2f86b0731c5250490ce1b4288498aa05619c7510424a24cb91ae1cc688a611418c398930ce0e6388ae05315c368750550da3986b0810ce1243a8c63b83181f86f1cc0fc388d60de4980e89304915c411a40ac114378432dc18c37892126298670b30be1cc378e23280acb71250d41f85b83524c114378921c41cc530770ae1bc671641262585f0aa056398d106f1a43285b8330963cc1cc631dc5b01bc7309213d2512632c10d11125096154378ce4681583f0a619c388228530e24983a8f5066114630710c62b8868930e23486f1f423483039a4a24a4084b04b0a61cc750ae07d2cc7c84307d0a22f83b8ea318398de20c85)
x89_h3_83)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_85 : ClosedState 88 238 (0x10100020000000000000000, 0x2000000000000000eee8bca000000000000000) :=
(br 60
(k 6 13 0x5ba4a13c0c63e8990990641022e8991cc2641b41d8631321e8cd1a4670f509e4346787e10d08a064218ed19c14c4915c2042e85712718c41c319320c6298be19e0b42f86908a0d4368ee0bd18e0fd2521a15c75)
(k 8 18 0x11a1d44a87d0ed2dc31d2508d0922644a85d0fa3784a8810fa2345f06f0a61c49385b85f09e16e124388991bcb50c724a1bc7318404696e1752506a1244704a96e1242e8de24a1f84f08d04f22a1bc318561245f0e20be09e2350d14c0e633d2518e061494238de454691b43945a89501a85f2d4398c20954946d1dc31c1b85711a06b344468da1253447184f0ae2350d22a1ee2648d9290571020ae205092362484a853184368ee2d80ba18c3b859102134c346409a8c86e0ba1442c8810c646441032059134228cd0390b22e82c84507618c3d1a41741a83d12a1342885904d1844648d17c0c22045d0ee07613c3b91a2547311516a16a2785a8d60f43989282f91a1ac611f417c48c40a320d2298771b467))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_86 : ClosedState 88 238 (0x10100020000000000000000, 0x2000000000000000eee8b8a000000000000000) :=
(br 66
(k 6 11 0x4f06311a3383396e09e2b8298951dc08291837037464338190961cc3e8de0a618e184278fa18c3946f0e52345f)
x89_h3_85)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_87 : ClosedState 88 238 (0x10100020000000000000000, 0x2000000000000000eea8b8a000000000000000) :=
(br 78
(k 6 11 0x12635c1043e86311a064398ce09223419c5d1aa24c2988515c23406c4088d0968a89317c3a4498de25224c77)
x89_h3_86)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_88 : ClosedState 88 238 (0x10102000000000000000000, 0x2000000000000000eea8faa0a0000000000000) :=
(br 62
(k 7 14 0x368990ba043274238c613a0844c83f0ba13a158ae0430ae908f114c0a64e8be16e344108350ca2642e82f8a62d8194b710514c18c3f0ba3081989283708e264828c6252274108ae13a1f83289907e2d83b84f14c791110bb0f2928288431744c85f1cc0f21b4398ae10c1f83984311c2585b0a617c71)
(k 8 14 0x3183f2742745b05b13c49414c5707e36811c2785b1245f05f12505f174298432744940dc990a63684c84c8a6174798e9184770b712a17413a218ee4948e81685d13a3682e89d2fc2fc2e83f0990ba3b89d1442543086d11d0fc2e8211322f8e619a17c1f23b85f1b41dc0ec5709618c1cc5f1c214c9d0bf08e1cc5b09d0c623a398c23888c8e30a61942e50d02c97621e2585d8da17638c9d1dc37c7f82f0e22742885f13238c7319c06e6a81f84b494389190610ba194259320470aa218e31f213a0dc258da0da2746915c0cc4c8b619a066348348ae298928368ae13c0d43285d1dc2fc368d22746307182906a134238770a62591906e09e0f4868d2338154dd1cc79))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_89 : ClosedState 88 238 (0x10102000000000000000000, 0x2000000000000000eea8faa020000000000000) :=
(br 55
(k 6 12 0x2221746d0990990fc108490ba3982e8b60ba1cc6113a0dd0e64c84c8a617e2743f1e41cc2a86519c0fa2647913a19c71)
x89_h3_88)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_90 : ClosedState 88 238 (0x10102000000000000000000, 0x2000000000000000eea8baa020000000000000) :=
(br 70
(k 7 13 0x2b8d90a617c319210de0ae14c378630be3684e87d0be1bc5b04087d4946f90713c0ba3b84724a13c2b8bf01f09e0fc4e8a217c3a46f1cc24a398630b61f41f45709e17c1c46f18434c9185f05108e17c7304513a11c4b0828aa3782585f16c67)
x89_h3_89)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_91 : ClosedState 88 238 (0x10102000000000000000000, 0x2000000000000000eea8baa000000000000000) :=
(br 53
(k 7 11 0xe646c16e175250a60e63893a0770ba928990a61c46104509a2343984093a16c1547119c05e5b84689e13a2b85f0ce0a6494338ee368398770730bc1cc1251d21e14c4b07a16443c6705b0ce2747107d0ee1543385b1b479)
x89_h3_90)

set_option maxHeartbeats 8000000 in
private theorem x89_h3_92 : ClosedState 88 238 (0x10100000000000000000000, 0x2000000000000000eea8baa000000000000000) :=
(br 73
x89_h3_91
(k 8 13 0x238571d41282e8ce1541bc1786708112c2886306d1d4850810530b2338692744644e85f0ea0442991a0a619c6a92a10a2543c9320ce0d23683683698e4682586b0c64288a9321e40d63c9020851ac30921132398319090e62043593a0358e64681e4338d60bc5d90a06716c3983c8672148100d9021023e93a598358750e61f41f43a9fa0da1cc3591a17e354338318fa4e8611190c63543a83591a14c4e90a18e16c3593206b2340868c90a1e43482d8670e61e41e46b0fa40840885274b74a477))

set_option maxHeartbeats 8000000 in
private theorem x89_h3_93 : ClosedState 88 238 (0x10100000000000000000000, 0x2000000000000000eea8b8a000000000000000) :=
(br 65
x89_h3_87
x89_h3_92)

set_option maxHeartbeats 8000000 in
private theorem x89_h3 : ClosedState 88 238 (0x10100000000000000000000, 0x20000000000000004400000000000000000000) :=
(br 79
(br 87
(k 8 20 0xdb0e22542c82546d07a0b48788988e3f83783682e8c21dc6592a1541a44c8fe3a81943687533c8a8730861449b0d720a1dc3285d07f12e174750be3d87185f2461a47d85b12e0ba1b5131721bc3142e8650ea1b4379364089386a92a08a2546d11508a2e8388612521fc268731d443c4a8ee12a06c5f20c16a1b49b20a1bc374378ea17c7905f09e36c66887a260f23784c86f0f21ec398ea2261c46484f0f24190a1c617c6b8752261c62543a8ee0d61cc810e91e64189b1f426c2285f04741c20c2388510710a0f80f12e2e91610a1aa17c3d01f1642e83685f15417c510630720f42f8751341e42f8771242282f8450b62095608a1a40b48113216a1343e90644c114308ee1ba2047521c1d410443a2e3343e814ccb22617c3b90a22a1743a88120c1f4ab08543c89)
(br 85
(k 8 17 0x1321d440823c670c2204bb09b0fa2044388309910626c3b881124204438aa0833ac611cc12a1844d8fa2043b8831b43345e91f0ba1d41d42490623e2646d0218672644d8831f4790a708e19c8b90f23e06a124388ca1143b85d8ea3f82f471107106264610b21e41a4308791743683c86d0aa3e88122c12416c5503f0f623c790fd0920fc4c8da4484c82906e1e43885308a096174610991bc0aa054871ae1cca708112a03c53a120de20c7d0a708a3f8898791022648b07d02a3ac8904523c85)
(br 83
(k 8 16 0x8f0fa21c6109311e20c908b61ca20c3089e08346c8481888134c23c2f98e334204388690ca2544907110214c4c88712a23c551cc196478750f61dc3e85a855204670730f61c4334348ee0e6254308931f431c3987120c31c658d32046d0f906f06e4c88309306e4783990217c3fc4190e11e21c638b51263ec6903f1f4790450aa1943a82c87910e6c87d0e90a62643d07910e388818ce2047f05d1a640c2a8670831263c83d8c21ce21c710830aa204888da0be4544086d1a40d43d88107a3f81e9071023e9160f51042481fcb319643815c408a60cc750b31f42cc7187d05f1d4730b60b61bc3e8f61a64587191e0530fe398d70fa4190a0d719a428428631b43c8408fe2261746984722c89)
(br 69
x89_h3_0
(br 66
(k 8 23 0x41c2384d12e3183f91508614c650470491d6134328c63682a8ba09518c2585315c35c2e89912e21c5b0868ca1b45f01b85b0ac1144b0e315416c8705512e2f8ee0650ba3b82b8be4081f4cb1320e49282391d0da4082588117c3347705f1324643e8ba33813c1d86321c7a8338fa1dc2f8e20eb46c32c671bc1a646c29a060e42b9210fe05614c5985f0430ae2545d1542cc8385f2642642e85710217c671cc23a3fc949192123ac550cb0a618c698be0b64381322a86f17c1d8e30821fc298e63a81583185317c7c8f603d0aa25c2306620a1544388e1020dc308ca1dc3e87288106e4345f04b0fa4642b8731bc096838e23c816875a1e0560da6991b0f23981b8be0fe34c3c8fa0fa3d90619a1f41f46f0ee0ec2584f0a633c2d8570d317c35c3b8fe09a1dc2f87520e3382987f12e418728f107e3d91223619c2d87911b0ce1e47302b8f2418318532243ac1684d17c8f)
(br 67
(k 7 17 0x968d84c8b61663446f8431320ca1d4d30754247192e0e20f4268e50a21a4328751cc4542882b08a1a43a85c8691c47f0cb11e12e3887315431c088b520e3544b82b0610aa1c4348991364789384b1142f85a8971d40e22551f1fc6704c996394258b91ba1067c87107121a3f8f205b12e1fc4d8560f21fc670951242a9020fe0c626c418f21961ec6989b19c7d07510220c44c1c84b1023f8670831e489)
(br 68
(k 7 17 0x3b83a83a87a0863286b8ff0d22a88d80d07a1a45d25c20425c4c9ca4240f91b0773344244c8630c41dc4b8b621e45c2f8860b61dc3181b86315c2687d0be2a89b1b40a44b83789712626c4d1090a62644d86d17c16c3b19c07e8d9030cd1ac1645d8cd154828d30670de4b8f20311f46685517a20447c248530ce1ec238ca17a11c6d21e09934c5e8591dc7f04b8da07a3f86587b1e483)
x89_h3_6)))))))
(br 87
(br 83
(k 8 18 0x338750730ce08a1c46f0510e23a90a0750a21583488a438898439322143a91e11e1dc2e87510a1b47b02290e24e1b47b0ba18c8b08b0870ea3d88f13217c7903b0aa2143a81d84b0b63783788521c0ec378ee0ca1d48f10d11e5183b8f621a2548b23422c1c48703d07e19c3091a0b61e4399321f222c469461ec7d0479321ec23c8d1f221c7f11d06b3244385a83d0921543c8b23943248b06b0c61bc7500f8da0e4a30470d2478368a31721043e86f1ec3f9020db1323184b0c30ae1bc4c8e60362d86b07710a698378f621a4592e06d1463485d0690e22146f0a20da3181d8590c63d88d8ea0e2174838690fa4081ec710ea1e4429f622c21c1f91e2324349704b0fa468468fe4180e87314603a3481f03612c11c3f8991bc374378ea1161dc3f8f60f6468938670ba408278491324389391e25c89)
(br 75
(k 8 17 0x1a41a44a8e61dc0e21a42b1ec1643d91308641c1943687320645c9b13a4081242e8388a63b8950e62046f02588113c3280d84b1dc194590770c64d8408de0563d8ea1c60961746306f0f6918148511029083d8530d61b51311b096194612140b21c42b08a38c434268d20823a88104a8c61dc4e8be2361242e87126c8307b1020e618c6b8ea0761ed1909d17c378868750f62049b1e412a8389b22615c6e842a1a1bc8b0318710b2458850ce05618c7b08b1b43787306d0e63a8328ee0de3c93208b13a348450721bc288812262262748313209d254408ea4389284b2260b21142789921c0e68985f13235c6f08f1be4948108120c89)
(br 77
(k 8 20 0xd20863b8710db0b21143b86709d18c8d0329ee42c47434867164164771ec36410c398349f63d8da0da1743b89184f0c2274318730be468de0a20dc3781f0720bc4783987b0da469461724743489d21a0ee4688f0c63a81d8450c61dc2646d0631d47908b8770ca8690113213a378fe0be13c10c8d07a12417d070570de3987904327415c2789d0f20b41e85d0ca3d83286f1fc1ec379461ee11c2b9171b4811270f62642e82e81b0961bc6d1024486890d0671b41744c8ee0ee408678892342647f099056518fa2261bc14c51a2e41c41c379170ee07c8d24e4580f42e8f614417c228de0ee3a86c83f23433c4584d22e1bc8110f0b21bc468c60da22c4088d0ea19c7d06f11a04c3a93a4183185b0e61dc4087f04ea1e16c369070fe1d4370f708a03c3e847a2e0ee204750bc134368ff0de1f40f4750ae0f623c7707cab)
(br 68
(k 8 22 0x24a11c4685f0b244c14c6b8992320e6348de11333c7c8dd0591cc77016c2499e3b8e52160ee2c8f624a11c2b8bb08616c3b837892174258728b50ca3d90207616c268730f624a12c7719c3244c90b04216c1b81b8430b6378215210861247b1ac13c248430be19c1746b03f2041cc7b0450b22b87510a08a13c6523c31c228f90b63447290d09e0e64682787726424823c810b23390e24a4340ce3e8de1ec438f21ae21e898658212642d88f28c10e8981686d0fa9289287b91a15c5f07212c1ec478a32043ac6f1fc0fa1347b0d212c2e8428411bc32c2e88f1464648122c0ea1744287b104878cd0960962f83487308613c6f07709e2883d91a22232c590871021ec0dc6906914c469461ae338409160de2147f20c14645c2f8da1321fc259131061ac850811542e84085f194264750fa0b64242a8e5234ab)
(br 81
(k 8 21 0x12510e19c2142f89d0ba3986903190a11e439560ba21c6f06311e21c728ea0c61ac5586505e368438f70871144e85f0da3b83786b05d4a421c718630ae0d65583b0ce2184e84d0ea1ac328da0ca3b82b84d07e479020e21d47284f01f8861cc810761b42047706d1021dc6920c33c4086d06d0ee21c4083f0d2418f204320438c83869156438408ee1023c8298ab0d2418b206922e1f90f0409f62c84b22c21c3b8590da2264581685d2047b10d06f0f64288b10e20c408ab0e63e8359070de1dc154168f21f4344868f621c0c62290b06d0ee22c6b06f1e44390a1161f4429564c86b8530d20fa274368ee0ca3d8298771564c8fe02133c1fc3d83e1442b80f9070c21545905303a3687310345420c6590203d822074810b21b43f8572740e43f8810b21ca1641f1325582288123c8d)
(br 69
(k 8 19 0x6e0b2398258e20e23b8610f213212c6911910a2546308512a132238451bc2642c89506f114268631740ae1644d04109a1cc3790a0de3b85d1ec41c2891321c0ec378450a21a43b85d0c60ba1dc7b1b4464378fb20c3946389520e0ee14d1705b43415c6104f0de1548707120c8d043a2643432c8d1063e84784a93208a438fb0de1ec06f3dc438952647d87b2347f0d50e223c4343e8721a21bc8509e1048c88a85d0472141b8572340de2b90706e3547b2043ec17c38a0e20c41c429170b24791311a2043f82b87f21cab)
x89_h3_12))))))
(br 85
(br 77
(k 7 13 0x4d43c16c6c8ca1322a85d0fa3f43a8354450611122a8650fa36437c2a8611d43b8fe0610921543e8fe1e46686f0ee3982f86f09620c3a8771b434c2c8498f20f23687f19c07e1943e8ce15c2f81d0de0b6678308731dc3f42d90e0f60fc388671fc9d)
(br 81
(k 8 26 0xce17c8d0d215c478c513a194718e20ce17c3588b1b4378638458ce1943788f20411e2286108e41823c6910613a4084e8691021343288f1bc388418650e24690e1021a43285d0da11e3584388b1c21949d0c23b83082386124c4682890e204730fd1062347505f0de37c7b8e519e11624c6d0871f620c9d0c50c63a8f211e4643582788f18c238328de08e458459a61c63087c88121c8501788723423c6513a1a4274368ee3f81cc3391a1fc3b8790cd0c21e4830792140d42a9070fe1dc429164c8838790c615441c9d0c20be3283690a0fe18c7508109d1d4770c70be20c3b90e07e214259160c2468fa0be0be1f8650e610e468378fe0fe4c81c86f0be1d42e8d71e419c4385f0ca1d42e8fa0852744584d0ca1dc811ec37c3687f0fa07a0fe3691a0926a84787f32489)
x89_h3_19))
(br 83
(br 81
x89_h3_20
x89_h3_26)
(br 81
(br 75
(k 8 23 0x2241743389b0ae20c6d0ca10621c24c439ca46c2a85d089194224671cc10e338430da30839839a1e3188b88312637415d1d0c23fc1f84399e10e26d0d1e437c3986d13617c8f8299060e547c791a41b43c8899121941e4309360ca348fe0e31361a4870ba06d2cc4d8e31e43f8de1190ca26c792260f23987f10609e18c691c42243186f1261262251b0890aa1c44d8ce23e154328318931b44d8f23584489b0c31368f84f1be1fa13c2c90e136136438651bc3f8ea10f0fe0fc3a8353146e83f8c612647c318ca09b1b47f91f1bc770cd0a619a2e81d4df21e1a43b9fa4340f83f09e0750ca1dd1f24e43c7f0d71060f24d8da10614ccf0430ee3785a8751c48107509a1548488c88121a08a378ce0ba1a4830d71363c91e21a1fc1fcd30ff0de3c90a2060bc2788f9060d2838418ba1266b88f8328b21a46b07920613c15936216164368c20793143f84f1d40ba3783f0ea214328ee06e1c41c85d18c7b)
(br 61
(k 8 23 0xd22dc17d2503707a1cc2186109e4d86793216e17c7d06309b17c670cf1ee264358de23e1f40942c8650fa5b8f70d63b8278610d610cdf03e8750b21f86921c17c338d720634c8d07296e17c3782484f1dc1dc670671849309290507a1ac5704f0fa0ec318be08e0e43188d19c3946f0650c246c24c690d63b88303f0d220c872741328c88307a0de2646b01d0de17c1d8631a418c3f0690de498f2125126234592520ec2782e8c606a174248ee4481848b8921044488d01d07613c368412742744683918c0ca5b8c90963a8fe23a0832741c84d11218c7e8ae0fc0ae4e89e0fa3386f07c86f07e4e8e50ba194770d724e1c47b8fe4083b85f10e2520ec319b220621d0507a0f22746b08d13a1bc368fe0da1341d8370de4090a04998a35442a3240c408218931a41b44e88d1fc0fc178891dc8b)
(br 62
(k 8 22 0x2dc6383884c8f23583c87110a0e28790e0931ac9d0828860fc2791d0891022389d09d4942e8c61321c42644308916618c5d13a096438ce11f0ba5d82105e19c438de13a37c2e8c70be0932ec6f08919c7306b0c61323389285f0c619c9d0fd05a10c5991f21c264438bd1a47503b0ba49c0286f24613a2245f1020890be21c550812744c8ea17a484671dc1d43282f8811dc6884d11238c388b61a21a4448711fc19c688e310d13a438868a601e0cc1f86f0ce2e87f0751a48309310a1741e84b10e0130621dc870e618c750931a43384e8da1fc0bc2787f0871d44e906308278df0fe2143b83b90e23e18c3f88719c8b0cf0a22242688684b10c2743a8810b43b87f86f174454348791843743b85d0de1cc4084d18c329360622f42288108e07a1842f86b08e8a83a86109e18c670ca21a1fc7e90e05a185050870fe45822c470be0b42186124c8d)
x89_h3_33)))
(br 77
(br 75
x89_h3_34
x89_h3_42)
(br 68
(br 69
(k 8 22 0x2a85111c4184b07314c24c3989e1021a4878ae10649c408498810ae25c6d08a1545f03f0ae1b42488116c15c1284f0be12e368ba06a09a238498aa1b441c2b89321e154368ba3381f8e709a17c2b8c60921b42a82d07a14c25c63857174102628290ba338d616a0d42a86d1dc0be18c268cb09615c9921423a368368471342648504a1142781a45f17432c4c8691ac6f05d07a114258571e620c0a4418c63c81bc428ba15c318690962041cc378810d2888c912e4782386303547c1690f22e1c2428428ba3d80a41d8ee18e2044709e15c1dc7983d19212c5f0408f63cc6711d33c7d06d0fa3d417c3e8991063184189915c258228de1ec7f)
x89_h3_47)
(br 75
(br 61
(k 8 23 0xda15c35c478ca1a41b43483686f096194ef01ca423182487315c2b0248731b43485d0349de3287284f184930610ca18c4786d0c405d12a3885624c308690ca21808c258631b4348610ca338868368470d21943892625412c398398e21743284a8d23442b04a8d23793a12a194134671ca274274318d2358258258563a88c8631060720dc5a86f0ac1c41f8590c21b4329263b80dc2092609d24c4189613a348732324082685d0da2740e65f86907347c898d50690e2839260da7086192a4582586f0610e21943692618c1d42b26423e0ec4d0ba21e2c83589911e3288f87104a2646d0bd0da1746310724a1ac6b88f2744589284b1d47904113214c418838b724a48c128410961944c8561161bc4084b1e48504a8f10d61d4728d10ac12c45875072274388dd0923c90e0da0ac218790350ca498499020a61ac4793a2147f)
(br 63
(k 8 21 0x1244e8450e61dc4790211e11e2a85703f16c75023c0d0560fc7518c4442485305337c478ca0c614423c3f0ae21c498b206a1541f8399fa13a2488f1a44943a8678871a42283a88715c15c531c414c5e8318690e60684907e23c6105f1261dc36c498d20c61cc258ea0e624c610691c4990fd0e2132228950ca086194389ca2746b0b70922741dc711322121244e8d23688f8ef1022741cc439a215c2284c8d21c46f03b8b206a124478c21b43487120c086184b707e0da47c2f90f10e4c8358691024783b8e23c8265230be2ec2a90510e17e1dcd305119485)
(br 67
(k 8 21 0x9219c41c6308a13a37809e3386f16e17c4d06a11419c9d1e40963387312a0ce4e81a8991bc2fc2984f18c610931321065b81a8ce1321e89513a3484588a8d2288408188ce18c398990f213a2646915403b444b70c60de4c84c8e614c45c2788112a274670951246503513222c298810ce09d2dc4c8d213219c6506713238c3489d1545b0108350ca274b70e60b64942743b19c19c490f91263349902f132298b20e51021644d08a1542046512a15c14c418811162550d1c421615c4a91610c9484e8a616c3187e85b0c67c90a06546c4a4388328b2338132598c218c5501e84512a154b322c494c71250e26789d1ac4544085921a37c4e84289d0b27e819cfd13a3783c8692f475)
x89_h3_54)))
(br 61
x89_h3_60
(br 69
(br 71
(k 7 14 0x1e81c8451c42545909a15406c168390963088c8990992ec1845d906092184c909919c6f039a321042a81150d0864c91f06a1061bc3389917c5d0590320c21544a84a93a1fccf1070d42544e85320e2f8d21ce1341f84289513a2646f20e04d31c7e8df1a4510678352648f86f1ba1441a420c6b10a0842c8be2b82382c86b0ae2542f84e8de175190954446303ca0a20c6a83f0310ba1b82685f0fe2386e86306a17c6708315c81)
(br 62
(k 7 12 0x2151d11d10a21a0fc4298e33c5f03f05f0842344983f1ad1504183507e214c719e2b814886861234114468c61020e4318291740a42e8951a46704699214c4284289621a3bc318d30a62346721c3542344a88714c3388502551505624c6b08a2145d1dc22a19c8d10e0ce21c38a3e13a288468871143a4630ae1a40d4338951dc7f)
x89_h3_68))
(br 67
x89_h3_72
(br 71
x89_h3_78
(br 63
x89_h3_84
x89_h3_93)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ h3 h16
  have hxq : x = 88 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 88 238 (cells c) := by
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
  have hfr : Fact 238 (cells c) true 0 0x10100000000000000000000 := by
    rw [show (0x10100000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 88) (Nat.shiftLeft 1 80)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc3))
  have hfb : Fact 238 (cells c) false 0 0x20000000000000004400000000000000000000 := by
    rw [show (0x20000000000000004400000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.shiftLeft 1 149) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 82)) by decide]
    exact fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))
  exact x89_h3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3.result
