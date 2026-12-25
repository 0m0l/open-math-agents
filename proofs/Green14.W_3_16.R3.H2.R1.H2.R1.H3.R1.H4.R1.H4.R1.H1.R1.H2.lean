import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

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
private theorem x89_h2_0 : ClosedState 88 238 (0x10c80000000000000000000, 0x2000000000000000c02c000000000000000000) :=
(br 72
(k 6 12 0x750670a623c731070ae194770ff1263c83a8690da1e4868c522c14c458730964088090a07a4142986922416c398851164387f)
(k 8 22 0xe52421840ca41832926182358770931c43d8e60c20e60748f1541ec3884986520c3a8da0da1c4478ce142144358630711421ec831e415420c4f0490d21d4730350b23084d0cb0f61e4358da4086f8671f404e6f82986534c358858a10ca1242987120c19c7b1fc19c2f8770de0d2205290731061e44099e0be0920d8210b61e43f0a21021042a8290e23a82585f0d41e40f055102239050fa1f21e44187d1ec454228fe20636c408a123c1f4932140b64282787110a3c8888850e21ec6d0429d21c43d8551823983d8fe4382784303d1e43380581d1fc890398511a4318750ce0821d46b08518411c2d8831b41ac318f221a23c810790c61b40dc6905e0f21b42f88106ca106d0aa0ec2890e0f21a414c1094219c3686b1fc1ac3f8811f417c638791ec1842846d10a1f418c2a8d6498878c72248b))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_1 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ae28e000000000000000) :=
(br 65
(k 6 15 0x1c41c4770d60d61bc3184f0ee488488489c2234228b612221e1bc4786b1146707b88a3681491b0a611e358e61d41148904520416613c3b8290530d63890a3c83dc698478b6428730ce2340de228da1e4a1)
(k 8 16 0x10b0e216c4486105b186488318cb05307612c3185b0424883c9123b863829a222cc12c318532344748919c4743c82d83b04b1220ec430a63b88e88d0ae3390a0ce1742985711d0ce1c48911d2147e82e8850aa368e60e50ea474278ee16614c3187919c10a19c2992239821877224811070921743382d85d1d21043191a082124134488b60ee0a42e8ea11a2448187708e1a8238e2428d60e51bc0de3383b0b618c690c304f0cc3181d86319c750910912142d8671ac388878c90ba3947306921e32418c750e21e2398c20610ce359024780ae3790a11223c5a82e90a338048c20814748b8c511e398214732361844685b1dc15c8b9011e419c4087711a1ca404850f2358086338732143188e9021ac3b8791b4a1))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_2 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ae20e000000000000000) :=
(br 67
(k 6 12 0x4089207a204852cc244830a618c3583087911a0c610c6d10a698668dd09a2044742988f1542144787a1b42043b88f1ac7302986b214668730531063c9420a610a698730aa1ac1248304918c1644283f1b45b)
x89_h2_1)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_3 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ae00e000000000000000) :=
(br 69
(k 7 16 0x1ca1048b8591dc23c648e51cc318868da0c61b4810d10c62241120d82143c6489119c1b42b8ea10f0a62044520c05218c41a0e164208530590c64683a8dd1dc6b0c912207a4488b8510ea20c590c63c87290b0c60a62044b07711a14c590530ae6487521c1cc3b86d0cf43c1b4318333244185d10f0ba024338830423587908121ca1)
x89_h2_2)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_4 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ae006000000000000000) :=
(br 63
(k 7 14 0xba0fd031ce1063b8f506b06b40c8d01d8490e6234359064743690a1ca47c6486b21e1b24691e10a24a7084720a23c8910f11a20c2e82e88d1ac3c83488d18c1046d22c354668c11d20f48e88d10a1b43890e0672cc358830fd0ce4581cc3b0d622c258631b4a1)
x89_h2_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_5 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ae002000000000000000) :=
(br 62
(k 6 16 0x1a45086b1e44082848d079224670b61b4398c10fe0d62841f91620218c3881d8430d618c38a36438284b518222c399060b319c3f87310108e1743b8d609a4185990e22c850448ce4248d88710222c8f)
x89_h2_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_6 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ae000000000000000000) :=
(br 61
(k 7 16 0x8d0d61d610c4688f0c25a81c8531cc3688f8f50d2204790733043f81f87d22a11a1dc3e8be1e48b04d0ee23a4484707542c384469b61ac4747d2143c43687f0860c21fc298b61821b47319a1662e43c90a4385a88d8732143086d0250423385986d1e43f8631165084286d05b1e42145086f19c83)
x89_h2_5)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_7 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c0ac000000000000000000) :=
(br 73
(k 7 16 0x1070a61743791b24446c17c4486f2446711b07e144388df0c60de508f207b1e447865142234388671223082e84d0b20f2244630e10a2284771a2398469290a218c828590490ce1eca10630c2388da0c21541c4790da0d623c7321c14223c610e6142368fa23a07a3587910e19c2590f1290ce13c2887d20c36c269221b4850c920a18c1dd171420f2174428d60a21543088521c43c34896164244128ce1f48b)
x89_h2_6)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_8 : ClosedState 88 238 (0x10c00000000000000000000, 0x2000000000000000c02c000000000000000000) :=
(br 79
x89_h2_0
x89_h2_7)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_9 : ClosedState 88 238 (0x18500000000000000000000, 0x20000000000000004800000000000000000000) :=
(br 79
(k 7 17 0x5b0f21b43084f0f610c2d07b1fa0fe4285d0bc17c2a8510fa1f81e42f83f0121b41b032036024fb1243ec4502a85908a1942e8920b42d9150fe1d80ec1789219c2e8851040a61844582d104114510fd1f42f87a1c618c358830f622c390df0ba19c3d88507d3f437)
(k 8 18 0x12507e14c33815c6d05718c851022021942b84f05f18c7191a1123441446d0710ce408fa0be4a8228590630e614c3c90a23204a2982923419c5d90211a40c618732546f10d0ae2344484286f0f22982e8d21aa19c810670a62244088d1f41cc951dc24a1bc8687509e428810e30b61cc7705f1e49704aa160c617c2d9021148f04b9a212e3b87d11e23417c6f8e52047b03b0c619e428390b213c18c408fa0ce1124286b09e378408f60a217c9702c83f0de2285f0da4a8408950b24790608d21429818c7d102699130631e419c479120491143c9064381f43790a3542488d8630de19c830e223c438408f63f8258e50e51ba3987286b11e14c8904b1e414c318b221c1cc9507b0a618c4383f2326481c88520c8b))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_10 : ClosedState 88 238 (0x10508000000000000000000, 0x2000000000000000c802000000000000000000) :=
(br 67
(k 5 7 0x9214c124299aa086184670409363ac358e20d622c8504589f1e47b)
(k 8 21 0x17c4782f88f13618c2d8e217417c13c4f90a23c4d8ce07612c2d861919092408951b42220fc3385911e408ca10a2ec4f8e31363783385312a0fc17c6311e184690570de12c17c6711e11e1b41f86713e3184786707e4d8ea07e07e4d84d8ba0b64288f0ce14c41c2e89f18c7702b86f07e14c9b08f24216c690d511e318f91fc06f2143a88f1368d8671ac494108b711e14c2e82f8ce11e3887e88f0a61743389b1dc731070a63542488f09517418c710388ae0fc4a87f11411e2b83f12a2f87c93e11e0545920c0b436837a220be1dc0fc9b35446c4f8630de41c7104f9060ec3489b1741c43687714c08e40861043242114630b21b42e87713e3381a91d07a1742f83599a27c15c6f2147904a91e20e26c2f8570d21dcdf10d07e18c5304509618c378ce0821b43388321406c6e8ba0f244c8f86b1064f91624a26c3989f1a61ca27c458f22547b))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_11 : ClosedState 88 238 (0x10508000000000000000000, 0x2000000000000000c800000000000000000000) :=
(br 73
(k 5 9 0x7211c7b20e3543542e8530a218c690770c222c3286913e3383f8da0c61648a9071aa27c71)
x89_h2_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_12 : ClosedState 88 238 (0x10580000000000000000000, 0x2000000000000000c808000000000000000000) :=
(br 69
(k 6 13 0xde0de19c850571e40aa1e85318440c2686f0d62245d10903618c4d8551b420c368670ae17c6902d086444479020c2224349261aa3a41a8830ce3f81f84b0e63e8888532421fc7b)
(k 8 23 0xb50930f61a4154750ae1dc3e815c492047307d0aa07e14c7509b1ec3b8811b423c3d88149c23c0a40d89b1d43b8498f61f4610154310442241b0c208106c1889331c24cb50930ee1ec4a89b0541081907d0f607a1f48109b24c0c8e61d21ec498771363f44a8da338408248d64443f42e8ce1024942e8fd1bc3b8630be1aa174388b620a4486b8690671ac24c6d1ec308338ea3c83e84109b1943786709b0aa358690491841247306720419c938490c23882485e18a1ac2083d0ce2d83e8ee0761c4338f20cd1ca2485b0ce3d83387d0da46c631231661a43c8671d41ec3e8d507e14c339123f83c87f1a624e1e427873124830248fe0c21f46707d1e43a4478e60fe26d2721c0ec4381b85517c2b82fc5f1ae21c5b1c636c6582b8f918c1743083b0fe15c670670da1443e8570c63783f83f8e21342985f1cc0ce2987f07f1cc1e4811dc4782f8228f2394939061761b44087f1ec85))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_13 : ClosedState 88 238 (0x10500000000000000000000, 0x2000000000000000c88aa82000000000000000) :=
(br 63
(k 7 20 0x530860ec2582791d08215c5b03f0de15c298c61ca10c2a8d617e1dc730770770820fc178470be2d84307612c298630e50de11c218d603a1bc732043f41f81fa4a14c17c908ce4480841f8e60ec258670861764845312116c0fc298c60ce3a4218e51ac8d07103f0ae1bc530860ec258378bf0ca1dc2b8b616e08a3383f0a63187482107e398948d64a8338630de1c4948e906b1662ec4aa4a4188d8710ce15c9b)
(k 8 13 0x5f07e19c3791d1191fa14c7190a0fa4748911a2541863386104b0b614c7908d2362142a8e60f20fc3388d2cc07d12c2c8f21123382247908119cb711a948ee1a63646681f8530bb0c6448f20571123987916c308318358732346705d0aa092194670d614c1c4810ea368668ee03f1cc2185b0ce5a8308868770de3c85b0531b47d26c0734946d0398de0de2b90a0dc278678b71e41cc1e87924e0dc278be08d10a398790da3b82dc3c84f4342547705d8360845f16c13c10a239174943146f0ba2543347719c83))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_14 : ClosedState 88 238 (0x10500000000000000000000, 0x2000000000000000c88aa02000000000000000) :=
(br 67
(k 7 14 0x10c6983582488518c7f1360fe14c3583884518c4d8431840a642814c8518410c278610323186b1362a8228810311022251706b254670430de2141243387110a335150ae398124428c610c2982487f26c1146703b0962247310d0fe14c4d8ea3c8358e31362d8454388531e426c6716449483)
x89_h2_13)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_15 : ClosedState 88 238 (0x10500000000000000000000, 0x2000000000000000c88a802000000000000000) :=
(br 69
(k 7 18 0x214214298ae4546381a43c86335431c6d0ae2ec3e8429062f80d4268890fa2384b0ae18c1644d98a0572043686911a18d1706b1741a43e86b184671190398570924d8c50aa3490311b1ac408791bc2145a8831761367682106a0df0aa26c5d06a34836921096338531dc07e2f8470ae06a3787712109a1ac2b84b0c61dc6725415c1f8799aa3a4108318f51d229820c4d8de15c318ce3f81f87f1364547485989b18a338698c744487)
x89_h2_14)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_16 : ClosedState 88 238 (0x10500000000000000000000, 0x2000000000000000c88a002000000000000000) :=
(br 71
(k 6 13 0x850a616c4d833c8524e2551b0810d61362c89519c424398550ce15c3584509b1644a8c20633ac19c9b1fc114648f306f136348810d92542c91605f22c1644a8e613c2d8670fe36483)
x89_h2_15)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_17 : ClosedState 88 238 (0x10500000000000000000000, 0x2000000000000000c88a000000000000000000) :=
(br 61
(k 7 15 0xb50e62522244d87338420c20d2109b49c5f0571ca2042049b0c61b47c8831e4204358670f71021b42ba4209e18c3985b0d692836843464394832144a82f8e521c0e213d2125223a44817d212520fc8505f2340ce428119120be46a4a2543344690e2363549b1fc1cc4a91e1191ca23c5f0871e48b)
x89_h2_16)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_18 : ClosedState 88 238 (0x10500000000000000000000, 0x2000000000000000c888000000000000000000) :=
(br 73
(k 8 17 0x5b08e86e11c2f8570de1dc730d70ae1bc3b8da0730fc378350f62123885d0a623c6107b06220c2282c809042324228de22a1ec4f06f11a318950631cc2d45d8ee0de20c3b8651b46701dc5d0771c43f22214c4746f0d50ba14c3b8ae1da3342786308a1941e85d0ee3381f84f0de1dc6d0f620c7900a8951923783382106a1ec298951dc8b0950b2184478710218f22544589216a31c4a88b19c124338711cc870e90550ca1e4d50490fc1083683b12a1dc2981d8b63884389b07a3383391e2424744d88f1ec7f)
x89_h2_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_19 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004bcea00000000000000000) :=
(br 67
(k 7 13 0xdd17e3143888b8711dc14c358ca21644c7d08d87145c318770a61d4830770ca0c63e8369063c8358712160e21ec7d1a2548298548fa18c328fe0e61c43584b08608a418490c6096548328f24086589287114c1e8298f607a2a8339021fc89)
(k 8 16 0x358790b217c14c338ee0531c42a4650c50a616c548631dc3991a05f31c2783c8a918c3447704d0d61d473214164234318ee11a2f85d8591c42a42c8ca3d86583b05f1dc0dc6f1ae0be3d81680a8470a23b86f0be35c17c7b2147d06d0b217c1e48d10a0ce05c388851dc3989487310a11a3187d1ec6890208a10c2d8e51a223410c2d8530d6548688299523980ec398532a47b07b0e6154348b20861c42986b0be17616c7b122122348ee1ca1bc1ac7706b1ec812240ec6091b1aa0fa3d46b8452143d84287d18c1c46d0c1236354a903d8a919442889234344388892047f08b8711b46888511209a0e4224910ca10a1c4448de3b87a8d113c2164288b91a194630329222144683789e0de1947708d18ca90890da3a86284b04b24432c339120ce234388c61d4810810d61120fc910e221a468631a22c84687510a224408f607245c818751f483))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_20 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004bce800000000000000000) :=
(br 69
(k 6 11 0x4280844698a3447708d0a62145d87505f1ec718d11f442c268510ea45c344630f51a22c8768811f48306b0a932c1ecd10a938c214688fa31489)
x89_h2_19)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_21 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004bce000000000000000000) :=
(br 71
(k 6 13 0x7311618c40c1dc893442fc2388d2062248108a18622c6906911222d131031b20a6448691643dc2388d06b32c1ec8991654822c7b9a21142785910320417ca90ea41820cfb1d62a487)
x89_h2_20)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_22 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004bca000000000000000000) :=
(br 74
(k 7 17 0x1523184b07d122368d50a20ea298548b61523583182111a14c1f859096458619030d2204358751164781548d02a0d61e8408b6194378e604b0a21c43191a1cc7701f9c634c4684310d0e22983888f1cc870c11520d62e8238731c42a47711e3f81bcfd10e0aa9281f86b0e21dc3f8ba12229835835a2a1dc2f8ce0ee1cc45a224481241f84391214c2e87711412c278632161dc5f05f23c83)
x89_h2_21)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_23 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004bc8000000000000000000) :=
(br 73
(k 7 23 0x1141b67084718e1744684b0c23881d8be13c0d2388470d6318388a60961844682f98a2c83d8c50a619c41c318e23280ca688be3342290f23c3e83188b85d0fa2785920c12c469522161f47f91721c3448906b10a41c689160670e24686105d23c23c7a8e622495)
x89_h2_22)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_24 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004bc0000000000000000000) :=
(br 75
(k 7 19 0x2c8930de1b43991a1ac488498f61c21448b8ee0ee13c3189519e22e1ec4986512a2c9061221263d82f8ee0ee4695220a17c7506b0da0da418dd0ea458418368a91942f816431982354770770c6388f20d120c0e6234452543d84a8a91c41e4498ca4386782f8751dc17c9510e11c811130d22a48191723c1dc1349290623c85)
x89_h2_23)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_25 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004b80000000000000000000) :=
(br 78
(k 7 16 0x318a911a2044b87b0de24c710bf0d62f82986b0f6126388ca10242c5481f8530ce1c46f12521c17c7b1263e81e4388a90b2658e30850f63e8bf1dc1643184f08a1a4818771524782f86516e1dc3e8fe0813d4438590372223286886b1bc24d0d03f0a619c3d88f1f483)
x89_h2_24)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_26 : ClosedState 88 238 (0x18400000000000000000000, 0x20000000000000004b00000000000000000000) :=
(br 79
(k 8 15 0xe24385f12e0d64083892622c1524a46b08e14c3899610a25c3f8873441a44e8328a912e8b85d8630f68885b1dc22c3d8c50a61ac1e4329960930f62748535c7d0fb1c61d43f8398490fa8186b8853e43148b07110a41c930710fa1943688532c124388319f20e6859520ea8881e4711024e90609718440c3f9221441750b0911a43880c80c86e8d84b9024a80a4530fe0f22a82f86b0f68287d89117634c0b8ca0ae194690cb1061540492a1961ec8107124c89)
x89_h2_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_27 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c9ea06e000000000000000) :=
(br 64
(k 7 17 0x478d2184114570b911211e348a61b4244478ca11a3ec6308f172194318de2464744782d12208a1d8d611e18c3586f1c42442246b1cc0cc2b8ea20e23c208478ae438224730ca18c3788b1220de3582291e5481ac5911a0d4328f20753347e87910e13477)
(k 8 18 0xc1091154298658b91b422c17c891c63a835c2990e10e23c751942348185d046996448651030c6488468890ae2d8d923e091464108e31d4194548910c22348f1ac0ce15c2f9120ce298650470ae4742f8d608e16c328a923c690b908d17c0a921c8d23c1b45308f0a63482f92217223c23c751941944689109611a318d6378378890ea21c2343a88914c2a86b23e04d46c194550a91ac8f06711e17c378d2388688e30ea46419c188c10da298690671821d4478ca0a90c21c48d0d21d46b0c111e1ac910c3047154298338d60ce23c692247308d1ce0c40ce1ac8910e1f821cff16c2f81f8e70be1ac6f23e0670c6448650be1ac910fd05e0fc2386f0d617c8b05f0ca348f20750ba1948f1161ac23c5312723a348228330591bc2a8470c64884388f08f18ca906e9220da4585f0ba4747904311e0690a64587915c5482e8430aa1e46b22477))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_28 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c9ea02e000000000000000) :=
(br 66
(k 6 12 0x11e0da2983183d22418c478d21721aa1445491e14c6f1070762342348f08b1b4548d610523c204630a61a43586f06f10e2a8e21cc1bc7b88b06b1b40cc2d86f1747708923a23479)
x89_h2_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_29 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c9ea00e000000000000000) :=
(br 65
(k 6 11 0x9e1e42f8469b21a211c3d03f08a4788788d0b223c21c4788a1e48104299e03a11c6f11e23453040a1e2342046d08d1bc15c8f2a40f21f8428771162a45f1170e23788f1a41744348b08a0dc478258711bc6b)
x89_h2_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_30 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c96a00e000000000000000) :=
(br 79
(k 7 19 0x2240a6448b50c2358448670b218c2f88b03d0ca478458d63a84385f0ca4446d0e716a11c2d8651a4244328d90d23784486b11e2d421c478b51943790211e16c448810811a47112707a19419c9103f21c408e60aa0ea478910ce1ac6c8691122047708121e0f40f48b2061b6114728da24e43c3695241821c650be1023b87103d0ca4181f86b2247908f0692241e4771061c432c6b8d12a485)
x89_h2_29)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_31 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c96a006000000000000000) :=
(br 63
(k 7 13 0x11e1c46888d0830ea8183c9032242348183f00b1027383b04788a1e46b1942242186f05d152328d20e90c24591b0ca2ec4088903c916204478d60da218ee1520ee7d8379760e27b90b21440c738739121c41243a906364194388890863487f86b0aa10c7710a0e20842141d2a49f)
x89_h2_30)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_32 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c96a002000000000000000) :=
(br 62
(k 8 23 0x16e3fc238df0670b61784387e11619c3488908d0fc4f08705e116298350ce2341f8651023186c86911a2245f08d11611a3385f1ac0ec44830a0608a47c2f8ca1a47f02f91a1fc7104d0fe10c11c8d1bc2247302f91222c17c690fe3a83c8288bb0d61fc8910e3ec408ee0be40c7383b1121dc114234d922c3491f1740b24585f0691d42e4468510a610c7f0872a48f03c8870be718458a608e2090704319411c690c10f22e90605f1ac2e83c88e13c3b88b11e1cc3785a83d08e1bc7f07908638c23906428308650ce07e204329a61f2214790b90f221c8b0792241e4458432a49f)
x89_h2_31)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_33 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c92a002000000000000000) :=
(br 78
(k 8 21 0x3988510210246a5248c22c439721220ae184488de1d43986923c2142b8730be10a3786b85523c23c691c41664687511e21c6508b0822044283786511a478338da1446b0489fe44c23c408e607e204870ca3b81f8770851ac408f206711e18cb50664642d41e84321c238458631446e86e8691bc4643489f0c611c378511ac2f813c2183a0542d86b06e0bc11c2119416c3486f0a2388698510ee11c3790a08e1442d8650721bc428e606b214738312221dc3483f1e47d02887722c298e11021c42143b9f60ca1c43b8760e22042886d1ac7f02f89e23432c1c49f23e16cd30408961c41985710e1c86f08f19a3281f87f0e21e48508d24483)
x89_h2_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_34 : ClosedState 88 238 (0x10600000000000000000000, 0x2000000000000000c92a000000000000000000) :=
(br 61
(k 5 10 0x4591d10e1fc3484593e13e21c7d07710e2744f90603a20c9103a9121023b86b10613a1bc4189f1f485)
x89_h2_33)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_35 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000dbc2240810000000000000) :=
(br 61
(k 5 8 0x610ea26c3144388f0ea638308751e40b2718531340da1f8748b620c0c47908f1351f)
(k 8 15 0x950810f22486b1aa06b3c48385114c0b23c89519c434339060451942346b0b208614c8103508d14c3383a87f1749503a8793bc8f8810ba254833640e618c1d8ca0c62c85f01e4ef04a2987507212a0d43720c3110323e4448d8204631942f8590a61c446c6d90311f0da1fc3b12a4444443f8964187e0d62544686f0e614c1bc5d0e221c2444087110640c21c388b22284181248110e2443589547c5f1340d60ae2c9b221a0f22c87540c1065b8491020da254530ba8f81143ca222068d9070a6174164670c41c41c4258752046d82287910e2785903918c3f26c38c288810d90ce3285f04392a2986c8d61c4394338298673649b08d1c61b42346b0e21d4234811362c8328490b21c43683f88a17c8316c04b4641c43a86f07e3183390914cc30b61030de4085d0ea19419c7126c046289130721941943a87f26c888531cc1d4388228951cc6b0451b223e2f90320c8f))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_36 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000dbc2040810000000000000) :=
(br 69
(k 6 11 0x1b4228750f208a4a81143c9c60ae1b43385d26c590128510da2c8a608d2e46e8c512a3584a85d1021368f8be0591e42f9060ea1442c85d0c240c8f)
x89_h2_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_37 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000db82040810000000000000) :=
(br 78
(k 7 14 0x2287e0c43c83c8753642fc1f8be04d0be5c83c82506f0640885326c1f8b206d26c650438611343d8d60ea1e42c84d03f1b40a43184720447c888670f6329061c4062888d92064781fc3d8ca17c1846b06f0f6478810e21cc17c8311f1b2094149031645b)
x89_h2_36)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_38 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000db82040800000000000000) :=
(br 52
(k 7 15 0x8a1e41e4f307940c1944d86f0e622c79a3e3a41061c4631641e42f83893606a194388b23a83284f1161c4418951221d46b03198617c3282b891206418618de1c43982c8951163a86b11d07e1d4289364781948f19e3a426c6b08e3f81f83c86b47c7b08f0ea14c7985f0750da1bc590db0f6328288d61c49d)
x89_h2_37)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_39 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000db82040000000000000000) :=
(br 59
(k 7 18 0x12c368338b912a174bb0c10ce23c288b614c0be18448a324343a8f90754846303a9762443086f1c63582443b0aa184358f106b11e348e61c411c4681522e1e43691608a12c3a88d88b1228f9031b619e164631b241823d0f0c617c3a90206212a1d4610b206a174478d211e898228e206a174388f204523c1f82f9aa41c389024d83a84a86531c318e11ec164338830c21c4408369360c61ec378dd2ec9d)
x89_h2_38)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_40 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000db82000000000000000000) :=
(br 66
(k 6 12 0xfe5c8e90f91d22f81e45c8611ad1d2164446883a83187f4341383f0de3b86d86b23c0c65d8eb04f10e2990b0b61ac478e20f21161dc351a221623c67a4a06a3882f87113483)
x89_h2_39)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_41 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000cb82000000000000000000) :=
(br 84
(k 7 18 0x730de2348180920497e254268228b63286b0be3641e6888e104b49c40c2f8e61fc239060b6388798db1b24782c8610ea1e421c3591a4588884686123c3881a9064e83387b11e07945c1d8751162751109d102194d90d51be23d0326c09a1943d8710c62548f0b21d42383a8d6348308711020f64186b1160f623c6f81526c77)
x89_h2_40)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_42 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000cb02000000000000000000) :=
(br 79
(k 7 17 0x818d904518c19c3d8e616c3283d83f9031024a8650b69183c8911b22f86c8950f6358888470a62542f8750d63487110307145c4a9110f63b82ec2d8632fc6b87b2141ec7981f85b444818d90fe1e43488506b0e21fc8b87b12a3b8ba0358670f6919724583c83ca060e21b51109a05f3a45b06d0f28f8650e91a4204770f60f21682690b0e24285920c0b2194830be1c46c83d8831dca9)
x89_h2_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_43 : ClosedState 88 238 (0x10408000000000000000000, 0x2000000000000000cb00000000000000000000) :=
(br 73
(k 7 15 0xf67688d0690fe21c1a4b917c2383d835079174338ca0be11a5f8a611a22c6291708d10a1745c8c50c28e8d60f2244234378ef45c22c511c2176244631dc27c3683b8790f619c7098a0f62c90d06618e3581a9ae0ae344871c4174368351c205a2451701c8f619c388ca0ca0d40d45f18c19c8b89a06e424228d606349c4e8b20a63e44e90d1a24390606b13e628d70c320c27c8685d0e61843b8c31c4a9)
x89_h2_42)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_44 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db483ed000000000000000) :=
(br 58
(k 7 16 0x2f92203b204198349223086d03f0aa1a4194950da2442b8811cc14c2044887611e3484a8e633823c730aa1b4338d60be23c7a87324e1947b0811be0be3388f1dc45c2b86d0e624434c4892a1a45b0691020f623c610b6154338408da4d8329270b623c2f87313619c63)
(k 8 15 0x1b823c690ba2546705f922122338951362a8328390672446102f8652444a8b60930d21542e9221942449389b0ba02a348ce13611e3289118405a23c910912540d41e85f0ca23c6906517424c6116c7b04786512a3081b922122278488770911ec5b02492610c5981991e244671bc16c25423c9b18423c248ce3887091d24e2442542d8ee1221dc6901b8f616c2793612212226c7b0ce378da04242c2a8690931271c40a42d8651a48f04d8df46c478770d23f4950c50ce14c3841c8d6076084298ee1b619c8f12a4881a432a360d21f8478aa0ca4a8499220aa1221f89516c7b06505211e2a89505911e488de39806e9081b8aa0be1943789e34c910598334746284116c18a8d82f89b1241d85718449c7f8ce0b64742b8e607307a10c238d616c338710de17c1bc9b1b481))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_45 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db4836d000000000000000) :=
(br 67
(k 6 10 0x7b08f0f63a8770d509e0922b8511841846088f15425419927123194488358950aa2445119c3cc15c7503b12a154671222d85a8ed13612a1c45508a36823c4f21615473)
x89_h2_44)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_46 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db4836c000000000000000) :=
(br 60
(k 6 13 0x888108671dc11c3b83905d1fe2a8d30c64988386d0ce408248248e724c9b06b12611c2f89b0da2447b03685524c710391ba10c3090e0ae1441ac6706726c75)
x89_h2_45)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_47 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db4826c000000000000000) :=
(br 68
(k 5 8 0x4242782445f09121c24c4b1363380f4c70870812ec4d85548419c379222d81743d92641c1ac6704f15c79)
x89_h2_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_48 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db48268000000000000000) :=
(br 62
(k 5 8 0x24e21c4d86519c05f2044389b19c6d04d88119c928e605f0d61c4671fa24c79)
x89_h2_47)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_49 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db48260000000000000000) :=
(br 63
(k 7 16 0x1222363040f2498690ce3d83b0b63283687b02a3141d8628ce3581ec4106b0923385706b0961ec6d04924c95024a360923385d0249261a47e8f51ec9b0570da092498e216626c348670e23a818448a4a24c244550762544d88b8ff1361d4691dc15c6a8530e210426c3288719c3d91207509e5d90b0861843987112626c7d)
x89_h2_48)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_50 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db08260000000000000000) :=
(br 78
(k 8 17 0x6706b05f23c751210ca06510c0c85508e338818610762d8ee17e19c358238630e2498f212635c5c8751b41dc0dcfd0be19c0e2338d60a4498fa06524c23c3d0931440a875049a361a4630698150ee8d8b61e41ac7d1cc24c658770bb0e6898331ea07324c3e8370ce3287906716c7b0d30fa42c2a82a8c64383b8570fa0aa11c670e61ac1cc710470f23683381d16c1c4238551a41e47b2042443a82b8531cc3c90709119c1543888f20e19c7b0470e2408498da1263e8de03b08e1943b8932cc3e8b90931c47f)
x89_h2_49)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_51 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db08240000000000000000) :=
(br 65
(k 7 13 0x490430b905a2d8238630e21143789b13c6d10319a03213c5b1e40ca1c48f06b09a15c5b05e1d4248e622e42411c5b0c60b63888b85311e3986f0813449d08d89d12410c4103b09642c630ea23626c3881e8a61d45b034a36174288711ac7f0790da2747d)
x89_h2_50)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_52 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db08200000000000000000) :=
(br 66
(k 7 18 0x5f0820811341a87b1668e91119605b4a48982d07e33c054198e62523c88e8a22520fc630631962fc7505516a344871c41448191312606e13c4e8e21cc8f11d08e11e2885b0de1e47710b0a61c41f87f0520e42084e8430fe0be338191a40c42783707f42c610f63e87e90f19a4241e46722a4841e45b09e2424247d1070fa3d8338571fc8903e9a61fc0ec3f91b11e12c7304b0be1e45b07d1ec83)
x89_h2_51)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_53 : ClosedState 88 238 (0x10480000000000000000000, 0x2000000000000000db08000000000000000000) :=
(br 69
(k 7 13 0x1130e602a8da24c338d69190b22224e44c17c510e64783f8730de0ba13c208d21d43c83486f1b49b06487f49c2d4238520cc2889b1721363c8fa0754141f8790be21e4d810d130be26c2d8d21361e46b0aa21211c379020d63547f22449c1d43786924a0963190a0792146683d16c2143c8691021d4248e618a11c0b2248ba0b4408da21646c7f05f27483)
x89_h2_52)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_54 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db8e12e000000000000000) :=
(br 57
(k 6 14 0x1491618a1ac3091a0a2124458da0ce23c650468a20c4348612743a84e8650d21d41f82344519c6308b1e41b40fc8d10123c338631dc388308750da23c8e879164124298c10631c481)
(k 8 19 0xaa1748b037184278228ce1b222c5b1bc23c438d60478ba21c308e51bc0b2478c11ac9d08f0761042344786f19c47c738f52742d8551c423c338870550ce2747119440c8b8659112423642d8b231432c1f85b21c0b26490f22c7902088d85d1ac15c590ce458650e2348208590d21aa404388871e44784784106a1341f8590ba1c432887154144208691161e46108b0d21e46703c8c136423c438aa1a43593a0b21e46088708d154358b63b85d88f06922c0de458611140de2348b0c212c5f1171b648c16c5911507a3346509214c7908b0774341683f1ae47c2f8388d621c17c632748105f10e34c5d82f9021023081b8aa0be2d83b8ce05e1ac4085922c21c8885d0ce3c8ea2063643940f52922e408670490ce14c2e9161c405c3387285d0f20cc8b1dc1c4339c22061e4468d90ee3582a8338d630410c7121c0d640c248550a6468729162c82085c8691022485d0e214c611251be14c2e8fd1d46d))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_55 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db8e12a000000000000000) :=
(br 62
(k 6 13 0x4300706e13c6107124a3384942ea42434718370863c86c83c88f3248b1250ce14c1ac5d11e0a62045902907e204478e2398068f500d35c2583d0b20d61143b85919c458b60c50a611d251c622c6d0cb09d23c75)
x89_h2_54)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_56 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db8e10a000000000000000) :=
(br 65
(k 7 16 0x15c2f863144082338531b417c12c5b07e19c790871162480fd17174116368868f22749384f06d16c590298da2742744f0b215c1342b89d16c21c2c8ce3283383708613c4e88b12508e3683285713a22c5b1f449c1746d07a12445c3e85719c0fc2b85f16c690f107e2dc3682c88714c249020771b4334670630fa2789d09d16c7103c8fa1c4628678b23984943b8fd034174328921c475)
x89_h2_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_57 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db8e00a000000000000000) :=
(br 68
(k 6 11 0x3597633468810c6f8b21ac790cb1be1746483e8f23ac23c2fa1e458458290f21ac5b0570ce23c5505924234422c6990215473)
x89_h2_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_58 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db8e002000000000000000) :=
(br 63
(k 7 18 0x3f04519c3b86288f069174339be22620cd51820a636814cfd089062338f211e3883485508a1741e46f0e28d82e8790da1c419c690ea0ba1c44b11e15c174388ee2f86105d0670ea0d4771de1124786d06d1c4650479161d47d06a87723c114368ce0ee3893a071354870df23609615c3291e1c481)
x89_h2_57)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_59 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db8a002000000000000000) :=
(br 74
(k 7 14 0x1b8530fa1c41f437c8788a22a37c5f22c22c1f445a36308258711121a20c4348630b22248b1822361c46119c1a49086088b1841ac3888919c3b8aa0ba106709151160a62f8da1821dc1f8248753f43f41f87717446c6f8fd19c184711fc22c1a43a87d3d414c6f037a3e338570e240473)
x89_h2_58)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_60 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db88002000000000000000) :=
(br 73
(k 7 21 0x478710d621c00a13c6f0d621c2c8650630b23884791b0e22345f19c10e3785d0e22a82246f0ca1ac4387116c3bc6d8631840ec0341385b13c2c8490c63c83385f0670ba378da0e221c20c318872ec9508f13a0923c8d212319c274550871e42542f8590663084385d1b47708f03f17446c318ce1241ac688e20b28884692a3986a8350ce13a1843291e0361cc4a8611c4384478ba3f87d)
x89_h2_59)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_61 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000db88000000000000000000) :=
(br 61
(k 7 12 0x304448ce09e19c3b86909524c6d06d1663943a86b1023c82f8930620d624c79102126368c20431ac3383b8871b410c811a24e81f8498aa2044a8658691263c90f0531024e8348931b47300e89522e4984087e0c417c3a8d23f47f07709e19c7584e8871b47d)
x89_h2_60)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_62 : ClosedState 88 238 (0x10420000000000000000000, 0x2000000000000000cb88000000000000000000) :=
(br 84
(k 7 18 0xbf0ae11c2f8670de4487d0570ce17c3c8ea11233c498e61210ce8c8d11264180f23a8ce15c1246f12645424c5f1ec24c6f87b07133c1d47d0d63b824c450f63f4358891fc47c6c83a8ce1c43b87b21c0be6787710e1fc8b08706e13c0dc278870d4248530490a6224fd05f1126f82285f1c410c398f60be3f9020c21542c81d0870e64481289304616c378191c419c0f0710a24743b86b1a43286b85f20424c7f0fa0de1649391d1ec8f)
x89_h2_61)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_63 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac8ac040000000000000) :=
(br 59
(k 7 19 0x670aa194398458790e6918234238f21842a8590ce948e10e10e64488a8790fc8e83c8610e622c2d0470f21de33a2e08d08e949170724882443c88922c19c5f0e218614c5d14431c3043d89e1162a87311508a4a4670c23588b8e10d60f21cc712740f22751d21a19c63)
(k 8 18 0x458650d922a22c15c651e442822c550b2134224790ae1945b07b03289e5f85f0ae2e8458850be30813c3288b1e46302251d08e17c370910a622a2442a97e15c2f89e18431c2b90a09e11c2b85f1122d88b1ac09e0dc6b85b1163581188b0864481ec490ef0d64588d8aa16c308b208b2361163190a154468448b61845f0ca11217c318652446f07688b2345983151523e1644584f0c6449290ca17c4a42c8451ac6708b8510ce11c890be1e415c3d85f0de3284591b18219c591150de0a6174448b622c6b08b08b17c338c63481f8328ae11c164328de1ec428378851722f84283384f1ec8e8791ac9d0709120c61bc338b211a1651503f0ba31c428d6398848571151e44543793a0b2224318ce22a18c638e622a0744843b252164318b60c10e62c83b08a0ae19c631844842a83787b0f23087317471))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_64 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac8ac000000000000000) :=
(br 54
(k 6 11 0x570de19c650630654a45f06314c13c2b8d70ce17c738d60910b28b86a8530ce268ee21a1dc399150ce3883385f0a61c43b9a20671942f86b05f0ae1dc868731c49d)
x89_h2_63)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_65 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac8a8000000000000000) :=
(br 62
(k 4 8 0x732141cc9d0c20e63686886d16c5f0648ee17c8b)
x89_h2_64)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_66 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac828000000000000000) :=
(br 67
(k 6 17 0x1bc35857214214510510821242c89118c1f4318b60851f43786b0c64e83b8aa1161ac1646f0ee3082c87722e3c81e449194304248851b4304358851cc154319171a23383391206d12419c850671845d87319a48471)
x89_h2_65)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_67 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac820000000000000000) :=
(br 63
(k 6 10 0x17613c488438b90852fc738608ae2f8314748611ec2745d0ce3288d88505f3a410a2f8171747d03f0210962445302117612c6704b05e19c5d1dc11c6384517208a2e8730c206a1947702127471)
x89_h2_66)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_68 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac800000000000000000) :=
(br 65
(k 6 14 0xe42985f1ae0da234388850fa4842245b03f35d1d048a3606e10c9d1bc3d4668ce11706e19c6d117274488ee0533cc4284289d1c43388fa363f82483f0a60860dc3e8f2092368248532743344489d1223382986716c87)
x89_h2_67)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_69 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dbac000000000000000000) :=
(br 71
(k 7 14 0x8785f0431241ec8a8aa13c9d0124c721e8a82493a0d28d85f19c18c0e4358590e21a46723630417c9d1cc35c608db0ce23a1647307313a318b60730d61dc43a1e4742c823432a1e3385f18419c19d0f08617c2483191d1b63982485f1840fc4484d0fa2e8448fb2162d90a1d6114248550ba1941f4850249d62146904f46c308688450ee184074730ca388048311ec7f)
x89_h2_68)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_70 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000dba8000000000000000000) :=
(br 74
(k 7 13 0xc707721c3791601e4244588708b18c6d08f22a11e2e86d19c07e1dc43a2223622c5d11b0aa3885311e0e21bc438ce3087d9150da0ae0fc30863474438338de398798248248731b4124551068d82a88b1741b44688319c4246c91e1841747d9091c446c2e8711ec7f)
x89_h2_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_71 : ClosedState 88 238 (0x10402000000000000000000, 0x2000000000000000cba8000000000000000000) :=
(br 84
(k 8 18 0x1cc8282488b19c8682691718e1164486b1dc3246b8910ca20a1448912a12222c6b1bc2243987b06b12a378770ba3545f0d721a2d82b86f06d16c338338ee1cc710c611617c1bc712140ee768cd0da41817c6705f4244442d87346c8f03c96611e2284787345c638458c63f823d071a21b44487721c1341dc3882a1643283b8710d60e8808830fc1dc2f87f10e23c350c719620c3108f0ee1486583886b0740a8830841dc2f8650331c421c8301423c358770449d)
x89_h2_70)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_72 : ClosedState 88 238 (0x10440000000000000000000, 0x2000000000000000cbaa0a2000000000000000) :=
(br 63
(k 7 14 0x1a43385b08b1662f8948fb0963b8458d31661e47d0430b60ec650b308d22c530910a62fc4684888f1943b8c6045144348550820548e8428791f4104328771b46b0850fa23c8f87708f0a2195230d239819c8b91d2cc238772041b43b8730430ee428e21f612c2d80c8c60e92146b07610a4783e88f22ca9)
(k 8 17 0xde408268712144888e8fa0c619c102484cb1c62d81f4811523a4468e61f22346b0790fa2348502c8672045485491a152428912cc14c34867902244204658488e62145d87d1525ba523b819c378299720ae1bc27a462c88a8dd08a1ea5c86f1ac0ce229151f4244549230fa2f82281c8591524683386b0fa1a52705b0de2f82b86d1528980a847066444731dc8b03f0de0850fa1bc218a212430847072688114730de1743288d053226234770d216e4942a8631d4590530fa30c658630b621445875434116378228ce19422c7d0d21dc571172260d21bc228aa384468278c60746b0c109212c3941d8c20d22d82a8691cc358e204b4a42982285f16c3182f8e60e21dc3981d1ac17c8b2a48f))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_73 : ClosedState 88 238 (0x10440000000000000000000, 0x2000000000000000cbaa082000000000000000) :=
(br 65
(k 7 14 0xa60fc3591e1fc2486f02683f23c378b222823c2082f48c2487386f0ce23c1f85b164344511222f811c318ce17c3f8f216614c5d8368713bc1c46f04522c7702b8d74747e90d1ce22c678358de1a218c388ee4080ccf50ae1c43d42b8ca1a23e8630de464a9)
x89_h2_72)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_74 : ClosedState 88 238 (0x10440000000000000000000, 0x2000000000000000cbaa002000000000000000) :=
(br 67
(k 7 15 0x2420431dc10c590be45823cf306534c3a45916c1022451d08b48c3e86511e1222042c8ee3587986b0ca1dc478a60911644786b0ca1dc6310922223c8e8651cc10214c590ee1cc19c651e42443b8bb0674841f85311e23a23c48a22434830298671f43b88307e23ca9)
x89_h2_73)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_75 : ClosedState 88 238 (0x10440000000000000000000, 0x2000000000000000cbaa000000000000000000) :=
(br 61
(k 7 15 0x570de17d291961963881b52504d0e2908d62523288b8b70c90de918710711947704f0851162f8650de3e86586b23c0fc468bb16e22c2183b05f0de479520530be5c88f0e23f83a5230c2082184630e62443c8a921c1ae21c478be1e483)
x89_h2_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_76 : ClosedState 88 238 (0x10400002000000000000000, 0x2000000000000000cbea044810200000000000) :=
(br 84
(k 6 12 0x12524207e4687f1ea07e1fc2985f1ea4887986307e1fc7a9020ae05732cb71111bc7a9060711221d4f519a1b4871161ea17c188b71664446591e0520fc468870ca11a21c1f8478ca1bcc702a17c95)
(k 8 16 0xb70ca1767a8b30650790ce18c590c41f89089a0f21340f208ccb09a33832c810aa14c7307e448468cb0e508615c1f912252358f50be4881f88911a3f80f22352132c0da2486709e888788e50ce1fcf50b51a20e27684f0be1fc6686d4541fc2986b06b1642f8f52440c22446b0a617c8881d517194388890fc8707905f0f21b84f0863d432c7a8448f217c6720c1b407937ccb0ba47c3f91211211a0de1e523112658b21122685f1ea4584383706519c2787f0f507e3791f01e82909e1fcbf0399da3f42787f2341fc1f82585d22c358de07e1fc7a8751951507f0ce20c4584587f0e61951f17c95035835843164910fe1ca3441884d196164730910d62043f8730b92221cd150be308759150be4582187f09e1b63988b2548f))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_77 : ClosedState 88 238 (0x10400002000000000000000, 0x2000000000000000cbea044810000000000000) :=
(br 45
(k 7 14 0x2423883c8671642f8650fe2464589088b0a61bc3f91207f2242f9220572444490620a1543f8530cd07e3285f1164384491b0e21944085907f0a61c41c8209028a89108b11a0dc378be4a8458d50a64442442c86121c1fc3923c0fe448b712220c4588711e254a9)
x89_h2_76)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_78 : ClosedState 88 238 (0x10400002000000000000000, 0x2000000000000000cbea044800000000000000) :=
(br 52
(k 6 12 0xc70de1646b09a17c17c17c67086448379150fe1e42f9161661943886b2a40ce8a85f2540ce3d45f0f241822d192222a41bd1502217c8f)
x89_h2_77)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_79 : ClosedState 88 238 (0x10400002000000000000000, 0x2000000000000000cbea044000000000000000) :=
(br 59
(k 7 12 0x3688f0c211e1845b11206246c308ce10e1b4468448870ea235150be4581d82383311a8a85f24417c448650670c64688711611a2245b11523ca904f0c116c3388920c1bc3688311e06210c9111502217c5506519c17c5b03213c9506703645c17c2d10611e1f8308a90ce3189506111e13c448a91ac81)
x89_h2_78)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_80 : ClosedState 88 238 (0x10400002000000000000000, 0x2000000000000000cbea004000000000000000) :=
(br 66
(k 7 15 0x3496e0ce0dc2784e0fc2b86f0690ce1747f05707e3191223a0630ae9184d2165c87091222c5f0138814a47d8e1044a521f8918c63b89188906f23e235290ea1341e42f87718c3d47f1ac1722f8770ff1ac8708e8ea1120ce6186f1ac83)
x89_h2_79)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_81 : ClosedState 88 238 (0x10400002000000000000000, 0x2000000000000000cbea000000000000000000) :=
(br 62
(k 7 15 0x2a45b09e1cc338309050ce2a43b863484948234a91e21b417c5b08613c3992a09a0fc14c1f8e613c3485b0ee10c8908b8a946c4491e09e2543688f20c0d60e44a85919c19c5b08f2a43690e11e3742785f22c11c0fc3ba3a1bc278571150863583585709a0a45f05f18485)
x89_h2_80)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_82 : ClosedState 88 238 (0x10400800000000000000000, 0x2000000000000000dbea202000000000000000) :=
(br 65
(k 6 14 0x8d0ca1d47f06b0ca18c910b20ea254488920be2788c82688a1f42f8ce1d22443285916c1142e8898291443e9230721222490a18216c3f8e20850d62285f03588a17c5b1a40be3382988d0ca2d84309213c81)
(k 8 18 0xbe0863b96618c18c4f025a3218cc324408a2049484b30c1d46308712a46c3196607518c619223382582f85708a0ea3b8439022191518e1662046589e1ea1122184d10e08a2b8ce42821c8502a88d19c4298618c278a60390951543192218e4284889e10203c048450912022c89519c6b04523649c0e4378872445a8448530d2428428db11232c488d62d86191b0672365a8c10e508215c279110760ea17c24886428598b60b62982c92509e19c3a8c604b10c1d8630a613c2d8618ce07214c438b2488228258672044a8338b2358c20751b6728228d61821a435a3a09136c21d1d2542362443389536c591cc0530c63444a8ea16c198ce2360ea338c221a1148521212a22419c448b2214731f43648f81b0761b22d818c6714c3b83e90a04512a2043b8850854a4430451022545304283602c328c612cc30690ca3143e89509510a8e8609223985c88d06a03a2048ca3a314338411ac7f))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_83 : ClosedState 88 238 (0x10400800000000000000000, 0x2000000000000000dbea002000000000000000) :=
(br 69
(k 7 18 0xea0ea0ea8a85b05107a378d20ea2a83a89a0ea0ae1541c8d218c338b20721222f8630de1a45d0450be1543485d14c1543a85d12a1a4898ee12a1143a82c8954542445f1ac40c12a8c8d614c3b8e607530c4887a89617c3988786f0d61651318419c3f85722e35417c2da1e19a394848d6448184289ca106878228d6428638832062143cd270b63ac7d0450be1bc81)
x89_h2_82)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_84 : ClosedState 88 238 (0x10400800000000000000000, 0x2000000000000000cbea002000000000000000) :=
(br 84
(k 6 13 0x2341e8eb2360654a48892221e254128b60660ec88996252204db0448db2146c9030ee3182191512a0ce8b8890211223f8611cc11a184449b6424658808cb1cc6b0450be444659160570fe1ac450be47483)
x89_h2_83)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_85 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000dbeaa4fc00000000000000) :=
(br 54
(k 6 12 0x43124488670d62523882486703f1c42185b1070ce35a2a0e21bc1d88307e11c268550d62283583b0c6122418418b60ce8f87117c1a60ec5986319410c238e21bc114830bf1ac81)
(k 8 16 0x9e2048d86b0650a210c2585311a2042c8de24a318218418530be1ac8d03f2240e22191708a408218b21944446c83f09a0de1951f2541124a8810ae10c258630951961646b2446704f06b2440b446889089244671540ce2588f8d908a2422442a8b223e4a8d60951a23383712213c531210a6218235110621ac6c91f1223188d85512a2cc258670c60c62344f12210c6f0148d612c2785308618c8118449c2c89512211208a4a89119c0ce2451d21a17c2044d0912346509e2224846f1210b21944888d18c1248d8530c6308b60a60d6268488f71b209c2d8a20670d6488b2154364124338452cc2788b86f1646882783f0a62d8ca07e0671942c96e304298c22361548e8e20894742241f86b0a62d8d904519c08a888ae4083886518c4742786f25473))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_86 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000dbeaa4f400000000000000) :=
(br 59
(k 5 11 0x2541cc3099616c408488d603f0a618c9124e22e3981a85512a358610b70e20fc308430b6254358da8d889)
x89_h2_85)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_87 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000dbeaa4f000000000000000) :=
(br 58
(k 6 16 0x3bc1a8710ce42c3088d867374168338c10ae668928910bc374224670fc2782dc38a36112338551bc19c418be23612a248671b43d50d)
x89_h2_86)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_88 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000dbeaa4e000000000000000) :=
(br 60
(k 6 10 0x24616c0f41385b22419c4085714c2f80fd1d0ae43418c2483f1b415c4486716c6508d02906a1948ba363b8224cb0ee0ae298271c448c8b84f1da33c1146d0be43483)
x89_h2_87)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_89 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000dbeaa4a000000000000000) :=
(br 62
(k 6 12 0x1150d60860861646146c4549384083f1ce698390b22243c84319c0fc05c1084346c0b4218ce0ce378da0830ea8d81684319c5b)
x89_h2_88)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_90 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000dbeaa42000000000000000) :=
(br 63
(k 6 11 0x15c468950fa6c8e71ea1ce3d43d4451b22346b01d8951ac448b61b20d4298c6112182102254448b6358530e236473)
x89_h2_89)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_91 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000cbeaa42000000000000000) :=
(br 84
(k 6 14 0x5b8c120e47c35835a3a18c1bc0d4d50950761ac6748486840a521e60ce26a4a1060c61b437837124254670d61f4d911b09214c234448ce39c5b06b06f1d24541847346c77)
x89_h2_90)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_92 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000cbea842000000000000000) :=
(br 69
(k 6 12 0x1d41d44888d08d104318d608d1b41d8510ce15c5906d0412342b8671a241c9509511a39c8f85b1ea2f83c85312a0591b41c8610ea0da4689546c770468ce1d47d0e712a3d4a9)
x89_h2_91)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_93 : ClosedState 88 238 (0x10400080000000000000000, 0x2000000000000000cbea802000000000000000) :=
(br 66
(k 7 15 0x2d88b0bf1163182cd2909613c1d8630e6234828551c419a19c3fa524545303084948c1484b036a46474630b31521fc4108d04e0ec318c7152388d60d62044842b8532346691d0da3b86b8292521a60ec7f0960fc104288b614c0c6308390821dc6b1160ee15c718d12a47d)
x89_h2_92)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_94 : ClosedState 88 238 (0x10400200000000000000000, 0x2000000000000000dbee88e000000000000000) :=
(br 68
(k 7 16 0xfd0d21ba2985b0cd0d20f46b00e84713c2884b0b61346f07908a2b8124428d615c214690a68686e83a87710a6187585b1a410c248551ac1e81f86b14c5d0c70d6338128dd21a1743ac3f0961cc630214c3464348530c6154124338d62f80ec398d20f41c8338d60ce20c238a60ce2a8b208a17c3790d0671ac81)
(k 8 16 0x3744688e0dc2048689e09141c428ae0512ec64875122378249231724a4670204488de228790268350c62e42088a3390603397615c4880742797619c488d69483c84520c5302386f12236c2ba2e0ec4a42b8a20ae11c6d0450de4183486125220c358ce2c82b8b90d637c6381a8b30d614d2306d11a1e41f8810a63f48308319c1ce418911bc5f0184288672e462a4607215c2a85d06f1a4308820721841e4570e51442908511a11a9489a06911a748d10790cc1344b0d41e4378410b60ba15c2691a8b83c88b9863bc2985111c17c1cc2883946c31c3986919c5905912219c0f2068210d216416c6745c19c4286d48c6b03b02386f10433a2a45c418571d477))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_95 : ClosedState 88 238 (0x10400200000000000000000, 0x2000000000000000dbee88a000000000000000) :=
(br 62
(k 7 20 0x2ec510bb0662984d0b606616c1f8ba03b1742d86b2347707721a278370630a2234470f704a1b4428369762b83d10d22a2f823431a421ac228570da3383cc0b90a0fc2987983f0a62e86712c2ec0f28888d14c3cc2f8ba08a17c671641fa4943699e3b4830ea08a17c81)
x89_h2_94)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_96 : ClosedState 88 238 (0x10400200000000000000000, 0x2000000000000000dbee882000000000000000) :=
(br 63
(k 7 15 0x598b9082344234748d51821242e8468ce35848d251231068d82103a8a212c2a8610da2346702d1747706b06b1744706b12220c530468920c615c5318218a1443685717412c6717c1dc1e46f8550929282f8ce18a2e819cbb0f23242e88314c8900ba4a0fc648448a61742242107a0be258468470a617c184448d6338750e920c7d)
x89_h2_95)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_97 : ClosedState 88 238 (0x10400200000000000000000, 0x2000000000000000dbea882000000000000000) :=
(br 74
(k 7 17 0x4517411c2785708a308550b20ea2245b03e8b61122e8550c23b8208510ee1f46a8be236244838892321742c8d601f85b2dd1508e15c2f8da04518e5b8df0910a283846a360c22442443a8da1440ec591746f0450be0fc2d8cb222318759130b615c1446f05117c690571923743182c8632342344b1fe11a20c5f19c1bc3b86f86717c73)
x89_h2_96)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_98 : ClosedState 88 238 (0x10400200000000000000000, 0x2000000000000000cbea882000000000000000) :=
(br 84
(k 6 10 0x954944502c8854941128699e39c374428ee3c82c8910ce1dc5f06b1060f2448428be1dc17c951bc39c244670790fa798e919e2cc7f)
x89_h2_97)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_99 : ClosedState 88 238 (0x10400020000000000000000, 0x2000000000000000cbeea82000000000000000) :=
(br 84
(k 6 12 0xf524a11c3383684d1dc2783a87717c39c388de1ae11c1e4238ce0f23b8318770a619c5f0671bc14c194428ce3f9120c110a9481684f1f415c1f8b21ac3191a0ae4742f8770fe1bc2c84318a3941141985f19c91)
(k 8 18 0xca3b91d08e494bb1d640c6984f05f09e3581ac3e88a0a22043b8be3982b8cf09e17c5b12523215c0fc6f0b218c670fe0cb0de2487107e14c0a22f8ce06e11c2f8318ca07e1ac4f03f0d62c8431e42ec3b88586b19c1f8530e23f83b85f0ce1fc738b64488e88e86d424114708cf1c4474278670ee1c88f84f01d1b4474771fc4748685b0ce13c13c5f0de23a3448c8fe3183387f07f18c378d611c1c41b8470ce0fc378c30ee1761ac1cc5b0923fa5217e0e2678472521ac124728c64681b47f0b61cc3386f08e06e11c279f238c2f8fa0751123f83e9210d611c6703b1b40da3e82f8ea01c730311e41fc4907709a11a1d86d0c60f23a8b69290a10310a2b80fc791d28e8428d92424045f11d19c0e47682d86718c43d171dc11c2b8448790ca3b84f0c63f819d170891ac1cc278670ee2c8de0450de888673142ec12c2f91716c8183390a1f20e48b8891cc1123b8630823147f49491))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_100 : ClosedState 88 238 (0x10400020000000000000000, 0x2000000000000000cbeaa82000000000000000) :=
(br 74
(k 6 11 0x371a61ce1dc1b8e60e61227085f1b40be7984905f2324751b07e4944948d88914c7f11d0be4945b11d0be0dc2b8770de1fca907311a0ae18c949251141b45489117c67)
x89_h2_99)

set_option maxHeartbeats 8000000 in
private theorem x89_h2_101 : ClosedState 88 238 (0x10400008000000000000000, 0x2000000000000000cbeaaa2000000000000000) :=
(br 74
(k 7 16 0xe2024178a610c258948e924212c388b60ca0fc4687718c184388e61ea4a4468d603d0da154bb0ba42c3087146419c59a3a0c21dc7084b07616c358732420ee319220e62dc3b83f0a617e18c598ce1c48908d08e414108770491ac1bc4698a11a1dc6708211a2b91d2044848e8630d64a4a9)
(k 8 16 0x1dc1f4bb0490ba14c90a0605b48c0545486a0a412c2d88234410c6891907612c7112914c484470bb07612c15c5b1230ae318ee1720cc12d1911d0b61bc631a6424948fa05d4741d8770f507210467152042104548258631841d8fa3581dcb90d61c41481e84b1f4548e64282f8630b614c1f82ecb707e14c248554944a48c92105f204928490d6338258430631761542186b2dc2983f0a91d63390b174174328450651cc16ca91c419c1ccbb0430a67d83e87612c1ac5b0b742c852244a48e8f511b07e174338d614c3f42785308518c2e8671524482245708219c548be0a60cc1d84b0c60a62146b0851cc19c891dc91))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_102 : ClosedState 88 238 (0x10400000000000000000000, 0x2000000000000000cbeaaa2000000000000000) :=
(br 63
x89_h2_101
(k 8 15 0x11f22224a1d47d06f22246816c65a4a4883883a8be1ac0be9289a0890d63c8fa4289501984719c0c42a82f0b219c138f20f319c2c8890f22ec8d0358ce0bc5d84b0358ce448338ea4289083b09614c1e4328590ce398339120b612c750c64882f881059154188850811761ac8d122548224670c22445492a0291e42a8310790b6154368a90b24681ac2d8ea24216c338fa4283c8850aa19c912cc0523c83108615440c6c83f0d61542390a0d62ec8d1030a61a4a90790ce408268a90b2234728530f209a19467244096338188590863c86584b0d6398119520f21542d86d1522042c91a0f23042a86b0630a2338750bf1521348121449c7f8cd21a47415c5491a0a636885244b74a477))

set_option maxHeartbeats 8000000 in
private theorem x89_h2_103 : ClosedState 88 238 (0x10400000000000000000000, 0x2000000000000000cbeaa82000000000000000) :=
(br 65
x89_h2_100
x89_h2_102)

set_option maxHeartbeats 8000000 in
private theorem x89_h2 : ClosedState 88 238 (0x10400000000000000000000, 0x20000000000000004000000000000000000000) :=
(br 83
(br 77
(k 8 19 0x9213c1dc38875106224670468711120e86716c1ec038c209510616c2505209c0e98221e21c1f85f1be11220c1643b08a1b84f0df09e4f81a8650ba13c7711d11a4443b84689304a038b62020444f8ce3c82c88d1261ec3a83d8d921c33c5512a09e19c2d84304e0f63c8d611c6d02905924c3d8551121ac4a8e607a14c3487909f1b41a4890550d63a83a85920c3046992a458184b50b63ac2544189f22c22c4f8e60ce368fa06b10e2982e87e0620bc7e8ce30427c710311ec7f04f8da10e4583887b0c6398438750e23f84386307e27c2486d0a620c0f4368ca1ec7920446c1350303ca2e164828754443f4d90b60a23481751f21a1643a86b1dc97)
(br 75
(k 8 19 0x3498616c3789306322e24c708089423b83389111e1bc19c9311a3583282992a1a423c6b08f2847304d0c21a424c6b0ca2847b0952461a424ca10fe368209110921844883d88f284750a11d61ac19c931c41b43b8750931ec24c7106d0ee488a116422214c328f61c47904986a0e223d0d10b0e2268650931ec1fc4794241834863142142164348ee1423985088d1ac2846d0ea20c3c9160be0c63042487112a618eb071182124730a620c3d82c9161e4810570e908e23c4d046a4642d0d0350d624c710cf2842446f21405e2e81285914c194378e202f1e47b06523c34c419220960ec3088d24c4041950d1ba1f86e8590de1943d06d0a21a41142f8110bc950db0c61ac3d82884d0be1bc1b28409a2085f0a212a468650dcaf)
(br 87
(k 8 17 0x3443890d19e0710946f0ae1341ec398831f4394164cb1b61ec1e4812340ec124630ea0f22142989e236214178ee4381ed0f1921f44446f82f1fa14c3d8b205e3a88382f10a4191609219c428248651028891220608d18c2ca2621e21c7311208a30c8323c08b41c8d84a06c0861283b05e22c33a2205e20c45867174134850890ba1942691e4883987d11610e23438a0e0b21b47b02f1124283180f23c3ec2e8710e68d8438631166a92608b11c8e87d0a20e618c388488ba088868510470ce1c46f07123416c378e61dc4487f0949504309a0ba1642a80d8a60862881b89e0b620c3d88b0fc254438960be22c4083711c1842c85d1061d84a0ce079012128112144501f843112128338830bc1b8920921f22d88b0c22087e8530c31160dc128f623c0440d8ba0fa21c850f419c3d82b87d10e4288f03d84a6f8fd0e4a1)
(br 74
(k 7 15 0x16c3589304f0b64881c51d13e14c2b8388fa1fa3144891e398178911660c4448211260660bc7319c39c5087d0530ba398508ee0ee31c338e212207e34c48a361248706721e468da08d16c448310478b61c46f8e61dc0fc298b32840da14c339a60849f1fc23c8984787a0be1dc3986911e648910c612c15c928d10c624c6700501e2c8208590c61dc7507f0ce449160931921d436916116284788e6182284670a11fc7b)
x89_h2_8))))
(br 80
(br 87
x89_h2_9
(br 75
x89_h2_11
(br 79
x89_h2_12
x89_h2_18)))
(br 87
(br 81
(k 8 18 0x3486d3142f8d103d21c3445a82f89206517c08c451541142c8f24482c83d859224438fa11247c438fb0ee35c7f0870770d64490203fa16688590e221a4487b24a4181fcd10ee1a21ec830fa08e1f46b9124286282c87120c164408fa1024491a06310e688728ae1ac2147f0d116410e6890247831c8698a0f64183b859224478369ae0426e9220830e21783f05a0e40e41443c8890b40e4358890bc490690fe202408860d6082388651122a81c8c5112102118b60c210a218490aa02a2d8760cb1a235c019121f43f4830f40890550908a1041c83d0ca1bc7f8e107910a418828810fe1786e4f81143185923c0fe6882c86323c710d711e448458fa498234090ca20c2883287d0f61c41508d1061e42d88107d0f6344150b4122299030d60d61dc3887d2043f8420211f42f86510623c3d04505a08427c3b9c23546e86e0f61a220c1507b06e108dd0e49d)
x89_h2_26)
(br 81
(br 75
(k 7 17 0x2f81b48d0e61fc3a87b0f22061648f9021a49b0390810a65c86d8630da2049b1941a40ba7192638816c3f86d2e46c82687b0b64d8710d2358368650d209b04a2f8c61363c87509b1ac1ac6880a936548319222047705f2221e42287105f0fe27ca910309a298228531a42ec228530f63b9060820ea244d91231228f88189a4443488a8e108a3b91e0b909a4187711e10485)
(br 77
(k 8 22 0xc10aa05123c4488708914c2a8e205308e4682a8e21741f8de1b21743891f0512746b07110e32823c2a9122743886f1a419c2f83086b13a378691e41e43881f93a089434378c51a47f02707908215c8b0871122c89086b18c750711861a48c87f0aa1ac6d08f0d21d44483f0891ac1c4448fe1e47303a91e22c3682a93a30c1f9190f20b223c6905108218c3c8d6061374628d10e23f8ee0770fc6c9031170ee3f83683fa2e1446906d0b221c7520c2343288488a06f1643287f1e41e44e8ee4083286590311e094890ee0541e43790220c4387f0dd1c63fc8b2a40f4459030631dc3846d06d3441e4890631a222c3b93a0da418229020822248186d0ee1c47f08b1c6548fa22a0542f81d13a1fc7b)
(br 73
(k 8 20 0x458a908f0ca4742e86106527c7702886113e244672363980e48f1121548d0338c212417c4f9520ce2a8e20be1524784493e0f43985d1a411a27c8923a23c194448551cc0dc2a84713e3b83b8a90e617469055152234711ac1941946b1720aa388691bc4148683093e17c8e8338551c422c858c63683b91d0710d6378828a90c64f8f213e2243588f2141941f88f08f1ac0fc150ee0de144478e120a18c712740a21844e86910a4784e8790ca22c7706113e274711fc09645845912116384198e727c7d0890ca09f45c5a8d618e27c710ee18417c4f86b1f47b)
x89_h2_34)))
(br 75
x89_h2_43
(br 79
(br 84
(k 8 19 0x1ec194bf10a07e4446c90910e478479170f61843a8590f221c7103a9021c43c88711e3584891722221c3c88511e3b8194489961ec3989d11e378228478d6458388770c21944388b0ea1e435403c8f0e24083086b1ec9b02f87a49c2746f067194398751361363c81b91621c7d0710ee26c428fe0ea11e3283a93611e10c298f618c19c6b08b1ca10c6f0510ca18c298e213612c2d87b0c61ac2e8431e41e4770fd1163e88708b1363f9122060d61d45b0e60f218c3a87d22c3443e93a2061f43289d1b41c40fc7d0ea4282483d10a4487f20c1dc4188784f04f0fc2ea2e414414288d618c36c6b81882337c17c3286109e7391e18a35c6587724493)
x89_h2_53)
(br 77
x89_h2_62
(br 73
x89_h2_71
(br 78
x89_h2_75
(br 61
x89_h2_81
(br 71
x89_h2_84
(br 67
x89_h2_93
(br 69
x89_h2_98
x89_h2_103)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x10400000000000000000000 := by
    rw [show (0x10400000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 88) (Nat.shiftLeft 1 82)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc2))
  have hfb : Fact 238 (cells c) false 0 0x20000000000000004000000000000000000000 := by
    rw [show (0x20000000000000004000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 149) (Nat.shiftLeft 1 86)) by decide]
    exact fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))
  exact x89_h2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2.result
