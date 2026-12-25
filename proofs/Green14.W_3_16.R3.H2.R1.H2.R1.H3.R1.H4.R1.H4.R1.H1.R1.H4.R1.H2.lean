import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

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
private theorem x89_h4_2_0 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d71500000000000000000) :=
(br 66
(k 7 15 0x8e1a47180bc2b8da0fc6b0918960ea3983f17c0d6398db20210c368ee1c61c6358918451563b8268be2982e4208ab1b42f8ca2461a43c8f31f40ca1a4458812e43b83290e1f47b1170ab0da174288451dc1c8229190d21ec751fc1e45a8470ca1441f51f03f126134328be22e09cab23c1fc41c3f8652ac298258f60fe1b42288f1a41f90606520c2ac2a88104e3884d0a617c9480e92722e3e83c8811dc9f)
(k 8 16 0x208ab0d6084248710a61641442d86521c2ac388168d21ec8302c89e0b41186523c0744393e0590ac1dc871260ea24c5591e27c0c28d8691564186d0fe0e21dc2c88f0ae1ec1c43b84d21c1542e88f24c3f8688ab0f61fc830590ab20c438930fe4f83589f12614c3f8ca918f21e632c7185d0ea2ac32c1e86721c18435926076114369ae1a20ca558368651bc3a8450f6418298550b5156194510d221c154450ba1d421ce327c24c18c438751268f92308a1a48f1f41c6388369190ea41c498d6134328558871263e83a8ab1dc1ec368650ee41c3a8258650f69383a9250fa91865a3e0ee1ec689564185a82d08a1743286d0e31563a8938fa4f82b87d07d0ca9391f2360ea0ea3e83f09a194ab23c81))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_1 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d71400000000000000000) :=
(br 68
(k 7 16 0x11e899262323a85d1ae1d622c478d20ee3d8478c107a4641ec770470b62986921c1b42781a51322c2ca1a06510e228cb06517c3e82c8ee09a1f42c9130ca4785d1131a4394752ac1d42e87b0711a41348585d2ac830559961962ac830ab1dc11c3e8279561948f2040f21a447a2632c438ab1023f81dd170ba2148787d0ea2049f)
x89_h4_2_0)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_2 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d70400000000000000000) :=
(br 72
(k 7 15 0x7910a1b44088b2e4628d618a114498ca0ca2042686d1163b88b85f0c649432877164114268e70c60c62ac4989f1e43a88119616c7d02c98a07e12c852241342e82b85947c2ac7d051156194851c24789480a8960fc3746a8b21563287d06521483)
x89_h4_2_1)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_3 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d70000000000000000000) :=
(br 70
(k 6 11 0x228810558a610c2f89310f0b62ac488ca6283f90d17a2047d11910e1643287d07d126628289562048f12511e1b21043287d0b2559061960ec278810551563687288120c89)
x89_h4_2_2)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_4 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d60000000000000000000) :=
(br 76
(k 7 18 0x5d0ea11c5b1be21cb90790fe1d44388b0d10d63d8690550fe4f8e208b10a21cb91341fc438a60ea21c838cb0ca1ec498b206b1343c8358de21c214651230ca1c49f1dc32c298770d21ec1c49f1f40d611c1ac5b44c16c4387d32c0f43285b27c869122023ec8d04510e1dc2d92221a27c234cb06b0fe3b87d1121961dc4487d344ab)
x89_h4_2_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_5 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d20000000000000000000) :=
(br 78
(k 8 20 0x1b418c3690b16e27c5f0850fe1bc2f5190ae2043487b11a14c718688cb02e4f8ab1c40f6428368631fc408910910ea19c9915605a2e41d83885605c9f1ac19424c488811ac2443f88d17c838b206b2144384c9561ec32c208fb02a11c3c8fe20416c3d9223b8114d71c61a438c558991d4378931023e89183d0ca1e42386106542c348288d61f44248a8498be2d8438750fa4891e0532d48a86b0d516a0bcab0e21ae328750b50ea3f83e90a2340fc8f08d24483)
x89_h4_2_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_6 : ClosedState 88 238 (0x18200000000000000000000, 0x20000000000000004d00000000000000000000) :=
(br 77
(k 8 16 0x8b9250f60c21a4388268711d42c87f0e60aa1b43a8630ca3d93205e264308750fe434790348d10960ea1a43ca4a458258571b48902c8713ec4186f1a61042a8d92342f42f4458b202203e3a80f18c1647707707a3692201f0ca3783f0711ec1ec38a4a3e84684d07e1bc3e85707d0c232846a4a0c6494750b70fa3b8890771fc8107d0061b60d6408590ac3743187d0bc0ac4087e0a214c368760da1643f88106d0a68684e11a2043903b1021d40a2158220ee3441708113c14c2f81109c1d4410720f4370830f21bc328750710ca1f41507a1020bc3b07d0b42043904c9d)
x89_h4_2_5)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_7 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed2007e000000000000000) :=
(br 59
(k 7 16 0x5a83888e06611c3487149c0da4389106e1263088f1941a41d4610e22446f03489124c208478ae1b4339251ac1bc388630ea19c5b03292615c21cb70c649c3888f16411e6b86908f1ac790378713fc8e84707149c0fc2b8550d22f91322c3443c8688630e23293208f10e308750d20d23c86d13210e23c4c8ca132388488990f23393e0ca1e45d)
(k 8 16 0x22d2910e0ea1e427c8c89121c5f02987522c08213431a524682c8e606a164792cc1bc19c8d06f0e6164690498e618c378691842e85a8590c24582085a86f0b23181d0562347506586f1268c83f035076768498a61a47923c0ce13c2f84722c2f42d84d23c0aa4785f1323784684784e4942f86f24c2b813c3385f22c478d20b623c2a86912615c7307305b2642686f10509615c379260de478f20d23fc398990f24f8e20c624c4886b8910ce398468ea0ba12c3a8630ae0fc348f21a618c8b90e0610a23982a8e21d43c86f1221a48f08f1260fc3a8990f221c9f1940d22d4115250ae27c1c4671724148b0658e21bc8d0189161c426817c8d1222d8931b40a64588d1d41c4184288990ca468910ea3983782d9220624c84889a0fc1ba5c81a8e21b4930d23c88b8938d70f249824c9f11a1d8410910b63385723c6b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_8 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed2007c000000000000000) :=
(br 61
(k 6 11 0x2b83b0ce264264b30820d22652904683d16a4145b02f08e378791c41bc054898b63b8498690d713e4c88709920a3b8ca1262445984112915c24c6d0329263b8468ce2646b)
x89_h4_2_7)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_9 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed20078000000000000000) :=
(br 62
(k 8 16 0x2dc6885f03923c930d10a616c3593208611c19c25859184870d7086132688631941148381c8410b243863125264771c610e10e2388f1be0b2498948631842d41e4651dc2d48b11d0f21261c8da2322642583f0be358d20471641e85b0d612c7d8498e20932e4910ce3782d8770d124c3184c863194378e60861943b82a85b48416c5a83d0ca23c69048a3232c1083b8d238c6b1d42d44984986907e3c88a8750e61e4710931bc3e44c8ca4f81a48189349c2d43b8de1947b)
x89_h4_2_8)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_10 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed20070000000000000000) :=
(br 63
(k 7 17 0xe502f174338570d241411c2e93e0f63a87c84716404e8c8d107115c468be1f209f1c45d08617c530d71de14c8d90b0378d224c711962d417c1b8ce3283382391a3443483482b1948f05a932414234328761b4154738ce07e1948f1ac0665a84702b19411c6b0f23b81652321c08b3344c8d310c4944f8791323b83b91e11c7d)
x89_h4_2_9)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_11 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed20060000000000000000) :=
(br 64
(k 5 8 0x11a19a35c8285a89f1cc710ee05b1223383b0ee35824cb509349c84824cb510e12c398b61bc7d)
x89_h4_2_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_12 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed20040000000000000000) :=
(br 65
(k 8 20 0x911842e8750671224682e8750de09646a360ee1bc3a9b20871224683f0910e41584888e1e82586f0821d5031230ee1941d43288d17c2e43a88d0b2378570910fc398268750ba184328962985a8d50ea4582b88d1d2358438732024081242c91a1bc288378ba1d4244810d63688b90910216a21d0b0730e421c4727c27c8788d0e62d4710871ae0fc3a89f087122408408990ae358f220e1d44542388727c328fa12217c2d44ca460be21c7d1ec1ca0ba3992727c3a88d08d194132688ce15c1744c8571dc7f)
x89_h4_2_11)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_13 : ClosedState 88 238 (0x10240000000000000000000, 0x2000000000000000ed20000000000000000000) :=
(br 66
(k 8 20 0x398690f2082264b308724615417c790ea1043487323c0820d42682711c2b82a8c21a48c8431c4464948438810e66884688213413c2f8571c45308c8691bc658731ae21c1e48f19406f24c5f1f20be4742b91e10c598498822646b0470e21cc1986f0711e46482b8991947712922e0ca3b84c8d63d842c5f0e21ec1c44783b1963284686514c2646b0651dc1144c8e621c7f03887911c194378ee16c464498d642c458f906f1ec484258c23e84784986f1f41bc3c8811dc36c3d88f1941e47127c39c3e90f0e61321fc3d88d1ac83)
x89_h4_2_12)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_14 : ClosedState 88 238 (0x12200000000000000000000, 0x2000000000000000dd51500000000000000000) :=
(br 62
(k 7 18 0xda0dc308791dc3785f03389643c1f8590721948f0bb0b20721343090207a1784b0ce0d21542c8671d4870f606147c658751fc0960e42e87947c0e42885324c174258d211e19c8122c2047186920e07e1a43f8ca1ec830bb0f20f47983f84b1a422c3287920c8503584d07e1fc328f20e42088f8b223e1341f8771841e4691160591548b8e21cc3d83490a2049f)
(k 8 15 0x4f0b21dc8f06d06d0ee8d86721c3d89285322e3dc388450864183f88710608c1393e08a4581e82d05e1d44f84591710e27cd309305f02e1a49713e20c6511f1ec1341141a8e23143089290511623c5906d18a3282f8e61721ac4588f1d43da4e3c81a49323a1d423c410da1ac11e4991d0821b46508f926474208ee0da1943a93e08a1841c90b20c39c498591c64590207108e1041a84d06b12611e348a620c4b02ba3a3341784f0de23c418ca1cc1063287e232194498450f63f838c2083509a2587707e4581a4398e21342983c8ee08e1fc8327c85))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_15 : ClosedState 88 238 (0x12200000000000000000000, 0x2000000000000000cd51500000000000000000) :=
(br 84
(k 7 18 0x27c1b83503486d20c3b90e1960dc810331061b4850371022147d0850ca1f41a8330723f81c45f092498970cd04293e1dc870fa478478d10fa20c8b03487123c398750f21023b81c8170ae11c3a86120c3d8478630ee07a4f8751f41ec4f8fe10623c388450fa4283f8120e920c1a43880f02e478408ee1f46890e08f24c3f8390ae1d41e43a87108f1f41110e2c88988f1020ee0b92e10624c4081722c2d)
x89_h4_2_14)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_16 : ClosedState 88 238 (0x12200000000000000000000, 0x2000000000000000cd51400000000000000000) :=
(br 68
(k 7 20 0x1272d47e8768fd1541e87510a10224c24cdf23a3286785f11e2150d03909e2143289a1ce126218d30b20ee428ba1ce1dc8c8df1b410c2c86510244c428fe0e612c2c87507e0ee31c5f0fe3e81fc851ec0b23e87f21c1242f88505541c3a91327c214738710be24c1fc770ea2048b07310e24c0da6b8c30e61f4172a40e617d231ce13e22c690a921c83)
x89_h4_2_15)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_17 : ClosedState 88 238 (0x12200000000000000000000, 0x2000000000000000cd50400000000000000000) :=
(br 72
(k 6 14 0xb909a3582e8752164643184d23c1b44089f23a23c650b210a10a4f9121ce23c338fa0473bc428fd20c17c418411121f47b10510e1cc2244182232ca9)
x89_h4_2_16)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_18 : ClosedState 88 238 (0x12200000000000000000000, 0x2000000000000000cd50000000000000000000) :=
(br 70
(k 7 19 0x3142e881020a22474178e21021443082285b0860f4308e21e418c408921863a82890a21c8f02986b31418c2c91e204650490be09217c7310e10e3a912092184408388611644490611109a17c6705e23c1f82f88e0be3087f0891d416463889076438830f63e8358d72441023e8d710610e20c4487d0ea0881fc4985f22418c448fa09217c2691e1124182e5488e8269061c48b)
x89_h4_2_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_19 : ClosedState 88 238 (0x12200000000000000000000, 0x2000000000000000cd40000000000000000000) :=
(br 76
(k 7 16 0x428790750f20f224c6b45c8884287348c2c83c83c9962e43a8e209f1260b42e92e2143c87d8de3b838c428691bc3b8470ce0ce1e49f06723438ca91f41349185b0b217c388d90fa0a916c178710ce3b8691ec104178d10630f23b8590fa3f86f8359a61dc678238fa08a1647f0f60661d43e85127c8902c87f0ee8d83286904e1643b8ce0ee388450911e41ba0b952418348b90b23440fc349062143b83f89f2248b)
x89_h4_2_18)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_20 : ClosedState 88 238 (0x10280000000000000000000, 0x2000000000000000fd50140000000000000000) :=
(br 62
(k 7 15 0x530ca24c0ca1bc9106518438a1224e194488ce02f86348d0504d0ee24c338d649c1262c86d0e6122328aa1a423c3f1e40c46983f12712c488188591e48b11112611619c3ca4649c1cc711fc1c648c790ca1cc289060a219448c938f21da154711270d21ec8321c21c6b86787549c81)
(k 8 18 0x1da3386911b06e3988491b0da3040dc6704b9ae17c438aa3b87b05507a1342e8650da1cc6107b0be21c8b05507a1b43b8318ca3784b84d16a1fc1a42f8830fe23c5d04d08f17491023c611165a87f06a24c1fc4383519d2705d0fe23c4b85702f91e21c45a4e086488aa0c625c4387f07f0c69389119413423a25c2aa463883389717c2c8938b51943ec5a8498de3b8831b47910908a48c3d84b85511e17c611110de174918c64940da3bc4b85b04e0f42986b20c438690cb23d2709124e2124786f88f0c6328971e40d21e5271fc1ac2448f0a6164389163a821d271220ee14c4382786f23c388911542e85c8b319644449c711263683688f24e0fc43c3689121c650118530821c5111961dc938e51d481))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_21 : ClosedState 88 238 (0x10280000000000000000000, 0x2000000000000000fd50100000000000000000) :=
(br 66
(k 7 20 0x42c4b8d10961451308209621c6c8e50e6388438d318434881109086106298650731dc7f0d30d210c7d1130fa1041c9030d22047b03e0be1bc2987d01d0de14c1947d4249101dc3ea1248851117184348810c40571b269922184348711022a83e8d10de1540e8711290e6938f20d221c21c8b9271f48b)
x89_h4_2_20)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_22 : ClosedState 88 238 (0x10280000000000000000000, 0x2000000000000000fd50000000000000000000) :=
(br 68
(k 7 20 0x1dc368792160ae1dc2485f0ea12217c391172120cc118aa228370f61ba3b4368e20a2232329130da0be3ca4a3440ca8990f22e4281dc3886910a1b44392e0761d43d0a211c0fc438750a22d8650ce2983683ca360be174488d620a17c530d20fc1e45522c10a1b83c9a21ac1441e83f22c1142887110e3482f88714c831252120dc6888b2040f2204e72220f2114770390f61546919622232c1b8ca2147f0510670aa328e707e85d0ee918851e47d)
x89_h4_2_21)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_23 : ClosedState 88 238 (0x10280000000000000000000, 0x2000000000000000fd40000000000000000000) :=
(br 76
(k 8 18 0x18c238d601508e358f60511ac6702a8d623e3d8de08a0f43085d10e418164830ce1ac3d89119416a0f43685521c22c8303d0d625c818f638825c710cb1ac1748306a2321ec651e42444586b0de1e4328458e2082194831a41222e5290ca0ca358790871c4174228790ca418e6035164168378971a42e82e8a208a1cc650870ca368790971c40bc2186b06a3d8ee116116658791ce1ec49c771d41ac1cc348971c442c3a87920c1042386d0aa888228790e21cc2c8ee3f836c770bb1061b4652143342a8d70ca17c888870510ca21c6908732c20c4b8511dc20c5922421c328438654241e8328ce1c241c318d71e47d)
x89_h4_2_22)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_24 : ClosedState 88 238 (0x10280000000000000000000, 0x2000000000000000ed40000000000000000000) :=
(br 84
(k 8 17 0x348590ba184458488de1261647909198a23c268dd1fe3582a8330b61bc8e847a123fc7103487923c1a47119446c2c87111b0e24b86b8911f6398ff1dc1c60ecb51a621a1b4708f21cc378651f434447c6b0ff1dc3e8fe0ca23c6b84786f0ca3e9020ca06a1141e8591e43486d0ea10e34c848e212e1c48d8fe0e64282c87122c1c4268410b21943491e06a1b43d8fa2048305307607e194288630b6358439061d44083e8910ca6581442d08e12c4386523c89)
x89_h4_2_23)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_25 : ClosedState 88 238 (0x11200000000000000000000, 0x2000000000000000ede1a20000000000000000) :=
(br 68
(k 7 16 0x10c1ac9310e10e2d8358ae1742cc388c60e621c2185d1d4235110c321a4747188719a3f421c2d0ba1cc810c30be334438f61de18c1645d0ea1263d82385b12e408ee07340c2f8cb09a16c8888721a3e81984712e3f88686d0ba1f43183e8f61fc85)
(k 8 18 0x671261fc1e43d92e1021e43683187b0328be1cc20a3a21c8d0688be194850852461a4438411fc0be3786705f22e3987b10e4c86d8790fe204972cc154498690de08e1bc3490e25c11c08c3785b0d24c8971263d8750d10a61944b8fe0ea32c810570be1bc438d1232194718ff0da428e20f62cc3c87510e23e35c7d89319612e4c8fe0ca468b206f0ae19c990930d24b8628691663d88d0ff11a3984b8711d40d24c8fe2040dc2587306f15416c2386f1c4208690fe428d60d646c2f88d85b0da438728670e24c80d4870ba1944c8f63fc2646f07b25c0de628cb1d44084b8571321d47f0ff12109a1d45f0651ec2e87f0da428ee0ee11a8a8dd05f1c61a43a8630ee21c3b24611a18c2d07706618c3783586f0be468ca0671947182d0ee0ec5d0d71d232c810390ea1bc0b42391a3983885d0de2047b0438764a4398338ca3f82592104b1e42643d86f10e1fc211d20f4828f32147d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_26 : ClosedState 88 238 (0x11200000000000000000000, 0x2000000000000000ede0a20000000000000000) :=
(br 72
(k 6 11 0x2144387b2cc3b83288d1641bc948d60ee0ca1bc498d6848144329661ac16c7719c1ce16c671f424c7f8650570ee21c2f8ed4242d82f8ce37489)
x89_h4_2_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_27 : ClosedState 88 238 (0x11200000000000000000000, 0x2000000000000000ede0a00000000000000000) :=
(br 65
(k 7 19 0xee3687d0e223e3648187707d1c47b07120e1146f0ae0a60ca1f9030fa3a8628d22163743886e8f64c83d86907d0ea1a4c71ae0ea264348ae1bc208d60ae3444c8fe06f0d21fc7d09a1b4850dd0660d62c8328dd1ec8d0730ea0f68383a91a35c439120ca2346688721237414c348ce488488891321ac2b8690ea1a2104388350ca3d83c8fe4b84690f11213c81)
x89_h4_2_26)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_28 : ClosedState 88 238 (0x11200000000000000000000, 0x2000000000000000ede0800000000000000000) :=
(br 69
(k 6 15 0x10b09a2f8868e30be05a3d9290923fc710389c61fc7f91b0763b81690d0ae2c83b8b71fe38c2b8d618a1a4388e91224183b8870770fe168fa08a11a3e83509a0e2658832041dc878279220ee3e8670be1fc89)
x89_h4_2_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_29 : ClosedState 88 238 (0x11200000000000000000000, 0x2000000000000000ede0000000000000000000) :=
(br 71
(k 7 22 0x1942881b8e208e1443385b1064384487f1061344385505f19c24c6b23446c6d8448651c46308716410e468771bc1cc234550de2e86106b8be3c891832a1e40842c872142042b8398ba1bc8492e0c621c868e71a411a8f8ef0d217417c6f1023e8648510ce488898790fa2048b)
x89_h4_2_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_30 : ClosedState 88 238 (0x11200000000000000000000, 0x2000000000000000edc0000000000000000000) :=
(br 77
(k 8 19 0x18c2c9010e60821648712e06f1fc438732641a4078331321323b8630771bc47c9390e25c710f212e12e12e8f90e1e43982c8ee3681dc8b0c509a164870490ae1cc328fe3a86584c8e21cc328dd0c61d42e83a8de3e82585d0c621c8901f88747c264d909740c164338991dc3e8891ec15c15c3988f1bc318dd1120ce3d9192441041946f0970ca1bc710fa18c4442d91212e4543b86f0f23d83ca321d216c6c8410fa1dc4490e40842ce90b21ec3888909934483)
x89_h4_2_29)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_31 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde002ec00000000000000) :=
(br 68
(k 7 20 0x19639c428430a624c25c5509e174238da0be388678ef1be348570690e23bc5b05f0ae0be24c2b9ca3042a8850471641691b1cc49c268570b20ca3487118c11c4682507a1942e86d05d13421c5b0d23382d82b85f1a411c278e218c3391606d0c64b84f07e12e2385709717c24c5905f19c6b)
(k 8 17 0x4384285b10e19c8b1221cc21c2e86f0872144887911a11a214631b62461042688d17cb309716610e4284f0931b421c5706d12217c5b0c619c25c498d20670d25e8dd1cc13c19c870851cc4881d0c637819c3998a468ca04b8f234c8708d23e40c67087206072184670aa39819c2f91a2d84388d08d19c2d8ae0863184b90f0e617c9305f18e21c1b44984d0aa2346722c10c2a88b0e625c690550ae194468de3880da5ca521342a8650670aa24c2f833922398154871c4232388652341c4298670930de349162c82b88c8630931643391609a12625c4698a32c7906f1225c85d86f19e12c4886884f0c64b90a0aa24422c8517232c6d0851221e4244468ce3986889711a15c5c8731230aa498691c46b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_32 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde002e800000000000000) :=
(br 58
(k 7 13 0x11a22a398670c623a4546506b06b2443884d1bc112598651c61c49706f0e618c850650330ca39c8909a3645d03312e12e1ac8d16417c8886b04f0ae1ac339120ce1ac9108d0a6428b60ca3c83584d0ce1bc434378e21648b)
x89_h4_2_31)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_33 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde002e000000000000000) :=
(br 59
(k 7 17 0x8ba1e08b1c42c8da0d4126778ca1d40c21b4388910ca498590d615c4d02d8510be458ba0b61c411c2d8510e2458488d68f86b86b1221742683287147c7902d865244388db25c19c8d87521e1ac4585f0b244831844a1e1141951f2141e48086910e0ca15c3c9220871b42e8b21d46f)
x89_h4_2_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_34 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde000e000000000000000) :=
(br 65
(k 7 15 0x1011723441f9b611a19c398790ca8582e4db1a4086348770ae345230770d23441b92e0970ae244438ca1cc0fc268851bc16c228d22581dc970770ae1f8350771743288d06504c5904d0ee1142e8ff11a0be21c2b8431943391208d12c5c80e8490ae32819d2921612c2b88b12e448688891162c89084d216378d605317c3586904b1122b84292109a3787712e3a8309091a622c3c8459b21121dc9711f0ae1bc218d20c21cc3c8691ac71)
x89_h4_2_33)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_35 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde0006000000000000000) :=
(br 63
(k 7 16 0x3185d04535c7785f22232c890891a20ae348731c410c2791a0be114114670c21c43490611234422c4108d14c1cd190d23581c44506a1b4218850350ba318ee232234751190d22343b8f20531c48586b1160e21a42291f20c1c44b86b1dc59)
x89_h4_2_34)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_36 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde0002000000000000000) :=
(br 62
(k 8 21 0xf22f88d0aa1942983288d16417c17c590ba4988d8c10aa0be4683f0f2398468f70f22382689311208921c498be2d82391d0b61e417c8d18c0b44484708605e1044485505f1945d19c17c258671ac06e214368c72445d82a8b219c6f0df1c61ac9090d0670de17c318860d619c2d1fa0d61344488e03c1bc2c86717469081825234719190e30863680c8d60762a8298d2388244931123642443c89a08c2c8328ce3b89086b0c63e43b831873164750449960ea2f8338cb1ac3b8fe0e248c2581f8b20e212c438821a40f4338d119483)
x89_h4_2_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_37 : ClosedState 88 238 (0x10210000000000000000000, 0x2000000000000000fde0000000000000000000) :=
(br 61
(k 8 17 0x11a16410a24c378be25cb90e323a0862782389311a16c570de25c24c4105e3882f85b0820ea2b8438ce1263486f12e3280c44b84f0b2378778e219c6b04d0d61944990f05b12e8f832851122378ee18e33c8184709a16c33c2d8651a43b88d10e4482c8311ca10c7b8308910b23385e8770ca40d1b0370724b84291212e358238d212e1dc750e20ea17c7920c17a364348e22242c83389723e0aa388d63f8918390e224c33c358691bc384830931dc7d)
x89_h4_2_36)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_38 : ClosedState 88 238 (0x10208000000000000000000, 0x2000000000000000fdd0070400000000000000) :=
(br 60
(k 7 16 0x11a03685d2e52306a2f84985f0c6174890368be2441c86913435c2f8498aa38c2245d0d108911a298da2c8688b90499a29186908d2246b0390911743482b8690d68f8ca08d0de1fc9304924a268e223e1fc3185d0d21bc7704d0332342345d0d22248f02286d0ca1a46aa224d8388650d226c7b)
(k 8 20 0x8d0891540ce17c8d02c89b234890e5122154931b403b41c288b32241343688d2442e45304889a1242c8550da4d8e6086244498de0289124986284d0b2468448c60b2378d608a1341346306d1bc0c6314932247706d0771540b20ac9b2347b02a8772242486d1fc0a21643386b2340b2468511bc0a23786b15c8f09b02886724c890f609b2442c8e61dc112468fe1121dc8f0e712626d271743240284d09223c2f8591221b461019c8d24636826c3591a38c498e623c3f87711b063244918511bc08a4884491a26c8711b0928f8438ef49c3d8ca1261262e82385d11e21c650ee0932242c89b17a07a268652443d8d207a1248885b06d0ca1ac9303b1b246c44824a060761b48685944435c9323471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_39 : ClosedState 88 238 (0x10208000000000000000000, 0x2000000000000000fdd0070000000000000000) :=
(br 58
(k 7 17 0x4d2060bc2f91224e234224348aa478478e31643587b8450b238c710910a21128c8ee1121121a8448d21643884498a4d82c8350e2308358590e204519c9b0ee2246305ea321dc4791f03b0d64684489126c6506b0c90e24d8f60ca1042c8690410b24689b1fc1341a8590ca22479)
x89_h4_2_38)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_40 : ClosedState 88 238 (0x10208000000000000000000, 0x2000000000000000fdd0060000000000000000) :=
(br 64
(k 8 18 0x338631264448906d1251cc2e8610c64d82344496626c590d711911a598499120ae3342986326c650228923343286123c43c4682c88918c1644489b1743086d09b16e23c651fc12618c2b847234938670671b42d45504d10c15c3689317435c4d85d11e328e208926c2c8650b3136388ea1360921d48f06113426c4686716411e3089b194388de09a0fc3286f0ea3b83543a88d0d24d83a91e0ea2c8768911943b8f20b20563643187926c26c711051dc7b)
x89_h4_2_39)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_41 : ClosedState 88 238 (0x10208000000000000000000, 0x2000000000000000fdd0040000000000000000) :=
(br 65
(k 6 13 0x114870790910728f8ba0ba2446103ca4a47c6503090e368298371a43d8448e249c46c7b84313634c448450f23a82d429a3e174278cf0e243c81)
x89_h4_2_40)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_42 : ClosedState 88 238 (0x10208000000000000000000, 0x2000000000000000fdd0000000000000000000) :=
(br 66
(k 7 17 0x2883110236c106298450de7588912249c0c83284b10221821881122468d903e0a21a4388fe2320ca1fc7107f0ca1ac408912340ca2584109a0ca17c3b8ba378758628d612c1d88314d0903a86920c2384d09310e15c318ca1dc36c198752164787112308e0d42687720433c4791209621c2f84d23448c5d90b0e2414328691ac0d68f8ff0de2347b1e40530ee194bd09a4742e88d42455)
x89_h4_2_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_43 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd832f800040000000000) :=
(br 33
(k 6 11 0x488be1248f0911860f4828ca05f1bc3290510e298328d21071bc468691ac11a3586910e04c710478d61a4438ea12312224c8f10e1bc81)
(k 8 17 0x1f8691220ea0a2378610e61a4b304709e12c348689190d2318469260ae17c5b11910211c348de1cc7104f0ae2521c46f0e606f1c493081246026204698e22e48714c11a13c8706d102314278de1cc1c44948e83f0ae17d1f0de0be24424853234631941a6424488370ae4680108d05a1a45b04b0f4328064d32120d22445f11a2382b85306e0f84f01906a15c258651bc6b08d04f102212319273241340ac750d216632a2e09e204e302616a0f4289f20e21a44088e0c648c1343290210415c498d20e4288ba1841cc328690730ca2981d8932042042783b0ae358b60821942e84d0c24891e1021023783303e11c1e851061246244348be04d0ae2046f0930ae8c87b8d123c1b84988f1846507f8de23c2343706f03234c611ac1020de2e83b09a1843991e09a2f8488d319424c6b14c31))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_44 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd832f800000000000000) :=
(br 42
(k 6 12 0xe309e16c398598930861446509307147c288be0de45c4d10514c0de15d17126358238510ca478474929a64144385311e4888d)
x89_h4_2_43)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_45 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd832e800000000000000) :=
(br 60
(k 7 15 0x570db0963882a9660c60747f8ca2520fc3481d0571946b0688871241545f23c23c1f8550d61682b8438ca11c15c5304b1ac4787a06b126838530ca21c2b83b1343b41f86b0aa4681246b0b914c4684d20445c5981d84511a0383d02623a2343786905109a0b52707a04cc71cc38c2983198a40414c4d1d40ea4783986309a2f8318731945d)
x89_h4_2_44)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_46 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd812e800000000000000) :=
(br 69
(k 6 11 0xb618c238691c610e1144f0430c61e4348570c22f81e87508d03c168b908e20e174691ac0be1b4468573943a86b14c41c21c5f1340e28b83b0430be0f43ca32344074269aa1448f)
x89_h4_2_45)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_47 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd812e000000000000000) :=
(br 59
(k 7 18 0x438910c28f8bb0da07e7b83788a0de21c728a21a6424358ea0321441a8778751222f8c61de1043284d2040d6698e50da3dc478621de23c3183a89a2044304723a23c10c5b0a21bc4882b89a2a88e88f09a17c790cd07e0c41c815cd31843c85122c0de5c8ff0820f26284089a0e62d88b0811945d)
x89_h4_2_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_48 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd812c000000000000000) :=
(br 61
(k 6 15 0x1d83a84986a0742084d1225c845cef18e15c1845f1ae11a438ca08b18420831072144408651223b8074168310721d43486111a10415c6509a6981686908e3c83c8911546b)
x89_h4_2_47)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_49 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd8128000000000000000) :=
(br 62
(k 7 15 0x1231261a40bc1084a2ec0bd290690f245c3f03f0f448c3787912c23c4383c9960ee10cbb0421ac858410a21846510f0f21a4719290961261f8348411945b0770510ca69922035d2131c1783d0963c8e6072104308bb0962447b)
x89_h4_2_48)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_50 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd8108000000000000000) :=
(br 65
(k 6 15 0x134309ae04c2462083906210c308710f21b46b0790f44243c8fa172334709030fa4581f4719a62dc1e47b18a0260ec1b85f11e328711a423e3481f8ea23e1946f11a1dc53)
x89_h4_2_49)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_51 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd8008000000000000000) :=
(br 68
(k 7 15 0x6d4641b83585b22c2988e85308a2a8144b707d0e616c8f09e4981dc7904311e1dc5106616c6304b11923c570ef0ae1b44788e11e13c23c6308f24a18c5719413c2b84704312211c5f047122478238fa34833c5f08e15c434d707e13c22c771223d816d0d0910f4199230ae134458ba0d20d22445d0371ec83)
x89_h4_2_50)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_52 : ClosedState 88 238 (0x10200040000000000000000, 0x2000000000000000fdd8000000000000000000) :=
(br 63
(k 7 18 0xae1a8464370821943e88c8d21cc1a43290e1024696633c0ee8f830a4e28838885a4649c1d8308cf234258bb08d1ac5f0690690d68b88d24e2183e44786b1942282f0a63441447711a2a86d0111260821a4308be1ac7b0630ae4048686d8ba0a211c2e8691ec89)
x89_h4_2_51)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_53 : ClosedState 88 238 (0x10200002000000000000000, 0x2000000000000000fdd8060000000000000000) :=
(br 62
(k 7 18 0x650a29188f8960a247c1652707212c10c3689a17c8b11a1fe2348901516e0ec138338771341c84b08d17c9105da0e47c6b8118694841945b24c08e16c911120b60bc3b92612613c2d91a2e80b88d0760763284d2040aa1acd10b94644081b92638c208e212611a6082f9ee224224671cc2ec3388112238c164b31bc1ac6e8ff02b2042e83b8de1c49b)
(k 8 16 0x8b12611624c35a460ba0663284704d0ca2d85510507e35c2d8470b24991202b873344178411c4448448930e22c82a86f0823288f86317a24c2a86f082358d92340654a52702d98a4682c9160a222c0a8651dc2e4468550e6448ea05d1645c82a8930ea4483c83a8fd30c2f88a84f0dc3386f05f1846b09309a16c198470de3b92217a082379030860d62a82386f19c1bc17c550c237c6b9220ce3f419c8d0771be488ea0564487926c12615c378e211a154498572241268987911a268668630931a46b8ca2442e4388499123584985b122134378651dc1dc2e86d06f11a1587926c81))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_54 : ClosedState 88 238 (0x10200002000000000000000, 0x2000000000000000fdd8040000000000000000) :=
(br 65
(k 7 15 0x3d06e1841941250317a104104328b647c8d06b1360c2468ea13649c690690ca26c10e8d89b17a34c2191a38811c279b20720c43384108e8181887a0760b41c8591341944683d16c3a46907e3e81ad1f07e3c83686896a0de328790570ee1849b11a4088b88d13624489)
x89_h4_2_53)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_55 : ClosedState 88 238 (0x10202000000000000000000, 0x2000000000000000fdd844a080000000000000) :=
(br 62
(k 7 19 0x510b60c20a22e83f2dc0cc1092108a02c0f8650c606b4940381d06622c790d11447705a8ed0a23b81984d13c8907706a43c278ef1122386887708e13c3704b04707a144630a61842245b0ca1161dc4091f164870d71960e40f4510891643089117c1742d8650730ba194cd0d117c3c91e0590962783708e21c16c1a84743c48c3285b17c1843c91e3484785f2321a471)
(k 8 20 0xa2174238db1163b86b8228aa32c730510e61123383b85118c2e8438ca4882e88e85d1dc3bc6509114c1248f08b1820fc6b8531222d8438770ca11c2688b0a623c4884786e11e1e8aa1be1944784781104221c488aa2c8f204506a3c891091134144478910911163c8aa1121dc488ca0450b63c88f1122c8244789122e8d61271e4478c216a1142686103188f1345a8450823b86f8b208a0d46b0438438aa5a84d1aa4484785707e2e818c4306307e448ca4083c818d1708e21c890b209143c6b0be0f2478778810f223c651171c2204488ba3482b86722e0d421c690b611d0d23c8511dc4646508b8511dc3285b14c0ee2988b0c22c82447f9121443c85b1ac408da10247c5e86291f1e439c288ba087454408511b411e18c8923e11223c8119471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_56 : ClosedState 88 238 (0x10202000000000000000000, 0x2000000000000000fdd804a080000000000000) :=
(br 70
(k 7 18 0x331021123885d0c21b44742a8478fa3988b08918c298478ae24a18c6284791214c3689e19a0dc258730aa3388b8670ba18c3886d164394318db1de37c4586d0e22f82f92210d0da838628814540d42d9150a247813c4087d454698592246b08918e0bc1ac2a8c71024785708f17c1842285319c65)
x89_h4_2_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_57 : ClosedState 88 238 (0x10202000000000000000000, 0x2000000000000000fdd804a000000000000000) :=
(br 55
(k 5 11 0xb215439a460ee2e4910be0410aa4791a08b0be4684788d164328d611e3483bc1e89117c7d02f8fa19471)
x89_h4_2_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_58 : ClosedState 88 238 (0x10202000000000000000000, 0x2000000000000000fdd8042000000000000000) :=
(br 63
(k 6 10 0x35c1c4d10d21141dc3447d1191644787c88f0da328691e40863e83e81d082608590ca1b48d01a8ee164298710431941c45d0da23481)
x89_h4_2_57)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_59 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdfa07a1c0000000000000) :=
(br 57
(k 5 8 0x8f07e0cc2244b0b21a21041d44b08917c8d0911211443a88d18c0ea4782f8792345d)
(k 8 18 0x3c85508e22c2185d8411840461347908622c1e8610aa2c80546107a0b42188919c0c22243306119c0e4448510ce2a83d194344338410b212c448b60be07e2c82f9160963440ec5903b224164448a633835c2985f19c6511e468308590532240b48f06147c1643087211223c8f8a21de23c14d1f22c0ce1542f8f219491032a224680941e8be1d8c60c30fc1988f10e18c868b70771722243386348421c479f211a2241dc5508d1842344488611e2985b08d18c458b211a11e19d19046a362443f0890862a8963a8318e30a616c2f85b8470ce1dc1d85f22c08e1e4e70b644818c5f23c0ec2985b0c623c2f91a2e821d230be1d41843a827a4e8683c86706a23d2104b2221744308b0864484384308716c21c6711611e25845843174591a431c2f8b711f1221122f88d18c494079190820fc3188d1d40be2dc8d08d1d44b03285b19c2345f0b70fc40c1c88e1dc244891740f417c891a46b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_60 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdfa06a1c0000000000000) :=
(br 64
(k 7 16 0x20a3c41160ac3307a0ecb50e308a1a44888916c12c2d86591e2242e84309e0aa16c478ee11e3183388f2441d8ca10e3dc338631160ca2d88911c01e244308ce22c2584589e1743191a096194319230892dc19c2787623e2443f08911c3b84d1ac0964681587718c73)
x89_h4_2_59)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_61 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdfa06a180000000000000) :=
(br 54
(k 6 14 0x6b84103522422c158171121782108912c47c288aa0fc4642a8511641641c88919c4742d8510eb20e0ec638730e40f4488ca122458c611221c1f84f02d08e3390210e4744583388b21a3c8448b614469)
x89_h4_2_60)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_62 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdfa06a080000000000000) :=
(br 56
(k 7 18 0x2d0b60443583b05f1cc2384f18e22e4841c8430b923208c6109a438818cb11f14c2d8c608e17c1648b17405e468ea0861742390204f2344388238c05e4382c91f18c1c8468a21d42d42a8751744643a8872047181c8824781448711e16c69)
x89_h4_2_61)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_63 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdfa06a000000000000000) :=
(br 55
(k 7 14 0x1e4194938aa10c0c43287507512c2c83d23c072218590550ca2382c89e1748d0870ea4742344b08d1645b0918ea1644788d086408348710390f21a44308e0ea2345d19c3c42c83d08f1441b8650962341dc5f2441a4408670c70ee17c911b40bc1c8178752442682091a20473)
x89_h4_2_62)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_64 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdda06a000000000000000) :=
(br 77
(k 7 18 0x8916c258610691222785b86e1a21f85b86108714c1a83f18c1165b88d11c1e42291f1221d4348ce11217a4351123c3441f86b17a11c2788f17413c438438ca4081e4471021de23c910ba3788d8750261848f90b08d174938e20663448f8810e23981b5110de1740f48a81f09e4082e8e22c8164478ea0f2318690ba0ea2446f06f20477)
x89_h4_2_63)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_65 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdda04a000000000000000) :=
(br 65
(k 7 14 0x494838d10710961042c91a11a46c234478f908e6c8e307e4386084d1a20ce13d030190b24684887e07a2346b1bc38c8385924611a40c298c23a81f86f1723a42580a90e4088f89110e204838d1059234650710a6104258790a2086328d20390b21e4870ba1d43482790219e2344707e0ba1a46704112212c388811bc9b)
x89_h4_2_64)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_66 : ClosedState 88 238 (0x10200004000000000000000, 0x2000000000000000fdda042000000000000000) :=
(br 63
(k 6 13 0x9614418c8b4643788308f1a423c928ca0451d43c85d11e3b820d1f26c3448d84523248c3483489b194870830410aa1751b0b20e62dc8882f8ca23c2e88318407c1d8f24689285f13632c89)
x89_h4_2_65)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_67 : ClosedState 88 238 (0x10200400000000000000000, 0x2000000000000000fdda27e000000000000000) :=
(br 55
(k 7 14 0x15c0ae309360c23142a91e22629819c610a6154590670ae44c628e20e249c8c8ed07e0e22685508f14c4302c9f617c2a8610821c44702491e1c42c85f1362e83a92209e1cc3386d0c204726c478aa164488ca09b0b21e448a2e1546b)
(k 8 18 0x9b08e17c154258b21740874345f08712c238e2047224388238550964d8da0f216c4782d89613623c258aa3a82f89b0da1761647513c0f22f84f0490b24388f0aa1b4530668d91c43684386d0fc2f87907915457017c750da15c9b05f0ea4785518409212c8707e09a2f82891e18a3a83c87115c278c60e2424168411362321d42991e1541240e2448570a61246d0ea318ca07e15c298cd23a1e423c0786508f26c104530ba184551cc26c334658e131439c23c43a1e0fc4309b1a68e83689b17439c478c218a1e44489b11c13612c3190d1c44486511e15c5b04493623c5519c1b21c4b70791120a26384f11c32c5711e086184238ce196414478760414943a8570b218c4d01a85947c1d44d17a2f81642686511e2a8960b2364268b70be1b45d1ac14c8e81ccb720e35c2b8630ce4d82b82f0863286485d1ac91))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_68 : ClosedState 88 238 (0x10200400000000000000000, 0x2000000000000000fdda25e000000000000000) :=
(br 65
(k 6 10 0x1010bd23e3882f91223e21c6108704112417c23912778194d11ba0be2e8913644042483f0b22243d10108a1c42084f0da16417c43912298328730731c41444887112c39c5905f2246b)
x89_h4_2_67)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_69 : ClosedState 88 238 (0x10200400000000000000000, 0x2000000000000000fdda24e000000000000000) :=
(br 64
(k 7 15 0x448d608e3896e13c49c2285315c2241150d06a15c6712508e2446f0d910613c2b86f26c1361bc4d06a3c82490f23c20c6388f0ae1bc12c2a8911ae338ca21a1bc2b83c8ce194630491841bc18cf71ca26c4881d89b1e40dc2a89119c59)
x89_h4_2_68)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_70 : ClosedState 88 238 (0x10200400000000000000000, 0x2000000000000000fdda04e000000000000000) :=
(br 69
(k 6 14 0xb307e2f8169191c426c388760ae2386085f13481826d192062c83185914c26c5508b85131c18c570ba0ec6b0358821c42985920c0d432c218e21342448689b16481)
x89_h4_2_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_71 : ClosedState 88 238 (0x10200100000000000000000, 0x2000000000000000fdda44e000000000000000) :=
(br 59
(k 6 16 0x5908a0b41a8510b6134298478aa08a2187192100e0bc23c6b0863a8368790aa36c3a90f12216c0ea929161ac1148f15c3bc478430d63482a8e71740ba358431763186f8ef08a09e2683188f17481)
(k 8 19 0x1b4298590ce19a32819c3107e2a82a89a14421c3986d8911544443284f087134530ce17c11e2a83f32c08a1881507e358889030b24d8ea0ca49406e3581b8aa14c750720aa2444509107e288ae10e21e11c778510651143107110e268244ef0fc07e949111d46306091321a0fc8716c18c2d8338338ca15c4783d08e16d0317419c0cc2884712219c630861362b85b0571cc0dc1f85f1ac4383583308e0f42b8670a216c8f1a409e23c5a8870f41989388e0c611c2b86711e3283f07311e32c2389a0ae19c5b0479fa8890207a1963a8570ba0a64247683708a348818e70d23585a90f2048306d09290d15c268430961962985b22221a23c4f0ce3a82283709e15c4785f1a419c2388f0b708e1ac3388f40c5d04d07e16c8888985b1a4630fd06e11c1f84f20623c659112048b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_72 : ClosedState 88 238 (0x10200010000000000000000, 0x2000000000000000fdda54e000000000000000) :=
(br 69
(k 6 12 0x4383502b86f26c26c8306d1ac0d63685542cb90450aa0d62e82b0871b4710870870ea9388207a1141a85510e4886887910e2444d0cd1ca24459)
(k 8 18 0x21c2d90b2e41a83b08e1721d4530b50d21744109a4784a487018a1e16c3483c8aa47823c2b0f23181a44891e18c21c338ea378ca0ea1741a811c3ca024946889a0564042186307632867067104770730b618c0ea3c8650b61848f10e0b909a1dd1f0ea1946f24e2c8134591d20c61bc650751aa0ea2b8410ce478d611e0dc4248083a23e2e4530720b21344703a96a1943ca4a0ce07a19ccf08a08a11c3a8da1346f20c324268550b517a8c8e306d14c3247184708609e10c2691e328418490b90ec338ee04d0da418e611e1a4298b621a0aa16c2088323c398ba08219c3782185b07619c8f18c7102a83d0ac0aa15d0f0de21ccd02b3541142986f06a328114158790ec0b6679070861bc251d63a83c8870791bc1bc651b41b443c750ca4182c84702b2f4478478bd0ee358ba1849b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_73 : ClosedState 88 238 (0x10200000000000000000000, 0x2000000000000000fdda77e000000000000000) :=
(br 72
(k 8 17 0x11e17c3681445f0aa3b83b88f16c1dc4786d1844649485f0ee134791011d223c438d208f0be0fc2683b8aa184870d22c8164690790b63a9360511b48d81b8f209a348e60590be3988f1740e6479290be0f217c9b08b84109a23c550b21d4770790ee2d8c611e23218d210ae10e15c6d08711e2c8ca06e08f114590aa1b42685f13606e328114750c63b81b8510ba194730590aa1943686909a12c288631090a21945714c19421c32a12308ce0530670ee8c8ea0be3482f88f0a2194631ac1b631c8b8550ba18c8f0450ae06a369171dc0aa3b85f1644842b8591943143b81e8ca0ea2a85f1ac0f42a86d1171d40b25e86d19c1042c8ee0e61d46526c6f)
(k 7 12 0x9c0e84f0da10426846c610921542186d0b63b86506926c13c2c85d8de43c3285e86308a1649b0510ca3591e0be30c0a61644509a8b8650ea1b42f46911710e15c26c6904322a0b24d8611d426c5d23c0d4328550ae1441944d85b1b44344b04d0ca1b46704d0ca3a85e8670ca04e094228590ce0d46f0ba1d48f49c79))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_74 : ClosedState 88 238 (0x10200000000000000000000, 0x2000000000000000fdda75e000000000000000) :=
(br 65
(k 7 12 0x1151f0de0ba0942292541c0de839170ae32823c651a41043686906916423c4b14c08621c6905315c1b46f1dc10b0e2439de15c4046907e1ac790479250ae1c413c848491ee818208590e21dc690711ad271d43641b4690ae05d3bc790ea0fc9b)
x89_h4_2_73)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_75 : ClosedState 88 238 (0x10200000000000000000000, 0x2000000000000000fdda55e000000000000000) :=
(br 69
(k 7 12 0x1b42686284d0b23482c8ba0aa1b41e8590ba3786a8690da3181784119e1b41043b86d26c18c6b09a14c751190c60de2c90e20e0e23b8248711ac1244186b0a6368368bd1a4124898690e24d85949c09a7683f0aa07e3582f89b03f1ad19012c2b49c418873441a82d46fa4e20c7109124a21c888b200a17c23816d231c41a85918c79)
x89_h4_2_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_76 : ClosedState 88 238 (0x10200000000000000000000, 0x2000000000000000fdda54e000000000000000) :=
(br 64
x89_h4_2_72
x89_h4_2_75)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2_77 : ClosedState 88 238 (0x10200000000000000000000, 0x2000000000000000fdda44e000000000000000) :=
(br 68
x89_h4_2_71
x89_h4_2_76)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_2 : ClosedState 88 238 (0x10200000000000000000000, 0x20000000000000004d00000000000000000000) :=
(br 87
x89_h4_2_6
(br 78
(br 85
(k 7 15 0x2f84e19c8a87510a3899604721c8b90f04717a27c428e61c417c7f20c05e1c48b8130721fc83194106388871a23742643fa2e0b22044ca0a1e435c04c831947709f1aa1d417c4389f0f2888258790b24985b05b38c1d46910a08e214830389962647f08522c13e658932447d)
(br 77
(k 8 24 0x104690b212210e19c488d211e2e8611bc19c33c1f85f0ce23c4388207e23c2986a0440fc29869074234591d410e378431220a219c2986910e3a8ca10e10e8c8270d214c09c2988b1d46d0650ba18434820859244368318ce3b84787708d174308e21ce0fc7909111a45c15c2e8ce1ce368770f2358808228ae1b48101c91a11a4885d0d208d47c738de0d61a42c8ea0de4082686f1e41bc1bc8f0d21dc3c891194731030ce1fa144868de35c19c3f06b1a40acbd0bd21c07c0a8470ca344770c23d8104690710ce3a86f0b20b2238378450a610c650da0861ec8106f174204770369ce0fc3b8f23f84386d07e46c2f8670ee0ca6c8368711222046f0fe08144c21c771d42e86111b1b23d9060d22043183786324421c408860b418c4086f1dc18c3488118440c268711ec7d)
x89_h4_2_13))
(br 85
x89_h4_2_19
(br 79
x89_h4_2_24
(br 84
x89_h4_2_30
(br 76
(br 77
(k 8 18 0x43843a3204c224438aa11216c488d220c11a224831fe1123686919c10e418448ce244234488da328194c10e71541542b8d204c6f06520a35c22469087154418e2246164388630672247305b1ce0691342f8550a60d4388de3c8098670b205a1948d11239c224710e61e46b02a82f07e2b8370d917c1ac6f0ce3a85e88308319c1d47104b0e23786a8730761c46306706e0f42a8b210e30c8c8690aa1ac6d1f42f43283c8ba0f23680983f1bc1bc818750d63e8ee0df1a4154710e61840fc2b8ba07a11c6d0ee1ca0cc3b8ea1e406a1b43a8561e46f0871ba3383a8731f421c229191a235c098b20be1c46b1fc33c7f8f70ce35c35d1f0d240c1b43a83d08e1e47f0691bc1bc6b8871dc7b)
x89_h4_2_37)
(br 75
x89_h4_2_42
(br 66
x89_h4_2_52
(br 61
x89_h4_2_54
(br 73
x89_h4_2_58
(br 62
x89_h4_2_66
(br 63
(k 8 14 0x571dc2987122c1a48311e08223c2c86905632823c2e88315c1382086d0a21c46f0960c21443490e4d83483885f0ee1a48b10623c18a194690664d81a4650a60461dc9b11e0ea26c349060ea45a4e3c821c479a21a419c1d83491e3280e8ee0f21142e8650ea08e1e47726c8100cc418551140e4278da07613c228ca3480f4328d211c2890e08a3dc1146520423c818ba0430ba328770790e46322419e4781d0dd18a0d48302fa5223c4190316410c1c84f066154698472240b417c8f0761cc5e8d621e34c1b85f08221c2386f0aa0be21c478ce0de2b8ca0760bc0e8470de14c208658b20de154652048d)
(br 70
x89_h4_2_70
x89_h4_2_77)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x10200000000000000000000 := by
    rw [show (0x10200000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 88) (Nat.shiftLeft 1 81)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd2))
  have hfb : Fact 238 (cells c) false 0 0x20000000000000004d00000000000000000000 := by
    rw [show (0x20000000000000004d00000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 149) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 83)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))
  exact x89_h4_2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.result
