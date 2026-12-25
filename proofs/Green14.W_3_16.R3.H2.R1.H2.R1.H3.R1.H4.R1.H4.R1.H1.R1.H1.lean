import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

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
private theorem x89_h1_0 : ClosedState 88 238 (0x14800000000000000000000, 0x200000000000000002bd800000000000000000) :=
(br 69
(k 8 21 0xfb0870ae18c21c6d0f620811c871c22585d0550471b45905d062104324711a61262c8fa0c61743d8388e62146103d0ba12c649020611f43d88723449c2f8350a20c44682919c0a2918f90b921c2fc810da4543d47b1e40da4085d07a2341b43c8811ec7f1030ce1ec438358672143e86d03d0e621c812260f621c318f252831d2318246c318369020da1ec730791ea528ea0ba0f23a87307d2044683a8790a218ca520c1c42d91d07e0e63c8cd08108e47c388be20a1d41f94a0fa18c7f22417c17c4087d06c0b87911a21c17c5304b20c0d51025fa3a33401c0b8771fc2f86e11a0fa3c86f90e09e06c5f0e411a1e47d0be21c3f04090e1122f8418c50b21f4790ecab)
(k 8 16 0x23a1e46d8510e619c1445704f07617c3b87304e3e88c8731c23d88c8770e6418278cd0d61fc16c2190a0939823a84d10a398218630571cc3890b1e40fe2151b0631e415c431171ca398f60e60e66692720c0d42143f8921cc09a0d8350ee3c95643821c3d8530dc2044309e0c714a0dc7920634c8503598e34c8581b8a52146702b8f240c6f83e815062338d916c2e42f8a50fa20c42cab1fc1024287b07b1fc418ab1848d0d30ba21c2382d9061dc17c3b8870a620c4541b8f63c811c3b0ae3543b85103b1ec3847d1063981a51b0f60f23b88114a3381d8528fa1ec338831fc38c2b86908e10c1cc3c8ee0ee3d83b83b2946984521431c698908f20760dc0b8fe1cc16c398790e2429564483b8830f61f443c848d922e10c15c408ab18443c6730445c268651561a43e8810ed156204890c23981d8490ae1947c88704d224224731020fa21ca504d1021c4ab21493))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_1 : ClosedState 88 238 (0x14800000000000000000000, 0x200000000000000002bc800000000000000000) :=
(br 72
(k 7 18 0x4986b0ae19417c3789320445c2c84f0d63b8318fd14a3387e86f1f41bc1444985f294730378772943386322414c3786b0ce1cc7903e8de18c328670d61dc3c87316c16c7e87903990a24ca520c14433828a4a14a2483185117c2b8ff18e468124409861ac224731064386283f23a3848b87d0ce20c7f0528a20f44086391a1e43987d90e20c8b04721210c3f88303b23407316c3709a3f44082291a11a3c88706cab)
x89_h1_0)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_2 : ClosedState 88 238 (0x14800000000000000000000, 0x200000000000000002b8800000000000000000) :=
(br 74
(k 7 16 0x3587b0811842946706714a414378528d6192234448b66388e86b1860763687b0ce3f83789318231c2d8498d63643b87b10e0de1ec7f1cc4148c8690d312c2245f0450de16c730a221c8502594a126294870aa2262245f22a07a399160d630c6d82f8e610e4592224a1d44588908b0d4ab)
x89_h1_1)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_3 : ClosedState 88 238 (0x14800000000000000000000, 0x200000000000000002b8000000000000000000) :=
(br 71
(k 7 15 0x3a8810810830ca234c7126338294c11b21d4308c71cc20c3585b0e6364790fb0c5294408d50ce1f47f0249060ca1bc930e61c62d86b1f610c114278c21264090a067102608c70fe4a8418148830b66483589544c3982b87b1e48b0d908120624c6c86e1fc0f2224850fe0721fc8b06cab06b1161a44388315620491)
x89_h1_2)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_4 : ClosedState 88 238 (0x14800000000000000000000, 0x20000000000000000238000000000000000000) :=
(br 79
(k 7 18 0x1f21242b8da1943886992a1131b45290614a1142d87122c3042d86d106334458ea0ea22c8f02a83714a1442f91623c338f20ce0be294792241266990918e0da4486988311e224778f23e80ecc50da19c458528bd20c0ec419561d23e8fe126126609151ca31c810ab0d23343c87c8be1021c4558e61f45290a0751021b48b08308e154388630e63c87f0e321487)
x89_h1_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_5 : ClosedState 88 238 (0x14800000000000000000000, 0x20000000000000000228000000000000000000) :=
(br 76
(k 7 15 0x1c44644698e196144388e60d30a23986709617c4388d16c19c498730b61bc4788724411a488310e619c610430e616c3188a8570ca1547104399a154348f623c1cc3586327c7901d87332c10c2f92219c1cc7103c9963d8611fc22a1fc2d87331c6989108724c8307f1220da1fc3987912212224cdf06cab)
x89_h1_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_6 : ClosedState 88 238 (0x14280000000000000000000, 0x20000000000000000800000000000000000000) :=
(br 66
(k 6 15 0x8308a3441cc438e2154318328790e2848348c20e637834879086184448fa0fa0ec418fe0831f4439161d636c3d8430aa0ae3c92e0761fc0ec1382a5283086f0fa22cab)
(k 8 21 0x1bc398248870c2274710652943682a88f21218c750430ea0ae21ca513a23c5586b0b23b8188590aa0ae2ac3885113a3ac1d4970dc1444e8de0ea308df1e420c5289d04b86e1bc470c6184768f60671b4092388610d248c750672741d42486d1e43643b94a3f8698659110d23c87d8671bc1443283d20c1e4698e208308c0f9112ac1e44e8e613a40c7b07b1563b83f8750be528fa0e30a2274268450be1547105f1b4838308710b23a85d04b0be3541a8551e434c438ab03f10e1fc791f42f48982fa3e0ec7b04e8fa1d43087923c1e4308752948b06d13a1fc3883687113a1fd1120440c40845a2239421c528fe10c8903588a16c1fc6d0c2194408688fa1c420a0fc2882a0b4a507d14a01c8f03684607c5292e22e1f41dc1f27493))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_7 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000029ea70a000000000000000) :=
(br 66
(k 7 15 0xae08a11c2184b21c09212cb30da4546f05710e13c3790205f10e378438961c45b0389023582786f10e10c1b42b86f17c2a88f18c1e4730790be3b821d0b2321e40dc128de34c0941c8e30c23e94a19234c2285106f076104388770a23085b1d40e23a83891f1bc4743b94a12c83)
(k 8 17 0x18c14ca52320c218c730450c63b82942f8f21cc6f04d0be0de2448585f1e40de488652948f07904509a368030390861bc2b84d11c1e41c85512c1540aa2f8f21b46303384d45c908571941943c94a438648510f20ca4385b1d430c319112460ec2f84b0378be48c5c83b0ea47810c3d19e19c908378ea4382f81c8590f24394a3e8869210861040e47d04715c194750390861d426857294710730d50821b42690e1ac4787502390e244698710d63281b48711e1946f0ef1a611c388390d63e8478390871341d8711641ae094d506a1943a8c60ee1ac3786310e23ca508f184810810f21d49182e88742c0e4408368811bc2044712c21c408408ca184228248d210e1246f07710e3a8e202d086438e70711bc1f84b1f412c388d10790da3e86504b0e23787729483))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_8 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000029ea60a000000000000000) :=
(br 68
(k 6 12 0x4881f1143c8698fa4240fc3b8390d61442184f18c1a4318872062386987916c294358730ae1dc294632143b483)
x89_h1_7)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_9 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000029ea602000000000000000) :=
(br 63
(k 6 15 0x1bc369171de20414c750710be11c348f20f23e82983b1941f4348810ca3181f94a0ca1d415c3e8f24781bc712163442083f096294831130871e42048194a20c8903e8de1b44181d86b19485)
x89_h1_8)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_10 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000029ea202000000000000000) :=
(br 70
(k 6 13 0x2b87f12c4042584f0ae1bc1bc811c40de2945308e23c1d8c610221c21c528e22c84786710e40c890e506f2142d89114a14a3f8870ce09e36c2884920c2947d1122f84282c86347c6c90104b0ae21d1506319c75)
x89_h1_9)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_11 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000009ea202000000000000000) :=
(br 85
(k 7 15 0xde1842a8810590ee3c81d8fa07145c6387d0fe0811143e8ea08a1f43a8ee438238610610ea3f8308751f4831090aa18c910630aa11c3087122e194259090e60861b47f03b0c61dc7d2141a42e90310a17c20c8187710a228408c64243f85c84b0ba3e9120e621c3f88f10608c4087512217c8d)
x89_h1_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_12 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000009ea200000000000000000) :=
(br 61
(k 7 17 0xd90bd20c3a8688ed09e08e2f90a0ea4689108711a1d43b44390a3183a8c2122214418fa09109e778de0be3344287508518c3e8ee0fa0fa4288d2241f44183790a2244888d2ac0ae11c3790a47c4488d2041641648d0d60c242847069076388891023f8418638ff09e1bc3f90a1a4a5)
x89_h1_11)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_13 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000009ea000000000000000000) :=
(br 69
(k 8 17 0x2323541843f8da3787d04b20403746491841096378ea1a21d4258410b22b8174478910ea1c51907511e4091f18c1f49185906f0b28584b082226388168410fa4083c92223e41c6321c1bc898750fa0fe1bc3585f0961647904b20ca503fa32204319120be1bc15c378631fc304838a521c46443a2a46821c3ca3e3648187785f1bc15c218ee3d88c86d0571d41bc2a8772942946311314a1e47b03b2043dc3a90e22a17c3d91a4281c4e72063641f43a8791dc1d51f1130fa1c41d48121c43c4090a0f217c831070ee448838870324883885f234ab)
x89_h1_12)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_14 : ClosedState 88 238 (0x14200000000000000000000, 0x200000000000000009e8000000000000000000) :=
(br 73
(k 8 19 0xe71ae1943b83585b15644815416c89216228448c61846d06f0ee434558378ab21c328e224e1b43086f1cc13c2c8630ee2ac1cc2c8e2244378378ab1224382a8610c6368d20b2478164e720e092244369aa10e329020ca34c1dc439561bc7d0650a216c6986f08b2ac85039196184898690ba23c408ef0430da428fe0ca39c8684709e19c1cc4488523c3787710e0ca0f4378fe22ca50528be22c2c84907309e2048910a11617c1a8232ac8d0c514a2f42882fa0a1f411c4086514a3b8ff0a51ac7b)
x89_h1_13)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_15 : ClosedState 88 238 (0x14180000000000000000000, 0x20000000000000002a00000000000000000000) :=
(br 69
(k 6 11 0xba25c10d0703e9061c46aa2a15c24c388851ca1b42c8e620e3ec8102685531c8f0cb1d236c3a43f8df1960a94a11e2949b)
(k 8 20 0xfa2243b83786b31c16c358690f114a1a4830ca0ba294750ee1bc1dc7103b0ca3c47b25c05f2243d86f25c638710fa1dc4d8ce1be1bc26c7b1321d424c668fa31c124358298990e24b8f119a418358ee3981cc0c8f61d42944d8ee1f425c0c47320c610d70be25c4484b8ba29418c17c990d62947d0971bc25c528e20d625c730611321f4830f326c7903488e44c7d86386b12e0a625c2386b0fc1b84b906528528d90aa1949386726c37c678fb1dc1bc528791d47f06f04d8926681e81b8da0c42189b1cc1dc3a8fe08a16c3f8a519c4246989b1e4810df0e218c4b84c89b19c294658711fc38c4d87f0a610c550791be2645b1171022947321c44c1890b0c20e43ac1d88a05a14c1d8731d40fc2786738c1dc398e315c1d47f07b09606e3983987b16c379020a533c2b8898751fc71906428638378551363c86d8732148f))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_16 : ClosedState 88 238 (0x14180000000000000000000, 0x20000000000000000a00000000000000000000) :=
(br 85
(k 6 13 0x3c8731161161cc3c8421844240dc7904f1cc42469879084090438711063c8279160823984487509215c850ce0be1743d07f0421ac2988b0e62a82a08331c428671ae21c4d88622a0b41843fa123f43f)
x89_h1_15)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_17 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000002b30ad4000000000000000) :=
(br 82
(k 6 10 0x12e0da16c7709709330424c6709316c7b04b09317c25c6d20c4483587b0c23c81ac931f61263d8750f220c730830b640c6c83b07b24c7f)
(k 8 17 0x3486b8c20dc298348b61b42f8730ed1821b43984e90f0ea1c47692e3d83881a47507245c2987125c47c7283112a39816c4ba12494238630d21c41ac4b83745c6d1170e64e90606d12a1c49706d0e24181c4970da2d84b8ce1064e8308430ae1ac4a89d1cc7706b0f61a41ec370190ae1b4550de0e63881d4d10d623e1443a8c23b4831be3c81ac3b88b8470721a47b0631bc9d0691c437c319090e23681ac9d0da0d618c69097212184710d316c7324c12c15c498aa194398470b909618c398c22321cc2548f8471941a43988a38819c45045054348da0b211c9d0788712e4348248e62e824c950b7274274338b61ac1744a8971b4770610b22463ec4f12a104398398ba3a81d8610e215c2a8f23f83791b1d61ac3888987108a18c6d0499d617c368ce1d617c318511541242f8750a22d8288710b60ec258431061ec358f20973c42486924a3343c90f1fc89))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_18 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000002b30ad0000000000000000) :=
(br 62
(k 7 17 0xeb06e0d2219090430c41ac348430ae1643b8c20930c61ec378470be1dc2793a13a418da0450e2498831cc3388987723e0ca3a8238773cc2e8338d63f83586908608e3f87306b20c758771e40ce1e47f1265281ac790791fc89)
x89_h1_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_19 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000002b30ac0000000000000000) :=
(br 64
(k 6 14 0x17c19ceb2740e2498e62220dc348670e607a194930931c46d07324e1ae2dc9d0ee2d806e4e9d619c3982383916c34c16c3908e368c21e41e44e85b31c0ba498750ee3f8a5)
x89_h1_18)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_20 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000002b30a80000000000000000) :=
(br 66
(k 8 22 0xa63482990923611c6d06915c46c2586518c0ca3bc970d213c5f07d04d20c2984907d166304630551ca2f85718414c1446301917c890611a20dc2686308a3386c8430cd12e15c610be1246f0450471a46b8898490d22f93a0511f413c5f12e3883d8cb0d118c378570d120c790410fa1e4104710db1241ec631cc1342f8730a637c3187124a0e6378ea0961542f87d0ce20c398ee0d24241681901e4cd43c8286508c43c388820d2258550530aa1c45f04e926398b62220ec2d87b0960e2398fe0f2072698bf02907a07c3b8920be194388530ee19c4709d1bc14c3b8710863a82986f0e21cc14c389260e23a8ed16c1d43b8fe0a64441b8498570da2d8298ea12c6120408a24c2487f0ec8888489712c124398890f20645b0751121e43987d1ec1bc2d879204a5)
x89_h1_19)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_21 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000002b30280000000000000000) :=
(br 71
(k 7 15 0x134938650ea0930ea1a4a50fa2547303709a31c398398d21dc9d09d18e1cc1a44a89d18c6707b05d0c21dc9d0fa1a43a86394a2a80842f93a2944084e8ce2d81ec390aa1bc790378650d20ec9304f20c2981a4931cc1a42490318c11c4189616610c2990220a1cc5b04b0b620ca52141e489)
x89_h1_20)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_22 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000002b30200000000000000000) :=
(br 67
(k 6 16 0x224528950da06514a3c88e0e68b8450a611245c368a518c0c63c8731122a83a8e21be1d4528470d6114299171fc7d832c388831e41c4551f444c3f84b0be204528398e20863e90a0d618c888688531ec4183c8831f49d)
x89_h1_21)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_23 : ClosedState 88 238 (0x14080000000000000000000, 0x20000000000000000b30200000000000000000) :=
(br 85
(k 7 17 0x1b4490e61c42547b0491d421c2d8ee12e0b40d8c21e41cc7d8430921e483212076164368670671dc184218490f2418fe22240819c30a3e32c4e9110ee3e84243788e0a61bc630771063f84505503e12c348c209620c7186f1f48507910a1d43e85f0fe44820c4a86f2148f)
x89_h1_22)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_24 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f88aac000000000000000) :=
(br 61
(k 5 9 0x1b4339820be19c378b71cc4882f9250ce1bc19c751e41266b8b70671d42e8770be1bc9d)
(k 8 19 0xbb1b20570630b61bd1b07e08d24c8f8ce1ac91067254348991dc1dc1dc5709e1ac1945f03d09e37824cc10ae3082b84116c8102f8570ee2d8470de08a18c378770b64888b85b07711c2f86f16e408808670ae1bc4992a0632044a84a8b2104254931a4254244630aa1dc991cc24c4a85b1321263986a92522a408da0ce12a24c24c6b1cc1f60b42091a126398cd1840ca408da388204168be06b4048b8ee2022383b8630b613c390408ee11a2f86b0fc0ee4683f09e288808960be2e88b8d22421ac288de19c434358732640c24c8590d63883782d8470de494990472042e8da3c84a846846a120de3386d073154bb039a1210ccd0370cb1b417c379320de0dc238670c6468f23a83385707f9132dc1e83f06108a0a41b85b15c2790204524c24c690ea2042042b8b63b8408d307a38830877122204498de1260ee2cc35a4a1bc7e8e60de1ac348688db0864047583a8da1ac811e49d))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_25 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f88aa8000000000000000) :=
(br 62
(k 7 16 0xb70de3397621a13c42d210a616c3786b0431647906706b1e45d8f11841bc0d8711261dc07c3796e33c7302296e0f23b8670de368114730d618c1f8470ce1dc378289ce16e19c3786b1e419c2ba1e0ce1e43586116c9104f0aa19c5b8911ec04f034b70bb0e616c3c8ee0fc126069130e22b8278ce1bc9d)
x89_h1_24)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_26 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f882a8000000000000000) :=
(br 71
(k 7 13 0x1f46708d0ce608218908aa0b21ac6721e13c7903d0ca1e43b8249d640c1b832a1e19c910671023041f47910d2445b07719a3043c890922242174430bd1641e4488d6398188d903b24c2284989e1641bc3986518c24c770730f21bc5b0931a49d)
x89_h1_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_27 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f882a0000000000000000) :=
(br 63
(k 7 20 0x114470ca0f41dc5b20417c338d20be2580685f12a19c248ae24e388778ba0e21246f04088e16c0942a8de174328ea09e1ac1945f12a174379220be244668328ea3d88c89321a13c39832a1e4e84e8e70810823a91e23e1a43a86f0e23e83e86d0ce3bc790338478c21dc470df11e2d8478f21bc99)
x89_h1_26)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_28 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f88220000000000000000) :=
(br 67
(k 7 15 0x608490ea3f8708258fe3383b8aa0511261649511b1dc2a87d0d220e318148470de4093a0a213c3f85b1d63fc238650671bc11c3285b1d619c9d1b41bc12c238771f42a83384f1822746905b0de4c88f1e41b41d43f8f20ce4e8f60431823387e8df1e48d)
x89_h1_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_29 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f88020000000000000000) :=
(br 69
(k 8 22 0x3184696e39c2e87309516e4c86d19c41c3986d182378254d522e264368ee0ba154308430d60d63889e0ce1244a86d11a2645706f0ba1843688d1322f8144750511541444c86b11a388378da4386a862a421ac17c6d1e40da15c1d43792a17410c2b90e2681f8950491bc2e85f1ac304388991140d40f8570e6318b209a2545e8430d611a2645709917c910c51e21043689189115c8c8991fc0be6f90f0379b61d44707a1b42785706884b39c7f0410ae1b42390e4082e85f10213c2b8358571bc44c838471dc11c2d8510aa1b4870950be3f93a0e72441bc990fe0d610c3f8f213a2645906f0f20d4288ea2048f0510da1ac18c408bd0f2478468ee09618c570fb0f211c4690e1fc7d)
x89_h1_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_30 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f88000000000000000000) :=
(br 65
(k 7 19 0xdd2702d8731221e47703715c4ca1e0f42121450f1d634c4588e16e3341b86787a2f80e43c8691dc0d21d4cf17c6d07e8771921023885b0f66789313c334184e71de3386e87b1a641c7f8e7182378338338da1e4870b710e1b41b4790e622c6986703d0e6378fa08b09c0883b88b1d41e4088291268b8451fc0e91dc2399e17c3386f0fe18611c6787521c9d)
x89_h1_29)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_31 : ClosedState 88 238 (0x14020000000000000000000, 0x20000000000000002f80000000000000000000) :=
(br 75
(k 7 18 0x15c4a8468ee0822424888b12a11a2b8de0d61644a8571cc4e88084112a1dc6911f0d23680d8610c60763142b84b0da2c8691d42346883108633c2e8690de1ac12c750b21b47903a89547c868691fc13a2c84d0aa1941446d2360da3487921c11a254570ee1b4208e20ce12a928cd1221b43883b8d7274878308ea3d81b51f0711a41c43c89d1ec0e4248510f21c48704d17a1dc348711d483)
x89_h1_30)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_32 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000002ae8ac0000000000000000) :=
(br 65
(k 7 15 0x43c318710ea2944687d24e1764541b83f1214942f8638ee3c82944f07e17c33c1e47114a3b8da0ae13c4647709618e1b52507e17c730731bc01a17c7904f0be3682185b09e17c770e61bc6103487d484758118370821f43798e1120722e83706a1340c41d8fa3c82886907e1bc731261b41bca519c06a17c398eb1843d479109242368f10453942945d8433343e4598b724c7f)
(k 8 16 0x18e2946681f8470ce1bc890630fa224990c72343ec238630790b64088d13211a31c4c96e11207263899039079224468992cd251dc13c0ee295210891b4409760a51ca5d8cd0de398174bb19a1bc5b0bb0e61dc528470de339260da0e50651bc529761cc0d09912649c8d86510217e264498e60933346d19c334788929123946c8f23d80ec358430c61dc691d60c61dc5f0961ca10c7b8e606e13c2384307e5286785f05f0fa1bd210630d61ed1d0e64c81ac3ca4a0e68e8cd17639416c35a2a07e9082183f294891250ae18c3d8470de19644c3b8fa3ec758e11150f60dc278470860fc5d94a468204730d21f43b83b86708e5289924c7f))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_33 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000002ae8a80000000000000000) :=
(br 66
(k 7 12 0xc62cc2d83e8368812dc52a5210916c2984309621e234278c61ac1f452a423f87c8e30e90de3f89286d0fe3b8e61e21cc2785b05f07e15c378a506f204224774843dc2383f1a61cc3c8674a415c328810e62247f1ec0ae8686f06f0ae1cc5f0a519c0d6929211fc3c4728731dc12c3e87745483)
x89_h1_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_34 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000002ae8a00000000000000000) :=
(br 67
(k 7 12 0x8d8218eb096444124448d60ce3187b1fc09618c4198e0f63f83187b36424841863186338f21151e43f86b1262d8338f721e49c32c2585b0de3c91b0190861ec598931fc14ca51cc0ec258430528ce1246b0b61c60c43b87f1cc1ac3787f102294630e51ec85)
x89_h1_33)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_35 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000000ae8a00000000000000000) :=
(br 85
(k 7 17 0x2643787507b91712640875132234730498e62343086b0ce3e83682b8611cc4c8ee0c70ee3983b86d16c8a91205f1cc3b86b0710ce1342f9110e64c83e9123c84983888e47c1c4770ea0ee2f8258790be4482f91a3f8668611b2234398408fe394448f60e606a3383a85f0991dc790fb21e3f9060fe43c8282388d1cc394388ee2261bc3983b09a3d83d8730fe1dc2384307e4483b8fa0e61f4228cd08e1d4832141cc1cc5b07f1e41f43b84521487)
x89_h1_34)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_36 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000000ae8800000000000000000) :=
(br 69
(k 8 19 0x994641b41d9261262881d91107e24c8d07f1264544b0739194546f0991262b82651912623224c8d0961262b8728de3984541b9114644987f09e232338398ae0da32c1a88d0e6378398930b6259021aa0ce0fc8109615c7d11d0fe15c41c498ce1cc378c607e00d0dd210770de1cc31a320ec0d6378770ce1fc25a2a4444994a0638891bc4905a0d63984b0a50ce1b42590218c234572141fc7585710a294398771ec104248eb20e10a888598770860fa35a2a1ec444658591020fe3c8932948702f8de32412c3f8931c41342985f204175130e520c3e87b0430ae4283988d21cab)
x89_h1_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_37 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000000ae8000000000000000000) :=
(br 71
(k 7 15 0x248e6848408a509621c318990832ec2ec5f8e608a164408de3381c86b1060e610c5d84c89e1ac418921861ac6c873176338f20790c610c3989312415c3189319c7f05b09611215c218c61cc19c5d8d91ac0fca50fe226124848430f24190a0fe0891e42d89208e1dc670c20ee429560c612c2b82f8de1124087b0c722a36ca504b10a1843b8892ac8b)
x89_h1_36)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_38 : ClosedState 88 238 (0x14100000000000000000000, 0x20000000000000000aa8000000000000000000) :=
(br 78
(k 7 14 0x1d84f03f1f40fc1d8e608503a558931ac0e62043c8238fa558931bc0dc558ee06e16c1dc3486f24c94849a420ee558f60ee0de8e83b9261261b83f0e10fa0f41dc3906a0b4ab2523f86791506e31c2f8398de1dc3bc7f20c4644982d8de1ec1cc2e95605a0fc6306310224c6b22c1ac318730f606e49811c399021f48b0470e65581c8630ea4190e0c62ec10c7306f0ee4985f0c70223481083703a10c1f8d610a1d4319061ec17c7f07b22c8f)
x89_h1_37)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_39 : ClosedState 88 238 (0x14040000000000000000000, 0x20000000000000002ba88a0000000000000000) :=
(br 69
(k 7 19 0x3f09e11c8107a1446102f8ba15c1e8511ac17c4746b1252041e8c608e15c2783f1d40fc6d0630a20a2368850851d46705906124612d1905117c648de0ef0ea918cb10717c11c358ba3881225ba4a12a2f85705f0ae428670de3987d87112a19c3e85f0ea3d8499130e61bc7707508a0e217c8105b0de3183183d0de358fe09317211cbf0e61262882f8b61bc99)
(k 8 18 0x2142545d8711661221227e8e113221410c4c96e948ee01e86518c0f4278b61c4298238ae1bc7d0318713e46d87d1cc4a8238630631943786584b0e63e8991dc254194278571f43886f0991dc6b03d07e0d4868778d311c0f4590d608e3e86e8c632418c3383f09e2d90204a8be10cd705b0e62886321a0e237c3f09e15c194670de429260ca144238f50531a62d8d10de0410d2949211e215c8502b8671d40d2328c91dc3d45f08e3e8668f50fa32434c7d8b60ee3790206b0be3c85b0de3ec910b305f1da3d48686735c378378ee498948571261bc2f8772647b0fb1661ac4641f42996e1cc598ea2264949486b23217e388911a4232174650b60f43c8c6091494898de2523d8388370de2522b81d8823c41bc348da19c8111701222e1bc630fa4983591d1260f4399192647f))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_40 : ClosedState 88 238 (0x14040000000000000000000, 0x20000000000000002ba80a0000000000000000) :=
(br 71
(k 6 13 0x494378510fa0a2348348ea1e42443d93212216c22c5107a1221ec7912a1bc6ea060aa48c5f85f85108e1bc7521a08e1dc630c30c6348318530d22b90a063214278278fe19c26465065132398690d61dc0e46f06f1ec93)
x89_h1_39)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_41 : ClosedState 88 238 (0x14040000000000000000000, 0x20000000000000002ba8080000000000000000) :=
(br 65
(k 7 15 0x13c1f86708e1d23581885b07e11c7d03f1c43b81f823a222142b8771d419c2143b8ea24419c48877204630f508e2143a87704718c1746b0fa3781bd2907f1f43592619e11c2f8771261221f46f1ec1fc074238328851fc9323c0ea2b83f09e12616c670be1263b8498910e61343b8de0be0f4228490ea1c47f11623c99)
x89_h1_40)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_42 : ClosedState 88 238 (0x14040000000000000000000, 0x20000000000000002ba8000000000000000000) :=
(br 67
(k 8 18 0x898860862d84b037a3a19c2681e85b0b211c8124c24424c3fa461242c8810671a4531e60a216424c6f0ce1b2348348da1dc16c2386f20463021895114688930fe18c238d604712a1fce506b12a14c7e86f08e408238550b23b8630751b47303288524c12c431230b2298408c60ee2046b1f430c8c92108612c11c731760a6164204770ca318f20aa24424c4288a164268470fb0a22446b0391221fc2386f1b40c48986f08e40808e1ac51244428550da20463041102164278fa4588586308a13c678358470be36821853454244770788a20541483d08e3ec379164c87a8144f120a3a4648b61921d4488fb0a41e8470510821dc6506d0ce3489907508e23c4c8f23d811e2f87211c11c7d0471bc0e4329320f230c4c8c645c83)
x89_h1_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_43 : ClosedState 88 238 (0x14040000000000000000000, 0x20000000000000002ba0000000000000000000) :=
(br 75
(k 7 16 0x498d722608b24c7713209917c928dd06e388459050931161744c8be1c46b0da11e48c23c2b8511322f8de0aa1a412c650d313218c5f1d414c388630d63c82f81c87124c8987520c26449832a36106358fe1130a611c8b06346c1fc7084b08e358239064383a89910e0d622c931cc44c3a87303b08e4386908f2642646b04b1923b81c87120c7b)
x89_h1_42)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_44 : ClosedState 88 238 (0x14040000000000000000000, 0x20000000000000000ba0000000000000000000) :=
(br 85
(k 7 18 0x731d4951024444c8398f21f4134831250e61c44c87d1061bc930e10fa2043c8631dc11c11c2e8d61f43282e8e220c2f83e8e11dc3a8fb03f2647f06f0951cc418930ee08e3f875214214498498852fc8387718e4586781f07e0994143288e08e3a8570be1bc0dc168550fa3242f8ee0ba17c7f1ec0f61d50521e0d24149909317c03e498e64b82282f8fe3843b8418930ee3e82c88311c87)
x89_h1_43)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_45 : ClosedState 88 238 (0x14010000000000000000000, 0x20000000000000002be2288000000000000000) :=
(br 65
(k 7 16 0x6f06f0b6068490228d2134068492441ac788372121223285f0964b88f8cd1ce25c2484b88d17c1862f8d20c21c47705f3d467038889242888748b61963b46906b12e2251f067254224771cc124868cb06a1ec1ec5f0c212c388750cf12e12c770c60ea1941a84b1ac1c4731e410c2d88d05b0341e4670e60f47d)
(k 8 15 0xd60e24689506f2243e82f92216c2cc2442446d091454398488ce0f24543696e225291dc0e315c2781a19c7282f87311a378650ea05b0de0684a86f07a338912cc0d63386d12221a394489052ed291ec12412c318771221ac2446f19c1ac3787b18412422435a3e0ca348771cc1e212c3487b2ec668910ca1842f87316c0962482f88d0de3386d86f0d68587b1e48f0eb0762443683783b0ae0be1c436a52444bb0910ee2341dc388f20c42a8c606d1121dc4910b1d63386314c0d20c4890890f2378468e21dc1bc258ea2442243888d1222f8d60770ea468788d61223283708d11e1d43886f17c5b0d309608c1d8530c619c4843b8d62c823ceb08624a1dc6b1cc0ee878368ea14c3588f1ec97))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_46 : ClosedState 88 238 (0x14010000000000000000000, 0x20000000000000002be2208000000000000000) :=
(br 67
(k 7 18 0x250922342a98e1bc0fd1524e39c47c0a83107e12c9112721e2445b0d21fa4546c8cd1221122f84b1b41062451f1b21a47305511a7a8ce0cb0869087702245c1c8278771343688883915c19d0d1e40892cc6886d19c12c3988d1e497)
x89_h1_45)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_47 : ClosedState 88 238 (0x14010000000000000000000, 0x20000000000000002be2200000000000000000) :=
(br 63
(k 8 18 0x17c3186b22232d250590a62243986b0be9081e88491a17c23a320f2112358430960f23186d474076358530be4b80dc690921e48586320c0732ed210323d4258530d618c18c7908d16c6108709711c3e8bf06b0b28f85f86112e3685f8831142e83089717c7110b0c625c2c82f8da3a81e4910e23b80ce419760be1cceb0f111a11c218cb09616d1d0470de16c398e2106858870470de20c6b2540f22482d86309640c670590d210c2d84b0c68582f8630ee2546b23c12e0682f84107611c358ce23c7b)
x89_h1_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_48 : ClosedState 88 238 (0x14010000000000000000000, 0x20000000000000002be2000000000000000000) :=
(br 69
(k 8 19 0x2489298e17c2dc2785f1c41243985718c0a2929190ae0e6318ce09a12c1744a8be07e4688285512217c2e89547c1445b1bc45c4489503f0b63084308d1bc2542285d0c22b88a8731647701f8a216c1e81e8de17c6d01507a0833c4488432340b446a321aa2f8fe0954641f89288d18c2b88c8ce1bc4644886f1dc0c61bcb91aa3f8d61860b42a81b91a1042583386f1cc8c8ea0512fc4191f05f16c16c2b8ee1bc8f05f09e1fc3b88f24a1bc4884b0ae096398398c63c81f88f09620c1683720a3342082a84b48c878668be0861ac2b85f07e1bc7325c09e0b62c90512a134414398911bc1fc8903409a17d1f206364670571e20ec770710de4b88f1ec1c4888234c70790e21dc3d8760d42886d1343642587710c6883904709632c7f0630b6444570cb0ee1cc2b87f45c4b8368970e21644886f1ac87)
x89_h1_47)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_49 : ClosedState 88 238 (0x14010000000000000000000, 0x20000000000000002be0000000000000000000) :=
(br 73
(k 7 22 0x12e17c8b10e1a421c2b8ce0e21a45b0ca1844882449703b1442d8651b44646e86510e3580924487104a1942a85d10e4b8910910ba11c670b6112368611bc25c8784f12319c124610ae1b4378cd0ca3b80ecd70ee2fc4b8651ec0f6244971ba1164385b0971a616c6f1cc1cc3b80d1f43741dc732323f812c4389212e308168910ca15c670fe4183bcbb07b1fc8f)
x89_h1_48)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_50 : ClosedState 88 238 (0x14010000000000000000000, 0x20000000000000000be0000000000000000000) :=
(br 85
(k 7 16 0x12a1bc4880e4378ce3d83084f25218c17c6d0ba3c83d8671ce3e83582da121ec8906d0b218c19c951cc05a338ee0eb1223c90605d12e1d46d0be20c20c108c61dc7f03287f122338948770de3c91e12a092254d302d19c9309507312a234d903d24c8b)
x89_h1_49)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_51 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff22a2100000000000000) :=
(br 58
(k 7 13 0x630ec1847889610c212234268950de828d621223c468e11ea0f223c1d9ce2a8598510950ec37c6886f0ba358430b3112468be1761e4318651a4114309170de0de469251cc11c3191b05f0d23385516c2cc258690b61cc7f)
(k 8 17 0x3987f0f219408e1dc791121b40dc9508224416c288e610a2443689517d1f0610fe1e4488671121cc194308698612443c8590ce16c12c2a9121cc4909109612216c7f0f236c4487349436c2d87307e18c23c8906312a4046b17c8d0bb09616c2345f113214368318850630be4691f1e41e4488428be3583c8910961ac2545b1cc3ac8915c2ec3585b0890fe928124730b618c338770d617c8d0a60a61ac3b86d12a308ba09619c19c5f08f0d610c298f21dc214318d51fc18c3f82f90a36c2d8da0c61ac648910a211e18c5f0fe4248911b1cc6905d12a1b44480dc630d68f8224db176195251220aa092488488ae19c8d0308f22444a8850851ac48c570db22434c8d17c2448f86d85712a4685b1cc6f))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_52 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff22a2000000000000000) :=
(br 56
(k 5 10 0x42d250861a43a85d91a2460dc878428be1a4630469762d84686908917c1a42f85d1123a8d607e15c73)
x89_h1_51)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_53 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff2282000000000000000) :=
(br 65
(k 6 14 0x37430851494248288890610ae06c15c890e611c478d206147c1e8c61b84885d21e8b82089524a44c4344785b1a42e8a604b34c878470c61fc308f122e3a8649230f21cc71)
x89_h1_52)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_54 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff2202000000000000000) :=
(br 67
(k 6 10 0x908758e942c1bd1b04b2441a42d834a2210c9486f2ec46c224671ac0e2254eb2362447303c86e19e1c8450d108a1b43c8e214c83)
x89_h1_53)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_55 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff0202000000000000000) :=
(br 73
(k 7 19 0x10e3f8670ae1451f1ae41c328418530aa122184570b60ae1944183919c850488fe4682146722444c2149111a06e448d61121122886b0aa1642e8650c23b835c8d19a1224287f10e06e104918872246f07710e19221c8508722411c2a8a2348448c90c645c2e86105b1bc3f8771b41d62148720a0de8d85b0f70ba1843b88d1643d4428d6388438448b61c41dc6b0da1a473)
x89_h1_54)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_56 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff0200000000000000000) :=
(br 61
(k 7 16 0x6312a3b43684112224a2982883996e43c3a87685d0ea2ca2e0910a620c47a4a1c81cc29a4a1d45503986d1e620c48a4a1d46111316e3343a9251c42141d42ea2e3b4688fe08618c3a84a8e6468928cd12209e1645b0d209e1dc6d21e0d63892620a0ee23c690e624c6f)
x89_h1_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_57 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000002ff0000000000000000000) :=
(br 69
(k 8 16 0x748950e212c12c878550f2334398ea0a20be1744a8850e68f8750390be1746b05d14c630552461b42f82f8e61048f8de1123242885f0951cc2546f05f1de47c8503d23e1446d044a3e10a3582a84b0be1bc6d0b23c8ae0b91c4758428d60523783885d0c23982e8bf0a247c6d24c12c2a8b906f0ae18c49a461e215c5f0930ae18c378e6468164268951bc48c498d61cc3a8898630a211c6d1230e63883a9e612a1d44288d46c0d42588d10a3c90e1de0e48984a84147c478878551260a2235231dc7b)
x89_h1_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_58 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000000ff0000000000000000000) :=
(br 85
(k 8 18 0x11312642c1fc3b8e22541cc0f9050aa1442186712a3a818cc50c242c3dc3b8da1c41b47f1e42cc5e8470610de3a8772143248384909517c3a91211f0a23682c85d0c2254730ee1ea388850471d447c288751e48b0238551d43c8852120763f88923c48c1843f8be4143a82f90707e4582886b1cc8d0511252243987911e1fc0e69286b0fe4692204d08a1c435a463841a4898751ae3982b91a1222388b88d0924490e0630e614d2521e1d44588d11e1dc7b)
x89_h1_57)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_59 : ClosedState 88 238 (0x14008000000000000000000, 0x20000000000000000bf0000000000000000000) :=
(br 82
(k 7 18 0x4b03918c2d84883c8690da1c43b976298348750b61dc378d605912a478470ee1a4368530370c2359111cc0a61e43986f47c7b05b06b3648890e0b61d21e4bb1a60de3583888f1a414c7b2141ac215210ee1cc6d90117c1dc1b9110372141dc7120c23c289130be1dc104368a61d221c2f86f1ac2ec2685b0ee419160ca2446982889108e8b83688b41422c590591a422c6b06f17622c871170ba11c3584920c93)
x89_h1_58)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_60 : ClosedState 88 238 (0x16000000000000000000000, 0x20000000000000000bfa800000000000000000) :=
(br 69
(k 8 24 0x2f84d0ee248410a221e13c2e8e20aa13c268730ee09e3785f86f0ee13c5d0770de0f4512242245b0738da19c208b20961641685105d0e62484487f16c7903f85f0ee16c892461e4248ae0730f28f9071841843c8410b208212c168591c41e42e84f14c4187e85709e1e413c55224750390ba0771442b8c90ba17d1f1f431c3a81e8552247b07d1921041b83d06f4140fc2689617c07e8f8e60c21cc792044643c88307f17c7088c855224398278570be19c5118c18e1e46f06e15c2786487290615c388ee0721043083d0a21cc672140ea1fd2309a0ee3c85f05b0ee3247d0430fe12c710e508e1cc8121c31c6d85f04b0863883f85f04f19c810710be1fc5d11d09e3d48a8610ba4191a07617c1642f8de20c20d070468be0ec8724410c9082e8730de1dc890450ce234368ae1841843784f0da3a8728f60de15c338c60da244830d91c239c3984b21495)
(k 8 17 0x3b8570fa18c1f85f1e417c2b87708e18c2287d1cc1043985b0c60ee3d85108e0e21cc572141ac2f8571842042f8298631dc1f42a85f06e184288391ec184048510d6398358ba3383e8c50be0b618c2f8963fc0fc2d88215c1e4670cf22e3dc5d1fc10c214731231fc394608ce2323090609e0ee1ccff0570b2888390733742f8398791c44190e1ba0742e84910213405a9290f092398298650fa2046d8de0de1cc6d8be0ae19c398c618e4741d82f83b19c2b8fe17e08a468328851fc1e46320c0fa1344187f4948786311a0fe35c5f1ec08e17cd31fa20c3187f2324480fe598c730c2986f0fd22430c3f86f1144690e4883a83a84f1cc2f82f8751bc3b84886f0e61dc1cc8d06e338338f608e114870378870d61d8510ae19c8508d20c95))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_61 : ClosedState 88 238 (0x16000000000000000000000, 0x20000000000000000bfa000000000000000000) :=
(br 71
(k 7 18 0x3d8772344082d98203b0be468c90671d4328fe0cd3146d8570ca0e42a86f2160c20e4831e40b6608550cd0fe3c8611f4104288268f21f44088c85118c3091609a42c8c87f05d08e19c328c64882347903919c2a89121c0ce4883d8830ea4592a1920ec0e4830c944c35c6f12308219c1d9020721bc3183b24415c4192a428324850570fa3244085f1fc89)
x89_h1_60)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_62 : ClosedState 88 238 (0x16000000000000000000000, 0x20000000000000000bf8000000000000000000) :=
(br 73
(k 8 17 0x1943b8fe18c0e42490634c1241e82184f2423383b8c220a21c328b607e13c338871b4810530c23886987125440c30862902254388e60de4143388711e0611943888f1fc8505507334c8588310e1bc164418871fc91121212244328850c20ca2d8870e61447d0910de0e43681ea3e122839130612042e8730a245815c3190a1ae214670e21dc3dc478fe0e22143b9160b618c388e61f48d03192220a1f43790a16c4743b88724a398245051ea0dc1f84f24a15c3b91623489)
x89_h1_61)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_63 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff88ec000000000000000) :=
(br 57
(k 6 10 0x650a2234474288690b26f83285106b2343fc238651dc450bd0d71ec3281944911c17c5908d1ac710bf07a19446a2611a44c228de09149c228890470ae3088d08d1bc5b)
(k 8 20 0x1021dc5f8510de2349383b86f06f0f62352730416e3d86283d08e3886c91a1643086c8951bc7489384b1d6234630d607a13c8122c116238c90c90a24842391208e3883d8770d64a86f1271943346907708b3648d19c4943d82883d08e2041448b11a3080a2278431160dc770f62c843c278471dc1ec468c22b8928c308a2e8651290ca0c23b87b19c19c19c770f6394848d20670c29487b1ac38c1b8d50f63782387b07a2521dc6904f1bc3591211622412c468ce1bc632442dc3084582f8470ae6683d09e4088281f8b211c2b8e21940b22348b182194670670571023d86524412a6f8bf04f2046b87116e35813c2f8672043d8951a42442e84591a378358630de244469122d82b83f0be19c0c28f83386f1747b06504b07e15c2e8b60f42782f8ce4081e86f0b6494890650a216c710cd045244388651dc6d))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_64 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff88e8000000000000000) :=
(br 62
(k 7 14 0x7724e3040aa5b83f0be11a1447722c1dc4686505f15c3781b88a4a415c4087739c9102aa4a3d4868238652443789e20a4943b8bf23a0ca15c510de3684943783f11482837a261c47306a90516e2f83f0810d22244709e22622c87844a122b86f16c3c446c610e609e2d88b0c10ae3c4458731b459)
x89_h1_63)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_65 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff88a8000000000000000) :=
(br 66
(k 7 19 0xf72242887309a16c3088b41422ce50631161b822d052545f08911a0a24a43e84d06518c448be928145250ca4744743986516c4685f88911a3888e0b64344f06311a1440fa224bf16e8e8ae23e0e2194810d62345981c4d30a23243588d35c670c50923b48282285b1cc6f)
x89_h1_64)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_66 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff88a0000000000000000) :=
(br 63
(k 8 22 0x184951020468c211a2f92a0924087b0b61ccbd05c92a9484692907e2f42d8ba16618411c2b91a2043b8ca0e62342aa2e0ca14c3b87a85d0b61cc9511a3bc6304705a0d41e86509e18a4691f05b11a1945d2441944948d23e1747d06507a1746d018c8b254238531221f46f05986d1228f8ef19c17c3b82f8630ca4883b8da1821947d1a40ee1cd170fa1bc710208430925984f0c60f43cc5b02709e18c5b8570b619c6510309e18c3992a0ec1ec2a87345c244530ef11a2388b90d0e611c710571f485)
x89_h1_65)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_67 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff8880000000000000000) :=
(br 65
(k 6 12 0x8d17a45c1dcc10b70b6488bf0de07211a4883108211a248690771c47f07106545c798bd0eb1ba3f8da03f06e5f86988d1fc3386f214244278eb1ac2dc2cc7f19a1bc7d)
x89_h1_66)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_68 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff8800000000000000000) :=
(br 67
(k 8 19 0x304630ee0632444a8b2144244898aa0390b2488cd1b40fe5f8f12141b45b0e51023280b83f092214328951cc2043689106d1221b8730b63581042c8490e68d90b246246104851170c61fc910ca3781b45b0521444286f06f1023283792a0d61444a8651cc670730c10be428729220ee3683b8912ec2685d92a3482145107a11c328338bb0fe378e2047045244c30911ca19d2506724e1b51703d14c464238711bc890710491221b8448b610c1b4488ce09145c318ed13c830e717e1b41e8918eb144378650470ca1bc4f03b0ca2a85b06f0b6448458d620c7d)
x89_h1_67)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_69 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002ff8000000000000000000) :=
(br 71
(k 7 15 0x1de1f49391b0bd09e11a3085b3042ec0e42085108e3388311908121c650390c23bc691030ce358768ef1bc434848430aa0c4238fa1b64490a22612a4642d8468de18c62861304668248892143284a8d207a3e8e62161f48d8eb0f6204348778812147f)
x89_h1_68)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_70 : ClosedState 88 238 (0x14002000000000000000000, 0x20000000000000002bf8000000000000000000) :=
(br 82
(k 7 17 0x6108b1ec4246908b1ac08613c911bc0f61bc46a0a1dc7a8ce1163684682c8ed2fc358e60da1cc7105711619c22c6f16c3bc8308b08b13c22c6d0e63e82344504e1cc3b82e88d4a41a4468730ba1b438a2e22e14c1683f1860481c869106318458fa3f81161b8be15c278470470e615c6f0471fc3390a0ee3346c91e06711642c3fa2e3bc298ed0e234422c2d87f1f487)
x89_h1_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_71 : ClosedState 88 238 (0x14000800000000000000000, 0x20000000000000002ffa348000000000000000) :=
(br 65
(k 6 11 0x90830a361247a88f87c8610be4687d11f244671230320fa2343aa3e398188911020ce1ed1f1ea39c790910ca2043a99a2363d4248610ce39c69)
(k 8 19 0x1d40dc31a4e1acc11021b22324a415c3e8812344302c89229831c27a522581b86908d1bc34437a363d84692301d1bc6b1e4204218218de17c08612c790c61dc328258d20be3581d85f0c6378920761ac3d8328c6082378218811f51b244021a061346f04915c358870f63c8268870490fa929220fa3086a8452041e4308911941f43585708234836c358571e43d4612345b11f19a01e11c378f208111c2a8630ee3a8408c21021e41e4530720ea2042d8be3e82984b0b618c691090471e43e86f07617c91031a46324358810be468ce2120a42c86308e2361646f04d0861642e86b0ca4881ec3aa061ac5e91f08e3c8358c217a1841f92303f1b21846f06140c2391a079134308438d62d811c2d91a244308631dc184488410ea3483b8cd07a0623643ba3619c7d1cc18c358772121943786a8570d6204610910811845b11d20e03c128d50761247305b18e3043789119c95))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_72 : ClosedState 88 238 (0x14000800000000000000000, 0x20000000000000002ffa308000000000000000) :=
(br 66
(k 8 19 0x36459819c6f0d20e43085703908e408208db23453037a022e4848348871c23bc1310111a21c531093445b0390ae2583785711a0824088612a09a339090b61228684684f12a308570c3206218c624610411a918691e40083d0ca07c10c6f1f238c1bc848690aa2d84092217c4a8d624238c7c84d1211140889511311a218848450d2358e612a0be1cc9186b0ce0e48d10b03a3dc4a8de09a1844506f12c424234308ce3186920c1342a84909e1144242a8a60ec2186306f1022583c8e60e6238238620761542184b1441022184b04714c234631843b811c2b86311a6d8d119e38c830c903e0a4238831a475)
x89_h1_71)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_73 : ClosedState 88 238 (0x14000800000000000000000, 0x20000000000000002ffa300000000000000000) :=
(br 63
(k 7 16 0xe439459234234278471063a8468821762b82f8750e63484688da3e328248410730820ec6904711a20c7504112c42c630ae4284185d0c61063a85707519c95031a3e0be349220b70be1048d1032143284692a3587b86286b47c4290208612c2d88583f0ae12c489061ac7901d0ca1d44a9170820763c4488eb46c7b)
x89_h1_72)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_74 : ClosedState 88 238 (0x14000800000000000000000, 0x20000000000000002bfa300000000000000000) :=
(br 82
(k 7 11 0x18c124438811064883d848906232114328d614c7f11b0c63041947f1220ca234488d6122418ce18220c2446b0f60fa2346716c1441fc910b2092164488d60de1f4308b6106348e623213c3f8c30c318c2d8730450a61bc6b0630861343587520c85)
x89_h1_73)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_75 : ClosedState 88 238 (0x14000800000000000000000, 0x20000000000000002bfa200000000000000000) :=
(br 68
(k 7 14 0xf4238218371bc1d83489a17c2443583589146c12c218530ae2490f1e418c2a83185546c1bc18d1f1242440f51f1143482a8630fa2c8638911ac730db09609639863176234358ce0c710e3382e8870f63c8938630aa3989116c2042f8670b61a4258570410ae3d8468c60823582087d1cc7f0488ce1542d8408fe5280e8470722120a4238ea08e2442d8258730b619c6f1a41dc228750671a4510470b6144630ae09616c3986b29485)
x89_h1_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_76 : ClosedState 88 238 (0x14000800000000000000000, 0x20000000000000002bfa000000000000000000) :=
(br 69
(k 8 18 0x1121e411224a4a04d1e4114910791cc47c6707a154308de0721443082f8613047b02084b0f63f83386142c20cd10671ac7504b0be1f44885da4a4845707506b0fe1ed2506147413c399123183d8208de24a3182286309a3a8b22321e40f4418eb0de1e51f2040aa1ac308de1ec318398ea1762b8208d90ce2c92a08212c218b90be2243bc418ea072184288c615c0b4258410be15c812141d644c1e85f39c0e43f99212a1f44089120c2dc2f8c31bca5)
x89_h1_75)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_77 : ClosedState 88 238 (0x14000200000000000000000, 0x20000000000000002ffa8c2000000000000000) :=
(br 74
(k 7 15 0x23e07e244288948aa3783b8be07e0be12c6f0ee3082342fa3e3387d83f1b4124308d10412242b91904d1121127a8963a84641f84b1d42f8268c20be15c6f0ce2c817c488ae0be154488de4643a88c86f1646b10524a0d61bc3f91a09e1642f89115c8c8c60964142f8590d618c710308910b2378338c61dc73)
(k 8 17 0x4184b0a67e88a84b4744709e0fc1042585b0c21540fc2784307611c731bc1be638408790c23783f15c1bc5f10b0530d66287d06a17c2887519c0aa3784f0be15c4742e85119c630670de10c1845f1d60ea1e4378ae45412c2f8630fa32c811642e41d8510ae0a2338830593842f81c8d90b24547d028a320fc7484309615c731dc494128451fa0d41bc25a2a0dc1f4928aa11c7286591517a16c5705f19c164918571dc37c759150f23a8fe08e0fc12c1f9020812dc6304188e0fc8d03f11241448c738d637820c6f13c1cc1cc4698e1063784b15c2f43991f07d0a218c8d19c47c5f04724a13c2f8670510da2242f86b1bc1bc5705f0ce318b2086394358918830832342186b1bc1bc571dc4944186a8ba096378490ae11a3183706b0764085f1fc91))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_78 : ClosedState 88 238 (0x14000200000000000000000, 0x20000000000000002ffa8c0000000000000000) :=
(br 61
(k 6 9 0x6e1fcc707d2dc17c670d91dc1544684685f08d2052905f11a2d87905f18c9102d11a0734a48287147c3a83a88d18c95)
x89_h1_77)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_79 : ClosedState 88 238 (0x14000200000000000000000, 0x20000000000000002ffa880000000000000000) :=
(br 66
(k 6 14 0x410961542f83b9c20a617c2386f1cc16c238730ee14c2785f20c1542f8731441542f87315c1cc2f87b18a1443a8ce0673e46087b20a318638730f60da318570379060ec338d64a87d)
x89_h1_78)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_80 : ClosedState 88 238 (0x14000200000000000000000, 0x20000000000000002ffa800000000000000000) :=
(br 67
(k 7 18 0x22a08e18c314208fe5f917038882289070790a22b88d8312161442c8ce0490ee2187f0b21c40b6144271d441c4511d1e23188383b0a2268570570fe1d4838da11a144378d62362142887119c9505b0ae1bc164670d60ce3f8288f609a248718770ce1ec2b8aa1b412c3d8168b21dc7906b18a15c3d8a604b38c7b8950de3ec730590da11a919190531e4618c64883984d0da18c1085f0ce08e3583c8a64086c8718aa3847d)
x89_h1_79)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_81 : ClosedState 88 238 (0x14000200000000000000000, 0x20000000000000002bfa800000000000000000) :=
(br 82
(k 8 22 0x2321847912a12a3b8278be19c4148b8de0ee748104308791bc8787f0be3682f84b0f24649105708209a17c6d0ce2c83685d12a1e42c8c604e4641fc630ae0b23388c85909e3b8618de17c6b02e8ee16e1dc2b8d60d61dc2d88319c1fc418c617c12c898410be378378630ee19c5922420c298f30be1bc244748791dc1e48888e22e19c368b21ac17c631cc17c12c398cb4a41bc2d85f2241f88c9071ac1ac3f8c604711a628630ce2c90207e10c2b86f06f11c20c3b8fe24a1cc4f06f0c635820857164748ea0fd22a1b41396e0fc0fc278ee0b620c670be0c21047f03d1961dc891f43bc4684f16e17c33816d0507e378918290ae12c2f9131dc7b07508215c31c2f8d621213c2f8831f417c3987711a3383785f1b41b4318570fa3d83386b0ae18c812143d445c28a263ac19c1f84f0be1fc8d0f30e618c28a4249487)
x89_h1_80)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_82 : ClosedState 88 238 (0x14000080000000000000000, 0x20000000000000002ffaa04000000000000000) :=
(br 65
(k 6 14 0xca13414845112144348492442442484312a46c73037922114688da07e122468690f11821b51f1ce3d46701c8521dc3184724a1442f82f8a63c819c1a86347ccd)
(k 8 19 0xc68e85707e10c6c84102786315c598150824283786b08e1a41bc431b424e484358ca32446c6f1cc1cc3488503d0a23186b19c13c398338ea1f64484b0671b210c608c6112358b60733b46191d0d23447b09090d0d6428d50471b4398ee0f209614c3982984b1dc5911d0822d83f8790ee2b81d84b10a1fc551191a43b45f0890ae134408928411242988518c1cc3185b19c22e2386308a3688883f90a1a42d8111b208212c3189a15c1e47719448c2686310217c6b05323210c2587d84118c2542f8d61c63ec3c8430fe398671bc0f22891f0d22fc298358633ec4743385316c7b244104628571170ae314208fe07b47411c5722e3c80f25d8ae2d83c871236076918b90b606518a5f83b1bc238e61660e6628318250764a44106b0c614d1720e0730c67c85f0f64a4572442161e42688912217ce30a214c0e44485912a2446b19c8d))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_83 : ClosedState 88 238 (0x14000080000000000000000, 0x20000000000000002ffaa00000000000000000) :=
(br 62
(k 4 5 0x1b23f86f8fd1e41e44f0791761ec67)
x89_h1_82)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_84 : ClosedState 88 238 (0x14000080000000000000000, 0x20000000000000002bfaa00000000000000000) :=
(br 82
(k 7 16 0x6b0c614c3647a84b0a618c7f0911122342b8b622e10c358630fe1146d0f12523384a48888a0a42983289511a224488fb1bc730672360a4298ea1210fe1dc218630b6378531e4096488278e51cc0dc228911b4224670531e483038a3606220c468ce3e81e83722a1cc244f507d32c1d5110a63d8298339a20f219c208de0ee19c1c8791f485)
x89_h1_83)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_85 : ClosedState 88 238 (0x14000020000000000000000, 0x20000000000000002ffaa85000000000000000) :=
(br 63
(k 7 17 0x2d8ba21409e0f45d0ae3082445d0ca1c89288211a2482442f853174429121221243286111411a928960ca0ba17c9511a12223445082124114890850c2338c60cd07a2e81c8ca1242541a8911846f0151e61bc778d209e15c064208570924a8691d432c4284b0c636871)
(k 8 15 0x470d3092318690ae1bc8504f10a0fc2f8470ee368378b30d63381d5190a20de1e8368850ae3285f0ce30812c328ae0573341884b11c1f84f0810cf494768be04716c2144511f18c6708c8812cc15c450b618649c2f8c60ce328ee23208c258fd0be10219c631bc9102885f0920ae8990a0c616c18c378be06e18c2285b194144268d6174910850be278488488d60dc1ac448be122318ce091124929190eb1d43ac2d8910ce13c5f1848d0849763ac638431a619c7105d82b84b1342d8d32041f85110108e1ac690ba0323842380b0423781681b10a0961c430889314214328710c28f81f8148891342d8770712145103f0be13c2b8891d42fc6390919e1846b08511c8d01d1f62343784725473))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_86 : ClosedState 88 238 (0x14000020000000000000000, 0x20000000000000002ffaa84000000000000000) :=
(br 60
(k 5 10 0x2688930c7681d84f0a21dd1706e0470ba618f618a1dc328c61ac45c53)
x89_h1_85)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_87 : ClosedState 88 238 (0x14000020000000000000000, 0x20000000000000002bfaa84000000000000000) :=
(br 82
(k 7 11 0x1dcbb09e3683a8650da3f87306b19c21e124378e60f21c47f05f0e6339120ae0dc278670be07e3783c8fe0b70fe3984b0be1bc772441cc3387f2344247d8470c318c30c728fe0d64242786323418c618771f62288c9a21ca244398de0e617c3c84b49485)
x89_h1_86)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_88 : ClosedState 88 238 (0x14000020000000000000000, 0x20000000000000002bfaa80000000000000000) :=
(br 62
(k 6 15 0x1190721e41946307e0c6228768670fe2f84b0cb07e378318791441442d8d50ca0fc658ba10a12c2f8f60372442182b8470be3084f0fe1ce3383d1ea4683042b87f0724294a04f18475)
x89_h1_87)

set_option maxHeartbeats 8000000 in
private theorem x89_h1_89 : ClosedState 88 238 (0x14000008000000000000000, 0x20000000000000002bfaaa0000000000000000) :=
(br 72
(k 8 17 0x10c3985b0be102378398b30ca0c62985b0d617c1a43c8ee9085982588d0e63b8530550c62f8298ba21a14c2f8ca9285b8ff06b19c2e9114a431c2b8b70ce0ec1e4468c614c3585f1ec04e0fc3184b234076928ae17409c218de0ba2cc5f1f41ac1cc349190de18c650670ae204318ee12c11a2b8670fa2f90a05b0f23d8318ae11416c1e86b0ce348398de1d612c2f8ba4482587b0c60de1751d0ae1661ac3188919c2092a0d60d60a8f51ce0a63784688211c1ac1d8ca0890f6104bf0ae18c338be1ce0ce2f841254a5)
(k 8 18 0x4642581e8e616c2383c86b0de11c12c2f8b60d21c47b0470de0f4812243c42b82b94a1b41043386f0631b5250c905b1941743884b14a398308490ce1b4634742fc298410ae18c3386d06d1ad2902a8ae19c7883a8a51b42086f1ec18c2284b06d1ec1ec398ae0be3390a1c22f41f83da3e11c16c3987b0ae12433a5221e11c2f86f24a2c82d86f0da3586e8d30de319124a8728670bf25245c338eb1242083902d8531d42484b0470ae3985f1840542b8f20de3e42483708212c2f90224632c8584b0d616c2081d84b0b63386f49417c5b84a8ea0b6928408ce3d86c8788431643a8410722220e42585d1844942c8be3e81cc41072124308398ae19c850b905a2121bcb7096096154490e617c34c2a86f042105250319be34c2f8f11c23e9121b24a48c91d07e0ae19c852948d))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_90 : ClosedState 88 238 (0x14000000000000000000000, 0x20000000000000002bfaaa8000000000000000) :=
(br 61
(k 8 14 0x5b83f4841b8eb1e44947306516e0372ed2519c3c4908eb1050a22d8c20374849482f85308e398948b63c4850552526c84682b853082928550878610ce17cbf07a0be1cc8d4a41ac1f8670a60dc378f224a19c3b8c608e252428390aa0ee318215250aa7681cd250be468b64889484286706d30c29a4a24a30c298c60e63885d8530ce468239a216e2446f25419c8d8c10378b619c788c12540e6068672241341883f0611122d811c810e619c1d8d205216c378ee3d4910750a61023b8378371ac4741d8570d62f81c8411f4394218570d6448828430a618c91214a5)
(k 7 13 0x228470860b419c2382721407e12c6910217c2e86305f09e529221840be1bd1f22212c2d8cb10a0c64891a2121940c23a8811123788d2541e43383c90a0511e43391a0df1e43392225443c2a88504f2224842d91a12443414ca50a518c12c89244b30851c231417c398398b62148d082869204334a524409c4281484705a4682584d0ae0da20443244b74a477))

set_option maxHeartbeats 8000000 in
private theorem x89_h1_91 : ClosedState 88 238 (0x14000000000000000000000, 0x20000000000000002bfaaa0000000000000000) :=
(br 63
x89_h1_89
x89_h1_90)

set_option maxHeartbeats 8000000 in
private theorem x89_h1 : ClosedState 88 238 (0x14000000000000000000000, 0x20000000000000000000000000000000000000) :=
(br 83
(br 81
(k 8 19 0x1a41bc7d8fa1943a88100f42a8fa1e4ef08113446c3e8710f28b83687d1023b809cc10f23a90e0c21d43b88f85107107a3483f09a0da1d4388b60f23b83a0f2139060b60d42b84b1061bc424379191061023c84e106194310790261e84787221a2043721446418c388ea21c32c810851ec8908109609c898751130f24386488706204c3c8f64586986f08221c2d88304110e0e87d2341f248c398131c43288101d2143e82387b0b64488985122c1f48d24c0f222c870de1164087f8490ae194408c72340de739264883d8311161163a83d8f20630f60e8271f411c3287920434c2a87d2343340c44689e4383287511f08a0e82720c4644685b2449b0db0ea1ac478910f605124c2e87b0d22341dc7509c97)
(br 75
(k 8 20 0x8785f15609617c850ab0da1748b08b0d20ec218ab0d63c81ac790632ac7503b9262ac710790ea116528711563982f87505722c12c3a85b44c1544885f02e5591a11a24c0632e5230e615c8b1562c8898790aa1a43887309329415c209563d8818590f21a41a446a261cc8f06d06d0e25591d0f63f86987b1220ee528359261cc830488921ec8782492618438819cdb17c3341a85f2ac3a9321061343c8630e623c18c8b1a60760dc28873122558558e24486d90f0be14c458730f61125592a0d21cc3f86d19a11a3882f8f21ec8787508d22c1c4369060ea16422c27062528910410ea1a61cc1b2ac9b)
(br 77
(k 8 17 0x204204452260ce3888730420c378451fa18c388e608313e1d43e8e62d820c490870ec0f4418da1943984c8be0da21c4f89948c3d8699023f8718b921a0b620c650f60ce13d230771cc1b4811e416420c710f218409c7d0ea20e3684a87d0ea1c4318e608e1e44186d2048b08b23434c608409fa08a268678b61324644999a2361b4348f24881541e8fe20613c7a87f1ce37c790e61024883686f84f1b23c88189f07a0e47f0951cc172ac09e16c790ce1c63980e8c11b23f818c20c278520740f22c11c2185d0c21e43899a2021b43389337ca5)
x89_h1_5)))
(br 81
(br 79
x89_h1_6
(br 78
(k 8 19 0x24c2c8a10931f43884890d2263c88c8e618c0d618c498ae126284670de13c8103783f13618c8108f44c770670ee0ee13c3381f20426c8f0f23a87f87304f1221bc4d8d20a216c6d0f21de3282f8650de24c7d1130b61e4810570861547505b0de5090e02f94233c63a0a1bc44c770aa1d48a85090e3d81f86f0a22260e4870ca1d43d906083394339190570da1f4870ca0b21f45088f24c0c6658ee3f811d150ee21c21c208a215c21c3785724c06f065152123083a906428378498ae1dc3d85509318c18c3d8571d42042b89321449c508c7226439160fa0ea1dc7f0410fa20c8505f0aa11c3f90e10a458848632440fa22c1f24c17c1a83f9061bc3c847284ab)
(br 80
(k 8 21 0x1360ce26c8108f0b6204750be0e20b4630fb0ea2342d8ab1cc19c6d1090ce18c6f91208123c448ab0e61843189b1e419c1d48f22a11415c558c2418478e50f2204418de0d50ce0ec8111220c22440956112318ee0e623c0dc3b8ea0ae1ac3990212c23c6f08f18c1cc478770c61840646f2ac850cd0821144183b9a21062d8690470451021d40f0065588b8de08e4286321c17c4782585d102558168c62322042f89b1bc05a08cab1dc439160413347087109617c20c690e62261bc5990e19e17c8f0cf11e4d8fe10d1c43342d90e0e22581d9560e22f8409110be3783a88520c7d02fa0a214394cf08d13630c4590e1fc378728f11fe3b8f60e535c204388690891f45590e1bc3dc458df0ab21c3e86f1dc3f81681d23c930630c21bc2982a88734447cdf04f12618d090450de0fc1c8350760dc7e88386d21a079362121c24d8530c497)
(br 77
(k 8 17 0x2323b90d0ba0de0743591a02a5282f86b0923c83188d0d21e43585914a3982b82b90e1dc398791b638818c3b8ce34c3c8ea0492461a43890e2443987509121a3c8da06925c0a83686912e3284b8ba11c0da164750d2074248de0da25c328712941b4791fc21c8386f1ae1141bc3c8ca0f23b82d86f0da1dc750630ee1bc1ac3a82a528368c22348103587f1e4164258631d43682086d1c41fc6a88f20421c21c1511e5288d22c22c6591103b10e4086f07511652819c4320a1845285d0de1fc711f40ca1b48b90e20417c228d21022446f04b1160da378ea0de3082491a0ea1fc4341512e528348fa4182451f1b21344b9030d208615c770c212e3787d1062947b)
(br 75
(k 7 22 0x5714c858771563c8468ab1bc3988703f0d2184558318591bc15c3490e1cc3b8be334878238631221543c8da09a1a42ac8d0f21dc711120de1dc24473087156244691130de164710671b4930630e217421c6f071156308ea0f20ee3bc710d20d23a86d11211a1b4931fc0460c4eb1223c41142986f22e15c209a60ae0dc8586f05717c1bc751e48507519a3b4378f6212114308ed10e1c46883a8f641843c2f9a21226f9090df1bca5)
x89_h1_14)))))
(br 79
(br 80
x89_h1_16
(br 77
(k 7 17 0x12a24c5281f24e19c40c17c310860522040b89503b05a4981d81a0c40f8c21ac3a8e623e2042e85f07b12620c2d88733405c2e8750ee3989906f106528da0ee1241943b8670aa8788790e1be174750cd1de33c3a94a3f82b8389820920923b8751fc40c1b83b8fe3995605910c2783110d2043686b0c21d43bc3a8ed1fc790610591e48b82188f0a23a83c8da0b21ac710350a21b47d0790b21b4a50cb11e408294cb21c8b)
(br 76
(k 7 20 0x1b21d43b82f8371061244b8770f64e81ec9713a18c358ab19c17c5b0530c61ac5586511225c2d8448ee0863d87512a3683d86b12a3085587507513a3d8e604332c3748c8d60d63181c8550c63d8610b60be20c318712ac790730ab1e48f0fb0861cc3890e07913a16ccb1a621c1e4358f61cc32cab03512e308fe0be4141b84b1c21e440c6c8418971c47315623e4446585921c8b)
(br 69
(k 8 20 0x498621142c85d0550bd05224c6108e24e2886c8551647d04b88a10c8f8590be44805a1bcb91ac628470228931cc7d09312c13c2e85116471039073114224630c706a1545b1250d615c339150e60fc3193a21236c3083d0a24b872851206388da17a49c274510b60a4888ea0aa1644541f8d51f41f45c8551ac0fc188591d40f42a91e0ea398f202593a31c4484491e1123c8fa2361c43a84506308a368e6428444c51f60b42c86b09a16c1e4888731d44288f2041541551919207a11c7d047106258938f20b249c3c8ea3f81f43687f44c1b8318830d62043a8f21b618c408e6144a506d08215414c398e21644087c8398aa1d42c8f21021342f8712145290e05920616c268da23e3e82f8f21d41fc711062042043c91e23e16c890830de10639881214ab)
x89_h1_23))))
(br 77
(br 85
(k 8 19 0x1a42e84b8ee24445c328499ae3043b90212e2447307f12e3883587f06d1dc6b9051170c22e88f1e424425c730f24681dc468ce0971b40f82305a3c8ea10d1e440c168e61a24348b8fe4c8208c10da15c3387711e0e21e43692e2447b01dccd0ea3f86d0eb0c23c87303b2447d04687505a4b83d9224a81d42a8fe22e4b88b8f243840893091102254218570f66b83b99e0ea0b47f04712a438819110760dc9727421c32c26877274668e720c03b0749d01203c13c438770b63c8670e610e23c7389d1fca1)
(br 82
(k 8 21 0x1021bc254751261dd21236126484c102b8de12a3b86b0670ee1447522c22c708eb0ca1dc378a11263682ec4f06e16c45843063142188590ce21a368e308b1ac7912104322c3683c8430b22843a902254358931cc0ee2781dcef19c1f8731161b41cc368de3e88d8eb21e0d23c46688b1b40e43a8f21cc2790606748422ceb06743c2345510f1d63c8758da4386283b1e21a2368570ef20615c4b0821c411c930fb0c21dc239420ee2547584121e13c830931423985d07719e3d4458fa3f8164408a10fa0748b0cf1fc1fc498e6478218d308b10e1fc368a606d18a3f88f11a22d0901885918c2986d0fe10c790570fe3986983f05a2461243c8690440781720c9703ca1e1b41e4348771424b8668971fc7b)
(br 80
(k 8 16 0xea1dc3e86511e338438930c61ec338fd0934846c93a19a1fa4e8831a63988681b93a1cc2f80d16c0d43981d8352641248f0ce0e60d47d05b0fa19c870f606a1cc831e418a3782e8ce18a2f84c8570ce1ec750bb1fa3b8da0930e22b86987610e24d1b0e60f2408388931b40da678be1ec3649d11e1de418fe20e15c398810df27441c4e90e0f22644091e1b48b08f0e60ae8f90d03906a08c690250461e46f0570fe1b4208831d44344190e0e61b4308791ec97)
x89_h1_31)))
(br 80
(br 75
(k 8 21 0x132318430760ba2982242e85f18c2d8ea0a618c14c2d863224478d224c18c2d8531263b81a4770be0673c4890f224c6b0758570b64482a8ee202494258370ee3c84993a3682d8b305b1a43186b0eb24c7f0990f24943f8751c40da3483c8ba0fe3a85706d0fe264630d30ee4983293a3983f8771121ce5d85b05518c084118d624c398de0ae1321e84d0f10e433c6991314c1b5170731c4830398d324c8f84c8ae3d41cc6f22c494868570c642844c4e9261264a46b0eb1cc8583888522c2cc3a87120c8702885d43c1fc4b0f50ea3487309921c2ec2b9160e620c8f1ec3ac4583c90624c20c6f8d30aa1fc8b84121222c3786e1d616c2987b10624c3788b0fca5)
x89_h1_38)
(br 78
x89_h1_44
(br 76
x89_h1_50
(br 75
x89_h1_59
(br 85
x89_h1_62
(br 73
x89_h1_70
(br 71
x89_h1_76
(br 69
x89_h1_81
(br 67
x89_h1_84
(br 65
x89_h1_88
x89_h1_91))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs hc1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x14000000000000000000000 := by
    rw [show (0x14000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 88) (Nat.shiftLeft 1 86)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc1))
  have hfb : Fact 238 (cells c) false 0 0x20000000000000000000000000000000000000 := by
    rw [show (0x20000000000000000000000000000000000000 : Nat) = (Nat.shiftLeft 1 149) by decide]
    exact single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))
  exact x89_h1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1.result
