import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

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
private theorem x87_h1_0 : ClosedState 86 238 (0x5202000000000000000000, 0x80000000000000000080000000000000000000) :=
(br 66
(k 5 10 0x26828887122868408470d60ec7b0ae1cc414469fe1b41444885b0ea29c89)
(k 8 18 0x890a2284254298511bc17c7b03908f254328449423b83988d12e1865087b0632246b037863254184a11fc0fe378950e612e23c650d60ca3b84a8a11ec6904f0ee19c2f8208731bc13c6912e0ce134551b448c8b80b05e14c194770d60d64483b89714425ca11d41ec3b87307b1d43686b08f1a44483286d0d20594e0ca35c2c91f06528437909036a220ac3485129c1cc6b1c41121b48f20a072224530d219201c510c609a2246b06b0d206e12c208730d61a41d2842845e86d11a0e23184a01e4b8828530c61a43594e2b829c8d0510623a84a8c2194388a1112458508650d60ca1fc710df1ce2b8358750f6194508ee11a47c2184f0ca478739230821cc3482b29c810279020ec7090903389e348510721821442f91612e2c8508530be23c368de1c20ec1a43a86d1120594e438828128be1dc1945306f1be3583b8d2204468458774441342e86529c91))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_1 : ClosedState 86 238 (0x5200080000000000000000, 0x80000000000000000083600000000000000000) :=
(br 83
(k 6 11 0x16c12d1b085424212058860e623c550851e43543d8491120f22b8448811cc2048f0ac43c214158da0723e81c8511024785d0bc1bc2042b0750a43c8660790aa4d8398e22042d)
(k 8 22 0x2492319c2e86309717c12e0864198207245c9b0a24844841f89a15c6902d9821446889b1e417c2e87916411c1c8571361742d84f05b072338632040e4689210b21ec4d8bd0a21c6134219023682684b8fa0522985904b9da3f45f0d920c7504d8693044a44d902186288e11bc20c40840875096298478b21ec7303c8b613c3983c8de1242f8510aa3640e4218d22462c85d0511b43a82990b0d21d4571dc07a5a8470a21bc1ec970df20c859051051fa4d87906f12e2f8e20ea4847c85909e16c3d8d52242243a8790e212c0d4228752041f85f0490e61a46f0ba0f26f86c8e305d4343d46f8ea3e84484d0b21543785d0f2479420e22241c83c8b226c1f84489a1361641c8d21821cc6f07518a18c4494213c7f05b1362842882f0f61f43890d07e1861dc6f09e1422f8378fe1b485))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_2 : ClosedState 86 238 (0x5200080000000000000000, 0x80000000000000000082600000000000000000) :=
(br 72
(k 4 6 0x348811061bc0de3684d21241c67)
x87_h1_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_3 : ClosedState 86 238 (0x5200000000000000000000, 0x800000000000000000837d0000000000000000) :=
(br 65
(k 6 14 0xbe0a445cc912a3787a8ff0e21a43689522e1f4708f61270961e5231d442c7f83307e1fe1ec6f26c0c21a43687d0be3d87508f17a3fc6f2840ac1682902b0fa1c46f0d21d4a7)
(k 8 19 0x42c01e0aca70ca19e3883e8691ac29c591ec0d21b4268650fa9285f06b0be194751e429c1c8630e90c66c86b0f244406e12c670be13c5386b06525c319111d40be1ac258ea1f61ec731bc9506f2561743183c87106712e1ac691031b21a4a71ec19e17c9709519c0a24a8de12a1eca71d41a41c46f0c60de3a87b0bd19e538e11f49b0539820d21ccc91c20971a43886d0671d43c9360de24a18cc3254770738ea07925c7a87112a3d81b82d0fa0f23746093612e3047309e3783c88687b1f64d8d20f2254631fc254538348632f40220cc918d2136324898da1f44a8de4784a818c8392e254618f20d629c4d8951ec1943883592a26c7503b12a1ec1849b09b1d41d44a8c613c7f08f12a494738ee2b846c3c8fe0fa378770e305e11c358bf1ec18c3c86e85f0fe1c47b0e50aa1e46f07b0fe1f47507f0f63b9360d20ca1142885d0d23786323ca1))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_4 : ClosedState 86 238 (0x5200000000000000000000, 0x800000000000000000837c0000000000000000) :=
(br 64
(k 6 14 0x3b83f8773946981d05b0de0543583b19c8480f42681d1a430c4105a12c398f20723d8284bb1ee1d4830650820d25082586918c3e91e1961a4508d707f0ae1bd070651dc1dc7526c1dc9183e93623ca7)
x87_h1_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_5 : ClosedState 86 238 (0x5200000000000000000000, 0x80000000000000000083780000000000000000) :=
(br 66
(k 8 16 0x3988303b0e61b47f0d60920d22f86d1bc1bc8087124a3181cc6f20a11c27831a4a23c450291a21e411c3b86205e11c411360fe0741289b17c7b0218771ec318218de0e4268a20431bc2f84f0ee1fc368ea08e0c61cc710630de3286b09e0d21948f0ee0921949b20411e1b48121a46418d2506d1d41bc2785f08e1dc7b28414433c6190223e1dc368ea1a417c194e505f1e42d8310861547b29c39c26c7b0be1cc17c4d8551d40dc6912b09e1dc4a8de0c61d47f07b0561cc4d82f29c5707b05f08e254690db07212c5384d0da3a84a87b0d623c4d8a715c59)
x87_h1_4)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_6 : ClosedState 86 238 (0x5200000000000000000000, 0x80000000000000000083680000000000000000) :=
(br 68
(k 6 14 0x21418c2845d09615c738db10a10c12c2e8b20e4750a10429da6784b0721146a8818c70fe1dc5d1b63d88086b02d0fa8485089e0e410cdb0a11ec810148f61b63a823c290961ec1682b204a7)
x87_h1_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_7 : ClosedState 86 238 (0x5200000000000000000000, 0x80000000000000000082680000000000000000) :=
(br 72
(k 7 12 0x710ee21428463106106848289251250741481519c16c3b87306319cc30c70c21542f83592e15c0aa4b85f0ae8483e897097424229150da254670863d82f865212092284538ce3783e487a1236c17428865065424418d319c81)
x87_h1_6)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_8 : ClosedState 86 238 (0x5200000000000000000000, 0x80000000000000000082600000000000000000) :=
(br 67
x87_h1_2
x87_h1_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_9 : ClosedState 86 238 (0x50a0000000000000000000, 0x80000000000000000200000000000000000000) :=
(br 71
(k 7 16 0x5d14208a154108d216431c6d1011f41343e85b0da4081484087d0da0d8ae0de1a43e85b19431c108db1841a43587b0de1b43e8c608111c9190f0b64382e86906f1b41247d0690fa3287905c08e16c5f092284850d314236c8b)
(k 8 20 0x5d0288650de3d8490fe20c6903d8e60d21747706506a114268611fca106685d1fc3d8630e620c6d0330f624c2d4a70ee20c7102689944c3891705e1b41b9020fd0de6682f0661a218c5d0e2102358ea16a194858670991c41b92105e18c228fa0730c61ec3b99e0ca3a90503542c3886b0e32842647d07d222538f20ea1943e8328211025082387d1422647908a0fa2847122c15490832a0a1a42081986908e3c90a08e1bc3d8730990dc114508370ac1f8430761aa1ec8a90708e1943986f06c538b214e1c41dd2306e06e132214770e2128538d704718617c3f8ca09a3b8710ce098a116c2d46483323e2f41f43a86d20c20c4d0f216c324288790b6264690490b61e477071102174a105b21487))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_10 : ClosedState 86 238 (0x5180000000000000000000, 0x80000000000000000220800000000000000000) :=
(br 73
(k 5 12 0x15c329960ec3488105f23447c378251ac3b83488135c0cc3789744c1c45b8d31ee30c83)
(k 8 21 0xa61ac8906b0ba18c7d06d1a416c4683912e18c11a659010b23585d1d42242242f8fa3381ac8906b2342d8530c63787103785b2347310d0e60630863585d224790970d61cc7703b0ea02f45c219030651ac3087525c7b0431131ac378771210863d86711509e1bc730b60b61ec370938320bc2d86f1e48102c8430de11a1147d0d2358168751ec2d8630c70eb102358771cc7f0c90764142f87c8ea0823e4169020c61cc2d86f20a17c8d06f0fa3b86187f4448506283909a1ac3fa262043e4238ba438378f906d0fa2348f86f1ac3e45701f8710f6358871021bc750870d2204398750211ad170e109e0ae8886f05a3f82685722a3046c9190a64443d912226234209052148304098a0e42683c85d0c619c1746f2241bc328591ac444358470c63f8338e512e1cc6108723410e7b8ae0de4442987120c07e7b8e52148b))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_11 : ClosedState 86 238 (0x5180000000000000000000, 0x80000000000000000220000000000000000000) :=
(br 71
(k 6 15 0x3ac2f8430c23d88d0de0ce0cc468610de398909051f23b8790670d21e4810f121c34c2f8378e6428699060e635c8b)
x87_h1_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_12 : ClosedState 86 238 (0x5080800000000000000000, 0x80000000000000000320000000000000000000) :=
(br 68
(k 5 11 0x2f8670da0763792610e2d8630870f23d83c85322c2e4438a211621c6b)
(k 8 21 0xba0ba18c0a4590e60cc7d0458fa3382e87d1bc4183987b106304274531941921942f8fa2746112b0661ce0c4eb0e622c7905b09a09616c8486f0f68890210614c3ac4e8e618c6905b0de1841cc9908307a16c378d209a408348ca1e46b0408b60870ac7b05b0d21bd1b0c61cc45c6b05b07e1a49d1062061ec7c88114439c611b414c3184e8810d20dc398633ac770650831cc0e4228510ae29826857106274458b608e2c8258c60fa3fc670330a2104318831bc18c858591a4438459020c61cc418da1dc850730731b4348399161163c81e8fa2042f4269110d216c358ae1a242483121212438398d724e4244390a1f205218c3d826424419325386c8e30a615c318830db10618ca710b14e1946b0c20b620c8123414c4186311a174358358ce0a6328610f60ca3ac3591b0ce4080b9212220640840303604c690d70aa1cc348da08d0de348810c21941946d1dc93))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_13 : ClosedState 86 238 (0x5080000000000000000000, 0x80000000000000000b22fd8000000000000000) :=
(br 59
(k 6 16 0xfb0651b41946902999e3e49908f843444318f11f21ac195212740d66585b1e41643287b3ac6180cc268ea1b4328790752744c90606520c9682b0d61f44e8f12421322d8ae13230c3c84c93a388418eb13a1f473)
(k 8 15 0x42c4e9170a206e328358e206e0cc288ea0820b4258650d22c8194318be0ec2087c83b1ac298328b24c811c9d03d0341584c83d8990e24e8be12e274571860f62644e8c30863381ec9711d2746f0c60ce11312e0b83a8860e23793a0fc3e4991ac7d03da3a414858718c31ac1ac2c8358e24b83183193a25c264378431ac7d1e41c44c84c8fa1323c8e620a1441f8630650431ac9903597e49c42c5709a3a8888411c23447d0651320fc1951d06b1321e8688410c611c4d025a22364571a40c245d1f0191f4238750250960fc6b03ea2248c2589e388888710370e23a84909a1a46f09907d1321e8cb0bf4746c84c8d51c4268570eb09217c128b64e82488b9b21d43282f8752746d032a360ea2750707e14c4c8628511321f4711cc83))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_14 : ClosedState 86 238 (0x5080000000000000000000, 0x80000000000000000b22fc8000000000000000) :=
(br 64
(k 7 20 0x1143285f0ae1924187303e86d07e4183d8510822f8570ba1cc348288a64e83989a09915c6284d0470f620c9d1c409a1945f0991ec4182f93a2d87385f06e1c42d82f93a48c67090a260661ec2882485f07e4193a16c2644d1ac0dc7386b0e216c268511170b64e8de13a0dc7383786b0862d82f88305a1c41b89a3a89085b06e1c43743893a1061681d49d1bc7704193233c1cc1a84189a3a83a86d13a358378651dc79)
x87_h1_13)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_15 : ClosedState 86 238 (0x5080000000000000000000, 0x80000000000000000b22fc0000000000000000) :=
(br 63
(k 8 20 0xb4751321a4384888da06a25c258630de10c7d03e90610c1984707632811c4b0663880de1b4830c63e8990e2194530830ca14c269230531c4730330de11c328fb1ec1cc4b8389ba0661d4650723b81f48387a0d206c2583f1c41988f84713408e25c6907e12c1c8ee3582287505a0863b90223e2321cc970331f4168410d209a1e4470de2e83584d0f218c368298ea1741d47c8ca0d6174198971c40ec238771a4378572740de618fb0fb1ec590630f6172358ce0b206614c710ee0ee398918410e63589182d20c5b)
x87_h1_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_16 : ClosedState 86 238 (0x5080000000000000000000, 0x80000000000000000b22dc0000000000000000) :=
(br 69
(k 8 17 0x4d2040e6308e207345c1a8e120a4e8184bd0a211c0dc2690210c18c2d84d2642b8218670f61cc3793a328184128e2132094098ca2e88589d08e0d42689084d0c60e64e8ca0320ec288991c475099051132274710ca2c84942b9960e215d110731f21945d0ce3e8418972562742d84089d3742383e886102264390191321042e82f93a3783185513a1f4650991646b02d8831c43340282d08e1046507116410c7d0191ac1bc5d1fc43c2e9270ea1643287d23e09920c2c8710fa3f83e83d1ac79)
x87_h1_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_17 : ClosedState 86 238 (0x5080000000000000000000, 0x80000000000000000b22d40000000000000000) :=
(br 67
(k 7 14 0x3188b1f41a43d86d07d44c6b09a1722742586d1321f45f0430be0d225c590fa2e8648eb08b44c6d84b03f09a1a44b8ba3883e8450921344b42d84d1d44e8511321a43682484b1c48305f84c87516c7b0d61cc618ee0862646a90705a13c81)
x87_h1_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_18 : ClosedState 86 238 (0x5080000000000000000000, 0x80000000000000000b22940000000000000000) :=
(br 70
(k 7 16 0x15c22c5d08b19c2786f0e618c4344c8d505b09e18c7517c1841991d17e3248984109e1fc830cf0de11616c318ea20c20c610831fc650cf06a1cc1448306f0e620c4586112e1fc6505b17c33c8114c06712e2185f09e3e84d21648c1342285b0c6328218190960fa2f8630821946f1ac22c15c7d07f116328458be11642c6b16447c6e8630e63fc618d307f20c2642d0ca1642646c8de3b84181c97a4548483f89e1162c84592d17487)
x87_h1_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_19 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000bc8aa5480000000000000) :=
(br 59
(k 7 13 0xbd04989217c6903585d24c348da0931a4288e20d61a49510a1922141a46512a126388f60471a42d8cd0aa214488238911ec570850e21741a43d92a16c630d305f0e212c1c9221a47086d0d616c9906e9170ca488359720ca238638d722e11c6912316c81)
(k 8 17 0x1b4931321642f44c8b60da2f46505f0661ac3290a15e1fc1e86892931c9383688e194428678590ca17c950910ba1b41fc990ca254671ec48c288fb08e16c3383302e922214338951ec6304a85b17c1984706712a11c7b08a833484278898471ac7f1a424c126488c614435c2d85f1263480cc7f12a1ac2d85f264122638f61321443182f8b6338e205f03308a4a86d0e22443392618e11c1b8671ec40c3689112a31816c4f08e2443f83f04719c6904706e244338d70910b63f9323981c44890524c2541e8470c22447b0d312a16c9907b1222642d8ca0f61cc4a8d718c09902c911a62542d89319c254488d21222643d8d612619c3f82f8ca3683d8498a218c8515c17c3f81fc5d35c8b8c70178ba1343688e0be4285784f0ae2884290516c0dc2986d04f48c2bc1884308a4882f8d20ae1845b19481))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_20 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000bc8aa5080000000000000) :=
(br 58
(k 7 16 0x3b84982d8ee18c2f92a1260ec7f0931a60b47d82d8331a49903b9261fc6d07f16a1947b01f8f62a84982d8932540ec6520a3388290a15e37c4a85f1ac2144a8930be07e2544985f4b4338e607b4b4848430ce2646985506b214318ae04d08e48c87a122e42891d0ca0b481)
x87_h1_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_21 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000bc8aa5000000000000000) :=
(br 55
(k 7 15 0x488f61220da668491ca3f84a8d71222b8670d60fe0dc338b60be348398df0ce35c1242787b1fc990cd0ce13c4887b12a18c268e20921ec3889105f2541a42485b0ca244570da2647706290545c8385705f19445c772041cc36819d290be4a81b86d0ee0c21b4570e64082f9321fc75)
x87_h1_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_22 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000b88aa5000000000000000) :=
(br 78
(k 7 16 0x18c810511ec1243186115c2f83d85f19433811c490330b64087b0be15c338d20b6194338951b40964087b1c40b64a85f07b12a2b83f06707e1a42f8571947505c8550d23284986944c428810b63b82f82d8930be3a87716416c7d84a8ea1a47f07b1be1d48e88106708e1747f1bc06216c288693841ec498c21022988f84d0d224c6d8811bc73)
x87_h1_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_23 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000b88aa4000000000000000) :=
(br 60
(k 7 17 0x1ae1bc1cc2f86f2bc1743286d12a0c61ec7511d2642a83784e87548c4a9969681bc8112a19c19c9903708e2547513433c154750c62043d83d8de0de3886986f2743f07f0ce18e668cb06b4243342d0820cc0bc470c40dc8284724e0c64a8671322d82686d0ca1ec938750df2543f8639320fe1324a8ce3482f8cd24e43c4e83492a132102968c6186378551dc08e17c752144741685507e0511d42f8de0be3d85d05f18c59)
x87_h1_22)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_24 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000388aa4000000000000000) :=
(br 83
(k 7 17 0x1142d89102e8550d24a89117a0d64c8488990de368ee0b21a43683486f2547b06d1220f6348c305b09a378fe2462541985b09a1bc7104911f1a43d90a0f61fc1fc6f2741448a85f0650aa3d82f86d0f6498338951fc0cc850cf1861ec1582910a1fc1093a3a80d42a8f60cc3186f0310de3f84d0630ba1bc4c87e16c45c3787f1a41a41f86f1dc18c3783d8ea4e82f90a3c811c6905f2443c842a461bc81)
x87_h1_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_25 : ClosedState 86 238 (0x5020000000000000000000, 0x80000000000000000388aa0000000000000000) :=
(br 62
(k 7 18 0x660f44f08e1ac33c408e62021c46307310a18c5704719c0a4238329020742044906649c770991fc0ec388ef10a2d85907110249c3d9170da0aa2442d86d1dc6f0cb1de1bc1243986306e4086b8c706e19c1986f1c419c3b1d40b42282d9020b62141983d8ca348631110ce3a8710751bc9d0990e31323486f1e44245d9210da16c43c378f20ea2043d83f0b61781985b0de1ac710368f61c41493a214a7)
x87_h1_24)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_26 : ClosedState 86 238 (0x5102000000000000000000, 0x800000000000000002a0c00000000000000000) :=
(br 43
(k 7 13 0x1161a43687310919a054349021da1a4408ee0de1cc4b8911ec35c3680321e0840a8fe0a21a43088120c0e2244c312e4383fc22a3e35c7784382a174144730cd0b620c1582102a409120961cc3b8348770e621c1527437c3f87710e25c1d)
(k 8 21 0x890c2244b712e3d81783f06e1542049d05512e278ea1221642483b0ea2041848593a1547707718c0ea5b8df12e244458408971dc650370961544888b0ee1241dc9d0822046703708e17c45c770ea0ea3386309a09216c4e83b2046903b0a225c3b88d8511a42444b8b70a217c7b1c40aa3a86a8970a2388670c61de0ec690690961dc4490207218c3b81d8d24e90e09117c1f84708b13c4382f8872741ec448ce1022744b83b1dc6b0238d325c1f88f90e23e224308810ea3b83b89e0922045f0872741244888123e3390608319c848418920ec3b8971131061dc3593a2441dc2f8ca3681b44907608a05a21d1b2243b87b03b1a43dc2a87527444c7b9011946f0750910c62742f9aa1048584d0c220442c378911a42447585f19446c1a8ee1b47f02448730c3f82a8972dc208619761dc3281d83a85d32c2f8f62260ec3887716a19c274811a473))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_27 : ClosedState 86 238 (0x5102000000000000000000, 0x800000000000000002a0800000000000000000) :=
(br 70
(k 6 13 0x2f8fe0b2174770c60ee18c1d8d21ec19c8488b2040746b85b15c1ec2d9091221fc650b70fe35c750f71ac1d4328de0de1fc73)
x87_h1_26)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_28 : ClosedState 86 238 (0x5100000000000000000000, 0x800000000000000002aaea8000000000000000) :=
(br 59
(k 7 14 0x37c6911f1d23e4570de18c0ae1cc9696e3b40b43a8f60ec15c398210720ec5f1664a48903b05a2261ac6f02d0de0ec7507515c3190a2262248f9252740fc3c89285116c3981f93a24a0ac1f89203b0961acdf0560fc3d8ba16629811c198fa3d412c3d8d233816d2516e37c948e20e6384168378651ec2b83308e0ae1cc5b21481)
(k 8 18 0x1948511922437c2f8e10ca4083192207d0642882f86a1b40fc2986b15c1d81d8371ee2dc0ea9291f15c0ec5f22424e12c2f8450d21942e8ce1b43c84304716e1945b0c51ce0e46320417c738470f71ce4087b9124e81284f0f21ac3b42f85116e8683ca320cb0762f8370963a84ea261de0dc2582f08e0760d4228be4090a3d87286f12d06612c0d47b0b70b62888f8ae18c890470fa17c5992902f07e0dc2f8571ec1f46712d0f219c6f2042247c81081d05a0bcaf05f05f03a59a5a0661043c8811ec8512d05706e42818c1a86d2040a82d07e12c18c510ae4486705725a10a3d8de0ae19c7d27473))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_29 : ClosedState 86 238 (0x5100000000000000000000, 0x800000000000000002aaea0000000000000000) :=
(br 63
(k 7 16 0x1acc707213c1a42b89a0ec1bcb30730968a83982f04212c3383d0da3187082d0721942d86f1d418c398ee07619c1f8434a41bc1f52d07b19c1bc632440b42187b04d05a3787d02d8f62443788a0e623e3d8ae076134488c64481d84f0e119e39c448de1da224488f616e0ec4488a1022dc398ae2423a4488c60370e68e901096094278ea428214e11aa3e40e2214730b61ad1d06f0f694825a220de1a5150430f60d617c374949d)
x87_h1_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_30 : ClosedState 86 238 (0x5100000000000000000000, 0x800000000000000002a2ea0000000000000000) :=
(br 75
(k 7 15 0x2443c85b0e65b84b4943b84487f0f21dc3388f85909e1946b0d506612c731d444c6d8cd1220ea244710ce1cc334790ee3483d48097e3346d8ae0914a45105e8671e43f8770db09619c750751c46303309139c3483e8571943b8de0570c25f8cd0611dc338750c60ee3547086727444c4e8d61e47b)
x87_h1_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_31 : ClosedState 86 238 (0x5100000000000000000000, 0x800000000000000002a2e80000000000000000) :=
(br 65
(k 8 16 0xd519c5b9250be0b447c47c6b0fe464258c615e13c638198fa0f23f81783f08e1fc7104f1dc7505e83d0ce1ec791ca2461ccb70c33240fc3f88207e0ea1b84706317c3e8d6348619130fe0cc738114891923b43aa3214c30c388ee21e1fc358d205a3d8de02f4948292d09e0fc3783e86d0de2f89487307e338772041d41d4c70f608e1cc670ee1fc3793a06b2dc1341f8710ee13c750cd0d62dc7b0198671e4898410d63492e06710a1f449c4287d1ed2520e1862f44b8c60fa0d68f8d21862f4948de097424398ea04b31c7387720457)
x87_h1_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_32 : ClosedState 86 238 (0x5100000000000000000000, 0x800000000000000002a2e00000000000000000) :=
(br 67
(k 8 23 0x898ef0a615c11c2583d8ce1ac1ec571d41ac910c60f644c928d224a244550cf08e12c590929862cc1c84b25214c3187b1e405e2185305124a0ec299130f23d84b0c61ac7102984708616c2a8ea2443586303d8590761ac910f2338938670ae3e88983b0ae14c2d84d0d634814ccf0c61ac258e22e8890390911ec288288910f6928358c31b638813cf10ce2e8be09e12c1586b0b64248105507b12219d170ef1d49391f0470960e4358fa20e278084b31862f90603b0362182b06612c2985f91f1ac1028c8b61023146c87f0d63182a87d0ea1ac349063789387d0ba1d405a0ec751ee3142b8419122a8418f21061242b88116c20c348571023186b1dc1270b22446b08916c3783b0962680a9130fe12c1646f1d41bc3a8890962a83589118a1d45d1cc2242d8898f612c298648d60f6318db04f0f625c730c31d625c832740ee8982d9020ec2043584b0ee38831a0a2524145f0d708a44c288731bc85)
x87_h1_31)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_33 : ClosedState 86 238 (0x5040000000000000000000, 0x80000000000000000baaaa0000000000000000) :=
(br 63
(k 7 15 0xd643c17c358f63c42d8108c60b3186378650810a616c7905b0ca3da52186256204378e60810de1d4731862d83385918c6586b4740fc0fc3da5a47425a2212a1e4319110960d21f46b0f68a81cc750711a41a45b0961bc3ac630f625240a3219e12c33c44829066408690b31021ac6f0f30a617c7b02102e318348fa0691943c86f0fa3aa4a1da1f41c8238711b4268398a6222084068b201a0745f0e51ac99)
(k 8 18 0x5b86b03312a3483e92915c1945d0610d21f46311211d0b64487105206e1f46320418c1e431a520ce2bd2526408615c6501f8ca2282d0be1dc148470471ce3d45b0f306589619c2fa524847486b2544242d91222616c6481685d1e4810670a612a2d8570ea18e358770510b61863acb71c22f8868771c23180a8ca0ae1ac318670b64490a0ee4b43ec328c919c991ec0c2239230ba2543e88904f08608115c31869112908708951122646b1dc224778fb0ca23e44c19a2e3cc0e41da462641c4951ec6f04f0f521419c4295e0ce2152d0cf15e2dc4087109517c7b07b0574a43c82d83f1bc19c1f8630de214651f40b63d89487b04d0b63082d885144298de1020b48285115c3191206d0b69486b0810b63882c85b0de3e93207119e0e22b9021a42e83e8c60d2204991dc73))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_34 : ClosedState 86 238 (0x5040000000000000000000, 0x80000000000000000ba2aa0000000000000000) :=
(br 75
(k 7 15 0x3a9290ce17c2641e48c8ce1dcb30950953648d8c10d22d8530198ea24a4c83c8771a46b0cd0fa39812c2d8ea264348fe030a023c8770791cc14c4c8fe3187084b224112598448b617c3b8530e20ee2246b0cd0ca398de21205616c730b71921d46b15c3a48989503b899384258ca1448c8328711e41c43e8531cc7b)
x87_h1_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_35 : ClosedState 86 238 (0x5040000000000000000000, 0x800000000000000003a2aa0000000000000000) :=
(br 83
(k 8 19 0x891e40e4368fa0f218c4492e0d20fc288410be25c0cc1083493218c7d0ba3585b8198631a406625c6b0b614c319323f8648990661323e89505d0c63c8891cc2265b8358730e218c991dc2642647d0e625c570470d216c4a83c8470b6194990170660b43382b0520849707e2243344a8fe17c7b01a8950a6264670331321c42989508e3d81a85b1ac1ac5107b0ce144358710510d61c4170424b84c8da067254084971e41ac4a8990ae1e44b8e60990345f02d87919c388331fc7502a87d18c1fc4487d12c2185307d12e1fc448b612e1f43f8d61cc1fc448950530ee4c8f637818c7f07d0da1a4730e214c2f8298ee2261cc3c8de0f239c2e8f61860de0b85304b1dc108d62421cc3d8ae4081ac430a217c3f87387909516c7b11707e33c259021ce0d63d8b71d41242f8751121cc6f08115c85)
x87_h1_34)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_36 : ClosedState 86 238 (0x5040000000000000000000, 0x800000000000000003a2a80000000000000000) :=
(br 65
(k 7 16 0x451aa3243b8970d507e15c748ea04b30c6a87b07231813c2384b0c60fd2d23a25a1cc1f8ce1dc22e1d4c317c19c838450ea1dc5b11d2421dc572042ec238d50471ec8b87d04d10a3246b1bc0ee2b8550a212e3983b8de1ca1cc238751ac3343784b0e63088c84b17c1dc398ce12e17c5b0770be12c630f70e61dc728491949909911f0d6188b92461aa2647308e224a7)
x87_h1_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_37 : ClosedState 86 238 (0x5040000000000000000000, 0x800000000000000003a2a00000000000000000) :=
(br 67
(k 8 16 0x7e1bc2c84b2ed2107707917c7b07914c14c3d8470fb0964a85904b17c8e8770490be448b60a61ec408d507b17c3b8c617e0f428829877112378428470ba0d4448b61b64b8d610a1f64148904287611d2305914c14c0a8470a225c448d61d611c3c8bb1dc7303108e1dc8b84d03b1ac1dc5f2642644082d8630960ccbb1b605b07a7087923215c7b11b06a1442f87b1ac4843d90507b3dc728e65383687d0f22243a86f8e51d24082388935411c990751323246a94e25c83)
x87_h1_36)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_38 : ClosedState 86 238 (0x5040000000000000000000, 0x800000000000000003a2200000000000000000) :=
(br 71
(k 8 19 0x1c85d0a24440cc2d85f09625c0c47d0ee1ac3f8732640c416c971b21dc1cc3e8970ac608f604b0ac868330b71aa265211820a20f4328791ec690298f63246f8958fa0f64c8c61b606643c7b0c61922641e8d61e23990e0b707e21c690d308614c5705318c8512108612c4245b0c61cc3244c8d618225c288f61921e44ca020a636c328510c6224850c23780cc259320c212c630851bc830dd07d0aa1a4650530e63c86f0990ae1a4d30f920c21c850e325ca7)
x87_h1_37)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_39 : ClosedState 86 238 (0x5002800000000000000000, 0x800000000000000003e0000000000000000000) :=
(br 68
(k 6 14 0x3d8431bc3b81d84d1cc3346d8871541bc2d8d62521ac1c8ce2421ac408da18c334208510d61743783686b0ee19c4f18421c3782f88736c828b719a2b83590122214485061182204a7)
(k 8 18 0xd50ee1244c83d85d0ee124810b908e2647a8a20e616a344299723d416c7a8a24248d0450a61ac23481132418808471ea09e4a88121220c17499134254264730950a6358630ce21c1ea11c8d1dc5504185f0aa4689909a1323386b0e6204154398ee3082083321e1ec25a4084b3347584c87b1022f8730990e62a8ca0ba21c3b8510d61cc1648d1061ba40819c83102235090730ee134408531941543585d12a3d8d21061fc18c2d8810d646873053106324690690a63c4398ca4288489905f33c8885510f0668685d0331dc3983980f06e17c611b41a4368850ca23636c20863202468788511dc234328c2378158490ce0de154308672544c8378ca0ca1ec8104f09216c3384d1a41743d8da11a21c2b8692143543484d1cca7))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_40 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be73780d0000000000000) :=
(br 50
(k 6 12 0x12e0561f4b70e60521cc1f855264288218570530b63086a83712e1447323444c7709918c2346b035a023741ad130661744c8f60fa1445e8808630fa4c8298f62345f)
(k 8 18 0x8a0aa14c228872349385112922a33c768938590590763b45509a2d8f206210c248790f62e82987910b16e1741f4db07912c5b0b24c814c7d0299764683e8861441245d05b08e0cc208970f2268278510ba16c2c8332647305506a21c1684b0871442685d0f907b14c0e44b08606610c2587b15c7d0430660f63e8590ba4c88d0990ba234268e62f8228438aa13c2185d0e62021348d05911a4c8c605b21c318399321a23042d8631a6468264468be3c8ce0e60311f45d12909a0761cd2103909a2991a10e07614cbb1a60f22e8ae18c0f41548d0a21747b0b31a64c8ee06a13413c2d89709616e21c550be08a3991a0f61dc3989388d0e63c8d30aa4c8d62560b649c2a82d1da3d84509284f07614c7d0dd0762a85f2340be1347914412e468790f62e82347d18c04a0962a83f2342285d08d144318e60be3386b07b1da1447701102b0aa3d86a88d1cc3187726461))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_41 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be73780c0000000000000) :=
(br 52
(k 7 13 0x1f82486715c438858410b21f43b02f0550ce3c8870b22d83e865222198889211051325d8960e3096234c118c09a0bcc122234421c45132398858d30a60e6468908f21ba1dc991ac3349083285d1ac7b05d1321348b8450cf13218c3b83715416c2986b0fa4686e88d1cc61)
x87_h1_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_42 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be73680c0000000000000) :=
(br 64
(k 7 14 0x3bc148438a61741743486b0ee1341ec6516c1ac268690b621c0ec2583308614c358562786685d0570662785b2641342985d11a09a1945b04d11a1943589e10c5f06789916c6307708718c2f8348d62486a92d2220421a43583b4741ac2585b1942983d91105206c318ee0be4c8c20258c29083ba5216c3046302f97a0c43b85b1ac67)
x87_h1_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_43 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be63680c0000000000000) :=
(br 72
(k 7 16 0x12d0991641644c85115c1644b89a3b8278530f62e83b8871540ac248c608118c858be12d2043b8ca1ee25c730298ee0cc2d8810f61cc21c631a4102404749211243d82b0e63082e8690ae21c36c630b6338204bd0872643d85f0871cc6b)
x87_h1_42)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_44 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be6368080000000000000) :=
(br 54
(k 7 14 0x810c610218c4c99e2e48887b0b91220f6888c905307618c8143421c348630571ec17c8e88720449c6b48c10e2d8530910ce1f4631111ec1ec2893223816c8e9021e42b8198d214c3d8ba10211d0ae408fa2441b86913217c610c10aa0942684c8d61ae19435a3610c488e61322e44447c8991ec1983f0bd132434358ae1f23488b83307e33c2b87b17477)
x87_h1_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_45 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be2368080000000000000) :=
(br 74
(k 7 18 0x3645506a13c488690ba3d82d84f0862443641b8f614c6d04884f1ec368be1840a62c84b11a1b62a8248ba1a43081985b2647302e8550b23d8910d2184184488e6318398398611322a84f0d23285f85b0c11cc18c2d8da1848089119c092798d32423b821c690c60aa4c88d0f6358858db07e2160fc5d9321ec1ec6b0e71de2585b87b22614c3589915c09a5d87b1a479)
x87_h1_44)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_46 : ClosedState 86 238 (0x5000800000000000000000, 0x80000000000000000be2368000000000000000) :=
(br 55
(k 8 22 0x391aa1341ec8787a0b40b43d90211447c2ec258aa07a2285b1a43541680d8d23980ad171b61cc2b8da0812d40d84705b0da1ec690e63e84445507918e0dc590d20aa10c268b61ca2b8218d6468268550fa1b4468d517c0ae14c790b21242284d0aa1a42886d25c49c1683709617c3984504b1541cc7991a0ee3c8c208d124670b30a61cc2086110205f0ac8b86d0fa3d8330520fa8084b264124338330861ac2987b1741843592a0f644c2d83710e10c1a4308430b62f84b0991ac19c7312a4882f51f0c50c21f87382a13434c3d8d206610c358ee32862851236304678810992443083b88d1ac63)
x87_h1_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_47 : ClosedState 86 238 (0x5802000000000000000000, 0x800000000000000003e0800000000000000000) :=
(br 76
(k 6 10 0x6a8e60ba1b4328ee2040dc3586d1d41a48785b0de3d8728610ee4188703308e1bc6e82e8730ce12c3b82a08495)
(k 8 17 0xe61bc2887705b10e19c1342e8de1dc890c905525c3584b8a217410e2a83d09a1746f1c41dc388db1941ac3286f0350d6174770891aa1ac732541142a85d12e2241c8950d63d8144318e618a3d8318ee21c690c52220e6488888950ba4480b86b0420ac710cd0d21c47b1b42e48f8510330921846f0f712e2547706f0f625c6b0d2468248348a20d61751b0ca1cc1343b10f0a213c2e9120b60ac1b84f0aa0ec3990e076194678730ce1a49511b2220ec2d86b1bc25c2d86b0c21ec248da0921941d8248651444491a3a8468e90ba1168981984f0ba18c359221d244c8706508e234318871a434c7a8ea4086f82f08a1c41ac5b0b90b62043487b2341343688d1d4244239d20b61a49510e09a1c46f21449c3282a8971127f8df0da0922790f04921e3785c8890b619438a3e234134368e90de43c468ea1723a42b91b21483))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_48 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf88a89c0000000000000) :=
(br 58
(k 7 15 0x6e0fc1122383f06e5b8448308a62044f0279120ec0fc531342045a84283b0721a45b04b0ba2382d8160b6148828a22345f02988d13c2685d19c2bc468691ac1ac47cb70ce0fc39c5f0490ce678ca0690d614caf0ba0e61a43099e43c1f8168430f62f8250af19c95)
(k 8 19 0x4a44485704123e1540b41d8b22345f0b511a1542985b17416c950938550ba448448590ae4288d05f1342042a8a610214c9112a3388f8468be1720ec590b914c11c8283b04520a2345f0a6408951841123384f0a21344584084907a1442c85d1129188f84d0ba2a8448b605b224458c215e37c3d92a17217c1d85723437c0542388d19c2d84d08915c911ac16635c144468be4085912a0a20f44888d1ac630278472140f6868c520431847c279021ec47c4685319c65a4606706730c810f68b88686325448c2d84b10a0f64a88d122358ca0911ac2982f85d0a68b86286313419c2885706b42c1784108e0ae298198470b64a90a0821649186b0b30d64a8f610a10a2f83581724409e4091a15c178ca348204488be2340aa244bb09a1ae11c630b64482d8448d723423469122358468b706933c651230d243c2d86325473))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_49 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf88a09c0000000000000) :=
(br 63
(k 7 12 0xb20ea2042e88511a2f82385b11a2682f84710a2083388b24416c408850f724e3a89104d0cc46a460821aa488850bd0c61d46588d48c3351704110a16c4883187548c8b8d232817830a1e1c22d82182d21a134338ea11a0b66b85318c95)
x87_h1_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_50 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf88a0980000000000000) :=
(br 54
(k 6 13 0x3d8570fe0fe2143992a04134c398d614c2f819c2e92a48415c2799a4482545f0f61fc1b87343c224248730ae19c3d8511541642e82687b0e64a8d20be0ec174570e64888884b0f62544285f0e61fc65)
x87_h1_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_51 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf88a0880000000000000) :=
(br 56
(k 7 13 0x2b91f10a19c33c948f5112174398610612545b04087a16c35a1205e2241f8b7040a123388785d10a2b8828910ba254428be1fc470f50b616e0fc2f8f60cc238850330ba2543583708e0fc2f8aa12a214691443243485d0a20ba354919021d45e83b25217c65)
x87_h1_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_52 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf88a0800000000000000) :=
(br 55
(k 8 18 0x8b09219a35c628630429661d85108b076889120412144685d072144308be059072598d70a23a4224610e10a22f92a0af1720b48924625417c5112309a1744a85105a2b8a60ba1844a84588d35c6f8d60490b222cb309518c3085118a1ac6504d0fe19c6b8c50b207b17c29a4611a3586507b25412a1ec5f0e6288d212a0764448904110a1cc5f0410be1cc650650f6308da0d509a144890f611288835c8905e3dc358632540842886b0d21ed230ba0cf1e6659231fc2542e87b184710298a2184164398550fe8d80643b0920ba288e20a20ec298850ba2f88a87f1943581c51b0c20ca2886b2547501d9120d2388918a617c17c3d88d1ac1ac6507f1cc91)
x87_h1_51)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_53 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf88a0000000000000000) :=
(br 59
(k 8 20 0xcc4685d0811120cc2e8ce09e1244485d164334448ae06e20a174891840b43386104689e2f85d04711a878ea112174278571541242345f0c220a2b88103319c2a9220ba154488cd02d0aa2b8c603b1024890f10f15c2a8e604308e1c82a84d2440b42b8b20aa1d47b0c634822c2ea420cc668398690aa898ca19a1cc1347f83d0ca488550651221ec691ac4142a921226244338488ca368898650ba3880e4289ea154348389123a4268630d64a86682d0ea1b42e4690ff2343882a88d0d28d83886911a2b8650c90e24a8631152446f)
x87_h1_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_54 : ClosedState 86 238 (0x5002000000000000000000, 0x80000000000000000bf08a0000000000000000) :=
(br 75
(k 7 18 0x1010a24444582f8592344883184511a2446b0cd0248ce488ee0ee2241b82c85f0ee599130d6144134448510ec7511f1e62447306785d1dc2346b1ec1dc1dc6f1161ec234398d61d4610449221845703788d0a23a8ca0f6434318195290ee3a8732463488483485d2443d86b0ca3887f10509e44c2241584f4243a85d0aa0921946719a3a46d)
x87_h1_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_55 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a2f900000000000000) :=
(br 55
(k 6 16 0x2083b0b29482103b4442887f8751ac8906786b354738452540ce448a60e912a448d515c3486501984f1b61342f8ea47c4385907512a41c6b09544c3391a0a61ac3188d10e1cc91)
(k 8 17 0x6e448950aa21c5b1070862f86589e1090be4a8448763181d44386306317c18c438aa448530c70c62349503a851224591cc4882e80dcbf23e16c7f84385f18c8907509a1cc950c210e086154258ea1cc3184f234234911ac1192444a88d21c2447310705a17c1d8950891cc7519c18c1b86b0398d614400c2886b23a4a85d1d4488ca0d610c2686711d12d1a64243186709e4a8ea2441ac3442f86b0a618d2923216c6090e3482f48906b0c60e62f9010630e617c951d442417c4a9a21cc1549121c0721344490e1443a90119c21c2c8530e6184691b40a221c2f8951d40a24485d10e254348e612a224610e911a0f4630438be368234730da29821c730c21a41d46311a2c818c438bd12a4486911f12a3a88d1ac16c8084a8d6234670ca0b64044687324457))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_56 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a2d900000000000000) :=
(br 61
(k 6 10 0xd90d22342b86a85723a096234398ea4a84391f1111fe368750350aa1d4690c22444a8d606d0d2858144750c22285f86323448c4a83716c65)
x87_h1_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_57 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a25900000000000000) :=
(br 63
(k 5 10 0x17a1ec7487508d1941ec328d208a4380e495095164358651d211a254871128d891)
x87_h1_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_58 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a25800000000000000) :=
(br 56
(k 6 13 0x1ac2ea2a1644884f21c3142c86b07e0a6438f60871125981683708e21c7b0871ac7507510e0f42c89118c20a1ac891921fc488870f6378488cf21a122398438b210e318868ea1fc6907508921c67)
x87_h1_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_59 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a21800000000000000) :=
(br 62
(k 7 15 0xba1d41b87f0bd17c0960cc751d247c6b05304511a1d46b1ec424174530b60ea3d83d922226358ae0f617c3446b21c10e948390f611237c328e911a1ec6b1290ba488468a633821cbd20a368178c10ce0cc11c4b0862220bc218a610e47c6b05323a3d83f86b10436c14c7b0d6308d209122246c8d0ca1222b8328d20a63d8de10e1ac2e8678b710e3d86f02f0d6114691c431c14c7b0650f63788e8e22261d43d8ae24473)
x87_h1_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_60 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a20800000000000000) :=
(br 60
(k 7 18 0x14c3f8688470b24040fc9518c09618c8d0ea35812c6b12a12a318531a4042258469092521745306610c1d41e859042318108d62b81846b08e12a888531ec18c0d60285f1d415c5d0632522f4691940f41742989a23e1ac3d85115c6f03a86f0f61591b0c2454128371cc4744a81486f4048d8c10c23383587f0ce067234198ba11a4a43986b15c14c3591b0ce4946907891a0fc348de3e81ac7b07f112378631c40fc0fc7309a1a487)
x87_h1_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_61 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000bf2a20000000000000000) :=
(br 59
(k 6 10 0x3a2583305d12a1cc3f2344449482e8671b4358ea05d2343a8390d63185988911a378258530e61ac318488950d6378d20751a41d46d0e2254488254752347b)
x87_h1_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_62 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000be2a20000000000000000) :=
(br 76
(k 7 16 0x10e1a4368670de16c7d03d8da14c378511941ec0ec2b86d1d4590db0ca2443686f0fa0ae1b47517c1d62485707641c15c3da2245c0963e86d0f61e46507b184378468b23583a8790c21f4888e20fa21c3d8791fc0ce244710fa1642f8468d6122328e606b0ac8983e83d9961ccc90be092194358de2220ec3985d1c477)
x87_h1_61)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_63 : ClosedState 86 238 (0x5008000000000000000000, 0x80000000000000000be2a00000000000000000) :=
(br 65
(k 8 15 0x8918a12c1c8d90d90fa17c5e91f1ac0e42589a07121c258770511c24486587e0cc7502d8772246284897a1340965b8c211f2bc1888909a2f46b0fe0960ca2f8331d4630c508622e0c46b1da1c63541683b1d40f28a81105a0ec328c23d842c7517a1f43f46b0bd0f61f4358c206612c318fe3482687923e1fc9584392b17a3583083508e318328510aa1843e8f606a1c4608491d44486c9222b88b86285f23e3582b87b05f4446c8ea22e3cc610791fc99)
x87_h1_62)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_64 : ClosedState 86 238 (0x5000200000000000000000, 0x80000000000000000bffcc8800000000000000) :=
(br 55
(k 8 20 0x9a314354408ea0520521c84709223e2282887a0b40a41684323e2691204a104238918490820ec4f05a16c2586704188a0f44084718c2042081905a12c4d1c40bb144710ae2a89181683b0f63885b87b224590470520ec2c84d08201e0b4710aa0aa3d8c203b0ae1b83d032102208551ac112248710760b42b8731740dc1345e87b22417a0fc451c42e85517c075246204510f61cd031ca45c650750b70aa0fc3d83d1643881e8891ac22241c551022f80ec358e22683888917479)
(k 8 16 0x1111063987b0fa20443c2e8812245780ea2042595e0f4494b4370491aa2247384b08b9ee2dc738af25a3d8224530fa20c358c609a2dc298651122e89283525a1242981d8ba25a3d9022782d8790fa14c1f4610ca12c4941992d03522e3289289e25a258ea0ea0d41e82d08105a12c4d04306a2247d18c07634c710f21f44748b8ca13c16c891744444485f8ef4747a8e71ec470af16e0812bc24a5a0714344f0bd0f62045b8d50dc154578b71120b29688e1f84084088f96e0fc578318f23e84d07d07943c5911f1ac35c5786ba3e0af0fa7b85d13c650810fa4141f9060e70d6204af1ae4148915c13c258570720ae3286e87b8e707a194bf1ec30c8d8bd0fa14c3d8258e23182046d97e2e8be03308a1941c83f09e4080b82d1d42044b0779021d45108904d0fa14c41a3e31847c3a97e39c778f606a1942587b17c0fc3a814444a4a354b717467))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_65 : ClosedState 86 238 (0x5000200000000000000000, 0x80000000000000000bffc88800000000000000) :=
(br 66
(k 7 13 0x1f86488e0bc2781d82d19c23612cb909204f2242f8e61861ac651de3785f82da3e3bc37819cbd17c47c168511947b0238ca16c8e85f1f44949683f01105a3384f0730ca3785b89a17c6306495e41c2f8e709a3bc570378a213c144630b61ac2981784f0de15c3584d19415c0942185730c7084d17c81)
x87_h1_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_66 : ClosedState 86 238 (0x5000200000000000000000, 0x80000000000000000bff888800000000000000) :=
(br 70
(k 7 17 0x20c5707d0960fa20c5307d13c2884d1cc1f42785709a20c5b07d0ae35c6307c88e0bc0dc428551062b84f19410240c651bc1ae9291d07e2461546f1ac0fa1ed1d1f213c359052163382b86f1061ba1ec131760570de9687309e2483e87b19c2d8288731ac610e708a1ac2689186f0d62b83586a0ce1e43d86b1445904d21a19c094269b215c3c86a8570ce11c2c87d184358be1aa0d61b8470ae13c2f8671251bc5d)
x87_h1_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_67 : ClosedState 86 238 (0x5000200000000000000000, 0x80000000000000000bfb888800000000000000) :=
(br 74
(k 7 14 0xb21ac16e2247389e06612c238ca3a83587510a0a62146515c1061acc30ea21e1ac7111a3185f0750be338468570c22243586312305a19c1b8651d46f07508515c2241f9170ea5f86708922e378f60ca15c4283a90d1ec3388d83f0ce1ec6f1cc1cc708630d61d43385b0891bc5d)
x87_h1_66)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_68 : ClosedState 86 238 (0x5000200000000000000000, 0x80000000000000000bfb888000000000000000) :=
(br 59
(k 7 14 0x5501948c2e4370961f45982d03705a0663e84b1942fc2d88f97246c788188610721444285f0e2254651ec2543587d11247c2144a87d4ac47c750be07e3b42a8951ec5707b8731b21791f03e85e39c8f8bb15c0965d8f70ae2681c8570660fc6b23406e17c5c8760b445c918590c22344489224a0ac2487b10a44c4a80891a2b88b9211946f0b71920651d44a8d61d61e48917a05a0ec328de2345d)
x87_h1_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_69 : ClosedState 86 238 (0x5000200000000000000000, 0x80000000000000000bfb880000000000000000) :=
(br 63
(k 8 20 0x12704106e164450f20f21a8448811342243d92a102224298590c21684a8ef12c184134bd1e6164570408790dc2083d92a0b4258ba12a24e2682582d184248810f30962e84a8570d60d45923413c1e41a8591ec2fc5d0e22541ec8d17c04308e8d87b3041ec3507605a0641b88315c20c3888112c750351c61ac2e85910211a2f89503f09a16c739120b22b8c606e1044685b0320a62588f8590ba2f8ce09525a0c88c86e0323781d47b86e06403c8d20c46c1bc3b0141bc3d8bd0c61643a85a10415c4687b17c6503705a12c0d48d1121ce0b48785f15c2e8ee1860b43e41f80305a2e8750111122b81c8b71142584188915e4b41f85b18c7d)
x87_h1_68)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_70 : ClosedState 86 238 (0x5010000000000000000000, 0x80000000000000000beaaa0000000000000000) :=
(br 63
(k 6 14 0x12c34891076464198430b61cc444368f90723e8298398da3e4770470b20e6164771fe1fe45c710f90da0e47d17c1ba1ec690b61bc3e8d60c61cc3d83d8630e6668470390c68e86f0dd16c95)
(k 8 19 0x570c20f23a86b04b0c24089112a11713c5f91d0ae1bc1781c8370da3e88e86f1ac1763888e14c0e21f423867454168571d62c81f43383b1d46512922e1ac16c328754741942d8fa0ca1541d87d19c14c6f17c1f43385f08e14c14c650d64682d86f0be1b42786703f0ae19c2f9760b69092a3d81ec1ec531da0dc1bc6d1f40b69492124a0b63c8911940da14c7d06f22e1f4488ca0f6318be0f60ae3e8b20ff4b44888d1ac0f201a8888e0cc2d82d8fa21e408e20de3ec2d83aa5a484951cc09a9483525a0d63686507106b1941bd1720418c2986b0de0c61ad2506f0b69482b8e63e8688f70d60e2628f205319e2b83b22a19e1ac510cf1cc33c5f1110e67591a0c616c388f303d2cc1d42f81e95e948f616e0d29287b25477))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_71 : ClosedState 86 238 (0x5010000000000000000000, 0x80000000000000000beaa20000000000000000) :=
(br 67
(k 7 19 0x660da898fa0b61fc3186925416c4b12d23e2f45d0368fa4a52506d0ce14c4d08d244238468e105b254238298631741ec4b1641ec868cf09611c12c5d0ae38811a338310f27789524a1745f03512a12a9691b0f23147704b1c22442d87f1bc11a4a9290de16c238708570e23b8378b22447305f12a0441d9070bf20e2b84a8e63587087d2421222f8710d616c81)
x87_h1_70)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_72 : ClosedState 86 238 (0x5010000000000000000000, 0x80000000000000000beaa00000000000000000) :=
(br 65
(k 8 21 0x4884084d1bc3c84a88d1b2244628c604d0862351520e15c1a8b306f0c612c951844848a8810f6338244670c61dc1343ba4a09e1bc48877124650910aa18c3383387710e3c86509120e3088116c2524847b0861348c8610ae0f61986189606a3146317c21c8f84a8be23e3384689509a378d60408ae0f43383b2cc8a8fa0653442081b85b12c12c6306b0ca3d83da2a0c612c3d8c234865806a221023b84b0fa0c42386e87b1ac10c611c43142186b24a1dc308248ae2322f81987119c21c5d8de39813c3d85f0de1dc5706a0ec398ea04b122758350dd086398208c317c7f)
x87_h1_71)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_73 : ClosedState 86 238 (0x5010000000000000000000, 0x800000000000000003eaa00000000000000000) :=
(br 83
(k 8 17 0x388218f21446e86d07d0b64884687d0921c43a8d6033474238410d61ba3481a85f08619c910e316c7f09112a1442d81986b1e47305b0fa0b6908328951441c8238710ca368530d61641a42d8c23d819cc30333543f829a3a0763d9020521226a87f91a0843489085b0e20847b1bc32c618630a6192398390d60b63d87c86f1b47710d2360fe1e4e30da33c364731170fa0e43b90222e1144a8f64381885d04d0ea3583c8e60ea3a46f06b0da3b82d86f1ec13c3b90e2b84081fa3e4541d47b1151dc83)
x87_h1_72)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_74 : ClosedState 86 238 (0x5800000000000000000000, 0x800000000000000003ffe00000000000000000) :=
(br 67
(k 8 21 0x3997e1447d8e703d09215c1684d1c41c42c83984f15c2f8198511ac7507104f2523a8aa0e215c3985124643c43c550711ec738da0732fc5d04d06e10c4283d0aa1740f6608da0fc2785f23e3480ec6306614c11c1d8e60ac1dc4b0c30d23590205249c1e89483509e238fe2121825f8b50510862d47b2242421447510909e4284d0aa18a18c908da174484288d50a6448b60863841982187614c2361743a8530ec4482b1cc1cc4b04d0b21a4448b605f0ec288d63781547b0550cc11c2e87118c1ecc90631bc0d41d8d6075304708b60e24841c8ae05a0ec2b8b23e810c3f85305618cc10e20b44843a8ae08614c8106934414c4287b1020f6728269c63986d8b63c8298790aa0e21f4491210f61dc258da0c11d61e4550da3982687511243c1d47d15c06a5d8370861cc3b8d20750e4278771070a64484d16c0e21f52b0721348b8d61c20ea1f421876182154298691cc2586b1bc83)
(k 8 19 0x3c8c61d42984b0ae0318421d8cb06314c1c8610a2444084298390a2258de0a60ce8582f03d4841b86308a0ea384288aa06e2186a8451847b11f0eb2460d42b8f61bc1ec378be2d83c8510b60a24446f0471ec7112102f87d484888de08a1c47b2040bc3d81481a8550de3087b4840fa5b8c31aa2283787516c144790bf10a1e4710178de0a42385b1b4730618c61823a82c87d1bc0d42a8ba2521bc4285b0e23d8811dc3842386182918c0b4948590fa3787f8350de3d8790fb1021ec378ba3f82286d0aa1f6408908de15c4a45e83508e3d88791f0ae1bc7507516c83))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_75 : ClosedState 86 238 (0x5800000000000000000000, 0x800000000000000003ffa00000000000000000) :=
(br 70
(k 7 15 0x348550961f4688318530e90d21f521222378309192060330de309020aa1e8378550fa338238592147b0470ae0fc3386f16c434258f70ce0ce3e83d8671d45f03785b2f4648c32460e41643a8f60666a82d86f0d21ec851fc1f43d9250ea17c17c570691446b0810354841a4d10b60ce2047b0351ac1881e8810d612c2f8690b62886986f0b6428ee07920e33cd121c16c1ec6b10e34483)
x87_h1_74)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_76 : ClosedState 86 238 (0x5800000000000000000000, 0x800000000000000003fea00000000000000000) :=
(br 72
(k 7 14 0x8d0a618c3486d0e220407614c3191a08614c94863204348ee22a0ec1445703b0a618c258da23410c8105b0e218c5f1bc1244685f1ac19c318338ba15c348338de39819c351d62242345f0863f8124810810d2968d910a15c1c46f11a1f48310706d3ac1c50d049204398218510da358318691741ac2b88117c87)
x87_h1_75)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_77 : ClosedState 86 238 (0x5800000000000000000000, 0x800000000000000003faa00000000000000000) :=
(br 74
(k 7 15 0x3842f8711222140c62e8fe11a3a47d8570d23b86581685306e1a4770eb0ca3f8338b60ee024078be3a87d8cb0770fe1d44689614c4882c8b63785784b0da17c2a8770de3fc3f88d12235818d191ba39c348368370d21fc338ea1ac7b0c30fb0b61a47505f0ea14c488de21a1d4748f63982e86902d0ae1ccbf0310d2648608910111cc5b0f31bc468224731dc87)
x87_h1_76)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_78 : ClosedState 86 238 (0x5000080000000000000000, 0x80000000000000000bffa00000000000000000) :=
(br 70
(k 8 16 0x10a1125da520d208222437868986948860cc07a9489614c0a636cc11a2134730608db2e46885f18c1dc4492121218c398b603b08948cb922612c304708de1343042b8be1746b02d8470a6164358734940a43ca2617244c390960ee7781152d1740aa7784b24a1745f1ec0e41ec2d86b2521042f84d0b222a1644b3b44b41f85b0be2e83596e288708390e10a62a8224e113c1822a84d0d23387304304a0e43a84d04b2242b87316c1123385b1ac1d4349a216e12c2782d14483)
(k 8 17 0x1e613c0a62d8770da1ac4847b05b0a21e40b6408da1d4672e405c148510f220448c409271dd2504306618c2986b0751ec7107905937c1ec7f12c0ee0fc40a5a47c5e88385516c5d0432420cc2582385118c2985b1340a68785b06611c2883c97e39c5f10702f982218330bb0561441d8c614c18c4b0d50a62d81e87f0b61d43e8d63782382903b0e2154268a20542589284b1e4144268f10a61146f06f0f612c5b1cc09238c3984f2042a9191b20a60a618c6f3040e47b07310217c1546338407a2043795e1b44b01897e17c3782ba3e3582f4219021ec1c84b16c83))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_79 : ClosedState 86 238 (0x5000080000000000000000, 0x80000000000000000bfea00000000000000000) :=
(br 72
(k 8 20 0x15c348550449720ec2044d18c2e82e8bf1ce08e348e20812fc1985109a3580d42685d1121c43588e0f4148510aa2f81ec470850ba288b208e1442a8da0810e2968fe0ae0f63ec2591245c2250712d1120c4218551c41550b20c1241252d16c17c598bf1191441ec168350aa1348306d02a0cc2884d10a358418318893f45b19c18c298449210aa2d81f8890964182245d89217c418551ac19c3685d10a398de0ae1fc348550b219c2e86b0830d62f81acb90be3186f01887b48c4187316c8d)
x87_h1_78)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_80 : ClosedState 86 238 (0x5000080000000000000000, 0x80000000000000000bfaa00000000000000000) :=
(br 74
(k 8 17 0x670de6c813c3f9c24843644b0a22686b10f09a36411c6c84d0763448d4b4206268d90de4883d8d908d1cc310e10fe1ac398b50521aa1e8330d511c2886f0fc0e48487b0672449684f07b11a2248e8c62d82442d86f41c2987086f0b6338358e21ec690c920e05c228e108e08a1bc238a217c1ac85a0a07e1bc168731a48503683709e214488f648434853015052092468e60a61744287b2362d88d873096234630d63b8354368752bc19c908f11340d62485704b1223987e0ea17c358890c43cc9291b1dc3cc768771b205c1683392211a1c81889e2d81f8d10a619c690671ec83)
x87_h1_79)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_81 : ClosedState 86 238 (0x5000020000000000000000, 0x80000000000000000bfee81000000000000000) :=
(br 68
(k 8 16 0x1147f8114b74640d83685f03a0941e87e0b41a8330e707e06c1989a05a204628b30a208e1242985f30417c134610a613c214514440ac1d9220c213c288711ac6f05504f10216c3088a0ee1a8228e10b64286285b08e2f8f625610a3d86d0fb16617c810af0fe1b46b12c2f4148c32321bc214228f606e40861881082828338a22322044b04d1fe11c1485117c6306d0922e413c1b83f232414af24e07e1345505a17a2dc358962463542684705a2f86c8e11cc7502da3e4a41a8471d20450a23d8630451bc6b1050e63a816c398ea0d41d44d20457)
(k 7 18 0x9497216e8c81d8660fc2582384b0c20fc278670d617c19c5b1ec0d61ec4288e0fc2bc3d89e1022f86718c45c258358c616e17c651a42f43086503f18c2d84d10a1a4571070ca454318de09298a15c7486330c5e83187b47c7702fa5a19c4b46908615c378fe24a4643b85b8d205e13c1f8470fa1ac7b06912c19c3f86b15c378e2049334278598573945e8408ce1bc73))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_82 : ClosedState 86 238 (0x5000020000000000000000, 0x80000000000000000bfea81000000000000000) :=
(br 70
(k 8 20 0x17c2d8670c22463ecbd05f09616c2b86105f0c22787b1f69483ba0a0860ee8f8b30ae4141041984b0be15c3d8c20360cc7f1940963284f0a61542d86903709e1fc610be10c1ec1692306e14c8f8bb15c7d0770660ce899050d43ec8288e1ee2cc7d8330820c2278708670c20ee3282209115c408fb4a41a8471443e4378330fa0de204bf20a3188e8330de194278918ae134750078670360cc7d07e1022586305b0ce13c6389115c3784889a06a1ec0dc8507e19c2787f1946b012d2920a48cb312347c288378ea119096328570fa358e61f60ee19c3d9c211c1047da5216615c3b87341405c198c602e0cc2d8731d441c2986713c0be5b86f0b618c3f8571ac89)
x87_h1_81)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_83 : ClosedState 86 238 (0x5000020000000000000000, 0x80000000000000000bfea80000000000000000) :=
(br 60
(k 4 7 0x17c6e8e51aa24a1ec750510aa1d46311f0ea1ac57)
x87_h1_82)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_84 : ClosedState 86 238 (0x5000020000000000000000, 0x80000000000000000bfaa80000000000000000) :=
(br 74
(k 7 13 0x1cc2dc339f61ac8d1d208a3c4708749860a26485991a2443b4268d63786685f12245c748f306d1ac7b04d11a0362348c966348448c30de1ec3488d06f0851a43d88d1ac6311d17e096464318148511bc4d08d09e37c378d60d60f2888d915c75)
x87_h1_83)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_85 : ClosedState 86 238 (0x5000400000000000000000, 0x80000000000000000bfaaa022a800000000000) :=
(br 45
(k 6 11 0xdc238570ca2244a8268650b22243844492a3f8278950510ae10c3a8534941d4278890ba948408890fa19423a5a06613c3c8951fc770134570763b8410a61644a83d87f2246f)
(k 8 17 0x5e0fc2381f84705907e11c1b8aa06e10c4287d0aa2b8ea24415c4a84709e2e81f84f06e18e0fc1d8572242982988222a13c591840bc2384307e0dc0fc2b8ea2546509503d92a2fc278888d10823c8b207b0662b84f0960f62983f09a2e88e8330961ec6107b1720cc1f84f0b914c650430331942c84b1a410c45430a5a4882682b2320cc2585310a1ec471fc0510ca928448570fe1744a8911241344a8e91d44b05f87509e2546904f0f22c8258ca15c4302041d9868c866222214348550330962247f1211642e8a605a0ec13c1549115c484178b21944a85d1ec7701b8ca1644a83304906610c890752263cc1984304712c7f09684f1120dc4b12909a1e443089484158248763b8248850aa13c218889122985987d89143c0f425a4a0b42dc7990f1c21651f0e909e2441b8890863e83f1ec6f))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_86 : ClosedState 86 238 (0x5000400000000000000000, 0x80000000000000000bfaaa022a000000000000) :=
(br 47
(k 6 10 0x6617a2047716e0b30f61e8888b207b0943c8ea5f81b84f07d4b4db03f8f61dc9503f1ee0b48f812d2d06e16c590258774b42d8ea2546f04f0aa2143b86f0fe16c91)
x87_h1_85)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_87 : ClosedState 86 238 (0x5000400000000000000000, 0x80000000000000000bfaaa0228000000000000) :=
(br 49
(k 6 16 0x204298591121342f8c909609a16c5d12a02f07e0dc7d0fe224238dd0b210a328488be1744a8f609212c3a85f07b2541fc5d1dc03aa3657a5a0b20cc3e8950ea3f84a8c22246f)
x87_h1_86)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_88 : ClosedState 86 238 (0x5000400000000000000000, 0x80000000000000000bfaaa0220000000000000) :=
(br 51
(k 7 13 0x5b2dc96892a4218c12c658c30b61a414c7d03498632c44a321121f4259190ba3e44a8c63f90902792b0ba3b8951f20ca254448170b28e8470be0ec17c3a86508e2547f1ec0f63e84d0a609610c298ca0fe0e4299122546f)
x87_h1_87)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_89 : ClosedState 86 238 (0x5000400000000000000000, 0x80000000000000000bfaaa0200000000000000) :=
(br 53
(k 7 13 0x2fc6381b8f94840bc1f85f03f1bd2712a2223cc17c488f347c9486307e2461044889a08e2d82f8b71a40c6918c9122428fe0b91021a43ea5222a204328258ae1a43b47d112928218b30ca4a43d8ea0692dc1d87b0741981984b0894941f8631fc77)
x87_h1_88)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_90 : ClosedState 86 238 (0x5000400000000000000000, 0x80000000000000000bfaaa0000000000000000) :=
(br 57
(k 8 19 0x2b8672ed211de3b41b83d8a613c7d09a0de05e5784f0450b62cd2d0370ce3d8ca1ee4a44b43d8ea2f82d8d609a0ec598228631ec1785b04d0b622a13caf0f6949122464740dc7d05b0c212c89065112104278a63a40cc2385b1ac3dc5f07d1960fc2d86909a17c888f30d62e8fe0ce4886387f16606e1ac298ca0fe3042d8f11bc1fc4f020a524847b2543a40621ac1f8350d2224b70330b62447f03f0ce244358b511c214634642249189549c2243583f9220683f84d0c61442906e09e2442e8651f42e44485b14c77)
x87_h1_89)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_91 : ClosedState 86 238 (0x5000000000000000000000, 0x80000000000000000bffea8000000000000000) :=
(br 57
(k 7 11 0x2222046586108105e1028e81782d15c2295e0ea3842283790210a1c418841076062409669681647d01b84f4944504705a19c5503b0a238449c530b63a89086306e16c3c90a0630a21d43ca4a0f2968be08a1f42a87510a08a1c45315c7b03503318c06a4086315c77)
(k 8 18 0x3b0a6288290291c41984704b08614c810470a60cc1d8ba02384f1747901889e11c11c3f12707a11c771541e44300b85113c1f43f05d0520f4198ee0f21b8c20f24281f51505a0ec591ec124948330860960ac1983b03314c7704504a0b41147d10a3d8de0450f206a1146110a1821d4551ec1988092507b1d4408960ee05d1e4428f6298ae2520574a4968f607b10a3b90706e0ee1ec428ae378b607603b0869685b1dc484968570760b6408578a63d8be0fa0fa12c0acb349447c1643a9234941d8dd07217c388288790b62e82e8430ee16c811ec631290810c616c3c85d1dc0cc1e84724e18c288370571022d81b8de15e1f44b03717c38c7483d1e47b19c08e07e18c850aa08e1b8074790aa0dc5703f0fa3082883d0fa11c4f03a90a0fa308198631545f0289760823c84b0be0dc6708508a1f4114810c21746f1ec16c3c83c85b06e5f8ff0b710a1d46f0630b68f8278670b60dc811dc6b))

set_option maxHeartbeats 8000000 in
private theorem x87_h1_92 : ClosedState 86 238 (0x5000000000000000000000, 0x80000000000000000bffea0000000000000000) :=
(br 63
(k 7 15 0x14c278c217c49c8e8ce08e2685b0bb0cd0d6408210721f4168d51bc0b6428f609a1b43e89617e16c2dc4084722e1ac3e8de17e17c308470b63d85f81e8f62c88a0f91c29082685f1640f25d89609a1f4258ce1022d8c60e210c3184d0bd0c63c8618cd1bc2d8ba0b606a1f42e8853dc2c84b0ce18c57)
x87_h1_91)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_93 : ClosedState 86 238 (0x5000000000000000000000, 0x80000000000000000bfeea0000000000000000) :=
(br 72
(k 8 20 0x770e63080ec218ee14c650b61b41fc258be05f2ec3685b05f03d08e1dd29034158368890a61542041d8be1cc2d90a07e0e62f84f11d09e3ba420854b4188fe3d83d87f07320a2f8ba2420aa1023b42a8531841dc6d0b21c40a41e8be3d810d2d0623f85d0310aa2d87315c02d0761cc710be3d821873121036618bd10212c13c238331ec770198650b6968730863f8d225217c348d50fe1d23b87318c3a4258948ae174318318ee08121618d290fe0ae1643e8814940a29483317c7b0650510ca928e6338948bd05f1ec07e4082f8f612c4a4218d218c7f0e63582e83186b31c6a82d86307611c359021ea0fa1ac1b88905a4542ba420ce2d81f82d07615c711ec19c1ac388f6204328f10863f85d87f1cc1a41447384b48c18c168390d28a86512d0ca10c811dc6f)
x87_h1_92)

set_option maxHeartbeats 8000000 in
private theorem x87_h1_94 : ClosedState 86 238 (0x5000000000000000000000, 0x80000000000000000bfaea0000000000000000) :=
(br 74
(k 8 15 0xaf1740f25b83f0ae0cc1d84b04f16c0ca8e8791f616c431d40ae16c338ea1ac2e8c609188e9287389e0568e89087e05a0dc1ac5515c06e2a811ced0d24287383113c2d8be1ce0d61d45f19c48c2084b1290d62f8318b316c7f03583d0b618d292420be16c5d0630d63487f2447b07918216c3546b06921418c3592205a0dc208c3033464258630b62442446b1fc256144388571121acb31d23d8de19208a19c2992d0fe0ca0ec258691847504483f09e19cb32420620fc2d8851fc3a8f603ca521d47b0d22b80a6328c91d40cc7b07b16c5d0750d21ec0dc2b8fe3180fccd0be1823841fc611d43d8de39818cb70448634946f03185b2dc378ba24a3480a657a4a2423f85b07f1e60e4378c60de358ea0d62ec1ad211ec77)
x87_h1_93)

set_option maxHeartbeats 8000000 in
private theorem x87_h1 : ClosedState 86 238 (0x5000000000000000000000, 0x80000000000000000000000000000000000000) :=
(br 81
(br 79
(k 8 16 0x971fc25c8e8361260361a47f1c40ce3f8088c51dc24c7b1b422e48c930690e606c128fe3a87185f0ea04a06c168411fc7907b2160650de0881b12e3f85f1f40ea328358e20363b87d2041f46b8530d6072204288370f21d41dc6d0448903b12e2242c85f07b1dc3242f8e24388b82510e11c368828ca0861b43d8fa1642f87705304a4490a00e1943a84385f0ca1cc7d0b910e38820838822348628551b439c810872241ec8520c1ac3881b8ea0c63e89383d0aa1fc790792241f4850590be4391609a19417c0d8f22562042f8fa1f2404358da05b0d60d8d20e61542f8692141446e83e87906c2f9120793440188106d3048723c23c0ec7d0be1da17c6b0410524181c84f0be4480d90a11e4387381b22c8d)
(br 73
x87_h1_0
(br 69
(k 8 18 0xe20fa0fc6d88f2040e23385f0790ca3f8c60892fc3f88d835112738631b63a84d8918a21923542884312a4785f1bc12a3f86f1ce1943e83f8be0ca3b8f606b2042e86f04105a12c3e8288811c42f8f6508478670670fe3187b0ea17439c3a87f20e1746f0d71ce0b47715c2c83787b0ee23c1bc4786315418c3788f1020c61ec3788f4246721e3341e84f2441043887d11236c2885d0ea0ea1483a8408560bc148db0db0a23d81e5380fcb51ce1643b8c910f23e1f43f8e22143c8428be1bc3142f857284268508ba0ba1f43c8918db05e0594e09e19c379224386a90d18241c41c868920fe29c650350d6144539020fe0942d87b46c8d)
(br 70
(k 8 21 0x2988f016c4919c478631f423c23c318fa36c4a8d21e41863c8478fa0c21a4448ce2f82985f0fa2541846509e398619110d233c7f0490e71b62548f08f11c384590491941044a8590c218c5f11512e23c7d1bc1fe3382987d1cc2d87f05d0a623c8d8de0e61f43787f18c2f9420a131c6a88908f42c2b8d60ca33c1345f05509617c590d62223e83989518613c890630fe19c164308de508ea0ca1ac708590390a247c358be0be3e8a11ec36c77859047942378ed0249de3e88910b03a464448a117c8708f02d2843d82187b19418c4787b1641e44702901e2845f07b1ac850ff0660d64487f87f28439c448951423d815c449ce42c8720c17c3a8810490530d28082d08112e8887b0d60794e0be1bc17c378874241ac508ce29c91)
x87_h1_8))))
(br 79
(br 77
x87_h1_9
(br 80
x87_h1_11
(br 71
x87_h1_12
(br 73
(k 8 21 0x2d82e85b1bc2a84d0c619c890fe05b47c1744ba1a12e28863106388174269121c42746f05d1647708b0fe1142e88305f0a61dc418e2164650651c20421d8830d70ca2986b8831447501bc4b8ba05c770ca1c44188784f1d4318d222215c3882a8410a617c651b40c6448710891ec3483d88b1940ca418710b6368378190b21943d8691d44142a82a85619c771ac1941a46ba461dc730d708e36c2c88b0e11da3591a05a19410cc51ae1ac0b42187b14405c1684f1d48105f10611c8281d9121342985902d11a3290a0631bc3b8670e205f0ec2486506e1cc750490e61bc6d0d70c61d4690370e2408388c500e084238258691ac3a9061fa46840873214a7)
(br 66
(k 8 20 0x9d0e221a0a622cd31ce8e822c5e98a4146f06613a1c42b82f86d0e21a45e98a418378c50960d4868c635c19e4347106a134750790ca20c8288e0352746c82398a09e1bd1507133c194194530de22c258ae1063986786908a10618c391b215c6d0531da338fa0c61ec1ee629061822343289d1bc1983c88e1f47710908e0cc870330331f4438471fc0ec20c7520a14c8908310530c238618fa0de6b8418750fa19d0903921c1542f8750fa4481d4870e620c3e91617a4694e0730ee0ccc90a614e288691640aa3b83f8ca20c154a70531061945f0d20ae1a46d0f60aa1a4028a727429c87080a3a20c538e609a194439022245b)
(br 83
(k 8 17 0x3ec328329ba1cc264098750d21b41ac7120c1a40d2328770de0a49d1060f47d0350aa0f411c3582120c0b8398631063e8f20430da2681b84707916c670c91c41983e87a3f8298731061ec484848830fc12d110398a239c3a89a20a0b4274e11a419c3c87306e0663f8ee40839c349820d23047b07e1242990704b1c42e8810e707a0cc238690b63f81c84b0ba2049921c102444c31960f2364318dd0863d81d82588704c5b0a61021ec83224174438510aa1641ec7d0eb2260843987d23a05c710b50ca144398171d40f4791032224080983d04216c0b8792242f48d82a8b6364148210e2419160ce1ac3186f1111dc1d4359160a612c3590210222c758fe1164388908120c8d)
(br 68
(k 8 18 0x762746187087f0de458458c610c18c2a83c9aa3145b06f1b629812c7108616414c6f0ce2882e8971c21bc0c41f8c606610c3183f1e43382084b0be25c710b63584442983f2740c41f8e216c1b84d2040ba1bc8b0c615c2982b84f0de1641b8b60f23583186b0a636817c3c87e4046705115e388ea23e3ac658dd0720b618c2a8d63b81442388a0f41a82d0e10a61ac318fa2561f45f8cb174274288470f22a84e87919c274770791d417c1d8b216c7b08113a06d4148ba3e3ec1ec3b85f08e7084b8811f611c510fb18c3ec3c85108e3a82787b0d40fc1287f08212c6b20c0963881c84f2041ac2d87b0c614c408ba438698630870ba19c5b05b10e358438e108e13c3588120c8d)
x87_h1_18)))))))
(br 77
(br 71
(k 8 22 0x4905b26422c3f87b2445d05f0ee22c338730f6288939071341322783b1841ec6e8930ce1cc3b8aa1222c89702e8f60b64082d93218c7d0199012046e8488470b64c8238971342045f1261023d8ca22e47c4b8550971f414c3e8ca3483d90721a33c4c88105d102318691210d2498da09609a0fc2d84b0ee4087b0d23c81e83088109a4c89108b1223286712e1022646d0670da3481942a8ee2d4398331323e8791bc1743682285518e3a47b0d223a3546f2740ca274930510b2174328911ec1ec6311320a2443d86d0e6348790972261946b87b1bc14c3783498a4084081522ca105f0910b61443285f0da09e1dc458ae4086d90518c1ac3c9131a48505b0811f4828792461a41e50f0490be4e89184b06e0a22e8671bc1e43386920a1646d88528487)
(br 80
(k 8 21 0x24c8c83886d1220d6348fe1110b619c691f40d64b8e507f13a2385709713a3384b8ca3d83d8808fa24c6303d97a3241ec691263987489320a2260cc4b9051f43587f1d4092498630ea0ca2747b0ce07b0ca898dd1262e8178690c61d84b85212e16c3d8cd0c6388358da1263985f1dc0ae1b48c8fa12e1f43289d0ea3f8338971c411c4e8570ce3d81084b0b21d4909130fa3b8911bc49c12c630ea1a4378930751263f8638630ea909060831d43d84b0c61bc6d8f2106464259130791ec6d83d8c64280ec2b86513a3788d8d513a3191620e16c3486f08535c1a82592306a17c3788a20e14c2b86f19434c750730966381746687537c428ee0ee3e8830571ae1bc4e87f22c8102d8410a618c2c8f21543585f05d1bc174918550de3a89184b0ea154710d20821e4348ce0de0de4e8752460cc2d8691dc1547d0470fa4281a47f20619c4b8f608e0c44b84b20c87)
(br 69
(k 7 18 0x248572bc991de25c1948b8489ae3bc4a8970ef12e3984c8db1e46f09706a24611c3389714412a6b8af0338a23789715c12e799171cc750488951061e4af0ce25c36c6f04c95e2e8c309506a15c750fa3181748f8ea1dc388790fa4381e43e90e1923a94e14e14e174288590fa254870c318c10e4b8de4e83942b95e1bc8287f0ca2462747507921c539020be16610c7507d13a3185388720485)
(br 67
(k 8 19 0x8512e1743a80b47510a3383a86b10a2a84b8e209746c6909717a1740a8851261a46d0c91f619c9904c8da174428630991a43a8310850ea1a44b89519c25c5516c1d4254512362643488383b19e12c6d1bc3c82882484f1bc649130f22360e4268590921743a8990f22d8ee0851c41d8219de3e8608c309215c918264c74548383492e418498510d907e1742692e0921d45b0f21c21dc6f0d512e2f86905d1ca338239064e82d84723a0692147921e06a12c830471bc810d907609a3b8349063143a87d88310a4e84e8d50be16c6f0851e40dc349020721d43887b1f4a7)
(br 75
(k 7 14 0x1f4324318610ca0a21749511107e3c82c86b1c43241b4e11aa0749d1ec1f4388790ee0843d82485f29c1e43e87f2746f06781d07e2f4288f607d47c388951662442884d1bc19c830bd18c570f31c206c1f83887333c20c258cf18c434570c907615c6f02b0ce3d83597a0da0b4058c90420d65e94e3a819c7b10624436c3e8951062485f0cf1da3845e8631061ac7509d1e469)
(br 65
(k 8 20 0x8b8498630d21d41cc32a3e3b83291706e1d4348fe0ee3145f0630be8381243283b1dc1b8de0d20c21d46331c1943883d9c6144378930be124670850da1a44ac498ea1ec4706f0be19c3b9150f64c8488c30931b41a46f0851ec3882a8c71c63a8248650ea0cc9929c1341f85f0de1dc3a4498ca26431c750490ea539020ea1ec1ec4c8961aa264631e42144089907f0c21dd1f06a21e5384715c2f4618490f91944c81a8e32042185e8da3e8398770de1e61442b87b47c238750470f2254631d21f49d)
x87_h1_25))))))
(br 80
(br 71
(k 8 17 0x1ac14c2d85ba4a22c398ba03b3bc6e89106d0ca898938651cc2f85d1ec0a25b880a3e1ec1ec5f18c122928ef0f22242f90e0fe0fe358318e622e1b4308630ee0e42e89d0ca3d8871a407347c2e88714c1d86b0d222c22c7386944c0da274bb1e63d8de21235c2f84b10e0964b41b9050c621ccd0530c621d0f0770be18c3d85a06618c298d20f23786d8d5112459020871e44e8610da1bc4283991f22212c690310964083d86f1022151320c23a10c418f50d21542046714c6883d88342c1ec2f8670d218c419a611221c4187b42420c7a8550be0aa348c20ce20c218de4681dc890fe1ac1cc198da1bc41c2a8d71a44086106919c1cc348ca18c17c3491a0d219c109a62221842588d20c93)
(br 73
x87_h1_27
(br 69
(k 8 21 0x76194bf12d1121aa474af2046b8398bb0f60f61cc610d6468238ba17e4742f43d88d17c63046a1a47c828d715c49c398bd0c21743283085d47c214810f708e15c7b192102898308e50d6468911bc1ce2247b0391021ac8d09615c2e83888318c47c468811bc670ed0962344187882d0ca2246f10d15c2345d1923b84287685d2fc6b8770550e21ec2e8de3c88983d91a11a3787386720e354810bf23a318fe1aa42c3547685d1ec6191d06b1dc1748d21c1ac398670f621c1dc5d0870421fc6307b0ee204438de4e81f43890e0ae1844e8cb0ce3d83d8710d620c6307113a194448871bc97)
(br 70
(k 8 19 0x1d8ce15c238e70238330f6328670670862c8238c2086348fe0f64647483705610c1d8330fe2260ec531dc0661747720a1ae2b87481119c5b03f8770ba5f8db17c0ba3d87f09a4046311b11217c2b8651020660ec298448b618c770bb04346c4485b0c63f8928610ee0fe244571123d8de0be12c18c218d22440ec770f63580ec1795e20418c0ecb30b69683a42d8412bc8991d1223f84287508e3d8358430ae224298ee39821464a424144142b84a0f62783942789a19d1311120e4643303f0fa15c1ec670de359060770d21cc1dc5b3bc0942d82d9da2dc35a260c61ac449b60b30b61ccef2262582d889096268948630d625219c428e60868d8de0520240c844a4a1bc5f06b06b1342b8890891bc2f8ba09a19c3585720c87)
x87_h1_32))))
(br 78
(br 73
(k 8 23 0x22a34c4b8431c4174388ce0f62a8298951843183244b8f614c690b205e0fc4589709e166318670810a213c338be14c7503322216c2e8971b411c6482906616c388972263f81142e8971ec3687f12512e264338ea324650d71d63fc43d1311312e11c690690da25c66855194132178ae22617c8109518c7704b8f61dc278dd08b9961dc651cc42c3dc7b05512e3a84b8750821543688b1941ec690f12461547704b8ca398d611f056919170ee4385c88713247c358e50cf3dc264388951dc3bd230651cc0fc8f8630ea264611bc48c4a4858b611c1785303b09a1c4298de0be3290a08e0ee4442585b0da408408d60d619c990ea0961dc7103f87530c850850e22543a89918c3243a8ca1321343a8810c612a358c2418338690ba184318730690ba3d84c8730d220c6503d05211c328551dc16c418530ca0c21a4328f63583990906620c6d0438ee0d2328d51bc8f)
(br 69
(k 8 20 0x3e8b61c416c388a21840bc4b8ca17c1f41b8ce02d96e9287707e0ee194470590e61c42a8610ca4b82783f12a11c3b8d618612c3983719c7504b88e4343b8188771842143b8e62245703990a1643087111212c2f86504b0c2224358a20c22243292e0ee1943084b1d46f03082d30c3284109617c0fc2886509a1dc378e62e83284b0e60966184b88f1123782585f0e62e83887335423c5b85f1ec474418971d4630970ea194338710ee0661dc730771ec2586f0ae17c4740681518c990388f6106194630de0fa12c328ea264878cd1fc23a1f4b705e0fc1c4358470963781684b1fc2b83787319c1fc3a8ba1ea3548285117c14c3590a408708350960760ad230851f412c5f02fa3a484378ee0fa214c321c4940fc3f84b0be3d8648328f6084398151d439c108bf0a61ac6490e04b10673917204a7)
x87_h1_38))
(br 71
(br 73
x87_h1_39
(br 83
(k 8 19 0x194308fe17c3386b0208cd1ec3986708b0aa2b9121111ec0ac3386b234790670fe1ac3987b1742341b8468ae1ec1845d08d23e175211f4184258470fe0c6398198f20b618c7d0f63480ce2084d0969182d11f2223e8828510f2234238be0821ec318d24081f43188320418c510d21021ac5d02b1ec6d07d0d24243183485545414c970ce10c2ec2686912c2d83c87d0d2398608730c212c830410ca1a46b1bc0de1a464879304468349a20d23583584909e1e48121c20418c3588121c1f46785d1023783984b1a49103c90e0664687389615c12c6f10233c1ac2d8670de1b4db0228de4488b2140be1fc8d0da1cc1cc878f51ec1cc3d8d2244378878471221bc8706f214950630411e4154348f60c63686f1011221547d07b0de18c8103308e2447f0bd20c3e40a90e1d64b83d873106148234109c60427c82925499)
(br 69
(k 8 19 0x7b0b70ae42c9917a1322482c84503d2bc4b09913419c358592442223d89914412c3b87b1760f24a88b8952643542f9223782c85118c0732644885f0911fc3189219c3787b0f22e84c85109a18c2e8c90de3082691f11f05a1348b8332640cc258ba1ce3cc5111f18c1fc2e85f12a3d84a8de3289383d1b60f60c6104b70b63281984b0c61ec5d0d50ca269020f63540ec358de0de1ec5107b1741342f8c61aa36c2d86f20489044a4a0652f41c8f609219c3d8ba16e12e3d9920c2314768891b64082e88117a17c6d8c918c7d05e90519217c6f1230be408828950de09617c8118c85)
(br 68
(k 8 21 0x30436829a4a01f84b14c8887d1cc21c3c8b617c8d04712224240425c8d14c10c488b610e2680483917c6f06f0b22222f8531ec1641ec5b07317c1242d83d0860b43c84d1bc510368914a408a3786d12221c5b04f0b216c488871ec2885315c1bc3b85b0770de249110f21ec5d12521a41c0ec378730a214c8d0430b614c3d8ba308488870ba0da47c4888715c12c828911bc4043983b23415c398330b62bc5f1ac0e6608298f61ac7c85118c1a65c8ef08d17c808ce07d17e1cc5986b2340f42285b1223d83587b174318fe07b1741fc6b02e84d13c2184908e1445f0de11a2d81d82b0b61ac2184b0be14c6104686f2f41885b0ee3381a85d0b61343b8c616a16c378d706e4141bc5f1b48101242f97a414288de18c85)
(br 66
(k 8 19 0x8108d4945b0a610e15c2983b0660ae258d211a08116c469f23383485711a2f80f42d90e1a44084a8810d22984b0432346b0910911a46d86712a0b212c1e8911ac630450438a63fc8d05311a348228c6144730b911a204338488ae1f2254468c60cc244470d306e12c488b60b418c468aa3b80cd1d10908e468278ae0961cc488488d617c4a8c60a60dc6919412c36c198a61ce36c3b0862462d8248511023185b8490be3589504911a1a4328e61b6488de0a20cc408439270be1cc630de1761bc4501b21a348268ef1b62b8da05b0ce1dc2f90e08a37873080872164228910de3181781b06211c691f411417c8d03315c3986308d16612c358631a47f0330f52342b8198de05215c378961a2244254488d60d42344b18c83)
(br 65
(k 8 20 0x17a35417a2f867035096318730de3e82a86b1ee11c2687d17a1cc258d20760d26284307d0aa2b81e8d6082268f20630f2144b71840f63485709e18c3783192232821c350d62f4244730c23688e8f9082354354ff09a0d217c198410c612c650fa092799020691f41cc348ca1b412c2b84f0de1ec36865184c90208d20da2f4348c60d2258fe05521c0d4258871ec184398c90963482386118c184358de4a80ac208650fa3d84b0520cc3188b87d42c11c258611ce4a9322424ac8584b0f60823f88586b10e0ccd90290f68a84084d13c2cc268c60c61bc2587b1848d)
(br 63
(k 8 21 0xcd12e3282d06a12e19414c39a3a46843c6506a0f48112d1ea39c410920972348b84912c22825c2c8791ac338650be0a63989a0b231814cb30d618c3d8731740ba3d8810c62342f87318407a3d85917642c758330c6348918410190f61045d0be03f1ec730c625c1cc4b8330c6348da0660b41c83f057114258690e918c7d0098531ec198198e618c0cc2d8d64c8218eb0624884683c88d0da3d83d8b61ac3984688a12c16c4b8910f62e8858c626495)
x87_h1_46)))))))
(br 73
(br 83
x87_h1_47
(br 76
(k 8 17 0x1b44b81ec470b622c3689717c1546a87303310e1cc6d06125c2e8e20ce1a43687b07f10e2f8730c64a83f8810e2268338690da22c408408ae1ec5304b8e225422c4b8f612e8b8690330b625c7319445c194369be47c7f87305f1028883992a1ec6b0868921b41d91b0e615c19c2e9021a622c4a8ca3b84383192a1c41ec19849116328268910e61845708b09115c438d6076194771bc1aa1a83b0ca0864084a87133c33c258771021944d0ba08a1641dc4d1021ac6d00d0da0ec5f0651cc7506a83389a0ec21c570d6348610e223619c2690212a39c7985518c134408ea19483)
(br 67
(k 8 16 0x2f87120433c750da22e22e2f85d0da22e4a426902244c30711226a83882f8a22d42da1616a10a298908911bc8582c87124616c971a40711bc9383d12e948339c214416c8105512e0e26b88114c0ec2888117c8906f8590ea4b85508e16c1f84b92209747c458be06e0f42d85505d2441d87510a3784b8d2358878550d22361ac348de4a82485509a1be3582691f08a154630de11219c51089096388268ef21e348448f10763685c84b1123a83486d1124a9060ea22c4888108309e2242049130c19848a161221c48785d15c3687092a1a477)
(br 65
(k 8 19 0x1540ec6d0950de2688d8b9184244709170453a4628ca0950ae1052922e3146906d16e15c3145f027a4e1b4670c21dc1b43089a18a329020c216c354670ae204334c5224444628e9214344488488ae2d4254e120a0ee15c891024683786709a154222144811b41b4770fe1021142b8c21e61348b8ca0820942785f2343fc8b87f2451f0510da2141b4651120ce1242f8530893543b8572044a869095234630df0698dd20a0bc4522a5788388103718c5f0838be1f84f0b715c46c3288b84f1121f8ce1be1851f03496e13c3191a1be334198de3587b86511216e254e90fe0851fc3789a1d6578811d40761246d089144268248df23e144268d61221b46108909a0ec7505117a3281443a8d611c6925c314489212262cc2087987502e44d1f0f31ac71)
x87_h1_54))))
(br 75
(br 83
(k 8 20 0xda3182d88b0d614422c389ce4741cc331121147503d06a08e0e43584b05a0ec750eb25419c6d0e20ea22c551ec0951e43086d1ec388890308da1ac288ea2b81d4648bd1ec3b82c8da1cc388d50fe0ce3c8d21120e6144750b61ac388db0711e43cc7f0f63782e86b0a622c838670470b21ac7b23416c2086118234c0e41b8e91ec474328d60c23981b87911a4583d8cf1c47d03f87d2343486b0e648818c298650530ca088210e23c86586b0e6194108ee2020c42085b0421c47d0791fc0ac338f619614c318210e64893217a0cc3a83a8ae0961843a8e10723d81983f0f604c2582126483)
(br 69
(k 8 20 0x3e83716c2a8650c20921944f1251b63583e8960950be6a8410a619436c2f9120cc258ba1e64243e84f1d20e413c9521c0ba7989505a47c1d41c8b213c328a20ea1ac298590be1cc2e8610fa1942dc878db2245703508e0a4268590a617c47c2e84d12a358650650be398870b71c4630d50be1ac3087112a0452242f84112a39c570ca3783889507111c7087d039444298651ec0961cc750ae1443187b0aa1642245d0be184328318e21bc4a8ce0ea07512a3385d2226c8868671b62b82385d12a17c8384f1ac3091a11a1743245e8611ec2346f1dc2340dc2b84f0de3285f0c50de3b8610f321645c6b10f20c47c3991719c99)
x87_h1_63))
(br 69
(br 76
(k 8 20 0xd51c60b41245b0ba15c2c86a83b0911242b84f1ac122388bf04916c1042c8910ae358be05a1243d85718441c3d85718c0bc278571220b611c7903b1c44687b0be328174710911ac2c85f02d23e3283d92a3984742d8e217e1442d8be15e2dc652043cc3d8db22e2543cc4a8ae378494b709e22e2344a8de17c830dd1f21bc20d1f0c317c164328f63383ac7306a1a6154570f63a820c6e8eb1021ec3506b1061d85711717c104f91fc10e254eb0913e42344a8e60de2b8388610ea3d8288ca0b21944a8eb17c77)
(br 83
(k 8 20 0x3284b0e60e24ac3e97a08a08a448350fa0a22c8448c20a21f47d87f1947b0b722e08217c4d0fa1ce9184b0e703d2fc898411ec810350ca0ca318939021f47903e8920b439c1b84b2043283b040912304258651cc0cc258a206e0fc8782d0fa3d8ea16e124398651021b63c8408ea2e82a8878ea05539c791020b21ac4d0ca0e62e86487b1f447c878650fa2f8ae10205e11c1f85f1ec3e82f88115c8508504505a388288351342b8388f21542d85c84b17c2c81691f1d42043887508e16c5d11d07615c7d0d50fa3590e0e70be1542c85b0f21f48702aa1e2145787d0850fa3d8ae0e62f45d07d324770eb252052164208470fa3d82e8670ea1ac2c8a2124218868570c61ec8f8ca0421445f07b3741fc35a0e1ce15c2587b204374328ee1ae1f43d8c20ea1f4832341647d86b0bf0aa0ee1ec5b21c1cc2e88d1d495020c8d41c2f8dd1231ce1042590222491)
(br 72
(k 7 20 0x4184b11a06a238890a213c41c1f8ae3081fc289962f82788308e17c3f85102b06a12c2990209a16c571943884187d08e2bc7385f18c1241583f92a2e8408bf0fa2f44685f0fe0ae2343187b47c6708d1ae1fc318d611a1aa0ed231020f6224570be1946f08e96e09a0d6224f70623383f03f1ae2f85720a1762041082f24218c6f1cc0f63743f91a1124ac3d88d0922b86f1dc10283840a4a0b21344086b0ee2885f1f206a17c5987b19c87)
(br 67
(k 8 21 0xaa4a85904f10a0b29483d8730ae13c950f10ae268551d410a4a8b612a3182149508d164268ce192134918ed0532543646285709a154428b63b8428be17244c2c8950be35839c7a8671643584689a17c7f0468ee0772343aa5a47c5e8ba0420526486b04d10a3dc178431b21ac5104f0861644290911c7104685d10a6082d20e2542cd2302e87600c4a8be1230923a8950aa174428a210a234731bc05a15c2da2612c2f8390ba3bc928fa2521f41f8770771341643b8b60fe3b47105b0ee164268bd1742145f05118c12c468710ee1cc6f1e41760bc3f8431c47c87d20e0a230c6a8d60860d44d04288e144278258de16c2147917c81)
x87_h1_69))))
(br 76
x87_h1_73
(br 83
x87_h1_77
(br 67
x87_h1_80
(br 65
x87_h1_84
(br 70
x87_h1_90
x87_h1_94))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs hc1 h3 h16
  have hxq : x = 86 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 86 238 (cells c) := by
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
  have hfr : Fact 238 (cells c) true 0 0x5000000000000000000000 := by
    rw [show (0x5000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 84)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc1))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000000000000000000000000000 := by
    rw [show (0x80000000000000000000000000000000000000 : Nat) = (Nat.shiftLeft 1 151) by decide]
    exact single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))
  exact x87_h1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.result
