import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3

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
private def force3Bare (d r : Nat) : Nat :=
  let a := Nat.shiftRight r d
  let b := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land a b) (Nat.shiftLeft (Nat.land r b) d))
    (Nat.shiftLeft (Nat.land r a) (Nat.mul 2 d))

private theorem force3Bare_eq (M d r : Nat) (hr : r &&& M = r) :
    force3Bare d r &&& M = force3 M d r := by
  have strip (q : Nat) : Nat.land r (Nat.land q M) = Nat.land r q := by
    change r &&& (q &&& M) = r &&& q
    calc
      _ = r &&& (M &&& q) := by rw [Nat.and_comm q M]
      _ = _ := by rw [← Nat.and_assoc, hr]
  unfold force3Bare force3 shR1 shL1
  simp only
  change ((_ ||| _) ||| _) &&& M = (_ ||| _) ||| _
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  simp only [strip]
  congr 2
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases h : M.testBit i <;> simp [h]

private theorem force3Bare_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r)
    (hclip : r &&& tiles g (low N) = r) :
    Fact N c false j (force3Bare d r) := by
  intro x hx h
  apply force3_sound hN hj hn hd hd' hmr fr x hx
  rw [← force3Bare_eq _ _ _ hclip]
  exact bit_and.mpr ⟨h, (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hx)⟩

def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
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
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land s.1 M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3Bare_sound hN hj hn hd1 (by omega) hmr0 fr0
      (by simp [r0, M])) fb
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
private def allClosed (M active : Nat) (s : Nat × Nat) : Bool :=
  Nat.beq (Nat.land (diffuse 9 (Nat.land (Nat.land s.1 s.2) M)) active) active

private theorem allClosed_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} {s : Nat × Nat}
    (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : allClosed (tiles g (low N)) active s = true) : False := by
  obtain ⟨hr, hb, _, _, _, _⟩ := hs
  unfold allClosed at hc
  rw [← Nat.beq_eq.mp hc] at ha
  obtain ⟨x, hx, hxclash⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp ha).1
  have hx560 : x < 560 := by norm_num at hx; omega
  obtain ⟨hxrb, hxM⟩ := bit_and.mp hxclash
  obtain ⟨hxr, hxb⟩ := bit_and.mp hxrb
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx560).mp hxM)
  exact Bool.noConfusion ((hr x hxN hxr).symm.trans (hb x hxN hxb))

private def activeNext (g a : Nat) : Nat := Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g))

private def verifyLast (e g M active : Nat) : Nat → (Nat × Nat) → Bool
  | 0, s => allClosed M active s
  | k + 1, s =>
      if allClosed M active s then true
      else verifyLast e g M active k (step e g M s)

private theorem verifyLast_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} (hn : ¬ Goal e N c)
    (ha : Bit active (560 * j)) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s)
    (hc : verifyLast e g (tiles g (low N)) active k s = true) : False := by
  induction k generalizing s with
  | zero => exact allClosed_sound hN hj ha hs hc
  | succ k ih =>
    by_cases hex : allClosed (tiles g (low N)) active s = true
    · exact allClosed_sound hN hj ha hs hex
    · exact ih _ (step_sound hN hj hn hs) (by simpa only [verifyLast, hex, Bool.false_eq_true, if_false] using hc)

private def verifyLanes (e N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => allClosed (tiles g (low N)) active s
  | [rounds], g, active, s => verifyLast e g (tiles g (low N)) active rounds s
  | rounds :: next :: rest, g, active, s =>
      let M := tiles g (low N)
      let t := advance e g M rounds s
      if allClosed M active t then true
      else verifyLanes e N (next :: rest) (g + 1) (activeNext g active) (splitLanes g M t)

private theorem verifyLanes_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (hn : ¬ Goal e N c) (schedule : List Nat) (g active j : Nat) (s : Nat × Nat)
    (hj : j < 2 ^ g) (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : verifyLanes e N schedule g active s = true) : False := by
  induction schedule generalizing g active j s with
  | nil => exact allClosed_sound hN hj ha hs hc
  | cons rounds rest ih =>
    cases rest with
    | nil => exact verifyLast_sound hN hj hn ha rounds s hs hc
    | cons next tail =>
      let t := advance e g (tiles g (low N)) rounds s
      have ht := advance_sound hN hj hn rounds s hs
      by_cases hclosed : allClosed (tiles g (low N)) active t = true
      · exact allClosed_sound hN hj ha ht hclosed
      · have ⟨j', hj', hjlt, hsp⟩ := splitLanes_sound hN hj ht ht.2.2.1 ht.2.2.2.1
          ht.2.2.2.2.1 ht.2.2.2.2.2
        refine ih (g + 1) (activeNext g active) j' _ hjlt ?_ hsp ?_
        · unfold activeNext
          rw [tiles_shift_eq]
          exact active_step hj' ha
        · simpa only [verifyLanes, t, hclosed, Bool.false_eq_true, if_false] using hc

private def rejectFast (e N g height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    verifyLanes e N [3, 2, 2, 5] g
      (Nat.land (tiles g 1) (low (Nat.mul 560 z.size)))
      (Nat.land z.red M, Nat.land z.blue M)
  else false

private theorem rejectFast_sound {N : Nat} (hN : N ≤ 279) {g height code : Nat}
    {s : Nat × Nat} (hc : rejectFast e N g height code s = true) :
    ClosedState e N s := by
  intro c hn hr hb
  unfold rejectFast at hc
  dsimp only at hc
  let z := collect (height + 1) code s
  by_cases hsize : Nat.ble z.size (Nat.shiftLeft 1 g) = true
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_true] at hc
    obtain ⟨_, j, hj, hjr, hjb⟩ := collect_cover hN (height + 1) code s hr hb
    change j < z.size at hj
    have hzg : z.size ≤ 2 ^ g := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hsize
    have hjg : j < 2 ^ g := hj.trans_le hzg
    have hM := tiles_bound g (low_lt_512 hN)
    refine verifyLanes_sound hN hn _ g _ j _ hjg ?_ ?_ hc
    · apply bit_and.mpr
      refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 560)).mpr
        (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
      exact Nat.mul_lt_mul_of_pos_left hj (by decide)
    · exact ⟨fact_and_left hjr, fact_and_left hjb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hM, land_lt_of_lt hM⟩
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_false,
      Bool.false_eq_true] at hc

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
    (hk : rejectFast e 238 g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2




set_option maxHeartbeats 8000000 in
private theorem closed0_0 : ClosedState 0 238 (0x200000000000040000400000010210004000040000000000000000000001, 0x100030494010c5049048000000000000000000000000) :=
(br 154
(k 4 7 0x46ce720e54c1135f52b4cc85947)
(k 5 10 0x1071072368993f18153c85889a8e15b236555171ce51d3113117b2aca795f21699953))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000040000400000010210004000040000000000000000000001, 0x100010494010c5049048000000000000000000000000) :=
(br 157
(k 3 3 0x2662268d931)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000040000400000010210004000040000000000000000000001, 0x100010414010c5049048000000000000000000000000) :=
(br 147
(k 5 9 0x4ac289171e625620ca391746c2c44cc838b321634858a625585246161420d53)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000040000400000010210004000040000000000000000000001, 0x100010414010c5049040000000000000000000000000) :=
(br 99
(k 5 12 0x98852cafa664ec9a899ae224eb193e60c8589a93113126a53cafb4e26a8d92751c4c555)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000040000400000010210004000040000000000000000000001, 0x10414010c5049040000000000000000000000000) :=
(br 172
(k 5 10 0x26656caf90b1c949c798392604c52be49d3321655853d472be3b45f489a4e2969d955216464c7)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000040000410100000210004000040000000000000000000001, 0x40010414110c5449040401000000000000000000000) :=
(br 116
(k 2 2 0x24c69)
(k 5 11 0x33c25858cc3204ad2e2344c08610d10af1ce5697125e26c69a5622e658709332f21d48989f25620543))

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000040000410100000210004000040000000000000000000001, 0x40010414110c5449040400000000000000000000000) :=
(br 84
(k 4 9 0x5686144c7084ac518e915a498db59440979)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000040000410000000210004000040000000000000000000001, 0x40011414110c5449040400000000000000000000000) :=
(br 84
(k 4 6 0xcf1c693833d654ac8591f)
(k 5 12 0x709650c29435ac689e658c71a4e2da42d3b13b2c6a29991272da47c9f96b28a3452b))

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000040000410000000210004000040000000000000000000001, 0x40010414110c5449040400000000000000000000000) :=
(br 152
closed0_6
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000040000440000000210004000040000000000000000000001, 0x100040110414110c5449042400000000000000000000000) :=
(br 152
(k 4 10 0x659ee31c739130b223c7089f0c715239ce9)
(k 5 12 0x24e44d792162b64ec3dcad8cf1c66bc8d96338457dc104fd7f5e4aca6a44d19))

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000040000440000000210004000040000000000000000000001, 0x100040110414110c5449040400000000000000000000000) :=
(br 97
(k 4 8 0x1e69391b384a39810e713e98933)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000040000440000000210004000040000000000000000000001, 0x40110414110c5449040400000000000000000000000) :=
(br 184
(k 4 9 0x17f25e39c6188f0b227c748e1)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000040000480100000210004000040000000000000000000001, 0x40510414110c5449042400000000000000000000000) :=
(br 99
(k 4 9 0x9319e1d28b92f2160e152d1f2ae15a938cb)
(k 5 12 0x8b8e911734c978688cb2665e497813a569c2314519271968f94321645ce3))

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000040000480100000210004000040000000000000000000001, 0x40510414110c5449040400000000000000000000000) :=
(br 97
(k 2 2 0x638e9)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000040000400100000210004002040000000000000000000001, 0x40d10414110c5449060400000000000000000000000) :=
(br 171
(k 3 6 0x19e45d1b1d215a63933)
(k 5 10 0x232bb89f18e5641d25695945c73811345ccf23e569332b23a52711f0be99e42cad1d231d67))

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000040000400100000210004002040000000000000000000001, 0x40d10414110c5449040400000000000000000000000) :=
(br 101
(k 0 0 0x0)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000040200400100000210004000040000000000000000000001, 0x40d10e14110c5449062400020000000000000000000) :=
(br 161
(k 3 5 0xa78cf21646ce1)
(k 5 13 0x31c6d8464af15238423e344930a231c8b9192164e86896b1ce69c7daca568d311727649ca790b15a47ce9))

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000040200400100000210004000040000000000000000000001, 0x40d10614110c5449062400020000000000000000000) :=
(br 151
(k 3 6 0x1c2678db21631cad)
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000040200400100000210004000040000000000000000000001, 0x40d10614110c5449042400020000000000000000000) :=
(br 101
(k 2 2 0x5792f)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000040000400100000210004000044000000000000000000001, 0x2040d10614110c5449042400020000000000000000000) :=
(br 101
(k 3 4 0xf631c408ab)
(k 5 10 0x2325f49a8e318e0f2b895e2ac12a5fca197133c3285138415e44ce318e1025c4548c746c6c4548d15ad65))

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000040000400100000210004000040000000000000000000001, 0x2040d10614110c5449042400020000000000000000000) :=
(br 86
closed0_19
(k 4 6 0x8c9730e92bc0f73a5192fa45d71))

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000040000400100000210004000040000000000000000000001, 0x40d10614110c5449042400020000000000000000000) :=
(br 177
closed0_18
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000040000400100000210004000040000000000000000000001, 0x40d10414110c5449042400020000000000000000000) :=
(br 149
(k 5 13 0x7924c558b146c748d316b32c97855a4e2363a465aca4ccaf)
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000040000400100000210004000040000000000000000000001, 0x40d10414110c5449042400000000000000000000000) :=
(br 77
(k 5 10 0xb185696324c2ea2e22e899330519b6175270b19268d8568ab25e42d2b)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000040000400100000210004000040000000000000000000001, 0x40d10414110c5449040400000000000000000000000) :=
(br 97
closed0_15
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000040000400100000210004000040000000000000000000001, 0x40510414110c5449040400000000000000000000000) :=
(br 163
closed0_13
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000040000400000100210004000040000000000000000000001, 0x100140531614110c5449040400000000000000000000000) :=
(br 159
(k 5 11 0x16d2ce2c4c18790c2314da9c2344354568751a220d63)
(k 5 10 0x3cca98cf3844d8318f323e0f315a7b91f0f24e8799631990c43cd493145e48f8c533c292708c32c535))

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000040000400000100210004000040000000000000000000001, 0x100040531614110c5449040400000000000000000000000) :=
(br 172
(k 4 8 0xf22c49f1e627e429493843ccd1)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000040000400000100210004000040000000000000000000001, 0x40531614110c5449040400000000000000000000000) :=
(br 184
(k 3 6 0x3145893e20c308d1)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000040000400000100210004000040000000000000000000001, 0x40511614110c5449040400000000000000000000000) :=
(br 157
(k 4 8 0xe327e33c5690b0f313e5646196215a68971)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000040000400000100210004000040000000000000000000001, 0x40511414110c5449040400000000000000000000000) :=
(br 149
(k 4 6 0x5b446db10e35c4b115934456513)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000040000400000000210004000040000000000000000000001, 0x141511415130c5449042400000000000000000000000) :=
(br 147
(k 4 8 0x11f18e54c738fb384b69b1)
(k 5 10 0xe12fe5b41c670a262c49d91b040a261aa13b1aa568611e68d8638d54cc52d2f38547))

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000040000400000000210004000040000000000000000000001, 0x140511415130c5449042400000000000000000000000) :=
(br 164
(k 4 7 0x1270920fb46c8f9c26c4c0973)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000040000400000000210004000040000000000000000000001, 0x40511415130c5449042400000000000000000000000) :=
(br 172
(k 4 9 0x3547497927e2c4a792b24e15f384b194b3624ad13)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000040000400000000210004000040000000000000000000001, 0x40511415110c5449042400000000000000000000000) :=
(br 133
(k 0 0 0x0)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000040000400000000210004000040000000000000000000001, 0x40511415110c5449040400000000000000000000000) :=
(br 97
(k 5 10 0x29249cac8939592c64aca48b147c49d4717929249c8397d2769990b)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000040000400000000210004000040000000000000000000001, 0x40511414110c5449040400000000000000000000000) :=
(br 140
closed0_30
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000040004000000010210004000040000000000000000000001, 0x204010414010c5049040000000000000000000000000) :=
(br 146
(k 0 0 0x0)
(k 5 10 0x4eca391b2021a646c629474c4184989815044c4808b91aa202979530689474c4c742c4c485a560c26055f))

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000040004000000010210004000040000000000000000000001, 0x4010414010c5049040000000000000000000000000) :=
(br 173
(k 3 7 0x4fc9d93120e494af90b)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000040004000000000210004100040000000000000000000001, 0x1000004011414111c5449440000000000000000000000000) :=
(br 162
(k 4 11 0xf32f650cc497131e4cc719125297d)
(k 5 10 0xc08d317242ca18604b895331a5295b2662bd3b045cb191f6043c8e76d559))

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000040004000000000210004100040000000000000000000001, 0x1000004010414111c5449440000000000000000000000000) :=
(br 152
(k 5 7 0x11b1965ec17e0c4c094a858e10a088d989664308ea3858d)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000040004000000000210004100040000000000000000000001, 0x1000004010414110c5449440000000000000000000000000) :=
(br 128
(k 2 3 0x1c229599)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000040004000000000210004100040000000000000000000001, 0x4010414110c5449440000000000000000000000000) :=
(br 188
(k 0 0 0x0)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000040104000000000210004000040000000000000000000001, 0x4010414111c5449540000000000000000000000000) :=
(br 152
(k 5 11 0x1c252c8d94f18f1b62e4708628db1c225e45c408e11d599302184f726618a44d47)
(k 5 9 0x145089b325f4309ee1322f4579074ccc088b8b195f2963425e8db3dc2cc5ea66ac8c3))

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000040104000000000210004000040000000000000000000001, 0x4010414110c5449540000000000000000000000000) :=
(br 128
(k 4 9 0x12f0c71a64bca91175142a8890c310aac91b)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000040004040100000210004000040000000000000000000001, 0x1004010614110c5449540000000000000000000000000) :=
(br 94
(k 3 5 0x638bf1844f8e9)
(k 5 10 0xb1a5e53c9f92328e2022026984bc9f314294bf085a02658c345c1521447498a39c6d8a5186b88e1))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000040004000100200210004000040000000000000000000001, 0x1004410614110c5449540100000000000000000000000) :=
(br 97
(k 4 8 0x1232765045051f27e2bc698e7)
(k 5 14 0xea4d8d323e1d28580f28087518e202a08d2a768581e42b8b34044193634ca51b62b4628e7))

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000040004000100000210024000040000000000000000000001, 0x108441061e110c5459540100000000000000000000000) :=
(br 87
(k 1 1 0xa1)
(k 5 13 0x44cb8834c5d22627e59cad96b28e58ca516724c99a2e2964fc630b8a4a44d3b092b5628c28c92a5e3ecbd))

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000040004000100000210024000040000000000000000000001, 0x1084410616110c5459540100000000000000000000000) :=
(br 143
(k 3 5 0x5094a5c4628af)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000040004000100000210024000040000000000000000000001, 0x1004410616110c5459540100000000000000000000000) :=
(br 171
(k 1 1 0x1c3)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000040004000100000210024000040000000000000000000001, 0x1004410616110c5449540100000000000000000000000) :=
(br 112
(k 3 7 0x1f65990b1a644c518ad)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000040004000100000210004000040000000000000000000001, 0x1004410616110c5449540100000000000000000000000) :=
(br 113
closed0_50
(k 5 13 0x1ee32c1d2a7848c7b58c9d93345c8994712547c4950b2ae1b614f3dca395723e47925216978ad))

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000040004000100000210004000040000000000000000000001, 0x1004410614110c5449540100000000000000000000000) :=
(br 141
closed0_46
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000040004000100000210004000040000000000000000000001, 0x1004410614110c5449540000000000000000000000000) :=
(br 92
(k 4 7 0xbf42c629591d42a48f8ad38444c1d51b1d22b53b)
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000040004000100000210004000040000000000000000000001, 0x1004010614110c5449540000000000000000000000000) :=
(br 162
closed0_45
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000040004010004000210004000040000000000000000000001, 0x108409161c110c5449540000000000000000000000000) :=
(br 113
(k 4 8 0x10b13b15e44c6d97958cac945)
(k 5 10 0xbc8b3226528e717a3cc46caf97d58c34c5e89f2f2a28d09591ab1722f4a993b53c65844ace30d0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000040004010004000210004000040000000000000000000001, 0x1084091614110c5449540000000000000000000000000) :=
(br 143
(k 2 2 0x798c3)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000040004010004000210004000040000000000000000000001, 0x1004091614110c5449540000000000000000000000000) :=
(br 171
(k 5 9 0xbd18e5153b23e53c28a5498144c28a2a4bf2e447cc3)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000040004010004000210004000040000000000000000000001, 0x1004011614110c5449540000000000000000000000000) :=
(br 159
(k 1 1 0x15f)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000040004000004000210004000040000000000000000000001, 0x1004111614110c5449540000000000000000000000000) :=
(br 80
(k 5 14 0x22e4ec308bd514a78af2264cc5c55b1521665e4978892c6ac820c5689f31c5e90e18e32c8d8a517a30d1f)
(k 5 11 0xa190724657d790a2a1638c6387f1520c74cc9d8c322e58c750ba0ea898799175f559))

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000040004000004000210004000040000000000000000000001, 0x1004011614110c5449540000000000000000000000000) :=
(br 160
closed0_58
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000040004000000000210004000040000000000000000000001, 0x1004411654110c5449540000000000000000000000000) :=
(br 172
(k 2 2 0xcc8e3)
(k 5 14 0x48ce122655ce096d23e2da2da898a346ca995d1131c29f85b4bca2653ca190b38c46cc30cf85e2cd33))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000040004000000000210004000040000000000000000000001, 0x1004011654110c5449540000000000000000000000000) :=
(br 162
(k 5 12 0xb684c8a90719528d9132da528e12fa2f642c70a6634c61953)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000040004000000000210004000040000000000000000000001, 0x1004011614110c5449540000000000000000000000000) :=
(br 146
closed0_60
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000040004000000000210004000040000000000000000000001, 0x1004010614110c5449540000000000000000000000000) :=
(br 152
closed0_54
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000040000040000000210004000440000000000000000000001, 0x44010414010c5049040000000000000000000000000) :=
(br 152
(k 5 8 0xe90cf1d29589f0e924a478858b10c71a630c65a4645d4712b1ce33c85)
(k 5 13 0x31221cf72d648c71933216284344a08e3041ac63cd0b72430c9396214ad089f))

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000040000050000000210004100040000000000000000000001, 0x44010414010c5049040400000000000000000000000) :=
(br 149
(k 4 9 0x798d520e2fc658ab1ce2ee67927)
(k 5 13 0x58c9290104289511234c249194043cd25664b898106592f236cc92751c51d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000040000050020000210004000040000000000000000000001, 0x8044010454010c5049140420000000000000000000000) :=
(br 152
(k 4 8 0xa91721d23085c8678e717e5c4615948089d)
(k 5 9 0x2964fcb190710a1813dc618b923239c404918ed26a42cbf0f732ce9))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000040000050020000210004000040000000000000000000001, 0x8044010454010c5049140400000000000000000000000) :=
(br 89
(k 4 10 0x2363cc659013dc4b8e711b2165f88d96120293933)
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000040000050020000210004000040000000000000000000001, 0x44010454010c5049140400000000000000000000000) :=
(br 179
(k 4 6 0x6792f44c5852717125e98919)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000040000050020000210004000040000000000000000000001, 0x44010414010c5049140400000000000000000000000) :=
(br 146
(k 3 6 0x32e164ac94a17433d0b)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x2000000000000400000d0000000210004000040000000000000000000001, 0x100044010634010c5049140400000000000000000000000) :=
(br 152
(k 3 4 0xcf19689917)
(k 5 10 0x33c718164611528984c8a910723d2f2662668b9670cb18e36c44c590af9c144ca79d29a90b))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x2000000000000400000d0000000210004000040000000000000000000001, 0x100044010614010c5049140400000000000000000000000) :=
(br 145
(k 1 1 0x14f)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000040800050000000310004000040000000000000000000001, 0x100044811654010c5049140400000000000000000000000) :=
(br 97
(k 3 5 0xaf90b1074cc5f8cb)
(k 5 11 0x708a52ac2acd52160e349c598bf19645c858a94bc7487093f2be42c8b8e71962a533))

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000040800050000000210004000040000000000000000000001, 0x100044811654010c5049140400000000000000000000000) :=
(br 128
closed0_73
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000040100050000000210004000040000000000000000000001, 0x108044811654010c5049140400000000000000000000000) :=
(br 89
(k 4 7 0x8ba322b23b49393509a808f3)
(k 5 9 0x27c46c74a3225e25e49d8b0afa2649c8f1d230c1124e8e115299a021351862fd0114f20e6793319658cf3))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x4000004014904c811654010c5049140420000000000000000000000) :=
(br 185
(k 5 15 0x136bc8e90e92a4214749128088f0ab8951ee52caca02594c695f11e3a4b19231794cd19)
(k 4 9 0x48c58caca0233cab8548991e6654c68e32b23a527))

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x40000040149044811654010c5049140420000000000000000000000) :=
(br 167
(k 5 10 0x9f4640cf49c8c897b424fc9a9995e50105c90b34c658bf19e48cf3)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x40000040149044811654010c5049140400000000000000000000000) :=
(br 89
(k 4 8 0x9a90b26645d190859634654f11332c404e3)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x40149044811654010c5049140400000000000000000000000) :=
(br 218
(k 5 12 0x9394f3dc9d8cf1c64cc10a528ed070af25ccafa0e3ccac8a79172b2978a995f2b29988baca3a501)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x149044811654010c5049140400000000000000000000000) :=
(br 194
(k 5 10 0x1271572be898bf5cc8581a654a0e27485a9e45c18e44c8c94a3b51b1192764ccf3)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x109044811654010c5049140400000000000000000000000) :=
(br 182
(k 5 10 0x20e38c658d54649788c9e609399d6c4e0912808112ce8e1404798cf2a448d81)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x108044811654010c5049140400000000000000000000000) :=
(br 176
closed0_75
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x100044811654010c5049140400000000000000000000000) :=
(br 179
closed0_74
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x100044811614010c5049140400000000000000000000000) :=
(br 146
(k 5 8 0x1792b22fcf70cb42c2e4858e327c6782e97927630cf3)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x100044810614010c5049140400000000000000000000000) :=
(br 152
(k 5 9 0x42c4285f8e31961966790619e254598c31d20e131c4f8e91ce14a5f8cf2a501)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x100044010614010c5049140400000000000000000000000) :=
(br 163
closed0_72
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000040000050000000210004000040000000000000000000001, 0x44010614010c5049140400000000000000000000000) :=
(br 184
(k 5 14 0x25e0a792f4045f96146cb3a6261474830889494918f30a3a624049792319e3cccb)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000040000040000000210404000040000000000000000000001, 0x44110414010c5049042410000000000000000000000) :=
(br 163
(k 3 7 0x5093e89ac24049390b)
(k 5 10 0x2cc5f9632364ac32c6a9632364ac871611d241cc097242c20e80a4e2b25e473895a3649d7f))

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000040000040000000210404000040000000000000000000001, 0x44110414010c5049042400000000000000000000000) :=
(br 88
(k 0 0 0x0)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000040000040000000210404000040000000000000000000001, 0x44110414010c5049040400000000000000000000000) :=
(br 97
(k 5 12 0xa4a4e48c202838a10f2748cb2c642c9f88992751c3d91b)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110434010e5449460400010040000000000000000) :=
(br 116
(k 4 7 0x29e9a9812c2464988698e718641c53)
(k 5 9 0x10b2c246c49cab90b2764d461a322b24bd2509b10e202598a52e22c45d))

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110434010e5449460400010000000000000000000) :=
(br 66
(k 4 9 0xcf21639c9893b28e46c97907)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110434010e5449460400000000000000000000000) :=
(br 76
(k 4 9 0x9397d3029a9251134bc3dc9f90142c73971)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110434010e5449440400000000000000000000000) :=
(br 101
(k 5 9 0x10710b69c5f97129651c464839e633c46c9290b23252cc3)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110434010e5449040400000000000000000000000) :=
(br 106
(k 5 11 0x17d25e2fcb594f362624ac94b16120219e599671d28c971)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110434010c5449040400000000000000000000000) :=
(br 125
(k 3 4 0xa3a369a925)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000040000040020000210004000040000000000000000000001, 0x44110414010c5449040400000000000000000000000) :=
(br 145
(k 5 9 0x7b98d58485865a62284294618cb20e5883dcbf20e284b094f262ad947)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x2000000000000400000c0000000210004000040000000000000000000001, 0x144110614010c5449040400000000000000000000000) :=
(br 152
(k 4 9 0x12322614a4d4709d255c658cf14f5c442d17)
(k 5 14 0x6d88144ca7857c8733632c8391b1e64bc41c8d98653d610fb29657cc78cb604be90b))

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x2000000000000400000c0000000210004000040000000000000000000001, 0x44110614010c5449040400000000000000000000000) :=
(br 172
(k 0 0 0x0)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000050000040000000210004000040000000000000000000001, 0x44910614010c5449040400000000000000000000000) :=
(br 152
(k 5 12 0x46c8593f58ca4845d013857d12f52c749650cb1f6385230bea2e48cc3)
(k 4 9 0x15f0c28b9233dc9994a30c30d0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000040000040000000210004100040000000000000000000001, 0x100044910614010c5449040400000000000000000000000) :=
(br 152
(k 1 1 0x85)
(k 5 14 0x529331260b290a404a51622ac6785657913a9991b27610236c873ccb18be8cf057c8cab2529e638d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000040000040100000210004000040000000000000000000001, 0x100044910e34010c5449160400000000000000000000000) :=
(br 66
(k 4 6 0x89afa465632022364050b)
(k 5 12 0x618a545c67afa52c749734048c92517329639cb395726a236404929133a563))

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000040000040100000210004000040000000000000000000001, 0x100044910634010c5449160400000000000000000000000) :=
(br 151
(k 4 8 0x2fe18e2944285f4c719e44c8f26a2fd01)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000040000040100000210004000040000000000000000000001, 0x100044910634010c5449140400000000000000000000000) :=
(br 101
(k 4 11 0x22e2ac7d9732964d4678c340492919)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000040000040100000210004000040000000000000000000001, 0x100044910614010c5449140400000000000000000000000) :=
(br 145
(k 3 5 0x14f17e42c6592f)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000040000040000100210004400040000000000000000000001, 0x100044913634010c5449140400000000000000000000000) :=
(br 192
(k 4 12 0x384cf18e32d0117e2e4858f32aea18b3)
(k 5 16 0x79821ce114a225011c62fc5c963216a18b31d29a917013a3cab2295011c620527))

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000040000040000100210004400040000000000000000000001, 0x100044913614010c5449140400000000000000000000000) :=
(br 145
(k 0 0 0x0)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000040000040000100210004400040000000000000000000001, 0x100044911614010c5449140400000000000000000000000) :=
(br 153
(k 4 7 0x59857cc7564b385650144c6d8e9)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000040000040000000210004400040000000000000000000001, 0x100044911615010c5449140400000000000000000000000) :=
(br 176
(k 4 9 0xfb1422ccb9a4e3cc9196307da2632d2f)
(k 5 8 0x8dac63ccc084fa6642c56461a0217340479841cc31c2a496d29e62527))

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000040000040000000210004400040000000000000000000001, 0x100044911614010c5449140400000000000000000000000) :=
(br 140
closed0_108
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000040100040400000210004000040000000000000000000001, 0x100044911654210c5449542400000000000000000000000) :=
(br 92
(k 4 9 0x8c89986327e4bc8d9273cc71963)
(k 5 12 0x8092304f9011e655ca7a324bc7d88da4e13313a4fd1925e46d5f0f348ce1))

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000040100040400000210004000040000000000000000000001, 0x100044911654010c5449542400000000000000000000000) :=
(br 137
(k 4 7 0x41c7d8e92c62c6bf91b09910e174cb)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000040100040400000210004000040000000000000000000001, 0x100044911654010c5449540400000000000000000000000) :=
(br 97
(k 4 11 0x2fc3cc80a328384cce944c598cb1f646cb1923)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000040100040000000210004000040000000000000000000001, 0x100044911654010c5449540400000000000000000000000) :=
(br 154
closed0_113
(k 5 9 0x4048b9af1592025944e8b34cc8d9630f702cc8f314658bf3cd23))

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000040100040000000210004000040000000000000000000001, 0x100044911614010c5449540400000000000000000000000) :=
(br 146
(k 3 3 0x2c6204285a1)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000040000040000000210004000050000000000000000000001, 0x101044931614010c5449562400000000000000000000000) :=
(br 82
(k 4 7 0x18d35238c8c90126a0f61748c879a1638cd3)
(k 5 8 0x67a66236405350ac9e6062384a485f89b132b285d4640e941d014d527))

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000040000040000000210004000050000000000000000000001, 0x101044911614010c5449562400000000000000000000000) :=
(br 157
(k 4 8 0x83a6a4f8f33844d438c539a641ca524613e3ccc5)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000040000040000000210004000050000000000000000000001, 0x101044911614010c5449542400000000000000000000000) :=
(br 101
(k 4 9 0xaf9a131a4cc9198125e40440535)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000040000040000000210004000050000000000000000000001, 0x101044911614010c5449540400000000000000000000000) :=
(br 97
(k 4 6 0x5648b90b4949384d51930239d01)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000040000040400000310004000040000000000000000000001, 0x10101044911654010c5449542410100000000000000000000) :=
(br 101
(k 4 8 0x3c8990cf17e31c7b88744ca490b)
(k 5 10 0x20e52c8caf256413a5242e8e941c4c9c20f34644657911353c7d9591073a4872161e63a4a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000040000040400000310004000040000000000000000000001, 0x10101044911654010c5449540410100000000000000000000) :=
(br 97
(k 4 8 0x1792b23cc4cd192ae32c4c90b)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000040000040400000210004000040000000000000000000001, 0x10101144911654011c5449540410100000000000000000000) :=
(br 208
(k 3 3 0xb687a1e627d79)
(k 5 10 0x13e4fd1925e292939ee48c1fcaf93f19e27c93ab60c33cd331790528814659937a6c565))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000040000040400000210004000040000000000000000000001, 0x10101044911654011c5449540410100000000000000000000) :=
(br 172
(k 0 0 0x0)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000040000040400000210004000040000000000000000000001, 0x10101044911654010c5449540410100000000000000000000) :=
(br 128
closed0_121
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000040000040400000210004000040000000000000000000001, 0x101044911654010c5449540410100000000000000000000) :=
(br 192
(k 5 12 0x3ca021742fc8593b2662e4678999867993f0a50a515642c248c3404cb4644cd23)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000040000040000000210004000040000000000000000000001, 0x101044917654010c5449540410100000000000000000000) :=
(br 192
(k 0 0 0x0)
(k 5 14 0xa79531b657cf749c8d8c3216798cf0838e93622487919e4f93f0618bf19ebc859ab245c30c5fb5e57d01))

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000040000040000000210004000040000000000000000000001, 0x101044915654010c5449540410100000000000000000000) :=
(br 153
(k 5 11 0x22e31e45c4ea0218653c679e60f757ca793f18e41c6797f2ca658e9)
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000040000040000000210004000040000000000000000000001, 0x101044911654010c5449540410100000000000000000000) :=
(br 154
closed0_125
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000040000040000000210004000040000000000000000000001, 0x101044911614010c5449540410100000000000000000000) :=
(br 146
(k 4 13 0x5642f2564af9ee274619332862a4a50ba79913)
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000040000040000000210004000040000000000000000000001, 0x101044911614010c5449540410000000000000000000000) :=
(br 80
(k 4 12 0x163041c679271c68089d2c6899232369a98d)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000040000040000000210004000040000000000000000000001, 0x101044911614010c5449540400000000000000000000000) :=
(br 88
closed0_119
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000040000010000000210004000440000000000000000000001, 0x44410414110c5459040000000000000000000000000) :=
(br 146
(k 5 12 0x49c4ba1648cc08cf07527d631e60e358d590e33026ac6791b2c2959a1)
(k 4 12 0x411d225d272b244c688552621a442899))

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000040000010000000210004000440000000000000000000001, 0x44410414110c5059040000000000000000000000000) :=
(br 118
(k 4 9 0x1161043aada594528850a510a54855)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000040000010000000210004000440000000000000000000001, 0x44410414010c5059040000000000000000000000000) :=
(br 136
(k 0 0 0x0)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000040000010000000210004000440000000000000000000001, 0x44410414010c5049040000000000000000000000000) :=
(br 112
(k 3 5 0x13f11e48c98869)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000040000010000010210004000040000000000000000000001, 0x44414414010c5049040400000000000000000000000) :=
(br 146
(k 5 9 0x751a234c4c98d13f23c9884acb91862fca995718e858e9)
(k 5 12 0x9594729241c7488f2020cf20226241c9f2ce464af90b25eb189990b276798b396151d5d))

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000040000010000010210004000040000000000000000000001, 0x44410414010c5049040400000000000000000000000) :=
(br 154
(k 5 10 0x1723547989914f25e4fcab96318e8583a5274cc0bc99e498d63a485a8e17e31d01)
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000040000010004000210004100040000000000000000000001, 0x44410614110c5049040400000000000000000000000) :=
(br 82
(k 3 7 0x15ecc98127e49c5f907)
(k 5 9 0x81075032b29710bacc828633d650bab189d9e6c084286d85d1020e4ad1e6be8664f31c647d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000040000010004000210004100040000000000000000000001, 0x44410414110c5049040400000000000000000000000) :=
(br 149
(k 4 6 0x18d2b228658c9faca2ce85927)
closed0_138)

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000040000010000000210004100040000000000000000000001, 0x44410414110c5049040400000000000000000000000) :=
(br 146
closed0_139
(k 4 8 0x529310408a546489b021e640497b32332a3889))

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000040000010024000210004000040000000000000000000001, 0x144410414110c5049140400000000000000000000000) :=
(br 82
(k 3 5 0x46d4f2be216a18c3)
(k 5 11 0x36239c5f96118444d991c6216598cc97d26aa182faa19671d2b29352a43163a4719435942d6a7a164ed81))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000040000010024000210004000040000000000000000000001, 0x44410414110c5049140400000000000000000000000) :=
(br 172
(k 3 6 0x2867b897ac649cb08e3)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000040200010004000210004000040000000000000000000001, 0x10100144410614130c7049140400400000000000000000000) :=
(br 152
(k 4 10 0x428ad2e40cf44d651ee2e43095232c748c3)
(k 5 11 0x7b9230a26c40cf2b4428f71d2b297d2a40c87b93a07638c5f8ab1523a461))

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000040200010004000210004000040000000000000000000001, 0x100144410614130c7049140400400000000000000000000) :=
(br 192
(k 5 9 0x27c264658ad28645ce309a9431b68991736a678898a7aca4c4bc85c8e3755990a18e95957d)
closed0_143)

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000040200010004000210004000040000000000000000000001, 0x100144410614130c5049140400400000000000000000000) :=
(br 121
(k 3 4 0xa19072e4f7)
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000040200010004000210004000040000000000000000000001, 0x100144410614110c5049140400400000000000000000000) :=
(br 133
(k 5 11 0x2fc2b44c89b22e7193b19630c32c97ace05fa9e4bc718f32be55c6393b2e543)
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000000040000010004000212004000040000000000000000000001, 0x102144410614110c5049140400400000000000000000000) :=
(br 192
(k 3 6 0x52cb595f23e5c93b)
(k 5 11 0xcf0678722165f8b353c42d3b2863088591f16116642d4f1614eca91862f64d4698b328642d99))

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000000040000010004000210004000040000000000000000000001, 0x102144410614110c5049140400400000000000000000000) :=
(br 121
closed0_147
(k 3 6 0x2a449c5c9991362a531))

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000000040000010004000210004000040000000000000000000001, 0x100144410614110c5049140400400000000000000000000) :=
(br 177
closed0_146
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000000040000010004000210004000040000000000000000000001, 0x100144410614110c5049140400000000000000000000000) :=
(br 82
(k 3 5 0x38c658d30851c64f861)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x200000000000040000010004000210004000040000000000000000000001, 0x100044410614110c5049140400000000000000000000000) :=
(br 172
(k 5 10 0x21648c739724ec6195f10b2a630c8fa4e2162fa42ce91963ccaf885a5eb18e3)
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x200000000000040000010004000210004000040000000000000000000001, 0x44410614110c5049140400000000000000000000000) :=
(br 184
(k 5 17 0x46cbe9231b627cf725e2b4a98cf216b18af91923e9f8611e613e31c8faae21647cc3)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x200000000000040000010004000210004000040000000000000000000001, 0x44410414110c5049140400000000000000000000000) :=
(br 149
closed0_142
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x200000000000040000010100000210004000040000000000000000000001, 0x444c10454110c5049160400000000000000000000000) :=
(br 81
(k 2 2 0x93957)
(k 5 12 0x719652b47491325640444c958294e953ca92b215a3a495ac21652b474874a02ab8568e920244d43))

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x200000000000040000010100000210004000040000000000000000000001, 0x444c10454110c5049140400000000000000000000000) :=
(br 101
(k 3 4 0xe912ab1901)
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x200000000000040000010100000210004000040000000000000000000001, 0x444410454110c5049140400000000000000000000000) :=
(br 163
(k 5 11 0x1632f232c31c5193a50ca58a192f14632c6d37e47cab90b)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x200000000000040000010100000210004000040000000000000000000001, 0x44410454110c5049140400000000000000000000000) :=
(br 174
(k 5 13 0x2fcbb96708d8731862e4b395a6793f07195a978cb0cb184384678615c42366793f13648d01)
closed0_156)

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200000000000040040010000000212004000040000000000000000000001, 0x10000102044c31454110c5049140400000000000000000000000) :=
(br 89
(k 4 7 0xf725e42c5f8cb1011c2a1949)
(k 5 9 0x23259459559292404404e10e110149c8b92f50c4d480880a860b95651f17e4e8938cb2863850b))

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200000000000040040010000000212004000040000000000000000000001, 0x10000100044c31454110c5049140400000000000000000000000) :=
(br 177
(k 3 5 0xa19194d497923)
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x200000000000040040010000000212004000040000000000000000000001, 0x10000100044c11454110c5049140400000000000000000000000) :=
(br 157
(k 0 0 0x0)
closed0_159)

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x10000102144c11454110c7049140400000000000000000000000) :=
(br 76
(k 3 6 0x24d1321645c8d923)
(k 5 11 0x852ca2749a99d6c4092e489b12623e32e16729250c4d892e48308d515a4d5b114942d275b489))

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x10000102044c11454110c7049140400000000000000000000000) :=
(br 172
(k 2 2 0x93943)
closed0_161)

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x10000100044c11454110c7049140400000000000000000000000) :=
(br 177
(k 5 12 0x2ce50ced2b216659cb29431d22b51913e23260423693ac25ccb290b2865dd3516748c9d92f)
closed0_162)

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x10000100044c11454110c5049140400000000000000000000000) :=
(br 121
closed0_160
closed0_163)

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x100044c11454110c5049140400000000000000000000000) :=
(br 204
(k 5 10 0x11f44cb18f333623c20e6550159c1c2799672c64bd4330a13544c8d8ed24627e48d631e64bd61)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x44c11454110c5049140400000000000000000000000) :=
(br 184
(k 2 2 0x6193b)
closed0_165)

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x200000000000040040010000000210004000040000000000000000000001, 0x44411454110c5049140400000000000000000000000) :=
(br 163
(k 5 10 0x5252772445c939612467088f99956409347c8090728660470ada1d230c9399958535)
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x200000000000040000090400800210004000040000000000000000000001, 0x444411654930c5049142400400000000000000000000) :=
(br 167
(k 2 2 0xb59a7)
(k 5 12 0x49d5f1c6604798e11272da524c29571c2664c088096d4fccf054c831c68995f15f1aa93957302638cb))

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x1000044441165c930c5049142401400000000000000000000) :=
(br 116
(k 4 7 0x11b1c20db1aa44895184658b9)
(k 5 8 0x11b20e2b4e10932e465844c8088db0a308b20b699e34c638cb1b329e58cb944d43))

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x1000044441165c930c5049142400400000000000000000000) :=
(br 84
(k 4 10 0x44c34c236a199d29e49d65113404639c22863a4b9)
closed0_169)

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x44441165c930c5049142400400000000000000000000) :=
(br 192
(k 2 2 0xa5965)
closed0_170)

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x444411654930c5049142400400000000000000000000) :=
(br 143
closed0_168
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x444411654930c5049140400400000000000000000000) :=
(br 97
(k 4 11 0x1d2898709992e654c46d572da332af90147c65963)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x444411454930c5049140400400000000000000000000) :=
(br 149
(k 2 3 0x674c0943)
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x444411454910c5049140400400000000000000000000) :=
(br 133
(k 1 1 0xf3)
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x200000000000040000090400000210004000040000000000000000000001, 0x444411454910c5049140400000000000000000000000) :=
(br 82
(k 4 10 0x1b631c808590d63a4698ab98623e6590b)
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x200000000000040000010400000210004000040400000000000000000001, 0x444c11454910c5049140400000000000000000000000) :=
(br 149
(k 4 7 0xe720e57c8f88da4e06b2bc4f8e728641d33)
(k 5 12 0x13241ca18b31c2308311d22a412c5195932c32c838e930c2267492f11948c464b328615220ccb12746d63))

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x200000000000040000010420000210004000040000000000000000000001, 0x444c11454910c5049140400400000000000000000000) :=
(br 153
(k 4 9 0x951ee41d1f1d250c49c899662266590b)
(k 5 13 0x1ee39d4f25e30c8392317246c3a4a191b5948f8565972ca2e447c594b92c22cc8095293853c74a4e3dd0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x200000000000040000010400000210004000041000000000000000000001, 0x444c11654910c5049140400400000000000000000000) :=
(br 177
(k 5 8 0x2264643a4b2a4e25e4650112742c32d2308088344c918b91c6464b3)
(k 5 9 0x15a22c8d9723851f2864641cca584189504134c918ad38501))

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x200000000000040200010400000210004000040000000000000000000001, 0x444e11654910c5049140401400000000000000000000) :=
(br 89
(k 4 7 0x11b0f72362b51330238c53d19)
(k 5 13 0x38c2027492f44c3a50b1e60b0a4e8997319e39c978f346c3cd993022e691825e80a2630ccb))

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x200000000000040200010400000210004000040000000000000000000001, 0x444c11654910c5049140401400000000000000000000) :=
(br 161
(k 3 5 0x10117253c9790b)
closed0_180)

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x200000000000040000010400000212004000040000000000000000000001, 0x2444c11656930c5049142401400000000000000000000) :=
(br 89
(k 3 4 0xbf19e20449cb9)
(k 5 10 0x5792f0e155c17221c3f8e147cb092f4fc385330cf15e354748b92660b933c3f8e147d27))

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x200000000000040000010400000212004000040000000000000000000001, 0x2444c11656910c5049142401400000000000000000000) :=
(br 133
(k 3 7 0x23e49cb92fa2ac698cb)
closed0_182)

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x200000000000040000010400000212004000040000000000000000000001, 0x2444c11654910c5049142401400000000000000000000) :=
(br 141
(k 3 6 0x354c299b1ee3851f)
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x200000000000040000010400000212004000040000000000000000000001, 0x2444c11654910c5049140401400000000000000000000) :=
(br 97
(k 4 14 0xb995355c9fab25b493a3e23e5994b23642c5f8cb)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x200000000000040000010400000210004000040000000000000000000001, 0x2444c11654910c7049140401400000000000000000000) :=
(br 76
(k 4 8 0x9d35438cb312a166698c30af3a438cad)
(k 5 11 0x14620e678d50579271a66546386121c23e939130d55642a93a33258449c870d5274c312742c89))

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x200000000000040000010400000210004000040000000000000000000001, 0x2444c11654910c5049140401400000000000000000000) :=
(br 121
closed0_185
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x200000000000040000010400000210004000040000000000000000000001, 0x444c11654910c5049140401400000000000000000000) :=
(br 177
closed0_181
closed0_187)

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x200000000000040000010400000210004000040000000000000000000001, 0x444c11654910c5049140400400000000000000000000) :=
(br 84
closed0_179
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x200000000000040000010400000210004000040000000000000000000001, 0x444c11454910c5049140400400000000000000000000) :=
(br 149
closed0_178
closed0_189)

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x200000000000040000010400000210004000040000000000000000000001, 0x444c11454910c5049140400000000000000000000000) :=
(br 82
closed0_177
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x200000000000044000010000000210004000040000000000000000000001, 0x444415454930c5049140401000000000000000000000) :=
(br 145
(k 3 4 0x30c5fa4e15e32cd3)
(k 5 11 0x89831c8d98633c438525c118457db149c33ca5a5e31e21d3f0c5a4e4acb394319e52563))

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x200000000000044000010000000210004000040000000000000000000001, 0x444415454910c5049140401000000000000000000000) :=
(br 133
(k 0 0 0x0)
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x200000000000040000010000000210004000040000000000000000000001, 0x444415454910c5049140401000000000000000000000) :=
(br 182
closed0_193
(k 4 7 0x1990c70b242c4d8c252841))

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x200000000000040000010000000210004000040000000000000000000001, 0x444415454910c5049140400000000000000000000000) :=
(br 84
(k 0 0 0x0)
closed0_194)

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x200000000000040000000004000210004000440000000000000000000001, 0x44510414010c5449440000000000000000000000000) :=
(br 176
(k 4 7 0x2ca14259468ab248c88933)
(k 5 10 0x14a4444ec3ccb1a5e44499871a562cd590d217e32c678c709b10b17e2a4c71423a4558b327d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x200000000000040000000000000210004000440000000000000000000001, 0x44510414010c5449440000000000000000000000000) :=
(br 146
closed0_196
(k 5 9 0x58c5189f284749611231d446c7493310b2468092f21442c5f8d116233d11))

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x200000000000040000000000000210004000440000000000000000000001, 0x44510414010c5449040000000000000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x200000000000040000000000000210004000440000000000000000000001, 0x44510414010c5049040000000000000000000000000) :=
(br 118
(k 0 0 0x0)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x200000000000040000000100100210004000040000000000000000000001, 0x44514414010c5049040400000000000000000000000) :=
(br 145
(k 3 4 0xb289f0cb222b199b)
(k 5 9 0x26c55b22a78b8ad614324c4087514a32d17074ae22c4b1a220859334447193e3a559))

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x200000000000040000000100100210004000040000000000000000000001, 0x44510414010c5049040400000000000000000000000) :=
(br 154
(k 5 11 0x5792b46c7181565689f5fc71a7e15a27d1f29e13f33c8f97215b4fc58d4f5842b4888e923e32cc7)
closed0_200)

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x200000000000040100000100000210004000040000000000000000000001, 0x400100044d12615010c5049040400000000000000000000000) :=
(br 177
(k 5 6 0x1730ba4d4be8a59732b229ebe9c62964fc4fcc32ee4ed5b)
(k 5 9 0x2ba4d422eada9e55ca58a5a764bc52c2269a92f2964ec5492533cad))

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x200000000000040100000100000210004000040000000000000000000001, 0x400000044d12615010c5049040400000000000000000000000) :=
(br 184
(k 5 7 0x22e48c45c919956643091115b07927c6896515a2a525)
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x200000000000040100000100000210004000040000000000000000000001, 0x400000044d10615010c5049040400000000000000000000000) :=
(br 153
(k 3 4 0x1112ba22eb8923)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x200000000000040100000100000210004000040000000000000000000001, 0x44d10615010c5049040400000000000000000000000) :=
(br 198
(k 3 6 0x44452cb191127c56927)
closed0_204)

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x200000000000040100000100000210004000040000000000000000000001, 0x44d10415010c5049040400000000000000000000000) :=
(br 149
(k 2 2 0x97927)
closed0_205)

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x200000000000040100000100000210004000040000000000000000000001, 0x44510415010c5049040400000000000000000000000) :=
(br 163
(k 4 10 0x658e314650c748f72224ac9d94f)
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x200000000000050040000100000210004000040000000000000000000001, 0x1044510415010c5049142400000000000000000000000) :=
(br 177
(k 5 8 0x27e2b27d93b12f216a591f10b14a889650e125e4ed23)
(k 5 10 0x45c498ad1b652c27c8593f1a688897a4609345cb295924618e4f92f15a708478a31d2444a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x200000000000050040000100000210004000040000000000000000000001, 0x1044510415010c5049140400000000000000000000000) :=
(br 97
(k 3 5 0x4f8e717e9f93b)
closed0_208)

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x200000000000040040000100010210004000040000000000000000000001, 0x101044510415010c5049140400000000000000000000000) :=
(br 177
(k 4 8 0x27e8090b29e2945c8cb0b929e32d5b)
(k 5 9 0x22e5ec6790b26a3a426c124a58738bf2964d9352c430ca593f14431c6590b53d01))

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x200000000000040240000100000210004000040000000000000000000001, 0x121044710c15110c5049160410000000000000000000000) :=
(br 190
(k 5 10 0x42c738cf1b64d421645db10a664d3f2ee22653d4b14b48c4fd59)
(k 5 9 0x9f89391f29e9a94908fa964fd592162ce4fd3b1352ca46d23))

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x200000000000040240000100000210004000040000000000000000000001, 0x101044710c15110c5049160410000000000000000000000) :=
(br 181
(k 3 6 0x236a5a3e4fc74913)
closed0_211)

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x200000000000040240000100000210004000040000000000000000000001, 0x101044510c15110c5049160410000000000000000000000) :=
(br 161
(k 5 16 0x1a107491b3dc808ad19e44d7d1f60e959480ab28b8db26a42cb593b)
closed0_212)

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x200000000000040240000100000210004000040000000000000000000001, 0x101044510415110c5049160410000000000000000000000) :=
(br 151
(k 3 6 0x1c2a59732fa568a5)
closed0_213)

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x200000000000040240000100000210004000040000000000000000000001, 0x101044510415110c5049140410000000000000000000000) :=
(br 101
(k 3 5 0x678c30c3404418a5)
closed0_214)

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x200000000000040040000100000210004000040000000000000000000001, 0x103044510415111c5049140410000000000000000000000) :=
(br 86
(k 5 10 0x679c23a4e48790c3292858a192523e9a85f565302bb8b917917247d2f)
(k 5 12 0x27e2943c89d1424d431c4e8db26a2943c9d22265189f9722e68f9570c513a28c8997917247d2f))

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x200000000000040040000100000210004000040000000000000000000001, 0x103044510415110c5049140410000000000000000000000) :=
(br 128
(k 5 12 0x11b1d22ac14f3a5172b2236509264d4569c21172b2498ab26c45ca59591964d4c3045cbf46d23)
closed0_216)

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x200000000000040040000100000210004000040000000000000000000001, 0x101044510415110c5049140410000000000000000000000) :=
(br 177
closed0_215
closed0_217)

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x200000000000040040000100000210004000040000000000000000000001, 0x101044510415110c5049140400000000000000000000000) :=
(br 88
(k 5 10 0x33d1b25e2c64049b1a63a4528bf091a02294cb0a5a363a4c3)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x200000000000040040000100000210004000040000000000000000000001, 0x101044510415010c5049140400000000000000000000000) :=
(br 136
closed0_210
closed0_219)

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x200000000000040040000100000210004000040000000000000000000001, 0x1044510415010c5049140400000000000000000000000) :=
(br 184
closed0_209
closed0_220)

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x17c4f10415110c5049160400200000000000000000000) :=
(br 116
(k 4 10 0x5cca5848c578a5172b197f53c9593b0ad0a646d3f)
(k 5 12 0xcf142092604638a92e4898979c230c11b2fd0b22647d7f09d4ac47c70913404ad))

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x15c4f10415110c5049160400200000000000000000000) :=
(br 173
(k 5 12 0x1c20cf2365f8e11262a47495a0f723e44c9f8e12b418c628b11062b4e958c33d2b13f4ec24d01)
closed0_222)

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x14c4f10415110c5049160400200000000000000000000) :=
(br 172
(k 2 3 0xa6c58c7)
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x1444f10415110c5049160400200000000000000000000) :=
(br 171
(k 5 9 0x1011632025689f0749231668f85487b1d2b288dab65c8a509f0f6404c3)
closed0_224)

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x1444f10415110c5049160400000000000000000000000) :=
(br 81
(k 5 8 0x91aae256a593b22612b46c97a4e47c42c8f94b25e4ed25)
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x1444d10415110c5049160400000000000000000000000) :=
(br 161
(k 5 13 0x42c8992f2e653c22646c7b94f1f6568e12e64ed632024ac31ca5)
closed0_226)

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x1444d10415010c5049160400000000000000000000000) :=
(br 136
(k 5 12 0xfb2b630c5c91312f6649d95723608092a5593b3a42e8a3)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x1444d10415010c5049140400000000000000000000000) :=
(br 101
(k 5 8 0x18725c46c568db18e578809860952ac830971064aca5)
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x200000000000040000000500000210004000040000000000000000000001, 0x1444510415010c5049140400000000000000000000000) :=
(br 163
(k 5 10 0xad96325653c7182b470ac622632c71a966392714b61c1727492f286be90b)
closed0_229)

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x200000000000040000000100000210004000040080000000000000000001, 0x1444514415010c5049140404200000000000000000000) :=
(br 66
(k 5 11 0x638e30ba44ca9186204528618a51d42a4a107193b31c79)
(k 5 12 0x172a794933205f8d22c49d1521b43c8c73a44fc9793b0bf29431c9b14b30c999570b321655d7123c7185d))

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x200000000000040000000100000210004000040080000000000000000001, 0x1444514415010c5049140404000000000000000000000) :=
(br 81
(k 3 4 0x19e2fc71957)
closed0_231)

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x200000000000040000000100000210004000040000000000000000000001, 0x1444514415010c5049140404000000000000000000000) :=
(br 79
closed0_232
(k 5 10 0xfc1dd5919646c718bf0db1563a4b90e317e32c5c8ab29455ca194b44c4fc8b88b8c72ac9b))

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x200000000000040000000100000210004000040000000000000000000001, 0x1444514415010c5049140400000000000000000000000) :=
(br 86
(k 5 9 0x13630ca492f2162d6a586791b22e44d4310b4ec2164d8a917246d23)
closed0_233)

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x200000000000040000000100000210004000040000000000000000000001, 0x1444510415010c5049140400000000000000000000000) :=
(br 154
closed0_230
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x200000000000040000000000010210004000040004000000000000000001, 0x44511414010c5449040400000000000000000000000) :=
(br 157
(k 3 5 0x9591b3cc4f927)
(k 5 7 0x628990bf20c24c808bf1a118a27e10879b5234b2a09944c799472c620e55c619474ad81))

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x200000000000040000000400010210004000040400000000000000000001, 0x44531414010c5449040400004000000000000000000) :=
(br 80
(k 4 7 0x32099404598d314e2c461)
(k 5 12 0x808fb17231d4f2161ac20c748e717e89899989216938b31a61736643095b23624e40489b1260547))

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x200000000000040000000400010210004000040000000000000000000001, 0x2044d31414010c5449040400404000000000000000000) :=
(br 149
(k 5 10 0x9392f2ee05e354658e910e40459a9e2328589394f1ce2d6798a7abe42d5b)
(k 5 9 0x1f66d8bf1d225e578579e64041848581554965466cb949c19eae95f24e0fb53d652b619e39c8399540513))

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x200000000000040000000400010210004000040000000000000000000001, 0x2044531414010c5449040400404000000000000000000) :=
(br 163
(k 4 7 0x19eb98e744c5786043f2baaf8bc9012a631d4b)
closed0_238)

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x200000000000040000000400010210004000040000000000000000000001, 0x44531414010c5449040400404000000000000000000) :=
(br 177
(k 5 12 0x1723364fc939b1314748b112b23280893a1629e29ea59192e6ad8af973296404c0a8e28e4052f)
closed0_239)

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x200000000000040000000400010210004000040000000000000000000001, 0x44531414010c5449040400004000000000000000000) :=
(br 82
closed0_237
closed0_240)

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x200000000000040000000400010210004000040000000000000000000001, 0x44511414010c5449040400004000000000000000000) :=
(br 157
(k 5 10 0x9995716642c56ca590b3cc8d96315f29e46d472562c241d27)
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x200000000000040040000000010210004000040000000000000000000001, 0x44d35c14010c5449040400004000000000000000000) :=
(br 153
(k 5 10 0x1491729391320219666c7d913564524bf96617f4955f0b3a4e85971)
(k 4 8 0x10120e3a54949c1552514a125594b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x200000000000040040000000010210004000040000000000000000000001, 0x44d15c14010c5449040400004000000000000000000) :=
(br 157
(k 3 3 0xd333c42d49)
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x200000000000040040000000010210004000040000000000000000000001, 0x44d15414010c5449040400004000000000000000000) :=
(br 151
(k 3 4 0x1254ccb1971)
closed0_244)

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x200000000000040040000000010210004000040000000000000000000001, 0x44515414010c5449040400004000000000000000000) :=
(br 163
(k 2 3 0x49c8d961)
closed0_245)

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x200000000000040000000200010210004000040000000000000000000001, 0x2644515414030c5449040400004000000000000000000) :=
(br 89
(k 2 2 0x39d2b)
(k 5 10 0x528cb1366154f2764fca48ac86b30a3ec538a10f224e2e2ac93a4f8a799b27e1271ceac93a6152b))

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x2644515414030c5449040400004000000000000000000) :=
(br 153
closed0_247
(k 5 8 0x1731e62c45289f8518e91324e8bf05c9133147d99e95971))

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x2644515414010c5449040400004000000000000000000) :=
(br 133
(k 4 10 0x2ce5c99e26c528bf2a630c9d8c7)
closed0_248)

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x644515414010c5449040400004000000000000000000) :=
(br 177
(k 4 11 0x18117241c7988b99e2c4958a52b22ca85961)
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x444515414010c5449040400004000000000000000000) :=
(br 173
(k 5 12 0x2929f893a661ce41ca48aca664fc5f9722ae48c41d3327e10e8bac242c2565c96130a56563093abe9d953)
closed0_250)

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x44515414010c5449040400004000000000000000000) :=
(br 174
closed0_246
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x44511414010c5449040400004000000000000000000) :=
(br 154
closed0_242
closed0_252)

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x200000000000040000000000010210004000040000000000000000000001, 0x44511414010c5449040400000000000000000000000) :=
(br 74
closed0_236
closed0_253)

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x200000000000040000000000000210404000040100000000000000000001, 0x1044d31414110c5049042410000010000000000000000) :=
(br 141
(k 1 1 0xad)
(k 5 12 0x5c8ad2021d232c6a9071ee1632566a90e2cc41c7b93a2b5131492f254c5c86a90e1aa4ea4e20221d23))

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d31414110c5049042411110010000000000000000) :=
(br 68
(k 4 10 0x22632c559271d2b189d1aa051354639231d24390b)
(k 5 15 0x31c6aac657844c6390622c738d317e3a45189314e4390b0939130fe5646985a4e953))

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d31414110c5049042410110010000000000000000) :=
(br 84
(k 2 2 0xa1979)
closed0_256)

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d31414110c5049042410100010000000000000000) :=
(br 76
(k 0 0 0x0)
closed0_257)

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d31414110c5049042410000010000000000000000) :=
(br 80
closed0_255
closed0_258)

set_option maxHeartbeats 8000000 in
private theorem closed0_260 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d31414110c5049042410000000000000000000000) :=
(br 64
(k 4 5 0x17344c9192b16315a524a1)
closed0_259)

set_option maxHeartbeats 8000000 in
private theorem closed0_261 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d31414110c5049042400000000000000000000000) :=
(br 88
(k 3 5 0x4c8e92a65791b)
closed0_260)

set_option maxHeartbeats 8000000 in
private theorem closed0_262 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d11414110c5049042400000000000000000000000) :=
(br 157
(k 3 5 0x508b121648c2b51b)
closed0_261)

set_option maxHeartbeats 8000000 in
private theorem closed0_263 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044d11414110c5049040400000000000000000000000) :=
(br 97
(k 5 11 0x24612ea991347c8388f9422fe44c8111f2c46652b1592c69391b)
closed0_262)

set_option maxHeartbeats 8000000 in
private theorem closed0_264 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x1044511414110c5049040400000000000000000000000) :=
(br 163
(k 4 11 0x21cd52868f9072568993b6048591b)
closed0_263)

set_option maxHeartbeats 8000000 in
private theorem closed0_265 : ClosedState 0 238 (0x200000000000040000000000000210404000040000000000000000000001, 0x44511414110c5049040400000000000000000000000) :=
(br 176
(k 5 13 0xa390733d1b0b9a8e57c8092b2c697841ccf166998f744c9184f8ad2c651c8098630e3dd59)
closed0_264)

set_option maxHeartbeats 8000000 in
private theorem closed0_266 : ClosedState 0 238 (0x200000000000040000000000000210004002040004000000000000000001, 0x44511414110c5449040410100000000000000000000) :=
(br 176
(k 4 11 0x4fc9391b41c899472665e433ccb11b2fc524b3)
(k 5 11 0x1010c093b2b4899270afa3e39c5f9e620274aa60991e6808812ac6591b))

set_option maxHeartbeats 8000000 in
private theorem closed0_267 : ClosedState 0 238 (0x200000000000040000000000000210004002040004000000000000000001, 0x44511414110c5449040400100000000000000000000) :=
(br 88
(k 3 5 0x838921744e899)
closed0_266)

set_option maxHeartbeats 8000000 in
private theorem closed0_268 : ClosedState 0 238 (0x200000000000040100000000000210004000040004000000000000000001, 0x44511434110c5449062c00100000000000000000000) :=
(br 141
(k 3 5 0x4ec7083dcc520c898ad)
(k 5 10 0x8093a21c7488088399e34cb18598e32c657a321d28987995a2263a4628e34ac33d2f))

set_option maxHeartbeats 8000000 in
private theorem closed0_269 : ClosedState 0 238 (0x200000000000040100000000000210004000040004000000000000000001, 0x44511414110c5449062c00100000000000000000000) :=
(br 145
(k 3 4 0x18a4045692b)
closed0_268)

set_option maxHeartbeats 8000000 in
private theorem closed0_270 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x1144531414310c5449062c00100010010000000000000) :=
(br 140
(k 4 8 0xc519e28c838e913a2b4e1)
(k 5 11 0x3851b0921e4a790123e0c529234c799c228e46ca4a3ebc8708b16048585e4cc87938429c9591b34d23))

set_option maxHeartbeats 8000000 in
private theorem closed0_271 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x1144531414310c5449062c00100010000000000000000) :=
(br 52
(k 4 7 0x1232360f62642e8593144e8ad)
closed0_270)

set_option maxHeartbeats 8000000 in
private theorem closed0_272 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x1044531414310c5449062c00100010000000000000000) :=
(br 172
(k 2 3 0x162a98e3)
closed0_271)

set_option maxHeartbeats 8000000 in
private theorem closed0_273 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x1044511414310c5449062c00100010000000000000000) :=
(br 157
(k 3 5 0x8384f96242c95923)
closed0_272)

set_option maxHeartbeats 8000000 in
private theorem closed0_274 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x1044511414110c5449062c00100010000000000000000) :=
(br 137
(k 4 7 0x4f89d15a0cf2aca197d1c64bd01)
closed0_273)

set_option maxHeartbeats 8000000 in
private theorem closed0_275 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x1044511414110c5449062c00100000000000000000000) :=
(br 64
(k 4 8 0x1070f307227c5689d2b2708b1)
closed0_274)

set_option maxHeartbeats 8000000 in
private theorem closed0_276 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x44511414110c5449062c00100000000000000000000) :=
(br 176
closed0_269
closed0_275)

set_option maxHeartbeats 8000000 in
private theorem closed0_277 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x44511414110c5449062400100000000000000000000) :=
(br 95
(k 4 8 0x47c9795713250c798438af1e68d8b1)
closed0_276)

set_option maxHeartbeats 8000000 in
private theorem closed0_278 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x44511414110c5449042400100000000000000000000) :=
(br 101
(k 3 4 0x3495a898f3)
closed0_277)

set_option maxHeartbeats 8000000 in
private theorem closed0_279 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x44511414110c5449040400100000000000000000000) :=
(br 97
closed0_267
closed0_278)

set_option maxHeartbeats 8000000 in
private theorem closed0_280 : ClosedState 0 238 (0x200000000000040000000000000210004000040004000000000000000001, 0x44511414110c5449040400000000000000000000000) :=
(br 80
(k 5 8 0x30d0110634c27c8092720e7184c8cb11f2567985946c0d2c08790722c4810f307a1549d)
closed0_279)

set_option maxHeartbeats 8000000 in
private theorem closed0_281 : ClosedState 0 238 (0x200000000000040000000004000210004100040000000000000000000001, 0x1044511614110c5449440400004000000000000000000) :=
(br 172
(k 4 11 0x7b1962ee58c9995f1ce4bc8f9272765f4f3)
(k 5 9 0xc5aca25e6b4b2a925f4b90b1917465271190a497229567166302a1a7616359513))

set_option maxHeartbeats 8000000 in
private theorem closed0_282 : ClosedState 0 238 (0x200000000000040000000004000210004100040000000000000000000001, 0x1044511414110c5449440400004000000000000000000) :=
(br 149
(k 4 13 0x46497842cab92f2cc509431ce49d592be5c49d91b)
closed0_281)

set_option maxHeartbeats 8000000 in
private theorem closed0_283 : ClosedState 0 238 (0x200000000000040000000004000210004100040000000000000000000001, 0x44511414110c5449440400004000000000000000000) :=
(br 176
(k 3 7 0xdb57c4d8d32e42e959)
closed0_282)

set_option maxHeartbeats 8000000 in
private theorem closed0_284 : ClosedState 0 238 (0x200000000000040000000000000210004100040000000000000000000001, 0x44511414110c5449440400004000000000000000000) :=
(br 146
closed0_283
(k 4 13 0xc08a522647c5c88336258c1093f196ac8ad))

set_option maxHeartbeats 8000000 in
private theorem closed0_285 : ClosedState 0 238 (0x200000000000040000000000000210004100040000000000000000000001, 0x44511414110c5449040400004000000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_284)

set_option maxHeartbeats 8000000 in
private theorem closed0_286 : ClosedState 0 238 (0x200000000000040000000004000210004000040000040000000000000001, 0x44511414110c5449540400004000000000000000000) :=
(br 176
(k 5 10 0x4fc979331322b40765c89f18a4085117d184123276b28b32045085657d2caad9334ac1a45d)
(k 4 12 0xb95649d97d23627cc68ad09d97d56571292644a1))

set_option maxHeartbeats 8000000 in
private theorem closed0_287 : ClosedState 0 238 (0x200000000000040000000000000210004000040000040000000000000001, 0x44511414110c5449540400004000000000000000000) :=
(br 146
closed0_286
(k 4 6 0x13327e249c22e44042053327e3a559))

set_option maxHeartbeats 8000000 in
private theorem closed0_288 : ClosedState 0 238 (0x200000000000040000000000000210004000040000040000000000000001, 0x44511414110c5449140400004000000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_287)

set_option maxHeartbeats 8000000 in
private theorem closed0_289 : ClosedState 0 238 (0x200000000000040110000000000210004000040000000000000000000001, 0x44511414110c5449140400004040000000000000000) :=
(br 146
(k 5 8 0x4ccb918645cf30b318a30d2b2c62761869192b13344ca1)
(k 5 9 0x53c899012ae48c3cca492b49c48d630fb1013a4659432663cd3f0a4913404718f71e64ad2f))

set_option maxHeartbeats 8000000 in
private theorem closed0_290 : ClosedState 0 238 (0x200000000000040410000000000210004000040000000000000000000001, 0x1044db3614110c5449140400004040000000000000000) :=
(br 161
(k 5 9 0x7b8e938489a3242c2e52522e12554c6a9492fa40527)
(k 5 9 0x54cc31728f8e71ee14f464c39731d2708296a7a0258d130f31ce3ec9188116249527))

set_option maxHeartbeats 8000000 in
private theorem closed0_291 : ClosedState 0 238 (0x200000000000040410000000000210004000040000000000000000000001, 0x1044db1614110c5449140400004040000000000000000) :=
(br 153
(k 3 5 0x14b162494be949)
closed0_290)

set_option maxHeartbeats 8000000 in
private theorem closed0_292 : ClosedState 0 238 (0x200000000000040410000000000210004000040000000000000000000001, 0x1044db1414110c5449140400004040000000000000000) :=
(br 149
(k 4 6 0x15633ca18f31aa0b160525)
closed0_291)

set_option maxHeartbeats 8000000 in
private theorem closed0_293 : ClosedState 0 238 (0x200000000000040410000000000210004000040000000000000000000001, 0x10445b1414110c5449140400004040000000000000000) :=
(br 163
(k 0 0 0x0)
closed0_292)

set_option maxHeartbeats 8000000 in
private theorem closed0_294 : ClosedState 0 238 (0x200000000000040410000000000210004000040000000000000000000001, 0x1044591414110c5449140400004040000000000000000) :=
(br 157
(k 3 5 0x18729651c79923)
closed0_293)

set_option maxHeartbeats 8000000 in
private theorem closed0_295 : ClosedState 0 238 (0x200000000000040410000000000210004000040000000000000000000001, 0x1044511414110c5449140400004040000000000000000) :=
(br 159
(k 4 6 0x2fe48c404bfa9e56ca194b)
closed0_294)

set_option maxHeartbeats 8000000 in
private theorem closed0_296 : ClosedState 0 238 (0x200000000000040010000000000212004000040000010000000000000001, 0x400007044d11614110c5449540400004040000000000000000) :=
(br 190
(k 2 2 0x618b9)
(k 5 16 0x52c47c1a9723845089d16212f1c28f81869ab0245ca49431724ec938b124a8c8e7296a9860461a4a45d99))

set_option maxHeartbeats 8000000 in
private theorem closed0_297 : ClosedState 0 238 (0x200000000000040010000000000212004000040000010000000000000001, 0x400007044d11614110c5449140400004040000000000000000) :=
(br 106
(k 3 5 0x3844e90b4d51f)
closed0_296)

set_option maxHeartbeats 8000000 in
private theorem closed0_298 : ClosedState 0 238 (0x200000000000040010000000000210004000040000010000000000000001, 0x400007044d11614110c5449140400004040000000000000000) :=
(br 121
closed0_297
(k 5 10 0x47cd50ba28493a6a2160fe5189d0ba1ec50a4a24a978618a125e628b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_299 : ClosedState 0 238 (0x200000000000040010000000000210004000040000010000000000000001, 0x400005044d11614110c5449140400004040000000000000000) :=
(br 177
(k 4 7 0x23e1814948c8f617423247c85a6a6a8cb)
closed0_298)

set_option maxHeartbeats 8000000 in
private theorem closed0_300 : ClosedState 0 238 (0x200000000000040010000000000210004000040000010000000000000001, 0x5044d11614110c5449140400004040000000000000000) :=
(br 198
(k 0 0 0x0)
closed0_299)

set_option maxHeartbeats 8000000 in
private theorem closed0_301 : ClosedState 0 238 (0x200000000000040010000000000210004000040000010000000000000001, 0x5044d11414110c5449140400004040000000000000000) :=
(br 149
(k 5 15 0x30205c9ee2fc5189d1622949d8c31cec0a4a174b68d5)
closed0_300)

set_option maxHeartbeats 8000000 in
private theorem closed0_302 : ClosedState 0 238 (0x200000000000040010000000000210004000040000010000000000000001, 0x5044511414110c5449140400004040000000000000000) :=
(br 163
(k 0 0 0x0)
closed0_301)

set_option maxHeartbeats 8000000 in
private theorem closed0_303 : ClosedState 0 238 (0x200000000000040010000004000210004000040000000000000000000001, 0x5044511414110c5449140400004050000000000000000) :=
(br 80
(k 5 9 0x1d22e45988b95314f47c449e62862e48f95318e17465ac61232752b)
(k 4 10 0x9384cca597d54cc098b3cc32d6318618649d2b))

set_option maxHeartbeats 8000000 in
private theorem closed0_304 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044793ed4330c5449160410004050000000000000000) :=
(br 143
(k 5 14 0x3842e8438cf16653c4f8f315636c5c9aa2027488094f5742f25fc5092354cae95f2e6665631232be5ccaf)
(k 3 5 0x3dce923235523))

set_option maxHeartbeats 8000000 in
private theorem closed0_305 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044713ed4330c5449160410004050000000000000000) :=
(br 159
(k 4 7 0x808e314258c798748f347c4655b)
closed0_304)

set_option maxHeartbeats 8000000 in
private theorem closed0_306 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044711ed4330c5449160410004050000000000000000) :=
(br 153
(k 4 7 0x638f71d24fc718e70a719e39cf3)
closed0_305)

set_option maxHeartbeats 8000000 in
private theorem closed0_307 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044711ed4310c5449160410004050000000000000000) :=
(br 133
(k 1 1 0x157)
closed0_306)

set_option maxHeartbeats 8000000 in
private theorem closed0_308 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044711ed4310c5449160400004050000000000000000) :=
(br 88
(k 3 4 0x894048c89f)
closed0_307)

set_option maxHeartbeats 8000000 in
private theorem closed0_309 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044511ed4310c5449160400004050000000000000000) :=
(br 161
(k 4 10 0xf30c70d52cc678e347c738a33848593b)
closed0_308)

set_option maxHeartbeats 8000000 in
private theorem closed0_310 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044511ed4310c5449140400004050000000000000000) :=
(br 101
(k 3 6 0x24647c74a02202618e3)
closed0_309)

set_option maxHeartbeats 8000000 in
private theorem closed0_311 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x50445116d4310c5449140400004050000000000000000) :=
(br 151
(k 4 6 0x14f4043ccbf9632ba8f90b)
closed0_310)

set_option maxHeartbeats 8000000 in
private theorem closed0_312 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044511654310c5449140400004050000000000000000) :=
(br 147
(k 4 6 0x8f8bf354718b118721658d53)
closed0_311)

set_option maxHeartbeats 8000000 in
private theorem closed0_313 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044511654110c5449140400004050000000000000000) :=
(br 137
(k 5 9 0xf715349c40458d1f2327488fa861ce57c61a664bc50c750ab1d230ccb)
closed0_312)

set_option maxHeartbeats 8000000 in
private theorem closed0_314 : ClosedState 0 238 (0x200000000000040010000400000210004000040000000000000000000001, 0x5044511454110c5449140400004050000000000000000) :=
(br 149
(k 4 8 0x518e311f25e55c7b913354938b9)
closed0_313)

set_option maxHeartbeats 8000000 in
private theorem closed0_315 : ClosedState 0 238 (0x200000000000040010000000000210004000040000000000000000000001, 0x5044511454110c5449140400004050000000000000000) :=
(br 154
closed0_314
(k 4 8 0x27e938cb2e26041721a8e94cc9184045ca664fc75))

set_option maxHeartbeats 8000000 in
private theorem closed0_316 : ClosedState 0 238 (0x200000000000040010000000000210004000040000000000000000000001, 0x5044511414110c5449140400004050000000000000000) :=
(br 146
closed0_303
closed0_315)

set_option maxHeartbeats 8000000 in
private theorem closed0_317 : ClosedState 0 238 (0x200000000000040010000000000210004000040000000000000000000001, 0x5044511414110c5449140400004040000000000000000) :=
(br 64
closed0_302
closed0_316)

set_option maxHeartbeats 8000000 in
private theorem closed0_318 : ClosedState 0 238 (0x200000000000040100020400000210004000040000000000000000000001, 0x144511414110c5449140400004040000000000000000) :=
(br 151
(k 4 8 0x28e57c999071b62fcb18c7)
(k 5 15 0x226604af8cb33627cbb9632762e49991b0f701c22e4cf44c9dabe8d96351c2e45f93b2c67992b))

set_option maxHeartbeats 8000000 in
private theorem closed0_319 : ClosedState 0 238 (0x200000000000040100020000000210004000040000000000000000000001, 0x144511414110c5449140400004040000000000000000) :=
(br 154
closed0_318
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed0_320 : ClosedState 0 238 (0x200000000000040500000000000210004000040000000000000000000001, 0x144711454110c5449140400004040000000000000000) :=
(br 137
(k 4 6 0x4087488127c4fd010750fb3844090151c62d2b)
(k 5 9 0x14927e09d4cc9193f53c2fc41d1b1aa48c80a4e0bc8e941d1924e3ec918938814ad3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_321 : ClosedState 0 238 (0x200000000000040500000000000210004000040000000000000000000001, 0x144711414110c5449140400004040000000000000000) :=
(br 146
(k 5 9 0x19e5c8af1565cc3588f0c51f617491a5622649cbc8c508731a48c9d9792e481)
closed0_320)

set_option maxHeartbeats 8000000 in
private theorem closed0_322 : ClosedState 0 238 (0x200000000000040100000004000210004000040000000000000000000001, 0x4344713414110c5449140400004040000000000000000) :=
(br 113
(k 4 8 0x17d2a45f97245c33c8b98d1842092b)
(k 5 12 0x13f29246d352ae52c9589b25e29e5c92314b09590758cd097221d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_323 : ClosedState 0 238 (0x200000000000040100000004000210004000040000000000000000000001, 0x4344711414110c5449140400004040000000000000000) :=
(br 153
(k 4 7 0x2269a97d1360cf285850308a94ec89af22464bcb3)
closed0_322)

set_option maxHeartbeats 8000000 in
private theorem closed0_324 : ClosedState 0 238 (0x200000000000040100000004000210004000040000000000000000000001, 0x4144711414110c5449140400004040000000000000000) :=
(br 173
(k 5 9 0x24620452c7b93f2e4c091709f9534d48ba26246107246af91918a5c87bb029d85d)
closed0_323)

set_option maxHeartbeats 8000000 in
private theorem closed0_325 : ClosedState 0 238 (0x200000000000040100080400020210004000040000000000000000000001, 0x4144711454110c5449140400004040000000000000000) :=
(br 177
(k 4 6 0x1f632c748af29e2e65e5d5)
(k 5 9 0x2024cc9383c8e120260499afa0cf36c7dabe0d513a41d332562da49c99a5e12733d870e13a573))

set_option maxHeartbeats 8000000 in
private theorem closed0_326 : ClosedState 0 238 (0x200000000000040100000400020210004000040000000000000000000001, 0x4344f11454110c5449140400004040000000000000000) :=
(br 149
(k 0 0 0x0)
(k 5 11 0x202978e92be0e949d072363ec3a43dc808e1172bca7e1c6a78af8af863a5e41c658e9202a7a662be38d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_327 : ClosedState 0 238 (0x200000000000040100000400020210004000040000000000000000000001, 0x4144f11454110c5449140400004040000000000000000) :=
(br 173
(k 4 8 0x1ee4e849d4f27e4f84fc67a4e2cc99a0227695963)
closed0_326)

set_option maxHeartbeats 8000000 in
private theorem closed0_328 : ClosedState 0 238 (0x200000000000040100000400020210004000040000000000000000000001, 0x4144711454110c5449140400004040000000000000000) :=
(br 163
closed0_325
closed0_327)

set_option maxHeartbeats 8000000 in
private theorem closed0_329 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x6144f31656310c5449142400004040000000000000000) :=
(br 151
(k 4 7 0x9f89f98a1b6354a11f620253cae8ad1723ed23)
(k 5 7 0x3845c8b30db19666d3f13f29e9181e54f2a61e69f8598fb27e266798b948d27))

set_option maxHeartbeats 8000000 in
private theorem closed0_330 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x6144f31654310c5449142400004040000000000000000) :=
(br 141
(k 2 3 0x464838e3)
closed0_329)

set_option maxHeartbeats 8000000 in
private theorem closed0_331 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x4144f31654310c5449142400004040000000000000000) :=
(br 177
(k 4 8 0x808f748c5c8e314946c6792f)
closed0_330)

set_option maxHeartbeats 8000000 in
private theorem closed0_332 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x4144731654310c5449142400004040000000000000000) :=
(br 163
(k 3 4 0x7d8a49c22bd1b)
closed0_331)

set_option maxHeartbeats 8000000 in
private theorem closed0_333 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x4144731454310c5449142400004040000000000000000) :=
(br 149
(k 3 6 0xa39d929e604b1923)
closed0_332)

set_option maxHeartbeats 8000000 in
private theorem closed0_334 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x4144711454310c5449142400004040000000000000000) :=
(br 157
(k 4 9 0x5e51916646c266838b329246cf32c651c51d2b)
closed0_333)

set_option maxHeartbeats 8000000 in
private theorem closed0_335 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x4144711454310c5449140400004040000000000000000) :=
(br 97
(k 4 8 0x49c41cb19530cf4fd5b0cb1664ad3323619e49d47)
closed0_334)

set_option maxHeartbeats 8000000 in
private theorem closed0_336 : ClosedState 0 238 (0x200000000000040100000400000210004000040000000000000000000001, 0x4144711454110c5449140400004040000000000000000) :=
(br 137
closed0_328
closed0_335)

set_option maxHeartbeats 8000000 in
private theorem closed0_337 : ClosedState 0 238 (0x200000000000040100000000000210004000040000000000000000000001, 0x4144711454110c5449140400004040000000000000000) :=
(br 154
closed0_336
(k 1 1 0x13f))

set_option maxHeartbeats 8000000 in
private theorem closed0_338 : ClosedState 0 238 (0x200000000000040100000000000210004000040000000000000000000001, 0x4144711414110c5449140400004040000000000000000) :=
(br 146
closed0_324
closed0_337)

set_option maxHeartbeats 8000000 in
private theorem closed0_339 : ClosedState 0 238 (0x200000000000040100000000000210004000040000000000000000000001, 0x144711414110c5449140400004040000000000000000) :=
(br 178
closed0_321
closed0_338)

set_option maxHeartbeats 8000000 in
private theorem closed0_340 : ClosedState 0 238 (0x200000000000040000000004000210004000040000010000000000000001, 0x4001144511614110c5449140410104040000000000000000) :=
(br 97
(k 3 6 0x8991721631c9993b)
(k 5 12 0x1632be4ec79842c9a9132e48b8b190b18a36c678ad1e644d3b0cf27e4ec8746453d49))

set_option maxHeartbeats 8000000 in
private theorem closed0_341 : ClosedState 0 238 (0x200000000000040000000004000210004000040000010000000000000001, 0x4001144511414110c5449140410104040000000000000000) :=
(br 149
(k 2 2 0x4fc30d49)
closed0_340)

set_option maxHeartbeats 8000000 in
private theorem closed0_342 : ClosedState 0 238 (0x200000000000040000000004000210004000040000010000000000000001, 0x1144511414110c5449140410104040000000000000000) :=
(br 190
(k 0 0 0x0)
closed0_341)

set_option maxHeartbeats 8000000 in
private theorem closed0_343 : ClosedState 0 238 (0x200000000000040000000004000210004000040000010000000000000001, 0x1144511414110c5449140410004040000000000000000) :=
(br 80
(k 4 7 0xc09a124e30244cb1a6a2b4a4917)
closed0_342)

set_option maxHeartbeats 8000000 in
private theorem closed0_344 : ClosedState 0 238 (0x200000000000040000000400000210014000040000010000000000000001, 0x1144d11454110c5449144410104040000000000000000) :=
(br 177
(k 4 7 0xf71192362b51325e11f354568cf2364bd43)
(k 5 11 0x47c41c8f8a71728c92729223e07baf2274cf14e47d19292568610d314e39cf3))

set_option maxHeartbeats 8000000 in
private theorem closed0_345 : ClosedState 0 238 (0x200000000000040000000400000210014000040000010000000000000001, 0x1144d11454110c5449140410104040000000000000000) :=
(br 98
(k 3 4 0x8f9e6236a192f)
closed0_344)

set_option maxHeartbeats 8000000 in
private theorem closed0_346 : ClosedState 0 238 (0x200000000000040000000400000210004000040000010000000000000001, 0x1144d11454110c5459140410104040000000000000000) :=
(br 149
(k 2 3 0x30c9d913)
(k 5 9 0x11f2fc628e320e18a48d3b06aafe89832d1f2264ec42d2330c47c20e5f8c70f632c518f7464a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_347 : ClosedState 0 238 (0x200000000000040000000400000210004000040000010000000000000001, 0x1144d11454110c5449140410104040000000000000000) :=
(br 112
closed0_345
closed0_346)

set_option maxHeartbeats 8000000 in
private theorem closed0_348 : ClosedState 0 238 (0x200000000000040000000400000210004000040000010000000000000001, 0x1144d11454110c5449140410004040000000000000000) :=
(br 80
(k 5 11 0x1132c63cc384898ad19630cb993f47c939230b91c247d49)
closed0_347)

set_option maxHeartbeats 8000000 in
private theorem closed0_349 : ClosedState 0 238 (0x200000000000040000000400000210004000040000010000000000000001, 0x1144511454110c5449140410004040000000000000000) :=
(br 163
(k 5 14 0x14a49c2b6236af97318a2361d4628c22a51324e709c115f296c085cd1325e8f90b0c0afa5cd49)
closed0_348)

set_option maxHeartbeats 8000000 in
private theorem closed0_350 : ClosedState 0 238 (0x200000000000040000000000000210004000040000010000000000000001, 0x1144511454110c5449140410004040000000000000000) :=
(br 154
closed0_349
(k 2 2 0x3cce1))

set_option maxHeartbeats 8000000 in
private theorem closed0_351 : ClosedState 0 238 (0x200000000000040000000000000210004000040000010000000000000001, 0x1144511414110c5449140410004040000000000000000) :=
(br 146
closed0_343
closed0_350)

set_option maxHeartbeats 8000000 in
private theorem closed0_352 : ClosedState 0 238 (0x200000000000040000000000000210004000040000010000000000000001, 0x1144511414110c5449140400004040000000000000000) :=
(br 88
(k 5 7 0x1e64ac4949a8a949c3cca3879aa660471a7611e32d65)
closed0_351)

set_option maxHeartbeats 8000000 in
private theorem closed0_353 : ClosedState 0 238 (0x200000000000040000000400100210014000040000000000000000000001, 0x1031cc5b1454110c5449140410004050000000000000000) :=
(br 161
(k 4 7 0x3cc67a6657447c7babe2bea991b)
(k 5 12 0x46c9186a9772b6998628d318e1644f8d51d22b45c8315072363a44c8ad3dd4b031a6646d49))

set_option maxHeartbeats 8000000 in
private theorem closed0_354 : ClosedState 0 238 (0x200000000000040000000400100210014000040000000000000000000001, 0x1031cc591454110c5449140410004050000000000000000) :=
(br 157
(k 3 5 0x9f2be2b46791b)
closed0_353)

set_option maxHeartbeats 8000000 in
private theorem closed0_355 : ClosedState 0 238 (0x200000000000040000000400100210014000040000000000000000000001, 0x1031c4591454110c5449140410004050000000000000000) :=
(br 167
(k 5 10 0x798568a718a31d7910e27433c5ad8b1ee1ee6cd5350c5991f)
closed0_354)

set_option maxHeartbeats 8000000 in
private theorem closed0_356 : ClosedState 0 238 (0x200000000000040000000400100210014000040000000000000000000001, 0x103144591454110c5449140410004050000000000000000) :=
(br 171
(k 4 7 0x11b3145dcbf94f1e6a188d8ad47c1e4e9)
closed0_355)

set_option maxHeartbeats 8000000 in
private theorem closed0_357 : ClosedState 0 238 (0x200000000000040000000400100210014000040000000000000000000001, 0x101144591454110c5449140410004050000000000000000) :=
(br 177
(k 4 6 0x27c7931c314638e91322b4f7)
closed0_356)

set_option maxHeartbeats 8000000 in
private theorem closed0_358 : ClosedState 0 238 (0x200000000000040000000400100210014000040000000000000000000001, 0x101144511454110c5449140410004050000000000000000) :=
(br 159
(k 4 7 0xd50d519e2e47b95a1aa80963)
closed0_357)

set_option maxHeartbeats 8000000 in
private theorem closed0_359 : ClosedState 0 238 (0x200000000000040000000400100210004000040000000000000000000001, 0x101144511454110c5449140410004050000000000000000) :=
(br 112
closed0_358
(k 5 10 0x2be2751323e65447d6313f18615330cde99547c2a667a8644832d131864c88f830af22cca194a1462b4a9))

set_option maxHeartbeats 8000000 in
private theorem closed0_360 : ClosedState 0 238 (0x200000000000040000000400100210004000040000000000000000000001, 0x101144511454110c5449140400004050000000000000000) :=
(br 88
(k 4 8 0x2c63a4a78ab0e920e404518cb1323289d)
closed0_359)

set_option maxHeartbeats 8000000 in
private theorem closed0_361 : ClosedState 0 238 (0x200000000000040000000000100210004000040000000000000000000001, 0x101144511454110c5449140400004050000000000000000) :=
(br 154
closed0_360
(k 3 5 0x48c46cad384618b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_362 : ClosedState 0 238 (0x200000000000040000000000100210004000040000000000000000000001, 0x1144511454110c5449140400004050000000000000000) :=
(br 184
(k 0 0 0x0)
closed0_361)

set_option maxHeartbeats 8000000 in
private theorem closed0_363 : ClosedState 0 238 (0x200000000000040000000000100210004000040000000000000000000001, 0x1144511414110c5449140400004050000000000000000) :=
(br 146
(k 3 5 0x4f8f62fc658c3)
closed0_362)

set_option maxHeartbeats 8000000 in
private theorem closed0_364 : ClosedState 0 238 (0x200000000000040000000400000210004000050000000000000000000001, 0x1144511615110c5449140400004050000000000000000) :=
(br 163
(k 4 9 0xcc8c32022747089908f9c21e5493020cb5e4e9)
(k 5 10 0x23e48ca987485588348ce127620e4cc858cb30c5e42e8a52c6264928e949c28c8089927432d1b))

set_option maxHeartbeats 8000000 in
private theorem closed0_365 : ClosedState 0 238 (0x200000000000040000000400000210004000050000000000000000000001, 0x1144511415110c5449140400004050000000000000000) :=
(br 149
(k 4 7 0x1862fa46c71a922749d8a5)
closed0_364)

set_option maxHeartbeats 8000000 in
private theorem closed0_366 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x10001146593c75130c5449140410004050000000000000000) :=
(br 163
(k 5 10 0xb91c28d8f313e53c8085c8678db1167090147c1844494a11357d07)
(k 5 7 0x3dd6319e2b449c719434042267b90707085a27c5ca4e0cf13e2e56347ca1))

set_option maxHeartbeats 8000000 in
private theorem closed0_367 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x10001146513c75130c5449140410004050000000000000000) :=
(br 159
(k 5 13 0x1130cf3225cca790117e32d1f2760fb2264055b28ecf8b6b6257c384a5)
closed0_366)

set_option maxHeartbeats 8000000 in
private theorem closed0_368 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x10001144513c75130c5449140410004050000000000000000) :=
(br 165
(k 3 6 0x3dc5693f3849d8f3)
closed0_367)

set_option maxHeartbeats 8000000 in
private theorem closed0_369 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x1144513c75130c5449140410004050000000000000000) :=
(br 192
(k 3 4 0x65abe3ec5cd3f)
closed0_368)

set_option maxHeartbeats 8000000 in
private theorem closed0_370 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x1144511c75130c5449140410004050000000000000000) :=
(br 153
(k 4 8 0xd538441d3f18e2cc57cb98b947c79927)
closed0_369)

set_option maxHeartbeats 8000000 in
private theorem closed0_371 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x1144511475130c5449140410004050000000000000000) :=
(br 151
(k 4 10 0x1c631c93a024cd131ee2b48d8b19132024cd1f)
closed0_370)

set_option maxHeartbeats 8000000 in
private theorem closed0_372 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x1144511475110c5449140410004050000000000000000) :=
(br 133
(k 0 0 0x0)
closed0_371)

set_option maxHeartbeats 8000000 in
private theorem closed0_373 : ClosedState 0 238 (0x200000000000140000000400000210004000041000000000000000000001, 0x1144511455110c5449140410004050000000000000000) :=
(br 145
(k 4 6 0x18e1015cc8d8ad38413ead856a3e46ca1)
closed0_372)

set_option maxHeartbeats 8000000 in
private theorem closed0_374 : ClosedState 0 238 (0x200000000000040000000400000210004000041000000000000000000001, 0x1144511455110c5449140410004050000000000000000) :=
(br 188
closed0_373
(k 3 5 0x998cb20e18e708a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_375 : ClosedState 0 238 (0x200000000000040000000402000210004000040100000000000000000001, 0x1144511655110c5449140411004050000000000000000) :=
(br 143
(k 3 6 0x1c2618f31b618e658c5)
(k 5 11 0xa98e12c61493845794b14a60465a9e8088086314e32c62ab618e30c658a49e64ed33))

set_option maxHeartbeats 8000000 in
private theorem closed0_376 : ClosedState 0 238 (0x200000000000040000000402000210004000040100000000000000000001, 0x1144511455110c5449140411004050000000000000000) :=
(br 149
(k 2 2 0x35501)
closed0_375)

set_option maxHeartbeats 8000000 in
private theorem closed0_377 : ClosedState 0 238 (0x200000000000140000000400800210004000040100000000000000000001, 0x11455114f5110c5449140411004050000000000000000) :=
(br 177
(k 4 8 0xe131c658b98e319e32d1325e60432cf7)
(k 5 9 0x3dc638cf44c568f30568f33851b04054f286af9734cc61ccd95b1015cd3f))

set_option maxHeartbeats 8000000 in
private theorem closed0_378 : ClosedState 0 238 (0x200000000000140000000400800210004000040100000000000000000001, 0x1145511475110c5449140411004050000000000000000) :=
(br 147
(k 3 5 0xb414ac28f309d40461)
closed0_377)

set_option maxHeartbeats 8000000 in
private theorem closed0_379 : ClosedState 0 238 (0x200000000000040000000400800210004000040100000000000000000001, 0x1145511475110c5449140411004050000000000000000) :=
(br 188
closed0_378
(k 4 7 0x126126438b313a3dc518a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_380 : ClosedState 0 238 (0x200000000000040000000400800210004000040100000000000000000001, 0x1144511475110c5449140411004050000000000000000) :=
(br 164
(k 2 3 0x58c938e1)
closed0_379)

set_option maxHeartbeats 8000000 in
private theorem closed0_381 : ClosedState 0 238 (0x200000000000040000000400000210004000040100000000000000000001, 0x1000114551347d110c5449140411004050000000000000000) :=
(br 147
(k 3 5 0xb466c0b5011e63089d)
(k 5 11 0x58c638cc9a713aa38e30c314a2e40e944c6aa8e30c528c215b2741d47b8c50ad05e18907664e13223cd1b))

set_option maxHeartbeats 8000000 in
private theorem closed0_382 : ClosedState 0 238 (0x200000000000040000000400000210004000040100000000000000000001, 0x1000114551147d110c5449140411004050000000000000000) :=
(br 153
(k 4 8 0x6a8b90644e9a144cc8831)
closed0_381)

set_option maxHeartbeats 8000000 in
private theorem closed0_383 : ClosedState 0 238 (0x200000000000040000000400000210004000040100000000000000000001, 0x1000114451147d110c5449140411004050000000000000000) :=
(br 164
(k 2 3 0x2363c861)
closed0_382)

set_option maxHeartbeats 8000000 in
private theorem closed0_384 : ClosedState 0 238 (0x200000000000040000000400000210004000040100000000000000000001, 0x114451147d110c5449140411004050000000000000000) :=
(br 192
(k 4 6 0x4ac3d93a09e2cc4eaf299963)
closed0_383)

set_option maxHeartbeats 8000000 in
private theorem closed0_385 : ClosedState 0 238 (0x200000000000040000000400000210004000040100000000000000000001, 0x1144511475110c5449140411004050000000000000000) :=
(br 143
closed0_380
closed0_384)

set_option maxHeartbeats 8000000 in
private theorem closed0_386 : ClosedState 0 238 (0x200000000000040000000400000210004000040100000000000000000001, 0x1144511455110c5449140411004050000000000000000) :=
(br 145
closed0_376
closed0_385)

set_option maxHeartbeats 8000000 in
private theorem closed0_387 : ClosedState 0 238 (0x200000000000040000000400800210014000040000000000000000000001, 0x1145511c75110c5449140411504051000000000000000) :=
(br 188
(k 5 8 0x24e46cb58748db1e6a78b98db1e661d430751b62741262bc8314e3098151c0ea3cc9915a29d3f)
(k 2 3 0x50c7b8f3))

set_option maxHeartbeats 8000000 in
private theorem closed0_388 : ClosedState 0 238 (0x200000000000040000000400800210014000040000000000000000000001, 0x1144511c75110c5449140411504051000000000000000) :=
(br 164
(k 0 0 0x0)
closed0_387)

set_option maxHeartbeats 8000000 in
private theorem closed0_389 : ClosedState 0 238 (0x200000000000040000000400000210014000040000000000000000000001, 0x1144511c7d110c5449140411504051000000000000000) :=
(br 192
(k 4 6 0x14351c30c7396b2be808ad)
(k 5 10 0x748ad1e613f44c79a360691721644f9070ea89a6620e15a33c9fa36a186bc2bc838e919e308f346d49))

set_option maxHeartbeats 8000000 in
private theorem closed0_390 : ClosedState 0 238 (0x200000000000040000000400000210014000040000000000000000000001, 0x1144511c75110c5449140411504051000000000000000) :=
(br 143
closed0_388
closed0_389)

set_option maxHeartbeats 8000000 in
private theorem closed0_391 : ClosedState 0 238 (0x200000000000040000000400000210014000040000000000000000000001, 0x1144511c75110c5449140411104051000000000000000) :=
(br 82
(k 3 6 0x1660c2638d324e0c579)
closed0_390)

set_option maxHeartbeats 8000000 in
private theorem closed0_392 : ClosedState 0 238 (0x200000000000040000000400000210014000040000000000000000000001, 0x1144511475110c5449140411104051000000000000000) :=
(br 151
(k 5 12 0x8f8f31011e649c645b153c9f94b23622647d47058d7347c7198b50c2d68f95a23647d49)
closed0_391)

set_option maxHeartbeats 8000000 in
private theorem closed0_393 : ClosedState 0 238 (0x200000000000040000000400000210014000040000000000000000000001, 0x1144511455110c5449140411104051000000000000000) :=
(br 145
(k 5 11 0x2d62bca996307489940456a9e2663ccb188b15a30c7d93f1b68f83cd3315a47c3a42491f5255b)
closed0_392)

set_option maxHeartbeats 8000000 in
private theorem closed0_394 : ClosedState 0 238 (0x200000000000040000000400000210014000040000000000000000000001, 0x1144511455110c5449140411104050000000000000000) :=
(br 60
(k 1 1 0x11f)
closed0_393)

set_option maxHeartbeats 8000000 in
private theorem closed0_395 : ClosedState 0 238 (0x200000000000040000000400000210004000040000000000000000000001, 0x1001145511455130c5459140411504050000000000000000) :=
(br 76
(k 3 7 0x34c6292b2d655c59943)
(k 5 10 0x4f8932662bd13099a26618e325616348c9d0fb11f2662bc65a2608f82a8992b30c89))

set_option maxHeartbeats 8000000 in
private theorem closed0_396 : ClosedState 0 238 (0x200000000000040000000400000210004000040000000000000000000001, 0x1001145511455130c5459140411104050000000000000000) :=
(br 82
(k 3 6 0xa794b2ae50c83863)
closed0_395)

set_option maxHeartbeats 8000000 in
private theorem closed0_397 : ClosedState 0 238 (0x200000000000040000000400000210004000040000000000000000000001, 0x1001145511455110c5459140411104050000000000000000) :=
(br 133
(k 0 0 0x0)
closed0_396)

set_option maxHeartbeats 8000000 in
private theorem closed0_398 : ClosedState 0 238 (0x200000000000040000000400000210004000040000000000000000000001, 0x1001144511455110c5459140411104050000000000000000) :=
(br 164
(k 5 9 0xa9ada9385392758c718438c18964e82a83ed4f0aa38caf1aa29649cc322458c99)
closed0_397)

set_option maxHeartbeats 8000000 in
private theorem closed0_399 : ClosedState 0 238 (0x200000000000040000000400000210004000040000000000000000000001, 0x1144511455110c5459140411104050000000000000000) :=
(br 188
(k 3 4 0x97a2649c2fc7f)
closed0_398)

set_option maxHeartbeats 8000000 in
private theorem closed0_400 : ClosedState 0 238 (0x200000000000040000000400000210004000040000000000000000000001, 0x1144511455110c5449140411104050000000000000000) :=
(br 112
closed0_394
closed0_399)

set_option maxHeartbeats 8000000 in
private theorem closed0_401 : ClosedState 0 238 (0x200000000000040000000000000210004000040000000000000000000001, 0x1144515415110c5449140400004050000000000000000) :=
(br 80
(k 4 9 0xc08c32262b4bf846d3b5c4be831cbeb02a48a9)
(k 5 9 0x30c258db2fa574b28e32762764cc7189f071a7630c99ae21a627cb88cb574a5))

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000040000000000000210004000040000000000000000000001, 0x10414010c5049040000000000000000000000000) :=
(br 166
(br 136
closed0_4
(br 170
(k 5 10 0x36c52d2f2163845681368b91f0c21dcc515a6386288b8f71ce3a88310221620cdb1522b51b)
(br 94
(k 5 10 0x6588f8a328632d2b13e11b24c70a5e3a4196718c756422645d450ea50c7192f0af28d47)
(br 118
(k 4 9 0x14915a2051f226302bc8ae94951c8591b)
(br 160
closed0_8
(br 162
closed0_11
(br 152
closed0_25
closed0_36)))))))
(br 170
(br 136
closed0_38
(br 118
(k 4 8 0x528c2124a18d3216514294a9)
(br 106
(k 5 8 0xc2264344e12861c222457a661c29f87088948c564d3)
(br 104
closed0_42
(br 176
closed0_44
(br 149
(k 5 16 0xb18a28d318a6445097117a38cf727e44c2beac97156c42d3320e46c23631475074b1a5e93b1022e531)
closed0_64))))))
(br 162
(br 94
closed0_65
(br 160
(br 104
closed0_66
(br 149
closed0_70
closed0_87))
(br 118
closed0_90
(br 149
closed0_97
(br 163
closed0_99
(br 184
closed0_100
(br 104
closed0_101
(br 152
closed0_105
(br 106
closed0_110
(br 176
closed0_115
closed0_131))))))))))
(br 160
(br 94
closed0_135
(br 136
closed0_137
(br 104
closed0_140
(br 146
closed0_153
(br 152
closed0_157
(br 174
closed0_167
(br 139
(k 0 0 0x0)
(br 154
(br 163
closed0_176
closed0_191)
closed0_195))))))))
(br 94
closed0_199
(br 152
(br 140
closed0_201
(br 176
closed0_207
(br 104
(k 5 10 0x15e22e4d8f619e658a794317e46c93aba17123e978caa76594bc8204b915e26d252b4a392b)
(br 174
closed0_221
closed0_235))))
(br 136
(br 118
(k 5 9 0x1273629594726615e30c610f240430c09d26d271729993b25e51d5d)
closed0_254)
(br 118
closed0_265
(br 74
closed0_280
(br 104
closed0_285
(br 66
closed0_288
(br 172
(br 176
closed0_289
(br 178
closed0_295
closed0_317))
(br 176
(br 161
closed0_319
closed0_339)
(br 64
closed0_352
(br 140
closed0_363
(br 154
(br 88
closed0_365
(br 146
(k 4 10 0x9d90732227c5498122658c56853c9d97d60549)
(br 84
closed0_374
(br 80
closed0_386
closed0_400))))
closed0_401))))))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000001004000210004000001100000000000000000001, 0x400000442410010c5049040040000040040000000000000) :=
(br 152
(k 4 9 0x1e8ab694156b095b29e49c8f8aba6e54d8d)
(k 5 8 0xd28d723a6289109d9056043151d6342b2898d723a1aa4dc8eb1aad88d88931a4751f))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000001004000210004000001100000000000000000001, 0x400000440410010c5049040040000040040000000000000) :=
(br 153
(k 5 9 0x35c2e88907a6289123a0ba2445688d1aa2242246291d0f44ec9191d3dd8d)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000001004000210004000001100000000000000000001, 0x400000400410010c5049040040000040040000000000000) :=
(br 158
(k 5 10 0x1ac2287a134469055646342e8cf1aa234d28ad584b88bd)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000040000000001000000610004000001100000000000000000001, 0x400000404454010c5049040040000040040000000000000) :=
(br 18
(k 4 7 0xa71ce1f6cc97d1aa33c29cf7)
(k 5 10 0x6288b19233c6a8604ac98a49c6aa6e18a39c6795638c54c9b8c50bb1c6898a98d526e918712fa998f7))

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000001000000610004000001100000000000000000001, 0x400000404454010c5049040040000040040000000000000) :=
(br 198
closed1_3
(k 4 11 0x898911d20ad0e621c4893b45c99a9a614be8e1))

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000001000000210004000001104000000000000000001, 0x400000404454014c5049040040000041040000000000000) :=
(br 158
(k 5 10 0x354658610e20f6628bb0354209f622d8d34a3849895610e2ac358251264c4b3)
(k 5 13 0x6d8d52dac695907a1ec43891262384648808392660f4564898e120228e33c8f8e31c2b59336354d))

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000001000000210004000001104000000000000000001, 0x400000404454014c5049040040000040040000000000000) :=
(br 60
(k 2 3 0x384498bb)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000001000000210004004001100000000000000000001, 0x400000444454014c5049040040004040040000000000000) :=
(br 166
(k 5 8 0x4cc8b87116b0e64cc448ba23e44c6a8989810d2a79871464cd8d)
(k 5 8 0x1ae052d298d3522f41ae28c3c88a185310c91aa2f43545e88aac97d))

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000001000000210004004001100000000000000000001, 0x400000404454014c5049040040004040040000000000000) :=
(br 158
(k 5 10 0x498cf20e13101a29c9997a1058d07a2bc01a36c12871114ab)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000001000000210004000001100000000000000000001, 0x400000404454014c5049040040004040040000000000000) :=
(br 98
closed1_8
(k 5 10 0x7d84524e564458d21853d10f2461ee6044495928e185331f6c69a5))

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000001000000210004000001100000000000000000001, 0x400000404454014c5049040040000040040000000000000) :=
(br 74
closed1_6
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000001000000210004000001100000000000000000001, 0x400000404454010c5049040040000040040000000000000) :=
(br 130
closed1_4
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000001000000210004000001100000000000000000001, 0x400000404450010c5049040040000040040000000000000) :=
(br 142
(k 5 9 0x3887b17a55889314be88d05585d2362546b98a2f43d)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000001000000210004000001100000000000000000001, 0x400000400450010c5049040040000040040000000000000) :=
(br 154
(k 5 8 0xc719e05d12a5798a12a8088e89a2243543c8558c7405a5)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000001000000210004000001100000000000000000001, 0x400000400410010c5049040040000040040000000000000) :=
(br 146
closed1_2
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000001004000210004000005000000000000000000001, 0x400000401414010c5049040040100040040000000000000) :=
(br 158
(k 2 3 0x12244da9)
(k 5 11 0xd236c898af2c249cc4aca1c63023b42692258454c348768db3027188f20ad4b1a6940ba2093515e49c89))

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000001004000210004000005000000000000000000001, 0x400000400414010c5049040040100040040000000000000) :=
(br 152
(k 3 7 0x398e22456515ec69a5)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000001004000210004000005000000000000000000001, 0x400000400410010c5049040040100040040000000000000) :=
(br 142
(k 3 6 0x1c4e086517ab8931)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000040000000001104000210004000001000000000000000000001, 0x400000400000400410010c5049040454520040044000000000000) :=
(br 85
(k 3 4 0x8d2bcab891)
(k 5 10 0x13324e35c6495722ea989f0c515e15e3dc629b645c1223245d11a4fa6e04792245c5d1b62bce3))

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400000400410010c5049040454520040044000000000000) :=
(br 198
closed1_18
(k 1 1 0x165))

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400410010c5049040454520040044000000000000) :=
(br 210
(k 3 5 0x35c4cc1c4208d21e45d)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400410010c5049040454520040040000000000000) :=
(br 50
(k 0 0 0x0)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400410010c5049040444520040040000000000000) :=
(br 88
(k 4 6 0x13730223eac91b08d18a2a638c252ae5958d)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400410010c5049040444500040040000000000000) :=
(br 77
(k 4 9 0x1a422e2e98127e314ac962099a6e38c2518ac68ab)
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400410010c5049040044500040040000000000000) :=
(br 94
(k 2 3 0x59471891)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000000000000000001, 0x400000400410010c5049040044100040040000000000000) :=
(br 82
(k 5 7 0x1171652aca98bb0bf3147181856517166432c308bf2443d)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000040000000011004000210004000001000000000000000000001, 0x400000421410014c5049040044100040040000000000000) :=
(br 137
(k 5 9 0x2f634c678c905f8bb2946d8c923e11738c5daf633d73)
(k 4 10 0x67c5f447c768c920e0f4a50af6a4b0a4e11f1acd7))

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000040000000011004000210004000001000000000000000000001, 0x400000401410014c5049040044100040040000000000000) :=
(br 157
(k 3 4 0x2be49cb08d3)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000040000000011004000210004000001000000000000000000001, 0x400000401410010c5049040044100040040000000000000) :=
(br 130
(k 3 4 0x2ca44c938cf)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000000011004000210004000001000000000000000000001, 0x400000401410010c5049040044100040040000000000000) :=
(br 198
closed1_28
(k 4 10 0x1b649c9d90531c4d4a19963246789b8cf35d65))

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000040000000001004000210004000001000000000000000000001, 0x400000501414010c5049040054500040040000000000000) :=
(br 157
(k 4 9 0x2be578d489111a3dc718ab1ac48c6487162464505)
(k 5 11 0xe88906a1343896118a06a9222e84d0f41b63b5a949c30247c64a2e122919ae0cb8c91749135231513))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000040000000001004000210004000001000000000000000000001, 0x400000501410010c5049040054500040040000000000000) :=
(br 142
(k 4 7 0x15e3156117e2441c45783d20a0d62448291a624ab)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000040000000001004000210004000001000000000000000000001, 0x400000501410010c5049040054100040040000000000000) :=
(br 82
(k 5 10 0x7f2ac698828c917e1c63dc3a46b3120e21a956234768c88bf1f62cc649810f491)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000040000000001004000210004000001000000000000000000001, 0x400000501410010c5049040044100040040000000000000) :=
(br 88
(k 5 10 0x2344489110711e294748488c917e458d354c29eb893d2ca49d3707138c2ac9b8d71c641425)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000040000000000001004000210004000001000000000000000000001, 0x400401000501410010c5049040044100040040000040000000) :=
(br 158
(k 1 1 0xd7)
(k 5 9 0xd2245130452263142083526c26e589ae1564dc7191b17a3282e28e8ca4141745c49f93347420b6a31489))

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000040000000000001004000210004000001000000000000000000001, 0x400400000501410010c5049040044100040040000040000000) :=
(br 176
(k 1 1 0x69)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000040000000000001004000210004000001000000000000000000001, 0x400400000501410010c5049040044100040040000000000000) :=
(br 30
(k 3 4 0xb893d1da0ca2f491)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000000000000000001, 0x400400400000501410010c5049040044100040040000000000000) :=
(br 176
(k 4 7 0x1da1aa4f4af1ae0e317a438651ae3b471)
(k 5 12 0xab8abac64144386a91b47c9b8e31da112354cf17ab28564c48d74f591))

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000000000000000001, 0x400400000501410010c5049040044100040040000000000000) :=
(br 210
closed1_36
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000000000000000001, 0x400000501410010c5049040044100040040000000000000) :=
(br 198
closed1_33
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000000000000000001, 0x400000401410010c5049040044100040040000000000000) :=
(br 160
closed1_29
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000000000000000001, 0x400000400410010c5049040044100040040000000000000) :=
(br 152
closed1_25
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000000001000400210004000003000000000000000000001, 0x400000402450010e5449040044310040040000000000000) :=
(br 139
(k 5 11 0xa55dc398e232c4888d07391f2c241d770f4294250b141407a9891320e47c7b)
(k 4 10 0x47c3149a91327a6245993120a46d4f))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000000001000400210004000003000000000000000000001, 0x400000402450010c5449040044310040040000000000000) :=
(br 125
(k 4 5 0x1c25842945843d04a6591b)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000000001000400210004000003000000000000000000001, 0x400000402450010c5449040044110040040000000000000) :=
(br 81
(k 3 3 0x11f17e18e46cfb)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000000001000400210004000003000000000000000000001, 0x400000402450010c5449040044100040040000000000000) :=
(br 76
(k 5 12 0xca2556b12633c628a54f434a5842544c1c2314589614f4b313514a7d8678e118e2c51f)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000000001000400210004000003000000000000000000001, 0x400000400450010c5449040044100040040000000000000) :=
(br 153
(k 5 10 0x4f4708c71625848f9321845f47d91329e5844c8bd1e647caf)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000001000400210004000003000000000000000000001, 0x400000400450010c5049040044100040040000000000000) :=
(br 118
(k 4 8 0xc51c44c88d26a24458895)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000040000000000001000400210004000001000000000000000000001, 0x400400000400450010c5449040046100140040000040000000) :=
(br 141
(k 3 7 0xfe28cb58a759458899)
(k 5 10 0x6299e26c37a41cc5131194469ae4f441c5197e2f44c42443290517a1756526a314c7))

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000040000000000001000400210004000001000000000000000000001, 0x400400000400450010c5049040046100140040000040000000) :=
(br 118
(k 3 6 0x162529351c4488c7)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000040000000000001000400210004000001000000000000000000001, 0x400400000400450010c5049040046100040040000040000000) :=
(br 68
(k 0 0 0x0)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000040000000000001000400210004000001000000000000000000001, 0x400400000400450010c5049040046100040040000000000000) :=
(br 30
(k 5 17 0x7b84113232aca41cc293520a144d08bd0ba224768c50248e2264348e10ca2946387da623b51b)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000001000400210004000001000000000000000000001, 0x400400000400450010c5049040046100040040000000000000) :=
(br 210
closed1_51
(k 5 11 0xd26049a8ca314132a3887584149311120993dc7694a18a4c4838c29655a45a448b6219e4c4629463b51b))

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000001000400210004000001000000000000000000001, 0x400000400450010c5049040046100040040000000000000) :=
(br 198
(k 5 8 0x14a4c8e11e619e2fc62a6219e18a2c5071e64c4252262be3b4a3)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000001000400210004000001000000000000000000001, 0x400000400450010c5049040044100040040000000000000) :=
(br 85
closed1_47
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000001000400210004000001000000000000000000001, 0x400000400450010c5049040040100040040000000000000) :=
(br 86
(k 5 12 0x5a9882908a2647091b0e113e1fc5d89317a32aca614448ed)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000040000000000001400000210004000001000000000000000000001, 0x400000400454010c5449840040900040040000040000000) :=
(br 76
(k 4 9 0x9514a41c295430d655433c63966354294bf)
(k 5 9 0x101162266414a544c32c678c70ba708518ab18e18e808d521c54c8993b20a5f463889a6635491))

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000040000000000001400000210004000001000000000000000000001, 0x400000400454010c5449840040100040040000040000000) :=
(br 83
(k 2 3 0x31c7185d)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000040000000000001400000210004000001000000000000000000001, 0x400000400454010c5449040040100040040000040000000) :=
(br 107
(k 4 7 0x9992b3843885949122427cb18a51f6808b1)
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000040000000000001400000210004000001000000000000000000001, 0x400000400454010c5449040040100040040000000000000) :=
(br 30
(k 5 11 0xa731c4c8ca244679c22b238aca23e56ca190f2461928d9620991f61ec528ca2b4584ab27638d01)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000040000000000001400000210004000001000000000000000000001, 0x400000400454010c5049040040100040040000000000000) :=
(br 118
(k 0 0 0x0)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000001400000210004000001010000000000000000001, 0x400000400000400454010c5449040040100040040000000000000) :=
(br 82
(k 4 8 0x6118928e32c34a02644628d5)
(k 5 12 0x809991c22023845882d174288690e22446a835c708c238c31c5f8d7404244b1166328c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400000400454010c5469440042110040040000000000000) :=
(br 141
(k 5 10 0x1f6324658bf1a133c628b48652c47b8b28678e150447cfb18a518a7)
(k 5 8 0x202504c48628931ee1ec650c514ea390514320e41428cfb08a314a5))

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400000400454010c5469440040110040040000000000000) :=
(br 85
(k 5 8 0xb08459ee17e32c504c72363151f0e118a678459891f647d01)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400000400454010c5449440040110040040000000000000) :=
(br 113
(k 4 7 0x939130c918a2950719624e5384eca51c21c4a3)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400000400454010c5449040040110040040000000000000) :=
(br 106
(k 3 4 0x14a244c88c5)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400000400454010c5449040040100040040000000000000) :=
(br 76
closed1_61
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400000400454010c5049040040100040040000000000000) :=
(br 118
(k 3 5 0x628d517426891)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000000000000000001, 0x400000400454010c5049040040100040040000000000000) :=
(br 210
closed1_60
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000040000004011000000210004000001000000000000000000001, 0x400004404454014c5049440040100040040000000000000) :=
(br 82
(k 5 7 0x22e23ca791313b36a0b62cc698c95cce314f27644d53)
(k 5 9 0x57c8b8992023b5371c21b6384658931923b4e3064a2e44d53))

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000040000004011000000210004000001000000000000000000001, 0x400004404454014c5049040040100040040000000000000) :=
(br 106
(k 5 10 0x9197726e38c7695f29e226384c8a3e1131c28f9231a6978325131134ec6b9611c23a517)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000040000000011000000210004000001000000000000000000001, 0x400004404454014c5049040040100040040000000000000) :=
(br 170
closed1_70
(k 4 8 0x19248c9d8250478a517a8f93b5948397d))

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000040000000011000000210004000001000000000000000000001, 0x400000404454014c5049040040100040040000000000000) :=
(br 166
(k 4 8 0xc097b2aa324769650c92ca8b8554c2922384d5)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000040000000011000000210004000001000000000000000000001, 0x400000404454010c5049040040100040040000000000000) :=
(br 130
(k 5 8 0x8b2ca4ac9b95b06aa4e4dd330e32ca4cc6a8e926e8b8f7)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000000000000000001, 0x400400000404454010c5049040040100040044000000000000) :=
(br 118
(k 1 1 0xd5)
(k 5 12 0x38d1b22647cc598e55ca52240e3224c72ae3544a8af594132639573323844aa020f724e0fb44ccf59505))

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000000000000000001, 0x400400000404454010c5049040040100040040000000000000) :=
(br 50
(k 2 2 0x708e3)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000000000000000001, 0x400000404454010c5049040040100040040000000000000) :=
(br 198
closed1_73
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000040000000001000000210404000001000000000000000000001, 0x400000400000504454010c5049040040100040040000000000000) :=
(br 166
(k 3 5 0x5944d9270af31447cd5)
(k 5 12 0x1e84051732243cb08ad0d52c22b43d2b2aa8b1055d015946aa4e24e54c958d52460954047d8d55853b))

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000000000000000001, 0x400000400000504454010c5049040040100040040000000000000) :=
(br 198
closed1_77
(k 4 11 0x46c8918a1345894a1a4488c89aa2cab0959))

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000000000000000001, 0x400000504454010c5049040040100040040000000000000) :=
(br 210
(k 5 8 0x62a5e48c9507a35425431c5f8e20f45b44936a354a5)
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000040000000401000000210004000001000000000000000000001, 0x400000504454010c5449444040110040040000000000000) :=
(br 130
(k 4 8 0x1c654caf1a622634c65a2e43c61cafa6e162184c9)
(k 5 11 0x709912b2674589811593023dd330b31964dd5522e070b52cc9375942c4c9))

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000040000000401000000210004000001000000000000000000001, 0x400000504454010c5449440040110040040000000000000) :=
(br 98
(k 5 10 0x12726247d4f1560ab1a44487145c9981711c4455642a64dc7193321e578d71811561c4954c40d)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000040000000401000000210004000001000000000000000000001, 0x400000504454010c5449040040110040040000000000000) :=
(br 106
(k 3 5 0x2bce88c21a4184e1)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000040000000401000000210004000001000000000000000000001, 0x400000504454010c5449040040100040040000000000000) :=
(br 76
(k 5 7 0x1c26044cc9b94727a8b85e8c549c6444a90117a3151f)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000040000001, 0x400400040504454010c5449440440100040040000000000000) :=
(br 100
(k 2 2 0x98917)
(k 5 9 0x9d848833c952bd3306518e2d651caf93b414aca2e071594384599964ec679321171332be63aca33cd7))

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000040000001, 0x400400040504454010c5449440040100040040000000000000) :=
(br 94
(k 1 1 0xe1)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000040000001, 0x400400000504454010c5449440040100040040000000000000) :=
(br 170
(k 1 1 0x99)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000040000001, 0x400400000504454010c5449040040100040040000000000000) :=
(br 106
(k 0 0 0x0)
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000000000001, 0x400400000504456010c5449040040110040040000040000000) :=
(br 152
(k 5 9 0x47cc531ca98e32f64ac878498c90e32a64bc9b06298e6b845a6e24517)
(k 5 8 0x878d71aa0f73844046aa2643d3306b88a0e240412c450b51708f9173cc6a8d22be3224051726638491))

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000000000001, 0x400400000504454010c5449040040110040040000040000000) :=
(br 141
(k 3 4 0x16647c89917)
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000000000001, 0x400400000504454010c5449040040100040040000040000000) :=
(br 76
(k 5 9 0x58c6298944c46c879551aa70836ccf8cf21e9990130e45cd7)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000000000001, 0x400400000504454010c5449040040100040040000000000000) :=
(br 30
closed1_87
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000000000401000000210004000001000000000000000000001, 0x400000504454010c5449040040100040040000000000000) :=
(br 198
closed1_83
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000040000000005000000210004400001000000000000000000001, 0x1000400004504454010c5449040040100140040000000000000) :=
(br 82
(k 1 1 0x1c1)
(k 5 11 0x2444dc22c439ae2da918abafa8b8348e907099e38c7b85988b35d175ac4c93309126e2cc8290f53c24559))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000000000005000000210004400001000000000000000000001, 0x1000400004504454010c5449040040100140040000000000000) :=
(br 198
closed1_93
(k 3 4 0x1c2584ac94f))

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000000000000000001000000210004400001000000000000000000001, 0x1000400004504454010c5449040040100140040000000000000) :=
(br 158
closed1_94
(k 5 9 0x1711c21ee1eeb291f15b21e1c2998f723ec6848b4a31555))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000000000000000001000000210004400001000000000000000000001, 0x400004504454010c5449040040100140040000000000000) :=
(br 200
(k 2 3 0x31a188bd)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000000000000000001000000210004400001000000000000000000001, 0x400004504454010c5449040040100040040000000000000) :=
(br 68
(k 3 4 0x6989e9552458d)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000000000000000001000000210004010001000000000000000000001, 0x400004504454010c5449440040100040040000000000000) :=
(br 170
(k 5 12 0x314584628c72662ca5f46584d2c238c4683dca7a6e2b47187b91f1c61288d1158d4c430891)
(k 5 10 0x7197d4c5653426145945287a057ad61a41c8fb4c4c288bafac686d4bea62614b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000004001000000210004000001010000000000000000001, 0x401004504454010c5449454040100040040000000000000) :=
(br 113
(k 4 6 0x2b5173848d82945eb4a898698c720a6353b)
(k 5 15 0x4dcbf0e117726e384bea4653c9d91313b2263852f19652a0219631d3307da26244a7a3618e46d1f))

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000004001000000210004000001010000000000000000001, 0x400004504454010c5449454040100040040000000000000) :=
(br 176
(k 3 5 0x604bf19626691893)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000004001000000210004000001010000000000000000001, 0x400004504454010c5449450040100040040000000000000) :=
(br 98
(k 5 13 0x26cc088d8932fa22e174ab8bd08a1c43498d18d594e297d29501)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000004001100000210004004001000000000000000000001, 0x40000c524454214c5449450040110040040000000000000) :=
(br 153
(k 4 8 0x9f04989f17a38c3087a57879)
(k 5 10 0x13e29456438823c718fe306879576343a48d8f31ae4989f45c35c5283887a1e4bd))

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000000000000000001, 0x40000c524454214c5449450040110040040000000000000) :=
(br 152
closed1_102
(k 3 5 0x8b9232da5f418561))

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000000000000000001, 0x400004524454214c5449450040110040040000000000000) :=
(br 167
(k 4 6 0x1312022942024f471a2e47d8d)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000000000000000001, 0x400004504454214c5449450040110040040000000000000) :=
(br 157
(k 4 8 0x45c7990f1b627c2624046ba2ea98e305298e28d1b)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000000000000000001, 0x400004504454014c5449450040110040040000000000000) :=
(br 137
(k 4 7 0x694a52a6276b289d89e9530c23a51713b4cd31)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x420004506454014c5449454040115040040000000000000) :=
(br 139
(k 5 13 0x20e6382d0f4128b317e34a6586397d3dc2348397618e3cc65a3e25e4c4709c613b4051b)
(k 5 12 0x26246c70813e21cc720ed298d15e3842ec63abe19631c739664ecfb))

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004506454014c5449454040115040040000000000000) :=
(br 181
(k 4 8 0x38c5190f16634c6b8cb11b27638c898e123e4c517)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004504454014c5449454040115040040000000000000) :=
(br 153
(k 5 8 0x18e2ec1e8af8e115e6ac9d9f62f40f45d95f1ee3858d)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004504454014c5449454040114040040000000000000) :=
(br 72
(k 5 8 0x11715e44c9e8e316517e32c5e9ad0b4708698bf17647d8d)
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004504454014c5449454040110040040000000000000) :=
(br 74
(k 5 12 0xc688f26635c36c36c528f74dc7191b32c10f4bc9592322e54c384e3122c691b34c6d4bf)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004504454014c5449450040110040040000000000000) :=
(br 98
closed1_106
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004504454010c5449450040110040040000000000000) :=
(br 130
(k 5 9 0x4c4748c20a44c4711123145ec22662a6e38c698cba1e1b632ce10bd2458d)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000000000000000001, 0x400004504454010c5449450040100040040000000000000) :=
(br 76
closed1_101
closed1_113)

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000040000001, 0x100000000000410144504454010c5449450040100040044000000000000) :=
(br 178
(k 5 14 0x54c954c405b0e26956b0c24cc2d13249c9108b9224382084924e664690910c270854d312e2664c5)
(k 4 5 0x6f46911218a2942d12b23648d85))

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000040000001, 0x100000000000410044504454010c5449450040100040044000000000000) :=
(br 172
(k 4 7 0x4aaca1a5311c227a24c5393718e38c91)
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000040000001, 0x410044504454010c5449450040100040044000000000000) :=
(br 232
(k 0 0 0x0)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000040000001, 0x410044504454010c5449450040100040040000000000000) :=
(br 50
(k 5 12 0x2943121e624c28cb2260cb38474871594244b10912245e8c5)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000040000000001000000610004000001000000000000000000001, 0x414044504454010c5449450040100040040000040040000) :=
(br 155
(k 3 6 0xe2b89311313dc488bf)
(k 5 11 0xab12a4cd3124e2a6918a38e33220c517a234c7a623853d30ab8808a3a46717638448a7aac90f))

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000040000000001000000610004000001000000000000000000001, 0x410044504454010c5449450040100040040000040040000) :=
(br 178
(k 4 8 0x2ec950ba988e108b92721e98afa08acc8ad)
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000040000000001000000610004000001000000000000000000001, 0x410044504454010c5449450040100040040000040000000) :=
(br 18
(k 5 7 0x2763848791314727a3dd3709927613e34d1338c2fc4687088a594ab)
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000000000001, 0x400410044504454010c5449450050100140040000040000000) :=
(br 157
(k 3 5 0x36cdaa6238565)
(k 5 11 0x16527a0a427a5287107213f4f4b28919f64cdb14c44c8349653843848d1311c22b45e8990e123445))

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000000000001, 0x400410044504454010c5449450050100040040000040000000) :=
(br 68
(k 1 1 0x191)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000000000001, 0x400410044504454010c5449450040100040040000040000000) :=
(br 88
(k 2 2 0x98965)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000000000001, 0x410044504454010c5449450040100040040000040000000) :=
(br 198
closed1_121
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000000000001, 0x410044504454010c5449450040100040040000000000000) :=
(br 30
closed1_118
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000000000000000001, 0x400044504454010c5449450040100040040000000000000) :=
(br 180
(k 5 11 0x54c7189934a3ec62d2f2662fa27a938e928e50c99a2e24e50d0f0939656f4c70d28fb28e50c8baca5f51b)
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x200000000000000000001000000210004004001000000000000000000001, 0x404044504454014c5449450040100040040000000000000) :=
(br 152
(k 5 10 0x1a415645c87ac22944a953634be81e88f05d2fa294b68623a5a5)
(k 5 11 0x898e2264c282d2fa2f4529a503d2c430a44caf2467044d9272c235d47))

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x200000000000000000001000000210004004001000000000000000000001, 0x400044504454014c5449450040100040040000000000000) :=
(br 178
(k 5 8 0x2b24c44c9610d21d244c710d71465644c8a50e23a5bd)
closed1_128)

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x200000000000000000001000000210004000001400000000000040000001, 0x400044504454014c5449654040100040040000000000000) :=
(br 95
(k 4 9 0x404589311eeb298d45c1894f)
(k 5 9 0x13131a614a78e108935c22e264651651041493111211e2cc48c8f9f61968b8b28311ee4494f6f4c7))

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x200000000000000000001000000210004000001400000000000040000001, 0x400044504454014c5449454040100040040000000000000) :=
(br 105
(k 2 3 0x162b2931)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x200000000000000000001000000210004000001400000000000000000001, 0x400044504454014c5449454040100040040000040000000) :=
(br 210
(k 5 10 0x4bc95848cc735d010ba564132638b317a1744a9c20ac9ee89a662ca244168e207ba2e638bf2a63a531)
(k 2 3 0x35c5f999))

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x200000000000000000001000000210004000001400000000000000000001, 0x400044504454014c5449454040100040040000000000000) :=
(br 30
closed1_131
closed1_132)

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x200000000000000400001000000210004000001000000000000040000001, 0x400044504454014c5449454040500040040000000000000) :=
(br 74
(k 5 9 0x5f8ab2465646b8930e12625889906790e1ec498b11a6265bd)
(k 5 9 0x1ae24c24444c7b9c22c438932262101244b69311266b84589338454c63959625a5))

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200000000000000400001000000210004000001000000000000000000001, 0x400044504454014c5449454040500040040000000000000) :=
(br 30
closed1_134
(k 5 10 0x10658c7d95f1b617a9982e85210f44c991132ac244808bf2464c495))

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000000000000000001, 0x400044504454014c5449454040500040040000000000000) :=
(br 178
closed1_135
(k 2 2 0x12959))

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000000000000000001, 0x400044504454014c5449454040100040040000000000000) :=
(br 82
closed1_133
closed1_136)

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000000000000000001, 0x400044504454014c5449450040100040040000000000000) :=
(br 98
closed1_129
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000000000000000001, 0x400000400410010c5049040040000040040000000000000) :=
(br 80
closed1_14
(br 146
(br 86
closed1_17
closed1_41)
(br 142
closed1_55
(br 154
closed1_68
(br 160
closed1_76
(br 118
closed1_79
(br 166
closed1_92
(br 106
closed1_97
(br 100
closed1_98
(br 170
closed1_114
(br 130
closed1_127
closed1_138)))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000005000000210004000001400040000000000000001, 0x400000402454010c5449440040011000000001000000000) :=
(br 94
(k 3 6 0x6641c6658af1d240517)
(k 5 13 0xfb15e53c8381362cc478af31c9ba2e48c44c57956658459b61692fa5c4ab98e4dcd706390f4c4d3))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000005000000210004000001400040000000000000001, 0x400000400454010c5449440040011000000001000000000) :=
(br 153
(k 4 7 0x2f665a624043dc2913120249c4513115e5f4fb)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000005000000210004000001400040000000000000001, 0x400000400454010c5449440040010000000001000000000) :=
(br 72
(k 3 5 0x15e53c6b88093f3ec37)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000005000000210004000001400040000000000000001, 0x400000400414010c5449440040010000000001000000000) :=
(br 146
(k 4 6 0x1b51140d72e28b9230dc91)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000005000000210004000001400040000000000000001, 0x400000400414010c5449440040010000000000000000000) :=
(br 36
(k 4 7 0x10617655821e2ec6b45c738e215e1c441)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000005000000210004000001400040000000000000001, 0x400000400414010c5449040040010000000000000000000) :=
(br 106
(k 1 1 0x191)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000001004000210004000001400040000000000000001, 0x400000440414014c5449040040010000000000000000000) :=
(br 68
(k 3 6 0x31c32c371b634c5e88b)
(k 5 9 0x2ec6995654c4ec598c938c45832c8f8da84523e988822440c95c47106487144c74a620ee6589113565))

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000400000001, 0x400000540454014c5449040040011000000000000000000) :=
(br 128
(k 5 8 0x113594bf88d0cb3ec459330919963cc9988b1d241db5)
(k 4 7 0x823853108b23e45c45c45cc71335f45e8494c565))

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000540454014c5449040040011000000000000000000) :=
(br 34
closed2_7
(k 5 8 0x34c208998415942f645c9786babe7d88b04120e57c9d8638cb53c5a5336d501))

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000440454014c5449040040011000000000000000000) :=
(br 160
(k 5 11 0x31c31d372e63545da2e0e15cd230d52463dd2f2561c2404b9a3e2be34d1b)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000440454014c5449040040010000000000000000000) :=
(br 72
(k 3 4 0x9b8d545c37)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000440414014c5449040040010000000000000000000) :=
(br 146
closed2_6
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000440414010c5449040040010000000000000000000) :=
(br 130
(k 2 3 0x554b888b)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000400414010c5449040040010000000000000000000) :=
(br 158
closed2_5
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000400410010c5449040040010000000000000000000) :=
(br 142
(k 4 7 0x2a62451723647c4581ee28d3d31c47c9e95646d31)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000400410010c5449040040000000000000000000000) :=
(br 76
(k 4 7 0x3841486586b17a16632c5e9230c71ae20db555501)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000001000000210004000001400040000000000000001, 0x400000400410010c5049040040000000000000000000000) :=
(br 118
(k 5 10 0x1250958638d34946aa8213280a4e1ee2ec674492023553b1663822251d)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000001008000210404000001000040000000000000001, 0x400004420414010c5049044040400000000000000000000) :=
(br 128
(k 3 6 0x46c698a31322f5a9)
(k 5 11 0x23e92ab29e8e90e2674c68ac8678c71a654c6d89b0872a623c7495e1361ee21c911b655a4a35541))

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000001008000210404000001000040000000000000001, 0x400004420414010c5049040040400000000000000000000) :=
(br 98
(k 0 0 0x0)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000001000000210404000001000040000000000000001, 0x400004420414010c5049040040400000000000000000000) :=
(br 147
closed2_18
(k 4 9 0x1591041045997d1d248a4a254808c5))

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000001000000210404000001000040000000000000001, 0x400004400414010c5049040040400000000000000000000) :=
(br 157
(k 5 15 0xceab25c48d8d31922b4910d21c424961056d012825792b594628d5)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000001000000210404000001000040000000000000001, 0x400000400414010c5049040040400000000000000000000) :=
(br 166
(k 2 2 0x80965)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000001000000210404000001000040000000000000001, 0x400000400410010c5049040040400000000000000000000) :=
(br 142
(k 4 9 0x2ac4f9651c4209c106990e27ce29575844a8c5)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400414010c54492c4060400000000000000100000) :=
(br 128
(k 5 10 0x6586b17a34b5245d6502c62bc3f384c717aaa87089106a136328a78d71b6658bd092a6895)
(k 4 9 0x1c22455524a2090f31c44cc89273429e8bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400414010c54490c4060400000000000000100000) :=
(br 105
(k 3 5 0x24646c46d4d4041053d)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400414010c5449044060400000000000000100000) :=
(br 103
(k 4 6 0xb2a024940ba0948088248835c65849404e1)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400414010c5449044040400000000000000100000) :=
(br 89
(k 3 5 0xb880d31755524501)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400410010c5449044040400000000000000100000) :=
(br 142
(k 3 5 0x6389159492895)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400410010c5449040040400000000000000100000) :=
(br 98
(k 1 1 0x113)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000000001000000210004000001010040000000000000001, 0x400000400410010c5449040040400000000000000000000) :=
(br 20
(k 0 0 0x0)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200000000000000000001000000210004400001000040000000000000001, 0x400000400410010c5449040040410200000000000000000) :=
(br 80
(k 4 10 0x27caf0f22342908a20a7d82b889244028e1)
(k 5 11 0x7d90555445c6144cc5e91755489244348b29053841734cd415846285c4acb7a53445cc88fb6c53d))

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200000000000000000001000000210004400001000040000000000000001, 0x400000400410010c5449040040410000000000000000000) :=
(br 69
(k 3 4 0x9a25450869)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000004011000000210004000001000040000000000000001, 0x400004400412014c5449440040410000000000000000000) :=
(br 143
(k 3 3 0xa78fb1130e15dd37)
(k 5 9 0x2bc6b9130d27b9010cb04d2ec404c73845685649da2e48c45c9b8b293b3849795f2bd33))

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000004011000000210004000001000040000000000000001, 0x400004400410014c5449440040410000000000000000000) :=
(br 141
(k 3 4 0x638a6488d3)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000011000000210004000001000040000000000000001, 0x400004400410014c5449440040410000000000000000000) :=
(br 170
closed2_33
(k 5 9 0x7b8b98db19e19e5ecab26eb28ac9231922b418e2f4890822b4530893ec9111b19e0e469))

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000011000000210004000001000040000000000000001, 0x400000400410014c5449440040410000000000000000000) :=
(br 166
(k 4 7 0x614a98939ee165202554e111245917)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000011000000210004000001000040000000000000001, 0x400000400410010c5449440040410000000000000000000) :=
(br 130
(k 5 11 0xf726633c137674aa9250ca4fc4111e1761487226e2ac236298cf1f64dcda86524489)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000001000000210004014001000040000000000000001, 0x400000500410010c5449440040410000000000000000000) :=
(br 166
(k 4 7 0x34594248ab6c422c8b8bd1c429e4591728531)
(k 5 7 0x8b2fa45c24822cab2368e835d1d0a31422f418a629282f4b297d4c571))

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000400001000000210004010001000040000000000000001, 0x400000500410010c5449444040410000000000000000000) :=
(br 72
(k 3 6 0x47c7b92b0e638d31)
(k 5 9 0x1571563dd1d2aa4ac5e97104f9ab1ee579430cf13e2bd250cf1564cc8f8e33ec3dc5d8cf22d31))

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000001000000210004010001000040000000000000001, 0x400000500410010c5449444040410000000000000000000) :=
(br 178
closed2_38
(k 4 6 0x4389b8bb2bc6d838c9ba62aa985))

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000001000000210004010001000040000000000000001, 0x400000500410010c5449440040410000000000000000000) :=
(br 98
closed2_37
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000001004000210004000001100040000000000000001, 0x400000500410010c5449450042410000000000000000000) :=
(br 67
(k 3 6 0x23a6393712223d3d)
(k 5 12 0x8e86331a31423a2bc6d98e3146b88f33c08b89131c479895644dc5da622e90511a4749f))

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000001004000210004000001100040000000000000001, 0x400000500410010c5449450040410000000000000000000) :=
(br 85
(k 5 11 0x2ec48845c7f16634c4886d99e1221148ea3e22636cbb4f462889)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000001004000210004000003000040000000000000001, 0x400000500430010c544b450040510000000000000000000) :=
(br 172
(k 5 12 0x22c34c458bb19e9e82518a1d21b88916524422c989f60f71c6988bb19e5c4b088918a34c39)
(k 3 5 0x989221143888b))

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000001004000210004000003000040000000000000001, 0x400000500410010c544b450040510000000000000000000) :=
(br 145
(k 4 8 0x2441ee4d8af20a28d310c54ec5853d)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000001004000210004000001080040000000000000001, 0x400000500414010c544b4d4042510000000000000000000) :=
(br 52
(k 3 6 0x20a32d371c698871)
(k 5 12 0xc71962348296502584d0e91ee2ec568a32261c85d5953111f2e2224710998e34c4bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000001004000210004000001080040000000000000001, 0x400000500414010c544b4d0042510000000000000000000) :=
(br 98
(k 4 8 0xb09371c68b9231463cd31)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000001004000210004000001080040000000000000001, 0x400000500410010c544b4d0042510000000000000000000) :=
(br 142
(k 3 5 0x8b91f18a23531)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000001004000210004000001000040000000000000001, 0x400000500410010c544b4d0042510000000000000000000) :=
(br 79
closed2_47
(k 5 11 0x12cac8c715e4ecb0a625c41743898a23a2453d0628e218a4cc5d8af4c523))

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000001004000210004000001000040000000000000001, 0x400000500410010c544b450042510000000000000000000) :=
(br 103
(k 5 9 0x196c8a7a2b41f629d5917a4496502691359459827caf31423abe9ae9885c4988c518e585591ae47471)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000001004000210004000001000040000000000000001, 0x400000500410010c544b450040510000000000000000000) :=
(br 85
closed2_44
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000001004000210004000001000040000000000000001, 0x400000500410010c5449450040510000000000000000000) :=
(br 109
(k 4 7 0x23c6b97631c448c50c51ae31d71)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000001004000210004000001000040000000000000001, 0x400000500410010c5449450040410000000000000000000) :=
(br 80
closed2_42
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000000001000000210004000001000240000000000000001, 0x400000500454014c5449450040610000000000000000000) :=
(br 52
(k 5 8 0x48c83845c8d8cb27ab28be821092564b898aa68658bd11e46d55)
(k 5 9 0x2287184511a15c5594259415945c79a6e55d31022b0a41c5093123643c21c468bd554e1))

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000000001000000210004000001000240000000000000001, 0x400000500454010c5449450040610000000000000000000) :=
(br 130
(k 4 7 0x2623a47b8cf0e22d29e889)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000000001000000210004000001000240000000000000001, 0x400000500450010c5449450040610000000000000000000) :=
(br 142
(k 4 6 0x20e2b4142385072625591b)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000000001000000210004000001000240000000000000001, 0x400000500450010c5449450040410000000000000000000) :=
(br 81
(k 3 5 0x5e89b10e2cc384cf)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000000005000000610004000001000040000000000000001, 0x400008500450010c5459450040d10300000000000000000) :=
(br 125
(k 3 6 0xbb2ac33c8d1c655531)
(k 5 9 0xaf1ee54c9b8e3057a620bd4c41495a17a1c4cb0bd0e2ac833c5e8659569888a3a517))

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000005000000610004000001000040000000000000001, 0x400000500450010c5459450040d10300000000000000000) :=
(br 167
(k 5 10 0xc7031c5ea2e4cd311b61c631c6d9225680cf2bd3145c879131f6658e9)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000005000000610004000001000040000000000000001, 0x400000500450010c5459450040510300000000000000000) :=
(br 83
(k 4 9 0x6388f1a632caf16638c48937)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000001000000610004000001000040000000000000001, 0x400000500450010c5459450040510300000000000000000) :=
(br 158
closed2_59
(k 5 11 0x9997a2ac7d832cab17a22829038c1493e2f49b19e2449984a12531))

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000001000000610004000001000040000000000000001, 0x400000500450010c5459450040510200000000000000000) :=
(br 68
(k 4 8 0x11736a194698fb14e595b1)
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000001000000610004000001000040000000000000001, 0x400000500450010c5459450040410200000000000000000) :=
(br 80
(k 5 9 0x4c431c7199e1ec658be8bb11a29cdb0678bb11412cfb2ac1142ea3a0db17489)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000001000000610004000001000040000000000000001, 0x400000500450010c5449450040410200000000000000000) :=
(br 112
(k 5 13 0x5582b49313e6d43486526e1294d1d236c14e7493119e229cd)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000001000400210004000001000040000000000000001, 0x400000500452014c5449450042410200000000000000000) :=
(br 99
(k 5 9 0x36217a19628c9f12617a28c4998a9882e88d10e508538cb0726143b86509a47ce1)
(k 4 10 0x384bd18a3cc8394e36c7d8d30498f32f517))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000001000400210004000001000040000000000000001, 0x400000500450014c5449450042410200000000000000000) :=
(br 141
(k 3 3 0xa70710a429c45)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000001000400210004000001000040000000000000001, 0x400000500450014c5449450040410200000000000000000) :=
(br 85
(k 4 6 0x8991f18a28459412889236314fb)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000401000080210004000001000040000000000000001, 0x400000500454014c5449450040410200000000000000000) :=
(br 34
(k 3 5 0x664bd1ce59531)
(k 5 14 0x292845ac499011ae4dc1e4208652021489e8d2174718bd4c43149e8bd1c6405551221265ad65))

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000000401000000210004000001000040000000000000001, 0x400000500454014c5449450040410200000000000000000) :=
(br 139
closed2_67
(k 5 11 0x564939311c21b63cd3712738c4987092f0c7176518cf1371c2658c544c5ec938e141ca988093126e6ad0f))

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000004001000000210004000001000040000000400000001, 0x400004500454014c5449450040411200010000000000000) :=
(br 128
(k 5 11 0x11a67cda83d08d624b294e4cc2ecfb07d81348c870cb18e2f531)
(k 5 11 0x1591236a4b29891a69e97a39d31045c872d636c8f931594e10871314f4a1))

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000004001000000210004000001000040000000400000001, 0x400004500454014c5449450040411200000000000000000) :=
(br 52
(k 4 5 0x4044047992627a4044d97a1c256487)
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200000000000000004001000000210004000001000040000000000000001, 0x400004500454014c5449450040411200000000000000000) :=
(br 34
closed2_70
(k 5 10 0x276584629420c518e7386b8af11a1cc798c727c174958e31361171c53d0da0e4625012f531))

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200000000000000004001000000210004000001000040000000000000001, 0x400004500454014c5449450040410200000000000000000) :=
(br 72
(k 0 0 0x0)
closed2_71)

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200000000000000400001000000210004000001000040000000000000001, 0x500044502454014c5449454040410200000000000000000) :=
(br 139
(k 5 11 0x584dd9431a69897a4dc438a195939c0e69895617a24527)
(k 4 7 0x404488cf23ec38439592a61b69195f1272acfb))

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200000000000000400001000000210004000001000040000000000000001, 0x400044502454014c5449454040410200000000000000000) :=
(br 184
(k 3 4 0x117156989b1)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200000000000000400001000000210004000001000040000000000000001, 0x400044500454014c5449454040410200000000000000000) :=
(br 153
(k 4 5 0x28649c5e8bd8f72ae98971)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000001000000210004000001000040000000000000001, 0x400044500454014c5449454040410200000000000000000) :=
(br 178
closed2_75
(k 4 9 0x2bc74a4e5c454c912261a438901))

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000001000000210004000001000040000000000000001, 0x400044500454014c5449450040410200000000000000000) :=
(br 98
(k 5 9 0x8b8e90e2498749331461ec2e97a2ad31023c38afa174b2a625c469)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000001000000210004000001000040000000000000001, 0x400004500454014c5449450040410200000000000000000) :=
(br 170
closed2_72
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000001000000210004000001000040000000000000001, 0x400000500454014c5449450040410200000000000000000) :=
(br 166
closed2_68
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000000001000000210004000001000040000000000000001, 0x400000500450014c5449450040410200000000000000000) :=
(br 142
closed2_66
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000001000000210004000001000040000000000000001, 0x400000400410010c5049040040000000000000000000000) :=
(br 82
closed2_16
(br 118
closed2_22
(br 76
closed2_29
(br 106
closed2_31
(br 160
closed2_36
(br 100
closed2_40
(br 146
closed2_52
(br 69
closed2_56
(br 130
closed2_63
closed2_80)))))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3.result
