import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000030040000210004000140000000000000000000001, 0x4010018c5059240001420000000000000000000) :=
(br 177
(k 4 9 0x2be53c19e1ad654445f92f21656c5ed47)
(k 5 9 0x36cb399e57c978e3049d652663191f2169587187391149c9890b51c42cb3))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000030040000210004000040000000000000000000001, 0x4010018c5059240101420000000000000000000) :=
(br 152
(k 3 5 0x59c8589f14f13e6d8bf)
(k 5 9 0x1d26d9112021062046d82048f47c738d15b418ccd92b222404b386d8f719128e8fada48925))

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000030040000210004000040000000000000000000001, 0x4010018c5059240001420000000000000000000) :=
(br 92
closed0_0
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000030040000210004000040000000000000000000001, 0x4010018c5059240001020000000000000000000) :=
(br 82
(k 5 9 0x4446593113e2fc4bc7193128e8591f0438bd14746c888aa938e7)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000030040000210004000040000000000000000000001, 0x4010010c5059240001020000000000000000000) :=
(br 131
(k 4 8 0x29e8d8b197e38c2fc6a87b91b244808ed17238c47)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000030040000210004000040000000000000000000001, 0x10010c5059240001020000000000000000000) :=
(br 154
(k 2 2 0x88863)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000010448000210004000040000000000000000000001, 0x600010010c5059242121420000000000000000000) :=
(br 106
(k 3 6 0x2ec6390e2b45f8e9)
(k 5 11 0x11f1b62fc4c820ecd97627c5586324411b33d1f3165785f9d20bf2728f8e9132638e3))

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000010440000210004000040000000000000000000001, 0x600010010c5059242121420000000000000000000) :=
(br 147
closed0_6
(k 3 5 0x5f9391aa8f911))

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000010440000210004000040000000000000000000001, 0x600010010c5059242021420000000000000000000) :=
(br 92
(k 4 10 0x11f01544c9b628c85a3ea3842d1f4acb18e9)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000010440000210004000040000000000000000000001, 0x600010010c5059242021020000000000000000000) :=
(br 82
(k 5 12 0xf717227c578c71551f2024444c84e495abe272a785d222838cb)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000010440000210004000040000000000000000000001, 0x600010010c5059240021020000000000000000000) :=
(br 97
(k 5 10 0x4ac17e54d1f2229384392718e3a55911f2569190b1962565ad07)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000010440000210004000040000000000000000000001, 0x200010010c5059240021020000000000000000000) :=
(br 162
(k 4 6 0x46c9190b0e92e44ac8086b24e618a5)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000010440000210004000040000000000000000000001, 0x200010010c5059240001020000000000000000000) :=
(br 89
(k 5 10 0x1390d51e62442e9394ac8088095a3a449c8592f17253c47)
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000010040002210004000040000000000000000000001, 0x200204210010c5079260001420000000000000000000) :=
(br 179
(k 5 12 0x23eb892f24e58d2528e4048885c45ca4a404889660c331ca29272c6a68f7)
(k 5 13 0x14730c2442b4518991865f89f18e4047694749c4bd5912727e52cac9471474bcb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000010040002210004000040000000000000000000001, 0x204210010c5079260001420000000000000000000) :=
(br 173
(k 4 14 0xa590131c679222e53127e3dca39592c6166a28f3)
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000010040002210004000040000000000000000000001, 0x204210010c5059260001420000000000000000000) :=
(br 113
(k 4 8 0x5f8cf29a36c3d85e8ab49c4f849c6395a51cb9)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000010040002210004000040000000000000000000001, 0x204210010c5059240001420000000000000000000) :=
(br 101
(k 3 5 0x5f90128e618f7)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000010040002210004000040000000000000000000001, 0x204010010c5059240001420000000000000000000) :=
(br 149
(k 4 8 0x3dc888cf2e4799451c619e38ccb)
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000010040002210004000040000000000000000000001, 0x204010010c5059240001020000000000000000000) :=
(br 82
(k 5 7 0x12f2c61662fcbb1ee11b47c98a8e0392fc7b91f32c4452b)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000010040000210004000044000000000000000000001, 0xa04010030c5079240001020000000000000000000) :=
(br 156
(k 4 9 0x59491246808d524a1a436d1f15d29a54cc3)
(k 5 12 0x11b1aa31c9d1128f898a026c45c92312419e59d652461546d94d0a69b68f859d011b62e8d51954bc91))

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000010040000210004000044000000000000000000001, 0x204010030c5079240001020000000000000000000) :=
(br 163
(k 4 11 0x6a912204a9ada31c988b91228f92b)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000010040000210004000044000000000000000000001, 0x204010030c5059240001020000000000000000000) :=
(br 113
(k 3 6 0x18c6a84717e488af)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000010040000210004000440000000000000000000001, 0x204010030c5059240005430000000000000000000) :=
(br 68
(k 3 6 0x4ac6a8e912a49421c63)
(k 5 13 0x38c7b08714d10e7691e2fc23cb315919e21c638bf20c56418dc12144c492a8a354911d217e23c75))

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000010040000210004000440000000000000000000001, 0x204010030c5059240005030000000000000000000) :=
(br 82
(k 2 2 0x48863)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000010040000210004000440000000000000000000001, 0x204010030c5059240005020000000000000000000) :=
(br 76
(k 2 2 0x31901)
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000010040000210004000140000000000000000000001, 0xa04210030c5059240405020000000000000000000) :=
(br 177
(k 4 9 0x38c6a838ccf1762147688e18c598e9)
(k 5 10 0x8386a8aa4bc7189d222214494888850c6c68b308f08e18c33c7696563461))

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000010040000210004000140000000000000000000001, 0x204210030c5059240405020000000000000000000) :=
(br 163
(k 3 7 0x122564518e947c98911)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000010040000210004000140000000000000000000001, 0x204010030c5059240405020000000000000000000) :=
(br 149
(k 3 3 0x1d20cf46c63)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000010040000210004000040400000000000000000001, 0x204010030c5059240505030000002000000000000) :=
(br 81
(k 4 9 0x891021845988f13e2fc738c3)
(k 5 11 0x11f0e318e2fc408c323c3d83d91120c404b30d20bb1c66a9391ce2bc618bf08723c89))

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000010040000210004000040400000000000000000001, 0x204010030c5059240505030000000000000000000) :=
(br 49
(k 3 4 0x494bf17938c4452b)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000010040000210004000040400000000000000000001, 0x204010030c5059240505020000000000000000000) :=
(br 76
(k 0 0 0x0)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000010040000210004002040000000000000000000001, 0x604010030c5059240505420000000000000000000) :=
(br 99
(k 2 3 0x18c6d8b3)
(k 5 12 0x838bf524989631a359c358b3041c5fa3e404748b32e651d4915431822d070ee51c598c894946d2b))

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000010040000210004002040000000000000000000001, 0x204010030c5059240505420000000000000000000) :=
(br 162
(k 3 4 0x20e4ac5f947)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000010040000210004000048000000000000000000001, 0x204010030c5059242505430000000000001000000) :=
(br 68
(k 5 10 0x11f2ce54ccf18e3cc928e90cf1c61d4638a3ab2238bf)
(k 5 12 0x1642cc31c8f1c627c6d86390a3cc344d51012fc911d217e35475))

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000010040000210004000048000000000000000000001, 0x204010030c5059242505420000000000001000000) :=
(br 76
(k 0 0 0x0)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000010040000210004000040001000000000000000001, 0x204010030c5059242d2d4b0000000000001000000) :=
(br 99
(k 3 5 0x2368f90e36c9d)
(k 5 9 0x11e4bc46c92aa64ac41c9593124aa28e333c3cc9c9110c62acdb11b11625e21c6895636cd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000010040000210004000040001000000000000000001, 0x204010030c505924252d4b0000000000001000000) :=
(br 95
(k 3 6 0x33cd512a4442e8db)
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000010040000210004000040001000000000000000001, 0x204010030c505924252d430000000000001000000) :=
(br 79
(k 4 8 0x17e2551f2024c418e8f91711c3192b)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000010040000210004000040001000000000000000001, 0x204010030c505924250d430000000000001000000) :=
(br 89
(k 3 4 0xa69672461c640447)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000010040000210004000040001000000000000000001, 0x204010030c505924250d420000000000001000000) :=
(br 76
(k 3 4 0x1aa31c5f89d)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c505924250d421000000000001000000) :=
(br 76
(k 2 2 0x67901)
(k 5 9 0x8508f93a1d4d88ed0cf11e2ac5f8d5184810831663dce906a9562fc48c4093a31c0fc3b8e728c89))

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c505924250d420000000000001000000) :=
(br 72
closed0_39
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c5059242505420000000000001000000) :=
(br 87
closed0_34
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c5059242505420000000000000000000) :=
(br 24
(k 5 13 0x3a86b1b620425658c4e88333c688c71b65589f08085d1024792b2c65f8679111e659899)
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c5059240505420000000000000000000) :=
(br 97
closed0_32
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c5059240505020000000000000000000) :=
(br 82
closed0_30
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c5059240405020000000000000000000) :=
(br 92
closed0_27
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000000010040000210004000040000000000000000000001, 0x204010030c5059240005020000000000000000000) :=
(br 94
closed0_24
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000020140000210004000140000000000000000000001, 0x100090010c5159240001020000000000000000000) :=
(br 81
(k 3 5 0x959ee344738db)
(k 5 10 0xa581447503493a1d442c7b9756053b0cf244144812b42a642c9dafe43ca391e07b99e4ec738c646485))

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000020140000210004000140000000000000000000001, 0x100010010c5159240001020000000000000000000) :=
(br 147
(k 2 3 0x54c59975)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000020140000210004000140000000000000000000001, 0x100010010c5059240001020000000000000000000) :=
(br 116
(k 0 0 0x0)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000020048000210004000140000000000000000000001, 0x101010010c5059240001020000001000000000000) :=
(br 80
(k 2 2 0x44491)
(k 5 9 0x6d89f1d25246a8ed11f1ee294b588128e6886257928e0db12229c5196718d654442224884928a52499))

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000020048000210004000140000000000000000000001, 0x101010010c5059240001020000000000000000000) :=
(br 48
(k 2 3 0x5d452949)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x1521094010c5059240021020000000000000000000) :=
(br 140
(k 4 10 0x33c3aaa6294ba935222147594ba90e28eb18db)
(k 5 11 0x11136c748bf21e6457903ec7398e33c6d8bf2a619e22c528bf1b6b295544463))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x1521094010c5059240001020000000000000000000) :=
(br 89
(k 0 0 0x0)
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x1501094010c5059240001020000000000000000000) :=
(br 157
(k 5 9 0x2164d59146c928768fb1b628eae95b19e88851c7190b26e28c3199159519)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x1101094010c5059240001020000000000000000000) :=
(br 162
(k 3 4 0x24a244688e9)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x101094010c5059240001020000000000000000000) :=
(br 164
(k 3 4 0x125604488e9)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x101090010c5059240001020000000000000000000) :=
(br 142
(k 5 12 0x2648d8a328e0e753caa94725e889491634ac5f8e30c88c898922218c47cc721d652928c8b3)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x101010010c5059240001020000000000000000000) :=
(br 147
closed0_52
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000000020040000210004000140000000000000000000001, 0x100010010c5059240001020000000000000000000) :=
(br 152
closed0_50
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000000020140000210004000040400000000000000000001, 0x100010010c5059240101020000000000000000000) :=
(br 42
(k 5 10 0x2fc46c8894b1422c4a38cb23c1533dc9397e2f4a390f28c2f4e7)
(k 4 8 0x36c658bd17e13331c5e8bf28e32c8f09b97e27ca3))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000000020140000210004000040000000000000000000001, 0x100015010c5059240101420000000000000000000) :=
(br 147
(k 4 9 0x2ce3dca499e3a433cb10b19112ec9c9b6222a38bd)
(k 5 9 0x14e31c748cb11b18e4789f088a9e4fcdb14d2767b89f90f16227c958478ad0ad11cbf10f51d0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000000020140000210004000040000000000000000000001, 0x100011010c5059240101420000000000000000000) :=
(br 142
(k 4 10 0x6557912a52c589632a646c4f90f)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000000020140000210004000040000000000000000000001, 0x100010010c5059240101420000000000000000000) :=
(br 140
(k 5 8 0xcb22246c5e89b9271ee58874a8e27c2c4568c70f718e49c9b8c627cdb)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000000020140000210004000040000000000000000000001, 0x100010010c5059240101020000000000000000000) :=
(br 82
closed0_61
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000000020040002210004000040000000000000000000001, 0x101018010c5059240101020000000000000000000) :=
(br 162
(k 5 9 0x13ed588732a8cb024042ec5f90f302404b10af9e640553)
(k 5 9 0x8ca1e5f96728e5d431c71a5e17e2c4a38a327c494f7))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000020040002210004000040000000000000000000001, 0x101010010c5059240101020000000000000000000) :=
(br 143
(k 0 0 0x0)
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000020048000210004000040400000000000000000001, 0x101010030c5059240101020000000000000000000) :=
(br 115
(k 2 2 0x80911)
(k 5 11 0xfb1ee4647189d9b62764f8588d120231d4711d4bc8885d8bd0f723cf309d92f1e610a5daf254d45))

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000060040000210004000040400000000000000000001, 0x100000101090030c5059240101020000000000000000000) :=
(br 88
(k 3 5 0x4dc8392505d1a28c901)
(k 5 10 0x4648085d90118e3548791b4d417e27e43c9d1c636d1954c9782fc9f8e75e44047698921c2fcd11322cd1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000060040000210004000040400000000000000000001, 0x101090030c5059240101020000000000000000000) :=
(br 184
(k 3 5 0x10f2363dc4c925)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000020040000210004000040400000000000000000001, 0x501090030c5059240101020000000000000000000) :=
(br 142
(k 5 11 0x17117a18c36c5f8e320e0c636c5faf2222438991666385f8639b6a991b)
(k 5 10 0x21e40443c808fb1b638c630a39011c6b2a322cc166af8d12fe4449790f0ed2225f83dc632f537))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000000020040000210004000040400000000000000000001, 0x101090030c5059240101020000000000000000000) :=
(br 162
closed0_70
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000000020040000210004000040400000000000000000001, 0x101010030c5059240101020000000000000000000) :=
(br 147
closed0_68
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000000020048000210004000040001000000000000000001, 0x501014030c5059240101420000000000000000000) :=
(br 182
(k 4 9 0x2d64bd7923e52480810e2eb425946a9391a2a3953)
(k 5 10 0x5751123e56c5ecbb8f325e5acb1af268454d49153342444b183193f594db))

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000000020048000210004000040001000000000000000001, 0x501010030c5059240101420000000000000000000) :=
(br 142
(k 4 7 0xa738c8c8bc94d2ca2cebd98e54c68549)
closed0_74)

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000020048000210004000040001000000000000000001, 0x101010030c5059240101420000000000000000000) :=
(br 162
(k 4 8 0x958b58db23a67841da12ec71897a021d22c4ed)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000020048000210004000040000000000000000000001, 0x901010030c505b240101421000000000000000000) :=
(br 182
(k 2 2 0x624b1)
(k 5 10 0x11103f1424ac8112f59ca985947992f4446908d84723268444553594a6a3a0bb312768d1232a2939))

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000020048000210004000040000000000000000000001, 0x901010030c5059240101421000000000000000000) :=
(br 109
(k 4 6 0x799632ca18e46d1d2da2ca28545)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000020048000210004000040000000000000000000001, 0x101010030c5059240101421000000000000000000) :=
(br 163
(k 4 12 0x46c639422c45e8d51b62ec6886391b4748c911)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000000020048000210004000040000000000000000000001, 0x101010030c5059240101420000000000000000000) :=
(br 72
closed0_76
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000000020040000210004000040000080000000000000001, 0x101090030c5059248101420000000000000000000) :=
(br 169
(k 4 9 0x3996516259ccf079a325f88f9b651c53d1b)
(k 5 13 0x28e28e57c958c62ec6d8e717e26a2147691b1422c44c8d117a2fc13f4d4b399e6584657936d45))

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000000020040000210004000040000080000000000000001, 0x101090030c5059240101420000000000000000000) :=
(br 99
(k 5 10 0x632b62245f85f93e2cc6589782d23e508930931962fc99)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000000020040000210004000040000000000000000000001, 0x20101090030c5059240901420080000000000000000) :=
(br 141
(k 2 3 0x53ca3907)
(k 5 11 0x126083126319192b658cc70a11c631c9f09f28e458678ad0a64e4798888c7464a711914e38cb3))

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000000020040000210004000040000000000000000000001, 0x20101090030c5059240101420080000000000000000) :=
(br 95
(k 3 4 0x11956c8f8e3)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000000020040000210004000040000000000000000000001, 0x101090030c5059240101420080000000000000000) :=
(br 169
(k 0 0 0x0)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000000020040000210004000040000000000000000000001, 0x101090030c5059240101420000000000000000000) :=
(br 67
closed0_82
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000000020040000210004000040000000000000000000001, 0x101010030c5059240101420000000000000000000) :=
(br 147
closed0_80
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000000040040000210004000140000000000000000000001, 0x300010010c5059240001020000000000000000000) :=
(br 154
(k 3 4 0x10f2326a849)
(k 5 12 0x1594942042686b1662751908114a27492927236474d10ed4c423c928d51591aa939790e4978e9))

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000000040140000210004000040000000000000000000001, 0x300010010c5059242101420000000000000000000) :=
(br 140
(k 4 5 0x11e0ba748cb0cf19658885)
(k 5 9 0xe317e08f0e62e8850ee6594d2561ee5ac5f85acbb4946d8a69d21251d2a6ace19e36c638bf59527))

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000000040140000210004000040000000000000000000001, 0x300010010c5059240101420000000000000000000) :=
(br 97
(k 4 8 0x4ac748e721e27c639250e91ce27c928658e92fc63)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000000040140000210004000040000000000000000000001, 0x300010010c5059240101020000000000000000000) :=
(br 82
(k 5 9 0x9391932a11e5597117a0bf24a6589f23611b62c5da3208f46c42a4e51c63)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000000040040000210004002050000000000000000000001, 0x301090010c50d9240501420000000000000000000) :=
(br 135
(k 4 5 0x8b12621c29a8c90123c41c99)
(k 5 10 0x23627646c5d8e94649182ed1945c2f259c4799ea38799251d241c42d812e29f80aa858ed2fd37))

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000000040040000210004002050000000000000000000001, 0x301090010c5059240501420000000000000000000) :=
(br 115
(k 0 0 0x0)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000000000040040000210004002050000000000000000000001, 0x301010010c5059240501420000000000000000000) :=
(br 147
(k 4 8 0x5246d96712356d0726e39c23c4c90b0c6494bf)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000000000040040000210004000050000000000000000000001, 0x301010010c5059242501420000000000000000000) :=
(br 142
(k 4 9 0x29c5f8551ac26462c8b92f2ce284cb1ee3cc87)
(k 5 9 0x2644799e2fc344bb24a3a405d2ecd099e4044c8e902a8ba13a748992fc91))

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000000040040000210004000050000000000000000000001, 0x301010010c5059240501420000000000000000000) :=
(br 97
closed0_94
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000000040040000210004000050000000000000000000001, 0x301010010c5059240501020000000000000000000) :=
(br 82
(k 5 8 0xaf93b0a1312858328794645d07b9375e4085192e2928d10bf14230c2fdb120234527)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000001000000040040000210004000040400000000000000000001, 0x100000301090011c5059340511020000000000000000000) :=
(br 49
(k 5 10 0x5fab213a29c5d8d518e18e2649146443d2b1f613e464958564813cd37)
(k 5 11 0x13a7b84eab251c3c8911c615917627c79a4a232ba92b42c1ec48a6a1da2485d))

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000000040040000210004000040400000000000000000001, 0x100000301090011c5059340511020000000000000000000) :=
(br 192
closed0_98
(k 3 7 0x24aac98921e4d4a7907))

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000000040040000210004000040400000000000000000001, 0x100000301090010c5059340511020000000000000000000) :=
(br 128
(k 5 10 0xd62cc18e2fc8d8551749110f25e8588c8bf06391917e3caea4bd3511217e1e69a8a121e4bc99)
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000000040040000210004000040400000000000000000001, 0x100000301010010c5059340511020000000000000000000) :=
(br 147
(k 4 5 0x8d92f5e4838488c317e15501)
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000000040040000210004000040400000000000000000001, 0x100000301010010c5059240511020000000000000000000) :=
(br 104
(k 5 12 0xccf30ab41c6384e97e46c274491aa1ee31c85122494594ac89124a21527)
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000000040040000310004002040000000000000000000001, 0x100000301010010c5059240511420000000000000000000) :=
(br 101
(k 2 2 0x5f90f)
(k 5 11 0xbaa324aa0e2ee3cd471ce3a41d25248f2be938838e92164f90f083a3242c8d8551da3a409e8391b49cbf))

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000001000000040040000210004002040000000000000000000001, 0x100000301010011c5059240511420000000010000000000) :=
(br 133
(k 4 8 0x5f8c26ac679670f324a354a692228443d2b)
(k 5 10 0xb38d513a23c5984f90718e9991d17609933c5d8cb24a27491099a3220e9593728e53420e678bf32d35))

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000001000000040040000210004002040000000000000000000001, 0x100000301010011c5059240511420000000000000000000) :=
(br 40
(k 1 1 0x89)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000000040040000210004002040000000000000000000001, 0x100000301010011c5059240511420000000000000000000) :=
(br 192
closed0_105
(k 3 4 0x29222485959))

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000000040040000210004002040000000000000000000001, 0x100000301010010c5059240511420000000000000000000) :=
(br 128
closed0_103
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000000040040400210004000040000000000000000000001, 0x100000301010010c5059242511420000000000000000000) :=
(br 67
(k 5 14 0x14e3ec5f8b31562ed0118e2326894d10a46c344a10bf166404156808a14d4cb)
(k 5 11 0xc0880b3a2e95931208caf280ac60bc3cc9791b1423b4b30aa53449cd1))

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000000040040000210004000040000080000000000000001, 0x100100000301014010c5059242511420000000000000000000) :=
(br 99
(k 4 6 0x6d8b328e2ec2ac6d87b2f62ec91)
(k 5 11 0x2657916623c8c87988f1ce4bc598ab24a6884942799e508564d135436cbf))

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000000000040040000210004000040000080000000000000001, 0x100000301014010c5059242511420000000000000000000) :=
(br 196
(k 0 0 0x0)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000000000040040000210004000040000000000000000000001, 0x100000301014010c5059242511420000000000000000000) :=
(br 67
closed0_110
(k 5 9 0x6a8718d52ac25e5949f063264558978bf19e3cd494041b6355a114d24a3a46a95927c689421f65b589))

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000000000040040000210004000040000000000000000000001, 0x100000301010010c5059242511420000000000000000000) :=
(br 142
closed0_108
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000000000040040000210004000040000000000000000000001, 0x100000301010010c5059240511420000000000000000000) :=
(br 97
closed0_107
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000000040040000210004000040000000000000000000001, 0x100000301010010c5059240511020000000000000000000) :=
(br 82
closed0_102
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000000040040000210004000040000000000000000000001, 0x301010010c5059240511020000000000000000000) :=
(br 184
(k 4 9 0x13743c8bab2404a58db0912465f8c7)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x40000700015010c5159240001220040000000000000000) :=
(br 147
(k 4 8 0x348810ea0751da2948797e29c8f0ad12251c7b)
(k 5 10 0x47c598a71c612609f1448b1222ca4095a18e30c1d4308bb1da444638932fc46c8f91133c8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x40000700014010c5159240001220040000000000000000) :=
(br 140
(k 4 7 0x31c6d82fd6536a5d42fc8f18c5951b)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x40000700014010c5159240001220000000000000000000) :=
(br 66
(k 3 5 0x1d452849863246494f7)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x40000700014010c5159240001020000000000000000000) :=
(br 81
(k 5 13 0x9d9ee47c558c314e11e8d96b28e444878a494749c46d19)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x700014010c5159240001020000000000000000000) :=
(br 182
(k 4 10 0x11f012644bc95a6249b91924e1194ed65)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x700014010c5059240001020000000000000000000) :=
(br 116
(k 1 1 0x117)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000000000140000210004000140000000000000000000001, 0x700010010c5059240001020000000000000000000) :=
(br 142
(k 0 0 0x0)
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000000000040000210004000140100000000000000000001, 0x701010010c5059240001020000001000000000000) :=
(br 78
(k 3 4 0x24e4d4348e9)
(k 5 11 0x19e5249baf260428c550390da264408b30ed1354449149c14629d2b07b8851464bd5910e30c938ee5b50b))

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000000000040000210004000140100000000000000000001, 0x701010010c5059240001020000000000000000000) :=
(br 48
(k 3 4 0x2ea41c928e9)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000000000040100210004000140000800000000000000001, 0x701010010c5059240021120000000000000000000) :=
(br 72
(k 3 4 0xc89250755641d511)
(k 5 12 0x5943a88886d07240868a361991d4d514a26442821c5f8722944e89a24a1b44391224a5d461))

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000000000040100210004000140000000000000000000001, 0x701010110c5059240021160800000000000000000) :=
(br 72
(k 5 8 0x11f26e18b5acaca4a2164d440a36b288905f85326475)
(k 5 8 0xba9252c61ec22e33c239aa8f8b18ad1ac17e4dc53856a3e2944ec6b594d1))

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000000000040100210004000140000000000000000000001, 0x701010110c5059240021120800000000000000000) :=
(br 78
(k 3 5 0x23e5286449907234491)
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000000000000040100210004000140000000000000000000001, 0x701010010c5059240021120800000000000000000) :=
(br 136
(k 4 8 0x998a30db26e30c958bf13228d67)
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000000000000040100210004000140000000000000000000001, 0x701010010c5059240021120000000000000000000) :=
(br 71
closed0_125
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000000000000040100210004000140000000000000000000001, 0x701010010c5059240001120000000000000000000) :=
(br 89
(k 4 8 0xd12ec8791d3224d4146928d53222a911)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000000010000040002210004000140000000000000000000001, 0x1000002000721211010c5059240001120000000000000000000) :=
(br 36
(k 4 8 0xbf23c4588510651c5995b)
(k 5 10 0x6d8cf1226a8a4911266928345550db444619491114bca3a6e0d50626890a0e649ce3))

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000000000000040002210004000140000000000000000000001, 0x1000002000721211010c5059240001120000000000000000000) :=
(br 172
closed0_131
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000000000000040002210004000140000000000000000000001, 0x1000002000701211010c5059240001120000000000000000000) :=
(br 157
(k 5 14 0x2b25f8ac94e38c22230c6a92f1a251c87ab25944c9352da46d37)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000000000000040002210004000140000000000000000000001, 0x1000000000701211010c5059240001120000000000000000000) :=
(br 177
(k 3 3 0x25e44446d1f)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000000000000040002210004000140000000000000000000001, 0x701211010c5059240001120000000000000000000) :=
(br 200
(k 3 6 0x4c8d12ea604ac92f)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000000000000040002210004000140000000000000000000001, 0x701011010c5059240001120000000000000000000) :=
(br 149
(k 3 4 0x15922247ca3)
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000000000000440000210004000140000000000000000000001, 0x701091030c5059240001120000001001000000000) :=
(br 49
(k 4 9 0x1d2a7819ebc92b4449126e14f3ecaa937604ac923)
(k 5 9 0x9d1793547491b033d4f2c64dd792aa888c0911204564a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000000000000440000210004000140000000000000000000001, 0x701011030c5059240001120000001001000000000) :=
(br 147
(k 4 7 0x2a618c8d9490cf2744c911)
closed0_137)

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000000000000440000210004000140000000000000000000001, 0x701011030c5059240001120000001000000000000) :=
(br 36
(k 4 9 0x14f26629c8393714635474899)
closed0_138)

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000000000000440000210004000140000000000000000000001, 0x701011030c5059240001120000000000000000000) :=
(br 48
(k 1 1 0x63)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x705011030c5059240001120010001000000000000) :=
(br 72
(k 5 9 0x6146892515924a51c6aa225b43a91d0db0b223c7b99108e41d65)
(k 5 8 0x56a3a4946a89d2ca0bb2564dc636c458c9b8490aa51d11))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x705011030c5059240001120000001000000000000) :=
(br 64
(k 3 6 0xaa222769490ea48889)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x705011030c5059240001120000000000000000000) :=
(br 48
(k 2 3 0x294928d5)
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x701011030c5059240001120000000000000000000) :=
(br 154
closed0_140
closed0_143)

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x701011010c5059240001120000000000000000000) :=
(br 133
closed0_136
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x701010010c5059240001120000000000000000000) :=
(br 140
closed0_130
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000000000000000040000210004000140000000000000000000001, 0x701010010c5059240001020000000000000000000) :=
(br 80
closed0_124
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000000000000000440000210004000040400000000000000000001, 0x710010030c5059260101230000000000000000000) :=
(br 97
(k 4 8 0x2cc3cc6aa9636c8382e97e2228d8b1)
(k 5 10 0x46c5d846cc71e63d888843c8cb02444598a14ecd5088b361aa644959012222fc630922c527))

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000000000000000440000210004000040400000000000000000001, 0x710010010c5059260101230000000000000000000) :=
(br 133
(k 3 6 0x444798c32361e65f92f)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000000000000000440000210004000040400000000000000000001, 0x710010010c5059240101230000000000000000000) :=
(br 101
(k 5 13 0x15f26e48c6a8e31e6039142488810922245e51b1c63cd1d0808892bcc31112025590b)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x200000000000000000000440000210004000040400000000000000000001, 0x710010010c5059240101030000000000000000000) :=
(br 81
(k 5 9 0xcb17e2cc44a3a02e97e358391621aa7d8b34ec56527)
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x200000000000000000000440000210004000040400000000000000000001, 0x710010010c5059240101020000000000000000000) :=
(br 76
(k 4 9 0x1ee6586511220c202665371ee354bf1554ac638fb)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x200000000000000000000440000210004000040400000000000000000001, 0x700010010c5059240101020000000000000000000) :=
(br 156
(k 5 11 0x9798e2ad0128e4748d92b11b256354871c62a6404558e316628455)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x200000000000000000000440002210004000040000000000000000000001, 0x700010010c5059240101420000000000000000000) :=
(br 97
(k 5 9 0x11f13723632c7988f98b2365197e1492da9b8c727c49ccf0bf13e31d99)
(k 5 9 0x11f2b21aa31ca1166322404978f31aa18e354a11664ac91))

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x200000000000000000000440000210004000040140000000000000000001, 0x700010131c5059240111420000000000000000000) :=
(br 81
(k 3 3 0x1aa15a49c55)
(k 5 9 0xc714c9791b20e4387b07986314c8387b30c2b43d8bb1872a631c798ac9aa488acb4218527))

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x200000000000000000000440000210004000040140000000000000000001, 0x700010130c5059240111420000000000000000000) :=
(br 128
(k 0 0 0x0)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x200000000000000000000440000210004000040140000000000000000001, 0x700010030c5059240111420000000000000000000) :=
(br 136
(k 3 5 0x9593720215a2a8a3)
closed0_156)

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200000000000000000000448000210004000040100000000000000000001, 0x700010030c5079240111460010000000000000000) :=
(br 155
(k 3 5 0x63851a0229c7b911)
(k 5 10 0x769a10c319e41c1861985d876c885a444564b6861272444d50174915e44c8cf3a24446a98e13274501))

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200000000000000000000448000210004000040100000000000000000001, 0x700010030c5059240111460010000000000000000) :=
(br 113
(k 0 0 0x0)
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000040000000001, 0x720090030c5079640111660110000000000000000) :=
(br 16
(k 4 6 0x13e33c30c5d8cf18e3a45d)
(k 5 10 0xea843867b323a44f89320e32cc703a98639830cba90723a21c6598e0cf4748fa364dc5d))

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000040000000001, 0x720090030c5059640111660110000000000000000) :=
(br 113
(k 0 0 0x0)
closed0_160)

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000040000000001, 0x720090030c5059240111660110000000000000000) :=
(br 106
(k 3 4 0xcf1c63dd79)
closed0_161)

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000040000000001, 0x700090030c5059240111660110000000000000000) :=
(br 157
(k 4 7 0x2221c62022e95a107176618c719e168d5)
closed0_162)

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000040000000001, 0x700090030c5059240111660010000000000000000) :=
(br 68
(k 4 8 0x4987547c5d9012966191d)
closed0_163)

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000040000000001, 0x700090030c5059240111460010000000000000000) :=
(br 81
(k 4 7 0x11f30c678e31aa24c55599)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000000000000001, 0x700090030c5059240111460010000000000000000) :=
(br 42
closed0_165
(k 5 7 0x19e48c958e327613731c8793b0ed564c311b1c631d1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000000000000001, 0x700010030c5059240111460010000000000000000) :=
(br 147
closed0_159
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000000000000001, 0x700010030c5059240111460000000000000000000) :=
(br 64
(k 5 7 0x2e62b48388902d28c18c2a9910448aa3b58133243911)
closed0_167)

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000000000000001, 0x700010030c5059240111420000000000000000000) :=
(br 78
closed0_157
closed0_168)

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x200000000000000000000440000210004000040100000000000000000001, 0x700010030c5059240101420000000000000000000) :=
(br 88
(k 5 11 0xc629cc294f16d2be4bc7490727247d1b041caf30c88a6e19e718bb)
closed0_169)

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x200000000000000000000440000210004002040000000000000000000001, 0x10000000100708090030c5059248101520000000000000000000) :=
(br 85
(k 4 7 0x23e4ac7391123218c41d3f)
(k 5 11 0x9d91911f1f639cb10c64451b0c0a3ea988391f11154c9da8e2224ac7393b16641c9d15f23e51d01))

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x200000000000000000000440000210004002040000000000000000000001, 0x10000000100708090030c5059240101520000000000000000000) :=
(br 99
(k 4 5 0x10122211b51d4b20e322444db)
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x200000000000000000000440000210004002040000000000000000000001, 0x100708090030c5059240101520000000000000000000) :=
(br 204
(k 4 6 0x11b2aa5e452cc70552f2558b3)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x200000000000000000000440000210004002040000000000000000000001, 0x708090030c5059240101520000000000000000000) :=
(br 172
(k 5 11 0x2564cc659192a68f8e711f25646473b0211f2ac878cb2c40f33228f90e1dc588e720447cad9551f639d3f)
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x200000000000000000000440000210004002040000000000000000000001, 0x708010030c5059240101520000000000000000000) :=
(br 147
(k 5 11 0x534a4847d071ce18c678bf2c4888b308e1752b22b51f0c644553)
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x200000000000000000000440000210004002040000000000000000000001, 0x700010030c5059240101520000000000000000000) :=
(br 155
(k 5 12 0x29aac849cf320e4ecb29552968088090f29a4acb123624e8888d91111158d47)
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x200000000000000000000440010210004000040000000000000000000001, 0x40700010030c5059242121520000000000000000000) :=
(br 166
(k 2 2 0x53c51d27)
(k 5 11 0x14f20e4ac4ac6b15b26e53c3c93949c1d29d9a92ca6048e8ba9f6264af052d8b474749392446555d))

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x200000000000000000000440010210004000040000000000000000000001, 0x700010030c5059242121520000000000000000000) :=
(br 170
(k 4 6 0x18e7d89915323610491101126578d5)
closed0_177)

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x200000000000000000000440010210004000040000000000000000000001, 0x700010030c5059242101520000000000000000000) :=
(br 89
(k 0 0 0x0)
closed0_178)

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x200000000000000000000440000210004000050000000000000000000001, 0x700010130c5059242101520000000000000000000) :=
(br 147
(k 4 10 0x23e23e718912a66798b1d22fc4c8fb)
(k 5 9 0x1372fca389d19e38c3ec74a7619646c54d3917e12b46c518af18c8c86793238d1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x200000000000000000000440000210004000040001000000000000000001, 0x700015130c5059242111520010000000000000000) :=
(br 147
(k 5 13 0x3cc6792b20e0db47c748fb1ce2cc7b13e26433c958f3132558bf0ac9122b4b290735413e2649798e2fd01)
(k 5 14 0xb598e4e45590747c9192b0a69552728f8f719e4ac55b224049b8238e918c2a64dd0f2029d91b))

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x200000000000000000000440000210004000040001000000000000000001, 0x700011130c5059242111520010000000000000000) :=
(br 142
(k 5 9 0x328db20e568cb0632643b4b28ad063264ab16b2563cc9c8e62f249c7d92f2ca4ad1b)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x200000000000000000000440000210004000040001000000000000000001, 0x700010130c5059242111520010000000000000000) :=
(br 140
(k 4 7 0xc71d210f31ca9a9a19e9d91b0ab02f31d1d)
closed0_182)

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x200000000000000000000440000210004000040000000000000000000001, 0x700010130c5059242111520010000000000000000) :=
(br 72
closed0_183
(k 5 9 0xcf11232c23a4c8a7126638638cb23a5e4749562749b89b92711d0aa464c713a2ac87))

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x200000000000000000000440000210004000040000000000000000000001, 0x700010130c5059242111520000000000000000000) :=
(br 64
(k 4 6 0x2b23545fa4e46431c438f32a638d81)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x200000000000000000000440000210004000040000000000000000000001, 0x700010130c5059242101520000000000000000000) :=
(br 88
closed0_180
closed0_185)

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x200000000000000000000440000210004000040000000000000000000001, 0x700010030c5059242101520000000000000000000) :=
(br 136
closed0_179
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x200000000000000000001040000210004000040400000000000000000001, 0x704010010c5059240101020000000000000000000) :=
(br 42
(k 5 10 0x224588f61da6a89f08910e5f86180bd7524a354af0c322c598e323c1a22ac4790e54c7193708a2cca3)
(k 4 8 0x404978b12562562fc6d90e494202575532b29b8e3))

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x200000000000000000000048000210004000040400000000000000000001, 0x71d010010c5059240101030000000000000000000) :=
(br 159
(k 4 6 0x838889aa3cc1c6808c313e3cc8f)
(k 5 10 0x3ed7924a4448082f6718ed0a31193548895d56da715b54c4651b4ec1b630d7911f54c638e325e35547))

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x200000000000000000000048000210004000040400000000000000000001, 0x715010010c5059240101030000000000000000000) :=
(br 155
(k 5 8 0x276444a78465112563cc6d9a106a9e623c3556d28559)
closed0_189)

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x200000000000000000000048000210004000040400000000000000000001, 0x714010010c5059240101030000000000000000000) :=
(br 152
(k 4 8 0x2364dc9f8a3574b6836d4f27e236478a328e5b463)
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x200000000000000000002040002210004000040400000000000000000001, 0x2000714090010c50592421310f0000000000000000000) :=
(br 151
(k 2 3 0x4dc80911)
(k 5 15 0x928d511e7b911232404878f30f34dcbf1252f24648093122221c498c756c3cd2b1c61e64453f))

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x200000000000000000002040002210004000040400000000000000000001, 0x2000714090010c5059242131070000000000000000000) :=
(br 79
(k 3 6 0x9b8f725e444798bb)
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x200000000000000000002040002210004000040400000000000000000001, 0x2000714090010c5059242111070000000000000000000) :=
(br 89
(k 2 3 0x4dc4f90f)
closed0_193)

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x200000000000000000000040002210004000040400000000000000000001, 0x2000714090010c5059242111070000000000000000000) :=
(br 157
closed0_194
(k 5 9 0x1265197e31c3d8508731a24788b93e2ac17e658731b63dc3dca30f646c63))

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x200000000000000000000040002210004000040400000000000000000001, 0x2000714090010c5059240111070000000000000000000) :=
(br 97
(k 5 10 0x450729b8ab18e0722846a8bb20243c958f34ec31d31)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x200000000000000000000040002210004000040400000000000000000001, 0x2000714090010c5059240101070000000000000000000) :=
(br 88
(k 4 7 0x9299523631a620e40f723cbf0bf30d3b)
closed0_196)

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x200000000000000000000040002210004000040400000000000000000001, 0x2000714090010c5059240101030000000000000000000) :=
(br 78
(k 5 9 0x8d86b1372224947990123c598bb85d8a34ec3988d8c69886391b2623ccc3)
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x200000000000000000000040002210004000040400000000000000000001, 0x714090010c5059240101030000000000000000000) :=
(br 177
(k 4 7 0x1312764fc30ccb25e26232c8f8c310e27d47)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x200000000000000000002040000210004000040400000000000000000001, 0x400715094030c5059240121030800000000000000000) :=
(br 188
(k 5 9 0x22218e2fcada0e564405370c727c9f836c71a0e31c2b2719014dc59)
(k 4 7 0x41c9b8a722e2fc9f8ac8c71b640459))

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x400715094030c5059240121030800000000000000000) :=
(br 157
closed0_200
(k 5 7 0xa9a3e4048886a95b20251c54ca38cb14718d650bf1472d63551f564c3))

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x400715090030c5059240121030800000000000000000) :=
(br 142
(k 5 9 0x63a0e3cc248358f318c14b32c519c63cca981798e44575)
closed0_201)

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x400715090030c5059240121030000000000000000000) :=
(br 71
(k 5 10 0x31d3b1e6564d10a796d184b10718f34ec6191113b1866555908730ab688524418e3545fa7621c81)
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x400715090030c5059240101030000000000000000000) :=
(br 89
(k 3 4 0x14f276276ac91b)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x715090030c5059240101030000000000000000000) :=
(br 174
(k 3 7 0x444658b124a51cb18bb)
closed0_204)

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x714090030c5059240101030000000000000000000) :=
(br 152
(k 4 9 0x44446c7baea2ec16230c4794b17e8891b0f728c63)
closed0_205)

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x714090010c5059240101030000000000000000000) :=
(br 133
closed0_199
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x200000000000000000000040000210004000040400000000000000000001, 0x714010010c5059240101030000000000000000000) :=
(br 147
closed0_191
closed0_207)

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x200000000000000200000040002210004000040000000000000000000001, 0x120704010010c5079240103420000000000000000000) :=
(br 78
(k 5 11 0x19e3544f8c3049527262a494b27e4bc7997e18e5392b)
(k 5 13 0x20c798db0c71b64948890e4ac11724e8d8f32fc958cb0e631c3589f30c2fc538db1960f627c428c331d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x200000000000000200000040002210004000040000000000000000000001, 0x120704010010c5079240101420000000000000000000) :=
(br 85
(k 4 7 0x14d31ca592f0c327c9d92b)
closed0_209)

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x200000000000000200000040002210004000040000000000000000000001, 0x120704010010c5059240101420000000000000000000) :=
(br 113
(k 3 5 0x51c9f83d8c749c9789f)
closed0_210)

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x200000000000000200000040002210004000040000000000000000000001, 0x100704010010c5059240101420000000000000000000) :=
(br 169
(k 4 9 0x20249452c588bf1b64fd312223cc52487)
closed0_211)

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x200000000000000200000040002210004000040000000000000000000001, 0x704010010c5059240101420000000000000000000) :=
(br 172
(k 5 8 0x6191905f9864bd8b276222354438f354c9589389f2764bce3)
closed0_212)

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x200000000000000000000048002210004000040000080000000000000001, 0x2000704210011c5059240111420000000000000000000) :=
(br 80
(k 4 8 0x8f88f1ee4946194622c43cc7)
(k 5 9 0x18e30c1da448639a28f88f91126e538524ac88f634bf106222494a3ab6322444b3))

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x200000000000000000000048002210004000040000080000000000000001, 0x2000704210011c5059240101420000000000000000000) :=
(br 88
(k 3 7 0x15933d1f2ce2ac9b8c3)
closed0_214)

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x200000000000000000000048002210004000040000080000000000000001, 0x2000704210010c5059240101420000000000000000000) :=
(br 128
(k 4 8 0x2a64ec6797527e3cca392f)
closed0_215)

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x200000000000000000000048002210004000040000080000000000000001, 0x2000704010010c5059240101420000000000000000000) :=
(br 149
(k 2 3 0x30c5f8cf)
closed0_216)

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x200000000000000000000040002210004000040000080000000000000001, 0x2000704010010c5059240101420000000000000000000) :=
(br 147
closed0_217
(k 5 10 0x6791b18e2fc23c658b31421e628c479171960a367d254dc55857d1931d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x200000000000000000000040002210004002040000000000000000000001, 0x2000704090010c50592481034e0080000000000000000) :=
(br 163
(k 0 0 0x0)
(k 5 11 0x2fca588b8474dc28c59c494a59491665fa6e33d5909b94b2fc6794d1da14b4dd59045a6ead89babe4fd3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x200000000000000000000040002210004002040000000000000000000001, 0x2000704010010c50592481034e0080000000000000000) :=
(br 147
(k 5 12 0x4dc51c5323c9585709b91b2624acbf16647c8b09e0ad24a3cc8f1ac5d84049b8d55248895927e13c77)
closed0_219)

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x200000000000000000000040002210004002040000000000000000000001, 0x2000704010010c50592481034a0080000000000000000) :=
(br 78
(k 5 9 0x2b49123e4586b17693856811e518ae5fa6e2ce47d47)
closed0_220)

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x200000000000000000000040002210004002040000000000000000000001, 0x2000704010010c5059248103420080000000000000000) :=
(br 79
(k 5 12 0x17e4444447724a49c1025f90f28c1e628cb8931564569471b63a8ed0471661cc5694927443d2b)
closed0_221)

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x200000000000000000000040002210004002040000000000000000000001, 0x2000704010010c5059248101420080000000000000000) :=
(br 85
(k 3 6 0x3cc958a324e4f8b1)
closed0_222)

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x200000000000000000000040002210004002040000000000000000000001, 0x2000704010010c5059240101420080000000000000000) :=
(br 99
(k 5 12 0xa686304fa6e9d8ab1b62ca06b13a478ab1262cc80a962646da320d556489)
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x200000000000000000000048002210004000040000000000000000000001, 0x6000704010010c5059642101420280000000000000000) :=
(br 99
(k 5 9 0x4fa4a444568888ad034428db2da11e2645692f1b62155d)
(k 5 14 0x23e29cbb2b64ac279370ee27c2b44c8b326e5f89d0f72562f44f95611f46c9b89f36c494e3))

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x200000000000000000000048002210004000040000000000000000000001, 0x2000704010010c5059642101420280000000000000000) :=
(br 178
(k 5 12 0x7b8db5349f94714d276404b592517e4fd791e656431c5d92b19e88923)
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x200000000000000000000048002210004000040000000000000000000001, 0x2000704010010c5059242101420280000000000000000) :=
(br 106
(k 2 2 0x718bf)
closed0_226)

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x200000000000000000000048002210004000040000000000000000000001, 0x2000704010010c5059242101420080000000000000000) :=
(br 69
(k 4 12 0x678472fc9593715a344558bd1aa36c534e3)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x200000000000000000000040002210004000040000000000000000000001, 0x2000704090010c50592421014200c0000000000000000) :=
(br 101
(k 4 6 0x17a31c6d8d49560e32c4558cf23c12cbf)
(k 5 10 0x15611e2ca554ad33a5348fa3619e26e36c678aa51d1103999e2ac5e89b93e48c8891f49420577))

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x200000000000000000000040002210004000040000000000000000000001, 0x2000704090010c5059242101420080000000000000000) :=
(br 66
(k 4 4 0xcf13f3dc32c5692a25638c63)
closed0_229)

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x200000000000000000000040002210004000040000000000000000000001, 0x2000704010010c5059242101420080000000000000000) :=
(br 147
closed0_228
closed0_230)

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x200000000000000000000040002210004000040000000000000000000001, 0x2000704010010c5059240101420080000000000000000) :=
(br 97
closed0_224
closed0_231)

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x200000000000000000000140100210004000040001000000000000000001, 0x704010030c5059260101420000000000000000000) :=
(br 71
(k 4 6 0x22231c5e9330bd1562b4af0ab18633d1b)
(k 5 11 0x31c559d210204a274631652f2ca95a0ee2b47493b22229c318cf067ad629a6d9112bd1b0c71c630c85))

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x200000000000000000000140100210004000040000000000000000000001, 0x704010030c5059260101421000000000000000000) :=
(br 97
(k 4 10 0x639590e945c8785da4e4dca393316219e2fc63)
(k 5 8 0x2142f4e90c710a27471a9a222478678e328c4ac678db15a4451b))

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x200000000000000000000140100210004000040000000000000000000001, 0x704010030c5059260101420000000000000000000) :=
(br 72
closed0_233
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x200000000000000000000140100210004000040000000000000000000001, 0x704010030c5059240101420000000000000000000) :=
(br 101
(k 5 13 0x11b16321e11c5f8ad594910c326e20c429462364a8718cf2365d48f23a1712449b88f14e558c7)
closed0_235)

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x200000000000000000000040100210004000440001000000000000000001, 0x705090030c5059240121420800000000000000000) :=
(br 157
(k 3 5 0x1071c6264428bf)
(k 5 9 0x8f88f97e59c688af0cf23a2c4830c716717e33c8f8ea1641691219e0ba6191d22238c95))

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x200000000000000000000040100210004000440001000000000000000001, 0x705090030c5059240121420000000000000000000) :=
(br 71
(k 4 5 0x1112b218c564798a6a225b4af)
closed0_237)

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x200000000000000000000040100210004000440001000000000000000001, 0x705090030c5059240101420000000000000000000) :=
(br 89
(k 3 6 0x2acf3236494a6911)
closed0_238)

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x200000000000000000000040100210004000440001000000000000000001, 0x705010030c5059240101420000000000000000000) :=
(br 147
(k 3 5 0x4fc8894708f962ac8d1)
closed0_239)

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x200000000000000000000040100210004000440000000000000000000001, 0x705010030c5059240101421080010000000000000) :=
(br 97
(k 4 12 0x2a96d23c658f2664558952c40c6b28b126459889)
(k 5 12 0x1e458862d255648d8b32da354749110588f21654d13216253489))

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x200000000000000000000040100210004000440000000000000000000001, 0x705010030c5059240101421080000000000000000) :=
(br 52
(k 0 0 0x0)
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x200000000000000000000040100210004000440000000000000000000001, 0x705010030c5059240101421000000000000000000) :=
(br 67
(k 5 12 0x18123a19e3dc8f8cb18e2ccc08e9092ac833c61aa62229b8cb18e4754706891d18e3c85893222493)
closed0_242)

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x200000000000000000000040100210004000440000000000000000000001, 0x705010030c5059240101420000000000000000000) :=
(br 72
closed0_240
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x200000000000000000000040100210004000050000800000000000000001, 0x725010030c5059240501420000000000000000000) :=
(br 147
(k 5 11 0x33c5f83c93a32aa69373160cf534a496d28e8d833c9110e5b4ac89f1e6558d10a3986578e3)
(k 4 7 0x8b8ab1e665907057a662ac5d8cf13751cc3))

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x40508725010030c5159240501420800000000000000000) :=
(br 67
(k 4 7 0x18f28e8f8c79950344c9251470cf53511)
(k 5 9 0x23e29c7198b47449cbc849c9f96313ea6a3e29a5949296359c23a658bf26491))

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x40108725010030c5159240501420800000000000000000) :=
(br 174
(k 3 6 0x2222645f9226f527)
closed0_246)

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x40100725010030c5159240501420800000000000000000) :=
(br 167
(k 4 8 0xa9840565362524ae9228f937)
closed0_247)

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x40000725010030c5159240501420800000000000000000) :=
(br 172
(k 4 7 0x1c64898b0ba9e61964dc93a9a8f9671531334dd11)
closed0_248)

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x725010030c5159240501420800000000000000000) :=
(br 182
(k 4 6 0x13f0af47c3cc1958c22937)
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x725010030c5059240501420800000000000000000) :=
(br 116
(k 4 8 0x911472b21945d98649ccc89d)
closed0_250)

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x725010030c5059240501420000000000000000000) :=
(br 71
closed0_245
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x200000000000000000000040100210004000050000000000000000000001, 0x705010030c5059240501420000000000000000000) :=
(br 157
(k 5 9 0x3d91d08f2bc56c6190122253471aa60c620e59c718af29e478e946c11e618e317e40537)
closed0_252)

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x200000000000000000000040500210004000040000000000000000000001, 0x705010130c5059248531420000000000000000000) :=
(br 85
(k 5 10 0x448c347c8085d93e1963b8d10c60f628ce306d8cf1866f442a3e38d53)
(k 4 6 0x688cb1222e214947cf320238d53))

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x200000000000000000000040500210004000040000000000000000000001, 0x705010130c5059240531420000000000000000000) :=
(br 99
(k 4 11 0x29207b94b1a2839b113248971196a6901)
closed0_254)

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x200000000000000000000040500210004000040000000000000000000001, 0x705010030c5059240531420000000000000000000) :=
(br 136
(k 4 7 0x4cc5d9791560a754cbc8ab564a68cf)
closed0_255)

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x200000000000000000000040500210004000040000000000000000000001, 0x705010030c5059240511420000000000000000000) :=
(br 89
(k 2 2 0x638e3)
closed0_256)

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x200000000000000010000040100210004000040001000000000000000001, 0x4000705014030c5059240511420000000000000000000) :=
(br 68
(k 4 5 0xda867a761260e44e9861e63a527)
(k 5 9 0x49c8f8c34dc9d80e4888c31346598e54c5343a8d1067a9a5752527449ce3))

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x200000000000000010000040100210004000040001000000000000000001, 0x705014030c5059240511420000000000000000000) :=
(br 178
(k 5 10 0x748678798d151cb9a9e1262749286319e2ec4dd3b13723e32d4730c4449b8d11e647d27)
closed0_258)

set_option maxHeartbeats 8000000 in
private theorem closed0_260 : ClosedState 0 238 (0x200000000000000000000048100210004000040001000000000000000001, 0x100705014030c5059240511420000000000000000000) :=
(br 109
(k 4 10 0xb18f320c87a9a54c390ad0ba18c2a94934474911)
(k 5 11 0x951ee2fc8093b15617e594a68e94446883dd0716b222418445650c215a4449d2544c9021d2a3949))

set_option maxHeartbeats 8000000 in
private theorem closed0_261 : ClosedState 0 238 (0x200000000000000000000040100210004000040001000000000000000001, 0x100705094030c5059240511420000000000000000000) :=
(br 97
(k 5 11 0x74aa646c9328e28e41d6b09f2ec318a594922259d0124a23651c5992b26e4cd3b)
(k 5 12 0x19e51c809112968d84f8cb1b6638458db54c31c8f0931b63446796d2aca48808b30cf56c998e917e38d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_262 : ClosedState 0 238 (0x200000000000000000000040100210004000040001000000000000000001, 0x100705014030c5059240511420000000000000000000) :=
(br 147
closed0_260
closed0_261)

set_option maxHeartbeats 8000000 in
private theorem closed0_263 : ClosedState 0 238 (0x200000000000000000000040100210004000040001000000000000000001, 0x705014030c5059240511420000000000000000000) :=
(br 172
closed0_259
closed0_262)

set_option maxHeartbeats 8000000 in
private theorem closed0_264 : ClosedState 0 238 (0x200000000000000010000040100210004000040000000000000000000001, 0x705014030c5159240511421100000000000000000) :=
(br 78
(k 4 9 0x1a20530f631c51902618592e21aa164af)
(k 5 8 0x3021a4c88d1204166888e31e4d088f85ac9298b23e3c95e30d65))

set_option maxHeartbeats 8000000 in
private theorem closed0_265 : ClosedState 0 238 (0x200000000000000010000040100210004000040000000000000000000001, 0x705014030c5059240511421100000000000000000) :=
(br 116
(k 0 0 0x0)
closed0_264)

set_option maxHeartbeats 8000000 in
private theorem closed0_266 : ClosedState 0 238 (0x200000000000000010000040100210004000040000000000000000000001, 0x705014030c5059240511421000000000000000000) :=
(br 68
(k 3 5 0x499461a44a89d)
closed0_265)

set_option maxHeartbeats 8000000 in
private theorem closed0_267 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x100705014030c5059240511431110010000000000000) :=
(br 104
(k 5 7 0xf251c8884e86a8db18418e53d6d1ec164ab07924caf)
(k 5 10 0x30c9d9270cf2222765b42296313a254c306791151c870f324d01))

set_option maxHeartbeats 8000000 in
private theorem closed0_268 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x100705014030c5059240511431010010000000000000) :=
(br 68
(k 4 7 0xc59991471247515420885)
closed0_267)

set_option maxHeartbeats 8000000 in
private theorem closed0_269 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x100705014030c5059240511421010010000000000000) :=
(br 76
(k 2 2 0x4ed01)
closed0_268)

set_option maxHeartbeats 8000000 in
private theorem closed0_270 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x100705014030c5059240511421010000000000000000) :=
(br 52
(k 4 6 0xbb2664ec2ec998cf132358b3)
closed0_269)

set_option maxHeartbeats 8000000 in
private theorem closed0_271 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x100705014030c5059240511421000000000000000000) :=
(br 64
(k 5 8 0x2da688f723e17508e4dd1f15317618d3b15b28e604b1a224ccc3)
closed0_270)

set_option maxHeartbeats 8000000 in
private theorem closed0_272 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x705014030c5059240511421000000000000000000) :=
(br 172
closed0_266
closed0_271)

set_option maxHeartbeats 8000000 in
private theorem closed0_273 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x705014030c5059240511420000000000000000000) :=
(br 72
closed0_263
closed0_272)

set_option maxHeartbeats 8000000 in
private theorem closed0_274 : ClosedState 0 238 (0x200000000000000000000040100210004000040000000000000000000001, 0x705010030c5059240511420000000000000000000) :=
(br 142
closed0_257
closed0_273)

set_option maxHeartbeats 8000000 in
private theorem closed0_275 : ClosedState 0 238 (0x200000000000000000000040000210004000040010000000000000000001, 0x704011030c5059240101420000010000000000000) :=
(br 72
(k 5 9 0x51c438811da31c678d504ed6528ebc9491023541d0c325e36c588d51ee2f463)
(k 5 9 0x3b4491075243c8a129a4e4588bc9390fb52417e248a162463))

set_option maxHeartbeats 8000000 in
private theorem closed0_276 : ClosedState 0 238 (0x200000000000000000000040000210004000040010000000000000000001, 0x704011030c5059240101420000000000000000000) :=
(br 52
(k 0 0 0x0)
closed0_275)

set_option maxHeartbeats 8000000 in
private theorem closed0_277 : ClosedState 0 238 (0x200000000000000000000040000210004002040040000000000000000001, 0x70c011030c5059240101430000000000000000000) :=
(br 99
(k 4 9 0x7d91b2b46a90714223cac8b3)
(k 5 12 0x9147c76a925949db2244422c8d953284524c8a021b62545988917e12236c5f88e18d7914d0bf54d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_278 : ClosedState 0 238 (0x200000000000000000000040000210004002040040000000000000000001, 0x704011030c5059240101430000000000000000000) :=
(br 155
(k 4 7 0x18e889012927691f10108e53531)
closed0_277)

set_option maxHeartbeats 8000000 in
private theorem closed0_279 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x2070c011030c5059248103470010000000000000000) :=
(br 106
(k 4 6 0x9c89ca22142d094711b122a4833c8391f28489)
(k 5 11 0x35a1e44047d88e5786317639c5accf0af2cc56ca694908720e2b49d94d154889310c6478bf))

set_option maxHeartbeats 8000000 in
private theorem closed0_280 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x70c011030c5059248103470010000000000000000) :=
(br 169
(k 4 9 0x2c6a497e254508ad2e64c51f)
closed0_279)

set_option maxHeartbeats 8000000 in
private theorem closed0_281 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x70c011030c5059248103470000000000000000000) :=
(br 64
(k 5 8 0x1650c25643a8891492a62fcb114d23a4eca39115e454c7691127e51d31)
closed0_280)

set_option maxHeartbeats 8000000 in
private theorem closed0_282 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x70c011030c5059240103470000000000000000000) :=
(br 99
(k 5 11 0xac88091f2b23b5491a151ca983b444922a69110988a1202748db11c3b463)
closed0_281)

set_option maxHeartbeats 8000000 in
private theorem closed0_283 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x70c011030c5059240101470000000000000000000) :=
(br 85
(k 4 8 0x1dc478b32922226a9010ad2e6a98c7)
closed0_282)

set_option maxHeartbeats 8000000 in
private theorem closed0_284 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x704011030c5059240101470000000000000000000) :=
(br 155
(k 5 11 0x1071d222ced011d596849890147c41c2c45093125646c8b0b12628f89da025755b10122236cc7)
closed0_283)

set_option maxHeartbeats 8000000 in
private theorem closed0_285 : ClosedState 0 238 (0x200000000000000000000040000210004002040000000000000000000001, 0x704011030c5059240101430000000000000000000) :=
(br 78
closed0_278
closed0_284)

set_option maxHeartbeats 8000000 in
private theorem closed0_286 : ClosedState 0 238 (0x200000000000000000000040000210004000050000000000000000000001, 0x70c011030c5059242103470090000000000000000) :=
(br 72
(k 5 15 0x10f2ec578a70c8a9a224b69490ca5e46d8770fb18c53a362fcb185745f8cf23ce3)
(k 5 9 0xe72244a8530ee14e20c630cf1ce718bf11b17e38c8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_287 : ClosedState 0 238 (0x200000000000000000000040000210004000050000000000000000000001, 0x70c011030c5059242103470010000000000000000) :=
(br 67
(k 5 11 0x3dcbb17e33c22248cbb11628ca699129219e39c918c63b51b)
closed0_286)

set_option maxHeartbeats 8000000 in
private theorem closed0_288 : ClosedState 0 238 (0x200000000000000000000040000210004000050000000000000000000001, 0x70c011030c5059242103470000000000000000000) :=
(br 64
(k 4 5 0x29c8d91d17e13e23638ccf0872fc91)
closed0_287)

set_option maxHeartbeats 8000000 in
private theorem closed0_289 : ClosedState 0 238 (0x200000000000000000000040000210004000050000000000000000000001, 0x70c011030c5059242103430000000000000000000) :=
(br 78
(k 5 9 0x19e2fc688678c623e4041ec870d12bc11e2a91628d5309138c1ec7486d8cf24531)
closed0_288)

set_option maxHeartbeats 8000000 in
private theorem closed0_290 : ClosedState 0 238 (0x200000000000000000000040000210004000050000000000000000000001, 0x70c011030c5059242101430000000000000000000) :=
(br 85
(k 5 9 0x3b8bd11e1063d8951e636c1021954d1112463d8db2443b4808f70f646c87)
closed0_289)

set_option maxHeartbeats 8000000 in
private theorem closed0_291 : ClosedState 0 238 (0x200000000000000000000040000210004000050000000000000000000001, 0x704011030c5059242101430000000000000000000) :=
(br 155
(k 4 10 0x46cbf17a27ce71b62ac3d8e31011c636ca3)
closed0_290)

set_option maxHeartbeats 8000000 in
private theorem closed0_292 : ClosedState 0 238 (0x200000000000000000000040000210004000440000000000000000000001, 0x705011030c5059242111530000010000000000000) :=
(br 72
(k 4 11 0x404798ed112744ac92510a354d0911)
(k 5 9 0x6aaca214d13123a480889018c7910a444d11d24042b29c91d22487))

set_option maxHeartbeats 8000000 in
private theorem closed0_293 : ClosedState 0 238 (0x200000000000000000000040000210004000440000000000000000000001, 0x705011030c5059242111430000010000000000000) :=
(br 80
(k 4 10 0xac880a5e3dc272564a311631c448ed1f63dc87)
closed0_292)

set_option maxHeartbeats 8000000 in
private theorem closed0_294 : ClosedState 0 238 (0x200000000000000000000040000210004000440000000000000000000001, 0x705011030c5059242111430000000000000000000) :=
(br 52
(k 2 2 0xac8e9)
closed0_293)

set_option maxHeartbeats 8000000 in
private theorem closed0_295 : ClosedState 0 238 (0x200000000000000000000040000210004000440000000000000000000001, 0x704011030c5059242111430000000000000000000) :=
(br 152
(k 5 7 0x2ea1a214e38c678f2da825688ab22fc5645f85a48865)
closed0_294)

set_option maxHeartbeats 8000000 in
private theorem closed0_296 : ClosedState 0 238 (0x200000000000000000000040400210004000040000000000000000000001, 0x704011030c5059242513430000000000000000000) :=
(br 79
(k 2 3 0x10a445a7)
(k 5 10 0x4ac538b31b634410a22c4887b33c689c654c2028d8e31465f80c648b2244415e8390111f21ccf11139cc7))

set_option maxHeartbeats 8000000 in
private theorem closed0_297 : ClosedState 0 238 (0x200000000000000000000040400210004000040000000000000000000001, 0x704011030c5059242511430000000000000000000) :=
(br 85
(k 4 6 0x2364899e12221cc71a21a233ca3)
closed0_296)

set_option maxHeartbeats 8000000 in
private theorem closed0_298 : ClosedState 0 238 (0x200000000000000000000040000210004000040100000000000000000001, 0x704015030c505934a7114b0010000000000000000) :=
(br 106
(k 4 7 0x11f0c24e47195e23e3ec6788f1c6518b3)
(k 5 9 0x2be5cc318a6a560b321c318a70ec36c4887b38c38c8f0438910f65788b2224e90f))

set_option maxHeartbeats 8000000 in
private theorem closed0_299 : ClosedState 0 238 (0x200000000000000000000040000210004000040100000000000000000001, 0x704015030c50593427114b0010000000000000000) :=
(br 99
(k 3 4 0x20ccf11f2024bc87)
closed0_298)

set_option maxHeartbeats 8000000 in
private theorem closed0_300 : ClosedState 0 238 (0x200000000000000000000040000210004000040100000000000000000001, 0x704015030c50592427114b0010000000000000000) :=
(br 104
(k 3 5 0x3545988fa6e23c2ccc7)
closed0_299)

set_option maxHeartbeats 8000000 in
private theorem closed0_301 : ClosedState 0 238 (0x200000000000000000000040000210004000040100000000000000000001, 0x704015030c50592427114b0000000000000000000) :=
(br 64
(k 1 1 0xed)
closed0_300)

set_option maxHeartbeats 8000000 in
private theorem closed0_302 : ClosedState 0 238 (0x200000000000000000000040000210004000040100000000000000000001, 0x704015030c5059242711430000000000000000000) :=
(br 79
(k 3 4 0x6308331c9b881)
closed0_301)

set_option maxHeartbeats 8000000 in
private theorem closed0_303 : ClosedState 0 238 (0x200000000000000000000040000210004000040100000000000000000001, 0x704015030c5059242511430000000000000000000) :=
(br 93
(k 3 5 0x8e18ccf07510a4f8e3)
closed0_302)

set_option maxHeartbeats 8000000 in
private theorem closed0_304 : ClosedState 0 238 (0x200000000000000000000040000210004000040001010000000000000001, 0x705015130c5059242511530000000000000000000) :=
(br 104
(k 4 8 0x8716629c418db0d55945588b)
(k 5 9 0x31c3181b63da9a2a9655e46a80e8690722364946a8aa0649d11b2ba594ed))

set_option maxHeartbeats 8000000 in
private theorem closed0_305 : ClosedState 0 238 (0x200000000000000000000040000210004000040001010000000000000001, 0x705015030c5059242511530000000000000000000) :=
(br 136
(k 3 4 0x26e41c5f8b3)
closed0_304)

set_option maxHeartbeats 8000000 in
private theorem closed0_306 : ClosedState 0 238 (0x200000000000000000000040000210004000040000010000000000000001, 0x705015030c5059242511530000000000000000000) :=
(br 72
closed0_305
(k 4 5 0x5511f2caac82ec550d62cd11))

set_option maxHeartbeats 8000000 in
private theorem closed0_307 : ClosedState 0 238 (0x200000000000000000000040000210004000040000100000000000000001, 0x705015030c5059242511530010410000000000000) :=
(br 67
(k 5 8 0x595531aa18e12cd1047cc719e404913b42fc688ab48c354d391b3423b547)
(k 5 11 0x564a38ed1aa2549107b99e39c539011a22b29792318e20215928cd10ee1ec918c72bcab))

set_option maxHeartbeats 8000000 in
private theorem closed0_308 : ClosedState 0 238 (0x200000000000000000000040000210004000040000100000000000000001, 0x705015030c5059242511530010010000000000000) :=
(br 58
(k 4 5 0x1472cab68ed0871563b549)
closed0_307)

set_option maxHeartbeats 8000000 in
private theorem closed0_309 : ClosedState 0 238 (0x200000000000000000000040000210004000040000100000000000000001, 0x705015030c5059242511530010000000000000000) :=
(br 52
(k 4 7 0x5d8d506a9ee254ab0ed21ca48bf)
closed0_308)

set_option maxHeartbeats 8000000 in
private theorem closed0_310 : ClosedState 0 238 (0x200000000000000010000040000210004000040000000000000000000001, 0x70d015030c5079242511530110000000000000000) :=
(br 169
(k 4 7 0x12513a17524a8f92f27268911)
(k 5 9 0x8fb224892f1da4441e47484592b1e62ac7d92210f23c2acd12464447486969cd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_311 : ClosedState 0 238 (0x200000000000000010000040000210004000040000000000000000000001, 0x70d015030c5059242511530110000000000000000) :=
(br 113
(k 3 4 0x638f61d491)
closed0_310)

set_option maxHeartbeats 8000000 in
private theorem closed0_312 : ClosedState 0 238 (0x200000000000000010000040000210004000040000000000000000000001, 0x705015030c5059242511530110000000000000000) :=
(br 155
(k 3 6 0x6d8c71a238c7b9a1)
closed0_311)

set_option maxHeartbeats 8000000 in
private theorem closed0_313 : ClosedState 0 238 (0x200000000000000000000040000210004000040001000000000000000001, 0x100705015030c50593425135b0110000000000000000) :=
(br 95
(k 3 4 0x1231b643847)
(k 5 14 0x888ed041c8f25e2cc88a3654c8f876ace38ccf02f2a68631ec7b8cf524769392225943a9b6222524d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_314 : ClosedState 0 238 (0x200000000000000000000040000210004000040001000000000000000001, 0x100705015030c50592425135b0110000000000000000) :=
(br 104
(k 3 5 0x6d86d8d5524bc937)
closed0_313)

set_option maxHeartbeats 8000000 in
private theorem closed0_315 : ClosedState 0 238 (0x200000000000000000000040000210004000040001000000000000000001, 0x100705015030c50592425115b0110000000000000000) :=
(br 85
(k 5 12 0x6395d2ca3449b92553436d390d50c6a492302aace888808db22238d2f)
closed0_314)

set_option maxHeartbeats 8000000 in
private theorem closed0_316 : ClosedState 0 238 (0x200000000000000000000040000210004000040001000000000000000001, 0x100705015030c5059242511530110000000000000000) :=
(br 79
(k 5 12 0x9798b1aa52462d0126e444538b312a36c0d62cdb52924dcbf)
closed0_315)

set_option maxHeartbeats 8000000 in
private theorem closed0_317 : ClosedState 0 238 (0x200000000000000000000040000210004000040000000000000000000001, 0x100705015030c5059242511530110000000000000000) :=
(br 72
closed0_316
(k 5 9 0x9f5b4888691e4254809a20d11aa684c8a9253433c51cd15b4124bc9a91a487))

set_option maxHeartbeats 8000000 in
private theorem closed0_318 : ClosedState 0 238 (0x200000000000000000000040000210004000040000000000000000000001, 0x705015030c5059242511530110000000000000000) :=
(br 172
closed0_312
closed0_317)

set_option maxHeartbeats 8000000 in
private theorem closed0_319 : ClosedState 0 238 (0x200000000000000000000040000210004000040000000000000000000001, 0x705015030c5059242511530010000000000000000) :=
(br 68
closed0_309
closed0_318)

set_option maxHeartbeats 8000000 in
private theorem closed0_320 : ClosedState 0 238 (0x200000000000000000000040000210004000040000000000000000000001, 0x705015030c5059242511530000000000000000000) :=
(br 64
closed0_306
closed0_319)

set_option maxHeartbeats 8000000 in
private theorem closed0_321 : ClosedState 0 238 (0x200000000000000000000040000210004000040000000000000000000001, 0x704015030c5059242511530000000000000000000) :=
(br 152
(k 5 13 0x6d829c4e8a62b44289513e11ccf1563445f82ec7b06d98e4f8d10c72ac36c1ec46c5f88ea986333c91)
closed0_320)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000040000210004000040000000000000000000001, 0x10010c5059240001020000000000000000000) :=
(br 160
(br 161
closed0_5
(br 154
closed0_12
(br 133
closed0_18
(br 86
closed0_21
closed0_47))))
(br 161
(br 92
closed0_60
(br 152
closed0_65
(br 133
closed0_67
(br 82
closed0_73
closed0_87))))
(br 162
(br 92
closed0_88
(br 152
closed0_91
(br 94
(k 4 10 0x5d52506191d08f6842a8d12c45298146449571)
(br 88
closed0_97
closed0_115))))
(br 92
(br 152
closed0_122
closed0_147)
(br 154
(br 82
closed0_153
(br 133
closed0_154
(br 80
closed0_170
(br 97
closed0_176
closed0_187))))
(br 82
(br 156
closed0_188
(br 76
(k 4 8 0x42c4385909123c1e5011aa57519)
closed0_208))
(br 133
(br 177
closed0_213
(br 67
closed0_218
closed0_232))
(br 140
(br 152
closed0_236
(br 94
closed0_244
(br 88
closed0_253
closed0_274)))
(br 76
closed0_276
(br 97
closed0_285
(br 88
closed0_291
(br 94
closed0_295
(br 142
closed0_297
(br 80
closed0_303
closed0_321))))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000400000001218004000400000000000000000000001, 0xc5049248249000000000000000000000) :=
(br 81
(k 5 13 0xab2546a94310e47c41c8f1665842166592d1ce50c8faca1655c48ea4a1964d8e1)
(k 5 10 0x22cad2a60ad47cab1ce23c35c9308591732c6b9660c2244990d728e1549b))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000400000001218004000400000000000000000000001, 0xc5049248241000000000000000000000) :=
(br 87
(k 5 10 0xd51362cc478459ce47c9b89ba5a2b2354939212c2928ab)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000400000001218004000020000000000000000000001, 0x40400004000c5049268641014000000000000000000) :=
(br 107
(k 3 4 0xad2264e8c9)
(k 5 11 0x13d24a49cb68e12749c97504989d2b4b1939344156414519612b44893732433c9c93711a324af))

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000400000001218004000020000000000000000000001, 0x40400004000c5049248641014000000000000000000) :=
(br 101
(k 2 3 0x24a414ad)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000400000001218004000020000000000000000000001, 0x400004000c5049248641014000000000000000000) :=
(br 170
(k 4 9 0x51a8626c8b8e12c242c6b8cb)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000400000001218004000020000000000000000000001, 0x4000c5049248641014000000000000000000) :=
(br 162
(k 2 3 0x3444b8cb)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000400000001218004000020000000000000000000001, 0x4000c5049248641010000000000000000000) :=
(br 74
(k 2 3 0x19628cc9)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000400000001218004000020000000000000000000001, 0x4000c5049248641000000000000000000000) :=
(br 76
(k 3 6 0x275251965d44a905)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000400000001218004000008000000000000000000001, 0x40000004000c5059248661024400000000000000000) :=
(br 168
(k 5 8 0xd127a4c4752261aa1d43c95a2ea448828d528244c99)
(k 5 8 0x1131963249b93922e1aa9289d8db1aa2ac28c4586aa6e41c418ab32527))

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000400000001218004000008000000000000000000001, 0x40000004000c5059248661024000000000000000000) :=
(br 70
(k 4 8 0x131122264458db1561aa6488f)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000400000001218004000008000000000000000000001, 0x40000004000c5059248661004000000000000000000) :=
(br 77
(k 2 3 0x2b46b8ab)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000400000001218004000008000000000000000000001, 0x40000004000c5059248661000000000000000000000) :=
(br 74
(k 2 2 0x6b8ad)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0x40000004000c5059248669000000000000000000000) :=
(br 101
(k 5 12 0x324978cf13714347c898e328c2a2484c91121844c89b216354478978992162164888728cab)
(k 5 10 0x7ca312e2544149ba8e54c414cf1ce38c1792624a8cf20a355270811aa2441c620c910e61fca3544ab))

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0x40000004000c5059248661000000000000000000000) :=
(br 87
closed1_11
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0x4000c5059248661000000000000000000000) :=
(br 170
(k 5 11 0x1ae47c8b84d2f23b43c8cb32473823496abe08fabe6d99638caf)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0x4000c5049248661000000000000000000000) :=
(br 112
(k 0 0 0x0)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0x4000c5049248641000000000000000000000) :=
(br 89
closed1_7
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0xc5049248641000000000000000000000) :=
(br 142
(k 4 8 0x67953022cad1665196115e64945)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000400000001218004000000000000000000000000001, 0xc5049248241000000000000000000000) :=
(br 94
closed1_1
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000004010000001218004000000000000000000000000001, 0x1004000004000c5049248261000000000000000000000) :=
(br 87
(k 5 10 0x65aa22345b49c865a6e54cc911226c5ac8983f11e2446d89b1465c8e1)
(k 5 8 0x3551712641c3545293e2be38c7389194920e9b90b28c47c6b82fc7193b5d42765f8d71b647cd528cb9))

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000004010000001218004000000000000000000000000001, 0x4000004000c5049248261000000000000000000000) :=
(br 176
(k 4 9 0x28c44850c9592328cb922e36c658af)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000004010000001218004000000000000000000000000001, 0x4000004000c5049248241000000000000000000000) :=
(br 89
(k 3 5 0x48c8599235c42ccb)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000004100000001218004000000000000000000000000001, 0x24500004000c5049248341000000000000000000000) :=
(br 89
(k 3 6 0x4ad391c645c928cb)
(k 5 10 0x15a224409aa1c6564918ed09d8af2e29190b2b29b97e2841aa38c9d8bf22e578a719636cc5))

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000004100000001218004000000000000000000000000001, 0x24500004000c5049248241000000000000000000000) :=
(br 92
(k 5 12 0x5f45949d96b122928e311e45c38cbea6247c9b8af94328e42d57)
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000004100000001218004000000000000000000000000001, 0x4500004000c5049248241000000000000000000000) :=
(br 169
(k 2 3 0x2865c907)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000014000000001218004000000000000000000000000001, 0x5540004000c5049248261000000000000000000000) :=
(br 95
(k 5 13 0xd512641491344768e31922da52c9695e2164b8c512b0974dc5792d48428d61)
(k 4 8 0x929371c238c9c8a709b14a344af92d1c2578e7))

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000000000014000000001218004000000000000000000000000001, 0x5500004000c5049248261000000000000000000000) :=
(br 158
(k 3 4 0x17e3148b8e1)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000000000014000000001218004000000000000000000000000001, 0x5500004000c5049248241000000000000000000000) :=
(br 89
(k 3 6 0x494216518971969b961)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000000000004000004001218004000000000000000000000000001, 0x4905500004000c5049248241000000000000000000000) :=
(br 77
(k 4 9 0x628af26658d372966248593f)
(k 5 13 0x4ac9984f9a528642d3b0db09da165f87b10e17e50c6a87b16618a718d727cbf91f28c578e7))

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000004000004001218004000000000000000000000000001, 0x4105500004000c5049248241000000000000000000000) :=
(br 175
(k 5 9 0x35a15e32ca50bf48c294658ad13e2bc73b160d71969993f2721b6ab8a15843157d)
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000004000004001218004000000000000000000000000001, 0x105500004000c5049248241000000000000000000000) :=
(br 178
(k 4 6 0x1c65297e314624388c52e428d61)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000004000000001218004000008000000000000000000001, 0x105501044000c50cb268361000000000000000000000) :=
(br 158
(k 3 4 0x1172fc6b8d1)
(k 5 11 0x1c69986a9331c69c92d068a724b4c911f12638d5313915f2b651c4590748ca992d10e4ed37))

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000004000000001218004000008000000000000000000001, 0x105501044000c50c9268361000000000000000000000) :=
(br 109
(k 0 0 0x0)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000004000000001218004000008000000000000000000001, 0x105501044000c50c9268261000000000000000000000) :=
(br 92
(k 3 6 0x1fc4d89591a3143092d)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000000000000004000000001218004000008000000000000000000001, 0x105501044000c50c9268241000000000000000000000) :=
(br 89
(k 1 1 0x117)
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000000000000004000000001218004000008000000000000000000001, 0x105501044000c5049268241000000000000000000000) :=
(br 115
(k 1 1 0x117)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000000000000004000000001218004000000200000000000000000001, 0x105511044000c50c9268269000000000000000000000) :=
(br 150
(k 4 8 0x2fc9591f27626e47c6d9aa41c718e1)
(k 5 11 0x2a26b88d2160ad4dc8f92b1b614755cb692b50cb914a29c16d2aeafa6e5f87196528e44c958bf27641d3d))

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000000000004000000001218004000000200000000000000000001, 0x105511044000c5049268269000000000000000000000) :=
(br 115
(k 1 1 0x113)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000004000000001218004000000200000000000000000001, 0x105501044000c5049268269000000000000000000000) :=
(br 156
(k 4 11 0x4ec4589b98a26cbf2fa54c738db48c4dd1f)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000004000000001218004000000200000000000000000001, 0x105501044000c5049268249000000000000000000000) :=
(br 89
(k 3 5 0x21c709054dd23)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x105501044000c5049268249000000000000000000000) :=
(br 81
closed1_39
(k 4 9 0x35cb917e41c4ac9b93d20e15aa38e71b62cd21))

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x105501044000c5049268241000000000000000000000) :=
(br 87
closed1_35
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x105500044000c5049268241000000000000000000000) :=
(br 152
(k 4 8 0x51a6e4ed231c647ca9917)
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x105500044000c5049248241000000000000000000000) :=
(br 101
(k 5 9 0x6a86a84d95e4b49ea2e36c1aa8b8871b6b289c92d216af937)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x105500004000c5049248241000000000000000000000) :=
(br 146
closed1_30
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x5500004000c5049248241000000000000000000000) :=
(br 172
closed1_27
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000004000000001218004000000000000000000000000001, 0x4500004000c5049248241000000000000000000000) :=
(br 164
closed1_24
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x1044040800000c5049268241404000000000000000000) :=
(br 76
(k 4 11 0x2d648ca38db1c644cd526e2cc67907)
(k 5 12 0x2e45447088d4ac3d94911e44c1da6a9054e428e484cf8971c26aa0e0c93549c8bd5d44e489))

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x1044040800000c5049268241004000000000000000000) :=
(br 82
(k 3 5 0x9b97e324468e1)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x1044040800000c5049268241000000000000000000000) :=
(br 74
(k 4 6 0x9c9071da2646b89b9071da39cbd)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x44040800000c5049268241000000000000000000000) :=
(br 176
(k 4 8 0x9b9aa8294b22638499907)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x44000800000c5049268241000000000000000000000) :=
(br 158
(k 2 2 0x718cf)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x44000000000c5049268241000000000000000000000) :=
(br 151
(k 3 5 0x13d25641c6a91f)
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000010000001218004000008000000000000000000001, 0x44000000000c5049248241000000000000000000000) :=
(br 101
(k 2 3 0x4f46492d)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000002000001218004000008000000000000000000001, 0x64108000000c50c9248241000000000000000000000) :=
(br 151
(k 2 3 0x354958db)
(k 5 11 0x2c23849692704f94b314e30939564b48394b1265f88293d54459c839a710758492a4657c354db))

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000002000001218004000008000000000000000000001, 0x64108000000c5049248241000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000000002000001218004000008000000000000000000001, 0x44108000000c5049248241000000000000000000000) :=
(br 169
(k 3 5 0x6a88ea0e4b4af927)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000000002000001218004000008000000000000000000001, 0x44100000000c5049248241000000000000000000000) :=
(br 155
(k 4 10 0x4b4bf262524a893d10e1ec7392f)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000000000100001218004000008000000000000000000001, 0x44120000000c5049248241000000000000000000000) :=
(br 151
(k 5 15 0x45ca9a9e5b4a494b24651c49865aa228e9e8ed0cb25452925)
(k 5 11 0xb692719645c49d4f0ad196a88a8a6e4f4a5871a8e1462346893d11e31553))

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000000000000000000000001218004000008000400000000000000001, 0x44121040000c5049248241841000000000000000000) :=
(br 151
(k 3 3 0x13d0b333c4f4db)
(k 5 8 0x3542a68e8ed4e45d49b9a520a0c533c718bf41d3d0a5192242448e127a20e50ab21051b44391d34a2cd49))

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000000000000001218004000008000400000000000000001, 0x44121040000c5049248241840000000000000000000) :=
(br 72
(k 3 6 0x47c2b45c8d5414838a5)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000000000001218004000008000400000000000000001, 0x44121040000c5049248241800000000000000000000) :=
(br 78
(k 2 2 0x9e905)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000000000001218004000008000400000000000000001, 0x44121000000c5049248241800000000000000000000) :=
(br 146
(k 4 8 0x5649093d09cae248949296604314a1)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000000080001218004000008000000000000000000001, 0x44129000000c50492482418a0400000000000000000) :=
(br 149
(k 3 4 0x12512635447ccb)
(k 5 14 0x23a0d532c70a3e0bea3a47c4899641c4ea7a4b493854448996478b314f39c2b22e51d15a4b525))

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000000080001218004000008000000000000000000001, 0x44121000000c50492482418a0400000000000000000) :=
(br 155
(k 4 8 0x1212924f49c9963849192d)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000000080001218004000008000000000000000000001, 0x44121000000c5049248241880400000000000000000) :=
(br 77
(k 4 7 0x1962e44f4bd1aa41c6292b)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000000080001218004000008000000000000000000001, 0x44121000000c5049248241800400000000000000000) :=
(br 79
(k 3 6 0x958a11b626c9b8b3)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000000000001218004020008000000000000000000001, 0x44129800a00c5049248241800400000000000000000) :=
(br 71
(k 3 4 0x18a21c828d7)
(k 5 11 0xe30e24f4969610c6474958c511d20e4f49580c2484891245646d314474648751223f8632ac36c9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000000000001218004020008000000000000000000001, 0x44129800800c5049248241800400000000000000000) :=
(br 137
(k 2 3 0x192244ab)
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000000000000001218004020008000000000000000000001, 0x44121800800c5049248241800400000000000000000) :=
(br 155
(k 1 1 0x91)
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000000000004001218004000008000000000000000000001, 0x44121820800c504b2682418a0400000000000000000) :=
(br 67
(k 3 7 0x1ce2b527296474558e3)
(k 5 8 0xafa6e38c8e8b915918a2e4af85d23a6785f8bd25a3544783144e912ac8908a1294ab))

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000000000004001218004000008000000000000000000001, 0x44121820800c504b268241820400000000000000000) :=
(br 79
(k 3 6 0x57ca4ab217452937)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000000000004001218004000008000000000000000000001, 0x44121820800c5049268241820400000000000000000) :=
(br 109
(k 2 3 0x13208cb9)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000000000004001218004000008000000000000000000001, 0x44121800800c5049268241820400000000000000000) :=
(br 145
(k 3 7 0x2e4a493718a5ccc492d)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000000004001218004000008000000000000000000001, 0x44121800800c5049268241800400000000000000000) :=
(br 77
(k 4 8 0x959331ce4dd230e72ac57c7395920e4f8db)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000000000001218004000008010000000000000000001, 0x44121840800c50c9268241800400000000000000000) :=
(br 112
(k 1 1 0x11d)
(k 5 10 0x678b912728e4154924647433c5c8d520a4988e84dd392569197e1536452d0bf13e2cc3a8ad1c636c9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c54cb268a61810c02100000000000000) :=
(br 158
(k 4 14 0x2745094710e4144a8911ae24c528d11722f42e4ad)
(k 5 11 0x2b44d8c517a2545c94906a8ad19e24cd71c69c82e4718ab41d1d0d709b17a1e44e8c919e484d512a2952d))

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50cb268a61810c02100000000000000) :=
(br 118
(k 3 4 0x6aa4e44d07)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50cb268a61810c02000000000000000) :=
(br 56
(k 5 10 0x4dd391365447191f0a592124683a3a4b420a678a51a29e8718918d1192295071aa4b43f)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50cb268a61810c00000000000000000) :=
(br 61
(k 5 12 0x14b24257c9690502b4d54b4829472c24f44e9131212724f496a6e6b8d1)
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50cb268a41810c00000000000000000) :=
(br 89
(k 0 0 0x0)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50cb268241810c00000000000000000) :=
(br 95
(k 4 6 0x29426c930839052245c88f86b244ab)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50c9268241810c00000000000000000) :=
(br 109
(k 2 2 0x5c93d)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50c9268241810400000000000000000) :=
(br 71
(k 4 11 0x4897e9c95635ca388993323e4984d95a1ec438db)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c50c9268241800400000000000000000) :=
(br 76
closed1_75
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121840800c5049268241800400000000000000000) :=
(br 115
(k 3 6 0x17e719372a626689923)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121800800c5049268241800400000000000000000) :=
(br 146
closed1_74
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121800800c5049248241800400000000000000000) :=
(br 101
closed1_69
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200000000000000000000000001218004000008000000000000000000001, 0x44121800000c5049248241800400000000000000000) :=
(br 139
(k 5 9 0x1ec272474b098a6583d8cb2647384f48f8e14e4568e724251c8f)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200000000000000000000000401218004000000200000000000000000001, 0x64000000000c50492c8769000000000000000000000) :=
(br 82
(k 5 10 0x2722ae5953d1921654f4649251cc9392b0c5196be93b095aa241cad93b13e51ce3)
(k 5 11 0x84ab0c5256648e70791c639c4889b2fc6b8244ab10e658c6932156318244658872ac3c8e71ae29ca1))

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200000000000000000000000401218004000000200000000000000000001, 0x64000000000c50492c8749000000000000000000000) :=
(br 89
(k 1 1 0x12f)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000000000000000401218004000000200000000000000000001, 0x64000000000c5049248749000000000000000000000) :=
(br 103
(k 1 1 0xe7)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000000000000000401218004000000200000000000000000001, 0x64000000000c5049248349000000000000000000000) :=
(br 94
(k 2 3 0x2fc9d8e7)
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000000000000000000401218004000000200000000000000000001, 0x64000000000c5049248249000000000000000000000) :=
(br 92
(k 4 8 0x6d933584ab8e749483839c5f8e3544a5)
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000000000000000401218004000000200000000000000000001, 0x44000000000c5049248249000000000000000000000) :=
(br 169
(k 5 9 0xb595604247cc90c62e447c9788f99221cad95f15a528bd)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000000000000000000000401218004000000000000000000000000001, 0x44000000000c5049248249215000000000000000000) :=
(br 101
(k 5 11 0x2945e8650ea2acc50da2b4314718ab1023f831438956204718db14e44845cc508e1c45688117e35c9b)
(k 5 10 0x1923149592f0ab1aeb98bd2be13e5f8315611c238c6d8a552d07))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000000000000000000000401218004000000000000000000000000001, 0x44000000000c5049248249214000000000000000000) :=
(br 72
(k 4 6 0x5f8e725e36c6785e8ad0ca294cb)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000000000000000000000401218004000000000000000000000000001, 0x44000000000c5049248249210000000000000000000) :=
(br 74
(k 5 9 0x1961ae8392b1c6cd8598ad17a324670cb45c4fc3391725e8f8bf)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000000000000000000000401218004000000000000000000000000001, 0x44000000000c5049248249200000000000000000000) :=
(br 76
(k 4 6 0x718ce41c6b89d91719e5f893)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000000000000401218004000000000000000000000000001, 0x44000000000c5049248249000000000000000000000) :=
(br 81
closed1_94
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000000000000001218004000020200000000000000000001, 0x44100004000c5069a48349000800000000000000000) :=
(br 155
(k 5 11 0xbf13649c9184e46486b15a5f9ce21c2f91f0f62864e449482a464bc9f)
(k 5 11 0x1254bc3f89f1322545f95924615933c918e725e24a584708c517e39d3d2864e939))

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000000000000001218004000020200000000000000000001, 0x44100004000c5069a48349000000000000000000000) :=
(br 71
(k 5 11 0x14915a4cc628cb4dc679610cf2045845692321c33c9190b25e3149f)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000000000000001218004000020200000000000000000001, 0x44100004000c5069a48249000000000000000000000) :=
(br 92
(k 0 0 0x0)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000000000000001218004000020200000000000000000001, 0x44100004000c5069248249000000000000000000000) :=
(br 107
(k 1 1 0x125)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000000000000001218004000020200000000000000000001, 0x44000004000c5069248249000000000000000000000) :=
(br 160
(k 4 8 0x1371ce4bc6b8978cf32c4dd390cb27abe92d)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000000000000001218004000020200000000000000000001, 0x44000004000c5049248249000000000000000000000) :=
(br 113
(k 3 5 0x13924e27c64941)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x200000000000000000000000001218004000000300000000000000000001, 0x44000004000c5049268269004000000000000000000) :=
(br 156
(k 4 10 0x1564b431464a2647c929231b635c538d1)
(k 5 17 0x12d0822ac3246b98a0628c92624b4db27642c49972a185392b494978e719e20a39c7692d2b4688bd))

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000000000000001218004000000300000000000000000001, 0x44000004000c5049248269004000000000000000000) :=
(br 101
(k 4 7 0x17a2b221c4895625e23c408ab1329b8e3)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x200000000000000000000000001218004000000300000000000000000001, 0x44000004000c5049248269000000000000000000000) :=
(br 74
(k 3 7 0x1b639c718e62446b85f)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x4404044c000c5059248269900000000000000000000) :=
(br 101
(k 4 8 0xed2b4529411a226448939)
(k 5 8 0xbf2da3b4738738cf2269c8678ed50444cae9051073448f076905192909271ce0e74849c90b4dd43))

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x44040444000c5059248269900000000000000000000) :=
(br 143
(k 3 7 0x1569c8d520a50c65953)
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x44000444000c5059248269900000000000000000000) :=
(br 158
(k 4 8 0x4e4658cf2a62aca08858cb19e48947)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x44000404000c5059248269900000000000000000000) :=
(br 146
(k 5 9 0x528b913e2b4294cb15633c32c679320bf19633c918751b491)
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x44000004000c5059248269900000000000000000000) :=
(br 150
(k 4 10 0x644a189d9594944f47395924e1d53717254c5591f)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x44000004000c5059248269100000000000000000000) :=
(br 83
(k 4 7 0x24a484e707e1ec4984bce713247c87)
closed1_113)

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x200000000000000000000000001218004000400200000000000000000001, 0x44000004000c5049248269100000000000000000000) :=
(br 112
(k 0 0 0x0)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x200000000000000000000080001218004020000200000000000000000001, 0x44000004000c5049248669100000000000000000000) :=
(br 156
(k 2 3 0x57c62937)
(k 5 12 0x568990958e6558631b633c478a48529074dcbe96119e2165589911e438a712b2a21c43189b14e32491))

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x200000000000000000000000001218004020000200000000000000000001, 0x44100804000c5049248669100000000000000000000) :=
(br 137
(k 3 4 0xaf94a244ab)
(k 5 13 0x2864cca8a16314438db02fd0b1ae4089918a21c6dac247c7184889590b19e398872ac4acbf92111e47d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x200000000000000000000000001218004020000200000000000000000001, 0x44000804000c5049248669100000000000000000000) :=
(br 160
(k 4 12 0x6487f1322451f2424ac859312aca189b)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000000000000000000001218004020000200000000000000000001, 0x44000004000c5049248669100000000000000000000) :=
(br 151
closed1_116
closed1_118)

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000000000000000000001218004080000200000000000000000001, 0x44000004000c5049268669100080000000000000000) :=
(br 112
(k 3 4 0x30241c47913)
(k 5 11 0x62a0e59c9888f17e4b49790b04e8ad18a324839572fc999ae09392b2be50489951354839572fc91))

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000000000000000000001218004080000200000000000000000001, 0x44000004000c5049268669100000000000000000000) :=
(br 67
(k 0 0 0x0)
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000000000000000100001218004000000200000000000000000001, 0x44000844000c50492e8669900000000000000000000) :=
(br 156
(k 4 8 0x48c8997e3146d82fd371c64f82fcc91b65591f)
(k 5 12 0x9342ccf91326e49c6b97f2fc4ec2e4d721638c9f1b61051c6528bf09f4ecc5))

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000000000000000100001218004000000200000000000000000001, 0x44000044000c50492e8669900000000000000000000) :=
(br 151
(k 0 0 0x0)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x200000000000000000000100001218004000000200000000000000000001, 0x44000004000c50492e8669900000000000000000000) :=
(br 146
(k 5 10 0x9d8b918a528db1ae2465946b8db18a4f8ab2c226e14a2fc5598a4bd57)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x200000000000000000000004001218004000000200000000000000000001, 0x44001804000c50492ec66b990000000000000000000) :=
(br 95
(k 5 12 0x1724f4a4a1639c5641ce4e8ad2349e8a52ae41d3708138c2722b4409ce354918d757c42d61)
(k 3 5 0x919ae4ac858e7))

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x200000000000000000000004001218004000000200000000000000000001, 0x44001804000c50492e866b990000000000000000000) :=
(br 98
(k 1 1 0x7b)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x200000000000000000000004001218004000000200000000000000000001, 0x44001804000c50492e866b910000000000000000000) :=
(br 79
(k 5 8 0x2e44e8d70b0972388414d71c614a5f90213a2243188b1e42945c9220a5172a192712222ce7)
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x200000000000000000000004001218004000000200000000000000000001, 0x44001804000c50492e8669910000000000000000000) :=
(br 85
(k 5 9 0x27c4597e354891222be73856537256858568731224ac81)
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x200000000000000000000004001218004000000200000000000000000001, 0x44001804000c50492e8669900000000000000000000) :=
(br 76
(k 5 12 0x628d70bf05cabe9189b2161ae38ac217e44c7391f13e1243c89d14a2ac811712922e491)
closed1_128)

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x200000000000000000000000001218004004000200000000000000000001, 0x44001844000c50492e8669900000000000000000000) :=
(br 156
(k 5 11 0xd536c47c9993b1052a64ece32ac24649c9d8c965cb09492fc4ec70a5626e2acb08991c24f8d7)
(k 5 9 0xbf8ed20a172308791c21c235c7694717214a3b424e8f9b61ec85a862862fcafa0e9089392b15635d3d))

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x200000000000000000000000001218004000002200000000000000000001, 0x44001844000c50492ec669900000000000000000000) :=
(br 115
(k 0 0 0x0)
(k 5 10 0x17923e528952fc17e2929389591a4dc96a3e6a8544af9132ae4dc30a389928f8e14e412249c4690b2fc8f))

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x200000000000000040000000001218004000000200000000000000000001, 0x45051c44000c54cb3ec66b900000000000000000000) :=
(br 160
(k 5 10 0x4f89335c9d92317112648c4791323e35c49c8fabe42cbf)
(k 4 9 0xe155c3da6e5448f85f8d72a642c8f95f50c838a5))

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x200000000000000040000000001218004000000200000000000000000001, 0x44051c44000c54cb3ec66b900000000000000000000) :=
(br 164
(k 3 4 0x1272462fe5f8e1)
closed1_132)

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x200000000000000040000000001218004000000200000000000000000001, 0x44051c44000c54cb2ec66b900000000000000000000) :=
(br 104
(k 0 0 0x0)
closed1_133)

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44051c44000c54cb2ec66b900000000000000000000) :=
(br 174
closed1_134
(k 5 8 0xd71411265f88f99234411f504a49ae34447c9397e33a564188e332543))

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44011c44000c54cb2ec66b900000000000000000000) :=
(br 158
(k 4 7 0x17e2fe57c998e32648f8e1)
closed1_135)

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44011844000c54cb2ec66b900000000000000000000) :=
(br 150
(k 5 10 0x871c24eca18e30f647c4984ad4326e8584acb926e48c50c4dd3b24642cbf1c63849f)
closed1_136)

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44011844000c544b2ec66b900000000000000000000) :=
(br 115
(k 4 7 0x24227656c9e9131365f933)
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44001844000c544b2ec66b900000000000000000000) :=
(br 156
(k 5 12 0x1c61d48f92d1ce34426e528c91aa4acb589b92b25a39d232262be8f88f9264f4bf)
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44001844000c504b2ec66b900000000000000000000) :=
(br 118
(k 4 10 0x918ad1412924b45689f24c50d0b27a1aa9c8e7)
closed1_139)

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44001844000c50492ec66b900000000000000000000) :=
(br 109
(k 5 11 0x908c5a5aaf98f1c65fc82893871286282a88d147c478ed0a188f35d3d)
closed1_140)

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44001844000c50492ec669900000000000000000000) :=
(br 85
closed1_131
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x200000000000000000000000001218004000000200000000000000000001, 0x44001844000c50492e8669900000000000000000000) :=
(br 98
closed1_130
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x200000000000000000000000001218004000800050000000000000000001, 0x44000c04000c505924c269200400002000000000000) :=
(br 175
(k 5 12 0x7687f1ce48c238ab0912e24946b8ad08a27c4b88b1023b483)
(k 5 11 0x12512322c498ab22e1aa14a2052526e44c8f917282a190705597b5ac918ed14129527))

set_option maxHeartbeats 8000000 in
private theorem closed1_145 : ClosedState 0 238 (0x200000000000000000000000001218004000800050000000000000000001, 0x44000c04000c505924c269200400000000000000000) :=
(br 49
(k 4 9 0x27c718831022948b89310b12724a48c831c6b388f)
closed1_144)

set_option maxHeartbeats 8000000 in
private theorem closed1_146 : ClosedState 0 238 (0x200000000000000000000000001218004000800050000000000000000001, 0x44000c04000c505924c269200000000000000000000) :=
(br 70
(k 3 4 0x719170ab116918ed)
closed1_145)

set_option maxHeartbeats 8000000 in
private theorem closed1_147 : ClosedState 0 238 (0x200000000000000000000000001218004000000050000000000000000001, 0x44000c04000c505924c269200000000000000000000) :=
(br 95
closed1_146
(k 4 9 0x25c25cc0a4a2b4498a388f21625c498ad33c738e3))

set_option maxHeartbeats 8000000 in
private theorem closed1_148 : ClosedState 0 238 (0x200000000000000000000000001218004000000050000000000000000001, 0x44000c04000c504924c269200000000000000000000) :=
(br 112
(k 0 0 0x0)
closed1_147)

set_option maxHeartbeats 8000000 in
private theorem closed1_149 : ClosedState 0 238 (0x200000000000000000000000001218004000000050000000000000000001, 0x44000c04000c5049248269200000000000000000000) :=
(br 98
(k 5 8 0x6d9230b6929431aa3842460943f8d749435c6d94716528a5c52358471)
closed1_148)

set_option maxHeartbeats 8000000 in
private theorem closed1_150 : ClosedState 0 238 (0x200000000000000000000000001218004000000050000000000000000001, 0x44000c04000c5049248249200000000000000000000) :=
(br 89
(k 4 7 0xa285fa462952542c8b941)
closed1_149)

set_option maxHeartbeats 8000000 in
private theorem closed1_151 : ClosedState 0 238 (0x200000000000000000000000001218004000000050000000000000000001, 0x44000804000c5049248249200000000000000000000) :=
(br 150
(k 5 9 0xc8881494a0945041d672fc558ad1c442c9389f18c42ca09271566a8e1)
closed1_150)

set_option maxHeartbeats 8000000 in
private theorem closed1_152 : ClosedState 0 238 (0x200000000000000000000000001218004000000050000000000000000001, 0x44000004000c5049248249200000000000000000000) :=
(br 151
(k 4 13 0x2cc6d8ed10251c5691733c4990514a1b66a8a7)
closed1_151)

set_option maxHeartbeats 8000000 in
private theorem closed1_153 : ClosedState 0 238 (0x200000000000000000000000001218004004000040000000000000000001, 0x44000804000c5049248269a10800000000000000000) :=
(br 131
(k 4 10 0x48417e44a561e4a38c91ae2e427c5c92114a388a1)
(k 5 13 0x1845299215629471871a6e44c27c7128636d4524a35c3c949))

set_option maxHeartbeats 8000000 in
private theorem closed1_154 : ClosedState 0 238 (0x200000000000000000000000001218004004000040000000000000000001, 0x44000804000c5049248269a10000000000000000000) :=
(br 71
(k 4 8 0xdb55c3096d0908b9494890f238433ca1)
closed1_153)

set_option maxHeartbeats 8000000 in
private theorem closed1_155 : ClosedState 0 238 (0x200000000000000000000000001218004004000040000000000000000001, 0x44000804000c5049248269210000000000000000000) :=
(br 83
(k 3 5 0x838e11926d8bf)
closed1_154)

set_option maxHeartbeats 8000000 in
private theorem closed1_156 : ClosedState 0 238 (0x200000000000000000000000001218004004000040000000000000000001, 0x44000004000c5049248269210000000000000000000) :=
(br 151
(k 4 8 0x6aa425249293127a6d89b)
closed1_155)

set_option maxHeartbeats 8000000 in
private theorem closed1_157 : ClosedState 0 238 (0x200000000000000000000004001218004000000040000000000000000001, 0x44000804000c504924c369a30002000000000000000) :=
(br 145
(k 3 5 0xb3a164ac6b88f)
(k 5 12 0x24e42cab0d515a4192b1ae50c718e711e21635c4791a09390b11a4889d90b15a409161ae4189d9c62949f))

set_option maxHeartbeats 8000000 in
private theorem closed1_158 : ClosedState 0 238 (0x200000000000000000000004001218004000000040000000000000000001, 0x44000804000c504924c369a10002000000000000000) :=
(br 77
(k 3 6 0x8395f12235c478e7)
closed1_157)

set_option maxHeartbeats 8000000 in
private theorem closed1_159 : ClosedState 0 238 (0x200000000000000000000004001218004000000040000000000000000001, 0x44000804000c504924c269a10002000000000000000) :=
(br 92
(k 4 8 0x6d8a52562b4738e31213024c45289127c2fc9b)
closed1_158)

set_option maxHeartbeats 8000000 in
private theorem closed1_160 : ClosedState 0 238 (0x200000000000000000000000001218004400800040000000000000000001, 0x44000844000c5049a4c26da10802000020000000000) :=
(br 179
(k 3 4 0x8590638c41c93)
(k 5 12 0x15d08ba86a286712b19224420c4988b1224ad431365154109595f50cbc90b1369688f88e12234549))

set_option maxHeartbeats 8000000 in
private theorem closed1_161 : ClosedState 0 238 (0x200000000000000000000000001218004400800040000000000000000001, 0x44000844000c504924c26da10802000020000000000) :=
(br 107
(k 2 3 0x19e45923)
closed1_160)

set_option maxHeartbeats 8000000 in
private theorem closed1_162 : ClosedState 0 238 (0x200000000000000000000000001218004400800040000000000000000001, 0x44000844000c504924c26da10802000000000000000) :=
(br 41
(k 1 1 0x127)
closed1_161)

set_option maxHeartbeats 8000000 in
private theorem closed1_163 : ClosedState 0 238 (0x200000000000000000000000001218004400000040000000000000000001, 0x44000844000c504924c26da10802000000000000000) :=
(br 95
closed1_162
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed1_164 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000844000c504924c26da10802000000000000000) :=
(br 106
closed1_163
(k 5 11 0x28626cb924e254558c95848f92d06787525a4f4c88d1594468a509f0a50ca1fc8312626c558952fc71))

set_option maxHeartbeats 8000000 in
private theorem closed1_165 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000844000c504924c269a10802000000000000000) :=
(br 86
(k 5 13 0x27cd712a39c678a104b481574b689112d2548293d09ea86499312fc688b9)
closed1_164)

set_option maxHeartbeats 8000000 in
private theorem closed1_166 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000844000c504924c269a10002000000000000000) :=
(br 71
(k 5 7 0x7513627c2a8a515a15a1ae2b49310715a48c8591626cbf)
closed1_165)

set_option maxHeartbeats 8000000 in
private theorem closed1_167 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000804000c504924c269a10002000000000000000) :=
(br 146
closed1_159
closed1_166)

set_option maxHeartbeats 8000000 in
private theorem closed1_168 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000004000c504924c269a10002000000000000000) :=
(br 151
(k 3 6 0x648a51a24944d8d5)
closed1_167)

set_option maxHeartbeats 8000000 in
private theorem closed1_169 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000004000c504924c269210002000000000000000) :=
(br 83
(k 4 8 0x17e4bc718c90bf1a235c7389b1c25688f)
closed1_168)

set_option maxHeartbeats 8000000 in
private theorem closed1_170 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000004000c504924c269210000000000000000000) :=
(br 61
(k 4 8 0x1aa2ac738db19e4bca28a5)
closed1_169)

set_option maxHeartbeats 8000000 in
private theorem closed1_171 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000004000c5049248269210000000000000000000) :=
(br 98
closed1_156
closed1_170)

set_option maxHeartbeats 8000000 in
private theorem closed1_172 : ClosedState 0 238 (0x200000000000000000000000001218004000000040000000000000000001, 0x44000004000c5049248249210000000000000000000) :=
(br 89
(k 5 13 0x45c919050931da20ccf1a212f27c27c5692311a24c76a9220c9989518a2e48f)
closed1_171)

set_option maxHeartbeats 8000000 in
private theorem closed1_173 : ClosedState 0 238 (0x200000000000000000000000001218004000002000000000000000000001, 0x44000244000c50c92486692c0000000000000000000) :=
(br 98
(k 3 7 0x12132c6d94a5845c907)
(k 5 12 0x658d511e264709492620e319652865a0a59476881105254a28d532432c32d2f20e36c91))

set_option maxHeartbeats 8000000 in
private theorem closed1_174 : ClosedState 0 238 (0x200000000000000000000000001218004000002000000000000000000001, 0x44000044000c50c92486692c0000000000000000000) :=
(br 149
(k 5 11 0x6732c14a1fc4d99619c6798a1ac8f86786b26447d07)
closed1_173)

set_option maxHeartbeats 8000000 in
private theorem closed1_175 : ClosedState 0 238 (0x200000000000000000000000001218004000002000000000000000000001, 0x44000044000c50c9248669240000000000000000000) :=
(br 79
(k 3 7 0x324568cf28a264458ed)
closed1_174)

set_option maxHeartbeats 8000000 in
private theorem closed1_176 : ClosedState 0 238 (0x200000000000000000000000001218004000002000000000000000000001, 0x44000044000c50c9248269240000000000000000000) :=
(br 94
(k 3 7 0x216295211225044d88f)
closed1_175)

set_option maxHeartbeats 8000000 in
private theorem closed1_177 : ClosedState 0 238 (0x200000000000000000000000001218004000002000000000000000000001, 0x44000044000c5049248269240000000000000000000) :=
(br 115
(k 0 0 0x0)
closed1_176)

set_option maxHeartbeats 8000000 in
private theorem closed1_178 : ClosedState 0 238 (0x200000000000000000000000001218004000002000000000000000000001, 0x44000004000c5049248269240000000000000000000) :=
(br 146
(k 4 9 0x938a5102564958e3065a421c4c50cf1c64f8db)
closed1_177)

set_option maxHeartbeats 8000000 in
private theorem closed1_179 : ClosedState 0 238 (0x200000000000000000000000001218004000000010000000000000000001, 0x44000004000c504924826b240800000000000000000) :=
(br 95
(k 5 9 0x2e40e29291751445c7f06aa8a41c7187f1964087189f24447c93)
(k 5 14 0x24a1b4d71da2b41da5c9060e26584890211354c858cf25e4986294a38c738db0e31ce36ca7))

set_option maxHeartbeats 8000000 in
private theorem closed1_180 : ClosedState 0 238 (0x200000000000000000000000001218004020000000000000000000000001, 0x44000004000c504b24826bb76820000000000000000) :=
(br 82
(k 5 12 0x5148b8f62fc5e8752562440c9514790ee2443a88122e3550b06b0e2438e3)
(k 4 11 0x49490ad68592f1923b48f84952f4dc8b8e3))

set_option maxHeartbeats 8000000 in
private theorem closed1_181 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504b24826bb76820000000000000000) :=
(br 101
closed1_180
(k 5 13 0xb91922f4449ae08135c9da0e1ec2fc6486a90727a4945f87b4847695a2940ad50d1738c978e7))

set_option maxHeartbeats 8000000 in
private theorem closed1_182 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504b24826bb76800000000000000000) :=
(br 65
(k 5 12 0x17e2b87b1da22c3190710e14a33c354c92a651c7695a1aa0d51c43185691242c628a52fc3d93e39c224d7)
closed1_181)

set_option maxHeartbeats 8000000 in
private theorem closed1_183 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504b24826ba76800000000000000000) :=
(br 80
(k 4 13 0x2f40c2979434dcbf9171c66589f17233c408e7)
closed1_182)

set_option maxHeartbeats 8000000 in
private theorem closed1_184 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504b24826b276800000000000000000) :=
(br 83
(k 4 8 0x15a38c738b918a35c5f863)
closed1_183)

set_option maxHeartbeats 8000000 in
private theorem closed1_185 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504924826b276800000000000000000) :=
(br 109
(k 4 8 0x1924cc9e9312a638c938a7)
closed1_184)

set_option maxHeartbeats 8000000 in
private theorem closed1_186 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504924826b256800000000000000000) :=
(br 77
(k 5 13 0x204438d505f2b45c86aa2e15a3544884b22e4c4628a74bc83850a8e172738db)
closed1_185)

set_option maxHeartbeats 8000000 in
private theorem closed1_187 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504924826b252800000000000000000) :=
(br 74
(k 5 10 0x6590e2fc0d542ccb29422e628d728438c9f19b22e2046a8508ad21d2f1ce36c38c6b8631ce36ca7)
closed1_186)

set_option maxHeartbeats 8000000 in
private theorem closed1_188 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504924826b250800000000000000000) :=
(br 73
(k 5 15 0x12b31e42c9f2a64fc9884aca0931226a19072fc738cf25e36c2b45fa3e1721b48394e25e33d17)
closed1_187)

set_option maxHeartbeats 8000000 in
private theorem closed1_189 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504924826b240800000000000000000) :=
(br 76
closed1_179
closed1_188)

set_option maxHeartbeats 8000000 in
private theorem closed1_190 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0x44000004000c504924826b240000000000000000000) :=
(br 71
(k 5 11 0xcf17e38c658910d715a5c85097128e41c569061ae2fc5c8e325e4d8e70e3196538db)
closed1_189)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001218004000000000000000000000000001, 0xc5049248241000000000000000000000) :=
(br 166
closed1_18
(br 170
(br 142
(k 5 12 0xcb1b63842bc544cb1662fc928568b326c709c6117314708c9166a29530cb1c2ab8b9)
(br 160
closed1_21
(br 162
(k 5 12 0x45c6d93b1c229c6b88b93124a18c8389d92b21645c7193e29c41c9311732e4797e09b1c645cd52e432cb3)
closed1_46)))
(br 87
(br 160
closed1_53
(br 157
closed1_57
(br 152
closed1_58
(br 83
(k 5 15 0x11e39c929771b632c5691d22e1ce36c9d17231636d5320e1c649865865b364ad2f)
(br 70
closed1_62
(br 151
closed1_66
closed1_88))))))
(br 142
closed1_99
(br 81
(br 89
closed1_105
(br 80
closed1_108
(br 94
closed1_115
(br 101
closed1_119
(br 103
closed1_121
(br 83
(k 5 9 0x1ce1364ec234630e324cbf06d98a2b4498d117e8f862a5e1ae3148f)
(br 152
closed1_124
(br 151
(k 4 9 0xc51da4b434e54d5d25a8f93d1a2494db)
(br 146
closed1_129
closed1_143)))))))))
(br 78
(br 76
closed1_152
closed1_172)
(br 89
(k 5 10 0x8b92f064a162165584b13d096438c523e6585e8ad1062048f1451722ac408ed12f24c99)
(br 85
closed1_178
closed1_190))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000000140000210004000040060000000000000000001, 0x10010c5059040800a04000000000000000000) :=
(br 135
(k 4 10 0x2166d88f1262e4529431d211e58945)
(k 5 13 0x8f048c498f246c768f71d22948f15636cc71011da23c0943c88f31c718db0ea2b4af))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000140000210004000040060000000000000000001, 0x10010c5059040000a04000000000000000000) :=
(br 95
(k 3 7 0x16245c7486314a43c8f)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000140000210004000040060000000000000000001, 0x10010c5059040000804000000000000000000) :=
(br 81
(k 4 9 0x1831765c4bf1622bc6d90f0f71b62bd37)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000000040000210004002040060000000000000000001, 0x10d0010c5059040000804000000000000000000) :=
(br 159
(k 3 6 0x478d517e4cc568e7)
(k 5 12 0x20229a5d40f8f305d98eac8a323c10eac8b11765142ecf310736c458479462b50f1011e628cbf))

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000040000210004002040060000000000000000001, 0x1050010c5059040000804000000000000000000) :=
(br 147
(k 5 9 0x5315a438808b11164793f0838ad43cdb04791614cbf08891e2fc1e64448f17e318db116354a3)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000000040000210004002040060000000000000000001, 0x1010010c5059040000804000000000000000000) :=
(br 146
(k 4 10 0x2e221c569071462c48f17e20e2f8e7)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000040000210004000040460000000000000000001, 0x1011011c5059042000804000000000000000000) :=
(br 147
(k 4 8 0xc71621e45d8688bb1aa5643c879a225188b)
(k 5 11 0x878d110628c9292b1760f7162478831aa4ac5d90f0d21e545))

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000040000210004000040460000000000000000001, 0x1011010c5059042000804000000000000000000) :=
(br 128
(k 0 0 0x0)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000000048000210004000040060000000000000000001, 0x1011011c5059042012c04100000000000000000) :=
(br 104
(k 4 9 0x6d8f21ac508b90aa184698e7)
(k 5 11 0xc7222514288638d31762fc910920f6a09aa2e4308a38e32163dc1a63da5e2fcdb))

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000000048000210004000040060000000000000000001, 0x1011011c5059042002c04100000000000000000) :=
(br 88
(k 4 9 0x10e738f70d32bc4887b11e1225f822c4924a3a545)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000000048000210004000040060000000000000000001, 0x1011011c5059042000c04100000000000000000) :=
(br 85
(k 2 3 0x21c7b8b1)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1091011c5059042000c04100000000000000000) :=
(br 92
(k 5 8 0x8789317e23c0c22eced092438494db17623c4992b5644ac488a11a249545)
(k 5 9 0x125099a9249471aa62464cc8b8ee30645cfb0db0b157c798bf4443ccab))

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1011011c5059042000c04100000000000000000) :=
(br 147
closed2_10
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1011011c5059042000c04000000000000000000) :=
(br 68
(k 4 10 0x1ee1847687921c488ab49c5c8a1)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1011010c5059042000c04000000000000000000) :=
(br 128
(k 5 9 0xb689121e2b4a0911063a464443a4ca9451da444b115a2ad27)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1011010c5059042000804000000000000000000) :=
(br 82
closed2_7
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1010010c5059042000804000000000000000000) :=
(br 140
(k 5 10 0x2c44442fcb1322405270b11a25148094a1aa514932160c721c588e91ee558b9)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x1010010c5059040000804000000000000000000) :=
(br 97
closed2_5
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x10010c5059040000804000000000000000000) :=
(br 152
closed2_2
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000000040000210004000040060000000000000000001, 0x10010c5059040000004000000000000000000) :=
(br 83
(k 4 11 0x6387e244989b62ec738bf21e294444af)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000000040000210004000140120000000000000000001, 0x10010c5059040000040000000000000000000) :=
(br 152
(k 3 7 0x22236c51b0645c76943)
(k 5 12 0x1341b6489811d42148722e0a3354ed1320751b62bc63b021346d0d51d2264690852a42c65154922e2bc61))

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000000140000210004000140020000000000000000001, 0x200014010c5059040000140000000000000000000) :=
(br 85
(k 2 3 0x52c7b8db)
(k 5 11 0x1ec749b61ce43cc304448f15a3a8251d22a49f04911b106428311762a4328690f652836c74922294ed))

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000000140000210004000140020000000000000000001, 0x14010c5059040000140000000000000000000) :=
(br 161
(k 0 0 0x0)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000000040000210004002140020000000000000000001, 0x403014010c5059040000140000000000000000000) :=
(br 73
(k 3 5 0x8592b0f646c35559)
(k 5 9 0x438a30fb29243c9b8e93b417e8899122e5049590f42c2ba4793f21627c878d514141d47))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000000040000210004002140020000000000000000001, 0x401014010c5059040000140000000000000000000) :=
(br 153
(k 2 3 0x23c878a3)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000000000048000210004000140020000000000000000001, 0x401015010c5059042002150000000000000000000) :=
(br 79
(k 5 10 0xda444248ad0ea1f623c8b87b1d22cc9114e25685937)
(k 5 11 0x7b36c438a722e8885d8db1062b4a39430d54ad410c21ce354d104287518441885a2223c6a8311a243ca5))

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000000000048000210004000140020000000000000000001, 0x401015010c5059042000150000000000000000000) :=
(br 85
(k 2 2 0x6890b)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000000000000010000040000210004000140020000000000000000001, 0x409295090c5059042000150000000000000000000) :=
(br 133
(k 3 5 0xaaa5e23c4f911)
(k 5 11 0xe91565e4918d5111176345252825244946a8492823a45490e24a38c6a92f58c244698d11aa38cb3))

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000010000040000210004000140020000000000000000001, 0x401295090c5059042000150000000000000000000) :=
(br 155
(k 4 11 0xa3a16638d51f639c998d3444688a3)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000010000040000210004000140020000000000000000001, 0x401295010c5059042000150000000000000000000) :=
(br 135
(k 4 8 0x122344444749491a218e4bd0b654da95f)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200000000000000010000040000210004000140020000000000000000001, 0x401095010c5059042000150000000000000000000) :=
(br 149
(k 2 3 0x34c5f8e7)
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x100401095010c5059042000150000000000000000000) :=
(br 160
(k 5 13 0x22e24c889233544f8a52ec3a4ed1c611b20e34c6da8e38c92a861172ec4f9661da3dd2b)
(k 5 8 0x3126a9790d514a594d114310e3a44bc3a9762be998a744436c738f71a64acab))

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x401095010c5059042000150000000000000000000) :=
(br 172
closed2_30
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x401015010c5059042000150000000000000000000) :=
(br 147
closed2_26
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x401014010c5059042000150000000000000000000) :=
(br 140
(k 5 9 0x12222249c308a31ac32ab2a8622221c9b90b23c59889)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x401014010c5059042000140000000000000000000) :=
(br 76
(k 5 12 0x6448c9491aa2fc17e76a22184699552822246442488931246527)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x401014010c5059040000140000000000000000000) :=
(br 97
closed2_24
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x1014010c5059040000140000000000000000000) :=
(br 162
(k 5 9 0x3509a144ac925159232594929a20a52ec4f90b0c20c227c47846ce92ec9389141c41c41c734ad41)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x14010c5059040000140000000000000000000) :=
(br 152
closed2_22
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000000040000210004000140020000000000000000001, 0x10010c5059040000140000000000000000000) :=
(br 142
(k 5 14 0x36c5f92f1112365245192b2321790710e2a43085f848a223b5310d110e4cc7193150c4c4428611a228cb3)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000000140000210004000040024000000000000000001, 0x10010c5059040100040000000000000000000) :=
(br 85
(k 3 6 0x34c6193f1a214e658ad)
(k 5 12 0x8b85e8c317e5347b89f0bd3b430cb14dc39c30873202a282b53732c344498bd1a62fc2f90b0f630d1b))

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000000040000210004002040024000000000000000001, 0x1011010c5059040100040000000000000000000) :=
(br 79
(k 3 5 0x278d63cc5d893)
(k 5 9 0x41c589811222fc24d0113f21e2fc4449390f14642c574dc2fc738ed22249c488b146c39cab))

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000000040400210004000040024000000000000000001, 0x100001291110c5059042102040000000000000000000) :=
(br 72
(k 4 7 0x6b1f6588690f61e64f8b3)
(k 5 9 0x2f4718790a1a8a54c798698bb1c63585fa365885e8b122e4e4a190f17e21cd1))

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000000040400210004000040024000000000000000001, 0x1291110c5059042102040000000000000000000) :=
(br 172
(k 0 0 0x0)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000000040400210004000040024000000000000000001, 0x1091110c5059042102040000000000000000000) :=
(br 149
(k 2 3 0x2fc3991b)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000000040400210004000040024000000000000000001, 0x1091110c5059042100040000000000000000000) :=
(br 85
(k 3 7 0x38c739591b6344568cb)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000000040000210004000040024000000000000000001, 0x1091110c5059042100040000000000000000000) :=
(br 142
closed2_45
(k 5 9 0x26e3cc499072461264043189946c4f87d8db246558e3))

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000000040000210004000040024000000000000000001, 0x1011110c5059042100040000000000000000000) :=
(br 147
(k 5 11 0x9185e8d114e17a344b146c71871ab236c3b4858b320239c71a6e0bd3b4ac9231663ec6895611b264bf)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000000040000210004000040024000000000000000001, 0x1011010c5059042100040000000000000000000) :=
(br 136
(k 4 6 0x49d371961ce2fc85a36196558bb)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000000040000210004000040024000000000000000001, 0x1011010c5059040100040000000000000000000) :=
(br 97
closed2_41
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000000040000210004000040024000000000000000001, 0x1010010c5059040100040000000000000000000) :=
(br 140
(k 5 11 0x2bc9b86d8cb1d224427c938f71969b95319415e49a360f628c8d8cb38c38c808f7126558b3)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000000040000210004000040024000000000000000001, 0x10010c5059040100040000000000000000000) :=
(br 152
closed2_40
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000000040400210004000044020000000000000000001, 0x10010c5059040100044000000000000000000) :=
(br 85
(k 4 9 0x4c8934044f8871c636c3a869)
(k 5 12 0x36c8718625e3dc918db15229c9f13246c27c498e60c31322ec8098e99824cd117632ce3))

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000000000140000210004000044020000000000000000001, 0x14010c5059060102044000000000000000000) :=
(br 97
(k 4 10 0x11e39c878691762023a8a11261ce8d917)
(k 5 10 0x1d4748a912243c5948084194b2023dc752462849f0db2ca688bb))

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000000000140000210004000044020000000000000000001, 0x14010c5059040102044000000000000000000) :=
(br 101
(k 2 2 0xd38c3)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000000000140000210004000044020000000000000000001, 0x14010c5059040100044000000000000000000) :=
(br 85
(k 3 5 0x6388f24436875)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000000000048000210004000044020000000000000000001, 0x1014010c5059040100044000000000000000000) :=
(br 145
(k 3 6 0x5d8f71a22445390b)
(k 5 10 0x15d29a5945d8d11aa12542c7b8d50ea6d84046a90b14e638e31b63454705d87523c8590f13e36cc3))

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000000000040000210004000044020000000000000000001, 0x1014010c5059040100044000000000000000000) :=
(br 147
closed2_56
(k 5 9 0x20229c499531aa27c4448c95f202998e303a54757c8590f13e36cc3))

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000000040000210004000044020000000000000000001, 0x14010c5059040100044000000000000000000) :=
(br 152
closed2_55
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000000040000210004000044020000000000000000001, 0x10010c5059040100044000000000000000000) :=
(br 142
closed2_52
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000000140000210004000040120000000000000000001, 0x10010c5059040104044000000000000000000) :=
(br 81
(k 3 4 0x10f2c45e8c3)
(k 5 11 0x1370f729e638770c72963dc30d251451a6cd8a2a4647891aa638c23d1b13708bb6a588e313e31caf))

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000000140100210004000040020000000000000000001, 0x12010c5079040106344000000000000000000) :=
(br 71
(k 3 5 0x1332ea54c578c7)
(k 5 10 0x21624cc715e2fc5d87309998e45c308733a414a638c332c0c732d0b0e92a6bb89f0c751d43))

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000000140100210004000040020000000000000000001, 0x12010c5059040106344000000000000000000) :=
(br 113
(k 0 0 0x0)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000000140100210004000040020000000000000000001, 0x10010c5059040106344000000000000000000) :=
(br 141
(k 2 2 0x85953)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000000140100210004000040020000000000000000001, 0x10010c5059040104344000000000000000000) :=
(br 85
(k 3 4 0x2663a46d8e3)
closed2_63)

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000000140000210004020040020000000000000000001, 0x800011010c5059040104344000000000000000000) :=
(br 155
(k 5 10 0x15c42c8b9111a63b4b108b10a1ecbd0791a22a4a50912ac22cc3)
(k 5 9 0x21e24a46d0b24630c8b83dc998b117a8b90b21e30d4d))

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000000140000210004020040020000000000000000001, 0x11010c5059040104344000000000000000000) :=
(br 163
(k 4 8 0xb118e18e3dca294a1ee9b8af0c71c66d8c3)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x400002000130b0c5059060105744000000000000000000) :=
(br 88
(k 4 5 0x17e3dc3c8889231c6938d1)
(k 5 10 0x1a6296618ab17a1ee404bf0499010ea49445c9b93e6388897e26e53457a4e3c8d1))

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x400002000130b0c5059060104744000000000000000000) :=
(br 84
(k 3 4 0x269471260e627d23)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x2000130b0c5059060104744000000000000000000) :=
(br 182
(k 1 1 0xb1)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x200013090c5059060104744000000000000000000) :=
(br 133
(k 4 8 0xa58b317e6386186196248c30875176928e3)
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x200013010c5059060104744000000000000000000) :=
(br 135
(k 4 8 0x2fcc71f639c698d110a0c7534e9)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x13010c5059060104744000000000000000000) :=
(br 161
(k 3 4 0xe71622fd11)
closed2_71)

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x11010c5059060104744000000000000000000) :=
(br 141
(k 5 12 0xe71ee2ac6992722e3445d8178b33a43dcb109322215c9c8bb2fc1c6405271a6344af)
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200000000000000000000140000210004000040020800000000000000001, 0x11010c5059060104344000000000000000000) :=
(br 82
(k 3 6 0x4942fc0a9331c6588d1)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x200053010c5059060104344800000000000000000) :=
(br 116
(k 5 13 0x10f22e124a2845c91845166638b11b634ca68c31ecc98ab)
(k 5 13 0x18e3c8ab1a664c54c598fb1a229c8587390f2022946185c41a98e1748092229c68a6e1b639c731562c47b))

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x200013010c5059060104344800000000000000000) :=
(br 146
(k 5 9 0x1d28b8f614c8887ba6638c0f2428db1c62c45fa160a642ca9)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x200011010c5059060104344800000000000000000) :=
(br 141
(k 4 8 0xf70e92963dc808e32bc5f90b)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x11010c5059060104344800000000000000000) :=
(br 161
(k 4 14 0x9f17a7494b1662ed1124a42c718749b63dc8d8bf)
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x11010c5059060104344000000000000000000) :=
(br 71
closed2_74
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x11010c5059040104344000000000000000000) :=
(br 101
closed2_66
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x10010c5059040104344000000000000000000) :=
(br 140
closed2_64
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200000000000000000000140000210004000040020000000000000000001, 0x10010c5059040104144000000000000000000) :=
(br 81
(k 5 9 0xbf8f71962ec1a2738db1965787b97e088a8e5887b06190b23c57a0236c68a6e17e36d0f)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x4003211010cd059040126044000000000400000000) :=
(br 67
(k 5 9 0xc723639c5f88395318e258f309f8bf4045890618e4f87691b17e41ca986b0c22c511)
(k 4 8 0x2fced0c388e50c50a023ec8789f))

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x4003211010cd059040126044000000000000000000) :=
(br 34
(k 3 3 0x9f82397e18e2f52f)
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x3211010cd059040126044000000000000000000) :=
(br 166
(k 0 0 0x0)
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x3211010c5059040126044000000000000000000) :=
(br 123
(k 3 4 0x11b0c7236808bf)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x3211010c5059040106044000000000000000000) :=
(br 89
(k 2 2 0x6ed01)
closed2_86)

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x3011010c5059040106044000000000000000000) :=
(br 149
(k 4 7 0x1cc41a02284588529471da8d911)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x3010010c5059040106044000000000000000000) :=
(br 140
(k 3 5 0x8713e31c88873)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x3010010c5059040104044000000000000000000) :=
(br 85
(k 3 6 0x7b8c71f62c4658c3)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200000000000000000000040400210004000040030000000000000000001, 0x1010010c5059040104044000000000000000000) :=
(br 153
(k 3 4 0x16630c4f94d)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x201211010c5059060104254040000000000000000) :=
(br 121
(k 4 6 0x24e1cc524651662ac2ad07)
(k 5 10 0x3ec3ecaf0c715e39c43858a36838b29071f68888090721e444a71792022c45091127c41cc3))

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x201211010c5059060104254000000000000000000) :=
(br 66
(k 5 9 0x1111122226443ec808ca514910f728a698979522b6b88a1)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x201211010c5059040104254000000000000000000) :=
(br 101
(k 4 8 0x59c888b11422bc5385090e08715e5087714e2fd01)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x1211010c5059040104254000000000000000000) :=
(br 161
(k 5 13 0x9795f28e21c428e717632c52c6d92f444404f30a754c5f91b)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x1011010c5059040104254000000000000000000) :=
(br 149
(k 4 13 0x3cc659670e62acac8b329a53d4522246c32caf)
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x1010010c5059040104254000000000000000000) :=
(br 140
(k 5 9 0x838a99e618e514851ac4cc6d94717ea183cc6b2ac31cb30af38c2fccb)
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x1010010c5059040104054000000000000000000) :=
(br 81
(k 4 10 0x54c2f45894320e2952f17e2cc4390f)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200000000000000000000040400210004000040020000000000000000001, 0x1010010c5059040104044000000000000000000) :=
(br 76
closed2_91
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200000000000000000000048000210004002040020000000000000000001, 0x81014010c50590409040c4000000000000000000) :=
(br 135
(k 3 6 0x6388f2ce51ca9937)
(k 5 14 0x4dc3a848d5f2a64dd0107d95931d4705049194557c6391141cbf95922e3ecbb16d28e294a98d526e5190b))

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200000000000000000000048000210004002040020000000000000000001, 0x1014010c50590409040c4000000000000000000) :=
(br 159
(k 0 0 0x0)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200000000000000000000048000210004002040020000000000000000001, 0x1014010c5059040904044000000000000000000) :=
(br 79
(k 4 8 0x639452163c831ca29da748db0c71b69b901)
closed2_101)

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200000000000000000000048000210004002040020000000000000000001, 0x1014010c5059040104044000000000000000000) :=
(br 95
(k 5 6 0x6a8478d54dc2222950146c494838d5282a28bc937222264a3)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200000000000000000040040000210004002040020000000000000000001, 0x1094090c505b040904044000000000000000000) :=
(br 88
(k 3 4 0x1070fca9977)
(k 5 11 0x27c8d92b048c738c76048d9d221cbb0478f221ca092b27e8588b9072329985dd4726e39d01))

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200000000000000000040040000210004002040020000000000000000001, 0x1094090c505b040104044000000000000000000) :=
(br 95
(k 3 4 0x45a1609e8b93f)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200000000000000000040040000210004002040020000000000000000001, 0x1094010c505b040104044000000000000000000) :=
(br 135
(k 4 12 0x1372163ecb390723c7389f18e2fc76901)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200000000000000000040040000210004002040020000000000000000001, 0x1094010c5059040104044000000000000000000) :=
(br 109
(k 3 4 0x10f2c499925)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200000000000000000000040000210004002040020000000000000000001, 0x2000403094010c5059040106044000000000000000000) :=
(br 133
(k 5 12 0x22249431c23c7517624c910f21111e648aca3b431c5f9124aca08b1)
(k 4 9 0x31e24a3a47698e4ac9f8af9194dc6a8bf))

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200000000000000000000040000210004002040020000000000000000001, 0x2000403094010c5059040104044000000000000000000) :=
(br 85
(k 0 0 0x0)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200000000000000000000040000210004002040020000000000000000001, 0x2000401094010c5059040104044000000000000000000) :=
(br 153
(k 4 9 0x31caf864c91162355191963a495925)
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200000000000000000000040000210004002040020000000000000000001, 0x401094010c5059040104044000000000000000000) :=
(br 177
(k 5 16 0x20e4f8e70444a09aa838e7236564a99172ce5d8b10e74044dc7697e18e858a68b120242d0f)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200000000000000000000040000210004002040020000000000000000001, 0x1094010c5059040104044000000000000000000) :=
(br 162
closed2_107
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200000000000000000000040000210004002040020000000000000000001, 0x1014010c5059040104044000000000000000000) :=
(br 147
closed2_103
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200000000000000000000040100210004000040020000000000000000001, 0x1014010c505904210e054000000000000000000) :=
(br 147
(k 5 12 0x23666c2c4879e645c2f45297628e638b317e354718719b6322444808db28e3549f)
(k 4 8 0x1751ee2c45d8bf404688d5))

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200000000000000000000040100210004000040020000000000000000001, 0x1014010c5059042106054000000000000000000) :=
(br 87
(k 5 10 0x1ee46ca98bca6658c9b8b32023542f44f8d516238d27)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200000000000000000000040100210004000040020000000000000000001, 0x1014010c5059042106044000000000000000000) :=
(br 76
(k 5 11 0x821b62446a8c749c28a31d0129411ea38b1224404589261a49990b)
closed2_115)

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200000000000000000000040100210004000040020000000000000000001, 0x1014010c5059042104044000000000000000000) :=
(br 85
(k 5 10 0x498db0698c749c688d61224048889326627c8f1012cc7490b)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200000000000000000000048000210004000060020000000000000000001, 0x1015010c5059042104044000000000000000000) :=
(br 113
(k 2 3 0x1ee8b90b)
(k 5 11 0x15650c404a48bf2868d93729a5646a8564919ee50c879015144dcad945202504515492464ad0b))

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200000000000000000000048000210004000040030000000000000000001, 0x1015110c5059042124044000000000000000000) :=
(br 82
(k 4 7 0x165404918d528a42c404a9)
(k 5 11 0x1231b62c4594a69471b631c509675e448c6da821391aa768a08b11aaa38a08b12c69186da1648869))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200000000000000000000048000210004000040030000000000000000001, 0x1015010c5059042124044000000000000000000) :=
(br 136
(k 3 5 0x8f17e42c5e8c7)
closed2_119)

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200000000000000000000048000210004000040120000000000000000001, 0x1215010c507904212c054000000000000000000) :=
(br 99
(k 5 13 0x12f1d45e88914a17a244a299520e4445297f08e808ac92f42c6a8db)
(k 5 14 0x5141f68b9071764048d8b134c518839b63442ed0f2a61ee42d37))

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200000000000000000000048000210004000040120000000000000000001, 0x1215010c5079042124054000000000000000000) :=
(br 87
(k 3 6 0x8091b11e31c688f7)
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200000000000000000000048000210004000040120000000000000000001, 0x1215010c5059042124054000000000000000000) :=
(br 113
(k 2 3 0x42c8b8af)
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200000000000000000000048000210004000040420000000000000000001, 0x201215010c5059042124154000000000000000000) :=
(br 155
(k 4 8 0x588bf1392b24448f1aa0d4688fb)
(k 5 10 0x2ec4f89789f2222ad071a2404798888d102f16256d011251c68591e1aa41cfb))

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200000000000000000000048000210004000040420000000000000000001, 0x1215010c5059042124154000000000000000000) :=
(br 161
(k 5 8 0x4bc7990117a1531e6b292f444224d111151c46c6a92522234541)
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200000000000000000000048000210004000840020000000000000000001, 0x1215010c5059042124754000000000000000000) :=
(br 106
(k 3 4 0x912ec7b90b)
(k 5 10 0x4883c91b1222c45d22e2f431c888923dc45c404879171ac7b8bb091a02444318b11ee4dc9f12342c8f))

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200000000000000000000048000210004000840020000000000000000001, 0x1215010c5059042124554000000000000000000) :=
(br 81
(k 0 0 0x0)
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x2000000000000000000000480002100040000400a0000000000000000001, 0x1215010c505954292e554000000000000000000) :=
(br 155
(k 2 3 0x17a888e7)
(k 5 12 0xa1922504809652b61832b639cac9173b488845ce925ea38db69c85834d011b65645e88090750545))

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c505b54292e7d4000000000000000000) :=
(br 136
(k 4 9 0x14e699e6588e910a1a473879)
(k 5 10 0xbd04bcbd28a3cc73a02a384dc738e32c5590e917a23623cb148c2ce39ca19252f541))

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c505b54292e5d4000000000000000000) :=
(br 81
(k 3 4 0x5644115911e54885)
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c505954292e5d4000000000000000000) :=
(br 109
(k 4 8 0x1370358e321629c3a9471ecc7)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c505954292e554000000000000000000) :=
(br 79
closed2_128
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c505914292e554000000000000000000) :=
(br 106
(k 5 7 0x1da5642927694712538c46d43504644ad9470ea42d11)
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c505904292e554000000000000000000) :=
(br 104
(k 5 9 0xbb14e588db1aa063ab234c6d125154890d517a428a68e71b64946a8bd282a2891)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c5059042926554000000000000000000) :=
(br 87
(k 5 12 0x46c718a09592ce3ec929531c65e8719b61b69b8719aa0808f620c4298e3549f)
closed2_134)

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c5059042924554000000000000000000) :=
(br 85
(k 5 9 0x1371f626e769071b64049184bc6d92242d110738d5224d1)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c5059042124554000000000000000000) :=
(br 95
closed2_127
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c5059042124154000000000000000000) :=
(br 82
closed2_125
closed2_137)

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1215010c5059042124054000000000000000000) :=
(br 80
closed2_123
closed2_138)

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x200000000000000000000048000210004000040020000000000000000001, 0x1015010c5059042124054000000000000000000) :=
(br 149
(k 4 10 0x3dc528d51da1ce5f8a711b51c46c6a97642c354ab)
closed2_139)

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x200000000000000000040040000210004000040020000000000000000001, 0x1095010c5059042114044000000000000000000) :=
(br 128
(k 4 8 0x8d90f14b1ee5048590a18e32c99065aeabc8d1)
(k 5 15 0x11b02ab021844291243c7188388f13e1a4a1092112a08188ba1944c8209792a431c79))

set_option maxHeartbeats 8000000 in
private theorem closed2_142 : ClosedState 0 238 (0x200000000000000000040040000210004000040020000000000000000001, 0x1095010c5059042104044000000000000000000) :=
(br 88
(k 5 8 0x928e314225e8d92b12341c3dc8789f20e39c7191e21667501)
closed2_141)

set_option maxHeartbeats 8000000 in
private theorem closed2_143 : ClosedState 0 238 (0x200000000000000000000040000210004000040020000000000000000001, 0x40020401095010e5059042104044000000000000000000) :=
(br 59
(k 4 10 0x8b92f13e2ac6a8db26631c538f7)
(k 5 9 0x554b292243cc095924a20256456533101184534b11562f21428095910128e46cb11374cc92abe29d11))

set_option maxHeartbeats 8000000 in
private theorem closed2_144 : ClosedState 0 238 (0x200000000000000000000040000210004000040020000000000000000001, 0x20401095010e5059042104044000000000000000000) :=
(br 182
(k 2 2 0xa390f)
closed2_143)

set_option maxHeartbeats 8000000 in
private theorem closed2_145 : ClosedState 0 238 (0x200000000000000000000040000210004000040020000000000000000001, 0x401095010e5059042104044000000000000000000) :=
(br 169
(k 4 8 0xed0b114e9b923236494498e3)
closed2_144)

set_option maxHeartbeats 8000000 in
private theorem closed2_146 : ClosedState 0 238 (0x200000000000000000000040000210004000040020000000000000000001, 0x401095010c5059042104044000000000000000000) :=
(br 125
(k 3 7 0x31c6897320234cb68e3)
closed2_145)

set_option maxHeartbeats 8000000 in
private theorem closed2_147 : ClosedState 0 238 (0x200000000000000000000040000210004000040020000000000000000001, 0x1095010c5059042104044000000000000000000) :=
(br 162
closed2_142
closed2_146)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000040000210004000040020000000000000000001, 0x10010c5059040000000000000000000000000) :=
(br 78
(br 74
(k 5 11 0x24e2c4798a70f62ec1ec5d83d9a650c8da620d1124870ad30c5f8a3)
closed2_19)
(br 92
(br 80
closed2_20
closed2_39)
(br 74
closed2_51
(br 86
closed2_59
(br 152
(br 80
closed2_60
closed2_82)
(br 142
closed2_99
(br 97
closed2_113
(br 140
closed2_117
(br 147
(br 89
closed2_118
(br 76
closed2_120
closed2_140))
closed2_147)))))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000000000401210004004040010000000000000000001, 0x400000000c5449040000000000000010000000000) :=
(br 60
(k 4 7 0x63a7223631c3a8f72aa508bf)
(k 5 10 0xbf5540bf1ee9fa563ec8385f8c71c2aab4a22e33c7b87b92a28e5c52f17eb185256b2aa444b3))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000000000401210004004040010000000000000000001, 0x400000000c5449040000000000000000000000000) :=
(br 40
(k 3 4 0x322cc51845)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000000401210004004040000001000000000000001, 0x400000000c5449040000014100000000000000000) :=
(br 81
(k 5 11 0x16124256c249490cf59433c7b8bf1367186505f92f23e498831cc928b3)
(k 4 8 0x154930a722cb292502853941c9092f2864951b))

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0x480000000c5449040000014101000000000000000) :=
(br 84
(k 2 2 0x32ca1)
(k 5 12 0x1cc978cb24a444678f622224a4449094220e709392b23dc5845d06da221b630c578cf284a30cf32c75))

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0x400000000c5449040000014101000000000000000) :=
(br 159
(k 0 0 0x0)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0x400000000c5449040000014100000000000000000) :=
(br 60
closed3_2
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0x400000000c5449040000014000000000000000000) :=
(br 68
(k 4 6 0xd222e33c6385e0ca90849)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0x400000000c5449040000010000000000000000000) :=
(br 74
(k 4 8 0x15527230c1ec9313e2ac24911)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0x400000000c5449040000000000000000000000000) :=
(br 76
closed3_1
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000000000401210004004040000000000000000000001, 0xc5449040000000000000000000000000) :=
(br 162
(k 5 12 0xad965276555070cf2422accb045d612924fcaa9c2144b89322cc32c4c933099594aca8613268525)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000000000401210004000040200100000000000000001, 0x200000000c5449044000430000000000000000000) :=
(br 58
(k 2 3 0xc6ac92d)
(k 5 11 0xab2b254c5f8908d149c548559212e4498738f719e2fc33d2b18c47c548b38cf23e9390e24e2a4a1))

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000000000401210004000040200100000000000000001, 0x200000000c5449044000030000000000000000000) :=
(br 82
(k 2 3 0x34454921)
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0x200000000c5449044004230000000001000000000) :=
(br 61
(k 5 9 0x21d3925e23e8b959266254204508912a42844096129a48438ca691746d27)
(k 4 5 0x5ac30c31c535645f8b09211f614ca9))

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0x200000000c5449044000230000000001000000000) :=
(br 86
(k 4 8 0x1862fc918738ab22e9392d15215267893)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0x200000000c5449044000230000000000000000000) :=
(br 36
(k 0 0 0x0)
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0x200000000c5449044000030000000000000000000) :=
(br 81
closed3_11
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0xc5449044000030000000000000000000) :=
(br 161
(k 5 12 0x18e29c7d8e71c61b69389c9a224c57d1b1171b647c7d9961962fc0bc9094a518ad)
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0xc5449044000010000000000000000000) :=
(br 77
(k 5 8 0x25838d1b26632c508f6196284578bf186518658a30962ec49)
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000000000401210004000040000100000000000000001, 0xc5449044000000000000000000000000) :=
(br 76
(k 5 11 0x18e23ea18fe24e07443ac207a24c2c88114a1d43189b0da50971)
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000000000401210004000040010000000000000000001, 0xc5449044000000100000000000000000) :=
(br 58
(k 5 10 0x8f92d2aa38c31d43033dc134c7093f14650c639262e244525)
(k 5 10 0x3dc47c7b90ec894d0c71ee2542c93318647c679c20d88d651d5f1a624d11))

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0x20200000000c5449044103130100002000000000000) :=
(br 58
(k 3 5 0x33ce31862b432c81)
(k 5 10 0x25e48496a0e4948f9020bd17e3447914a093a0e4ace108157c14e4090e2be888a50e565))

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0x20200000000c5449044103130100000000000000000) :=
(br 49
(k 4 6 0x1ee2fc17633c3925e1d51b)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0x200000000c5449044103130100000000000000000) :=
(br 169
(k 5 9 0x23e19e38c528538e319e9291f25a938630a392f3447b8bd186554e1)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0xc5449044103130100000000000000000) :=
(br 161
(k 4 9 0x13e38cdb1ce2f48d8cb0e32fc54ca5)
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0xc5449044103110100000000000000000) :=
(br 77
(k 3 4 0xbf0ea30c79)
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0xc5449044102110100000000000000000) :=
(br 84
(k 2 3 0x25a59439)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0xc5449044100110100000000000000000) :=
(br 85
(k 3 4 0x1a2254708a9)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0xc5449044000110100000000000000000) :=
(br 92
(k 5 11 0x2aa4b4b69490db17e30c548da294204a496d152b282507f1d44cc8f8bf1c60943aa861863449b)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000000000401210004000040200000000000000000001, 0xc5449044000010100000000000000000) :=
(br 80
(k 3 5 0xc319e2f48d893)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000000000401210004000140000000000000000000001, 0xc5449044004210100000000000000000) :=
(br 72
(k 4 8 0x494510bb1264b4aa8a11a23a881)
(k 5 12 0xd10d30c61fc928a70888fe20c458d350c498439363a8a90db204164a1))

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000000000401210004000140000000000000000000001, 0xc5449044000210100000000000000000) :=
(br 86
(k 5 13 0x14726647c408831c630c5f8da3dc2c84849b24a57c13e63a863a891)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000400000000000001, 0xc5449064104611100000000000000000) :=
(br 85
(k 1 1 0x59)
(k 5 10 0x68433ce112e44468a0e0e141c509252864bd1b13b24e3448d92538c1b6719331cc3843f8a70e64951f))

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000400000000000001, 0xc5449064100611100000000000000000) :=
(br 86
(k 5 10 0x1392c2292585a12f21c6aa9270f214230c498d122e4d95f09793e34543)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000400000000000001, 0xc5449044100611100000000000000000) :=
(br 101
(k 4 8 0x47c8715e36c38c559361a4618cf)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000400000000000001, 0xc5449044100610100000000000000000) :=
(br 72
(k 5 8 0xa384d8f723e63828468a0e7187315614336c8b8c319e2accb)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000400000000000001, 0xc5449044100210100000000000000000) :=
(br 82
(k 4 8 0x12519904212492aaa5649c83dcd31364e4cb)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000400000000401210004000040000000000000000000001, 0xc5449064100210100400000000000000) :=
(br 28
(k 5 12 0x4f92a29c4d8a789f38451d1109b14a39c61a3657c5793312727624c969ee17630d1f)
(k 5 12 0x3d244148770d216470846c9126c26c6509b1ee2ec719255841c2445072364a8a9))

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000400000000401210004000040000000000000000000001, 0xc5449044100210100400000000000000) :=
(br 101
(k 5 11 0xbd1ee47c6d94318633c912c22a42045fc8f8fb2666d92322230c39)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0x4000200048000c5449044100210100400000000000000) :=
(br 131
(k 5 12 0xcf1763dc7195a32c6989b0ad2a425e3d86905e51434497a9a21c888810e64885145d102124a5)
(k 4 9 0x2b4ac94519622233c9392123632d5b0cb52446d55))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0x4000200008000c5449044100210100400000000000000) :=
(br 146
(k 5 8 0xe71b630c528cb1331112b2938d313651491036c69584a9)
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0x4000000008000c5449044100210100400000000000000) :=
(br 161
(k 5 7 0xaf8f62044a88d92515a32ce31070e113e5691b51c15a639451c632d33)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0x4000000000000c5449044100210100400000000000000) :=
(br 143
(k 4 7 0x14a28631c5f92d2b4658a9)
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0xc5449044100210100400000000000000) :=
(br 178
closed3_37
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0xc5449044100210100000000000000000) :=
(br 58
closed3_35
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0xc5449044000210100000000000000000) :=
(br 92
closed3_30
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000000000401210004000040000000000000000000001, 0xc5449040000000000000000000000000) :=
(br 98
closed3_9
(br 68
closed3_18
(br 76
closed3_19
(br 81
closed3_28
closed3_44))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, false), (123, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4.result
