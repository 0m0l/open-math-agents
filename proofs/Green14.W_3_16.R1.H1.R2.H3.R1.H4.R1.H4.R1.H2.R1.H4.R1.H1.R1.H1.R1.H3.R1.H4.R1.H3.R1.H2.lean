import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000002000080000210004240000010000000000000000001, 0x10008002000c7149000800000000000000000000000) :=
(br 77
(k 4 7 0x1565388f09351c13d2e4a724425887)
(k 5 10 0xaf09da1e574b194729c7b88792324e47836c6294eaa8414d116a2c491))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000002000080000210004240000010000000000000000001, 0x10008002000c7149000000000000000000000000000) :=
(br 95
(k 0 0 0x0)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000002000080000210004240000000000000000000000001, 0x10008002000c7149000000010000000000000000000) :=
(br 66
(k 5 8 0x14e3149e85d53d444678878f7222969050cf1ee51531)
(k 5 9 0x9d13f28e578f715629c5f884891a623ec5f8cf20e20e49d2123c4d441c578a751d11))

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000002000080000210004240000000000000000000000001, 0x10008002000c7149000000000000000000000000000) :=
(br 76
closed0_1
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000002000080000210004240000000000000000000000001, 0x8002000c7149000000000000000000000000000) :=
(br 168
(k 5 10 0x28e23c5249e91125a484fb10727a2ed6711d17644493a8620e49cbf0a71f624531)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000003400080000210004040000000000000000000000001, 0x8402000c7149200008000000000000000000000) :=
(br 143
(k 4 7 0x1f657ca599e3447b87d9071a244cab)
(k 5 10 0x1210e723a21c9324e1448382accf4047b81cd7d10748441cc92123dd43))

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000003400080000210004040000000000000000000000001, 0x8402000c7149200000000000000000000000000) :=
(br 87
(k 4 10 0x39c9e92726a425132664848f907)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x40440c402004cf149200800000000000000000000000) :=
(br 158
(k 5 11 0x11332a7394a5d4808c523a22626453909292314cf05297623a23c8895a4c46295e0c515e48cfb20e57d1f)
(k 5 11 0x19e1b610a23e41ca19b6ba8bb2b433c5da8e4c452881))

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x40440c402000cf149200800000000000000000000000) :=
(br 130
(k 5 10 0x15e0732f6be9752da23a484a1823a569f642949584cf13634444ce7)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x40440c402000c7149200800000000000000000000000) :=
(br 123
(k 4 8 0x11d0424ad1a25d94b47ca18e7)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x40400c402000c7149200800000000000000000000000) :=
(br 162
(k 3 4 0x11d2023243dcbb)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x40400c402000c7149200000000000000000000000000) :=
(br 95
(k 3 4 0x22248c4c8d1)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x400c402000c7149200000000000000000000000000) :=
(br 174
(k 5 12 0x1212b44c88533a6548889eaea33c2ec4c97519e628ba8c52fc47d05)
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x4008402000c7149200000000000000000000000000) :=
(br 154
(k 5 14 0x1ccb188724ccf22244c9387d91324e578298993dc44ce720e17f23e5397e27a4c559)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x8402000c7149200000000000000000000000000) :=
(br 166
closed0_6
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000003000080000210004040000000000000000000000001, 0x8002000c7149200000000000000000000000000) :=
(br 150
(k 5 13 0x2ed1f1ce5147d9c24849389b11d23e3dc73a862fc88935)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000002000080800210004040000200000000000000000001, 0x10008002000c7149200800010000000000000000000) :=
(br 87
(k 4 8 0xa39b631cb492d266246538d1)
(k 5 13 0xa70e623d0925a57c3fb160e6d985590e28ea184246891e1dc838a70fe4e913))

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000002000080800210004040000000800000000000000001, 0x10008002008c714920080a210000000000000000000) :=
(br 83
(k 4 8 0x33c5d9b624c10c7b95231c3f873)
(k 5 11 0x2e618a2e45a8ad31c4cc5a99e2965cca905b50c0e136c4998e9185d91322eaf84b4372ae57cfb))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002008c714920080a210000000000000000000) :=
(br 71
closed0_17
(k 4 6 0x7f21c6d85392614e36d4303eccf24ca9))

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002000c714920080a210000000000000000000) :=
(br 131
(k 3 6 0x53ca72463dca59b3)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002000c7149200808210000000000000000000) :=
(br 85
(k 5 11 0x4048e9091f6344438cf0af8f71dc838870fe31c1dc53a6a5684057b19e57c4391e18e23d13)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002000c7149200800210000000000000000000) :=
(br 87
(k 5 11 0x1b65d8ab1f64c49e85d8c729c689831210db1f69883987f29c638d130656907)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002000c7149200800010000000000000000000) :=
(br 81
closed0_16
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002000c7149200000010000000000000000000) :=
(br 95
(k 4 7 0x2ac5189311e15250c6290716a29ccf)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000002000080800210004040000000000000000000000001, 0x10008002000c7149200000000000000000000000000) :=
(br 76
(k 4 10 0x8f15e36ce12ac4986d96228c848bf)
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000002000480000210004040000000000000000000000001, 0x1000800a200c7149200800210000000000000000000) :=
(br 161
(k 4 8 0x22241ca797510f23a4b47391118ea38f7)
(k 5 10 0x11d2ba4b4908ab24639cfb0638f724e21c7b17927a48c6295683851cfb0e71b6538c72624b511))

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000002000480000210004040000000000000000000000001, 0x1000800a000c7149200800210000000000000000000) :=
(br 137
(k 3 6 0x24c5791118e41d47)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000002000480000210004040000000000000000000000001, 0x1000800a000c7149200800010000000000000000000) :=
(br 81
(k 3 7 0x14e314aaa0e4c48992d)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000002000480000210004040000000000000000000000001, 0x1000800a000c7149200800000000000000000000000) :=
(br 76
(k 5 10 0x51a0e44c708a29f616453c898fb5545552d0898f63dc6da861b64b511)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000002000480000210004040000000000000000000000001, 0x1000800a000c7149200000000000000000000000000) :=
(br 95
(k 0 0 0x0)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x81020c08a000c7149200801000000000100000000000) :=
(br 77
(k 5 10 0x2aa29d0f21253c8e91151c5fc5d4739453ecaaa7a11e5cd01)
(k 5 14 0x274fb0c72ce18cc190922e39c679211ee4786d932242558a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x81020c08a000c7149200800000000000100000000000) :=
(br 84
(k 4 6 0x9e82b53d3ec2b47d90927a5654f)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x81020c08a000c7149200800000000000000000000000) :=
(br 44
(k 5 11 0x5cc8b91d21256417639c6791e214224992b2404fb09e93348ca691d202a7921)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x1020c08a000c7149200800000000000000000000000) :=
(br 175
(k 3 5 0x6d8cf2fe5548f)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x1020c00a000c7149200800000000000000000000000) :=
(br 147
(k 2 2 0x23d4f)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x1000c00a000c7149200800000000000000000000000) :=
(br 161
(k 5 10 0x26ca794e639111c52229e84456d29e4848ea8e49c514a397527a678f7)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x2000000000000000020000c0000210004040000000000000000000000001, 0x1000c00a000c7149200000000000000000000000000) :=
(br 95
(k 4 7 0xa71322ac564e719e5253d)
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000002020080000210004040000000000000000000000001, 0x1080c40a000cf149200000000000000000000000000) :=
(br 128
(k 4 5 0x26241c5145153d5d4b4921)
(k 5 13 0x28a43ce7131226554a291d21e444c720e23a43c444a2975212638bb29c43ca309894a554a297527e5f8cf))

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000002020080000210004040000000000000000000000001, 0x1080c40a000c7149200000000000000000000000000) :=
(br 123
(k 3 6 0x14e17d3d45c6d907)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000002020080000210004040000000000000000000000001, 0x1000c40a000c7149200000000000000000000000000) :=
(br 163
(k 4 9 0x5747393d1f65a4574baaaa1f6828ae97527a678f7)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000802080080000210004040000000000000000000000001, 0x1020c40a000c7149200000000000000000000000000) :=
(br 103
(k 4 8 0x385692c621e4758d366484c9989)
(k 5 8 0x1132ea366564e13124f4b68ba96d5142d46890710923a4c4db0e12ed63))

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000002080080000210004040001000000000000000000001, 0x801020c40a000c7149200000200000000000000000000) :=
(br 76
(k 2 3 0x474828db)
(k 5 10 0x2b54f2c220a4848391d55423a678f71ce4253d1212124f48e98e27a314a795523a5148384796a2bd13))

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000002080080000210004040001000000000000000000001, 0x801020c40a000c7149200000000000000000000000000) :=
(br 81
(k 0 0 0x0)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x4801020c48a201c7149200001000000000000000000000) :=
(br 191
(k 4 6 0x2bd1d312484136bd9261f647559)
(k 5 11 0xc52b209b384bd867973266514689555650705651126253c6d9ce43c8e88710f33cfb))

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x801020c48a201c7149200001000000000000000000000) :=
(br 182
(k 4 8 0x5d8c718a4253d2aa51444531)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x801020c48a200c7149200001000000000000000000000) :=
(br 128
(k 3 4 0x10719e3dc26cc7)
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x801020c40a200c7149200001000000000000000000000) :=
(br 147
(k 0 0 0x0)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x801020c40a000c7149200001000000000000000000000) :=
(br 137
(k 5 8 0x2ec4c48e945132678274af14531c5113d15d2aa51487ada4982d4cf18e34501)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x801020c40a000c7149200000000000000000000000000) :=
(br 84
closed0_42
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000002080080000210004040000000000000000000000001, 0x1020c40a000c7149200000000000000000000000000) :=
(br 179
closed0_40
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000002800080000210004040000000000000000000000001, 0x10a0c40a000cf149200000010000000000000000000) :=
(br 153
(k 5 10 0x23a28a9395d29a48d7d1b52ba5156920a55415a548c9a0249d5f)
(k 5 8 0xab28a23c569751754447d89890723a2ea41d63091574568b195d5553d))

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000002800080000210004040000000000000000000000001, 0x10a0c40a000cf149200000000000000000000000000) :=
(br 76
(k 4 8 0x1632ba424a49890fb1ce2448395524e99905)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000000002000080000310004040000000000000000000000001, 0x18a0c40a000cf149200800000000000000000000000) :=
(br 78
(k 4 7 0x17629490883a8a31424644c2c98eba911)
(k 5 14 0x478591e45698e314558fb5d443cb491d24e45d3f14d17644c9f94527a4c4cf0cf63444456ac61b62b521))

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000000002004080000210004040000000000000000000000001, 0x418e0c40a001cf149200800000000000000000000000) :=
(br 177
(k 4 8 0x4240b241caa95a314a715526248d6b089aea4c4d1)
(k 5 10 0x39c679f641c45caf8a908494e44d1d1112ed5711d20e9f8912aa26661d0f))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000002004080000210004040000000000000000000000001, 0x418a0c40a001cf149200800000000000000000000000) :=
(br 162
(k 3 4 0xfb2e62151d)
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000002004080000210004040000000000000000000000001, 0x18a0c40a001cf149200800000000000000000000000) :=
(br 174
(k 4 10 0x262b695f131384ca8c52ea514aa90f)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000002000080000210004040000000000000000000000001, 0x18a0c40a001cf149200800000000000000000000000) :=
(br 158
closed0_55
(k 4 5 0x21243c888cf0aaa4244507))

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000002000080000210004040000000000000000000000001, 0x18a0c40a000cf149200800000000000000000000000) :=
(br 128
closed0_52
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000002000080000210004040000000000000000000000001, 0x18a0c40a000cf149200000000000000000000000000) :=
(br 95
(k 5 9 0x19e5d48e8a314e344888ad05d5115748788389951457d571ce15628c5d89933d3d)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000002000080000210004040000000000000000000000001, 0x10a0c40a000cf149200000000000000000000000000) :=
(br 167
closed0_51
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000002000080000210004040000000000000000000000001, 0x10a0c40a000c7149200000000000000000000000000) :=
(br 123
(k 5 8 0x9390105cd312024151723c23a5cca70e633c14a4fc3da3a48c48ca72ad07)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000003040000000210004040000000000000000000000001, 0x10000200180c802000c7149000000000000000000000000000) :=
(br 144
(k 3 6 0xce9012fe3eca68d7)
(k 5 12 0xd749c9e9331ce8c95f0e772c2241325f8fb474999860bf19e8e8d75cc918939132864ec918d11f657c81))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000003040000000210004040000000000000000000000001, 0x100002001808802000c7149000000000000000000000000000) :=
(br 154
(k 2 3 0x2fead985)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000003040000000210004040000000000000000000000001, 0x2001808802000c7149000000000000000000000000000) :=
(br 196
(k 0 0 0x0)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000003040000000210004040000000000000000000000001, 0x2001008802000c7149000000000000000000000000000) :=
(br 163
(k 1 1 0x135)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000003040000000210004040000000000000000000000001, 0x1008802000c7149000000000000000000000000000) :=
(br 177
(k 2 2 0x48d3d)
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x60158ae822000cf149000000000000000000000000000) :=
(br 158
(k 5 10 0x2ac678c30878851b662445d6b274b388091d0d76246d9a690959)
(k 5 10 0x43c438ab2be5a43f8be99e2f2634b3ab210f174408d723a0a51a680986ad8db))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x60158ae802000cf149000000000000000000000000000) :=
(br 145
(k 3 6 0xb6b6221ec4a425653d)
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x20158ae802000cf149000000000000000000000000000) :=
(br 178
(k 3 7 0xd33149e8cf30248d1d)
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x20150ae802000cf149000000000000000000000000000) :=
(br 163
(k 3 5 0xb2b1221480975)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x20150ae802000c7149000000000000000000000000000) :=
(br 123
(k 4 12 0x4042fc67a3a564afa4e48cc49471a2202a1981)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x150ae802000c7149000000000000000000000000000) :=
(br 177
(k 3 6 0x44cacb6226470975)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x1508e802000c7149000000000000000000000000000) :=
(br 157
(k 3 7 0x14a3dc878cf474c4959)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x1500e802000c7149000000000000000000000000000) :=
(br 159
(k 4 7 0x2b6276344a393d1c28e989)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x1500c802000c7149000000000000000000000000000) :=
(br 153
(k 4 12 0x8798653cbf90118e33cba8d71ee2ad19)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x15008802000c7149000000000000000000000000000) :=
(br 154
(k 5 11 0x1625947b8d721e21e2a4698812461ae5887b9c24c8878ab1c490947)
closed0_74)

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x11008802000c7149000000000000000000000000000) :=
(br 166
(k 4 8 0x5cc6b9011792764d55b31a5a4b2933)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x1008802000c7149000000000000000000000000000) :=
(br 168
closed0_65
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000002040000000210004040000000000000000000000001, 0x8802000c7149000000000000000000000000000) :=
(br 164
(k 5 12 0x1a25e4a78db49c9d93d266204c48c49592ea9a88e8cf24e4d4999512025d4c3)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000002028000000210004040100000000000000000000001, 0x10080408802000c7149000000000040000000000000000) :=
(br 105
(k 3 4 0x1ee56ca88cf)
(k 5 11 0x584989171524247d81eeb29b639c9896a17e2165aa2241c26a738fb17e8784896d2c249c20d3123a544cf))

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000002028000000210004040100000000000000000000001, 0x10080408802000c7149000000000000000000000000000) :=
(br 66
(k 3 5 0x98a5a184ba951)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000002028000000210004040100000000000000000000001, 0x80408802000c7149000000000000000000000000000) :=
(br 180
(k 3 7 0x4d46497920e58485951)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000002028000010210004040000000000000000000000001, 0x80408802008c7149200100000000000000000000000) :=
(br 95
(k 4 8 0x1223144c87314e2748588f)
(k 5 9 0x117326294b135c39c4c44e88f244bb10f23a49ca70e717643cc503897636d35))

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000002028000010210004040000000000000000000000001, 0x80408802008c7149000100000000000000000000000) :=
(br 105
(k 3 6 0x4b49891726a498db)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000002028000000210004040000000000000000000000001, 0x80408802108c7149000900000000000000000000000) :=
(br 180
(k 4 11 0x6d90e9691e2048990924e3ec8b8e7)
(k 5 10 0x35c45ccf036d19262418fb24426a4748096b33c4c8db2d4738739791a23ec33d012c245d0f))

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000002028000000210004040000000000000000000000001, 0x80408802108c7149000100000000000000000000000) :=
(br 95
(k 4 12 0x23cb591713249c5399e35c4588799239c2ed69)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000002028000000210004040000000000000000000000001, 0x80408802008c7149000100000000000000000000000) :=
(br 136
closed0_83
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000002028000000210004040000000000000000000000001, 0x80408802000c7149000100000000000000000000000) :=
(br 131
(k 2 2 0x878e7)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000002028000000210004040000000000000000000000001, 0x80408802000c7149000000000000000000000000000) :=
(br 92
closed0_81
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000002028000000210004040000000000000000000000001, 0x408802000c7149000000000000000000000000000) :=
(br 171
(k 5 10 0x6b90639cdb1f645c85847d3523a294474a8a225d85d9072fc42c5d9170e63eccf)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000003020000800210004040000000000000000000000001, 0x20000000000488802020c7149000800000000000000000000000) :=
(br 185
(k 4 7 0x36c439160bb33c830b60e129c7b97f1ae56907)
(k 5 12 0x2044e8e111e21cc094d36c28c398bb116678f70bb24c30a4f4ab99e41daf))

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000003020000800210004040000000000000000000000001, 0x488802020c7149000800000000000000000000000) :=
(br 205
(k 4 9 0x16ca736c3887f06651c678d7)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000003020000800210004040000000000000000000000001, 0x488802000c7149000800000000000000000000000) :=
(br 133
(k 1 1 0xd7)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000003020000800210004040000000000000000000000001, 0x488802000c7149000000000000000000000000000) :=
(br 95
(k 3 5 0x5d9ae33c8390b)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x2000000000000000030200000002100040c0000000000000000000000001, 0x48880a000c7149200800000000000000000000000) :=
(br 160
(k 2 2 0x49cad)
(k 5 14 0x838b9176418b98aea625b4b29072764f4a71f642c898c091317628d1d12727a4c88e9652164852d))

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x2000000000000000030200000002100040c0000000000000000000000001, 0x48880a000c7149000800000000000000000000000) :=
(br 105
(k 1 1 0xa7)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000003020000000210004040000000000000000000000001, 0x48880a000c7149000800000000000000000000000) :=
(br 103
closed0_95
(k 5 9 0x14725a0a728cbd95739c7b839d211262ed3b07ba623f91d))

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000003020000000210004040000000000000000000000001, 0x48880a000c7149000000000000000000000000000) :=
(br 95
(k 5 12 0x49cb39210e74f46889916557444493a5a0cf464f720e1268e90b)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000000000003020000000210004040000000000000000000000001, 0x488802000c7149000000000000000000000000000) :=
(br 143
closed0_93
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000002020000800210004040000010000000000000000001, 0x10488802000c7149000000000000000000000000000) :=
(br 81
(k 5 11 0x1ae24e4e95521e4f48e9ab0bf15229d2d1814243590b)
(k 5 12 0x1c26d87087113a42ccf18e3445f884a820db20cb98d717e9387b91614e33c458bf22e3dd07))

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000002030000800210004040000000000000000000000001, 0x10488802000cf149000000010000000000000000000) :=
(br 81
(k 4 11 0x2be5cc2f8c724e51cdb2162fc31c4e95f17e67893)
(k 5 10 0x15f22e5d8831262fc4042a91713a67909117384424c9))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000002030000800210004040000000000000000000000001, 0x10488802000c7149000000010000000000000000000) :=
(br 123
(k 0 0 0x0)
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000002024000800210004040000000000000000000000001, 0x10588802000c7149000000010000000000000000000) :=
(br 81
(k 4 8 0x2b244d5d22c2b46ba12534ba8d1)
(k 5 9 0x2125549a833c5d94e424e1122116588c490918e688aa8c719e4746b8bf22e43d07))

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000002020000800210004040000200000000000000000001, 0x105c8802000c7149100000010040000000000000000) :=
(br 90
(k 4 7 0xbfaea47490883a9a2ec204db)
(k 5 9 0x67ae62fc8785ac69caa947574ab9169a8458a721633c51d7311d2fc8786d88b57d2d))

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000000002020000800210004040000200000000000000000001, 0x105c8802000c7149000000010040000000000000000) :=
(br 104
(k 0 0 0x0)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802808c7149080000210840000000000000000) :=
(br 95
(k 3 4 0x21629c488b5)
(k 5 10 0x3dc29c3245897220407e20caf8d718e4393a6d89685b12c14e9695d2d2484d787f21e35c93))

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802808c7149080000210040000000000000000) :=
(br 71
(k 4 7 0x1b631c31ca921e57c5f927)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802008c7149080000210040000000000000000) :=
(br 139
(k 0 0 0x0)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802008c7149000000210040000000000000000) :=
(br 103
(k 4 12 0x10e2ec70b025dc93a5a524bc86d88329c4e917)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802000c7149000000210040000000000000000) :=
(br 131
(k 4 8 0xc719e43ca717e1c48b88f)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802000c7149000000010040000000000000000) :=
(br 81
closed0_104
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x105c8802000c7149000000010000000000000000000) :=
(br 66
(k 5 9 0x4847b83845292129c5a836d693448589394712633c8592128d2d)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x10588802000c7149000000010000000000000000000) :=
(br 158
closed0_102
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x10488802000c7149000000010000000000000000000) :=
(br 160
closed0_101
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000002020000800210004040000000000000000000000001, 0x10488802000c7149000000000000000000000000000) :=
(br 76
closed0_99
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000002020040000210004040000010000000000000000001, 0x1148888a000cf149100000000000000000000000000) :=
(br 88
(k 3 4 0xcf14f1ce8c93d)
(k 5 12 0x28e5c484a7a42c29c858d715236c6993a04653b294ba95512a5053d2ee474bf0568c727a7088128234ccf))

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000002020040000210004040000010000000000000000001, 0x1148880a000cf149100000000000000000000000000) :=
(br 147
(k 0 0 0x0)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000002020040000210004040000010000000000000000001, 0x1148880a000c7149100000000000000000000000000) :=
(br 123
(k 2 3 0x2d45493d)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000002020040000210004040000000040000000000000001, 0x81148880a000c7149100100010000000000000000000) :=
(br 103
(k 4 6 0x14e42c908e711e27a42ca3)
(k 5 11 0x2b45d88b16a18c1cc4e852a2228c8e9262046490b0c714e4387094d2323dcdb))

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000002020040000210004040000000040000000000000001, 0x81148880a000c7149100000010000000000000000000) :=
(br 92
(k 4 8 0x594db282324678888b54c4ba91d)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000002020040000210004040000000040000000000000001, 0x1148880a000c7149100000010000000000000000000) :=
(br 175
(k 3 6 0x5a8ad23222c858f7)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000002020040000230004040000000000000000000000001, 0x1158880a000c7149100000010040000000000000000) :=
(br 136
(k 4 6 0x6b8b10a697651d4f0c71a6478db)
(k 5 11 0x4ecb691d684b2880a9e5dc21e5a59f2ea4254710f2e25a48492159c9e8e7))

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1958880a000e7149100040010040000000000000000) :=
(br 135
(k 5 10 0xc39471c233c9a98b0b88934ecc58e62e414a8091926a4191d)
(k 5 12 0x27ac38464cf2ea445472164749386792722c8482ed8957c464f7))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1158880a000e7149100040010040000000000000000) :=
(br 167
(k 5 9 0xb290f4049e8f70f722c84931071116474af94d2764d511)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1158880a000e7149100000010040000000000000000) :=
(br 90
(k 5 11 0x10129a42c9a99e2046d9311ce2162fc588db1ce8881cc4099e39ca3)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1158880a000c7149100000010040000000000000000) :=
(br 125
closed0_121
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1148880a000c7149100000010040000000000000000) :=
(br 160
(k 3 7 0x26a8890b1ee49c80975)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1148880a000c7149100000010000000000000000000) :=
(br 66
closed0_120
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1148880a000c7149100000000000000000000000000) :=
(br 76
closed0_117
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1048880a000c7149100000000000000000000000000) :=
(br 164
(k 5 9 0x13529ca38b52024c4a090912718516aa38aa97523a809412124c4a3)
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000000002020040000210004040000000000000000000000001, 0x1048880a000c7149000000000000000000000000000) :=
(br 104
(k 5 11 0x1ee07390636d11232a795f0e72325c4589011761cea390b1a6878859271ce3dcbf)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000000002030000000210004040000000000000000000000001, 0x10488c0a000cf149200000000000000000000000000) :=
(br 95
(k 4 6 0x13244433c8b2d22aeba927)
(k 5 10 0x4e90918e33c2127394728c30a6849094f51d2713244498844ca7a7a56c858ae92133d35))

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000000002030000000210004040000000000000000000000001, 0x10488c0a000c7149200000000000000000000000000) :=
(br 123
(k 0 0 0x0)
closed0_131)

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000000002020400000210004040000000000000000000000001, 0x400090589c0e000cf149200000000000000000000000000) :=
(br 144
(k 5 8 0xcf20e36cafb0e17f14e1bd29d7b4f4c095b0b9a9e5dc8991151c9d)
(k 4 9 0x4594f1812d25e488a8e0e68595914756d5d))

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000000002020400000210004040000000000000000000000001, 0x400090588c0e000cf149200000000000000000000000000) :=
(br 152
(k 2 3 0x53cae911)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000000002020400000210004040000000000000000000000001, 0x400090588c0e000c7149200000000000000000000000000) :=
(br 123
(k 3 6 0x1262ec4593a1cd19)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000000002020400000210004040000000000000000000000001, 0x90588c0e000c7149200000000000000000000000000) :=
(br 186
(k 2 3 0x5fc6b961)
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000000002020400000210004040000000000000000000000001, 0x90588c0a000c7149200000000000000000000000000) :=
(br 142
(k 0 0 0x0)
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000000002020400000210004040000000000000000000000001, 0x10588c0a000c7149200000000000000000000000000) :=
(br 171
(k 5 10 0xfb1b657ca50db1f67382f6888a3574bb06d90f61c7d975222a39650db18e858f7)
closed0_137)

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000000002020100000210004040000000000000000000000001, 0x1058cc0a000cf149200000000000000000000000000) :=
(br 95
(k 4 8 0xa519eae92114649c828e7)
(k 5 9 0x30249c739469091109d13d22e8498123aab8a78275652b4738b294655c34abfa123155d))

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000000002020100000210004040000000000000000000000001, 0x1058cc0a000c7149200000000000000000000000000) :=
(br 123
(k 4 7 0xb50e72e6b298157484905)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x9058dc0a010cf149200000000000000000000000000) :=
(br 147
(k 5 13 0x14723a41c4c8ad226444b69010808ca905275212eaae96529221e5954d)
(k 5 11 0x19e06535c679ab1762fd3d0518a72da9e90b053d7b714b094d2766290515a4e91d))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x9058dc0a010c7149200000000000000000000000000) :=
(br 123
(k 2 3 0x2b2ae905)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x9058dc0a000c7149200000000000000000000000000) :=
(br 132
(k 4 6 0x6295511729ebd873a7690927)
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x1058dc0a000c7149200000000000000000000000000) :=
(br 171
(k 5 11 0x3224145699548419e0fe2fc689174f51d5d422c2b53b16a5f4a3843d3d47482b0e2be39c9d9274247b949)
closed0_143)

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x1058cc0a000c7149200000000000000000000000000) :=
(br 152
closed0_140
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x10588c0a000c7149200000000000000000000000000) :=
(br 154
closed0_138
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x10488c0a000c7149200000000000000000000000000) :=
(br 160
closed0_132
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000000000002020000000210004040000000000000000000000001, 0x10488c0a000c7149000000000000000000000000000) :=
(br 105
(k 5 11 0x2aa9092726a2fc4751704389d2ec5388f18a0fe5fc838a72c449cae93d2646d88391757d11)
closed0_147)

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000000000002010000000610004040000000000000000000000001, 0x608802000c7149000000000000000000000000000) :=
(br 168
(k 3 4 0x8f899aea42981)
(k 5 14 0x2bc274678936348c8c71752be49cd722e2122bca92aa8f86b8cf30a45c49a1624e384b493f44c63d5b))

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x117ac802000c7149000000000000000000000000000) :=
(br 153
(k 5 13 0x3843f88f21e2ac4991747c7d8e71ee1b62ac4990f1cea790b)
(k 4 9 0x19e6d90908f0f25791d2421272bc8c93a1b6858b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x1178c802000c7149000000000000000000000000000) :=
(br 157
(k 2 2 0x898fb)
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x178c802000c7149000000000000000000000000000) :=
(br 168
(k 4 9 0x3b8cf0fe39c4788f95e4ec31649d1f2b699985)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x1788802000c7149000000000000000000000000000) :=
(br 154
(k 5 7 0x116266518910af26413a578cf21e1d8a590f22639c559260cf47ca9)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x788802000c7149000000000000000000000000000) :=
(br 164
(k 4 6 0x26a4ecad89b1174cc4cd0f)
closed0_153)

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x708802000c7149000000000000000000000000000) :=
(br 159
(k 5 11 0x35c1446b91747c5495514f21e30c9393313644c5311e2267d909)
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x200000000000000002000000000610004040000000000000000000000001, 0x608802000c7149000000000000000000000000000) :=
(br 160
closed0_149
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x200000000004000002010000010210004040000000000000000000000001, 0x60d802024c7149000000000000000000000000000) :=
(br 163
(k 3 6 0x3d936a78af4b44055d)
(k 5 11 0x4044f49315e4b424e80a9e39c27a91927226c69791332d25755b14d25a6489e8e72b644d51))

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200000000004000002010000010210004040000000000000000000000001, 0x60d802004c7149000000000000000000000000000) :=
(br 133
(k 2 2 0xa3927)
closed0_157)

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200000000000000002010000010210004040000000000000000000000001, 0x60d802004c7149000000000000000000000000000) :=
(br 194
closed0_158
(k 5 9 0x1012ba5349390b13d276524bf1474b44b4938d7216a7913))

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x200000000000000002010000010210004040000000000000000000000001, 0x609802004c7149000000000000000000000000000) :=
(br 154
(k 4 7 0xe744c42cd71f64b499927)
closed0_159)

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x200000000000000002010000010210004040000000000000000000000001, 0x608802004c7149000000000000000000000000000) :=
(br 152
(k 3 4 0x2b651c5593d)
closed0_160)

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x200000000000000002010000000210004040000000000000000000000001, 0x40608802104c7149000000000000000000000000000) :=
(br 87
(k 4 8 0x12d2324c4908264db19e1ae498b518e3251f)
(k 5 10 0x2624b4634a584b50131c14b2752d2126b9310c73251f24217530a2d480afa32517))

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x200000000000000002010000000210004040000000000000000000000001, 0x608802104c7149000000000000000000000000000) :=
(br 170
(k 4 8 0x1362a47090b1ce22e39c8f9754f49f979)
closed0_162)

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x200000000000000002010000000210004040000000000000000000000001, 0x608802004c7149000000000000000000000000000) :=
(br 136
closed0_161
closed0_163)

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x400070fc12004c7149004000000000000000000000000) :=
(br 143
(k 5 10 0x5a46b8f72e642483835cc695a056aea644c6891474c290a9e927)
(k 4 8 0x4fd3d09f95a19e4048530244458aea2324fd27))

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x400070fc02004c7149004000000000000000000000000) :=
(br 144
(k 0 0 0x0)
closed0_165)

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x400070dc02004c7149004000000000000000000000000) :=
(br 153
(k 4 8 0xaf95a56c7d92707b8af19e4051d20e8f921)
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x70dc02004c7149004000000000000000000000000) :=
(br 178
(k 4 8 0x2764cc8892730a5ccb6967)
closed0_167)

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x70dc02004c7149000000000000000000000000000) :=
(br 98
(k 5 10 0xc34f49d93f1020999ae41c9396230c35caf202888bb)
closed0_168)

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x70d802004c7149000000000000000000000000000) :=
(br 150
(k 4 10 0xa628c6b88f2451f24246473911)
closed0_169)

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x709802004c7149000000000000000000000000000) :=
(br 154
(k 5 9 0x738f727e42c5fd07127444c092d099afe2be2647d8af1265a44cd2d2b51f)
closed0_170)

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x200000000000000003400000000210004040000000000000000000000001, 0x708802004c7149000000000000000000000000000) :=
(br 152
(k 4 8 0x1ae8f95727649c7390b11f1a560535)
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x200000000000000003000000010210004040000000000000000000000001, 0x478cc02004c7149000000000000000000000000000) :=
(br 163
(k 3 6 0x939131f634c73971)
(k 5 10 0x90923121246af88986ba0e314af2fe2fc5fc2b28395f2bc4ec919272fca59494744cc8393b24eae965))

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x200000000000000003000000010210004040000000000000000000000001, 0x470cc02004c7149000000000000000000000000000) :=
(br 159
(k 5 12 0xd720eae91d2ca036da534e404898e648cb2a3aab8399732cab4927)
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x200000000000000003000000010210004040000000000000000000000001, 0x4708c02004c7149000000000000000000000000000) :=
(br 154
(k 5 11 0x4fcbda7a3eca39330399ae908e724e24e2ec7d94727e898b993f10251c6189f9a7276498e70992fcc5)
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x200000000000000003000000010210004040000000000000000000000001, 0x4708802004c7149000000000000000000000000000) :=
(br 150
(k 4 7 0x1ae1274647d93d6149a965)
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x200000000000000003000400000210004040000000000000000000000001, 0x40001005f08802104c7149010000000000000000000000000) :=
(br 172
(k 3 5 0x47d912f25d5b1)
(k 5 13 0x44c2f8af06795a2055b23e57439c6b89a59411f2b4ba8994746b831ad65745382b462a3a35c4d2ca604bf))

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x200000000000000003000400000210004040000000000000000000000001, 0x40001005f08802104c7149000000000000000000000000000) :=
(br 100
(k 3 4 0x11d15947cc0913)
closed0_177)

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x200000000000000003000400000210004040000000000000000000000001, 0x40000005f08802104c7149000000000000000000000000000) :=
(br 176
(k 3 6 0x35c1468e97f27e44cbf)
closed0_178)

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x200000000000000003000400000210004040000000000000000000000001, 0x40000004f08802104c7149000000000000000000000000000) :=
(br 164
(k 3 4 0x1614749397f)
closed0_179)

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x200000000000000003000400000210004040000000000000000000000001, 0x4f08802104c7149000000000000000000000000000) :=
(br 194
(k 2 2 0x55933)
closed0_180)

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x200000000000000003000400000210004040000000000000000000000001, 0x4708802104c7149000000000000000000000000000) :=
(br 163
(k 0 0 0x0)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x4fae802105c7149000000000000000000000000000) :=
(br 172
(k 3 4 0x1192466251f)
(k 5 12 0x1025690a8e96d2120d62046b98a2544746b91316332a5b4a59132944c9491192546297e1b648d85))

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x4fae802104c7149000000000000000000000000000) :=
(br 128
(k 4 6 0x17e1ac30e9192130c6b8a7)
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x4f8e802104c7149000000000000000000000000000) :=
(br 157
(k 4 10 0x18629c438c92fc678d71b63ed1d)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x4f8c802104c7149000000000000000000000000000) :=
(br 153
(k 4 6 0x13b20256447c6b8cf1ceae965)
closed0_185)

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x478c802104c7149000000000000000000000000000) :=
(br 163
(k 0 0 0x0)
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x470c802104c7149000000000000000000000000000) :=
(br 159
(k 4 11 0x17923e4ec628d7474999652d223293909)
closed0_187)

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x4708802104c7149000000000000000000000000000) :=
(br 154
closed0_182
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x200000000000000003000000000210004040000000000000000000000001, 0x4708802004c7149000000000000000000000000000) :=
(br 136
closed0_176
closed0_189)

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x9170980a004c7149000002210000000000000000000) :=
(br 153
(k 3 4 0x186838fb1552b61ed2d)
(k 5 12 0x16a31cc092d01c258cad2222c4fb2d690a7a24e5744992d56c484ad92d20e6190b))

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x9170980a004c7149000002200000000000000000000) :=
(br 76
(k 4 6 0x1271554cc2325690756c8593d)
closed0_191)

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x91709802004c7149000002200000000000000000000) :=
(br 143
(k 5 9 0x22c4b44f2d20e4384910f72c43983dc938d72ec618c70fc30d07)
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x11709802004c7149000002200000000000000000000) :=
(br 171
(k 3 5 0x1192425a4c4981)
closed0_193)

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x11709802004c7149000002000000000000000000000) :=
(br 81
(k 5 8 0x2666050721649c5d4d590f44c968938c31162bc5a85b58141d1f)
closed0_194)

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x11708802004c7149000002000000000000000000000) :=
(br 152
(k 4 9 0x8598111f2163dc47c7b90b24ea793d1522d4ad)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x10708802004c7149000002000000000000000000000) :=
(br 164
(k 4 6 0x8f92711f5a4614274ad1f657d8104e88147d2d)
closed0_196)

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x200000000000000002400400000210004040000000000000000000000001, 0x10708802004c7149000000000000000000000000000) :=
(br 85
(k 5 9 0x58c6392713113d3ec859791460f716abf9311468f95a41c26630d070fb444c9)
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x200000000000000002400000000210004050000000040000000000000001, 0x5070c802004c7149000200000010000000000000000) :=
(br 85
(k 4 6 0x1f65ac89893a6220e8f93f)
(k 5 11 0x2be8e92d24e22c49d312424648b84b44eb6241cb49752421f64c449a2257847d652ea1ccc3))

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x200000000000000002400000000210004050000000040000000000000001, 0x5070c802004c7149000000000010000000000000000) :=
(br 93
(k 2 2 0x80895)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x200000000000000002400000000210004050000000000000000000000001, 0x5070c802004c7149000000000050000000000000000) :=
(br 74
(k 5 8 0x939111114b49093f0fb2f2445310ab22e3ec4989b186998bb)
(k 4 9 0x6190922e44c7d82022886b4448396d21222565))

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x200000000000000002400000000210004050000000000000000000000001, 0x5070c802004c7149000000000010000000000000000) :=
(br 66
closed0_200
closed0_201)

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x200000000000000002400000000210004050000000000000000000000001, 0x5070c802004c7149000000000000000000000000000) :=
(br 64
(k 4 9 0x2a51f4c48491d1625d483921)
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x200000000000000002400000000210004050000000000000000000000001, 0x1070c802004c7149000000000000000000000000000) :=
(br 170
(k 3 6 0x2a41364c47f152568bb)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x200000000000000006400000000210004040000000000000000000000001, 0x1070c802004c7149010000000000000000000000000) :=
(br 86
(k 5 10 0xf7384afa3a2b6969070e14c42ecb6a4213f27a708a9169484b693147c25a6d9311c23dd0b)
(k 4 12 0x18a35d1d292484db22e3dc5797d2d622e5ad33))

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x200000000000000002400100000210004040000000000000000000000001, 0x5070c812004c7149010000000000000000000000000) :=
(br 86
(k 5 12 0xcd8d74b4c6a4e0f72ae8f8e724e474e12da60485826645c6516a968e72a565)
(k 5 8 0x3148f45d7f12d16a314af0b53ec464858c553c3ed57))

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x200000000000000002400100000210004040000000000000000000000001, 0x5070c802004c7149010000000000000000000000000) :=
(br 144
(k 0 0 0x0)
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x200000000000000002400040000210004040000000000000000000000001, 0x5170d802104e7149010000000010000000000000000) :=
(br 167
(k 5 12 0x23db313639c10f23d01162674c284648f1244e92116a6d847d692426056b)
(k 4 8 0x84838501604b48b52428f89b))

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x200000000000000002400040000210004040000000000000000000000001, 0x5070d802104e7149010000000010000000000000000) :=
(br 164
(k 4 7 0x1c218e43c9989b404588b5)
closed0_208)

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x200000000000000002400040000210004040000000000000000000000001, 0x5070d802104e7149010000000000000000000000000) :=
(br 64
(k 0 0 0x0)
closed0_209)

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x200000000000000002400040000210004040000000000000000000000001, 0x5070d802104c7149010000000000000000000000000) :=
(br 125
(k 3 5 0x428b51ce70871)
closed0_210)

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x200000000000000002400040000210004040000000000000000000000001, 0x5070d802004c7149010000000000000000000000000) :=
(br 136
(k 4 8 0x202ad8578bb2322d4b292753c4041a67d91935cb1)
closed0_211)

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x200000000000000002408000000210004040000000000000000000000001, 0x5070dc82004c7149010000000000000000000000000) :=
(br 132
(k 3 6 0x4f51d22e5b47d913)
(k 5 15 0x35c1c2ba95d2b48880ab2968faea3147b9114646995f302694694b4ae68e8838ad1525e41ae8eae26253d))

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x200000000000000002408000000210004040000000000000000000000001, 0x5070dc02004c7149010000000000000000000000000) :=
(br 147
(k 4 8 0x1c2344b09a52ba4248899b)
closed0_213)

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x200000000000000002400200000210004040000000000000000000000001, 0x5178dc8a004c7149010000000000000000000000000) :=
(br 167
(k 3 6 0x31c2c9111ae2129097d)
(k 5 11 0x474d59711ee384849070f758441c8887d92157d5b0838fb31c41c8f1b620e6b93621e3dd79))

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x200000000000000002400200000210004040000000000000000000000001, 0x5078dc8a004c7149010000000000000000000000000) :=
(br 164
(k 0 0 0x0)
closed0_215)

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x200000000000000002400200000210004040000000000000000000000001, 0x5078dc0a004c7149010000000000000000000000000) :=
(br 147
(k 2 2 0x908d7)
closed0_216)

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x200000000000000002402000000210004040000000000000000000000001, 0x5878fc0a004c7149010000000000000000000000000) :=
(br 87
(k 4 7 0x15a45c738f724e41c35cd3)
(k 5 12 0x19e21c5d9011ee6d91124249cad821e58a221326d9ae27a2ec8990112120e678f711e49d8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x200000000000000002402000000210004040000000000000000000000001, 0x5078fc0a004c7149010000000000000000000000000) :=
(br 167
(k 3 6 0x445212ca5d44c907)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x5078fc0a004c7149010000000000000000000000000) :=
(br 157
closed0_219
(k 5 9 0x952e228cab9112f211144c8b88163484838454961314c497136a2b521))

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x5078dc0a004c7149010000000000000000000000000) :=
(br 153
closed0_217
closed0_220)

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x5078dc02004c7149010000000000000000000000000) :=
(br 143
(k 5 10 0x21215f4749095a31a344588345191c2a49892ca2149083c88f242244484b141d3d)
closed0_221)

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x5070dc02004c7149010000000000000000000000000) :=
(br 159
closed0_214
closed0_222)

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x5070d802004c7149010000000000000000000000000) :=
(br 150
closed0_212
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x5070c802004c7149010000000000000000000000000) :=
(br 152
closed0_207
closed0_224)

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x200000000000000002400000000210004040000000000000000000000001, 0x1070c802004c7149010000000000000000000000000) :=
(br 170
closed0_205
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x200000000000000002000400010210004040000010000000000000000001, 0x414708c02004c7149000000200000000000000000000) :=
(br 158
(k 4 7 0x8721658cb591335c31d47)
(k 5 10 0x11320e60418e30d191f699853c899f622ca588988720ed3a8e56c43c5f89d15631cab9472d256d0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x200000000000000002000400010210004040000010000000000000000001, 0x14708c02004c7149000000200000000000000000000) :=
(br 174
(k 3 6 0xbf35cb1a3244c29cb1)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x200000000000000002000400010210004040000010000000000000000001, 0x14708802004c7149000000200000000000000000000) :=
(br 150
(k 2 3 0x56ca390b)
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x40000814708c02004c7149000002210080000000000000000) :=
(br 157
(k 5 10 0xfb20e30c41ca494e10f484aea7a4c4464ab93f42c898ae98753c41c3d9212ba49d5b)
(k 5 10 0x878d318e64c930f630c30cbf0bf41c0ae1c4db0c70c71c4539262fc24c9390b17e31cad16241c75))

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x40000814708c02004c7149000002210000000000000000000) :=
(br 67
(k 4 6 0x4845d94715742c464a78d720e3887b)
closed0_230)

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x40000814708c02004c7149000000210000000000000000000) :=
(br 85
(k 4 10 0x7393f2ae5d43d93b4f449c73a6617e85893)
closed0_231)

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x40000014708c02004c7149000000210000000000000000000) :=
(br 175
(k 4 10 0xae93318a49c6390713327441c62b6216a5f8b1)
closed0_232)

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x14708c02004c7149000000210000000000000000000) :=
(br 194
(k 5 8 0x2ae49ca395f0e22ea42cad94718ab48b913321651d81)
closed0_233)

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x14708802004c7149000000210000000000000000000) :=
(br 150
(k 3 5 0xc75fcd71332b67d96b)
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x14708802004c7149000000200000000000000000000) :=
(br 76
closed0_229
closed0_235)

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x200000000000000002000400010210004040000000000000000000000001, 0x14708802004c7149000000000000000000000000000) :=
(br 81
(k 5 13 0x27a4cc64a0e4c4b990b07f2662bc39ab624e2ed130c751c8781cebc8bf18a8395b26251c498a3a264e92d)
closed0_236)

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x200000000000000012000000010210004040010000000000000000000001, 0x1570c802004c7149004000000000000000000000000) :=
(br 150
(k 5 9 0x4c447834d3d2667d92727e5d4594ba93d1f6ad87d9191b64f54f)
(k 4 6 0xa397321e4844fc7d9314743ecb28d32326353d))

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x200000000000000002000040010210004040010000000000000000000001, 0x11570c812004c7149004008000000000000000000000) :=
(br 71
(k 5 15 0x998ca6b85523228c2d8a526c558bb16a30c1ce3194e21e39cfb)
(k 4 7 0x1362ecd716a1321ec878a516a53835cb4a324f4a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x200000000000000002000040010210004040010000000000000000000001, 0x11570c812004c7149004000000000000000000000000) :=
(br 87
(k 4 7 0x27a2da34cb492759423c4e8fb29451cb5)
closed0_239)

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x200000000000000002000000010210004040010000000000000000000001, 0x1011570cc12004c7149004000000000000000000000000) :=
(br 174
(k 5 10 0x53d6510134a4fc87965625232765e416a9f97f16553d31)
(k 4 11 0x15f22e079276d882051d5e4a50ea625752629e8b5))

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x200000000000000002000000010210004040010000000000000000000001, 0x11570cc12004c7149004000000000000000000000000) :=
(br 180
(k 0 0 0x0)
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x200000000000000002000000010210004040010000000000000000000001, 0x11570c812004c7149004000000000000000000000000) :=
(br 150
closed0_240
closed0_242)

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x200000000000000002000000010210004040010000000000000000000001, 0x11570c802004c7149004000000000000000000000000) :=
(br 144
(k 2 2 0x968b5)
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x200000000000000002000000010210004040010000000000000000000001, 0x1570c802004c7149004000000000000000000000000) :=
(br 172
closed0_238
closed0_244)

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x200000000000000002000000010210004040010000000000000000000001, 0x1570c802004c7149000000000000000000000000000) :=
(br 98
(k 5 13 0x2ac9886b83b05292653d792fa594ba91713323ac89192625653d)
closed0_245)

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x200000000000000002000000010210004050000000000000000000000001, 0x1570c81200cc7149000010004000000000000000000) :=
(br 66
(k 4 7 0x85a664047d8989011f6ad87d8988a6a7913)
(k 5 12 0xa794713f5748097511a6147d91910126642c43cc30b893b29cd717617e35ca329489961))

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x200000000000000002000000010210004050000000000000000000000001, 0x1570c81200cc7149000010000000000000000000000) :=
(br 74
(k 3 7 0x1465a4a78ab0f635d2d)
closed0_247)

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x200000000000000002000000010210004050000000000000000000000001, 0x1570c812004c7149000010000000000000000000000) :=
(br 131
(k 0 0 0x0)
closed0_248)

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x200000000000000002000000010210004050000000000000000000000001, 0x1570c802004c7149000010000000000000000000000) :=
(br 144
(k 0 0 0x0)
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x200000000000000002000000010210004240000000000000000000000001, 0x1570c802004c7149010010010800000000000000000) :=
(br 66
(k 4 8 0xa72023150707b20e1843c9692bc968d7)
(k 5 14 0x1174f4ad8d12164c4a515e2e46d8ab10e35c15e2e4989014f45d90b18a35c7b))

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x200000000000000002000000010210004240000000000000000000000001, 0x1570c802004c7149010010010000000000000000000) :=
(br 71
(k 5 11 0x8788393d1f6808bb2b62fc25a6150f2946b89e82d45d8fb21cc31aea38c5)
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x200000000000000002000000010210004240000000000000000000000001, 0x1570c802004c7149010010000000000000000000000) :=
(br 76
(k 4 8 0x8f21e9692720e27a8e8b51632ea424c5)
closed0_252)

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x200000000000000002000040010210004040000000000000000000000001, 0x21d70c802004e7149210010000000000000000000000) :=
(br 107
(k 5 8 0x46429c99919202528464852625c81c48594a21c4989b244684294b29714f499)
(k 5 9 0x4c44f4c290128e2d51921649c4ec23cb589915a8b92727e39cbf))

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x200000000000000002000040010210004040000000000000000000000001, 0x21570c802004e7149210010000000000000000000000) :=
(br 167
(k 5 10 0x4c44e85949d1b635c5d91e4d898a4e26629d850638a72326d93b0c72ad01)
closed0_254)

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x200000000000000002000040010210004040000000000000000000000001, 0x1570c802004e7149210010000000000000000000000) :=
(br 173
(k 5 11 0xb297527e2e2564b393123249ce712735c8089e8d7202af90b)
closed0_255)

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x200000000000000002000040010210004040000000000000000000000001, 0x1570c802004c7149210010000000000000000000000) :=
(br 125
(k 5 13 0xa791717647818639c6ba8e60c5d9934f4a593114e2bd6d)
closed0_256)

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x200000000000000042000000010210004040000000000000000000000001, 0x11572cc12004c7149210010000000000000000000000) :=
(br 152
(k 5 9 0x12734a2024ccbdaca4f44649394a2025ec8ca9e27e8596d)
(k 5 11 0x10128ebab1243cb88808c4b0a59485a9e15f3ed632c291979))

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x200000000000000042000000010210004040000000000000000000000001, 0x1572cc12004c7149210010000000000000000000000) :=
(br 172
(k 5 9 0x5289f9234f45b4fb1315ccbf89391953c232a79731f65a975)
closed0_258)

set_option maxHeartbeats 8000000 in
private theorem closed0_260 : ClosedState 0 238 (0x200000000000000042000000010210004040000000000000000000000001, 0x1570cc12004c7149210010000000000000000000000) :=
(br 157
(k 1 1 0x131)
closed0_259)

set_option maxHeartbeats 8000000 in
private theorem closed0_261 : ClosedState 0 238 (0x200000000000000002000000410210004040000000000000000000000001, 0x1041570cc92004c7149210010000000000000000000000) :=
(br 175
(k 3 5 0xd71762fc80975)
(k 5 10 0x62b1a53c848a78bf10e2bcd706295e87a7a4c42646285794f21e4658351c564878bf3024c53f))

set_option maxHeartbeats 8000000 in
private theorem closed0_262 : ClosedState 0 238 (0x200000000000000002000000410210004040000000000000000000000001, 0x1041570cc12004c7149210010000000000000000000000) :=
(br 147
(k 1 1 0x107)
closed0_261)

set_option maxHeartbeats 8000000 in
private theorem closed0_263 : ClosedState 0 238 (0x200000000000000002000000410210004040000000000000000000000001, 0x41570cc12004c7149210010000000000000000000000) :=
(br 180
(k 2 3 0x49c62907)
closed0_262)

set_option maxHeartbeats 8000000 in
private theorem closed0_264 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x4000041572cc17204c7149210010000000000000000000000) :=
(br 98
(k 5 10 0x18f21655cbc88b93f2ca48cbb2965c431a41d23212b189890951c58d0f)
(k 5 7 0x28e2fca790f058ca7aea91ada27e43d0b04057548d5f))

set_option maxHeartbeats 8000000 in
private theorem closed0_265 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x41572cc17204c7149210010000000000000000000000) :=
(br 194
(k 3 5 0xa385650929e42d33)
closed0_264)

set_option maxHeartbeats 8000000 in
private theorem closed0_266 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x41570cc17204c7149210010000000000000000000000) :=
(br 157
(k 1 1 0x117)
closed0_265)

set_option maxHeartbeats 8000000 in
private theorem closed0_267 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x41570cc17004c7149210010000000000000000000000) :=
(br 137
(k 3 5 0x204c555ca393f)
closed0_266)

set_option maxHeartbeats 8000000 in
private theorem closed0_268 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x41570cc16004c7149210010000000000000000000000) :=
(br 140
(k 2 3 0x4ccb6963)
closed0_267)

set_option maxHeartbeats 8000000 in
private theorem closed0_269 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x41570cc12004c7149210010000000000000000000000) :=
(br 142
closed0_263
closed0_268)

set_option maxHeartbeats 8000000 in
private theorem closed0_270 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x1570cc12004c7149210010000000000000000000000) :=
(br 174
closed0_260
closed0_269)

set_option maxHeartbeats 8000000 in
private theorem closed0_271 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x1570cc02004c7149210010000000000000000000000) :=
(br 144
(k 5 9 0x5a85b4c52164585291d58c45c9d07385599b2121568b9137153d1472d4b9)
closed0_270)

set_option maxHeartbeats 8000000 in
private theorem closed0_272 : ClosedState 0 238 (0x200000000000000002000000010210004040000000000000000000000001, 0x1570c802004c7149210010000000000000000000000) :=
(br 150
closed0_257
closed0_271)

set_option maxHeartbeats 8000000 in
private theorem closed0_273 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x119474a802114c7149000000000000000000000000000) :=
(br 170
(k 4 6 0x2d212243c3dc81474ae88f)
(k 5 11 0x619022ac4e8a3b123843dc1b68f8f72444e8b10a91ce709912b41622fd691c535))

set_option maxHeartbeats 8000000 in
private theorem closed0_274 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x19474a802114c7149000000000000000000000000000) :=
(br 176
(k 2 2 0x7b955)
closed0_273)

set_option maxHeartbeats 8000000 in
private theorem closed0_275 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x9474a802114c7149000000000000000000000000000) :=
(br 172
(k 4 5 0x26a6044744748528e23d69)
closed0_274)

set_option maxHeartbeats 8000000 in
private theorem closed0_276 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x9474a802104c7149000000000000000000000000000) :=
(br 132
(k 0 0 0x0)
closed0_275)

set_option maxHeartbeats 8000000 in
private theorem closed0_277 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x9470a802104c7149000000000000000000000000000) :=
(br 158
(k 1 1 0x11f)
closed0_276)

set_option maxHeartbeats 8000000 in
private theorem closed0_278 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x1470a802104c7149000000000000000000000000000) :=
(br 171
(k 4 8 0x27a8f90f22611e6ccaf9861ee4f4b09012fc738d7)
closed0_277)

set_option maxHeartbeats 8000000 in
private theorem closed0_279 : ClosedState 0 238 (0x200000000000000002008000000210004040000000000000000000000001, 0x14708802104c7149000000000000000000000000000) :=
(br 153
(k 5 13 0x26cc3156ac94f1ae1863146ba768c9552024247b8fb)
closed0_278)

set_option maxHeartbeats 8000000 in
private theorem closed0_280 : ClosedState 0 238 (0x200000000000000002080000000210004040000000000000000000000001, 0x14788802104c7149000000000000000000000000000) :=
(br 154
(k 5 11 0x29647c9097522623e4c8fb2ba10e6141b63ed812d6234a922639cb91021f64743b8e72262bcc3)
(k 5 13 0x9085ed211c2aa965036c6195547d092320c31ae33c8c95a2a4c4a425645d4b11752428088e96d5853d))

set_option maxHeartbeats 8000000 in
private theorem closed0_281 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x4054f88802114c7149802000220000000000000000000) :=
(br 128
(k 2 3 0x2424f4ab)
(k 5 10 0x7d84e8484c28a933ca49175fcc695a15a43c8f8711212c2678e70ad1212c21f6678a5122558e7574c9))

set_option maxHeartbeats 8000000 in
private theorem closed0_282 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x4054f88802114c7149002000220000000000000000000) :=
(br 107
(k 2 2 0x57935)
closed0_281)

set_option maxHeartbeats 8000000 in
private theorem closed0_283 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x4054f88802114c7149002000020000000000000000000) :=
(br 81
(k 5 8 0x11f60473a6a4f42428c9612b64f433c8f92324e43d3527463c9391f1564f4af)
closed0_282)

set_option maxHeartbeats 8000000 in
private theorem closed0_284 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x4054f88802114c7149002000000000000000000000000) :=
(br 77
(k 3 5 0xac8478d721e3ed5d)
closed0_283)

set_option maxHeartbeats 8000000 in
private theorem closed0_285 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x4054f88802114c7149000000000000000000000000000) :=
(br 97
(k 4 6 0x17527a3369a89aafe26a404910cda6a26cc9)
closed0_284)

set_option maxHeartbeats 8000000 in
private theorem closed0_286 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x54f88802114c7149000000000000000000000000000) :=
(br 178
(k 3 6 0x5d46b8f747c73923)
closed0_285)

set_option maxHeartbeats 8000000 in
private theorem closed0_287 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x54f88802104c7149000000000000000000000000000) :=
(br 132
(k 3 4 0x1c235cb08c5)
closed0_286)

set_option maxHeartbeats 8000000 in
private theorem closed0_288 : ClosedState 0 238 (0x200000000000000002000200000210004040000000000000000000000001, 0x14f88802104c7149000000000000000000000000000) :=
(br 170
(k 4 9 0x6191723e24645c63c2d98635c73a124049a8f7)
closed0_287)

set_option maxHeartbeats 8000000 in
private theorem closed0_289 : ClosedState 0 238 (0x200000000000000006000000000210004040000000000000000000000001, 0x15f8a802104c7149000000000000000000000000000) :=
(br 123
(k 4 10 0x48cae94b23e638d31022fc47913)
(k 5 12 0x4d8a92b462a42624ac8912c20a7584aca021b631cad8814ec2bc6387911f276b48919a652d35))

set_option maxHeartbeats 8000000 in
private theorem closed0_290 : ClosedState 0 238 (0x200000000000000006000000000210004040000000000000000000000001, 0x14f8a802104c7149000000000000000000000000000) :=
(br 164
(k 2 2 0x9a91f)
closed0_289)

set_option maxHeartbeats 8000000 in
private theorem closed0_291 : ClosedState 0 238 (0x200000000000000042000400000210004040000000000000000000000001, 0x10154f8a802104c7149000000000000000000000000000) :=
(br 100
(k 3 4 0x30e5d4b28f7)
(k 5 10 0x47c3850f0bf35c22c618e21ae47ca7981336384ad843d191ae47d7924427a43cbf0a23ec5a8ab14e3dd61))

set_option maxHeartbeats 8000000 in
private theorem closed0_292 : ClosedState 0 238 (0x200000000000000042000400000210004040000000000000000000000001, 0x10054f8a802104c7149000000000000000000000000000) :=
(br 172
(k 2 3 0x1c490975)
closed0_291)

set_option maxHeartbeats 8000000 in
private theorem closed0_293 : ClosedState 0 238 (0x200000000000000002000400000210004040000000000000000000000001, 0x104d4f8a802104c7149000000000000000000000000000) :=
(br 86
(k 5 9 0xbc8fb24e43c56c30e2fcaf29622cd5a7a9081b633d3d16a90864a32244a9)
(k 5 10 0xa58d62967d8639ae31418756c8fa42244710c3a423245390f30252c6b9462f259499))

set_option maxHeartbeats 8000000 in
private theorem closed0_294 : ClosedState 0 238 (0x200000000000000002000400000210004040000000000000000000000001, 0x10454f8a802104c7149000000000000000000000000000) :=
(br 171
(k 4 9 0x292ba92127a30e7b8246b0b02b28e71ae2ca4f56b)
closed0_293)

set_option maxHeartbeats 8000000 in
private theorem closed0_295 : ClosedState 0 238 (0x200000000000000002000400000210004040000000000000000000000001, 0x10054f8a802104c7149000000000000000000000000000) :=
(br 174
closed0_292
closed0_294)

set_option maxHeartbeats 8000000 in
private theorem closed0_296 : ClosedState 0 238 (0x200000000000000002000400000210004040000000000000000000000001, 0x54f8a802104c7149000000000000000000000000000) :=
(br 180
(k 5 10 0x1752ae35c6490f1132b2b284c8c318e29c6491f17d3569095d56c56cd3)
closed0_295)

set_option maxHeartbeats 8000000 in
private theorem closed0_297 : ClosedState 0 238 (0x20000000000000000a000000000210004040000000000000000000000001, 0x554fae802104c7149000000000000000000000000000) :=
(br 181
(k 4 8 0x23e33c848d72325f47398f)
(k 5 12 0x10923a6d8bf47c8989088719e2fc4795629c47cc30bf19e24480a2e464624e7))

set_option maxHeartbeats 8000000 in
private theorem closed0_298 : ClosedState 0 238 (0x20000000000000000a000000000210004040000000000000000000000001, 0x454fae802104c7149000000000000000000000000000) :=
(br 172
(k 2 3 0x23e8e919)
closed0_297)

set_option maxHeartbeats 8000000 in
private theorem closed0_299 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x14d4fae802105c7149000000000000000000000000000) :=
(br 72
(k 2 3 0x6d45c94b)
(k 5 10 0x464518c724663447cc691318e2a4acac618a1562bc5c90a2b4c4a42146634908ba8e2264c4959292594b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_300 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x4d4fae802105c7149000000000000000000000000000) :=
(br 176
(k 3 4 0x195484b2909)
closed0_299)

set_option maxHeartbeats 8000000 in
private theorem closed0_301 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x4d4fae802104c7149000000000000000000000000000) :=
(br 128
(k 4 9 0x48d175d4b194f14e43c61921)
closed0_300)

set_option maxHeartbeats 8000000 in
private theorem closed0_302 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x454fae802104c7149000000000000000000000000000) :=
(br 171
closed0_298
closed0_301)

set_option maxHeartbeats 8000000 in
private theorem closed0_303 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x54fae802104c7149000000000000000000000000000) :=
(br 174
(k 5 12 0x15a5b5b10b68c532a90b42624ba9652021223855910f58431513)
closed0_302)

set_option maxHeartbeats 8000000 in
private theorem closed0_304 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x54f8e802104c7149000000000000000000000000000) :=
(br 157
(k 4 7 0x33c879631092d2604b28d15251d)
closed0_303)

set_option maxHeartbeats 8000000 in
private theorem closed0_305 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x54f8a802104c7149000000000000000000000000000) :=
(br 154
closed0_296
closed0_304)

set_option maxHeartbeats 8000000 in
private theorem closed0_306 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x14f8a802104c7149000000000000000000000000000) :=
(br 170
closed0_290
closed0_305)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000002000000000210004040000000000000000000000001, 0x8002000c7149000000000000000000000000000) :=
(br 151
(br 105
closed0_4
(br 168
closed0_15
(br 143
closed0_24
(br 154
closed0_29
(br 150
closed0_36
(br 161
closed0_39
(br 163
closed0_49
closed0_60)))))))
(br 162
closed0_78
(br 161
(br 159
closed0_89
(br 168
closed0_98
(br 143
closed0_114
(br 150
closed0_130
closed0_148))))
(br 130
closed0_156
(br 160
closed0_164
(br 168
(br 166
closed0_172
closed0_190)
(br 166
(br 154
closed0_198
(br 100
closed0_204
closed0_226))
(br 136
(br 154
closed0_237
(br 164
(k 5 10 0x1751852ea5ad63122564564849794ccab818a9d9236145a96528e8e931)
(br 88
closed0_246
(br 100
closed0_250
(br 105
closed0_253
closed0_272)))))
(br 159
closed0_279
(br 163
closed0_280
(br 153
closed0_288
closed0_306)))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000051400000210004000001000000000000000000001, 0x2430010c5449040040000000000000000000000) :=
(br 107
(k 3 4 0x11328e33d27)
(k 5 10 0x41cbf18e23632c9792b1c27d832d133a433cc90584659f641c74a2622656c958e717e528e12ec46cb3))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000051400000210004000001000000000000000000001, 0x2410010c5449040040000000000000000000000) :=
(br 145
(k 0 0 0x0)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000051400000210004000001000000000000000000001, 0x410010c5449040040000000000000000000000) :=
(br 153
(k 2 3 0x28e89923)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000051400000210004000001000000000000000000001, 0x410010c5049040040000000000000000000000) :=
(br 118
(k 0 0 0x0)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x2000000000000000000d1000000210004000001000000000000000000001, 0x4410015c5049050040000000000000000000000) :=
(br 118
(k 4 6 0x29e2f423cba8d32ceb6927)
(k 5 15 0x33c6d8c6a0e1c415b0dad08832be41cb19767d9671ae1b546c979d248c99937))

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x2000000000000000000d1000000210004000001000000000000000000001, 0x4410014c5049050040000000000000000000000) :=
(br 128
(k 4 9 0x7483ec6787e33a6da364bc9987091322e9b977)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x2000000000000000000d1000000210004000001000000000000000000001, 0x4410014c5049040040000000000000000000000) :=
(br 100
(k 4 7 0x11b0cb236b09f64dcb38ed)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200004000000000000051000000210004000001000000000000000000001, 0x806410014c54490c0040000000000000000000000) :=
(br 178
(k 4 7 0x958cb29449a0224e71923)
(k 5 11 0xb3849cb58e91266392b11b11b1322ec7494a5f88d849ca52fc4996632d010c1a4e46c404658992fce3))

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200004000000000000051000000210004000001000000000000000000001, 0x806410014c50490c0040000000000000000000000) :=
(br 118
(k 4 9 0xa59070e6af94f31c6492306711634cbf)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200004000000000000051000000210004000001000000000000000000001, 0x804410014c50490c0040000000000000000000000) :=
(br 153
(k 0 0 0x0)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200004000000000000051000000210004000001000000000000000000001, 0x804410014c5049040040000000000000000000000) :=
(br 103
(k 4 7 0x23634caf9271c2564244ed)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000200806410014c54690c0060000000000000000000000) :=
(br 95
(k 4 9 0x23646887065a3635c9594a2364c8d30db22c58d17)
(k 5 10 0xd324e838e71ae5d88999f2e62aa44d1b1f65941b68d9134dc2ad2709334cc7))

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000200806410014c54690c0040000000000000000000000) :=
(br 89
(k 3 5 0x44cc71ce2365f973)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000200806410014c54490c0040000000000000000000000) :=
(br 113
(k 4 7 0x5cc49ca7b4232e49c2e65d8ab53c1b68d97e80965)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000000806410014c54490c0040000000000000000000000) :=
(br 173
(k 4 10 0x5f9ce4dc71a364ec4f8d705da0e92923)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000000806410014c5449040040000000000000000000000) :=
(br 103
(k 5 11 0x46c9388098d2ca39c8ba26167594a798d1f6958959ae41cad925)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000000804410014c5449040040000000000000000000000) :=
(br 153
(k 3 4 0x1135ccaf923)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x40000000000000804410014c5049040040000000000000000000000) :=
(br 118
(k 5 14 0x4588392b24a8d8c92462fd2701c44d8fb46c4052724a638e908318e3ecbb166354698b99072fca5)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x804410014c5049040040000000000000000000000) :=
(br 218
closed1_10
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x4410014c5049040040000000000000000000000) :=
(br 163
closed1_6
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x4410010c5049040040000000000000000000000) :=
(br 130
(k 4 9 0x25e4ac8d96512b23657cbb1c249c998cf)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000000051000000210004000001000000000000000000001, 0x410010c5049040040000000000000000000000) :=
(br 154
closed1_3
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000000041400000210004000001010000000000000000001, 0x100410010c5449440040000000000000000000000) :=
(br 98
(k 5 10 0x41c33895073163246534588ca254c091d35c24e08c95b1655ca5)
(k 5 8 0x10113e29e4cc7099614e14e6b83890150cc70fb2665586b8e328653cbf1010878cf1e491a6638cb3))

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000000041400000210004000001000000000000000000001, 0x100410010c5449460040810000000000000000000) :=
(br 153
(k 5 13 0x384918a51072ec5989f14f14a35c709051e62c4918838cf13e3c8b3192ba91d)
(k 5 12 0x12722651c8090f28607327c404bb162324598bf19e2ac71a9e15641cb28e91c21d259901161324fb))

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000000041400000210004000001000000000000000000001, 0x100410010c5449440040810000000000000000000) :=
(br 101
(k 5 7 0x19e23a708999ae2024cc911811623849594a2569191b)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000000041400000210004000001000000000000000000001, 0x100410010c5449440040010000000000000000000) :=
(br 83
(k 5 9 0x384588c51013cc20e7da36101384cb080a4e7482e8952ea33c48a6621e3a4d7)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000000000000041400000210004000001000000000000000000001, 0x100410010c5449440040000000000000000000000) :=
(br 76
closed1_22
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000000000000041400000210004000001000000000000000000001, 0x100410010c5449040040000000000000000000000) :=
(br 106
(k 5 9 0x33c610e638424eb0aca3145283856528e53c999ae2da3a491)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000000000000041400000210004000001000000000000000000001, 0x100410010c5049040040000000000000000000000) :=
(br 118
(k 4 10 0x3a48d9a129e3ec41d1d3022646a891)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000000441000000210004004001000000000000000000001, 0x104410010c5449450040010000000000000000000) :=
(br 107
(k 4 7 0x4047997117a4c4658b597d1b64cdb1)
(k 5 8 0x9f12f26e6953311323a49cc195b1070c71e48091d4cc25e9891d20e28e8995945c9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x4200104410010c5469454040010000000000000000000) :=
(br 153
(k 4 7 0xb595923a57c7096213120249d1323a45d75)
(k 5 8 0x23a4c4b58988f320e46c9ba2e31c4ac8d94719626e41c9791b45d01))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x4000104410010c5469454040010000000000000000000) :=
(br 173
(k 4 6 0x2024c4498af8cb5ac2ea5898d20247533)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x4000104410010c5449454040010000000000000000000) :=
(br 113
(k 4 5 0x20e39c39d6b14726e8b845c9393638533)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x104410010c5449454040010000000000000000000) :=
(br 178
(k 5 8 0x898e91c6113236b5a561172669891b23a4accb15f26636d37)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x104410010c5449450040010000000000000000000) :=
(br 98
closed1_29
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x104410010c5449450040000000000000000000000) :=
(br 76
(k 5 10 0x24c6297d0e2589650bda2635c99a022664ec6b92736c29e8d92f2667084cc8d91d1c571)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x104410010c5449440040000000000000000000000) :=
(br 100
(k 5 9 0x29e43c6792b08991645c148b10c2474cb09899e45d1b)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x104410010c5449040040000000000000000000000) :=
(br 106
(k 3 5 0x1272663148d96d)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000000441000000210004000001000000000000000000001, 0x104410010c5049040040000000000000000000000) :=
(br 118
(k 1 1 0x13b)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000000041000000210004400001100000000000000000001, 0x4104452010c5049040040000000000000000000000) :=
(br 145
(k 3 5 0x62b42604488e1)
(k 5 10 0x22e678c513631c44c628e320a9385ccc54dc33d5b0cf27a3ed2b064a2622643c9398517320aba8e11e533))

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000000041000000210004400001100000000000000000001, 0x4104412010c5049040040000000000000000000000) :=
(br 146
(k 2 2 0x49d73)
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000000041000000210004400001100000000000000000001, 0x4104410010c5049040040000000000000000000000) :=
(br 141
(k 1 1 0x1a1)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000000041000000210004400001000000000000000000001, 0x4104410010c50498c0040180000000000000000000) :=
(br 99
(k 5 11 0xc238499925026d1b244ed2ea1134cc7694324c3b4398c79372c62949293d2664891214a698c5)
(k 3 7 0x1f622c918ed2ec998c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000000041000000210004400001000000000000000000001, 0x4104410010c5049840040180000000000000000000) :=
(br 103
(k 4 11 0x2c616c5e8ba2148912a23c9124e21e4ace1)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000000041000000210004400001000000000000000000001, 0x4104410010c5049840040100000000000000000000) :=
(br 79
(k 4 8 0xb28ed1252ca3b58112b2964bc748931c670905)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000000041000000210004400001000000000000000000001, 0x4104410010c5049040040100000000000000000000) :=
(br 107
(k 5 11 0x2e6b08672c6624488b091613d1c25d445ac2244b19371d2a38c5)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000000041000000210004400001000000000000000000001, 0x4104410010c5049040040000000000000000000000) :=
(br 80
closed1_41
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000041000000210404000001400000000000000000001, 0x4104c56010c5049440050000000000000000000000) :=
(br 147
(k 3 6 0x638671562ec7488b)
(k 5 10 0xb19070ce22ca3a0234c1e53304dd7328e3ed3d30241d2308796d1c4d088520e4052b))

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000000041000000210404000001400000000000000000001, 0x4104c52010c5049440050000000000000000000000) :=
(br 142
(k 1 1 0x91)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000000041000000210404000001400000000000000000001, 0x4104c50010c5049440050000000000000000000000) :=
(br 141
(k 5 11 0x16614b1b638c0c64d8be23cc7166808e91ce11e3a571)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000000041000000210404000001400000000000000000001, 0x4104450010c5049440050000000000000000000000) :=
(br 151
(k 4 9 0x1ec9b16623cc71b61b6244ab92b684878bf)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000000041000000210404000001400000000000000000001, 0x4104410010c5049440050000000000000000000000) :=
(br 146
(k 4 8 0x8904288f45c8d8e26a474927)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000041000000210404000001400000000000000000001, 0x4104410010c5049440040000000000000000000000) :=
(br 88
(k 4 10 0x3146987489190711a1e4308e638c4797e1a63a525)
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000041000000210404000001000000000000000000001, 0x4124410010c5049444040400000000000000000000) :=
(br 142
(k 5 10 0x4c85d8c919e2e2228853ec0e233d612e22fd670b098e46c6789294e2245fa8605fa2e9291b2cc1c4b1)
(k 5 9 0x4bc87021c794f4b390a11b4bc839763a45f83a4d086d1c444841202244b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000041000000210404000001000000000000000000001, 0x4104410010c5049444040400000000000000000000) :=
(br 157
(k 4 7 0x1d25b44289124a092ac22245f8b121d1d)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000041000000210404000001000000000000000000001, 0x4104410010c5049440040400000000000000000000) :=
(br 98
(k 4 6 0x11e2643c88391b26e808c904d0f22151d)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000000041000000210404000001000000000000000000001, 0x4104410010c5049440040000000000000000000000) :=
(br 82
closed1_52
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000000041000000210004010001000000000000000000001, 0x4104452010c5449440040000000000000000000000) :=
(br 121
(k 4 8 0x8b849c4cc458e2cc9634dc958ab)
(k 5 11 0x4c4792ca58c5f95b048a2e58c4d8a738c1168b86b89f1c6a395b2ca58c7d9334dc58cab))

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000000041000000210004010001000000000000000000001, 0x4104450010c5449440040000000000000000000000) :=
(br 141
(k 5 9 0x57c5386792f03918a428cb3ec588a995f53c8b8584fb26e2c547)
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000000000000000041000000210004010001000000000000000000001, 0x4104410010c5449440040000000000000000000000) :=
(br 146
(k 4 6 0x1710f314256cc50e31964ccb104f9ae45c85)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000000041004000210004000011000000000000000000001, 0x4104410010c5449450040000000000000000000000) :=
(br 153
(k 1 1 0x131)
(k 5 10 0x6149191b1d224655ca79371d2c08528ac9120c42946791314e35d711d29e86795726e5f4624bea4e71931))

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000041004000210004000001000000000000000000001, 0x4107410010c5449450050100000000000000000000) :=
(br 103
(k 4 8 0x8b89e97118aac97d13d49c6b8db)
(k 5 9 0x2c25f48d98118d18a2f445c2ac6d9235853d2ec53cbe889a7a41cab848a6e49ce307193d244a7))

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000041004000210004000001000000000000000000001, 0x4105410010c5449450050100000000000000000000) :=
(br 153
(k 3 5 0xba8b5923584c0891)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000041004000210004000001000000000000000000001, 0x4105410010c5449450050000000000000000000000) :=
(br 80
(k 5 11 0x22e48c49c438d326e35c8b93e1764ccab0bb2666d84396124e56c6d8d72666791b)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000041004000210004000001000000000000000000001, 0x4104410010c5449450050000000000000000000000) :=
(br 152
(k 4 5 0x22656c9193313324656cc5)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000041004000210004000001000000000000000000001, 0x4104410010c5449450040000000000000000000000) :=
(br 88
closed1_60
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000041200000210004000011000000000000000000001, 0x400004104450010c5449450040000000000000000000000) :=
(br 68
(k 4 10 0x5649eb3e414678a724e404c2853)
(k 5 12 0x2ec9897a136294ac89789648ccb08b996598659b633c195050e714e33c479313144c4e3))

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000041200000210004000011000000000000000000001, 0x4104450010c5449450040000000000000000000000) :=
(br 186
(k 4 7 0x628cf1661964bc679071e48e89191d1c240499)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000041100000210004000011000000000000000000001, 0x4106450010c5449450040000000000000000000000) :=
(br 34
(k 5 11 0x21e53835c8f25e38d171631164f48d8ab1c634cbd0cb2cc29c559ce21e44ccf)
(k 5 9 0x17e32c6791b10f53cd18459752462ccb191b0d717e46c738e329e9ba2e29e58c9b91b0c52cca7))

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000000041000080210004000011000000000000000000001, 0xc907452014c5549450040800100000000000000000) :=
(br 53
(k 5 8 0x10126479907174404930808e6194208e329413e23c34ccf97e2b27194a26537)
(k 5 8 0xa50e224c4f4b684718a35c26e685992ea808f20e250d89))

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0xc907452014c5549450040800100000000000000000) :=
(br 139
closed1_69
(k 4 8 0x9395744c738c0a1e48c7084050f19e39c8b))

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4907452014c5549450040800100000000000000000) :=
(br 167
(k 5 10 0x713129e901099045a0e45c8f1b62ad2712f4dc9588b8bd2e64ace3)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4107452014c5549450040800100000000000000000) :=
(br 163
(k 5 8 0x35cb58911c21e627d170cf1e64bc8392323c7181c44f90145d37)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4107452014c5449450040800100000000000000000) :=
(br 116
(k 1 1 0x14f)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4107452014c5449450040000100000000000000000) :=
(br 83
(k 5 9 0xe926e41c6da4e10f20e9393b4bc1aca7a561d29191d)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4107450014c5449450040000100000000000000000) :=
(br 141
(k 5 9 0x5e99d1d24745f85292b5ac404a38bd45c53c5e93b23a538b59a916b594ba9272e65f499)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4107450010c5449450040000100000000000000000) :=
(br 130
(k 4 7 0x1a114708f14a9e8e23a445ccf13b23a384a7)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4107450010c5449450040000000000000000000000) :=
(br 68
(k 5 9 0x7194a624b189b9270f23592307188f2944a8cf22c43c9194e19e38d05)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4106450010c5449450040000000000000000000000) :=
(br 152
closed1_68
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000041000000210004000011000000000000000000001, 0x4104450010c5449450040000000000000000000000) :=
(br 153
closed1_67
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000000040000041200000210004000001000001000000000000001, 0x4104450010c5449450070000000000000000000000) :=
(br 103
(k 2 2 0x388e1)
(k 5 11 0x498a724e20c4f882907142584989231d2388265130a545c9198a47413e498a71c20e2718898a532cbd))

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000000040000041200000210004000001000001000000000000001, 0x4104450010c5449450050000000000000000000000) :=
(br 89
(k 3 5 0x1312465cc8e905)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000000040000041200000210004000001000000000000000000001, 0x4104450010c5449450070000001000000000000000) :=
(br 94
(k 4 13 0x25e35c4789f45c53899256358e92461322e91d)
(k 5 8 0x898748e238449c8093125628e4c5173148e845d8f0e22341c46d8c248ccb))

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000000040000041200000210004000001000000000000000000001, 0x4104450010c5449450050000001000000000000000) :=
(br 89
(k 3 5 0x4c88f1234c474905)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000040000041200000210004000001000000000000000000001, 0x4104450010c5449450050000000000000000000000) :=
(br 60
closed1_81
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x400004104450010c544b4d4470000000000000000000000) :=
(br 93
(k 5 8 0xe114a07b294cb1c641c7988f12f24e3848e90522645c9f)
(k 5 10 0x12312f226a39052647382e93e11a6c4891012e20e326d3129463c448a51c657d65))

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x400004104450010c544b4d0470000000000000000000000) :=
(br 98
(k 3 6 0x4c4264529e639c50901)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x400004104450010c54494d0470000000000000000000000) :=
(br 109
(k 5 9 0x2293728649d1312f48c05e4d89314e44cc50a52465d91d)
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x400004104450010c5449450470000000000000000000000) :=
(br 103
(k 4 8 0x45cd71c24743858f0e24ac315d1)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x400004104450010c5449450070000000000000000000000) :=
(br 94
(k 5 11 0x47422e44d7b28649d312c269413e6b8a54dc7082587320a384a1)
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x400004104450010c5449450050000000000000000000000) :=
(br 89
(k 4 11 0x45c25e45c5f264498cf11e4c433d1d1d213629505)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000000000041200000210004000001000000000000000000001, 0x4104450010c5449450050000000000000000000000) :=
(br 186
closed1_84
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000000000041000000210004004001010000000000000000001, 0x1000000410e454210c5449450070000000000000000000000) :=
(br 141
(k 3 7 0x5f98e3cc7d8e236ca5)
(k 5 11 0xbf28e80843cb08d74f4aa90748c40487a5e087a464bc9390120e3889b2c653d2b))

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000000000000041000000210004004001010000000000000000001, 0x1000000410e454010c5449450070000000000000000000000) :=
(br 137
(k 4 8 0xba843d2725645d653a253d01)
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000000000041000000210004004001010000000000000000001, 0x1000000410e450010c5449450070000000000000000000000) :=
(br 142
(k 3 5 0x9e86b8932465ad61)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000000000000000041000000210004004001010000000000000000001, 0x410e450010c5449450070000000000000000000000) :=
(br 192
(k 0 0 0x0)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000000000000000041000000210004004001010000000000000000001, 0x4106450010c5449450070000000000000000000000) :=
(br 155
(k 5 14 0xa3877594c697d2ce8096117a8b92b24e2c64048d9614bc294cf97323649d23)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000000000000000041000000210004004001010000000000000000001, 0x4106450010c5449450050000000000000000000000) :=
(br 89
(k 4 9 0x67c359131c614a44cba98525649c23652afa80961)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000000000000000041000000210004000021010000000000000000001, 0x4106450010c5449454050000000000000000000000) :=
(br 145
(k 1 1 0x10f)
(k 5 16 0x2e99e32c528bf45c498d65cd0112726e7186847da5e45d1b2b641424d1d11d2fa0cf4749591b24ca7))

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c54494d4c72000000000000000000000) :=
(br 128
(k 5 7 0x8f33e28e45d1b2e628e5cc5cd1323659d2715514a32c49c879175f52f)
(k 5 12 0x1a646d1326e414838fb2ca49c7091702353d1c61b44f46523621561181244a7))

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c5449454c72000000000000000000000) :=
(br 103
(k 4 8 0x23649c368fb22e29c48877)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c5449454472000000000000000000000) :=
(br 95
(k 5 12 0x1011011c635d6b12b24e44c1ac479752565541e48d96b2e643c95aca8094a33c82923)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c5449454470000000000000000000000) :=
(br 85
(k 5 12 0x2fca524e31c6d91311634c32c699c611b24e6d89133c91893)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c5449454070000000000000000000000) :=
(br 94
(k 4 8 0x24e474328a50678710cab090514a30891)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c5449454050000000000000000000000) :=
(br 89
closed1_98
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000000041000000210004000001010000000000000000001, 0x4106450010c5449450050000000000000000000000) :=
(br 98
closed1_97
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x204000000000000000041000200210004000001000000000000000000001, 0x4106450010c5449454050010000000000000000000) :=
(br 85
(k 3 4 0xfb1b680923)
(k 5 10 0x2d29795330ad388ad0870818487136384bb51c0c752da11e62fc82ab611733c3ecc71962fd65))

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x204000000000000000041000200210004000001000000000000000000001, 0x4106450010c5449450050010000000000000000000) :=
(br 98
(k 0 0 0x0)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x204000000000000000041080000210004000001000000000000000000001, 0x400004106452010c7449450050010000000000000000000) :=
(br 105
(k 5 8 0x13624c8296b22e2ac33c5d8a72e6414e11271f633cb58c711231547)
(k 4 11 0xd651c4aa02185612fa565a117e10721d3d))

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x204000000000000000041080000210004000001000000000000000000001, 0x4106452010c7449450050010000000000000000000) :=
(br 186
(k 3 4 0x45c9194e25640461)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x204000000000000000041000000210004000001000000000000000000001, 0x4106c52010c7549450050010000000000000000000) :=
(br 131
(k 5 12 0x2c23851d0db28e384fb202031ccf18a8e8ba2ad170ad9474747094e5d418e678e11564992b08b91634d23)
(k 5 11 0x6d9170e613e69a3a33c558a38258791161b462a2e989752560911ae468db15631523))

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x204000000000000000041000000210004000001000000000000000000001, 0x4106c52010c7449450050010000000000000000000) :=
(br 116
(k 4 7 0x27c839f624643cb289f202538c5)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x204000000000000000041000000210004000001000000000000000000001, 0x4106452010c7449450050010000000000000000000) :=
(br 151
closed1_109
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x204000000000000000041000000210004000001000000000000000000001, 0x4106452010c5449450050010000000000000000000) :=
(br 121
(k 5 11 0x1360d31962fd17404a38b314f22e48c8397633cad91d)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x204000000000000000041000000210004000001000000000000000000001, 0x4106450010c5449450050010000000000000000000) :=
(br 141
closed1_107
closed1_113)

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x200000000000000000041000400210004000001000000000000000000001, 0x40000000000000004106450010c7449454050810000000000000000000) :=
(br 103
(k 4 9 0xab1c251c1662546110a5948ba3628e65905)
(k 5 8 0x4f445cc71a62ac5f4af92f17e8d8e10611c24bc6391b2466596b))

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x200000000000000000041000400210004000001000000000000000000001, 0x40000000000000004106450010c7449450050810000000000000000000) :=
(br 98
(k 4 9 0x6b96b14717a33cb59170bd4f4a105ea7ab88a5)
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x200000000000000000041000400210004000001000000000000000000001, 0x40000000000000004106450010c7449450050010000000000000000000) :=
(br 83
(k 5 11 0x3845086710a9e98d28e3143846d8c5048ce11ae34d3d1f6244c70e66591b)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x200000000000000000041000400210004000001000000000000000000001, 0x40000000000000004106450010c5449450050010000000000000000000) :=
(br 121
(k 0 0 0x0)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000000000000041000000210004000001800000000000000000001, 0x40000000000000004106476010c544b450050010000000000000000000) :=
(br 151
(k 5 10 0x1012b251c6985651721e28e809c20c1a2e43c9f1ce2f49b12620e48963)
(k 5 9 0xa789b1c66584f9071e62864f5594dc49a2e28e45c809071f6938ac8391e641ce9))

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000000000000041000000210004000001800000000000000000001, 0x40000000000000004106476010c5449450050010000000000000000000) :=
(br 109
(k 0 0 0x0)
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000000000000041000000210004000001800000000000000000001, 0x40000000000000004106456010c5449450050010000000000000000000) :=
(br 145
(k 4 9 0x13d18a58cab84f54726243cac8bf20a8b8fb)
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000000000000041000000210004000001800000000000000000001, 0x40000000000000004106454010c5449450050010000000000000000000) :=
(br 141
(k 4 6 0x56c7190126c51c989011669393b)
closed1_121)

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000000000000041000000210004080001000000000000000000001, 0x400000000000000041064d4010c5449c50050810000000000000000000) :=
(br 152
(k 4 11 0xae202594ba91346c658c51b651c878f3)
(k 5 10 0x32ca38e346c9590520e43c638698912c621c6d94705d97518aa3a364ad13))

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x200000000000000000041000000210004080001000000000000000000001, 0x40000000000000004106454010c5449c50050810000000000000000000) :=
(br 147
(k 4 9 0x29e4eca390546c878598e32b251c5f93d2868b913)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x200000000000000000041000000210004080001000000000000000000001, 0x40000000000000004106454010c5449450050810000000000000000000) :=
(br 107
(k 2 3 0x45c7d92b)
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x200000000000000000841000000210004004001000000000000000000001, 0x40000000000000004106454010c54494d0050810000000000000000000) :=
(br 163
(k 5 7 0x45c8d8fb2261d241c9791b2944dc939ae08f18e46d171b622c61)
(k 5 10 0xe710127a2fa12a658f34c48da2e0a5404719132e225e41c8791323656dbb31e58d53))

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x200000000000000000041000080210004004001000000000000000000001, 0x4000000000000000c946454010e54494d0050810000000000000000000) :=
(br 107
(k 4 6 0x14b4dc29449a0232c89907)
(k 5 11 0x1552622624bce317e3cc448bea0e14b404208a122649c7182ca635011c65292318439c5f9162cc9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x200000000000000000041000080210004004001000000000000000000001, 0x4000000000000000c146454010e54494d0050810000000000000000000) :=
(br 163
(k 4 5 0x7990703f21e458638bd22630961)
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x200000000000000000041000080210004004001000000000000000000001, 0x4000000000000000c106454010e54494d0050810000000000000000000) :=
(br 158
(k 4 10 0x25e48ca50f6988a132c838839652b2b08ab)
closed1_128)

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x200000000000000000041000000210004004001000000000000000000001, 0x4000000000000000c106454010e54494d0050810000000000000000000) :=
(br 139
closed1_129
(k 4 8 0x127294988cb1ae3cc8d923))

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x200000000000000000041000000210004004001000000000000000000001, 0x4000000000000000c106454010c54494d0050810000000000000000000) :=
(br 125
(k 5 6 0x294295171074ec978509071011a6285b127c2944d91b2c2284ab)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x200000000000000000041000000210004004001000000000000000000001, 0x40000000000000004106454010c54494d0050810000000000000000000) :=
(br 167
closed1_126
closed1_131)

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x200000000000000000041000000210024000001000000000000000000001, 0x40000000000000204106454010c54494d4850890000000000000000000) :=
(br 101
(k 3 4 0xd31064dcc7)
(k 5 11 0x45cfb31c6d880a0e2ac6989d96b1562248d9010d35647da5e18e0bd1f697a7a60c46c97a8ea78b3))

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x200000000000000000041000000210024000001000000000000000000001, 0x40000000000000204106454010c54494d4850810000000000000000000) :=
(br 79
(k 4 7 0xab1f634c4c56504188b32c83b628b92b)
closed1_133)

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200000000000000000041000000210024000001000000000000000000001, 0x40000000000000204106454010c54494d4050810000000000000000000) :=
(br 95
(k 3 3 0x370a532c32c8b)
closed1_134)

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200000000000000000041000000310004000001000000000000000000001, 0x40000000000000204106454010c54694d4872810000000000000000000) :=
(br 99
(k 5 13 0x32c1a94326235c2f90f10e23ca51ce25e4f82ce44d1b13e528e91ce36cfb)
(k 4 7 0x45c9786b9271ceb288992f23c8d8db))

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000000000000041000000310004000001000000000000000000001, 0x40000000000000204106454010c54694d4870810000000000000000000) :=
(br 85
(k 4 10 0xfb1964c4c711e27d171ce36c45c8b)
closed1_136)

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000000000000041000000310004000001000000000000000000001, 0x40000000000000204106454010c54694d4070810000000000000000000) :=
(br 95
(k 5 11 0x7917641c4794a2ac4a8d30658d711e4eca51844588d)
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x200000000000000000041000000310004000001000000000000000000001, 0x40000000000000204106454010c54694d4050810000000000000000000) :=
(br 89
(k 4 6 0x4bc2fcf30bf46c1ae23c7991b45d7d)
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x200000000000000000041000000210004000001000000000000000000001, 0x40000000000000204106454011c54694d4050810000000000000000000) :=
(br 158
(k 5 9 0x21e4bc8b82fc638630f68b8639f66586b8fb14a1947396341c11e34d2f1c222c74893a0e58d4f)
(k 5 11 0x8391b21e20e39c9788f1c22264c49f2c67d88d88793122ed0a9e63445d6b))

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x200000000000000000041000000210004000001000000000000000000001, 0x40000000000000204106454010c54694d4050810000000000000000000) :=
(br 128
closed1_139
closed1_140)

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x200000000000000000041000000210004000001000000000000000000001, 0x40000000000000204106454010c54494d4050810000000000000000000) :=
(br 113
closed1_135
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x200000000000000000041000000210004000001000000000000000000001, 0x40000000000000004106454010c54494d4050810000000000000000000) :=
(br 173
(k 5 13 0x11b25650c9e88da0238c46c6592b53c023c872944fa8e5648393b31c6b8cb0d748cfb)
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x200000000000000000041000000210004000001000000000000000000001, 0x40000000000000004106454010c54494d0050810000000000000000000) :=
(br 98
closed1_132
closed1_143)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000041000000210004000001000000000000000000001, 0x410010c5049040040000000000000000000000) :=
(br 160
closed1_21
(br 154
closed1_28
(br 166
closed1_38
(br 106
closed1_46
(br 118
closed1_56
(br 100
closed1_59
(br 146
closed1_65
(br 88
closed1_79
(br 153
closed1_91
(br 76
closed1_105
(br 230
closed1_114
(br 142
closed1_118
(br 83
closed1_122
(br 103
closed1_125
closed1_144))))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000001000000210004400001000100040000000000001, 0x400000400410010c5449040040020040000000000000000) :=
(br 107
(k 3 5 0x8b933604b896d)
(k 5 15 0x928c233c4f8671ee2b44150414c4f8671963dc5e9224cc126308531cc5556d22e2b25b527))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000001000000210004400001000100040000000000001, 0x400000400410010c5049040040020040000000000000000) :=
(br 118
(k 1 1 0x165)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000001000000210004400001000100040000000000001, 0x400000400410010c5049040040000040000000000000000) :=
(br 77
(k 3 5 0x6587d8ed244b68d7)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000001000000210004400001000000040000000000001, 0x400000400410010c5049044040000140000000000000000) :=
(br 118
(k 4 10 0x8f1c633c6496112a4dd4f24e24e5649b)
(k 5 9 0x28228248caa9255843843918114116d1eeb0aca0950fca3829634708c218d302a08999c226991))

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000001000000210004400001000000040000000000001, 0x400000400410010c5049040040000140000000000000000) :=
(br 98
(k 2 2 0x9296d)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000001000000210004400001000000040000000000001, 0x400000400410010c5049040040000040000000000000000) :=
(br 68
closed2_2
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000001000000210004000001010000040000000000001, 0x400000400414014c5049440040000040100000000100000) :=
(br 154
(k 5 11 0xc715646c1071c6658651ae31d013843486595a12235cbf)
(k 5 11 0x89251da55423644c568cb28260446c56aaa4a8d211449c6796325647ce1))

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000001000000210004000001010000040000000000001, 0x400000400414010c5049440040000040100000000100000) :=
(br 130
(k 0 0 0x0)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000001000000210004000001010000040000000000001, 0x400000400414010c5049440040000040100000000000000) :=
(br 20
(k 3 5 0x5799667463905)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000001000000210004000001010000040000000000001, 0x400000400414010c5049440040000040000000000000000) :=
(br 56
(k 5 13 0x5c5652024f4338ed092aca5c4aa93d2025f8cb19e2bc5e826c478cb1aeb298d3424f45e9052aa64435)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000001000000210004000001010000040000000000001, 0x400000400410010c5049440040000040000000000000000) :=
(br 142
(k 5 11 0x19e2549a8f31da0526384944a8ed14e1956146c2466589b17e559051221562f48d89293d5c4b1)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000011400000210004000001000000040000000000001, 0x400000400450014c5059440040030040004000000000000) :=
(br 137
(k 5 9 0x10e5187b1d20e759460c678bb31ca99f619e9985f90719655889)
(k 5 11 0x2ac648649072021b641867912236569591d210e2442027d95a224c70952fd27))

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000040000000000001, 0x400000400450014c5059440040030040004000000000000) :=
(br 154
closed2_11
(k 3 4 0x6d86d8cb2bd55))

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000040000000000001, 0x400000400410014c5059440040030040004000000000000) :=
(br 146
(k 5 11 0x348c717a2fc1a8be98d3a25647692209f19e0a4b08710926056544c10423cb286b15a1c4452bc58489)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000040000000000001, 0x400000400410014c5059440040010040004000000000000) :=
(br 77
(k 5 8 0x1b632c1eeac98d1da48c564768bf36c1ac8d8fb2ad25)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000040000000000001, 0x400000400410014c5059440040010040000000000000000) :=
(br 50
(k 4 5 0xf70c639889891112928bd)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000040000000000001, 0x400000400410014c5049440040010040000000000000000) :=
(br 112
(k 4 7 0x14c41c610ca25422833cfb0c22666384897611565)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000011000000210004000001000000040000000000001, 0x400000400410010c5049440040010040000000000000000) :=
(br 130
(k 4 7 0x9149431abd89da86aa844a6a0c2348e1)
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000040000000000001, 0x400040500410010c5049444040030040010000000000000) :=
(br 154
(k 5 8 0x12a3dc64ac28e8474588c9254639221d2564588c92bc3a4bf)
(k 5 7 0x23a28c808bf11e2bc2c49382fcb123a578679222f525))

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000040000000000001, 0x400040500410010c5049444040030040000000000000000) :=
(br 52
(k 4 9 0x405352b2634be91d27a49421c25)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000040000000000001, 0x400000500410010c5049444040030040000000000000000) :=
(br 170
(k 4 8 0x9511e4945eb023a4ac891)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000040000000000001, 0x400000500410010c5049440040030040000000000000000) :=
(br 98
(k 4 6 0x7492513e2544bc5f86112a34959)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000001000000210404000001000000040000000000001, 0x400000500410010c5049440040010040000000000000000) :=
(br 77
(k 4 6 0x1622452512549c1762fd2547424555)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000001004000210004000001100000040000000000001, 0x400000500410010c5449440040010040000000000000000) :=
(br 158
(k 4 6 0x6b20e19644c5eb12ac91d)
(k 5 10 0x1ab14e13714e2349f045112559ee0ba4749a88d56c31c488d733c4ccbd0cf1222351f))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000001004400210004000001000000040000000000001, 0x400000500410010c5449440046310040010000000000000) :=
(br 72
(k 5 8 0x2c45e85f8f311a54c5e8a619e27cfb0c70ce3cca985b10e414a7)
(k 5 12 0x4f448c1f6438db286234cf1ee8d8c718d4c44f8989531e646c54c8da4627c9b))

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000000001004400210004000001000000040000000000001, 0x400000500410010c5449440046110040010000000000000) :=
(br 81
(k 4 7 0x3dc19e48a3619ea98790bf26c33c4f93d1ee47c87)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000000001004400210004000001000000040000000000001, 0x400000500410010c5449440044110040010000000000000) :=
(br 85
(k 4 6 0x4888715e106228b191b3ec1c42289f17e3ec9b)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000000000000000001004000210004000001800000040000000000001, 0x400000500414010c54494c0444110040010000000000000) :=
(br 107
(k 3 5 0x31c4789111723e4f887)
(k 5 10 0x4c4af10e15e49c628918db23e8d8731c64ec439620bf1e64896110e2c42344d9963149f))

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000000001004000210004000001800000040000000000001, 0x400000500414010c5449440444110040010000000000000) :=
(br 103
(k 3 4 0x6b9590d724e0e491)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000000001004000210004000001800000040000000000001, 0x400000500414010c5449440044110040010000000000000) :=
(br 94
(k 3 4 0x5788d1590a24cc9b)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000040000000000001, 0x400000500414010e54494400449b0040010000000000000) :=
(br 85
(k 4 7 0x17e3dc5796118a44c2bc45)
(k 5 12 0x8d23c54c8d8bb05d0bf17638c2e8a6488452c4638244719625e8c51131ae36ca3))

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000040000000000001, 0x400000500414010e5449440044930040010000000000000) :=
(br 79
(k 4 6 0xe344c8f8c71ae26e2c523)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000040000000000001, 0x400000500414010c5449440044930040010000000000000) :=
(br 125
(k 2 2 0x27cc7)
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000000001104000210004000001000000040000000000001, 0x400000500414010c5449440044910040010000000000000) :=
(br 77
(k 5 7 0xac8589b60c54dc8ba4627c7d8418bd22e0f648c7188a3ecab)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000501414010c5449440044910040010000000000000) :=
(br 72
(k 5 11 0x9d92718e18427c4685b2b25f45d072276184679f619491832d1b18e2ca4f8588fb2ad35)
(k 5 9 0x1331c606108a5789b2fa4dc6b96211259418a228532c559))

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000500414010c5449440044910040010000000000000) :=
(br 152
closed2_33
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000500414010c5449440044110040010000000000000) :=
(br 83
closed2_29
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000500410010c5449440044110040010000000000000) :=
(br 142
closed2_26
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000500410010c5449440044110040000000000000000) :=
(br 52
(k 5 12 0x4c4488ab10e17402a4d891414478989616341846b8cf17a628678c53ec31482a7a2360fc2688f09b4c445)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000500410010c5449440040110040000000000000000) :=
(br 86
(k 5 11 0x46c04d8ca4149f176b2a622244881c5310d2244bd0911b65853d)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000001004000210004000001000000040000000000001, 0x400000500410010c5449440040010040000000000000000) :=
(br 80
closed2_23
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000040000000000001, 0x400000500450014c5469444042010040004000000000000) :=
(br 141
(k 5 10 0x12b49c8e860d6516247c508588c9244584e1196224fb)
(k 5 11 0x4cc4bc7b94333c808bf041ca70d24988711a3842022089127633c60533080ada6048f94e08a7086a224c7))

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000040000000000001, 0x400000500450010c5469444042010040004000000000000) :=
(br 130
(k 2 3 0x224ac8e1)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000040000000000001, 0x400000500450010c5469440042010040004000000000000) :=
(br 98
(k 5 8 0x1ec733246785091b2264cc349260a629c9f1590c235cb1)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000040000000000001, 0x400000500450010c5469440042010040000000000000000) :=
(br 50
(k 4 6 0x12628c4f80c6639ae414a707090131d33)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000040000000000001, 0x400000500450010c5449440042010040000000000000000) :=
(br 113
(k 4 7 0x578e119e3141c2324639f68d8579332aa8f913)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000001400000210004000001000000040000000000001, 0x400000500450010c5449440040010040000000000000000) :=
(br 85
(k 4 8 0x16123e40419c5791b27e2368388f9c64ccfb)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000004001000000610004000001000000040000000000001, 0x400000504450010c54494400400110c0000000000000000) :=
(br 80
(k 4 8 0x57c448c50c2324af0c90af19222a2e26e324a7)
(k 5 10 0xc51172f61b632c5689f192639372bc1261443897a3126d89f26c17a1cc4f8c945ce3))

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000004001000000610004000001000000040000000000001, 0x400000504450010c5449440040011040000000000000000) :=
(br 67
(k 0 0 0x0)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000040000400000001, 0x400000504450014e5449450040091040001000000000000) :=
(br 153
(k 3 6 0x988690822847b8db)
(k 5 10 0x6b8a10bd1265a4f30d72469d8142989365ac5787105a48c1364f4798d74c4208e324d17))

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000040000400000001, 0x400000504450014c5449450040091040001000000000000) :=
(br 125
(k 1 1 0x93)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000040000000000001, 0x400000504450014c5449450040091040001000000000000) :=
(br 34
closed2_50
(k 4 6 0x10103f8af2f423698926538fb))

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000040000000000001, 0x400000504450014c5449450040091040000000000000000) :=
(br 48
(k 3 3 0xf60d241889)
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000040000000000001, 0x400000504450014c5449440040091040000000000000000) :=
(br 100
(k 4 6 0x35d311424981c69892614861)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000004001000000210004004001000000040000000000001, 0x400000504450014c5449440040011040000000000000000) :=
(br 79
(k 3 5 0x518e314245c31cfb)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000040000000000001, 0x400000504450014c5449440040011040000000000000000) :=
(br 98
closed2_54
(k 3 7 0xaf19698aca60444861))

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000040000000000001, 0x400000504450010c5449440040011040000000000000000) :=
(br 130
closed2_48
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000004001000000210004000001000000040000000000001, 0x400000504450010c5449440040010040000000000000000) :=
(br 72
(k 3 4 0x1310c73a447895)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000005000000210004004001000000040000000000001, 0x400040504450010c5449440040010040000000000000000) :=
(br 83
(k 4 8 0x29e414939312c231c6d8cf)
(k 5 12 0x13116249c7493720e8b85ea661422f4658fb20e2627495e0965ac730611f62c49b9ae0d241d4f))

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000001000000210004004001000000040000000000001, 0x400040504450010c5449440040010040000000000000000) :=
(br 158
closed2_58
(k 5 8 0x1ee4ccac9634c42465ed310f31d2ac95e5a444c8784794e45d65))

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000001000000610004000001800000040000000000001, 0x400040504450010c5449444040010040000000000000000) :=
(br 80
(k 2 3 0x4742d8c9)
(k 5 10 0x8f4fc3c8c70638e30e31623cc9b4c4452361654c43dc58a4e22ea1a6e091594c90e91922f487))

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000040000400000001, 0x400040504450010c5449444040810040000000000000000) :=
(br 80
(k 4 7 0x1ee45c498bd17d17a3585e9576253d)
(k 5 16 0xab10e28d6538438c7b8e1156184798a31f61366588d192989811d209997a98b220cb26cb1))

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000040000000000001, 0x400040504450010c5449444040810040000000000000000) :=
(br 34
closed2_61
(k 5 8 0x1847193719223a4c4a18e13227b870874a62324b191b45c18e5d8931623242b46599e0898c76c53d644fb))

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000001000000610004000001000000040000000000001, 0x400040504450010c5449444040010040000000000000000) :=
(br 83
closed2_60
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000044000000000001, 0x400040504450014c5449444040010040000000000000000) :=
(br 142
(k 5 12 0x46c11b2c449a2e27c31cd723e5386389f3ec2c44f9222ac32d33)
(k 5 12 0x588d711224447893146196288bf1172ac4c49386b85395a8b97a26238533))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000040000000000001, 0x400040504450014c5449444040010040000000000000000) :=
(br 50
closed2_64
(k 5 9 0x2024c4bb0c232c5f88b9561b648c989621e62b63eca38cf2268d8999172ad1d))

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000040000000000001, 0x400040504450010c5449444040010040000000000000000) :=
(br 130
closed2_63
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000040000000000001, 0x400040504450010c5449440040010040000000000000000) :=
(br 98
closed2_59
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000001000000210004000001000000040000000000001, 0x400000400410010c5049040040000040000000000000000) :=
(br 106
closed2_5
(br 76
closed2_10
(br 160
closed2_17
(br 118
closed2_22
(br 146
closed2_40
(br 154
closed2_46
(br 170
closed2_57
closed2_67)))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000000040000210004400001010000000000000000001, 0x100010010c5049040040040000000000000000000) :=
(br 73
(k 5 12 0x488c8871194429194f45e86119e2045683c86112a4bcb3)
(k 5 8 0xc249c408e12720b3106638af3b41047693530215ebc91933c1c4bd))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000000040000210004400001010000000000000000001, 0x10010c5049040040040000000000000000000) :=
(br 160
(k 5 9 0x33c4884897a38435c5a54f2c649c5e85cc4098e2cca51c23a53d)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000040000210004400001010000000000000000001, 0x10010c5049040040000000000000000000000) :=
(br 78
(k 4 8 0x3886b94a41c408ad31c1c4bc86914a59919)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000010040000210004400001040000000000000000001, 0x6011010c5049050064010000000000000000000) :=
(br 99
(k 4 10 0x288052ec1e88315e28ab888ba8e0e26b8e1)
(k 5 13 0x33c4087d92b19ea28c68fb1da564b89251361451c2b69712f2565470cf46c408da5d99f))

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000010040000210004400001040000000000000000001, 0x4011010c5049050064010000000000000000000) :=
(br 153
(k 4 7 0xd728e41c8b9761ae3dcb894720e45cc7)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000010040000210004400001040000000000000000001, 0x4011010c5049050060010000000000000000000) :=
(br 86
(k 0 0 0x0)
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000010040000210004400001040000000000000000001, 0x4011010c5049040060010000000000000000000) :=
(br 100
(k 1 1 0x81)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x104011010c50490c0066010000000000000000000) :=
(br 99
(k 5 10 0x13649c578408a51da5c4c8a4a1420f4b891f2463a4fb0a515e35c748579429989e9c20e228517)
(k 5 9 0x27612f27a449591ee70835d451363891b02d945284c9))

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x104011010c50490c0064010000000000000000000) :=
(br 85
(k 3 4 0x47d7105088a638c9)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x104011010c50490c0060010000000000000000000) :=
(br 86
(k 3 5 0x708a15c464881)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x104011010c5049040060010000000000000000000) :=
(br 103
(k 4 8 0x1911f621ce104295e38445ab25e46b895)
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x4011010c5049040060010000000000000000000) :=
(br 160
closed3_6
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x11010c5049040060010000000000000000000) :=
(br 154
(k 5 10 0x26635c31c810af1c220445ab20952b2644bb2361b6638529911023843d15a32541)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000000040000210004400001040000000000000000001, 0x11010c5049040040010000000000000000000) :=
(br 89
(k 4 8 0x18e2bc2b4958ab1029990f07935c1c4a5)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000010040000210004400401000000000000000000001, 0x4040011010c5049040040050000000000000000000) :=
(br 48
(k 4 10 0x1c22e4871ae8f88308b45c9184195e2ca51525)
(k 5 10 0x410e626c9294726611645c929ee02d9f645c5d0da438b6a5e1c22e44891b2e259485))

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000010040000210004400401000000000000000000001, 0x4000011010c5049040040050000000000000000000) :=
(br 158
(k 5 11 0xb88b892b1ae33c439175ccb18388830f62145c94351c3283845d08a194ad)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x100004800011810c5049840444054000000000000000000) :=
(br 207
(k 3 4 0x10733c918cb)
(k 5 12 0x4bc7b9764ac19e2bcbb26631d1f041c8731a5d92b24632c59843883122638438931b648cc691e33c81))

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x4800011810c5049840444054000000000000000000) :=
(br 184
(k 0 0 0x0)
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x4800011810c5049040444054000000000000000000) :=
(br 107
(k 2 2 0x91973)
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x4000011810c5049040444054000000000000000000) :=
(br 163
(k 4 8 0x6b8c71da2bc6786b9468f923)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x4000011810c5049040444050000000000000000000) :=
(br 74
(k 4 8 0x6792325e41c6582954f2d24ccaf03f2465993b)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x4000011010c5049040444050000000000000000000) :=
(br 139
(k 3 5 0x6b92317620441d47)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000014040000210004400001000000000000000000001, 0x4000011010c5049040440050000000000000000000) :=
(br 86
(k 5 7 0x19e8b891a4a2da384918b68e121d271020a645c6b8890ca33cb9)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000010040200210004400001000000000000000000001, 0x4040811810c5049040448050000000000000000000) :=
(br 92
(k 3 5 0xa78f719e47c47ca3)
(k 5 10 0x16928a3246391f0c918e3b47d9692445981964499e31ce10c71c249c7d8d08e147c5994a2be48c9b))

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000010040200210004400001000000000000000000001, 0x4040011810c5049040448050000000000000000000) :=
(br 151
(k 1 1 0x11f)
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000010040200210004400001000000000000000000001, 0x4040011810c5049040440050000000000000000000) :=
(br 87
(k 4 6 0x1d24bc838e112531c38491)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000010044000210004400001000000000000000000001, 0x4040013810c5049040444050000000000000000000) :=
(br 68
(k 4 7 0x1230b914a4097623e5c4c71450da268cb)
(k 5 10 0x7b93f1ae2b234cb98812be56c678ac8dd9272ec648cf21d070b2a4e2ca5c9712f235d1f))

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000010040000210004400001000100000000000000001, 0x4040053810c5449048446050000000000000000000) :=
(br 92
(k 4 7 0x47c7b8a30532463686510a24641c1468f8f76352f)
(k 5 8 0x24e1ed471020ee204a510728a3846b8cf3ec48c8b11f1ae51d33))

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000010040000210004400001000100000000000000001, 0x4040053810c5449048444050000000000000000000) :=
(br 85
(k 4 9 0x11f32c58c0a547c918f71844597632d73)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000010040000210004400001000100000000000000001, 0x4040053810c5049048444050000000000000000000) :=
(br 118
(k 1 1 0xe3)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000010040000210004400001000100000000000000001, 0x4040053810c5049040444050000000000000000000) :=
(br 99
(k 3 7 0x1633b4a39652da93887)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000010040800210004400001000000000000000000001, 0x4040053810c5049840444050100000000000000000) :=
(br 92
(k 5 8 0x6d8bc8e10ab1c27d9761da3dc309462cc3b44789f1ee214af05d8e31b4cf)
(k 5 8 0x523b4c88679330c2708638cf0bb25464826966938489021223b579))

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000010040800210004400001000000000000000000001, 0x4040053810c5049040444050100000000000000000) :=
(br 107
(k 3 5 0x7124c2ec5c8b321c61)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000010040000210004400001000000000000000000001, 0x4040053810c5049040444050100000000000000000) :=
(br 143
closed3_32
(k 5 9 0x1732dac6a9e59c0ed56c3b56728e838a793f1da95883a6691943))

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000010040000210004400001000000000000000000001, 0x4040053810c5049040444050000000000000000000) :=
(br 68
closed3_30
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000010040000210004400001000000000000000000001, 0x4040013810c5049040444050000000000000000000) :=
(br 146
closed3_26
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000000010040000210004400001000000000000000000001, 0x4040013810c5049040440050000000000000000000) :=
(br 86
(k 5 10 0x29e8f9232763846b8cf049d1f28c438db3021352513b4cc38c8b)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000000010040000210004400001000000000000000000001, 0x4040011810c5049040440050000000000000000000) :=
(br 141
closed3_25
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000010040000210004400001000000000000000000001, 0x4040011010c5049040440050000000000000000000) :=
(br 139
(k 5 10 0x29e32cf71f641c2e4648ad1762051f05d9123dd4726625e3dc648b30f725e8f89538c254cf)
closed3_37)

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000010000004040000210004400001000000000000000000001, 0x1000000100011010c5049040044050000000000000000000) :=
(br 107
(k 4 7 0x679f651c8b91f1734cc28525)
(k 5 13 0x5155f25e5ccc727e33d170a292f27263a1e2bc43cb9a661894ec85a4a2b258d1f))

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x1110000102051010c5049040044050000000000000000000) :=
(br 156
(k 5 9 0x2b22b270818e2e8f20fb2d6ac9172ead09912845cced)
(k 5 10 0x23c678af29e43c1762f49d8a541c678e91c27d86448783f5cc8390b05251ced))

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x1100000102051010c5049040044050000000000000000000) :=
(br 180
(k 5 12 0x17276845c878ed49c6b881126122c89421c67083b450b22184458e111733c28eb59ae858939911f62bd2b)
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x1100000100051010c5049040044050000000000000000000) :=
(br 153
(k 3 4 0x15908bad235ce1)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x1100000100011010c5049040044050000000000000000000) :=
(br 146
(k 4 9 0xbb2722bc3f10232c6b8bd1272d2204a1)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x1000000100011010c5049040044050000000000000000000) :=
(br 184
closed3_39
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x1000000100011010c5049040040050000000000000000000) :=
(br 86
(k 5 12 0x4528426650899983224919390ca204e124a244ca8b9)
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200000000000000000004040000210004400001000000000000000000001, 0x100011010c5049040040050000000000000000000) :=
(br 188
(k 5 10 0x50b4e9d90b644b890f23e1262948f9a124651c509ae1da284b9)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200000000000010000000040000210004400001000000000000000000001, 0x1000000542011010c5449040040050000000000000000000) :=
(br 68
(k 5 12 0x638d70d70c29b93b05d8871464f8879ae31c9d8cf2367d87b8fb14645925)
(k 5 9 0x24ce1302144284644e11aec684ac718e22844acb59472e645c7d9ae38461))

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200000000000010000000040000210004400001000000000000000000001, 0x542011010c5449040040050000000000000000000) :=
(br 188
(k 3 3 0x1f624a3ecd7)
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200000000000010000000040000210004400001000000000000000000001, 0x540011010c5449040040050000000000000000000) :=
(br 153
(k 5 10 0x13b34256470832aac8c096515aaa8cf3849d9252244ed79)
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200000000000010000000040000210004400001000000000000000000001, 0x540011010c5049040040050000000000000000000) :=
(br 118
(k 2 3 0x18e388af)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200000000000010000000040000210004400001000000000000000000001, 0x140011010c5049040040050000000000000000000) :=
(br 162
(k 5 14 0x25e4dd97142624a1885a561dab9843c9591267ce123638c2946b9591b6928a19375b429579)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200000000000000000001040000210004400001000000000000000000001, 0x100000140011010c5449040040050000000000000000000) :=
(br 146
(k 3 6 0x35ca79692b2644564a1)
(k 5 13 0xb28e126a3088b8a11f61421b44a8bd14a38c9d8fb1c248aaa6443ec4594d26e05e9aec08c20a489))

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200000000000000000001040000210004400001000000000000000000001, 0x100000140011010c5049040040050000000000000000000) :=
(br 118
(k 5 13 0x53caf11212a23e23c7485d10a254af1365344ec8914ac88c9)
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200000000000100000000040000210004400001000100000000000000001, 0x100000150011010c5049040040050000000000000000000) :=
(br 56
(k 3 4 0x1ae22c32925)
(k 5 14 0x768da194b918e0871d2268650ba0cf0ca5c8e912a1445689b24581196684508308fb17222cd7))

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200000000000000000000040000210004400001000100000000000000001, 0x1100000150011010c5049040040050000100000000000000) :=
(br 146
(k 4 6 0x2945d06220450831d272e620591)
(k 5 10 0xe1302674678ad8878a10a4ca8e319e17647d273ec2e4ed1070a69762e50f2163b48b))

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200000000000000000000040000210004400001000100000000000000001, 0x1100000150011010c5049040040050000000000000000000) :=
(br 56
(k 3 4 0x18e32c5e8b9)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200000000000000000000040000210004400001000100000000000000001, 0x100000150011010c5049040040050000000000000000000) :=
(br 188
closed3_54
closed3_56)

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200000000100100000000040000210004400001000000000000000000001, 0x100000100000150011010c5049840040050100000000000000000) :=
(br 146
(k 3 6 0x31da715e46c508ad)
(k 5 9 0x3ec768e30ed0e2284b9ab25c89b09b0a123e26c1562bc679225c9da22d4f0769221c4a5))

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200000000100100000000040000210004400001000000000000000000001, 0x100000100000150011010c5049040040050100000000000000000) :=
(br 107
(k 1 1 0x39)
closed3_58)

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200000000000100000000040000210004400001000000000000000000001, 0x101000100000552011010c5049840040050100000000000000000) :=
(br 167
(k 5 13 0x20e488b49da2b41b6878b31c633c7b91b0289da3a4328ad2445097226c5948f93529420e768fb31a31d23)
(k 5 12 0x1b4329251420ed0da495071664dc2689504889f41c3b8651425c823c698c71664094a2b53b))

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200000000000100000000040000210004400001000000000000000000001, 0x101000100000552011010c5049040040050100000000000000000) :=
(br 107
(k 2 2 0x4584d)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200000000000100000000040000210004400001000000000000000000001, 0x101000100000550011010c5049040040050100000000000000000) :=
(br 153
(k 4 7 0xca1747490235a1744a8a110229461)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200000000000100000000040000210004400001000000000000000000001, 0x101000100000150011010c5049040040050100000000000000000) :=
(br 162
(k 4 9 0x41c678d31361da5285d07497226c1a8a524450895)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200000000000100000000040000210004400001000000000000000000001, 0x100000100000150011010c5049040040050100000000000000000) :=
(br 200
closed3_59
closed3_63)

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200000000000100000000040000210004400001000000000000000000001, 0x100000150011010c5049040040050100000000000000000) :=
(br 208
(k 5 13 0x838e923e2666b8fb0a5514616045687107226643cb69231232161228f9ae50881)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200000000000000010000040000210004400001000000000000000000001, 0x1140000150051010e5049040040050300000000000000000) :=
(br 118
(k 5 10 0x8795e4ec5c8648c717633c9b92b11f10723e19e5c8a52762bd910fc29e8f86951c91)
(k 3 6 0x9591f20e59448973))

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200000000000000010000040000210004400001000000000000000000001, 0x1140000150051010c5049040040050300000000000000000) :=
(br 125
(k 5 12 0x1c25d8529da59414636c559722cc658bd18e8f8718ed18e5952716548c3b4cf)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200000000000000010000040000210004400001000000000000000000001, 0x1140000150051010c5049040040050100000000000000000) :=
(br 69
(k 3 5 0x284692ca1c42e4ed)
closed3_67)

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x200000000000000010000040000210004400001000000000000000000001, 0x1100000150051010c5049040040050100000000000000000) :=
(br 182
(k 0 0 0x0)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x200000000000000010000040000210004400001000000000000000000001, 0x1100000150011010c5049040040050100000000000000000) :=
(br 146
(k 5 12 0xa793b19ec88e91812842284d1722941da5cc40922b2829)
closed3_69)

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x200000000000000000000040000210404400001000000000000000000001, 0x401140100150051010c5049040040050100000000000000000) :=
(br 162
(k 2 2 0x509a1)
(k 5 11 0xca9420bb0ba33c11b0da5d8224ab222846492213e53c57845c7191b53c518af60467972276244a5))

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x401140100150051010c5049040040050100000000000000000) :=
(br 118
closed3_71
(k 5 9 0x21e5d9d21c47184ac48976284388a5674133116879173a4135910e2b28cf))

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x1140100150051010c5049040040050100000000000000000) :=
(br 198
(k 5 13 0xc0a2e28451ca79330ce9553b4ad93315a51c9141c9b84bc8b97638c679c242c5d52b)
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x1100100150051010c5049040040050100000000000000000) :=
(br 182
(k 4 5 0x244cf08b3a43887192719e2858d)
closed3_73)

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x1100100150011010c5049040040050100000000000000000) :=
(br 146
(k 4 9 0x7492236ca28a50ed2e4518488a11d2c8871)
closed3_74)

set_option maxHeartbeats 8000000 in
private theorem closed3_76 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x1100000150011010c5049040040050100000000000000000) :=
(br 172
closed3_70
closed3_75)

set_option maxHeartbeats 8000000 in
private theorem closed3_77 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x100000150011010c5049040040050100000000000000000) :=
(br 188
closed3_65
closed3_76)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000000040000210004400001000000000000000000001, 0x10010c5049040040000000000000000000000) :=
(br 76
closed3_2
(br 140
(k 5 11 0xad2e423c5992523e31c8b8792941669d93a33c38ca98ad23610e36c4592535d71)
(br 78
closed3_13
(br 160
(br 166
(k 5 11 0x24ac6969143654448b89913847484ec891dac08b29171c26b835c510e2185790bca0e49545)
(br 94
closed3_15
(br 158
closed3_22
closed3_38)))
(br 158
closed3_46
(br 184
closed3_51
(br 156
closed3_53
(br 68
closed3_57
closed3_77))))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2.result
