import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000014021000210004000001000000000000000000001, 0x40000000000010e5449040044800200000000000000000) :=
(br 82
(k 4 8 0x858838e71ee47c3f86b95e28c61)
(k 5 9 0x9195f3544a86918419e32c6a902175250928d52043545d28e48cbb15f34e4dd3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000014021000210004000001000000000000000000001, 0x40000000000010e5449040040800200000000000000000) :=
(br 86
(k 3 6 0x409471c217491893)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000014021000210004000001000000000000000000001, 0x10e5449040040800200000000000000000) :=
(br 182
(k 0 0 0x0)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000014041000210004000001000000000000000000001, 0x200010e5449040040800200000000000000000) :=
(br 86
(k 3 6 0x2f5252ea4ccb68e1)
(k 5 10 0x2d2e47087094a2bcb6976196354228e910a49441c6d8d6286b99ae0bd1c258cd522e61547))

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000014001000210004000009000000000000000000001, 0x640010e5449240440800200000000000000000) :=
(br 166
(k 4 10 0x15a678d2384748cb1c631c308d5)
(k 5 8 0x8d0ad2e42ea308cb4d45d435c4b8c25281c45295508a2b5071a43543490717545c85))

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000014001000210004000009000000000000000000001, 0x600010e5449240440800200000000000000000) :=
(br 146
(k 4 10 0x19e38cdb1352ec418d21746a8104450c2528d7)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x40800600010e544924044c800240010000000000000) :=
(br 146
(k 4 7 0xf4bb17e5d4478c217620445)
(k 5 14 0x1aa0bf184f71960f73365c4d526a1b48b97d31a534b49332ec1fc5f9070d50e21fca51c220d63))

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x40800600010e544924044c800240000000000000000) :=
(br 52
(k 5 11 0x274d71065f40aba4e53d250ba5d88b9ae838598bb0e220c709961ae20cb192a24a31d4d)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x40800600010e544924044c800200000000000000000) :=
(br 66
(k 5 10 0x1635f49b8ca9252ae8b85ca6617232a5f44094d1d2354b88511149d)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x800600010e544924044c800200000000000000000) :=
(br 170
(k 4 7 0x7190b1c20b91c2ba86d22e4ccf7)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x600010e544924044c800200000000000000000) :=
(br 163
(k 4 9 0x4787f23e6a9765d4348c71751ee32d17)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x600010e5449240448800200000000000000000) :=
(br 86
(k 4 11 0xd205f84b1b6928d23844a9171aa4e96d)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x600010e5449240440800200000000000000000) :=
(br 87
closed0_5
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x600010e5449040440800200000000000000000) :=
(br 105
(k 5 11 0xd53264387711e2bc32c9a9ae20c1d21c45d8d515e52a2e53435d25)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x600010e5449040040800200000000000000000) :=
(br 94
(k 5 10 0xca88b8f70c2494b91631ee708c88f7352654b18e15546996d0f70d31eeba861061094a5)
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x200010e5449040040800200000000000000000) :=
(br 150
closed0_3
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000014001000210004000001000000000000000000001, 0x10e5449040040800200000000000000000) :=
(br 149
closed0_2
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000010601000210004000001000000000000000000001, 0x40400010e5449040040800200000000000000000) :=
(br 48
(k 4 7 0x6d0f32ea554648d72bc2ec648d72a656c9d)
(k 5 8 0x4481c8951531ae2ec638b9224af0bb1924642ed1315335c9d))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000010201000210004000001000000000000000000001, 0x4044400010e5449040040800200000000000000000) :=
(br 170
(k 5 10 0x57c4792f11f2be8999f16632c648d70355072560c72be29ab24dce10afa26384b591725e5c8ba91335caf)
(k 5 9 0xb99431431664e83914c50c6115928e9593b09b8d549cc093b23e18585))

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000010201000210004000001000000000000000000001, 0x44400010e5449040040800200000000000000000) :=
(br 166
(k 5 13 0xc9634da9270d2184604c89270d26a4828711ae21449cc082d224af0e91aa184348c922e4e93b)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000010201000210004000001000000000000000000001, 0x40400010e5449040040800200000000000000000) :=
(br 154
closed0_17
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000010201000210004000001000000000000000000001, 0x40000010e5449040040800200000000000000000) :=
(br 150
(k 5 10 0x2a60894d4b38d506150c958a538447c20ebb86114a355432565c93b)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000010001000210004010001000000000000000000001, 0x42000010e5449040040800200000000000000000) :=
(br 64
(k 4 10 0x28a4e84d18d0be93a1746aa8a5b4a68f702d4d519)
(k 5 11 0xd52320a4d48d491902b4411a52509689b16635c4114a30b1a0b686914a1ac3d89b17e8c8c22149d))

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000010045000210004000001000000000000000000001, 0x242200010e5449050040800200000000000000000) :=
(br 82
(k 4 6 0xb323e045274af2ec13a358f735c2ec9f)
(k 5 11 0x1cab2184bb0613544e8bd2e41a4208b593e20cac85c9123ccaf09b172224ad10b2a6514d7))

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000010041000210004000001000000000000000000001, 0x242240010e5449050040800200000000000000000) :=
(br 143
(k 5 10 0x2ec579b63cc5f8cf0d72ce56ca697106d5e4d51752941cc418ab0d23cc950e31aa2e517)
(k 5 10 0xbd26a13632c6d98b2966b8b69351ae578a51e62da38d17))

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000010041000210004000001000000000000000000001, 0x242200010e5449050040800200000000000000000) :=
(br 146
closed0_23
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000010041000210004000001000000000000000000001, 0x42200010e5449050040800200000000000000000) :=
(br 161
(k 5 11 0xd71a64bc35cbf19e3cc0ca5c8e13544a89b0a9aea528b59b508222420c6b89f29525)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000010041000210004000001000000000000000000001, 0x42000010e5449050040800200000000000000000) :=
(br 149
(k 5 8 0x33e42c072208e90d24a88f8f72946a8a69590bd14a27c71ab642d25)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000010405000210004000001000000000000000000001, 0x42400010e5449050040800200000000000000000) :=
(br 107
(k 4 9 0xce8438b908a184408a51aa33c9d)
(k 5 11 0x1c904b8d51564189f1122b42e456aea2957912706d8cf2e4f329e44c58d1b15a3549d))

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x40000000000000042440010e5449850048c40200000000000000000) :=
(br 93
(k 5 8 0x12716d47c8d8da5148c836867a8a2fc2e5070708b91b54327289869)
(k 4 6 0x23e5c88597e14531c2acbf0bf34c216ba9452cc83))

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x40000000000000042440010e5449850048840200000000000000000) :=
(br 82
(k 1 1 0x145)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x40000000000000042440010e5449050048840200000000000000000) :=
(br 107
(k 4 9 0x32a5b4f71a623eba94519e2c669cc58d328abc9c9)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x42440010e5449050048840200000000000000000) :=
(br 218
(k 4 8 0x678d512a2e421cbf0d21471c62fc9ba36a28d7)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x42440010e5449050040840200000000000000000) :=
(br 87
(k 4 6 0x2ec224b917e1a434c638b919eba8d7)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x42440010e5449050040800200000000000000000) :=
(br 78
(k 5 12 0x384a19e653cb191330a35c388678951662944087128a6a8798168a51666a8950f3464448710f435da9)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000010401000210004000001000000000000000000001, 0x42400010e5449050040800200000000000000000) :=
(br 146
closed0_28
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000410001000210004000001000000000000000000001, 0x4000000000446400010e5459850040800200000000000000000) :=
(br 87
(k 4 7 0x2546a8428890ba9286a9265f45b4db)
(k 5 8 0x8512a3549282e8615ac6d88296d0ba5ac6da4e16d18f21c6da2642d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000410001000210004000001000000000000000000001, 0x4000000000446400010e5459050040800200000000000000000) :=
(br 107
(k 3 4 0x9d4946d8d5)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000410001000210004000001000000000000000000001, 0x446400010e5459050040800200000000000000000) :=
(br 202
(k 1 1 0x16d)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000410001000210004000001000000000000000000001, 0x46400010e5459050040800200000000000000000) :=
(br 162
(k 4 5 0x24a2564ed0b2b6112274d7)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000410001000210004000001000000000000000000001, 0x46400010e5449050040800200000000000000000) :=
(br 112
(k 4 6 0x2aa1aa4985d20a256a28db)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000004010001800210004000001000000000000000000001, 0x4046400030e5449850040800200000000000000000) :=
(br 87
(k 5 10 0xa99aa718c71964bc385391e61962ec9c93725e8b8c6979172184b58a99375ed25)
(k 5 8 0x1b6061354c6b6a4dc17b184bb17e28c83aa614a354928a39252722b4b6a263cd1b))

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000004010001800210004000001000000000000000000001, 0x4046400030e5449050040800200000000000000000) :=
(br 107
(k 3 6 0x3cc6d8c726e32caf)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000004010001000210024000001000000000000000000001, 0x4046408030e5449050040800200000000000000000) :=
(br 87
(k 4 7 0x1726a8cb17a39c27c6a8450c2928ad)
(k 5 13 0x12f24a36c8b8e753cc790705c9251842688920c49473a562b44bc2993e0db44cbf))

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000004010001000210004000201000000000000000000001, 0x4046408030e5469050040800200000000000000000) :=
(br 163
(k 4 6 0x14f2a646c2e44a95744ca2917)
(k 5 10 0xda8d72b238489892a2e31c44c8911354c41c7b92515f45c45c8391b2bd5b))

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000004010001000210004000001000000000000000000001, 0x4046408030e5469050040800200000000000000000) :=
(br 93
closed0_44
(k 5 9 0xd51c249422e709e61962fc638892364185f8a524a8989288927c17229430a4a54cd7))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000004010001000210004000001000000000000000000001, 0x4046408030e5449050040800200000000000000000) :=
(br 113
closed0_43
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000004010001000210004000001000000000000000000001, 0x4046400030e5449050040800200000000000000000) :=
(br 143
closed0_42
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000004010001000210004000001000000000000000000001, 0x4046400010e5449050040800200000000000000000) :=
(br 133
(k 5 11 0x4486117a5c83dce150c9586991b2561ee17627c6d90515a38d4f2e4bf14f11e55c5f4a9a866b91f)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000020050001000210004000001000000000000000000001, 0x44046400010e5449250040800200000000000000000) :=
(br 113
(k 3 5 0x6391e33c4f8bf)
(k 5 10 0x27c274798e92fc28e45c9298e2fc7f1ae28e27c958f30e631c5b436ac62563cd1b33c51c104cbac64ad0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000020050001000210004000001000000000000000000001, 0x44046400010e5449050040800200000000000000000) :=
(br 105
(k 2 3 0x41c67937)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000050001000210004000001000000000000000000001, 0x244046400030e5449050040800200000000000000000) :=
(br 113
(k 5 9 0x1ce27c1aa5d8932e20bf2ec4f8b94957925618e41c5e8d519e2ce8b8d351c5e4b3)
(k 5 10 0x2be32c6b88d91e1232e2a78fe4bc95853c9d2368b8d3057c6393a46cd527245ccf))

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000050001000210004000001000000000000000000001, 0x244046400010e5449050040800200000000000000000) :=
(br 133
(k 5 13 0x35c748f322e59c29e6f4698cb23658cbb1c65c458cc988f14a214699171966b8f349435c978cf10a3cd2b)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000000000050001000210004000001000000000000000000001, 0x44046400010e5449050040800200000000000000000) :=
(br 173
closed0_50
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000010005000210004000001400000000000000000001, 0x244446400030e5449050040800300000000000000000) :=
(br 143
(k 4 6 0x9d1272d2c68578cb1ee6b826e3595e9c89f)
(k 5 12 0x1ec0d5274610691062fcc688a3a4bb2724ac4f836d5f29e2fcd711b26e35c5d54f2b2104af))

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000000010005000210004000001400000000000000000001, 0x244446400010e5449050040800300000000000000000) :=
(br 133
(k 5 8 0xbf11413a308451d25d83dc4e91723c659ae2fa9589f)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000000010005000210004000001400000000000000000001, 0x244446400010e5449050040800200000000000000000) :=
(br 68
(k 4 8 0xc68f70838a31965c4c697623c61)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000000010005000210004000001400000000000000000001, 0x44446400010e5449050040800200000000000000000) :=
(br 173
(k 4 6 0x15f2fa5644ac6ba1606127442d8d22e9d89f)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000000010005000210004000001040000000000000000001, 0x44446400010e5449450040c00200000000000000000) :=
(br 92
(k 5 12 0x33c3499522e27c4485dcaf83520a3ccb18798f6194db1843888d)
(k 5 9 0x8286d8bf0cf2b52722610247c309ae27c1845f4429028c871))

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000000010005000210004000001040000000000000000001, 0x44446400010e5449050040c00200000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449850048c60300000000000000000) :=
(br 188
(k 5 9 0x184b908d88a08e214b90bd972519765c43dc5f8e319e44d630b909a4f8ad)
(k 4 5 0x946922e04a9384b86d9a617461))

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449850048c60200000000000000000) :=
(br 68
(k 4 8 0x409b5194468ad10a2f4b9)
closed0_60)

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449850048c40200000000000000000) :=
(br 77
(k 5 12 0x938b91a65f41273cc4f9ee44c7197115abc91b0f71c636c4091231a2f4bb)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449050048c40200000000000000000) :=
(br 107
(k 4 7 0x63a1604297227c6aaf27b8d3)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449050040c40200000000000000000) :=
(br 87
(k 5 11 0x2fa10e234db0ba2087111f31e5f4610db13e2b22e8ad5e44285c9120852244ed6b0891755b)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449050040c00200000000000000000) :=
(br 78
closed0_59
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000000010005000210004000001000000000000000000001, 0x44446400010e5449050040800200000000000000000) :=
(br 82
closed0_57
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000010001000210004000001000000000000000000001, 0x44446400010e5449050040800200000000000000000) :=
(br 146
closed0_66
(k 5 10 0xd098d08f9e6385750e11726a8798e21c29c8384cb53c17658ca388515a4e48d91227517))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000000201000210004000001004000000000000000001, 0x100400010e5449050240840200000000000000000) :=
(br 88
(k 4 6 0x558cf1ae3844d8658ab25638caf)
(k 5 11 0x7b89e87b166474cf18a0e733c930c526c6b86b86109ba2e3cccb29438c2bcba94f2b24d49199633cab))

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000000201000210004000001004000000000000000001, 0x100400010e5449040240840200000000000000000) :=
(br 100
(k 3 3 0x19e14a7b8d7)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000000201000210004000001004000000000000000001, 0x100400010e5449040240800200000000000000000) :=
(br 78
(k 4 12 0x15a35c6282d1624f4918c920a26c9a8e1)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000000201000210004000001004000000000000000001, 0x100400010e5449040040800200000000000000000) :=
(br 93
(k 4 8 0x798931ce3a44149a92b23a294748c220a47517)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000000000201000210004000001004000000000000000001, 0x100000010e5449040040800200000000000000000) :=
(br 150
(k 5 11 0x930821a440479823065a9e4c52b35e3a4af1920cb1aa2acaf1ee4d8c5a3a1aa324a5)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000000000001400210004000001004000000000000000001, 0x102000010e5449040044800200000000000000000) :=
(br 66
(k 4 5 0xcf1e4578f70af27a41445)
(k 5 10 0x58a0e404348e114a4f4404418d7126324798f71cc19620c808f31851b0799ee4043d8932b2324ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000000000041000210004000001004000000000000000001, 0x102004010e5449040044800200000000000000000) :=
(br 82
(k 3 5 0x3cc41846cbb354ac8c9)
(k 5 12 0xcfa0e3cc9b9531aa3a46546a9230ba3cc6b867926578196588ab2bc648e71c642c53cf710e2fc9b))

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000000000001000210004000001404000000000000000001, 0x142404010e5449040044800200000000000000000) :=
(br 116
(k 1 1 0x195)
(k 5 11 0x404ba9e632c40421e404611ccac9955541c50510546c3145f97528a4148f1a10c50e2aa969272644d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000000001000210004000001404000000000000000001, 0x102404010e5449040044800200000000000000000) :=
(br 158
(k 3 6 0x1e4578610bf5d4ca945)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000080001000210004000001004000000000000000001, 0x102424010e5449040044c02200000000000000000) :=
(br 130
(k 2 3 0x2bc938e1)
(k 5 12 0x6ba8a438cb0bb1963249b12e34c21caf13d3843243d99e0d521c708c923427a314d526238555))

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x942424010e5449040044c02200001000000000000) :=
(br 34
(k 5 11 0xbf1963141a4588d72aa234c91c2162324468e110e2bc428d520a2e8e9)
(k 5 10 0x5544488724e1926b8c520a2165f4649361667082b8ab1a63a4af))

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x942424010e5449040044c02200000000000000000) :=
(br 48
(k 4 6 0x8916208470834c7090ebe83d)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x902424010e5449040044c02200000000000000000) :=
(br 158
(k 3 4 0x1a60f4808d7)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102424010e5449040044c02200000000000000000) :=
(br 163
closed0_77
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102424010e5449040044c00200000000000000000) :=
(br 73
(k 5 10 0x16626c8292f08520a23c7495e1552bc7190511e5146b98a0d22bcb68e14f455cc9)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102404010e5449040044c00200000000000000000) :=
(br 145
(k 5 13 0x1452aa3dc8d8d51d241c9b864a022da6285f8cb4f409b2ec6588a2ac708af214514439051ee4f4a1)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102404010e5449040044800200000000000000000) :=
(br 82
closed0_76
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102004010e5449040044800200000000000000000) :=
(br 150
closed0_74
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102000010e5449040044800200000000000000000) :=
(br 142
closed0_73
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000000000001000210004000001004000000000000000001, 0x102000010e5449040040800200000000000000000) :=
(br 86
(k 3 5 0x2bccf19235440445)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000000000241000210004000001400000000000000000001, 0x100000000104004010e5449040040804240000000000000000) :=
(br 155
(k 3 5 0x7ba4a40444917)
(k 5 8 0x2765a4a395935429e384409aa2965648b95622e5cb161e6324638d50d718e9284bcc726d53))

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000000000045000210004000001400000000000000000001, 0x100000000146004010e5449040040804340000000000000000) :=
(br 88
(k 4 6 0x12f17647c47caf1ee32a47c8597510b51531)
(k 5 8 0xca97123e2ec2ec5788118447c3dc871362162ec8f8d71311ae51483115791450c71ae2bc478bf1149d))

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000000000045000210004000001400000000000000000001, 0x100000000146004010e5449040040804240000000000000000) :=
(br 68
(k 3 5 0x6593e3cc5d861)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000000000045000210004000001400000000000000000001, 0x100000000106004010e5449040040804240000000000000000) :=
(br 158
(k 4 7 0x17919f22eb89ad13b5a4b994f)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000000000041000210004000001400000000000000000001, 0x100000000106004010e5449040040804240000000000000000) :=
(br 146
closed0_91
(k 5 7 0x6548f94727a1ae41c8f94727a3085d8f732220e5d46ba7a5a4d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000000000041000210004000001400000000000000000001, 0x100000000104004010e5449040040804240000000000000000) :=
(br 153
closed0_88
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000000000000041000210004000001400000000000000000001, 0x100000000104004010e5449040040804200000000000000000) :=
(br 66
(k 5 10 0x4388f18e3245e8928ca8d71ce5c4891aa0342688c93113a5642687111517)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000000000000041000210004000001400000000000000000001, 0x100000000104000010e5449040040804200000000000000000) :=
(br 142
(k 2 3 0x10e5e575)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000000000041000210004000001400000000000000000001, 0x104000010e5449040040804200000000000000000) :=
(br 196
(k 5 8 0x7b91f11f1ee6b87ba560d725e8f8f72bc838c914f30a17ea289d9534f445)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000000000041000210004000001400000000000000000001, 0x100000010e5449040040804200000000000000000) :=
(br 154
(k 0 0 0x0)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000000000000000241000210004000001020000000000000000001, 0x100104004010e5449040140c04200000000000000000) :=
(br 139
(k 4 7 0x27a534479070e111497861)
(k 5 10 0x2a62986102eca993d17a298611a54f0559ee24a6b93713727d310d525e184e1))

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000000000241000210004000001020000000000000000001, 0x104004010e5449040140c04200000000000000000) :=
(br 172
(k 4 8 0x6392f20e45c9287091226e4bc839171ee4e8b1)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000000000241000210004000001000000000000000000001, 0x104004010e5459040140c24200000000000000000) :=
(br 107
(k 5 9 0xc097913a4f420e3491727649459d3131c4c4534bd1e6494648b154c53c9892516222537)
(k 5 11 0x5558124a12f2ea5cc958a633d591691d2404958a9af6a689293717a33ca39194c42cc738c74ec4ed17))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000000000241000210004000001000000000000000000001, 0x104004010e5449040140c24200000000000000000) :=
(br 112
(k 4 6 0x5326eca84521415e31c5992628cd5)
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000000000241000210004000001000000000000000000001, 0x104004010e5449040140c04200000000000000000) :=
(br 77
closed0_99
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000000000241000210004000001000000000000000000001, 0x104000010e5449040140c04200000000000000000) :=
(br 142
(k 4 10 0xa1aea5a50131cc288125645c85)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000000000000241000210004000001000000000000000000001, 0x104000010e5449040040c04200000000000000000) :=
(br 92
(k 4 10 0x54caa93102d0bb10627cd517a45d5912f4744e93d)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000000000000045000210004000001000000000000000000001, 0x106000010e5449840140c04200000000000000000) :=
(br 87
(k 5 10 0x534d48a693a2245893d0db2f2564448b113a4f433cc94ec38c7b8cf1925e4ac834c648cf5347493a2c531)
(k 4 5 0xbb17a3245f84dcf71c642c9f))

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000000000045000210004000001000000000000000000001, 0x106000010e5449040140c04200000000000000000) :=
(br 107
(k 4 8 0x9f28a4f4428e90d217a64917)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000000000045000210004000001000000000000000000001, 0x106000010e5449040040c04200000000000000000) :=
(br 92
(k 5 10 0x19430af22d253c6b9452b26a8ad17a07b1565e48515a4489d)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000000000041000210004000001000000000000000000001, 0x146040010e5449040050c04200000000000000000) :=
(br 78
(k 4 8 0x5354506b8c917e385451147496d)
(k 5 10 0x354354514499a62b4450c917e2ec9b9190e9354508c219653cc48e70e123e2e47b1d244865))

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000000000041000210004000001000000000000000000001, 0x106040010e5449040050c04200000000000000000) :=
(br 158
(k 5 11 0x8516d2764c4bb2ea3a42ecd715528a498428d510e114b88bb1552e241a8e2aa6a45c96d2625690f)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000000000000041000210004000001000000000000000000001, 0x106040010e5449040040c04200000000000000000) :=
(br 88
(k 4 8 0xb886117a0f4ca91d05f9193ccb592f23641c45)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000000000000041000210004000001000000000000000000001, 0x106000010e5449040040c04200000000000000000) :=
(br 146
closed0_107
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000000000000041000210004000001000000000000000000001, 0x104000010e5449040040c04200000000000000000) :=
(br 153
closed0_104
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000000000000041000210004000001000000000000000000001, 0x100000010e5449040040c04200000000000000000) :=
(br 154
(k 5 9 0x172172498811d23842e4328709262046b93a1723a48e91215e1ae2e43292628c35ca123a22461)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000000000201400210004000001000000000000000000001, 0x100400010e5449040042804200000000000000000) :=
(br 92
(k 3 4 0x1c24aca192f)
(k 5 9 0x628cb25e7b87b8cb07b99628c530f714630830a8619659ca18a34bcc70ad1e615e4049b19e4bd53))

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000000000201400210004000001000000000000000000001, 0x100400010e5449040040804200000000000000000) :=
(br 85
(k 4 8 0x15326a4bca786d063996578c509789f32d17)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000000000001400210004000001400000000000000000001, 0x102400014e5449040044804240000000000000000) :=
(br 158
(k 4 9 0x224bea722044b85d1565140af5f5b10af4e507)
(k 5 9 0x6953122641c4ec28a658f3404899075d45d489a721964e547))

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x400000102400014e5449040044c04240000000000000000) :=
(br 170
(k 3 4 0x3d172628f3)
(k 5 8 0x1470d72368091313932c9e85f5010cf1aea386ba7a328558c70cb35c13e2bc3b9964d83d1072e4c5))

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x102400014e5449040044c04240000000000000000) :=
(br 186
(k 3 4 0x2fd011961962cd7d)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x102400014e5449040044804240000000000000000) :=
(br 82
closed0_116
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x102400014e5449040044804200000000000000000) :=
(br 66
(k 5 8 0x678ad947172578f31ee13633c5794532c40431ca98f3172aa94514546c45)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x102400014e5449040040804200000000000000000) :=
(br 86
(k 4 8 0x4498e24c5c84510246c85)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x102400010e5449040040804200000000000000000) :=
(br 130
(k 2 3 0x2ac588ad)
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000000000001400210004000001000000000000000000001, 0x100400010e5449040040804200000000000000000) :=
(br 153
closed0_115
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000000000601000210004000001040000000000000000001, 0x100404010e5449040140c04200000000000000000) :=
(br 146
(k 1 1 0xbb)
(k 5 11 0x7b8db19e4ec718598bb38433c638bb1b6899570d520e1c4d70838d72bc709e61e63543543d8d21c461))

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000000000601000210004000001040000000000000000001, 0x100404010e5449040140804200000000000000000) :=
(br 82
(k 3 5 0x6a8b31763cc61)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000000000601000210004000001040000000000000000001, 0x100404010e5449040040804200000000000000000) :=
(br 92
(k 2 3 0x8456907)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000000400201000210004000001040000000000000000001, 0x144404010e5449840040824200000000000000000) :=
(br 112
(k 3 6 0x33d0518e3a4308d5)
(k 5 10 0x1b639c7185d83cc838a64c4390d508f1762cc6912728e31c79a623d8af8f30c24952b22e3a4af))

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000000000400201000210004000001040000000000000000001, 0x144404010e5449040040824200000000000000000) :=
(br 107
(k 4 10 0x4944198e24a1a4c09922c4598bb14c8b8c5)
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000000000400201000210004000001040000000000000000001, 0x144404010e5449040040804200000000000000000) :=
(br 77
(k 5 9 0xd7055a62224ac98e2c43cc348c725e36c309921ae708bb)
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000000000000205000210004000001040000000000000000001, 0x4144404010e5449040040c04200000000000000000) :=
(br 100
(k 5 8 0x6b9a922653c27c678775640f326c8f95e44c6b853dab11531)
(k 5 9 0xb317608d19e4ecdb04511aac97205d8455650517b23452d7d0cf07aa18a794b42d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000000000000205000210004000001040000000000000000001, 0x4144404010e5449040040804200000000000000000) :=
(br 82
(k 2 3 0x176ac975)
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000000000000201000210004000001040000000000000000001, 0x4144404010e5449040040804200000000000000000) :=
(br 146
closed0_131
(k 5 12 0x2b4ba94f2ae29e4eca394313e3845d88f8bb3cd5914c97861))

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000000000000201000210004000001040000000000000000001, 0x144404010e5449040040804200000000000000000) :=
(br 166
closed0_129
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000000000000201000210004000001040000000000000000001, 0x104404010e5449040040804200000000000000000) :=
(br 158
(k 5 13 0x107352638b91060b431ce12022565d93118a1d21769285d92b202308c5294354839a91724c4a1)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000000000000201000210004000001040000000000000000001, 0x100404010e5449040040804200000000000000000) :=
(br 154
closed0_126
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000000000000221000210004000009000000000000000000001, 0x140404010e5449040040844200000000000000000) :=
(br 163
(k 4 6 0x33ce31ce1aa20cb926e1724dc61)
(k 5 9 0x598c917618a2c4192a68c2558839ce24caa8718e727c3846b9312aa2e4f3))

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000000000000221000210004000009000000000000000000001, 0x100404010e5449040040844200000000000000000) :=
(br 158
(k 2 3 0x24c988e1)
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000000004000201000210004000409000000000000000000001, 0x4140644010e5449040040844200000000000000000) :=
(br 93
(k 3 4 0x1ae54c718e7)
(k 5 10 0xa4af8e108a2b24c48f94f226ba84c55320e27ca3812c931ee4dc80a4610a1acba86118a419ae39c39ce3))

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000000000000201000210004000409000000000000000000001, 0x4140644010e5449040040844200000000000000000) :=
(br 170
closed0_138
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000000000000201000210004000409000000000000000000001, 0x4140604010e5449040040844200000000000000000) :=
(br 146
(k 4 8 0x1062ecc51621e62ed5914a262be8c9)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000000000000201000210004000409000000000000000000001, 0x140604010e5449040040844200000000000000000) :=
(br 166
(k 5 11 0x24ac0845d812b251cafa260d249417629ab26cd4f1612b653d3b1474c4708af8852ea5a527)
closed0_140)

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000000000000201000210004000409000000000000000000001, 0x100604010e5449040040844200000000000000000) :=
(br 158
(k 5 10 0xaa8c511718a5c86124c2e4aa8c52724c52324a1741724689713670841d170c22eca5)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000000000000201000210104000009000000000000000000001, 0x100604010e5449040440c44200000000000000000) :=
(br 85
(k 4 7 0x29a2f6465311722ec9a8e1)
(k 5 11 0x3145c88093136c0cb3dcd51ce4d46d889202468628e10c718a2aa4186d0c525c530c24642e5350e72ec93))

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000000000000201000210104000009000000000000000000001, 0x100604010e5449040440844200000000000000000) :=
(br 82
(k 3 4 0xab2a68b8bb)
closed0_143)

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e75db0c0760844200000000000000000) :=
(br 99
(k 5 12 0x690c2234558a528e49c8b85288d4c429a49c9e8a641411525214d293b)
(k 5 7 0x12526a4bcab11f1ee13e8993d35413eaa93d24a9b97d))

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e75d90c0760844200000000000000000) :=
(br 109
(k 4 8 0x528c923e18e9895922649c3549f)
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e75d90c0660844200000000000000000) :=
(br 92
(k 0 0 0x0)
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e75d90c0640844200000000000000000) :=
(br 89
(k 3 3 0xc220c4bccb)
closed0_147)

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e75d9040640844200000000000000000) :=
(br 103
(k 4 7 0x115171921962988992e142308b3)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e7559040640844200000000000000000) :=
(br 115
(k 2 2 0x83937)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e5559040640844200000000000000000) :=
(br 121
(k 2 3 0x56c6593b)
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e5559040440844200000000000000000) :=
(br 93
(k 5 10 0x16117236c270ee15c7388295629ea986a8b919e15c3ccab1b639d7b)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x200000000000000000000201000210004000009000002000000000000001, 0x100604010e5549040440844200000000000000000) :=
(br 112
(k 4 8 0x1061a4234988a5184448b113915a9b93d)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000020001, 0x100604010e5549040440844202000000000000000) :=
(br 48
(k 4 9 0x4b88f0cb2023245d88f2345c8c50c91535d4a5)
(k 5 10 0x98a4639c9b84dc853845c83f87711236c4712e2022ec8d15f24e41c7093511e314b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000000001, 0x144604010e5549040440844202000000000020000) :=
(br 121
(k 4 7 0x10723e32c26c6106145c80961)
(k 5 12 0x988bb09b97b272315130cb2fe41d4f1c24c45c865a5eaa86298d0e62c44688f0d24049882e8c51854d))

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000000001, 0x140604010e5549040440844202000000000020000) :=
(br 154
(k 4 7 0x1aa1aa3149c8c95d480861)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000000001, 0x100604010e5549040440844202000000000020000) :=
(br 158
(k 3 4 0x41c2c5ab05593132d01)
closed0_156)

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000000001, 0x100604010e5549040440844202000000000000000) :=
(br 17
closed0_154
closed0_157)

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000000001, 0x100604010e5549040440844200000000000000000) :=
(br 61
closed0_153
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x200000000000000000000201000210004000009000000000000000000001, 0x100604010e5449040440844200000000000000000) :=
(br 116
closed0_144
closed0_159)

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x200000000000000000000201080218004000001000000000000000000001, 0x100404010e5449040058844200000000000000000) :=
(br 77
(k 4 10 0x23caf9591c2aa84795f24e4c54d25e4144f8f3)
(k 5 13 0x8991e4ec828a5038c9744ccb080a7a5585593e1c6938e115f14a5dcac9271723848296633c57d4d))

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x200000000000000000400201000218004000001000000000000000000001, 0x104404810e5449050058844200001000000000000) :=
(br 41
(k 5 13 0x25638c6591308e2344789316618a44c718e11664b865906166314e70f317a1ae4f8931b62cc9b)
(k 4 10 0xc68cf18e35c5e9952b20f44293d))

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x200000000000000000400201000218004000001000000000000000000001, 0x104404810e5449050058844200000000000000000) :=
(br 48
(k 3 4 0x1010d24142ac9b)
closed0_162)

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x200000000000000004000201000218004000001000000000000000000001, 0xc144404810e5449050058844200000000000000000) :=
(br 112
(k 4 7 0x2622f26a9051b62be27c979362cc41461)
(k 5 12 0xa51ce38c6d8d70c522618c798bd2be18a6b92f26c598988e31ae4ac738f313136cb90b09534c50b))

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x200000000000000004000201000218004000001000000000000000000001, 0x4144404810e5449050058844200000000000000000) :=
(br 167
(k 5 14 0x1966b92f1b64b9531c631cb9829a6e20c738418c71ce498b3)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x44144404810e5449050058844200000000000000000) :=
(br 146
(k 4 8 0xdb17a33c3ccb922635c20c79a6220a38d3b)
(k 5 11 0x14f2be13e3cd852e4b88e12fa079a623845c889232ba97930a308ad))

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x4144404810e5449050058844200000000000000000) :=
(br 170
closed0_165
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x4104404810e5449050058844200000000000000000) :=
(br 158
(k 5 12 0x54c9892324e31424c4688317a4acb914f26c54c939232621b46114f494b59130d720248d3b)
closed0_167)

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x104404810e5449050058844200000000000000000) :=
(br 166
closed0_163
closed0_168)

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x104404810e5449040058844200000000000000000) :=
(br 100
(k 4 9 0x308c51fc4f8a522656420231cd70c2a6905)
closed0_169)

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x100404810e5449040058844200000000000000000) :=
(br 154
(k 5 9 0x15f2aa18e7092709324618e324368c51849287093e6b823e5197d24a354798b3184a5)
closed0_170)

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x100404010e5449040058844200000000000000000) :=
(br 139
closed0_161
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x200000000000000000000201000218004000001000000000000000000001, 0x100404010e5449040048844200000000000000000) :=
(br 88
(k 5 8 0x13726a384828a51ae0e12724c4a68c245d5309288313e988d71c22949b)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x200000000000000000000201000210004000001000000000000000000001, 0x100404010ed459040048c44200000000000000000) :=
(br 77
(k 5 14 0x26235c9e86120a3cc9290722e2625881848b9ae4989f0c525e1ec5688525627cc90c913e53513)
(k 5 12 0x9d8e720236c678c913e19e5543088114d2fa6844486127a639530c5354354748628d553595131494d7))

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x200000000000000000000201000210004000001000000000000000000001, 0x100404010ed459040048844200000000000000000) :=
(br 82
(k 4 10 0x6395520a14f20a6388124a4d45e8d50d51a461)
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x200000000000000000000201000210004000001000000000000000000001, 0x100404010ed449040048844200000000000000000) :=
(br 112
(k 4 9 0x39c216638d535c798cf16217a7189f)
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x200000000000000000040005000210004000011000000000000000000001, 0x102404010e5449040040c04200000000000000000) :=
(br 158
(k 3 5 0x23c0516b2f44e887)
(k 5 9 0x64418890e24c4bc87193108f1e6939361920149894b23217d58c4e8c956c699ae11a1121b4408c901487))

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x200000000000000000000105000210004000011020000000000000000001, 0x502404010e5449040040c04200000000000000000) :=
(br 156
(k 3 6 0x3dd592a656c828c9)
(k 5 13 0x1e635ccb18a27c32b0634c54c328d336c6484f8830ca3247b0bb11e2fc9d0e318a42cbd))

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x200000000000000000000105000210004000011000000000000000000001, 0x502404010e5449040040c04200000000000000000) :=
(br 77
closed0_178
(k 5 11 0xc90479794dcbe9ae5d41ec6589d11a2f4418bf0cb0ba698e30cb18a35c5f8bd23caf))

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x200000000000000000000005000210004000011000000000000000000001, 0x502404010e5449040040c04200000000000000000) :=
(br 152
closed0_179
(k 4 5 0x2f436a4e2264ac9b0f311e234af))

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x200000000000000000000005000210004000011000000000000000000001, 0x102404010e5449040040c04200000000000000000) :=
(br 162
closed0_177
closed0_180)

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x200000000000000000000005000210004000011000000000000000000001, 0x102404010e5449040040804200000000000000000) :=
(br 82
(k 5 9 0x262308478452b24e854cbeab6c68a997530245c4491f4e445c6285f8d725e49cbe89f42d4508f09d2bd3d)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x200000000000000000004005000210004000001400000000000000000001, 0x112604010e5449040450804240000000000000000) :=
(br 52
(k 4 6 0x26c4b8af0a9af245d0711e22e4d4cb)
(k 5 10 0x1021963084e88145c2e9ae0c217e32c8b87f20ea29692ec16632c478db082224698c23a43d))

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x200000000000000000004005000210004000001400000000000000000001, 0x112604010e5449040450804200000000000000000) :=
(br 66
(k 3 5 0xd73dc3c8418712bc45)
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x200000000000000000004005000210004000001400000000000000000001, 0x112604010e5449040050804200000000000000000) :=
(br 94
(k 4 8 0xd7082314448f70e2184514bb)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x200000000000000000004005000210004000001400000000000000000001, 0x102604010e5449040050804200000000000000000) :=
(br 156
(k 3 5 0x6b8bb28a8b8c5)
closed0_185)

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x200000000000000000004005000210004000001400000000000000000001, 0x102404010e5449040050804200000000000000000) :=
(br 149
(k 3 5 0x57c5f86b8f74ec838af)
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x1000000542404010e5449040050844340000000000000000) :=
(br 198
(k 5 10 0xa993753c4bc8f9371ee53d552765a44dc6290527652ca9a722aa4e45549caa64ed5b)
(k 4 7 0x1562a64ac8d8c91845c83d))

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x542404010e5449040050844340000000000000000) :=
(br 188
(k 4 7 0xc51764ec3cc51a6a0f7654c296918a63445)
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x142404010e5449040050844340000000000000000) :=
(br 162
(k 4 8 0xd318a1ae2fc4f94f117176314d30f246d0b)
closed0_189)

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x142404010e5449040050844300000000000000000) :=
(br 66
(k 4 10 0x559ee1432321ec989ee47c57af222879)
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x142404010e5449040050804300000000000000000) :=
(br 78
(k 5 6 0xd61cc3c8958f328a2fc810d717614f42d4526a1c461)
closed0_191)

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x142404010e5449040050804200000000000000000) :=
(br 68
(k 5 9 0x5793b26e514554a287956c28a658c7214146c087109a216658bd1452162f48f9553cc3dc579074ac61)
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x200000000000000000000005000210004000001400000000000000000001, 0x102404010e5449040050804200000000000000000) :=
(br 158
closed0_187
closed0_193)

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x200000000000000000000005000210004010001040000000000000000001, 0x102404010e5449040050c04200000000000000000) :=
(br 143
(k 3 7 0x1b627c118d72ae98887)
(k 5 10 0x1421ec628cf09238c42879071ab642c6b88515a348a787b12756c9b9571c61ae26c578c511531))

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x200000000000000000000005000210004010001000000000000000000001, 0x102404010e5449040050c04200000000000000000) :=
(br 78
closed0_195
(k 5 9 0x3543083d95e0f215e0f62f49b4c40f22f56310a46d45082184c5))

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x200000000000000000000405000210004000001040000000000000000001, 0x102404010e5449450050c04200000000000000000) :=
(br 79
(k 4 13 0x5c89395b1ee2bc6d91f1767983d15a234408c5)
(k 5 10 0x2364c4348711025d8224b90231a6579e6042284148812b414c3088135c3cc8d))

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x200000000000000000000405000210004000001040000000000000000001, 0x102404010e5449050050c04200000000000000000) :=
(br 106
(k 2 3 0x2c2564bb)
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x200000000000000000000005000210006000001040000000000000000001, 0x104107c04014e5449050050c04210000000000000000) :=
(br 157
(k 4 7 0x748f30a212e508898af5c4e2989)
(k 5 9 0xc48b92e65f4a59370b928a2ece323e1ae2fc8f94f0d7172a996b0d55c50b))

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x200000000000000000000005000210006000001040000000000000000001, 0x104107404014e5449050050c04210000000000000000) :=
(br 151
(k 3 6 0x5c88d2ea5f4a291f)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x200000000000000000000005000210006000001040000000000000000001, 0x104107404010e5449050050c04210000000000000000) :=
(br 130
(k 0 0 0x0)
closed0_200)

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x200000000000000000000005000210004000001040000000000000000001, 0x104107404010e5449050050c04210000000000000000) :=
(br 109
closed0_201
(k 3 4 0x19e2fc698b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x200000000000000000000005000210004000001040000000000000000001, 0x4107404010e5449050050c04210000000000000000) :=
(br 172
(k 5 9 0x2846906a8d21b489889014468511c51562146a8c50850f23545584214445)
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x200000000000000000000005000210004000001040000000000000000001, 0x4107404010e5449050050c04200000000000000000) :=
(br 64
(k 5 14 0x1ae5d8f313617e33c4489f0e625c598c70f68585f8cf20e9e88518a04dabe16c5594529e27cbb17e41469)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x200000000000000000000005000210004000001040000000000000000001, 0x107404010e5449050050c04200000000000000000) :=
(br 166
(k 3 4 0x10e5d8678d32bc33cd7)
closed0_204)

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x200000000000000000000005000210004000001040000000000000000001, 0x106404010e5449050050c04200000000000000000) :=
(br 152
(k 5 11 0x6d83d11f0cf1565d8832bc2ed131021e62ec9b08989b1726d95a0ad36cd70af1762fc2bcc520a2e49f)
closed0_205)

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x200000000000000000000005000210004000001040000000000000000001, 0x102404010e5449050050c04200000000000000000) :=
(br 154
closed0_198
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x200000000000000000004005000210004000001000000000000000000001, 0x106404010e5449050058c44200000400000000000) :=
(br 92
(k 5 8 0x468b49422ae26e9d86a95b2fa5ad613dc2e66d8d50e2698bd)
(k 5 10 0xcf15611a5acf717a1e414226c899762fcb587917aca86b91320e176699170f25ad45))

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x200000000000000000004005000210004000001000000000000000000001, 0x106404010e5449050058c44200000000000000000) :=
(br 46
(k 4 6 0x19e4ac6b9a620e314790679ae5acbd)
closed0_208)

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x200000000000000000004005000210004000001000000000000000000001, 0x102404010e5449050058c44200000000000000000) :=
(br 154
(k 3 5 0x6b99517235469)
closed0_209)

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x200000000000000000004005000210004000001000000000000000000001, 0x102404010e5449050050c44200000000000000000) :=
(br 87
(k 5 11 0x678e32562acda9351351b6ca8d51952fa20c6a9350d22d25e92b1ae5c85d)
closed0_210)

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x200000000000000000000005000210004000001000100000000000000001, 0x142404010e5449050058c64200000000000000000) :=
(br 92
(k 5 10 0x1ee408ca0965e832a0a2b41b412aaa15646c851c92341750863290223535)
(k 4 7 0x44c5e8f30e22b4828a28c517a2b473))

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x200000000000000000000005000210004000001000100000000000000001, 0x142404010e5449050050c64200000000000000000) :=
(br 87
(k 5 11 0x3a43d8bd1744d4b09b509413e20c5d8f310e36c5311a1b55906d0c2234b9)
closed0_212)

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x200000000000000000000005000210004000001000100000000000000001, 0x142404010e5449050050c44200000000000000000) :=
(br 77
(k 4 12 0xf7176ac90b10e298ab0c22088117211314cbd)
closed0_213)

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x40543404010e5449850054cc4300000000000000000) :=
(br 65
(k 5 8 0xb92262bc8f8ab13626a1591149a90e26c57976172214f3)
(k 5 12 0x25e3dc564a32d24d4509134ec08724e44cf719eac91b2c65c5431360631765c8938ba214f3))

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x40543404010e5449050054cc4300000000000000000) :=
(br 107
(k 4 7 0xd240a761ee56ca58a315e34d35)
closed0_215)

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x543404010e5449050054cc4300000000000000000) :=
(br 170
(k 5 11 0x13535c978f322626a2e49b8d715e0afa864dc828da174c685d84d214450f34bcdb)
closed0_216)

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x542404010e5449050054cc4300000000000000000) :=
(br 152
(k 5 10 0xf720c678bb0429e62ec6dab24d4b914b12e20caf0bb26c5d4d7)
closed0_217)

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x142404010e5449050054cc4300000000000000000) :=
(br 162
(k 4 6 0x1a646c41c938c719e7184788d99e2fd5b)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x142404010e5449050050cc4300000000000000000) :=
(br 86
(k 4 8 0x8f194428452ae21c8d8af)
closed0_219)

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x200000000000100000000005000210004000001000000000000000000001, 0x142404010e5449050050c44300000000000000000) :=
(br 79
(k 5 11 0x1cc4181e8c51134c47487b3dc35cd30bb1a44386986a9ee4dc9b07b1721a4af)
closed0_220)

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x200000000000000000000005000210004004001000000000000000000001, 0x1000000542604010e5449850050c64300000000000000000) :=
(br 65
(k 5 8 0x3926a36c2620e62288547cab09717e5d48106d8e323e2993e1b634d0b)
(k 5 10 0x3dc8d83d23c3b87f10a1725645095e4d432c5c81b4b90e32bc2bc6a8b90e22046d8fe0e32bc8514c9f))

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x200000000000000000000005000210004004001000000000000000000001, 0x1000000542404010e5449850050c64300000000000000000) :=
(br 149
(k 4 6 0x33d592aa302c682049f56c34d0b)
closed0_222)

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x200000000000000000000005000210004004001000000000000000000001, 0x1000000542404010e5449050050c64300000000000000000) :=
(br 107
(k 4 8 0x33c4d4b922e0f714c9f15e4ac698bd)
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x200000000000000000000005000210004004001000000000000000000001, 0x1000000542404010e5449050050c44300000000000000000) :=
(br 77
(k 5 10 0x2ac1ec8595b10a4185d1ae2ec20410231c82a62298b927c45ca98e325e2acbd)
closed0_224)

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x200000000000000000000005000210004004001000000000000000000001, 0x1000000142404010e5449050050c44300000000000000000) :=
(br 162
(k 5 9 0x45c978c758c8d9362f50b16b16322e1e439ab235d5b)
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x200000000000000000000005000210004000001000000000000000000001, 0x1000000142404010e5449054050c44310001000000000000) :=
(br 70
(k 5 12 0x1a63cc6d8e9094428d52bca28658bf1763dd1314c36c2e8ad14214445)
(k 5 12 0x604508ad1ee2bc2ec5f9b61d206995e36ce306a354a28bf14c9f1560e92bc85))

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x200000000000000000000005000210004000001000000000000000000001, 0x1000000142404010e5449054050c44300001000000000000) :=
(br 64
(k 4 9 0x4c4748439131ae3a4959372767b8bf)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x200000000000000000000005000210004000001000000000000000000001, 0x1000000142404010e5449054050c44300000000000000000) :=
(br 48
(k 5 10 0x11f28a6d85d836cbb166439451740ba36c6795e44c5f4718db0db21cbb2165148d08d28a2e481)
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x200000000000000000000005000210004000001000000000000000000001, 0x1000000142404010e5449050050c44300000000000000000) :=
(br 98
closed0_226
closed0_229)

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x200000000000000000040001000210004000011000000000000000000001, 0x14a446014e5449060042804200000000000000000) :=
(br 82
(k 3 5 0x34c4644197e1a68388f)
(k 5 11 0x51c48d070cf2164bc719131cc628798791662fc4789d0bd07f3cc4e88f114628598f64d887))

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x14a446014e5449060042804200000000000000000) :=
(br 162
closed0_231
(k 2 2 0x838af))

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x14a446010e5449060042804200000000000000000) :=
(br 130
(k 1 1 0x10f)
closed0_232)

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x14a446010e5449040042804200000000000000000) :=
(br 101
(k 4 6 0x898e10e6246414384528c20a50dc469a6a28af)
closed0_233)

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x14a446010e5449040040804200000000000000000) :=
(br 85
(k 4 8 0x2bd310578c562ca299641c8f8f3)
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x142446010e5449040040804200000000000000000) :=
(br 155
(k 3 6 0x21e38c809a627545)
closed0_235)

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x142444010e5449040040804200000000000000000) :=
(br 141
(k 5 8 0xa193126e3154519241426c70905192216384f313929445)
closed0_236)

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x200000000000000000000001000210004000011000000000000000000001, 0x102444010e5449040040804200000000000000000) :=
(br 158
(k 4 8 0xa284d176534b485e85c4ba8c515c3b9a62bccb)
closed0_237)

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x200000000000000000004001000210004000009400000000000000000001, 0x102444010e5449040050804200000000000000000) :=
(br 131
(k 3 7 0x1063d8ab1ae1ac5d97d)
(k 5 9 0x1aa55434d7527206a9764056b27235c690cb18e1d219623c38a722290a1ee35cbd))

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x200000000000000000004001000210004000009000000000000000000001, 0x102444010e5449040050c06200000000000000000) :=
(br 98
(k 3 5 0x1ae8397a156428d5)
(k 5 9 0x93a4615a33c6b8bb3841a4389721d26545c82247b11e2ad6b19541c6585c9472aa44c2e93111485))

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x200000000000000000004001000210004000009000000000000000000001, 0x102444010e5449040050c04200000000000000000) :=
(br 73
(k 4 9 0x5c835c56a6241c3484521470861)
closed0_240)

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x200000000000000000004001000210004000009000000000000000000001, 0x102444010e5449040050804200000000000000000) :=
(br 82
closed0_239
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x200000000000000000004001000210004000001400000000000000000001, 0x102444018e544904405c944240000000000000000) :=
(br 71
(k 3 5 0x19508a3545e861)
(k 5 11 0x5e8d30fc3d8a287b8831ae47d751563a49b9961ee1ee2ec691ae6a86a8e934a1a61e85fa8a5d539))

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x200000000000000000004001000210004000001400000000000000000001, 0x102444010e544904405c944240000000000000000) :=
(br 131
(k 2 3 0x17aba8d3)
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e544904405cd44240000000000000000) :=
(br 170
(k 4 8 0xd31961145d90f1ae6a931)
(k 5 8 0x31217a384cb0832021ec2344b8bf156659a60d40c2468970bb2ae4e4f70f228eba861c8f35cd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e544904405c944240000000000000000) :=
(br 82
closed0_244
closed0_245)

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e544904005c944240000000000000000) :=
(br 98
(k 3 6 0x32c528d50bf34c748f7)
closed0_246)

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e544904005c944200000000000000000) :=
(br 66
(k 5 8 0x738cf30e1ae47c87b5614a228bb0bb2724046586594a4ec17631cd51964c42eca5114f7)
closed0_247)

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e544904005c904200000000000000000) :=
(br 78
(k 5 10 0xe21a420c6b8e1354748584b88e11d26a86a8d25343a45c90a228c5)
closed0_248)

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e5449040058904200000000000000000) :=
(br 86
(k 4 6 0xd510a33c17233cd51143c89d)
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e5449040058804200000000000000000) :=
(br 80
(k 5 12 0x2740b3274718cb19e6aa8a3dc3544e90a5b41aa7b89d2e42e4229392da4c4c5)
closed0_250)

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x200000000000000000004001000210004000001000000000000000000001, 0x102444010e5449040050804200000000000000000) :=
(br 87
closed0_242
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x200000000000000000400001000210004000001000000000000000000001, 0x14244c010e544984005c804200000000000000000) :=
(br 163
(k 5 8 0x1c634c176898e32869395520a17a3542f5271a60d50a45d93e3249b)
(k 5 10 0x9b1631d21550d67b93144c9d8314439051aa1a4f749c3147493ac683244f8f726c9d874a4e46d5b))

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x200000000000000000400001000210004000001000000000000000000001, 0x14244c010e5449840054804200000000000000000) :=
(br 87
(k 5 11 0x262414a9a9e49c6a94b2760d332c478f31d235483a8e0cb24e4ec4f98a3555b13120e5652f)
closed0_253)

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x200000000000000000400001000210004000001000000000000000000001, 0x142444010e5449840054804200000000000000000) :=
(br 143
(k 4 8 0x1aa32c4143148298e262a99551aa57943)
closed0_254)

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x200000000000000000400001000210004000001000000000000000000001, 0x142444010e5449040054804200000000000000000) :=
(br 107
(k 5 11 0x35434c8398a2024289d95e26254c6aa3e0be1fc4786a95e2144e8871ce10224c4299e47c45)
closed0_255)

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x200000000000000004000801000210004000001000000000000000000001, 0x204142464010e5449040054804200000000000000000) :=
(br 143
(k 3 5 0x4043d8478d52bcb18f3)
(k 5 9 0x41c5796128a52c8d8628e71ae3cc5f46496634c3cc8d8a551d0109b17e27c6a887172384e3))

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x200000000000000004000801000210004000001000000000000000000001, 0x4142464010e5449040054804200000000000000000) :=
(br 173
(k 4 6 0x1c627c8785f9ae2867991f)
closed0_257)

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x400000010414a464014e5449044054804340000000000000000) :=
(br 162
(k 5 8 0x3cd0b16320e31a9c88a2726a820e4e461684c68d35f44c571)
(k 5 13 0x811925f58d28e0e24c431d01101262c683d1020f731c6a91e101216baa362e46344534a3a4a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_260 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x400000010414a464014e5449040054804340000000000000000) :=
(br 98
(k 5 9 0x16b2ae28e294e92c209a1ec5e89f0af14a2e4934bc114b58a50f21367b91f1c69c84c4a2a5e35c81)
closed0_259)

set_option maxHeartbeats 8000000 in
private theorem closed0_261 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x400000000414a464014e5449040054804340000000000000000) :=
(br 172
(k 4 7 0xaf17206395e2945c98a51445)
closed0_260)

set_option maxHeartbeats 8000000 in
private theorem closed0_262 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x400000000414a464014e5449040054804300000000000000000) :=
(br 66
(k 4 9 0x1aa629010c51aea2846ca287915e234b496140445)
closed0_261)

set_option maxHeartbeats 8000000 in
private theorem closed0_263 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x400000000414a464010e5449040054804300000000000000000) :=
(br 130
(k 4 7 0x5d8c931a1534c45c8d52866291b)
closed0_262)

set_option maxHeartbeats 8000000 in
private theorem closed0_264 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x414a464010e5449040054804300000000000000000) :=
(br 202
(k 4 6 0x26234c6a88590150c7494b)
closed0_263)

set_option maxHeartbeats 8000000 in
private theorem closed0_265 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x414a464010e5449040054804200000000000000000) :=
(br 68
(k 5 7 0x10128a3844059510f2023a4b08c20a51846b90523e9c947)
closed0_264)

set_option maxHeartbeats 8000000 in
private theorem closed0_266 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x4142464010e5449040054804200000000000000000) :=
(br 155
closed0_258
closed0_265)

set_option maxHeartbeats 8000000 in
private theorem closed0_267 : ClosedState 0 238 (0x200000000000000004000001000210004000001000000000000000000001, 0x4142444010e5449040054804200000000000000000) :=
(br 145
(k 5 15 0xa3957404798bb2c23dc2ea528292c2214b69ad1ee564a28e14e4ca94b0798d340537)
closed0_266)

set_option maxHeartbeats 8000000 in
private theorem closed0_268 : ClosedState 0 238 (0x200000000000000000040001000310004000001000000000000000000001, 0x244942444010e5449044054804340000000000000000) :=
(br 101
(k 4 6 0x6984513946c25eaf94b2c234c9b)
(k 5 10 0x25e4991b1e65ac5f8274838791c43d88f09c9362fc3994f46ca50371ae598c9))

set_option maxHeartbeats 8000000 in
private theorem closed0_269 : ClosedState 0 238 (0x200000000000000000040001000310004000001000000000000000000001, 0x244942444010e5449044054804300000000000000000) :=
(br 66
(k 3 5 0x69c528d71192c61b98d)
closed0_268)

set_option maxHeartbeats 8000000 in
private theorem closed0_270 : ClosedState 0 238 (0x200000000000000000040001000210004000001000000000000000000001, 0x244942444010e5449044054804300000000000000000) :=
(br 128
closed0_269
(k 5 10 0x6346995913e1311c61c238cab89f2754311934a57ca5ac2262a78878f349d0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_271 : ClosedState 0 238 (0x200000000000000000040001000210004000001000000000000000000001, 0x244942444010e5449044054804200000000000000000) :=
(br 68
(k 4 5 0x2320f225c69a022164042ea6550129461)
closed0_270)

set_option maxHeartbeats 8000000 in
private theorem closed0_272 : ClosedState 0 238 (0x200000000000000000040001000210004000001000000000000000000001, 0x244942444010e5449040054804200000000000000000) :=
(br 98
(k 5 10 0x1ae295a119623c464464cb2b26545c88f42c19235d0b20e2f46a8cf1c62e461)
closed0_271)

set_option maxHeartbeats 8000000 in
private theorem closed0_273 : ClosedState 0 238 (0x200000000000000000040001000210004000001000000000000000000001, 0x244142444010e5449040054804200000000000000000) :=
(br 163
(k 5 12 0xb093b2264e45f4b094f24644c1ae4f9a6114cb0d73cc404b08d341c4ed1b0e319634c4f8f310135d37)
closed0_272)

set_option maxHeartbeats 8000000 in
private theorem closed0_274 : ClosedState 0 238 (0x200000000000000000040001000210004000001000000000000000000001, 0x44142444010e5449040054804200000000000000000) :=
(br 173
(k 5 13 0x31c3f89f19e2fc8796334a415310c08d531c5f8d72b232c799614dc2ea8c96149c6253b)
closed0_273)

set_option maxHeartbeats 8000000 in
private theorem closed0_275 : ClosedState 0 238 (0x200000000000000000000001000210004000001000000000000000000001, 0x44142444010e5449040054804200000000000000000) :=
(br 162
closed0_274
(k 4 7 0x1754c43243089b92f5b44c57d32c8d8d5))

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000001000210004000001000000000000000000001, 0x10e5449040040800200000000000000000) :=
(br 160
(br 158
closed0_16
(br 153
closed0_21
(br 100
closed0_22
(br 150
closed0_27
(br 154
closed0_35
(br 166
closed0_40
(br 170
closed0_48
(br 162
closed0_53
closed0_67))))))))
(br 74
(br 153
closed0_72
closed0_87)
(br 150
(br 82
closed0_97
closed0_113)
(br 142
closed0_123
(br 153
(br 78
closed0_135
(br 87
(br 149
closed0_137
(br 94
closed0_142
closed0_160))
(br 123
closed0_173
closed0_176)))
(br 146
(br 88
closed0_182
(br 82
closed0_194
(br 100
closed0_196
(br 78
closed0_207
(br 158
closed0_211
(br 68
closed0_214
(br 188
closed0_221
closed0_230)))))))
(br 88
closed0_238
(br 158
closed0_252
(br 86
(k 4 7 0x10a384890f214d2747096d11432901)
(br 166
closed0_256
(br 170
closed0_267
closed0_275)))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000010400000210004040000000000000000000000001, 0x204001020c08002000c5049000040010000000000000000000) :=
(br 125
(k 3 5 0x44465810e5699ea18d7)
(k 5 13 0xd72ec3d9132b642c5d4b18d72161ec3a5431794bc4885589114a5d866c6b9464e8549ee308cb))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000010400000210004040000000000000000000000001, 0x204001020c08002000c5049000040000000000000000000000) :=
(br 76
(k 3 6 0x42c4649192725e3a563)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000010400000210004040000000000000000000000001, 0x204001020c08002000c5049000000000000000000000000000) :=
(br 90
(k 3 7 0x25e49c9091121646563)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000010400000210004040000000000000000000000001, 0x204001020408002000c5049000000000000000000000000000) :=
(br 163
(k 5 11 0x33c8587b2864bc28c8891319e24c3d9272164c8518cb0f644cfb065a3e20c939132964c4b5)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000410000000210004040000000000000000000000001, 0x20400102040c002004c5049810040000000000000000000000) :=
(br 186
(k 4 8 0x4f983216b190115224e5689e8f72ce42c81)
(k 5 12 0x244ae92113a25a1d424e8fad624c7b95f053c9ea226795b2163dc8bac625a4f5011b35c565))

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000410000000210004040000000000000000000000001, 0x20400102040c002004c5049010040000000000000000000000) :=
(br 107
(k 3 4 0x1d224454899)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000410000000210004040000000000000000000000001, 0x20400102040c002004c5049000040000000000000000000000) :=
(br 100
(k 5 11 0x25a4044d9112b44497511a09b232568c287d8615d4968c32424e881214978e9)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000410000000210004040000000000000000000000001, 0x20400102040c002004c5049000000000000000000000000000) :=
(br 90
(k 4 7 0x93222b19711715e44489888917647c81)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000010080000210004040000000000000000000000001, 0x20400102440c002004c5049000000000000000000000000000) :=
(br 186
(k 4 7 0x5993123e324ae88f971091996a3ace29e51d13)
(k 5 9 0x10112d21247c80a865c44056708fa5a23e688b32125a913))

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000010000000210004060000000000000000000000001, 0x20440102440c802004c5049000040000040000000000000000) :=
(br 178
(k 5 15 0x99212a18fb1c213e42d111563dc749174b4ab88fa66143222404a51c298913)
(k 4 8 0x4b47b913242b589693313e44490a8655c4f509))

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000010000000210004060000000000000000000000001, 0x20400102440c802004c5049000040000040000000000000000) :=
(br 186
(k 5 10 0x8f829e8b90b4c48fa7a23e45d2d11151c47c80842d3d11255cae94a918e9)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000010000000210004060000000000000000000000001, 0x20400102440c802004c5049000040000000000000000000000) :=
(br 66
(k 3 6 0x2642168f9174b457921)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000010000000210004060000000000000000000000001, 0x20400102440c802004c5049000000000000000000000000000) :=
(br 90
(k 2 2 0x7b92d)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000010000000210004040040000000000000000000001, 0x20400102440c802004c5049020000000000000000000000000) :=
(br 174
(k 4 8 0x47c599872c611f28e96a8612d23ea1ab655c464f7)
(k 5 10 0x1121ecb59210bf444ad84048f24247c7090b17e28e4d88491f49d43))

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000030000000210004040000000000000000000000001, 0x20400102440c802004cd049020040000000000000000000000) :=
(br 82
(k 5 9 0xb19690b1abe67c8faba4b4c3823c7d89b57d090ad11f2fc99)
(k 5 10 0x49c85a5a2cc8c91107da4e4cc26649d1133c8585190947c8989691322e47d010bf216302678a94c565))

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000030000000210004040000000000000000000000001, 0x20400102440c802004c5049020040000000000000000000000) :=
(br 123
(k 2 3 0x404c292d)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102460c802104c5049020040000000000000000000000) :=
(br 66
(k 5 13 0x46496847ca4b2e674c896711aba96508faea1744696557c264ae9c225ab489e9572324b521)
(k 4 6 0x13e30c23e3ed972ae8b913))

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102460c802004c5049020040000000000000000000000) :=
(br 136
(k 5 11 0x2169e90925a2029896517611e33caf9f628e19e5188091eb3852caf93b23cc99192aea78ab94729e48513)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102440c802004c5049020040000000000000000000000) :=
(br 161
closed1_15
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102440c802004c5049020000000000000000000000000) :=
(br 90
closed1_13
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102440c802004c5049000000000000000000000000000) :=
(br 101
closed1_12
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102440c002004c5049000000000000000000000000000) :=
(br 151
closed1_8
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000000010000000210004040000000000000000000000001, 0x20400102040c002004c5049000000000000000000000000000) :=
(br 166
closed1_7
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000000c00400000210004040000000000000000000000001, 0x8000204001020509003000c5049000040000000000000000000000) :=
(br 174
(k 4 6 0x43c308489212b27d89917924e48511)
(k 5 14 0x9995b33e64c3265d48893d25e9994333e5ad5f30e30eab9630709111d24c8ac9f658d2d))

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000000c00400000210004040000000000000000000000001, 0x204001020509003000c5049000040000000000000000000000) :=
(br 215
(k 5 10 0x9990f64ca196b2b658c9e8b59ae0e12224c8fb31248547)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000000400400000210004040000000000000000000000001, 0x204001028509003000c5049000040010000000000000000000) :=
(br 125
(k 4 10 0x9d21c5d8e70fe568c50e7222578b313d2c64ecab)
(k 5 10 0x2be524a1a1e56c9e85687b22260c44c912eebf88397611336c859ae30256ca18f718152461))

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000000000000400400000210004040000000000000000000000001, 0x204001028509003000c5049000040000000000000000000000) :=
(br 76
(k 4 10 0x7520a23e438712b4518af1123145fcab)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000000000000400400000210004040000000000000000000000001, 0x204001020509003000c5049000040000000000000000000000) :=
(br 167
closed1_24
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000000000000400400000210004040000000000000000000000001, 0x204001020509002000c5049000040000000000000000000000) :=
(br 140
(k 3 7 0x2224e9050c2224628a9)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000000400400000210004040000000000000000000000001, 0x204001020509002000c5049000000000000000000000000000) :=
(br 90
(k 5 10 0x121089092748931325d42258112d17547c4853305daf222490aba56d07077232484cb0e90f224511)
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000000400400000210004040000000000000000000000001, 0x204001020508002000c5049000000000000000000000000000) :=
(br 152
(k 2 2 0xa18b5)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000000000400000210004040000010000000000000000001, 0x204001024508002004c5059000000000000000000000000000) :=
(br 64
(k 5 10 0xc5222244830871493dc3a8431263b92d07b10e2445293a1c44748f862a9242c89)
(k 5 10 0xf2ae9492d23a42746590715ac089994707742c6786b8e23a42d44b474b6a498c511927a06aae94927511))

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000000000400000210004040000010000000000000000001, 0x204001024508002004c5049000000000000000000000000000) :=
(br 112
(k 5 8 0x1072045395d2ae2929785388914aa1821ce911f25aa189daae4bd47)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000000000400000210004040000010000000000000000001, 0x204001024508002000c5049000000000000000000000000000) :=
(br 130
(k 1 1 0x12f)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000000000000000000500000210004040000000000000000000000001, 0x204001024508002004c5059000000010000000000000000000) :=
(br 90
(k 4 7 0x748810244ad33d431791d21ed2f09214a204cb)
(k 5 10 0x5689d12243c91867a5e1ae2bca310f2462a46d99623e53c4e9110c2558888cf181244518a193a51cfb))

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000000000000000000500000210004040000000000000000000000001, 0x204001024508002004c5049000000010000000000000000000) :=
(br 112
(k 3 4 0x2496a748cb)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000000000000000000400000210014040000000000000000000000001, 0x204001025509002004c5049000000010000000000000000000) :=
(br 186
(k 5 12 0x52cb19131464f48e85399647c2be61d792b2a795713d4bc2d547)
(k 4 8 0x9f09223248ca718a2249984493310ea3881))

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000001000000800400000210004040000000000000000000000001, 0x204001025509002004c5059000000010000000000000000000) :=
(br 163
(k 4 6 0xbc8889c3465432d610e47d21)
(k 5 11 0x96aca5d53306d89f1568385347c10e968cf2c6274912ae5686299619659589))

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x214401025709802004c5059020000810000000000000000000) :=
(br 171
(k 1 1 0xe9)
(k 5 11 0x8895b0f60ab574bb94b22259427c55a662d50716d1330fb1ae96aba13b5949e95d28ec3888ac6bf96b))

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x214401025509802004c5059020000810000000000000000000) :=
(br 161
(k 5 6 0x9995730e4e88f8fb01e94b2b4cf4b41794f4a390e2d563)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x214401025509002004c5059020000810000000000000000000) :=
(br 151
(k 3 6 0x9693d2b258cc496d)
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x214401025509002004c5059000000810000000000000000000) :=
(br 101
(k 2 3 0x4b45d89f)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x214401025509002004c5059000000010000000000000000000) :=
(br 83
(k 5 8 0x1d48f89695d2ae9d8cf02915a558568e9196d784858735e20d47)
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x214001025509002004c5059000000010000000000000000000) :=
(br 186
(k 3 6 0x628811262e44e8cf)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000000800400000210004040000000000000000000000001, 0x204001025509002004c5059000000010000000000000000000) :=
(br 192
closed1_37
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x2040012add09002004c5059000000010000000000000000000) :=
(br 161
(k 5 9 0x5648e91316304fa1e5dc7ba762c66794e2ee36c3f8e73ec41c659111c35749992111d17e58d2d0cb294b5)
(k 4 8 0x4ec4bca71f61f6a59594f48f913))

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x2040010add09002004c5059000000010000000000000000000) :=
(br 173
(k 5 10 0x23a48cb4a0e57c42d1f0e93dc296918cf2264cc8f92727658d21)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x20400102dd09002004c5059000000010000000000000000000) :=
(br 171
(k 4 8 0xc89751ee9e8c38fb2ca4cc7b95d50c4855b)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x20400102d509002004c5059000000010000000000000000000) :=
(br 163
(k 5 9 0x8c8888d72fe0e927d5b10f60c6794e03f95aa195b27a47cfb1791194449092f0ad3a4b5)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x204001025509002004c5059000000010000000000000000000) :=
(br 167
closed1_44
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x204001025509002004c5049000000010000000000000000000) :=
(br 112
closed1_36
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x204001024509002004c5049000000010000000000000000000) :=
(br 164
(k 5 9 0xd25a95a16a184c48fb18a408b1874aea3ed1113d04489d4b4910812ea47d816442c651c74aea5a4e1)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000000400000210004040000000000000000000000001, 0x204001024508002004c5049000000010000000000000000000) :=
(br 152
closed1_35
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000404000000210004040000000000000000000000001, 0x20400102050c012000c5049000000000000000000000000000) :=
(br 180
(k 4 8 0x2326288eaca23a47d87102244848d1)
(k 5 13 0x988a9132111474498d70fb4045489895a2044055f09346462852d312f257c424a918a2c6b894951d75))

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000404000000210004040000000000000000000000001, 0x20400102050c002000c5049000000000000000000000000000) :=
(br 144
(k 3 6 0x2965798a5a4b1909)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000400080000210004040000000000000000000000001, 0x20400102054d002000c5049000000000000000000000000000) :=
(br 137
(k 2 2 0x40569)
(k 5 14 0x448e12925c413a2bc73a425e4a498a14f1568096d29249c8b9092e22daa58e75d42d4a39a221652d05))

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000000400080000210004040000000000000000000000001, 0x20400102054c002000c5049000000000000000000000000000) :=
(br 152
(k 4 8 0x2ba43c90909202314a78e7)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000000c00100000210004040000000000000000000000001, 0x20400102054c802000c5049100000000000000000000000000) :=
(br 98
(k 3 6 0x156c88e92221cec3981)
(k 5 16 0x1112663a422e44455a4e24c3f9871363a56536a212465051964047083ec5a8a924e45c8e90959543))

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000000400100000210004040000000000000000000000001, 0x20400102854c803000c5049104000020000000000000000000) :=
(br 212
(k 5 11 0x848b50ba95d10a4e87f2122d470c7549c8085587f10a28c48865a664450b)
(k 5 8 0xc493a23e9684e96522e2d4a92020fb595430b52ca2ad0b))

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000000000000000400100000210004040000000000000000000000001, 0x20400102854c803000c5049104000000000000000000000000) :=
(br 77
(k 5 10 0x22e4744f94324e43c5a89994324e8488789328e18c6d87f42c40456c3fa16385a9)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000000400100000210004040000000000000000000000001, 0x20400102854c802000c5049104000000000000000000000000) :=
(br 140
(k 2 3 0x20a4e921)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000400100000210004040000000000000000000000001, 0x20400102854c802000c5049100000000000000000000000000) :=
(br 98
(k 4 6 0x14b10f3a45191110b302d4919)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000400100000210004040000000000000000000000001, 0x20400102054c802000c5049100000000000000000000000000) :=
(br 167
closed1_57
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000400100000210004040000000000000000000000001, 0x20400102054c802000c5049000000000000000000000000000) :=
(br 104
(k 4 6 0x24e3dc8594f0a395a8f91d)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000420000000210004040000000000000000000000001, 0x20400102054d802000c5049000061000000000000000000000) :=
(br 86
(k 5 13 0x24232468821e969273ec8b8991a24ec8591f2023dd65)
(k 5 9 0x9693323a4447b81d2298d11f6968708d149d6513331427d3b))

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000420000000210004040000000000000000000000001, 0x20400102054d802000c5049000021000000000000000000000) :=
(br 90
(k 5 11 0x56ca391f29e5dcb18e14b4314858f74ec59456ca391f1a23852d49c13e26c858f71262252d1ce3ed09)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000420000000210004040000000000000000000000001, 0x20400102054d802000c5049000020000000000000000000000) :=
(br 84
(k 5 10 0x969131d245c8088e9592e2424708e9232484b51213023dcc5)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000420000000210004040000000000000000000000001, 0x20400102054d802000c5049000000000000000000000000000) :=
(br 89
(k 3 5 0x1872c63247b909)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000480000000210004040000000000000000000000001, 0x20400102874f802001e5049020000000000000000000000000) :=
(br 164
(k 4 8 0x232444749812765c47090f)
(k 5 10 0x4848789095b4b49d9652e2093314519752ca748b6919296888465112b65c4749ae1a24847b))

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000000480000000210004040000000000000000000000001, 0x20400102874f802000e5049020000000000000000000000000) :=
(br 128
(k 2 2 0x47cc3)
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000000480000000210004040000000000000000000000001, 0x20400102874d802000e5049020000000000000000000000000) :=
(br 153
(k 0 0 0x0)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000000480000000210004040000000000000000000000001, 0x20400102074d802000e5049020000000000000000000000000) :=
(br 167
(k 4 9 0x10611f20c4d8e91171368795f26636c8f)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000000480000000210004040000000000000000000000001, 0x20400102074d802000e5049000000000000000000000000000) :=
(br 101
(k 4 7 0x1323a4b287520229e99913)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000000480000000210004040000000000000000000000001, 0x20400102074d802000c5049000000000000000000000000000) :=
(br 125
(k 2 2 0x96927)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000400040000210004040000000000000000000000001, 0x204001021f6d802020c5049000000000000000000000000000) :=
(br 167
(k 5 10 0xe72be48480ab622258ccf15b19e4456b121202548c7a661d22d4e1)
(k 5 12 0x2d46b96752c8497947c9396322e1ae1c53316b075324464a906594b47d5f0e149d5b))

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x206001021f6dc02120c5049000000000000000000000000000) :=
(br 144
(k 4 5 0x15e1c25c493a9e30a5c4614b893a4257f)
(k 5 9 0x47c6048087b2ae2455f1b644c3842ac89afe34457d4f2b645ccb))

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x206001021f6dc02020c5049000000000000000000000000000) :=
(br 136
(k 2 3 0x40493907)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x204001021f6dc02020c5049000000000000000000000000000) :=
(br 189
(k 0 0 0x0)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x204001021f6d802020c5049000000000000000000000000000) :=
(br 150
closed1_74
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x204001021f4d802020c5049000000000000000000000000000) :=
(br 157
(k 4 10 0x3ec41c7d9335fd5b2da43c5b54f0931928c911)
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x204001021f4d802000c5049000000000000000000000000000) :=
(br 133
(k 4 8 0x1272324046589322296933)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x204001020f4d802000c5049000000000000000000000000000) :=
(br 164
(k 5 9 0x1011a24290f03457947cb511f45c7b88491120a45c62a6615b41c749051ee4653b)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x20400102074d802000c5049000000000000000000000000000) :=
(br 163
closed1_73
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000000000000400000000210004040000000000000000000000001, 0x20400102054d802000c5049000000000000000000000000000) :=
(br 161
closed1_67
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000000000080080000210004040000000000000000000000001, 0x20400102650c002004c5049000000000000000000000000000) :=
(br 186
(k 4 8 0x47c4d9132e24c44044788f8af16a2649999642523)
(k 5 9 0x12d2924c49091d1a518a292b392123a4c489a1e070a7a5391f2262645b))

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000000080080000210004040000000000000000000000001, 0x20400102650c002000c5049000000000000000000000000000) :=
(br 130
(k 4 8 0x2ce47c8e96924253c8995d)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000000080080000210004040000000000000000000000001, 0x20400102450c002000c5049000000000000000000000000000) :=
(br 165
(k 2 2 0x4c57f)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000008080000000210004040000000000000000000000001, 0x20400102450c802004c5049020000000002000000000000000) :=
(br 175
(k 4 6 0x27a1ae47d4311f5b42747ba3222250d49)
(k 5 9 0x14324647c424ba8f730e4ec91aba0a52b4888e9169202444908f761447cb4aea9e8898d72ca4754b))

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200000000000000008080000000210004040000000000000000000000001, 0x20400102450c802004c5049020000000000000000000000000) :=
(br 61
(k 3 6 0x909812624cc8c8a3)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200000000000000008080000000210004040000000000000000000000001, 0x20400102450c802004c5049000000000000000000000000000) :=
(br 101
(k 4 8 0x13d2c642c8b9212464cc4f513)
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200000000000002000080000000210004040000000000000000000000001, 0x202040118a650c802004c5049000000000000000000000000000) :=
(br 135
(k 5 10 0x1270c092747cb89311431966894f4b418a98a3a22259549)
(k 5 10 0x3425c4b196530233c1d2709712764846790922249c83))

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000002000080000000210004040000000000000000000000001, 0x202040018a650c802004c5049000000000000000000000000000) :=
(br 180
(k 5 8 0x5252d0832ea9e9210848cb222b2aba08ba5a445653a42e2968485874f413b61d655758515d212444c5)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000002000080000000210004040000000000000000000000001, 0x2040018a650c802004c5049000000000000000000000000000) :=
(br 205
(k 5 8 0x292604b18d720c47ca192743c28c604909964444b49e9d2b4913)
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000000002000080000000210004040000000000000000000000001, 0x2040010a650c802004c5049000000000000000000000000000) :=
(br 175
(k 5 9 0xae8aea7a5c490849c68a7ac2893ada1694b4b1927242a789da9223e49cb68659065c55b)
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000002000080000000210004040000000000000000000000001, 0x2040010a450c802004c5049000000000000000000000000000) :=
(br 165
(k 5 11 0x9ea02484b88c32c64449d9132661a12e2ba98123a48531)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x2000000000040000000a0000000210004040000000000000000000000001, 0x2040218a450c802004cd04b000040000000000000000000000) :=
(br 195
(k 5 11 0x1791925fcbd9712925b52d23a564484b89692b24753d)
(k 5 10 0x2ba8c833cfb24e52419e889711c24c93329e1c242c499a256d2d))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x2000000000040000000a0000000210004040000000000000000000000001, 0x2040218a450c802004c504b000040000000000000000000000) :=
(br 123
(k 0 0 0x0)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x2000000000000004000a0000000210004040000000000000000000000001, 0x2440618a550c806004e504b004040000000000000000000000) :=
(br 215
(k 3 6 0x9891324e53cb195b)
(k 5 12 0x14ebd9712c633cc08e1a9e3452d08894f2fe49c68a5a424899175a421253d2d47c4c533))

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x2000000000000004000a0000000210004040000000000000000000000001, 0x2440618a450c806004e504b004040000000000000000000000) :=
(br 164
(k 2 2 0x93969)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2440618a450c806004e504b004040000000000000000000000) :=
(br 178
closed1_98
(k 3 6 0x2645ecb498130e8791f))

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2440618a450c806004e504b000040000000000000000000000) :=
(br 98
(k 3 4 0x404a49090992224253d)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2440218a450c806004e504b000040000000000000000000000) :=
(br 182
(k 4 7 0x14eb2a5a22e938d1041a5a8f949)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2440218a450c802004e504b000040000000000000000000000) :=
(br 142
(k 4 12 0x678d1132bc94f26658d652b24849e909)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2440218a450c802004c504b000040000000000000000000000) :=
(br 125
(k 5 9 0x13310e4743f84ec43a1e5fc47853932b28c50a7176314cf)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2040218a450c802004c504b000040000000000000000000000) :=
(br 194
closed1_96
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2040210a450c802004c504b000040000000000000000000000) :=
(br 175
(k 5 12 0xb8a223a48c8854b48e91f2642946287b42427a528bb1c2688fb)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x2000000000000000000a0000000210004040000000000000000000000001, 0x2040210a450c802004c504b000000000000000000000000000) :=
(br 90
(k 5 15 0x58c56cb68d1152232384b6b125c4a4a5a4c424e2955d23a9086588f266c08f721209b4445b55b2c6af83d)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000000080000000210104040000000000000000000000001, 0x2040210a470c802004c504b000000000400000400000000000) :=
(br 214
(k 4 8 0x111132969652e2484988c5)
(k 5 13 0x1861c230d7f07da5a47c1c296a1e4446295f13160422e21488a5ab494b26644d65))

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x200000000000000000080000000210104040000000000000000000000001, 0x2040210a470c802004c504b000000000400000000000000000) :=
(br 46
(k 3 5 0x44565165214b6949)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x200000000000000000080000000210104040000000000000000000000001, 0x2040210a470c802004c504b000000000000000000000000000) :=
(br 70
(k 3 7 0x27a90865152564b6931)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x22040210ae70c802024c514b020000000000000000000000000) :=
(br 158
(k 4 10 0x5b4ac91723c2bcaf97f2324ed2d242314b1913)
(k 5 10 0xbd91d4c49b2be3142f658d312ba202a48c51766b813a8c8fb29c628cf202b3913))

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x22040210a670c802024c514b020000000000000000000000000) :=
(br 167
(k 3 7 0x4647d90119e2ec62965)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a670c802024c514b020000000000000000000000000) :=
(br 201
(k 2 3 0x44cb397b)
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a670c802024c514b000000000000000000000000000) :=
(br 101
(k 4 8 0x10145c998bb18a14e4646293e18a4c887)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a670c802004c514b000000000000000000000000000) :=
(br 133
(k 3 3 0x13b13132c4cca3)
closed1_113)

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a470c802004c514b000000000000000000000000000) :=
(br 165
(k 3 6 0x44c8c8b521631432d7f)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a470c802004c504b000000000000000000000000000) :=
(br 116
closed1_109
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a450c802004c504b000000000000000000000000000) :=
(br 161
closed1_106
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x200000000000000000080000000210004040000000000000000000000001, 0x2040210a450c802004c5049000000000000000000000000000) :=
(br 109
(k 5 10 0x28c8f99b0c520c7d9332be4242321ed2d26642489927264294b5)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000000000000020080000210004040000000000000000000000001, 0x2040090afd2d002204c5049000040000000000000000000000) :=
(br 98
(k 3 3 0x8e8aea1223e42cbf)
(k 5 14 0xbf8b69a245d3d23e404b49212e22fe36c4c93324e5dcaf89eab23448496917167410158d2d5e595))

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000000000000020080000210004040000000000000000000000001, 0x2040090afd2d002204c5049000000000000000000000000000) :=
(br 90
(k 4 9 0x70c52ada49cbd9772e29691d)
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x2040090afd2d002204c5049000000000000000000000000000) :=
(br 161
closed1_120
(k 5 8 0x2224cc34499ab264cb69230628e15e4ba9692e23a563))

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x2040090afd0d002204c5049000000000000000000000000000) :=
(br 157
(k 4 8 0xca9bb41c6897504496918a3853d1eea1921)
closed1_121)

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x2040010afd0d002204c5049000000000000000000000000000) :=
(br 179
(k 5 15 0x809332125648e82c6bfa224248e9692022bc708bf96d179344709012e2ca8c54f44b49091d4ec8f975)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x2040010a7d0d002204c5049000000000000000000000000000) :=
(br 167
(k 5 9 0x22249d1d15a324b8aea11d4f4da97513e47cc509e95924e27a4daea31501)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x204001027d0d002204c5049000000000000000000000000000) :=
(br 171
(k 4 8 0x60d7518a9e93b5a47395f)
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x204001027d0c002204c5049000000000000000000000000000) :=
(br 152
(k 4 8 0x56427a5752353cd2857484a7a4ed6723e15d43d43)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x204001026d0c002204c5049000000000000000000000000000) :=
(br 164
(k 5 10 0x47c9995d222404575a510921e6284b5672b255cae89f1924ed750c522257569)
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x204001026d0c002200c5049000000000000000000000000000) :=
(br 130
(k 3 5 0xae9312428f90b)
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x204001026d0c002000c5049000000000000000000000000000) :=
(br 137
(k 4 10 0x2ea314a19712f6b499b21e9e905)
closed1_128)

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x200000000000000000000080000210004040000000000000000000000001, 0x204001024d0c002000c5049000000000000000000000000000) :=
(br 165
(k 5 9 0x58c3a4809714b4b491d10123e47462a924141ee47ca7aba41531)
closed1_129)

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x200000000000000000020100000210004040000000000000000000000001, 0x204001024d0c802014c5049000040000000000000000000000) :=
(br 82
(k 5 12 0x15d09d917574908c5196b18f729627a57462b0e276474808f7216968e1)
(k 5 9 0x2964655d2224740a758d0f10b1ce4cc93a5a10227c498bf0bf1d58118a3dd65))

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x200000000000000000020100000210004040000000000000000000000001, 0x204001024d0c802014c5049000000000000000000000000000) :=
(br 90
(k 4 11 0x19e3149990b4447b8811c215a6d8cb0f720242ca5)
closed1_131)

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x200000000000000000020100000210004040000000000000000000000001, 0x204001024d0c802004c5049000000000000000000000000000) :=
(br 132
(k 1 1 0x117)
closed1_132)

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x200000000000000000000100000210004040000000000000000000000001, 0x2040010adf0c802004c5049000000000000000000000000000) :=
(br 165
(k 5 12 0x222b1aba47423a2b4708d15ac618cf2166251f0c521e738f7)
(k 5 12 0x1d26448c8fb22239c7b85e55d43d332c649c0bf56442aca2d4ae88d10f3141635753d4453b))

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200000000000000000000100000210004040000000000000000000000001, 0x2040010a5f0c802004c5049000000000000000000000000000) :=
(br 167
(k 5 9 0x1192e233c7d831519312404b292723c2761149313e3244f4739560855749091f234e90b29d25accb)
closed1_134)

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200000000000000000000100000210004040000000000000000000000001, 0x204001025f0c802004c5049000000000000000000000000000) :=
(br 171
(k 5 13 0x58c8ea7a5648baea604ae9012ca49c4f480963242748474b6aea58c848f727a594cb)
closed1_135)

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000000000000000100000210004040000000000000000000000001, 0x204001024f0c802004c5049000000000000000000000000000) :=
(br 164
(k 5 10 0x684ac93b19252c5a8938a711a33d1125a47448c6d9110c54048e92d0c5384cb)
closed1_136)

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000000000000000100000210004040000000000000000000000001, 0x204001024d0c802004c5049000000000000000000000000000) :=
(br 161
closed1_133
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x2040050a4f0d802004c5149024000000000000000000000000) :=
(br 136
(k 4 9 0x1272324ec4653d1012d48e8b594f614af96d)
(k 5 14 0x192808d11c20b59891566b5232b2809091722346889693d2157516323e4ccb5))

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x2040050a4f0d802004c5049024000000000000000000000000) :=
(br 116
(k 4 7 0x45cac92311a4ecc2824e80a5a4ecb5)
closed1_139)

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x204005024f0d802004c5049024000000000000000000000000) :=
(br 171
(k 3 4 0x8093d4cd11)
closed1_140)

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x204005024f0d802004c5049004000000000000000000000000) :=
(br 101
(k 4 6 0xc28b510e5e43844691d4f446533)
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x204005024d0d802004c5049004000000000000000000000000) :=
(br 161
(k 4 7 0x969112d209daba939332da4b4b5)
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x204005024d0d802004c5049000000000000000000000000000) :=
(br 98
(k 4 6 0x8e9112ea4044055d11d30257481)
closed1_143)

set_option maxHeartbeats 8000000 in
private theorem closed1_145 : ClosedState 0 238 (0x200000000000000000100000000210004040000000000000000000000001, 0x204001024d0d802004c5049000000000000000000000000000) :=
(br 178
(k 5 8 0x8e88bad29e93b2863a48084754315e47c999751014f527)
closed1_144)

set_option maxHeartbeats 8000000 in
private theorem closed1_146 : ClosedState 0 238 (0x200000000000000000820000000210004040000000000000000000000001, 0x204001025d2d802004c5049000000000000000000000000000) :=
(br 150
(k 5 9 0x27a484bb57c4c86d89f274538bf89f14e4649396333c58d1d)
(k 5 8 0x16aae9651912e223e475654f42ba3148b8b52ca84b0a2b247d87))

set_option maxHeartbeats 8000000 in
private theorem closed1_147 : ClosedState 0 238 (0x200000000000000000a00000000210004040000000000000000000000001, 0x2040210a5f2d802004c5049000000000000000000000000000) :=
(br 191
(k 3 6 0x2ea3153344489959)
(k 5 9 0x1111211962222428ba0e22248c908c53a53d09195f2ca8388f10132c8ea5a22257c7491d11d4b559))

set_option maxHeartbeats 8000000 in
private theorem closed1_148 : ClosedState 0 238 (0x200000000000000000804000000210004040000000000000000000000001, 0x2040210a7f2d802004c5049004000000000000000000000000) :=
(br 172
(k 4 7 0x15d41cad91d2664446f4ae98330e48d85)
(k 5 8 0x8b9012be48c9085d4b8a462ea42496abe48419652a3288857cba965214e9))

set_option maxHeartbeats 8000000 in
private theorem closed1_149 : ClosedState 0 238 (0x200000000000000000804000000210004040000000000000000000000001, 0x2040210a7f2d802004c5049000000000000000000000000000) :=
(br 98
(k 3 6 0x594b49712ba45c44559)
closed1_148)

set_option maxHeartbeats 8000000 in
private theorem closed1_150 : ClosedState 0 238 (0x200000000000000000800000000210004040000000000000000000000001, 0x2040210a7f2d802004c5049000000000000000000000000000) :=
(br 158
closed1_149
(k 4 6 0x5d4445212ca10157c48ce920e968da8ad2ca49d1d))

set_option maxHeartbeats 8000000 in
private theorem closed1_151 : ClosedState 0 238 (0x200000000000000000800000000210004040000000000000000000000001, 0x2040210a5f2d802004c5049000000000000000000000000000) :=
(br 165
closed1_147
closed1_150)

set_option maxHeartbeats 8000000 in
private theorem closed1_152 : ClosedState 0 238 (0x200000000000000000800000000210004040000000000000000000000001, 0x2040010a5f2d802004c5049000000000000000000000000000) :=
(br 181
(k 5 8 0x19e4442225c57524264c36c73893a2e2ca615595a448c9392158d3d)
closed1_151)

set_option maxHeartbeats 8000000 in
private theorem closed1_153 : ClosedState 0 238 (0x200000000000000000800000000210004040000000000000000000000001, 0x204001025f2d802004c5049000000000000000000000000000) :=
(br 171
(k 4 6 0x2ea6155d2125944749093323249d3d)
closed1_152)

set_option maxHeartbeats 8000000 in
private theorem closed1_154 : ClosedState 0 238 (0x200000000000000000800000000210004040000000000000000000000001, 0x204001025d2d802004c5049000000000000000000000000000) :=
(br 161
closed1_146
closed1_153)

set_option maxHeartbeats 8000000 in
private theorem closed1_155 : ClosedState 0 238 (0x200000000000000000800000000210004040000000000000000000000001, 0x204001025d0d802004c5049000000000000000000000000000) :=
(br 157
(k 5 11 0x2da9688e8ad083a22384748ad6153d2ca090ad255d8523aa1867d2115e424ba95931413a5e4b2a7a3155d)
closed1_154)

set_option maxHeartbeats 8000000 in
private theorem closed1_156 : ClosedState 0 238 (0x200000000000000008004000000210004040000000000000000000000001, 0x20400102dd0d802004c5049000000000000000000000000000) :=
(br 101
(k 3 7 0x1ee35d1d26644c90963)
(k 5 10 0xae9871ee2123dd1d2ea0c397b50c9d9ce44c7bac612636c5291140408fa164ed43202af98f17e3a4d7))

set_option maxHeartbeats 8000000 in
private theorem closed1_157 : ClosedState 0 238 (0x200000000000000008000000000210004040000000000000000000000001, 0x20400102dd0d802004c5049000000000000000000000000000) :=
(br 158
closed1_156
(k 4 7 0x1332761272ca58cb6a864ed59))

set_option maxHeartbeats 8000000 in
private theorem closed1_158 : ClosedState 0 238 (0x200000000000000000020008000210004040000000000000000000000001, 0x2040010add0d802004c5049000000000000000000000000000) :=
(br 150
(k 4 10 0x99244708db4f48e8cf2222d68091f)
(k 5 13 0x528db4f42324855d23a4248f96d11d5fd5906291f4248090f13a5e4b691123ab5977068a1247565))

set_option maxHeartbeats 8000000 in
private theorem closed1_159 : ClosedState 0 238 (0x200000000000000080020000000210004040000000000000000000000001, 0x2048011add2d882004c5049000000000000000000000000000) :=
(br 132
(k 4 8 0x26642c8f88896316a314aeada1ec27d1d)
(k 5 13 0x4d91f2964cc678bf1ae858438c94752d08589f1ce33d2d58c1c25b4688e72b69691f23ac38f7))

set_option maxHeartbeats 8000000 in
private theorem closed1_160 : ClosedState 0 238 (0x200000000000000000020000000210004040000000000000000000000001, 0x2048019add2d882004c5049000000000000000000000000000) :=
(br 181
(k 4 9 0x2c641c8e93d15d4cc73085a5a4cc8e9ae56c5a513)
(k 5 12 0x13d21e27a8b91d1b63dc085ac6879091b647cad8f720e96839d2d47565))

set_option maxHeartbeats 8000000 in
private theorem closed1_161 : ClosedState 0 238 (0x200000000000000000020000000210004040000000000000000000000001, 0x2048011add2d882004c5049000000000000000000000000000) :=
(br 175
closed1_159
closed1_160)

set_option maxHeartbeats 8000000 in
private theorem closed1_162 : ClosedState 0 238 (0x200000000000000000020000000210004040000000000000000000000001, 0x2040011add2d882004c5049000000000000000000000000000) :=
(br 187
(k 4 8 0x14a4fa0e59c13683a3a2fc858f7)
closed1_161)

set_option maxHeartbeats 8000000 in
private theorem closed1_163 : ClosedState 0 238 (0x200000000000000000020000000210004040000000000000000000000001, 0x2040011add0d882004c5049000000000000000000000000000) :=
(br 157
(k 5 13 0x5da1e5296523a1ce5f8c505289322296921212bf9174f44b490ab60689212948ba7a858f7)
closed1_162)

set_option maxHeartbeats 8000000 in
private theorem closed1_164 : ClosedState 0 238 (0x200000000000000000020000000210004040000000000000000000000001, 0x2040010add0d882004c5049000000000000000000000000000) :=
(br 172
(k 4 9 0x11d222274b288497f2024753d2425dcb193b)
closed1_163)

set_option maxHeartbeats 8000000 in
private theorem closed1_165 : ClosedState 0 238 (0x200000000000000000020000000210004040000000000000000000000001, 0x2040010add0d802004c5049000000000000000000000000000) :=
(br 147
closed1_158
closed1_164)

set_option maxHeartbeats 8000000 in
private theorem closed1_166 : ClosedState 0 238 (0x200000000000000000200000000210004040000000000000000000000001, 0x2040053adf0d802004c5049020000000000000000000000000) :=
(br 180
(k 3 6 0x838ad30a36c5295d)
(k 5 11 0x9d88f88091927644485ada5c52d22612143c8b9131112be4ecb391f1f6838e9090a1e35cc54f45d51d))

set_option maxHeartbeats 8000000 in
private theorem closed1_167 : ClosedState 0 238 (0x200000000000000000200000000210004040000000000000000000000001, 0x2040013adf0d802004c5049020000000000000000000000000) :=
(br 178
(k 3 7 0x11d4453d23e44cb493b)
closed1_166)

set_option maxHeartbeats 8000000 in
private theorem closed1_168 : ClosedState 0 238 (0x200000000000000000200000000210004040000000000000000000000001, 0x2040013adf0d802004c5049000000000000000000000000000) :=
(br 101
(k 5 14 0x1171ee8e91f23257cb69235d4ae9634f448c8b9712229688b85798a47d21)
closed1_167)

set_option maxHeartbeats 8000000 in
private theorem closed1_169 : ClosedState 0 238 (0x200000000000000000200000000210004040000000000000000000000001, 0x2040012adf0d802004c5049000000000000000000000000000) :=
(br 172
(k 3 6 0x20e33d7f47c9d933)
closed1_168)

set_option maxHeartbeats 8000000 in
private theorem closed1_170 : ClosedState 0 238 (0x200000000000000000200000000210004040000000000000000000000001, 0x2040010adf0d802004c5049000000000000000000000000000) :=
(br 173
(k 4 7 0x9191d2d24ccb2899ab22b225a565753125fce9)
closed1_169)

set_option maxHeartbeats 8000000 in
private theorem closed1_171 : ClosedState 0 238 (0x200000000000000010004000000210004040000000000000000000000001, 0x2040010aff0d802004c5049000000000000000000000000000) :=
(br 98
(k 1 1 0x111)
(k 5 15 0x16558ce291f3129696930a47470901080aca5c4e91331a245ccb12309b24645cafa5a614b2a2222238509))

set_option maxHeartbeats 8000000 in
private theorem closed1_172 : ClosedState 0 238 (0x200000000000000000004000000210004040000000000000000000000001, 0x2040013aff0d802004c5049000000000000000000000000000) :=
(br 177
(k 3 5 0xbc9210e931465971)
(k 5 9 0x295230fb4455f2663a44847490a20e444af841d2d24261c7da1e5ad3b0851c25c4c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_173 : ClosedState 0 238 (0x200000000000000000004000000210004040000000000000000000000001, 0x2040011aff0d802004c5049000000000000000000000000000) :=
(br 173
(k 4 8 0x121175624b296919e8386188d2ca74893)
closed1_172)

set_option maxHeartbeats 8000000 in
private theorem closed1_174 : ClosedState 0 238 (0x200000000000000000004000000210004040000000000000000000000001, 0x2040010aff0d802004c5049000000000000000000000000000) :=
(br 172
closed1_171
closed1_173)

set_option maxHeartbeats 8000000 in
private theorem closed1_175 : ClosedState 0 238 (0x200000000000000000000000000210004040000000000000000000000001, 0x2040010aff0d802004c5049000000000000000000000000000) :=
(br 158
closed1_174
(k 5 10 0xb3a321871a24cc7ba5a57416a594709214b4e956c85913))

set_option maxHeartbeats 8000000 in
private theorem closed1_176 : ClosedState 0 238 (0x200000000000000000000000000210004040000000000000000000000001, 0x2040010adf0d802004c5049000000000000000000000000000) :=
(br 165
closed1_170
closed1_175)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000210004040000000000000000000000001, 0x204001020408002000c5049000000000000000000000000000) :=
(br 160
(br 154
closed1_3
(br 130
(k 5 9 0x4e8cb12f2942b56b126564d084089314a2ec7b9ae14b4bcb595f2323ed47)
closed1_22))
(br 154
(br 166
closed1_30
(br 76
closed1_33
(br 130
(k 4 8 0x7b9331211c2574999134bc3096b)
closed1_52)))
(br 166
(br 158
closed1_54
(br 151
closed1_56
(br 152
closed1_63
closed1_83)))
(br 163
(br 151
closed1_86
(br 130
(k 3 4 0x11f13e4cd57)
(br 171
closed1_89
(br 181
closed1_94
closed1_118))))
(br 151
closed1_130
(br 130
(k 4 10 0x262424bba66484b18d722653c53c58c6b9654c557)
(br 152
closed1_138
(br 164
closed1_145
(br 167
closed1_155
(br 171
closed1_157
(br 161
closed1_165
closed1_176)))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000010041000210004000001000200000000000000001, 0x10e5449050044c20000000000000000000) :=
(br 87
(k 5 9 0x5348391b214309350e12240b44193b1ae4f46a92a16b53cac88922e35d25)
(k 5 7 0x6a89d12b2ec9e82152b0b31d2b18169765c8518b313e2f42e4598bb24cd71472562cc70892a163a545))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000010041000210004000001000200000000000000001, 0x10e5449050044c00000000000000000000) :=
(br 77
(k 4 12 0x21cb689f1ae564f71c642c4e86a90225449545)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000010041000210004000001000200000000000000001, 0x10e5449050044800000000000000000000) :=
(br 82
(k 5 11 0x859ae3dc8d8c69aa47cb90d720e47c738612f4658928d51ae64c4f9761aa2acaf)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000010041000210004000001000200000000000000001, 0x10e5449050040800000000000000000000) :=
(br 86
(k 4 9 0xb91aa274598bb1252f42f4bf2762da49517)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000010001000210004000005000200000000000000001, 0x800400030e5449050040800040000000000000000) :=
(br 158
(k 4 11 0x13512a0db22e35cd508a2745f8bd24a5c96d)
(k 5 8 0xcb08392736cc195b0bf45ce303d31a0bf4144a9120f621c388812751f))

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000010001000210004000005000200000000000000001, 0x400030e5449050040800040000000000000000) :=
(br 163
(k 5 9 0x9526a1053849393538c4e84f4710ca4d47084112a414bb)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000010001000210004000005000200000000000000001, 0x400030e5449050040800000000000000000000) :=
(br 66
(k 5 14 0xaa91f24a22482976274479b62f4274829c227c598cb)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000010001000210004000005000200000000000000001, 0x400010e5449050040800000000000000000000) :=
(br 133
(k 4 7 0xb935c2966baa62cc8d8e308d89d2e4bf)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000014001000210004000001000200000000000000001, 0x40800600010e5449050444800040000000000000000) :=
(br 52
(k 4 8 0x33c811562940ab4949a8a52ec294d741c2eccb)
(k 5 14 0x33c971260a6598890ba2bc5f82044785d0ca6a97611a2bc5f9065343885299619647c4b87f11e2bd25))

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000014001000210004000001000200000000000000001, 0x40800600010e5449050044800040000000000000000) :=
(br 94
(k 2 3 0xd535d75)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000014001000210004000001000200000000000000001, 0x40800600010e5449050044800000000000000000000) :=
(br 66
(k 5 9 0x19e2056333e55c658f718722e254238af0a26b836cbb0d632c83)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000014001000210004000001000200000000000000001, 0x800600010e5449050044800000000000000000000) :=
(br 170
(k 5 10 0x20c578e12c62eca526a1a414a6b9071ce2c65790a14a25cbd)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000014001000210004000001000200000000000000001, 0x600010e5449050044800000000000000000000) :=
(br 163
(k 5 8 0x28cd71a618d2aa23c3dc5290a6a9761ae11a419272bc38c6a86a9ae2ecbd)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000014001000210004000001000200000000000000001, 0x400010e5449050044800000000000000000000) :=
(br 149
(k 5 9 0x4e9aa5544a96d0e914632ca509399e47c850af17e33d3b15f1962c664c42ad247cbb)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000010001000210004000001400200000000000000001, 0x40408030e5449050044800000000000000000000) :=
(br 93
(k 5 10 0xe711b53c634af13e1aa3a49ca6a08d2bc309451ae1fc4e8d356c35c579050d64e547)
(k 5 12 0x13e126254d710a13e35d25156414184db15e39c9a8cb))

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000010001000210004000001400200000000000000001, 0x40400030e5449050044800000000000000000000) :=
(br 143
(k 4 7 0x1060a32e4d716632c35d370b91d2494bd)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000010001000210004000001400200000000000000001, 0x40400010e5449050044800000000000000000000) :=
(br 133
(k 4 8 0x11b1761ec4946d8d32464783d8ab214598a3)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000010001000210004000201040200000000000000001, 0x44400010e5449050866c00000000000000000000) :=
(br 146
(k 4 12 0x21cdb114be89f2e46b88d10220c6a89b)
(k 5 9 0xd71c26a86b9d242c79867a361021a4b589312aa688f8f32322e505))

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000010001000210004000001040200000000000000001, 0x44400010e5449050866c00000000000000000000) :=
(br 93
closed2_17
(k 5 10 0x8713e384cf1d22146b87490524c4686788f10a35c71))

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000010001000210004000001040200000000000000001, 0x44400010e5449050846c00000000000000000000) :=
(br 89
(k 3 4 0x4688124619e2ec93)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000010001000210004000001040200000000000000001, 0x40400010e5449050846c00000000000000000000) :=
(br 154
(k 4 6 0x1c4b92260e25d4599ae384384d5)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000010001000210004000001040200000000000000001, 0x40400010e5449050844c00000000000000000000) :=
(br 85
(k 3 4 0xd221c41873)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000010001000210004000001040200000000000000001, 0x40400010e5449050044c00000000000000000000) :=
(br 95
(k 4 8 0x1251023a4228ab08121c46905)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000010001000210004000001000240000000000000001, 0x40400010e5449050044c40000000000000000000) :=
(br 68
(k 5 9 0x1c22e4bb0a332c384d71c936a32d4d0d751435c6d87b156858514a69c22f4928af08f2accf)
(k 5 10 0x70947126aa94519e176858ada4a172494658b1a8a2bca58cf1c242d79))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x440400010e5449450044c44450000000000000000) :=
(br 170
(k 3 4 0x8d8f305e8ba92935)
(k 5 8 0x5c8caba80f57917a724c6a4a27653c708650e10ba05d5d49b038cbd5d4af225050718bd6354d))

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449450044c44450000000000000000) :=
(br 162
(k 5 9 0xe1073b3aa38bf24e0db23c5c8cb0b3196a78bf38c2b651cbd1c267853ce909b24e35d252563cd0b)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044c44450000000000000000) :=
(br 106
(k 5 10 0x1071ae5545c8cf29a4944b8a28b95e42f45c8f719e19461)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044c44440000000000000000) :=
(br 64
(k 5 10 0x19609a5d8890518bf0b90320b4d49ae26c34af26d465)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044c44040000000000000000) :=
(br 70
(k 4 7 0x3a43a52508a1b648c409961251aa4158d16619461)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044c40040000000000000000) :=
(br 74
(k 4 7 0x39cbb0709266786795632c5f8708cb17e17489)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044c40000000000000000000) :=
(br 66
closed2_23
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044c00000000000000000000) :=
(br 78
closed2_22
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000000010001000210004000001000200000000000000001, 0x40400010e5449050044800000000000000000000) :=
(br 82
closed2_16
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000000000041000210004000011000200000000000000001, 0x100000010e5449040040800000000000000000000) :=
(br 94
(k 2 2 0x578e1)
(k 5 12 0x9f1ee2bc4932c5d8791925287107199646c839010c91a6528438a54742fc649364a834ca50e21ed25))

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000000005000210004000011000200000000000000001, 0x100400010e5449040040840000000000000000000) :=
(br 82
(k 5 12 0x1964ac798890ba2bc598bb08126e11479077234698c9)
(k 5 11 0x11e3244f811a3d8bd4c44492b2bc2fc870698712162e8db18a224648811454ac9b))

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000000005000210004000011000200000000000000001, 0x100400010e5449040040800000000000000000000) :=
(br 78
(k 3 3 0x1e623c26c71)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000000001000210004020011000200000000000000001, 0x100440010e5449040040a00000000000040000000) :=
(br 141
(k 4 6 0x5792b17a26c1235b4af19e2fd17)
(k 5 8 0x19238441caf0db26c43c83845ca527c3f8cf51455c83923087a8a4f5174dc3dd7d))

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000000001000210004020011000200000000000000001, 0x100440010e5449040040a00000000000000000000) :=
(br 30
(k 3 4 0x13e224838f7)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000000000001000210004000011000200000000000000001, 0x100440010e5449060040a00800000000000000000) :=
(br 131
(k 5 11 0x26a2547987b15618a1ec578831e63847310e14f2bc708f347c4d8a5)
(k 5 8 0x11d2262f4628a515e1dc51447ca98ba1c427c5791f45cf3))

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000000001000210004000011000200000000000000001, 0x100440010e5449060040a00000000000000000000) :=
(br 71
(k 5 13 0xaf31a17a2ec1aa8a3cc7090513a25417e8088313e414798e609f36c8294a33c2953d)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000000001000210004000011000200000000000000001, 0x100440010e5449040040a00000000000000000000) :=
(br 101
closed2_37
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000000001000210004000011000200000000000000001, 0x100440010e5449040040800000000000000000000) :=
(br 81
(k 2 3 0x2f49d913)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000000001000210004000011000200000000000000001, 0x100400010e5449040040800000000000000000000) :=
(br 146
closed2_35
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000000001000210004000011000200000000000000001, 0x100000010e5449040040800000000000000000000) :=
(br 150
closed2_33
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000000001000610004000001040200000000000000001, 0x100000010e5449040050800000000000000000000) :=
(br 82
(k 3 4 0x8f494428c9)
(k 5 12 0x17645c5c85693521cac93108d3cc08726a4ac228a111aac8ad2e52518a11e39c878bf22e1949b))

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000000005000210004000001040200000000000000001, 0x100000014e5449050050800400000000000000000) :=
(br 82
(k 5 7 0xc21ec4f4e90d71663148f0b925a134890ca09f2ec85)
(k 5 11 0x6789f0691aa0bf33c289171e6409ae11f36d131560db13e5c8bf1022845690e10e45c9b))

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000000005000210004000001040200000000000000001, 0x100000014e5449040050800400000000000000000) :=
(br 100
(k 4 9 0x6b90a1843d89f0a21a4798ad)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000000001000210004000001440200000000000000001, 0x100440014e5449040050800440000000000000000) :=
(br 100
(k 1 1 0x7b)
(k 5 11 0x5d8f316b11e1848bab61a4808b314f2361ec59a160831ce1dcbb0249d25986918a9e87985982135535))

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000000001000210004000001440200000000000000001, 0x100440014e5449040050800400000000000000000) :=
(br 66
(k 3 5 0x4f8770d25d8c9)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000000001000210004000001440200000000000000001, 0x100040014e5449040050800400000000000000000) :=
(br 150
(k 4 7 0xb31ce0f72ec558b353c8b8c9)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x104440014e54490d0850c00440000000000000000) :=
(br 92
(k 3 5 0x308691144f8c5)
(k 5 11 0x599aa1ac228db15a25441c478ad1661263544fa2e6b827c598e635d131361ae3a4408f30f62b487))

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x104440014e54490d0850c00400000000000000000) :=
(br 66
(k 5 11 0x438d707b22e5ac79b1a5d8b30771ae2f83154d47c4784086910e2b49f)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100440014e54490d0850c00400000000000000000) :=
(br 154
(k 5 9 0x5d8c52262cc738398871c218a16627c628426a8ad2620ad0ca838712e54f)
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100440014e5449050850c00400000000000000000) :=
(br 103
(k 4 7 0x384951720570fe23d0736c438f3)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100440014e5449050050c00400000000000000000) :=
(br 95
(k 4 11 0x13eb589b22e4f45c86919e2ac8d88f)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100040014e5449050050c00400000000000000000) :=
(br 150
(k 4 8 0x3dc0f84316661c1764989f35c1a4169720bf21c9b)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100040014e5449040050c00400000000000000000) :=
(br 100
(k 4 9 0xf714546cb68ad2624b46b88996d45c2fd6b)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100040014e5449040050800400000000000000000) :=
(br 82
closed2_49
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100000014e5449040050800400000000000000000) :=
(br 146
closed2_46
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100000014e5449040050800000000000000000000) :=
(br 70
(k 5 13 0x17233c5d91f21e27c43c21cbb1ce33c2853520227d4f08789f34c67a2e172418c9087172928bf)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000000001000210004000001040200000000000000001, 0x100000010e5449040050800000000000000000000) :=
(br 130
closed2_44
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000000005000210004000001000300000000000000001, 0x100000010e5449040050840000000000000000000) :=
(br 82
(k 5 11 0x8b90702e8bb28a6d8bd1a632c9f05d9b63f85d8ee0ae1ac5e8610ba314af)
(k 5 8 0x14508283d194399020e24ecc08b09592e49397a1c636c3d91b1740824f8b905d2f49b))

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000000005000210004000001400200000000000000001, 0x140000010e5449040050840100000000000000000) :=
(br 64
(k 5 12 0x14f0e627c13b1563a4db1ae45c4d0f21ec2298a20a45ccb)
(k 5 9 0x6a97111a3085994b15e3a41cc3d86515e32c615e43c8c5))

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000000005000210004000001400200000000000000001, 0x100000010e5449040050840100000000000000000) :=
(br 158
(k 5 12 0xee25c659170b90ee25c598cb47c5788f0db1723dc5e8fe04145d3913b15e958c5)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000004005000210004000001000200000000000000001, 0x100600010e5449040454c40100000400000000000) :=
(br 85
(k 4 8 0x1722fe7b94508e4e4c4858cb915e41897)
(k 5 14 0x1351963545984298a4085c82e54f2263546294519626c811a621cbb06a8ca41821c9a8cb2ec8d))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000004005000210004000001000200000000000000001, 0x100400010e5449040454c40100000400000000000) :=
(br 149
(k 3 6 0x49c31242cbe94d63c81)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000004005000210004000001000200000000000000001, 0x100400010e5449040054c40100000400000000000) :=
(br 94
(k 2 2 0x5d945)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000004005000210004000001000200000000000000001, 0x100400010e5449040054c40100000000000000000) :=
(br 46
(k 4 11 0xbd1022cc838cb35c95afa5ac6d8c5)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000000004005000210004000001000200000000000000001, 0x100400010e5449040050c40100000000000000000) :=
(br 86
(k 3 5 0xbb17a5a49a8d5)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000000000005000210004004001000200000000000000001, 0x140400010e5449040454c40540004000000000000) :=
(br 92
(k 2 3 0x32ac683d)
(k 5 8 0x514cf22e4084107b1921e44f8d52bc2843c89da265141aaab88f35c7305d8c91ae256268452049b))

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x140400010e5449040454c40540004000000000000) :=
(br 98
closed2_69
(k 5 8 0x10e2046485d85d88f1aa4f8349312ea36c811342ec2ed311a61a4388cb10b31a5d4578e913579))

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x140400010e5449040454c40500004000000000000) :=
(br 66
(k 5 12 0x598ab0814c451410e5d8cb55c74af20f608f19e408794c423c678321c4208ab314348b9)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x140400010e5449040454c40100004000000000000) :=
(br 70
(k 5 9 0x4c4958691aa5786da26204324798830c947c21cbb216308b9)
closed2_71)

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x140400010e5449040454c40100000000000000000) :=
(br 50
(k 4 8 0x832045f8731663545583dc6590235461)
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x140400010e5449040054c40100000000000000000) :=
(br 94
(k 5 11 0x1ee26233c6495e49c1e9451360e2324850d32e4214d7)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x140400010e5449040050c40100000000000000000) :=
(br 86
(k 4 8 0x13e194428871662fc6a8bd)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x100400010e5449040050c40100000000000000000) :=
(br 158
closed2_68
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x100000010e5449040050c40100000000000000000) :=
(br 150
(k 4 9 0x1a4988989b627a2f4b906da622bc9b28a35cac8c9)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x100000010e5449040050840100000000000000000) :=
(br 82
closed2_63
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000000005000210004000001000200000000000000001, 0x100000010e5449040050840000000000000000000) :=
(br 68
closed2_61
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000000000001000210004030001000200000000000000001, 0x100040010e5449440054a40042000000000000000) :=
(br 155
(k 4 7 0x21e2bc4f98a0bd1b627cc553c968f7)
(k 5 8 0x33c4c5171b638c6b96b0451454044a8c5145294798e609b14245cb58ba23481))

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200000000000000000000001000210004010001000200000000000000001, 0x100040010e5449440054a40042000000000000000) :=
(br 101
closed2_80
(k 4 7 0x8c94a23647cb5a0220482853))

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200000000000000000000001000210004010001000200000000000000001, 0x100040010e5449440054a40040000000000000000) :=
(br 61
(k 4 8 0x47c8986d93712ea78e71c60c54dc678811c6658f3)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200000000000000000000001000210004010001000200000000000000001, 0x100040010e5449040054a40040000000000000000) :=
(br 106
(k 3 5 0x5282e95915e294c5)
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200000000000000000000001000210004010001000200000000000000001, 0x100040010e5449040054a40000000000000000000) :=
(br 66
(k 5 10 0x578831365151b0af13635c3c99628a5086914a15e052a79170d619e2bc064d527219e8d8ba1e4c5)
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200000000000000000000001000210004010001000200000000000000001, 0x100040010e5449040054840000000000000000000) :=
(br 81
(k 1 1 0xe7)
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200000000000000000000001000210004010001000200000000000000001, 0x100040010e5449040050840000000000000000000) :=
(br 86
(k 3 3 0xf226242935)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200000000000000000000001000210004000001400240000000000000001, 0x100040010e5449050050840010000000000000000) :=
(br 101
(k 3 6 0x7b91b1665145d8d5)
(k 5 10 0x5d8a785b0f26b86d8a3236858439262cc134d50d51ae23c839793842e4478a394f35c89))

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200000000000000000000001000210004000001400240000000000000001, 0x100040010e5449050050840000000000000000000) :=
(br 64
(k 3 4 0xb902ecb942c4d)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200000000000000000000041000210004000001400200000000000000001, 0x100040010e5449050050840040000000000000000) :=
(br 101
(k 4 6 0xe128a4041ee8b8db46c8f937)
(k 5 12 0x2f45d91b1720773dc578b311e35cd50f71ae3cc808bd23e1aa3dc9f11e2ac4746b95e838a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200000000000000000000001000210004400001400200000000000000001, 0x100440030e5449050050842050000000000000000) :=
(br 158
(k 4 9 0x1ae5c845cd710e2bc1a8e92ec598c5)
(k 5 8 0x1ee29e1e9a527213526e4e4f717951d550c502a3a4268b92f21a545))

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200000000000000000000001000210004400001400200000000000000001, 0x100440030e5449050050842040000000000000000) :=
(br 64
(k 5 9 0x18a3dc3293d09d8d73147ba9e45c4386286128a32c8b8a31664785988f07a1947f)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200000000000000000000001000210004400001400200000000000000001, 0x100440030e5449050050840040000000000000000) :=
(br 73
(k 3 6 0x2cc3dc698af1663154f)
closed2_91)

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200000000000000000000001000210004400001400200000000000000001, 0x100440010e5449050050840040000000000000000) :=
(br 133
(k 4 6 0x53c9b25634c5986b8ab1b62cc8f)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200000000000000000001001000210004000001400200000000000000001, 0x400000100440010e5449470050a40040000000000000000) :=
(br 71
(k 3 6 0x34c46c74901314578b3)
(k 5 9 0xbd1e62bc35c6d8af41c35cbb06d87e414598f31a62f4ab03b9ee21c45c9b1662bd1b))

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200000000000000000001001000210004000001400200000000000000001, 0x400000100440010e5449470050840040000000000000000) :=
(br 81
(k 2 2 0xa18bd)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200000000000000000001001000210004000001400200000000000000001, 0x400000100440010e5449450050840040000000000000000) :=
(br 101
(k 4 9 0xc52363dc5d91f45c18480ad628a4f8af)
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200000000000000000001001000210004000001400200000000000000001, 0x100440010e5449450050840040000000000000000) :=
(br 186
(k 4 7 0x2f46586295623e518d31ae1ae2bc8f)
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200000000000000000800001000210004000001400200000000000000001, 0x118442810e5449450050840040010000000000000) :=
(br 101
(k 2 3 0x2f24f8db)
(k 5 11 0x1ad0ba1ec5e8d70e723e3dc8091e4d428a248c492302a2f47b0698d73148f8e11ee2bc738ab23d07))

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200000000000000000800001000210004000001400200000000000000001, 0x110442810e5449450050840040010000000000000) :=
(br 155
(k 2 2 0xa2935)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200000000000000000800001000210004000001400200000000000000001, 0x110440810e5449450050840040010000000000000) :=
(br 141
(k 2 3 0x176aa945)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x8110442810e5449470050840040010000000000000) :=
(br 131
(k 4 8 0x7b97625ca98af05d9d2558d30db15e2e48f)
(k 5 8 0x36c7395323e4ec9a85d8d3166798698db15328a2ccf30f728d43))

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x8110440810e5449470050840040010000000000000) :=
(br 141
(k 4 8 0x62a262e4ad8b32565144d507)
closed2_101)

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x8110440810e5449450050840040010000000000000) :=
(br 101
(k 2 2 0x878e9)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x110440810e5449450050840040010000000000000) :=
(br 167
closed2_100
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x110440010e5449450050840040010000000000000) :=
(br 139
(k 5 10 0xf3027ccb16639cc5216a2848ccb1ce8d8ab19507b97a2e41e8cb4f4e9)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x110440010e5449450050840040000000000000000) :=
(br 52
(k 4 7 0x1072e48f16646c658658d71a654c5d)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x100440010e5449450050840040000000000000000) :=
(br 156
closed2_97
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x100440010e5449050050840040000000000000000) :=
(br 106
closed2_93
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x100040010e5449050050840040000000000000000) :=
(br 150
closed2_89
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200000000000000000000001000210004000001400200000000000000001, 0x100040010e5449050050840000000000000000000) :=
(br 66
closed2_88
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200000000000000000000041000210004000001000300000000000000001, 0x100040010e5449050052c40010000000000000000) :=
(br 73
(k 4 6 0x15e2e41ce428a312a34ce3)
(k 5 9 0x709170bf43c6b85ca6a0b915e149950f61c212c8e8a327c2e4514708b951cac99e42895))

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200000000000000000000041000210004000001000300000000000000001, 0x100040010e5449050050c40010000000000000000) :=
(br 85
(k 3 5 0x8526a5e48b895)
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200000000000000000000041000210004000001000300000000000000001, 0x100040010e5449050050c40000000000000000000) :=
(br 64
(k 1 1 0x145)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200000000000000000004041000210004000001000200000000000000001, 0x100040010e5449050050c44100000000000000000) :=
(br 87
(k 4 8 0x658709792326542ed1720e624d5)
(k 5 14 0x4d9832be48c9d8870d25b4d686a8e91762b4e10d711f3a487a2e1ceb58a3a0e087907354c2b5a2b4b9))

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200000000000000000004041000210004000001000200000000000000001, 0x100040010e5449050050c40100000000000000000) :=
(br 74
(k 3 7 0x2da578a315a4c46589b)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200000000000000000800041000210004000001000200000000000000001, 0x340040810e5449470050c40100000000000000000) :=
(br 131
(k 4 6 0x15e1cc1a43098d2e46b85d8f71c636c9b)
(k 5 11 0x2f41ae808af2f22ac5c8f70bf1ae8f9373a4554b693116d2aabc8aab425151b))

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200000000000000000800041000210004000001000200000000000000001, 0x140040810e5449470050c40100000000000000000) :=
(br 161
(k 3 6 0xa993128a38c708b9)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200000000000000000800041000210004000001000200000000000000001, 0x140040810e5449450050c40100000000000000000) :=
(br 101
(k 3 6 0x41c7b9363846b937)
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200000000000000000800041000210004000001000200000000000000001, 0x140040810e5449050050c40100000000000000000) :=
(br 106
(k 5 10 0x18923251c6790a1c42846905c93b1ae5d94519e1722bc932b2bc82e4bb1061726b94d28a43c61)
closed2_118)

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200000000000000000000041000210004000001000200000000000000001, 0x8140040811e5449050050c40100000000000000000) :=
(br 48
(k 4 7 0x4986a92a1345e95e2e435465)
(k 5 11 0x9f1262e41729599e4287108a2563a4ab0d234c3a42867550723e4c4354692e579))

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200000000000000000000041000210004000001000200000000000000001, 0x8140040810e5449050050c40100000000000000000) :=
(br 128
(k 3 4 0x10a2f4c58e3)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200000000000000000000041000210004000001000200000000000000001, 0x140040810e5449050050c40100000000000000000) :=
(br 167
closed2_119
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200000000000000000000041000210004000001000200000000000000001, 0x140040010e5449050050c40100000000000000000) :=
(br 139
(k 5 10 0x718d719e428690e211443c384d50d5254558931021aa1344a9231262048fb1a19461)
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200000000000000000000041000210004000001000200000000000000001, 0x100040010e5449050050c40100000000000000000) :=
(br 158
closed2_115
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200000000000000000000041000210004000001000200000000000000001, 0x100040010e5449050050c40000000000000000000) :=
(br 68
closed2_113
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200000000000000000000001000610004000001000200000000000000001, 0x100440010e7449050054e40000000000000000000) :=
(br 68
(k 4 8 0x5d89b0e223c8b93923a0e626ccb)
(k 5 10 0x43c509aa4741ee5d9961760f44a91e1aa5d46589f08117a4d81e43884a23c6588a1944a85e91b0f4c5))

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200000000000000000000001000610004000001000200000000000000001, 0x100440010e7449050054c40000000000000000000) :=
(br 81
(k 3 4 0x5fa5643cb9)
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x200000000000000000000001000610004000001000200000000000000001, 0x100440010e5449050054c40000000000000000000) :=
(br 121
(k 4 9 0x11f11a3544788515e2cc6591d)
closed2_127)

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200000000000000000000001000610004000001000200000000000000001, 0x100440010e5449050050c40000000000000000000) :=
(br 86
(k 4 8 0x9f17e2e42e48123a24c5e939)
closed2_128)

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200000000000000000000001400210004000001000240000000000000001, 0x100440014e5449050050cc0000000000000000000) :=
(br 103
(k 4 6 0xe124e838b319609624d17)
(k 5 9 0x1b639d3d11222e1dcc507761cb185d8c51ce3cc808ab05e9ce35c79a5632caf))

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200000000000000000000001400210004000001000240000000000000001, 0x100440014e5449050050c40000000000000000000) :=
(br 79
(k 5 11 0x5d8cb1346b86295b202256234cb19e1ccba8f35145597d)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200000000000000000000001400210004000001000200000000000000001, 0x1400040100440014e5449050050c44040000000000000000) :=
(br 98
(k 5 10 0xdc9313e15e1747b41c2bccb1020ab13e838cb0cb08127a5c54553c730db17a4d8a3)
(k 5 10 0x1e94f1962e48d8ad0658d733c808678871747984f89708e4042ec679ae1ac598f319545))

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200000000000000000000001400210004000001000200000000000000001, 0x400040100440014e5449050050c44040000000000000000) :=
(br 188
(k 5 10 0xc515e3cc659890ba20e3cc658e63844f46591b04f4838ca40462ae6a2891a6aa78ad)
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x200000000000000000000001400210004000001000200000000000000001, 0x400000100440014e5449050050c44040000000000000000) :=
(br 170
(k 4 7 0x10f15e2e94d17a1615141e8b9146628ad)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x200000000000000000000001400210004000001000200000000000000001, 0x100440014e5449050050c44040000000000000000) :=
(br 186
(k 4 7 0x708cf1722fa32c8085d2723cd45)
closed2_134)

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x200000000000000000000001400210004000001000200000000000000001, 0x100440014e5449050050c40040000000000000000) :=
(br 74
(k 4 7 0x468708af24c34c5d8bf15a43870a460f628cab)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x200000000000000000000001400210004000001000200000000000000001, 0x100440014e5449050050c40000000000000000000) :=
(br 66
closed2_131
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x200000000000000000040001000210004000101000200000000000000001, 0x100446014e7449050050c40900000000000000000) :=
(br 66
(k 4 5 0x21e5acba8e90cf0bd41d4f)
(k 5 9 0xcf20e38c0e21ec9f1c2a387190b50c1a625c718cf0d26a8354c51421a446a6aa78628d708735517))

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x200000000000000000040001000210004000101000200000000000000001, 0x100446014e7449050050c40100000000000000000) :=
(br 71
(k 4 6 0x36d0717e0629b66aa9e1aa8b861)
closed2_138)

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x200000000000000000040001000210004000101000200000000000000001, 0x100446014e5449050050c40100000000000000000) :=
(br 121
(k 2 3 0x43c83917)
closed2_139)

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x200000000000000000040001000210004000101000200000000000000001, 0x100444014e5449050050c40100000000000000000) :=
(br 141
(k 4 8 0xbb19e4ac7988d17e216ca935)
closed2_140)

set_option maxHeartbeats 8000000 in
private theorem closed2_142 : ClosedState 0 238 (0x200000000000000000004001000210004000101000240000000000000001, 0x500444014e5449050050c40100000000000000000) :=
(br 103
(k 3 5 0xd51ae1cc9590f)
(k 5 11 0x41caf1462cc3b84682bcbb18a3dcd517a1762bce307b88321e6a8bd6b54f0e316624d170629764acab))

set_option maxHeartbeats 8000000 in
private theorem closed2_143 : ClosedState 0 238 (0x200000000000000000000001000210004000101000240000000000000001, 0x500444014e5449050050c40100000000000000000) :=
(br 158
closed2_142
(k 3 4 0x6d9372f210236cc5))

set_option maxHeartbeats 8000000 in
private theorem closed2_144 : ClosedState 0 238 (0x200000000000000000004001000210004000101000200000000000000001, 0x500444814e5449050050c40140000000000000000) :=
(br 167
(k 5 11 0xa998528e41c35c678615d49183d08111a1a45eb5a3143282b46535231535)
(k 5 7 0x2aa15e3dd1f19e15a2ecc68c541c28c628bd1a633d4718b2c25f52b))

set_option maxHeartbeats 8000000 in
private theorem closed2_145 : ClosedState 0 238 (0x200000000000000000004001000210004000101000200000000000000001, 0x500444014e5449050050c40140000000000000000) :=
(br 139
(k 4 7 0x8111a5f58d0ca3145b507)
closed2_144)

set_option maxHeartbeats 8000000 in
private theorem closed2_146 : ClosedState 0 238 (0x200000000000000000000001000210004000101000200000000000000001, 0x540444014e5449050050c40140000000000000000) :=
(br 154
(k 4 9 0x42c309732463142b4508568c520434a9e384469a5)
(k 5 7 0x2565ac8b9792861841d25e92b286117584d283d4dcc5))

set_option maxHeartbeats 8000000 in
private theorem closed2_147 : ClosedState 0 238 (0x200000000000000000000001000210004000101000200000000000000001, 0x500444014e5449050050c40140000000000000000) :=
(br 158
closed2_145
closed2_146)

set_option maxHeartbeats 8000000 in
private theorem closed2_148 : ClosedState 0 238 (0x200000000000000000000001000210004000101000200000000000000001, 0x500444014e5449050050c40100000000000000000) :=
(br 66
closed2_143
closed2_147)

set_option maxHeartbeats 8000000 in
private theorem closed2_149 : ClosedState 0 238 (0x200000000000000000000001000210004000101000200000000000000001, 0x100444014e5449050050c40100000000000000000) :=
(br 162
closed2_141
closed2_148)

set_option maxHeartbeats 8000000 in
private theorem closed2_150 : ClosedState 0 238 (0x200000000000000000000001000210004000101000200000000000000001, 0x100444014e5449050050c40000000000000000000) :=
(br 68
(k 4 6 0x41c1c46504a38419e4f43297a428ad)
closed2_149)

set_option maxHeartbeats 8000000 in
private theorem closed2_151 : ClosedState 0 238 (0x200000000000000004800001000210004000001000200000000000000001, 0x204001020000100444014e545905015cc40040000000000000000) :=
(br 107
(k 5 8 0x1071b6628931d22543424f474961514a69aa10235535)
(k 5 8 0x2f48d8cb09cb424f41cc308933144a88390f27a27c719aa4d513))

set_option maxHeartbeats 8000000 in
private theorem closed2_152 : ClosedState 0 238 (0x200000000000000004800001000210004000001000200000000000000001, 0x204001020000100444014e545905015cc40000000000000000000) :=
(br 66
(k 4 5 0x565130812626b8685452b24c445)
closed2_151)

set_option maxHeartbeats 8000000 in
private theorem closed2_153 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x204001020000100444014e545905015cc40000000000000000000) :=
(br 167
closed2_152
(k 5 12 0x5f45d2b23141a8478872149197a24c46838c40afe5a44693e0813025854527248cd5))

set_option maxHeartbeats 8000000 in
private theorem closed2_154 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x204001000000100444014e545905015cc40000000000000000000) :=
(br 181
(k 3 4 0x18a2f44989f)
closed2_153)

set_option maxHeartbeats 8000000 in
private theorem closed2_155 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x204001000000100444014e5459050154c40000000000000000000) :=
(br 87
(k 5 10 0x5d46b8ba114bd07127cc50184692ea3155f34a4f4d5044ab20e26a41098a42935)
closed2_154)

set_option maxHeartbeats 8000000 in
private theorem closed2_156 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x204001000000100444014e5449050154c40000000000000000000) :=
(br 112
(k 4 8 0x7b9d26a89aaa62f43a44a8e351444885)
closed2_155)

set_option maxHeartbeats 8000000 in
private theorem closed2_157 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x4001000000100444014e5449050154c40000000000000000000) :=
(br 209
(k 5 13 0x26e6d94510b1471b64e4bb1663149a9593548d88f8f71063846b99621e918e7)
closed2_156)

set_option maxHeartbeats 8000000 in
private theorem closed2_158 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x1000000100444014e5449050154c40000000000000000000) :=
(br 202
(k 5 10 0x839234f4c18f726a4c48790b0aca624dc314315531664090113d1ee9187191b24d17)
closed2_157)

set_option maxHeartbeats 8000000 in
private theorem closed2_159 : ClosedState 0 238 (0x200000000000000004000001000210004000001000200000000000000001, 0x100444014e5449050154c40000000000000000000) :=
(br 188
(k 5 13 0x5144192326a2fc6286592320e57c7498b2a64dca18bf18a4d54f)
closed2_158)

set_option maxHeartbeats 8000000 in
private theorem closed2_160 : ClosedState 0 238 (0x200000000000000000000001000210014000001000200000000000000001, 0x40100444014e5449070154c40100000000000000000) :=
(br 87
(k 4 8 0x14d052694ba9353544a885)
(k 5 12 0x2ec354b313d0e920ea291e0791cea28bc94526a11a148653548d90753c34c6794545c4acb194d22e42895))

set_option maxHeartbeats 8000000 in
private theorem closed2_161 : ClosedState 0 238 (0x200000000000000000000001000210014000001000200000000000000001, 0x40100444014e5449050154c40100000000000000000) :=
(br 101
(k 4 9 0x51c8385149899e38c83a9e12a8b86d91747c5e51b)
closed2_160)

set_option maxHeartbeats 8000000 in
private theorem closed2_162 : ClosedState 0 238 (0x200000000000000000000001000210014000001000200000000000000001, 0x40100444014e5449050154c40000000000000000000) :=
(br 68
(k 5 10 0x6588792b22e20c5ac8b8e32f4838ab5144a8a393b28635c658bd1071c653c6ba8a45c85)
closed2_161)

set_option maxHeartbeats 8000000 in
private theorem closed2_163 : ClosedState 0 238 (0x200000000000000000000001080210004000001020200000000000000001, 0x40100464014e5459050154c44000000000000000000) :=
(br 66
(k 5 9 0x5648f15e0964f8870afa4e6a84c4bd20227c6913d0ca408e9)
(k 5 8 0x1c62e85710e5e82f5472b22046505d1026282f4698858e349d451d2194d5))

set_option maxHeartbeats 8000000 in
private theorem closed2_164 : ClosedState 0 238 (0x200000000000000000000001080210004000001020200000000000000001, 0x40100444014e5459050154c44000000000000000000) :=
(br 145
(k 4 8 0x24e3cc408871aa4047b8af)
closed2_163)

set_option maxHeartbeats 8000000 in
private theorem closed2_165 : ClosedState 0 238 (0x200000000000000000000001080210004000001020200000000000000001, 0x40100444014e5459050154c40000000000000000000) :=
(br 74
(k 2 2 0x6a923)
closed2_164)

set_option maxHeartbeats 8000000 in
private theorem closed2_166 : ClosedState 0 238 (0x200000000000000000000001000210004000001020200000000000000001, 0x40100464814e5459050154c40000000000000000000) :=
(br 172
(k 3 6 0x38c9f10e39c85931)
(k 5 10 0x2daaf8bf1aa1ce2fc6d90e1aa3140fe1cc4298a2bc6aa9a4f85f91b42c5141ae839432364390b1ce4c4bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_167 : ClosedState 0 238 (0x200000000000000000000001000210004000001020200000000000000001, 0x40100444814e5459050154c40000000000000000000) :=
(br 145
(k 3 6 0x5145153119646c6a8af)
closed2_166)

set_option maxHeartbeats 8000000 in
private theorem closed2_168 : ClosedState 0 238 (0x200000000000000000000001000210004000001020200000000000000001, 0x40100444014e5459050154c40000000000000000000) :=
(br 139
closed2_165
closed2_167)

set_option maxHeartbeats 8000000 in
private theorem closed2_169 : ClosedState 0 238 (0x200000000000000000000001000210004000009000200000000000000001, 0x40144444014e5459050154c601c0000000000000000) :=
(br 157
(k 3 6 0x236404c50c5634798f7)
(k 5 10 0x950d213e2f4c69010d23557508b94f3153106586aaeaa7a5619d2726a96d26225527))

set_option maxHeartbeats 8000000 in
private theorem closed2_170 : ClosedState 0 238 (0x200000000000000000000001000210004000009000200000000000000001, 0x40144444014e5459050154c600c0000000000000000) :=
(br 68
(k 4 8 0x7b1963a44a91711e2e84d)
closed2_169)

set_option maxHeartbeats 8000000 in
private theorem closed2_171 : ClosedState 0 238 (0x200000000000000000000001000210004000009000200000000000000001, 0x40140444014e5459050154c600c0000000000000000) :=
(br 154
(k 4 8 0x2b20d53143d827c5d12a20d4f20223575)
closed2_170)

set_option maxHeartbeats 8000000 in
private theorem closed2_172 : ClosedState 0 238 (0x200000000000000000000001000210004000009000200000000000000001, 0x40100444014e5459050154c600c0000000000000000) :=
(br 158
(k 4 8 0x6784ac9a8d2838e909a2f45acd5)
closed2_171)

set_option maxHeartbeats 8000000 in
private theorem closed2_173 : ClosedState 0 238 (0x200000000000000000000001000210004000009000200000000000000001, 0x40100444014e5459050154c60080000000000000000) :=
(br 66
(k 5 11 0x12b0411964e45598a45c3d8809950c5464d29274c4348890cb0d23553d)
closed2_172)

set_option maxHeartbeats 8000000 in
private theorem closed2_174 : ClosedState 0 238 (0x200000000000000000000001000210004800001000200000000000000001, 0x40108444814e545905015cc60080000000000000000) :=
(br 106
(k 4 9 0x3195f2565347489f17a24d45)
(k 5 10 0x534478748cb0cb33c32c5f93e2f449a8a31e4d43150754c4a82966786308a2f449a8a1a485))

set_option maxHeartbeats 8000000 in
private theorem closed2_175 : ClosedState 0 238 (0x200000000000000000000001000210004800001000200000000000000001, 0x40100444814e545905015cc60080000000000000000) :=
(br 155
(k 2 2 0x658f7)
closed2_174)

set_option maxHeartbeats 8000000 in
private theorem closed2_176 : ClosedState 0 238 (0x200000000000000000000001000210004800001000200000000000000001, 0x40100444014e545905015cc60080000000000000000) :=
(br 139
(k 5 12 0x85a8a354bd0cb1762cc5f8d31d23cc7389f2045146a87989ea865e88151c41c9e8e90f31cc93)
closed2_175)

set_option maxHeartbeats 8000000 in
private theorem closed2_177 : ClosedState 0 238 (0x200000000000000000000001000210004000001000200000000000000001, 0x40100444014e545905015cc60080000000000000000) :=
(br 107
closed2_176
(k 4 9 0x43cdb1ee39c5e86d97e17e8f88f0bd11a2fc9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_178 : ClosedState 0 238 (0x200000000000000000000001000210004000001000200000000000000001, 0x40100444014e5459050154c60080000000000000000) :=
(br 87
closed2_173
closed2_177)

set_option maxHeartbeats 8000000 in
private theorem closed2_179 : ClosedState 0 238 (0x200000000000000000000001000210004000001000200000000000000001, 0x40100444014e5459050154c60000000000000000000) :=
(br 67
(k 5 10 0xaf020976748354719762850714546c2ec699ae13d3548d9012f45f8838af17a2fc41c748f335d17)
closed2_178)

set_option maxHeartbeats 8000000 in
private theorem closed2_180 : ClosedState 0 238 (0x200000000000000000000001000210004000001000200000000000000001, 0x40100444014e5459050154c40000000000000000000) :=
(br 77
closed2_168
closed2_179)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000001000210004000001000200000000000000001, 0x10e5449040040800000000000000000000) :=
(br 160
(br 100
(k 5 11 0x294229a929a3425148d0523541a86a87b11a2145286927456895)
(br 150
closed2_3
(br 86
closed2_7
(br 158
closed2_13
closed2_32))))
(br 88
closed2_43
(br 78
closed2_60
(br 146
closed2_79
(br 100
closed2_86
(br 82
closed2_110
(br 150
closed2_125
(br 130
closed2_129
(br 142
closed2_137
(br 92
closed2_150
(br 86
(k 5 11 0x26a13d202ba95512a6589e97e2f41344a9aa224112554bc9c240485)
(br 170
closed2_159
(br 112
closed2_162
closed2_180)))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000020010001000230004000001000000000000000000001, 0x40400010c5469040040000000000000000000000) :=
(br 87
(k 5 9 0x46c33c5d91b0da2e49da4a26e9a8b190711b20e9293311e3a49d)
(k 5 14 0x5c84789f45c7091f0499762b4b89352764e4898c933c33cd70bb34c20e4f8cf14a47c9a8c92744d533))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000020010001000230004000001000000000000000000001, 0x40000010c5469040040000000000000000000000) :=
(br 150
(k 4 9 0x24a5144d5632e23846b835ccf64c99943)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000020010001000230004000001000000000000000000001, 0x40000010c5449040040000000000000000000000) :=
(br 113
(k 4 8 0x13915920e514499352aa5c829e8d99e4ecaf)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000020010001000230004000001000000000000000000001, 0x10c5449040040000000000000000000000) :=
(br 158
(k 4 7 0xb1a0e45caa91312326aa7957)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000014001000230004000001000000000000000000001, 0x200000400010c5449040040000000000000000000000) :=
(br 94
(k 4 8 0x18e8f94a48c7182aca524cb68cf)
(k 5 11 0x528156838d2638e91c2176658b30385790e2348cb33c2b47092b19e19e32d435b4294d3))

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000010001800230004000001000000000000000000001, 0x200440400010c54490c0040002000000000000000000) :=
(br 78
(k 3 4 0x17124e638c9)
(k 5 12 0x2aa4ac568bb2bc718b9116256112ac97a32432c2ea45c1c98e324978b917638caf27c0ad31c6495e2e4db))

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x200440400010c54490c0040002000000000000000000) :=
(br 143
closed3_5
(k 5 8 0x928c913e46c5552f13520a4bc64a9e18e2ac568b18af36d791132564dc4bc838e927533))

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x200440400010c54490c0040000000000000000000000) :=
(br 73
(k 4 11 0x38c4b84d2663244e9351b65e4698d7)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x200440400010c5449040040000000000000000000000) :=
(br 103
(k 5 14 0x1124d42696d53cad20e324959250db2b24948993547c4d49c92b4cc9d8d7)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x200040400010c5449040040000000000000000000000) :=
(br 162
(k 2 3 0x13e20d79)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x200000400010c5449040040000000000000000000000) :=
(br 158
closed3_4
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x200000000010c5449040040000000000000000000000) :=
(br 150
(k 5 11 0x9e8e326aa793b18e35c9989e9251ae38ca193354ca286398d25658d59)
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000010001000230004000001000000000000000000001, 0x10c5449040040000000000000000000000) :=
(br 173
closed3_3
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000000041000230004000001040000000000000000001, 0x100000010c5449040040004000000000000000000) :=
(br 154
(k 4 8 0x35c8d95a41c50c838d70e219433c4556c41ca5)
(k 5 11 0x18ea288510f0838e91c222a7a4c4b6b2a6b446c639432765292f))

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000000041000230004000001400000000000000000001, 0x100000010c5449040040044000000000000000000) :=
(br 66
(k 4 6 0xb91162bcbb14523649901)
(k 5 9 0x28646c35c63aea22e494aa9372a68f88b93b246ad8a99074f454c41c6b94349533))

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000000041000230004000001000040000000000000001, 0x300000010c5449040040444000000000000000000) :=
(br 158
(k 3 5 0x13127635c65907)
(k 5 9 0x4955928a40435c8b8838ad196404cf17abd8e10e912f48c6591b31217aac891a0e49489))

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000000041000230004000001000040000000000000001, 0x100000010c5449040040444000000000000000000) :=
(br 161
(k 3 6 0x2768095b2664f45a553)
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000000441000230004000001000000000000000000001, 0x100000010c5449040040444040000000000000000) :=
(br 68
(k 3 4 0xb95d4c48e9)
(k 5 14 0x15a678bb1962ac8d93b2bc708b10ad276384a286a19432cd705d8ad3a4ba8a10e20810e4268ad194b9))

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x100000000000104020010c5449040040444040000000000000000) :=
(br 172
(k 4 8 0x928ba312268cb1126345e8b1)
(k 5 10 0x24c5148e95536c4948d8bd23a1b6a1aa60ad36c498bb23a40436c9b21e2bd2f))

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x104020010c5449040040444040000000000000000) :=
(br 208
(k 2 3 0x564ce86d)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x104000010c5449040040444040000000000000000) :=
(br 145
(k 1 1 0x155)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x100000010c5449040040444040000000000000000) :=
(br 154
closed3_17
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x100000010c5449040040444000000000000000000) :=
(br 66
closed3_16
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x100000010c5449040040044000000000000000000) :=
(br 82
closed3_14
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x100000010c5449040040004000000000000000000) :=
(br 78
closed3_13
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000000041000230004000001000000000000000000001, 0x100000010c5449040040000000000000000000000) :=
(br 74
(k 5 9 0x5d88f33c6b8a309b9621eccb1d22ac5d4b693d26235cad)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449070040140040010000000000000) :=
(br 103
(k 5 11 0x1621ae2bc569052d24988085e4809434d48295a35c4788da62c0959)
(k 5 14 0x698c5294518ad10e38c5888f0809a638c73a3618c4683d8e3146558e1))

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449050040140040010000000000000) :=
(br 101
(k 4 7 0x13d23e33c9792315e10633cab)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449040040140040010000000000000) :=
(br 100
(k 4 7 0x202136718ab0e3196294518e746c4c4ad)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449040040140040000000000000000) :=
(br 52
(k 5 10 0xba95a2024f4932b2678d70d741c35c6108d14a2accb0569355d4c9)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449040040040040000000000000000) :=
(br 80
(k 4 8 0x1cc479050f638c33c578c921c474518cb4f421cab)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449040040040000000000000000000) :=
(br 66
(k 5 10 0x1921ae26c8d8e324c24c648d238433c6295e0932b2324cf1ae438678c519221cab)
closed3_30)

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000000001000230004000001004000000000000000001, 0x100400010c5449040040000000000000000000000) :=
(br 78
(k 5 14 0x324838568c91c220e2b45788725e49a6a1429e86490f0e433c648c51c24289d92f23c5149e88f48c74905)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000000001000230004000001040040000000000000001, 0x100c20014c5459040040404000000000000000000) :=
(br 52
(k 4 7 0x2e45d8c94945d48b95a125204808b91145151b)
(k 5 7 0x988b90494af4c45c91a1ae0a85c8a10db262405451024f445))

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000000001000230004000001040040000000000000001, 0x100c20014c5449040040404000000000000000000) :=
(br 112
(k 2 2 0x8d8e9)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000000001000230004000001040040000000000000001, 0x100c20014c5449040040004000000000000000000) :=
(br 82
(k 3 5 0xc92025d45c8e9)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000000000001000230004000001040040000000000000001, 0x100420014c5449040040004000000000000000000) :=
(br 151
(k 3 5 0x67a8a384528c5)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000000000001000230004000001040040000000000000001, 0x100400014c5449040040004000000000000000000) :=
(br 145
(k 4 10 0x9e93115a46c978af1c22e4648c5)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000000001000230004000001040040000000000000001, 0x100400010c5449040040004000000000000000000) :=
(br 130
(k 2 2 0x5e51b)
closed3_37)

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000000000000401000230004000001040000000000000000001, 0x100c00014c5449040050004040000000000000000) :=
(br 86
(k 5 9 0x3593d15e21c5d8790e31c24048793d176a18438cf20e47c9ea4a19e48d1b)
(k 4 6 0xd2514528b90c915e38438c67a363d901))

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200000000000000000000401000230004000001040000000000000000001, 0x100400014c5449040050004040000000000000000) :=
(br 151
(k 4 9 0x176568998a724a47ca593e51487901)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x104c20014c5449040054004040000000000000000) :=
(br 157
(k 4 9 0x1acc518e21c708b9266748c9)
(k 5 11 0x314bb87107b0b923c3894a24c6484946b91318a9e93712526e47d310e14cc18a9e8e3202324b0a8646d53))

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x104c00014c5449040054004040000000000000000) :=
(br 145
(k 3 6 0x28a638c54f48091b)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x104400014c5449040054004040000000000000000) :=
(br 151
(k 4 6 0xc94043245c8a52629291f)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x104400014c5449040050004040000000000000000) :=
(br 86
(k 4 8 0x97ac257ca192727abe989)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x100400014c5449040050004040000000000000000) :=
(br 154
closed3_40
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x100400014c5449040040004040000000000000000) :=
(br 88
(k 2 3 0x4d49e8c9)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x100400010c5449040040004040000000000000000) :=
(br 130
(k 4 5 0x1252ea0c92b53508f5142e4a291b13556d43)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200000000000000000000001000230004000001040000000000000000001, 0x100400010c5449040040004000000000000000000) :=
(br 66
closed3_38
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200000000000000000004001000230004000001000040000000000000001, 0x100400010c5449040040444000000000000000000) :=
(br 145
(k 4 8 0xbd1962ec448c510724c2ac5d8e74742b47f)
(k 5 9 0x35ccf1b6314558bd0cb0ba4c474907276578790ab1c62ec578b30af31493))

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200000000000000000004001000230004000001000040000000000000001, 0x100400010c5449040040044000000000000000000) :=
(br 82
(k 4 8 0x14524654c2bcbb23e1fc9d893)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200000000000000000004001000230004000001000000000000000000001, 0x500440010c5449044040144040000000000000000) :=
(br 82
(k 5 8 0x202ba98e1962ecab0cb20e9b84b8ab17641c498d2065a0247d7526e5e8a3)
(k 5 14 0xc705a41c196a19610f241c6985f1c23a4651a12623844532a1261e4458708ad126234651a535))

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200000000000000000004001000230004000001000000000000000000001, 0x100440010c5449044040144040000000000000000) :=
(br 162
(k 5 11 0x11719e246838e71d254c21c7387919e3a4c708b2ac32c6796618e2462ac8b996348918918ca294bd)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200000000000000000004001000230004000001000000000000000000001, 0x100400010c5449044040144040000000000000000) :=
(br 146
(k 5 9 0x6788d22e4ecca92717a13644d4508b95315e5d8db2762c4a5)
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200000000000000000004001000230004000001000000000000000000001, 0x100400010c5449040040144040000000000000000) :=
(br 98
(k 4 7 0x10723eba9450e924c65923)
closed3_53)

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200000000000000000004001000230004000001000000000000000000001, 0x100400010c5449040040044040000000000000000) :=
(br 80
(k 5 9 0xbd2c2838cb24aa28694c71962bc31c368e31024c43524a9a82accb17a24c4d83c946494c5)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200000000000000000004001000230004000001000000000000000000001, 0x100400010c5449040040044000000000000000000) :=
(br 66
closed3_50
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x60148400810c5449040142044000000000000000000) :=
(br 151
(k 3 4 0xaf2369a925)
(k 5 12 0xcb2bcdb19e44c29e52caf9b633c53c929052bda7055caca6a194428c52e29c94b20a7191b))

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x60148400010c5449040142044000000000000000000) :=
(br 139
(k 0 0 0x0)
closed3_57)

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x60148400010c5449040140044000000000000000000) :=
(br 85
(k 5 10 0x3155916318755d3525e46c0ba9d232d8b0f638c97a6a46d4f)
closed3_58)

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x60148400010c5449040040044000000000000000000) :=
(br 92
(k 3 4 0x87a6a46c5654b)
closed3_59)

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x60140400010c5449040040044000000000000000000) :=
(br 155
(k 3 5 0x2e5592e24144bd35)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x40140400010c5449040040044000000000000000000) :=
(br 169
(k 5 12 0x11b15a36880aea5a4ac9134d42bd3311b52c43c64a6e16d4d4b48e32b241d63)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200000000000000000000001800230004000001000000000000000000001, 0x140400010c5449040040044000000000000000000) :=
(br 170
(k 5 9 0x1fc32c63913272448771172724d42e470a6e6d4e30af46c43c648718c773cba91b13758d53)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x60166428014c5469040050046000000000000000000) :=
(br 172
(k 5 7 0x50d5f224bc94f083a724c44954329e67833d3904b30632d4507b50cc5)
(k 4 7 0x1392fa678a189390f5146294b1014dd17))

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x60162428014c5469040050046000000000000000000) :=
(br 154
(k 5 9 0x698af15a28c92a4e50c9b82e47085da8634c57a0e53ccf)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x60142428014c5469040050046000000000000000000) :=
(br 157
(k 4 10 0x2f4528c921e35c1a4b699e40440467a8a2028e8a3)
closed3_65)

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x60142428014c5469040050044000000000000000000) :=
(br 73
(k 4 10 0x9c93b13b51414b27253ca298f41cab99e40535)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x40142428014c5469040050044000000000000000000) :=
(br 169
(k 5 10 0x878d326a28a29e9a93122e4ec45d2521e678678c917635c44c5d90a62846ccf11e2ec5290f1a635d01)
closed3_67)

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x40142408014c5469040050044000000000000000000) :=
(br 145
(k 5 11 0x19222c518cb18a24c708a71352624dc8093b1965784590108b15e5d89314e4f88f)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x142408014c5469040050044000000000000000000) :=
(br 170
(k 5 13 0x13720e2ec2bc5c91b1765cc8093145c4988388711e404b9aa66144e4aba461722f4ad)
closed3_69)

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x142408010c5469040050044000000000000000000) :=
(br 130
(k 4 9 0x678bb24e28c49c8f13e2b445c678c514a44937)
closed3_70)

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x142408010c5449040050044000000000000000000) :=
(br 113
(k 4 7 0x495592e28b869a762bc2bd53)
closed3_71)

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x140408010c5449040050044000000000000000000) :=
(br 153
(k 5 11 0x8ea466b90727624c628cf1c238c24e2f48393e0f667867aa624e9d8e910724caf)
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200000000000000020000001000230004000001000000000000000000001, 0x140408010c5449040040044000000000000000000) :=
(br 88
(k 5 10 0x41c919172da4e48288b90538c4d49190546c2ea8391747426a4e492a0e23c45d051c62ed53)
closed3_73)

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200000000000000000000201000230004000009000000000000000000001, 0x220160408010c5449040040044000000000000000000) :=
(br 154
(k 4 8 0x838584c753ca595514b24a564aa9052e4538e3)
(k 5 9 0x708658d757c32ccf1ce3a48388e88297241c92a5e0ab17a49d6118a41d23))

set_option maxHeartbeats 8000000 in
private theorem closed3_76 : ClosedState 0 238 (0x200000000000000000000201000230004000009000000000000000000001, 0x220140408010c5449040040044000000000000000000) :=
(br 157
(k 3 4 0x25e4949391d)
closed3_75)

set_option maxHeartbeats 8000000 in
private theorem closed3_77 : ClosedState 0 238 (0x200000000000000000000201000230004000009000000000000000000001, 0x200140408010c5449040040044000000000000000000) :=
(br 169
(k 5 9 0xad0ad2beaa92525e41441c569924745649d9310c720ea783a54f20e554aca6a475cf)
closed3_76)

set_option maxHeartbeats 8000000 in
private theorem closed3_78 : ClosedState 0 238 (0x200000000000000000000201000230004000001000000000000000000001, 0x200140408010c5449040040044000000000000000000) :=
(br 87
closed3_77
(k 5 14 0xc917a4947390527629c4049f19e24e4ec9a9c620a47851a3a2c43846793514a47553))

set_option maxHeartbeats 8000000 in
private theorem closed3_79 : ClosedState 0 238 (0x200000000000000000000001000230024000001000000000000000000001, 0x240142408010c5449040048044000000000000000000) :=
(br 77
(k 4 8 0x12523623652d2f29e41c5684191b15abc901)
(k 5 11 0x15a4ec4f91b0d3236a594f09f514348c90e113e2364197115abc901))

set_option maxHeartbeats 8000000 in
private theorem closed3_80 : ClosedState 0 238 (0x200000000000000000000001000230024000001000000000000000000001, 0x240142408010c5449040040044000000000000000000) :=
(br 87
(k 5 9 0x8515a2ec739270ad20a23d4f2360bb4d44288f15abc901)
closed3_79)

set_option maxHeartbeats 8000000 in
private theorem closed3_81 : ClosedState 0 238 (0x200000000000000000000001000230024000001000000000000000000001, 0x200142408010c5449040040044000000000000000000) :=
(br 170
(k 5 12 0x578e72246386118a324324db0af404314978e75e441c57a6a17634c6288319240553)
closed3_80)

set_option maxHeartbeats 8000000 in
private theorem closed3_82 : ClosedState 0 238 (0x200000000000000004000001000230004000001000000000000000000001, 0x200142408010c5469040040044040000000000000000) :=
(br 81
(k 2 2 0x4591b)
(k 5 12 0x13931c5d94a24c6484dc989d235d5323a1311ae5291d48c32c6d9371ce978d28730da9a81ac3f8932948f))

set_option maxHeartbeats 8000000 in
private theorem closed3_83 : ClosedState 0 238 (0x200000000000000004000001000230004000001000000000000000000001, 0x200142408010c5469040040044000000000000000000) :=
(br 66
(k 5 9 0x74a2e13e39c6b8c62be3a46d8a71ae4388e9131ae5e82946924647931)
closed3_82)

set_option maxHeartbeats 8000000 in
private theorem closed3_84 : ClosedState 0 238 (0x200000000000000000040001000230004000001000000000000000000001, 0x240142408010c5469040040044040000000000000000) :=
(br 107
(k 2 2 0x678c9)
(k 5 10 0x11624c6491b06d23643a2622e12e2ec4f9963a4314e72949384bce923a3249b08d8d331c5d8cf1262cc8f))

set_option maxHeartbeats 8000000 in
private theorem closed3_85 : ClosedState 0 238 (0x200000000000000000000001000230004000001000000000000000000001, 0x240142408010c5469040040044040000000000000000) :=
(br 162
closed3_84
(k 5 11 0x9783d1a50ba9893b15a03d1ae3245283283d33cc725e28c32c9786d11654cab0694dd35))

set_option maxHeartbeats 8000000 in
private theorem closed3_86 : ClosedState 0 238 (0x200000000000000000000001000230004000001000000000000000000001, 0x240142408010c5469040040044000000000000000000) :=
(br 66
(k 5 11 0x8d94333a634caa5e4ecc292b58429c528cb1b62c2479390a53a545)
closed3_85)

set_option maxHeartbeats 8000000 in
private theorem closed3_87 : ClosedState 0 238 (0x200000000000000000000001000230004000001000000000000000000001, 0x200142408010c5469040040044000000000000000000) :=
(br 170
closed3_83
closed3_86)

set_option maxHeartbeats 8000000 in
private theorem closed3_88 : ClosedState 0 238 (0x200000000000000000000001000230004000001000000000000000000001, 0x200142408010c5449040040044000000000000000000) :=
(br 113
closed3_81
closed3_87)

set_option maxHeartbeats 8000000 in
private theorem closed3_89 : ClosedState 0 238 (0x200000000000000000000001000230004000001000000000000000000001, 0x200140408010c5449040040044000000000000000000) :=
(br 153
closed3_78
closed3_88)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000000001000230004000001000000000000000000001, 0x10c5449040040000000000000000000000) :=
(br 160
closed3_12
(br 150
closed3_25
(br 74
closed3_32
(br 78
closed3_48
(br 158
closed3_56
(br 143
closed3_63
(br 173
closed3_74
closed3_89)))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1.result
