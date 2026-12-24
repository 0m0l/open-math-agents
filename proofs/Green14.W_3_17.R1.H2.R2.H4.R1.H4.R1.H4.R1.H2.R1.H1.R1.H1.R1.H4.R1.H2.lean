import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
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
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedS : ClosedP 4 [(129, true), (131, true), (162, false), (142, false), (126, false), (122, false), (118, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(brp 162
(vacF 162)
(brp 142
(vacF 142)
(brp 126
(vacF 126)
(brp 122
(vacF 122)
(brp 118
(up (br 174
(br 102
(br 170
(br 157
(br 176
(k 8 11 0x136275231232bc2545a8d09792044a88d5f5b138433c384ef2dc5f87098a3160912d436abb98b224b70c131436a68458c915dcb49c2d2b1e33c5795e2442249d43c33cc90b584491a4e8449825f84898a0b197e448c517a5a8ef062d771a558db135670b2e0bb91a5f84699704491a33db563cf096963cd6b1e1a48d1a518f2249d03491a11a4e97ed585b8e29b135a4e84e97ee786bd770c93bc5dcdf46c6acda9ad046b92be846b6235a38e65d9b695630b88d6b1a5f47459d234234718c96942fa3245791a5f8c53057b)
(br 116
(k 8 15 0xb699d34a654235b108d1b116a61afa10f1561225aada16a2ad8719b5f5a10bd8b7225710c1aae62cc795f1575ec38462c5aada1c25b5830ab1422d57119d5ec6b45ed9b5f4bcb9e08d65412a778598ab1862345b8bf5edcf0c7af6d284e8ab57db11bc6f8a715f2cc578c32340f66f8af384628b709d14e21e4a82b9427786f8578f615e7788715612243cb763c16a579b10953bd5b08d01bc8d6c4235715ec11ad891214e2845b96a16e5185198a5faee0ef16c16d8f2f64695319b5dc618de0489571bc2348937cb505a9bec38579060c32f42f4c957c57c578c79be5583d8ab16a0df2d4c31aa508468ab17a2cc5784e96e2ed0f08d08d1aabd85c4d51712f6d891211a628af95711a5a97e4d8384a109d09b17b2bc8d0af2845ec9532430e20caf10e2dc2bc6f0af1fcb50a111a2d426637af605989d2357b2da314a32fcf3)
(k 9 15 0xdf0af7842465ec7f2b617ecfb5617e2342dce12bec385b4bf123171362bd91a17e11a254af166342509de0f630c51846966284559c221e192234ef04a9125f96ee78255230b70aa448d898f5ec332469c2c683c8f30ef2da57c1e4b4af6385530e797b2748d8b4b0e6359b15b17e31ad083db561c25ecafb0e46d770b317e7c8cc8448e128c2249b19929c8d174236cb8255691e4684b883ca4615ebdb9e11a5dcb49c21560df1ecbb94207b684cc86b5995a48d174c567433c65cbf15e05b26c4199246855c8d26e508635b12ae5f9de1772fc890f111a2ae5fada0af26c6785acab91a5f8578a114e2cc0ca4693610e1bcc68cf936619de91822430d23274558c68bb91a508cf848d9955cd88ab92315448936af8344c686f0af6c48d1e60378d69e646b625f8378bb96e3cc0de2667991a5f8ea0b30b32bc8d1542ae1665791a23c5389192211e509de08d22467cc913a1e415e318704d6b265e5cf19b55c072468c90892f5b1194674d8a664daf62ee15e15e17e518b33cc1e4ab8de4682da664ab97e468ab26c1bc91314c10b8aee6345ec65459cbdb1a2c8bd8c79662bc2e26c46c5575ecbf0ab19e2bd975dc2ccc59e646827479122224199274164af2fc524b32356d05f85e4bf3cc2fd7731a4e85992a05faee18f2fcf323408f3048d6344a95e2e22f679861aee17b5258d284ef0ef16931e2249505dc79254362bd8a48696345b577274bf2dc5a4bd8b491a09505f92abdb822f6788f20791449d0f12d43625a4ab9332f6468793040fe37cab2462d4789221220f61cc918ca1e45a8558df0b33bc5f8c6abe2e8bd9712d24694218f37cb687f16d1872da332ab9862ae4397e26e16a5f96e362664b896d57c8926cd5)))
(br 153
(k 9 15 0x249125786242356f73da11a16ac785751ab58423426c5acaf0a35d50f0bd3242544e8b3b565d4ab6c4625690bfb126ac306bfaea1be5d5530b719f62419f51d8932e63dab654eb0d8b1e60cb5816ab98274792accb18303cb4ab597e5b8c198f1472dc9b17b32a31e51dcf3145ac28c7c97b156e791a5844d84496e57851c619363142bcb73042dc4daeac48508ba9861165a83c88b2ac2acb7385130638a98705832a6b797318f306bd97173c60c5acef1835edab674674d28c196f2d613aa9b425ec1e41e5ab11ab89d22e20aa2d233ab897d234ef1530a11224f98a0a991a2fa4e9de2fa62b8231663460c4f95326c2bcf316f30d7b305310c79832a64d84db1a09b234f30cead23a4654d69821821d21826ab1ed085f86356b2fe51caf625e1055b4228e0cb235231560ea5fb3a0cb316b389198f56d891a116a6a82a60aa619361869185b97e4486b59f3a27059d5c4d09892342ac913041e45f9230449e211a1e5233045cccd8c4b162ccab22c3062a62443c8f16859d0b78b39bb0910f246b1e1562fd53684342c1b826a8d098237660de116624523062d53784bf09b196788308b3b425584d8bf30589275cf1c9079ad6bf99f18359ca38a9854dbb63c09d2fc91b1ead85798f13aa3822c890f1274c79695fd8909d07884f8f26597e17e63cb303f93a244ab05f8f25fc1e58f26c1124d84396a13a5b8ab1664584e8b491a579aa17e3c20f2e48912d4e917f09b116a38378f2b12c78e88bfb12c68f3305ab0e2b561120b563da174415363cc1997684bfbc203cb424d98272471c2d5bb2a66ad895d56d)
(br 155
(br 205
(k 8 13 0x1770bb91a5d51304696ab18b182ed9d3625faee13e8985f98615630ceb0bf58c8d5ec3125a92317716362462575174725610c4ac66aac25d461971174175615dc225952622ea174c4ac632a39e5d4c3aee1425d5633557b03ad95057186b182aa6233e5d5775ecc126c13611e4a9862f60f6bb95616a4882bd8918b2ee66478aea5083c8c4856c7b5dcaf3323122c2bdac64685ed7136298811e9191a156bd8913042bcad8d58f624498846891304ca98b17544c9f31454c27c304ada46bb82ea3daee0c397527d7726c61cba986bd85d89b17527d8b3bc2facc873cb1b3262d751996242c6c4b825e4b086484e91a12a274ba956055a6262c792c65a85a95e0791d4896c4e1)
(br 218
(k 8 14 0x28e5dc2ed2319957c15664d7732a246c78baabed585c491a621137458f18f65417e67c6f98211a58417a558c32fcaf1691cb585875dc1d75f4b883d8a72245e8c512ace8d5b1ee8aeebaaf61713ac30e89af60ab1de65cafb563ac61d7b1d131e64c225b15d42ea6557b3057718f0d8b56bb8bdae298aa60af35661c1c2d8b9e2e2baaee2ee778628cb97538477aa636215e5a4d59755dcbc8bbafa19d2eee78629975d5711753620ded597963d7b0ceb326c426cc10c15dd5f62c2f6356d2aee54ccb8ba97d57c65c123584bf5ecaf8ccaead682fca4af6704cb96165563)
(k 9 17 0x62c392bbaf62a6cc8af9772a658c63c5dd875ece91a51de6a858d9758456c5dd8b05dc7b2bc5a8c49422cc1e4ba9567081ed7712367cc58d598d06fb562fd772c6468579632ea3f8b08598ba96ad8844b1270af615e2ac1892bd772c24684a82ac792c65a8af23c2cc9108983daee2ea7890215e468c11224f83d85d5892c6798bb9825098a2ee3123ad8b2c636d5f0b72ae3562aec58d69a55ec665bb3a41795dce931a2eec78749e6c98bb8c697d04eaf6cab566645dcaf97d58db118f31a1bb5ec3a6bdb0e17ad5aeece86b4c3af62fa65563585e91242be618ce97554c2ea448f3156c4831c5d85597ed58bf84e9562bce91bb305b12ea362b88d88ab176176d5b12c58ba83d8b76ac2746ecc118b5d437c5fb5655aa61c132add86258f0e0bae5fb3a15613a17e578c16edb10dd8234e96c4bf72465c72dbb35e17ed59c167c1aad88275b1674275611473a66ac578d58af795896b479418ae8b3a6243926acc532ed6aeabd82bc4db3a5f46c44dae219d6c5c12f218a12a5b82bc439de314a11b12343849b0778df27460922c4ab6bb862cc30c30c35dd7b17b1ec2fc5d96e2ee11ac58e118f64cab44c64c5f58b0d6b62362beaf62f6234ccb1e19d5ed7118b2e26345fd9954d311951955ec5ed7d0cf8bf8f62fc6ad5345c618cfa461d279b120fe2bc5f8d58e126c2c25f97505fb56c4af636235a6c4468d599f7058956d7717b17517526c48c5b976d58c49a562d5f58dcf)))
(br 158
(k 7 11 0x31231213660b2a57c2ea0f32bcb08b0aea918c3aa6c59c215362c5ec5edb12a6bd8d8b2a3796123456cab8508bd982ca86a97b182af936195694af9532b65b85a8d8aea70a26199342ab8abad61995bcc385a9be332c7aa698832eca9991976855317b18f161385a517b26c6655f48d63)
(br 163
(br 137
(k 7 11 0x5d49f10f30d992f258443c5ab622ee1465dd7516abf95b2d621ec196e142585951610895d4e16945dc5a446d772d422cb09cf1cf5dc579560cd9564d8b718f32c70b3e02d57556c57b9e87b12136af81fccb0cb27c70c4195f2dc27c274488a332c2ee3cad21027095619954c2745e8af56cb5a1e31e1d131ecc840af2ba84d9793542d2dd9af1220cfb7edd8c199b524891af6ad892d56d)
(br 187
(k 9 16 0x362cd9861de598b719b1be55848d891236c46c4ab32c764d897d1bb6241d7765b16757b0e9362156ce86c5952da0bdbb255861a46c4879b3a3862ada518934a48d61275ab0d8ab62ac5ec07b2d5c31c348c87ab631e658d59832d65ecab624362ad90f2d60c96c463d0f10f5c4c4af62d618f6c4c49715ecab3a43bc246659e6b082cc8d19616a3249b0cb16626c7890f2743c4558b49364a81bc8d1de624a1354af0951421716743cba25c5b519d3366d4ef05a8d55edb126c31e2ac33d0f5ecb719d2c22b666cbdb627085b8e4ae216ed88ef1b1385971ab1ab12a2d5b135ac484499d35a6256d17b2c26243a2dab620fe48c5584d96a65838477b62cdb4a362102788d88f21d9624a13157518916a196918ab0a306fb62156ce82bc6fb76c4af64686746ad89234bcada2fe27cb78af1c337c2ac2bd2332c9b1af3865ba3617109b09f19e418418d89d126d9b5ec26c23441af62f626c9f3bcc909d0d524427c5191a55859819455b6a4d82bc55af64196e0b32344898a0c309f11a65ada2de2bc2bd5b3bc13661856caf2ce77af61362bcc548cc1)
(k 8 14 0x5f5ab65c33ad5af630674c70860af63c45a90f09b2c2cdb1217f15b6747d5756641aaccb2a5e42bc224b512243c55b1237632cad8d590e0cb60cd595b30c71c5e4c4986cd8ad8c795b2d456d9b0ad96ac190f2bc03cae257b3a2e2ca99b186bd8d28e8b32e198f18f6ac5d46ed9966cd78579ab0895d5836241125a85a9867486197b17f3124685592255c75982f28de16a2243c8816b4ce8675993e4524675992242a6878ab16ac48665895a45d08919936a5a8c53a45a42d255922274166649121125244896a6a820c44a461565248d08d1223c83c8e491a744c93049b19d1822ea1823569197519f5ad7f66463cbd9835a454cad97b0cb3057905fc9b0e8912bab325e4d51ad0cb6ac32d830cb67c63c32dab306918c19ab65c67cc1b5ec4a3e19d1d2246c482bc5989b48cc123431ecc989274234b53cd6d)))
(k 9 16 0x1928d9991be2f63bd870eb1226649d06494e1925b85b88d12a384ab08d2da3bcbf1259d032936136cc8b70a717e2244fb2e1422da4698a09b48cef19316f09b33a648df5c4c68ce98d6c57b304332314ab06fae25a8244c51c2156b68ef6840792d4e10ab3147797b6c45ecbf3a41c332d5b15b38430eb5ada19555cb58c195b2d6c482fc4d861c469866c57b1c2abaee8985a9b158c2d44682fe4eb62bb889adaaf860cad95762415b2c6c4996bb8b18ce93133e65433d635ec8d1891975ac0b532d635dc1aab1af65b832d632f65dc2dc354b55ad6d02fc5aada0c12da5f9963ad832f60bf6b4665b158d5f47c2b6608ab99609d15ead97515b304ef05d1aa2b67793ae79ab09d5d42cc6498209d19b5d55726d7b02bde1624e11ab0cb0bdb065ccd597e4eabe1991364485a8f235aba8d58d593a33244b3a0dfad6b38e1b3637e6859f0469bf665bb09d60cba9ab6242ce23ecf8c4aae5dc5ecaf23455cbd93660ada1de6c4ab96b0c15ed310cfabe6345b57519b32abd8afb621ad19f3366ed6738ecc85389b2ced88e3abe0b5664665ab0a76c57f6241b4312c68c69b15ec8d3056348d49))))))
(br 106
(br 91
(k 9 14 0x694274d28fe0c747c6d53b09559c31d6d05dd492da9993f5cc31d8732426c59862c9face4a899ada1361fc794eca695316d0951363c8c14cc2553f2fc2144f49d91a08d164478f22441e4952ad6904fc9d97eb48a382feda9865fcb4adaa393654c58d3d27e179079112da83c8896049b2ce9dabe5a89e93b0b196a5f865848af259c56c9d91e13d26c5a97eb48468b49125982ccb6a662da1565fa7eb98b498915b6945257b13f5cc950ab58ca495323e658b30bf996a385f8b34f422c9504a97e9d8a4823cbb4ec9b57cf109d89d5e436d1f0da9632344a89993f13b22451c9f922d283289db3a604c913f5a56114727e13a2553b56c172b58d2ab62ac6d82e447a8ea985d58b2d62c95665c6d9634fc3a40f25597e2242bcb94ec08d65d3b2cd6d0f113b2cc3a4b5059a7e4ed690f116ab1a7a8785c84d8911942fc4d82664d83c97e0f25c8ca1de48b164f45906c465654c496933a4f4950639362f6b198b15630e43c3fa76598274f113d5a40f626c8919427a7892209b1943d91a0695595a4791e24a8af83287958c488daa765a91e09d1164487907b2766948d12217e2249e96a15613b1e4c9079234953a537)
(br 119
(k 9 15 0xa10b30b92bc2547902be45b6ab3942b4a760b3142b4a7e5cc5dc2753b15b67c438af15326d590c35ec27c32aac87930ca9b1636a2f2bd9772e29d8ac92a5089d89d83d959276ce83cd8b1ab15e9d857af6da942b485cda50c362c2bc5a57b2b6bb834acf98d5dcbd8daad29d91a9b82347916b13e09d09d1ac8930cbf08713e5c8b482bc7b2344f96626e1ecb595b0cba6e5e53b2850f0a496618b5a5370790b3a8e2cc2cd3d5a4a4ada05cb3a2cd4769429256d370c3292a39421722924e8186b38f256c6d5492841eca4851cc7bc24685b4790b3235692bc1695b4af166585a54ed2309b0f62745082ce91af65acada9255c26c4dc9d2362854d0274c32842ae6093e0f626caf048c9b2f6ce966a38a39490abb169bab209b20c2a69993f2fc26cb912304d91aa393f2cc21e5ec5e56951c2153327d6d0c309b2fc4dcb3254035a464d8b49062f2524a12bc2d257c9b1492845b44dcaf90e4e85092a5f82242294928422457d6d2744a9860ea1e64684696d1422549b8f63622548716d524b34ecc9)
(br 77
(k 9 17 0xb0aa651c9e8c78cbaa630c284912eace8508c7b3a2a6bab5ebb8bb8a12f236ab4b3e182674b4b2a1972dedd97562c5fcd7ac60b1b6a66cdf33e0ae478bf31e9da6e13b4f4194194e28f217e27c3698255c2f2509221b55dd694dd870c908d3c2a49a511aa4864a6e2928f8792c60c10f2a4963285b508f1492bd3b15b292584650bb3162cc292b1a3e4a89d98b3029e84dcb0a76b4a460c32c69b830ebbb3a1e648c655244a85e4508c34dd531370bf15ea4a762ae2fe918c7a6e0ab2fd3b4f4f10b1a6e091285790a126ea489b82744485d4dca167411219549163050aeece8914dcf1046a6e2927892a3160a144d9d5a44dc224b54f589044a6654c0b21e44497e9d8648214c917731e17731e2c9923ca7622e3329da7a0f32bd475a45bc266bb85f96360d490b554c1995dcab97e9d8478b5192a3878957047b4a5a4578b3192a385a464a8ea982fd8f15e9db3a29254c2bd3b7045dcc182d2c7a7aad82d58f58c63d330bfa66a9b162c656cab95347d235b436a16a9d85f9e247d7916907f4ec48c9118e1be2fe5a4c30c090e46c665934ecb505fa76ac85aaae156a9ada534254254652da1821e48d09514230488819479222224b519b0a117b304558bb16c368b5235b552458c5645dc9d95973c2e29d8d4aeed789db8a2f666d571595359d1a92ee4ecac8acb162a65fc36cd7942b1b6a1572cc6ad8b2c64aa6e3125d45ec4697e48c6a4665b51633eaba96a13b6d4ac8eaadab482fc59a264dcc59590bf4ec62c871b558cf14f55f)
(br 70
(k 9 18 0xc69b13522b24fcbb9471574ed9d0124952aec68abb3aa48b196918b276ce9714f412a27639eacb3a9bb4a26e1bc142d189b949635630b3a8e524634c58bb4dc634ab5645c53b0cb2b23a41d2ac93e17e29255942082284b32143569b93b5dc524aca3eda8ea8428a38a39562ec9e93f0bf4ec59bc28782cc8516a91821e4cc592fc2e45f93e0592fc7495e1764ec2ec9f2ccc913327e4ec2c97e5585f9962ec33a164ab2e45a85c85c8b2578c91472cd690b495e30c5a89f15604a224b33c41925f84795e2d25c847ccb1692e54715f3a443c1125aa8e5a465c78a66598af8cea8eac8478358e911e9d89d966ab857cdf0f308b27c57cab15f4ecbf08f15e71815f1e4bf62cbb02ac8757ccb05fa1e3c4b49669fb4ab68b1865aee62c9b85a8eaa1e15e2e42ac5f8b365d69034889754f15b42eeceb4ac489e89eaa64cc48c2cd6d524149304a10c11472bcb313a788918b0b1e61c5255f0678f32ccf11611e24ea7615951c2bd6d19d36a1e2b69955242fc655492c25b53b3241e29d8ce83cb0e304788955dd37059d475dcac93d16727a674b0a760f0b3aa3adab48ac8599695b42bc4e83c5712b25a56d1b133a5853712a9db4a27a57ca386d4bf524b982845989d95e9ea1e2c22daa385ccaf524c91476946953704a824859284af0a123cf158d7b)
(k 8 14 0x26e4ec4ecb91760c92ac51c9d93f2d432ccc9c51372b2e08e0ace5082e49f2546505089515632957524564898aba921969f8458ab1231565ecbf4ed9d0f119227c13e4a9762e427cb508b17216a6589f844c6f22cbf08708b18432d3f13f2463493b2cca1050b3251ca994d26e3329d9750cb4fcab6d42ac2d57518b2e29d8c5999564664baac631d3d07181e54727e5c8891962ec4fc649664f838c8b08b2d22be67d4748ca982ca664ec790c902cabe3c9694fcb904593f2e43582289f8ce1c63c88b1be41857c650b2479221d2324852ac5a4648b487490a5a84f82c972246478f257808228e524593c4af9960164ab3c53f02ca7e64864a920ab43c9195f4ecbf0788559232fc7909f8caa765f992578524d293b224b32756d)))))
(br 186
(br 90
(k 9 17 0x51c2a64aac62269e9770cf33616633d470718792ad530648c22e444821c89192c085588f13e3ca461121e5a513f5cc13ea38a9a7eaf8d08893c56d043c312308a98a29b95f3a49510a14e2545257704aa9251c4dd3d5ec2ee9bb4a10f29d6d04597e32d5f1e41d68798711f11e254f107492a9b95f224b70c798b5b45b463d8b43c30691866d7730ebd891b121427897d5245e4ad97b2be2bed28b966c66c791af2246bcc318357c215a55b45b4af8b097b2be524896d457c951b55f45b42da4798623e65a46a383c8648afb4e429b508525436a6255362d3715b2f663c1ec5b48f0a130d9b04f8c35ec62d894dc664c58429d25ec9b88798b6255313761c2f41e56d48c7882156d0b358c58ca11633a55f4f49b0a385e553316362bea6e4fc350748d48c359d471770c35fc3ad5731256cc58d4aa69b8d498b3029f82c89bb62605612542540c33127492a1565989193723c4d8c22046d4a15240e954d330b38479d2cd8918478857d5af34aa3823c75a1e9f83ea4fa8e26ca9abeb68598c594e3164a8b787f15e33ca119b31e65462d5318b625370c30c34dc26ec58a1625a518912330ca9b0e3425b55f4f4e11133160815e440a6e26e5cb622845b49bb322c65dc33d6d1e45846c4cca6e142d4afa0f20fecca1e35258cb6abe21ec086189f11e284f151c58459cb096d51cc0a660ab6243d8b68b6abe4fa7e30217914278a8e4fc9b95f54cc5)
(br 98
(k 8 11 0x51c6d4bc9594dc13e878bcb1261cb9a7e177312a3a460bbaf69babe33aac875b32312565790851ec619425dd613324a8a29b836d370ad942a385b89f4fd0f0950a3956428b91829185b4bf93348c9f88997719d6c4cc85cab25e5371e5a515b0ab07956c6a459cadaee9196151c0ac92a5dc7917f2e250b6a9bafa0bf2ee4f8458f304508f0d4c32844a85fd770816a428c5eca159c55d5b02047f2857907991e2f24fadaa382849f16d2c63ad534fcf1)
(k 9 16 0x51ce4ada4f50f2463041de4e8e10538b91c91649d182b685b4a72242462f2b6a8e112a49362daaf99208909b0e1274c96749ea6e34a34a0c1695371c2ce9b504e8a713664864a7e136a4ada24662d3d1e41a52741964f8a71464496e26e5349e936112c49e21822e4daafa2f611230c2eeb097b19b4f5c943c2ee62d613529186753727e4f5990c323e5f891891a7a0c344cb1874aee565371e4352879232be5ec70835291a8e0a72aec58e94dc790acaf6a4afa27a23cc32b22ae538af4dc524c492334218826e558c31e4a4a1e13716443c79292cc81ecab8da4cc28e525cf43cafb0213e38457d372463f8bb92315307b1a95ed7718b56537079a6eb9843d7759cef2842c29f854ca4a66246a382ecc596e9baf629213e51cb39490bb8f29b96ecb8da85ed370c356cab89b95b2f6a989ba9abb9de10f674332ce9b10bd9d22a63ad8b142daa6e36a675732ce3c2a49613844dcbb82dd7754d5f3242a69e86049f2ee54d5f09b95f28e4f8a49475dc2b24f977694a996e16751c30e5ba9216e26d37624f125447c99877a7a14727e16e385c943c5107957c2545b4bba465584f97e09f254bb8598e90951ec5109f4f5370bbb3a13e58d3d19d06bcbcb3654c9f956f081d62eebdbc214ea99992ad370af48ce10a38f0a9228e54d0f5dcef13d16354c2a6ceaeeaf82f2a393f43c27c2ac6649538413e5dcacb3a4d8799de9b8afa7ad294226e26ebb8bc973694524a3887844a6e5249b021cab38c518cf18e2dc9538416ea98b3887891ab6a38ad8adaa62a6c58bb4dd773bc074aee9b96751c51c9b9635246d4b0979050a6e654c5b3aa9af619d5dc5dd5357c21e21e59a8e55c59c3bd470ab14628e4d966918e88d4a8e9982dc91a8ea98518890b317e2249f4fd6d32485)))
(br 98
(br 155
(br 176
(k 6 11 0x17951da52fa0c4bc209258da51892e6b4b5a18258cb4b3eca84d9c911a5389f0bf2545c88d6944884296a5a460aee1720d24685b8b96942c62bdc92d4694bdad21632d4469223053b)
(br 218
(k 8 15 0x156748cab62362bc8911b10d5a9a29aac8ac9822eece9420c12b26c5771595fcb9b32f08214a68d896a4086c48517712a2ace929a3c85e4b52442143c9820da13e608b8afe2e25648529a50b4a02f9d2b883cc7497f362675710ceaee2ee60ab22fe5ccbbb32d291a0a15643484f8f633a13ea6aee057902ce9860758925ed9d234234c13c40c41dc4a88b1e4348d891a3926c4254ac8ac9423ca9a11a0e92355907991aab982be8665532b2285594ecc5b4e61d3b2b2d686658b2f6b88cbb2a64d8b1e4d5b3212ac389d95ebb8ac8c72ee488a98559531e64684692260b3a14214224891177305d90ef0c15ecafb8a32a0f3234a9982d88bb8ccaa633e715a718b13b3e4bb97b5c45ecbb98b1532eecbb2a2a6199356ceaee0796753b1954fdad1773265ccbfab24287c9532265642bd7732a1bb5dd8753569)
(k 9 14 0x1e2c4864cf13826b5790b18a99165c4579892d478b622ee316316c483daee15e9d95918278b3a32e15e4c5b113b0af5dcacb3a33a60889b12b48608bb99b1d2e09b1312be8be8beae654c5a42becea9a182be89fb122623c55362c66caf8cea8e1862dc5e4b52d2a9a260f116a5f5792f65c454d694edc513b2e23322157711317b4eccd8c5b120c151ccc8ccae26246655b5dd9d05a49f3045dc538f26643acc1704182469772e45dcf4ad2ce869c4fb3aecab20f104f9e2c5878aeec4959159704564c59771c16ad695342e6d68ccaee2462b2cd8ab93e5dcc105ccbfae24ec85336e29b10ab1865dc55d7f11a7494d4c416351caf90a122214cda763b26c474aee35a6c44ece933a10a50892362102788916242ac27d77304142e0855972acaf2d28534468c10cc9d26c4a683ac8d305a57042e240840977624bd8c105790213ea6895182e09e210a3129f96a2ee38431e51d333160f6a997765c1022349d95e25429d871872457b5a42e6a6878878a7e5344fde16242a6c4842b8acc84cc9f15636c23c770eb22c4298232e0f144cbbb121c218b3ccbbb2eb483cd695659d28595)))
(k 9 18 0x42a6236a214e2979304715990eb16e3065ac399560f317c9f0c4956585534fc1a4b08b69a51675ec136b6aeece97d0b697b2c2469829d83c93f53434eb68ccace2542f246d131895b4b1816e2ad6d3a53b2a65a94d027d6d2d42d4ab4fd5f0b4ada18f316b482044f83c986be8911636954d16955d311a5057b5646cc1ac207b186578778509964fab60af2c2d29b558c5842d22ac5195ebbace312182cc860ac233e0adb3ac7842b76578e28f215e714da995304ccad238a19f30467d770c160d9d1332d2b0b4a2d216920448ac25aadaa38bb9672b65b42d25784696918715608d214af1363cada30e508bb8afb0eb3b3a0b4ace55cb305a834afa578d5ad2c782d4af58c1725a4af2aed2867922b085584d8798a61bc598194af1422da4d8b696728c665572fc5b49896123c8d05591a11a5799e60a76918578792c608d2bccc8bdad2b683365a97d0eb1b6d2ac6b086186d96b664b1ace0db26c4f8a315ead8b4810a3cb3a3a411a5f94633c7848d63cc0969584af0be872495172d28ca9a50bf2bc8d585630469d2cc83a49b07915e428cc92233a50af216a2845dcb715e16e2bc46946ada7609d989665692c6a985a56d2ce16d4ec59ac256d330585472ce142ad95e2c2b1a9a14636c23c4a87591a28423cb52ac2a6488950f20913ac8d1632d4b70408db5b49f4fd0f0c115708169448a9a0a1624122c4ace08b2842bc234a311eb39820f655c11aab982ad82bd772c617413e45982bc8654e2ad230448ada1b55e54d51c2da2dac491615727c5989b0de284c108b535330558eb1e6468c597954c0caad246859922b6b120b31562dc8d30432e9881cc5d1956243483ccaf23460ada4f860ac65353f04c4ad96d2bc4c4b699e4684693618617b2356708f15e24415e408910f23048d5b4244cb8285712eed28af56d9d16d2ce305c54ecf1))
(br 90
(br 112
(k 9 15 0x15e4fc4c52309d95e4fd3713757c57c4fd372c2302585470af27e9d89ba624a89f86049f28eaf859ae631291857d3f5a45a4918c34ed6d0bf9b14dcc4848ac226e9889f8c5b820d08b21889f891ac6489695845a4ab93f4c4950488b21614ec8513f0b311a4ed5f3a4585475b418626e62d9b58474827e4ece96855f09f8a10f34dd8b1a148d890a15a53d6940a2b082c69baa613e584889693129f89b8c0969585472540c2444952c262450a921611d2a38c4a7e1d2a49695b430c0d58914227e9b8b19d209148d614f59501e49548caf89b931254235490bd6a458d81184368b98538950d42555f27a4dc790c0abe489d20455a437c4ec9e9863c83c93f2d22e8c097915f26e2be9e8f21662e9d250831c4184193e14e4783ac9f0a31ec1eccf2843a4610d42e60f6d0891a623c84c4452044888884dd993a46109bb8ab492a4282a623c2c69b94e3c86a17751c59d3b0790be8f2749634dc9515f4f5b1081585b5)
(br 77
(k 8 16 0x32a6941e5375ec85222091ac6488896244dc694b18af214b0a6ebd8b1937624be8f118948c1d29d94726e28e4ed7908b2c62c650a92fe8ca0cd8c308dbca9da2638a625375e4a4abe23e4dc4ecb49232a615e999375844eca9a621d22254913757c950d89115ec74866d6917b246889611d2d2874abe11644d894f410f24434a328f2428479122a674862cb1aa61793a5470b19792153b0e91161162156352454c4ece94f4292748baaf8a989d93d292afa2208f22448ac21121376c428eaf93d3a45a5111e4524b089da464dc0e92353b4f44dcbba8e5783256111a0ba5b8c305b864a6e0aeaf9236c44690a16e57ce958c48d1b5edb50b4af24ec17e43caf8f246d530619125a446c9109d95e649870c9112186488af43d611471472e444b122c65dc58c714794ec2bd4708527a28ec082fc795255f3a56d)
(k 9 14 0x8b26e51c59c458cca929d84edb558c58d3d13b4fc28c112c08910af5a56113f09fb12408659632442c2489161e45d16b2760b927d5f0ab2be4889fae6748b99692be224538e92e63d96913e578af92258c855b42cc538bf1e61ec658888b19d23c85516913b5847495ebd8308429634f415e46d612c62542c29ea222762769e9d2d293b2ce4dc8fac20af585490b1a1e2fc224488718bf1863ca6e7485a435214246578a4b0e15eb4a22da88884ec459633a40d4850bf1d644cbba22daabe0894dc58d491d22266553d62415687891844b4ab082e6538bf1e430995089585490d089f881694591921221922442cd5f38c798af97e7490a29216315e15ee1912919af30e43cb4b12b691a1533622b68897e1064a84dc888b69377147929c10f4fc9d94e11a9b95f24420c1465fa1e13f5cc9512204892ab18af05122c46830cc492a2446104ab4a4f414e1a84f8ca2fa4a9a56d4794dc08b30c8f17e1164ec9557ce90458a32fc5a4b18479695841ecb0a6e624a70a30c31a52f69d8ad8c71ed370c322cc389bae657ce9224b7)))
(br 202
(k 9 16 0x13f13f29aa985848d4ec56c5856d2762da9f85dd3327e18218327d3f5b5731691695b5531671de384166a3adacd83bd3f059a7eb694961cc9058c8d4f419d26d493243169eb4a5a41ec4f8c109f1362a65f9921e15846091a15e31c9dad2b682d211a57adaa3850a927084f48d0ca2a62ce578b696627cc90b6a8e59c9dad22760c15dd49284ef48c3845dc2bce15243bcb08b0ada0ef5846756d51c5b42bcb1af62853d08d1de5b53f78411abd8b705993e26861cb9b9208d4ec4fcb37856d0ef187524a114913b28e579631e1392b689db0e4d99213f5844fc6c53b2e611f2dd6119427632e51de12bcc385854758c9993f5b4336764d88e92345083a57b3e53d6946d4b689fb3a17b51cad94d27657ad28780b232b4a36ab48599921b127a6a5a50a118b2ae6749b324304c3ad2bd854cc911a5a433a4e85f8c12845984695ebb8748a129a4f9de2d236a508f08559925a59d3853715b27a292be8a6a6e0a6ac646db13026489eb1230e62c8f9895a478843c6c53719b2e64dcc3b3a1a548c525872c64dd892d2bd9612342e6878578c95f42343a4c94dc1ecf115308951c2253f5a45f44dd691870eb4fcc90af3c49f16909fa921669b9e2c48b4947276b093f43c7883d8c34dc468235372d23c4890bfa6e3c53d09114d27e649690e92347893ed283245357d1892353707494d6944e86195e23458cc91372a6c3a1e15e624f10ce95eb4af65b85353f00c48506a508c0a9a19228864b4a142be8c491a16151d6948c2bc2c6508c9524a986956114208f30d672b6a382a6b094d38c6d8b74fd0f19d0a6b16156598559d22883d89f8289225a4ab1862bca11612346c4cc969325373845a44fc5a53b2fc48d7d161070b129191a27617751c9da465085a53b29a51c9f9920234af56d4715b54c5853f0beac29d93d43c2a65bd8b1595f45656916917d1922849d33218657aee362664b497d4ed373bc95)
(k 8 13 0x33a2fa625612c257b3a47d0f1e233a47d235dc2b691afe2ee5cc15ebb99f58467d472b2998678bb9de33a5b83a45dc6193a1663a56343c5dcb4a46b0a762e633291aee5f45dcccad265cc3a76070a46a6ac614d48d574c416ebf95b0c196356c2345bb16878b58c5ad2b0864864ac6b982b64f96e624bf19d3c4afa7e08d16f1135fc27d876744c4856fc62d610919de444234b4ac2222708d491110aafb3612316e889692be61844d5f6253d09f10e48c2fd3b19d1695ec1e49893e2f6a68558b3584c493615e1221ecab1892841444ec559d2625990af17f10a558558c3986748f213f1e44fca11772bc5dd995a4e11312b24ec21c5349f0f327674aee13a61cc33bc27c5a5b10cc8ee2e5590795a577675872fe1ecd59690bf27d4d0b4a9a618a6b12166172bb89fad2b089d8ab3a4b70f8ac266458db106197713b2ee7785dc79044ab22c96e356bd8925859d0310b4942248249123a58923537)))))))
(br 72
(br 170
(br 137
(br 112
(k 7 14 0x9529d0f11a618af93332c9d09513a266b996b2eed083aaf25a41d58930c2accb0ab13a4442747512a5e94214626c998d8a6a5dcc48bb9693129b98a0445a12d21d2285991e414762454ce96645bdab22cc30bf98909226e7496122261b0e222362174888f2678a0ac60e222222c8f2f4b5)
(k 9 15 0xbd177362609360cb19e5a8d89a5304b70c109db322ded0b9e34abb98a3621825bc5a832c5e98f2ac5ab62a98664c7afe9b82d44e9875dcb9b429a8634c3ad626e56d7f2c626660cb59472766282dd872c61aa4e89d982bb84ccb513333eb098d15b26c73cc51475dc22c2ddd358d8919b31e18230c6c5533361b6c7a6e2a6bc860836d8f16133dcb0f20c69aa4684696a2f5b14ec2d467cd88738db58c3058f4dd890b098231e6ac5eb6299af62f2bdadec6987147276bc81ceadafeccb363625845fccd982a98314e715b276678df196c78196a9b1e61cb7b420c3ac26c5a50ab674c6ad633e2a6bf8cf9875ac3042b6cfb96bdb120c31766a86099e37c3549d0ab32c33cb0b0ebba6ae885ec9d0952847185b99e16e23658c4eabe2be58c9709d2accb0db1969a86d9a519e5dc4f8bbabe0db1965593631239c3129b91a1ce99af60e76642ee73b123126653714726ebca6a6084dca0abe09bb1a60b121829a84d88d17a718618c49531864d8c485597751cb70c30c5b32a983fa8eaf8bf95328e5dcafa6a658a98a095f08daeea396e23428e5bb4a18954d7b1991829a99e5abca0b499927cbdb3a444c488797b3a44e84d439d4726625c9f2f66082be608d2a8e4cc13e5e93a558c49e20e2629960e32dc26a4f98a1c655851c9d0b78cea8e4e86749d4cc5051b2ac5d82ad472bccb0f1057a8e4cccb1062344ece70b71762bd4126cd50d5b425e451caf2be28e8d96332c6f8a399e0d6996448e22d262b1219e1be33c710e32dc468658e35dc27cc50ab16e27c9b304266112da93616e1563f8af32cd509b1be1be628d51d530ce92d56d))
(br 152
(k 8 12 0xc2b6213d68411a54d3d6c49909b136a98a996e2a64dd771372364f8c331ce909b16e65d110cb0b71de31c23677996b38659972f616632d354f41c49504492312e4d855996156bd9b65e86d8cc8e2444444b52843a45dc750754d42ce379351941d22293615639cbb96e1363a46591a32e5b49a8ba328bd0779c632c8d1ad0a14d4456641d2cc8ca9994f4b517b17718e7789d97b1462769e9362ee2d4a99372dd6930428c5a4b196f18f5fc6c454c25c9f30454c9909b58d230c139cdb18f18e4ecbbace0c71535cc3796a0de266b98999736c4e73a4c5)
(br 157
(k 9 15 0x578478af21e6a8d29b61b659cd106aace678518cb9d22c26d98a0c53a465c688c160c48d673bc37c3e56b30e5dd35038c26cd509b2d53d0579aa2d49508916a304e90c136db15ec18a5a82d5a11ad392cc9821126a8608cb9a20df60cc528c32a6d59935a1955a4ceaee19e3442ee919821d25a8518e9315a105e8c116ad08e4b32c6ace0653442ac9b0b73543324d97a26a6285589b38cdb5b4314bd8d88cf05e9c631e6885a99eb68634d519e27215e9197b3444e43c98277819ed0ada5ecc559c5dcc68345b15ec37d8328c4d43546958f0da86ab16ca99d0cf2f5b15ec58d854f460cb58c3a6a1361822f46a9676656d026d9f38c2c2cf98f2557b36dd10275cf3168792a10f255870a32bc0a3444a116a3c986161254d10d0a725842ee6650f28cc502acaf3bc6f8518a10bb9465585dc6f31a5a851ac2678ce939139222c58c5b0ee784a96b1bb4e4ceaeed08675775a43164a84ab1ad8851ac261ace16133c6c415ec1b42614b49869e8578b51462dc05537c5b4c595e5a8a10af2acc33a428c12a5597a33c2844b96e2c21469185199943c254c69426186c58d0955854136ce1)
(k 9 16 0x2d5390b527a43d530b3af662436cc4abe9191f17f19754cbb8bf93d57c5dc6295f3a5370d898957c54cb75041822bc5b85793a2d4cb02acd513a304cb0cb2cc2dc4e88d2c6688468a396e5a90e19951c9c98a051cc1272688ca1d43449d03599626c6897a19637c38939314a3025ccb0c126caf8c548c26d0f2826d8754b518a74ada3a46d8d116e8781bcd11d44685184189736cbd0af07127215e26d0f28c7498a0e917a1d2a388a559410a99a128e749692d431c878c30c5356a38ad8d597b1ed371372ac12a879410cb1de918c4a8e1d21d2ad939189504af123065b125a5476ac2b68b8ab61d83055b42196a082b661b6232c6c4ab51c51c30cab6ad675dc1864e887843d356646652328c3142ad3315b254af1336ac39ec49865598f2d62668b84e58d099b1219630da136214631267a82e7a46b3826c9aaa63322be61857cc32a69a859d995052336c1be5085a95e314e909195e2d42bcbd4f41426193d1be0a116e2ac5e93a6da6ec588b8c48678cb12a31d39032cbd6c463cafb429e8314c736d2317f27a1b136d5f16118e748adaee0c717a6db129bac6708bb9992c62828f8688ca98a18ad58559822ee6accc92a0c4be657870b56b6a8e18b38533063d7b4dc1825090f54cb686184598a19d6656d0a1305470bda6e0b7274664c151d9f19b2d23266ac6098754d8b15f09721e31250aa6142a0ac66d836cbd0b1aa60c162d5f4dc2fe43d536541361be4698208d16e6096a08b2d4cc8a132d474f4eb))))
(br 120
(k 9 15 0x15e2b64a98a75854cc512a23e9aa6215328e62ada2da3553b16d05b95f2d40d68792345badaa39aa618738bd83ccad15630d6d0c31422555f35411a2dcd52d42dc5a8a086aabe5ec9533d3b07149cada4c4790a6891a8e619771312bca319704695e2dc7917728c2555f0a333a16d2bcbd8b73541e45183caee9c99e9d98ab38bd89c92a13633a0cb2a6ceada2be33ac39732a667a6a0ba4e4952f439c61827d372bc9d861caface9993b2d257c6f4e8b0eb6857ae633a9ba7219630e57cd29374e438bb232a6d4d293306b0579cec5a6e2ae5185795f59d4d3140a3ace4693530c26e9a95e07b2845a4c386d53b57c4aace47cb7057cc317612a5e4b74dc9b14715e2be9d91f0c317306b27caf4dcc513306595e3154704d8c56f53b5b4d55640e26582dccf25413f4c4cb1869a813248d312be30c30d3932c1635ecc0a7613523698846d7b2be4d53b6c41c53933cb50cb0b730cad0cc98133c5d815e9d99e26a65ab22764d89dada0cf4ed631370af15961c9baf613b285350c3a76af84d82c8d4abe30abd942b18b38c088f2b448cc5936b69866aa7a0b734434458c35abe30a1795a5470b391aaf93307f15f59c57a822a657d3d2d4cb12a276057a764dcc35ec3985e46256d51c2dc4fabe2be2dc51c9f54ccb14727609b4ec0de458812d4ad0c48deb4a5ed7f1bd54c22d69534e731418a27c4ed7b2bc2bcb514718b0c554c8b2b61ecbd89b17b1835e4b384eaee57d3b2dc15e4684ec5ec7b2844f4892dc06323cb72b423c284ceabe2da2ae9e93727c26e4789f5e49b0a99162f614722c9f2dc13b61d6923c4ecaf314c317f0c50c518f5a56d0b4af239eb3abea382beb3b3a19d57c57adaa082855f4f4cb35513)
(br 160
(k 9 16 0x6d8af8ef30cbd0bd44c13ace8b497a2849b84e8db5845853d3843069c9724c460c36c36ca156c9b854d0f5dc33d3d1a233d8b18667c30cbbb5251c9face16716717ab09c21a233c30d833bcafa7616e05593a618cf38433c70abe8986d8cf4c40954ec898af33c6382ccad16d4c4cb067a7650856828cad0b25e85b8af18e4a9c20a312ec58eb2da2ce2ceb695f4ec2bd13344850bb84e986508c49612e4142708e313d14644c4b9965e84ec254e159c2bcaf8b71c2899a23ab0a18e0e34ec33c9d8659862e456ada1776a4c396d17a0df4ecbb98530d5f16362436a614b315a2c26242b56d1470954ed8533c614bd18e70ace2762c2d28cb075b1615ab1abe09db4a2cd615b45b5890c58c591b625852c22b4e14f40fe1671fc38ab690e30d5f1361af51c5b4b3abe5b996056986b681c4c357cdf0d296321423642abe16b69457c8db0a3886a45ac2be3fa36e290a1c56d1a513b2ccb3ac22c259c56ca395f2cec2b12678b195b0ad5b462d730c6ada598b1ace58438a598c2b12284274ad2c2618614712f4e144cb513d2da0db28457d3d2ce0cb13362dc91d50c5b8ace8f212e26cdb1851a97553d5b428415e3cadabb9861de69415e11ec29de33aafa7a1a52be479b611e3529e99d5b4664106deb3a1232bc559de33a1c634463da916ae4ada2da112d48d4b4eaface15e2546745dda931a6159734a08916769da957ca14ec284284af15b19d142c5b4a30a60c8f04e95e58cc7ace0bb996c59d50618af1ac2dc8f13e15e2ec9b06b32d9d0b4857996ceaceb68b38e294238ab6850baa3521692ee4db7a1d52bd6d6758916d1a92845ccb684e996ce85a96d1762e42e650996c58c399959d5f44cd5)
(br 180
(br 90
(k 8 13 0x5844fceb2764c461831421cb751c234c08c52b4678469be272714790df3156d0b70c537d7b4ec2b46187918a708bb8af8c54ec95033c628df4ed6d2f698ace18630a18657d6d0e16d58b13f0b35b4eb3022da3543557b09b19334eb6abe15a30ce14ec5b5314f42da1aa4da7617926d470b3a8e4ecb71892ae4ecc50c116d3026654730e46ca986293d038dc55b58b1b159c2da6d462aae182d8af29dabe27654c31e6a8bbaf65b8bb8c11be6289e985624af8e14dd13)
(br 106
(k 8 13 0x5dd8b4dc6297b13f0d298b67462a6e5c8639374f43145c8c5a7e15e31d0f5b436c8793301b6ceb2e57c6158b4dcb6ab22464dd3d30c1b69b96731e0af3444b8fe2bcb917739c5bace56ada2b21a20b25cada2b45091a0af4dcbc96d0db1ce6f936095043ada73ace26eac8b390f26e9e9de16d246b38db057adaac98a35a1be34691ace33a59d5906fb469e8609854dd5f04d8b71722542dcc5137284db18b1a733ab6ab2d2a762765dc33e5bb1e18a62d970a9b7a62d890daab2af8618609422bd7b0ad93b2bc15ed28731732b24f98a1bd674c2b1213727d5f0af04f95ea3ada0df1592bd3b5ece705edbd234584b702b53b2eede9762da2dd9913b61c2ecc543d13)
(k 9 14 0x5c830e4d8ba2f45b9b632c26c5c98e111284e10db226564579a21ce1ce2b2d2873af6276b695f137624b730433c98859d3b262609590eb1534c4608899591b69b82cc4dab27389893d0e7564a10b6a762f69895ac2816e5185b9b69d839d3b28e4dd130b716730a73937564d11850b715a2bcd117a28e32ca1384850284c49725b8c315f33c1e45698e262564bd9892f443c2bcc30af186508c70c31425e9c21613844ec614e12b24789d98518f32a7094d59c8f9a217216e9f8d10a127e70867559262385996949509c8a30cf0b699e51a76b389d9b609d9772dab395e31659c9983ca8e2ce9d97728ce103055336d311316749c9312fe5cc4aab20c1272ac8f213b2545dc30456a762da9c94d1e56713f13f5b45b4afa7614726d592626d81cc5789f51c57d3b13b5ec59d4d44ce70e10af116b39c227e54d8b2ee3aca30ad9c259cbb92a2fe16e28c584e14fc51d9936c5b44a8b69b69d8428ad2ee54c5dc458af51ca6a268789c8d295f2e6ce89c8a99771e657d9d62c6954d0af8d66082dc6088539cbb2761862e662ce119d02853f254ccb2a15954c26ce762ceb068d5f6653b073953304bda626d826d531b55dc51c9d84fb1ed28c78ccb4a708a68c79774ed7b18b17735aacabe625134dcc5)))
(br 210
(br 155
(k 9 14 0x2857f03155f2e4bf85c8e12856318b18a17250812e6284a942c5afe31610a508c5654eb0d39a131e654d6af61c66b5794ec6ac2e662b2a182bf8c78992e5310c50468c5b3abb8afaf2eb8314314ecb4ebc8305a76149c89503ab923160af73c74d870c16fd730c15bdd1674b91d929a352764304c55cd955642546281ec4698a7087095f30c30c5c94d5dc2f212e6299d2e4255950d508b3148d56462c62cc52c612a1ce12e6d98ab985d8ab5dcbda6267d5b0b958cb0b3eda9976857b356cd8ceaf665d5f1bd0b95e59332a11ac786ad7962c1792dcb911ac38ce86f98633234e5e5a10d095eb098a179194da8c51b13524a889355774ece91b12fe1c2186b1b16070b367596319d5656f19b2be18b2d4e115f58c37c2c2708e930c12a619b61b65ea76bda7a1be28eb78bd85bb560b73545646a9825cca10749aa2ee5ec579865a8ee13b1c66084d8bd942136c29aa13a708ac9893142b2598c53448d09f05db16af866cd52be384285891a2314b0a9a1d66ec2bcc50e7156d58db51d7f1350c12d44a8a39aa28e6282d462aee30e63cd5af69d86297930a3922ee5bdd1675592e417f4d436d7b3045e86f8c32d430ce14f513)
(k 9 15 0x392234bf8b9186b689da7e74827e4f9d61c633d3b1a13844ec4ecc11993a49c98627ec4a7a1821826184e99f5e45e56317f2f2b68312d4a7a62c4f57f2f25b55726a34233c36261af24f53b44c55c674d4856cdf0e922657af218a58d311be5791a749133061aa2bd595b4314bd99e9d8629831834c462c60d6d5645b45b4c516e9da7e1950b70db315310db1d2b6863cdb58d3f0e94cc31e5b93544c55c9cab2b994719b26a2f69d8b51830d54fc27cc51472d422456474b4e11a44cb54ec315395b45b57357ce702d56d30c0b19665a830cb562d3d16d314e105aa7a55d310262678c32d53d4ec0b50c358d3d2ee7082d53d1aa9d9312543141aab68c509757cc308f0c1172af8b08a33153b0c51574ed31029cc31e4e136d2303857756c9d96d18b0359aab688885ed4747ca6b0a13947d735644e4c286a8ce8b956d832544fc628584b6b2a15e2dc4997228c66439c3795b2bc5b8a32342da106b095e1722dc22cb539c2d4ab1612da5d9aa9d8ac96331ce90b714651c9f8629aa30e58c1fc5ba7e314b90c5384199314eb08f9d65c861ab258c3153b1942e475870ab627eb1870a76509b605acbbb0a6299d0b35842e46a8a318a15e67af22d628d6d51c35430c8d18a16173c5e5872e42ee708c528c1aab68acaf21722f659ac267a762c20d55b4c286aac29d851b325fd3305e8d527451caf2c6a6a2626a0b34ecb50b558c6d89a8388b19be5a81c4cf254c318e1d23125a94219e19e30cb508936cbd4f50f))
(br 90
(br 137
(k 8 16 0x2da9d89d86f8c55fd35019e70b626053b0c2b3660c33d6303858518d2e5b14ec62af26046099966c386bfa3633658cd1b125ac31ab58714cf64d3b5b45b46d46296d4ed571b518a5b4618cd9b133c5b59717962cc2aa62f21a15b4d4a76182a98b683ead88c535abcaa66a57f4d414263c6f982182598c5b0e153664d0ac69eabe16d0e72c29aaa6b98a395f05ccc565c5cd352be624e704e98730cb098917a614e113d04d982a9824cc34ec4ecc537c38a316ea95a1bd54d791796d46253d179614d54dc1e44e85e4508e2708478df2b454ced85b95315e5fc6f1535ccc51c62ec1c4bd13d15307f4f56d13d0ad62c1169e942172bca6a09f3a48d0b6a7651c9e96e6a85ad350f626a5589e82bcb35b45dcd8af25853b18f3362b6578b5abe58d4733d0f)
(k 9 14 0x57c9c91a6183f972b685b46a8c31beafa761865b81ad4714733c9f85e86199e5086795f2cce10df30a5e446861833cafa763f86591ab681aab68c357cb70a113b222618c7384628f218e1233844e451d2330c73813933cc34ed5f59c10f584c28e7262c198a4a86f8e118630a1c2d0ac662c6ab426a4615892ceb6830ab1b426653b17b31638454cbd8c2abeb18bda769b8a98b1abe30c352af9674ed8726227662c6385796326c4ed3523cc315f59c15f58cc3284234bd8b68afa6a618c283f85991ab6ac66786795311a678479671ed9517a32a26c26c379352b4509860b1b9ed8854dcf60433d89614e10a116d2be619960cb316a997b0cf5b53148c1426786796604591a4ec5b99e31d6317b15f1616bcc5838966b68b196e26c5ecaf8c5ada19eb08599be9d9861be75a1e9e89893f09aab659c2356d4ec30c28e46c60cb1b0261ada36a38a714df1aafa8c0b6ab685dd6761430c614df4f53b0c2855d3b28eb69862769e89e98e70abe18f2a627e9aa6257c708c35cc3145842ac6286a96e2ed6d1be9d8e10a9a6658cc743c6d457835b0e31c628af84796e1862f6da9c217662ac61355e44d57b2be2ee5e4e11793153b09d97b3144ec5ccd889db32628c74d5314dce9))
(k 9 17 0x609de1d6af8578cb3840cb2f42b29b8acabe3bc4dd893058508793d26ec29c23a86787115f2dc33c618598c348c30d37384276619373bc13d48c9b94d38430c67b2eca8738e10ca9b69bb124a859d3b2e6089565371870b7276878d085b8af5653765c11a6193d27633c274ab1961a14dcc113b2b25c89d91323ec0abe0cb674c293d624d513d0899ce2769eb0e19b33289844d0f2b6c3af22b22a6708ac84e94d44ce75cc19956cbcb165dc9d8332bf8ccaae6d93d4c52306089f196564618e1276bc93d57c27ad0833e98af26d83857944c608608d51772e6d085dd9d36ac6860860b6a385795642746f874832ab2608568bd385990c116f2eedeb129ba6a12a26a1363153136c3549a89a9c29e8988988a989da629a837a89a6aadb0e73829a899592ae9a93327e26260d235cc4ec5fc4f97b4d48f93d57c4d46d51f0ac9aa0ca28e6a93b0d5215135e41795351331429a628eb1974ec314e156c2fe9a89aaf633aaf9890af3553d43c30436c9504b1721b5684ce8bfaf2654db0bfb6a32eca94d564c509d8e927aca889b4232e3a5790bc9de57d591790cbb6aac98a6a8564ce9132f2629c219d38a8984fd8b22662b1213b30c186bf97b276384db0da982182628d506d982a993b5641822bd7b2fe9e98f30ece9932f631ed595935a2e617a5ccbbb3ad082f4b9b3ad4827c879b637c70b3262427c304df17b30c624ce97f36d8d44d354dc16126289aa62da9d8b6a7e226af89f93b2621aaaf89d9312be62ab2075aae9a862a7eb9813d584ac89d9132b4cf4d44fcd113d0b9186b1874ada0af65cbf9732daac8c58e90af2e650a266a83a42bd1351c65428c44caf332b68c1ac29d851a7e62a1e26a02cd874ec30e67a629a8b19aa3853d13131523235e1)))))))
(br 120
(br 137
(br 106
(k 9 17 0x8b5b42cc2cc9f3048d09e91a5a82844a9566284ecb31163149b0b6a760f6bd81ec4ecb32747316a26cb715645cbfa662ae9d9532f62d421cad16b1563029d89e87f21d5f09d1161fc6908910e0878e69d84ec7f0b597f5b5332ac9d09515b16b4cc7322c12645822d6d2f64e8d21532b64ed6d2d4b70ce850a7a2f6aa8aa8da0d2302448ca608349592642ec951772be19d55d7b2aa4e8aa8651bd2f65fc9d5b40ca2a65fc715b4b526c2844a8458951363498a5f85597b09b89bade58d7b26c5ec4da7617b11a9db1a26e2f69d97e578558a115e1824d84d8f221e16d43cb713326c9d0b716623c5fc599823140d6458478f25683c8af9165093e10f2dc13e6055f08f166b698216e11a21e5b899936b693a44813d0892b5a957c5505911a11e44ada5a85085d91e1370bb57c8f27461c2ec47abe2beb797f26c2742a65fc9d26cbf08f04dd573048d91a13a3c8b508d2ec9f09d15b234af5ecc315309f2d210e3fa8e2822bea384f822cb72fd331570b9a66bb8aa99b51c346a3abe54c7f2745d84f4c0abe16e22c4385b8871564488d5b40b2aa9365a8c98b52bccb)
(k 8 15 0x15a0ad5ec5b57513328ec49022b25084ecaf1a4534a38bda76d18276b6959674a68b22ea1266089f5dc15a9d84ec8b0f215a57a6e0f2a69360438ca4d84d8b72be5e83f8e22b42b49b11a2642b55f1773047561426c2fe57c274b751cbd09b2b5750559369e98f1535dcb59672c65b95706f12ea3827a0dea39862aabe2fe2bc2fd530cd8baaeea38bfaa63f8559530892dc25ca38b713a61abe11254c2a630c711649b15f3123048d5b4b50b7936182bb827d7708b1bc5fc3792e1891bc34837ada57a8e0fe25d5f0c304ba8e4faae19b54c5e54753417f2ce37a8e5bcc796b0c15dd33314cb08d15e26c5e857cc1264554a112a17517557ccb12a5685789b08d8afac62bcb71566596a718408628d20c311a2f64cb0aac81bcc52542544dca684aaf64ecc514708d3144a9492dd950bd9022356d09504aa6e5ecc50d4afeaf96d5d4d1))
(br 117
(k 9 15 0x5b48f89a85bada235471550e34d53b0c11472bc9d98a0411361322a99234427e2a9892722b6c098a13f18a648c0a6a23ebd8c74c4950304e31969a84a96e26caf90e15313551d6d18a18a18abb89bb161a23492a16a26a2dc4dcc7254674b698aca89f94711f4d42b64a8a1315811352be1dc2dcaf9356040b351cb5060a3e3246893ab682dd4728c0ea648a116aca8649953024a90eba82dd310648d16b432c6493ab68648c92aa4e8c12dc6155f1d41822744c99211227e2da609921534c4996b5350618459532dccb2d426a0b754c9aa62648d125427e262554c92dc16a5bada16a1d44a9363021732dc9da62192b6a6ac18b68b6afe3520b54fd6d54c4a8a9b0233a16ab6b2aba820439c8f07393b18640916b6840a6229a508988e725416e2044785792a738409863498a5f84a93713b14747d7b08f91a09f97525432992304b765c29234e9b93f614baabe2ea6946585191a137674ba92a2fe2544691f57c51d7b31427c274674b31a762c6d4c598212a62a6e18e32c6d430eb9b3a254c918a98a6a18a4e4ba847c4ed9b30e156afa6a314c15b559016a4d48d04791aaf982284e30b706093ecd860abe11a4d4aaa8e0f351ca132d3d)
(br 97
(k 9 17 0x2aa2aa3544e46a86295aca85ed4918ac097e15516a5b8c08b557c23c5f8af06928caf98ab3815a5acc39716a42844d8b7654d506aa6a0c14d44daf6c0a7a16a21e5b89b05bace302628f21550d56553b13931418a34a6e2d4bf09b16e11215e4684d92e0d2508878c7302cb9aa05e96ada9a530a3555f4f5630c926a0f21a4c509d18aba84d96a26a2de55c1c5472d451d0f17528e5189a8bc95551c99b3e4385684485696a5b89d0cb0af04a6b4d530a4683145dcd52b4678c713318a55ccb1e40f22723498a18aaa946b384e8baa6a17754d0f60ccf97715559d3317b26669c6550f4ec4ed57274d509993b2dcad045902628598812d4bf0d504484b8e2598449365a832c30a6a9666093923432c10e3c88785a8c759c2d4b31c4d52b41969a87116a5ea7ab6832d332760c118ab6851af6b382b4c505a9965b9352fc2a655d351532ae33c33cc12d42769a97b2f42d4ad4f5311750b68a99372765f96e57cd506ab1626ece9314d42fcd1053465ace29a9b98a5d43153514926e4f421c4b8af17b274d296e16957c4f57b26c4dd35137314d5284674534a309b1d4ba89ba6a5e89a832d35324688b68999371ac9e85998513d23dd3059abe27634ea3ada0d6bdace2922ae9e96702c90e4e84395e26a4594213757c9a96d674d50578f21671e45a56d4e41e4998a3674c523559)
(k 9 16 0xd2a7e5b42d29f98a2eebd82cebeaf62f64f5a52da2da12a11a6a8b398abdb36a3887a6a26a16962cc514766d370c08c0a7a18765cc18cf9835ed952b20892be609872f62d44eaae17b2d2608bd93a55c1c4b55b4bf03484eada5ecbf17b5645a55f2ec3140aa6492a2b25e8aca722b24c8ad03f84a9762745a84eaae2aeb697e2da67cac82d56d4f55f354e70ceabe67c2da5655f304e30bf1695649e862862b2a354aa8c52dcc18bf5dc2ce628d53cc59c554a363460cac936cb833c2341fc9b3553d13d28c70c6a846b523cd6706a9ce5f86884d9aaac858c59ace28cac97926e62af611a169315390c530433c6093d2d43145f95a10e2b43c8bd90f2b24e8b53556d0604d52da5f862d7b56411a33cc10598955ec5a9aa9ea6a57a760753044f4b51230cf4ec9baf60c138c4eccf65c17e568c15b432c9b867a76534c5019ebd9774ec519822764c94d09e96a9fa6a1c61829e827ab6b064d4cb18a25426e9a8e71532666589556430a658aa89d3249a8950b19965a82854d3146097e4d85545dcad32c6086083a8b50ad5b4cb2dc0bd1829d96e2d4cf13b1c62765accf0cd8b55acbb92332d3521d31))))
(br 156
(br 112
(br 170
(k 9 13 0x16727613b30ce90749d656cc708f30c59cdf09dace67b42b18af861861916234e90cf27630cb1acecc83a4550e922c62c30c67a764a93d61c1443569195b0c32226ac6bd531be33d636857504792a26648c9d98633c950ea2c656c9ba7a2c8255691842cc67830ce93148d2bc43c998638c321e2aca30c3177276518519962ad6705ba6e0d49718e30d2305b9368789b93b2acdb030d990c30c725c69144950c73a433e57d230c362c9d829d8b17a31d0f0b198e146659061d246836c7132a5dc4a956d0825440838986184bd2d49d09b8c5aa618eb1851a76538bb96304a97b43cc32dc3a431c952bc2a6ce96d09b15329cc31674ec5b956382382288c593b19f2c64d8c709b186bbb4230eb48ba857ace6796a09986a59cab1466581365a84d92a618cb23466c4dc2ce5aa4616a28c61d67087986c1a7608d2ce5786196a2764d4a362c316d59872ea306b1aa6d0843c1865792a15e4985793629c26e468952ac1672bc8d0d5baa4a8e09365d4b50ba967254a36857731479)
(k 9 14 0x169584c18ab0ab0c592ab08b08b3b16ce826628cbd1332b4855b57509dace5845e8336478b49be61ada2da56cc7061d3b2ee62d670d6a76b699e5a8b39992826a53b27a27a31459ccf62cbf8bbaf25cc276678439860cd99e438a3986ba831c8517a748e09633169eada5aabe05eada47853897156628af1832c22ee18aad98e4a8ca8795dda52822344d44285caea11a62ac21a50f25048511ab694612a12a6d8a08c5b3aba85ec8f2eaad97903caea0cb1665799f5056d2742bc6385ccc317b1415b4cf0af18e3155b5d4b516d1c92c2392b6a821a92557d05ca820c719e2cd6d13b254b57142e41025685999e31c31cb92d40c34ecb514162c6392ada8468c32f2578ab1e44ecbb94610a3165b47907f18ebbad215e33c639691865a98ab3807b59cc73161632be59ccf2cc6196a3062c659c6196a4a86195a0c72d4bd4f5230c5aea3142824a8d298a4286949518a316ba97215e316ba8629d24fcb51952820618c71445c8e9255a516a4e8428c7214678b9504316619830cf28cb50a39415d44289d1e433c8d07916a6282fe6d98ab4ada1d21d260cbb92a30614611a74b4a38a1e4db3143446949d1693141be628cf2d5950678c52d43a462aeebaab6095282bb82b65eccf5b456cc72d42d4c30a09b633c33cb513330d8b0793162bcbb8bbafa62ace878274234be977314ca9d22b66543144f4c7186b186187497ac596a12e2d2428538b91e46542824a97d62c9d36c0f25c8bd1a50795a458d7d3140f24a93aac82e412e618c71770f65c8a24a8bd1b517713acea821a10c598631c31df117ad492a6d57d0ac97d2ee3c98a18e1634f5af0932ee30ce90e92c65e97905ea7ac5858495314b55d537))
(br 117
(k 8 13 0x57c2045648d31426c39c22c65314469720e72be5c8c54d42545dcacb3a4f5a512a1ce62972505752aa0879695b4af9a22b211a2da2e64dc8d565a5036d6d2042fc6919556569314146b695f5048504499615e1864ec8909f4fcbf0cb1025193d04f55f32c264c515426a5186189f11a5f895095314b92d409f5b53d0b695f23423411a55abe264c509f2d4314564af91a54d732fa5f89d86905fa6611a9dadaaa8468694c5266b98b696a11a2145aad25f42fc9daaa738ba95505ca7a2fcb513d23417f654bf3141322fa6648d315594dcc1)
(br 157
(k 8 14 0x1ce37c1a42d2628b35dcad862aaaca9ce344bf0df2aa0b52b65e4e72aa629d20d49ce5dcb498a5556702355537c6782ce4eaaa6881e4d699e2ce608bf2d4169214bf0812d43c86756959cc505a9be2aa43cc53a56d0c50c55a439d675640b69deaa95f274554bd1352b45b49186d8e90b395e2ad6d554c108d17d6a4ac85642fda959c48c87ada0bc9a55dd6d0bf56569169554793142b42da568b698ab38bd92a2fc2da6f9953a4b530c3146945f8628c116ab0b521692c2628b56541a5790b518aaa8aa83066196a0b22bc6088d13a5f9be15e1462d4df05a9ce57caa9d2304c50619462f42f49d15f304db5b431421569182ac9360db6944682fc74b4a60d350cf2d45642ccb50c10c32d4e95b40db43d352d206797e5aadabc83063a48d2d4694918b54d55b0b4a1e5841e45a4e70c12356d0e90e95b44a96a6281bebe8af39c2be6786791a1a95f4c52d45b54159cb9)
(k 9 15 0x36c7909525c2548d0952fc2f2bd856c6d314e703ca460f69b98ed28748c4ada39c1ec47cb395f32c1614f4b3ada6791a09326e718cb24626e739360e70e7234e92ce6296a091af6b3afa0c72dcaf83125aaeab6a8218a02156d3450f69426662afa2c60791a5234c55ccc5a6e18209993f26e3c9ce628739a2b4847d3518a2be18e36c6741e57331662814e3cb3abaa6e4f43156d69426e234d292a3157d015e695771e45b49b39c4aad25cab217234abd85c86d254172d286a5a52fabd98a0b925cc70c7654aa8ca8a0ace1a95ecafa7a2546a4e90b38f63a437c8f9360f23a4c52e4b50bf15a304304a0aea1231414cc1e4a0a8e282afaea4e80bf26c890e20aa224d12743067386248d2ea57c26cdb48cc155426651c8da6691ab6bc92351c1855f5d42dc46ace18351c919694f41e4bf7542243897a07111aa09472be7496a1022e637af085ddbd694aa866cb3a8e1bec19775a4793156d15f2e64cc0f26285f5674cc4e93539c23e4a8d29352ea5c8bd43c5d4254688c117ad285d86f8f208d1e4af31537564c3))))
(br 96
(br 117
(k 9 16 0x9f09f26a99827cc0b3a09f2fd6d050aa617e4f96e9f84685b85b58516e42ab20478ea5088913b0c93cc37cc52342625ec3259718e98adaa993d08d4ec54c9d98a4297e17e17eb696ab48276c28a3a3e27647d355645b45b4a3a261a526c11a598e318e32d6d1429e851c9f2e4b50c28c54ec9e8d28a116e2d46148d16d4d462a7e064a6a2d56d06b4ec9eaa61855251f2fd5f05bada27abd84f45bb4611abb8af96d16e16e5b569215850449922157502cd3d17e4696a0db51c2daa3ab20bf2bd3b1872a69884285856969c5aa7e628324b98ea21413a5f9120c91734c4bc97e276478b91945a827664ada2b62b657cc92e65f8b92342fc44cb53153539c27651d7b1470d24ccb70db2262fd3509916a284c504487391a2aa7a13a196136438a98629ce0ea4fa265a860c21cb551c2d5531134cc9d86daf6558ba8146a3aea4399231209f4d48b27623e4cc3a93b1d52769a9122d45b97e2fe62438d131332fc8d5b463c63ccd98355cb796b2c62de31ebd85fada65cbfaa613e2dc629134cc5ad1f4c55504597b04591a9a9ce57c314f32ea2ea5b89a95f21c262508b911e4c449942142478850e70736945093262862abe2a62149b0b92629a830cbdafe22466cc78bdaa698aaa07518a5fca132a18a5caea6d8214c51b60db5ed9b04d4df24c5f85f956a982fd532dc08d314af51c14e498ab16ebb8ab9a90b31725aabe8981548d04691e5c9690af8279725985c8c723cb50890d22d55504697226ca14f428e37da70468bd1a7215852dc57d751a706d94239c39d7d177235970328851327388d694c50718ca67417e1ac65035912ce9923153556537)
(br 152
(br 154
(k 8 13 0xcf8b539c18332c6d90e30d570c9226a9867462d3f0ceaee69d3b13b186ab9cec38bb8ccb362eec58bd8ccb064d8c30bf06f97f0ab146b797b6c426c619b12d51354c2fc5ec5a889986a9ad62d633a69433acf8da09b2fd5717b28c66433cc332a5aae218f2fc224bd8469d2bb8bb96a2ee2d56b6c53b554306ab80872849f05093e4d8b88b7b3661aae6d93d13d17f30e61826cc0979284db54d23336c597f2a65c4bc8d2ae633654d7b17f2e619d4ed77112328ad0ad2d4469862f630c2d45ecaf4ed711727485cd5706d86daaecd98f5bc2d57721c55c36c91ade16a2e2abae65dc65cce9774ec36d7b2a65f8bb8b517b0c52d55317b31a2d436d6f17f66464d71555130bf99d6341b6bf96f19d5cd5718d19d2de33ab9aaed2832836b3a648c756537)
(k 9 16 0x21cef2f626e4d9920cf1cecbad21be13e2d24d8873256d34a19219233c3717b16c8d0bf0b49b69b89f99739c0cb234c916939d6d1371375a57b17717b4dcef13f10e2b2336226a997eb48899594dc2d29984f459d3b5a4ef0af2dce7215850c326e1167385f8648cd8d2a762ace706590e30d23172b691a12305caa6b491a13d1d2469861d29baf617e061a26bda6e116919365a84f8619962fc32caf0ab38c44c5799e1ad2eeb4865ae22ee55c4f9be1be2a6748db64c1b6d89335f414e4ccdf09736d3b1171561bea98db38c9b06597e17ee891ab886d4f091ab486d8cf9672359907184f99626c8d1541b64484697e3285586597e2cc718ea06592326c61b324e8b887911a15326ce8b325aada0e31b64d8b184db1e8991f18f17e2bc5dccf4ec2fc5fcb7861af66d8b518e9b8618e70af38d332dc39c11a99ace0bf5dd3b26e0c91c6a98550558c91957b08a27638c8d13e32c919362365ac39c3cd6b4cc4cd6f1692cebb874a6e4384384689f3a451865b064f4c33bd550428b48d3a66ac9ce26e26e28c8d554234183235a739d3b15309f0f23a53716a2ee36ce70559d25648d2e40855a455d3b39c2ae738aba762d2a98ab95327c6d97b4dc2f64dc9f555131971be4ec16a26450aa64ed550bd9b619736d5311a13e36ca9a2612613e54cdb11a5fa6e09f36d2326cc5))
(br 137
(k 9 16 0x5dd7b2b631426c9d8c555ca98bba661814d43544daae172564564b30a1332bc8b4ada3153b0bd9aaa48a393b26a04d97f6a547062b529d84d8df09b30c65a921a526d3d1542ccc319e12e658cfad6a3826d3d55c09b66c65a6aa98ab8abad6a48678498cf30c24c679be2d671a76b68a384d9472341c64da7631418abca6a5c96aaf82bd3b28e2fa9989d8a3266147276c28d28558af5a4d55b45a4a493305995e5f4d2a76bd91a1473546153b0d513b28e215692dd5f1332a615aad8ad9722be2e4b6a7615622cb72d42d2a38a3aee15e9d98a30e584bf96d17b036b025655f17b56ca105caf230e9e89dada5a857c6757b4ecadb4a09f2845b46296a31ebdae69a9ce11213b2fc691332742a8b507517b1963486d8cb1424e8550892d5351630694d44d45513b26ad28a49771cb3629aaf64682f6738bd8a31053531422455c9993b26a17b354658d25f8b50b313e2a93615709b2fc2fd7b0b711a3364d96a9d8618ab51c12627c37cc31562fc9b4cc33c7184d8e75fc13671a76bb85dc39d3333e4f8a30a31474cccb13b0ada8e54d8906597ab584d8bd5fcb51715ed355b55506157b10a35411a9d8b72d40499be30cb51b62a8d28a13549b6a42a6ab8cbad22d445c738629b616a61af60a135462826ca15ec5ab121361a418a1a42a936c48618ab9ce27c38ce95ec8d0651d209f33eb4829cbf5ec478c695e248b52dc694c68508e5834b62bdaaa1c61be9d96a9ab2a1b603cb3a194a10bf09f37cb50df3149b057cd52f609e5ab5e0b32d5571d22e66291a2dc336d2866cb097926cc58ea9564ecb50bb9536758d0a113b18627a6db4abda6a5c84f86a846b4ace97f2d20a1664c50ab33699827c8d05dabe62836c9d98acb8af95326d5756537)
(br 157
(k 9 16 0xac85a4a10abada565991694dc6a4ac8d38b52aeb6abe554bf050a6a1422ae1acbf15723cd52aa6d8ac8519b6628b68ab8b557c1552da5a5832b25f8aa859adaaf9aa6489b93d0ce9575655f16d2d4aa85a96d0b52daaf91e718468214bf5a426e24cbf28426a9b9565f456435455cb4b325fabe2be5b45b4e91691574dd5932411a6483248911ab68555543a457d8103c926b68ab16d13d0eeaf96921cb537c5f47056917d26e17eb49233146149e8b498a6a9352aa1aa5549a87498a2a891839cef26a5f8aa88d05f5674ccbf5ec629552344788917b112999d20ef1555ecbf5a44d426a3a8748b32355518a5183a57b26a11a1d29a966314b565413d3bd230bb93d48d352fa16e3bd690b53158103448517b34e6a97e2ee6285f96a26a0c55dc9e862aceb489a94616e234b539c17b2241be3c8892d4e90306ce9ad5ecdd8b5234bf0b52f6b3aaa0d116916a31e469aa5f8b48cf4f4324468b50799775a4c559d235b45ec4f435473ada3156926eac95e11a4dc4f4ac9aa11a32a565375a42242bd7b0579ceb6aaa159354c096d2aaaf86a89b05ecd54f4ef0a127a5555f48c2be6a851aaa11232abd9d2044966284d5564c90d28ad992284e70675575c4bc8caaf69b85ec328751422759555428c57cdb48d350aa855446ada6f846a6e2daaf85b55f604e909a86f936554604e91a52cc554f4654b68b68c911aaf8b759cb530c33c5b4e313613659d5f0e30b726e2eeaf873ad21c64687196ac28ea24657cab85584b8f20ca5089e96d17e2bc9b0790794dc5f96eb48578598a115eb491a0dad285b4af13d26cb535427a33a5e4b6b0e7386755717119f5e46d07493d6957b4dc2bd230bf15f11e9e85e5373a4b54d428c73937314b9)
(k 9 14 0x2465a846826d3d57c57ca10db6942ce91afa2b673a8e4fc136af88717e0ca6d8e90db18e62a6e2da2ae9e8b69351a51ce9aaae9e94757c39d732fa0a3ace0bf68d3d35462ad215708b57c5dd3566c4d4194d562c4d4bb15736c27c6d8ab18b55cb4874a6631cc54dc0e75b48f86a8e718a47d4727ab497d0b71772357304f98a18a4d45a4b72ec27c77862a6a2665bb161355cccd8c5169266c59569b95e27a57c4d45e4ab9aa2a636cc506aaae2bc18aab9b6c5a6e4dab2033d3d5ed2312351c302a482dcb509b48d3d57c6245a86f88f11abd86a84d96a0ca3a4b957d370d519b2f6614b4a8e54c998aba6a2ea2ae6a82ac66d57354ef06526c2666a96e2e62ae2aec586faa6508285571be468c70ce98e136ab9929aa6e0cd864b169b9732f69a9ceac80e92ceaf96a1535ccaa85ad49196af9928f8af935064aae525750b318e1720d6af89b2d457d694f4524779550791462d41bd3d2356748c694136658cf16b17259a7a1962cd6757c26c469d25a8e708706b19655c4dabe5ec5199211a2ce324469aa0b92344d96ab48658558b504d96a2ac64aea438234d112332c32cc9136518739b61993124684d88f2d4e95554703a44faee316b49673242d46bc7796959d230c48b52f67480e24d96aba8ba89b0b5199224e91e418e9197b1962d567555335b4c3)))))
(br 78
(br 192
(k 8 14 0x2f63bc3bd871734d428e4d44d53b35426cc32d42926186597b29a355135e444d734d4ba8bf2ce3a56d1475d57f51d6d29289844d6d3ac26a5f8b69aa9d85b4b398631ce1149254b509fb1a3ac0e159d3b061a8e8991f2a64fcb56155f0b512a2765255f5f4614ba818656a629a8a48a395f674c28c29490b936c9526a70830c55cbf4ecd50989962be4d4c316d1366a86196d29260c51c9dace7096a32a0b0b2a2c26192a70870aeabea461594d44d46a93b5b4c2874a922eab38cb95f2da2be7581d2b695f4eca39360bf57d3539c2f65b5331333840f3254e118512a5b4eb4fc0bf1d2a993f655310950bf2eab684fcbf4c43ad594d57304d96d16d1366a95f4ec354bd95f0ef5b4c31832ea9a85e450850946ba86192a30a2d431c9559ce10ef26a98a46074af63bc7095f25452459cafa764c4b55f4c9)
(br 204
(br 112
(k 9 16 0xdf0358b69411c4b314218b276878a4a8211e1c427c8144c524872b43c98630a638ba830ccaa922ea5e96a1e419d5d4c32840faa6e5259d5d4ca9922921f533ece98b5d5410518b398ea08a08c70c317a308512d45084eca10a350451d7514131c790638f2144c9614284ad823c598a14dd752223a41d29bb3a33a4fd731414c5a525423407488ac294206b2ceb69120559d29b95f2b42ac284b7254c904a8a13242b263a6ed2862c7857767428c5dcaf9670cb1e59d0658f2d8857d77316ba89898ec282beb3913615c50c72b64c5a5504851131b6c4879aea634a113614226c0ba44b1a658438b3996578448cb2cc5d41a832c8917426ce90449b621c749425e8748a13242244c4e912359cc705998606a5e84c4b19d263820428d8930c3c9425a862d671b671458d7533a18e748c90c918e3a4891541d66483d8510f25b859d3b04dac6282c5aea02d18b5d4a11e42f4408388c21e5b118b6741c459c1c4972258930c10f1463798d30c174408558e25e9b61d26544dd6331c955546944c4448ba92a32ca10953242b56d05689b91235836d5321e1869b8ac992508508c96959d063d132f4018c35284c31c5c506589190f09f2ac891426d865a262559d55535)
(k 8 13 0x1126d9552dcaf81d26497d2cee08ca8d526a2d5a92aa9d8aa8af99226ac18db3ac2bed284a96a654aa93544cd29953243255505ab92554d50bf0bf355ad0e70c948d670d52aa6d8c493b5259f2fc555673542b40f26a9892fcb507916a3253518915554c54cb50a32a63253515552439c918554a30f25a82c8b3955224c951d7530c32421e4edad55416a2aa5f9122aa2aa10a5f8b2648648518aa68aea36ceb04cccb55451c4482cc558b7225550ab84ecbf4cd5521e3c9aa2be4cc9d84d8caa7654ca39aa1d25d5492d4554cea6a89ada19530a4d4a10ca9d21dece8b99371329a857d3b0b9b0a619aa133336b695f26eba992043cd51a757d3b15f51d6d2e64dda50e92eabeab208936c0c73a5555b4504aab0a3bcd2836cad19d5553505f9be30c6596d2d531))
(br 216
(br 152
(k 8 16 0x12a7096a5f45ec1243287092a7487584a9c21d2bdae61c29197d32413f3246d94106da6e0621dc2aca3172a09c24a85ccc9195a51530dfa7ed2854ce134a918cb1be4ecc796b0db5bc4ecb5b2e1d348d670cb2d659c6da7e7084fd6f13f385a5504254385411672ee9dafa1532d45f870870b4a6d870a82325376143241862f4cb1b617e2d4e904c97e26654c2fc8d16e74992bd86f82dc2665b9367499216e6db2e09b8bda7654ce9132649de15e2ac58c2a6559d2282b398e39e58cb7055a2659c25c9530c2764ccab2465e8276276558bd114e93242f4b38639d25a9c2aa82b4b5137694196898bd1130b517a389c2aa89b98332535)
(k 9 16 0xaf91361541031c956157d2aa10f2dc43c5faf6089354554878749de1d2bd9925f42aa6485f8e93548d34a4d53b04daf6074aaabd91a4d513074aaa17e39c5548d44cbe8d2ca8349d62c60ca2c22b49b936234b50164c90f23a858d3f28e5a94117d16a504d2a76c28748738f20f2be86d86d9361b65ba822d45d4b38bd95f05b9ce9d9d2648af8adb4a5f4ef254b90c915a3165854105c8f25f428c3169193b59d4102b5751ac14121ebba8e4fc9d8a359cc96140893a41b628c895043cb3a1d2192ceb2a08999631c31648c89996b3836c5597a2bce95042b450567325852140c2124389860bf87b44c7103132416659dd51d23083cce91e46382ce618e25eb0a5a85e4ad4d4186b38c28b396a8787495b13f5cc31cb997d59c30d5f32414e6185f4c30790e25a8db23c30cb30a7324324639d29b86146157510f2be26ec59671ac15e4b96604a2c28783c96a4798617a10f2f5851672e4db1752c626ec296731d412542ea0b330c638cb20425cd1029cb50812557d05a8e2ba83218b0d15dc658c75d46104dd7731ce90ba96329c156bb9962d42eabb98e3c86a0d79776accf9535d416ead8db316749130255130a359cc305a9d2254519929d8186c5ace39e899754cc30c658db4d5a10b3a46226a38878baa4656cbd8ab73c65865ace2ea1864a97a095324e951d770c5a261d515b7d5770d5a82c5aea9b8356d09775d489ac62ce097255ab1d29db0a07489533ec58c5ace1d2ca855843cc71922dce92cebb837d774edcf0ab26e17a8993b03d956505670c913731ce96ac2464ec7488a1b69bac60c217731c7919211e37c2a6559b62462acbb99621e58cc70e9324455d489554e1))
(br 228
(br 60
(k 8 14 0x6142b49a9856a435212ace8bab0a9b8d2a7e2ce9d9352e42ce648649d236c55c694aaaf61365a9aa0c7141325752aa4d426d3b292504bf19623e59cad3541965b89b15a5a98619634a18b6855505fa1ea085f9966a8524d515328e2feaf9963a4b544c2d4ba972b684d4951376943bcaf97d0d523ed2b0a17326ed2b3a0e76942bc6753b3256d0694955d45d5352225cab20db1924a86959d4d46956d05ed7329a648b526ec2854ccb0ba3a41d2d096aaaa622822222fea68e90c7215a526a16d030cdb28474a6ed489b843d415b58b032d415b5670be97f13f62da97957506f4bbacea08a098b4dc0c74dc17f5353730c95282d286184c559325356745d459c9185357d15931d37254262a699d1d2648638c92144ecb5614e1)
(br 48
(k 7 13 0x6143ad8907498e35457ccb2d43542d575312564a12625b5950e14d43286a935235e116d1671d25b5a906533aac84dd591de5b5853244ec12ad48a49c2ba8255a90ad524123524e092a70b2a0e1144508a393729a6249d9611d46245c96ac2afa0d11d2ca9891895b555043d8b19d6f4af9895d42ce5d5c55b444cd518955541)
(k 9 17 0x5b59530a16eaa8919de648b50ac9929a8a386596e262196a39de2b29a8569590c93a468ada1551426a8b50a303557b5b45ec9891a5f8a11d26482fd7b1de68a765789d8b72a69d94119221c51ada1924ecef064ada4686a8508ce8a14ecb7654325311312ea36d350bd9aa0752fc658a112a6486491a4d55930c2826582a8504aa996b6865ab2af85ecad0a1354554a09965b81a4b317e3a45091a2aa9a89a9a92da4c4b544c1755b49a96a16a4c85e94228257caa82c93110a554bf0bf0bf5646512a08512a9894264851c32d410ba996649551555ed6d344eb06495a28210a5056d1a5282ceaea11a0c3584c4afa2841d49885e88559c508e9325850c3192186292638c95b4624a105b4c351ca49412b4b50ad4d4e109a9892e4ac8a49376540cb284be8b9850a6ed2ab21425f413b215673242ce509492d4749c21420d51deac97b324708e9312ca8384b52e5850192d2a9ac2a6217234a38432cb92341d46a9422be4dc4c4b3b4264870a82ce8624145612ce5c97d2823541862e4355a5284beab20acafa779a232a09f6748f88fb0a59d5932419526a759922d4a0a620b09755f40c3284aba6e43cb91442e4688c36945d415651986a085d4a10c359c748ce8e930a9894132413e388c90c32e4b5384950bf32a3446a87084690a28e6ab4a31232857d472624eca48e12d443c6959d18b5d4af8ceae62ce674ba8d56844d5311d2648226c690f34430cc90e11925a85a8a9a1e0e2344c30d13167586895e0d12145a9c221e31675992baa82b68344684c94ec5b51300ba5f99236d9d0c93a53155431)))
(br 60
(br 240
(k 8 18 0x9535432460c748db0cb0aa8fe4cca093643d130d217e2aa282555134cc8790e2aa504878d49c14ec6395e6a8578658d28a9b426aa265a848d332aa5048f90f08d55cbf1b66a82fe209aa1aa64aea15a9a8b530d6d1410baada5a86507496ad28d291325405d44cb6b3a22656a6a5c85a89a8bab3a26ab985dd754dda102092a2269a84a96d1335cc0352844786d9723245dcc7255375d5a913b2ea5b45aaf205dd5331c9a8ba861a269993b684bcaaa7086a54d0898bc96f2fe6da6e352ab8c185bda136d234d438541055c952da265a52d41d20c74442d4e9385a1555311351a90b95b57506198b5b4e097935559)
(k 9 16 0x354342525552820752dcad1752f2524b55b461415e694d50d52aa618748bc9aa5a843cd536d6d4ec34205f90f505c113329254c26c57a82d09aa147695790d2b8209b3544ecaa985525a11932eabc96ab6a261755e40e9505c16145e56d175036d854ec950e2a82b6935684b909aaf26945b44a8c296a5f49a955705311751aa09b3544a9352ea194c915f5b55917d02544dd4d695c116a04aa1e2d5110c3095445931332c65b57513b18e74aaad08684c90a9a826383b6aaa6eba818636c6392ae0a9a2aa4dc4dc16a7499f50442b82e28429a12eae8b0a34a061a9a4a885615593844d41c244cac8b95d4950a38a1254a49a50a12925aafa1592620e74ec9baf62d5c10e969438abe9c21723a55f61434a2be9d9f12925aadad485c8b699216a44c5c8e17144ec4a8b5354674e086b5d138abc85b4b5262d49a14d44d4276569355e42b62b65e5753859d0cd887aee57ce10b94ec38416a3a4b94eda16142d49a89d9352bed0ada30a9885b4336b6a1e64ab2fa89d811351c9f9724ed7957c5e55926228e4ec4ec9f9ce13f57cb55b44c45e4989c21724ed6d48c6744a9310c29862ee639c2095355594dda513106a53b226385c52d42a6d49c13546845c8e2ada384b59772ce18e5a86590a708276b39773a4b90bbba614d74c429c266d310b39c2af844cb51aab6b820b90b944d5f074ab62ee8984a8b559c31c8538459c6a91f1d2b6b52c282e5a15d5410a4811489675d134a38411130c70b5a694e0af22664d42eabb8ddaa6186c58c5a662eab18bba6a7086743064aa22324748db3853b684113384c382d428ca98c7385d53a434a5aa22d080d44ab3a1c24ed1170531555f9))
(k 9 16 0x2551309534a6a82d5134d412abe8759921aa226568d2ba84a93704dca39aa5546596e8984dcaa96e5853b0b51929a85b93519275b2a18634464868a761aa344648448429a21d664946ba8aa8d50ef192234c30c4aaa3245a899aea7597e1412f4234aa9aa1aa6884496a898898b53a56d03a4d6895325950ad4d4aa86588d26a5aa6226e15617a0c325c5594e2c6658a136c1332acb198e748cea26aa8449a50aaaeed08d0ada1422aac4a9226ed4aea0ad937674a12aa9a8ba8a70c32840a35d4c3226568e92d4e1135074b2a0eb4c4952da648b681a4a12da618af35470ab20b6ba24dd9d29219d30a30e57d6d565c1061ada1897454916d584e096a064b2a615591724c4c494232a584625d903256d02ad8373ce1674c6812a3859d5259519f18b1d658c3ad6d6ecd789562467417b5dcc1b3a70aeae88714e17055502f4e12da5a8b6aead483847456d6147144c41d25b97215a534428639d27082d4e91aab6b0ae08898e15d46145d45a8d56f4b6b12113059cc318e4a856cc73a4e13125b5851aad4a8204ecb56544a8b09aa554e90c94ec5a8619aa5549aac252438aa49c22c61aa4d43acb55b44d4b90a312a2d4e162498b06352554ce83543a5a92dc2357b1c2ca870a6a8989b94706494137ab68de949674254b6b526185b58907496ad49553845841b69a97d1c25b5a944d7501d29b8d5704b6b2a26a5f46a96d6a55978461))))))
(br 112
(br 103
(k 9 14 0x6bcab92ab08b995f5b456c1a956cc348cbc96d2bea382cd6d0615b15858b50412aa9812ad89895dd475546bcb597b2b628eaa9571892da282b1a46a485dcb48bd986a395f08b15e58c2b661a8e186988a3ada91866523047b9e61a46d7891b3661c12ad898757d3b12316d51c2c6d89614ec4eca1088a763caaa0c322c66c1e4aa9869daae0f656c2e48b18715e39e2bcaf865ce7b8ac3a7658c312c5aea4a89195b08b4eca318b2c62bc5c8c59750854eca11e54159c13b6c5630c2ad6316b78b0ada11b58d75312a0812aa093b7243cb0e6040e26188d046b122b4c0ada2a611a20c57af65386057514e508388ad12a2854148c1b546da32c2b480deb1b625a4c38d8aeaaaa7a2aa5ccaf89a8bc9554ec4693d2822aa57ca08aaab6ba8aa2a657c54d4114156d630988ba95f4d4428cc8bb8856c54154c554a08555411a5664b68aa94e558cf90f282ada8e0f612ad888507b4453b1e433651c4fada54c17523d871722be5983095a21462cad94230eb0a8230e57d7346d13)
(br 97
(br 158
(k 8 13 0x32aa38d09b14ec5b57551c9d89dac6af9810e91895d455ca38d8abeaab4a1475d4458b18f24ece91636c4c48b69635d55f23628e57b363161d29d858c79554c0b0e2c2b48ba98567c6f8cdade57c7108d12ac397527c4db6213e4a8e21883a9725a45d4a103a51b6146158915a2da62cb1aea3082aa4d98b5d46a46148f14726ce90b1aea508f2a082cc5090e18e18558c1856d2d2b782c89b2dea391e09b146b7b0e3125d55f0508f6bf81849a95a284b095e91818934ecf8df62cafaea5a40d6c5afe1472be655755bc37c5d4ca8c20df2de3d86f8623a5b103d941342ba8e91e5630e92bd37)
(br 116
(k 8 14 0x1491672da25477116126468a49792da47a764d55f047a765cd530710499be22c590a31c43091e0c209556c792bc3c8772bc47856caf1bcaf91a9d89886fa76a98ba8af09d8de37c1e44695ecc9894cc0e254c1c53b6646144eda11a14cc792855509dace10e23c46ada0bbb62ba8c295e0f24ec67d856655551c36a5b427c950a20951c46d08b2a61c4b68b2e482361cc458af1649509d91658c5bd1b1c5b116d08f6145691a13e2de8d96309510e578aa88db0a4682a8af27646c8f11327646d5f1845d4a486d2846d451cafb0a1c166c382c2b0ead85bd854c44cd731855547245c88f352b68f2a082eebaaf626212a5ec50aee3c85bcab0a99563cb162a62debbab60df56d63055aee0952ad8b17756caf08d08f24c15b2aebe91e0eebc8f22b637c37c9361c1dc5f456d77234af4ed37)
(k 9 14 0x812b42bd0f2e616146d4105095eaa8b0963163504584a08ad2bc5051b147236ad92a11e2daa3898b621472b64aa223c8568792c62828d95f21c11ead96d1471475b50f1535cc285550a12aaa485dca150458452473cd796151c2e54158c4dc9ba8e505850af18ab08a0923142a48d8879555770a99854dc2ad4113326eaa96162c51c65d496049505c91e1724dd7912a0755e44095a28e28e5bcb6a821d69b846d6d57cb303ca6e50465c4aa925085e87918b2ee50851ca123c2845bcbb8e25983b84d8c24aaaa43aea08b21c2846b21cb1b465ed812da918bb96d5a42bcab2bd6b2b611e2557b48c22c9185d56b21c5eca143d490b6a8e46d5f0bdaeaab8b18ba9892d29982557751d550b32ea04311a3895a2e430e87848d8b5bcb18af2be4a85783891651a8208f14215f604bbaea2eab6a8e18b2ea58ca150451d111e418a1e45095e2c24a867dc536215aa09551cf2aa5a5112c24788d87957d3b59c51c43c5b88f2fe5bd6b2a633eb4867c8b09b0a3b6238823c9522c51d7f555ab15b11115a9d86b1412ae4ec8b0ab2223cb0e0c522c314aa83c8f2c0a8e1ac8f03c91e26c437145558915f15521e2d6afa8e282554afb122aaa991638911050821ea3b0a4d47122cad66465c5b5af04d8d4b122b5470ad5055f46c2da9a8b584db362ee336c2aaa34abea8e146332aaa922664d57319b23655ca9abe2da33e306d7a8e5ccb395705caeeb583890f1bea985cabea0810c9b1565ed375d513)))
(k 9 15 0xaa8baa6e4ec4f93f13b1472542ee3c89a9330794ece9554af05549b45c5549f09b13ea993b1550791bc0a74dd3b1ec3caaa2b69b95f15f54c930590e24f9d213b2cd6707921e519be15351c998bba7612a12aa989f4dcb7057cab07b2dd132c21774dc44d4727ec484a8af95515c4dc7b09554d75050aaa4ec9f9467598a38ae6d88ad04f8e22a86289d95a578bc8b30af3156113146c585550c50ad2cc58d312aa18158c8dac24a84a8851e427e5998b0a49664a9312aa4381c4b309f2b42da2da5caf22da598c08b33165689193f2e6629462c23ac27e16ea99d66289b858d5f38cc09662c660549254316362bbb0a2a6d0aaaba85c8599461664385992e2ac1466285195a2acdf07b27628c1fcab38c18b57c952dd6709d8de22e4d89d89724c4eca70f612e2763f84ba7e5583d84fc952bea089faa65b84dc7915707962d530ab51c1cc57d8b2d69f8afa362a651c8d9364f829c2bc771062482bc77018a1e57c9b0418924f90a1461565388d93e0764d8e212630a418a31b41b4afb021262344f84f90630a538c28c298156c9b13b0ab57cc385acc5b922764da82b6826c4f8de28d551e4df04dc3792a5b85b93b1fc2ac9da7e19316426c850c2a8220c6d2bcf33a4c90a98afa92c08628c384dc795d5551552bc8daee28226eaa8baa92b18389114c42eeaa85ad410d2a82bb83caaa999632be13e26c24c7955c5b426c5d5411e426d3117335661c555755dcb1aa615358c56c694ab5dd3705784f953156bb9635051b3a44cc2bc91a82b38a983d95b01ec9b23d9f15b61c67d6703d91e2556f03c8f657a4616d5042eaa095358d1b1895a454c505634dc58c48c54d635d55f4f4c7)))
(br 152
(k 9 15 0x5fa763a44ecc18619d2aa85bc6657f554bb93b4cc9b821c749929f860c66463afe99857aee58c64c3a5a72c69d8898619d25dc5c42fd771775e53b13b60d570e717e0bf95e739d29f98a4f42765ace92ce38c1929d9ce2fc25423e5b8af13e619671770aa9d2a989f37c26c3acaba262fc9b09b3a5530af1369d84d83a4af4ed7739cc50618ab2365b8eb0e927a4d98e18a08d21cc38af18a9d99ecb8125850d08e09c95a5852f23c89f84d84098ac18711362bc9f99232c628a0b3e0f238946042aa64ec63d571e4346b49021875047144c2fc204ad1412bc196438e72dc628a08e22e4314c359dc515318e3146181e4c513b3240f29d873aae61b0e0d293b694795c4cab92099b5654c7968430c31c796645c46185b8bd684890e499246aaa06844fb264eca998364de11e4e499210e5f83c8b70e22764698623e3569998ea09d2b684f89193b26e5c84ed552a64dc9b0cf0c52e43a42ae8b93b1566f9363ad8713b05b93b26d55246b18ab98513b6c45545ba2226e60d6313b30e58c9b9d2618918d88468b730c27644cdf09932c9b5551b02dc61aaa998678b399230d3b08d186918156bb9d24ec234c30c344d372bd7b0e91ce0659368b9831c51d2c3aaa0e28e966434289b622de63c8b5545fd8754c1861866589b4f4c1a4634a68431e5acaf6c455d991bb19233d870c99875dc2fc1bec39d2ab9ce19e91a760c50af5cce90e917339cc94fc39c68462cbd95e4ec4389d89d95e22cc308b172a99d20579866f81e5b1315134dd35)
(br 92
(k 9 15 0x870c72ec8f8354bf30a505b51aa1aa4593f1be46d674ec35433c6593b0cf165630e931d3d0bb19e58c9d8a99961c632c8b1532828da2623e2be5f94127628c0591e4d51af58c9993f282b3858da32c231cc58584a08d558cb30d559d3d0bf19227c639d2b682c63d92a0d544d3b0b196659d3d17e2223555f0c4ac62e8d293d17b2ce27a5ccaf9d247db511314157c4ece91772f6b3b0a3c83553d2ce18516427c6a82c9922fce90592eeb38a0a3e1d2568f2b684a8afa260d54f459d5f2c29d84384ecd52fc164c4a7a27ab0adab491a0599470b34ec45b024c8ba839c1ecaf2344589315630ce91e41ce2ce67a8e0af39d3f0e71d2302b09694ec15ea39372761ec9f9d64a851ceb0e94eca30af2ee1168795f0af2ea37d371694cc26ebbaa61ce33c57a768998a27a2fc2541ec31189604afaea0af51ca9862a1e28eb482cd3d57c998998bf0c2b5e2ccbc9aa0ba62a6e1d22ccaf83c942a0a261d217e0f274a8257c5d557043cdf1aa57c8f1663a53d03c8cd887605750b34f474a8eb686291317e1ce1aa918618d7a6e48d5f4f418621cdf15f079284d5074b626284391332c57c618e715f15f21d9b2fa12a91b02a38c493d2c20f23a56d142a0ac60e718757c5c45a459af69e86055f3a4d510f282234af98114611a0fe2e8870af23cc58e93556d027a439aaaf88f11b15b61cb195f37cc30b6b4e2daaf8991461d2b098a0af35427a6aabe2f23a4ab9615b4bf4ec9b0a99472bed78b30449730c2ba90e11f5d4c39461165fc3097e3a430c5e43c8c5862af230ec086a4c55cd750c30d54dc8b54c9981e58756c2fea9abe1aa3146798118157c65a8e8983085d0950ba0bac384aae60c92556109557d81181264eb06795a0f2bc8b697927a6a857c9bb5234ebc9d21160625789f923605614ed35)
(br 42
(br 137
(k 9 19 0x6253d26e5243a42c6658cf5549b96e09932c9b0264cb55443caa99e9a870589199264c50895a426c1865b93543c43c0d543d3d4d59b0e75f4b9839d4731438a3cad230e17926d472a64d46653b57d8109a889102618bd99e2924f4d514731418abd96b4d4a999e3ac718a99be2dc5d8bd13507126c59cad18a6182253d3550f1355cc15a5789b19b2762ee4eca9af6618619762f5370b38e92dd410a3aea1c51475d4357944eca483ca825685fd990b35d53d04789d96667861ace4a8234df3a454cc557da904d81dcad1552824d5751892c25d4b333c55457cb9aea1669e96932c3025a48f05b8b35d4930604b4b5e479366a9122aa5d40b24684395f5d4cb044aaa66c739870895d5351697145d45558933238865ac24085a438a8e4ecc5021c7130c30c389aa3143088d3a41165d4c5023c62aea61823c3b986569be08f2b42b44489a91e29d7518a678199554df2e611626d5f177136a09862dc5d9d20af0ad30c8b0cf1760872b4c323c2bc4d4e324c2ae57cd1887a6a478afaf24f8a08739d257c66cc09495e49b3545d422d5f05918a5549b0d55a4cb1e56d)
(k 9 17 0x2646a4c08c09322240e2c09664d8d48ca95e60457c504af5b4e90790e73a5670791363a45990e6a8b68b32f22daaa89515b1794dcaf8aa9372c25259507b57ca989314e28c7909b3424683c90e33244ada0e714957c9b604e917b59cc90448d510f2642ccad2229e8b392a6783a4990b69553a4738f21ce4a828c792c259c4a8812bcc5037d3d26c1aa9e85998b26e5e4ad4d4b385549b91a1372bc6f837da92aa5e5874d4e907494123c878952dc2545184dd872aa7498a17927a749491a706f715670d50e2a9279426d793a58157c2b411a9b91f2fe5cdb51372beba85b8a095ab387498a1d5141694e9067a8e525752540c533c524c925411f32495147276449d2ca8ba8e916e1751e57b34a1125ed954f416e3a5470e93141d2a4abe54c59d3b17b4f58158c18726cdf18a2aa65832c810ad0e2204a30478afa3e5686f8cb08b314a31e426a438568f226c895d40d64583549b13521c8f1020cf15e13b4d44d90e5a4892cc26c26c2ae4d84daea30e57dc13166a91e3ca7a27a312468a30c90e211a16e458c71e4ad09711a5985a5471c54ecc559c11218541069599225550aa91247d7308b2362344ec468d6af81beaa85dabe392a092e0c2392a08a4abe6049b1c42aa28223daf1bc6645048d18a276282a3936cd8171234df4ec8fb0e13661ce7087047a764986288f22c51c9b57c28d731e4e95b4c308919603b936648aa95f32c87026d7516d1475d4b3324618619961326293d28c31c264c50a49325843aa2f4496a4c9254eb))
(k 9 17 0x28e0eb4cc57c75a8e4fc1d2648d54ecb706a8c917b2be61a8e2ea30630c91ac621e57d135242fa738a4abe2c6524324af5ed3b26c1132bef29755e43ac89889175325614d41ce3f8b702cd614f4cf1411920748b23f8ad1e423cb7354584748215671d23c98a17e0790852c25797e6f8224df21e34eaf8af18328cc906b10e0e71bed78f215f39c39c893a427a3c8388664b48f22c8cc912d397e6a9360792be478810712cc62caa8791664482763c99e5f83f8bc96e11e2ac7135446c3c85b83faaa4488b32c33c07f57d1b1ce598678712fc5b89e85a4aaa8e2ee3c8fe4d459cb732c2fc659be4386a8b70b733c6582b4cf0cf51c5f8a39963f95e09d87339c6590228c1ce578931463c8205355ccc50b30f22be2d254d7f2d254c23caf8ded78bf9d2292aa8f20de2dc1bc388752cc2becc96914955459224d517a06a8af96e3c8b2658738ab3149b44c15f136438b732c2bcc71470a72fcc513b27e64810eaf99616626cc913f147204c55d4eb1830c197e204448568890b257c408c95d4224e930c33c3a4d51fc35421c23ce90af9d24483c99613b2663c8892fcc32dc32c21c33caf1fc33d691890cf1966042bc4395f1fc54d355d4b491216e74816eba8ad33c13e21cb70a48e64985b95e6a8af8b732c17e32c8730c43caf8a9b1615f5d57915f3a4aaa6a3ca260b70b732575199204eb06f8af2ea6481968986ab0230261aea0b2184898c33a4b49120ab9ce54cb48cd9b5292aa8cdabe6a8a097616e0bf9aaaaa8e1aaa994132c2a62eaaa94144c2aabf899aa65f82114108b28c8995a19b266a48afb02749862262fc1dc28c60553282648bf3a41640b244a262a61dce93553b1e49b0b56d)))))))))))
(br 186
(br 102
(br 182
(br 145
(br 153
(k 8 14 0x392b08bd04d98a2f6b3ad2d68b4a9a2d21825a44d8e48c5204c4b5aaa82acbd17713604daeec78c96b4bf06589b2f46b57731c17a7789b18a61aa63162d254d551af54cc58ea5a4555672c216f54d5b15308926c5996a2d2628618b303a93677a8ed69521bf6e4c8840862d672a4abb1260c09b64463ccb6bc64415687b1ec5831c65b1edd84d84d9de1022a4bf09b17e61992a982ee5f8c72dea9ab61692ce578f31551d216f26cef18a3565ecb30c51364798617a2d43c8314792aa2d48132d470c92d25554d7543a409b3547788891e17f26c618ef3a5b91e4ce80f2e8851b76dcace2a62ce7785497e1de1de638bf3a4c90609121d4304850c315e5a96616b65c7458933e3065ec625672ae67ca31af54c3a2ce9ad31a7257f55549)
(k 9 16 0x9b3c45dc665bf5545a86ed7719b2f64d9920db17633c7f17b2cc77ace14e23e59cbf8ca98965c9d08307917e3f8f12940f2528598a7384b51551661665a84597e548bf91f32e4dac60a90a533c5ec9b2fc5dd7f026c599523a8851021811fc549125a81fca70459525f8cb1531d15dc9b1e432c27c5d82051f32c9b08f2cc6bcbf98678831c9b06b2fccb8618bf29c26c6197633cc955c644aa8f10cb062996578204c51662a4cf2d436c658af0af0ca9865983f8c532c2cc6299e5aac619f33c33c598629b630d635ec2fe3f9965388f0789964f8548c528c30c2a6618f23249b04d91b6643c4cb2f6598659e61726d8598b908131456c3c8b31925485e999152bd8bd8db524cf55c2ac192645953bc6655b03c8c954cd69861af30d990c32cd9b2b611e55477af64d8ad8538b918aca99e0510f25549b18a6da1e09f18f2bc4d902186548619f219e2ee215ab6645ccc78578df84db9ac7b76136ef8cc9ad5fc186ef9cd67c30cbf8cb18f735771891ab392d6b2eaa8bd80fe43b562bc63cccb3e136b199609f314cf0abbb617a2ad9f36c6646289b35a61a3e1971b95ecc7bb61dd6aca998f6fc1e4f909b18aca86eccfbb670cca9bf392d6b3a19e03daf6579de36c618cb0dfaf658cb30c52ad675a5470b515204d96a6183f9aaa3ac662439ab797f19163d530a9ac6afb322c616354d9962c16a4f851d9930c6bd530b562cbd1911b91e4f90d790f2fe16acfac6a485a8ab0cc8f916adc94a28c18eb19523c5670ea8810c32f42d4a93123e5675a53d))
(br 120
(k 9 16 0x173068b2a5b84f87598b5cd530adb7e60c6a9530b72d56909f2a6af829c7904fa3e59c4787596644821d7b5eceb0eb5cc55d6b664115ad2cc1aa4482ac81214d68b532c7f0759662d63ac7f01fc54c5bad23490a204cb2f416675855af617a2accb08794a2a64296e68a8e0856645e84fabe0a7166449671532f4b74f41532be44b322049b11716347c35411e10a59a1e32caaa8e5b85bcaa9360c31bf554c49368797354c2d45ad0f4fc19b21ea3af61af51d73067a8e47d6b0718cf0852fc5b84496a878dfaaaa98b5a7e3fa9215329454c8516e17b0cf136cd8bd8a754c0fe2dca7136345912144e85ec69294bd03d936294294d103d9777546888f07b26c852042c6336de969214448d56b42242259b0cf5ed491773122d654cbb8c4b36a48bd35a5aa860a99564082c85a46186191e558b48abbaa196cc93e2948151c62422d5315329415b29a578559760e65f9024fa7e047a8e4fc57902214518a5344c5)
(br 135
(br 164
(k 8 11 0x2dc439121e1214309c211240860860953304bc93613e136609664284db3a59c598c121459d6b224224b53243a42dc4d912204a50890bf2142dc2ac5b97e2149d0a395329c54c9f16b2a64796a16738c5b8bf0b70b72fce92944cc6acbd8cda7aa38bda5ed99a72f65fc2d599064b7e35e47dcd66c304674cd90abcaa64d84f8bda8e2d6bb8b58d7af60a530d9b54cef1e427cbb84faa6193332529c20ccb7ea9af60e8b3a529993126e4674c49b927410e5b912b586e4d68f22042dc892d555)
(k 9 17 0x13697826d9932a0e96644083a2d7b3262c7973413663d8b645530aaa5e08132404d90a97902b4baa13a302449f2a6847c896b45a5d51a2b18d683c9b6b987582dceb6b41e4db60c2d462ab635a6a4b485a87966c47c74b226055318f0db58c6e4d69776ac35675ae616a3155b08f1661af26cbb9d21368f83c98acdb321a21a2e483159935ad285c86090a18a40ad205990a408b4b5a648165992d595036c3159b19b6acbbb32ad98f03acd5b5ec79bb2b61366741f2c0bca136748c89996bc8fb363326457754c16e30cdb11f35a75ae60c96a447db914d64418aadb32332aa82f5550af315695edbf04f8ab1d45a83ad5309d58c3ad831695ec2dc57ab6378a98cc9d60c52ad9b1b613aad8b49995ec5917b33656d1f0b4862902d682cc8175415e289a2428214d299958c16acdab61af66c55dbb2b6a98774f09d55a46085ab323e57b26d79023c448b231429c6288947c14adc93acc8850c511234455aee15e0f2528b515640833cb50dcb32aa8c92f413e6d8cf1865dcf95ad4704bcb597a25e2f4815545ec19b5dc9b0bd5edad0bd59d471770ab16a28c30cbd6b414613a5597ac58c785e8b490a2d4629556b43222d46497a2058b26d530ce8b318ab48bdace1813223025a826c855a4bd1690ef5ec5a59b3166242ac6198b2eec8902a985bab60895a4748bd534312408c79ab0c1322a997a0bd22569555d516909d15631452aaa1de2ad473453319909d6b436cf905e9d629c17a7596e146ad84297610220cdb0e310636c9f1530852dcbf5a40ea21462b7a384ab08f18b0cc9c6b58fe1566282c8612c65b96a06a9532945ab323322ec5b93a25e6b4a707084798a4085ab3255854d991024f856cbf176314f91e416b4bcbd0a7146a982c93e0f61469789f204225993253f))
(br 100
(k 8 15 0x16b674598a755daf6654729a39215327c6a8b5316cca7e2a6a18a385994d55ca9810aca8b233240a7e1026454375435a9f8d684293ea384f9ad182a183d89f9432ed2f08554cbd0af085112598a705ab0254ccaa8617b50c3c2a190a60827cc13a54905ec6b2d6538bd97e10e599521a10b51125e88128ed68304152cdbe22d5b9030912e8a92152c885a830d470b566c6aaaeccaaa07f2d44d85990a13e39aa982d459066d791632a6d7936428598bc8a9b5e4d8a71154715317b51c5ec9b4bd9904db320891d409f54cb92d48109b09f0a19662ac9b2041a8a69430ab93e5984d9562c82a62c9025f889215d509b09b2d43e87504f96614726c598ab1643e8a693f09f50c26d47224852f409b51c9f96a3aa3a952b48c88b49022a45a54d0d551c1024fa7e0eb4fc26c54ad2d684d93f0ad8d551c61ad254c3ad2f6655f)
(br 95
(k 8 15 0x5499e18319e66d631ab5ad1f25e2f6a9a9209f45c224408c10c325e549463560b56ac6aca552463cd5b223086accdb5a19b535495fc63c59d492de31eac9a11a135abf8b7b22a9a660452a4448408d131416e6897317a42875845d8b47c1e675b2e29a54d8315313e3544295616e54c7799618a5d87998318b54d5b4fc35e55d531534bc618c5aee1b3366c48ef63c30cdf54ca683a8bd5544fcab98b55c9f87783c936c79772cea9862aaa40baa08f18a59d5315208122454ca9555ad02bc8f1d44485790a68a6619b55c624c1a7e56d3d5a40b355c5a52f0dfaae59d174f45cca996b17616a3ad5b05a8b9156bc8bcad259ccb4fd5f)
(k 9 19 0x1795ed4318a2f65482f4cb1475ec6a8bd8735a51732f6dfa8e07f51d53315690c48f631466c4d86f9860c52bc6f847986b4af60fe37c5fd7b54c2743f84d953294629960c32a64083097a2a5910548ea4f8a48c135533054b1e54cb4819e63ca92f5a10f91b518f754896241dca99691123425a4796b46945bc3094a2ae09f175b91e455c624d682eb72b48a5052baa664892a4624ab8ccbaa07f55c54b721b91961beea8f2b49f205934ab4843867aae0c326d69224bd51c5a4308c48dc8795a5d5153097ad216ea997a4480ba4d88f1661364483c98a54b5a99832d8902a97309f15645baa0ab5a48f31427c28eb998adc8bd112408cc852b122c6744890cd9831363c8751022a41522ddaf224bbb726b5492d46443e44294a1be4fb322f4d682f4ab5a41aa2e5631ad60c9b0cfa36b38314b94fc28e2cc4d9f25dc3142e53f1364f8c32a40c35e42d2bc8c52ce6fa8ead8678df55466c3365ac7197333d991963364d85ca7eab85b8cb13ea98718bb1962cd2f0448c78c2204bd0893021365e9521dd684d684db021565b8bb0ab33c2246797a7c8d583c8cdad20d1b7ecdb230085c8a97e4644b48bcb6a6b5e116736ae48224bd6a437ecdb122a62e581755430850c322426c66c590dc8f2214e907496e0b32f43a4c326c89664665671992041864484f885205d51d51993aa2cc4db5e336a19672a53d2d55f))))))
(br 177
(br 161
(k 8 14 0x9506d92aa4835a97977312b4b6a2f62f2d6aaa0539b6b498a1e60bb3cc6b4b722e172bb8f617166cda9aa2f60955845a5b56b52f05dc7b33c31eb9a2e31e35433d892ee7986858f03db5631667b5a978daad62fa3423429783d9e60f6678678f2a2e2f679b12ea86c4cf2f25a5ad1b15259b5543023365ea5e354322b49f219b5a5ad19127ab8abe5a85a54731e28e35ec799e0c72ce55ccf28e19e5541bcf32bd9b0cf05a4830ea92a2926b5551552a59b33c9b8f619eafaee0b33cc438319be2aa578c71692dcd50bdae65a4aa8438c715e1725b8bd9360f66797a19e538d787b14e05eb56b493616a5d866d695edad4bcc90bb1660a51ecc75ec524b50bb166758c56ac3364bc6126c538639af1a235eb88a7057a8e4bc4bc9b2f5691ab1ab1715a5af0c72f45396e12a14e6386384a8c70953157b1b52aa5ab5a1696d4af8d799b7341ecc55c42f6b999b524cf0bd9aa19e5e92f4f4f1)
(br 158
(k 8 15 0x63d5508917e554f91471f26181b626d4743c5f9550dab06186a3a6e2ce548418bf3e418e9186196a5a4aab36cb8748bf0bd1372fd5515318330c9794743c1e426ea996a25e48cbf12317eaa95225e23c354953c42545a92f28448ca39e237ca399b2461d351d0f0d0a465f98618f48c60d372aa6a8a39553e46447899b1833169b92317f555531a315362d2f26d7b0aa96a3a443c5f8b52cc2542fc789663a4b7068d994bcb88a39aa54ca10bf0eb2465ed550c32cc50868d2f16e5a9523320a3bbacc9713541965ed233e42aabf8ccb460b568daf3062febda5e2fe2fed88aab22a9936af89785089b30caa8644a92d2186228a504daa65249785394913625e524a98f6cd96a9b85a97b0b5524524bd98f023daf51cb39971675bc31ccf7559b09b08f30c5bca719633d5348ce1)
(br 155
(k 8 15 0x54cca862d891c257dcd1ab65daf0db5e4372bc89b5ec9f86ac6da8e62957189050bbad797954c2a6c4b16da832ee6ba628e30ca9b5e39ac58bd8c1b321b951c6ad536b5791f465c54c16ea3b2e315ad1915c42dc6292317e0956b42dcc52d5a50a99a26b4b8af6b08788a11cd0d3b165e5a50f131465db52dc3ac6d8e91ad1692545bd2f2a6c58c52f2708619790c536ccdabeac83a6d19425e43525e59b1796d49b1af0508b5312cd93628e5dc619d636d970c48e973c1d2c4b6a1d63e96e0f62466bcbc93612a1363e84db6a618509b60e935e2fd772a660cb75ec356da83e8bd92a6484a96a70a921a52f6c1865d831695edad1834bc5ed7d18d169356356e78d5b2ed686ad7d3a26b57b5dc1236ac6daf66946ad9766c6e436a97b3266c2f2d5b5aaf8cc9173625ec6345ec2d58d45cbcb56332b486d5696b5891cf17b0c198662b5a1996b4d5991362af8bb8e7b6e6b58954d55)
(k 9 17 0x6bd7b6d5730b490f1e2da8c559c18932c62b6221e2f4e10c976d5511f11f0cd9e255d171862dc6788b96a5fb1208bb125a9522d65dc6bd53336bd85ed5316a70aaa0a12aeb58db1362d630cb705398916a618618538c32d4e11af2dd5343c6257315521e1b3376bba3e0f932ac4b2e32ed78bd8cab2ecf97f0b399e2a66acc69836bccf867a3e5fc17e31ccfaee30c30ccf65c2fccf85f84599e5a867a3ec49520b319e4a8369862d60f64a84ab9a5a8418a9083294294a116aaa8618c715e33cc9385235244bc12a3125a97e14e708734da97e5b8c55a410a3acab8b5314f107595b15b36cb743cafa7e02dceb584ad9675a433c978daad2bd87596916725416766cb9b565bcc53c4284bd830d1f56c312678b39b630c644daaf61865a9522b6186332b4ace5842bc618c916aa482d54915b5a5cd3842b6b4867ac262a4619b524da8d49b532247d7b0df0bd36c2d4c35e436ca49790bc936186598b092a7597b1975ac136bc8e911e2555b2dc56c36c61ae65e42556131433c5b83594e0a492a538b99426185249526c3326189b314e143c2f25b8cf0618cf5e51f57d47))))
(br 187
(br 164
(k 9 16 0xd7af656c284598bf2a4284598c93843a45a82a5b916abd813ea9959384a104a942c48ac8b5142cb84f864b2aa1a6e0e13125ed3705f9d2648d596b057a46bdb5ec384d8e116b2fe59866cce9971eca198907b5ed375f42faa18c699d5ecc48ad8376d793ebd8ad97b1b56ecbf0aab5e35e47caaaf65485a8cb385230a198d5547785f8ceaaa61cbeaf66483f8cf17b2a62f6618c4a4650c9b3c5570bf1d299b5ea995733619231d2327c6bd2f1af2aa2a6749562a65542fc6faae618ad85099d4442855319d654675551ec6ecab850b6a29a6d4635af1536ad5511f2aaadb12099b5e3a5d719d444ca8aab12cb85984ccad96b65c2cd891ec554b58aa87d54daf09d05525413ac497e7496e05092a2ce47cb5664aa85841f55326c2ac6194206a0c24a96a14a2f64d8a1555af03d84f98e37cb5085061254204a108110a1f4509be558558c72d65781ec9513a5b9d216aab9c21860f659d231ab0b3af6cd87487496e6655b51cab83248910628491ad607b274608554a51e45549f0b7324214304a5285533bd0f)
(br 155
(k 9 20 0x1970ef3063847359962ca397b0c59c23bc6457b54c0ceb62362d6b56bd874b163446b4bd97a2fec181a2bdb623566b58954c32ec59532f6b8aaa1533bc7083322559d1f40f6e787d3a4b704faa61530fa5e8d58f65b8dcb06aa84f98aad8a9854d557541af6c555322bda9a28632654ca19562863b62f4ecaaabd8aab161425ec67c29cccb626ac6fd936742f6d789f1566b45f8a71db30e509715ec1de285dd6ad9d54c6aca9874c76d47674b0af657cc518356465cb8875d7b312a9b160e4b2e2f662b5a694c48bdae2aa8c58dd8f61de67c1c61ec9f54c55af62f63ac27d530df33e5594e04d8e327c2ad9f25e3bd7b1d662cbd50db50e6b2e0c30ed8bd5ecab51c91b3a3323bd8b0cf97b2ad432be07b17aa1ac217b6d42dcef1432be3a63a6d6af62f435ed8ae2ce860ce9af66ad6154c6942245094317b2a46ecbdb4a34a70b5a33a695710bd89f1e2d6971315551f41913acd5aa60d5b4a625a362cc78d199118a3aaaaaf6a6ad22a6624bd862d530c19be31e644674675d36bc2f58b54d7b1912f6a6ad20d7af6b4a86074b524a8c556c1a2a18654b4a862a42f4d78e9694bd95b143315ad1435c42e26b57b54d610d2b163a4186508ab13e628c7850a22142a98cbad27082e49f1be5a54356533)
(br 161
(k 9 15 0x7590e5a4ab98a408a71363aa684be8a90490a2d692a09b2365482f4952059b06f9576d4d699b0bd5a489169057ad25bc3aa4a99e3d86094e3a418e3a8b512a5e9561b15f4d081f253ad23a4ab0b4956d68f20f61365a4bd066cdf46cb520c46cb4846d713425f4315ad6d4176634eaad246d9b062ad207931ab4b5e29c748bd2aca10a98cf19b36a17ad69532ce8d8a98694bd66cabad25aabe32257c2a62a63daaa548a98c70d8953554cf2665e827c6795319b19eaaa36d685ec31c5a99e2de51aaa4cd710cf0f60c7b42aabaa13e32266d5530eb88b8952ab83ac5d99b55c29d9119d32e634255911ec2f66742ed572548519b05ede10e4cdb5e0eb19f386bdbb631a3c268cdb99f67451d9b6bc7b6b42d45557b35a6440551ec951470f63e875114534ee84489575427c77895674675ad214bd051cda8eb316d799b27c36a4299e28e29cdf2be1b533abd9deb8ad264829ccf07b28ca995f0cf06299eab8b52a60c533ca346c694bd9cd02282a92ada8bda8e625d51af07510a5e85eda5255ad0a71a5254559a212a628508af37e57d715a4f1)
(k 8 16 0x2f4384ad98918a5a43242ad0f59c19256d7b18a6252354c17b2fc879552beb39612b2978a9865a4621e21ebd82f4e116e1560c93bc5b8f60f62dc5597abd8708519de658cc87b3156959c0df09f0f6579de17a708cf18323e3a4b718a878f156c6b4694cb8e10cb3bd2318f07b6943065598a156708ce8c515b6accd9de87ac231236263d7d2a62fa65c695690e119f356beb120df75c678d28d11f2a6b2210f2f43bdd518a1124da1e3ca648ea85e92a2a453956a685597d345b15ec1236c45656975460c6cccbbaa5ac2ae315d55ed0f1233e59d10f3620bda1e48db1745711a50c998331477ae233a6ad830bd64d713726c5b310f16b5a5971bb31e60cadb120cb694c799772c306d29b3171625b718f19362553734246b4860da518332e8796e3b63e276da51f1197695b15ec6945ecd2a1e778e7b122a61bb76d7b1bf6acc78d89a55bc43cdf315ad55547))))
(br 137
(br 180
(k 8 15 0x6193d1ad2ce63c7084d96135acba8e0c53e54d06299133a9b95b2ce35ab0aa61832a65ed372b61a2136628c88db9995e4b0b4a1a2664e11b962547191535952be25e0c9336d792f65454cdf2bea1818a5e57b5cd4d1af59c3329e95357cb09554bc665571572ce998978d7b0e59caf95750c324c897902dd0f3acaf84db362be3c4cb0d513655bf61732aacc8b997963cb389e96730c5cd890b53e5b90b5192b0a8ed98ad92f13d2f21ad554ce9672f2dc86b4b558418a38485306558d697931e336878d690f284559360c338427d5f16e64a8e28e57c36d832f60c1af66acc498d555ad4dc16151dad25e1b62ad5f2d635a6359b1f2a1b3e27a31e9b85f8ab3aa6254d0d125ea18a18ad97e7c9710a72864dc36aa1b1aa9854d576658b)
(k 9 18 0x7093e0136479869e89e93e1d6a196aaf822e51cc596a37830cb561c5fd7306596aafaaa04da7a2f66196b5543064f8c3152af97e2f61c6a9826cbdb06176af98632e5ec3558f09f6243124faa6352af9b69b8a386285ecb5a7aaf93e15f26c2bebd91e26e13760ca495326c9f30cf11430a199213e54cb557c57c156cf9571892be2c2d69672d5472f60b550cc6aa62f6a6aaa1862dc2d62dd552a65a8aab361e2c3826cf128454ca19569ea3631a224548608a932427ca1187054b365a94614660cab0c3336156e786fa860a937d896ac28cbd97e3065ed7f0c8b1e31e2e2c88e1196558619be1564184e8df2841be4d85796e648bf0ab1be2fc5b94712f17e61946d98c79830b8992bf8bf97e2fe558cd946c5816a70b9e35ad297b09f0bf2dc1424f8c3384c918ab9850d61060cb55854917b17b6ac5ed832feaa8b8aae9ba661473024f8599762ac2ec598ab53465c1795ad2f266bd8b5ae62e6a394d02258951cc596b1335ed550e92aa5249e94d08f624c1ab62c25341d659a7aaf8c588f1e21861f4c932262474863c63d4d6cd552bea996e2a61af524a686653d2f2ad8c395b55431e61d5355d890b915b3369e8cda5e54c17aa99a35355f1610619e2ca9bf19d61d4913d5fcb08df8f1142bc8ce8e92f2c88a4aaaa99330b756c13e6455355c352df9530bb4bd5f5ec9b0c30bd0eb09d5ad9915630c4da8e2f69b82544bcc49672f6aabaaa685bab655c75462cc689b555531ad5842ac61855c275996cd550a989d2acc094210a14e33c61981254c90350810c24a8c318d554b5524e11670c32d69984bd554dcaf95b2ae15b1bc428ad9362aa67a8e366535533150f))
(br 117
(k 9 17 0x52455cb5a8654c12ab085b8a904aa7e54ce152462ae62b62a656cb732e0892e6a4844aa616ead84aac27084a98a8785cc13650c4cd894dcb0ad217b4dcc89871e237d3d54c5acc495328627e16e87a7aad89b835abd86ddcd6253754c2f42f5ad0bd63c54cc4b0613e2f5714cc54cc785e9ad4bd4355454c17aa19e22664fcbf01c2645532ac954dc17aa997b3254d10f043ce15acbd94327c2d29b86db32c484398913327cf30f317b2864faa627a4ccc355d8b1612ae54ca182d5614fd5f09e9494fc1c29f94d070ae61472a64fa86a499213356c4fd612860ce96127d470a92c29f86b49f50c2aea1aa664ad225e25eb08b096e2f216ead8628559a25c56151c5855315b16e1bea9a7a5341c2b58ad9730a15ec65cbd936a392f1890a1385535250f0f316129a55c4cd472862d2bd8f629a524ad99715b2dc55cc50ccae656ccba8e2ae5a57b30c8793623c5f98f0e15a411e70870942e78bd8fe0b5384a91691c223c3e96e0c75a47098a27e27e5589fb1ea1aa629256c254c8ad212a18b2d53d095284644bc98aa9b121690a11fc71aa62d2a696f1695852f4dd9504f9365544bc25ec38daad29f859859ae6a38c58c5a6e28ece9796944bc9985ad2f04492ad6b4a54d550bd28e60d5f2dc2fea995701fd796d45e55551c584a4a5ebd82dc890592940f25b92a1125e84284aaaa2aa2a69b8f25581563d92a4bc2ad531491372ac5ea1e2141531863c92aaa9420a995627c6194226c4dcb31531534dd8b2f22d2aa9927082855309f92f0f6b49573243257316957c25eb4aaa13f54c5a45ea5e78a8626e30ca98bd8690b7214f10bdaa630cbf17b13317b51c6195634e5ecbf2545c43d8b883da6e61826ea19732aa3db5a1534dc0f623d3723e6193f664a131559)
(br 172
(br 120
(k 7 12 0x2aa1364dd5f10f4fcaf861953344a51552745245259d21427c27d5f25412a665551b5153555495ec3169b8ceab65e443cbd96925e4dd55694b70c704f8c32be9b9475a4bd8a3827cbb4dc678c355cc503d99e54c18a679464fc35a5ed9f17b5cc3365e9ad17b255b55a42ecbd8d555d43)
(br 100
(k 8 15 0x56cb581f4aa93e1861cc448b093e4a8b985da6e332aa844a924e9de1662d626e56cef255dd08798b0ce98b4dc21ea3ab621ea489996913eaa9de2a9363322543364bca98679332ae54d73525b5026d4718f54db55557b0b49122e60f626d713545e8ce9b515355c6b451d8b2d654c97b6a5ead235a525732140cbae2b4b6a5f57b0bd07b2255504497b4bc524bdaa62f41e4ab9810b995316c7b17a25e66ca9ad25249f2554304d97a1862aacc8bd0bda5e4a8ab821c9507d214bd14326e2f57115b2aacc93e2aabe39a16933604fabeab9aaa18a38afa8630d5b5c43025a4bda864a8b885c4bd5a5550a192a16950c50c8dae662c50d5b7342145eaf21692545eaaad6856c56d691b55ed47665a505eb5a0ab17ad690a10aea815646cbda862d24dd8b75433c2f5692664fc2f55b0c32d262c29c794ddad2545a5551530a330ce684aa7e15612aad84ab169b9556640b26049519d33242955524e1)
(k 9 15 0x1aa2745289551c28ea996e0f262827cc51731b551cc39970c794d3159f5ec28460c796953304daf6af81e4748f629c5e96950c29451c1ec4fa662d2a992a70813e9989b65c27d432be26630c1e5533843bc54c7f1a5176778c30c3314f30cc98a6d8cd8db186af861aa6ab851d4309b09f3ccef2a60d2ae26b42ed493bcc34cc18a248999571e42a6ab84e986cc9c25085586295560ca98c38aab0654c18a50ae66d82f4ccb3aad8558c19863549795362d694dc0c556d69099ab61564bc3325093e6289995b09f07930cc569435455cc325e16e30d830a154c6284a8c55a4ef0bb2e656d5f4dc0cb60c5e8c78dab3e6b57b17b36a28cb4b2e17ad28a998a99aaa5f8bd85e8a986d5972f22554718607b1865a4a9a8e18654d335545e52f5ec9b18b2b65ac3069992f19954c30cbca8ebd8aaabe09bb2ecead21822e46a82f4752245c45e844982aa89d0891a2528b490a1862f69792ad282144db2e2e2524266aa92a47cbcaf63c96e153155136bd843ab6a385557b09b66c54d5b30662caf8a4ad64f84f8c18f609b2d2bd83cb16a9827d555acb718318754c60d371532aaa4833265d555ed4730cef0bd10a09f5f4a517d2542a64dd9d5a41b6a394916b4bc4cdad0a554d55060cb72545ecb598b29c26c3d95e3c8978bd04f95e4a9420aaaa6142a49611534dc4dc99b164a8a99552942c24a8bd292429561a20ea5e8288aaaf60a2558685551e4950950f2448aa949284c33850f)))
(k 8 12 0xc4aae9b87355b4fc63ca1ac219243c5b8a143c30c5ba6e3cd372862c22553f2ac36a9b96a0bd50cc95a55307549532417a50826c953246d44a8c32ac62a6ea68a984d8db55c5a4eaa469e8d8830cab15332430cb52f430c37d53312748b0b063aa66475553143345690b593e3aa664a113d19966c619892d5571330ab26ea9854d376b460c998225336b58906193636d2f43d5514d0a9baa9e90f0254af28412a4cc30d572852352412a9e9612920a1524b0a1e5581b48792a5849e96a15216b0a72244d8eaa4855c91844a1ea48a4a7e292a192a1e55254d32416ad694d57d81)))))))
(br 117
(br 156
(br 154
(k 6 9 0x32c604950b509f4fca997e1826ac5cada182a18ad96d322628f218a57cb539c18a18a3056151cac8b685b4792e55f0e698a3055343c5cc57d4711f16a3145e94756ca186298b54cf1)
(br 214
(k 8 16 0x2f56d038d6d21ca91f421e1b4bd56417a2aca93842fa186694791635042be5f8e7282b68c12e42be3e99d0f15545c83e955304b697a15b13f50d6914721c6dad256c2e4794dc097972b69ceaf8c58b69ceaa8b182d2b6ac64b98b5042aa4395f2a626e57cb92ac2daa085a56d56caa97e548ea18236c658e10a93443c42fc39c891e2b6858caf812e688fa22569146b68b1b16a097a428708a9a1e21e5c868abe1a2b483d9521c22865c8f22be1e4bf0ac9a21c254aaa0d20bd15ea19a27892a0b497a17aaf9962046d428e54ada152af97250c4a844aaa1430a192aa995b31cb680f24a98eaa825e38aaa6184bd6d0c3254b9384b5)
(br 234
(k 9 17 0x19527e65ca397750c32e5ed474dc5e44ddab286a083c45e451cf12f56d1632a54d16d0c509b9793157b12a2f2dfaf61955ed97304688b998a2a58f06bcbd15243b06b6a8e2f65357707897a17e54b1617951c8f93f06ad8f5b4da979505630a3b2a6ccbba86b481732f4e750c0851125ead21a22f4f15b42f412a3c9c29bab20da9cd58d7932e26ec885c8aca3eb988f8c18b94fc2e4bd0db25e5482d2a08bb6cd8f1636656d02a56d6d44a93f0ab6ac2e58f50c0b968c4bd6d6bc16d2d5631636a4b32869eabe0c52f62f6bb86297957cbd073a8e69c66d7711f57d6d17933a12a5ed1f60c2d44f95f1892becd8628d139d3f1832ee26e625952b257c1e24288f95f2f2314b55b44dc5a8629e257ca56655b0cdab61895b55f15f0e14bc9eac60d7ac697873a6635639d4363c3169b8c795f5e4a1af6aa82a45eb3a25417b6559d0ccaf66bc33abd989654664bf5e53709bad22d437c5ed372bec889b9e232a1bf655375e4c50878d9a7e6bcc785a9c2ca9815cc18f31237d914dc17a9bad205e9c29b96a3c58b1af1371c2c595f4f42f425ebc94a3121522d4e10e16bd8b062ce163d590e15dd5505398a31c608bd2be1822e429cc539ca08629e22ee37c31c6fb2a604b550d53)
(k 9 15 0x15f31457d551cd5e4c58afb662bea18629430c55e457c5e5472661636f5415b42ee58ca98f6266e2aaa9b97316d51c3156314157ca98b19532beaa85aa86e687092ac786e56d16d1c22a5410cb1c25a8a98b6996788b498a9f82fd6d25e4dc60caca7e1ab4bc8fac623e65d5b0db50c4bc5b4b31a95e4734bca6e0b57345ca3e366a185a92aafb461e214326ed4bca112c88c883c57d6a4c518b2869e8c8af23226a462db95b45e49b95f18d356a9aaa0e12d4955ec1ec314db0aa90e5584b8872ac5194a2da16921c971d5410a310e60862a1e054ada3e84bc379525dc21d431d41b65498a7382955525414a548c512a5f88784b862a1ec886297e39c14a2864aab258468c5fac6be8af8a528654c2957b5542e458c57d55295411b40c525d3715b2be878afaa63227389783152f0c517a70a1e2da50c5b4c5152738629592fd69054ca51462bce115357c28d430b317e54a82428b19a92b214a554ad95315b28c1c5591552b64a98a0e74fd6d18928e10e28ce71695dc29d5350cf134407d17b62c62ce154c2d5954dc624afa7a1972f25cd470b312f352afa7a26e2f6bcaa61ab3854158c38c2c6738f11732d54727eb688f85b4c539c57c8f96a3162a6bb85ab2a9b82a6628f218a12a708e72d50f0c116d1365a8d107d314344950619a2529e2ad83143c56d112528314674164c54dc0b287ada528f226e18a2e6b69e20f137ebfabe428137314a51e4314f1255590b72f6314282b18b19b354c58d2f29425eaf8d5b12b68558c306594a3147917a18b1e4950bd2d4e10c51332955955599))))
(br 120
(br 104
(k 8 14 0x7945357f09732c5b5530b58a38a554d6d0b6ae662d3f1fc21ea38a695957d7b15b1412a6b18a484a8ab186bd95f1f455c30ca9a6e2f6979472940fa9b95329a1af58c55d7b52595021cbc90aa38ab94ab68c59952da14a5f8954fca91912d228d6d51c146a3ab634e5ec66d3f564102b697b55c56c44c5f8a35b5531595545552f0978691cd255951bd1f4aa829c8537aac8aa94a9b825e45845a7ef589fb7e2b6bea9a628bb83e96d2b2b48438439e61632bce70a51632bd2f6ac4bcab98f0b6af6a39462b228cab16f14622c558c754d43)
(k 9 19 0x17b1f4dea6e50c0fa5e83ea86a68255950bd5349fab604aaaeca94315756d3517b55432a22c4ba8e17aa684b89b54c29c548a9a6a5fada04fc8b12e5e84b88b2549a8ba1e45cc4a8bd21410a2556929a4d421457c954fda701a4852f5bd14307f51c50d2f0f2bdab216d5249aa1e4dd5314958caa843d5356c2b29babe2aa1ce5d89f55c0fa565372925552f15712f5a5430b7a92055159214b717f2aaaf8d587f0892dc518a95b432a5b5574d54705babe2ae9a85b8c35ed3709528210eb68b693e9f8b48a350cb306b0caa6e56c1bf27ec5aa6b6a6a06b564851592540855b53f1594dcb30b68a9a92428c288527579095554bf050c4fc772ecb709f8c08b750cbb0b72d47b0850e61fcb31562b25f8978a9842ab29b83b95350c9b0af96d25e9f856d970bd57d3713f55c2dd5324c0815b41bc7d0552145a49525e1552555951c9a8978a9b2a0b725457c855653725c0fe25c428af51c97946629920a30c91fc10ab696e57c32e284c5565470508c5564af9954bc6248f85e8c314727a4389757c51d6d04b95f54c5552f12f284b709715e29c5552f3156311f11f27c26a54c9f0d1a7a43abe23e54c9b14703c9864b98aab8b984e89f4d45cc4f53565c2d58909f08516e648c105b8875cc9d0b72d56d06095327c5aabe16a5085398a9f99612a2fc58caa8c54bc27d1f0b493654d4331c15618926a43a8e15213d21d5f286978b48b4a5e25e9f96e0a916ea39430a94bd77024d3f2dc528ab54cc10a3abe4fc4f4aaa5e1435dc4d45b843abe348ac93d0b550d2f30408527caf99610a1426096e25e3faa65e85655f0bb8b4a864a8a1aa65b89f1592aa2aaaf9890d6ad2a1a5e638a98c5a6a2bea085585b83e952bc84f8872ccaaa8e28e57d3709f1792dcaa8a94bc25ecb93515357cb6a7e0bdab2604b71522cc54c9b15628d43324e3))
(br 96
(br 100
(k 8 14 0x9f1ac790b32249b0389662da4da860519662b25096e0fa2ae27eb69662da5f83e9425484385e94217b4bcb350c754bc4f8b0a7e1491f5472d254c16965c7d2a44bc27c97a9251d7b07d57c5a41f55750c33a13627cb319d2a42be54af2a382f4b71529f84bcbd50c28e2f2a9a1ea4ada29260c5e8b984da8ebd8bfabe2f22cca49535b4166ab8a997aa1ab2428c184497a1491523a86593ab68b501c4bd5b45489d05256d664b89122a85b85baf621c50d2f1963eaaa1361ce30c26d472be3589f95732a56424c27c851571c56d16119513f28d6d19b4dc892cc2cc4d89f50c16d26c8917332c2dab997ea982ee8795f26c438439472be598cb1f535)
(k 9 16 0x3ca7e4f44fc4fcc50854f569062ad22be9e9420caad25b4658c54fca488f9534d573097a7abe82dc4f91323e4bca989e8c516e9f855d7117aa189e8b94d55f2e65a85ed6d14709f4cc62ab22941495b49b1712daa1821c9b32c13624d6d16e718c52d42c64cc9794a1a4ac9422924cc5b95912f266b697eaa85b8ab8499be15337c5e96d57c4bc5555336c9b0b32ee6faa6558b690e3326d89f26c284b70db31468a8e06d98ad38e996e16e4f8b54fc2842959909f1c616a2958915317b4bca38bdaae6d93613627caa8bc8bb95337cb55b5490ab85b8ab54c36d7309b51c6181be5e4b97349f1e41721472a62ac618e2b69be314b54d50f14725e2aac48ca9422ee332d283a94914ac48979772a65e96e142624624bb956628c795325e15ebba862a6564bba6a16e0a117ea98cc88362458cb4a5e6d83c86f942618bb9692ad7b1492b225e3c85e879156bb85598618aa985dc5ed53312b88a19a261569177169286a9852b1216e618ac98a50b7a26a142bb830a34942c48628a39429786f813ca12dc1e4a754c17a4d4692ee4bc830a716e664bf02f4cc9b650986d38a98a508914a7182dca54bc2ac499352e46196a9b857c57d591c4292a18aa28609f50c5562413ea1af616616aa1ada34644c5f8be8aa2aa2848707914251c852a414e0c323cb91e4b6854c2a91e0f25c96a0a71e47d4d42aa5485491e27c4fc9d13713d68cb9286042a6e4fc9e842a8e5484488f10a5b84294917aa18a18a1ab2aa9422ae1571475b4b91e53536c1462ac5383a95ea1868cbb9551d45557d2a450c21ca9214d105a48511e5b85b94227e16d54c5cd472b24582d53323cab15b2c22ae5649fa6e54c2d5351554cc93314e7))
(br 90
(br 112
(k 9 16 0x3c89b8a992a4bc8f14108f4bd7914747c28e54d491772c6a08b494907721c5cc6d569255370a909213362c7918b5a44bca0ac6aa8b1850437ac69b8d1ad22d2c2a7a5084b827c7111e4a86b1472aa57c1ad374f455458c665551c42aeb7a6e1471c55f21cb301b54727e4d4a30cc9611165b85594614649a6a16e9fa1e4dc57d690a3555530aa8558aa8aec78930498ab29c5ba6e2aab1aa615e28e5baee26a266aa847a6e0e223c9aaae6182eeaaa6e186ab95327e3d92a2864fc07b4dd6975428eb09692be54d850b4b5a2c6c284a946aaa5e628aa96926a2c6a493317715730c5dd534dc2beb18a196354d3d06153d58ca994909528254d690d7a7a50438d694dc09b2a438ac6aaa5e023d5f136b1a5e4cc4bcbb9534dc5acaf8b4aee54d4316327a1526156d5047931c2cc50c9e8af98650431d551c42cc4915215525438c2549b6ac4dca393f5fc2c6aaa7a2c821c7b1465097a0d60b18358795b45926c57c3503cb0a35a614352e57904d49f54cab92a0b70b74bc2e69f83dad255c9f2542e56d15f2d2302a984ab6a4da861771614bd432be2ae1020ba4a8af5a54717713e2bc97a920a31c4c2a8214627c38c954fc1745184f8a31c428eb4897abe4fc815b4b309d0e21e41c4750350590591ec2dc999570f63c92a1d4e305d15f25e27c712cd551470da07928c3b87b1534fc951532664fc9308512a4d84a92e15e26c4cc6154725d2f314c9)
(k 9 17 0x16e35e1ce54854b12a48524c950c2a55f0890c9254325850bcaa6afa6a15212a6498a2be13f20499935215472864fc4fd2f20454c5cd472864fc79314e717a0872a40d6428aa8f222412e2e8b4a2613a3582dd471e45926c4bc15e4fc8528c4fc9307525c25c81314c904bc9b3244bc8938c0f64d88709731427a5a48757c2d24fc6154162c26d5f0a0a8ebc96e65832c7907938c29c4796e0772143a8358590b71850b2524c951c7926c40849824d35204c50c318e286554b72d22f40b25b88f09357d990a3b325249b22428e16427ce30872ccc917e0ba0814bc7931c2fcc309b12630c0be459026295216ada0112549865f89b37c224358bf1551e4c707907113f4f55f07115f1e5550bc8a9942a08b98998b1a5e448a11331634bc71554b732ca5027ab1a5e638c3064a920a492a64a860493242be2492a1e5350794f5a90b996e27a6a55f13d4d4b499612f31c658ad96105992aa48a18584954fd693259501ece71993244bc4a902ca97131447ca187912f3143244bcc55a44bc4989795f31c6182cc4d8c55a4c92a4312aa8d7abe55c57c325790c955457c2a4b330c8fa8e2aa1c632d330c71969eaa616616e65a7e08b10226d47315990598711126495f1be31c57ccb4d428663827c438e20e259840ad264857c7132cbd01c4b30a91431e49b3244bcc30b709b1e4b9996a4ada2a85057127a2820ba0f6624590da1e553614615470599924a85f8c72a44bc5b4da836aab93e4a992a1823c899022541923cb0a097902255d513f6145d03d92a21e2e985584b885486483c9ce57d2f5b4c508112a08e18655c50d3d754628f21ce5484b89f19230c49abe15332455c4a87539cafb02061ada4f42fca92243249515f1523682fca92056109f15624c5d4d4b9))
(br 84
(br 180
(k 9 16 0xa18bf13d163614316c2af650c7508f1530814fcbf0a1b165dce73146943259d0c921428e50c2f673a6e28e4fca18bd9914dca11a42bcc931427e7386d97e1549565465c65d790c714765d3705d8c774c1ec51c9f325430738c969cc509798a07b51d9d5ec39c28ebd8daa8626e62ae2324214629412c2d6b7a3e85086da6e51c9b8fe5e49b04350c366a193768cdb1a330cbb8d139c0f65586187939c36ca12544dc0df284754f41d53f15f23ea088f97a5f8254e715411e086508478f20ea284a18b983da863c8ba4fce71372864fcab314b90738c91f40af3445b8bb0b707d2f4db39c1aca189796628e2cc590fa13e2cc21c5989a28e4fc7d15350ce30a3126126598c715e6899229a27ea093306d8c92052f06f90229ab982f992a984fca9ae65b97e4286d8c312f27a08734541068a7e4bce769c2ac28e618ea9a27389793f2fdbd07d1661414bc166eaa8e4fda70a3b4e68992097a8e648a392f14725e648979a2738bf5ec7513f0bd956aa8a385589f97ea9835ea3953614eaa5e0bf6fcc9aee266619921772a64bcafa865347544bdbf51c10adfa7e7398ab6830c4f4a112f31c688ea12f2bc10e27ce30d416ea192a0fe59810cce8af12a6148528428651ce312a0e327c4304292a2a84aa7e3e850cda86a09b50c7d07b25450d731536144fd5b0688d650c2c651d2f27e5987d5b4750ce9d51545082a97a07d38c790b314207f2dc951744cc26cbbaa651c75554c90b183fa5e638a10af8df15e3a8af92a15558c4bcaf8fa25ec592e61885155075284bd07b0f35044fc6faa60b33cc3da5e0fa15f21c4a8ea619929b8618570791ec22c4a8791145dca68c727e0c95dd432a65048517a09f9924a83d86faa612abbaaa5045d2ace1)
(br 177
(k 8 15 0x28409b31c9709730d3d0a154c25cb915313d0fadea7a5fce316ea992f5fd5554c54d4154ca08c34f47507b16e638c3554953844bc688bd186529951722aa6281d4bd070aa64f44f59530c1869e8952e4629429b89e9370a99161d4224a50a52dd4115f16d16ea08f20b94dca094213d4dca0afa16e1915f42dc89295552fc4dcaa8de96d17c4bd5f1be2fc0c33853714d4bc9fafe07095f4dcc7049a5e61862c9507d12a5096e2da25c6197ea983d8cd83d89551c525774dca9b2a648ca96d0dea823a89e94114121430c1d49b3247d11e27a2e412ebf842b2a649660690219863247d0618fabd836c61a7a5c8ea50826cb913d2f4688bd992a18618b90f250c688585a73225ecc92545ecb6830c7d224c8aaa2be2daa385b5434bc324caa6e54caa8a99855342853f314e7)
(k 9 14 0x306ad828d5b2a6648a118115b284b68b08b09ce0c59c25baa627cb699216174cbf5cc4f42e63d8a16546243145f8f2325534dc1731d362cbf54c2a660c385735b4a3172a0854d6d192172604509c2af86185c92e18a25c5fc6255315312ec7b1618616f1be618c5285954dc4fc22c54c790b9285371375f42f6a493d5542e41d4a5504bf0a9b162a662ce10772fe2a65fce15dc4ddbd1535b45cc1bc6f9c227c9f9460a330c4f8628b992aa9b0226e2de10e9b8bf30c2149f654c9064a2662c30c4fcbf9533258109a8f2504314a12e41726d83e9921925f93e32a302345d322418a3c862b02a9a8eb689ab2a51d812da45baa18adf97d18150c654a16442925086198b4d454d6d3144fc9b97e18a5d8f20a34fc9b9925045257d6f42fe27dbd1922857f1be2fd95155142c58a39b35f428e3789f0f6bb85097d23c28e554755b57b39d570bfb1654c35a2fe9784bd7f07f54d8b384c903a9910e327cc95b454cb697e0c95ac2dc5795551c2fc0eeb58bf155284c927c0a115e3b84aafe27cc930d7317f1ab2febb8b907b29a2ae79b2a07b2bc585770c9655470bf155384c59860bf625534dc172ab9491852ae17aad94353435630265477325610629922855305f8f232264ada044b22b6aaa738529770b5aee142cf9c25b4554524324c5aaa7097717330662cbbac21be1c2d799f30e63c5fadad585f9721915b55350533)))
(k 0 0 0x0))))))
(br 137
(br 120
(k 9 15 0xbda6e51ca09575c44dcad9532ae4dad63145a55f14756c57d570b727aa992f282cc85b97b05291623cc51361365a96961427d4918327a332ab816a4db06176aba6e2daa08ab96d0c32c6bda925f843cb718a57c097204c50752a569052952645570b18c56255322caf8a4ad655cad97e50c29261937286bd83e96d2b2186ab94129250c4a976688bf957021d9b5bccf8d7aae2ceb4a8e2ae18355d7f16d5a4a98a9a820a16a43fa7aaf85ecafaa658c54c4f55f55c54d4909eac65552f26c1fc2be3faa62be554a48af96351cb50b690a166568a15a4b7027d570cd8fecf825c811165a835a40ada5e46541f442adadc9775a46145e946a398a658b395b04ab2a2f63e9522b2af96d0a312f5a5430aa8aca9a43d952fd575257b0bc936554b718157c5ed6d1692f6a198b087af62bea38afa86ad9920fe15ea18b48a496a55c9b09b857ab63d88b0b526cb708509b54ca19566a8a18a18a9b2a5b569045aa6614b484989711668a9a33e5fc618d59161691f4ac9772ad47314e712f06b2aa4f8870abaf63e8292ab952b6827ca916e2ad5f17b1855e4b685aaaa13e2aa978fa4d855426caba92c482bd475b439d7b0af0bb4bcb708509b4f49babe608bc859d470a95242dd4165c5e44bc5bacec4852ada292bd84b8bb57cd10ab1570bd1fc9f15f25e4d8b18568a15a4b732ce3)
(br 90
(br 112
(k 9 17 0x13e4cc24c4fa6e2a69a83d84989b54c1555f487ab62b621eb595f1ac21ea98f626c8d93e6485ec37d6b524505670df13e332bf8b589b4bd551611995545556b51c2dab58bd8654a111eb5a921994cd7b2d622ca113651d550a3936b08a3abe15a2844594712611e5581e4d59263363885b59b51c9b09a98a23c5acbd94226c6b54d0f15556c2ee2daaf8a39535854127a8d8af8afa7a33e5b4bc84bb0a3725ddb708f2beb3a8e26e33ea397755437c5ed372be2eea3aa6b484f55f21e2a662c57d6b24cb79372b609f5acbba662b61732eeccad6a3821db32da65cbda92ab98606f25e4a8ad83595b5e41ad8b0950f2aa85547b55c57ca0a364f89b84f91b5049315614116951d7917954cab83089f0591e55526c03d8aaa991b27c54c55abe4b82a6aa89b27c5ad2f156539c617b1791eca089a956a995f16b5541ec2f25ec7b54d491792aa2e6554b3ad6a38b395f1792aa18a55a8e2be5ad3d18735aa1ad207b50c6153d10f2e6a485256b505630429615a4b1ab628613e50d6d15f54c9e8a38ea9ad30a30ab6abe049b36ea8ccabe2bed6ac612a3225cca154d4146ccf)
(br 92
(k 8 12 0xbdac2a98ad861450936a981644db5e2ae54858daf6155f4f43140adb5ab4b121ce6293609b27c738c319e32d5f51c19f30eafad22b61924d8b495612ab09ce0a9936585ad37d430a99862c6236a999e13754cb19792c255c9b1795a56926db50fe8db0a18633ca90bc9362f25ccbb18f0c6af2c2a36ea82a57909b366c29616b45e4cb0cb152b3abe05598b254b1858d8f2a659c7b15a678d51bea1a820df23daf1855e426c4598a306c5aa64cc51c3d8ab18328e61a6e50cad8a998357d35)
(br 42
(k 9 18 0x33c33c33c896d40a9936cc8599526f837c9b30457c2a54733c2665b89b32d5505399ea186083c85916e1664d98b66438c6f9529e89b95327a1ce4dca90548c8ad23e4e750cb0b2a16e32a32a5ec9b0a515319530c9b304df0caa6e504d51d932437c2a64d986325bd196a48bc887a9221eb0873ab69a82864dc6127a27a1c4c12f462c57cb3286ea8afb321aa32409b305891632a6bdb5e59c192be8739534dd4352423cbc94926650c43d47149584ad95f4d5a90538b333c658ad866cb357c35426d0f15b30c56c26d9b39cb98d79792ceb4a8e2d61be32d891cd51d550678b5986879690e721e9eaa6cc8718cb0c108933c628c79360d08f267a822d26589a1965e821ccf50cf91893325a4314cdb2263c33d89332aa867a1e15532266c9b39c32d5f030d9926c448a9102b4a8e19133cc4969040b2a624e49a904d9522f440b227386796957d431950678cb20420489644225992d29e8648c319e136b482044499e38c6aa362be5da82ea826d533165ac999432b657d350e71793565ec37d6b0a9654c90b71be39cc10c92821668786faaa618648c32ec554cd996a4ada2c22a616e3155b07b50c644ab93673813630d475b430c64a921369e8524e911e5b87c98a878679532c2af85253317954ca195f4d581)
(br 82
(k 8 18 0x5046a84f9c62fc38cbb15306f51c0f237a7a6582bc458971f26153317aaa93d01bd33554af89eac654d411552ce58d4932c20c4488f057a826588dabe304e32dc0f20f938c890f92845545ba926a8bb17e3f89796f2b654c9b95f2ae2be554285572fc2c655c61a6e16d54d41199163366a98bb98629254d6d5542a6a093d57cdf0aa8aa94214930aa09371c42922c9126a85b8ab15f24cc138c22c5e8bc814e378f217e44aaa2c9964d83c8c150c166619520b1b32aa94716323654d6d0ccac69e84f45925e54c2be2c95317aa096e15543d4908d88d9532ceb1a8211b11b5b4b351c21eb6a923f830860881754a4a8617e15f5042bea09552cd1b2a4cf)
(k 9 19 0x9996e15b06f8c319e5088943d89524628a4a8605e49b54c5e56b43c51c99a9250d350a9a6aaf8448274f92dc4085bb0a1552dd490c5a1e39cafa6a05b29c23c33d5538c598e717e5482054328e2a69a98a26a2aa5b9412be65815a3c8b787f46ccf11b2dc2b4bb18216e2ecc913537c266b48cf2fc554a395728257ccb21c196998999491fc38c65a8e50c286a4887a8e9a810a608b4902a398a578332aaa6654c11e7c84098a18a2cc45952a3832d332aea48315532b657c43d474d4c30214df2a4524cc8ccad2144274590e32a4c902c99613316454c3a547614504b49f24d454d4935451ca186b1471643a4ad32451c665552a62a69a89aaf228254cab9d22a6a49863c8878bc8e92863c8614855a4c10f91991645493517a2821993a2d5aaa43d490a3b32659124d84cd5527a2dc0fe678e31672f2554cb51c33c5b85ba66a4847ab60b329299a6a11239c5a4c91bea18458f618487976408af11215f2b47916f28257d1b33c608e919b14362cad9ce19e19e5999214e2fc519be0a0ac6a385b9732aa99851c31659c814bc7f5a4ab8a38aba7aaf9964382c87388126a1654713550cc50a98629572a6bd8ab39c22c54c554932fc568738712ccd50628b19663169eb3223616ecc95228631450c793e42c6a195f1af156a38a19472beadbaa31657d350a9a6ac08878ab524cf14129218a6b4a4a8657c9a9be07113e4788915f17951c9a94933c2dcc9135304e31472a61021023f8715544f4aa95326aaf8448711792dd4132c730790d62241d4b32aa09f1121e4e938c57caa9822fc5fc57c55d531535042fc7caaa3c83c99217e60828ecd8ad1e442ad21641167385997e1648935421c5549994128657c25d533240b2448b48592aa3c9aa2be609be15f2a66f85487939cc50872f21475545555314757c5556916457cc532c9b0656d)))))
(br 96
(k 9 17 0x73873aaa152634c91b436c17e499363125545555f06d942325436353713d2a616e142524db0db16ea981366d94aaaa6e26e39d435ec2a46483325256d324524a55545ec6fd4313d17d2aaa18214a113e13eaa9526d8a196d2ee17ebd89f56c2cca3893314e7061976050b06478c192e18a5f8b98dab1e60c57c9727cdb0af9423255306db1e1c6a9817a9eb52afaf69baae0cb27c5546a8df0b72869786f8cb27c30d871435f4c90ac8978b75b5552fc5242854306293eb98c90c55f42da5494318aaa8b997d2865557b39c51ca182957b2feaa8314ab286ac9574dd33056c9f294448325492b651c3255309f5556d05289f54c54d2f0a530d7b04daf627a09f56ccd8e326c6796b51c2c64d8b34bc1424d95554d5f0b5a92554284b193d09b55464aa62da524ada662b217b554ac9b60c19b6bdaa69b833cab0790755f4bc8a49423325b55536c1426d88b156b5a8e5b826ca51471995556d3145b40db60d371cb186bb96b5641f41f57909b11c4489f172735a72f63e8c3b023157919d3029e8e683eb3a6bd4913739ac58c0ae65081f49b0a713eb5825c7d18655992a98b6833a50b36c0abe17957c5acb981f4ceaa6bc8b9abe5082e4a12d6d281f4ab16626cc951d3543c1992b299aaa0c78bf31230d3d2a462aae54c62caa8c496e37a654bb9533144bcb98b72eeac82f2c19b6564bbb2e17233acaaf62b2176bdabe9b8c48654ac887ab6428ce8db30ab08448852ac21e6d9365dcb706895636c19243d9930a4dada2c22b62c26d9ce2c2648ab2ee26c3241b62ad6d39c852a42146d8cb16d2ac2dc5593662a8e15f5c45b4ab0d78af2ac2a419e559a2b6866c9f36c1ac6daf6738654a91595c4c950d69)
(br 84
(br 180
(k 9 15 0xfe27d4328e6d8c31792c259c68a8209750433ca125412a12a9e9425e4bf0509b639c9b8c30a11566782a650ca396736ce71d44dc55cafa8254cbf83413650c59d7739cc50e69a228651d9d19d1575849514314733c85050d9d21450cb394d254c90bca8e1792854329a0af19ea386f8cf50ca69926285cd4d2fc35632e6da8e316c48bcaf61b637d430a3ac65dc26cbb89754cc519139aa68a9aae9bb2a1790cf65d47067a8ead95729a1535ec6286ad4765d37033e3d9772f627ccf325430bcb4a13ecb97b17b54c1ed432ae7386d8ab8578df1863a9ce0cf34e4aa82314b91f459c39c628c91544dc13673a8e1ce56c286739b62825f8a08bf26e6889b98a3a97201559139c5f9372b450ca398a4285d8508ab33c5ecc30bc90ad68b89921375ec5059705b9ce429433442e2a39431eb4dcc51f5bd0b39862dc05fa666194137c27a51cc336c18b504a994725c5ba8e6d8fa50c578b317e739a23a8688bf2ac0d3baa4d8ab2b629a50d7b1d4c90ad8679660ab33caf0a9b165b8db39c28c5d84389f15e2dcad06b37c39c9b0ada8e71850ccf2ae599920db4bcab862d412aea98ada7a4ccbf21412f2bc5d8a99be6486f92e26625e366ab95f50c17336d5751ce706d9554bcbf3156d054cdf1770ab93642826c8537c9f0b5a5e539922cc09f1ecc92dc2e4db0af92f1363a8bf84ba5e4a836c7d2aa254554c909762d3718d2ee0df2a69b97f1534bc752be2be4a94261857c59c509be2dcc904b9be4bc2364b96b57c59ca112f254c30b70b9284db5042146d8af986558b99671432e64293d33a5e41262a61e4a3254504a18f60cf8f6a188d96b51c61c4987b2d6a090a6481431f4a121450c5dd4116154c50547254ab33ce1)
(k 9 14 0xaf8528c92daaa8aa9460a55dc61c33d472e65ac37c1423f99e3255f67c0a150cb999e5182ac5099e37d5350439c39d4114d282604ca9bd2fc5046f833c7d04aa825c85e9c2508a69471fcdb155314679ce0bb30636d372fd9f0bf1b65c85297e1724b8b68afaf262d530bf33d410c497e2be1b65f92eaa80fa2e4db25433ce11432be384852858d1bd1c22be19e7085da86c6992b189e94316d32a0a150cc52aa73836c64a5eb985553d57c554718628bf1552f4a11550fe5b87099532537236bd80faaa89b67c3393e649370a69554dc5842bc37ae609b4bd5513e649860c317b60cb5aaa6f8aa97e3221675cc15ead94d6447b0a35542b66291614d314ab39c67c28eaa8618df1562fd616ac2ac5dace1a213e648bf1be5185f8c5ace5c827cc317e2e42e4df5ad414cc36c5d846c50abe618619be0df54c2f6509862ec25c1725091e17a142618de0af942618b91553149f36d370a10a118330c2849f0509b6a9a6e1f237c36d6d55436c254b9504116619a25f8af853aa616f1bc554df1534dcb9862b221beaf97b30c504a997e0b990a57ce318631460cbb17e4f99214d31429a629363441f454cca96d29a4d99217e37cc30bf1365cc5dc62b221895b45b5775555b11609b98a458d11921b322cbb97b30d8b17b03e8b92853716d57cc381f4a16940f262b222a62554116d554db39d57))
(k 0 0 0x0)))))
(br 112
(br 156
(br 135
(k 8 16 0x2f433c0f66795e5685e98e315690af0bd36c678c75041a2ac8bb97d06392a5c84a9860b092a618db3445117715325e62cdb20436c692f429c5e9863162f49509b18e12a61b3218609530cab17b2b6638a98c336cd15541c45c9773322ee688bb868ac21992555362d412742f45685ea8217a5b43445549514acc9352824e8c213a04aaee564d12bc5040a216162d41254d130c25c2b268b4a07b5657d2820a3254ab26a5c84e8978a31f4bd16917d0f4c51b42bc55428cac95366454c9b9c62aa5398e2da14eaa852b3218b2f6618b395518e62cab0c32b6578db25455430d593165b8aca6a4e8519531472aa618b49772ce57c734aa98b54dd526a62859d530955645a55b26a5c8f20b3aaa54d7715f2ce554cf1612be55433d7b5b458429d5562c5dcbd88b0cf62c4d98a18b136136bbaaa19959c4da8e183116c5981136a99861531ad254c705690e28c6b43d92a67ab615b25430d552f4b5)
(br 145
(k 9 17 0xc320432c6394a18e4a93504e92a314254c71b45a431d4121430c2954114151caa95e0db26c618b31412e431633d41254a90b3862ad2a695b19909509b36ca9316aa84795f1d4bd26a2e46289504ab324d49d30c5a430c36c619521864aaaa2aaafb5a07112aaa830d552a42da2a4c5aaad6b120c758c5a477b16a98c798b05cb160bd274cb59c31c2cd8f15eb1a824b857cbd0a3152cf8cfb0231e57d63056c51ada548a99552824e8554a9941274254a958c58ca9837ebd93aaa95b5dc163504b697a1465490a6385e85548731a28c9d14a6585799e41833c255ad19d4d4b90b38a92b657d6d12a11f09526ca958c0a326c55aaa152adaee17754c4d55b2e42c6538af93654ca531c0f64a8a717b05dc955edad5549a83d88f92a13629ca32a42b6d69352825c9860cc98e528a305cc456649d09d4d4cb04dada54c29a4a93528c56c28d555dc30c12aaa8c31552c6bbbaa4d4af314790adaee2da2b657cb185ea8e28eb3b3e26e332a39671475fc2b6c0874adaaf92e15557c67d5b2ce438af94709b56c59c5b55b19558c56d8b25d1f05198a1464a86b55b2b4af30c2da748b392a0ab5dcb1858c9526c5dd5b55459d4109b2b657d3d0bbabe6055331c57c62c428b3b02a98b6ab631658c7543c8715b4c316d16758d4133cb5)
(k 9 15 0x1831895a45ed530a9af6aa8bd86197b1e4638d78bd9ab5e46258b079315691475f45a45e8ad8d29b6638bf9795ed5558c12a4e8638a95a458d7d65412a618665551ad2745c98e079664c518b34436cb49552f5590c31b64bc9993f06db1ea396706f8b498636c4dcc766c16963d6146c51c4d8db6ad6316718e5a414a6889d16313a5eada658dc98d063d6958c58c9fac26882c2519a2b3868aa62c227eb18a309554dad1370c7a66a99636658b50412a678b085ea864d8d697905e92ae6ab618e33c116678b321c51c6651b067b32ad9860df21c61b124bd6d12f19e54c4f4c32f6b18b086f8cf08766d430df56c23ead986bb8bd98b2be56cb1858c9b1692f2bdac656cc73162da62ccf6b419eaf9670b999e18a4dac6b195f18a54c58ccf186bd8a98c795333c3144da5e30d8b75415325e4d95b58c6198b2f42a656dcf0813aa30d9b2ce28656c62cad99e2b65e8599861864db5abbaaa18e5dc554b198625e2aabb8b9aa61d2554bb9863157b0cc986ad8554c30ea986a9b162a64bc9e8388b3136618b195b31631c952f5371550369d51ad254ccb6a136aaac60c30d6a3667952b6833caa9632a6d6b16316554bd504b518116d27acf8870876242ce332b6a8e619531431bebb85ed592ee0d112a4e8c50c72f418e4a98b0cf18f28d6d2a431eb69ad0cf62c5e96aa1837d5306fb16b384f8c5aa6c7a66aa850d9d2c219b50d5505a8438519a2529520c22d4bd5b450cb08548cb19e6b56d2142a659cafb3a18950d552c24a8a18bbac20ceb1ac398f54cb38c79770df54d3362d4115f29a17a6b56105fcc72d2d6aaa2d2a98a99610d2bb6aa8bd5ec1a24e83c89d0a18f21b4c725454c18e4e8df5dca5169215590a9af633e2bd590950f2183254a910ab4b160df54c316eaaee2f4b54dcab)))
(br 90
(br 197
(k 8 14 0xa9a6e37c35a4099908137cc2aaa628e30255572b64f89a93e8787f0ab2e69f96954c2ac4fc931432c24fa822825852f04fa8212aa184da5eaa826d53153266aa93709f156a09be28650426d2f2a6799922da59c91897ad20bd43c6655708b156b38d6ac62da2a6c2ac2a08b195730a21ea98b70e2cc86297a2a49b28c60dab1995fc1424f8df12aa98ea8bd5a5335545fc26d632d20953065589b54cab85e86fc955a55b4dc12a55cb0a1e2ae9b89bab69a859d5513756c37d5315355c60d354f4c30ab967504b095b1634bc58c979571232545dcc79ad50d550214950952854154c554a0a7a0518ab54c55d6b43ca195b4d4cf)
(br 187
(k 9 15 0xa38a19490cf5543313e29213ea3b0648c28c63aa614914933d0f2d22a69b85a537554555571b52da15733c51850ad2aa93750c7b09baa65b4ab8878a10954dd49147554c310f1415b41869994759c2bc62462472467b6abe96d50433c6383598687a92185504625495546f4aa8bd2d2a1ad618a2ae9a85e93550c43c43ca31d20c743c955241869195f5b455c5e86f9d212a718d698aaa843c4f8c531c5186395e2aa4ccc30a3a1e678d6ad86196926e26ea48585b5266a0985615af1af5b50f03a54943d8726e5a55314157c12a1e5532c6aa818e87887986a49371572da5a5470a9ada524525614cc3cc9ba8607925430c51a92aaaf61be166314ad14338ca382be6f9d228c504ab94723e55428c7121cc315718650c5a55531d9b091a8e4dc30d3326a19231d492aaad93628218a1462f44aa82a9859cdf0a333c28c4d9862f5470c517b555370254e932426cc70b392a61a922ce08118d6bca092a37e1b4dd8df1e4438bd50c64429d552da66436acc854adab384a97aa3818ad597b6d5375a436a5a40b330d675b4b0a8e0879d2b69612ce1d26faa614609f2cc950c918615e4a86393a74a921694dca0a869995602ce15eb0b5eb4b5a5b412ab1a8218e5ea862be14333d4155c16d50450cb092ada96754c2da615412fa48c30d6751d1b)
(br 177
(k 9 16 0xa193f1eca992f3144dcb71c628207b10e7995e2cc5b84d8b754c14e4985ad4107f54cb738c0aab36719365ad2f32434ac19570eaa469e81ec5fc5e9369b96b236a984ab120bd4dc54d1b1e62365b85b51b48cb5a820f612a3122d22ddad26d5f15b3ccb5a8617b54c2a62468b8f6cd891ad60e21d44ab123365ad415242dc1ecbd28618518a50d375ec2aad5a822f62f6c2a7a5ad2f31c5a4b98af8c792f2bed6821c4ab5aaaa862ce5855301b5ad332da8cd831ed6b6aa192a35ab68cdaaa35ab3a8225e18f50461468d416bcb395566c59ca095554d3d1552d612ac483896b5054933cbd98508743c5eada5cc614cc89b17ab48b08919ad5b54102d2dc9855b4bda8eaf816d5a59912aa3aae16d2c2a396754caa85cd7b4bc614bd867aa62cea08c2ad225eaa84d99b57d3d0870b0b063a49786b0950d64d84da8ebd86b45e8af67cb7ab69b8aa81c45090e07121caa843a3e4d837c9b23e74b362aa2da9190f5ac32e9195556c284b393d1373a57b524c3)
(k 9 17 0x1864a8a993f6b42541a95210f246a3b0a15730c57830d5731c22ccf0b395b2d6648b5b0a33d7303a55325e17d254c31c4284870c75e45acdf06f08747cb3838af2678b395b2a62a64d96b3250f52429223ec2856af2a98255535cc51c9984aaa64fd610cd95f2a6b9a8610e11f30c4d92aab8c28c28d4a86143325492556b4d49e837c590e220454c7925e28e554af80f6748792d24daa626a26c7910215727e7490a4f84daa6718b494930aa0851c9b4bc50443c9f21c504204af25e79992133199554a18c19892d627c1d44e97354d493a4392a48b38f2a08b49531735ac634b497b26d2f12f2460f246ca4a829e98e28228c5ad2f2b618a28e3c93d55c55c4bc5549f282b590e10a2a451c5ed2f2a64f4815a450c0612a4875040f2a0a7a8d99e14e4bc4f93f0a19410754f4a99d20e20754f4a99d24d81c49b4bcc72f454c9e8b5a5e15a19e38826c711848715506b2b6a395e0c516611e4d8e20491c4ad17203595a2665989b1c45c8a21022c91610e22ca906b10f23c37aa4843b0a2f56b0999d226655c8726c2bd5b043c9984911ec08e23922c8b922c2e43588b2a47507488701c59917a43abea38af9535051b0359521471992b4871474bc9e9022f5690246b39461024395a26c5c93a2be55c57c0d54135a14759c74b0a1d29a97211623c499353142a6af8a9a822a6b48b4ab63322be9aaae1476655526c7930d6d))))
(br 84
(br 100
(k 9 18 0x4088d83985f4fc618ea142368c58504ad1062844da364282ccb395b03dad2a1aee08546c214a093f1ad8b1541d55509bafe5a43f94127e19b50ca099e15538c6796754c4cca193f077a8e28eab98613f5cc508b1acea98a6abec085fc5b8de15326c619de16e16e2ad534fc2dc7f0a1a362825599ec581fd6f09318656d5f13318e378ad83d96b5a44dc9b3bc2ae336b48f667863460c6f286286af8675a4286a099e5580f6b483d99ea186d454d9150c2a6a1b3a62cc2a828daee4a89f8a750cad8c307b55417c3795628646cad96e6040febbace286b18778c362c9501262ac50cb7255772da779060a71412ac951f406a4180ae17cab15724c55c999371ed7705f62c0f667ac64a80ae5b92a27c7d38c163177535550e362ca192a1743a84a90a1f49b1e457c2beb495637cad91b19e19e033956718ad16926c850e3154aa93e15b2bc2da999430a1aeeb49de16b177214e327c3cd3f0ab37c2d2a199e3d82b6a3a6a26aa68a3877a46a48ab98b4dc5a42da3a8954cc51aaa618518950b3a6655c9fad62d25b49b1ab0df5a467ac60abb1e6b54346c2868d8a199e16d5a49b146169254ab62d4121c554554b718e33c598634b498633c6389993e2141bc4f83a96d30c67af6358b6833d4158cb48a69631435b57b1ec0e3186c5aaa54c2a6c58c5a861ad5dd5503e90ab6ad21691d47184087531d6326d2f)
(k 9 14 0xbd8c30978d5aa6b49b62cc2a64bd690f2bc86d8e31be619a56ad2f15e4d8619661b6688bd8979b65b831d2f16e36cbd55425e21c4a9861862a6ab85e8d15a42aa23d692dcdb62c10e688c303c89530c9b13d0a318eb6a3614a2ce25e30c1f4b7254bc86f92f5556336c08b4bcc3099916798254c354c5e82c69795327e5b9570df30cdb62d411852a62a631cb0a8614618ea98855b42aa6884a98e0875541ec9530d330c58953445ea7e14a2549fabe0a992a62d334dc18e372618bd1f41a21a25ba82282678c30a19de30c57854d372aa50cc70670a6ace5854133d7725418ea08b71773166790ab495626a2c6b48cf18b0a9845ac62bc2b47b156428b48358a1ae646ca3ac6166ab92a07b2141ac55c51a364a8a18b3ad255aee67a8206f5a4282ab83787f06f1d56355455d352f44cc47cbb8c5a6628eb189ea363a85fca995b62c55c99aaa0de37c55c3d8abafe07b36cdf1d41acaf58d371914d436c298ab9331635a47b09996e58c2de4bd631ed410c5a8246ca3254c32842d25556d1690a155cb90bd2a6c58b498b50429ca084184b9360a525c8f09b1bc1d4a09425eac635636c3d8a307d26a0893bc5a4ab94e26c0d4a31d47907b12e12e18b534a315a3792a0ce4d44a8a32ac5dc1bc57ac61694f46d83d8ad27a15eb490e3a8aba6a1574d4a314d0b1a3e12e378f62d27788f8a62bc95284c30af0a4aae508624950f254d63135135284c31630c695558ca12daa08a396918b504ab33c3aad22f23c94109b5545356717913d1e41e4af60413d2da3a8951e4c307909b1672ac8d8a09b6b6b6627a26ab69492aa5059f1792d2ca8505671662824dca492a0f2aaaee083504be89b8a084b936aa94d2924a85984a90611e2f6aa8f29e85994159d6331d23))
(k 0 0 0x0))))
(br 97
(br 182
(br 120
(k 7 13 0x16e0fa9a813a6aa6a5f85b9a216a6289b3044b8b70b72741e4ad0792945a4a904396e2a4b50598b5aaed7a6a21e564c504787d0e21e4c50794d4a351c5dc21d5f2820b715243862946a393d46c4f454862ca34d462c5187926c54cab85dd4728c55d3531426c33ca90ab99e32d3521d23)
(br 90
(k 9 17 0x19917a0df102ea8bd4e417e4bd991991666153d294a985ea821230ad58d6715f21c15a59d5f4e437d330a08e72e52f1670df2e53d0df0b795733c872cc56c56c998f21ac4597e5485188b16721c21cb30afab61ac599be15210e2a4bd8a52cc4782f48f3a47108b0b390e6f8a32e421c4b996a3821c45ace47c5984597ea482a44087108b0df24c478f2a987c87108b2a433c7388f1e411e3c902a38664228f91e438811e6f9b91e45f9029c98a0f215223e59d492b45248f0458f211f5241dc872b45191208f4ccaf95315b51ce915b1165241491cc379121e44388b32cbf0c90f26296e06651f56c23ead95548d3911f1ad5046e4d6aaaaf89195f23e43d532ae1635052f16312321e1d22cd5f1141e43aa919d230a6f8b22a432cbd4f455435ea997f2ae43cb485fceaaa62a697aaacc9ad10f153504b495b6140b26597a99837d530df6b43c831302919412be23e878878b22a46bc8fad2c28b196921e10e16947c7918a3a5850748ead68bc8aa9d2bd9f22f456c27ab195b57c57cc90e90f23e445a460c51e45548939c1e433e3c9162dc7cad20a366c58dab2f687b32a3867caaac60793a428c25ed7aa6aa874b0e998a984fa8e1d22a632cbf0e927d571530cb58d1f48c37c6ad532f687a924d85cd572f254c18b2e4caaae524a99734cc2aebd95b074aae648749572d6afa8e0a9aee5bcbfa662ee54d6111f33e5bcc3ab608904fb763c8b30e2324e90cb21c2cccf0b919e32cbf55c55c65abe9184d97319b1af18ab597b316ab8458c595a31437c9b09b2f237cbf54c37cbc8b58cf47c59a9227a5e55f43d35)
(k 9 16 0x3146e423cc55ecb395a1361ceea9332f6578579be6290228e57cb18816b42be62b3216728c63891a6633287851d2328243c534aa98a18aaf9025282d2505d520457ca50e7314b906d94a1e455436ca52045c83c9556b424643caf9412b4f9274554af8a3a1e504d10ad8b997b0e74ccad9232b451c62abe147246ad95f2e4794d5390a38f24e44386fa6611b25e638a39461a21be55ad21361be294ab4cd4114710e28c28d570750971466289f4ccc917b03a8df13959d414cc11237c5ed7f16f1be332bf8c8acea9a66aa95f2ae0a69b63a85ed4d31404d8ea5ed7737d335a429a2c66fad233c5a4a32ae8f97e18a14a09328cc515a3c83e90e2d255c2f48b2fc5bc18e338ad1464f821d5714e2ae4f862ad28f85392e2de47c1d4a709aaae568c51bc2aa4d5572fcdb192918bd8b4ab62ce1362255528c9e84d8c8abe28cab97b36c6343a836c7507526d6918b09b5ecc54bc10e4f46d8bf5a45a45b0b3aaac686d83a9352fc33d6755c5543a9469186484e4ab2b65ec750779464bc56c4597eaa8a395b176b383c81dc792d24bc8b3153339ca91490a31d24cd4725e18551d691570c94cc3253506f88f51c5852f5a4e70dca8e55c51cc957c0a90a92ad6951c26c26cc905593665a662b62ce4bd390a9a66bd9ceaa85687d06d8ea1a751da507c8ea5a53914428e778f20df1e49b0d11660f2bd84f8a39775ec9b0b70db0aa2f49b0b73448955451cc9179153524ac8dcaae57c112a99920790448f2b5b72a3a6a8789e8b3a8e0fa1472aa7c94a27a6a9360ab1364cd552f40fa224bd3bc17f26ccd96b09b624bb96355464a9214a39c28e2b44d8f2554db19254821ea99922d621e64874b9aab854cc956d3548cc1)))
(br 172
(k 8 15 0x9b89baae0c90bd4dd5f0bd0a99b68795f19f1be99aaa4d83e8bd1b92eea38664a1192ab8bc973055b069b81e53754d0f14a29d5514ea39572d6879375244dd2f0df0872847d13e2244e992147664b598343c73a6677814221d370f2324d50d510f192bda921493549d0a70999927483450f10f284db1d43a45086d89f1555ed0f294b70e719204f9b637d9d2841d22aeb999299860ca10a1224614a48a9a6e3c84789b14e0ea2f4a11924f8a9af687a6a6085299d15f35a6657d17a26e57c9504d92a305690d1314254cc8c51e4038abecc98202757b2249b09b3040fa609de5e8cc856ce717e2a6559de266bd84496e6885197b137664c555447d354e423656d3909b2ae5a53728e28e0bd26d55292bd8658458a32941e443caa93a6a84dcd514a524a12dc0bd28cbda8e54c5a52f0349429b95731407d54d0f4d4f1)
(k 9 17 0x28426eaa96a3c42822d5552f29c89cb520c29e22d46f06f2942f69bb460a51765a98e9e9810ca95b28455d412aecf96f25ec585a86fa82bc867c33cb551c62d2f0b7a825face06796aa3a9217e8f87caaa1692bcd11472466790e14721cdf13718e33c31cb54f4116a3867a362bc95045a468f848c8b23e5f8aa8285374f4a4866d375042fc2954148ca39b6cb86f85c89517e2cca50a11669e868a3e6055f0c90df1e40fa4b8539426d8c595b1721acbf0db5545a836cbf16617e25cd129407b25c64a5e57c0f673853a466786d97e2bc955eca903397e09baaaad95723e2825a49ba8e11f21cb511f2ae5f9be28e1691aa282664df62c3c49caf29b89bb0a21e8f867d231794dc878f152426e6f90f1b64bd550aa9522d4956241aa1b639c5f9af23d370b551c26ead8b4a8e074a8e5a9ce14aaa9be5fc26e1695e5471d4bea5e1952f2a38a743d7b0db2f628e5ecd585a85a8f1354304b92842a47886ad2f2a65a85aa8e48c6ad7b6bc74a7a2728f89c86b4b9505791d521e31c3546d8cb12f6ad990d8a7ac28a09f215324cc29be306bdaaaaf93626e14aaf86da5e3042744dc36c738bf4bc6495215e1929798217960c5dabebd812e5f89ea5ebd9e229a06da5e54a8e12a9c836c5f9526146ab7a0a71d429c7d30425e548a117e1e44584a92e5cad225e3242f6748bd99236cada6e0a54bcf131c51c23c2929b9d210e4f4cb15422413ca10e926c1e4cb29413d614a54bc23e5297e0655373a455254b504d9b609b30436ca525c25e7898e2bc1f4528890d13c48b0a49b63c836d492745ac458bf12a26cb543cb70a92ce2e432254b2a246b08aa8f11f22f6c296953455c6488895355478825dbd06db7a3e8f112f1e2caad22d23ca6e0792e459c950b792ab082aa6e5a87c87d32a2e405eacedead268c6d0cf17d0f29b83c89b09b2a4e70a91be25cbf5ec48caf98108165454c4095f2e4b50ccaf62d4f14e4c5)))
(br 172
(k 9 16 0x1462ad330d506aa66aa8a1a5e6485eca1aee28e6a93312f27e2b61de5b45eaaaa385ea866486297eb4824d771332ac2acc5ad22eecd89a8ab3545a52f4dc11251c2acef5dc5b8cf13e0358ab60cef2da4d4d509b4bd0f0ef0891541563e8b72866a8a18a1ad22d2b690a2665a4142458da0de3c836868ad24298a21e064ae6748bd2da999374d4e73044cc34467aee2ee6282acd118e3153702ad7725e71851cef16e688a395b33d0f13517a1a23152f2fc07956c4d4850bd5544d4c53044e83e8448da2d2428aa8aaaf64e8c5344e74e40d50678a35ecd11965cc9f8feb684a8609c610a254d10851c631c6a91e173214689960392143a8c18953326a9425b84e45b47991f4fd6915b25ebd8428a11b3254bd832d7b16d5a47f51c31656c509975a5371632b62b69b98e05ec6f1561a22557333c65a8e5198a18e1ce518538bd0d117a9c817a5186294e42af62f65088d83497a4a99e19e16d214d10853240fab8982171214c51421422725e92ab4a860cf50c3551f19f4fc9ba6a7881de68a1e6b4558bf18a1351372ad0f12e2ee5f82549717e4eb4a12a21e9a8f209d16d1e53539c5ecab8ad89a8c7a66b68b691f2fc1ce4cd3530ab98f20c515b4d4e72845c57d0e70dc91f2e613e54d792ae9a89b1e451cb8afa23e1cd4d4c2ae650a1e1ce12e29c55a6ae68d2827d83097136aba6ace8f25f47946941b6355571531b687a6ace94219d4d5d50abafa6880ab1b687a6ac18508796958515703c92eb885cc4ba6a50863933614c54dcc109503d92a3685e98a11f286157675375c41d4a19a260860d376143056d5a4b9)
(br 156
(k 8 13 0x2be658c50a9abe2865b54133c4bc5b447d5f2fc5cd370152c7adaa09532be918af94103d99e19e8d8af88d99e3f84993619e62baa5a98e0bf504be827ea097e689230bd39c5a839d5b15f4fc57d430b536a7346d44bc91b22b68c892a50d417542fc2fc48cc75041e44b8585412fc950db2b67384d95f0cf50c11254ada5ab5acf8368bb0c569438c7395f2fa4b8c897d48c2944a97e0a733c4bca52d57b036ca92fc36821c369b6304e71cd36a4a8b5040ada5f8db18e2545a9362dc16733cb550c39c36a6556d33c2d4bf050c9b39c5f9b62824a9521b609b39c54d231e44bcb50b5254c575417e5489512e68816736ca939c5f8972f569)
(k 9 16 0x2d24b84dc54ccf48c79024c691fc3e85b49b1e410e6889798a314a1ad255c2f6a18c51fc2864fd6929c5b9b63a833c791cd5849539c2da6d836ca9ad239c7926e0db1d452a7a5f8b788f19e0a536c312294db59c294c7173344254cf2fc31a316b089187b33c950a39b64d9ce16e2946f92ea08cf8b8af612f31471850c9527a678a192f28e4fc56caf9532ae918bc93d30a9b9b6b48246da89199e4f455cc6b224a8df504a12a46041aa798e725eea8f90639924a8af98109503d88f6bd4108112a73846c9357dd50951267c99e04091e0e650c9305b4bb50cab93d21c4f4a19161af39e2dab7a8651c7b11b17612a4388b03cada08766d432e63d83d89310eb3a82679520c74f4a988faae30a7489e9915044dc9f8af8c74f42a54765c51c3553762427a67af62c247ca093f065a8e2d2a09f22d22c854cf91690cb2364bd410cb4fc8175433c504930f62ec718e718e5482cc74a8e4bc4fd5327ac2ada047af63368d88b2be678df07c8d69ce5c4cf17157cbb03d92a3aa409713240a512a5d91b33cc750c7f16d16d32c25eb48649cea184a9852d29b857d710d539ca98af83555f28eedb0a9e805d1d2584950e95b49331c254c91711694f47556d3545b4cb5049b03c84da5e2c24a97339c5b473abe1d219633c790cf255470499ce9b80952ed6139d3f314b5021da52fa28421cb551c5b55303cada2d53f073a6e10e39d6d50c36c4d86a873a8e5b8c51830c5136a3ab627eab85b86289b51d5305f8b55b52f1531a218ab89854dc2d42ec6d9cea1ad21f25a426d850b71d41426d95204d9427c94a2e250cb54f4c1))))))))
(br 154
(br 156
(br 172
(k 9 13 0xa195e5dc34a8f98619e54c33cc34ecc11332764e82be9d93318e2dc54ccb274e10bd9732fea9860aee2bc4ecc32f42f66085fcc14ecbb89d06088d304eb47c5b53f06291a9dabe2b65782e48f93a09d2f55530c2e447cc109f266758af5ccbf0cf1b6c39732e42f4eb01e4b961cc315b2bc1e40f44685d8af5b5871e5bd1770c3aeead97b2e6368cc8bf83caee1e4af122bdb2215e15e3c85792ec383cae64298a0b92666193a2da2b64eca195e39a2b6d29722da674b09861d6a18c6a76b686956160455d7f2f6af8b6899b3a6942ac578eb50d730eb2da2e6c38618eb57c38c6193b5ec146618a9922bf8ad8eb5dd55304e71b657c9995316d4ed870cf6642e53f05b53b2e49f95e2da47c6385848f98b2e423e5cae6554db27455415f5b4c309d8bb9362a653986aa861861aaa5b8b98bdaa66393a0f20ca4e97270859abe2aec5ada2dac18695615ec54d7709db3a62d7f2e606d8eb55d73030d572be6db162bebda3e2a661cc1836c26cdf4ed7f0eb5ccbb81be9d936afaaa60a1e0af33c1ce3ad6d2f60e750cad95e15ebb8578cf5ccc5153085314cb067b0e5cc4889dada22c578488b6b7a6285b5bd234c313a0264eb5544ecaf5ec4fc9d87399b32a75ada0eb67d770214eb664d2839ceb2a6ca82144c9d6ce8875cc32cc3304f1)
(br 117
(k 7 10 0x58456d8323ebc99f56d5f09fabeb08469832a6b997e2b64eccc8b69823065ccbb92aaa816d5541cecfab6579992fd911610bb95723ec1860d3b67d55057b063066093f5cc17e2e42ae5dd0f314df14732d9128c1732f6d2ac22a4c317a304644b95b4644a69532c2bc8ad8b9a7e2be5b55715f54cbf15b2e632a182315815841e410a3c98a0f2608b95b4e71571821c25b55f554db)
(k 9 13 0x62c5dcc199f56c55c678e90ad1723045f9b6af8bb98733e57c1bd56cc72aa18e5a9d203287961d9f0910c72745c98d57cbf9b60cf09d32d910f22a456b220f2628c68cc93aaa9b637a23460860b1a2d4e955d230df35a05f9ceab8ad837d5b18b32cbf0a35357764455583037d7739c5a9d2998748c1a1e15715b5dce730637e43d7b10f13ab9b22356274c1abe0bd9ce5cce92d4314f151c0cab5661cb5584b6899861887aa6c5843c9d10f156c3aeeaa8694bc8d6aee15e13ec58c35545556d2d42aa618618af977554b696a16d1e4c748ce90972da09d5b55715b5541e55f15554c0c313eafada2daab89fac254c13aafaaa8784f854d5f554ab36ce104eb2216a748618c3836c91146d28cc98719b67d9139c1d2af96a3220cf28da50a30c336c5f8cdb22cf86796a91ab624609d18b43dad0b53565fcb5664e957cc186f98f2be61c16aafa862bea3b2230e1be5193319957cc098d2f65f8af85fc7258718766ce708d57ce90c330c738b517e2e4df19536c2fcc099ec8aaeb687086797e34a6d8c08e70629cebf85f8db27431439c39cc32d45f95ec88708d699e2f66d98348c1a54fc548e70ca30cb92da4e9b61811d2d29821825b49f96a18637c9f85c9825fabeb0816ebb8af3842bc5e8cf1c219e37cc30cf0b5384c528c30c91146738489561564683698a18232a618618f22bc2ccc137c910c32f2186cc9c25a823ce12f4e906d0912f45b45b4bfb3254825c539864e8488c30c332a2fe3149125cc1043cc35b42ace161cdb18715e31a2d4664c30449864e8628d696a57ada13a18736d6d1a4bf5553b)))
(br 120
(k 9 15 0x538a110e0b333c284d54f45185b5532fc18aa993728e75829a23eac9553ac4c53b13b5b4bf1910bd5645f9960c3564d509e86aab21aab6a76048b22ac8429895b45b4c54c41924a86194618e324bf0bf264629d61924c4bb19631c324bf16d314eb0c530c09b2ed3b3547916d0bf32c6755915515930cd5275990a31663142b2649361361265f9aa17a19e628c713617e64a6213b2fc4ecb6a7a29aac8c08244a11372755905aa7ab69aa6185f847d831771ce54cbf19d29aac82fd1f27cc93ad87159027c8732c21c678cb56426c6593b2fd310e72762f639c3249f1c6336658c556451c51d9527654d833ac26e26c658bda76ac9862626545ad3b16b604196b796b1995ecc0ab20c5a1e1361aa59a76ccada9e982ab8b695b0c697eaa8738e317eac8c886285084f90f2de468b7aa66a828c8732d59027451a9aac8274cb16ab6829a554ab8aaaa64e84e96ab684b825c7954c54c8b564d52fcc3155055d49654a98535952ae316315535b43125bd5306493acaaaa5f86442deaa9826585545997e14d62c31ec9aaa4f8b69555bcc90ad9436f4c5564eb4cc0cb4f53109d98a0af244d51c626265ab2073953312b68b6953604bf15f5c42da428264b312a648bd04e9920d64c49f2fc3142fda53026084a846982718614adb365b4cb56417ab59710bd57c5a8b6860ae22bec598138d3d3ad3f)
(br 96
(k 9 19 0x759130bfa6eac8aca921862da5e4b995544c1b64786d8fa75aa6061996aa9710cb5cc5f8b89553ac9d82d63ac62cb5aaa4389b19d2e4674aa97f4ecbf67c1494dc91860d9f2de246b89429889f2de5ac8717e2e6738eb31626c284c355450caaa766d88f8918afa7633639c758e49861369daaa17ecf9b6b682d464a462aa044aaa6d9ce2aa5f84d8872d45ac2465cd6b1766189193664830d931c646a622625c9d22760b91d6a182be2cd6d2f6cba7673809f14261a3e50c9dabe648694e6b2e192172e6b3a5bc30ccab16186bf8c58bf98b7345fc5cb3a3164fabe9b86d8bd99d0bdb72c5861992b685c96f4dc30cbda9287ab2ab8a4819465cceada87ab2246ab8b6a86064986b69495cc1aa0488891165a8bd3a4c35b40cb5acaf0cb5bc65c9d96f30ebd8a99830bdade32d9316f5ac3a58730d59061ade2b25b49d97e758658acaf631e37c878bf19667d6b10f1565cd7f0e719917ae89595bc2d65a8b593e1cb63d7b0d52d6625871965fd6d44d554cc2d632c6daae2a6b6867c6daae5b4eb16d4ec3ac60d6d57c15f5b49883ad6d262499ce16f3064382ae509b610e5d82849f2acb918b2f254ceb18b2bd3713707191a3256d16d5e50f5653f0ce8bc97344c44c4d96a2e675826ceb325530db023cc335437a5589b36c3ac4d9922d62accf44c66cd7a7aa38a985a81acbf3ad5f161073b3e1611aceb61d590d28b55841b6bc832ac22c264ab22d6306ac9532be75a1e0b099257c54d830d2ac26d9d6b9a7e22636a615590a997e18533ab9ab27383251327e0b32d689a9254c62cb9ab28782fd4948d3313b1d62d45087587589897eb9830d5f564c91611864c49d8cf85f8c55cc519d62da2dade8b08a15ccd28dc9a55ecdb27a7386d82c28f9861423259d56437ab08db032ac2ac93d3ac5b42f6d281aa59a7a314b55853b43c47c5853b06256d2de6941e57136c36d834c52355d81)
(k 7 12 0x2d6b58bf24661c5ad730bf966b6830d0f11339d4711350d331910e2ada27ac897316f16f6449e9168785e4c8ade1429eb0ea982244e98758443c991872b439c54d911aab698609d58430c98ada9d8739d65f8525731bd585831610c593b22d0f30e9eaae0758b6a765faae2a689abe2e617360d572be1721ce75ac24f53f))))
(br 158
(br 156
(k 9 15 0x1232946044ab4a2be2c2d29910c1baab487389b286c0832d232be4bc33ce75b45b4be981654b50a90a917b4dc332beabe528bd836ca92f6488cc97d2945ed9555421e51c18eaf95b2f6382a3a46d2ada2aa59c6783a96909b5f4aa8beacebd8cc8cb5f4a51222e4c8863ad2af8b707492f12f2cc33c33d2f1bec586592359d5f2ae19b0592344d8a92cc372408a90a95a5671d2a3ada5a9860d297a2a6bd89555434a34a2f62a97aaa86792a578d29550971565e8bf2940c5a1e1e5ad06d92a0cf254bf1ce3684897ad282549b8e7695952e559057c4bd6331c336b195b2a62da2da2acaa8bda5ec3abe678b68b3a8e18726d5530cb50b182b64d8bd58d5502dd6909b5f4b0ac65a8bd95b2bcc30b48d2aaa186554b09692d4654a558c56caf31d3702b64a95f2e5a532a5542d2aa97a047a8e54cb398608f61c2cd6d57c57ca997a56ccd95323caf8a384dabe1d2bf98629c59ac615a56caa95e2c62c6af95b2aa2aab38b0aa66796a0a569433d8b0c716d15361ccf2d42d4d28c358c54cb085aab6ca826c578b519b2cc5e8db58c2c6bf96730d552a52338432254854878858c9f97250cdb09715e2f4e10792a5a52546649f8d2ac634a57c3166dada878aca6e28e2b29b8316d2af634a31658d3768d5f286be94a2f65a4c097d070ad215762d7d13f6048f00b297b4aaf95b2ae1a327eb195b2ae47ada13f55c1ce4bc68d6d58c2f4c1062db55b4c4a7eaf8c09612be5b5472cc312af8e750c32243d6d3025f44dc2a4e758d952d4097b323055f19954cb4b162a62be6959958c0e34bca9afec4858d5f2866657d3061be2c61c229460abe9b959286bd81c24a96a304cc82fd6305fb065a97b2a595554eb)
(br 120
(br 106
(k 8 13 0xa117b2364d82cd7b1364689fada12aa188791abd95f2ae0917556d05504daf6dead21223aab6b022e20c29222c850ae25b5bd58c6141645c48915352448ada2dab48b6b025a9861815c45ec57cbdade3025b55775456426c555a42bc58cb70cb166b481a59f2fc850bd9852da2c8664595a41ce30d7b5c5bd0590aa19928e478b594719909b55d5f2cca1ada5aa26067af6ac9672e25b421416e878916f4604488a185c4c30591124d966b696ab18ac830cb317eb6816ab68bf6649b1996055703eae2286c096d15909b244122eaadacc8955a53b15526c5556311a1157b13b2aa58d5f048936234afab22ae332b185ed3b1b5136b19475a4235592543822dc956040a9bca3367955726c26d95164b3811b55c9b224b35b40c732ab1b322f6c08b6aaea48468791121631634ec8917b46c9b16316957c664b48daac636a30d5f234a10b338a19e714a150c23628657c9b2256d5c4cd)
(k 9 15 0x1d61d65a82dc4696a0b72d45a48d3ac6f16955411a5a82625aac6979361d621e5a454c979d6ac85a56d2f6988b516d292ca90a2922e25b4ad0c117b694564c15a45b45a4c14c459c3053109118259ac62623aca121426c2be9f9632262d251cb6a624297ac28af85b8af9365eaaa17b44c30a2c6aa922af84d8b74c42624689b13110256ada5a996187182ac96d1434c4b79570554bd0aa97a10a608952dceb0a197b4bc91a62b198e06948d3042f44daaa2b457c15f21c8d16e26cad08d2be5b4c12d4cb30c50c5eca190a2543042f648aaa0852f42d25e8ceb024892a02a638b62c0955244b696a9d82445a4b690a5e82bcb725425e2c6a988d244b68b18c10bd1a55a49150c5042145b5632f6a39552bcb54c416ab188d0b52a4c333c0ab9812d24a892d284ab2a5342bc9f846ac65c42e22e2b19492b2bdb2a1591472becd8a395f2b297ad2654a6b4a16ab690a17130418209f3044dcafb0e30e57d6330c29a8d96354c9b5ec2c66458f2d25c4a9a8629a304b7554cd))
(br 180
(br 90
(k 9 19 0xcd15715719b316af9360af986cd8b22f663d475b5992e22e4c082f62f65c865cc48bd6c4e162c2842a4ad70462d6d0548e12e448cc3276b3ab62261162cc33d3b17a70830ce158c2cc9d96316359c9117b1c2c08dd8548911aa304c4ace7043127086195208d354e4972304b35b42b40c2284ad384091922659164fd890b73053151c35e9d8d7ac62c661d8b27e19b2ce62c9117213b2ccc5b0e4fc6bce0ac6b68336b195a31cc49c2afb0a0650da5c8cd0a138433460b161361225eada18250d8119906d3053113f1223346096303698298b6204a96e988c11316f40c56d2146f462c62d8f286b18708c5ada8d93f07093b2c6668d19cd372b68608892c64fd8118150cbd0709222826f4b90bd93b5b42f4e16bc6bd8118150dad585a504c42b4e10bd5b54158c59c5846a8b196d1612e47099ec384d931067ac6304b939d4306649fa62c48668bda624281bed585ca36c48c15b444c679aa50cd8b3e2dabf8b69821ce28267ac60ae6f93f1631636bc9f889859adabf8de22619ab68a0a6242b461636c4614b89aa25e6bd8914137c6245b4b3262bf8c126c5b458c659432e46189d99e2da668e13cc1c216368daf27e59859b5a16eb38b1a86b0a8e17a0c32444fcb9189334a90b0a765f462d895b461c4a859ccf2a4304bd27ea18c49c2ab837d871133049f89d9991aa0cc9aa9d99f0cc90a2aec4b164586a98961c9f99a04535430a568d51825cac6382354166bf859b1262d9918519b6258727e17a6084fcbd35ab08614d5316b1ada2c211656868cc3362b193f3855f6d430eb0889987624584e11a5045ac270a7606a916668b08cd1aa9d922063d2f18f6b56118670ac6066d7b26cc1030cc151c9192f1672ae638cc91b6e5894c555)
(k 9 16 0x5c8564b9754489bd2623cc3164c5a35b42f4b718e34a1e6368bd18e34a0df26c468da31d311591e62624d8aaaa8e282c6d1a8e50c5b4a19f21362da7cb8ade82e4f30898b92345b4551470aa4d8c73e5d50a11221596f4b9614d50604174e11b58537a0ad8509b61c2624c36f46f437a9d8305bd58ca115f1c246cb19bd62da30c30ba2fc9b0aaac6604c7614750c71541633025096d18e609890a68d198631cc496160448c1b64188da9a58d413849506b56130c284bd18eaab4a5484ec0c45e8ac8ac9d62b24d9131a4c10b7276051a766796318e548a39d65649104ed7b2fd3116718e7155f2ce1cea38739671592cc31262608a388a1642ac60922052714bd0978898bf0c72bc8f1412ccb39524c4ad5b5851b509161450cf92da6a90a34657c6cc51d8153468cacb3222628e9898162436aaf8c59312b2cc90a18b5344c4bf18b2153f13b27e1c2579815841a343d4d0c32fc48d6158c18b4ecacb3a28e5b89b95b051d9d26d3b1995643e4a6ac6bd94304888930c48d475b451d7109b0af234488ac9815c42349d92a778918bf0b1a463325f8724dc790bf58c348ac8a1ac632b820b32248d05fabe509890b909b22450ae21422f6f485083c8afa464db323125c850ae2228bd85993b172af94315f27650d8b0bf0b92556304d9723056d09f956489f2da833a62d9957c57d892862be2be382558af96ecc94315f1f233261c951472857b2e29d8488bf5b5c535462cce9892c212a6a87794315231eb08d0bc26082dc890b712417e4d95917b16e9d9aa312548312449363e40caa393b25e5e83e88917e5b851c9193b13b3cd7123454982cc826cc10c792f62cb08e0b12708c59713ac60c9796b1a551cad94344c3365ec6756758426c978b89e66082ccef17b2dca19aa9db562767045c4c11371593557b0c163cc494d113584564c761c3363557b1b36945ed990385236946a9cd63d63554cd))
(br 192
(k 9 14 0x2a85c95226c5b856ce909350d6d17b15a50c50d110b7286d88d564432ac885c9ad695610d8a8e33d312262e4758df50c4d9615f4b558c0a49be4d85ea8616133c0aa5996730e619525a830e4d96a6aaae29a56c2b6a68e929429a4ab2a2b660831ccd3545ec6a8a90385b12946a8da8a12fa186d2af6668618e719a0bf35ebd97f26c2ccb385f96f2fe7485e8a4936b08a95b431e33d5317f1610712b4cf1852d631cb0ade619c25aac6918bd854b4a2b258cbd8b1844a9a56da52dc534ef2c22ae59c224548a1694285890ef0b19421e49b1632dce90b89d211e54b2a5284ec58cb7254b88a1354276678c31893345ec2a88b1534fd6118e13b55c4fd891633a4548c709f98b1ad1636d49f966548e95856d0c71d219a3a41ecc758c354a12dc186ab85bc5ed4730c5fac62ae5844bca98c30c34456333456c3a55331c9b2d406f2a4a117d1421955f428e978c36957b0c32a69186943ad7d55c26ca127c58cc729455cb1838c9b2b613eabaf631c26cc4ada0ca936a4ac25a8d53050f)
(k 9 17 0x654b7aa61a53a4c4ab65c45c5371670bd94aab8b396abe8d2859cc38c399532218ed2b4e0f21d25ab261aabfada2da304a948c1d2528b517b48d7d58c34a3a5591b562d111d21e4694c15b4b38b696a16a182caafa3122b654d6d19534aaca7e12f2ae51c5b4ac98956da505aada624be888ab2caade1426548882dada9367483d88d16e5f48896a0a130425eac9d22d42957d695630b18ca8d296eaca224a8ad8b72f602c94a3c8329226441645b8912d41bc17e2ccdcbca2c91ab68b696f322322b18a15c4d543c222ac96331227e1962f6136b6aae2148d074982b181d2b1ada0d6ac8f22f65c430c46aae624a132233a3a44f8c306197b5bd2f058d0f44462d5712f21455c2350f3a56d0c11af09f3a5570bd9d2b1afa625a538a5281b54ec4ecc3316ab93f04d8a56d5635b458d7d1130895b5892d416a62c6e50f0b51d23365984d8cb62d57044aaec8ada5c431655cbdb6aac8bf855cbf08f1d26d4b504496a59ada39ab8ac66aabe0c717b26d590e5a5ec585ec9b44c48c2de51c9d9560b348d672b6bd8b793b2b659cb546c2f61aa624b546c5bcc761c60c6083e4e931e182a9b2e2fe36a16abf9d2af81d2caafebd8608a9826c60baabd95f235b110f1832fe61cd8abe17f654d8af66aac613b0c358c7459d08d30417e4d9aa27658ca95ec778bdb1213b0bda7667c9b1832dec584dac6448b18112879824d97a1aa62c2fedfa76182b18de31d5f55d55)))))
(br 166
(br 120
(br 98
(k 9 15 0xc489fb0a2ee44c2ced899158dd10489ce989591b45b413161c4c433d4332ab1b2217b44c2f459d7b4c49fb0ad88caab24282f46d0cf9835b446c46d6d19558d1306893f6d559215691130eb048b0a5dd1326236b020b49ce898b3ac627eb68a18b7a260c0ade99a622262fd6d0b6a66322acaf6c8ace5b4c497f58c5b53f0eb143565696d4bd0898186c8861afa6256359c2c6c883ac36ac6bea622d24cc58d6727eb6b6a10f2c6898c890a59c4fcb1952cab821d644c56489ace0af5ec5f97916722615ebdab2226b68a997b2b650c22d6d3ac85345bd065a5e1222fc2361e4a360d6d14725e4dc25eb191b5ec2446781284590a1392458f3445a53f2bc2f667b0aac8428bd30a1865dc22ce727e5f8116b4a8e28eb795b2ae5181ed430bdad25e8d13822dec28b1afe2d29ba5e75835e67c31d7f045a5e678bf58c4bd6f1594cd850bea5e40a6214617f58c6048d86457f58cbd7a45ecb78bd9631634c44cd6d03ca6658d816ac8d88d946c285ece7191605691bd2364cc142368bf952b18c8879142c082156d302b4b821a35a48d8af08b2fa12210ab496eb19a289b4a0ab0692944291e0ab204214b6ade1532ac2da7994a998b6a7e1d6b191611b27e5b8b314e0de4bc1163796723cc324428422d6f15e2da102578409370812da45b56b491b08506d102528b4942b18d2b0204fad26956d2c66053f704cd)
(br 106
(k 8 11 0x2664eada0cb6152f0c696d2365bace27e5a4524c2abe14a34a97922578c69a5614a496e19e122b4a860c3a92ca97f15e5a49b564294d5a665bcc085d85996eb184cc9d2c62c642adac282fc8b2f65fd33133604b79636149b0b72ae5a457c7f04895e2757b0ab8fe5a45a4999632dd6d0bd95ea19a20b75ec605ab0b309b2fc5b8bb58c57a9289858cb705ecb31a41f49d0bf3aab695f2cc675432258107f1552c65bb1a0fe5082947f1b4286b18bd98718755c35ea997f32ab18ab8daac6c48449575b54926ccd)
(br 170
(k 9 14 0x2c64c450caf4bc518a931c4bc2a45ed6309cada5ecb195e18d5ed312f4cf0bd09b09d615a51632de2ee26c63553186bda6204d93a69454af6ca82a4274bd6956d32426646cacaf616eb195f1a55b412222628d7713a8d8acb4a2d25bc57d1b16d2625649d26c69416ed2a5eb18b1959236c697a658b68d29632dc5b4a911b14a31a6955f0b1a86286bd83a8bb92f294b72bd59052abe564bd8a3ada2c6a19d6688c69b133ccfb125dc2ed2f05788f5ed1b08f4ccb78b185eb0eb488d850ac62da1776257b2d22c62c6362bbaf615eb4b820bf5a5532042fd891631ed171772ae4f8d896954c2ae61c8daf658cc31892d29797a18d5bc45ca98c358d4926c54c31cc79530c69365b54958cbd861aaeaf86345ed6f09b1e6abb9e28657c51d6d0b6a665dd7b0b6ad2b7b563f8524bf31a32c4789b2929986354958c9d08d8c6a9258c6929426c911332c64488d88d91214eb18488ea2b2122b191b294d12dccd)
(k 9 15 0x312989a511b60434a648bd97ab18978bd56417a48817ab18a991b2666493a988226b1af6c08d2ab25b8c093f2c6af8638690d1244a90638cf05687d2a458d4932425e8983e9d668af63aa16e3acd12922b45485a4a91a5325135b41b158c26c2a65bac6988a392f3ad7b0bdac646d592da1a22f42c6899221465b467ab20754ccb1a620d144ca9695850d105993a4fc4d83f9533456d0b68af2c6bda926690a027d595b44bca1ac630c4d84c52f17e2bc58c57ab26397a11e191205a50a181b4a1705a56742d6598a719e635632362c69fa860a194e292598d21e44496eda84091b1421126543c8a48a1112da83a15f6d43c8c493120430c5f9425e458c3da862c65e8ca4d8336a1ac630e998c3a7e604204e08791d532244b4ab699a1632fc639522721472ae4fc645775b5a50eb226c48668af5ec07593a5f91357c710e31632ce5ecbb98627e58c58d7b3ac186d28599bd44d6d2a419ab691308b0c318e47ac62f625e47ab223619ab19132ccb716d22619eac82dd6364543344a5))))
(br 156
(k 9 16 0x12a628718bd99e5e8694bd39c26e5b85ecb739c18f4cce73bc39c5f8ad897244c534423e5f8bf8beaf617b5541b42a5553156748c0f2ad89109792212254995554e713330e152ab86885e9c12741544e9912a5670ab0a31a21a2bd85eace4e8790d116348d7b1be5f84d87917f2fcdb10f4bc3445face5494a0d16940bf694811e40f26d8559231692d2d1a4643cdb694978295a52fc3223cace5498ab68ca83145fadad2867cb1ace5ed555dc12a09b22448aaa5e82bce70f20f25546d31412aaa85d89114aaf8b7028cbdb4a3698a05592a7793a68ab26185b4a91233442e6b48b1861a1e0f2ad83cae62e6c3ab22fabd9772d29b86ad692b6a0b4a59c9506d2ce2a42ee55d372c613f4dd5f2b638248c54adad28312c5ace2b6d28548e48428a970467b4ab6a820d294126cc71963c94a0da15e3282057d0af194154329224b8578a32ac33ab48c092a1c14dda51e426e15e2f4bba1eb490a6282accb18e254d285dda531430c254b3b821b6362634ce98959c979593449d0c518631a6882dca5186315ab0bd8d2ab64a89198d59caf12358c2ac34495274911590af6ac2a655b0e246b185598d2da31667d7b16d123634cface3064bcb3aee21e31a4ccab2f6ac891ac64e97a31617b5b5831534bc27448d8b59c59c4dcb39564bd770be96748d632a5553840d16445f9523841b630c30d0f0a92fc2fcd16949516d0af8f25f85fb2221ebe82bcbf5cc13f6942a4b994617ed5ada56d4117315362c6557f1955e4bb89fabe5ed3729456cbb89b92f2bc316c6aa626e2bd7b18b1ce2da2f4bf19547d635541520d297ab69220579225e89513f2a50f0688a939c654aca6e4bad22b210a244e705197a878ca06d8ca368a92ac1942d29f96315e428a92fc3822a8878bf0c8ada5490a382368b480557056d2a4e71c12b29bb4a21e2b29b92a3c85ecd596369555314eb)
(br 102
(br 198
(k 9 17 0x1691694fc2ac508abaf6322b484fa7e9b8b191f1774dc6056143c1122453148c50cb08b096b2be5a49f16f15f0bb5cd632d21d69fa5e17363c5495f169236a197b5dc30e58d732c261992163324509691693441940f655ca927ed49e146ca4b626042c6bb952236a9ae62f630e9b986648b78a18e113f26e524a95cca10bf84bd635cc285675ec778b382a4c92faa48b38a14fce143c142325432ce624694c4ac2b482c6a49c2625232559502b8da48cd888917d0448ab57c3852319143c65057c672f43bd49163704a19892846113f142488a195727e58ca90a489b9773bc54850b12dc8a18aba92246688a1152beb2a21e08791232b6210f2258117b16e48c91152d294a177112648a18ea969123245a50b4a6ec88a18d29773bca109d23617350ceaac664850ca12d2c48b98e7ade2be8d93f0b72be2e6a1ac627e286b1ad2e092a095224c89693e42c6724c09422ee2c6af97332457d23524d514926e48c29263cbd9360c31deb78a92fc17ec7ae626291a661c2186186bda662a4a10384c35bc62d732ac266899592ee87850d6b0b75fc17e45ae628631e709675a444cc7af6d583bca18ddb1e5fc30d73143382b5a662665489992f28659d6906185e8b593e16e618f94c4ca85ba2639eac830d1330654a66bd95e1b34bc54d372be18b2eea9a861c2624aba1e2a6564a1850b2a62c98ade0bd7442ad8914334aac8988ef1522a6709916cccf8a48eb6541c2a9b1699899899a62564bbaf6c38c48e119f57c384bd98928430ca905a49b0896c589091b1254833cc7a4645c5baf61175242f5b157cbf0a10a92a631ed59361c22dceb2d6153654d79b10cf35691af68785b85e87094e3165b8a954c286bb95318f48c7b0f49b1384af85a4d8936e0a5e12a524d50e114957cbd98664ac604daf62ae7799250c05eaf63457750cab46d55)
(br 180
(br 170
(k 8 14 0x2e62661475b499b7625e3129bb16c796b19f2ee5ebc6714e10bd564b6b226245dc89b3a0ab5ddb10a90c33447cb2abd82ac79aa6050aa6ca8caaf667ceb0a9b2a6243629baf660cd9a6e26ef89170bd989286c8aa66ddb518f33aeaaee1a22f4c899d5645cca186758f32a645332ce1bf2eea1af6b6b0e0ddaf6bb870b161d6a18bd8d9b1e34adc8674c534a5ed770f912a31ed287c98ac5889830c3d92ad28c187b314a91e40c51f2558bf17b18a2fca91e56d0b719563c30eea8bd1e663cc92462a8e18f31474cc1e6bda863224cd8f2ce31e59d8b0bd8b715228eb6b72152b0a2618351c2f41eccfa6e32ac18e1ace45d7b18f4bd772bc16f3ad5316d63cb38759676cccf8918b6aa6c584f84f9532ac624bf2da898b68a39672ac23e558a154ce122dab0bf2da0cb2fcca8c78bf755890e132417e60cd5b1e0bd3850f694a18d29431c16246294248d63)
(k 9 14 0x3e8891f20a117b2eed5864b0e4fc50d636d426c59d5f1673bc1ab6d4c950dc11772c6c48605130bfa6e5ccb0aee0bdb6a9b97312f57d8b047cb75cc3256158c62c64897ac6a18b085852f1c2c5862d37564585634fda525418b5ecc78af5ccc8845a8659dab19d5ed3717b62c192bd95350c5656761c47c7792f36a9f870967167644a1ac61920cac493f1893bc3254334ab092a5b416326c5f9920b1992b68ca2842c2708b39631874dd7b0b1992a19a52542acf90b697e6890aca8428a99771e462cac84aaeec38408792a64583c9522ee57813640b8215c2ac2bc5590a0ab15e4092ac78910ab1c131e4d85d8ab38a4a8f20aa2bc2ac5b49b1e41e53f0c358ca943c0af1164fcab18727e4f89b2045486192a09b11e5482b2da95616eb992a1f2408cf04aaa659c2da4daf6618f25f8ca9871676f45793f1b55dc30cc8ac61bd1e4c38af27e17eb1861860cab2bc458ca833a6ec385fac64abd226e4fc4dc9fae625e4fc316d58af18b4fd3712f1ab4dd776d46ac9f89fb02e28b3ac6e094230e54c156689871520692a4795b46256348cc5))
(k 7 10 0x524b69a561c61d572eed292f58c8d8d2a7e03db4aa18ef3549516d1614fc29258dc1254b6baa648b693f18f2f62c29f992d28bd93f3155f050ae62a6c38548792bc9f97b2dd3f5cc5792a58d5b028912b082245494a3e56d6942a4c3af658c584a92bc5853f1f20329c21c26492aa4b2a05b9127c8695732c22c6ad92a6aa1e09b524b680bd9863297a5283c952d28192a4ac6ca8adb225cc56da5195584a49c23121316957b58c26cd525523)))
(k 9 12 0x12f3248f8649415848d8b0a7e1a24fd3712f13f2c627ee6844dab27eceae60cf44c4fce750c0f275b22186b0b020f91372c250dcd322d28c5937286674b3baa286192b0b1a09f9766d8d11833244bc9f8692fc8799e14663a36bcb063da86bbace64843c9baa66d860cc928443d2f384bda1e34463cb399216d3448b0af2fcd29ce1cea18da942192878b697eb18a9a368990aca8585a50919b61b617e3cb4a0bf5ed2f5b45b5951bd1c55b5670a186db6a31250d956f46f52f0fa64843cdb6d421e6d887a5eca83c97e284851811e4ca83cadad582dabda5e578bd85fada10f4bd9158c1b660ce716128697a7ed29d60a9ada2da68cc7b4ad591b042adab18d99431531535dc6cca1b46da8648daa1e2fd6d0878b1b46a394317b4dda50c908b39d676f45b4324550e72ce15e878c9142de86f43cb39370a9a1e59cc916d236558bf14242b2a8998a33a2f664428e62a2630dab17b2cec38bdb1663c2547d17a31e59d8d0aad584a92f0951676358b2dac39c21868d825459ce1634322c797b6946951b65425ed2863cb3b1a1d5324550c9694e114318f6959558d55))))
(br 182
(br 156
(br 170
(br 97
(k 9 15 0x489630892f41d45e4b197a234c10db17e25e229520ea1f425e4cc910bba5e3a84bcac9223e85dc912b6469a22d236c112978b1ad22fc6d8ea5481d4c10912245497ad284885faee26d3b43c23e8792f64c28d5b055afe56cc715f15b48c97b3e30e99836cc758c9d0c589b0bd2252f1962fc7496a33e66c47d63187187396b98b9b262c6bfa5e06d8c9ab287897a661596e58d5fd3b19b3222fe6d8df88f8999bf64466c9d28c1b69193b3365f8529d2be8df88f9b6c4aae17f356e1b96c684db26ac86d99764414ac68b52fd3b13b3a419e5a8e90bb36d230c517e5651f19f32e32ec985dae6059a1e6786796ac5a5eaf82b2c3a76654123274bf6242d431291b3e3ac2d4c757d5b6641bf1cb37ec5b0e0b53a45faee0bf6b4275595fd3b07491b17ebbab6322246376dfafa66cbbaaebd85e86085f95214a629be068982468609ab236664a90c49992a44898add84b8bf1412a491ac60cb56c6fcaf864d9d60c58ccc9235f42cc62d2f625cf059a468f8f31cf35646d771542241f44497a0650ab234d11f21de5e98217a234a9054a463762a4ab1be156658549663c425c5797e52b1a19b2becc84ccd59d219e5a4872cc3320f24091a1022f48725e2dccb03cb3261cb18af2fc3e4c52d40dfa464bccb6643bcbd15217a2dc890cc8d659811a6596a18d29437d992a4bf091222332e08c19335fc4cdab0db5ec39c3563791a5185297e0bf4cc60c9d9231ac519561bf564644e0b06193705892be5dd8d04392f1462fc8d0cb316779ab724d127567)
(br 117
(k 8 12 0x528b189db56489a21464bc912bc39d631125e8979ab17e25e57847cdb0af4bc552a47347345fb1211a625ad0db17ebc85fa662c66b52f3044bc4bce766427622c5797a35619b4ed993441a25ecccab22bec18cc9b64bcc118325e5ec4ec97b3254b1a0b1ad26884897a36c979912a41d458c579a2d6897b321632b2488db17e5e9123566282a4af12f6645f8f113b15213b2a4bf1e4a51590db25e0ea5f9521834bc4bd7734427c9786d9ce5e982d282f4c7858c65afecc98b2ee0c716332d9957d2f02bc5a4c12f5ad146c18af8e715f2c69793b2fcb5)
(k 9 16 0x15b29419e488890adaee4bc679825e89d09117717b39d431431ce4e96709d1465a5330e716ead9a20cb38218a32c5b8c7664a5063999295a50635693445e4b189189189198eea867a5ecc891b1a15969428d8d12f2bcd129435a57852b1a5e9222c60d44bd8d16725e08d105d50f252858c3a8bd36c43d2f694a90ab067ca086948cdb0db2865597a0db43c918ab10f1361b6558792941469195e1ad312919a558c3129192f664c7057d231566d8558cc8a348cc6ace564979964e87482bcb333c1465cc8b2c631d2f12f3144bcbd2d4e11b90c7ad231ed582fd8f5ec4bcacb26d682f4910af2a59109111a1225eb320af0af1a4a91b53324898a1ab3262f6b1b225e4da86f8578b71be1022a4bf23433d2f1f2cc85dca30c8b1ebdb825286085e86d8e73149b0df05497a6784bcbb9222a4d10cc922204c52bc33c33c6f18f10f6649b1e621ebb8cc9e2528aa15928ccf2f56725e1a27c85eb3217a6d9221464684bc21cef1f42249b11a0cb9deb38a330636c97922608c8873a5e15e37c688c159c154db17e548564154a33445d85b9b612e5e8644a90d12bcbf0df0bf72c6652f30436c37d6746ca56341f214636c678bd9991f26294a3c82b2cc98a48838c788db294b48892f418a294bf0c56440a53e59107cb1ec19ad0bd18a739b60e733c14a6d97a14a5f8c54bca90e915915273977087b329782443bd0f2d222b5a09139cbd025e5298326cdb0a52fc36c294bf72cf9305a5026c978b738cc10af2fc204234af18a102d6862ace11a1367c9826f8629c218d72c225b502bdb92d2daace2fc17e21c5790246cb3b226796a03f9364b8911ce7390e578a30ef2ac244db344598b516e14a5d84b8392468f0b32146979a25287795e5f85f8e70e717e25e779a26084bcdb3842a42a4c11992d4df2753b)))
(br 98
(br 210
(k 8 13 0xc31912f464460cc33447c8738a51992f66189d9d616e15e57cc33062947c94a214a9195205913769dab608d3ad3f2fc1e42be38473852986ab8c8ab6cc8bd03c9867c9d207930c3e45f85f9869186195b0c351c9d857cc327e5f92e2ac3e4644488cca8e61a1e0a90795a54717f1822fe9f8c7842a7eb49433ac1e4306bf9692a41692a47910a4d83c83cad248a760df1e45a45a424d5b1e4a91825c9ce6d8e08cbad25842f6578c10caac630ce71692d5474bc2f433c14a489692f4f10c30c32fc2fd5f3441d61c45c8332c88b219e68922de86893f5a4244c102c91a7047939d59)
(br 234
(k 9 17 0x3c830c75825d5b2e4810813222f4911821691432e4792a4e71832ce0f2332c896755c1d6ccab62b660855c7907956ca943c2d2548c10c10bc9863cab61221e5630a917d16919e2e58f2ee28c790a53055748c30c608eb0349522bd6916911a5640db2ceab952618eb06d952234b90b49524d8af83c92f2b2b49227382bd910a91e5ab18f152578b4982a38bbb320ef30d670c8861b326d92f57c57c2443cad29f89f8c10c3079645992ceaba1e1b6152305670b3af2618548c7946578664a91673055718f57c22c6086457931e3c8549722f263caf56c36c1726d8b3986548639d215e30cbf58d230c308d922234348758e251830c451e41e4bf3c43d0478f936c6786d92e2d20f26d8e90548f25198604d9b6644408408ca488c892f2a41b654afa2fa0b25c8eb17d2bc6657715926c152618b91d61d6d58a39592bc18f2e49b15768ce08cf58d9113f18f26c322d1ac65dd691e4e706093f36c12256caf091665910af33213660afa13f31e6d98319117233d570c79b6322abad20919b6a3ace1ce19e3ad9b167146bbab63ca1e2d22943c8813c45509fa1e0b33c4b9833c7397ab48bd923384b195e0b1ad2738b4923163246c8860a1e3c4911c231e28c7485f8e75646455b0bd9ceb195e9d87892f08d0af5a4bf19f159664b18c88ac8f2234bb0bf322ab8b192f3062ae5f868ab2b49ce7590a1d225e0499ce4bc39d691e4b91362441e43a98654819e30c790af665670c13a4450c4abe1263527093b1222fa7d4b19722bc978384c88f246c9f848c792bd6959c5f90210233c3a4c33e4b5)
(k 8 13 0x2ce3c88a244408c166419e3ac302da9723c89fa5e2fca90b39ce2fc2ce3c88130cf915b17a344548fab32152608911361ce14632a978db244245b50a9392caa7e12f4fcb313f5e42a4c10e4b2ab19d6b48b18344a325e0e756cbf2b2b495e0b543c91868868a462d5693848505fc70589306b48b48f95f5470db1f2a18be969332ab8b4ab21ce3063e4790790a92aeb3afa0ca1f233663d571e59108119124431ec89a23e4548ab8c79f256c7903ac851521e55b2fd69714186b39593c5bd)))
(br 82
(k 9 17 0x19114759c978aba764fca08b3a862463062bcbf13b14130d673223a55b07909d30e3049f97e1867492f57c17e3a55b15730ec886d860cb51630db5ed911d2ad8be84e98764468d9f0db6643226d8c33a55748c2fa688c3b22ac82dc469a278b2a03c98e25e758638979d64287c8a92d54106da462f61863aa2a57d0cb2d5230c33c56707c8a91d6b1858c853454151c214c689d8c3336cc91f754428c70db1e2c6ace27e16ae497e042a7e63d411632fca196767c30c0eb2acc6a8243cdb13f2fc30c5f96ac18428214d15043e44096a9785a9d2af85a81e467c8d664304d10812d431ecf8344598bf5f433cb559ca948c47c62462d7d59c74a1e0c359cf155c21e5f4d10d115f30c679e2acb6a0c317d3768786193b2fcdb10f186748a385ed9548c17e9db1ec88cc8bf3c41d28781c49d09d2245c8910653049f8389e25e8b992f2ae166bd8bda6617b4bcabb1611a9f8469e250cd1036c9d1e25e89f84e91a6897eac9410c31d20b925c63ceb50411a2e467a825a8ab8aba764fcbf1e2b186883455933c3a46da820cb322a08e92d415e4fd412fcb9866d9f17e17a5dc5dcd156419e9db2231607c9b69f9770e151dc10b947d8307096e74a1e1860a9664bf30617b30c4ed9907b384db0e13a52356c66cc598f27e17a7889f99f2b20eb4ecab9596648b97e0b94fcc78970cca1e28223c9730c356d99563324f8cc9412fe5f830d990c343c664bf05ca7ea0b7e3322fca0b36182332619f26d86d8bf0b537c5c8ab8b530ce918b17e1c62343acbf4fc23467a820c18bb7053f2d52f57da5)
(k 9 16 0x5ece725e25e879a225e18715e878c892f2b2739a2191344979520bb39cdb0a90d125eb498215e15e5497e9d86d84fc8d05995227e58c8d39cd119111a5f846846952609d60db32c31d0f0b489f9594bd0f11a689c216e234568c13c437c4bcc70b701225eac6a0a5e65851ccb28c196a384d8cb56cab858c8115a3e41e4a951c2a5576d42be65966b381e447cf917a4d83c9525f86782f54132d2f02282ca8ecc81d54716e7c8bd3a4c30748748a959c5982be504f93a49b30c0af39cbd1f217aaf826cf937cc10ad95e31697861cad16633261cb18b338a6185995eb399e0a911661830c5926c5797e9d847c30c19e9191f58c30d3b1164fcbf25e0f230c28cdf0cf236e289d8cf2fc63ace5482fd4125e0458af234bf286186b3ab61860f25f9632364fd5f13f2ceab9025c832aad856c6955f3a4b3986cc817261ace4bc8108d87918eb392f2a44bc0f2b38b390261ad22c60c32cc5c88705cb6a3c84095e58d6733c3a4bd384b5))))
(br 120
(br 106
(k 9 15 0x16e5544cd4109984696a4382d4876f411a4393aa384e89990ea482d24fc5a543214af16915e45966a398d2926191a047aae618790c321c9d1530b751c46cb494327e5792210e1e4a50bba6654ca1936ac825c16454ca496e116b393a13a5aa664fcbf1632d24cc5a4de98d26631ab19a231a58caf93f2b433d57042b326f4790b30b355c166528af5ec156488344872bd690a50c7ad21e4af3145ec2456926d5917b1122d45c4a997f1a25284e98d2f60c543ca516ab18af153061a92bf8bfac64d93f0ac867b22cc97117126d570c315ab497e9d805bb3e0b243abe37667d7332c32c13e4485a4ab8fe13e2fe55922658b2a383f97e26c0af26c51c8f1641632d24d8b25fa76cc8528528f22a64fc1fc0fea19330f34fcb32948905799228e4fc790a52244791a2aa2be2bc61c0ce61aae58cbf4eca1936b8834811ab1b1a52855c8d16e6085a97b0398792947f2fc234cb0bd933304304246c08f2246cfaae4d89985ccab93f1fcbf13e13b2744582dd332bec08ddaae36a6356308d27e16b6ed57664b311f19f55c58cdd88fb06c68b1af61872d4bd8c72aec08cf8c35bc3562ae608ddb0ec699f4cc9b2254933415646c999571a35a42dc244c56054705ba6655c2dc578af9a2b48b896926c5a4ab91e9d85b89b54c122b497150467cab95f1575bd490cc860ae2ab96313b15a2156913b54c654b1a9217f2e2aa9692b25242d44faae9997e0344ad15e9d8c4a8e0d12bd435a413a5b84595a1476f4ab16a1663149f1592b65fa6613a24c4faae2d25249b057a8626ca4845a8eb19ce0c2a36af83f88709113e22c1fc6895a3b65e4af5a40de5795f58c5a58109f55d4704f88d55c55d535245cca494105a8de332c689b5553332d13)
(br 206
(k 8 15 0x4085e959694286538a98bd1492244093627ccd14313311250ccd276b48345332f6276ab9a52744cc9f866aae286224ab9661e54917a34a134149532042bc798579c62dc54cbf34450ca098e14955c6453b2de6790a1a255cad1a531209f97b2a4e31a2376a491a29261826d570bf4fc9f2a66086355704ed99266bd982aa94a11b1ad4fc54cd10c11d5324668d14ec8565457c8d873b0e5bcbd87582accb16927d5f4fc2d22bccaa7e27e5a5a556c4fc1969f99aab9550eb0bf4fc13f34427c8163c604b4875a7e665793355314313f55c564eb0cd5543346f4624cd63d5318f0cb555131530f261a66015e73a26244ac8aaea87142fc46d9124c39cad5a49197b1332b617eb48b493f565bd214322322b48738bd56485182d28a98a990229429448aee2f669455cbdb325a48d16930ccd4ecc5)
(br 226
(k 8 16 0x11b182ab8528af0eb15e4fcbf0c117e33d3b0cb1332ae5f9862ce5bc59d3f2be146ab8608cb5a48715715e0e226cc11532ae7181fd472be2d2a08afa9265a265a8226ab8e2d2854c811522ce54ca51672aea4b2a282266a494727e28e122b484c45faa69985bd5331a5a541169282af899a924fcb561437a5f8b7a2618151c2d41c4b530dbd4cc9d94327eb389f8b557c44c5aaae0bf2d42b47555728654d135a4182abb4a628b4868971302a394313f55c26cb48269222944489d54c0fa62826cc554cc13342d41e4e48d0b5a30446d7b1475a5a50b518e08131ccd62555033d471ceb3866866b261363ac89ade4fd531670988a559d5709991b54cabb222be0c154d5744c4c49d8a9a8666b1a0b8a2633666873b22ab8aba8619a57d3f282d287393b11b2761a2579462625f8c18c3b2275832c688c551cb393315f4ec46d532862a6aba261572a62a69f8be31ccd5a485)
(br 196
(k 9 17 0x19e57cc099aa18919c950459c19a75ac6a38cc8b39af525330af8f33346f5834fc246b3aae1472664fdbd13ac286689195726616354c58d2316755d8d52459c58ccd51c1873cccd4fd9506597e3220b19492ae439962c62bccf18eb382955327e5fa6213614916b05bade16e5795f32d472ae43ace2665f98611a1635044cd6721cb35a42bd632f257d4715f52421d5732c738a997e0b75a4a095329255cc344c16751cab9122c64fc24a9219b2245248d2d2a18266c6a92ca881334b5185081065902cc8a951ca18a31310b498632c75a8e28ead8b3aae2de3325a54744c0af39d1350c9fbaa0659863ad470d14cc2d2a3ab650c1965dd470e750d1327ede8b18dea664fcbf17108f13f2664f89f96313f1162a61669f93e28657baa2c64fd955a450c9b204182469a208b1a2234c10d252813e9f9024899a628c6810e16ec686893a758a518d30d3305bb1ab197e16a0c31d69997e26651d835a416e5a8244b532c628c88b50b718a65986b3809b2d5330b758ccb0cb5a408132d69315130c11330d2528911572c60b558c22d3314a448b18c19534cc9d5244cc5294334452413a26d4955d9914309b022cab174c52c650c8109b2f56933555)
(k 9 15 0x29218644d6327e2d22665a5530b4a26a38b4a864fcc51670b50b5ac60852a56944d4716f2d2a08999635249f8215471bd54c2a651c915a458ce89c95253161431a44cd10a39466194a2be262a99490988eb4fc4c5535642bd671530e71313ac65a8e89826d7b0de9c633c8d1a708f5ecc315727e30c38d4369430d2313327e4f94a147292c18ab9472a68994305248d21c0ee4695e0aba92468b730d672d450c9981ced2a76ab8ac8758b539c66a7e37a6642a56951c10a898aca7e2e26693e0bf3ac2151319aa998a1636b433d7b13b1335645ecd1099ab266d491a17058d157286b88a38bd94917b51cc30c34cc4ec999ce2de4cd536641365ead2aa89889d97e2d254c5a469ca951c55d4944c30ea487399b2e6b8ab22d209fa62b493356451c5ecaf59c13151cb3ad24cca4a26c2855c6d58d2e6a499a13f15f1cc44d7b1a7035a8e4ed7b5645ed5338c17b4ec30c6b10eb38398a9af689846a86688bf058d3117750cb384fdb52aebca926942a65389d95326cbd08d344cd29451c9d8ca9854c45282349996351c525571494ec61553286898528b71365f96a2fe4ec5bc4eace2624d95913b44c58ccd5fc2c6a9889a664ed9366458c2b2e49a12fe998bf9634ec4ed1b63430c2a45dc9b44c30cbdaceab854ad219a5643456950d55854c1)))))
(br 180
(br 102
(br 170
(k 8 14 0x31c4ccbb92f102648bf0f29db0e04db0e5f9161662765fd873140f215637e46a8e28e5498acc82fcaf08d18f43c648aa31e4ec50d7761c1e4558a39772344ecbf31449079b1e50c3841be156c7aa662cadb32338ad8d6ae635a918a395b1c15fd3328654c2cecd8cd92356c63c899bb5cc65c8f8df54c1bf10ea396a97b3225e3cca1b0e4587996728663c32c63d770c795679879ab6a395ec485a879a86b1848d47065a8e4692f2860c926c5f8b19c55ec28e8785522458ca3a460ab23c4f8c4a466295231a5dc4cc4497e2c6918ab34413b1948904493664864af632c1631949b1529197a60851c51c7923417e4682ac6e4b51e41e48d26cf905aa8e4487c85a8a38f92ac9b244d5)
(br 98
(k 9 14 0xcc8c11a218767411661b4ead9612c61ab6cc9881e53b6644cc2053122cb1aa626219d6642a4790a9304b1a763324faae0b717310a9785baa61027991a1522b64093e9f89d861db504090ae289fb125a89f8b096a46abe16116157d3f0bf2624cc9faa62c2a18c4a8e558558c10b097336cc19630db13e2ad534fc0a32dd3f06da7e2bc9f56c36d571c26448893f55c428c12c627e714daac2186214bb96154c28c4dab69d86088d1a5322b08ab0ab624654e28ddaae2be5ddbf0db5cc6657b17b3bddd19b1bb54cb98305995ec2a453ac62b8518b70b333c4f83c89110a28cdb1bf19d694ab13b1362acaf63c28c4f85199e1f2344b715eada8e8782345f8c308b55d110ad8f2ce8ce9c557c1dead98234a55d610c358c13645963182a984d87c93e2ac23ca9204c7911092156548c12ee62481114598594443e4c10f95848d0591a24295e31e304550d993b63c2ada333216a1663f8598adb1e578d1aded68d1b3e0b32bd6722c1526082045cd992ac1822148d1865dcaf16f29d9d1e42346185486093629c654af0af6d58918f5856351d23)
(k 8 14 0x32d992c6b3a8e2c615e26d474c42a4ab9530b357cc68f34fc4fc4589fb8aa1863dad0c34ec35a66d1f372a38b193f50c146c5a5e6b53f13b18b4fdab13f50c3e4408892bc55d877141524edb912f4fd9515316315ea38af99f23e9f822c9fabea1b6ab082fc4688908d1772241e49183e9924da8e1bb48c32cb527e4883c8ab02186b1e458c5b9122d49b0ab2453b030d3b0bc8c92464da8e3c8a38a392326c91115990c309b16616617257a1e1365aa8e13651d5309f0cb2d42e64697e9f861c6f96326d433e4d5050caf09b22c6d42444bc897153f2f428e0c926c7d3546543bc2464d866c9b3242acb351c2fd2f0979de136a3a766a8b22f5990bf08f96351c9d8b9a7e50c2bc56ca39923565f9871ad4fd9d0b34459519d1ad585a50b51562a6648a997ee29020b72fc2fca70b70a72fc2fcb32342352334485)))
(br 96
(br 170
(k 8 14 0xaf1220315896649111a228c49521672265659d19b2b2cc868889952c48aa0aa372899f21864ec136618b1a464da766d8bf0c7af61c16b426d9951d131475644ec6589d9736652f0a3ab26b531089af6a1b4a0db244d292f0c956413648848a4632c18936c9b34a4bca18b72243d2f423444c2252f26c28e8984da767c89797a3322763ca625a82b29d96722465837e3bd3b59d230a317e4ed5319913e33265a5e0892465e8e09991f446a621125a8b792f50d8d)
(k 9 16 0xcb624548b39310718db43c2cca91a339d4714718b56d3b05f91f1a246ab2de847c4bdaf51c4bca3ab228e98862db91e635eb0a76d286d8eb0db0af59cd10bf1ce9783acd17243ac2dca195e19215e3ad612a498b5a28643c5f887a8e1a709f39d470af50c34ea393b324a91d51a26b55344c44c5f82e952cc8a1ab20bf26c4cceb22623e21e75854967166899310d1afe584ab1592262264bc3ca62584c951c15369c2a52f0bf1b64f8cb3ac59c9795e38217e9886642bc98b73009c169cbfab29f83245f8569ce34eb38d617e4782fc8d19228e2fce72cc39c325530452fd311670bf192ac9535ed3b6148513b1b551c27cad92f0bf03c97e98aa6c28a39f22ce4bc4ecf90f9694192988ada7617247cb0873a62a382fd31172172b0a7ec291a1f22623e49b17e5b889897972a185b8449365e96a0f2192ac8bf08d0d15644d85b88d16626c558c916a6183242d57926c2acd10ab13659a26a386882fc6d959634d28b52e53f0bf18d16a214779660bf2cc9b08516a2265645f87d6644516712f26c5f9f209791a4b8bf15e2c231a779560c34bc58ce717e5b9a29d8578b396a32543354136899b63ad4704d9b63ad2f067a2615a6d92f12f1b6d3a761b61b675a7e11a2149f04288d3ac9882bcad1de4c53b2fc25e1be36d131362e50f25c51c51d3b28657c3ac214bf54cab0db0458b32445f8db4ec4bc5f95e147615310584b3234548930ab1266d89f8851525f9d61a310aa18b1aa6173215471431a551d7705dcf9152deaae899ce1670911366d84d97e9d9312a69182fc4fc9dac21634bc89abe17e44d5b0d2a5ea3b0a0979723a9f209333c468ab12f26c7c8f25a82bcd1051da511424468b461a2bb89d84894727ed1b0a214e7564c5))
(br 90
(br 176
(k 7 11 0x19118a2828f870a864fc47c9985b8cf9729f86f88b061902628af0d518a9fa765f8505ad1832bcd6a824eca19536f46dc9d9470c1b6aa08e6b2a0bd51d8558c50cbdb0e1723247085b8d2a7617f4ecbb05d62cc50eb32d3f4bc11646cb185f91e548324a76b45046b445a8659846d4161513)
(br 106
(k 8 15 0xad0e32bc2cc7c90e15f2dc3c98614726ca0866430da71924d8cc9129d8aa8cf2862344d8e7186568b70ad38d3b24455450d3b2bd2f0af0559121552249b6647c84d8b20a095a7c8cb0f92f250c3e55526c28e9d943266136658b22a610aa384db8262c2b6dcacec28f20c2a82658891412b451c359360a396e568665af1f24d91e0dc936cc8b7112aa8a39331672f26646655532c2be65b0a2c87ca8648a2604dac69780b24689f94758c4da5ec2815362c592cec28f25c8a982b654cb19363ca824fc27ea995b28255cb90ad13634e618b90592dc1648d0870c3164894ecbf)
(k 9 15 0x98aa64bc54d3b06659b0c331637ac791617e9f891a3627eb1aa62363269d92f27eafb0a3222ce918918b393b0611221e4c30870cf2a51369c28c619135fc26cbd8cb4bd8551c15e44c81152a188d844c9156c46d5311316746d4727e26230c4bce134e458de38479a7612244c70a8618aa38324e14fc322af95728e4fc7f754810a393b39c134e101be9d94730c50ca095344dab1e40bf186ada760bf56d4115f2ce63d5761c44c59cc32828d93f2a431c10e898c31e444c8113b12f26ca19720794ec28e678cb44c9f92f244f90790811853245e95e1365f8afa5e21c4ec1e547062a7654cbf18528e54d2f09799232c1929784097e62a7e7589d8af2440c51e425e6290233c5ea8e12f3ac1e49b54c54cbf4c42a6286af8a9aae51c2be8d8fe4083c83ca820f2a98a08af245850a08c7a7651ca9b5615f5051b1430cf504abb0e54a2619227c33d4118e13e6284fd5f4bc5e9c242b8a28e19e46c5c851cc327e568f338430cdf1410890af5dc79a8e4fccb0b1a820b922d330629d632c5ca7e5f8998b191b16755ca390ec880cb21d3117250c811860cf1be619520cf2a45e9c2322449462ce196aa8eb19962caf8cc85ccaf32cb1a8e0c70b933d631c262c58c629d6a1862d8f18b58d530c51c29fa5e18a2c63155f032c70b322bcc3a66aa86288d99e186ab866cb1abe204cb51c2fc6598d18f5dd530204cb1742a4e0b922ce20433ca96b54144d89)))
(k 9 19 0x2eb120bf56c2e42fd892c29f862d5305d59c47d6115aa08568b9166325476f414162d6123ed2856dab1c559cc38b09d62ce5786da360db5842ac649c29f8d591b2ce898a08a0ac254d2f26611333c5b8759661b65e87591f2ce64a8e1922fc8884fd53282306adb8a236b0836d8b0da9b65e8739a2079715c11c52c25f91e097b4e48cc8abe51cb30e719e15e644c90cf28215e64b8a4445face9d90a069c688db58c2266795e48c2ae898db39d4711332425e579631872c6648ab50c1ce384d10a33253f0648b74fcbf0c3a264bc58c21caf0b1ace4bccf39c2a65685d9ce6d8ab18b2ce918b38ad2a630eab93f2c65f8b182fcaf6442fce2b9264a7642b2a09736c11318636d570c796336d53191226bb858cdb58497a761ab22c758cc8f218636d630790721749b2c215a3c9b60f267b7a2c218688b4a25e57a8e34a9fa1e2264fc51c48d5327e6d8792ac22c5856302a88b2b4b1a7650c6953f16114328e4d9a54bc2766d8c49722bd6706f13625e55ca988b30c33a4d863cdb3ac5d1e454c37a64499baa0ad6f53b55c61c26d6350c445a544ce719901a48b4440478de3cb7a5683aac29d875a7e5f84edd5226136e2859c3469d9771a551d1325e4fc5567428cd2ac264836c97a1e1b648c7916325e0409b64d8f2738204559365f84d92f32454c648a997e0f23229996139c1ce9f8daa7636aa9873a8e6d8584c915328e7384fc812fd2f1430bf8db3067387b4eca382bce74bc2be97953325c53ac15a55ce706ac7943d5319150c32273823c878f26da8e17339cab0a199e27657873a8e15e4f9921ab54c54d572fd13214c508999263cc685dd3b13b32431461d7744c4ec276c7b0e18f4ed996345d0bf0ab3222fcbd1912462a87092317e3a85f9233158934a09d9922eb8a31a17e9782fd772ce5fc59c8987951c6458d11350dab0558d697e9db0e32a644dc9ad34a50d6344555))))
(br 102
(br 198
(k 9 17 0x11a58458c2aecaa924fc8514914955c5aca4a7e6a86093f54c26c17664864ac6a48ab8275572fd3b0c94fc5583553f13f54c9d83053b2a611aa4aae5283a49d98958c5c49d8c495219ecc88daa6ab8f932c5986a91a54c244e91c210a648598cb11a4484697231254a7e16322433e60c6593b58c9f8c9354184e91892a5492d55f06a98264422454cab85aaf614ab191a2ae2d4b190a0c92c63365aaa60c13243a4a516a99b2aa48ab846b6a10a58d950548af316b096a2c6044b32618ef55cd54ec78432a13e608e9234a519209f25e42b4a1d20a5164a90e92244bd6110a5a84f827cab2fc14a9d9de2b255caf97636cd54fd0f1711524c4c88c90639d2302c49332d46ec2ce5291a3246ec32add8e9234304c955c18213a2cd5723459c2fd57324d508b04d8a961d571672bcb51950305cd0c1654a52345847496a16a648448b518215e649aab1a922c60d558c8d195324724c88214b3654b38678cc97e6aaae0b329259cd52d53b48c332a993125e50c2462d53b29250d7b123087986336469670bf3e53b091a92a9865a5e50c66c9185f887aa61123324e8c11521f25299548c48c5496aa48a4a86c48bf85fc31c5ab12448bd982a485289b1227c9433542fc5e8b712314a31246a924bca19d2b18a4999013a4689b22464b32524d51d217e5dc11abda7617e2eea4a461a1524c93041b958d9f226c48c48c90529823124497e1123a4b54c432446d8950d5704eb122463125f8c790e3125598210e5282958905f9123a49d33a19611e27d7b1121de91982244bd0e91a20c25281bebd89f2ac1a41a4a52fc2cc3bc9d10e919822460c319627c55d233049d09d123304304af21c48c5285297e598276559822fcdf2342fc3125f9821826a86a84d982919120c2224b50225a117f6e4c1325491a133a2d62fc22cb515633e59d23624a94cd55)
(br 192
(k 9 16 0x2a65248913a2ae31d5f0e30793a444860d533569f8891529fb7226c638a9aaeda832c6f23e2dc63860c89122b18a493b14955c9b3541129f8d57142ae9d8b1a8e2c6a482ac6f4fce957c1522cc4fa7e15264ac25a8322355572c20b53a46a832cd555d4957c18a13e38a5496a55d5f4fcbf04da2234e5ec55c9793f694c10418ab9363c8691221f2644893a455cb087c9890f94ed630a96942bdc505d8e16241c62cd610872fca916e9f8af8e116e4ec16627cdf51c26d5305b8ab9363ca927496a0f955c4d8c88b554c0793049b07f0f25487c8a50792a48f51c2c2d2a7e051c65444c4b321529f92262809f2e4db17e3bd3f0af16e2f6598b89dea38b0a766aa1e088936618f90c30bf936608beb123a5472a61d2625490619d215e58c30ce951c1d230879152225490e954c58c3a4448a9524998458a92c6a3b125a858d472ae3e41de648648af2c65aa922ae0f22fe648b1aa6a48a98f917f524888b951c9b35523)
(br 159
(k 7 13 0x5a84687f0bf55cd515710a314478f2244449a51be1165f8bb28e62c979711a358db533e382b3b125a83f827c559c61765f85b8ab32c2ac6face1125996a6a85a992af82ac6f0e9314314c10ea98ac48372c494aca82cc1bc8f6d4b38c50ad91a2b6379d22d66249d9532fcb50558de16b2ec27d5b27654cbf07b166778db3550f)
(br 171
(k 9 16 0xe92d459c63dbb6d41e5910b316a1666a8a70b52b604d9d256cb50b51366ab3611a0d52d59b6bc274608b55cd550b50cf46c2d56b0354b5644c497f66d5f0674c50f209f234c116a57c6a99614e2365999f33c27ce90e923cb50469d226d550793145559d1bf14a608468c544432c27cb311e17f6ec9b354c30c136d23059a22182ce8da9d234a376be840b221e41ac4d8eb234c518f2e623eb597b55430c234b33541be7496a87a8e0ce9952ce3a50f2fa52859d110651952343c9823a442a461bf624246b3826c793a5b5079214b512316a6483764691208b1fcb505f91a1764d89d1e417e3c83796a16a2fc8957c1bb48c9b13a6482fce909f3257335410e58c618b596367c2251362423e37eb5b122c6112b597367cdd91a0de3cc1866493616651c8d0f32fc51cdf88f98627c2346ed9526c234cf89b625233042944f88d09194a6182344d8f25a9d208d2fc6083796a13a6485989f17f26c13a5984d97e0f25a91a449aaaaa920449aa619b51b50619366a87490a5a87c87c8c33a43e4c102c91a1864d9aa11a30c0f2619362f42fc6189b21c1864d9aa3ccb55546745ecc115f2d42ccaf84388d2fcd510a648234c517728e7482cdb518a888aa9821666d4d51de0c50c56451116a55455444982166166469aa61a1e17f3142fe6184795f2ee136234c308d18651846b2a5f9d205197e4697721457c26ca70ca98647828dcb2fcc10c31b52ce5f8b3b2a11a1825f98a88846862a2211a06f1464698ace99e0bf1fc2fc9b0c308926c8f0a533cd548d3b)
(k 8 14 0x21e1366546aaa63246743559b55469cbf8e5aa611b71cbf8db33e32dab346918304eb5cc16aeaa622a637e60a922aa46cc8862b7291891b4a2d464887afa5cc5fcb585c51b3a432a4d8d991a6a848d1b6755551c37c678b52469d8dfa92bd82d5890c718a2fe31ca50a71365aa460b53a443d8910f0c4a1ecd82d5b557d530bdaa63242d4cfabe6a85ace90b52cec48c388fafe2ce6ad89654b39c72d4cf43d9710f5fc47c6389b67d892f60db14a26d0f305550468cf9365a8c489b31c5ad7b355235241ad5fd7b0d548c354ad83cd8731e4bc16e26cd55fd552d41aa0855fdb52d55f15304794a618cb95b3a4314caa22136da8ad9aa87a760af67c3a42bd7b19567da708d0ad99e3cc2bccb0af26cb523ec482f23a5a72d42d43ce5ab6ac4abe2220339226188d314294e906e59536a4697d6246ecf29671d25a85ecb33550f04284d8b3355a715f5acc951d63)))))
(br 96
(br 192
(k 8 13 0x5ecab9335f50f15716351d2313f0db51c5f86193b48c97b4a2a637adc8c913ade95b1bd734648b993a584e709d57c3728794a1614fc2c287a8ed2b0a34a1724ec1f29daae54c33269cbd9b627d4743c5f4266a195307cb7aab88613e2bc126d29d6378be9a51d6b09ce62813b4fc51d7b14725e34e9f8cad287943c07944da515709768cb08d2b1a2753b39c28e55da548c224978998af9262864f89d44c5789b324d5075b6a0b93a5a52e60749862c65251328617a58d3b1c42cc2fceb1729fabe1710e71e41e55f0af93f6149124c54c8995615744c9f13b3e4c5075a7e30e2a6b089d8eb4fce7054c8b39d63073a8e4eca4afa2764fc2fceb1865bd5f0bf14744c61a1e5b8a98618a9a5e2be21d1313b2be5fac615f13e8984ed5f2fd570c34cc55c87b0e2c628e4bc9da1ebe8618c71963552326cb5)
(k 9 17 0xc29ce48c2a443cb9a922a6c2852553262748c28c2a1e57d5932413b34454d8539c4ed5f11326613e9f8bd9954ed0f0e948c8d13b2be276ab86553f5645cc68a86d283acd2a7e34e9d825e292a993b5ec8d0acaf6d289993e878ab9a50e9234a9a46528292286aca6655c56425d574ec62c6d8aca769f8a99575cce7062d7b05f95e0d1234b94fd590b958c06891a9dab259c89aae14a1a261897972a9a1e27e27e17230c9713669c4f8ca13e2b24fd0f10f69c8d1a72fc12f226a493615730c4da7664abe0db4eca4a466a87481d25c99913b3e48d55c30c4cc23d3b43c4c5230b72f55305c85ea269d82cc9d8bf1962e53f4bd5f0a516725e6182ac9da1e5cc59a262e632436ab3a469889d8a50979133ac6193b1c55f05ed31116469d230e43caf8559d25b848c89ac622648d5715327628c57ce925e87936a485c56725e13b5255f08f167226af97a0b93a57350cb5091a3606da765651b2625257b0bd0619972fe33eafa461aa8985fa3ea4844cb52f6a18cca5e06a8b56652f0dda462fc4d9b61bb16a9785fafeb3a76b181ce54a2612318636d891d60cb1b95ed7744c09f4451357d490bf1a22a473da11de1525ec2fc9b36c5ec38ce719217a5a8bf44d3b55c26c21d6719d5644eca9a5e44c654cb4bc25e65b1248c4bcc4b36312c18c1b561bb4bd3b07492f30c30d831d63069dafe36612f2fe4d98625e6584bc9b4ec75aa6a48518519c60e91c65b8b393b18677aa609b54ccb09f186bf97a18f32c194bf06597a898448cb17a1965aa5e1831bb624c31234ec5e85ba26b3b8208917e6f844cdf5ec5ece319248ca918306592330c5f8af59c32c64d7b564d14cd55))
(k 9 16 0x2ceab855d3b54ca38b396b16755d4915750c59c54d1315712359c4d95f4ec2ced3a8e1ce5ccafa5e15f44c5ca86b182ce44d6352422448d534ccad8b3854d13067ad6b3a92ab82ae738b1abe89873a5e2b6b38af8adace6aa8e1ce22619e3555f0d6abe97ac6a1b1204898a7384ed0f3542fc2f22cd3b354b3abe9f8a3845aa62766e4be89d95344cc882a56728e524e714915344c7c93a2ce31e9d89dae2c3aae32e31e59d430d5acea486ad671ab39d47070a46ab89199154c55d874cc43c54d2f2ce2fc56cb3b0e2a63122a66252f3ac70abe9fb8a0449f26159113f2a455c225491ad152998224eb4fc47c9d9725f854c51d63286739871734fc58d7d1630c54fc5998b16b4ec22cb1aa6166a4a1e1852e42cce113a61d5f4bc51caf8abb1654ca48738d519ea1a26b08a385c8cc95f10e2e57139c7f2e22e24d8b935430cbd0b93e53b061c5ea76739234c4664b88bd51c16b30d9915f4ec3544ecc322d530a98e244c136a9b6aa4aae38228ed58a1972186a98978b98f21724e87395e6485253b0c7116a985ea8e8784ecd50b3384136a998e91a6628e3124bce70bf8b926c524e148c30c4d830c9b51c97abe17aad95709b03a972172488a48e21856ac6115f224b31ab22c63c7c86aa92bf8bd4ec2ded597311314a6ad5f07915f3e4b950c26c2dc26d3b43c51c28ecd93691832e9d936afaa6b181ce988719c2b982dc55a7629438ce157c122314e7192276314b909f3850f4fce9))))))
(br 156
(br 112
(br 90
(k 8 14 0x8d4ec234f32a615e3ac5a4791530f22bce92540f2c19461d627640a5e0f223eb189d15b2bc2be9d8c1ac612a62a5e13a08f62c2549d2c69787926c518ea8459872c61e5ad15b0a9ae625eafb1606f57d3b664e930c12abb98b1be3425ecc38c39995f4b4897b1a0f20e24a847b5a634be8af254e908f15e37c61d2f2cd8b0950af2cd7730c186c59ad58d67061c9507492a5792f0af59d7706f1ad0955ece906f4bc48c6b55b59c186c19c125e4dac6638c697f0336dc9615cc8b05792ac6b165dc33ed097d31a17d0c50c5166b9b1645b3218a2ccaf18b61d671ad08b62c0e21ed9b27697ac66782547493610e388b3838a5e0ea7496613b60c97810c713a48f09b183254b38a99d22ce2fe54ce909b4bd7731cbd)
(br 78
(k 8 14 0x2e6978998c760c1964ed9959c6ac30d3b13b664b3b3e25eb18bd95b061a760c797a47837afeb185eabe6d825c9558cc71662f408f31d6336c65b0607f25c6186195e1865986d98e07962ccb59d230d11231466191a0970e95ecad98e17b25c246b198e6d826cdb2dc5ec9785ec9736c18e5fc97564c34dc56c9d82a6c58870972f654cac9361369d9b65dcbd04daf62ee2f6a984d9b6ac98e18358460d5f17f5644bc6dae63164ed771871b934a9d8db2be5dc29d835ec2f668ace61a1e2be28c74824650ca998e2dc43cc325451aee15f2a65e8cb36c1bb48cd5b1a186bd82cc9997a246166999860df15e99996c58918918cb5dd9f59c0bd8f6136a992a1432557731c4cccb065071254c308d1832be4dcc31435dca99a218618b59cbda662cea9937665590b395336c1671c4950790af8e24aab228cc34ecab)
(k 9 13 0x1e5294acb322d2688bc9691672e6b9b16b397b33e1669d8aacc83a5772e61895dcc5ace17b26eccab257862c688bc94118e528a097a4b857a46b1baa09b36c3a8ac8aa2fe444519692543a430c950951d24bc97057ce92c6cc91a564c5091ac66884a84ab163329d84aac625ebb8664df3a42e6cc97b564a56942bc4ec688a525c2bc0b233845987114254af2f461c2bc950af276cc84a97317a4594a55b1a0ba2ce46828c22c7b2826192a18631611a2959915e1b612e97ac6ea87a1411864a9630a31a24686b475163254db04d8eb11a62d37061a7660c22d5f2e687a5ed282f53b0bd22c30c6891a0db17a4594a1162ce6192a18b04695662c9559c2552f2bc21ec18978db1332ad8b0cf18612a36cab17a9db0ec69521a558c235991690aa4a8102d08b38955a45516318b59cacb322d24bcacb4a578a990f095664b705528c306565a52ac05dd3717b58c951541d44a969694c304a9865b8d2891ac663952095152d2862cbb867ac6196d59595f43144bcaf0c725e48d635e5d515906f0a305923437c79aa66289b12332c54c9798eea83146791a27c60d411792fe5cd2f6959929479)))
(br 157
(br 172
(k 8 11 0x32ebe8bfad2d68e0b4a1b61958d304694558f125411a34a304c51144a89d6646942be6084d8e916e618bf1a5315990bb1a5314952942be9784bcaf9c63bcc118d1b609d25c9b39c57cc30bf8db2446946d314304518af18d1872cc254bd98a78861a1e2fccf2f450cbd89117d30615e15ec7af6ea8cc8bd84cafaea9820c1236be8bdac62f646cb1b222c6b48da1e61b58717d2f631e3bd7f17b2ce3041bf3057b66597046af6c39431871b933260860986afb1a17f30c31a23456d9930d5f15f1fc30c2fcbd8872359728618f5ec5ed5f2ce2f6132578915fcef274d1)
(k 9 14 0x67c74b360bd3a5532ee3364bc2f4e92eec7811b54cdb1a2ed98b0c3b925eaceaf8d88afb720c36c4b3b92bd98309799e59c2bce49a21f22a4df5dc67d7963458cc6833d976645e59f2fe2a6c58bfb1a4bd990e95dc4bd7d57c3445f8cf0bd11b6bc6f8c697d6645f59f57c21c4e84e96658cb759c6442c6b3b3609d2c6c8abe69419ecd861b063e47155366419b2fc304db57cc1b1a0b1bbac8aee1464ccbbafabdbca5286b445b3ed28d6b1ab099916131ac78cb8ccb4a35a63d6160c54c5859716163ccc89799973c36c2f52f6357903c5b31992d4c531a30e33c6296131acbace16e18d30c26cb3b3ecb94304eb3e1a22558d34a77aee1822ac5b8bb98625417734467b220b73458d19b6656717f0c6ace678af0cf5dc6f9462c621ea99b61d22ee678db63d7b0304bdb3ab386d0d10d160c9d34a5e45ec152bb8cd9775ec17a4a9deb3b1a18a31ab09832f22f2b19774bc7d7446644e8b08f10bf2863bc9d344314a18ef09d17ebd8b497b3e4c103e9433043c4cc98a060af67c86292a6649113ad284a9910c30db3449d0cbb0631ec894632e1de65ce74bc17b55ccc94a5f8bf86db065dc1f25dd91306bd8528956640826d86f8db1d5ad694a907395260c19e5497e14a6d86d8c7b3e60cd16340748bf6e57b37c6449799e33212adc98a1526b5112d595))
(br 117
(k 8 13 0xbf9794bc4bd7712f0d118acc8c154c51983070dad57c634ccaa697b160c5aa69b9535fcc785aaee6645eb4a2be5a8c51ad625794bc2be35ac49a515f28261a5ec18978f116a4aac6488bb8bbb5663c6ac6d9775ec5f4b9836d37286bdb3e15356c31aa9abe5cd990c4a5e504bc8c88bcb123aac18db0b72fd5306246396a2f2d2a5ecc97d58ca50c5046af630636c978aa688304a5058cd14bc624bd98d36c552a4314d11461166d8bf18a0fa4a84592f2942a9520c528668982d2858ca912a5ab2a17b3445f42f4a9ae634a628afaf6cc85f5ad34218f2f5a53323aa2d2d297d3143459558c17357d991ad15f6649114317d2feaf97a18347c57d372b650ca9bb665435a6655323ebd863d4319965d3330559)
(k 9 15 0x25466d991371ce4898a2745ec60d9d35a18a6b46648d114c10ab073873a862dcc125e71812a78a866781ac28cf112e4898a5e85b83d864d432ad770b72b60c98d6bd95b50c244c539c2ec2e65d96e10f2dc4b8bf0b765d8b4bcd11992ce1d248d5354d232ee2b6c1afe3062dc8f06da6e2d4df19e47c22c2d46896e167624d298a978b38db0b525425e598a957c2a57b0df0bd36c6b445a5e4d8788e70cb2d4b7794910c498e6c436d2317e2d58959c5dc919890db16e322b3b62bd848d892eed28978c498b54da112f09736c5f8b75e43c45fc748df4dc57cb3a462465f82ecc74bc2fc33d2f1d25ab32189664bdafa5284bca916e3140ea6089d12a2943048d18a097254cc952d2837cdb1773a491af60b7274bf045a5e4444bce92d5950afb322661c118431c8797b31abf8cf57c274c39de5e814aea86591a6755f074abe1532acef055b5a4d8da21e09b36c659c119eaf8739de5e9821772cecf88fb323162ed0f11b19960d8d05284e92acc98e2a60bf664c3a66bd88d85ecaf052ae65ed992363aab1922021ca3224650871d46e4a5304b717b26636654d672be56c97856d774dcef34467c8d9630916641b359c9b95f664791995ec5eda516334a5f46957b1b4c5564c3))))
(br 120
(br 180
(k 8 11 0x5b85e97b1f46943e98a2e646c46c61d43314cb9a50c53059d0c509517b306664a1122d28488b895ea19aa1aa0ea60826d9907d304c494218a5c46899d0a904da26b89822a8c48912d4354c4b1aca8624648635892f4b70b516e25e0c496a5096e5e9821960a132cc10638925a82a6739363aabb8c1174c54c42ee9b8550c7aa6458c49332766a8284bd1aab182ee4493e0fa4f8c32f6354891b422c4797b0aa5e9826b54733a312458811424f8c49316249f1258713713126ec4b321021756307d304c501dcbb2544481a53730e44b1213b224d522c0d24a8892bc2766a9891893445eac62ee3444d963304b707995315322d9d0eb19f61d8915e0a12bcd51ad1ad33cbd8b7ae23445ec4d97a60817ac49777046257b095354564bb9896b56350ccd)
(br 198
(k 9 15 0x5043165ba6e50c9885dd37067aee2ee19eaf8c31772bc33d7f4ec38c5bccb13b33d3146d7b0a51d6276619130ac99617b5645ed13354354cd0329d6262bd83299a11e21ca5304334294d11593548b2dc2a463cb5865ace2553102a5955cc32d6b44d890c32621aa0c32b2b7982bd98926c2de89a8699839c3053b262bd88d92a079982bda9232a13a5ec5ecc14ec8995217f44c5dc89af627644c1869d99acc8bb8c49773354957c28c67a86ab82a675b1230c624618cf2943053b057a760c34ecbf0e744d7b12f0a90bda765f94a196898608d513b5ec65ab23355f0bf937362524292669aa2fe2fe5f85fb629daf60bf16a608cb0cd30c5289d93205fa765289dab2018c6b2fd53334d557c19a17a989493046186698e0bda92284cd0bf44cd51310c3524cb6249b0cbb162841a4608438bf6c414a6099a52b224a9590a1244c19993553b0a162469416a9d98235463d894bc1a21a2254cd624c4b3254c528890d5b12bd8b53043126684492a176bdb6217b65c335af0a12445fc9db06306c49aa9b89883894a1316245292a12a6aa820a505d14a2744a99a44c10e66a62c48448508bb5ec5a9821834ec54cbb95f306306c499a564d5524b70911c1294678978978d526c355ab05eb1225435497b565b829d890a72dccf33419e19ae09aac8873a261223555950d63)
(br 216
(k 9 14 0x899770c11365dccd1670cb0e35ed13065865af6a9a623866bca1aee2de9893b2dc4c4c51430af4ec9b3351b0c8aee14333489a360cf54d3161c24416e5ed3b2941aa32c9d6541aa5ed3b19518a4ecc13343125ec32c9d74417f26cd529404d9aabd8cb27462b2a30e0c326d7b28631422461c8b624cd44c18ab5862ace32218a65ade0c13357b0cd26d314cc2e29d89b18a65450c1aabb93b26c5dcc53343325284eb2a136624cd644136c497b4c43545286599a19aa1864952146654bb98a0e213b664ca8caa9219ab89aa18619aaf86aa76609368985ec304cf4ec62aceab86144da626b444c910a52a44c4952d4254cc99a2761316b4cf30ad289a30a6b46289d2fa22659cd697d5ec658f2b221ad26e31589334690678a52d4294c8a76286bd8624bd96e3153117b16e14a4d99a12f62426c5ba626597a05b9ad3343353b1a59506545b97e16eb38cb2742dc59ca52d403d869624871993126a96e17f3543057917b0c16259526ccd52563)
(k 9 16 0xcb12f3ac32d131891891e62a89896a2626398a2e24d8668658cd44c60cb3865a261ed4c44c4b50c496acab660c1624cd3155702624daa66089bb3a3556f0cd0a51222d47993133e5a8669d62fe8796e47c2a4668b51966389b8b5314244529310979c66d4638d505ea5e6596a2fa61cc797f3349b6256313325e26e13626e54cc1153354cd282b184e84d92258c0cf55cf30f358ca506aac666a7618a182ab8638cd58c1836256326d3104a86a8f30d526c9d4cc6686089d9aab18c55659707591b2d612265aae19a26d9f02dd491aa6682d5891aa334a558c55cb1866a6ec5855ca504d9aa66a762c62c66a99d5655f046d591934eca51221893153109dace56412a9d86086094a25559262f68988628c90c3305ed44c5511306a97e1868994a2261aa9d92211b04aaa6b196e30c54cb18c33124da625a8ca89bac60fa2441aa5f94a9d855c9993b35426ccb44c4ec26d335642dd3127427ca986d5491b52ce2c689aae2628db1214e2a62b820d5309b1e4b710f0fa14926c8f1126184c55727c629821861369d89d82fecaa925bac616ea39aa66af61592dca08ca97751c9894319528e2762b2625771132b2a193146d7b067a764c426c759132b24c4a1adec3814a67a7622c529855fca0995089334a18bfa6212f504cf624334664bd896152ca89d8a1af66798232a18ed597f10f4ec6549daf616ea08cf8cf50cd558c60ccf9631476542f6518ca8cc852ae26a97e9d858d370c11869d943030c5fa7658c9b0afa76cc9aa668cf8f28cd57c2be61a7631e5c4a38355e54ed7f0c397f5c5770314c15dc2449b14a3121366099a5183054727628ec4b2a898304c531298aae1220d52e29d94a1aa0a55c49b30e2fee7a261713543326aa26136c48509d6ca8c484ec45ae26a99a2fe6741ce5b932625310344b72f64c8274a1355594cda5))))
(br 180
(br 102
(br 96
(k 9 18 0x3066b4f30ab564c59770f21db6b5b11ad142b186c577306b88da66415eb19f21562fcd117b0eb5dc1345e8b1912c48624f3226998156cb96b2f6bb91351c2ee878c90af14e5ec4f8db4dc551c536235a655634eca90c92460b88bd51c61cc7aa6988b88a91716c454d2f44c2a698b163626a82accb06faa632d3125e4dd7712306517a9b8d558d8915615c0e49f6b46b4d891a1544c460d471b14ec6c5875c40bf6b4ac9711b4d51b51122624dc9f6640ca154793e41b14ec8d1863e56303c9925481f5b113758cbd5ec9b09b9532345e86494e28e5989b97e0bf65d3309b1470f917a4d93765c1d6cb9632765983e89111a6889b83249b65c5993e1f2344624a92fc11a5589f1834dc9d963695d3043c9b1563e88d0a72c64188f13727658c51cf32cc4ec58d373442349993b2625faf617e17e9b826d3328e4ec17e79a6e276bbae21925e8878bf344892dc48c6c57b0a111a324e0a6262c2f629cc3b5aac89b8bda761b14ec97829d3b136a3b5abb81e4a12ee30e1e49b5c41bc1924d8d8a463e89195b1964ec871225e8246a394629cd10bb92f4eca93bc2a4448b893e32abd855cb306526c2244f97a11226ca732413e2f45dd71194a107c9220d7b5a3684dae23e4650458ca53854c4f977194bd2ad4304c5732b246822c48c9133c5ec3cc5ed3b6b4678284bf19e2c657a4619e3cd712341ad4c46b5592e24693e0fa1661832fd37234ab1b43cd9905f91a21e2fcb71772acd109b15626e4ec8d01acbf17632c8d136bb82bc8d58cf904786d0e43a89d88b33c5dc9f2a4c5)
(br 177
(k 7 14 0x23e538136469425f8bd16e3aa26c26ca11cd2f4b50bf2ee1d677d775ec5dc43d7b7dc2fcc70a99232fc9b12317f26c8b6d4306978d69995fcf30695b52dd8d4dd8917f0952dc3124d8d6af69b9aa13625ec488b8599aa1e6bd942079b6ac483cd895ec5ed9b0d56b4b512f079aee46b62a18bd8c1b722f60bf6acbdaee60dad1b51956b4bdb120bfb6a67dad1ad59c6b58f0cfb5a66c74d8f5ec3e4bd85eb5ad2a7636a17a325ad50d61)
(br 213
(k 9 16 0x5d9e62fc54cc38f334a136bd8f2167684b599b1871a162d5338433e798d997162ceb19f19963448a261c212a77a622867143d88f922ca81a51e4bf4eca38bda6ebb86b49b98f5dc898b89d51476b497899a6e9889b8cba8ea3b7e54dc718f2a6eda6267c4dd8b0e144c97b3222631a9b855889a860d6a62d984bdb31d57bd7732a9bb6a66c4c53361c6cc0ab51c9992f3ac3ad3765454c9b8a3bb64cccfa623723cd8b22d890cb0a922c3844a85f840956628bb91a11a384ca91327635a2e25ecc7a8e4ed772bc3c892d88bd95319563c54d8b1892f6bb82ac2adad31ea382ec6cd835dc5dd7b4dca198b0c79776b46b567183362362bb8e29a563d7b4ecaf06b4e15fc5ccc792f276276a99676541375fd3b2cecf83845b96a3125f8ab44c5e4c796762c8b5840bf5dcb70d6aeebd83c9de16e63cbda6631212a3e4b8aeea3831a509de17e0f27057b26c25e77b4a12a0bf5dc7049b1e4b896e9d84d8a384db0e4bd3b50cd5)
(k 9 16 0x3165ec2353b12f28e4ec65d6118f2765857b063d776746753b6b41ad63d776c44903cc5ed3717b51c495dc5851362426e50c950a192a509aa0638f25b8b598b276778c7af62b22a6988c58f32b65ed370e10e1634bda762a82ac9d82347ca7631ea98f2102284469bf18b54d37174c50bfaf63cc142778ce85085792a7784d84d92a5b8f29d9aa057a765ecd56c426edc98d0dfaf630626ebd85f8ab54dc764ca992f306186b3bb61472ac5f9b35ac2ac3144aa3e4dcaf05793716a448aa9883cd4767c1564ddbb3061476e4c6a2622697b2a1570893cd371374bd8b625990899311133769b8b995906596a8985f8ab0812d462a622a656c1f58b4dc5d03c98a9db32276b08ac93b0c318951c284489473bd993548b02a677a620b34cd971ad266bdb3a15663c4bc8982adb34c5330df5dd890c7b3a07992f3ad316241533acadb12ca8a9ab233ac5836c654c5aa6ce9895ec053b2a6b57b6742ec306dd8d6af6dab12bba6e25e1bea9971055b3a16a1be5589b8df1ad1e65c5bb6d5895dc6246257b67c674c492f19e898634799776758b0a733e2f55950c0c962d531b363c316ce9c55ed6103c92f0d6aee6c479af61522044a9c518a70b3a9d85dcef0dda26c48ceaf632a5ec60d594cc26c3cd7717135aaca8611a25e2ac1e4ceaf619d5ecb726d3b35587))))
(br 96
(k 9 15 0x4ed4736c5dca3a2614ea185848919697b5a0fa0a33145b8ea0b9a262f69db5a468891043ac7c9221d62465ed3b3321b6b884d97144c5c45c5c96945504d9f24ec2ad4313b33254b1a0d135a2ee2f57150c2365b82ab322345c49b6959d32a2e2c98c3b1a6653711f51c64d4369426e50da50c363597097b4a1545dc2f4c950c694369aa4d8ab354688b311b1834ecbf8e617f4ec9b15b25e619dee985dc2a8911376344cc6a936778a38a396ed28b886497aa193e0da14e694c18d2b323983692225e17726d1327cc518d0ab18aa39961e633210f26c665bb2eedf9851e4cbb261976fcccafea38bfad60f265c30cc72d6998cd8325ad64cca8bbb4a61c3259f1a565d435ed590b31c613b694cf1962fc27658da50b19b6368d697a14236c75436da56b430d1305599964d591d52f4450db1ad2fc4bc6b4db2841426d8369536b4df2242ace31942ac36c652f431a4bc7188a46b122462e2648aa4d839c51c9bb4ab88bd097844b125e89f634b70b891a6641be368d2ae23283e8552f4614b884397a15630c4389195e2ccc6ace13e13665a5e08d26c4397e229de1231421365588a1711d4488790fa196276b899923425e5dc790d5ae6d68dd92f2e2ac851dad19356599115a509f2e22a82fc6f84dcdb09b2fc9f28427cab11a15e2ac1b64891327ce71b4c54c42764885b815c9b122e485b8ba1a5614b88f208fb0abd8c293617e59d711b90bacc91a0e71b4cc8dc8c725e5dc790c70935dd7107926cc54c4b5)
(k 9 16 0x4bcb0a7635660cb384bc2f4db4dc4bd4362c1922aa2609b30e88855087aee3259d4edd506f96162c4bc1545789522c2d62eb3205d15488b0e9d8898950d096161cc950d8d18906da226241b662d894bc444aba76ea84bd116343254358c19e1866da761b625e9d86192a8884a8bd2b6c484ec898899832544dd2f19151d1113b7144dd8917727626eb18bd19213b58cdb226266c8ac2d599969454c324758e9ac62869d8e158446c63812a618c754cc796718a31e4bc4ed6734444cc6992b08b898d05d6658905d31a58d111541b9584255116b44dcc493b5ec6458f12f12f3226b46b5b9584c19c5063c9524462855445ab13b46cccb4aca82262eb325c47347c8276b3bba2763e58f255611710cf2a5110628889610c559ccf12f3553b1990c52542a42c22892ad68870cb174eb2442262bc28645b1612f61cd5aee17a0c770431cbd4dcb3ac6c484a84a897b0a2bc3ca8ed598730c30d630bb98744c6d4cda5e67858d2f31c15e336b1a5e5e837cb1a76b3a22147276c28a90eb0812bc9513b17725ec397a14727661859d3b33c5e9161ab28697829c6b4c518633d2f4ed63584e102f46596e46c5787f0cb26c6e4196bb8bb8ba6290205932c6f84a8c71242dcbd24418ec89120e30cf17481142124e16245ec7741124a8678cb2f58934a09131c3c8cdb72c28c4b1ab1808b51ccb26c1cd2bd7718e26c54c913142845e830ca11e44a9c21c2c6b5616e366bb98d61d114c4b5)))
(br 102
(br 204
(br 171
(k 8 14 0x2ccb5a465cc31261af63127587088f96b336bd86599b2fe33c61abe19530c6782a4af89b2d42d48d45c469670cf5ed1f1b75fc0bf2358357c57c634a90cb26d9f48c59d0f6256316b18945c6d84d9aa3062d6af85bd832be26d7b30d13091af62dec18bd9b30c530d732d6182306c49d62d616a75b3e0b993e32cb50cb1bc57c879360e127cc944d4706558928444cc593e05db164f96357c17b60cad9d22be62cbd95b624152378bd89f26c46982618bd85f95f58d2318317962cb19e69b8674f313633ac68c698666c26c1365f8a315f2cc6f0b526c8f09b37c5fcaf8de116778af8df8a75ec11a3c98a5f9861de2fc3bc5f986799d20de1cc21ca90a91232f41948926c1bc1462be618de6882a8f32a460c79b1a1464d91a6085c456cc3674cd8f60538f233abd8a90b319eaf8de7c84484e8f31364682fd7f19e0c316467d8d2355f02748d634ef3553b)
(k 9 15 0x31e1363625ad9551c60ca38bdaa6355590c316e63d8b0e906ab7231da532e57c1f49b4bc112295591d215f1de26d592f660a920ab4c43a46a96a38e1be38e186648be9d238e26cd551d5933e62c89861ccf1de37c33c5643798d0df26cab09b1aa5a94a15f33c578df0af9362dc67b0ee1a7615eadaf68d823e9185ab1ec485b8b7a46748d885fd7b1362dd892fc608624bf96a1830bf57c33d7b3542be468bd9aa608b585b8bd91a2542845b88d17b304d52fd8947c3a457cbfb1214a4d9164488d2d4d50c117f624a11890bfb1257cb52f603f9aa5b9965f8638c498626c5f8b743d5315f17b21e608bdafe2a62a46b55f6c42342944d8b58bdb6246abe6a8658678b5a3ecb87085f95226c1bccb5fc2d4ca86795b18e36ca90235b137667af6b38d599f2fe5ec2fd8357d8948d490c689b6245fa5e0bf0bf6344d8c319e61d8d1b92fe6c58f0bf3cc1865f96e31e30ebf936bd8cb97b2f231a18d235ad07f136dcafe1922fcb757cd50a505faf64684c4bf17b1868796e17b0c7afe44a1e2445f9362f62f68798a0de3cc30ca90bda1e4d8c548cc117d2fe16a57c9b15f6c42fc4da1e36211a4d82fc9b5fd7b044b2e5ec17ebf8fe799d29d865c694af87591a44923052b62bd8a998a6086f85fafe57c1526c462dcd1956b57f1cd65c60cd59b157c6cd876d44bc708c5b3e57cbdb36c48336c6861af6468538c33841ec4698a15b2fc5d96e17e56cc70bfb2e69467d893cce94dd63))
(br 153
(k 9 17 0x5983a4bb2dc2d49d9461123a4a508926c2249f0eb16162c9d95208d3a4c90b58b9b2a2d689b12113316122ac8c5afec38c49955cc17e5ead6748978bf859aced59535842dc9d9593548b05db7662c5657b0d158444d730558a997a1b94c5493a467cb9b123126a96118462cbe9730bdac29d8a48e965454c24a622cec4b621d2372b38d52e6262c48c48c197b35af0ac213b59c2f57b09893b2f56b12f316b9b62d583125092a35a558bd1a2488655892c212a524d50ac9892f6a49d22c2ab8478478de20cbd0bd0c344c55d9507497a9893b6c412a2f4ab14248b0e1d644c6753b1ad584a9274234524c90c20bd1a23e57b1b16b561312173624226bd8e160c262d8b1e15662cbdace12a78430d875645ecbf8f95ace90cb11718f2dc234b0a76bd8b39de50c17ad89c234212ad8a621125ac5ad310508894c56732ac485ece933a35a6a8b79675245eab22484682f53b124a92bc6b45247c868b122f45ac9f2dc624c591327654830d312c21e137232b829891317d62c618f32a698995276a48479a23e48d1ad1a226d5911313662cac93e1672dec18f917a2766896e16114a9d952bd848d672f6382b58bd96f2ce5ad591831af5ec24646891116bf9574ecef1612e65acac97b50cc1)
(br 171
(k 8 13 0xcf1e65ec31ebd9872365a830ceb10f36c6588991717b48c31291a622f691aee246cf88ba262f617ec4a6260b9e17e246609163365ec5dc376bbb62ca8bda6217b30657cc31b689b0e17b2342f62be8996762462446aeed884d8bb91a112c49c93542ecbd86486194a2fe6a88b91a4d9433046242f6c4b6254ac6a4830c79b9e61c66c48c43d835ec17661abeb1a6e2ce6c4684448f92ce48cc10cb99b59c7cac212a6a8ce91b0c32363e44eac2186234584529523e4c1163182274d55ed3b)
(k 9 16 0xc9a5e2b2a98c598318f61d370c8aee3245a9311590a50ab14ad7819e3a48d2ac18e558f6e1855b36bb844c618c3936988749431bb18750d8907797a50c64b62bbaa61b12cedf86c5676bc73c6fabe19ecb86f8beb5e57d872fe9daf68d826c913623125b84d84d97a2dce90bd30457cbf8e90b511f5fcd50a902dcd55ed530bf0e92d55f6c409b45cb50a72f660d1f17b1b687b121d21d2d8811a74b62bd826caf8a76c46c4e9306c4823c14ac48da5ec8793660876d890db60c60cc12a5235243a426c5fb122dd2f15320c5089b0bd0bd2a4eb0872ec2f44db56246cd85285a97a3f860c9b235890245596b43a5771d30bd2d5891770bf94ec4a92312c186ac6db12a996e0bf98217674a921773363a5496c4704cdb123b66c4618bf88d3a4c4b5a19164cbf8cd9ad62436cd5b62a9abe17717d372d7b622ee0c35dd0f6242dc7dcd8b12af8af8ddaa6bf86c57709b11a6195f0bb1cb5fd1709b09b29cc196e5faf69b85b8891af17f5eca11362a6392bd83457b234d2ac235a112a48d117ad88d89c21aa2d4d892208321e2345ec878618cf48c5f8d22d40fe5a8bf2f5612a423c598a71922fc142478b30bf344a48b71f24685fcd8b5e2dc2dc9117aaf85e8d8af617e355ad0bf0da43d490bf11a7c9362465ec5ec52b0629ca93053b04682ec8d654cda9211ad68624a55ec2343a5770cd99e57d891894bc3cc3cc896b4524d52d411aa48951af2a4c903db1231257cd7b56192ca82d43625a9522447b1aa678749af23419ec49592858f50d63))))
(k 9 16 0x2f62b29b89ba260659de98836caca6262c60c6b4a1ab2bb864867a868982dd1330637e156bf95f56433c6f97f36d3b5ed1b067a2636c22cbf11a22622660cb51893aa2dcbf2464d832cbf21e1b69188989193647d7b0c194a5481d6508d554c44d7b2dd490cda2648c32d5957c74c26cb519697a264bc5f8449c660d8936c3545bcdb22c25e7596a1225d8a48d516a4bc899832d46db1248c9b0cc889654529232a45fc1865a86f8db44c9194a5655f06d9861363a5832620d52dc23c2955f36c73a26226332988a994e3a465498b065faf69b81b69184d96a5282f5851d36b45fd9956417a6d9950cf0e638ca52a42a425c9b08d136ac84d8a52625f8b5b060a52fd675ec26c528af8bf1124382e8bd112978cbace0bf74c1124b9c61224187190f5ec4d9b62ce5a96e9d87585092f276e98648e716b225592f62d439ce90df0a739c6d85089116a67a26a1ac62be2be26cdb0d9af632ac786d98b2f6afa262be19536d7b3ac5bcbda6217b58c5dc2fc5ec4691126d5f44c1d6548b193617b26c54a263bd950cb19e14238c5ec6fcdab06c49363bd3152439c52429273b2a89a8633e50c1b6ccabe3bc30c30cdf08f1366d8a31132fc585835ec30c186678df17ebd8ef59d3b55c5bc5f8c39991d22c25acaf14a2d632c2c26196b5ecef061af64d839c2f668986b785ecaf59cb58eb2dc5ecc3a86ac830a978ef58448c5b83445f8b348cef16ab38618bf306326acaf69d8b796b13b52428c7497a0cb28c5f8528c33a57b1532ae60cbe97f0bf1d2b58bd8438c332c17a65a46b39de08d0e930c2fc66ce954d6f26d311672d60bb1968b89d9ce0e91ce468cb30c2ecb75ec5ecb79362f65bd4344d33))))))))))))
(vacT 118))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro c hl hr h0 e129 e131 e162 e142 e126 e122 e118 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e162, e142, e126, e122, e118]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
