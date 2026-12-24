import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, false), (142, false), (134, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 134
(up (br 170
(br 156
(br 106
(br 182
(k 9 15 0xb72ce3dc6b4b39751eeaf89db1e2e62ea7698f18e3dc2acef4bc1ce3dcd10b565457c57cc5b125d55d0bf1a5304305750892d4ed1872b21a2c7b7a0c5b325f8d15accf1a51d215e2dc694c33dc638564e49d25a857c8595e2be5b9c632a97b4a3769d99b2d662426c34ae0ae61ee6885ad756258f0c758cc10b52d63b435cd10ac9a22f6c699538ccf1591954ec3a4888d19735655f1331593458f0ba9deb58b5913624b364c61c9d89db2a1875646658b3225d59b1731d1332ba8ba9a5173197305993bc5d5915ac0ed66c37268c875ad7513b2d62d567226c48c99870ed17533e7190e0cf90e71ace0972d4b99d2afab62e60e72e6dd92f1731ce85ab21b966c2d4ed62418d5d4d29955ccbd89787d9eeb186f5970ab3456763d690c10ba9ce18f25cf73442bc0872bce717e68b0e31e0c134457b4aca874857b1e3463a46b58756417e579ce5a83ddc11c1694c4aba1733dc3047b8b365c688c58d2afe5f830db932274ad632a0790c7b723e982ba98d0790a50b994a224c10c1234bf6942ac699a52ba48857cba86095e4d8b905295e34ccb1750a52bce30d2abe5d421caf2fcb53b577)
(br 172
(k 9 17 0xaf0b52f616a5a4af1326f5950f715e32e15eddaee2d66986999e6f428461c915a58d068b2628464c635a32d6598dd9bd18737ed685a8a16e46e5a35dc67ccb8ecb466f55b0a11b936a284b55a5750578e517a4c84c9751a6d6845b1a6d4b50da1612d4e5224ca85a9420f2ad2bf97730e2eec685ab2a48b421222f4448619421731a11a17c4dc916448e515e28439c12e7195e4896a091224d1038cb5684714af1ca6f4996141b5346b9b2663cbf8bfb7a37ac38de8888611a2244508488a16844c96aca8bd8224b51221a257ad2d683684c90a132728242d5ae65ac3a44bc9db0e57857ac60915cc618af34c326dc899394b5614214214a11693426142844b89b1ca448508c20c26896a1ad6846b5c50e517ade8b59c9614995d41d7e45dc3c83cad66845783c93203d9bd2645cb0a6846d0d11732ee1872f6579a268ce72d619918e4c9f62e66146156b2ee7b90a2f62be15f6657b2945c833242b0a4c9ca2f609956c578d365430ed68af5a4645770892e6142c3899172d08b98578b9b0e738738bd58c5ac4d97739430c2bd7334d852d5c119932a1b934242b0a0a307b3dc578e91b41b43d16b1ee3ec7910f0d1132cf969215bd0698c3b9ad083b569099112d0b5a05a4912bdb91a6ca82648b0e92bc112749a6c296a15b5fc33ecaae65dc3444cb0a0f665429457b323a57b3948d)
(br 92
(k 9 15 0x15d15d61cbf82dd5d0da2d472ae66b42225a9bd17b2ee7284b87b94642b221731da5785cce91f6458d306790a1b43a4a53dd8d06848516e4455d32232231ed087baee4b82dda15cd850deb2e326af8b5ab61573442fc68b463a2b58c69dabb868b1e31e5ac6446453b21e1ee5baeed88ad96317308563db11b15ad85112ae97ebf9976dcc782859b37ec2ad616e2fc4d91f16b635732c615d0ed5d57357c5ac2d6c294243c4455d1730fa5b843d751223a4ed5dda105a8fb1a2c785090f5dc528bb8e72dc1a15d5773b5696945ac2662647d90ad88b5088857aee5a8f6888b4a3684446d6f41ee688fb1322d4851bd615911772227d465c65dbb2ce17eb58a983bd6b2eeedb0a35c2d4890768f71d2b58888ed6ed736855d0e70ef1862d5771360916bc30cd317a7b8ae8b534a7687390ab491a2d633e485771530f62e6c787bad609916ad7aee1ee5e85a9a631e1a22645aaee5ec9b6142f6615630ed0f63441ecb55dc1ed6b0b534c344b5aaec883dcd0926294266c796e12668cbbad60f676ad21161da16e4295e1162d65e9ee0fb214d30af1da5ab1ae083b47388528c1361ec888da57830c6349990a4b8689332f4f70f71f669830d1117527a156518bf3b41a53b4bf55c6986987b3ec34cf73040c219e9e8a311235e55cbf3b4698a1087926428769f65a8738bf07b95624c24c9d97e11255ce70952ddaf13317755c4b8fb16e2ae7390a16e39c7d855a6655c4b83696a3d8d339589)
(br 202
(k 9 15 0x970792544c82bc8892e2cc224224e515e5a8598718e52d4d103c8a338c2d4af04596a7383c9ee5083bca12647d0ed1333941748903ed6b2342ee469da3c911132254284b58718508de1de5ccef2ad6b0fb1c65b8ed69455c2ad732ee5ece50ab15e5dc3bcb993d17738ca157444c484d089338c5096a16a888fa608c78704a1132b5838250aba15d266508c89b95a5a50b4aba468518af1da4c8f217b2bc5b85ac952f617eab9667285dc30d6b48433d3d0b5b4a9781563ea422d6b48aea667b85b869ad67d87d93338c2fc4bcab946574ed0ab1736bc4bd57394c11a430cb482fcf75acbb83c8bb8979825f8518b9ad65a45a4b58f2182bb9ee17b2d25ccc10ed10f3057738c74b4a07915e5f93d0998f23044c9360f27481e4af2841ecfb0990f21632e63c9420de608b18858de578c98af5dce32d464c5dc74b3e3221323c87b1d25a863cd1ae62d674a660bf3a57b067cfb17eb582fe55ae62e65f95b4cc3a57b6645acbd85fae616abb89755ce50579c63dc74b1a528664d8b0a2b65ada1071a4218674aee0e334d690908a13bc5f8e330428461cbd83a5930a5285770e35a4af0af58c2242d6dc94a458b99690bf224d31a10979c6dc982444b50619ee1a62fc890c79ee4842fc888448ef1c650b0eb484bd730af5dc3dc71ad252b1a12f5ccb58c997303e81f4f762cddad658c63c4bc7d5cda13041eec797b2c61de1a67bad6b48644cfad6ad8578978bf342444e30e33b425e608c315e77862c970972bc2bc6194a17e61c6991274832c5089b17e618d13dd7769491)
(br 82
(k 9 16 0x3dca124457ce359cbd9690bf5ac3dcd116318d3dc489f631a22ce9214f68b18af8c8aee634e31532c65dd8507695e1c660b1217f22c644c295e7496a3822f6cc8c9ad62ae112bd87d8bf4cc1442c96a265891895dc264332c4912d083445acfb1fc156b5a6609a224b5614e51631b3372684c4abe1eeb487b8ab9ca1d26183a57b3b4774c48c13563dda35dc4bc728689971427b85a9d20d11427b8e96146fc28c5a986342cc97eb5b4a0e55dc2f65a857daf2ae72a7a0b564c71871aee8983d82fcd16bcf70e90e92d64289e92f0428912bcb19d25a8fb0851935ac6c5631a55dcf71632ee2c667c5a987266d783daf65ac2fce939585076b421c6da89796b0e358da5060868922d29ee1c6c2ad215f61c76835eaf9c6d586c5852ee15f2d645b562ee30eaf95e748688891420ab17eb5868abe0c32fd770c31f634569244f7635f915f0adabec38adad60e91da1a272b4a34a618f75dc322d288582fcc157c0ed2fda55dce3071b0e0c3abe59cbb9c6579630429c61844f465304b51af2ee7b8bd85faae2ee16a4cd5f19b2f6b3b5e72b121a162457c30442b422d6adb4acc85cce90768911d257aee122cc81865f9227bb1ae88619770f7157394d10e95ac7d83ec344e50ab30e5fc6197eb5859d7f2d6c7b320f75dc1427bad6c686fc1b4c35acad8b5b361c6362372999eea98d8ac60e51ee68aee2d674b0a2a63dc6bd8f5a5bd)
(k 8 14 0x3083cad60f2ae8c315d1775843ec62d532eeb48c59610a16156b08d112285a10558a30e32846515d2157530410a5b860ad65e8a9861d9163c5d4c797f68415e2cc5f92625ec3aee0b33bc5f8fb5ac9935e67ccd96917568461d910285b95d58b050ad2c6aa60c15fc39c2f4f75a42cedc99109995639c7db42bab1e1750c16855d0baaba5082bc5b9c6242738f7344394c35dc1827b89e9de1262cc468779327dad63eb7a077ad6362bbb0a6345ad6916b077ad6d08c997b33e5dcb1b0a2c633e2c6bbb0a17725d912d25a825c7baee1333dd69635dd1a10bf98b3dc664c598256d6b2f61860bf4bc305bf3bd8507496a0c13bcc30e7344142b59ee32276aeed28af8aead66641eeaf8b987b8ef5ada16942d43a4c318d34431a4bda53b4ae830c9b17e2542555d6846acd08d29a61a63a434ce363430cd29ee44871877871aba3b430cf76942d5ad305770b5aba16b665a51772be5ac25cb56455b74491))))))
(br 118
(br 103
(k 8 13 0x2d4d35654315665c294b5ada294b50a52ad6709502dace438a325ec58a191f17b08b6bc878ab59c28623d1f01ecb559c5594ecb9720a185ba3eba95911f59cb95cc59cc697732a65847853852946878ab0e5564d105aa5e1522d56d031aa996a1e52f156528548b50bb9822a47d5d41f4224b50ab31a156c3823c6b1462245b4792d4a559c0f214ab196a21d5938c1e4548528ca95221e4c82e48f14e5a8b21875642aca532a57c3bd8f1bc2545284799514e294b531d3d055c47952304e52b25b42a4b917a2e658c2e57715f060ae65c85ca7654daf0b95ec20d95087172265592d416a3c8bc86134a608c6b3230e2ce57d991af2eebd816d672a65aca71771b75cc57d9908d5ed5739415732ce506d2a423cb506f30563294bf)
(br 96
(k 9 16 0x1672f69d8b3ad64bd990cb5dc3a4754748cabc8d08155991a6332d2ad65dc1c65e82a95d1957d7941360de748e35f43a4d6af25a4b524412634858ce354c4f84f8d0865aee17ebe8f2b32b390e33259c79059cc75ac9d95328c1c649b122344f8c49862fed084f8c35f55f05a98eb5a7a1f62d25f829d7717e6586893617e26cc71a10b51ab17e438c5b4a58d890eab42be8438bf2c6695990bf5e4e34bc136bc85ec2f4b55e4e30bf664e92942d42dc4392f09130c5dcbf3441365593d25e27c55cbf32c29421c4f97e2d4c71730b55e42fccb3a4b91af2ee4ec5dd6b0558559c621e6982b6879a62a8448cb2d4875d45185dd9708d1865dcd1065abe4ece308716a294bf59c57c4ecdcb3663c18ec9ad635a7457706596a619d212614e618bb18e03094a6897e16a1332d5af1770b563d6932c34a5d84d85298e18ebb8b72d457cb99f61a52944397e71a5eb683bd9b15d16a32c4faee5ac7255318631c2fc43c9d1773943a4b56b4156bb81a4bf4ec4f89b98626e2755367c5ac9d8c7aa6518b485ccfb0329c65fb4a17e4e8274bb9692fccb17739432c4d8bf1b938cb516b0d29c6b998e978b1863ad62d44bd8f4f595)
(k 9 14 0x1f64a89e94e7289b30c57ce31530af986ac8618c74f430e519532dc16e28cfb0b738c4d8c74bcd115f16e1672bc5191f30c57d5313e6587185532a548b19226882243c98e5a85a95363c8f2d616b2d4b71952a4d318f0c35642a65acd31a24897a2ea31eb18a316e1752c6ea8bd344b906192f16e68871b0e52897826d2f12f244528634af30ca996a1225e8ba8ba96a0b51ecaf2e4cb5a428c5c9590c737e6bcaf0d109d31d9f0d118ebf85a8c30b734414a7d99611e3bcd35ac21e62cd31861d2bc868afe9d85fc5cce931c16ab99961ce2dce313d0cb1ce31cb90b7196b6830c7393a13a63ab2688638ac97a18e3a4ac8b51872448934d5f08f13e2a45e8b70779a6618519a213665aa6ad8618cb061861946688cb22c1964597e1962fc7905f8e35b42a4d10538da0a939cc72e45e8b506196a65aea172156688bb0a72dc2dc4797e0792d4234bf10e14a4f996729d614a1321ce2fd6305f8e32657531c2fc5645f9ce1ad31aac84e8a52fc99013a5286d2fc991c6979a217e1ecc884eaea09d1225eab2698728978bf2ea14a729a22ea3445f9c6112344224bf34cb70baada1c62ba5cc1acc722425ecd8d326c564bf12e5a8224b530c1a15cd5b2e4529d204892e294871590b390e5293a14a3c830c970ab29c0f2718749675ccb717315907959cab1865780a52747296e2bd730a765c294e34bcb50af13e0873449734c21c4f8b18ab9ca27c4e8af2945582ce4e92e6182e4e53acbf32d77)))
(br 115
(k 9 16 0x1a661d592cc224afaee0892dc6b8699875655b0599a65c8bf044ab62fa598ea5a834cb531c0afab65a91a61868438c3eaa6de8912da3266142fd792b610a10a3e8550718aaac99e17e6393212213a17eb18adabe6b8564d75d4336ba85babe698b6af20d71661462844c99e1ae4bab22d231e448cf5b5872d41362a8b912210228c47b661725b42a5bd5f419b23c5faea57c978a315b26426423c9716614623ccf61d5930cbd0ac9321ee20411e2aab2488c995b13211e2ee11eadab25e8bd9570bd95e2fd7715956d112742cc2cc4b84ecad90e12edfab25e86528c25c2cc552dc2745189908b12e24428c9d0c2946368ea8c297a4cab21722a44c84e97a28d8f09b2b24bc5f8a344405d1547b9521522cca30b3244b723414325cbb89e2fcad82e49317517e40825c7517e5b85b89d23423421d5b5642d24896d1695644f55b19e5e91e15e0d3564408c79592f45b91e3885782b6baab25e94610e30e5197525e1725fa225a8d997717763c12631c518b32642e8bd1f42442fc7b87b8fabb95b2dc979222fc6989b0f728c26c970d309eb1e4bc9d96631e3dca3174624c785192234cab92616650c6995b2ae8889d90b1f625c3dcb32b65b9722be2c6166b9851a86c784392f0af28c5fa2231e57cab93b2b65bada2d21662ea518ba2dc28c21caf17e2cc678b761c1942bc9105cdc52bd873324c8c38b50499f6598b72346d44ecb90d32d44ecbf1692dda319f0992241025788d1322dc9717b17e67b7e15b67c615731d63466fc972f559214d10478815641a32ccc31ae4c8408990d35659517e05a99e55cb31a62262d4ab9ae1571a4bf2a43dc5f8ca8fa1f615f3acb309d2fc57ab232a564b50b32b65b8caaae6882dc979860b7344beb5e2faab8d32e4e5)
(br 103
(k 9 17 0x6895f0f21a2428a966416b214bf16b0cb1565288508d2fcd10bd2d48b10f0a90bf10f5e4852f42d65e96aba84f8bcb120d75cd530995dc5ccc3051ad6294d11752d6226b689e94a5a88f97916d14e449615aca9a26226b99561732942a652af25f82d42d56b2e5cd09e956234234b696a2e6beaba11a254a98bb85aac214244a2616a9e8664a512a5fb2a6085b5790ab1f414ebc8bc8de1462a4bf1a6284bd07d5741ad1f41f454c97ab2c397a5a82a8b50faca85f8bb82f49961c25eca9770bf5e4a7304634518c691e3042f4850c125ebb8978c7654bc96a528ac99515921e428b6828d87564bd0658a3182418bb8c890a2bd8933658cc39954f461d590b395e304a32d4a50b51215dca992e10b2be5641b52f2a65dca52acd138c294f70a904506f18f5b42fd6b1732e48517a1724a87d304ef17b0d7af613d0dabd94e528ca8ca9a213d344a50a50a52344c8856647f15f0f2254899d6061cbbace5acbc94a53861c6457715325ec29792942948d2fad78bd9111131135dc4a84c9135cdaf6542c2ca96b30e265592d435ec497b2ee584bc97d32aab855ca91990a955c30c68820982468956545a8bd9671776445a9790bb9632ce5ccd130e5e5af17333610a1fd2f2becc8c329411a68ab21122ee5ad590a554c6185291a5397e159222ca95734ce5)
(br 133
(k 8 12 0x2ac6b8ac96b0b72f4bf22c2ac564b597e0bd16e5f9aecc82e4bf0bd2d575057c8f19628c4295e14a5b8294991220af244d10a361c508689a65e8e88beada29423c4bc57c2152f2bca50af15f23c2bc855644bc5296e30e519a25a9c60eb564658b908725c68829c0de6ba7a27a21ccb0659c69796a5285a8a52f64cc2f6528294d12d4e31763acab15b1d66644b8659561774dca730c1665a8b934ce50ac96a0ad89b2d4b735c2f69e9970af0f22bc6f15e389876344d9ae5a94a0634d7294b52f42f416a298408c3ae6378c3294bf03a825c752dcb51422f42ee15ec7857afe2c69785e4af1c6af8b189d1772bcbf2d42d42fc2b92e5394a65861823c5dcb7224b534ce9)
(k 9 17 0x11a5f9a21226985e46855d3042a458c4bcafaf26094a71854caf9ae0bc932528d112a7196e0c12fc6885f8d1294614758cf8439d66087597e14a6595634c07b2dc538d356426c2dcd117e35ca52d4e50ef1a63441ae458bc9752d65f8c13ac5e40eb304a72ac57c294ab344e32f404596a116116b59772a62d6ba97e7599627657c3ac43c584fb5ac88847ceb2ee52996608b593b2be0ab5fc25d5f11a47cb9ad65dc9e8b59462d6ac8b5aea8783388b2fceb17f2be18217e3049d94a759f66885acc134c43c7584689d9ae0fb10f234d75acc11722d20914444f41549b2f42f4650f72ce4848d12a609a677822c57c58c4789f64cc28afab60c297ab595b276bf9ae31c32c57ca52bcb50b90d29962d4a517a5f82bc5f94a31ca1057c8d3041d4b534ce919f2f614a67c2dceb2f6bb87588d136af85285398217213652865b3e3f81bcb315f26c5c832caf136528a74cc1323faee1de29cbb8955ec21c29c9511e7595619f1934bc29453ad657c7f16b09557ceb0b75ecfb07591a2a432c538b70691122bc369d2528749725f8748224e9132ac87d17208f0fe3889b0af2fe4494a2b22bc44c57ce91934bc9e89b2945c8978978ac91257b2a3d96a15e224d3394c3))))))
(br 174
(br 116
(k 9 17 0x624624a997b51c51cafafe16a2fe624b94cc21663d6f1614ecb994710b57c37e5f95f0b551c9d8708509aa32a5aa7ab585accd3325b589051caf93b32a5a98642c2e4a39ce17251c6f56b2761422d59535451c489c2c296606f284728254c32a6342b68a996112a12ad099a648af8b6aae0a3afe3789b30c0de64ad61861863789b2dc34c64ac24685ac8d12a2d65a8b59924f86c59b18654c31cb90a993326c63b121897958515730a30ac4b2a312312b6863ad6655a13b4c10b6b926f455d950c3304d08608ca922d88d88c162462cb982fd576ecbf8cb18b1965b90b17330cb317b17b32c30cbdb360c930459ad6a3857829cc916e1de6198211209f35461ad61921123546490b62cb708955cbf069aae2dc609c63760c955cb587296e5f8708d51865acef2cd3b1892fe13e0c1624bf986dda6ebb86c4d0b3636232ecd8b5354c386ab3ed099951c684618ed5dc1c670afa1b119acbae21c53924e82e5c92d40a1724d51c230ccd0a396a3841c28784496a66b6219a39c618b721619aa3b320af30c234768a33bc3b4518b527c31c5a96e60b1227609f66d7d1892dc858bcaee33e2facd8ba8e5182c48cdb3209f2d4648e7332cba8eab86ecde97952424451cb5684725890910bca8e2e4b56c41b12bcd30dd9af654b51de16ecfa76888524639ce2e638d7709118e1952445c8cd2d42cc655971c664a8ebf81bcd709f2766985fc1bcd72d4c30ed1a663823c8930a4f46996e0d327c624c719f684cc8ef2841122766bb760d52d5972e68786b8638ef65cb9992b5ab618e3344f88d07093a254468ca96a5b80d8922469ae5ba161421322cc6596a23416a728328a1334bf30ceb)
(br 136
(k 9 14 0x724d09bd2d46545f92237e66cc1192122708274b39c235448c246ab9635b4c116ac48c49b116d173336cf97e15b2dc65873ade16a6786a97e898ca8cb3dc19e65853b761deb98579c61732463046799642cbf59d7711316d3043045b5136247b9671675fd5f068cbfaf6608b50ab1aeb599f1d66ec3bc59b565ac54cad9960b556d975d45d4e321c35c32e5c8c1197385751c62f6ca92a1852d6cb8dd9b156c16a3048f15b35c538cb1c6cf94616a32c6142d5890b50b55dda10b52eecaab618f304ab1610b9614342728eb1773b4ca96a1c250ad60c31d639c3041125a8c13549b09b2adbb04d9821225a8b9614304e366d1351c38c3046a9220a33043549162c1cabe8488b562cbe8cf0bf392bbb76d08bbac20d11bb2fc71b4235eb0b1a1222d5850dd8b516b67c51b426087185a8c139470b1206a9725a877876b2a608ca8c2855982489c618d30a488688559821ae1aa5f96aca9ca385b159c2745e40f26b8bf6545c96a1ae395851950ab1bd172cf8da1ae26c5f96a28cc13dd3b)
(br 106
(br 171
(k 8 14 0x66cb899512327657c9e891a925988b334246524912ec22c4897e19a42b320951422d6778e33343342e5472926785c8584e1334c4aee3362be668b9312312b683e9ce5aaea0cd2ce9d8b4866a76c5873838cbf4ecaf96a31eba83b5bb0ef5ac2be488cd16a5ba7a33619a32a334b55dc33589524d31232ee5ac38d470e34ec082136348910bf2e4ed0e30cd6253b23c2764f8cf28e77862d6d0899755b4ed57cc10bb8dda465f848ccd08926c2764d98232a4c9761991c24a8b0999244de8918458499365f9825b8585d11826f42ea3c85f82fdbb48c699120bbaea5f982668b594744c63c31666b1256c63dbd4f4b30ca9225a8cf848cbbba2ba98d025c5d16a44895089215892e4e5)
(br 181
(k 8 15 0x19630a18243c334c765c65cb55d4518304728fb624cc8e10e1335bb0cd1da21e728c28e52c25aa261569082acb48cb1ae16e7db765dc1f65b8cd5842d5853dc13217e5c866942e28e516a36258412a328a10a31f5c50ef38a428c7304394b31de5587793218d2acb90ef156468519f61825087b8cd1725a8f610a356b08395230559de608b50c7284394bf684305692442443dc850b499a122708d09da508558b93bc334728e1142599a69e85f856d71085624b08c2b1a122d1a7a1561231233958b2fc3bd5b0bb97e7db3e16133c584c10ab0912fc2fcb71761de608a366435c3343bc852fc4cb62b38d185faee1ae19a5dcbf62c2d5853dd3b15b072a462464f9962262466598e1ca2d4d7072aea59821ce50d897537672a465a45997e2e628c5085cd2119a5981422cc6f48cb489f2fc2cc5085997e609de16110a609853dd33)
(k 9 18 0x2dc5ddbb54c7d8a999612362418d59d2318b0cd122305736858f28e9e83dcb8b1663c14660b126344f4335bb33eca8cfb0a31e6343858903bd776c4c6b2ab3a7627619ac494719735e67d534cc63c59cb88fa31e16a21460b125c856c8597b62459c6258f48c5ed5f334334d09b138419e376b684d8cb6bcbdb361895ec70b0a1bb5ec65aee1f666cbda461ca3425a86b9821de5c8bd832da163ccd06698f6bc6c5bb624334e1071b42b6aa60b51ce385890b9614362cd8edaee172b88d88e1625970dd9722d42d4cd62465aee07196ec4b3e34230d871890af6c59b6bc67c2d460b42b6865ccd6655b51c17b695af32e12363c56d710fa972335776c448c0f65c8ed2465a8518cd3045bb1207b1f41462ddb107b484b9042ba224654dbd305a118905c90ad89c29b8d78c4b621972cc334d8b1e665a11a331631657cbf2e6312cd84d97363c17e428e1085335b1332585230684624c79536c4852e4684b56141363e8af86ec718a32e6c7b42b684287b07b86bd5f38c855b4214a10bf1bb5b4690a115f2fccd624c14cc316e88196bbba2cd99917707b912a3844a4619a708919825b5895257510b16115b6246bd8d18965463d9948c63cadb365c45c4cc8d18e8b3291abe0af5a431cb497b09f5dd9b0d18cb4f465521089334335770cb5852305a91f0c167d89362336638d8aee19ab888f8c766447d9556d471a332a3463845c837982c48caac20cb16630a7da8e3326155f05b9c26242fcef48c8502fcc111317e334e51eec49711a444c244cb1ee2be5f8b318e24651cef08938457ce328533091aee1776bd711775a40ed1ee5c96a19a1eed7982c4a6e2b60bf0df97eb3b12918664c499518639d5b18948d9b12357c3341ca48967163484cf8c11ee17ed7b2a3a2ba96d0c1625775257f)))
(br 101
(k 8 14 0x56c48d670e15f485830466afa624d8aee16a42c2e6cda462261da3857519abb83b46497e48466abeab8cd98906199abb95f5fc39439432a7296a6787b9a22d67685acf7324182618719923946142a8a309d0c1624624b55b4ed5d40a70214a329c771a258575274e10284eb43c708b50e148c2845593e16a5b99aa387087099a189384c717e9198d18e7685f8cd3ac3122658d39427c5587596e428b49ee18e608136c48f627c559822d56d0ad9231976849d384648919852e619f56c9b09b57cc319f3421da385890a363d5312330a85aea16b27c27cc4a463125b84f9921c285aae09d27c234688758c1334304e50cd384c30ef1c26bd5319242d614cc2e4334334751026183e8c31892c230cd10cf2e48d0e32643ac274668853047293e1de394ab0e52dc3950b0af861624274910d09232756109d3940f2245231a6284cd3842ae6087297203d9726396a16936216a63ad630c913b53d)
(k 9 15 0x5aaea2741a6312ba96a768769721c639c1ce699752d4d10744b9aea4f4c493a214e10699c21c2c499a18b1b15f59f1752e2c784cb1a654335991752ce4f5893940f2678468e50e51ce488b53440c329c30c699660f26b93a708224eb0a71662d2699c23dccd0e71c264ac211f30c2ce6997327a6553d1562fca399e27a2fa6199a778226508cd1954f4be93b33ceb06797718e7596e13b27a758998488d2619ca2ee11333d4718e2fc998ca8c70c72e53d3b4146348468694f41a5471951f40eb1a59533411a33cef0cf8d2698eb0b391a728cd30d610be99a19aca851c65c99973284ef1dab5851d6b5d4c904f8b3a76778a38e335c2fc5a85f9473ac2fcbb9473bc33466d4738c2c2778b39c613e2f22e59f2ce5fa760ba33262421ceb2353d33c2d4718bb9923acb71712d663c47c4d8c71c62f64ecb597edf8b8969091172d8848b322d26553d16d5d45c55f66c2e41a243ace44c4dc9997e11351ce316b2be62d3d62432aa493b5dced55cc1)))))
(br 114
(br 186
(k 9 16 0x991862dc16ac38fb0a9182bca8ede835e658e951cb9064d110f25a8995642fc15661a8e0c351cb70ab4bccd0a71a20fa5a83449939c344b750c3441f65b8eb50c979c237a14e1025b8304ab0919965f98666813a2acb72cc2743357348ce14cdad0810d88cb30c5b9721960a71f42e96e0e32c25a85ac7d1f6348658c3265bd2a41572a47d1726084cc5582fccb30ca90ab99914e30ca933ccd2b219607d4f429c87069ad607b174fb0f21566699628632ca39335844f45aca703d8d31743e9f6479112a44f488861933584953857d01c85845c4e31e41e5b91a2d28ab8791c47d09190f224136449471b43e81665f9122ac224794cc34c918bf34262434c2ccbf2242fcab5accd09990f2ae3e2c78f8b4ab89b91ad2e254c5bac26847d6f42ae598878d797e0bf214c49561232fd574cc22455986669820c11a16942ae598ab1e4157694c134234b7a4c87d83c96a0b3176cc8c316a4c83c8890792d5870ab16e2d56b1a2ac82ac66422455d3d184d89662bc9510a7084cc5ab5e112878d7817ed7a66428d7b72d885a9d216e30ea3943266173266d0b625c42dd331b151cfb2d643c24c4396a3d82e2998f250ce96945acd30c796b2eed8860ae2ab825db110a0f64cc7910f34c6e55738413312e3ec850dad88990c31324cc614999232145ad4305990a21eb991f2eea38c20992ac7d89997e2d4c10ab0fb1ec99873aae11e04d2d47b0d755c5fa7a1f62ad4309e8c269912c49726a812f264d11b513226c36a3c8721320e4892d55915207b1561366bc9908755c55c9f32c17e1e4cb2dc32cc31f537209e97e4485b9570f62249562430a2fc791c95cda5354b90a70fa17318d2ee2ac7732c29cd3274274890888cb2745b9a209e8f655ccb2e430c9538409e8f63769987617e30c890224932fd5704f9476e427c438b72a630c9b14747d7305d0619123687d29cb9304ed)
(br 216
(br 112
(k 8 12 0x1a250c1d666897166b08739652ae2ae295890a719e2ca30cb35853d0d72761864a8bfa6e1865ac2ac55cb351d130c30ef4cccd0778d35ac30cb5922624b0868aae9e9aa1a144cab82e6cb9732156b3342ac5ac8594ab3859ac299866866956a1851d4305285b92241ad62d6ab851c85952b0a7a65861829d852e651d131a2888b39732c630e634998e731ab296128e266b783dae60d1174913ecb30cb186276598778c31962dcab5dc2cc688ef087963614bb99652855858cab1fc8795733d2f)
(br 102
(k 7 10 0xab0890d70ab32c3a4c348c810538ab1122a50f0a913e5f8b1956608ba0b316b2fc8b0a929cb733c35c578ab0ab32c9781e4a72ac5fa5e14ea183044494eab99e25e059244369d208f2acc130ca50b327a2766983697e51c2941842946d2fc2765acbf13644848848cbf224d330c0f225e5f9660de2fc9b98256c2445fc8903793eb98b993605baf65fb1209b13e448d2922c6a469984cc4ccb3136608999720e31f438c8b244244c32acd5)
(br 82
(br 136
(k 8 13 0x186748748cf64c5bae619e35c8918d1121aeb9ace26cb51532f65cc31ab38c3ae6978b3ac655838c5baae61c2dd531575ec2dd6f0cb14e196618ab59cbf0378658b98de3b8979a21861bc890e926cb50654915ccab0559eebda8e0ef1c61c66145398d59c4d9560f731a55cd707929c4d859a5e5a84d8d524616a619d214e0f2748ca92208929c48b1a2febd84196755cbf4ec29c224b509b156658184b53454305989b2d42f65dc5b85ba765f89519717e7483d9366185f90b10b6145b8c28bf2de6189b35c2ae5f8f734537)
(br 106
(k 9 15 0x21e0af07123c2c86d2d4310618b5224bf0bb8890da16e32c5908f16e4d8c297132a3c96a16a4ec8b08d17311626cb74cc11a918b530d931672fd332c659459d8f0bf1d230d370b526e8582fc74a46a4859cbf0d13725953d12316a1865b9d231ac7a761860c359d4913764c59cc6a76bb89e8f719510a74a8ebf859cbf02fc61b32dca1e1963725f9560b72fd8d08791259c59cbf05fb72b98de15612359cbf214614778fb0ef122558635b92d4244bf4f443c5a93d09e96e43c850b53a5470c69ae3327d89998b0c33a4bf0b330a1665f9de9dad630a664b28d09931656bc17ecc8fb614850972ca112cc8b996ac683785ad8d1864ccab0e31564686592e2c6634a496a278614b50892fce906f1860bf4ec17e9db1ad7aee0cb0cb3ec2e6c297e4282fc855dc64c16ac6aeea4823cab1de32c5dc6897eb292297863d3d0b316e32d470b75ac25e7696b0d117762d3b2fc9989da6e2e626e2dcb397e0bf4cc22cb73a4c8a462ee0614f45bb12524c883a53b28e0bf38cb385dc792dd49654525712d557)
(k 9 14 0x68a5e718bb04881e4c138d2f2dc27627d5716e0da1e41a88f4bcbf09e85f92355c979820f227c439131774bc7103ca922ee9793d264cb0952261bc6147b9962fc0de608bf1329e8c985cd7f09b2e62248d48c1a13365dd3b2fa0594cc26ad64897e05961451d7327a13b134bf1360b232a269125a9d21960e24ca76c699316c122c68de7d8748c69962d6478749125a8d28898cb5cc970bb85b264264b316723c6095616632d6304ecbe96b244e92fd2f30c1492666b830d3b0bfad630d3d2d465c30d3d4dce90991669782d461a5e68855d3d02c8792d49e9d230a5dd2f1732469999685860860b321654f41127b93d2d543163071ac68588902ac9961c42ae610a2d5930c31322d58d0e08d1ae68788504c95625c5fb1acc85ad0f09910f2158d0c110b1c4b529d2f042d8959cbb80de214c12fd3b28e50c4a85a88909921e7185dcc110a5acbf14716ab9a5e64459cc78608992d45f97d16b5953d55ccf)))
(br 92
(k 8 14 0x55c7496e1569782fcb709930a979ce1652d63a49930c31a9e8b5b1218955d4718d16b615330488991562fc913ed7f1932e299863cab16324c244b74bc3447d855a66c48688932462dd570fb0912ac4ecd317eb590a063d3b5dd8d18d55c4f56b08534a175850fb1570f75ac9e9120ab21533625b913b31e122b5848a7a2ee614d7a5e34c0da6889955d6535425ec2830c8962432d5707d13b0fa6a86a8da624089624c11962eb7219630450d89754ed)
(br 72
(k 9 15 0x7747699932235ab085a9122d60c34cd6122231a5ab4211a3b58505b92f684bb8978c3614d10c28a3af64b82fc9792e5257704d9d26145dcbf18f4f42fd6b48c177634c296a19948cc297e449aa1473b43b56b1850d717eb586b9612d65ed473542c25ecb5afe614c30d6888a6ec2aee6081327486b985444b507496a6982dc73a225f86588104d2c2524b504d8e911e229125a86530a255110870a49d24bcb5264c30558ba185174b7132688b082eb4212f1f44a96e1861865589f224684684892d65f82d42d5733a4276d28b797f4dcb195713b5acbf48c5cc342748892d4136748952bd5b02249f15625c5d11ac29aa16109b3dc8d1771731664686f4bc5956b03c96e2c251cf71612fc2fd570b29eeb582dce30e323c7783786b1265f87191297826e5f93e1a226e449562ae4d8ba254d50718c319658d2f05aa5e439da1731c661430d671bc1aa7b9375dc2e65aa5e08b3545b97e2763dc6193688982ca85b8d310b32c264c3059c9d98665432ced444684990c319655cb091a0cb3b5852d425e4c88519605d614b73441872f62e95623461cab97b0e358c47d6b2ee2ce38d730559968984bd854f4ed0b505a872768584e90b35ac8891a12f4449908d594c33042ce5cd950c696363c276bf92f5944ed110ab5ad851470c3a8e5acc168416e888cf8c309b1112fc970c31112d462cbf2253b08551c30cd0a92bb85dcbf33e1bb5ecb99634442d45baae17e1bb2fd3b5ac2dc558559372662dcbf0932bd6716b16b2145fd654f523355d1)
(k 9 13 0x4d8970125493542e9322042dc67821e59a5e50cab9320f658408733d2f6145d2a44486186a97e09f15eb08578de468993542a66a9360b32acc34cc2642fcbf1bd2f21c21c67ac235c1ac5998626c7491a878448449da0e3136768524bf33c8d09b2ce4caae6082652f1612dc2261665f8ab16b2ec619126a84690f1771775fcb096b06f55cd50bf33c889824a819e44461a8e21e409522d429d6f4bcb39870991a213251d61644608444e32c23457116708798697871132cc91a182bd9af2ae35e55c7927ab884f4896343163cb222de31ebf9570c15ad990ef13e33c48ccb12f2bc0de16c410722ae3c9664c9aa0795844bc1c4b52046e4c12222657d0cb16a2d4658c326e54a2216e4dcd10991126a8678b70a90cf2d51105d8ab224d53dc4445fcb09332d66a8cf0c7a66444b59571612f655d3b26eb3982186099ac26188799e608558c31ce88867867982444b51491734449909b0d71e42925a91233c224b31326aa261112d4448d50891320ba1864c952598448b19992ae599a21a21023422e855a22548224b9902354b518d2ae43c9933c2ac5bc34471aee58437a1e186354b505a99e5cd573052f6547d))))))
(br 198
(br 204
(k 8 14 0xbf0dc93357c1a2ac87dabe2b2c2a762464f58f12317e2ccd757cbf16e0c32fd851671ae678ef4ed6b15f1235654935417e9182c65f89519a91899ad6264d562448c334214d11225f89993d32c2466a85fa66c48b58b59676249e8999aa5b89e932ab81963ec9929408910f264a530c708cd2cc2e630c6691217352499052932166448b2922c28af93b1664b9aa14a0bf1666a85390a4482cd0f0a52ac9909932a3b4b59892a4cf4bc0d748c4dc1955fcb58a2624bf30ca5189149266919aa7481d65599e39d43)
(br 72
(k 9 13 0x50c9e9326584c8bf13d17e65aae17730a27a5ccc29864c8cd17e97850c979ce25e618619d619630c16e4bdd52ca599c21ce3858558425e5ac619f60d123c449562d43425655f1d14ec12ed0a5e0b71de55ad65858509b9a15fc224718bf1a15fd4904b96e226dc8ddab2a19570c8a86b5aee2763426e53d0ddab21ae31e6596b4f57f16b3344cc5aca4b4a58c276bf8b5a66dd97e2b25ac5ac57cb39736853d64caba466a87597b1b934264d3d0a50935fd332c21b929416e5297e0b394a5aa7ab58599770a52d44ba5e1321931dc4b848ceb1965dcbf29497a9226609715f5fd231495dcc30bf5ac68469438b725a9aa0b718691835cc335d4925e29265ae64f41aea49c652868549354b50b334d0b3a4156a4832cab0cb13b2cc26d372d421c2cd2f2a4c30584cb1365a96e2922a46153735c1668989d0a70e948c5996a698b585b89b85dd95524c31025a8228b71024e97e0b996a25d4926e2fc29c35c5dcb32d4558b397e5ac3dc2dcbf4ec5644eda14bcc305f8c32f2a48a49566594a16a17e17e91985564b08bb8ed04d98517e9b96a5ada135511)
(k 9 16 0x6684b8b50998f6564a184f47b12ac49726a8294294b96252f0d10812b21025296a88840ac216e05f94a6aa662d4e905a8d117e12a264d504c9aab58a493d32c655570b50cd30ce948c25430c8909d3841264e9a22d416aac932598920529aac4852a5e58429435c658bf052ab26896a88833c295894bc4bcac9961591542d4a5444b08c49aa4c814a9e89994955c6254332c2d62ae29d7735ec4a5e132b081664c8e1564e49c10224bf16b4f52332627633577624d507d0810891f595070ab22262fd791132ce4bd892942e62b2699c215e21c5f9a24e832cb510e2c29793288bf20952e44489915932213348d893542924c8d52d4e90d7a2235e6a829511196a48a4aae1a22b24489550c2ced79321ce3845ac334b0b1e564d516b1a22d511088986354990c318930cab0888f65aa5e27a6585644f5891ecd50b5196ab94a03e96aa184c85aa22a499e1861a68596b3a59309e94a0895644ecbf4443456105fa22428e90cb264eb0951321a6b58565490a52fd110951322666a9d217e3544a9911d2aba46f08c21793344f4e16b43857d2ca654385335842156b0cd2ce2fc3842fd574cc67d490d12c29eb1205a94a5f56b0919576253308102ea7a70ac2312a499619e312334b705a99e39d6150c1a1294c4a7a4c830c4f4cf1857b4990ed0a511261832c618f62ee53b4209930d9310f2ae32a3b44cb5e67b1230e65435e29dad2fa655a130ab0a5e07d0b55f5bd0c30e715630d130cf59c16ab392f21c1cebb8cf3dc392a49a12fd9506ed4944ce107b98628616aa499155ca5444a9)))
(br 204
(k 9 15 0x26427a5b8b393d0d33342dcbf765570b719e1ce4ca860b70a515639d851660cb43c16687b46214cf0529222c65f4b994968c999864ca5e1c22ae678850898850a92346689786152f5ccb393a7099602eb2a234384ed2a4b70d12641525f87685ace118642d330cd51c3453d32c5acb18558c29960de618bf4cc32c62cbf55d2f0cf50ca562463c2be19ea393b43c3b52302953b13b6549e99e5faae1a21a2879871330e343c38c6f0792fced15626643c2fd572dd2f16723e2fc6e52f1570eb2fc6249796543ca199eb58468244f72767d83795619632a21e379f62ac2ac37a6697986608a48c2a5e2de2924ed7f67c42cc7b2633e51d6b16b50c246cf8cfa865ac7f1236e4d1ab22b23354708fa8ec785c5a34f45654909909e9a2558fb50c44c3b4689432944c8cd6242acafad6bd8979cf37268c64d4717f1a35ed3b13d6242543bc6ba762fd6b43c2dc4bcb996e7d87d8de1852dc7905b9c6344ab1365286b86f0a39ae2ecfb08911e344ab136608af843d6f2fe06096e55ae6342afa5e5acb309790e16b1264392216727666c5ad5f0854bd850b5912c494a2d625e529665f857cbf0bf254cf85b8b397eb5a469985292313d2cc5d86884bcd173459cbdb7e1a2ca96e11248c15f4eca5344bf1231762cc991231a62fd6b05fa4699aae6a81364893730c4c835d2312e26611a27d9319f2f64cd7f1335ac32e46a6e0fe34a015b729dad62760ac4ed6b0a62fa3391a4bc912fcc30266b5899a5e5f9862f2264b58b58c34cd230bf26cb72942fc292bd8bdb3e6198712306b9662dc1fc3c8850b5a464897e12222c2fc598f21bd0f295330bb21e25c99354e9)
(k 9 15 0x1563d8951731f4654624a5172689aa286312978e205f94a5a8bd9a2888ca82d50b2942e213616a998e216ac39952942d4b912a6a9d219ab08978624b0986594cd0cd354e486a8598b52644a8ab9c94bc224b099a18611a6a9d2ca89219611a16aca85fd7913332ca50b75ace928616a978e350c5bd4714757cc784bd732f65dd952d659435ea3b0a17f0e9295330e95ec4cc5faae2ae17269ad619e0f655c524e92945c96ab89aa089132275950d50378b735c1aa3d9365a8224b514e67828e5a9495bc2d57b32c16e7485baae29cbf29470a2204bd43276ca9ad33c19e2ae598fa6a84e9c22ca2666a99ab08f225e58462ca196b29c5cc19e5a94e0a751d0f65458464d47147654bf851cb550daf08f136234e90cf19a2c29e8d797e0bf67c979432adaf1b44bc585af0b71dabf96b43c6548881864ab2ad78bb94a2e4b51610a533cb58ed0eb444a709d89b2ee5296b3a5870749852f25286a8e913b4bc30d6b43d630d799e4a9371f65b8ab1133b427651c3d9aa22661afe0a516a7b8bf4443dc5f93d5ac27a27aa194a27a7694e06f06f2bcb53a4335615ec2fc2fd9512f0b532a5f96b35462c6557319a16a4ec5cd2f2fc3465ad894f4cf0c4a262fc294b9a7a5e4ed55cc10b19733265ac58d7f1636dc3346852f0d0a5e30cc12ca58c354ab87ba223a57b5259515709d9866083847b94a17ecaa222ee19a2dd0b15f17b5acbb98674af21d209d94a4f4768999aab58b18e91475bd7f16f2ee2de9997310f58d2f6858509e9321851a24ca5e17e28e5dcc7afe5ac97837a866a8b5857cb5a666189ba1674b220ab0d719a5b88893b2fceb0d317e30cd50d511ac28bd85386a96a2dda32f22cac389d947654970e91a22ca4c89da220b7344669c25984684989d92f2dc4ed6b0b5ade61d47354c158491)))))
(br 180
(br 153
(br 96
(k 8 17 0x5acba9d62d62a6b099a029d610f71bc4d8a510e31d2f17e09b4bd5338cc5b1e26c26d9b0870cb4bd4713e48c5b553010eb69c65eaea2f655c4d8458bb1732a64da5e66854c9799ab082f4cd32a21c334a55acef32425e2a616a46ada3dcca8cd324b706492f06f18e19ab0ad6778d10cd1215ac3bd753acc301bcb9b422946ec528c954c5b9c648c156718bfaf6a382fea38b70c91732ac23cbb4bce318ec785f8d75ac0b328c4a8bf2dc346bf8648b9b1e979ee7d87d89b19b1f6a388707da8e4f8a399b30c28ebf9893265852319325ea98b9864ac20b31acbf5acef3541e42fc55c63d2f26c63ccb0b768c2fcb398e5c82fcb528e0a516a16abab12438cb992192a987546b5b95d48985b8ea8eaaeadc84d976136658c74bd8f5b44bc0874bc9b2ce2fcb5654ed)
(k 9 19 0x3ac68aea0aa7197a18616b6f4bd0e3324caac20fa3242859519930e4884598717f2bca512f0a551c12265b1e1562fd6b3dc1365796b051daf25c5e9ee2fcb902bccaa8e559c66a85d4bd1530ab1472dcd51610634a52bcd50b69922bc5296e1162bc5297a979c61961ad5b42fc2952f2bcd50c905fada6586956d355753b42c25b807d38cab136b984797f1af17a978af2feb689112f2fe529c6a3863ce354c4bcc30b75ac5acbf3545845fcc792f147294a996b354cb0498a996e0972f5470915acd53445ac659ae7b96a09f38429431c649c62c217a30d7505eaea2acc73852f17512f0bd12f31d751867085282952f38cd116b35c35c709d63125d46641927daea978bf3b47b96e0c69c22462ac8590a3125eb320619d638cbd1922461c6584bd0a990ad69c2ba8344c316e2f4f732ca906a9c238c4bcb59de1de294558bd1c21d65b90a077afe624719aa1aa21414a6a9c6978a3ac25783847794612f384850e11ae2fc38caf18f08b4bcb59de6a85fceb2dd870719c212f38428e7197a5182acc712f0af51ce33541922acb314e5b870870870a1e1233858f17e5e8918ab1c66a99635c17a91850986324192a39532d613618f5b5732c29189196b2fcd53bc3bc5c57f0bd63ceb5d431e1922acbf98f18f26d470c91732ad2f1730d7224b08bf5acd53dccd))
(br 158
(k 9 15 0x32ca196b2c25e8428910d30d31227bad610a6f58709130cd50ac866cc495718942c85294e3085b7a1432f5873ac5645c9ce0a52b26797326cb09a351c62d2f0d097a142698c68d72456b1870acb0e3c8ac9a2bf8a11af4bc2bcd12ae5282bd7f0af18f61d471874bc9138c25e5ad5918f24414a979c65d4fb0d78509a655cb91af0b9a5e15ebfab2072ba8b92ae3e9ce6a826c31c5784db0e5286386395e15ec38b59a6ac9aa189354518cb5d4ed2d412f39c850b9042972b58b52f45adbd02166890ad887d86b96a345892940bd14ac6b121bd2d64686597ab0828e37e42d6b25e30ccb07528cbd5d46242f56107517a0eac7aea294b738462433c4bcc70b725e70aea769521561de42c2ac2f422d895ac62561384cb0cb02948561c61ce138c10a584e32d6678f716b3bd2f0b08ba9de384cb30c42c61858475384116385892f4384c3aca3dcb70bf03c99e0af2844894ac3838d2f1a351c33ca12261226b8cb2d414a659562fd6b1472d62d6b19867b8698c33bc34c316698918679a6baad615634d87384d53342341a646ad61de0ef5accd0550ef0559d6b599a6197a07d86b8de31d6b30ca516e19b18751ceb077972b582d67597a66868ca718628610a68cb2ad67585a98e528b09a33dc594688b5061d2f214638c7b46529c66781f47d8c397f6f5a10cd30c578618618faba83ed470979365a897b1e0b568d6b1bd5840d326cb95d4669ee31e24452855ca51222acd112f3ece33546d426cb51a11a3625a508712f26c68c67b1e58cb902e4b534a2d658c6d294c73b4c1)
(br 155
(k 7 13 0xe758cc38f710b09b121344354bf39d570eb177354c118931e1ee2ee63c778fa18f1573b4c10ed2d4b915b0bbafe2a656d9f1bb2a6c796aac854cc333465ce1355750ed1ee3ac7782bdb339c2d45d42d4c91aa1da6996e242688384b7334354688ef3057750c1ce65489142ac8a51591ee2fc910bf15b564ed2d463c778ed2f46541f47b96a6485d90b0c73b416e4a8af30ce10385670e15d4a90ed2fc54cf734459c226ca8bf3b454cf730511)
(br 163
(br 96
(k 9 14 0x26cd519216d5d4c704497344c21cb916b2e69799e0a730c76aea2265c91f2e6b590632a614cb94e1872f2baac2678638ab0c329c679a27584185eaea09b1f5975d45d585063d6d5d5733b45d4769a206530ccd32c4bc34a6896e3ac29c658c70c719631e68ada3ad753ec3ec33cba96a6b8b58ab1360c332c4d9ae1a126cb99610b95d46b9f60711867d8d7344f70d52ae5fcc285e8c91da2da2e4d530aba8cba5e3dc1aa8792333432e1da659935d46692f26c196648ab0f719a19aba8b5a5e61830d212ea19266897b2a458659da1ee7dae619a196342b59863ec25e46b2ab09de187294ca87b23c978c396e0b74bc599f618f18f0b72cd6d3ed7509092f2c2ca95e2da2445787b9f65597521e2d56d1752ac21c3ecb71564887b94a1360d25595e689aa0a521e68823c6baea1227b9f62eabc8578908a31ee3e96a5e829c5a855a5e15666b2a2ee10a5a875ac2c39a30cd12f2da334bd32a2957933c5dc16acd8cb4bc6fcc79bb10e0fabcaea7686e57534613616a55b0e1753b45e89514a1a129454d6d4bc2ee5e8a5335790529734bcfb067aae58595324e3)
(br 102
(k 7 11 0x38cb51c22ea64826ceb0b3187385610e130c6885a9ae5b8324e30d108f14a6790a718c32ac5cc64867956b58ef4bc0d129491868956708b51611772d65cc558a116aba986658678b09872bc43c5086642857530cc38af324ef033c449422ccc3032986559c26a8658618584b9ad62e626c71b3632cb51731c626cab354f7)
(k 9 15 0x32a1bd584b597a1c635c738c30bd3257514a1ae3ac739720718694b939cbd5d4d10af0a5664619750bd1221c6428779866f58703dc91695950a10ab3dc63ad66a8648d50d1afe192888a9ac2738489ce3b5112fe222b592f1130e34bd89064b2ab0833ce30910910892f4571af1b48b0e35b4d561c1ad5b4c904bccf1f4bd0cf19619e689d60cb2f4d70ac99e6a84bcbd06a8cda5e5eab209b28c3446a96e0d566d2f5b45c9ce10e0e4b68649361b9564550d52e4ed5d44bc16d2145b49b3446bc488c3ada3c8679426a8b092f2f4354354acaea4bc2846aa2223e31c1ecba8a326ccb3b46b88985b9875fc44db10ada22c9889b1217217aac889ada07d354a316d2dd750df9a237231d5b192345bf32e61cd793637e55a860e366c5b455ae697844ac27395e1a21ae2f4b09460c91732f4d74440973ecd12dc186b099614632425e6496e32ce30cd8fb5bcc7838cb71ae18750cb995e5fc35d110cd95e509222f617b26cbba865ccbf85bd432e6d1ada33650c65468ccb5cdaf044ab21732865b48926c564a10e309b35c344cb0893ecb58fa1f616e718d717b2bc912f4d53dcb50e10e719e5d4459a219e5e833d753246241a2429896641923845eb0eb085e8709922d66b8679c616a688438c93b5751612bcb702f5216f41213ac7197a2e4648e15d43251315e658649870c917a3b42cc438c931e70aea0cf3b439c29ce1325131132bd111750d139c2cc6f56b2ea7086f4c93bc33ce30e7045a22648cc99e1da1c6648719a215670aeacd82d4428b6aea688bd071ada2cc529927d8324e31a23325d4e132c196558e319b39c7695e978468a51951951ecb687194a6486f45a8caac25b435d75324cb16d2e40f632ce30cb35cbd3dca9)))
(k 9 15 0x5e8c3ada654e332416eba8c90d10564d128c3ecb75d4bd39c16e2cce719e294578579565acd509509787199e558559c2688979f60932221665b9a2738584d11f631aca88894a6485d4739f65e8b982f4459565d45d42558d32421c664b31925b9c23ac44c779a6b5888868b120e72dc5cc5b4cf0b6aa651992ba83252f2bc44cd311158ced2a429c25e718ef0b09deb595608b14e7799202dc88a5e5dc528468a533ce32acd10bbada0ca9a633dbb44c5cd2f3b40a338c778ab6841956952f3b40e26a83dc4bcbfaea6aaee5b8718b6a5e6482ea2e4b73556b3ecc1070877ac238cc917317509f19e699c20c1324b09de3ad6b0e30cb16633c5d4655611c6539c2558a98ab0a74bcd13343043c8cd0609f615e58d950af2e6c3a5e0ac96e182c38c74bcc9187064aea5baa61875b461ca50a51aa668c38c39aaac82bd9b0d554c1e460aee62454d61654cf05ba5e3042e6b789f5dc5287192226c5dd750ca98726caf2a65b85c49b18766c61c38ca509b25cbb04bb2a658d0ae625c4396e324529f60c12f56b4bc284cb96108b344344cb2e6679aa7b833c305755dc305533ac354698ba9111461592bcd5182558bb835464aeaac96e2b2111564608b69595d48919b5cc5dce333c27c5b8cf19219e3257554c32e14a539961965b86598e2ea18e6086394a35a58caf38c58cba98733d2f3b42c25e82f57532461c654a30972dcd11771bf1c667855855b2a62c26c508e32ed2f58c23cd796f34c1466885c99244438c508d796f26c66c911591925c9aa1f617626c971771ecb73dc26c3d83363d936508ac9662222dcc719e2b26981366a9da5c87185992225e4497a0f63ec4d9920d50de25e40b420499aac9ab2136649110fb11e26cb7344af39cb5)))))
(br 186
(br 102
(br 117
(k 8 13 0x5ac51d7933c2a45accf5f4284246659521375f4c10e9254c305aca194e678ba16a2fc5fcb998f4cc2d4b5a7a0b53a427a5f952618ab1d41520f65399619661874a6e2dc2d674827d4732d0f09983c94e5b95670857d2318616f1b12fc50ad61125a9d20fe284c332c918ab16aa38538ab16b2165f835c65a8e224b52dc34ab582756b0855e547156608548a997e2ac17e918619422d4cb16136215348cb58c32fc5a9d20ef48c50982998312e48bcb32748c14dc28c508ab50cbd)
(k 9 17 0x6a93718651c2d42d464a8e13328e5a98626632e9ba162e64f56b17f4cc4cd7342ca1842d3357c35547099abe5ac2d54730da110b13730cc38a1ad6bb96615f2a627c57cb59473544f50b0892e61129e96e5a8af9534cc6c463ae623c5992a2e65083254726e448998b51a64d85aa7a61ab60c227a51c891021121422f65a97e16a31e16ac49aa2f42f4a74f41aa5a85a992a4b4631230c2dc618d56c4bdad61735bcbf8b88490c22161edb12f436244895142618af8bf2a61ec2543a986648638b70b318928c3249b1425f826db11e4d54cd230378a71925e8be89997a6198219e28c448698890c75cc63ca748c55cd30ab33c29cc74f427a354cf4bc2245ecb3192a3ad6057892508648a13a4166b9a5e14748ccb0ab5842a4698a14f4c30b9966584adaf20b73245582dcab68457ca9ab62b665830ca70b998e598638b71612fe63ca70c75cc284af32d234cc2ee69869ab6689c217b304918bd99e1794bc8b0d5173324a1834cd517a9e86797eb583425d8bda8e5ac2ec5faa66082d6d08c1324508bf354ad82cc7b18227c2e41e4c11a12846244596b2fcd50cb9732f42f56117e65831e3dae62a6b09c20b314e3d84a8a135464cc10c15acc948d330a117e10e324c110f0999824f56b1ec65c0ca8799647826cc128c1829994758417d324950999372f41957d284e90c94bc1971945f89b0771363e9420b3324708309424a83249513621e5ecb9942609aa619de14726c5f8a19d2186186368558bf4cc1335f46a8da2eebd9926082be2fc5a9d261855a8e2dc9782d4e91a2bb9660308b91ae5a85a95627a5f9aa679ee25e1668585f46aa7a6786080ab355430a39aa4796a304cf2162161561023246a8ab2d48599e10b2d5770cf3052f61c4bc0c11ec97992a38a385cd474bccf5e4688324b31562a617610661ca717e9785fabe2acc10518bf09b10e5585f992608978ab2ccd54cce3))
(br 90
(br 92
(k 8 14 0xd8a222daa38429264b8932ee26c439122ee3e86990a609aa324126a18d71a66782d6342918ea9e849a66121155471821230456b4770639363a83aae65f4c91372661669e89baee166a384ccc48bfa7a5f8d748c21421421499134284510851b44d92e6a9d222208912a228be932679d61921322147496d11464c184e90648bea18b6a5ed6827a91947173324e90e9264ab8d8a22316978ea21e21e578d298964c0e44d87b1d461ca11770ab33cf713d18750cd32da6a85184d932be9ce13648c87156658bf1863241e4d51d618e608679111733a45dc8f9aa0ee6584491f18e08731d73304065ae64398e1966184499215e39cd526c33c6a8658c73a58551c1862fcd51921aaab8bd89197e748449829b8448bb89931c6a8cb1d619660821cc15cc1aa26421cc1224cf50c4bc3a41349925e304c70e930c2646099e136224d54f4ed)
(br 172
(k 8 16 0x4bc1d6a98c99635dc34d5b1934bced06d073b2661c6e57332e634710718f2448c9ada6a85dc5fd230cbb5aad8c27482f6d198739c17a5b85e8b71966485fc61caf39c7d8508c91127b9aa35a748cf8d0b6a76aee2fe16e54d9f56c2242ee769c607d38cd50d9bc25cc76850b467385e9a20cb1426a9ee6785e83c99e75a861aa3dc156599ce1aaad85e8ab16e33cd08adada719aa35c1976b5932b65dc2f426c26c971126ab0a32ed09ce17a7583249b0c91aead8eb3a5870599aa1aa4486a8d7264724d09921c63c9f61ce17a648eb0e717a68817a6b8c707530c6119274af23263a26ed9b0cb03cba27855b1d633c44b5a057912bb8cf326da81d63c936614718e9142225b93b5470449d21d264865c76912698d707715b2846b8619666a83466a9ce16e354ed1ae4d89197e1ae0bf354ed1cec282ccad9ce2dcd10d13ad37)
(k 9 17 0x19e888224cf35426c54c679ae6085dcb719e68816e0f632d7d51cc90ea28619e305472f48583052f19e0c16942bcb319e0e5470c11471e451cf75dcd538c19e0a133ca31c62c22246590e5e8518ea30c2f4d13ac4444d8648e32042dc6491213728e4486134a1c4d51713422f4a107b16e2865e92f2a4444224d507512612e5b88150c1d53d0b34bcd139c3461d6c3b1e06797718e44982112719da2ee0eb2246786fc89304ed0738a997f31e6ab7e3acd11bb3363366ed7768da1067b425cc688eb5ac2dc61ce31a21c6354c907593676b221c635a76848ced0890de608609aac48112304d6b76182c49d13b4182769aa3726b4c95dd490639822fc3b4c796b3b430d5f31c0f6918c71865e84d95f15e648bf3a4684448439820af684e935430c09b684d5304f71a20c948c48cd513e1363dcc31731365b9ae16e18254c2dd5f3241362ccab0c12dcd538c07b1c6748c10e32dcbd0cb182768c33ad3319f065af2cd8d7b1e1876bcbb8a9ab6c4876b2218f1125e8609aa2bc63cc92fed08919772b631c758624ed33c4bce719b2f65ac136618cb56ce909995b26cd765c304679a113363c1d2d0b2e5acc38d6876b5e1da3ed23342c4ae604d977354f72b635c33ceb3443ec68410ad08266c7b424d9893545e4ed3042accd8bdaf2678679d6336684c485e8b7196bcab637e3ec4bd875dce351d6d)))
(br 144
(k 9 16 0x999c62bc609321c661c618998d09861427b982182b58fa6a824651c992d66a8309867480fa609aa688dc8751a5354719920c22a62664c835d3335acf98f16b65d475e4305711a2328bc82656126547684bc93628e718d1147284550551a25e4356946a81ce28e6b8ca5487198209b1867384cccb1826b8d097938c324d09a22a82acc1060956718e73547d2f5bd03bcc91ce4e86b4d099274839cfb0bf1793a417ed09ae38d33017eaf9d2196304eb1c69983a45fa66b592f664bd0598b719ea18c90eb0d09cea19792f4d15b405987199e5793234d870d35ac0cb3ac9d0ea1f444833c354a19ce4c8b7214d10112719a218733ceb50c26468547143344d50eb32c33d2f0e704b9aa68a6e5e87196d0738cf50c1552f1965e8d5325590c90a325e2dcd105dc392bc4d81f43a85b90a579a26a85baf230c12e182619aa32c10a4b850c9b39c649a21aa344cf3dc1aa304f734c1aa739ae04ba86739f60cb32463c684dcae616b51c618d0a665cda53542546a99e77833cbd09184297e5e82f4d133ccb0cf12a609d61431433556b19217e54c8585f85da466a82747504d8aa184bd09b354c94cc2f4274c929c21632c26cc7154738a38bb3540aa4d9921aa16b3548509b155a526428457c9717e0da6a899947254c33a4b9)
(br 96
(k 9 15 0x33c439d6246748e32f451c688fb2660654cc5097b0ab1b4f735434443c688fb18f4ccbc9c61367485e9d642832afa2225f4618c91c6192bc90f1f6a3897a661c6678d10f735c33c48c8790e0ca518519867597a15643c26651d971a14f4719de07da8e4bce36940ab63ca9a6628cb58dcaf67b9aa3eb7a0bb9a661c2acd10d35ac3acfb62406ecd55dd9f3ec2aced0c75ac2ac4bcfb28c75b4237638cc98d69da17933c618f29c53b448cd5624346dc862db935a7686192309d3b5895dd4917319965c6483ad7303e90f35456cbd97a7186386aa5ecb9f60cbad68783e84e9867d9a21465ec30d0f1d6c3848cbd18665b2e17a6b8cf0eb3442b65e9c618e1ae4e992bc83ad991920c325e5ad990d11c6bc8fa0cc99e3e8e3312508df96b6e59934a744bc98915420c3ec558a132c56c7d8ab3446493a087942c482b6d68facc9aa76a8e00c21149b3a46ba465e8e312f10e2fc5cc43b1e09b3ec5f9ee0ab16ec7855a8e0c79562847d684e33542cc4d8bf15335c1125e9d22a64bc25e3e83eabe6a9c6648578ab09b3243c89b2465787195627c5f871992448658c928412f186dcb32744c4810e648fa225a11540c79963d8afafe112154c9684142658d117ec486586892f0833a46498e2fd9927437213638d991231562845cc71992d08fa0b738c6391204d99221c892fcd53b5335b40c36bc4cc5fada6a8cf1a618619e4c89190f1f617343c26ca31ec5f8d32ae07d5cd6d35433c1b4d5146559de0a393d33c4c90a0cf17e4c92a30ceb1d20d22da3e86d0f212e19e5f9120fb0872fc9d5cc33c4d94221e0da6e5b10a15c41743e8895b4266448a305190e1423d8ba17e284690bf1b41341e932c49aa0cb13d33d230d113d33d0f0d13ec553b4b9)
(k 9 14 0x39c2c232ceb1c650c9797a1321d41967587d9ae38c146a19ce1c6979372f47d0cb9de222738e325e64b7a1ce12f38c445890cf1ae39c684e31f4bd0bd1970cf38ccb0bd4bd790850ab828cb750c851a1326979ce688718bf0d1a92448c88d685fc71aeedc989524d0a220718f6438648eb28c67a8605399267a5e76ada02666597e758d311135cbd0978a31572dcd118673833d2f07b1a233d1107393731c9e8bf1860ea6896e7697216612a6481e4c933c5e88b1d62ac7da8e52430cc4a7a2ae18691a6628eb586385ad771ec4b8b59d614e5acb3022cc912e4a8648fa29ccf085345432dc5841a22eb122d625c274eb19b48c6197a27a3c8bc82f49f3ac2f57716633d1301ecfb0b99f64f8ab44c9190a13e30c5592319e5199614e1492545e986344224224c28d14dc5589b9a6768618639da344b5a8e888658891f60c7254c684a8c7266d08639575dcb309d1da1965e8c76143165ac858519564a822cab214cf4bce1)))))
(br 144
(br 161
(k 9 17 0x538584eb1a614e7198219a5a86088b1c6688c38b71952642b663863aee7485384d8ab1955dcb598e609724bc5289f2a638c27d6b32c7d86085a98716f2f6a385daee30ea98dc9775ace93dc61c6699e2c2264d10e92a631ab59a6266182c38978cb12f336748979325dc2cc60ad6b98bb8af0979825dccd584ef32461c61c2ad934bca997715b2eeb58979f61d21d2bb8528e3304f70b534416ac399e34c7597a16617330416ab996e71856caf056cb52dce30af2ad472a62b634d6b1630688c10c1654ab0c12dce309f34d770991952d4cf08b15615b61c61cc151c67871aee156584685735acef1770c105baf6a3825cb71a62ed772d43056b0658a11725a99e7b9aa16e32416615e679aa16f5dcc387599e5e861d7719e649322de62c4bd930d561c2dc32ab0858d953a4c91633540ab354af61c2dcd35dc61c355951726796a2de62c16e3f8e5ade1f61ac5586fc9b354224b72bd7712f2eec98c999e30e274eb344e7)
(br 151
(k 8 14 0x2ad8504c85b96d1bc638b69365a982187304cd1875dcc90584552da334c12ee5e85a82d42e65dcab51cc161c2e62e6ca848b0a5841925f8b759cc14ccd50caaae61ca38c3aa658ccf38c31c718c28c29862f4cb0a399616a4cc6196b2ccd50334a542c5b825c5ad733545bb0a1665ac529861aa30d771825f80cd6657330e58c4cd8b0d0ae651d6b2cc196528b50cb30c664d0ada6086184db0ebb9927480b5b26748b5b0e264b30a5173664ab871b0e2ae64c5844d96b61ccd304634c3aee648528cc9872cc22cc105aca54cc11626d33304bf1472d6634ab354316c399e7783ecc596633ce7)
(br 171
(k 7 10 0x2d632d4713d0c15accf18f16e19ea3860aee718332b999151c5f8648c12f6a3860ae25a97738c2d677a666a86556313a34cbc89b9a273846891877ad616e3bd473242d65a851d792f49f099abe51c33263d331735ad233542e65ba66658ca8c9a666b8d31954f50b0c10c9085b2a6c4b5524bcaee0b6a4626e51c51c9ba46ca8a48d35dcb539ce9)
(br 181
(k 8 13 0x2e6618584c133c61432d7b02ccab122334ef61cd505a9aa17330c538c71de6482946096a324cb3a429c658cd1d214e6ecad8cb33c5b8678b71965e9d61a60ab29c6849510a3345c99e0a537ab88335711856f4ef0528ef316deb2a2fe3bc6f58b6442142d4559873dda10509ee1de69b1a6a866c31667aca1f6619a130462cc68688bd33c58457cc130ccb3ac32c2c62d4cb2f411e5a98619a2c661d0b16330cbf0b531c61cc69a616348c1a6c9ae205290ad89b961416ac3b42634d53a53d1610c130c30c658638649820c1324b314277852b323043324f916918b31ee2e63bc30c77b32c297e6a81ac6594a6882e630cbf2dc194a98608a130c5ccb732ceb10b0cb2e65b87b8ef354354c708b0f718e5a9862e613a6685844e99a5e8c70458d661448d7308b2ccd502d4a5614354cd916618c12fc30c30c639de1ee30c0ee619de33263ae63263356104589d172918c1091ae6528c32fcc93a533)
(k 9 17 0xef51cab21616651ce7031e9eac673873a9230e39d470615a351c60824c5bb46af9773dcb505e9ce1cea3873a6e28e719a22e6332196c2abe2e61965ecc2a8e7782ad7338d331472162be42d8719517b4dc4dd6329219b6546557b51c51c2dd5f14939d872d4196858b728e24673af21852dc3254708d0d766c176cc9aa91857c57c812fccb98505fabeb9857b1e85a6629239c85853b1abb8324990bc8499ce2dc64ada2a6ca8afafa5a83255310b5dca706597d5ccbb816ab68a51733355f15b54c9b30cb999a294468971ee195324c107913a4c8718cd86ad955cc38d7b26c3246199637aad96a1965ecbb94e0de9862e6ca9363ad8751c54c738ca9a118f664b89129b853851d7117a3425c50b10b28eca96a19a2deb88bd96f51c2c6d1abe61a7a16a342a38930b71ae0b732cbd1731aa63a4617316a5b8b795f35d0b09b182136508b78c2abe31cb515f19f26c9730c3bc5bc5ec659dea39530c763c26d5f3253364ce91630cd182be87458d18f182b196f65416ed297d3223a2c69930eb3355f0c10648e7186c98eb6ac354648b998665826cd51ce1ce758304759860e71c63bc75b2a55ae6c3a8e0334b733ceb54c0cd30ce91d62e65bc196b99861927785e864cca982619d2918614b7366654d51930ef0919aa30c64b266585bcc33ac38c75956a38b7861d6f0c957ce942c2fc654c11d638d534cd61)))))
(br 102
(br 198
(k 9 15 0x13d0eb1c238d571331d61a6b9829422c8133c7090a718f70bf3bd2f13321630c214e132db10cf0b99d638c294c91a61c234c856c54308f0a529c284ab29c9984284290219e224bd2d4e31ee3bc1d6618d08a5275234ccb19991a6b59c26587582cd2f384b70e317a33c5dc6790f17348ce12c6ab82ace31d626661c29d6b1a614a6884cd6b284e150d890859c605e96a718caa86678254a90d32cc2a41524a966649c206797e979de1862ce5cc0914cc266ca9523288532ce148c04ccbf0892d48b0bf274a90b99162d4c38c3244b709d0833846199675ac207d2cc4890f1a62462864f56b2842fc6489d96b664584af022ca15ac5ac9134c5dc67b0e778b50cb0af12f2cc2bd233bd3305596612606124ccf02bc61284a5192244b5057b0ebb9c616e312498c30c35ac35e5a84a8bf3245085580ee2c9370cac996a4894a1995ac50c24c891425a99e7b9aa19217a5a85aa6e30c1067b8a72f2091524c30488b1a162bc1964888f15e6196a20c32c538c328415e30db1325932944dc4cd8f0f624c4f8b710b4bc5245653d266af862d3d32e5cd6b14310b5cc2455f08b064892244b55ac2d4a498625e25eb98b9b1e2fe61cb998f5ac2d448abe99b422922925ecc32865ad772cc16a2d65fa161164f88589ead62d4bd099a165b8624bfa6e14218957ca505097a459612d65f986758528624d52c62f4b508b04593a5e8599aa58c1426a9a6b582d595524524c48778bf9491a35acbf22c59ca49a614e57ca48a497eb19861920d534cb196a312312ca844b62292bf9869b8308c91221ad5fcbd8d69895cc2fc458ebae6b5b5609d09d2fd6b6f53348ce9)
(k 8 16 0x19b2761d6a1833ce14bc4ec85838cc917e9783252f2167489789d9472ca19297aae6085cd431de0d317e9d9d217e758608ab51d6b22c61c2dc6497b51c5b8f642c5bc9f64c32460870a4624666d470bf1c64f4bc88533c3a50b55c42c3249183253b0eb4dd0b3a41d264a8ebf87b8cf0858ab64c28cab99e312b19c618b324ef4bc33c33c4f871aca648325874bd43077b2e19e5f97f0cf59c4bd8b0d0b2ea3864869b2e33d435aca710b04dd892dc2ad2f12f50ce1157304d115b1ae2fc778448878ab5cd470ab50cd5055859a763bcc10a3afe2cc5ac2bd7b3bc5acf7354166708ef4bc28e5ec9b9125cc4bc9b07f09b5eca50af0a50ca3549106f28c4d8154b331c4dceb28464cd30bd852b129189d97b1162f6c496b3acbf3a4c3))
(k 0 0 0x0))))))))
(br 180
(br 161
(br 115
(br 125
(k 8 12 0x654b19da0af2d4bd1971c65b456afe768bb838db3336bf9472f46cc4c45cafa15a56ced28ed7aea09b2a4638af0ad15e7e85c9752c63d93f26c0f60facaaea5696a16f0da0c24f95a1361d428cad3f5651732421956645e94613f25eba96a1362ea5a95a4a99209fb2a091654af09715e1b56d2d46645a8548b51922dd6d08516e0892dcb50b528cbd5d4b29a232a48465cb9ab224215e5a96e5845642bc5cd7f2de5b90a1522444f96f2b42e64b96109092e3264d9615d4c38b0a7e9798a09f972518c71762b4628f76bcbaafeb683dade0f65b4790c961cb18519af1892eeb6a7e1ee2daa3897855a7eac97a5a85c8bd05aa8e5584fcb526c28c9f0acb26638638b518a2e4970e32ecfd02d53f56412e5cd590ca96aa386d3dc5fd63244d5)
(br 118
(k 8 14 0x5696d21413f31a5b4910bb2e5590b909b1e57535426cc5066d752b45e8b94f4314314b70b697a31428ca10c917a4aaea0cf5d468809b1e450ab2ba98a42813618a13650b363d98b2bc1ec3e8912ac38cbb3552118d07b324638d30518d15b42bc23c2ace333c5b49794731c6990a1cd1ec3456d1a6ca85197218e15a678ce9a61deab8679724aaea11315aca858c7b32a9785c856b2a25eb6aea629521a62b2c68c695e4fc34c5783544db1a25e56ac64fdb517d12f58c9fb4a15e2e45682bcad0a1214cf08f34c2e426c58cb9316da9aa9e85782bcd526c1aa4dae61aa272579c6242c4ada0c5244b6821ccf58c15a31c793263c9aa1aa648a126c7b19e2722b4892bc226d78ad09b6fcb79a616d5653f65411e5cc1ec579c6b68cb84da7a2b471b7a32211eb685699e4fd952b212f26c2f66a8d32841e4c515734a21c2ac5d89b58c1ecc92e438c4bc9b04bc9b76d735b5b55d4b5)
(k 9 15 0x2f49e85658d0b96b5d516107e97f58db55f419151cd50af564be8c936ab68684b69593545b4c50b6b5e648b69310890e333d590b31c66497a2b269aea08713f1f42cc8915b2bc4a8f63226bc2bc69ade1469f9360cf27e34d751362bcad0488ee122568488751423243f43f52f12f23c5d4b72de3c8aca7e4d85b85ba5eb098a2b614221c1ee449362b8ad889136c584f93f3240e35845689b62c7906119b0cda7e4d9122ae51ccf2243e244ada0f65b53f1f40f71f53f32437acd832438d471f56d1e5751a13162b29f92215a2440b22b47b09b1ac7901ec359221e49b1f44782c9c6051c791212b22c9363d8cf12e508b68b796d5ec51cb6ab65995e6ab2a11e2dab799519565c5f4ad16d17d694caac231430e17665c75aee15adf85f48f66ccf0eb5fd750ba97a1722ea599aa34d3d09f26c1122b4b096635e5dcca8c50a15644dcb726d3f68c2bcc68a385c96e17aacaea3144fc5d57f05d4856fcaf0af2b262ada0af354910d56540752e4850579366a8598af3146fcab0b315e315950518970ab2bd7b2dd210ad18a11116eb290a0932144bc7518a2dc1d4c95d41d42ea2264d992568b711aca9521563123463dcc3a8eb6851d6d69464cbf98731aac82f5594f42dc55c6ccd097a5647d17230e66cbf838ccf19b4bc51cd795e5fdbf5b5750eb0c92ea25e3247b8aca7e6a89f96e1ee4786a84b8ea23c2dc812bd6d16355c23c5b9a616e15e6a8224d54bc3dcad245952d4d1)))
(br 125
(k 8 14 0x13f1752bc4f9da3ac7787787e95e70838caf0e35fc27ce12de5b87784f96e12a44c5fcf7304d50b086096e142779aa0cb29c6a8c70d318231c304cb048b7e304d527c18234a69b3e1a629d752fe5b9da09f2ec19234c9f16529ca9043aca324b73856b0ba8c91892ee5b8ef0bfaea624bb98e14e2ac648ba96e60830464996192ba93e7681ecf71872fe5b4b53dc4284f97f5d43d8933dcca93d09f2fe2e575304b70d7aea638518c1043aea639de16e5fce3354354ca854aea70a8e0548c12dc34a2bcba90a182bb98d32ced05b98214e2b46089506094e2ee4d96a34a1122a498aea16a254c12dc2ea5baca0b29825394a649c60711920a3ae64d96e32a5d8c085bb2ab082ddbb0bb8f751da50d296eb08a398723c2dcc938cc10b713632c5645648b09b2b20c9305611612da26d752dc16eb09967b826c5dcca982294b70b71fc61c8f38cb53542a416f14eb29612a4c93852f)
(br 155
(k 6 11 0xa718e768eb1de13e3bc488932ea1567094e09131a6aab2136ba9da4f8f71de698539d6a982aca7066aa668856d952ea62c639da3acb7)
(br 100
(k 9 14 0x870d12ec5189f12f2bc09732cb519a304b70cb5ac3342e4b534c15ab28888ad664638d326622216eba8a52ca1565ac6795a5382b44bd3317d5ac68aea0a55bc5dca9a7e04594e4a8a533c32c33cad14e4fb2a0cf2d653865ae625e68828c29cd35ac27c538d133cad594a919528e4bcb29750ca99e31c31d75056b3229c658b997614e63acab59fa7084846083d99aca80ab2545694ecaaea2c605699aca9535d46096a1561532acb515322d87055aee62c5d5871a22ea09519a55aee32a5b4ac84daa65b86595333cb54fc484345775fc66ccc8b68d5304335750da9562a6c585185a97529c67b36c385d52109b2d42d4a53452f38c3f45d44a98215330e609c60c12acad175153655610cd2ea0d3334d50ab11660952b299a32c53851d7531c334539162ac334ca9a6568ba8d519a59463433d1f19551c8b5cc6546aac2b58668baad63542e6bd863ad618265a8e999de08714769438c4dafa5a8658a331422626c5dd673041823c92112a5b818267b36182a9946675950890c699e3044d8c728c09b224b504d8aa4a8718f21126096e2421771dcb513665aea05bb3a4a86787196e07b25e4a84fc1ed2f38cb73840fa26c7b5b460aea314a9054d130af59d9517263490827d951c2ba86785ad3f6545dcb59533021c618a254cf19b2d669b2a3d9520b38f221cbab2a6095a1a61a64fcb70bb9c626cc10873bc17526cb50791126098e1772d41592d47b2daa381e49b304af354ed)
(k 8 14 0x568ac9c61c238ca70a70b515671b0e10a16a608951952b410e6089095aba8b98ad31415e44d952da16aac9aa76865833c5796a718ef02b4b7654e11752421750cdaea6a95632d590cf0ab2bce589f8cf15ecd88f996b19da0ab3842aced345770ad96e17556c9f1a52ea32a635594fc152ba82ca5baea4784382ea9f94e6693e708c08efb36654ba96a2145390e0ad5d4e10479da22c669aa332b299e0ed354b2ade19e04591e679611265a8b73dc2546a8ab1752b2768bd0b299e5c8b996115a0892c24f9aa669deb5811e439c21bb3341a233ccd38477ad619e37616521c21d75334e129c02e58d5acd53dcb508f96a59cba847d5926ced016acaa3e6342ea67c2d4ba9824f936768769c61ee38ccf48553)))))
(br 163
(br 115
(br 90
(k 9 15 0x16e28c0f22548b1464f59b0a358431e23c57b2e4d83541eeb6af6bf8eb2cc17555c355bb2fe4584db261365b83b97f0ca9874bcbfaf63acb35cc2e6ba8c38f75fc5ccaf07d12227a2c2bf81f5955cc2456d15e6a9560f723c9f8af0ba8af5b4afaf62f6b993607b0d52ac63a5e1ae0f75fc1eeb6aea6a8c723c5d45d48b1566787babe1af22c4bd730d52ac2da44afe57b3671834466cd50b69aabb8888d531c2446956d584ab0c50af3542bc1ecd51312f2888354ed0d56545d57930e97b3655c9b0ed0c522c445873ad131630bd18e2e66480f64fb7623c5e87b26ca31bb2e65b85b9bb6149e9aaba83067197330a6a863844cc7355755fc4f45d44597f44c5d4459460b69aa31d7518a3c8b69954fc6ed634e42fe1953545e94618a5d4b75cc2da33eba8fa08f6ed9560c23d6358427e31ec38c786aa7e3dc5b5870c36545d4bd26c2f432575186315b90ba9a55b4654c55857308b0c318adc8648bd1861666a8c526c65426c2cc7d3556160c17ab9859adabda5e7d84f430abf9610b74f5bd1135b46fd5915904d93944daf654af0a316344c9e8b1ab20c1aae6a8899594443557f11327ab0b7a458222ddb0a58437ec2b2616123c678af326ca85eafec38ac8c19462b22da1aac18bd28d390c1936146565392dc4f5890a332ab08c2871b4abfa7e1724c42e471d9305c92ad78f609532465458488992c181ac2e4a31ecd50d509e1e4444956bc7d1592f417a518478a335428cfd13f0f233e8996eb68888cab063e27e8c1995354444478fd079355af0a30a13f46aada1a24f46a8952f59b038cb89cb67d9519566d575d55b)
(k 9 14 0x6387d87d9461861f61f645992568654b699217f28cc73b42dc60cab95a689521da3452106b98618611e4bcbd13f25e649f67e81ee549113440a94bcd13b43444bca92f40ed31ca91832726895ac2876854b0e4fca315a12f2444bd592bc5642daad95e5b9a225e58c4bcaf1f65c8e105692f3b425eb19a263831c38c5b4c72a431cbd3b40935b43ecb72a41029c8dfada55c5b9722fe22c4d8eb0b6b4aad8fb2f4d15d4850b98c73f41c2618d18cf18e17331ced1111c21ae5b986ca95219e0fd152619c231cad12f02dcc71ad30d753f4b90262638a312e06395aad863ae661863af2585753f4bd0a905d5111572b4a92c2ca9924a8ad85489b0ed2147da5e1663ecad8458ca95e8985989b1f69784d8ed1863448f4e41133444bc4d986548428d116d2a4af0ed0a930c9144430a6b866c8b1aeb98b995956c2e6458458c356c9b1851364bc2da6552f097565733ecfd05482aead952898fd65444cae92227215e1a263a5e3f5752b416e3f44bb2a16e908fb0b99f697ac26284d87d09b2e45b45b4b916d5d4908da1462cc5b55b17f1c644c1ad5b1365790a1365ec28d5b1132ac91089ada5846d57f0d71c665c28d8508b5fc156b6a26cd86153d0c961c6146f5a50af655830af1836949156c2da578579c656cbfaf6ae8578b90c719b2bc48462863aeaca8ba972b98ac8b932aad82e44d8f2b689f8b709b097936b69772bc2bcb695b31c913b417231e5b9fa2e697860cb69661422ea5b97217f254224c917a16e5c9fa5185cc0fa7eb7a0a13f5950a15b5752c66386386385b9ee9c863cb74bc913ecd5))
(br 125
(br 106
(k 9 16 0xddac2c38c718f34a31d7f0b689fb1ef282dce3112d18b68ccb06d285b5832b64385b9365846486298e16e2245e87785188931c709422e57513d25e0bd172ad96d31e5cd7525cfd0e32cc5b8c517531c79063ab22b48903bc7b306519421b5173654a330a528569733065c81c6ba94631416e718c7294344b95b410e9f98f0cb694b19220d2aeaad98f18f27eb9863af661c5b56325c30a4885c8b75ccbf84885fc912dc26cb95b42da694ca922b09ee9c8244136ba8f214614a0f6ba8f27184d9165b85643256d5d4c709b0b98f6519ae1832f658cc8aea68c2dcd1ae639a1c6b6afe2660f2225950bd34a2e660d6d0896547d05e9124b8af933245610ba99558425c5bada2c24faee7b96a27a1461755cc26d6d2cc2cd3d04d9734bcba852a7a559de2261464bd6d30a2da146254ef5d45d487ae62c69e9862fe324ad8998bf98ab986ec64adaba93d2dc28c9e97535c1ad30ac197f2e69795f12a33a1832dc51ada27ad197f05b92a28d5b23c5fc970c7a7a68cd738c2449984cd2f07d12218f2dd2f1464789e9ae27a4b9c6b08b1897805ba664db06136bdbcadd8dd8a11bb18f58cbd936baada5fc4cccaae61c6186b58b596e1851a25cd6d5fda305d4a130c7185fd6d2dd770376559c64d89312e1c65189f0bd13e2665cc9b2dc5b4c29951832c6ea9a5245613dcc1)
(k 8 13 0xbd0bd2f4529823157d0ea6185cc65ad6584584a31fa648b735c09f2a421cfd5d4b08518b510e5dd752c2659860baa7a28cbd14a6085e96e758608b685b8c11312d430426cb55b452b0616a5d5734bce300a51734cd2f2dc4bca7304304ba98e7182c663a72272272ba96e097a7a5282dd2f5b4ca8214c715630d75304d109fa7227e5a85aac616a0f26397705096a42aea0a711e25c5f4614b5862ae64293e978a305098f214639634f45dc2ac855d4c132ced030cd192e05089530c6f28cfd0ba9862f45ba5e1fabb830d7558432c851951b90b7585750b09775d427c8514a6586dc8509e8656e460cb9ac219642aea254528659756552f2a4e1))
(br 135
(k 9 15 0xbaaf2654c1060ac219a9795a11612a4d98232d753240baada4299e6885184a916614bd855cd156c6597a0a72144a8568953246886097a5586585cd3332a6484e42ad2f1952a4cf344a50ab10e1562cd5d19a1a32b6518b095660857cc10ab5d4970ba8cd5b4b0a6608517b4ccbbada266b9843ab62da5dcadaba1a22ac998cb584af35418531c719fa2d6b983f4c715e1fa71ab632a24417a51aea6585ad3116b5842b42ad6147c31c47cc35cc14e98855af2584e30d515e2dc71ab632a354186988989732f5750b99a25299666831c2f24599633225eb19a230d8505395b1c64a8cb06399656ca5654a93841c28995b0618618b7315754e430a2956b0c3090b0ab59616f42d63848518a14e668d10cd14261aea65847c27ccb30c5b8ba85384194a255950e361c5cc6151f1752a6ad84aac2b585e85d4a72144aaf26798275810e608b59860c2982b599e898678ba96d1bd32ac29822da2ea30d734e51f09c98e0ad4e45b4c2913304cf56c28c28c61a266a8ba85584a8a533c2f45798e9c86789b18e9789e92f056c875b57506255b294bc97315725eb6b4a6142da56ca5654c1021ca33045585b48b2e65dc5b4ab19356caf354e33b416d5d4529821826485e45cc14abd9367e96130c30cba9612ae0c130d6b324cd1c20a502e65eaea3299a065334c530c13306530d75334e1121324cb15734630607b3357b0ab2bc3aac1916dd863861916b98b98b9986658618c75ac2b4498ba96b2ba61ca313e116658b301eced31caf56c794685a30af37a63861aea9e8618cb16b4cc196619332bd61354ef)
(br 145
(k 9 15 0xb9956599c211133c5d461857c8f31cd508f1990c3334ab99e18619f23cd531ce156c0c332ab085394a6693d0b9a427684f4e12c2c289096a2b60cd56cc31775fc09b2d56d0cf19b2bc2d4c756c2d4b6afe7689f98f2feb9aea1754849e86693d3843b43b5755cc334578ed5fcd532c2ea549ae07b17f304bd1612dc18f18f66d970cf2feddada2ea9e89f97f584cb05aa7e3043045b99e2de4fc27e5e8ed27c14a4f8c730463c63c9f1954fd7505a8c35d4cf32d733ac314d2861b2a2da2fa116c99823265d4c519214e5e8ba9a51612e6ca8ca94a1865e830ca5324cd3f415238433ced17a09530c768cbaf260aea18a35d832b2888644908cd3141946686557319299842af21825dced5d45646693d294cb0668c9aeaca8cb07e860aea519890bd946d38cb04d98632e1424cc7b19232a6198726dbb5d4cd5b45d58501a35ec895b4cd5fc30cbf9754f4196c98cd5840c3664fd12119ac48ae866b2a609870c3916b0825426c639420fa60b2a61c76aea5fd5b354ef)
(k 9 16 0x44cd52c21863557f04fab630c44cb7060a26584658d297956ccf3ac17566ccd11a27a5b466b120b768cae97515b6445658503dda366c61d5b5b4336b6afe584d538c5e42e42ea6aab2ad97f23e15933c5b9c6163294614bf95b5642b261aea658618d511338d6d3b45845856b07b05ad734448b35c30cb305aae612eb08b99ae658678b70ad3042266789b5d426cc7057c57936ad9aa2b21aaca847cad12f26cb51313042b64d826d732b65a84dada30465c60aeeba996768978909612bc4cc5cd6b1215cc4d84d986669fa179266b6a5e1ee88826cb995b334ad16b18625e20c8b1732bccb294131694c106187b08b584ad89b30595055ccd654ad2542da30ead9973042244d9fa19a568548c10c312f26c6399ab9866ac21da18a5483e98265aea0b0aea5645d43798ead81faba8b095e36a584c16557304bcc10f24d82fe3e9825589791618257ada08917322c4cc9b5b431d6b2c232a574578cc8af173336ba84db0e61ab6669aa7787e8c50cd69412ab58568b73347e85685496e1ae7e9160c34447e9561772a4cb65418eb988b08b2b4b084a956173444584b72b616b33c584c32b4cd0d73f40cab08619773f4cb5d4e10cf0c3ada9797f111066865adab096a065ac216d5e4c12d52f6941829780f69999a1c4658bc957055af29785ccc39774bcbfa6619b22da50bca5e3dcd397f2d4c15b4a50bb99a27e5b8568cf55c5ec45822db71536855b1566087793f32d95077b2a2ba66856cb30a5133334ab15d2dc58457cb72ae2f6bf96ab69aa2a63041f466aee09b2d4d50ab1331ec2da608bc99a2d52f0b535416a16a3bd335b4bfb7a4859b0d11aa5fd7b0ca9531aa5a8d156c5b45a8a303e96ab089703eac2608870ef25e4d84389796a16a4baee16a90807926cb72d4d532c2da9785a97732c2dcd53b57538cc9)))))
(br 159
(br 176
(k 9 16 0x59c2dc6498f5b416d33c234e72d44bcc506b4b55b44a99238429c3e87b873a5e3029e96b2d46297a19e324708c68b596a5e4bd18d6b4cd6946ccad89795b2dc58d8905ab129185a8605792f43ac7398a1c6688e154c1ce9782d4689ce7bb1e1ee4bd6b6140fb1a270b1e3341c2adbea2b62e62b68582d58f39db90b1b1e31e73b425e870817ac5b720bd6f470b4e685790e10d9b7a16a3247083e8b5335b92f42f466b42c3aa615a1f6708688fb3246087396a33468c685871875b438cfb07d952708c399a5eaee16d0fd2f4fb18212f3ec4a87d94e15f31e7d9fa708bb8d19a15b4b50b50e363c5e4a7335ad5d41a6668f717e19a7786b863cba84d98962ce724619617e334e35dc5b465abe5ada32d41856f46456d1bd1c6ba86499a5ab0e1ce2e6c7868d8948c35c718c5b12d98c7b4217e16a694cd1bb3dd770c78ef1c23167b9856ec2fd9f54c3dc70ad6ae85a8f70ad8b71ee5a8978f7175324e3182b68ad8e31ee488e13442d42d45189138c1d42fce32cebb85b58f0c798224cd98bb8c13258b4bc16a73b120b51826498f366af82d5d511659d2319d5acfb3541766b835ca356c5f83025f98a7592f0a325e708b985f98b354f719125e3447b8196ba9aa1736ed2f17e35d8b0c925e7d82ecd72dc5d55b39c7596a38433c778254d53dcc1754152708b52160cb3bc29c488a90a934ce15dc97ace182051a5e7387395b2dcb518d097b164984bcea9122546449107d12a60b421821e42e6c796a344ad96e6a84a8d33843164a81ec65aee1eea996a0950d35d5530f712a2fd773043e2a9854cb55b4a3324e30719923845583bcc91c22ce5592a1d6628648af16762c2ad6b35438c1ae648913547596a17e0ab384cb1ae3bc3bd6748c354779671960d533c858cb38c2cc568a70a912265895384d333595)
(br 173
(k 9 15 0x6b8eb1da0628ed33c26cd70cb34e2dc694baa7219a3b58938d5f2d40cf3ac32ced2d43ad6b2840de609110b2a222224288895a0d1445753843343356b02848b5acef16a6a8858cf38c0cd344ae81a26599ab59c20f217a4a96a5b8af82dc65abeba8d291137630ad385bb1216ebab0654c1aa9e8c2ab232a385755aced34c3541960c132c694ba95934d6b3b47093e7d854870a222226083b4c105b9c65a9aa076aeac19655fc1aeba8cd067982182669deb58b285acb288b33cef17334626cd706f2dcfd3242d43444f4b52dc16a16aac9a216e6b946314564244ed16a056b5e4382e53d19f1deaca72d3860cba8f2254b707d0f660c5e830a48ab21a75656d17a15e564655a11dac1a72519aa0a306296e648d71a2624a32d4b28654d5574c2b060d39365a85b9a216ac2ab20cd8f61aa5196a146688ca99212a628254b51a25b8654b518a3b4a95d51105b96a0af16e6a8bd18a428598950d54f469c97097565a30ac96a2f4648ac98a4d816aca9650b560cc919e2e460c5645b450b2a136c196a3367d9aa1f65e9467e87d828c3b583355b95fce7)
(br 169
(k 9 17 0x18532e05ab7671a5e31a17e1a688b0a6758b0ed32ac48c58bf1791da9799632a5740bd2fc8b614634c29952d4fd0758669de5fad63762ea7683b42dc669fa0d532add86499697b5e718dc9950779926585f9da1b51b55e5a7175654fd0fd1dace8aeb1217e0649c6df9a22eabc8688db9a12fc76b2a97b1615d16a7e87eb3a6246ab2eb683847699615a2fd6b47c35c69cddaba2d42f2738e597630ac587b8e11dadda221a232a66b1216a3b4574fd33a6a8ae8cb8634ed62db533a1aa376768688ed2dd950d51de31e60ce71a73ac39cb7615390b51da1d6bc83359116e68875b0a3721d6384a716a1c239cc78c934434e5f9da34e1da5bb2ac58708685916542fcce9853b5bb5d5371750689ce1a21926a97e35c718bc99ec58c19373ac4ddb932a6bcd998f1da2ea88876a720f75742fced67463cd7b12c585f85fb3a6242d45faea4dc5e49b1c67596e064aea688d88f757417e9c8699af5d5790bf3b4cb08b06ab4232ac78a51953b53919562422c3555d1a217e768c19c22ba66a2218b5e42d42d4c91a218d2d4659aa3859516d3b5756ec3845b87785c8ba99567cbf3226791f0bd0d516e699ee0cb3ac33cef0cb0d30c6b765f9aa7b99ab583449b0769c65d83443364d8bb2d4e717938c0e32958d3b4bf0cd0bd1da3558d1756b4ce96d0d1594c94bd73)
(br 172
(k 8 12 0x59c69da330a30a2ba0cd6643156d68cd55fc196b39850af2fe3bd9b44416d61c1b92d56d5fda35d40e35b4b530a30a69c1c6ba96a7e8614d531a614d507396ada81ce6a96abab4616a76afe16a16a9b870a6e3bdbb644cb839cb52ba3b57f0ae85f8ef6d5bb085b76c2ace8881a62ba5fa166a8f70bf3ac1765b9da1950314b56d5bb4dc2d4d70d18bd1dabf9c673a72c182cabf97e1f617e7eb0a0698fb675bb0fb6142f427c5f9aa37e2f4669ded185f8d55fd3d18547d6b0769950cb61539098996ba833ced1c239d111674bc65476869b463347d96b1a332226ecb8d1afe36a4bd67097aceca96a6a8718c28e36542d4e73f563)
(k 9 14 0x10b68ce307196a4e427269cb568c4e58706a8b92fced1a516e334bf1667587b9aa31a708c68d535d6b62c16b62cc79aa0d716338cd517a5287e9c27d834e71b5e17e32da3067cbf69c3dd390bf3223dd8907d85a9967685f8d539c17eda8da96a1da6a98938cc2a5ec582dda318962d835b41ee1da5fb4e0f762cc1a7230658d750d11d617e769832dd370cf0c2b12272658634ed67497b161967d832ce342c6246158b60c3dc70b36b38b6866ae62bcc59a30c18ea33a605670c13dc38c7b98b3357709eb4617eb697f1951aab396e624c6abed38af96766c14e2d4cd5dc614668d563c59d9562c19559c674cd5dcc7ae607197f2accd0b697e6a8ca8ca9aa2e4e70e31ae334e1165325833f41a116e1721c65b9daafb160d52fc34a6a9eebb82dc678e73dd8f0b39da5cd9b07baeeca85a8c11ae1ce2dc769a21da2e67398a1676f463c62ce305d97e76ada0ed16eb6b2a6ab069c834c5f98217e5a8c199a1da37636a5dd8b0bf60cd5183336625851831bb62c1422d58b5dc85b2ab38c1875859d7762cb718f0cd5dccb0654e705bb166ab060cb59c6686597ebb87087099ab2b762eebfae6888c18cd0cd306c585fb0a2ca3545b8cd9651de19e7099a1de31a3156560d73060ae60648ab1a66aae66686a96a1aac29ee0c599e3b4709a3614172468ed1c2d28bfaca0c0b42d185f8b31aec59aa1830ef34cd56353d5ad5d)))))
(br 158
(br 106
(k 9 15 0x58c9796733a1995ccb397b2c6272d1b6a18365c68d631bf1bf2d56779458c7b85a8913442d4c6b0e1a676ae676afe2e6c38bfade16a4e5a316360dcd0ed0fb0fb2d4f75ac68c3f5e519a2c64e47b9635fde525e5a87d8d35ac5ecb9967755a115c1732f6c296a3bc12e689676fc3bcc30b38cdae660d393b4af19d1831732cec7a722cec4831caf316bf8698cf9bf1ded0834ce11a16358b18f18d34cf75ad5d10b31e3065798b5843445a85752319a16b48d751752ba699c216e48cfb0564d31f6618304d08b334c34d755ac5fc3edb71e52d6d0834cc35d457a467782bcbfb0648cc4862cd35ac34cc49830c49822d4b95d4ed163306584c485e8d33060acb4edf8acb3660caf1d516ad0a721830af10a5c96a3857518717215e5a85caea7e9cead8718ef1a621660d5d0c196a15b1365a9a666468d6339c336739da1ce09316e7396a0da96ec198f1995955d06589b63c14a305b560ced62c3041a32dcc49ce5a82e5893b57502dd8b0e15d4d30cd3bd6b55c34434cfb17f61c1a2bf8d192618f3ec5a96e34661d5924456412667b46244cd0af166334d098f16eae817f13cab96a68cd103898258cfb0c11fa2d4c18cd61ca50d30c712e48855cd330e19eb196a0d19822c66398533a4289b8b597f6142e255db5342b196a5297504598219e5a82c65f9824d972768699911875fc2c6bf8bfaf64bc66d572d44e55b1853f42bc58da31a61a662d5d30e16a76972738d18bf85a972d08ae89163c3462e57b0b962cb70659a62fe16ac5922b5868d632d64dc68cae96b63ccd0d112f2d47d85fcb55ac68c6196b334a50b505aafeb58b599aac9ee1871a334cc31f60659a6668c75ac122578c716b34d5d3855f)
(br 178
(k 7 11 0x5e9f630c2145f8ae98e609753ac19a5e830d5b19e609de18e70ad61c639d2f0e30cf57433431d5d3842a4e708594a38c5b95d30415b15a378c73846787597eb5aae0c733c2fc2d66794e574cd1ce19a618c38ef186186739721f61861f65aca919a378c7384fd)
(k 9 18 0x22cd11632fc3b4bea5e18b2dd832160d13343ac718b18429a355ced3043ac7183048530e58ced4e435c619faaf8b1831d631d635c708f757d6b03b4489a29c858ced1c61d66690aac8c181833b4679a358c69a72ac8c384698256421cd31ee25eb1ad61ce478cf4e4c48ad16e32c1a338c6792f294c10669c639cfd189091304bd0609d6b5865832c69a72ac8b197276abe1c61c6678689ce1a65e8528eb30458c32c69b1630434c4dcc16245655f3b5572d42be2be7598239c27c718d30d3604bd1810ab939604d31727685c8678cb25e172609da2f46b8c783f4cd57ce315f1ce61ac61830853b439c76b1eab876ad6584d6b7a15f584f7030589216688e109798f3043124bdbd60c305633b4b587d8609a21826181a285b467182f6df982182978608cc8e3196c5b12768f71c2af8c48fd0cf2461daaf871a1630cc107ea461ae7dad636e312de95e186b183ecfd6655b29415b0b958d393b41de584528eb30c68cae96b14a6798225e069ab6c0a72214b08b59825e85e95d18616e7b99a0cd58cb09c24ab4a1fa18f39c7eaba31e1ee61c69b6e30e18f3b416acd99e384c6b16aead60af5cc7e8b996a978979391895756706185e9ce9c8fd58c304304d30d305a8d139d590b7186c196b4e430c709faad830cc11872c634ced1ee384187294b51f60c169418e60ac67685c9ce3852f05a982384fd57d85070b420e76250b0c348ccd8708172d09fa738186708b919a2d4752dd830e15ac18665861982be8608699861c25b9231ce3ec34d6b16b2d4bd0b70a932c1832b6509fa2b4c307d9965e85b8708cb30ccd0eb1c2688898708bd68c1a666ab6b58344e70bd30cb587e9c25cabe19f2c66382dc344e71a6c19890ef5ac5ab7a1832d4548c157c709da16b2f47386897d3842f46785c8bd39cb596a0a91890bb63c508d3215bd0bf12e6086396a384ed55d75)))
(br 156
(br 169
(k 9 14 0x1ee6a86845c9aade8ceab22e618ade9596d4f28604ed09bb7a52838d671371227b8c596734c8157316b584d50a50a53b45ab0ec685287197eb39de2dce3585bd30416e17e529c618f3bcd561c565630629de18638cbf34c314608bd1c634c33cb535c3043453717326e35abc97e758528c589ba666a8d33dc0d1355cd0429a25e85e4c39161a66898a1a61723a8bd30c6bc699632d4e761438c17e34c528b5304cf0d11de6182c26783445f99e608c33ac6998a18b4dc26e608f70c334cef13317e34ce33542dc48428460ca96f43f56309734cc506998a56834cc52b62d4d539c5ecce983322182734c3ae6182315791bb17e182b9b161373546085a92a2e634c6589b9825faee37a61d8d1871822b269ab676b2a0eb1ce30cb597a2665acd50bc9d66285f9671af56ced0344852c25e85e9521a2568689da21e60850871a1e1a2739aa3e84a830ceb314738d098f1735acd50751aa68834ce71c65a8e699d19d5cc1a2bbb2235e635792b676b2a1d63446b8b59aa17e7b85a937035537196bb97e1aa2d58d3b43bcd305b8c517abc8b99da7397233e36a2f4caae617a17a68876ae6ce83bcd31cd2fcc50daae65a8adb0a32a1aa136699da1b55ccd11876153756575)
(br 171
(k 8 13 0xcf12f15b5acc19da87838c76a5e33cb597e0bc9616558339c2165b85cceb16a678b59aa16a2dc574d50d516eca9c625e38cc18beace2d49b8cf9a557c97b16242af92f5b4b3b361a54bd7319560c6956b2fced304354678be8ac96a1aa5655d08f33656cd139c33c16a6a8ad18f344e76540cf2d42d55f3545e9c63022e6ac81ecc50c536a5aada2da644deb4a18a2d613ec5a4219e5f8b996b565953b4d317d06455f5b457c38c2fccf5f5b534a768be8c497d36a5a9ce0bf33c2fcc79ce19e2fce365563)
(k 9 17 0x16a698d29da6545b43445a85ab2a8982f4b516d34435a439daba9ce1a61a62d43445e9cebaa161a60d52eab98eb047975354699c65b87693e023cfb67c2dc68a3e2eabf9da6185fc57a222dc574ca85a97f4442ccb73541ad5d4df95e67c5d50f21c0d1215750bf9a25a82bcdeb7e10b34abab3e342bf859b0e6a94673b061213b41b92bced0ad1a25c8b69ceba81da43aea694e357c3546dc33dbd076b7a7daea1de5d4d30c8869aea768ba9deca860cfb067a4269b0ab5852835c8b0e734c17e7398619e30c1c61cead96abab0e0eb56c3bc69b0ab597a0dbb222fa32db52da58cad98e33c58ccb2bc33d8716d2e60cf56cb996b654d30719122e656ccf0b99126986787b32c5caea5a85fcb695b2246e5732f415f32db50bf33ca53b45b42958d10b19e0ea5a87384596a34c7591a1d638ca50f70b996a7385cce72bcbd6141370a339c9790a5e85b45e9ce2dcb55d45cc11e7396b15633c5b92f2d40e756cb55b430c738ed2442944887396a46b2a68830ccf091048b3a68834c91654ba8cb897ae66586899e768619ae2fe1da33c2d4c317aba9d60daae660cb1a6e1da0793b5375d4122978c79834dd9512f07dac69bb0a17e1871b55d573173176cda5eb68ca8af93634e16acdb0a3362f57519b3455b39cc50c3b72684e08b1b6a36ab58cabaa1a361434d6b73468c724c1b72654d08b58d3306daaea36aae810ac2b721222f5cd2c615e2d6878c29de57cd31a30b59de3ed8519f39dbd05e9ce1de6995f6b46e4ca86dcd1b0e67ccb9ad7342fedc8afb4668434dad2d442c12e5a9ce2d677b0a1de39cc55d55b0baae66145fc60d7339c39c734c1aeaad98f18d0bb5d57715b57c5d45d4d12ba85a6e1a23ec6ecc2aba3063067bb1ab3868ce30d19c6c18ca86557366c5d57b10b37666cbdb0e978afaee34e1123443b4cf16a30dbb0ef2cc6fccfa162ea372c3abead8578c1b7661cc78f759d6d35559)))
(br 155
(k 9 16 0x1ae19aba9d616a2f2ba9ce3841dec38ca825d8f0b932a5a9ee3bc2d42fcb93b45ccfd02f661a4663cef33416e669c2ba9aa0bf3ac33426c5f844861a661123e83bcc33dc68b721da30d775d4d53042ec738dd98b19a39cd50b53b416a634d51a22f2738de85b98217e699da10a70b0a31a39c70aca062986c38d318277830c384ed0e1344a90ed30439cb50e11ae66aea888c396315d15d39c30630d853b5bb1ee30658cfb0af42c2ed932c665c6143db761ee63d7f0bb216b996a1da1ce5aab60dab0a6fd8532ede98d3425a8951b42846d4d18ed30a5a8f218533e7d8d11c20f62d4699da4281f4ef1ee66aea2fe2bcb18daaea13627c5796f6ec68c4dab6768bf34c224508dd8af0cab3ead9ce36a3b5753542c65d5a335c354f70e10654a12ea2ace130ccd0bd14a1ce1a68596a16aad9a2888654579ce1652bccc8d50d51c2c29633ec42c738bf86a8e165c2f5853ec39c56cfb6557506a9773ec75b0e2fe18a325995743265dceb18335ca73f55917515d5cc688ba97312356c1734cd7542c6898e18eb18568668ad0a99765b9a2354d303065ab16d18c5aca5f42b456c56cd318f62cb52c6ca85f8569a60b53245f4c50bf18aca91615a68af218b35409b3549f15b23c569a605f9fa628ad1923459957419221656cd132a5484d812a6497365468a1615a09f655bb2e62fcbb19f56cb55d4e70bc9161752ed533bc0c1354af85a9ce5f82a65f9260c11aa4d93e15a26ce734c2fc6a8654bf54c2fce71365b8ba8c586093e4d869b1a17327c354bf48c5d4c596e16a2b4214bf0bf3545b9ce5d81cd6259f48c1aa5b8cf9cec1ab67683350b0b2a4619a85b320b73842e65b8d117a858ed5d43b43b5530538b73350b30417e22c5a96e0b718a344b55d4e73ad57)
(k 9 17 0x1bb354bf09794e32a334bf3245b9c61c26b85e95f3ac31ac59ee17e1753342fcc13545d4e10bf2f4316668cb18a09b3045d8cb654304d5324ef06a9c617e7582d4bf0bf0d794e2dc5f992718d718b3ac3343358f3bd750bab163167585f821cbf35421c4b99217e5b9c635c157334c90cd9369785d4c92fc48c64ac27798231e3bc2fc7798f62cf75b462c2fdbb05f8335751755b4ca992c586596e0d79825f83545297687b76718d70e303258b38d751ae175334cb384161324bb063d235d4649967782fcab18f32cf759c16a19266b7a1922c2ca98261416132448ccb1a70c12da649aa77838cc957c35c354e343d7556c444444ed2ba25e376bcb368882fdbb62c315930ed2d46ec719fa14ac483b4b50cd30e1a661c7b96a8882d44bd8759d8916714a7eb1a07696ac682958d44416ac69fa1774ccc165c1823b4bf187324324f767418b34c3b5112d465d6b0e30bc9da6298218a7eabada860859cad0b52dc3b4325b90bf5dcc10a90699366243b4c12d5bd55c30439cc54bc37262871982306c39faca8b1831aae8d798f192bc99a36e6186698a88862c334ef55c7b83251138cc11570ababa699962c619e60862ccd0cd0a95e4e3324634e118b39d2f0bf1a62e6163634cd0cb34ce1066b2e2fcc10cb973156609d6b5aca0569ce11658ced2d432c69ad61c63b43b4d31c21ce1ce5498a888c5852b0e05faf217e73916628738e32d439c5fac67e83b43b44510e1c64450b0855ac3b5632fcc161531)))))))
(br 100
(br 174
(br 90
(k 9 15 0x1f628e2ea679960c12c2c0ad609f5ccbea221f6146608b58fb15f0ab16e25d7332c9b83d973173584d74fcd507d85bae69f843d7719ea48ad8b69aaa38a486aa7ebf89f85b8cf5dc3ed3b17521ea383357354d610bba1e0ad43ccf2e62eeaf8b9982ab9c63525e432d531594dc1aabb9772ce62cb9996918cf182a482b4cb1c69f84fcd50678a7604cb5ac2be292568b935428cc35fc35438c2ea6aab60d556cd32624d8b995f24633ccb0a70d326c71843abe19e659821965caae76835c38d5b04f93617d375d42da6555b051a46224fb16f18356c6b8e34ec1b156d754fc485491230d74fc4fd5b605610e302f85bd230a326ead9315d49b056c875d4b355c7b95a292525b1342604744d0ada9f9532b2918afaee16e9f8919469b82cd491774dc2b20f2caa926053f5fc292ba8c096d28d5b17704da6e2eea4aea2926055b55c5b416291a761ee5d53f17712118734a3cb2a30e225813425b549584d51212fe28c9f93b0588a351ca489d96616d5653f3ec29228da11832b29f9ae10f2fe292ba85ca7e5185793b09b4fcb156c2462242cd77136908ad84db4e246ab90e2c42cc918ad95e4fca34dcfd1753061465fd3f15b51c16f33ea48c1a7ead9361360f6183224b72542e62bd8328c1bc4d8a4912136136b9946146b08b15d4d7444e71532e6302694baabe2ea4ec9996b2c21674ec54d373045b54703b85993638da70c1585496840c32ed370d0b022ea608bf87b92eca88589b8f657cab8cb2cd491374ec5fd475dc1865f45dc7d1c560c1f45cdb11bd6045fcc16542e66199aa48cb9731865e5371110e71aeab8e32d60d72f287ac29d86545e465aea878b08b0b425e58751d5b16116135c6ec1765baea7197f1610b70b760466c7760c302684d8aea0d52dce2ac232d530b0b4abb8b08e2b02b5ae61812b26845cd8f2eeba8bbafe9b8685751735ad5f4fce9)
(br 106
(k 9 18 0x38d471495cc5d53756c1265981fcb32840f25992a26e276af91210e71aee48c5cc2545cc7f0b9ad6af8a33a53f16b16609f166a3ab64ec524bbae62a656d3727e2b61491491f44cc7507f30c9b1a525456c3d93e1492ce56c7b24d7517533e2fe9998d22c4cc9fad609f1862c4890458c21e4ad12ab0a4677862c5ac5b8b5b1ab99374fcf704f9ae2e62e6718bf9f6998508bf0b72fe71af631c51c9f97326e1614fce328c266b9aae16d51c16b1f4ab13b2cc5784ec532d64f8da09b17e2ea58a462eab98a38c35fc16291ad69983ed75044ace2c5492d64dcc713755cef0438a15d45b457c5517328c9b2ce15f2d6438ab85b55757c9b2fced3040d32d68798715b1660bbb2a15ec09de91833577123675a558417731eb0a46b3a762fe3021b12ae5fdf55dcd0ae62ea15e5d5771bb59c7b1962ee5ccadb4e778d49833b4ab85dc655832bc76afe11666a460bf3b417f5dcd0b2ab987799a608598c157d490c385dcbf987306334ef48c60ac2166175306196bf9de2ea6ba4657d490779720e3694cd56d470e72ee18b0ed1de4baee08b3bc5d84ccb78aa4d82a9da91aea1da6085d834c31e4daea7398148d5715756d374842da585470af4ec182618b5a7e54d7315b2d654ca3b0e1363045888b3ec13b28e6693628e0af18e588508af13e66b762fd6d16d5fc9f96713f05ca7e5889f99a565730ca95e2c466ac291869d2310e27c2bc931162ac59c59cbda7663c2bcba8c75dc5d4ab0cd54c7b2ae9b87d84d8bf5dc60cbb890abe598b09774ec28eba8578584a34ed8356c2e6ac83e8112ab97628c9b15e9183d8bb1af2bd7717556d370bf2fe30656ca30458fb34a51ada16d28c5b48b5ccb08ac97325d3f39cfd)
(br 98
(k 6 15 0xd30aba922b6a39960af39d610a983cac2136186b085bcfb2ae90855d232fce72dc28e9084f9466593a13f2b216626d2114726e5cc810ca1b43a8a14845885097e5789b8bf1025d9ce28cfd)
(br 178
(k 7 11 0x518950ba93f5ac951b4bd9213bc12aa484aaea719820ef2b460856cc11ce38537262ab89f93b0ad15b04aaf2609de27671aae1c215f34ce327e8899a2b633c9f89b95314956c15e48dbb32e24660a760f622c498a74fccd0cba7633c29ca48b3a76bb8b987519a9f843843a7e16633ccd2b4e112317f0a35cd3f0cdaeaab82e651a7ea982e451a7ead8bb851ab69d828d3f17e17e5686a4752cc5d42e6ccab22fd7717556d4939cfd)
(k 9 16 0x1ee6087d09d9de2ee718a3334708ad860a8e0a33053f5ac2924c4af9822755705e50f2faad973068487a7666ac24cc3345fcb0afaa49d22c25cc4c57d0e31de60a221333bc7d973099aee35c292b989d9de246998f730451c9d95b27e738e15845acb08890c32fe224cd1662e630c2cc7b99abb84cd7326e609d21370ad524cd1d20b33a5990ef0821d2104d717338cc10e91610893a55b07095a919310e93049d55c0d19c660ae628e5cca49ce0ef304708e71e45cccd44595038dc50748aa2e671b2a608292d2b8a1312464fcd70ab9de43cd309baae16ead93f149444e714928e4dc4dd773a59527407119ea498251d7d0604ac9d235dc50578ad714e71a95f4fd05f4afaae292569c60c352456d370bba6e524a39824fce915b28e4fc5ec54d3330419e568c155c30c5dd7d3f4ef3341c2b0838c77aae5682c2a9837a8ead89baee4fce90e12fa38c48d954442b432a569ce1de15aab9c232a6947094609f9364dc3ece11ae1ce60470ac2ca96e3a238456cb73b41daa39370a34fcbb9d24e8524e90caa92d283b4744ad6a4ac8eab022fa216caac21ce38c679a128c2eeca9d22aa421ee34c7d8b08ada8e2d69f9372fa778c08525731534dd952be749824a80e3154524d32b55709b96e2bc2dca738438ca30589c688816e878ad92ea3865470ab6a493729251ccb0f626456828e4cd6d32ced19516d51c9b9ce0c75ccb09c2919312741c244442c42ca332c9d4fc1545849d0ed14738cad1372c25249912328d21045a7e26c55826ccd51c51cad9860ad335530c305398e35c890af19a1865195a708ad85197d0bf15ebba9216d306518d191607dada519622b64ba7e08b3bc28cfb0b156d4739cfd1d575)))))
(br 186
(br 159
(br 126
(k 8 13 0xb305dca7584b98bb94e53a8e5cd791735ace916b08b2c2708b557c6a99617360ca38b9aa61d22c2adabe26c5cd6b35c19a162264755e4538b6ad65f82bc871ae0ea519f62c25cc2c2a392f0cf59462ccd96548ca9af20cd56419a67ae6b5855a6e09b5b46b9f6778dd9a915b5843bcbf1951c2b98524b28fa568bc8d4a9210b5e4adab24c82c21f55b2cc2b65186555b584d715b19554c35ca18c3ab6ac861ccaab65cd6126cb509b15b21c2d42beb995e978b10ca9615bcb684da8e5645ccb0ab65185bd6d2b228cbf3ece7)
(k 9 16 0x9796b5cc26c569f64dc25e654a99161aeb58fb1a23286b8709de38c5cce71f61c29b8ea0e76049898a3b418b346b99c63a47684a8e30952b60cab09ce09b2c24a9ae3b43a468c7d9c63b4c16c45b49d0e114e6694607518a658e11c6bc8952d629cb70d19312546293225e3444d8cb14e3ecb595a2da76827c29d2f2b45ad111b435c778b99d21de568bf06d2d63a57914e6684d87d8a7384254d70e13b417e29ce91c6669461a338c1de25e7d96b7140ab3bd6b1f62e63ece35946d16b3a43ec1f44c8da1deb59aa3b4c167c3bc6b835cb716b2b4748b58da1c6519160e948ca70e12da0feca9311492c2568708b0ada4c4bd038d2f5e4b599a29232ab092a09f1c22fc5195a1c228c369d11545ac14e5acb7654950644e725e7d9872d698850d6b335651da5487b8599de2fcd563415668cadae607b0792dc5c8418a72e64384f9367488595e6982dcb98b092e91891a8e1367183a4b757ccb054d7309732c7d33c5645cd83065ac2af8b6aa62be1966c57351c1aaaf98b38c51d6b35c5dc5ccd73ec0a9996bc8bb19b68c27c27c32d473559507d1aa21c5c956b9831aa9ae6b5828c4c99610e568a38b69594bce317213e5acd73ec54d373dc136ad97325e2c6a1830ed6ab63521873558160cbb8ad9431810fa6ab2aa48b9860cb99d2ad8a39aab686a97954c56c7dabe1f64dc344748e35fc51c1e4b69813555b06a9ae1369b96e4bc2b6c384db36a1ab22861cb26ce30bb98f0a9b1a5da8618d26cbc9c6c584d9ae2a6604b68a39d515367c51d6d6542dda719f5645b4ac85bb02afab616221c63d4316d28c564c098b4bcfb584e70a71f60aa564b68ad865ab2438659723b865843b02568e33b4b5))
(br 164
(br 96
(k 8 15 0x1864d99a778669a619a71856d0f1335dc0fad697d02a95343c4fb2a748b989f30c38c85979186698f71f64a8ed069438b021541443bafea997743c550af21e6947965464c32d0f2ee13e6e46556148d6d3a432ccf0e91952da14e76a1e1861535b4be9d2b78cf34c7d86b9731a67b817725c97a1e15343ca716e4d8d72fe1ae679c65a8508cb16e1963349f1332fc12f26c4397743c5f8b738c2d4cf0539c630cd30a73ec32c9b8fb1a67b82a9330d32743a4c315319e3e83d85f8af1769984385b53322c56c8930c246a9830c99ac25b50f0b99867e899a5e32aab936669de328618654fb51c24cb985da5e7b816e1c57326c5f9da25e25eb98b0a8e54d93018e77b2a0ef54c85b02b9ab630e1f4ca98109530d770ef3061533bcc32161a93b4c08cd17ebba6e0fb0b53dc18eb99dad78c3aeeb68508509671332c427ccd3bc5b4bf48cd5)
(br 90
(k 9 14 0x54c6a82dd5b15350c56c15e4da46246449aa15b17d246bb95e658538cb0792b4cf3b428e658619472cc2b442cca8caafa32aa39535cc2f2c98c9b2a32c32c5fd772dc35d5343d5b04f86184e90b35c7715abf89b0439660c716ead9360b126c6547b35c0a712e3e8f62ee5cc9b16265a1e919d226e136898fb2b4b09571632ae3e9632bc55d7f0bb43d9515760468c43c858979f6c998756430eac9475b4b310f0b1b162ae859ae0b355d7f0ac8b31aebf8ab9362b257a6e13e2c25b9f691810e5987d5cc1f4ad0b3176a1855c3d9125ccd733c744e68a93b26e427c9709b06109b1e4ad07e9362b4890ad2bc3f4c31a52fe57912ca8d29aae6836afa2262265b8be9fa3a5bd15581043b7a3f26f454cbebc2888d51d22b5b91e45bc32a5b8f23462c48b6c42b4a18ca8f63f45b95238a60cbb856ae21ae1126a88995a3a5951575f5811f4136748de9c53f41ecde9c516e336a18b99aa3c867cb70713a46b4e29fa1126ab02acab62b6306ab8888a1ab633631462cb31aeab8ea1ae26c6c45cca90af26d110d88a92654365413760ccd8cdb2aab86549b22650d5b2b456d7d4c4e712f1613ec35c4c52f5f432c34698a5e196adae60e735cbbafe1592a6ad82b64d8f6a3851d5b55c3a44daee1365dd2f09717726ccb43ce3)
(k 9 16 0xab897a1e1c29b870a4604ab2a919d219351c979530e31c2bb95b10f17e03c95b27cd53bc70a4699815b2cc664ad1426a9de34c708bb9990b30bf13627d232fa308a1123254e930c1c20cf255734445b8e913119e5683bc6b4e95cd5b5e42b43357b0cd28c2f25698e31a31c7d0da1ce38c30c718539c2988618e31de668b98ad33c2ae738ef48c651da0e72165692f0e315739c25eb297d335310e11cebb873839d6f1deb98fb56c2bc5f8ef48c2fa3d8518b72ee2fd5725e48ced1d4222b9ae63f96e0fe5684c5734bc22ccf3842a6ab8bc8b79794c49916f25e618b792f3ece70c9ae63ece3073a862fc2e6a199e2b65b867a5e76833d570c72622ae6796e6992a1321322b4c31a63ec0aa569da2ae6b98a548b98708655333a5230ca9c23bc89017e5b95739c1de66895385230708ef48c970739232b4979da26e05b986738cb1a61f63bc659c23b5235dca90a90b99966b8ca9c29893a13a0aa274b712e0ef34cad087987154b69d20553b44c8c335438c4bc265771a62ee7182a9d24a8bb869b0e6a84c98a598c384a9da2b4cf15709985686d142619de0fa0af26c553b4d51331632a6768fb32c254d28254638a313aca981154b69d2918748ed0fb06d35448cb98c3997336bb9ad3b4e284a833ca93b57d60438c32ced1873555956d21030ce11f6978e917903eade7d97b2167389bb061ce3ecd504d8c317e7382dc5d85b8ea4489d17e10e08716e448bf31cd53ec21e30cc392e748618a709d3ec3ecb3385770ef2660ef26c3bcc734661835d532ee8797d0d704598677b0e1475ccfb15909710e28cc31a3136bc8518873ec68c7d8438a330d8139d5b09914e2f2264c533cfd)))
(br 161
(k 8 15 0x16a0ad29ccf0cf3b459477ad62c2658e30ab3bc768768b133d47060ac29782d4e31de33d532ca2b218eb5816a63ab2678978c3b1e12f2d4cf5841aac78b0a5e30ea98a99da5acc16844bcb28658779565645eccf51c33d9b64c2d6548b598e25e718f74c5730be8ef58438d650cb93ead8b095b1c225e71a8e0609ee6a82bc90ab2768578893840b52dc584b2982979c6bb80f64bcad384718b54c4fb15b07096e3a4564ef0d354d774dc1767e8a904a98e5ec2bcfd19b28c2422ec21c9098ebb89d2242e64a8c8827d656c45958d2b42deb2946989f615276828c7d95212e4d85193a688d09531870bb25c63c5dd8b2f625e5d966b08b786fcaf1775bd6d2fead8654b6ab62c25d99e30e1765ecb30bd96625d9303d8e35eccf0df99e37ecd8beafeadab231a1362bd5b0ac9f61a356cc6b2a1af56c9b1ec698ad97a2b22dd6d04d93207b68c568d35f45eac618f2a466c7555d312d4e7)
(br 163
(br 152
(k 6 14 0xe10d718eb98e71c61ceab91326c718bdaae5ac4455b0a712e6584bc7d15b39ccf0ab9ce6b8739f61ae38cf72d42e635ca92740b731c619c225e718ef33417132a5a98738c2d57d0ab9c6b98fb1573bcc1)
(k 9 18 0x314354d096a0d530cbc99a0d517b3a43a4cb30c26c352ca9d25a832cb55e426c5bcb53ed230cb2ae1de7e99eb987682dc9b1da5a81ed9d3326a8cd0ef16637a6b4dc96a74816a7d858b0ecb8518d6b0e39acaae616a30c9b0ef1ad5cc5cd9517abc9faad82eecc9bd1941ecb31867495b1ae1943a4f71bd38ccd0e731476838cbba6656c56c284ad9de619aa0d139c778ed1233a49d06585382a59530cbc9de39c7da4625c1de619bd10f5e45cab633cfd0deba21951bb32ed6ab21dac89b915b0b326da10589ce11213a4d9d2918978fd19667bc21232ee56dad15b3b465d7905b86b9aa32d232eed482cc7d95b39db9091b52748ad9bd2ee718adb223c8ca818f3ece71964d8e948c61d7732232a2bec8ab604d9f6738e90fb38da172426c39cd11bd38c769525a832c32a65865ae607d2f49b3a4b50adb3219aca9de0a11121865ad733bc332b59872cc26cd70931367d9aa0fb30ede9c60ad98e4d8618439de508519c604d1e426c892d4bc9da60ada0d53bc484879c60ad3347e9c20b982d57339c549661864ccef0ef1731d2618d50ef35cc16ac3bce326c2ee9982ace358c3bc21e3e9d238c3a4b30ef33d730bbb2ac885a8c35f44ccc9abe2da3045e89d04d8992e612ebf96a2f45b45dd951bd5e44f93a7487e8b696a6aa4624631e54cfd384cb07799a2fa708f08fd087982748e10b13bc0a932cef0a304d8f23e8b110f38c0f2878c13a4b56f467cbf8738c9936878e11de4fb2a0b539c618ef2a621e2d40a354cb539c6dcc36f43bc4d93e2b290b0e1c2688879b70b11860b760c43d8754dbd0c10d7a1e695bd6b41951f4e71d23849f5e55b0871622b62da629232a42fead870a465183f4e71c21469193a2ee2be5fc28c2dcb148c26d7707d2cce7059a5e7196a0588fa3065cd2f1ae5a8ef02a91226c99822d6d2c438c7d354c13ed61))
(k 8 16 0xfd1ce0e72d42e65a8ef2cc1869084d96a91829cc31662e62e631abfa465a85a90b5dc48c9d3a461c39cfb0bb99760cb18bc87396ab99662ee4b82acfb2f218aca9732d41365ab462de1935bcef3ece717907732a5a9d21f670a467eab20c36bcc103ecd52460893ecbc9fa0ed35474aeeac8c157c13631417642d953a436eb997b17e34c6baf238476a46ab866818a3ec5bccf96aac9ce7e8c1034d2130ca981a35ccb5564e71da6a8cb8b50fd5cce90ef55d5b0c582dcd756c186608d38f64bdaf0bf5dc304ad8659c235e71abe1ae1ae70862cfd2fc27421cc115234e6689f3bd230438bb97e30c6b8ef30432c608769c6af85b8d70b743c7184f9dead843ce9062c668ea7497e0f61867e89d09b0f6608609962c2549de91adaa9a6602b4b882ed9518b2b58f2d4e71820c183c93e4d96a5b82a49f1de698738c1ab66b8e155d31)))))
(br 126
(br 115
(k 9 15 0x32a4845f94919501363d8b12bd953ec246ca8b913a25c9919519525cc3564166a494715909b2c44fcbf5e430d950a495b27e578524b312f4fc9b1762744fcbf3ed6d059b0260c7489b943564525710d19876041665cc4b8cf715595f40fad2ac20e90af6055b2a655c326136aba421363025995b3a54317314743c5793612e51cd756c25cb096619e56d4356413691859ae656d3716f1835e4b0a7eca8c3826da356c22415e4dab6ca8919f61aea4963484ac8b988957cad8a4946292978b1aae59861cabab62467da8e0fa2c2714146b0b2a3c8ca9529f85f49b09b0810f258cb327e24244b2a27e7d85d89713f28c4ecad966c3a86b696a097961097adaa49592cc4fc61d6d35c302b08565871872c461d2f5b49b2d414756c3225aa7eb69711812daa485a863b1a26e5d8c6946ac9f613f1e460c908b32d409926d2307b56c598bd92e26e2ccadae60f218756ca1b3244ab226e2b2a1b02097584332acab6b883e84fc5996a3c8bf112b6b2a6a83e95907095a3153f1595243625c9a902b64d9775259931aac99526428c5fc48d372b6ac8ac8bf0bf2feb18598a9146c995b5242c42b6b997f28c548b98af4bc2e428d6f2fd3f0518b11529f8c8ab6a19f615e0af16f61c485632cd4924614615a5844d962ad95330d65)
(k 9 15 0x14e4cc5dcfb5242469f853a6e51c3ed73654564565735f40ea5993f0c32a44fcaf59c30ccd06f28cad0a70bb3ec890fb0bb9f6448c315add87d95b0a75249bb2e25e08b2957913f5ac4bc66986b9aca13f0fb4edb10a36056115f14e28651d6b10f2be998a389d93627e216a49475ccd718d1332a6b69592fc17e5cd5f14954c5255b2760ccadab9a8e28eac98638a177302b994a57c65c246cba7e28e1129b89bae6caab21732946698719318156d595f41732468797d1b15cccb0d8baaada8e13ea193b654c6ac209b2b250c9f860abed4863826d4743d9713325e13ea18b798751c9fae61216542e6d289f1e5610c714727eb9912b696a748d50cf05cd2135cbcada0bbb1a08b5f557294246524b994a0c15ecc3a8e2665e5575b5b50266b68b69862765258116d2e6b897956c64cb597955ca52c2d284eca393f5b5674ed97136ad97b30cc3ae64fc9b943564326ac97755c6344fc4cab2a994a186b0b2a2ee54c33431d9512e17330caf56428eb99495c448c9f812e9d9661124cc9b1592ac59cc189d9865784d8af2c59558451c19acc88b27e1562ae4fc8b3056b19927e30c5783e9822ae4fc8b65430c50ca3861ab645b0e0b590e25e4d9821475ccad91618256d8712e28e918b095e9986089b3ed6d3546641629d93707dadea4982276578ad92f26e54d870ab15e21c5f92f12f25c54a7e13f5cc08b152b9a7eb58b995b292c399e1594eca193f0b0a7e276ad95313f50d6b0b9a7ebc82eeb98c3ab6a495330ccd594ef))
(br 144
(k 9 16 0x30c77a9250ca50d28e29a56041de5285dcbf942d48aa15e61c3bcc30e9294cd5242cc52a865c42842cc990ef48c52ab26a813748cd512351d7f1730738ef64d3755c18739c64d732cc67a8619310f5dc55cc11770d739c3bd5948c2d4fb4ec38c12a609de3261c6558c9ad60b318ac9996b98598bba7633ce717f13b2fe6b843cb797f2d4cb0c306ab26999873bd2351c316bb9870ab1471aa64cc10bb2d6bbae61ce7da86b08b983549919e305430c6b26748b9aa631a3a419ec6a86b38bbaae12335448d571730cb5fc64cb9a864cab22e628ec38fb0c39f618287832c3bcab51c73ae6c981aa998c316ab985a9f616e16a74a1ebb8c399e2fe35cc38c309d2cc6b8cb15329d0f13e2fce91f6326634c39de91ac2a4b2a32a32a3b5571a519a749590334afb2650c2652f0e90e956cad0e955c654d28718ed154c1524b518713318751d770e964c42c7386086098642d93181133186ea8cd1d2bbb2a1826055b025ce35dc30c71ab632a18732a3e9c66087183e9827b85dd3b34c678619472766b8748c9966166679ce5aac215719617e29cc38bbb2a74864cb99d22e6bf9ae2b5492957d15728619348c9d85dd572be998adb0e32ab58af95330c266a4ae67487385b92f38c54c03c996aba92768999532ae292979c660867832c71ae63ecc11cea184bc64cbb9a109b6957304d96648cbbb2e1664bcbb9c61a5654be9c5585490890ab9122cdb516116135cc30b09532b632a4cd5735c9b1c69d82cce712e32a5dc999872d6b9a867496a0ed16a1235849d15735cb71732c26598ab686a83346a8994bc5686a982c38634d286089194e6696d61c182b69f618b54cc6b2ab086ac718d33ec7b8c10e30ca9de345612b66a8738fb1c63bd2f0689c63bd571612ce18134d5b5ad3b1574dd65)
(br 102
(k 9 16 0xb6971294ac8524e9654564a193f3542ae7789f9aab28a18ad38c8927e74ac22c22c2ca92a29428629491ab21615ad3f3541d2acafa0e31d2255615e438ca982d4d507d16a74a7e1d2355430d52956d0a5222a48286b595a3541c64a8b09111f449595e1099867a864fd610e91532864fcc39aab68a1b2a16a61cca961565c9088a625e426e6996355c34a3853b58415a718ef029d6311613659cc31674bc65553294294953a40a54dd931375dc5841fc3e9d2919aa048cef354355611a6618e3595490a52ca2e65856b16aa1b6222214944418654d61255950599c23bc3bc718b598727eb08328ef27e3dc7195a538a4986b28292ab95a5a9522ce1572223a5956342be294354e96342e62e6ad9d2ca9861572e6ca830d73694444ab8be9a53a4955e41476557f0ef5ac294c38a48bf94930c59826d2309bb266194a292adb2a286b59d216b3559d5644ec3169d9de5cca188795f51c51cad8a3abe112a498605245fa4651ca708930ce90c335443c9f8b5a8e1d2a4861a5e50cab843d57304ef0a738ca55b44449f89f83bd3755d7907194e9783bc3bcd5524ad9862ae27eadad60ef5cd4359599)
(br 192
(br 90
(br 182
(k 8 13 0x1431da0a339c9b1ee08930e27648c9f96e738cb58425e7684daae50c5f49dac2608a493f0b70b399e57cc155c13f2c5611463054300ee5289b304b0a922c6a186097354c3ec67d5f2e69fa5e718136768979f6a48ad8739f635d3b0c115b39d4317f25e3b433ec38fb5853f09b1611624bcfb1492b655c4fd3b68c9987385196ec389f95f2a6b98294b12ce4b9c6149286608af8afad69f84bac27b9aa54d4910f58c9f97f04d9735252f0b99914fd6b0b9a7e2e6b594957cad85f46d5231236954955c32e3b848cd7166da8c30da99335c9b1b538d3b0b9ad639d431e51d113b68c56d6b15b5f5a516b0afad69fb8a2be54d33584e9)
(k 9 16 0x2ce1f6a193735427e718d509faf274b8a13b48c50ccf074ad65641aad2abe16b4bcbd0fb34ad6832d5f1535e40b75cce95adc54fd6126226e59c3ed431535cd710b8b4a09d2959354cb395f27ee29ad02bcb19d21d2e294a6b47115938a7682624ab8a3a4ad1832be5656104bc9b1e92e22a9572245689f92338a328710d08e2ac848ce927e1367d8f71f4162b99232be3eca535549074a7615f1d2ad8e358438c4bcbbac2187584e71615642b6ac9d2a19571c51ce1ce3b430eaf8ed3052f0ed55c694c38d70c13ec56cbb9c6b085dcad9932c2d1897b7e2b6c39d2a4afa1574dc2e62e6d09934dc4dd5b3a42e6c98739933a439d5b19ea187196b4fc1910a3564e716b1f67ba7e55c106ad9670619d26b8fb0ac8b10a31d257ab61d26b8fb39c71a760b59d2b98fb0af1661f6448ac98a73829d3f19e71a86b085995b1a11737044dcb9b9a74ae20c154d310f70b99da19e718898d52b273a860d526c678cb0c195a738569c609533c76982ab85dcd502249f9ae5b85986b9126a860d5b2b4e71730e743cbf8cf38d61061d632ce2ceb9b26336bf9612ae1775cca50c315a05538c5696125c2fed0ae62e652ab615743c65d7f0a72b414a64d0f26c0d75fcadb7a1ae26c65a1eb0a461bb13b2b656a1e5cc2b6584af1844f823559376bf9660fa1063282bcc324621e9d90b13e234610af0c21889185baee21e584bfa7623e8585697354c216b996127c79304e952595))
(k 8 11 0x57c9d9570fb50c1069d943087aa6998694e91f6a48998fb0a9ac22a8a493b694e36542ae9796b2863a452455da51eea495334a2be7d97938cbf2e634aab8a314943c999d2b687b8718ab8a71862a648cb9a6613b64c53a1e74a92ca94a2c659c31c38ca314310f54d33584525571735c44cc2766b8bf1b44bc458fa2245f8da778ad9571c6d287d9332be7b8ea8ab943694ed5b4d5043ca738c0b09469f9c613b0a34bce31a6a19f60dacf9672a69d92f13b55c9f8aba6e06d3ed433bd65))
(k 0 0 0x0)))))))
(br 90
(br 115
(br 174
(br 171
(k 9 16 0x5f82b53748c6b86885698a5989b88889935c39a51c9eab64dcd517d33c214568993144dc688d718a4eb7a19f32e35e6ec91b2a5f55b0b6ab6cd97b17726c8116e7598a3b45509b3143eab62ee718d185b9d656c589ae1da6782fc224d748c625af17f5dcd5524a9834aa384d8b93b55b18931ed795f1d69e8be8639a96549b04ab2a628d70bb2fd231a215b48daf063cac9aa91835523654890d52b6314689660b13145f8d71a275a6e04d9732dc5882dd371d45698a98aea09c9495dc9b91227248c9d9662464f88f17d1490cfa92cd8b16541775d49ea1e39a23d9f604b68be8932e55b03c891172569114c42cc5c99e69826d950931762dc678fa17f2e691977564354b91a515b3167e8ad18b3825c4bca229882547d2260fa9e89e93706b8bf5fd231955cd59089b2aad86a9720b118a7e8b99954445e4ad4c5e118327a5d42dc568fa2265d4d513213d354b96c451c4ecbcab64c4564bc95b4dc1626b89915a1aeac8c51590d72c4b70b311116e7597e0bf48cad9aaa49221794dcbf8bbae61ae6795b4e42b42c4d52760d548c67d5b4dc5d53d056a921629e9370d52e5bd0570d5524ba95f0ac9aa9b91208d2b435c629fa44531604e5)
(br 156
(k 9 16 0x5f4e313f3ec3ad730eb27e1794fd634dc5cc4dd792daaf8d08ed0b94f474ab62b688871857ce309b44c9baee07d2bc136748b696244c9756c2443144dc791d24d82d97938c17c17d5b35c4ec8597e9f8ba93f0bf394eb2dc376ad9110bbae61a15ccc2a6eac86bd7b31e2eab181d58f5cc264d50faca8d72b22e65cb06173564d48b957d3d1371662ee57daf0c51733558519e908ad89b95f27e34e2dd5b5cc3549f9c62c65cc51cd0ab62e69f95f35ce918f0d517556d0f15b2bc56ccf44c7b0c197b2ccbc86bccf58419e6bd6311361cbd93b2a6c285ecb199b614afada116394eb1530eb5ed3719f0c4b3e9b860dbb0cfa76d3b0e33e1a167d7566c5b4cf17b2ea2eac199b19734c2e4b699561d0f56c8f0b699556c56da116d33c31e598eb07d172ad83d99e34a3c8c2861d8956d6d5d456c9d03e98709b2e461d6d56c1ecb699e57833eb6ab663ccd8ada6e1d219ec7ae61ae1ae3457317ec1a7e518394ba9d62b251d8505b9a230662a7e2ee51d5b03a55b31ced1851593157d17534a2bc51cacb0a2ea7585c89156c1222e4d518a5653f21430a30aac9aa3145d4eb0754fc51d5b28444c9f95b4457f)
(br 136
(k 7 14 0xc30b1354678c2a2618716e5e55b35c30eadafe30648c1aacf9af56d610d70c39ae1d2b9afec39aa1ca6183c9a62fa67ab62e6b1b2a17d44c3ac4d96219556cbb9d22fc9109b32e2fcb9ab2a48adaa630e30e5f4baab654c28cca97d2a61ae5b85fafeb9a620a360cbf851848ac219528d7310b1a25b97e316116b98d1961060dc55e5732dc48c60d731a366d7f35c2c45998304d8d760d7356d3f)
(br 126
(k 9 16 0xc08e915411a749370af1aa6053d2e43a43a55b27aca860cd55b41491234f4d53ec2be6a9c60c7b9e9fae62fa48c35d4727ead8b798e314be8bb58cb986a8b7ab22f65cd8f6ec27e73d732b66ba6e28e1aac2831c58a8ead93130a48cad844b022e4d532a9e848d6f1bb5ecada6e1bb56d5323c2b6ca87519e14715b48cb9a7a52456c448ac9669b8508d88ea9f9aa5f4a309914727a1ae9f82c4c51ae9bb2a1321e57d056c6f35c810bf16217e17e9898a3a8c2828c9b09b2fc8903c8a32247d07d2c42b62a8c28f24fca1354b75d4484242628896543c84ec112ba9211ec51d836547d09e9aa6545897d6040f20f2ba9aab685986bab65f49f9d20ad98aa383ed472b66a82c4c51233553b05f96e9f922b089e8718fb14935d630b795f3ec71a760b313635cc195e1954f4beaeaad8c789f1ae0933555f4dc4f4ac8c519e9f83ac57cd54dc7182545f9d66b84f4749ae4dd5b05d4d52b69ba7e5b82ea918af1834fcd51ae30ca306b8e34ec54ccfab626233c3a55b0cf57d4913b0fb58c57cd7195172ada7a2f62a66295f0bf58c6b862ab69b91ed387155b1662fa61c28cfb112089354e315b35d470baa927587594730aac8758bb8eb09148d594dc314488bea929885b8598af17230d2308d1aa654c0b0a3069881d4e53ad3d0b714238a17e3a95932a628b98acb0e7185b94730666cd74fd7f)
(k 9 17 0x1326b8f709b2c49e8bf1232a656c2bd3b3442e67189e97535d3f0d7183276ad9531951622b66ba8e17e9f82de7da7651d2131456c5ccf71d50fa316655814f43dd5307d3561a51e45b4b156c0fad09f616248a8e28e694146ad84fca362d234ec162ca8d28f238ac0867d953422c4d2ada30e17e918c1ab64fc915245dcdf9af07d0a1112c0ab65bc6ac58cc19f635e1c6dd86797765c48cfb5b42c43c96161433e91a9205899523c7d058b4a5b8cd871da51f4a30b10f2b6851972ada8e1af63ca3985246d4973154ad85995b33619e56d872e60aa56d236546143ed231893422dd5b2e6c08b99231a1312ad9472e41f45cabe9e8ac857b4217328c5ec8f2de9197701f4b11429196e24617756491ac631ebd891ae63d8d08b719f6055b4dc1875b5590b9624b0828cac9360f65c81125bb9acf8c2aee2c467d6d2c2c085b81d5372e65c9a532a0f232a2e65bb4a3eb629faea166162584163655830b1b06baa929187d848d63524afaee1461a532a6047d0d2a9248962ad848c48cb351cbbab216628e6242e58356c565854f417356523149244565774dc2e41f4b10912fc2926247560c60d7505ba4660ccdab21221f666d593125085c9372e67b8ac8e31eec0a7ebf9aa2da5ec6153d2e62e2362685471a108f3b58156c56d531812eea48684ac9661da6555b4dc2c463c2dcb6b4251cac9aa1c676a7e5f46145241af5f549276ad8ada7a05bb5e6aa7ec08a48e498156cc2b2a076a7a19b43d471475f4c0ab64fcb914715b6056d6244ec4f45f53b2ccc28d28d29792dc51c146a39aa30c5bb0e1a5524d0ae628e3029dafaad85b834248ada16ec09aa9fac21811daad95f17d17725c2dcd70beab659a9231e5646ba7e1590b735d3f09d2cd37063ab62b66182cd7d35d475fce9)))))
(br 156
(br 172
(br 202
(k 8 13 0x5848d08d5fc2bd730d71a61d248b4230ed08c9aea448b08f2284d50b098a408b08d518712ed08b09ca55c991970b6b262dac3a8616654cc7ae6678c38584b34eca99370b31461ec3a46798618a8884bcb364d730a396630c63d7308d3a56316d0bd95e15eb99632444c8469d24bb0a18a33c1a260c552daba8bf8c2ae6458bd97307b5d4bf8b99322fe23d830c9ac25cd57394eb17530661c58da727666c58c2f6c89872bc9bb7e2fe5ccc393e2ea166bd8c3ada216b999e30e35613ac391e2166ed7513e2da6793767c35c60c4c9472cc438598cf1471edbb43d5b0baab650c19f735754dc306baafe2b630e488d358430e5d5b95b53f)
(k 9 15 0xbf95f28615f5d55b0bfaea9b838c634af5b43957b64438ca19371914f418f50c5f9d6be87593d2dab983156d56c734a184d93f1d639aada6e2beb68d095b5cd753b439aad8ba8e35d4bfb265dc64d5b5b49e8758b6a7ec68604bb8c2af63ad6119f56c2bee28fa98a356368e28cf98ac2ada2f66153d6442feb185f85f95b0bd3adc90eb44c62aea4f460d8d4dc35656dc51cd5d45d5b534217f1fc3546393e16e5f859a5ec28c2a7ab98718b19ae2c61734bd932fe5dc216c993b2f67655f2cc5cca1823cc517ed5823cc50b9b26af9ca75afad18b9847ac62be13b5fd851935cc3957b1470d557d7518307b306c2ac6598b18b98af089394b36842fc1a245abe18a3c8478c1abe729d61b95d457cbfb5a64426ecf8b1afec28afadaad8ad8e79932eab18adb022eabf8c9ada9f9f60fd16d11a478589461732c66b9d205f4fc4b96e0c524469a2218a76c990a39d267c3a5730b192e56c910b334c704d68d6b926e56d35428eb1afa0a151c2bd7d1322c258dcd1cd0be58d732f5851431772e659850d7725c50ccf0d696635a67b2628e39a6e5736146353f065de106a9f538c3edad6e56d0ddb3eec8d696d724584d6b421ad6e5850cb99f2f5cd56d7517b2da50c5b5730b6b26342b999e17b5b442c51c5590b2cd7361416d35da316d50d3f0cfac2346e684eccdb762cc5ed0b614c8868ccbaead682c5910589c665dad0b117ac28fd5b55b71587))
(br 182
(k 8 13 0x15e33c64d8f1130e34bc61caf0b125e67a8e28e5cd3f063d7317551c63c6bd4758cdcb2a28ed18a38a1aeec385dd910a3b2a32ac7ae60fd63d874fd610c985b9ae3261874ecb70bf3b4e30eb1da25e7dae69f97f57c58c2cc718d70ed2fccf1d61a6bbaae17310f26c28ce33b42241ae9f8f65b87682dcb71c6bab8a3b5832eedb84fd831b42dcc50ed1870449dad7876b7e4fd830b71dac4826ced5dcaf0c9867ce32e61d6144b12ddc50718d2912749daaf8bc87d1722bcb18d71872ea15eb18c39952ccd5186286286579570af1d6224b72c46ac38d751bf2bc2bd8718716ec2a260d543c2f2ba99e4fccf85e8af0af354678fd61ca351d5b)
(br 176
(k 8 14 0x2b62b66a8cf18a30c9308930a08926d3f0c33acb70a95f4153615810685a30dcb9ac09aa302342d197aba82f4c0b4661d8d0bd302be863d3d25e13625d212cc9e8d52a63ac2dd5b60c2ec9d840ab66983949918aab8a38bb27612ead9d216e30ac78c29d21212dcc79125f581654550afb5a35ad48c6bca05bb1e449770bd2e6372af9776a5a518f1536a5c50c393f6e4748224d50d5b5e56c3db722b6c18ad9d2ba8a3844ab635e9f95eca8ba867bb2be84d8d71d232a6a8bd6847d058d471473ec54d816145fcb995312f63c3ed854fc31ec29a561c0d356d0f1851815dc6055b062b029fb220c99161629f8629a6ea84495e1d2d0ae627e63d870d116327e6289a35631456c599a62b657848497166c3897a7edcb2a195684bb9850b1166628eb5f491)
(k 9 13 0x4fcd0ac60eb6a43ed912fe5cc25ed0ae6a38678e333cd1b5ea18ca8c79a350d9315e33d4317e4dcbfaeeb182fccf16617e2865cd953942ccd355d7d1950cab4215e34ad096ec1ab6023da91221f65cafab195b6142cc6793f0bbb02634302caa7e3022e58504fc4bc74972c2ac62c6caa8eb985dd9519e2ee33d7d1d6ab8cf851c88a265c8e90b10b160474830a6296248b2aad85ccb91836a4715810b9afad295b57d790fb2e635e6782f667b5e09b6858f50c50c5cccf64c3ed85067a8631ec897f5dc067b36438e950d3f05b8d1868c9b1553d03ea7eb9b5228e3b45cd3d09f8f664c75a6e0d1a7a599775fcb91736055f18506b8dd9c69f838d2f33c17e5b8a33ad73066d791469f85ddcd654172bc9953ad37061cbb4fc2ac5d99e3ad4354c5e4144b71120a3224749da136888e68ed136755377953d3aa9f97b26cec8a38ed136e6b2a21e306c0b461cd65577154444145b9222222c89a216274b2a22238a4458108f302c89aa1d21a5322ca9aad085e4b72f47d1791a168c5e4c39a34440b481068af226d4702bcd526c678c53b4734a38ed2fe43d770931321d21e41123d8e9604ed31cb956d75))))
(br 186
(br 152
(k 8 14 0x13f2e630e64cc1ade5cc0f262b2a9b9fa1fabe8bd25e2c60c566c7da5e2e658c564fb3f4b68b18b99634bcbd51c18a8886292f17d3f55952433c30e3b8caae61324d81324dafab18b9ada628d31591a65ea861662e66282285898a4d8d18c51d42c45984c9733143143147b16e30c2c4d326d952fa1773142c57d336a18a397a14927a618bd1c61366b85885b4b126c1dc1ec9b254c50871322c4c73f55b062db7624ac86954960c62d8f0ad91e11e628628d344c314b30b718e2226993638c2b2b985893638c5e8a309b17a5b9ae35e17a13662a6e18a35d733363ab461a62fc4d8448449fa2a45b854902136589ae0b31ae1ae16e9bb46b98ad0eb2fc16e3c83c99b264264a926c16e4d9370b735c3acbf2c4c565557)
(br 172
(br 155
(k 8 14 0x48c9f8eb30a1d65f86a8c19f61565e8fc9da4488898a06aa16c983586a8aa3153f2fc4d8fb32a17ebc99748c64c63d4332e758d185bda36ed5b78435432eca9850ab64c890771a61aa4d8bf07eb2a6b826cfd3153f0c72f21763ede30c71aa1a33549b654654d709093238a5f47916262a463460bf3522482fcc52c4fd17a75b3e1ae6541dc444bf3148101ed9b48c598e90cb9d2ad8a30e92dcc311133e12167cd5102688c9862b4665417964cfd3ac3ad850d718e0e69126859535468cc29b539a628b78e6b2abca4630a111734c50c55e467d9556d73)
(k 9 18 0xc78b30cf3ac2cd7f067a862fe91ac630e0e319763d435f57b0c3a861b550cbfafabb96f0d0b1e33648c64d952863ad4930ab98cd8ca9a70ca9bb1c6deb3632e34d9b2eec39e118748dad022581355cd195336392d385199316e5fc112f0b4ed6ae61aa1da35444438cd567c791d2dca9233603cb76604c52163a5495f55b2be17d3acb98cb8bf2fe2f218aca9ae91867a86292bbaae19b0cba86bd99e1f65eca1b266152f11318726c6b86797e1367186b8878dcadead86a99eb98c398f50c33d2f54c18a9199b1871832fe7599b35c61ce30c392e60461c61da33422c2cabc212607761c9b18335d9f19f3020e31e5876e41aecfb36ad8c996f2c61fa66d5b3ec0d6dd8ab1d633c7195b1f61aadaa869f8d68b0875ae6b786b5bf56c2b6598d71f69193f0629022f43ecd5684354f70bd1a11246849916d092588584bd2045b4b90b10389aa2dcbd0da2e4d17241d2bc8768d56145cdb5074af2ca8de9852f448cbb9a92fe09b64d730cab9a6b55b1bd1f6b08ad97308f61d857243ec0aac98fb2cc6d4de85533c3ed3f074b2a39ad6ab61f648cad8be8b0b0ede9faf08c21da1321ec2b6b084c9367e9ae08533cb90ed2b63ecc70589fa35a4c8b08de93213658b2a1322b65b9da13631ecb8c995b5ccb0afa628b98cdab6166918af9733b448cdd95b27e63c5ecb33ec734b6856df12e6c28bfb521c630a6b89b6ec6158f16d2f660cb361cd51e42cca18dd8dd966558a197f12330ab9af619e19ea19231736159b48547))
(br 182
(k 8 15 0xbf48c748c78654396ca912c79a15854314324637ac7aae57c6255b1731a1584af8b9aae97871856ce365438d7954caf0f6396758ad9122b65989796f1d2d78cf0e948c16e688e96847b838cb114230e748509da1622864bc493445cb9219533c35c6896e19e978b105e9167e82dcd119e7b9522461f661c1b4b1025c9b2c42cc4b88b126688920fa124a1172e49aa12f1da6784d96e3a45c8e3066ce91d4bc8749da63827ce935c2eed495b1f6644c3848da9322166bb95b65419ee28e4ab6356e889195b655613547951c63c3dc5896e1a23ed2f1fa18f25e518628d73f435cb72a409b3145f8d73f4768f20f238c1e4d73a434254c3c95f7845bcad8c3a8eb08685e1644d50c395f2dc57c3ed6163cd08b0a461c62fced6053f)
(br 164
(k 8 14 0xb793f34c61856c758ea50821c1a9da5486f4ed1e4588e28749da5f46d0509da288a195716e448368d98ed2241536243d9122bd2335419b695231e448d81035d2369426cb365448c71123123604605a50ad9236959522432a3ec4f0fb2dc605872a6509aa0adb2a6b813aad98e2b65dc971474fc750d2b2a6a9d21522b648ce930c1666a8d70ab87b35c54b2a5f4cf1f46042226055b1472cc18e878479325fd2365422411248d8161c48da912330256cfb0919321422cd2101f523242288f207d1e5811470d99237358125e44b2a6a844da90e490226451cad25e15288b2a62861d61075157724549616544bd815f42ae9182b487074b022dc9b56c56ceb1230870a93024dab64fcd30c0ab66183c8e49216541f6bb8caab6c09aa0ee1324d8ad079604c53b455)
(k 9 14 0x1872a6d99710d992e32610275b1eca9a112f17abe85e8978c9b1e12e56cb734424c5b859b1e6a824cd51732f4cf0bd5f47d0d6b6619ebe92f2a61872258f6043ec2f4eb0b3068bc2758fb1232ae5495b6542e2de82b674b7ac3837ac395656cd5074ab6bc860cad97731e6a9f63965f49195b05995656c75b0e1622a4fb1bd5e4bd1a5224d52421843f48109191119e2ccd51e46e4d10adaae5481d4588d556ce96547d51c18d62ce58fb0f22b64b8a96545e838a749a635c2c4c517a071b3e4d82ed872de6547d95b154d560416eca86547b35c1d4e318b3a44bc12a5b9ae5e82f4e31ae67832a719121c438c611d20bb74cb795b1e42ecad85badec09aa3ea7e1433b46a9a30b88973a41d24b9aa23cad9aa2b67492f58c0bb2cda119e0af136a3ab6a1b2a1da1a126cd557c0de6b85b9d61a36255b55c12e265951a20c22643888912319518c79354be84c8612f5611a10c7ac29f83a5a31da35467c3542dd610ed31db719f654c39a33553f60c48cd08ed346b88a1afaad813676ab6abb022be5f47e8be9473a424cd0844c9b51cd50ed2faa18748749da1233540f674844879354ed26c30263afa28e42ab634656c18ead8cf3b5572e4302588cf06b9815844fcada864bc31c56cd72467497a0eb15733c9f962ca860418444b2aad85b9a21d25c8d497a2c227e748a31613f4d7163023c7b3a4604fd56cc31d451c2e6b1866d6351ccf0fb48c31eb087194328ecaa7e342644685831911a1362caa8ead851d5b31eab833da957cd51f53d)))))
(br 144
(k 8 15 0x1a13262e62cd37355951854bc35467a861435cc314599854dcfd1852ae4bca1afa2b216633d47033cab276a3855874a76b18991c69d85998a62c51ccf55c2eea392354c97b2a2c61aed58ca9594ec355816142bcbe8c396619521c344af33d435841222c2de87d3a41d2b08509aa55c16355c2fd6135458c55cb19ae2fce948c17b2e63a9633a418a4b93207d58cd52cd950ca943564cf52450c605231431433545c4919fa0c59aa3167486aafecaac22c22e42e25c9fa6798558c1f4b085f57f2e55f0b955d3d17d17317eaf85dc3f4cf50d5931218f50c518b75842927e8b755c684bb8618469a12cc58d231daa49d22863f5530ac8e92cc17b564b0966a1a5e0c9ab2598cf0b33a41f65b8b1b2ab086b8e316eab8628d10a333d431230770ea598c30b335c30e6b99e2ae5646b8cf654fd4ed6d)
(br 126
(br 158
(k 7 11 0xcf6c5430499aac0831ce96557116f1726ab02695890c0afec2ab62fe4fc6795b52462431cc6ae2af86a8ca8c18f237a729a50d73a47d02bd952dcc7923605610e4b4631a2e2634d517f615db17b2e6ca9810f0b2a162615813a42c2ca8f08f0b2a2b6c09aac1ab20c8ac25edbd2c632a604604d568d57)
(k 9 17 0x35d3f05fa7e6a95313f05b85b97e9f922246c19570c39832c5470af0d74ece965419e314b11d2a1858ca9a6213115750ca39623225f92f1d2caae213f0d73a45f922604147186314912c42c5831d29d854c2f5c93029895b276b8b0a0b11d2163302ad922b081d22c5955854709798aa1afa04089b132628f21872e6e2b921432e67296314361dd51bd38ac08bc85eac61636f5931475ec3a40f223c23c519723264da8e4bc64d3b7258707dac24dcb995325ec0b0a04d26409a0a6c189b0f66289968c60db919326cb087b35c6143d8b095b60cd51e41534c56f17f4dca189b8a9a6218f51d87286b98b98e32fe2fcad9855edc90b99321bd1bd26cb98f2244c555c18a68456c9bb0a4885884e98aa189b9432e633c6b8af2258106b8b16044c9d2ca8d189f8c297a7d86b9534c465464425d873554317f18e1aec28639855e42eecf9aa1ae2fc6ab2a9bb1aac835c9113217e6a44fc25c9913f245591632b2c09aa3a41ca5f8c384c98739439430ceb19e5dd8d5645ecd295731a099634bbab234ac3b5201e4e526440ab2de9310dab0e395815f5490718abab6a38bea921592be4585653b18a4e8a3ac62c62754968c5843157d50c24657cbf17a32252438c6b8ac97eaf8978b11592fcc568d3f18d28615ead83c89d51c6f5490b125e2fc644afab21625642fda53153f12317eb19f610215e62c27e13698962628f20b156c2c6584b151c51d570d550c910b10d52b248b1a2a44ec2045cd475645654316f13aa99577259518302cd432bc176a198aac867947246b1860d471d20af50d5956c2c2ad8e357c48c604a1afa57c3a5470ad923354c284499e0f2614c51c6aca76123584c78c50bf57c585470c5091355594fc1aa5f86aab23a54961d6d))
(br 192
(k 9 16 0x654a186a816eaf8d73a41daaf9aa9f8be8c3a8634650d8956c3a5535b44bc48ce916e50c9883a53b5e4be99555c0ed44c5f876a860ed55d7d2b412a2c45f834d132b5572dc3b4af96d17317355d951575f52f0bbafe2c6122bfb2a2be978d18b1923655570ed30e4fc91ada6a86a86a97d17e918af9664fc61d5b12317d68cc38b9a7eb68bb82cc918aa1662b691831d5b3b42d06b8f2468b16f430ead848c9158da1654e95240b16bd5b06795b2b42b67d9a330e2e6ca9aa62543035461b2a31cc2818e76b4a112cab125f45f54356ce90eb19556c4986389b32a1a6c49da19158d8f2faaba7a2864bc4dca184fd37292d18c98de8af32668543123112a487159f56d950bfa92342a1ae609763cad93f1a35fc979574f4276bf8cfa6e5cd853544f42f2c6a460c22345cc4dc8d292918228918b99372864891ad0b2a5dc64c35d7f13d50d3f067d371b93ca31d3d058b7aa49436555b09d93764c34d4319556d7d1930b19869d93d614e917d2b64fc3269b99713f326bf97309fb765fd5b6543224d8ad9a35f45f4cab2e2fab9a8626e27ed389bafe26ec992f615115646b45641224e96eca848afa13f13d35cb72f4654bea2238a654d295f3543543144bc4a96e23c4fcad1aa0758b9a7e5b98a2b46a8f214658b2a0d568cc3ada1236553d144a199e43c5657f0ad9234ece925e2b619ea198962c61d530b70d548c60d8b0d55653d0ca9891d22ba7e27650c4ecd8a7e2b20d56554327a4fce90e219e5895e1d21d248c0d71e4e923595162a4897959315bd06a86aa46d189193f2b27d856ce919e2b66a856cd51a69f87495916e9d82fd231235645ba92ca82b6ca8c5b0e7486547d8c1b0e1236557315c1a691987524d54f435431ed2b0eb69121d267c176355952469d86193f13b67d590bc9594ecc3abe16e2be62d3f18aa982b2bfa7662c4fd5f0cf54d2f61561)
(k 8 17 0x4bc8897351c5b889b2656c4bd3b28625eab8f22222dca39570b756c3dc5fa7650c276599434bc915841e4889575e42dc2c23ca221711e4d5097ac2488b08912654904bcd6a8eb0b0a28644419551d8758413217e4bd61655575f42fa5ba7a14725e54c5dcad86a8b70b34bc2b46aa923e8244d516e9f82dc7d50d95584286b886aac29e850c32aa1922b086a56155d7d6c40bf444af9575c4286ca850c97a223e81aaafa7e27e9795715f2fa9d922b082c4b70d71362fc448654be9224787115208f244b14446545495a25e1624bc9119e4c83e86553f246489aaa485b84896103dc35936488a19a20b378489154d502ccfb4bca18a18f09666a8d72645845849917b0d72645f56113f57de10d18b34dc98943102345c909b0b31853553717e27e4dca497d35c35543245115658d)))))))
(br 118
(br 105
(br 152
(k 6 8 0x3042bab9a7e196a99671969185386097ea98cf0c592226e4396eab8a99491830795f45dd3f2a6ae8aeab28885658d1770cf66d8115954d43)
(k 9 17 0xd88b995b21c59d3b021d9555c0f60c2609cd2e6ca9d230e09b112ad9671969182dd835cc5cc91aa6ba8284e96342dc59ccf0ad55c658e09233a4624c15f5491430448957355b0c15f53915b2ae2d6604d515d3042142fd230cb5d4304d515f19e48d5752455c32c26ce95255304f9d23021d26056b15f5d4874fc2244d8438cf5cd4303049f2fc538af08f10e29c8904f9824d8448c130d3917728633c56c6589f84fa725f8a713b15644848ccb1123d90e1561969185cca193ea98aea7627657c4fa724d8ba86787b4e44e4890aea7627ce92bc195b40873ecb716b30c558444b5b021732bc54c9b5d45cd3916b2724384e49b142618c282bc438c31dd750b9b02ca8b98c34e48956c2928886aaea55c2e6baa862b62253933c5d427d390ab15e9b859d6b16d2b6ba8adb022ce4dcada72afa7eac85dcb713d33c11208d225832bead8e91ec888ad1aa22450c9caee9d85b88915d31a9da7e0f62869d99e578af815e2a47b12a5bab627e9d89f93e14e12a112498a73a465aee33c870cb27a2b61d25385799643a460a71774ec6590e0f64f98206b11244cad05b91233c9509515a13b23c8909e937224af3a4c308907b15e11e448d54ec4dc9e853a766084e55b0c129d53074ab610e23cc130c2ea749370ca8d556d3d1812ea4dcb6aae15e2b69e9969186086a8ab9932a6608f212a3d88895748c9f26c5516b18d4fc3a4b597712154d43167286635570e90c5a6e276adaae2b6b58af8b3ad63a53f5744fc9b89fa8611127ec094356d591572ba56421eac82dd73186b68b69a51a15e55d56c56c50cb995f5f4186ad8bb8c52beabada36a5f56709f23e57d5d3045cc60c685675745b55909565421c574ac92a2e613eaf9d2c6a7e9c82dc27c614855ad5d3022ba6048902bd834e4a195713f5ac7b0e948c3024e55b2ba55c23d6b042ad64f85f53957cc14f491))
(br 175
(br 182
(k 8 12 0x4389195e2dc4e4bba72624af0b7a7e978304af0af25e4baeab9830c9f8b75d4a9b0a28e56c2eaa399617732c32d5b4e4c709795308716e4bcbf8c35245dc9fa726597e0baa3e59c899822ea2ea9f99613f32d2f04bccb5cd3909d9824bc5258903caee18a9fa72272ba97e678c28c28adb4a23eb198630a6784d95b1f6638604ba8b19a551d8532c4e456c56c55a728f8baa261367d85099e0c995b4e4a51630872bc970af4fc5d49793933ccb5cc13b5acab97f57455cc12c62254918d4fcd2b022c6ba8bb85cd3f15e13ebb90e27eb1a725f9aa026d5311a7484ecb713f16e658c719e978bf89fb1a2ae4d84db0e6ab021893a431c678bf55d5d09f9aa4bc355475d40529d2d2aee0c1294bb8cf0bf15e32c67a7e0b73049b4bc08f1e43a4916942448907926cd54e4e3)
(k 9 16 0x24234a608e902f6c59a369430db94f5395f4c28549396340eab429ca7a5c4272618bf17327e30c9e9aa27a30cc713927e3a4ab9962e64f4ab99eba859cb9aea27ebcb1a5c80cb4e53d5f49100cf6853f59c6153705fa723a4abaf25fc6857302bc9b354678c70c732d3d2e55d038c61aea33c30c679d536abca7218633cbeb4a0cf4e431c4d8e319e2c665aea2ea3a418e4c889625a54f41d55d5af0c11ca27a4dd7555c7484f5392ea2424f45dccdaeaab8659d2355a5574574ba86aa92c689b93f2f260cab89f9d22aebe8bf96b16b2fe6a8cb06097e33c2fd1355c32c619d259d5d0c30c331d3d2e41775f49ea7209e9827185dcc73a42dc8f8c32ee54ccb1aaae922d4832ce90e2a5e55c9996b5ccc8897957276c5874ace186ad9af6246a8e69d24bd491493a49fae664433c6ab1638abf84bd4959c2729faf239ab8b1a27e59c30474a925fd5d30a0bc9cd56c30d674e4136bc8c8ab659c8faa655d7560419e32259c9b9aa4fd8d0889cac285fcb5b0a30a65a422fe3ac6798d18d4dc5f5672b60cf5f43acc893f6d46d5a14f53902dceb27e5dccb13931c4f83ad3930c59c6357716b614d515733d5d0e92721d633d730e6a72ad8c2af24bc25c6155b1d69b93f5d559))
(br 145
(k 8 17 0x54cbf2ea618619368885faae10a2ba5d51111129254cbf0ad0dd93e54cb397eab859caea22292ab94e678e90032acd8c35d4c48f69e91e09f3129e936ad9d209b02a8c0936baab674a9217e4dd5731c59c4c454cb9a8e19ead9575b42da485475742cebb85fad62cebf8ae8e95b40f65dd5d5d53f0ba96d14a6781ed754fc31a56863ace5689b3165b41e57704c982b9aea578ba9215fc5d44696d08130cbf17f0c32fce904397e18d17e484a510e67aaea485cccb8c35d4bf96705caea2bd5b06397229d5d09103daba63ad69e9963023ec3ec2bca35749b8ba94732c55c4dc5b5475d49b05b457a7e4ec9baba5f8302ba8ba89b14a2bc5d4b96255b0912fe5d42fc2bc9b2e55d4f41542ea5f8c093e4d83049b2eab685b4bf19617e608659322ea604a12bc2ae5cc16444b622aec0b2a1d2b68604bf634a5524d5)
(k 9 18 0xad95d2b24f89795e2ec1226292f12f304b71592fc50c2ea9fad62eeac84682bd435dcb716b30c30a47847aba16e23d751311fc5d4b1a7ea38564614a51824f5671732b29f8aca86175565474bccb13913b0a351c15eb3aee1772bc53a5e312ae98225e5f9c62da13e9e89db0a2b2a38605592eabb8b18c0aee2c6baa9217e1775d4975745ac2fd6728616e31d4714717eb19820aca5e2da439772d65fa7e0b72ea5bcbf91e4fc16e5093d15a4fab66a8bb89f026d7b17756c2b2c19f622cb70608ae9f65b93e1365793b0564b19366395614a4fc4d9766a822c528bb9362b255d3b354294b72fc6285d55b29256431aac89cab61591122e55b0bf12ea989e982ba89098d5244ec5d55b2fe0af4e41ec57aea2b2bfaeeae9aa6181364a8d51825b87589b1aa5d82b25b9573542ae4f86096ea997e15905fb1aa4a22292574c115d2b29c83d82fcb960d7530ce54dc4f4ac832a17514d9b19305cb5aba8e7b1215d2b44e53d112cd91e3dab611f61427c21cdfaeacd9930cdaead780a6cdb76cb8f6ad936a38a386ed9716e5fd5b5dc5652f1470a393e0b95d42b53923d5b5ac51ca985f856aea29259cba93d305571492a6292898524bf5b42ea89ab20af5245258b29c15a2fc21c8b08b29d4959d2f15323e55c2ae5fada17554cacace1120f656ab62ae59cac95329d3933c2925652f0ab95a67833d5707914a5f96e061ace5d5492d627aab982728154b6aea4e42952f0ab17515b2ea9c95751c2daa98b3a92316aba5e608a38cdace14aa989c8eb55c2b2152529169799e71858d8d0e32d64ccab8a9a6e4ed5d05c87d8892b62e423ce35b5471534dd750604ad17238d5b15b54cab861cbaab615ebbaba9c8ae9570488b95755b15b60451c60cca947172adaea9e89d8c6a5e25ec08a3aea5ac156578c318ec988f9370a117551cfb1c62fd7705788931d5b11f17238c55cbf33d593550f))))
(br 116
(br 145
(br 106
(k 9 16 0x31209917f2664ed61133161525570b9ac661ca4a8e90858d494f59513b614ac96d027d61362173584914fc9b8c4a7a2be0e2245f90911f42be4899a122ca85fadaa48b08912924dc4f4a49372daf0ab2c68ad86b9cd15b1aec2ac24cc2e62fed0b2a9b8b08c795905bac259d6b6353f0b095968c9982fca503c97e5082fd7f685955243169f85cd3f57cab9530b0b46a4856ca9b5661d335b456417f654655870cf9ae59cb9ad630e39acaac2ac832ac3afead8ae31256d8b0b1afe326b39892c2a4a7ac0861c61d5f4f456d4717e2be565370bf13e9f8c48d4abe0a15b59532c0b343d9556d472b254c54c54d614cc32c5b4b09ae9f8aca6e3d8cb832c6ba8e4fd7331659db313f1592fc35c7b13ea4835cd78ac97e0bf55da35240cb51ca493f5cd6131632a17ea49a332e62d3716117351c68d5f2d69eb9a16e2c24b8694b697e1965b99a2da5c89e94707117ea489f30c0552da308711624b8584550f25189f9472242f4a493227cd75fd75)
(k 9 16 0x2a627c5f9792e2624be9a519563426e4889bb02ac8a998d1856045d4d291226561181234244614ba8c0b1ab08ba89b93b60427e4dd8d245592c46145cc448b993632c244bf63461465b022e66694a13d292538b58b695327a524cb2fc15f5cc5fa9217e9b868c9bb02ac8244acad69e9ae09fa9253831ab38a4aa61815255f06256d59d3f27a658292c0996ac97e1970bcabe5fd731632fd49181292ac85656315959cad856d815ac61d5f4f4d729417f196ada7a1a31755cd591595c4b395313d56d371594fc2eab989b17f05fc4db2a4fae66b93f0791ae5f85f89115a69a925ba160b69532244fc612fc2fc5cd3f0bf3965cc4bac22da136266b6aea17f29d6151c17568d5f2b251cb08b14f4cb0b693f1596158113f2b2c689faea2b65acaca7a2c60b1634c28b198f2bebaa7e4cc9e8c698515b2e6baaa6b085fcb6861d592dab98b6ab6baa8e6b8584136bcaeaa381857531a6055916b0608fa5889f4f4c72f40c15b4d71612fc196b08b0ab617332c5855b1791855857f5d415f56cb986bafe27d755b547069b0a2b635d9518115f35d5904f8d757cbfada2fe5fa760e524458d952fe2e665c634bf0bf2bebeb021792e63b8308e6b022fe4fb2a1a35fcbf5d53702649118d3f45fc2feb58da34e5ac0b272afed0b02ac85fc2656f654baac20e526418ecfaea13e11e27d751811715d4d75fc08f2ce3daea1952faba8baafe5b8bf93eb7ab624261c1847298563458456d6b2fe61da503a97230e17a4dda36a4184cd5d55f4f42a61a65d46588b59c32c6ec59ccb6fd632fc65c376b3a6e26cb98b39962a61165d5672f631a5d5732fc6244aab6cf8116658d717eba85dcbf58c6082dc8f09e98232ab197535d811730c48fe9e82b61d48f1969e84795a5b8ac89e9ae378ac8c08caace488bbac65f85d4c6ab24f9cabf8c38c397d2dad28244ac9ca58cc3b1a6055f524c3))
(br 155
(k 9 15 0x1ae2ec5f8c70aca7e302ad96e1635ec64c685a34f57b57cac85d4c154c32e1ad495dc2944b89f2ec654b39532be166ac8d0aba0b32fcaeaee9d8ae8bf95f5245cd590bf54ceb175175195565730654b72255d0b789f23d9715a15e15e4783793e57d3d56cc30d718e34217d15e9eab654c226be85faea6355930cbd02458d2eaac95d05795f4f464d4914959c2fac087299365464ccab1a32a335755645d4668728c15fd5d30c2dc0f6ad93f1863a808930cabb2ac085b9395f40f6488c35748d13f0b73049f02dcc9a7eac8c108927e2eeae9220b7244acab6589a618157ca9875ab22ea448685950b71625faba2eaad832648995524a98d0864d395f4baab20ca96275aba2baadae6173654ab855d735241bc14a47b26b385b8b1574af8ae85799f6555b4f4d742c14a0a55dd8116602fd77326d894a06194ac98b1aeec085b90b4fd8d52417642d8715b0b9b02c9b2a3466545cd5b4e5590afaee342346bbab22be5653f0892b216eb98ad56d750a516e57c6042bc59b2aac8c085bace58c5ed5f6842b25b95f2ea9f8d898113915eca989060d956857556d3d15b0579862fd7710b063b2e4f55b2ae5fc5fcafaee498bbab21a657c3123d8c491e2bd5b08f17e4b96e16e16e35ec4b025653f574d5)
(br 135
(k 7 18 0x2766b89e99625e2b22be49a7a19658547276598ae82cd392d6ac871aa64ec2c225c488b732c71a8e04ecaf1169c89cb1aac89093951ca56142d6ac95d0d354c998b582bcb30cbaea5749732d47276bb823c7b09e97315a638b71ec59aea61c336ba83d996ae825c7b38d4717528eaf8aead654c9985785ad7515e61c24d5d48460cb58b6abed28ae8ae8ad5ac24c8934c2bc5ccd321c27c57c932cd390c2ad6654ae83d85baba6b8b34ed5b)
(br 175
(br 106
(k 8 14 0x48a92d0af6ac9713129e89eac261408924da127e2dcacaea19a4eca4b4a1c60de2dca48a4ab26158d5b431e1c65b9475b45d5910b94f438ab6b1a1a627ec697b27a5d55916d34a2daba89fb1ab0a721b54f4c08584a3ab62b69e8ad861966bdaea139292adb4a2922b667d391475d56d1850c5ada59d3f1855fc4fd4963587056cb0aa6326585475d4634c0b0a0c697559d53052b029d861cb0b022a6baab630aa3ada998b68c2a7a03ba72b99611852729e8c69392c2272a3b425986153b1732c22dad2a724f55b012247ab6698b398b18b2e6698b99665f8458b99611ecd70b3ab26042dd611852e62fd6d32d3f5ac28e1729cb4252428ed09af5b45cc565850bfb0aa3858d4716ed792e2da54c6d5491592cc4453b5dc2ea5cda10b58916856d2ce52462cb3b122ceac82dd6d16b5cd814fd5d)
(k 9 16 0x28e635592fa614d282256160426c15d26d3b14715d4fca493e6b8699492fc638a495d1d6294cb2c45241735853f0912b2335496341875853f60454cac8b0a8eba81d6be9222346689db02ae8c098556cb70ada425b46b4b88cd193564c296b30a608cb0cb2cc2cceb18556d6d5d45acbc96d5742fc5dc598eb634b682fd892feae8c695a1635b4d28598a51d6c68e2abab98b698d5854902dd6156c634c0a92a9859cada42242c286157f16116b6155b60435c6045858556da50b39aeaea762ea5745cc5d56164c2fac99820e52fc5851f3ac5fcb9aee2eeb382ea6056d34ab98ba85bb4ab0ab615b2b258cbcae61475cd7d2953900c758cb30b31d65fb4630a68d752bab98d29630e515d0a56356b27659859831cb35ac8f0e512e2ccbf03597e7585898532d7f19359c4e42dcb593930ed286685cba2baab69e986037893304e317d12227e5acd32b25f8be8274bf06f2224d9d6182c989eb0a1112449714927aad9ae0913042ceb5a7e658614cb031abca925649c93d30a3162ceb5a7e6597e27258c6084fd6d13f6342fe5fb0216d2fa65a72bc85f85798225d8738c091326c6a920bcafab9a721a32d6b98714d28bf68d491811a34e4c38d1a9271ada61434a6156b4f4d72942724fce31392d61734e4a52666b8b68a52fc14a5f9870d75ad3d2f464c60437b421395dc7599330aac8a4926166b58136c6a921495cd6d30a5293317556c59cbf95b4ec294c28beb0e3264e5590bf18535d6b08d08d6855d17d0de24c5e9a15d53d30d0b))
(k 7 10 0x56cb70c6ac25753f13f176bb860d1f56cb706d1531ec5993e13e0bb21cb313f16e5fad66a85f85ad390ada724889cab2588a48ad91210e0bf52491304b70b70b72fd3d42c5645642dcaf56c27cb78bf52456d3d30c29218627cb116d15729250c912dcc11111491824694327a0af1492450b28616f5753b2c42b223e3da923042de6b8af4ecc356d7d)))))
(br 117
(br 103
(k 9 15 0xb9aba5244fc4fd735842f24fcfd0aca7eb085b462d614fd7554c525572fc2ea5b42eab0b2e9f8baa8e0c12c45e5533165854927a2ea292302ac8d7aeaa9821c5bd790876557551c2fcbaa7e17a9eae6658162b9a8e54c31227c2dd475cc2f263d7554d611610c12c24ed5d161262a9ad632e346ba8a9818239aeaa4ae6ab9ae16d6943f58718705eaf2ac85b979058b0ab5adaba88f9795743f43f58714a2c4acb1a728c11876042e6ababaa48c3aa62da34a326c0ab63127186048f1a335d6111116d304bf4ec604a495d1890d718b2fd6b0e318d62cc0ac2b68c495d1815857315d3465857501627eadad28c296d5845d58156d3f18530e0cd584beb4a2ae3f58d08d2aeae81aed497a17a5b83e8b932d754f415927a16e58ae60b110eb996132c634be89eb165f8b9a3eb58ac96d0beae6ba93d57434ab597556c16162c55d732b6cf85f97d64418138cb0ab63022f5735d5794e55f15b2a617e394608608305c70bf182bca92ba8ca8b718116e728beaea9eaae24617e32aa996e57c2dc2dd5b4ec32a2dd752baa385f8589829e82a932b087282facdaae57d3d04297a2c42c44c88992e18651a8eba8265750b113260a9265817a5e4345955d4551730acaeab58baaa62ea25471ab60b76ad7922c654be8a396b2a6ba821cab8abb02ca96d584162ad8ba8b154cab8bf5e4c14e50f)
(k 9 15 0x4fae64dd7513713f2fcfd05399a09f4fca99aeb0851d7505f899b16b69730bf585530b710e2e616121c6b2fc08762d6129d3f32c0d75b5810c709fac255c5855335d7527a60828c9716e21c1614f4ba94957c5d44e95f54cbf045abe2c22be584bf2dc22c2ea2fc8b57ccb3342fc9e854cbf0a492a21c9e8a4823d834f4bf57cfd065a1e1732dc6597e1961fa5f84ccac97e56c2fccb2dd5f58427c2b2b084391f5cc9eabe15f56454d732fc2fd374e4e50b12ea4f4659826185657f2a615d62cbf04e9752fc1622ea5e9969f8574cd17f2dc27e54d752f4d758417e728bf8bf33460c2eaab84fd752facb9612c4c582fcb12c2bf9aea482a6ba84d99a5b95905b9754fc99830ce5524bf05896b4fc19a9f97558427c5baae2c2a381c5755642ba9faa66bae615d51c604344c2aea5f55b0c2ab6bf82dd3f05eaea1ae588bf0b1574bea7228e575595cc276e28acb0a5d44ec4fd851770cb54d752f4beac2342624c68a534a33417eae860b5256461ccd5f54957d1109d15939435c5ccc29951ac3caf25bcbf96e6b8bf18eac861c62d3f574ab95b2f2326ac99a7e8c097127a54c27aababa6089f95b0b75241825880de4a9ae2fe6696eab82fcb754c1362b66295715b3345bcabae62a65f96eacaea18956c35c35cb70b72fd531772b61cab98bf973345590a527a2ba4f4c12b2aba720bd5d460431d5d1894f44dc9eaeaab84f8c70be9590f2589ae11e5f84a8be8e32c4294bf0b10bf67cbaada1a35f41aec494a5753d305390304c738c31c9e89f97e6683c8bf07b3349e8bd35cfd09cae606bc48962b9a726b8634ae9aea4a22af8c58989ae06baea2ae668bf5745cc136478af99a2fe5f9faaca6e0bfab25f95d4fc18e2fd5d1752ba60866ab29e82944f8ab88f09b27c5f96e2e62fe27d5715d57cc135d4948d0b))
(br 114
(br 103
(k 9 17 0xba8bf088aba2b25f8ae8bb1592fc132ac9965d53f59c35c5bab615d30465a6208f16632d5951c5cc2244c8d55d4588c988f04caea10ec6996b382e6aca225fa920caab2a39670ca95d54d310870d70a532d671750f21aa44ab214a588438cb2fd4955c35435e6aaea9e83124e55d07d2ea9f8b3a920d51f4b58899610beace3e8f66bc58a7ad485841f4aea7e2ea9c949714575af6046042925848fb024389e8faab8ab97d18d2ae9e98117d4e4a50715876144ec9e8e2a923267156114944d8d16734eae8575c56042f2a39735d459cbe93d2b69c82fd7319335d575655f0246abb2a2dc978584b725e5886087e8584ad1f4ab91abe83f48d564574ba92f2c255c990bf0e317e29d2f195196ab94aa49632ba4595b22625e2c28995615a22d1f07146b47d6b12f2cc58425c6532c376b1993584bab2a4c41665e575564b5832d595747b0870ad9aa21d751952955717b07d2ac204cb2d6294a751c2fab08bc8b356c2b2b097e9d855c6588a2ae3023e959354be85b8cb0c7b02564beaae528b38c0aae57c61d594bc1af354355571f5751810b8a8e63cd68fa565614f50f058822c5ad611594ecbf21cb70468aa08123d594e42bd430bf0a714923c5f90e44c29cb11131022fc58859ae6ac857a868882ba5f90e11e568b10e209315489354d3)
(br 133
(k 8 13 0x12a2ce9e89eab627a5282e6c99853541e45bab61736541e5851955f4c689e92252ab213d2b24e4a51753026544889c94aad8abb2aa49750a554cad93d2ba609622225d42945b93d56c2bc479390af11e6a85296eac8bf939574c306192f2ea26e56d590d506f30423cc31969e85249e94a1c648871ab25895e09510e5995b27c2b24d84f4a52cc4f8888ad9aa1115658515d27a609622b22cc6092a6babe2922e62ea4399616632d3d14927c4fc17359c5cd5932c56c955242eaad9361962ea4da7a5b8244b38ab8c699544559055cc5565754dc31a888ae98d354654be8f2088922c685658d55c55cbf86aab2ae9622b22c57517509b57412258aae4aa920c6aba604d516b2fa6086056b624355754f4d748c1494448f03d9569c8cb05390e15a5d49e89510e3d8ac856a924f5232dc4440c5445590d72447b2c42442bc8f354d3)
(br 136
(k 9 16 0x4f84c49f2c45584d90e1ae2a6438b12dc27c5b97e0b75249d8b35f46a4ba8bb93f2b66d55909f9795d5810a4afad28a49770d50bf0d54bc354f70912c5610b39aaaca7ec68a49731492fca518d27e1a509fb4a6a86ab1a48ac25d40d34ed5960451ca56140bf2454930a59c59cb99775640ab5ad73276c0abaaf856cd719654c59c31a30d3b2626b8be8c2aeaad86585ba764c4bf1475cd590d706196e3542dd3f2fc4eca3ab618559c4fd812c41969f86bace1225fae616298831a688bf59cbc9852e6acaba0955d4136618ba9ae635590ae9362c62b6ba959098aeabc84daba0352457d35cb107b1a611e61ace2ba564c697513f18d2bcba90e658488ac95305159c23c8930c244ac93e024c44abad29225d4d50892ba182bc844aea1573057d2c4224d294a5fa92918ad82dc5faae9896360cbb95f07d54d7531a2eac297d02fcb72ee2be588c35f411258826c4493b2c4d70dd97f59c294bf16258cc3048dc90892c4913558d177091962354558c360ca9aeaa486558134a5f42a67b95717ec682fcc35d57117d061b0a0c5615a34e4de8c38beb4630d810bb848c9b2c46ab4633e618a49a930ac38cd95b5e5750bf0b31122de4d8bf30c2fc26cd71a658861c91354558559a2c686a835c5f8af3540f24d93e918ab1831836ec2de4db36162ad98616618616e5fa4632e5e5bd2b632ec09854ed9556537)
(br 97
(k 9 15 0x4ec15f574c151cac8294c113257d3d15305c84dab2a39310995240ea4da7a65aea04395b5d4caae6392c28bc9855d559091ab65fcc2abaa3826cc2ab215e35d674ec38aac98d05cd932b6ac9675f42b64caeaa4804baba5f452922bba922b29897e15913256dad0c095217e26c911d42bc37857d8d13c244bf1490af6145904f26ca50ac8b21c44a95f052abe5f9629e9fa2fe17e56c5fcadb0a2e6a38ae98d4dd59091843c5f912ac8b74dc2bead97351d750bf07d246ba848ab231a112654bf0890912fd5d2ea2ee7bafea4891857da10bf48d7f0992beb58af8244d716b2fd2305ad592958508f15ead8b22d62f62beb59222cc2ccc11bc1bc164b9182ba8608711320fa2dca3aea4da7a6a85b82dc8f18327d470b15ac5dd591473262febe8a396ead8598b7a8e13e60d5b15b182b5a7a17f182578bf96e27ab786093d16e5fcac93e1aa5fa760894ec59844d770d52cd4704a8caa26a39753045d4ae9951661475f4ba982a48488c14f413b2444c86aa8e599775650f06b96e224d314734a3526957d0c1048afad2a7a06aa92564b36341661f4c2a8eba85f4c3a92614a9b02afac21664ec44c564cb51ca98b39610cb2f6898ad17b17b32c8f0a52fc5ec9d9732b259a9217351c177654342b9aea615475845cc5d5471615bc5856b2ce9e8c996705facebb82faddab2b78c0879491684ca8baaee56561524fb0ac8d79932e6c08acb1a17e52a9254c0a56bc489836140c26bc548916345d5612cc2c4c14f55f4bc1852945fcb3564ae8294b70b12bc564c1afe2c25649f56c47c6583e93d1726045898211f1ec2fc68d3d60cbb85644692ac99661731674f57d2940b1604acaeaadabe0b7564c08bb85895b57c7b1590a52b2c09531592fa6055f60d370578b715f5655b34d39)
(br 145
(k 7 11 0xde24c912fc5884fd751672ea3c848962c085893b0e4aeaad82bc6b2ae18135d7f4dc1364dd755cc1362ae5da6e2ce9d97eac8ae8da98d60415d1e45ec912fd95224588bf2ba624c08ae8ae97ed28b9848857491564bf0aeace564796557f0bf0890f2acaeaa484895d1b92447eb1aac9850c1aba17f30a48ab2c085fd5964c154a48aeb02c48ad8bf0cb92236ac0b1a6242e6ac95f614604604d75756b06b8b21bc5882ba2795f1f49b5d53d)
(k 9 17 0x54c2fd6b05853f244b71b93aa27ec08c096b56417e5c89c8adad6c09471871614e456d3f565750c2ab21225cc5cd810c0ac2b3a7e122346aca92c68c382fc4fcb70bf2ccc2b4627ec385c8a50cb6e56b63436aaca7204d95b24cc79472e5754f416b2ead0a7a2b26a5671a92b2c28635a72fe625490e2a921855ad3f6055d57c1669d8af85fa5e0b992e9790eac81fcd712e2fc56421cbf4bca50b7a7e5ccaf9366b8528ad9ae38c8f0bf89e1ac7b92e2c2438b351c244b58b1ab22e44d88714a55826cab10e1614ec2ba4893f1662e452abe27e5dc9dab20a557c43ace13d57c57d3f276b597e498ad93d15f14aa48635492e656c5989f95b1669e8c6939302c28a19732b62cd755642b2a497f13b5ad5d0c1b023aaa381c97e27e4989f897564558bb0af96b4fcd303c8aa06aac87d0e2264b35849f0162aeaee48823c2be27936136328f21223b8574b09ee1263c93d1f45d46055d1c4c11591221e41dd6714918f4f55f13d1c4a509109125c870af90e0912c5a556cb73ec5845f85faa6166ac8ba8588adb0aae8baae61562bc25c5b8b33ec25cac996b0a8e2ae093182af859a8ed085c4c094a2cc5645d5475859313b28e28eb996f2ea59c5d460d8d57c5655d614196a384396e57d5b4f50f02449f54c2765f9710af93e9e94a2ac3ec4d95b2ba13e26c27cd317ea98ab0b330a13e6157f2b69d834c5f93e2ad7756456425c23ca507926d3d03d9ae1220f6ac83c94a4d9621364382949b12222cbf2dd37))))))
(br 113
(br 133
(k 7 13 0x2e619eada7217a33d570c6a7e27e34abc9872fe5e4c08acb0e1aac697ed1a7e978bcaaeb684998f15b565750c4a7e5d4bf957574334be86a98f0cf5f4c3aea1873f5591851892ead0aba31a52a7a2da604ae8635a318d2bad084895d302ac9aaa482fd6d04fda312f61d6d294346d0aea2b62eac382cc6b9aad1ab20c698332252b8a684baaf21a32feac86a9596855d0bd2ba1222946a4bd68d7d4e55f)
(br 106
(k 9 17 0xac8448378af0ee2fc912dc27e2b658d395b4c6834c22d6d33c4ec28ead8c9ab22da5299e4782c6ac95651d7f0ab1812da528b18b35642bc9b4bc6049c8a3aea0b14e58d13b13b56ca4b4a2cec796ec389e81269f9476956d18734a5b855c69ab29e99e5f88b1ee34c4d9261269f83d96e30a2c29f9590b12dd3b63456c26cad9262dcacaea18d4ec2da4997e13f6346956d2ea5ba72d182eab6b0a1bc2ea57b1e31a55cd293912f604a517730a2da6082ea2d962ad96e998bd8ab2fe27a1a34f57527227aab8aba922eab389c9495fc9301e56d13f60416c917444fc9d9496944ec9eb1e5b8d38ab9755dc4ecb3a7e615590226608cf66c55da3276b68346b6b0abf94951d5d57c18d57cbf2da5645244fcbfab216634a15b5d5914fd470d757c7b047ac212e2c647aea12e4fd5904bab2488ac94a5585f8a38bf85fadaaf85fac256da507f63c4eca392e2cc9314714957c4b897a8616c2fcafaee15f0795647b8b65289d85d56151c565432ce182ae89e827a8e2955f63c57c0f2d291ead89e95f16d4bc2fe6095b5745dd8d0d712e25e28e0aa9795f3049b5d4712dcfb0a51591662ae17555c4bcabab2cd8abb1e6782ce4bd5958cab1752b224c33d5d0c69fa52abe9e82daad9592ee2eeab99e2ae59cb0a5e162342126ac8a525e2fe55966af8488adab22b6498a554d390c1175166b684e4a56142cd61060b4a2cc2cc7b56c4e413c5cc6b0c128c7d1224b856c9304f2ac1545d4c115b61ca307d25c5d48b33c5b457cae8b6ac655865ae6376b08b9af630e326ca95d56caf51d0f)
(k 8 16 0xb39faac8acac210224c182c094a56458cbab1eab8ba95756c2b65b4ac9fa1fa22c60aae264ac9571312e658b2a5b44bd870bd1824bc58af2ba8654b69821ec5586557532c56c5899ab08ababaa383d83daee2b49789889794a32aab8908a55b4c15245ecad8ca8c15242eaa3916a982a65eaea61c51c51d5b07d54c529160b151c2f5592bc2daa39572a6179162a38fa18956cbb9672a6529829c8979571675645645eaea2725844e4acab618b14756cfd1475d416e589674e438ac5a5eb682ce9da5e27234ab0ab605b56cb72f5870d7a76116428ad0d393f32627e97ada4f464d593f463417a4bccd182d2ac22da58c6bd8d55c0fa334bd15b4fd7568c60413f4ed8d302b082f58d4e40ab4fca39fa38ac482ad8b2ce56d395b45ec3053b55c5b49f85ea8ebaaf216713d55cc113d5d416e2fa3e9625653905cc23cb1714be9573f4cd5755f17727617d1ed4315754c9c83996e304d3)))
(k 9 15 0x14719e0de276af8cf5ac27a27a5accf0a38cf18261953162b0abe658a993b19e26eba8baa920f630a4fd7557c0f65d55f5842769b8acabec08af8cf1321a64f8c3575110baaa627ebb8a9a8630467833d5d28617e5753f5ac4f4a48c28a3ab2b0819659c5fada9f94960451cb6b4a0d1ac22dab98b9b029f93d0b3a7e4f4bfab219e19e58da35258d16d0b5ada2c2bfa8e2e6ac9530bd9632d6d48284cf334304b94f5750a4ae62e63429e8a3ada59d750cdace5b44f4b6b4662d890e2a9251d7f0b98d71672fd3f18227a4ec9f9816156b5755f18115f4f46842a6ba926ae824d5f15f5649d86042ad595d553614614c595918d2eaafa7e0a1a7654cafb0252a6e28e50cc09592de2f95d2ce292af97f2dc5f8b185257758415950d770d5aee31eac96351d751611612eea38a3afeae92e28632a0b757d6d52403d9aea383e96eb0869a8609b13ea3abeba8a38c31560d11f457c9b2dc1862e54716e4f89d93724d5d3040bf57c684af897564a482ad5f2b2b08b596116b57c9360431659cb69a52e6b58b5a8e1a55aca3ac2ae8ac821d630b6ac66b865ae6a385c9561675ac935d53f064d3d1594fc565436040bf57d815b4a53ecd5)))))))
(br 190
(br 114
(br 115
(k 9 16 0xad8f72ca0c3524a38f7584ab9432722e618616ea3ac24dcab93904c99ea1aea059986b0a5e1a16053d04a861ab27e92f2862b216625cb189b30c35d5d2ae5dd391a65c8918a49610ed55ca9149244bf04a9370eb26c2c24897e5b8cf0cf3f42fc8f0b32b22c22ae26eaca222ae2e67593b4e44dca393b0eb5849135c244b92642225f95b1de23c7085b9a64583ac15228e48851c651fceb2dcd73ec1835fc12aaca8ead8234329329c8276598953f561046a72478a384a89e9492fc9b9d61364b81c48d2ccb715b1225649ca2209d97e6786d0a4959234b34bcc32c4524ac84dc5f9735d55d09b3b4564564b1058aba30a6155d22c2c44a9f6aca6e1623321e44897956547159152255493f467c2b61522457b30c76a92179525574441f618667a929782dceb2b62ae7682dd750eb3ed5950c2861f66557330a17276ab21363b46557355c30c9b8fb2f2af856573575390b12b21629d89d9224443f549061ab65cc60456d5d4ec2449d9f63065f8574b10f2a496e28e1023ed5915d55d390b150c16661a5eb08ae813726cb12e644d5d55c32a888589221362c4898ae922aba922261835cc89aae9c8a496550c4dc65cad9471974dcfd19755c65c4da861433f45e4aeaaeb984ecb99fa2ba9bb0a17325c26ebb9bd3ac67860d37615395642441e5592761592c4aba7230ea1ac20c31a134659ae65842c6585476152f264c514317b1fa2923693d30c28e444c32ae9189708784695e2c4c30a3a5e548fd25ea494714911a62889aba4884d84c9223c8459130fd30ce12cc3ecad8c30ae98a2baaba46162234244234348912c4c50911e4b32dc56cb90a493d2466197607791352476aae1131623b55756c116589754dc2c5391574f455d4334c55c618ae8aba929197e14758444c654c38ed4bd490c2a5e9e85d4fd56c0e12c45faba0bb17eb995b3b55709eac619537a4c96161d4333cad)
(br 145
(k 9 16 0xcd13b55c19eb380fe568ab3bc67b762dd673f419edd8634bc97e12215e77b7635d674445d5471bb0dd97eb394755c04f99a6047096234c5faae9baba11a4ecc081dead89b1731365e54730c294cb15b2e6678bf3f468cad8588d761cae979444186b9aea15d4ed570b98ccafe6184c981099635112ea15d132629fa2baaba6eac827cad1322eea3899ab60992b454ace0baae65b8bf15f19f26cc10e12b42b42b57333c59cc18bf5e42b4bc93216217335c35d7f2dc5684f9962fd330cb04395a5f82fd6713610e65843aea609daab833e57c6357f564ad8c098d59c59d7530ce905e557244608c3abe162265751b91c2654a917b16717517eaba662ae768d2b0ef08759a505faea99b9213633e2fc2c57955cacb7a30665c56468cc3ace2f6ad98612a59c5f9da5e435cb39731621672445897e2eaada66cc8488244c3334244bf199122588328ad26459ca96342b25883bc4f982565730b11362542feb9922668608589221826697e060b7619e382588f2244cd09132ab385fb0656aba88a9235233eba97b3626046c4c086c456cafb463aca918215f21ed195a2be4caea0a95ac4cb1a2be3b4ad936658af8ad95915f31a13229599199182ba84897ed18ac95b604d88694bf5acc33a53d)
(br 125
(k 9 17 0x1a61491615649f16121ca186345489127c51ca54f4584ac854a924f452956658438951627e8b59430c525451c8713d0872a4488c55842ce57d610628d7122b0ab65ac5753326e18aa3875a7a18aa19625b8b0860cbb967182b085796705895ead9faae84a8af8bf967244bf0b12ce57caf9ee44c6ed673043ac60b06226adac20fd2eeadaeaa48ad93b13b048a92759852ee09517ea494a0b110e2c2b1a76ad9fa2c2294cb5640b09622be5dc58858ac2488b0952598598af9671223b84686bd7b694baac2254c10c116f64c5cd77295494bc9b82fceb16627658c6056b1a957cc10b097557ccb16f2ce18235259abe326aca5e9e86c53d18227a5cc32d5b5d425c306548548ad56d751951226082dc305492c4628ad57416260ac6b0852424454962c18ad9631955cd750b09d656c4bab27e82cd614bd470b99522c25742cd596145289e82be59ab2b996b2c6166b0b2627a56451c2c56b0b157c54ac228eb99d61d61d6af9829c98615b3141d6ba8a1aee658ba8a1a7a60830252a7a1a53029e982b5816ca527a0e2294acabe061b7660a929784ccc115d0bf564eb4e4ed)
(br 135
(k 8 14 0xac8bf0990b12eeae82b55d32c302b38a52b27ea92056aea5641e4cd5745653b55c4ec38c6ed672c2c3a5e2be15626445a5e9e8899c6564fd16e2ba568ae9661fa5382b4b31c629d570acb2e29d2f1792ba65a8e056a2632c53a8eb585fc9bab2048996af8608d2b46b0a7a2fe5dcaf814ab397e7e85855f2ce608264c1162ba8326599bb5fc5ed670b35cc6f4d09331a15cc5d57732d2f5241595d4cb0659fab985cd594bcb58b5963044dbd3047d1910b3182c1860a26196978305bb2e6bab2a1821823d8ad16e32ccd2b2b0a8e61829ccf0adac22b629c6b8adaeaa4875a6e5b828e5399e1862e4d73f414aa4967061a92294cd1795649999670857c29c57ce30ad2fd492b29789796e056ce333cad18a15a5f82fc8f99e1226996e0de2eabb93d13d26cc155ced)
(k 9 15 0x565491794e44f466866af2564cf16b0c10c11566684a8ad33c22c88962a485e4b9b522e5395745845fcbf8a93ad832f60b12fe759d2346b0a922769782c559172295391610a53a4678749d61d6ba861491152b58d0a729e98629214a9e8628ad14a9c89d9396042ae9e97214a2e5593b45dc9da6608f524204b08548b10e91b44aa9212aac867a7ac6939015a6794e31ab58daa18ae888ace16664c2cd6152415d30d110ad222a48c09491b15756156c2be25cc30c35853d15d070d3b3bd5b5ac5dc76a86488c593913933619ec5aee2ce9d8858548bc9626789d84f8cf16eaeab64584f4cf0b156d6b0668ac8cd2c450ce1020d3b3344f50b2b4cf08716b2dc6ecc993e19a0793344a96221c4699e5994e16e2be4ec9704695227a5699e76aae698a18fd1492ae067d87615594ec2f260abe17ebb84fab688855cbb85b8af956758ae9572b25f8bb93e62855d5b34ced1652b202c4eb56456c973a5930d894a3364ec9715d3ad7f0ae91a444c11492b2ba8bd8c18eb5653930c1624b818299826d5729cb113e1723a4524c127a4e4a535c524ac8ad95f0cfb262355908d574e90af92e9c9862ae0c2962ae8aba666b8ae9591824e4c30c32b6564ab92e5b8ac9390c130cab17718d2ae5985b8c356cd342d37)))))
(br 98
(k 9 16 0xab98117e608a9034a922a465aea10f0c31962ad7333d39055c5faba226a184dd495d4c115219e24460a7269843d612ae0c329d495cd2332c4dc5257344455ccc95a196ae9430d88a38f291ac2669c23f44e45d49c8b5aba608b09c27d8919ae14732c678d326e25e5d41ae58a222ea679820cf304b085d54732d5d05d54733c52435d4730cfd13b0569610ad525572866993705753b584b58b09470a132cc348c43c116a3a467099a1a617734ced1862ae67a727784c8c3ac219e5485d429d5743c9b8bf055d235d421e61a8e6599a17e066a6eab961156ae8589375d4768b08b990f55c1625dd752baa381625dd572eaa497e679822ea0659862f230c5399ea382c4c1ac25cd5d2ae918bf0a30bf8cf57c8597ea482dc5f8de0b735c8b0bf29c5ea6e7e867a8615d1594dd0b1752b261857cbf10f2eab999e9c9d62c20eb26476a8617eab834d1317e2760d751c2c55b60c2fd572dd5d0b312f22630aac8d296622616244cb3574910d72ae50ccf08b17e34a57458460c5f913574ac916489d61d637aab8478b7056966bb84599eae8584abb7a5d42cc4baba4c82ae5f9d6768f203aced23d592ae1594dcb9aba36a722b650c22c598bf0bf2ec63c97564116565490ac9ae06b91626d8356d47045aae9caf20af13126c4b8f217e508ba8af136588c18bf1791a76142ed7f564910af0751572fc910bf2844c4811370d48da2089bab20da1372fceb24498962458525751313065d4b11752ae5f848d371235fc4dd730bb2c61e44dc914c5592655d0af2f24dcad95e2bab085ba8e2feb18aca6e2b29c856caf50cb103ad612b62b6a1962525750ba9815645092a1592cd2f0992b258cbf3ec16f6ec59ab21734bc2bc508bc9525f97512aa496318117f0ee2b44d9612c42849556c2c257d590b35ccb1a7215e02995e26c25c8f56cb10acae61d62a5611364a92f51cc33f4e7)
(br 82
(k 9 16 0x30c7d8ef1d29795f2d609ead6d2ab61bb6fccaa927696b0cf4f49b93355c4bc67a8607092365455d372ca538a3ad625e16d244524bf3a4c33341162be0ed2fc9baae5aca1b026095208794926e5393355c9780bf30d5f19955d3d09b89117e61a92749436340ca8aa0fb2be55d3d694c102be9ead617e525573045694333ced0c31426681a56255f4f4a39433ac26e2bc58cbf30c524a705f8cd4f4a4863460a7a2aea48a485098666a46659d21861d2ab861957624d74842b2619490c3179524a19d226e09b48ca71de060a921950f30c1d6a497e21617e619d26687d87da921d22fd3728e6b8604a38c3ab2778d733c065a8e53a1e19eaf9c608b27629c9882bca74dd590fb50c4dcbc89ba662e67da92709fa061abe3ecd719609e9966186baae186ac9d61d66785e4cf17a71847c1773045cd5f55cac97e678b9959060b4ab6867ace58c27ad287da5e5dd5f38c1822a82e61e4bf57da531a2accb3b539)
(br 74
(br 178
(k 6 9 0xc31d63ec71ab650c6c4608a48c161c3043ed435ad7502b5575e42dd4958497b0e0d34f4a1ad61231a65e982668978c10e31ceab866a929086a4ada761826681c69d982ab89b9113855d)
(br 186
(k 9 15 0xb70c72b255ce719e0fb3522e54707d96351c39c7799ea3ab69897a0e731c39cc33a414e63873986ad8d716138c5ad730bd1867da8e7082c6564fb2d6638e150c6041866795aa48ca9a32921d6ab9ce4bca498e30c698b92622b6598e71f6a49372864f42dcd3076a921da5acd355c0d329d4928e50c99ac2709522b22b25e8568b93a428667856855d492a581149342ca9593b5210ed1d60ed17238d0f1a6678878d33a53902f4ef34c1a657c918ad94928e7d90f30c57ca38b0a465e8888c09312ae5e93e1f630cb713712326e75a166b8859c615728669843d872ba7187197e15b48c879ae3dc5ac618ab94e10f2648302aa1e3c8b99422ae57cbf3accf30430c0cf57557286286b58c334c2ac2ac9895b1a6156759c21d2618619829b8718eb05ba8e16151c9895a061724cca927092f075a8e524e91828789b8618a39332cc5393d0c32ba29d373845f855d4934c0b755cbf053ab25742f5574dceb0a919e304748bd35c16130caea8e4f4ef48ccd)
(k 9 16 0x584708c105ad3d286186a4982c08ab8245a91621221f45ecc33056117252521067899b620e9182918fab0874843d47182b095b30c51c12270a92bc9311610e130c34c60ad69e99a1c2334ad9230b13041d233c8899a0e317e858d4abe17e9186999e6083a488922584669c2a48304a4860ac2d48b90699d23043a4b72226687e8699c60eb3a561137079584cd3853b0758e158438443ccd3f43ecc151d5d0d316105f8d32c461838d0f33c88b5260834c3050f1422a86b8619a64897a0b9ad6ab8ed60415f3acd70e93042be55cbf33c30cd32e5390b596130c25e1235746689bab660986778aea6e7e9430c35848890b11a5dcb08c32dcc11627587789d9471ae6089c8cd16117355d233accf0ae8cd0ad982619de698608b19572b65847e95d19a679c61823343350b21e16133460a4615b0c348ccd18218218261962699d239c63419e634a94e413934c91574ed022d572b6a48cc911564245610cd14926e334e90914446c561574585810cd1e43622b6aea8e0eb2b6588fb26eac867a867e8222cca92143292c6981584a938595)))
(br 178
(k 8 14 0x3c8ad946186292444658a18c0ac2918bf3bccf0b0a7a55c524fd09b574d7069aba3ece33048d0c08c330454921059a767e962122181304ae99e15d30c709a60ab982878558e134c7d9c6186574e70619c2286678619de19e739fa56833cd31ae1fa758a19ce1463f4ae9c25c838490ab25d4608c4858cfb30e7e9b10fd6041c6ab8fd6942423dcd719e38cc10b09fac6a762ae5ac5843ec1c2658c130c2a469ad632aea2d690a7a18139c3acfd0d35ac60a865e83ac7093d55ca184ec97a1e14334d6b26e1de9194e19e3ac55d990d3524445375e41c61de5699e15b0c12fc91a22a4888a622b6524e10911c21d6aba6eae8658a49de0cb524524eb2765f93714926e708305610ad444d330ccd)
(k 9 17 0x6782fd0b156718e91ce568a90508991541cec38fb2860c356d3d2a416125ec3b7aac86a4ac861d5956d472867e8a182d6679faa38ccab298875a7206a4eb3ec48d33584a18918d30d73ec28c759869e84dc75ab658ca1a626097a06190e5784397633c51c989432f43c8588918918eb3ec18d48ca70e73ecad18617a5ba7a549c216757cab89e8d356ca183366999e48c9b834a67a9258891a8eae81de6789e97a918778b59d6588919421a65585497e1d62f50f0eb4dca7033cd34f433c4c50f0bba929193729c56448d612d62164587e942c39c21ae38c52410e65a4657c9b9c20eb584bd216998608ac8748ef525bb2c610219623c4d962292568524ef3050f091a923ac9e9561d227a2a4eb2fc37656d4934c09f304305493a43ad594dcc33341b417734c5f8e90699d26195a2e41bd3a47185531c6b85b9a65ea42384246658d30e7091a8e4e5bd05ecd8ab69e9c25e832caba7a758519361f456c9195a7385252305b90e16e9eab6698bd149075aae4f5812fc34ce11867689c8ad13d3b4b903ed5b2865ea6254828e5e9ce1d6658549ae0ad0791473ecb10fb2a43eca132c48c29c4dca4942ae98e70823ce717f0975cc25d613846b87d8439cea48a48973a4c33f430c20c478539d617a2920f29e9c2658588548f26b85741e533384ef0792d6748858bd2fc15a749869182b43ac9f03ea8e4cc53865a92589c22c232c9b8589d6292162659de61a1e21626e918c31ee5582baa4aae2ae9e8c32866999a1d20bd39caca721113855d61475))))))
(br 200
(br 156
(br 186
(k 9 17 0x7393a1a60d799ea995b43c56cfb09f890a86b081e4b156c1d6d9aa67398a162748a98c30d7aa67396107587b1af2dce756c29cfb1a672b2a07d39c30c778548791327384c95339ceb0eb30c57c1e4e733c39c5f9ae34c5ec759f63498a057d6d39cc52140cf1867598a2b654ce72e417e508d3254254e9067c5d2a41d6a99331535ec18654d9551cb59671811a90ca62abe3482a47597b39c7d0624e756c1d6738d2986af97272b8a04f6845ec2bd0f51c1ce588ad13237a5b47d16d1ca5c9a22ee5848783e9a2132adb2a2be5dc28469ab651cc303ca420c70ad12a2c4e956d0f0ef1ee5089090f2ac54c9f97eb58a39850c715f39c31cb68a351c1a687ad62d661ab631e31e57ca3b3e6353f3ecd50b398b54cb69632be1670a9635532c62be5ccb6a8e17b2a673a866785c89b89b97ea996d2d631ea18d79532d65b5473ac30c345530518afb4654cccb3e16e2a651af6172314eb39c33eb586659f2f6a38c096d57cfb06a89d12a909a602ec79354638cf2b4654950af1022645189b314264d10d127415e2ecd519e31c1e4c52e50f56ced)
(br 182
(k 8 15 0x7d874a1e05f95b43ced1d638c2dcfb0fb15eca9a252873852856cb115e332469ce688e961415e2e42bc9115b2141b48d344ca86356b186698528718d30cf2fdbf04b8c734469b4613f635871860ed34d6b57c3b42bc1a27194a0872bc972443b4790769162bc5ad87186344b916b2850f15b0b9a7e58c61dad28c9d83bd4769c58d9b306ad8c99da27ec7b6e2c22c2b5b16063d9f1a648a7e1a6adabe7d9aa19e43c2b633c489a60d525c2fccf43ced05ccb0ab6619470b98cb9463455b3b4355850914fcfb0c31592fc234589f6758c795b15b6542b660caf96663d590b751c30a228c295b2b2ca98622263c22ccba8ebc85cca19d656ced05b84b95e428a908d27423c468d51b4d139cc5)
(br 176
(k 8 12 0xc3ab273b0a6543ec30c678d36540f2ac9bd30297921484991e5bd15b3f42649d65416e2649d10a4684682dc5f93a16e3cb2a07965446932d28bb9570fd61cc0b3a7398a19e0605955aca39f657cc305487e8eb654c30c50f61ae1facab067d85dcc1b2a15242cadaae5ecd139c39c18a7dab21c53067387391a2c64c8d365585394714c299504c9ca2142dc60ca323425c913441876346956b57c61c6355f564ca97e30e634c28c3b2a15b39cd10cf5ad0f0748e556c2449706355f21eb598532a459a62c63066042d6c09871caca8b5983614b1ab610a05528c7286d264588c28604acb0a27660c7eb2aad8f2598b587193b1460bf18a9d9d52445acfd6544bc5653b0ef5ac5ad4731ec28d082fc5d922b59596353f3ecd5)
(k 9 16 0x314e70518b99867d82c479079226729ce2f62550f16334d5b0a91d21730b156ce7065ab6768589d633cc514a1132f608b2c456ab673937395570e71bd55cbdaa60c34dcad9870eb1532161a243c61b761ca43d971833ed5b5ec50cadad633e1cebd861da10d51cabd9661fa394cf061b3e6aceb5cd590b997b3b43b56b0e29c63dca53426b48513f1a1215d516b6f42e67d8b9b0e5acfd3540adb46738ea9f6bd8daafe30e68c34464cc30b11327db8a14adaae60c337a6d4fb1a6b59ca16215b8145edd5355954f407393209734c911872842cc9f9f62d661cfd355596340a93b41544e815aad8d2564234ed6f4c50ad1572b258851395950bf08d142de86d3544fc878deb2a1953a4728d54dc3b4635593eca50c7ac61aa6d4caab20d33b4618768e55655b056cd53ec72ad69eb020c70619de2ee7586b8a70cf932618759a2728a98689a366c264e50ad986779aa9b8344d51868784e84e9421223948d0c50e56544685ece519e2f666456c913542b67e98ac393210a13224425c8517b27425c4e8eb5cc6512f2c65dc3157b234d139c344264e506548d244528a10ea91a1ad214269fa4c98d0978b35ccad963734d50b998f2c64c84c8658a3234368a130c39cc796e03cae6599372c634cd5314fb56585))))
(br 126
(br 125
(k 9 17 0x16e588264a5564b18488cc94a2a55f4f426cbb9852be61d592f62b6b58b5ae22d6564564995bcba82c55b5942456112358c2c448c9109129463abe9e81de5589f5dcb5a862b62b6584c392e9d83c8598ac956584ef1c635c28cbf0e32da4f42be5acbf18ab0922143594bb9732ea5b43156116156c974fcd50b2ab22da0bf5b53f063cb1595430b10991246149106ec9916f64d6514365427eccb0a3c9815642445b44fc910b14ecac8f2b098a13635c2fc584ac98a9f8655592c2a18274c34f4e5056451ab69d82cc8f2be2841e5594f42b256c9750c594ad95f0b15844882cd991bd18a3cab29f9aa7382c618335d376155905b8ad9aa30d3b594355610ba8599aab08355991622e4ca98d56438c2acb5996b28ac9ae9f85d85ac9f32d4305795f162ac96b2c215aba85b95f5942b60f25296e2a4d70ad9ae5d8ac95b057ab632aac92a152b298619604d2c4790911f41443c92a234316c094a284d54f4e1)
(k 9 18 0xcd5943156d5e402dd6f3acc368d3d0c30a5394334cf1aa2e6334748e51aa9fad64cc0d563559131614ba9650614d5564b286babe2b2ada7a32a3945942c42e6b293238aac98a9faf22e63bc16d3153b5640c50c55659530a2b2b2a76ad86b8254594c09ca5b9a156c2e4655815653d30ce7065cb096f2ce778618b596629d7f56433c142619de0c3314e756c067adab5ae62da32d790b98e91aab6abe2fe31a5b4c2ad630a2fd9519531abcab20ef29c1d6b59960c51deca99a1965d4e10ef355614fc654725711955b42c62947298618a4cb0a988668728739aa19e778a71c2335870b70b30a50913bccb18e1325f9aa1162b4a5264791622a4e51720fa3bcd514e6785f8cb14e758678ba95f0a933c33c8b32c5d4a73856b07797b30e30a664caafe332b78c68cb57d591751c2564b7ae61c23545ace558c5fd650ca9c2b084699530a17f2dce50489c26a86a9de175166708594b7394e70e12855b30d3d0c51d22c25b45857533472872aae3853348c57c678a70b3196618b593d2da2b6355614ec5b4b2861b0a17b394294d519e162ada7a5e44f5955644ecb5aae0385235853314a266ad8cf25ea9a1e1632de1ca1d21ae72a1630a708d561c2947284c98abcab219a3841c2918e755cbb9672c657ca98d55d438442cd706b8ac9aa3ad87264132758ef1ae15931437eca9592645c9ce3857959537))
(br 144
(k 8 13 0x1d291835462868b2a7384689933c16e3acc53ed43028c3acb731433ccd654123654d12d66a848c699d2315854ec234cb3147497521e1de43ccf09132a32a3a52310f5d4af87b92e6a8334cf1aa5583ad9519e0b7314c31aa0b7097355950eb5d4d139d470fb06898a73832ced4cc50ce914319e2952f067a86ab81daab92f0739f6a198a1a2528619d29dada0d525e04c9cebc8d11c6ab8abad69daca02aeca8853b5752a40678c3154ed5d4ad195594594b90ed29414e678c333433cb089198716158c58d7551cb2834cc31a2ad873aae28656c302adaea14a56cc9aae7683bd235ac5d4b58d130e3b55f3553d)
(br 114
(br 158
(k 8 16 0x33c34c56cd15d4b28d18adaea1cec09652dc34d6b0708488a930c6883347915207934c7d9c20f22445171433c990e29753845d0c30eb3027d96b594b7584294564cf05b8991472b267b0e19e55ced199344e70ed14e5cc16629ccf34462c688b31567182a4cf2fc1ec55986878528e10ba859b0aaf829599564b09867da5e15e1da344e70e719e5582dc9f19e63c739a6a18858688688759865f834d753b55f1b11da1b10e2ab634cb2b3eba869b02b582456b2b2c6a4616134429428eb097514758cc368d0f08112215f17429c57ceb274bd98d0a72b42b4b0922708ac93215f2b4ed1592ca1ec2d6c09221c2c694a7d99617b64d592862f65fd8514331a2fe87ac62b2ad87d98759599165187634910915ac3856116b55c5ac1f63cac2625b115f28e5acc49c90249c2265b13321f63c8c4aaeba82463caca56448d6b30a16b122ad94a2b65ad57604d5)
(k 9 15 0x14305ba6656cb5a8ee28a196b2ae3365ccbd95b1572c4b5a8eca831e4bc5dcb715b3543ad6b3ec678ca8629f61c265455cb7122688c3b1a73a8630a1b15d461c9156cab82dd95186758d156c678c31d60a7654998655752c6619961a519ec2ad68781aa898ef1965ad0f0915ccab091048b2a6285b9c21d66b8cb07581dd8561cb72ea618ad8911666a9f6a386346c450ceb02fcb76549105faa6c69a27396b0ca98d1ce689a604898b2d6978c7aea658978698ab67c28e658bf24459d6b3542ac3d8d4993244e716b634fb4fd61099aea2620a3b2a4cd616947931a1c55d5995c42ae919bd13756c314cfa7e0d54dd850bd87597b4454710f3a4b592f6641323447d87dac29f8688e70cf34d430d10d12864c85f9d29b8345230e75843454326218622230ccd1113442dc4c9aa9b8cac6ab20e726ec092f2ea1964449bb1a222634ccab214e039d3162c1a656ab665d790e709b21656c5da463acd14dc2fd6b25eab831a2dc27ceb5dcfb06886a9f6bba6e1d60bf9d65dcc52dc2dcad84896633c23c599d6689ce0eb05b9d6cc9f6b5a861a25ac35c738d53ec0c53edc56045acd30a1a6e538538b092f344b59221431aa9b84c83456125e50c9139c245230d53ec1b339c5cd8f3ec56c9b8fb344b589b94e48c7f6c439c1a27385397e888cb18714e5acb73ac246b5857ce10e1354fb0fb069ad656b022ea57cb0b0e2458d4fd65))
(k 9 14 0xb28ca16d0e74c426479142e289884c8e74fca1aca2ca7d873830c58a46659d662833c9f84c9d64dc650f25ec2655739c32d231231ce6b8739a619e508fb0619967598aca84f44f42e9420e71a6568658b5ab655d3d194266af868b1e2be63c95585c50b996e246b0868a220eb266b09962b64f448d570c358455cd325434c1ce98873ac22c22552326e3295aca82aec79610b12c23ec738fa0cb51d791a2e290a05acb72541e485157194d31560d10d12b46518673825442875b1ea19f6b29c217e0c539c33d2f16ea38af8c78a107199e42aae9e863c285630e319eb68d118a739370b734d433b414a44429451d116956d09d84fd5f5ad6d35415a879231aa4dc9e93f0e11d68889ba86b28ac8abb4a1371235ad532762d661d3f13b2d6abaca3a415317357d6d5ac9b85656b4f4d51651a24dd43069aca0eb4ed0f0e92ca3bd2306989e877a7e919226aac2c68444ab0b70718eb1a2afa7e55c4fc9baa65f82c5110afb1a55ce10458d11575ace11d25b85399e30cd30ab947196758e91611472d6ab8b0aa670a1e27a0c34f49f9a627a879373541335845acb0a7ae28af9650b298628e99ac20cb2e62fd3326eab9d60a75853f27a54ccb2ae29d472a628eab9373ac584d309503c96e5488135d950a12d66a851cc32a628e6a9de09565430cd53a5235d4cd)))))
(br 210
(br 80
(br 174
(k 9 17 0x3049d0e765430c26e61b2a2c48899a13b2924fc52498a222649c88a08a6081732e4e934c7091a1c639c58809130d3d17331cfd3848887397309d9d656cbba6e304e9654950618b9254609da0b13a431cba9c213138457d1119e66857ccf30430439c450e9385dd0c11d23848d1310b738427a699227690a065d471de3eccb30c2722ae5f9d6678d309d08d11368417e48b2a9c84dc5f9d615e2453f13f4c4fd39c1a66089f996768659c262855d3927e3b44ec19a3f438c912fd3f0c127e0e92fda11a138d4957c55c4e55b0bd9c652428d5b2fea3860d6d2b69d89c8b996d3f462c63d7328c26c59ab63062e69c8911eebfa7e7381faba9130e33356d0e709c95e674ccae23e99a4e490aeaa38ed0c2a8e5b851c8f5ad5b0cbab61667186f48b4e469aae1c61c69ca6608956c16ead96615e5fa76878ba96b0d0a7e1ee4fc28c63aea60ada0899220c71864b8a35d428cc151d5b2663065b53b0c4a7e182ad9a15245b431eb69756141ee5d56d4fc312ba98356d393ec56c2dd8518916e9f8d989c986bb8ad93f0916146f05f9fa2ee488c16844fcabb1e15b55ced4dcd5)
(k 8 15 0x39c1ce3a4c30e93b55b0709f6b5833c9b94a5ad570628cd1821ce61ab62b619aaf860874b2a618ca89b99a708668af875ad66097a1a9214ed4f4181735730b5ae6d48314b956c57c39c9d1825e98917268438ae6b02ad9431731a1172ada8e6a8628c11d935595195060b2abd839cc7355634e44c476aaeba858d471331daab8ab99ab887683a46686099eb58ed43c314769ce27e19f2c4fd2420d551d750629ce2d639cd50e738d393ec0fb38c38ced1cea387da7eb18b1856cfb39d4307196b43c24251d0f3b473aae2ea2765f87d1d234c6a83ac6aa8e619330d538c39c7183dcc1354fb14724276abeb68b88d32ea58c4dc878e72b661874870a6e34c3f4e761c998354e10d52c6609f61d20bf3a4a5187354354fb0c33046349957d49))
(br 50
(br 175
(k 9 16 0x1391ee1623027481825bb029c9650738ba9c69c96b068a7276ada06aa72b6a66ad8605392ba9b87593905f8b116eb98918304b116e75a6eae961060a42b685fa5e3323942fd374cc2ba68cbf0d75fc718ae8bf4dd3b55c3f45ccd7875b6eb6b521613ed7f2b6ba8738f705e96d3ac39d5b5d5390c16243346095b5c40e356d6d246bc81aa6b4709cab08304bd1aa38575242c288f8609230c12ea2c5855b55d51c33e3f56503a4b762d5d30a04bcfd5e5650cd8385db3ad791f6ba96b09cb52352ba8ba8ba96e354cd575731812caad848ceb0bf4e44e44e55d0c99827d9aa1ce978978bc97e1c6669fa1d61aa6b842ceb2fd6b05f8d519638d393b56d0b998b5e4246659a212f62c62d790912645e5732fc17e2f4334d50bf34d8d07b86ab3ed19ae0e94bd735ac16e3a4e756c39c5786a8cb2ac1a66a9621624bce117a0f7354c13ed614fc33438ce114a30438a728729aa1962fcfd066a46748c130c24262848cd5394609f60c3244628588c56a43a4a51824c8ab8c50bf3f42fc9f9233546a4c497f2da608e91650cf27e6a86789f97e3ad110c49ca9199aaea920c1060986729220b5aea5e83ecd704397a0fb2f4d716b33ceb1c66080c33057504c982c4860ac2e29cad4858818261aea1621823a589575c50b116130d650bf1865e99a19616b32ce50c3334e11650e930ca50913b53d)
(br 145
(br 164
(k 8 13 0x659d605fac25b95d2cabf973444655571753bccd0b09212dce70b298309b48433258c9115e5faba15e2c2c3861d61334334b9822c66a42bf9835743344285f912265753bcd518d1950c3665753841aa2fc66a4230ce91952222b67482fd892e61f656c998995d4d501aa8897ec1888b120951626a4d5132306654b75d4624cb5743142dc5d9360b7334cb0888cb1833555d0c49aa9997eab9ca19a2ae2ae7599e17f334a71860cf28e75875aae658d3055c8b2fcd50ae9aa7d8618c3866986654b2ac232a594575754446545d5610d4afe5d427c5199aae86a5752423356513b17b51d6d354ef0c49612ea58cc33a4c1)
(k 9 16 0x594fd1962c40b08cab467799eb58589ca11a654b29863b4c10294fd0cb384604e919ac4870ac21823f466aca2ea6fcc1162658bb0bd34c3bcc30e11a6394b707296e6b8d895d2ca1deb08c33356b56c16e39c34433589574c085f87296e39d7115d5e42ba73875af2b2aae1fa0b7574b2aaeada6e1ae1ceb2890ada0d70fd4f5a316d1aa7d833c7ea7ac59851573129b8abaf219a17e6a8628bb96f3543046a99a77ac2ae809e99f30d6b16b33cef1ca60872aae2d6242b09810c119ab296d35419a26c518c316e6a87799e39c709fa18161414ac0a7a74ab69d85942f265aea42c4f4ba99e2dceb09e8b9aea758d528c7486887794e668314cf1753545e8e10cb3a42fc29cef334fd1111735ac19e2c4889d61627799a1fa18b2c25cccf304768729612c53d0b68caae6cf9aa16b5ccbf84446aba2655b13125e5830c50d48cf2225e59f304444cd0b28cf304fd0cd3541f5b15d55d4fc19ab682fe538cb55c3146696d56d7501aac39de0bd61ce748432c33c619822e66686b4bd35c2c4304b69aa1aa30ccd0cd2f4ef0d518a73829ccd31e70aeab081c2ad99618614e668ba9c219a5eac29e8668688ba8d15fc5fc33595332ddada1624f5a330a5e41821212bc609aa1863766a99a778fb066afe6b8628d539d6106785898a6a8c317518a394769960e530c1de579aa15e769821ce3445d4589aa5b8678d53355b57547))
(br 135
(k 9 15 0x19a0c50bf0ef484d507299e5dccd58474a762d61debba7219e60c1da6a8714314ed60ce70769cebb85b82dcd308f2ec609aab5a723ed612f25c45dd5d2ca2945847084c9823a4574b69aae28ed0b70a51466a8cf0d519a5d8bd1212ca1d2ae9622da584c15ac3a417674ad639c2ba6a9da9ca76ad87686a87596eb585dcc539c3ac6557960c3b53d15d0bf3b4cf09e9da64c1dab69795dc67a5e19533d310e11da9b86a8cf0e50d733cb7035ccf2dc70af21c2538a51bb2dab58bc8314bf5b49e9da9daae0c130c1261c6529fa4eccf0cb0669c232a7299e1ca61a5e0e96cc5b9cea48182ca832a629ce9caf21820c3162608950cf16b3052f3943bc75a420e7244354e50d51ca6087292f385850609aa33ccd58417330d6130a9e89787392f1aa0c39aaad9469c8719611d666ada15e1a2588cf039d392ae898a33061ce9098a16217156ca315b2bc1228992158444d6d3541c6ad8eb3355d0ad98a196b594e609d62f27185e4c114e2c4e516d34429c29ce3334cf0e70b09827586087d262728b08b08eb6b4cd30c2c42dccd1fa274e109d0759821d60b1584c1262728658758ef304cd30c1326287599a0a72645b86088132ce533c2c26584c5732c25b9c2ca8b68b6aae1795b466ab6384bd0af1461c6668728ef0a33ec224cd5842f458b0a0ef584c116119556cc2ae60a32243bcc15b4d55d547)
(br 125
(k 9 16 0x13d51c9c8628b78ba98abb8bb8729752dcd50e50d71ca1fa28cd53044ec63d636143842c4c517a2e6619d6a38276bf92618a2ee498d50589a225e62b1e738354b119612235cc151c3f4bd0d51fa3144bcb12ea70a7eb0863c3556150c2c4345851d63f43545eaea1aa58cc151d6d05b8e118a2f4122a38a39826aac228cc98e10e54ecd52c4608bd584bc93d2ea0bd584b6a8e9fad60a197b052a86519aa60838cba8e750c709fab282ca738529aa7e830d611aa7282da55a8e16351cc30e51aa5b9821aa5d418aa3ac270a920c50d52ec38cb117a295c51930a50d50a53f583714c30b89ca3f427ad79390fd0d517523d3967cbfb0633e4f44856f2fe9d9772dc67c67d3911313960c3bd7530c3bd431754fc3f4304728c296e61a7ab58b592113b16d1812bd834e450d711390c316e60a7a76828d390e544c3540e567d6130a1aab6a721c630cc12c45853d0d70d528c658c30708d55fc7e867cb12741d67293e5b8618b116e6086097abaa8ead8518fd0cb1ca3441462c53b034aeaa39826182c44b95b3142b69c9a2091314162ca9ca069654c12ca2722c2728fd182469865b817ebb85b8a33053b0614b125c3dc3f4bdaea25416e489622ea51982a38a38a38c3276518519132dc51c182a396e33e9d9625ad5b0bf97724c38c7ba8e28e28e7198f5d467d6b4fcd51473061a951c9e86aa76b584a85f8ada426285b583355393b55d)
(k 9 17 0x16e4fc888aba162724fd6b15733c2b65b867867874a7e3849f5ac286b595627a5ad0b22c4e49f9a213956ca49861d2242ad85baae50c9e9da1fa18a9c8e91ca3842f44fcab931314990b19fa4f49c8518a396ead986179099484c509903ad9351cc30a497e56cb739595055a8e4845d54317505bb2ab089f95b5b5393444e44fc71a2215b27e3146ab065944fd772dc1c62dd3f63d5d0b68b6ab617ebca722b61835fc74a7e4f55d3b43f49e8bba720ab50c5b92f0ab3446aa8e2865b92f4847e8a38974e49e8394244c52647e85f9a29fac206aa8e1d662ac2a486242dd47584a186a97b08928c5ec28cc333ea3a7218a1325e9fa2da76ab60629faa495b594272408315393b44fd110478fd3142b65fcaf35547075a764c42926a8c556c2fc2c4e31ae16262a7e5b8ad8bb8cfab69c8b715b0c6a72c18cfaea9f9a2aeb0e738b289d90b0fd39c1d2304cd0b29823ad7530d4904e4810e924d0b2760c51fa3a46ab6617f4fd8f39c24cc318b2e6068a7e738d563cbd8bf8bab16bb83a5894ecb70e93b55d06989c8519a27396e1834e4ba9861ae34cb885bb0627a9d83a46a96e3142dd79186344e77145e43a55d3b55b02dcd557414e3b4d31de1da5fb06076aba9db1e0bc98a758758314eb2c55d0bb0b12dd310eb344e715b1650bfabac79753ac5746a8ae98a344e70e91d66083455b34d0b55d37)))))
(br 60
(br 125
(k 9 16 0xb59750ba93a9e84f55d51ccb0658b73945d49798ab084f44f57532c35cb93f45ac898b5947226b08bfb062ba2d65d55b17b50c2dc352b2a462b622595036962c085b92225e52a9228617e2cc930d30bf2456b28e1852b64896eb09ca2ba306ad9430a3ababa8a1ae22b64ec56c718c751d6d165306352ba96d5242c4638b3062aea5b89f97eb09fa077b0628d5b0f72b6b081eeb095f57458cb985bab6baaeaba96e4bc7b8598ab3bc63adaa38b2a6e2b660467c7eada18f0f751ce304f84997e488a34ec5d5935853f067c62b02488c71faca84f8b75d5610ba96e3dd6550c17b24da91752ca5852315d2c20e351d7525eca8afb0206bb5e1ae71a8e64c91ada12f38ca5063aca12231cbdac2143276b2b2618e3f55f09148c57cc1ab65ba9260814a71ada2dac096318315f28eba86156b19f57c11e71b06c0ab627618256cc38305955b467d7516d6154705b59f4fc67d5b57c5b4ad9855ad6105ba762da2c238d5b19b615470b0a7e56d6b2beaea726a82153d19f27a9c8276c09712daa193958c2da9c85b45babe60a8e19650c28cd50d51721c6bc82dd7317331471ada9c8604c14f55b14709d5d451c0a3355472eeba98228e27eaf9830b756d3909f99618a214c10b73549dad6ae9da1432725c89c87e972728654655614e4147655395d42bac294313b2b6242a1947584b716d058aba1472c58514709f9432c5c55b4450a3ac203b96e58ab6575950b6962b280d291a7e2649c97e7e8af8b0a7e27eb2a5e628978fd38460cb08b0a9217556ca185d8c19662dc48a92122b09ca1615d4b28b0863ce34fd5d0c1a76ad85995b52424d430a304d92e5885b98e3065d4b951cfd1851632e65d53f14731e18ac1aba27eaf851d9f30628eba95f56d39354e7)
(br 145
(k 9 18 0x1572be55c6297e758d30c11ca294cb0b999651c51ce53f45d4ef15729251c55c2c5471652dcc539c708709d216238405898a254eb33cc158435c2fc7799e0eb1ceb09574842ae56ce73f4584d50d53a45e44fd751622ea1955d458af2a4867a7a7293206093b28eb086798355ceb09baae111655611de668529d20cd5849e9c25382dc6b8304659ca0d7294e94f458433d3d3bc5849e932ad95706a9615b4ba8b0a7a5953f5ac384b0872861cba9aa19a70ac2a38668d55b41d2b6abe1ca3345bab61751d26a86a99a032cd55d45faae5c4e55253304e8bb26c4589f9372760b29624d8bf22cfd0911313f4991720ad92a29c9b98e0a719e4445b961254cd17532c58451ccb314e10659c26984c8584c5384d705b9995cc60cd8b0a19956c5f845ae616e9b85f9852da9d9ce13615760cbf05f96e16e90ae6a484dd3b28e2aea4b5228e4ec7089f8cb335613541824a82e65acb09169f83365b5756a411690ac2a38ad96d22217eb58ddac29d9aa0b12bc4ecc28a38bfa92d49731471bb4ecbaac26a85f96133cc50cb183354e10ad86ed472b6ba8cd9832f62fd492d60b351c9fafe292b98a38b5a66b09aa13e0c53f4b10d48bf5b4b99492c26a99e669de1575fc55d772d62925cd1106286797e7e9111961fa1ae2fd571226084cc5fd492fcd51950bf5fcb58a4973444cd67c56c0ef6ed110bf5fd4909fb623f435c6aa660bb2fd575cc3f46ab0ac18bc9a905baae65455cb985ed572fcc29aa9b95b0b74c42fd3328e0c10c16558307d09b2e62665f99a6a4d517b595495d42645ecc11c5196594fd4f4e5574065a7e51c51d573056d0e904f982baa7a17e2e634c55ce53042fcb98c293b56c6a537354242a39960853053d574ed)
(br 155
(k 7 13 0xb119a888ad885aae57cb708116e6285b9fa588e910a254e710b294594ab9ce4e4608529ca3a57918f3549909d8bc97542d570caa16216b2a9258ca71572929981cebaab657c3053d30a5c4ed06298f39c0c73f4e72c431c4fcbb9d27086a4af8cd24c24d771774ecd513b1c21aa698859ae09b17e5cd951167e98a4e455ce117217556cc28cfa7e6a9ce1aa15f35577177182469d25b8c2856c9f98a738ad9aa1a94e45fcd55dc56d3b3b55d)
(k 9 16 0x19e44419f4fccd5ac19eb5872aae1aa9c85fa7e5b856cabb061432ac5b89f93eb586a8b5aae679162d6090aeeae85bab69c93d17750ced0c11d2276888d513b55c4ecb718b27e6145249d8b70cf55d792424584fc4855b22d6b0c10d52eaad93b27e4f4ed05b98a1d630e7194a3a46a8394444cd09fa721a74fd4935419a718b589daae7299e37aba2d60589ca888d503f46ab162e69caba6789c9d6d789eb0a0bc90a3342556b3ac216b598a33e33eae9aa9f9160d50978d51d63156d4e4272b6aeeab85ac65ae62da75a7e1729e9da16d4ed332fd5f1490e151c4bc4c8caa721492642c2caa8e4e4b731427e2c48b04c98a22c81177183183524bb8c1a72ad87b8888a333e3f583055966d9a7e5b82fe718b74fd8f5740b755cad9433142dce50c557418356cc0a725c43069c957574d53b455c978fd0a398a27251cc29ca5889509c98a4c86a91313f68c4fd7311127e1fa5bb165fc4ec9faee1ca31451cd56155d0c50b698a38d391132e49e86a86a972ad9daaf82dc7e98a0fd3154712a0bb1627082c2a48c2b52489aa0d52dcb913915b584c50b715b19e272584c52fe37af60d551d2109fa220b311e5899e08f2bc598ab136628bf0b307d1669f8ba98356c5f8d71311166296e16e56cb93f55d0292979021fab2a7e5242ba9fac232a9c96e2e656c598adac22265589b51ca1848a62628a18628b096628c48a8e6a8e926428662862ab65745742456d354ed61ce7))))
(br 40
(br 145
(k 9 16 0x951aa12a1fa6293a1fa5cc988aeab612a9e8428449aab68ae8ef1aab28618224bf2dc588e9584cd0cd26219ac493d099524224688995942bad49627282caa48e91652fcc293d394524c1865b3e34da92f2ab82fccb1aab584a85f99a8884c8854f55d0598cb4fcc36546553d35a758e92ca35428cef33561030c7092a2ba30cc5684315790e75941d63bc7092a19a62ac22b65b42fd61354fd24413614631cef35418aba8c18b13849d27a1712ca17e8885745fa92292b29aac184a8d517e26258aea3a43a53d39416539c4d8bf574c560c2c5751750779225b55d3542eaae9c21862953d1d27e82eaa3ada1d23457109dab6b2851cc1ab65cc2ca7ea6e1fa1fa9b844a8ebaaba4f4cd6644f427ab08a538452414a618cb1da9e9ca276394ba9aac0855c74a6e2ba9f9470618ab8b13063a57308b2fce55242fcd6858aca2144a87494a1ca6ba7a11a5cc32d3d13d08352458446a7e51cd70ae94908514abc852ada19e33433c8b16eb9a7e3065755715d2d657c52a7a4ecbf15d0d155d373ac59430c30d654f433c5d54714735429c6a8994fd6119f0d560c2ad7526e1562c25885f9aa9f8c727aae8c38888ba9aa306b98a3afeae861ab632a57561524ef0518b98a351c9baea2ea4dc55d6d2fc748c08ba90a9e9da608ba8304bf196182778e71a23b55d03bc955ad6106a8ed55d370668a54f474ab64cc5b433561033cc13bc738ed5741a73bd6135430c678d70d51d26986a9daada761de2ba9e84a8cd18a39c2ac738ae9825d4d50cb095304eb585470c114a1752e65fd5d1611472ac69b0e6a8b086598a758ba861c99354e705f8c3294584af975354e952521)
(br 155
(k 8 12 0x68b2a0eb5d418276a7a5c41fabcacaaf84ed430e74e56316310b30430eb287498672830d653540c13a4c357d4906aaca50c3a53d0618d31cebc84a8e50c33b43b4e70c2b423b4d55d53956c19357cd50d32be7084b86094e32669869af23450b1da0e15953b15b1a21a2758ed1754c4e755c1daba8276709329e9ca18a708d139cb707395b1825b99b3b41daad9aaab84c8cc9ca3522fecc9a124430c468ed30421630d95091354cd3a42ac638d505b9aa728e10ba921314638ba921354459ce7e8618b9072986608728c13b4654769a216e186316af985684c785bb126a4d54e55d)
(br 135
(k 9 15 0x3542946a91610a1da4a8cf34c4e8354ca9813b4c10b914a19e7685cced2dc738768244e91a25b8bb8b739c2dc18e5babac18b6abe16e1d2698ef5acd556c166688b90cd182678ae92625e1caaf8394d139cb70658d70cb3ad5f30c182c095b2be574ed0688ed55c61d5f2953d16116b1dac597f0e11dabc8768628e119a354ef574584768618cf5753d05d8d35ac27a6b99e0b7264e70478d55745856538465c5fd8527a26ced56d3b07599e18614e5b83052f12f16130cb72c4e51d22761caaf8ae9211fa7384e8e526230467a5e6284bca70af96517e728b99654bcc31d252858474aba2749787292f5d4528fd385490688e12742c2ca9313940eb2dd613345b4d50a718a2544f44698633430c7d584e51de30e5e4e3077ac25c4585753545b4ed3040e3654fd27a5e416e32ce50e531419530cc39ca38cc10ca98666ac21ca19aad8619fa18a384cb1852c2342ad9aaae92218a1da3449d0c51fa4884a982195524b887e93d13d32d5d3940e556d5d0c1aba488ba9826a84489514a0e35b4d5335991490ed1960955d4d55744f4c10950953147787797530e6a8c38c3ae671ac290838c38c951da608739a2199574c4830575146b68bab0a2eab98c38719825d56135438c618999aa3b4a54e547)
(br 115
(k 9 15 0x1caa48c2a8e4f456d3917509cab6a384e55b4fc4e53d34421451cfd0d14e43f45c92abc8cd94927a2ae2e462d6d113244bf13d1a22fcbb9855fc384488b69aa71aba1c64f44f5132b67681caaf96e3449f87292151c0d55b435575345391210c50b3354d1147244254fd12f28e56c9c89c89cac2689caca8394244ba9aa9c9da0b11720d7385473f4292262654993f4c5272bc89f848848a926a82558312a2c451b069f9fa27eb081aa1aac19221aa42a7e7480d53f5994fd751830adb065baae3323f53d24210a132332684913526a8d493a0c71ca5b9620d56a43426a96e5ca72aeae633217f35433e9f8c79aa1aaa3ac248868868b3e2be584ad84caf615d2ec6d15b2c2519aa15d3558d4e42925959930615f1b4adb3e0b31435dcadaf6248ad89fac22b65ed49286488a1851c912864f4c0ac2758ae89fac212235549286c69ca0b9149314524d526413f28c60ca39625d4d509f9aa5f89c9721322442dcbf3155d0ad96127411e2dcb11472e4e5058ab6122a498a619fa1473442baa3848ac26a8b083f4eb1a6a498a1a23554348587)
(k 8 15 0x13f0915ac2d6489212dc2dd570e91829e82fc589aa2543544a98227472a721572b65b867cab9aa3849e8ab93f33ca1ad62ba55c2fd6b42c8b10b3442721c25bab60e956d4930c1225b89d13d286559da1d23843a462cb70d51ee122729162ae244e10b11562dce35744f4d104fd732cc5cc6b8cfab627633e9f9aa458709a2b585b8e927211e26d3b30c2542453f2762ac9e9da12162c354b683946aae65845287582343329099f214c113a76ada9caae19e3acbc84893218a122728d496d3555d07289d30c6094aa482445c9ca12a66986344eb18219a19a608b933c1ca5c9da1d261cb58d11da52876b0a9e8132528b09aad183f49c93216e3548886a996ae8758e53445b4d48cd05299a9ead6c5835471ada768768a50a4aba3b4306ae8ed72cb71794bc08b3546799a3b56b5cd3f2fd5f)))))
(br 174
(k 9 16 0xd34441a6b59da2be679820eb33c698e72e43b4739d20b11d2659c21da584584b704c9ce1325ba721ce888e13444f49f8fd0b595733c6189fa226083f4b13856503f45b95733c699721212e4e910b1ee2466787d9233bc246779a60b930ce90cf38cc10af38495055cd33b455ccf0ed1990913ac60aae5b830490a8e55ccb04fcb707596e34d2124460ac208b30c182908909a628c1a4bf3b448434ced17e778898b933c4fc2458309d1952dac197e13213a5ba262c21a6b697315e909ce9c98a3921fa4449103b5571a4489821829c888a620c1654445311610b73f44c826cc330416ea4a22489392c43f4888589824e49502fd231f66083f460922292888e1262588caa72c18182b095751c5ccaf947444654d48b14e513099a727b84dc910b10b730cc13a4e515f19b4dc5853b0d09822fe9196d5245cc5cd772fe5b45b56b4fc9f90f1f61a231523244448b313f1663ed390fb17f38cc101465add14fc2dc9c972b996d09911248c60a925f84e4b90b9304394ecb2a1c67092ac189f828d730895b53917f16b1467d9733044e5373dc1661612bc91161305471612b655d490af1ca1a62c2578e556c608f74e51314927615e39451a7e0d090a5c815e5cab64fc914e4e91612fe2d610f123244ef1c6a38489a6ad83b4d35cc3045dcb09a6ab9330c10c356d370244af1d239d611361369b8ab8918c1584bf1c62b64dd854ec1613bd2312356cd085852330549484d5)
(k 9 21 0x4fc27a778629da6981c6ab9634f4a4a1e0e957c34d4930c3a43a4618ed4f49f8778e95843b5570529d23554948c525370b593d56c595430d55242fc2864fcd54bc9eac213d56caf9da7d814e898910b9b3e9f8b58488a732d0f58c18b3ecb99229fa5e4cc25e354fb4ec12273a86b08182244b158474ab608912221e60ac2c0860887ac2ab8a19630c115b48ce91130913042e69f899b0e978e958429d575240a74bc5893f18f061a2639c39c87962a38a3abe1d2b59330e94ec9106b4fb4fd81585850b5a5e09144ca51133444bd8318227e44dad0304fb50ca49ee1a21a29f888a925f8888811120a74c4ca96109935449067d3f2866ab0214930c3ecb58c35ec758a4a1e55cc12545242e69796e10f12258549304ab873a86073b2648cc31a25acab943444304314618c1244992c565394292618ed0e11d226439c4bce105889917e3a49165416ecab02b08ca9815c4e527455c5cc27ec1ab61f639d43594c28608b59220244c317e55c539cacf96233e4a8ca9d2b08654c11c20a555c19eb58295231f661ab6c0833c57cc329470aca9e8594c11653843ec4c9aaa49fa0c155c7487da8657c18ab68d5524147187244d56144a8a396d3143ac30e5b9ce0ab987264578d315428ec39226a89503ad2351cab982caac212a0719824a8d1584c28524cb19e52a7a1fa18214a48cd55245ac658d31a22926a8e356c26e73aaeb2a423520e724424473a42090a1e608d304ca42739aa3427486092a1ce25e7d9caca860c76ab61f62956b0a51dab181f65887298225462b2ab0b0230e2c2c096b28ec286655b2c21863ec25e27e5fabe76856c619a23a46b8cc8ed33d0f2940c133d0f0428af897996609da7d8d70609da6989091317e3eceb08f1da13a6899539cc50688529da4282fc8557c3dcf48da0aba1e768b09f657c3ecf7304d55b539))))))
(br 80
(br 186
(br 230
(k 9 16 0x2ba3268995b1213b53d23e6143ad7f17f13956c286ac95f2b6159484a314729254cfd0c19fa62cad85193a30a90aba31a19e909da1fa50ceb61ce70659864cc17a758e95ac66959111077921354748c69c2b58a495916e4f4989866983042b6a9a92699593b448456d4927e315832a65647158f5741faad9530c5444a385eab26186a95b1c24c44c4c5654314909da73ae60314e74fc4fd6b03f4d509d38462b36a3aba13d0d52dd832ee16e1de618d55ac2f423c659c231410e7e9aaa384e9daad835450d7363c38c63a8e0a715e7e98f38476ac618a18a186355852b69cab21aa3843855b2b227aa393909e9aa3b4c12fe6141822f4cb1a638c4e4e71da384acae6af9f61590b898e3144eb32ae861ce317a9083555d3355b1570e33f43f55b4c419638c678eb1ce98ae6a38908658e71867e8ca8c33342dcc1524334608eb1d20cd33c2dd5b1826aa7a0c354cae85eab20e73145eab63262b2c295b2d615956c34c891532b6565851e456cc13553914906095f0af982ad9aa9e9da8785e8ca866b12664d507eb32708ae9ce3b41aa304ef4cc334384a98629ce19919a9f9aaaeae62e62a41960a732ce11deca99a0e1654e90c30ef33c749823b46ec3c2dd8926643bc5998219ab187482a9593bd21355490668669fa2b665a8e304aba620cb1d2af8af9c23b457c7d9aa1aa1c2302384d53f4668c15746a4304604e15756b032ac09c27e860c2cd893327e9213546086a8c13b55b4f523)
(br 220
(k 9 14 0x15f354ad8b90bf1aaac8bd1c21c253856c752b22b6272af959354c30d4a9251cab95f4cc1869c8ac94313956cd527ab5854ccf1c217a6a8e91d69c8b68d5304304cd1c2b58628569aa3a45e8aa90839d392740c4cd0eb304c30bd0c71826a8e13ec355331141d2444444cf3343349d13d1492a43a8194a92b4e107599e186484e70ef3347098a0eb314fd0ab091ada1166299e30cc10a982aa42a493d13756430433537272ad89f9391234f487ad60b6982a99570c126e24690a92998ad8791fa7d9aaca815930ccd4dc1866a53727a7089992130ca98a48619de60a6e27256d6b35419e8786a93730d7306a89b98e32ce91373844f4eb57c3ac4cc3856b32c4dc4dce130c384334909862f4e91731c26785252109b99a709aa099860986b6aa6186565470c106a9821aa90986a49de9189e8524c12726a857cfd384fb06a9f621e33d870fb5ccaf9c61fa1f6638cf059ab256cd539c7d15f0c150c25e878af996182678c798aa382d6698cf55d3d0c499e0e1214d30b98d2628aba6e17733c55cd50d51574dc7d19b30662461842aee3556d305492b21a63049d0a49a62be2b6a49aa0ea1b55910a039ceb19e56c852e66144bc6d564c5484ed)
(br 240
(br 175
(k 8 15 0x1d66a53f28e17e342b98c4b529b9670e31af1895cc1cb4cd730c13ecb595b6647187d9331c6575a151c3a47e8575733ac718738d53ec76a7eb681d275a6e5b4ad93f56416b564608e918ad0ae64ddb518159cad8cc9af0c130238dc51596d56d16d6741aa2f4b69c62f63ec9b9ce1867485e9d6d4a720c16243541aa618d1abac499a18639c354608fd3a2ae831cbd87d354354c317a66b420674678c15ecb59231a16255d35419a304d51ce26e758fd30c3540fa6a9827db521727686a4575a11244e8fa8ed1e43b4a93853d)
(br 155
(k 7 13 0x56c1d2ad89e9c2524b70c5a7a1d2306312669aaa495b0ed15d3855748c30c56ce10e9026d9b334d548d590ababac784e55b1493ec10a7d8cb8c3485590c53b456c246c4869b1eab862a7216f484d50c798e32e6a9faae9ce0a33f4d53bc354e91da2ba7386a9860ef1869199a1a630ce119d56c186709d61da14634c3bcbf0ef23e618624ab3dcd530553)
(br 185
(k 8 16 0x5b59939c655a931430c739d234c6789e9a93843327e9a92426a86a9952ba2bacc9591894f4cd0cd1c26a59d0b6959484ed0ca8ca9333356d02dc7086a9ce9f9faae8188574d53353d15d2b251ca98a398a4e84fd5d21439c4299519510a9e8a19da5480c70cf5ed5d2d63ecd52145e8ae8acb1e58cc50e9275396840ea5e8d30b699e0ea699da16d6d4ca8428ae966d483e9fa6a8429c217a19e4fc28e77a466a99a44825e54ccf3b433d6b0e33ec43cc30b59de1f6718b18b6a1e314ed17e6a8314cb042996778cd0ef0ef3122cc7da926a865854cbf33ceb0c33a52316b1862dc30cfb1573b4d33043045e830c66dc51f42a59519538aae9c20e896ec18878fb51c4fc67860a1e1865fad606093e33dbb13a18243b3663ceb15b2c616330ca90e15743f4c539d31)
(k 9 15 0x15b1576253d1575245252f14954cc7858ca9b2a56c304ad9f60adbea225970eb2b6c198f34eae93351c51c65c3558303b59756d8918b3126fc335a954d4906a99a3a54927ec49a132a63d671673060d54cc4ccbf54c3543766586a9f656c9b0d5225470d50fd39c76a7eb681967da8e655310d515d59c355630e11d23b55b4f523063cbfb76a399717e59c0e75b4acb7665d5b0758e10bd9de6aaba1bb2426a95b4cc28cbf8a99de1c23155b0429821c24e99676a9219551d310a39960e932a618ed56c3846aace17e56c56ccb5ad3d167073a861c631cbda8eb18314e70c13b40c75b45b52351c2c660a921fa9f9aa27a4fce157465c65ce71973843ac708619ce9e8e356c1aa9cab27d8618e71da0e35b4a48a4982a98484cf4bc62438d5b37aa49a165cda9a933a47c3ac56ce71da38c48c719a1354304cf5b547062a8e2f451c5e98265531067aba30c7d8ed4f419ea39530e756d3943d9b0242678eb51c1833f4e74fc3556b574525530619c213a68c629ce33d5b12104857b3546286293a738cd5641ceae9592a65f8b598d34c2d6ad856d893426d46bda933a2da8f9311972b69ea8e3421c6adaa61daa4a1e0d48625473526aabab6967089136ad9530d531a224354ad0d526d490fb0e959c3f4214e956d3d48d87))))
(br 155
(k 7 14 0x2a6444c30bd3ac4e4314ac9f62f4246908fd654ae9ce3329199a3ac6086692a1d45886196e18e30ce713d2f4e9121182564304c53b4564888a91da1593348889893d2759519919aae8ae9fa70866c3d95b30c444ef524769632be55cc10c12b23084ccc1214724918518a9a6655cc15744f44f589352524fd03edd9352ac8a99829c891857cb3246d585784d92e3059b1892b2ad856c9195e304ed484d5)
(br 175
(k 7 11 0x199172c297f1991fab3848cfb0679d6b58ed099aba6a456cc31daa98c486dcc16a47d9335cc76b321ce3a46a8d49993b5851331f671a8eb686685b55d1213b54756456c34c739d20b36a4b68b99ee39c7d9aa16d6a430462ae67586a86ab521aa608bd38d390b90e908a1d5a9095162668272758e930c30475ad61c67d97a0976a425c6a585484674d499a4e4d081bc4d9c6609aa189724548794a9684e11213b53d)
(br 185
(k 8 15 0x524ac9631212a660c2469098376db71590ed2d6a9b761bb61c9989cb2ae983b431d47272ad9a90b59722d6b6aa65241825b498ad619a4c47d96b184182988b9264304ed62454d5d0615a14e559714574c28c1b525ac6a547090b521aa3153956451c7f53168599057553262d08575a11c2c183556d342525950618fb34633599564564304991593ec525a3182618b19f61844e8ab9fa2a69c8608d54859526618276b520bd4c4304305f10c14c5950a9b52524305312645b4ed625d515b15b654a49570639633ec2c661b2a4cd470685bb65553061ccd30cca8fb56455cb18950ab9aa6095913a7684c4ccb06614d08d0aa6aeb921da1daa487d9a12c6246aba8e24252460aa6087ada2c67d92151c33490a92292a98609daca8a3848595525871232b617eaba660629da61d2156451c9f890a7a152d0843d4766498866ab2b58d098327a524ac953575d1)
(k 9 18 0xed5b439ca98e106096eca854cc125e76a922b64bcc1a7a2ba9c86186a9633ec5b4ad9da376342674cf8f999f6555b1a158c334b693d60cc28614d509d38458ccd6655d1534cd470748d556c1da3a55b6243556307eb066653f06846aa66266d4adaa9854cc1ada65c9e8cc8ed06a8cd3bc708ed5755b0ccababf86386a96e3042b4cb3ed4717f15d56d5706798232c304c5087384748618cc9c2444cd0c105f982999aa196196768e91951d91f4d54854948c59c98860a9256c5259715b2d6392b3a7a2ce2a618632e54a924f5951532aedf8668e11823b44fc9e9aaae89ead615b54c2a5494cdd113d292ab976b38b3aa6292ad8b3a7e28e9893d6543847e9990eb3340b61eccd35435475982ae8ae8bfaae0cf5256714956da30ef077ab6a98ab97e9985f93f27ab5b7627a1faae81aa7eaba7396b0bf3a42daab9dab18b89a915b51c0b690a609da3a4618619aaa48ada6690831c7eac61963549c86246ed991c6b697f51d5d06595212e2e4628a393f2f451ce13f49093956c3b4314c118618231cd50a938549073a723846aab27d8354bf16d38c654618e91ce19a7086246298276a9230a3120e354da93420669aae8b320e323ea99853421aacc982b68908cd18219e76a92242615c537aae9a139216b6159915d6fc575950e33ec354ed56d470c31f61aa5c55d1213b4d0a7a28e34212151cd519ead8ad99554c3545ad5b5653943d9b0c519a30467810e9c9aa38c2a42f4cf39ca30e73ac3ed8d2661491f654ce10ae9661492dca39f6304d50e7314fd0e72b22cea49532fc16cd3033d4315d51c50d5339c5acd348415d6853d0b71daa495906a8518b356c354e9334224989fa13d2b66aa423054715b1536a4d08ad8cf5653943c1d2182ae8d09aa9e86243553d5746256d51c3549f95b564a981c27499a1826a856d972a43bcad8e94854948d87)))))))
(br 194
(k 9 16 0x77ad69d86aa5e30e18a7d84886518a3ec0d543cc30c53ec550da1864eae69c81c2c1847d474846084855b2449c9aa34e28e5657f2d630e9c98a03cb063ddd13553f3021aa3a4e10b59aa3a55916b0e90e95653954c99ae6ae87ea6224260460ae21aa3041877253d31a58cad9533f41a639c59cfb56c295471c648caf859b92ad95f3ecd51533067585e8d50ad9aaca9ce14a749fa2723a52115f6356d1870354c30c53ec910879371633ecd50e7314550fb1b43548786d18ac3a722d64bc13219f2c6d09aa7d87d89918ac38e94e485073a724e861d370c38b39f65acd54e58d56438431c60828e659fa708ed027cc13b434ce13a4851c91232be4cca3b3218233acc860d9969cfd059c998e9245990b3b32b6858ce92e56b0af12351d7f1990af266908c126e1fab683f5c92e4724e162416b57c1f69fb422bc910af1370af4fc915fd590ad97f6547043a5a10b72e5730c5b3232a6858743c5acd09331472e458c913ec32ad08b74dc1675cc42d372bc22c6ecb1937245a10851a115cfb0e7265590e70c195e5ac4ed5943c5acfb10f2e699ada9c9aaaebea16b15f0c318132a99aa67eada2d690834c5ad0f1ce2da7dab654d3902aad64bc3543c8629f61aa26e2f65cd951cd3ec9175539061ce74e46d13914e0cc97b684d53ec354ed21409ba42618fb3541aa9c90a3b58d073a723a49d565b9)
(br 202
(k 9 15 0x2463b467874996384778245493a5232223a4a72e61d261b320244e930d994dc292618b6874a923bd89484cd0e960430c42c5b4c333458ce13f41d22922a87799ac493d0b68aa14e2da6199a4f5990618abb3266ae21212e24dceb16d3a4719fa055524718718c71fa33d3d604c116d1d29c8294e10cd061852b126689963418629521304c0a924e40c30c748c529d22468899a6043a58d272ac833c698e330430c738639c27e83353f4449c869937182748b98679de222668e31da1fa624e102dce143c5dcad97339c5ccad9773429b8c13a5f55749507698213239c67865a46ac8e6ae20758ed3056d0cd565991712b2c087589898139cfd0679d60619222755939d390768abae66084dd572b426eab93f67451c5cd3f5fc39c39ccf1373ad390908bf39cb38cd3f55d3142b6de8918fb52458cab87d873ae230d5b0a3a462c67d8e75b4fd1572a6c6848d6d16d18627e28e5ed592c6a48524ef5b45653d30d2316d18687b321a62b23bd2304f5235642bd370b39632fe2fe77a46a4986057a9291a66c699a2921363aa608c6aee9b90f0c6afe55caca4639ac0848c60baa14a66848ca5634acae617f524b59574f435e64dcd5c5211731575b43aa3f56d56c21e5b5870b1b7a3424896d3ec754d0848b26b9ab2056d7330d594dd3913905bab64892109caae2922724f5a116b4fc91173484d30b989eb16b58245495fc5ac998adb429c9f6272272bb8b398b2e64b8725893320d318ee08af4e55b048a72d0a1e2b259c90b065dc2fd6d1f662c4ecc4ace2ae1c2669211573054918b2661223342fcc15257f6ec4fc66848a921333bcc1242b98c496b4f52303b4c10c159d891fa1bb48cbbafe4e4b89590b9a72d0a6e272272d08b99821822ce5fdaf4dc39c2e6519f60cd5cd8d17316b2ce314fb3f43f5374fc4fc5f8b39574dc4dd7f1a95b44fcb59332ae54d7319d31219e3b56b0af5fd3d48de1574d5)
(br 106
(br 174
(br 250
(k 8 14 0xbb9225fdd11233359d05ddc1246ceadaa482d6c697f2e6918ce8cead633abfa7e24215e9b8a49376349caee33a57c57adaac85b53b15f2fe6754716b4f45dd8d26eb88b387d9232beb58488fd5b424666ae6b9ad62d6af96d244384b68cd3f53f16755c2bc8f96d51c5b460a662ae2ae2fe488fd57c244e730e2da564fb0cd48d49067b3627eb589116d565396647343056d0b3abe4dc9199a2725c8485bd06930431659d5f15b48c48d3733457c2be9c8cd246588af9823a4e4adae28e28cc99a70b1204917713f54ca48c3a8e4884cc63abe48cc14443341225fa7e3043043a4914f56b16d069cb592ab996d60c0b7254e159c1de9190f3345ccb896b1821f53d3f42446088537a1875cc5dcc18cf59d594e5a1)
(k 9 13 0xb9949684ec82d648b42272c487186693d744684e16646858156c15b5acb98acafe488684e13f4122b999a342635814fc2fe71834ce35cc4e4a493d3ec7b9821a90fd684c48d4982a48a4989604c58bb860921624335831576055b07d9591fad09a9302674abae6ea8998cc9815242e65ac911493f49cb423026849cb1607bad69f8d4a924e4c10911a13f4609392ae9e8bb93f13d48d7f6d43a2ce8abab213d3f463cc16a43f4ceb021fa5cc3346089f93727a48b3ad080e92bda1182bd9834e433a9189f9235b43349f8c10c119a91a922ae246b39a14dd890cd98f664c089e8af93d26e7e88895328e4f4c10afa7a2b2b98c14e5a10d0a9251c242d7aae073af65cda11af5b5391735accf05cde91facc8518b9ad62ce60cfd684c082fecc9d12245b4bfab2c6a7e292cd96b31eb38dea7a60cac830e664ef3349eb424842fc60cb996b3bc9089face4f4c148db50e0b12382b69731576043346049e982182a389e8c14e43f43f4c14dda10b6b126042fda11ce1674f50f1a11591829c9495cccf06753728cb68ec8c166416b5cc911735b466b421225b4ce9817546243846696d684335993f45b47e9d909bbb2668b58fd2da0e32e6af99ad0b1a9f851c5ad3f6ec9b8ad183524183524ac97e4dd7f1993125ac1f6b5b429e8c48378cf2fca489e9a1385670b393d13f334ac953292d09375cd23715e1))
(k 8 12 0x2bd2326e669d25fd2330c4dc73abe77a46244cd61c768b393f2c67d861861a462ce998529da90a920fb525810b58fb1541deb589197761c76a421123ec5287da7e48c911490e91ee9b8afad666ab21875242e657d3f5ac29255d234cc48c9f97e748b99ee24657ca498614730d876648795f3a47b887a662be618ac89fabe2e614671ab67da721e537a7545531ac0859d0f2be2c64ccaf9c616725e3dc31e7d9c62ab020f75accd3044cc5ad4714748c48c2cd6b5cd8f28e2b6af8afb365cce30e361c2a6919863062fc38c524bf59cfb19f2c657ce73f56d18719a3f456c4e4fb03055b2aede9da1f61f6ad9fa2466d56b604246484488fd524c38b195f3ecb5b1a03ec9130cc38af9395ad8d17b0529a13ed731a13340913a4cd61c76b321cd3ed8156443c668b5b1a0e930c769874840529f671abe56cfd5c53d))
(k 8 17 0x61d493420fd0445f561c61d330af11161db93354963432cb5a4657c3a4c3334718ed0e94841dc4d8b999a2fc7198207495f524fd1492d61d26199ac6b321fa157664444918c2668a1a423b433448476b1a0e1634fd1993054962471424657cc10c13a43a4fd5b5810a19821d238cfd0b58c315f1859907e9111858d33454ca4921735710c32421232be5cc3a4c333599302ac833cc105fada74a722ae1813f4312c399a31260a9215f1492be7498633c718ed5c44e5594f40879572fc30d7313927e1865fabeb585fa662162d667b0e75853847986698759f625e2421f65f9fa2b65644fcad8b73ed3939c484304853b42e61824e4cf3ac698569311732627e8565732fe9c9ce38a7085cc618b109c9862dc4e4b17142fc9ba16758d319d0b6b7a6853913926456826285921714fd39c2b438a4eaae7082b2cc8d355c484c13b5e1574c5)))))
(br 70
(br 230
(br 174
(k 9 16 0x6c4c08b9b5260833cc155c52468a221825c8e1028e4e9967083849cb0a13961491344750eb0226565a15ddd507d873ae6acb0a9c8759821b54e57f0739a627460aae30a3aa4889fb02b08b09c262812134cab98244470aca4a85cd1118123c2c4a3afe3021225f99914e34d6b0c316b33ccb09115f3049b888888b0a292c09653124c4b12dc57c48d8117f2fc605730cc9812c53755c304224708c12c4950c51a62fc2fc605611612625896e17e0c3604b13f44ec918bf3042fc28e589ce18156cb989548c2925fabe88b061222ee618c10a4b02589d21a94e4749571491a637e5cce74451313326e39cf73943321a5bd0c192a70860c792263a49105acc18911829eb42139122385a1139564d4ae6222cc86089130e66549137222bf816e9f9824f43042e6a4aee18291aae27a182ab9fa1b14fd1109ea4630463d3f5fd816d431e5dd391a9272c48708685212e4675590b960cfd05c9fac0855de91811812e626ebbab27d59d2b24f4c193f2eece888b4e1734fd390d4aee60d612b6d09222e6189584ab8c4b7a348719222ee3dcb930260baa2fe5242b2ec97718b2fe2b2bbb52488abae22b29089f89e94927ec19712fe0bf2447baee122d4b6227e26ead93d6042767293f6244fcb59a9121362604525775fc4dd571af3021726a49b23ec4982b2889891860448b3e2e4bf4fc7b834d730b739c9c90f3a4908698fb21e4fd59091aa699848d61161484749594ec56c3063a56b0e1584aca1e2b62c29095948caf8c19132b27da8e177564d39b10b1ab20d35657716e122d8a721a6c48ac8f75fd37614d5)
(br 178
(k 7 13 0x3543ac6a9861a61f6778e31542a6778979f627a43c758fb5ac6d097b2660cc30a521ec3848c5898648a9217344458498b0e2e643d2f2d6a98b08b1226ad89b96b2fe276b085888896b60d5b6041ced88cf8688e16c4fb50c5ac35268b62ab9ca0e356cab86aafe1817553d25e2ae9b8624d552521)
(k 9 15 0x60aa61caab83555b0919daab963074aa621e56cad1836257355c55cc0ac612f55d713941d2c483b4a55cc312b99aa90a923f49c8de8344d50c50f448c1ee529a22aa420950eb315391d2c08918ad8c54e4910c30518bb224684913ec48c9916b0a55bcc097338430ce90e92c4fd0918a19d64c9391d21c27e93aac87549c9aa1aa0c124475b02728cf95914760cfd2422e6304ab9390d51f6909a60911d67d8b98cf95739462a720c33143ac67b0e34433cd548461cfd39c30cb58618d08a99572e660baa2753901e4d51d22753912f1d74ece56f419e9d9472727e8629bd1aa1aa60a428786a8c10628d54ec13239cc50d53bc748d151c35549485235841faa98999810cfb029f9211530e90a34bd3f0e51cea387d8e73f490b0e1531533953303a45bce130ed89ca1aa90a8e2a65ad810c7b0232aa3a72878c1832c628e951d2127e91ac21de18135561073963585471474bc61d3705cc910fb1b4c50c52f4748344e71810da67c58c68baab985cca317367cfb0d11f6879aa9c897813222c30cb739cc54e47493a10f26e5385c8bb3ec604c31c63a4384073abeadb0e30eb993726461c9c89cae64dc5dd3f173664b19f627621e77ad66a9faacb0a061baa1631fa61b02608c09c20708cf186ca9fa0fd655710b59630ed55cc113a2c65ac3059513a74867835cfb384654c33f581294091585732d66247543aaad9631952e648d6116143c2e676aae60b0232a5c4b59890b96041dac0830573302182b78b0aaecabaa9082b65982fd6f2b6518cb0972dc56c58cada465d8af8adb0258cc13ec51c5cd591811f661d5b2c657cc3077b0258461c5d8c13ecaf8bf5acfd3553d)))
(br 240
(br 178
(k 8 14 0x1613ec143354fb1862ab6e7dac259c48d312762d627eb0ab62b6cc824648a22262295b11611aa7da921ce2e634db150c3329195f55c15748c9face56c5ad6113f3ec44531286c09ca16727a61856d9917e66cb9ad63022c66053d070ae69f85ad7350c6cc5cca52b2a49f615b2b2cc8ad830cc166470a7a14a14aaca92c38c19670355613ed3f15b18258d3d16754ca18c3858c6194a7da92d89fa2761d69f85ed115241aa33d230fb0e548d7b1113acc10b3a7657c2dd3d55c30c7085249ea460e75fd3f35448c57d3d55c6044fd9d0cc9aa3054944491077a462b6518738bf08f9822e470ace9f860a9219e12333cc1a7e58827ed4ace5cca4ab2065304246609aa39c38cad1c22c53d3f55d06655f3ac699491c639c57ca487794948cd50d54bc3ac7d83acb7187564e72be17f39c5fcd515d3bd234ed21)
(br 202
(k 9 14 0xc54e55713a39442c988aba7a1b15ad3f57427a60943326908cf50ceb17f4fd61067a86bd850cbfab2b183f5610c54e55b062ac2c086bd3d3165fc4f53f2621475847eab6ae858474aba4856d016e75a42b0890ab260430cfd15b2a655c3553d1391fa9faba28e4fcae8d488998f0bb4bd614e42c2c98d55644e44e559684575313957339c14a608d50728314e55cd3906aa724c9210599731326a8709627eab21a218b4fcd515928e61839c9d3142427386194727e7284ccc127e1227e9aac3ac20d515b275391d5139274c15b41ca7e8c10adb369c873ac21662c266d3f35456c5ad3d16b4fd73574fb15b09913b1734c49e9fa4841326aa72ac8678609211fa1fa679aa12139c9d0c1aae4cc5cc3acde8cf61cb7a8e2d656581395610ad8d14e44e49d5b41a23b4628e156c0993f433a4c8f22bcd518a394cf04898a2b651ce53ac98aba878384a51832e62d69e9673543bc658cf51c748d11570e713aa398ab093d48414a7e8d539454c60814a3b55b1aa60a7a1aaac8e560454c315575b45b4c183f5a916b2ae9dace0d52dcb39595cc4ecb3ac203bd613553b0bf9aaa3a422fe5847e877a42254342489a212a2fe768eb3053d57523)
(k 9 15 0x1221729cb421d56643b56730ede95d5ecc18c1abe182c7baa10a755994e488ada0d0b6a9c815f3ac8513a9cadaac9611d51216644ec9f939574a496167418f305d51ce2742443b4c15758107d959091838d0f3b4c10c13ed810878fb5b4850c1a927eb6a52821e6d4157304ed0a5076aae60b6a17628c7b9a242ada9c8ac9fa091674b6ac23461f62c6769822d62b258cfb3f42a657c9182ebaa1f62be76bca60adac081833046a52148d891211d12464885849113d2e4b6982ce891860b3a6f58114919d0fb524fd19d5cc5cd390c11832153d684292ce9993026f41672e4fd12231e5cc4cc7eabe60b4218f0a360cb5ae616b245871733f43327eabe9f8c08c0b060ef60cb3957304aca46daaba6a8336f2a92564988b9b422d6d48cc89196b0c197b5ada116b376c389cb1eb38888e113f6a4685595cc3aca3afeda8608524e16d4305310879235ac44d310898b5ace48b0e2ceb9848afe199744d09490c14c43056137ac1843d132ce70beace83ecce9572beb39611832b2684305e552498858a7ec084489f9822c41d22ab527d407ea7e57d67794e1624e5)))
(br 178
(k 7 16 0xa998621eb582925ba5e26eab8a98b995b162305955249b9312dc4dc5ba86286524a50879a2abb6225e2f6a1ab22865cc4ed0f5ac2dc4fca19f661c2c2a998613b43d6b16130aacb0272839d4909e986186ac89eb02c38878c3654604664af8c32945b8618b113f2f45c87956450c655992a43545b9822860a539460a92d89f636213d61d815acfd026ec396e688a50d1564ca8b08ac9ce3f4c30ac8c539cfb0d35ad21)
(k 9 15 0x15e0684a3344554841432bcd09ca489aa1814dce90a1af61f65ed5b19319304898ad4b420a527472b3ab9a7219e2fcb98589863a41f652852a6e7084fc910fb224d53f4342658c52ce9f9331fa60439460a726a860d3930c5cc9c92134c274c3a7e4e4c99570a1922c39813947e861cc5484e709d13b35433c5acb58f22a8911826a89d4e4266609fa0adb025bc29d5717f5653b064cb9966618ab8a933c5ccc151ce543d611bd0aa087ac22c2b9957395b10a527430e174569ca54830c6a8568d51d255d89395990585d535430e43d61394c15241faa3939060a6651c2a699b0e89ade1fa70a8e729210a396b64c39d874e50f05ad3b43d811391811534e50f34c18f4fd872761fa61d473ec4fca398114730290abe1111aa9d8bd8e951c5ac5ecfb1c91226646a82954730d870e90913327289f937355953f41fa61c3f46ab2a222768b09f69d87ea6ec083456128e1aa5cd2f0b93f49ba4218630e7385e8459aa878b09731a60429cedba1e688618759a2075aee61b46186caa6e0739226285b9a2195684d53ed3956585026e56d9560410a689951733f5592940c31d2345730d159d392be1592be5c8af9c27eb0a0d21616547915f2d6604619fa18625c3ed3f0b9b6a6141fab0b2a9c8618ed0a53f5812443066255b2be30eb096b484d54f457c3b50f0b995f3b47dbaa2aeda89d8b5aa6c28224244608af5cced10f3442fcc785f8f73455f26618356c63d5f2b27d8429990af1b43ec2be389da6098a2be0eb304850da1a23b43b4fb21e52817367d3f57c66469aae6ab6a0d51d63a50f0c539c16e738cc9aa7d8758cca1e2f62b2c38ccab6739a2c282941ee608998c115ef69aa2a85293a2b21593bc9d315954e56d))))
(br 220
(br 50
(br 125
(k 9 20 0x16227ab09592dc16ea392f16d57cb289c8fd03caf2428429621232dc915643ac2de75ac2594b6a860b12dc2dc655594e55b31458416e9d939314bf1952b263416e4fc32654a86b0aea17556456d7318d57c31460d7530ab0a7216e08561462a72b6821521594d113d15a24650c5dd4717352456c56d6b2be51d3d32c51c32d3f4bc604a48baab20972ea3acc293d2dd6105baea614614c54bc5d4152baa9227aaf8c08af9475d5610c52eaac9967285b95915f286147584a490e31251cb595f2a4c78ad5d4c08afb0a59452a7a2ee5955932cfd384272ca810ab6a72628acb0a7684fc60559614b68af943594595210b595f2a41965847e95256d3f0a918f39d43075a863f55902ee67ce1584b695228c2da548d109e9527093aa3aea5e810a654ed5b4c2875aea594c10a4860825c7f13ea38a396e2929780eb56ccb2753d26e54aea29218751c3ad751614f42eab0a925b856c2a53d5d42be9e947584cb0caa92608b0ab2728ba94905fa92af9671674ec122628bd5642ea4e86ed752ca548a54f4594c13f457c18aacad62b2ba857ceb5b4565670629d6615610acb0aa386f44eb2a2b27282a4c506d2f628c9d182ba82949d26ec2ab69c98627a2c256d751950e12b20b7384795d45d4a4b3213f30a5ed61604b116d0a1aea3024dd651b426ebaa9227e4dca330457ca4b1a0da15f6349e8af86a58d2feaca922b2c28c082ad3f65561394910b597558418aacb0a29418d24434cb14fd5f16d30a31e5ad753046541220da58ada564870e516b16e518851229e98526e16227c25cb71822d651aeaada722ce4f463d7518d5245256d064ca552428d3f182b286089e9562955f02c8b284bb0a3c94a16e2fc8917a27e1495dc9fb1a13b314e68afa6ec296d245593f4d5)
(br 145
(k 9 16 0x75aca1deb68888d5159524ad89dad61aa312a4aae149444c48d55b5950d54f43bd65335991592922ae1aaac93d0889d614e7085f8c33a549654355656346142dc568e928eb0816e628c11aab083b55719a33c628c69aa585496544dca4856d6b3bd650c09655ac312c09da9ea420a993f3bcc69aa1c25b4584c50ef1ce32c618539c2ac8b09d21866ab0a1aa1c23556b4f429c6584ec664d8a7e679de5e46a85e9ce30d653f4054b2a55c55cb3b32c4a926045fd8502c430c5f92213a2b41864899a2a458a22b38489953a45ccbc86ecbf59d5313306aa665f8ed55d4963427a614ca89eb026656b026261595245111116041c24e8b1634274fd07e8c6b32604c28af244d530c30a8898d199354d1564e506555b32c13a779674fc2b69e9ae2f25f9523a4708d516d3345b4bc98219617e678729ce3a470a920e12b45489d2dc679963bc334bf4f4564394d34dc32c7086599ea39162ce5249b93d0cd0bf8bd4fc4b9962c29e870a6e758ab9a61622f49b8e127a6b865a8e2ce19e1d6655475849e8888e1524b59de5383a4b115b112668ad1992744442fccb0cb334519520b7146548e90e92b27286599aa385e8cc8a9334152af9472b67284e9fa9e816d146dd9dea48eb3041b1354748c13342a630549394665590c12742fca94dcc3057d610659c2354619de0e91deb08d52fd530b69961d617a30c70996b985e9dea38628658c3304304e906596e30c74859cc32fccd04dce52fcd50578b697e6a9de3320ef334a9385494cd75)
(br 155
(k 8 14 0x5e5211ca2c56730c768488c32dce50e533430ca50af2ee08959d9527e6ab1aa49850a18cd1d2579aa489cac68fd17f193655390344b98a544474b2acc8ca8a76046557912105b9a23945e8688c3b1a6a86194e9c84e58d0c51ca48a2214e7eb0aac85898d159604604c69aa13930d9509cab2c289c9da9e88888596e1d63f466b5e3bc30d771874fcc2a221ce3944cceb13314e30d4905f9d67e96ea982dceb55c4cc5b8739a212e22273986ad89993d03ad39182e2986af82a699995734c293d15f59cabb1e1d20eb3143ac7e9c22f4a70629ca274758cd30c6643943546d0bd3ac2b67393a9c873a4268ab2ba8ba8e70669c253853b0e19a304d10cd30d65)
(k 9 14 0x56c385310b2b1a9f86a9de17e678394ba859d1116ec6a9216e3a53d2d618a6353930c30c0cf55d752426541d2cab1aa4af215316e9f9592ae1c2a19a227a272ac8acb0a272b689cb1a768c093931a0c6a72ba89089fb1a9e96d1216156b18531a5d45953f5e44fc5958d2721214e57534418ab693b27e242a489fb0a4f4ed17715927ac289c9493ac2169faea3147289e9526785cd3f35430a9e986b585953b0b299a3053f30a2f4524c35e42426a8664baab27285b4d51ca9c8c29651595d45cd3f3acd11850eb5b5330e530a4f4b69da5fabe30a5d4484c689f8a3ab6baaf21790a94fd7531a4842b63556d0acab6346b6aea9c9a230a4f4b69da0cf524c998514756c9885ea7e1520bf3f4c517515b6549d0acaea2f26544458d5245847ea7a728ba9850ad18acaa72618c284fd2f2ae1952a4e50a950c15a5493aba8b69752b261412e6a84e90e55c75b2a9c875a42688ac8aca720913556d0eb484c69853b57309097a0913f4c509fa5e3f4a91111fa2b2c69ca0fd2a43f4c5131244315390e118a3f49d0caa920eb23c7e8b75644445bab638a4f4caac272986091584c283ac51ac2ba86542b267aeaa1a4213f65458456d7b2e6c285fd5b31a28632aadaf6baa720baa7e27ec2838d9f56d395b45d5653441aa728a1b1a4e49e84ea925b432a7298556ced61ce7))))
(br 125
(k 9 15 0xa758450ca38d32145642ca5ba860b70b751cc517616669ac230a5d425eb0a8e13e294b08c55645d56503d96509f2ca75aea9e996728295592c217330aac8c2a7a6584fccb5942c227a1f4a932c2e6b29722c24eaea7e8ba85d54327eb0850c9fb02b289ba9216e58467c63cc3b62b5ac29f816eb2b02a18ad95f1815853d195332a48655492beac84fd5f1332f6a184dcb756ca48b98ca962acaea7284ed5b16d0e565456d855ac3155913f1822cc5cd3d57c5642dd5b2bebaa7213f5d40bf2ac5983bd2316d5acb14fd610c12ca31d4303e8529776c5652ea5b549594ce99530a172524a313727eba8c71492ea3266657725c2ee12e9f871a86ba8bab9a18e5d55f2c45dcc985b9732da2fd990c3b9ac299524412ebb89bb0a62ab27e9aa0fd0ba972152152b089d2dce515f4e4d715931c2e64bc4845cc4ba862eaa3ac25b8ba95a026d475d561161524b2822c2c4970b10ba4daea13748cdeb2a2ea4dd85564fd1470b9b2605316e58885615590eb57c32a5795f15aada72628c08a495b5d425c57cac95b3947f09c9762924baf62b62eaac9462b663857d3924439a26e60d7518a5ecb9ab20b95dd4329227e18e59abe7e9aa73856d7525e05b98a72ab215f5d4a482e575242ac9960caace5e5493042b2c08ad871182ba9aa013e5cc8532c718a49aaba982b68304a3aea0a39836f4315815d4ce86a8608c55d56d02b48713abab2aad8294d518a5d5594e4ed)
(br 118
(k 8 14 0x56c66cc186a9b555ce56053d0a55e40a54459530a314614664ca8bdb0a2e4e5355591575b43942b2dab022b213ab9b2a1aa1996d45cc878b9abe6a90a2756d4e40cb1c6a3833c7392351d575b439caf85b5732be9c8b6982bb9c6b69aa15f3049b09b3144ea7287860a461aa3153756c55c51cb595a1832dc678272ca8692b4c719610f60c919953555b0ad57c32c1ce6395257cb94f42b43147289d152bb8b9856862b0617f2b4a948c39c629d615a27491aeeab887897b2a60c2ac2fcc99a948c64d0f5dcc104f863952304628d548c30462a1e18e152728c513a73ab617716748dbb0d31ce54adaa484d8d317e57c4e4aba6e384614679aa0e7314b956575)
(k 9 15 0x7b416755d3b292b28c3a8e728cd6c448418ab0b0ade8de9471854fc246deaae13f595b13f43a4b28c11370abaca10f585854ec55d593944dc888e92958119b0eb39c39d5b0b9b6ec983acc50cf32c708629ca918728738e13158507d2a4ca9ca37a654c105f99e39cc515a335491474bc182918334568ea7e8d31ce9f8728614b115a7386b8caaae0eb3947e9ce5b8e92229baea0d54ec679470ef19e9c833d395d418a678679ca27e6a97e2862da55cb2b3232a72b3e55cafb021812daaba72077aae50c9fae6ba84e55b26233d0f0ba9de1aa74a426981dec089e9ca1debaab61662fc9e89eb025d5592ae54c6c49e8a9b029882ea659d635430a65975384354335593bd3f48c0ef2466aada1ca14a4f52313915927e4f5232da6ab2a05e5b132ccc89e9d61ca6ba46b2833d390aca7e91aea06aa72ba93d57c7d5ac61434c5c88899a315591570e55657503ac72b2aba888af2222c2aa627a185444a18639953f5592a6708a18708eb3f5650fd0758fd61ccd1990cd06099e384ef5d47490a16e3a427aba8668ba93ab09c2ca8748fd0c3a7a709fa485592f26040cf196ac9fac294a2a628e54cb59573ac1d6679475d47098a1fa304334c599eb2a4630a5d42c2a995727228eba98a2d6528ba8b73344bcac93b09db2aab8b796151c4bc61d610ad5d5531475ace50cd10a17b564ab8608ad54ce5157294e31530ca9faac87eb0a6041caa3ac2065ac2a382dd3754d753850f29c5dcab95b1750d52fd531751aac28628d507185b5533547597eba98557c27238ca9ada15f2761822dc2dd8554cd55841c62a69c95f2c26a9475d4a4a1e0d53020eb15f3843346a9dea9aeab08748d50588334bf2dc2fcd5394778e95d54905d4cd3ac2dc669d22a62a6668fd3556d48d33))))
(br 175
(k 9 16 0x1872421aa1aab8b321995659d09c9cab083842d6cc8cc8d561d593f4564cca42c284bc27e729aa7d8acad63b499b02055ce5604604729823357905853f604fb5945e458461c34ccf1f69eb261ceb993372c3ea5e4c54e46bd3727a0739534e4c527a7681c27da7a27a9b873a8ec99d6075ab29baee1797441a6dbab25c42dd651d135418a35539604604ed02e4e751c76854a724cdad1391f60c54e4ed1814cc3b53727accab61322b67696b06293216b5ccbf0bf3b49b9d61722b46583b4cb3ac34cd53ec61c7d9592f21f6b09fa9f856c932660bf264cf09e99eb582dcfb18f2667196b354888d48d4a7a604ed3042641aaa39f64cc1fa14726e7e9d66284c8fb3544e8ed565855d42ac9d83dc7d8e324c24cab2226a84ec6058b35462d531372763ed652dc1fa9b93b28ec28859472760b11571c66a81f6498e3354b76bcc12cc16eb98bca9216e63cbaa7a67833aa48a4aae5b9750b75fc354baa721c25249cab208597ea48e72724ed115dc1aa9c89baea173444911730750b9b326ab3a38abc871579332c29fa1a63465f8cea7a6156b4fd5d)
(br 155
(k 9 14 0xa7564fd2ca5741435dcb72a6ba8e915b15d16e15d2dd492b60b73ec9c877abaacaee2e2242b28bfb0215b55d5d0fd6153b1751652b22e25bb0e2725d5595d5b1175674c0a7e18163c2c4b730434d5b0bf5dd5d54cd51591560e52dd650d8aca5c438430255d653957917919f29d7505faea99aa62b29da222ea3f4292ba9d21fa2ea74aba22227c2aec99852b6574d7069aae5b9ca2e62eaa98e90564c554d3929256c2dd572ca75a161621ca698e118e2ae1bd55cb7031cabab259575264116caa726285dcfd09c98a316abb1e3a45c44fd8f18f5dcd504588f132628e104ed852cc9f9aaac8395310aba62628d3ab631663cd518b2b6b28354acaea1aa7e97f6143144e4488fd3544caee5baba0b93f42de57458d851595e450cb195b5d4fd31456cb1a720b757415b5d4caab22bac29fa2b69c9aa7d9ce0a9a72484acb2a5c455c4fc759ce1aa39d5b05c9ce2dd590d5075ab26283149b34c34cc154d75159614ed)
(br 135
(k 9 18 0xb28989525385696b1f44c4c09121795249e9822ea1494bc9e8fa4c85689e8bc95a4c89513d2a4690a70ad4c434856932589ca2e45945e4ba9471615aca7029c5d2b4b0aba14729ce33345749893b31433455ce51590a71c697b0e5aca517516105396eba9ca3342eaa989eaae5acc117912a37a12abab2a9c9d62c20e361c5ac5d4fb0b319556c67b0eb081d16ed7530ab08b099e30632e664ceaea33ac398556d5d51c5ac30659aca1deb89590fb1c531e31ec2abab0a7630a30ab982d6c08c556cacaea0ac94761dbd1853f41f6a398f5d56116b2fe5dcbaaba9c81162645bc51d756f55d33cc98a38166c1a8e33a6059b0b328e594b75755b0a3861d472cc5bab622456ca51827da7a6a8314354fd32a2c23543146a8cb39414eb095b335750b719632a2eabc9fa664c2ab2a3825c354638cb16ead85399ea38a3a66ae8ae87e8b2ac2ad85acd515d585854ece10950b70c53f4b10b7394314ad0e50ad9aa3945d87299ec384e4585bd5e498965314990e10cf0b32dce51612265ccc58a393b5dc5d4332ba99d51cc0861d9d332605c556c51c4e55b1614ed853543556509313b2dc56c16ead916a393113262aba7382e6678c19820c15d59555c336608c19aaad8a981721726ab0233262aeaada722ea1475d4c55e407494a3959560433cad8ca982baa920c12b69eae21952ea6aab2614ed)
(br 125
(k 9 15 0x1fa16e628a495909f1566545bac22b2c289f863d5d3045acb0a726c4a31592ee182388ad8b59435dc9f16163c5ac245772b6438bb95b2dd9f1772b65253305856b2c6564ab048ac24f89e96e306ad8c19772e25d4aca927e9aa1775d4b19593b40d22cc48a8e1fa2c55914727650cb702dce55842dcfd35c3f4e115b2e44e4ed1592fc28c5dcad9fa146c18ae8aeac22c257585244d539c2bc4f45749f5ac585651435dc5652f0b764c56d392864fd6b0b596e558c9b1e195524ae87ba7ebb85d5610fd5652f3543f44e4729aa0c3ab26ab0a1aa2e4354b70e131463aeaa38a38a39595d431c604ac9aab592f0e55dced01ec989ca5b8c295b1395649f863d752b2a198a15928e629722fc286768ba9592b616ea398a638728ad8b33f46553907185996eacb0a31e9f8c7b266a9ceb984e4bc9710629ce0c728e4f89c9ce76aea0fd4f49c9aa1cec2ab61fa1aa9e8a38909da38451cd55d43f58558c18a30e6a8ad93f1bd31470b2a7e8628c29aacc98104fcc517727e6a8e13f57506aa7e1722e662ab62e6c2a72ac83f4c51c20fd31470aea13d0c1524ad9fa37663d7f2726a86a86ab52b5aba15d354385750729aaa18e75959b)
(k 9 17 0xe910b10b55ce50e533c5dc5b93d2b63329c9850b596e3353f3546286a93f38442c33e888ae8e52dc5750b2442fc7781c23555d4fc608ada7a33cc993167d6b10b06b91f42cb715b2d66a8778a996b394cf55c54c858b74848b0abb06306565750baab65656b072a924e57709130267cba92154cc29da1c21391fa4c87e855c692a64c822cfd4fc265395d4c505d5534e43f5490c99162dd4711113217e5baae728728e90d4a9263cad9850e34fcd5034cb13947087188b1994e4d544430a9c93f31438427e614989ae2fce50e15941669f88b199302ad89fb0a6a89893f314b75740cf2b654aea32a272ba9aa1754f4354568b717ea49792e272856d753025c4ac98a2b2c29da0a3a22729390b718a548ad1d22b6584ac9853f42e21bd48422d3137a56d9530a37a6159d3f559121584c52ca18551c37aca851b0a245592ca06f3f41627ea8eba85786292e2cd21354352ba875b2a614488d8aca729321d20b7394629651471594fcad9aa488708e90bb1732b65189f985244d5048a72628394b289f9aa4896ecf851d85484306584244adba230aac8d7b526a8b90b728e5649898a7eaba30a146146adaea244758ba985484ed61ce7))))))))))))))))
(vacT 134)))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hl hr h0 e129 e131 e154 e122 e142 e134 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122, e142, e134]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
