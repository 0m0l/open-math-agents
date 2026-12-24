import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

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
theorem cubeAll :
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, false), (172, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, false), (111, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, false), (187, true)] (rootT 1) :=
  ⟨(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(vacF 179)
(brp 95
(vacF 95)
(brp 158
(vacF 158)
(brp 144
(vacF 144)
(brp 116
(vacF 116)
(brp 172
(up (br 74
(br 146
(br 167
(k 8 15 0x2ad7b0ed66417b32eddad2be8664c10beaea575770aea1e1b2a08aeafac28608e50d582c5ab3553b57432460a3ab480d594a718578a5162d09a9754d53041561a170c6a5bf354af39569030ae19ad3528e9822fa588244b49ca0a12745ecc10b4baa28491354af5754d62c574534ae97557c18b306a6aba5d57d17f199057b9ac59aa31e65c3cce9b461e6dd879b162ca9dafa15616a3057d4742f6060b9aaeb166a825cbb95ebea9ab498a05f4cf5d4bbaae03057d332bbaea9985fc579a133ca6aba2ae365510e18394d56ad8b0344af1723c26fdc368d7d0cc86a9363958b0e1afa3560be33dbf0ab1e63559762caf2feaead2a181a15ed4d2eeae8ab8de977574baafa544a08324b51b23423654d02344299e5082854d314284d50d52e4e55a50d)
(k 9 18 0x53467a8a18a5f4a68ba8af3425e54550c31c4684e8d118213e4346a86f89167c68470cd1b9e67cd598e1ab3146a8bc98219167ce55ecaf534182c59790af6153b0d499d3044343146aad65ecd58df30437ce562c6ac72afe578be8d099705f4c4bb6cb857486b2e43b562eedb95ea194105fdb75f46ad5d4ed6905f5775d42fa574af5a41aaae8b48be8d5574af535330122c598e26c4e9aa344ad8648c15a4434b90688304a51ca2f613a639aac5a9a0cf1aa72a1a57aa2af833ca19820be9a150ccf2be342a6aba0cf95f3058b2feb48ce97921a66464c6754d62d5118b2e65e410e6f95f0c117533cb4b2e32e5e42ea8e97d62c8f1931a12eeba9992d25f57f50c62c182ba9515cd352e465417294aee17218a3649f2cc528628de8d31be2342dc589de6a8e553409f244c51921b2528be90d2e4cf51402e59f1b269af2a28c117d0bcafad2999394352be8394cbafa4daba0b29a11a63955d29ac598517f0c59de5fd6530abead29daae0305752d2a1afa031c9d615513b45045cc5d4a8b1e2faaf83555d13abfa860674915743226557f544d505a5771515fcd53954d2bc56cab85a99e17732e2ee5aca18e6644af17719e5c9aa15b4a459899172294c95150f1990b999133c33cadaa29a8c98c18f35dc3265dc434cb88d16a67ae619767c3cd9d197434c2ad2b58c28b3042b2e23ccf55c1623159f2fa13a33e6a8c51b2c1869997065d734356b2fa67ab6a282cc365832be33d6b50405991ecfaf62fa5a45e465d7d33d570b4b32bf8ae8bead25fd5f4ed27))
(br 96
(br 142
(k 9 14 0x5ad4d17750c0c8b8ed5a9a9985dcb0b222865855f1432c2bea9e1be116678bd9291722854f266c5b7262ccf1e64a437c5dd4f50c99afa17f5355f55c5dc4f86aa9e2ca3543165c8d537d910614c8a6662d771be1852e56b57d3f0e1b1a57cb98535571575cc50d5f5acbe863ccbaae27e27e67db962c55d7d2bea78c799f177316a7853cd53064a53f14731e49d730bb93153d7d08f22d852fa65cb094317d6755f4cd7513f13f1432d5a305a9914fd6b031eba97b6e4beaaea7813257c57c872cc538b966453d8d4ccf116519b32651d752f65cc4fc8713f2e64c583062d5737c17f312c692255cbda9e678ba8c597355c1915ccaf51d4d00af3457f0bd9a267a9a53cd52eaafaa2062d5f534316644c2abe3cca6a7eb583554d0d54fc3545c8c751cdf0a3894a7e57dc519d13f62caf88f32e6a8479975d415ea398b6153315729a08f5f4634798cf29a6a98a15155cba8cf0df3ccaf8754d55358b05c8f133c13e2bcb93cd3153d690b9969091284d50a6abe2fe5ec5cd7755d2914714712929aabafe14d5fcc88cdb0aaf87889d32216a244e34fc60c798a38bea92534c714d0bfaee65d574a4c57945fc714da8bdb0a6454d17d2e619e57d7715f19ec29a11bb0bf9a946446b6aa6867a6aab860d7d32257cb48c69893525a48c9915354f14f0d530ab485acab96aaf99b1b56453f62c3229f82fac58be90eab81aa48b225f54f33c5cd4d1753222ea9fabea18a78c74c55d)
(k 8 14 0x68c3544692963419e2f2578b31791f4d511a4445dcaba52be893843a626e87881229f95e94867498a4e4ecdd0c195f2bc27e4ecaf4a4d557408f5ec5d9aa38c132235290baa2231cb08468afaf627d2931457cbf8bb8bfabebd8b58429a33129f89f8bda1eba83154f1be32268ad21a237d7b322af93f0c751d51464d52bc3145a432253d3f2d228ea895e6aa7615d2eaa78c725298a9a19e1be57418d55ca553d3b0b58bda668795d05ecc497f5759121ea795e2662f653c8c8b58df6447d2e4574574f3276938ae855d770ab99e93ae618d55caea326285c99d0ab96316e46b1a24e5dc94aba5a89d92737535))
(br 106
(br 162
(k 9 15 0x1771b256c9f823d5727e15ea3a9a28e5cc55d7b3228e88e94d32263c67cc797351c4fccba1e14d6542eccf033d9330abe94d3955722c2e4b28c7102244778d96346e99e0ef6f4bd95727ea681debbb264fcf3067ae60b73bd3f0234cf1c2b9a4e19e384bca1e4584fc57a325cc1c2588af1722ed0f2656b13f28e0b4aee9f94767449c9f8cb93f0e15dd9d02659743cbbb16b58ce98b2f21c26453f28ea682cd730598bb33c12e5b9de43c3853f62c2eecd8cbae66459d01bc459222cc5d99e1c272af2ab85ad3f09d1ca4fd5750d5d0c795e33e32e023d7d67d855ec64d732bd471733bc31e6f4a196129ab98a6ad616171ccbaee18e70a1e0598bb17d770bca9a3cc14264dc72f230a674bc8bebb867d7960dbd04e9692cce14fd3314d2c25d465d7315d2b63225ecb9a9abc8cb8cbae6ce82dc4d826d4d3945cbbe0976146e8cf65c1a65c8c716247aae2f238462cc7ad21690c99723657977ce3b229f82e4274e165c2dd5743cdf)
(k 9 18 0x14328e0f28e9271a62d2374b10c88c8a7ea692713f2d29d96e26a4346289f9365d85f487aee1563445d8b717c22c1e4b490626c316644b71762fa7e0c511e368a78a69115e4a1a3a0d63e8508a698a8692e06f284a188881f5a14d453cb59a629e458d60f32866455f0bb96b11d3f135222a790623a7199e5782ccbba92534af8c91ba1732ae5dd350a14a59d14f14d4ec4fce68578e128464a5227e385110b3064abec499126a8eb1614d27e578af94d47470a864eaba0af16eae855d932b616e2bd4d4d450c27ec58c69b50cf7554364463444b3a15d57c14d326bd98d6d433c53cbf95d4fca3b86c886795b5f5794744fc5797f13f2e45fcaf8af31c15ea693b2dd0d0c599d5742bd1909fabe18d4642ba345b5142c8a9a8e86453b4d49d0508dd57476819ebfa1e29aab94f4d415ea6a3231a2be769332cc4794f286575a915727e5fca795f5e45d4b597f2d25cd9d0b995f674a1b321b919eab93f14d57caeb168e85fd5728e13f29a508dd57c1762e54f0c69752fe62cd49b52e4638b737d69434855442be19e2cd7d57430a4fd5d5440e14fc9daba15d2cc0bba66d295d1946456911a57a9a94812eb48cf50c59850d4f2f2bea322ba4ec2ae51d9317915d6453f2d2a8853c9b057c8b384b316e12216657ca7af6142245692bd4d434e509d93f57416b1668795e1da93856c5ecba99e5dd8d2baa7a6a09719e2ea324508a38ce0ba932778cf1e4a531c4fc50ca398e5a44b8bc853c9f922a199e578bb1572f62f657cc1ad60bdafeab93f3b40da9f9572f618ea3aba16957c9fa6659a3a7882ed5d0bb16666c4d9731729a81912beae8c89365a4b31762f25caa215d0afaa26f98e008a3cb2208ab4aba709662ed4d434d9))
(br 136
(k 8 14 0x27e31c3c8ca89498a86827e53cab594674be98a8e84d82ccbb98e314ed0be8b498a98a1a0c713f28e869ba2e42eec59a28eaea5a86449d09f96a68808913226225cb713a4d8b32d4c73b42ec2ec37cc7694588598bb1a23849d0e10cf091116264ab065cbfa1e5dc7931d312d4dd57431c02f97f14e558812444e9762ae51c938af8df274c737551058c8d694ba8166a8b3a4c41412cc62a4e1472fe58cc74c565063a62a69ba032a5da7ec8aba5d427ecaaba5997518a29e558b517f28e53c8b5a40b318acaad22ecbaa9a1762e4baaa2869b2065541434bb0488a69162ba5a99e1575f49f90d169534c538429eb295d0cf18a2dd7d2c2435270214ab5742fa55a9a2d22d450c3389f9be50a1a2fa2ea5a54d0655695350d31425233c44aba0895a4b097d534d12bce5)
(br 121
(k 8 17 0x49d9330a56c1192c4948c589f8af4a49d5746c8ae82b65dd9d2f2be95d17b2ee5f437d732d2a6a8e2d22d64fb26614b488f63cbb8cf49c14d6546794e11616abe9deab93f51455c29a5755746419e294a6aaeb9a6a62808b314d92ac4d49d0b31271572d26f93f3140f222ca52ee2d65045a8971169399ea29ba16a27e6742be638948990b4abec496a5f45f49f93aae8b98678b955cb48b595749c6153f514c51291021743145d4b516eae9a205d1326789d27e15e126156a7849a82264d3057a9e0d22654133cb90a193f5d4d13c51d04fcb955c16b665930c918a9f9e217229e6289482eabfa7e8e96a5356906791d2d40af8f2264b331ce11ba16916a4d9922621694fd1d0dd058b2a48a9a62aba15b322bd97731e2f65ccdf06f98f6545c8cf0679792eec894eab8698c52d22d660d410e16453f5150d)
(br 111
(k 9 14 0x915746c85742ba5a9512acb0a7616a2ca2d42a2bfa8e63a626e8be8dd0a796938446a7e5f4af57419e3755f2d2c4a7e5d58b574b0a82534e51852a2394ae853d5d172989da0ba86ea626750f2aecc9614d433a2dc4c57d13f16ec585a4c9b3262c5b8678dd262beaea5a862ca68be98a4e862d3f2d233c57cc70cf2bebe96aae8374b2b161a23749113aa8a3a0d98af5cd9d0dd2ea2f62b6be9690a738eb9a9a6287284d8bea76474438a56140c22347298aa682fa628b523c20d970630d618a3248b0b51eca733c0a5136ca84d9ca62829c8b33c639baab84d82c45099e2e4e514a18e6ea1e30633c09114a53956141322c597914d2845c9a67285a8c937460cba9492c614d244e10b5b0a60c3858b31eb498a9fa8a0a68c95757d0b916a1ca3645ab12192ba86ace51b2a6ad20ce85a8e5625695041566385798aa6abe0c518ea68628d90af2d472ad209b31c578b75445d42e66284d98ea6a8aa38635890c91723942e4cf5ac2e42c65a8b933c6485c9b2c88ba8ae9752d46cabe0c51722dd6b2fe2be63cbfb3a5d414a728b718a1025a8c91b2c48678c59893065fcc51b2a6ad29f819e5aa3a384394a50ba8852fa6441ed9333c2eaa8ad21952eab49914fcb955d0d)
(k 8 12 0x688bb17f28e638c890d18a1572d65dccf31c57a8a19e5dc5dc98aea15d3844d8f21c25d4645454fc5796a0468b92ecafaaebfaee1776453131c2bcd117528a15e5a99e8e85d8af98e09f96ada8afaea514cf434f105588d28a29a514a537457d4d262bf93f13f26c4fd6b17653c5aa1a6c8574ba94533c5c8528b30a517667aae1362bd470abaca434a2aee15e4a42a2c895f43406b2bccf18a2e5454fc2cc5d89fa8a4a54d3945dc5145a85a53f4a443d3b3247282944a53f3942d51d34413a55929086ad25754709f14521a5fc435295a53f31409b4fd0d1733142445c8a38af2fe49c9f98a13f594d13956106984d8b94fc52a8a14a728b50e5172698c52cc394aeb0a21a9f9694ec2d2628b517d344434b9059897314689361a24fc5c9694752955c1622bcd30e523a6882ee528f22742ee7795e0af57472afe13e15ea28948ab0af435694fcc5534b7)))))))
(br 60
(br 110
(k 9 16 0x16617f136598a53243946c9453145a85d4a8a1a2ae4fcbba8a1667199e2be10a2ea528b55fc15f2fe5dd9915d5d4a89666798e2fa0c529c29c4d96a86853ac215126c26cb50a88b526d3131cdf013f5d4b4a3a5a9514341025982ea265952d66796aa2828a539922d44649a9453149d3cc434394429662c40d92cc132ca97d2ea5a48714a9896a868e333c15d384528b527416a3957d2a22aeb9810aa894a2d569434bb04e89b214264998d113a5984c4a69b22ae1beb689d544a502faa1b025d51d02fa655992ea26d5d43c5d5474c4b531d1109386f8cf14357c29e4989b5f51d0d296d4fca3ad25a85994d0cf0bdb229da6aae84989b06b27414a418ae93614f2fa214a5434bb08b2662646881bd5d26a4e966a884e8830ee2ba264438286ca9572d4a694a5985d4b096b5dc2cd9731c50cab96b0ee1915749996b274614d29690c5abac89769f85994914d17350c116cbaaeae8598bb16ab599ea29aa24e47409f57c9313221c24c878872be5998e09da6a9382be4fd6b13f4ccb31768e9aa0b524453c9f8b547427e4c56b13f2beae96621e57cc738cc1)
(br 134
(br 175
(k 9 14 0x1573641aa37d9b346ae8364579aa1da68c6f98ea88544d52c20b3575254ec575410ba99955c2946ac67d750ed29ebe8598ba98e929722ba6adc524a5a85abaa3466457b33e57a72bb8c099f2f6664354baaa233e2946dc72872b8614a25cb9b320c52bcb986a92ebd8235990b33959f6542d6ccada0caaf667caf0bd99f7345a972baa72ad86a86f8d1544729ab0648c553ccaaea55c6145aa821c25d42ea6542fa6a995395252e40d52fa295252d4af50c2d41a6468a505aaea32263cd33552706d4cb9a35f511023c8d5f4ca8a53141366f8c89e61756ad431a318f1ad7f354af09291a5d4728a50bfafa0f61a32d48f1be468a531429e644c1b2a2fe2fe60caf1b532a5fce50df2fed5ada1771956ada95d465cb685a8e56a46adad1d51e37c5b55f4d52e5395a419150cd48b69392847196a2221722d4509be6c833c4d96a2ae19e8884293b3547996632a584ba85aa8637caf11c1ca2d650c5293b10a6a8d32cc648798769aa5c8be04d9be1993525989f5ad830d92d238e37ca196acd8ee9f86a8d1169314264274352ae8a893a5a4d949430aae96931407b284574ba9326c9aa598284689aa2ba394c098a099574b4845899354574b49ca598b13841666785989b31c274c52943845a426c910488c72845ccbf9669c9aa15d08f67c5756922c0ca8f648aba17f5a4cfa726f868c37c47b3eaea4a628575250c72144e4b498a0f66542f8bf885116346bea7212221551354d12bd4d)
(br 159
(k 9 16 0xa51a23243245c85fc8b3142e4d13cc2f2c19632d65dc16e2e4d928ab291a2945349b2dc678444b316e688df172728b597722216d345392d416b1726caa24e462cc1aba6abbe0b0b0ab1850c9c8f32d577019e4c8f31aa598598b13444e46a9512e5b55adc709c9aa18133eb58528d91aa2d57906a9321aa708729622bc79aba59867ca8ad61ca3555d2842d43647293937cb90af1392d4534e50d91cab29a2bf8a293901ca46aca2d4d11925b82d4d11ca8887289c96a09b2e55737ca764414f2bcc51923443146496a0b52d6345750948a53142acd14e415e628d91a2a696e0d33842dcd91a28881b2344b71425a8344e12ea2d42845c9b24285c9ca2ea11a295390b718b2bc52a9a629be0688b56442ee6ecb5b2229ab6b062ba534cab16ef85ac645bf60c56d9b2ee3b8614a68b75acae84487d15d30a50b46bf863cbbb5a2ea62cdab2a2a25dc5a97566418a458e30b9544508b56154f355690574b52d2584df05ab2630616ac2ad67982d4d11ca88832a728ca9a2c182d2528b933d854e541)
(br 163
(k 8 12 0x888d55d4535570429be2e42fe4c8ed0b92ea14a4d9be638ba9a22f215e6f85fc31c1acaf166dfa9ac882bc63a9abe9aaa885dc1ca70862afe5dcbd99f354af5357d0c99660cf8af5ec6c9662dc588af5fcd55359106fb26a0aba062ac2c7814a57992314f35140df31ce118a3940df1e65a992ba8384c71a28885fc2bca729e0e129c578a537cc50e515e68a9a0bf8af2ea6f85d4b953d5119f17f2bc19f2bc911ca6885b83157f2e6579be0af15662a9ea68b535569)
(br 147
(k 8 13 0x1a233cb586898526424a9d833d632ee27630aca85a99eab8ab9850c54c54f4e57d12532a2dc5fc67aa201664cb3e4f8af495452620c727c578d11aa3144f8af60c1666a8599a231499156bf85a95d0314a1354654394b31a2314995accf4e57306c86cb0a928a88b54d4988ab8cf8abb0a5dd2551411e26c5c9da1252ccd10bf91e6982ba2644bb0a33ead91e0a51665dcadaf6579aa0af07b15e264b565455d5d05a91e354528c2932b599e9cb22047b3e63d451aa0d32340a553cab3142bcca85d54f21c1b965d4f2ac14aca8c78b9734a786d18a3265797533cd54e569)
(k 9 18 0x5d437a6793118565ca683ccc28b533c5d54d262c1b3e0a561415e295b55357b0d48c5b46a68445312d41e69c84e4c51392225aa6225c60d4d67c614bb8245a3023cc51a2578314af245b55357b574a88c280e56a4ccb6a6554311117d1516a4cc8494e49becaa863cca6baec586fd990c5072b46346538ab62c6e5996d4df175222534af75c0a68d52bdbf3aed18dc9bf665e75fcc78888f30b512e36472a8607997226c5298a5d53965c14a16a8897532a12e2bcd550c0c51722d5432ea535d737c37c62cccb76bf888815edc99e9cb1e14d36a0af5358b6ed776ac3143ccd50654a731432a558cb99533c32eda9e66a95e0c52bc7294a0df0c51a2ca95e294372c582bc62baecab56a6af60c95d4888f30655d76ad4d02ac8d14a628d10ca8f32e435665c4d95b37c356dcafe3ccaf3553967d6917b07090a2d4444e5192b485ed5b2d2344214528b533d3950414e5fdb532e29a6148f0bf98e33c9903266554d3326fbbe08713ecf8528a117c33e58dbf64d9705096e3144f850db532e534a89661512cce10df32633ec282dc7f5dcb95fd7304798e19e528354c29661662ed4d14a0d55345a86494abf8cf4ec614ae86549951436aae9450df0bfb7e6aaa2a69c20b59aa0a765433c799bec28b5b265dd392e59102951d2d49d95114f14a9c85a8e52a23c429467a7614a33c4a4528cf1e65ca72c9872818a52a760c716a65ca7b2a33e9d8f32e53961414f6d5435dc18b53c2ec48afe3943959f4ec34c355511ca70a9abe853c7295d32a314e102d595354ba86658b53c14ec59932e665c1ca949775fc6554f494b90e114a1aa38468aa2a68614615b52fa18eca85b4b9b2a948f32e5395a557)))))
(br 142
(br 98
(k 8 13 0x2b64fdc515749453449c67aae4fc57c6797f0cf55c9fa8615f29a33d5727ec598215737c1725b8ab3bc27ec58ab892a4e58cc5b4a2ae6149fb32af9b20c5867b7a6a85dccf2fe5352955c938ab9251576140ab50cb596a9f8c297f18534abd86ad8b53d4d57c29a4884c98214f1224b89f96633c5fca78af98e60b1617b2aea693f4a5190910989475fc5dca786797f29ec5aae1e657d4330492afaae8a68cf0a696e3553f17951c16aab8c794729a57864dd73662ac7994d2942dc9292e2d57719e51cef5cc19eab943077aee56d255f5450df0b89722ad250929570b25c88f3042bc559573544a44a4df0aeb7a316a79aa1823165fcc29aa2ba62c3325aada94aae0d52e56b4fc1aa55d5f51c574574a7839a765a55758b3542fe34a6858b575295340d55acf318b53456d2551569)
(br 106
(k 9 16 0x5fd47534abaa22d4544b494516928a3581e69fb226cad61472bc9f8baabe1694fcc795f5b4b0a6619163cbf823d8f29aab8a6abe92853c99aae1714cc5a9514445a46145ba66a682e26154f5a4306d299154455d454945442ae478c284291e58465d5757c63cc99854fd330ab91e57d252cdd3326614bb8992fe5a426aae99e17f31c5c8cf13619e599e62925a5290ae99e684bf9695355715d05746f99ed28bdaa23226a5695355f0c12fa5a42ad330d31772d44d8d29562ed5d2a2a782f85a9362dc2ba2d4b73bc2dc5a89b3445fcba9c61361c62e45a9563221deb489b2dc5906c9332ae164c116a26c2ba2d52929a5b94217116a57cc8ad60baa522e8ab16a9985a8c89a616d2d4c290aae9669fb1627e5cc9a86155f26a2aed29b219319e4c8a693f19e5082fe64ccf29a578a696e2ae5d9222be33c6453f2d55d19330a5ecb19752ae1334fcabb4a1362cc19e578a393f2cca1574f11932b628e55d4d09b0af17226c62ca79b2e185794f172999574fd510b919e6ac2e42cc528b517267aae0ef464c88b51729f8c2a8ea2af21225743525e58f0b31a2cb99b55c0b323c6f85999eabb260b91732ea575bd55c2ae364cf53da106455d2eabf8356c8aba5d55f0365915754f5341de5fcc71b21e229ebaaae29e2bcba853d752e53305c8cf3bd455dc17f1ccb315e1b55fc5c833dc31e65a80daafeeb93668d5d364a2b2214f6945c53328a645191993162ba5d4b50d96455f4fd43)
(k 9 16 0x1571be4ba4a2dc2eea289fabea199209950c316a6859a8629a56d51494d10a10df26c2ee4fd4313f62cb70ab9772be4fd8b0b727ea197207d2ba505750a6b225054526a09f55c50c2ba27d4d30ac5abe929666c80e624a3598e19e13120c309be5c85cc5a54f3ccc189882cb165582acab8f153ccf29c27e18eafad6494e33043043055f06b28628ac28538da5249904ca8637ccf32450c2eaa1b320ab1065bb16040b16514b719204cabea08a1a4a2be60cdf31c9b0f324a1253cd8b0fa19e16953c9f9e6988f319e57cba9252dacc8678f34d5432e43044c84fb0624a304a1abe718798e324a30a2be5a45c8ab1935452514d14f13e60b4ac58264a696e495452842dcab8a493216e27e2ea6155f264514638b93cd6b11113f2dd330af93f445410bfaae1c630ac5abe929666c94a15149457d7516524a688a292530657cc915724a1812eada8bba8e5cc31d711b527eafa8633e4cc63a622ba544ba8a78df132ab8bfa7e0e329492abec59827682ac23c9950c1325d4d93cc1b2d2a220bb9935d4c8a860c1575310689e62dc88af20d13524d57510a0c59b2d297507185ace3252d491a31650da5574c17947d0df16e18b5ac2525989ab16ab85f55d50cc1060afa88828a4fc9950c798bea2232b9a2f21571c660a861822865cd570a1956a3b261e644418244467aba4cca2b160d13cc31d115e431c6c9630ccb025d55728aa1aee111644bf82dd112ae09b574ba9bec5868af2182364718574d9645434fc2eed297503057d53cbbaba98b6a2ae2ac5a4ae82dcc189b4fc989935d4df0a3a6264c2be4a4b313f2d2c5aae31621c1729fabeb58ba89f97f2beaea8660ada059a52ab8a09455a45155b05d55f17d0a762d4f4cc9a8778af51577494b5)))
(br 118
(k 9 15 0x18e9289c9255dcad817728e5b9de6a8c553438c43cbf8879561255fc8f64c62cbfa7e0c123c494b756c15d354608bb2846882feab94f5f4c553409c951354df56c16e2725d9aa0bfaae53d7d3154d26d3b0c128a444043982cc9453552502724d96a3445bab60c8b2655810e878ae922558b538cc105f45aa22698608494c12ac5fc3049f9565b9aa50b820e34443044d8a1495790da8f11395f4c128a4fc16e2ba4ca7215f31ca2a4a4882dc9292e4d98a9380b2a794729c41816525272524e30a1936224c70a296e2d405f2ec6faae2d46394526c0c28b5285452dc639de1de2725145a956719aa18e0c997f5b44fcab16d165994e42e629a399dea298a5285c4c71ca13f504629be2a20c2aea4b8b517616a9fa8a6a8a78c5aae15153ca19560ab2ead09bd157615b943cc8870d575cd7115724e56d3b304644af863d6d1aa5155b0beb064ec0c16656d2faaf98a17f2fa6093f2ee1775d55f50d3919330a4e411e62d8359456cbc89f97762d754441812eadc98343caf83d8ab27637c276ab8a193943cc164c2a2639571aa23d4527653caf8e525c2faa78c71754d49d982c28a78a29565c443d83055cbaa8660abebb8a88c72ea14231c62b325f45dd4556d252e42664fcc10a196b304a6aa228653409b31cb5444286a792727e2e63145357d244c15742fa5a816a558f129c5c8b29c6608bf97731c6642eebe973574c54e531)
(br 146
(br 166
(k 8 12 0x2cc779aa315570d50cfb06be83564d9aab483946c93a18a395450c58b32faae96917f5e4d555d3b17d2d25443140c73bcd518aaba8a52863834a264bbb165f55d162688af857ca795631c57d295a40c597f2357b57c2be4e84797f30667c23c8d5f54f574a298a0a7977094c51660dab56a79775c4314d110f73ccf9ab38e68c67d793165fc79926bdabe31450af64cc879a52d2688a116918b5f4c198a488688469773143065fc6b18a50982a7aba32219518b68d7b18b6455f5445f4b499134a6ad45354af)
(br 174
(k 8 12 0xb3252ab84d59318b5a43165ec9d1ca3041aa5f4b1346b4abe0b118a3165f4d55a54f0479660c56647282dcdf1de6aad20d51813956930aaf80e298a3249762d6953c9b4ec2feb48bbabe14f2feb48bf9772cde50d505b9423242beb498a4b8354e32fa17f2fa6a9421aa2febe8a797f57cc53045ed9f2be60d912ee2fa3544e89f614bf966e085a8c55e5270bb94f2864b8264b33445a4598448bf9772ccc902faa1ad25dd5f13b49c2acbb84794338d4f304b50bf8b511aa18a10af9420fa285690a15dc9704eca18fa718359a20d6509820d5ad26855f0c197f57d272ee1853425dcbfabebd9666a8354948b357cc98be85fd7d4e4a2aee1432fe32e67d3957c4eca2a4e2763cc11e469992ac1bd65c6d57f11a3d8b893b304d553d69314af)
(br 182
(k 9 14 0x694664e517f2ae2be4d86ad7f53d6917b16930aab85fd6957d3905aa662742345884a4afa8629e9d9aa14357c1821eccfafa6654f2d56902049d3442d29494f16957cc50509431772fe59a1e2ee56cb4a9e0c797f6ad692b6af9aa9c81426aa9ea895e16615e5a8319510a79735a4c99564ecd506a8c5394b4afa0de9aa9c97508f19f356af97f39434abe89cabe62ac20872723943047298a4682b6508c5166ca93b2759949c0cc91ab497530457cb097d3329c83d85995b23c648332b48f62d2252ba9992cc5d17730a182949991993145986b784cf9735a48d2d4a88615392a2272545bd0b49992ccb51392d23e82e6a196a34626d51143185382544ccb4a0b3286d59992d5392340af29ea1985276b48c597f54457c2bc57dad30a948e49bd3c2bea72369aa0bb1122be5fcb312e6a85988f1692ac1ec2ac598973557d1750b110e2056962c6d3942ae57d8b1753324e5771511425d44e4c556c39457c94aea2764a5392a25993a5c8a88a18afa760dead264cab3560df5a4afa769c836aa26a82ae57ca12d46f45ab8232661462a72be9751573260afb56a193b5a460cab9932fea8b16059354314ab06c9561b24eb2a1b25a53b664a5)
(k 8 13 0xc094564c65c286d29822d462ad2b884ecd518a0af9721229d9aa6086a8c118a4b9ca29408f204af0479025c81426393b294c10af1225885594a608aba8a4e4c517119f1de9d8e0a860599a29d8778d150cb50b323cb96e4b8a1e55d451bd356197695ad30a9c9aa183058aae9482feb4a8617f5a53957cb90e09aa31527056cc52045884885993625cd54ece51b42ae1b4c51a22865dcad96a0af1723454319f0de68c58a761a229e57d430afae2316c287794f3453b2d5690c9855ca7936b49274ece514315b65c938c50cb9564a57719930a5dd5751455cbb8af2be2be5a4c998a2d22be314728d15dd434e48d0ab90f2cc2ae6a93904d9aa72b0a29e2725d55f0c916694aee28a5d55b2757d))))
(br 114
(k 9 14 0x56d9514f4ec062b2ab096e4e419b2cc508654b35cd332d66aa8a1750ef314b71792660ca96aabb0a6a833cdf14a3046a89cb0a29e46863c67a825fc6f9a312730255d4f1f453cc55957d0b70a5304ba89daaeb09754ccb596617f1f4b94fc55d3b62c1c26f5572fe5d5793542d6bd89982d44e9aa3055766456cbb89399ebaa6a09d37d410a78d12f2505270b496670a220d5285331e26645b899999284d57042d4b58cf8b55049996623c9f9562dc6797d315270b51a218a18a6f8599aa4d82ccd52953b0b110230452850c5d8b32d453cad8b4a7e60c29eb4a7614aaf8fa6a97211e58455c4cca78bf8bfaae53db55a456c6553f1b55a55f35419e2cdd30cf0cf23c5997731464c6641be99b7aaba86be9c29cada0d522c354c597d2ec2865597d17f30a5098213f21e598a706aaf24da8a06f899314688a79693549b17d2f262cc294a9d855d7d1a558414e559761735b4c28998b318abea720a72665e4b1055d9f37cc54a42666a8c28c5265453854d029a5ba7e628598a393f614d51691822f25149aaae5342ae51c8796e09c92e534c537c316b48c2abe6a9369d8a094529a0cf166628beabe28a4ca7208f09929c5099e0a71429c89b2d4272534be8f60a74a4cf314df0cf1a22844d84fc6788f09d5358b2522eebe9660a12ac4e97688827458a721573265fd3f059b521732cdc14e47d19327e5dd6d0a116616a2cc50b165e585354e10be94518513f2ee5fcbe8fa6a94227219e3057d28a1734e4a2935354b32f217d4e4c549d5d)
(br 106
(br 174
(k 9 14 0x2ae0b5614ef0c5983644285851793153f0be97918aab860d39286b48c198b4fc5a8c516e2ec3bcb155c62d3f28ec981f4a113f2ae23ca798aa684fcafa722d2a1870cdf945316c28c5a7e3364a4c9ad2ab8c59791913165e4c2a7e51ca7a9a4da7630a0b133c598284b513f2ec19eb993f177276af966e08d096932627e5a57f0cf2d2bea869c833cb51762cc6285a5574ec18557cc515f2aec59795341365fcb517f2ee614b305dad26285d8b316ac585a8b35e53f4a40a17044fc19ecb9a155d8b6143bcbb93f19e62a8a7089c8ab99e2dc14f30a5fcc10bf8fa69a72b48d09833325fc5fdb557c2be2854927e3225dcbfa6a2e62dc2ad6917f2d24fc26c63b0a2da314c289d664a11a10c15a4c291e2e6342644d6abe1b416a4d93a2e660caf97f27e2d24fdb51f4b34e45ac5ccab96b43c5ac37a6159755ccf27ea2b829385ec9c94f6140614cc458992844189b1a23281648f1350596145dc9aada5983d97f28605fc591ec459225149b11e6291a16a31623ca19850b51949b0c5b0a1352d460ada59864c599912869c9a226a14722d4529e1061acc98af8af94f2feb494522c29eb4a765f5393146d0bb8f326a5998b09a8f32cd43028ebf96b5dcc996613957cc8a7eb68508a28592cc43c9f95f29ec5b0a15f29e5fd7d2762be3d93f05ec9c9be3693328a4b8be95f2765998a4e85fc2da9fa525156905edb51775b4bfa725255f17f2be2dcc9ae603598e2f83786130422c4186333c326608a79475348f08b17d2769c9455a46d0924ed5f0b2a52b497d30422c5f48333cc509fa522be2bebf9912e69c8c89735145fd352cdc10a691157c6448896953c2d4ba94f3229fb1627e51cba8514611772be53ccf53457c645355fc5f4c8a22bc8a699332e53c2d29c94d57c1a35a58b3266445d4c9b8e57cbfa7e51d431f4af)
(k 9 13 0xf30b529e9d977067aae4cc55c93ae61561f4ad8266ab972948ab92729e67aea2ea322a78156cca4e999e2166067aae6f9770cfab650d4f2d6c882ae43b0a4a437d3b66c15e6e455a665ac6f8b599eb9a72b68ba87097132a166b9ad618a21e598878ef5cd3305298555c1695c47d0abb8262d850ab8da615792d45d4a39430c29432eacbaee99afaa2819e5a4c128455c9b04648b2faba9a52d22d29c98a1bd4fc7781ad2cc6d0bcaee9a8fa13f21e5988793f1de50b0a1572ee7793f314a551455c28a39a7e18a1392d26299e2ed4f09c9426f83e8b717d06d5a4c51a2488bf8bf985314bc98b37d570d91a25a46fa7e1b25a42d2628bb4e54f26d3b0ab862af20da4c859a66a2850855c9d19f2eeb59332cc29ec28274ab09d2ccd1315393845fd335ecb329ebd94f2665f4c51a20da0931f4d11334a56930413236827442af631cd126aa884895118e17929e508b343cf1099832268abe1913454f6d5c10cfad62be615332cc2fe29e5fd7522c9d89986d6149a82cc3689d6d42e65fd5f29ebe9a262a7203858b2f2b599167c7783bcd5af21ab2cc62a66bb85cd3351d452bd4d))
(k 8 15 0x2ae1be2ae30adc8ab927156b9982ba81722cc8d6642e457a529cada0b33ccbb8df02525ba624d8b32146c89482ad4f24ec8982ae81deb99e60994fd431390f3272999795f42642ee5cd270c299eaba72ae814ab498218e08f5f48d06fafa6d414f3cd7d0b362c9d3855d0579572ea588524c1294f105f5754cc0b124460cbba66a7aba98807d5ec11a2c57b37d5f0b72d208d4cc734fcaf02755727e09b57cab97f2f2274df574e14a46fc15e6fa520a793a6957d61455c9f85a4e115f2d25f4af5fc15e5f55f0be93aabae60af1c2999690b15eda318367d7d53d5d053c479c22357d1e268a7216e0b894e678ef55c2c45285286d11ecf8294af2dd4702bd5d18b5a4588a52dc708994fd455340c15ad272ba2725d4a695d55c5745a8ae9821de18237cb955c2bc5acae8f333d275cc29aae853d4d55d194d4c5))))))))
(br 88
(br 114
(br 87
(k 8 13 0x21492ad24b98a1be678c10a51121293447889c942428c09391823c4be8ca1397841aac5847a8a11294ad209122cf103c4b4939354a11a2c889aa6837ca713623c37c5b93629c4292e33c47820c49304c52341394a5250a39bea289f8b90b5035943495693556d05a492956c5829c4d93237d450459a22ee57d332f212692a52a689481165598a6084e4d1172136a19aa15f29e4d8535450d199f5a499a9e359bebe8da14220c0d6509a614d1324e46d11e294d127415f4948516e0b711e488928da6285a8928991b4d1053a22264cf06506d11e2957d14211e26cb53550d)
(br 204
(k 7 12 0x214528890a78cf2be9389d8cf0ab19ec897329e5fd852ee33d7d1572b6afa72b681aa4b8b326c272354b305dd5f2fa9c94133ce11391111aae08c549d5d0a0a4e156ee86f8dd654948ada769a85cd572ee0cf23d390971a6294b70cf04799e2946e89b55c3154737c13a2698519e6aa8a28251ca7853cb50af99e0fe5caf632e19e3c4cb95f29457ca79362be5caae9c8a18b75150d)
(k 9 15 0x11e1b4c50df3744fca78df09f94e2ccc50991be678d507f21e2be24a4a4a2ad214f27236afa6f9369d82cc678515c106a9424950d21d6b05991e43c21ccf64c21c47aae9385148699e07f33c4ca721364fc4488f18a34c29e5599e6f85a52906d5142ba59a726a9c221a304435390df27e1be628dd0d527252a8a29a4e46082dcc514f0df4fc4a486aae5389296648827e5996e18a6f8368b33549b4ec11ea28265452fa18247b822ba514b594115715f1dc47a4a5989298a04790e1a252a7208f2cc67a4a86a4e31a60433c4ca7210622c6e4b48ce16b2cc7704888533c5991e6a85084789b50c0d61cc3f94e23c4db16136629be70850c62a721aa1322dc4787f4e50d0b3494b90b414e3045da9a176af855c8b33c0e66a859afa62c868a70b72d224a252629be16e2045a4773549b17d2be04d8b35f5255a4914ec1a25f4b305998a3749105b88f314688e09aa4da4e07895f2d2b685b88f0d11fd0d4e43c5350a12fa2cd252e4534678af8c523c2daa19aa5844e42d26a84d9bea6a521aa869c2bf85d8a093921ac18be90d33c0df55c9f8b713262855ca392e4fcd506a99e52a8a15d43c354b1ad214f29d4114f1661ba2cd575f42fe4599e25c5d8b73546f8c1294374116598972dc5f45f4c537c5a437ca7afa6a9369d89d8c111e0c89732fa53d39434cf08f067afa5ccc51ba48834c5d8b35ac33ca7aae0b333c6091e43a4e16923c42899125125264d31693021663229f9694e4d11733224e44884e4975f43456935413925d85029e558875b46d5a4282b6a7e6f97221a0ababa5b4be99e28a4ca7227213f4a55d0cf11e2e46289b514df00b550c6d5b539028539614cea8a434d5385b3)))
(br 90
(k 9 15 0x26471a821c69881363853f2769482bcab99e5a42feda9753229fa726a829cf31be06d5f46e89b01b4f316ea38b4a7e16e26d576742aeae8ae99e1b5393142946796903e99e294a10a50fa30a1f55d38c1b42ae4fdc10a494a4fd950975749d26c0ee9d8678d66e9aaa2809731498b329c84fd39111272938264be89f94f62c6292215631c874c55d08908f18a93aea09b14aba84d84db0a1366e9aa15b31539514ed0b58b897f50c9da1e1851ba9daae0d55c4558629794ed270af1392dc5149c9be19357419eaba8a2869c9aa08f0c71f4cf1272aeb88a78cbaae49d3b305910b88870df33c2dd2943c26d570b749d730df16ea0a6a1122944fc2c64893f15e26c9950c2baa09750c72ea55c67862a7ea29e62622bc4d8224af3442fa98aea6051115d354294bb8cf0b591e0ee26d730b191e14a25caf354a113619e5dcad9a2c882bc8f1a619e6a8b75f5271851991a65dc315315f54f068d431e65780992bd957842944d8478f32bd992eaadabe1a23141dcc89aa0a195eaf94103b9aa34453b2249835591282b1a7e9ca1a0c918a4b8ad96915b2d2af8c986790d5f44daae9d84d834d0d22438c970718fa18a4899e2f2314c149c4346489d9452726a89c8c927411e19ea19a2ba84782c93538cc12943442da9c9aa14e10d2144c8d51accf05911a6084e57f0e35dc0db9a3356b6ad2a18ada72af98e01944f1a24795626c5b4a290d0da4589c8c116d06291aaead21c6bb8e610d0af91a628479aa4b8478a713b2725a4a19c6608cf18d970b68938b88f353d5d5a416d5a54f0b6ad221a9c9455dd912822822b69c94357c9304ec688b2324a509b06f88f5a4c508f3549706aa863cc6f99e15d4ec4ccb495d50c165393057d2bd25)
(br 120
(k 8 13 0x29abe95f0baafa5749f82ba2fe459229d8a494a0fa57a9a798a48ae8491165793b057b365cc5cc9da4e9a98215e07d2bd4315f2d20fa57a5230a14953c4c95d4ec1f44583e89911650857420c459223e98a26caf5340cf2bcb5a1e55c938574574cc95750d9153c99a6a067ad64cc8155cad97721e2bd9f0af3bc2e699afa30a27eb59335340f32869f95726c1f4af575453540a504ed5f2cc5298a47a720c52949a982048b3226cc516d2ba5982cd3b4d463c878628b34fd45354ed02bccf51457c5785357d04596653457abe628ae85392e14a4599e0a090a679329c852853cca94a67857c5793f22cc5057457916628d318ea694108b029cb934c6390a315453cd0d)
(br 96
(k 8 17 0x1315d41395a44e414f6d4a18d26296d4e5693223247d2bc0fa684c549cd505f53127628e57c2ba948c75a431d1907d036891575192d211620c4cc8f2357d2bcc50a793929457cbf823c8b1321223e9c6232574c52bcd553423c5ac6354f2ba7192716615d12453d1931460498855a4e6ea6a0a51914d53b14d0ae9332c6be98a6149aa620baaf24c4e30c715f2762ad7d315273b429c4e4b49c61c615d1f42ba6f47d23cd511a06aad22ba6f4baafaa781dea69715a45a424436a322355d272af98a57811abe8c55741aa294c2b165f56917d2721692455d57c2babe89a95d65c5f49c969295574ec2fe9d89daf20ae8fab48b093a234b316908d5f4c549d25)
(br 156
(k 9 13 0x37c5b94d14d57c1328688691adc84c55d08d66453c92853d315750d5f40af27e94945575693140a526a3156331c9f8bb0314970c55753b262699da3225f427eaead20ca5741f56931409b18a2649711232a1a6a8514a1574ab94d08d29aaf85352928ab498a16d057a6653d4d2ba5081f42bd43575693545ac264c51a232eab8688c511a1721a60cf2bd5d29e6a942af8a793f5050d0448c52e6494a2a1a0912626991a1a2a09da42858c9f9aa3b427e4d830a4dad22d2614bea525148b3149882ccae865354bb10d19115d5f426c68ad2083136688b9434d5079a4e1254a422c68a1aaf8a79432fe64c574c2a52515690cfa9e1a26154d12626cc98ce2baa19aa29a4cc3e89396908b33d5d24a798a694f37d7d314af0ae98a3b49a8689aa0d124a2fa5a4689aa3595e2821da315250d51da8786a85dcaf92625cc55f57531c6d0282638af294ba84785794a5dcada4a688488870b914a688df0ad8b32e42952731ced0ae8af8e14ccb309b09b2cca13549d)
(k 9 16 0x2ae4fcd50d524a23c0fa6a9664352704ba4a053c810de1cc358692844d88f25cd52bc2be6a9c20a698e2be655290be8be96ea68851328698a18a375350639a618e53c4790d2bd2513f14d0929c6314cf5f427e4ec4fd8b0bb95ecea522760418e333c7d2bd255a44d4dd354915742eeb994103e9aa434628ed7243b42e476a1a505990ce89fa9a494c503eaba6aad210d0df3265dd570734fd1909f977575692face837c6d21a0d337d5706d21a9fa9a0af49c14d1b4d321aaba4a6282ac3b8b089f8e6629be6e81a65b8dd0dd37d610d31471dd4d0d3494ed07685d14a1491f4a699e069aae628b91b57d0a199d24a3686753f574a6ad213f26c5583b9766e9aa488648ad9272ee30a52a4a19250417226cb71beb082ccc753424e638c9494ed00925d49b37cc93742cc2cd250dd0c91663757306e9be495191430dd37c62cc29da2ae92afa1ba494497246745f450b0a18533a2c94a08f5f4b30df375990dd244d527545))))))
(br 67
(br 171
(br 96
(k 9 12 0xda94edc8cf6cc5344657967c2fa67b2e1255f4494ed0a70a73444949a9c6a6b162f223d933366a9351694958b17cb186a8dd1da4957d13519e395970d529e3227682ecd54649a867d7d169665252953b0c2a4a5acbcb2633c2fa9c94926acf91e2d613ecf95f77c574929350d318e4d44949a8dd27c272928e50a14d4cf67d970478929352846eb2ea7a4e2da0a55b53925228618553d8b0ba8fa1426f83e9ca0df32ec899b06f94eb996ab6a6a3162d2c98cc979316cf8228a50a51f417ccb91a4b8cbae60a51b42ee888a527467cb997713a5848d5f5250b2b2614f644b9853a1e27c6fa6a16657cb9a720a16e437d731b92e25d57d17757d253b4b906f8224528b566d5f0c29422cc2945aa924d59f23c316af85c86a9652cd3f1be33e47bbe06791e374b530a31a6a8df9733369a833dbf2bea1b2e13a2322d4be96923c6e862c6ead29f8ce97328662cdf1490a11743c4a533ca71432d62d6594bb8bbafa14a1426a8dd5a58b53d1d)
(k 9 13 0x1be57c9d064cc59366faa20df26c4e8a690d384136c599310d33c4e59f3448f0a293958c57d751391be57c9d65c27e1776cc78ac2544b485a5b36558b53cd514e1514342e662ca7aa23949d01bd430fa4e9aa6e97609914521a1325288f33ce518e067922544c71ca6e842891085139494d30a8975294f10990b99694344790a21a45891394d105d4a898e1393c4d323c1e2234992ec9910a2844b9ca9f84c8a5316878cf91eef8788e507294a272394990d323d9f11d276afb2e6a96605ccdf2be4d862cc9a7e43cb335464cb988787091d4fcb334434c6889b53c13a089274c70a51ba689be09cad2af89db2a474468cab2276d6b2762d25f5b35759f04f18edf99e59b2e072b2ebe84d8c71ca1ca344cf19f26a33c4e4d32cd930644c726c7286999e1255d4708e52cd8502be6a9a61c272a7213b34c72a4a4756923c1391125287888b4742525149c881394e133c1ca5a4bb8cf24423ce1112698888df05f5694ed2513b4346e8bb94f27e8e9a25396a16333c27e678d30cf29e4c84fc7894a1335f57727eba96a68a3a10a28634cb513a9285a85394f13a57d770a7925544ba8ca8d34e5691392649298e274698df61408516ab486fb225394f4fd0d05293f2745149c8c2abe544614df31ced02d4b349421a3d89f8b4a1a4d9be1294944c8434b6a7e26a4b88f37cd339458c4fc4fd4f32e58cbb0a7a1a14f47466cb9a1aa883e91d5148502645f2ec10d0d66f92e264d324433c2249b0d353c5a4c290f0cf58c0da678b334c8f2d413f4345092e21429e4b88f34c2ee5a54f2be27e53ca8af219553cc8973434bb03b53f17c8788f2cce5354b9))
(br 167
(br 96
(k 8 14 0x5a4b88beb062fabbb761854746e9353cc1815acbba6a16a49499afa266ae9512d24e4b5b862d6cc9aa2da6149a9c613566460cb5b6a1e711d29ae1b0630a6059f1ac29a474852fa1da2d28e94d68c9ab1206256965da31a31c6c1aba47b822ba65c5747897d2c2534e517d3b45dd355e45f470c1aaaead2cb824ccbb46b580d66a95e25c3546e91d4fd7750c1566e8a50a18df5f42e42d6b49432ea7194a1566ea3a0b5b86a89392ba4cc534a18df5f4ed4c41dac29771ba18943c3742d6e19da98aa201babea622d5431351aa3941aabc97d2454d2eae182454d24a5d46249297510a374df0538a14745a8dd3cd9f57429a574d514a2d47286a55d0294bb9aad586a9be2ad4d4945ac3754d09294237dab0dd24a6159f4756902eea197223caf0f311e558d106cd970be9752d28e8a5262eb9561724b9be9981aa3754d23ab496b2c22ea29a5d56b11d50d774fd8b)
(k 9 14 0xc698937d0d284e516d24a4340d21ace537c4749c84958b20c910a1922719aa1e215b275251790b5a4a37c47b167288e94d1e21e218b20c4e46b11e369220fa4944e54d23a52878878a324e9aa09cb1aa097d0ae9395f42729fa82488428a693935418b2ee534911e20b237d9f20ca55a50d3442d24d8728878912742d6c585749d1512d248a866a9ba5d82d25f50d316dd94304349ab124e479925284d30e504c9ba86808b2bca711e799e267827e1c447b162ea2ea92a1a448928bb97d18931a5dcba8529952ee5797d5a50d4e4d109f825d255a4a11ba11d21a508dd1364c857cbbaba5d45d492ad24489a8ad8cf30a15d6142eeb6b3250b821ab2bcbb93f50c2ee5d55b05dcaf2844dad22d25dd7d43539354b50b48be979316504beb125d49ca1a7291d37c1692ea4e4854345a9e64942741795b4df3942d49f8c595b5451d0c591e5dc5a5434942825f55b021539634488b54fc1be2d5890af4e4ba84688516a295255a50d3444944d4b50a890a2d42d2799e28699e26a2ea5ac1771acaf495691350698af1425a56d7042bc9fa862ea5dc2ea2bd8930a65412e698af65d6916930a5dd7d435390be95e1694348515b10d24ab4922a8819720caf33ead8b697d2f22be868b497527ec59be0da27e5d8af5ace5354b9))
(br 159
(br 83
(k 8 11 0x1110c1094982ae9be67c2149d8888dd0e51ba60b263165e4434c5881172678a69752ca5e4c137db70dd18b6fc2ba728a09da514374a2b6ec98366c8b1a19d39476b2662c23a1ca3065aa1ab49456dcdf58c13a5846550d444584c11451ba3945a9851ca86a221a6a290d2d4434a29726f8394b91e260b7e21a3b4728dd10d2c2888344e5024b1a1ecb516d62ce51da434b937c2e44e8f1305c710d1da3946e8768e51ba2a239438468ad286a22068a1a514b510d28a5c8dd37c1ca5c8f1305b75ac1cac88868ed50c6e831a4cce56445c8b50a1a1ab4a220b93946e834499a865ad1d30577)
(k 9 15 0xe50df16b2ccb511d1be5c84446f94210d444799662e4cf0b916b374bb05aaf21762cd6b1be0b52d28688783d96b2d4b36d40cf1365090d2d464caf9772cd5d35464c504bc85a8c115e7982d4d111d28a4349b37d8303948e9a2578bb0789a23045a4d52cd6b16d3060728d5344af176193354122728b528a70966b5b3e1da0c12d45a4d566cd181aa474d116a578bb18b11d66cdb966b5abe0b49ca2d56b0b53cc1aa2d4b3059ad6574dd05a83d9ca355913459305a99e514434799aa50aee025ce535423a688768df2f22be5dc93aba6a86f9ca594c12ac2942d6459aa2e410a12ec99aa244e50e51ba2ba11d172c896524cd5304b303b4a5119322514879320995e49b05159f10d2656b1da5c9aa10d2941124e8913543b4c1374bb17ddf03956d28a5d59333619168ca282e4a29421a2284375312acc5b2618b43c2d46a9456454358c6344755d30210f3546eaea0d53b4ca8474b51aaaeb1616a0af284d52ead182bac485a90d15e2e58d5b4ba82e4b0b025d59b0b562cdf57c21e68843c509aa305a518d6443945a8d557476b4a68cc88f631a2d44cc768354e11dad28b50c11aac8b160a56445a8c88d29911ecd52ad9302d45c9aa7694503045a9752cc509aa9986459334543055a6679aee0cf0d528a3b96a0a299e304e51aa0c5aa2584e51aa6895e26213ac694516a5d813e2450d6349994511d21a394a28d62863129cb1a604ba9452a2869311dc1da514bb13e2f97214a1e24e4d51ca1da3944e4c89aa2a24e50d634394910394b92c2688789aa9984e4c89aa0e51da475b53c4634ba9811268696a0e11ca8c941514b35adc70e502e5432d4d505c8a53945a85c8f3354c10326949614446091d3443044e80fa284b5474b90ca8ab644b28b51932d6c585aaf23265dd43344d52bc2845a8b933cef))
(br 147
(k 8 13 0x2ccd516a434728b999b5156b77ccf0d53765ac222494c70b3355f743c2225984959338c1c62cd9305d8af16a3043b10d1ba2ccc75ac166ad8788e50ae98d35418d2cc8b43472a7214249433ab99aa2e5455addf33d97018227433ce564d5b0354b333c6085985d93a262608beb5bbe2b618e3056b024ace8b364d5b0b51e23940e532a59a1a9c8435390b999d1f4d55156b33d970698e52cc34c4e8e52e44e4ba8ba925514b516d24a644b498212521a638b509298ea0834cb51825089a94521a4e8c131c7288693134cb90c13221caa0966b591ecf8928a4ab6063a4aa083b47287695d2da6ab82034ca156cb519f08f6dcb30cf98d2eaad8699755a4b9435395ad5f)
(k 9 16 0x7985c8af1561da16a2e4608a663ac60c13441726a85a9692726895e1822d4cf1392ea58ca28514d55a4c75ac494768355255a40b48b95ac9285ab26579aaa28584dab4626a51416a304ab0c12bcd56fd6350c494ba8928999aa5989998256c2828881ca2d4d150436e60a7692ad20d10af10a6a966042a4a688112a89332c65d4a51666a98e13e316639b70295b7644af3054d0c28e524aa08aea92077973345510f11ca5985986a9c25d82cc9f0c898e27c5991e608608e5023cc730462ce549438ec89aa57a9a36e1b72bae3b3665c2ba534d5183322a68a6966284d515b29a5a4e52bc2ea768ccada5cb820ca8e52eae1872b3ead8c69755a50d4e56b0ad8cf2d42bcc109b0b48c726c6996a2f23945a431d39434b91dc0a16155d0929ca16a2bd5d2eaa0839476b3a2e4136634ba84d98d2ea34d5b19e5ca1a9cb2e0c7294558a696916a2a2ad95e0d32d43544689d1da608c72842b61cab496a4d8316a88e55049d8928354528e55a46dc2ea4db3eada1a9c972479be0b31825d4d5060a72768528d54344cd250644d558c5d43226a97558cc10d5018e4e976429c209d3442ccd518257abaa68869250d11da1a236a5f4ed31c2fa8e90d2d5630494c16042e5750d11aacca66bb82945a9754346082d46ad0d2bc1662e48d0d1294c149416a868c13321beba8d58528911425754d1a30aeb2ed598b49434647868c7b1c62e459b2e8695e6aad2a1abe16a3b46089d9aa16950460cc595e9285a8bb09ca9a29a7285859f3169295e0b4a4aa09392e56b0599da316928dd060862caf355251bab483569295ea6a8609b2d42d4136768e52e4770c10ad9da33e60cc5a4a5c91e6f88894529a0d52cc0f66a8688be1dcab05985c93114c172768d517dc70b524a3b98e9982ea6aa8a1da495396ec1761ba4c43745094a2e4c71dc14238cc59aa344494608a29da2742946a8a1534c73bd6b5dd0f)))))
(br 96
(br 92
(k 9 16 0x13b4641aa24ca78a51f57d02ac528fa24cd50d54e56d0ba9991332ae39456c9da72c88baa3226637d735b419e5282b6a7b2225287926c6a6a11114a29e093354e514a3e819e41843c9391e5594a122294d51b42eea78c998f33e13b57c2d4999a24786f97f2864f89753da32eeb48bb96119950d392357d0452fa4d42beab94a0ab3949a8a51f42be5297d252112244529aa368c29991994ec2fecca860852c24d5e113b665392a246ada928b282ad332a24fc18ea8aca988be97302cd5b6643153f57c2fa72b062f660cbf95f2fa3953b17d5945ccc18368d157d754e4286dc86b4638e68e3695812a25d55f08d14231d73057d7750c9d8c195f4e57d4942eec897319333e29e50da512764431d735c42ac938468bf97b2ad0f4ed353b43141892eaaf9bea39250b4aea634af9990a5644b48be13e2d2579262d21e6c69752eebea9e1752ac3325d58557d474cc704628afa8e93818ac7879b16538afa8e18b694c98929a22e6b88be973665430a50a12d664cf30cf5cd3555c0592ae4b933193262da94a36a284b69aa4d453cb49732be92aa207329c5785ad910ab3062bd4f08c87327d7f042aa21f45094e228c88558af13ea782d4af5fc2d26288529c9315f0ab2945f4fd1d)
(br 142
(br 87
(k 8 10 0x48a865ace31e22864952914417f31d5f2521e2539921432d623ce32641564894311e638f134457c5ac8f28610616a68872718488b51435f478942528b48b50b523ca1816aaf92924c2babf927264b32ee999472a215f132a8a323c4574ba9332d4d10a79475a43265fc7d15f2fea1aba29e2daae935544a135405097d57d114cc49c9fb0215f4a411e489432fe2857d19328617f5f4a13555d0c796b53cbf9470d511e31d99055b765fc355475f4535295a4c5)
(br 72
(k 8 15 0x5ed512ba0a52ac4e8d526a2d46aafe67c354c5af6ae846a66a782ac7194a1e65aa7e0b5a7ec086a96b5444fd5d49c1a52946ab9a27e4ccb524a1b4948498c714713f4a4c5019e2ad8b53ca39426aabab48628799a52c218a9483149293e33c5298eab862a7e09d09293aae9512d2c5a9e8c8b08509aa4a425235467aae49d495cc15614d2ac63b166888f0a4a7e23cb50286a791e5ace31a209f24c638634c09832d69fa925ab4a05093a2ba94a921426398a16a3142d2544ab3742da3155d15d24ea49426a8604b48d29ad3226d55d534a1835a639a362d514955f057d43292ab8af9774cc29253d5763457c29c62a9e1b5690a79570d13cca50d135551064c479432feda87d11a5a829eab9431a42748d1e6628a1a4a16a31419e62925284d55757d)
(k 9 14 0x17b053b16ab8538ab02d4b494eab94727c0c55a4beaae51c8f67c3144f8b519110a08537cb5ad253a7e0598b49566a8b513eef8468b58c713e508b523d5f01e6c597d24c4b9422fa5a49f03384693e6288912527e50c5f4c516a6895613a0ab5f4c516a2141e65aad253a9e12606a9a2284ab1161c327e4c8ab2cc5f18e05f2144994e16a0da2d4314a70b531c930508da4691e0c516a4e85a89f98a5089905a9252cc508b495d17d6649f98a4693ebf8ab86d16a06d55d4f53cc51422d48b12e6a8a78d13c422c4188f38c23c6787189998a2c82fe9f8be99e3389f97328e27e9985dd3f26626679b162f8a79272be479a25587892527c0f62157f0aba9a0abb163992757c6791e638d284fcab62c14f23ccf30629e79afa05355727e68afe5a42d2a793f33cf129ca50df0a7abe29c9ab1a29e3c41be538ce8b52cabfb0226a2ee62d5f1775f58d55c2ae788af97f605271470ab1aaa7829c55a9eb8ad205a94eab83165f4a755cdf033cb49aa3154d2eeaf822ccf14e29a494a1956a78468991695ecbe855a9e5957f5742d42fa498992cc5385f54737c55ccf05ec5f2cca1abe17d2d25385f4ab3454f5d418a0da528b52ac2945a9c618a2eaaf9694a415629ca50a72d4f14fc7d)))
(br 87
(k 9 13 0x4657527208c94ac5852891355250a50b51266a9ca13929416d344a53549484e42ad331c16041565a54319e4ed1929413b286528915a49c9aa92afa14f4644649cafa1333549c82725099e29e51cab4456d2520a7a1e49d751912e69c853d330d543d8d4d40d5395690a54e450c9d8c99755c49c8348509aa72afa928fa14313218e6485dd293152509497d1f427ec59294443c4993942d4b48c90b51924c80c6be87a26491050da10b889368cc6ad2a7827250c93192b4abe51c4a42fe62dcf57c5257303499ebeaee3e9aaae815f2eec59a2b4831c478e357d5104e4ba9690fa2155f4a45d41b406153d332ad7d08cad24e4c71693c4a51292fa13f272948fa8898a0975a45a432650a66151272b59255fd0f1be244688995ec28462a72694c6b220f62a292af64cc142d6a72528ba9392ba2865ad6919134618a9cafe49abe19107d142beaba17d574baa662fa1e22445098a9c8718929193444644998a2e250ad2a7829e3681643794a214d15a54735453ca385a54f14f27e55b1658443c5cd694a421453ca39aa21e528993c42957d3954d)
(k 9 15 0xc71352ba49433c63afa50835443c999ca4945f05ecb48cedd8f353c21e5a4670d11423745f5fcab13f15d1ca2669a92517c24a4d50f13524a394274498499562344c9aa2f86a88d13237afe5989f95d29a2ca5cc2aca6afa76887a6a0a395f2acd5099252354e515f2ba1da355572d29282354f17f55d3507294d2ca9fa921ca18a3945a856d4f2ae9291a0b3234729da2be5fc2acad8972be585253557d4ec39413960c9d9da395650afaee4fc314be8508c5355390ed4c55d13b09f19e2ad730d50cf31d914d41662ac9997d0ab53d8304c88d4e4be8bea9e678468ed0a133a6a97d0d69322346a97d5fd5f1912d25f53b495272442ac0da2ae6899e2744e499956be8272a7b0a0ab53cd1055d4f465493c463812eab8ab53c2ae2fe4589706884523c62956a7a726a878809923d4f354538f104e56d29a6a8f122ccf06891a29e4e57d0a7a2250c4fc998a188f53d395b43165f54f534ab3940ab0f1055a66ccada508e349c19eab8142bd9772ac53a1e0cf28433ca71c6c8a9e9a8348559325345fc789775dd5f16d644be9733443146d19d2fa50c62973164ab13e0c557c5598e9c84e57d13f272718a698e989da11e25cbe823d7f1934ccab0a127c15638d3933c5f4272369750508c522c4b9aa6785348f12e7189c8a69855a4534a19c62ea544b4b1611a5a599093b0206712ed1ad21a334575332be956a78c886795f5a45ecab9c60559a26156962ccc89c855cef2be67d695f53b494a5))))
(br 92
(br 146
(k 9 16 0x31e71d6d1da0678a199371d8f43c33d572feb98c59452ee395190e38ed43c54433d7515b5ed4f5043545dc3b5a14e456d5157c27421e7289d1392bd771511b49c90f28a578434df2fe4d89f09caf65148791ead8354e523a10a13627cd91ca86ad209b13e1ca474a28af945434af56c214488a09b26784e5a528a274395192bebb85281f4d539454457a3a2342bcba8e54356917dff01aa9cafeb48b68e5062cca99950d0d0664cf276bf98f5b56955c0bf99eb59692b60a8b166796955c4e5775b42ee4e9da8785d4c096a15e1da4357509d34d3915b13aa8abef284a56d1da1dadc86c95109d15e0bf95ed1aee15e34d5b4e55f1451ca8c82f667d5b53c4e41b2c2aa2afa822a22a234d9915e4a416a578d328a8e8e5079b3e33e5455f15f49c3946995155d0d5a4930ed0ed5fc33cbb97f17f3cd270b498b23c2865dd731435a57f55c2d21da30a86aa2a08ab9690bfaeebaa8609d2a25288108f3b53957cc704695b15f2941aa23c0c63154f1ec8119234d690a50ccaee64c5fd6950ca0aea5a8bb8ada4e2ee5e4c2aaea280c7294d118a3681b45dd0d354af04699e2ccd30234b3344c293a9c82055b0d11ec2b64089737c2fe53cab14f4ecd53957d)
(br 106
(k 8 12 0x16921412e5984795626c43c9304347d25c4989b5f4b50878932d42ee9c9455a4d90bba664d4878624a3a3ab48879911220bbb1ea1afa28e5ad1d5145f44c8408c897316a9a8fa1a32d4b48b4afa65456da32d46fabe0ab19e285691852eebea9e86a725784d4b517915737c33d6b51457ca796d2fa0cf2d46f85083cc895a433d7d53d0d4e4d308689a8a797f4355b068a3a5b4cf2442cc2444b9be6c857c3294f1be8e96d031aad942af850d4f14737d694348554446412e8ca8a4d44e428e55cbb8faa2afa0558af2d459a724644ccab8bfad24d429e558b309715e50a723eada0a294a5dcab1667682d4ab94764455c9c95b2eebe853c57a7251d69434e5)
(k 9 15 0x27e62a8a05a992a29da1e25443229fa8a3442d4cf18a8e8ba93f175544a2a1a17518a7685d4d10b5314b9a1a0da16d2d535052afa24e55d6d3943446395b262768b59692fa19e30abe96955c1ca344578d319ebe8688cf5054f0314d32eab48698c72ea2eabfab6afa1a47a7213a2e65d57d27e29e5cc2eab68a793a5aa6a18eaf94f0be64cd92fa18ea886ca7e2ee53cc997d1a61429f96a07d16a6c89902f88f2945a9a24e86993f3151d0b49733265f4b50a7aae29e9c93a12e57c5a49ca9e6983449d04b9a62be638a799e42aa20529a24e8b515625c67817c9d0852ac4b8b534d3f434f309d15f31c199344b509993f57c2ee9993f64413a4fca516aa09b28e8af97d30254409d2945a97d34418d27e5a8a12eaaf829e4088d2d57d3153908d04996a5455f0b5644d94351104e57d55c6353f0c718a9a86c8ba8a2b169f9350b688a31c5a57d2d457ca29692fa62a3a0b495b315391695445d45d54506890a2755151c5043157d042a825f5510b51a65d4a8ad2a78b995f13216a5f46995133c34ca8ad2ab86286489928a214214a10429b2a888a06dc579855a5512146c842a8a708428b2b22050902234855a45f4fd0d0ad93f514264b518a13627cc73b414e26c4348906293628e57ab616d0a1434af0a0a1a53a7e4089704fc7d634768a0973434990a78c497551d690b69451f42145a4c997f1896445f142868ed4fcab394df)))
(br 87
(br 106
(br 167
(k 8 12 0x274adaa25a4a10928a19394343e922151244b4848a1a2a25a49c8bea1a36ab60369329c8f12d224abe8f15749c85fd0d1391b43ead248a9a272434ba9771e2272a683e92512553453453455a7250c64a1ab494a68812ebe80a11ed7d53447424c9da4ab4922ae8bb8a10245952fea6afa2ba0fa204344488dada8528488da86ad29c80915f5392d2a69e2628ba8718869429c8a192e15d19531a86a720408d16d55f1335c436abea7692ad20a129423c6f92ec28634789752d2938664a121a9cab65a848814d2eebe922ae8294574915f5393144c8b502d25446d5aca194a26418aae836a4a143574a8a3a489a206f97f574e514d2fa645392a208b1024284088690a31a3e9cab4816445a3a07b18c7d2445a42fa8687d4e4b5284cf)
(k 9 13 0x5f5452ea1a229a92ad2a195d04e8995356b0534d15ec294a698e0bf99f2454d21a2854d1660c75357f6455d0e52ba5353309d1735d4322bd8be9915dc1bee3ae6a6a8a14d2eab69a22d42d55b23c122bd97715d2eec98b528677829a7283954d434d101a2869223154d5745aafeb4a8e19f514ba864cc5b8e998534ef5ac27268868afa15b2faa29431f473cbb95b0a29c2b59432758f11e17553416928447a9a4e56b1a11bf64c3b6dfad237ea6a861a25a53b5fd0f064cb58b599eefaee23c17d1c2c9ae651c4783225988f264b483e99eb5b1e2761752d4628688daad82d49311627418d2ba9c9516448793216a9d966086a7251c991c216a2d292a7652afe9381432da4cd250df475692d42d2a69e20d11be8689d24a133274428990991b44884888c93a214d10a112286a9aa8860cbd8638916dcb499f344d185acb32fe68c50b5a1692b6d183466557b33ea69693442444c8a116a6fa1a05a9955eccf9694344e97d49539064431d734e4a499e02d5cf524d1afebb85a8f1097275850639425f41512848503e88b284f10df2d650c9133cca8132788a173c316d1af6091284264489e2275c35fc2f62f6c59a35fc935340a6b52f09995fc7dca198b2ee2721396a5e1332bfb7e67c28692824c915341ed3968d695755f))
(br 111
(k 8 11 0x1022645a4be9022646349a8852ac132535450369c286a7e5099e7280f64fca719526c9d0af90d28a2749b2d4c90b50a090a03dad233d7d27e5aa1a0b4afa56cb515b2742a242abe9285f55b29a1222d4cf15d18b21aa08b50912662d59112921ab4a7e2fa5345a45aa1aa39ca68850d691852d26546784eafe23c915355d17f20470ab625c6797d0e10915f54d4e42ba1429cabe366102228c91c2b486f49894d5744748694d0cf3956904098319e888a69c29cafaa785357d14d0709222d56943453470a8aa38ae8c5a8a0a15fc63d4509111608a5085fc8511617f1ec913850d5a421ad182855d62d5f4fcc5)
(k 9 16 0x10d03e90d284599ca16a5141665aa1a648528ca97543427eae97729a3225cd0d394d10bf9422fe0daba9953441661912e6869426785cc7f21a0c8a1a36af617757533344e50b514d03d95b3265a8990a795f16a2beb48da52a1a68829a86a9e05594a2f65fd4d53d7d15b0528c234445a9aaf98a47a720be9a2615390b51693151d05d4812d419f53d395f429a5f4caa9e09c84e57d53db5204b55a43265f4b50beb2623c4596a274811322945f42fa228995d46d4e4d102848513aa89c28684a4b3059a1a5283e97d0a0a7e286a7a1a50816a53d0d5a40408da47a9ebe98a16a08f2d6b497d31433c55899284d3050d0d5a48c90f0a3b225a43225049d17cbe84d8cc93a2950f1ec5f45ec17cbea6643c9d0a6b161568694a338869292fa2faa685f4948da28e86ad24784e54d2ba6648684fd0d5048c90f264d13951104e8b51ec478be94a21412631c7b07b1a4478a2939294911690adafa036afa5a95d21ab4a9e21a514b984797f5f5270bf8cf57407b5b4b510ab48b48cf14a9cabe4084d9450aeafe5145394f1ec18a0c25fd5d2a217763d451ec9d15d07b1364e85a9512d22a25757f57ca790a6485048113210d29a3681695355f29ec590a0ab16923c67afa2fa868994e4a508f0b497f1b442886823d4f2febe94a9c98a18e434434a519211d2fa2955f14e1b530286a9e3d81ed7d1c4272ad81124a4810592946d5a48f2d42ee23cadaea08c9952954d5442ee5fcb30bf932a6aba1a52b65dc9908f13252a724e9a20a28bfa1a5f4a133c2441ec478d217d28aad8a799e4098a0a69291564ea220cf2140daad91e21e3d902053d4d644b99192824e90d264d139525)))
(br 90
(k 9 15 0xc997727e7990209da1e1bcb315612e2accf3542842cc678ab35433c4f8ab43511059abe37c798ab0a133c4446fa7e13e15f3246a8d124c1de5fc6fad2638408d11691be354c95f5750df27c478f32fe324971665fd751a6b48be8992be1664e8d35dc29e888df4c43066f8f30c51a28883cc6fabea48429269f8e68e8234510df13911eaf93227e274a12fa23a494788baa1a24a4fc434df5b428a2ae2e93f0926f93a64847822d5724e4e4b315b1ca5d4a4856c9d2ea4e57d37cd504fcdf11e468c91aa1aa23d2708b33224eba8df27e23d1d3442be43cab12627c21e6f868cbbabe515253240a228a948f61251ec6a8df2ac9d31c9b045b3234c1ca678b313e9385fcd34c41e611634d5f314688d524c57c4fccf13111d62c9494537c374a29e644433caf9aaa48929111572746a8478f31aa1663546e93acc8c481be4698a11e67a4a19e8884b89d99e6a9ca0d533c599a6be8ab88f0bb91256d1d08f49c24c55888a626998e4885a48f1e60a73ccc91aa0d54ec939491251aa28a4e4f35f4cf0c198e19223cafa4a23a4951115723a2729288f19231cf31321e628a3b87998e0ee3bc4d4a2a1e559aa4e847868abe35428ec9857cc7494be9e626431cbe99e1322fe6a8cf22c15f50c8793617f51cab95f1cc514be90f2bebb85f4cf53c430ab12729e5dd831391435dcc28dd57c14532440afa7993aba8193474ab0b3444539a233d3f05591e14f2fa9c886945264cf03bc87a8621e479560c79161585dd395f4cf354e529407757cb314f13929e6999e04ca223555d3746349c86a9395f40a762c3d8994fc272559291491326a99eae8678be8d54e56d39424e5dc599aa0b9a8e5dd9d0528b32baa392727e375933cc5dc9fa8615b49c3945ccd35dd39514e1)
(br 89
(k 9 14 0x195294d11910369573453f15733ce50d13b46282fe6e90d3641c25fd3f0de43cd10544a293f374384e5244cf09f9ca2aeb98bfabe62a8614e1b25ccbe8644d91ca5f53b5fc34c6384c93e14a3147299e938157274d904c93a2ace549d0f0d32ea0b588d544baafe2f93a34cd119210a21a26cb098b24c29467c62c85474c73655f4943147083b53905fcaf94a6e8c5244c706894a4946293a0913748e84fd6513f19e2be55cbf98e8e94a2ee534c897f144a093a14129a6394a928d2845925125116bfad2629b209490d5a44cd914fc264708c8a1a5f44fcab0c897d434cf49ce54440914746494a27e27e57c938a522cc50174f13449281162149914aa28ab37427c3c45fd694fcc53641a22fe57d252945d4c531c2be928e117d13e13eaf93f3142e6ab8c72fa0869392945449c95d4945f57c08eb225294117d3f3449d3cc67c2e66c8f113a1e6beaae384214638459c23224ca4e0e170c3869397b1dc0e162d5d13923acc8a6aa218e2a249c4e4e15ac664c697524e7994371c1db49cbdb7e2f615d4e4e115127293b8605dca111aae9c238693b9ebf8beaf808b2944ca3abf8698544c711652822cd93849dabe11608b18e508991f431c7288b2952733c4d41329295d4e45ccad9575142fa9c9350b98be56ca195751409d4e4ed4eca543cd5)
(k 9 15 0x11d1a64c8514a523a12e0c997726c971ed250ab94729e4349b024a8a6e863cc598326c70a7e6f8ab94124a2fe2feab9ba7993a0bb99e5a45a49b0df14d57c3448e9275fd511a66a87081bea891233cd5151374a114703544da9aaf899aee8e8dd0151344508be1be4da9a6a86a9ba708354688f35dc6ea4e4e8478850af8afaae8e9b223a788afa7206891e9385f4ef21ea284d8e109395723cbf97d345392741a29c8494689debbad250487899abe6c8798689aa78827c47a8a2be5fd392757507692508f17b354ca9a24954d62c19e6a9a23b492a9a615c757c1de24abf96b2bec59b355c274d9a8e073c8f68c4358357cab9930d50e1156688f324abfa4ea894a6385a53f18e12e31ccf06e97d2747893e09727457cbf9251a6274d904653f2747d47413e6c86caea3944789713a10a25d3f26c14f4c45a450a7e6c8af85091953c2861e64faba6e84e55f28a9f93a17d2d2a7933119264479ca7089f812e4e8e6a284589f85355727e5dd4534c4e84e54f1a61be9fa6215728e5fc3749d0a691a72afa4fd3b24414d2448b13f2740851ed3f0a7ad22442d240916679ca7087289d12e2ae2aeb09450a2aaeb984e48102fe409ca3d9c2b484c49c872ad2a782444b9163943244093aabafa6f93653857c6714f1de4fc9711e27257c57cd90bb9b25f4afaea63811686935664ba829c8b14d11610d53ca72445d4c73cc0be93553c9718eba8a29166a9e224a24aa793f1de14d1453cc515255f4a70d115f4cc5f52531c9d294c5)))))))))))
(vacT 172)))))))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 163
(brp 124
(brp 103
(up (br 125
(br 97
(k 8 12 0x23ccd04d423d1d2d466aea545570b905a961474949da6087693d16d4540ad5445a9da4784f49ab325a42a46c8c51a68a85696d54416a6c91eb085b51505aaea152a89da5ca2222a5d41b23355153c16a7694d27a455590d917555cb4829a699428a8314b588f27c598ad5456d0d30cd464baa8a6a80b4a96569522d41222d4ad0b523ccd4745642da23d4b2b25a824c4888f2cccd152a280eea5a8a1614740d52eaa5adaa296a16a16a55c9358455c48aa28e855c48b025d54d09512229c5aa8a669ba04898152c614b28c55655116a16a0793154b51410e534479420f21511d4a290e151474952a42c28e95928a5aaea0b5254598254c8aae2445ecb689150422448a3a14d24444a8a5399a768a686142856d3545e84c8284b316ab69baa582a2a29ba22a2eaa2a9a4a81c49512228a538b51452a4cd3651b)
(br 117
(k 8 12 0x2ae5ca6a5340ba98aa698294819a2d5750d3ae62decdaae0ba97966c855342b23c824d9b29d612dc09f37cb50df05a9be5bc952dcc15a41912f62de52d65254c154410a1e4b7514e30df0629822d46fad2515294744d45a96f0668c116ab282a5415d49a9720ed5d45d4a59693045944a8254c14749aaa271a220d894d2545089914d14d2aeac8cd314b709515a334428222b7862aaeac94522c2b437d595d40df16ebe92a08d29c4984696e66aa25c8ac862ade5142da5656f28a05b8c55656f28a45b560cd5645bd3d18327a2fe6fa8acc8334b714e2b42542dccd2e55120515)
(br 167
(k 8 14 0x254b51622b408f254569be16a71ad2306a89450568b1454b48e31152a28d9452441ab72c6e9522c25ab1e5dccba3617aa886ead251487474023649952245511b24a95a2365a82d5692c4e1037cb55a4a88544c13b447cb0a2a11d1aab4848969544a288a945069a3a3b49a96a1453b423a5a9be54aea4385451d26a5145649aa2a0d31828e88a8ad15128a5a4545b90a947c9aa3a6f825ca93b5752545d4b48b497d2da2b4972c4b917518244428a6f8a29a6b091f0baa3644447ca9254588215692a21615347b2b418a8d8c111e047ad25d5610b48ce544d50d946cad17228a32267d1b2d49311b28a354588b90c096f28a8d88ea22304a922ccd)
(br 67
(k 9 16 0x312584ba8b097516abea2a0b39aab69750ba95276a8a0cf8fe2362e4bbaaeba8b391b51408f2eeab857d9f3065dd1b5d42ea5ba8a5a82eab09450c79972eea58b095160c286cd95f31e24d752a51b374718a882d48f172888cb88f0a29691752d25ab3eab8cd9db0cb88f72ccdb3eaf8ba94b0b532ec785399767d7746c5ccb49452ae0b52aebaaee5b9a62a20acb124a4b91c62b28dad21852eaacaae1755ccab96751455c2e450cd191eaf9731ab1ab5cc172b99570b49724a48dabecb8c63960568b572d4b65c0b552d8f2bed18962d255ca894514559c152b28a92e46ead255c2146ea8a12e11e6996abab36ed84a5850b95d42ea34cb945460c5c9675142da5e57515f1692eab6a362c25d4b494520c12ccd9a65ab3e6fa3a2ca2ae067d57474b92525a8e31baba8abaa2515310a5a3a05691b614b2a3a11b2ae2dab0a3a5a8d55a43749a8b39834755111d11d55c1aa5ba9a1771722da5aa965651b514e11750b515a6f85a9150b518f336ab88e8ed22acf91eb0817529d61564594ab969055d5976c34d9f5d46444496532e23d5147417555c9f951444ed2e408f385612ea2eaab8534ba96e23a5d4a911d2ce3462155730616727ecd9b30d367d61042b2eba94e6fa8a1512ea5dca292a2d2514b69772cc569aa161152504b69495d48a82becc8afa7eac9490a196132e8eaea5a85451d1155644556d2442be694b08b2aa28e8594c2a3a7085d4a884a975604cba3a6eaae16d2ea65d9f0b51722dc366ac96d32e59aee0a896d3b4564449be538b09522b25b4b560d4546ccd)
(br 187
(k 8 11 0x514b5182769152e446cba88da8a1450b4a8a48a366e8244b31722dc2d25d51b2865a8594ba8b56042dc4ba365a8bfaca5d569304e34741128d8d510606746c06b46c711826988329c17546c7708d8ee598832dc27e55d1105d4605575851d2825151b1450538a915a8a94128a8d9b24999a0b3a3a314106a299a5b812a54ad23646695a05b8b3254cd1b2024cb71064a99a2d54535434c5a8355450b54749f19a14b16aa28a69b2112564cd2cc3645a8ac85999752c2d4dd18a1662a45b83898a66a8a14552c55ca68c0945584cd4749346ce1)
(k 9 15 0x5a94b5b4514ed2e42c2a89450a597546cdd11128607f5d4b4a365a812a2d5692ea719821ba324608b50a89c646c950951ba2a44a48d9452d4910a596a2ea5145ed512d222c952e4df47446c5445fd4537c6a8dd14529618352caca365a9c21592a25a51d2da3b411d37cb914b2a211527ab691d5a48f5842cc5a5593543b4ba814e45ac21612fe5ed1d106a897537c6aa8a17b16ab685985d4b316a4a84557f2f653ab21752d42b2d2af68e85d57f0855eca58694a71752da5a8a960d4546ccd1110d517a454514ed2e43742d2514ba83f88d5651b2225a8718719756c4c105496630429612aac91e5d4b50951665c81e4458c15649e85a8c1254a737d1d0b528a1be458255690c1a965654546ce103da3611a47828a70a363549323a4f44096d5bc459751aa11923d1105b4bd91a2928c8e15651b2cc28a46c8b11b1824983051d22a5142cc4723ca9037d1d0b69da3325d460a3aab82a5610232b0ab23d9be8a91e11922d450a291d58422a5148d232aca365399a08da8a2b28a85149a96a2a4ed2e416f1aac897b4f452405b2c48f126aca2a1192cc5aa8a6682d4334d50b946d4527a7082b5570b51752e471a2222a2d4b495705491e2e57509f17225cd31166f82b425cb937c1beb497538cc10b52da37c514e30e30388ee6997527c34a63c63d612daa597502d4e1584a499a5649317528a3341c2548b51dc8b46d1d12d9f))))))
(br 160
(br 162
(br 141
(k 9 15 0x3dca59325d458410e5aaeab685a4b5b0a069aeebc95b2d65eccf9ab1bc2dcac9971a6bb94b1f42265ac56489ab653c6f0c2966a591abe82d45c8d606f44cbb82dcb51422e4f70af1a6a58fa0872ee60cb515e1972eea596606f1a652caf2848d5b4d517908f0b510a16a2daf210a674d329c5dcb08851611612faad8448cfab2cd8b610a5dc5dd5934c2f25c58f2ea19730d7752cb333405bb4ab096a2e2334ad9592ca1722d4508a95e4b08da16d52c52cac9428382c2214a916a538d117217b614296b696a1522d42244299a699660b730a5b4b096a19a21c619a6478ac84398553c5dca5ada50aea76829c5ecbb98f3065d56d0e1344b518f1772d6d78d792e2ea6995e06a97565d691851ee44d4f0c19135f4c2ab60674912bcd50d55d56d2842b65acb896d35454424e65cd55a4b89616bc19a698439195840d52bc548cd1c467c87113306c7adace8fa14632e2dabd96b5d42c25b59b3dc5f4c286988d3be23265daf5ad130b0b1e5dd4b2ccdd)
(k 9 14 0x7b8cd0b68dd2fab387ab3a3882bc619ba4c81ba579ee6585cd8316d07d11abe80f2395b733ebe869adabb8dd59cd50f50c9aa2326579ba3b4334768dd1352fa615350ded799b1cf5ccaf0a11ba0e22fa614b6b4a469ee179332e78478af16ec98b30b3afa166bc8af67cd3355130b30ceae69a84686999a0b50b55e4833b4b70c198f2bc24ed5863d3f15e4696a15e2dc47867d6b31e599670cd5e4d33541591733062dc79354b51520a59ca4685ab3ab68478b908f15e0af614b99832e423cb337c3322d4308d38f21b16acd0ada0f20f246869912ce9666a99a15e30c598cb1991326a9ba8cac20d33345a82d4429ba14626a5a9da65849cb509396a6e8c98b5b9e2d62cc57857986b385b8578b72845988f0b5142b6b36699aaba816a33a469a6b3818f2eeb39752d56d3541525b5673b404686d674ba96d2d433a469b27a834d8f30a0b334c07d23cd326a5aafa0d111e2ccb55b4d50a90548c296b4d459ca5adaba96a768a897513515234cb51511a66182ca5ac914d42d4d32bcdd44d07))
(br 114
(k 9 15 0x6b45696a8fadab48b6a7e2ea9381bd2b25a8de931375650ba8a33753503c9b12d2508544668912b4dd5b5111271ea8cade19f0ba92ea7a3e52c93816ab49ea83853cb6a322621a66194f16d14219a69a4e88ade0698b49c2cf8b4986b694f16d27a3345985a97512e56a4eb091e0e1594ba94b694bd96f2a25a42d45988c95a5acc30d33356d0ad2d22d450a9e1662845b4bea32ac850cb5ada4f40bd21cb55d4364564b52cc5d49e8cd2b527354286bb95916149c2545082f56d5645d53105456d245270b69352b4ba82d252dc35b4a13ad1138c2ea5dcf5262948ac8c319a191296be8cd0cd53c2ee66866b7a938ba8d51da1865d4bd19aacaca05a9aa50857c52c6f2d6cf9770518a5952b08a59aa469663221b23767156952cad0568b352c05695223cb512e34d750911b72be5d4b552c8702d25aaf2cd89705858347cbc97552ca330c34caf9833360f23643557b04396a2f5755642ea508b33dd2716f2be52c5e4599a6374cd5b51b)
(k 9 20 0x2e4142758d32f44c4899ba29e0bca3623d6549c2b422671828d1346c755b44d44448d96d1ac21d1f03587f10e3a895284b93b45eca193115205cd132d665c4bada6a81a73556d2fa8993152d3511b00c2cb9834fc939aa31e57cbb82cd772f2a5a364a51305859b2b4a914618321c790890f2284610871461e44b8f68d86a82a4a12f28da966187196f2527583366995f46c1c9284d50a146d2701e4d549c34cbd850b0a1e4bba36618eb5645b4ac8a184ba9e5dc95054a36564a790e2be4d51301ed1f46c888d549cb93b41c66594b24e5bcf52d405dd132ea8daca5b4dd08d8a19aa488ba9435643545dc8fa367085d54308f15a2fa17abaa525bd073d4b55a44fc938a7abe041a22438518b546cbd9ba4f41aa50cf50d54f56901772d6519660a35dca746ced06f81ec479728894301ed272e4d5059abe52c23c3d8152bc9271ec5e48f8b650cbb94e03d94b5b4bb95259b368d9da5a808766d1b11117b10a5dc18c2245b66d1b29ced1693d4d30a1ac228632265cce96a5ed1b375753341ba23d1101a659a2649d3d26ab08939692ea2da9a81992be5d4b6942b4a262c293a7a6a82cc65d435dca796d46cd912719a5b4222564899225d4e3063cbd9912b4ceada2eaa7a360af166ac94f0c32b21eea78aca4e489aa2360b919a489aa2da22630c214cd28cbd8eb5d45ccc28b397344c08719ad397d1aa419075b433a1728890724449c8990aac8888d51d6a7aca7688888897549c5f5134d459c354cd07195e899750cd2ce5f4b697550c5f5073d551)))
(br 110
(br 167
(k 8 13 0x1610971066f8594b6ade514810b38b396aa2921354544c08121604d0ac25346a98aa296d46c2f6355511752ce4c45d4a6b5e2326f8d55145443959f17519abd821d752d4354a897117135e508265811aa544c55151b5f40913542f6b39c6a88ba81ab2bc6ada9322a68285593d57535521019f484bdb0a3954d2cac0810ea18d9474191356d486189715ec0a9a90aea23ea8a36af80c5445651a6b797529a056a863156529a15e30cdaab218a1ab5d4a16a54d16a615213542a250ce50284af534c2a420df16ab38a1474e31650e55342ea314afb52605210538a1314baa3a8d80af44d4d0971a630d7546c44cd50cb0604af44c2d4f746c24e65d1b19650b5e15e16d284b09961612ead99931a66face29a5d44b8a6a3635444c2bcd51bcc551569)
(br 209
(k 9 16 0x44c714b0a0e18634c44ca953420c8996d11d1c2484152a6a2665824d7718613213ea6a268398a0b698a898a710637c4ca620e51512aeb28334709596954d0c322638535242ce85a8ab9692da544c31c249cc50cd24ea1872830d1126226289aca1ea394a19314f42ca584e5131544d0a6a22618a0c530ce54456d5bc4645ac4c96d44c29c30d2137c30c629190c50b6b365cd6b2c28999602a57d484b49420c344cc541d45204474146a8a9a4442bca885f54523a65857843a3a6f872a221211ca1452bc0de57aa2394a353417f484af0578d312c43a3a6f872a2235b3a22628a48472a9a55c17f5f5450d33d4df22250865cdf1210b5a426f890a9abea627185fca1ab212215eb6aa2069ad2544b08b5961464af1a53325c4b501a64a8851228980d15657310e6996d11ab4a264647d2bc34c938ac9131068c83455912723234d131acb56742d224e10e698b4922618b544ca1089822c792bcbbad60772ee5798662a8a2b207930c2bc6456944d4d1692fa0af34d1324e50d3d16a04a95e2d57d0bf9a60a699d34e619a62d493afa508204c331545484d50cd061aa2b28bd83356d5454d0d29a130260d610b0962183584b50668872c5a10d52bc3426656d30214d67cc1ac23eb3a1aa5340a7235a1132535850518a767c90983584c551459472870cbdaa22d51d0b599a6048ea420872c40a8ad64a8de578b50604f756c5445fd1330667d9d2e23e844d6d030cd335e9098356ca10ccad61836bcb6b02146334548a7544c55157d0314a30af18a898e15340a734d6d1c519b31428c61b5ec18d085886a94d3145fca130c688b68872d5130af00de6a9225781ecb595ed78b51f40972bcd528428c5a98a7ba8a095142314c316119b6ec908070c7d21dc5675615b4b5475690a6a2611f18aa6ada01dc951326198a2851d1692c22d21975f55b0d529ab69420b528c458af169029ab4afa60c776acc33154552d1b)
(br 181
(k 9 14 0x14d09946428c30c30cdf464619462a45a8a71325d57d59c2a444d070832da5198a14d5f53103357724eb485b49aa4e38489aa20bba32544f51c22ca4d49ea4e4c42fa909691214f5135bc2d22fa544b69460b69975f59b2e665a262a234c0a95d4a6b523489395120c1ee34d9d685210c30f708b314cb06849930cdf46545204032e5f4df2bd67306a28515671627aa3214d37c6585a8a6820c6991a389bebe832e28ca8a8a57a620a89be378578a89be418579a67aa420a30d78de5797516a65afaa29212be1a22223ead2899c6093a6aba893aa217d04698a2d43788d1061a4af1862d4d35a513093913186518469991650d20d3684a8932235672bc59cc19772d5195141229e82453d175122a6a2615e664c281bc34ca116a1420c25988b234bb95e2a21772845a9a661afaa2824e9e85457d514af1692fa5441862cd7d514d33d5213542d2a6859489aa28c834cbe866abe5d56d52430a3141912ccc28d289a9a908615af0a734c5341b4539a115ece8fa18130a2646146f6bccd84c91334cb30342518b1234538b65946998a17f7045fcd0b3a1515fd9b090afe5d4cf9a61a6604cb97106055b44cc199f2345d4cbaeed7afa0bf9612bcf72ea19d1aa5859b044d7f66cd78de0c344c5397534da10ce8a71752cc6f345695151b)
(k 9 15 0x8da3a3345cc8d94e20c38c6a91b2cc3961b34756911620cc1b8628a2c2236d99832cc45a961455bc718d528abd9432eaac9610e528c668f755cba94508d96622d4b5b59b0a291b3340b528a489c646d1d12d9f1452da47c2c4284a89434848f9ea2425a45151b2e616aa191f4741752b69094b38ca2a62438b781a60f6bdaea17b2354d485592da08d17f2eacb919485450a29515642a2ac9662d25ec6046957f2c25a8c185a966a2a3a444514ac96f3060d35642fe65d7d514a10d309f11aa584a88511a3796629a5d531484e3034d692fa60c3dcc18fa08d56c2354b0a591ab49420f626437966a28af8a8aca2d2d294516a242694b34751b2bc2da0d217d56cb497f2c2d096d5145156f20428a5a8508ba94d5642cd45484d5059a3a28426450a8a8d9861432c28e80c35b5352d47aaea0a91865197b044d651ea614e316546c915442368e889a9a1aa2a4368b506aa4e05a9aa6995144c2d4569513d5755f405d4a116a61ab249c16669a266a834aa8a3a8dabe9089393d2ea03147930ca30d52c25a8a944c2a42d4ba85aa264c854854b8a152ba8e22a234c628a953415b34c469421a6b88c512718aac9aabe81065b4a12d4584ba91b1522da34c54a265981a4baa265dcc50354d3284584b503c8812845a98a61a96a2801e4a15d4bd98608f90eac96a909513542d44752146c314538b39612d41512c289a8a408a88898a3514d55cc2262d47aaea0c32625197b54446c9e861462a26159354c353521018a6a9426181f4c52a42da658899aa302838b8a365aa8aa582368eaea1225d498aa20a31526288391b113354b506a8a3284488408d52da5a986a282d4cb0a916a5685aac20b537c65a8a15f2a24391346c17549cb53542c25a8ad0ba94259cd50d346cc34857d76ced))))
(br 140
(br 114
(k 9 14 0x174bd99a565691695242b244ce315a19a44cac91ea88314af16937a226c09770d1979304236d1979315591f423c0d568d6944c2d653d81544ad1131c63542d4161604e31aabc86aa9eac97ab280cd302cead68994f03557d53c23d1354430c5854f565150245131c2b7811ec09ee1eebe8f555ca5a6a1593063e8598579aa16144cc196768459cb75ac1592cce10a32b23dcaf37c2bc5b8598df196b5957604a797926430c5795215205b1eab587d2ae4c81b4cb236ce98a0af0992cc2bca11f45ac564af16b2dc8d3557d16b0bc98a2d65e4b346c2cc5785791a6f85ac950bbad63c88d354cd5141beb79570c09be2fe6257952c1425fd6909f95702d4a13548d82bd8f38657ce35a59d68c30434265cc155c88af2ac860cc4a361893028da9e37c306618cd34c53a26cd8a11133542d4e368c33e5ed1b27e19aabad6ce85acaf99a8f8224cd16a0f61bc468af1866f81a666aaeb5966a48578a795a11f2b5610d32de0c129c568da33634d4923c112598578a319a569aa2d615e18236af271aa2050afe2346695e06d2841b45799ad884388d08f3341b4ab96a15e50b3a1832d4668b5966b085186d15e1671775e4b595e508d088d334d55156d)
(br 111
(br 142
(k 7 12 0x23d8505a9590b552d611a53625e56f0584b552ce30b696a94b0209516f23c3696712a718b93d4c1047b0a6698911e594a78b95bccc8346bf989714305a54a4b096ab482e438c5c92ab280ea5c8b497b38cc13d466aa21520f75e4ac8b29670ac96738c68b3abf847ac25a80f634c41af20955e4ce8d61064794e0c323cb333545)
(k 9 14 0x254a746cb6b0a53c29e6184683c94f2b4cd05a5592bc15ab699aa88b48ad050abe17b1692f6469422ccaf56466a426a806f296508be9664686d2bc5c82ccaf05788d10ea5ada5a8418418ee95e23d610439a61a63e88308723c2d421da308715e5888f3423a8dba9a20d615e453421cb106993f21ca78af5856729c2d6b9820c469ee46c69b3e30c1a60ea5c8b99aab095e5999aa282c4162469c22e423c27c479aa29c1a6478468b5354b317310e2bcb93356d0b08d547c2ae6aac22bc5a8bd8b93551f5b447ccd0e10b4ada5fcd55341aa5084b97229a16a5a51b1aabfa3e5782d255cd52845c986d1ab22ce2ce5854d0b306f15e508b93545a829c10e53962b382e44aac22c4b33345cc59c5aac21bc2c4b58b996b2cc29ab5ace5785356721c8d5142f6a8afa5b4b917b0a15a4d528a32663c5f56758429a18f534beace0ad5a57f2bc286be88f9675b4b925c33416725466afa5b4b90952da2d22c54d284d30ad0be9995a4c094228617d2f6509aa584830cd17d14d5a4b10a695a5b4beac247abea7a2a0385912962bc5cada5a94f157034c7b95f15e5aada534e116f53d1508d07b8af2c2b696a14b2d4d55153505442e5815949a95a053cd323d6f33419a19adead217257c57a2a0830af2355948411f3354f0c1172335595457d05e4af16e2965088f354162cf9c609511e2cc4f9aa15a9499a19aa88699511828aa9a0aba526694b129036ab21c63554d3044a44fcbeaae1aa4a54d3356916f1728a8608d50418af2e42bcd5335515b40b515e21d9d2342c4a5ada14215e1320de2343e95e589223554d0b316252ccd514f5))
(k 9 16 0x2b2a29292861692d4908cd12155c3354d5e42522e44799a2d28982f57d28a90ad65b8b58b594f091242dc9355f468ca18b6ad65c9822da2265986c54d16753c59cb6ad6578a78c3047986ab8296bf95711e61889ad61592ce5dd7d2da12a23c50a9aa7ad2608bd94f0644771065dd6b1430d35dd4f0ab83ca9a4a8ad11e61ad22ee53c047254b330cbca8a6684c89516b2bc608a7841ad656822c4caf25ad7d0a797933545484d53d419d2d5451454744742b2514d567414b55d6d022660cd51f448a8a28a7ab3a474b568c03e96e2da2345f4468b559ca68584be91a19d30a5f499535212bc5c9aaa281aaa28544d54845a95e0b559c0d5594bd484d31210b6a26a89827aad6052d6d29aa281bd1f54d3041291f5452d513354564bd14516a8e85885ea422ae50cb502d65ea42b296d04a8ac8fabeaa24d429c578899770da0ea2843e86d2bcafad2a69827aaf271815aaba3a3542da9a80b091ebc9eeab851a868eb020b555cb0816ab0af253c8f0a7861a5262830cb33554d3341866a8b7052ccb31434412a5b4d15f4b696111ab594f59cac9aa578bb8af0995f430c45a9a17d29a5b4d105994d2c2b3ad66a91d28c0b75e54d1ea234910d50b396e0d2ad6b38468a152cd55b455d1d2d45e429c29d6b029c79584b52dc30c22c6185b96a52cc546c1615acb50a58af1e4c3354cd5142c24a8519aa05acb32d4296cc9426aada2da3345b4b503151b5f4b6a9eac81726a83dcb3ad646afa0b72d42ced891a2962d6b39aab68b58b58b329e8d8d5335450d304a9462bc2bc833441320515592bcab8f2509aa1428d82364a8d528cd168c2c24789f8d3354322bb8598a15b51b17f0ceb2660d615156b11b0284af354142344af18a8dad21c15f54553d4d454e1)))
(br 105
(br 180
(br 167
(k 8 13 0xb08b947416a2ea53421ce370cb797d64c38ab09456cd79474728538a1021545284810b3ac22844297206697d2dab08852e48f454df11d05e9428a8e518a0c50c54557d02f4a1454728c553411e5e8d797925462a3a348728bd0bd2ea8e8c56845d45a8c505c91e2ea5086198a8a85885a8539627288998aa2ada8d86d4bd30a0bb942314af1863354d0a118a2e42fe5acaf16a16d29ad196130d135142424b8b395e0618af5fcc9ab24842fa578bd5342eac792117a5357710a508c5454d5)
(br 188
(k 8 11 0x14917ab68bb818a9499a30d6d05b4a7394628d544d4d0b684899a838594bd091182182284bd5f5213d417d2d412967d6b13e5fcc335403ea9a509ea33e538428d518a2ee2deb999a94a0e19752c35e3ea2618614e899ca22662a36a28538c528a429752c25c85a8f54a416acf85aa2616a6191e24e1213d46694e2852911e2de9391eab9611c65a96e44419124208f28453a2621cb72d462a360b52542545aa423340b95d57321c5fc12abf8d6d984384196d2d47a8cd67c09516aba9612e4c337d1d)
(k 9 15 0x16f2fa8e96123c948b082853d5fc142b694508997763d7f454ab9aa1ca3548e94d4444f42e462a3a19aa28538b516f0b55142d5296e4bb9ea83828a5092a454284d517a3142262c4c53951b0839ea4540af13e8d9c68e8be86aa2a043a528391147441d4520c23a718a705b11d1ea939130f524c8f08724ea1823c5bd570c88968d911474a12dc1aa58447a2a08f172ab844c8f18a838718a108733a478c546d1d0d508f18a8d829d9d18a355075156d0b698a2844783d48f172608d08534a117a2e45aada13d14d564a12220952bd1318abf890aae6a83e84a94e1aa2f45a9420a723c2de9e94d0b551453529284f50a712662a0e047a2a2f41dc4b8a290e6a9423141f42265649711e629ca8d986d185c84586f2cc0963384547920c29a408b15b49e88520e5fc4b1ac19a3d46303d46d0d54f44b28412a3782042d4b12844b0bd97f38c5bcbd94e5cc631ad9d0429610de3585646b1061bc4b14d11d52c6cc5ca7a335b12cc2da0c7b66e1997514c0a2a445672bc4f441cc994d2e6a28535152427a83d4b511d22a5c88a93d11538435472915514454909ea50b8211e2b25cca704aa3a7183548aa8a2d4214589c22427a942ce819b5b4cb981454e11592e66686055f3265ccb78afb36336cf9eaa18888b6823ce116aa29814556721c3542d48f03544a92e4797214508f2d51503e93d29aac94b3542fe5d5152427a942619be0d514d4549e9c21773348a84f4c2a5233e5dd7d484f505d5292de7a88d8d54545ccbf8508c50e0b3e53b5232264d755340b3584b797d1f433410a7a9821c25b94e9ea262fa08f3042bc214a11720b74848f1666aa7a9385fcc297344c3dc1ea83834a4a8c51662d46f355132eabe8588f717f44d4d0b91b237c166839ca4540488fa7a84a9be5782547d1425b8b9089927214b09666aa7a0359aa23c23ca767435ee1966314cd5156b)))
(br 165
(k 9 15 0x11b2846281427a93118aab91b1dc0ce55cd52223585b4d50b51aa6c82fa609452845a9ea47846d5911b59411e8a97d46c6aab24d4b2baa08f21c57906098b12585070873046aada033b4e0968d8ee0628ce55cd52223587a851489b5e5b4d52221ca8d91e61b460b94c4b38b78514b519ad89661071ac3d4830b928a38c8397f4c46ccb304a5453547a8cd59caf0838d623c3d41ea5a8b923dc11070831c6cb81ad9f23d310d519a3d56721c2fe9896707a9422da5f44c4d096d474b923cc337c19a6285088b38c30c2cd7f16a0c328459828545197564bbaae16a3157f484d50b69422d4b08d5089afe55ce34442842d487043942619be07714525c5b51d0c895b27c4396d1452da5647730ca10770c625c1423387f0a916a3b9866286143bebb9975b5b307766cb346ced02ae5fc265075f4f506f99a166354ed51521047a9a13e2cc2d42422d46b30c8f35423c1ca54490afa5349941d130122719ca5456d2ca0509ca304e318aa683656d4d5110668bb8c13154d0cd18665d210baa9a948394668ed16ae28cb95b4a431476862876942618b55dd4546d79)
(br 190
(br 181
(k 8 14 0x1ea1752d4628618af2ee66a8a0d52d43559f27a4c4a883d41e57135434ecfa0ea2a260b69753345d5133b444cba9ca0c33942c5750c5166668d799d08607f14e729620b5162728de89a8a8d82625ea7a5145a83424cb825e461aee0cfaee234234bb966578dea281bd4544c939aa24e1666685e8d518214e6685a8c11aa48a260df182354a130ced08d0684995d4bd0c10608cd545e914559c3226f943605b91813266f4bd82dc9517229d5133ed182ea71aca20e5d5455dcf54842da284df2ee166284d51132ea8d8c09a12da5d42ded497544c8f113182514534a8a362420b31bcbba8a6ab5e1c22f65bd770a6b022f65d55153d4302bcdf514bb96159d15)
(br 97
(k 7 11 0xa11573d545242544ba96116169cb895968c9a8b7a2a5457f2ae6a8ab85a8f2334f51aaa28ad9510815ecbba421595bc5aa2629acfa8a2b257ca8a42d182d454a8a2a290af283829abc9222a46085157911e728564a2a2a1594842ea388d5514ed2843025e4ac8bc8992c54508f23a1595dc47a8a7698a8d8354af06a95e3585b4b523c46c0da2d4ba9da3d46aa421aa2ea5649a91e8a94207aa7a9084a84796a8e848458b82585152e4df)
(br 73
(k 6 11 0x839614842b28aaf651439459cb518a395071aa534484aca36a29515e42ea5ec8a982193514ba8ba943326bd9aa10e2f6ac8cd46d4f)
(br 205
(k 8 14 0x5158106a95e236485770479aa46d135945fd592c20b32c455cb3ac22b290951262346a2afe5bc4185fc6f67c585672bc12929c7196223c50cb3ac268c8737c23a484b0aa20898de6a97729a0de2debb853862b8265cb141c44ccf8acaee8da8abc85a84790e2c266859cab9a321c3545baee7a8b085fcb314ebba361573465d460455d752a2b090e1820b314e388ba9328d87191b2dd7747450c284479aa0a75151b49c16e908514b75341422cd2128a5bcd51452a25842c2baaee5bd1b44ced)
(k 9 13 0x65ced86697926226276b3e49c1611eaba96f2a28aa9e32e59c57cb38b30decf846ca292e12ecf812ea1a2a41a9e2ee67ced5ec06b5fccb8c093159caf11d262cf8354b367cbba4249c2c25ba261616bd1b3b5ab0a89812bc55d9f161236236628a153c53c53d1b2262ca5357711329eb09da28a24e53cbbb2e11b53ca696144c0df20ecfaae585295e5931270b937c15e4ca0e0a148493913354284b71431be41c949135bc49ca88b2a427183e96f0b6a9e5bca108993e2bcc546da31972ce11e46c5d59753cbb82ee44d7f1452eeb7af215749c899613b42f26f96114514e31450a36a7b261972fe5788f0b0a2649ced6ac55cb082b643aae44cb096e2f68d82ae5b9075cd7902ea3888f29abda36a78cb85bca711ed585bdab0ac94d4c57b2bca79befd8c628a58420ea290e2c246d270838d52b2a28cf9595bc4b07a8e555c2365791326aa882262bcbbafe6a8508a911329c3dc5451333e4ca0e1135b444c5797733e4c8a746d455e42e6359312f20f2106368cd1570de16616a354a112e2e55967c4b11e20e1752ae25b2e29c29c718baa622e6bc8c615f604a894523c0c097557cab8e523c6b0ac8e52845c896cf90e6f89091b03549f1dc4b80b7564baa3a8d8ac8832c25d5215dc4b0bbaae58450cc99972b65dd750a29c628655cb091e8e83242eaac9422cc53a3a8d90e2ae10e23c23d2150c5645a94514e8da4e08f2dca88264bbaea584d50ba951474284598a74845fd4546d133b5cb)))))
(br 185
(k 8 15 0x106538a114d2ea2851d08a90e6f8c505346689173cb7af253a2622c438534a111d18a5388b30d070e51662d44d49eaae0e52ea9884f4c88a15b4ac98605a9beb6a2a49c29c62861a0e89ade16a1612b2578c32da6f830da32d619abca0ea29021451b2898186baa2226a53468c2d5590f55e54544c14d30cd90bf96b5b4b509e95e56545454a117515e186a291531416b514af2ee49cb33540f55d4186baa3aab83b5130a6975284629aa06299a3dda305399a0d52854d5e45356b41d454a41827a8594b096d41cab93116d27a61b46022d07514cd055c85122a88cd28a8eaf227a0835151505a97928a31a3a01ad755e5450b0a8a8a95e0d625cc337c4d49e91506a8df334614ba9714f5455acb9)
(k 9 15 0x23d592c22c28a9350b7a26485651852f6418439272265b88a93f0cd55d6d071ac217523cbd97f354a1816a5eccd1755b51502d4e35d4b6a3a30a64433e64457a2a33581043942314668af5d54d46d4f0f50e5182ba95144c70a9a1755446c92147423aab8ac8cfa3a439272424584a4f526a28641c4787a8b09c65b86c8ab821ca15d4b720eb6a3a5a8484d529a16d4751b286a7af212e2ea0d633e5ece367446c909662a22ccc0a9a4f42e51d2da1c6c08d6bf8a892133ecb81aa7aa425b48aace57829ac09c227a4555915113d2a2605213d41212a232e23ca8b36bc85d59711e5bd432e471a3a4382ea544b90b6aea5097b16120c2e45a91e8a8b294d4841792e47188f16aba847af68ea9e6f827d6d29e23c02d52946d6d21cb305b8b3354f50baa3638c5989484791b28471866ccf8b546c479664389095153d1d0b709e965444a696123c166b08baa9a08f3946285b4b55d4b7a528d8b086296546c16a284d51b946cb0aea908719610b332e16661462b368daa28983056f0a49593464785e8a938d11021ca12d428416c8f2dcd50508b54751b49ced0af16a23c3d423cc097b2da8a8b52e4264478ed1aa41cc5129053cb69da2f51b5349e84a57522a2da5651d05b57522a6aa7a2c8b7915242d189096217f3546f90718155d35284c308aa9a4d42425783581aabaa4257b3e7a82eaa6a2a2ea5352153c0e0b22cf92107aa522e47196f4f49aaea1215349a85346ca362e4b0a2ac088a8bc989302db96f54513023d9d2f25d53524211e9ea4e1ca3863651524e27a4a57511527a9f85349a9624f5575b56b)))))
(br 100
(k 9 15 0x6594d51429c1132b25a94f28a8e8fa8d82e4a2a2a28a2e57908a972514b0a9e758a68ac86c5670a7142cea8a46c47c508be92e14f2b4429065ca2a05b94ebc821ca715111f2c2468b725c2f23265851f18c59d3f20cb90ad12a21c2d45baf28da3a6f87a82363e8584b75e4b50b28baace284c153c21421495167234564bc9672dcdf474e30ba8cd3b455ca8a6a0df4556f05b99a4d411153d152427582d420cbc9433351d17530a2eaa1a422da0ba916a7a8617d2da4bace29e21c475671425f483454df2e41752a289a6a14f21cbd84b8a79be584a196a08737c5a5a30b38a15a459d5153cc1474e301423354f37d150c11b20fa33460432c5aaea11621d4f50c2145a8438cd50d7937d1d0438548cd2cc4ba260b32a44b8b55d42cd2105995230466b02b08668c10b32d55905e45992aba96518aa8a3a76a36af8a295115128a8a8668544b923e5151d37c1312be3151315e5a865ca2a6247c4746695e6fb4614626a514b08a2a42408544eb0ad0c116a25ccb15228d131610544ad146b39be8e9c613e1355d44596a5c83151308998aa2830aa29512c2628234b52a2334549668ea3676846d45222054951175304ed44ca2a6abca9602398a688ed0284ed5345851d2dc15216a2a46d2ea08516a7698a898688146b090a76a3a658b391d37c5d4a884d5130759be56489a2ab7859cdf029ced534097314ed32d135148102d53528abc85b85d4ad08988725ccb2d4ed045806322c955442865e57530a5a459d453345d47b96a4382c2469752d4af4741d62d6a191f5449a945454df2e573)
(br 165
(br 90
(k 9 17 0x48498afa5d4f52da11a3548d97519a2fe65cc19755b54526a0e2afa514b6b321815b4988b0a3e43862444569644bf8564c4972b996d6951d058545262b68b68b685856d514b31574c48d08fac25b41135856d514a90991212048897504098616130ccb4a41295d44599641cb90ac961334a28b29752da514c346cc516d0b6a26ba9454d446cb3898ada23a2c2b38aba624684748fac25b45b4b0a8a548172458ee28c20c45822ca312e6199611683811c3b9868d98a1652daa28475890b9186c08c55d53576ced11526a16d314cd0b69075149a84791b1068a9c22d22d2d78b69425842da584e13151d055d1d37c839114c44747a88e91b3843848eb5e11d2a4474e10aba8a9a94223a5b51f0b794555c22ca297d2de839114c4871452ca18ab08c511e3555925211e8e93126aea8ac8484728ee628aca62dd89a9451a51ea629315b4252ab91b47cc305bc8f1aa26ab296928a838ac9450c559417f455595b51b169444b0a260e12e46a8b08b911f355c30b68b926a3557f09098ab0ade2c27187091f0b0a2a514c546caf68c1c28f96d0df23623eb690e3143845c8d13022da234604b697d3848f55c11d2a462aca908236d2975474054aea3155f47470ac29483ad1d03646fade38c5ca3ab6a621da3ac41c6f82ea8d9da3f8d50d52ae37c83859a3646ada2fe5845f42bd6d46c838bf9071812d2e0859ac28e9c216146c2ea61812c7941c584b6a36768eb3154511d2ee6042fe6f95720eb685bc71ada0af38d1d5d4196ba8df2ae16d60507515356c41075bc71ada5f419a3d4acaca909111131753d5291b11aa334236629da0659eaba8d50d52ea8dadaa2857cb682da659daba8394608599aab68cc9452de76a0e899114d579)
(k 8 12 0x14d484d514d4d48d9b22a4628364579aa2b428c6588f0d522c354af53418aa28b494d2da8e8ac88f183322a6a2a8d9c214d5142a4b91213549a84d4d5364364a286a99955c35423c8e8d55154d068d694545a423cc51aaa2a3670b621292da7a818a8d8f55b545072975354839114d42ea608e50e11ca365450e51ea1c2438394629c23d59f0d51ca57916182364c35357902f6aca9a4d407b1065b4b395e46a8a6a838d310b3514e50af011e60a7a5652157c709352da7a9be2522da9a8948c517223a9a84d4b923627a4a4eb0b6a7a4a430251a6a89894a3a54aea0c55645c53d0604c33154d48410a5986a97214d28c83869d5b2f25b51b2a407730c5ca363ac0d296d2ea3ca26348459865198aa2834a644eb5349e93528a2be15f26a7192e51427a548b7a6a514514c528c1aa518912cd13394ed))
(k 9 14 0x37d6506182cc871130c130c7a91e46d595d41752aebe889ac2c0aca76a420bc8b344c0dc95a54986157174811be2ddb92a575334b38314205795d5135b4ed02b59f16b18915a36abab3ebead20bcaeab493f5b4f54a446c898d50568b327e6688d8b344cd91160598a1354b0ada5f4a1850cb0afa1825842bc899aab6b460d1ada5f57f34e5854f5642fa6f85c8b7355214545d416ed9a365bc5c8889750c10a19825d4df5f45d4189235a310a6f9720695895a4ba9be50ce317d17d734a785d4ed1be5b85d4e31691626f8d95b45d4d146d5917d27e38c189694b29b21795b45bad28da920c7ade8a9210df5a415e6f8e31d6ba8ba8455992d21beba91e1963222dced1c28d90e1a21a28d8ba867c871866f8e123d575842fe704bc8c48c12f2d281be3adb35e5755a41be909690b915e3ac66cc799f1be3ac870366c7b72bc87598f33ed8aaebaac21892ae304b0ad210e0ad1b45a4a15e5755b5294745f4c88589132d6b7830c75ada2da4759f01296ccb5a0e61ada3628eaeaab85bcab9a539423c29e5acbc982b0860aae4458103b4b91c6c085694f166b085b4c15e57549d35)))))))))
(vacT 103))
(vacT 124))
(vacT 163)))))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 163
(brp 124
(vacF 124)
(brp 136
(brp 103
(vacF 103)
(brp 119
(up (br 165
(br 152
(k 8 12 0x1a63245a8bd30c1e43f541192b69590558c314a2f4fd5a40e15b4baa2a4f47685b51516d4f47698e1bf30cd69be182768729151b2c385a46c9ca3b57f5b40c32ea619691b2bf9cab6915564ab6641867e8baaf60619726faea7e9423243145e85e4c322c1863145e4b89a67e9423255706954d3955906f942b4a5219d45468d351da1b930cbaa7a192336684a11c72ac2846483f4a119243837ed0b8e55b721861151ca61b8637e2bc2847daee529c21411da508fb192c1adab781967e97a3b42f4e50bd1da698c90504d32f4768c927c32c2d2c79be032d6d29a6f941394af2ace3)
(br 172
(k 8 14 0x2ee55c2acd916a02ac7b5a460d072445ecc116a578cc9c217f16a3056930c2bc61a9a06a94257816a5183445a95d675692bc7590e1795b4ae8284cb18aa685b58331e0e15357b16a33a1a3674df16a50433a5fdb5252aead2579562ba5b42e6d29691694dd4d191534ae96d16d15657ad23ad9d16adf828cab5e45f0b4ada5742ac675691a655d4d22c17f18ab694d5a475aa2619ca1ca31cb28b50bdaa22d4284558b5574b9094baa284ad82ea5298231455ce5534c33b405ecab306384c55b4a69861913a42d250b32ae8584bd1a635417a5fcd30bd354c33ed15)
(k 9 14 0x584544ab3945aaba0d9186628618bd8bc89bb7eb48d92a20c55848b2ace55342c25a85842ad3f20e5aaca9e8594ae9562ba07927cd906194672a9a9a812ad28e54a4594664302694d091294aba9a819d1426953557472a520c718a1ca619469ba9abb81caae863a827e91504eaba3642de658c73f45bcb515d2ea7da6a2f207e99263b6a1821752846a4c93f472a52a6863827d79674ae8332ae8c3274ad0ba96f1f421ccb18627d752ca1be2de65a6a36a0cb2745c8c75d5515e4fd03e97207d644bcade0e15846387d0c318e74a7a5a85846396a0a6aea574b2992192a89fa16a18694810e5a95115a648bd31d353ed813ac1155ecb90af314518c90a10fb2e4648f21ca072b3ab0a9a1aa394b4835462b3a5e55141c18e2755d0d5345152ac20e9a9512d217a2ee2deb49967282bcc391e2ba50a2a4386aafe61cb7b3a187534c5306d094d2d25fcb7af22b62bab49150609154d5991352d2b79421f656c1c28a8e54d41aaad9152eeae9690b4af25fcc3a9adf85e4cc96156c2ba6aad22d258472a9a2d2625157545d4b4835541062ac2a69fa0cc9729a82a561535156a41aac18bd0ce9792ac699ca05498a395615343065c872b722f6cc87098318329a62ad28aaa2618595510832debc831d5d15d2b5350b7aea282729152840d11927e9155bc1868aac20d11823d8c3021d75151594fd3241ecbd31cfb3ad6d)))
(br 158
(k 8 15 0xe92860e92dd6509d16e1d250cc72c43649f19916f15e0af2fe15e5bb3274943454304664cba2a0ab16eb7a7eaeab21d60dcb22625754fc1955bd612b28aa3a17b2de8a82d5152bc0c496a365754fc5bcbd823d7b1592d4751168aa3a05ed152e55903025a90e6653f16f45421d431868eae64c4d30548bd4749885e9d60c156461830cc10c3644564af96a6380f2e6991474d55ec1a24d8344b6ac21a6ac9861862f430cd13ad6f0355152623849b19130e31c664b7b36534d116a2746a8e12dc2f4a686089d34c304d51c2d49861862dc2dc61ac21822d45e98e75aae0345612d58105598234d310364bd29ceb4fc2dc13ab69821812d4e10b117a16a304c30e10c117a6396e75aba7d80e931c6c8b92d4eb031cb53ad595041864e8ce8e95bd37)
(br 116
(k 8 12 0xa782bd3f57c16a70ad2057a7e5a85e8564ca96a43a4ea085489d5342b415eaf8b79271863ad4157406199353d694dd4d39454453c0d32d454a8231d275d4186534fb02e53f56541574ed072b321412d57501b25dcfb5d4bd29aab8324324bd53d51070aee175654bb9d614f3ad5f02e463b2a5dceb5055d4d406d49d564d50488d5ab24e98eae802ad93664b7ad230d5d564d30c18ab10e57cb929a18115a2747b2dc29a568b530cc71b27593105d4c390e638639562ba2b45a98605198631d5d13a6aa9e7d811ac0a9a2921912b5ad1930e131c70c2857b1bb5a4c35354f4dd15)
(br 172
(k 9 14 0xaf3044dc1775a537294d90b993713f505750698fb5d49b9820c334c53537282a882e4638b550434cfb574ed0a52ca31450469834cdab0a5eaba2be3148c93a13f32c2de9f93134c2624fcd32f45a4c515b0afade9f84fd5f0eb27ea08fb5d416f5e53f326ae9a25a84fcab050c5194a33a5a956a0823cb534cd94745046156d0438a52b64fcb50d30ab9422d4fb26e60aea0645e5694cc82f2afa7e5a5752d441c14abca3213f2ac5e421c61a0e698b69f648aa20a35042acd33651d0bca7e5a44fc588b513f0ab26c439722bc674a1ad2698508675692ee3c85bcc1ad247857cbbb0a9f870433257b3a9f96a2d230a6753f2ee6ca821221a62d46c869ad2448af9770a1094b0ad2986644b498215609b3645a8a310e5ca7e7daba6a87586188706fada14d24c5885b56f21caf16d2ba534c35a41564488757cd305a8488b12ac5ed753b434cba8b7ad21aa14a41cab1a6a8ada0eb284a1abaa08db8bb95105dd6f675695b417a2dd771861866082de0fa94b3a57ad2aea320c3534b28a6ad29b9ca0474d52dc6384f9be0d50df18e708af574332aea3a47b8232a5754318a04391e284b51622f46285ed5d0df2ac439720a12865a95e0795ec638b6b325bc30cc5286b982bcd50578c3354574ab6645fcb695d5bd6934c055abeae97229e628618bd96918e628638b92f4d306394614d2945bcba95d17a5c9566c8b48ab08731c1566457b09355c2dc6997a21c34e60cdf32221c13e2dcdf10eafaba5c85b9830b527c5b9be16a2c4d318eaf8698b52f42de5a97b2ea31c5a42dc7916a6f95616a5a4874740de584a318e23c28cbd1832e663c8730cd53ed15)
(br 186
(br 88
(k 8 14 0xb095d47414d03eaf2675353f4eb0b09d64fc3229f863a9a6155d474045a527e9d62f22c25a8a91428e831d3529293ae6022c509d6949fa2c216a6a8e347569324284628454ab0a129a618874740c13b54926a9389f90722aaf9310fd22a3945b410e6390e26c448c54a421ce33f5311611c63551d24eb49a60bd1928e835475aba179344b48c90529922d2449aa8e85e51d29e7696a0688bd35433ab09121e539a674d5295690d523a5dd3f05098e38ceb1694c4fd0354b52945a4508d35b430c08738d6d17a69a6272a8219929250832abda9ab4a6e1524545b8d31820638fd37d150a694937c0f663ad25288a94d13a61a9e0b931c6087e94d34c5ea620b494f22c4d8b7324534548b514a055972c8a2a68814263a622e4284b4a2a698bb81465cb228a826d615a4d547405b972274a094d03aaba5a5293f42ba27d6f04e94263a3a648bd12913611529a06b60d1d21cc716930cd13acfb)
(br 74
(k 8 14 0xae9a22f51d19d2f26545754f19d16e31c31d4d27e16e7593a27e5aaf20b718e4e8a92851d05e8c33ac6645096102dc5e9d65349d0274eb584b55e51d5cc1612d4584a9475693242f2b483445c8c94fc3f4a50d51a2b4a4e04fad22f4fd0ce961344a903c9aa2e454942152648c896133a5e42dcdf2d51d0c91b23953150417a3b55129a0c9544a698a0c91825a5515e5371150324b71865c8322ae951324c74d4354294ab0ed17a3542f46a8ed29a2947b1152acc70a69a213a304d530d4f0649be17a3f4a69b29882dc13a5447b0870bd1ecb731c0af9d64eade2e40eb2dcc2aba2a43ad512d2639be648454bc9775743254d3442a2e18b4912294d5474fb)
(k 9 15 0x19d2f5691912f2aea3a1653127e8ae94d53c3aca68a69855745ad3f4742d45e94d05ab623ad1d5cc2f25dccc961028527524d50eb4a4fd0428a9584cca3ab499224e1b96c51d196284c917a1925589f9722d463abe4c43545e8e505e9fa9892705496a2c25e8d54756934c31c2f4769521722ba9a8939da4c44c4b49611611992d2284cb674c196b1ac47977262da868864ade2e427ecc9692f26a8fa8e96a1aa186698508bd098adab49561da5742eeae8fa4c4b53942d4d51c6ce8c70a16bc6983945e9422a41aa8e9b52c2448639b51270e353d992956903446496b2ac65a4e9f818eb697a2c25a869c5b8a131cc93ac156618d31692f5313f5410d51861ec638304b4b26bca6e15215222a5a4c311531d4f16a161454a6a3a30e5acbb8455a72d68e82f45a8b95ad3134c156a782945a9a22d264a3a6f8187524a11728a8619690b937c1124e89b14a284c753c5dc8a83e8b55a51d3543441fa4749d17a0c33f52904e96a2945a461dab1812dac19fa30e5dc545831428e98e649d67d81312d2c391e6189f9aa11e27e5a45e9aa4c5d507d2625b8b48bcaa20a89613553f2d29385a8d11911f4614b491e16a345791b28e85a4a553c3f472a625585e82d4cb1c6768659ca08752453c8e9995a41562f47d1722d25e51d4fcd528414a53453515061d7722a618b4a9a5054f03291530ceb0619d62948a94d474d10638f627c22a5354f2acd91690ab0b921d150ab17a1425a5293043228a9771912d2528454a10b4a92d488a969544c353c0b51e56905ccb6aa2585152e422a5dca8b125a489474d53ec1428a8284a8a2a504bd0ca90e60c544a097a7e8509931935a54d4dca3)))
(br 193
(br 74
(k 8 12 0x53d512621f63ac3647287d9d6b493f5345e436541107060a9e9b85289b14d31c759923ed514d418e584c918a2c21613846fad25a89f98129a664b08af30a6a8c516ab49fa0c96743247da6a1693ec2d2214d54645843ac9d325955451d08eac208d2d2a68a6aee14d3154f4dc534a89f68a83446fa3a0c0b3635416a37cab1d631d1d57cc9064a7e5a41a231c1466a9423245ab5e8ea820e1474728394e10c118631c2ace549c18e708e31a28eaf205e4993f5270c70b5344274e3475af4641875dcca9d60b91aa4d8438a331c454ab06ab9a0c1285a130d4f1851791723a86a9426642e46a916063992759155451d3ed5d)
(k 9 15 0x29a0b08ab3f5412329383249887581d642b2a3946aa821ca3ed315b4fd01f6ca9d67e8e55342946282f444b2a614d50c52a43266f85784fc6fa92449aa5aa3ab483ac8516a32a6151d04d4eb3f46a8508c713f2751d0c7075ad22f29fa3a53cb557c0d56cccaa7e16a15638c638c949c75b5e67423a3acb51ca50a8224e4d437c4e8b54751906a8df474618c107e8b52dc6882dcb913a2d4df01acb521c3d98e759f6ae8a79811691995751d14f0a930c274b498e2dc53c5b9aa16918e4385589b53c759be7d9374543b47288e82da6191d5a45c8f60b6b0e618fd2a2449aa0d50675493553f043a922f595355691b28e9350af0d52b65851d1d62e55d2d45a45a4a88b495e4fd1d26215d0d516a6156947432c6ca62e382d4d108e93516abc9b213f0c29425b56921cd549ca79561695349a85ed4d26abb830aa8830ab7961544c5454a6a9e9b81a2759313f416a708d488b0892d4d5474182b697709a986354bb9c23ac38eb49771d68e85dcd50bd16a354e10708d94d4eb0c2a923543545ead28ebaa1aa1c23ad492dd5d14d14f1d623a0a5186d2a9e3ad49262b78a49991d6312c88d9172ae838e5dcd54749883525dcd547498b32b4a2a14d3841a53551529a8e80b9694d54554f09d17275aa27d835472ad25740b530c72abaa78ae93529a7080d55256d0b5574fd49c2c26a8d11b2604524a6a7e0654b521c6f9aa5342f26a8b5585690274c709d2f485061ab69a85dd3f1125aaba172179364a50438df2f2b48ca9794fcd55451d464a3))
(k 8 12 0x192aba6a26a5a80d517aceac28ead21355346a95b01890a15f325353ac4742d28e9121920af9924ea3a7596a15f24e9a8d53055d0459a62d2a78eb0b68a55052702f56d5a5313944742ba5a51d0b797a37d3134c172534d102da4395d0aab4a3a6a9f629a9ba2a17714253d4d039569534a7a2a08e9b29f80d5624ab30e5ecb94749396a24e2acd95754105b4c329e728b695d4d4a689a8b493f05ea7e2255d2d42746a8b51932b42e46a8fa05aaba9391e6ca3a8c84756905b4d530c708eb1690eb2751d5746c8a686ca620b09722c2cc9a20ab2d2b08cc88b574d5475153eca3))))))))
(vacT 119)))
(vacT 136)))
(vacT 163)))))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 163
(brp 124
(vacF 124)
(brp 136
(brp 103
(vacF 103)
(brp 119
(vacF 119)
(brp 131
(up (br 117
(k 9 15 0x13e16d37d510999572ea4f8df4d41be2ba545353255f0509513b41be9a99216a1a28a93d24c15d2a29a99227a5093e0fe2d45383b5752ba4544f49896a15d2a29a9924fb4ea583655f1be14b574574b68c3544ed0ba9513253502d468abe76b32a082ba7299617532ccd1861ca23a575890574af3454326a4f409ea7eca96e37d5f0af26a26a32caf90ea596a162142544a70af9626f8318a705a9351ca544cb60c870438439beb98459750a5142a88de619ba2a22ea524a8a2a4d42daac95126a6e818223a64b064386245890e65860d5d04f583654c096a5babe26a0af4cc53b0615e29cbd2be2da3069893d2a2175285591352dabc90ea58538ba9620af474544aea6a6485386495e5e8196ba96215f2da4d4cb2f42a25782bd95374545353248713d15f2dac190e2c49e9962ea59c588ae95115a9a9925b89a8b69355cc574375511bcc35049d14116a2e6544af95d04e96d2a26f8a595e9a9920b9a6a334c92dc2d4c32e56f0a593d26a5a4bd15d3b4574e505eb0215d3851d06690e19a4f84d96e13d4fc1f48e93d1663799627a19a3451d37d5f0574871da2e44c996364688658d91a25ea825a8ae8d68caaba5ccaf96a5445cca595f195274cd0af8b72d46682dcb5179334790cd5442a257535051aba545950b72a22a226c68af2195545675d49d474c9050ca719a2ce659622d259c27ece94e5e89a8545152ea2d5690791c22a23e9671d2b99860b694b574c90cd15e27c5a8c916726a6596226a0b79513859d2ceb99864e9bab08ae8574ed6041815755f1950c35d430d730df57ccd32529)
(br 111
(br 152
(k 7 12 0x22a2ea1355d46089d30d6f11d5a4156bd8870c311516a59cab6641564385085095659c43986b781625b5153341222d4408a93351d0b6a2a04d8c3694cd18a8eade4a56934c26c5d4871352da5d41523d84d96272ada16a9e8ac96d2ea8e9352ad9903349b196559ca3256d1753129e83956d4d41892d46490e1a55a4ba9568eadea58475750e51b2cc9690294cb5b42d2364c947426ced5bd41)
(br 142
(k 9 16 0x18621d5109b16a2a226c5759f2ac5e49f95121d5f0b3aea0c32cc67d67574a8a820b5010c7f2ccab26c59c8752c2f259cc904f8b390e5a8ae9512ce64abe1921752d49f2ce30643a961675d430d5d2a2a08b39512f60352f239ad099a1361f4bc96732411a4a8c299559c5a9bab49bf5ec4896916a4f45a45747317b4f59f0255596fc9e85986b30623ccd1835449b0bcb4660c68cc1b862d22f2ae96767c8757c0c92d56916757459d515042ba5a865c5a97b2bc2d2df94127ad98ae96d67d670b526a1913349b2cc17b594cd1522ea564b69652a2528a8a6a2ca1529e96acea9655b3215f2d426c15ea898a2825ccaf93a64866829c4d9626985a4b523c6482d269b3ebc8cface43852cb4b3e5e426aa59950d316926cb9bde2b20c193635abe2ea2d45453552dc70acad2135604b4a96cfb3a558324ac98a151674b39ba16a15926cd305a95659c629bab482a45aacea0986b7815669ab25d49a86e8b35442f23149b0ca936314dd0cd2b22c433458b2a69ad21692ba59cab055b3a314b38e12bc2ac5b4c51592d22d2544ab6749b0b4ade5ccba8b50ab59c8752c2d2c196f0559223656d059aba9a8b4859aba6986caa2a083149f1692a24d4ab0628c927c13a304470d326a59956cf8cb96d1062d25744545a95d1d427c4799a2d2a895609d16a574750b51665e4cd0ab1722cd511ec9b0ab16a5443045a8e11a60b5156b4936ce8698d1136bc96721d5f3541a6619752ae5443346297505e4cd6641996cd795d5572a2af8326c19672cd410d513e0b567cab18136667d671751aa67c1c257d812ea624b5674544c552c1a65a8cb18a2be314699620c534c21cb38c5374c30b38c52d4544af99a648668c91a65d48a82a466b0a655d916a33e68cc9866af259c872ac0b53846996616a0b519aafb3a306bc936314d55a561)
(k 9 14 0x16913a578b91860c32ba9a8584c31650b927d4b4f4b513713760cb385445789f45410614a4d87d12a4f8c33354d061b0657416a4fa969a99232216a5ed4b2d21834547693d0d9a9616a5a5915945705854d254644649372d28a8b49ca34814d3a51532426ea693d13d2d44dc649694542d5653349f14d2d214d5a4d305c515534b293527a9b9865585283c8c493a294e504e9666a8d116718a648156c4a7a5a4312a58873945ec52cb9354d30544ba98a6485d55118a6e8a6832aba951374598c54556906e8b90b39aa48aba364355512d2a09860cc9726a9690a9394b285c5671529e94d0af9361693547d069cd526d7917259cc90b49625946a867d4b2d2b39790ce9675a46a9794a46aaceb48665672f2a5bb62a2524bc99169c544a5ae6558161534c55a4c334c5ccb48afa922d236464ac2169544146b4a92294ab02d25595eb78c359c629ba66ada0a8a6e668454af04695f4dc2be3156126e6e99a5885084689b9365c852c9b8ea4a4af354172a085d4c129a4f45d4d514b2665a42a2a693d284cd4dc26c354af3749f1a629a0d52e5411670469aa579ba04d8af2966694214b67cab9721ca4545c8b49752ca366b3979334b106aad22e4e134c8709e95d3542ba534b29ca2f65a51534c08d2caa59ca1428a996151151304dd16f1aa29aa58a8a6e196a09ca454af0469653041852cea094b574574b697b544d516d06d1672f646b3e8a9721752bacf8468d5162bd8454a6af6b98a6965167455691512d253457d5d2ca6fccd9ad19b655152cab38544b7ad23362d226c9f57ce937417f306a6ad23062cab4aa29b8ae9791692ba5959d0e12c2a6a96669560a112e3151505b56f1aa8aad20b23828a94d03198ab688a88a9655bc59c629aab49ba2a20a5274dd0a895d2440f2ae826d5d2a2489566aa8206049d3154d14d5a417f3756504eae660d4d5453730d59)))
(br 105
(br 116
(k 7 11 0xb290e10e5a8a68a6ad2574c32bc5a45aca6a2a0af2deb4aba29a2969e85c95d1862d515604e10ab2a20ab5445a9ba0dd2ac618b705babe4a42ac67d95504d557433e5a4ab16e08f2ea668c530d4d0af90e2ac5b96a2455d1890ad6c5514d51302ca9fad630ca6ae62de5956916f505310a69ca1661722ccd505ed5f2d2669560d519ab496eae86c82356911e6695d0ae94d5a51530c1b26a8e550559)
(br 112
(k 9 15 0x55d5915906e8ad5446c8b544d6f0ca855a26b78fe262594bc8594a6b66b385451d29a89a7e17216a9e89e88e99a26c3942d4729355744f4ac8cd4559f0e517954467c2845a89499acdaba8995616a26c19f33450aba2d4b299a3545e96b072b3614248833461332cfaba2d5132ac8f02d4d523a3c84799a0475991aae7aba15d3028e93d29a9fa265b859c66b324a444c4dade0ab17a2e55d15d23a6053f0e52de23aae8fecf844cacaa21ba28459aba4886ac44d6f33eae86696727a9f96a0a1574a88ae94d3943946aab24f432ab089b11e66aae43abe16f4f430c5355954537072ada2eeae8dd02bcd1186b0a9a0534a1454c31a22525bd5d56411e59db32ee2bc5957935457aba3443197778c0b52bd771aa595b30b79614745bd771771aa2de5851d67d6b21c5642bc2bc8d66c1a2acaca2da6a8458a70479162925ab3e8e95602a8652845390e23445415d22a5359f10da31590d522acf93633e2f45aac247986668156cd9652142ca558a13745a829c4d96a2b46e85a97f2f23245490a1860ad30c8f085152292574bc96a55ade059b2a2dcb55851d0b508d3122de64cc7aca559ca15d2ac598ae8a12ca5a850850aba5b82845b8ad166ae85e47d0b69855759b4748f355135a407d2ee2855d2e4bc93713f29c354302af8c097967cb504e96a4d91e1aa17967cbf9675845e4a8a6e5784783948aa9a474d10b28b291e2bce51aa16a545355e4564cf8579675845b422cbf96767cb4b32ae9561614749a85bc8f4f429a2d4b29ca18167c5aa6abc85dd4d161474d1059d9f16ac49810b31672ac67cb695b2ee55cb3972cc859d9f5855d21d4b)
(k 8 12 0x2825e8348d52ac1a22f46ab3e2ba50468ad2438689412c407329c1695b5490a926ea69a2588b588b3542be5bc8715e5dc24468868ad2ac96e152152a88b9a921655e42f6af9695745a4d1564ab33413a4d426e5ad6929655d4d2c45acae8448aea925a9aa2f216aa582d579312aeabe5cc5e45acb79935745bd655a54919f2ba5a45a53753411a5b5b11652dab4aa255a2616d5a4a59410a716d2f432ab49412dc504b48ca96b674bc85a45eaf21895a5415b4ab5bd31)))
(br 97
(k 8 13 0x4d4ba95114d5a40cfaba5a9aaa0867c2f6578b9aa2a693d3344f5594dc15e19a455512ac9482a28e91516d0b3aa28e8a8a2a37ade2a24fae63022de29a5945bd3d6051508a8d1846aee66a9ab482bcbd92a17f44c2dc4eab2628c1a2a4d5514dce102749b16b2ee4f81aa5093a2d56f5741593549d152a88584335595d413ebf9592de5ed514dced0672ae18a3a4b48a897b4dc970b489d60c5a4abae60a316aca9734dc5cc9b82b24e8cd384a129c314173544ae93d274e11514dc558aeb86518b52ae1c25446096d5a4871bd6f0970275335ccb48ce1912ea3865d58f33ece8544ab3a4564ba969315610e91512ba5d49d1826a8a88bfaf62f6998bd92e1614ccb4b3e9b93e00f2b38e90795646f38419aac84a8c51222b28a8b5384ab5a44e8594b7aa25dc2fe5bcbaaa2ac85356922a0c560c19aa69d24f5810a8a9a59559385372bcdd)
(k 9 13 0x2ea574b6821d4b16a4e82d51358416d4c5412dc0fa345691331a229d4b050a8252c2daa094616929c6882f2b794e266344af52ccd564524544ae9892b213354569374574b28afa6a5842669aadea5a262de16d2bc14ac4ade998b5034a52ada4d56f505312ac05b96d504af56457c57a266a8cc83559913527ab790e1352ca538dfade4556d17f2de9a94d4cc1caa69a204e9aac49590af22a3956111526accaba5586282968e93a296aea6a167664b796915d2da09d21c55b320d15b4ceadea5a2a6486a8306a5b3e1aab490e15d1a25185744f94648828d1504fa2629c43aa24e8b082662c94e345592ba524cd2acdd38416e9e86548713a2dd5d0cc8cd0d1a7e67c87574b0a3a2665ec23a5a889aba5455f3740b55847f0b52a29f8668b515129d6f1830b55bc2de5d4a116aaf90e15d1756640c6d395d304b92c22749f0ba8fe27c23ac48a8ab25e4d50e52ea2d5611652da4f42cc6284e8b526459ca8891175334b94742d472a62cc821ce51b12f6a885d4cd4f56f2ad4b0a50d50ac9aa4745caba4e85c82e55f16e8e82ceafa3a5dd5d2d45b4e5504ed))))))
(vacT 131))))
(vacT 136)))
(vacT 163)))))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 163
(brp 124
(vacF 124)
(brp 136
(brp 103
(vacF 103)
(brp 119
(vacF 119)
(brp 131
(vacF 131)
(brp 111
(vacF 111)
(up (br 147
(br 99
(br 160
(k 8 14 0x2c25745bcb695d28c15eaea262be1925799a2d214933a309992da192b494216928455a62ba83745e8cd564bd9af30a66b2264cbab9606f6bd830419921920a529cbd1bc478f614a0f68e8fd2dd6f1790f6183322b797b1bc23a3f56f09aade594b499210e6eb5e26a2c49753c3642f4669832eab4935023cbd284fd1baaf9c60989855d4a189d07e95d2a2a19313242947e94217521c669bab783c8fd0fd14a16e66859962d7abe09d1af2beba9faa79d605e5952f4b505cc972f4b78d51baa885a99117716f15e57d6909d2cc2cccd1832de57d593542d66bcaf3062d6b795f3755d3a41d22f20cbb262dd593a44796a03c94a23cb5335750295a55e4b696505e55f29e2d4eb2ee23d753f40306af91e488e9614971d62be50c749baae823d5f09704792e5e5852945e4eb04889d564dd544ed)
(k 9 15 0x10ea8876a62075b2a326305334d4c914926a13ed186c8fd029d9358461a6aca9bab78749750acaa24c4ed0988b33223a535324159274ab07b4cc3348982d466b2a3369996b1ec5d4748cd1332d6a89863f82ea4a9131d2d48a10bd095226558b29592da5d43849d30d511bc564b28899911d29a8335751faa482750d26a5943b56d5449f3757f071a3a2ea050aea758d5524a88654bf8de19321d4f1c21660c15bca13ad1d3240e953cc18af3244f8614614852ea695511862d4ba8c925451a3a574bd0b314e28c1225a83f4af15d46ca12a237829e4197f2bc6980c5564a7186b2aa24f9c2066aa2b285aa3a306ae8a49fa55865c16a30d975dc32c5194330664daf2bc1461a6578ee23a5a8d12bab78a188eb261315948e9852eab5a9e439bab48564c115d2d2708b49353a459420c5987e8be27c9d0bf8b32f20ded7a3aba85b8b1304eb0b49d25ac3a5350608b32d271a3a0d2aa204f91e5fd5908f2d643982c29da6984d48e98232a3f419a294e3474ba9515a41d29a8396ba9835fc60c5fcc1966285af474eb3246ccd599b2d613614a658531b32d635afe0e932d4f0388c08d1274544ba8b35ac2fe6055d2ea6451b2541a22d5492d2564ba951334ab0bd14a564b5827559434628b319a0cd0d55455d0b52ea9a9d23d8d98604ba99132ab7b562ba60c768ee0b9aea3a4c8aae346659836bc2ea564c1a1a16b1ec4d4cb3a54f21cdd57c57412a3342bc6097aae8668b30bd6140599622f55d30454595254182324955945442beaca66344a547421c5e9ba718166ac82ac27ccd50c57cb3574dd04eb0615f15e5a4b33351d38519))
(br 91
(k 9 16 0x8699a0cd2b2868e93642c4749350ed2d252474875a6a43876875a6a899960a74c4d78e90a71662c44d4e913144d7f16f27c1da3656523a9f8ae8614ed44c1795753f5646842ba3367692e2cd8555c26a7482653544cd908915d304b557c3842b25d4e347474ad2698474a887e9514d4e116f05d4c8ac24ea3a0a8972c7815121cab8fa4c49d1723a56f4d4eb15d26a2b64fce108e9822f6ad9c60162b796ad7844cc18b16bd791663a53519a2c20b790e4e8e35d466a3a75abe0cd3a42ca709fa0cd3850d03059138c668e14756932423cae8871132be2be574bb8b12740afb0a47aea1594fcbbaba5a84fd592922625599a6582f2b2a7e614988c49121754fc9896a6985953108f15e4b8b793f2be2660c9956998528af92e284fd07d64d3f0792949896aba90e334cb0b296d564574d92ea2ea5a9a672816ab79962be6a8d30b519a0d34fc599ca2be30657c870b512e5e9aaae85bd512c21af5855d4d4e915f17a3b4668658cd15a1a53649d0728439fa659421751fa1752f23e9314d49d3256f0cd0cd1b23e8e90728fd1131d2af874b5e6589a95d36497074ade60c5e95f17219517aba826d7547416f37a438fa9a93a64ac27582da594e52445489d0d11b2354544b497560c971a62f61a6bb85a57b0fd0fd5a48f63c2bab48b09fad795e14a13a448cb0ba898a6a3549d152648449a63060d9474379352942b2729351fa98956b785b4e505ed5d2a260c5451324412e74913365850b11872f22dac182da6892eba9fa3462c4baa3ab481ca474d925c35e9a99275abe71a8205999a8e8346af98f2fe5e45e56530a30e2f2bf8b48c157d5d0254c1575833f408914a3056f28c30a999a30af97f6155d16f54430a608614bd575695651d38c18657c5993f5742a2b68bf869a7e336bbabaac85788f1a62b66589f8c1574cd39519)
(br 79
(br 117
(k 8 11 0x3055709a95d32c4747e84742eabca6a6593ab083f432d5f2a29a972648664cb26a1962e430cb504d4ae9964e992b7826a5e8fd32c334b502be9a93a658b3325615042ba594e11650872c44c99618f6747498602847510e589960cd16a3f4e107e9755cc9930d6f0588e96545257516ac3aba0c967535076aea186ae8ca8ca9a74c4afa6ab793a17a0bd5d458b0e0b15d45894ec3858a663b4ae9960991352c22eaa8b66c38544992d2998c3aba59828c97336021ccb65d8f07e9c2bfae60e90cebf8668e932c65ca361cc3434dd)
(k 9 14 0xb2a265444356902accd4751915d0b312e15d2d46ca6aa09d20b7a62669da26a3343347e8d93141b23047718f1aca3028d8721c16ab48668fd61ce10438996547093a175194628870470708e221c7728cab5bc1c262819ac39c22ea30eae93514e4e86283b94629cab67474ac22d65cc4e8fd0a32e6d38970629462ccab17a149594a889d074b0eae8fd384d5051b2e5bc2a2cb8e15fc3a45d5312c2574a8b0e32a2ac5e8a88254a30ce668fd38569434dd0b30895a444c20d5916f0b544c10a5589d3355d3744fc5fcb0ad21615a423c538b35759f4745753505a82cd4113a669513545d45a95d0d916a23d6f0375752d4488599c26aa6a748505750749aaae8989411851651d26153f1591d26eaa2067ca16146eabe27e374bba823a55d2440a11d2a08508e92f2ae9814fc2baa49820a15d45956f3749896a16d2ea6156f04796b6155f55ced34c574c28ca95f2824c42ac528b48c9112ca946584a7850a924c5872be14229498a8243aea1612be9a82acc9142a0855a628981d462956434cd10d1aa4d44d4dd04e9ba4355909a90d54426a6989d5742ee9a8b49ba7ea2623a23a574b29590474c52ac30a654538f21a50d5a4dd0b095d47519334e105893a13a2f63655f2d20c233e5ec5e93a36541354574698a90dd3653505a5513750d3a4544af8ac94967c2eac385cc57c9d4cd5105d4871d46290d13a609ba15f3545c84fcbb9aa4e84cc9d5445b4bc8b10a15d4fd0ba9852ee59458a7e10e2f4a5335413b4cb))
(br 87
(br 113
(k 8 12 0x19a32650c970b30a7b064b9aa2f43944756934c15f56414a355e3644644caaba588cd18d1d0ae97a728ae8c9962354669fa8c811c504a495160d8710632646ca1861c5955d30225946e18244bd0bd162ae8ba8b12ca2ba6a9821463444c4a1962294cd5a423657c6594318c61ca095f60c334e1057db35d4c19aa7e9ba1fa1623a45c9aa11d5a4d305a55906d14666a3a39419517aaea267ea32498122aead20d62f644c439961312ba4c8658d12860a32f6ae93aa4b0e21a3f42f422ccd11d4cc711a25740a12cac994353c6890eb49ba0999795b4e51fa1612f26685bd332fe345594743043347ead217f1465ec7d0d2afea19baaea320cd474b285bccb4d432c5c8a517ac286a82c444943344fd19ab48334659ca3f53104c9ca2867e87e8cd286cb8a18cbaba142294cd0988be65ca19fa388344cd1223f42447eb2e4387e9350bd9461426585bd9550d5d274dd504ab)
(k 9 16 0x87394355131d21192b2ae816b354588cd21d5d3a40e95ac478ab21c1411ac599323a4478558b1594aeac20a12ccd5394b506aaba0689bab2ab2087354e95a40b099ac89832b219a69ad20cd50416f284b54d4869d20b522c698cd1561822b2544d50cd58519394564b08ae9160ab5ec65459aba66855aa2053ade2ad6b0b09fa264708748c6ca95117a3850d1aa2ad7f035aba5d4b6951043b065445e83b9c26a8ba9652a257470a1a0ee306d7956584a361c2ba6a91b1562da5941ac8b0ab334292b795d2da509faa088685187e98335463cbb9832de34d1b21c3125bc770d6558bd0a11d22cc574574b51fa6a8318d11fa8682d40b51c44a946668ee559c2b49ba618618a51492acaf825d951b32d61123dabe2fe0894d4a093117c505972ad1304346a90e1924c45bd492ad872be2d26646656f2622d2292cc942a0aea0ab524af8274508a55244ca820ab4cd5905b4b28b295d5bcb09563551907b05e5651aad98bc85a93acd956afa26050abe28255a66119282564ab2bebd99a72816aaf86e9920dd12e3245aabe6a82d4dd1ca1875a45dcc3a8216f1ecb5abe6a90e0488b525d9530d5d09910e5745846555d504574729510435752ba5a90eafa6a74813a6e91928c1ba1e5590594ac98a294dd334ab0dd11915d262c899a1aa4d4e90dd56487384cb))
(br 105
(k 7 10 0xe11ba4d4728c530c71aee10e1ba2865ad3105b59f50cb595658b960e52ac708ed0e50489562cce32c57f0564668b7a62559ca3842aced05fcab38d6923c5a9511625e4508cd2ac65411e564b51b255aca2ca2ca6e855a3a708a08ac8b996ab78cf9730c29652445bcb5504ab3b53f)
(k 9 14 0xb10bc92e16d66d6f19a7285d5413b419a8c88c9c20509795d56f3b41753f56b1932d22c25d4644b09514356b4fc2754f3744fc394768dd5bd7321c334594a88b7aba16f574b2ab20b361411ac2aba66864d4916d2baac8b789b2c24fccd504e50bab0e1653f448b322b230a594cd17930a1fa2d4a55d56f3b433e1fa4e8b50b48c260aea05b2d4b114326210e9f8a189d32a21d732b2b781d49111a27443a7e2f8a79731592e6c783455927e5cd6f1fccd374ab0a8a6a3f466886ad21668c808f2cc9899a558a886695d2ee8d831e5597333561464e50972de5dc989da151142264970b59564348d8a8860aea1fa394489622d2acafe0791562f47b0a30c537e2d250b0ebbade3782ea7e8d96a41695bc86ab2a882de5d4cb0f617f5bd732accd1fcdd30c53cba85d4c102ad7f53ccd47428c668a19561561653056f1bc2f46688717f32619aa1956a7858864c65943192a799a15614946cc9b061962da5754353c8761cdd0e52ca1692bacd9935e42ad430a192a182588608518dd3243947e8588a3474bd5bc6f033ecdb0aae9650bd19ab797f2c22c5690c399a3642deae982c2a3a0ac95d66c594b7956c29ca47a320a5196c38335872a25a4ab051b3614a19a5d47ea6250cab0cb0b4b363d84c45299a5591e0d92f4364c91bd6f063cc18f664dc312e0fd6ccc1864926c3850c4799a26219aa1866b266c97517523ab4956a7a827182e69f97a0cd8f6658d919ab78b90ba97a2e43b45ea9e4b87182c4b98f610e294cd186b79421435cc5cc0c39822f46f28cb9b06b782dee197360c65a7e0e313221cb10e314f434bd1ec6a4ba9510fd4c4508b98c18e11bc9d05ccc3adeceac20e12ea2f569434c3374eb))))))
(br 99
(br 167
(br 180
(br 112
(k 9 14 0x1e451b56544dd14d4642d4594a6b5614d2f5914dc1463a4c91ab3354d23a8c8519990a7544dd050c7920c8d96a6648daba644c397f2beac89b9d228dab13730ec9896e58a532c4d86b15f26eac9130a509b106648c206729a43447a6e10632c35b0e538564899065ab66089906648595992a26ead632613764d1b2a216a2be6eb5629a1466491d0e30dd32ca516a3260dd6456511935444d1d12dcb020cc904d8cb29420caf374610a51362a4d106e9065ab6614d23a434a31911995dcdd16ab590e2365446e88f2322d42365a8bd0b50e26490611d29ac888e943312b38cc91b356bb8de23a624574b294d1bc654645b519936a4c5651652bac48615791428e9920da99aa68cca3a5951961c47423650c87165534dd0a6ace5651916728613e594e93255f0bc8a13f46acb29934348a85184345186295e46cc3aee4f8bb8c8afe19ac3acaa6a6e49829a4748a92a648b504348e92a648b3874a2a15d1dc539221d259cb53746f061ccd53412aa6a1a2d41956eccd04a942a6a2a9b9860d13345a85fc5eca3254146cb90a2d55d1932d632c1a2294cd28d910acaca6254305e98964c23a5357b28c334cb286c38354b28cd16a6e8a50b59ba5b4ae91d15d2bcb2a2acc88a96d29a50c0bd474b2a9ac88354dd1671d25a8aca2aaea360b69baa18ac967196214a7544ab)
(k 9 15 0xb38952bc750544a0942ba94315f32ab390e0cd2262ce2ea668f63a8898cd10a28459cba8f627d4d03086f2ce5086554d434a190e648b38ad14209730e439466184d826c7e90e52826c4f85289b28c7b0cd14907b1466694a439920a68712447b1360a192226c7b28c26ca890e5e8628a188726c52850cb58ce544cd2ac2ca6685fd9f14621c9b29a0a321cfd0a6ab23f9860ab564ba85eaf661d4d1fa3545356714d2daac83a8a69671ec5594652837429a2f57b2a24d94621a454ae88c87eaa25e85d49f2cea692a61857c4795a13628c54856aa26494d1752f4564ae94d2ca504a89561362a45349511e17a5acd0ade6199a6c9f617a1433245eb961791d4a682d4cd1752a2534dd2f44546ed6714d2c41363a81367d8f2a695f09b2f4cd3247b0bd1712be2fe59c3745e95d179535936d4b09924987d85e867cfd152a6afe619d6061cfb3354d0a107513e08f334873ecfd0a502a8cd152868ba9faa084187e8a91753348f01d67eaea4a8b11464f833eba951236d9870ca6aea5456b21cfb14d0930f628c438e26e97a29a574b2850ccd2a2388a182beb594321c21c5e8a527d0d2a4c938c354618af89b2a250cab06aabeae835acb993312ba985066aa22a4af857ca196a2ce66b2a595414344c43545a8559ad2a29b8a89926684383d89b2a22bcc91861516b4b28ac9311c4628c3136559ba0558c92bd5f575150bd0a918abd8c38af50c0c52bcb11755955f534e9))
(br 155
(k 8 12 0xca98567cc8971057ce318a2f2314e11baa6b020a92be5eced1933f43754915f3262e2bda9aba823c6294a3342b24f8c30d284fabe668d284f9ba62b0218a0ed2c55f5d54d1714353305197a2ac3b4e31aa1da2eaac8156ac9833845d44b9dac294a18638c34aba9da608314af8294d55d4fd1970e23842bc70b562ea304ddab228ca715926cc51f6b28c2ade57d8309f186ba8c51f61bd35a654913a5350898cd2b2c286a8bd1da33427c6a8c3565750acb1208924dab6a4c49a55fcbaaca869baa885082f5750a319aa683063d9561715eca89866e9f61835442854d2ca70857caf15f33412a2ea5099a2b46645c59535a6eaa20c3165384dd4d457cbd8578cd5d54d3a515)
(br 140
(k 6 9 0xa51aa4d466819a59da55ed4d0851652bc544a51ec544d5186b38c53746044d4a696536413a15e61d350d292a66a9a0c4b4a4a9651892d41672d56550cdd574e1)
(br 160
(k 7 13 0x1851ba5b4cd19f3f41fa5087e9f60c2952768fd25c3f4334614cb9995dc3f5933b46c94a1fa3a414a7e8cd3ecdd5d41872be868d53a4718ed05649b0fe594549560ab1e45c8a961421a5e8ed03b49a8fd21c4c92ec99c6528668c28fd26a5e84b9da0a11652b4fd324eb057d591d26a466b0a5b4c29655644c8fd2ea36474ba21322ca214b697519a50d590cd3a48717532a3065d5352741676551d0e92ea9a9850664cd614baaca5b4c937551)
(br 125
(br 200
(k 8 12 0xd922a574d996b0669154ccae90e16d3329996f0b919aae8f60dd5d43aca6aba04a843946649ba0dd12a618b915a74a2a9a8558a316a6e9862ea574d511e1750f26e84a8d517a6c8ae8dd3a49f0c16acd991b5d4648f62b26e8e94545d55d0a68f65197a2aca692a8a8d53645f02ea4543c986519ba14d454e9284604ba86a86ea3a558b794d09d4cc534b6aea574478f629a29a23623d595ecc33349b08e9315d40ab475753346c82f664a9a17526a649593746644e8a6aea7486694d2ea6ca2a10e076972438ab186b38559420c31565ed4d3355d1fc5d4b2871a6a3b4a9)
(k 9 17 0x6e9c60dd544aeb1229a574758e92c4374d505d5ab366b385458319f17a668c08bd29a749366486045349aaea454a508d9755345346489d454a888e951374cd2ac5d4c086a95d45460c3a5755345d45acc1aa2574dd21c454c0810e6e8e3474a686e94a07b6aceb5d438c6c8b50a5375590c91ab2f6759d24f8a885c5976ec2945351b10619a162594e31aa3a48f6ccc1828ccd0b299a388768e90cd1c45f2ac21c5d55d0eb1baa88664a130223c0bab06519baa88e20535831e4648a109929a6e9460ba94d46cd38a3374870a88cd1e45a84c9b2479fa0793b46c8e92a4c30eb0a92a20951ba65cc36ac55861af62361c61b2375517cc23c8d94214a6a87196211b192718dd21db35d44c46188a952314e927d871891515ac6156f09a85eaa2618325512e55d060aa24c4a684d4a6b52544d91331495bc5255d312038b7661989544dd09a95114a3d9c65187194d0c31833026e8c19ab6148a8eb5456706eaa25342622f4a6b52186a885e9c6136294a69da0c917a1fa528f62ac19499142274448716a4b386f583544c3374a30a51aa15629a3f429a6c9ba3b4a50bd1da5c82eef1b560ed17abf89760ceb1ec0bd3646094a2e40afbc65ddab1eceb27c5442f4eb1da0a88e2558bd29a6e9864a8a686486cd7714a5e9c6292534604a49994542da50aba18160cb5aa26e90eba82ba608b52a2768544609da294e30ae9aa534d90ab1862941aa2947b15130c790ddaa2122ae90e0c3454ae861aa2519baac8648564a5262768519ba354262b28c29313b42a23f8cc949314604ba9870c954565374ab0648d517aba8bf96729a29ac0a3613a13657d754cc5355d05e9d6375510534790711366e95616a2ac5444d946648d513c2ba4394d1da09d50ca895632e5bc76ab23f8718d514d3b48f1ec25426d4d0f215d2ad6f17b3ac5444d8ba95d2a25ac8709b5bcdd01e49b564549513b4c3335a5))
(k 9 13 0xa305b064a8641b66016ca12623a4cb13128641b662a21d24c4cb0d528d8321c46c69c8d94d5c433470aba04caa28997519a628324cd50c9885095107096a544773a4930990a34d446c869313f41c28d8871351fa26a749316a41462b4e95442a23882ba748f244ce10a692a44c3c8873f4a11bcc30335711312ba15d312489313529a8c086199a6a5511c4e91810e93326243a5495743a5150c491d2da3142650d60ca18594cb10a0851aaae89d1dce90448994746186198957513544e12ac2ea8e89a91d19a544aeb0a2ea4742ea4f99aa680cd5e57f2ce498a89672fe3d8a6a867582a28e8ae9655356711d2ca669c229a19930aa881ec4db2e34ec08d5574a6a2a748292609da3a426aae9d628659c59cb28cd0d5564e10cc84f8d53224e91b574e9454b51810acaf60a14d4285595d51508eab21d29a83349f535330a121a07926c659d22ceb28384e92ea59c38559354c4aba0a523a335752b215d2ea4a8cd1855650d1832b2334c507b1562d6578a524c5acab0f64282ac873b45ac43b12b38ba98519530a574d507593614cb58cb27c5d5653a5513755f))))))
(br 175
(br 142
(br 117
(k 9 17 0x18730618772cd993e0b79833222749b3ec7e87d957286648f630e2d2cd97b0a13f41f6ac87d8b55d5812dc1f6286c897930ae58d485d5893225744f5956ace194b1ec19a574ba93d2dc658b495d0b573c4e8b0aae7d90d196ba93d2963db3615d32c2deaea86302614585752f2abb3e26610e1bc5099624d836bc09e29aea614659872f21992b2ba98155c6054372c61d8305a4b54345e5430429621fcfb1ec66c9308518515d2d2c8a6604f26c2845f2d43341db5d460b361922cdab13cfb2dc0998c95d4bc95169ca104d96a38c6583d8cb3750d0acb025e5431433ec9f65c03792a42aea3340a117c731365a815966c6f2cc4d9f60ed2f23ec5a8d632c14b192718e61f661c76979192358cb72c4d85a9152ba1ba0d664aea1f6acb664f9830cd0cb4343581515d4c192a335792866483253316a6e85895929629a33452c664cd3249b04aaea5646696e7d8f630e0688d6bc81bc3f92a334b3142648688358b34ccdd05e5b509e9596a59921a3596a49afe0d614c384b307f02b4508f22f8e619209d0f2598fe2822d47366c0952ccc916a4996e21c0d12d47d9623740fe448b71b32f62865443f8b7224e0bd2648648b51ab0c91ba2d45fda56ccc1a663ecbd1ed67)
(k 9 15 0xfe2cc2cd9f0ac94b6cc2b2d285454b19a648bd0bd14b19a64b663d8ba8a692a4f4669564d85459730619730ee58ab76c5d42ea558fe34d9f21cdd0264a192621c47a320b49268c8d32c4534b48b3959304b702ea6091e19a4389f3ec6888c8304d3232374991690dd21c3f44e93e7d97a095574528aea322ba9a9752d210e69992cf81ccfb133664ae9752d27d9192c4374648be0e6162579260952eaac8cd0cd3243f44e8a69325893e0c12944e8578a559c614ba8c915e4a8579692c4b76cce315d19f0c91661aa99912b48132b389b19a428167544991a264870d5d4649518aa68ae8b398360460c9e8664b559cd10ab11e5fc698a5860483166b38cd3242ce5a55d1815849e96ae189e8cd3651518716b454544b38cd16616716b2155119a57a660ab1668a9a21692cc5a4c090e5a9ba708574a4b3e3024f45b9363b60cc96aae94967c8705d4a8932598b38c12a2439ba1592ce3c83055927c668ab0a52babc8dd0ae8971a6d98cf93309519aae956598ae9830dd5ac87614ed))
(br 172
(k 9 15 0x26ca50a69365e82cc8a8a5354615412ac504302a69692c4e30a09562d409b614d516e5994d0fb16a16a6a89f454e90b51622ac5d48d95129418a5d40f24d8c527cab534ed0ba9412867d8d13742ba2dc5a9d213d19a2ba8a8b53a47184b8c10ba9516cc2d460936438668c12dced614b90a89da2d4b482745b96a4cd150b495113a6e830aa89da5a44dd330c08dd1b35fc955754d19511e2942753305aafe16a479975751527c0712d55d030a5a966aead20791a2ae9ba02cc47b862959508f574b50cb93a99a2a6a9c221a3741bab485aa2a0574dd2d26594365c30a4555d1152d57f27c57457569054597574dd22a6a9c20b52a26a85982d416ac498565d4143569099b32544ba8354b313aae9813743745e8cd18aa682fe6eb0209f375972661953744e93d06a8b123c6d581574b5454e92bc1516cccd93e0b527ce103db360f62ea66c9f604bd10d22a1751e4cd16922a5a9412dc09f5757504f8b16655d4349e9852d2454b507691527c2d41ec5899a5b9f60c08bd5747d8608b513a7693e0fb5345a8f66eafe22a0bd1822cd5d1a23b4dd05d4872c46448696e16219a5b8fe2a24546093e7d816227d5d4f4604bab0a5a428657a2a5ab2e0608bd1ecfb01ec5b95e8a96a2d25754159ceb)
(k 9 15 0x32aae96950414a5cc7b175332524b495609b1666a823c9b2f43064d99f2acd93ec3ec294a699210e3244fb4e141142324a50a11f6a697a71852487149534534ab3b415d1fab4a52454a68688ed334454454dd4f42bacc8574b36843445fd33454b48558c3aca27d4d52c45452c5746e9d23347688ab123480ed6cd5159c16a19a2d4ab0aeace439ba5a46bd4d52d6506ea9a574cf819a32c629563254d04c98a6ea9615d19aa682654d1ba8a8b53a49f604e11692a25d4688ba82dd4160cfd0cdb32669b31faab89e9832ea191324baa9a8a83f59b36660c61cba99970d5d07e9921c33a4c19baa8afe2ba2ba3a4c1b0e2ba9a9751571ab2ea3ec614a496aaea7a2ca66cd5975306a8b2e2d222a5749d0bfaba10d3a4c1ad25782ba65957286cf85fd5d19b55d3d6645cc322abb3619919b55c5996a05b93acd9833ed3d1cf0cd69c3f49e96ea0aea1960c93f48a95d1da14a6e8cd5d43868a8bd19a3866e9d2a8b5e151594434ae8fd504c1820c298fe16abf92616a0b53f4bd05447f3746651515d2a27e9923d81511fcb31511ecfb16a21a2ba7ea825bace0b90d11aca19673f42745fc2e44f9872655145450d350bc9fa1af1aca1a6a59cb505a9fa19216e27cba9da16730609d27d753251554413614a26c192d39292549f09f1ed7f5342a25e84f8275752a21627e807b275915d55d6bc2bab28b114327cc1b2e64a6a7d859c49aca17a2947b0a59f63342f4e927c2643ec59943325350b093e1751d23349f5fd4d3758106049f0f66e8c90285753f54108a83b4aeb4e6e9664345082c46483349b21a594b713c27a5b93e7db2e0a15d424c8a9920fb5d4cd27a1a55340f669c3ec9f5357522aa5afe17952cb48aea7a2ba6145d569505675b4eb)))
(br 183
(br 117
(k 9 15 0x13d03049f2f461aea30e2b299a2a0e9274579871572feba8c091d2ca1c23f49a9656f41d29a8fd5d5eb0af3325e57b0bc93e26213a15917d752f4578f64d96a16e3f41895b4b99793f4544ba8cd294bd05b95e2944d4a18d29435a4791a204d8a12dc5789f1d426c5b94321c5e8993f4b550413659cb51863444c4a895d4542ce5a8c19670a55b4d2a6606f112294a130d1d0ce96d5d4a882f43456d5d45249d2a28a850cb396a344619fab984e95d2da2f4041b26106a1b9660c8706f1065ea3a0cd50cc1860d952ea508ca96d106b39faa085457528259454515061afe55c544a08f68e85447b2ae9aa966485cd951da504528a08a550c3f84db061511c4274a89c21fc2e6545952ba5054304f4898e91bc3a43b5b91756545b32c4cca085a9411da29c5b26c55c53906cd93e05796d1c533182544ae8a8a8216d26a9995d0fd2a260c3359517aa09921515cc5454b3b47b15710e08714c10eb9aae17a3d8de2f61fc60c7b17134e29a96619ba3061892825b43f57f60c9b0fe12a08691d5fc952dc1c6544bd162538c28a92ca2d42a45a92a0e92a42a41945a9fa538b4af2695511822749b2f44747e96d095152a18302a8a2a3f4306b98bd33409d334bd4749b32422a1d24493a1d23349b1511fa3c89d3063a8a893d3023f4bd2524a96e2f82ca475af11523abf99229c0ac8f24a8b2ace5c4750fd14a275292dc7f1ec0f655c379fa2a42244a46492a2523d8324951422946f2dc2ea45423a648dd544990868fd255291fcc309b0b60c916eb983a47366c61afe13d3a5431ab07e9516ec5b89ea86d78a70ba8ca9855447e89ea86d785ddbb29c544a1afee58565511a52ba5b49e97a0fd34aba96d27adc83a55113a5d45fda527aca92966c7b27cfb)
(br 137
(k 8 14 0x61d6b3542d44c93e1a22da2325a595574ab0a8b0e34659cd3a9632a10ea8ad2618284fd2ba23a2ce7e90d5a45441965396b16a4f8a893527a5594a2d208e9652d56934c624bc89e9564d42d49a986a5a622d60d5274a88b52ac1dc3c92a264a310e2fe55ca895d26cc31a22d49989d2a25acab06730c7f05198608319c574a893a1516bcb39a6558de09d4cc5a8338a330c5456b27cdd38426a449692ba0c318709113261aca5755115d0caaba5a8574ab36535374e9061c5b60c1bab59a60574fd34c528dd66c34d6b27ce3)
(br 187
(k 9 16 0x3f5691bab5a8626c09b325692323ecb70868769432326695d0bd47470b9614b3847db361ba3a4768b293538c6551d0749ba70ad64f83a452cae9c2358fb30c143334709915ace58868e9324bc9a56643a4b5a821423051966c50c3365b94350413566cae9c24d56b2864f8873746ecc19434658709a9d23b411d695692ca708618999871a2708ed5b41da4d56d5e54b0bd0992522f4a305491973ca1837666a86464831833364d8f619b73c1d254ad650c9f0fd17547460ccd9da22a5d4e92dcfb1150e34347682ea6c9f652c6e9fa1692ba21c5a48ab22518694fb282ba94b4740fb1ec454b2ad6a1837587060c9b1ec5b9f652cfd0d51ba8c99a23a57460da52862d2594bca96266574618574a3066ad62d88361ca59ba19a5742dd83464e16bc5f0a096e21c55c252cd8f62f660cb73ec324b6a961865788e8a595e30c698e110e0c315d60d9b19b61c6996e3787d99b30e30c66cc99872bda30cd9875a430c14a7196e7d94b6ec2d23d85b88734ca58cd9bb0dda96618fe1d237438c748dd1da98821db90a360d1d0869d22846e9861595a460d193846f7dc2ca6e86e8e945416271a1a3b452cfd03a8324a32962c4991ec286718ed21d1d05bb4a0af1ec5ba321f6505430a097150c8c9466686181bc5a8c332469ad223a3746695d464e16bc7702622ea6697a16d30650c9b1fa2f4dd17cfb08e95d1825d4334ba9927d81827d8a52868e8de718a5826cdd8a9286143294cd17cfb3b42da0cd12a5e9fa34c3a660c9b1a66e9f61a6374ed0c911552c22a59498b52434dd384c315917118613630cbd3743245646694b2f4e314119a2e24a54b3b420cac86ed5713532d4b3849f29c4d45851516922ace90d02e2bda2a5d54933433a7696556537)
(br 207
(k 8 13 0x4f4dd161454b48e315635457ad245421c3ec579566e8ed1410dc9a72ae5fcdd3ec282c29da6180a366c34461956578d35a45e54b3856d0cc9812ea1674655d3741190e12ac6995eae8c55a41ba2da69ad234a136608d33ed1556408c8871a6ae9820574c12f51919234d6938c296609da1560d35a5153840feba8ab1821561ecaf01e569384564d326a61834c9a919286d78a1ace439ba8e84f48a8f62acba83d89f6945641c2b6af216d23a3d9f627a18ab69daa587ea821f65046258509f282868384b51ba3122f4589a68a8718538d33851d5a531)
(k 9 15 0x2d2ca9155b43f49e96d17b2da66a6216d3f42ea264439813f49f04c9673ec7f13d2ce5649aae22ae5acb683daf65444e87928cab93634c1ab21d6d3f595374544b48b88874540ad6551526a989d216d61459ca884389d654b89ba2f62e2c08a59fa989da11d2ba6a85458104e95128c7e8996542747e9aa3029a84e86b0fe26cb53742967e85a96d5a5310a8a961692e661cdd08f16e6990e1591326e8c49712b2a593a0a352c749924dd153842d29885a42dc69b968e8a08d32d63753138c2d25ad1526a74843430cc4a2ab489e8b3969455812ba08f4542ce6494b5a48c8b482d6a8a2a6482acb599a4f4a596721cdd47406e8c51a2558c359c1566499ab4866a32135684c4a96b69c2578334c906e9da3ed4b14e0669754c59309d1d2a183eccd1d23d8474dd11d266708d60a89753b44749a9754cd7f52cab10e26e3ec4dd8313714b26e4cd833264385cca5afe1d22ca50476a62475930e91f650db72ac09d33498860d6d0bfb568e8324c113a989ba7d84c5410b6a62a580f266a627d9373b413a989d23d8be1c23067d8274b50e14dc6990e0d91d27d91926e3d91e26229634c6e93716e718314c09ba2d28a84d54b282989d226e4644dd8309b919296b28ac9aa296c196b21c5747e9150aeb2a348688b52bab288a8998d15b4d51512964644cc5aad28e9567095e13d4dc1836755127a2ca22a9e9d26e9691852826848a86986494b454e10d29f6768669912ea34c306a094b1a6b385181e4519022ce439fa508518b4a96868558bd17f37613628cab17a2f87f3ecdd5b40f21fc699ba0dd614ed04496729634d6914b2ce2961bc3c98728cdd3851d157296654b396910d2ca4f46684e87909d0f2264fd1a619a3f9ba7d85b4b2b023f4ed17516532a4557b07696a454d30dd15a2f5353a45ac5957303c9ba2ac69ad21155b54b3853130def)))))
(br 191
(br 79
(br 125
(k 8 12 0x6c8a21b2374bd0d914d17a0954348a9b2079544ae97516a768534b693629a6981fc3cb765b551374c35645d4ac830cfd21a3c8b28b4ab204daee3d8a68bd13261a966e8ed04ea2a534e94c41511752a2a689d254274b12f4274c91590a8b9617a5347b0992a22f4c352cdd0ab2b252c564993b51d0b295d6cc26cb70b497a374fd1955440fe2a44d8f6136ba9155b465c4d9fa545cb04c9fa2a45c55130d4b02ea609515345448a8e26eab22522ba5a42ea399fa719622a2181545153a4eb)
(br 110
(k 9 15 0xcf832ce92bce10bd2ea7591309b94b24c6987b0ab2621562143c86b3845f01e4e15749b00ce49b0e708668fd2ba544bab2a7594e2a25aca587487914b2ea9891d05b1fa75b0e1590be26c32c52c9b2bc559c23ac5648ca26ae93206b44c6684d8ab0cd09b1262accd95e0a724d7752c2742646293532a5755144ce109899250c5cc5345291552ce13ad3304d93115d44c669d21a526ceb0a715617c2bc2265649d2ac3c8eb1ac4dc0fe1e4d313c759367096a14b2242baac89a8711aa70aba3f54b6fc534a59596a40e1604181575c33ad4b0eb564274488c144d510fd1c26684d8708791ac52c5655d1752b244c5b4ac87952d5169c544558990810f2564389c2cc8b49594dca10991562d2334ac9c23022daa593369c52cac8cd0e117ab4b6a9880d5132a8922334e11fa04e9123583f54b26e538fe8686c8e10a5aba5d46486695d5349b0b4833aba454e12ea1c25d48aa6a19a1c2354915446b3a4c313d2961574f4b296a1d2315750e11d65655d15921a3a42b27091d6cc2caac8ba98952ceb544ed)
(k 9 18 0x545131150c30669868a9512663589b3ac1fc1fd151572ea5a89b3a44746686686697a30c1c626d331865854d04a99a949d612a3f4868cd14e7082a2669862d4989d2b4874830c9b0e944d57159226a888e835513384534e95a4d303344487e951294bd2844b88e8cd3243f42daa88c10378993f4668c15d48a97a2f22a4c30fd1365a857426c9947454498a2a06b4cc4d89904a8d661a9a649d62263ac4c49e9352d426a5351322a3ac989320b52a42626057b1511fc6b0d323c4d49e94d22a4d9867486a8544b6a6a3154d0c526a988a883cb56b4951534950b4a9a4f4a569411d574a89126a8ae9514d429c674ccaba332998cb8fd11e534c3454a10fd17a22430cd50a7454d314d1332948e8ae9712f22ba604b6a9a4c53511d29a5b41c44cb3a4c474a2a6488e93d26a13a2bc2b2508e911e8aaba5a9c226234c29a4c4ab1e45dc1aceb2625a9daa5876829a594cd5a4a58a588a8c516a594e91654f5813842d2186a69d21512d2a696527a2d4e11750c51b31e5513b55905093209906299554533534e11350a8986a69d289a6e0aea9a294bd0a687b29ccd2b20b48de34cbd0a594e1c32f4668d95754d4745a4528cd0294cd18ab4844c950952f429ccd5754d38519)))
(br 55
(br 97
(k 8 12 0x2264982547f14224c5103b86b142899312ac166b686a8f22624a834d590acaa23f495374fb0a509514a4547e9922f45a82ba655595447e9ba758a881e4fd152544fb16a4dc2ca5388f34c04a93a3faa20ab16aac9a66e9da1292dc56454af61da4f48a8dd115534d318117a055aca534ae995375130354912ac5eab2a88ba95d06f4ca92a2b54d17aa882f5570bd52d314d4e90c908a96a2ac950b523c2ba3549d22a6883248c93a2f411e8c8c9254a716a4d46a97752c4749a8d55444346aad21692f212a2d5311d6a59fa17b52c9ba2a508474b992a1514d4769151aa2ba4549e91b23a23cb552c2a24a8d51da2d48aa6e5983a489859c714655d050ae67e8604e92b28a8508d50a692a7e8aca2a1222ce4a8a12d5690b4ace079355590ab1668984a8913a551374e1)
(k 9 14 0x1690ed62452cb4962189374588d92945a43549bb9618a12a31446c576244f42d2aeab26a9567087d8b503f8a93b42ea7694a384ab08c96929634ce314b3b41e4699c23982944e9f652c548574e34641fa768dd14b2d246ce12ac5f4743746c8b994b0dd5a4911572d22b22540d3535813a59b0d5ad2c1850d1b35634c1a6538e6499c20993b46c8c08ae999464ba96938c23252ce30d3086999574a68b352ce124c6ac3d88c873ce31a67db365ba3abb82542ba8c9622325b85bab2718b485a4b50dd296aeab2748284699c632c2ca66cb30b48e966c2d48aa96bb88c87e8aeace6e8d227a2148914e2cc868f21ba4649547426e6e85a4a89ba52cb335493074ad21d2254dd13123a354355cb1ac6584a8cdaca52c2ba6e8fd1a41324aa3a12a6a8be559c2578162539f6162b48b4864aa2388344b117a32414a64aa23f829cfb2a42a4a883f54d2c47487097b0e12841662851d0a10d62cca8a2a64a962ba1c25b53306923ac39ba498175474951fab4814a598a12c40994747e9822f419b5d51d3249509d3a4fb16a5b9d61c20b514a709424dc1d6a588ead2648528b50fd17a2d46285a9c2c38a8a6e6e8758295190b552c9b9c216a598fe18a4d4475511334dc142708a88534bd1baae9c68cb9e15d3545a45345090d5746909995d4d4628a9034aa2296575351fc544a68aea6a699d214b2cc2746914b474574a88d523ae78688a89ba13a2d46a966699c2558a89691512d2a695d05289d2a22f8cb0a89694dcb30b334ce118705eb36999370aea9a3f486ad2718eb2dd13))
(br 63
(br 97
(k 9 15 0xba9514547eae617519aa68ba9fa0b35344ca2aa58a582945133443426515564335310a914d3f412a4e84e8ad3f412aa6899454c90a884a8a2a699a759f613a474b38cd27a599152d422a5a4b54dc13a8e8cd16a8c84a87e87e9514d48aa961362544e99a6484d811ea59594549d1671365a9a6708ba819a529562ea5aa960953f4548b52a21512ac5d4a4a9a669f630a5dd373b4151454c905e8ed16aba8ae9514d41c25659729a2b247a2aa58bd8ba9313b49a8a6a2a7d85957726a5445d4a8a9a455370b29922ac3250d16a1c22b45d4a88d3535155a4e906ca9a38452c5a4aea1a16a748fb2242d4ba97a10d2bc384558996641d244a36070aba332b693152c3644ca262e622aa59375649d15d2ca5a4ac8574b48fd15ea68bd2542f515125bf01125a91509d14a7ea962ea455591ac1c22f4710bd1ec4c92a1691327e8b344c1312b2ba9692d413270a2a74b522ba1a66c84655d08db1234d692ea5a85754b2d27eace1fa46419c5a89115e274ab1592ca57413a7dada3f48c8a20950d63c89d09119ce13342ea15e8a9122cc29a598bd1324a85d49d089ae634ea5a661327db5629a4744c8e108eace4a8b999a0bd29a5d44c9d6a582544c8f22955929c2e27d88a93552d5d544dd)
(k 9 15 0xa593705796a588989927486983368d8d32d468ad209b16616699aee1322cc688d203759926c59a6622a2cc86aba8ea960549a22646e8b31a53738425c1922845c8b1574166649a211d1422a26eb3699a967584f4e10e94c4898644ac9673849889b15e2a25745a4d116a89aca2264c42b2374cd3ec08518a4ca264c4e92d2544c52ba4f47e86ea6a62426468aca708d21694c4898669da5882d2ac9ba2ba18a2d4aea9604d90a314a716ab49c219a574a886ea9676a3a5587582bc75a66345691691d23b4d30a69154cc2d2688bba662d4e11da9b8448b494a8c8a68599da1b30cd2ba545ab0cceb3ecb7067ccd2ac3344745d53126c36667d592acdd04546e94b2e69988e815ea6a968a9a26482e4b709d22a688dd0991ba2ba544cca2a0ba951296b9936669927d9d61592625a9510cd4dc152758a594d15d14d545b333e0a27599a7d813a75aa2574dd3b44dca5852cae9692d4374ed0cd3ed59022a4da666482e2534b71628a8dd3eceb1330dd5a44f4a693552d313a47b))
(k 9 14 0x2f51d19a30e44d191a60d52d444d371a67484545296a4dc52c474b517a14b4749b1aa6982954d464e1052ce92d48c8748669593b40b5604a50cd1c63a4bd0ba99a6a89891d2a5751192ea2a4c10d50d55648eaa23980f2669da3a49b6cc15d2d25d5593343b5310b497a5d4768d51528eb3e7d8f62b22b22622244e9d27d9190ac9f64dd830cd166262748e31891aa4d8749a62b29b8574b49c28cb660709322d44ba3213216a74a6e8996e0992542f4cd0d514a3356d0d310d54466ab21354c48a84d54d1354c4274a6a2a5085454d16a4553714d19a2d51905ea9a2d2988ac8a695952d1505ea9a4c429aa5a2ad79a67086455919a2ea9b9da04555928427a989152d54b0a6a26175535594dc29aab9690c29da2f4a68cd22aac9f6749860a89813a5330255813841d238a26ae8214e91a20853845a8989fa2da474890e92f4345593756905a89911289812a2155d29aac85351d334e14641d21d289aba226a885355d2a22a22b22ac89aba6ea321c62dc618a68594dd1665355938429a568534913742acb53a56934c2f46489911527a4d4b50dd1627186e8b51354d48aababba2a5349a89a9155dc6922a2d5d11512dacc88a8b35851d0ac9513746984d88f1665a9aa7086e8349c22c44542a23c84f0d68e9927586e94d14d5644d5310d51a22645a8a68ae9323445aa3a7095626216aac93504d9ba0359368e8a8a2a649d63d8574dd02951d324a916a2ba23a2ba534956942cc479aa17711eaea6a1a665c47a2a708156548dd16a34d7515127a6a8cb8d329a8a8244bbaba9a9d261a9604c9568983749338c618cb82ca86aa24d44cc2a466986a6a260254cd544c31692d5593a40998c524c454c35356907e8cd27a29a3f49e8b29692ce6e9261a2264ab1a412aa693d26a0d68a986c08594a6aa252c53569564e14dcaf))))
(br 207
(br 71
(k 8 11 0x2f45193d19a5e91530c13634d850bd1328aab24c423a50cba8fd21ccd3ec29a668529852ba8e9354641a6a58aea3a4c89f0f68c855c0f67ead29884eb065ac6990e1ed1d3ecbd38c434a69350a6a9619a2f4fb18a34d5900b555d352c4fb2825a5313a40b519aaeb0a0bdab21a630e60d1d574186cdaaec28699892e25ac3da627d9373b41fabc96916915eae84d54d159454c311d27a574565152d45a4ac91516922a564b54dc16d2ba9a8b508e8af5b45757b16d59d1552c2ce30cfd09f15930c8ea2a1862d4599aab49a6052cc32ba59a3a0cd23aae815e61ccd254528c55a54d464e1)
(br 87
(k 8 13 0x5049b83065654d1674f5376042c26e8b39772b29baea0b59865394335e10d286cb956226698b68899593a475a8219a0de718b393505eace70cdd19a70a32ae81d270aba161385374542828993106e88922a518b5189186354ac9a270829a709860712b26e8ac8e2384dd5745e90d2d4e90e112a6e8e33f48c8534e950c2d6f585594d2babd82ace11c63ad431dc286758c90a1946708e329c574a6823a8d9a22d4aea86649c238c2863f97b376ca95d28250c850a0b3657457543624dd59c6f0284ab186898e30b522a1fa10e8a8d5186b39c205a9baae82b25a8c3374a68ad454e934c0baa8238d133f4504e910d0618ab254528c513ea6915385375a468cbb8314aeace14d335375ec4d83343555d22a708344bc95d16a758f6dd83d8949aa03759760c873845348a8294d1115574e12accb0b6a9a564a0868cbc96d385830c09c216d4f4a6b625e56746d4b)
(k 9 16 0x575191862d51b1825d56966c22a5d5593ec304cc88a9792da8da9618622aac85e94d2521f6ba9fa5347911d29a608718e946d6909d09d1825d5b509d1823ecbaa52aeaf61910b52da5357952d570574e10dd2ad690baad216938c6ea3a7dad606e94107ea3a7dad61583855d05b5577cc7dad6e786183a51b5a43ec65aba0e11bace8e91f6b5af62f65a4534ae8b495d3859b06694d57416a66ad2b5a86c381968eaea14d46d8108a94d50c4751b196b481fa8e8eb32c0cd29ad9b02a1aba236196226384a30dd1f6464699c63355d11523a534ba8cb179286505a9061d432d46199a11b3ec6994338d695dc071949384899ba3ed5d0ba8cd2266e8989d21313ec699c605f30c1ac6296a70ad2b58b5831466b6650c6b1c60fd1c226c699860bd3744d81d45e9ba3845f2d471ad20c3b422ba4cb2258413634c7094d57462af2a582844d49b38471a32abb5e2262da614ba861486aba21acaad2cd86451d26211d226334e317537470ad22d2a0ad62ba1d638c70ad21c68c87088e96230c899a62ba16938c7596228646d593ec4549a82d55d18a4d57910d0629c2cc91b5b54b5dc1922969887e9191a68e9c60aba62a5898a82768498cd16b1562f83356b2ae619ba0a6a8624c5590a1424c53d03c99616147462aaea59c216d2843847e9ba05b284cb1f650ceb61ca708e8558c522a2eeddadaa59752d630e0eb4a42ac948ddb6a98aea1313ec619415b43ac6e8d31751a6665310d3565150cd1d63840ab5aca71753ed31282868658e13260e14356b475691691f62962963ecbab6abd864cd328235e34d190718f65acfb1b5196a5aee1433acb58618e11d6b688696b2868eb0eae82f8e30538e361c4b838c9737429c619a6b48624c38c35b4bca9616938471a32abb2e29a14d46d7707b14629a0c3535773845048d8a344d6910d56537)))
(br 215
(br 87
(k 9 13 0x2d22ba5a5870c3b0ab585a54d2a231232abaa82b3a26060956b4a620d3474a088e94124c2a26e93e11d2626982ca5a5874745a466aee8c96223250446469a3a4c4b738c3f4568bd06f28661cdd1870c91432f567306a094b3ac28257597064ad250543050d873746554129675830c334ab5445045d4b4855acaa8a1a0b5156a08d30c2aa26eaba16b2baa8a6a2d22bab396b535131672ca17ab4a627486e9671512ca2ba8c830ec899a0f214664b06055a6630db31612364359559d6905a8688b511eb0b061b35958752d1d0694caa3a2ca3f48e94b30659cb50b522a594c35a53104d4c316ab08b08b552c186a68628b5475690a5aba6ccc33062964f51d1bac194b27ac4ac229a3068ead22ba52c9eacac383a55d0668b564474ad2b58ca8aeaca2a22969e8fd30c2d2d4a3ab3b0201d26ea2ab09674cc5248caba12621c9b84547ea8606b24d1b08a9065b96a3062d660c870cd1aa28c9334416ec181a2a691d24cc1ace29a748de34a1d233565069a9a8a95d0a1434c35a422a2d5651152660cd22aa69a22d5690cca1a126435795754b5dce1)
(br 187
(k 8 12 0x169282758e30e31da16b4cc465694741bab4898883364e128c21ac3845591534bc82d4e12820c33854d5946951d4c4a09650619c2a6ad233a26a434709d6aea962ca454a68b485acc09ba13aa6a2a21a52d5d3844349a838a2a759d216a0e918a2d460a1a1c238d1d5a42825356916955c2cabc94152cfd0fd1aa374655410dd4355d44c1fa71852cb4a1a374a69d217a374768a096e0dd2d476aae2d252d973ac534594b4b220fb1927eac28e81a626cdd3ec17a43952868a5a6a374698fd38c2f4a69d298aea28611961cba9c63741baa69612ba708649372325d421c2ea4d8ae9425ea82308464951420a6887374fd1c23581e4e11ba4d98622a31428252c9b0fd1aceb1ba1652948d95d384b51413b4cd)
(k 9 13 0x4aa9a2d28a8a58e937453415d4d4dd1872e64d462a9aa5bb613353422a374c88c5534e9069d5126a6e8b98c55354b6cc1d2a8850561151575751fa5d470aba1f6a8aca18628664ad209a8fd585750a49d23f42dcc9aeab4ae62d2574594ba8ba9fa0c34f5730fd5a4dd55c52c4f41f69e8baa6ab09690dd0fd3725c48a9f6a8ae615126a52cc92d21d250cdd1433ed87604eb05d5bb5a4a599314b1560fb23c2d2d58be1acc30708ed23c3846e9571ac3741dab0a961ba384a68bd3345f6cc16ec89795d55d07e8a95d437581584375650655bb17a6687eaeab49d6c386e8a0aea1ba34c7d98606e8d66682c2b48dd3345f6cd6b474374375650dd2825d5331751d21991754cdb3186b58192668e90fd3321c28690ed986e8e11d2618a18a199275b0eb494b0a69d223ab48768ba986698cb85a8c35ac10638c5a89920c5f6cc5d4b29d60be61b0e1d630c4d90d332b99ba069aeac88a6af20e313318675aea5a5970ba9d662461ccc861d752d476b6626a2ea6cc5f1751996849b30d7352d574c4574a88c28e30e11d22d5db0cc9c2998698dd0e11a6374608708dd22451906c9ad20cb52c0cd30d4d14129a7e8a68e91d626670a1ab4837a5d4614bab66a09333ac6986e8c50c0a6a9986e9867086e8c31851ba5d49aa8274aa2b9820c2d461b66b481d2619331c6ba8b2af2a586cd3364c16a748c898537471ad61ba5d4142314e10c33a54d03853129a54483136868708dd4f57355d13)))
(k 9 14 0x2ca55b260b6aa255b76059a7a33486aba5383a430cb5a26a88595993865b486abacb87e83a4b30648c9a26565953745ecc39673ad5d1130dd0dd564e90e92ce64cc39d6a8a820caaba2f66055159c604998608305791c3336b388f2f4122a68c119a58aba71859c9a8cd0cd5342d412aac966386665673755d385191592d66ec6ed915ecbb9871dc5381ed7b11d2b2cdace0e91fa5a8668668b53846aa3205357b5dccd05b99a59c749c20fd1eceb32421c5954d1aa3665ac2d5970e905aa36b39260b5146cb93e70831486ab25ac7485191b59cbd3748316d0cb8cbb76668574dd29a435590cc8b52362face7082822d57b564989d255811b24c61aee7086a8dd0bd38d5916215a1312d430d150b3ab2ae94d374e934d69055b3626229a4c48a8eb5b5bb0564e90a8986758ee0c33847191e1d64c4594b69316ed975ec1bb1ec1d238d797dc771bb1861eca70618e128c0d557470b66658aea36cbaee1262ee2a26e8b5196758534c0a264c4534aeaee748294cb2362d4594c309311b30cb31d60a69460b3574a6a3661851865d5d46c935dce159d4b)))))))
(br 155
(br 91
(k 8 13 0x22a2d22d2a696f14d45414d252468d31fc579ca3b4c31f62ca0698fe18a3f49f0fd19a394628a52bd4d5a430e3442ce3a56934d4d4541773eccd644c1a9a45460d350fb09f4553d062a9a4f49a8a8827462992a693d454c3604e11770728d9534166708d94f58116f2be365750578c797f30d4d01c2618e363d4d28c5e4a09b2a88668c18c2b1e6182bc38472986c78604cd1ca5d457abea6a660708af9f6668356c795e57c2eec797f2bece9caa68ba8d19952ea2bcb79ca38428cfb4356956414d3f45aaea5a42cc748c28614912cc609daa885356905a4b899aa69355442cc07f5fd51534e1099aea14d5fd513b4c30584bb9faba8d906c8c13f5510af8a8b0a534fd4cc165165534d13f56938d13)
(br 113
(k 8 13 0x584ba94d3f453c708728694e15dc29ed9962a6ad21aa1aaba94d0e14d55164c1755a49a96565ca30cd0a799aa693d16f2ee3845e466a9e7ea3629e0fd1793354d27ac08668a79faba89e96526aa5828d3529a0dd53cfd54454419a5d47d14f1c2bc9fa1a234cb28304fd19a5881fa68aee53c4697aa6ad2498ac93514134c0b953c899fa6a80a122ca53f49e82854f08d10628533534cd27c1fa5ed7929e0668c15354f0b2a9a68ad218544c3365eccd1a2304a48e1535330899fa53c08944cfd29eb48898545131c2a69594cd931651af30e6e889182d18a6b361693f4a693564c4719365c3443346894a4d4e10bd9934d4b2a9e564a30b29a2346564a7982346384a795937429ed693527ac985349e92a4d43749aa9e2d24cc7ea265657f19cab)
(k 9 17 0x5341935045a89911255a260535776444495916ac98136b49a22d4ac9567282826e93529a898a6ab27485a94d27a0688b54553d6241ca2d46ea9659c9eaca10e0535692dec990e3189a8fd0b38e95351524d7706eaca535593845845356502ac468f625cc52ca34c5fc334b398a08b5fcb38d3306d2a9a465690346bfad22d2c2a1a32a535655440c5166a69652348c8d35dc5ec8c93509513523c4d4a322c1492f2a698a2a48c99a1992c2c186bcdd12ecaaa2a78a88bf8b4b2ab2860da51a52d26696716934c1a370d7f5454d56414d52ce504a85199a0cd2ce469caa6ad2146142a6a2a29a11b5349a8585af544b4a9a18a8a946c186a54d1654d54b063cbdad21ba324a30c546c67c63cbb97152d7f5342fe28d69454cd2ce16a4553d6040a894d4558328c22aa8846d8126617a37651ad2a699aa784342d2615513756527a08f2a228ccd15131434a5a4ab0a8b4a5a48d3954d564e114d14d252628b2b2e07b146a6af60a12c2594b48cd32e8a83154d27a169534b29514558138454418728c1bab89955a5515942a26ea6a0c55a460c2d2d19955fd51535130708d18b48dd9466eaa2b28604c3828ccd1baca9755451505fd875a419ab4af63154d091037575284a8a2a9aa9e1330caa9ab497532e668699ca0915941ca32a66acab48ce9a311a5fd4d545593a4c3)))
(k 9 16 0x3b4578624ac8b0a9276a260be2944485e5995251d02a421cfd5946289d22a7099219a5d418559cbaabe2ad1d0a52ea2ea5845893a334594c198f5657518315f5655d1622b2225612d513066d7519adc82e55d1753f466b06bb8ae8b4a1a1772b24381565797721d6f4c426ccd3946c82742accd0afaba5445bd692bd590c28669655a50d0b5177434b0aba899313a541066aba2ee1693354d23a70a320ba90e598585670d9a52354b35a42d22d4870ab96929c6888f1692ee5999aac8504bbade988bb95d0fd1caa682eec0aba366a690e1660d557c9d29a177574a690eac834414d5dc7310e538a208755cb484a5691aabb9666685bd593665cd3d09d08b2ca2f2ae9fa0fd5854d27a0b0b0a2d2b29fa2926a912169474574d52cd13384564d188e8cd1660b11aaac90ed98d18570b54742ea2ba2857930acd8b546c2cc55c7e97516a4785aaceb08cd866d5d166ac85c5496ccd544c23a1994c5b321c59c9891d5dc474508b51672f2b0828549355135cc2ee8e9310b29851775749108914215ab28d53f41e4a485655d2ea4c4892d513504ed0ed22a2d42d468db30aeb865d4af5642ba5d4ed29a8985d53117529a89ae62ba535690e5159172334bbabaa09d26980be56894894817c790e22c4cbab2869366682ba8693615a21a4da7a6c84ccca8f61cc4349e9364742348e95e2c41614f460d291954348ebbe23ad78de65819d26d5f03c94e2f24db4a86829caf89b695610871621624e83c8d58af59c32a728bd1f474ac232a2643a44c9361323066955f1bc1d21e49d16257a1a6588e9b20c8aba6156f0306438795a5950749caae8b38e9162c2a1a50a821a52be2559530a5945ccafa5204d8b95e5610c2ae6bb819b2e64d8ad5e42be56ace27561172136284615734a5953f45d4c89732be59d1d324eb)))))))))
(vacT 136)))
(vacT 163)))))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 163
(vacF 163)
(brp 103
(brp 175
(vacF 175)
(brp 181
(up (br 136
(br 160
(br 147
(br 118
(k 9 17 0x2f22deac8b18ac97915266b326342445c8c705cb12156172878c75e5a533a05cb7666983635511251aa3e4ac82f66aab231a43c50ac6728da8a19aa59c7298b4e409119a7c9aa2a419a2a45fb4e1522e58b4940bf2ad8b0a51426a9caa8ada0b53e458cac8a916a5c8bf18b0c6b1659da118b33a204b9906cc83749102b2664cd634ab2e4172488cd3e40952ac878bf6a46ed992a5511a53326c4878bf16a2ce2fd770489f22fc4c559634e518b02a2664952ac5f90f62cbcb060c69aa2945a8b950cb9ab20c9b6e684d50bbb6e685992fa62d674e5650791723e417d5ec5aa9e614c897e1523354f67c6857b16a19a4298d16d32eb19560b29522258d18e2d4d30b518d16a5eca92da15634265d7b53c43cb98cc8d52e6cb96f56443d512843342aca92a221e31c5aab2ce83e4c48b96c42a4ddb1a0b912a9c9891f2878c68899560f93322d58d18e69866a1eb182ad9f53d8b067d9936a558bf165545670c70428c73923c96a0bb2e45aa7216a294c68508b5059294ab0a116a8d9ca2de46ca899918e33e5ec8d8cc89530a638f20956b4c299931a18ea897266af2ba81a10ab5d46157327cb299a5c86146a92212a63444c4a9222fcb96245bc2446698e1651aa2c663922395070a12e633eceaeaac85b45a8368c716a5c8b98ab2458b2861222e436a48b425dd674e55d)
(br 114
(br 85
(k 8 13 0x588cd16d11e18d29ccd65c12243d6d1e40f2272244b15b40f2b697d12a3e852951091494be843ca7594cd1651392c452853cb292230cbf1652da6695abc8594ad196ae9591e4132564a711e588569072fc15a5f94a2ba0f2635591f42b45f4ae9672842a257491142294a709110a1422a5752fc1aac695124a2b2ae8bd98d152b291e668b615a161634cd2fa0d5122295592c2b69351592ea644316d6ace19a644ac96765cbd8b131ab684a9ba2b4634bd8635431fc5499ac78d398f4fc2f619aa89ba2b260c5fb1adfaca1322b22fc5644d0be8d22c41ad2cab38f24c95a488b28d519131aac85a92a3e869cbda3266aba59862cbc8dd5942d52510f2f2ba8988b6856a62618c695d244b10664dd2f2b28c8abaac85497b2ba29c2445087c94e2a45e45491e08311edd8a965d8d0a71422a50f33563)
(k 9 14 0xbe8cd5745b58d0bf19ab28b295d50c594aeace3322cade97d31abc829c5f8588bf2b466b5a6342fd7d0a91ba2c431620c912625fa6a07d29c1f46697660ca18c6a62b2830648b162843e95919a32e98abab785e4c297a5946685f8b10a8a4a5947c95a2ca66b5a0cd0cd34d6317e5658d0bf0ac9225095119aae80fa9c96a12a2c40fa3c8b12d59b0669421225a90607d17ac68cd16a59cd315d0912b46697ebe8ae8ac8ae99a2b25743e96a418ae8b6ab219f2cc568a9081634cd34c2b4ae8166ae9a52f4569220f92b45499a5fac24782946697e11e6983341c43cada4983e8cd2b24e5832ea634a8ada1912da61559272ae9422b219acd84885699a698c8866aba5f91ee088784e47d2da255751620ad5b45b4a79652445297e0b33e4cd62c3342845942856d2ba57ab2a18162b2afa0a11a69c9750855456d07d04895e5ed5919aaeace6a8c68c68bf0f90bf5ed75564b185e4bf53c5b4c68ad161162634b519a13129c599ba18d62c334c6ab25d4d30ad2ea2b25e45499a5faca0c30fa2645658d1fc2845faf609c92a3e9591325a816a5fa32264ac92217b464cd5751b))
(k 8 16 0x31aa8855ac65685e8b698d2446347d4946682dab19754e4a886c828d8b5bc31a489592da1315d4b50b544cb38bf05a922538a362ca1a7218d2444c4b38b330cd90215990cc90ac6b8228659cc58598c920cb6aa2075244316b49752f64a8cc8e6ad2a18e2669561222d46696d06995e29c2d48b146c593117519a2fcb346c33a5b4c69222d42242c6358bf245393556537416a4382d58b286284b905c96d60c286df8558a141d592442d434c5ab760b5565650b55d47d0ae96a3646445749c8b52842d4b68b6aba142544ad0b92723eb160d9574a8975674d515d3065d4bd4d42d45d46485e8691a2549595a42f4564d554417928d832b22fcd9494ef)))
(br 131
(k 8 14 0x16539426272aea16539489856a62b48b3837cd51da1ba2e4354e52bc0b38a137cd534c6c986ac81929aade37c50ccc9da2ce1423bca19355bce54c459d135741da3546eb1e05fa1edb9c31bab387684f4d51da6358b04a95621e6a8dd1b2618e5052967091254359432ba488a1354639ba0d5594e517257ab21753745c8d944d5118f09ea865441ca9889e97277b5e0af3940ad30c589133544f4b963c2d4728bd1ba2ba375591620bd1ba364c59862865c9314f56f34c16a2a4ed0ae9aa4c4e543d63)
(br 167
(k 9 13 0x58d9106ead2644832861653349c97517510d26a9cb3e5a4fb16914d0a53bc86a7e2321dc21a5357b4e4494a690d1c650d696bc10d4d5992f65d43bd690ed19a53486a7e5f80935eca91435a49f99a29a4d4d93ed7705d54d464326bd8868cd664d48669a96c46c9bab286ca4a1b164d6d54417e38ca515e2f667c33e5eca51722d5753b41ca54872b0a0cf94a72ada8685eca90e515eb6a9a9cace2d210d5a46caa21b25a56f1432ea16a3653558c1921466e8d9544a185a9de1de4e4b48728394e32bc5c8728e30ad3746c99aa8906e1876872aca494434928e55a46c8b399f50c3746c8669ca8c8294df1ca365351250ad2d4294619ca7795621a146768baada1ca3743946ead2365510bc967395191514d42a4518c31723b4569de5f94e27217a3245a9de1752e4668af0cd544830b91ba28c4d4830dd0dd4e4548cd38c1b55d466952544ed6bc16d295390a5544668a901fca519aa88509522a25d53537c29a52851986779560cd5442d26685ca72172a8a1a5d408719a59ca95d42940da8f25497215252aea9c8b3aa27684e5912863bd4d0d90bab062c5390b9545353ecc7)
(br 135
(k 8 14 0x59d5d15119a146335b70cd65c1da3946aaa20d51cac2abab39860d31b22a45c820c498509562e4d30e31b2395433341622e4c30929720a94942e55d38ccd65ca70d799a19a5889a9751251da24a5499a2c59731d630669be0a734ca8859c7f2e40429565396734c58d43334ed0cd06399a718245513b5250b68c5aca1a630da7286316316618b195ecb94e0b695ea8858985575673955916705d4c717e6ca6a18d17a574a70b29a616318669b4e316b395616f34e31607b3356365ca72ce719ca9885e8a50339866a84d4672e459c6698e1595749c9750c296d5645c8ae9692eaa68b4963494cd38c27e668ac8b95b417e6a86a85e9c6669a67682c6bc98634a5b4cd062ca9334594aea62b7832c4a8bf30c05b47921cbf15e508ad232669aa15d2da3e8bc8bd29a5b4bd9422c4569a62ea575191912ce5499a15e2f4588ad2da294519351523125b4874c4e339577)
(k 9 13 0xad2c4e529c21c6393d34cd786a8ba9527d85d4ed0d31569a8d7a7a5c823c2d27294e16a63986ac816aae8e520c3b4d3020cb517a7293d020cb517a2e55d3b4a709e97a0832d4ed31d3115d0871393b55905a9420d5284bea725a434c2a4fb58cc30b51b22ca17b2845aa362d25ec658d31692fce339417a2e5590bf394ed4c5770e51aa34cba8614b29a6ac88697544c16d2b26e83345aab272a320c3122b68cca6219ac985c8618cd15eb6862d6536a6fd5970c1aa579135ec6645a8d51593959f34d5d10d2ba364bd8558d330c30c2ca6698e2bcbdab218e064d8b594ba96d31cdd1da34a5950d44d5159c1a63bca716534a574ba8ddb1a5a42f2cf8a6b1a0a92f2594ed695770e51aa8c9513340e5544cd0c5aba594868b934c8c99a438af0c586758b60d5d05795d172364d3595670e51752ca2ba595a53345c8769de0e52f5195dd59039466b1a1672d4668669caae97516317531abb967594d30b52ee05a9da2f48708daca5d577394ef4c53f)))))
(br 135
(br 147
(k 8 13 0x2442b43e46e922728a51720ad3646a87d1720d532ece865cd562cbc9c2395832ea05297e728c59aa2e432265c6a9cabaaae9a8395510cd1b21aa59d510b119a162334bc86695958cab1aa728375593b5650b28b531c6a8334ab1aa728172d3ab276aba0c0ab259cc119a394b4a4aa18112244c7aca6e8c58be8c29a1695670c5b4a61428659d595941a121c57ace2b209563c2448759d65354dd0dd4d4e119136a50c6d5671590a315a2d567062c62b4a528c590e5f8c58c597d59cbc956286564c7594214628b915108514aac8c531c59c21c558de95a3c8a89ba518b962c59cc50a8b1610a6297e6aada0cb98f62cbc83745fb16e5aa256d753b539)
(br 172
(k 9 14 0x2ded296d664cd1a50b51c25d4c70668af694e357415631cb50a10a10e315669aea6686159b0c315631c31ce12d55d3b41a5375650ab5b431630cdf0ab99762c50b4a162b9aba7282accd02aca1334728e3061ade38c639ba69a2aa482bc18b2ea76a522accd17269872a321a51ca948b918b3543b46a8dd1a2b2859d991775842845c8438af59cd53168a9c29f838c2e4df34c1be21cd2b162bce10429a609f1d4e10bd34acb9672bc2bce138c15e698255a506956762c87384d50a51a631621cb39c20489a66184a8b3b1e0d2ace4890e709aa15d0cb95ed292215118b2bc5fb4a429c6b29ba2ea16ab386e8539a60915dd6d62c5dc5a9720b50956955d0ab16731d65384ed05a9c23e438cbd0e118b2ce1c22bca13556d0284d330c1222d58b38434c62ce131c1422645e8952bc709c66ea2a9c8394b11b212a2c65599a1673746c85dcdd1da698528a11672ee294dd384c70a505d4cd34ced05a4b129ce50d2830d95284cd385290870d31c2638698e52f65442c4a895eb38728589752c66699b1c2ab8ba810a6e8b39125ec99394af18213e2ea5099a698574b4975335190af3857738d4d06344fccd17258c370a89c643866858ac61c2c58ed0aeb3e22a19ab2ac67182c5632e59729c36acf8ce95d2f2c58c599958cd38af163332544b497b1c4b19ba0e119a2bc6a8e258d5d0af0cd5a5250c59c22945c8cd0dd19a57a2acb98e2a25342e42ace545416331c579ba1da394b1aba15617231c578a73851565d070b915d41c5185c8d510767c5f0ed0d53847190e0ae9513746a8264dd19a2f46aa2a718534dd115354e10ab11529a2c4e313f2f6574d5394af59d43)
(br 152
(k 8 11 0x14314325418ea49be0af5756719aa182e44aaba3353f3840a7335492ba2ce18e59ccd50ce30625752caa48334c51a616513e6682bd6559d4331c0d35d4cd0cd1468a859d152928a9652ce66a8622a29460cbaaca9c9c66e8322568cd0ad1c2aea520b557432eba9072ac2ea539572ee71a9214e19a0b2af266a0e559670b18af65cb696738d433940b95759165c8738c5c8d906cb16ae8c58e33744a57318d030d7537cb902f57539470a523047297e28c5b57716d0bf6cc5958b1922e5151293957521ce36455719f0b986396a6e8e52dabaa929a859ccd18a12a2ea6e8df0284b299aae86ea727098e394142314cd1c20bbaea0a90ad30cbf0e115253aaec88548a70ab2b470821ca71865dd352f63c9ca94855c2c575304302575850c95945dc524214c934d753343341756d4854e4dd034d7559c322b2829c54962b1aae5dce538d4d)
(k 9 14 0x2bcdd35431ccbb7a4540bc8f2699aa4541bac2aceab8394cbaea9a87686eaea395490bf2ee55cb39750608baa7276a5217559cc75341b2374c71af14eab8d3975072a522ac63962a68ae91526a18a2de6e8ed0a715672aeaa48634cbaae2c49f9432e56304a5a729c1cab0872a5215d3b4d30e52ba8caee05945a59729c2d2718d931d632ce92a8606b4cab4a18eb9aea06e94ec5abacb8ba82fd5d15a71aae16f34cba96d05faba728c71c62da0a11c65f4d35740e3284d30c7315753b57716d2f65942eaae9a51755ec5a831575595c127e1262ba5d4c715629c5a8ab18a5b5750ab1c68ab720ab37c30cdd0c32ca72b4ad3ac6a4838c949a650c314d398e18634cc7a0e1c6315571a518e0c50a32fcc30d30a1314ed4a41492ba5d4a10931427d82bca92ea13e648fa6982bd5d12532a5ed690e08fabaa3271aee1c634c7289483b6d2afed3ac60b395a71aae0bb9925245dd1938c2f5295d56d534cd0a1aba0a755ccb9774d429c6397753406e98eb1865cc30d93558b053b169caa20c369c314c71616054d27e0e329c32ea898e51b0615d2ca336b6aa22ca1151cac58d505c8d52bc43aeeaea7e1b23942c2ae8ae9294fd775341da15e2a2638c3375650d50374d359410e6a821cd53755d55ca8b1653435461466d6556cbe8948579c6a6aee0428a52bc294c718a6e8b28c53b4375151a51512fa55d1519b574d55b53959c17731629d5d4a415655c21cdb90717918aaba5231d811692f215a2bce313f1ca314578c34a4254c75dc2eeb08b297738c6345a4c35f4694e09654a5635341cacc8b19775343249f865c71aeeb4aca2522ac718638508b530cbb9651c42bd5b57549334e1))))
(br 140
(k 9 14 0x6aab60d32ea1c6585513342b2579390e32c230d5109c922334d33754d0e506ead2418fb0669b22fcba9aa5b4a6a7214d59492ad2bb89a94d14d384534b28cd37c26a9cb821755342ad355e420c55a86538b282ea62a9a9cacea7820d4f2b20e51355e54f29c574a69350c34e42deeb8fb53d773bc2ce5dce10c6b362ee644252bb8ab2bd590c596159cbb9c272824d6131a5d4b48b09ca0e51b2545ad0d53354f494334384af0b4ac2a78574c6ab23165d54f59c0334e13158d46c0ae9b55a4c699a70a52bba9a9f80e51f66aada5346e8272be96d4d4b953c5344941753bc6eb163ed350beb160d317e2b4d54e4a49cab689a94d0be8b69aa7297e3ed4f30c2ee644e50ae8b49cabba4a05f471aee5ed5d29e72a9229e04aaea634dd46c948d198d0d32ea588488b127cb685f87daea18d5d4d35dce3534cd05b4e54d4a685f46a98d3941c66e8e5594a6ace0a4aba5b4e529aac8c581865f4bb9ca2d55d52431a8d8d35346a99a70aae0cd25427cb396a31237e63466a361916746258b5bc625613942de624c0870d6f18d355510bc9a16b4c68bf19ab09ca1755445e45eac2156ae9de92833246d5b2ba6e8ab85ecbf2e62ac55cd308dab655d895b40b5264ba98b2f68d8ab574e54e415a6356706a95159c604c68d5564dd0b28b52ac334b39caae819aa89593952550d27)
(br 125
(br 171
(k 9 16 0x4d565135354434434d529a594c10a6ab24d57706097769435597312b4831d4d0a94e46a8baa6ac889a94d14d1ba4d5751356445349a8c71ba182364594cba6a525750b2b1646c34cbd8ef6442f6c88d7b0abea7ab182c45f8bd9912fa5953d46c29ab394a2f4508529ba15a3745e8f65953d0bd2c4c706997e59c5744e46cb223053d3556d0a88b51829e84a8b5142699513754d24a2ca5a8d114d2da5e9de14e1824e4a53b4c718a1da2d462a3615162c9e8c515d524d5564c30b29155649295d0ed18a162a78c8ac62ca63458b1621c77aba314868c68c716a314ed565390b114f6442fa0c710e6f8bd1b24196d53c594c696d58d754d4b919522a1b229a778b29a6ac88a8b521aba8ba8244a762c2a43056f30d3d09e9152a410e3e53d0d92baca8ae96a10a3745aaea6986987caea9aae621a1ba698ef5a431c868768c109a98e779420bf2a49a9c6065cc496a6985d4c74d4dd1da22a26a26a4f4bd2a4e321c3bc768b28a92ea8682f5752ba455352e4454284bd0548d34f4d909e96a574609da1a66e986c8a6208694f2845c8c894aba85349eb22525630c8b2e5b466c76a924945d4bd85d59758c46cbe97b1a52fab2ada9e9520c7534a48b29be0a72dea49ba628595310538a11ba8d85f5792ca5a41651b4a7324e35345745757b2ea0beb8269453aba5aa9216230c5b549021ca72c46181e59131a6aab21aa7ca7a698508b48c915a284a7bf20d5186314a10a791e24ca930430c58d6519b434a7544cd06e810ec5aba6aa7206cb16b28c35343641dab296a15d2d44a9491ba314c3010ec5aba9c949355590bbb0a594ae96d2a20bb9665bc53abaa480c92b450b228d810e6495a71a9a668c493909cb4ab18ae8365892545d9651a419146d9f17d58c7b19116a14967c0d91e4b31762d58b574d505a8668b55f48f0548872545aa3616512ac5949354c34f4e1)
(br 159
(k 8 14 0x19ad28d32620e16447cac619a3bc2ca1394c4dd34c7796a38417238565694870a690e62c16a4398b4f45d4b4a6227a33421a66ad2b1b6e34a6442a2d2824589574668d90ae90e6ab160669a6c585a8dd13d384af0af0c599a1ba579a63859105c8d31c2c583b4b90c6aba6a90e0c698b33e6e8e12ac5c95ed2ab20dd29aa18e11592c2594a894d6954f59c31a66816a508a91dc5399a6986698d50d9b0ac95d2e466b4a0930ce668af0a499a0b521c488b48913353134c59c2d2b290d3343551550cdd0d305cab20bb1dc564a729a66a866c86c822a43ab25c8c88ed2d2989de05aae669457aba36435432659d5d2d4434d95640d9152c6aca2ca35549169534cd38577)
(k 9 15 0x1c62b2668a89c22ea5446c8699510cd18a57ab216121aa89c2a688a8bd99f2bc3546294d385391392a24d40ccb3eb68ed4e41ba9ca6ac88b1a860565992ea33af62bc5d4c08bda9a8d82eabea625256f0e118a2b231515175434384a197b535695dc5d4578a68d51da434535b91ba2da3747694d6442a45a8c1067cb14545a95ebea72048a2ae1857b26a8ace1525dca89971829c93529a272534a88c160c9514d0d68dd5d4b694d4e56708a98a544609771152a2a1ab2152544bb83555150ccd0b11da22a59cba8bab4ea682caa699a2f68a93950c5d48a9652a41772ca2c4c9152ba86ea729ab22434a88d516a5dccb86e8bd322354bba6aba9ba3045e8c31151529889895117a5c85494929a34e645352a2c1830d3959c950e32c450ca69492a266afa2863142863145e9753345883354318a2a26eab28a8a18baa725450d0bba86a6ad263a9e17d1653845cac60c11522453d30c0a4ac69e9862922fa9ea6263833e46cb56444d4a88a683b57d29a3045e9860fe5c816a2a5c75f43b45eb2e43aea0832f45d4ed29aac829a4a8a51428a89a80c12557530c5ca2abe9692c4c753c4949a831cc15345259f15d29e5f86a8c729a0c76dcb7a9eba85748aa920b9455430c306098621cc7535595dcef)))
(br 180
(br 110
(k 8 14 0x286286b29062ca30c2de98b122cad9855959384a88b78334e10cd16a5bcc52ad9729c2de728af17d2ca534869c22dea18594cd2ea4e4a494d6bc2de728a32fd7706694d3227095108350c332644e12865d4a8b861c22b266850c50d99236544e118a519132acc70a499a0bf53cb297531ad99974c4a71a519a6cd7714d2920508b1644b2a9a668b29952ea989a609f29e434b299a30d510a694933418aa68aea72ac9c2ab82ad650d31c2868669b3312086b66668d9a6269819ab7aca19a86a860d55645bc8699a70aee0c8aca708988e146c544628634d3165544cd1c286aae9f8ac85bcbe9753341c26a8c758d49034ccd2a239462d8f2ac19a709510509c2ab866aee5d4c7535070a508319aa883154f0b9ab232e14662cc699adda860e19aaad8c52fa62ca1a7218b2de53c9f99a2d53159418e2ac9f96a2360b56d4c298e3553957527)
(k 9 15 0xca965384cd4fc624a782a4669774fca79c238d3109f9572ee70844ca93142a26f8e314f27e5dc27e41cab92aca8bb8c729462cbb89fa5229e55cc7594e13354d02a25599a70838ccd262ab8544df0ba94a18e5dccd38c18e669c2a7a2a14338c18e58863a4e77a4a0b099aa68a78abaa27192715929a0bd2ba9394d186929de04898a29a7795153c5644354f4fc19a628a6820c498a1434c553c53c989debb8a695114d14d2a261a9e1774342ca9490d6cc2ca5f54f544cd10d18a3bd3155c18a54513262839ca5f850d771ca0948c75357730c2de2de8a95d50c5dc19a6fa2a1135bc334ba97d5dce5524694385510e11a544d610cd1c22f5290629de38472aee18638489839462ab21c28995631d7f5350707296229aac82f264447b66594e54a45e434abb93e594e3534cd0c59aa0569ca31ab2a9a6690d384434ba96519a98aae0594bb9953354343419f2c4ef495270e105aa1a0589cab299a38487094a9a494af18b0509ca988a18214a1a525399a1aa10e21a5399a70aee10d142728c8965053b22595290509aa594bb8a7434594ae8d51b32a2869be6686a858cc591e5dc5948694e669c2ab80d091e29ccd434e102ac5e9622fd253bd274fcd3))
(br 185
(br 110
(k 9 14 0x638c34e426244d3934c18689aa21a631434d914e4ae9752a215162cc75b40a734c63a9a18e435513344d4628c49a65dc053a9a729a63151b09ab3e5d46699731a86a6219a26a2b24f4d318b186a898e0598ee668a308a8b54f5892ee8d8332a4aba159574bba72544d53855714d167010e6a96629d6762c4e5773842ca0a72baab97734c70a362ea5950d4c53f09a8d555c010aca99a2d4e1705492da4d467d43574312594e12261c244c8302eae1b1ec5943226b6aa28383255d0ca9a1574364c6acaa183e431eb2ab21f2b39061c35656d1652ea066956b297521a41a7ea88395971131065d5514d4384528286d2aca4d4911ca2ba0912ea7caa2c58a8afa0955745656526a2ce564d32ea16536a5755922659cbaaa26382cc2cd9717ead818ab295d60cbaaa28d830cab18a0fa2c4624bb90e2fa618a53950d0508a3704868b315d50c57421c519752cc3325d4a316a65b2e21a62ca18be34a2cc4397e143594ba87458b1a65d55d59cd54e527)
(k 9 16 0x9395629a0ba8cd435572ce4fd312266f8172aba6a7783353f0d9063a0e18e46c31c8db36ab97718b2ee5953f33462a9a15724ecc9514d42a2b38a8aae2a25353f454e1067cc35642b25355d03558b634898c35442e43547692215d564b514d6353959c19aa681ca5f57767c38230c38472aeecfa9a33ea1aba1ad5b4535592fe59d5141c1de17e284d515a2ea18e9e9dac58e51753142f418aa69ca2ee768c70c509eada4e4a13542843e53d21a5cab20e51beae96d0872445088708527c5b5773b4644322bb9ca27d291bea68b686a90d37d3d33426a19a869be16a4e427ab6b0a76859c910ad30c322a699a2b2644ba8c899a8d828487434e54c44346a8618d559c9a8434a6ab24382ba9896a2b40f22445a85a89121db33553d0a48d22d44f8d50a49aa27ad28a493d654a10bbb2a2d46195a29a5b49e94e669c2ab82524394e18b0da96a94aba534ed0c5aae0598a721d771771aa62d573341771aac590eb39c22ea05890eaeace13d21aca8e50ed0e529d8b1952ea2c45d49eb1243aae2921672d429c509ca19a70ababba629f83bd5d0b09752bae58668b92b53f2ae2ce31c2da59486b1eac8b28538f96342e46c97e2ca434ae834a3495a35470b1ab383946a942baa7ea8886859ce11caae82d55d0d90cd6356550d3106b4d92fcba98f067d6d2fcbaaae9a82f25d4ef1c29a90d0b695d644574be8aca1a5a86aaae728594beace5d429c628ae90d2d5593b53949cd3))
(br 105
(k 8 13 0x2baa685b415eb69135ed4d4e43945f869423ce54e5671514f4cf89a853935272588cf8a8b5e9e83553d15a2c40b13553d37cb958c1c1316ae96d69c1cac89852da6ccbd9da316366d79ca3165e4e35dd4d0589652e45d4b2a523e4b6a7a668c594d19f17714ea699a08f18e5a98d0b50cd594c31aa9e9c2ab82a255c5aa7ab198644c9885ecbaaaec88abaca508b11aa3e58d4f431aaba9a669be2de2ba5ed4d16f5241f255cbb9795340e0942aeaf655d49334e50a69493946e83354d2a28a80e0b02aba7a5a82aec096a9a89ea2a6189e844d5d2a2a49aa70a0e17e5449e855cb11434f4157534b10d7aae5bd3d30d630454b117ebb8a49751632b69eade989de02458d44c3e4bf2de0e51de2e59105cb225f83956f0ef62c3bd5b5d5574d42bab2858a4a122a8a8619715d34a6359b59c316899792ea65d510bf1a118e2f4cb98d59d574e527)
(k 9 16 0x315392ba1151cab683e54d16d524cd05754933414e67cc599735e5985394d0c714ecd9429e967385570ab9ca0bd99298a2a306a88618b39c29c86249a88daf6bb8534cd55cb3870877226638c528667cc4a7236e5bc4543baf6bb830c7755ca885a9892925d41ec624e14e4c71bdaf16716731c644a189caee59db10ba94659c1c22bc66aee3b827c6a9462a28996731d7b0cd55c50c5dd7b2a20cd434b797713959db10669673855775c544b3939063a2a98b86418488e11312c42a27c9493346643b4ba8e5072b3e146bdb129cace2a22bc59ca89c227211b2a2708c3454a31392a2898a68c9334c72ac24426a524e514d335570e50c560d390a7544bf53c286544264c73844f4a496a057956a69ca1751512ae7ca9a4f45b549335070c0aca57416ab2a9e3320ab594f95441067c82ad8b3127285d4b51caab82641df2ad8b1667c922a8a6a07297577d8b031d9959c1913548b2ce3959f55c0b1146558bf18ec58ba9da15672829c4c84c98672a1aa782cacc8e559d434e527))))))))
(br 148
(br 135
(br 112
(br 102
(k 9 13 0x2b414ed28ae9630ccb1658cb395ab2862cb195a729be32216332259d65434b68579630b3aca568c698b1972eed2942ae9aa14e16543414e43aba5b4ad0146c590e538ae98ab0815a2ac6716e21c15abb88717758c7743459c1a1435771a159c77574d54fc6746755d0b716133aae9caa4816a3baee2c663834c65d6329c2845388331cdf0ad85f45295a2f26a95ecc8ad9a631e2956341c214588c30d0af21422b45a8c321cd5056b42314418372c5ada15629da1106698568a7394df04a90e5e45f430c438f215a10e6195ecc85e4ae9425f4d341d670a1034ca1674df06855d284d516eaca8a31e30cbb9410a70c530dbd0285415dc18a2b4a70bbacaa0aceae8634dbace67c31cbb85cca7282b3b9e2dd451a528a0ab69431d693142b4254ca9452845b8ab186bf961315af1a50ad6045fc255916351f06458d594a2a62b182b45b94e09529d070c30a08ce5690716ebb8514568c312a354a155c20e2b42b4c6aca3555d0df0a13542bcbb8c32b54559cd30ab04a91a518439312825b8ab8b395723e5dd7d05fc6b29cbb91f2aeb4829d9f2ce645412b4106234a30c79575a4ad16e629ca2ee21c18a2545b5672bca71910b3aca3147d02bd9b32231a515411941ecc91565395a0ad142bb96d05a4ad1b47d3541568f85dcab314b74fd4d)
(br 172
(k 7 12 0x14d0ce832db559d4d0a14d4d519b2ee17333630ca114aa686142bcd31a26659d254ce96930a5b922e69426947342bc6f9a56748d57432c3ec9509530a30a488c28f250a9a6aa8a03c8af0dab6a6a10a3ec6a45b95710ec586faceae8469690831772ce57942a683c88d3b5390c285c8a14e49faba0578c9b1eb9ada1be17732ed2a723555d4d42726f97716e7696a29211aa2829a524b137c21cb296e5386885785b8af354a532ce5)
(k 9 14 0xcba824fcd513915d35421c2d2db94e72a9a1be0af29c15e5198e14d22c35a0e628a695d355450a69ca86841c6a93913957545057af26345e4aeb9a46431c2b57720ebea9a9a815a435412ae4d410630cad534e516913f14d5dccb830ca755ce528d910c89860b6b0a6f59732ebbb0ace96535462c838c298b2da594d52d4354658c58b12eeb29ca1aa1412e66a97d2bc654d49a12825dce55355d0504d51da18b2da6a96aae85dd8d08743432c6a85690eae8b9991534e54fc5b436a6a58b2daf081af21d855dc37c4a8a316d31243b16a08bb97d1771a930a5b54131a6aa9a0b56d4629da9c82559d0c6986c282d58d0518b165d9d2b4674568bc99d254c2a9a1f234421c3c98666433ea099919f11a1b5b91ac19c4fc2443695e4395ab68634382e19976746356d784674b685dd9d2dac5864dc11b165d855055d0b11460df2c4b6b322da468ad0ad5f4710ad5e46485e4be8f967c1aad89a15754d2bc0e2518df10722c1165f54d036b722d4712bcc331431a2c46190e08d282538e097d185504ad53415e10e2bc830871acad35430c29c6186195a439be0796f4cb39410a538c317219b2829f83f8a93667295a0ad16acca0e0a1664638f218623450872833a72bb8bb90a31ca33b54559c5945284a8c598930a33abb8568559a6b39aa20e5dc665670509a658cd52d55d16301566aace69aba0418ee5685198a1792e6b494e18a5f5673954d07696a1a52ca574594ae8bc996cb94d29c0ee658a35dce5524056b162823c9aaae810662d5d0bb94259d4d354d34e513)))
(br 114
(br 137
(k 8 11 0x33a62cce8ad6e4beb4e3726745e498acacb8314bcb2e6594e08d18d5945894e15a618cb03b95a0569123458d464d559c5e4d28b49a57acdd97308d3222445d56569c2f6628a919331a2e65f55d05695e29c55aea69ace14618a488870dd8ce21cc301dcad34c548518ad314ed0698c5574644adaea4caeea685f4c49a52f617d6f498a6a26a2fa5957b69c37a4c5350bea6a2346742457d2ba6297932c574b29750c52f24c49114a3365947d37d9729c10e1dcad14d0ee658ba8b785f90e1795f4774d4c15dd49)
(k 9 14 0x2fc534a099729cab865ca70cba923169aaaeba8ce8aea7e4d45dcbc96716ea68ae8b38d35340d56755705359d55ca732e2f265a6a61ab20a72dc14e5b9a60b295d3147d0b718a0c5695612ba92aee0594a7644b49a60a74946085396ed2ac612515a5ec5b94e056a4a2dca765c59434cc6b22b29750b704892a2b4d3574d5058ca917ed2975495775042e65b8890c530458c235595940fa2ee2c4b755c2145896337d5d5242f259cd32f618ab1859c5baf60471061dcad16e698518b488d106928b70a91467698abba9a6684946a8698bf21c518cb5dc65c18adcac605887b69ccd37c26ad3a9a32ca70d399a30c4d4334b765c15734ece95a2ee15ad38a733415ac58af1572ee61a6a3585dca319a1aa35e528438a730d350674d52bc29cc319a8c8fa15a19637ca685f99714eab98615a37c518b1334c55d44649a84d4bbb725a4186334579aa8cb3a31a4d4538539772dc1a28c823461977295356747d03e89514e344c30950b729cb299abcab20b297929a568cb1be61849456b7a3b42bc29cc3315970ad0a695a354af03595a15a6a8df30cd30634ad21c34c6f9860c315e5682b58d355650c30af634b54656751410e16e21d412925686198a0911126681066695965d630a2ace6249a90e5382ba4884688b2ce6197e2ee4d4a332c26aa49820a721c1752c48729cb718a305b3175167595891750c3162bda92056986628d30c5163186cbaeaa285e98d3166042f4314658bf14e6182b591056b22b2837c588ad6458d21d7508d1865cc635915653555c16730c5795a30217ebb8af2dc334ba8ab9860bab22b38bb859ca730cad0872ee5b9a6d980b75fd63186d38c69bf5dc342a09653226e5670c8ac62ce2fc2ce5d4ad18253986abaf616317f10e5d4c894ed3830d911916355703225697e32cc35dd3553531))
(br 118
(br 137
(k 8 12 0x4d45b49a96a3c8cd0b704f98a2dcb526aba8dc9a52dab18186b38b734cb181a6b398618a2ce69b36ba9be26a3145cc2b4b9b1e5b8d30b5028c63284628568fa5bb2e18ab39aa13e6a8c55dcb38635675141562b45b85b942bbaba2ce314c298216e64483863cb73541a6868b71423157758c3e4284bc8cd2dc8386982958510d5b4c119abb815a30466c8529cd30538ab146dc8a119262acebaa9a3124d4bd9a7182061b029aa0e1890d366cbe94e30c3c8cd514ae8b52c616e4d57541c18aba8ba90a4d4c165c19a838a30668b55d4ae96e05bcdf9c96f45ab5e9a85b8c0a6a16e2ac5189f3157530577524197524b38698b7335750c599d2446682dcd310716e5a834cd516e66aee05a9be354d359d5d0b1ada29a2dcd30d30539a642ace0838b758d8d05097958c29cd32159751541)
(br 102
(k 8 15 0xd35d458c58d8b017e43b1658cd534c62aba1612ce58d2501dcf967cd50b09823165b82fc9f1f21aa6d48755c114d533ad09c95d557182584acaee58da50dbaeab9ada18a5f42dd95062b3a18a214c132ab68bb8b706188537c609a616d17758cc10c337cc55d5490cba4a0254b3aba699aabb8b70c58638b758d8d0b39aa2dd5d0a495d37c6a8b75d56d5042f22ae508c318d59cd3055cd328429c838b718662ac617b2dcba89095d2c65d4284618ab16e10630c5bb4ed98608b72c2bd98a0ab3141065d4a11566a8b734d7716319133ec086096348419b2e662a923e5755b54d0b187917514e5bb2e06712516eb193f1771632eecbaead3858c8516e1be20c518b75d4b531435424a3559f58c69cb3a7e1022242dd490b718a7caeab6827d710ab96753429c62aea0a72d45590a6f859c448912d4558214871062ac5dc5b55727c5dcb38b51563b9426a8b734d45)
(k 9 14 0x5cd5905196ecb828cd5083146bb82fca319718e9093e18e5dd393142ee9f96305b97762c62aea18e06ab72cc9754e428c6f8d52d5671992fa1be2b59b4856d15d1821071fc628c15d41822dd6d0b518b305350468bd5b4304b7062da5304baa6a9cab21392d454854a6a06aac69aab2063a4a4e46aada3156707f16e31575514b90615210a5322baa9a0c096a3c5750c14854902a5772fd4102fcd517a14e9c860a926981aaab96a112245a5194ba8ba8bfb7a2d4bd9423165c98219d065c9f675bb2842d4bf3c455ccb9774e535564634de8bb9975d42ea5ab220a717ecc97718b2421aa438df6e4c8acede8c697517a64417a5f8c11a2bbab29c826a3159f4e4c09210c1242d28608609211e4314609793c5755340b396aae9a60b5575752c6a08789811820c115a5a8c52fa9087889a98204398265ca118b2f2568c52d5755256d16317734c4d45a8a922c5181e2b6b1a0f237ccb8549c31161b94e4795b5990a118a2b42d4df34d6705a8b94e41426a9a6345590694672ce65c5398a29a31cbbada0791425a89118a17d5dc538c716d14e65d572b41acdf34d210224792b42fcc5029cd31e451b2e0b555cbb8568b91772d5670224ad1e410e508ad1be5a9a60b555c3c8b3b7229a485773156d06a9422de65cbc8f22725b4b54d575514c3)))
(br 120
(k 9 14 0x8715e9cab23356d18a0cb59c564b69860af565190b18b1a422ce22c51aeab685757717717732cc31751825f8ba9469898a05dd495d4a30a71aa3045dc29c851aab691a053982528509aa8c8578c30bb95e519631492ee6098a66a9a28229ab686285397732224cb1ada2ee4fcb18bb96d204aea9a27e5d5413352502da5391a5753919d18b4e4bd04398f29a5099d3540b555d750bf2ae14d2ee2f55732ebaada0a135405fb4a21d7720e508a762c5b4196644cbaae6ab3aac98617d2d41821825eab216a304304a503e96a2f4c35d5570608ba97e2ae5197aa6a629a859cba8ba96a0b3a4a41c8d2ea668345673556d0ba96a04a946579753345b4668c28952bc5dc6889519aba9aa8c8579630634b6a0e3eaea17e1631f4a6aea37a30a5fcfb19d62d593553510714d177574af14d2dab18518589961aa146354af31c1b322dbd06a8b122c49ac683b3e16230ccb95d12508d1aab68f265cbe9962da5f5390be91a19b5b4bea9a17718e3c8a3162aeb7a5793f59c0a4946b68fa2422e69aa9a3357531545)
(br 111
(k 9 16 0x65c8d0ab9a65cab20b765cb3a2619a2e4334b3a262262e434c5b99ab6a822c608d1a6ac9632841a62dcad069a4250a262c6167242b696330c272539a720e5fc4e4ae8b28a308335461aeab3a26628629592da5a421c61aae16e2aea48f95d40c52f253a0e5d416518a538ab574085574a7156baace1312ce538c318aab9a62fe14e14e2dd7f69c5fcc7a0e0f9152c88c555d633354d0898c32d42dc32e59d5d34c65d633341aa3151314a2c6548988b3a2660a9a1aa31434c18d34cd52e55903c9aa2a4628284d515b32e62aea16e27c629a618e634b098289a728682844fa3214e14ecb854afa2845288d5b45bb3a2fa46420c558c365cad0cb96e32e14ed3a32ba8ce14e020c31a62538ad2dd970b733e372baadab18448684ba88359c10e4882d82e90644a62162234488d6538589752e4524b68b6a9a34e186d198d162ce94208324427ca08b11861025a9125685089f04f9672ca2d8ab0c5b4e55cb39650ba5b46b29c8534c242618618588c3106898484c322d9904fb3e16a1b48d12220c1b4408912c466cb490a53a260b392122c6b13e619a616227c66c3356562c1a727d9b19720e14e31c6d2ceb2a2609f41c22c51ace61aea2ea06b19653831d6520d1308d0c62ca418c33356331414230cc516e0b72da4888c8b733430c588b722d99065c832b25b8c558c32e5684296d31461430d6d19a8caea0568b3b0aae96d2e427ccd08b08711635986699aaa2858d4d197272a285b5576442ae65c55ccbada618be830d7d2ae574b54c432e6182956306d30cb10b50b9354875157505c830d6d304b519f0bf96f31ccb90730c272c689ca1a5c95d3555914d20e0a7594db90751458c60afe2fa17d2d5750d78d520d452bab7830c60a925741426a8a904198a1ec1065b9aab19755159744d35)
(k 9 14 0x16714a5d42bcbaada1815b4ba859c9894e6995a2ce2849884a9751f4c10bb9675042842e457ab22ee59d3f0e7b16675772ce89810ec58ba8b16757716d59ccd504d304e4ae95eac846af65b4af2ea0d6284568c699f15a559a68997b2da5d4c10875e450967244d3484b49752721a6ae95e15d234ceaba2b4d31192ea3e96d335772aea69aa01dc9f15624cd514e6981dc448875dcb3a8219a5042ea60a9a98827c559673342a4604c12ea34d4d0a315234d3944d0d054a7e1820b934d395640ad65c65d6d58cba8bb860aae574b1a9a1575b4534535792ba62c19c238ba95d1dd6d5dd3f335250b19775b4262539a62ce1672bc54ada5d458cba859ca734cad5342b25a8c70a9294688c588c8a91f41a6cf9755e4cd4940af332cd9b959c372b3a2619a06b2bcb685a99a3b85e4b6b3e19362cc296d5748719f2bc668b95741bc4995a185336ae8ad6cc2e2cf8cdaba38656adab385699f15d33eb3b2e0b55742ceae8ad2e55734c18d2d5672ae2b2335cb0cc8951a2bb82d5e959d9f464d5514175172ab96a1975d42ee565812eaa68c58469754c5573045655d0284bc98234d770284bd65c3545e95e34a2f4b9565390ba8fa10e55cad0ba82d5596957718b55cd551535))))))
(br 140
(br 159
(br 87
(k 8 11 0x145070a9a514cd14529aba853469962ac86698d2d4a68cb0eeba8588d5564b76dc14d2daa28f5322588316a6a8a575750e51821266a8cfae61c62dc38c708ee5584f95d224e516a1aa304f107714e304e320c0da6a8b70d52d4539a66681c6384cd1e2a68e50609caae81cace91a11a0fa669aa0d533e4f8cb0b71a270a9aa2ab2bb824a66b1a3c4ae8334569ea3c5450a699a394146668f13d5910ba98d3d4372b695d1951621be2e48d0569a66ab1aa296a0df574386c28cd53419b282569be0ad634b69aa0ab2e6c999f3366843545685b8ad334d35354538567)
(br 67
(k 9 14 0xc166c3542dcef1ee37d4d0b315a2fc3365cc5d17a5384888920c2b459d5d2fce50c597317eae9de12678a4a0518ad63428c418d32eab49de0d51f45f9253c54d5dc15d2ee9286447b98b5cd9f386778cc94d2ba78ada6680ae92a238d3534cd059859d9b2e656b16729c21e21852da7082b4e12d422cf13542b40b32d456b16ae8234b72ce529ca17931659ce10a737c7b8708f10e129c5dcba8f72ce2ea62cb711d731a32ba0c5aceaeb1a38614262c893bc24a48977177224e50930b3ae63bcd53c4830488a71523485d16e2c414e2a44793e2c4df03b89546c385731de6a9a60ad66c5e4baa823545dc8917716e77867cd53c4bf3354502b4b70b12ea0cfb32b697547d5706714623eab8ba85199a67c292668e516a568c889119677aeeeb90617a0913c54d051906668668bd29acf83354d3bc18b55ca4aea2d26354d0a69ee18b2f2524cd33a535752cea295acd813e284779aa37c5b99a09f1426a8b51be2dd6d0599aa192a298d04f8a112a6a8df16e66a9a698a28baa922aece8ba85385a8e11aab3a8ac688f9755b42442b43c97529266859cd5175264538cb3c54d5ccf5)
(k 9 15 0xcd0d5564564b50a29ca34da70cd8d50d35b4cd0d31f266d450d308b16628d9b3d55703e56d3340cd3959b1f2a2817a2b48f27c0de1bf34d8d23c28c459decd9ea7b834ccd17238429a2c46997317e928f91a529a6aada6682e4519aa3940d569c5a89f63434c3b96266a8a045a8a6a8e5385570b699a15a708528cd0ab395453dc28a5f83d4534e15cc6442ac519c2e182e47a9aa2b8df8728f570c0cd2c5c35743d4514ae9c2b99892dd67037d4d1251be698bf2e637cd51f2b699a0d53365283e4cdb1a11e66cb1335450b98d32dce11c71c72ea59d731a62ce28d9b3d5570a51893949282d4a51ca19b1f2c684796266a8a29a63434c9f059b365ccb13d4f762c4b06a83946aab23dcb382dcb39ca56838c59cb53556d0f11eea694aa2829c568b31467283d9de29233a5e47b0c88f628ce504f8f678ae611aaea4a574ad16e354930ad1aa598928e31de5197e14d634a28b504a8c53045b94e6983046a9c63e47283d97f17e7b9560d29755358d077a9a3dd450b708316628d9b0d51ca13e3dd455cc38c728f72ac7d0518789aa2dc56a8a5a83bc7295a5742dc3b8c89612f259cbf16720dd7031abc95a2cce50c692628cef1e2cd83bcad5cd2512ccd06298b2ceae82cc669ee564b38518b52da2da669aaa28244c50ad146146538a48c55cc524628b70ee29cab1a666a9a7085a85b99a0b39ca2459d0ac967394514916343549288333451466a9acd83356d28a2f26156729209130aa298d1790c7b3a6556931a66a9ab9819a4896e17555cb38a29752d2a695a0b3a8a33479354d33d577)))
(br 171
(br 154
(k 7 10 0x1e2b985a9a61e25f837d5d18b2da609750d31ca18d30478a9a61ab20ba9be5a8c515a15a3546a9e2395750e55641cac59ee5282b4a6aea0e55cc5d4bf13c1aa2b5755b4c35140ad6659f1ee0f72c4910c090608d2eeceab20bd03d8de56b5e7b9ca15939469816665b5e34cf73c4f50535590ad14a7ba8a2da574b505688f1667b959394e1)
(br 162
(k 9 14 0x2d4c6999354628be84397930ce506a8e50a72b45a9866982fc6a9ca46c2b43162e91e6981f2cc8d51ca4190622ce791b3323322a456b42c685a1aa0a52b46a85f94672829cad34c16c69a36bb99a2f26bc2f26a8f20539be354cd07088735437c928ad334a105f47714e6f98a698b698d2fa5dc7185a8c310e70a365883345a9aa316354569c219a354df05b4be9ea1aa0f2254c595a618de3161a16643d4568d52559f6340e322c5b99a3841aa6690e07737c78986589a615a2ca67d7d18115a0ad314c333ed78bdb42be95d1bc67c64c871a12e661b1a72ace18b66cb98d08c5ae6778684cd16a7186286f8b72ee31a6a99a0cd1b431a66aba2554d34c2ba1aac690e19b386ce98d68417ece8ceb1a66c11a35452b3ab9aee72ab217d2da604f10b99660ad1bccd91e1771771bc5fb3a529ca08f62cb3833258afad78b38ce8588ad5f5af1bc122568b716a5dcd317d15a5b4ce85dc56afad78e0a9ab99ea14218b2dc2fc5087c9a6d0b1a11623c24a534568b616669b1629a439620b76bcb98d317e2fa294ad5dccd3dc3546646882fce31e26a856cc5aee2c462afa17d394ad29a5280b166daf524634b29ca0a69aa2c47916a7c8314c599d66cd785b9a6bb9ea35e0df346cd86fb5e3782f6be925394778a48b3837afa729ea568698a9534c318b0a11a166c871a130c1c7186b3b421523723165ccceb62684893e58d1c73160f724c5492516e16e5ab5e0c3354518b72fc35477877a923e4729060a130c29c7b8b52b45b9a6bb8568df0ef1be548699f2037cf72f62d5af16c3e4830df16e354d3524b133575)
(k 8 16 0xd79777745d4146baaee0c5962ba99a3c57d05699a34a5aada7a817d2b46088d5dccd19d31270aba0d29e26a817531a6a8bd3bcc117b0d3314b39e2ac82f2724f9292ba85f8d309518d35462c62d495d4634b4a4a7785f4b4979314598a11f46988317e6a8305c1494525753c4494ba9eebb818b3558d25417b3558d0d53c4bd2ea19d64c3146fb166355d1a518b5d549564cd05b8a3023c50b1a699aa2946299a7086a85e8a53dcba8c697318b06f97920cf95d45d462c3546f8ad67d8d0314ad29d7734ccd3d54d)))
(k 9 16 0x2922ca31616562d7521c1af5d4698a765d9f514574c69750cd05d59f2f6668e15743d4ba8a904f97b304ba99ab4a9a0b76bc182668e1395490a31a646c928354d31ca28cbf19d2da2f272830cd534c27c51a3666861866a360668a50fadc85bae6ce9caac8728548f519aeb8d33160a92843e8b716f19634c876bc7daeaa2aee30a05ecaf564594cda2630cc55341525f4e516a0831a6d38b533464cc28614b53d410e578871ac61b8666c16aae8c315aeb8684ad34ce50c31f208375c1867c9a6dc81ac5695d20c354cc95d1521867c9a6e182b483172568913322a47c8c319d574d366ccd63435e083186bdbae15218a488b534c5ba2628c15e6a8d79ca1ca2d469b3e438de19a3545a8ad18a152ba8668d516a2acaf00ccb3ac59222a56d16e668c534cb1515670b29ca5340ab17e335132b2b78d78c115e33470aee0952ea18d494ca9755dccd5343954126aae82de708cd39431a5dc634b5594f509299a19a7a82dc7a9753340bf334f149577535690568508b515acf9be14a2bc568b949470c34d9b2ca0cf9be668e53e58d0e5072ae616a494594ad6bc6b05699931a62ccf9ea698de24a0cd37cb90458a1334d32c42d41f4a18598ad0933bd1b3340f6668534a519a78a4a1262cc658cf8ad66c1de518cb5cc3c4778cd2ac29a4c8b734cf50d78b624a5584945f4ae93224a56b5e3585e4ad07d2dcef1672fc2bc528b332ce55dc70ccf9130fb0cd16a4f96505f9ca7cb1a08b3345a8ab0d791ec58af0cd44c5f9620b295d75ccfb5e535350ad0ad0f62ac5f99a0cf981294669e2928b98779567a8568b70b995a2bc558d62fc2bc5299672aeebf80cb294e5039569594ad17716e2b4cd674234568cd6342bcbb837ccd0cf9a22fce50e4aea56a92be82b4cd0b31562b4e50e532c335255756f514f714d009530577334386629bea682dd413955d0bbaca2ee3d54d5a51f)))
(br 160
(br 143
(k 8 12 0x65cbbaba18d5dc55a7e1ca3d41b534a5aada0849dab694d2a4bf01cabba9ab48a686954d2dabba7e1ca1ca77aba66b3e07096d16e0c699aa6b16d387281dec699aa6aee9f81467694d5b433ea69ea9cb222123c4cf9990af0342da9aae1ada424669462d4bd8c70cd16a19a5945ab166f85a9ca5baba0ae97d3b4b285ed5d395090b733e5ecf516d2fa0bcb7a394beb3ea69c29cace0bb99a7785b4635772d219f5b4df3354d0a90ab16e3bca18a695d39ab699a0a32dc63a127682dcbf28615d17e5b8ef4c42dd0939462c2ad4d3d575)
(br 159
(k 9 16 0x929630cd0ef51419a728e14345b45690d2c216d34cc4ac692b3e0ed24ab68b19a614524a439deba814d5b4a299a58c7a9a633e3345f8768f12a4644c2a625a8f528a0ddac662ccd1ead28768f55b4d313128a494ef21c70b4e31e29ac598d0a6b162bcb1aea2da514534ae97528a36216d33470b1a514d362c2fc334d358da72dc584b6834c709aa868106c69de928b68e11a63bc1c26a84c4ad3947a872a4a3b85cc7da4a3846990d29c2dad48f924a5f83850d05e56d5351b0c69613bd253359f0d2aca1094356103358d36272939535910b714d5b4d298924abaaee07ab32a2884b121da30a3946aaba5941b46258b434e11090b10d0a8a84b865dc1aa8486a870c7db1692a8acf81aa2d58b19334ec2b86ae8c299d5d56d59c5a43bcb68b685b4c6af2704d358ccd1691c12dab19ea0a6b3e58cd301aa3c5c158d8f30ab68ef5145a454815d58cd534c6356d3350d0b705b9aa868f50b68b735545424f7)
(br 131
(k 9 15 0xa19da2fa698d795231a84867d7d24a1a6ba9e2b1817a0b550d7d58ca69ea495690cfa2616e31d750a10638ce8a167ce144c2dd7519f142674f73555d0ef1c21de7a8354699de5f8c296d5d43bc5b4b199f1427a82fc2ac7d1a6ce8a105fa9a1de3e8a15e4d53dd4502fced05b9432da768a185e9a65b4f52d404c4b52eab697e768b69752ca9ea1216d286cf83b4b696aba8ba85aae21a6b6a7a78ac60c2b7a674a69ea1a63bd092625e8e115a35456cb28699a50b710634d9758cb54f41a62c458cb53d5255a429a778a917931a7081de5c46d1a26a8f55b41da34d6d0ed3bcbf0ad1da1f2b6aea0b334c2dc5a82ea5aada674a69a67a865ca905b96a15654ada76a2616d6dc1aae0ac614a0d15e4c29a5034d9f674bcada6aa9a7ba8ac783dcbaa123841635d4b49852f433e788d30b55a484afa7a83c56349419717eb19435d4ed02d4549c2c582d41e25e8594e116e5ab2eaea621972862fc6996a1c234ccbaba0bd34c2fa7a98d50cf158c1c25d4a930a1752ca7797a0a92d4ba95d30a7685e9ea84a7a0e0b1a5f4b11793dc3b5755156f0594e12d416a31c425c35b42d463909384ed034cc496d0d367cb544c70c15e69b3e8483125ab622da425c316d32e2dae298967ce13542b42b59933e5741da3c8ae9ee5585683c97d3b4ae96a19d06d2b46155d35467cc99ea698df8ce84947bbc6be9650c7162bcb5e0c7775730a95d45cc5f4ae8ad34c6741eacc99d5f4ae9c2cf8122708e09ea1ea385bd2b4ae85a83c9c22e62acde95276b26cb8c299d03e5b966c5f83dd8f70d750cd8cd96a081152e08f92ba69bbe06a9a68497763d9305d58b6e4c785f4bf17d31e55bd61962123dc588439065a842956e1863cb895d1f26a8568b93d4d367d6d51567)
(k 9 14 0x698bab1667d3124a3d4a282eaae865b3e438c3316848514ba9ca1ca1425f54524a2f22daa696133431a669396442da18eae99a19a6bd455d51b0cf8ad5742eaae9da1ca5f4baa8a19a5d4f54257707057d234698e505688734cd50c90ad1752846990e76864c54b5e66c19a418768b52a4614549092357b0bd99f15257ada17d2d4614b88ba8b11b4d51091222142a4648ad69c5a85d4ad33e30d7b3b4234674bc9752e242829d6d16e5899a69a261ca0c333ecb97b4c4b686686148504395aa29421aa67c579f61aa394b283547295ebd858a8a2ea3946a8e195acf9a68482b4cc9da5d41e4ba9aa19b2bcba8579756bcb50a29b52eac98d89932f6e799f34d13574087354508ae97b2ea0d52c476a8a69a1215d2da5d45d4a115d2ea21a5757b34cd5069ada534f544d3959c05f96e6689e8e0aca70834d9f05f99ac6a4a0d317e66a1ab194510d2ca15e67d5d28a16565c34c5f59f312c896158d0905ca8a2ba515091c205c9a6a295d15d0574ccaf66aa8a848be0cfadaa28ae86a8e1515092bc1aaa690d0cd0e10ab0ab2ddaf2e6142699aaae80b534d9f0d316e669be2f62f65b82e45b91e699aaa2a26b381a69c8b39af35e3e8fa2e5672d42fccd574d502acd5334534b6a727a861433459c5797232d5d35411a5f5672c67aa1239417b2cc2cc77a8a668b99852da1f63c466a9a2e665cc299d1f615e2e4708cd6bd5d3541792acef0ab0b538435e10acb9566696672a3605cd435a4ba85fac666819f50daf58cf50688b39aab68688e519a77a8a928574172698ae96a898b195d33427c5b88d1320d316eae97232d093550d5dcf7))))
(br 125
(k 9 19 0x4f4a494531cc58ac8d528a524c317502ec39eb9922aca8a8d8628ad42415a29a619da90aee015a4695d2bd9b5146a93d05cab23850d59c2d21694953915eac8634d521a848292ae94d354e101225091a1427085d8ab15a15a5ba126a82da468b70b72d46384a985244d54954506a972384a68508d115a2545c8a52ea5b8558344e12edbf16d15d15a344ba96e849aa1091722da5a8ce98d29a5b49135525514a4aee0698ad16e2ba58d25354bea8a52416a2954505e9de62cb18af0bd59509062d5d2125a9c29eade0a6aba14a2e457a72ac834c5b9aa0b714a6a8b9495451c2b39ee14a17e5c82e42a59b3b4494f11be438e11251624343853d1455d5b70b6a4a43453591060a1a5142e42a545494535912fc2d23bcb928aba80873855d35429a708699aaa28a28b505a8c12e470b4a768326ae9aa8485aa1aacaee19b514708628574d5384b6a12b385085a45a4b5355590b69aa08f156b1972928e107882ba92b4a2b4b99aab682ba568bd494ef0ae9aa70a127ba7e0b732ed29671674fca48ae8608c75b434aae854aea9f85d4c12faa49da0634a165c5785c8af31c5ba729a82da7798e5dcb38af2622ce5a4e15351f)
(br 120
(br 185
(br 187
(k 8 14 0x4942725b55715d4fd090a113f4942fa848d32da83a8a072a6aab8848e52daa28a6a7e7a8a285b55715d4fc2da508c55150901a662a0ea286094d4d5312fc382538c534d07083392c097969cef2da195574b6a9250c2865b469a0ea28ae94d2929f99a05f5994e40c997d7259919931a84ada9aaae50c3949f8cd07799a8d819a3d55734c8da0ea6b2203142d5432bc19a3159f34d075156711b0cfaba5a40c557476a1234d4541c15d0af4d53967cb4a3e28a69419aa294d3bc6947aada11f6fc0ed665a919d64dc94d419d4d4a4b7e135424d2b262ba5249a94229a514cd315575641a61a2b4863539181535253d4ae8382b69ea4fd0903555d4fca494d13f29250d6d3344241a23946a8a51f46686a8cd284ef087146a196d514f7)
(br 196
(k 4 8 0x1da4e4424d28bd4c4b310e8497d5d53555ca1949)
(br 223
(k 8 14 0xae9252726994359cf70d30c54c430c7b8254d326a7a810a6686a8cd162314c334c34cf75152507a9422fa6296d010e7a9422ccd32da9e81664c8599aa6986198a1c164c98adaa284c59f19d35e2fc9890e2626bcc34d50955c4c430c7a9a619f2da589594243d4564d318a1eeae91b0c69ea3543d5b308730d9134c6ccb69eeaba9a13555d492862ce564382cf8c78ae98d59c8934c1625a9a70b518ab38cb9a5565090ae942254598509de50c6886899f5b4f7515070ae80c7315592ceaea121595b4f54e4a1a3e04248fada43aae59c156779093dd3f)
(k 9 15 0xa355c8f8ce3dc83822d0714d0508c541d4533428a494ef18a0a155d354259f13f1ee18f0a959d4541caf04959729a2129a99749465b5e5b5571094fc0cd59d450669a632232c5a8bd4d4b6aae8389a94347c8704fd6d3342aeb6a620779351a67a87b9755155716d4fd250ba96d0cd2da314baa9a33e3d53555c5d45b4f7515070ba9ea4fc55d3547c9f031c9aaba838574ab9de1574f42eaaba9a4fd6d2866683dc5f15727e4387b95e33e21c22c5aaea0d989522cd32da5d4cd16716a3dcaf41d451671670d12da7b97541c5d4f72ea3454d2924d44d4cca4aab91f0ba96d47d3911f4fcf502bd5d3142cc5785798aa293f15d31a5d419f674c690628c43aae9aa126a85d429cd30ba9de3144e4d3514644baada31a4f4574bc98d4e432c9ca6a84aae2ce07699d2ba84b3e19767d6751427c4d59f17519ad7827cef2fc21cd355d0730c29a50c514aeace7b831459a9a1a52eaa6ada29a4f4ca86356d32ebaa6217530c2da9e9393d43947b8668c334d454943141666a9a63525c56d06ccb317e20cd31c11c537265466a62b68ef4f4132598a10e51ea778ae959314b6a7284aae069a62ab8f72ce4253f0ed16d3d463cb381eccd191186699671a52daba8f755d4d286197366b39431b71eec797f0ba8be96d2ba8498a0538ab214cd0639422ac579aa314d30be98d59d4367d4541c5b417aac9573d49f94347d9b))))
(br 180
(k 9 12 0x1caac8c695b3d405f5755dcc6a0e18d1cd2f577564f550c10938c668d51eeae8ae9630aeaee58c62d6355cae9a617755cef0f714ea199a92a7e09298e29d9f12532e618564a1afe7b87ba7e1ea12a2d46aaba58c6946958f0c33547ab3a7797b564a1a0e0cd1aa1aa7a83347a93e19a394b1424cd1ea354684495c16444f93930cd309113130c60423dc167cd9a12186ac866a62cd9deaba7a069b7a3dcbaa0e0cfa7ede8608e53bc3362ad3f1eea1a4a0c541c35458b82698c549434c6290717ada82fe6297e34c3225088f18ad79a6ab986b1837e628315bf355070d297a6a97518a2feaea0e6685fd070e518aab986ac8705571ee27ea186687b9a211a2c4e53bc1a65dccd1ee18a1ee778baa860a130cd32f43dcd141cf55345dcba8336cfaee9f82fcd516237e1425e5773bc27e5bc6f1a6a19ee0cb1aa5d57718e1967ba122122c4669630f70b1354669de2a42c4b18aea12564c503150957457559109234be96a2862f6699aa9e8cd0cd15d3545a8b13dd6f0b113d1ee53466b7e32e3165e59f262cdb1e1632fa674950a116a0f70f733454a9acfb822fa534d10f75757741d45)
(br 190
(k 9 16 0x27a6094314e2864385d49086692167d4d08d921534a490e242334c75dc2ea5b477a4a3944d43145a862b36b68315751caa28a286296d16d58d2516d46cbf1250c526ab6831458a4aa29a661818a2fc69a9a8d99a11a17551434d3d0e51a69a8b5494f50b696210e30c5b4cb96ab38d4aea2f25d4b39960e5322bc98b0c52f662434c629896bd674e435eb18870704b39a65b487316cd8bd8e0ada0b138c2cc5fb66304d36fc3bcbd8bd97e132382478c134cc34f4322c997732e1936fcc482f4bf1a6bbb3a1622ea2fc5d4c49964e5910c09622d460a7ad78645af62d35425570c686297b4246fc2bc2bdbf67cb117b1bd21234cbdb3e6759b17b0b51da5482fd0903391e5898a0b1314d330d4516329231a4d418666d9f0b124257b7a16d59d090c558d455fc3d44f4cf9751a558d450b150c33a5d5455256f0699ea3161a63356d0bdaea7aa9a16a186b185ec1bf1bca96ccb5424234509632ea11a2f4d33d53d0f504f8b31af0a134cc34f4322d788331634cb10a10c32a4c589f18b2d4528c52fd094d4314bd86293532e18acdaea18a27c13e6284f9da5482c5b31791ec5b4c32d5090cd34d4555c322322baa123d4665430ba9da2ea334f552434c4856d05f9752f462a6214358cf51432f65b42aee098a2c67a99aa68668a516a1631a6588b18d333458c6997ecf81ea3159f2f6de8bda1219a69ace16a314768cd07ab5e50ccea92baa8abba0e16d4947281a2cf8a69de2dea1a4a5285356d2ee2ea0a512ace8bbaeaa295d0aea8aa6a0e304cd006fdb55ec7b2d53d0b11972da6745dd8b10e508b31822fc9c8cb6bcbd0bf1325087b18223c5f8cb312d796a9aaae0688a15b49a96aa2a1208f1bc494b699d37a468d316d0d367c34cbfa86625631895242ee67d4553411e27cef03d98e9a8635b53123bd9b0a10bb1469a8518cd91e778de0439325e9a6ab9ea7b8a18628e54e51f)
(br 200
(k 9 15 0xdaa7a0c7a0e9e9aa494cd0c087ab3a8381773d56d26a8fa7216d2bd3f56c1aabd817a6651f4e4f507b82acaf47d394d43bc4e46a99d2867b8c732e09ab3a3556f0cfa86b1a0e9eab22da1995e4085334bf24cb1a4a10907b97a3540bd16630d0966c8d1a67a85a8f518692ada9c830cb1af6061b5e8485e8a94c4ef0c30d53d4162728bd42430d3134c20e19ad792a39461866b82929a61ca63c186ce9af3d41325e8e54c4ef60462c63cef2625ed591251aa34241c6ab1e24a0814946a99a16a2f5090c31aa1aa698ef3d5c1066cbd186335754c56d4f434c21c59ada5d466469a4a27a1bcc696d0acb324f4b690619214213d264b33545e9a67a83948705e9a6061997284bd5d5074c42eace858859aea9e85c4ba97a18ec6867cc593e31658a7a37eb6906091146c693d15b3164c5c30ce9754f5af1bc394768634ba8b12845d4b32725e85d4b3354d30da8b89756745f05eb6a2a45086ab3a7682c45e90630d3d0bd16a17a2c46ab3a62c091174b517a98ada5fa129aaae24219a8d86986a9861a60e50c3704d358d250bf0a134c17e7782cd770b15b4d33340cd1865eaea17b334e54c51b55c0b355c3bc5fa36668635573d4f70cd0b699a4c419abdaee8d82c58f0538a134c14e66a86bbac62c65d4b386a9a6083234186508b314e698538699867799a2ea1a69aa6226a1bcb19750810c69aa9a8438992f4d33d55741c34cc08558d290233e7299a04894e0a734d573351b4fd4d)
(br 123
(k 8 12 0x2ce09f1422ad2542433e66a7e15d1ea9c9252cc608b517e2da3bc5985e9a67a86858d30257433a3daea84a7aab94307d17e34a2f56d0b698b2ce2ccbd8599a6ab9eaa68286658ae99aa68354599432bc31a1f4d516a66a7a3944f4a68b694305097a69b3e29a4e49f97b286da8a69391212f6a19de7aab224a15d1668399a30212167c9115d11e2ccab0a10cb1665786686f17d7b23408b1462f82959f23c484cb0cb126e38bdb3ab3a860b31621422cc558b1494cd34d45)
(br 171
(k 9 17 0x65c27a484a119a498a31492d4b39393146581ca9ea12494ef3162cc4b09319614627cc7016a5eccd46c8d29c5f0c720e3665389294d3bc23ebaaf614933266830549272ac8a491f5d490adabb8538b1182236304a319610932c7f0514a142498952438162b6a0e0cd17aba90911f212212534c731424ab69093bc11f15cc51493bd7712c2ea42446ada13d1465e8668a5304ef17cc584f49ca124390630c28a5d430d6705a8d51ca61a7abd8ae8588c34f43d4a107aa7a929de145292ce85149898616228d0957429498828d7530d4d314059ccb314c35341a15d4c551410a848c31312d42ccd54f4146ba89c93d424f51672ea1822d53d4956d1bc17524a9e9394248d82ccc32622ea39545052a4a2f430c5192518276ada5480a7534cd24a508ba85ea7a395313bc28c49939042493284b38cd272c5828a838a328433eb6a4a24a3048399abb816a5ec8f2ea494518d55143944fa9a4e4c3314bf0bf0c75dc4988f14e62c05399a4c55d704cb85d4c0a9ab690e0a116229cb3a9a6180a118a23cc3484d515d0b68c5334314baa62a686a8428d55b53d46c1c12dacfa8a31667d4d04a99a3d461a7a9293e0514a135414e929ca6182ccd50c14f50900b6438c323c5d53124a5f841d7711e24a5dc8490e59842824d252fc5344988f30c2922924f90e60942186588428c129ccd0a71711024c4c49667a9121495dc59c5f986bd83545f8c511e494c30c696d59c21c6198b4f5094e4d3)
(k 9 14 0x2ba0e098e4c59f4f418e62d592861aaa482f66688746c30d215357703bc535435dc8715d29a13d67c5aab21ea2ee574574875152529d3f050cbd19a19a76ab25240438af564f54e4a4ada8f85d40ef1a666aee564d55747a82ce6198a116668668ef1a618a334699755ed5d13117b334614bc8b698d2f2669255dd1b5340bd5d5312b25243d5211592f65256f09896d212468ac9092627785e8d534d5d4f43345d4f550c16a083334909422cc4a9aabd91a04690a668d550c5345089512117b5346f31461467cac95d0b132e6198a16263c64c6e59f59d6d18f50c214234f514a10a1422f6b3a9a6281e57b1672422c4c52866a95ede8668618a52f61867695219a29a31c66af61da5bd9717913e65c604dcb163556d31436a18a354668eface57af60d55ec5a8c71622ad9f50d750b11672a44f4ba83445891a2a5675b45742ba37ace1675b4b10c29711527695d2fcc542432a5345357b15d174c517715e33e5bcbbb4e5ec6199a083142588ab12a2bc149224bd9422bcc30b312a2bd5d354d351507)))))))
(br 180
(br 105
(br 159
(k 7 12 0x28a3842ba53470b16acaee07296e988e155c0e529cdf02d5592c66f9772e424c3b88f11605a9aa2b55717729ce31ca053aca3548707b5a35956337ccd0b72b25dc2dc62cbb9aa594cd3850d0b117e3167b814ede9912c46a85e4c5aae71823c6d3167b99a00da5899a6a9eea2819a53b6e18b1c1316b1a7a056b36c582dc8f14e62d6333462cba99f21d5708b1225d4498b73345a90e08f334a68b562c59423cd558cf73d525)
(br 171
(k 9 17 0x5c8928634d543461ab234a15a65dbd0f7494c69ea3840a1354728c537eac866c7b98d162c58354b28c52ea394c35dc68c1aa83925342e08355251af31e67dc162d633345e4c582b45399ad1831a368f933472b827a8354598594ad1864799a434e15349883345cab2424988708d5684634c08dd8df1ea9884a83359d21aac808b2f4a114ece82d4a1704f521208396a5d5bb1be98b3e2f8704a121a02d5893d4929421ca86b021822dccb9750df1ca2dd894c465c1422d4f51c242498b822845c8bd16a7a8e50f525437c609c60b537c60a624186a850b82d0b3e31a5cc26223d970285096fc2c59f675b70b31425a8cd1ca354e116517a3953118d3d41ea2d4a116284b8218920c1ea4258910d1aa16a7a841b2e11e434e163430423ce124ac0b7e084b126048f6bda36cc870d534a32eb282845a9ee3946f99a1be19a72a620b937c65ce08f910a928d08b541c284c68c49722ec598850de6a8b73d419a2c4548b541c3545ba1a70824ae09b366c1256f59759411a3945896e685894258b0d50e51aa3d4890a71522b5651c20e542403697a5091212a4f9ea1ea3543d4a1385a10c5b829c9862ca37e3e486b1a0c36fc24ae5acac086bcc7bc63e463d650f96958b0262f59af6cda31af33e63cb2b82c883c6d9898b7ec68dbaea63d9758d3d)
(k 9 16 0x33e928928d5092b9a4c59f1869e9430316608d53347aa9a19f19f2ea62a3635545286bb82ba6a837dc133457456a4aa285b8382668f532e928b2a12c599f0d51be89a7a04f99a8694d272515773dc62c2cac58aeb3e165193354669be3e47aa2615d0cebcee099762d5951419f316cdaba212142ce88f56c2f4708f51c132e1de3d4891c25ecb299aac82ca5a8ad88b334e11711f2254f513c3546684696501248d704b50cdaba6a9c22f47782346aab256cf520c65c1aa708f51f2e387a88b17ec596e9e86282555933e6a8b10b133a568e09250c0b4624a2b4cb8ef2c5cd0d1aca1025cd9b08b1065ec5b962ce99a18a1456fc7c95e1662c4569c2044cc51b456b827a8548359733e41f2e09ea10e594ef0f51c134a5958b2c67c8d51ea2ac354478ab254588c567c8b07ab820b13dcb29de928ce862b821651aa2c5c12b4704c596118a5e59f37ccd53415a668b92b20ac95e2e4d50df8d51f2cf99a6f8b28b50f912a6a9c2165334848ceb3e7785347059b1aa2f67cb3e624f54f58f05eaea0f7b6abaaca0ca9651de314ba99a1bd63cba9ea5387a986a68ba867ca733429ce10cd0ac97519a619de3e43e4ae8953dcd5066b1e66463cbe97525467cf93d5455dd07)))
(k 9 14 0x18a6f8584cd38416e2b5653d45dc684644bc99b20cb982dcb299a848f53bd250bba7e2ca4fcba9be3dc16541ccd3d458c2ca669de92a8605b8f22862dc322b28a958ccd062a0e899be0ba8f72f420ecdab220e17aba8cd860ae6538595b71734fd255dccd3bc44c20e2145388b27e4a88f97729431e47c89b82b299a70a9a0a6aea56466aee3dc1733bc70aee177314ba8cd2dc7ba7ea288498529a1a22d466a7a09119a558488b50f24985fd1328c5148b2dc58cbb85bb1202950d4c484b123355738c62867d77042442a4a304b2819d25212d999abb98a173694c48494cd2121262e6538b9a12d29895dcb74fc14ebb9630166c5a7a2ee62c35ec78c790e9e9634c4b762421a59424ca7334a69393155709299a0cd5ed133dce50cfa4a18a729751ee36e284358c54fc5dc2c2bb88749467c7baba20e9ea1205d4a118a1eec599aa68728c519a9f8d9a7aac86693d4c4212db814a518d51ac509ee33e30c5958f0cd5bd071c12f62f262c67dc134af98628cd1ca4fcc586dcf75e5b3066942315735dd453bcbf))
(br 185
(br 105
(br 159
(k 7 11 0x14e2dccd1ee2e47a85147a8e159c3d45baae07795a929ee17e27ccd1720a146ce155c7bb3e25853429c5347767ccd0cd435770c5aae04696e0bb90a5399a7285b829c79334bb9da1665dc5b9c28d8395311723850d21c5dc14e2dcf5494af)
(br 171
(k 9 15 0x22c6448d9da1427799a15928a4d4d52e43325d5af2f259c6385a96741cf51072367085149e8e521ae096709eb1a605311952fa13e2c5813361ea425896bc79c4d41c25f5891753550970c4344e4a2ace5d4c731a4d49c8244b3424f51092727689a8a2aface98932284b861ea0d5424e105b0d67b98e14d262728ac93d3b51b6fdb321c5b4a28d79793bc16aba9672b27281acb519a7a82d48714e1127783348b3850717907290e358608d50359ea4c916849860b714e728539da3d40b73b4cd1ee3847a8b3986a687a91b3e43d415d2cd9b1f2a294929a0ed1ee72d4526aba8988b91c230c7a8c487296230d094f5af13527233419a524a691627c418aca72eb85b4a289f334334c32125f81ea92a72534a29ee77b1629a5145150921a3823943d5390bf1ca9ab220cd664c99911a92f26d4d28daa1ae784359307a8ed1cace93929a435816fd595dc4d45dca7107384ba8bb9ca13d3bc354ae90d385a50669093b44d4e132417d664e0a8a5249e9ea0f51c2a282b47714e72829c5690a3544c46496266a9a0ae98d6ccd28628e51eae0a9a1aa3947087aa4a1864c5094f5a103c8c756429ce10705912fa669ea0ad39460a620a118aae9c1083ace1ee3b4708f528462b661ca384315a32ce4a8728569da38531514314768e51ea19a5f5450cd575491a421a70846c60942354354bf3b41da3347ba8a4f5a50438b91c29a9453243041f2668c35d470831470b823554553449441c508c529c5685093e7aada2ee21c53805728a45942838a72ee26a4f5093bc7c819116a8394227c568424a116a27cc717c13e29c50a4a14e2850721cf503545a8f5284538ad41ce120d9f)
(k 7 11 0x5347082e58b1ea38539062d854254506aa8a3041326a8f54e45ba261aa18d3547aa72515770a2a7215951433e634a75351b3bc64c3342ee66abaa694306297967c3546288d6fccd8d5335590ac91364c7baca0f970c539c23dcb683ddc166c384f967d4d0e103848d674aeb2634e33a3142d4cd3d4564568618a7334e167c5b45a9eebb82ad9f15d32633acf8386418b72d46199a70816a384af70c6385582ac5f22c2e25089521d9f3d56751507)))
(k 8 12 0x12a302425570534cd604594b3a129f8b38838b290aa693557416e66855cc5425450b51829a9a12daab862d5747c9f8ae8cd14546c26a6455742459d3f6fc19a3054d0a913146c848bf514a18ab867d4359d3f66c3046051b212514292668a2884a6aac860864535424bf55c29266870ace9faee76866831ccf99a16533549574ba81ea4957767c7ba7e1ea4fc9a819f1ec5d4833347aa9acd8ae9490ca99a1253355d5349a9095dd571590bb8f60f622cb73346285dca918e564ba89f99a9282dabb8872a4639592ea3dd09514ef))
(br 171
(k 9 15 0x13d2722c5251be18a2b42d5255142f64f5af0595c14f49a93962cbc84d49e982314314df1253b56d067cef3142f2568cf98a16a4e5253946bc1af484ad5dc2b45a98e634ed514c305886bd1b20ebba9a382382c5858ada9e86f853a0e2b4bb80ad5245998b37cb10b746da70cfb1659d8d514cd0cf945292668284c31af3165aa7a070458b620ad30d8131a9e96a2ca5142b58d335070e50e54f49aa1a7082c459cdf3145a8e11792ea0b321c2f2568c530d6739459c5b8366569865dd792da7682b443459962729250e51630e121cb10704e12d49291a1ca2b56711e2857b02b4e56bcb50ad384c36cc2345896a395b72f60c12d410e589cae08b398b634929c616a1622d4e519a18658cc597ab2a7a24a434316d7a7a332c88c5062b660e524a315b3684f7824a6845eb6643b5e62d674e433e16e122c89ca2ee30cef2fc3163247095a19223cbd16a7b82d4c117a2ca2dc568d798b30ce54f438c394718c962c6f8708bd28486815a3688d3945e9660dd916618df33e629629aa121723144c86f1811651865d53d1770568c36bc2b59b0569022558b1bcc6a8a5a8a485088d634cd05688759c16acc9713dc2b42cc568a12f53519a16e0b28c32d4234b72f499021cbd6242d43889930ca113e9ea12035b025e82547c96aa28a293d0b56349a9ca1ee4d41652644f88d1225ea7a84a4a2ee0c4b5e5e5772d4668712d45c98b1325d4bb99d0ad0ce95abb862cd095a2645ca12d384685696a335c10d891a382568dea28bd05a8b906196a2345e9428484a8a131c6f8b18c72dd3d484f5)
(k 9 13 0x15d2b4a69450a4a867a8bf030c668f5484ad1213042ea67c66a8a06094e66a9a8d9de05d44a94e66a9a19aa2833ea299a70829d7b068d7531a67cb550c15a335750b912a284569753dd450ce8ad2eaa29492b6909ea83823c468b544cc50bab4e2eac699aa28604b517b2ca66a7a2b614531a9e96a27a574cd3840cd27a5aa86524424668898cd33ecd981514f514905d4cd41d4517750cef0b521a67c71d8d0ba89924a2b4704a1962b1a8a5740df44c26577515493dd6f01c4ad02044795a6188b3354502348498d2bc2bc264ad04a88d13257986bd86757734e4942d58d3326a4d89b92d462a12cfa8a7a810941c4c8ad234bbb3e7aa8a574f72722b6534634cfaba0bda265b54d4e415a7a8e518a19a4c88711a2d456a0e588c59a76346a4d082e48766c272d49a1575b333adf8cc99d186705af4240be1dc4786b30c66c2c4628cd6ccaf0314b12bc1ac5c8a111e61a12061bb637aefaca162dfa26bd80ee22cc51ca58861a1216233a84b4e08f1ee2c4ad18a378589971863e58d67d4537d67)))))))))
(br 154
(br 135
(br 137
(br 168
(k 9 15 0x272b289314609931614dbb15e5ec28c14249a72db9860ee28c24c384768df59415a769f2d38434df0869dac482e4559da7cb6e5b8394930ad1c20b9156549da5b86189303e8e11da7c8c32ac1266198edda0e099146718c51b22f228ce11821861751b2504ad20c17c418c49416dca337c21a504e110d3b43141da434a11723d9da5043e8ad11a11ad38b294131c132628d3972a29066f96e0d92ac5c88685e8c532c172434ed1c6608768c521a6fb7a17a304708f90e33940fa2b59d2f2434df45407d15a418a30648fa2e47b37d3129c17920c7d18613e2bccb05944694a728609da5585b82e49f1062a4619be1222a4e55141563f8930708e52ac63b761c231cb70891c231c836dc4c42b4c6b7204f9be3748331d7b41d9706290d2f22b23e4deb762b20c520d311bb106315bd37c30c1ea61b7a186988f93046f46c9310d93e410d33a3db7621a5f5bd0834c4df031bde5f46f47cb7665b4e3123e4c58c488d3164184345e8e13168a81ec7c98237dbd694262a4865df35e57d6dca70c30b29bb28c37465c9f2ca418c337cc717d316346c88539962ca1da7c9562ca30c1eda707b6bc4f0bc98b29c5f8d318608730c6586f8f65c8c703e8a5394644d39da384ab6ec3743d9af09895ab282e5892348341d6f0768d91ca5f8156699ea15a244374a93842ac2ac9939409311a27cc12e4559da8382e464486b7a768449ca37a5e4cb0af15215a08527c418c331ce1182199316609da15e2b4508a90234508ce1962847f6ec284832ace541c05195a31c5cb16708419ba5e486a72cb827da332e02b5a334e7a8dd34c768dd9521bf3765f4a70812fc0e162cc89796ecab395070f5083156434625bd3b4644449a7394c15bd27)
(br 162
(k 9 14 0xe317537c832da4e5eb0ed5ccc5841ade2ea2bc2bd7f2dc2b4165372b6996728bc9da2ca372b69391061757ad4137c37cbe8835bc34c1ec4182a47b10628ca737c3c899122698a30c510e5a87c8ad1b5504a93b415237d631a6bf96ed38bc8b19be06a96e30c1421f4bc9aa9c9ea37d7f31c24c3d4b70f91795f56d0f90d32eabc9610c99755e5590ac89967462979199264ac8f918a5e4d30bcb5e72bb6b2b1e1a63b43b43db5e31619d1ba698c5961395b90d1a92bebde1a617d524e520d6f41c15eb28132ce8b5584d50bf4e415a699790d2b165ccbcb1e5bcae9ea1652b26a9791527685e5a72b235463c35456b165e5611a718f32c15e2fd9d1426aae62f2be9ca9386a9310594c2a725e4ac81f5396f4d53d41ba9c8d538c08c93e628c937c71837428c619dab9ab21c63b473cd886ea726facaba85644c9aa0c54e4a31522d4504509732825f55d2da3c8578c7159284489ba7a8594dd196354e302dc629791e45a9aa7683f83b4a11ba54820c619aa106375a505b8f632c619424886a861a92326615595d4df66438c2bc1f4c73541422384c8b90d518a2b43145a9322e4b720c1722a48d2ca2f2d28bc931504a737d630bcab211a1ec588628a12f22f26f56d32ca71aa048899162bcaca2ea5f429d79142a48579b95650739597)
(k 9 15 0x1f2326cb831c2ee624c71c6cb9ba5b5990c73222da3758f1933325d4354382b298e1c653b4a0c163464d996e5970b6b32332ae8664718c165da531a6457762c17f2dc5386a97514ecb9be868558af18d2f20f52ac51867cc88fa57a726a85e53930c2c637cc0a2a18d21a5f5b706a8df305a74e4ae96e159575070d2a1a10d5d45e4e510d4547c93969c0795d58d2da5e46f9754e418a408ad454d51390d55d50d2dc22a6aa0ec78674d51af38c3850d0ac9c6da84c5912e65f58d0b990d2fa698e35e57753432c62cbc9da1aa2e469d6d37c19732ce319737cbbac60a52ea2345b465d8b2c2568bd58cd90bd06ab1a2f58b0cb9be8681a759593332c590d585391750664e12b41072446cb327a8e303b4d362d8d5dc3b42bc6c8b93d471862d39029c638b562d3938c0569222d58b664e11f40708e31465a8419b26a83d4e31b21ea70a72c59420d937d3165d5d50458c1a6708e34e45f476aea0b52b4394769820568c55f45f4a717d41ce51daba93901f4831466f8e131c14a694a7163454196304a55d45f456a7271b2e1812c6728e30df1c6384284d926262cbb9811d169429d633941ca839c2186638304d294a604709c6ce95a05e47d1c2559ca05a8e541cab6bced0604df5d43d4c105383e97941cab3957d5bd49)))
(br 172
(br 200
(k 9 17 0x1970df1ba83b3e30cbb8ed8286cc94d1be638cca0ecf8c58f133269c23e6a86998683afe0b91ea3121e2839163959f0cc8f128c648f52bc61b2eae817a839cab787687698d1aa574e549c071a62366cb98b634c1070997354354b905bdbb34ccc86ab165aaba36630c6a8c13168a834a6ed8b574c684c98b38c31683997354e5030c7935411f3b5a531a17447c619975ecc118d0c69422f452a6262ce53c55701be5cb2e06ab2e6e8b949dcd0c6a4e7886f8f5072cda8f2768a135486997354589ba3ec539222e4ed0dd264c30489da938f573455c3b4b91eac582645c8b121a938869861727a9e2cc82642e44189937c29c5f85c97732e418993b43b47a8b93c51f2861861f27ab166085dc5dcc317f3d58d24e698bf862d1f07aafec6aee63c1e2c783326a84c9e28f9eacb878a4e57a722ca62470d0710d65c3e4c4aae0d531abf8e79a569c4c47c98955c1c26a8e50b916f254f51ba1c22445c9da83b1602dce1354788b976c28217283bb6c783c4728dd1da83ade1a7366df8d9931316b298955c870634f51bebf8b78f118ecb82f4b91aa31665cf155c53470ccb9da29405d284d51ea3b4528c59ba33a788c16ec3545c8c71828fa0e618d993916e0df9b335478a9a3741aae184c9bac7a0e0c93744a8a331acb95e2ba099354674c72723946246a899262132ce9e26e86a812a55b320fa6a8e5989186324f16741862e56f5e4ed0f11c23550d49d51)
(br 160
(k 9 18 0x20e20e2eac58ae9752a243b4e3165ecc984e59f0df58c870c5aea3169c8dd9bedb8b18c59312ea438c5b6e2bcb70af18331a62cf11720c315e6a98b5440c68cb234d56745e4c59daa2a0ec7863dad31a1be1a66390767cb181cab28ae8ed3850762c5e486ac2b782445e87a8912621ca384af2dca11961220f92d45e95e30ca70af1b21632d4df24a1850ab64d8b4e46d43c4648b51f42bc365752a28f8ba9510ed37c5e8d564c98ac624a5790615e0bd2bcbab166153931c3842ba2f4910e12d5630e12bcb71510ceaba5149118b05c93e579e28392a2f65d45d472a0e20e2ba434df2725386a85194e185514ba9512de574b70768f12ba394ab176838674aeb325d4dcb26c582ac508b920c32c3b4869be5385a8354e1172ae8ba9da5bac628a5441ea9cada1aa32460cc997b3d55d2bc30a6a8df0e51da53832cb78f12ea514d541cc31e41c23d5991ca145272708e567c37c7285a8f51c2244728708915748694e0b51223c48316e63ac60f123472862d752725e82dd631ca3247aaba5782d49c9c23c47298658b2e11a31a70865815e659aa17b6f45d5852f51f16f196989e22ba5d4354f114561420ea88b55e4ed0cb8cb4c43b46596d17abc9ca9385e56f2ea18d5bda70b29b5664c6bb6352614dfaf61792de838c6847d85695a77cc352675612da31a33aa2af2c981e269c72a0e47df31070bf33ad2b26c58574d527241c1e169d8d2deba8c79ca17eb1b7605aaba434e10cb3c47284e4af38c122788d90bd1daba96308d06a9e25e8838eb9aaae95e4a87287295d21a6585d4619da434b68c5aba6a8c2a723c83b5990cc8e53549c94215e2f4639c61e205e9e25147296f2ba3e85097930c6732ca365d77)
(br 220
(br 178
(k 8 15 0x2a2439750354ed14a5f83950714632c544ba9aa6ea4e58c3266dcdea7258c64d450c1b6e5ecceaa21c6bd9852da435bf17636616d374c30dd49cb19aa0d520e58cdd0f52c6434a762d990c30d51994e4262dbaa2c586a83e90d29c354e149ca306ab324e44c55107da722863ecbca8a5789c9863320c98dd3d476b9e1bacca721c616e20cf519234a3b4c6b9ea8b161be4946c8c115106a906a28d931c3846a8bd1da5bac64ab2e18b32e3662bcc5b1a9c816edbb5267462c71b1aa8815e6a96e31a364c098eb1afe09898239664cd50f51c24c50762c30664d6149c61ade065d1f1f66a90d6145ec868e35b465c079132354e52946086e8e5182618538bb385fd076a8a3549162d57)
(br 214
(k 9 15 0x1721393d44715e28a3322bd393859f17f2de14e376bfb4e0b515e6e8ed65d6305a8e50c116a7694e0f1182768b52e426432e5aa726ea4e33e23e4e4c59db2a24391f2de53b4e32627224a4e4af1820c11e4a767d970515db17562d8f32e28a304bab3e8385a88f93121a788bc9733b52727c31a316a896f06993226220cddac628a4c431aa18df2e4b790ed389c89c95e3944e492b160b937c6592558d9729c2a25bc3959762c3d45c98b0df1ca3659758c5796e28a0b91caa885ca8ac582e54521c394af41c6741923e8c1172374f11ca9391a041b4e2e63658b0b90f25786cac65b828a7a8f21931f4868bfa9a5085a9512c618b4e4a517f32e57975374c70544c68a895ec7bb61972dea28708dd0ed25457aa2c585c97531a5bc65cc6a8acfa0e1ba43432c21ccf97e2e51f49cd502aca28f121a3049287aa72cb94e2fe5ec29cbf9a66dc354928df1821c2374788c128c544a29391e59731c45437c5bccb9da3755128a2f66ecb69e28388f83045aa3ec796f1732c6cb97949cc3)
(br 232
(k 9 14 0x1220c11e252862cc12e5631b716e1724c55705c9128390e0a365c544bda0e57837a3959931a5ed6d0f128ac2a4e1971c6ab83c5973046997531c5150767c3d407929cf53045d50762c0c12de53860a3ed38788ed1beab85c8c69753c4a2a0e43828c92b2e0cb8fa78a0e578638911821ba6148b0ce9825a81e4f121a31c3049c922179304235252e4ed49c9f18d2ea316d28c5b3a0ed1cade8468ed305970544c6b2e5d4c70df1da374304ce9753c50717949c31a3b4b90cb982196ce94d3c5576ec5d42ea304729973c5575b42a21becb97531c8392718b55d1f060b325842d50d1f662c31c939ba9c98608fb4e1393d4b7b160b969cc58d958c5796e1bd28a5d47916d0fa2bc1e2bfa9a5085785fcd3a3e316b78a893916a515971e44e4a2975224dd31c0f5304729122de1bd2ea618af54437573286614bc8ed63c67c61b2ea28f22e50719d1f60c6ada614872c60b53b58b2e4065b2ec2b764e420ec69975b462d1f30d5716d065b0a3751f032eb996d2445b4c32845ecc282d44493e284872fc5d4a897276832ece96d284e549cd5)
(k 9 16 0xf54e57f17f2de5b85781f4791127a8c596f2c65bb2e31e2e42e6ed98b19931abf9975443d4bc8bc98d31665d8f51462cbcade838c298d55c614ce8cf98532e39233a48ae6768ce9ca93862c868cc90d31631653afe9c96f0a896f3741423b551254514791bb2da494a765c1ca65d451970d632e23e7694232e7d8cb0509da394b797e6a8182c596f122538d996365cf155c1bb2dace90d3c4664c09752da5e4354448b9614ed49c5b40f2509aa3747a85c8354a11726083ca8a76870ccbb3a62c65c65b762aeb69e283986086a720a32841da788b91e5972de538b687d99d51465cf12deab83645aa1a5bca28988dd96d674f149c3326746f9975fc4e43d4c11be8f84c8768f1304a692529cc703046eaa2638384a12e42dace98b3c4a2a0e043b4e5386186658b2a230cc707aa72494af65c5cc6199755c1975ecc70438c718662c579ba2e54506199f65c51430d5732e2e8910c35ecf141c434614515073b437ab684897b614f149c9f0376bfac621c6c8a51222e563051a726184e4b68f228caf65c5cc514af2da30cc58c590d4e5b729c14d39476a8a1971a762c6cac62bcb921a5b8b98b90f128a1cd614b958c3c4b7986ab862c618af5143d4332609453b4b902ec5c90e30c5d15e19930c5e8b91ca2bc913c5071451ca2da122c29e29391a0cc9930ccb2ea295162cbd96f0ce89565d631971965796e1bd332514790d3a3e1a630abdafe272316a896365cdd1a72c65ec15ecc8c5aa25ec69d635fcb786182bc8328d97284c717332623e618cb8f123eb1aae19703324894232cf115e8fb0a9381ca9388a986ab96f1850bf0e521c65caf20c5ba8a0374ceb328f9860c36747698d62c3b630cc5b3ab9863430ced2857954507355bf))))
(br 210
(br 95
(k 7 12 0x3741aaae83164c8cb3c4bd04e4bb2646a855cd52d45b8c58a118b23e5e581304ed2e44e43c42445a9aa3944e467146bb85bdbb2e62e63c5390439aa8faae1e2839862445a8ab2e6264dd9aa29478860c78ae6508514ed5e4614b996147d27)
(br 74
(k 9 15 0x1aaa2b3a5e57719d172ab8ee0bd5e4186dbb160c5aca2e6d690e16e272c5b6ec78708c31bf1f2594b78f1186ce81822453916eb28f962d570ab2c25e478a4e53863d51020cdd51435463aa2488c10470cfba26fcbb93e788cc8708d355c3c4768e10f11c22dc76b1e1da3856f5458b1452f6a1a0e2de5740d5664d3aa21be375451773c4a48fa0e31ba9c8c11e21b54e5d11650ed3e5510769f25442d5d12845d4b18595cb5444e48a8708ed2442d4609f2cc84f9ad2ee16a304f97241823548316e1a9634e6a72e88fac58768bd5e45d4304bab16172b187189c8b52f67895ea1862cbb89c986ba85c8e1186b183858b0c758d5109c8bd2645b95e7db2e1da1866f8d90c31be2d49c9ba38476828c60986c589c8d9182dab2e1271ec544ba8c127da731c3b56118b2f25745e85a9da5c818f34e6eb16214bcaa20ccb9ab998b30a5853908d3640a11f4f50c337cc135417a5dc4885a8bd2bc52a7235a5dc2f45c8ed27d070bd97a234c10608912e66d408e24b3a5847d1f63b4d53c51f)
(k 9 16 0x272376063b325d58b4e47d1390788d562c938fa50c8306188916a3844f0d518e3c5bb33250cc59aa2ac788c74e41f2c59772720d52dc638b52bc3e4638a88af354e10e11e293906508608508c131cab9c62ee0f1284bca4e50ccb65c2ca3e4419390f91651f24186e8bd4e5972bc3041c2639611e2dd875c76b169c9860f1284bca4e538768f10ed0bbae6788fa29428404f8fa6e8b5196cb81f597316bb8a73c4af0c714e18229ced30c1829c8bb85dca114e9c89f3c4f547c057979354609bb272bb82945caeeab8ee1be3043b6c5876d7313962db763c2723044fb1627261aae2e6674b097949ca7030cc59da608e10c115e648638bb06a9da234c11860c15dc9385157718d63caf20c5dc728e11862f293b765081651f4d52bc5d85d85088914a5790622a39462cf16ecdd41c62c41c93b3e55cd386385345a8609da2bd852f22ae2bccc9a75cc63476b166a8c28ed3c4a10af0baa4e186cf98e0639e2508618bb15e4885796a6a9ba1822341835ccc59aaae86f83e8c591a609da5ca3e3581733ec5159d2de5e5770b518d284b78e3172ab8ee2f26742e630d9d08d186c5b1e3b62c2b28c29736b427cd69655bda70719892ca5bc618609e2ce8c79a71867d828cc316f6245b860acac5aae0f1674b79612f29394e28a0bd27ca19e20c31ea10a244e10c334e5bcdf0a8b3a62cbc9ca6a829a709aa3d476a8a33a62c5249f3c4a118b1bb19d2864192239427ca19e26e8545730ed1e23858b0489da2f5792865ca0e0c7a4e55cd39e21be2a2614ab9992f22a25e4bab4e1ea3858b354354609e25085d5a7050a2a2ea62c5796a18b544579226a84f89c94614a204508b19226a9e26e8574df0bd182788e11391e22d4234c13b4b947c87)))
(k 9 19 0x28a69cb795d1750bf23ec58bab0aab8ae85e457b263c2394cc9bd67c15e6a8f135237ae1aa25d58f15d19d30ccfafe0cfb06435390544a2b165f833af7aa233a5e54505bb325d43b45baa2c5a0e2725842bc61a8a2a2165545cb2eac594ec7b6e19305d4b113e838d567c4b07a976106b2822cbaaba3a29cb3e13967d8f21da70e0b6e1aa33a19650c9c9e25387a8c931ca319903e4a3664c9a72545db04690d2da47c9cb32574c314521ad981ba63c838f5192cca8a39a6d4869ad33a375cd36a434d699d106db8d99ad39a6d5992f26b4ce8836dc955441b57d4d68c96655d1a90f96dc1f2435b77d42bc4357964c27c5b88b3257506a9452841e25086a939374c704e4f11f2578c329ca362c3c46f9bf1aa15e4346a86f8c92e461aea2ea2bc3b8a30de8e141c869160f531c2ea675d12f2838df20d450baba20f9664ba94e6553967d970674bc90d32c09132e6e8e56745c81caceb2e508394a15e507193063caf6f59719d38219d1f669dcd1d11463d4c7b82cbb32614bc9aa10d16a708ed0cb9422fcce9ca5ba8a06eb32518366b6b325758b0665b332ecfa3e435395dc0a151431e9c8a292223e5a9aa6e8b906754516a0cc9aa8fa726e8658d53023650d3843049c8b511f2f26382e5394344e5450c499321c16a8fb1e51433a6e8de97528551354ed0ce979514e517505d51f4e59730631e60433a47c86b1e605ad0d49b514ee5864b2ec4aa278a4e35269c435b51991a72dc0bf6cd9933a332d39aa1821a7745753c43cecc8c5b9e177305a76d4dfa3e0f121ace85f8868868c3674ccb6ec481c2ceb6e69d8b544186c5864a4e1cb36a434d3b160c13b4788e549c4f0e88dd1c23247ab161e23552728d9755d73)))))
(br 186
(br 147
(k 8 12 0xab84e58f514354af17931665c6a95d0cca62355570c310ea88d49790bc9865f8bc90ea29ca0d521c5c87d03e9aa4342e21a75bd812d4b955c2f209931573192b2a8a07929c5f895182284182604bf2e42e4bc99d3221411aac597972431d9521c4e407969cb92f28386485058b4e5bd1f5513b462c6a8cb0a31821892c44c464946cb84c4c910d2fac0931304654448c928d99312b78518b51322e58d55c264186625a94e41913b4b91928386a86a8bd5046246a8c95cc32ec48c9645bd09f09930c1965e8dd62531544f1)
(k 9 14 0x5dd4d32e32ea48e78b90c5b72366c4b1a65d5716d2de162cb97719755c316b785b878962cba860d35bc06fb7a58a82cb8305495dc634cb8d518d3c55730d630838b762c69c5059758cbb8c58df10e58cbbaae06eae65b4bc98b29c5e5070d798b5957704c9e21324e4dd0f11ca2c66e9620e51e2374710e55e464946cb95e32e0871465a93937c18e3586ab3e14631cad38c0ba359971c6518852c45345250727ca089c919354f116533206b15ab2856962a49410d52828c9ca5286594d14d3b429cab99739441cf10c720e18e2ae31c8396a65ced0b9232196a49e20a717eab9773944f0bcb6e55ccb9775b45ccc58374c70a7525972ee9c986a28cb8b10bd504182718bb98917a788df55c13ec58f95442ae2c4bc8f96bc1b2568bd5056319717732e304374b138c41c608cb82f464b2e6394d14929abb9467885b852444b2e29abb9467295e0a095a6c8df107132504f10788ce29a29a718df31c5b94606596a28ce30c114d41cf119116a504e52fc5145a8c11c615a7282dea48f26e962528cb8376b7996535770c1051b2e6f98e0c125478a0e0dd0a711272a8a146788b955cc306395a09515a8a8851651bb5bcb50b90c9434c107908f9325a9ba6f8ab8568a19493745e9770649beaba2a06f95a2f45dd91324850c736e2ca1656cd9155cbb9827184482b54911250545191282719ca28615e0fa574b517a8386485eb925242da6355728652589304f121d31))
(br 193
(k 9 18 0x316708708ce9e23952705e5a52b45e98d1271725f8b09791272fce516d0c597e65cd519678ac618b67cb18cf96369c316b799f41c1c23d58b262262588c596d26251b2e139072a3e2fcd56f41da385991ca83a4eae81b76a58b4e46293106f9923166bd3957417e3252758449c31c93ada1c25b8316d2b526bcbcafedb9270384fb694bc8de9462c5971b724eb08cb96124eaea7257837c62c62a722dc62c989463164c4b165c354cea4e2e61123546cc3558b5cc3165e4af18658862d3918a29c5b946cb9a70cbb165e465cd549d65053ae669cbf8374e11aa93ac2cc84c4c5b326040c332ca716e49d65062ada2dcd385fa4eb09ca2fe2c40cb1164c8b097f314c596e5b5a71791aa0cb1aa5e45e4b7504b165d6351415e58c16e57962bf82f257a7231e28a9c97b29cc08b76dc10ecf85857f58da715d41d4d031630d73376db94e1ba3c4618618ab36ec5a0e070b1651498b6e1ea3844c56315e5b82dc7ab1616eb18e789cb6e618a28d299934eb19aa63831cab15e3d415e70a6283afe18132a8382ddb70e141d8b1a71860b769ccaafe62d635bc35483829c83b167a85798b186a28384c5a0e98824cd5060b7a4c4a70ad2ba4c4b758d970ce90d3549281f2d297d62cbca7210d644b097317362c55860886a4acb8608b75bca7055b3a262dd98b0b798e3044f0b998b3b41ec499c25ba0e9380be7a93114526253b2e2dc09cb2a4c4a296f6dca70a2b2e5bcc730c39e0e12622fb2e5bcc707c838dbd4e4f51bd3849894e2dd8b0d518b6ec6e862cdd21a316dea721ba3843d4f128a2c25158f0769823763847cb165856f29d2728c62c6185ba6214e0f958cb916310e163394b74c5a720e3166ec514788e52622823547c9221413c4a50468f9604b969d272fd51)
(br 200
(k 9 13 0x1ca7a872a6249d5d2721612bac082bd5d4c5431151ca0419c6c68e51e2087244132c49caae9ea31a18138c86aca1922645caba9883c4830e51828f907015a989ca2e56f1e2434a749d571152ba31a574789ea2ae98a9a0d35dc0872d4488e535478aae0ad544a68f10c5aa2d397705758b1867285e8c10e52a25282c4c121ce30bd0264915dc6199613e609e2aba6216a3941aa9c8c13024385a8499825c9da0575312056f3942a45b4b7982312729e2ab83c486b461f26242e5cf62c27c2445c9aa5042e4f969c302d1814a408d5394768f162d6f545272fc19735557072ade2de65d4329a1c63166a90d55c1aa55d8b32ea89c231a1af5ddbd0504e569c18ecfb2eae80b747ccba726a8c59c61861e429c8f99730423e31997394f155c1f2ca8bf9a707ca3e6bd5762d513d405a8e55059929a3255d0c5afe182cb9a75442ca7295118b38c62d0d1771af32e619e2aba6206a8e16f55d15d0d54e42844a89917e62cd54e41eac69e2cc8272604b534a78982ab86a93904c9e23249cb4a0c91df62d6f0d51e26546243c4a73b42ac70a1ac783c51f21acbb7a1c23c53102fcab3b46e84a8de98d04a9ea8fb162fcd53e55149ca3)
(k 9 13 0x2a25741ca3c54d5dd630449ca1072722dced1e25c839443aee1e283986a282dd510bfac662c2c621ce52dda705758b39461a0e28abba620bc922294e51da2c278862ce51b23c56f04c90e2e4728c91e2a283c5812fa10e1f2488a562c3e43165e45c9da394870bc9f2488a569d5149c1775f5450a18df29cbb8b8b2e5e5410639073843c438539504374bc90d05c8e520d6f515610cbb5258465cdf06fb2e9c821ccb97329c6246bc8f8f121c6249c95e63a86708f517265c9384c4a70e11ea63a860ad385391a737d415744e4a0818e56b5ece8515072e66e87a8728d3182c08f12721ca34c10ece8ad50c15a675972f2838568df2f29ca8abea9228a3c458d7d0579632fa708f51c63c4c71790d52c28f828abcb5e638bc81caa2af24c9250e15cc5e4a48374af4e4304d32f6be8eebb80d31cabc9a920d4541d4d09ca8a262515a70a506aa8a5c85754d2921793554527243aee2621b322c6981748714a72a8a8387296d08f97939478ac21ca5849c979515272fd9f))))))
(br 140
(br 171
(br 172
(k 8 13 0x534ae99d0a55d462ca79ca1ca1e2618c11725f8788b70bd2ba60ade5945b98b1aa7083558d2ba5c8c598669831a574b534c789753ec11a5b5090d330c34c304d511a67c424608628fb3c54f0d328a61b7e1823547281aac69825c862c62cc29aac6a121ca304c374463430d852da062b1a4688a8e52125e96d1bac5acadc8634f515d2e43d4709ca33a326aea120ae972608e51861c63547898b424bf15d084b3a1622dd5d5bc162848c139a3c4c5b1a6982ba5a8f134c35478a127db2231229edf8fb0b319d67ca78624d2aba374ce8e49a52ea6a8f962d6f1b318622ac2823c5faba3758b2da2daa7aca1e21be3c4c147dc30fb36a0d51e260a3e2ba2ea18b5b5152126a9450c4b265d4f165d73)
(br 123
(k 8 13 0xde2fc5f4c68c6b161a6bb9c21ca7a822c598b7316d7827cad1772dcd30bd15a5fa120baa123d5bb19d31a35e7a8ae9c2c580f934d8d2eadda9e1a65b8378b288d2fc62c628ad2ba708568a518b33e5e853cc537c13e568c538509060862d5d424728b70ded7835ec594f594d33d57d23c0b62fca329a5b427cbb9892cc58867cb328c27c5898216f28c3d8ded782649293e699ea2e25d432ef68c12eabe96d0b309f34c28cbd0588fa62aba18a2342f4468f55f42d43ecbd11ac8b1a849e209f1e237e5947c91e0a121cc589e18523c5958b4e4284658c516623cba96e0a132c498a30ad1623e48f0a31812fa568b14e432c6288f3165b8ded7862867cc5a725297e0b709f162569c23746282b49c93e2dc2cc56aca7a9a6070b1abb86bd8b1995dd653ed45)
(k 9 15 0x5b5390d7afaa286faba1222a45a8b98c4b5e6353922c2fa5b54534c30c1c6ae9ea608272ae96d2fae18778df5cc5c45cd5d0df1eab698d0e30c337c548d35f4770fb33a0d51e2c6ae633a3ed7d04e5b71e2524b7afa575af21d0906a9ca70cbe8608be96d39414634cd51e2618b6972a785b4c6ab60619aab69a63954515d31a5b4be8598c92da3b85b4be9aa0c3312478d53945b4f121d092fc4e43847aaba0c5ada618c58ad07d5cc23d5d3d4c104e4b953c709a60ef6747d88f08b16616641bc61b56341a6304d517a3d57d0e3574990e11aa1a620ce30b91c623cb762c6343ecc5ada31a23d7d2ba0d53ecce9af21cf14243166a8b915b3c42d43c4c10c0afa7284e4d5048b1a5b4f130c30478972a78c48c3089354778728b297d2340b32d4d51cab695d38c5f462cadada574f1424bf0355652da728b98bf30c5745bc3325698d2da6a9ca7082455d06ab1a574f102e667c43906c69aa10e71853cbb8a710e41862c7d23eb98ae94d6bcf130411a3e45957720c5dc5bdaf1bc62573394f518b0cf97729e418634b317e4c82cce11eac59aa31604c9aa294b32fce315d3022cc21daf33a62cf1424a364402b56523ce55f40ad3957d2da3ecd51ba0fb5b46e94d3c42b4304454df1773c57d0bb9f6b697231a1aab68588a718b08714d2ddaf5dca55145f4a687887d8bf2e417e34c7db521825c837cb96057d6ec2fc5c8fb47c05a97e304f935465cf15b4374ce8ccab665c2fa5694d13c65d6d514c3062aee3545695d18918618aae96d56c1c63ec59b72b69aa394628ad634394ae8c55942b66bccb94f0c530c5b9be0d51822957738c0fa628b51aa7896214f1865dcf11c60d51f4569663246f8598c92ee5b94616233e624b69a628c67ca52ba31217228c569aa6f8608b514a788ae98d0ad3225b5892ca2fa6743aeb79656bd773948742575)))
(br 143
(k 6 10 0xdf1baac8b902e59f65c2bd7753d75028d9f53c1f6a785897520c3c4fb53d9f65c3167096e0f5644ba8ba8bf5ec3d4be9610579c2588bf2eacfaee9c83c55901e2cfb2e438488e51b25b9773d55d)
(br 167
(k 9 15 0x3163168a95b4e45d4bca8a0c69425f5155bc67c789450be91e9cb5e2ea3266645782ecd55d5393ec5d4bc8314608f11aad8afa17969d8d0c698b64cba9b531a5585c9a63146edaf1f6bd85e4a12fa0be8ce418c6b76558d88876bc13e6c9a6b7a2a1793942da5f5990be9c2c6a260f1635750789792fc316c6991055a26bc9a6c981cabeb2e332c68f15ed3918b35e3ec628c68659925b4a68728f11ba1ba3957d21d75515770a1ade1975bcba91e2e40ad5bcba8df5e4394ba8baade364cfa865581f2594df15abc8bd97515ea19a61a62f215e1a6899be16228d4320d450b91795dc5d478a9a2f2314788b92fc2945e45f5133940e544db733e37d990cbb3e1e2db8df5d4ab064dc16345f444cba956bc9a69c94e3825ec2ac4388f092ab6c68c69770cf8f1244e197b6bd7d6ec5bce197b0d31f6056962518bd0f934c7d91e0d623c2b4beaf262c424708a528c424534e1634ab6ec1f65f4ab2c2b6a2a2862b415a508c505591a6f9435f4a68568528ad1a632cbbaf2b6a8a0ad384182394708d35f48f0c98b12b446858a9a3745247096d0c53745dd8d664375611931c208d18adbb1a14a385c30c10578a528cc691acfafa5585dcad18a504588488a52fc7d8d78d90a697e6bc8d0dd50458b3e15a2ec5885297ee182b4e111a2c4a083ae50af2bb95634d450fb0a317531a288d32c4634d79935dc31abe96d624f14e4f7)
(k 9 16 0x32e4181ca5d5451a6ce8a2b5ee390e0c120c524a296ec58a498d0a4aea8a830cc897573c30cbab6e292534be8d794229a5f4b0af2cfa7217531a565cf15b078bae1e2b99af284ce8fb67cb7aba0619ca425b71492c2b7828cd521234c0b686d34c7290e6a8a32fd9f0b99ca29a5bcd35641cabe98f1925342b4c78c929ad7aeaa2aee1c21c23161a63051301e2c8b1a558d33d54d5741c215d38484afa478c599f0e102b49f38427cf562d4d2ac156634699ea78a721b333e7d8f50d32b6b2834c559be5342b46ea724f86e9f20df29acf8ae98b29a2f2bd89e2b65e4c1965183332605ad36e3065e59f4e43165955d29a0ab2b4a6b6e5bb5e29a27cb28f902d46e8ad385c50ad11e7a8a1b3e2582b4f514311ac582b49f1f2cf8be0f606e9be3595657b862f22bccc86648d6dcae89c8c1a92634a697967d7d5144e431a5055d067c6cb2ea498d17d05fd7d3847ab1aa6a7255816d2f462ab635e7aa72564f11972f2634ce85f996065b2e56cbc94253453432caf3e4b0b32604ba98b1a65341792b59d29adb96e15d2b4664c095d36e534b72f26fd396bc197564bca8615d32ca10dd3e42fc568c69429c8a68a50991a63645795a5bb4a1492da5687d8658bf1563ecad0e11ca534659dedb82fcbca72cfafaa2aee1ea5642c465a1219d44c0d95d42ea5588f674ad19f5f50952459434d5d06c99f6bcf550c604b097507c932294569c36746955d1c91c1504d89815f415a2cc5dcf534c2ee1ec5895a282ae996278698b30ab2bc2c47c88d62c1222d4579612ac2fcd305d5492c21a62cd9d2b4be95d6bd772dd455bcf7))))
(br 160
(br 143
(k 9 16 0x5d472b3e32c2bc1ba4c8b96446645caea6fa620d53c47281564c95e132cc8b91cac8816d2bcc59565cd970449a766441cc49e2364bd8e567d833d418d2ea63b2e70cbd9770839773540c8a0e6a9be2d4354839e2578839160df65d7567d591a70639aa37d4f0c75d45f831d9734e06390ed3b8629ebdab2a8867c8702ac294bf16228deb67d4f1750c58f13d41f375c8318b3ed4f03326a8b91e2b98fb6f4baab2cfb2e0c59467a8ba8634af2f6cb843b4eac96e1c219967c558cf80f2aeb3ecc95128cf50eb9732bcba8cf9510354af67cbab7a31a5ed8565c67cba8664ba9063ec8769d591752a210633e5ecfb71c33e644fb17530615e0fabab3ed7b2ea798e322159664ba8ba9592bd7b1610b09c2574b117e5d46f415d66573156579755659f5dd390e516a5845746c8dd1ca2bc1bac8aa26a8bd96118d2cca89e21ba1ca5741ca9cb3e588172768d9664ae95133eac86e9510584aeb3e9c9621e23944c452b923e5750d90a8b4e6386f58f31a65cce9853c4b0ab2eb90617531c728664c998d2ea2a25d5a733e63a721992eaac9e22ea34e3922457d19133e395a957431aba83658f32eacaa26a8cf9992bab0ae619915e9c9610c717b2bc6caba05e4b52e4ed1e215e544789aaba8364788af3541ea3b478b322bd390f52c232e69d391326e8b5192ae83d4d501b5393d4dd5459106e9e23b416cd55d4a30f105d4cf8e263ca3063aa25d5070b532cdd0b5272768ae8f10ed2ba3c4791a716a3c57518d0dd63c6346cb2ea88af355590578acaea788244d557416a2b4e10be88b1f45c8af3c5392c4ab06a9221aa6e8b91a713967c4885b4b512230d6107914a30c6c86c9226a9ca0a33542ea5a972768394bd0488b522d5909114a35465a9e544f12fd27)
(br 147
(br 105
(k 9 15 0xbd36419f322ae9510f12fcac85659117d3265d4c6a9e5b48f70418d3c4b32ea0da3c4ba8992fc56b3a1661ca5947697ec581b250aba2ea32263cba96664c5dcd397517ece8ae97528ac5aca16e2ba364a11662ba212284ed1f2c58385090509c26c86c9453e59d6351335434e2da6145699163c53c17569d73544a11a707bb1a31a2b45ea266458f23dc103545ab1a244bf0dd06a8fa31a568dd38418e515653d51362c2f45aaf29c8384bc9ca05a8dd44cba9f2c78c796f64c2f289b7e06a8ad1727aa263dc5e57569d655143547086359d3c46e83559d31a5e545067c912f2b798d28a72ab21c16441ad6449168c2b416ec88c74f58b0c6b220ad0fa5b9bb62c39456af2d381e76d5914f47b84f4d5634374374bcab22b47ba8ac7aa20c5aca634e1b4e26238e68d912c23761ca5b884b86c5ade31232262dbf1913165856f0d51ee2d42b45a9c22b2264e56359f57507054aea15934a9c83545988f15ac98b95443c59f24413d694e52ea5a85682d5751224e4ef1893d45d4f131c0479ee488b92f456830ab7b4a326a8a7a6c8de8c98ed2445c8ce96d1795bc674c5b4eb182444c97e3dc21ca11621bd1f42e4b162d4f63525)
(br 95
(k 8 15 0xd928a2b258d8d0b928a1666a8a2b1639e31add8bc98b6dcab5940e55e4c5a7231a6fcbe83b4bb1ee12272a0e076b16c188f4e55d0ce9aa10928a5d86d59d3c45846a9ca839255659f0f115908b584848a967c1662144c8cb3c47f0bbac644cae8aeac25a82845a8f226454961226a2823c509aa28a778c68b52f60f2a29ca18b544989e25286a8dd0bb97d322674d52f27b8284c59aa7786a8611f25e4a295a5846aa0e31a929ca33a5b4b09593c49109c979050a8a5ecbb0cb1aa4e4b53b46c85858b1964c4f12e5a707297d332c19450658d56f4c28cf956c683dcd51e239439478afa1f25687897a326634cf9453b48f0c2a72c5865af234e98a9e1aa4f45c82d4ed1cac89851e323c28a83b1617a2fa728ed1b2bc869ccca0e67d310c59613c45880b758456922839250644ae9228392523c788c59aa728dd2cd6f)
(br 85
(br 225
(k 7 10 0x1462c45445895a2e4564b30b115930a1e258b761de2a2c78c8a9e518ce96d29e7b9960a31eee0858b169c8bc8518f71cacc83dc584bc959395a55bc6447b98b63435418e4a8a33b462c364428a963cd3a7a19128c3b5590ceb1e69d3d19d3dd935452516f0d4a7aae8c78c79793dc6741e76456f62d3d5441ee514bc8c198d2f213d2cce13959f13d1da375c1262c89795bc1cac68c68c89732f2a89225158f56507)
(k 9 15 0x107322584365850b51b21b2b685a8d94f46eb1e1ee3959f0bd9750c6a26cbbbe14541c60d6167c1aaac8a29755945d484a7a1aa645510a317528a898479b2429071de7b9961136c42b2c9b1a31aa894518d28a83b6a1f20d5634a88b528a838da99928a585931f58f6741e2c799f084ade0ad71c71cc731aa8b221a7564b1ada6144e46c8e50f716228d6f17d15aa887b8ad1ca21258b1a1966d4728728d55f464cb699f0a31eec68fa1462d432d133b41b2518791ca5691ea7b8218d49416a7699f1b20f763428ced1b2928244ed1ca56b261da2b5855e418d28d4f2262b283a6231e18b2f2cb8c58d563d1305e50767c2cd390ce8c9374599791daa2ab2179515610768e11eaef9451833bc8382eac58768ad35abcb9e0c49b29e97531a1968997977d9717527a0e51aaaca8a18b4f4d963d51044d9734eef8352c593165cd3b9e18d0a36f5390790d51ba898b508325472a0ecfabab986346cb0613d3645e43eb1add8545a736e67c5740f16758d545bb41c5bcba8c5b1a3643325f49898b53c32c77aba849461590af2629e99632e3065958b1669c87886eccfaba376a8a7a0f12ba3945097967ca2ab2838f20e562c3c47a99616623cd51392ea635250b6b3e6ed072c4494cf8b68728dd32c196cb9660ddb2e67d3d0a51c2368ba85a9e23e47d23dc10634ef4959d072b1a365790e518d13d31a5746eb226142cd6d70465c6ed8f0f51611f59f67431a67d6d376bca0e7b8384ad18d2f21b25f4b6b2e17563dbb0479325d5a732c544514ba8a92a26e85d4b53b50707b8af514ae8424a315d2d4284d96ec1422cd452ba36484ada0b52b46c95d2dcd50ae9ea1ea3dcbc9b218d1f431667cc6aeeae8b19092a2569c20644bab2e50b820be33258cba95165d8b3753944dff))
(k 9 17 0x7a8ed31c5c82c58b3c42f664c3269e8d930a3264c4c296ab791e2e453c9895933a789961b20ae96a708264c73753944c1972ba638f12c2d880a131c488b51cacbabacf831cef1da394564f116ac68cb961072ab22b4cf8b55e54541c2c69e8778f11853326cbf22b25859f0e51b231c5c8ed05c8a55d49e8dc8d962cce9e2c6a4a17b6142cc569aa0a1664bc8395a55bc3958d0c95452505ab1e16e0479c23946eb22614b08564a15e56f16f31a1522bc284915458f1ec1915643c5615bc5158f2cd070a89da11e848dd0e108f2c2728dd0e5212cf962083ade584e51c216f28a508c716a768c699d3c4244729baac8be8c893130ab783c4c6ab20e5634c4aba091284788b9545070b09ca1da39478aa292a7a41b8604c4dd65c1a9664c99bac7a260284f565d131992123242842846eb169c98e11316ad49752e437409116e89b324e46c9426aaba16a3745d4ae8575992ea17541c6a939374aeb32a2b2e4f4a12623c467c6a9750f10839ba36464b325d5456741cabaaf2ac8c9831ddf11c83863891146284bc9de14262cbc8b30a11665e5390f92266c89e870a265d478b1a1795d41425e4cb44d4565c1426a8e49e233a5e45e5595158f54462c62cc18b32f2a295d58573))))
(br 167
(k 9 13 0x83384548708bf1726a8f10b6b06a28538df0a7151564588d331cbb82fcac9da1a62d55929c638ac932789723dc37c60c5f8b537431c4c8a33c428c638dd17a1ba23c558bf3c4f7295390b51f610e5b5753162fc86adebb85885895a63835eddafa5b42ac36a368bd23c8697e7b820daf05d53135eb7aee17a2843546cb5e7b9960ba9065090d1f618328cba87dada3225648331c21a508cb3dcdf07c5af20c8686a8f115e7d835ebdb2e21ac6aee0fb1a63e86f8ef2b45095651817a50b86132698fb56421a2b45090e58c6f9626382c65f9aa28411e284bd3d40a33545897e869ee9ca1217d10634eb696a1064343dc354c76bd090c69426bc5b57936434cba9bb0a70ad31c830ab06e9567b996a88be8ed0c71eed790d07b9aa2fc1ee6a9a6b685786c97931c09116a6994e6bc639be41a8a18d6dc5e8558bd3dc0fac998e18d5b4cc85e96d69ca10508b521c83156cb82c4ba9421c23d46e8fa638be819767d7d28a509ba7bb5e2da0509ee6a8fa3d418e718f72f40a117e34cd55b47a8bd63d790a31aa2f46f82fcd50c4946264369ba7ba1a9ca260f72ea638d918d35e14ae1b760c9b1a53869ccbab20faba98e41867c830d30ab2541a6cf86f4f1634b1078a1a364bf29c0f11b2d796d5d4c70354ab1e22fca50d93d4f758c3d415ecf90631a64d770bf17a6345786c80fae0aeac6b6e10d2fd9f29c65c19334e5dd8d32e3eaea06cb266999f185316e1ab21c63c4b131c1565082fcd51e25285e8ab3d4f74e525)
(k 9 16 0x31aae86bd75515cf0b11750d78d7aee644b520c8717e0ab17ebb8d78bf58cb75bc64433ead98d15d2fad794218e2cadbb169c86f467c4f4d958d6f0cb8c758cac8b1aee61a4a0ab03c59f1b2b19ea9285b8509624346bc578bd2c66582facf91e434d54241613645846caba1997041aa5faf217d2ba364d517d17a1326e98ed786ea1a9ca261af0b33c4bd21a0b52ac5e85bd7d1632f62f4f12ba365af099434cb10d1453265ecae9751653ec8697e6aa120b1b3e364f531a5d5255dcf705f9aa1721aa39559034d3d62d0970cc68ac8bf03555915a5d59d17533e76bde2ca5d423476ab23dcb702fd9d67cbaada2121ba585992ea1ba7b8508bc9ea3b41ba2d4bc9a66fb2616d2f2adb3e89a8a31a06fd992127098e898f72ea33a17d2acd788997d5cd97035456a12ce872a62c6b3e18d56432e6355964c1aa2859d07bb2eae975173634be96d35ecfa8abb89e8768e556433ec894930a1b14f4588728b52ca08f2cc9139477b22614bf13d0384a11fc4589e1912fc285592a2dd82b49e9ca3d4b734c644579590c88559c29e8acb76358b170d8b0c8ab22c47b8768578b54f45886a9eeff828a2ace5284478728910da728b5644a49852ccbf0bea7a6345645697764419215a488df2855b30a2b26346455d62cd318b0b8b3ead81ca2f470b169eaba15d0ed354c4b225d55970dc10c682b4bf2eac88c88bf332c59975743b5494c40c89894f58b5445d4bb97d09eaea1aabeb3ea483166399f4f467c3dcc76455d6bd095bd07))))
(br 190
(br 125
(k 9 16 0x17526515212192272324af02e2264c516a3245691aa2802d91a6ab162bdc30d8b5eb1aa2848a8945384179425451c2bb9ee0789322a49c8cf972b19451c232e30c3162b49332e2ccf727a1e2177316b29972c421ccb8cb962ba811a6aaa265cbb824c59b16b29ee1c61e2384c32ca6253d6bc3c42ee4c8c31e25886259115a58c354c48ad5dcf70c30c09e246a7adf8635912ee152244478d318613928448ba23246f8c3644bb98e11a5dc5d4354f1644a490e5886f8d50ccb22c68468d565cf718b2fc1e246a7acfa12ab86f821cdf5d43dcab96a3c460c5f8548f13dc25418e4c9e25c8639869c8bb88d023d572c455cbf08d2ee644234de9776ec292488b15b4f735435456810e6a8ad6444683c59155cb117e3220c53c48d3dd390d50c719155cb104695a314f737d090990989326e8b917a09931c5d9aa18e18e9c829431cab9722bc7c9be4e57525418e699092ae35415e4c9ba021cb91b5750c5424698af37cb10648c537c478314a5354f74554f04c4619326e8f10528ad172a79aa063a9e535392ba29eb1818e569ba0f9312a793137c6a8f15d49514f2ee55c1bea782da62cc4b3eabac62a865cdf2bcb11772fd1f)
(br 120
(br 143
(k 8 11 0x32c544a4b5a1ca18131cdd6241962e44c96a6bd7707d0dd294939aa27252418955c98a0e2626049907d355752545dcab829c43a72578f526227cba9890dd2ea658c49753554f17555c2a4648abaeaa8a4e51864557022cb915e9ca9e0e50a5172baaae1960b51ca2d8874e54f49c29ecf8a795619f2e4a79576bd632c40996455719114e9c8658d509c8992d5572a203094616a264d51629c94a15226458d392452708720e9882d4cb05a91e265392e4bf)
(br 132
(br 156
(k 7 11 0xb1306609912eea798e33eab8b117e60cda98553cb18daaa29385b4bd03e8b328c6098a1772ba5f9aa7b86d4bb9ee1626241f427c6a9462c4c705f9aa2c43148d3dcbba9e04396209f312cf9eecbaaed786297f021cb12d42e66459f635570b10608b12842c4c53dc5dcecaea1622358353d0d)
(k 9 16 0x17e0a56bc869ee2e615720ea895d624570aeb221823142bac8b7e624f727a4685d49eaae0a355d2705ea7a8398629e11e28d5715718a2fc53ca495723cc107d14f2ae5e8c1975314cb06988f55d072c455c32c5f8b364449d831972a22fc1f4cb08f08d1223598a7b9aa0658c119d3556f3dc5240bf26469ca134d6f41c16f56d3d49c0c51aa498b31962d832ecc9621aa6257527ab9aae278b784397753c544b196f2ee11e22c518cb53cf717741c3bc305bf2ee354b51a9574f710d2ee10e6aaea13e9e853c8f1461ac5983d8cb0d643962ab8cf8bb94f5ec16630c5990e53c61962b7851aa20a130c725b34f5570c319f19f3540a16453d30cc5aae0c341cab8d55446f4d78d79aaa7b8637849c3dcd513d2f683aa206197741c7badea484f88d1aa2c41625098e5dc2c46a8478cb6bcbb9eea79561aa18a0478c555cc127c18a83862982468a79512ae314d53dc284645570d52aea496204faae2c4a4982021cc355cbd1ca18d55ca4951235074f4d30609ee5dc33a314d524e0da83aa20c15bd491490628da4345e93e14a2d46286597a618838cb182182479622e214ac8891366664d555cbf6ec35ea799d28a2ae1076756f524077bae469892ee11e6bc7793eab835464aa2a7831ae0ade5ec6343bcb52ba62d572c5910c597755c624bb8d553c312a79572ee93ade53cab8d52ee2ee2926ab5e16a989250aba920d55256f0d55459d17705aadea7951434870c595b0a51972b63eb22ab819f645af17732e1825dcef7047d21aa78cb8e0adea4962ba85bd4f0a50b3644314ce90d15c19f644c285e8b56bc8f0d52cc2d50d21d570b51620991225898913eab95149c192368b50b52f5072fc26267d0713109f11aa8a4e06bd81234a48812d45e86ccc11ea05cb0238cb531a46b7e1823d45cc778e335e67cc59b36445d5492c5574f483049581312354b1a9e52441c5fcbb9aaa2869d9132e0c17053d55d6d))
(k 8 15 0x1ea6242de65d75189674c5aae58435455ca2b3a4c4354c48c313e5d46e4c4b1a316abb761723248354427aab85d5572c20a9634264a354419931cc4aa2372664172ba96d6255730465c67d572c29ca4e28630617230d7531230c4f887284132cc85cb122c48f14e14a10e589772fdbb18d087172ba9063066056d3047441a6df8fa6245d4c18bf1822ea4c9720c12c4c18bb8b117e7b94a0b11562fd830c1b525dccbaea61a72a7a1a2de5dc286b78c69ee18e0d331d9f3063762a4f753d630d48b9192624172324831aa6258b05cb0231ac4a1aa7a4e1ea24e58c7ab521860c514aa7b5e5482c45fa4e3d4c91752e42eed485d54f3164f4b697227a29e49cbb8c5986dd96d2a58155c55c2c46198b35e0b9043b3e41b5e2ad971a937250c2e41eede9772950d6354f4e525)))
(br 110
(k 9 16 0xab3dc3dc4e4ba8aa272cfa9e05ddaf53cab9324e4c306a98e5dc4e58b19150c4e5571510b12a464a0e302162838bb9434e431650d39354f73845d42eabb99603caea4c9be988a895d14d67c5c4b68c19972ca9ca8a5dc2f628c5f8ab18ea89455bc0e528a469ee5dc544cf971151272c88bd9b118eda8c72ea5dcf732e5dd7b11567dbb0c72ee418bb82b4cf8af2acf717731d392845dc32c6a8a331233e9c9ee62b5ea78132558aeb3e5ece516a2dea2a0e898c8828d750ab946186544c7264264b50519c237ca90c716a0b128c4c94a2266fa72a780f2d285d8a91553916a189454624bb80fa51a9ecfa72899ee86853c649565ec265451aa33e5145982ccd2a8ac5a720728a9284c598155c0f72ac5f9521aaab8c7544604604832daa2a0e017e518992354f4e45aa1a938294df2ea16a2445749c8cfac6588bf1460588bf1469ca9e575272ac29e49d512922d41c24ca2a2ae2ae5dcc30a32ea2fd2702c65ab3e589c29c9aa1395cc5445794658c14aa78619894c57531d1f)
(br 105
(br 147
(k 8 13 0xcf8b508493953c1acc8aa24894513921c544ae9452723e858aae132a29612ba839390489452c46195a2ae868a293915d2262c42c4b3424d538418d424a8922514424304c6aa204687d314568d51e54544c34a608c58b295713e5e8c14253d3d415a212324272c99329284396230cc708d2e4c11aaa793d17531a2455102e5810b9624b50c917260820c4f9622fc304569722ca47a124e55705d4b91e5453bc3e45445d557674629792c24e424aa793d2ac1422a5892725942343227c92230cbf22618b55d3d23c132c09790bcb4e67c69d3944d450cca8a67cab853d89091142a8b821bb2642a2598a13e454509272c582125faae5159d354e5)
(br 167
(k 8 14 0x6f8d521c618e10d50c10c138c708d50719391aabaaee37c3042925b4c167c15a37ca1316c8aae588354e31ca18210e718c8887395572fc37c314544a49912b4d5177162304234558b137c2ac8f6655b55cbaaee568da8b12fc1563e88b314d56ec5243046f8559aa62ada0bb88d634c517a0589225f83c88d2b4d54e4f74242e4272619de3e46f81325e93e354354ef1be394871610bd4e40c7284e11de6a88498237cb10a108f314354589c27ba2a33e6349c810e849392c40a110e58a12778f531c1092725898e0264d521d0938c7c8588c33947aaae0f504695a314d5424f749470437c7c94d15a4e58d0718a297537c5e5396b467dbf18d595a70bd9aa0bca121794258d2f66aade31a9caee15a272c68314ab08d1aa508468a29aa5691e2fcf707d1421325248709923c06b2c44798271830d3938407d245090ad56cf531d13)
(k 9 16 0x14511313d70d5114516a15d1f4d51ea0489aa5e8c88f5634dbaa25258b33e57406a91a9ca8a1656c4c6aa2b1a121891f2a88624c68f9544a683255131a5e54558c5159f44cf719f28a31aba89ca121c21391812f6d78bf534a4a260628bf355452b6849ee0bca9a8a8a4867d093dcad87b97e292baa8a83aee2ea177305310c130ca28a4a1249467c6a9632ee050b8e438a2ac65dc5dc69d9f525090b195b2ee1822b549424f50488a4b3e5ecc694537c514ae9aa899ee13d70cba8a89860468d54245ecd3a62a894371ccf97719f52419f424f70f72fc5dd755143025e545068dc73260e5392f78f569d4533ea48729a72f61ea15a284e55155144d075bc4e46049c9723027a87182ca4c9662ee509ca1de5742b4c133e1de38472822c2646f8fa0e1264872cc21cb93540b32644188d5dc5d48738d912c4594628c108d1622c623c598cf90e6a9c616521ccf821c6191e1222c4d5644e52fc52432437c5687d3147aa8a0f5284568c531c17a7a98b18b2725b49f0f518a56c8d1af2c616a35e7a8e162d6523c1261dc358ad81b4ae88ada91e5680b2c588f0b158c912fc23c4f98a6a9ee0c33d4708e513e3160708b530dbb0728b52f6384c313ed791ed984f827cad16a5887a8b5624e318b0d4b5e1eac5b12674c8aca9ea1217208730421c589aa37c08d2b4d518a7b82b4b13850943557)))
(k 5 8 0x2a28392714644c1c2ba95a58a12ab8a8a3e44cdf1ea24e24e608aba12514ef)))))
(br 185
(br 143
(k 9 14 0x7698ee1863b3e32e2e57515e5340598f9564c33545dccf89c95d1daac8ad2e430c2dc7c972baaae0cb98e316abab2385510488b541cbb8d386446caa267d3949c2a49c92730632e29a989275d46041d12cad3b52ba8c48c30b2a72d4b322fe62cd3841d7f70c62461aae49d51564c71750ba946939511c2868244ccab22aeba82bd591c28a831cab8644c79a770c64557245591a52b25745fa4ea8849d5b3061e4a316a31d590a318b31d511272bcba831c5a8c55645dd5d06f55965cbb95e0f92ba93aeacf8c48132938f564470862cbb8f22d559665574e4d537407a9273045798e5845caba18e3845c88b05884fab263982ab85f83d437cdd17a63ab2a899210e41c2a2c8832e6bdd127d751753055703055760418218251aae3123246aaa2c89833d42bccb883b7e0579aa0af5fdc331d512ee32e31665cc499f19f6fcc70c8982352664d295ebba7205093e838d50694a1312cb9c92ee6fcc10c4b2e3557509f1cb6246a86ab161ba434875455756419f5d5d12ee1c3028460b7abbb3ecc9755645d45182ea5a90660828cb52c45d4d50d3b2236aacaee18239465d7562557014ee59a3564ba8c6b1e2ae6359762407d28dc31b20a363597063b86365a76b55149cf1)
(br 147
(k 9 13 0x2ea2c4c721a2ea424c48f965c3b41312b4ab3645c9570d90833b4594ef31d5107696e5d4434bc8c528c428b53b41e4e11de65a8a0e18d92ead3ab61593b47a8f93045d4d567d3d0594acb1e5dd391a71612b2c78ad97967d070bbaca67c314ce99f2eead9aaa2817e6c97504396ea2bbe28a1aa3645c90d28aac83558d0953653d63d5119105f90d6458d10d4f415a304bb8a293d3e4831aa1663247aadacf8588d50f5192628254d517e5159d1752a2c59deab9a60cbaca5b5452c216d514ae9aa0ba98965c2baa28c7315c1010628d9731eb29f21b2a8b169c8106acb3a1775642ee1e47d14e264835659d514c5832eac85dc7cb3a16ab09065b545302cfa0e0ac8a316aa28a91b2658644c490e9ca1a6e86441aae8b1a584a28e88b6b821930b95d5d131286a72ad832e32e46a8a5d59d2622ea32e624a31c31752eea299686ab20bd2da508c527a109182508d50d5272d48c8a4ae7841c928605252c4831aa4e59f19731a31ad49936240c6b9e68cd3b22b69595dd570434ceb1e618d518d2ae272618849aaba832cb924a32e63cc31aa9e865ca30c7b3a36a32d0d564434435575d4c1b1231a36421432d45386365a703050d6f48393163dad544f1)
(k 9 16 0x15d02ba5b59f31a78a7219d56431acfa72a2a1221213919f304a28619aaac9a68a869865d9127a5d4f102a26a94229d8b18a0d92722d4d53ec3b4b95642a263813eac98e2b26a9a633a2c4172c0a7a789ea05690e6185a82fcd515a4f4d91be598ba93d0c32ee1c25898e1be2fc745752b2a28ac8b10569ca3b4bf354d30b13165dcba8bb85a962638588bf2e4c913d3660c32ee928619963f8588c90bb8ae5985898e4186449e883312c59770cf97e2b8588d50ef35ebb8c331ca317726231a197675590c9b2e674574b697ec8898a7adf86257505ab023053d6bc873c50904c4c490e6f8bb9c218e1aa514c31912ee709ba32216621d090d5172ba9f68a82a22a28a9750ba992cb90e6f8ed1512ea789770116df91a6f8f12ee19330aac8b12ee5c9755143c46f8768659e237cb90648c1544c08dbaea6342a2bab5e182cbb126f86258128a182a89da37e65cf121d310b30699aa3242b25d4c921cdf0bf13d17e21cd33b410e58843b1233e565773c5090644b134c64833ac098532eac8354d34f471c4cb22df8425912b2bb9c286aae29a1a6324788d49595dca1aba11331c2fc37430cc7565c30acb163846e98d63d511590ad979284c985e4e51c2588bf1f2cf82c59f0e518a1aa3154d564ba8b09790bc906cfa26c780df29ae0ab65b59f5fc52428662caf18f20d590b6b3e0af1caac8578558af34d9333ec7a265d4dd018a2cc8d674c5ab25d4f151436a65def18d0d53023c59d262df834c5a8dd192b683c50920d9f0f1078b7e62c31a788c967d092fc212454a898e3740dfb3a6a98921c6198b34c32cf15641dac48f90c91ba638d50d5514106849893c57555d07)))
(br 125
(k 9 17 0x67cd5565152122ca2dc2bd1515d0f117a1222b4d5544a4a1215a354e1057a8a42470aee7b831c6a8c096a4e5250b2aea5c84e4b28b535431cc69721aa0b51b2cb97292ab218d1baac87ba1aa28e155c5dc2b23dd932eec68bd0ad13930c37cbb97213965c65cbb8ab9970df5449c972ba92a17555cbf0d527228a3545a8a91e21e29c94a7ba1a0569be6482e4df17631cd50c3374272cb8638604d4acaab9775d49506e8b94e431c3c86395721cd505c98e6fab217a0bb3545e94a11a579ee8aa9e0a69572b42eaab8c7354c305c9aa37c5697702e55718e5dc316ab9776257525455cbf53c7085a8e11da1725b8af0ae9612d4df0cf9770d90cb977664b5316ab85355d31cc31632a2708438ba98b2baab8b72e4d55651f06a82b46a98d62d514247097701c65685c9bebaa621ba618544df1e204297a438ed06490e3b4ad1e23126fa6218b354e1434152699752b292862cc704198e16a29411a438bf26416a8695d2dc2fcad38c21a439be6482c50d3842fcb6867cbb95a18d264b334c5dcc595a33238d9f186c6861b2e186b296a10e6382c4ba863b1a2eacbb3e6f9aa16d2d4ae8ac8b117e6a85a867cae90e5885b4b530c2da5f9aa5dd253c50955c0ad31a7b8c735463465c2b4f735539018e24431db5354384ad21c354df6341bed39970589aab2adaab82ae5c83249c98e2acdd0324bb93e55cb28f95d4e32b414a639570c75d4588284a53dcd51d117564c1922e5752a21aa8498e14a2bcb09ee0ad1722c4d50d531d5737d1553c18e16eac8c34e431c788b50a7a722ba618e1355570ac8dd18e2e478a72578ab8c3063a7218e6f85c8cc9893555753d750564c7374788b91c22f40c598e61ab229a2ece13555147d91)
(br 143
(k 8 12 0x469890dd2c415e6e98d16a5586e8e516a5f82e57b2ea1566245fada6085597517e6a8c48c119710770caf57433ebb8c7063b3e2acaf067d9721c5383e98ea78ae818263b9e0bb94222cab665593d433ee18528912fc1ba635750c999f2c465cd399f2ac5fadaa78c68374ab0dd07d354a1664142b698222d5949d390aea620b3574f50519ea2b22eac48b10c12ea5086a8b10cb30435eae9cadfb863781aadf9c35640b9214792c449c8714a4696d49c529622e46fcae8575bf70d593047289399731a10e2e4528d56a57520c1995b5270b6887122938c495d2e417a4f9894c4a12fd570dd0c731a5ec578a320c2e46e8bd2fc15ea79270bdb86ac91a1724c41925198d49dad0e192729e63871cc75ec434ce97b55d890bdb2e15718e52a9e0c58fa639573120c770cab97b564f50579460c7374c69562fd2735551)
(br 132
(k 9 17 0x41c3dc30c5882c4dfb3e63463b3a83ab216f33e69c2c5d15d40ed3059d565270c10bd0a1112608d69328386385e9ee0bd15e468768458912f4c341d6f5740a15dcf70cfb1a0cfb726aada3be65d0d49c0ca9422fc6593218f32e509932c52717762d594e419631c32c1aad7b7e32470cbdb12bf9ee1da354528578dd986bd862dbb635070d2b1e14a354c70d506ab5ad3b1a93aa2142262658c59aa0a332d511af3169c82c4cfaea5c43ae7b86a88d49cbbb162ea98b1a2ee5d4c485d48717549cc10bf3542b23ea72768625272eeb6a9e2ea10ea888d0a33b42ee65c589895d50d0598a3162cf98b19714643aba1b36fcc582d4ba8a124a4f823c872c5d14f427ac28e896d3126fd310478a1166cfab62a25c44682c4c32deae8598589968681826191a0a130cd99629eb5e378434b10d18b167486b7e2ba2ba588574ba8b16756f0b11822353d7442b6ce96d1c714686b12175362544bd2ba1462c4d882c4ef1aa63b1a12733e21c8f4340c72f41221e48f20e58ba210a2d4574b10b5235bf4f5d71752a221c46843aba18e21d0d0304870c12f44c93e2c53d6bc83018c871122624345990a4f8d515d30a4f4634a893d62c3b5310c14344510d2ba29428ced0a51aa728f218618d1da21d77186ba9891aa0bd93edf8d50c32c4649895b5b118d0b510a29423c4297a3249f186316494a89aa4997e0ae8c36bc499ca0f72845f9752b21ac9e98d2845dce30284b693e7697e438ae98d2da30c5b49f23c0a121c5f93e2c4830ed17a2fc429266085c8bb85991a1812b25d4a130c5897a0bd5dc4684396272a0e1ca2c4ae8264bd162162234c163539007921c4891e4f97e1620c4975674c695d21c992ccd534d57)
(k 8 12 0x19d18d0c11aa6359d56430427a599ca27a4c45d59d20c62c674c5b265d410e1869898b3b4a12fc08521ce51ea27a4c86a98669aae1aa13230c419ba3b420cd3b1a08d1aa30cd30dd20c6fcbf55d5102fd396646982fcc11992a21512fcba9825c8312ba98d189544cb0bf0cbaead798243a622ea55c2a5510c48a50cb90e63aa221c648a720c2c4d31771625faae608182585c31a6ad84294663445b3234d590a113230462455cc7ab25caa29ca4e0c15443040fa58ab256d393dd0d05f8589a665d572ba27211a5dc183705395b46494d29453416d14ac69429c8bbb160549daabb5e61a9e0ceae2ab95115d624cc98d32e34d5729e5349915732419353cd518d316b686bd57575393d42a46484e58f1523245fb960d569ccb8c931c62c705976345b4192609bf1392c4bb9061aa64c6198534c332ce8c921a5faae06a9027458d1da6243b4991921e36f4468ed62d4f49d25)))))))))
(br 124
(br 160
(br 147
(br 162
(k 9 17 0x2e61922fc7b9b26685848d1671ee3e862cc297d152b38b38a1065d7d59c717443dcb39591ac899753160ab2d45d8af59d651421592bc8d63cdd0b69752d4688a106f4baaee2142bc5d9bab392a16a3642bcdd44cf502fc6eaa2548e50bb2145a82eca10bf2ce5485e5652d5753b5071a117e5945e45ccb32141925382144694e558bf5847084687b9591f40b32f24aaea0bf62cbcac2669ca18d5844c8a7afa10a264b082ccc7ada342b0b3a468578bb1560a31568998363c5f8a70a726264865cc5aea44cb3594dd0dd1420b544c668a1053af22855921436a1ba2858b63c6482ac5a9722841565cdb729d795d4ed46c16630c518c78f51652fa234992ac31e578bb14629c5f8b31428d9ba1591f4e50c594659c5f9da9c805dcb33dd6d2d4d911a1421792857d0634a13dc5f4951f42dab391a7285c8649462fced4945dc4698518d2ca1cac1ac22c21cd30ac78669ea5b5750694cbb9669d6544c14f1ac6c9733d45f835a1ec1b160dd0b93d5751131f433416e669ea4782ad1317e177615592840d362d1317e1ea5dccd0dd564b37045b4478478ab17e15616a8c8d317e5999a15e2fc215c5085159245770853d4254b31426e838457b06306a882fc558b51ac57816e839a124432eb995e508708cd2cd592340d163c509ee334ac8ac815ec7a0e7baee16e173374af16a2cc8d21e0dd306b29ea3eb3a372372498508d1166518564bab3a42815e5d5731ec31e559466e8de8bdb3a15e1422bc6f1bab68244dd0b333e3d46f5f46743757530a142374375e70b317257adadcb420ed2146eaa217d31e214b0831ee099d1ac37aee0b31ec2cc6f19331e359baf785dd6d1ba2e42e4f519737e59b72b28374c297d5cc06b1c45997e364b991a43d8359cd5)
(br 146
(k 7 11 0x17e0bf2e58d023c3e94307d674d55a4b50565a50da634d508533e28cc68bf3b45aa72058cbf2d56d12a17e34cbd0c6a7a04a9561665fac65685f97a4882b2379731a68d831ad28b6a3651b165a8c958428c2ca379732d416624ca134cd51f42d29e8a33d4d917531a3dc31a489672fc0ab1aa9e8f70bc9225fb1a11b316b69b2b18b68c68f727a3eac20d297a5d4b5050a72664bab3e0b317e244bd1425b4d9564e5)
(br 158
(k 7 12 0xbf58c2c6c58c5963634d9354a88354568579ba18d2da34c5fb1a215b53547a9222a5510f50f523c1bc244bf0b704a98d1bcb334cd53640de15e69ade2fc1c20d6489a62fc8f070aa232230ab79225d4cf8a8854ac2c69560fa0fa2fcd915e31a5b4c2965244d539507)
(br 122
(k 8 12 0x17216a67c6695634d752da3329c85d45a4cd1b255867ccd1b2699aa19a2d23357d0b91560b56d5692f60ab1725a8cd1aa87aeab18b480de56b7a6742de354853b50f0374a31aa668334d52457d0898a32fa334ab05795a2cc6958b34a4895ec8876a1e3746cb7ab397528c669aa2e56d5440b9245510b92d46c813272af60ad254382cb99b3161976c56f2d5750a888b16e2ea5695623c5c99aa1859ced1ba39460c5d4a30ad1ba8986e8d959d8b4e423e518b686f1bab38316b185ba1e569b25d42ce5d43796d28c5d8f25683c8de36b7a569751da558d30254569465d46d375391770ad43c2a25d4ab47ccd35565)
(k 9 15 0x838565512d25d40811c464946668b19a91131ee708ad18b0bab160d3b163898f1bd1f28d3901f4c92145aa0e5586458d02bc5dae64a8ab0b395e358a3166428244244459a2b496a15911f2ce709751a6c78bf2c62cd3935477cbb8bb9512ccba8c18b30c8a3e518c58a316689812283b3a7b82a4518b3316409512ea66b1e3220a95d53103356d77d9d1911914c4ce85a98d2d2c597eb182d23e9523641ec5188b334c946c5442b4839392ac14e2fcb70bf2b43346191eb08668bf0568a733447cbc97ea7860cc699ab085e8911424e55946c0fa3c8cd08799a5680fad298d2eaac8af1ee508568d28c5ac6544910308ad24c4788b334bf3541ba838bf0af14e5a8991522b47d17e15a66ac231a1e4b7254568fa30c5fac22f62f6b084a8bf6357d19a4783e8cd0bdace1672b4cd2eaa19390ad18d375072ac1792acc5b0634e60c0b36341b5b12b4912fc2ccbc9ee2da1225eab20bf2b447c950a70932fc6eaf618b6342b5b1244cd46c59cba8cd07d0b55644a8cd2cc2d44a8ad06446b2b49105992623c4599a5f9aab29ca1592c662cd50a308dab258cb517e9c828cb39223355115917e334e51a131618b2fcd502b2ce8e22e4ab1a61632fcd5634674374ad1912b259cd518d2a41c4cd05591b1aa3e81a6c6b161ba2ad592446690aa888d846ccd17a428b515a0cd354bf3942e62fd830d53325f567028c6e8d32445a9aa46d594e5650a911b14f0548b52ac69a3658d6d023e448a13548d96a3955930c2841791b4ab254544bf0459aa2c68381acab2e68d96a5c82e6558b38558a347cbf3542e65a84786b2ac33e558c91ca2f262c8f8c966ca746ccd5d4ed)))))
(br 131
(k 9 15 0x9e94d2da46c16d694f513d2da618b294d27a709aab18594e117d3d45782bd6f0e12da6a91b58ce50aca1e0ad17a879ea05b9eaa482bcb70b934c32e5ca86b196a0508d3354f50a114e23cc336430c46c5cac654aea355592263d45a88d8b95947b87a8488b95947baee5bc06e96ab294d44cac93d3842d447ce10ac9c27284a9133d49e86985c8699ea4a8f7495970898b90952267a96e2b244c2d4f534c1ee564e51132b27a93d385a5065cbb8b55d4b793d3d5435a40f2b38dd1630b35dcf716716f1136347d0b39ca1662fc1e4a10f717e489aa2a54d1592263dc8d03585a8a92ac4196744cdd34c3b4675590b3afa2fa564c691a374950b51772c6468469c234cf708d163166768166634d51da4296e08d3d420cdd34d1365c07bb1a3e8598b915e468618af5342ee8d8d92dc5e4ac967384d501a689b2e5f48d3d42265b8bf3b5a50d51a22a41da374c31725f85982ccb51ba5786a9727b82fc2ceba96a768c585484695eb39ba08d2d416e0fa46b1e1bab39226aa26b6a8a0dd254191594d502fd0f3556d2445486a85f9da3754513d043cc69226a91b5b42ce6a8e51ba3dd452bc43c3b46e8e55642fcb385c9da3946ea8a0b315a6a8dd0534e5048ad26eaca5149527a7085582bcd11722b42b47697d2550f27a7ab1619d0d5172ac8bf43d6317d15a3b4364514dd1913b56744d51)
(br 123
(k 8 13 0xc69755345b4e506f8cb2bc1722cc4797d2da63455b3e5cc8d37ccd0508dd0fa2ccaf0df334e5514334728728bd2840cd63ccb8be98532e46a8ad78a68e55e4284b98a11af1ad453741a2a28d78d6a29ba394e10d78d6668284559aa5c80b73854533428a594e11452ca214cd37429a4c88d05b956669ca59aee1632ee59ade8d85085a814248aee59d452dc65cb682da635452c6508de16d1f453cb1942559ca16a5ca4a0559aaa68234dd0558d3234d55142363549c8fa35e598669392eaa6aee06a8355b12eab29ba9c814610a6591a34cdd0b68fa3346e8cf8cd8d35ec8d3554559d13)
(br 179
(k 9 14 0x2ea5b4d33d419f65c952da2fd2553c30c2bcba85ecaf2ea559ea2fa15e3d4ab03cada326a69aa70a3e2da2dabd8b696553c32cb6a261ba0e15341916c54d3d4535c362c16ec89ea0a32bd650a35d58b29e2ea5ecc5864dc333657ada6a8b947d510dd2da0af1512dac995665864ccf9a66a92517d17e2da2eebe9aa375190234af33e30c6f19a18333472ac205f4af1dc9504a956668a3069b3e2bca7374df5140d911f2ee594cd3554d16d31609115a2bc5cada0a33d58b3555100a75458b3d4be94d2ac594316a88d32eab681a6b28569755b4f53b4be8a897515e2a234cf52262da5dcbe99f3854d35539034e5956d3947093928c0a16f4e532c62c619be1760c58deb694d2bc5f4a699d7842bc5d4728b915e8c8bc9c20684b697d2bdc31563b9a6cf83c8e51a65445d4b29a12a260ccb8ce619aaa2a1e05aacabb98b06696a1ca3346ca9a7097503854d62ca78b95442e42e4668af3161c22bc66857946e19aab682fc3d470946b6834c70b3e62c4b0a29aa28a3c8a29c25d466cc5aa23342ea3c8cd33e699aa7a8a68709512da6a9613167295e8787a862cb99be2da374d551433431666aa219f1c267579306a2a9a8c86945c9ea0a32da7a8728952bd454953f)
(br 83
(k 9 13 0x16d17229a2dd4569434ea2aa218d452245ab6eb699a1ca2d40d628a5b99ad2816e6999ab6aee0bb9467aa4a38429a668e51592eaa2a3219a1833745aa8a4940a32f2a299a31a46d594640d33751b0a32b233419a5d469b1aa6a32bb95e0bf5146356d0bf2a42fc37545544cb8618618bf3740955d4c33b57529a5d58b1a4bc8a297568431a5dd795b4cd34c11b2fccb9a617eb69434940e5634cd17e28a19a7a84a8bd19a2fce55e4a1a320a916a768f50a2b3e0ed46ca6b6e4781522445a88534ced196bca26a784e4b2b16584a68518b713962c6f81da519862bc89bd6a28534af4fc584c58c35bc34c3188b14d28a5d4ed2e42ace10bd9512545c9ea28666ac629a515131632ea5445c82a4ed5146984c4e517ab7986d382ad630cd5b4578c31131867685b4ba8cd10a5597d1727a85e4e5051b3e4c4df272a2b2e8780fb4fc9cada172a894311b0729753b470a721ea1ba3956d2b2a898627e31a17eba85fa72b683347a8b95d5190f51caa88a8a86a7b4e0cf96a558af0cd17b3d472ad21562e53f05b4dd5345b4bd9da1752f6669733951b5dd1f)
(k 9 16 0x6446687dada4945f85358d0bcab2a2a3231a51465c8c8b90c6ada5d4cd0cd0a13955946c0bf5b44a997284a1a4a0a14e41a67aad289a9e0a696d4fc2f67aa72c886687aa72ac82328d8d53347a812a549ba394af5d51f05f9ca3845a4395612ea5680812b4549462fce517a6582aced28a9c85156d05699a1752bce546428aac9130ad334e1044ca165c1863349f2fcd33550f069b824e45b5250a1464334698bcb2e2ea8c8899791f6b6a3650c1ca3b55907dada14d374bc8b934ccd24a17e14d46c17e2e54516a6a99a8ca7e0578b5464334e13545645fa725a419a65d7533e5651b47c1692ea4e4ab2de2e4ad08996d3d45f99628a1762bc5086697e2e4d30568ab33419a579ca2d5190534b195a669452de28aac9c26aa1e3b83345c97e0cd2fda70772bcb1812aac8cd1dc928bf0cd1592ea3b8bf465770bf0de22c63caf14d17e8985f810666b5e161106668b92fd6306c8b95d40fa244549da28498a8a89b4e050ab26a8f528a07a87a95e2e57505c8b21ea3345c83ea8a42ab241b160d53065d4a292a0b28772ac6a8b928a4299ab185d4be88515a7a8ed44d970ed0e51da5d495584be9632ea514b78b92626685a4b19753d476a260bea2628c669ea3b47284e472975204568d9355970214728a33d45caea1632ea5148316f1dccd0558cd2eab18ed0d5535136bc2623eccd1725faee8783d597008b2fd3f3345c8f569c3942ea5a55917508333451aa27ab2ec587a8e50f517243d7513146c2f65a4f51ca578534bab822ea535a50ac97528c31a668b92fd6d4fd7747cb7))))))
(br 172
(br 140
(br 166
(k 8 12 0x16e30c899aa3141b55442ae2dc955d4d513f2ae719ea608374628b38b7354af0b39421aa2acdd30d2105b8f737c2d25b9c21c2b08c69792ae234a10ab14655cc53851b0619420b48f2509c26a80c1254694cf9c328caf4fcab9c68a85ccb7062ad25d4c69ee1820df6d4cfa2a0c14557b5842ea30c951662f631aa8ace044aea62cb311f31a1a6598bf27d571692dcd5062855cb712ac69c20baa3e4a89f94e6fa36668c58244e12f6579510334b71c2c58634bc99abb87a91232c53b6e2f2bb870ace57a7e36e1aa2fc65aee1c23546face15e0a13847a90219a355732dd0f062d9d54434cc29a331619a19a48b4ac68588c30e15cd7955c334116629c21465d45786f8d20a3244588af344dd3dd45)
(k 9 15 0x1575b41eab685bd57375753021aa15747dcd08f957694baada8a8354718910489a65c97a5d42dca7862d752c28a99a0354b55a449c6aaa25d56537543060860b8ac682bc668e1634354c5aa2e1829c6f99a0a71f45089149c38cb08d52bda50b5069972354cd0478d50c1644d30b517209f15e669aae1ada7a86a82e5612ea10f5d5ad3341722c595057ac2305c51aa06087138caf1aa069982718b93d4bd0c49be3545a8b9162304df1aa578c59611aa708f523430429cdf0ba9be5c8ab829db553ccf91e1792ac698fb46c6a99ac6835448860816a5095e2e4d51f45846a99ad286a9571ee11e55c625671eec588d9611aaa785b8634d5312b395ee1ada8aa7e33a0b71122e4b5162315610a106b2e42bc9f92721e5dcb5057b367295135427e59d610578579caf09212a22ae62d1b3540af49c909513162dcd50b395e49d6170c0939c23c9aa13f1e4f505bcaf24e9f8e12365a89105a5a168c18d2046351b66cb98de17e236cd9735dc3542d4e115eb09cace91a1752c233ab996e33a1772ad8f31624e55cb32f208d0c78f2b098a0bbb3aab8b0a4e599c28d8bc84689563429cab8b49572c45e4c59576357508d12216630c578a72c4d1b3a27e0c3634c19a159c50c599eeb09be2ae49cce86852758430cbc8fb0cd97355cb317e2e57705f87092a388b50cface3ecb90d28d61f68d834da130c89634d53345dc7b8558c519b684baa4e17355c15e7b957314a199619a2ceb0816aab96650d750418b12d427c5188d2e620c538234f72ce5599a1733dcaf186ce9be1020bb23424e30aabb9a4a8f21021264fd9d1060f2688892d4d537545))
(br 135
(br 162
(k 9 14 0xa316a1ba658d10ed2dc3346483e9ea394ab1752e40dd41c6ab822f262cb386eb827088396750c4e46aa4ecf83165e4b724e5a88d07db1650c7d85b9c2e692a2fccd1792aea68684689622fc24e5d4d12d4dd2041aa12629cdd19a83859c7a87129a6e9c25443743543b466a0eb397949cc30d32a209c88534cb51aa7a8428358af35459c70883b6a6a5670b5674f518b33a544d56348d0284d53854d0c688541c6a832e5bac60c32544f8418c59671aca734cdf0b515e122214a7384cd062c8d16a6a9390244d33549caee0a734c3345a96eb082446b06b2842a24e4a3344853b436a5799242891061a0e69859ca349c63ccf997316a18316a19462ce658ca0cb0d12d45390a19a484ccac214363d4d20428c2a25181f491284c306192228cbb01bc61ace6749508531659cce94219d31619d2ca3eace358b39864895e1862ce578e10af49ca196a6a9bad28428e519f35438428649c6194e5883e8d55dccd0db9775fd4d0e113965c384a899d0af1623e85fc709a65085d4b150d07139316bb86a8d298f192ce94349cdd5a421458850867cdbb321eacbaee15eb09aa08334c14e4296150c70820c53b163ecb70bc9a650c106698b737c12a5b9c2e68698d517ece99a19a324384668c93d42d2709ca1222a26945448d254186e7869aee509aaa68699431721ca34d770b705d9a65d4a104896a544a7214ed05d9420cd1163897533a534b115e15159c5094332c14e5a8b11866f859d431c22ce19733e69dcd50ccea4e518518244a31426182cedb97549c2449f2ec1f45dcb39c20dbb3a2356754465cb3868b3a9395e0ba8af63d272d4d537573)
(k 8 13 0xb91975d4f51a515e15130c6686195e50cd55342ea6e98d01f591634b69750cd2ea7a9565345ca6205a98611a3b40ed65cb703e88d2dc4294ec59ea534ab05a8bf49cba8234608c69a52ea50ada7a862d690e68f2694ed0bd18b2ec6f8709431512ea9394603e8d169567316578518af057a4ec78df2d4dd594186ab83851f5dc57830ca116d1c25185ccc79ba57acea69aa9c809c93f2c6708af2d45894eb0816a284e10f515e3167091a9c8235671c244cb518230ca71392ea50ada28658416ea48b08c12eaa194e6684686691318653895534ab0baa865c80fa2bd39057b223222bd39286b68bd0e115ea69420e11729f8508578c347cb3a9a50ccb35515))
(br 125
(k 8 13 0xcfa8a19f51415e674c599f5142bcc5a9ad299a18b514584514c8b4214e5458b33433e9c951151165694b9a8a57a2a0694cd0a715e698a68b5057b4a5e4cd385455dc1b215ed299b5dc3340b5081172a29a66f95eb3a2a9f86a89c9493b45d4b499a384b71862bc316a881aa3b58b4e5a559c364909695dd4d02ad6732e12a2ac952d2524b70ab29c4799a2da5c9be8aa3e0d5454608c686aa2a0bd9be354cf8d9455676454f11b30a28a16d2d45e8508bb16a304ed46c023c91494d328423cb5354c31451452da2f51524a5c81754556f15162cb1b4a2dcb9a8a6f853c6191e608d5053aa2262534ba817930a4294ed2a8a76a366685345a9aa0b50b716666a8a8d93d38557)
(k 9 14 0x3d4ba92515145449c2ae59ccd37c2eeab892a4e76a8a06488d27257a8a2d40cd515150a29753545ba267b834a898af1c21773543c8e1534234d299aa2a0e1455e4a8816a4e4c33545c82f22e48517c4f4ce8b165d454955705a93d16d3026c9574e4ba8bc9432ea1166290a5dced1a54f5450e18d94e43653d1772a22ca65cce9cd334284bc975083116629da4f54563c1c265c116cb97933476a8a4c45153d67d2734c284629a517534acb8ba8deace1aa5d5430ab1422ec2ac8318634457b3ac782acd906891a17f54469a0e0b3b1e518ef8ce91a6aa4ea2a260939750ce51816ae1aca34aa69753553947cdd03347ba2a49543049c8d675450ab0ab3d40ab62ccd37c71a9a07b9aa39461a9a24e53525172334394a68cd5143dc0c341cd549c1a3355274953d2fc2e6614674ca8d56940a11566ab820a118ab9b3ac7a8a17f62c938e30d51a29e82f6bf8d12345442bcc541c2bc9c98f11a2ccaf0b328c5a9aa93a8a8991f14302bcd50f7544a1b16a6a426e8c58a6a3620e5346f4bdb3a37461afe0c33756f0dd16a7ba260b5354d296f19d63d072726e87b8ce94311e7099a93a8a0fa33eda86e86a8bd6756f0c29aa375450a10ab1866dd8b28a6c8fa30d8f0d91823e8c36ed6f41c2de6aa4e89a7a17f1a533ac6a9a5952106f91b29c2dc2342e4cd37c31a4f422ca162c629aa7ba2a0f751446ca18b92de5e94d0d528a1aa5158f03e8a111ecbade2e47b868cd549c1ca6a85c99733ec585b8c35bd574f52534d69))))
(br 140
(k 9 16 0xc12ea2a23051f0ba99a244908699750df5e54553c1a6a7a260a3514658e117d2c228a635c103344a9566f8b4866a2a5d48d9a6bca9e2c21ba37d4543db70a28a89695fd130d39ea3843346595e9f85a4e11750cd544b49ea8f96e0d3182b49750cd1826a89086685e4cd3545f9a65d545069a2a242ba834cab09095e19a698da9826a91b5a42f2634cd17e5d54553c0af1466ea363040634af30d213757547c514c881bd450a3644e119105d5911a6719822f25d5453d42d2634a28a31ba558c69452ea8d820c4f8a32b45f9aa66a7ebb853c454f55d42c2bb8c6a9e9f862cf55442f2708454af37c1aa3747095e2f29fae6a283d4669aa0a792a5599a156708f56353f03d46a98b37c71aea2c238d3f45432667ce129e18d454668d537cba87099d3725cd3f0e1054b1a152b295eb0a8a0dd30c31a304d51c67a828cdd0a315e6a8594d997b2bc374c33166fa8a44d511ac334618a298b226a88374608ad18a61aea1860f2234d515a29e0dd2ac6aa8a6f8e32bd210bc98d3228a85e56d2261ba3354f0d5179454f55d43d5510579ea12a15e2c45b8a7454e10c6ac23554f4fc1561c2578a1354544d385cd793853f06e9322f26aa9e05395e6e8d51ea0a767c5b857975316b98c3334df514d359c28a6a89084a853aa2a29ba2a21756445d56d022c4997e34d7553c5454546c2b44a8d316d16e6a862d7533e1ba61a8a6f99a2ea54419ac69a618d59c2647345b9c9255750a8975316a89752246093e28c392544b48f2568b7334d519f38c34cba830ccd0b30c328c5bacea8a8a7a80b3354d30c8b1a8d99a33e5e4c59910c5b228da2a70aae0478915b4514b33342ac5cc5dcb38de2ad4511b054aea558264598f215131a5a4a32354544c0b115e2ad4537c2b45f8bb98d1a4b6a36669ba2d20a316eb498a1612ee314ab02d25592a5bb1a0b722c6fa8a668ab81acaf1626885b8af046b5222ca331515384f7)
(br 135
(k 9 17 0x1752da58ccd01b53931418abb967454e10cd2267681beba99a2ce8a9ea1af2cebb9ca163334898af0bb99a16d29d1305196729ce145414eb182f64fd652f2bb8c198d58ccd0cd167395130b398a2266dcb394e70956b082ae2dca33842ee2bcb733432c568c544c0dd544578d359cab834cab1762bc5449505b8c88c511ab3ada519ea051ada18d5f57759ce10628a134c6080dd1e4be98a578314ab142698c159c2bcb744d390bf0af1428395719a0d33145ba26909aa30619a3741867299637ca90cb3142bc628c3226a8830c254af60c669c2054b7a768b98a11ca0fb60ce12bcb70419a618a5cced09517e131334c52eab18dc97d19a5d434c3945b5511c25186e8b69ca6598634a8994ed382fcd32ea16265818ae096d5d45f867d5b5845d5692f26a8ba94607d3345b5752425baee1c21a744c908cd1c231a5e5b32a2348b19210ed44cb70674a944c908d299a67cbcada302262c69790b199a485a52ea33e484ba95b2f2e08cf9755b5770cd0e1226334baad2605652b633e5d57934c19a28433acf9ba314d337a1716356369467cde9632ea5e56d1750dd4855119f50d8f41c1ba9883756d30c5b4a89791b32da5e4cd068cc6aa2b99792da61aeaab8394699223841522fd512ea0bb17e29cd367c5f0cd09934c628e15dc5b45e4b69ca0c51ba5186e952a882649c8a72acd344c314b685b5790cdafa152d28314a94e58d34c12629c509a65e4b6aea34a3755130c3662f2b69513946945e57d1392a2694be9567082a2d2aca2a25b4cb1b314634cb6a726e89c8b89791654e4e12a234a272584bc9a6083375511f4b68b28cb1c25445446eada0813141bc954e4c3354af59d45)
(br 125
(k 7 11 0x17b2425d433435262ccd1b290a8a384644b48668af4542365d457b22908578bd9934856753c0c5255450b697529c056aee29d433651533470a7e18d37cab1aa5a4cd1c269c3145b8e15dc2a2484cd0d52fa70ace8f86451b28a0dd2b45888f2b46c8d50d53055118a0609da374a71912ea272c693d284589a661837d451aa17d192598c897531653864446aa26c8598a715a6ea36668b393d38557)
(k 9 14 0x59c0ab13e668e55150706a9674e4bd85fcb399f235453dc0cd6354f20e15b2f65b58118b5455746c0c546ccd0915440b1922d29752ac728709512ea6aa728f837d671ee55c28a8395723ea88545572ce5dd6d0cd50d2115b2ea26267d8d058a8a5ecbaa2a33e2fc33e634cd0cf93289afe1452ea66867cbd93289ace7b8634d506aa42a885456333ea280a1704ad9ba90aee2ea33e5ed4559d07167181167634589860a8a8a3225dcd530d2119f2da33470a36ab89c83dcb3b1a928272335b76344e4a2aee2f2aba362f21b7634a197b2f2538bd97531ab38f74554f34c55c44d45022aa294e669be1672eaa28515151770a2b16a8a36669b20ab97e2fab38f7514514272a295e14529c3847a8578cd1c2a2ace9f8f745418d2acc50728418a73d54541d13028a5399a3857717e0a75d40a767ccd2ea988e155c15e28467c8d5140b12dacfa8abb85f8cd1c2aba0e8d9a60b38bf62c2da518698e1244d54e40fa31428c57ace46a8a17f54415e6996d67d07161272314b68384699512e2668709752a26353155c2ec538b895163c302cfaee8385dd451651c266a7e8d8544f50b3b4a634ab9c22a22ee544ba8a88c51c2aba3698a3e6eae60b7514a88cd053cab28a669be38c11f394c305eca3244a790744cbf062a9e5ec2cabaa0e0c55145dc31abba72709ee0a289134431a62a9e18d315773dc2a2a28e118a2a50744cab8bb8f72ae32a3354f4842fabb8618e146d1f3745dc4849288a9255f45e5610ab08992119cd51390e31ca29c62b825ed1b5dd4f046b1616128a3157f2ee6681566a8dd5fc0c69aa629562a54f44cf707a8cd3547191b1c2ab844cab1133541ea37461a26a2830dc14f4bc95162c1eec69792a2b091b17b1131137047baf25454563cbb87091b55d0734d69))))))
(br 118
(br 166
(br 135
(k 9 16 0x2ee614bf5056716548421ca096314167c1672eab2aa25c4996a421a59d5106a89f67cb9a865dd590b706ccc5705754e4634c08f119f1795dd3f15958c3542ca315772ae608b28d558d210509a62a4b69431792da4198abc9595dcb18224bf355a70c50c54fc2f2315571595dcd327c5e464acaa2829c09f9523954529d6d67c14e2dca4b4eb181529f97b2eab68d316ebba82668c09772b258c324cd0872c6a8867c5255d334a8a8233e18a5d5770608ad34ce30c516e2ce3155d355390c5034cad18a335790698f29c9020b73246286488916e314cd5c45f43525f4c6ace698ac96750d5d0bb9a632428559615453d41525e4acaa22c65dcac9ca18e15a5f4e34e40a167c6499a179272cf89c90e17933e649391ec1e45e4875943249caeeb382dc5599f18e5dd9b1730a718ecd97727d59514514718c7183292b182b4aeace6457715d21a4e463859c83af24e54567d413840f12fc558c71611e290ac62c60f117e31d675456d18d1854846342b4d318d2daa8acea28585632ae5441e4c71634342fc6288398d285456a4282b682eac78435b917531d675b5512ee55c2fc508d31835b43143345497e382614a11a4384628a90b6952314a305d4d3284629aa30a394ad1e5455e42ce15631a509aa29c284c134c28a839a706094e6dc83afe179514c897b1e2ab85ec86b6e3c56754428a509c2ac8909750b6a425d4c71e2a482fd6707898aba8db851b1e55c1e21e2d29755b5675441562ce4854517531cad0ab93e0f2569aa6983c8ab0792ce3c4be90d29cc14e4c3069aee2ee508b718a056aa2b08a88d32f65dc15a64aca718d559c16e6695d2a2a082eac8aca5045d5b70a8afe574b709095d34c728c12f2bb85e5751a957466c6a4c89525645d462af2a8ace868db82a45598a564bca0e2826dc594a08b98ad2a4db96e1a53150763c0dc8c95e4b898aba84c8ab0c92b4d317318d2b42a4c35456751513)
(br 160
(k 8 14 0x634b185d4a30a2992594c69793351b0c5aa24e4544618698a119243a8a04785694e548c934cae8514ba9520a290a549a637464aa289ace2ea2eabd98d18e59c669a65d40ad34ca744c16737c639a6d4859c2a4df29d1334cba9920f215234d135e5450d30b695252a720cfa8a6349c85d4cd6857b31a4e5b734c5ed770cd2ea34cc746d4f15103254521ca784396329e9299a3d47085d4156c19756dc5fb16306b196e03bd7967c8d99a5d57703c8a8af2a2836e67d455e4e11511920d367cbbaf292ace9f8b68e10a92f2645512ba2c605595248aa20912843c8ba85d4b1ada89952a2b1e2ba17e5d5455dd07061ada53cbc8334ef286ae831a77867ca35b4cd1ea1ca70a7e054986b68779ea2ce31ce14e51f)
(k 9 15 0x908bba722a44e4908a95d417b28c909395dc47cab93966c1528f854a9e55a360bf186abaa219a0a9132c6a4231a7c4b085486ea7261844c992726aace0909795dccd1ea07714e548a29492ce0c5a8ad0a7290848469494c355c2ea3351b28a2924e4451572725d46383351b5dc9f092863a1a54831adbaea59d39292618bc9392926aa9e69814e2dc568a95145150d59cbf8334d50cd51413ec58b32f26a8bcaee668bc9593851b0a11823850d55c1572ee8d99a27a59ce14fc1ea38446c6399aab91f27e27e2bacf81823353146c86aae1751592cea8aae5fc5453f5159b11b21a574564564b3af2a2aee262544ba8bba8ab29922ce21aab95920e0a543418662a3e9c88995919221a9c8a88899922ce55cbbab24e545214514ac93924455cb3907139384899526eae62f25640c94959b3341ca3342a4c354443490846d5104fab2524c53342a2b988d8c12f6322654c68cd5459b4c45b0a893e2f2565771aa19b544544874c428c549860c9494cd2fc4842846149f1324297a3246090e05f27cbbab25e51b0429929285f8449666a99a0a1354538a905399156454a361529298669aae0b1952335250a89792a5450ac98a5453141c0bf27c928d52365283c8bf0ba90e2fcd330c66850c698d548492b22a79e211b334a286498d48418e9c8bd833575191564c746c30cbb84e460986594c7167177186594c76452153c1592ed451c20c904394eaca8a494cd4fc1aa528c30314c14846a99a00cd1e57530da73bc14aa798a63a3e0cd2dc2362dccd54446ce10b68e14f44c4224de99a385a106499a31d5162c33428aacb1a1e2515795dc5b414e3055162c3249cb4a5e4316a8862d510b7334609925e59159424c778b70508c89752dc779712baac949334d50694645b90911911c2314cd0a134c60b36aca3618e1512f6cda362b417d34cc895a3053948414e224c882c97728559494c355cfb)))
(br 147
(br 85
(br 174
(k 8 16 0x5082844a8f2192429ea30c46c9c85188d8e258c6b5649e91314323e4a9aa48850cb39aa5c8674a111e0d397b124a104aa3e5c9aa6680489ea689462e53919a08f3d42e4cd27a59c335133558b08499f1424e48fb221893542545ca725dc9face50c19a594648b928a8d93908d1651652246588f2441ea669720cd5647a93917258c95355a102d4a31729c8b285cb124e42e5093558b1b4564648142849462e45a996122122388b92c63d53920c1651c45c879244254850a127a1aa214bf4241ea4896715125410aac88488560c1ea2b4912a2b38f263860c3591346cb50850f22541e44a92272a0e0a11aacf84e46490928c1465689c92a638649392d433e3c8cfa121924e4b517cf508fa12284b396330c43c5dc5651f2d48497202845ca3eac90935447d1b33575)
(br 168
(k 9 14 0x694ba8a1b361751524a8cd1391b4ba8be20ca309c97517c5390760c1071e49c8a969c6b1f42044299315241d670b29251caac86b4851ba5f49504a8a91ca83884b269e8cd05e45648569cc58d60fa62c35b0637a1c283ace63811e42b3a5e4215251ea3743d4c5863c8f2ca3bd9d424a370c424152ce8ccace50d650850519676f4f51aa2a472ada0e533a848a94f43945c8cd0325c12e22a4c5a12518848a92ce63aead882e454939294344d50d11724249c89cb162a4a1aca1911525183c4a514f2f25c97e0b72f26ecb9335250b932e6748f0b22845649c8e2528951bd39673c9fb762124e45659d12a50d8f0cd17229462ce51ad255795d58d0c798d10a2a49f1c22ce12a72b220851caacaca2ca5f43d44a8a55d43446a8b91b406b2545fa4a5486a9e215a254648a917e42b7a8785d4cd226226549590bf15232489b162ea394568a91752b2c68c70c99bd332c19752b242af21791e410a659651c2b98c799b18e374c359d45)
(k 9 16 0x5c8e527217b6ec2f2de97773c494878cd72d750b997e3162fd83064b160a96dce7af2ba85c8c91a62a45e4988a965c6645497963d130b50d110a708bb9962ca18e3c97510a448de8e124a5486585d8a927e5d5772e4648394a51722ee22ca31990bcb6e73d751e53959d450bcaea0ceb06c6a4a17214e2f2ba85c8a75b51b05cb1a9299a24a2e416a2627299684a7a3160d5316849756c40d5334b90cd1c12d509152c6a260225093545e525634bd97e0cd1e2395250668be6aa1eb1833419a428c88bf3066aa12b281528491b28c7296711b1aa66ada1725e54506499a0c731a668334a10428c71f5eb28d790669db63434228c668a965d7d332dd9c75ec254951023447a9463c45e45c8952d4236bc99a27236a8d952cfa3e0f52845f4568a91426151f0a162c2146a97e0a123e8d8f5335095d419a2a42a58d5d46347a8a14242a46e8648a92154544c21434266832454ace42a8a042ace4a8a331c1522369c946334284bf6352553c46c47c50a123c414a14e66a3e5e423666942ba83326a975684bc860cd09aab3a8a33a2ce9c8ceaea4941e42e4f117b18e2d417e5b8a147ccea12c28b21a52c6b285c86a8b90a71728d99a2e69caea17333aba8d542459cbca8a0668f2ba88f99d1425d5091e224a5d4342b38e22eabca8ac282d44488514a28664aea06e96a2945caea6349caca0c92149ca8a495ad1b409223e50c1e5855d45d45d4d524acc99a0a5172ba9e21b547c6656524a9c92a03c9aab397906a9a5594a2836a519432557516717527e46ca31752c6638da1aa59492945245390245a535418e4aaea4f4a29e2688789672620a11b910a3caea624145244a1495790214538d5196528f21aa294d10b39aa494910bab3219a1ad1b0baaee635452845b17527a4956339559)))
(br 135
(k 9 14 0xbc95a3345485e45495a28cc70a92e42d4f10b9146d08394bf0b18912d4b91520acac6488ac9675440f264aea638528e516a13e2945aaea7882fc45b1615a44cb285cab2bc85d8b91ca508a916a152569755dc544ba90a0f624cc759d4541c1bd5445face3345181e2429925645c8860e55e46488915215159c6698e0b38956f45f9522944f8893c5c9163066ac6cc9450aca8a31c5caa248a4a17528c5f9790bb9462d42145e5772b5670a89752b45a8b72e428c5c8b53c4062cad3d55d05e4ad59d4505e56519110eae95a2dd751e41b4316ae9651670ad65d751e4428a954425459cad34cc74e4175574684519752fc5b8568b72455d1e22ca59cc2a8acc9121222ea22cb5163334b91750489752f6b38ccb06b285f8790bf1751e4d1172a885d543023e3c95a254870a32445cb160d117e5185957731656aceaea7219a28c5a96717516a8f88f9720a522c5d81a159d99244a3344544b68b3a8a19d6855d0aeada34e65d855d4a1564d5)
(br 105
(k 8 15 0x5d45f98b0b559c8f0448b51224f859d8b2ea569aa01b4872a4668ad1aa17e78b1a14e2b421ca931c14e5e4cc9523242a4bc97e3165e44499a0a15e5590a90a9214448c918e2b56751418e3c49527a047ade50828a619426aab2112145564a114e2a45b99a48a4a1455649e854823ca90238e223ca118d10a2d4a733429c5497918e23c9502a5a12f2cf8c68b56449e85e8a28c72a57521de317515a1795d54512a346374a9192a28c716a08f5145a99a2554f0a299a2d4ba89557416a538a28b52844aab2e48ae96509295224abc99a17a2d44945a94e24a394a295d0da30a39492945684a15649146c29e5083e8ba8baa9e2ba53c5f2849f16e36267c33456b1a0c91525e442b2e67d4529c31a515a331e2eacf91e044a8a5082baac942091424ad23c14223cbf15a2d49f35513)
(br 95
(k 8 12 0xb91964e4152334b90b91426a8928a93c58d050972294668a95142ee64593316b7b1a2d42848f1aa728cd06aa12518b55740e5152ba92567c4249c847a4ac6a9e2ba326a78bb8ef88f66cc998316562d67515e30ae94f15d2ea8f99f64d4f78ccea1224a5745aade47815a2855d67c44895142ae9596345648496a6a86a952294518529aa2c6212388a92d56d0bc8c597958c32d4f6357524a788ac95d0a90a921c6685494a2198d0a93326e85a8a95dd457243545f4788a95d42eaac99a0d52f232c54aea5c8728b51654e42ec5a85a9965c8659e25bc23c6845759d2ca05b0e21b4cd47c5756724c519aa84af60478f2a28d50ac97904191e284b95d42e423ca7afa62d092d429e4799a2a513)
(br 65
(k 9 16 0x12511e24a538ad0f163418eb38508a5335450cd1e205c94266b1a14e254c702b4a11e466a8a2ca514192a8a4a518b578c5d467c39466b1a0b1a124e57d2d48f0cd2122ea424b531c179394669423245aa8a1752f45289c9071965a9e2e484f4a1146478569723c4a29961092a2638f10ccacea2a0e2ca5153918d172544565451e231d2524415d65d6707896528c142478b91e29e996bd9130a319a514294f10cd12523c5c94528428a3c8cd02c95d31a508b50b547ce50a319a9f831d251ca5146eaa20569ca31c634b55b41caa8a7a1caaea12e487889e9671e216a3c4a31912ce9ca12bd866878a7e3942e42ce5c90e28c78810e4794a28d394242bab38a88e528aaca0e2b22e4a28f118e92922e18bd816a31cb91922ea3945389faeebc93959d450cb16e2b45185698e10a167324c731a92856a8a19323c5c8c728a4891354424a5d4bd16a2e419a424c916a638bc99f30aa285d49f19628c9c9e2ac81e48f28a31c5a8a319a44d5d66c29c569b11675146698d0c705aace28c66a8a3c49101e451af2334ac9423245a88497528a24a424a299215d5d4b531c29c528b514632c929e2e485e54544d73)
(k 9 15 0x5d465d130a10dd22c6b4c799f5d47293f59c32432444cc293f6249c96a27e3945d5c908d93f2d472b1234259d9908f0cd2ea8d8b9424a157413f62cbc96721c39463a7a0c9142928b697932229cb3b26668c896f2ce64c9f8de8c71ba18b574be975425c928c28491226a8824abc93123e5c8dd05a8e51e46691329c17a8d8d50c2a36574b50b517a7294231a3542f45ab921721b746cb516e4891628a2de5a85a9e26586685b85d51b1aa6694219d2f25b450a3623e5e489aea5a84e4b905ed7546c8394e7892614231c494c909ca365a97506145a94e8d9e251ab228a1511523d98e13146c15a6aa125188d85e57556495071514564d506d2a2929860ad4fc3c830d5d2f25645ea36424a303f90921c3c846c9108491e6697a29ce50494bab7aa8952508438b2a2659c2362b54524c5142a414ebca8a4251b28c28a2145e47b1a128d1b3343348388509519a3d88d9512125198e6482a45d49face4e5450c6ada5149c82f266af644d7556446c9c93f574b511c192ae9932a22bad882ca4695d60cc8b1a0a51522b443ace24a66a8a2fa60c31d750ba98e284665775e4514baab238a1e2928424d524a31c72b865d43d4236648dd1aaba8e56c4167324a915a1672a4dd1792da15a32c5d87910c21cdd285455442b44a8a29921ea19aa29425d45d4b5575c912515a0a330c729aa42457428cbd15d28a2a2929768d8c58cb16741cb51e20359aa5d83580be568d64c51b23e518ac84e55d62c8396a1511ca6a8a8a3620e2e42b4692da2dd45284788b64882d47b1962dc2845a8a915d2a25d4cf9468d82845aaba6a8ba8d520e17946c5694e1525b8548d530c65866479064b168d8ac8c90c95e4324bc98559d7528d4544d73))))))
(br 131
(k 9 14 0xab142848f10b51e250d0f15222631c67cba9752d4728f118ed79061de31ac497e0b534a9e9751061752a41e2b6b1a1de6243ce84ada5a97ec78a18ba9e23950f58c12263850cf5186384950b544c3545f8e516a09531cb717550d1f0cbb3258c8783f8c707a8b92dd0f5d418e3958d0911ca87ab207f424ba8e10c73bd9f5dc2b28782d4569c2cc9751ca0b92d5130e118e05cb362fd6d67d0959d5d0ba9865742ea5658b2c64a9130e50d518b4f492b865944242acb68bf30cb1b1a0b95642da788a930c5b56331687b1e0848c370c910c331c0b96245687a90a31d8b1652ea31cc322687acea88bc8a102b4a96342d48544c544545096dc54b5e2a26f90f0ad2c2b18a8b6e848b3262b69612f2cf8b2884979545752fc394878d12ec6f8e5544394ef1c2ac85e4b09752a42d411e2ccad2c25e4ba952b6a26c781665e477b3e5f824a5d8c73bc5bab2bb8664b2b6e31c37a2d4870dd2128982e6dba125dc6396ecb81e5991ca0792845a8ad0ad16a29430a5091e43a127082fc851ba3725e575054b3e2f2725773942b433e1e420454a265d4b566c392cf97e84ada32e2ea5e4ad3325cc21e568b2ae6c5854a2632e62cc7986a8acea28849451523160b50fa16a224a1425af16c16a0b191ed79de5450920c316a2a1e28a055b16b29aa2122e4779515d414539478b3614e2850f21d59072ab22ee62ccf9562a24181ca5b8a90a91c2cb8c895d2ca3855162c16a7aa868792a1522ea2c63d498b5e2d85c9063164c4cf95616e2cc2625a854b3e4387b11623c2d4b358cc582848b1764387059f66c5b070b3e16e0b76d5911c10e56457d58c830a8b162eacf95684a7a172564694a8a8a4c45145a989062cc89855d4a29424c4ef145545092fd6f)
(br 135
(br 179
(k 8 15 0xae925564ba8be8d31c2a28528518b94946a82e4ab17e0a9584a319c254070b9e35aa25188331d8b0a89be2a22a25c8d351434ccd0538c7574a884a8a318e64d393843d4709990ad1a13d4d30e13321aa69a8a1521452fa70b329c8a28cba86bab3e2f80d52e56d5146982ac498558bb354d31467a8b68284559a66a99a3857715d0fe27e1591726a943574cd05a9a633ea1863aa27a80c762d5d37c2e463a7270837ca705a9aa37ca11521a631631cdf3842b4cf98f1a6cf8c915a5d4c590a31c4fcba8509a66d5775b415a428c75454521c384b69750f554428a28a438699513d58b1515d417562d6532e5e5770baa8ad095a16d1a6a297505b4ac8b915263b7aa8a4a0e5574bd945044959574285450ad4e4d32a26a83c8a115a0ad1422e55d2ea2c2a295121c0ad12a21d8b544ba98e6f9860a2844959574ab34c21c5185a8b905958b34269a8a28aba8428a9544a737d13)
(k 9 16 0xa896f16d1a6cf86e5452b21836f5512cac582a4e518b5d4bd9510c6ab25143846995162d6f37c62c5653f16d2c25ed9f4e417ec798d0bf19a18d564ba85d95a2c2c490ec59132dc4fc3d45c85fa8ac58d78bf58c89821d8b0bf58c8995a17e3168f8b9574254668b089fb7650c3d42dca199ac586e05c96e9f8ba96d316c79be16e34d250cd50d6306e5452eab68514869be69892a86cf90e2da5145b4a894634c19ab68d3122929860bc96d514df44ca769c1bd6d5750418ab5d5a70bab3e1a61065b869b6ec58a19931a608350c5bb5e12a3341a692b26538d7b4eb1ade6384e55914933a4e55d0df5d4a18ac8cd03cab228c6686690a2fb1624a61831a5d49505590a669be19a92ac60a94345088690a2ba5445944c1c2ae815d2ad393849507a8728bd1aaac90a47ca315915629c5c99a0568f524a559751724a8664a492a2e4cd58c2845c82b5514341222c8ae90a6aa265b820d8b05749c9c2538b91866f8d517505f07d2a2224419c25d47ab161c2544c328c0d35d45d469b3e7a82d57558c5d46989c8709751a6ae95162c4946aac61c234cc35649505baba1f408350d251aa2dd63067d591af342b1a865b575334c765c574a28ae8515752b466c708385992ea2dc7d28d391590ce58c2b29fada2ea44c728cd1451ca3358f2dc0cd3124485a8ae97572d592723b83d5591790a1564cd17509f16e2ad5d44d970284871266185089f2f212627c574ba96d31650ab26697e699aa2ea2ea514728cd2dc19acf8b1939644a949577))
(br 143
(k 9 13 0xcd0b299a3c5595dc31cbba9e2ee34e5dcb706394618e5ecfb06698e55a9eba8cf9590e517365c46c109694d567d770b51ca425675b469c0c7335755640cd31d753d54303559f65c62c2ac5d4c369c19aba90967cc70d55dcef0b6b2610917518ed3906e1856463906ed87a9092ea5a8ab12a2ca5c99a31aac851855884946c68b520c558a308f3344398ed3828dc310931c0a370d0964c830875ccdf59d8b05f9ca28d772dd5d03c446ccd2ea28c5fada1f67785a82d59b156c596ed38ba819f3ec930b5354cd3bc2ea5a8acb1a5baee070d8b2eeae870d8b28c5dcc59752d4b70a799f156e198b1f619f16e6a94617529ee18bf2d56d1c2b3a7e2b22f616717ebd8b3952a7afa3d43061c2b3b165dc19762cbbb3218b286d397732ec697b5656501ca41a123d5911771772dcbf0c697b4343165a8f117e5eab20cd96a2fd091c262c78aceb680956946a9652e5590ef18b17e5ba120b72acf55742121932ee2dcb51672acf557422c2d4c59772dd5917d0638fb17ec98bdafa0b92ad672a54f5d539)
(br 159
(k 9 14 0x5b415929cb516e6f82ce9cada5445b81e5792b22a5452943123545bab22723545b97e2b21aab694f28a1522dd7759cb904396e2ce3682b253821ca759cdf62ce105a906079564668868b0a8a2d4bf0a303555d28c5a97e0bf19ac6b36d3b1615616a1615145ab6e5fac60b6996d48a119a0e132c6a8b75657718b2ee3122dc870a890e2cabb88e1452caa89895cc62cb298918928a5955118533e624c5ada4182a4ad2ca57577316624b7060da52d4354c1a8a67cc5ada31614f64cc5a8aa897eb3a122c20f24349cab21f634da70cd0b099a5d433551514316a89890b299a69ab20b50b28e2214cd2ea69819a69ab27db4e4385d5a733e0b690a5840fad3aea669a6a78ba8518b0ae634c51428a238539a6ac8acac2438334a704394e5d4d369d8b2dc16d31aa7aea0498a33bd9b0e105d99a779f62ba0b2b1a488b696a1c76143ea8a668a285090a2dce134d595dd1b0a31e22a45f85dca95141672eea28913c45b83ec509735141dd7512a15a2dc2b45ba8a5f9525c8d385c961192b686358b2c2215a75148717904296169d450ef172c6ac619218d6dd8b53c28ac59632dc1992f2cfa8a2da67d4f59c1526a4bcada054b1aba97907dac2cf9debb99a042aa22458b33e0e4992518d31222a23bc16e419733242dcd3335453d525)
(br 167
(k 9 14 0x5bd250ba8df28498a1221a4942ea47a1221241b5e1ba23c5e8a294211e272c68ba88f514a90df1093545b49ca365a9a631a0a12146343baea8d9f61be67cb789297570c2d4544df16f4943bd1b0b6a368995619615210a50a4a5f8514a88a2951434df272122514b782a54567d250ba9861522d456a260c5aea388853351b34c31a67d2508d92a33446d132ac10a6689ca1a18d3352519f10d37c56a2669b2e07297e34d391452a2898ac8cd33e44c30c5b5c11925e5753340b55e5751755451334c51a362de544ba8244d367c33454842aeaa28518c599ac6a4adb94e3162ea0a91f66bd751f419a28cd7aea72af60cd2ea2b25d487146c697b0cd17e17e3358d2f684ade1915b411b5d5af21abd80a5494a32ac5f8d3635391991724243bd8b0a310e2fdaf1f6a2aee2da49450c8d9095d471c50cab1f6ac828632443aea565250b6ab217934c1527d94a09510e7d972baa361a62ea1ea9c9461393841aa5a8bd34d59425b51392b20ba8a51ea559461a66aa12051aea2eaac8cd2ac4e42540eecb90eba82ea584871565499a7d86a821cc35d4d346c0334c920d51152d786689cab22a42245494655830d7534d251f4c70b69ca66415a2f42f6699972a5750bd9a62fd6d42464c18e69b862eacfa4a3126bcba8868d7a4ac98c588697524ac985d5090f51922e5252b41a692986e18c99911ad32e645753126657b54434cbc96d0728d321cdf0cb952544508ad33e658d50e12a2438ad10e37ce510231ca320c2fa568d510e284d30d0af61fc15a6ab6e67cbf42432c2a26f9062a255833e478c994e6f9a6898cc8ab1755b4664648ad15231cd30d79936e4649995452551567)
(k 9 14 0x10a64959064aa20a92f266b1a19a3959f06698ed7ac63062fc316614cd324bc8688e5565450cf98b564574c599f4c4394b28b50ab6342aca710eb1a3635e2fc9882d4cb1a635e28a2d5c72dc8731631d0906dd8b4e435e50850ab2142087284b51765f8a332c0e5565450cd1750c6906669f618d334a297eb1a4a0d35b43ecbcac258c424bd93117b335910424c72deae87dac6ba83345d46a8b6668a328431a498a32f25a8989792ad9b2e61452445bc5d59f2f6669f616a2f429ccd1aa69ab28daee1992d4618e1172326186b69595446841a661ada9c85c818ec594a30ca30850b510ad28694b9b32545b7034d9762cbcb3e43a8a172172514b311e152324c702b45caba5d5c328a38c6a8b919aae8a8b62514b70a519263b1614508f0f2568a934cc3063d45694684c1820cb76bd5d0830a318eae8418d3515930b9a8a0e1514a89756bdb71512ea2fa5cc34cf50ad2e646a8aed8514a894234cc30d316d1c20a130cd35159f21d09175071aeabd85b869869b122e4c9b622c268477ce3aeabd8d082e57329d9f57417b66cb9828c434a12dcb69068486e854af65b5750418c92b42ea508dd15ab9aa205b979284324ad0c929c8315233e64cbd8569026149119a0e230a56952dc8614cfbe65ecc9b4ed082a42e65495919253b9e67d8b01b5092f2508c908f2a42a4448c929d7534d4544d67))))))))
(br 134
(br 159
(k 8 11 0x28c1bea290f146438ac8ad19a59c6aaee0a2ace5a466aee43cb7036aa2b26694cfa9e30a60c67db721c2a459ce51693342b267d1b0cd0cd424d51963b85651b0d31666a8cb21d771b41792c2a28879ca4394f0a2ab25b8728a298d2bacf843ce5565770c4956a79773945485197733e8484399f57453c694c190e5dd4559c9914521e2b2644b3aee0cd31ac88334d528a635590d51be28d6721c5a434e59cd30d321c519be5382a4e319a28c598a711f1a659c37c6256129c872dd8b)
(k 9 14 0x564d319f18362d99062c991fc519ca03a96e508cf95a8485cd651ca2da424a30c35ec34a5098ea88cb97914e15912a558508a519a0a3214b092a5b828c6b1066386988b14653b161562e41b4d330c31e60cbc98b694544bc9996dc65cbcb3e43a8a0a31bec9851a8a1595bc2b4833546d4ab355592ca634a919a89ad251577020cdf51418d5656f0c69aa66b7619a89ad2515771dc589131be50c6a9a618d54437d452d27d8ac86986a99a1aaacad25157701526988337d4559c870b494534c558376b4834a8a699be2c25182ad45264146668568a339419a28cdf5148329c544b48a890920c0a29a2519ba28428a6e8a11bc28a4290919a41b5e1691aa6688d9832c6a286e8a5424132899591832ce6f94308519a6aaa2558215511625646a96734cc753c564728a795933415a32e6f99a0ce9be66ab2b4810a63b160c5a9a63ace0a108519a55b1a2cab497b5655147c62c584a692a05baf26357716530acba262fa53458c89aca29a3164c94a2ce2ca59cd28ac9673558b1972ca36aacac62ca32c29a32da52cab3a2642aa229a17665859cdf1672ee58ccfaf216e28d6905a4b937c65ab2428658264c5b4e29adb8538ad12a2c59760c2f2db8990b69936e58b59ca95141452a44a85b9121aa2dcae9451e58b0a10b3a265bc59d8b2242de2b65955d354a28f24185dcb7053ade69c29d970558a95156737c2dc32ec58448a15655d03baee65d69354d3031d9737c5dc438558c71dcd558ccd0ab09930c20c65aee06a8cb2ce55aee3b8ae9510569aabb90e1915dc2b241b165b82a4ad2c630c0b79616dcb721c4c8c362ca73950f))
(br 114
(br 141
(k 9 13 0x6897609914a3e8cd2dc2ee518b719a568bb866a8a574b680ee2daee21c939732343796617d5e428d7920e265772dc2fa22d2723c19a938b735e1076457902c44941d312b449ca78b71776bc5145dc83adabc9a215d0995dcf70b682d96e7ba0e27a22c4689e8c295d5bc3593215919ab28ac9614f46d0aca8a1eeaea0e939665580de4593228c5b85b8992ac10e5b8f71632de8389ca4e47811f5f45b92ac18b684c4872dcbea7a5689f96f11e1691b4a49ee31a4f424c47aba9385255d28a839a22b22da2c25cc68a4e9e8b0824c4711e68863d075b4f72ccb50122bc956358b70a29652f29387716e668c59274f462c1323baee02dd3d5bc8719f16d5657741c18d4f466ac219aae84888d11e31a57499565272ccd311f0bd94d6446343556d565770559635bca68a48574a69de23d8b4fc8f93d2dc15d31a4caee1795f4c6855adaa79ee2f256417360c66b16ae8212c5aba132aca7a9380c79777059f2c5690b718d0c69aa5bab216e2c65a9eeae8be9792b230a5e4f751416e29ae29635a41565659f15962cb1ade322614ae96349d3d41ca1)
(br 106
(k 8 12 0x615a9634ae856a8a18d6253d26450c5095d0559229eab20b315a2d55d01eca11bc598478b334d3d36459c634d29512721674e56d2851f0478f22ce31647cb3ada0cd5255d2b459ca896327e0b15b466aca1672b2bb8ac91aa28588a2ace16255aba59a1219960c30693b1a59c1b25ec51ace0a333e635890ad34d3f5b45b41a6b6ace5642dc285272ce16620c50aee66a8a8c80ee20cab59c518668c48d95b4364b4a9a3062da624c2ace2c466aba508be828c7d15110732ec1afa59d650795b42b22b22647d2ceb2aba688c896d18b2ce5e54505f48759c589325a4244d92b50f)
(k 9 14 0x29c2bcf716d2fab38b3a122ce658be8cd2dc1321ee59d7d1672b4a141ca686f8ad0bc98b29c93997196c18bc8df16e6686b59919963d672b287815a588f72b24cb1ab282fab3932584aca8a132132215595742a218d545892645481b4992caac8574b331659d614f42fabb93d15d2fa9381f55d27a838a788394f285af08386941d3d1ac518cd16e20e50b1616e16232c5ba4e14a0991b4b115a045adec58ac9612ba595274f5072cd09015a5b8cb49c49cbba72b2864d4f0b3b169fada2fa2722648d1672b437ccd51417349cb3aee2c22b49fa9212a3344695e0bbafa694b28fa4c8468cd2cec2aba8c81865dc344af31633ace1910cd65cb70b749c83042ace1892bc59d7728ccb066b2e196b382ce56a9a32d771dc2b26342646355929a29a588cd69d631860c5aca265431969394e2ba284584a68ae8a959c9515d0d62c24aab217d15ab28b39595145154d2c50743cab0b70e190622d3d15d5142a445afa2ba594634bca8a5f42cc41ac25a8a29610b356467c5485b8ad1161ad6f2fa9e9a60ac8f7635652ba2ba544294a91512c22a5892b29e8368ad2c2a29561af53c3169f96e15a0be91a5754528437c5b9a6b38b38b1139196b282accb3169ea4e04196d234b117d2c25942d2b0b1e0f659458cd798b284096cf9272ac284569a6b7a7a33e15d16d67d452a24392759d074240c6b2693aca27eb6832c9c9612da4682c25b5ad2f25f5672b42b4468a716e66a8a0a49eecf862ccf9be585671494fc93821d3f24e59d8557519006b2d5672b4c6aca334a6862d670cd29eb49510ad1672d47a99f49d7d47c8f)))
(br 122
(br 156
(k 9 14 0x1b58559c615ad1ba036a1eb3887a2615e06f59cd327e58dad04a838d692b43168f922de849cab18e5a94537565043db5386b391f64cc58564d5172d29456140b928a2ad672ee879a22ce27ed68cd9731aa38cc5a2615e62c15ecf97b5651f079019f28d45172b395ede8b38e34fc1722ad6718ea8a1e36ada1b5294688de8dea8a5ec21e67dbd2ac50ace3ddc1063b3ed68899a2bc87bad202b50f59c898f70558e318eb38f76b46d1a2b6836a42873d0f515936154d0cca4e0d3332558e31652e5670368992ac5c9ee0699aa31c7bace30a14631d990d69bd65c6656504798e31232ec29b22d5cf0d515666dbf33ec5a4e8980c727c5b8a7156cb818e2b5972eeb2b3232ea8b1617730acb81a93324a8a765d8b595591af19727e6bd8b60c17231c750ad156284d50d508512a5695e2646244c99919936a28a6d59b0ccaee60cc4b5e57860cd562de318b35e15a7185789912a2b4d50af37a31669dc135ebb8c75956743d5d)
(k 9 18 0x15a8f9be4f4172568dd2de2c62b4292bba26be86397d2de2e53d41c0beace2dc63b2e2ceb2a1e11e1720da55ace4fc63863a1e6f868d7d0af0c93326256727a10f33e23c429a689823c0f24cafa939ee5584287b871324a4864b126381b4cc8d6893215b115a0da5bd892e5070c48e199f11e31d6734c2ac34ce199f18eb3b320d30639aa1aa67d67665070c584c9aa6986a86a88f34c0f28388331d9949d1327e056912cc84c9495f42925682b5990da4caca5341422c4a6ad2524c498e0d12ee368588bbaee59c1149562c8395a26599051932c481e469a261976f49fb06b49aa32e1a658d7718b18b2ee4c862c892eec4ace71a1e1275bcb3867c93977664ab0518cb43c9f9c68c922ae831cc903558b2f28797b3445ec638638ea21e6aaba0aeace638d55342b45e54d0b697d27a534535132ac5f4b6a1e6886aaba08d112b28316167254ad43c41d132255d664915440ab2a21ba33a4c9852443cb3215abcace19d5cc1ba244c2b32b39793dc29abc8bcb9e49c575970c594e31c2849898b65c93b062da17115aa697d3240b915a36ada614354d15e40892446495a1072d441c7923433a469a2ccace0775dccb8a8ace1aa32e58d9d5755943c674b6985069ace2ba234f71bc588588cb0b3a9a5f4b699935479056ace3dc588cb1670b734c5e53f1eea69228ca8a27a46459cb49630df29c9389e9632dcb78568bb84495a2155d664ab089aca04a8f722642b622ee59c5b8d6b325bd895749e97212a2b23dcb38acb0a12a2b5996740f758da55b4a685c5274f41663c8b710a5cc2dc568b334c33620cb9b322ac16623d9f1ee11e939a6898172b38f216e2ac5c81bcbb92256a261861561bcad1064aa1eae9aa2c6010653b5a42a0e1071065090f35414214234cb341c15627c953546d574544b48f72c6a68624b182555d355274f4c70ae9852547b82dd8b02b46716ec5ace3dd19514d9))
(br 106
(br 158
(k 7 9 0xc28d316ab495115d1f66345987d9af58c1165bb16b7967034c952c258cd906f18534c2dd8b0d130a5a8cd5a4364488d15446f467c2cd1b5a44c865c59ad2578ac922ce84a8b53641e5c52ca838365070b7942578d3b3a1a62bc5bb1659d8557527)
(br 162
(k 9 17 0xab1f61f65e55906bd791ac6e8378ab1325e4a10bb0cd2dcfb3dc05794267cab0689767d9eea780de50b1619aac834ac5979565774fc0c2ada3756753c30aac816ade95a10e6e96d59c5ba7e2ce1acf742453c2b29f96e0833345e53f0c298d3346e99d565770bc99a34aa68664ad33ebe96d0b6b8a6143322bc6f234df0dd29a5b53f59d191850564b35ccc28cb8b3575c11773061a2584c291a15eaeb3a0c78b312a46b063358b1851ba2eebe83459917734d9d59d270a10ab1a62cc509795dc0ad34cb98df956cc81a2558c71a6cc8d965ca8861577171234ae80dae09732bc5a9ba8497959c1661acb39560558da2559d1a230a0b36fcc999731aceaba468b38bb868b1e58d9d316634c29baac86e8df85cace5e450aee2ce2e4478a15742545a8b9234f741c1972b4b719731c9381a2e48cd0af1724ab4a17911266b323161bda533a5f4519c13729cb0a0de4a860c6f344af0b10910da4a9a60289125e4910c597934c57b3a2eebeb32544ad03695e3344e45c9a60d12b42bccd6645e463aa26181836746756562c83899172cc8568cb865db1382f8b0a5b53957567127083b1615a508a699d32ebc96215a2da5e42f2bb8c720ca1334574b897d068b3a12a5c5b95e45b4ce8c789533a66468af2adacecf86158b06b0b19973459f12a0793444a986ce8167254831ac6199a1cd0d2aee1bf664b1b2eceb160cbb327059d6155d5650f)
(br 166
(k 7 12 0x44d772ce0bcb0659d8b2c6a8843d6911f5245dd1933418b2850729e13f5dca304aaa25756715d2ee58cc69632d2524aeaee3b88f88321e638c596e668559ee6c81a562d1f21e53d832ee34a15124419cd918e19f2446395e8f95d0cb15a6145f57743d670b198d30a34d4f0a143d1318d2f20ef2ad770dd1a62dd133dd39)
(br 174
(br 135
(k 9 15 0x1f5270d28fa24e2dc9562d390b518b0c72eeb496d3342ce57866b165dd851910c59912451312a335a528433e3358d35231a4a9670cd5b4334584c882e5cd322c58fb25432e9cadad28b785cb16c2862cb38b96a4b48939674e5b521449c37d6708327e316b199a142063b2e41b1659d1336422627ecfb1a31665d7d2ce564c49a91771bd65d6d0851516446c822cd925466b4a0b38da9c865cb3977172d4862d5156460cc6a72428322ac9722b4898c692a6cb6a1392b2b387d8ac8cd2dec58cbace69821d591594e4af1674fd857c45dc5dd8d0de9e162c2c431cb3b16c998d2ee2bccd6659717b54459cc59a7056b1206d724992d215e18b65cb398e12abbab2488ac96a0fa15a4a82dcd31af32eb1a266c8063b2ecc8d362c89062d9758cb39b266b4a1120bbb2ede99918b545590ac99f62d6905b8f233258cc895a15a4a9b2da85dd8d30618b376c1ace03355976c93913664334c1820d99364b49891935658b65d856742de162cb8b762cb180ad19ae78b166437cde9934e58b043a723657759c62c0fa2b58b65cd783c8b119a0de56ace0b72b4d319758d1307d2ce0b395ac58cb96724e4c831641c912b462ccd2259964419a5b8b116732c2cebb9c60b39776a46d10a19762c326c5b3a5dcb39222d4d156565)
(k 9 14 0xb75bc638508fb0725af2842b257b3a3ed773dc62c39a614dab161cb62d6d5dd3f0564cf9f608728c6c99f59c5ba7e3dd090a119f34c65c05593250b2ece873ccf8d92f64c850a92d7867de359cf744c0d31ba1ba55b16ac8264dd1a22e4508634af18e15e2dcc592236450ab2254674d7820d970c72dd9319719d1664a85f59724d9f44d770c71a62d420cd907b8d365d9f0c733e2b40872446395e6ea12b3a0e05994621cb389516241cdd059c9141ca106c95a2ce594d108f2e4694c28d29854e4694b39851bc316614990f741c5b28433e2d48718b16c41c6f3759b099122165244d10cf90e2cd390870ad28c45b1659d3916e2ca688b32d465cc693913916e59d852857306b09519a2f8c29730668d973457b3a0a31623350962ca18da59c6a4be8cbaca2e662cb3aee4fc2cc5088f27233a285bb2cec29322b2079244950688a116e4888531c44cb50b50b56ec5b9ee8395611e07d16259cb313c5944a9cd6ec31acb97711e59c9f88999d2cec29320b367c2cc458ab17d30a47bde30a1a536a67dcb30ac88c29c333eb3b7631a2b4b741c6446755905ddbf6c5672bc07d33e2b50933406f67dbb2726145b9650dd8b327c43b2e8985b99f34a4fcc29bb59d8b34d27))
(k 7 10 0x18d08f9224488f85d8a3214d15442b2b793f18d16ab197b0bd89fab26c4590bd96a2f64fd592debb85ccb3a7e5bd916141ee564b52d2a4a122ee32e2c6634c1b1650c6c4638b52f6b3a4e0b521c4a9225ec63ace0bbb5230d8d2f6aca3e35e50c6c5673dd39)))))
(br 110
(k 9 17 0x10749c7b883b2e31c9f96f1c6021d9749d130598d15dc9396d3dd1b107107286b496713920e32e1327ba36055a324e5272ce197665076b4beaba189132a88b521206390a23ec6969544214b3a72a694ada85bcc596741c938ac889b763244e49502fa4ca4e8396a24e16a2144a8c941cc71c609541c9f96d0a124e4fd3946d5d06a4855746344a83dd1b113236da90a9ca9ac28c69512ba23e59d430cc8c59592542d4b147c664c695e0be5a92a16a5891309522656863d972ce50ca349c31a4c9ee9c88984c5272ce519961a61692bc2d2c5922a88a895d2d284849d5d2125aa0e1670c5a2693831aac92a8fa721ee53c49cb3a1251814a2ce6494d215510c6932324b195d424163264b4aba2e61acb3a125aa0e638b394f38c2f6d486748566462ca4919574644ae8ce8b344c9ea1218b16684862c9119aae8d213f424a8ada00facb8a344c59b169393f4e432e49d831512f62a25ed272ee66a3e8daca18d30a9f8f70c28a359cc194f0993dd3919618559c2842ba509671564c9ee0bb8af10a575671424399684849cb102e62ac5f2352760c30a598c68264b31992d27db2e0b356cc2b5ebb821465c7b18d2ac30a429767da9e7ba362da56431c5596d3dcc58638f7162508ce8a90ceb1e2a443b325f42fa614b695e2d4548c74256741d45)
(k 9 13 0xd296521208d5856905b8c31061ec3b93220c559662b4584c4854949694c298b2ca47a0e055ac65b85996516131ab19ee62c2ccb28e0b4a57434cb188b1565ba0e8dade59c584674ac96142446c5b85f59f58446d635a42d2ce8838b73655d0b931a31c8db0a2d208f312b78c697235a63aba0a1574be8574a12dc68a362ce18b5bcd396757561694704b3850cc7162b48172d8932132ac8d90248b731c58ad2ae82ccc8b5a61509595270559be2b42d47ba3615d2c2d28b0aca6152715d30ab38365770dd9c62ee4658b29e9f86357718b4fc584855745749f8b49515f4ab11f2c643cc753c9f9771f65251b05a50f2b48d9c6528c595d14f44c559695dc9f96343c5a46395147c31abb94f23e8d92ad28ae96913f47c2d27196143c544ae91f0b74fd1b5954d16f04792ad68478f72de3169f88a16735e47aba1731569f82bd4f1794fcad1ee0f75dc62c57a7e5ba9a2c215a5b434cb10b71850dabcac2b384a99953cb697930a634ae8da2ce2dcaf3169f9be0215670bc98e5395e0af6dc1dd770d31611a6214af59cad0bc95a29cb753418b69c20c638a765d632ce14e699be87834c8715e33e16d67cef02bc5b92a7d8e2214ac8b695e5e4a10cbada2dcb33dd770698c962c65def0b32ee23cb749c614c68cb8c762c156d297d332f79790a11a61b25e4bb8a93ed6d53d1b514cd))))))))))))
(vacT 181)))
(vacT 103))))))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 163
(vacF 163)
(brp 103
(brp 175
(vacF 175)
(brp 181
(vacF 181)
(brp 187
(up (br 136
(br 159
(br 134
(k 8 13 0x3345482855d19a0a144cb39c205b97e438e116144ced34c0e15753129a2ba9c9ba19a15e33543024d57494cd05390e334b76944c489b125f865c7d0870a93348994e03ca62439132d4d30e511d2d4928a71570b515d4945396ec4832d5d2c2939d619a0d916e4a8d15cc284085335650ae9422b4669ca539a6374e15a43945a42bc759cac485f85a99a62459c5f8cb8af564142294bf3125cceb079152669ca0eb39423a438eb172ae9da5b83c9390508a9334564564b7152989ca69a820ed1413ad890af19a6285a8594cd29a6e85a4a6ace5640a720d69334eb02b454b2212629d69334595312b2534d950c07696a43a622ca50414242ab2668b934c3642caab81dd655a4cd384fb)
(br 148
(k 9 14 0x17204a975464a71690a5982a69750a58a317ed6a32ae9432d458429d4b17e0bf295752a45d45d45bb7a5aad20a12445baba5e850814e5a8b4942a5a862fc55c5e5611695341422e460aea0d6284bf57519335253ac16a7d84a8a315e878b9869ad2b385aa961666682e615d25452a32192a58b295d15a6994e66a9a7085b86698a15d17a5b9310a718a66b4a62416eae8e108733417e5b8cd15a2bd5d2ea2eab294e05796eae96ab49a602654d34c5aaf216738469aba1791432d4eb4954b02b4b50d3b1a68aca29a05fad26299a928312b48b505e92233468899694b70a30772b4244cb3855d43c09112a5f8830695ad37a48ac26682ccbd2ea0699664897509109112a5397e6683e8608b519ac58488c1132bc9d6012a5996a2b8af6b4ca9c2aea327286682fccd57434a669671420d33357524a0b9284334d301225092ad29c2aea961591d6ba94d06094234c75866cd294b2d4e1574fb0a90122ae8656945a96e06516ab08604b0b4aa698a142167285750a1574d33341722fcb73ac18ad28a108530a33652cb50a116a62da5574e143ced)
(br 141
(k 9 14 0x18a50cdd15931a15d60c574e50cbaba768dd4c41527685d4ed29a474ef6754114d46414e5751d0594b53149395d051aba2d4e137405a94e769972dc3b466aca474a70a116a33472aba938488b90aea627282d5593b42d436559474a69dea08a13162cc939750c59752851319a728334e11dea6a32cd8099564264c6a2631a669caae8a691d072a6256414eac979474b50e50b516e11d2d4a10a7395135756906caca15e4c45c8cd2d575226ae82a4ed0b2b1a668af23aa6831aae9ca1aa8e853821c35493634a116676ab2a09a62f2454b29392825844646e88e83545a9467084c4e51da5b8538ef0709928eb7e16a464cd60c132cc9790569a60994c4c59ba7088c8c993272a26ae8374a31a62f23b4574c898362c6299a0cd3842a46c9de8e82f2698c53b42f2699ca18a2dcbc87738513535730384ed0bc9a63bd415940cd5e5594543640a163434ccd14318a5aab216ab29da169196a798d3851d0708cd5e4a08669da0cd3b47715922603cab2669da538ef534262b48c58cd1325d51904894216a669da0b365c122578d31462d4750d09ca2f253ccb90e22a3945a8ae5082f2464b3634578b5334e10a712e1da12e29c519ca988519c277abaa5850c70a6216a19aba9da1a62ea594ef1ba18d50c1222945c97a77ab28a8335311ba0ed2ea989de0ac90e5a8dd3848caba06c8608d95654f294244e1015e62ca1384c8ab24642ca53da53222f27091955c384ba943364cd534fb)
(br 106
(k 9 15 0x3354b52459c14a2e4a12ce5a859d2739434c5c8b733541050c778e152c7d96a19ab48b49ba0b73346e8d91de1a60b71a6d2af259ce55043b452c5e54169d3959462c6cc62d1334c5e569015d9931670a1e0b50b3384cd0284cd34c7785099a698dd146709275cc0b334c7d9c20b734d971de1c2335275a40b315e508b538477a96a482e4898af64c1f41f4cd031650922335133b45c96e3167781264897e2cc21c4a8fa334197564668b90a32fca10b919a62d673b412e3e81f4a31721eca13bd275055d0669a6070abaaca1e29e5241c2c694f1baac8778e15754b025cef18a5c8cd3ed1502d28c9ca2f47695d53c2e4598bf16a07710e7da862c20a7ad2509ca8c99a1691ca335612825752749406693ea49a6066ab2c69752baa581e45c859cb71a648aba24e1426999aa08634a596a1425a46685a8a4942a5aba7083163165a94f2f2494bf5a4316284bcad236519062ca128c16e32c574b49463e84984394632ca12d4564ae963365413bd1d)
(k 9 15 0x3846950f1ba2823846e8334c5b4ab482fccd1273743847696a2d2384c4826457ace62d193955d0fb4540bf0ad16a8cace758aea4e16a3647d99a92b560ad336b382b97e072a86b4a9a3722d4d2a2a0d90bf57466a4e19b574b485aace334eb4957919934a34a87866866a2a2b2d29f60334d9665270cd1cad2a82b2829e50a825840c552cd2941334504e51271c229e3ec66c7da82318988c560cdd59469418b5e4b085f8565796345d4eb694e54640b562ce50cd1a676a820cb3842325785b8e11a6c59cab4aba1b206ed79635590ef5254b4543142845f99b31aa0866d5d29e1ad31a568baaba75a321da2f46683354318ab2979019adeb4a674e51de2865e4c58bc943316c699d3ad6952c05a8bd1ed4b19a7595d3ed255bc1a6ac8a905aaca56433652cb5574e1021c4b9961ed4b15d0ae92e29c43ab27d9de1752a40f620d19286668a58664cd324594b3a8217e2f449c1267d87d2ce1a159c7db5a8c99ab0817e2543125c5bb1922ebea18b2c26c83d8cb17e5a8b09a7316cc9716941fcc916e66b5a8caba75a4a1730b50b396a255730b552d5d3842ba8c8564b1aea16a5ccc5abaa09de8e80c5475a52ea494a104b98a0ae5d45496f1eca196a27217e25c1ecb55745b85a9de17e4e452c5f8b71671ed752a541077aba3349285d4a9504fb0b0a4a5750f3b4b9)))))
(br 135
(br 165
(br 113
(k 8 13 0xeb3b5390d145469cbf99717f2bc5747915d282ba99a1a737632d6d29aa09ca087304b18a69ca2e452452451aca534cd3b44e43349897d2ca7da2a16932e1cab69d60af316cb99a929520cb2fe0bd494c117f1967295e0578fa574e529a758a682bc5889f14614672aba3e869c52852b6aa69f60931665755715e27c3a64998319c21c4189512232e3e9469299a8c81323ed1504398107731652a4a608ae9792c6304bd125282196bc9ca7583ec3255d14a8a8b695d39460a629a89a915054aca1466a93522acc8bf8cb58c4543542651519aae812a6e9792fa8a95d3445fcfb2bce1)
(k 9 14 0x3b4929e35b4cd16526a454792c60b6a6a6e836466a4a758669daba82fc2f25faae41c870bf0e141ccb9467289a8618cd5fc0af1ec2c65b57f30d35374334a682d46b2c66e8334af26a535790cc9632d40b565d992855d05a8a35940d657a2a294629a270858c3c99a02d56518a9c95d66429563384ba9da6388c8971522ba0ba8af1fd6d0ba866b32aea329285f42e6d799769c9758cc59792ba2f25f81f4cb1a73ed9719c5e4774d4eb06caf203cb322bcb557458c5e43eafa5b4664578cc9a12f23649557515384060a72528c55b41973356d1529295d3b4b902f56919a5340ba992ae96a17e19ca11462957515929a6099a8ca4a07d0b9196ae96a1962f21965d55d65c5f97a9a812a314c3334179595390146508ad6645796aaea6a7085f8870cd0e16741c261a9a0ae594b7a6abc8314316549d618a464cd5a43ad350b30af2f55949417e758c5975069d992d4d0b9a695310b50c4ad22ae366438b3afa41855c5190e5a95a7085e8af0c587d2d4eb0b515e1462bc2bc5188321cad38435a2fcad1661665d4578a3254cd4655d3940c0975534cd314394508179316be95a72aba709da94815a1e54118b1665d45b45e95eac81e54103d8a328525334e505198662832ebc8cc97d5fc0a51e4d918207932c294bf3956d30d3513525215e658b28838a34d44e45b5350e54a42bc4899661af20a545415a5e4e50a30af29539594d105185195ec585b4b399d2f2d684989f19616a41b2e345991bb2fe2ae418cb0568b49061e45095ece8658cb8b920dcd4a55d1991b2334fb384d5))
(br 156
(k 7 11 0xb912234c306568b9245992da34ced15e5f42d599085132b29a671893857b7662c87384d55743541a6638d55942546a8b51a6ae9da455590529d12fa719295341dab683b4e31aa6083b5271862e4d3068862ce13555d0b696562ced565570790578d331266d5d374374a08ae9751751f4bc8f27685a8708b2b5e2ca488245af19b2ce709aaae82d4ba8c52e459c59c6990e5e4599c676b320b5354384ed4a55b)
(br 160
(k 8 14 0xb6961394196928728cd53569052a9aba8334e31d62ea34ced03c83c8d149cd508c99a254588990cd0cb49c791272da689c672aba1da3942f2594e51da56975072a4a66b7a2d20cd28d751f6b6ac20eb1c6ba86642943e8a15d4cd3b420c5185f49119a5b4c6af237a634be852ada439caac80d3146669c66a8eb0524cd3ec5d41c16647966ca13b419a3ac9896e28c6182fc508f224e30cb69a2439caaeade0508a336272ada0ed119394cd0689ca75abaad84d4669f616a3344d466ade59c4d4b93ac06a9422e5752d4548354a11662e45b857593024d5d20da72decb99a7682ce3c95a3440ee20cb7196b786bc2cd912ce9384b88730c34e598a1334d539415e6a83c8aeb2e32e6999a4d459c32e938f632ce5072b0616565c5299a59ca938d63)
(k 9 17 0x3048a815a28c6b16d2fc599862da929ca18d1ba5b4252c58b9575310e549c16d32a16a5d981374f9059a527298616f2e4c68d782d461aba2f4bf62c2f4648d916a7d9d6ba8374668d95741a6d28e50fb5ed691a52ba26a3c8365a56b5630574e11da3c8768e129419a6c8e102cd59604564a53b56331c1ba33472aba19a1da575592f22ea648a9334989a61d65e5350ad1462a4e160411933472aba22a5d46085d4fb15e668e559c15e334e126ab1b5a19a232608548e158c728644a92b2465d12d20ba982abb6a529c61252bc5d49299a1593042fcbd2ea0c3304b1975334eb18a0254a115a6199a708142618c530434d5d0598494a16356309557425462aea669da0991c23355d0c549418a2cccd1c2768598cb06b069b225ccbc8ba98a5f8b355cc305a5631865d4c50991866986182fa4395aae9c2b39ca94a9a1ba3b4669690cd166ae915058ccd2ea345151990bf1866997515d18643861ac66e812aae9650629b933650aea669dab7830cdd17519a768629350cd3845d42cccd3b56331c142668ae9c20a516ac6819a6996aae85b8c318a16e34c14630ca1314cd5d4ed0be9195741a6aeb3e0e0afa4655d5642c45a8a519a0b557466a320d3232ab89766c18a76b7207d3ac66afaba9ca9482c4579ca454568729151c217d232488ac9ca3855d2640b35d45e5593948a9a2334163534ae99a4d42fcac85b4bd95266a2a7d8142938a93ac7082042cd5d284cd03956f5b40a134ccd0bf49d756e449c708a90a92ea304cd5f4ed38d49))))
(br 119
(br 165
(br 92
(k 8 13 0x3654116a2fa39260465907664d498d1f575075b1a5b42dabaa9e608be862ada34cb1b5a5f4c696d5e42f5414e427c538b53643046c8608d92b4244bd157061afe55c658eb66455c838cb5f4b5575350a09392a429c4b86597e252509822ae18625c574ba90e6596a768b68cca9e2ca634634d697d58c1e469adabc82d4b18b19656b57929e3453917d2da14f5d4bd4c425c698bc9631791e57d05fc83b2ebe852ada3e8bc8d30990f67d97aac86988d861b7e5a8d68bd08db5abc865cc5af2634baab217565cd685a9aacc9420c12fc5ecabaea5e57d57515)
(k 9 15 0x1256f5650a318e9a8494a0aea1c631c60a6a5e8518ab9251466a8658abaf250ce30a331c28272a36b68cc975071aeaa482a575494ed0ba8792a45a8538871962d4e51a60791827da2a489da2f43ec7b0febf8b50698d61f634ca7142ab8122929821e4509466380f23055727c518bc98e0608792845a9460a12d416ab79466590e6a86a8bd2720ba9425f4ed09f10e28c57491494c115d17a14e21cbf1a672a526181b2baa4a2c68a85f53517d2ea2854105494220c21c518c32d52539404196a92a860be8a12f468aea2a8790418538d621d25304c70569820324bd5d4a91692ea2fc21cc9305250658a32c65ea2a1963160a32f456af25f8ae87d46429c32eb6a9e12e55d5d0cb146a0942729c6031d4d0639f61755a4ae9425e982928494b2982182ae85758b0850a310a5e8a55e4bf395293ac0638bc864aba94982364bd030c4197a6396a9a85282da608c50b514652a3638c7d0c15742646085092230c1a6638e30872ba8db2e2ea31c7191b294bd4545e49a96d2ea1460bd32d4117553c2ae32c5e922ae9c61412ba2d4970b692253853cae94225c5a90e8d8a6851aba949ca182236302635293942361220a52fcc138ce55b45a810e8d8c32d438c949caae9da9889a8b6861aba6a86182babe9aa5aa2a1432ba4183b543196438638c31c653ac60a131c16a7682d4a14548746c2b411b1aa568c528c5394216529c07d15a20c873545951b28cb5394e1))
(br 125
(k 8 13 0x23a2bab194d0304c7574b7a9e0eb16ea494f0619a65249889a8d529ac8aae5f8ab81a66a96aa4941474a6ad229e17253cd514f11d5246196aae86a8a194d1768d84c54334c524c188d8d51724c59158d151432ba52430c988eb534c12c45240b92a48d8b7504a6ac61aa23a31a14ab298ea68be98b0d92e46aa6aab84383acbd85ed7d574b90439ab326b497b46c972de55c17a0ed1ecb914a4b88a90630c11d1da548f646c8731d4f5d45f42d2ba8b499146cbd1694743043057d3b45d4b1834c5b9630792e65f4b51826aaba1795bcb9a2aa4812a35491575410b18874745c96918d0c7494b4982364264638870bd18e3551d1d608335424d1b2944742c660579314b945543030cc70c33b4629820284bb2f46ca363040c328429eba92a5e8c531d1553559)
(k 9 14 0xcaa6a5c96a8e9271caa195b29a0c31af4d5571151caa194d67c31a5bcbd939524a686095d11d5249c94d55cbf05a8c130c30d4d2720fa4c5495d42ae7686a8ed1caae8605151caa1865c9886a98676a721151ca61a9aac84d5812c633e60ca4aba1572f29c8bca86186a68ae8c31272da475490c35344754367c49c4d430d9129aab97e0c71aaae8694c0af2a18618e5534157284d50d516a314ed4e55934d730a68224b55251d14329e5d52505a9aa454608e50c11ca5d42ba94a72062ce53ad295355716f05ea2a49431652a9a474e31aaa797e16a2ba21ce524e53414e3140b5354912fd4947405b55d2fcd51caa495929a619a6b485bca786194f5b412921cc116a2b450aba7291d1691b212931aab982a682fd4f051b221caba8ba97362c18239575285574d40b91c6ad82e5d753d3506a97e186ba9ca9ca32163474a6858c6196aae93916129a3548d9ca1721424c55d06aad226266d5d5bcbf04747697eb78ae8a7a3a3b5991690a329e29e508ae8ed2da98ade72823aae92e5bcb9a3612611b2ec971860b72365a8bb12e58ac6c188e9250c6a4e1da534618a68b29d630cb158ce506189a972ad9634e5910c5997354b1834a674bd47465c34d8b2c6ae96a0fa05bdb50a36751b2d428c4b8d317e6aa3a494d902e468aca76a7217d5a4769630b485ab1a2947d0b53b56516f02456f66c69b1a26250cc5ad23169cada1a658d5d395591af1971ca62c6cab258435430c24e4746194210628c61a62cb8d12d41064399f1b23ac619caae84b8b921cb91c65bcb723630c16a6aa923e84745c97d2d46c84b9ca9882d454b225a49c86aa9250839531087186ce9a6b1823611d29a8da624b96f75d4f5d541)))
(br 131
(k 9 14 0xd529a1b25a4668b49410c34d56f135354dd17214d4748a829ccd4a45342ba668b918eb1ae61aa0aea925a83554930c5399a0cd5348a82d45745999aa49aab4844cb50b52b415d524a694229ccd5f4d314329a52457434d493342c6688c59675753902bccd1a6a4831ccd53434cb1a72b48454a316a07957539292cc8d309caba14e2954d58cc7149355733740a54e4dd05ca2a474b50634d318e9c8334be94e2fa4d4b517d345150c5535790b897d3123165f4b3b3256c41b3234c57a6a5a82bc3c96a8a82bd150710f20e224cd32c65a85a99a0c929a57862cb396d2bc71374c70498f22bdcd33a0d12bd492d42925a9ba05c96a498b334cd55754b3842ea574b90c13542e40c75d4a91c2a48baa72574b50a31523146a97e1612fc63859d4b16e2c69396a048a4e2e4b55742a457424459ca1972b196a9ca820baa920a55d5412d405a8a51e5675946285cd652bad29750b2ae652d634e4dd3b41baa686e8b52d2a185745759f49d41034d574d40d35b4be9355e4768668b54954b0a116905e97eb68ed4c4183574644c1ac6d8821ccb1a61ed9f49d415bc1574d414205a9572f63e942be9695255d34c02454924ce114a5a82927095919aae8ed24a5089a815e3e8cd2855d34d4b04885283cace2c4b5021cacaba508b334c59cbf49d41354e5)
(br 147
(br 160
(k 9 13 0x1610c69a60cd332e78695cf6bd915943325ecb487299915ecdaca6345cc5f076969594c694e24a47476838d653959756439483634b49a6262634bf0c699a1c672b0610619a69b2219936ac586e8e54c5755940ed494cd1752da7285b4e50a499a76a62072b36c6af2ac8728b291d0dd1725d9a62da474475792ea5f85d43ac7199a3642ca4a9cadeb5eb085b4d50bf60c66cd78bf1462ea518a7595bb66c69b2e6685a9d60a48b92d429c5f8d3335310b919b0cd34d970ac94e20c5f93e668a48b930a5a8f2509da066a32524a10bf2444c867c951490cb664a10cd17e488991c410632daf0a10b72d4d30a106896ec597e439caaeade3320b317e15a664d89c672aca0e3394698be8b68699c631cdd18331676aca9c9692ea2fa1992ea71a3ab082e46982fccd87d2dcd335415ed799b1a66e922334e31390ccb36ba8d31b5332c19da0c58f216a689aa3362446257b1d6719caaeace06a82ec9746d653741251eccd0594dd4e4970ae9354e45d4929522366ec4199ad7829d1308eb2e59c9334ce319d30619d31c292509672d408d8d65c8a52ce7192ed786396734ca95d42924c4b396a0b559cb9922ae8419730b79af20cb996a0b5284539a6669da18d16a3656f1260f6718658b39aa0b16346346d2fa244e316532e26250ca746c9705a98d3545951b5cc60c634418d95bc5ec65828452aea2c4b512e6a8c884892e60ccb8c19612fa5757b058b2260c66b1a718aea36d78669592ea5841ac599aa38cd339563)
(k 9 14 0xb50793027282ba62ca72c4654ae98b2fcd306e8c90b697d30cd397ecfae60c09da3646046c9baac82f2b2ab28c9690ca8e50e531a334be9da6982d2b2967654769ba98819119a609c63ad690604c133259d651ca0c71c6608e556519495430ab90eba8af0fa3c8911950e1574cd1ca2ae1aa152b29791cac68ca8ad8caaae76aea31a16a6356f33e19f6ec2d470b5e62d57574d315d0cd2ba638e50284ed3343b4619ca0b32dcababa2fa6e9aab9819a709a619965458cb51651aa19a578d3574ba9ba0d335429ce347569169068ada16d344e33945a51d04a9c60c58b3244e33743342bd9b3955d4654910d05096726a7088d821cb5186869ca0c5564ed1350912ae6a82ce6aaba708ac95d19155ce50d52ce5d416a538c517eac9dabe82ce6aabab49a631643406aaca5d5592922da62d573b459d5d5f40e13556521a1aa434c30b196731c284c59673548daba1a658c2da3c8b39a66a83c9a543456d1b3b5733740af6bc5f82fa3858515759462cb392a71aba6e82dc5982ccd16655b17950cab8574b297556d1b0ad068ab655d6d354e546539))
(br 167
(br 125
(k 9 14 0xc72d5810c73654b0d91c62e47091957419a6c87595221a354b096f38569050cb55944d41725a8cd3855d0869c20cd434dd04999a0696f4b2a862a4e35a450c4d40d164d693025bd4338c50c9a9d68a95e1b25ed15564b494d2de2d24c4a92ba4646298209ab56ae81bad998e1cb6948a9d6a589a832ec1a6aae8385b52ce644acad2c98cb9790ce32e638b48e31b2b69352baa5b561710eb5754b60cc9afe21a15e374628475915bc38c4baf68a80af3346eab28a8ac8638932fa594cd4741d637431cbdada8a86e9b29aa96a1810e709435642dee589a91d74c4d424da711d26ae5a865ed4b55d9906498e15e6e8254ae9921925e9d610655c12aae95717e7596a1721725f9410b952cd902f4b94d466898a1a0b94d46690d3ac524ab9da26265c7690d0c497a55d3538ca90a69b28c85a8669ba62aea16a45417a1b28691d021cc73b5412a462aea0a19763b87b050d571dc695712c22da535915ecab95d1195d46724c152ba95d0e1286ab90e66817d64cc72ae5a4bda8646436416a4a815ed2aba508c5334e156450c70850d151daac832e6696d31cb48d950415732e5a8913855d52d1b)
(br 165
(br 141
(k 7 12 0x1babc9ab32e5a4a10bc9ab5a4974e42946199750450434a5d5415b4ed0375190e55e43740b5694cc94a72a86a0aca17a1ba2d4e11975d439a6a4a116a70afa1972856d4e4b28668a50c5a867185a463b5a5b4e106b57d384b5565150dd05b4a95d4ed0ac96d2caa19c615235ab897d3851d035472861a2a508dd1bb15e55c638d12d4e1030c51aae25ce54655d)
(br 113
(k 8 13 0xe99974546445d4d5b4eb388aaf20d39972fe55ca15b42fc19728ca4aea509da19a1a54e57d2ca142294a48c95b5150c5b2e5b5252a42f26a8b69ca1724745185194a0ab95a608e54c4395792fc2da5e83ac792da8a8a331cab8a712e2ae988538fa6099214a0af39429457b163e8518af1573953137415e1ba2f4588ce6397b0578fe60ccb0b691d44c578cc860af22f29c8fa5181e4b90c1295572853506597f2bc2945686597f2bd990d2b0618e2d260caf6ac2729a8d397f4559928457463999324e10e50cb9a73957d2da47472cac9310d2b4eb68aca3a2da4e45e4e54d4a111519a19a35e62ccb98f454af06316d28c2944c85296d15e38926729ba0b6a4a474c132543)
(k 9 14 0x115384768769350eb0cc9427097d1ba8a8f217a22a7095e18b19a0cd494a13ac2a4629daba82fa5ede328c2d26656d26a15e20c24ac499928c710518cb5a48718c10e518cb60c316314bf135374c339414a508a90af50c07b2d45d4cd4641eca90578c119a3da869285e86095a9a88a8b291562c3757d066b2e32e5198115d22a498ce23a5196562c605a76ac2b26695d15d18a9a86053514334e5fd150830831c55d37434a59ca194e2ba688c5475993840708f650c7918a304b5050c792d42ce3156d4e4dd3b4c70608a19a7192cc8bd1570c0afaa185d57d1795747d2d42da66850cb52bcb29592facc85f8b56043328caba6088c88c99762cb682a4b6b7662d670cd14a1fc54942baa4a2b2574b68ac95d2f64d474cc58568cd2fae5a86cc8548c5a6abaa2a7582d456b3217d604b695d2bc2bacc8af4542ba365ab0ae96d454548d96651d38416d284cd27216a15216a70b323c8668c50bf14216a2847b2a57504e4b5314c13b4b901f5352865a8d919a139314ed0499421692f65792e0ae8fa1a5157664912b4b517d05a8a35e4c314a5f8518524ad24419c7d16d2f65785694a50a6a15a33419a28662dbd5a4d6a4a5d459c14aab9695e56d464e50b508331c2ba454619422d43345a95d1464182857d32caf05748a9466e86189c9150f25188a99a508358ab8c71464196a16a5fc3354304548719aa190610e28ccb2bd9902b5675b40ce28c28caba6a574ad2842fa508ad2d4e5384d5)))
(k 9 15 0x70a1a16529a728b78b7b2e294898a33145bc38caf21a0f632cab86b51550d9938428cab8366abb32708bd9574d4394b7a86be9ba0b7ad2a1a821c2364b49570ae9c23742bce55bc11d364e11253acb9057ad24e4ba865893146729aa8c82942950d24a718eb286314594a6846ce5314394394cb9133145745d5574d57d37450c21ab38cba864d53908e90d6ac46d9711d5eca1ad2a088d8294d52ba46ce50cca4a75a324b85d47289114662872a6a17938cb78668a543462cb39310c31d68688691514e494e32a40cd434e51aa62ad20a538cbe90d0b39da16764d0d2a45b4baa6a1596acba8b790d11338ca95a5410e51673ac179316729d6b78759720b495730c5285199a729aa8c97e36e292b78315752ba4e4a18d29bb286b7b622de2ea395bb2862625349ca36bd8cc89aaeaab82c4bd14644c2ca5f53129aa1831d6716716f29a5348695d59dab20caf06c4aba623cb321465351b3841c64357b1571466297e14d38c75838d4d24aa18c50518cb6ac0d11ecc72bc18ec8a3670992b485d57b2de50c38c7288eb1221a5357b16529aa1ad229a2ce8694326a9ca8211b2d40af574ab95a2ae575253ac2945a831ca334e23ac89676646685a4aeace578334aea9a8d9c22ae0a3574eb17506928c5f9835bc5d4b48b297519aab9aa46ce5465af)))
(br 165
(br 83
(k 8 14 0xcd186729a6ae86195d4d4a687d8ed0d31f657470b165e565019aaea367285c8e53844c4574e524a15d2ca72925334e318c1b2394c31254949a9193ac628ed1c25c8708ed12523a4d4eb1861353ac768c5304ba98e0668e5464709260e50be49a8608c9ca5357924a319c61ca4746e91918a0b50b5142acb1a314ed46ca50d92ba1d63152515d2ea76823250ccd1c2dd83044d4d31cadd9262864c4aeb36718bc85e5bf6cc50c768c5304ba8358768ad30c629a663823272aba594286314549da8e818abc97334d4d46d810c916a2cc8c88e8b51ca7081c2409ca3b4c511b1ca16a438568e50e523a5a9d6a19a205d4cd4652526a1730c15e414a2f4c150d2518b4d4eb03325aaba9a9c2020c629a6668cc98f34abe819a384618c567cd3535790be8a197a534eb19a928988569c20995e519067dbb342bc98b34d5d39429a628e10618a116a628e16cc0c69916cd793942d55d2ea699433b529)
(br 95
(k 7 10 0x494768769751ba394a51a212525c4949a9d6061aca549da5c89a8eb09295a5c87692533424a6687d9d61ca4d5316041154d4fb0ccada76819a60a324d525294e30ed1ca334182629a26a89282444aa3217934c62a32314548a3334c30718cd575313940408ce304cd3142841a52d55d4c416a4388515d2f63225e5a52844999a699da043aea768a124a0e519aae866a9a8c9353ad29)
(br 191
(k 8 14 0x768e11ba34c1da3ba360d91a60b519a528d33543b430c7095d3952915c3b434c70aba2ba94819a34c6772ccda3a8d824a3b99a384e32cc2fa664699da0ed2ba668eb38c2da2eaac9da1a6aea361a62ba5341527d8dd34424a2ba5d4ed2852962c6343859972c6724c19a2a4574ba96a2ea699da1750a13b49299a3ace315d1da18a384608eb30ca11a6c58dd18b38c670669c615d19a494b31a6cd82a45a8d33b4236599c2618ae4f81ca3d8d630c28666ceb38c186728548d33b43586e8c33ec71a364b8186708c546c0c52d4ed1a522a474b68c50b305a96661979664e11fc1ec5989350c30c769790ed1c63858134cc7)
(k 9 16 0x12966c8d9990c3336b78b68b79d10599ca285296345ccbc8698949cac6b4a0931867d82956d3b42ca634aeaf25b5b3665bf0b691d2f2cc8b79793321ba334e30ed2e48db0211d152314c116f394474a6a36528494e31250ad574e5050aba76a52cf87d8b69913b40ce18a639266086055b0ed5b4c89ca15d38c5b4bc9da3f8ae87d8b35b4da97906a9862e5910b960430d2934c129236ad97960430c34c454fb24a7188c9aa3028d83954d17b3b52964416657432474cb356c56ce9ae6d3979665cf046cd38e32cc5b49373c3b43b51b1fc26a3956d19956cbc87295d2fa4749ab02056aba728ed4a4d367e0f1dc0fb2f26a834d7918250ce31865bc5d4ae91d1750619794654d2ba66a363b84d55d0dd1da574a68e33ec1ac418b94742e4729d630c26a534fb0e51c6ae8ae9da1aa2e51d02cca109334ced0e5494322524933ec5ec3f8d515d2ca252a69a66199a18d50cba8ae8e2175494ae992758eed38729150cd1421721a6669c60c119a8c9d625238d2919a38c6a9662e4e1574262488e109f334394524c899abaa522ea52942091604529ba7682e4eb19a1723543ad29285250eb23a374d1069a36354718699663225e45758b066b225d4c59c63548d9267d824cd31f63741ca14276a522e42ea768dd5bc394548ae8c518d534cd46c770d11720d2975284ed1ca9487291546c5f0a91290dd46ccd2ccc319c3b4698d11861521a6454e12e45749a8e10fb1da494a508e95d1ca709a26a8ae8cd2864d42ba8c93119a34ce50d3286768698e50b50cd574830c30f6599c29483f86305c9a61fc3b492a86499c6438106a18a691d34cdd09299a7185d4ae94947418a50cb5334ed0ed24a4d4ae8285b35d40b5142c6a860d114224a52a3a2b51907d8a14745e8ed2a4c13ac186b291d1da5e43343c8d95742f2ae88a8c55351b0ed34ce131daf))))
(br 186
(k 7 11 0x36abd8628382ae9a61cd3b47daf6668eb5f41862fa948a53951918d5a41ca37414e3b462a52669a60d330c186b29b51a2d283ad295b5690c599b2dc62b4a5ed650be9911b2bdb1a7d831675aba948a51f66687da3a3151953458462d650dd0bd19275b221ba1a65c91d1d6be857416a3eb5e3eceb0eb1ba3551d46535)
(k 9 16 0x1af58c72ad2464072a1a94afa5a4374b51da69831ebe99b6042956512621d812f25b46359b4c4b4830569494fb0ae9a636a0c686ab5ed9872b8269ababe800f23eb82bea5272aba8c8699631cab4a9205e55d129142539ca30c4a4c098a698698c70729a6385290928d35fda50c11a6b6ad20bf1c6315291a61a68da3205698134cb19c630a5b46c9192f28d9f6a68574b505dac68a939066cfb4c4e308aa864d422aa495d26a7d88ea32758ae85390d5cc6185a8a696d30cd33943949483ed6d26a26a8c9d634c3aca494d47421a1ca94ae63ed312fc0e55e4c296d34c1b334c64a364a57305f8c50c534d295a418a94a3217d0539dab98b9b826985f4949a6394e10dd1f6304728be9690bb2524f9a6b68608d30beaba72a32a48394ca85851d2d4769a6262584126528bb2faa49f6a199acf862d951864a46e8618b934c8c86e8e50fb0e530c464eb2c44a47d87d90d09496e729193ac6197e17934c64812a708d346cfb07714e698c918f1b27d91946c142699194a5b7034cfb2d2464e31254a48318d1821f63748c8d346c29c31e538c334c6e9cac599aa6822a6e8e54c4494495191c222a39476a62518bc8ed0b2a2a0b1aca869067d80d36550d29c76a52232332594595633ed253354302fd8b3947d87da622e40bf3046bc5f96d395191f6758729c29ab220cd1cabe86d4bcaba0b30e5366538768e51aa5fababe9a617d634344b982d4d31c25ed7d5748a9f60949caaea3210d2da728302bc9ca18a0a121aae86cd5d5e4e55f4b49a637418b0cd384698c569446c7186391b644be98b5ed8d3ec574c68758a518a60a32a68768395790c08e51813357d3b4d30be98d3948e85cceb0cd3952546460443433266ccd11b172354c14758d06c8cd18238ca705294edf8c6afeb287197d3f669c19a538991c63151b0e32fa60a2a7da8618a2fa2fa5cd5d34c0d35f58d17d594dd4e559)))))))))
(br 142
(br 165
(br 131
(br 118
(k 9 16 0x5d4a1125334054b164997519650982175624b882b50950416d1dcc14c458c608e48b6b323caba5a82ba628e13345482f6d299a6c4ae8f20792d4504a95d431a2f8acb1a5745496d5f418a7ab32cf8378bd86f16c51ade19a2445bc322b7b4a0e2146629eac68294c50e2bd8ce608548b514608d334548a30dc2b4508c50c52d4314cd0c52a4790c515252a12558314b6a1250c12628c5598a17d2cac6a86608598ac851956628604baab2a199a0b896d3123faba594574a196d504b50b69971e4529752a51b0c50315592924d4932844d45f44f97b314ab0498a12ea9a95d2d4669aa11b2cc5f8c515607915a495990a50f28d8c58b3425a5143181314172498cb9812923486051b684a117e2aca9065d7d2ce7097526a50c4d4a1865cc086e294b3093212d282cc7b0a1b225249358def1971b1694599632ea50c832d450c332338a18a91c265d1b2cc1252ac314796642ac2b2508a96851b694152538bf58ccd5140cd65cc08b69752925047929c46c172314796941e4609ea2ba604b386aafab192618158c6085c8990f55247920c1322a858caeb2e5b452a365985485499a1313225b4b38314cd674bfb4a3c8c4aea18a2d4488c49c233454a360c097d1f45298a609560b1a82565750acb322ceb1a8a6e807f5b446c3c9c2ae9812d42a4c11432ea2a4cd324c7)
(br 112
(k 9 14 0x32454b128a8be8ad8664a494638926a28a48e2b82292ad81bb215690f2558364579aa382614a4a8a50869cd58d28d52f6cd84c9493525596abe8de1976646643658b17c514624b559c6246c8c0a8a46ca10ad14e1891c4d49560d93546f14ec5945285a106246ab528a8a4865cd2932355a92d57d24c16a2e5a90ad03cafa5586a4b93025b4b56653505a8cd5f462d9908512a334214a104ab121e58b04c96a3357d04c96a33442b32638428d69971971a2c49312d4b90951a23145a8cd46cc95742d22d2898d12d4a285a5ab31a1425b45b56916d32eaea360b396aae969664a28624d883c8d515ab496a0b4b3acba8abe92604c8b92363325f43c956cb8d111362cce96f2365f4664be91b1ecc4b2eb496a16a6c9920b50cc9aa3c8cc8c96c55d4d5410314932bc5889f166093524166bea6a344b50504b295d5f4c5926050abad0831456ababe8de0c55f4b78a10ad142d28354372cd35181169504146214c519aae992558be8624a30c504298ad496d2bd690a10c515a64aae1263254146c1660c62cca115616a3541563195a31468afa37850856856942d286a9663153505a8ab284628b32ce62c9351509)
(k 8 14 0x51a86a288d9b24941122ce5f4a95d434d450c512634c316515a50c5152649568482bc1f4c15742d255a12156159694b192621c2fa284ab10e14232e2da3cb1649aba0911971f4514a16754134c33a62cb51a6145564a1030489624a483e856b16315096ec212ce8ae9420b5574aca4ad2a6a6a82d4324c70b52e446ada0a50b331c24cb9504a90ac8a12fc5984c4b91aa03e9aa2e55d62c2e4c724cd3364f70b38cc97d50caf2ea5040f2324608b50c9132cc85a85d5971e57d122ae9a60af16a2946c8fe3143044a8bd18b285590856a495126316214a13241745682ea3c92626a624953057d34d5d0ba9b21632ea6ca8606490a5a8569b2699355049298e143316498a106497d2d41322ac5f42eb36598538538ea5f4c5049b162fa56431b4e50aba699721212ea55849849afa18b3126a4a12fa9a8316ac94214234a624cba42be9a6ae82b2699b2a0925354f5)))
(br 123
(br 146
(k 8 15 0x32c529561965c8528a10a52d51b0cb1420a5142a096962414ab49415b4a906154563c638ab0558c75fcab92614524c558b319652a321572840f6488a51af32cab4d42b26c86c4cc96a052b3a5fab2848c581964396a365895742d217e488af424574106cc89fabab4982629aa0509263ed6919616659c6581c4b514ab494d624294614625992ba4685a4cc94a54ada0b9ad25358f0ab96a12962cb38bf6ecbfaba534b69820b696a508b31ec930b498252a323226d4c081666047b0a132cb56240439422ccb5624c0aba06aada488ba8b3294d94d4f1)
(k 9 17 0x5484285494a2fa9aa822fa5154f2ac504a7825ca52e429e9aa8a6c8424ab0ac9428c816a5987d17a4c8425892ba364a14d40af63c64a9e09910ac4a12549e21a7196438ce8cb0cb4257d1590c11591f4578f63643643654f32ca101422c55920d9717e0fb65cb49410c58ab5ec6396953c5a4bf6ecd30c512e59c09134c318a5252558d612e6587b069ca14d40931ac7a9a534d8b2ceae8b49450342558d669b16a780c6f192e0d326aef89a8e12dac59260a12440f24898a16d4d4c793e122384931ecfb5fcd507887892932c5149495a12621cd56bc25262c6b0930d932c5694228a628b32fc252568d51960d331c24c649e24a426a34d81364c71724a4ad0f132c6ab5e05a982788d52fd5d0c297f3164988315a12621c5f9aa7d8658a28f108315a6389305c9266a8f20d51e2418638be9aa4994aa7aae0ab252568f11aa0d318a3557f5642d2604ad1960d92ae568cb17e3783845f3521e2b39326483858f0a90a92941527899265a821572941c22954518e568384930bf18aac8a5354fb5341262cc284628b331c6682cd7f01663e8955fccb96d6a4931925a9c215928434a5598a0c92bc0ad1f4e124c5f16d0ab35407d2d42d43e9422b49317d037b42226c69656ccab3846b04b87f314624a932d4f1751e2166166529b22ea5a45f4c29753c41ecd965c0d9564b50a92946a94f2fa166cbada0a932e16d2d4b914f32e2a42a45a96d1ac1325a8be508c296d2cc931850c2942a28b505a8e2264b3324e150416a7885a9572d2126cb96d055d752fa1a51c5696245f56d049b2ea09ba5481226a8f66281523345a9921bc7b0c699a166302568b95142d2c796d0ae90a2ba6a8996a4b524ce13ed1b))
(br 159
(br 141
(k 8 14 0x53c564929b234218233a34a2396a53459ab21ba079714388b32d47f1752d25641261dcb55043345a8cb9bb4c459809118ca778d8b574d30b6a4a0b5362e5a9ea19c62da142302a199a0b357436a1218259428248abad8842450ccd5659f0628d309295624a4b8872345c4ae85b4c5b4a61559284c10e5ab214262860824d59244d33358d098ae208762c6499931233262aba59462cd28c7b1229e62c29c8734c14f6ed8d50d590ae999212ea86647705d2cce31f2b696a7685d569065d755a4a6b12122166b486eca69422ba2d5312145a9250a916a5587b126598ee29c07f5d45a9423429290eb68ae94f07721c122a095d29e364a70ce8ee6a83b96914f3657534c53c14e6c8b5564a6a867885046890924c7682ba5a50924c0d518c3d95e24c598a91bc334ed2841b328653c6b166498334a3152769563520a1575a10b52ca76997069818cb515216a568568a9284931ac2846ecaf32d4f21ce1)
(k 9 14 0x788a7878a825484a4a14640cd5051908494f1daa4816953ca13143b4d3564b38624b89da38469ababf9aa0f12fc6a4316c79c6538c68518f136653b7e708e31aa3c4b38788f628cbf8718d318a0a728d8b11918d34d7f5642fe3125a58b30a718668d318a385291e264aba1c61e2538948d915628c788d524c2ac78865a52648548f1295415342daa4894a9a0931921c64b8d965c38c948b929d6503c59719c454558d91e253b7e0e36343c4c58d49a50e5b62649a15bd750c59c6332354ba96a3c43543c575364364508609a53a671b1aaca9e1564a40eeac9aa0339564684385c9291dc719672d45c433ab8ab23d4a49426085246d5592ca718d29b133a94b020c11b531231aa796aacaea1810eb5d5593c4ed50c4a45d4788cb504376788658659e275ad21673c43c459c519daba8674659e216a14262cf13ad6902e9e2a6b1218b166718ed05ab6266468432d995a4ae9e20b538c0ab3247699624c2fe2c4b31ecf11fc1893b4b91b1332192295693c4a95b43645a4b686656d1f42ac65c9762c24cb338c7c81425a8c5982b4850aba04a4c116ab4b3a719d607b0d0b3a59cc5afe31e65ad22d26f54d0c5afeae9e28c82fe1971ecb5196b48c58c92feae9653ac6a98a0c4b7a604f131a2ea6340f653887192758718334e32ad811b2b296d50d25))
(br 171
(br 148
(k 8 15 0x2fabf8c48be5a8595b1312355990b515a29cd3574314be85fd7d514b2a120b514a59463982152ba82323e8a10a117b29c076538931dc6398a60862cbf982335755742fcc58668b50648cb17a548cd0a72fe5aa86ba849862db329c24c7714ec795919229449a3231c29463cb51921755f463ab2a1982928324304ae89762cbd97f312628519c2849d616a7a82f6ac9456fc1a919aba999464354d35741aa29cd34241a2ba95d0b495d284c11d550d253c42a4524ae816a5985a8ee29d1b07714e608cb6943346d4c104997e15963ca762c2cc2d47b0c132d736cc67462ca499d6bd7b314524ce9c20ceb020a1675211e231a5f4b55642d54517f1426bd750e699d146508285711a2ac9492ea60a860b315a18e21c5f6bc35ea482fa568c524d5b2e63b812cc516a0a121c21ccd3545697e2ea52431e49b165cca734ced)
(br 104
(k 7 12 0x6c98e2e431cad1e20fb1662fc8712e6a85f94631c31c910dd1da494a95143552115d3c467063ab224a5487d8f90eb0b33c525464152364c70b51a13c5591cb31653cbfa8aa1aea24a1c26a8b917516a494c48d53c5090469da159159314b51520bf92620c5d4a18a529ceb464c705f9da6a8c68c59751f650d591892f6ae9e260830254851a9a6e8499431527885989331c534a78359da32c9704956d286788c529d1b)
(br 82
(k 8 13 0x1aa2863045f850cd50c6a6a31a98982419e21aa1268d8c708d86091b11b50cbdb1a499e20c72b4126534f1304eb3ec18e2e4ad1aa3343c46e8b52fa335b550cb6aea12119a628669452ca31a28a63571242aca862422a56d46c6645ec142df97d19a62835463ae2a1ab20cc926df8cd4c435549304ed0ed1723547a8b69e218d302358c098d50c5c8cc98d354332b49e2608604cc9da1c1152b49e28d8ac87885c83acc96855950c3643c5814d43ac364f14657549428abd86686a99d5ecc49da2926642b9d60c28b32ea8cab2514494284be975305353c509)
(k 9 13 0x324a18a9495750c2992185324c53165fd093ac043afa56a127080c129cd33d434ce12e40b5634a28439f6424e146c15d1ea609a615d30424a575751a62ba61509284cca320ac971312508ae9754c4c11969a85651b33202d5cb28d4f24abaa867885d45a8638b53b453d353c4a297d0ba9995146caca4ca862fa5c4cc87d9720dd1d63b5751b26395a0a79a67a8eb1352fa76850ced1b25c8a191915d2ea5f5353c4c10c5814ec5a8a314bab42d982b2669da1f610e769a6385a50a7aea514be8314ed5645656550d1b03ec5990e1e2d09351f63b4c717c4bb5e0fbada5cd9906316624d850f108d92676b363b8758beab66fc6383d89312e31c2364b8c73ec46c6aa12d0afe0a32b4a18788ad0ad0d65189718c34eb697b31e2f63eca186397d6ece9b423a65ed991ec0ba9993b4b93041ac3ba3601dca13045cb4210e7085c8b53ecd524d4f7bc79092b4215a49476aea17336a7687695a69829c569a666418a609d63523347b50cbf8569ba7d8e10698699353125f5752b42fe674adb7e609da0aca86608d91da9298e17516a24c5d4ed50c5d428c5aa126589a99d0950fadfa6a3d45ab6a6646149a98d69c30a9aade608614aea326649aa4a78834cb98a296550cfb066b826a421cfb18915a849c204f9a650d7524a7885cc694c531250cce8ee1b35ccc294e0adb4a6cca1a8ad78e58dd8c68e172c931bd1963859b5fced46d81))))
(br 146
(k 7 12 0x2122d58b4d436264866559334a28c150ce30a196a304b48464a19826a8ac8a51725bc6385b5992b25a4c1364f502e58d18ea08315593346654518276863d190dd95d2853506ec64adeba94550c63c0feb69433240f6549452da768ba8af196c494262c5d5431b29ab2e0ab2365088d8fa3760d931abaa82514b6a865286ec658638ab28d671752da51543344f1)
(br 141
(k 9 17 0x1693ec3c40ee694dd17232ca54c40dd5a54507b1f632c55a821262ad3165c34adb9cb1a5312485ab0b52ea2a4529da3647884b8af0c698234a5a92124c504a93ed6d0548be95a29ced04b88762cc79130a10ce1da638af05d4ad182324ed31e4bb6625829d7d0c79972da31e6255909714e64b56053b423784b8a73126484b8a70977042d58962de338c2bc30a3894e65cf118c2ba564a11a50d290ad0a620ed2841acd29970c717d316ecab07714e1890b5705ab0668b5704d2b1671828ae09424c4376624ba9da0ad172338af3edb365c1455148ab562d4e30b53b45d4c49bb6bca1014e76b66ac8d9abac58484c496914525d7f3761bad99f622a214768950993746ca62d68989bb0b89da3edb30b518b38a5d4a71ba3c63c6d79c61722a4578b51ba7db4a1423745cada3c926698b49652da342366694242d29aaac8b2931714b680c2942f08a5485590a116a614d28c92faaeb127698a1bb34a664cbb963646c4c699906cb9662d7550419a19ad28d929431e718d95d46942d4c69da63d4106c5e30ed6cc6cb42a2ae21b2b68d998f14ab28788d91a239236a768d96943325a8c71e236575014a638d13b42acf16ec1a2768f16cd8d565430d8997152b48cd1090d55a4c6a825940a1694dd98928c6ec09565c688e24995eae814265d692e23458f0498af3ec2d2d699728462b4aa28ae85a82ac6290a264ed0768d11ac930d903c96a4284997d3547d694312ae9452d21f4b299263828c28c50caf1bc16ab4965191514c918c4c432e2f8fb72c614b69a932ed58f628a172515a11652d2e2856afa15e10a45454972f4831cb51f49321ce1)
(br 161
(k 9 15 0x564b2832eacb1a5b4f115945418d6d559484a281cb63cad1aa396ac98938c7a8da8ac97126ac49e2de8719451e22b2764851712da595b109098e1b2418d11e24c8b68dd0970d12dae584b9567195a041ab21e24846cb425b4c72de6a8638ab1210ac9ea4845495605292e2b565514dd0588ad115344a3159334e31352fa5b4396519ea788ce1451aa4983349376cd7824ca7171312d78a286e4d5565972dae98b79652b21c23c4831712b26896d72c1565146a9ba28a708be96d31278b6657b323ae0ce2bdaf0af1b225db30639ea1923d47b156639ba18e0f25a9da16d1a25a8cd38c1ba36571514ad1590ab0c72de768639c65a80f62acc7374a928a3642ac364d10649bb2ac6d55965c31c18e365bb1ec3247a956b79e24c83c5bb0ed032599312e99c6498192cc98974c3b46c89a97110678b7655838d650ed04d4f1645bb332b7b9651865ce31ea3642b421c7b1263d42b2365971e4c70665af32e564a29c60ee7895e0d972cc58eab761e238c6ca6a5156f3557518b31e2ea5c45d55917528a5945d4d29995659716518b15965d753323c9561753321e4664908d965d590c7aea66436597594930f51b21dc2acb6b5a17d2ea594ab65cad16f0364f51dc5146395907695931c791acab01ddbb564a284b8c71e431c4b8d965c93354d30bd9c6634b78d90768e3635710e5b5e62ccb8d90f50f20c6b12664f12946cae25b5351715941752aced17b396718f10e59c616a28cf12bc6c85f4d50b936465ce59650ba8b52ca689260c7b1a4886896a4846338c970c69ea3c42ea634f16a4cc8c6afa38c3b4718d9594c7564c1)
(k 8 11 0x25ce31e29a838c6c8f169cbe88c8c9514a10cb9ab324d98ed0f12a56703f8b538c6c8f10f12a5310ac9e22b27a8cb0c59c65f45f4fb17b18e63c2ba624f16ec6c9429a83d44398e5141429a855b1618b5ecb48c73edbb34c284cc97d0ab0ab31d970ab34c664d583597d2bc1acc73842ba639692fa3b9820a165cb49a5484f501223846b19c639260bf0d6338c70d09c21a119ce32acd362c0488c6f19a609718c694d3376182245ab316d29bb24c6718e05a96928a60d9725c65cc71ecfb5fcd5))))))))
(br 160
(br 131
(br 177
(k 9 14 0x12a1da1b2709721c26a8324e172c1da5d8d919f24e24e7b96a2b85a87a8ed0ed73cb70ba9da938d88dab1268c2ce49b2619559dcf05a895324a18ed67ce131c24c2dc1da374bb21c59ade0a114a7b91331c21259c7b98e0c88f731cef72c1eea287b9b231838459c5b8992d4950e11de7b926142768d95d4708939ee0be8ed31cef286e58ba926d19062c2354a18ef04ab226347b91331c5d4bc9912268d88496931ca28d959c364694790d523631ca53dc46c63836454af2d2a26f1858493bae1ded0b0637b5e0e12bc65c73da72ec2262ce5a8c93842ba5a9453b436432eae98d152514ed05b90964473ccf8e795eb386c8b744ce17ec7b0264b514a324f7226565cb5cc1aa6c89306a96ec4927054b1216a939da1425e42ec499720498d65a9aa7797e1ea0438772d4b918e29cc90638b93bc2d45c9ea0d51ea5a86a8b91426ca264a421c12a7b96ecb8960648b73dc28a5b9c25c81424a9c29482bcbc9220af564364a28489ee5b9426a8c617517e5c84a9aa0b72d45495907d1421ac4199f3dcc724cd3)
(k 9 13 0xa91da374ac94d5d417e1725f46a9eed392923647c5e439e5fb4a3361c2588d30932fd9f0699de375590a526a1aa3647d12a0bf6149aaf2362c289526ac785d8a50d9675a518526abc9427ba8aad96902d4d51b23d42e6306c4ac270ad20508ab12a5b9aa0d51726c8b53d40e4aea624b5212ea8cd97367ced08496e3b4be8c91563321262ad291a21262c2898c4a527b8156e2b26584792d4e157439eb982cd973645cc5ccdd0a516a336ce9b2938326cc8f20a92ea3cb2e079664baa4e7683565a8a97042ccbc9a56746ac5cdcf63c2bcaf18e3dcd512a15a558b52dc31c5f4e298f6bc558c297112a4a415664caf344cbb364985187938a584ed3854559c64c3dd610f7316ae8424ed1ba3d5591450b542456cbc9313bc6e8bc9311667b97e0e11da28abc82dd7521264ac20ab1bf60c284364b72faba9de0a136ac19753b4708584b51c21766a8d932e7babad787a842487324a28ae97528a2ed3504a4bf3bc1eeae9593d44b10928a6345157901aa509b25157964cc58c61612c47b86a8dd1eaac956698424b4ac2514ad87796d16634c3b4689a160c7240a32dc50b8a5f4ef1daba865cb31420224c965cb54c4f75740a5264ba9250ae9422fc599aa6c8c5a125155966d6f))
(br 141
(br 159
(k 8 12 0x1dacbb4a324c99560c91da1dcab0ab19224d9317517524d8b34c31a69871865ce118b30a7799216a14e518cd3b58305a96e03b96a334b738416a62469b322e4ed44c2d41de62cb696ad8aeaae816278889983384192c198b2ea77ad21223c4668c19753255d0f11b2b6a9a24e05e4d51dc53b9619a28ac992669860d852dcba99328a49cab0b50ee2f293b3618d12230aa299a19d2ea3c96a12616a508b3354d33b46c85e459a4e12a2ea614851aa699e2262322c18ce8ba98d1754c58509362c6357966c33acd98b0b52640f255893354d33bd59)
(br 147
(k 7 12 0x78aea1aa5d41a2cdb1aac818935250b5ec2828c5db0616abab160dd684166d785a9c65b82cc5d9a65e4306644ccaea1760b5754d1655af325611795656f1970bab2ea185385a4ae97514e6485a8cd3b5972ac18d2ad9106ab42acae60a91c6e48f13242f654b325a57503c56132eba97932258817c238b32accd1830cd1b2c8973092ad224a684d95e4f76bd63)
(br 119
(k 9 13 0x549a1584332b0b3e0cd07119b3458d56417a345a15857b02d5752dc30a4a8872ea1461f6c1975334ed17505aaeac598532466c5583dc912d27d9cf19a50d9517b614ba99210e2ea669dab0862cbc8bc9a2cd85e82d5892545d9a60a73c42eccd0559aa494913ed595bc62cb485d4b4a62d58bd8d1316c69970a28cd6443163184a956334316438cd24d751852ea2641e4d5564d316f0932dec58438f71752b23347b0b485da8a7b926d583dc930bab6e1eedd9972ad7b3ed4f0c1aba31e65c12a648a91a2ce98351464431ccd1ee0f757464428d830953dd451bc19560d5d0a697960c7ba8a4bb5e3060b51764a8ad0c6b3a31abc8fa19d2f2c18cf9b739e3d942a2ae610e25c28aac8c624cd356c07767c2facf9ee0e0a8abcab255863c5bd7d5d40fe1acab0ee28a14aba98325c5b96218325c2841bcb70cb5f42ea52b425582844aaf26845d8695bb294cb9267b8498bb335af0488a51724b84949760c15d3b58317d1925882dc4c97631d590c904492e244d50514ae96ef4825d895f4953dcab3ed63)
(k 9 15 0x70870b0a5b4624b68b715d19a70ac20cd8be2ccb75641b2c885c85c87b65c1225589732c2847d97317c2cc508598a12945c8a1132bc97b035492bd255b2ed785c4ab5ccd92dc2f2684ab1975cc2e6c48ce99524a5d5973c462419aba99565cdd2a41f65cc16a2545099224c5bbbe2385097d31e1263246b0b711c132a28b52cdaf05983547b1567d96e32a2d4a2992cb9c2b18548c1ae61b21722e26c8b32dc166789520a2942378b30574a28be508b32dce16bd5b0f11261e23b4a90f150c2d25d5972de21a5e5931912de65d7b0cbaeaa19560d11b2c88534a53dc3645a89744c2f6ba8cca2612a28cf105bd891755ecdd0ab14a65cd93dca90cb8768c95bc1a2bc8a1515910548ad16a49816ad294d31cc2af68985582d250b56498cc850a8a649ee7080c95bdbb3345846ec6c8c95bd7550daf03347b9262b219a76956bd82dec697b18e66a860c93340c96ad453dce1033465c873742ac4b8c728a76aea2d217565d930a5126bd9ee549f62120c912a2fa3b48765d752260d521c8980f27197d5d4898de169254a280d2a292e568853242ead597b376ac8c60a73c4142669133b4ab1932f612a1927681e5ab32e71aea0e35d4b48d95649334d4f))))
(br 146
(k 9 15 0x1615bc1e2bc82a4970a531cfb0528d1644644ac8d518c5e4cc8bf1b2c88cd6bc931565b85b87f10e145284bf15665855855b225e418e668dcaea2ac24c559762ea68b1aa1ac63323bc8c8ba8c59672a477ad2a786ad751931962e664c6595e788192d78ab5d4ed0ab28a5d46c860cab2bd590d7b162ec1e2599a20b48c92bcba8d13c56758419917e76aea0cb92a2c45f9c65a4b50639790a1156c69da668668bf36460c35ec69695d4364b48639696f45a855996b39e2b1a4e2c62c60cb5a4ab2c25a945018eb190624cb716f1eccd1610b3b125ccb70b19612dc659de2c60b75a4509de0a158cb3a4e66812a4881564892a5c57365c122ac8614cc99d244893bc0da2556749d453540cb59c65c77a9eb48b38ef51449cc78778528a949d7d0b53322a53558cf109305cace284b726a1e22c6c69750b3a4e46545049d4559ca789382accb3bc9aac6cc94a1630b718e2b255ade16e2ad452841a72de2dd8507d2cecc9065c820cb91aa2c6514970cc9352b2285631452b2b395665b2e6c9ee1a21b22e62fccd9d6093192c99e20cb5c4bc9753b52719b2e63ac336d297532e7696e1262d4528eb1aa8c865cf71913247685b98f034ac89bb2dde91dabc8664b71d63b5672fc1665b878999066b2e2fcb70658b72fca95e465c66478a4e1d65baceeb8648bf156145644b38d19672acb712764c0f132476956e7ae6b18c68356758758d92dd675143ac624b70a95b466ca298b3bd690529de14a63d6d19a78a9a0f159cb78c6a1a10d076946c5956ff8365191453bdd753d3f)
(br 161
(k 8 14 0x65afa18e2645a8cb5642dc6385b95632c2ac6645cb1a34cb51af0cb5f4f15d41325d47936431c5b8639aa6685ec2ac7685b8d56bc55b6a1710e3345915bcb5065d8d2d435eceaf678aea1e2354d90ba95a2e6524364ab354cd58c33eca8b78b915634c0e31de64ade5a8334ef2a57505caea1aa334790355a15d4d13c56106a9a60953557d0d56646645c8d53642c65a8578b32c632e3458d354f109517a3823822f5b52c25a9990bd92a2f4156ce9991a1584d13c57556527)
(br 166
(k 9 12 0xd521a7b81b2624b70e11e2649eeb389496121a1463545cccd8d92dc2dd893dc32c62ca333489975146354930d315e5d451878996648c590d2954f5a40e12bc698b747c3246683e8bf166434b73dc14a75864c336c98ca99b6acb72bce10b499236412a6a96e46428c5b8b3384f759c3446584a86c9a21b2c992616728cd93265a57b232528688c28d1694bd861468af6464a30c995e65992a7a8a0c914a36455878975156549960a292a708d906592e2fc254fb3540cb17e6ab1a324548d92acb70cb16e24c1ee334c796ec69833bd6317306cae63d838cbf1a6f1870b361c60b39c2c9a8a0ab17e66d4528c788e799b17e34d8f24c2ea1d728c56a8a8c86cada0d932c2ac71946778f12942526d5671752a43166a84a9a62ace11de3ad2933433428c7b8669752cec58bf34e6a9b23221ab3ac7b875b4a37a66c214a10852ace159d452dc514548d90e11de2ac19a70a52434718f61c6054ace8ca8a0cd14e70a52518948b39e23644654532c3646685d5691691d666a5238c868cd8cd98b2e663d951a33363b8645bf1935e4ab514b73253f)
(br 176
(k 9 14 0x84b3e8f85d9ee5146bcbc94553c1625785d57b28a548a29c214556410aba87196a1eea28ab3252759c5ec3c5350344f11c6d0832a7896abca4e3bd6301995cd451450a296ad79736ad6738459c15a5385d49515ad78bf0a292a2d5671e42d4254356b38f22d545344e30559ab0a2b2256418e44899156baade7d830ad5a8a5a5793bc05d8b51561ab2bc5dae66d54559ce11da5d51f0cd2d23ec2cc1663bd452ba3349516a709ee5b8668ed1af3dc7783122e57b3dc70ace2f617270832ac7926066b7669b425e54f5a45a42d2718ae9c23c47902d55d2d2709762ba3c4d149c5e42dd1f18f2f27b83b41c6cca6a438c9b1e306bca9e0b7166bd8cc8708f2615190bb1665b9590f63ae6bc936acc182f66acb36bda149d675145647693513519a2dcba8d33bc5d41c69a98f0559c65bb160cd2fc19a5b9356bcb349c5e48681225596e7d9eeb78be8d30b52dc2dc2f85bacebd81965bb5e16a2bc5b8cb17c5fa6a2f218e0f7244244ab2dcfb3bc64c6885f42f8b719638daf1f41e22d466b5e2fcb306397b6ac31da159d2758cd5)
(k 9 13 0x3dd8f15a365972320d596e67ce799363c59a4e0f73645196e3b5851093123656d05b99b36416a365b162c3656d4fc17e5ed093320a3424c48b519b364212e0af65baceae87d8d116662c21c3bccd0ab2dc66cb31452842dc34c5b8ab7fc2dd9b62c15d17a6996a3656d4fd5907196a5146c85eccbb5e212334fb3dc2d25ed991a15f42d5b549c0b538cb70beb26172284c485f9b25b9ee17231236ab88d116e5a8718b317e5c463463b3284a4e2fa1b2284334fb2dcef645630c58bf15677877a321de6947ab4e1691562d25b49334d930699674fc5b5696ed4f05f8d95b42ac78b0a1c60851b2cdb0a2ac3265586c8f166d9756466c1ee664b51b23acb71890ed424cca4e2f61da3dcbd96e0f1152d58ab056bae2ad9318f0a93259b49d4559c0559b27b832425cb91993547184b956d79de1560e3156da97d2d52764402acd92ddaf3dc38c788bf15693aceb188f8514a15ec27e989de2f664cab2ce1c65f4152c9ace47c9897e071b569a9190f15a5af53ccb)))))))
(br 125
(br 167
(br 141
(k 9 14 0x2ed571931a2ba863d8d3320f3b7671c68b1abd8cc9b51a2635755646a47c8304baaf6ac8baade17b3246ccbdab2aea62514242a18908c4a621aa1928aa9abd8bd99321cc786495e5bcb506895e9083d98e31a5bc2f698b2e16a484bb34c2de988d10d1534ef5d4142778e11a21925ecc98cb9a1192344ef064b66342325932f669aeaa2b221b5242057b766fcab5ec126e59bb55d591ab0508e3304294f11992e22badd96aac82e2bd8a55d4a9374324126428972e4ef093384f71572846e8ad62c5d456b561ba578508c115a374a50d30ad38c5484c8a512e77972908ac8ba9922942b22a4ab15e46814a3b976448ae95721c0ce3dcab8c61755ecab9521822b47724ccd4c44846087b921264668909920639c634462b5618b28431478b763458d5654d06a9990a5342bc9ee2f206495ad0aba0c91973b4324a5322568c559415a534dd1dab8a42a2b4a29a10e3763125b4c990e2c4dd0a68c914d6ec9504998f6ac24d9332e439a60dd92a5588701565297d6ec9510e4b9573bd751950a5694654dd08712669810a4a9922d4ef08731a5942bcc514a09718e529dea6a420932da21cc984f85c92e2bdb31751aa789a61922f45a82c45e8a518ac6a9a77ab212e12e5581aa4987b6ac77c24c3db560e22b43d8d492ef3b6612ec99de1890dd192ba8e2304569521522d4e13dd69)
(k 9 12 0x908499a61a55642f2c9a8a5bcab851462b4a90b321c63386e92e498c71972ac5f4b09451912c290b2628a1da90ade03d98e24cd1176abaea2f65bc2eab796148435e1215c5975ec6f4644beb322fabab26a286ecbd8638ed1dec5aea0ef2f617231cd32ead2a4221a3786724c43849af664cf755c2f62d2325613dc3bc3bca531c8688c835ac9b66b483dcef2942ac1a27095e1de638d332545064ce12f650caf18e06724c649a671a9a568694ba95750c5f424c4b8d114aa686389717509769418eac9614557b2dea19c62f62aea686955919aa19e26085d45d4c6ab2ab8b097529a5e5450b094d5ecb78a197f2ea53545644564326a684ba86bd8cc8c4849ab2a683c5592ea9aaae0ef0a134d59056aea1b5564baaae9aaba5bc2e2bf859d9950caba8ad2809750d7b2de8a8c99790d15fcbaaba182424352694ccab2498ac9a22b22b25d47b9265daae2ae5d5455f4097685933565e4bf062cd0926d59eebf9750ef12a16116131a4997d6ecf714a0d0926c9834d9317d356dd9795fdad52435a1eed5afe31ac98c99761567b9753147798962ca2b262ea6ad7f2942ae4b8bb0c10cd3dc931932ae52b1e0314c4b66c5b560c562d8d5654d5a4d5))
(br 171
(br 166
(k 7 12 0x236909756043bcb49192942eac583c58b236c78868f1324159242635a518d5a58b1a50f169d737ec631a50ba9de3023446096ed18a2b265cc7b0668f11a3326ac989355a521ada82b2d199334cbaa8a0e10a53dcd50c14345a4ac9793c58b0c69212cac596946c9304b8c73bc5d4a2a3e1ee34c2dd4518218286812e77b1e8daca2363c4c08d1169294eb98f06a8c110ac28e7b1634d596359b)
(br 154
(k 7 12 0x604c91aa24a354f15d4514789ee08ab4e30a605451e21a642478b6a6643c5a15657306a58b594d081aacc878b42434b2aea5f85a86e8b951431c32476a8a5b8f124a0b924c59817ec59265d8cc94a6aab23765ecd1849afe106324b715a3c44398972c6a83bcd5152624868684d53c49362cf769434c528bb06995a3544997e1e2312528325612ecc0aea1e216a684ad0639de5b8d53dd7d)
(k 9 16 0xed1a63020913bc7b14a0b3564212778a51a690b365b858cef1c21762945f8778e13359f16d33e6643048497b5f48c86088716642421cd366d5902dc9517d24cbb3dcd502d5810d11f28aac2182a480930b96951b15a305654c422a31ec0b360c7acac08f15f5610c69aaa482ecd517d5859f3342d4be8c92320b70a70788dd46c930c7604cd09715a67c8766c342ea99533e63d7d5840a93e4dd1713323e4d099a16546c868f11a16059b4c57506999b0f6638c797f31aba8638b90c72dc14a2ecbeaea07b29c5d8b760429c5b8538f677a361766a99a2365d42e463b1a2fe7598217d5d42545ea3630515175332694bd82365d4698876759b0e597b6a57d0b52f6d2b1a31a6941a28d96abc9e2ac867429468932bc9751822eab094901751e5b531c788ba96d46cbeb42cd87c979332189182528b95c46857506098e66416abca360b55e4f1565a5485430830d51e42ec1dcad34c5fc50cd1b025845f4d0af28d877824cef2b4464699aa5f816536a64a86cd82dc12a21ca916a758d319a648d51668caea03daf2778bca860d1674684d51324943543dac62865ccbd98b0498f2126669de8d82dc6a932604538b72d42656572c2f6388bf24cd36943446a8d32ea8c8c98d30d30dfae662ccc96a595a506aa125d5191bf2fe67c332df97f33e5297550cbdafa2360cd1a65b85b8972d424cbf05b9a646da51c41a66a8d2a3619a5b9661750bf3acb724a46cc914319f4645b90ecdab20d095a3265b9de5ec74cce9af2fe15a5297550c0ee46c5baf6010e6e9522dc5c8a546da150d9b01a35e4b7764ed0b73bc172324ad0ad2dcd318b2ca346bc84497b2ca0d168cc5af2768bd9ba8db4a9082cc5c8b5384316499de1c25f4528bf0933bcad0a534212677a4a02b44a926699766a85e42fd596944a85fcb98c66045d9c231668c1a52ed8b3464987b3bcb73dd45)))
(br 123
(k 9 15 0x91334648244c51122e4568b38e27082d477c971913bc0836cccb8ef645a758c1de315591260bf2f63c8bdad25b9355845c4708d298a0962fa2dc2dc576cc0c61e4ef17d3bc9119a4d46b0628b725cae97319cab0ad0bea6a65cab0ad2dc7b58d7f3541722842b24a5852442d2b182e5672c652b2e12e244c53542444a9cf14a0912dda50418449aa0b49064499a5b84bafeb19de928324c50ac8a52ac0c6508b90be254b72f66a82f2584c8bbe214a11222cc4c8956bc18c4a96965cb70cd142254598558b718cc92fa7082e43245a86490a1722243c8be94a6a8d61590f2488c91c23795677a360a51452ea5743565e5b35a4514ae90a04a922b4b125b9aa3c40c92b4214b7514e11452526bc3845ba3631217e94b7618e6042942dcc76257f0608f162418a6a8f1565670970354b72ce4b8b36cc384c48c92b255ae60e14a43bc708d31822f6668b29152dcc90d316e3bd596440e11deef96164c0a52acd51c23bc69afe0ab3bc70a362c212a0916cd8d094961305891a66a84a9c25bad2b1a9a28a34228a2d4b72acb483bcb7182312b982fcb704496eb4adeb08c696953549)
(k 9 16 0xf2338b98ad10e579c218a16a25d19199212bf88caea6a8314708b75145140956ad452dcaf2ba5d460a9a0e11910c8b26b0816e66956bf9aaa283145ba8a2ac6a855812a578cd2dd453854d58c1192f65bac217e5d525066ab211256448466a125ba9246c19a5fcd50d51561925a5210b70d50952dcc7236668c78284559aa295590c92b2c19e2a6818cbf10625c43820c438ab32419ab49592dd4d0970ad14a64c25cb720cbf82543c8b731c5a8972acd50830564b514a4b8a917629831cab12ebf85d48717e5645596e9286686892e2dc1b360d69067cbb1c425c244c7355591793229095621d1b5156316f2421a548419d694d5515590d52de049ab26aa8a16121c5c85f5612b52134c043b3e8a8c09452de66816ab7b22514bea42b085bc5bd91335650970c898ec986392173c21c494c767c1652d4ab19f12e49af60971c4649a333a33e64c68af23320c92f255b2610e5e59f5cc39a3c89710e638d319a2d4b2b461aabc8908529a2ceb4a16a1a248b22a2ab28d8948948cd06497233e5141ec6498e438538a9335a10cd37664cd1adeb08c98be8cd1a52fec998e1cb63c648264b50c93962aca95f4d2829dcb3356f5944542e5211652d431cbd8b52cad2816e418ab0f6264bfb265ec2423c5b519a2d4c6b3e17f76c975f5595d4083294c797525c1e24b83c4972de4181a56ed6f1dc3c4972ec6306318e09718cbb03545ba8a0d515ccf9e24b81e49916e2b42b46686663906d98c48ccb221755f45f464b225881a52fa6a98ea28254990be98e6a9e2097122388991725d43544c87916e5296aac82b45b94a1452b45b8995f5212ad6350cef))))
(br 140
(br 161
(k 9 16 0x326ca965068868b3e579751d6ac8b08264569566996709735e35ab0af63225d56f53c1791a23ca8a0b734c0f129cd32e6bc94f24a6685b85cc639d61a51a2d198d29e78982ac81d67cb5e2b447c3ac7ca5208747d9b2de4187a9a60949452de5390612e2d5b134414e68cc58c797f3163649702d46c92e358a3196d79d61a13446bd353c5250c598f3c43d4528684f1344970930cb25daf1a6a7aeaab8ba8ba825d75304e31b215a332518d098f5d42e666d790a36747115a689251aa1e266c63c64b2aba8cd979034579385732bd671793020f14957555d4519f5240cd19f31ea2b2a5386999f18f18f5957503e5af5d4b3b021a6d19792d561033eba94549469869af271849468aea75832e5a865b3634da309919662469af278ab293832a5e41c53259503c4a571464af2b9853cc90ccb360d96e46e57364d7975d6717919b3346646998b336baaaea286a8f10bca8a5d4d298d17966d675344a45c8d51561062acf10f10975141c6a29751823c4ab33668833ac08d52d41cb2acd11f23ad4502e96a2f433e24cb535433634c3cb4a514993c5790f11566354f5653f)
(br 166
(k 9 15 0x3c52503566a8ab1e42ac6a8c11e252b161821aac7ac2a783365b9ee0eb47d291c63c41b23c4f759c18264d8b03d462982698648d16bcc71e2a7aba05e4b75743c5253dc6886895d47c3446ac579460d12bce10deaba494f759c0ad3846a8d96b46882fc951523345a4c88d12f2bf85d4ab1a6c99263260f71b2d6b225e4689921750a31967bb221ee0da2a4b15a4a553d4502dd692a4668c1066a4a294d90a79de0cd1462fd4f36453cc13542f4588d10c69a22d2ae9820bf1a653969334e31590c119aba8335950f733a644d28b72f4e099a04999a7795292ad219b2e6518b71792d2928336c292a314719751ee60859c6696e56425430a62d59126629d648aba948b897518b5a419a2fd251693549306c8d135453c68982528688eb1aa32d593c4326eb8c98c999237a5bae616ecd853c68b7a24a53c2446c9a2ebb2230a1922dc2dd735e55d14f1aa15a35649a4a24a5cc7c8e30a9294cb03847c926e29461f22a46c87ca4a31666d5d2dd6915d1ab18a354c9828c91344ae9260b7344ae8f2aca8a9f8598acb3634c169594f719a5d45658d62c5d45d4a51a2da84947099a344609aa052af2da8345792eac59e218d19a789690c6b3e33e3c4ac98219a3c4f7494ba8608ba9e2688ac8628d48f7494cd2ea173254564c530478aba948ae8384689922946cc295af2e67baf218d57492868d8512a1a6b98d15e55951557)
(br 159
(k 9 15 0x185694306eb99b1b2bcacea2862cddad23d54906f4f167c2f26690963412abc99b514425695641a2ac8316b4ab259d4f15d0b52ba53d5932d75062cf50b72b2c685d4b72b2daaba16a67c1792d4ef564d504b8b305fa12668b505f94f1a229dc90cdb4e3b98232d593c42d26256d1991f2ba815a5aad256579075aea2b2789a23360e12d466b4a18b66d75575291a33663264b8d198b07cb164988494f6ccbf0bc9752b453cd534c68c5f9b31a33167b83558b18b5e55969434433aac985424aeb360bc94acfae6a2aae1a52fc664b798b0f11aa336c58314d997e66c634d2ae60519de2cd9b62d2955d6903345fb4aff8788ba8bf2d4669e23acb3a52cd855816a4c9e2cdb8a1672f22fcf10eb4a5d70059d8b2ccf72b469364624b90cd0628a12fceb4a42fce32dc05099a2d4eb4a4558e31b264aba17f1975d4c8ad20bcafe28cf709960c05995a6c9ee5b8e299936264aba1a128459828d7317f66c5f9d635414a24cd53c5670bc9e23bc614c58614a13162cd9b5d40bf5e4d09e22f2684d93dd5751525)
(k 9 15 0x41814add9ee55a4a1af2fa584cb02445a9567786ed8d0f73ae376d7b2e78a4aae88482e2d797d2ea564b994278860825d5d0aeb4a5d4d30364d4aba7b9756bcc715d2ea78824d752126a8f229e18b1425f4d7a9e0778b36bcc7495750342d48a15d4694ba982a78342d7aea929e219d316ba8de9652fa1422cc5c8d50a13c5756bcb9a12528585af2fa1616bcbe860ae678b02ab8cd834d7956c34cef1791ad5a54f0285091a253c3751f56c15b344ef0ac9a2424b329e0c8b2a53d672b25bd8f3557514f23e2cc1de5e4b50d79ee66d5d0ad2ba18a2ccf71deb78718a7070b56ae9092f2b396e1de2dcca82bc788a312eb3a120ef24c9a86b5932cec7a9e5e4d5584354334708bc9aa698528d11a31792c2d999b2fd090a119a3e40ce996beb626883bcb72fa848d09991f2a7aea33634c3443aca518a1de5b8dd0beb0a344d5425590b514a181252294b528462812a314a1166ae9730a516a6c85a85a8951f4ef2dc684b09791a12f25289a8d799b574b997912a2ba63b021c29495a7baae0569923345a8e318f3c5750ab1af56c5985cd673c4af06886685a8d919ac785087d325753ac1a15e4a51851a214a6898512ad799b2cd753c5570b38af2ea78a9e18b1915bc62c64aaeeb8316344c955daf0c92f20b12ea56557294688b49612b2344b5424ef01eca12b45b815ab385289155c08355cb394ac288a2f26055d3640aeaae5a92618155cb31060c799a2d4a11663d84a94632cf118a7ba4aa286040b3181325952d54511f1ee3bc71aba24e0ef2dd5d07796e565095bc18a658b481ded6b26a29aaa7ac20d534c848d08628c71aa6080cd324708f52b55d1aa6980a566dbb166638d54259f0314639d6354c10ef1ba35509564324598aeb020b734c365af04d5092bad7b02638ae8f54a4f755d49))))
(br 120
(br 185
(k 9 13 0x1e4b186a8c11922e284818d58d71424b16cc1812bada9821826641e4b19da425a15640cf94e769795641bd6d467da55e55958cef2ce1d5604605790b1af2b0a4e1b52f22e25e468b4a6655955d4308db025a41252958d58c46c6cca51791a2acaae59c1a63255d02cd891de52a4a7ba9a17d0699da2e234579564b382c22ad7949ca350c58c93821c55ac67789397d3dccb0192418ab0b132d6318f146294f73bc5f45282a468992294af49d2504a8ed1a2b18acaae19158d595fca18be98533adf9795655707d3dcd307695d564aba6a162097156b197d494294d10438294ac92e21c83156b196a77855ca18b3564b4a4e6aa8a28a2f2a68ca85e54314358cabaf212ab4a4aa296d11b0ef4955d0cd24a59c5b5ab3065e54d32433eab850cab969354604c9850d792e2b18c0aae5a5255142640836cd634942fcd15342f249419aa1ac6a2858d251a2a69565280daaf232e64d7150d672aea296d055ccd34d5d3b53f)
(br 205
(k 9 13 0x7b9ee29d8b1a6654bd96d07b8d32b2c5b1a31e3bc69ab6ab9670b08bc95946cef2ce0c11b2cb82f6bab4265cd1014e42b1a8d8d35e430429d750a746ced49c302498d282853119aba91b4a42eaeaab25f5a1252634d10d11a531a8d85aa42054b4268850ab214294aea2ea129284d534ced0cc9a15d52555d4317b1aa06997567d5950c17d6c4d136a3aa335a309519aea8c7ae294a4aa1aea0b319d12a949aa29cd355c34cf702b659cc932d75068d7555cbc8ba85e44a93269ab2a18549691920a55e45e5672d27ba4a93a8a34e092b16b489291b2ea19a2f26583ea4a648439792365a8ab2f22852524d5d09716a2ac2d462d5d2f26a84b8b50872f2498439968dab224a334196e994215962c56465942c183255d2b2bca9a778324b88bcb269282d46142d57929d1b56527053aae1852eaac8bca9a21aaea3614556424c1562cd8b2f2acaba17957417e508ab564ed354d305c5755142e22e2768c999f5e54559c182ab8d90ce9756d45d455b2e5a81aacfb4a1a2a2af21a71712d5a51793b26d5451b523667d753b55950d3f)
(br 200
(k 9 13 0x26a3bcb496312726a3bd610d31de3263bc68ac659cef1665e4698a112a8f8ef58cb3afe1a224ec98cd2ce3bd61354324c783dd833162eac9ace17914a32414265b5eb19de92818d6bd251a21a2ad9dea68b788dab216134492b5e34c0ed3257537e5e4342354d1584324b18d29453325e5d70a290a156156539da69ab2938604ccab20d3565450ed06a9a636a354ab5642ac344769aa31a6b43444aafa64c995156347d431430f71a6a68a69615d431aa6ad216132c56c56d79316778584d364c2ea59cc999614a32cc98d31a2a68578d91c95d5435ed451352f662424a9a98962cbc9310d32ea3325b40c6d78eb956baa42a1ade0d0aeab08c69795345ecb49af0a197b5bcb49561752d24a83c96932e429a698a36a78ac8528b1ab214e2c692852a9e31a862b2938564cb24e1632da5d4a69967797e15924c1ec598ae5bc514344a7ab25348d14f2ce068a8abcab24b8ac94d2ac2864c4a697953c132a1850ca119a1a2c99aa12e8dab27781431b2bcb2632d450b534634628abca86aca4eeb80284d512aa191b564a6932bc8564d50c929a5651b1753054f34d3f)
(k 9 15 0xf76946ccd3054aea658cb86497b6bc5d45d4c694a564ab175175564d346c2da9295d2f231649432ac5b1a1ee46d7955c366bc869b56152fd98b5d4bc8d51751aaac8ab0cb2f26497616d6acbc94aa7a9a29e050a9e2d428c7d3bc939aa0c95d42c6bf9de17528d2749408717e564b53bcbd84952759c0f724acb96763c64a9e65a8a0928cb2a41967b8ba94d1831ee9295249cab7fc18232cb3a9e2ce5fc65a4a24a0f62ad4f65c3342aca10509aa5d425c5599232eac9960b1284658ae9575e52509899d25d1b3bc93bae1a12baab84a8cd1422de65cbca9e6a832ea7aea5651b34d3f02546aaeaae8ad86857533ed49c904a97b052b5ead98b5d432c2a4ae909284599eec498155c1ee5640ac8fa5d88714a5a8cd3bc2d41ba32daf16f2ad752a4192ba95934d1b4c45648485f9793dc152344564b56757502ccd31a2bc82f2674bb34d592ea5a42b25e5b33825a4cb8bc8d12b2779355fcd50cf8bcac65d416a3e8a507b1aa509ee7783dd792ae5a527495450ce897312b19612ea0bd9cb3b5592c29388da9e24a14632d890dda9e9887694f0769a329ebab42b0855d812c636255cb3a52a2b5e28a0a90a96857558409116a2ed9f58c1793b5592c29385e5593bc46d4f2ac564b09451b1312d197967c5e5572ce49d63068b622b22b2938ef2c2d186255753c92aea41823eb09295d423e32c93ac6bc85d5454941612b2ba97955ca2a9e4bbae0831ea354b093204c8d549c60ab25840508ee49af6ab9da161262ba95953cd350d7d))))
(br 180
(br 159
(k 9 16 0x6692514a0b51465b9c63060ee1bc5b87d14ea69c20ae1255149485aa367786083e96a7185b92701f5455341522d4954941252a45a92a8d9de24a534779c614f12a1f54d384ab0b529a0ab32c518c89672dd252ae41bae23649c32ceb0a298b066aba68ca75342d51b38432c5c866855ccd495292de24a5e45d4ac96a3651b3bd9b0709a51793bd4505b8cb146a2833e549c29494e316ab84a45fd453bc32cb399125275a4a0628b52c4ef22614644ce146d7314f0a796a0931791dc518972d43045189112e849c65b86c862cb71465a9debf9aa1de17915d2f237b163143165a9de6a83785b4629822e65b9d60b729c314b2a1277a5204996e6a8608b72ba0d916a5bab275a1aab83bd450a29d638c182244eb314366a29deae8778c1842b6616e8683159b16e949d615d2dce329d4d0cd0a916e8696f28a14a24412a12a488de5b89324e6a8f90b724e71816e644a12f21bd16acf86716e62a5215763c314ab94a0c65ba1a18331432c5ba4ea29d63ee1aa2f425cc932c5157f02ad7928c6b05b8c1996a284a8bd0a335428ccd4a4a10ab0518933345ba5216ea298a77a4a5f832d752ae2ca8d85154d0a69928d95718f2d5950cbb461aa2268db66356236cb83541dd1b2ac718836cdd70c5945534ab8d52fd4f0bf9aa46d093745642dcbc8d998b19921acb844c7b9492dd795745e4c5a9ebf838c70aca62c2ca5e4ad51410d2b5a53123645146caf21ee3d462ce3574b75342b4ba9590ac9ea60829cb70ac9ea60b1619f5e4628b31790378b55655d29ec59aa1792d462d4f1c28682dc6094e1753d4354e12d52955c53462d4516e3645146caf256455c16e1dcb69c63bd592d416a38c5396e1422da62ce35655d0ab10e1912c48981c4ef1c6acb6662d4f46cd3)
(br 164
(k 8 11 0x514b094d6543bc2fd452dc648c741cb096a0498698b5384d50ce8dd3dc354bf5150719d1aa314bf182335a106291f2fcb7585090dd9aa3247785f8aea4e3bcb768cd79bb0dd5b4bd8bc9791aa5a86aa12ceafa06f31a7b87797e5b83059b1a60ef2d458477aba5599283ade17e0f719a4849334c23e65834c77b16242629aab08c9890828c609927bb16a6a9e24e384628a519918235e7b9922423dc5b8be96f604d30b69a61de5281ee698fa0de166708b72d4bb35557)
(k 9 15 0x6086998e435570e108709518a909a607b9c210a7795612a1f4bab5e0cbaf62add706346f3dcbab5e6e85d48a885182719a63484b8384c76bc2ac2ac658970eed79ba04b8c51c4ef34dbb46c1632ac868645292c2838ef10d0cd97334d29236abb2a0ef31c8683bc70aca65462a520d5242564594c762c8d8708a74a4d310d0eb1ee9497e0af1821c27b992b3aba0eb1de9490d1c6075a5243557325251751ee46c15231662b662c2bdbae1570e328c6ab16312b085d43dc4bb1e295ab46daf1751ee2f21791bc3eb5e8d892ac21c63642b4e1434c907b9aa0c15fca71c60d53dc718ef58429471a1a5f8324ab18e22a32462ac21c28684b8950672ae3646ac334c896d5e47924c3126945598d62d593542ec638e32c21c6869823127041de4bb6612e12e2bcad08692e5e4951bc3746c85090d18a909261756ac435652f21c2dd8c53241de38c53b1643462ab20aca1a5e462b56b6a3669a9ea685282acd316e314d52c20da5d42dcbdac246cb50314d52dd250558bb32e5ba36ce8cfaf224a32c424bc9255fc32e9297946daf0a11252ea5b884b2624a5e57f2fc699de2c25351f06c96e18a778644932f2166284628ef0a714270a1205887c8fa41b660fa31c932d4d303e58f2fa654b5171424dd41c18b0bf68cc996e9382f219b2dda53dcbf4941ee3bda5066d8f2d4849593745e4c89611911ee378c9ab269a0eb786bce310917b3266ad5d2e6708ba9091ee6581c27babaa6865ceb4943dc1252fe7b86ca0e5bb4a20e64cba8b50d537e7ba4e5f8152cea0e58432ca71610126ceb2e708c541cbaa126eace07ba9a5d471af631415e18a7ba9a0a13dd1b38432c62d1b3bc2ce314d51953223567ba9a0714f75eccbb5e43462a365d4dd02ac498a35fc659de64cbf1ad3263dc2ea2fc7b926322c99aa12e21c09763c64b2e1c163c38cc96ac192508876857546cd353d45)))
(br 185
(br 110
(k 8 14 0x27e306644ac830258ca141c5655720c8691f51450ca2855d452c22ae67d495f441caba6a0f65c5432c2b399130616750c2bd612ae648c1a6a14329a6993f2ac093ac2a29928d94eca8a18aca922c28a850c9f95646cd90b395950c59cc897d29215728cb399270a8a6889f90d0b195732260cb097e286585670439a6083976b1ac21631a64899935559514ed02cc3dcacac66aa921591aa2e255cf72c262856d91057a0eb38bf9072ae2ccf738456441cb09573dcd351509)
(br 105
(k 9 17 0x5a8f73541de6a877a0ea28ae9494fc14560434a3bd454a55927eab834a77ab21573bc7a96a2c6644ab88686a8b7515593b543073d5d1352b2b19aa03dcb5212bf9aa0a12dc3dd0914e83a8a4fc514ae90955c58c9f8236c68f52dc64b9eae883863cbea0ea2869d5d535630c7a9a9fb5a0285632c229d0729a46d4514d4fd912ae1b21073bd4530228a55c514f742441c37e6aaae46d5d565fb18c41c20e5fcf734e2845a9aa0b70f75fcd50b099d20c39e65c5719f6c4b09a75e43bc2dc599ee84a0ea283557f16ea686754533262c5f42f2da8f54a43846a9bf08d99a768c95143bc768709629a94d67c20e3b5450a2af20d53dc7aaba3b4bb05e4b751433ea2a36c08424ef0d50d5332a28c13b47aa52acaae2ca08d8d5335573b4a685b8226708f72dd4d0768c9332cfaae2263251b5753f6cc20e5fc1aa5ba9aae83557f0f75341912dce106f10e7ba0ea281ea948c918d0bf3b464a8a5359f0166a29da3dc7a9a54a4a69a1565570ab8b7192668236acb021c2a2af217914e2cd450ab8b71aaa299a76a862f2434a1838477b228d819a76b3eab85b8cfaae1574a4bc8a296ea68768264ed44d1b5753f66c1deb081b2bf9aaa281922dc599ee3bd5d53458c19a5ba9a077b22b283b5131deaea369f85a86494d14531abc9de2c62c65382dcb55e4584ed33424ea288a86cb021da3bd455e55950cab)
(k 9 15 0x1b23ad63070a364347baae1d60cd46c8684aa52584e10cd3bd5d5343847b8332ca99a3055707bb2a1ee5a8c15741ee3bd612ad490b099a0cd6648aab216a494758156aca36434d90b94556316121a33e305571951613b459c669561da86ac62b28db02a18146708bc9b2a6943143664664b90ae9da2ae70a1a0b2957664cd1432ae59d811570629d659d2557529036599644c182d477b06ae95746d3f08d94d2ae5e4a70fa4942f28d9573dc16ea69431b510a1a257af2b385a8b38cd1672dc795841a2ad95d46d2715d16517959d431912f26054d4fc2b453aae0568c55754d2360c516a318b32dcf73842c6a1859d79179574604bca9a5fc6445e56750d3f14316524a9fa4e17e1466651f05f8ee6fc21251a3ed398b55ceb0302ac8c1ab68da4e2ca0715815e56750c0cd59d794953f05e51b2866685e484bb2604cc8bc9995855955ced13f2f22ac7b829ccd50c67d5714314d2b6585910bc85a9bd6755729a0f2425615642f2a69573dcb70bf19f16abc8bc9573229f9610bc90616e5d8ab58d251912b23dc27c3dc636cc67c4bb062ba0bca86314795641f4b10b53dcab18305e4c09912b23e92a5d8d90bc9af2845e45b8cf97929d433347b46c2d42b42ae21d09284bf15d1522ec2ac5b8872d4b102ac851f48480fa4b8ab2dcb53dccb3bd45)))
(br 105
(br 161
(k 8 12 0x4a5450cdb024a5570baa5231e55ccfb02b0859458ccdb3e1deaca8a12233ea2855ca28f24a4ef0ad38ccd07799a1ea4ca42bc8b28b19ea302c89755945d449ac6838aca4e16f5d4264664d5302ac9610cd2b22b224cbb594ef00e277ab2a28ab9632c2176778e333455cb087aac690af228a179242a28778ad525572da0cfb6ac085d929484baac2ca96a175564564548cd58c594604baab22425682d5750baac2909321222d46685d5591e4d53bc59464cdd979514908f21325d8c109310e2ea4c8c165c65ccd82659768d815652718d32a2c24a8b088d8b32dc524c11aa6681422b4c90daac25d4954a5211750c10ee4a96e2cc53a5217629cb70b5264628c14a49330231acdab2ab9da1ad1764c8d50ba932354ab564b0af618d564b08634334ab56419aea97b5857546c65c5d49a956b78ba866877aea5daae5154f)
(k 9 14 0x5fb26c4979574b79aa2ea0d553c3555d2ec6085d4ae976c4909302ab8182bdab22f61a5634bdab2ae8bd8cd0b538c3e4dd5d53104a8995745d4ed1a10bb5e4c08ca8cf9de3847b98f5e5b33829495a0849ee3bd6310956ca7865d592f21c22b25e45a9de1563e8c542417e4baf27bac653d7f1a117f56407d3dc76af2564bb55cd50508ab4240bcaba3e9420da21c9912a6a8ca9f22ba3027b85e5572c6cf8212c7ac60932d44d4cb97b4255b644e108d12a24cac841841887179564a73340fa3c8bc96a6a9de838c88242565c134ac589098b2fe53db31855ed570baaae49c16ee09970b549c1bf2bd0729ebd85a90972c630508be32e53c93bb60c519a3545a9ded58669212b2bd926ada36a285e55d1790ef1eeaeab60953847a8cd121090a4e6385fa52568ae8ed252608ac8498b31bc5646688753c2540de3b5af1591eea799f6cc499766aaae24212149cbdaba1aaa78574caa522ba6aaaeb08156dd8b31aa8486a8f55e4354608e12f664cc4aba19a0872646a96a0e11ea355b35e431c6aa120c91c2334608d5704c485659b376bdabaab8514908a2921312bc96a0cdaf2568708c919a508c1574354498ef4255b41d49))
(k 8 14 0x5d4c498155c0bda3654aea9895916102b5953355705edbb5bc24e314d555d090a920e1da6aa42a48548564524e134a65c9a94f5fcd50bfab21c249d9f15917e4b849cc72b4384d555c159212ad87b97555d9b0c89c241849c9a97e212525d709a90656455b963582ea66ddb59c6bcbf98555c2fd6367c05497b59d9960424243a922f615b2c6c89c28495a83870855d7b4842ea6447bab6c0a36a2858c6712e0b0959152d1aea838baa4e034515152ba94528d4f14633456899514638b294f2b23c8d5564b386a97616a6696f12731d630344c70ed2ed211593123e4b519aba853c5bc51466a9eba96319c29eb09452428d95616155c58cb09576542b2bd85a8a95d4a2a9e4bbae1315d4b09490a296158cb2b462c22ce5bcb1957514a49a22c62c2625753b45d41f22ae64aeab094553daf15917b68c585951453925847c8d1ab2346655991e4594b09592bc41c5849089755d1b66d43)))))))))
(br 148
(br 159
(br 134
(k 8 13 0xa1ace157334e10b5070ace769a63ac2942accd16e19a708f70608cd12e5b85b85ba122a4669c60c4a1214e6696e049a4a29ccd314e5157046ada314c116d0fe658408cb06f16a319732dceb2fc0ad3946096e1573342ae50ccd15e7285b9c25386695910e0d5334e30af394b534d690469d61766a87583224c8871427596950ca90eb084ada6a814a355b35a4b095950cb50b91c63b457419cbf162759827d83556d262125182b68d333405690eaba620b49612dc55c5b926b488331525334e51da0a13345f8cb14a2341965f8cd19155ca909919a0af19c3b98232cc51250bf2b2658cb8571dcb73ac15d2b4688cb3942b26a8b7334e143c34c2dc75aba1d6928112b49aa15d2dda5037666ad22d4c496e1da3346aada8481525fb121962dc29ccd5b4eb05cccd2ce5b8cb385610b705b967394e153541)
(br 146
(br 117
(k 9 17 0x1928c99766c232d89975cc584bf8b732e87818a7695d72c16eb9b6611932c51b360a9142658a317355d9f014eb490ad98a69632841decd85b8ef2f4b6af20ce7db225f8cb9911191e2a18b68a92323460a54646b2c6bc828d6d232508b498a5f855cbf97e17e1061ecc53c4a08528539461791426498f1ed1966c3323166cda51262fccbad263424d5d6ec6ed9107732ecfada16a2e4584c10bf28d190bf2dc214518b73150f1630c08648b7574b2b962bacb9636b439e55d7933a50cc5b22b999a1de65c5a48ca8631419155ca12c6314bf0538bf0bf5a4c50f1282778584cd0b5074c7b2d460b66aea32cd8ae830451b168c85098b2dc574b085ead266cc543c19c2f4769451a1192ae92a0c91da5495d1de152d385e8ed2caa190e7daea1961721da4f8c515e3d857a860c9152cb8ef0ef28c5e4284ef32c106d9868464ad2169324768f62d2595b365c77a86438668a51bb316499b32ba29a5e4316dd97f196b48d38bf09317ed9aba32eb298a15e19714ad082948d29a1dc5eb66b496550c670cd024dbb6748d05198a304bd1a719634e32d971deae8e7817a508fb175971cf2ca5cc5a4b2b2e6282e6cbad28c8396628629022ca5345d1ed4363c2f22e65e4c507b50cc299758ced0126285a71e25a58b3142a42a45a8ba2cac28614a969c628f629a16ab2852ad229a182b49651ac352a682f4b5182335650b90a916a2e8cd5a47b50db329d4b)
(br 122
(k 8 12 0x16365d410788a35a4a09de1973c5430910b731e668a319155ccba321971de59d4114d3c45142feba99155d1925c19259ca3078a9a1e2b399616315c192cb91959cd196e65cd098f64467ccb9de464cbaf250cb3bf63d864457316e58668ab96d29a488b51672ca55cc90538cd55c2cc53a9a59cf16cd73051ad255c19a5d4b394d3c5430de96629c518ba83959d19a6356955c30a78a9a8cb362d20b55d4c69650c699a3c54d05a9e21e22d43c45ab66528c95a54318d0674cb8a520c2bc52b76d985e5bb1bb65cbfb1eb496f4654b)
(br 132
(k 7 11 0x5f8cd066ccd3bcb38718c50b38cd314e517f0a31ac5b4ae94219a594c53bcbf5a42d22d4c50a30d28c92f4668a3294648508c92f466b3ab485f866992ae9dea580675b4bf296718c50584bd14a7b8bf0305a11923da96779f6012677aae66ad25145a4c98c897355d6d0ef0bf0cd17e498b10af324c5574f1)
(br 162
(k 8 13 0x16a50c17e5a9c601ecfb21eb38bf2a4ed050cd52c6c89750b7024dd7156b3a322ce6cc2c4b38a365d0f3942ba4a8c919605b5915358f0c5324b12ea7895e33e1263c43c477b223dd69049a323bc768f70bf2ea2da7b9e2ab83dc76b2e1f629a78a86b18a18b51da0d990ab68de8754daa8642a9a3b4f159ca5141055caea1eb6867d6d0bf33e20d572ba8c94338c2d216e342bc98f65d0f0833420bf244b70bf63d190b3b2ea09ca14650450455cb497eeb88c8bf08317664ae67781265f9025cc142b991a2e61662ac81314142408a7644ab3362f22e252ae6a18ef04196d204575a108114ec7853855a8614e779923d8b995d1662fc24cef354f117918b5c42e66296d3c42f2b18b68c559d0f02a56d59d413b4cd)
(k 9 18 0x4189316e2961f65f8b71691652d26354b50ce3054aea2829c9da14316e2fc8306ed692caa585a4bf04095714d2eaf08408cc9925a55d1fc5345699f2a50f5b41dc34234264ad2192b2a96a180bf1dc5187f106ab94a5742c2338bf2ba2d2584aea1e14655819d6952c930878f628cab9928c9c621e2fc2862a5691692fc2d262a1e0bf09120c36a63445774ad1aa34ad25851924c14b5748d2d215a2ac81055cb0ad244a32d0829a17441ad2234c50a907b2fe14eabad20c6b7618b2b5575a4314d6ac249a3250d8f062b4a0ab17eb482ac912e6aea3231a32eb4a82040b5ad28d2aba18aa69412d23162cd7507732e2f25fb228796e728c68a30c915d2c255d1915d2c250428462ad221cbf75c20c2846297e1692ba584931928c94166c2dc5f9411570571062ed693257305194a14e64a967780ab5d5430a1baa286cc82045d07b14a8c8ef1971debf82146a94a5d5436754b5a4b6816931481062b2e24da108d1de648f63555d1912da574c08204d2ada5746298143c18a4095d0c8b6663c7b1b32323bc63d6d5fc08310252b66325435a54d16d18a2ea644770b304990a6297e23262c629431de29c83163396b9aae788534f11752e60bc98b2dc24c418a315627cc5695610604f13145ba9a878de8bfb02a582dd971de5b5413b4cd)))))
(br 166
(k 9 15 0x52c574689e23ec3bc3b4c695d34c644b98778c50a718a69aae788394698ef564634ed18d5754b19f0569a63bd8d504cd077ae619a698528698d198b3bc31e698ab5b4cd5041de314a53ed45066ae634c18b6cd5d1da3bd4b1910c896d2e65997931666877a96a08ac862a8a7d9c21f61aa3940ba8b73b541322b694aa280ad38d6d5045b816e62b4aba8a916e3142a45bb4a5cd6d0508509662acd516e699da6685e42a4ed6246686685b85b97e76ada0670ee2dc9333605f8ce1dcc116ed998a7582ce579aa16e6282dc5198a3347d02b45099a3b8514b49891ca52acea085b8b395a7687682ec57acea29f670a1e3d416ebc8d9aba0d996eb39da0ed3341d666aba1c214e668f51673b5453242da7586683bd5d3ac19a539c23d4c902dc6099a2bc7a94e69ad20695a7314eb1c20af31456810e5d9c26aa8a7d8314b69d633470816e2ac4f8b9b666996d0609a61065b8ab694cd0608a3314eb1c276a1e16d3b42725a5673842ce70859dc139414aba9673b5450588ef1a6e08699755b4f50ae9693242b45a4f50c68c9156569c216e28cef7041aa28c17e2adbb2dd616941da2ac810559262dc569525a4baada66a828f819627d592bc1a966d5905bb522b22dc572bc1bc538ac8538f257a8a708564659822b2a28609e20c116e28ca71a2b4829ccd8b71322b26592216e0ba2c45bab260aba7583842bcf1514609aa2f4195315a91a93922dd750324cd9522547ca8a18a294648b98ad63d950ad09528a648314759820e11d65d59b29651ab21c23acba96eae94e28a0ad5b58f0a29752b43aca332428a634e11453bc7596ea099a0c931ea282dc3355915963d451e217333666b2a5386142dd67515413d519)
(br 162
(k 8 16 0x1daa090f23216e59c6285b5093ec64cb3b365a4b98bf314668ef3c419aae9692ce1663b4b7059caf3c4c50b39792b23b84a8a32da688fb159574e143c1795a42b59b59c3ecbc8cd565190f100ad2dcd365d675040b52dcd305a4c88af394b719a1da69b2e5b50f0598f559caca32ba9aa3360ef644d50769aa3166486a99134d73068ced5b418a56b361c2394354cd6443b4334d30d52ba70ab28782b4cd1755b46345296d0970acb1a5a9aa6885b8ad0e5b3a5286997305693225468b22564d55e433456aba8caae33619a5b5731da18f3340cd2d4b75a4d30a10ed264668688b99da6a9e208d0d51ea394ad1751752d4cd59c3441ee568ce8d53357955c1aabc8fb19d23466ab28ca8619a6443445cd79464132324384778e50c9335416447d87d8c919a32ea0aeab283857357408d0bc90eae9aa0bc9425a8ecb4a769f60d56346683359d575195651b)
(k 9 16 0x14b334b48314f1296848b38cd296708e698509cace878b38c50fb3850903bc69a8266859d0f19a708628e1424936843dc598c517334c3347087ba12a090f2dc1a63164e4e11e287864d1b2ea0b3a12628d33c42fe59cc59793850f66c1c234dbb0d997e31687afe0fb6343eccdb165fd1b0385b334ac5817ed9a1eb6aaeb4834c7097f0cd3bd1b52d590d30598831f50f1690bfb4a5ccbf6b47b868cd5a12334698baa1e175335190bd0c616764cd59a324d4175c334ba939055a963351b10f11b15743c2b5575d51b33455ceb4659b13906a99a3dd57236b4818b635a946d4b24c314d28d305999a3550f05399a3acbaa325bb6605bac28488d9a608d2d28da96212236669e22725d452c66a36a08708708de2650f68446c6982fd7f069b168dad216916a34c668e146d4b0d296e3850f029ccd1c2ab8674ba99a8da32ac81deaba122d21c23351b34c2f417929ccd16916a84a36a5823e5bb4a2129c8334b731eba8c7a36a0834c3342dd595fcd52c232216e758e119a1c2acaae87aca728505090314c131ada819266b66b9aae0b546c19a6a96127219d6ccc585ea72585a543d5909c9aab382d5592965041aaa0808555cf166c31a28dcd52d1b3340ac9e262b36504eb006769c9314620c4f98a36a5b834c598aa6a99a03b9826285f96e75a1eba80e1564b546c2fcac8668b95d4122668e15840891225b8ba9a6669aa1c29ca1e2ae0b52eaac8668d33c51b0ab9a63850f66c3ac9885ba1216e21e67d612ae16a6351b334b3ae60871c21a6384e30d50d290e24531212384ba94218a3541a6c6b3a5d4cd46d4b0ce96d33475834a668b9354708d29752ce5bac2212385390c69a619a31a6c4ef3123854b2ea8da82ae9da2ae2ae0234952d4b75a4d30993c4a089c9572da8482d25696d28265575464f5)))))
(br 171
(br 165
(br 146
(br 161
(k 8 12 0x1da3dc31e718c907b9263323dda1192754ccb5e684304c95d4c91de3c4664671823dca55a462d9918231eba9c618e7782eac094276841975395593343b47b82d51b1ee3941da664671cac782845a96663c648ed5d4cd031acd9c63b51b0684c938c768f15d41266bcf11de7b94aa282ccf10cd12e2d478aea0ba902d78871af2ccf7020c914645f4b505686e468a30b525ce53d40852346698a3166cc1eca91e22d5bb1b56cd8f17d029dd31ec5199acc863cd7b3a5fdcb5d427c51832c63b5e4382945e8cd1da358a30418ed0cc5a8cb6cc1da334f10ed2845a8f65398214e28cc68cd01751ec7d122234a75f4b5394eb)
(br 154
(k 8 11 0xc10c59823b45a862ca71622d46285a966729861de2e4192ba8b99821812a45e9ca0c12e4778a762c6b0f12ea0c13c4a71de1e3664618b55d5912e6d78ba8e314e18277b163e8cc97d17e0ae9753c4a71dec58c08c1332b998a758214b1272394f5064baa354608e52ca32237a648a1754c0b3a316644c08ef5942d4758ef5d4bd15a0c5316285bd0f11ee38cb518b37a728bf98b0ef316e9aeabe86d5990ef1ca18a78b020a118a3259956c6657f1bd3426658b57509)
(k 9 14 0x65942a2827ccd664609750cd39439460862c539735f46696a32ceb0830b51863acb297e16a394394c30a11962d4eb29c18e3b47f6bc2cc1426183c4669da2d47289c8b53acb2b1e53b160c720c72ccc97d1dc2bad38b52fc212664f10e50a12a46698619637e3d9d653ae6d9853863cb1152bc97d04099a31e14ed9852b82c6829460b82a695d05289f77432cc889f7057d1f42fa9c8cb14a15d4246693e62814630dbb084932215b364430ce99cb36617a3b472afabc80a73acc10a310a84af25fcc52fc4245d4214548374249f18214a1061acbd11a575093ac6092e1915d46098e1092a4a73242fae08beb9635e67466c61b82d085189f1862ea304be94ec58668a52fa3b45e91b0cd1ea7b874cee8b7b82bea12c882b260b6e73c72da51af39ed9ae615914a334a712e02bb96ce95d1a11bb3a662ddd0c10fed9afa848c704f99a13e32c51a128d83d9eebc942778604ba94a3943425e4e530c2a45a8b494503e98b394b2b1a46862cb505cb5e4982d5753255d0d2ad2574c6a9a75816abab321e27b82f569394f505d33a2943548d86a9cabc863c5d192295751790d5674395751990d51eece94a3325d4758e30d087d16662d8d3947b926b48c898d1e22d2634c11eea68c58304830c13acc9574cd0cd05399a778c5981304304f702446297ad2817466db708972ca30448c1132314bd1811cb31e6dd69234a7674e52ea316334334ef1ee179316609d618b234bc82cc5f922314bd3955d56519)))
(br 132
(k 9 16 0x5ed8b0ef3123165fcad077b3aac86697f09714629cef09715a69aea7a8192315a92f4be8418c51662fc6745ec778c56a4bd18b062d1b29c658bf6cc6d57b5f4e50bd8e1354628c1335650c918a090942628e31ea355590528c938c508d98a11925d59d2b40a734c7795a0b998b6cc6ccb334c7785695b33a15a6858b5ece51cb3a662c33e2fd7318f62db32f60d33bc728991961de3947a95ae098abe8bc8186bcbaa191342bc975332508bc98b774be9de062cc795a14e65af2be834256af25f4ba942d9807abb25d5d35f4dab22bd9daa28ce8be9de3ac7886597b038da10c498abe95a5f8598a703cb422cc5ccc5afa569a67286997b2ea15a334e50342ce8bcb12ea975284304cd179312be98a768c58719a619d3126a4f1314709aaae82e65fdcd5f47681d64698a05f29c508ef18a2cd7d754bd1da17d186699cace8b28a1050b2262cbfafa18b18ae69da0e356431472afa11a1665e8ed18a5f8244c506198a788e31c23d4a1674a305e95d7042fd9d131644b98be8ed0509da0a16755d0c4b7ebeae6d985a8972fe0f114262aba0b56fc3125a94225ced1a92fe12e3bcbfafa3f62f97a3d821cbd1bf3b41bb644bd5bcc332c5740fa2f97a1962fc629732fe7685e99d03e89314e788539733acc55f42f42fa17aaeb9a674f119d0deb3aac8ce9995d4ed28408d24ced38cc1173322322d78ceafe17f2f42cd5d6a462cbf99111a2d4e335407aae26059d34c5a83b5710c95744c417e4693116a1d8b30ce9af362ba95d62dd517c0c112e28cd0b3a19934e675cd322684ed5d4684664ba98b3b470aba508509911993165fc73464864b222859d18c10e5f9af0ceaea5758b1750a16745d5cd6449338c0ef2859136a1c9342e69b562c684ad97f32262cd8b8218f08d1865f9ca3423826ccd0b9a1ca38dbf0e16c54518f2fe6c47b8e59b33bd756757d2b535)
(br 118
(k 8 13 0xad1aa62a8a18b2b4758569c29a8354c31722b4514c519aba86297913535470816a9a8e1514ad3940eb3154d0438b98ee75a6a60818a66b3a0c530c1e4508ef1a666b9a2e4a12fa429751826685cca70cd6bdb3050a62334182668608b54c5a534cc480f64f8a333424466a62778625790e5674e15740ad3943e45098a3bd310508b314e14e2cda534c29c519de66812a315a5334729c2a685c8e10e128c54850db535e28651885334384778a69752a418acc9750a9322a68d5334a10c88b8b6aa196a0c895a3149116a0b3354cd1c20ee29cc334d4546c2bac597902859134c674c10bc9a131417ec59a63055d3347a85e4da8cd314778285910c89a52845aaf2316644be8628a130cad17d264d3050ccd644764698b55e51b51521)
(k 9 14 0x5d4cd644c597d18b2e60c52341e23357f3166ab4219d382628ef5f5450ad2fa5d4f501aa2d58d3c4ba94d6a45d4f91822ea3042fc609d63850f4d4396ce97d18633a634be9c20eb1c2628e553416a8c8ef0788ce46cc511b1ee18f3665659d674598e12865ed8d2fa534e56fd451ea6885680cd31e3626657d2b46a9a690870831ece9ea37aac97a0a734c5f99a5f4e55941ca7582f58d3d4688cd0c51ea072b821a632478baa66a36538608314c49ca878314f10d33951b30d4d11b1ca1193545283151b5f47d08c98f594528484a10e11ca879aa18f35452b1a0e56fc7188c94a0c334c878909421ca8c9aace838477b6650d7d2b434c1a26aa3618618a879caa68354ad0d534c7b8eb02e8c966434c8c8e52b43bd1b29c1a6232498e114a6a8698d09ca56817ce146cc3335455e446c2326a58b5d40fa64aca19a1b1312ba8c13c428c609d6384c502d4b35fc538ef1e23ac1de3847b95a18a3bc3bd5b46ccd5141e22ea628bd1ee6581a6488b5384ba8ef1ee5686287198b3acc14d430c4c8334be8c3314332684618b54c53505188317ce12b412e28cc50d3ae69a8e132c204658c10e10c13ad3505e9663142f42644684698a758bc97530cc1565190588b515a698c517f0bf8d3565a917f5f4c30518ad4646999a14624c5985a98a684e146ce50ef1c20b90c3334d318a384bf92633235270a6a2e65e43169a8d318a5f8e10c33bc33a709355fd593555d))))
(br 140
(br 162
(k 8 14 0x568d50d534c5b430d7946c34c2b45e4c3394bf0a51793545f4529ca0a72b4619a62e616a698c346ccd0a515a15a5a83558b30c688528d54945b45689529a6686a96a265791866981a6669c619a70a36061afaad830d9d1795f4a506a9252343426195a5f8568528ba1aa16656986494cd395910668b52dc19a618b53545f4344658bc95d2dd9d1a32f2334d506048d1aace8ceaba6f4bea4a728688cd2ba19a2d4e10cd3bc494c68cd1aa19a24452b3a72a36ac875826a439912fe674c59ca3bd7d2b40bf2cc699266689a9b3534c30c51ca0ad2366682fd8b23eb696a1ca21e3347ca9a19a7a986d183ac1cac68fa332089174e5335dd0cd1d63bc7894a0ad2a463c7a8548ad12e619cabea4aba86bcf50cd2da0ad6c5792d40ad2ccb519a2e55d04696633a1992b57d2ea529a208317e5cccd058b822fa17e254a3294669e203f8a35f4ad0ad334e5494f7)
(k 9 13 0x1a215a34d791753ac15a334c696a7a84685cca52ea6685f5750e53dc669ea06657d16aba9d6b283acc1046afa2fa7a9ca34a5d4cd973335594942ea608344d50d30bd355593c45a40d4ababa86885fc6357559304c53ac708634f72ea7a88d8d30ad3d420c628d498b5d41a66297529d5d06087caea498628aeaea2ea498a55f42f4629750c118b5d55d564c30c924c648d62846299f16918aac8418bf0a53c4f70b712631acd8c6ae68da4a66a9a0d19d6ba85d4f13540d335ed1aea634cd0ba8b50569a6669867a815aba986728608316be829c6289530456b3666aea0cd3ac17531aee99a56838466b5e234b72b21610912b4234c13343143e8cd3ac302b09893857d3955d5242eab68ad19107d5d434a788519593941aaa68ad5d5a330c0488a32c4729e27a8629912b20c1314728d786085198a3957d1f4b6aea7582b5751752b260828d7517e1bd2f559394c34940ef0c11cab9986ac85a8c51ca708564c104cb5e32c5b8302bab5e5ccc12d4304ba959394eb57535))
(br 135
(br 186
(k 8 12 0x15917b312be834c7295a30417e5b9d604f98a608ae8b32dccd3b43ac1466299a025cf11cad998a0932b4d330c2da315b505198aae85fcc530c146629d676a9a1ca1662b4ed0ce98605b96a6694d68c25c69cbf3b49298a19b34ecc868b221d36cc324c5142768d16840b73b4c931e30db90ed0ed2dc618d3645a30314eb1dacc8629a292adaa282da5a95d05696a304ed2e42da788e510d68c62c5caba988c88c51a530462c25d9118a18121c4bb5e5a85bcb519d316be8bf12e32c598ce16643b5e0ca9a34c4ad1962cd913942f6c58bf98b5f44c46a8a114d32c59b2205a98b17c5990e25c3164b84396a5fb5e7898616a434186608b762c17ec5862cca96a16a2c4519cab0afa24a30d9105b8b13947889295d21421c2fc43a4a5a82fced04fac2928c3305af3ad35)
(k 9 15 0x18d2ba16e2c4519ca09314a15a28c498a55f4c30ae9810e15e5b30daafa6e57b0e12b66d4ceb4a5b4ed17934a5b5255341c22dccd1e206a9da38ccd34c4940851465497e334ed1c206b2b409732c519525f8b330ce502cced58c3b56d1ca16a30c76866ac6394e102da5f4c796a669c216e264e50618911426a89915a769a6a2824a3556d30c0a316e768d55b5450c334d39056986146152758e13b468c568619da5a8769a60294671acc324a14d29a988b3126568d530c769252fc30c8f86197e519ca9ab2228a4340e530d4d0729a6a2af219a2d430c2fe518cd16a709aa1aa16a5086a9c66984c85bb3a1734d4d50599862654d3955d05b4c12c64d4eb02ccc34d4e549416ab68334b70cd34c284e153434c5b8608e11a6d2860a4a9c83b8d30b714670a8a36a2e42e49714d166618304a295d2e4146509c20d3182d09991991a6304a133a10ec58b330d730b98c11d63859d1733228f82cdb30d3166394c362da54d4ed5640c55356314519a718304a4ada18a5b54d0314c10d518a69a9a66831466b4a186b696305f96e1912b4c334d453b521))
(br 120
(br 185
(k 9 15 0x16d05098d4d4bea1229a1995f56d1a650d9b05f5452daae98131a5b4bea6a848bc89a8a12fa848438a7494f512512520ca56cc0e5774b68d35f45281321eca1224629394d4c30c51095b46987586a97d10632c28441a6a848418c518232d3134ed9834c6a884a4a5084b87f314c32fc574b68354d30bc9aa29c519caa28698729634943bcb6a36a6814a538bb6cd433341ca4954d0f52b62da52a8a32a49418d3325b5b3186598be96d32a50a129a83b56d1a34d49285149a8c61ea929ca46c17d192b68a55147ec61a6a849462da5349885f46aada1aa69a8a24a24a1964946aa12d981aa438b317c5094d0b694292859afa61a6a5f82946656d494be869a9a1a639545335910ae99a16a0a55b4d13d42942ba668d114abea8a17d5146aa120b114a14a28cbe942a28d98a55345f4d0ada18d2fa5b4f50a533543494f713929a19f3554506a8ed5144c54d6946942126a8f54e4a4ada2925343346a88494247d453bc05eb4a76ada2fa1aabc8ed5154303555d30c30c489da0c12c634ced47c64c0b1182538a56747d1932cc1da07b754bd674322df9a1332e694284a6a0b312e7684d4a312e8486885f9da0a14d50969c46c9f186051897122285352fa849962d43b433261aba2fa1931429a97d6746756d4253931559)
(br 205
(k 8 13 0xd33341d6bd9daba8ba86a86ecc163490861aea76ada1590284c334c6099a6a8e55740e51ee5b453a4a07710eba9a66682f466aea2fa634d10cd31a33229420c599eeb6a4a7aa860674c6ab2848618d3195424909dab681666a8e54255d06198a2da5f4c696250c2da84b223dd254e42cc5d4c30314a917b28cc31ea0a7186778c5334334284be8cd30cd3028d7d3d4669ee83814e6999a3dcc68395310c3335910ed1a230d6d46c2ba6696d0cd46c18a669ca1667ba4aa68a19912b206696a35425ccb2f662b72644d08d098a23e315cd0cd68c685255b43446686697d4941664c8a33b5435d45f45d4b115d2fc5f57b1b93421ea3b46ab225d56d424674c697d0a11a22122ba92966125334bf5b435e2fa2948316692a867b87a8c30cd18615d3b40f25f986509aa0b895d424234c3314126619aa3350734d45)
(br 180
(k 7 10 0x4947287b96d3d40cb3457d03bcf55f45d45d453b3a668be92e9285f4d10294f72ea7a8ba8c914a66a4ad78d350c3140f76ccf51751ee669de0c11ee77a4a30ccd0c53d5af03dcb1a4a668b18e530cbf0564d518a618f534d4d)
(k 9 15 0xcb0bcb66779435643d5210c303147ab667794356423ed9862cd9ba632cef286bab9a07a9de5eca1ab229221262d352f650d750f5484a115b31624a28c6691f314534424a3182334f714ec58838cb182a49de31656d350df9ea3941ee28c659ea31472af21453dcbaa4aa19060c13b42c6628e524aa68b692518b2f662a72061af6548669de0fe24c5d4a3315450929863167581b45e966139175674b697a18b74ce096a50830575315094d4bf0b50b53dcbd8bcac609750cbd9320c52c6a28c10c50bf3b54d28666816a5742d4ed32d7500972547d4d4a2aea928cd3ac2f20a53dcba9a2838cb0a294326a7b975494f517b0c50f72ea77a8a05e85987b31258ab6392c5aea0b362c659ee9aa120c16cc0b562c875d45145ed4d48403193e21ca919a839252fc26aba97b2424b986d784247a93209c986628cd09518629cf541c3b44d509186609a629a262a2819a7b8e5534316928a708514639509514ef0674ba99a19abea8aa18be94d31a07b9ea928cf8ef425b30508eb494848a718d350a914d2621ca19684a8a7781cabea8aa18769250e09424c428c3cb1684a6a4b81a2ba909514186768e5092adaa295216d19aa2872a9a7780a916aba9861da98a0e49435424a5496633a17ab68ed4c40da5a84397a3b4a1425352fc20e35430c768cd5349caf609299a3d54d0bcb1a1caa6883afaa29de092b1a24abe85d4873b54550c3b4be8618ed41c1da2fd750588d99667b9ea9281de928c36ec25cf50186598a12c48d1752f59d0d9b3a2fced0619661752f45a8f52846d44b8fabea129ab5e0ed3348482ea6745994284830d4533429c619ea838438508be966848e51da13929a254bd13514e5f4c93d4990bd05f93e284ed010e9a945264b342428a2f23b4aca9a4d4a130cd534d91))))
(br 180
(k 8 11 0xe10b53d418e29c60aea4199a1753d4e301525e8cd6bd7503b9af20cb998275a4a1c233412a20c4499a2dd0d15917d15a5645b9ea1728696a69814e779751ee668608c52ea758669c21de18a728f70629ca0e528cba9de5387298619a16eb18658c516e16e4352539418a5d45ba1a1064345b8c5494c13acbf0e096d3663157933420e2dccd3d4a7284728f518a5d47a942315af37e1c2be8708f51ca3155930cd35341ee6a8ef0e530c58c6245b8ef394eb0e102d5215e4f50f51aa394c334d39)
(br 105
(k 9 18 0x3821ea4858b07ab82c8a8a0f541c60a6a1ea394628728e11ea3341c25395b2b51f53421a3bc15a62d4d21a7299a15a15a41ccd384484f502b49c9c2a290d1ca2927a96a1ea1ca3d49905ece5534b18b19c214d334f52b4c365411f20e7aa864e409524227cf51c2394ad51428a09124c50ca915a2e8439625b9ca0c6244ef33429a5148399a434e105694948453443a0e7a94e0f705a95a908e53d4990f507095a1ca3058d18a4e54d04ca0e33e484ad514c35e40c331472a8a0ad514608778e30ef30d4d3343347290d3855d0ba85e4b6a8a9095a12a17510e508a718aa2a362ea2c25d54928a53429a62982668a2829ccd2dc569c219a0ad5b4ba945292909ea7683122c4e5434395591ee15962cb697902fcacb66bc8bdb225b4ed0f71752042b65b4bc99d2b5213d418a6751b046b225d4b71752f6704644645b318f166e097e569caa280b32b4e50569c23bc1329c8b7394b16440c32b4e505095a77aea38e3044e460b760ad3842b4f5644c59ee9aa1213530c848848c339410715ad9a6a7088489a88684257d69cad394424ed2fc1daa68538ed1aaa287687693e05b21c4194ecd80ee4089f2b46a9866686184253521a708988c328a1669a884a1a7286a8988a2935424e505b54526a849da5f8ca8c30d28c36dced0b715a62c6185e461afa83a8a21aa199ac883549905f46a906a296a0d551509083434f716d14d17d29a355455e438477aba1c216e7a8cd10e768cc8598a14d40c55b59932267486a728483d49916a3943347a8bf3b45b4be8bea8a30264c50a6a848728b50cd574244608f519a768ae83957d1aa2fa284ed514132304a14d5096cc4b0f51ca2d42e4778539c2ae82d4f515d2faa28538b717e43535424630515cd33a34a514d1a9a5f4869da0e141c86aba1ca3d419f6cd7d36a675454259b03d4729329c8d506649f12e6a85082554d26a779828f819a539ea1ea354e141cc356573)
(k 8 12 0x848f50e11de20ccd0849d60f6848cb5147a8eb2c43ac7088d8e12ec384a18ef28a708f51de50ca71eccd6cc514a18668eb30414666a364259b027ccd46c60831c66b4e32d091992ba15d305250770973bc314c5a6a849d6062a8ab18a6971334cc8c55151b098aba334c1032c86b3a9aa127683358133219d0a33154546c6741462959d4d5093855904959911b534cd05bac6494c581cd1ecef3343846695b3b51b5143ac2fa2b4b69622fcef0a338416231ce49953f63d98b056a8a664e4b669aa12c8829a669453bcf7)))))))
(br 131
(br 120
(br 161
(k 7 10 0x1753345d4354af0b18ab18a7699aa69350be8a114a41aeab18a6af217a2b22eab4afa139564b39755b43dc5d59f2c6a69a20498a51321732d4ba92abeac618933eb1a9aa09ea2c61aa5f414a6694e0af59c5f466ac65aaf216a2cc5357517d16a2cd631632ea5282f26aace5f46297d2ce408c514a37e6a8fa579a214a21c20ccd08739a28c156408c5335753b545)
(br 173
(k 8 12 0x26a3d42fa4947699a3d426a6985197b1a6be99b15d17e28d7330d4d059cb998a0b167c2f5914d416d3159b495091351251a6cd84d4588bf67c3149aab2b99860952f45a84845aaea1decfb362da16d1a2cfab2b99ea9c8b195d16d2c6575675043d4564ba9aa334548cd8658bf5b469ace0bf4d469a3e1a219a7786a9a6bc83b4a90619aa334d30619aa5f4669de0ed0849da534bf1a6c88565a50ce8af30c69b3e6ad734d4a104098615e15e4989534c1862daba8f26196733e57430cae97e848be96d2bc1425789534d9b15d0928b52bc93196878be8ed3020ee1fc19a2bd8f26a3db3e1da334be9811093023459d5657331545)
(k 9 15 0xed0848d30cdb16d697e1791426a8cd3dc19ad0a4215d1de30d9d06a8d1234668ed6443266a8cdb3abcab2a285ed451da0af2f66a97d08d2ea76aba4d5490688a51dab695d0d31daa080af234c32ba3b57b02bcf51aab49390ed186baada15d30c34424cc35d40d1186de8cd5a4ba9390baaf6ae95e62818a9c8654a10cd0da6ccac98ab49861eaa085f4ac8cd3146aaba69a9a15e73c295af15d1da1ea84b361b33b4a90574bea12518ab0928ed5d484b661261461464889342424cbdaea618408a5126212125234bcafa3343454d6cc6bc2ba37b36bd95e628578950bd95e14d11a5785f9266182357d0a115eaea1262859895186212629ea334d3054b5621257461af619a2ba629a62f2504354668bc95d314af1415d50f063d9d2feaeaba579091a663de318acf99d31a1a6c997b77dc10cb9c133ad58c7971366da8ce9935e5d519324a1e334e674c7b5664d792bae88cf8ba9791a61262a5096cc5d431454a12768bcafaedb36b6a8ab38a68a696719a2bd452ba19131a5f4d3a8a524ae8a694930daf14d43c1865342fd453b40ed59cbca8228acba4a54829ca299a0ac9863354d061ace33430ca1514d514119217d504a697a29a514cd3d4d30312378d31865782fd8931e498b4857a1ebf85f90f6141863b8668f6b9a9a17e17e6686cd671623342544997e0af7044e5851395e4d35f46cc3b82fa5d5a169c9343c18c6587057d2b26cc77053b3e3d8bf5cd4531563)))
(br 135
(k 8 14 0x3154d5d418a61a721910f2cc81e5b92e65f42d461b66628e79913265f465c529791aa294628b91529c94d6ac791915d56d51418aba93919119a19929ab68f20a519a62aeaa2ab605b452aea5a8ba9822ea618b699aa481cd565972dabaa8ab7807b2dccd0c52a54d0b7152a485f8cd02ccb718666b2e1262fc6698aa2ac60a09daae83355d06195d31539534146768d50ad142548cd0769420a15e4c310e31e294284ed0ed505ab1e41026198f14a31e5745f57929a628504a518618649b665b4a08d9b565cdb11735e4a0b9e5746f354af0c315a63c1265a86f0932b2619aa69a8a0d55049c8768c50aeace5641a2b398a334af15d19a69a8aad8514ae8f206199aa28aea6a69ade0b505a8fa6a8cd5741daae8618ed18a66a9a0c359c15a57461ace0a1575593540c724c61ace76815a4186b2d43d8c33354558ce1)
(br 160
(k 8 14 0xfaae9090aeb2e5b5452dc244508b385baba5c9a650c18e34d4524a7780f22d4a15140b1926638698ab2445a95e31d670b53dd5d02ad4d0d316a56ace29a7ba8a5b806f34c5ab221a619f6747042adcf534c995eb38ce8a13dd4563ce10be8ba824d670bd5d57d34d632da03825683f8831265eafa69ac68482bcb182bc7bb1e559c22d4234d294d04a8a12ea5e8b295a638b502b4b75942f54d5a4d34e405a48d67432267caf5358f384be8ef0ad1b15f4594be9262dcb505f4e159cab1972da11a534f70534952dc2845a8b90812b5c1024cd56740f256afacb85c8ad5b56734d453d4424b1829aada8a19956d390a958d910508166584c49c25aac6aea26055922122384b69892d55d12507918e5b8cdada17d2da58c3c96a2ace15142d42fa5b4b517ea2a72b388495d19716e0c966d6d59c16a07a9265ab2ed78bf0bf2a56305a8b958d435d4ed)
(k 9 14 0x19a2129a80e2b79862ea5c85bca7335450618b12b414d0ba2b4a716aa299a70868cbc96a186a686c43157530c20c29c284ad30ccd06659b15b605750ad95abc967030c812b41c4b395b235b12d5450b18ba866b62618568cd5e545484132314ce91a1ee0f231e31ee0b625d4ceace56a127a80c7534ed58c02dc55b4a4a96538477a9aae81b359d0910e17255a8a063a6a9c86aa8a574ef0ad95a05d16e58cac95d1745b94e0ad204c3514cd0a69355741565a909186a29aa708a69431650c3534ad9594e42c664ccd17d0a68de204ad59c5355926453af217d6cc43862ab218f6c4d39673dd0917d0cd10e5f56708d12a29a368cd564c3514f534d7302b2619a62fc31e668668c5186698bf58d4d09316e3bc284498950b50b696a15a8485689530cd53842544999f2f215a18f674baada5f5093d40f71866a863db13262ceba9ea56868db32fa362618a733430d4d58c644bc9b10bf06a8f515a8497963d9d5bcd35143842ca5a9ea0ba893066aca648655755f4f52d4d350d69))))
(br 143
(br 161
(k 8 11 0x66a8a5a4908a0af616ab1866d992c6438cd8668e134cb98ab0529e25cd6329c5eccd2ea558e51ca335692ea2f2345454641ea334175645af3b5633c4514cd1ca265790ba99a3d4b4a822821ea3357d3b4d319c0e51793c4a5514282c8975165282bd83c49958ceb1630ac9a217b595415d458c69a427a92e1ca0cd3842d25f5633d47296a1c216564593173066a8a788dd9a6b1af22d24843951917d0baafaa29e26880932b4d35a4c887a8f11d668575504af034d4519b1561a26488d87a8cd2ad7d5a54d16905a9c20ab2d4f50334ab5f4ed34c1daba9350c88cb5f4768cd514f158c0a73945cca09da668b99d62d20b52b46a99a4e4e15843d45f43662acf15d5d70e134c5d41ea55846c9cae6dfafa6881aa708264d33d419a6a9e2a2af228a28a132be9a62ea2e65d4eb06a8c11dc2146097529ccd3c4ed5659f)
(br 173
(k 8 12 0xf121e1c21753951915d242beac20cd3c4d50b68ed3c48783bd910f50c3334b6a3243c334cd9792ea668974641c2d291943d7f3541da3bc66b4a0972ea15ebdafa698334e50699aa6c4e14651b5142bc34c65b3e09334c334694cf9b10e167591514aea36a088d83145ba1eba8768ef0ed2321467799a33e6aceb574644a11864b872a1e5d45d4768e51753bc69b3e21e077aea46cc346446ccfa82db834c34cb99da3951b069ae61c23ad19282d3b56a28708eb024cb75f4d30e51da87ac6a68cd8c314526a2e61ea2f5095b45d42fd6d19b3ac529da574f118f17e1b75145157b0152519dab697b1decfb226146999d514b295d19f5b4c497b59d4107597b1a63845b85b9991c25ec699dafd8514af1722ea66ceb1a61aa2d4768d33845743d39)
(k 9 14 0x1e23843c4574d51ea76819a76a1e0fb1866987287296e32ce15a41ea3b4619a60ba98676a1e9c819a699755f45f4e52d24655d53417d5ecc49ca3b40cd2947a85f4e131272ad20d5384ba8e50559c25b4699ea9ca9a0d3232212334b73942dcb68355090d5334619a676abaa0821e30ccdb2e5ece52da3b443c64d192f2578ed1ca3ec7886c4bc95e8cb363660ed3c469b3616d34d910cd2da3b42b4b696ea08578cd18659852b1e728a09ea8caea5ccd50bca1e2daa08c505ed7d2baa085cd9309912e2bcb7186699ca2e615a5b5413d416e4b8bc84baba5d479146cb8cd8d35b434ccdaf6a082a56d0e1664ba8d343ced16d15d1da17d1aaae95e6283b59334cf14e4152b6866aea19a30cd30a90c31f61411865699a02dd9375d41354af0568a71da30ccd0fb1866a9a6708264768c334c056902c98b734c2bc64c5b9a6b6a820af37a09964c5b9a6bc864c5b9a6a0a327a83b4ad19618f64c5b9a60972dcc985689919687b6672a9aa281da5b9a61735747a9353c41bb2b4574244c69da5b8244b75ccd30cd31230c68ad20c31d6768e13ec186dd8578e1076b665b8729962b8322668e13b4ab43d4d03157d3c4568ed05bb2215e2dc7b186878fb0619c212e7d8628cd3c4ab5fcd5039476afa5cc322be97364cd30574991da698c50ed18abf89a82c4b3afa6299678a720d5644b9843cd50ed1c255afe0c31622ad0f17e658b49910ac9913ec669c23d42cc3345f9752a4ed2dd4d05b8909527d87d9c23951b514534535b952563)))
(br 135
(br 165
(br 146
(k 8 16 0x658bf244c09ca0e51da488b914a1ca3ad4d1670eb5fd6958c394768788e50a33b5450e515e0f632c773ac514728eb18b38ccd65c06769c518cb5142d2234d38ce6686586598b17d0af5759751405d5a4d394d2ba30c67146669e21860beace32ebfa8a338a29467681ca5192e0ba0c15a5392ca093574b2b4e32c673acc5029569334b295d0dd8cb2bc2f4ba982ac84684897a17a16a2f55d2bc2f2bf85988728c658d095930d450bc98d2ea30d671bb5a4ae8ce28c930619463042cc57912ac99a728438a305a59d2343154d2ba579750e518f0499cadd8a35a4a695d334f10a2832d69394c691a19628c10c32c5195e5a8658b514672aba18aa685d4a105f8ce518b4861ab26099a75a321ca32c2fc439e21822a47697217f2bc32c2cc659867286085d4c12e4ed5642944f8528b197218a5fb4e0618ce5f9461a72d4548609752e47b0619462fccb3ad35)
(k 9 17 0x394575351bd185384146768cb0ac8d12ba3ec6718e70833a6f5675e433ad098f5a45e4c58fb565195143b43857918d1f631a17e618b93b5591bb15eaea6a18f19a34256a8a1da6295d05e9e20b50b530c5cab2768a2b622262bc5c8e5afeaea6aba9aa0728c36ecbfaf20a52e6339f60558d65f87d1420549262ac5298912e27c6731430c2845fab29a9da36630a768b997e1c2186be8629dab387085e4b39862645ec24c559c2a09ca15d44c709dadd8b185799a1861c23769aaba2faa09ca3ec26a89945048906709da3d8bc89a9ca3ec3229a9da2ba3b4e15fcad0fb1c23b49a824c618ab6bc2bc55b7e6ac3ec768ae9411da558e12263355d2823b47d9261264d4769670ab5fc3146697e61b7607d95d59c9326a1f6ac8ed69c670ae95e30c4d4b30bca6a7284d49119a2847d9c20b330ced1ecd50c526a35430462862989394314728d526a61af20c50c51e4e10c53ac26a0831e4c52bc5e9e20c31324889715e72aba18f354262bd8e13954132c1323b41ca315bb30c6706f55930c3769a9750c51c2ad9da1d65d43acdd9caaeafe0e526230d89061a8a15d1bc6195e28230c314ed394e159ca35340c798959c6195e7083847897530cc505694d2bc2fa534568ce17d332339753441862d4e11e2bc98aa281c20b52f4eb5e5654d4332a2875aea0e7af20c565c5e4e1664baa8ab3818617230c9762c59a6a385593b539))
(br 179
(k 9 15 0xcd9daae9aa072af6ae97531e0e52eabd9da0e12ba7297532d6103c4ccafab1a4a06a9a60c56e4be982768548e118664c6586a9250be8d33b4c10709da494e563418619a629da9081ca61952312629e2b18618668a31a67681aa30cd30e51e2334c53b5950644a30d534c8c99a395415d4366de8d31bb0f11cabeb621ca32d9506a97516d0b6b1e6a9c2668f10cb0ad196619caa08709f60c11aade86f5c133472a4ab48564d50d32ea464cd0af18632c564d5037a262bc668c33142d2d9866afa699ca2320a330c6698a7886685089115a264d33b4196578674c2ab26a8ed165093354628a33342fa5046a84190e568cb394e15754d06198a1da36633ac99a60ce94a63ccd1a132a504c795a8c96d057b362da5e45795d196d99e26285298f0e0af263d9b1792ba2f2575b318f5b5690ad186c89c2056926618c7b2a079744fb07295a31a674cd2dabca32bf9aa16d0294af186a09c266821ca08c338430cd3394384ed0e11e23e5411865787098a2ea7685f47698a7294616d1da628ac876b2669878a322822ba3ecc88a56cc1421bcaf63c1422555d1f6ac9c26a83c4c5029541354628c3384cb53429418a4299a0d699a30c6598ab18196378c31462546698a1aa28c575bd4642ba204a319321d6d2bc186338b513232c1a720c6598acb83d8a918f2b4518ac8c59b310e3795e2f262c5988730d1939428c30c6699714662869db9322342644cc8c55d56d3b5255140d518a61ada05a946578d50be9852f21a1234beaba0de30d4d1792bab695e5d4c55142946a95928a718f91752ba061a4ab68d3564146cc86198a19162c6297d0bc9b95f4d6828ca5664790c55d56d1a6a29da17d2bc0deae8d10cb30d450c31bd31abc85b58f50431209530a57b1ea0a9a2d2087684930b690eacaba6a8332314a3514ed38539)
(br 173
(k 8 13 0xbeaea384ed5842d4b686296d1912da768768c52322ba70afe6a8728394a32fe2dccd07195e3959f066a32ac8d78be98a19b6856d05a9d63c4728c50e32cd195d52551410d166394b71bb44c3559f5740cb394b1b3e92a8207b1a62dd7b0659ca0b717e5fc93072952152668e11eced0c531292ac61a503db9e32d9f5041e238caf1ca92862862b4a5b4699daa2827cc290d694c497b0932dc69aea0cd15e70866975132728314669753ac2bce132431462b126eda535e05b99a395a56545d465b460e11ca5b8cb5eccdafa1d63345b8d304895a314668a3384ed5754d02dd5d1a22d4c50508b55d4aca4a2fe0c624cb7434069aba899aa564e109298a0af05194aba98aa29593c45ecba870b4234cac9c60b31993145c8d35141c649851b36758e13b539)
(k 9 21 0x6a85b8394b71af3555d0e50e13550d5846441ca66b2e32e19ac896e9282fc599da2bc6285f9594d42ba334619423147d9c215a3943b46684d4698c53b5853226aaea19a0bf083334ed0e51f63b5972dc2fcbf8c9824ced1cabf8cb67cba98a92a8a0ad4d46295d03347096eae86bced4d56152418a7886689338c1c27d9562e65041aa394e11854d5bb1ec644434384fb584b9b260d51e25891332c31c644314f11c2126644e3070ac20d5385912ac18a644788e131c1f64c5b338c668a95ec9a8869da3c4c88e12adbb19c152568c891319a718ab18e2c23122f6384508a969585322dd85cd353221aa70b263d84d4d98e164c242b0973624c6870b22d382ac354772c40ab3955d44ccb066ae65843b47db2219a16614134aaea62728eb0830833145ccc8966768fb69c314768fb31c18a4a8cd0c2ab233444d413847d8628b33b4ab2ddc703b46b30c498909756542b58d0d364422649868d916cc8309a9955243c470b0a0569da698e1645bb076b4e0cd15e568ed384186615750ed44d351ec574494618772c4cb0ab0629753342ad133b4504768ae8ed44c7d991384b76bc584c88758c6262334758836cc0a92b44b9da3acc30cd3221a61fcc30cd0c33b478956dd86082650d142548619254d4cb098a8219a768fb0928c8ba6319d65b97e0e1334608f11250659e218e30ced31430c7d8ed3846912502aced1c6608a94d433469c659e2628669c219a0cd2ac579c2494770ed1864d470830d3519a31470b6663b7606189312e628e169ceb0e11da3ec384639260ae9c23b47b34e31db3029448966768fb0fb384ab2dd7f5342c66a88682dd753b43b4668166ae99a5b9cab086682a4ed19a728cb87296eb1a4a26a2ba2ea2ea609da1d6385355854913515a0c52ca565971914d4d52da0bc98b56431eacb2e7281cacb96e315632da92a8ab7939))))
(br 119
(br 161
(k 8 14 0xf70789ca1e27bb3eb48031c8333460aea6496f5a56505d4cd5a433e609f6ac815218e324c13ac66aca1ee0a3294508ba992668668bd0648a55bc294c7304729d60f10a33957d14a7aad214625c334f70cf83d98e27ceb12e2acc10b13955952c0a701dd7b5354134c53573076975031ca328525564b2a966680cd505653941ca528a58d33354d4c41caa69c22b2314b48b99a61ee3143556505c9aa5d4294d08c5245593ec67c15629c51b3e63dcb0334a715625c7b196d998b0a51af314cf86fcbc8d16757f5f5cb0fb1a2494beb6662d692caa5a8a8d83ecba852ced3354d16d17d19d31628c6aa96aca8a0f1296ac9693d521)
(br 165
(br 141
(k 8 14 0x6387d8e119aac833ab4a123343dc4b8848e15a55d39431aac83046299d1824f86299648a6218a394baa1233431c559c2ae9da076956638a91ca146159192ae8fa10e31ced1792ba594a73341cac69750e52eaad831ccd575315340a367d5915a57429c5182f4c11ca28c8717917933a6bcba82e9973159b05d146e58e6ae662c975a431c1dac699f0acb3e538c71ec574b28c518e5199a9285186984b94618e2ca69850946f1896162334658568848a73146a8cd34c232284ad18a518c60b925c21ca70870fe2a4cb6cc35464856cad3b412e29d091c2628509720871ee50829d593426499a3d85681a2ce98f5fd7d0928e0afabfab232eb2828492af21da3145d418aa6af2b4b5e15a5f4b28ed2bacbb662fa1da508b90d11f4674bc9656dc294708b9315732ad45)
(k 9 16 0xc88ed0bd6a415a3b49710e16925df33c6bf96f5f4d4b3a16f5f4c51690f52f47295d4c43b4a142439430c72a8a3043d4568cd5d40a33b54519a909aa0ed514142315750a3062b3a50af29a8d48352ce93528c8d0dda6a1465e8548439461464b9cabeaca0a11823d82847d32c32e17cbd17d51431429c4bb3a728175614a12f4f51da51ab217f0ed28d452fa90a7215a1d6608668668ad5d42ea668eb3047b13514a3344d4c128c2ea509960519aa0f628ceb19a60a42a68db8db8c129c638675f33dc14e1fcc30ac13e7583f8f712e8493519a1d62acc95742ac3949906194e25c31cab305590508c51746185088d07d1125585645290e6682f45290e759820c63ac0bf5e56f18a618bc9911121748718f2b21792fc629d64b9ca0c630c2babc8f1942438ab05e8b118a5085a57d15a03488d0bac595a3155d2ac97424a30a6ad239eb98156488a93dc29454a123942c45489f14625c3dcab5cd9d0971ee0c49755a415d5d2f42f421d5d19225cad424a11091d630cc50871462ac5489701f4873acc10e515225c324508972f41cabe95a0a1192568bd18a1564baba8482f56904bad27a9590a5514f75e4cb0b7b362124d4b296f74c63c508ac8788ba595797dc2b4244729561752a4eb025db12f45757d1692b50902849121cc332c19ace9690c796f2eace9ca3ec7b8ce8cd1f60284bd21c3eca763c64ad20cd6747dab2848648558a9192638b794e159424758f52842ea7585bcbd424fb61433429c2f48718e758418ab1e272828569081334f709f15602ead213eaeb3e2d2b794e2d27b85e85d1923ec7890e84af2dd80c76ecd5b7abe8f726a0a719a84825dcb3766ad8f084b76186d5b421ea063dbd79dcb3766ad090609d633a848f52eaf9afab48212588c125c5189f14e1823ec648cd31c394382bea12304638910c730cab5657f1ed25))
(k 7 12 0x1ca3b4cb0439a63dc19a51aea8d82f25b9ca3b41eeb4975495612924d4464698fb2b217e2fa728f7055a322fc7dab292a8a03147b5151b17d2720768ad19aa2afa8d9a62fa19f28428ce505e85e98e519ea2ea4b94627c26aac975284c54e42ba6a8aea729091b3c416d645391730e52f65bccf9620f624c0f6a2ae610e6999a8da820a2aeaa683354d0cd5151b028c65986a282faa699a4d55d2845341aabf8ac8d78d33351b515794655b)))
(br 114
(k 8 13 0x28a18d2f62fe5a82b4b546d5d1351695349c817d17d63cad384c496a8daf2063cad3d53504cafa56411acc98117d5a4ac9eaa1a4aa58528b1a9a33450c28c2343d89916952cb502ac8d17a3356329a5b9ea928a284c84c8b19731325b956598534aea6265a36a083354d0b51622cc12657a8a1666684687d07b14633e6c54158c50569234a69eabea4a2a49a9e22c2524ac81662fd594954502fade95a2e6578568b73354559c0c6b7eae8312ae96a708cd059b7e2ba66a8a8d815ab498d3d42b4499593342ea5686586591a5785699aa2a4aa5815a5aaca2f65d459d8d52c2b20568b7674e1345650f50cd565255a42dc2fab395a035ace569322ca5d4564b3b1a5a8b2833a4195ab48be85295abc8be84195a234b33454550d19)
(k 9 18 0x2ce6682b45b96a2ea0ad2d57d484a0a8621250428252d092f53917f27229a514b714d292514a185654329a5156934c1452ba849a616a09119ab4959033ab4b424895951431a529592d52550c17f2d55d06b196848594aca723045a85f97915a575094953552c21a334a697550c286468d315610934c3d54324c50ca56841722fc509a6c78ae8fa2f43c90d25c5183e90d19a4184a89734c19abc98f0a112e2fdaf0c79a61065ecc4b5eb3841a864985145295d32c2bad78418a35cca110d25c59c868a134c2e484945041ace5cccd2fc6304b9962543d4a11ec0faae85c8ae859292658ae9422fcbcac62ba15d58cb69934e4a297559cab2dd410a10bb17c50c5aa4a0ac91aae85656905b959634b69753054328218d50cb68a18b692292a8a5c83d97f1911672d25696d02b58d2ba5b9672dabf8244b74954515d15d5d541424fb35458417d52d091f60b2a865aa325682ba2dcb696a8d84a84a8c90ae92a514b714aa08ad534cd1452727a82d42fe0a115a8d96aae8b39a2358a69062fe84a962ba334a68534668932ddd708da8a5358f50408724d5d0b70ad2ec2b4b696aa282b57f424fb354e10d30cd534141355750b69a69c82da419a24654329a7a82d468a862da9c94d05f8a134ca19aa335450aea9a50c14b17a5757532c2c6a5a7284a6a1690830991bd31a2d4688f6d79735f5431350b48b4b1a1995a57d50c9a9eaa5833ea19a21662e6a1ac60912bc21c3f87b0b39225a4cb2c42bc529a2a5a9a57433617f66d9f2bab385a8bb3422c40d190628c7d2d41764c8a3254166469a2be824c68868902d98264b51a2be95e0579062eca10b790616aa59661666894aa1832d8f0be8a3344a515d2da196c78a52d51951453414aa59454641063d8af14b09320ca10a68704cc94a6854b214b350ccd494f1))))))))
(br 154
(br 165
(br 131
(br 132
(br 120
(k 8 14 0x2ea142be9813162eadd86cd8b3025985e97d1816756f0cb17530a644c48be99d6ec7a9422e25d4be98aad867dd50be1463145bccb9ea508648b304889f314604b36fc11ace8c5182509da18a62c59852baa10624c644c2b021bd30acfb2e5097aac84c4598d098adf867cd098a355a90d55f41966486a4d897b1245ed7d2cc312ea9b12f6c58648499992f62cdbf2fa9883aad89a10d8b12d48923124e4ceafa494c565c05d1dc244468e2c4867cbd91a33e5d46259f754bd9b16fc4908711abe8468408ea8b52344d494b31b1352564d086a8b12cc628c91f4192304ed1ca98b5ab684687a9425cc6858b062dd52f6c48c5862ce51aa598c5376d0828d896adad0cfae6c084c97533a1ea648b90a1057b3a468913142bcbe9aa3c8488ab0af3146a4ac9815ec685450674792ac4983aace98921c6bc9360d9f65d5d)
(k 9 16 0x1ca20c1da549922da2f462c4c57b18cd303b5492f2418c49b15b4b50d31c23957d0e54945ecba97d0e11dad88b517d31262d572845b45b59f05aada2da5748d6a465c7695d2842d45b5b11ca9281ca3855d6a4b68b29970c5322b69653945b4e10a913e769460c8aea5e4ccada5abaa0ef1893b470991755b162c33a5e460b3e2da92ade1925ec5088d18216a16a324609656c4324ae8c167c529de13933a5a8ea95a18a0711ded89391325aaca574e102bcb55945b4aeaf63b65e4aeb3e72afa5585e56d15b5ec2cd57055853aae21cd301e56d2acb53bc2845581fd8b15a1895b4b898169c5e45e565065d89174658ad5b5bf1892ae264a12d455c44c284bf6fcc13b4b90578d31ca67c6d0d355c32c2cc5696d0a555ce507d1572b4e12d415ebd89117b5f42ca7680fa4995a32e44c83674d68cc9b15b4674664bcadad482f2568ab9667285bcab96670afa5a85683b96a2f217b1e4f52bc438b30598c55b5a915b2ae314314930f516646afa6989216d02b5972d5b12ae7b82f2b696a2ace5494d50d28ad126c597902c5b15b4bc9a134a2b4ba8a516d504ab0b90b92fc2a4529562f82b4b5037996578c502643c95a3145c9a628cf50c516a778528af1521665b45696a2f2699c23220c5979204ad0a32c4548c63225fc6298b0872ea56d9d2f23c8b78af16f2d5970bf15662c59862ce099d2f24e4b51f4a53957d0728a91722f83bc76aca072acace8ed0e11de0f265ce55f48306a9ad191362cb9665e56d2d40ad18a579ea322438c89660a09912b4f5072aba98824d79152264c5166ec84c48715a314132354569ca384b30b315e2e4569ead69a6df85c8ad0568ab2c414abc98a2d4ef05fcc5b422f2adafa564264569a12fa5e42b2684bc9022659d574e50b32f231418b5f55735a569590c5574e117930a5d46c4bc9912ea17528d5965c564d89756b4ed28545))
(br 146
(k 6 9 0x46942314a695614d2ba508cb354e52bc2f2284af03255d5e42ac5c97d604c1199142294304ab1729c8332519420ad5bc2b446a1e1795b58d2ace503324cabac082bd5d1122e45298d5b4b36245b5393c4f5)
(br 118
(k 7 9 0x6645997517518eac8638a91452722e42e4b6a7254af21c4a096acc8f20a1524ab2825682ad79314e5384106568ab0c4b2e518314ab15d0c5514a31e428c1c479304f50cc9ca16a5d41f453982ea8b50c543c5e4ba8fa29a15c91394ab17512207d2ac1f4a137e60821e50ab21593047d0498ab28456cad244e5354282605750bf2ea608a92e513)
(br 160
(k 7 11 0xf2cc8ce95ea282daa28aeb323c85b59d0ce98b65d5d0ad4e4af384ba8574b68f20b324c51b2e15a354a50cc98b5642ac4c9eac485599728a32e57aea7285c8cc872b1a468cb97a1922e45a83d4ab166c5aba18b2bc7a82ccf51aa3c8394b31754c4a55b4f105a8c737416d6c4cf8b51f4be8a13165d4c73745c82d456b3234c2b4b90b51ba639c29c8664d519931269862c2ad9d664e116d1c22e4b557513)
(k 9 16 0x1826a85094539428a3946094256c28a1ca878c15957d1923e81ca57a1e31cad95a1153547783d828513354e52f4302295453165f54d0c707d29a2bc69a2a2b42da5bc44d9f2aca29ca0b69a6285390ab394f50559ca304699de538394d50d8afaa281469c8d53623e9731de2b4c09c21caad96f0e51de3522bc7b8e5384316665156b407d1e45c8d5384a50102cc8d34e46a9c21563326a9ca89ada5a862c648b91a939acc9c20d3b32b998b0b95fd5918b0e12e4684d2ab25f42ac78b521de1ca788f56653106a8c51922d4af0af16a264e50cc8993523c9ea2e5d90993160c531abf8ccae614d3845790f62d590f10c69caac8c51823243e8a708a9c22447a8f11824ca620e54c45c8729ea1ab62c0879aa31c79192ceb3270af2d68709451723243947b8c15e4dd8d5182bf9750e10f119257b3aac815a559ca3245645c8c93c460a620e795e17f6a4d88f2708e50cc97d1922e4e11e2395312d4c48518394d508a9a1664c597d384394579eabc8d48664e115e5087a8af0af3950f5640a11922bd150af2d41f4793842d4f14c4990bc9c22e46494ecb80a12645a99d5142d4ceb327082242d46e932a297d39466465d7f0af332324394995ccf160409134cf50b50b529c2d44c92670866462c9139421e634e51827a865ccf9320e5264acb1605a8795e5b10a135e053942695cb65cb6b3acc9c2558699721721a962c4c8b962427c1563047d284384b50e50698c7122558b53847a9322e5790558b331c698488b339460824c1bcab62ca1564d544d5d)))))
(br 135
(br 146
(k 8 12 0xc15e4e31da1732fec482d55d604f10c11da14214232cd50cb2fe7195eac8cc98b1970811522644b95617f0912fdad17965cd5394302564e5182768196c4b7631c438a1166bf85c97e314304a532e21d6d3c4c315d1322e4574244b93c45b4c58ae922214c09892246596d3c4af1b20d3afe32cd9058b02624bf9e2b184e5652b25b4364b78e31e2c084288c8c96f4cc98d2942722f25b4ac9426a82ac4ba727189c9e23198215a156508bc98b16d5fdad0bf97938cb797d0a118278b020a12c4574b696f28d97394f518b2f265c2fa2ead398b25c17e9c8cb8bf3046717d2de3b9720936ec28c6ed791f65f98b0baaca1f6c295d31619628d796bc1ca3046765ce302d452aea58c579f615d6bc2e4658ee3e8b19a73165b4c53c4eb)
(k 9 15 0x6ea8a5bc2f4f11b20c3394376b685598365ce302c4af172509e2ae87185b4e31d65a8bd1e22da07d30d9739541060972197564519860ac96d6ecc30f1294fb0b6986d886bce99195146ec51b161862e41e2cb97ac2834e599bb18628d970c596a89adaa0828d1315e2e40c3172dd99934ed0830dbb65d6d57412e618e318d2accb18e18e70af22e21e236460b121711e4709753ec0e530c7ab127684b8518d91ca2bce11453322bcc596abcada18e0bab32618f5674664ba8c762c5b46d46c98b634a2af212e31c0b53166192e24c913ed5919915e2da62c7a8af17231a62d1362458cdd97518362c1ea3c8b19752dacb9ad0e5b2e62d136755907a9963940f2ce8c7385795757f3540baa8a568c17642fabab020205993947195a2e662cce97f1e40f115ad0ae6c0aba1452ba3c8d90a29d63657506c8c68d95d4a5354fb030d75304568cc9750e538c2e43ac619e260b0276aae3325f465cbf98b0872bc196355bd17e3cada0f2ab8718c7051b3262dad0e32f4be82e4eb1b21467086c8508cc8f22bce130d6d5e462c15651b2e322314bcb020a35b4c0952172788758c31721c6c09821571ab1972f2cc9462e662c3d59717ed3aca0c72d41564b8c362d5917f18a0c15e41462b58b1f462b2e2fd6d1e451430cc5ab232eb6aea768be869cf52cc19d515ab0ad664beaf20f195a3325d4d5bee30ca362c316cb8ce844da7356cbaea0ed9bf32c51b2e62caf5b43165e8d39aa0e99aa3b5971ec65cc58cbb761992ea2bc59b2efb9462da2f4cb565414e4454605450c12c65b40e560465a8a5f57930c60cc682b2384c4b06ea8c6b76bf8708c09c63ac284be9cabcaba3565e41d6788718f169cbc8314569ca5d545604159634c11ca1ca71a267687197d0c09925e545063986384d53ed4d))
(br 123
(k 9 16 0x63945179594515570c71ca0e5634a68dd5143ec599e2a182ad4f2ba0a531c559ea6082aea798e3841f618ea797f55c833425e4394a51b2a19395141ea294c71c218d55cbc8a7a72a29422ac7c95a14f156b783154f15d1667a9e214f282728a78b52825295d1f2a29960d898d1f4a683754129e9c9562ba17f53ca0a726385047295d1bc0fabaa9e0a116ad799729e3d82d4870625392446c95d16a559960bea723946c86596abc85098b05aaf2beababf9aa8983d8142579aa385430a109358c384b1a72083352cb86a8c72954329a4c83854d0cb050ab23e8af057afe709aa55d5d1992fa2bc32c1a624d79316bf9aa0ac9aa528c755c17d28abfada17d2da634a555d390708ac8e165c5298e15aa280f65095e0830c624ca1294d550d4f0c715e294294ad0a1957126509aa7da2a07d2aca28d903e8284871665e96a314f104b84f8af156628ad5fc2d45f8418bf69c674cb02fd4525c658bc95618a2d4568f6bfafa6a81de2946c95aa2820cbf1260f66cccb3c42d45682fc83126529aaab87a81424895a7085b4bd18a788b68ad0568bf5e4c5afa6a85f8f1302ab8314cb0628bf5f4d50708a52ac1a62fccbafa6a95aa2a728486382aca1b1a13950cbf9aa19663cf1055c63a726a8558a1364286419e252a9e0c698211a2c44c9ca0b7af26587b364ab0c103d8a52ac20c528ab126509b26385e4c105e4c5922304ab06456d244ab9429c855825c3d95a509b26a81393126592231cd50a695d1662658915d464b10c0a324e4c10c08a52ccd93c4f502c49116a294ab0ba96d2ba559b208d5b4b297932e0f615a624cb2d42d4d90b555cd50ba8b55f42c42d58918916acbada574f142525)
(br 119
(br 132
(k 8 12 0x5b416a1fcab1f4514b798a15618a4c4ceafa14660ccb8791f4ab38dab306324be83e8b91e460d9719d1b35f4a55149718331e5bc5bc71b5e16a515310c18c32d45187196f28ad7942438fd8c30a11e22e45f4a50f12fac0b66322664b88be9020a73ecc59720c67195a09714abe8c08a50a70a710628ca5316be9e20a718ce33055707193e30c558a28c116a67ca712e0633c4718789622b4e3186438ab0b103e98a2b4ab06f0b52ac609c64b9461da5f42ac35651a8a5f478b5a6047b0558fa15627cc50f10a113c6bc5085c8f12447f21c2f2be83a8815141f4e325ccb0508d091abe8ad16d0ad2fad08f2605574e429c21c6198332c62cb697d55c3643643149732c3647b06285295a6c58b2fa5195605a8b1394528c128c2c4528648b51f4cb0ad302ab9c6157146be8728c11921465a86498a19628d975b407d2c58131214272828d893155d3c525)
(k 9 14 0x5154116d2e46182da5c86199610e5194238c2e431dbf05c8a525c30cbc98e508a29c6bf9aa0bcb32508698c115ac68bd072b2e0c72b57959428462c1465a8e55e5ad0316dd9465fcbc8fa0ab2f2518bc8f632ca165d6d4e4354528ae83547930cd30970c32f23c8a53054d15d16d17ad098d1bb316b78c58d518b53cae8fb6a432ce355c18e6c8f115917d604c698214618e2d416f21c5596a65ac618e2ae3182d4c71e2c08558a309931ca53042d41ec538ab2ae48821cd51e22aca3394c3010656a866c8cb0ab3c41ec142638f16046c42f258b1a14eab8c604c8f11b581332214c694a60818c8d29c4394630c4182c44cb1a15a6c9561460b12ad8d2ae718609e2729ea0b68a52b2364b55d428c2d5ad32e728b180872d56f6045298263858c5196a0cb21c538a33043043064b8a71465a9ca71832cb518a28c50d630d08fa0facc8c9272314c13c4eb49455c5f45d4ccadaa78ba8c5aaeae81421e4be98607b25d7f3541991ca3056d2c6bc8514c597d25c63a9e9cb2e17230c3ec25d7f0a12fa5fcc31c26a85b54f0728c10d5182284c31c2b6af29c8bc8608bfb16618719d6a68708be9321631e42acd31825a81825d4b91d64b8c72dea786a8c73ed436b417d25c63a8655c1825f5570634c1332aca862ae6a431c559c65f57553c25c6394d06a8ad2fab18559ca18e1b231ca107d2d4c150d7929515))
(br 171
(k 9 15 0x30472afa2b47a8718b95641c6ba85b4f10e316d3c4c14e4a50a91e216a3643c4beb4216a3c46cadeba82d4eb1da31c12e5a9c62ba789820f53c4e56043043047a8619cac686583c4f50624b5234b93055d1755341a6394634729a1284baa8a0f92ba7d972568ce8a79ba53462c5c8ce9eaae82b8d51e231c15acc98b57417f3556d29a5744c9f634a729992ea186de9ba1d3316ccaba0d53ed6d53def1e431aa28f11825d41423e4ad17a7d81ea568f114539460b1a17a2e5bd53c0c6972758e31e2608e52ea9283d43c4719ca34e31c71982c6abac08b68ad0ce5d4286314dd1aa304de8568cc98950c6a9ca196355a9074d99182b6942a78ba8302639d63025d4e31753c4c1494a54646843543ac618d5172ba82e4e33054f1f60eb1aa16d3246a9c6087106318469266081322b4a138c2da634a12fa6a9caa794a8a82de789423847d87098a0a324a508c5394494608314c124abe91a18b37e624d39c60816743d4384439c6508c51f6be95a0ad99d2e6d39b3316cc8d3b1214210e568c56855d0728c55f4166b697d1e238ca30c796f30ccb1752fa1dad884390212e21cbe97212e7195a0ee62cbf834eb6b520b324ca797f5f4490a310e25c2e45a926719aa0c51e2468ed0e518a57414e2e5a736630ced32c674c29911722622cce319d19d322beade10236471b4256bb23c818abe8ad0c12e6ae9d636a614c8975142768d909f15d33a31846860aca499c605f4b5304928c367433a5f4bd1da18662851a4a2fa3b462982d09e2c082e4284f10e56f4bd0718f149438c629821866a87897a09714e1922849338c6a95ace8394ad06332c609b30186dbb22b285edbb166d0b160eb2fc5384e4658ad38ca118962c598a7b661c6394708cf9e217e6a926e98c59cb1c60c55145146a9ca272314c08bd1427884998b2f67197e0569ca385451c63c4a767416a6a8ad3ed7d29509)
(br 146
(k 8 14 0x3b4788e31095bd750718ed5d4464c1212b28d385a8e51c616a2e4f16055d0eb0eb304728638a91e2ee8ae884acad387555d14abf819c4b8c724c618c18fa0fa60d970e51e23ac630f50ab3c67194a51b1615618e32469c8c8c9212305bb1ec65972758d50c119276816f75589352324ccada2da5298102e484891605bb192ae9e2628664ae8519820f628cd93d46346c83d4a32ac32cd53942a4609da065d8d1da3eaea0ce31274ccc8d965d6d0c6b12312cb8cb98d3421ead797d6055d3c4a10cb9ca66474cd79bb076b5e17264452b76e5aea0b9192192758ed16aba8d9075b1a1da3658130565072b7a182769995646843aacc8789b35d4a55b543)
(k 9 16 0x156728559da374788574f11bad484246710e719c63c4be8ab3625146c8728f146438d150ed1ca38d1307f1b30f6d382e4b50c328c3c58d076a12a290e1096c4bd878b1a0ed4254519daf2841563c599109514be8758e50c314a5580f276b4e5f4b91e2dd82fa4b9d63b478992628634e31b22ba15b5f4ae9c62f46c8ae9e284a6219628c28caf1721b25282b4b69423747ca3218a3163ed7d19135234ec58fb38d090cc8ce07b2d43a643946364a118a31d130670c765c698ae8f16a44543048ab32232a28f1284514609f25f414238c6718e2b2464848d6c583642e4d325c6383389746425d093ec6b4cb85289f1461cb5f47192e65d090488d59463385098e8982122fca318d394670e525c31a3388a98e699976ec2127697d684664c68cc8e318ed5872d993623566c5452facbadabcafe6a86c40e56b5bb1ad37672d975bc2fecc98d5b5792ea05cb5ac68cc9ba1ba5b4c585c8c917a71aea1c631cc10a50e32bc639aaac8644d087cb32604baaca15e3941aa305656b4cb8b29756a58d0c09713c4294c09ca5e837ab89e2354664d0a8a3e4ba9ba8ca860ed15a46489aea34e31a789451a75d4c50635a752469cddaea514a11131ad2b45e8ed5e4234c88578a114a5e830d7b1b231c719ba0608e528c79cd5b1a375a70375cd69cc544c3c4312c59da84ab25f45147897d0d49cd69cbeb7611a3c4f51ab3225fc362cb991514be82d48c8d88c706396a2fdd572d7f665791ab0e9b520f1425b165cc69910172c4991735a72fadd86c4d58d5afecc8cb8ccb56226c6b4e644f51b13220eab96bfb325f5792843762bd912f2635435b539)))))))
(br 160
(br 161
(k 6 11 0xc9b225d418e7b97b5942bc2e4eb1ee3843559f15a5885c8eb2daba8f721a3c81c2cf9625d47b976b08c999f33206e9766985d4ab67d1f03ad9967ca78f7435590635313c4564ba82fad78d93d4f749563)
(br 177
(k 8 16 0x38cb795a0f22ec899da37405bb5ec6871b3a3dd091de6aa9219621a15a1667282cc5cb062b4fb5742cd7d2f23325659d354868ae90d15a21aac8bf32c7943c6746e8ce8b719d6acb51791ba6c88787b85fa1e5cd9d5751358431c6bc5fb4e0d55f5790dd1aab085e8d542434cd78cfac25e50d05098e34e5f4cea2635660d610bd1b2bca4e2e62e62accb16e77a7208716e758c31792b25d4cb03649c97a3b55931a5d5270bcb0665c5297543c18d1b2bca4e17a5f4f53dd25)
(br 167
(k 8 13 0xab64d8b05f8ab1b231a365af2846353132c326cc80e328daf1f410ec99f684864cb78a321d190ad0c92da509312320758b95ec4399325c57a3e65a8a16d354196b68ed47c86ac2494634899bb34e34ec5815a8f98b58417d47d613166a90d0f614262cd0a8a5f4c59af424285130ba9991225f9af47ca306645c8a52fcd7a3e44ccb5ec2bc7b8b090d2f22ea65c7b0e3316518cb25c2ea1e432cf7585af34e18f5846350d17562c5d44389915a44da734dab1752f24345e56110d5645e4644baa3e4343062e51f21a5e4898f758428486ab25f8644ba97644c7048f9792b447c8697905eaf22b5135842acc590d564d364d39)
(k 9 15 0x7b91f05e8ad31c2f467cd50a115a63b3a17366437434c5f8b7354b0b3a8991f41c15e7b815e395b73565b99f47c644e095917d6c42fc568f50cb15a3e8a167417e67d9905fb3a3b46e869b3eaca3e0d367cd5af283a8a49407b67c791a628a1462b4588e335e3e8cc8519a767cac9428488990918d21a28a435cf35632ecfbae16e72cd30354a28c721a5b90611318e2bc6f1ec3c478cc734e51852996d79ee0d319933e6e98e3c46fd452f20ef1c25c8384c71ca2b46eb322b26447aa8a50a0e3321ca674c887297e16e69af66ac33a434c195966434c35e25ce5332c1872b22bd861b5609734e5187b20ecf8f21a76ac34d9105f9ca2bd9f2ec16e434af06456d514e52951f4e4644cb98b35e3dc8c85b55d0c31421861b25cb16aca1e1de1b2354f70ac9428c8758d92ba1ab5b55943ccb087b1628a8681c2ae8354b91ca30c30d8b5b50f21a3c82fd0f2ed611bd21a2da43cbb0d91bd2da72ab256d2504c50968c64cc68b295d2b251b16166b68dd584ac98d1e2316ae8c59935141cd56cc29420ad9ca50b824c40ab64d8d362c5a125f88498d1095140b75d4dd99762d5d2c2d7862d450515655f462cac9755b42b26c58b3325f55d1e42ac2642cc8717a2b463462d4518c55a1230cbb34c5d4c181e23958b5b561062d9960c16a30cf11cabaaba1755142ccc59e22f22ac37a635910a55b58319162ce55650f41d6f))))
(br 185
(br 171
(k 9 15 0x15d16a2fa848fb0dd1e23ec928634be9e232509604494bb199302172332c08665391925daba342605250434f1192c08b8841b1a52a12d98569071392045c8a683d8970fe7a9633c40b3424b19e2374698ae2323027d85e8b31ea2d4f131cc31091270ed2e4929096047582fa5a878a4a41884966528d188392515c759761d35748492569c5c4b097d2124e4a68a694a2922e4a68535253c58109ca120bea127894a17d4245f4d36045730cbf1a11b573c212ccb4e1814246fc3951f2b6d38384b524a3ec8487d925212c0bf63d8176b698147c3d4c0a4a17d1255c4a530284b6614e62c2b5070c147c394b31091ca514f5145534c30a734e1316dcdf8df91f69c29c7799f131212d1bf63d8a28e52123c429c8f98b21c354788e5534c328c4c4848cc864a12495a711f0988b92ecc08eb3b4928568d52e25b4c0a12d984e5612122722e48489951426265899146788132788e51aa5994d2942e4a68f1604c32fd9103ed631ca21a84b4e30a604c8a8a1f60c51f6df993425b51992120f14242ecfb24ad38df84948485d8dd1dc31ca76fc77b4e036ac0abae9b3e34e354424f16fc87bf63d88783d4d30c0b3a574b69e262c6aa120f11aa2850917643ced0c721e92b6622a3941da575992e42da5299d2ba6a8508b326236a84baa394d295d1e47d8ceac67883c4508fb67cbf8374698fb6d5bf31c092b8e5759943d8b30da1019d62dcb1866cd5d3463c85a8fb079db362c5b86a8b769d5d2ec16e3b4790ae932355b305d8b916a6a8b71f63180daa2a0e3540e141c6aa8a62d4d30cd30c099928a769a318614a3b4618bb3545bac617630c52862d5d1813b4b903158134a6655d0758b91e4ed3c4c147d59)
(k 8 15 0x186779a720ecf87896139ec19130d52c20ccab2584d50af1a66ad4d47c1792c261b3e0be99d284bca12c881e22fd9d4255941d450b918e0a3284cf834e509bf675593c41425e59f464514d396118e37432ecf8a55645898a2fc33e62a4a07b67c56599191514a13c50703bc838f22ed9f3568fa720ac97969c2dc7cac2a2925063b321aa31cc1aba43416e5a95d2f230cd30c31da0b15b4aca122c2929e29ca4e1cf1ec07898eb09862722ad1f1393bd7f32621e2c25245146045158d43c8fa9ad697e1961e232cc51421aa30465a2a2dc928ce9851811f65e56101b23c4d53edab53492a1e0f10cb9da86a72938a293906c8618c299d514d31e22d4d50ae8c330269a7229a2ba9c8574770cba8a2d4b70fb19cd52ad7f47d590e58ab1ba9c8a6a1e89ac62c615958c5e4439a68a84e579076a8ac88c082ad9f3b55947c5641da5e5911795654541d43))
(br 190
(br 137
(k 7 12 0x1827b815643c99272aeac6a6830d75069a120c6a1269a0eb7a9200d534d612eaae8558de9ba15d355793a6d88bcb1a69a72ffb261756bc2846283126aaba4e4dd0d798e18d28462986434d36ec435935ec10e698314e51d6374cb5bd4f)
(br 123
(k 9 14 0x294ab98218e2fcbd42408331d570c157455d453d429411a579562de7a855ca18bc9430c52f24c996a78ababaa29ca13953c24451851a8a1152546298e14d53cab75c286568b70931452722ba729091ec8109303798a5189931c29aa7956d79c22ca584ad94902c6659572654519950ca4b2a04caae8a93914d2728caba1462723e820d390af32cc50a30ba8f624cad05bc6f514cb0518975148350c4e50d0519391393548317e26265a2aa79ba05290921ac9817564d9731498996a781463554f14f494a5020c991025a8d50bd2ae48820d572b627235545295092fc20e585271452ae2ae86a9e1ea5155d0a51193d493a4a065aea41c9ca8a2fea485ec6ed6f5d4bf93953c16628c811220c51e43045198b2948355d0975c0f632c4b8ab17e2ae86a9e0c0aae7aaba29e095162ae86055d264f549417f58cada8a5240ab6ec3d8cb5d49ca9e1ea3146a8a4b0218a2cc20db307d24ca555d096bcf1070a2a09918243ac6385432b620ea29572d42f28394d2721ea6055757415a17f27250a2a708568ab3d54f16305247d2b462aea142314292568d51e46bcc88c9a9ec0aae2f2314674bcafe18a4346a8ad1af6055719318b1aaaba9e9c8265652b604c96a2b4628d51e410e2b5916055741d0934c1453265ed09354312a696158c16e2b46a94a16e10615a4994a1e2c0a12ab82ae4c8ad294a2963018e2d50d58c9915a988e150cfb)
(br 186
(k 9 16 0x8cb46c88d1a925756504e5455fd6315d18d034d0765468cc31071e284a4ea4832aa4a3e29a1a68f8698f141cc31074254556c2c62d51f1950993ecb79253bd431610d0ac25fcfb24a0ad9a16a47cac2624c31bb316302294e503bcb51caca82e4728c95855d34c2b662d950e5574dd18103c98132cc5b2a302929e293856cc898b4641af316c695b525950a90a5524d09813ed450ae9964346a464a4a28a6046055d0b90f12940c1594d0b5ec0a4a8c88f8bf18b062dc947cb796aca8c5aba1924652543c2ec74cc58548c696ad796e1811af17e54aca68525032565604c48c498f23e2ec50d812a4ad3eceb0569423143225e90d316788408c10b72c4439a610e7d8132728b10d51c63bcd31e2c88699952dea48f218b25c2b46298b2fc314c587d1ca12628cef063cbdb22704c4bb671b5e18a18b20c5ecc8820cb1146a4b5e3e9e216221cfb29464581425570a306494d3145c92e304192528648c12b41824a8a3315af0a68ad3145c8c12fc1022acc31aa157196a2850832d452ae28cad354870a5084902354ad2fce51572de14625cc5bae7782d4514bd8a2aae5bce530c28647ce52942fe5bcbd8d996f2f665bae2722f61dc4b88732ca1b5e579ba0c99a35bca310924a24ae9946294759252126298b2622de8682f46e9963551f2fc62c8494321a084ba25355b6dc644dd997286b7847c8496a312868618b92124347900f621c992d4b91865d88c98b199494a186a8a347ca555dd705f9966ec518c715b6dc2126a8f9996192d19435bc6545188728a24a304b9084ab65bcd08c31e420c3148f94638c47d89396342494c329472d8155daf3c4684c683588a8c517a5c88750c848438c312e2ac6385c909186788f910938cc10314c5aae848b92861022c4e5060557424e32b421c21c7d2de514514af0ef2e421c868c5424d534c18155d1506045daae549092b42d4a28f10f1424d53ed4f)
(k 9 15 0x2fe5e539069a3e43d4d58c34c4257f1612fee5815aca9255847dac610921abf85298107957492b5e186424c09a6d9aae0bcac65851f20e32a34c9285a9251f6e59b355d4309ca8a14556c84a9203ecb9212c9aba232a281ca34c84b426357b0dd21a23eb6b265e5391091d6b7a9e1390c6afea6ac60fb5b4bf8bfb96161574b692516d425b307d8c35856355d9f2fc0bca8ab296150c182b08a6a8a3426040c7a86bd99334d6d4e4464699255bd4f0a690920ea2884adead82e4d321267c1a6a78d78ad316718ef1ca69a123c83bc5b90631a56daf21e3eca50608ad53c3c472a4a3ec62c868c931ec590d34c7da1218247d4f18f4257b1f6384d31ca3ec34c648fb4258b08fa9e3944b86990d4255b7ec6308492e12e788a790916a3c892976212605af12543c7d8f61e23d4394608de98d332d788f9a6a78634f116530269a12d98142424f11ba1e2374976bc0dd1e5190a14245351f34c1ac658b343c7d818943ce50fb424ad0d341c25cc162cc355c50c29a64ca1a8a1432f2728f14e4b7a9e23e5bc29aa293953c2123c8928c5a9e4249755c5149c8a2939664232a28ab96f53ce5374189394cc90918b0f641aae584b79e2eb814d286a296f2b450ccb53c254658394cc95a32d4f18b4945ec568cb1e32cd0955c58428655c83a8acc9390ada8a2725bc38d5753ce537428aad8c08a78c33942cc62cbd8fa8499955cb79e2d780c349430c929cac5aae8794614d20ea281e284ab6b78938b093914e72834d453ec1994347d9d6928ad8265450f16046a9a632a494658d5394c30608ad21a3ec6d0c928438c6490d1f64681c6469ca3c4791451af62c568c58b22cc0ee6a8ad3ec1429c8bd1f6434f12941ca698fb1e2c0a12ab8b083957929aa288f847d935b5392de0c11f61ca3eca53028c9250d51a6025db330ccb29a354e547d570d798b1aa3ed5724a3165e5394254f2fd91))))
(br 200
(br 135
(k 8 13 0x3b559032c518fa435a31862b276ac22ea62c21ab79650834c46589747c4c5656cc5d464a8a2e486a3e0e34c56524da31451e234c1723245a9d6354324534d0b46a28f15d4fb304cc97e47da70a3332f1824d595ecba82ca5b92e30456b4612e2b4304568eb2fdb30bf0434870ee24cbf30449c2fceb5d4bb06494d1ea1463dbc63323c42e4bab4e514684971592f6da92636a5d4568c08b91d62b4bf6cc793b460414a2944cb024e5af304e304baea788c09ca1b315ad78ba8ee3466ccbf3ac31a12e28ce31e2608c09ca7aa4a20e3042ecd50c0b1a7885d50715a2ccd8a8a0ed2e4b28c0ac23c423e3d4b6b325348ca8a0bb302438d31812fd6f68c1625bdaf0989961312e4ad1aa5f8ba8cc93e584b78b341d7b06c5753740f96c57520eb68ed17515a30415a3c49c9ba3b4797645fc18c43a3e06328c34c8741cbb0f118216f3c475aea32a2cce52958b30d57)
(br 140
(k 8 14 0x5e42d4f7061a9a584baa3e05e47d6bcef0cf97b6fc5ba3e9c8b0ade28a28aac94d2c20529322b42d4b7514f750c3162fd25069d8d1d6c9831dbf62d4d19664c355432c2bd8ba8635750ad295435bd1517f16550c146528bf1a615a2ca6a9f6c9a8a3262f60bd2fd9347c23ebd83c51f34ed4ab618364d614e54f07a90938ca28ad07c95a30461925212c585ea8614614661a3e15a7d9452c231c788b356cc58708a28f130da30619430c5986de8ad3741ead78a28c147d4d2daa782b59d0c59aab6a1216a2b44245c8b115a30cd53ec790759c630c5c853c6197a3745d4ad34c374ce98d6bc31a2f4b724a2b4fb60417a29e495bd18b24aa6bc61222d433b66175332d48b71c61936750924a4b88494f1860d515a848c30d54943745694d62c6b028c8d15a8496614f64c5ba3e5f80d56a4baa9e6e838c5ba1230c92b3a1751e2a7925535af03c4f72f42125e96e1c256884975354fb29557)
(k 9 18 0x5d49390d186ca82e42fda947c619073b4284284719bf6743dd0d05097a05d9dece9cd1f43dd0d5d434d6d42433a848ed10d5847446496a395091ba3b4619611aa1ee1de2cc86a121da8fa721da21250a0eada8a5341daa296f24aa18ba82fdb7069ada3b4811932f6c498d1bb19628c5f8b698d14adb85f8a30a56dca13264ba720bf286b6a4a5bc4e44e45d56f1756bca11391754958b26284a9e14e13143492862d1f07ab1a92b665d9091cd146534c68ce90d31a6d4a6b665282f54f0a53161e50929a31a434a6a4a3188694d17b2126ccc9b6224a14f62d1f2ec534ba828d0931ca51992ea3b4c999d18b4243b484a1a5347925c2622b2424498c3674ed21a5340b95d405f21450aea8497a2124950d18c5b40872d4cb182869252ec47c61925049a125e83951f374a68424c10b8b1a92a1a5284958d13147d812fc53c868c314d4942ea7681dabaa12ce94d1e424a3dc494c105191a31a28c7d18d435095c41865e8619baba94d294192ce8609252121924259d186b798d29ac0b5e0304ed49c5c8f547c868234c098233a126142c08b32f4b6a0e3550934d571751612f65345ecd553c294324869ee0bf1ee5d4849aa50d4f51451414aa28f13542e4332192ba8f72dc6647b95aa28294c09592d45d4a963478a1a0d5294648c48c90e30c93acb71aabaa2a2da0792350d17a21a7085c90d0c71c6648719c2568438b30b324c6185b89704696a25c930c630ca535509016a6056531aba9d61750d521ab286ab1a529814252555cfb)))
(br 210
(k 9 15 0x1eeba81ba4c8ad0992845b9eea28a682ac6a8b75654321205a98e3c4eb1869286a94d24a2c21e2639451b24c8d543492a867b8b08b085f9595154d47d630f72ea4542ea2b2bd8ad455430529b26c42ea58458593286ac9715ec2fc7ba8a1752e418ebaa12ae9aaa786986a8f15d45145c85c8618b72ec364b194a6aab20a53dc152baaca86814a6a8b756468418b6a47c97621ac0acaba8264dd0d5294f7454564ba8f7495570bcab241c0b70911e25fb5ab0804a9b27d94a44db51591daa2835a619136245d5815fc11f6ed591ab44d61535631311722945ecd9b420d19d6b0898b16b28758b930a4c424e5d9891722946186e8c30e55753162d6f03557b3ec928728c105f9da0439aa41c5baba698b296f5d4bb14ac5831676cbb3b4605255855955d0f062c384ad3465b9ee2fe0eb4e57514d1754e4a12f229a494bc82dc928a11a66386c8dd5141af574f5212294f14e4f70789992ea15a5fa7219f5746185a8c315ed68a55151f56c16aac829a52a8a2b27a9eea18156788b95746a996ba81a67bade565430a295a6340a33c45cb56aea723163c4c694553406e9e265aba05d4f16ad5d4e5a9179063aba5154d2de2b2a18514d397b575396fc62c30644d395e4a185d4ac94644cd50b79aa5e435475b161d62946aa3e5f85e53929a44c2fc2acb79613dc8995a1723c4c108496f5d45ecb7ab22f221d13354d316114550c514ac9aa7db260b0989302d695a63462c5e98d5bc65c2de634ab17e2ded794204b986d5b16aea4aa7815aae9720b51cac594d0619ca5eab23dc1862eaa79ba1aaa68ba9591752b26184c9593d42dc519c2ae8f214f1c23ecf70584c32f5592ea18653cdd6041e2514c306e9ca5341bad48ad5d43745f94d0518bf1966e94d6bcf753c5d43c4f73eca555d19)
(k 9 15 0x17506a87096a1993c414678b5269c7aaba9c8ca96119f574619795155b145050830d7f354b094d51418d3ac7096a31a2f5094e42ea67d3929aaeab67785156124a5744947896116e2cc5799f4e428ca109f6a4f529a78961574b785696105baba9c94d2f2a2ab60fb3843eca6a8aa19ee18b5d4c08664c5a72604a29462b66584e58b2c21ec0d518e3592e51865c9732dab0ae98d2ea9c85758b6ecb085585846747c2baba94d12e5099650d7b1a10aeb761ba7caea5846ec3d8cb0d8b2e2fcd68eb575255bd4f07119956c56da90cea125146094d2941e2354b0b665f87894518b2ba5c862da917214d30d451d615a848f21652c2ae96f37a375810b71ba29ea694aba8146a7878a4a7a8ae83163c59933aae9ea2e2574c2a123c8c68314bd1ea264634ae9c2638ae89295d3d4f160428a4082d8fb31c5d4a69e2529eeab8ae841c5fb4662c2dc728c360c0c3374f91723242dda35d5610ba8ba98618276a0e1861d6384ed5854905c97e0c332a65aea1863065b830c7db061bababb216a69c7885a8b7324784f9332d6ac22e26a4c08c0afe1861861a930d832c45fac2a6819c4b986061b5a5f85a8dd32a3ec76aeab08304f15354958c6ccc58c58654c58aa514b517b3167d9d61023c4b79860e52d47685958b4c4434524ed3ac3ec7697231628ab28f13420b362d6f30c316ae8ed16532a684c37bc790e99da3c67d8c33665bc34ed096507699230d6f68d8105bcdd68c62cc30d516e7d8c58f1494a555d0f)))))))
(br 160
(br 124
(br 162
(br 141
(k 8 13 0x3894d0a698f374af1721a665c8c99a5b419a284989a65b432e6e8ed3ec870791a2334b68b6a321862e43f8af192cba962bcb18b96bc344508b952c5ccbb0a128c15e2d4a11722f228cd102ac6f384bb1ac11a6e83e88d16d2326e95e2e4cb015638997384cd08d0fa16e669ca232384b69ba599ee49c2f25cccbac60a11566a8ed564ba87085b4e116d354768f217d384d11a12fa3b59752d0703b579342b08b68ce96d1da0a73357959583024c649ba5b4af0325c531e6e8ed21c62c5953118d2ca684649f666aea1f633634c768b70d29a653b160b933416e6a9613b5795653f)
(k 9 14 0x5b4c697d1da564614688499a10936acd5066def0a12d4d51753957d03459b3545f4e55b42a45d8cd9ab1bc65c5dafa2e664d590ab0ab20c518619a22e66acbb63cdd0548d10a96ac790a13942e450aea76ace32e0ed326b3a4e30a59cb685b4cd16d3b59316e698cb16d08d19a70834ccd172768768b699a5b8cb58456c19f64c5b9aa698658f51670cb5f4d519a2dce1183030ced2841867697e518729962fa2dc60d3f0912ecd55b54d0a10688a15b42854d59c065b1eb691a2dc30a5d4d516ea69ea16d16d344599462dced4e45f430c49ace2dcac82a56d1c25f45b52712729aec8ac8c9afa5d41aab39755b5973941a66a8b506a8d1564394d132e67567296be91a3161a216a3448d172b39755b431e5f4e11762dcb6a9a7a8cb81aacc85f9ca5d56749c1e4baada76a0e8785f8af0ce8ed59d3f03e9aa7b87186492a28c634468519da5bb2e1ca5d419664d6753c354508d108d2e4f705fb061832fd671ee5d53f5b42b25f56f041cf735407d3dcd51cabe8c999b5b416e4385d97e2ea1129f94676ace93a4a14231e2e47a8599ba095126c98a3334d516e0ce96d334b71ba19d0cd5b47907d8668a359dab2de5e53f35561072afa0d553c5b8a31ee2da9f8fa15929e28d971a21675b53f0af1667b91a9282dccd0be8bea9e2dcd51e4688708d1192374548518b73353f53519))
(br 146
(k 8 11 0xb51b27a8b195915252d970394ba8d952cf5186b68a58498c91da4a85f94b14b59d6d065d4b395190bab265bc1b2688365750b52e59752d4353c2dc5c85ba7216d32c28459ab2728d93dc15acc8b92d45495a2f45c9d63b5750d11727b83245f86495ade96d17d1cab3ac20519c619d2bcd55a42ce6a8e31da9c8d90cf9761c6cb975179166b79caac8172634ed5d42fa768d517d5a5390ab1c65a83225a8b98bf634bb1752b2cb9ca0952b42fcbd3656349c16758459c59d612fceb1ea0b92e62acb765c2a415eb08bd31a72a3218b1672b5bd1671672b42dd8d0b731ece8ba9dab1a4e05c96753cb097e316585731f60af6442de519921527683ace56854b5b53f)
(br 166
(k 8 13 0x13f394306728dd5a41752dd1f0b4a72635070ed0b48d92dccd4fc1da5a46e92a3d57d1ca0cd5a42ce9f9cab09560a59c23d58f03dd1318b4fd8d1a70ad23250d7d5d45f415abe98b16689ad266821e5994315a668c314b2d24fc498b7384e5070a3e0c68c6a265bbd2d38b383856743cc691f5f5393542722ea0d52dd394fd1338c2264a87093f29e42853cb695e2625b5135d45b4ed03dc5b9c26a9b231e5f45b4698b70498b74fca78f7384d50a91a676a721130384ab19d34d654fd8d0dd0fb4fc156b694347c5ecb6a9eba99a15a2f6be8b197b2dcc194b2d2508ab19a17b694baa6230c30c55a9e3c8618509c25d8c68c78b73853f3951b)
(br 122
(k 8 13 0x16d16d43c8c828c34c951124650f24e358b7059cd323228c5ba1e598aca3e669aa1755941ba3357553c2eab48e547d4315916e0e128ca18b702dd0f5d4ed59452d6d0ed10f5959903b5cd69421ea59436f42866e8b717a1a676aea06d2eae28489753b40dad297556410f6955907697528d4b62d6d35434c5b8ad2ca16a2f45b8ad5b4e34e415a5585b4d536452cac8a595672829643d99595390a32da24e34c5b96d2d46c85a58b0b2a861a6a596a16a5f450ca595a729561da5c8d55d507)
(br 118
(k 8 11 0x2d4559726a8245271a50a5a3634cc313f3acb54e4584a19071c50d549c52cc319a8d9ca27e34262c3894e2dc7d8538b334d8d46ca181596953f5841aa93a0e32260c56456a4e2c65eca58d330c17b27e6994e66a36728698719d61991aa38c8dab293a72b2846d632ce0a346cc31d614f29661853d1b0b346d4b1865aa260ad584719d6b682d4d51c61a66a8cb2d47298614218d2851b0d519661a263ad591430d549c0fe4a847c7da3650cad14b41ca92e405596687859cbf49ca19aa2dc50c634b6a9e47c674c58fb4fc4fc16529d4349d9b032e4fc9534ca73951b33575)
(k 9 15 0x152ba82b2938d35d4d50cca3ea18b39991275f4c58244be8b18de939aa2c6718ac816a70975564a19aa8fa72127286385691b2126286c7a72838ba8b504a8a31c4cd17510e5485a842834c6c4874c4b55d41665ed13095322635272da6c8d08be8bdb36ba8698a3634cd2040a9232c78438d206990e5a8a32f6365315d42d45d9ee58cc696d2f69c9692ea4c4c58b344c6f113176336166a5b2e2da1c2c594341c19aa1a3e14333436465d3119aba852c7b91365d6953c05a90ecb952262698334b490e70852d9763d3f24c3dc898af0939131a45ec438a34c5750938a32f6899b20a310e938bd8538a3336a1aea669928d8838335bd0baa4e4e57d58417d2dd61059cacaf693a864e42b4122568c69ba93a0e5581c24c8915f45e849cb519a2f44897e13228c28c5658d65c2b2938c32f46696612716e3c89105998f49d9519a1431321c49316710752c6f384ad3543545ed4338c15a408d317a054b2e4398d37423234d4f30c10eba8f718d565270378a5b2e564132be9963e8518cb93f13f1bd4b2b4e105b94e2f629c3549114655834c930ad146409ba66a362de2b217a284af0a330c2b4cd35443c4fc4fd0f62c32260d7b2ea0cb67cbaa7e8fac208717e28cd54e4a187086a89149c15a5d4ab0b315a6ab2e0b515a939768382acb98975844e4ba8cd564ad8508ad53c41cba8ad29ea58508509a65ccbb083a962f2a7b2e0e1122ac8cd06aab2699730871c23354b4fd1b5b4e5))))))
(br 112
(br 166
(br 162
(k 9 17 0xcd1a510759ca595a2b65a4705795f458c58d830d599a435670953dcb70a31ee37469c2bcb7050b0a29ca30568a16144aa366690d324284518e50a146c12a878a135439412a2cd192d2284d55f48684a8519de43d831ee23eb39aa0b387b25453a326690d2dc23e0b37251b14e6690d324152649da11f2f2284d50a105792a2cc5099a43459cbc95b5f4930c73bcb988794623eb38f73542324a99a434b7185047cb346c5399a434c90658a310a648cf94276bb23c86a86a8831562dcaf1ca1c12bc3066d5675a464a1e15b60c2f24a8b33dc17c2ac519de16d2ac50a0ea5a363225e41d159d79614e0a3216e07932c2bcb759c58a1a528173334c59de16d6454f46c08546c5b8b164464c7d8c9ae62ac2dc559a6b3a3e1961932bc69ace879760f21222bc59ca59562361e47b992bc83c9790ab47d39035664cdd2bc72ace16d3826954b46c2dd0d5a40b72bc5197d1e46ea32688c898323e0b75cc7d86a9a62ac64ccf98346c12a67cab1a6868cf87699f59d0f5e414649860ccb236528b39833365bad20c899a10a2b4644cd21a5b8cb146b683b8b721a46dcf16711f14630a6451b3340f2b3a1ad299230a5b4ae8dd14a33e59c518d3185364d505b8d914a2858518f25462c5b8c9574cd4653f)
(k 9 16 0x354b752563179232a582b4e323662d3f0a5a3631e041ca146ca51eea58b718f0a519a2dc7b9675c56335427e2945ba3616e17112a8d8a58cd12a525632942dc6d58f3169f9aac69b21a61675842646c9793550f0c48264b3b12d8a7e5ed0d13f2f656c24c6350758c3b427e52da9594bc81ee4cac6c695627e52cd346ce502dd1b0f763cd50c70a320ec59612fa14a59465455050a2652c8546c4fc356c78a546d4f1962dc0b76949514a34ab2a7e8982b42dda52542dca559d0d2a46546a91f08995a28c2b45194a21e6aafa1a5254254d5584cd0ad1423540c490e1e4b72fa1892b4658b763d674345f45284fca160c4fc83a963dd1b39569066a3605596e898d941c2845f46a8ed0b1a9266a2615e1aab39768781922dd1b334729ee19a3948d90d06695646c2e6584b3ad2364a49aa2ce8696e16123666992192524ed4fd5d028d6720e2dc574d33d47697d1ca0c99ee58cc59ea5f47698e0a51227a97d1da71844c5e4c6b6e1ee41b4e2cec58c5bae226c7847c356b3a1e578f70b3a1e2ce8f8a12442ce8f9792ba3c8e55f4d505488559414b5f579052a9660ca116934ce504a9561bf2fa558d352ced0f718531653c306508d33165bbae22619b33e30c6f126438b71eec78a794b5f4d546d39))
(br 131
(br 162
(k 9 16 0x17d0b38598d56748d0d50d5142aeab209912a284d5046b825b4e55f46f1852dc2ce4282fa8494229659ca9172d88b3a72768598e08632842645a8b935415e2ccd50124af2842725a8f2be86a81726a8b5594adafa4991a0425c152cb3afa2dcad084afa30aac9ba042ace5095917276bb20574ab1226a8e51b4212b391f3740af59cad2dc0dd6c4ceb1e5645655b0ad15663c2ba4c96d33ac78b8b8a5f4b50368ad43cc33d42cc0f2618d92341b4b6aba16a254ad3542d44a81b4af1ee254d515231c559bab3827274da71ab33e2cedfb3abe8ae8a7166e2a9649814284b3615a4e4e50a107f2d5672b20a596a42859cb914e9c8f22b61422ac428ad59c46c2ad092f2a595905a8ad59d3928ced65c2c42bc51ab20790de579aa2dc568ac8b73941b44681262446d2bcd515a2962da5f567394ab02ad9d2dab389c8a95f415a5b4aeace52c9305595a5b96a2fa2c6564356c7ace0af59d1f1bc47c933741ba548428f204995229c59a72a5842ab203695621579046885664568e559c59946769a208d5f4b685f5092ce364ad0ab1975f4b6a720793924257d0af212364ad0be884b3ab38be884b3aa58578ab166ac91a6a81e5850b92b42f22e454ace15a21454a96e2852d6d4e4ed021d4b2c6ce91f1712b2254a10b5139212e88a9062cb98ab6659d356156c9b1e58d67374a5)
(k 9 15 0xc48ad52ca48a59693940b546d4b2ce34422659cb542416a29c56a962922965aad21a610f2bca5b169c9ea2d22942954b068ac217d122598ad52c2ccd346c2c23dc584122bc8b3355595bcb3824d7d0b11a2ac8344a31222143c9da31a43ca552cab3956d1131132b429655b3a024c5b9a66a96f2b4b69b22d26f46759917231d390cc96919924c0af62d8d29444c58c9314a63889863ca31565f4a50a508996abe98f055b2e50c9524d1b4e463c2acc9024d7d31e5a8ab192898638b515646c2ac63992cb8644b3baa17364451959634a5424dd0a316318e584b79672d42125588d85591b52c2e5672d4236a5859963564b398e9c9da04a8ad24c528d1634b68b48d30ad2965a4b55f4159635272d232260c2cc98ab2b788798d15aa59560a59263b452966146568599a61592d2a18598598ad5e54b2ad1b395650538a11725a8364559662bc166ac8de0acb9a50862d592ce558952dcd51690769422ccb509916f284ab0ac96d2cc5b9aa728648b9060ca598e5a8a1172768d50d5564f5052cb1a3631c9314b15631cc907b96e17d52c5b846ab2559ca3121e420cc92b22dc2542d4c916e5f4c70c916e564b93d42cc5584a9222b23dcb396e16a52c284f708756431c3692a0b91662854b0b9166285671e49335412a424a30793940951e4b531c5c831c1fcb552d1b3b59705aa96284558c70c71562c62362ac932d57d2b20991671423c96a15a2ccd90a48790ad36ae49321e46f2d57d024c792845589516a0d92d4ad2dc0a131c9116616e142599b2ac9aa1aa2ce1226a8c71566986a8244d518ecc8b558c62ccc8d556431264cab172be9ea23658418946cb09721e4b53b51301b4c737410f254c71567a810f2bc5b9aa46d590518b71562ccc7236769222fa16724c24cb735431659d7d374b50578a59672ad0f16946ce53455d))
(br 141
(br 134
(k 7 11 0xad3346c58310919a322a296958416e32466b0644d5d19333619a558c58728cd156c694571c312c68c8961514b48eeac810919d7b24c648bd9090ad0a52a56944c5ecc68528a1156848e5564a2a9e084ab2c6866d591af3361563b9591424989534ccd0d33957b033a5794aacad208756c594adb2217b56cb98ab60c2f2e297b2c2675595151f)
(br 162
(k 8 13 0x1796bc17932ed79565ccb317d0a112a294cb99a32e6a9f615617d1b5af0ab10e7d9de0dd1bc598c18b35cc1835e424c379423685d83d8c187b1b4a15ccef1a616e1b733e3d8bb5cc2b23b59f16e69a3ead86c531173066893192e298f6456507696d33419a8f98b645610c59aa1853555d0bcb9a6143ecbcac206ab36c69852c2e382cc6990ec599a179284688345a5584ed5653f02857d19a375af0648a56acbe9f62f62dabe866b165ecc9b1a2f234c7dada38a6c58f18b326be9261992f6be9920852c2519933b59153c4645587d9cd0a36dcc590e1da3226145f4b68f206324ca5316db99703194a65caf0c59a75f47689c98d2da2aca517934e688d39b165c670529973346e8ed31d4f0990ce8a11ac7d9aa14f0a12facb92632e649ba0b524c1564a8a116665cc90b3294cd3dd4b)
(k 9 15 0x52c2fa28d4b2945b8508424cd0b352c7b9260d3634694b7b2267c5ccf763c644b499f0d2a9ea58509eebe8da5643345b94b2fa27e52cb314b0bea96bc9a227e56c2ad4f055887564598930b32954b285b7077ab21dea58b362c1527287291f4249c84fca794b2725a85bca5a12c28d10b315a362509cadb8728d117130a3956118d3623bc63a96c59da1ee1ee29e89b1e2260cd21c59866956a58cc9690674713350913f21c3bb2e47d3975c52c52d9b05f19a55b1e0f723e9c9091692d466afa52850d4b02a4cd2725a5c519763d3f23e0b34e45a8cd3dc9318b23e085332e297d33ab48c888517b146214cd424c90a50b714abe8cd03e9592646449f91f16e6a87b98f2b2b6831a4e4993dc8fafa1566696611a1465599617d1262dd9105a96ec189f8a50b521d4b2b4e51092721ca0cd47d0914b2b29c8da04a8892dd990ef0b32f68f94b1468485a8b09662b4e5052ab252c51a72db8cc8b794b166848c697b3949cb1676aca32e32e05f1a2d7b065656f2e60f256ccb98535e142ce8fb02264c96a3357d17b324dd099394f70fb29632e3445d89362c316be86696e0b534559354264d7931316729de19a2d42b45190e19a64889865d8b52c0b366c69b165b8614a11ab33668cfb0d59b55a466c7d8d36358b564d514b0c1b16264b70cd8d362d593940b366ca585a8951cad88e29392e666d8d62ced4fd5d)))
(br 156
(k 9 17 0xa334a344316ac98f14b08797b564a316e0c5b7a6a8294509aaac8b769d8518b0acb16879a27a8be9192c22c21ee316528b7714c79591672b23dca5afa6a9cab6828ca50a519963cad052b4e62c0b96946d564c7ada22659c59cd51671672867bafa14314655973186ac871850daf2966a8338a32865585186396916a6346357d354332c78ccab23aa6357d2ad7315a5289f834cd547c568c324cdd0a58f75f42965a8d35b45f45f4ad2ace501f45994654860cab47c52c6385a84a95a71a1e76aca16512721e6a8e559c0b52ad3f1ca2ce0a359c66cc5a7e899aa0879aa395675f49318302d4a144c1065b4b0a2660cb387153f62c7d3543dc3546398b0830244ad3558b7a5133d4b70428b52ac58cc7050b0a16e21e43b1658c2bcd398b0d39992ca43a1eb39aa18b4fc66465ccc9aa316b2a1e7a81f4ab395590c5838cb50e32b45cace879daae81422545596e564e5028d8f5b4296be8be95672847cb994a05ca1eb38f763c52c3456716664c59ca596369c1222646f14a65afa0ac97d59d0f574d51b431e2cca31672b2658688bb2b224cf50245675b44a9590950b6ace2cca3196be8a105f47959c5f4c6ab252c7b85094649843c59d7d6141e4728f75b4a53548d08796329ec188781426a96d1568f96e67464c1ca559b139ec29992d2326b69aa5e5bd0956758f01bc698ab2dc33643c872c6f18b18d321ed39aabeace0c694a5f54f01bc5295e33a1ea595a2da6142642cc529467b8b397d16d2faa7a3214a5f5271832b2196b3a3e6e862d5905e4a343c65a960ad47c0f2cc8d343d673b545)
(k 9 14 0x59967424b494515917d17d564ab39410ea29091ca2ba5a57d145212ac8568791132a4c9434514848e53b459c6144a8e2aba3c86acb3077b0abca7e43c1b22243c8bb664d58b99933569fa3e15a3342da5747d15a2ca306ae8ad334ab39428a2ad3f0952ba3350f0558cd4fd090aea7e899da1ca02ada559cad51412aae84aade878515730caad20af2b4b9a8a6985695d43c2d2bc9652ad3f434b70cc9ca364665451631132b6ae8bd828c7bada728c596359c7bb3a1eeb6a8a1ca86b1e1ca212868578d11762cc59cdd515591bc059a7eb69ca19b4fcad8898d15f55d06d2d21a22b44a9ca31c4fc5a4890f266a1a2ce344bc9cf0cd1ee33662cbdaced38668f72ce3458f00f24ab9a668d11baaca8a4986697d08fa7eb68c18c5a2659c0832445aa265684fd090b515620c59a2666aba03946c8b56f4aeace568224ad1660892b4fb335450b4a1e4fd0d2dcd502b4ab5a4674354e516947d652da0a799a59d6943543)))))
(br 159
(br 141
(k 9 14 0xc5a4eae8d884257304890949c6d574a69460b52e41665485b4cb8b72a425c7d97234c8751416aaea4eba8d18538baaba53583165078b3aae9615cc126779422ccbaaba5842ba93956cd867d6d013c8714e498bb3bcfb02ca6e45b9523254531aba85e4b69a15859f34ccd1750d353c2ca2e6b6a125d5610244d568461466d8d62cba81265bb166245c96aaea2632e16a19a624b927209116a2cce31421712d4cd42469450884b623341466692567ca91751723c472c65ca787724ce324a3fada1895742da5e4b5199634cd064aba989a617206490e2e55d4c41c631628ca15b4b2a120b294f1463d94e669dea581dec5aba5941a562cd30c5b3a4e54b5b46649c8c2aea574356674c1a96b68614b6a124e432450aea2da788b69850a15d4792d5d517506758352cba8fb5b59f072b363966983343fa9634a49d9b05a90e1aa488ce850aea669a6498489892ea7db1a0558d333662ccd192c285b8d30d31f6c2869b1664cd51a330662d7518b0d16956151559)
(k 9 17 0x3c425cb903c972558718b944c284668a305197e2e45a8668a32ad270b314564c5a8ab34c19a518b5159172a296e08716eac9891728785b8a51720b7664284698b7524cd44cd5067cb92926683350944c19ad28b9564334489a616a7782b28485caea33447c2e513212ae8334c999b172da98b4256751444d0d6945d442466ab20498ab2fcb9a125d5135b421a75b125b866d09172564ba85aa2662423e5f8cfae6b68ef32d6107294528c568ba9130e33162acba8334bf21e5cd4528c5d42c27597528d892a42b454856b3610e24c558911452b59334c354558cb3bc17936ac99ab33669462d830ab5d54514543c5d4aea261ca5150d2dd4d16116159c28c34ab38acb165f9731970b32ced38d88b51aac5a96b685658b16615a3c46a8b959d5d15d2ea16a5d58b18b1271a6b38b3af20bf64c2fc69b4eb69aa1a6788658aea4e3bc548b72e4594b685b9725d475ac28f834e62c62ca35b45b9d616e15a16e34cc59aa38d6d3d50f02ba5b8cb5b58303acb75741a61965fb4ab6ace0b696e34cd55650d4e41d6b09630b194f2a453d390549d6728549e20a938c53d4527251b0615224e2e4f119b2e643d390c92da19664d271a732616ebc9992a54507715634a0cd99978c55a8a939961523acb72fc2c29c8156dc9a52a464893b32a2946b38548488d38ab31654ada0b9152b69e216f2a4e552c0b91e23d90e2ce5f85f8759523bc5b8ee28c1524e4a5172558b68ef585750b298d2a417254a9e3d45e5272542eadd8ab0c69451452c2519752a4635a905494669c4f9655e56d1632ca93865d672dc5e46485f8b72a4ef33525))
(br 131
(br 161
(k 6 11 0x52cb18ac9631ea9c8548b50f115966c2d4a51e23245cab259cab03c48358c1725aacad7a4e0a4989254be98b2de5a9eaba8ac81e22d455aea4a95949ce5)
(br 91
(k 8 12 0xa28e52361452c27290909149c7a8b9212ae96160c62c4255d2c2ba8284d531251484866d8d19b514879caacade055a4e424638b95742ac2d4c74e42fc2722b4a90e78be63b3218f2b57549c790438488931523265e4ab1e5273946bcb985db6e31d09515670a296a28a15d1e4c759c898848418b505a98eb39136bc5f844d9743c931af2e643c2d48792a1222126a891172ae94559c0b9285af5d47906a9612d487a263d80f244c7b1663785a8b92fc3950f60d63)
(k 9 15 0x12a78a4a394ba90958c2c6baa260b921c11352c61ac6ba86bd752b61864244382acb91863cacea2b2e167296a281a2878bf59ca5a720f22ce5d8156645452b4a30b397d2dea59710bea96635492d5091832de0b328c5c85997d1725aa968d8a29590a58cb9662fcb51b127264459ca28ab1e4ad424e50848bf67c21ec8a8a44c0cd986638b94e443c55865d9b1ec5fa8ab3828a68ac2b78ba98b2f219c19d972ac2e4931972cca50b3b2e8488da26a5952161644425750e5212ac802e5b91e5456acbaa1e0f52129c82d451b622a479424baa8acdace5cc2f265cc5a8a3c4638a285a8c73d489aea1963442d4b31725f492a3617d2b4156d8b161522d56711b44c5146c4a298b6fc4c5d509359d974254b1fd6d050946564cd85097e28a2d40b921d750bca8a3545c97ed7831d595cd6314516a28c2b28d8ba85297e84b363060c88fe20d091465f85247d16328a50aead7ade16a2a41e4ab051b2e0ab514a54c47a85587b2e4514514ae99d6fc2eaa29421c1284c599d5f45142acb5055aea514be9465285588310e0a12ac05f2aca1624a365d0952cef0e526262c2fc43c51b165d46145245db060b92d41a4e55d4a157451498872af2ac85d47b15d2ea8d8509aa02925096ad7aea186172354bb2fc28433ab282e51b2faae9752d454a26d885cc9531c4c416a424788b95d489b5e0bb354548f12fcbc872d135cd8d0f10a16445497943d6317d0528b959599035e6392630c5f85aa1eba8728639e292ac60912b45a87a8254688f23549119b5d4624e52ac272558a10d48f25a9720ad42425451976344183664b195a3246742b5392ac5a8f263aba15262c2a5931b93926657509cb721a215a2e4c7152172284214a96c42fa5e4ad1720812b4bf0a51722a4bc8f52ad396646e4e49995d479032c568a12f2558558a52ec791392f22a4bf0529962ec548569261ec873954559d27)))
(br 147
(k 9 15 0x5647d0b6985574a10a132c1aa508c5b0616d3aa50aea0ba942b69795651b0394a297528559494156508f11af0cd0e51e2335af1f4509aa0b92842e4c4815625daf32e3ea126ab220cbaeac8a720c89972ac0ceb6e69d591cf44cab5cd650a109519a17219ac68d610a2d45c8950c695666942d7aea8d8272325750a9334152669396742b22a4cd0ba95272942c886349c97618d1e26695965d79495631090c3156b185ca8a0b50528b733478b32448668b52e416e5a85a92e15a518bd94a849aa17a344664beaca19d2f6baac60d5aeacc97d3161c616e2ac37ecc946c5b06ae82b5ab0b697e2d4558b9068aea34a6456d2f256b261912a4408a91a25e5e30ad2f2c98f23361027a98f35eba9460ad2a45d4bc991344b705f825dbd2da2b47966ccb5153919907897d43c3349c8f131d6318b32619a2a428c6585b8cb6adaf1972ad750ad1960a92dcbb175344e55152559c14a2e466b5e09cb5e2ac66aea92832e5258d334336bd864b5e34c5241e44e4a494a3d46494619266956baaca0b2836949354cd6342c6558c69a62e45a8e54e4294689e233634ccb8cdaf61921e214e66ca519ace9972ad755642c6be8f159d43)
(br 143
(k 8 15 0xb3b561a6648d58d33262dca951434c2dc4245c96d35465aceba81aa2ad672b45b8ef2ba66583165564c895a2a45cafa594ba9d63d56717d53d7b1652ba15a2e4b71de16a2ce568b734c0b725ccface54b4a16e32c6a85595a1672ba569ea2ea28c658ab0d3354c30ad1962dcb95b539015669ab2bd96d15d0669a53bcb68ac99f34d4518319a34d7b56d1b02e5594e5430ad82ad5953c156a1aea8d86acd29751dea68c19752b28da8a21e2da564bea9e59c2ce519521ca46c1aa4345c8ab25d672dc565434e4a51390b3a8a574729753125b82ba594791ca9c8a7a360f52365196e0518bf5153923654af60a32b24b9de33e46c72a86688146c88518ab5d51b1392364b8598931862ac5b8b915205c92e5b821e2aca304b95a3ca8a548354c592a30cd34e567066975594ac99f50d97)
(br 135
(k 8 11 0x27ccd28acc91206765c66895156cb9122da3cab22b26245c819acc9122e5632dc2c63957b0254cd122449a60912e46685d56344cb758451452ca31c928d450ad394bd9632a4226569a61495740b32ad130a5226d78a297eb196ea68b78ac8e55d44682b2488e55146696e28a16eb186194516719acb9ca54a4a0a90204a334454ada3c851aea1832dc548575991e469ab6054af61020ad146469a231654ada3c8718b932eba85683c8bb3d4d359d39)
(br 167
(k 9 15 0x11a34c31250c69ace634ad4e428a3c59719a32e17217234eccb2e0ab17e5194a548624a91af32ea19e2055946ea8549433acc6a7227232e32e2acc9b1e324a91dea2aea1970c3624a9051b2ea282a54516d28675a7272a4a1aa89852c55aea0a592e5ed753bc5145142d455aea699aa1615ec326ba8baab26358b2da4340cb95a54aea14b19628d97306b6ace9ca120d35b43ecc68508b914e55ade0d524ac68a6af606a9723248d1522f22a4d35145ec988bd9432ac1c52c2bda8a5bdaf28d910618b5199192669a62f635665cc69de21c669261ab514792f665cd362c5eccb96f6bc06399319a549392aca5172a1814a638548c9172a290e0675ecc685598e669f6ba831aba97b3bc5d4469432ac5ecba831d75334fb17510a15631c619aa09c92a21d8d2ecd35646bc6985edaf5d5131a519132eb68142c4850b2e54825cbd156778dda862f25b42dad599735e50d752d5d502e4664a52a465ccd5d41915b4beb4a5d4c5a7263815652b8a5d46acba8ecb4a698b2b2e35665d6d51430ca18d10558e519a2e2c5a86156394669de52834ccd44d8d52d1b)
(k 8 13 0xf212e518ac8c885db5eb18a30718b925d4b2857532c31c28a548b90a3296cb8bb1f425d8b4e428c3ec5d4c5b323921962d4795e54b17d2f2615732ea6a98b564296564b50a696516abc95939403c94e64a96a2a6212a5946a852d8b2d42dc284b50d50f2acaea0ab316aca721392eaac84898e25c508f635465a96a29721852ea14a5d59d316ac8509460c1b12438ba94a2e2614c585098b5b4ce856aba60cd59af32e50865dd5674c5aea3ca968481aa29c9f34c5b8ad9262ea574c728a5eca71522ea21c9f053aea508f60d624ca51751731a6ad81ec6a97521c51a9658d971450f60ee7d8d32eccd46c2c6638a31391ca618b78c908314e28431ca5176b183d8538a346c28ca552ccd0c91ca0519522eacb8d15b45d55952c334176c89420a92b2529f60bf2ec20d975e56351525)))))))))
(br 124
(br 172
(br 146
(k 7 14 0x24e186a6893a8a0d951438c6c94d0b5515693242d47b883b2e16a1c62e4559666882cd071ee65c2d41d6c5a726891a1822bc1815f4a6ad2558a6a8a579ca3b40ce32cb90c0972ab8a33acc51811a22ea16a7585a8ba981304b953c7ba86a580a32857d514336c097505791b2d4488e50c09cabea8a93811b6dd9d2345e867545296c094d0a197529a609453455717d17d29a758b492116a6aa9e8c87587585c8c329a60b0236450c5c8c32ecfb)
(br 118
(k 8 12 0xb99466a9751c6938be9a652c3445a8609ea1671ea244d311a3325f4ba96749cd543c5d41755f429d2727e698bf855a0ea582ac29c62b4a668584a73345d8b5695573ed1b16a2cc5599a2445085083c97e61850825cba9aa4e5970eb172244534b999ad296e20e5d4b397949d0f51429ac680796954d52ce50629562968da72988ab85346194555da5161272304ba94d0284d55345849c94d515a543c43c5e5570698699aa5154d16528a355396dc2869383552768d755f4186604bcaae0d55954f52d21)
(br 125
(k 7 12 0x2ae7097543d450ab9433ad150234579c68a8cd3041b2314ba99a085534ab85d5430c5b4a166ab9c266a8a1a61829f8a793f2e409329ccd3651546c3345d43353f03b99a21c1dc614b997d71c25d7f55d1b0619422ec5c9a616e30ccd0b72ae5a9c25d50f5141ac668870534a153cc3454d5)
(k 9 15 0x2bcd50d55343324fca30be95e838938b497d2e6709aa38c2ac694dd53443c43cab3d5390b7139119534c502cc8d0fa878a68a694611a21cb5464d5048a9a43c0bf1661465a8f28c9aa2965f424e6a95e3dd07375451732fa03551534cf724e0d5455691154654306a91b0b7983675a52ea16f5d4f522a8ca7e0b75cc5cd1905b8d5464cd032d9d46433669455a322326a8cb20cdd0bf9753546591b14349d7d5145ccbe81693156347caba9a0d397e6a88caae0c534c684dd41d4530c1aaa68a697d14d03859d234be9aa0e25340a32d45f8c31e4d51966ea32a29a2d185148a9b208d99730266a8a45411558d4329a19a46c5a8d50b520e5d883b2ea2afa698694354659075f5450624b69a5354b0a2a1c22ae5845f96e32d4517d524b51a28785fce114d3023046aaae0d516d4fc90a860e106cada3353f454a2a363b2ab96a29a68a963021aa50caba961826246a83551508d8d5694e55b53f07189f9aa60838d3f2ae8aa9a1aa14365d7d0e297d2dc29d1b1aa668146244a74fd4d515195e429a6f4c0a2a06aa2aa6b1a2721ca394cb182354ab96f31a8a86a8e53921d660aea6051900ab6354d454f502aca19935ed152de55cd50b79812ea5ed1519a39462a3669afa060a862da5f42d5653548da32055992658698ab355150e31823566346a4c9afa28645434c5f8ab465b53542ac64862c2bc619428a8e518a69a36a68454d502da314d3454d5182be8508c5895454728c546d395a42325f4f50bd8d950caba2a16f46450c4b89c97534e558428c31825ca2a6587a83347aaea8c9210c505f5795b57f1a72fe32d3902e4f724c4f8ab12ea1957454d509cada1755b4057b1a5f4a16cc61b160e12326a9c55e42ac668b950c1c22bd7d1bb5b461812e898fa30d8d2ae2d4c54551b52d4f))))
(br 162
(k 9 16 0x9c9812f2196494ba8374870dd2bd1b5a435ab097d0ba9960af594b38bf19a6aad28c8595211752f2be869ae66e97546c6a9a662c7d8ed24a5e4c29732f2384628bc8e16bd1b0e54958111b3454b232ab846c3542bd1b5a48ca9e16621458851a320e13740a35a4951ba8c95e689253dc0c32f2be96934c604242be96930c0932bcf72ea50cd11da6e8314316578ab374d11da0c52bd2552d070729421c25d85186ea0e2ce68cbc855cd50244dd34c12a579c22a50724db310716738432d192da2ea52d8117f0c50a3354729961a62c670a0ed685fd6720e5db1e2f22446ac790d9ace5d9815f4c31c10c316eb68618618b734cb6ae20b71a6d99a56040f2b684c8a134cbb3b4384668ba82bc6698a5d5632dcfb43c334b38af2ea1b559cb098169449467d8103b4cd46c34d155841da2dcd30f519a64af2b981f653cdd2bc314314bf1f692ad21c12840c1ae2b697928c5e4b73b47da1e24a3446682bcd519628c3146a8cd2ddab09517e16960c354628cd59cb70659ea648cfb1ebc80a316eb395e3ac354cd6ac1aa2dccd5e5614653f)
(br 106
(k 9 17 0x12a59c908cd2bcd31132fd6953c688fb24a22a4846c8e519a17f057ad28da9e41cab9a661817e484629a60c546c6a5213754f062ce1374d124a10734492957186a582f2d395730d0f1f606295e708b488798606728664d6953cab99a06d54f27eb49ea60921464931192723ec9296e1754645d4cd1b22f61866a5a514f6e430d892f24651514f4842ae4851913f52c20e1ee53c8392524c2dc83b6620e61b560bb24a345570bb1a255d4f5940b76ccb6a2a2268caf2b4b16030ca10fa3154f5a41c25b453d215a4dd0d124a33461a963ec27e578972420b7634cd1828ca360d599a495692f658c21eb18898a315e3353f0c319553cbcad28a82323156965466a42b0b1e15a5a45f88f862a2a2ea4551930c908069922b39869c8cd061a723cbb211f22aa78fb24a09534cc32ec06ada7196d897959c839863dc156b48b48ab18d34d930c68ce3dd7b53d13070853d136348fa7203ca3270a2a68afa010eb39a6878699862dd3919a1a6334a78156b18598ab59cd318a53d13484ed)
(k 9 18 0x8398653c768a790f4540ed1ba3359524a908e510f45563034ce14553f0cb0618fb29e6ea423946acb18e51ee1ee5b8a345402fd9559cbca7e75a4ab4815e5bad216e3b5750a71da17928c768b744c5785b85b94e3ece14fc7b868d6904956932476b262d2a1a9e0d124ab497b0991da4954b41c6041212bcdd1ea334b4aea0dd4e43352158c24aa78bb2266e8d11da19a2a46098a3d4928e559c484608e524ab1b1a0e55a57914f16e29e52c879ca22652c7b87b96e21e518a599670a2abe829eb498111f58cc30e544c50c9f9070bd90258cc31f61812f656a9e2c6304519da668518518b70b729c688cb454e1584ab02b5934542f65d5155f41ca2bc69a2a48492ad21ca05b9f652ceb26234c70b023455716905b5792d262d4b1f69283ec64a968a8179634ba9ea6082f5791a20b7254e10a73d5154653f38c27207d8c524d69484dd16303155b14b5945d8d15b55720e0ed4843142b6be9a61a67d9195d54f30c0a72ea234fb3646982dc6c8c53ec55cd30fb29e6ea4227e30ca7a326682725d4c69a60509ca698629bab491953c37472a0e2961a6375690a71ba335194fd130a79ba0e51ba5386486289f34ced5cc2f2618605573b54b15715734c53cdd1b21652ea3165baae2faa799a7da620be94f1572fa7db1a668e505b92a8c83454b0618a92ca6149518a214a79ba9c85f5791a20b4942a79a6051851aae6892a2ae628cd465153851b))))
(br 135
(k 8 14 0x1610a90a12ce699c60d3624ac9aa0b75ec2dc718a118a6086a9a66685d4a31822dceb04095631c518c1159354c30a50e13741d6629e20d534c609751d63857d0548c51e2608e11a6294de9751aab68628d53d4314eb1c23c8698dd1d63853f69d390cd060d8105f9e275952c48ab817e548cd3c53f5b45f4788c9315250604a92b2b182545f96e0f22c69087893959c2f6ab8c316e5f9523123049f860b021822dc909750ad2ea2dd391e4c53ac16e698569521562b4e50604a96a4648b18e53021425f464aeac4979305130152899792b4ac9ca70a1a14b604648b385b8eb18672af20f29c830aac96e1925653f6942ec558870369322dd5904f8f218a569861755645b8c9152669a60cd4fcb8856b020668ab284e50b7061a0e2dca11e4146cda7ebc8394a316eac869a727085c53f05db3e16e27e34ca95c5b917d1a64fd790548d30a33147914a5d5395b545)
(br 165
(k 8 15 0x50c668c358c30c6698230218ac198110a538a305198b56467d7929545043b0211232c5194a988514a909c956639c28d8564ab1ea2fa1428d9456045148d85f5812426094a928d28182508dd1e2c694a1893946146698a3bd81050b02185604689925641d5604528d16cc294d99de5b579514314c48ef131186608618cd34c4e464aca9083c46085089918a3c5815e4648c0ab292aae44c05b4eb3c4c098d5e42da15217e32d836f4c09e2c4a4a9f8c19792fa2ca314dd0bcafa64419f5e4792fa5285499a30a1c26443858114abc85e4558c532266ab2508629baa28628ad1922ac1422acef0913158118d14218a7894a988146314e519a3251b44c28a52823631cef604cd49507)
(k 9 17 0x1210a92f64856704e4c51e454aea24228a8f90758c17b32545272152ba88fa428d846cab92156c4842b2a2848a424b829d4312ecf8708cd0cd5b55747c10d55d1f09899a14e0c329cc51452b650ab28dbb229e2ae0c5334ac98d53d1b0bd99a15a77a4228a2c6558908912b4384489212642b22ea56986384324cd46d1f60428aa78509de43455d212ec899a61c230c19a305590a29429f83553921a0b7186b38cd0558bf3545bab2a28f28f86449faf223e16e6045159b176abab28d8bca262ae09546ccd21a0abab28d90d5742dcd996d0bb07b1561c2868f2b183c88719a6985b8d1112214518b3142315593841de29db73351b0e4ae25e450cbc87094621a3cace2fc2a4c298b3353f514c911b1910385710f22a53f32409f34c868f22455951416734c51a3e41c60d1b4e4dd5cc59c668bc9450cb3ad9b0a30c34842fc9098a33419a908bf18669892b1a19a0669a621aacb66b98b68d36457955c0ab31a34d591593351b24a0d348435e1aa699861a666a36c8a9e02fd6328a6195219a2fc3c98a50d073c41612141e45f9a61de2b2324ae96e66a8a0f156404ab02ab99229434aab8f1564cd029c428ab0bb10a50992668324870c09ab326b9852b4a64479087126314ba971335595151b05c4c08f2a28ac97555c1792b2629d62b270a7e868668a2ac616d0cd3bd912b2ab819b51478af2314c4ace9fa4a19a314b68ab9a502ac8d94a668972dc604d347ca18334c104c94a3351b018a8dab26182ed1b334d311b182a1830cd36454f012e559820850f25598e5285698616e1928d8c1334ef484fb))))))))))
(vacT 187))))
(vacT 103)))))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, false), (95, false), (158, false), (144, false), (116, false), (172, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, false), (136, true), (103, false), (119, false), (131, false), (111, false)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, false), (181, false), (187, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useT (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube6 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
