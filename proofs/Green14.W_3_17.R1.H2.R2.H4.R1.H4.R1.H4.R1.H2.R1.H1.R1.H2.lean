import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(vacF 131)
(brp 154
(up (br 120
(br 158
(br 181
(k 9 15 0x2f46985e8d49872da2f4e91a6ad81966f4e95d43bc3e8afb5230ede83e8bab7a0c357cc3b52ad9812ccd505889d32c5545d55f1d25e9d617e187554ef1750d561c3555556c27c1226a96572c5f4af9621fa1aaadb3ec599e392182594b7b7a0cf5f45f4c2aded88655712dacf8182beb0ed2832d6f04e9862f4ef0fd33c6b8dd8b30ef6a4e8832cbd0b3304728b54c43f476b2ad886bb3eba8bf830cd317531c67ab616e2da679730b699ed18c317556c6357f32c1ca16a7496d30c5e85e85e986639f61820bfb1a74975182619ae0b33ec6b87db5215b1663eda95d4d557c31a35ccf1d216a33a2d4cf3043a4659a53023e8b53041ae748c10b732c990e92842d49d30c19629cfd19e35cb10b517b16a609ca33a1862de27ce919ecb8538b75fccb1f6c698117f19d694c12f41f632d850ddb3a08b2c674996187674b30479861622ac519de2ccfb027ce56ec30d630a116e4e8779666bb1a2fe3bc1f4778478cb16661b3a18d2741ac59b0e58cd708f27e3bcfb6f41bf6ecef0599ded18ceafe30ab9b026aab291819eb9b2618e3542cccf1961875ccbf0bf18d1aa658c70cb3957f56465cb986aafeaa87285f99e1826986185b4cf97361cbf05f986ba9aa1aa2eacf95723c19e3e8ba8f0b4a9f95715730ccb56d0b)
(br 171
(k 8 14 0xbd9fa5899e0c0875aea588718cb17333cc13f50b01f58d2da5d4cf0b30bf11e2cccf1826a8678cb1ae3a435c3f4cf0ad9ce16638c6595b33c2b63ace719e27cd75d4550599ae11a2c462c4ab266789f0d72dc605a136260430267ae6162ba8fa1d2ac96d42cc10ba9ce4eb2a5a8152658670ad97f3a5632f4698be95b33657c56ce916e72860d310b297d336216bf9ca13b65cb5604c10cf165306ad9a11822760c12cd930c160ccdb026a8748b19fa34c1d656c6bccf2625aaea1ae32c32ccd86789f5ccfd3042b632cb50fd3049d6542e6b99812da65a8e17e2fe33c60996af89b13166cc186a8cf195304b6a76196758c1ab6d19860728e329d7b0c162c304bf0c126c126719d61865b55b0cf32ced)
(br 121
(k 6 11 0x30c5ccd3865afe196d1b5e5fc46ac66b9955ccac99e5bd4928e5941f4acaaa5a8aa85ccb19661592cd5519e2c651ccb186d19aa16a354ed)
(br 126
(k 9 15 0xb51820ab18e2dce31ae32c618c097533c1dac28c332630e62ccf05a9ce59a92b180c335d652441ae5a85a9a30cb1aebf98630e316d199e1960ed32d8b17e35c2ead19872cc15416661a467d9aad486a9eaaf80ccb7ac39aa2d56505eda934ab299d16564cc898665448ccd83e8ce9a930da31bd2c65fcd8993186ca8fb026d6331c618bf196354608a13b5710d098e30642c738cf61c31c6b835ce71f431c4088596e32c31cb165435c6bc7d33c32c6781d4408a1654cd9ce9896a0d216a4c85a94216a4e85a86913a284d51870695c43a46c4d1b5ecd9a16f448c2d59b35c5989d142af850b420a13a4d78c88b797f66d7128ede8fa4c442c48c658ea35e3a48596a2759502cc4bb526a8af9ae6558330c39c32d9b1990d7b523d9aa19633d950284c3355833b57556c0b132c768749ce5a8d70e91ae17f32cb130c654c38b5091162d399d33c32c216b1885ae63262c6bf986ca86797f0619d2c996a19e0858fa67b3ac38c19da608768af8b52cc1867788597e1cb2e63bc9915b15f306ce98659b0e35c5ccb18c3ab64fcfb35559)
(br 116
(k 9 15 0x15e658c39ca2be58c638ada165e8a38658af2d455468cc3ab258ce50cb0b139446823c9b93e11e638af2f55f30c5c437ab88af58caf98d1bd5546645ecfb1bd61c5ed8d5640b716a31d5f3ec755875b4d505f8598e535c608bd61c6f417b48d59306c68d88c758cad858c5ed5f0beb62ad962728c10c6abe58cc38afb4a2e2554afb625e9862b624661c6546a5875c46555513117b2c6acb0a085b0eacadade8c382357d292cab4a13110b244caab6122af8caae2555b10c317b564b996f2da55442c564af986b1931634b55fc2165a80fed49620cb2dc0c2478af265a90d8afe1ec7d0cd9836c415e26b429896d1b12c4c30654c71d4e72d55b123045b360c366da31f661c6c430da130e1862d5a90eab52b6b06ad8c3a8e6a827c19b5b49896ad18e8832d9b1af33e5fd230d8b5ec19476a4196cd9835b4c301f5b107d684d561d5b2f402dcb568cc39aa1f631c3eccb2f40eb30e2a96a07d98e32d232f416aad8638b513e16a5e84f8a11f44ca461872d4890d18aa599aa61b520659865e87d8b53556d57d75)
(k 9 14 0x43c858cf17ab1885923085b6272ab6056ce56a4b6986af8654cf03eabe5cc57d7f2de2fe362afab62da57d4730c4c5650ca8bfab6c59731954fd0b2d428c2daaf84fab65e86196d2d42422d55b284ed0adb7a1f4196c29220bf1962cd5f634c085b42ccc08c0ada3e9ce12332caa96e2b2244bf12326e2b22b21962cdd335ec6abe37a2bec6aaa58cc368c2462cc2d58d35d3b0bf42d590b5554a382466b96a1ae2d4b357c2d46f52105ab7ad8ab62c619d564aaa7651c2cc5ed2357c16aaaa1604b922ac9bd56cc361c1825f8cb2b676863cb31965cc6b8d496a30cb31da1f53726c5f9730c335c35231c31c2d47d30c23c6b8c75b52310f0d21f443d6d2ccfb091b465cc1ab48cc35fccb57ca4848cfb59430661c2244e9625a8c70b309730c65af61da1871e4c348435c284d48d89a90a12fdaf1ae6185f8c1942768af9f63483d860cb50b14848b326284684c38ed0bd033264484a130c0d6388c30a322433cb12d5a91f43ec61857ccfb52684b50fb31c60d7b5b55b5d4d5))))))
(br 173
(br 118
(k 9 17 0x19e7e8b70af3543145b9aa33c619a566426cc90c961c694af0b6a462d648cb999e6586a93a0c70c530cd505ccc56ecd299e1f60c333c1f57f15e919961963ecc95d430c64b0638ca301774e44e4955cccf09b34c12e4a8a11a628c578518ba94267812e5b89f0b754cc726cd507e97525c2dc9b32d1f5642dc2bce315733c066c8f12e4d97a698cf4e40c55d4af14248c15e5a81ed853145099e2a651c3ed892e62a6af96e18a28e2ea1229c98a5793e04495e5a8a104b8a15d44f89b175122c298a618b899d15f2d6b6867b120d4abe4d8e35d4bd32c33c12e508cf1366184d98e0a1173674674c5564c484e8c512aba8ac84884b93634d45614b7097065aea186b88ba97126da90cf186cb8d4b12136314645451752b2514cb5cc56434c60cc50d332c4da8ac295e6aa422fe1aa28d171175ac9d8e70cb17f24c09732d7730617f564a296d17f57cd52dc04eadaab9453544fa2e4ec2da6a93909f32d530b9989354e726c1450bd5d49f16e658fd060cb697b2ea4f8692f433cc14e45ad573ac66413ace8c55d4c89892e23362aec8a8a28ac2832d570c54e56d30cbf)
(br 126
(br 186
(k 9 13 0x1c66799e4da166584d8cf3240fa659aa1360b333c7d39c294294cf2fc57cd70d554cc942cbf0bf3ac1667596e2b21f4e70ef17a0651325297e6794733ca98e915932433ca98a996e5a85bb066bb0e0fa196858162638c91f45f9ce1f11f4ce99eca85ccbf3a4778b33243a4c703e99618e598a29de216294bf35442c166b985297e28ec2a3e30e644655a962c264ca87d674cf0ab94a12a28c499aa6bad60b118e059845897255850652fcb72946b9aa324fb0e90e70fa5985985e9360e71f45884d95e7498e1362bc15e599461362542bcbf9661122848f31c12a7d8b32dcd507399239a12e18d732ae508b996e529a928a6a97e0bf162598b98fa17e4799e05b8f65a81a4b70acae63d89330435e5a99e1462be33c598598bf225a928a6a8146a38cdae66a86ab22594a5081147354b99926ba2e0ca3a40a323c779aa50851ca335c5980d24e8b117ac29961aa3325083d96632c2a657d2135c23c16ad48a5485af0b155c770b795f2cc57c5799633c22c508cb3bc352909aeb9845c739231fc48c6b8cb12330e6bcd517f39c8f0614e931c2ae919ce2a66b8cb5bc196918c13bc9b0a29aa2a4508b10d72fa1aa5b8a12944e8a983294a5a8bd08b86451766c9716a275572fcc3)
(br 172
(k 9 15 0x1ae4c599352c385ab2208f99e35d876141929185b9232766a9f64cc0851f4c965435c2fc6b99217e6797345c27648cfb1861916f4cca2e1996f4ca830c6ab321aadeb9a186c2b0ebf82ee998b98c33ece683545eb9a17e67b0ecc84a85ccfb0678fa6196218e30c6b8cf2643549d14a30e60cd696ac8833cb116aca85a8c309133c32c654cf1c6588618b31872d499860cb73ecd51330cf61cbd615390c31963ca3524a8ea97322e595912cc45cc195f0c73a5850cb4c47db2617e0bf324e90579862dc1d261b0a6585b8c89851852dcfb3542be1992cd730489165fa3e6782fcc8b7a17ed2861b2a192355a90cf19935461b0a6bad605dc3ab9a1363e97314acc86b89b60c30e45c9b1872e65784d94a654e901d5992942946d18709925c85183274bf32415e29423428c528e2e68738a51923e83e93a19e4a871932cc83e987187654e918760cc116b18630a9997309b1995ccc98c9999186c28f617ec186183b9732cc294bf61c3ec33c5b986186528b595e2663ec1b4c316e29419e2c9325f9226a8598678579aa39cbf0bf30c2fccb0b9a661aa30d8722e4d8e32f59d)
(k 9 14 0xc3192254e916a0d20c33549106596a748cc8e9295850c30be9ae5b8d50f53258305296a35a35ac39aa30c35c33635ac3b626ab060b72d4529d2c4a920bf16b37a2d69fb066a8a90294af0af28cc95f47341d25f5b161445c5f56b32ad488bb2258a8a0f561c1362cc779aa22e6bb0618361445cc298764415733d170cb166b59ea5885282d4f29857058936230a3d59904c9aa45c5486a922ce81226a8c961d91484354528624295856f4ce8648d56c59d3127a9912642dc1164984596e6a8d70d499d244cf5ac794c28488a5674122e89bd61cc31f616a1a535d3f0488f561c22c5b9894fcd49aa162a28c8aae8b97eb28c18355cd1c613f6541f5bd64433c638cb22e7a87ab3e13f67cc1b0a588b18c319119145ccaa7e05aa169fb3e1a93228baae5f8e885eda501f59d665572c617a6745aafad48674d519e5acf50ef1ae33c719476f4c2a420991236c59d0e31866a5a515733a3e86493f17e38dbd1731c637aceb2a05ea7ee49470c3655853a571)))
(br 94
(br 116
(k 8 14 0x62827d172d63eaae2942d48b8c309fb52738c3196cb8ca0c54c4bf09fa2e71b7aba826cbdb523322f6d497e38d5902ae4dafa68c0fabe9f62fab5b52b88cc8368b54c4136bf85fad619b2fc719995f4ac826d7f09b2febeb42de8deae2262c4aaa3522bc5d5312b22945d5b117561cbe8d4ae230eac98618e9985282fed4aae35261aea5651726c186ba8619892fa9888bab25f88b95908b2944c87d15e3ece3674314d28bd987362d4866cc51470c23124c8c3b62ba971159555bd2fa22e52b0a0d52fc4d858c57a2e5ac9998e13661858cc704f89b324eb19929426cc30a4116dc84e4ab98630eba8aba2e4d8fa1b92fc2ea55c9b68458c30c6385797e32d9709b19631dbb624684182dc85fb42baae627e17e57b5213917ee4b0a5a816ed196a4cc57d1738d6d)
(k 9 14 0x1665d4284650a9986362b58589f60655ad591752fc1eab7830c7d5d4c497f484cb0c32426a432c67cbf554b89830c2b0e30eceab215930c28c7d03e9592d45649098645c9b17b136b682d461b0e45c1f4fb5cc61c7d91718615e26461ab25faea2b25b41f5a90cb0cb28c564c30ef2bc65061ab21a5564912e26a46f56d2ea5f8ce8aa9bd30667d9931261433ec9aca5b4f55acd503d59d5ac17ec1a2e1622fc34a7a9a94857103545959d665215543042c634ccf0cf38d215f41c634d21182b682e6b5a620329963e85189b0ca2fcc36a4304e882ab523129896a2e63125a8b989b17e61ada136262e68bf05f9aab6826c5b4bf355a906798271a2ebaaae1872ca5ada9312187266ac8ac962c28ac85943d4cf61c5ad7f1875dd215545acc2890b0eba8d88c39a67aad6c48c3484d48c396b0c530d75187075ad630d751ea244bf007d6f56b664d0a42625551756145ac30c738cf1a10da5fb0e1875d4d088fb3213661aee0e7664ba8e35fc67c8fb0aacb9a2421213d4cf05fa421772fd5930c99b3a058b0e4d8e31871965f818722ccf97e2c4cf1a632d6b0eb1ce26c718fa15f26c28cef16619e35461c8f2fc2fccb30c30aac99f1c62fd335b539))
(br 182
(br 106
(k 9 14 0x28c5fa2ec8b3226610a8b8b519f1f64cc619730c345d933a410a09fa2e5a9336f40dade93361ce962432c6acb19ae16635c5bb0e18230e4e94611661c22c6d19f30e4e97e0d72d42e67496e13a2dcb116331c274a315f2fc564c18a50b72fcb33ec2d43e86ecc9b3e1662758756467c8594633e0dac397e618cf8cf86b4b316ec3ab25dcc495f4cd391930e6b3ec39830bf1c160d891a9392c28588748b117e5ab221735646ec173774e08fac88c29ed5645f90a26667c184bf07787d28c2dd9f1622fd9127599030dc328c9983044e8b71169cb3e33e9f867d9b64c186c88e5b0656430cbf09f16a2dc458a317e30d9f19f4cd876f46a5455ac2d435c645871ae28c2c4b35cc5ccbf3ec6456b0b522ca513619e1ae1ae6ed91312588a29572fd1705f8b12d42d46585abaa5181625a9ae16a5fb3e0bf45d5727467c35835c8928c45cbf30c31c67dbd0b31422e667d93644275ad19172467c8b96b66467c8b0638fb186cfab216a32c6386191726c64ce4868ddd685733a4322dd8918cfb36858bdb0e1171ce4eae624645c7d9872cca31f575)
(k 8 17 0x58830d7517305148b3241235d47d33c5bad64cc2422c451aea619962ae4cc8b8ab88b42c61859a2e1de73b263264d8b75cc326b9aea0da0ef1365784d84daea588fad48324cb0cb1de26cc318e13673b2e19314a369756144cc6f4a2ad65d4bf3a42ea679330ba99e3e98208d23c6b8a30bb8fa274cb17e1968586196e0da28c32c32c8b1732c45fad665428cb58fa678ac866c5891e6183e9d22fce74e4c506b93a242b180bf1743523e962678b71863257532c33ec3828cc916b175750c355cc104848f18757c518cb15e2fcc30c115e2dce3058b0e1a92c40cb42cb164461d212242dc2c4cb19728d7307d38c182b582eb0e5f99e11e15e1666794613635e57c8f1c6588ca9872fce74e4186648649ae0d72c4619ce27e4f82fcc3192528618c10b1a2e1968588b9c658835c8919618e6e49b1c6648fa0cb42c26c7196e1c635ce717412e30ccb0b19124e4d70225bd64cab99238c8d3a4b5))
(k 9 17 0x5ac30c33c6199612a484b70618cf4e4a32ae07d5c4266615bd272755593a45cc99917304c50a31d2304a50cb0c11669c8858489891a9136b88564a55ccc33a4e505192151428c90987121322b58cc96b55d6504894612290b12242182485575c43521f571048a92c29d212213228ab58b5a661d261b0a1215fc9b06ad455ad73564d50e70b530c30c9c832da90c2996ac96aba87a8909391a664c2447a8bf6645fd915540b11f445c61ccf8fa518b508b8fa90b5230ae885aa92ba86a5752aa1327ab122f65dc30a9cb0e34634d7517b4cd593542dc2fc55c65440a72294c530c60839539182738564cb3243321735ac698b715eb595322e7aa422420da2456b2fd550ccae226645c61a4222e22eb897eab8c19575241de5cc5ccd31992fd6b56426418651b3e15330d211a330ebd8b5866d6b6a5575d4d56749d0648cf0b113a618fa162628b792117e21627575182b585a8e51212743946989d60c2d4654c55d40c50b52557509b2c59517e608588678c313a5ad7509d4845f996ab86c4c8aaa514186244e71922c430c58a8a628654b115e5144d827c26caf32415e4d8e339c1163049b30cb51f4186182173312a495e4c4b526cc28e32341f41863e86d09b2d4c910b38ca50aa84698a11ab9809755c4f97b28a5282949f2d49b15e3e8bf30c1866296e2c4e53a57d)))))
(br 155
(k 9 21 0x13a13a17ece82fc9d314c306493a17e7296a3025e861826cca9862f59d3044ec0c326c5fb2a1d6ac98276831a30cf73060bf1eec6ac6a483ed49186b28635cd1866042f4c6b7a67426c30cc9a7616e85b0e0bd61461cc685bb260c36356319d6049b3ed590b70fb17a2b23e96a216c383dd8d0f72f4c355412361c18e919f6ac85ecc354c17e30a7d86a4dda463047d6743ec61b9a6146293630eb9ab217e30d532f424642c614b55646045dda91850996755917b525870c6a927d93aba817e30d535d42fd492aa0c71860b53ed751752fc970ba9364ecc1564ed09189d8aca46ce8bd861b262b291b1ad18609daab9aa0628d49ca61aae0e56543246a8d495730d7502bc7d324234c30b984894a618b13946aa92c688582ea7d90b30c5d58735413118ecb8c31752fed48fa2ea55dcd2d418661cd5187085b0eb98e32359d56427618675aae33aa989d8b99d61c67dab25e8718c397eaa9d20c35d45bca98ac9875cc61b3a15909dab24e9660b327cc33541aa615592ea0d52aeb183eaa61362755916f13aaa8aa9596158d08b1ee54cab91a5a8554b89592ea698c73b4f30246d4848c9b0e35ec75b461920604508fa5a98e2fce71c60e72d4d76557555c39a35d9117e5cc06b1426a97e16a6bb0e30a192ca8718fa76aa60a73247387593b18526cd70d52fc304e305cce342c304c28204e731cb50a732595013e799364ecd70778ce9362e66b8bf324539d618535c5b88597e27642cb3355870609aa3245f8ce9c67685dcb19832fe64860cb32fe04da4663b0a04db06bb9632dcd51ae7dab20799ae5a87398205f96635d590c4ac6564af9f66a83a4ba8ac86528cb53243cc8594e0b19e627cd71922dd870bf18e3242fcc10d5564ed524fd)
(br 152
(k 9 17 0x35d736645fab22e630ade85a97d0ed274bf554c18a3aea0a396a2f56306155528c5546485d1553b45e97eb58f71730ed0ed2fcba82fcaa96ac68634ccaaa5fcbd2e6b5ab2658758cead62e61a64ab0613a5185acbd069a2e30c9d0214e526ced1d65f85e8678e3186bd85eb163160c33124e8bd5cd6b5d405d2d465c5b4e30b5adab997aba838c15938d1726cbd2d6ce82e6aa97e33a695593b4c116d06796a17e5e8628bd17e61aea0b318a2f4c30baada186d196a0cf5cd6b5642da565913b4cb55c28c29c65826c50a3e32cbf982ac84e8ed0609733b43056d56455c4e8ac92a5f5750304baae66785b45f5755acd728cc53cc0c1ac65fa925ac30c2d5a30cf18617e34635c952d5571570c8aae5cc5f99eb5aea292a9833c5fb2e38cc28baae60650a75cccf27ec297f19530ab99961964d8b99c617532267838b0a5f96a18619eb59ae19e1ce30e6442fd7333cb525417e38c61cbd0bbaaeb999e1866b9321731ae5a93a06533cc28674cf30a5e8d729433a38eb5a3e38c336c2b4619635d7f0c399e21e66cd71c6cb82d6ab8ed7241aec3855ad63b5990718fa67595061b2a5ad7530ab9982ac9fa08732c4f8a498e294324c31635f40d716332461a92116a9b1a46835cb70d739c2ae4698606bafe3b99109b14e136658fa27e718c68dc9bd3823e9120895acab91a6486586b9ce2eada0ab97318d5648d07d2d4c33942feaa8619450b51741967985799239c196b99863eada1755cc30d8516d2fd6b1532922d6ac957234c50cb15939c55cc33f41cec38b68739231c630d750e72d619b312baa2e13627c5f986b9aae1c616b55d7351c61c5cd6d54c13eb98b99f62cc18ebf9572a64d8186bfac6216b59572fc58ccb15738d552f4e9)
(br 143
(br 118
(k 8 15 0x32433cd50c9ad65dccb06756d66553306065ada2759155c302c28bf95751432c11267aaeb6867aa6908488a4b2a60495060585065b0aa28b5adaaf862ae61931aae89b135221ccb1a61966ab02c2860adaa3832c16a354876159b19ea4ac63425dc2be439962e616a659d6ab85cccf54c1e6cd84babe18525d531d616eab821c5baae57cc126d7517b17f19b32d632a65ac6142be608ab92e6580d6c2ad6678ca18e3ac7704a8bb98a6a8699822ae54c55816d775accf0a718a75ae617557c3cc6155f30416e34cc118532d5304f9961965baee19675936ac85d49cac6554674554b9a7228abaabe2e6065ab2608ca99eaa833d593ac9fad612e12e7e87e9820c1624cb54c196b58af82be6097318325cb75dc2e6bbaa64d8648cf0cf304eb55cbf)
(br 125
(k 7 10 0x14ab9abe564e927e51c32c74ad62aa17f524aa96e2ee2cc2cc529b56140c764c9f1755b5452aa5bae6af82245f8b35545542fcaa8ac96e52b0ab58b68b69832d624457c4a98eb196d16d274a56141a52dd752fe5b4b5aeea382ad594fcd5)
(br 181
(k 9 15 0xcf0608bf5c4ba86099e32216e728c164c3957755c9fae61755955305e82f5cd0d499eceaeeb9ab20d56342fc354ef3f44e85f97a0d71aa7eae619b5643326a85f99e1dec6867996c88e498d5cc6f45e8679de34eb9aeaa995f0d517a3a40cf35c659fa1bb1a95cc659fa6a86b93aba85dccf5f5476141ae0a364410ab9ab230e9097533c06d5cca73a42726797e6285f851c8b3ac484ac9752e611632cbf33cbd1aa33661c182c98354cf5dc9f89faa6b982e6c8bba166d4832d9128ede8c893f6e4891f461ca98c3a8e57c6796e3cc748c999231c57cc998239664c2ccc7355730abae654ca390f14761d970c38baae657ccf1d62e61aa2c58535c66cc2996328645cb19b1a954d9f1575ccaf8c89751756f5472240b733c42ccb564ab833cc154c24c35973354bf2d56d0bf0d50b364c608eb06f599634cf1f43046f4648c10cbb7a2fca50d5a72304b533c2e6ac832c59b7ac88b517e6aada0f71773d45dd7317e1962fc5ab0a6a8799d619d354c12743543046a890996cb8f706aab2c28758cf5cc13e678cb1aa3acbf2f555)
(k 8 12 0x17e1965b8cf57c4e5551550912da65a8e0cb2dc5545d59b2e61966a9e62aa56432ca717e858c999e2fa5b54758c31a67858cb699e19e608e51ec224af99b2ee2fccb0b98bd3041e6baada1e64e9d6ab8b68c91594e47491a2ae33d752ea4d8b1305731d20854e47491ab698a0b134c234cf3941964e4c51ca3249d033c3046799219ebbae6ab9470cf2b262cc2ac67e8658658fd1573a4c906b9923f5531561ca1773a4c92dc30a658659d617554c54ccdac61556b45d5530eb27ecdae66b9e603cd735d58d1731124681535cd753cc51d391631af2eebaaaeb68ac8b1b0a7e99e5ab2a15517b61475abe1aa34c5197f2ac58d0b14717b1fa5656333c2c6ac95514729c58cc53cc32415f5ecb191e28c42d9333c74835d630cf554a39e617e51c58caa95f26c5650b0b32acd52d587))))
(br 170
(br 116
(k 7 12 0x2fe5ac30d0b2946846346f4a15dc2cc342599aa3acb507596a16a429923042cc5f8598bf1b42d4d70b738c724c89925281f622c8526c608a51213223685fcb5b9ade8b53156d0651361992e26497e177304e31862c65f4b5858d772ded08c694a17f6f57131234860b425dc5a8eb1822949b17702858d2ae58cb5684bf11738d6d1771732c6bf96b564744b8825d7b5645fca5614bd)
(k 9 17 0xd689d9662da608b1aee31a2fd910cba7631a3b45eac6ac8295852ee7b8998635851332942bec398d22e342999664e99d1591ea5dcbd48419929d731de35c2747686085eb0a5cd5907a97a10f65ccf30a908f732c1ea24432eac9d65e8728b51dabb8768deada1daac86493a6097e0cc959674564a50c30912fc242618ef2cd8d27476843d6d1223b410f564bd2da6583687b9591f4d71de5cccf1591596f4c1087b2e31a5b4ef077b1665cb3059a42b98ac9f6c98c68b3061ada3dcc4867ab2658acae60c32fcfb1bd2da48462c59973634ef5dcd55ac19d2745a8658e30d32c66797a1712f4cc9aa9082643259d2746a8355995b417e6a9991cac686a8cb3b591182ab8678bb81f56d30ab59aa15e5a8ed0e719635c9d0b198a0913545a8658d2bb8f525c42cd69661773547294a1aa6093a09d1a4ed0cfad632a62861cd50619aa4e8ed5dc0a1275772c65a8eb1773056d0970b69166797a5f85dcaf966177354326b58d6abe31a315772cc9d2fa1025dd6d030c4d93a2be5acb3354a509d0fa2ee33d6d2d41a63d4b30bb95f2d65983d58b18b244cf14a3165cceb2fc33ce32f52119716a18a3ac2d4b999e326314a516b5dc64cc10cbb265dcb99aab682946ab0a0a52fc65aee19764c5ad77069ad6c28ceae65986a9824e80de99e65ad6cb8e68d2b4230e64d9d5cc6f4cc89db42bf85ed3334671838d632a617e5fcb9ad6c297a2e63ac29c718bf33c5cc71aee76ab20d31965e831632cbf2f4cf0b182fcbd5accf16b186bb8bbada2da529aa0da28cc13dd3906593a0fa13a5acb9a42187275592cc2cc65ada1922426a8b18295855f4c6890ada6b8c689d1215b4cb1592dab996a0b5b3a5cc2fec9adaac98a3b4f3))
(br 126
(k 7 14 0xc29ae15f3ec614d73541ae12a598d7aee181254c109533d630951d618b6bd7755c35d535d452b12c28bab5e1f6bb8d798760d630ba97758d73061ac6b7860d7f316af8c58998a11ae5b8cb54c0d526d7718130475aae5f85d4b9aa660ca308bae6192355870c396632c778e36742be58c69d73614d70a53ed5906b8cb2d41864d8564cb42cc10a5065634be85cd632a6ba8cb9731f42e62dcc3aee64d59324e9)
(k 9 20 0xa7274618635632a619e2e96a1631732da6796a19e30d531f467c45cc3ada674614918fb30e16f58d73634d50679967683e8e513a3b45646155f15f60c16a58cb7b0230eac99d15f694ba93a0fb6155f276d699f0fb1171853ed6360cba86b55f5ccb78d78c1abebb8c18fb5940c29f6b1a461f66155f5658d07358d3522be3ed63146c18c385a8d7196af9ee18113a306b1b0a5dcbf0c31f61f6af84ec7d1f6ccab22c6baada2be564ed3557f052b0e56457d6f2a618b35e0c348cc2afe2fd6306b8b358d6f05d4ef48cc397354c2443e8e50c2afe1f4b557d8d1870b1a4661d971bd08d5fd850b195f64d730c12fcba858dbd071abe3dc578dd8b9b92b1b1a12358cb9987624193325e15d4b5042857d7f635231235d41f62bc77ae61f661ce68635233323e9362be59b262fe2fe6648d3125d5853556d2fa748b286b8b79aa2de30e0d7654c49872d5635fc2eab18a99aab9b1a17b2c69186b8b335458c2465a8c697b2cd7f61c0d51f5752b216a74ae60ac966b98b99d22b260cba9ae528b98b797f30eac8bf94662ada5f432cac9da798728bba661c68b83959b352274ba9bb0bd97527cb7b2e2ee5f98616a1962fcd503e96322e6a8ce34c2c461816e8594a2c4e906b8fa564b53941666a8c30eb35c5f8cb27413a45cd5068ccb48c4e86b86593a38d9b1a932ab996abab1a1aa30422e30c214c51c6cc8b98c534c60857d632d4e917e1d2266608659333545aab22ee14a372624cd96a91832e33e33cb548dcb2ee16ad7b2a35e48d175d56d085b0603e986728b53a442c618b50e71963cc2e66099233c5ec27d2330c7d5d418160cc14cc1c66082d49b3a45fa2ebe8bd8eb18362c0d21aabb9363167597e09b304e309f19b5fccb3b557))))))))
(br 170
(br 144
(br 106
(br 174
(k 7 10 0x18f19d5dc55da118f0c79a35ad23342342bb9de3162c2bb8ab95b1615dc7d1711b499142177584c1091ac216b5c4c11f5a519713638c1eebbac2ce843c5b8e35dc62d57685bd031eabb7ae88e32ee33aadafe2b6b5ae22eec68dd877ae62e6ce90f16e32e62d57054d395cc55d7738da1038cc1246c783bd235ac3bc2bcc59c633a5baee33a5ec5dd8b6b42f633d9d0b75dd71584b9)
(br 94
(k 7 13 0x26c30c3e96b3046585fc9b2842dc5ac8b1425f85f9d21422bc4b97209b2ee65d170b8a66b08b1859a665f8d08cea66266c69935cc5dcc99732fec39ce342122332388a16741712745ad9927461d7122c33d93264274a16f412215e22c5acd33264c8da285a505ad23244246b597f16645817ebf91619eb5932091342bf97725c2649994216634c4bb26c69ea0c15c43057b2e656c2f65fc7d17228517069a2e6349938c244d086f5a5564b5)
(br 158
(k 7 15 0x63cb89a132217b645612ae15f0f70b939cb51eabf8deac2c380c59eec6abe1ee32d5f25c91871982bd8c6ae6bf8bfade584664678b9b42ab8274ab97e2ae61ce919917355ce356d1717b2b658c3cc9d1a155c5cc749572c25a8c9b1a618e496f3262e2326c3b3a19e37a9184294a304698608a52fc1853a4a52d5b11e105f9ea2949d0ef19f62c3bcaf6f414a7b96ac885f8748cb48c678749660af1a62fdbf32633cef6356b)
(k 9 17 0x2fe57cb98ac85aca13d5231872d6bb87bb262b25ac5fcbb92e488ab8658ef17e3dd6b04d8bf695330bf1a5264664b795745c19e4cb0e34a0e8b4ab5953664d0a667a87d0c11a615745c4587a5712641b4609864cda52013a2645872e45ac332d2a660c2ba27a56b61d59034d872e41eab59714cc4c845cb59772d669b0e5c85ca663265ecc39323685b8b318461c4c836aae60825c790ef1c6608519423e8060b0ecc8d33bd6b2feacb7a2720cb4e5171732be5bd330b30f72c68b8af8afb32685332eebf89c9770e8a72b99861ee1ee99b260579de0cb284f70ef3a462c899a6c283b9660d61772bcef0cf08b30c5b9ee5f848d995cc2bc28c6b0ef0359162dcbf2442ed9f02cc8b3bcd30d3326b99eab5b1a0996c4ac85fcb1a2e30c5fd3313364d8d6b45a91a0cb5ac5ac9903ead6508508998afa720a13bd6b245d10cb834677922265855ac6157f376ac84c857d394cc1225f8cc9422e6122284ef48c2ccd35acf50cb1ea2cc0ef6156b30c3bcd7873966244b9a66c983cd330e4860923664ef06159916677b1a1827bad6077ad63cdc961c1429985fd232ee16f31a91985182b58e7048d6b4ccf7245d107d07d5dc1c72bcef0fa3dd6b6f45bccc9610cf8578bf3bd2307b2ae0dfa4677b322fcb309931a69ad60bb1662fd6b16e265a318f2ee1666656b61c15617f6fcbf2642ccab9428b9eace8c889909b1f46141ee685172661dee8afe4885ddbd13324561057d6130c6143cdbb33a1e6bfb0e1e65853356415f5fc45a462ac0c6b4248afe585170ab18ec98264ab17f2fc4b8d361cf56b49d))))
(br 122
(k 7 11 0x13e16b2ae9198734cf30f305d2143cc29c31a9c9a6b591723403694e9cada085234cb3140b94e430e3ccb925c6591a4c84c93918a5299e22e1a6b582fd571a617348c69ad66582a98d1166999e08b16e6997e31c34c27cbc91629c6799609933e5b454d8d1534cd2335c264e34e4bd)
(br 94
(k 9 16 0x38c5f445ca98cf38c17d35c912b22fe35c2febd9c6de8deb267398209d57ca39531330cb574675593042a66597b6f464d870aeb1e61cb7946758bba463ecc90a32cc628449c61532ee64ce3192608cb19e19338cd31ae1822fa4e95d0aeaf6de8744d72b26f417ede99233d873acb70b08b096630e305732dc678878b28b995d48c6504c99e418af9f609d584448afae66484e88791a618664ae88797d30c9d2fccb5ac45c608bd99e15d33d0b3365dc3043165ec619825998b27a1125d982316cb84ccc158431660ae66b8599c616a4d8bf0cd93335c598e316e1c6bd91e1821827194673aae2ae0cf56c5f5635dcac887858d172fc558b559456c60b360d0af2678c154c54cb58c319633cf708904d8b709b176b99ae918b189996e5dcaf96628c65c7199e166156266bd8af38c2c6bf9791a15ccd7304e7065922264224c30a70e75742ac73a666080a743ccb304558bf5ac0bf33d6b35e2e6cf8b5b1e19e66d8b1af2e665c32d6b54cad86589b1a55845f4bf57c8b3ad391991a50c166464cb50c9986b8b9a0653425aafa1391a4bf8a163427c0aad2b3210ac697d3242ae19463cad9970c316a5f94abe8c6999336bd8bf8bf0c138d710c999231c71aee0cb112cb8bf5ac6945fcc9ae2b0b7a0c928c30c4f8bf24617e17eb795f0c95aceb22c428d098d58c5dc5ad5b2bc37ab08dcaf2634578c25c8ea871b7a0a118f38c2941866091ae68aa19b1c6de8c209b1848503ac5790a18e918c244b3210a0a366ca98bdad63097e32631acc8bf72435c38c8b9ce7345f8fb0c1575a11770cb64c39ce30719ce31a919775fc66cbb9392fcb5af209b11219f5fc7109b112c9b425e4b55b4e9)
(k 9 17 0x1826482ba649392ae5b85c8c58c797758ca9ac22c2c982e45d2a69c99e71838c11a5cb160ba234ac8915ec2441c6bd8f63e81ace33161226548b18b2f6b6aae0ab38c2cc1f45c9c635c5d0bf235393042eeb08559825b9ce18b3049b82bac58bfae654cc10c58b095e609853421824c860b62b18b1a720cb304b996309f62d5735c1632a6b08b1aae6b99e11f3042ba609720b197347cc15b4679a67989c8264c31872ae52852992de8d08b318242c2dccb0e71922fc858cb12e2162fcc31b9304b99721365cc28c5f97318615e859965291a0c99ad2e24d9731c62e86484d8c99c6136528bac8865834d9314a5fc4d68438c725950ab88956c2243259764c5f8e364455c42b4246ada05d2c25c4b915b5b45c4be9b16f430c5b82845d305950caaae5b5a157439c4c86591a19b32c5f456cab9936850b2942bc30ab5993294c30cb1ad34242cb70c9b4261922060b1e30cb5b4a5c455da12e53d3a432a648b90d7304778bb8ad99e304658c902bc8509c9862e65853313355c9d2dc08d5ccb0848aae9987d304e705b8b9982739aece807730c8d192658c39bd0b78f630c674ca9bd2dc9d0cf3056108b332305393ac39c1923c8856542bc39c698da192428739825c9d20bf1991952d42fccf3055716b32c4d8eb17f2cc5f83a997304bb8cc846b2ab99ce29405d304e72dc39cc30b99ce2fcef0eb06091a7799e9c8de8ce8da2ae2ae5fd232ee12e16a59b2617e16ab99827386194a0da0bf1b5913240f45a96e74ada1861861612741bd5849d2dcc93ac69855c7597e1d62e56133c304d88b98b76840fa5dd9d2e21225b82e6918764853246096e2459500eaceae660972b08cb97318f2f65dcbfb3a5e43056d0bb8912dc2ac48982285954e4e719501d65dd9d5c4b932a64830d6d42c0815b45c8912cc15e2448d172609ce172157684912dce9574c5))))
(br 156
(br 123
(k 9 17 0x48830c6b92228c9998233c32e558bf16b3ecbb89d9530c297724460ad658cc3048abe58c9d0918cf97e64d6b05f99f5ad7708513aaf9635b42be5ac5dcc4adacfaba09d5fc34a5f835c62cbf5b52311364d6b4cc1592da5085087d224850a107d224a505fad62da57c5ad7f224376508bf32ebb93a061a462fe5dcbf1422fc30cab48c67b2e64c56430db16156b0ddad65dd531770685cd6944e97eaf922c69aa12e1dcb08bf98d1f41c6bbaba7085489d0b708d13a2843bc3bcab1f58d00dda4648b1ab597e999aa7a85fc67d772ba468618ae96b4ccc105f88f16e3f83285b8cb1ae3e95214a9985ad333057d05ad9f1862fe5ba461862cc65b261aa2dd77274e50e314e2ba316bcaa61a6035cd548c9d62d6b0bb9c617e4eabe1de57cbf8aeaa60d52ac5f8d711333d6b05f9ae061ab2449aa15671b1a36857461a7615d62d7f04d9ce2ac2ac7385b97e7283d88f16e384971e52a56308b05faeeae8c354c2245586a8d719e5f8a15ac33c559963f835c779420f5354659561aa5f8d304daee13633877b262c6bf844ad615f19cbf1966187a8d719626c5f8c35e417eb585fac68b9221963bc2ace317e18b33c17e919aa3842fcab5ac9d9461c6342bf830cbf03bd8b354354619ae18659a46b58bc848cbf62d534ccbd)
(br 137
(k 9 15 0x394b096a3d416a6783945b96a658718e50e52d429cae9c25585b8cf31c17e659bb5ed773363623c6c78d887085e9c6c2afe0cf6ecbfaee8b8305af2ee6fc356bbafe0c296ad5b1e30a5dd7b0ab33ce719b5cc599c2624618be8df96a34ce90ae9c2394cf0e930430c67ce50ab3d433c18e52b1a31a599c2c9867827cab0a75f4e517e1ca6982fcbd1a61a6c69ea2fe2e64f9d2bb8558628b713e7087a8326624c11cab996a0c119f6acccae6be8cf85eb125dd0f05e88d5f4bf33ceb5ac17e6a8eb0bf35e2e6c2a2e30a2d6b99860c9b3ecd9ce0af13e31c658e53047586a8c70f53856b63d331732f2061982395bb326cf8518af61c14633261b262f2508e30af1c63155d5fc13e1c66785fce72dd5d0bf9ce618678738b75746197e1ce37ebf85099e19e71838d5d0aa1ce3a4c10e7274c38d32dcb55dc3ec3547d96e19f5cc708749f616a72986326678b99420bd394bf0cf34d6b56c394738739d61ce6143d5872d616e304758e763c8f0c11d639c32a5a82dd730b75dd5d2d62d655b3e4f8718538891c61c6728c69ea55870868471aba3c8654e31ce609871ca5a99e13a2e66287097a17a6087096b35c5dc2ba6789d30a709aa1ab5dcbd9ce0bc96b304cf1c22f4eb43c2ba758459ca32a5746a9c615d31461cb539c394c315b1ce2d6728a509d1cabb87299e3acbd2fd53)
(br 116
(br 95
(k 8 15 0x6939442ca51ce0ba2dc5283c89190a29448cb50af2c6368c3aee6a84f8b7186304528b53156d10b1ce08139cc516d354354c357419f48c6096a1a61662fa528c52aeb18b3654ac8b5394c30c10911822e4b539c61c4382d56d142599632ba6a83c8b50d315e3156d0b52445c8a10b52942d6578b688b28c634b52ba6aa1646861cb50758b3234c318216a2ee6585a98630430cb72947385cc2d5631bf5ad850c32c661cb5aee6aa1a0a72142cc428cc9d64588bac60da5fc1b4529465acaf0c3946214214af18415eac8a52d45f41635f4692d6de8bc9a12e467559394bd0b502d52358cb91630f20f25a8af5dc5745a83695d179694ce97216ab6959304ed)
(k 9 16 0x7684b826d5b24456c891666a8564af0c70e32bc4d90a10a4497a03689991a579666281da628a56645e81b4c50ed32c12e6597a31a584c281decb936b68cc98d5ccd522c2fe31cbd0c75b413629cc73b5630a50b996e15f5f4598cb16e5291a1865c84b84591708d30c9b1125e9ca918618919da23422e46846a4656c4b9864f8919da1762ccad9ce11ac298a16e0e52be469865285fcc7b7a173112d29da5745cd8d354fb0b18e32f411e5e98e2bc428950488af3548d21a294a102b66386183293e6586394e13e4d9da0e73146d09109f16e6291a1592fa619ca195234be94a0cb11a31c44ada39aac8a52f5233042e414e18e4f9da608e502e676b4a0ef5dd5d244d50b9ada3b46ed5d3145ac5086aabe091354b96342ee7197313e376c78609deab9a60fb1852f62f6adb2e5ac32eadaee19742ce317b09719330e85ab617756d7310b0f632c798b696eb1b5e5786096b0b70c31ce60ab616b2e66086b89b116ad8ad8f24f8ad86b93ec38529cacf8e5848c8592ecb84b95e0af2345eaba31654c48d6b18b16325ccfb0a2d658c6855d65cd717d1a158c1aa658c29935645650b2bc29ccb93eb982e691ac67db1e6acd718e2dc7382f4e530c39c72bc21ca2a85b8cb18631c7906294e17d48cd718e2dc25ce758c2cc4ccd70e71ae4588595b1862d6598ad9cec38d59c614a728de34258c61a2e42c42cad96e2c67391616e2cc32d231e41ceadb0e17a728768a50c32f45b8e73048f0b30bd394684919ae31a6acd0ae621a5755b27c30e32ab9a162b62b6ac9ce2da634c88bb9966188595d12e30dad2bd7f0a5059a1a2f4564b0936bf8b09f62b23165fc5eac26b95b075dab634724acb4a57467d790e15f5730b717a39c644c6ab22ee709c61932ccb18dcb9a5cd6d57cb5))
(br 172
(k 9 18 0x22c6645fc3bd6b332458cc8b59164884d8bf32e38caf1a66a8bf9771321ca7598a1ca6b82fce533c314e71a62840b74cd730e53aca517f117314c12359d0ad8cb0599c26aaf615b38461cd55fc355770b51935ec5fd5b30e5dce509982dce51c2cf8998e561c26662b26b9839d9f0b7395776746141e6b58599de0e117eb5afe57c1deb5aee6ab1a4e8ad8b70bf304798cb8b993a2fcef0cf1221ce609d60c16542b635cca982738e3322634b51a31d109b644c52e41565cc5f93a6342b6bd9870ef64cc6a662e664cf303689d1360da5f9733bc1de4eb1a61861c64cbbb1a739912d431a919933ec719aab685ac146cf9931b4ef04cb0a68467cbdab67d82cd6b63415e358971a15ccb50d313b0b557cfb0fb264e34342cc758cb0eb0e132c6511216a584759ae2d621e264998438da1324e8ca778998d330e3ac3acd726c3045b8778c3ab6478998cb91259821d8722e4d9ce08b9875ccbfb3a7285cd171734cce319f0eb08f166738e32f660826cd51c24e8c995e2d62758d071a6645c3ad6b6642ac738e161ca309d19715b06d0992756b3bc5a9aa1aa6384c9961de678d315b35c2c68b9c610a346af832eb595f6348b3ac0c2ce9ca5f97a0cb3266757317b1930e76557333c3a2cb8a98cb85b97eb5b221d13223056b5b4d08a9b3abb8cc88faf623ec782d56b5b4af88faee1722d4458bd9a52be64cc11cab99d63326546557b17b5dc39c2dcd317ec38ca99f3726845f9ad33a6657f56ced)
(br 95
(k 9 15 0x15216a2256d1ea0b71ea1955ec692a4e50cf0b73945a8cd99731619631d6315f2c6bf851b0e1466257b31a7697217f16e2e82e4489ce5a8654e519e4684893a1c63bd0d04e8bfabab68b6aee61c29cb69995ec5b45aac62da5e42d5632fe3362c6c4af661cb93b4c104cb1a58c5fd5d1871232b6bf8ef13b1cebb9221332759965caf98705a98257d7f0c4ababb8bf8c758c66cccaf6b6862cc697f4ec57d8718754c2ee5197f16aad8c3af62f6245632e45ec3324e9222642da3c97713276825c99266c39ea6a8678b70868618fb5b43ec9d18b2da0af3bc61b1ab58c22ae38c2d677b1a2d631a5ac9d3d4993545dc0dadeafa061aae244e71ea4e861d79332b698a15e34c244b6b0e5a82e4caaf62d416e528f50b72759d1772be332b58caaf62e57d39469455c9d0224d52746284496ab6832c9d0d52be5acbd8ab96e7284eb1a2da5acadb0e5c82ee5ec79036b1a4c9aa1a6549ea76b220eb0b93b43b4f516a678244b68bd33c3ac678cdab6738e30b92da76825ccf3d48b05b84ccb7314e71ea3b49d16d1a53bccc8529c63d41da4484892250adaae8990a139eae9222d4e71da918b692e03c8a14cc2ee5ad3b265233d4264a527416b2b6b699e2444e8f50b593a33613ad2afe2da5acf509d1eab9a461572e44e96d1ea4b9166a87685e4ed16a5c89114a0876240824eada2d613e4e8ab10e779aa35c17d5ac22cb52ba2342e4ed33ceb099a1a10eae8b50b92da768868b514abc9c62f22ae6a866c62aba2fa999172744cc5c96d2d42ae439da739822ae1722ba348a50ab14a4685c9da608322322449da3425e972274529aa1da27448caf830d575ad7d0348b916b22cbda4656cbd1c6478be85486909198635cb08adae64e85e4693059519d17d1c45f49d2943226246514e13aab97d09d3b4b90a51bd1a4bd08b3d4b73959f)
(k 7 12 0x13b1975ac2d55b03d56b18d5b4d508531599031a7aad61ae5f4c56647393a3ac8d0da2d66a865ca11c6b686b9522d68685aceb1f638ca503bd6b3547393a0da18f2aeb69aa1864e9720cf8ef1566aad67ab7a0c535c2b6de876aee32eb68f535587))))))
(br 114
(br 116
(br 94
(k 8 14 0x2244c8a71972c24b8bf961574bc831a44b6209b57d3b35db10c42c885989224a50921536342bcc318408f186c4a620e2d2861b7a60838c61182ac96a075afa64c2623096a124c30c313e57ccb159354fb0295b11b164c5ac998bd99330cc15c45dc56dbb5f42fed89735e42d66b8c31bb0d719330d316c42d435db1294d097909f1360d75acbf96f4f4cbab2c688b8fb18632e09b6f5931936741f64d861af6bfab22f63269895725c1124189718652b329186c5772d608d1857d2e222e5dca98b99712a65ac8b08b22ecc8e309716a184b74c42fe08b5ad8d2c267461564184b906f3123625e4b5aa627c61999294bf)
(k 9 17 0x644de84c4608ba2646184b85f96e12e8598a0c30c34c5111325aaba24638c10629c9883093126c184e316b0e6184bf6344c4177685314455d15d304b505f8d22fa17eae92315d5cc91262564c505f89a16426c5f8c206b0e623d311c45cc32649936248c99124d8d71964dc4dc8f09b2dc13ebf8ef2be23cb315e6082ae2bd312d4088b425acbfa62304b52455d0912640d24d8911664dc15e525952d57d0912ba06f19742db106f216de85f491665952b22ae9898a6191a05fb62618c10cb0e30cb2225f96e11626c48d730b704d32a5645b85b8e64897e22407d97e5b8b9b2648b1a0ca86bb62634912fc4d9735f4c304d9866091a5281662fc2fe2dcbd98931e57cb797348d99674a505a8c231accab213b16e5f80d6618932fc6594a15e11708b08b5fd232d6df97e12e07f1269197e5ccb70a564d8d2442e42e55b166ae9aa0c12444f84f96a26452848c4b8bf1b40bdae2d885fd5f0ceabebdb320de2fc57c32d7f25d8d04cb1ac4a4652848c693040af92252b1a5a9860c694a264b50a51235fc64caf13e264cb1a605ccaf18d36223d7f294b530c34c5a97285825c57b260bf6642fdb1052b625aab609917f2f652b326842be6196b16b17e30c9106194ac98990912b25ab1a0b7326b5973625233553d))
(br 136
(k 9 15 0x29d9f137196bd85e85286597a4485e96326c182deafad88448598bd694de83eafa5a8136224ab29426c6a8cb27430c6b8c59965482ccab2f42d66b8b595f2cc5dcb59532be6596ac685e98d38c1c660861860961136224cb0e119e2c6989ae16e5396a182384bd57461c6089116f1221225394a0d89224c4c35ec2d424430ceb2a445c2a56b1229888b84898629cb594ac68c88bb96f6b45dc62cbcaa616e9d9572be35ab989d8eb0c34c56b6349d0b331a6557d1872f62f25f59f08913b68475b1a31a45c5aa6213e30c2d420b3e5297a15362c6a862caf8b70cf3426ab3e48845ca993b33e2dc9104f91a2dd5730435a4495b05d304d09310c59a1245952d55d2fc32cc99792e23262fc5eb3a17a718248bc9220354618f25291a3044cb3a1c92946c5e537a384bd6942fc2de8b9876ec32cb334c9b19616ab58cf6ec5fb7e0b5ade22eb18b5aa6dd8a98dfad63acbf22c63cafae617730c1aa4d9731965a86194e14eb5b2622e5e4e36343842d4708bd122d88d8b2abe8bf85386593630c2cc619ce33c56cd36ec32cbf05eb6217354c59b421952d45fab6316312ad863da14c49109b19f5cc2345a99f2fcc116b0bf32ceb22c6246859503eb2a608b0b7a342584e15f42fc558d50ab304e357513)
(br 106
(br 171
(k 7 12 0xc31222e445c2456b172c6848da53b4674c69bd132de8e131264c25c5f8b52945ecc99bd635b104cb7a326c6b222c25cc5cd8d6842b6488489820af8f2658d722e0de59857d172fca56653d030c1849d22e332c693d29422e5298208b304919720b756cb58cca7624656c48c9d22c912fd9f)
(br 181
(k 8 13 0x2c22c27d85e887b1a6b8ef087b32635970c3b3ab986199f048b1a172294274dd922cfa7627c5584893a9189186648963559076b32608ac99e878b998d091091294bb85299e12660b3e5b8df84898b43d912fc1868799315614a658af10f33c56cd708b3265982941b4c319e3050f0c356cbf44c5dc32e3760bd245974ecbf11e32e3126353b17e6ba4614a32cb719764cf71230a56c413a2de62db116ece95b326644910529896c4c896a16648cdeaf61963bc34cb3035cb517edf84f88b17e488186489ae166778d198b2fd3b0af18f3bd9309117e2d45e96e12269a462b234ccf6353d)
(k 9 19 0x1da30ece98d187073af622e5598d0d72c6326afa1ecc8122c59736343b4c6ac6d0819648b32ae8879962ac609222cc196e897a0ca18f43c7d1224c84896a0ab2445a88915f342599c230e2de1ed710afb5ec6887843c7930d990cb244a56c53d01a32f4fb48d5915916348c5655b15930427a558fb15943ca5665bb0b906189d9ce9e8b726c51cd71c6cf8c3857ce16c456d590c9abe5dd8d6446840b3664c14f457c32d471cec982cd931933049b0c9982b982acc10b551ce30af96a38c6fc5c89b16673ab61362ba5cc9f5dd131330b7244ac8574c69362dc574e35dc4f4c694a1f616357cc3026c9163577266c98618b19ae116ae864cc31ae7d88f16e3bd233dc24616634691b32ac83498219d31aaf89e8b530e4cc5dd8d22ed794a31a5746097205eb3ad88d2b2213b17b1ad4cd5f48c57cacab6cc8346ac84d8fb6fc5648b13d0fb5653b48d8d062d2357c6742f4896c55d244bf11311317e5e8c9a7a0ed9822e2d7b7a0de8b364c71a265e8fa2264f4e115905dcce9ee2ee89922182ac97a18205a8fa6097ade9ad08bb5a6745993ad2863cb899e2de5cc5bc708b963da10bf08997232d0f2763425b8718b73dd775756115d13d17a5c86353b09156c674c68998919774ecb19225f89e98d2e42c6608a38dfab622eb1887aee488a544c51c3042452358cf75fd89)))
(br 101
(k 9 16 0x1da67433accb1add8ce97e2661234cd992f633ac690f05ea1e5fb2e0678ed62d8d26634a6f4c6ab23d46c59764433cc99ee21e2eec684f8618ae8bd33d0f1a622c575736ec6357d057a623acbb97e19e29d930cf177326559ea898c986955d2d42bec596aaea460915bcbf1a6458ae8b52dc71d7d1a332e62d930294e15f5636c416e106c98e3afab79d616e15f44ccbb261c2beaf622e15210636227d9b2f5231932ac5b8cf052abe6186c4bd15930c6793218f20cc98488992d50b17d16e31e989936258d4f42f41222fa6791a3162eec99632f62c6be97a898bb98b1ea1863e9ee2f65ac1bb51cc32d6c99634f41722c648a26182de81666190b177385ad0c33ac9d0912b22745eb3a2be5ac17f57cc32d642d9310b58d3d6940e15dc5dcc344c0fa8989117a6785a88997a6085c8bd2fc2f4f7575610b599e30c2d4ed0bf94730c5cc5f85bd732fe2ca21e4fb169886257b2d6186b999e2de33c2f6df8c318b5fcbf0c597e4bab68b8c78574b343c20c316bda1e5cccf18f34d0b4f463caf96f0cf1da2d65e95f186304bf21d57)
(k 9 13 0x15b10a62c5dcbfa761262eed8ad616b15b5fcc5b62388b29172765dc1e45ca46ce8246468e76742e4ed1172d642b2231648c7593b2b6362c88919912e5890b526e14a5cca71a60c36c4c48ae9325acb30e317329c1327196a678ce8992d6624d70ada2e30cbf4f41ae9e82d630c994f4b305a9ae564cf0c33dc4f41e4c50eb09133ca913a2e45e97e1721d69e85f99e0bf18a384cf67c7babab0843d131561da2f59713b06ba46cb8ab3dc19d565995cc35c33cd896335c3e95935da51665e96a05a966918a70479665e98617f1973bc8998655a7a2b65741563ac1eebe92205d2455d664cf27a1596645a84494e7697e1221ce67439dbd1bd2d5130b5564193244bd2d6ce95935ad285e8c397b565bd16b2fc8d091089b7a3e8bd5f45944882accf0878da2ca3e9861725a93216a5643e9b12f53d07d1af39c1222d4cf23461839c5d11a5b82fa899225eabab0845caeac206d17a29417eb99dad2b12316624312878bf1cebf96b2fad885950f04897a21e4c88794a6188b97ecc817322c6ed7d48c48cb70cf16e38d1707593e21c498479222e4e72fd9f55cc1)))))
(br 174
(br 90
(k 9 20 0x5b4047ab62b6b7933304e70b698269839ccdada6a8e30cd98275aae1822e4758304b93556b06a8e72e5610609ce88858cb6b120b739c4ec759721726aac20b91d660a22d68b98b1870b5ab089d885b165cd5716d62431632d890896c4b097f16d0ed24473dbb2d6d58cb3426f4b31e42d65998961c1964882a9661aa32cb91c2b18316ab9122dcb5857c8932cd31630cb4442dd612ae0b758d7f25d7717d044922654b6b121a6ab8cbad615e1735ac795c4376c4afe0cfb762fd112febc815e769122fc70b62ad870865455172244709166f4eb069b1656cb985cc186b18b78b72fa69b762bc9104696e3c832d8b1a13166555b17765db10d35c5110ca9976c46c46c57d16e5fad63623366acb1b76bfa622ee56c694235892e45c5bd09165455cbe84685d65531195684c13a415b1c62da60afe74826ce91c632a2fc22ceb1c2b5b6216d3046545dc38cc10a16856d0d09ce30cb93a454cbb99618232c748679d6b5b122fe15b3044484e936dd817d4c456d956c5bb2e62b6c48b982255b0e758dbb684e90c7b42708488c12fc6ec26cb595f304b9839cc119e5f9d688871838cb935438c2e473aee37a2e5a132a6082e57732a74828c5b854cb720ccf051aee2fa67966708b783e99e32c8886096e3421f4bd1c275ac28986557b1721470b956d890c106250b56c609d2ca8caae2bf863470b621c910b16e30db13a47083b5b1305950449222e42e4e91d6c4ad63121af624c1195684384d0b7aab863da5091b1ed685cb120e730467b2a37a7083cd63685614f40d535ec4ada16b62433e6356d5fcb0aee2dad081773257d1ad2fa60ac25b4b88305611112fad8b42de835c648cb0fa39c719823a41c660826d8b08d2bce95dc445a103e8889926b99eca86946a8cf58448c6797d0b092365467b62de81f635d2316633d61684e10d78a98b19aedd9972fe2fd114c4f7)
(br 78
(k 8 15 0x75ac2628ed0ab9da0d255ce716b324c122232c39cb88e78c12b63325fc73a46488ad8c496b1995fd231bf33260ada0915842beccafe27654cb1b12d69aa0cb0cb3ac911a133e31c8799d2d65c4ab8fa2b6d0b7a6a86597205ecd548c75ac270a7a0cc9d665839ccdab65dc56d6b1c2684d50bb8eb2f432c5dcd538417a73982b08b081c26345cc73b1edd8bf684b09aa3ad1144c2d6b68bb9a10bf1892243765fa46b685fd3319717e28d6d1895ecc116b3422eeb08fa6a8cc961384f7)
(k 9 17 0x4f473819ec39d634d61075ac26285f8ef44408b0d33bd3d2f4cb19913d62432d573b4088b42664890d09969e97a1112f49518a70863823434cc345c56c989da09f16eb99ce17f39c27cd342c5dcbc8b9b427098a284e91890385731ce89b423bc39cbf0ef18916308934ce7044b4270a2613b1422dcd33a5770624ce9a33162ddc9062cbdb126c4e96b4cf874ac2bb92e085afecd83a56d5ac665ad34a1124f45ad9917ece82fcabb1661da10ef011ae4ada5f9d217b39d1317f4f58956c62c22c73afe6246345acbdb12664674e13429e86c56b17ecfa466a817e38c38d7b1b438c56cd0a7aab889a665c8f71710692661461a4abb422e89e8a31134cc8d0691ee38c6d1612bcb085998e2fe799574f4778998bd97f28cab9c61611b4d08bda667b8fade8c48679ad1112fe1162b6bfa26276b09ce3429eba2488bf8b59893dc10e7383bd330da7b81b4f738d9f0f7087192cf9462665ec5fce71a12fe624e30bf5ad135b43bc55d311c62c228cbf8b584d946b685e56d5ec2feb6a662fe5ac38cbdada584585331f4f70ab0478af266559c61ee6982cc910ab2f622cb095b5fce70e73ad132f408d3ac5fcd52fc7985b89baae12267cad8adaae5ed7f2267382f25f99e3cc6a9466285cce71e60cc97139d3108b5b46497a7485dcc499555c3ad6b05acd55c4bc86a891aaec49722e62deab97b0cb03bc9148cd55fc1a62e4d8ae2654262ce8316d8b3630d9532c142316dfa46c4ad69e8758ab1a61ce314354bf1c6bf85f9960892da16e5c9aa2ee5ece3196c4a262ae2b655c1c6bf9a122431c6c49f5ac27d897fc09134d890e355c56cbf0c95fdd30bf15f15e71af61221725f8c932ce93b4c1)))
(k 0 0 0x0)))))
(br 175
(br 101
(br 158
(br 174
(k 7 10 0xcd8ce9d61a33ec244ccae62e6ab8e527ed187d9d644c6ad735ad8d1131a11a15d4b5ae634248da363c48b56e297b6846a4ce8d49d2b886ab322f6d885a8d88eb5c4694354b51d6d4ad60cd93e355a1332abb161660793959d316122394cc9aa1c26b86658b3b57f)
(k 9 17 0x17b2e6ac8b78d1986346bd82257b3ec30d6b5845ec27cbd16130ce96941a12d57b5fc2fad08b517316168c62d992fec9aae16a5fc5acabafa5942f6898bdb46182b595b0b35fc15a6ab16b0b620fb1712fa8b8b9891afe619d222e30d571a30fb6442a5710c317f564b5067a461a348cc35f56b634e50294439aa2c40a1644c68bfb26918bfa1e1ca3a4bf30da30695610e963439474ae2918c696a1823a470b0ab5856cbf1236759931a6942de9195b23c56cbf0d52d4e506098619330a634c32d4182d2985332634b13a462cc297f3842de634b535d1705885895e2dc4f8a10b10af30ca53a46b862d630b9986c6830d5b5ece50d2ae62d6c688b8b715b2bd7b384fb19d199614c88d48b95c4509da7e82d6c5848d173d4d51ae3ac5acfb16d33610a4f8b716130a284154bd17d17d5b4bd8c99b1614b530c64cb09aa748c79a10b55c45b59916d644c29da9085882e50d1660f6749233540891e4b995b10f0bd48d9d3946b8918598529fa16a908529cad185a98274817a4f8a914a2744bb462d4eb03c8a968cbf9c2618b98b68bf33c3a4b11570a948c559c21ae3a4b515b17e0a39d2ad96a44c39573354356b98b534617e2d4645ab33664d5b30d6b05a84790f0fa6a59d3941863569185eca52fd7f0cd9211fa3a2bd94a03e9860aa6a8b12d472b52ad82fc354b52957318d15b6a490ada7484b8e518e34c4e8a9385170b90e94847282856d3045fc3a4b90e95b4b53b414a7282d43c94a13216a528a9394c30b50b5294b10b50b1186484429d216a548d70c30b5294e52f42b6d487494a16a34215ad48f27283e8adb524e874ada6a813e568c317ad482a96a7683f827c7f2a4bd8729d61ca3ac79058916173294508ad2bc194bb06b2a4fd03c8d48ca0f25083db227e81e49f3ac1f4a9274e13ed75))
(br 173
(br 144
(k 8 17 0x16e5ac584c313e64830cbd2fc34ad480ad665914e56d16b514b88bd8c3326ac866c6a4c89cd0ad5b4790fb18a6493e15a2da5a8b698225d451125645f96d32432244942618332bc99117eb68cd8e6b26d4aa6ba830d6b1455fc37e66c6293e2da61aeac29da11630c648ac84e4ad5b42d430c4f95aba8ac96d2fc2ea61b0a7699e2fe0bf664644d35d41a6a2b0a5c4d51ae0bd5e4b89450fd0bd5b5750c50b71af64d6d5cc314192c9ada3f45b4bd2e217a2d5796a464c325ad2dab08768769863f5850b514a2f4a2afa748768272768bd6652316e64cbe8bc8ed2fcf5)
(k 9 16 0x7e8fb1a628a5a8b6a720cca8a4fcb78a2af67e85dd6d2f29c8a2afe09fb327e87a8bcb4a5ed390fb1da45c61a8ac897e13a1c27e8bd0fd3544e523179284294478c316e5a8d30b538c3942f27599e09d394c30b51d65b4bd1a535445ce31390c116ab683c8c113a5c8cca8a13a619da5f85b8eb17e384514ed3242a65a833cb53047d82644796a2fcc30bd32427c4e4b69865dc614cc991192a29da34c332d49450a1192b69aa48cad294648614af2842b49192e7e87690a1926a43ed452464e8d30ed15a9c9c21a55dc28a7e8ed6441fc9988916a35a2d49d05ab4a5e4ed09713a2d4fd0b53325eb520ad5157d394182649c643aea0675776642fd7f0a29993ec664bf64419d665772f25fcc91a72fe30d7b0eb1da325931a52d4fd05e9d60793f4e10c93b5750fd3041fa584bcb5a16aba846b3a7280e133a918ce97ebb85f8ed5fd990c30b713e7d8c897ebd85a8e364d39564674be84ccc90c93b4324c330411a72b4a0b91915b45e85bac232471ada10e5c8c32b28697d5d4d896a0c9674674e4b22191564645796646458513f09f97e162b097345c918c2986d2845cd8af6be8588a118648c2c42c4c31da2f4b50c11535cc54c8932428ec297329423ca98c32fd753f41dad287697f674c997b1ad5e4434ce8d29793b591061af616a2fed6b26b0842993322b68618bd9da2f416e21cb518686aea9c83b57b2ee5fcb685a85f9faba82845a9753b430cfd6143f57d514e9))
(br 137
(k 8 16 0x64d611a52c6bc82d6b696a1d616ac9ac21335843acc9ad660b022e26046157d2e61855ad791815fd2117f57421eceb26584b6864d7330cc116b2cc6782e66ab962fe64ddb071982cd96d6840cf3546c4c32d430276a422667d871a1ec285a8b69923361f6b99931933249f3ad750e52ba30a5a87595d0cf1d65756d0e319e1c635e5f83c81e4cf2d5730ecae6649d6bc8734635792d45e5b11b12f661b0aba8bd8c09755e56154cac86a5931750c58cf1f6728e91dac987d821cc92d45751109f3b43ed932d675ae61da44474833c47c5a92e76aeac283a41eeb59753543a4ed6143547a85a9d23b593076ced186ba87bad6678324b51da75adaa28bc8c68e90c130c7d8a29dac9831a74b26d881c68b8c351472b3a22e3ec604e558549)
(br 143
(k 8 14 0x17d55cc58759775b41da0ed2d5752d6b685b4ed3ecb6ab25b4ed5dc7587699e2c668cb69865acbf09c861aa65f8a986797eba96b17526d7977c5e4c98c9a922ea5647bafe0ae9d2b69791912f2baaa65ac1da2b47ba8a15aabb162c62a6b69790ed0cf2d4ae97962cb597ee682ae3f4bf3b4ba89c9ee17e224224b53a41752d4f70893a45f9ca2f23945acf72cc2d65e5212b216a16a4597e0b196b2ee5e4b53b575179394cf1392ae64cba85fad675b520b33ecc58c0aa62b2b58b5b2632264cc35842d42fc58d593f43f43dc749a32eabd8ba96aa2858cfb1210b53a4ed51c3f43f42d5933a4ba9862f21da5a87e96107697eba986a987487d8b505e982749935d43b5215ad85)
(k 9 16 0x2ae2b22fe5f8d19c607699e5fb169c87b8e930419216ac29f61da6157f0fb17f2d4bf0ed19b5e4d19c6ba89f8332ab82c5794fcfd0eb17e3b5396441572cc38d3f19e5882a5230bd1325f8fb0b69625a8a39867589c8bcaa6768186604b52ae768e305e96a2c4708fb0b52fceb21c55c718768b526633cbf15734c6b8604b119e17e4f8c33acc15d415e998b52d630c48c2cc64a8e0792d53f03caf2a9848c4fc873545e90aba89105eaea28e6197d2e21925d57930412e7684b82956d354b50ba96d2d4c34e4e9033ced043b56758e34e44e5810b53f5595cc33a6e593342186395914cd731912feb58bf8728d51a1246bfb5663cfb17b0e90eb3ec7b8ce92e34c6b43a56d21a38cb564da30ba8b69911235d4b50bbaeabdb4617638d171811db2ee30d912fe3225d5a30b564d3355c2fe35e3ec7582d5912c5730649176bd935d464d210b50d5966d085a97f64c5d5850c3304e90d596b182bf9a33dd471171173a58b0b50fd0e90c8b4a2dabab465a82d575302bcae631e614645ab035d8f5cd750ac8e96ac7bb262e6c09f63621fa7d85896a072dd33f5a50b797ed88759b1605ad08b85889f352d29fa3265e5390b56c4e90ab3dd8b0fb0e95cc3f4b131616a17e7e9b13543ad815ad3f0c90b999e5a8d78c59856048b26633a61aa6b08a28c10ed3f4061922284bf0b19865a8529927e8be9ca514e90e92c4302302bf96a2f2728c13dc48c8b87eaf23b42c25a8b09ca3f4fb07d97916f45cfd1ca3b57356549)))))
(br 171
(br 143
(k 8 12 0x26cbf8bf352cd83e4c30f935c698c68f90b99f2336bb9865d85faf60e95b58b15930633ac898d1915d4b685f8ac870aeab996d2d4eb68c19234a5a9755cc2e66797e17e0cf1865fada5d4604354baada5a9f20708e564474ae63225ab26b58bb9751833162ea729f20b50b598b6a4b697e7c84d8b9976192698c35dce90d9867b4eb99752f618d5ccbdb46192c1864ada0bf3a58b3ad5d030cc122c5b8c702e4f922cbf027d8b30435ebb84b9215b4c162c5cc25d7766cbf090b266385f8971211d2564c130c9b08b33c17e7c8b683a56d64cc35ac3f41ca5fb0613aac82fd59304305753aced)
(k 9 16 0x6bccf05ece71c2d08cf57439d1715d3ac31c39ceb4cc0e75bda319e3acc30cf2463e469ad61c25ec17613a304c58d64ec3053d2d48b9ce0e51ce3a53b30d7f04db0609e9aa728cd9d23b4739760e71ca3e4b50c15741369e9da1f261af62c23949ea7615d5bc728ed1613626956145cae8ed5dc302769770ed39cae8e533c1a62925b45d9aa8b8ed16d575a10ed2ba7c87696b2ba75b16336609230cf22cbd9da1493e491b4639c6796a5d82dced3ac306d19863027a9666a8c32465dd832f68b8608b31f23ad5d0e70c198e758c33369983550d5ad732fc4eccd8b08d08918e73ac674f9336b9a6662c66cb6860d8d3065f8e92b2a49751755b4b518f1b164467475b0616d2d53b121306c5ac21762eab093b30da30d7ade316665731a160c3057f5740c148d7327ab59ae1915b4ba97f3161162ec33ceb5cc2da2925b58d2d43956106853d10d5857b0b566d7568c2d49eb622ea2ea336608b55b4b9a660eb33d5d02d5832ba6a84f4d517518b4f5af30434c2fab093d305930d32f62fc62cbb5dc60c748a51732ea60b368b9c62422d42fce503956f306bd96633a608eb19917b0bda4627ad096a18675aea0304bd6947e96a1236a4758c35d5610ba96a4343959d5c458c48c75aea2e25d4524b51a9564e5635a30e7062da139cc11a13527c85f835ceb5cc2e6c6b465fcbda46ae8b98ae81a4bf5d49da4606a9723d4618c748d7b316182d79931f21822dceb3b537))
(br 181
(br 143
(k 8 17 0x336b98ccb220ba98e2cd7317d2ea6785a87e9c20b69861aaba9da16a7099e35c0a55d4c31f674b0a1822ba644b68c73543a46a4b68f657464cc33a4c716d354b516615d2d460cc72dc6b82dd7d16a674ae8baada6781867296e09d23c3945a96e6a87296615d3a4ba98e7d9f206b96a16a30ce90fb3f5850c1326b08604c99823f474831cfb1df3525aaeab99d6a3834e639fa2da362362c2aea68cc883a41fa67b0e18ecd87eb0abab52185352bab4a1a9615932d4648bc9610d55b461c64dab3522c2d296a3463466441d6b68619da19377cad6a4b50eb665750c30cf1aacc8c39612f2d28665a730e1d6cd9a35d4bf4e55b)
(br 137
(k 8 15 0x2a45e41da90aea5b4d31213ac3549d0eb604075bbed48adb2221a355850748ed615790d530ab6aea2da1da6ab025a8b683a5753023ac6bae616a3543027696d34c748eb0b535d851811aeb09822e264c3e4c9ac2182be97f2f22eaad9ca352ae833c5d4674ae98d6045a9f26a9cd3021a6d48c18f76e430d9306a4a13e4b51666a85ccc98f517e6a99eb68eb0b716a1aa5f8c51863ac1865f9da0b68d7354b533c38262cd19731ee6a9a6c280d89a62742b45789d665852ea332332e0ada76872834d991cad3b3a6a872afaad856cc30e53540c356caf3242faad9850b30b330d6d2d4324c29ae3261aa2d4628cc84fb06b99f22da05a96e76b0a6746157d16d33a5f4ad56cd33a5450b68d70bf3ac2c25d4b53945647c8f716a699821a91936345d4c2b625a8c89712ea1a6c685d5932d4e50c6b16908d8834dd16755d3553d)
(br 173
(k 9 17 0x2ea18215a9c9452ea678ba9a50ed1121a92256d17d2da514ad05caea9e98e7485b4cf3ac708e506aa420ad5d5390ad056b82c2a8a0c74e41da4f4be96a2fa322b6aea908614ed030cad2846a4b55b4bea8a7489c945384729a61f218616a3e4b719f31ce919e090b52645752726a89c9c227a2fa56461da930ce548c4f4638cf05797530c639fa6649ca461fa648a29a67082849c98e2da2da6189f2d42dc578c73245d43246aa422faa28b134ce909f16a31ceb0b501867eb52ac86985a99130d3d48ce52cc31ca28589ca0e116d2c41c258b52ba85e4b134ac1870ab21732c28697d3a43f43846c4e95d53d2d41d2be833e74ada9c8b685a8c14f44f45a9d2baa4619f1d6b99451fa649ae06a486aea5b4d34e41a690838269ada1a69c96a6641a690b4a2722724f4c716d02f4c70ad30da94f5215d45f4186be95a352332c2adaa29d22726b85b8ba8ccb3e618d30b135ce50eb15e0ad394172728e92dc5d430e57b0a709861d217d3a4e397f30cc707092a4f4d73f427c5b85bb6233e9c8ac9710b55d4e509d1ca35c5d9fa05b91e5a939332638ba96d514d53ec2e23f4b69aa5149c8618619f20c38c3b22b697934a18a352bc9455d53934c172ba971173564564a29862725156d354ed0f935c4f417217a639874f40d4aeac2a7a6aa421927e8cc8579da3f5390ccada1923e57d5142249c8d2890aea514d31870c38da6996a619d22723047e97513916e408cdae616227cc90fd30ceb13919d2e2d899916f5f45f5451a9191274598d4af2ba85e5390c32dc4f4e9182355a5394bf)
(k 9 13 0x3f4e1584728638cf0d31d64f8638cf35428e749863e5730c68a13f57f384304e90ae8f75fce5063afe31a6943957f30cb51210e9634d34f432469860cc30e3a7e64cd327c4f4cf0cf3e41853847485a9ca61afed18b08d295d2fe9eb1606aae67685cd3f3a40b74fd733ac33a2da588569aa34a354c0ae63e53f5845857f19f2ba1ca3a58d07e99eba82e6574eb3f43ac699820f9574574fd3541229186099e31a6a9cac587283958d2ba1a9574f93557f4f4bf09c8b987bb0a5a9aa30e31c5f8c3a466145cd93069a723947ea7e2427cac21912e62fc123284c29fa7085d5a3122be973394909d2618578c2ac62e6ba98e15d1ca484e934c2e2c68c89b91a32e6728d1b520b72d5b15d41426a4634d896a91aba14230c2949f97e31c16e709667e9aa9e9f607596aa38748e11731733a45ccd55b45ccfb074ada6058b4fc346b7891a722b2c08f91a51a53044e87496a302272b696236267cd505f8fb674e505a9d27e8f94fd610645232da6a86ab0a2ba7c8c285a95d48c7596e0fd6142d46084e8c10c12d55d48d7f0748b0b4a2e2cf86ab1a728362919aaae89f9853f58b0fd0fd6343f575171575734f4d7))))
(br 91
(br 136
(k 8 15 0x6b8b087eb52ad84fcbf0bf5248983f5850fd584b297d56c0bf5d55b226bf813f6a47097aba8c19750a52fcfd060a92be82fc58a9244d8d07597e13a3255b0eb44d4568cb50eb05d4bf38c2ecd73f454c3f4b1394394f71d23aceb3a4d71376141aec0ac22b42ea2c45d4e935c7b9363028984882c4914ec2c46b8e9294bf0fd1c23942fd3956cb50d70b54dc5989f92e2943f58519e1fa394c10c917e35c524b0b16192899d616a2fa7285f8d71c22ea739fa1a62d53956c8b5e406b9d6b997f5846145157d0e75b41c65886b96a18a11e35cb12da738875d461c24da30eb67c28a648e518ac897e16d514e956c2b63246b85d55b3554518228a5aa269982266a9ee0b3514c687d1452b45e9c61c66b85d4e356c0a2aea5fab67287295b3a51718b2f63ad5d)
(br 156
(k 9 15 0x61cbe9ab276176c18eb1833562ccb31d62b2ce8e94cc8b8be8d75e5730eb0cf5ccbf02ed23166ac8d097e1669dafe38c1d23acbf16a38c3a4588bf35d8b0b30708b33f4314eb2daac8f93ec5845d457ada0ed2da5f99e2c22fc1d2ba9da6a85e8b535c2d4ba8fd0c535c224ed3ec2f25b4e9056aea5e42ea5691e15ab68cc8a2b225e4bf3b43b4f534c17e728d70709fa15ad68e90bf1a53a59d5e43a47ab221c23221c2ceb0eb08352729fa1992fe61861b0ece8bd1612e670ab21ea3326ac2b5873a56d0e519d1a933a7295a0c71aa30e5a9d2b683a4b52f4694b985a95a39a5e9c2baa46ad85eca9af20e91cebc86a9c60eb38c4d9dab981aa5a9c634c5fb461335cc39c7585fa76d19ae1912b29d871af6bf86a839d733acfb1870bf3b47d817ea999ebcb1635a5d4d09a5074adacc8e885ccb11dab68ba9d2c882d4ed1a661c618628719aa7dab21623225b43a5872d464cc39a60e72c46a9f60b50fa74b4ab085a8e31a639c2d4d29d2bcab6868ae9a315d0d33b426cc30bb8f95cc4d96a0e51ae4db06d58728b09633e40b55d4749f2b99f61f21f2638cf17ebd816a769361733a4599f6c983d4d317e2943b4cf62c384694394698f217ec887491a1a6384a130c2b42eabd9451832f6ac8619215b4bf3b41a960da3322175385791911f2b6864d6d2b21361d25b4c316d2fc5b4d4b06ba9da5a816a699c23946643957919d2cac98674ad5d4c302d5752b4594fd35434a3525aaea2eac89793b431c568ed175175644c9859b32274d55b4fb56d1f)
(br 126
(br 191
(k 8 13 0xc32cc30cd706098b35c1aa3c8c92cc39d5b22c558999c6186354292b99611c65986aab61aa919f616a0e956c598ad9ae4586b84e96631c2ccc32467d8354951c615b4f4d71d25d85986ac4aae67d8e32ac2c66b86bb161aa39d5b08b2cc5585ccb30b36145cd5b2467d8c09c6f98660ed1660c9123394b308f3a53b30c2cc3a4c918e3942ccd53ec354609c6278558384728ed5d55b19248c528b33a4254589aa04e9c2599861aa31ced161394fb0c29160b55d55b1f66b8e360c3043955b1ae38c172c397528a6184f55d2ac192ad9331c6bd830d493ecbf)
(br 201
(k 7 12 0x2ea70890b3e34aac825c3d986d496a2b645c1ce1fc47ab66196662c67c11ec29861d2346aca920e1514ad1495842b2a4ae61ca246294ad394c31d209d2cc1dc23d5b30c5d4b1ac623cc2986d78d7847986c19c205a98627c589d23acc74f4fb01756a5593245d4ac9aa7d8ed4dc16a678649860a49ca618e10e93245d4d53ed1f0fb1821f63047d1324cce3)
(br 211
(k 8 13 0x17d4ec758346bd96a7187486ba7ac582bac59d65f8d193338c75af616a6b84597e1535e422d5d62c5249e8e92ed73045af21922d4eb0eb0eb35d5d08f18535cbb1da38d370bc95d2ec322458e962d1f0c91ae246708e707599248c3a4758e32fc9908f30e30e5f8e91c630e6b8748ba8e935c39cad1c62fc90af25a8324909ae38d33067a3e1725f9daad8ba94533e1ce38456cc71ae0f616a56c933548905c9ca38c648e12cc4f430aac93d384748e318e2fca5059a6e23c192908bf35ceb0e913d0b99ca59895354638bf48cfb)
(k 9 18 0x524d51852e647c9b9c23d47189b852a9204c9ea294ab1493ec75b322ba3ecbd8eb2441452449f987644cfab62b65e8524ad9ca3b46b8eb1c6c197e1a556c385831ae1774dc8f848d8756da90971d62b6619cb3063ecbf1c60bd234c88c117e324664795cd5915908f17e918c28a98c3266b98adab28685f9851c6a483ad791f6574bda6e2e62ba4486492e2fc528c10fb6151f3a4594384665596440bf354ed1d639c71860cc135c7491a061b4a6457b1655bc2b6b2b0e2e661d590adade5ed710e33163ed5d1e456c0f2aea464fc574c10c3614a14f41ae30cfb0b54fca995905a870b0a1d248da91c639c8f0e10d551c33ea398e7d8224ad32439c6196634a64454c749922425086a4c29d2484b535c1792e5532b2514bf56c2fc18331da90e52942cc529aa246322bd9631aa6e4d09bf48cb18d4b06d182cda15cce13ec3ecd70fb38c674242d8b3e0c36945ab422cacc8e28e91a5614284715a55ec6fc5ec708b517ef18d2acac1b520599aa1653ec6b9c2d48a5172c88708294d519133e5ece13ec3a4528b91850fb1ae28591384c37455b4f42ec60cc8ab61da5581ece118e28e28ec2973354fb030ce51daad8fb2fd1f1a91532f6ce86b8a51d6384ae96a1d217e39c759922e6324d70b515a708e35e46a42d471b3e1aa2d5850d49aa0a13559f19f35d3d2ba2b4fb0d597b5dc3855b1d676a6eba8c798335667c35c5fb0e35ec089fb160eb4dc3a51f0b7ab662c1d2adb0e6b8e315930261cbf06bb523527486797e38c2fc6b8e356470b465a8b98bd99f30eada66166172354bf0468d52ca2fd5b1766ba2e1ae2fc8f87485647091f3a4b51ce30e354739661666481ecb5166324d70e52fd5b30c4f4ac87195e166728598ad91e2b6648599aa2b65f8ad9ae27ac5b0e1af5dcc28d5a46c089e97b19f27a3ad832e61870b560d3d33ead8cf8eb51d753ed61))))
(br 116
(br 186
(k 9 17 0x3246991f2b4768384b687d25c7c88696d56c528b695b5142c248c9f95b1f435409aad94a9e83287104a8b21da3887d0c4e1076ab6a2b6215b2f4324d890d26e189d60bd6842f4adb5264425cad8f951c1aa38a7a2b6a28e31f62f4c947d3d48c9f83db421447d56ca11d61623ad732c2ac9450fa4a87578456ca293d03e8712f4e16c41aa3e93d2244905eaf60e14f4b096d13754d230d8a6e6ac30c4ba3ebb8dc9910c96e4bcb5a2da6995a30a5e8a2afa1124dced1373a29eab626e9f8769f23083b49e8ad9231f49fb520fa30a5e55b15b2f23259f266b68649d613d1f4e106c4892b476a8a27a528f25a80c956d6d1d63e85a8c90fa16aac97a1c6528c503e8b12d45ea1a0c92f64d83256d56c5d9da60864d1f0be8fa2f476ab62b6bd8eb0b995a2da5a8bd8973b40b56c4ed0af0b51b92b5ad0a15b4beb522fa186186b695a38a76b22ada8a2c223e5682ee5d95a9b8ae8ad5cc584b997a1795b46e419299ada2da5a95aad8bd8bb04a96a3255b3b553045d2313e34cad03b4c30fad496d2d45c8a506186c4a527d5b2f61a956c6846a55b1f4b53541840fa5a9aa39c6097a9ea4223e1452f648c79137644514b52b45157d11f5740bf4dd230b5354bd007f48cc3372568b10c32d5a90c32e4182918fb0cc9b148cbd9862d417b6c4d51e4a54f4e5)
(k 8 12 0xc50b53542da579920c36ac16aad9920ad2d4448a53ed1f0568b69daad82d4568915b42b4ed3ecd351448c698b52fa2d53d23e56d7117d5144f43ec514c3634bea920d29f69e8e32e631a9bab27281a6a2a3e4dc1820ad3b4d3192b68c2afaad83ed452da35a35ab69710b55f55b5cc05a9f6d79372b6638ad9a69ea4209e9f2176bbaba2b65249e84f5875f46a460d492f2c68ce85aa7aac95d3945c44f4b531a28ebc8bd87ca7aae85a93b5b5211210529f62b6648bf1e430c7d9211a50e22ba5ed212d42faad9925785dd1f0628ad5f55b6ac090aee4d9853542d46495a2fcf715b14a72a8abf867cbda7a2f427e8b9a96c40d527a4889eb5230ebe96d0892f4b548561))
(br 176
(k 9 17 0x4cd6d08d2f44cd0d05997a2748699228ebe85e91721ad283eda922e23e3ed470bf1a661c61d131ee1c68b9335b45b47d95a2fa23e7b959774c523e6bcc58d70c9266b68998c51ae4e9b10e113f38d170e71833ad79070af238c998fb2b5ad0fb1c635c5f97a1c6304c38719ee22638cc39d64cc224fb434b50b69922663ec19430d7b266568598435d91f44cc95324e10c90568d73247d93d384be97a1791473ecbd13a1ae648953ac10d54cbd038d0d35aa98fa1833eca98a990d6ad810354e71c6ad835d473ad6d1831a62f43ecad1792661ae5eaa6708d18d197335c38410eb6a1aada7e30a1ce6284c8892f4b68ada1aac80f26a8d70d51f5a9071b5e1526b9c21aab6a7a5a85b53316d2f247c274be8b697d3acd727a5a851ceb1ce6285e4999c65ec5b4eb4342b65a9791ee39cbd9330648b512a6b89b0e710d2da5a8fa2cceb2f4c15d42d4ce860a2e2f40914f5cd0488e14f59116a27a3e82f648a7a3843e9816b41622fc352c8a7a2d5f52b42d4bd6c467cc18f717b4f45fafa0d72d46b418256d1716630e7da7a2fa4696213a4f4bf0c38fb4f43059d56447cf769416a56856b020512b43ecf71f46057d17d2f42b670a7a0ad2fa588bf17a4f4b92b2ba9ca19e3142665e8999ae13a7d99216d3145a9f23dc6981f4f73542fac39173d41aa1ae314b52742d56d27a30e326599792f42f4fb39d21)
(k 9 18 0x3b4ce839d3735c718b69730b535d130ed0b310d26d731ae38c18271a7a18233aae99113d68d376ac2ec868645131915cc644b98c8a265aa7a33a3465a8c304bb5276a6e1365ccd195d47d7b19f1ca09d0b55b4f916d3062958551c3847283c87d0b55b42b44e8c29a32d4e148c7c8d18d18d89b9614c896a2144e96d2953d0528b347c5cd9d0c2a3ec882d4f95b5453ec2fc7d8d285fb22bd93309eb267d9d1192c3971047c79266d4b0a352d29b916d16d44c2853d684434b68718f2ac87690d392c889e87095a6a435ca56c40c2b69592fcb50ac96a6c46393330438c1e4e51a91426449d19230a3525696a16a1cec8ada16a644224c93b54502d58311f087284d33b52156c1b10e30fb3ddad52461d596046346acbda8e0b12d55b0d8af618e43c2d57b3045d8708c30b545c9d1b156d3d5d42462465aa7a1b105f922d4a7a604f92ee3561c291ab2ae8675591475d40c5b625a90f35c2d4d8ab631a7185ecc32cd3d030d493ec719ee061b3aa493b0244b562cbd95b4f4bf3946aca395b0ad9da9d85a856d176bc16aba9da35c3e55d1669ea421ee18612a14a7b9f6316ae84b9da8f847cf75b45f8718fb060d73274bd872d732ec559f216a2958b17b2cd131330ba9927684a866467591275133ec274bf1650ed6142b5752d55b5157f))))))
(br 191
(br 116
(k 9 18 0x7298618d2f64baf22eeae84f424caf2da4e412676917304e302cc2c4c126c4f422d8756d1707b4ecd703b9265d86344ed8509b059b0e9eab66b8bb27c0b30b31ac931823e57b0f91aa182499360719da498c156c27abd8d292156c56cb345c2bc3364d98217528a4e49b56c9f31c18e5988f22617347cb093d2f64d847c8f22c5cc4d82f2ae9368984d9ae4dd9b17730a5d93d6a5b16c5b14f4b31a15e5751ca06ad7b4f472b42d28b08baaf29c8d28569855f545175272352d28d4a7ac3ab60adb0e6ba766196a0598baab647815aad85694a0fe448b327ce50b30b31fcf730c718394574b99aa2b66193e5d85d81f24788930ce10c32f47195e22e27c27c5985d45695d27cf91e4574a284e55b0bd34a4dc895d4599860f61126195e58cc73ec0d0ab64dc9c96a11e7e8c113b13609b524fb09f56c2b64f94923ce530c2422c29c856cc30c34f4e51821ca6293e5d84ec4d9ca272484634e52665d8be92115b30eba96d2720bb4f58d2d4d748c1764b864d1711614764cc396a11e618c9a762b24f43ecbdaea17b5853905a9aa2f46296d485a12cc13b2ccfd0b34843b54561431c4842d545314f917903c9b14f4bc93906293d1861c2d8aeac396a11e15e0d64798e34a5d4bc9ae7e8bea8aad85d85753d62c51d3b17556c8998273813656c5b4c151d7509d96631c5d8ad9ae7e84d863ab69095d0b315e23ebb85d5a91c63f4be8ad0569f6ceab6a29921392f615aba98756c30c1aa768fd0911a545ce516ad48695872c61da18256cb512161d7531a5c82423425a9aa0792d4c35d4a50f95753d0c3a4257462d8d5b45f4c68618a53f54909cb1a61c1862bcfd122cc89c87db1a2d4e50bb27256d751992ea6095d5640af3b55b514bf)
(br 136
(k 7 12 0x1390c95155b0ae9c631c7297e31c998b52ba6a86085fb4256cd70c715b35ce160c57456c56ce55142b6a295d38d130b307e97d1caad9ae2b67181fa5a95d51c13aad8b3514e705e8e356cbf5d417551cae9922925745f9aa28e6b8648bf514f7)
(br 126
(k 8 18 0x18e15956cc327a3d45982ccc30c315b644b117b2761e4559661f62d55b09d9664b9863242ccad98eac82d4276578d796a599869e9c208f1662b6568b095b5642acada7a619ca24207d92abaab630a3eccd861d854ec30d5b192ac814a7096a9e9ae09335cad8ad9f635651c2cd5b23c25c11e618619ae2ea5dab635656c5d8c71862b235c911212f4b31371ae15935cbb2b66086618e4dc6b85a8b9159244618ac97a5982e53d13b564c105789735c5986b92627a5d460986ad8d6738ad856c6097a182ccab25d418276a7a718638c316635c16aad8358639625d8614b093d2cc2cc4789756cc3061ab22b64a9ae7087d86196635ce515d1f615e558ed38d830999172ec27cd71560932cc2ccbb17556c56cc10b330ce70ad92315b1924dcb9354619da1231a918b22d3d35435d5b0bcab62b691986728738ab38cbf)
(k 9 18 0x13d172564c09862fc2e46b872aea604f91922f67b8ba8c5b26186bd8b6b0273868d7518145c999c610d51c768d0ada56c7841c2d0870b52fc82cde1352bda7a342226a3830ed6a927b8435871daacb021234f43b51f13d6845d49eb0ed881e4d898151c435496946acf086b891b56342bda7a6049d87b9595258d19b33a63418b35c5d862cb52fd3d48c4f4b31131762fcc18d493a2d4f95743b47b9470c3156899591852c23253351cad97b05597b2843b4b518e9eaea35a5d476b4a1ee07194a9e8ed5d5b108b9221da6382853d43c99b3227a18eb689197b5655d3043021f6a398d44cad8d69592c431a38d592c27b8bf2760588bf635832b2a48acaba2b221eba830c5d4ad1c611e5f8f235c5ecc7b22d8827cf9574186c8b1a2f661cae96606b98b5258d3225c461d6504eb5e48c36259b4256c342d89aeba8b89a9574b54f4e504eb5a16a39d470c71370ab31cadab22ec5f9da63448ca3aba16616a1ea2d4d761c2747b8609ce8b8918c69f2ae8738d497e76a7a9088f8f71c62fc30c3dd852da2927194a04b8f730c578ab47c718c597ebb83851f0c9a267285895909d2fd492cc09f3ecd288d1420f21764f87d98b2acbf0d4ada5aa267c835a7d93a13a8b8ba96a0325ad5d49d30c1926c5751ab332675912b45d4ac889b3212e908d897e76ab6a29aa0bb9862c27c8fb3547a8589611a10b3585593840b547cb13941ca7d8b09c235cf705887d9590d8b269d97b5847b966738564c7059a1a6a85a9827182cd0d2da5f86a811eba9c21c2ac8e530c266ba99d0d53ec5a90d35c16a7698e1aa7186b4ceab2738bc8ad33a2f4768728768c3354718e75d4bf56d39))))
(br 201
(br 116
(br 71
(k 8 15 0x6a9c62bc0ad28e4ccb30ad1665785992e5a85a98a2b6609ce18556c47c9b07693e354739f62b69987d82d5210b52dabaab68b98e0bd2b24e4a2913182738bd8b6875b0a8f826d1f5849e8b30ed1fa112b68ba8b6b52362be9712b48921a3f4d28bd2fa5b5610d49a35d4b897d2da9e845cd18bd5d58556cb51611751fa9e94916330e31c9123e30e5d4614ba98ead81e4c73ac2f6514ba8baa72ad95e17b4f447cad93e729f615b2de2b6d19ca1ca608e6aea9b98622647c9b8b694562c514b08a2ae22b6beb623161451ca5a92156da31130b6a4239430cb556d870484ad1752c2614be96d27a1b47c96a618930ad036889126ad9862cc9f3ecd3)
(k 9 16 0x1da698c91c6ad98b0d31c662cb32e615b34c39caf18689862cb30ee2bc4ccc73ec22eb998b0579ce38c45cc707f0b527c579861da69ab60af13d31c4f49f5cca484fab67d834c61a8a89bbe0e71865a813b6844ecc32d5a327c1a64f9da06196a304ed2bc17556ced31c27c598d312131c579f69b856cc906b0ad9261824f9365a8fb1d60af3242e6d585d45798e27d5b2d4514b695e13e6383f8b515e7c8514af2255b0a295e529f62da6086486acb996a192ad9364dc970970972d43f85890e759860d4b0630c45830c9f26c1924495ead826cc325c5b4c134d1f1171a61332f6b996622e1392665996a38c1ce8b98e0af06498e4db5e618619a6ad830d491d656c18a57856caf30d4544c2bc34c6186993ed1a6e06389726c7585f4d4b62ad9868f82da5a9391ca618bd19227c30c4f4408ad9372b456d7327cd301fcc32d44f9ce0a28d66189e8618f93942d5390ad514d317a11f15b23e56a8a6495e09f5642d52101f53d2b647cb55d416d5ccbaab69c80b52b4c31aa8fa8a639f63d82b613344c324fb5149b95e4842bcc139c75828a649660c13251305284f4adbbe4f9ca35e394af3ec06fc7f3ecad93e728eb15e3053730c6942fad89ca1863ec2bc27c569da8fa8a28a3544dc6a9860c32b4c50c109f2b4ed4843ec5151326e47d8d34c67))
(br 136
(k 6 13 0x5848b98b0e356c1c631d3322e34658439c39c8b9262d422e4cce71ec69ab6ba875b063dcb30e31d656c635492b62cc728b916a738ad9922da2cc699aa38c75a8a30e67a261ca1a627cf715b39d37)
(br 126
(k 8 16 0xc32662ac087384c91ca332244618418f673ab63ac5cc5cce76bc3541666a8c739c35e708b31da3ac744589ce2c22b4bd073966ac9861162422ccb533c8f13d1d623d8b0d50adb8a2f468daf2d4769c61492cc10e57ab63ac52456457ab629227a2bdaf13d6142cd610ccaf62bc8f30ac1858afa0b53b4ac95e2f48f5d55b0ad95eb99c20b34f4b99610b956ce530c7180b34f4b091e0ee23c9f30c524b095b39cd50e70c91daad84a8b33547198e7d832421a3ed592d4e715b1da638e34dc30c3945d472ab631c384cf1d65a830c2d4cf0e1285753b42e62eaad84fa92618c73ed1f)
(k 9 17 0xd796d17a5995b15b44c6058b0b318631ceb11f226678c595b34c2b2d18c5a2e7180bd2cc2cc8fb4a619222ea16a9e97217aac8beb027288f8fb1874343259d05ab0e4cd6d08b8fb2d49d061a7a33a3220f2ce922568e30e12cc2265e87dab26b5a507d91f166d6987604e50608d36b462c8f9ee4f52109ea2e0ab45c998b35cc39c71b4635e6190d23c26cc70508c5484d30c7324384b304d9621668b9ce1da4cc8b9c6ad84cd5b0ed18756cd309d15b2bc598c13244f413d2746456d56daf21a30630cb32d428ab69851335ccab0c91ce0b34f4b55ed130ad84d8ac95e769a62b618234ced39c718b985ab52638ad8c2ab213ed19869b8384b530e03044498e2bcb50c325c9b0c134c2da5a8cf12134d5b3b51f09d0c31a6ad84eada1376446a447d915ccb083f97b0a532287a7a728ad9cd11f26ed4886b2227eb08438e723eb9839cb31a630d6d0f71862da478ad87096630c9f4f4b50ada8a639f6ba9aa3be4cc5597b22e3ac0ab4cc76a1a718584acae67d84847bac2c586a873a66346718628479af0b12b2b99aa7d8588f762d6d1870d53ec5d4b685886aada1ce38c2ccd55650d2d42ea5a823c2b462aea5cced4846a58334d5b02da3855b15b162584e530cb505b45b5732d4ed31c0b33941da11e56aea5b55b30c354c518e7d856d2105696a61d7533c1367698b1f60909daba96530611e186568f5162b6ab63dcd347d39))))
(br 211
(br 136
(k 8 12 0x5e8adafa0e567c43ce317315344ceb30454d8d0738bf56c2eaad9c633eb9a720c956c62d9f15b644fd0ad8c93ac3045cc719fa3dd791132b634a302c897d5e4e50c530e7493217d5246346056162c634bea2630a4fd370eb2fab98be8748cf1a62fd7556c5245258b1753226a4b297d56c28a898be9d213e1aa67aea17d56ceb14939da30b11ce33e1fabaab62fa6351318105eb0aba9c231a7486b8bf22675af24796a0c539c192c297d2c474ab66b8ad8eb26c2fa2faba9ce35c7b9660e756ce302cce756ccdae61925cca3a269995d)
(br 126
(k 9 13 0x1330ed1769b95b39c13e3ac990993542ec1fceb18756c8b0a10871aa3ac8b3b4bf0bcab60768d6878b347c0be9d63948b5e405ca7a45b161d6b9aba0b962ced2fccf0930599167384599e3ac39d5b0eb2e656c24ce932419e5d8c59733ac26473ab65f9ae0759ce6b83acbf08717eac85f8eb2b635d210bf15e7499209d2fc48cbb354fb0459824dcb93ac2f55b35c5f8c739c6a4738e33b42b67687196a12e56cd738417ebd85fb162fa30e5e4be96aad82c4574e51da5f856d65185179585532d462ce722c3465a9c66788786b8bf18e7d8608639f65087da7630a43c9185aab64ecbb1231f61f65984cd8535c0cf17e91aea39d5b0e74dc8b08b27662cad8bb0b33ece33548f0b31632ea6b8ad91f33c0fa679c60b533ce11928f85657b2cc33c2e4e756c2e67595b15b38456ce71926b8ac867a1e39ce35e447c47c758cf5cc674d1a7aae871a660c939c4f85cc9f2b66b8ad8ad9ae578748e717a354c73ec7b)
(br 156
(k 8 15 0x759f62c62c6d18fb38c1c64ccb50e71d63a5791da3ed73071ada33c33d7962c5d448cbd9f60e72f635d330d53ec33d795cc266b99a31a32f67d9c61872d443467dcd2fabc87b99f3ed8b58438c998ac97e2ee5841f619e3a52166467cb55b42da7d8e719f3540873466aa1a5a8354b69f2698cf484d28e33b5756445b43b44fcbf1aecfb163320bf5d59d5ec6b4ce84846a95a7d8d71dad481da90b5267dcd3223964ccbdb3aba83b52119e39c6b85697e0ed33c6bb3eb686bacac38728e90eb0e32d47a8e533c26c31c8f0698c71a4bf0bf27c718cf3b41aecf8e93842c433e35cb53a4e75e55b17917b0639f2354fb2f21f2ae84f9da2ba5ecbc99eb983b5770ed17e67b161a619ebc8498b98cf17515acd8569265f9da2842da6a8569c213e2bc3ac498f91aa5f9da7d83b5752ca0af3a56d2f61c21c2c3af217e33ce5b1605fb364f8e599ec885ed8b0a1352c385d5a9644931791ecb556d1f)
(k 9 16 0x16d15b0c93ecad0c899276866d9f0bc8c9136639da1c65657b1734ccc12ba137056b52ad99239c31c6085cc7d2ec126628c11772da6495e2fced1732da56cbd04f9f239c76a7a9085f85f4bd48ce51230c717ea9864822cc927aad93e123384b10698c127c47cc70932fc91863aa638ced08711327c54d1f3e468c9b8cda26226ad9ce13e2bc738899663ec39c899c635c14731c5d9f28f8bc9910d31aea9a6e3225ccc28e3073b0a392c895a4345e847d455f55b0ad98e35c70a7a3d831c26c71aa67682b471aa615a4f93d38415b17e9197a5885984f57b3044f55b39c17930eb684f8873b4beab62b68f9f24796a0d096a51433d5344cd184d8bb10d4cc61427cf92467d9a32bab98a98ae97628e5cd7b17b09f5ccfb47c564485a91a957464468d852d458cfb0e35ed371ab05da26cd97313f0d0ae65d8d0b565a843c599ca27e30e918b9b0a5a9f63526847d8d09a92d4c2af69e8684745b11470e94f4734bd6a4b53226743e56d1873625ec908b6a8ad18ac96d2d490856850b22a29a619e5d8a29ce17610e4d8c931c1d2908b90d3332ac8509911d2a285aada5f8608b538ced0b9942698ad16639c27a4f9ae13d294bf2d439c5faf60ad13a5d8d30ccada5f85d89d32459a8a11e1eca298e7d8639851ce38d3356cd50459922da2f473b5227a6a4e115316239ce30ad3e42b6a3afa0c90c95d4ad0c92da5f49e96a39c324be84496a5ea4207caea5ab4a3944f461c35c5ccfb15361cd49d561c67d85242ad89eaf6ba8c2a662ea384d68d0a7ad885e90d694b50b696a6c45ccd7a66c08878c390f1a55ecfb18b30e2ead68ad9b13429e96a1ad3ed8119d4cce535439439cd88bd1925f4565a517d4857919d0ad17a1d686af2c082fac09a562c5f8e32b4868c5bba6945e9212fabc86155b2a62a62a6d595b5e4bdaea07195a2f5816c47444f5592dad196a0d7b5ac099d1815f42d4738c95d53330561))))
(br 71
(br 231
(br 156
(k 8 14 0x8f860d3f38c6a4568e33ed6d3160679da908748d767c748bf35a6a5991ad0ed484c8b0e336cf8cf9c6bc8322336cc97e38d6d62c5b5830bcb3e60c2fd875946740e961cb55b4224ed17a1f227432232261a421f2d285caf27687697a5f82f2639d21913b46a4c8b0e6a8cf1a9322728e12b41dabc9c6baab633e13f1d66b93b68c68c3558f30e1f2c19f63428f8d299f62c186b686b5a360cc58b699d34a3943f4e11f2c3868c7db060fb30d870bf5e59f56d61)
(br 136
(k 7 10 0xb0860c71a923064ed6168c2c41fa67cb5395492fc2d4e916138d8b05f4e50fd5d45f48ba8a5f8d88708709fa434beaea162a296aad82da608ae99ec585a871982515851761ae2fc609d617534c6c4d497d2d417e8ba8aada261824fc68d850bf56d37)
(k 9 15 0x879a916f30e5f456d593165f8c2856d372fd9f0c0ab2c882b670b0a1ca5f8d71ea17e71b061da39c70847d8517e5e4c33a418d62c63d5d5c468cad98b5bc5958330e9e82ec75a3e1763ad6d27a34627ecd8eb4dc5b447d8526e16d60c7085a8c748d3d3ec30c694c897d394638112644c32b4314ed14a2f5210619422467c87cb4a38cbe98227a27a434b111727c67c3859b2a65e8699533b4116c28b694215a17a76b5230e9e89eafa6187696d16d6145b5a91a95f4f92d55b09e9a31767186147c830cf94f59b44c187346c2b368f85d868d9b22c50a6e16a51416a48d6d4f42464fcb528ad191f26e246c889f8b1a7a47cc19371a323ea2b0a7d89e89eb621a56c45a921332e69cd31cd89a30c167c9982849f246908b89b91c68b871b46d09b11b96a43e471b3e5ab0a2663624f4b507c8699dad4a42c38cf8b68ed5141a6a293d4859156cd5070b0a3ac31c31c61b0a48c31c384d719e2466ab523221c2c28c2b5235cb508b0cf354644c30e9284d497d2fc71ab619b2fcc2866c6aab6d486bb469b8d18d18c32c60e16bc385a360cfb1831c67581c27db06cd85c8e11910d568c3a5876a445dd156d3d3f5750f918730c3466ac7c96a0be9a96c4b518e0c31f25ab3ead867c9984f4c368c6b47cb065a9f60b530ceb5d45b45b57d1f239c1a3322ba9865685a97a908d58b6b4608b61c719831b13e55b19130e63c6849eb067d80b561ccfaeaad98f0d8ab63e58316f30ec59ca3226748b98b30ec08738ad9853a46049e9f2909aa1835bc1d23ad2161c4dc394d199f16d3e45b4e356cd584e93d21a7597d5d430e90b161d6306d593b18762c8bb02608d1867ca9b0a0e168d911a363d751ab34663d6f07091f1c668c33e70ab65657560c27ed2b161f662cbc9176042463acfb1a53a260cbe9a956c2f49e8e962d873f561)))
(k 9 17 0xad1ea0f2ac830cbd9592de1aaa2ab61da9b93f2fc47c5e4beab61ce30cbf1c674856d6f0a157430c7d9872bab2862dcd0bf1d2c68c6b22b8a7a076a6e5f8709a918315a638d70c3b5267825ccf1ae1ae6197ead86386a450986708cf1ae322352c399b3321c230cccb06336e8ab69e89e9c61b944c61d5b16d1c6d78b6b46183147242c3ab615b44cf919b6bc186adb46d4860da930e68cb6a3e28a19b5156d15b54d910b335e19b32268cf944c1426a5231913e4fb0bd9836a431d6d059b526c490b0eada7a39a284d185ecd1a4660cd7b529b9aa1c602d4c8b367cada3ec75a261b95e45b5a30a1674d285a945145242b6b225f4569872d45e8bc9da5f4a285f9fa17a35a6aa42d4ab60d497931c186d49f63465fab63ad1f1cd0eb0d19daad93f6a4bea6e030cfb17ed1a46346758d1b5e0b52f660da933a242305a31a96641872d4beb52385b13a2ad82b690b526e56d4f4e95d43e456cbd986070b0ead9af0c33ac2f53f0ada2e7285696d27a7caea1872da5f4c31f218e568619232f5210694b6b0e68d5b0e148c61d3f16d3e418b6c46c46c57b6a45ecc5b4aad8bd9750e16c4f90e34fce51913166748b9330e561c3e49d6043e45ec56d8716a9ea426a8d698b13d694b697d0e71d638c16a75a26c08748e71c63464ddab0d71c639d5b19f19e30ceb5d41229e830da52e456d5919d604604c595b5f4e53041ce384eb19e17b33da318762c3ec3eda33169186199d32217a60cd183a4c1b52c8af65bc694bd9ab62c60c3ea5ab52352beb0ead8d198b4fcfd58416a2fda31611835245258b6bc35c1c6759821d667a263169f868d3f4dc4cc5d4bea8a3545c8cf1824dc2f45f4e519d2faa28569fa5f8735753521a95d4fd2fa514b556d11))
(br 156
(k 7 11 0x3063ec2d47db461ce66c1ce6b9d63ed7306b98368c5e4d185a875af26b85d966b99a5644c78bab4660431d9f0d760c5ccc1b5e7dac216a0e530cfb0fb34c2d4cf0c738c694d88619831215d5911732da306ba9f60e32d47d8a15e4d756c1b11f6b0b0666c346758fb0c71861d25a9f2b98638d50d29866443a470af2698322d1aea60cb556d1f)
(k 9 16 0x614ad847cfb5cc47c6b9730ad1595ccfb1c6c18ad85d8c347c684b315b30a6b8e33a435c678c30c318e7da7a17347c5cd371c626e5cc898614f947cbb09317630c4dc7198e27ceb08f986166738d318527a5789188f96a638c18c727cfb0be93d48435d9f26633e72818e5698609f2b4c951430a8f8569fd645a930a38d6d17a434be866cc19a36853d2d55b02d49eb368986bd9b3462ece31131a957427a5db46b98b998547c4f4604d4aba30a48c38d9b68d370698709ae5a8c7025d1768ce30e90749ae458709423941a6d89f26193356c2b4166738f718535c9e93a23e3222b55b26e4f4e50f7173173346599ce08756c9e8ad9832cc9f1852da56cd72d428e5a95b27a514c73ecd5035c75af24cc9eae60e50d7384b50e93255b13f2b62e66b8adb0a1c2354384d718e9e9f60b99d2384b50b533c5e4eb0c30eb31cfb47c1c2638639d62e67387399f35d3707d8d61aed19c67eaea0e90d719ed1847cb50e53a5b10d1985484c10c79cad2ade1732b660c6c5532d456d9f2661532d430cad1923152105a8e331c2d4d71ca758878c78e6b0645c755a30a99c24f5b12d430a5aa6611f2ecada426a85ccc1af245c5cd3316d0b5565a32fa60aea07590d5e4c122e16a7db020b9a7ec886ad791f6c78719a91ae3225d4bc9854fda31915bc5d45d4d71f61c271b062b63ec39d371c6cf85ccc19f62e6bc917604fd5845d45d8708e956cc18f70cfab616a1d2ad8ad96d66c75b0a16a1d6644c1af2b99ae1751ca3057911768c9995b2ba7186b8ad87296216a748f75e5370be9ca4cc5a839d3316a0d72d4eb5d4c685ccb55145b55d44d11))))))))))
(br 155
(br 174
(br 171
(br 186
(k 8 13 0x5ec618b99e62fa2cc38d7b1a72f62f6628c119d66c274628be8b52f42d4c162c43cc93ac6948f8d286eccbb7ab79ce32a698ca9920c593d1c6de8fa5a8d38d28b117acf8bd99f2d464b52ada1617318f2d46a58b3ac62daf54c66c66c1ae39cbb5fdbb15b0618d75fc4c46b97ecd97b6a45fc654ad9d36a5a30bb13167cb78d4afeb98d78d7b1e346bfac22fe5cc6255b0a318e3542b4729861aa5f82fcc10b528c304e535c79b363adcd05b982c795ad88adb5e69c7359b18f6ecc90c96a46a46ed9b17f735bf066c8b1763b4759925f8e597b19556c2fc6a4c966c6edbf1e42de56ce715b34c56cd71da384a167523)
(k 9 16 0x9d86297348c7c9ce32439cf31de3b42fcd08485813e4ad9aa2762ecbe95b3841e639cc51da3f417e39aac9d6648738649da3149d15a13a1927e8ad3843245e8c53a5990484c91c63b45645fd2131416ac082fd9b5fc3e58b2b66a9162fa1da34262cd50d5314bea4233a5fd590a116a3853d2741d616aad85ab16459d2de8b985bd3b3e432ab987cade5f58b18b4c427c5fa462165f45bd89074afac5ab669835c2b4e70c53a47693e192316739de1d63a4798c70f334c42cb710b324a9a3e0fa2e44f5a10ed1aa4d8e317b0b517a5ed6f11f5cc8317f09b0f935c778ed484719321da0fa3a49891f78c3b5a1091b1e5fcb997d15ae68821613425a85aafe5ecc08a12fa62bc22f62de5ecbea761da33e3b49f1d69186b837ade31c31637874a3e5b87493e85b8e16611f34c3149f3cc778908f35ccb52c22169e87797a162628bf35c2e6698c53b439a5f9210bf68416f22d212fec586b98139a6853d0beb3e629ce2b617e9d90b38c7506a86b9f29d8919da2dc3acbdaa61d65646985a8d317a314e942c37668c62c62d3b66d6f1d61bb5bc9eaf62c22c2cf97f15a4f50b062916cb8cf98b2faad9ce47832a90a76c4b5e67cd18beb2e19d32eb7b3632e1d267d5b5c4c084c8ca981685730e6ae6bf84faf6619822e619b5ccceade2e2c79812fe2e62de5fc2645cdcd6946c4d28ad62c4c4c52c418d734b118a5ab3e16e083695232b218b67cb52fc63cd0830d7b69431e5985b9d6304b54f416a5c42d45b86993eb998b2f65fd0b17b54c09f42ccdae631ab797b2fe619d204898a684c58618bd342d485a8bd6f50b27617342c9d85cceb10b3e4b1246cf8bf5f4e5))
(br 121
(k 9 16 0x1363562ece71c20bb5645198a35c354758564c91a63545698b2c21751c2d582ecd566cc582d4c6b16316ce85db46698ce98e9ea462f21a69e86a95a1c23624687926c509aa3141c230462848b9a9195a3762b4c9674625971af33a0608c563ccf96abc9a132e655614ed6f0684d51c2e686b8ed1c2d28b798f284584b509f1ded3835c708c93f4674d50eb2d435c61d9d684628d58c10ecb1e75862a620c95bc5bcb51aa91816a75adee5aeaac8314e71c235c988628d7262246e5981352ba8ac827d235d448cc53047cafe2ea2ea7599b0648e167cbb070b762eacd9461bb39666c6b8d35d4b51d29fae62f20bb6ed7f0c6862b32bfb5666cc38bfb7e1ab5fdaf13b1612fe625ab336b786082d57f3558b17f1ae3e4d086c5752fed7a422b28fac618b604284708cb9cd304628d39920f92b4cb96abc824267cc10e94c47593f674304b55cc63ccf86484858f2d579312242c387bb02b08b0863cab0b509b3250b3369f98b0bc8d5ac260b5e18a2d4eb5d553)
(br 126
(k 9 19 0x5645ec2bdaf0b95dc6755917717b6bc7d39c5cc4c4bf0af56456cbc9774fd0b0e7216bf85b85c97e33e0b748c608a354c1d2578b796626daf0bf15ead8748bf1720fa16628595172baa7e7382e61f66ed7f48c1f65c8ce9362cd7739c3a4bf56407b1f4af11656c5d81ed773a4ef0caa423a4ac85c9592fced04d97528c4fcb30bb3bc4b8918558599ce5197e0329165f85888717e5d8738918e74fca30bf25da70fb03ea7e4d8e918f2de5981d4990ca214bf0d4aea2fd8b2dceb324674918304e342c5bc1e4579755ec63cb7841867d235d46096e2bc1ec55b9e17651ae607b3045bd5958c32a1f4b51722855b39c39c39c38d751d25083ad751d25a85b8eb0ba8f62dce93255310b17739d7f31c2b63acb716f2c29d87597e27c16f2346497f30416e64ab61d2324a1062d532dc2fa5bae61752dc9eab65fcb51752f50b07511a20460422c75254468af2dc498a30b52e64f9820bcb4e584ba86091e5a88d2f4be890860a7a5d4a10c11d65c89f8a32b66497f39cd70136648a115e9182fe9e857ac291b5e24215ed7aeec086c4c497e33a2fd610b56043025a8a14f49107d33aba89d854d2167427e5fb1216133aa9aea2ea67490b42153674675771af5858113b08d1af17e5a873873b42604a148d3d2e43361ca7857b0579cebf93b48c48457aee1752d45dd3b56da90ce8c0ae60fb39d7f48c15e2459d074491675cd2ea5fc3eda9032b9a5eaee05ab4eb9890879675a1564d505cd595dc5cc71aa62b205ab1e6398119d2853d0790793544f44a96a2b4be8c08c72842d4bd5d4146568ceab264a4605da46ac93d5fce1)
(br 116
(k 8 16 0x6342d5732eccdafe4fd770d48674d5244a118273456cbd830da917ebc96a2b6352618e317e3855b2d43165aa7e2b2654c11772b6648eb5d431e3acc4b9a17268434c684c31a12ea6a82247d2f5a90bb6547096a1c605ca42bb9761a94855b1d6304c95855313f2a60bb54cbdb121774841ec66c8b17660aea1f2564bb93f5fcad9ce0cbb7a6b405199257b2ed4837a6ab2ed2aee32ebc8609975f43042d4f963c3047c8c565430c5dc09156cb530c5e4f934c2d4c11a92f40b55dda9355894ec5f4bd851b2a2f413d654d0aea2ea98827e648d71aaba8fa2ea1955d5735645d49e8c1392c496a0fa1752e63e860ab25a98a34a234be85e8d32fa17a46b5213f6a4b50b55fcca846ab27285fcd717d34c284be8c32b417e07c8b32fc449a6268ad27ac496a0ad2d4b097f3542d4c52450b)
(k 9 15 0x33a16365cd4aee142734d4a461af09f17e5ab52625cd62c35264850b02ce87185f9a91c6649cd1b11af6a58b5dc2b2ce981342172d78d0ae6608242e68908897f4568bf2d58b6a46a59d3426255b54c62460456d710bd28d9d0ad18231665cb56c53f0d89821893026a4d09ce242784c0a46508624e70d7b429189195b6a435e63db11cd6a47d123604336336d8a460f2d09c25aa7a05798b31e60b5e30263c2859b0e899d37a508d796ac48cd835c5bb5e2bc5996a1662f58b39ad4a461f6704785b533a15e16a6356373460467ce731a1ca2459d0bb3846acf71a91367da4636a6a424291b3acd8ba8da8c35dcc156417e31ac086ac5db12cf89e8ba8c4a7a5b8c097ed88ce8e6b1a31a50ab21f21823825a9427ba460a1316244629ce85a7ebf85bca989088d2fa738489a65e82ed211213acc915315a7185f49d3840fa274c92fa3e41924e85da42738e13141535d4c918632a64a463ac9f848c91314ad9ce3e42247c8c938c54c9e89e9ae246628b12267096a18a0eb17e9d95b0bf54d9f15b27eba885a7a7282de468c93ac698be9de2760b1324eb2d41f46042349135c1af4f4b31af1665c84ed6f35cb539c0d71af1f4b539c859c61860c095e6550b38c31c5d45786497a5189117b2765d4b539cad05f4eb3e4734be8b539cc5048b4a33e46846af65f430cb5394c110b16f1731d35bd8f48c48d771892eeb18c4891b1ebd885885ae25dd5b0b789099f6945a89099f56c6bd7b6242cc38d7b63c0c539c30cd39de908a30c51665faee9d834e35e5dd8f674c4b9a0b91ee6a59d11f1aec09923521a92fd776846bc6b97507d6042ea8f95a5a8648e13155335561)))))
(br 171
(br 118
(k 8 14 0xad1312dc2e4c12fc38c27648db70b70c948dcd0bd685a90e33040fae6874a46264305a10c3315950d33d52105faa639c3ac3ac73b161d662cd499154daf05ece9304508c18a10a15ec75b3a6a4c8b4205f8b92fcd50d567d8332a11f60d892dc2e454b361a91a90b7734508e69820b9734b547c304649dec1986ad8698ad09b30c34c8f06a85d9d2618e715b3526993e32e2b46743a9361ce32ab784d93ead84dae6152136dfb2215a26da931c31c30ce11a63aca70569861824d8868c898a352508d20c3354304e91425c97e91aea0c19cac685fcb99761bf30cbf0cfb365fc9b2f61cd654384b51927587386fd7f48daf5d549030d6f17619766d710664d2b4264d9b5cc34ace864d9d5bd3b3047598d05cc3059b675a15d559)
(br 97
(k 9 16 0xa9314528c10c514a2c27096a1820674c15f57539458c584c131a2c2728b18beb3660c5f57b17d3ac5bd5b5d4b51f42c25a8bd9713222c2be8629621d214a2f65b95b1d2ce97e7286059d484059b065f9ca3a58d234322728e9091b5eba8918b33846bc8fab60988a51a6ba8e73043063c8295713a448d751750bf595910e92ea3857d394605216741a65a86ecc19d2644246d497d5d4e5634ad0b51aa11a1e47483c8e91ae5285296a9087788d15a13e3a4738eb2d4c11811911a16058315b5d4182ba95b66c58c2ccc89f23ac35e5aaf613eadaca27642c748ad19d304adafa72a7a1e62460c912334d7506f11e73982634ad0f92ea3a521050982242748918e9192749d62cd750d74857d0e91d635c2b66ba7a608fa18a3ac6093d17d3a48d0950ca5843049b1812fc3053d0d71ce9093a17539c7484c575384ad0988919d2ba8eb1a6c696a12316a2a44c90e11e2d45cc973a45846345c5b11cd2facc8beb7a7485287496ece823c58afa564c12341622fc888ca2226298d05390e2fd9d2745d4246bab226041d252842db12eaad8749823e40b75d4e915b2fc2fd8148d7d0665bb5ccb899f3062462d575634ad395950624e91830e9306384b51cd39d751752c2c097a3363acc18ad04e9ce3a4604645713545e8c095a1aabda423063421d2ada4230666c3bcd530575674302306ba9aa2d53d0cd9920e935c246749aa39c759631a65ab1a02b583734c8ae2584ac865cdea461cd2b65a8ad60d7512319b2e24ece90ba99b2e29193b2fc604b0856aeac18b78b7ae6acb3a0ad5c45882b5231a160d7506457566c60d713a45d5596344ed3d395a3)
(k 9 15 0x6b8f31c61d61d67084e8919d634c4f4869d238cc15d40d72dc8d1a63044e8ad17e72864a421612fa608e117e1ae648758859c60d742ce51e638448cc95d4fd1731761ae758c4b162de0e12c4c482fc2b51f56cd52dc7cb062622eac5b1e1310e556c7cb064f8394acb1a1d6394c6ae237ab08728588e91e66b8e116f3ac16e6a97ebaa46242604c68bfab234a3f4c08c0971306deac29d8262de93d604c48deae21712924e8b895927a729631a6c68df835d9b4c419737eb7b36ad8ad98217e2fe5bc5f976312ad97b48c2b25f88f3ac262c58c59d6c7aea7382b4b89596341f460b4a173306a487397e1d6b09912b20e31e6608e74f58118317e304c08132c09ae3853d2fa37a39448d630718e71f460495305593f42c22c2be98b3cc7185857d18a738684b09829ea421ae38448c38c70962624b703a52332475aa603d89f35d9b11f3acf31cb3461fa43456b3611e518c71aecd8bf56c31ec5872ab6598b997b2b6d084595b15a6083242756f26c1aebf84d99b27c68d6f17e5d8b78de27c9b1ae35e4787e83ea1acf8bf56cbda4617e434336b795b23ceb39c30412a6b83e8ad2cc1663e8d732426c5698a738478304b99621fa4c9ae09d43cc93ac3ac0fa9e88935c2e66b94a2fa629d20b71f4569ca31648cad9a62b6304e342d75654b5)))
(br 169
(br 118
(k 8 16 0x1a68f8c993e2fc608bd81f4c94845ec909420e30e35e4b93522b627c6a51f17e618d697939a27ed49c25a86183e99231417230d5b2d59105f8c716e6f46905bb52394242d497639a608fa12128456cc910d2d4305855642b25a84e9921a925c728b51e42745a94213630a5098261850824c4597e38c23cc30f65a838cb51864b85a97616a644e52e4d55d43a49096a70b62284384bc992ba8bab4218e1c264b321790c9675753325f83a4c90bc8e696a3257531c5fb2a19217231d7963413a6387488788f1c62ee6fd9309515b3a4b731c12e5c9aaba85d4b92625fb221d25e4718c89aac4838c2d4c89aa385756142fc70a921761cd5d48f17704bb06ba8ceb3e33eb986ab0e5b8bb8608c90e92d5756ec38c5f89b13e11e5db4e33a644cb843cb53227198564d593f44845cd590778c998527cc10d316e9f8eb5d4f3)
(br 188
(k 8 15 0x2425a8ba97a3945d43023bcc9674c10c1032a649a738c2d4e730470aea0f22d4e5242568ce98d18d10d47c9fae62f4b08e310d2fcb50c689f9923843c89fb625a95a17a1f4434ad05295a21a6186497ace982ba82fcc30e30ca5e8c50bd2d5213a41c639d750bd098b02304e71d21a72ead69b1384b5098b026446446758113137217b56d916c4ad1811812b4b517a728394b532232430a5aaeac6a220ba982484ad31a30a1751a656a7e09f992bab1a5a9e605b97e0a32fc2fc7596e2e65d9d26483cc5bb222f426cc90eb2fcd71ca3223045e860942718878bf1af1c2173142708c2b26ba8f3087b26718eb0792c6304e931c69c30e9896e27c2b65b9c217563ce71851d64fcf335c2b4738eb0638c12b4b99d20ad39c9b0b0ae66b9925a848c1d25ca7e1d2ad97e136798324e91892e625c5cca1192798325a72fcd7091993324d793f13f2fce70e70bf2dce5051a1e31e28cd70bd2fce322cfd)
(k 9 14 0x3063047995b111604bb8c490f17eb183acc52f633a1ca305812b5610e10d521a376608635af2b631ac896a3e86a8e90b5352ad9850e51d2385230e50e53a4a50e93026095aba818d2b5753942b44849d06186195a5b9cab086041d2648508c930d7567486982161604c6856aea798fd0e91735646bc86886989734246304e6a9256886b2215b0a5625cd04a9ae3a47087498e2fd913f41c243447c7d3a5a95d42c67e8628fd6041d27eaea3023f46bc9f874a463f46088fab6ba95ab096aca87e97e3f4ab3bc304f7354314609e63ac748628ba8569d26981a6d491e5d823c20cad34cb7394284564509fa182ba8469e65841ca1722fcc09faba87e8e52eab2846ac2c89ae0d727c3a4bf1751e6548798bd21a60810e7597e17e3d4d71e617e778ca85f973564a49d27e9922421d6ba82ecc9a22162444444bf2dce50608bf5d45d56131a192909d20c127cf329c2b6305110908ad10f394b75841d23947596e1d6878ef5d42dc3ac7497e15b1cd5d4e523c56cef73c3bc5850f2b6c98909e661834ec684c58d595110c297335c35cbf0d7624fd3261fa484c087eb7ab083847b8eb64c27cd70e115b35c35cf70d73aca30d49d235c35c3f45e9d2d397e0f761435ec29c21ee34c3f4d70bb3a4758c58fd17a70b9a0f735430ce113f3a46acad9ae3ada923c17a29c5f9d634c17e759ae0fa13eb996115a2fce91731fa584c28ad1d67096e13e6142b53f3cd752d587)))
(br 172
(br 126
(k 9 17 0x17609f384f31733ac718b10c93a47283250b30447cb18c089fb26bb96f0a4b7a7041aec0b0a0f358d8d5fc3a46bac20649667382e6739666a87397e1ce2fce30b713e336798724c097f5ccc1a166baea0b7816ee5aeab9a166b8204489ae1ae749ce1ae3a47998e16f3ac48d5b13d2ea614bb38439ab781f474b9aba961075923734c9ae62e616626ce7434c9654b50bf1762dc27d772e615e4d8b32b6778bf17613e5a9aa2e63bc5f85e8e916a5b9d61562fce5064a7627612e6085a93b354649e619211a3245f96f2b62d4b70b53ccb0868573262bfa166b8354f30b535ce161c056cb55d4c72c627e16a63afe738c19633841de2bd773020ef5dd750ef276c38598e932635c77b061235d45d5832eead8748e758cc91771852fe65d7530216ec393b1772ea4fc5dd8764c31a21e19f735e15d5770ef61c19d3957730e5d59360c19f2dc65ce75d43bd77326ad963354fb0c9848d9b29c0e148c858f32d4b90b93042e6739d26387097a2fc2e6738306609732dcc982b631eb9aea6096a0c164d7f42ce30f30e758cad85b99b60c0c716a798b75ccbf8ba85a96eada166b82ee91bc258c274528c98cda4656c58848ce92641ce9193a3ac52bc21f613a5cce71d63c8738919de35c194eb3057505bc5fa46b98738eb5dd8132579073aea2b63ac26ce73242e62ad7713e7081f65baee2c67398e2ee2c65ccb78f61e617e2ea7d96e2ee2de5ccb7674bf89f95b03c96eba91e0c71721de38c87136558af0fb2dd9360c0c1674ab16e2ec91354ed)
(k 9 15 0x61c8d30c35cb50e70d2972314e517918635c0e7484c31c26293a0c3234629821ae03c9d6628e109e9c23ec62b02d68e52d4b707096a1212d4e71bd16ac08e504ecd70eb61cc31921ca38c68cd72d4302648b55e4c12f468c30c858c19633ed8119d19f0c9b3a879ca37a5ab0e0634910d09f65e9c52d42d5876041a327e489ae16a6342f4e2b0ec08ed1b518d604fb181674e55fc6f4615ad0ef30c3bd9d31a182768246559773bcad97f1dac3a420225cd2f47258d0e70b99cee4a1a5a85a982038de52d4bd0f767448d8d48417ac2830c559821924e9de2467b8e561c2e6c7873b3656c2b6ed9a30797346a42dcc3ab664cd35dc37a69c67c18a4f986ada4239a336c2b262dc7d142618c70558fa64b3a14262982186136c290d2d5833b46340bfac6c68918892f46353f2b6e682dc7692e306cf8284ed30d8513f0e7186bb95b434b53ed753544f4cc81d6c3b322f48d07d9aa177234b187dafe61861a16c6830d8d17f17f2453d2d408532435ab983bb526550d0e327e25ced2d43425a97a1793521232b60ee859957850d0e715b30ced2d40c32d5132c25e8c217accaea33e31c5a8eb16130c31ced08d16a2f4e50eb2eacc982748b083a49e96a12327e5a992c682e6b08c39aa1812f2629855d49093d0d5634b5274354508c293f2d4ed0c905d49f17513616f2859d355213b46553d304f3))
(br 164
(k 9 16 0x30d3d6c4c68bd97d31a0c35dd87444e51e6182384628d50619aa7286347d0d4b1a6a8d4a7a5a8c59733cd750bb9f62eac38352baaee5e43058760c1d6bd86ab0e5f9fa1922b439cc51da23e1ee3557f0bb876a46384d55dc5797f0b33542746a91e166568d796e7384c4e705b95a2fd7717f0bf6c5233a435a69ccaafe30a8f9e6ba96a0324e91aabaa1a3021ce294e91e69e83a471b365dcc4864b2a2d4ed30430c3b43a58d3542eeba8c1977061b06302bb89e9226ab1abf82ee39cd31aa0ad2c47b8bb9d261b1a889ca1aa10e0a13b4324fb5dc2d4f317eba83ecd506a9e61da38c3ecd52dc951921da5fb061ce9e85b9d27eac61aa29c2b4c31af1953157d05fd230c16cc305a73063553d06b9af62435435e4eb46bb856b62070aee58cb996e2b5956b4346bd860aeebe96a1923140e31d24b96e0b33845dce930c2dceb0b31d6738f30384b76bc4f4bdafe9196a073afa5a85dd7d60442c2b4beaeeca982ba8c38fb05496e1b3306684793045ec8d1875dcc319d34a4e8bb86a5b1302619952b42dc5696a2ee1825ccc1b020b71bd3a4c317e35e60af61775ed875f4e50bab062ee192c1b0e05b9aa38474aee324fb3f561)
(k 9 21 0x4f432ad68d6b5632a9e96a2467590b1233ec2c65a973091848d632e65dcb56540e12d4d8a46c3b76064cd51ae9196a7d8c98cab3e8582d49d091ae65e9d6ba85b8e70e314e859ca02ea64a46759932c615ed596a1d6538c9a162c619258cc9aee7d9fa192444708748e70639d235c6a8284ad39cc319f38c7598209198e30c648eb304ed0c32e233a4f44f4c32fa13230da55842f63050b0d897b48c30cb703c98634d0b3a419b30c7f2f66aaea33e2f22fa588bf6c4baa227284f4bc9d235a1aa5e90d1da6c40d714635474b362dd0d39c34c146648b718a2b45e8c139c6a8e51d62f2654e342c2e439d9509f0cd99f23cca89f1ec5fa460f62bc1325c9a616e2fc529c6858738b90e11652dcc48c4847b06595a906195ed0a461ce35274845972362528e342cd54f5750748919ce5dcc1aeab096a3223b42bca116a1b9142768b560c71806ab12664a103db3614ac496a0624610eab0e57b5e5b8619de33e4fb06baa7a17a13d64c60d7530d7d1a95e4e906b98634c30c5a9aa0fb67c16a5b874b3e61867cc33bd830bf2de9dac29083bcd50b72fc5d4c90e1191352518d739c718bf0d717ec18738d7306d097705b9ae2fd875d41ae216718d55d5892fa246b0816e6b811e749ce63aea16e31ce10569ce5846b8e9324c297d654b50ba9aa16627e518af39c5d823c6bb3e2bcb70d52f432a66cc298939cc70a313f58465575324fb16519532467c738146ca9ce32a5f992d38326172518bf324e71aecd8708e360d790355830172d491e638af17e08f2bc5f9aa919775d4ed3f55b))))))
(br 125
(br 106
(br 162
(k 8 14 0x7c8ce86184f9ae31c356ae96e7c8bf5acc28a3a3eb9839ab59f25dc9f9655b4a48b58b5b0a6659f28e6e5752b25942eac28bfad62d65fc5ad7527da71a739c192a38ba99930c6e4735991b9674b71991a75d5a960c0b75657f5dc6146b46c4d5acabf8a3af60bf8bfb0a2fd1f665770d39834e4ceada18530c33a3b5a751c7382fd7745c0f2b6b4236222e7eacabab222ca5d45a95d1995b42fc28cc18b6a26508b684f8a30c32fd756e49d060d395b4b997709d1721861864e9421da614b51a934213a285995b46c4274a116a3a2dc95aba850ad6438bb84eada1da1422e56d16d2b42b4ce8e73464eaea33abfb222ca5d415aba93a47c326ccada64b362f62f66745cccc9fa575830acb3abb8674fd59460c66cd09831995dd850cc92a04eb32c1b3aaeafe17e17f60d852ca5656b6955b)
(br 174
(k 9 18 0x4e4489420cdb1e5fcd7aea5a9f221ebba8e1830b361c60c146d29f2bfa8e2ee34a3e56b0b597eb6a7e8f82dc30ece88d1920b16bcb543d7710f10f4cc7187bad62ea59b4a09d1813425ab0e172d29f20f763cc58c5afe17563c3e57748c28d872d69f86945faee1832fc2da624c096a7ba469dac21611961c651862afe23ebaa7e05f8bb3e53f5ad7300b762d9f2fed28cfb0eb58638e709d5fd9b17b1a71af6257530e1991225fafe0bf16b39abab4a2da4eb3e9185a9a50b55b58319f0d493abf8684b50439462d4b18b3735871611c60fa255a90d4a3e44c2d4a316a2dc63a262543125cb5abf8bf85aaeacf8de8e360dcd0b0a26ceb4aa382d4bf0b56b42d6274bf67c67c2d4bf2c42fca34ec2745fd9b1a961c9d99234a2d42e445dd51a56c5750c3973316362bf8d2b1238d17276d699f4fd5b0fd0b99221f23956b0d08f22b6489fae689faea13f1871a6c5ad61a1312604f087c98e5ec87aea4e8d08c78bf48c3853f3f4a11a72462b62b80f2598c198f48da11234fd6113f5ac312ad96b05b83ddcd63c8f0d716b63c9f0b59225fa462466246356b4fd8b0cf858c8f63d230c5ac61c6b998918b6c4b5a7e312684e49b156d752d53d)
(br 156
(k 9 17 0xe696d1235ccbd845c64c6c47e9730b55b58f48c564cfa76b0a7e193644cf8f91231914fc48d7f1235cc2462cdcd0deada6285a90d5d5855656b16d0b087b8c9ab2b69a55fcb9a7eb2821ac7856a4661d610739235657318f5b56313f02dcf95b51f0b6a3ec28b197f0b560c3e4d0ae62e61f2c1b2212230a868c2ac65cc7eb4ab083e5611614fd6b51c1a92b5ad02e50d15a2759b1cd05ab5ad48568cd986c8a8e39a35276a4605aba22b44e99921acfad6ba816ad4aea0d6aead490d6e4595a5322c1816a868c895aba8569ad6a5890b50b91632b5751fa19f3849d61460c60d91183322d6865cc1aea56818ebaa8e5ac644d096b244c1a1ab0858dcd1da64460c61c735853f5bd0cca4666cc28c299161cbab5a1ad61cba8b097b306c88e6ae61663bcb1b0a86869d850c31662dc8f8bf61cbd830d873b43b583695591851c65cc2b44e9876a4185c109d62419330a8f99f66c16e5fb5e32660c64cc1aea382c289fb12b98b2b0e5a836885187056b0e43862cb558c18a428bf664910b5274c530a62c4e8b51a731cc18cda66306bd899aea18327417e3bc9d5ac5b8e367c7918922613a38d830b35642ccb18e35d4a16e42d45f84cd8756439d1333ee6823c30ccb1422b4a30ef2c43b4bf1835ec6f4cc83b4a327464dd509d31cba97b74418951cc196b16cb50dbb3264ccf8c399f0dae6851d9f5d48718b13f64cd78a3aea1dec397b2cd915b55b)
(br 126
(k 8 16 0x2e2322c3ab60c356d6304e8348a51225f8ba9dead817e4cb0e1873bd5b5ac2fc61ac69e84f56b16319745c64c5fcef07f32c65cbf48c16232c43b2628c5faee1deb585995914635d3b05a9622f4e358409721d7516235c35c719462cc0a12d4a31622e434e5fc5192e5ccc49667384897e5ad5b4fc2dcb9867cb10b919645b9a34a2d461c8b614664684c38ccb4ac29420a5665730d29835fc2551f11f5ccb70b538c2841628f92e0892e661d1f28c66432c7917a4e8b56a42e4c95d55b0508362baa7e5a98756cb5a7a09761c30ac38bb983604b113f4f460c2d425d332c6d785cab627eb98b189727e172b985e8b913a2c55b694604c95d56151c0b75dd870bf11f2946bcc39663062fd7f58c5dcb1ae605297eb1aca0bbafe47d635643bcbf87784e8b99832dd7f30eba8c1831ca11662d5751832dd1f0488a545cbf56d49)
(k 9 16 0x9e8c297f2e6ac8de8c88c496b62c35c1ae719622fc6d1329f85ad3f0e32653d0b99af6b4b68f9133322c293d51d610bb8bfa762daa393d5845b4d786256d5fd635242c2246b68c184e861ada21aac89e89d294bf0769868fac6a486a42469e8c18e7246478f20a523db167c4357f0438d714a9e8b92b25f91f56c2c62ee15ad8a4616d48cd08e7302b9ac25ac3367387096d45d5b4fc5cc2b4b69f260423c4f90f4cc5cc5b432d8534a39ab9a3e30a4785e96d27a342b9a1e13d6c4b6a7eb18b6ad623e7446a5a516e2dad08d2af613acd864b0ed49a52e239ac486bd6d685f916d19f30d910eaa3e5edc91613524f47189e8b315a708a56c55b51d7508fa7e4f4a4816d2fcf09b15d54927eb1b1a16b5641475cd752feb18d88ba9bd1636b436ed697509d69581089a1eceaee0ad30c2b4b51722ea4f4b73e41816b49e89eb625d4b50b93024ecb5b3e19627a2f93b2453f2b2b089e859b225c4c482cd91664794664585cd2f47684691313f2fd9d6943625fcb533a6942d591071b4acf97b016a5297ed897b1de13a1c25a8b767d3d19f16a9faea07097a27eceb62372644294b54f4ccaca34aacab60c397b694c0ac22c22f61c258ca396a9eaea16a7680a55d4bf58d8d0634baac6e68ad9596757f524e5)))))
(br 156
(br 173
(br 115
(k 8 14 0x7e8ad1cacf8af23c2ba5085795a2264e82b5133957f0d7b22568cdb5e3c972284af1930ed14264c872b458aea7782cc3d95e5a80ad66ce90ad1527683d93aba85d4ad6659f16321a2745e4ac9da15e58cb55fcc70c70518e930d7f2ec3947e8898b12d43948996e15d2d45c8fd28cd70e91fa1727685c93a2d434e478ad0bf9865b9ca5f85fcc702bc7b166ca96507b66c69c9f44c6bccf8868ca9652b215ac896209d5cc56a26bf96e15e5fc4883296d09d244b72fc17f2ec574af1e45748d0af1a75b4b53a4c5)
(k 9 18 0x9d86b85686595ecda4615a5b82764eb5a16a14262aba2b4b10b596eb285a8ad1a53365fd5d27c1945fc684b19fa2bc2da3a9915d4ad1623224a83a87d0fd1b4578952842245796a639d213a13a3a4bf99662832c792ea7584f8af35a0b1172195a516a33e60ca13f42bc37228575274c509d0ba96e27ca10b72d460caf2b4e101ecad0ba95ac39d212e629a616228a4e8ad0751752ba1964e93e0b127466cca95a7784ec9d2fc274528710ee23c628b08fa2b4b71e42c25e5ad09d3f46e4ad1945644e8890da3143e8ad1652feae96a15a15a585ad0b99a560d9d3122762465ada90c52dd5d19d64418aceab2469ca618395611750b0b2a294e51c6384ad1610e55d46982b5753849d0caaea38c698d713a0ad274e11650c35d4514b093a72b5a16217e5b8b5058c6986195e6396a0c72d4b10b5234529d238c04f8b53a5750b758c2d67495e274c72b56d035ca37342da2d6d49d22c2708e32d42d49d16b09f66c7182d4c3384ad02dcc5234d28619a92d4e5574f90b9b5e47c6288f88f05b93e6a59f2fe65cc31910b69f2b98568b517f2bcc30af23e4383c8d327cc7056ada6241c65cd835e4c88871c634cad17215a23cc31966941863c96e0872e44f86995230c31cad6440cd8f6658d321c10e8f8952fe6183b86995a4f96aba8638e306189f5d4cb28d470c50618c196d2bcad16e69a76196196448172619de1a631c658f927c2e45d463a3e23e6296e2fe30c34c638cb27caf5cc2bc65857986cb8a286a45bb721a61a65ab9aba8d4aba19666c28ada2ea2bc4f84496ec885d4c72da7c95ab5832c3149f5ac5b4bca7616e18a15e4486d2eab58b5b362d69d9865f83c9631722d412a3945aaea618c50af3843166256d0af5e4c885a851b2e2fd7517517ebf8bf8ad27ccb48ced))
(k 8 13 0x19b0c72b4f90b35e40bc9ca34d8351d1f1335cd5d0be9ae34c729f261475a8a1969f8618cdadaa3ad60728cb17530a30a7498634c16d2fa7c9d263a3ea382eaa3a3e5b53f58c16ab593f0b19ce48c48cc9ad6b989f8c29c22dc3ac7096330d1f5640c33229d8c397b315591830588c330a434b30b92fe2d5235647cac62460e10b915e619fa43472886923315591a53e56b0758b13847385ccd097f3945683e96a6185885a8c39d2618bf9cec281ca5685695215a4e82b4e12da5a9861835d431e5aac663827cb534cf90759620e96145d4eb30c7385cce90e11ae518728d30c73a451afa1d2c89f262a8e0e9314314bf05acfd32c718e707496a698574e91ce629622ba16a628ac8d71627e8d695a70828c63ce9314f94fd61))
(br 126
(br 100
(k 8 15 0x60d472d616b575732c605f9774fd1f56451c13aa39c22cc918bf981564186c395d2ea564eb0a70b314e2bce90ba96b2bce932c27ceb09339c8707395e5ac6549d2fc3a4b101849f3a4708e71ae518518519c214e13e5183e95e748bf0eb1d258b6217514e518b117e54a7eb08738e91ae35e22456a8a1c22765182c55939c74afe05b9ce3f8c71aecf82feb99861732dd7747c0d39d2ae95e15e4589d0af51427657ab22c4ef17505196e2fe639d22fe588ba9dea3810e8b95e2cc51864c831261ec5846543859b195644ad172518bf9935cc5645896673818ccd9ce6ba7e08d052959234e90b919b28ce745c918b709d30cbf56c39c528e905f97539c2c6ba858c87564e105f94a5cce95dc758bd8bfaea67c5656116160c6c4e904e97f30cbf0bf1463a57356d49)
(br 107
(k 7 10 0x51c17ead9ca61830d5928e5e80f69e96a26217e122ac97556c56d612e40b951d752b2484bd39c27eb195d17a2bc5aaea30c5bab616a4c45853f19116aadab22bc50ab615e4e8ad94a2b69893f15b2d4a30b2b0a2d63165a8b0ae69f861c9d0c196b27657b4aad9634f4e1)
(br 101
(k 9 14 0x1752b2524a39862d60b565cc9ab634a51cb196b2dd3d394588a494703a9472d4b185d4b188d51cb908bab62c6bb96b1632b6a394a618a382fd5b1730a70a72d5610b507117121cb59792bd5b4fc5cd4745cb13a43942f2ad95d2c67485e43a57556c2e4748915853f15b0eb48d592f4574b996b28a52416e2ee43ac6162b0a8e27e11f28e8fb364b90e16b21cb705690e1af21c619421863c95ead821c488b91945fce685293129585694488579625cc7956416151c18657ab65ac2944e9a51429faea518b18b984bb4aad94909fb4ab08ad8a52bc2c29f94727c52458d475f4e90bb84f8baa2eb98c9ad69f8b5ab213f45c4fc7b057a2e438c316eadb222d634a48c6197b12358cb595e51c64cb18b08cdac63423364e94756d7509d07b29c644b15ac5cd654fc5acc78b5a8e4fa7a7080ab2d5591632d6ae9734fc1d2b1a8e066d755cd3f28e2ba1315742353f2d4262ae942b59594f458d491910614870b52b45baeaa38bd83db5e2342d6438bd1712b45aaea27ab98f61595c4b991a9f85e88d16e3364bafe1422f421cb92fc5dc3d88d645171910a351c2756b30c5d52356ced)
(k 9 16 0xcb865d0f58d3d0b31520f252a920b54f460d6113d5ac5257f4ec58434a65d31292306b09735d42eeb096b0a558ce90cba629ea8e2c22b45cc52b223f96e23cad0a491e5a82e56125c2b4af3a41dc5696211eac85a8c895a9e85893d2cc0c3b5e47bc60a56942dcb50b7645751450b7322bab9e16e5257d1455fc2ea9ead65fab6065c7b69d3d28e0b76443bc578bf2e42bcb50b95fd5b19f2c6584bd05f8791752d41a45a8b12bd5b28a186a482c4e72922f45b850986b18336adaea15b2b4790baab60c2a3e5fd755ccb5131086bea8e7498e28e39ce30bb983524ac8bf96633618564d1f11f0bba3eba96e1732c24b82dcb30b72746f0e716e3f8c98328ad2845257d16e47afe13a2842cc3b5931771ac7b05325464c9e95a0863260eeba93d2845696e15a5182d5af2fa3065091e1912844a8ad166bf95ead82bd3d5ac302bf859461cc1b5e578245592c2bfab62b6585494ec2dc43d6b03065f48f5fc6d56c47ceb17530e16e1990b76157547c584c297318567c6944eb06bfab65749751ce1))))
(br 116
(br 162
(k 8 13 0x1da0c55cc718c71922fc6c4c50c5294af06496a3e42d65a986698da03eae6619ca1753265a8b98bf30c7381911b49f314718bf32413e30c5bae62fc7194ab682d46447d18317e644c55d42fc5d4c1ae6b68645830a13223725a88f9790b54859b5d460da56145d45ccc52f22ee0b52dd216157f1a9175050b526656d5cc5cd8509f2e65f8418b73322e6bcb4ab59daad826256d9f15e4fcb51920b88f25c8429922620af6a55b27e2e6b696abf8619ca15b09b17e4fd9b5fc30c10a7cad639d733155d0638bf9921a69d818e648d327d6b1753223325d4bc8d88b55f4c8992bb8be8bfb221925fc9f0c95ac13e644c95dcb70bb96e70ab60639663363364f97d2fe64ab67381de2fd6b05fad62bd9b077b06c882bd6b5f42cc649795fc27c225210892da5a8d49b917f66c6e5472d6b9851d6d6441b45aafa0875f4e55d55b30cad)
(k 9 19 0xa109d8b72d66982854731cad1cd27639a9f98a27ad28314b08d351d7d0624af6bcc387b88f9a666c1f230c34da109f32462ac2c38c786993e5fcc3b12a38b193d30e34c7b8c795eb593b0d08bf8b0aeed29873368b93b048ab6c48d297733617ac48f95ad3f2d45b42e63842fe918d79311867859b5b42e6c68fa4f5490ed565632d60b113e9e8cb832d9730c5f80b10f6638c496e9e8c91968bb5e57832a4c4c74f59f2fe2fa8fab60b0ac65ccb5959052b62162658bf56d170648bd5845b4c513d32d234fc18a5b8cb0c730c5b4bf9610cdb3ead96b27c13e6998f2fe19f30c56c9f31c5e8cb23c23c23cb10b15fc2b63f9862b62cc9f15b2e69fa2e2d617227c5b4768992fa618768c31e450ada19b1ecad13227cf916d2c4c706185531c4f97a13e6282e63c8768aa1f4c70793145e96e0ad91e618b11632dc1b4e134c112619968fa8eba851c2d69e95d4fcd313f2fc2d65d84f9a62765f9f21492ba6282feada8e8b96e0a385aa7a65ab616a15eaead658c315590cb584bd02ea5ab062f21873e4bbac25fd5d2e65ec2fe3155d2f65d56b0ae97d2d56351c3bc4785ac9f0f923c5b95a1955f57315d0b95d4cf8ca9b158d6117b1a5584b58d7b263620478af6bd3114a5a8d7af6ba8c4b3e9e8c3a76ad89d85853d2d55905aab658c29446b1a0da2c23e8ad91abea92619ca0c72b45e85f4f906995e2fcb70bf13e5e817567c23daf284be8b59a65698618e175312638618618b731d832d6578bf0c727cb50bd2955b03acc90618bd6947c96a2b462ac25b40d2ac25fcaf07b2cc5a85794615e5b85798615a2c2ae93e64857844847ac21612bcad0b55ac5749530c648ae9da64c64cc534d5b4ed21))
(k 9 18 0x868708c08c09c25aa7a17a1c6ad8c54844f4e504697a34a4e86286289d38412230690b5e67cc797a9d81ce385234ec758384cfa7aad96a2763e4385772b672aba2b61c61d66b8bf89d3840fa648549c2ad93b0e127a5b5632d467460d7d395491a5071b4a7c84f9d63dc4393d0e10ad13e64838d5b0c93ac34cf92d43ac738e131423c549772f57503acbd2742f4e10e31a61d66b96a0eb2d4ad9921d635c60ce13155d0e10d33e45e86298734a1221757d1171864e8709912b4b107ca1e9e8f7395470c92ba1ae2ba7597a2267084f5470b9a8e56cc317763c17a2d53f45ce52422c63169f85853f2b231a0fe2f4e505aa9276ac617a3627083bc57b4e0f6df9daad8ae9592b6bf8758e11614fc72aee9182bab98c92b62b676a464f8708ed1632fe9198f2dc09d5142faa28b539416a9f97a16d0f62741dd45242324896bcaf0448ad27d7f056a8a34a51a7e768728bd2fc394d756c1812d4c6a7eb9a2e1ae17e5dc9e9ca17e33617e66c3bd7d515770ed17e0bb912438bf515af1450bf1468bafe0e52d52356c2b6d797f22eb99860758d09864fd730e15dd612f619201ec874fcc29da5a8be8b5394638c7af61773950f58c18ed799b09d066c7921c3523c8a1274649daa289f815a3d8c33b430cbd47c698d72d41c2758bd8eb2f4384c91a635ca90a28b521ce556d475d42642647296a07296ac7819b2d58f3b42d4e548c7585e9de65d5d0508c5997574ed1c216e6fcbe9ca1dec9ab62c218d56464c70ac272827d5b5d462cad97f0eb584356585a914291856cc5a7ae184f4a1016ac7b629eb52cd89eae6aea7e27a3b42b64fcb50a93ac87aea13f6c45f58107f5d47597b21e728cd8b0aee2c2be95b575470eb0ad22698864ada1972fa30c27d7f48427c9faea1213b4bf56d455accb)))))
(br 135
(br 171
(br 158
(k 9 15 0x284fd1d61fa678f90cb1a60c139ce31a10cb33c1ce4796616632d933541d435cb311e1ae316678d087d07d6bc64c9b16d2e652a1671b2a18b18b35c216c0835d0b19ebaae6608cb3acb50eb0b539c2f438cb533c7c82fc694b999e588bd07596e1662dccf2d433cad0cf32ce5073ae662c2cc5d8bf2e67c8bd97317335ccf3555d0988528624b74c5730b516e14a5382959342d8b32c16e6597e2161650dea163e8b294a658b297ec599e10b304e7067ae60a532d8b1ce6a86785ed313940b51529897a15214e294e533ccb01f4e533c196528b364c62c59859b265a9aa1af60464cc08e50a52d466ca4b4ab98604d2b165fd650b2b1632a16ac0ae6be8694a71730bd694cb1af5f419b1f452b5e3d8bb02d4bd29c47936bd822cc48a518b216b997b17b11e4db5e18b6bc695a30ad16ab9a6216a285a15d4c138d170608609fa6b8cb0e734c5ccd50b5604ba97d6ec5ecc99962fcc19a319b0859826b8c18d1a765983c8bf5ec32685996bf8c48c498132c29c64c989968b865a1660c0a719668c60aea7353166c66c4c460cb30f2d0abab99ca05395d395731662fceb13b1d63461a3694bea76608728d19826bc09f394c13ad9b0c10b33065bcb297d39469b260b351cc1ae6779862e66746a830cef17e6081365f9823162fc4dae66986553b0a394eb999e0baae626cbd829d8f33daf11708b32a624cf62c2f6738cf0d98b933d8b6841a53057b64c5cceb38ced)
(br 176
(k 9 13 0xe537abb9cb34e68462d8f1775b57513b2ea5f862cd71c690870886b7ac185a8c191a23e674ad0ad182ba8645391395b435c77a421772757519d30656b4615a3226c42b5752b2ce9ca1916bc3bd9d1ae7e9860d73e4629d63bc7187195a6084e9c21827e851c85aea18a3045fb06564e50cf1f20c135ccb89b5d58b39c47cc59c2177306c59c632c60c8689d2b232e5cc868e590d62d751750f92b2608c95b4eb2d42b416a274c54e460cc10629ce3bd2107596a32c608ad5d430456842d835f4e50ef17516a644659ca384fd30d950bfa42564ba8679ca19e136bd97e19e564cb0a3065aeab99c219212a2ea569821a6306608ad2da6a8589ca71a2e1b51b5604d0ae609d3ac72861b421ae302729f2be8c585ab423e43e57d2466983525c860cb998b3149d5f43f5a51af0e12747599234a32e1d6c19a15f4e5075b06c79952ee60c6c5a562ca9865d7d19554cc19a15cc33c728e71863ac38ce15ec186758759626596aba8778e70e731438c5fc5d4e35dc4ecef35435cf94855d)
(br 152
(k 9 17 0x7e8734fd2c4e50fd5142b47eb02056b1a72aca1812d56d18b13a35c324c11f215a186b98d318b2cc2d616e6855d5cc13e61b2e5fc22eb284589f08b45d5d62cbf0c30b9ad65b9ae7283045f9ca1865e8c93bc34ab98d73845c4b295d2e62ba5958b38d830708d71964e8fd1720c31fa32c5c97317e62ce519634c7195a0ad394c51e5cd08bb1630c5b4c50bf31a1172fc5ccc32b4e5066cbd986728394394bf30c6585699eb5853853ad632ce13f591062c66d731ce3cb9a6082ba4e9c20b7574738ad3143bcbd05cc5698632ce11c639cfd0cb9733167385e9c6609420ef1ce38cc108b9c639c4e95a1bf32ed48eb574c905e9822dc62ccf0c51fa304bf0bf2b4366c59ce16b1825883f8bb39cd719605697e618e73e41a6538fd11f2b439c5d8b99915acd73842d660cd718d3120d72dda316d6542dd5d5cc17a588b99862fccb0ca9ce30cc48c90952da26cbd13a434c13ac15a8b8c7860a2e588930cdae610d654b151c18b304a339ce32d57502d55d16b395730e75fc2445d47196a1732ba3c88d17a2d4e532c664734cc97a16ab69820b9b2a728d70b517330ce119533c35cc88c89de1cab9ad60d766ce73f559)
(k 9 17 0x32a5c42d5591232d617a2dceb1813041825ab2aba8ac8ac97e17e3026542e5cd305753b42b22b233ced065d6b33cbb97e9c8c105f9da1c633648da30ed5acb505dced305955d56d0b51da33a728769fa1da6085a8e51dacb81de6098a1c24e8ad17d15a7285fcd70eb32c1cecb87297ec58be99b62cb6b926bc8698d5cc3847395a2ee7196a17119548c48cb6b1235ebb83ace71f25dd9b2d5a30e516a19d65c569af0b532e2743947095abf8728c117d3157365413a5c456a462dac485f8cb66cbbb462ee7e98619618a5cce70cdaee71a2e0c50cf2845a8679922a6c594e18233ce309b1bb304314bd98632462c6ec649827597e76aeaa48768b18305bb1771f2d4b361da32d7b346ba8c186ba16bf885b222a62f6678c32fc42c182cd9865fcc196b65c32a32a6790b0ad1dabbaea574b5991306c5813a51ad60c11aa7c9ae2ea28c5d4bf0cf196325913ac33c5edaf18b484304bab362d6ac86786796e32413ab598b355913b56d1750e11826b82ecb59c2678ae8baad66a8679a62ba37666cc32d6778bb9911912fc6540ad33d956bc216d7986352ae860ad633ad0aea7285f8ba97b1755acac99e18a2b2608679162d6ba89b30c2da2fc26d59304d33b433c4c873461aea2eac096d02e4cf3b559304eb5cd1f))))
(br 169
(br 143
(k 8 12 0x2ea2ea0f65d45d48b1ae67ad61795d4186baac27283b4f91ca1f21862ba30c5accf2fc39aae96272ac25b8b58c902c25ad7530cc105e48b2d65f84596b2c416aba85a97e5699e72816b2e4bf33c2ea6782e4cf2fd73091614ed05ad611755cc5699e08b2d64a9ae1931755accf2e6619c27e81da5aad63425ac17e769af322dd99b1915acc35d5851752d6c586056b0cc9855ad755cc1fa558264c5b02b5ac21615ec17e728ba8c33e42ed770e50a32ea30cf95ad73574d5)
(br 137
(k 8 14 0x5cc2ea67867ada324eb05d5731815b4cf3b42e6bc8b9b3a728678f90b537e66cc885ab9a768c885d5913b56b05f9af3b4c107c97617628d8706083d9f2678e11cab58ba828ccf1767c9775757335416a75835cf919e574c50c52d45e4c116b2f4eb0e73557306a89d17a31a5685e5773426bd5d0459422b461b3ab99c22ba0cf2f579179304e302b41e4eb0eb1825a99e3543e433ce135c2f25195d38d7362c3ac7c8c39aac8861cc310d5acbc99116b2f22f24e8bcb0e3041c2bcaea5ab0a9c83ac6b8ae8b71ae7096a1c20b5384f91c65682d56d0fa1ae4699e274649d60c9434e316d39c62cad30460423cad3941c22f6729861c23956b0c391a30e6b98b1a12d55d35561)
(k 9 15 0x5a8b597a2726a8c1030d9d564ca9fa63419260ada1de1da1da718b53541fa304c30759ae38cb505199e3bc2746497e76851cef0cf2fd6b5cd7507186b9c23041ae60ad616a16a2ddaf1a164438d834e5735e41ca2f260864cc11925dc2fdaf3f4ef06b9fa0c15d4e31b91752d46497ec58ba96d31a3162b2182181305855d57905f99e5d5873f45d5895cd49056a7258c324868e51fabc8bda661ca5ec75aba1c21211955d4cf1753247b1aa5a85ecc110d1923f5791792d43f42164d8eb0ad1fa43982cab2609998216e354f93943e4d316d21a5d429c7e979394ae821c3056d3ac3f4911725a99e3242ba394575831624683f45199e060946ba92139c33ce12d448433cb5139274728fd6441166085b4b53acc935c14e39cc11b91b95e4cf1aa5745748d0a31c2354574cf2d42b4435af242604ae992644e362c6ac18167d9330430d8331e0c3644bcaee1d648c64453b0e30e608708519aadc84d9811fa574c962c3146a875aba17e30cfd1ca32661c4cc538c31955b575305af3bc3045a97b0e50ad5e448c869823f59532421abc8fd0d78f214e64982e685685b9d632a3ad0d1fa1821c63acc95b462c918f91793adcd2d46bc67c3adaf654c35d46b4ce8868c50f92b41c68696a3f59560434c9c8fd1ca0d7605ab5ac3bc186728a70c938469cb59dece85b85b9fa1d65196b35c28c304eb1c217677a1ac38728d50c59aa5d41f23acb91c2c3819e4897e5d4e57341c23166ecd70d73ad7524260c316728c50eb35cbf0eb38cb51231235e4d78d70fd33c628eb3255d5cd61)))
(br 163
(k 9 16 0x19606289c9aacd8cdad63ac38ccb5b51319b5e45ec0f93556b2f6b6a3eae86a83b5792da355132e638c5accb0cb0c360c60c33ccb38cfd17b1730b59862d6679c23042acb596d35426cbc96b19e728d347c354b316d3362da5e4728d55ad1319713a2925e4619ca3543957332c1ce3b41da3d98e2ac5eccf3f40b55b53d2e66a80f6b993d2daca81eccf5e414e5e956659c6baac609e8caaeab9847a26618779a60baae65c8b50b3324629ce0e144c08f39c7791259870a3e0e764c64ce50e516d3555d2cc354c115d324709de2ee19560cc138c35433c2d4d5182718e158dbb2ac22653833d390cf3f51f0c30cf29c0d3674ad056b3a60a2672867591183304ef5ac30c35e394c3304698c918a1a63064ccae9aa0f64f4e52cd3b05a9773247782bab19c65ac19e718c32d6b99aa05898111719ebaae62f2b19c630cc10bbaea2ea679c21815cc2ccb58ca8b99865743028fad65e4cf0c32ac33d771c20ab11ace8b335513394cb0719822ea6582e6609c60719825cccf1c253829cc11c230d1f0b6992598648baae66596a0b594e6083e96e2cc5c8bc91f1832cc5d57330c5cc29d6b16e30ccb3945cc60829cc32dc5d4cb0654c35ccc3b263225cc3bcb98a74856b0b760cc53ad61)
(k 9 14 0xcb0cb39432cad031e6793eb98f91970c799613e64ae6758729aa89ad60628e544d6b15abc8394395610e717f35cfd0739fa5fd9517f3b56306057f2d47287696d2c26a85fcb09ae195584ef3f53b0604d5584304584d765c2c2514729aebf91f2265cc394cb5ac0bd39d771c20bb8fd2cc3859d5cd612762c2bf85cc2e6679d6868d709d21ab0830c9d3bd735cced0ed5b4c13542fcbb99e35c5dc3f45eb0a7082e65e99e0cb9865e996384186679da75a3eb5a72ac8272b996144cb1847c758d75cc1ae758ed5b41aa5b8eb1861aa3acc799e1de3f43f47797e1fac1872a269887585a9f2b6a8a5856b0e516a39a16635e7196a48d8b2262e65986bccf38c42cc59aeba8c58e30f935c63c39d8b2cd7f35462cb3684d52fc738c70b338c6b82cd730b562c3947194e16e5f842da735ccf3f42f419b2f5a519e16133c5fcbaa4624661861b365a9ca65a7a19e2d665cc79831a734ab78d286b8b70b58b71ae5f99e728e71c2c581a73466aa466bd831d61aa2bc69869b06395773bd614ed5d0674e532c16f304d719e07930cb98b519e3b45dc9d9c21a75cc38ccbb262e6c38cb8ef2e6b7871aee166bf98232664ab27e8c08c08d71af6541ae72b62bf839cbd96a2ea5b4e71c6b9982173304709fa1f2304e5175276bf8bd8bf8cb0cb5d4e518a32432ce116d38d774cc27a7286f43e59d3941ae858b996d35e739825dd3334661c305175bd610685a532aca96d21a3e42da5a992384628718e12b472b02b08384b709e996196569ca1ca8882d4bb88b95a718569a60ca9596b49d27a5b4e7061a7a728ed3057510b1da35c648728bb99e38c0e35dce125438ced0e51da5faea1c61822d4e506794e294e10bf32438cb98cf3b5590c39ae0cf2d46bc6b85fd3b2ccc339433ced4f4fd58d49))))
(br 145
(br 173
(br 156
(br 119
(k 9 14 0x18a2fc1a65698615a678679622b25d4d50b91751827683e8b933c3b44e9c21a615e2cd2109d1da574bf09128c749aa0cf1aa7e89d0fd254355850fa5885c8e71622d66a8459a95d4699872b40f6ba9720678c75d4cf95a13a5cada76b22288b085786198a2e456862962b683556d5d42f4698c128c7d2bc3f4bf1820fa23cbd3547085f9da11e2ea74986d2839d6d07495a618608c53b40a361d590610fa30d752f5b91940c335462ada146768ac8698d55b46fcc316d675871bf19d2daccaf20caaf2ce84eadacf83556d0af0b915e7689d31408719e76ba256876b7a0b96fd9d5d40c3584fd1da1ca17317e5c8c13b42e4f55e42f22ea769723059d0b918217e7287e9621a9254d5575a515907d32a3142b4d518218a3849d5d430c7a8ac9754cc619aa4e86a89d3b41666a8ed30461cad06198a3043549d67d6d6e4791a932a6741d27e8e697a19930d9d564186354acb0eb289084e9da31265d3319737e08b13acb98a18ad39461aa13a6a4d70588a3645c30579da30d2161d6d1771611595ad872fe6242b26a8bd1d2c28ce8bd595a51591ae19d3044e9862ca35c62946146595850c30f230433c8b0d52756d67c30c1aa59b5a314332cf98731262cb10c11da19e628d08d4b126aa42ae91a17a5e47e8e684e8bd674bc8fd6641aa998bd0999aa314c30f55e428c35c6f46f49d3553306aa6674861a42c3ada1772fe5e8274c4b3a3f5792d60c730c3056b0d51ae4e86a8cf18222c1aa998c530cbc946b6b3e056986372354bc982b68e108f03d9c25693a13a19430cbf16d2b4c50a318e182182dc83093a5e46f5a14ccbd5d42f25883057918611658b9a19b0fa6a4bd1721866a84e98a15a6a4e15d43046282458935521574a1)
(br 95
(k 9 14 0x990a11a518a46aba1792f45b85e8abad6698122cc8a14cc4c9aa7a87e9331590bfab2ce9862d433a2b4369863525e8b55d4352e685c85cb52675a51a56545aaba052986d28568619fac885897a2d579394122628274c50ce93a1fa32867559234569ca2b2142ba97a618912da6a89d1752b45e8285753142fe6a8c522c2e45d4bd18a61aba2f628c47851b3e2dc13ab68b6b22aba6630a2f22ae5fd5d2e4ca8bc8ca9792bab19221722bc2e4458af5d46bcbaac6b696a7385e8fd16b5b4234568ba8ac96d1724597a998c899d1a62341b456ada2ea394bd08b179394509fa618cf9ad2f22f265461052af27e87eb0a5d46b57f2d4e91cd3520a32b4e68d22d41a5910d28b53a4b905ed9116aca85d4e917a33e329721a67aaf21cd5d45ab1217b18967ccc91a274ba8312d697b6645ed631af5d4ab86f47913a146c597567db908f08f146628d517215e55cbd95a13e10e548af0af2b4850d52ea5eccf93ac8867d8b18a2bc6fce786295e18923daf1cd5e4cfaea15ebd96ab68d484a995157306194354952e42f460af2d283296a1c13525e46296a6656d574ed)
(k 9 17 0x628ab98611a2ae6083e4c15ac5b82c56d2a4162728e92d43047a9461ce1627c8a31ea16a5b93a6b82347eb52614568bc9853a43a4d50729d22ea3a4b51753b49f15d0b15b413a589ca2d42c4bd065cc15b42d45eaea2eac29793a4274ae97909d614e135c2eac39891bb2d44eaea6185d4c36142dd7b0588d3ab262ada0b166c5baf20b53a4332ba96216261d652f26b86b86b96a2f42ea5ed3316d61cd528ce723c16eba82d4ae8ca9793a470aea1862f27093a0a232216b6e5751e46449d3b48f0f90b11c23a57516a6b85d45b8739f22845b45ad750ad5e4e923c3e4d7304c767c39c11e3157508f31daf1c20f616a4d88f34c484ae85e5a930a30a3598369c5756b1213d41ea908999621624855d1890e160cb56bc2d42d56d2ba519ae2ea564316768b719b2ee3d4728e121c5883b575645af32caf09f1da17a1915e4ba9da1612b27e96e09f3b4d51213d4cb01e4b72cc3a4ac91e11a16aac8748f24f874996728ac8cb3060f20fd564cb02755930cbc95d15d15930d6119f2b48f2dce104d8e930c3a45995d35433eae85d4de936748ceab26285e4644c32c4748bd8c30bd28d751cd186ac91e7385844cd750f55e49d0e691a2b2509791591c25a8acb3a5e82f21f2c49622ea394d2b52cf870b064855d35d7f05a9ca2d670861c61ce55ac5b870946ef9570bca425d5af0e518b3b4cb0e115939438428ce70b116b564e52cc384a11753b5970d505eaea112cf96a0a6628e10a1162384c895a1915ec67d793f42e45b416ad4aea2d64ed9118733e69d792b4ed0b50a52c4ac9ca47835451912162728f535ccf)))
(br 126
(br 171
(k 9 13 0x186376112ca95d0ba9663940ad1fcb31967499f30cb703f986186599ce030d7526ce91c20e931c1bcbf99730c654c897f2cce70738c32ccb712107296e3b5750b72c274996b78de821d752d4e76546542c59f5741ceba9da19139465c5fce50e567d751da33e285a90ca2b5752c2749861862ba68c28467cc3655753846445fccf863942ba983354284bf8e517538416ab085b9955fcbe9d26591e0b5b2e32d9111e11e9080b139cb3087394768708e520daf0b5966196ca8598e120c76b2e15a2ba5c8d19ca1caca830d953842b4ed23d7533c3042e5710b964423c1e430c8f2e435234942ba865a622ba192ca99f13126c17a3557518234822e4d91e5c86a92230ce7059ac27a8b899d32a60cb297d058b325946f4a92fac886a82744397215a3491e1aa23ca508f30c0f2619662d65745aa62ba9ca15a0ca186568c90c3645750a11a5182b885c9921755c595072986c89896740c16559d15abe8638ca99230d613a4bf)
(br 157
(k 7 12 0xbf9861ca0b15ac28cd52d6565873125f4e533c33ce71bb0de39c1bd875fcb30e51595fc0c3a7a4db5e0b35657f39c6bccf2bc15d5bc2d57f39c3b439d870e75bccf0b798661cbe95d16f2fa679c2478574b30af18931660d5d3542ba6a8be9ca11e1aab5873afe13a64ade61823d6f33cef)
(k 9 15 0xef33c5ecb58bf99676819e609de3b4166c385c8bfb52ae9aae691a352724bd8df8b0b0e5ac35ec3afede859461b0ed8839467b0e3b5990c330ecf8ea8618419c239cb71596656f16b17239c0d52bdaf1520f25c86ab1676833dbd1723542e5a906519f1656a45b8f26185997e728ce8b3385756441722c4748479da3c8618ba982131234ba8ba972768ba94a2c4cb028cef16e26452982182768b133c0cabaaead08369622644e8f26182ea3c98622e5f94a1862dc2cc4b9de0ca578bf3042442c4990c3aca5aca533ce50b918e33c0b131c274c31e4b3067aea37e30c6fc835bc1625bafe659c2d285accf0bfaba5bcba9962ea2e21aaba8cb6a48f05f88f35462c6a96e15e15ebf8d491e04db5ebf84db125b86bd752fcc306a5892ca564910b291ed799e7282cc5bc8f1ec18e30c3e91e0be5c809e5991e1ac17cb92bc30c578c726daf0d497f16ed797e738306b082bcc319eca9665d4c29c204c8ea97f5d48f30c2dccb19531c186478639ce1ca1366396eb78458528b13946397e7496a332332ae8e90b93526a8332bfaba17e3a56f32c35eca857b4270832a479862fc32c2fcc33b41d2ca84796a0d22e4d539c11e638ca86557f684c3054ade32abf9961af30c5fc57bc2d49c2ba9421756bc30c3b417cd799733c509960e11ca3a4cb2dd6f06a9462f6142142cfaea638bb19639a18574da71910619956457567c17661b0e13622cb7987106d796e16a2dc2dd9109095ac388b33c8f13316a30c2ea1bb2359d2f21165e59130ce50e517522ccf0e53547a830c284695d4324bc9721bb4c43257932aae9da0bcb3acc9852c20a52d432cc30b5b3a30c5bd7932423cbc845986c8aea7497e0cfaba468518c361cba8ba83364baeac5826c618cb5d431c6089d2fd9530e648b78b7af218e2fc6fccb186ba9876446442e4638619962f252839cc70ed32d955d42ea638cb574a13bd53)))
(br 114
(k 9 15 0xbf5940b561d654f43125aaba564c8813d30db12f63b499b721622fc1ae6196e6e4595a923cc485f8d76853d0c19894f42fda92b25996a6940cca7acf9865ec76b22ba8ae82f4cba661de5bc2b4b50448f21fc5a8bd6c4870a90d51865653317a09d1945e8ad2625a97e17217f2d42d59732210b2d4c4b165f5b14f57532c2fc1a5574ba9792fc574b167cc185eab203eae21aec496a3123cad8b4a2eabea7a1752665f9590ba9891a72dec88b7afad8a7a17d3129e8478cf17eba96a65860cbf19d5d4b28ba8ae835c59b62ba96a9e861da52eaac86c4cc8d35d5913556b17105ed4923423559674bc8b895a2fe61cb797b5f43520b76459d2b4be8b55d417b6257f2e217f61d7d03bd875f56b16b0c36e45ac294d285eafad88fe2fe34a5f83528b91e3625fcbf0b10fa294b76bcb505f96a5f57b5d53d3a4664b88ba8cfae6332dd8312d2b3ed4aba182be8ae85f5b15d4ad05691e13e2e615a2dc2dccb73432c73b2eb78ca856b2e16e5f4594ad6bccf5d48706bb3e0b51a65893ec180988f2618619762ccad04e83c95ab799605698633c6bafa58aeac8817a628ad5943b5710e6b326855d0aeaca11a5759d32a2ba2ba5bb121cd574ad19d5243045aae2cf8cc9711da2b59105c8c53b47345a96e2740793b4b905c96e3549d6742d4bd0790d3b3ac885c8c32d4ad5d46c46a5910d8b22332ce96e15a658c10d71963141b4c11af0c56547945296656830ca5172ceaeabe97e2ea2ead4999017a305a517eb891ace82e6ca96a0cb9735fc5f8bd5d427c4d84697edd9860b98bf5d4c31bf3125ba2ebe834ec8813ebf8bf30d7d5d4ad3a557)
(br 144
(k 9 17 0x57430c574c519277815d4f57513a5085fc5ada957422c274aea766a4d2ac22d6352b0b0e0459863caea779aa0ab9320a1264b734c61c659ae0d2897585bd0bfb0e33234d57674d685958718b33ab5a7a6a9ea1422f233e33d6d23c5f8df8c5ade37a1cd5bc34ec494235669d9132e19ed7ada17a19ea9b52ba8ba8a1316bf996189186478624624ad2fc6bc1af5d5892b4c191e6982d4c71912fc30ccf08f06919e244a1624182c48cbb222decd93e2ea11eb8afe65aae34a34ad48d48c96741163e808b316dc95a674790618f24a83798a325a90af05fb522bc692857530a6a9da0ccada648bcac635c6998716f061af2352768d482dcad0ad324b9675750675752fd610bb8ccb5eba89985d4bf5ad9f0bf5ec32cbaadeb6aa63526945d430c5095a3246286497abab522eac89896745fc136bfaea17a5c4bf0629713b591312de82ee245af1895bd9d5840698c245cb514a18e56b120bb97a50b320619752fd990c35ecc90bf0c70bf30c6998a2940f913e63aea08f5d44f9862fcad6456d55c2dc3046597a2b42b45bc2f4bf1752b55730c55c6594abe8c485aae22c6b08b8afe5f45f5992f62fe35435cc3077ad669b0e1420a131c1af6242fda9284c308b98ebe95a0c35bc5f97f07d27c352b689f3b4b50651421865a8664a10552d4c72f445c6194a05ab720ad1e4c36a416ad08b71f42d43bd6b2e43625a94a18735e336bfb52664a1355754f4e9)
(br 174
(k 8 16 0x34e0d49626a8bf67c0c539c5dcb798b3066a97e385610d71c209116d274d51961af116738b71895acc12fc3846646a4b539a324d50c90a116a768509c2658354a11792d416d664a10fa648779ae1aa7c85a8c93b4c15d5530b508f08f0c496a639ce16a11e769a639a19ed29de17f16e2f4e71f26b98205ab16142c49750d8b4abf9da658568b5384624488362cd8d89daba81e448b52bf8d09c25a8385b13426241de4891a0e1244a11751de1cebf8a11f260b9a6aa7a1aa17f34acf98218215ac48608b51992fe4e8c32fc2b46645f98a18a6bc6bcb31ae3365fc8f0ad2fcb509b06bd9b2fe5a91e6a8bf85697e0872fc27cd71d4618e68b15bc5fb5e68c6657f0bf66c16aca97d6ec7359f23cc15d4e703159916a16ab08628956a5750d49b15d4ad3845fc35c6a9f2c185f8b686995a34a60b3e1a12d46bc6ed9d19e04eb32625af1926745c97e5080792fccb12ad78c56a5753b557)
(br 96
(k 9 16 0x2749e8376142ab8c95b4659362da5e46906aaae33cb913318e19e11e06934ca12fc22c23ca132d5721c13e6585fb7611e2fccf0b55e433c5fb4a1965b4c928c2fc23cd50b518e65a7a768cb8d70ab99613e4341bcbd35d7f04d9970abb2e65865afe4f8bf96eb7865c5842859731c16aea9b14f56f13d2b4dc97914215a7c98e0c74f4b705ab764f4d713d6959f06553d5bd7d17d0bd27a6bafe478b682c4be8f921cad06d2946285b4870691b95b49f0873245c9da5f9d218e2fa67867cd727c35c2cd3d2bc31c2bc5c96a336519330a31dadd8b72fc2b42d4bd9332fc6799713d04f4b56543e4ed22e5e4c7266b78cb84e97e2b46953d67c266568678caade5a8bd5f48f09e96a0fa3548f17e30c5f4cf8bd35d7f09f0ad2fc6784ccbf2e45bc7d13335c618734dc95a0c30ad2759537abe8d50a12fa5e82c2be8fa3120facaada1af6546256d36267cad2d46945b421dcd2b45f9da47aae738284bf9863b430d6b2f20991da5e4a10a11e46c5a528c3242de67cc3196bc8d28c93b4192a98a15acc71b10c730d7d03a9922840c3285951f4529590dc83d9923a8e681ed9b6ec5f942a997d4ccef)
(k 9 15 0x3245fcb798a2fe1626baae1ae5f855cc92b4324a30c95b44e8a135c5787d08f13d2dad4822c8f08f2cc7d08f2bc790568f230e9e97227a11ed4b626a82b4c31ae0a113a2f4d715a27a599aa0d75f46bcad55ce119616d55c2dc6a9c27c83624798e34c5b4cf08f19e30c4f4af1726585b4cb2fc1af1e4bf08f142d484f4285a11e4b9354ed07d18a17a7086199216e16eb799626227cd309f35c27a6997e18532eb7855d6f23c3b42dd0d17f5f5b11ae1da4c4b697e0d508f31c6b8cb6c45fa7a188628c30c30cb06b30d7f18e34c8f0caa1a3b47856d1a54f4beade0d893d5fc8f35c23c23cd327c4908f1ae27a5b4bf16e0c31790caada6f56f31c5b4d70c71ae9ebc22a84d86b8b327c6bc6bd3d19f55c55c9eade4787697e698d887d1c2be8c21f20f673831d3d38431cd507b12a5b89e8b730c16e9e8ed0ad16e6186a86f16618a3548f39d7f05b95323c584b695315726ce716d2c25e4c297d31c5c42dc3e8e114ad8a7ab783547d17f166618ab93134c67c4798e4f85c93d065461aae8bada294bf1e4e90679da16d32433c2549b0618b32b42b53108b314bf0bd35c142768628d74cc0c721cad2d48f55c324768bd28ce708f05e91e4f4254ad0aba1a4f4b32dc2b4a3384266ab8bd15a17a28d3d32ca9)))))))
(br 164
(k 9 17 0x58c1dab19e61ae4346944348d0d5274ef0d50d56946bafe0c339cad58460c5ccd28648c335d9f55c564b686bccf0d50d71ceac8599eebf86b87b97f354354f90c13acbf5843b4cb0659af58c4f42feb1a766b86bd3d5ccf30c11a613a2fa609ae2e65fd590bf60d572d5810b997e17e1c2bfac21d23164786a96e16d3b4cb0bf1af35c5cc79996578538bf1ae16d3b4d7996678ca8598749962fd8d0c19aa14a654e91dad8842de10b76c4d75fd6304f84d8cb2fc30c7590b2f667b2e1a332a1965f8d773c65c1ae999863126782fd8131acab5e19e4f83acbf67d730314e7159306634d52cc618d187456d13acd874a166b85b886b623b4799961aa0c3604ed09b39c39cd72fd7f55c32ab98354d733c62c7699633e2ae67d73030adad797ea985b8d7065d5732ceb16d15a2e6629e61662a656859aae16a6b82b57f32ce10bf1633cced2a433c5f85996d354438a52fc354af0bf33c1d25f8cf32c32a9e96d35cb50768cf5cc5f98e32e0cb65ccf1972fc1ae6799509f3b4cf8768cf32e5fae618a2da6a8e90b50c342cd71da1d2658674628e926c6b97ebfaae3bc33eb986a9de0c09de5f4ca8d797eb986a8d75fd610cb91e1a335c9f0e91d61d6738cb2fd574cc2fc624658528cf2b5af1b967c33c3b4bf5cc62c19eb985fb5e5a9ae13a1cd2857918b0d7a66659920cb4cc62d9f1b969c4cd9b1cd5ddbb0cf5ccef54cc15d435e17e2b58b54c31aa9ae61790679966bcb563432c5a9dab18c38c689e8c6b0e2ea769aab1833ac69aaacafe31a27a16a30c14a14acab9a0bf30cad5fd8d58c27c5d4ef1752fd533a41aebf8674d52fc634ad17517ebe865c568f22fe2e6cf8c6ab2468cf8e903e88d3a57f06549d15aba97ebe9860e935c658bf0d50cf97332e6b9d219e658ad07495a5fb1a5a830cad1aa32ced55ce5)
(br 176
(br 174
(k 9 15 0xb5957354354c93cc7b8b18c52ae7386bcbc9ce314bf0b530624260d570c39a558c69485885b06ab82d4bb6ac60c798c19f23dd6b2fabf8bfb5e6b81ae9e89e97d3857f32c3247084fce73542ee1af6ad535d42d675a7a2d66a83c93d153324e132c1829f85a89f9fa2ccc934a2d4c139c2f4cb0a316a16e71c54cb5b4e6bceb1ee678d3091304488e69ee6a4276d793f6045c96a3243dda5354bf0bf17a276c183546089d54c9d9920bd58c3556b694324c50b70ba9d63847b98f54c3ad3f0e11eeb583dd8f27e9d96a6b97d62c2ae694d50b517f35e55cd52de16635d3f022d3d354cf3cc1e4654b50b52ae2a663ca71a50f26597d5d41465a93d35c0bb5bcc71aec19c209d26c35463cb517f2dc5197d2ecc582d4ab99e32ab78d5a7e5989f9572f22f6679330cf62c62d6f2165f9ce0ba99e18633d576bc324c1ade196c786585a99e19e5f8d70c7aea5e835d8f17e648c79951922fcc54fceb5cc1955ccc58354f75dd3f08b3d668cd593d5bc2f46a4d2b3a17a6b8c50d562c64ad60d59926a5751eea981666a8c55dc734d28d563c06ab4a7b9c35ad8b0c118a62c708c59aab78302624d691a6a8e160c18a90870d8b5ac62d6f0d3aeec19929d87096b5f4ef)
(br 171
(k 8 15 0x484ba9830999ce27c4ec4ed632ea6782d490885aeacab1e2e22de312c7b4610e27c5fa662c6302a990b191624bab2a65b2e0b505ed752d49098a7384ece722e6a86086453b3845ece730c14e132ba85a9632ea5ab965b85b92e3044f9d23cc564c8830ca915aba897384cb0c318222e276998c3354314ca91713b30ce705b9d21d2bb9965f8c199117d484d28ca9391bd6c4c09a51866089083a4a72666096a16a2b261ac60c33465d816ed19952edcb216ba9aebf82ec759952fc655811916945fc6a8758bd96f2cc9f17f32c27cd70eb0cb195324e91ae354bf19d33cc103a57f6545fac62fe5bcc18c197f35e684d397d4cc65ccf0cbb42674a997d30c32d170c910b13e0c93f4c33a42fcd705d97e5bce707cade70829c2a4bf3ac2d4d733d955d573)
(k 9 17 0x6596b1632d667b2e1874e4ba861cb58eb33c74b9eb981952d4e94e43846bb022f60cb3a41a930c5b96632ce13f417a6ba42b18272708d5322bd879b022fc2cc6197939c604909ae9dafe0c117e4846586a8bf196c09755fc655735bc1392426a82f53961c604c99fab584858706aa66b9b2e1aac183f56b5fc18ac9aee17f17f4853b5bcef0c08c0b16758e116318b2f2c08bcaeac7861c654c3aea678c398f65cd71932ea033cb55d58b30e6bb5e19616b2662ea5ab9e0d4a660b92b5795d45d5b16bc4cc6bcb55ecc0b165f86785e4cf0e797e17e6583aa679b75e58b6bc16a65832d7929d8f06b99ec3aea35e19e53af617ec0ae61795d4324c59814cc64cc0b0e18218a3549d19d19d644ba95a39a234bd4e44cc266c88d59d235ebab2661cfd3bd531a50bd4f439c3bcd510d35ca306b4d52fc6582f4f735c65d5905b9ae62c2fc6b9aa1ae65a7a5a862c6ba7a16a868f51592f4eb0648d51a535ca30d51ce1e66b86b973384324eb0eb32cb527432c6c4d709e96a759521ae17a65861dbb2fe65c35c69cc7af214ecab1660832cc50ef2e6274649822f2324bd3ac3165982e58b2fc5fdb105b98f31665dd535c21a6c45dcbd3a46c4d532c2fc32a518f30b299e5b8bc99532d730b9b522dcd73acb55d40bf3a4355912b4628694f72f43268b85ead6e1860864cc55b44e8748e12b45acd50e91ce0a73a48d2f4a316d1851c230e6e56d3a432eb6aea1661d2658b69aed696a05ab2a5ad6d1791752d4bd3ad3904ecd509dafe3543258b39cb3032ac59793aca70a75accf07491629c678358bc96b5cceb16b16a6a97e2b21c2c8862d6f1732dc51ade2bc4b9c231667a2e1755e4b59162b25a8bb8c8962538b996f16f16b4f45ad9162c62cb98c5af2ba9d617a2fe18b29cbaae6312b7a2e17a324588a716abc85b85e8c929c41ad6749960cf34662c74ad617a2e4648c129cef3f53f)))
(br 158
(br 174
(k 9 14 0x306b185fae605bae62856332c77859866caf04f9633b58b32c30ce10e13cc6bc634a10b362c2ccd798b66462cc595ec7b5e60c735992cc60cbf58cd50c584d9422ecd51961b135418b634c09aa5a8604b53056335d7f0b98cb4fcbd86c4c1065982385a5142b78728508cc8a1362e69aabf8172284ed065942568c18e6afe2842e5733026aa7e79b3a0d50b518b3b46b82d4e696e17e7c86accb1663566b85a9ee509aabfa7e5ec1da33cfd2fe0b562c5fccb17f2ccd506ab5e77adec4835c654cb6943f5990d4b9a35c988e16c43846c5bd392d39950bfb9ad496a362352659996958b0e68b53543326aafe05ab166a9aed785a850b321fad28c7b42b982e6658d08fd30435ce6b3e508768658b91c27e8bd6940d52e4bf16f2fe6586a8cb35c1af35da15ccb54fd7501b1355cd1cd1aad191a3820ddb125cb3a166394769822f42e45eb52d29de0d706b96a7283dcb53549903dca13547785f9ca1aa1e6354b534a166509ae0ed19b285e10d71ca2dcb50e51c235da532caf0f30f9362489ae3bc6c4b33542d4cb0304911322ccb533a7283559d385cd5fc2760ea798b735c7086b8f711e6a86b8e12cc1d4d49a310b0bd5bc5388f66ccb01a4ed2fc2d4d705a9da658e12840af354cb0d89226b8e117a39431267cc69ae3123acd897e1aed482f4558b73945bceb32cb573416a6b87e97e1162d4588bd16e3845fda932c1822d4759961da698d7625a562c5c43f45fccf96ac08ce98d34b0085fccb19e3545d4c59d6384b71f22e21aa33c6b8e1604a15cd6b)
(k 7 12 0xb59826743041ad61cb505a95eb5afe6ab021de0e93025aafe0b50bf9a92d4e9634354c6b22196197304d705ab2e748cfae6d2ad6728b593e1e429c5a9c23a4c31ce30416ab196f0579c215e728bf96a31a74841b46b59962c60579cabfad668cbf0ca96a30ebf8ca8bf99d604cf9a55ac29d935cc30cb780f25c85997e3a4c30c730430ccb0b91a5304cf0605916742bcb33556b3bcfd))
(k 9 15 0x748cb0d765cb982fcc10645791915ad8d17916a17e6098960573030ca16ec5e4c91b91810c12fcc9322c581e5791ce3b43b4d50bb3a43acb59de1d23549b0e91826b863c35e45af235e619fa14260833ceb0e9654b50eb06197e5a9da65ae6baaa61821d233e33d6b1632d42fc1dacfb0260ae62663b4b6afe06589f66cc8b2e16a5f8768e71b93366bafe0ea2a45f8d7035c5f89f655a93a465432ccf3ac32e678748cf1aa5f8e15ac1d26587497e1d26b8cd9c299817e21ccb2d42a49b08b0bf93e6598276ae6baaae3160ed2bac58cb9593bcc10bf33eb9862c7297e1af6e431c618cb31616f2fd7364579065d6b2f2614ef1361de5f8b78cc8e52fc738e15cd593f418d65c5ad73564e905b42d5752bac79830bab22b587287296a0a70cf2d4eb0a126cc165cd71bb0bab4634aae8f535c39c304c92fc684136ae98a324136609ae1360bb2d4ae9ae0e52fc3f46b8e726cc35d59b0b70c33a413e5a8bb136df91716e728ed2fc70af61a966c336df8bf564c885b81d27296e5d5bf11e1ca186748ed27c30c7697edd996bf8b582759930c5acca8b7995694fd0ca8ed6947287e99d3221cd724c1b4acc8678e50bf67d8d5c42d6cfb025b427c61830ccb5bc624cf16f09d35c30ccb19b5bcc32eccd8c339c6497e0b53a4336b79c218a7594e1bb27c35ce70ad30ccf65439c658659ca8b8cb8c1872b2e5f8589891863847299eb5aea060ceb1ce5e84e9c2315990d08cb56462862b06728e68e699531435c72b0633cc119f35e19e5f97f0cd8eb65472da15bc14e708d760d755757355d31)))))
(br 115
(br 185
(br 153
(k 7 11 0xc7ada31ecea7233627cd75d427d9f1852ae3a4326b79faac8ef060557304bb9752fd490f91d65dcbaaba1ae31269d6f0beaead78cf8eb35e5f8524bf5dc13eb781d64fb4e6b8e597eab827ceb51c77ac20671131eda71570f6cf8cd8ba8bab365dc1c6cdb3eab97e2263ad131aecd857874a8a57b4e3d85f9862b28b8a2b961d2644744b69955d45b4be97eabade3bd5b)
(br 118
(k 8 13 0x19b55c7e85b99327228caf055ce90b567d752724f85d49f0c928d7f08b1632b6bf866d5b28c5bc22c5aab62ec56cc13a421a51a7213126cba8a926d5b4c47c8c119e458c31763ad5716f2dcbf1751631825242ea3eab6bf85d4aca7231621c51aae6785d88b05490e6095b2fc5d45ca7e2ea17956cb715b27e518b195b5fcaf38c09f9472a686b760a356c45b4e32a564559451595b4a3b269c85d55b5fcab9de06bd5b2bd452ba2ba608a395319f2dead8568c506d3245a8f91af25d450b799f56cbd982ba8ad8a385b8a354c3045a860b3e35ea2ab6ba9aa0d51a70d566d45182ad9635fd13)
(br 139
(k 8 13 0x2cc75cd39ae63c44c4c4bf5fc16ab084f4314c13a46a8568c513d2d56f3a46abaa2febdaea17f304e50ae97530e5799312e1f5cb1ae192354639363962eacd97e16661afe17e6785fc60b2a0e1745492b2b79faad813e609995fc2fe6bd0b5bc0be8599e17d32a31c5d4cf6bc17516f385cb1bc4f8c897526d7f56c18ebf85989709522daf38c2c61af575991ca0729360fd1aa4db36d78d7986baab6056982459c62b66797eab82fe45b3616633a9eb562ea4e4e31930609c655ac207b0fd5fdcb1751cb2fe7e94616a36e518d4afe64d9b56d3f)
(br 174
(k 8 12 0xab8d09313a455d750d38d0ac2a997e0d7304ab89896a9e832add8b89994f57f1750b728a7497f06bb2aabade1c635c272cd97e0c12fc6b96e1aeab869d755fd9f56c2cd5715727cc10953842cda117e748cd95717eba96a09f2cc122c58b52fcad0bf0b15d4e50b31ae16a7498b06b9d6a982d48b17f2fc2d45f96e9fac234e2dcd08d084a96a748684bcb9acf8d0af267469dcd3f466c9d1ca2c233ebc96a5f57556d11065cb78ab9c617f4f4ab6bcc10c53e455c324c55dc324eb4841aa2dc5bcadb76a98a98a31af2dce7851b3618228c5bb1eba8146a999e67cb798f58467c54ccf0b70bcb365ddbb0bf2a666daf56c73d8f4e419f1bb73471c4e95ecd8352cda7230cc556cd998f5fd13)
(br 90
(br 188
(k 8 13 0x56a7244438c909593f456c5f4c144c4e4be98131a2a656c9f9d22b660842cb31392ea2a6d3936568619fa2983f4a393f0b7a9274867a26b183ad8f0d29131d2dda8eb087e90d3a43a4fd66cbb87eb4e51467c89a72ad864cfd5647b06197e0c5394cf93e2bc694a29396bc54d3f26c5fab61a63045f93f38c30458d6f1ec1ec859823ada7060adea98b7a8e63c384b19474fcd72dc19e1aeb7aa619e34e66d6f070aea6bab619e0b9336608e956c5e97e16638c6b8bf1d29f9462b22cc1faba921584f3)
(k 9 18 0xd38598a395935d6f09b6bc5658f18517552438c59a7abf82ec2dcbfa16a497eb18694fd05fb5e5bccd99f5d467d3956c19b2b64c4fd5d4366ba8b78bf66c644bab0286866d754f448435ecd989342ba8bf5b45ec7599b63557062875aeab0a7e09f8af2ddaf32e32e2b2798a32cc2dc598be27210b56cd986a55b51cb35fc5fc5181bd7f2cc272ad93e2a69f8ee10d16f2dd5305b5752723f5a756c4fcad9461cb56d7f2fc54c51cad9a70bb27e22ce91a75b4a339e6ec69ca38ada16bf82de75a8e176a98a389c8bb27ad39a556c4f42fd5342cb718b292799ae1751774e55b0bf0a315667aa63762eaad8679d6a3a26c383a4c94fc988890c931c55c63a1630c3a4d30b71d262816e9885d8fa6486498613a62a22ba8e50b70c517d5d51151431486a720485a55845853d51c58d491a717f42c304a30973a43053d56c56d5902ecbb9472b619285afe378cb97f27c2eacb93d0c585f5d5af33d5703ad615d4ada7e5982f62ecad9d26387e99e08b33cc11111753a45b42b50d55c56d39314bf0eb09896e3cc51aa61af17533d4930ab18859852623ad5919f2de08b3043050b6bc4f44f5a133c2cccda622ea3944f4c117e75aae0a31632dd614fc1fa888ab8af1a75bc61c9c97d5fce909e8f62725f57f30458c1ec5fdcb5d43942927588926c698d399f1ed0b17f51c3f5532dc4e4d28a3864b3669d7528d5b35c4842b5572723f417f58cba8fe15b2dc4695e2fce927e1754f4a495316148433d57304e30a318a0a118a28d6d56c2c69c89caa62fea396e15b2fa62d610629af316ba9215b4c105d57d56d1102fa56a8a2ead28b6a72ad8adab217f56d4717554ce944d95))
(k 8 13 0xfd1a72fca3ac61d61d69093f58433617e9f9fa34e9c9450c98b7226d7a8e3ae272515a72de85ab62b6ac8678254509825f87093a31a3f4e50a121a628628bf2b414617e28cfd16e3297a1e65146bcad93f3f43f47598264aa62ea2ee9c8d095b2425ed4717b0fd56d6319b2eeac85fd9b1661d656cbf0cdade2fc9b0bb2b677aae17608733c798b754c54d770a32a6ad8ad8ad9461393bcfd0ef26c908eb2f6a3b0e2921dea382fd3913935e21ab7b365143bc3a5af51d5b01faadb7617b56cbf5bc2de5fb9e2b67787e99ea9af216e3247483a5390af2eaa295a162166708bb95b324fd1592b6bd93a244ab82751115a55ca90910bf2754502fc9d585213141fa598d71de608ad8ad97d2b415a88ac22b65f5390bf55c2fcb71753f4e5654c3))))))
(br 200
(br 173
(br 126
(k 9 17 0x1d21949b3246787297e1c27186ece6aea2eaea89cb4a27a2e8e111a204d70abaea6784897e1121d25d45d55726c55cb3325950af2f20c965470aead8855ccf065d571c6678c919b1aa9faea19e1aa66d7523c336ba9ae2ea5fb461d2ca89eb4e17ea9aea17ebd8baaee34e5d4c9b0a2b2bf85dcd3b5e3a5610ad5e42456561cb50e530e1de15a67b6e1021427088d6842f65bc74b562cac38e52ae368dd86b99e11e2cc6bade146326a99de1dedf835c47ade0f677b36ba8d082cd3b15c2cac38da33e6c4bc8abaeebaafe28a4c41e4b92fc4ec5e49d91e3bc5f95e61835c8f0c92bc28a648b92fd331da16f0b923c57b2e2de598648285755bc6857f26c2e46a8b161431c2e48f1661666495a30a08f2c45195a67856832aea3765fcc32fc584be831c8f0dd936bf8b796616267aea0c35d4bf0bf0bf30c2fc9b39433c5bcbf96626c30cbf665571650d796635c2cc2a4d733c5f818659b5ebfaea0b15d59917f1662fd5717f5ec1c2ba8baafe508ca8619425656f4f41aa598508b328c678cd9ae34e66cbf0c91662fc6a4d75fc325934fd17)
(br 156
(k 7 13 0x7347485f95a394434bb9955b4bf8bd97f564b083682fd9b2741e47d0cfb3656aea13abc98a0b7234584ba95a5e4e530c17e2b42fc66caf0509bf44c9d5b4c51791ae314e54cc5645fd612f20e32fc678ba97b326356bc95e1bb216ba97909d7859f0c54fc0a370ccf33e1c37350b61d6d0c39723a248867c9fb4638c57ada2daca8588e95e461cbb97f5650d2d43a4ca82b4628f22a42a4a313a1365aaea067946cb8519c6b68bb97b564ed)
(k 9 19 0x10d0ad1333b4e908b91e30c5baae19f61c66ced35421a648c323c9510e1663c90b2b42165b9c616e10d2dc439922c49b1ae21a0fa678c31ae518bf55c0c943455d6d1f45b4be95a3b4e90cab6e026ce96f47d026c793253117286a22f08d79951af54c6bc0b768ccba1ab78bf55c55cca84cd530810f2abada5682b42b59517e17e99aae3a57d0791b93853d7240dd9d22ddbd1aa869a90dea8ebe8be9c23b42b43ea7a15a1361e440a225f49e8e94c5b105998621a1926b96a21a32a21c7096d0cf1662ec4c4c745c6193317e568c5033c8723c1ec9b17e76aae05faaeb697d0d717e5a85a81369896a07b2d47d3250d444a908f10e17d30cbf0b542c27a8b85680f25c8e14f4b55d45ec5a95912255ced3542c44fc5f5572fc2d46745f93abaa220ad2fa8897517d17d2fd572c25649e96e7282ea3140bf33664aeab6864afa395172b42fced0b6b3617e2cabf84b81e59d2b41bf6659b5b57545cd50be979314324508b90af314ed0ed193266b68ce8baada618bf8910dabe9792b4336de86f5931ab5fc57858aeabe8bf8bfb62d68cd99334e55d6d2d4e904d85786496e56864afe14655cbfb2e2fedd85693a2fd7d30a05a8e51f57d0ad0c517e15e5686ec9b17e1bb1b4ad66d7d6c431467575274c3062b2e35c5b59f0b697d23daf0be96a0f66286495ab785997e998468cc8578a93156d0970ad0af5b4793542b4e51bb2d40c56ec598c917e5a85f9ca3322d4548dd8bf394ad5f51744545)))
(k 8 13 0x28e0bc96a65575032abbaeab685b9d61aa67876b0a89aa61c662c16abab4616acaaae2225e4798cb9fa0c316a3ccc3aa6b287685f82b4e30e915a5fa2e28a76b16ab854cfd5653117f2f60e11aa5ab5e5fc5faf62da65417e67a2e1c676b1630d5717b51c1af62d575953d0ab8ddafe6b95315361cd18d08e533da317f2cc274ba8e52fc2da5f8d993b35cc0a7e19e37ac084858735d5362c5fc4fd8b13b05dd7555d8b68ce3187074aeaa998b2f65bd130ef3265dcb78b7a760b34ed7f13b55cbd986085aae61c1533ad9f62cd70f9316b78b79662de8983ad530c59d6316bbaae5f8ab9de99838d0b26615716aba9211ca17e4fcfd2de0bf55cbfaeec5833c2d4e355d7b45d61))
(br 190
(k 9 19 0xddaee9c874afe8993b5e55d2da5240c39332f4ab1d6c98c9a7662c1af38d5d15d51c3ad130cf62c2fd335dc1af38d3b5ed611a3067b4664cdd8ba9392c28989d89b35d473165fd630718cf8e49175d58b2f60c11665f8e34cd490999af23c5eccf17b2fc2ba3762fd3365cb19ae26664cef0d724205d9825f8394bf2ea67a2e16a6f4d0b2a35e0eb35d9f1de24260a66c5862d95060a16166c5a2e5757f58401f4d71c65a982ca818267b168ba7aab8568b11722d41ca30c998ccabaa28a296a8885bc911724c4b69825842d430c64816ae49c23254908b9c26559906ece117e8b85fa6615a64a8a1865e9fa4c43e8951c21926b8d30b13145f96a332332649fa13a2c45a9ca1862e407d26c1b4d7324698bf2d42a42fcb51627284e9991b1332588bf315454442c23e8569331d65ed9507e96a9894717260816ad7b7a18ad48bfb1626c9b2dc518cd8f92b47185b9ae2fcb50ad2ba7e8718d72ba2fe56982ca82cc67b5e18a2b460afe10e5fa2e17f6ecdf99b32e35c17e5a85fb7a58c8bb5e674c306fd9b2fccb8568de97ed7a66abaea187362bf81e4c91423142d42d4c52745e5990d317f362362d78cd9a65a85a93a16f1222bcb533234c724488cab324e98a13a2cc34c66cc317edd82ccb55fce55146ec2759b5743147298288a261822dc2d4618608708c145d5708596a394b75d53d0de97b07d6546556f09eb5e2fcb7b621a951c65460aaebf9a32d427c6297b0d886b9c29e87d07d182ab96a1821829e97a8b8ab8718bf2c21bd585573041af3822e4c155cad0af05d5570c56c5bb157304c3afe342b78bf2765aaba0e12b4336b78c2afe2fcc98718324b72b45fdbb654b5057b62352bf8bf9ab1a6568bfb323155d0b50c315ac9af2a2869d7918645c2e44896a16a57431d17086b765d4c30af11e60afe1861922b42b4c7182dd82cc9b2d46548b8b50ad305971896156f09132a778305172fcfd3a55b)
(br 137
(k 8 16 0xb6aba28e2f608f5bc1264d95e5a847b4e5dca38b799f66cb504591e2bc599933940fa5ab62172564b69826aab61462de748c90385af2d45bce95245bd7954d7502fc65d0d5d55b2c613a63c2ac51ade1163ac5d4aeab65faa62c6067aea2bcb556cb682b56d2f2ae8575bb30a458eb51d110c11661cd16a0d57359f0c30e928c3626a48f2d5751a96146a57956c55a8e564b1afe1d658cc58e58305b133e3ac4f4b5266d39771a72fe7295d56c30c0d096acf91e2bc2cccf99333d5b0c99aa0c12f5ab19e558eb51c5fc694ba95d56d7b17b05a95b35c304d567c618c595b2fc1566a8ad33d535842fe58c3265fdab585472f62c22fc5eccf54c2dc315bf18969c2d4518b70695a772ca9851b3630c8f67c186f18b5376352d3851b262da2da568bf284cf0594bd96a35e99b4e30ccd95e12228c3a63a66ac8f67cc30c570cd38b29790ac9aa868d49895742b2d397a5a86185f9362bc354a366d7f56d39)
(br 119
(k 6 12 0x9b65c5d82fe9fabac594715904997917e9cb36cf8565793f48b0ed28c67c274579fa33e5d4e50cf272518ba982618146cf9425fcdd869cddb3e5d5cd19f3255d56c90933)
(br 173
(br 156
(k 7 10 0x17918a18a6182d4d526cc4af25842d56d2ca284d75b4d78d791e6742d5790fd0911725a9ae1461ae16a628628b55b5a71795fd9f2fd7f1463142da5a91e23cb514228cd719b2fc14647851afe1865faf616d67c2fdaf4cd750bdaba1955757f0d496aba8435a50b91c25aaf215eb69d233e2fe618619fa5ec9985f86794664c3f57f195175584b68cf8e0afe17a619b96150d2d559)
(br 126
(k 9 15 0x2553f33c6a8c91862dc2457f17aac86186a8c92fe9f9622de0d55653f15933ca30ac9924fce90e116a35461a7a1225fc5641bd7f3241d2648488ba9922b27496e2ea352649592f53f0912b20bcb26749925fc192cb946192564bd2bc6193634e1aa2e450a7a2de69d5905c8c969ce903589ebe627add874b3e16aac8324e93522f5751bc5647485aa7a57afe1592bc5d53f2fe27ecf84584496a74857826ce92d4b78c34f4b71751823a43a4c9142ba9614fc4fc7489fab2bc819474aea584585792bc324678cdaf2cf8c48e10b572c2d4af18633d6f03f5fca335c35c9e825c9530c5885e9460a335c694509867486f4b55642ea2eabf93d35c26c9e97f3545fc9d8a130caf0e6aa632a664c4a7a0a135ce90c35656f0a109d35c5e8c10b73540c36ed475e59f06517a6a4438a9ab228c5882cc8b4f45953b33c8f047aba35abc9610a108f224bd89896aba9591cb0a11a94f4ba88b66c4f5bf0b330cacafe0f199b28d170c49aaa486aa161ca61b760d554cb705891624422c6245e95d45cd70b917527a525312b25a8ba8b92ba6a467cd4922564d569c3a4ac8b9324bf)
(k 8 17 0x6495a5197b1d63142f5331aa3b416d3249b0c935c5e86253d161047b3eaca1a6b8b71162cc5f89e95323daf0b10e16c44497a1722ccd31475b4d51590fa4c42cd0b3042cc2cc518d518a23c5ca1a2fd110b705e27c2bc9897e0bf28d970af136bf8d78d397e28ebf8d617f26c5b8be12a26c4349eafe25c0da25d0d1120b69e9466b8519332fe5988693d19f51c1aa8693d5fc0d76553d3125651709554c8f3a4b50b690d16a8889995a21a2b47696d17a5b9523522d4d08354a317b27a67cc116ab08488c119913d624d55fc2ea2dc478c497969c28d612d435d9f0d52c22d491195312bf85aaf674839a5f9aa19f734569821662b49d1970b758465cb091e2cc56818cb92625f96a88aba0b54f416a4399f17f11e5ed3d2b22fcd50599622b42742f2d695a574bf444e5)))
(k 8 12 0x3043f4e927a07eaea9f92127ab095d0fd047956b197b5645253b28e34e444d99775bc5aaba9fac24ecb2867ac61210c14cc6a55d0c08b92d4cf133325610e91fa352baaf2a98d78e92ca5b4b782d5535843f563524614a48ac8728fd52498ac60fd584b29594fd7f2fc16f2b29d8c48bca621d6b0aa6cb8a493114932e5f9853764f442d6113b6bd631cb21630a5253b1495bc9f9475fc65427eb7aba594a485842feae96a9eac619e0d496a9f8ba8d496acf8d4aba1b916acf8e68c90cf2d433d5d6bd215855362cd7)))))))
(br 105
(br 190
(k 9 16 0x2fce93460f55b51351416569c1e633274a6233cbbb3ea2ae65856b01a973cbf5dc62cd09de18b1d2909636bd5d4eca485cc728d88cf0b519e8f88f98e9c9750cf23e2d69e865ae690ac62d663c48467b460675811cab5a26cf8b598f5cc4ec65b5e19e304ef0c316a8fac227219e3bcd58cb19f5ad6118347d5d51c2dc30ce90e92d46a4d8a2213d6c4cc8d896ab580d895a748cb1c6988b91c25aaea1c616a748ef3042d4244e911f18232c18a488ad3a54705b9a73a46596b31d5d07182bcc908d1722fcc305c9869e8c3ada7496a30e2d4c316e64ce90459deb5831674b52ae83242e4c33a5751c6568c39ea16a65a420b70ad42c2164ecb508f96aa3b261471ec3696f0c8b76bb85bcad05795aa3b26618568ef05dcb542c568c32fc19b42cad30ab7ad674812216e5a89f2b40da5a98a7481e4ad13a778569c215a2fc67833c9913aae8898b117e3a433cc52d409d3bcc516f35c13a3a4ad23c64c9b17e619ca88a8aad8dd8468bd0ad0ad3a42b4c517ea282b460cc5514216c88568bf60ce56a42b4e156c9e827659aee0b347d0b0bba761c63d50b33c2165685d4954344e98213d62c33d733e415a598b68c93042b4cf1c609f3166091f3cc2eead8cf3845843a55b3e4b505699e1ae5bc8f88f99e2fd731de17e4445d42fce52b425ce9182ad986ca82e63bd934f430c7c8cf08f17e728a297517eb78648568e90ad304c30c333c3d44e8e5264ef56d6b0c119333e5dcc593e1ca5f8708bf33c0ad42ccf38d1710b1662ea67823ec1b9a1de5d59b1cd6846643a5c13142fd8b0859d218b3a4568bd485a956c0e96857310b67cc78d29bd3526847cb161f2c183a4ddaee60cc58e156d6157557)
(br 90
(br 121
(k 6 9 0x1da5b49e8b0aba60ade27a63c4f4d715d5bc7c93e16b57427a6bac29f88599e11a4d982649472ae538af0cda7e6149f0619164fcb70b6aaec9842c9533d1f)
(br 116
(k 9 16 0xcb51c5e4a38cb07b64c654c9837a1660cbc96e306c383d986ad8ad8c35741daa295b32642c7c95e1866b8a70d71965baea21654c7cb1a15b42c2dd535756f065a8e5ac5b95363c3547c8ad95d15d1aa2ba7cad610e65a160a108b224264f95acc3066c71b5eaba2e08b56ca284486855d24531048ada7c8489825b97e10b19b4c46097755c15e61b2615e30c6395302eab197964c58d6d2bc10626ced2da63a8e3d82a655c8942c4c4bb1531ec5144e4255750c1aea449da1955d50d05787b4e420d452eab68272ca8f6139654895755b08b09542cc12dd1f0bf1530e10568e16bd5b5d4b196115351415a8889cb06ae8adad65b823e20cb756c6596b51c32c1752bae5996b096b45d3f0858a62ea694418b697eb584f57515363454c67d6b5142dc2dd6b5753106b945122b583c96e23e29ce14fc12245c648c3262458c99362b617eb599342cc116b0b597e26d5b3e428a5747c8e127eb59662ba2d6b683364590b2b660b4218322cb588f976306ada620d2a625391f64c304ad898976bb8b30bf3e5571470475ac5bc488ae9c259864cb7a8e34ea993616d56c8594715d15356d6f27e6b85d96f1471769f8ee36e0bcaea09b3b59356d472ee1365755319342d1f1ec9f)
(k 8 13 0xf632c35c1392e47b33c5f98215e216584d72dc0a11ec5f9722dc4d8af35433d571130c599e38c5983da3e6a8254ad55c0a12f5752ba888ae8ad0be2c29e85755b0b112a8f8f6050ad68985094e47ccf1112d69896e7083556d03296d18a9c96b2aeae9f22ba19151d5b2b20af51ccb09b1962dd530cf21a62c33cc113f0ac90e678bb043982ad97e2a65385f93f32d6b0bf18b2dc1865f93609b56c9f022c9f304a70bf14e67856c9f1592ea6086197e33c56c3d8952dd1f043a2e2fccb55c3145d4aca1a56cc713e2ac15a44986254ac8cf0c1ab6564b70b72fd1f4e4ed0b91661ae8886aa72226658234d52fc35c47cbf2dc6342dccb1cd1114c4bd0acaae4e4ed0419392dc6a86a95e2642e4ac9315d55d19433c30c5b888a265d5312f214717eba95747c5995a1322b48898a04f95aab82fccb5ac4c842d8b16b4c4b70cf0af2ccd54f4e5)))
(br 162
(k 9 14 0xce88893a0e93ccba88f8c319b3246189f29d310c333d5701923caea74ab6568a9867aae15b3a47995730cc50cdaae19b19b28eb6aae2ea4e41d2b6aae11f2b46b96e64d5b30da30ad0bb9de15a564bab3ead815ab2b3e63d131110c52b479830c284bf14e569d21922b4f517733e1d244c8b15b27e30cbf3556d0e905694ecf8c7a26c6ad627227e33610b3a57567430c679654e4262ce9e65acad5e4186569111c63e4484564c51f2798488324ad1b442cb72b42b4c308895a648f21924283248b0792dc6292a748e10ef18a3cc9d05dc61aae8f93f0578c50bf306e6b326a55b3542ee3142ee5b95acc847d5760cd498f1572d6b89790d52d61c62dd111994e48d3955d057ab60d554c51c51ce935e3559b64c3844fb063225b88f86a8ef51c2dd5319ed3ab632d7503168994209f44cc51966a856cd52fc2b64f93f0af3bc5f9d2b580f25657547cf304d85682b59b3a53147c5b41a930d835d430d9156c7c8cf55c23e2a43a46a5752f2644ad07791f1ec2bcc331415e315990c35d4d297ead8cf4e4ed)
(br 144
(k 8 12 0x2d60c129cbb8bb97e3365ddaf1832d664cbb9de1a32ba0ed685953043b5930c332a3b57747d570af13e186778655615d412ec9b3615e3bccb19b55c4f56b51c2f47683b51f55d5903e5af2fc575770e915d3040a15d4654c5aae609da8faa62d63a43a4d70d755c1962dced30e5746195e1872da74861af2306ae85d4d2b061ea3a4508f2284d55d5a951c6a4ba95d15d2ea6196d55c5d5533b51f0e916b16e4c97905bb0eae81223223695a0da6a9d26182dcc30bc8e927c3a4b7196b59da5f8bc86098a0c164cd515a2c464822ccf8c55ac2d65747b5dc68c28415c8b0c515a4fad6352c1aae618c386a5755ac1d2ba8c13b40ad30da95e5473bd5b)
(br 99
(k 8 12 0x3247c832cbd384254f31da0bd2843e427a2b8af284d50bd6942627998a0d53842dced1e61427c93aae86196b16b3cc186568bd5e44f51716b2b2768284ad1c65e8ad21abc855862a1632ca71470cb55c86ad61ae38c74a2e08715326c790e9324ac9daba869561064aa6ba8285533cc2f4baad62166842849b2b61da2f4cb55c13e5098aae98215d33a4e88f9da2b6868b691f0c9ad6ac85accdada3b5472a6186326564bc97515276ab6c8855cad08bb3a5e49d0ad96d0b75651f2ea768c19752b286860d5b5747915910b47c8686196b0c35755b28539)
(k 9 15 0x2d64453f0ba9caa98ba9520e91daa9a722bab2963046a221521da6489d5d5490e11613cc6748f83c9a53a46751139422e3b47b326302798585812b2b59820b09a7304888f62622ca9f8e13cc3e4da98134a6a56b5742ea18674a92222ae8a96346d1531e65ac7c8ed0e90f313f3a47c9aa33e3a4c50b596b2b4b73a47c8ed0d517a2dd110ad18a7991a13d27eb5889a225086a8f31d24f476b4aae82e8ad1da4f4604b5b72352b5aba27eb0965153604ac91a2d6c885e99d16b4f47688896b575a518b15d085b4aad96b584574e915d2a656ca4a222b65ad9367c27e5ad5d1115258d3946442fce91dead9652a661874ad6186ac9170e932223eac9533b44fc3a55b57454d8d4e4910e10e145c718568b73b438476ad63e433ac196b0ce8da768ceab222e336624d09da65464d6b4f433c4e8b59aa162324ad17a43443445c4f88bb424d9da23e3bc5e8ed30d75304434435910618ef6ecc688b8ed32a5ad915b4c18868bb8ed32a8fab29c86755b3360bf674564322568bd5d53119e8b82dd9131a2b26348d0c305891ac695aca8674c6ae2262baad617e30c32c9f19e42c13ecf8ef0ad16e67ad69e81865b97e4f45dd593b4e5694649831760ad29cc12ee3e40c927ab58cfa16538b333c0e935d9f56c62daf02859b2a630d310cd93e2cda10e556c27cf90b333d6f0b593e0d51967198345c7c83e5832a65acb718633cbf050aee778679cb0b71d2bb8c185dd8332a61ab60c93cc324b719ec58628e918356c2dd7702dd772c4e542d1f57557))))))
(br 144
(k 9 14 0x3a428e27ce911f354156639de5982c2c997d2e2ca85c432635cfd585951a529466cd396b5b5570ae8aeb2a8f8b097ea99593042c6b08c11570c35acef0b6aae32aa295d15d09b61cb1885860976abac27487e97f2ae62c5656b3b57706189f23e35c1964e98a30e5ea8e574ac827c2eaae97eb082fd6161c27ced0d497e27c5bad6a99d61363e8d49962fed499662aea39a196d2ae218a6745fccb564b686196b2fc2f65154721633642ca997e7180cb6a5750af514ed1750c38ddb06ba86097555cd530c27c6186185987b1824fb3a0a293e13a304c3674cb5acef1571fa51c354e32a66b8a996b0b71532f5610ed3041dea39fa7582b467460d7535ab09725dd9932254cc187457533ab5ada1535b55d0eaada6745cae20da5b57d17d1831a35f57509b1de3eaea54dad35a45ca9877ad6ba8ba8a992e2bd876745f43b59d5c42c6ab8b5aea2d56d187575a90182215576656d1912faba94a1865d413e629c916d6746757d5ac64cb58779a32da6442fd6b5d4579da575453a55b)
(br 162
(k 8 15 0x798c99d20ad33d570579d2b58d396b2fc6bc2c4d7196075af25d46656b2fcfd15738c6a8ce9932d60b535c15a5a93e2bc3f5791792fcb5aea08910a5f8ad664e956c0fa2b5952660fa5f4ce8ad5ac2a6a493a2d64cd6d0ef17e306ba8ccb323bc748bf6743a57d0fd13ad4ad60cf2d6be96a13e9981d25a8fa17d3ac5f93a2b59556c72427cce8d6adacc9815751109f92a33a5185fd5d0ceaba3c8ac96a74856caeafe6a81d2a9b3a56427e748eb2feae828cae8e90e130d9d0c30c32dcbf8ed6455b1771a91993b42bc2ccb728e32267af2adb4e7e85f47e90b56c6ab2618356c8583f4c33ac33c68c629860ad11261b9a1d627c568bb9aa13a62aba316322ad8519d676b32aba3e1ae19333ced0234a933c5d4bf13e7580fa4f9d633c6ba2217f17f51d5b2d62eaa9831c790792d40f2ad9da4f851d5b2d6579d205f8af5d499ab62b63b56b35513)
(br 126
(k 9 14 0x4d833ca71963bd7708f9d6598598ef56c22c56cef43467477b2623e0b356c51cab8b347c659d615605f57755d6b33c5844357551c61850aa67796215b17a6593f60cad8c319e19e3d9ae29c2b66b9533d42a66b9e62923ccd5067aa62b6a493f3b447cad84faa652447d3f3aca30b0a7e54c33c5b8ba9861862dc6b86048b5855315b05b916b0a7e2b22f2a9861ac255d493ac54c5853f2926a85acab17733c2bcc33bc2ae13eb58c347c26d53159524ed2fc3045e4baa8e0ba8b75e4b5aa69f89f85bb52ae8c9830ceb182435992c65f4baaae21a2ee60993564654d288517707d3ac6953f78464cbb90b3461f42d645d3f13f1d6a384fc8b54cb91771d619629d3f385c905bc4fa1651c326a38fa54d952b260ac216235a2c5170cb16ebb8ae97530c30cbe9710c1af26b59919d2f26a57551c5e4ae9611915d417e5b8ba986ceaa60b79ae3787f12e2ea5f8af42d5b0858b1986528529d62fa34a5f4a556c31acc97d5dc64c3ad7534aac8734dcaea564c1524e9)
(br 174
(k 8 11 0x3b4778664c13a4758989e613a39a608bb8eb62c62ac23026644ea2235e16aad875982ba80cab06ccab623e759312743ac4e8cc9950748eb42da956c6a4c0a62ba87d62cad2eaca8b5724cf9755b46bc62d1f604734c09754c432a8f8e317b2f46aab223e316989da60aae1aa58406b96a75a2216a798c0ad6c18758d50c12d62c56105b9d6385110b596a79b3e0ccad6608d6b520f0b525a8e1584e90cb1da3cc708c099f30431e54d6134a1d63cd791976a4b55d53f)
(k 9 22 0xd52c63061d6a9ac21963067997f1615ac3ad111aaa3886ab217767cc895955c6ec45c86ac22a6b69830b69c658a7e292177584a39c613f1deb096b54c4ccb58bf085b3e22e5f9c6ab89f9e617d2da2f54716d54c2c25a98355ceb05eb3aac85648f9462d65651316b0eb306ab9592fced305810c30a12b64c51306795a19e28ccb16b09530cb34342a66597a08595a55ccf17e4fc4fca997a2f2529c616e2f45ac32cbd384ab9ae14716b54c5ad5716b32cbd3ac33c7593f3cc17ead8f33b427c5793e26c3d95331c56cbf26221413e61ada0c32b47d10d25452829c0fa5895b2ae8b95a28e999c632a266719ae15727c859650cf1aea997a2f6798d515b1330caac2a39534342acb595b31c1952dab5a1aab9de1460c75e4b68adaf6605470cdab6a485197b54c54c5b55b55c33aadab2768cb87784f9965956b1812625649910b4cc769d6608216c897f0d72fed488b97d5bd5b16b16d30d3110b6bc5ac3ac71a1667842c27d93262748ca84f8e16b4654d4afaad8d509b0c68c0afa8596d5bceb19e0eb19e3e96d2fa798c98cf38c60cad9daa4872472db90eb6a56d35a3b456d0d15733d5917d0872ae5ecb583d8d6afead82bd0d17a659d23266a8d79e617f56c4346bd5b32ced0d69da6782c4cf38c5bc6b4cf3ad470d72de065a26c68ed7641dabc8bc9d61963b4ab8f333daf05b4d71c643474b3e6bc5e43b474b2a61d6f56d530c1b5a1d66b43a4b158445d9b161354b58748b131ab19650cb19e1d26b8e354d3f2d575)))))))))))))))
(vacT 154))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c hl hr h0 e129 e131 e154 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
