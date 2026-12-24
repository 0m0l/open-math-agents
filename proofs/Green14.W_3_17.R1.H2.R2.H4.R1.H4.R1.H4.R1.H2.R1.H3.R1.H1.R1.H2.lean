import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, true), (154, false), (178, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(vacF 131)
(brp 156
(brp 154
(vacF 154)
(brp 178
(up (br 118
(br 103
(br 121
(br 96
(k 7 11 0x15f0b596f574afb162a657d79093314cc95d16a5eca2b82458c51e40f22d49f07a96a3148b2442863155d23406955cc52a4b909b04596a214a709313610a224972f429c29d9d2a42d47a9722be659fe036922122428368852a4a70790d214e664ae9220d221ca9314c7)
(k 9 20 0x8f0b9326c58c9af21732be4998a0a712a16e4891611e5184784794e31435a5385393e22246c9f959254791ad12a4496a27e31414e1fe4d9164fc890489368d97a2362be478cb8498f223c2be47a220fa604bd07918a3494e23633aba89b98a23c3c9365483e8c509127c3322346291608d6644f9222f25a8b207a88f11a458c52455d0972f40d224c791062861167a88d92608359c62a7e5a822d8b035b16d7841ace106ae88f1575e49725457c3064597562daf2cec797307916c3021e5af5e418a3ca6e1412223c87d17a26e126628d253822c950c51e49b1431264781269bace9f9525c9d60b521426cc58c594e2d45f4c598a152bca3610e242164f517a1162be4d854c1bd7d26d8b16a19754ca30f529c9104487d2f4c30b52dc10e1a862d5f1f4a90af82896a488499524a84a95d0932a417d1bc910488923497a6291e6982142884d27e46c9502e8be2444fc3d8a709323cf51e41a64a8208c31751a63484a92253859c691f4a9057c62d753d40de6995f2543d48324446ca72f425453869029c931a4478872a4152368fa06f2a44fc1a4549732ce21cd31ac28c4582a46b34c8f08f0de28c4994e14e3c81ed111265a82ba7a94627e5d4bd0932d41a4a720c913143148d8b583ea3623c0f621d670fa9f95208f1ec4585f13f13f25c6b09f97a0fa49859d3f3d4538de2ea4fc832441a40d2539260ab95d3144a9265481ac479265b8f25c98e3162f417a44834c5a9224f8224f525c5b91e11e1f446857c9f0af85527c46b322c8154790970f218b1e43493e7a88d5741793bcc595725c2ea4b9225e9721221127794617a23c0c72aede85eb423e88f2e4a900b62e89127cb905744d1ea5c88911a2148b1462a42a4c30be8fa17346c910d318b46c890892e4bd26c1e431c6d0b926c574a303e9721a49f14308f34c3c8ab8b6047a7e55dab1410c58d623c695742e54324ca9314cd))
(br 115
(k 9 15 0x6998a4dc2a4c705498a5a850cbc8fa31cb90e50ab2d424c628b913609116a5c88b17e4f82f8c1afa2aec988b18905f90245aa6549d60fa08b10a4d8a997550cad9364883e97513d57ca92f41793d575091152a297d2be5a82ee7a96a0f52d4912ac1563c8be9220beaea3e83ad4315448952629a64785a82249317aa98c505ec9f1e4b91566581226985e8e51f5af0e54c4a1850d892a44dc5caf226e31c20d631450834dc6395f3945154316b1562d6639a6df8bd96b0ddb1aa98ce8bcb5e65c69d73262d585cdaf157674bcaee1522b22057550d7d0559771f44d8b98be9452eaa182f57954ceb0a91ca5a8204674912acc715904789f31ca9863aae3e85483eaeaa28cc8bd3d418e23c62ab62a6ce9432440c71ac7926cd364c0a2af23c826cf51221f4d30ba85d49b314796648109b2a50f2b4244a28c304f8ab2ee2b454a8a4785a83c95a2ac628568a195648856a8abe865c55ab21061eabc9736255302448f08b30c629565e53708f09f08f2a4d31862ac4185495a638165cf0ef1862a441aee17d30cc72e4c1)
(br 135
(k 9 17 0x1524dc2acb504a96a2ac1f4a920429c5498e143126548ab0bb0932a45592a31c50cba97a0b59525389517e16b20cc734cb708118e2dc50c5b95662854810a4082193ea9826d8b50c418ab18308154ca197630c7915315f14515318eb5906b382a4408ae57c7d0b5902a1837a2148154c2a440a8a57d7914302156b0d25389f51431a408c713ea982a56b06b54c63936c582b95612231a4098a6986e46b579050c85143244eb0692ec21427c79143244d3704810810e09023c8488e09023498e10a176102699225eaea5685e8dd12a1c12b406910e4095a3c82acb5224488dd08133431c205431c11223e97aba8ba8ba8f2628a185488151463863af22ae31d5316f19b55cbb8245c12b43e8cd2044a82b8c72a45ead62ea634c98cdb022f26b5af54d8b16b2b66284a8c52acd307d15b31412a40af22225482b5452ae54d8b664a307a8bd26c13e4d8f509310a5495606d2ac7a8690892f45485590a53850cbd15f2a4ad0a316a1365e8850850d31a41a4a316b2f4ad05194e3024d95263850cab314c1)
(br 127
(k 9 16 0x338c9aa61060c613f2c6489065697611e46c41823d5364c9b09b50c23c305591970c6b16d786bc815e431cc154c306d788350ca30728bb23c5e4395672b42244d8ad30420d4313d2865e45f94661831cab16756cc58254b50bb18e3acad60c0c1b7ece95a16a3046693d0830cd23d5b2ac16a5ec63a82c5ac606093608f6bca915f03dace10647b5e569760cd31eaf8c78c7b16d7823c56aea9b9d6a98558b519a136608830bd16a1bceb50c58c3e831d630c754d8b18b1af54c8f26250c2c647853a866694642850c282bb8691125182185922c8f02f49113f254a303c93f28cad31c0daa183794609728ca715a2a64d9820b725420c47ac60c758cad0cd28c60823d3709b17528daf2bea99767a85f4c7ac62fa0b74f58357cc9847aa6182bd8478ceac6cb8afa621cf1d6e7b5e46c6bd93146a98cb851b5e63831d635ec236a9abebc831ad799b11e176ca9af3523348f73cc9aa65ec2ec6bd5357c2d415a2fd635ec31d5f5058b08f32e32e33a242bc8c769d632a626e65c4785d97969c17973c5b976d782dce7976af98d60c5e45d447b5ec9ab60b50ab63410a7595a0a76e4c117ec982a460ceb6e413f60ceb6342b4bb2dc1725b98eb383780de5a9ca2e4548c49452f626c4698228c29c5c99a55866906a19261565dc14e5f89b15a1431fcab2be2be5e98217229c15f24c8109322cb50812b457cc13ac58c4d8af8bd2b4bb19d0c15e43054328ccb)
(br 117
(br 169
(k 9 16 0x6bcaf91e608bb1021221e4c501b48f24c429521461462b8c7a365e82049118210227c7904285b104a92b435eb3867567382568cb0af91e5cc9b860c8f6bd8f35e3d4e6862afa5cc9bb7a4583824095a18a62cab91e69832cc5062996b398b66463d1b0d4b5e1673d459cc539ae08e8b3abab1a19b314e68c49836bc4857d069b7ec587a98b57c9b823640bce10ad386ac699952041bc3c98adfaf2f28204a717a07929c4d98a15231657c635932ea408215792ea9b857c8135e3160f2c6a6eb395a3041793049309f06f304f517a18a6597232e1835cd8f0a7193356cbaf28d8c49cd2f2167316af85d58b734734b3a6e4884dd750ad18366c5fb160ad5e55f15f3359504099a2546a4e1ace0a91a4af91662856824d754dc2ea2181bc936acab8499672ed790a916a458bc9961722d456834cb5254f56bc8f73c0b915f29c9305398a2d42d4d33d40f2ba91b1a65491e11e4284d8a71721725484dca9314c10850d32f418ac99753120f623c55cd359cf52b4c7)
(k 9 15 0x70d6733a4dd8d17b16f1a66bc5f567635430930d9967186a1b1ab98514c5ace186b78498514cb30d730cb95924c61a6ee78a1863d730a74fd1b167182106a187295a1464195a2ec5f9022a431e8dae6a28ce862b5e18ab3823daf18d3326a54162c46c7aae6b78c585b18b2867a97913615b5e4c58adb862cea08515796bc624cc8a1af2b9b9e0c527eb38c587a906a18d7ab61a54fc5dae6c697205393f5cc1ac4db5e498d78c559c8f10a2ce56973167304ad847a7e4198ec1865cb39e317d35e20db334c62ca30830e51823d8cb27e28d730bf023cc7664c59452de418c5945146d78514d390646d7360c29ccb93f06ed6f31ebe9450e562cb990614523c32c47ade2ea5cb5e14e136e59a6a18478b797d4445e84797e2fab384b9962fa5157307b4dcc35dc62c64cbb9832f61974dd7356411e342b386398a26e5cab218e5dd8b5bc31c64cc5ade4dcbc9735041ea34c23d97196b784c465b2eb997917b0bcaead7acea2865cd33060c760d670c51462dd734fc5dc314c72ea1262e48f31a5e42ce314c719523cbcb321ea35eb39790bcb5e47a8a15a23c5ba6ead8408c70c318959c2de69b2e0d365cccb0218e23d8b74c31c478478c598e69b662de56c5bd6764c62c47946abb3617946c46cb70a716e6386398b2fa16e18eb397d24c3d449a7a126ad83788d9cf24d7909318c8f08d8ad1a7306479262f470ccb30c6346cc5dcd3ab62ae29c47b16638e1ade2f262d1b34c30456862c14e3ca6e2ec932dc314314a913e254182499362b419a19a306d49269f94e8d88d8458bd2e4cb5cd5f))
(br 119
(k 9 17 0x23cad16328630c4442445ac893d42422d45922c42956156574a195728abe95305c976156458c34dc30c244bb06f28c2ee418d23721462a6c99362c664d770cc2ee3783f9562d60dea9976122418be0891b45a88522c8f30415a5d85d8fa16b4dc478568c1152a993609b4dc4798615226c608852ac674675932c65cca18b58ab62c326a19af33abeb7213730c478a712e26c2d64d90614320c4dcc32e65d82148317d30cab5dce505490a2ee5bc5bc5156b64c64c64d7919362c62aa617a2d654c54d8b124bd2442f4c107d07d54c0d2a9922548214c1515a90cdade4583360debb9532a5af11218b2b465c624734b5aaec585d47d17766d432f49106911116b1245dc69244c55f48f048a86332ab8a1b1a3165e411e488a350d7d04d95a16a478568249464884389b2142b4ba952a28488c697d62c5f4c6aea08f244b50913155320428a3e81ea519120be4088501bc409ea2d64291e4896a0f55d4c10f51360de488850fa204ad0f5314ab34c12e16a2f41a4a707d0d2549a62a60bd5acd326c26c314ceb1a498244bd0c51a4c323c2ec5a87d2141ac1eabb91217a4d8c59af33635ea9862afa4794666823cab832ef1b5e2fa55946b18c597964c56cbc8bcaae62cd306997a55cc3056ca31065e59305d5a7386ad96f08b2bac597934c23cab97930d9b0b199b19b4fca332619758c728d311611660b4eb9858cb99561564982a460af2618408b9906314548ae98215255946048a82574abb164c42aec598a18aad8a28ac98ab997934d6b0f516f03d4bd1a4548c51026982a579316b19461372fab18d396f5d4152bc8d7b162f262d7d34c8f0568d20915f4bd09b214c154cc7)
(k 7 12 0x16a48a224a8b52141ad732451b16b11b5dcb1946a188d8ccae6156beab21222ac5195d2042e6acade14e59d570a718a085634ab85d44c58d204910c68be4d95a15660826d5728d5319716b62c2b2b7ae632e6bcb9aa658c35ec586bd8b26c62ca755c6bcabaf26384989e90a3742dc2dcdd1f4418bf0a30a93049b0831795d42442048359c126e09a517731ecc840af231e2fabc9a51a58b2b545)))))))
(br 110
(br 96
(k 9 15 0x8515f1a504f90a9e9d913d7047d83d2ac90ace8b206392242827c418b27ab160b262b321ea3e26d5811817443fc56cab6e434adc95b2a637256ca99564f86046931c18ead8cb98b1312fa4d96b54c7db522a63cc7f83fcb10799fe4dc9f09f31c22479956b382355907fb4a235453ec091565a9315990890e730c2ac8713217b32c54ca19ce173194a99d628a7d873a1e30d672a63ec59d4319b34a146c393765c2fd8b044986ad9fe4f8b98ad9732ac2ad5308728c39cc331dc11b42447d8698eb1f61d69f95f22c2ac459ce1ce3acbf02ac61ace56c5d54333a62c62ca322cff1c13520f33d4ab1433fc5ec62d451a53167f95f1675f4670eb1f61f62fe7fa863149b19d2a630c2dcff0c33cd3727c1ac1ac910ff59c136559f62ce4c87589109139cc531d5d0850853ac7f87995323610e2fcff09b93e63831c7f8dabe8d21f6738dc8758870b794e798ab0f32867f90a0ff2fa6045590e9d8558730fb31c1e6b39fe3b87d9cea28798ff026ceb1e6368ff27c5b8990e72acf52a42b21d64cace21e3aad49cd1cd5647ab120da2c61c48516316262c38b7a0e71b431e58dcd2143ac2e6c7963755bd624624639320e21ceb197b6b5310ae9ea265a11ad0694c454c991530850d669b16c086f43fd810eb6a58b048b526f4c0ace06d245431cd2ce3b26e59d5641897546d4c57d06387f9d6ba89f906264236758619fe0c33fc910eb54c3fd0f0ff2a663ace15334c7590f075aa67fb1614e17b3cc7593e0912ace70ac956244224e73fc1867fa1ea1826436b121c531744bd)
(k 9 17 0x15f0519524284396f03cade5b854a7e2c6af85195f27c6182fe569222b622c10d632642b454854afe3c8568b7056c7d2ac994fce707a83c90a4a8c188d9562c65aca313654ca9041a3623616b1c4b19864883e9313165197a7f98e1450c531ce715218e51a1e05398e4c854cbf1764a8d4862da91f44dd5909f8fa27eac931264bd07f9964f86594e458a309f0bf13e588a72647f13e1325f8971128d88b27e5389f98126225cb113f2365197a13e12e1ce2fc8b2c4c30bd2ec2a64c98e1e62a65198a3681065e95331c31ca7019d8f3fc638baa6e3028d9862ea15a6397648830c5b95a09f28654ccb2c418e46d8d314e082be6589f316588658c70b71dcc50c30c331495664790871320c09164dcbd2364fca70990bd2be63cf33143d41f48718a51846c7d0f34dc4dc9f97e5b81465d4795141e5532ec2641e55323627e5b84d906639527582dc991562a622c4f887827cb1575451e42a6428518b710a8d92a09f2b4634ae9320b59325b89f1564298e0972542a646c9513f22ca71450b12ac9f0b109929c2c44d8bb27c43c4f98aae821495055932ae98e488b58b5aa62ac16f2acf304f98e8b92212e2142dd3f46c0ad1464898e8797a10f2645d8bf2a609954c9f16b03e89f2645fa8a0992f421c8531d170a2a2e31d1b0a293e79829ceb0f50ee10a1dc1767ab5edca8a0ee46d6b16f2b65ac5dcb58ee6396e16e31cab2a4d3))
(br 105
(br 117
(k 9 17 0xa73146590e2fc32c9f1570f318d4ec50d8f0f32be186bfaee5387393b2862eeb3849abe18d57cbb8af9775fc50d8f29dab0ab9ce2fe9d8f30a75dd9705384098a5394350d97314a921c12aa196e32612a5bafe9d89f0e7b16af85484a85395227cb518a798348628ee61ade4783585bccb18b55c2ced991e2de5b823d7f18131ac589fae64986659b04f99669db356d5f0a72be618ab95f09f27e37669c5fdc357d5b39c16724d5f1675bc106b78b3abe6286295f23c1eab784f95f1265a94e7998e31627eb389fae61e6c785cca71e60a73165bade31e286bf83b91e61aee2f25ccbf82dd3f0cd5fc3357929c2f2bf827c5bb6647ab62e6b3abe8d84c8b718626c1261e653ace1861322b4609ce4ed7f15b2763cc5b9522ee3cc2ea264b509b2a42a44095a73b5e478618bc8bea860f3186538539ea2b5671975cd8f1792eead93e15a1771365a8ad0b12a423cc139c2a4c3023ca92b4b70d09732ae9d94e87815247823ca929cf304796e132568bb9931c12ced094e9d8cd9730c088f3ccc7b164f82b47730d6f06b11e30c56c2657f0dab42b38204995e53b2fd4519b2e608f56c18abcace0a776473ae6af8af9672fc23c5f8930f309323d5f6bc2867384793e10218a4794ec786289f65cb78b39791790c559d8f17d65c5e4c7b5e57d5710f053aceaf8a1853af22f2cb86595f59c9f1672fdbf18111e31c0e7abe479bf29c930d591e2ce17d55caf9811bf59c7915f6b43aeaf91e53853b2e31e57c9b27c604bf62d53)
(br 152
(k 8 13 0x1dec98bfb1a17f23cb382fe738f323c2d4e758cb58d8aee35ac69dea185aabebe855861a862e68b96b04f902ab87051757c3aaaca16b78b396b04cafe65c62ac6634694bf98b302af88b95f15942cb5ade35e5fc13e53b1631657d6f0f32d6cb96755c0c539cc6afe2fcaf8bc96b2ee30cef56cc70b3b7e5e461d0b1ced3885b1630261ccb0e723c58cc70c712129cf318155d5f08118e2ae31c4ba2e3cc73b5e13e157196b399745c63ade18b2f2cd85195731616a6057d0e6afac68c565c5f44f8cbb526756f0dfb2616a18e2d5935e42f2c998d62cb7b5e31a362314c6b2e5e4c5b0e77aa618d08323c6596a1ea4c8c584f8e76fc635672b40a35ac224b53bc1025a97e5e4bb97f6846857d0f5634cd0b526437abc826b4a608ad4845dcb38c5b5e0b59a161ccd18b304ef0609de162305170ad39d7f6b42d42d47391e16a5b85f8e709362cad0ad1ce3bcb139545)
(br 159
(k 7 15 0x1730b72d639d5b2ce32e5acbb869caf8b71ceadb5e05f6ccd7a162dc8f1cebf8afae61a142c366bf82b50b58cc9aea57c39d731a75dd9d0872fe5cc4f8b9abe7d869c69d935d4b597f2ee5ccc51990f33ed6731c1672dc6391e0871435dc5dc7d2acb5821c8f4ecef051a7618e799f611e2ec5b8bf0bf21c62a16b7861d6717331cbb855ad62b618eb3abe11e5b82d49329d1b)
(br 96
(k 9 17 0x17ec589f2f23163985e46293e65c4993617626c26c7792e2863d4e70732fdaf0e721e21e5f8628653bd5b0c588d3bc45c77b5e1861dd7f15d5bc2fe2c80d48529c5f8ad27c26c21c908fb2643426b49950c242136ae932bc8bc8c7979179664591671f6909060592c44c81acef21c2fcb715d0993d42f2bb8d24fb163285f84195a54a8a1322b46581ac9926c214a70a30779365a85e877a427a8cc9210893d454a8a17a2169095a19a3d4cc85dcf548426cbd03ba8656a1eba81de90854a1e2d4f509b56421c4f99a6295621e2445e887952122ab8a296a12228a1ced78d7a1614539d871af57c6bd6f7946f1211ce0ee1de55877b5ea284f8c3276156b58e724427c24ce715356cb5062d7f244af85ab5e858488ccab621427c29c4f9220be276c58c319a558b219a54a1ee789d84eca9514b3862d0b55c62c54a8628655ce71430a91453bc5e95762d6b1450e761c5156b56db9043c6f4ec2f4778c521c0875ad0f2a634ead95630c54c9f15b57c24c4f9f64d8428bd0c51563025e96717d2de3ba1e28a2f4e710f17629cb793e0992ac2ad8b16b2f2574a1afa13e20cba855b16a29debb91e13e19345d7f07a96ab78d4abe0de1364f83b98a23caf92215d152bfa8a8d8bf8ef55d8b2c6316af8abb3a316b982448f5bc1ac65c2ae48b16478a2ae62ae2e6acb3abb8429f617d28abbaf20a73ccbb95317757d6709117f5645757731423c194cb18a1622d44783588f2b491042c4997a478b51533142f4ad3d42be49936d78629672e651465c65cbc96743c5fad608f56423c875bc11e8585389b2641ea26ca931426cbd55c35e43d8b04db5ebcaa6c987784d8f510f13e56af20875e4bf0e710b21c498c316e478a9ace2ea136ccabe091664c088b08759cc556cc7)
(k 8 16 0x39c4f418e79b16af85bc4794616f2458d17d4845bcc757459cb7ab214e0bca164797f08f62d7d05db16b7aae047b1e1522c4ef5e42b45f8e508f17e668cb85fbb254b1627632ec9afe22e2fd6751422e42d6b32e5bd7d30c4f9de39c33ab79e62ba5bc5bc9965c0c33bd6f69c2b4b3b3208708743d3b16e16a79b162fa2bac5a164783324896f08f1ea2dd8b57405a9deb79ea0589de23c4fade29c9150c5ac5d44cafa2ea264b52deac9561975fcb795f46c34ab38cc8b3952d085a8e5264152d0b160cb2d4618484ad04396a4c8ee2164089f06195a728618b705f96eb585b97523c0c591e3e96e2b4f532e548618f50a913e5b99ae0a8a4486294514527c21c49865869cc739c2453b2ac2f2c3aa615a18e54851962a29de13e5f861863aa6af8335af1a757d0b05ba1e3bc2dcb589f2fe0ad674ef2ac43c778634ef21eceaa6087b5e6242ea77b0ea9856856a1619ad085a932a28c3abe4791246d5b)))))
(br 101
(br 117
(k 8 12 0x1ca11b29c73a86186b385888114659d5309731e2ae619432fabf9ce0bfb2673b5e0c339d5323c50cbb8c304b9863cc5f473a86332abb1e0bb5cc7389754c9f0204a75cc10e2ce4c98e116479e60973cd530a711e6185cc40aa618208763d733cc674b393166c50d7727d6f030c9316c9f14e79ace56c5e45e5af54d9b070d6f50c674d79792eead8c68c99260bd1dc9f0e18ee6bcad59c831972b665daf54c6bd8f2fe186bd977060b2ea19ce7f83fcb79862fe5cd3b1735dc3fc5bd3b64c56cb996f0c335eb3aa65f8ba96e39c931ce6384f976cc84f8ad9268d8d5afa176b791b27c4784488b3fc23cb52e62e6be96f30c2e48d85398e17a27cc370c18a17ecaae6126d78538655792fd9b1730eb9752e6bc94ec7824daf59d530b907931c9e83fc6394ebc8bcb761ab5e48f1ab0936fc31c478c529d673cd5f)
(br 152
(k 8 13 0x5f4ff15f1ce28ab99162a6b18d685e4a2a1657cadb0e11e458b595b30e5bc5e5533bc54d633340e764cb3b5e5cc42c5f4b99af39c39d5f58c35abf8d79fe57c7931c5145ed8966cc78cdb0261c2fe63d456945f459ce0885b026a5450bfa8a3fca9946d68c998e368c98da55855ab2264af8778a30b157cabaa62be6382d48f0369de558c72beb78214388af9125a8bc9672b6559fe5e8be8be97f66c56c5f55964c5f58f079ace5cc2be7fab6c486f4da8d21a51a57d1322fac4af217f31c5597d2de3fd9d484c117f2be186193352409a139d450850bf0c3af27795f26c57cc754c50c5a8b95bce5)
(k 9 16 0x19d0c319a47879ace106395430479ca1caa196a0cb96aa1a3611e19aa194618e1ce42c8d8b1906bc8859461ce618bc9e619b5bd970e728a46d7f0c759c9713d2d663cbfa8a58c2fcbeaae0c755d5f5e455cbf98a18a1322e5595cc0caa2829cff61cb795d2b255c9f18e57cf30c75cd670ef0218b38fe558e71467f82c4ff0cb97f66c9f05fca727cab09f39c2acef059da51b58f5143bc7fadea18b785ac3bd532ac5ac21655aa631eb997b16439d575e45ccb7863a4254cc50c39593fc8b9532fe1e6c7879adeb38514e72de06d17a559fea1b2617d58ca285f5635e42ac63ae60c72e553087172a18af9e60638e754c798a190e0b922cdfa763f88b8875bc5cc7395314345cbb3bc08f55c2f4a35fc55c1765faa657d7942c1260b12b249b26b3826c588daa9847ac60558da514932de1ce2ac7f50c2ac116428b10b52f46392607f50c5d93617a56aea0bb2cea9abe1635fca19467fb5e1635fc7789f6647295d2c617e6bd5715757d790c31575e59d15717d5fcc505f89f515730519452fa7788d97a65c6fc9f0d29fe66cb994e13e5d86bcab5bd430bd0c327c3fcf318eb3aee608a28b91453941cea28b185e5455cd3b060979514669860e6242514e514528c5a9567785d4c385e54530461cb509b0479365a9ca7795f54c3045cce72fe182a9820ce72a65f8a993e57cc723609f126588468635672f2588893346342acbd99a5c8a99632b418e49836af223c46c892d42f261daf0ad162b197617a58c618684d299b5e454c49b5e0f524d671b467438215a5eb5ebc8498c359d7512116a31d5f304ff0d78c118e5f97f0c3aa631d5f42d5b)))
(br 112
(k 8 14 0x2f25f82a65d91e6683bc2fc77b324586bd0b58c132779ca46cc70b588b2ec55818a5dca316ecc98e8781b45a8ad2fc5b85a8b7172639fe0cd3bc59c08b58cc991e8581b4c528c146629de6386286697e7da7e18a2c428c28cc9a1657d3f0a99de08b42cd496ab189f9fe0bf3ec314162d688123cef3342ec18b2be498a2ae610ab197e7d8588b730c08b23cc319a77823cef31ce54c415d0931461463c92a5b98a07d23c1e44583c9026286296a024cff1e4cd11e4dcb70518f25c84789f18a5d94e2e63fc2f24faa62dc2dc7f8628d78c523d5f0c1abe54ca724cc702e46296ebf831e9b96e4785487d12a4dc469ca3157f29c5fc4193e03b96ec78c794e1064383ba6e14e62ade0a966423c5691687846c9b96e11e5a8538ce0d256abe6189b95f040a7628c16e428395794ec2f15b2be2db0613b1cc318a364c2ed73019c9f0a90da20462caf8816647291e1164c8a35e49baa616e4ed3f2fceb)
(br 114
(k 9 15 0xb90ab2fc16e5384997e0b92dc156ce9824d9f603c8896743e94e2a64d85392e14e478214a712623c18357c7926cb704daa65f9d60931625d9de2b624cff2de5dcb59061fe182499560419561064dab673847a1605895a7f87d9771825b87f8ad9362b6af93f39c3fc3fc9b0ff08f57c5393f3ac932160e757c4c8af9365b9d62ac8b8af86655f56c6753f42c67456857c9b0fa5b9fe39b0617f39c9f846cbf9d61d65babe45c57cb59f615b39c2ad6b3bc13657cc142d7306093f2ee778b715745c0ad2145b97610a304ab3fc12e4c46095a23c1029893632e60c1ec9897626cb939c5dc3ec2f48f1729f85fc9b0b90d2569828582be4d8ff3045f8ef08f4fc98926b18ad8e715b3fc55c5f8c99fe1ec57c930b1126479d615b57d0b03e9de4c4b7956a998e112112558a29571592aece877a7a31ca70fb08911ace9362e455afa478b922423cbf0c157c2b255d9d0a28b9305430692b2ce91216ad48cd23cef17f0b957c9723612e8585659d08950c1822ce5691215a304224b523c770c108911ea197a2f2674973fd770b72fe0fa1169e8951792b46646395311ece9de1163bcbf047abe8584a85e4b523c1ec478b72b42b45148f1f41125ec4912118eccb3a18e10657cad59cff56c2dc1572fc8b54c54cef08f156b781b4778ad2c4d0a8a15f1727397331c26c5b8b1077342b78ab96f31c31d5f3ec27a5889508933a608b397218723cbd05887711e26c8b0b395b5eda515b2eec3847858ace5dd5f2b42b4254b10c72e424c971825b9fe9885884dce70bf9ce2dc3b83baee7f87f88b2de638ad9570ff5dcb384dd752cebf96f23c60498abe568bb8c70c726e3798f05896e0ee224ad0933045e9fe0f22a45e8439824456f0890ad24c5babe1264794e1771dc224a709339c638970930772544b96e1ce1745dc4a8ee0ee5a91e5c85dcad0952dc2b48f0b715a5c839c8b16e4446548f2c4bf3acc3)
(br 102
(k 9 18 0x2c618223cb90478c12e5530b928c1465c9062a628ca707d17a50c1945e8933045dc9730c12e116608458a1af628d3f15f4c42e4989360fe6281ea5492e22c25d310a91164491e5b806b3042f5312e417a5c9125b898857c9b96e6093616e6284d9564f9e61460b91e4f32c60ba8c1abe3822be54972b38afb3a152b9859cc69730a96646d1732de59cb39525cc5a8cbb5236aba629e629c1e6628a714685a7e1e64fd310a31fe43c47ab66385d8428b1956608a3035946bb820456c8b0c54fca331c28c479865f823cbb14e2e62de1fcab8a322c21444a425b84d8ab1460da4997e09b674a905598e28c50ca70a32fd3f0d68bf11e458a927ec982dc60a8a06094e3b95608f224bf05197e408b908531d313ec1620f6a99761874c49315326c4c49f13129c2c69881b462b0ea9869c4fb0e5ac6397756ca30ff4fc32e5cd3f3cc2c44d8a70a99732ec2fc479464f98211e047aeece91208f1a150c6530432e56d8718e0c39623b8bd23c17a32982989867782d4930a927c3042be7996f306548932dc51827c791825d823c24cf306b11e4f87d2a450caf9e613ec595b2f2126b9b320c59ea48aba2be16c4b97a1371f4a92dc3eca30ff13e304204a32ecb90b98bd57c8787985055f15f5cd8319711ea993e09f54c5b98e4d85c8499432dc1fe8db2e14313b20c618ca60857dad16e2be2dc1ed536646383e8afaf211ace8afb5a30630caf953286e093e1ea33a50cb71533043e9523c827d531862dcbb03f90f65c674c58cba865e4ff0b92eca30a195254c4986d09331c43c43cc314320caf93e4784f85cd5f26e4987f94650d3f29c23c08f1b4af98b54c5193e1462a6479fe326438518a92dc14623c8930cbf08702a53b2a65391e3cc1162e53b2a651854c8f0b11830a913f5755f24cf331c6186197e0329260fa4784d9370b23c91627e1e4c72dc54c21cbb0f62fc81314eb)
(k 9 13 0x15b09b8f62a64b9312ec332ad93f2a41221dc4f8a92e456c4385a9725584c88b10e176488549729b8558911622e55330426c5f8ad04fc8b17a5b8bf2a615a2a4c34dc09b2645faa6408a9856d5322c56cae8a9a421b4c323c0b5264bb16e5c9d60afb06759730eb5fcc9860c8f17f0629d647b5243c69cbfb26ad84983e8a991e478eb3265a9364988f12e2b63d9312e45fc5b8bf91e08f56d0f3141d6408c3054ab615f20ceb186cc95a3c87f97f16e2fe478bb85b9fe11eaf84788f6a5770d3aee5b97d5fc9710b0ff332adb261221025c8b505aa426285595316e132be97a98ac61a754cb58a996365cad2c624c2d41ecad30c24cb198a11e5ad5356c56c5bae609b3fc778b995b2fd930b10f52d4568a998a75916d499d1a75ecb598131217ebb82a4b718a16edf95d2d64185c8c524d5b60c18ad486296ebf85589317e20c2b57f64c33660c2e5af2dcbf8ccad664d734fc18a5e58311e18a18a399560ab28a5599964d5b03d9d6c190617a569161164c89f0912ac41aa611e17a2a4ad17e2e50b05c8e6172419f616a2e42a42c4871322442d423cb11527582655d1525c98a1725f9260e21312f4ad1722a4c3304c7))))))))
(br 110
(br 181
(br 127
(br 197
(k 6 12 0x335b35a4608a30ab31c48966152304244cd05195e2dcd93cc6f4cc97d386c18574cc9ad505630c7584634518cd9b215628c7bb8643d430f702f5872fca31370f761cb496631d53)
(br 179
(k 9 16 0x22ccf08b17e668c11ee386638cb9162a4624c71ee304b31c350cab0599067d8609991bd22ca987b8c12cccb03c8e52362ba63cc118f22dbd30c0cf63c831f619937a3dc72a8259b262a4668b63ec3ec8311615229c43c8b10f304cb0e51063642a4cb2ac32c32c8b156678458c99565f8a998331c664c3898b1219a3953734a02acc779c6c90f1c43946ca6ede98609115d31c64d453040da538c746c5145f4c731a548cb9991970b760d872fa668508c99876c464dc319334abd8c397d514e51b11b129c61d8d13730e2fc8b28a7b966db81fdc303fb86608ac9b10cf514e505158f70cf71c331c16e6391b0b11b2728cd18928a608458e508b334564c16f4c30bd8b714532cc10a91663364599a3647ba861971450f55ece194e608574c161c3051b05398233ca91970a933ccd0b7045922599ee79828a559fd6f45858d64da101ee9b8bd6ccb31f617d34a2f6cd8f9956a198732c32c2accf166418574c6ba61a10ad74d7b1d322d451452ba61c515b36f42f6cd99937a2f6d298d31e2cd430a1a1e574bd8a1b1ac49862fa0e69b86f5372ac4dc6096637ac387d93f0d51825988d986d2b0618231a37aa2b3618266c3eccd5ec65c514f72ac1eea2b0e798419bd0833cc10aa299630e598cb9f61ad214dea82c995e0c150c668ad95331c36a282e097d664638ee9c1394214a90d49a12a4685c16f54507048b30c30cbd43c3b6e09b93b26f46e5a963575)
(k 9 16 0x665590c3514a98ba97b33254cc39452fee085581cc61cc6916e08d930c65ab630e354635a115e342cc8de98d2a6e0b0a28a334ad85155b3042f6728c399ac28cb98531c2b42fc60d371a161cc699a0e7244c715918e30e394d2999514c158469c6cd7730e9b8da5e8cb2baa29693044dc514c12bc26e678c12a456c2a4e731c6f4ad99acb86dc6cd5d6a45746685495d3dd8d1b769c7a5a115b0af385ad5fc244244c70912bc30c1b4e11422c4cd0950ba0de3695215d56466982c2bca0a3334608514c114228a7285099a30e1bc459521a75143e8694c719a61922ad861d974f42a46643358d28415d334c6b3248b0a1826d414e3427bb66a28a295ebfb82598558d518602bca3254c3364668c1031cab58c5bcb70b19562dca304299a0d529cc715e5982b24489b3942bcb30af254c35fc2c65483f9661522ccaf0b328c30cbd9ca18628cd90a914263828c564b3574c085ec8d334c16140c35ecc699a28c6c8ac8c9a8a6085698eb09f60af65cad8618de9975645fd450c356c186adaea608ad82bc60ad230c518d6aea5f4a9b2e638cb8a2b0e30ead9ca988618b70cb186b78a30254c30e73362dcab1ac5995e182182d28b31ca538578a360c2bc739ee18226c6184c57b1b228c704cd0af14622cc12ac196ed822ccb1367b85d4ab28cbdb3615e17b394c33ec39c5782a4514af28ccf08b14661a1ecb8505990cd5f4665a558543)))
(br 135
(k 8 15 0x5d88b0b72a545063d1716e579aa2b66385b861c4a8c145c4c4a196e3d4d50a70f962c4c4995fc64ca72865b84c85f8c795e6a8c786f2c43265396e8b84a88b16e16e5490ea2856c5d86a94e438bf54c21c62cb731cd30364254af3e4d303f9964586a97a31cc30a315219c0b756cc722c2ceac8c72bc56c56d375d4284658a30284a33e4af0af2a40f9162518b72bc15ca922c1525198e0519f2e0aeaa28b387c8a918ea29a609baf61ac9511a21ca295e6185146595e458564a195e3d408b284f9137254368c75143e57508b56ca304895a28c2bc952ec2b43d495062da5254850a711615e7c82f97a14369422c539ea31495244d3354cf09b0c109b5d4c71612bc5fc65d43031d7515e3eae61a75d5531825d82bd9718230656cc70988c765cbb22c15ebf845b2e06b31cc130ce7)
(br 123
(br 162
(k 8 13 0xf307d2cc6584d9a61422dc8b19716659cab09908b5cc61cbbace34ec185585b96654d8b04ab162ccd32fc59c59c730cf2cca18f32bc28c2bc5599e0cf50cbb0af2dc65cb388b34c34c2dc69ace54cbf6fc07f2acab15e39c679a916e5085994eb98334609661665b85995e2a61565ccb333c166578a73cc69ace1462cc6646646d1f23944dccb91667b16c785b8cb05cce51cc5195e16ea1815cb711a21c5882ba369822dcab0bb2bcb30990b360cb997e34d7f026ee5b52352c78798b331e575a162c34d970b33ec1a6c5867b2ea183862dcb30b334d8b19750c2dd7f7056f)
(k 9 17 0x9b8c298b5bc6f57f1372c219ead8ab4fc0bb59cc58678cca7e5990a1371aa2ad3f0d51462cc5599ed281f4cf334910d28b3b1e598bf96e10e658bfb7e16628c5b8d2ac29f863d372ce678fe2b222eb382acb30b3694990a3314c597e36a6a4166c2869d635fcb983e8628fb2ac254e128c5cd675740e159c851a9394d28cd584614df8ae99e5bc1fc0c5132558feb3b1ea98a9a86d88a985393732e5fcab19956c2ba9b85f8ad9594dd9915b46c614b999713733cb7aa65f4b09662b215e709e654c598f208b3841bcac8f2518349522a619e2fca306f2ec1ccb32442b24dc5bd536145757f1a9342adbca1e679432d532c2668264e10990a754c91199335c13140cf575bf030e488cd54dcf2fcb797f62c11a668a9054d1737e559221560911ea6a91667854c598fec782ad592bcbf8cc879a6e5853f59c27e326559661a64a8a93ec15e254d52de2de4fd6150d8d02fc6787a8b199ab785fb4eae95b2b25583f85599e1325faa60bf0bf54cab0c528c0fe55966166798558c594667a6e0c2936ac8774e698b6047d1b11f6d48615b124466ac26c830a6a55d166b78fb0c798a33c5bcbf54c17e5582fc6a56f2ac6797f5758b0a998a18aae862b8219ead8ae9f617ac5a3609b2c4518790e10c79622b479286458234bd30416e2ec7903caba50caf1824a86954305ea86e08c29a53149135569))
(br 121
(k 8 12 0x8b2acc11520c31432c2514ab304a719a32646c0de0de1fcab2ccc11522860dec58c534d6f0b083645f62d6f0871370a190e3f85f5bcc10baa6e16f2cc5f334b70bd1522cc33457422ccd4dcb783b8d9584364a90d91461fcc12dc584b79a69f8c388da7e6a4cca8a6f466b1e28a62cc79b2316157304d50ab5f48db2e2e650cbe91b28a5847f04386f0549a6c783798f3654518719763c438244a2b1e699aa060ace34d4546ca70a1364ab8d319a1a63ece0a8ac587d9661561a6c5a861a661c7db0a14561c61d8d19ab0ade578598665732cea2865d1b2a41fc30ca107f26c2cca30a12a5370a314e2543be4884a89b2bc464629461b30af2549129c22cb13545485785792a2dc254b10af2a54534c166a286f5452de5782dd374fc514d3364cf)
(br 125
(k 9 16 0x304e765c304b70e714631d8305b90e14221cc72ec2ec30c59982186638428b31b26994e0cd1825b85598e0a73044c9862c60e62ac639430c758ce5176304e71fc364558c10a30729865b8b18c12ac3947386096eb091b1fd8f06f05d8fa26e146b182f9666696e0c1152514b718f16e379a617f2c25b8b19561566698e1a614e608d90378b731e50ca71fc20c3046c8c69323f97531cc35bc26e5148d98631c28c186b1a6e46c1864c98e14634c8d90e06f28c7385190e55b2e0c10ad254c30852acbb16e31a34a34a51a8a1868d86095d58d830c315928628cab0d2b02156d4ac262c6f51b63c326282b18d2a8655828cc71764385ec59d9956439431d592ac565612363323e42641b22b86b1c46092a17b1c4c39ca09939487514c317d28a50c564564265453945498217f3956139c5648d85198e11ab08f388d51434a638d2a8a6082fe72956585432ddbf0a31bf2b2b19431a928a565876a57f32e12aa18e218560d37099306598cb9bf58cc30c38d314658cc34ec58c62cb19560a32ad5963c326638d345c28acb8728bb0a331c59b0634c2bad8ac61caa18de2c228a575831b158c58cd30a950cc996eb795e0a30bfadeb19731b328615eb18872ec5995613231418e35982156354bb0c12cce71611732ac2ccc729d3f)
(k 9 16 0x1c11ca575450b3614af2c25fc2ae57820c2f95ea2b162fe65cc75bc694a286c96606f1972bcb32622ae07cb36685c15158b5bca7145059846acea286a8ab50c50c1f2489aa5395e1765b8c5833653b1615ecba8ab7b1e1aa2a6354bb2c25fc638bf85db16a297e09135415d244ab9aa364951df31c8c8428cd1222bc6c9562ce69c2b45b9671c42ba4a857aced28eb8cca86584cb85b8d559d8f514cf02b2cbade5785fcdf862ab659c6f03e8bf8d6c58c507a8d6b395e558234af30c1b259961061cf559cc595b6fc1ea57b1e5b8364b72fc9515a3145bb162ac628bd58c59c3caea17a15d65d630618f258d992845d42dd451932ac5d45994631c62d6333432e6397318a62c284669668d81ea638b32444a8c597d2c246cbd0b31aa1aa5e8c72141462dc569eaa29a609119aa09590cb95d0f52bab39a6a28ae94531caf11b0b706f28cc728a334a914518b46c5082ad37137156cb98558c5145996105ba8a5758b2bc2dd67364284604ac9b226259db10ad11a32eae8cb51415a32d455ece533d1307f19e28a28a59b0e2b613255a7e28a28a599612bc27e3986a95e15e1cd450a18a1b2e3f98307f6fc2657f27e116116988992fcab1960b32bc22d8f30cc102bca12dc24463d311312bab185594231ea98bf8af30cc10bf85f4bd1525793f3054303057f1cc6a9665d8899450e619e2ed531591b22bc33d450c32fc4dd3f2cc0e69b8ac867899514b303e87f27e2265794255b8215656432e5798f2fea2a8631e2ea604d0a8a55d3139422c2a445845985284ab28a15b18667857b0a17d65d3118adf86182845487b116598830ad1426199eef8628991665f8598b99132bc28a57b060fe16660caf30c15e2cca1132728ae93115d315635fc1a73325594211626c4c98a0876a44c8d69a73526655b16164c5584c88b304314b72cd3f31ce7))))))
(br 125
(br 127
(k 9 18 0x448ac8ee1a41a4b112e728a104aa366c8254d92bc1b24a946618d51610798a18fe0dab48c09b25786053f2cc690b485d4eb5fc2dd7b07f2bd431469882dce50e53644a8bdaba0b39d65ed5d6842bd690bd95e51858cb78c2af6aeb9a34a5f4604c2b9a2ce5bcbf8b1b0a60d5d0c328c575691b45757556433ac1997073af61935ec9f12a5f54365da530e09f29c694c315608a254b759c15d27c4ab4abf96f16f3022fa2842345089559cc314339c26cba85195e5b8e21a75eccb9870c35fcc1a6e14e4ec1b43face59a8a608588519660fe2ac4ec4387f2c45085083f8a92ba5889f91a1525bd8513f2ccaf3cc166608b10852241624595e0c62c6518ee0772342cc9704296620ca71e42bc3b9525b8c783b91a25c2b25995e0972cca11461425658530ccd06c858c9f9b2518b70c313e6086cb0a4a85b85986a94e26c58c73306608a3214668514514512c6564790b32c63495a3062de30c59d835649f8a098558c60c61abe5085988709f9062ccab13e2c627ca32a4c7)
(br 172
(k 8 15 0x668c15ecb389f0a358c6a818261aae9bb1e2f616e65d9317b60c615630be97b50c18655b0631d6718316339c2e65ece71e660d6117b0dabd9826342ecd914631cab19314339c59d3b13b5cc7982acc118e2ec59b06a2b5e0c15f450cc6b32c79372bc2645b8698c127c3065d9ce2ba3e47298609b30a608b19ee28a7295618330c58ce74dc1a67c89f1cab0830cc113b34cd50b99ce18545c65d5d58c58d8313e638518c6ac21832dc2ec618c139d450c31ce9b85b8575b339c60d9b31caf5fc2ac2ec6a8c998e14330abd99330415a5d857982bf9ce0ab5fd3b4fc33a70d3705199d34e5d85dafe182c08628ae8c570c5798117f15e5d96ec18c9827c5798330c5b8d33262cd451930b75ccb19560a11972bcab0bb60c60c9f0c095e6198e8b834c9f09f15e61869d732fe64c5996e58413e2bc72986558698c13553b028a6093e63caf16609f304579861825b82ba6098618f604af364284cd3cd6f)
(k 9 16 0x639ce32e6182ad974ec30d8302651715618273863b063ccaf6bc09b50caf13ec7831981306af89d98f1e62860c329c5d8c71432ad171e618231e2b4c318e738fe1521526098f0c318f3054327c50c2ccf34fc30c605611aa1aa302be94e1824f8c757c5d050daf061ace18e2edaf5146fd572bc50c13273a8a1d150d830ab4ed7f0598d35149d8ab0c71ca276609863cd6f0c718260430c4f976af86a830d375fc30c57a3628c15eaf9e62ac2ac2acc30a3355430d555d8f17b0993843cd370b10af3851b0d30f76ccd50bfabe6382a4bb1c23cc9d95627ac086ccd515698839c63aae608c5850dbf5ec276d78f359c30c156608609869dade14345c9dafea2b423784dd4111b50c55c60c60cab1e6b3af658c3f860855976a28359a615651b5e0a350c50cbb63c71c50ca29811452ed6714358d1b060b7e2bac198e0c363d372bc0698f318e57acedf93727c50c5186989b0e71ab4edd134a27659a8a27655d8b0a29cab08b18a2b069b87b8c135458c55cc11752c65d98ebf94561cd38d0a7666c18e62b0658cc29371cadc8ab1d116c514b30b335428c6aac631c60d3770c14158c5153760cbb1d30950bb2ad4113755d8f066aba15ea186a8cd4edad1371c3514634c5b0658d815bc46c1768d8c198e4d860cc598e46c30272ac2e986385fd6330c30c638b36cc31d830cd3cd3757cb7)))
(br 160
(br 127
(k 9 19 0x61c4fcaf81f4cd61c3357b674cb9e617b674bfb26054996bf8678cb0bf19e518c767563033c7285b9b2b18c72ac1b22a5630b18fa669463ac16227c5499a79b160cd57cb189530c33c6386c8a932c2ad751d635ac5855b0a15e1972a4cb0578cf2a422cb11566684f83e89f99a548b112a5b9e60a71e64884f912254588369372b46a986b381ce45830c65916758a292e28cb10530f63cc15a75a3628c578f72442b4ae9850f60cb146468e206658b0a714c62d85574311a135261c6a5ad16731614d990f332e62c59cc595632ec387bafee08c3b0a0d2615611b49113f2ce62c4fd6113f614b133465c70cc9ace06396eb3a7e32e29d7f1a7366c28679c362c739525985984895628c13e66819a6792259b862bc2c4568a722c22ccb0970cf0cf2ac912cc674a30a71ee4f99a0ab33433cad122254af17f30dad06599a548368b10b333a668a93ac57462ca90cd2bace98d3641b22c4668ab32c0ab2cccd09536466c558cd2a4cf03688b33457986cb87b8d939c334e550c5dc1772f6a18bb9e6ccace19731eb3aea2cec397f3160a92fe515a1316e687382eaa1b82cb8e1b16c686cd7f3262feb185ecf3326b38668c731ac5b5209b9662bc5599a1643dcb1827ccb166196558a31973cccd2a45ec5dc2accd0f32a59933c514d916727e6386c8c72559d17b1aa1e664cbdb32c286a46d0b399a318674d92547398530ca1)
(br 136
(k 7 11 0x58cc70a18aca6e728d50710a121465cc19326747a98d35a368c9b3257436660d3f6149131ce70d523631cd306696e2fe2dcaf96731c2dd8b0c75bceb05099a2be5985786cade18527e2decb93e1425799a5586658d0cf16e3655f4dcf3)
(br 91
(k 8 15 0x60c44c44c9934c798e7028cf918f25428d631665083e97a10e514b18439664c9ee1370a28e65993213e7085847f2b25e8a13ac26460cb307d1372c6509ce1a6332b182ac994dc4a9c2638b48f70d319e8d8739763ac9b87389f8e76a4c718b286428a144c3f93f1763ea362543284a89f9136cc2cc579ce63859cf72ace105d85799e6989b8b399e898e7514a91a115d6743e8c2b1a0c726e2ce5e8fa285bd18b2c21322a5c10a113711362ca91bd59da115d0e72ce54b3aa284c844aba7a9b21a93dc59cbf82ed7316f2ccf75140fa4fca915a2c4584a293228a183514afb52509d6166166306664c7ae62c2342a28c75fc7d2867387b84c8c739c18e4c9d6365593941c43e4891131f41c4b30e51132ccb10cf0cf44ca902496630c5bcaf83f8a34fc459e60d915e898f32a5370518496741d6ce9121126c89f952089634bd8d961c33c5da8a8d84fc33d132a4ab11331ccd)
(k 9 16 0x2be8b8eb07f16727cf70c30c35146a9ce1d6152698759ca061ade8d9370ab0ab5dccf6f41467b9aa1ce6388d8d33548d8ab17c3dd3732e143156439377943ac578e716f30e7b87b8d933c3548d976e88558b79ee2fc618cb98b33c73ac61ce6392222e4ec316e1ade3dc638eb17b33c6182cd7b2ee30ce717b3cd450eb1a6156678509760799a6489aa1ce639ea2c628a46c306519633dc1467b858d1346ca195667863499091354a183dcab28c62c33d675142bc67a36698679860bf96630d371aa7384f9d6c78de2fe2ac32e4ca8a2c6132728a284c9ca578bb1aa738b78ab1b228a73996064cb360c2babfac67387398663832c2ccd539ccf05098e2ee58cb996734c0ab31d6339d1314516f176618a29ce0c339c5fa6e18339cc73ac5142cc51a6e13f0b32fc9918a2f4ab1830bb51438651956508a285096f2c6559962d20d3244a1b1a2cea28489426a9ee2de2143dc3acbd25c2de7b946142264af06789b97a32e629ee1eeb792227e5bcd3055a7e33c6356f1426c82cd371861863149f06293e4fcab0a12bccd3cd59))))
(br 139
(br 127
(k 8 16 0x19d58cc195305fac65b863c5d4a114358c548d90b1b16c78a732ea18c7ace668af0a29ca364832aca999e32658ca998e1830851421fc50cab33c568b733428ac991b2865785f8134bf2b412e569870a12ac514d790a6683689109750cbd0cd2dcf704892e12ea28ac9561533dcbf3046bc22c2dca10c99562845b9822bd6f2ee18b54d5f17f58cc72cc59c608b78b3060ace6155964caf865c770c76bc2cd852c2a98d797b3360cf1eed79772fe5eca904fb3a668579b221e6086795602197b29c4fa1e1527b8d91563340c62cd0f1062acbb95ecba86658b3983072ace5fc61c61d6f2ee6043048d865adecbba610646cdd96f2fe65d8351467474d9717f2fa1c36ecc18b76956756465c1666058546c334cb54c26c2eeb396174d5f05ec53b1ece829d9d5dc2f63c8bd8d6b0663d0f0dd8c655ace0fe2ea0f6bda1e21e45883156cb85d460a1e66d7f50c156cb8972fe1425658558cc3)
(k 9 18 0xb08a1a8a578cd1520d9394394658ab16ea2830d431452ecd523667844c6185bac654cab99e6386a94514e26450cc78254791a130e34a63d45244d50d523654c5582bd970d0966b78d294ea293237857817ea992231aab85f8a71532cd45145156579320af25462862d8d34a514514af244d519abe81f5430b10c98d6326539325f56730e63c59d9b2fe16633d8b2a45fd4351415ea299a15e286548992acb70955640952bc428489626a8ab9450632bc4293214e2ec67b1e14529d3b06795e1672bc910a715d2bc2fc599224c8539852b42b4cd0991972b42646f2a57d08502d92a2b4d52362de63819e4a8f20a72544c90a12a214678c78ca54a8a5b8a98c709914e2cc910c2aa6668ad4440fa63829c5dcbfaba4ca8a2b42644292aac9c20992b22dcc707d2ac1a454c638fa0af2655936415e564ad18f26415e67857932be85385797638664d6f31e2ce6796ea29ca698305450c13540d550cbb0c717731ea2966378354af0ad1aa54cbb09939450c54d311610b3514730509666a98228a15e2ec5fc7f143514c12ac64cc19731532e6af96331d7d0d92a61b22b5451560ab5fc2acaf0a132c2ac4c95a728ab8ad0c2b7eb18b1afe32cc704f857843a863f8bb2aca98c7050976398cb0879762863f98617f2ec558c198e59982ac8bf8c98679570bb5fd632be6386099950c6a843d8533a166b985db5e57ccbaa6889ce0c151435467a8658c19b17f70d4559c2cc74459a8ab78a2b065cc183515af09b5fd432c65b8bf82bd6760cae81aad78d7a8a57825450a8a1426a99e34a2cd7f50c1a660d452e6b78b4ac61850bb46c34d935bc2445986f33c65aa6be867869ace19e59b1e3065bc5fcb7819eb3b265fc33d6f2c655b8616f1a658cc99566c8c99635a419750d772de1672cc2ed4360cbfa8a16632615632d976e4c2832cab33d53564f7))
(br 174
(br 127
(br 97
(k 7 11 0x2b6ce96702f4910c1254b30c117a9b8a365c19acb9672fea185192a394c39633645655926eb3b3a5fccba8a156a18a288d2ccc10c111266827d970af14628660b4a1822bd370af286b18368c10eb2f457c770a298257966488c60af162389632fe19a2bc29cbf8af17b2dd674dc19621e57af65fd4313e234728ee31c4dccd0cd1a93046919611a2445fd372bcb31e40910ea5998250ce7)
(k 9 17 0x54c9d98328c28c54ccf1532fc28c8362c28c9b0a3316558679e619e1063ccab59c0bd28ccf1822ad430c298e0692a45799e0390693527098531c589aa2f43acb48c71460e75140daa29d628cb10ea28a3f8a28753d465c5dc7f2de60c1acb787f23559304b317f31626e1ea1ea4dd531aca30630f2122cb9e615617b3042142bc953642f4eb12279879906b38b39ab2f665c66459ccbafac297f06ab0e5f457c5599ec58e186aabe61c61d8574c1ab304488eb3ccbf86155315362ca34dcb30c117a2f65b8cb8bdb36658334cb2ac5ec4396733c2bcb350ca713713728c7a85184dca354c2dcf31ac2ac28a2dc514cb304548558589966684dca716e759e61e66948359c23419a51b16b1861d9d13d60c5ecd79870ba96ec1ab60bd18732db30d79ad60cd99e630e1d631c608d560d3f59c19ed7848b826f4d08c697b2d23cb1619a0ab26e669e61532c4549962fa2c4a28e73041d6488c12f4304708b1355972cc6942f6305a5674cd8518bd8a32bc2f6679832cc59cb71ad32daf0eb0b11824d8cd86093616287996091166578879523946699ecb8354b316e35e394bd8911693342bd0f33d8b0c10539222c4548af33cab50c8b0d09460f5194386b399768432d672b6c498330ecc865cab62cba95218e1992cccd2446a8ad828cd91971a13d4a9194d28d52f4067b2ef2b126b4d2999464684d68695c118b624d08236d09b15ecba8b79636254365c153625af0b37055b0e09b11af625431372cd7f7343322eabd9e613f3cd8906aac654c6cd671770eb1b2b39e6cb86596308db2e354cc966ad84dcb32c6bf8364f30f3146a9b16d4857826e33c8d2cc4f99a0911243cc54d370f3694b19b25e8d08d90cd245450f319637e27e2dc5190e39c490b4b12c5873b4216e6fc43a8a5482ee9b8cf2cc2245496e1892a45198e32d996747d))
(br 136
(k 7 13 0x2ce2dc2be69828d8554d0f053866b062fc4fd5926460cc131caf96e30c2be6149f043b165f8b319713e166c296216661aa675831c579222845885d8c725459830cc744c62c59a36678ce99730a142264c70bb18e0991af304c76159905998ebe8638459826a9ce2fe56c4fd730a133a19e59ac61caa181065d4cf15e62d830cf66d132a634cab059833460942ce96746c54d8b0cb93f2bc5389f93e14e33a65cc593e6156f2acf3)
(br 91
(k 9 17 0x1f5af1960f26a857cd331cc1818546c6a97d31669aee898c18c6977060b4a6758351421ec18b98b3b0663b321af5158b13b306be95f0e504fcb360cc75bc4fc5bc4fc7a9a55cd8317e18aafa3627e35a4fdb31462363366cd3f44c5bcc31c309f966d98c357d373ac0af28cbaae660c22c3e9761aaa18b30c71aa698428a91ea5140c721eccaee624be8ceb0662c7d44c19654a366788d99b17e182698a11660950951bc45946d789f91b17662815e5d93f5cc5fcd30bf2feb189f9662b21527099b33c1322d8a31b2c19561765fc34c1764aae650c2c44c9160ac976ceb060f259b5ea29ee2860992b2384a11562f44cae62b6898fa2b65fcc5286d28609ea30c5f5630ab1aa5983e899061913264c18d7a86285450c18a15155904c8a15157d1aa1421ca4c9564d87086397d58c354f561457c18cbb2c60c71f4ab15931431c6ca2617e2bc629861772b66ccafb5659a6e7382a4f519a35a2bc1f4aca7e558b7b4e0c13d45595911b3359902f956c58558cd5f437e35e2c4548fa578548b133c31a1e4c38c170d6f5142c46084ca8a16f2e66094619ac58669520acb86b78d998d099614c48cdade9f9d60b7b129f98531661cd94dcf3)
(k 9 15 0x62d5f2ce65c0cd3cc638d32bc3ac7b97e1161167b99ed78afafe0cd2bc7b8cf2fe35e33ce161465cc28cf43c35ed89d906399e43d971af6143dc6a8c15fce70f71e62fc65d0f079a76b3866d6733c62d5f2fed48b994330a1431bd62dcd1bd6bc6f58518527670b1235ee88de9a5316615691850c28f33a2f2b5e30a515d96641462a6cb8f36bcbf87b8eb166c2887843d5333c9d8d5abec5831651aa63ccc513b59da90d3ab65cc33cd3ac655c355430d31ee6a87094546ccf02ccd533d0f1372c644c35573186738898d327c33c34cb19733dcab5dc2de1465d8a297e7b8cb9d639d3b1a71b333c7591b57c29c2ccc293727c29c59cd357c1826a91b1675145156f0599aaaf95e0bd34c548488a95146c99e79b42378638508cc8af43ca30cf27654ccb0bba1e2de5582bcd533ca99a61861865f854c0de609766194e1866386155327c43c514bf27e5f437ab9ade9d9d62865cc28a51b060bd1693044c9561632acd55dc60c6bc65d6f5cc5f5854ec1765f85584387d28ccf54cf702fe55943244d50599531aa6585995e196558428a996332cc71865083c89107932cc505794211a628b306297615e5985792e16628a5d942378508af30cc10c715e2e6674a98618bf51431c7293f1ee18e579564d865d771b322633ab18c35fc5fd734dc2bc5f4b30cc966354c10a99636bc315c10bf2ccab1c167585264e706a4ddb36b38cc9a934eb98cbb3a060986cda6e060cc118d3dcd503048b264354b35142eecbade57b5e0c31b2508c512a2f434c489aa6782ad9b19b33ab785596765c4dc264ab5dc664304d560d3f3cd59))))
(k 9 15 0x1aa1a6c785f4d318e18ebfb662face82bc72b360f359c63d9d2fed9a6e2fe59cce8728e74dd5f1fe0c755d631990c509bb3a669812ce63d571992cd611ab21e31e34c9f1b26158f34cf318f26e7583cd8f132738c78c79ce728ba1b231c236c79d618a6743cd6734c46ce51bc46c758e721ed98cc8c786293e2fc87b0a31e4d8e526e8889b8cc9bd1cab3831e59b9a284b3b0a30ab09fea986950f10f31e31a33472afaa98698e52ac8d8e08af19b66434a5792a2c66c86c90f2f46943c8bdb367282f49139cff50c1e643cc1832ccf63d6703e9f20af33c950893959d2fe26e5f47287987593e2fc7701fc9963ce70eb2845d0588419767c87c95e15e34c950509d63683cd6f32e63c39d7f68415a589ca378b38b989b0af4dd8f05798f34c739f20eb4dc950771ce2c4e52dc1e419ae08da137254af0bb962cc85fc9b8ceafa5683c96e729fea28a28385612a6182a28888b70b72bc514e52ac394cb39c2ac6c8cb2fc2be2fa0735bcb731ea285189f54d0f34c19734c9f13f364584b7060ade31e182598cb27c5bcd35141825bd4516732e28ab798b364af3cc098b1a63d6f18d2fd530384bf2acb70b30a318326c798b79665b84f97f34c394cb06f09b2dcbf0f926e26d8f514f71611e60d34440deb79ee0c11b234cf304fb0a65b1e16618b304489e617e334a31967f869a1ea98798b797f5f42fc3cc5ddc15bcb70cb0ab2dc578f70c09e669b1e0b734d0f0c116e2fc2cccc953152658152254c11b2b39e6394ff514a705d463cd31b2222669e6a990f087aa62ace70cb88dace32c4dca3066966395852c2a99fe15619a122e196931a0cb27cd90cd58c729fe44c69ab60af1962dd0f18f16e7389b89f13759c59caf1c116eb79e63420a170414e509991ce608da3320dab395e0b72bc951b20b72bce53fd4530d87))))))
(br 158
(br 181
(br 114
(k 9 16 0x56c302ad9b2166bd8b382cd676846857f32ea2828ab38fb68459c7c99327ed8ac21a15158b70c69957073986a286d58564c262a2a262365bc6397f684698b3b1e162d4a8a388514d307db02f38b38ad9a66a5c30cf44c19eb3b264381ccff0ff22c22cef0af19e3bc39c8f34c30c639f608f34d136ec64c44c0d355cd57046391e3ed0b0b798133c60498977177216ab82bd4517e7c9a6c58c4a86cd837ad4b2e0b716f6a47c98628456d8370460461c615a731ee08e997b30acbaf65bc7f97f30260cc28e9b1ed49661f2186d08b18b19822c6639b330616e6847c986c29f61c3684c785dcff0ff66cc78c099e6198359c44c1822ccd96a46fda11a1057a265bccf514ab8679856058b4dc37ad3859cc7316d08c2b0e1cd684d8b261b564d895cc1676e4c58b3b62a28b93522ee6c54316716662d815f40b09a69f8ac96133c384acb26382164b097756c60458559304b51670b950c2cca18609f6b0af611b1fe678c59c15dc3fd931771f22b260ac22ce2cc3fca12fe2655b36459c182c7b1656d5705cca12c2678d39bf1de3fd5b0b34fc37aad8e1983604605a90a12b6cb8c1704326778b327e7d8df856d831a164c619feb3833c60b9e5fd8b31da5)
(br 108
(k 9 14 0x2dc2acb33122cc2bd8b2e634d5d2b667858c698d296362ccf1450d308d514cf30e8b9c22d24fcc994319ea199326e2acaf30e0b52ac658a158c619fe06a89551464d8b2c2578b78e0863da53525fd175142fed2859b0eb08b78cf15e14e5b86a97e19e2dc16ea297e14e47a2614e55b16699f215e36658c6984c982bf82847cafec385a87d4fc142c38d30b34fc6083e48f16e304af0bbb1e3529f8c29424cba611e0bf2658703029b8d5264b34fc608a281f5370da1771f54528463c8f2bdc10b30b315e478a296126463c599a52c65082f5a53525c85c982a19ce0fa15c1f4af0da30a61c9932618f61cc98c799316134da51a531eb9ace3121f2dc8ae83e5451452ccd36a4c08694f95858b01b5a92cc59cf930a2bac594214563c2cc5599e4fc1321f463cb797a59859996e1828ac7ae6519b31452de1560f926460a8ac59a6e0862da90cf6544fcb4b363162bc3e57f2c23fda550cf70b91320ab50cb38d28ab2e459cc12f46146153f28417a678578bd04d97a284cf3058b0cf2e62e6c28b986f4af66c33cbbb4ab38b49a905799ed2a861bd57429c6911219e60b164a826ec18c74fc17a2ad3f14e65c7f13f1327b8b989b9ee26e9f98b33c39c509932bc09fb1ed4a6e64d6f2cc34c5982dcd3186c78378b718f1fcc11931a63041226086d29ccf0994fc3365cd452c25bc28a69973156c58a12bcf93cc18b5bcc7b5230e11e698c79610955bcaf17e7c82fcf964c254ac95d16f2cd85029d6f30c2547c88d2bc5bcbf30466cd48738ab09931c2bcf3614b99614fcfb)
(br 105
(k 9 19 0x5796f0b09725bd3f0a19670b90dec591b11e4899e15626215e559930b55f56f3bcc395b0cf1667b8585870b52fa559ce1722d451543055b2e5fc2d53f2cc2fa5a8beb42478c388f0b54fc990c39025745e95e112b788b10e6a4bea62336a199314358c50d8f3bcc58619f62ae19eb48be9696b4c2833dbb216ae8b495d1565e9e62d212628a4284298b244cf3dcd51431a556c11a5989951419e488c58af2d462ca29952b40c7a1639cb351415aa28a296a678b08994fc2d55b6b48102dd3f16633c7916a14650c7d864d6142caf254106386ad8d99871562ccaf2d4de98b6142cc2ce59b8651446ca299e1a92ccc3ade10b29c498b362d5d17f2de08d574af0b7aae9885b8b79329f95b19e02dcad705950cf685452a4e10d09023526c41aa67b42ae8798578cf3542bc5c9c24a85a459da1574574810205457044fc4fda10810c5ad2c499eae9aa0cf574e12440a291a598892dc2bce12a41aa598599724c8254ad8aa2ce2cc54833c89166c58b4adeae97a0b362c08323ccf1325c96f236236d99871691664c4574cf2ac2dc4c859d7733c5a4b3262316c9a8a23659d5b2d4f50429a524462cab2c21120b33847918715e6c44d85d83423e9ea5b8bf0951b93527047a8fa57861cb9b821e6b3b62a285790a48815e26c85244bd3542140b3326214af17ea285e8b317e51842945244d52641d43e8bd0ab214a916128a589f20b9136798598b53d47c8a195d07aabac5824c590f31de1f21e929da13d49507ab16aea8a3160d5172c595d16e5bcf31433bc910ef3861e6c583cd6f11e7a946053ade7996a2de2e47385e9de15d684f531c2b0479ce11e39ccf2de3ec31c12a31cb933c2e463a7e79864cc7a8a1f239c8f3bc8307059b0b3bda575a10b56b43d5a970c3bcc72fa2c22c2e1863b165f5a50c097d66cd085cb4aab839c7cafe1ee11a7391e2fd45264c1)
(k 9 22 0x4c42e4c78d48f92865f4c991e19b20cc297d4c4c105ca867b82bcb317a0a34c4264579861862de55a861461de22cf533c3422debd9692ae1f2a2b1e21d9b0de2acaf0575891bc29c5089b3e428c5797a15e4599e1452bcb3057a86779e60c3146779f660861cff2ec5fc244898898f2678ff0c115d28a0de4a81a4a7304cf0b33fc1a93058b15e15e59ade19b284b98d396664d3f3cc131254479e6137304c3326182b19de6381724086092a3e5bd0bb16e2bc3827a982ae85f8c11a10cf1f251976e18b4b6230e2c661c851c15a4910b499b50c3042e4cf3ccb9a8a7b9aa0ab172608b50a318e0cf3dc8117a6a9961aa0d528456cb34fc5c82baa28ae9666a8a91725789f97a06aa7e55ac60c32ac15650a6e156be8d08b317a28a4c85a95e6a87785a9662a4ae9720c32ac398a291e2e4cb0bd58430c704684be8cdb86c4879963186d49a528465d310df95e4fcfb13f163386bf9666398218219e18265a8628a599ee7386c4a131630e2d42cc2bcbb2fcff0b71861665d9f60408da508b78612545ccb9055b0621639cb306d28c39c779862fe33c77ae65786155d0cf216c5ac60a311e36850b161c32cc2ccab12a166508599467fa361a73362b6c18c2b26858ff049ab6738c184c9664c4b39569f98e12209906d28a56ae658c5497e2e4244244bb2dc62c24c57956156548b998b056ad2a1976678368bf0bb9612b49115b2ba5496615b28a17e6a8b306d3165db721452fd770b3286142c583695a2a4cf06d584a33dce1))))
(br 125
(k 9 16 0x4f9360b9afa564619ce2dcc70f309939c2c65bcc731e619de2fa166739d660827cc3ac2176738ab1af27e57cf31861ce3cc46c9b1561823e45aac207d3e4c363c13e5782d4af18e2ccf30f32ac2844c857982738c283cd8563c254f930d5905a9872c6b489518130e9f831c951e6c289f8bf64c3029f985284ff3641827383fcbb2ac11e57ce72cc4c8b7162b785f4b13bc4c4b39a130a7f855c8f63c11e236a1b1e3fc9b2be15f5ec23c2b55963c5bd8330261c3bcb395f31e5cc58b42b09863062c659cff16e16eaf97e0b52dc5685b94542c2dd5f04da8a46cb098618657cab96269869c57a162c65ecb986fd5960ce71a12c464c64cb195a60cff0d90692c45bcaf9823424c986306142b78c10c9963304af0c1a623055f2dcc73944fc1f2c195f23c3fca309f96f2be5986bcabb264fcaf92630655ca316f16257c2d42b4f927eb0ae61ce3fc8595f58cbf0b18ef18316eb79876e41cc7583ace523c559621663ad1b06c9f22be75ac26182cca916a254569612161f2c78b797d57c57cb134ce10c70b11871ee428429760a1214c70c70b3284384b1395a10b33644fcc2863a625a83e5890f95f4db8b71832c67f8698255572c2728619b21ca5a98763c13f214c71ee2ec156b199330e72b422b87f85bade55c34c79b1ec582d4bdb6616a558699f230a2cc2f685a7e728728ac90a2ec4fcc725439d870beadea293231e1636bc7798f15731ed093f26c704d4879863cef30d5928a4c9822c255cb489f9690952ecd91312d25a8d096927e1a4c7063c9b6a4c157cd5)
(br 174
(br 127
(k 8 14 0x23628ceb1ee1673ac578f73ccbd33c2c41722c4c33ac30c1a959cc32c54518715b2ee59c5dccf23c2c46196e5a85b8bd0598c5ac65b972639ca16a2fe5bcc29771ee58cc397a6582e5cf2ee30658c5197e16e58c23cb30af0478de4999e2ee5196a04596616ab197e28cb10b19521522ecb132c16617208b28cb36bd630a30af2cc25456cb92dd8331ce10af1460c760daf0f559c6cd8b029d6731c31d8b16a798b398619e176d78d798eb186787b8b55a5430850fa0f257c9516a16a8787a8e72ec57c6ccb51af306a28d7b0e729666a84fcf31672ace89af674f54fd830b71863cc4fd6757c2dc61ab613f674d78cb93f6256f0d99ee56c50caf5fc1b16758358c60ccb995070b5218658cd99837459d1a959c17a798695d11eac1b82bb8b49430af3cc3cceb0f728cb1b163366bc6cc59cf34dc70d8b1af316b1b0a30630cb196961cd9)
(br 172
(k 9 16 0x599a61852d4e51ee1867789b8d79aa5142e42e4a1304e70b79663049b9572c6615b31af5ccbd9ce0c15ccbfa160c4af65cce769c394758d28a18cc9826a94539d831bc5ccbf8679d60d3af634a6658365cce835460969172e7ae626e28634e59b52654ceafe73860cc49b25ec759ca42860cbd8eb33c698c19b23dc66cef1ab2c61aabd9731432e65ed9b145145364ceb06739362e645cc18b98678e517f4fca113f2d45fcc142c306336b797b2e6679d62e6778186ab97b70c5fd6317f35ec182859d35eb99ce638b3846d6760c26ee0875ace0c34dcd58d3ac66cc73cb1aded4b2e050a6e695c12e632eb38784e7b2e355af6846bc514a10a131cab8759732ce608b99aacc8cc9a71c10af6f4d09994dd850cf0d099e758659ee28a1829b8e89ee6c82349918226e304b539c3566dcd28a288134ae096a3a2364991993a22cc5ccc3304156e09a1284e50734b56a4e087287d352509a138433c639371ab5bc6946396f744bd675770bd19606d28429c4fc63942608488d794330430442ace5c99e2ce614b79732ee2f4d30c72365bc65831ccf304304d319730a5c96a05096731c5aa7e2deb48b38699720af31ca116a6782e4d315e31daf0c72de2bcb30b7966614d48c29a96bc33cb78af28433c66d3715e2cd67304d503059b0c169d6f0cdb52bb98514506f0fad786ed9b5bc305a70c14dccf18333669c4dccdaee0c4942cd9835bd3f364f3)
(br 91
(k 9 15 0xc134c2d4cf10b18333ce50c4973316679ee1ee6145cc34a7b8409eacd99e1eac195f3641736dc5706cb0630663b162de62c5bcc5b06af9d6336332a196317f36e6bd7330e34a674ccb062e66655f39c2f434c6bd8b0b939cc117b306306624caade61435ed68af91ec59b279858c5c98e18e5e87386391b2f43d4c11ee69862cd3182798c49770b9a362eed397a19e31cc10c71732e55f06997a3058b3ac2865ccf721e1ea1eabb9a61a6638b18678b99ee7a8c730458c31d7317350ce73541a659866c8b98e678f70b926e2be4a9d6708c48bdac6614c387597718e744de8d7972b98b996362ce5684316638d30244d531c6588995f0d7a1ebb8cc8abb16859a67a8bb98b0af18b34d0f113384d913f352514699ca3365cc5ccb1aee7b889b3678cb39af11b33262d135dca18d789fb3662d731a130cd386bcb30d93d4d2b0619960cbd8c1b16332316ceae6af9d62f633ac197730e35ec28a29a75cc33ab99634dce775c42c304cf1ce3126c8e51c23dc33c858e51c226e738f715f1d62fe738679c234e33aa298b365e51bc26e6c8599370a135434cb939c28a739961a626e2e4e73943accf17f3dc850d30cf306758598d526e1664ddaf39cb11a928a30c3d4cc885a8a698f70c5a2629c57c33c478a762cd317f2be658c33ac39442c87b423dcd509b98b30ae09d1034d8b745a93645143d48f1a12e46a4cc861b425085c8d528a599ce152336d48e09a761433a6bce70eb33c7bb420eb62d69385770488b133c608c5862cb959c2e4bd34c30a9b86b49f62cd93cdb3)
(br 208
(k 9 15 0x17a58c58cb98b930424423c2bc5c98b1ee798bba365e8a15ec30d770e72f6b19430f55cc2be79b1659cc133c33c799672366657730a61cb38af86389f2167a8214cf13e79b16172514e730422e3ccb91562ce8d97a698639a906098e5c8bd8bbb5e61d4539427e2ccc709b8b317e2e4cf46c65c8d94534e1c12ce6bd37172c28ad967624142d795f62c39d8723c33c6983e98645c5dcb1216519c210b166698cf08795f09142cd31772e62ee62c7931cf50b91662bc638a18d9b5e5d9ce0c723ca19de2ce19eb98a298e798a28c5ad27b87395717b2ac35ebba8a61ce50f50b39a630cbd859b0ea28a287a8f362d690ef1773dc799460a719e798a19de4881c8d4b12639826a86bc599aa1ca1aa4d84d982bd86a57b2cec486591b1af69d8715b2d230eb3b9e1d6354608e51c239e5cb0a1ca34c778eb2be5886159b1135ec69d630b1b4e6648dae6638af8cf10b34c7b8639d6c5865cc29ab59caf8ca9a75cc3046a8c7236bd8304d50d7b2e69b16799260a913739c39cf72f42ec28abb873b0e35ec285997762cd31772d217733ca33dc704c73542f42365e869aee679d611e27e57cb9047857a36bb82a48f2e4cf0a308f73c4a97e32c254254369421bd5dc1f57b30a0d31f58b2a4c70911460cf3dc4895e1666982448d2ecd53842c63ad772ce1ce3ac6bc8999ebd9870285772c667b16196b982e5853161d6b38b3ae661cd339481)
(k 8 11 0x2ae26e878a298b5a443d9911b2be42c50cbf8d4b5e7386783a972609ce14526e739b21af30e57c8f385e51bc1ca3bccf19926e7385149b9ce4c90a01f4b3354e715f32c698ef2c459cc597229cc10af9823165c9a626e34cbd1961825ec6256930a3dc2ccb496a6a8b393718330ad3989067b5e3a2df95f62cd93cc1b27b83165590f5dcd305a8bd0e1354d30d33950b0b93ac2e4698514d3264162bf99932c35257daf057aee57dc1354e70c595f23c364851852ce21eb986f5d162dcf0d31d614e72962316162355990539aa0eb665a91a9694ceba2316b488d9bd19d6dcc29997057733c81)))))
(br 139
(k 9 15 0x18f0355a12fa63c5f4b334c34ccf3843641aad097d31e699ee0c360c67855b2615e2fc2bd8f19e5f4d339439415ec9870946698cb0d33dc30cef0cf1a6326658c995ebe8c98c305698664ce51667f859863de31b916778d9b0dc98178d8b34c33d832dd6f0599ee16a28ac99a65ec33c7b82ccbd30ac9834d453e4d90d338619e34d932e630cbd9ca0c99b22e65e9ee34c1ee6c8579a67c834c43b5e31eb99ca1f239433c951af195514d32e609915a72b3a70adeac8638cf0a33bc3645f8c739c3bc2fce517b17b5f4c79ce16e3bc514e72facd9860972e4c09ca3858b19309362d31336342694be99b59c5bc39cc705b9cac5854863a6218e679c2ce82241cac999ece9670e562c62c708cd9ca9884a8d90b72a45886c8d52fcf951439cc598269aae0af1261664f9a630c1526999619b1266999e0a734c708679fe6c863cd2afe5dc1f44d8930d91425586995e678bb9762fa2bcbf8cc9fe618cb3946643546c851867996cd8d35dcc48cd82e4cf6bd730b49c234c6a8d962c2cc608bb1aa1b2354cb1a6bf9ee1822ac304c31961770ab172c7982678658c10a9156678bd8bdaee619ca2fa35a63d7f0ab5cc1bd7734c63c3957b17b2fabb976778d79a62e46a8c15fcc49993062f6b98695613321566657b5dc1825a4bf8c1aeea28bb8e50ab2b59917b0c1664b4972ac8bf8d516917f55cc1069b36bb9730af5eda1026cf91967285799e1ca6a83e49934c7345dcaf2c2608608b9145355a15f4e750c1fe7085bc7c866c955a43e58705bb0e599c2304d30bb9963423e431c2feabb42989a630e306bb9fe728e18b0b1e24c33261d835f46657339d5f)
(br 195
(k 7 11 0x1de6186587798634c7baee42ca298316658cd513f3646182fc61a8a364e53fc1662d45fcd34fce7043cd31ee3bd771aa878c116e38472a161ca1aa8782cda10b734d451613645147a96334e5a9ce16e2c21caa285f96e739862c61c3342729867fab606a9ea6985f443d310bea625a8be986bf8c1b3a36665417acab3ab09ce0b934c2fe708599ce6a8618cb3950b0e71c232c39cb30b3394394c33fd5f)
(k 9 15 0x2ce67411e6c8e50f33544c4b3972d984d8d51722c479b1e2fe63c675852ce5b8d98f30e56757d0f90eb5fc3ac4d8c19a131c79a620c713698b5233233275ace09b394394c716a3a26c82dceb2fa39ce16755f19918f2f633ac18cc98f6a4f906a8e133a2ce72af6d0ac230231eb798316f1a13957f18332e1cac7872b32b98c18d08eb3fc354f359d45063c779a639c34ceb2f43ccb09b21ce306759c20b9173584e71de3367f82c5451833ad7d3954306a9de3ac5bc2c663cef28a6a9a618e3c82b4eb0b31e45b8a138434c8d85e9ce3bc2dc5e9d6342a295231e5bc5645f9f21633e4b31633fc3fd5f0af43c2646a88d2dc3fc39cb78ff2bca13642042058f30a2ee55c2bc9faf636656d6339c514f309f9a618f34c5645795b354ef0b71e62653f31c578b085bab6699ce2be1061e6afa7e19e8d85dd6110262c2dd5f34ceb2f413f2c69b8ff33c46c57cc7ade69828458c699022a4b731cf50c76a4b317e2be5097706f2b4186758c71a64a88d93f07f98ead88d9663661a55dcafb1e69820cff16e62c16649abe75b5a1d633c19e5b98f34c639523f21a631db70c72bc5098b614e10eb3fcff58c6998b18f5143ad1b2a474454879ac2ea846d4507f8a29d6b78578afa7ebd9a5205c10b327e07d2044a8409fe35e59ab60b71feb787fac6afb5a0810fab08599e6166ac8c98bf3fc16e8d8bf1667597a1633fcb78ad9aa3ccc5b0a6c96a0c79a631cb989b88518f2e6699e62de5ccbb9ee1025a9aa0c70d318eaf96a7a811b33c8516a758214c71ee6a97a37e18b33c1ea5bade50d9b0f3286c18c5879ae6c78c7aee16f66c64da53fc16f34cf91fe5dd5f1b314366c11e75abe9f9b2286364588d686a8b7204b50d91ee3543fca318b2dc3dc7fa864a86c82d59d31650dad1451fe549852342ac3dcd52c20953642dca96f47f89fabe1b2d28254eb18e2be42cd32d47d054a161a6758f72b4e129d95))))))
(br 174
(br 194
(br 102
(br 125
(k 7 14 0x1563862bcb718aac9a73662dc5797d5fc2dc6858716b2ac2dc38659ad6c6ade04491e619de16616b2ccc6b6631ac19633fc142728b19b23acc70ab9ca3ac3541aa4dd6b2c4ef3042c45c96f16e23c34caf0971825bc25da73bcf317f16f4ec6cda70ab1d7156336d3b1a1aa28cb10d531d6b1590b316f31d6b3cc1e6b59633fd3f)
(br 97
(k 7 12 0x6a8c70d546ccc8d50c56fcb7a266782c8e534c1662fa4dca118a6785f4a119615e6845b966b79e613718e354cf43c31cbd8d51b27f846ca996f0a74dc684a118a3288784798a26e7f8b9adecc83425fcc118ab39795f4eb0ad98754c354c389b8d556c354c115b31ca10651632b661ca10a13041fe68457b82448ad98a122304448d9987284bebca478478ff1b31feccb3a26e2fa478ff5e4ef)
(br 139
(k 6 12 0xab17b18e1425eccf2ae728b18479532cc659b21ca6982bcd32fec38bf1873dc638b19c335e7f9661662fccf08111154c33c5aa3630658cff05a966284c7674e11bb2f2172354d318758cef)
(br 69
(k 8 15 0x858e11fe3dc728d09a70cf216cc98b0f754c33cef153112369ea34c8990b0d33bc2242a9666a85bd3b1b333c7f8ce9b134ea99d610235444c6a91b2a6665bb0509aa859c2c680b32d6659c27f82adb12d2354f708f19628c699de1a713f2dc679723067f85ba6e0d7b06d991323c11ed3aa67596217315954ccf2163067b8b59de4d865d5302dceb156599fe354183102599fe0833fd53384898284d51ca858518ff3bcc706099e19e4fc8f05cb5e0d9b32b386f4c7332c1a7e222b786cccf5f4182675af26e7f9d630e4dc7f89f98e16b33c8f3bc62c478a113f19e598b395e2fa11e7f93f61c142678b30a12bcc135415e508b32acf3)
(k 9 18 0x3cc7589b060c57a7e798f70f71e6678799d6508558d31961d6638a109f987156508cb3cd670b3b4218e508cc8cc942578678ff62d9d1b330634c15214263a6e15e779e61ee3bc7582e4ef15e69b760812dc27c509762ac5785c98e7a91e0eb19ed38e19561de3ad9913f1de09fb3279b4e62c5798e0cf13e79a362d6b798a1d669c6396f16f42c26e69c284639aa9f9e61e6678b790b1d6bf87995e38660d0f0bd9c31561cac3b4211a579fe1fe3cc5ad6f62cb310b09fa36758cb0c5316698af0cb1d67f818a9f9d62d22c6d49c269c9b8a9a3627e5b9d62267087093f42c3ac708709667f89f885ade54cd32059d0b18be9a6478a31aa77818a9f8779a6059b164fdb32de578a679889840a161c27f8f31de3f85ac5ba6e356a98709a93543ad1b0833fd5b0cf1e62bc698598f336419eb18679a67a9561775e45dca990b1fe12e222599e61aa70b82c396a16e16e1ee3ad3f13f4ec23cef6cc226d991b0bbb66758ef33c3550b09b96660cff07f9bf6cd530d511b27e3fceb063afa70834db31aa28cef1a443c858e50b33dc1ca384b33fc7786cdcf3326755361c3bc478758f72dc2dcb918e16632c519fe3f81a6679533bc7f8f717b3940d35dccf1623fca99d66086386c9ee33c0da7b9aa06d354f50b318a698228164d5234e12aca7)))))
(br 94
(br 122
(k 8 12 0x16e2ec5194218e758759723fc2dc8109f9d65a8639826789f8b908f08f2d62dc4098e0b7684c54dc19eb5aa618e304ff39c2d2684c118a23c6f1a1504911a122423c479125a8448e224460ad62ce4c85bd41312488615ac4c8f312a23c1e648ace2246f167265a12e4224244b916612a15e4489123c4c96e19e43d3b16b33c3acb7216b78478a916a6385bcb746c33c87aa621e2de5b8af08f08f2dccf62c8134c224639a11cd10f10f11e3143cd6734c142ad8ab12a638de19e1767384793f19e6989f8cf3cc8b2443dc06a4b9a64c82d63fdc11b45785acabb824c85998b5a41b4b49dd132d48518c72f655da1304d5)
(br 172
(k 8 14 0x4dceb1a6364778cda2619eb98f34dc60cff1672e68d872aa6ce84fce719d34c34cd9063b3a778ce8cea6e46ceb0f6b827e4e56ec1774dd9d19d6bd630eb0204d31967584c9ca1766cb3a598d391b0d3236dd97d19754c5ccd7ac61bb69cf3039c990cf18a5b9d60759222d4cf1b27986c8eb1ce3ccc34dc2dc7984fcf33643545c9372fa73854cd93dc5dce52cdb30f31ce09134c3cc9b9b21b27b91e33a7284fcf31eeb383953f28436425ce73143647386c9ee142728d32ccab15327658c394778e723c1e69bace1af34c738798eb1a6b38ca09b99e31ceb15306d342264c739c729420b39b29b9661661d6b3afa0b30b36842c6f09e96a5af08f07f96644b821eeb383cc778f7684a1354c1)
(k 9 15 0x26e2dceb16b3bc4dce70a11323ccd50810cf2a4ff0eb1a639da10be9de10208133d1b0cb54c54d7d3ac5f42c6d7aa67383dd5b1426a8386be9de16b3cc779aa08f166be9ce2fa75982d48674ad9412a434c2dceb2041ce3aca918b3fcb10e1b122c4c16f43ac6dddd0ab8b123c1c4b30d534232c759420e21965086a9664c8f6b16ca8ab8509d62c5bd3941e629c619de638b78b19373bd970cdb82d3ad617936411a599aa7f82bdb1081142639ca19662c32c813ac3ac3046986a9de18e5ece509f9e66cad61b236e758e51aa1e6c59fed48db9ab0eb1af0a1354658eb1a6608c58a98d355cd89ca0de30c758e531dbd5f414262c6789f9e63bd6b654690678479de6986985098e204a09ce18b132284c71a95ec56d5739432c6a49905e4cb16ed9952758d88598224b36c5411b11b1314bc8354b3704810af39a6c5890f71d60de79b161372def4b523fcd90cb0ad9d6698ef0c339c5bc314b38a74fc3b2eab520953cc75b161e658cff3643fc1feb393b224d4899395a12e4022ccf18a69ad65f5bb0c14dc598518c10a3182b18dd8479723cabe9a605ac5f2fadd9a617d58cc716b2c6609aa77833d6b18b26e30cb9137354d913f0812fadd86a4c12363661727986296e9fa6e0b734c2e53f1fe599d604c9a65c86288f1e63053713718a2ccb7069b862b669cc50c54dc509aa21e1426a487ad6a98478b33fc6a57d39c91)))
(br 70
(br 112
(k 8 14 0x4dc23ca992619e1665bcc5956316a98ee9cd3629bad60b52fc3accb3fc5c838eb78b5a363fc61da7316d08878f72012a5993aa2e60ff2e69fb661c72cdaf6c435ed38ccbe23561fe9fbaad4b1a2b61536345aca9ad27b8c310f32c45cd310f1a6858a993739c2a6354b330658c19659865af2ad9fe1b1205af2c660c6a57319d55c60d6718aac8de8c5b326c411ec5b5221e62843d9959d6b1af0b3674bc98b08f60cff16313756cb38ab9636bda133c1ee629670599ce34daf4fdcf1a71aa4dc18675b321591325bcb93161b14dc3acb96648d8879b10b36a419e4aab26a8f71d63942cca91a6478618d33542c4cc94615e8db423785adbd3165e45645ac629af7746f5b36642b2d4bc23ead88b98d799b785a12043bc7585c9ce888354b319635e519833fd77)
(k 9 17 0x4d8c31ca3ecd90cb3cc34c6c98234e6bc6bc364609e6c4859ad26a85ac6c9e63acc502dcd09a632848af628cb49823ec1fe609e62d256cf7354194a908f2a6166489621ce3cc39c799825a8bd8b515b1826a8658d51a44dca98ff3ace50c10d50b19de698eb1ce204913143ac4fcf310235426c758fb13f3cc136728f31f67f8d26cb521de1af34c35e699e63ec7b9aa0812ec578f2264c50629aa488a91620fb354409532d42d4ff39c3cc46da11022dceb0d89a92d4508b58ff26c2ae6a5cf62c1aa4db421325ac7f98b0ab9aad085b9a1285770b70fb30c699627283ed6b0e72446ec5ac693ccd96541e64885d8eb39c3ccd30ef1ce5a83121e6d099e758bb8b793f1de7987996e698d084dda15dc31454d791f6798c4879b4216e685776a4e73043cc3bc911691a91a96849130408b16c793dc1de3cda11325a5210e71e63ecc48608fb1e6d496a6a85bca992131a32e6cd371af58c315a76c46f579057b627e589089ade2ce29d211fe06f4fcc3ace304d79e69b89b9a75e41975e4909e6c58b39862f23dd631af0f35bc9f9633eda11a118b1673fd790eab121e6d08fb4dc62d636a4d92e46645c8679773ac236bb9531662a6779a60d36bc6bc9baee3ece70609724dca98408bb97234c304cb3ac6bc69c69cc12e43aacda6e2ae3ad9939cc50e70a12c6e98a98a30bb982738738af43c54c0b52acb3182739a63fdaf2ce1827d85184d9565a46bca9983634f73544846bc634fb1ee6a85dceb0f76a46a4ce9ce31a7da6e2ce60cb19fe35e315533643521377659d2d46c82d59d1821632a6478bd966d786a8ab9827d9360eb1b24d9420b1942d099d0d96f57739559))
(br 46
(br 98
(k 8 12 0x1e65c8c308104fc93204b90b9102182be8d21721a42e4c1564eb02d4813ac349ea08f2e42e4c10b926427e3b8930d2126679e606923c1a4cf0cf16f4fcf33ac2e467833c5a91e408f30b527c3bc4849f264f534c1ee408a105d8b73dc3d4cf045902638fb1e63c81e65c8a1564284f50d2609aa0c72e49f8618638d093e5c85c96e7985984096e7b86189f9e6ac8204d30813dc284f308118e2e5a10599e64c9ea0811725b8c33acd909f859ad65c8bf98e5a91e1a69f9721725b8698bb0eb0d32e48f16b26c26cb7154810d50d914212e6086a53f1e4b9034c552059515727e6a42a8cc937654a96846bc1d64fcb50c70fe609721b12e57d13709754ccc8eb6549933a2ac2a90211e368a997d2d45c8be85985c9562dd3f0b533c790b90b310e0fe5c9326084b8eb18e17260942ac84ec504752e408b23cc716e4086089711612ea08b52842d4d893733254c993d4e7)
(br 106
(k 8 14 0x1b105b966154792e4608d78fb1ea4a8d887ab12488ad987362382d78d7ab235ec49421e6284624ef0609e62427b8bb8f33d5670489ce3cc3cca10e71e6459176bc6a4fb0a10d90a12443ccb931a9f8b387b9422e4ab07b9722855b1ed61c2e416644ab21371665c9421de142d48e724418ef69ea60b82d0866c2cdcf33c284bf19e39c22cf728472a7e182778c19873863063dd5b366478304b33fc33c33cf3031942778599ca30e7fba62ee336685732c660c28cff08b16a79b5e1fe19e2cc538c73cc6984a8a13dd670c7189342634799722fe305a90b5654fb6dc7a4655d90e6900b7ae786087a92263b121723d4c4b4210f61c608a1312cc8c48c4b66d487a8699720f37b43dca116ac38679990f561c9105c8913fc77b6607f94e224f50638ef3d4a11c36a43bc598f32e4c17058b)
(k 9 15 0x13f19e1de4846385399e2ccd30a33dc24c798cf18e7584886249133c624c72544fc23c639ce0cf4fc8d9d613b2e4db875b162de3126a58b33c204b70409d62e4599326996a1fe31c31248844ab21a4eb061b422d4284831a109520cf32e4312508b90c7172db85b8509dec582e4f3156d09ea23631c1dc4997208929c46c624d098e4a8ab053b4220cb93d41892de7ab16312d488dab21065c96a2a627e79855d6f1721729f9ea0ab1ac1d4b93bc9934c2642acb31fe2842ccb505996a16a5c85a942639ce6081829b99e1a1304c31fe0b9624c689f98e7d82ac6844799e5c9ee05ca7ed89790d36a44c8d493f122d09e61e63ed590b90b91022844c9ce1a63044dd593ac3625c9a92b27996a0eb2e434cab08f10217237b122046a4b35acd099e1ee27c990b599e684f30c49412e45dc812dc23c2eca31e67f860834cf31fe5c963079b423fd3f31cf536419e4082ac7395723c3ac699572dcb90b5112254d9069b6e6842dcc30b762ca91590d09865c9821de1ce382779721d64fc2d46c95723c3acef34c990699720992e4265592d41ce5c85c9862642e4b70bc9867f9b2e7833c444c32a44c8264e70fb166619723526083acab9822d55926c20412a24cb711e12e23ce72e42e45b9b238239cd89a10b38b32e5590d96542de5c8ef0e74fda92646841ded08e70fb2dcb90d2216166738ef264c131ce5)))
(br 54
(br 122
(k 8 13 0x7f8579630a919962422da1304c708106098e23c55b3221ea998a738b5863a22142288ff1af0ef332558c486931c54cff30427e759021415ac66440b426299e16a2364fc930932a44591e05799e4fca128cc703791e15227e5098e264bb0cf02a47b31cff1ee5981ce33c8123c704d88478a366411e59902b59a1314659c21e627e6398b2a63820c76259b34e26e1eed3b6218ed4ad66842d4558af1ee2646385dc63ade659021762c6658f33fcd90a70c72bc3165586795e4a8478c492a59cbb08f1964c82bc4f8953641fea998e204364892cc089705110ef0e723c9904c9e61127f96635231c3fd8b166c4859b4216633c7bace6086ccaf17615b31c538af204684c1314d5)
(k 9 18 0x2b22b207f966ac8b786bd672bda93042b25998e1820c31366083055331c8f3bc1a4ac8bb18e7d8ac8d49822c4f73542a6588f31591a930431c122ac982778589593dcd5314304305590c12442ceac8d097d09124c205591bd08156469314102ac96a758564d49821b31a4314c10c12d4f30b13dcd533c2bc2ac4cab224423261c3ac6391e48823c9114220455ab20c7204a99962b6244ac9aa62831424cd50b11aa48b52122314314b50b5284354c49a13326a499564c139c09518a6795e15e16b1fe5f8d528c14215633cb128c16251ad2628628a32ccf70b583149315e284bb99e3ed1b2d456c0de4f8b315628cc505f902314b511b2a435499077ab62d4659422c4bb0ff2a6314146628c1953146508a91626785a9761163868d98605a91e264bf0931ce62966162659d619773cd786a9fe32c58c23c664a3314216cc8b19ce598cc9963c86588f2de598a3156628991423524a84a8b30d996b2c42b65894613e4098a10b2b65188f19650b7a0cf6bd6322c314758cb17e1aa2a44a9fe8d8d9828c8d98a678d9966166b195e0c56c431459b6618ad38b9b4211e28d9b1a718a23da90ff6bc3fd670cf21639ca14fcc738418a2ccf306a93717369cb184a84c9aae6b4218a0fb1e69f9aa0f3354c11eee0ab21e6354e0815e4a9aa204696f40d098a7392226e354354c12c6ac86a9ee0488b3354c11374fcf36a40ab16331c2ccaf25414c4a93e0b324cb50c5244d5073a7e2bc7b87112a4c8a10898eb1f63fd3f15e27e2ccc70b32a67b8d098936231cc589db5e1ce5dce18c76a56323c58ccb384d9))
(br 114
(k 7 10 0xb10459624a8579422ee2c45996a1662c4578bb8759572c4952845b959162162ca96a678708b708f0933acb934c45c4585c96a658ab8eb1726082044989f96e3fcb90b565423c23cb508107524c2dc952e422c2dcb5284e102bc499723525a8ea684d48b33325b83ecb72e46a48f2546641a4af0b72e4c1564c7)
(k 9 15 0x19e2cc32c34cc5a22448910a0b82b48225c1624444c48910e2d88d89321ee122758488678ab23c5183c8913cc2423a9321665b9a60b334ccb07931c23c758889ce32c5ac22467891444559a61663ac34ce726439cff2d4b90b90eb1220f32dcb934c1bc2dc4f9a619e34c738558639ce33c6f1d439c2ac6648f0e716e484b934c993d40c713e798264b93bcd3027c9916e13248b8275875ab20ef172698db98b3ada9069ca98ff2e5c10b918e2bc7ab1231226e265c15641896dc578b32e5a939cb53043045b8f30c70b9304684ac8913ac0de759621825f4690b7204cf0779821de7985599e1a13327a8690684c133c136679e614658972378778a98cf3ac2ce679e64985c9b10cf6842c45bc991ee2de79b52be846c659ea2644890269816a5c8ea2b23d416a5989f0973bc9f9724c8664f513b352378b726424c4c8ea5c84c8b9564589822a6176305371532b2be827e4c882638f50b313f31c2dcb12e479030a6e13f2646787b0c70b32e46991e0aa25c31cb30c75645c96e3c9020b9504332608b591e13e5b849972588ce8b709316e608395643ac479020c724c7045d8c70c76656b09d97237e9bb42116665591371665b8d0afa16e2043365cd9931c5fd7d1af54da92649139cc50388fb46c2fa8d8509726788d85f45c9164c84dd5b4fc2dc6a4bf19e4a9d6059254388b32fa11e5c8478d49724c9a611e2841d4b19161163888d9320ff2ccaf0c50b72bc4c84cb529f82c8610ea1c4d331c0599767b828cf74fc2ccaf21e6281ee5192a1661621ee4a9466288d96a6782e4b512a16a599a6050a169f85c8c509510b284a307390b3148f33c25419662a162d45fd1717f0c54fc5a9ce5998e3c8518bb08d99e2ccd897d2d41374fc8d88b3144fcb53ac16a5f8b334c2543145188f1424585f51b2c64fcb50e70b53fc8b9661de3ac2d4b3264c7244e1)))))))
(br 206
(br 127
(k 9 17 0x4449b16e61826e6196ebb87584a98e51439457c498f5174342a2959214cf1960ea214e70bba8a26c758f31de15f3accb0cb39c8d304799465d86797e30c950a90a92fc750c71762dc810a9214254890f524411e28cbb09b30c63833caf18e09f23c519764a85d84194e5b8419963e8af8e8b16608618bb06932c2bcbf0af27e58c910cb0cb5dc32cf31f40af32c7713e6086193617e1d66185dca333c33cf314530495234d90bf1d61d633c58c519962ee598c70bf0b323c5184784796633c20c599465d85998d2ee59ccb234a938410273826ce7196638468bb85998e7387795928a3cc7a99e6085b8638af28a678c118356456cc313619b1d158d59163205773942bc28c564e51e6bb8eb0f35a40af5a49761cad867ac62b21e63e8c19ea312b1a7e1ea564c136418e5985a4b316723c5188511b634cf0e5236758d48bb1566cc2fc23cb3176c18a35dc23c31cb30bb2fd5b384b50b708911b0b510a16a3e9020fa3a22ecba8d2549d62be609961463526085a85a8cb0a712a4290207d28c8d8b724446caf8c1a7e16eba9520bcabe26ec5ba22dcc10bf14eb39d609b1f45f9ee16a7a99e1b12ee0fa5a97b33c2d444ab20692b2e89820fa639ca2863cc30450c950f313f28c7d6a487856ca18fa5b87b8ac8be43c9f8a18ac9e6b38ac96e53858cc591e3ac5197e6c97a0684a705daee59a8a0b35dd7b18e728478b19967a8598559b27b82ccbc97b6bc2ccbcad2167286c69872f258da10564b358c2cccb3062c651aee06388b2d24186397731ad09661665f84796aad9c2186143634e892113f0c35dd3729c23c8d93f06bdd31b34dcb7146bb861982598bb97f2f25ecba8bbabe6589b85b88116a16e9b966484850a916e2cc6598e7584dc608b52cc3a64dcb32a41f4659b279844858ccf27e5dca30cb50c224c30bf90a316c69872ee1126191e2ee28c429822ee32cf33bccd)
(br 136
(k 8 15 0x8b9772a60e892257d1b2a631c54c46ab275846ccf3cc2b2a99ce08934c2accf0f315613e23c4f9e62dd1b15616f5dca998d204d308132c43ce709f12639c59ccf31cb53d45a45982d51b33c56cb48a98cf2a4d31832be5dcb79533ac2d4c738427e26cad8cf2d4bd8679d60d346c29c57cb72de75aee0c116aac85a8ba639ca0d343c3855f08f2c6b7845cd315316e57ceb1ce408a9b161ca1a639c8d08d3cc4a9561ca639b20a916a7983ccf52ac1568784788b9532ccd30cf31ce10579e64fc3cccf36433ce50a9054b329f83cc63af2a98cd95f0c6abe13e33d770cf16ec1a7e186bfa3619e27c5f97f18e21ea9b160c331ca995f2ee0b523c2d4c73cd6f3accd)
(br 91
(br 99
(k 8 15 0x102459ce34c34ccf0a107d34c73a7e0b196a1f4971832cc7939c2d4f51e616a6785cc8998339c79922628284930850a29425a8cc891314e709534cc10c50518deb0644d3f10b1ce698579e627eb18fa304d904b8739663e8a29592d44a827e2cd0b1d62be1734dd3f2c6738fa508c4860c4d514c13943142ce899421ec45c7396616622667aee1ce2cc6648799ead85983947d28446cc53ace1019e478e20d64a87d08f204f5060dbf2ce57d1b116304204659a6758d908f1832264d8488af27e264c513f284e704c9d613f5cc6984fca160cac8fa7297a07d4fc37e8d854a7e758fb024cc533c659c2394cd)
(k 9 17 0xcf0bd3cc3d4b510f1ee3ccd90f3286176c198b3ac3dc858eb2ee7282d4eb18333cb49c20cda7e306634b32d27b833ce51a6858fb1af1af60cb98c18d366caf9d65dc810cd0bb999182698cf3d429c2ccd9332798e71773327285a4bb8cf3d4608598cf36472b160b333422612a8799ede8c5b420b32eeb7ad27095608934c33c5989b067942bb9ca19e0813ad7716a548b7847859045634729a63ec7b8f30d30c6b4216abb87ab16408409a12a4eb3343cc1f4798c58a9132759a62ee33caf17f07d2bc5f9ce11e39c5bca1932102669ee1bd26cad9770cf136366bbb42729b22ee3d46c8f308d39c5dce507a956678728eb334c11690fb0b53ac204b319e669c2a28678798c115e19b31231261dab2e679a7e6c82ec33cb3186859ca2ea116b795f2ea5cd3f2f4548c597509b57c6cc4fd772cc564f30f32a4cd08b1135d4244204cd4fc7998a3846ccc48cdae618abf9b204fdb35dcb33942ee479820d98ee07d394d95dc799867585987587596a6285644898a6085f8c538456c18abf9733129f8598afafe7286193f2bc314a29826c9ce9b86984a8a73cc2ee7299e0cf68457d692b614219e7b8c319634d773842f61663cd8b2e6af8b395f60c29c29d5f5dc2beb9872b0659c4dc628d35dc5dcc69833353f079ba650cb98dfb0662d6f3ad1b))
(br 172
(k 8 15 0xeb0af18ad98caac666c66d6f0cd86098677b6658c8999e366758b19bf1ab6cce70cd33279aee9bb2e1ab0d999e314eb1cebb86ad77364a1b1a0899c333c142679e63856f2c6c48695971456bc9fb060cf3cc4ddaf07993f37acd86f59b6ecd798d5bc304314cf16f35e7984c8c523619e799d6c186386986bcb31a633cf71d6a28d79e619e9b91b5dd670eb0bd19a3acc70cd1a92deb49a71a7063b7a7056f68415332c33cf3765af1af1e61e6d38668c55bc5bcc73ad95079a6e196a2aee0ef514c11770c119e2ee639ca37a708704e8aee3cccd1d60c11d6bb98acc83cccf1823ac3b239cb30c71ce1ceec98218a67b5ec1ae60a295630c639820db9d6a28b18eb4dce71b318e1a636663a1660d3f16f236b48b98558c31ce7054506a59b3666fc629ce18675a6e1c23ad1b5dd7f)
(br 208
(k 9 17 0x1ee33c3142accf1b2c58678b1b166384887a9822763ccbd195364758cf1ca34e638654e50c137e738d99b29b823cf307a98a9d96717a244ab0f5304d30f521e6fcd906fcf359cc71953958b0e7ade2ac394c7385ed0c318e26e1667099e15269857cf530472a361ea1ea2243bc8d9225e85483d4a92f40ef23cbd1d618e17ac59e62ce8d9222de1ea6391b304d31bf06097a639ce0ea1322f4c50c70f54dc5e85e9a962c245672543148d3642362a9ca05491e46c8d08f31413499385d109917b1972de2dec58bb98b30e4696734c15e619ca60859c5a58b1675ecc133c5ec6fd770e755c62d6f17759c59cb79e66c8728598599a61a65f8c3234e151442c57ceb18e1d67b8508bf1ea678bb98d2ac1132a4a10b789f93e6984f99a33cf53142848d8c7089aeeb795f0c68ab2366988598e1d6679ea5e82443e98e11e5cc2c62cc994dcc528a7388d8478fa5142e6b794532c5142a4eb34c19623c2f4991f4c706984dae6678479561566599a7285996f0b79ee3ad770cd0f745c9f11757c18e7a8cd1f68589f80fa6683ea16519ea2ce728cd8b1aee5ccf707d07d284cb33c6a45cc6a53728a4c9ce6c8314e71962760e773cbf1770d34ed6f2be59842d5b31c166b78b7aee57ceb0a90cb6fc2e644d7708d6341f4c7284244c50af9732842847d33444c65ace679c2408df8e799e3bc69cbd8d3ae62e6e896731c17a798639823bc304e70a32be42c7385cdd130e798d38f36a4d905199e70a6e16737e1e6366b9abe758af9ca2be70a362f261c26cc68d798e3cd7b51493)
(k 9 15 0x56ca2829d45304304f314532c5e4ba8c19af099306bfa8a306d3867b321d65a4afb1628ac68f323c3ac23cc51821ce6183dc7596723ccf0cf3cc23ccd4dc1de39d5b16615e608384d398919a478bd996678679696347989b8f334e9f9561cf33c9f89fb0619a19a698e519e1d670abe1734fcf346c316af830673982d7873860ca29ce42d7f0e73bd5b0ef1ce2fed3866b329f83522849bafe2fedf9ce4fca984fd673cc39c394bb11e2e69f89fb06af9d60a73042848f0a91b211e62850982348b997b3062e657cd78cca7eb39e62c65ecc1857ace62d8903e875ace478cd10a7099e6387b82d4c50a11667b99e17a166668628538a14fc2844fca757ccf3ac14eaf8cf34c34c2a66c9ee3ec334699ca18a2cc639c20bb18e14e69abe758af86a4ad98331d7f39c57c759eac198b59c57ce72d457ca91a92f4764b48758c759cc50a90f52ce5a8bd22c3845a8c517a5084488b0c56bc3dd692be0c53ac44cf52d4cd33c8f09fa162b61a95dcb327e2b61b25147094227e6a4b331ce70e70bd3644fcbf9a67b8638e10d336431ca998a7593215e1af6a4bb8bbace2eedf99e0eb54c8dabe23639d7f32c81))))))
(br 230
(br 173
(k 9 15 0x34eb985dcb9b1a32ebd8779d361cc51a718d5dc1375ad8d0e15dccd97f795a90a2aee69c69c58d773fcb98d98678ff69d7b02cc69d773fd971a72febdb5235228abfb363ae3ae5dcddb4234e888d99533fc366d0bd227622cd4bb2c6b5e3523663cad397f2cc3fc5b8bf8ff0ff5edb33363362f67f99e1ce9d8e798732ea9b5ec485dcb53845e8d99771958d2ea1132d6c68c6b661a96959b5fc2a670d9719b5fc31ce78b969d891770ef54c43ce19ce1de61873a26c385ad97366a287baa646d8d1a75d466c42d736841c2369a12eac38a2b4a18630ea9b125082ea2e6b5b2e216bfb5234e514d4afe14565d775ac7fb4a1771fed2b0e0e1b2ede81426a9b2639c2394a9172deb361c270c2a466ca16f45cb662161b29bb52c48a2872af635e70d890ff1bd3bcbbb0ed08fa34e2d63fc3fda50728ff5eda1312cb8d28d3b12bf8e78c49a16f4385e50ff5dd870cb0eb34c6683add12f42846bcd48c6b42342c399a264e11453945fc31ce717f34c678739fe1fe624e503c8fa2d4e12e44d2cc66c3845fda931ab58b59730599c274469d7761c6acc3af6d08cd8635770e71c2c3b425b98ae080d96946cd7b072af6e1b4e0739fed3b7e1febf83fd7b6bd89089a8a4dc694a985ba6ed9869b8639e1136bd45386d0839dab1ab54c352d3b867f8bba22cd839cbf0b196e7b8515a143c5dcef06c9ce54d110d085ab5a17e2cc66b4eb19530e530cff61d79)
(br 159
(k 7 12 0x18a1fe598d9b42bb943070966b18b1977366bab2e2c650c65daf6246a46a47eda769c638d5156c69ce1cecd8638355b30d366d5942c6a442d891b369c66da51b3286366bb90b634b70d9873b86d49a71b36940e73047d9a650d9b5ad7f0b58e0b66bf9a161c1a146d772fe1b35d4366bfb626859b0c50d796e5ac36675a363edd763470ce098d61d73)
(br 117
(k 9 15 0x5bc21ebe9130afb561767b91b63466da518d18d6cc60b42b981827fb5e54cd98b7b4ec488d8ff3660d9abed7869ca2b5eb9b361af6ad775e430caf8898c366c28a3dd8d0304b7166d99594dc6cc60afa738a19fe26e1ee286de9fe66cafb12bf8ac8314699e6be8aca762865bcff2ee3b21deb9870d536bc6245f45f5896f5570a191e31d7d1fe739375fcbbb661bd44454d7d15350cbd97f1531e6b78a18d93fcbba320beaaed997b1375ccb7b421b30e55eda12e65fc6cd770deb527645eca1b42be86a4d08b9334684d95646bc729a10b11772d4e111b1ca548d93fd4505f5533bc5ec4dd7d2863122fabcaa667863ae626e5145c8b998ebf82cd3719b564b9aee2fe684d68d09771a133c784f4ab2be819e4ddbd5f4acb12b7834aa1af61d954c39d435e470d891435d450cd9afe5bc5e5773fcc165c5bc1e6a28ab9436cccf2be0c49bf284254bd0cf18e60aa62aebb86ad53182af86681bc65cd3254bd3cd7d03e6ab9e65cccf1a1176342ec9ad57c11e7795f047b665d460b5ea99260c73cc0f3685d9386af85d5891751976f57954d110b995733c38679878cd79e6d6ade19e23c5d8f721e356df889afe5bd771c31d91766b4e1b66af96e1c21752a6668d96cc335430cf0e11ee3955325419a79943153194c13fd8b)
(br 103
(br 197
(k 9 15 0x35a2ea1823fda50a19fe6cd8d704254a29d90b130473ce197b6cc764a196f2a67fb5207ab4ae08d5b1a8885d5a95f454c1eacbaae5ec89855cf31ca34dc362455c7a8778c517218e3fcf50354a13d43564d9160971bcb90f529cf33043cc3ccd31de0c73bc2aebe9bf3cc72ba20d51f436491172d489b8ff0e7b126a98d0c11a658cc71727a8699c24a822e44c7f90b5bdcf18e634ab05bade2262ddcf34e053b7e2dd6f3cc3bc6c85b9ea395570a1869a261e6e1b9e6343d2e790f6956b515a10ab9e60d20c76a56b3bc1e6abb421aa394684778348af395451212ae31cb91a10d23dcd90624d51a4608684be9aaa28bd1452ae0ba6397231237ed08d0b526c9e64a8518c7046cb198e18e578da36432e5bc8b43c953843425e5451c21423843851331c31c55a1e0e131cff0d29aa2c4519ee11e17d18e479a612a464a306a98e55858a8a778638639a61a6ab8d497d514f30f1ad63fc1eeb5913684d28b1b122aebc9b23e82c8539b21890af384d51893046d0458638de70823c6d364684d50d91aa7994234e6fc6fda12ea624685a92e41d45082e8b9684cd06a86a9825097a18e1a11e4d514518907168495364668c517a3e9eade8d28608d29c21e6a0ad63fc6cc1b5a5444ba89b8878b5a8a43cf51deab9a65cc55ca29e60d3516010ab9a6dd913684d685786ace555c79afa3421a61a677aae28a79af211318d3cc87ad6156d08ff6a577)
(k 8 14 0x1ab1cebb95f2861535e5af050db15f45bda11af5e4bbae611b5ac8897d3661a950da116f2e6d7b1a2f616f17b1aa54daf6a5436246cc2a46c83cdd33664794362450c55cc50f3a86d4859b12be89b90f1b36fcd38beae658c6ec5f458b663fd535e42cc16b2cda92c63cd7b0738f35ed4307b8f31ce1e6dda86be86cd57063af6a2af2d08b5821edea8628634279adebe98d16f5d45f4d0ae6e585147f9a750ccd86a9e63422faac8de869af2635b355c37a1a6d49895f5530df9fe54c3fd7958c352be9a10f35656f0635175f45645f54566cd987655954c5d4f35cdaf1c118d334694a121ee08c55ac8884ddc15641ca70458cd58c156537051ac67f9b36a45cd7d046c629af4dddf15969c3056f2fa515a108db665cd795dd97))
(br 187
(k 8 13 0x1861fe798518f33bc3bcc502dda934c65ce99b30d344c6ccf70d50b732e699e6d086c9fec5873862d5734c39d132c6bf8a28f31b2698f70d33bc1ab5f4d33958b1ab66c444be8ff65c365875e4382bf8cb98a18a336d4862b42b98a297d1ab65c5f44dd452aed09111febc82faabad655c5aa767790b1b21b23425f4b5a8a7b9b30a28af94e2deab9a61a6628698d4ad6638cd16b1fe6c9e60b76a4be9a15cd8b30458cbe846ce7b66366699ab6340d51fe79b2e32e7287f8382cbb66bf9ce9b82b2d497d5fcc398d5cc65c5f4a29376857913b1ea43da113b5f43d4b7085afe5bd6b34c1b2af8d0ade79831d0b394342b59ee0f3334ff62cb3)
(k 9 15 0x34e6bc0ab2f2b18be97b5acff2e643c4dc4ed7b2d61e6be9451feb7b2e35635ea1b1a16b5145e5af2e6c3839e3853b2be39e16e7aa162deb59a628a17e7f9ca16b2be7a8859ca3fcc70d90ab31c2dc589a61b2514d51c27d87f9ee16b2bc15eaf9b23dc639e6c58ba8e889d8cd6b58b18b1fe5fc1e65c9d11d12a6c3b5a0d362c46862de9515a51451fe17288b2e172cdaf237a7457d1a556466c7f8ac9795d45cc79d9715370d7d14314315965da71432de79af616e16e7b85b9e62eabe8798e51d1354334b118e7fb1622e1a6cd9590a1b367fafed482de69869b2e7985d869b862a634d970f32a6638b79967783ccff0ac9a93cd971ee6c85c9ca2a62a6bc97f19750ce70738bb2de3dcb705a9ce3cd110a186f3545a9fe7ab122de0f56241ced7a86bd85ed3b17b4dc1e639d7b50c37a778bd9fe6956b1370b95e56306a8d350d6f65c5bc6399b0489ce3cc63afab9828abd9635e45bd7361c11e3fcb108b3cc2ac7a857cb31973bc7fade3fcdf95f17a539e628a7b9aa31c2fcaf8fb09f1562ae5ac58dcf45cef16b0b955c29c5b8abad6b7848abe798b78b79e63bcc734c1b45e95e2dccb9724dc5393e799171cf2de3ccf718e0ba514fb1433fcd91453958b684c1))))))
(br 224
(br 122
(br 187
(k 8 19 0x1822ac62d131ab0d330ec5ba615762cb3b665cc66c334d330e5cc514879132e65588983ac8f20c46ccb0cf2be4fc8d96635e57c23ccf0ab19eb38bfa7e69b66408cc853ae66bc9b9671e32e660c89b1616766c46c9b9a75cc2ac63987182c58549c2d08bf834cbf8f355c53b164dcb985fceb2263cd6703cc6c4eb665672fe9fb665b87983cccf0cb19e87ace2262bc5bcf309d9a63ccef0d30d32ac5b8c743c478b71e6a29190d320c34cc10ef2ac5d8694798fa4643cd9b28c34db30f32cc28d1333d8b0a31a6176608738f74fcb3830463b3262c334d298d5143bda733c514c38cf43d7318b0b4966635b31f31a72cd73226bfad606399e758d31ce1a646c34d6f2d40da639c213e13e304eb0c12dccd15718e3ac548739820ba5a819ed989f182758f3334b902ec5314ed9887b0e304d54440c762ccb85589f59cf3021eccaced98c6afe1aac596660cff)
(br 159
(k 7 12 0xcba8633642c1aa698e76cc1c36ccb760c3547b89b8599aa738ef0d51ce2dcc75ad7f0638cc982c197f30e19e3fd8d19730630ec69e6b3865ccd875d9b655df236684cd997332638cc8f35d40cd70cc70f3665831370f346c334d5635b305b9b360cc10579e627c5b8e761d73)
(br 117
(k 8 12 0xc71ce28a304f318d4ec304c5abe15332c2e6a98bf86f57c9f1792e631abf9ce102678bf84085d92630673abe18255ccf31c6fc31649abe79b660629cec68b7a760c134cc6abe2de6646cd8d236c186098328a4d9722f4608a930627c27dbf0b933c51460ade7986796f2fe57cc18c131cb715316f17533c5bcc10b79a6635532d439c1b4b516716a4898e18254862c489a666419e4496a0c730433cb5174b9062ccf2de79831cc6b66af8b78a730427d5333511)
(br 180
(k 8 13 0xa28cd98954cc687b58d2fe6a4c4b16079a7630e3048dabe182abb160f71e633d6f2f6a181e6f1b163548dae6d0857c73afe34a50573336699a931a3dc634d28365af19ed99e60f370c89b12282304c498ec58549c20cf2163cc89b162deb9b425b8c48d4b1a30eb98305bd36e6cc39e698e1197336deb5221e1c2d48d499e19e1ee6690f66c384ef63473c779563cc5bade15e3bdbf0d343c5146a8bd1732e4cf68411655c8799ed2b1610f2ac7b86996e15e6586098e3bc2bce718abfad61b318954d8b1a131a624c396660c14623c8d861d533cc54ccd0b35ad8b65c1820a333c598af3546c8e162c1362cc73982172708b50af3642d4cd65c0c13649b31abfa861ce1526c8e15e4ff)
(k 9 18 0x2be31a57cb59a618d34d0b05d9aa7f87f9ee31a738af8ff26c28430eaf96f364739e615f59cb996b31c35424cf31ee1574445a8c198e7385ccbf98339c26c379ee5b83cc2cc65c5d9164d8c735450ce71b21965a9fe2de2d67795f0d30d357d0b1fe39c3dc778e750c01b4a770d8903c94ec3ace14ebc834cd78ef18e378539b2c58d78d7ade29ccd9a50b961d9705bdaf3549b85ecd53165bd9b0b7b5e698a2b0e39c8b05bc7789a698369b22f462cd5264f316713631d73684c10cc99b59c6dc2bcb3b062cebab2e1d75ac70c608cd6644dd893360d91722f4668cd982b582ad0f44443cff73c055a2643c77942b58bd1820b5a1ecd8ff54c54d5731c19a1e4b90b5982444d994279b1632e60d791cf18e66c3be19766c1ee55b4ee7ad66cd8b07398e43d830b92ea2dec19e61423641566cc7d335955cc65cb78d4af63ae3c644c79b3629c509b308b3059b1972ac11679a6e1f366c55a8239e5bdc35ac6ad7b2bec5862da51e64dc3fc5ed6b70caf8c685ed4508b304f366d671672be66d790f318231cc6ae6d0840879b6619a888559b311131c444f32d42ce898f71e65b85a8a18a19e6bd8bc97554c2d428d4360c2d5673fc1753cd6f06395e5d57b0c70f32dd730b760d410b52ce16a2f46096e37a664ba98d6cc6106ccb9aa62a6b795f6a45bdbf0f32dc3662ccf359c3647b8c160c6f07face5bcbd81aaa1af61feb78cd8bdb66b39e61ce3ccd9ae60e72acd98c160c43c60cff54c8b6bccf)))))
(br 98
(br 91
(k 7 11 0x1c239c102c1851ab67b8c7116738738d924411e6c8e73dc3dc7099a59826eb99ce2cc59cf302e4d92ccf74fc6646c8cd0d92b66a85bc9f9b228cf725c17643c5e48f27e5fc23c87b16d986385cb322ee9b91b56ceb0b5050a266389f8932d45089144c519d61467b8d51e6678264eb1aa17f1224c8cc97f6a42ee5f97f564e7091334c1)
(k 9 16 0xeb0eb33d8d0cf0993ac609a635423cd911b3ec1824c9ce1326346346a8da708678a99833ac3ac5cd3f57c4fd0b1de2be5ec54ccb11e2f2ab84fd375fce731c2e659d3f1671734fc9b98b3ac62d6919e798738d319e0bf9ce0da7bab623619eb99832fe758bf86d4fc62c3dd531a946d6963442c57ceb27e0b38691427591e354cf1f62ea5a4cc83eb7a2fe9f9ce638364f70ab166678cb1a627e75847856d993549b9cebb90231a276c5987062cf3305cf0bd24439c22c508c311e698c31469d9724b85e82ccf30f33dc67972b386ab2a0609ce9b82f4911321e4d50269821ce3bc56ceb25c61cf30f759cb915459ce11790b92e634e6a99926e5bd9715b6546cc9db161de39c79b0e3e8668304304b93accf1aa2be6c84fd8d3ec5e4bd863ae673855cc734e2b6e79c22ea5e4cb8d9b165ec6646fd8b59c4fcab0b3a7e1ce608cd61cf324c2e66c85dcd3ae631c679c20cb56c31d7339c1cead86793b1ceb99d60cd33c31ce71b211b33ceb19689811e5c9ce2b6172739521aa2f456c7d3642b623ce724439cab19a69902d08cc834acd8c15dc665b32a65bcb38b7af6cb846da51d63058317734e1cf3058319b2eed4837acbaded08de8b78cf68475b2a0b31b333c6098e70d995cc5cc3ad95073b52cdafeac8708798e11de558558f70e131c6c8cc996ad8186cd87d23c659ce2b638456c913543ec54c54d5b3dc56c2e4cd3bc56ce708dae6bb828ce10ef5cc5fce74fc7b1670873bc126126d083bda1174b91a9342488665732feac9ce3646a46a46d354669820d54fc5cc5f8af18d3ec659c234c3644d8cb22e21c4c8bd3dc1166a53f0d50eabf8cca7673859cd91ce799661de384df90f0d0b7e1426fce121ec583dd8b034b167999a21e3cc7b8ef6a446c7b8cd1ce3be798559a9172334ef1a919a6090f5cc5d4c18ccaee3844fccc91b634634669eead831cf30698c73cc608e13556733d6b))
(br 62
(br 254
(k 9 16 0xc30c3a6e62c1b4ab13f46cbb1a10c4a7e1a46d09f96b21e1462dcd099ecc8f2638ab236508d9b162dc4dc8d98619e59857d1b34c1febb9962eed086853f1ed1a1664408b71fe60d5b1af2364fcde8f6b422366f4816ccc72a45dc638214eb18e68419ed9b162aebbb7a0d32ad69054966c397232e2e6366c5b2a31665da931215e1894dd3f0f7204a10ff0ff624654b734ac38ad831ca119456c811a761da11b31ed61c56c6998e514990c58b3b0ec4861dbd5e462cc3b4a2ee4fc31ded30ed09726c865da90bb902ca8d48d2aee60cc598732a708b48af9871b75a4e1624b51570abb1660c5157733c16ebb9d61773acabb420b719e514444eb6f45bc8d8bba8a2e6639961020c75ccb716f32da1284514514514cb1452aca12243fc4487fb4228a204659426c8d48891993dad09452641fe759a103ad6723c4c8cb16e30e2ada15dc5d4de98e5c8444892d4e518715f31c558369a118b352166ccb660598dacc9955142cd875dc0da5981b4c76cc31c2ea63b66de8d795f156d08ac8ccb66bb81b5771676642eed2b160a12bd95514cf0e1ace19760cbbb6630665c5d4ccb66b98b996761d3f05b9360e731c31c5d4cf39431cef0cb3dca10e1352654c496a0caa7e63873a1e3bc9956cd5)
(br 242
(k 9 16 0x1c33fc54c624cf6cceb0cf16b12e5e4ad8cf3bc54ceb34c1a656c758f72e42d6adaa618e9b85995b3fce70bc97233662c62ccbb52102ca8205770b762cc1b322fe5dc2045bb16a28419b70ccaf288ab6758a29871bb0c34dd413bccd056c59142c48d48b492228c55aee66823cb531c5385d86799a2d46394230e659022be62c5a432cc5b5265456c9f98e40863828ca1204888409963695218b27e5dc624bc977177196af867b16d9987039d3735e59836996ad9522ee624c58c587f06793f1b4ab30e22219e518cb16ead95250b320eb0812ec1e4c71b49915b1832f262461db71a957c0f76cda90d331d8b5a43ac3ad8b18e1962ac2ad6f35e10a67906de97270819ebcb2e132bf8cb97f2f260caf0bf9a6ca8b79370b4a326bcd32b6c48b48698ff56d870de99e1e66fcb785ba8a6bc6f4bb847ad26bdb334c2bdab16961d8b18b32a0ff66cd78b798b2dceb0c597966c62c9bb5e678cd9af1fead82655b61c2a6598c49722a662c5baf2b49ee1892dc5dc3fc57b12d983fc63b12ad8d9b062b6ca9874fcd9)
(k 9 17 0x54c5c9370b9464265450cc9662f65cdb317b515a10709a61a62bcd519ab48668e11561466a86a8b93653f0ef0a99de5acd30e71fe5accb05d57f2e4b70bf972354b356c122122779a62b67b83dc6999b3fc5b9d6ad9ee599a63ac1d67fb5e2e670cc3b42ca8d0ab25e8684cf284684a90a99a651460c5ad453dc56d3f04fdad5ad873645ac7f856cb9b2ad09591a1514e509fab23ec3bda1145394514b49ee3accd26c34a3bd5b1871695cd9b0b493f66c66c9fb4abf85a5ad187694bc8b39872b6d097565c342c3b322b6c1860c6bca2ae6679a1655cf0c48bab2a60daf1a5312654baab632a32a3bc990e51deba872b362ea2b6ca99e19acc82dca11321325e9d7088b58d98af5fcba98915b366c1a7e2fe2ead788d8d29fe19abaab6189306559b30e71226a8cc99a0a1384a91893653f1b45d466446ccf27eb99670cdbaac48a2af21ce5ac6259b0e75ec2ccff56da10bc9a62e432e5497f46c34a6993f3646a89f99ab498e0cd30e6a8c395f364244284cd0a1364548564ca8fe464bd0ab945684b933c34c5e8a90a2b425c8cb94533260cca99a7582bc1aa599b23065cccd6cc55855972195335874fcf30cb1866c430d7b2ae352638738639562ae204cf284204d09572a428419e448b7152265dd5141d56845fccb9875a4b9026ed297631ca1204488368b926434a36b320813323fcc38da654d095270833c2e4e54dc34c6787f9d68d877ade5e89b855b061a577cd9b2e0ab34acb9736842acb9b2a156cc866da532e2e6ca83dd6732ad0a8a32a6858706d0bd172755a116b1de6849956cd51111b36a43fcd496b1a965c1b3204224b71b326eb58d59b3565e316b6dc6cd5f665dd11332ed08d0aea336336adb5a15b6b58716b16b224888449fe6859533577)))
(k 9 17 0x698b49462ac4c8489450c72b21ce7a4aca8ad4857c3ac991666984c93716657ce72e4c10a2b522b616b56cc71d61d65b8ad9762a66583c99e7083ccc7196182679725087785c9372be0d32e4f309f19e77b120cf13e7789b99b2be73b5213215b5e49bb360ff6a58b3ac2366785f9d61666985f93f0990796a4b331c508ad8d8bea5c83fcb916eb49c25a819640b520e765cc48c132aac89b8639ce1821428d9d61663ac779a648831c132d98b49561cead9a6489725e86082d450b1a5a4e108898b6a4912cc658489de30e44ba214279862d410932bcb905f8a122c659692045041b42eed98ab2b6489c2cc848865818b6bccf22cb93cc448479de166409a62d2384608a11027b8778e13ec6540b722c9107dabe5c84896a102448af8a9902664a16cc16e448810b72e450a8a16a2dc2ccff0b54455b048ba2332889827599a30634c34ceb0538812444c8ac8da304d9026559304cb053889142608738ef0ef25c609222b20cb9774dcb9ab260829cc11ce35e5dcef24459c59c914fc6d0c10639de488a156cd50d90a10ef4fc21c909826a84d2e43525e87982dc7f9d632e1d6c4995564bd32c2ac10a205592f417a608eb2644885e9526987b8911a61529f8c116909b304bd3641743dc7385dcac92e6982fe4c8a12be62db33ac2655b2f4b90eb13f18b286758c31d13cc316e89de7f83dc4fcf3364204af98b05b9e630c9ba82758bb8c5ba277b661f63bc79ad627e13e2dc619793ac4fcd9444cd79465))))
(br 188
(br 122
(k 9 15 0x70ad210f56c778e7145316b4b9e3ac1ce32c6bc8f73ccf11b0e132c2be7585a9ce60869c8f33cc498e19e35eb395f3cc36421ebb9a63dc1a632d5b39c5dceb0bb99b0e73accb9962ee4798e0eb23c31cab8cb6bc2d447aee679020f3664316799721ce2864d833d673cd450d318236467833c970d30e7305991a6778eb19ec58d92e42e43c8a916733c708d95146f15f46c0e756cafb5e59c5dcb998b2be3798e0ab43c1a639d0f2be598eb06691e62c4d99e17a3846685e8c539c3dcd90bd3ac28ccf5dc33c33d0b10b66c7395f31c816843043058307099e2b66bd8769c1696c5451a7386d49ad66c3646bcc76248d8678cd1af3b2d28385bd2d25dda91bd35ee89ad62c2e4548c11c2cc86086c8c743c2bdaf1ad57c3041824a87991629cb90cd2043e86c94267b425b82d553099026932608bb902698304b531c16a6399e16a18e679c21a63cc738d09bd12a608bb98934a5a9720b53cc13e5c85a9021996c4d09bd284eb335110548cd16a6582a4e717263832ce73040ea5c99e0ad8b32d40fa5995263823c5196a679c20d0952b495b19e2e41e6678bb2541b4c1364ff)
(br 98
(k 9 14 0x1970d31b2c58e8982ea972073daf62dd56a47081e46c8c11bc70b4a31611362c8d9375dc2e6c5b4e1e65dc608c5ad25cc9bb2e1b2385876f462c1e6c3b7a30e4099a0c733cbb8268cf3041721626796934cf31bd04d1e660854da90a98da60dbd1720da6099e758678678b49725fcbb95637a8c85cb0e35209ad09827382c4f716616a3dcbb99e1663322a6de96333cc70518da759c22ee0e1306de8f75a42ee7099e61c798779821627599abe8162758ca1e637a589723846f454d696c41af6f58b744385a52be3bc798e72c44c83695b38439cc106d33d990679690cf0cf32dbd3847b82e41b21b47d6f4166639c24786f47d172659ce19733c43c5dccf32c4c85893b1ce5dc638162de9d1352695af33c8f3ac8105fdc33c2d49b10d7b52e88b48d48bb8588811e6ecb327599a1a95a4e10409d61973325899e744708bb854c479d6588ef1e666b7abe85c9a92ea1571b25cba219e2e5d90ef73c7083ac79aae67b1631c30470a6e46dd501ee478de31c609723cda505c8ccba64dcef06691e878cb9731bb3bebe8abb1667b7ad0b661ee1ee37a2fe5c92e18e1023e8f6132609ce3346786695b06699e2cda107b1ee33c66ad27080fb204deb6617260b3266c335a10cd1b23058b3acb7)
(br 74
(k 9 15 0x1533ac214b91de1de1ee2e45b85c9a67599e11e11a111174ef2e43ac12675b423cd4511b11b3ac23cb50990679e64985f4ef1742be7587599e5b9720c58996a43d24f8cf16ed289a23419e758ef0cf1de4685d6854534cc10f33121ee3ac624c39e6e887b9023525149907b8f35146381bceb0478de7b83780b23799e2bc8d3cc39e7b95f0a93cc5d0479ee3ec812e5a10af82e4f33dccf2b617a758c49827f8608eb0f319e43c7fb7a889b23421b22cccbaae26c55d7733c2846c8c33ac608b107d31dbd06c8c16a5ad0365bd1d634ba23320d97a4e88c1162de9b1342a28d08eb1822dcd69727285f8d318e3643dd7710f0f72fc342519de0a91b25f8b51a531cff0c72dc3bcc31a6ad87b8579a61a66c86998eb482fc24d5f13e638d088f4ec6c88884fa3626e4798608f2fc598a318e7f8728c31a12d25f96e35e2ae69d0f2fe35eaf9a6758d09573ea35e0a9685451b316e51569754745ad06c9fe2dc88855d8b684cbb7a2225f41b2d996330635eab91e6b46f597226bb810a478de11e284b71fe2bcb11a50b97d4cc8428a9684d88d0ba232e68434c8f7546ecb38b199737659c6d051b5e74cddb06de8adb5a1466851331c1267f8de96e2b6cd8cda222ee55d7d0beb2e55d690abaee5a4af17b57de533ce1)
(k 9 15 0x6d6a4eb1ad15b1d65a5a93041263fcb111117234c4dcb495f22ceb1693ec172284589d67b8bb888ad27999a05bb36d89a918935aad86c4b50853625cad27085b91111a03cdbd3fc3a2de9724683fdbd684f29b20d31e631c7b8759ce3126c9725e83fc14261962362665112be7587f8af9d67999a328728d69a9334754d29192ee3526c46bd99514eb0cd9456bcc4855ddd35ecc99e1bf17566cbfb521322f5a50e1172ccab61ca364364cf2ee2fa26eea8b1937365a9056cff66c3fdc32fa61ccc99a1d62fa46c638d9bbe2add53847a43343ac6cb36ea8e5515a10be95232ed89a511b31c2a5a10b93642dc7f97d34258851465d7d34c684f730e66ad20cb1764099e19e6386796e342204d90d90d96241fe6cb4231ca9162de8de8d90d92d458989342d4818934a2e6de9a76ccc39b2d09720f1b166956918b16e3127f8878b71fed39116f46fce18658cf1fede8bb8ab162ea8d995b31da1385fd1572ce60cbf8625b33ae1fe2dc88b86678162708709522e4cf1571d662ccd5f4c38be98717d1d6204cd1b23fc888368c3b7a70aee37a34ee189bb5661cd68c39e30cf6dd9b0879c21263844c9de2e59956c54c8d9450ff0e1aa6cb8a998b5f439c77842d8b385b31cf15b5fc34d5f66da91bf0548b93846c85599a4459730ede846cb517a3641fe54cbd0b538597066ce10e13fdb12e4385876b5697947d))))
(br 212
(br 122
(br 127
(k 7 11 0x1770d51b26cc31d631bd35ea9b1616ead85a88d8cd2246d1a51e4609aa2f65dc2ddaf0c762ce12cc15f795b30b362c2cd635fc3544b9aae19691bcc11ce32c33ce10bd9753cccd0cf27e6c8b48c68d79e6678c6a7e5aa8631a182798634639aa35e79846cc727e305c32cc33c4fcf336567)
(k 9 18 0x5a49b86ab2a664c497517327e56cbf96963463433cc6ad23ad8b15f15f6bcc58c68cb5cc46d7b3125d4b398e35e2ce679691754fcf30d30e73ac56c39cadafe2e69fb1a173634cf1532160cb56ce708f33c9f98e1d634c265992361a66a843c75b326598b5dc811730b9aeade85dc798c72acd68d9069b7a354c11bd1bd3cccf62c2f4314790ad97a548b798b365953121a60ab34c6384899e5e8369c211e6c8af9772e66ab1a13734eba98d3121a75d4d698d5ec3bc3cccf13b6bc6b55f39ec59262ea6f4b79731ad5ec1776f4d319e35a638eb62c2ac3adaf0cb4ec3ad5f09115273b2a31650cb386bdd95cc57de9634816845cc132c695f5fcba9890c762cb38a18baab657cc59732ce378bd8e8ae6624f30d7ab626eb397f1e56343ac69b16bb86346bd955cc6bcbdbb233642cafafe31ac49bd15f16733c2e657ccf6bd8b1891895ec35ad786795f3ad8b305e90e198d5bc1ced78c68b7b5e2be63b2a66c31cc6b16b9875aea3661c25397316f6bc62d371af56c62cc6acebb98975c5dc6acd397537ab98d79736343c6c6ace2cec48738b79a73cd4309db7a26c2dede9e65dc638b3b1a6b58b684b70b7b360d3354668d919639c60860acebb85bd430bd2acd30d33541aa6997646c34caf16e3cc638f762c0698ef62dbd684c15a470c1eeb49735fc7396618e2cc31a304ef314bf96756c70ccd99531a1452dea08c59c2cb869cdf863bbe0daa28d29b23d26084a8d90da70b160dac4b7a2e65d4c496756c70c172b4b162f60d9182deb16cd98d2e6d085041b4e16645cda72de37a43cd2b16bb99e1675dc4dcb9b1a66c1ee5bafe2fe304e74fd6b))
(br 98
(k 9 17 0x1b30e70e76ccb307ba362d6b7ad211b57c739d61a642c3ec698ef5ac73a7e16619b4fcb59a658cc10f735e16633d6f0cf2ee778b4afe4fcb346ceb1a61a66c8f31ee3bcde98e28c564f316b3bc758b59ee678b59a14fc9515323631c21e598e1b5ed08ac8eb5dc46d691af15954ccf0f305b9d68da7ed98384cf0afafa5bcbf8b73acb4a321d619ebe81d77a5af5f5972d63aa42cde96b34acd8f48d3b7a2166959b0c7664bbab22de5ecbeb4260ae61975f465d6f1a6778f71ce2a6758b7b76d78bf96f236b48d39af684172b596f4fc3dc778b795316e7583ac8f39c25c599aa2ea32ebe8b9b1a5ec3856f1566787397f1d6664c11bc1822fab49aa3ec35e336bfad21ee6793f39c54ceb26c2dc2ad0f0cf0c1354f704796b3045ac3799e4fcef0af1522d4698354913043053f39c1de4fd731535bcbd97f3acb11970cf2de37a5acb7b2ebe8b7aea1de1d6baae61d616f65cc11aabd9e6a1831c31d0f1f6342599c21c233c634b31a6364f703c8cf1826386857d1a163433d771991829f9a627e6c9e62ee46c2eecc96e336b785dccf2be05eab26795f3cc57cb7a76be9d6b383427985b8f33dc709660da091354ef0f71762cc2ecef18e708d30599ee3aad09b21b279ad22d23643544f8af1b27986986ab42334639de60816a244d33bc21eb58479533bca316e0d33bcd51820d53041225e8d0926699e62a615eb49ee6785b8af9e62866785d9a732e57d533ad8b19934e1d91af65d7518d5ec63463487b32bbb6602e663977654c6b5ed391b6846cc31ad7b4ebf84fc77b1a3dc7397f5ad5b)
(br 74
(br 114
(k 8 13 0x2ecd91a63ac6083acc319e6b434c678c1134be9bd2c44fc10b1626854533c60b1635ec489f95b5fdcf02bccf514bd8b50cf3166c85b9d635a1d6be8758b31f6ac9824d844c6986996630ceb0eb19e0773acc359c3acdeb6232a2facb96a0ff764de9b21a6c5aee0af5fcb39731262bc6cb1609a5096733c3165cccf2ce3ec7b15f34219ec592e2e662c57cfb2a617442c4d1fe3425dc9f84d2fed69661fe33662cb996e16ebb95f2a62a6684993ac69cbd8d7afe624b9ab609a514174b9304c7)
(br 112
(k 9 16 0xc72cc61b6634de566577079336be89fafe186146678698eb2642ccaf65c5fc6bd5b2e65dd950b915e3dc0a156c7918d2e69f98e3ac2e42c6518eb31c2e4d32141a6478b92fa54863977316634d968434c2e4eb0d35dcad8910b57442b25c8d57542bc31ca10c71a65a8698af2e5e50b116a2a89f95b04d33c33c5a8f70f2b1a69972354790c6b322046a90a288579a12fa54c2bebf91e2be2bd1b0f72360b55f47848134c34cc762c2fa439a51665b84285a85ad8b2fa6845ad8d6ec62da518b15e5991e34a2cca30599a63dcd296e5c862c5794333c364b3355690c59a619e2a4a30a943c5dc33c853ac19e5482a4cf166b593f31c2dc5983fd8b31c578678b334c14267a1e3c8c49a10d0b2ebb859b166cb7a046cb515e5199e18675824c7b8af33cb30cf36423c3ad7d2b21ee16633d7d0ad9eeccad62c654c519fe5f833615e87946132759421467785ac4c8a344c8b9661667f98e18e33c3fcb30a33dc33caf3546d)
(k 9 14 0xde9431671673cca1a7e46c22d8b3ac1d65c9ee18e0f31862e97210a24c62cb90bbb425f4a11a15640dabe8b9624eb30459c264b30b79665b9433160c5b4a5c834a6786b2e4913cc264f70d091e17219e2d48f0913cd8b0379a162c850892644fc5a8971d633d433bc2ce5389f96f50c34ab38a9a8617a5988f3ac15f694b712606b2dc67846926799722de3ac3ad5f3ec34262ca98993acf70cda862fa5bcbb9736844c84f953085342a28a998e1325cb16779826982145dca30b11b4cf04d8f2b485dcd305087925cc734c518910d21e4d32bc15e2487931c3699e08546c57caf0f2599e61461e4b386d56c1eeb49f608934c5a4d095b15e488679ee08f2d6ad96909114214222d8b33cc73bc2642b22646d2d67983904d8f35148d0ea9222d656cc70b59e636b12609aa11e2ee9f8bf9770a99a64cb662ee24cc113b2a65dc5bcb19731562ee8b8cd8c5aee67b427b86088b8992cc34c5599eb585cd3b1865dca9ab21d61eec5875a867f830cacad216b0c73056f0b36bcaf9696843fcaf9d60a315f27d890ab5fcb9a7e7d86785ecc599e57c930cbb1262cc10d9b129f8b798916766ccb8d5af63864dd8b18b57c62cd3ae6d084fd6731615ebd9773fc3dc2e4d318b304598cd9734fd6b3ccd9)))
(br 62
(k 9 15 0xd32e626e665d3072aea2f6755776bc38466831ce119a36a7e1ce1066dce15a4654625d53863867857d6841374fd7f35e2d2684eb9755cc5ac2c5730ff162bf8bfb9e3cd4317f0eb8ff74d975dc1aac485dde11e13aceeafa2fe62537070bba6946bd7d2eaccaced985b8639c21436bc3ad6733c3acd92d25dd1917d0cf2fa66ccb96f6bcbd8cdafe0af5fcca85c8a90f7334354b165d6917d6854519b166386366ba8a2afe3fcbd89baeed78e185987f98eb3b123c235eeab422d65d4bb9893362ea3fd9974d5b0f70b71531bb26e6798b6cceb0cb12e4fc8c8859e656c759a628662436e55afe36ead9ce06cd695fc5f4bb99e2fe9f98b2b6778cb8afafe5143662dd7756c56d7b0dba8a57d7d0e59772d2d9b167599a16654cb394333cbd97f0cf166c5869aee36e9f95617730c33cb315331c69a322fe15f2cd7759cbb95f3125fcbdb5e06d5fcc4a7e2feb48b48c71a614267b16d98bb96735e13735ec49692cc3fd7f11b5ed5b38458cd59e331226ee196909baeed79951695ec166b49af5fc34c578798f74dc85b361fe16ea2b166cbca1562e6173366778f362cb3aee0f1afa37abab2e6546bd8905acf36f58b1675dcd099e0d98ff5d4c487bb42d7ab61a15cc6bd771432e6684b588daf62e658cd9aeecb83ad772e610f1d6bb8da3c6deb3234a57cd78eab426f5890cf18e34c0878f75adbd34267956342d9b16708be8bb9951592ea35e4cb2e624c59120d9ace5ccc598e2f662dc30a917275b4213f16b23632c5b942639891773adbd3946bc342d7ae662456cc48e5342bd86cd772de2b2bd8ea93734ed098965c6858b365fd)
(k 9 15 0x5590256c5dc284658da5886988b3041c25795f3165c817ead9c2182698b92640e12ccc71960509ab5f4e1172678f30a18cf304c59de14256c5c8c13ac5f4c485c9c26996a07b99673865865ab67584c98e0b7244224ab2b669826ecbafa14226e77b1262cc104c95b34c639725e856ca1ad62867f858afa62c33c2c4c591e32c1667f9535145fcc59452dc3fd5b0b1304eb08f1961fc4fcab16b2fa5095b2d270823c55a86136c58609662e4509e666873863a7e5a434d5b032d671672fea198b6cceb16918b5149f8a18beaa6758ab57cbb9af2d22fe9f8b48eb3ec2a6759773ddb30eb34c34c57c7f9d65dc2eed9a7e79861ab6668b398b0f71dead9aa2ee1ce23435e7d9aa09b355432cecb89b8234eb6bd890f30d30d55acef18e3ad8b0bd1e628a26e5acad98e738154bd26e758286778fb2c41fe588b72be75879b1666bca6082045490a1323546d065cada6e548744b92042cebbab24681b4810b3ab25e862cbd6242f43046d26413f3ec81335e536465)))))
(k 8 13 0x63462c5f4bd0b3b3262c694b917a67833c5798b514e51a53649505dcad8c11a65c87444692275b320d2de98a12a2d25ac5b98a0b75a4b116a3945eb2a069a862ccc6b5a3166bd9518b0b917a5bb4a1d61a63ac5b98a305993d4386d78dd99735ead855d97067b2eb3836454c7f9c27585e8578fa1b2304588da67b16de83bc7a8bf2dcb588334c57ce709b99e0b399ec49ea28656ce71b4c1067833d8b34c0b762caf982758ba5c860c9316230c5b85acf534c798b58deafa2dce73141660b731cab99e3adbd0950b398e2fa7598a0be99ecb8b3b5e2225ad5b0cf62ca11b4e166403d4cf6f59b0ecb2a625af62c0fa629e93b21bf2f5950cf32aea86f46ece11eac5b12635970dbb5e2366bc778ff0e117aa197d65dad5a5e5)))))))
(br 102
(br 125
(br 121
(k 7 14 0xa14fc4693f2b22b81526cb7e498286559b22e58f2bc24d5f14518e3f85790e13f2bc97063d3f18f50caf17d57c8f09714230c63825c304c3926234b316128a304a31421122e4608a1614284c3354ff023c932d424c1d49b12e234b90b911e5484996211a5ac5ecb5b7e2d65bc30a5ecc3a7e468933fc23d8f098ad64fca190e5785098e1750d2448ab9620895ac4695e0895aca9032936608b7987284c33bc23cb7)
(br 108
(k 7 10 0xb597e7c93f1631172cc9f89fabe3d84987c9564285d8498ff2fc5784fcbf2ac25cc711b18e2d27f8af30ca30bf17e4fc931172cce114313f58c5995657c2fc1b4bb3fc2b255d851d60dab482bc892be63cc39f26191e09f966d6812e7f9762fc810bb0892fcf91b3166c285995631cd5)
(br 119
(k 8 14 0x18258d850176b59624782c48f1735a4c2912b595a5bd7530e29ca182c48f63ca304dc6526cc7863c56ad6479823b8b0863d6f18d4dc5ccc6a8a58463ad6578c285d98f304a10a1b1e2d6b08b5a6e31e6a9261c204195e4391e18b34cd508f09f88f6cd611691f2a28439aa4985696917d1975acbf96323c5a4b19aa61a760be89323c304d555c35543064d7d23c23d8d5642d2589871825c84995928630c26cc687358d2f2c9afa1f2304b49935ad4545c304b78a2b662de14624d5964c30eb0a7e30a186a08c2a7eb1817b66cb4a7e304af16916f3acc350cff)
(k 9 15 0x4c54506d0b7204c2ad217e20453840b8228263467593665612be33a2845842859931ac9a8a5a4b30810590c690256b82988126478ff2cc2ccb105ba622cc2d23d84096656b1a54811e4991a3fc1645a9610ab5ec4ecb5b1a102b4ab2262abb0a0a7049afe5bcc323c3141025d95a214538b12bcaf859d8f14528655c8f08518ab786755710aaf8408c507915ad588f2bcb7055c62902356164b5152c68204c51672b5612fcf90931610d52fd0b0634b31632fd6b0bf4ecab069ac25cd5f0ad2c67fa7e708a18bea4226e35557050cb72bc2fd73069a2e3269d8d0ad6bfa8a15e15ea2857aae5156b28635eab95f27e4982aec297e50858c69aae16f2ad21215fb1430e6a86bd82dcad55c1863045baae3fd8527e5882bdaf0bf55c484355575fc67434c23cc355d6f05faf6a086a8b798217e5682a56f2dc33ab791e0a13045ac8f16e57a8a17b564684c9a8a2b2c29fe2fe1633fc498bf5ed3f6e45cc1cd1f5a15ecac81feb78932dc8d1e45c8895142aee699d023caf30c55c1fc712dc564bf2b4f905889a2b4c1059cbdb66a08698c355d851953262163fc5faf69fac215a29c1854fcff2c42b410a599425589896e12e6198e728ab93f0bf91e09323d8f30c1263f83b8a1b064784297e1a61660dfac2ce9021025cc7f0b93945492655c60abe5b823c4994e1a76ac2cc8f18a18a23d6f2dc9f8314b71865f8634b79732dd5f4ec0ad30c5ba8a46cbf9862dcc98cd92615a1663765fcc3515b359c0b714ec9afe9d816e16ec6a8a3056760c14616e59b2660c1dcb098530d6f1b34fc5d40b6214b710e366304b129c61a8600fe5bb5623c53847a7e59b6630d5f3fceb))))
(br 97
(br 119
(k 9 13 0x2862867f9792b61532b65e987514988c12b661ca10cb1fe2ea9b85098ece8508b9a8a106a9af22fa564c565c4c450cd518f0614a1112c79433545d0b9b3a0caa18665452a650ab230e30e5085dca12fcff18c224bc861c9b8ce2bca10911426294310f1770ad942368c54dc54cb195b61ca30419fe1945d4a31ec286328bb865284c12ec6cd0f43c7150ca993708358c58d7930e0d30d220c910ba8ba97ac7858cbd6848914108b1a456d872845d0e51a65d45f4bcaae18d50d7f2c626258d871ab56c930b7a822de5fcbb9a643c654a996f66c654ad96f4dc5049bac62a68bab206d2c654cbbb0e17758ca9865d7556c5dd874dc5dc5dd6320cff23c5cc304c796330ec2890890b0aad8b5122224305536141a690ab62ea17a4d8af1852d53715b30e17330eada421775cc678c3b0ac78614cf2ee56d37285c117513717eab8d224c5d4a133c664699692eaad85685686923cc15e463cb796319b12134cb1843b0ecb8b19596145157917d05d90634d8531a61cbcaa61ad342c399b31aada622ee332be97b31a35219ecd8d363c5f56110f33634d790bb5ccb1a8630a2e60d269aa61f223d8733211ebe87c847b0eb08a9ab60d2332ad828c6791ac2861d5b5dc22c4995b3e5373156b)
(br 121
(k 7 13 0xfee1aa69b9fe2e64f85eabe0d2b782247d35461cc785babe6c84b95f2bc1a657c6c93e13e47811e5e9a6364cf26c5e43553111e16930ec79662d65f45bade1aa182ac9fe2e657b0a09f22422427cb312e6c8c78305c32e6b78b3abe759961663645bcc71672a6156a19fe0d6182758571873649f1992fa4dc55c5659d14c354691826786757d1feaf9420ab2bcaf82849f23c2ccb70a133cc5)
(k 9 18 0xb787d1662bcb182b54517e08f55cad97b05fad663c5cccf15e32d4544c32c4dcad1aa2ad0b0b115230a608a18bb8fa4481b42b2515d96757707d0b5a8ae68a2b3ad085485b88f17761cafb3aad85bd7b242c296608f224bf16116156c23cb10795dc5841f5771621a457912569fe1fe0b342c7f8f22f4c73940b99992d2a9926678444b599ead9570a285f8af3e429ccf34c478c745c33c354518888b230a988888a32f232cc38da4f8988cf26e5485386ab1e3145688f26e7c85798e878a28ab855946ac8931375ac284c718508d12659850a626a8499592b65accb42ce10a9ae616123c9b96163c6dcff1b7445532be2c2a1823d7d2c246c9baee0a154cc767419d5f57f18f50c8d8bf98e3fcaf89b823d9d57d610abafa57cb48cbb1a17665d7354db30770fa0ee1b48911b1a443c9b8b996e5983497e1fe5bc59d7d19b5fc1e57332c2243486346920c3c85f4691b45895a1063822facc9371b490942a2863d532c24dc63c674d9aa62a663ae657c6cd5709b9660f25684dcb9b8205396e7cb3a5a4d08fa2ea664a151431eb9a863363fc23d372fe1422dc478ad57c1f25b98a26e23c5dcaf9fe5fcb356d951992fe614b994318530631e8d8af9734dc7f8bf95f31d9d1672ee614598c784fabe3fd6115f15f63c16653afe8d8af98e15f665376cc31ece84796608f152ceace04396e3c8c798323c5d8fa0b35fc6753719d5cc675672b459c63ca9285455042ee8d95326e1b354c1e55b28a077196285992d2bb9fe23654ca28154793fc6143e8349164848f153314b104798a1a76ccb98cca8630aabaeebe8478b7077222284ad31c614588ff0b12dc6c858afa0b115a728d998f61469dad2fa3cac2bc85087907fb3255ca29375dc5887faf60f22b561304eb)))
(br 139
(k 9 15 0x1592ccaf2c62fc21cc29690d362cb18be8b4982a18438704871f4c1829c4f90e6986995a63d4506751b2de54cb319d32c24c2ccbf196a282dcc1a8a54c65b0e050b3ab185acb31775ccb1ab218518ab5aa6559b27b8a98c71673fc634cf0ad5a5c11b51b4c75a47d0cf166569522be166b485699ed68638bc9fe2a67b8fe19e18eb9b3208133c5b8bf16b34cbe9f2ef8568569ee2b254ccf15332c33c2ccf723c1b25987c85196669a36053946678bb1661672c6ac9532fc2cd5f3fc2d42d4810cc9020c55bcab963614a1059b325498ece85dcb30c58bf31a17d5bc7f9ee598c59a613e35e7f93132c34cf954c3fc69abec38498a759c5393134c4c4a30a323c4c4cb0cf2841ee34d7f2860bf635671672feda87b8d362cb31991cd705790b510217e7c9991770cf664a10930bf2cc664cb14634ca96743dc204cc8a933c28d6902bc8133cd30b10815dcb32b54538430423d9d17e0beaa6679432ae2867f8fe15e2fcce9a60c130a64cbb9433fc2c650cff17e55857996bd81265f8ab3dc26c7f82b4f72c4bb9761532864d84d92615a588cd9af5dccf14332c2fc224568f92bc5ac5ba620b12b412656936679a6a283fc53b0a5dc29c4d8a2a2614e5589333cc739425c304630a109721e4787f96b61c5e4cb8bcafa58cc3982a98a98bc96361c930685795a418daf06363c27d7d09724d430c38c158c22c65c5cc7f58c54d870bc97e608da05b23c5c98a1632ee5acb79530815cccf5d430416d5309719977cce8c115361cba8c558cbb17730e17d5e4a1aae30eb19970d55cc5cd6f2bca31870cbb0e12e61d8554c2b2218c397651849ae628a5f45d42ed795a466cb9aee17660a86658b58c106156f316ab97d20455c609721821825ca8633aac862821cc530a5e4c116b0b5aae60b162fa28d9d16b61d5319d0a9b2e9898b0abb16c78bf9753162eebea862623165898f5ac63cb597d5e54534cef)
(br 160
(br 83
(k 8 15 0x878599ee3bc8587087ca1e0d534cef08d99e34cab023cb32ac439ee1ca858960ef1d66784f88f1aa9d89b8b918e8587b87b9c23943950b2ad590d31d618f364698e52ac3bc7587bb1e4f95f0e542c5d09bb3a11ebfac262c1a6bf9935153b0eb19ec1860d9d63c14343ccf1a63267b95609fae675813e8d8b911e4dceb6cc46cd357c32c72a1628a0cf38463a1e42c3d4d308731e7b8e50b999e77ad649875846ceb33c558e544446c7a88782150f33ce10598853e41ec7c8b0966c286c97a2a4f707f28a72823d6123616f2c25c8fe0b09a647b3a17759c59d8317f4ed451730a35dd3708f1611a6d98ce8d9a6e5985c8feaf9d65b836628acc9d63d4708c398b2f25dc61d613940cb284eb152ce86cce109bb66758d99cac29661c220c7282cd851ca558b78cdace75859c6d167614548b39ca4fc9319d0da2a4a364c2cc5a4e119e3bc6cc2b47659d6646ccce9772a4eb07f394394ab50cff)
(br 69
(k 9 17 0x3e44786cceb2b58b0c9b9a6b4568b4abebc864ccf27e1d65e4ad28428acb8734cf5e46b58b1a15847d07d0eb2b5670c694259c61d8b61433c798e109fb66758f9314bdb3a31e4787d18a2b43dc77ad21de4487992e2163cd9307f9c23bc634d34fc1cab19732163bc798488c528a6999e173734478b99131e6509610ef1e6c59671bd5e42f679b3a12bbe1793ac3847b8f31a11a128ae699e6f45ece6a7e5a416eb082f6d0b9aa29d63e82fc5844d9991f457ca13ac708658f33bd9d0a10759662858d07096632c678d31e61662e4eb1deb0b0a024d3f17e33ceb1c2c285c9de1de3ac6d0499d633c698f7204c523418ab097930a33a60cb78ceb0e615b10599fe1aa2ccf318532c3cccf0ff6757b0d51fe1832e661cd50d557cf31dec68b989f811e5bac269cc5abe15f3cd376cc13b2041024fcb757c9bac2ce8658b717b316152ce8b7b0a798b7b267f9d635e35e9b85985bb16b79972f21fe306d79a115ab3867ae607faf660ceb1f25cd9d515ab07b8ff3542bc5b8ff3cc3fc2bcf30f927c3cccf3bc26c799d62ea0eb2443aca16642de75b5a2f4c298e7a85bc8f1ee1d64f8d317b2d65bcc79de35e3bcb79e62c233a31eb791e0fe5c8d519d46ccf0b4b366bc1ca4198d2cc5a4970d7b3a759fe1423947a8f32ad43)
(br 41
(br 206
(k 8 14 0x1662242cc7991a2b561023c91142385850cc9eacc96131a30aac8b7384664ff2344385ba76122499d61fe1754dc55a7e126af9e6598bb859824ca13ad9931c451731e6664ef0d30c799e0478f2a296e31ceb0af9d633c5dd8f3847b8639de548a28b18c71961662ac629ee6c8b98b9b1e59c0cf234705ab18eb98d357c5849b8b393733caf8888b72beccaee2be9d85b88d2867f9d61a10ccac650c54aea314cf3bc8110f21646c28a7a9a618a16e599ee16e34c578b313f2acf302b43158f204cf1e628a2be9b96e31e3cc9d92675863c8128a16333d373bcf9)
(br 198
(k 8 14 0x1433323e43bc758ca1d6142708f962c366bbad63fc34d773863662ace1a860b33ad5f5fc166a18a11f2195970798ca36675b161432dc0d2368a93847c8ef2b5c113f0b33e4328708b32b4a1ac213f15f3ad990d89e9204348ad1b11e4f90ef1e60a1beacc9d61261a65a8ab0d21e4549f2d48758e1704c51e90ab50c0ef1d6bf9972e63686a8599fe2ad4370462c598c50b09d63bcad3e5cd1ab15e2fe1b330e9fba6d08678b79e643c778708f309fb66758ef7dc42c799832d6f298a7043847b8e99e6508e69ad62d85)
(k 9 18 0x75b165fc1b363ceb5d4356c597531e65c6cd7f09b0f93cd876845d4d08eb50c2866cc2cd4518ebfad217b286758599c216659c5a4b797b50ccc9931f41a6b38b32867a85bceb1c219934cf5326c5b5202bc8d342794b31f4684c9a8662c24c778e12b5611c30f31de1727a98768457ceb5e42f6316c991a6ad850bb8c72042de6657716f142798ab70418eb384d97750c5a43fceb18ebc8728e10cf5e597087af231c75b160e55e5d92b4332ef8ab6a45bcb197905e5b35dd990f935a664b1b1660cc3bca2ce36657b0ade8a197509f9775ec65d87654b387994321e3fc6ccf719b3cc16ed99d616e565ab5dc3cc6cceb27ebd855b0661d6766419e3bc6cd3f6644fc3ad5f65427ecc9952ee62ae632632628a7585dce99d664db3664d6870dad5a42d2d68b4aee60cd39930678eb78d9930edeaf232a2f21669f8f2aee1c23acad0af9d63bcc566466475b2608966465465469332629f2b08af9610896643e4b4a8a075bb20fa96e75902cc9691991b4548409f26281b32865b857db33fd772d6cc97f10f356c1877ac62c6515690ef0d9b32bb86cd993acb485b9f2bdbca0bbae62eebc818ed9aeeb38bbad660d990eb2ee4fd7b09b2ee31c7cb267ab5215e3143cc7785095ecc8c98ccb0e09fb326284fd937e5b3585857741e45083c8a16a4bc97503667f9c227e7584f9b33cc77af65bd851a90e11e63bdbd27e1e657ceb0598cf3642bed99d63bc2d6698b79e6a2b42614a90384b315a27c2ec5791a1465886c95636b5a21631c64cff0d0af25cc5eca2b1618b3fcb797b216c999e3822cd3f17b2de19eb99932fe1fea198b3ac35664db3614e50b30d327c5181f4d32ac2cc614f31365b84f8b762c16633d6b1262dca91591de2b2558d98933acad0b791e2acc53e5cd)))
(br 90
(k 8 17 0x2f61a6a287a9632d21f262b2e1613e5936a43522a47cafe382b987c8bab82a185e8c5585950bd382bc8408b905fd9564d6130ec28584f90810f96a45498a18a3cc3f8bfb0e2eea294370415f177515c13ac50cef2b430e598c51af37235262ab2c2b1a2c62c22e4708bd9691f5b318d356a28382a29d60eb33c6d0eb3e47095a1e65583ccd485b88134d452f21a6559ea0698f33e4b4b82c38b59b3356c2b5a0d320431d8b31e50c5d49fb0638228dc114267aee31e1a65babe2c29d8469433fc2b434d5f1c15d457ca127c813ac31cb09c23cc34c614eb1c25484f8b199e152799de0679022445485b91231c509d61d67a8478f33bcbd0628933cc34c6296e2fc3ccc799e31e34cac9c215f2046ec59ab22b29b8569370793147a96e26e2ee8d88f63ceb0c799e3ccef3e59d)
(k 9 21 0xd793f16b04f9765adb315628a2ad9707f156a1aee60c59d870f70b5aee678eb16b3bc9f95f5cc6645ed972fe0cb3fc798eb5dd990b9b32bd9696cc58cbd8cc8da5a4ab1970cba86d393f13f3fcb5b26197176b38ccad6a2b520559eabb8eb1ab3cc4fd731773662ac79b2e61d750e51f22aca28af8a19d63e46653f0ff5dcc3b82ca83bd9917a19918ec98b58ff5dc28abbb82369695e43e4cc865cc5ade2de558caaea2ee1567a98b665c102ada965c2c655b160fe382384ab665e50c99996cc43cab18b5a42f4729991deb1af261dbd0449021d6384ba979362332d49871b464cbd0c5075912cc9f211218a2b4f930e1123e4bd655611b332a3327c98707987f0f32acc38c7665c1342f68c797f2ea18e1675ecf36cc5acbd82d25bad6bf8679a159c654f35141f27a9431e65584289b0b33dc7787c8ef3cd8717f17f2364dccc8f36cc394709560d22ad8b0bd993332c58b5afe0f9664c9acea2b5231e2ac32c59975286d99e50eb1c256ac237a0c758ddf1af3ac7542adf93cad0879b0e162b4af2d686783cd592d65e8599522c2368ba9ad0f32f43cc779521fe728fe11e11e3f8b73e465c4fd950d4af65d46d0bcaeade83bd7b1fed08b096b64c5ecf96cc166196549c21a67c833d7b0a131ce50685636c4c99ee0da3e43e4d33ccab0b31560f92cc5bc62cf93426787c9d62e6bbb821de3162acf96b415a698142d091a59824ca15cc1663c8a15dc684b93942d67c862d6f684a9515cd0ff04fc812dcf708f16e3dccf09b1ee19e2dcb33e41f2df98b1427983dccf1e662c6397a17604da223fccf2b44dc4787905d93628c4b9025b817665856946408c58812dc9f057c4189727c811772be62cf92cc28abb89b1453cca909f97558427d1b2f427e408a931ceb18f0812dc8d88d9e61e6558bb8b719e19e758a91e6a29a60b704299e569f205bb32bb9521f2b08c738419ebb833d633fc799873bd9d)))))
(br 83
(br 181
(k 8 14 0xa2a362ac10e6a8cb1432dc4984993f2a65585b8ab2cc21cd33dc44c3dc2ccff18e31a17a3e5750f9664cf54c2a66a8879562dc3e4a98ab33cd327e18b3e4d31126999944ccf0d332c15213616ec69f269a1e31c7b828c599aa7fa8a7a818e8599e152698598cf44c156599ee0629ee558c792610a34c9b90f2dc44ccf04899e859f230e2a416661c7d15a07d2cca9664332b09434fc36659987614ff38412631c354508c742c5599e216216a29a6177514f70a29561bd17b4fd37137614704b095361cb32867f9ca0509820d24785f88f5141a4c733c27e498479f230450ca989f9266a8498c68f5514514850f530420c6284b1263499e698bb0a19062a65f9873fcef)
(br 195
(k 6 12 0x2dc3dc2f22cd0f34d3b2163a65dc519690e564cff1de1930933bc64cf7196c78779a642d931693dc3dd1b0499ee65afa1a68885985182cdcf62c8d8cb6142cc584cb64cff54c3fd5f0d31613fd3f)
(k 9 17 0x9363c4ed592164995926e2b2b999e31a5b8e0aae27eb084fd732fe2d2c5abe18554cff0b996663d43067ab22dc57d610499593ac7ba6e0b750caf9530cf5651b0cf17a638a996126e57c4dd3f2867fb3a27e4dcb085cd3f57c1eeb48afae62bebaaa62e663d430acaa62a6678932c22c25b8478ac95f2a6758f74dc3aca995f46c5fca997726e1caa196113f57cff0444cf0e13fc4f8f62b2326a995724cc7674530d50934dc3bc484dc8c767427e614eb1deb08599aaac86a8478d52365849b87598eac8a186aaa61a63548f0eb4dc8d8ab98e2e6b0831ceb57c936cc226678af9d6888d213b23c23d531592be30aa98cda867f8a98ff31c7f173067926a98ff070a161c2698729fe2ea634b49ee315590709fe34d432ac3947783fd9d31ebb8c997736e20c152ceaea16e63d8b3ac316328328b32865b8214b7112ce9f26846d4674baae662d6918f1fe1aa23c42cc196e5dcf919b11339ab9b262ea376a198b5a43e5a11f41e4395770b99cac98348e12a434d692b5450be9a60afb665c82f57d64ceb21618e34ca30b744c1a64f83499e2ac1624f87598e1d6658709a633c3acf70b139431c2f48f3bd7d08999e3647282c48f0a30693044799e0f68782f56957ceb0479d65a4f708f1467792626e61431c3dcb15a45a5750c72c22c5933fc3fc2d2d68deb3239ac29d63643fce504f9d6384729a688aa60a9afa758f717d12677843c8f2dc8d8778b49d61de609fe1113ac5dc5f4eb23c394674eb18228cff0eb46ccf0e51a655a8619e4c4c985baee684664908e51c2ce820c9baee26e519693fc4ec2dd830b14c42dc2dd8f64c6c4ccaee19b5dcc99fe0af2ea54ad2ee8548e11ee66433cef0ad3957d51579)))
(br 90
(br 181
(k 8 14 0x9316615e1965b859a8a204a342ccf27e23c2045b9f2a2831a40a8a8591b2bc6e4890933e5452a608115e2dcf92ac0a9b1a5696f204cf43cd318e15b2dc559fe7a87c987236156166b0a7e3fc1668d8af142678599f22cc5c94314227eb995e26e2e45099e27e5585098e6a89f8478c51721f24495e08b2e4cf34cf31631852b68d8578a311658d0b0b79662ac276598409425d8c38c3ab65f9fe1fe1fe59857a161268798e19e43c2bd0b1661f2216568adb0a19e2c8a92fcd338424c69831a499a631631e19631487615874c450c7a9f20f510e6998756c1524783d5451f2c68b15d44dcb0a7e518b081027ab1a6992617d28d630d515b11e1eaa2946458508a19260ce4fca32eccf0930931f269a7628628c58ccf0cf2ec50d3f2b67f8698314d32b2678315614fc1123f95e316c3867834d8b23c23d430af314f93ccef)
(br 195
(k 7 12 0x1b44ec8584088f2dcaf82cc7ca1ea99a67a84fc508b2584af9667f854c2cc11e36976ad9fe5f83e4d343c2cc5fa167087f84095b2dccb0d517d16e5bcc78ff51404991e7ca8a6989f86d17a2cc26c599f2b08888c28973fc69aa67989f8a29fe196ad8698c78c58c521c7f89893e4785d98f1693fc699461fe2d2ba8c532c5f4f354cef)
(k 9 17 0x8911b1f42eee08e0ab6408a91431372b62acb34fc6b5690b32b62deb184dcb31429fb0a7f81c4ad34c33c54d8b153315130bf05933c63a167082045588f34c46c5595b1965b85d9fe31c08f54cd322244c7f99e7a8c28449592cc50857846c893e4c2857c8f2e65847f8d5143166558a14fcd90f91431965b87c8c527c1112a4c528a679a6798c28f908108f2ec49850c8128a5199e3cc32c478d519e30a31ebaaa60c75ccf36cc32c7986a8f331e498ba8d354c1027c93e1a62ec284a30d511a50c7992667ab216f33cc29772c63165d4c2aa62c29f85dccb19ea185dab67f9de27e2c25cd5f28618e46c5cd5f13b1a6a996131430a34d532aec586b5a9032d7354dc12863fc5ccafac2ba8ab9531b35844dc62ab23fc54d5f0d798f54c5656f2be2a65bd435d416eb78b0ab224c5bc50d772be40863c8154cd31372be50d1b15f0b719e3fc79a6e18f5bd430d5ade2eab9ac29fb3a33a23c2be69ce8aea638afa363665653708f1756cc13ed9966b082cd7b0a97541c2598ad2d2d69fe36e2cc4dc59906c2811e4089b96e7c82dc812c2c298a2363fc46c7f87faa64dd752ae0812b42dcc5635c156c2243fce10cb2c431a225c13b22863565dc2cb5a15af4b3a356da8698e0a365d47d204112e08e095a5480f24989a22424c7d07917e1f4b73e5453ac08f33c1a6679260d323c9f0d312616133c54dad2ee40b1e1532f42ec6999ebe858c519767f8284513cc3cc6cd3119e51432c7f8d356cb13bc14433c8108f09f0cf2dc2058f222bb88893628a799a67a85895b15b6145e8584a99023268dbba366d685e8b102059b6b43fcbd0817055b286ba8e6833c810812ddc151428a6985e9456ad7d06ac765752d2d68458d32f46dd851e931481674eb0cb1d62c646c58dad2048888d8bd222799b215a18e36a2c55315b5846c55761455cf08d88ab30aeaafa28a77434d697042d2a18678b31deb18b196956dad38579)))
(br 69
(br 188
(k 9 17 0x11e4f85c824cb9514cf3cc8984f8bf0f333cf70f71fe33c2ecad8cc9ee1fed68d319e1533fd852c442c7b90a18a1465ecc38cca8a598775452ae6b55b58433c2cc54caf95b284ff31ce1020cb733c33c5d8408e158428456cc29762b4b10b30ad16ead95331cff1a644c54c2cc988cf514f73944ec05099eb9b26382b4ad6051ad634ccf0cf24c4ec9f0c717279aae1575f4b996950c19e28d6b0b599e4984993e18758cff56cef1af05099ec782c46291e2a423c9b973285b31466786bd535f40b110aa99572861425199e13e1466790ec782e6659de23c5f4bf4ec8106593e18228c584508be6785cd3b3bc931ad09308f31c0be5c88133db308f19e356abb1e08f6ad7d57c2ae23ccf0b956ca98a99572fc3325c8c70cf23d5f4445cc35e23ccf56c33d3717e4ec63d4307999eab83cdab08d9a726ed9ab6382b998357cb70c98c991e418d3983047b5ec996616632c5a5ad16923c2d2c78d6b36ba98b047b5ec98ce8c165d530a30ceace11ead8a32a6d796917b4dcbea8a17d25d433fceb)
(k 8 15 0x5999e44c16e4785c88f33cf71537055b634685450a9b16b48b39694fc33d433dc31c9b8a298f5cc33cd342c1462cc639ea1533d451a6e2fcff0cf1ee7c9aa0b326e678685452867b8c70b30c3ab69097b0c1ab654c2cd93514639433fce50c996661463ca1b361962ac5fad218554c2cd5b27e62d8717d2e62b6c3859943634b48b49871665158f3dc6991305986a9426785198e859c21420ff32cb114631c11a26c5c8a133c63ae6059ae63c8b9972284af02e4508b363c9fae66082845998b2ea304cf4dc32c47865c579fe59b0e1422ccab059cb74fc2a43049b18a28a4799e699e60bb15eb98609a62fc18e11e6297328c204bf1722ec0fa3d58b26c34ca90be94658c56ca2ae650ca133c62cb19431767f83148d1ea50c6592602595e3fcb103f95e3048d06095e4383f94619615e5c9261260ae588b934c638314a3069284284664ff3045c8a19525cccf3ccef))
(br 190
(k 6 10 0xb33fc6796f1de1793947c8c98cf54c4c47c8f3179142679deef8798679deab8bf98b514d8b9a2ae66579352585770f91533bd0f10f0bd33c3bcd30bb9de7f867b323e4728599ee1791f2cc97b3cd43)
(k 9 19 0x28a55ccf37e366b08cdb626541a667b365cc2e667ab2385992eae08bd9732b2d48584cbb326a5b919936a35206d33c3cc896656717358428a55ccf5e59317335232a64d6117b7053f07f90f1c13867b867ae63bd990ff19ebc836ecc9757041fecc912ca8ccb52ad8b98728c99456a59b2ea988da8799b56641fe43d5b7043cc77a7ec383bd790ef704ca9a919731e61ce15a4352cb8da97f654cc8d4b7232a19e7058b5a464cba879b32b985085a54334c6646650f384664ff1533dc18eda9ca286799561e63fc5582ad690c7ad22ac5d57333d532aebc8c58332b9aa62a6b4af2087b32bb8c70c72eeb48f318b19e19ebcaaee08ca85fd69684ba99310f66462d576d5b30c987ab323bc72b521770a33bd991996545fd692eae08cc877ae65d4b49a10cf64d7956c6d4cc95b15b15b3dc5d47f9de1debb8f3705876f459c33667b160f90f32245ddc159c16e7c9a133264d8b0f92cd4506a57566d311bd5e41de156c7af20f71debfa8ab483fd451f25a42dc578ef4c43bc6842dcf96d58b043c5b9a63dc684ff0ff3bcbb8c58b33cd457058727e17b3329bac215e19e394ff09b1c2878bd9de2ea7b8708ef10f2f2678598cd9de7f8f75a5430bf98318366443c72aea3bda91a12eae08b48cdb32bc8d09c161d5b6b464c1963cd311431a95d450db32f2678a1a7e3862f2c9ab605499e728f70e54c4798f95159b0479f213f6cc3947ca8a2eaadb36698ba84c4d30c73847b8a28baab650ce566c4fcf3043d6f34c32e8799e3dcf92ac166b797b087aea2aebcb7a28abb8b0a7e56d370ef1ca6e428a3bcc7b52585930779f2382deb2a14564c64cef5e4d087cb62b98514b327e382ad8b08578f70f33bcf90ef4fd9536215e1a62c27f96611e3ccf918b3dcad8b0a7e3bda161dcd)))))))))
(br 94
(br 190
(br 172
(k 7 10 0x6585db3a176608698f90ab6143bc6398272858cb99822bcabb3a31c2056130a33a609ca6782e67799d33c699ee15a32c59830d4318218e628fe11e19659b0a182394638c50b51826595616a1536dcd5aae372c99a51535d430569674e7)
(k 9 16 0x15eb3ad65e41bd19e69a2e0c162cce96b05dccf6f460af2859813946741a6d78498bb62ccea2e07d06399e61b7a1ca5caf218b65c6f5850c15e56b3bc0b96cd79179464d788b82e4975e57f1172f2b08c130a674e716133a0c76f4394b95e4609d609896ace869ae633a33a75ace2c2614e5053b7a2d43041bccf0993bc1f4182c9a625a8609ee698988988dac79970c764c31c67b6e1721f4c5182de8326478c99969896a7386cdbd1573042643686096a6f462b267583adcd1861f41d6de9726a4e55e432c4c4c118b17935e65ce70ba98d2642eac996a779a60f31de988dc98a262b38c98dc9e6c5862d6961437ac2b62584d50b524272b0e16a31c3e8305570cf18263b7a18e5c98104898a62c728d33dc32c33c34dab6bc608c3abe43ce70c0b2e5cc31acbade55cc38ab8ab976c5834d8b0d358462d8d1ca37260b2677a2e0c133c1f24c464c43ca962c62cc396a19ebc9a61974c46b4d49bd62cc13bc6e4d68678f930ade8c11851e630e5a5974c43dc778c11975bc87b526a85e4678bb77c19e9898243ce71bd32e37a5e59330a2ded49cab5aa60348891e63527c91e698678479fe7285d8ce9ca34ceb05d95658c578e699d394e70c10c11692625a9a637a3dc3fcc11a67585484ca6218234c5796a2e4e70cf0b955c75993395790c30b534c12a304d508f1766786a99634cf703048f33c43cc31560c133ccb1761532ec2ecab0ab304d30ad0fa6a45c9ca778bc8635190fed48628d51a64886987c9ca1a6488af2ac2b423ce69e50ca2a837ba26f4c105589134c264c9975304c6a620fe3945597273a2e19e5a41125bcd30694389222d4d333c1666a982798d29c30e1afe62d630c15bc33d7b3bc169156694d32ea48821e559a654834c912ec5fc679ee0ba9a65596a34a1312b5692f6609ce3625ece55ad43))
(br 206
(br 114
(k 9 16 0xa9af234a34abcac22a6265b10478b20b2408548af1362264fca7166388bf14e2ccb70b720464c8f10a7f8478811965081c4a908f22e29c29c5920432ca1186d089b88f30a27e10e598e208154ca1265951531fe2a68b89b833cff54c9f833d9550ca7186de86586184c867846d435dcc374433c8115745d8f08f09b2868b82b5d130cff1a435ac788b8c78ff654890cb0dc8ff6541965a8996c48920433c6a43f2e0863da9784810c393226e19640889784d4ac23dac4b2a2886182dcd8bda0d361cab855cd91a65bac2ca9f2117204b085cca708115f31c9baae2c27b55b655a11530ff2a6bc98722e2f210b16e34d6f23c63d5355c5dcad87faa663831e9baae46cad86258f2eaa98478ad3fc63986de8fa18e5bcd7864cb570c18e584b56945bcd91a555c3264855319333630cff0c34dc284d48a9b2663830d370c75cd6304c98631ca9aae352704d0ade1737e561655590564ef0d30d355d171d6b785e4c79020c3136c7ba222e6dd5954c28657c22cc37442f2c1943204ff1d117315745c45d5f0cb16e284b515f29c8131d31)
(br 115
(k 8 17 0x5b8bc8c356c5dc9f8bc9a156d6308116eab8ab963564314d088f08f36436411e5a95709936490b2a408c1026cc7112428c38853526c86587c96e5a8fa16e61c2cc56d8713f32a5b8c726461c3ad750b757c6957734c678ba9e9315d10b715f634bdbca1a6315a91a116e63a821a963cc32445dcc78c7b0631eb9ab2b08ba865abe16a19eba845abebc84084c4c9b0e4c861c6c91e0cf23c509021326596a0d923cb18c12ea1f237986c7834d0f1af21e638d918216a1752d5691af64cb198f65460c5a5972c663cc3565531bd067ac62bcb50c33422b25baea0f333c634bd88b1835d4c70cf2bc5ccf706798e2dd630b1bca1f4694b1ab26ca8234216e5a97518f6f5794dc0a932c6c8c130c5d4638c30cb3041f4d92d4ff)
(k 9 15 0xa98a09934fc504284c358c5e4142ba9fe31cc116322e54cf70ba957182102a9864c79aa6304a19fe1756a5615e416f28cb517527e538baaa629c5a879916ac9570a90a32d479a7e9b85182153f15253854ca31e6112539160a15d4c33fc0592043e8692b2538c346d9518f1862b2b98f30baae62b21752b58f16e40ac22c2c5844cb983cc9b57cbda6e2be5f8bb95f29d1b5042dc2dd1b17727619e8d95f2045d45dd1b5642dc63cab95f2b240ade16a30c30d5b1d12c2bc8b7ab257cff057ccf07b94ec790231e485590bf08757c5d440af230cff54ccb05482dca12d453a7e16e45822d7532c29c44c284a750461a363a26098e7580fa27e31659932177585412dc2c24796f1568b9533dc2447b91716a23661826d1b0b33dc7d057a262266191708f16645cf75645644794e6782dca73fc3a2b084dcb756446cc583fd3f23627e1668d8ff2dca70b7a7e4c87f8c5a365ab2a34abc8b39862c2609d616e16ede9a118d5845e5a917930ec7830ea994e7f89f82bcff27ea187caa62de31e3fcb5584abb2a19330ede8a9b1a3165a85a8afb1a6f54105ba82d29570b52829fba22ce2decaab2799b2055122598af8a0a36196b78c71615e4eb0478c715f30ec596a5e42cc57cc75048d9ea19679856d1b1de2aeb78baac20ef4fd87042cab1e6c58428489876343ac77aeab08798eb46d4117515731d790b7a621de3ea2ed08c58adaf210f23c74431c995e41322f2df9de57c8154c62d410a0abe8d84fcb38c6abe3bd411796a45ccc99572becaac21de31c8d8b9977584c36cc1412dceb1ee0cf5bcef09954c44c7b8f5061ade778f30c59e63e41867c987326778bc9eea991e1e630c8b8408479f2a98799535842ceb0a824fcab0a995f654c394122e8db1e2360bab7663cef54c55cb79e630c5d5610c9aee1e6585a7236a083e47b97644d17564d3)))
(br 230
(br 127
(k 8 14 0x598618951631665581422b4e72c6b58b5966608262cbad6614f35642cd5f0eb2c669ca126223c5f89897920c176508e8af2b196a0e732c354b52cc1661aab196a3658711b11e39c18222ccb9d60fa5a9963546c84c4ad11e729861663541ce609860ad30cc985098e728d95ad5b0c10d7b1e65d8131a5bcc9860aea679de0bb18e12122c2c4b5304e732c304b786355b2c2c3848860a62c2861daf1665895f15b1876bd750639ea1225d8c39e630a64cf762cd505e4f32360fac98b098267857cbab2a2be0d5aead795f22d7919b304cb3ac56c23c22cc31952cdbb2360459863059b5ac166d7b2616a11661b0e72aa60af16b3dcd50b7843c739aabd887aea1a1354b0b4ab597930430ce50a70953049f9b2077a2e30cbc98218672830cef1ca5a825ca73643948321e678694c3182182bc8953ad43)
(br 181
(br 115
(k 8 15 0x2ae182ac9433525cc34a2aec498d34cbf8d4b265cd5b06a99e1fcc38599822ae19b3055927e6386385cae644c1de5d4c730c5983bcd317f70c8f04d88f1666991317622cd51df27e3526a8d09722cd9356c50c9893f1c318ead98d34cb1863aea1a6878f70a12ec6c85996a305592ada70678c6a7e0ab3e5a53144fc1a64898aad97917b13f635430b33046942ec4fd5b2cd8758407f394c3a6230e326326c3a6277864cef0ab9decb9a93041823f8ad8c13bcf90e51ee5f8ad8baae63268c820cc711e6099e30a176ad8ad9f233d0f54c1166786c863c7f33cad91e2f26086a8bb0b933c2644fc7d364b309f87b99e56c8b08b2ec6c8b704c9b22a4f931537)
(k 9 16 0x13f31c2f263ac61370ad8dee191e12a56cc728c1eee18b1a6e5ccbb08f2d4316639730c75845853730421e658f3058ccf2440af1a46299e7993f31c31c14e2e64599e4fc0de6796f31c579e619e29d0f30430426c43ca116a2bccf1767c8c386181ac6794223ca30a9b2e538539566088795e06199eb19312ea0ab4fc61ab62bc142798989866098e778558c2aa61213e4c51614fc704a9862946146c9ab60cf6358b18b30470cb9a867b9aa13262c1166798a50c60823cb727e216578c595b226678bf8a999e19eb795b27e7b842d3f2a42a67b98218b2a67c87ca864c4354cf0d556d0f0cf15723c57860860aa656c67a1e44c8d96a7a8584af1732548caa656462d5718d50ccf0ab99e988b0a7e19e62c3e54327eb786a93f1962dc638a1ade609e62f262ca186858d3022d5610c7342c69752442548516ad48c5849aa6c986297956c3153f04295656c2a6ad8ab2decd8c990f61d311852e656ca18c3895286b7854c8f62c244518114c30fa1225a91e0478ae3e90a5585782a8ad8fa254910912d4d50b5286b09f215308f43c650912ac2d44890f12a6a8a197958433c5d55b2de638618d555cc13bcd318b16650c2cc62833d5b46cb78c69a50bfab6564b358455d8b28669855ccf0b798aac9430b90ab564a19662b22dea19821811662d4a1ac26a4b9a7e798c58b798a50d0f0d995b704bc853a8606d4fc146698558f316e50c9b15e7c98a30e62c16e479a62fc9b8ab2cc2ccac95b27e5c9ee6c87c85858115718ead93f0c39aa988508ad8f64fcb93bc0923526991e142638778c12b66a96133c8d85f87c99315b284cf2ae898678b995331c2f22cccf4dc65d6f0d319ec586093f0d491e4fd5b35434c56d7931630260ac21665ca162c20d92cd5b05ca42a99433dce5))
(br 172
(k 8 14 0x1ced0afe0559ce1bf39c799b2d086cb2ebd88d9631a95bd8f0bd94363c4dd976940d31d6bfb3626ecbaea1a1314d78d7a865dc1f2bbb2e2ee27e738314d34ec39d435fc35e79adec686cc79a7e1669d89fb3634ecb98f03ccb31ce9faf65cd850798b996339c910799aa1327594e0c73bc698eb2546a96133c8d8f71d639c2de539e66c84287387993f354910b30f329cd92ac12a764910b336439c5ecb996f3cc2e6d99d6d08cb86cafe16f3026cac21b2b99753e45bd311ed1b2c29861a63bc8d8d91d6ad8354f303e47d3bc11e7792a6980fe4d83f91e2cc35458c8f56c910adb0a4c4990a9ab6509ce12a19631c99142758ad87992a6c96aca82d4d316130446c50c2ad632e67b8c13642ac5ccbdac231c5cd5339d17)
(br 91
(k 8 14 0x54875875ab65c8394b95841a6b08e50d30e198d584e756c1e6698698b93ac30a30a69ac2304e50eb1823cc5dcc28c1394c75e41364dceb1663041a63dc1f53f58587364991610728fe1d64a8c155c34ce723c5083eaf20f91f439d813941f45cd3714275830e739aa988bc9372367aab62de46cb08d550cb50cb13f3dc364f309533ca707b9b21a6156a19ca8b850ceb1e6df8759760fad29b21523dccb0eb33c1ce9f8cf1e62be7598e0b9584ba83e98e7285c82cc7c9a63cc354f718e4887395218e2e4e50851226c9562de62c57ccf2fe19e1a11f4489b2635770b9615190244f7354244f325541)
(br 73
(k 8 13 0x18b1ca778f71561b21d6698f72e53b0adb2a1cabca161370c129d572e650cf3075af23cd5f13f27664c5ed4313f5ccb1879abe2be33d1950458458ca19ee172584ef157157584e545c57c2eaaf963156a085596150c33d1911926eab86785a9a618672867a321de55aa62a62ae8b982c787b8584b997963cd3090aa6728ad9b231e79b0e16155c3bd532b65c98b35ead9735849b82e49b9d6af9430624ef33c7b8264d36bcc79732be659d631e6bcaf9caa9816a638b955c9b9e6bc8758ab09931c9b9e6599d63642ccd50479aa3ccef0439de33caf9965a8cf21e63d532ae4fc3cd5f29c3bc728a70d32d456cd32be758e52c415e4c8eb0f91f4d9122b0854ccb1de236678759f235446c759b218e46c4795f394c365417943c43cef1caa98f32bec389d94327e5ec7989fac627eaf8b08c716132ceb505b3)
(k 9 16 0x489950d36a434d5f18b58c1363bce50c30e5584e711706191e678f934c2e4eb1e61aa60aae05ab5eb0855a829f82d4d50e730c262618b314e3dce5059b260c126487b0a30e7c9a632a758dd81ca618d2ca8d896a0a918300989172bc8609615d4cf54c156618738e545c214baa1e1ca22e182619a633cef1d62ea5e4f350c18245cd30e744c3e46090f1de618d99d61ca1612ac34cd53bc304e70e730c75a86069a86ca8abaf261caf9e60e761ca187594e9f8d78c09c16145bcba8b0b027c85a8e52cc395311d61ca1ca678c28abb7a69867aea1a66046bd7519e60af22623026cc55af2d88704d8b0a584bc93135e36279b0ea982c6779a62f67287c9b23dc50c4656139c2e48d9d6a08584d356c609ce33c62c55d614ec3ad5f2862862ac9d94e1971af5ecc79732bebc9e62321aaa1855ae657c608758ef56c1d61e66ca6e1e65c8d2ac23957930c0d539c9dab63ccafb0e0d550c50cc13c6067a32ab8c0982e58ab0d32869d95f45c2e47388d8f33647285398e0e75ec33cc70b96342761e6598fa6ca3213f3bc7b8699e6142729560910f32e4d30913540c42c9b24a8694913d5416846f))))))
(br 222
(br 160
(k 7 14 0x68431e6c8cb7043ada90799b239d791836a4b7a86119306d4ae659c16f2c6d0b2e61de50cf18f69d790f90d3354678c70cf394798eb62c7d0698d56a406f6a4879de31c6cb161de31c2bc799b2bc92a2f22f2b58326bc98e7385acc7394172d99d6568678d50cf31c759ea15634e2ee5d5371cf5bd970eb1b23523eae62de56839475b52b389556435ec69930e0b6e23657b6659d85)
(br 139
(k 8 12 0x698c59795ac5d9de0b19aa779821822360fa7042ad853dcd95645e42ad5919e3045657718ee09312f256830557614e50d7860ab2d39ce15636472819e7b8bb9ca5cb4e2d63142d6738d92ac39d1912a12a609aa16e11e6c8e546c364728519de7fa860ef33c614e50c13646a569316cb8cbae6166b38b9877b16c38558c505998ac3b0a0c5b0a59c613045a5795ac3bc728d918e2fc3e50f0ef2de608354f71ca7fbae0bb39c698c71ca364614c156553)
(br 97
(k 8 16 0x18f2d61376cc6557f70426eb5ace09b96f34e60ad6c28d28778e71e630475a6ebc83ac930c11267785f8728c13bc6c86085088b31ce7236b5822cc70c13bc5e43e8c73941372b5793ac5e4419b27fab61d61d6878478bb3bc6c4bc8ca8c38f32a4f96143ac61cf95cc1a6798eb59c3ad790eb2c4c51bb17965c879a92e6db8b48ca85d926b98bcacebab1e0d90c134c7299e0f91823f86282a48b1422e99e7396f0e72fc5d4628c13bc59cbc8c29ce87ad60e51d6db89b860ad261d791c156c30e728d91d6b39850c7af238214241b2e615953fd5311b1a10a98b95cdb12f2c78779260b33ac364e71a5394ff0d321e2c66c8c6b4e2d22d23cda95bd6b50c34c778639ce2b66a458c8912a382628b38c5614d91851aa0ef61461304614615570ab9725685698e728704d965559)
(k 9 17 0x95156c5ad2698d89ee39c2b67b8da15b3bc39d751432bd0f073ab63164298e15331c2acb49a65482bc950951ce598ad98a6c8e505c8c5aae67973067aaeb485999334ead83cd571b29b8598b499ea9af20bb39c15339d692e66387787f9760691623698e6a82ea194ef1aa39c3ccb9214254ad8aa1e62ac54d5b30e549a63fa72a620c70a9ab65d8a9b0e18a33cf715e7382ec28cf718e36885354054ce743c8916715b2dcb92141f255855887b0ea995710f1dead9526987f8c71b355c3bcab8ff56ca19ca05b9f261cc519e1ce5987b8c556cd97041fe608af063ade0d526c5c99e69850ca995b43c7985d9fe15b34c26c44982678cb06e46128454cad9021826998e7a8b398b2b610a0fa369aa50cf7153067aa62ac9bae62ae43d5b0a921ec28a99852e621ead98e11e3fc598af304e70cf12118e56856aae15b18263957614e50e70c73ac6bcc58698699e6394b90cf16339d3755c3cc75a8634a56c32ce70ad394ff03e90221e182739ea3dc728738878479cec799e0b933cf30f312a30463c6786799615a40b6675839ccb1a62fc8787393733d6b0c11af3ac6bcc71af2d2678e53fd535e48b1732862a662c6cd572fe2b2b986c8569ca3ad4370416f2a6cb97333c6a83ad733953118b1b3314ac95761454c54c3fccb1827583055336426eab8d29732b4e50f319e2a63fceb1caa1af217917963c5e4b9b66a9854d7950db10c10bb0f51e6638d98ab3dc2843d429085a626147a8c2609aa22615654cf70cf16f2bc2bcc1156798614f32a67f9b2193157305850ef2ac32c3f8ab18e304ad3956b06097630a7b8e50f718f3ccd961ca7))))
(br 198
(br 108
(k 8 14 0x18617e4c87b8d99d653863d951a4132b58adb42c0845d6709b50d590a71972bc8b96b27e1d6b3829cf31d6c59721a13cc54c50c3dca71531f23cc7b9660f729d8b65416650cf30349aa7c93f5ac3dd176a446c2653f6ccac96b30e7c87c88b9666988d88d93f3cccf18714e45ca09ee27ea08c33ccb591730e2b27cb421e67f86bcaf8ff654eb5849509107bad66c5a935e2822aec0b1630e1af6c48f1af504b90c3aa62a65c879aae56d6711716b342b3ab223629c8b845d592d41eeb59322a6d885c8d0ab2a087b8a99ce3cd8715362cb36142a61665c96107cac2579ce1322cc63a7e14623c6547104f8e613e3493256424413273ab24b8132b59593e55b0f94fc45c39c992ccd3057ca746ca08b08d9a829f9d61f230cb585c9662d65045bd5946c186564f90ac9f2a09a62ce2c27cb0e1855053f3cc2dc2c2a09591872dc2456b2641463cc6f13e2ac2cc3996e5385ad430ab565173dcc5)
(br 115
(k 9 15 0x584ac8caa8611e28456d596a44fc759721ee3ac9f87056b56c56d870d798734d310990cb1a6bf834d432ac15eac8f754c9b8af5ac3dcff65c34caf8879ab22c5ac9956c3fca9b0e268599170b35042d56b04c9a12cc7cb0e3065ad43585e50704a950c2a6e08e0a863fc911c1604ac8504b904589911e22ed789fa86698c71d648ac20d32e4638639fe9895a2a615363c638ad96e3fcc396a1874c44c5731311a62cd5b0b34fcab85aa86b59ea2822a62cc45ca0b56458ac9572a62a65595b34c2842cd6b16a9f87f8d0ac2c387b856da706bcc392259ac22d663d5334c4fcc72640912cd612bd85056c910b32b64c9a62bc56cbb1591595043f9192b66388b9411865584c8d39170154810de698eb26411e69986488d38c211e549720c39326558f2b230e2e661ccb95b34c7bad6a98614ad8c71864585acbb18e3ac991855053715913f5ac2ec758758d4859ad64c88b186d98c996b30a8c861ab64881ee599223e587584c5)
(k 9 15 0x50c28c4d8b945c6383ccb998e2ed3f1532be3fc2bea9a362a623627e5a89f8b5584cf1532be3fc3fc6a4e088d96a4099e27e46cc70c599e2d5616cc314584a197322c8d9860a12dc5d4cb23630d5b654584a18afb66a09d62d6564614629221761fe27e638af21e29d6b1327a8ac96a1e67c82443153f31c31caf3bc132ac8c39ea15b61c2e4acad690850c5da2e31659c54cc513256426462ab612aa19175ac366628b092aa09222c250c6a456dc119427e264652b661de5214f735461c286a096b0b599e458a1a2e4888b8992145ac2c24d98b7942866792a4c454cab9596144fc892864a99e254cf15e98ad62d62d66798602da864aa822ae2d6ac8a9614b909f0a90cb9161a522c8f2ceb58aca826798a798c28c512a16b31e5649b3ccf91312ce0cb99e62b6650c5fd5b159366262ad96a13f31459a82758a995b2c2262448758f90cf1f247833d6b50c54d3130c3e4b08a9ab6c385ac55b520cf50d61143050da933c7cad6c595950462c5845da8655c19ea19315ac6ed530ab565170891535ac3e4448cf31e30a09533d8b5ac8f1a909f92ab5a86286ac8655b330e3166146a423cf96ed6b4c4b53bc2a62ad8f17308f62cabb664644c55b13130a2cec795f0859aa46ca9ab6c3854c9911b1de19e3dc4c96f1dea98cd9a555c33c4ca864885b90f0479f24c95205589891e779670ef21c6384099ea993f15318eab8b78bb95633d432d56b3d4d3)))
(br 161
(k 7 12 0x811723fc8d9d61d66087596a0f91f45c9311d62de2e4988585b33accb3943ad79654eb1ca7f86556123c6bcb48c7b26a98205df10f3048cade2d63947b90f1e61fe75b160a73ad1b0e71b33acb933c15672870cb0b4ab586a56b18230d69053860976b58af1868783fcf72d62327284a9822dd170912d4d518f16a0bb32e5598b2323046f18b0c15d4930952320f32ad410e545cb70d0ade694ba8b79a543c2debfad2b58b498b5e4d3)
(k 9 16 0x34e3ca31e684d9b82bf8638b1a6e5bdaf17b0e71a6395632ded48bc9af65cc285eceb59c3265a8f31de18e7282cc7c9e6614d90c73ad8b5042ccc79a50ff16f6bcd98a70e55ad950739e51b215a7592209fb66bf95f0c5b1eb7b2a2ce62cb5839473b66bd8729d55bda908534a1673ad750d29e5684c29b2394b95045d5795842c4166af9752d42c2728658738ef23c214b32c25ab660d49371fed78e0bca5847d2dc5d4d287385b9ca9b8395812623d41ca9b8d92e5a10568b739430ccb19b342608d90b18fa3d4b53fc3fc60c5baead3af23824dcd391b0e53421ea5a9753fd870e196a698bb2d259861da10d318739c9f96659cd90d516734c1b469499364f70704ad30ac08e0b2a3022ccb939466cb48728569ced2af23422d2bc9de0e75e4d490f1deba8878d30cf1aa16a739665e4f51870e718e7f8bf8ff3bc61ce534e98ad6ad82be5a57966c4c5871af1795a59719713261d8503ac812ce1ead7af261d7517518561d9319362c59c6153102d499614c5b2a0cf3bc2ec699ce1962d2699753ac614f7169364604b498230a72af21315e43d45a8e56143bc87b5ec3b1e31659c0c76a57516934c5a862ccf04796a69a1e7a8d907bb1e26231eb48de7987b8989792de698c2ac661c31d932ea62cef0f71975a465d6319764c5e43bc993046158721e5d4e70c2b2a6045e4c5b5219eb38c5b2618e989cab585acbc98216a2ea619790b519531eaf996196609d60bb5d43d4c115b2d27b87996a6a80d78b52c48b1eebc8c132cc982eccb61c5d56b39c1ee6795b1d6304c29b226232aad99318b6146156b17961ce53fd53)))))))
(br 86
(br 198
(br 112
(k 9 15 0x1562bc50850c8112a3e4931771022547c87c9425199e30c504166c28af9022142045096a1172825985997e369fe30c2cccb2ec0ff6145ad3f1b42ce7c9852d24fcb53ec1873ecb38a99957058b05f2d531161664810fb0b71722d53125416ecc8b58b08e72d42d44585aacee0845917664812cc4fc172988be10254c5596616e5ad5b12a15e4fc8b922c28a2a2e42caf11e102738b70b7aae2ceb58b77054514516e5bcb30bf13ea9a620b35ad5b0858be5bd3f2a410b15f39cb520428659d6b2142149f17d2264a8c28c58b338250c2456730a4082ce488d22e49545c2d60af515172042e4408d20b928a22835a164285b9412d647952679a619630c4c4b50629c15ac1b45a8a302f99654a6218756d85065952b48738c33e48b08f0368a932c6198b1fe9885a827c51a2e30c50d411b4214950658c3176a2952678478679aa7c95e085514a189517d28a549590e08b519731659ca92044a99e262b4898b0a15233d5b34d0f09108317e30a5848b1b45485846d152cc8d309f91b214102539a627e27e5384a8a734c7c9221c12d429c95332308658af96a3148b0f92642d47c98618f2de54cd315b6649f8ff2a5950565611fe368ce9520dae082159d3e427eac8d99fec2a820b322c5d81acbf09f17e8d96a18a6cd3f0a297e5482dc4fa7657cd315f17e429f67583885199e1726643ec812d6698ac9f213e1325f94315333cad95216930a62856593464e08922044512a2a4cf1533e4b498545c56c8b8f961c314a7066d6b0c7aa6c3b0a0bf54cf92649105fa760f52865d8fb1660733ecbf19eb585acad916c38598c519e1fe514bb2b21663154345c5645dd6b0bb31659ca18fb354991b4f7)
(k 9 20 0xaca820a9a6240961236ca9d62bc2442a49083bc91152498be99510216a5b8aca82659d60c334c18ea083c96a142619d61861a408163d9528275952049986504eb15e7c8f733cc516115e0af20447b564fc0d3444a91623e431c2fa1b5990c76146b0cc985584bea7615320456d992c22d2be98534c910812c21372444fd99102122368639533323cb0a08f1563c8711027cab230a5f46bcc78f754c54d874c4c51727382a4b7031ce09430c75ad7515e4fcc396a0811995acc708110f5ac32c5db0ea998a7382045bca995209f6cc5b8ab704b505b97751428a5a91156c29c264b31de27c98aa6c3850c892b64c459843d53332166a29ce0989852d4892b62de59956b59a616710f1de25553167514d307c8f2ca81fe5ac578878b70a1aeeb59a64fc81704624950d9aa656d8517331656ca996b3e4b533cf50bb18e1226981226999e4fc42c5a50f0a997656cff22d6b069a1e4c8b58c314227e30a3d433c81242698af2442a6314c7286369de3ec28a5987a845a2611643ca08811623689916b2bd4506d3d4b30ada264898e2a628a1872825ad452b2369663ec5a5432ec15e2647a9592cc489a617208134c639ea2261ea6992218e18e7a8dac29ce1de7c8614244f954cad82869f94e1227cb2a1f20f92446594e1262e6539532ec3e4a31a62a61de3fd5b1c118a9f8399f24589f8cf50d6b14306290e50c910911b42ce67a8a8b84b8ac8da7d9ee043c79132e0a8a27e1126983824386795ea28699222865c9ce408f92d4d5))
(br 206
(br 114
(k 9 16 0x1315bc16aac9561d616a55aa6055aee408930b52dc4c49b2b21124ca8a1660eb2047d1b922eac9455842044c9130811fe5b90b2d42dc515792642acfb13145c7310b0ac9fe15639c7fb2a9f857ce74c5df1171322f21068b9ce159264b75dc4c47f94e638b087593245c1027594e11116e3fc4996a1572d46f15728a8b8585452be7d85a8584b5655590a91f21fe21ceb2265397e708a29312b20c71f6ac9310c70a13ec692acc102d5591793ac54d312042054504fc811f47594524c5645dcad8eb514990564891f462d310d22b2a28ca8caab22b298865559102a28695d422eac847a8a4c95616f65418e598de9d60b518ecaa7e3e82d53f2bc3ac3ad772b62bd4514510a5dc63a625b839c57cb73ac565770e716e2acb315f56c5bc758bf55c23c5b8bf1311bc57899514e134c15270857a8a2223c8a285cd452a65659304296e11ec98409111e4eb0b7216ab82d8409d62bcf96541e44457931c51431d311c228a262e887f850afa709115dc0fa50ca115e6e45b8859f22b229cc70b714563c2bca29fe2aee8aeeca870831e408f91f455ce107d2dc24cff654112c984996e59d451f9565612d436258459cbb8fea183fd63057ab2bb8578b7ab2b096a1612bc5bd8b16323d571570efae6b198e1c25642ecff54c31ec98d78de31cbb85b936136498418932a67f86389b1435dd7d2b2a2a2e67824c60d456c459d591451855f4ff0a2ab2ca8739bf16e04695e24c492fa6786789b9ce7c8a9b0a378ca8c7a8a19e708ba9852deac8709950dc9fec3ab616e2ae2de4c9c22863858f2b27cac222230a6f4a293163c2cc988f919e305590cf3bc4c55f0baab650caf9fe4d83b8aca2257c564b397d3045f4305671a40e629ceb264c70bf1611612de5ba862b68882a4b72ce7f81d65b91eab870870aaebe82bc50cb9b72384ba875932be88bace1c2264b717d17d1a42dc2bc896e4ff514694a297317331d595dcc3)
(br 112
(k 8 13 0x7c987069b321d67ca8230e12aa084a986a289882ecaf33c758bb82ccff19e5da360b331e31e679671bc179332be9020dec78b75dcd30eb1a61a61ce5799e0de9883dc2b633d4534c6f13718f16ea29115dc5dc8986f46c33c659fede87a5488d8578a92c6678248988adb0a40839c8133c4a88d96f0cf262a29526984a815944457a366790245d7d42c738eb1b16148112a6982045b91118730abe9a61d614244c2d99e8d88d9fe54aee1021d65b8738de7c86c43628d9f24086acc38a315734db111b2b234df96144aac25a87585390226e3fc44d1b09b8cbae657d1b0a95e4539d608f28cf733c3ac1171a49363c504ff04904146c7f8a08d2379521ee7788b902679761d61313fc3fccf0ff2367586f2a416a7f8af9d62bc81199564bf0eb0c59d657c2bcc585bb2a5e45399e4083492a16e0a754c8d859d8f514cf179040b16c79d65495934c85)
(k 9 13 0x1521133fc3595f2cc8131c7c86399e739ea03e8a196e24d95262153236429615640815d4888f21435bc20cc74fcf533c5148d8c732ceb111067ade31e5590208139c5e4c7a8a19eb791b0952422044c95637833c54861d77225450eb5bc102bba365b84991126c39c336ad84888f33cb7867a165b85b8792ac2043c93e2be54d1131cd30690ff16a679111f618e514ba98618e11b18ebc8ab34cf500d2a2af26784f85157d30c558c5a22698678619f6ac9de28a05115ea29596642fa549112b263831cb56147c9ce608678ba86796a4083e4a099eac8ca8658c75644896e048902122a089f96a679261162cc7c8bb9526184084099e4444c8679262ea2d46093e034c4894e18e5a99e4086792616a27e6396e759ea182179304cf031c6933ca90c32442fa489a66787d0cf5644b93f1823e4b53bc2a62a4f9182444ac8be8ac953704744489596641d6ac8f53e575040b32176304f96942d2a984d9372fac284c854cf52045f4245112a4c719558420431c54c813d5c10fc9c120559058481654585593e4b539cc5)))
(br 222
(br 114
(br 99
(k 8 14 0x58c64d575e4142679315cc30c44c61ad6ad84dd6319b55d850b1b2e56cb9a7e59c17f39c7f96b4c4509935644c4564a15cc58d792ce678738cba165ad3f0b71733121a75cd795ac5acff56c5aca095762ddf0ad9022dc3fc5b87f9562fe85ad61fe5885650b16b3fcfb17930a2dc3fcc295660c4fd0b5045ccb797f45c2b62b6478ee2bcc31cc28a619791173165e557185564372142e08fa5e45e4b3986b58b986cc7fb325ad791737043ad6716b62cc28c3505770ab1732c4106678b145c0615ac8b2ce61826d5916730cfb05146f2e65888b8c31a422e3499ebc982017c851e45796733c26c26c791fe2b22047d2ac0eb5f47730ca7)
(k 9 17 0xb98b185cd6330c33cbbaf207d1867f9662bc30cb70cf2ec5c87b996a182ce67af230a6edcd54c5ac1f4cf08f2866185e5530609869b8989aa2ee30cb91371863559539c18656ce744c5ac538478b58fa678c342c17ec588c99e0d3176c5aee19e2c5671af6144c454ccf5e42e4c145c63c2ed6316b2fc2fd930b12626185888934c23cc13ed570d79995cc5ad8b1cd5d43267dafa1b9734989791a60b9af2988cf30c33c988a99af5e51706199ea089894e5885b97917616e5acd318730c62db9186be8e263c930d35e434c498b6306c796b5e4b997d39c2a42c4bb28465cb998b2f25799e1672f2504cf25c2ce5adb91b94c45e4679625984c4c33046f0ff1c11a65e53116b1aaad85acef31e658bc8bca621fe599860ef30cc10791732a655d8f0bcaa656cff1c1564306bcafa1791755cca116e5f41a6bc869d795cd931933322c4dcb160af316408c98d260cba9522e62ddc15accf26c45ca08b58ff18b35e5cd7d069b16ba8a1b62e6864c6acc99060832ed83199326a199e19e598c10b116616260865d7d2ce6786095e6182bc5b99e0af33d8f18f25cb39a6bc8b389d8b70cf59cd30c32cc504c3b66336a182dc50bae564b3ae6e0aeea28538bca162f27782fc7787795e6a8d319e0b734c67a16b586785e48f3bcc3057ad633cbc8ac9772a66141a5790b12ee24cb398756cc33fc2ae2c46155930cfb48454ca29430bf0cf16e538c78ff16e4d85b84099ebb8459621621fed28f1afa4dcc35e42fc6583165b9a608112a4299e19e658698cf2c4a71a52e66e4588bba6e61b2a30610e4dc2dcb318f5e5731751776643fd7959cc28a28a296e24c7fb16a082145897e2dc608be95928655cc33eceb))
(br 112
(k 9 12 0x204c59cd1fe2d256c8784aa8615b34d571bc3fcbe86186797621639c5b85e4af2ce0d2c599e049654b3a62698dea2862d572b61416646985b96b1fecaa8a61450cb38b330c50cab83dca32cc2365b9d611b32c2cc679a61a63ad675142cc658eb10f33cff5e57707b87d85fa624fcaf20415e9f9310655794c4cb2a44dc5487d85faf2409d66556b6b5312f217962ceb5aca993f2b63ac950bc9d656d9916b0a9af2262858be0a7204eb2a4d31f20f962c54c50c9509556459d570c790b62cb3a8a1026bc6bca95e5170eb1792a41a654b321a64aa8209543c2045c82b8812a4559a65399e428c38fb0ad9fe5f83e5412f245ccf05897e26e2c4c311b0ff10245af22ee2eeb985dcff5e4c2a827583fc658a096b33c3acc346ca90ff2bc19e548bc8a2a2e306332b5867b2650d412bc2bd870811d618f2ecb58ff2c45e4a30a313132c5d8c32bc8b43c5645dd6b0ab0ab28c6f0a32c41ce2ac578de176bb822cbb2c4d51532d656416cb58710932cc8b1593ecbf051a861665e5450af17615b1f4a35accf3dc6d)
(k 9 15 0x31c186549a6628a18a114e14344450af234c7d8c50fb2f217350c564baab65ccbc98f514a133cc303499e19e5e423ca130cc70c3055986bc91732cc108789f2d6458b70cf08799e4c5530baaa62ac54ccf3049f8b582889530454a8a538b590b5040da67833ca70f95acc13bcf509d86189354c2a436854b2a0f2408be88118ebc99e5640f24096e6284f8cf2825c83fc29c54cd327c196588c730c14e498a99433fc15729c6d444cf5e4c13ac31c7586387043098e18931d791b45483fc6d61c2a4989062bc599315d45c9452a56b0639522e4a2af228a0bc87263a6239aac822d792c46d30c152a284398e2bc143624a92e5170a93ecc1088952043c75aa6e0aea408549820fa5640fa3785d8eb26c61aa6176304ab0eb1761d660a6e2c4162cc9c11831132b6b588796b54c8b22e10245c382408faac8609f6638da628608ab1731ee3ac558c11852e6152a18c12b2be8304eb4dcc53e4e70378cf34c2550f0cf21e3fc1c159cd31c143c8130aa0857845cba9411f66386398a0c72ccaf02bd412ccd3204e70c3b821a62bd45040a2e3eca33dc3dcf90778c58458de5dcf71760a13bcc70bb18e34c678459c13dc7c8f2b58c3484504205770e71bc28a504504b32ee4d88b0e08fa3c8b15ace70793ec1b954ca295b20429c6918b0c5902cc985504f531c1cea09171f64b8678ef0a090215b5ac5047f8f27a8fb31ca306f19e37221ea08f208122c614a1a2e30a20541141224e707d11626cb11f63e4bb1851022a6c383fd172c42b256cc50c52c428a408ac9f2e0858ace145705435ac2ec408b13ecf71b4d5)))
(br 214
(br 114
(k 9 18 0x1fe59835ec99676ccfb2d6b098706c49fac66397b7646cd850cf1f46cceb07d19e7c86965462cc29797e41726cceb19333dd118b2fe59ce0839cf919e17f6553f1b33ad611af5e4c29c2a08e08e09fe34a0c9bd2b09b93b2705af1662767f96a34e9883fc9887fb2a445a70cd972e0999216bc8bd8bda223867f87fa42c38c996718e2ee60463b8230231cccaf24c42cc605791874c5215ad5b075ba216b2ce5998b6041e9615815e42d4758d3af242ce11d919362cc28c78ff6bc614638eb5e5951b92f2242c385e5a76053154c382ca85bd7701f56122439cf9654b50b518216a9f9720e71de7057727e32a384cf0bb9125c861982bd808b2acc31f662d7b2f2988658b70c7a32678bb9860cf584619776cc4c57918275a861873bc2057f2ee2ee37864c9bb2a678a18ba97b11764cc39536bc22ed7ace36630c1bd43326bb861a62c787d98b0a18b34ed7719333c2ccc9ab60d322d311db199372448c599b31ee0aceb58758bbb5e2862bccf02cd6169d9316b30ead8c10d7ac22bc890b3b7298861d5b2865fc282cb99b30eb3b827f8ec8b797f2ce62ceb17b2de5ac1bd6733c1d630dd95dc62ca19674c4132d79c156cb71670bdb1665db91773261822d6c09d91435dd8b1435fdcd5f545)
(br 112
(k 9 13 0x13f5845ad5b08b9ee3ac7cbaa0a333c132598cf3dc2cc67976a28c58b58578cf5148130a16220469c9f96e0af33c6f254d30af19628a62cbca624a9532be4fca71f6409a61456547d97962d312b61029f9760d21a656d791453ec2fc7d92a504eb0578b796b12a6994e12abc81467b88d9a64aa2e12aa099e22e156a095b3e4851450bf5a4618cb14122e6785153130a5a4ad85a4c999950c18667a8a5784c4c317e32d8743c61c1773fd1b11b62c56d9918b61c9f97651850c8b04991122cc31433ec3fc63d45366a093f3ac286378930ab07d28d6b2325151715b69445d691f622ebc8a9b0e5d824d172cc2a68b822c732eeb58a29f65e4bf3dc6d1870a333c56c126af8ab15b1665f824c812ecff0853ed1b04998626e57c2dc4f98610a5fa364fceb19eb08eb1c1143585771b34fc4fd87059b0ead8c3af228a50cbc8bcab6b48b4859afe59cc595b0cf5e44fc67ac24a834ebbab65858534c236ad86cceb4fc58c8d84aac22ad433e4b5)
(k 9 15 0x6095b286bc9952821b32b675828a2e54345c126a99431430ea5f4ef5e47b8b59f26087794105b9d61bc106759131666396a7a99e0c31f611762d430b95e4ef1532be49875a22040ad62645a42dcc7504bcaea2d65e4c1040a86b78b92eec59562364989913f1824f8de31650c59d5b2dc2ac9b075840ab65b85ba161021024a8a095323ccf1532b64f98e5a85a5411323042ee408704815ac64cb4a8216e27c992d5453d4d30a195b040a8a2f2679ea15b2ee409a61536144fc59afe30aad8a98408f2bc98e5a82b6639450c72bcba95f1141562143928a186444c70c7144588da2d67c982088982182c288a19e0c72d57917950c812e4e70c38e0ad62d63fd216945ac32a704d316b31c815d432c21e658878379fe638514ad98e2eccf5ac6d16b18614657943030c4091e2d6a1922699de1b538240834c8927e1b48f2865a8578bb3e47d8988515610638c3aeee0ab650cb50d31451452d4b30d350c382a2a62b58fb17f044c59ad6a293f31c5ac63ab616aa18da0b356d8539c694262262b48da5d5530b092a16b245b350c254244b3a621534c46d14322e6782fe5ddc150d695140992ea5ddc15ad5b3dcd5)))
(k 9 17 0xe562cb09670d999e1811b46ccb539c75bca2c262cb380b523ccf1867782d4c539c9130419e628c11ca3ec759797442d430c758d33045e4e70619d65dcbc9ca5c830cb199e07d9cab09f21f611634e72af2758548b591e59c759a6708dc86a8e11ce3e4304e56d43ac7393131c2d41b45a98ac286fd8f15764c6ccb9993695610629ce34c11e2e458cc70f9584e71d518a34d99304304b08d7b0a2eeb39ca1772c24a9c28b855cb1b0a3e42c6c28f907396a609f65d5cd5645d4368f908bb165e4c10f70629593dc988da5d4d50c50cc982d7b0a18ecba2e332b59870b95e45857539c3144c5792ea304eb03ac518cc8a32ecb1187326b08da34c549c20c298a31ce70c11ce698739aa1ce7c88d8d33846245e5b30c7254eb2d43e461d9318b58430ec595961431c609876bc304584759c2bc9caa981867085e45a9c26c4cf06d3543acb0b4a4a8658708709ee678eb08f1c2738d31772e439cc12a4163362564c539c3dcd508b2360da7b9c21ce609f20f90bdb9a5887597b5dc1f2d8993584e11771825c875864da5584dcab21c21c2c9af27283846d06fce13a2bbaf2cca862165acb38754e105fb2635e679ca3ac1a6608e112133cef62c764bb8c107d92130433ce10d79663ac5accf18272b9a4c5970d51730e550c2e67d9876bdcd6c433cc786d3262c464c3857740a19e1c233d937345dcea9a7764e55e42624a861863982bc81a40d2bc9d660a42d287d8ecace18245daf2e635e7f4ea9d90b13a26086bcb10d89e53a2368368cf2a5773857966545)))))
(br 70
(br 198
(br 108
(k 8 16 0x1cd1593ad411d65659d15ede9323cceb0cf3dda90ff2d48b9412b267b262ce3ada10618f71ea758f61e63dc7592e5a461d5b13f22e734b49811d739ad08758fb075b2a2ce7db52ac850ca9b1e31e7d8ff76416a7988b959282678eb0e1685617549507d8f76a46a44c9ea1ee3d47d875b16e6875829d4124433c8b8fb6a433c75a8a3d59d0a1b9a1531723fc956a5d516950cb38f730e4fcad9fe0a72443fd95352b787da6e1f6352a197216a61cf57f4a90810ca8b4ad6d48d49f6316b092a0991672d5a915362cf56b4254ad89f9b115b27ec3b3a1453ecac84cab662dcd05ccc33acad8538fb1729f89fb0eb0a422e605c92ea9830cc50b72655b61c56c236ad94215e284cf0f34fc264f707f8cf54d8b07b3156b0e113f2ce4dc66d6b5642e469aae7d8316679c21c2a98ac9ee1727da2e3621376e4ce87db42ac87db7a1ed6c4e150585)
(br 112
(k 8 14 0xcb50cad9fe0ff50cabb1612a32aca8c32d64a89906992aa0b523ba76561067a1e0cb11e3c8a31227582d6a08da2cc5acadbb27b98a0adb52b58a73d42a43eca09d60f2166bb98a1222845499e56d9d66427e46cb51ee34c19ed48d48913142e69f8368eb31561664126698cf095194a913f13f24c33c5a8a93fcd09110b5565cd7541b450c878b09a92d433c619d611b2d4a30b31a92d25a93134c9506985ab2ad49313d5ad0619d633a6985ac61db34fd610859323fc1528784c9ee2d459cd35ac61ab622e1322ec3dca3152332878678b334d6b0d30c59a6b58889176acb50629664c488898b1e166c59b318b3fd8754c34c1856b062b361667db9a2365ac9916b05995b5ac4a9a65a8878fb2d246cc308d8d32d44aa2eac85982ccd3b7234ed499913f1661667b8d32acceab20cf4fcb590b24c6c4d4b1e3266ccff50585)
(k 9 14 0xeb2d46b4b58b933c0916149909959c16e33d8b28630a11e3cccf59c244995ac2a66785bd3f0d4ade988b32a462cb5b5a2b60ab30ec5aa6c296a6984886188b0912045a85b866479654409961962b2c2a823eceb0f31d60b13ad850b3059b0a7a8950eb19e798f219d264518f30cf22e4b8cf3bc504eb1ea2cd852442445a8eb2042ac778eb08f30c584fb484d30564790eb18f21e3caa616eb08611170b92a65856b0f761c9161405b9d65c85cab23c8166c29323ac9166430e32eb5aa6137614caab2137564fb0699221a6ac8ac8fb3ad614841ab102a98b91614fc2e587614b539cc50a70628f519eb58b59fe30d21099050ca295eb5857b0e7a8ef43c50c778bb28c2d640845cc539c33c73899122c282d673966908b592a0499724a8c50ab16b25454d87282c29e612212267825d850c512667b1622ed79433bc1729f9f6698c28cf0dad086d254565850ac95b614c55ac8b067b3235ec2a820578f22e49545c1b42d6ac8b3ab6c293218b30e908a995b61445daf286e68c29f67b8204d4959614204ef2d4d5)))
(br 108
(k 9 16 0x1d669834cb5236678c30f52ec3fc7b84c9d64d87583fceb2d41a6619a12822bccf3cc176a29593042d27a8fb0ff39c39c3d5b925c2827b99e11b5e4bcaa6b989951454d8b5e4618b72828db9e6e42dcf73ac2dc5f8f51412853f1572822ae504eb0b79a633d450a325c29c2d4f55a42853f3cc3727595b1b94fc27ec39416846548d8ff5a416eb48ca8e70a73857705b8fa798a195b6a4372bb9871873cc2dcc3ad27a96a1ce7faee5bc5dcbbbe660d4158c3ed3f16f3cc63c9baae1feadb7a0ff3842fc6919522e2d4bc8998443eda1215fd2a41a10fb2fc33cb495e30e3ecbb1824a8995141d65a45a54127cb18e127e14546c9f8758cf38429c23cbb99e2ee5b86797732cf513f2bc2bce71453ec810a99d65dc58cc3ab6224b48f31691123ac4c8f334c5a4799613529f8c1254b56b438412a15330ca0952de8aa1412d4f505a87fb2a5ab72504d08b22b61a6ab8628b554c6f07fab6505770a72824d87e4b556481054c55654624505a13d432c4c8b538426d591e66c5ed02d5953622a89102496a70ac2c2817e3784796ea299513f0fa5141767f89f9e62f2679ea5a83cc75a8a2eec3879aae4fca70e70e7514304eb30c39c9f8eb5643ac1fea286854527c4a9573045647fa7e7da420759c2538c3029ccf1862a91219e19e2dc20577112538538b7186d08fa14e08f2ce539861566581f4971d65b9320cf6e4d49611610b2ca811e5f8b2708a29365645dc44833d7732c4d8fa5a8a28a28a29361f6d4912564c10bb17e0971febb95b0f6132759860b50d318657ca723c4d99e1366092a16e0eb2dc14e5b9fe2ac1f44caa6ca83ec810b71f5a90ad9762fc5bccb38430e1f67fb7230e44da15143ed59284e5)
(br 114
(k 9 16 0x5148f2ec458a71593ec514514e71322162aca70a711210a59b0e2625151732c14328ac79592ec26cb714e2bc17e408bca364599e19608f34c19e5985b97ea282c99615e264ab98619619e32a5b94e1964dc5b986264eb73c342658698eb2dc5f88b9a133c24c5b98608f16ea28c33fdb90bc9d633cbd845d1b32c50c50d7b30c33c5b85b9a622e658699321b92dc65986a28658a29a630d575dca91212ae2ae8b8498b71fe6854513261c7d8b08478693ac909570950af18725444b4216e4ca8a0ff28a379771369898619e09916f684fb15e61ab2608ca8478fa0fa759a6304614c31bc204888b74c4204c484dd571bce105e46f362d9837b1ea282c837986312164cf1827f86a5950ecb2a2cab20cf16e3e88bab20cf564e10ab30c2045bd5915946c29cb71bc1062bccf1867fb721ce1d65b85799e2b66184088932c15eb998356434c5b861ab232c9905b84118f32c4c959654655f9614326478dc9b16144c9c230a33c564cb305610b99a55641e44c9590b7ab2409960e15e5b30b71c233c6084c98632c6bd5963c5bcaca220ada22564c31452b25f8cf3fd770d302accb5647f911224444699592642cc3fc23c992be449861fe32cc126cb5)
(k 9 15 0x2dc16f4fcbb9d627e7999e19658c4593f15e2ec5158739c2cea28afa3630ab78b48479022ac3cd4513f46c505776cc3a2d48b7b620f22657931250464cbb86f2de408bb9871e6b3b1e08108961d5311b5dc79a22698618ccab216a2a4ff0a93ac3fc54d8748430e4c8e71de45a8a12a484b51861663bd171593ec1ce4c9532c216e7d8779861dec391e1f63cd1b0a9242559a60bf10657ceb1ce2d45e4ef0509d63bcac986679821a134c26ed09d61a43ed59117304204332564e71611bd664eb1e4664910fb12225490982d2839c992c2504888952b20cf34c39c30a9f91b2dceb2042c2738f50fb564304d3484b531414122e7b90a28a282c58af2be548c52b20a32446e4a28a2aee5496607f952bc8d3186ad8a085f90a2be32c8537a5dd791f615f3fd4114162ca91320f2629d637a2142363785f8cb3fc3acb490f0bbb1e16333cff50430d5b17955dbd1110bb3fc17e8d8de5a82845399e2ae5f88d88b9fe6590a54bfa0c79a6bb85fab61462b664d1b33c33c5f864d8f34ceb04aa36b48bba22d68342ad8c5aa6504a909126469c56cab8ad9fe5bc6cc55d5911b3fc5973c1fe409572b2bb96a18709934c5bd1b2d561614e1))))
(br 190
(br 54
(br 106
(k 8 14 0x1315146287098b3e4c284ca627b8e5131304384b505f8ef62c2a6cba625fc1967bacea295f0e158587089b1659c32cab3dd8b2621ce4c97613263aa62625a8c584c5a909b58c85aa659cc10950a3316e68a9b520d4b2ea9a6219619e4aacea28608b50e51ce558d58a70ef33c4d98613639cbb0f716a394cb50c28a31cc29ce254614c12cc2441eea195e19639cbb15331c244c1315170d898a584d4866453bca6a5970f919eb385a4ef35233c7f90f62c62c728de98b614b38c155c3e43e4f71bd3043059917b395430a98f31ce608bb1972de63a620bb15e98865d870f76a4cc87c9191f5e51a93e24c4d88d8bb24a8a1864c1f4f96e41f49099ec58909ad4c4d88bf8c398d62ca1b42e6a8ab585bd730c156418660ace614b086086085f8ef5ad4524c18aac8c139c39439a60a8a9d95f0c11561825a8e718f1ce5da8630a0a730cc11760e1614e555cfb)
(k 9 16 0x1590d497932c4d1312b2c29825a9ce09d95f2c5790ab50c7b9872a46a4bcb3208f50cf9157304c28bfabe16218e8b8bc96a22e244c10eb30cb58d797961d530ab1f612260ab27398a18639cb58f31d60ff1435acef2546a4a2af235645c8d8c10b55acf9065ad65e4618a182ae34b7abc8ac88132c2f2d996a304eb1172f27b87596b3cc2ae8b823d1750c31d6b1173046f57939cc533c19e5985886785dccf664bb0c33aca10b1152264564b331c21e61ca91793ac2a4c70c71793aca132c2a42a65f8479661532fc599467b8679860d59f65f8cf14518615267af27581522cd9923c45c6185091eb185dccf46c54c4588d96345c3bcc328c2cc9931c9508f1322ccbb8598514a19f6618515770a150ccf0bc8e65fa3612a46c1d6478284fb46cc30479fe28a758bb2cc46cbf6ac2a65fb0e5a823ceb0cf46c46cb50cf0deaaebc98e10f5e46390f6f48b1572bc5dd631632d454d1b61445cbc96b3dc2ec3dc8f067a365a8af0678fb46c7b9467c85e50f1171435ac28d793dc33c8b96b31c2c47d859986758d8b0acc828cf761cc53845dc5dcab04a8bb943734c2ad607d2f2254c289b2ec32caf45c5dca733c2b2c2823ccf196bc8678a99c2e697e1852ee30a599ce2ac09b45c5391e6798e2ae5ac7d8bca8a1f650c1d64aa2239a4c8abb0a618a297e12a2f212aa1a22679622f22b22dea29660e723c28abc932758acb0a15928688888af2ab95f356164a18e12221667385dc952848f33c30e2548f1cd514bf14339a352bc82c27d91e7c82cd1117723ccf0fb09550c515793ac1c2bcb0a618d49cd1596d4c29965a8604b10cf0b111733d811860eb1541fe2c4c35145147d98ed492a3126a428458aaec28b38fb1176d431c7d89925559304e5))
(br 114
(k 8 13 0x1aa32c15e6a93615e5bc7fb420ff6843fd532b26383fca195964d6108b8b76754550d6b735b9284514ab95745d0b186a2b7235262c735435aca90b709514e6a98e2ae102a28d0952bc8d796a028b26384b5584cf15f1bd2c2bc8d09b930c54c2d4a70a7284c73ac2d47b80b72cd6f6e426c5a95e69850c9b0e72a4c305b84dad65085adb92a423cb533c2bc30c7585fc9334c738ac95e5a85a99e265613e43aa5c98706f5573846f5455e45e4d08d89573842ae70b725659d1171436fcbc83bc7fbc6d8b5219d2e6a28b598762c1a15145caaebc8dc8deb621c2bc83e57b6a54373577)
(k 9 15 0x81049ad64785596b2bc19eb595f39c5b85aca192616f5acaf30e799a63ac34c2e6798a191e778eb30c3ac186758cf2542cce7054ca321e1e6ab9a6143694de9d67c81022c4d30cf3cc7592a664910f915319e7786385595343ce70bca86758bcaae1e61436d46c5310995e4e70ef04b2227399e2f239ceb75450cf31a93e4b48c3a626987c931119754b4898a1e7387d9d618633c588ab9e61967588795730e73b7a2a850cd31ce3ad752a408f24c6599e16224cf30698a1a6254823c3ccab34cb19873e4e70f91621ce548811695e4eb2d4c51990cf0c53e4254c73cc28a5b8c50b214328c33d45254f71451451452ee7b989352585a5255170d322e7c834cd29f228a4a9995ac262a28579f25858724434cbb96b2d23e42ce1de31c5d8af5ac32ee6b42a28b5aa6988598244af34c77986908316698af0b59a62bcf307795e5587995361cf935a0699f2e69692c23621cec3a629096a6a86398b1f22f219ea1b9a3321aa126638f71d64a8f29992a45848b8684d8b6a5e465952ea87a19e10f32ca90678c53e4f71d50a1b9a5842a57930c7d9d619d16661ca9067b323e4b10a925425454972698aa09533cac8ab9f2d287c84a8479f2758d6ac60b49b35e4eb2622cc354479f21f228c3ec8f6742f22b956698589cb1435a450cb0b2635a2a47caee8d8779932d24c5872d4e1)))
(k 0 0 0x0)))))))))))
(vacT 178)))
(vacT 156)))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 e178 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154, e178]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
