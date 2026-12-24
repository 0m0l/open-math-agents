import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, false), (125, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, false), (147, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, false), (175, true), (97, true)] (rootT 1) :=
  ⟨(brp 145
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
(vacF 103)
(brp 91
(brp 155
(up (br 162
(k 9 16 0x37c21cbba4215e0d363d673068985f5690c35442d4314ed22a0bcb262ce99b7a89ae227a59c2b24ea327084f4cead25945c4c093a34c58b662bd67066b3a59c5e4b398119a708994642bc3b463132909be0b895e668b89652fab38578c32e2a885dd711770af4f4e15a415e315710d3265210b497965c9a9510ed266b882e2769a64ca2674afe1da354d59a517134c0549da335a55c45a876932bf8d28c098f3064d4b50870578d32d4e10b3b4ab899a0e15fcb89834f5150b50bfa26c988705a9da4c87698a1da37c43862932a8831434c578b5335710ed18a4cb4a9086a830d833946283266f9461863542bc8739446b3a10e0628fe2bcc304a889604df384cd465610e117f2f64b96f0898fe11363c30d7f2bcb79a68380ed19ab096960c60d5b0d3060cb3ae26a9c63345f4669c257b5e028da3354af08711e44c1a225825b46579a634e5ec1c2e08b91ca4e8cd1da61b1e171242bd8618af326b381a75f4b0b3af796760cdf46c5fc5a4c0b3a1f6b08a88af0b31426f8fb60c2fe7d8d30d31a32bcc317b32619ac09be7482bcdf1f6b3818ac186685e56730caf6bc2b259cd30971671fc2ce5ed6904ab62518cd2bcc363c60cb384c8af2c420ccd37d1b0689a6066ad27083c89d19a6a9861c232459cd51a2334df4642d259daf0670d118a3f8698b48f530caf63c0c92bc669d23b4133544c90af354e3018aa8a665e4c919a758264ed0ed09927c3b47f15ed985785a4f568cc334d7f44d4d)
(k 9 14 0x13504e8cd53416930c37c618af34d4d6440b4986a69422d5832ce8a833aa892131259ce69664cc7d96708d485610b097d544a49d21be57ce69872f67d8998af1f4deb223246288d624ad96132274a9a8a9d622a346a693505ecc31d68a93511560cb10315155348d8df334b3819a8d8df595213d45349a8b085185797f28415ec08d107f59cd353515017ac0a4259c2847d96753430c708b294d324e9454eb1692de169534a0ace068a9ab4872a365882ce3151b20eb2a427a8a0860476a42444a4aca2c21f615e43a928a8b49330a49a64f841863d692f6619332bd4d335770335195a47585bcc31c62de2a26a9933b4674b39be9082c2728cd3841ca8c876979484bd59439419d69462b02998628c797f2be186c89cab483b4c30b491e12a3c99aa8807937c689aa1be7a8c55a5195349eab2057cd353515034d6530c30d1519d27a1aa31447830c669d257acac3a422820c3354cd15f30e5fd7d057ccd18a61866af2a6857d612920d33062bc5fcafb4661a9a8a81a6c998763c6bc354c35fcafa7ab48355690669d63a46a82be74b022be75a9a525151da9985a461c5e4a0ace57b5e0889dab287a96918a28c33471a663ad4d0584e91c2618d14540d930cbcb029aafe066b622fe908eb3b4a683a4c31d68a95926a26a364759336055f54513)))
(vacT 155))
(vacT 91)))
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
(brp 103
(vacF 103)
(brp 91
(brp 155
(vacF 155)
(brp 125
(up (br 143
(k 8 13 0x72828ce51650a35b4cd29a565750a697b2ca728ed6041bb594e50e1135306728e960446c6a8669d22c23545ac334b6af6a09313957549c19aa68df2b20b918337d595ec5ac19ab68b923ad888eaf6baa2a1825d46a8cd1ca19a344236669c2bb85d4e505f1a323c3199a0e569c29cc8b3668c7f30c354748ba86694d3a429a669cabb8b88e505d56d2b26a8322b69ca8da9a61946262135395270ba8a49cabe91b5ddbb0cd09a94d644e508d9993348a8bb8a6931644e51a724e1aa6657732ee395924e4c4bbb9a161615db5d59b0a699a35413a668d11aaba817261a6a4c44c5753957321d5709d055d61474cd2b223a3543557b068a3a354669361755cc1c75d59b55c8737c1c22f63846454d3356d15719a939313940be9728aab20e557c70a4e4c4e95440b92c266a2a0b92528e88e9366f816ab38b099a8e9c20c1977534e10a494129a6186b4c19915845c94d3356d39569)
(br 111
(k 9 15 0xa299a0d533472a9a4f446cb492905cb36a2a3a1aa4549e82a248945344534949828e8de066a9a385590ba94d38c5c89d25232466a3a14d1c260c950bd967534c199aa290a1c25145c85347b08920ccd5842e6a282c28a8b53451d0630668b3a2a518514ba91559c8366c5f0ac94515928a30e275512d2515734744777c23a63ca2aeac08a50cc66c198c6538b6868cd51c6ac93505d4832e48d8e34742eaaba8acbb9626a2d255ca885c88d96266ada236544ba846ccd5349e9155649885c91b1c63125d4d19ab1ec5d44ccb4972b98998baaa219ab4ace2ea29c568ba972aba3a2ea1594757304f51d5cccdaae19b6e4c188559d4571c0e55a4a88355693345aada1ca4545a85a4b12c266ab22f2604ba82c2f78f622c53b065cd45262d990e0b08d528aa6b363366ac7b16928ae582528ead22b28a82b25d44cb36bf8baaf6a2b8617b17c5ec630f65151b1a723611d19a2d4acad24cd97019a8e9723556905c82ea3d99a4ea3a9985649e975475455cc1c24756961c8709d11608e13a2fb8e16a09d16a8e9922d223aa88b797551410a328438852745f334630a2a2a4a48e86693128a28a2742eaa2a9a8eae62e24756f1eca309e94d454a891b11b384236534cd1aa0af97546c6a84497266a2a4f5590bfa66264ba84a8605cf34e5fca699a0cd5845fda52d28a9751592c25b4b4a36d9a8ac193619a2da09b544534c89675f426c50ada4e8a895915957cb909d5145bc5c8288204acb06b78564b6b065c94526c18c3c843ada14d2de4e8b9605613351504a93a17f2542be4a96f1ec539c61511912fa5a4c396f4545aac210e22ab08852de4e8234ba89d2145456f514cd0b3a8a2ce4e8e3056ac25bc1ec439c6af82a24aa8a13a304e3534c9474eb)
(k 8 13 0x5d51d26a5caae5844751b0748e117c13d3856129c9f17b16d464988bd9da4d49e834d570ba9a64c8439c63224f4e14748f63c0b088f6eccd03348f35583132a28a8871aea0a338cbd19a10a0b52d2b0b2270a3abf86685eb42314a499a2c56d2ea04d97728d753b460c2ae584cd3854527a14634c75828d912ea2d4c15942d56138c28c2d4b483d9467197a3342cc2d4b09461164782145aac2c8834cb0ad29e9c28eade1ca0c899ab6a324d49e834cbe89d172ab8c885aab28d82deb099a7582d56127a7085a4baab22c404eaea609692145a85ab46b09c60b95ccd182d4bab561c6d1ac20479a63359b46c874755f))))
(vacT 125)))
(vacT 91)))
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
(brp 103
(vacF 103)
(brp 91
(vacF 91)
(brp 97
(brp 131
(up (br 110
(k 9 13 0x4e8a091d15f4d575038489a82b28b09673846f89b18a8da3ab496a0b4a6e5d54d1692ea46d1d27a668af8b38c55848d85a54127a9b9b2051a82b685184dcbe96d294970be93a12e9b93e13317d322a693a57a260a6a6e26e53a22ac80a5244ba8cd674b38c55bc14aafa368eaa22ea09d5d414abeab2a88698354af0cd13a604baabe8981dcb49aa585595342eab08ba8d196b584a8a368e88984e9673d43a49b13715f2e215e899aa69a7a90837c579a61220e9584b54d4a88c28ab8b9ad6c083a53518ab08beaa24c825cd314626c226a893e2a25b44f8699be43b4e0518a726432e694538c652aa25b41322d424c509aa5785089937cd309f2de35457899315711332f629c0d333a4493a2a21676fccfaf6be80c63c98a2f669ad20c0aca5eda34dcaf05fc631a6b985ec9b1a6b48545215f4df16d02757f242e1890b360f2274975f4364488ce93a31e9a96d18ab982d2629512bd3727d4d010e6985a89d1bc2b6584e94dc0de21cb59d259d692828d95e2e6b789f38545)
(br 105
(br 111
(k 7 9 0x5d4a282fa5cab24f57d2e690942a2816a4793643972b69aa087274484ba92a262514644ba96a25257c9d26d1d252b4ad2255452a23845c93a305591694f409b274b918210e57c14226c874a4b55d43545a85a4b504caf25ca3a2be50895354548b94f5213d42fa5a4af1d20a911e4384394d2bc950b496d1d428a278948755b4b116f27a909512de4f55f2d24388f26ccd)
(k 9 16 0x3d44e8142bd9ea908d905a8cd5a4a885e4f5484870e11ea3141d2a28bd1aa29a2f57d03d5455345e8d55a49709e9692546883d46a8a28e92d56926c09d28a5a4e14745d4608d927a27aa2862ad27a94eb780b53d474ad2b7874aae0c53d46a8152b49213d46a97a4babe3788e86694e09e9aaa294217d2a2bd89488d8bb8954a4a95a45a8628b391327a5484499a12a3144e8a914d10e5a4cd1c42b2a685a573282948ac89494d1e4a1079314d516a1ab2f6bb97328213a8993d265451290711aa28453afa2ca5442e2a29512f6d1a6e1522843885e9aab4a427a8245450a29215349517112104a89326e3c9695154d31410e1f5452d42525a4a692a669d2578604bca8a27a2f56f18113d5157b05d52128ab5868d2109d2f6a885eda35149ab7e1a35149a83d5211841573d5212e45ed3d63c3349e9571292624d4b509d1ab2d6dc8baa6a0e96b4ac86a8b919a2d51368d455bc2b25d51d1b12d6ab85b54d1352da2d4771712b29e8b39592e54505aa8a05ca8ab39573d52167d7d016a7a8b20cd3845eac2b581c4f511d2b221ca6b46df8334b695917a9e9a52da5e59b062adad193d19a5651d04f466a52d18d899d19a2d474b72372b0a8ab785148e93d19a7a8bd14527a2d5710b519a0cd2c29ea3a708538514d518a1b27a8bd2854d63c33ad88a6af216d3d45a8668f5252bd89e91d1793d4e176c1423045a9ea315c10669ea5349e97a16f474674b59894f4a68d1066a8a5346906294e2bc5aadad1823a2d495172708bd5844a425266a8a4f45b466a9a4db3eb48b483722e5673d42da5f5672d5450b3969172a2b1e5444f4a2adea089e8484668915a49b0a69750b4a7aac9aa31427a6c813a5d59f4f5213d42fa908e10ac96f3d44e9b28e9352843225e4b0ad2334909750ba969132948b48cd524a09ea4d4b505a9692a22ea5f5213d41ea90a7a1652d2908acaa213a0b5184b2af25ad75474b957c8f))
(k 9 15 0x2ea4d4167354e126aa28b48122b695f226768f55441356bd7331ea292e1b20c55349eab24d42d2544d51a229a6c8275512d24846c91e1213546c98a7a81d2b2b7667c5193d29a5a4b98b29592c25c4a6afea28565212822d2a682fa7aabe15935437c6c9ea385694f49a8bd8c50b8af63b44c94d26a6f8274c526a6a85649d0bc9775654d385452853700f2b494526d6d06756928a7a9c20875d5350448610f24d8c55d45d45caaeb6810eb6936a082daba85d56d0ba97d5a49b37c5f4e14a41755a4df484f51754d455c16959c589615b409e2eab6ad22f25852126c9a9be0669656655734a5b4ce86fbaa8d9992ca5856938409b5bd492ea6ca3aaf812937d69282594f51652c25c41692e2beb76274e15149aa6e5a8b68b6aa23641aaa6825425d8311b534df4756911d1ea3b41b22754d14d484c50d51da3d43646f8274d1ade1be5cb4a12a15a2e44a9be3d48729a8eaa22ae5444cd8329a9aae60cd5347a9354dc3d49a86696109f54430466aae13e6c826ca890246c2a25a5915e45a56737d1d1590d94752157cc9))))
(vacT 131))
(vacT 97))))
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
(brp 103
(vacF 103)
(brp 91
(vacF 91)
(brp 97
(brp 131
(vacF 131)
(brp 143
(up (br 111
(k 9 17 0x1aa2e49b0d5172ab85781725195721d1d5442368a8544b94756909119a1ea90822a66472afe4b8949215f4b697f1611724a5816f419a8eb323959b15923a3957355c454a68a68548b519a949ea0ad4a4b089496a8e9590b691d16ab0ae611b0a94a4f5058a528e8e505a9c2b98de2da0b13d54d09516a8e92eb48c885a4af59c15ea6ab2474c082b82cc575340955654d2bc2e51d132b98b8847573534975445b4a8828d6960c5b416a2b44a8971728e9155a4b108f136252474911922922c28e96a668a68b29ea90b0e8c8614ed0614611725a85a9cab685d4b08975b45d4f55a425d5150410e5344c93555c2aea88a6951484d505c4a6ad2605190b6b36a8a366e82a45447095e2640b52a4a8a62505753d44841752d4768dd69d5959415a7285a8c29a10a321cd50b50b91752d4e5584054b0665cb53b425c5d4b53951b504172354579ea0871c260d612fe55cc49ca8cada07092a4e91b2c23543d46aa521aa334a89690dd1aab6825257ad27aa32a68a888f0b6aea12ea897213a594648c09692d4baac21752d5294754b)
(br 75
(k 8 12 0x1da5043b5571d204d4eb1daba87291e658455510aba6a504e514d22a2be2f4a69ca479d2be87683156d39426a6c857d6d17a534e53045345a85a8bd28275817a2e54b504e50474b51caa59213b4cb0909da4d48a82a25c9815f4a69ca74ac21211d20baa965a9213b4cb05f55f2d4a596929a72a5214629a90809b18a8aa9ab6890868d4d4555952c5645b47a9595fcb084846cab23d54d5444546e8939352525a862a965345e9295b45052728c564136a0aa229aa59b214d375215d40af87121d752964a56d0c50af93a30519564242af97149d573545e461ca5a425d42d4a092137415f565153a4057d4f1b1152b686aa4ea096aba8ac8c930215f5654b1ba909da0588c113a0f662adaa69192520b55d42bebaa9e05e8d50e243aea18758428c2e5695d54b5b5413951b)
(k 9 15 0x3540cb0912d28da9a8a8d53854b0e52d246c3549091b0cb0bea2a7487aa36b48728d526a47490aeaaf83a48d98a023d615b4d523670a965a8545652d60a6a96355150cb11515a8dad2708a58b08d5196379ca8c82d452c9d3ac24e52cd515146ce9324484544a5946048b86a88ba85d54f535213542caa894d0a7a9a908ba8cd5051b3742e609d5348d9b2648534cd13a25259c2d24a4cd306c385a5612aeb98c388dace379ca8c8544abae661c2eaab95a232534908728cd16d2a2a0b3629a504908de8d9ba33e135262728ed1baba83956917507599ab0aa255c1912eaab875aa24e8628728d95456125251a9a0b691529a728ed1b2b092930428c2da18aaca2a6c821cba9832821892d2ba84eb22a6ada19f50527394544dd46cfb29c2ea1aa4a54d0d94741aab682bcab9c2aca2aa583542ee93a36ba9692ea55c93a362425648f454949d20aca2a749c20aba2a8d9b20b0aca908b692755c26c49d2125224e9aaea6aabe2da484c093101fd1b2aeaca2a0c155d1d52cb50a88544af5952119a0d50992751511b14b354b5115196354b48b5334e14641d65689a8909da364748b5028cab9d6568c5275610454a332c7497224e08729ab98acabeab83d5a70d957c5654d54415ea68534d95b54b35457c5182caafa42768f50146b494b534d90afa9e2beac9d28aa3664815a4ea9a05aa368a8c13a4236a896938416d062ab25b54d46d1526a6c822aa59b209a9365a8c113536493aea1b2a89aa7d815954490946a68564518ac96d2455102bc51aeaac94d484d53749f))))
(vacT 143)))
(vacT 97))))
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
(brp 103
(vacF 103)
(brp 91
(vacF 91)
(brp 97
(brp 131
(vacF 131)
(brp 143
(vacF 143)
(brp 147
(up (k 9 15 0x3743946ea322d219aa89751ca7d82da8c91e0e529e34d7d0d31f6b7ad623232469ac260834c648409bab786e843847b061ba5e9cab0a22069ab276828260d6d183514fb1a67286e8c90993ec2e2be81ca33583514fb0bd4648f1451192f46f5fc1650cd5d4ed05b58317a7d8439a672a821ba3ec69a3ab786c8768dd61c1dab89a61ca4ba9e8d8ac8378d323a8d86a8d31652da34d411591610b53556d28a8c9ca26a1590874d4b52a21c2a282beb596651521354169584b5151334059a82b496a2be66aca1130875d5b90972d2c1a8a8d9ba28257c6e85a811eaf96a374e52a2be8314c906a8e523c4a8c534c5ac648b89a63e8b98c9044ae26999a2d614f21d1b1412c253c518b99695fcb584ba36c18b58b3384dd5142d66ea7a7495e15f38415f5d4b52a22626689a93a6e823a64ac208f474d90fb08f5f45c9da60823d4103c9755ccc908f34ccd069afad39572d65fd730c7aeaa09da0ca488a316ad38b597f146c1828c4bafa5cc991c26ea8a0529026ea7a08f5d45f4b9961306a2a6a7484d48714123c2ca314d323a1750b521c81375a72e20dd1a68e8748dd1b29aac22e51105aaea5a42be5aa6a2c229e5cd4108f09d0ceb9b0619234d7151402d49b5046eb4e438bd4440f27095f03c93219d5fcb5b060dd28c11e4eab270a8a335190dd4f41a71852b6af97d56457c64aca768c29191612ae5ad735140cd13a5d48f57c0a55d4b0b0e18760c2755f5acdd4f52135416554409b2d4d50b534c26cbb99abaa82051b066c8e101dcb889b11e749a6668cd8be8e12e26989709d2da7d9aa15b21cbf83a97110e7d83354f18f2da31ea7aeaa09daa282b6be82d55957cd31b21913ec668d33851d46c9f))
(vacT 147))))
(vacT 97))))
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
(vacF 163)
(brp 103
(brp 175
(up (br 148
(br 171
(br 165
(br 117
(k 9 13 0x76a6ace8cd1351dabe8c5a7a047897314df4742c46287aa72574668ce23a3b447430c4b952478832ba5e4204574bc8aa4389e8ed23a4b96a658bca221792d43b41dae596a335810d19af2d466a3a6faea0c54d49e8499da11e20c574a105a8a120c2d45094d23cc54743349e93e234508cb15d2d49a830d592eeba9da196ac89314a4791f1422de5d5a30b51422fd8b474870624bb942ae8d1534c5061a9a66832ca505f94a4d49f0508d6314933b427c78827d5d1da5f85d55d0c53b4a14746730410e608c30ed2fc1a230cbf2c411e1da30cbf21c3b4972a43465749e91e13215d66cd185f45d6cc6199617e8892e19615d17c7c97d27a478ae98b47c872d4e50be8bf1eab28674be88f62d350e51ea9e82846711d17a315a917518a5092e27a43b3612e21c2d4508f60b51423d986d18314b10bd2ba2f69eb5237e0ed21c47b2ebe88e942d999623a1727680c525ced5d47a9426f89a85297e2845e48e8baa7a4d48730509)
(br 187
(k 9 15 0xcd05d59b2cc849bf644bc8ae8c32862ba10629a635396cd797dc77092aea0baa6a494a14247283b424d253341aaae849a4a84af223a2bace8574395252cad9af2fb834cc3182394574728ae8c12227699a2ba2b21a66655d3b51d06ccd5574728aea6a5950962cbf0cf98b1864f8cf98e0be9a6394929753d4674574b28dba4abc89a9652fac5a124b9de0c33b41ca928ed21232c619ea38c3b4bc90911b30c0e54946682eae9b3a59509644ae8334ed0728ed18266abaa4b4e3b82fd252120d32cce519aae8b2a120e5574a693530ce102855d5e4ba824d5d1752ba17ea6a4a66849a3a788ba92514a2129a9ea19a4247a85f8d614234e4e44b0a11e2d996632c2f2ae94926a5d4929860b33c41863b8a68be19a59942499da338d08a69da2baa494305d4ed0ea99a928ee849b3a84b225743848e8f526aa48668f50cd1ea728ae9654257974c19d2ea19d5e5254247a8568e1335fb1091c2574425db186d3b662ba1da8e8668f50ed474619a61da38cc102fced3347a8c324a72b164383b4f523a76c19a7681db754cd5d525644ae89a8d3182a482ba8d9653347aaf263b5e1da0cd18a4f9e213e2d47712e31a394ba99d332125674c6a722b83851b0ef304ba98e11d694ba88d8aeaea394cc8628b3345b5342cd8534ae8e130c3849312e1250ce25ca698609730c9373c1caae88e92e5359b62d7f)
(br 97
(k 9 14 0x933340ad574932fa728ae8cb3b4574728d34d45342cc5348f46c23cdf0b326a6a817c5995a1666a88f19c46c568394548cd2b45f0d1aca1caa695d2fa4d48f21d8b0bc9712d25f4d31792d25f4e517d2ea14a494be9ca24a47cd36041664386707f056afa4d48f34c4b82949a97d1793024e4b4a4a479cac59ea34604f8cb2f6bc9aaae86f8ed2ba9a8604cd27215d334528c095d2ea0ae9424faf2778bc9da6085f98b395250608e19c90b51c2c59aaae8c58698b519a5d4df0d33d42fc5a8bf98b2cce5495690634bab46bc85f84799a24ad9bce49466b02e797b34c6f86292539417c77982c586384f9e20cd284df0c712e768e51cf3866dd755fd4d5645d460862ca10a51aa2d4f115d3b42ca5c5af1e20d51c237d8b5a5990479c2564bd971302d78c0b2e7697d18115a769612cad794d62cd30ed2c2babaa1e2688574ba8cb1aa304ed1ea8fa3a2e215a16a7a9255e427a5942d5793941792855d3c4931652942f2ae860a7a7689e8c097179c5c4b29ea14225cdf19121d3501beac9756745fcc5afa9285086b16f2fa4398b4d41ca4957d1af1bebaa7a2f662411e6fb162fa3c449470942bcabad08d797f3425f41894f5c52ba5f59f037dbf342bfab235e5e45d5a3191065aba5d4b297d5e5976cc1be9285f8b55941be3d45a91e38a568c14f4394568d51e23846faba24a394b28f51972d57d0710df1ea2d48f25d8b5a509)
(br 197
(k 9 15 0x23a1da09a942849e21c24592609291d29a1724789922d9b1660ef22db315c3b42fa595250830d62c4c5494df057492ad25885faca7289a97d3b5090f924a1a60b52fa294c50f92b48337d1d0568b91ac0be9726f9a60f9494589ca2d2849067a86f82d4e523c1ca418d315d27a3b41a658a9a459c21b14950902f5091ca928629255741a63346f8e56054d0831661ea42822dd323c23ccb9be072b863626d5d54943955d79d6966c1a310a728b4a124186f9a60474a12145c91e1252ba7290a212394df5a437c769253e59716512529a589de45b662b81da848f523a4b89f09a85f9ca3b50923a0a123ce122c23a3d46f2cc1c2474929423c423a788e123c4744248e9e2358b324c6712c0d5574be93534c0b497b6855d29a6a8b48395695741663ca9acd99a0be96a2b4e505f49e8ed48415a2e5394949734c5a4b33d422c17ea68bdb5e15a1666f878a4a1be3c55d1a43b51f34c494768f946d1d15d27a594be85f5e315d66c5f4b2b666987185a9ca4582fc5a9ca3c493169023c49b026648e92eb286982b4d31c64b8728e31e232493575af02f52526ace8d986f8d513e2b449472b02cd8788e524d5d2fad0a121b85f52526a182768cb86a8684d55a55d2fa24a3b46a8df534cd1651aa15d3345a8ed46c1aaae856a6acc85a4b50b51265685a4beaba5e4b3394e10cd16a2cc4f4be8d999b1692f2595af32e929a60b32b42b431a5a8ad23c66cb32fa9285aa3e729ea0609be4185f88334c19774cd33321af11e69bc6318635af0574b28df34daf0df24aa6b0231237cae820cd34956966c49416692ad25f468c35456aba708569253b49347487)
(k 9 14 0xbc8ed0734b5594a68ed0d32ea929ea1da494a685a5252ba5359b56417d494ae9e235e76a3a2fa336684bea121691a124d973461a129abab36ac81cab0b5e0c12843d48e90932c37c8311d1ca5949365c59435e23cdf1da8e831ad7b1e7052529a5759b6042f27291b1975741ca56815a92b5ec7872892b5e5a4bab2e7a85759b15d32265cbc9aa5a41755e5a3336a6ab218166c5e4d506a99957432ce527a3b45092e1aa5683c450b2eaeaea2ca575816bc27a5959133613d6bc394bf63c5f4cd83947aaf223d6515a0ad2babc9aacbad284b66438d999b05c9163d89295d08b16a668499793128491d1ea3b8768cdab23d434c3da3a6383954d0df2ba9a83b4be95d4949a94d12529acd80e518abc9253354d2c5591692fa4d417d3424fa4a39470aba029591714c48b55a465d7d4f50901dc3325a8a520cad0a6b0263ccb97d314df1433c427c4597106949317ed7b025f4ed4744b0475a333a5e56929a0708f55e54d069a7a069b667aaf2b491e15d5e43948dba6312474931810f51994f44247aa4a355691f2d9b2e1823b44947699a3948e8494e31793945749ab428497e2ba534768729ea3023121d574d8134cb88c09712bacca3a1895a44d4499791716cd9d0729255e55d425af21d9f)))))
(br 158
(br 120
(k 9 16 0x1c58d1255d45a86454d2d25f4910728a116abe85e82f49a9aa395a15d5a909f0c116658cbd09f0c127cbd98e244a116618b57459a1e6a8599ca2d55902a5a5494ba89a97a24a12558c60a0e5a8c58bf8ae963494a10284552d4b33556d0c30d516676864458ad25d5250c12d630c3326a9daac8b50618b55d45744996b1da6a823440b822d613ed0aba92ada668334589024d432d7d16d2b206691e1a6b4975684a116a838cb30da31752da5f41762cd630439422ccd316a83ad62c668834cb597f2c6c68688b116abe8728d30b30b11867286a9a6c58be98f58d690b51662c418f2845898d705631a6b682c45a9a1394be8d15d5253d410ec58a1196758335d11ea0972a4588588bd16a4f8fa2fa58cb6863d6d2fa087186ba861afad796a31a5f46355d09a9823229297d5b45ec9c8eb6741632fa67c9c896718b182a4b53ac154871ec5f46092530daf2c4334bf85a8f53ac2f4334f516a0a9634c79c65f4ccb3e4f91e12627c2a40b130cf541c8f0c124a4bb160428ed0c32d5071d118660aea0cc9a130cc10c109f06590e61b425e8be8644d4b5eba96d2d53508d13e186d099117d2d5250685590488f630d072f417a4f97d1865a81ecbaa0e589ea50a1206bd2519ad8830c68b624249292624a334485a91af664ed5d412524c76b52b685d4d106c4d11425a98215265868a4abe86582fc5096a60868d8d355590a11aa31e658baa122fa18f2fab69522c667cce8b331618f674932fa4aa4a13e2d4ac8cb1255f4c35a51d)
(br 135
(k 7 10 0x366191332439da37c3666f8f915d32227ccc9dac597d3322958b1963165982f8cc96615d6846650762ced30c10aae8df1aa768b51be598c58c116a7185758b1be3b4b906b284599aa2d42cce50e516618241d993b4c356462c21a608b537c76862cc116a2cc5d45a9da394c3059a4a38c16e1dcb30b330cdf17516662ced335630d297528437c37d6316e868ae8cd0c337c7284f82f90e608b762ceb)
(br 105
(br 177
(k 9 16 0xf50d98f565c425a35a5c116943474c3347a8e118617e71ce7830c8717ee994250da30d98c323a366444d0ba6508d0a86cf8718df1ea0e172c5a8ed21237c8f74ccb9422cc494d090750d8f5b46cc619090e11cac6ae61ea2c437c76a3a4246bc5986392a664890d7b661c630c728f51994758d0cd2123d412ad89994758f2d43626658f59465c37c7a8d19aa3e4a10b51be3b46191e668b9063bc67a9096bca1b222ca0e32c50923a2e50d5d4023daf162f18f96444d45a892a86b6b3e0b11f2c886f9095b58f1b3186b9afa0d78a121a4258d06d51d186c6b4ad186cd09186186ccae60f55348487cafa35e435756457b11d0c30b131a5f45b8c378cdf0e396972c5ecb698618d5b5cf68c5942fad79a14e5091911a50e36e5690e35b42722b44abc6be9654942f6a6837c78c7a9e74958f21230c425a15a4272254c30951ea4d42e5253e43d51d5f5b10729aa272618c68c6b6a1ca3847ab62f387a8e51c230c588f92542d2684d51f26bce35ad8b)
(br 97
(k 7 11 0x17cb904f9da5f85e8ed1aa2b46f8f50ed0953d58b1ac5644747aaea23a0f52d5095ec6ccc5afa336908cd0bea42c59ea26a1727a8e542462cbdab2d08ac85ecf51c22b484b169c81aaccb3e15ad9817a7a93e2d456b16b691e1aa2d42d2664cd24226a205090b50f2425393d42ea8e9591752fa8496d3427682b4a68b15a40e221d8b5749c909384a1)
(k 9 14 0xd51f259416a509ea384384494f509cae65ec5a9aaac863ced32e8e817d3d4951c6a18634b997d5643b46fa3a8683b45eaea5f41823559b1991c22123b4e368ccbada2e63465ad8d2faac85d4ed474a106aa1a332b98cbafa0ed1be668f51c206f99a384a17043d49286a8b53b4b35b41eab99690e1574cd85a8e521a588575752fab2a12d990e0b524a6682842d4833345c9620e33345c81c64f99a384a15b40e11be508ad1c64f8175334df1c6508e50be95a8696284827cdf16a2fa5d4ed1c28e85a83b4a10ed50ccd05a9421da24a4f8b53345cab21da2e45a8e147413e2e5251690a141cb53d40f51c250b365ad0917c336c68e52ba18d332cd9095cc3b42c50905ab328eaea19d32e6bdb32e6be8728e10cd96a1752d4728ba97d4856b3d437d1d04f91e0df6bc3d492ad250a1241866cb58a13d466cb58928f52850968414d78ccd9da37c65c5f88f6cc7185485a8df24a5ac3545a9251ead9942e083b46f8b51c2508b91c6a1ada43b3e12e24c5b83b48e9660e52ca84837cb93d49716ed7823a4c8b722c1be5989733e41b2e1653942dccd1725f816a459c20be9325a9ea24d070df0ed0bf15a72a1221216e6f8f92e4424b997d0b2a125b9a10e31f25946fada66827c5b8c616625c47b360d2bae1422d59f0b51ac8f0909092f45d8b527d6b3d43705a8928cc921354ed2ca3e47299a13e3b50923a06f16a12a83aba26a2d4b2a1212a41c5a8b75ace117c49437cb52ca1be2d43b4728b596938c8b1da2d423c418a10d66f9aa66ab22d62d2394214b698d2ca9ca4a16b68d213d43b46f8c4965444334548b68aea725aa0e7087a8594b937c3d5251213b51d21d8b)))
(br 90
(br 117
(k 8 11 0x50c08f5d56558c2ca9c85899b63416e6093f5758b17d2e631c5b863b4a60b1a3125f4305af0df62d691a308f17e2f4b70d137c17d66425dcb6c4294d98b768d435d51d0c497b2fa4787a965189142116624bf2dc60b162ca312be88111e24cc49c608b23cbf17d07b5d4a12dc5945b8be9654d4c16bd090bdb32272c681f466b4ab08625b518b0c13128eb4ab483945ccbfac6df8c4a12be8768c491a5655d016e5eba258d0905ba120a112621ced68d1d5d50d)
(k 9 16 0x5957d0d4acaba9be2ea718928ad17d08d20c5b9be3b4cd0baa6a3b4be9862ca70ac61320c3106ba98b37c5b8352645652fab18588c3395253d4163664332be98d16e60821cd116e0d1b32b18e18c78b768c8720c598c35d4df199063db1254ccaea05523c508932dced1c28e823c0cd8b2c66cc831631ec4996e2c6718624b7385650d89a22b462ccf96338c618ed05bc3d58923cb10c498b23c72cc498b2dd6515a30ce55f423c5b98915a30c1917459f16558ce31a9199366568b731276aea8482dcc4ad61ea0bf27cc49c6b68b690923a3942b4e10e115d3121625bad61252c43051d312b6b16258c69892122123d5732ca0df0b73b51d5d43166ccb59be38476ada43821ac69a5564b288e876a12b68cb8d8ba62ca1be3b51d50c3345ca1abaac69f83d462d6d16d1991528eaea0ad1968e9820c31425f41fc4699acc949152b19be0ad6348495d38423a336644d49ea23a355630c31991528eb66ba95d0b19095f53917519758c574ccb1650d6d3b50706a8c4a7e18f68cbe96b41c849c216d3d417d3d5b1059ab26a8b68b75d479062d1d21d3f02356d30c2fa868b7474c118f14a0cd474dfb322dc3845b95212e2c4564529726882944ba3a86ac66f862c6aac61b558c234831635b4cd0c696558cf51c233e2ca6247ab161a3634bf8665af59563424e3062ccf8ba1865e9ea3841b16245d47d2dc658ad052b12868589650973122b48316515a624b723d0939569))
(k 8 13 0x304428d5054ac65b5253340a911a47a4a21a494468c5aca1a112e468b14d4c14242ea2c65d424ab695a6181e450aea8e822cb18c35d5092a45642fa285754744d50930423c4285285b5992ba6a92523423c609252a422cae96e669da0a9474849de1594945a45fc8f08f564c30c4969332b282a4b495a18f62c5945890e5ba1a10e0e22a462d891a462c4e4c594a294cc9692c624d8b2dd6505b05b89758c4390605d12c8b2c40ad1fd630272be92e528e26191e849ca0d2b1676813e32d753b51d18608f3041425b97a2ea768312548bd96231218cb723ce54242dc68827c5298239458c8e9527681e4b70cb182b184785f5353045ccb721d09434eb)))))
(br 144
(k 9 15 0x2d25a8bc9a67a834667cbb99b34cb51a25e8ed3d5750c90b5060b4a5d4d11753b5770d31da1da1af3b4c90871da5aaeab0a3a05f47c96a324df1e28e8cd0da9a52eabb811b2ccb55846099a76863c336625692eeba85f5891da2dc56ac65a8664c595a67cc49a31da37cd33d56d0c506ab22314ed0d50c51aa304ed1be3c5590f117e1be6dcba9a33156d06988b1e21aa769651bec580911426a9da699631bec88628699863c434cdf0c532276ada668186c59a60c50b362cd337c5b4f14754d0b50f11be3554d05e4d51825b55d3b435434c304ed5dc3056d0c30d53c414a608d53b45f4c09bea699a0792d416e569a605696a334d35f4f518b192664618618bc8c3354d300c323d7d3163145b9825a8629a66f8528d297d34cf50c097b34c16a699995f41a6ae9992fabb9da8ea9203bda13555d015d1f2c59a662a9a0be8f17558b18a5742fc5dcc50cc8c1694bb96ab69da61816abc9a62f25ac58cbb96a18f16ebc833256aee7696b34d6d3d539)
(br 172
(br 156
(k 9 14 0x1352ba5f4529da1da12514a234ed304b91861660a5674bea12728c5837ed3ae61ca4d4629091dac5b9621234aae8528e518a76b3626a3b472986758ae8494bd38c234ae8ae9aa434df0ed3844945e9ea0f52846282f52518acd8d518b27c588b698d18a21a62c628a14d4674629ca16d2f4f55dd090a68d51ea39418a6f8951ea39525234314ed02549129a778ed1ea5e986698698df15d1352fa609da0b33b4c30719a53b49a9d617229a0df2855d354e143c14a314ed02ccbd14a7684898a1666a8e530c5b4619ea0bbb16142b9b3a18b2e69a8e5574be8285351aa1427aada849e20ed31a9a8b99975f423e314c11caae8868434c5b32634e098f1ea84ada0d31c63d472a4a1d63550d5a4604b58b4aba1976ccb598f0d562d6d4fc11f31676a6a109394186729a54957d1356647a98b33667d0934a49432266db734a34a2ccdfb3276ada1bf664cf83b5990ed62cb69bf6955d07355d21a6a8608ed1b331684a6a3d58d5dcb5)
(br 154
(k 9 14 0x3946082c5091820b3684e56748d062a123045aada16aae8788dc93e2125d4304675096cc2126284387d305a128432c6096a17eb59da1e2304314e55341262f6619824243463522cd5d09f166b6986424f10424e162c62d630f12c64247b058cc12e4849260df304634ae8bf3945ecbf9e2424c30ae9c21913165fa123b46f94224a728634b1b46789091730c12549f0e6922508b362d5d30df5684384634728d19913c431a508b36cc39468cc59e2316aeb4261a9a6a837cc10c517a6845aa122127a8eb063437d5d3045a97217e17e3c5a116a849aa0874240c172d5d0b52ba6f85ba127594d2c414a314df1ea6745991a31413e284d55745e865ada7882345e99637ceb0bd89f3145c8c1084b1a5b45ec3c472b16ae9aa109634b694a0f15748497ad082fe62cef1be608e50d094243cf1534c37440c33b4c10b99910a51a63056d30cf1028452986c0b3ab997b19d20cb6a121ca3c460818131a509da608675732fe5b4c89e219d322598c5394c3534394789091a531a4382e4ed212b181da609720bf29421cb19423150923467c9f0d305fca11967697b30416f1e4488bf2cc529ca0c89812f6509a684858cd51822c6598635916742844f98a78986d08196c09911915ec9910929431aec96a18d2d4ae847a125889f065a3e2fc65cd191e16a6297b30ceb6fc0ce9752da50986788e5032c6a9722da61aea05b4a13165f97229a6198217e17a3041dc87284658c517e6a986788e53b4076b3ac09820b31622d4c33952505a9c63b42d42d4e53846647298b11f304eb021c5f9aa494608ccb46b683c45ab32182664c71cab997b0d30e116634cd51ca4941c4c162cc3574664bf8648c88f1295b32e60b738c2dcbf62c3b4708cf8c71b33164b9c68684f8664b517e5b925314316c68314d318e0bd1ea6996e32d9d24a5d4324314f1093186768e3304a142577)
(br 164
(k 8 12 0xc5b6a2d4cd08d1e22d41a63c45a99a6ab1a1e22d4be9ea39462c7283346fb4a3b47a8698ed395810699aa3d4119354c330417d6d4a51a32f23b4d50d33d4cd18b19d5e4d19cac6a9a1be1cb3667a89fb8a4c9610d10b530c6f98102fcb51aac69da608cc8c0b6a06a96adab1a0b51926f8ef694cd4743ac62c5b8c934a1c4c10d2b165e53f3ac33423c304713ac708c33b4b50ed0df1da0bf304eb47446cc319d0be981464304f16d42faa68e16945a99a628768df0df2c45f97b2841996d53f2d42d4f10ef0fa5ec2ccdf18b2f25ab4a6682f29f96a70812a4f8488c1284d30a113e788b530cd508f18a2f61b51aac69772cc5899a2ee2cc5885896a7085346a9662d4c33955d)
(br 161
(k 8 11 0x2ea43418214232d753acb897531a5084399678a3a1bf3ad0d1ea474b505f51d6fcf13441751a6668b53d413e324cd06a99a3acb54342943246997533413e25d992ea3025b42dd754fcb5474df0cd3022ea7886f9751811be2ea7596a1965d4634c09752d4689e28e8e55e411b1746f8c127d753340f56345c45eaea668e534ce48d52dab898243472b1a23ac08d98d508766ccb8e59d62da336e69a35dd752d43545e9751d60b52846582ea5a966354951a28e9e276813eba99a0c916abaaee1bf5f45e85f4b537c58c698df0b13947799a2ea2da34cb519d394f55a525)
(br 166
(k 9 16 0x3558b4fc062942769861aa709a616b061ac66f9250699793147a869a4ac085fcc5ac634c8170419b5d4ed24a1da08f30d7b62c1864f861af6bc86186197e17e8d876979091494d37a4950ef03557938c8b0eb30c34cb4a4a1222ee12a63b025d4ed2f43245f8be850895694b49aa4945f45898ac5864af26983146ab169f8c097f2f2baaba6686885e4bd2ba0950a113e2c55d22c929de18a574df09f0bf192ae9da668c686aaea2f6698df0509a6344ed30c2d23165cda5294ae83345fb463b4bc97b5d41a22ea2c45baba8c98a759820489772cc5899a0b12cce11860d52cc768234b34940528fe2348f2ccc31620589163b4b71867597e0ce89557461966879ca0bb0d52ea6685ecf523a5ac990ba8c15e43143045f9632ea5086097517f23c5f99ad1986166294629da5e82cc478c5196619ca1ea5f4728488e52cc64431a695bf5f47194a68819ac58c597f67433a684df986bc9aa1621a625c588cb13e618eb31430ce5574f1)
(k 9 14 0x2e59b1922d4bc9da16a16e2d46aa1219d6342e262c6890e6a8848c133268c2fd8b5dced5b41d6bc85d5b30bf16a33a62b16bb83159d66c33a0b3334d4b3619d3522fd8d0e16957762ce51a50b30bf24ccd05f93e8482fdb30b705fb4a5c8b319a3858b2f2bb874cd1b1a65c418b311624c6f99a65c70b165e4873555d01666a9c23ac294df3342cc698c68eb19a5f9ca0eb5e438c7682dd9737c3ad61634334528ed1d63160cd3559737d6d06a9da1be66866d973ad5d2d50d06a9a76345d5970aeb2e67458c2d4508bf3ad8d68c1aa212ceb321da3bc7ab1a1be18aae884b3ac086f83159d424694e28e09aaaead21a5574c6837d5d19a424c68f1714634789a53557962c16a304cf8961822d45b9d616a0b72d48f13e1e232e759423d83b4628479d6608439aa4982dceb0c11aa2cc5b8848c1635776cc16a6082d4bf1666a8eb1de0c53043b410ed2aba6a94237c0d39a5574ce9da5f8674ed1ea478ef2dd8b5b51d))))))
(br 186
(br 154
(k 8 11 0x1da37c1772fced2d637cc10355a93b46f85f5a93e4b696a0d53b4494c70b51e22fd7f0609be29a788608b513e32cc116a7681dccb9422ccf121c2c6768528bd18a2d4f12fd6d30c23e434bd645770b10bf5dd6d017e5e94d68ccb30c18a589be10f0c12fcf905a9962542dcb68c32fc64aee7683045aadaae9d61863a237c38c78ac61be61b5e16e0ad21a648c3644644d4adabb82e66450d2d4314c93ac6345b8619d16840f10b73acb174430cb19aab98759a12ee30d6d17b1a11aad987599210767c2dceb63c61b225f8fa9770ad33e177354b292633a618ce8cba1a838df0d33559f072aee354ad05a91e284c36cc33e30daf5ad9105e8eb15a395d10f13557321d09)
(k 9 17 0x629f2b696517a4346a8548bf3b421a3e4b1058aba2ba2b4df1993b47c90e1613b43bc7683c4872fdd33eed98434c968d250ed1aa6855d5dc5942ca5a9be5dc788e51da0d515a718df435633343b432e1da66c8f2d410e548d19732dcbf434eb0644b55947885a8f15b43323e56d464f51970e5b3265c499d62bacf8625a332e69d630cdb3e6cc75ae615d3c46f8788df2f2b182dcb1af2758788c49993b4bc8cc8c915a0b50eb65d8f0a115a648f61e216a76926d1832eaeb8a3b57321c17921c529da1251de16a7694a3adb30f11d66497eb6a3a16538c232b290d3ac344352c697d2d4197336624bd15a634b55a4f508c9522d41a32dceb3d41d6649de1d6b08f147437c2f4f10c916a3c4a5038d630b72ee41c4b2d45f46656d3c4f517205a9a20c72d45b8df68c31e5a8f15e51d1ca434eb2c437c868ed0b505b4bd68c76a1a758698ed0648d337c769820658b71eda32e61a32b432e418c632c63d9b37c5b4b89da5a8d19c72ee78a3a1762f4588cb0715af604bb96d05eb3e5b4bead25a9ea4388e87c96523a1ea3ada32d41625a8a1232394594b68eb43416120cad1668e9be0b72d45dc8e99205aa0e5dcbd1f2b69da07898e38d77038d9131abbac61c62dc3bc6f99234d650635776ccc79a15b525335431861e211f395910bf5fc0bf314a91d52f278ada2fe5b4604b997b5e40a92fce50bf96d3140d994266da713e5f9da60a3e0b13045b85746cd796042a4628d12f2b697e869d60d13c48c9ea1792946185ed791a2758df11919237cc10ae94278a3a1a9342d1866da957423e6985f9af5ec23ed99a168c2cc509be0951923d5b111f68ced0bf35e3e47a91f5ad910811b3342d186051d5746456b06a8f958cc09dab9823ec88c50c8a3e314ed1bed18645e51c947d6b5b419213e46464b3e7a8c697b19263c788eb06195a6fa3a19163c644eab660f96441b5372c7b3e1f2758c327da35b5793354d))
(br 200
(br 102
(k 9 16 0x6a8b74256d1ca0d50e534acf8ceb6ab4824cd30e15cc6fada1be425654345dc3ba62d771632eec6820d9f18b2ee77b3ab487a9770df36ab1aca18b0b19b31dd9f15a71829440b8234ab89e2316126bb9de37d6d49467c5958d1656043162b45bb626045ad0762c28456b3e6a45bb1a47cf507052518647d810d198b18692ad2b685091f2fa1aa76aee3162d27a98134a316604b59161a631617e2ee3bb3e2b4e305fb3e62cc09e22ee62cef49462cc09be9f85dda50d30ed24abbb1a2ca1c134c5fa4ac0a3623e24cbe84791f3422fda30d32d20569662a4588b734c64b626f87c8d28bd12a0ad634f935430c8f8b73d56b0f50bd9a36947aaee3e46a9da18138cd28ed0a92ee30c768df1e2f482a4d319219234ce31ea1422c4408a53c5c14956302dd79186458ed15a2ee92816ed8969302568b19520ad58cb32ee0b716676a3e6988fa1e0929664889314a789caa68c58df0b0858cd52d458cb69a66fa1a1612d41e2b89aa768bb838ec58e34fc2d4728f158c69ad20d367c34c649c63b4236e085091b5c4f10d331e3243253f3bd6d49543)
(k 9 13 0x34c75aca7292507a8d53c42cc478699c23d4759caa690905aada2127282d2b183eb1a5a85c56d3c46346485a8df0a93c56d4252505aa12868728494f53c54d4fc0e54241095f4b696a75a1a0f158c28438cb51e284a4a9c807d5f48696d3ac7096a18678815a61ada6987a9ca0ad0cf8c33167891e285070c7bc63aa366c6ae231631ad990d595af0c915a6742d4b699d04f9c632cf11f40c93bc2d4775b4a10e1435774253510d0bbafa0d53c45f4b58a90d191e9291f3954d0f11660d29aa2949a9e2a682d4569353b46a8cd9792c692a72b698621a0b19da11e2145b8e55e50d4e42d2868294489a21812a4ed18672a9a01e4b510ab69da1863b4e54d4eb05bb3a17a2b45b47891e28525058cc4aca7296d1d686838cb68719aa0b715abb9ca868434e31a22da78863d7d395254e41cab998f3161d1634ea868475b3e478cf8c6aee86ae22ee1d6d9877b16b282b4c31d66859d5dced1773c475b6618d684bbb465acc78c95b535424bf))
(br 88
(k 9 15 0x11d1ca0d166405aafab19ea92ad206cd992d2d196a0c1474df1a206499a3d5694956d19d0d55e462c70472cc5b72bc86688310ecea4a58416a3146ab1e0b5714c90d99d616b354e34341aa849ea23ccd0bf58c58c648ee25c778648872c6788d498d3027aa4ab684256b0eb5e40cd3c5251d6314c95753f0f51ca384ae8b5b1a2ba1a692b021b15f457470ad2302574ea827c69b026259b186e985a5a317d5745ac5ac8712e71b1ac58528df24a3441e21a6668c34947ab02b688e9d51c2394334728e10e125464b460d33843c46995d4747a8434c13adb30d1ad25743d4c91ca2fa196395b33c47b0729c23d56b0d31ca38434c34ce15f41ca708cb5acc35e54d0e516d1ca7a83058d3022f23d57d0659d63322d4629be3d4c94741cac087897d0f11eabcb1a1ca3848e8d55754d524056afa2faae9ca8485e4a69ca1ca2ba62a1a75838c31e5e56d1091b518abcafa574eb4340df5f56317d1ca84a4a5a8728366bcaba2f258cc3494a69e29c87a95d0beae262d090e52ba1ca384c5a1241818638563212be85ccbea12ae9614e41ea32507060b321e27aaee5356d05aa224345cc23c609775b5093ad35)
(k 9 16 0x2727693512516a6991b1250bb9354e4ed065a9a2ee5353926a61ac6052a723045a8e526a888438be98b2e62c2cd84789731446a721ca1ca5e4a918aa685dc4f88b3b535434eb025c8b35418a3556d434354568e5574584ae83c4d51deb6a4a33a5f42b4b58c30c093e3258b5741aa30c4fb4241c3246aaeeb6a6a0f1142b986196331ebe863525584186b98cd9d363c6fc61ac6b687685dc348c35f4e50e3186928d55e539424324316cdae61da3ad790eb0788c9284758f962d690664b50c94944b0c59da3c4930c698174db35b41827585e4a51262145e8494a5324f15342f2768768d518a6087785a9daaea928e822c2fc9f0f615d19b5a58b2da2d2b191e9285a9250f617e5dd5d44416d58c830f66a83e56d0b696124ad2b020ed0f14949f1a34757919b2e668d7705ab1a10d0f54958d5b5631dc1ea9287591d0f549579125584384e990d33a2fc2d25ac8f0d52fd8b08f03db7ecb8bf5e55d07a9774945681dc8b07724c4187b3556d21c574704619250c324abb8c76042fc70431c70b3a6a4a16345ac362705a51636d43ca74d9b685691d3604be8548ad23c509a62fa705190a53c42bacd8ad119354e306bca120e699192558d62c12563dc11251865f56903c51b165812eeb68304ef0d31422948f0314a114abb8628a54745d18f18612a38c6489362cb987a98d5ac9f0a5050ad2698e519270af2a68314c6a3a0df4341ca4fd772c692ad216a1be8683c58d1a11f2c09da069ad26858d0d0b1ac083c58d30236666d690f1336bb90e31d255b54302ee69a222d413e6a9eab685b5a50c72eec08bc8df1dac6a9a2f21be6d5810a51791da6a8df63431a295b31925f46fb4a8e84445696a1be2ee6098a11a2845a8f1111022cd3444a116ad29aa3955d524cd))))))))
(br 131
(br 120
(br 122
(k 8 12 0x2c40b117ac6ab25b4ba9994f42ce5d56d0cd17a16d2f42ccd15d54d0bb85e99967d751a6a18618c33546a986508bd1666985a8b117a8482ec558c31622d59f5d53d5a416a0b696a5eaeaa185d4c316a9ea420a11621ad4942ea4098666a9a0d5312b58be9a22ea1212eac4ada5aa865041752c45a8ba264174494ba8b5b42508b68c32c45a91e142142254b697a2d4930504618b513cb791a0d5494a09a659a7ab18b694d00ba40a42b682da84b1e9e96a0872b2b694d34417b2daac8b6a7a848bc8439792845989534c284528870a118621d7912a505752f539)
(k 9 16 0x5f8ae8ba8a5495410614908b131434224ca13547692217531476b022d63145884897e52a9a1aa2d40932ba2ea7696b18e508993545ab521aa2d4914f433a5e8244c514a768488608fa2349aa9216334a1a35a49085e47b67c8b1a66289a84898a768634bbaba67cbd8245853222cc2858b18ab18614bc9160a114abc98eba824ca117e314d33554d15d02cd8d58c1f459ad2332122438b32c6ae9aa9eab2062cc5575350295a516621d5917e768ba85f8b12ea295250ba90e2fced5045645a8ed26aa482c59f24218a35417e6a8bc98a8d8d35a41ab22c6998a4d5391210b598a58ac60c73b4294d512121e62aeaa68588b50b50ab32d670b5272c5816a2c52517a355630a95d4b34f56d05fc8b17b1f44aab20b3354ed052852afa619250598fe2aced15d2f62d2574c518d0b35ec5285dd5d3151b0ae98a1a318eaeaf2baab20b591a598d19865acae9aa31a18163dad2ba929752845f4c081ed8f5fc23d8b31428452b42b1831452b3e48431467cd35a42cc314a558c2f2d685acb32f25eaeab6a9a16318a5d56b17517758ced50c3b418b27cbd86348d2cd5d3541755ac769421252ea509862c45aac60b12ba5d48f17e2ac5a85acb19aa2d458d252cd6d4f4cd16d05d4c52fced26a17517e32d9d14233a63cc505fa6a186244c514a76ab217e02a4b796ab68ce9675d4bf3b54104fa6a2de54824cbf1962ce11e504855d42842f65d5a127cb7a6a5e85089f09f21455811a4f8a1574142ae9752052533416f2d259cc5ada5f8a10408a108d6957d0cdb322f5754e4b54f509))
(br 112
(k 8 13 0xae8b3a7215a84835476aba4249c94212a04a9650c592aaea360598fa4a8a558d4d33484992076ace9c8cd0a0aba4e466b32030ca118a66a9ab1a1e27204a8c795aa6aca668594ad054a824aa3a14d5a4a0824c9a9865081225aca15742ad692ba2555916ea68598ab116a1861848aba186b4a7a669093542b46193d2b27a9a62ce0b6af29c96905e4795b45b4ed0699895b56959c634595632d266a8657418958c1a6c48c485b9aa8daba8982b51d2ca1aa2b55d335491770878a131a59d6b16e8980a162d9957416d2e68d963575133b458c1ab59cb18b15a56d3d40a116e899675a466416d62cc4b8a89aba8ea8216e16ec596d059db12c2d98d88b72c2c58b598935e50cb3b3e366b6ad20b2abac5a721aa2b469cc297f3521af16ec69856c55d16b16b28263cbf95a12631c5b8c598f1bc58b62b48dc8c70beb16618c598f59458a72b1867d850a94e42de58d852b5094f4b5)
(br 118
(br 156
(k 8 14 0x4aaea1721a95dcc48f973543186504f503f9773d4848c305c8f55e417624cf550d9f21c1756655b18109366435abb8bb92a6cd9f18637c875d4c69ea2ea33630cd9b3eba90e634bea12b38172be97519918b58c2c65998b694baada6184798b42423c23c62d9f42430cc5ac6312ba9ea9e96a56418a21d671754f4033956469a216626a60972aca1e0528da6088f97758c2ea568314528da608332cf8bb9632957518a4d4a90ba9a526a3159f067cc596779d6d50462cba9634f4b542421236824c4589e2ea2ea9e8bc8870e2b696367cb530cbf)
(k 9 14 0x5b45298256466a921429e82842ccb696a172a094d44cac85b850a7a314cd5d419aba8b68b08116cd9775b575334b503aa4f99abaa9a33e0508c975468b3e31d1d2da36a2dcb685c8a52e62dcb6a265aa828d85b54906e5d54751d14a30cbd94d11d17230d412fc474c90fa8d89991a35c51d4f430c24c419722f2dab322dca50c89797545b9ea1d572d6d504b55d408996a6158d1135b54911d186172474a14f4c106a8b369cd884748f1862cc50aea0a12cc6187c9771865f8c953453414d2945497e2d450b1aa48ba85258d11d1f26b4bbaea5aa8666ac631633632d9f185186bd85b4c78bab36478a12d433e428a52f630c1af5d51d1752da2b4659865aac605ab3e5082fd6d27a16a37c4f4285916bd7558c0c3285af16d30a1520c32d56d2ea4785d4bb16a5097e0b197e67c8f0c28a52fd8b0cfb325d4a14f56f5050902857505b89f1e42eebd89f0c52057d07f1752c622cc5284bf066c55aee4a9926681631fccf96a5f833e5b4712d4c30b50b196ada99a066ac65a81c45b96a60a26a493510f0cd19930a624912125086085ecac963254cd69418b2ce608bf9892ea59d9930c2fe6098916d5d5130d50c59755b4c358cb54f43549e8c286f9aa898b397517508d2e56316d16362462d9f2ce32e5b4508b75d51d05caea30a1225b8c5ada8d8b68c698b5ac5b57558d132d428455821cad192354ba97631d095055d))
(br 119
(k 9 13 0x12219a5655d2ea0c34e4575ab48407aa726191e20d7b34c13d29a9085ed4d286505690ac98617b2f462a121422b4f54e4d305a5b33564397b14d282c58524a699a21c459865f81a6335ab76c2d24848b12124d8b2f61691391269097b34cc313de70b58a12fc658669412425649ab162ba1a65b53d1092eaa09862b2484a19415dd6f10915216d27a0872951d2a4424c102ea45a36a6852a7a6697e14a1ea848534a09492d22ea4956d474a9182027d5d5d492a9a524cd324284574910a691d1ea50a4219a5bc588ad2ea9ea1229a4f47aa42c882ea5745a5253347aa9a2ba4253d1744946a9350c317aac8b58a693d30c1425754d494cd066c8f4f50909ea1219a285213d4890f505647a90261a9a2ba0cd30c4c95d23d3d5ecd367c4747a90903d5092c4a109511d13d4247ab3e23a17a7a81bc91212558935dc1426a86a92614d272508ad23cc334c5a49085751d19a23a3d54d09950ca0b3e11b2eaa6884a821214747a8cd50d77324c7)
(br 111
(br 160
(k 6 8 0x17527a5cac6928294b6aea2262e4915ad5d0ad424d504396a29421c24aba94a64a3a08f63c528474b6b1eb48509692c68486185282859f5d4874e4f5)
(k 9 17 0x1867aada0ad33e27231e5f452b32b69650c68a521d750b158cf50294ab5b42dac0b1633643963475430ae9812c6668182bea3a0c09322b57d3d466a4217d17d47466b3217b2951b2c606a4912dab59aa3355d26a89a9216944c5285a58f474669390beb622da9c9ea2d62220d55ad6d14a11a4199a16b35461aba4e56311323a5b430d670550a15f414259d895ac529ea07b166106a18a958cae99aba82940de46ada4d4c30c305293e41a260b49632b45cafa8e9829e8284618bd99aae859a3a0bea425a8b297d334f50ba85658b33eb485945999ab19ea24233433e55afa5651d50c2b25acb310e30c4881424785a45091e48a260a148454986628f51812d20618a958d8d3021024795a102598c79522ad690a9142ba8c23023225b5750c548422c55b3e62dd31251ea5d463dab6443d4d58c8aeabdad20589421b174cb3645636cc0812ba599222ac5d42058f2b5653354d02d24892116a619aa2ea2d46185756b1912ba5ed59354cd10908e9aa4783582d459d6d1bc5b53523cc304895623ccd2b40cd30cab06199a2d4a13d45ec23c8908b1062f658c8f0b4b4220ca16ccb29721692ead996b0264cb96b3d45c96a5745ac65cc797b2c4cd58c2e45a4f50b495d2ca5599ac59669e85a80ad5347916a22cc31592ea8498a31a4d41654f4b188763cb508d0ad5b4a698a7aa726983054902d4438dec586a9660a11666aac60ce8c1284d55642d42ea3049f0a50a52d4b3355130c118b166b6860ab2166574c5ac65c82cca50be88d14a62cb358c59c62c30c46ac6598ad5b42c659858cc8a4a1912f6699aa50ab266a7a0d32cc2ea58cb33145b4ac9752c61812d25d56d2c6629860b318a2ad7505d5b32ccd30d3966b199aa6a1e15d15a334b1a3a0c595620c43963475430c50ba9528e9631252c613e2da20cab2b4cd534c9))
(k 8 14 0x5b45b91e2b2624ba85ab3230ca14f436a36630c6c4cca3a9e9b55ccc893d2da5e5415d410247812cb5a8630ca496a31a605253345b423c5acba9429ea12b1867d752ce2ca19f6b4b68cf8a144cb396aa08624ba8b70ba5e86c57d36658db53120ba5097d24d9f20c332c4975366b68b72d419d644bdab20ab67c61ad62dccd4f43222f44aa4aa6ad21322fa1a35f57b2d40c59632ee67d7d5a45a4ba8498915e4b5ada5aa8616a11e2842fac48265712f6d886254306cc5547461942ba96ad185f49905e986ba85085b8a12d58942416d30de718e0669562d450b3659d9f5ad3d48463459cac9215b44253d0a08c35d492864456ace0ba90ada634332634b491a2c65ed651869e96a186484ac98a2f210e035af6624a14f50905b53d4948494124412ab296d16d4842557518f36630d3d2d4bd4e4d3))))))
(br 99
(br 119
(br 187
(k 7 10 0x1755355d14d484bc8c52f6698f14e45042eaaea9a09296278a723d812a3d8bdaeaa68425755049c96e272524575ab03c8c13563347b52d7f0f519a0ab3d48e9a60f519a52cb7a4a32223ae996f48575182a18475752ca5a41aa708494c914266a964e42ea928669da2ba19b35664aea8ea821aa2a4528c504994207b2ea4383d92612a24cb7324cd05ecbaa826687d8d14851d5351b)
(k 9 17 0x3349094b0cd5b43d46687a8cd66c528908e119a6aab20cd46c19abda9a50d1d066d3d282ae94d2961213b47d94124a1f65e51d50c0953247b0504a6a3a4a92514a47876890a3a55a36242424708cd0f57acad89c9755cc2125588371c242664f51c2425d707a909505975ac2969291129a0e119a418930c127214d5749ca4a3d8a093929a1094e55b23da70cd1c212514a9e9414256b1970d311d24a2eaa09924985251d2ad1b12d9f1a71a70b909517225a3650d9b1091eab5815d27229b4e50d9b1411a6b59061815a4282b599b4e4504a1b5614d19a6dd9b14165d1b24c1093ec16ea094d68c564bab562dea18f61692bad19260f66ac1ec2da76892ad2d5a8615d3549288ead26141923d8a11263ed4d46d9b07da7a29ac08ae870c90b02a6870d1f1f6c2ada36e1a66a8675b72de58ab2b5b8e788831a666ca09492962ea1c29e99b296c28d1a9a0fb66c24a4e4a6b36478a6aba4e4adb3a5d45349caf23ec7b69c0ed2f28e9691824959b50c19276866a4a0cdaeaa09492868ea3623614a355591c22d2484f503d8d34f4a0a12b5b3e14d33429a66ada1352e4534768b4a4a66ab213966450ca58f12424e5751a67a9096cc8716d2c229692890a9a0ac982a686a8baa9aae8354f14e42ba346a6860a4a2ad5952d7f02b25b575535210d50acaea14260a9aae8ac8ac9aa14d284f524a9cb4e09a9125ecc10a6a426a89a8d504a9562da534a13d5390ae86459f5a53d169534704bca7292ad661850d1d26a11d27a909690c54e4669116642425b87a8b717a9c9115d42f411e7aa72848788c914216e284c5304eb))
(br 135
(k 8 13 0xbd30459c69cbf9354f4d501ad6727a6a9be17529ab38a6a4218215a2cd752fe37d3d3b426a6f8ed0b14f4a081522d57f1ad5d2ea2ac5d4909aa49421cb5982055afe359be7682d525027a2996d2845fcb31c4d53c4c358c16eba85b9754f4295491690b718abaa9a1253c45b8444c51412dced5dc4945acad0528772cc439be3b427a5242154d2cc10e599da5b829ab29be24a5d4ed3156333415ebf814d2c4af4944e460a6ab58cd135043aea2dccd0439aa334121264d52cc5c9866f82f4b5a6a26a6089c829a38986d386885799d17b15e38ababf859ccea9ab59aa7885b8688951821666f986334ed5641352d5810b18af163534a09aa1aa2dc8896aae85b56b0285115754b29215e0a13143551f58d4d3341795dd351da26a0619426aa9a57829ab39aa3b4d34e4e1)
(br 187
(k 0 0 0x0)
(br 111
(br 117
(k 8 18 0x18a3d850cb518a4845b92e13d3446295219a16a3d4b127c2d4628909ea5082d42424f4be866334b90b518a3d4a120c25c5047b106718c30b508e88eac65a8b925c3b48e8c52a42c45a87693d19a5c93e09eaea5f49c9ea508d6d782842c69c94b2d44b8508b10534b1284c50aea7a5049c96a1752c256d4b0a1534a099a358a58768b12d4508a54f4a09355d4a68cf8d589eb46ba8cfb12e58a6b66eb89619a27252cb50222b197b4f4a496a505b71ec16a2e4529ea334294a130c8f14b11e27a52c16a3d57d19a478f61392d428417d2ea7aab25a8a552cc305090a11d4644b98a1620b1475d711d21a3347b18623a22227aba8aa4b8608a5939286ba93e5a8d6bf84744b87cd7566d4b0464f504fa969a93d2e414b4d46693d5944d49e93e2868e96a41818a8e85a9eaa5858cb552411e3ec8696a9e8f607aa964d51930d97)
(br 97
(k 7 12 0x9a8b185493919abf8baace65cb30709aa4d415d564d519a928f52840b39722c5093d40f51b4334a52ccab16b14a50a8211d46c5d45d4790b329476ac65651b52c36ab3aea46cb19daa084757511d07130ab19da24aaca7a163495351690b49822d64d5752c69e9495b4182928f50a54345d48d838982ada725a81355b4c12b4564d51592da5a824a5754b1755355933519)
(br 177
(k 9 17 0xf6d1a7a505692d46145057527a7d8668ba9656440b12ad91534335490b2b322de0d62ea5f59906b594ab1a124a0994745caea4e4b55f41c25aa223db220b92d5854f5af1592ea3346153d066a9a5246bc86a7a35afe30a6cc29a4f48368c04196ad18d629a7d8548a082d565312d19060cd5ecb312c5056b23c55819a5a91e25c28448a3a2e4708cd2d450c2eabc98552db30c916a29a132baa3a5044b1415ac830baa4a5d59131a534b595d5047d826452a7a334b52cc296334b30848cd5942dd1d20c3d48e8c691d13d1651aa2c585322929223524948914235956d788e8565b325c6b40de9e86b272334b511d3ecb308e8e10a91c23d46719a5988e83449110a33434a614d521a509c235956bfbae2821f62eaa091e0a13557f0cc8f55d43d45d51d21a3b4b582a5752365accd6443b42d51d15d5fd4b14b52414104c896384b564415a2dd9178cb59061422d4494bf8cc84c8a5644b572cb596608e9a91ea33470afa4d4b596a17d474fb1ed3d6bc322ba98d0a4b1a2ea635916bc1825d4fb5fd4d69c4f450cb91aa0c1534a486a8a54f51d0575490b110619a6a8c6838ced0971062657d5d51d4f5af086a860b11c2be85fcb121aac8a52d69ead25a819a2954d2928e85a5430cd14aa69626480ab3354329a494b5b1a624ba8d09895b43d434a5accd1251094f47691d5d5af18d272a6b22a0b8e0ab055a4a41a961f62d53d13d0b50b55057527211d2ba12d4b6ccb5812ebaa820992d450a7a2ea2ba5d4b28575754754b6ccb590613919a15d284c68ce598475db08495a384aea7a2865acba99a418972ac16a6685accd5049c9750575756cd4b0b72ea1728896b4f47b6bc6246a87a8cd505a1019a41a4a43543066a4a14a8ea960a54948e90d5042944b82cd6b0668fe2dcab2b53d5a597)
(k 8 14 0x29a1e48d8106a5b026649c91b38446c9c84f4b514a2acba99a0b6ab6434b509a8ed3048da9659c9e972ac8ba8cd1da29424a5c46a56130a60855a36a582d4bdaea3053d08d96a29418a8db0aa482b48514a3154d4744f4a0a1205099a4249cb3e15d59c9c82a541232e3b360b299aa6b6633e1eab58669091ead98d611e27a5049cb2e1c2475671191c2cf8ad8ba9eae386a8cd1ea0f5282ba8e11825aad60b6a86535212ba21a2b48eb321193d48e88c8769ea474b5172ba82eaa095a848a19193059b03d48495a0cd564b535452ca6acad990624a23a5649c9355d46091b2e4b51aa1752d4589ea1ea182424d10ad96a0baace5a8f55042d53d2e5c70b505cab23d54b0f5535b31ec87))))
(k 8 14 0x1692d42825e8c30a096e4d4ad4e4a685654b1414e49090935416eb486354b14105091e61a9a669090c69aa14b09534d4d3d49aa72708fb0aca72574c094b23a19b2365a8c917550c47b36302615a73365aad641865c2d5a746c9313916a3242864e59b0c69812d56b20c49b8e6cc8717514129aae94b0b51a616a52d7f0ac9f62da5d4b55ac15a698fb16a47a72159534a085fd5952d1b30c574a18c695d2d6a48a59490b5a7246cc30848c334ca58cd355a114b2eac28708cd0d330c64a9ab19da11d50c5742b25751d52c5fca493517523a5b466a86b19aa18a4d4575090504b597aba96d3d5393c45d47883147b52c5d5210529a22d4548a10a69422fa594ba95d2d4c508695d2d45485485fcc33365a8be2c65ed7d0f521a5091e9c8a48769354e4106628628a546464a9a076906198648f6a1862830cc48ba8c55754d474a1304eb)))))
(br 179
(br 159
(br 67
(k 9 14 0x2fc4996b67caea4a0d61aa5d55d175175574b918d2b4df1f20b5b4e878b53b450c1ec5b9ca06354d0b55751124ad39433b57710d1392ba7682726a850cb096a869be16e2cc659ca5786a8354a114a6f8ae8c69991e20d5444b096ada9da1be7299aac8cf9812ba625a72d632d250325255a4c69be0c496b2d56d2ba28216a604d886ab1ab5961614ed0ae96532c2c24958d0b0b1a4f4c295a5858527a5ac564bbb1a594cb2d42ec2d4cb3c458420da71263663664996e07f66c5b8a532c2b2c69852bab597e72a1216a31667ca509294d29464b4e32c494386ba9995e5431690c596e8c85699731664862d4b0cb98b2958d15966c3d8cb85e4ba95a6495932cb537c574c098d18149416eb994b2ee67c67cbb97966ccb19b37cb531aba82da5ab1a5d5433b51d19930267cb98baa862861ecdf0cb067d75332bca8678825d410bd34c31a48969049b1a5a4d31926684b9ca0cb6d411ed996b126cf858b62788698cf9960ba98d2dce52b4b58ba9653026348e9260b76349eb625aa4a2d608f4946a9e22d2728df46433eb68294f11926346c4b549433eb69812ca0bbb32644b59815b49e9652d4c6a72849ea21a15d334849aa3947a8729390e52d6888698e52dc658fe10d1aa424fb2322d637cc91b4424768b5a823ec6987aa32488568d51ca15a18d574669aa3956b43c0b31da88824c5bb1634e5ad593555d0634c29aac58c49854253d23a2ba3126f884a7250d6d2d4e1)
(br 87
(k 9 13 0x558b5025c7b15638b3e66c1e28486a90d3847a8f20ac96a2ace3023455a4a649e23843d4672c41eac08386c68f5332acb3613d29a718f50ae8cd3c431ac89ca14111a568d53846762c1912726a9c6109354354699ea1ea424e506d4d5192ae93d17931a5754d3847767d6b086ab2474b585e55939424a6682d5791754951d3c43347288c8c93445948e96d2d4e102d51d5e45d56b0b589367c71c5ac49b3ec6997494f550c6c42bac09852eab48f923a5d44b1392ea318ba9813345745d56d2725896a31a324302fdb8e0b533a494d895d605b36ac32431a31a3545aabae1ab2cd8565ab08d1621ad8b04186691d2adb308cada6048eb5606ab664186a956c5ad21195b4c091d0ab0b16cd97083166c5922338d98508f634c18ce315915962c6b14d23a5745647a9095a47925cdf037cb11a2d99090c8bb6605ab0ae8f56cc84aee2b23847a8b0a12c587188691d19a3d4e10d98932d6698ab3947f0b4a3a24a3947aa3224a3d4d324438c5748e88691d38c3665ad0912a728e23241c662cb108323a2ac3d8f2334df0a187b196588d31260e318c4992a334f52d4b7)
(k 9 14 0xe51ec558a18d632c5b83542d46996e16e1ecab38417616e59a4a7a8788b50b51e2a1a3a4a83b478a3a19666d092fc264718e105a975474729562fc1e24951d0b5a4a8483c8952e47091e0b517524a53456ada668668b51ca70817e659ca0b5b125f8f114a3252542450c7084948f28632cf11430c9494ed474770479431968e849464a3a424ed06587b5e4e525c22c15d624e105a9c2425391ea4948f0cd2123d56b0f508e9e23947a91e125474529091ea6f92e1be0b33946f9c216643c425b10df5a5410e10e12ac7a87a8e12ccb10c69695347a8768934951d19c424334728f52320f52c45b6342823e4c49ca272624a69c224a3d4728a519a6fad211d6146684255d29a7288e8e5212928699ea4889e8c95acb09251da6250919a4741254748337c7a96a5bb160a092539410a929e20a117e2dc574b5444634c08b7494ed33430ab0832c4997e3c464a4a848608929433b407712ecfa8632cf14740b5264568ee2d215a2d5191a65982e49915a1ec698cb25c1da5a85a8933944b8d32dcf55dc4b)))
(br 135
(k 9 16 0x574b28d5034ebaaba728ed49432c1262fa091625a116a6f8cb3955d0142ba9beae9da898222684685993541968885888737ce5574e1069aba2ba30c659ca1aa0ad5f4529861aa304628c11aa498c319c5d57f3b42ba5a4e50c13b525334334618d31251a6cd8619256ac3222b46598618231431435ad39912845699abcaeab686682f676a425a4c116b0df574b49a62d62ba6686a8a50a53041792cca1334df0ad14a2da294c11911be669daba8bc8578b319133452aea0ad166294df5a468467cd0afa1a16cd69574e544c1aa76837c65a4ab481226a9c23c43846356b0b31866f9a62fa34e5ecb30d532ce55755953430a594df0a68c2ad6ae86faea8986a8ae9751a13545d52569c65aee0cd1aa6f80f26f9773b408137dad17a3e47699a3c575031669dc36156b5756d5045a4bb96b076b3e2d6baa9a16a1867695d0a695d30c5786f8a6ad61692e457aba699aa1ad2ba5f465cbe9866f8af4955915934215d2bc2ecc68575592bc5dcd33554d0c53b4e14e416aba9690cb17515d5fced0b495d62cdf30c3b46a8b50df4941ca92ad20f13547286f97f5a40d55fc9295e0e5494c36155d5653d)
(br 111
(br 156
(k 8 13 0x4946a8b497d314d305f53d5a45ac10e6e44bb3276ab65a85885a8d321ccd97d162628468b12940aa4888d354728d696d1ad18d2342ba9293d2c4634d55a4b52bc354284c51ca0bea4a4f4ae872962635692d4c35645944f4b686a8ad634d3056ced5d4b280f2618af56d6d2d42b45a83685598b0d65a95e0872b4e50b51ca2e4569a6929ea2ca1aa2d42d53d2bc2ba6a90e708728c50cf8da1aa4f492922634af1892fa5d4c08be975282cf98d21c2ea336928d53ec2845498b07a9225783f8ae922619a60f567cc5a82d08b693d2ca5d40ed30d9d2da5d4d356d09)
(br 165
(br 67
(k 8 11 0x22c6aa9a668e52bc594ad20c6186685a5253944f5211210d34943954d62cba9ea29a2ea574e514d3d4574b086bcb52d2ba8ae9751caa6b660d08e19ca3b5895742ba6a87a9a630472a9ac5a261a6728f54f43b4beaba584584b48beaba9281eab4aea17d2f25759f1852fa186baad292b661b1624bab52848634c49752ba5a83448b16a16a4182d57d1923d8c494d624c2b1e16a768c966c3b4c367c2322d42d4b490630cc11696658b4743341a62d58924a7a85aa3a0ed2d47284746195a2e4668ed4956115b32488b5e69c6ace1b1e62c2d47a8cd1923d82b5ad2fad98c359416a7685a9ca0619752b4c119a2d52557581)
(k 9 13 0x3b4669251ea558494a10e508c9ca484f523a5591e2ca24a7a91d0e123a559661692baa6b661aa334ab62c0d6c59ea38614ac08ae8aeaead983588362d0917d14a8e95e0baa120cb474ab29423c24a8e9561ea24a84942be8558a10b362cc09da08f12528509684c30c50575b32b41ca4895e418ae866854ad22ca574a6922d99661026182b48f0b30598b959415d1b4ad1666a91ed981dac59a71acc334c1aa5d55d06b57531ab49ea18619a18aae9212bc60975534a144c14a2a48b16a0c51cac482c4c49429286252523d09052b3e342342c08beb3e324196594c8a4a5d5b34242943145a88332467ce3474af0bead23b43b452b3e36623c4f4ae8bdaea34e64525285090b5474c31972d269cc29a10e51a60f5284698d268429a418ae8f529a1ea508f6578d08ed2c214a3954d30d9f072aca192c29a1060b1a5d472a9ad483956111d5a4575a11692ea5ecc29692ea568b334c6485ecd52ea50a9ad9a263b85f4af1253943629ea4218a1ac3149290627a0ba294574b14959f0c51aa1ea3949e83587b4949112527a574be9651b45f5212bc0c51da50b4e2fa4789e8ed32c23c65b4261a121562d4358424ad1722d4830549162d42d26052530484b3e1c61521925685aafa3582b46b18a1723486486294a418f2578628cb11e61a3a15d244574bab5209116aae9ca1823942d4a0aba061af62d5b35d4ed0c4afa2fa3b57529a7a8a082d4ed5751d44c97))
(k 9 17 0xd0ada043b5e5e457a3aba8528c6965165334d31852faac87da3a0c914a3551323abaa9a16a16a8e85c8b595b2d4f50b29a68487a85d51d1863347aafa1992fa8e98b2d57b4f419967d7502dcaf2d4848e5624175424d51cad086a83545d4ed44cb523a15a0bd99f2b4853b40f225cad15e2c45b9aa848e56140fe728910cd1ca1c2438699861aa39418a668d51b43146a9221aa5f5212bd5903347098d142c58618a08a166dc30beb66634acaf62fa2843149767cd306098a8ca260c5464634504852425b860921324c4a3aa685a82acd36847289297530ab68494668ed2843861cabdb122ea3956b5050916b0b5615594f55d16d3022b2928b69ab2ea7a87a892ada24aac84956d1bf0d52fa92ab2d595e16d0d5564baa1a1a617d6cd594942ac439eacf8b6843a3a44c61ada564acaba628d51ea192214cd086b6a23a928d51ea368928a51aa3d4910628cd6d46aa4257866866ada4747aaea11d2bc7084947ab162b23d45d4928d51ea3595e24a5d47a8d531661a321252ea668e102a5795d4574c5474c96ac0a9494629753341866686698a122334d544c708868c318a19a92ab23d4d30f50d8b16322674ae8578b1166bcb66898598c318aac9caa6821a5d4708d567db3052b162bc6aaf6058896c5863cb167c15919a3595e384ab1252c2125334728e12c47c8709aad9867cc595a1ea5b57d14d564c334c0af3445b9ea3125fcba85d59f4956d1991b35d51d06198b5fd592d53d18933a31e6648485c992cd9ab1a11a110d33a474424d0abac487a8e553492b8611d53419acea4a30dab62c4744b8ab1096845d49290211d7145359b1a130c5594a21a2ea6151d24a64b3e10a50c685250d0b866dd8910d1ea192929a60da96a1b963cd0b866dd9b5d4316e2892b1ed586a8f50f519a355754256d50569)))
(k 7 11 0x1693943c51d076a120c13b51d584574d98c2a3a62cd503058b634177334ed574ba872ad215d33521534534ba8b68bdad65355d0e511d29a5b8708e532d6950421c32c970b50cb12e61ab2342788e50c515d2ca2d4be9ca0c3316d08574b779cbcbaa5d5773b5090b52fa5b46c4c68e50e55a54d3845dcce85a9da634b48a0815a69a4215e5ad9931e5696a5a55b5b433a5b54105b9a631e5aab6b28ba8728d35a54d3d539))))
(br 187
(br 159
(br 91
(k 9 14 0x7a8ed16616a1da9288d966cb83b5252c21daa191b1dc3acef0928b53343b45aa3a2722d4eb0b4a1a16a2c272a4a21a28539424bf0e52d224a5948e90d2d46cc7706cd25634b6846ca196a8e8c68b2b0286b2e2122a4729de05a9ca7591d086ac23462d2868a1495092fc2b45f8c682fc77b1aa69615048481dc5f9ca3bd253359107a8eb3b42d43b47799a1ca3345a9ea928cc9855741de3ad910f528417e65c499d686824ceb1ea62b460e52cc65d8558c1ca3b5250ed72c7587a8cd1d61d63b47a875b2e5ab462d23ac3347583b90e5ab66a1aea1755743acc90888c569c9c96118d5d4b501ca6a9a530a6d4913b5a757405a92ee695d6ccd1aea31a574d29754e4068b1a608cd4742d476aeaa1b2e1a321a5a82048d96a848d98a19392ea5a94a255cb23668ced0d51393840b919afb9976ccd19da062b0ad99ab34672aba3b8758849ca2f216a848848b93b47292e0a6922718cd11127219a5a9da0c52eae59d6ae97e11127250c910728c5574848cd3ac304272c5aba425693bd59)
(br 161
(k 8 12 0x3ad595347a91d0b695947419ab6866aca1d72b21f23ba3abab465a8a588c8f16a47c85d4b5474e31ea23a3947a92a1ca3d4b125c3548e90d05d4f116a8e8f56a42ea8c9f2439a202d4ba90e75a1a7d865d4b07d93e7582854b1753358d0ba85d597336cf85d96a2e45585ab6635b1aac82925d5974754b05b57919f534baa362ea2acd5222668ee2da0a1634a6a9611d6943345ab021111aa668435d92d58d56465c32e5a8cd31a67d9b10d6cc16ac48cd68d7521ced031a5b4b538c768b69e28e8c69812da19231a31a2b443b665b4b55d42d2604ba9e2394594c696aa59ea0f15a4768768b49e23bc8716d30229a5d59f03bca153438cb5232c6805290a355916cce35a47733525)
(br 141
(k 8 12 0xc922232e14a4447767c316ae82f56918b575251da0b530a578b53546a4e557462cc88ef534e10e11da0a12cc71b2e1dd1d52c16a788788b56cc5a454b3aba8424a09791dc2ba494ba942142a081429295d2f249a321da69b1a29a14d1f434c5596d3b41de509194958d244352c59912ca5e4ba9610baaba0ee1992cd752c276ada5a99a1753521852842d4cd71d9b0b51ca342708c11ca4245ab8ec2876ac20d557466421c66b1a19acf9dab6b661a707d8cd69d8d33ab6b561aa314728284669aa3958d11d2d423a3959d15d1f6a68728d31f6c68b096ae386685356925cef62d59)
(k 9 14 0x14243c4b8cd11c5349c9112ea2b2334a09090e13edc71730e11f642466b66fb8ee0cd296d08a6939564125176d9beecf82cd4b1f61a3335a12b24881723843724c5d83c5253243549cab25a8a584951d1253d45c99268423a6087190f3555925c3947a8729822ba25cd507da4a648ef21c564285631a60ed65d9b33e19a65c65d9b2c668c7f06a93956492868ced444b50f523a354f12122e4608609111aa3d4b521eac83d5592c49712529a10d33ad18e399766d7503c47f4941d6d1aead08c883ac77b46baa2218b3b47a8768ef1d66091105999a16d5d49c8e1284879aaac90e298394bf1c23c41da574614ae9e2a59912440bf334849ca0b317e3edb30494a152c7d92676824c56a9a1f6889c2c68093534a113e65c14a434668c51ac434728c519aae97e6082eaae94219acb8508cd2fd113ac29a494494cd64468c759635d40a13b4cd172ac8334b31652ba4954b65d0f19da705a4868aea1eac8f20e329466c14a9289684812ced1c65c97e1111da5345343545d4e55747685aa1aac8f20ad16a354768a54245c90d2fc2729290911d2ea3d4b50315253c42d4e33242ea4e55d212ac9112c47715d1da1da2b229476a122e427ceb2fc0c51aa1aa78aba425592225882125745759774caf17e0ae97574d590e11d6888f619776cab52c6706c4509a774d4b2e60f14942d428486aead18394eb1c2888e385097574c6a450b46ac8f62224345f823a5090d68d750efaf26154b78c5d4cf8ba8a124a1252fc1fc75aea7681d6a68b52855969d9b21ccb))))
(br 135
(k 9 17 0x1ca44c5c89c9c20af354718a09ca0334a12bd4d385f71dc5049a8a08335b35754d0c89c69cb8e0ed3040ed30c70b569c8335255043025d5ab1731251aac8ac6a68564505756ac0a91caa6b22525631ec6045b5750ed0a13ac70a728f8898eb1861592e47581daa69828984e55924244d9714c970ed0498833b54d1755042ea928d50ac9823346b30c0c12ea508c5534eb0b1a9a4e4e1076a9a505130618394b34943145099a44c9318676a9a03149318676982395490d55042f06095d19aa58166aea965d51124a0c53ac598e14e5970baa9a0c118a758e14e51f19da70ed15d354564684ae99a928ae8668e54942cc5d8ab1c276a9a15d334768e15240b93b492ab29c8ae93502cce519a2bd5d0f11ca5753535433418a669ca2b2334ed49415c2c65d4729660f10a13acd1ac652c14275b5649b4e1910e5385b316368cab534296888768cd1ca60a9209a8ed3c559030d3552ce104c975434ae8ed3ad3919c3b46a8768e3494186ac8304b19da57472a263ad4d159296a48928ed0c51753b4ae9d630d3925d7f04b9d639470829a6a90d1caae81c2628b54d47282feae95e30cd552c790868a52bc7889a90d3ac09c9aa578f1564708ee5882babaa961aaa08ba86195d3954d44ccb01aaae8ed384928eb5640b18af126628cd1caae8508c53eceb08990d18a39466aba7080c92cccd0608cd2babaa26d98528cd2aced53453458458c90a9a768ae9caa48534e52721d6ba8a69751753b513504b7)
(br 119
(k 9 14 0x242508bf4e4a0b4e32dab28619650d4b0d99a3296558a683854d2825594b46db70b99391b45349ca420cd242618f61562ec5a43c45f922bc84898a658608cd2ea5a469932354ba87a9da30466a42a189085d4ed504495392961e31b32ec4999a28270a9a8db3e1255049a84954b2ea658d08669da52d1b03d4d303046d13cab72c908929212ead1a86b78609090b4ab2485ab0a91092ec608cd1592422125f8a6866a823d86edb8325430cd2125d5415bcb719b0909392dc6594b6aca182544e4b49c61923ec7b2ddb713924234c3d8394929821e22965049c9424899618234cba9690cd18290a860bd34c282668c11ec16ccb034d9b50c5d54127249a36cf82d2142489751863accb52c196ba8334e549431abc98b46d411a30d324218d8b50d6f21c2725fc9aaba29676832d751430a18cb4954b394169505750ce8bd395254e43b45ba427a8a095d2860589e2a686ac76aeaa0a3615d534a1a428e832d7517546c196928728b4a4a8da962b20a65fc8d8da52c0f62dd3524a3d4914e50908eaba16ea08a08f20cb16ea094339405e97d52d7532c16e2fcbe9ca1962dcf54e5093ac97)
(k 9 14 0x1ea5aab29c8a6a425ec6fc4e4484bb6ad7f0e150c0284be96a9cab215d2da9c94d485a721c658395690c6875aba5a5591695d43c4a6949485ab0908f119aa183055919a5a4524a6a425591b58c424ae8548d315632ced1cabaa825257b15d29a2fc19aa691b2f6c885742ad63534b085eda71ab5fd390ab50c2727694d46d5911b15d4e46ac34ccd5352179c670a68ba9f30bca4259a722fda7090975282768c69215351b14d0b99669c82cd392322ad7f02ccd31569c8cd2828d8a69390769a61a69cb4e066a9a504ed46c6b0a68758b34e5a71565f8ce0668ed5d5410c6b025d434569242a682d43b5592541ca699621ea90a721750e15a490a9a2eaa08418930930dd3975c1261b97e5bb6e072a86b19690e54e42d2a691b2822c6a199a15d1f6a694307ab42a0aea065abaa691b0c696a4240b55fc6a9e2aea7203058d302bcac6a1ab21ea50ca494d484af0a699616e1caa191b0b193932cbf64473458c05c8f6758f52d5a350cae8d89690bf3ad4d1a30f56843565b91b3b5415d40508d49aa57a72ae91d010d5d4b568d4305aa1a2ba9a94d32ceb0b5272534f516329a46c32c8d85a8eb172ae97d04a96a5ecb74e4ed5641daa68bc875aba9c83d4a6b465e54348497))))
(br 91
(br 203
(br 137
(k 6 10 0x574615892d66fac61635751b0ae9aa16657423ab495d31ac48bc8b35d42ea574c68b33b486ad66fa820685635d4ed0a114143c598975d4b5989316b495d078daf5d4bf85a4b55ad6337d3d)
(k 9 16 0x708eb23aa18578b691d58c3d48e9d6092b1a23650d1d21a4256512521ab6b669f84948eac6a0862cae9632da8d96904796a2ba4242822ad8b366c6a4a9f8494c6ac605a941634d88eb58d652d2a182dad9a4a0c09096cd6569c23a0ad1666f8e558c75acaa18b693f09295a46d63505910be96550cae8aea36a499a035e7a96a6840cd494df5a475ac605a8eb31a362d7ac66fa3aa18b68851625a9691de37d1d06690d5b5b308e9620f55b416aeba3ad995e21a192c08174b51da5746fa3a75839466b1a24a37d690b28f55a4758b48eb474c905b4b13d48883a2d8af21d76d4d9a868e96a17933475a1eb1a7e2d21623421beed96b21d6d0dbaf235e684334b50ad23ab49be19a87ac6a0aea2c66045ac759115742ea334869255a543037c76b023351d02d4eb21ad18435792ba58821caeb6658cd515d0eb30468cbc8972ba5aa3aba886815e5aa1a19d6342d4b4962ae9aa88a7e10d634878394eb2c462c878aead22d2c68d28879634d458c7a92a3665ac87234634758e513f21cae89a9251ca6f9632c5bf0d52c62d26982353515d3543ac9543c25cb483ad3523e1f6494ae90a3d8438eb1ea1ea4a91a5a83ad351ca43492962d6a72ac84355923a19a3ac8e85a9eaa487a96d2c60df434768ba98d3d5594e52109c8d996d2b2b490e3ac16ac68eb05a49121221c830a11dc5995a16950c1eca13164b86149116a3ad5d58c2c662d5d0418b32bab18569cb62d8d2420b5a1211620cd2ad22d58b0d898557420cb558dd70ae9a658c2d48321c75ade0baada4242f4eb2de7d9de23a1ca5d4f50439be2c6334728f54958d0df16323a3d5255a42b262ceb1c20b288f1422c5633167aa4a2ea1b53966cd7550d1d159316868312c5ada31692a125aa7e17f2ea6f8c5815a5a4ae9be59ac666837cb915eac85a97516218b2ea9c92a32ceb43d3d))
(br 227
(br 158
(k 8 11 0x1cabd9630f62c620cab0528f5424a1025c5920c284e315a0ad434428ad12ced1aa2b56b0d52c4a11dcd30c4a262264750d0971131d6ae8fa2265b470890886ad22a51d2b42ba5a47d03e87b44ce3474898fa214a50ba2262c9066883ac625131646cc7a8e12263b9425a82d452982354304830b51aa294d105a9c2424a10849c22422d51d2b4fb04e5090eb5ecb79f67781425cac60ae97276ab20c4af6908b5176334d51f2505752ba16318962c830a11ecdf44c29a5085e8e532c6a4fb3ad0f)
(k 9 14 0x16a3ad750eb2422fd6d05fcdf1dacc8ceb025ec1da3d4d68e52342ba5fd8d2ea4845fcae97543cd568431a6857f10d62c36658d8b1635fcbdb7e0af4347ab5ab4ab23024e4b4858d6d0f521a495693342da2c28e96a3ac1ca34692ac6b4aea13524a48818b346bea4a435bf0fb0df2c6395a36b5695643340f915458aea2bc5b4d33d43ad0d070d752de4390634c598ab37d1d4854311d0f51da2feae99a072a365ad6f0c11ca3356306ab1a1c23b45fd1d6155d5641420b537d8119a5ad63062b123125aced05096a6aaba8986f8ed1d65b434cf50a1b3246c346418d31562ccdf475215241131d66087799ab481c26f92218a898eb2ea316494ba99aae8b495d0eb48424a3d5692ba484b106f99a0eb31466a42d68ae92505595a106629be8e9920c15d42f6354df06a8bb15e70a7218a18d3025d4b49be8e982ac82ac77a3a909f615d3acbf0659d60e538419110a6f8ed2cc5fcb998a66ac60df1633b4cd07d9d690ada0214df58ccd02bd39354668e538476ab20c521a5d4669d6050aead985d4a119a3d9be0c5166b19750cd0a1156609aa2c6156ba9f276a2687a9a0869ca2d50923a3ac2d2c784951d1492e6b1b1a2365b49295d126534574ab62ccd0b6a122da9c85b50923a58cbf0495612dab78b692510f34aa6ac666b220cd16a3aca6872a1ec89730eb0f516917a2d50921c5f81f2448b563c535913356d0579636bc5ed8516130ab485f8b519a75a3aba8b18d799d5d447437ca696b43569212048b126757b30a5cc0768b9244568c62cc434668b35acdf62d5d44d41))
(br 219
(k 9 15 0x322bf96b34e1624f4669410d78cd4f4a096ad88a693f27a505692420951ec4985fc4a8f624ce307b23c0ba981304fb534a09393bceb0558eb2d6b9821e3b8fb2c63d81dc8e92a4846693d2ac718935fcaf16923a1623349089fb6613f6cd1d05d49cafe5cdb3564af13d2ea6cc121535b347416a9c94d17f11e3bc4e5cb2c42fe1bea6b6624d1d564eb068cd35a456b0a6257519a2c5792d42d4eb0a094933420c11cab0b51d6b7a7ad785d4c4af22eac8bbe1c62cd7f24217f5246c4b4a9a8fac6eb89097b16a05a4bca4a5953f424e511d2127186691d17c21231829ad9ad24e48b02ca84916d988e8b1af23b44f4b0a1231a7e7597e06bcb55bdab2e624c1ea4755b2b21de534d786056129a4e55b13f11e2fc77a7eb695968c932e62ea242c082d5390b55d4535215b41be384c69622e663cd55656b76c2f2505e312629a272ad9af0b09de282c49755bdab0bc8ef2ea9f85047d9deb695908eada5649368c2727793f5cceb1750ed2ea4946691d5e45986988491d11d384444ba9d65a91e08e96a768c49d65f8568e337d631732da07c9d63d57509099a3ac7ab021663b46f8b48eb24277ab258d4d0a68f56054907ca1e2da42424ab6877a12d1ad20ef63c31a6656d212b9a7258d3d05ad8d322728ed3462cc346c698123c4243547c9da3acbf068d691d6ce87594277a7ed990e2fe3841dc699810599aa312334304669813e54d282ba9da1890c95349a9495ec1ec5985096a06a9423147b166a6afe5042925d49a9415ec534ba935604b480b51ed3d38c318b358daf37d13)
(br 137
(k 6 8 0xf6a494d0b51423baf65d4524634baa7a5e47b1062cd4107b166bfac611d2cabd8628598a134d4d0418a15ed3d4840df58cba8cd34a63459ac65d54d5fd0f)
(k 9 18 0x27e29a27253424d3f5b44fd596ac2ea6653f16d2b249b4614d4849e95913f1ca3d43029f95d3846f96209f8df2d48795d5b46349f85aaea575593545d5415ac2929089f9c21213d450c9e8baa9a3222fc77a7e66ada0c68bf1dec8a7e8483bc7aa7e53429aae8878b54e43d477a7e6aab2d98a68a694363429aacaf613d2d45f84f4bf0b6a7a58438c7697e624b54248785f8c89592d487b0208e96a478ef11d2fc3344788e94d1ca12e7697e1b8768f51c21420b58de5d8d32d48f17e24a474459de43b1a9f831a9f97e2129e8df8234508b51266b4e5b1a5ecd513f2f658ab29c89f89f97b4245ec46c6fa7e6694d0e10df4253d16b12637c5ac87072a7e2f6a68172c0ad64396217e1be5c8b521205cb1a488b518d5ac8735417e9f94d1be27ee5a3aacabac5824a59462a125f8334495793165fb1a084a4a4759127a0d323c304848929ca5fb1a48871862d3d2b227a728ed4242d65d53d1627a813c7b3846687289717524c728f51c23358d425393d4669751c2c89891ec5d8ba8ba88eab2bc8708e509519a2c4f5645d70cd2ea3940f69e95d23a7090e47852876aea0bca4a594e52da3b50919a5f96a07da9a588cd27a2d44746c54d05aa82ba85a85aa92668175474e32d45988e90915a7da7ad79be48419a7081be394b34f43ed4d5fd0f58c2c62c64392a32c1212bad58cb2c638c49a9a07684998aa69f69c9435fc0b1a7a3d9c6d788f17e2ea2ea475793122c2534ae9892ead182c65a942438930c52ea43422cae8961633164285096a2a4212508e51fc4588494d1164084aaba3197e0d18f616318c2349375c3123d8631264396a16a2eaa095d4641163944aaba10916a4095d18cbf23d3f14d27248417e9c9750fb4846714d0c54e457484a424b8a1ade23247431433519192ae8b0a1211d644669755053f3bceb)))))
(br 203
(br 75
(br 111
(br 137
(k 7 15 0xb1b1260463472a3631215d3947a82d4e31862e4ed5e4568674c5a1e38c7d15d17f474ba8b48eb1221f4758f630c6588334e5aafa2ba5942e452aea8798a04f98a2d461aba2fa2ea675593d42b45d5ad4d4a152c32416aae887aea7685d4b53d486a823161720b55a57d0c4ad258c2e57543d0d0ba97f3125a816a619415d4b19da1632d4f52853d)
(k 9 16 0x13f2d257484884b3e258878354b29722d28e96ab1858cb53ac15a31e5c8a549411c16cab0ad1722946338c4748484587682d5252fa7a860a3a1722b43252514284906c58961062ba3549e9ad5d4b923a3d8a19723545a9091ead8887aea69db307a8ad172478cb2ad6303d91d58c474154b55d4849d6a58568b91222fa295690a0aea4449cb3e3ac2e475a1e14327a4e5691d62ea4e59f1391394d50f5643b462c61aba3d44e4bf8d99812ea62db10c3316b48bc97d67d0908308f106c597518667d1d05749e9723d4594baa121da3251d6c44f45fd1d5a430d0f58c2fa7a84257d23a6289c9da75a963c89c85798b15a23a3ad9b52c4e4a58849635057509f8b50d11722b42d456b36222d9a9606495a2e46d1d62d5755e44d45d5191723e83d4b519f13d58caca4a09fb1a2b266d4b2d51d50c1aa3b5591d608105d464b53d44d509284831252864e4204b508e9352d41863e5354e423a5a9634fc58c7a91d212a0aea4f41ea30256525143475db0f91161ea424336cc2d41ea5a9ca3d85a986a5996438928f523a11d15a3ac710b2bc87a8eb07596a8ea861ea5082d42d4f552c18a2956922c394628b916a2959f01fd091093d45c95650427a2585644b4745296ab185293d26a1a45056d08d4e4c308e9632d4eb23c11e8e909045b661163d44b0b91ea3dac608b2726285a94257816a4248f3d40daa596d272628494c5284c31dcb105aab20b55f4f523a31a575490d187aa12c48cfa8657419f3d475909284868cfa86baa7a0ac9a6c68b14e46640c098aae9da355092b205ab121a6a1afa0a516abe97f4f4f50594b498a23d1b0ad0d12d58915950d1d52d21))
(k 9 15 0xc68a54fd631863ac27e929112c490830c38d630ed3ad4b0ae9d612158cd55240b523cc30ac94b1c64c8564c3366479d6296575634e489afe0eb3169c9210b19c60e5444eb18644d0f16d2f23d44f5250b521e05896a4f5094e42c462d3d2969291158c366c698b14207b24414cb520c874fda703c4c6a3a9f830d6d23a58d4126a2ba43476aea4253f0b1aba4253908531a2d5754fc1da4d4914e49290eac8424e51ea47476aea758618f50e32bc3b4eb1e423acf8edb3658c4e5b31862ea8f90ea587588e87894142447b3a09a986474849e23aca11091633ad0d4f4564524a5ac6424ba856d6d2b23d4b1a729083953d282899960ba8d12b29fa3a179474e31ca0c6ac621d751411a22d54b0bc9323452108eaf23440bd68c5898d5d44e54b058db1342ba9712d29ea4a9f9ea0b49651ed630f521a474d11750993d48eaf275a86072986b182ba76866d5d3660ed5745a4aea4ac59dea58728ed5041c639476a969fa120719621e243aea52c27e525db31677a3a44d1b))
(br 159
(br 217
(k 7 11 0x5d4b53d430a9ea1216a1ec284d3335250669d6385110cd1ea564212b695d2ea9c8758e50b519a6a8728cd595110698fb6341a64796a92b4e0ba90d2d4d11753165b4810b11252e4204c096aba8baa7219a424c0975494a15741f662c66975494ad37c4f47682bc604a93ec3acb543420c604ba9da334788b499f02d4ad52ccfb027aa4aa183c5251da2ba2ba769c205a5252848b4251b)
(k 9 15 0x34624a64ada24a37c50c6f9928e8d59a3286ac837cb50ad172928668e11be648ba94356416a334e11ca88ac62ca5b47ace1aea2ea6486f939286ac8b18cd1bf565113ac58cd18ed8eb0eb2842ea6a9113341da2d478ac692b4e4983ec5a91e37c8d85c8ef23637c8b28605aa7a564ba9421592ea6fa86142788e51be3e5690589e2488c08508baa864351d1094e4b696aed9960508f923c5749ea2237da711d2f25d4869961da3ec2c48105aa7a5d58950ceb13d1a31beba8fb0568b9495631892da3eceb0b6a4a5d41be6586f8ef4948d943474c910d24a15d37d634440df1aaaeaea21a9c87da86ac8f61ca142768384b5122078ac692a8646cd51d30ea9812d4c6a868e926fd8928c91ca4445b4ae9111ec0f6928c5a362d2a18b281c2c5aba16ab696546c2ba788bcb3e31e3b58d495ad3344741793d43352505a9d686ada35219f6c43adc55e486943475a319d21aad8698b499a1da32d1d15d3ac3ec49421a6fb1e3945b4d49b13b48896ac683c47d94a23a434c922258ac6ba8888a1049a4a4441aaba9111beb19a323c1ea928ed2d2a18c49252721a339abaa8639a6c4d18d898b2b484862cdf1c2c4b1e175474849da05d4eb2c563444b50ed12563cf102c4c5a227596d092ac6849f69ebc60e2aea5a95d15d4242ba588658df0929756c51b0b2a3aa1a96c0837d7517534a6054356423637da508d9253b58d0b4a8637c1aa8daba189604b4a3aa58a19a74f436aa1ab2c58564c08166e990d1be50d1d10d2ba1be8eb86ba96a17531e0d52ccba9da8e981066a864e55963417524a6591b077aea64a3a62c37c435435656971c23aa588e90d11d21a6faea302435393ad9b))
(br 143
(k 7 9 0x48458c908bea96a184883b4f1304728a595910d1eaa196b2d53903955d2eaa58ba98b2d6a082a4fb0f53c53907a9352844d4f150c6708ea964d41592d50d26a9c85a9751e25a4f519a4757918b505430ae9aa38472ad646caf)
(br 111
(br 156
(k 7 12 0x1aa1aa92827a5d4832bc619eaa583b47291a1862c4579aa69886b366cc58981284b184f90d1423d84d4ac93d284869861720fa5085087aa96908ac8294af1ca5d4f5494830729753d44f4e12965649e9c23d47b15905b2d27a96334c102b48ed26a56cc30f53ac8f15916935e3e575236159494b1076ac63d4aca962da5653532cb50ad10943427a708f910d26a7596a2ba564b685a8b115a70909354fb)
(k 9 16 0xcd30219a11d6c4474669d6635750b56cc5d5351a1565630be8b5142baa420d33342d46aaea1ad5d46aab223234cf506499a3d4aca4ab48c586250918958d2511b2ea3165f5894742c424a58d812b42b5754d461440ab22c63ac334928e9b12c5aba0fa0d55747a942159474aeac616a3127a9d6312574625c3135163575d367c7b18b02b452b02c7862d1d325650284ed6043b46492562d5d0759db5d45a5255659b17524a15abe99d23633466c7c90231a5f43d48499656a4ab48362cf820d252b5790ad5d5350b485aafa1726690224a3d47285a8e519a0cd58d252424195a18d2e432ce519a8daca10622c7582c46a8a16748d97516934292af21aa5d4425256155d6cc4d4768204564ed26a508ee0ad0fa3b5790929753b45a9426582b45a9024d48f30d4b0e50cd1ca135634444b5b5e5b4c296ab1862cb1b1a0b52845699a5641a2284b519258aba08f34c758c90cb18520c7596a2ba0b55f5892363d8c48d0a36cd8c352c1921962b54347416a34d892d676850cb53d5215243546683d456afa212c29756cc6183d458989186508a189921a2a4508a19625c9a624a17d2da18b6bd5d5bc16d316c4afa56462cacad6b4bc216f474ac867cb6afac495d0508cd5751166430a5a461ad61696bcc2a4a18d6bc2b56950d63023a418c31f4334618eb23a47b5e1ea334758be8beb5e63d1d50c284d49352c63348ea1aba96a1aa14a2bc548be96a688709092b4fb4f40cd31ab18b6ad216d21262d6f09290632d630a10b1aeac7ad2528212659421af30ac696a768668b48baa4a588ba96530a84992f18212baada2d21a11f6b6aeae38ae9092365d5131130cd06aa36b48e552d8b66c3947a830ac696a212509da61858caea7a5d45a8ae8c49754259f17563418d424ba8f567c8982b53d58d695ad41))
(k 8 12 0xae861a7262c4949c99616d5049e8b4b562825251b084b660bd2c46cca12ea2ea2ea788ae8ed24a50ab265a96296296928ac850a969c8185425b352d1b79c6702129ead22b29cad60495591d650a96102284f132c504a48595b352d1b6dc4f4a084f4a0aba24a4f5690fb1e230472a72b58342ba969504a494b46c2e43e8ad0c1284cb67c2b2b49211a31e312530ccb1492828d89e8ae98d2ea65a12a09355ad9f02d646ccd2eaa08cb26a50b8e2d61168d8c311b11b33541296c584f5113ad6f)))))
(br 135
(k 7 10 0x2b239414c5a83154b32ceb0df08d3b44fca0ac62422c65b53d30c614cc818a6f8c49413b54d58c32c624619be0ed30472a9a5057544c5d45d4889390b196a2c4df4f4186658629bea69d6e383547cac615d37c658b196a6f9114f4b197537c7282f55d32d4d076aea6ac434769c69c9d616a2944f47930c5d421a658729212ea6fa7a062982394df0c31751ca568508e318a609da5e54d44d7f)
(br 159
(k 8 12 0x2d44f4930568c92123d4e311c15d5346b23c1e23951b2fc394768df077a3a1de3b46fa1213223c568df1627ab1a2124f417e6988b475b10548c116a17950c2d4588c914a929e28e82d52512539423c659da179244ef4259f12c62c8480cb3b59b76d1d04e4b12ea788ba996929ea2ba3c457478ae2928df2b23b58102d4cb66d7547456441a12e380b532d7519b3c51d1ca21a28424ab69793c5092fc50c46ca187b116c683b47a94234633624c3db3e62d25244ef21c296645811915d43b4bc816a8e8f55e5756c42d4528ba9da2e4494f51ca4258d159039a71b16644b54f415d2d5596041aa5a99f12506fb1e3b4b54f56d06056d3225a8b6892972868c55d5c7071909172478cb2fd63)
(k 9 16 0x8d85f9225ec29a8d89caf6ac846d1d2123d5211210a6a428e85e448a724850967c4242e5390b946c27aae87aa724887a8a494d2868e9094848709e911574a187a8e52829c9d60e50d523aae9635643946bd6344c3b417b5f4b54747aa422262b2395810bd952ba8ba98131a186d198b1132ead7847575325630489422c48e8eb57418a898eb0ba8c544c284c334d2153430c7581dabaa1a62c20c5f4d1186186728634b9186ae87a8be9a21a35948e9063ac23a4d4c78f671aead7ac60d7afa2da50aea90a7a05aadaba82a42a5af04758d2f6d7af2ba86bd754256313d162aea821351da3d5132c61ea2d4929860c3226508836744248e85f55b34261963314848c329260442490b222b267c75ab60e553467d25615c10beab60c3564759095845d42948334221275b0a6288491318621275b3a0f516a3945284588114a629062c62fa38c5aa263ac631211823944848b16a3acc362c8f08ea4223a4d50908e8eb212c5aba1a90a148472a26bd8898eb17b6a4484729092ba694bdb16c28848bdb5204746196a3b47f1d629a14ac6952c8ac6ba8908c59b31868e83d52142438ca685ab525d51318d23a3942a54d3165256305d4c516aae9093ad816bc6842ba5a9a105a97247461b1ab18618e30d6c581ec719a226a395a144c2bab1827a475a91af58cb55d41da50a1275afea5830cc51ea3542facf9634942422c4c505892284852cc51632ba5b4d52e42b42b5213d4d30ad98610e394b19ea564434eb2d42daba8534a52c5414e4df))))))))))
(br 142
(br 159
(br 171
(br 158
(k 7 12 0x1852da76b160f55a4b28e134c5b41be2c677a86cc969020cdf31238569169312b6b165a824c8f17e16ae098b18d316b6985524ac8304b5316b4ac60ee62c418b327c709a62a25f8b521cd50d9aea31621208f62c5fa4ac7ad218f5b418284899615593c42b45b8ed037c2dceb625750c48b7694624c58b737d692d45a4ca9e21826540b7614b9a12344eb068c871992a2759635d4ed2fd0d)
(k 9 17 0x236778649793c407b3c57922aa68648dd10e0b5294d55241973c4778eb3255d0a68182769aaa48498ed1d6aeb1a292172355770d1b960ed68c93575792fc18b65cf105f8b9444768c59812e2cb8788d51dabcaba1922d48485a8931de16a769aaa4814a24cef4954d334346172b1af20c12ee8691b5a43547890d06ab46bca9a1e2354868c48e5b2e66c1a93b50d71c434eb5cd5107582e4b51921d6588f106f8c91e20f132d0d625a321d972ca31233432e69ced0c93c46259f21c32e69cf13ad7957575066ced1be439b318d2f21a35e4ef5dc1b23961ed8d5e5631633365b42eacba86cc87a83445aa2216a4c9de17e2d4ed09f0d325c08772cd9906cb810e4196a16a5a51923cdf62c2f25f8755b334631a2fda71b366423c4b8b30366e9aba68cbc9de4585f926c586e0cd3b46f862cbc9da5f8cb1ba12631a694baaf23b425c478b337cb558c2ba60807750c478b35b432cb72d4142478b334c33668ca131616a425792a25f9da13e1ba3b86987b23cdf21cd50bc83ce48b66694b534e3358d2f236624d0962c424316e5af2bb9de0c1284628b30b71b316e62c2e2575b310eb697924cb5179324ed46c2da62cc08b72c62dacb9791972f2ba96a0b50b576c5bb2e1662d44b99716e21d8b0cd1792d459ac66f82f26291e0cd2dc468c516a5f9d686816ae5b3e63c32c6a9a50ae9426945a8ba9a56a4668f61aa3ac9368c694669a962c37ece9a51d634a68ac61262cc0ee6a8c111e2d4688b358c658659d616a13e2da3b9820d123c284b335466c5e4868214588dd5d45ab522484b8ea085614ba8ae8f65099643b2e17962d513c559))
(br 91
(br 90
(br 141
(k 7 11 0x286a48c590a5dc64af25255d0ef02d9692f2939c65f8c68778df17eb4831642b4a63579335410ef0ef62c16243b2e17e93abac88c89892f25dc65cbbad224e66cbba821de2bc939775757519b15e0ef62da7076b362fd270771960ee25c4984990e77aeeac98b2b26457917334eb69650cdab2ba9690775dc6545ccc59be5e41423b8df2ea3b471a82cb83b83d8508ee316718c485dc995e4ed0630c52ea6247b37d9757513)
(k 9 17 0x4f4589633d422cef0ef3160aeab2768e149c4f4ac99108b66cbc98b3ad110768d909e8b11ece131605d5a321c588f618ceb65d4306f8ef5d41a369c5e462b2eb18574e10c52c65e4ed44d110708df75cbb96715ea180286c8a7a565a369cef0628df75d9758cbb9275bc32e7686face27a59ca192523c385130c697750cef62cab02babcb2e8993d13d59c3a672c55ac60ac8f912ceb159674226478898af2657927a1f250b4659c2c6575792ce6faea0c896207b3ad675741795dd812ea10a5d55d06f8ed077b4e65cb3af2c68b1b1a70c758e29b5322c0b4e59d5d2ea4a831a714ba98b574851a658ab22ce9ea862ba0ef2825a4aeac662c4782da4e2bc2c64797ec88478a512e0aa25caf2d20fa49cbb8af2545faea2d24253d494e311319b316b3820ca50f64f459059d992245b4bcab212e1e418ca11792ba2b260833accac64489e9672f2b48fa03b8ab565a31a3504a538c0a569c66ac62f258c2857721cef1790c49a22b56737d751710792b2ae85748719aa4844d5d27a708bb9630ba93d2b262c631162b24f49321cef0b39066fa2215d19a5a59127a1692bac893d38c2b4b38d137d2506f869d63365713120cd16259d990c599a5d4b3af26255d0ad52457468c22c8718d34a5d5773bc10e2458d2ba768106cb9a26fab2a19aa179564648d195e1675754317517e928ca823d5950c312302ac9692825751315d27acaa227586055927a0bc98959d5d2b24f51115d1165e4ac8930c49812f2ae95921d753b469c624568ba9813163cace0564c544c7b1a62ac62c6251338d9737d0d))
(k 9 15 0xd92ea222364a6ace152042ace869d64383555d11b1726c8769520d93548691b2151307095e2ea5492a2c42263bc718df6343bc37d09152b487786fa362ce1deac9aa22662c848b118b574e32441be899b24b8cd0d90d959c38456470991244950b318b2c66f8ed33419acd866a9a1852f246c912ea768e344cab1750a6ace33415a5bc77055ace419be3d4214574848929672ba3e98271832e8d952334ef5a43341becba261132b4ab21a6c824cc13acc91432ea15d50ceb0629c23166f8ef2ac2545e87a8d117aae86f9251756243d45895931259c9108f0de7592aae982424e306090e1be33484ad218b093106bb99a44cd935403cb32c895918d54406fb0a4a9223346caba8881bec68d959cb4a4a06f8f52455d1b2a18304668ef6341be899b2ba9728c80d969d7518d18d1b22e90d5657705ccb49567090d1a35dc68da744c36aa6911237078cd9b308d9753b466cbaa828985645351324444cd969c152438ac9222ea0a64a8f51c23356913d3652723c69c57513070a264f49289e8b14540bcb16a888891b5751327a48b62226334162aea2a0df4f43165c8564ed1c25090e2d82c6ae8cd644625590df4f41661dd1b44c91634494718e1089a3607d0608856244ba1a5c90e6fad21790e15051318b4f4d965cd305692223466824ac89652ba48829a59c6f2449288da12609c62ea2d266869c8529a09119a2e5775e40bb9aa92922509b27782aca90a918233430454a4a0a950466aeac69da11662c534e30a90d9182a683f85758b0a9182768c622c335954450d3acbf))
(br 147
(br 141
(k 8 12 0x4399b064aba156bc8c695d16ac885a99b5d4cd19b5643166442cd7315d5d4cd0ed35663cd999b56456c2d58d18f2c4544a48c699f5d4cd1853026acba98f336ac85ee38ba8c4b16ae95915d524b50e1306365410c2ab262cf11590564ed2d46c8ac9e2c198b5b41762a4489da364718768c68913342f2cf98f336ac9a60b1494ca85a4acb06c295b0acb06b6866b16788d205282e891564e31c25a82d44aab2789a24781916cd9f049b8a2ba2d4b4b66c585a85b12625c122498b696a3782845ab662f2212dbab23248b60ce31833366cc0c914a849795a55102d4a571414abc992a08ce8ba85a8a55b468af20cd6146a8b5425593c4bf)
(k 9 16 0x5a94131e718f10ed07196ab68564b53448f066b1a07b2b222c559c62fc2325656d23cb569c2d4bc8548b51565282ce7890d21c3c4bf324304344bc9e22d55905c9e22d416a868f103196a2ec6091e336b390e33e5cc564a88c92f2d185a8c11e23259b1565f9da65838c668d90669b22545a9e216a1e24a8789623358f0244cd12e165424c096a718d91e2528334cf8da2a2334913b4182334e30b4b4660425466b1667cf10c59c6316604f16cc12a2c4669c62d25b4bc8da8b8b3e3653d3c416a3c4c592a12e5886ca7a7ab1e181424b49793125a9c6364544b496d3c4a505e59f1fc60491151634ed78c8f0788d61662d453027afd8d667d8f1ec2cc4b8ed15632416a364c977c470c69da5f85e48c84898225c212625632d4e31b23c417e67c7f1222ea1722a4cd634ed31e47b4e0f11c69e85a89e9e24783464785a97e718d92940b52c4e30b49622fcb39e26486082e47f156244f13b4cb4940b559c669c25d42442fc66b1a1a5574a0b3e2ba6042deba9065a9da21a62ceb0e11d619a38409f5046d083244214378b79673164196a768cd9a301b2c8b365faf217e8698b3ac8f73c2ac5c8eb1062cc3b46c8eb2fc3846a8eb14c644ac81b23345a9912ba5faf21792fd0d3167585757930205599a2d5792b6ba8668bcaba3045bcad9792d5593b4644e123da710d05ab464785a8c159c13223cb51162a42d4ed2fc558b132d11))
(br 179
(br 161
(k 8 13 0x86952364788b51155641c6c68f10b50d9aba5e4e30c91525e4da9c62b28696a7685b5793c41da2225caba7086cd5d27a7196a08b156bc9e22b85e4929e24bb3e2587190d0bc9c6cf82ba494bc893264659e23f819678ab2444910cd9ab32e6f8359e20d98d6498499b3564e30788e1664868ab0575b3156ac9c63b88888a997564572d4af03250d0bc98966c499e2cf85c832d9b126788fe172374336ac8c09da24cf1244324574ed1591c2cc8564df1712f22f26255d3b4d515d2b21592ba3459b1596ac933c41daae86f9815650d2d4871b315d2b2438c497902d48732dab08f32ed99e238ceb)
(k 9 15 0x1ba2d45a4848cc9b2a085784351315e4b8eb0b521a4399210e5745a98d1d67684a8dd0374d5156cd8c8b168a8e18eb02d50d44c75b361c33025a8b91662ad8b65d5901625ab2e788d91d6ae838d97504c90a082ad7305595acdb322e6c096a16a3242d55d3040cd90ecb96a3acf13b410d1725a8eb1567685a8e3156434c937c23c5a865cb999b33ea094a197197624bc96a634ed355750d51852f2654c6b4e32c15a7186ca1a6f8a8959159192ae85e464b4e5680c55a50d324df1ac324ac8788c91bebc81c6ac97e0df1d671992ae83547894a32541214352c18f134e18b38c5a46ca1a3c4c90f12f21e2ae8c19261c637d15565895340e22a4ed1c21973066f95e1c219676a261a51e42d4689c236408b3346c9c2166344df19d8b0d29be0c13b46c86095d37d990b515215d2d4df1b2ba8ae98d18d24410e315d52d4694c295d1752ba5a88998b634df1b21522d46c8ae9511b2559c2d397208f1965f86596a196708dd05696a10e458eb15610e5043acb523c132564b532ced03c8658c68851ec55b2e5a85a9693241065a8a51566e9be8685a869cb55742cc2e45a90e0e12bab48910c48972ba2e4831665a95e2acdf01722b483156d38cb2441e4b53b4d544421a05a9924bb1616a16a528568b49726490e6f83046c9aa324f519f18b634ed0bab3e18b19f5a48f29464810e2ac5d57733e6499623d970c599f21c933c525))
(br 187
(br 51
(k 7 10 0x3be1aaaca9a0a13851119a06aab2a685d419aa0b1a76a4a634ed1b23547582fceb16686a22d38cc865d593c42eacb8bf4343b46a82fceb434564f169c3c4244ed14a559960609753b4ab21a2b278a860ae94124ce105599a1520a116666b1aa09da0d919aa09ba3221227682ea9299a6c84a98b2f22f2528c5991565693c51b)
(br 75
(k 8 11 0x29a49435486a22071b6a4354d0bc8e33542ea36525325a72223d83545d4f116a508ef2d4d51e2d38ba8ba9e28690e0b538c444b90e31b286a261e23541e2d394219211a76a1a38cbf32c1723c471ab20d91c63c4c0ab25a86c9751e25e452d491a5564d10c0a963c4baa4aa18778ed0ed574424ef22a21d5915d44cb2b4a0c5b06ac95d2ca6482a4ed1c63c42ba594ed24462c285412ca3242f2649a205490e5e4ed5b4b56c416d71ccb9c6162564f118332e306c58cb98b64466cc59ab5e4ef5a433a7691510e3e4a582d4ac8a538c76a260c1162718ef5341da898c59ab565796351b)
(k 9 14 0x3c5590788e36d54d22224a4446a99a3c4b30fe2ec294ac86a8b91068896a0d9176244d516a1822ea2da7887890d365253247b69c364564f1179182718bab3219f296588bf0558b92ccbca26d38548d905a9753c4b105a8fe2a4bf434cb0364d51e238d590cd2960ab6646a8f10559aa60478af238d592ca5a8c685bd8d3340cb96ad3b1a5d4604ba8354cd6340c16cccd8358cd72d8d2d5b5564ed0cf9e20cd38d8d065ce32d464aca92a860f1494ae8929696945cd4d07686692a264499a61da564f15e4282c696915d24a504574a09591fcb4b4a2825754d0899263c471878a4a12219a788a93b4b3065d9b0ed5ccd35e4690a1ae221aa08634c1b0aac96903b4cbb366ad41078b0aae9660f116aa09652d230a50d59694564b9943535d51b306a8b53c54b052d692ea928a5975504a50c4a965e4ed0c188495d0f9635b37dc1892d478b566cdc75656d46c2f26a878b321c20b5182bab2e8683b4b51756642d4baa1a1425e4f177c0ba9aa444b32d47585a8b92123044945d4ed2b2788284429d60fe5aa1a658788d529a3bc0cb3c4778eb68cc91eda7077ab21256341a6c69220c1634cc8c68ef564b53543ad0d19f0509d667c3ac689815e5593c5430ae965244608778bab2ecf83b4779a63758d0dd1593c5690cd1820b33b4779a63743bccbb3e24a3165e55d175505b107794124ac59795a4690888c9384789591da02d50d60db71590564b53b4b366c38424cb556416666a82768f171c47015979d8d66cb99ab71c7702d4ed1e2a09650c90c93c47046258b0b5434ed575970911a618b286218ac8b65a85a99677baa0b31c23bc9302825d4a124cb50b5109284f11f2ac8424baa823522b45d4a1574674c497506a989166498f92d5593b56d46c87)))
(br 75
(br 211
(k 9 14 0x11e45846ce315950c52c5f91637db303594b38c5f8c61591ac494ac94d23c24a52871979565432ac24ad28df2e26042e4788a6925604d90df0df1eaac8ed63452c9e8bf0bf3244948d8bf3b5b11251961430ac95d5e5112e4a69de09eaea6589ea861752545893d494f167c4b03642d46cb1aaea8617e3b43c53d49432e16a9e9aa0779b2c8972888a68a697e0edb2e55a961da0e321aea860b6aaeab2c084f5430df282a685f89eb1e3b5255b44443259f0c6a861b288ab21b25747697ebc8c889eb821aa3e4928e35e4ce86450d141675c70d89c923c6f87b364648509f2c886c8f1152345791412f2b6ba61521523f89e94b2b25a837cbc8f26cb2ebaac60bc96a658658f158cc58e587b143172434cb07b1be434434ac8354b51823c57532c4705a94237cc594307696a868b920dc70ccae20d5634b6ab260416acdaea1752b221a6e9092965abb60f6b18488b52861431be488b53548365c434458488ce1b116a5e4459e28d97e078a861ed9f08d9a632c3d9222da3c45c853099196196788d518b2da8d91620cb53bc87037ca96341c6a68544ed46c5e4604c1444910cba1a3167183b4ccada8d9111110e350418d5e597565752d45645286faea0a537d1136513)
(k 8 13 0xc58b52222c6ba8b196210e18f3c53d076a7a0b53541fc6e9e24348702158338c3b50d44d750ab11e16a364d521a889960c530a5c8bc9aa1aa31a364b49514359d0e31990b138d791991c64786e98d4357531610e0d31562e8b5106c5858cb118b2f22bc9538c86a4a18b52c6298b14a43462c86972b18868a50c54445595e4a8c582d471434871510648a531abc9c615d31acd85a8c91ec698e343513624df0588c0a96ae8bc95d071b8a6cd4b5245d45d41aab19b23c5714f4604172718d516a1a2788d95e40b5284b906cb526f82c4d138c78abaaca861111dc2945a92a2f24446496216252d8b0ba94219b5d5db0b562c19b2da50cb51e2169214a5bb6ba99643818249836263493715a52f2324e30b50d216a6882d8ba95132ca50ba9c65a4c937c18b302a58868c51425e58d57424437d8d544ed44d1b))
(k 9 14 0x5c83b662c831963acb51a64786e8c9076aba4f4605592d50d078b1e29434c509da1a637422c4787b2d5a703bcd52d46083b4b51ba868544458ae951264c9504758d12ba1d6bcab22a23363f9da789961792d469834c54af25c8ce8b4af26a85a8dd192869beba8334b51421bec58f182eaae96abc98b3ac34c4f5890699deba811e8c90634cdf0b518265aba2a45a84655d37c698e11ded397216a1a2708ed0284ef2d4cb0334ed18da705c8c62f223c7b1a66f9aa0b53b47583acb532c6e8698625753025a8e10633ada70b51ba34cdf435110d305a8a9444529de3b42945a45a96d24cf10479de1927885c85a9aa19278b622c662c86b1ad386a90d02d50d2f2648cf9da7899631616f5e427a52c8362cb9041a3234cd50cb1a6869be928384b51a662c46415d4447b0c65a9d60294df1c23b4b54f431a8aab20659926f8e105658d2d4a59daae97209334c6e82b2ae9a6374911491be2925e4ba8a5aba7696a6a85d53d07696a3255d06f96aaca1a0758d15e4cfb4a0b567c2d4284cb3ad751790b51d6ba8ac8ac8ed1751ea64b02a58cf8eb2c55d0ba83b5b15cd714f4f150c5944244254167c5044247f115245b10499a61da424dd6341be5058f0c1445691950a13225d43b46f8dd44c2a276b16c68c91651712f25d4d522a0dd1e24892ad88ba8ba92524c375111091be49437d75325691751dacf8d216a284604e11e20f115a9282ccf124d8f0b5092ad22eaa09e20ba96a659be52837c599a615d384c19751f216260cef2d40cb37d492826ea2215d15d2a27896637c10d5a4df1c23c4cb1de6482eacfa8219524444d8d544624c68c921252d5d3b5d505a9e2109384789260f15058f02a575212a08508ad1665d42cd4b574ed5b51b)))))))
(br 161
(br 171
(br 186
(br 187
(k 6 7 0x31ab898118d2fe345990ed6d5a324aac8ca9a305d8d11e3655a35bd610b51ba6048c868b46654cd9921cb3b4b358565)
(k 9 19 0x27c4b8788b51cb5bc8d8788fb23c65c4792ed78478ad1da2b2669f245416a34c34d972e41de418768f95b48f41c35ef1831e9eb62664ca95d66c3b46e8294c697931cfb72c2d47695d0c696a324aeb5e16a3045e49e9210d65d8b70b541c1ea3c46e8f62cc4198e378648dd05c8dd3e59722db317c3121612ba6d4ed66c70da36bc3548a816abe8f11964355903b57d3e478b52e58564374b8b6a31a32c9a9be31dcb2e2d4afa46c7890d76421a6d4ed0589c9192ae8304c7020c59b9663b02b2afa064a1a3c5814d5af65c18f1da9e8ccb1acd862466561197575af09f455e317931a3a62ba3329e96f2d50706fac21beb78d48c6ac22fa3d9994f5af0ed0d4999162be8c09daae8be99921a3c559086b026653565dcb67c4f4624b0b1a70c6240d13747b2bab982cd0d0c69066fb96b786c4ae86c4cc9723c57376434a7695d24ae5b2e08db2e634b08c496f6c4928cbabae58634ed1f649b3e0f11ec31c9303c4dd21a5bd970a50ac96a2a4789a2c6b96d18575c5068d892c24a95d19276818ecbb964555966dc721c6546bc332cbb029a9892f21b51e2435a324a1e265c5a8cb5e5590d316a37465d813125e56558c4641f625dcb366b28cb0565db0ac98965d5d72cb517115d3465e5cb5bc68c6bc63c605af33ee59b32d5610df1da07156f36aae9592c2d18be9992c2d989a9a3366d78608d112e2b4bf88f07930223cbc8bc95a2fa688f611e3445646497965c8372cb50e2b4632ed98b785759708f68c7b1351971de64906e5aca6384785d92a2842543184798e608284428bb21c4b821cd98972d47691e659e20608f6d182a4608b71ec41b5e15a2a42ba3d96e1da3342dcc123dcb0564b08f6d18cb96127a6d5b317127a312ae9616bc2dc604ac90e694624b0847997565a30264871625644bb2eaeb965a83d8cb05a8b1152625a30b5162ae91e25cf1434eb))
(br 144
(k 8 13 0xcf98b5f4b185b4be98232e69865c5ab2ab198e17932a77a3606f8ed2d57905e4ef1823b4b51ba34d7d35433267c34c32c8737c7db32e5b2e18265d15037e699995f4b8b2e19f3168daf2d286f979332b6ab20da9c53125aade0698d98b71f2cc96abc862c6eb32b7b2a072d9f34d795f56105bb321f607db96cb8e5b3e6cd991990cc9893523c5cb67cc59a658d7d0b509f16a6996306e8f11a23edcb6656d4f465c0df1ea694cfafa5fd9718933e62d6f304bc867cc58be9716bd9734d5d)
(br 158
(k 7 10 0xeb3357d021cdf1d6be82d4c11ba34cd90b5455890df22a3c419567c5db1a698668dd0d13c5995843c4c485fd630d11f660b1a0f10f16fcd106999a3044797f18e7596a6f8cf8a517d3acfb068b7e3ede76640df2d4c145559)
(k 9 15 0x609791812225e475b3222a0d3b32bc8ccadeca97d1cf236176ccb1ab085a9971772ec5bc332c6afa47821cfb46c1e4be91b31d490ccb0208a9826482fa6388b3ad99574bc8605951a2302e581f2ccb2a32a5f4cd1e2bc8669112fa3458d02d468b1e8da2ab0831ceb1be2fa6541aa6557d634cd0be99533431c6996ac0834c3d46a982d7aba0d9b1ab199530246d15524b10df1712e424cf105c4b0972768f117c0c49aa509da2c278862cdf1161edf321c0f6142318ae87d8c63391e14221c478d49060f518ad48f6639d60b0b5e72d811cb5bccb823c3c58166ccb8768f124d8b1815dcd306bd9b18165ccf8be2c25241922cce11e2aeb16181292cb99f070aba3b58b21cbba361713026f8f10f13ec0cd2facf8eb37c7d86f8c6adecf98b2ee3acd919a604b552433e7d8d99be1a3316b796d0fb604b55842d45f59731631667daf0352be91e31cc13ad5d6654b0355776641a56d4ceb027680e596adfb3acc8199244f16fda534462c304eb57434e34c8d99f72c2d48d83e51b1a66c858cd19a25c4f1694aeaf203acb53d4638f16041d6a59811e2d2824ac0b1657421ac0b3e69879d9d34ab188383ecae8d167c16a574e28fb5f41e2c086e8f15f5c721cc585a8d48a531c0872d47912e8686588f12e789d6e5b32cb83b46f9810b53456318134c39e68cdfac61e209710e2dd791be68c5b9bf23cb558c2d432c21cb55f44388f2d4508d48f61976a48331c23c509e260b9675846ced0d937469a0e18246c7883bda72fa3542646a8d13c43c51b0f134d7917d05d96a34ccd058dcb624294688bb46cf105b51b352508d1304ed19b19b21c0669268d8d372da511b5e474ccf97f58cfb5dd8d021cb537c7d81aa2e4fb69c36a1bebe97234e31ada97d354b558c2f233e69cd28cf9a52d4fb3bd1b45559))))
(br 174
(br 131
(k 9 15 0x16a6385a9760832d44f8ab66466c4985a9ea19a709a60479262acf53040ed2544996a0c73d4a15d45e433424cb53bc2e4e122c1995f4b51750c11a35d57d0ef19a37d992ac2fa59c649792d46c8cc8324b519aba83c89334cef05aaea304ed19937cb912c182364c906fb22698558df0ac8c937cd318123e0fe5b96a6681e4b50acada488cd0cd16a364a68698933242446c88f2cce10244d318255816acc8f2304699267a85582b26697d2ac459a60d3116559666fa961922ac24cbe8c934c172be8c937c34cbe9ea90b1619f34c5a8699755bc182a49892ea3059f2de0a122c499de2921e4c483c899664e10791a26f96a12219b12670b3e37cd33543342de52cb53b41a6b79de37d1b0ed1be08b1becb97379c5d490ade1ab236f3bb61a637c70d590e11a637d4b04996a34c648df4858b0a599b2d46a4385792823c82223c96acc86faea30438431a52c49bc6da8ac97566cd367cb921c1c236476a96070926334c70cd1be5c9922421652cc5b98111e3842ccdf72c31c594f51c2499a60e11da458b797d23c1c23b5a732e8d831cb711e0ed16e5f48f18e418be8ed0ed37cb372c18e18e5f4cd16e708f60c73bc18e708625ad30276a9617d3d4624ed5d4932d563)
(br 179
(k 8 11 0x34e322be975063b32634cf8718d51b21aa38c6396ad5af20718d91e2d598d5e4c4a9a3320c9484ccaea2eac4b5e16623c434634589155f4970c6b3617566dab1c3664454e33242c48aafa68992568b919622d9b67c870ac97970c2ea665c31992ea5e5b367c192ba8638b91622d5796ad4f04199216ae1b1abe86357d4542b25a9aa197484c684196a8688c88c95916e4885b8ac8b7454b538c48425c634b76bc0b72d5c333e8a9565786a42bd8138c868304579c6d5825cb105892e7190d08331db33acdf)
(br 99
(k 9 16 0xa112e33e5d8af11e1be0df464509824183245b8b55d43156315e3047b09709713e05a94b65cc12c60ad0c12d59737c830cc18a58d5915919265d4b1edcb05a96e5f458d7f3025bc156be9630ab5bd9f17d302302cc9713025f58d1a9282b7b5a2de23673dad0ccae25bcbb0caa1a36581644cd1b517d1261ec59893344c0b961a2cdb560c91323d8b18af19a55adeba8c489916e5f43b45b841b36d5855ade908b78be8b758c16e3b2b298158c8d96f16f2c6d699a3164447691f52c2fa3045bb1a90b4e058ae2b18cc98952c10e25cd10325752e27596333e3d8ba926d586c4324d49d65883ad991b2464c4aea316a5aca0b19566fadeeb86045c5b31750d9aeaa5926ed867cd98c93362ac831666f86659f09510e19237d190c9485750ccb5624c4d4b19111ed7153d976bc0f1624c8b462cabf86983ada333ebaaf233e62c788c69a539e1923c5ab5fc1266cccdb56bab8e0f1634d596501ecc8b56a78eb1b3156b1afe29e14f2acd306499a8daf2d3a9a15e19b1792d464ab252d1b18134c2ec688c4b4e36a0ac8c934cb562cd3997604324302d59975643ad4b5fddd14b2f22fa325210b711e16a718eb0b51560ab2d4c137d5970c34c90869a966c86457d0cf99b564a119210e19275bae1d638c508564724dab224a8d55f5975d515)
(k 9 15 0x1967887890d79c5f4332e18c60cd2c4234c138c2d50d02d4c15f4324e30b5435cb37c302c88c099a5f41267895e0ed3349086493513567d7519f5f54f05a90621a21a58cb505a8b923c831c634c4b05a9d61822e53531658c17262c831d658ced0419632e4719923199b37daf0e31c23ac2c418d2e57d1c6355590b54d41065c8e3324df45405a864ada8aab2718a586ac60999455592427a8788c916a1e27583c4eb22acf8b194d0d90b90eb58c8d96a8aab20b558c8d86996322abe8c9484ef0aca1a0b52c40c65a9c6434df0718f12425787190d5d5cb0d997d11f3c4718789d6ba8788e31d6589210b1175071b02a58b13243ac504649062ad3537daf17d1c63ac0c163559162159242be96a15938cc937d1565c970d9b2232aba8c8afe624c0843b3647c0df2ac6a99a0d55fd59242c69a70910649de3846f96a037d49332504916341566f96a06cade77859828248b1ad698106cac6cb9bec899a0e599b644cc9890c6b79be47cb51b21633665a8d965d750b1ade25c0b55bccd9061ab0ab5bc832bc599be65d216bc1220b191b25cef058ce32364a8c537cb51b2ac82de5f5632d408b21cd51566ccdf4851505bccbaea0c165d5938c22d0d3acb7))))
(br 177
(br 131
(k 8 15 0x9334c3329e96a0d91da3647f35e418be8cf9de3b48b0ed0c797d12cdf0d6e58bb18f2225f47b2d416a888b734d6f05085a932418d30df1ac16a2fa5d49514241837c831423582544c9065db6631616a504a116e0f5304324b51520d116a908c12957d24c2d46c85a9c23d98e1755042f25283b46c8df5d5412ca5a8688ef1da37cc914d0a55245d5413751b0ac8795045045049334c37c2ed213741beb88be8df32acc85289316e1dabaa8214a32a5c4cd0dab121dac6a96485492d4d50648df1a6ac81de384c6afa5d4b68cc814a24c8336477b466c5712d4ac8ed4f41663b43b4931921ecb50b8b4a089294ac8b75d4d9504b9)
(k 9 16 0x7882d50d37c7185951b1c67c85697307598d5c4c09210a0b32604a49212b4cfbc6d784d4e11d618d1163ac6337c71a2a1be38c0df2e40aa2e4b538c8daea364f909eae2296c081c69a9be3323e46cae21c63c46ca82bab5e4840eb156458559c66f94f45433e7891505959931a6c91552c9088a99f0bc9d62d42e5155641166c8929e29e8c79792b2324bea4277b4e4b81566686445c9f62ad15634334524a08668e35341a3565911c68ab1a4886bcd1b2262d412b23c85599a6c8eb135149334ac83bd9922a5653d0df09eae26c9491593128a9aa2925651b1751155645653d38cb50d51562d52102acdf17525c8db621566c9e70a09493345a98d0ab4d4df1b21b22ad415d431a5c8ab1b29eb5e3ac0d9b1a364df5649ea2a48597004b0ae909565a916116338655150793649092e0ac9212ac6a96a2783ec6716a116b786a8e31724b90ed396e2b219a604bf9be2825954f02d4df25c4787d8df20c5d84c8f650416a5042d48305ab8e6f8661edcb3ac2965d5810192cbaea3658114b5c53517d2ea3645f4bab3203445296acc8ab68c2ada7065d7519a364ab37d714f427a6c85b8ed33464465d353aebaa822961f637ccd242a4b5e175644324ac9756b44846acd1ab2c481f653d8d1acd1b6606f9b2d297575c242bf82427d8f16358169d4d31c2421e22eddb69c06aab25a85db1a099564a085d906bc95615638c9308d92643b3e02d4b11b2484ab1dc43ade0f121c2ea3445d5812d4830334fb04cab2594ba96a41b662ca0fa5a89a9e21e25d4b104cb021e23645bb1aac8c68c6a925d4a6a42558664bab463a668d9f0d10a0aea525af1592422fa664525e367d792ca43926638c69791156444d4d9aea31a33a0d11d6789151b2d38da97d67d795645e4bea424b82d476aea6443c45f4d196a0ab172608be9753c4d10668ab6345a9753b55947d77))
(br 165
(k 9 15 0x18d364908c68665595f4332bf9915b51501a6609c66fb126645691b0cfa9e3d89308f17241847b32758c66f869467c6fb32aca9ee5afa0830833adcb5bc56411e3548d96a06323ceb37c72c386e59bea7aea071b5e0d520c870e5afacf85958162c759be5040e3565152fe0fe26a72c7c86a90e5a9150d51726caeaa792ecb83ada333e1cb1753ada333ec497f0d1b326ac6fb163025f407b3acb51daac94109a9591822eacd86685aaea2fa609d6418ab37c0ab565153125fc37dd53c45490e335411b55646d43d8d91568a812638c3247b72c70cab505af5d54f65c316438a08358831da609d60cc8c15c4be90634c22a69865cb29a572cefb3246cab1910789321e5992363047b53da731c5d40971b2c78638d9156cbaeaa086658d31222abe836ae18d7b1ac7aeab08718be92e2ac1c6354a51922eaa695e1c609098d2e463b561975d4c6b36ed866d893025f59f21c1b2ba80ab65cb51b2ba9650c7aea635616bd4f020cc76cceb37d670365992eaac818e332eab96a0836490b3236abaab2cb829571060b4e0ab34c6091b62c1e246dc51d55d5b356462d4163434a6c46cb2209718e6c8384c91ead986c9c562d99595770698258ab1e45287a91ec58106be96d67c872ea0d93d42c28a9c2688bb865d7536424ce1152a08324ac85a9a65585842956f6342de52b120458ab295210ac94a66afa0b51b446cbeb4ac085c88f1210cd6642fa7a8a515a60956c589605bcc0b9666d9f20c2366e916439be07a8d12ac1a25592231c5a9820508c515a5598218256454a36c0865c65cab16f31a65c63b962b2cdaee19a2a4584b56cd753b507)
(br 144
(k 9 16 0x2fa5a9ea09915a2b22657967c2c2bcb320fb32acf8bbaf28d81a6cd8930eb69cc70c741dab3bc31c14a5f59f41c19214a6ea36cb85a8c595643411b765a50b55f4990c71ab6358956420c598ab021dab66cb70cd0cd62c6488741c6ac655b3156b3ac218e21a36663b5618b374d5a0ea69be0af37c5dcfb0688ed69c312d2912648c0979046dcb346304bbb4ebe98b0cc962224d3ada5a86e8f4868d0763c768438af714b50b71ba8a85bb1a021cb73bc768af2d46e8bb8c720e2bcc918b2ad955841562dcdf1da3ec5f41125a82d57d14acf8789d6e598b66465caf4f56f0bf853d1571cc7023d7d1b5166638d521ae587ca9ecb8a79a332ebb83446fb4683837c336c68d186fb36d598ee38648bcb8618e15a418cb66cdf6ad670ef1be8397705b8ed1f21be3bcc91ba3c5c71a35dd6f16716737cbb95e16e2d4ac85b96715a5bcc90bb9a22dc5bcbb992778b39773c4b90c912e3c4eb584049b8e438eb31c3ac32c5c86319f06e996edb962fa4b8c765c5b8ca99f15665c65c63b86b39be07790ed18439be83a7a0c69de6888d8d51561922acc708741c356868d559cdf09306d5916ace1ace5dd4f53575)
(k 9 16 0x2c231aa483e561644634d68c7991584cd0345cb346cc96d0d88eb664cf8d399f0c11a6e5adac48e18ca9891be838699a318b346cc96eb0a7a1072ac4785f0cbb6218e325db0c918ecf90e5dc4f40ab14a649be19766467c75adebca6a0ef2ce7d8f95859105648708741c758c737c0e5b3e3ac63b2e439773ec9f06cb626543246c8324c732e71af262431c7597758565064b2e192b386357f0da9cb1ba638d90c91b2374375cb25d972eeac8b382b2439ba63ac2a7aea18f4547888a8f167c18d584a4b8e292584838b0b96c59770655070d496abbac2505910a496121c089325611da83b3e6688a9251e21611925251524a3c59f0c506f8f15e47ca9a0873166fa9209106f992638d953432ae3977585910df0df1da83841cdf24aa6831cbe9be3ed4967ccd07da2a18e1e20e2668d967d770d918e6f833452af234476a0eacb0236a14f19b0df1b22cca6b3ec6853c68a9e3d9922cc6f97f29a10e37d9b6acc771c0cd1524399f35e0b56d46c8cd05889319a63b5ea7a82cb81b2cba9e18e31a594cfbb665db316566d770a08b914a5a8d9161179564cd1970b51da16a3346e916cf8be28219a76aee076992374cd0584a0baacf95216f3b46e876ac237cb521d075d51b))))))
(br 160
(br 131
(br 111
(k 7 10 0xd54d4ad0951225c8b115215a2c418645b161225a4638a959cdd05d4cb27c5c84198e64823cc1a12294574345510b12b22950962c424a89690c5a122a452ada619562c62968d820c8f0b932488ad211e2da44c75113316d496757415627a5c8c32cc2e46895d23cbc85c99f66c8f15630c52861952b3846c8718631e2e4888c958d255d4b5)
(br 122
(k 8 10 0x558d52de34d691912f2356b38bcac634e64452c9eb5e0d65599562cc70355a71e4ed16e5585b9a63325e45c9694f4b38b4b165e4b198e2f22e4d3544910ed2ce2dcb69da58c698b76c458ccc8b72cec484f5990bc98b6659d14b316664d318b16eb1ad22ce2945b85b84491eb7816ecc91216e5e4b39925a4c70c90793b452972ba96a2b214a358324d394227c52ab2358574ba9420852944f9923c98e15a0a51ac575130f2509aa16a0672a2508d344c0ec448a894a564792e4d9)
(k 9 14 0x62dab3065a4a89630459b22c65a9aa1a62a417eb19b2338564bb9222c66c8b48911521926c9121592125449105097958cc59b2c885889516e1062ac61b5e2c65dd7918308b16e2ac478b16458b2d56f0a10b52ac5648f0d904995234c674c9754324d12d46caea8d84444996a1928484789309322cd958c172548d50ad0bf354d91c519220c8896ab482d4c907d0b5284b90d90bf2d4d505a92a1b2ac91eaeb3e0a512aac93d0a6aee30cb1aea0b18b12eaac942324890d92ea2ea295090b7b1612a56563545910888c92545a4ba8c92c4b531c2a2568a88899b26a85492a1ab5a45a42dab4a36898c48cb8cbb1644d6d0b3b3262d7752cb50a9044ca1354d903c89549cb789e9132ceb496a16336417246ca904a97246cd596ab486aaa249b1e12a0b38f244cd935418e4a9132ac12a2b53d0ab1aa2a24aa26698b189e967424c68b398957423658455a26b496a5b830ab08ad5a415125489b2a089ad25495d1b2c290a167574b18a596719d1e42ac8da26b496a6485b4bb96a192d882ac9515a2445bcb99832a4bcaa211e16f3162c48f2b42b4d5425353842b25e4c885c9596342855d244ba83245c8648b95d42e4a51fc4d45c8d5245090254ba9920792ac915442b4b18c9424c70cc98d4d4664b098d614374508558a12242cec498d18e2364fba62c60d223c68b3e0c624e558fe06b2ac6198ed3aea31a31c6342dd8b2ac16e9a9c25d4226cb9732ea1a4bc98b27d512a421c6485b8c1a3ecc85c8bb8c3665a70a596735459cc4b324586d5491922e46958958c52c6245dcb72da89a36332024895755c916311b21c23c5b967295992247056d16e30d1b18e23c1c4478b388f664a52a46487784789515a3f8a92e575038b323245d4cca7a0d563411630c8f142b784798b1aab197e59c65cb781aaceae2cf9612c662c1e42e4658ab65d6d52d092d4ed)))
(br 111
(br 179
(k 8 14 0x1b2cc8d5863c619997e455989186cbb5e5a81562946198565d4f3641b2664715af65cd5952ba8ba8ba9aa19f65d85424424cc8c29af60c33e768c90cd864b2ad7b56ba80b52bd8919b32a33ecbaead79854440c7464649a96ad4d5740b5354b0b864343162d4ae8e08639d6c185aa7ac48c193d58599052af61c35ed790cfb86cbaea30627a2b2c1b125d50917533a3845b8ce89705caea5695d38c16e2a54d0b34958b02dcc709738c704548b72e57566414a2dc6497b3162b59d4346a41c7186e1b32ba8e2975674234668ad33e30d9504b99215a5bb5ab0b56b48624ba94a2f66746d4ca8bd90a574d2b120c329e63a4a0c499d5eda736abab5e0c498b21c6198e18929431d753ac69c6a90d088b2a6b58b5ed4d0bdb3a6940ce90abd9b7625990d524a869755a551)
(br 99
(k 9 17 0x1ab3062f62ea52cbd8a567cb1b4e2a233e5eccd98319a7d8ba9693065a85d484b3e30cb4ba62a230c464548c375d8b23c4f427ccd17530a5a4950588b52244a83162590660c58ca88648649f6ba9d630cad0b726a564b31e462cba860cbaa9ab18569d6688584ba99d60cc88574bab06c28598b50a68fb20c6185a9663cb5a04b986868668b12cca51ddc70b519212a2d519043aea255350669665b81863f96606e8b558cb304347f3744b9863b94a18608512cb71da4d4831861514d46b2b410e418c32e4264529630c191209f5d46495a7598b38c664ba8830a562c5d45894d58c5d4264a694a254c32cc790598ab58cc58166ba96a8885d4b53242cca53442a42a45d4b53b404b69d631d62a28c8688eb2a51119f2c62c6418ba9d69a91ed782ea5a47b186d58544ab21abd82b2324344ab1ac61af6db85d5ab0bc98d322d794d58da71632a2c585345350d58d8353c54430c7d99d5d41622ad6331649462d893060b146cce9895c4191335630cd5457906accd24acf82a48f0a96d44449a962b18d58558833ec05c99a888f614b25c8318647a9ebab5e05b4c329ea5aea061b36ba94b46c2eaae96f425850528b910624a5d44947b6acae992162334ae8599528883d45ab125d5590b33161f6434c599b21cb75a597)
(k 9 13 0x24a3ac38e23d9d2f213d2f2718bca4ad796a11e62c2e46aac66c8c59632ea848d798b18b6ad5d0d92e65d444462cc90d92954d13d2262a42f2b19b118b5ec7f0c5af65e4910b8a9e62c9e88888d44cd96bc23ceb54411b5d4a89f62de869733062bd5d179306a88b1951494545890c689a8a9075344b523d756bc46c47823d4b3341da48aba2ba2eaa596f4258507d8b55d43745a8a962419a568c49752e422c65a36434c906e8c91aac49755642c4548b50b532d115a45d4b48c69691a2a885c85a4b538c2d4b4a360ae972a885a9c649416a71a36c58b20b95d431a60cc5aa25a49510916a5a4b123c2c6226255516345a8b689eb12b4a1a4bb2e34e15169c5445a5b766d130630f6579630b4ab24f44185a4ae95118d130a6aba544b49630b91aa8996618b544c6ae65ecc599a2f6575851d62ba6ac66cd595946cb798b5a4fb0b7a1229aae9510c4ab24f4635135a50d71c18b1514357b1515cd1302f2d39062cd630831662362a2d38c6c5bc612a574574848caaa2c88758fb166ba862c5a9c610d544b497520c59a26cd83347d8b371c758668951a75e459ac623638c5c8b495d2a286963166898f62d21b7316212365a758d3d058c852c25999a55b5e1c35745bd8b04184b8b90b346c7b1c613d19ad3956b18156b7a7a5758b05d4b52c67185d56320c59a26d7838c236439f62cc5591218b164b505a92e2b416aac85459b44d894356965cb7)))
(br 141
(br 147
(k 8 15 0x63c2dcb10bb9797142d4b70b3324cd0bf2b2306644acaba1751925285895917e6aa126bcd696911e2dcbc8649a2ba8b484589711e11623ca55d4b10b73065f817ab6ad2585592d40ad24c0dc7b6bc60c2d46a97514a508b311eea8244439852b4458bc8f614a6148f1a4cd38c0cd634bdb3e2f6ba82d4d59831664a8599af2c41522d416ad79855d4951853349363c0e25f8b10d79692eeba9831f42ea2c4c1b1e156e28d62ea5b460c8d066b165d42c57b7148f2941955bd613121a2bc8344b52f6ba8689755dc60c5fad2648c296d2e630ace8bbaf2ac9e22da5cca79852f223c3c45a85dd9d30a5e4664bc8bc99158c38cc96bd75254674bc85c979615590b503491e5c84244288f2ee212c2baa0e2294478d2508b7334ed)
(k 9 16 0x33458b1a2a4334589222d416ac18658b55d5690488b521cbd82b2c68da244634b558c58c58cb49620a15a4b1aeacb92e30a16ab48b48cd91605a92ecd926ed822cb7b365ecb48b4926c58c69750cd1620ab644ba97ed786b5c75a5632dc1975d4b4b3605085647b3ed7566c284224fb16ac1b8e09356cc294d09317634591324d297919b19260cb6b0a2f2a6aea18d35665d6d5a59f049af608f334a695930a60d5d15d16a2c416a438c95656962c04bb2ec1976175644324b12b2558ac8baaba0cb99ad7b2249ac66382d55d04b99278831c25c4396a648aea2222210e5a4c967cc88b72c40ee5d88709f1767682ba638b521cc914d19158cae92616f2f67d96e668254b51b23365ecc29c12da508b497b16e2f6639f60a921c6682845b952365111ab75d9d5d458cae97533e2ea6396905b96d2d45d52505b96a5d4952ec2ac5ec4b8b52643345a8e22dc6594a1b21b2638ae8f125cd1565770e5aea58c5d4444af5a4192b483256972c6914b1cb5d4b4ada14d5d46bd4b3160768e36bd8d58c0e36bc162bc858887285ab5d42ea508cb1cb38d4b02d5753b51365cbd92e0c9332d88d931a38a35eba8ba9a231a89af616d0cbb8258418d704a532eb6aead598b5a41da365a51ab19231a65cd58d9694a10c69976acfb09362d4b5dc1526e8e317517732ea592619a5d4ed1892f66446446e9b511eba9854440a519abb90eac838a444cd6542b22a46c8cd694a50d914d334a596961438c668d91daba8d20acb3eb480529527d90e5e4a6b56ba85a8d952d6d0479c611e5e4a905e5975d4acaa2364d131d4f))
(br 101
(k 8 14 0x2c6438eb15e44c21c44d511af156b180f630d632ba52c87025ac6574a597e0e358d1325da71692a210ea5833e2bcd51c615e2d43f9e24385a4b52126a8e307153daf2f247cf121c38d1325d75058cef2d4548d9445970cf9855d4898585751992c25887197e67c89ad21422bd4b043b3e17e38c5592eb1aee0d59772d46c8a91d6ba8c28758d9186baa1219b30629a584eb33e36579306d5916064ac2534c49e25785ba1204b96a718a904b99278aeab48488bf17b175312b4a9ea895d59c3445286c8b514a59838ca528463c1e23457566d6706a8e3244b38b4a4a159635610d52c238c38d090b30c623c2bcd13c57521c2a45a8b1871aa25a5250eb19915217a649e22ac1165e4b196a3c4e35d4097186d585e4f15cd752d2b097e2d20e32d4548b386ad3530cf15d40b5324479e2929112c527)
(br 91
(k 8 15 0xf51b22bc03646390ab39c2175254f5544122364f55754d0e38ca98559cad5841895bcbdaa21aa30aae8b496a2ee58cd956435e6155d6441734f462cbdb22a8a9a0534cd634b4ac62e662c2c66c89169c58cb98b198b5bd912d2a8a4a05590aca9850cca7ab4ac20f23d94d12666cd598e5a45a4b096f2d422cb489376c6acdb9610a11f6b7aee0c771ccb8b78332cb9a731c5c96f6bde3032e69d991e42d4956bca697717e55ac601eda7534c7047b5eb785a88f19ab09d6ba9de18e5ec5a807d644b3b5e5a9c65a47a86a85e464b5e4242f5692d442427a56ad27080e32d4c95d4669d6b08ae97505e4950bd9522e5995d5af0cd6142ea15a668b523ceb0890c2ab2ae9c688827a48aa2364334ed09e85e447b5e5a5752d4e349527)
(k 9 15 0x1752c62a2575670335272d2cc8939671da84831c849675b4a78cb9670b38e32d4d16bc65c93ad2ba831d512d258cc7a9a6a8b496f0b125c3225e4a6ac65a4644c594f544c70baaa2b38bc85e4f15d46c83b46cb220f125466a9ea88ba85296d3c42c4699753d56949d25031da554431ce31b20d321c5d45d55d2a2639de19a34cba8ba951332768d90bdaea544eb49d111751510479865ec57ace6a838d8d0a1176ba9110ac98f6342d447d855d46442a5751b22f260c38c9a8ed5d41da36591545af4943342c65a866b0a768d90cd0cd1a22a5750cd544eb4448f49dcf0d91632ba0bc98b1e46898e38d5132458c2c6638e321aa894a1da03db3ec78cd17b31aac869a96788ac94b2de84829ea890931c1662847b2d44246c8509632d4e319aac859863956768718d94d5770971b216a29e4183bccd664d919ca515107b38d3503357b18e339dad78bc82b2424ed2f2668da1593bc4d4ac9892f27890931c0cba96509ea4d4779b2c2aea09709112e364a563d4d3540d9634d308f1792a4718f51af2ee344f15d41e21ea3d8cb91ebaa960f12a40ed635915e43646343d8e3322dc8c68d95e5750f131aa68789755dd630788ef6346c86898e528ba86c9069a8b39750d22e4ed09a86c94a788488c498d2ea549793b458c6198b3bc670e196325c3652714f1deba9892f2638d932436431ab1a7a644a5a6a3db5e535514941f659c508b331c1de59d5d2d408b38c75a4e668718ed1ba3ad510ed1de364758458d316619a2a2334d51b23ac868c6f181792ea4b8c7544ef1d6e58152a88cd091574ed2ac670638664bab0a9399a0c2979334a8a4e0c699ac2aba768d9062c8754431a9e825c20cc72d46caea1523654d58cef1752a23645d4cd0c6033454aea544bf49d9b3ac8f445a7))))))
(br 164
(br 141
(br 91
(k 7 12 0x598fb09130412a2fa48b4e5355d0d90d903148b12e24d5d2d4ef2fc2ba424e31f616a2fc6685a90e5e5572f6324574bd96a5bd8b0c69152345a8d9abab19de04a90e7d8c51632cc2545797b2c63b9beac80e3b363b9972bc599be0c72ae65db32f635e16acb8655af1975b4c291a0c965c5e4cb8cab5ed3abab19de908bc8648b50b519aae9c216a2d23642543e816495314b51ec5980ee1fd9b2ccd337d13)
(br 182
(k 7 10 0x439de38cbf0b4a0e89810e70aae41d4b07198e1c2ab852ce11665e5076cc38c31cef20e55c31a60849cd55a437cd90459be10a304fb485c52943141aab4921302368a79823556914b42490b4a14b41c41c60a422de17941dab090b6676d975a4b55f41133555d18317e52d150628d337cc144431431cd5055ca1354c496a0b531cdf15d24e31ce307c96a354528df36559)
(br 104
(k 7 13 0x5f8bb1922d4ef1c20a5234dd025515152648c506f8fe2a423cef3ec1261be4a8a56bcad96a24260cdd31c0a52d4df1c22fa2959f2265582d4e124c14a6f844cb5384b30b197d2d45f91ed78528609aa1928a8324beb3e31a325630932fa8996ace8294c91aa09367cae96abca0e16a374574b10574e32d55917e93824e674bc8d623ce3058b0656434a5f4c694a2fa48a42778b198b06bc6b18aa59210bc96a89b4e1812faa59210b544d9737c97)
(br 234
(k 9 15 0x1970bf16a9385a8939972ae66865d570b541d4b226708ab8cd05a94212262a42778fb041c599a91b2a591338452cbd9f616a31c1825fa4e71b8a0b52fc16ace96530a16acc9de0608dd18e2d58b04892716a6a94271a9e0675713347196a31431412e628b36ac33a62597234dd08f1662d4628908854846c96922c5a8e31666eb8a6f8cf8242e2b326e86f8e31de639f6528c194f1573ec908334a11a60b569c9718e316212cf85ab06939c6047a96ab84a8a916a83852d571c42ba58823d092ba06d2ec4796a66a4e18138acf8424aeaae2d467d0752cc191670814a84b3e14a16a6297e1162de55cb51f6668568d5484ef11318e30244d070b3083a9660c9518a4586e852c909ba242d392e0fe314c70334b32d46ea0e529bebe86f8be86f8b5634cd17b2de16aaba2a17f2facb98b1892fa6382d4aeb4e3125f4c5b2e6f823ce155d4b06f92e898cb8628224dd16acb9be49d834443065ccc4ac65f4bd889ad20cd3842d4ef57458c5f4a8a260692546287d0658fa43b2e06bd5119ab18873163598e09f156cea0e6f85a94b02acdf1fc698ef31cfb32418e2ba30a84a4e7182851518a2d44545aaae05a98e55cc505ab3a66a1253c132624c50244ab31cd51922d55d3bc6ac32c62b1a18a6390737d59)
(k 8 11 0x1920fa6e9be25c1ba2b2e3864b2e3f8c50a118a2b4529de638bd8f91aa1922fc5d9de08d334a58bb3855707797e1c2698ae8294cb37cc90588fa284dd41c302708a517905897e2850938d27090862d6f14aab9f619a3165e50915e2844bb2e3165ec5a59f49c324608648a1334c753ce305f9525641625589331c21ca78ab97e2fa548a114a639f666853cbd9a60b13ec5298e6a83343e90a0c753c7d94a314c93bc296be8a59130c715e2ec8554419753c7dad25482babe9a552d091572ba3ec4246a87dac2be8ae98d4442aea8981324cd38415abc8dd0e362c3742425286ea222426492ecb85984f9922ac6ea0e16618a7d8be8a93742a4c90ab294c737c69)))))
(br 106
(br 171
(k 9 16 0x66420d772d42d4df0c508b3342cc45a42544ed0bb99a5ec608c4ac67d86286f90632d090cc8389824258d2a20a13042d48aa7a52d6d1092a225c60a3e6181e44599a364116619792d416acc8c7316b1862d9d1735f5090bc98b4846c95117931a1bebea12e283b4b51f61da19a7db32425770dd3d417e768df1f660969142694fb232109224beba60c16cc2f869ac649d7b196142244699c2366182c5830469b3e0b53858b21c2d4658e136a62c7aac641870858ccc8b52ba778284c116a76ab28f85eced2c60b53b47da7a0534d35ed8b24e58c5aab25b91f028c29191422d460837d191c234c2d5632c42c630515068c9f34cb18dd615590c69690c321c31a488cd384d30b19991822c96a9e85f4bcb4e0d32c6778c49da5a82d4be8b134cdd4843a6212ed876b16439b305a8e114247872d9921234c7716661a96cb8ae8d32c63042ba7697e16a3ec34d5d1826682ba668c13b4316609eaac8768fb16a9e830cd30cb17b34c5dc5b96a374ed484bb00e2cf9591e4b50dd48422abbac627a2fd510e10a537d090bf04b96a6f8f5304d1)
(br 131
(k 8 14 0x19a182898304ed2846f82babe8c319abcb3214ab18c11c4664478d113d1161163451116eb180875f54b34509384182c69090336b794b1c45b90e3355d3b4574b78bc9692ba2f2908f208f5a4b78b497b2ba3cb3208b18e24db358cef2d43442c65bcc3163574a104599a0f20f2cc9632d5791090cd1822858d050871182c684c8c10f2da8ad2da438c357426422d6f29616eb1a125a9da5f80932dabc8bfaba3c8cf96f19a4796a5ec2c6599be1220955645baf67a8a593d05aafa16a9e8b119ad68438ab13d2dc4f44a926cb86695d1b2899c26982fab496233e2954b10916245461834c70a124546ad511ad9d15147c5a4a8921284dd)
(k 9 16 0x23c18290afa2422d4ed0b5356ac8908488b510e8a85ed136bcb70a51193042dcbeaa258cc70304ed2ba2dc574a8afad782dcb51ba8a8ae8d9615970b51ab09096ab18cb0b498aa7b322d2574a59215f452cd58ae86ca965ec5a9862ba0913154b53c2d49086186f97956437ca79794d51535eb1b4e2423bc1c669c499a62fcbe8ced5aba0f50c5142908cea5819c498af665631591da5f5791eaae9630629eaa587797d484975dc316b49510cd15e06f96a5ddab2f6acaba0e116a69ccd2d20f22843bcc48d3aee5aab21be9eac6045b4eb18df484b714b2c65ec30c598934542dd6913d2422f68a8528b75a5c705ab565a4a5aee0ab62c2ac2a23da96a7816e5587b6bd630a515d2c6ac986d3858c908e28ed52cac9560ab53cc514f34c70a962b2b1b5a1265647693e1091b2b19510d92a2a5a6acc8ad8618ef29eb495d06f9861f6a798b2eea5afa63afe2ba5442a25a49f2f669822d6f0b72eeb18c1ad20872c458d8305b8b1aeed397f5655d2d465c544cb14b2ee30658cc75fc52c52d1519f296ae95169d4f0b10e107091ee7b060b5575590e30b50b569c5b9da66a4e0c52445a82c487344528698dd16a2d2296ae963062a96a892ecb858cb116a16a418b30d12ac5298e22a2faa88b50bdaba4545aab244cb496e6fa222d20d345431a6f8d958c44d5d17b356b496e0cd31c5a49094a2ddb305dc5b9a68a86947904b9c63bca15745ec3346cb4e1ba6fac6aca9a0848b537d4b14b14f1be4892154469c65835abf97d6ad692debb8a6866909384484669da121664484d30cd544ef09aaa25f4424668b5182d49be6383448f05a91ec58b315121216a5a4cd385271512d24843bccd16f2f61be1137357b1e4b4a2a1224246096906f9828cb1a038af68a96924e484b52dd61)))
(br 113
(k 8 12 0x384648a50c1aca654dd21551073d2723c2c4598ad15d6152718e47b4e5fccd0cd05bb1634a47aba2946885a46353cc10bf863b4ea7a2a182162334d18c12d468a4e478c91512fe14f324c116e1092a2454b714f16e6091ec58fb166b0858c25cc15dc19ab18d3182638b753458c43852cbd8c615924452956c585885a8ad162488a523c16aac9135e415eae860b1216a2942d5791590b52c662d4b23c97166cb82d58d05a92a8a8b192e0915ec5a8438b569c2cd975745ec5984b8ad62d3d08312a294cb82d5892babca265b85685a87b0b316acd8fe212304668b496a8c8d1884b364f4b731cdf)
(br 99
(k 9 16 0x324628629da0cd1ab21c6484259b3666ad213bcb706cac60a53bc7695d1b28486c8b534c624b18d316a3647aa7a1de0b33b4c91b234c3b47796a908618768dd1ead38a89092244f4a58cd2940d78d623ced4846693d49c484a58cd364ad0c30ae96e02c48f3d4b196a629d61a611e294b5192768d9305570508cd32412119a574c91b2b187a9a62bcb7062ab216e6d4b09d6364c15340d367ca8aae2ba3445a4aea964f43145a99a708c495d060aba5448a8a519a15e58cb52845688a9a275858c3c99a16aae8568b318a2946eaa276869858d7f60c57452ab24f4ef4442de60ca88a8b16e38b1951306a7862d5d0dd16a61afe0ae8ed3345b95171c57416aac986bfb0212e2a2a797f0c512a2d55d3440dd5453516e152083334ad324d91690ad18a2a4dd1112b28c8325592425b8849111da3242b23b45b84a992d58ab2bab199a0956249a88f0b0b0652d810c9345517742425a5611812d2a68618d92ba1865743d4aeaae1356ad611e59906192a2b27a8a907d2dc17d1ec5b8fa1a40d2478833acc5304162264c526a84824252c61b365ec4458b061ac22ccc5b06d7864ad2a8b521ab0b70dd5445ab160b72ac668dd16ab19660489ba2d4b304c96a5488f30ca537c0e15dc3b4792a2304ab2c624237c5e4ed0ed1de162265a914acc8624e10ed1be52ac60992842c4b184788914a669de2c676a120ad3b4c12d410624cef1da37c19a768df0cd14a77b32142608768c18cd49d5108512a20c3b47a90a254508cd20c5ab662945d85446f176c1852c669c237c7b0b716a2849358cc9023cb53845f45b9591861662fa2dc8f2d4f534c2a258cc30b0b3e294a8a961865646c8a88544ed1bea59590df152668a51ad9d0669862d4a114b19a5651f37507)
(br 85
(k 9 15 0x5f4c12c611ecb8488cc9511512bd3d095484b71210c596323d4b17d17d23d9718b1592427d96ebf8a8969115076a9644d5106596312a6f8b495d3bd976642fc2bcb18c116a2ba12a57963564df2d25b8334e105b99a2d4b19da93a221be13d37d630ac8a537c57419a564df58cb769c5ed775343b41ac479be3bc06fa2abd96f2d2c59210df2bc8996e0ef48460d692debb832c5b909385275842d25759f0df52cbd86f8635792ba3bc2d4609ea37cd37845ec618df24ea88694908df69c1bebd99f675090df1422ba698d797b5442ba68c84921182e986f98d68cae9a6484a88938c329684b5e0ed2fc564899a65457969c26a2dc848c174c1866f8ae8df1862dcd30d4aca65cbdaa21da84b5e2e668cbd8b55e5b107785689537cd317b5441c23b45b05f9da5ec70af237d096756f03459f37c16a5986f921374d30ef17b3b46faa216a3346e8669be48509584334ae8b496a0c333489b4a1a552d09084879116e286888b304ae8334be9595ec14aacada619be0cd179634214aeb3e3f8324c12123357b066aba52cb53b42d42645eda70c12fa245890b52cdc105d8790b51922dcd30b7a264f490982d385a5132964845ec5ba7ad88a897d16ec4b5e0d344c265215e4f503596a2fc66d773060909af2d48f33a1624857967cef66507)
(br 176
(k 7 10 0xcd0cd3b45a430a66aae7d855c5b99a8c8aba0e21c909de37c41c30cb32424596a0ab98a2b4df02a4cd242ab9da12716e5a8568b7334e134c2a42b4e101b4ed2fcd12fc618df1662dc5699a12149c5f95716e19a2dc8d315510b705f234b518a15a669de1952d42b54b17d16e669c20ad2fc2ae4385ba425a9da1526fa120932d462ab24d55716e0cd55c16ab795721ced0ed484a68a59510b518a1d630cc5ab216a334ed26aab90737cc1)
(k 9 15 0x2d4698a59512f6296bf92e0df52cb495d0df1d64b8b70e10cd1822d4ed49d11070a9635e7057b33e14b2f667cd317e33e24260844c619be67d990c09da3bd092d5a706f98214b2f66986f9825ab12838614c31d627ad78cf92112118d305e112119a30551024c6196a384d306355d2d4c17cc4f42d52133e8484f49090979c2ba6992ae9b1618b2f6758cf97b6640c6b96cf98b574d30ad1be2ba32e2d4c13ad0952c18d3d4c10eb4243acc58d31ea2d2424b54f4424698212e2b2e62c65cc13ac574f552c35e698c10bcba284b3ed9aae07c96aac97d14a2b262c316599f630c67cc595917d2b27596a33e5645b4c334c212ac8c48849a35658b0d79a33165fa4e5b82d4d90ed2fc3395115d30a17e0eb2fc9096ae2a1224e6995a0ae9a67a85a834c46986cf89a9593162948737c68cbd890b160f534c5db3e2da344c33b44647d8bf14b27c26a624bea7a0bf66cd1ab252cb53acc155c0cd96369c63466aca30ced2fc2dc8999f18622630c5baf62fa2dd6519b186709a61993027697d26a715a3336715a32b660d9d0ed2fac487697b39656c345d369c3b49a912cf8768b688330469a261ea0b7424c19c219f186849833b52719735e38410622c61b4e60c2f2d3983183635b131276ac65aa0e22a0fb1da37ccd22a20e55cb566417e768cd5441da37ccd15a3145a82a45a9da3182fd27226cd9a61631d65a8e11621592c65a9a22ae33ed399aae849da52c62c67687d8d337cc14456f)))))))
(br 154
(br 168
(br 117
(k 6 9 0x1e4ad0ad0ad1e4609c664843897064a4e5f8f132c37c37d753245fb4e0f12f2324cb49c3045e4bf1f65bac20bd5e431cc90ad17a7da2217e1e2325a32f60cb3c57310d182182c5ab22fa1522f65f4ad3ec2a4f14f557)
(br 91
(k 7 12 0x17321c6c88395712622a488ab5ccae92a1be55c791b2ac8b98b98d93845ccc5a1a3162bc6faf69e8ae8634b91822a4489be365131570cbaae2b63bc6f98e43837cab90a05531cc10df0b955c790c721d590df44cc905cc56aae0fed590e5ec3e5590c70449aaed855ce158c5798b4f4fb02a4609da3bd8d021c5cb9624ced55c48858cef364bf)
(k 9 18 0x122c68d969c9718b0c32c6bf98e1b15d4091374c30c08a56bccbac6639be0f15cc254609860f935ebd8568bb18d65d6312515a3058b4f4354608c5a2aacaae175354888ba8929754f4244bf69c364488bab02294cb0d7ae668cc5aae938608df07a8ef284569a60c960c618708ef1863758b31c2fc5ecd3091374d541c37c9287db1a29637c478d886a862a4a44460b1a364bd8c684f5135ecdf69c9708f0192d79795d54f69c58cbd9b30b1b2e5ed4f37cc703245f8d9494364c169c24c364bf23c17ed79969385c8c10649beb986a860b16ac808737c84b5e698dd1633167da7aab831ced2f21be2f26042cd6f2442e6edaae438768e11ba938ae82acc13b46fa26839061ba3ec648c68f91ba325750f11be3ec64a4a10e58c1e33e6d79cb52d7f27ab18488a91923651337c49437c47afea59590dd5d4788fe14b32244d7f2442b244d7f2ea6ca9e1e23e46e8c9175354296a7a222963c49ea4a2ea6346c90d37d9725c23c2c64398b17d2ea5654f69c0f26a86e87907d88f6d4d49aa4954b27abf814a3c8c952c565150ba9b2296549ba6f98e1861a95cc870634ba9727cab20c706a8b91e458c70887186479a61da5f85c8d5199304f16bc31630c8f3e431cdd4f5570324718dd032d8d2aed79e2ba98321c10d6bd570c1a4a58414292869cb9166d68608d923daf3c46ea7a076a4a4458d1b22445d46c8c31221756346c89169c8f1a30be9e2b99963162e662cf11f2ab97e9386487697e0a13d4569a61a62a42ba30cd314b2a45daf61a630470852ced2a58d0699666bcce87a8e11bac592237cab06f8f51c2698bf070a4e1be89906478698df1821a68483053d0bf565570619a63757b0a58a10ef564d31ba2fc913543d408562c6b3243d46ea7a07695a1c23b55d62d4b31d0775415d3c47c8d91571b25faea03ecae98ebf9aa186ab818e5ed5d3d5075651f)))
(br 158
(k 8 11 0xf12f693830452aea6f8638bd1e29288f5bc6f8a13162ea284ed0ad0a12d4e141c30416a5ca2a1913bc364304b50d516a698dd37c2a4fb665110b1972cea0ecc8a937c1ba6f97f3640e7972c696f494f112716e1da374a90df3641a349cf164435e6f8f133a65db10df68d991b260aea11a3046c8a94557105a91537c45484a0e19d58c58d0949431a1becc9b21422d44c8284c1185664ed1f67886a8c14546741b25b8df434638f1425575641863743ac5d96aba8d4860b320993c435278b8a1e260aeaab834c2d46eb326f86f8dd1f6ba88388398618e3745b9beb783ecca8dd5d55745561)
(br 165
(k 9 13 0x5a8c71b2d38718f11b21b2bb8bb8d90c88e32844792ed799617732c1973c50969c0cb98e3657569d594941b26583046c90622a5d46cadad3a222b2644be9753321e2364f50c6ab25c43b46c8e311ee08355a762c9707a963354332d2963444c718d32e362634cc8c95dc7047d98eb6afe16a564ae871b0216d304aea220e36bc3225695d3ec3ac3ac6196d2d48f5d431e6454f0bf9916bc58d9d634d581b364575302d786c9090eb2c4ce8c1965106a78c31d6bab5e478c098acb92e2ea18d564b1afe2ea53c2b2b1afe2ea7585757f6bc11e314c1615a71912da0c1615252fe0a78c3366c8b5e322c283e88f3ad7565cc737c62c32ed49b35d4ae8674b91e2354fb72cc59775b462c574bbada8886359f2ee11e3c43c5a33ac08f6359f2eeb697f5c417262c20cb68eb23c5d46094ac68758c31990d53c4ce982c68ccb161c561476c758c372d755b438aba909332bfb2e0c11bec69770c362d6f5645b462ceb0c290631630d6d1d6b785a85f46c8b565d5d1af1d65dc6bcbb952365751250f51b2569a61a637c768d798b3acc131c0ed5d484b2e3163acb69821757546e56d494f160557037cb6aea54817221d9f2266f82ac5c8c76341562e5755c41421f4b6956c09da6083b469b020aa2b57505d4551752b4cfb22418c68156cf88737c33acc9dac0ada5a8284649821a933222cb505588b3525c8c0992699c20508ab564c13d42cc5a8cc8489663245c8644b9192b6b3e6faba0c098a2845695616d67cc591e05595a3159f37c1990b562dd514255862d712e4ed42507)
(br 171
(k 9 14 0x1111f2d9b1e58d6d16d078ae6d9ae2c6961047ac2464b88b095d62c68dcb17130d6f06499962c16a6a8ad05ab3a609111730cc98e3c486b66c0ada2e6332332b18788849aab98f618d22a6a90d1e23ac31ae59775b5b35c43323c48aadeb0962086b82d18609be1772d4fb2ba36637c6486cd8d2ded895d05c9be3c5a3464182664cab2e69c32eb6b665bc37c758848eb72c6cc1ba43b96cb810e65821ccb18660b5e0c121c598ed72c1af744caa4ab79e2b9b0205bd77182d18f632e5dd7f5c45ec21a3c461b2a0d56742fd0d0ccb3e16a3c59523da35bc6c4674d49996cc3ac66577352d1acab0aea1772d461437e2e4ed1f6cc9e20b50509e231cc13b581030d8568d7505dda32e6cc82dd990d2b6a60b16ae8604b50df2ba6c86595d3c43665a9a330cd1b965ab8a364aeaea0c2996788d958c08732c5b98b3ac3c4e298b615090b51422e46a830c50b0a78982cb8c587158b32eb98b99772f63d8cc99734a32eb987159934ac5b962e60f96658b2f661ade3165845d4c58c131c1f62d4df2e43ec22c488a13745a9aa8a8355150f10868f114243b2e1752e46a8f12edcb1091823c46a90d1071a32ec528d61e21da5d97ed98499091be3ec6181828c9aa434254d48304ed186424a13c5a306a8c16d46fcf121ab1b0a0b535430cf121a0f130c6e4d98b758c8f0848df6cc39630dbf366b198ebf83b48b0f12847c82ba424c70d31b25c86ca1ae596e41c2845a9090a50f12edd50d19091f6e596e2ee665a93558b63559)
(k 8 14 0xdf2fe63838c778d944412e7197d1ba5ec2846e98e12e6c9aa3560c95e4970b131c0ad1f44bb2e419beba88998305a8d965c614c75d433ed381727cb560e334ed58d965c63aea0bf69c63afebc8928c68305af65cc2865cc131d755c563071b6205a9be3aacfb5eba8ba9914945fcba814238cd517918a6fadad38b183c4649be1627191f2d46caea2ea306c8a4acbb5e4b837c32220c4a9be19758da76bd751911915d5250df1622557f31c5e46a492ab2332ba8baaf6bbaba22219f5d4424c18f96452517558435616a635a35d4494b085788711e18678aea588c697533258cb097e658c68cf8bf5c4889592c20870ac9792d4a515b31a5e5ad38c6b45e4bb3b4634ad8a53c57569d27)))))
(br 158
(br 131
(k 9 18 0x1b24242e4ed18e0cd38419a3044257d0b929419a664a52b58b37c212cf82a5510ad4258b05ca12b69da558334478b90c2b4e64458d7518514a5d50967c304cc85097219a544848c29752a23496d23d573b419a6a9de5f85c84691e0d90f2c8a220795a41fcb9152be8b88be8d55a4849c23322e224cba88f63c1632ea61ad211a1c42ab32be9ea0c7156355692e217d31c66484956ce836444b323225850923cef199175182b88baa127685d4c497d55c2fab896919f5f431cb7b22b188723daf0694c7b46cf8664bab3ed986385a5b3171664d558d9d0591631fc1725a563156469be1720cc9696bcb96cc6745cb1e0f2304b183c9debe9ea0d95c4be96917d424e10312cc9122e57505bc8f2cecca12769061da38431c224709aa18e63c19963c591da6a858ca9212be91ee086085a57d2127081b247982664f51893b58b05a4c12ea6f8e11dab3ada0634d89b2b896921270858d751892c2849da18e0b7b225a56310e479de5b96a0d90478ab5a4ad1711692fac89420a91728a8b89b2ca8a8824d8b2e424c2ac63afa5088f049972b698616a61456a12708bd9752b25f421c83152152b686a8ab0d910647b5e0b53545582acad1aa3e8644be9325648f09e16a16a6a84391e41b3a778156264c109936591060aeab2805d2cd7d16e5585c49905b932c48c48be906316b6ad2478c797d2e4b5062d6d23c2e46388f1564a82ac478c71744982d48712627942619ea06191e5581bc8f0ab03cada5d48f106be95a08b07d10e1692426345d2b247adac59722da0ad62cab0951622422d4991566a8b92ccdf34c2124f8930a913234c18c5d8a542410a4c8a9544ab0992c60b51e44c8896642b44c8a5544d504992a16a334848d32a255869844b326a8b218621cc58c72a216a31c5d5513b45ec2ec5a8d932eba8cb8bb545950831262b50959c3b41b46689130c2fa6190931c2b2244d316a3b4d5284dd)
(br 147
(k 9 16 0x3c46e9a21861e268b460b5264c4b2a1a22ec559af17e16a5b8638b51894848f3b41a32d48f05491e2ec3c58f1741ea5a96e33e5ec1c64787197e375a329437467c2d478af66555b0d29824846e85c8993c5853b4cb0b496a1752d23d85d4b51754248f38c2d2ba9e232a68c31a5a4b51c20d16645a9692b27891e0f116ad797d2b2d39aa0849e2b48788c103ac8f176ba96a0f12d46ea12be95932c2d25a8868c4975345090849692d4e11f23acb75841d6868689e21da344d516e21a6581727a96a374186294498b53545b9660b52e424c689e21a230cbe8a51263b4d50dd2b46b6bc16e768dd05cced3164f8d13c45a4b505a8f624c3c45cc908d92dc5696aca85b8ad0c49822d493176768638f14246f37ed78be1c23d42b4509591752fa614c59892b25b8b78c4b16b69da175624b09690f51592d2609d65a85b44c9862d468868d591da5f4cb175024cd163d611095a428559304f123c0d123ceb1ba1996bc485851891425c833a62d7d544ac83ac316d2926d7b12189484d29756150d1752da5f44841824faa2c58624434c5b32909596148f3b4564b480f2618d1355c50ac9da424689827897eab8b781221962dc7c8955a4c123c598a88c70d5634b483356505b9823359123cd31750c7b121a2c8a12564097164b717232d692d4e30655a731632cc8aa27682dc5cad23641422ccb706cb1254431e5f56d0b51b25bad2479a67a869c2e48f5c417523d911752e63b5a754417569c1a2d9aaec7ac25f45f55b05cae2c285f45f8b318f32dc30b1054895174be86c8a924c6923d693c525)
(br 119
(k 9 16 0x17b4244445b4beaaeb1855ceb0cb8c7664be86a97d55d695d43542b45498e106186b6aae698664a8aae21c5d57d1751a26a82faabad2929e20c71062e55706aad21691b22a5751691e48496e5a85a8588c31a22d4d53c41511a42a4d149436484843906698b702ea3228892558c9769c1a2be8b196935458d1131c5a406cb22baa225a492ac62d20c8aea5c5112d2b18f217d58cb48d9ac28496e1b35a43ad6131216e468b49893d5572d48f6bc5a48a8b086a88d1eaab9111e408d23d571694950906399f5a45845f4f555d75047ade10924ad392e1112b25a48f31c222558c71690b2564d50bfb32424bab4ec895917f5a4664ac9692ea4391e5b85f56955d630b18d155cbf1991b208765c830b198ebf86a8ac91e2fa11e568d520d5734c0bd25d7516955c2c44391e2ae31c5a8d13545c466cd9ad2544b184c8952125c4d1494f1674444b18d504959729ab1951090b3e2c6cb84459f1d6294b1b6eba98e04caea4848488895929ab198ed386dd752d21aa31c872de2de03cac22f47b31ceb16915102aca966575444564b4a4a5342de88815663b5eba94d69d632dc2542f4689062942fa548548acac6664b116a2dc8f1e20b530c5a461ac66a8478d5047b366384a8a505492a2b4544cc99a478f13ac22419a544be91e56829479354c37140c334c30c75a121595f56323c8d55cfb)
(br 111
(br 90
(k 9 13 0x2fe5d4ac8bab665cc1526cd991b22ce65d7552c0b75d5710c156563047b1225c1e46098e054ae2564c716eb185d4c712e9087a8cb84685b982868608be8a95d48f3ad5772c6242225859104b8b75c4d9664624b180cbb1e5ca4ab1ae20be982abac2c68b897d0b2a965f45b8b39655ed890b3b1e12e2dd7b2deb08b08b71651995f45b98216e69aae9081a2dc999584294768b75c415e5298f1da5f5890769a92246c8439a61893447196e608449a916e0896645c9a95c4346be9251c659c5bb127a858cbe9b365c19958d971a25f4c71a61123641123659958cb7645756bc16ec89610beb2e2dd8915918616e25da72ce2e4638c3305991a6bd8c496155c17d6451109555d6345438c638abada2ea55c2358920c30cc485c92e434b38bf85cb2e23c4b84796332eb684b8b18e110e478c588765c8355d8f0619626244b8b39252342da588d305d24a5c8162d897555cb38f27a8235670c5b122c55718e60afa0af0c166469b1218ebf83559d1991f660830da30d521ad99a61c162cbe90d58d5756425c868435912b425c568951621e4e32dd69)
(k 9 16 0x30c62c58c6b6bc152424424ad18d1b2b194a5f48f05b44a94a4448f65c0c369c544ccb165982a23c9661527685494ad783e8c49752a259b2e6387a8cd0710d12a4c133e0d625ccf95e12a1daea8529751dab6986b3825cb912a182544b48ad0a9172898fa2f65bc908e39a336662d6943459823cc1041b16434b90b93162c62da6191e434971660d518b2e47d1632cc21cb7a1a5bb2e06b25459859b2e16610e564cb8b362cb908309716e5684696686859843856986b688323d5734c15aa890906b15a2a45298e18e344418a555ccb8244365630bab3e58ca931cb306c9512ea6186595e15e242544549964b82a25690e2d25ec122a8b2a11a8495e718ba848aa26a8b490918b5445a4439092a25497531d673742a45d4b495a14a6a82b46895e868d19630c8ac6156d195a62435573018925551244d5095305ad0ab1820ad5a4bd9aa52863495095454ba9211632ea4388d2fa62d512de5d42125d4ab5ec254b988d634908254af316c4b5e688b7824a624baae6c69692ac244b49aacb96e1692542dcad0c195e21c544b496e718ba9aa1730d15ecaf16e55ace0b998b2ea5a59715a344b718b2c6598234d104b2c65985448711a568c123c116214b48792542b2b1975332588ad166304d555c156528588ad05d5911a4a533456410ecc9632b214a84afa6880f262d992c6598c10254cd1e511066b8a31658c439ba12a294c15f4a90255631ec21c2958b72c30468b121062acb497b31614a31658d691751e5912b4b731cfb))
(br 122
(k 7 10 0x3043164f982b495118914247982354ed0d52b26388f172142b6982619a60acaa25a4d53742ea34cb70b49a66086597216e1d63b4c10eb56416ec48768be96ecca4218220c34c6c96e3ad6923cb51512da6a43322d4b15a406096261ad23444cafa09916a345a3564f1)
(br 70
(k 7 12 0x698b51260b517e5b9593ac31630c5a8eb5fcbd9da19b3357b54484b1619a2d484986768a89c203197e768b705a8bf21cc13ad6f0cd2120b53ec61909304212569c20c5b7230d2119a5842d4498c31d6849dabe80cb5448497e2d4ed2e42d2b19510b50bd8955658530442458c6597d04b9722cc935a41523457f2e65a551494f10fb05a909304689e2109624b09510c4a42c29da1512d2ea8b49852145a5a502b509584ac9a51895a4b53ad0d)
(k 9 14 0x3b5512d256438434a5d5cb12e624ed0a92121752c2d197b1a3624b99f67596e334588a51527d8b90cc9152ea7d8d11e419a768335993127d85c9a6d28ac875aa2508624b314a6ea221b21da5b8e10ed0ed27cbd8e134cd531a65c639d6332b986eb1234a34acc82cd993342cc5caa2768d90c4a2a688624e13ec508971a66cc5a85cac67686248f0a8b125cc614c4973254fb0c48cd9a35d4b9a1a5f9d65b821234cb1ad232e345513c5250d92d23320ccb96cb9a64383aaac8f222c16ab69a6384c30d92d21e2acac66ac260528beaea5683c89934c5498e0cd25412a5486c95130cd32127084782a45b8854243348f2fc10e548548cd5d42a5510508bf2f43965ec8f2e66696e152424a881ecb731cb48cc9511a23848f2b4fb3ac2846e96101f63c952225993340bab66654a96bd5102b4c2b725486e8508d33164c88962416e1ba428cd615994840a12fcb71950dd5d4ad424ed033ec78874248517d30a5a46682ecfb1da345751691a2a885ec992d213eb69a66a8b4827d7f2e6a8909494f171417e17e16e5a98b21c3442d456a1214a5945a9f6be85f4ad12a2d56107d9526385f4b4a1216e5a85a9690955f44984a8bf11e5b9f6869d62ca1f62fc14a5958b2e4638a8a1a625a5027cb2b1631658c6591e14a584cc909434bf03a95208f2a44c97e11e24cad3ed7d087052a12be83a8a52e46a852842aa2869421892c2ba9212d4ed0d98beb16c78549091aa4944a8c309519630cb116ab486a9251a225412a344a929a4caa20ed1321da2647d90a255850c2942254689aa2d5593c4c1)))))))
(br 166
(br 171
(k 9 16 0x17566c485a36242c6c486cd75544634ba9630ba8d366d7b0c527d595fc13e58ccd97b56490b0a069af6ac83ac619b368ccfaeabc830d4b2b2484302bb8c334c6357506c819a8c9863ad5156408f3ac294c368d755e460416e8f9795d45d4d35b4b1b4e2f218d5a45098918d6a41f6c09a6a58cd2a22ba119304604d3634365790fb0d398634ecd9eaa8ab22ca5452162c2e65dcb1aea24c62c5d5790f554490b660df1b2ba8f52a21ea3ecc163c5e4c2af627c792321f64646e9212941ba574f52ec304d10bc9bee183ed751a65e415d5d469b36544bc90e0b691e50837c7aaea2323ecc1294c32c6d38c6837db30f52ba6193e2241b3744dcb1a2babc9515ed8b564d50c0a965d42fc699635a418b2858518505eca1614c13ec3055d1a2ac80873ac6a94234466aeabc8bf865af21865e45ecd1565513c415d1c218a4958152c0f16d55d5658d1595442ba70877a42375650c49f6654ae8634d167c3ec9295d5657306a58b31e69d812422961f6acb1ac284856524a3456d0575b31b75dcef1853c43bc708cd1b35dd9f0c79956cc6199f5d57946c364ae8f10f12f20c137c7890e0b7152344bf1513c4eb5d45759f1514850d)
(br 131
(k 9 14 0x2ec6683f9c23bc36a2b4cd0a5324324529ba14a324d137c264c90c9544489ea3e4668dd0b491319a2265baba30ce101e4cd1baac8ad1926f9a60a91be384619a604789537d8d0cd5a41c2548df45437d210688cd3846f8ef186a8956b085582855d14a2dc1422155d0a8aba4a8cd38431660d631b5316a89de16315262cad37cc904a95911e24c7d1c205089310aaea960c33162e824d5d324628bd564f534c126698d118b2c630cdf374c70568cd2fc6988d19219563cdd0d31b20478a1126619a63458f16e1a22ba428254d12a46c8cd324e106c8b15644385648f3345a4bc85a52567cae8d12fc0d949466b3e1252ea574951262f23d98e649de0568a923c5888705ec4896662ab2698a50a915a09098a458c3294559ba0314bc95a294549964f8668a52acc937d1b0384d32dc6e8df0d32ea242778bc9c22f2528b76cc3342dc498e134c244295213758f06199a0c35ec2844a88f2f6c89a61420a134cd93d46e86e84c82cc792ac2ccb134cdf564d5)
(br 179
(k 9 16 0xb4878878b66ba8c8864478af2d59890334e31b23c5791a94841b238c78af2485ab312bab4e1e22f20bf35431ee18bb3c5ab5a410a354f1484cb0d596121ab4831cfb52c0358d9674c59915fc3558d0559593366390d316c48488d9312ca9a218634e32ceb1aa385790eb0ad18e18e68afe1225b9f6a882dcd9056464982639d6aea3e0528aca1abda424543342ca649594346aaba1aa18a3256121ab486354b0718d921a354355ad0c721a364d16443443c863a3215e64ab2ae86a8dd1922c4d51662a45b87908316630cc762c15e1aa3c85bb5a668a9584125324a9435690a515a2d2574c91693742dc528529ba324c71aa90b5605598b3ec6aa423163ec70cc586298e635831610951f6294d521ad5ad20579a2ac9690b718938c3165b8ab15a63a320ad38c638254b76b4c9574484ae8b48c598e355ab088a323ed8d52cc1189152464b485ec465ab5e4c4b5a0b714a5a4c90c9232668c138c191484bc9690a9254c90a93750d1aaba830c5794a16e2ac21a628d50b72b4790ab10d1aa31c796b40af10ec496e0c73146aab2689f61a20b315a2ada71b31aab08598ab15ac58d68c8638d51592ac1c62ac9110d1a22ad212bc354ad15215a1066a8870b331c1063c8c7434a537462c694c583acad156d68a531c25425c689132b4558a538cc9544df)
(br 187
(k 8 12 0xeb2d28696105658d1b2b195d35436e67da71b733eda8658196acafeda82ac4bafe24a3ed9169d630484acb4e299a6078a4a3459f07d97624c334548d92dc43b6e1212a4242ae9a610e294f125c2ea5745752119a6482aca510e10e9083d99a7d98e8d9de36a6a4ac9b30ab29521312d38cb2d20f14846585e4d698e25c68b16bf8634c4ab2d3aba031d5912ec5afeb4b562c2bd81f6acb1a5e419ad48635b35658b3122f262438d596ac2f2382c896d6cc5e4c89ad12162ddb062ca532a6e86a58b31aac9ad6ad691651910d92846eb52dbb1a2b2c286a4689f614ad786dda9654704365591b575d896ac6446dcd789376cd5ab6ba8908d2ab25a409375e031592d2585b31b56adad0dd44c2c2d69137540c11b23c5b5316c49610c11e2365913457b46d4f)
(br 99
(br 211
(k 9 14 0x2cc5d48d9510cd2964842a48c8f12425886e94b2424c986e28cf963037d51644cd179232ba8478478d60dd37cb352c604d4a42d982eaa78a919c0fe599be242779561755e4485891a62ea2eaa8a325b82c6c886455d53ccd1632f209514a8c8a13ac68c87066b22a7aea0dd2cc41858c4aafe55a96888b195d181454181645631793028d857462dad152294df544cd0a119f0cd0f2214eb5e47d8d595135e1636b4528ee027c6b5e4eb5fcdf0fb1420789c6335ab0cd33e615b35e4c4a9eba83d8548156b198b5457f37d4b0ba95a3c42a45b8a519a544df0fb31677a42648b18a50d58d6d9b165d464563186079132598970792c4242544dd192528eee388f15d24208f3ac618ab3041828c8c31baba8598ab1d623261aa231a1563c8559922ea6eac6bf8bd95d15b5d421c55a360d16dc30d7b5440f15fcc8b1ab19de0ef2ba438c30ae9062ac4396e0c31a27a81a2ba92a2ea528c53acc147c6ac312345ab5fc56cd598d0e8b56bc8c6b465fd7553d59)
(k 9 19 0x1a36ccb18d198373c52c6687d94a30652c609925657f0ba9a23ecb70544a5175445e30acad2544758484ac975306daac6bf8c18acaf60bc95664b3e33660c870345913256346cef0f11a60c95ecb18d69593226256907b15624d215fc0cd3bc708648dd67c68af658d1b53c19158c61b5e2b25d42eaacb6a16d564c30c93ad7f0c91ba30c52819a648d655a9e6f8435753165ec6ac6cd631ab14f24a3664445a4a53eca795d215630b714aa8b226683248caba0d16454f5d43ec1895a4aeb565d54f18d0c3156b18cdaa277ab20ab3bd210fb32a17570cd5aba18a624ba96353d835fc66c0cd654acaa258caeafe2c65758316ee78625750e3564c88359a21c63759f0484bd94a5587b10e3025ecba8c58439f6c199277a360c13124c8c68244d1574604ae97530618a5d5511e5590a50951aa334b710d14a62cc55a40b3484a51752c614a20c68aa2ac8294488992ccc50b32a4dd0ac98236aba870c354b08f2d59755a4564316ac8f25d468aa28c862d1b182097152358434ad66c3345886d4fb1156748692a3db5609f334ba8e360c17512a2957f6d4b08bd88a8a9344c08a562d51324df71c3ec498565a318b3063ec8f73c0d125458aba3847d96e18b6b42adc31d61d64c8ae9151b22b252d5118268823c3d98b3acfb5fc1d62f6d999f5d462d5116e15123c558931c31262f6645753ad7f0d10d31f6c585a58b33e43a367786156306eab20eb70cb18a560c46c68d752f60fb2dd6364460cbdac20eab560cd2b2d5af6d98ab0b19a270d8362dc70ae859ad2c597510d3525d5830e10bd96362cb76b4306c89790b362c439a20b1b0a5e4c596638ca56bc2ba5a45e4c8aea5451923c574b48374b30c69a534452956a881526e96621a2b2da8f60b32dc2cce12ad630324970ad27c6b046464b6a588a915d2dc7b3ad7f37dd7))
(k 9 15 0x8d8bab3e2ba162368d917eb19210a89e20ad5752121c3c4eb0c30a56bc2425282a563634234548d15448f0d51c615a479110ab0952c55934c2c66c8ba91114a364acaa20c5afe5d551484dd0344c1634ae855862c8f2a456aa28c8c58568a50ba95a8a8c138c3166157b2421135ec908a56bd1b0d9242869926f86c4c68d5b3ebc86adc331abf8e08d90a91e23657921a22a1e24547f159364285216ccadaea35e62c4846c836478aea4858f0d924264b12b1a9e0d9354b090d08d9f62f61aa2ad630bf2425ed1b79c38cb08b197b5448d92e7782ea609c60d56ad691732fe5d5510558214e31564a8fa3144850d32458c564bd8255912b255b160aeb225a42bcc5af6ac8254529822157538c5d49096919131612a2957b242428429212c426430aac91a5a42b26a89511ac8b1a8d8608d5a42869f66f8c5858cd9163484ef04b9c6759892b218271848afeac9aab192106092a38c569d63360eed5846c6ab22b190e0bda263d88a8c138c10e908d9434c90ae9823551909090609116616690a2658c77035486af6899635fcd305741e5515657b03546492a365590b312a66ac6484ab37da70912d23640b49f6669aa7782fcd92425ed1b21a0d92d22bc439132426a80f689b5e21c10e58cbd9f63ba360b492a484fb0ad182698ab434df6dcb7))))))
(br 131
(br 118
(k 8 13 0x21cc906f956324c105f8ab304314a94242cc5f8648b921247cab334048adad686e1755b5132d5610c29252ac628c709310a22cc511a558629851aa2e48d942c6850aea1663162e4bf05d48b46ca1060b162ee8d86751b182cf95666811a5ecab0d29566299a0c52ac6a98284ab21a52ea548cd0c48a92840608d6d29a25592218b2ac2adcb1721be8d86086e9bec4b1a0688ad31255b16bd85596703246b1222a4c48358ad344ab62c24d6331d510cd3222b2644a116a0c611a314a11be0ac916508b333418b2c63fb220f2b8822d97226c496a5c82cc609423166246256d2d51b04989913e0f241b322365b441b121262ccc931c4242f8d39753321eabf8b39976d465cc0b0a1822ccb3adabb8b388b16a3343d45c8488e217cc10644c134466aa219a2446fa12c5812233982335132ad5d)
(k 9 17 0xd50ceafab88ce9520c92ac5996302fa22cdd675152a4d10b91921545a5890c91526882ce2a57d0933144781c443afa324d12d5095842fe614c0b5216a36431c5ab121b22d444c5a9aa2e56962c30a41b3218e18e5586a8b90b4b16354ad34c2c6665af1692c65c4c08d1332c58cc9897042b445b225aa221660ab424cd06a8459a92e47908b66462468a36322605632d41f42d4c294211516a559852cc569a6be80d16a4931665a85a8cd1a20cd1fd770cb9a6cf9560792c65a9721a92543524a96d2c65a98e64aba1720d22e45691e0cd2e46a8908cd1aa09112a66b225ed592fa598564cd0668fe528304a506914a2b40fe47972668484b915a4789512269869856a122a42b44a966254568a5544848d26685f55104694a849a21bb1655862cab045883156a894a0ad1561522958b5457d0b118e0cd62cab564dd1891725a4152699755843226656305cb223459f0b31563458b5740a912ab4a4a18b10ed597509946d610d30ab62c5d4c5a2658d5d5f42c65c858d252cc46ccb1565296a08999662c9f16707b10662c9f2e413e254b3906638584b514a59c0fa568448a51fc0fe2ba3895a3442a23e8cd0dc6b62cab324df06c9a231605c8ad166182c4b16b29755440d98c1356be8c95958b11119243ac2060b0ac5ab26f8325690c9156608ba96519717d23d692d45642b45a91e6ca4a7c82ac64aa2564ba8c11b2156056956364a55440c4a423058b2ac2cc5c9a6ac9be0d35f4b517506c96a34d810d315614234cd95641925f4d3163047b16699b21aa0b562cbe9a660ad20b9364304950c595668aa292824cc11c21825588a8790ab132609a60c15a423c99175175174499725a82e4d903058b37cab04a84ab3623cb31261912f6c584783e88f31da72841be264b90792f6628508851326095669ab22c608524c1fccf956698d9182085182498c085d28405a9261bcc11562b45448534c9531cc9574f5))
(br 171
(br 176
(k 9 16 0xad5a4494618eb0b537c950df4840f162ccfb1a4840ad67d6f1b7595090cfafa614ea8cf98b6351b0f1b16594d49b366411e6a5a318f76d757645bc3b4cf8be16f67c8703846f9b322d0962c1bab296f23e61b861252b42ca848758dd1daba92531a5483b56518a9087d97524a0791a634952254568b137c8f0b298d38476a3666832d750cd162929e21995d44583848f424b56043341e2438c319a598788cd2c45b4cf8ccb163acb50c5a4a332424e108b1961e2599da37dc31a30f130c5d4eb3666641923b56f1991e246d8d67c494634b2b32424634cca36c5bb20c29f6424cd1d62d4928664ba96618e4a8c537c32c25466a4a78b021756e4be8bf1922ea788b53445905a4669be3c48f05a8a919a6f8f16042e4da8b28b532c634688b298d2b2479becc892965424316604fb18d0cd3ec849c211e1f64958d3c46345996d3b468a364686345a8d517231863b0208d634ba9a218d62c3b85a97531c62c63cc58c96bc8716d30cdf06190e0d130cc58302d7b1a43b1e324f106890e1a230c1f2335592fa4391e0c96a4c73acc1)
(br 172
(k 9 15 0x2124f8b53545f4f90bab2e7548fad21ea8a85f48f0bab6a314c73ac1f66d42cd996357706946091e7c9092ba4557d33224a1257057d34a31266c1066f8f11d6d9abab4b2e1690c71aad28b4aba60a3e0d32362f4ccad20d52fd771d308d9992d59b047bae68ce1986d2ade2d218e23c65c479be354d30ec8d11f2d18da8d99b517ebe86a99a1d65dda95745dd993045751b6358b06096a3140f518accb1a1d662d6f5a4316b7862cb518ac69f245408f1e2608b7aea7586658d2361a3316ccadeb486a8305712ea484ed24abb91529432c6a8609755bc8ab860912fc72c8f0f518a0d572d991775d43c51b634d106aa2a24a1a5372e1b463466cc37dc366434ae18dfb32aead20d32126659f0d50fb5d4608e999d2126659f21c23c598928d5224314598629be4f85d4df1aa1f66096a6181a2478c537c18a638f1304eb72d975b43540cb3b4a11a71aa19678aea1aa848e187899972d9f06f8f11da1252ba695d334c84b36c58f28715c334ec58fb30c18a638cb0cb3c4eb65c3c419762ca11da10e5ecc59e26085d48498b21c0b3332cbb4e19a3049f196619aa8f85d4f10d32ea31cdf0cd1160df186ed9775d430c0cd74d8b65cd33543b46f8fb037da714ad498e1da1424647d9866a8508fb18612a5ed5d3c4c10ce8cfba662ced1a73ed1b63585)
(k 9 15 0x166cba3630c3b47d97d5dc3d432e8d9da38a5f4d28cbb32332638cd8c323cdf62c18b32465c6648f5f4df05ab2e332324c73b56d06d58f62c62d7d0ed46c0d934d8b30a6383251b065d852febe81f630c59b0acfade043982f0832e5cb0a84b166f86a831cc92fa699753d42cc24c294b331e8d97d16d2fa09f67cc5b0ab78439b30609266cd8b18f2da32cc365cf15a5251812fa3b423c0c5305a92ea639d60c70b346d8d5dc18e36a3d4f1304315091892f60b536a494c10dab3234cc719736a8db02d79150b28d1664c4aee1a9384758f11970b3384d28eb6cc0c71e2ee98965c1be3049298e0cd70492972b29921c23ad110b2b526cccf82c4649be3c5c11c23acd4b66cbafab4b1608f2d40936a4c12ea6386488899963412531c7899218b1c26aa22cbad25dc62464a2ab6867cf102658d3c5810eb1c2624ccb2e1a962cd399933e0d3b16c499965d7d078a3e0d798e2e58b0f51c2bb8eb5940f12fae5b3e1261062cd9b62c31cc597d3ad973241c359478831650bb669c62cf133e5f59762446c304f1604ed6155d)))
(br 111
(br 179
(k 9 13 0x332b09750d99825d55d2a2638352cbaba62ccd9c61c318eba89297529ec68119192ba98e928908d9b1e6354f5d475b6630c43b021722a509585651890cf94f624ab1b3645752fe6242ea718c76051105ab3212e718ab0b517f1e43acc131cc95742ad892ba5757f664ba9a72c2d48cb98d31c6c8c35d43326aaf6a78b08ceaf65c42f66385c8c72f63ada72c2bab66a8b5e1812d4908ba85f4769822a5256342ac664ba8ba921302d598d17530263476982b082d4c698216a2a5751b292aca0ab1b56245ecc6ac2b282a455b1a36475aeaa89f20c0b227681813257517d192c4b2eae831c55b322fa18b70ccb992ae810a64b32063992cc98d33419acc8324cd604c698232284ac20d960469cb0b1a92acac28314c92fa0c15f4c586aa12366baa4a02d5db5f4186edaeab082faae9aa2fa65c5297292b5622217d70cc586a8c76ad252ea1ab5f435654999445616340eb6fd7f3121256744458d62cba82a455a223256154569)
(br 99
(k 9 12 0x58cb08c30a515231468aa2b1afe1992ea7da9e17568ca898b0c12ea5457f3ac1d662d8132262d5d1812ea768a56345745859915d2c229e8c8a95d432410e68a3260aca152344528558b34641527691137420c20c7d0d1302358a5325516bc1f6374ba838c629828cab25bc2326091b595850c90c946c232c0989060a322a57530a0f616a618ab0c920d69494cd1062accc8d9444791252945599a2d5630b31862d25a8599b2ba8ce86158d3026098172cb4871982335754640eb5fcc4b3258c25c27c83304c556419a5985a51b2d4648598889692d45d42b2ba99a7d82ac7d0953ecc91fc6acba823cb51664198b1562cc954440fa608cd32519062569352be82d44f9825fc92963564c55743745fd690a90fa62c559921722ac598558b31d654a221523144794a33a06eb16888c96bc3166cd99152b49b21cb3acd79b304188f6bc0dd754a915a20cfb53d75545971970b29d524a182664eab3acbad217169c34a6b5512bac48b4a4ad789288c9755740c5305195658508f18b1ab306635a92ea30daf5842a257455966316294544ba88f564c31592a25a4544a915d2d270ac62ea11e0b512abaa32ac8ba8a5544eb5fdd7)
(k 9 17 0x6181a6ae96219a34cb938c418a885c8b15642e4588a944408d896be860a222c646ca55941725f4c5a2246d5d0bab8258cc5ab25a85c9a6478d88ceb9611162c30c8d8a915acead22ba109594a89694945a430c54aa21923555d5d5af1f453c1b15a5db37eb195d0beabae98574b496a1a72faae97216a2c4d50aeba68d8f605d57d23c5c8cfa363d88d9161d614a2d82c56914a459c6c18d380c6569922945c82944b2bce319f16a6a869a3616a5a4ba8624ba9692e46991b76c4248d8d367c2eabe8b53ac8f72cfb05aaea22c3b4c10c59813b5b12fa060b16be99d564222d797d57416372d7f29ed5862c615f723c1814958b1250b1a226cd5d6441d6e18ba909332d9ac2d78ba8d791e5f4c28c298a17d634d2b16a7aca2fe1aa584c5053d6517f3d58b3e4758a78c69b162c758362634419da30264b1630c7594f7ccbd8a798b2f6d98bf842b1a0ab1522e58d244354d91d6b1b5ea885b59b1512d27182ba318b52e42ace362415d60ce346c1625a85a4d5163316189494b91b4c59095942e4758c3152a8b1e2e85489504a8d234551090aca5a94a17d5a45c84aaa23ac2d43045a92aaea220b50f51752c6419722e8849621696258b0eb6755923c62c2b23ad9d2bae583ad9d5a4644b48928928e34455d0694b2b6267583092b4e6758118d1b25a475aeaa8b5e3e812a345590831a2a88b4aba6a8575852d205758b6256930a4182b2bf9895a56d2e430a3255d0dd19232d512d22bab68d146cc565c97)))
(br 143
(k 7 10 0x2fa3b414a6198b2c6a8815e7a96331d590d39da5f43d459b4e11e5fcd331d592ce0af34eed9b30d930c08f31da753d510758758579e243b2e2a2b3996ba8192758ed0499c2166769aa6386145a9e21815fced1921822d43ad090c29e2a7996109614d559d61)
(br 179
(k 7 10 0xc78639c609718ea884b8e118f3c5613545d462d5133e8885d4f519f3c525031d5109718eb09aa1ad7530a3c47ca4a0c738c664559c28887692118e6ad6135431d110a89da0ab544c49e2928ce1510e1356b09aa1893d5251eda70c4863c25cd92f6d78c499115a65d69545751690d92d2a89894941e26a8dd18a18954463c76b1a2ead58d21da2d45790616a2bc3c46717d25cd1584cb)
(k 9 14 0x3057538c788608b523c1862bd7531260daf17d16d495a703b4beb0aae8788ba9f662d510dd0a53c4356294fb2bd6905d5c154438476aba0f60fb142575892ea49b96348b484455d3ed6d46c5b4be87197d10e3152517d0e323c574a88a91421c647b5eba87a8e30589c63d48f0d511e62afe1652eaa88192b48b572cc59c612116aae8314d2afe5d5513b51b1512ea3641561824958d244908314b532c1f42a46098634a508c3156908ee2b4b6a422ac5a8d60c52d4cb46ced08f0d90c55fcd506c8b5624ac8312d7aeaa8a4a7a860aa22d4ac96d15d31a1823255162c2c4528ba9092d48f18c6581a2608564d12da5a91e559c6d392e0609aa3c52522212e0c13d5251ec2e4156c68c59ab5a4d28b498b3d41da62a4218a3d9aa1e212625d8b18a92afe19249469c38c78afa5083b4b91aa629960ab199714ed05288734a325694945c4cc8d31e216d1a25a8d31fc64838da52423247895e0cbb125086aca1316324e325d5d0b696a09772ce31b262c1a2579f6356156d3829521624c55651b5dc5841865f469b4692824ce34441ab62d610a89da0a51acf14943b4708ab4442b23256124a3d8788a8870ac26a8ac8c29ea3c5250a10509c6384834448f69c3ec628484ab0f623c358bbb163ecd505594a0ba7a8931631ea478ed17762c62a4a1512da156ae9c21a52ea479c60f67da22bf85f4568a90d13247b14a34c16a5086b19723c31623d512c23e8b13845441ac61b161867d82da908ee30a0cd485771acc53b40b565c7f0cb88f16a3f86b0872ee6989632e16a14a508cd7042d2cb9776bc5758b24ce346cc7)))))))))))))
(br 136
(br 147
(br 154
(k 9 14 0x2ae608ae9812f29c9c616a7585a8ae9810ad14223d6d21c578b68dd294e50609390f62baab88f38c504648b53ac374b5a0e1ecb5b2a1c6c0847ada15a374a505a91e75847855966489cacf86e8b90aeaae718479d62ba1c61225ac529aaab8558d514a16d3549c90e8384897616c8714a2d4156488a5354304f915d5048f3942722ba609c64e4aeb2a0feb69810c0b665ad57394282634ab8b5394a51720c12b45e4528458b51f215aa091e7290d3ad912fc1ba6c8b51c60b51f2479d62b48f1425ac2fa9c9812d4b6853d8116d5ac9105695d282479d616a504a539416a9c85046ea727185a8a78b52ba609d610e2bc2cc9117e374508aa2bcbb14a6044e56b394b105a9ba11e18e5b9c617d4e46c86c8b51794e5652ee7082f29c96e544a795d11e7592ac185a83246eb322f67286e8b50b530472b0217d5e4ccabaa787598d19d1a753d650b59ba3145698d3e55100b95dcad664b195d3643ac71aa2a0a263024e410a5e8c10fa17a374a50bda9e30a5b54144c4345e8dd604e305c823daf1f4ceafa2f2ae81927184b9723e838c5ca82bc97a17e29e29e5a982869d62ee354a08c08821aa528898d51f418a2f25e8dd5b42f46e94a1652826596b2ee44c7d2042ec5056f0a52ac504d55cc53c5ad393025e55d39575)
(br 156
(br 134
(k 8 15 0x8f4fcbc8196ad96721c604be92a56452aee2ba29411eac8a5624b102ce498cb5dcc69720931065c8204d518114a5657732c873b46c8bb8be95d2c460c2c45c89556c23d4f5d42dc65ace33a1cabe97531a63cbd995564eb0ab9820b92d42d5790a916a32a9f97d1825d44596a6a90e768d90bcb2a0b146c658bb8419625a85dcc8af2ab90e728c68ba9792bacd8654be9753b415a9fababb8c59731a52f2cd93e16a1e418b2d5951592daae90e0f2214528ad5e4b13acbf0634ab9aaae8564b52ae72818d13e5a85ad9155cbf21ced34c53c29ebe95116b5d427c29e5892ac08578b50cb2ae2d4e55642c472ada4380b355cd31626a8e51772d47d0638ab9cab68b5294dd)
(k 9 14 0x6d12243caf1913160912d25bace5b4d30568568796d44aace2e6ac9c22ce2fcba82fc83b0659d411751592ce5d4d30912da2ce6595e3165ccda99d0c716a2ac2d6da9aab386d4c716a2ce6aab270aba6e85f97d1832826e85f455b3e3ac37455ab20dd2947596228253cb5828456a827c8a08d365487083856cbca3643b3e5dcab8d90a09c67597eb685b42fd5938c5ccceb3e1c611e5ab061e760d910d5aeeb6b2a16a2c4ce8ce96d5dc6eab2438c897b1592d4af06845992aca85a99d19133ab18cf9992ee59ab23e85f4b50d52fab385a97d564e1574e50913745c90f1412d58b2f22824784786a88f21c304254b52e4bf17311eac8544c70b9189694be9b52d45f4559ca1a5564d559c294608d31ca177694ae8e51e4394be8d523c60d8b0e51aab390e19f2aec58c191e59da518a1720f24f9415e4bf04f8a08dd294871831cb6358f0ce8c514a2e5ab08dbce5dd83695595b416a478dd0b51762ad0717b16a1d65e46296e20e1d62d5cf23cbf0ce96d12a2ee31c7916ad286958b3ca5b45ec29454832c972e5995dc664a898ea08638cb374beaceb285a85a98a282ce8ce95b0e3172342d298f0a0af26946eb325f5671e40cc94a5c9762f62e42e4294e33ada52fc644ce8674bb3742d4a0af214a3745a8bb8b518e5cb4a0a531c6e8b558c9511b0fa16a33e5f91e2d663cbeace0c72d431d650b90c76bd415e4875d4ed))
(br 160
(br 118
(k 8 13 0x17917204899f5e45bd596943358d3942cec4831ce1ab260c66b0a34e32c66b3a635510d497e59c2ee5f8b90bf18330a6448f634cd0d4ae60cd67583031ca96a41526a59d62d67545651630bf1426985645c9428d872d9130606597ecf9911a7565a52c60b59421f2c59792fc11e5f8ac94266b1a72ada0ce98519d255592d4cc830acc96d1c650b822555939453cb382d4a579410ec68eb5b42ac5a8254508b5644b997231a31d6d58ca90a1332332b18559f219d2fc5cc8d942ac8322614b691ee0819ca111ed79672e4cd0b509523631c71ab25b45c817231d9967c2e463ae617b16a5085a9728d99abcaea0b6922c4833a5ecc29a723c5b99aa4834a4892a22659c11e62c9f0ab594cd664b90558bd2445a8b698504896ace91e0c899921c68cc8ac6e08b6b4a12a1aa488b5674a10675c3332c1860da56ad675655d)
(k 9 15 0xd391e17b2dc2c4cb0f231647ace2f62dd830cb18930a594bb9a689824565185564479492d2668654950d50cb166e18bd8cb0cb21cb1a26489750ea8d8ace44c25459c872c62cd5d244324244245a715a19925448a367c969334334b496a0c1967316a892a6441ec8d99a5b4d9594dd031628591306438564cb19a60cc8b4ab78d596f2d60f931e5096708db5660cb367cbc90f1793ad750548d92ccbc82cccd16b2fc312599795d41aa1aa489422c55906c979714364d5644470e58a52d6ac82d65eaf223cbf32d8d02926245996ac18d0985312b392206cb225f83759116a62583191332ba8c4919332b3b2a17e232ba9832ce162c8ada0912fc588488b521c5b4b999130a1d61e4588615a709132c5a90ee094218546c719911733226a824465ada5ccbd2cc36ac19ab59d590e311e2ac5985988f5ecc88498bb15623da72f6508b996d322599675640c291ecfb4ea499aae8bc86356d1ba574bf1990c591e7c97933417e32a744d4b5e4785b9072cc1956bd8d5858306e95d2dad8ace054b82cc8599673743828caba5e439a5e4f915266aeab29ca18358c2fd6931a1592f4568295752a42b4634b497523c3d99a718cf9751751852eaa78ba9b1644cd0438245591b2d2ade2de43cd8aeab6858832d6d306644bf05497967c2a5913358d39525))
(k 9 15 0x668ab2ccb382558905e5b131ac497746c2ac2045597e2f2362c48cd23d6f3945c832ceb1ba31a8d85e58d1793ada716b066c993acbf1ba34a62417e728b9152c69da8682fc32a5f8ab59da51673756505090a354648c29ba0ac9225e4a101aaac8cd2158d2fc244dd3b41ba10d59cacb1a3f8c48478bf0b2a26d8ade185564d5244254b38dd364e50cd88693e594bf19275abaa8831a668bf10d17ec48232c6ace334d50254ab1aa2c49105a92a64486b0223266aba0870fa3350d0ba8cd162ca8588cd3558d584e50b38c69651aa5faa276a4a08b1a61aa0a55e49f29ecc99a19f0dd2245645f99668831a508ab2242ac5298d32ced29e7296918d2a21a52fa5f8634d1464166c697d2d416a6aaee7285a97d0a7aa26e8d28c6afa1a26e868a3239e03e9aace8dd236d88b097d236c696a72b06b280ab23c8944c669590669165f8d10508508fa669130bb1a20c695a2851b11e2dc58cd144cb53846845d8d127e17617e8d90760c6542843e9aa3345aab26e86a82b4d5156348348912c4079354bb27e66833ab78bb2842ee5ecbeb1a5988d8e35e42f668cbeb121c55e458b3630a6a91eac82b42847d6345a8488d197d6347585faf619f346be96ac48719652b4598b10568de508cd2fc634b7a322d5b10bd8f215631a47a32196156354e128446c6a96acea262f60fa5e4b51aa2ccb2b4a0695eca79421226e9190912d5b10c68cd1bab29770cd0910fa564b53559d0a79420b11aa508b32d422411ed898d33e438719668c8489bac4b06728157334a12fc384b505bb160c12fc594c496a47817e71aee6242b25a957354a121c2d42d5130cc9420b52846eb3aacac61ca1ca2ee594cd5f42ca478ab18e384b55e4ed57549))))
(br 137
(br 131
(k 9 15 0x16d2b54905599a0ad2ca558df3954d0b315a2d47685a8dd504ac83846c8d95946a8b29c22c5911825a86f9a62ea364dd4f4a6ac60a096a334dd18213d26a5a8d13844d40c12d53d2e416a304830b526a599aa19a304334d3041a7a5a91e6f8282558a10b93122eea09812d575055b32534156cca92668c13b40b52fa674d511e56855ada31a5a42ac6fafa08f1665e59f5854d0be835447b3e20cb55e423c2ccd537d353954b141199172172a09492d42e416acca926685a9821a60d534cb305257d23c5244885099a654d52d44f4106504b54d413d284d519a699726f816a9a8cd52c3344f4b51bab184f4b51ba2926685646ca7a1222d549354d33840a1354beaf20b2b1655a9a16a312be8244b517e087284d33541c25945ab325f4b7956a49caae86e83b4bf056aba5d8835bc1ca16f2fabd85957b1fced2fc334568568c5594d3282478165574cd152708bc8c4aba72819cb78628e519a3fb6207f1224f96508515a2a4609f2152a0b1a769560df4d41a52ea50a96504ed2e551)
(br 179
(k 8 12 0x3b4df5946bcd999b316aeaa20cd8b15e4d30bc99a8c82dc4b8c50e518a589a6cd9beb48b08608cd1ca1cab28b138d4b0e321a21a3d88c8c95955153419acc81be32c559daa79775d41be86ad21c62ea62ced0cd534352768851653350d5442ca588cd0912e45a82e4b519a8685a8b705b9222e4d33555d5043945745d469c698dd594ed06fb12594594dd4355118b19a16a2ac2ba6a9be6e8ba8674b505aab2558cd0b29222d4b9574ed0ae96937c1692dcb53ad0d5041da478b71c218d3341ba76aa21a6374e55841a65dca0ad23ad0d5353f)
(br 187
(k 7 11 0x334b32c216939436448846ccd3b5415941cabc8b93161ca3742d4e13542b2ce859b62488cd3b4334509ca8daba19a19d564ed4340c53845d4334bcb1a7686e8d32f272a360689ca2dd6905b97e75a1aa68534cb0d7ababd8cc9751b23b4718bf8cb3554b086a821915ed4d46d4f)
(k 9 14 0xc14d4a489a94d175505a10eb05ca6a6c8b5322b2ac62da1ba5b4be95b4d416a478c55954b0be8c51dab28d921a0bd4d458ced21a75aa20c12eaa69410b12ca5045941da548b55044b0608b54345c860afa31ac60c51350a12fac896aba85f49116a728172b296a6c8244bea9a4d49e982a5832c6286c8eb1dae29520a93b45050d2e42446c982a89be0b5504364a8aca122a6855a7a0e56345a8d94353f15d16a1ca3b5790e50e534a5f49a9220ae9aa72ad21065a9424342445990d0434932d4530e50ed2e42d4729aa1412d460a1a6581baae90d38472815d244dd5445a9da8da7e0b1354106578b1394768768374374af172ae93d62c5905c96a16a588c089ab2216a3955d5942542e49f3547d0ba9da083634b68dd4d43553d0589ba16a304ed1ca0418fa5a8e51226aaba508ae94126a5a8c91ba3d8e31690609429e8508b9504d30b528265a1a6f86c8e50ab4343945313d172434cb1652ba060b1a2ba48aa276a360ed2e4868530ae95638c2e471a6a4357f07d18a07d3ac768c52e43b47283d9ba71996149394868ed46d4f0c52a24f4189544b2a96504ed028549296728609da718ae82da50a92728284690a92daa09da8d89e9351692ba2d541434df25d9709e8b90589412d45fa1a758634b505e4b535486aba708428508d52442a4668434b28c67597e19a1852ea62da7545411412b22ea609812d4ae8668910aea925a82d48690a19a244434b56354165ced0ed069b021dabaa9a524334282768cd0e34f59116d27a534c158c3046c90d0a0aea5a816a364d54f42d4a0a1acba7e0a096543466a9ab480428f662a3638d4d02a466af6244d33b49a85481727090a698cd1b28683d876b123149a982a881727690d19aa08428cd03e883354668a11664d49134c1aa5049a93d284b504186a90d106509352d416a9e9a609116a768cd0cd4354165d5d37cb7))))
(br 112
(br 158
(k 9 14 0x18d434b7a7e19aa882dc635611729f96a1aa15727cb281121e49caba4891519a364d534d6d0294579ba488d90b79614fcb502e4af2d5150eb16f4fc5784fcbe96a375891ec34c9f82d4d355c8385798e4f82ae4559f34c0b367d5d2de4e42842d4b5a2a19f59d3916736a614b563459cdd5753f06eabaa890e059ace2dcb509116a6f95e6aab216a22a334528b505aaba6aace2bacb865c8716e0b2abacb8aead68383358d0b52d69c85a85a8ad26a4f89caca16b1165985a89121cd55755734c0956549a93e34a5addf33635427cc48d51072846eabaa882b8b70a58dd16ecb9570a89156945a8508b51baaeacec482cd431be55c9f0272624b5122cb95704e55d2d56721cd54fd8b05ab0a0fb2845aa920cd5c45c4b52da2dc5c4c2b226c83457d2da9c81566cb224e42ae2dcd3b2a5c4c2ab28a9510cb85a8ab126d396e16a6386c9492b283aba0b72d47d85a86146396a3749157432ea597d05758b2e65a97d31c0da2d4ad2e63166855d3753959563)
(br 165
(br 187
(k 8 14 0x1ba34d390af1da344e50b69ba5f4c68ad0d129eb48e51790d518e6e8698dd16acc8d31de638b923676a72b2837469ccd59431cb50a116a728b905a8fa16a688668b54fcd51b2ae86e82d58d2fabc85f4b50af18e6e9a216a2e43756d2fa3161722d5975755945434c3b4ae8579a2638c88bc8fb6a432216631d796bd5705490e77a36a686e8122364b6afecc87288396a5746caf206718ecc8e517d2ba32caf53c7db2e0d4afa574b515a15d2d46e98e15a71b0218e2d4a78fb29535)
(k 9 15 0x15d07b1be9a8a796d4541a6574e522ac486f83345a8fa16a2cce55742d4698e54542865a8af0b69066fa6a6a8758b50b546c3acc6a86143196a7b5e14f2bc5a8d30dd46491020cb91969a8659ca3b4669beb280c4b8a6fad27283456d16d53d150559da1bec586fadab2862ca7acaa882ad893945a9152cac58d51512ca3554f2daae8156c5acaa6ace16616a47816a2e48b05a8b95e48f11b65db317c22ac48e79a934669d650cb88f20c598668478ef5946a916d98d18ed0728d522a598b496aaeb36c58729d60cd2dab282cc4b0ae9156242a42b4e519ab28d524d8b07295a758ce16a3345696d29a3462cac5aba2ba16a9a91b16534c8a823cb507b2cce565c5744d59906ab1a2f2ae9ca5343b42cc5a8b934c72b02d790eab8b08699721aa498bc96129a4d43442e4ed5b4172b285c8d55b4870b0b36355596cc156a685a86e9169a8624e51a6355591990790ab14a2b4599ca34d9b11562434cd55b59f0a69ca1da19a628b50635392d53527c5742da5748b1a22d5156242d4598ad09c96a4784e4575992d46997215d34c6f8728df2543b4728b50e516aae8f22d2544bc99a55aca1662b40fa3c9991ca5a9aac582945aa2a0b523c5caca16d2cabc8d116a2caa482d4569a216acbaba6aac683834c8a96a534534c5062a9a2d4ae99a0ccaba5a9ba0b51ac29a2d46b314ed05ab8a2a27681ba3b49511b2a22bccd6954d1972da34452a2acd83755d15d0b5565156243b46686f90e3ac5782a246c699da2ba46cdd66c2a237dbf151575670ed0cd1baae83c9a2a6b160574b53751953c1bf60d8b2dab18254c895d1de314b529a04a8a51ad390cc9632d55d0a1aba46d4f37432e59d5116a0dd1564a8a916a0b51ac794e4ed605651510b3a9e345150df16d465350d133659d5d354c7))
(br 172
(k 9 14 0x30a2cc2cc5a9baae89fa2a43422a3744188a8811ba59aba4359b06e9155748682d46eaba14311e5a8df454868d655867d5d191604b18ae8e521acb8a483eca5102a68578d629a6690d2941428d9ca2365a90ec6826450aba142698dd29e2ba294be96a8a85e4ae8b52cc4a85993f15e3b85753927e1b55744fcc0af2a68fe1ca53469906cd83355d21a4542d46ea7221a5288c8b30c53ec6ea9ac1aee1ba5342150d0598ab5748694d3942ba535151ba4fc72aba5359f21a21a7592a0af4541ca2bc5aabaa495116f21a9f81425590a41d4d33402cd3f1428d9caae8574b52da3742865aafa8a90d07d99a07d99a5992a434334c522a3954d5dc11e16a5f4950b196a6eaba09faba5a8dd45486b123d82d45caba16a8a8dd21a1da4346e93f1dc2f8d367c7582d4ed08d96a8a90d0b316a6e90eab83755d0ae9ba31416aae9da9c90d10d18a29e6ea9a638768cd13908b14d544ab375070575191a65988a90d2e4634172768b31baae96a21a2d40dd2954d3b420ca89be638768cd1ba83b360d296a1852d4ed574704c298d0b55746ea2a435890c72fa0ce96d1a6d2a7276852862afa8a90d0c289c94a3148ab6627e21a4547919acda9abb93e2924e42846e80a11ba438925a865c2d42d59961445942254cd06393f2ac578614ce87d284b517610e6e922a48ab82ec8770c3162cdcd091142b6aee0dd059aeee69b562c625674fc12a785b52dab4a72ae8c695d4341e410e3e9762bc6f850d5d19a508e30429691162d69c83e88b4fca134ca782fab1b820fa191634caac6cc859cab8b71f42e459b6aae8c68bb96718d2ee43aba19a5ba7e31a1b5392d424428459850a7eae84882bc9121d4f0574ab96350c832d4dd454d5)
(k 9 16 0x15d302a693913907b3166054d2dccb8534ae926838236a695162c5346e8b52bab185f56341ca789ab2eb28a896329e41cd501caa690d2dc7b0b191b1caa694f15d16aa49262cd7702cac5aa29c949083b0220ec5831d8b5942dc59aeea6ae61da39454535063b1641c21a53cc730241d650499b2bb8e55348905a9da4342d462c8d8d55746e90d65c29a434931660b35748a94d21a5baee9f8b293f09f94f2ace502950d2ba1ba2c2375b3306b2b020c48d5284648dd36aae82ba43b123550d62d5110d1ba5843946eb1610a27ec592a2ba6340a56a58b5449faca10d1152bc728d35a43955d1151692ba86a7ebba9a0df1a55743956d31ac586e8bd8dd0b512ac5aba14a3956d62433234cc70bea2a5caee17d2d427e5c9a52fa768e51ba18e0c7374be91916ac58688b51da5f4ae93f5dc9505b5a52fa768e50a51c66e8f2b2816aa7afa1776356505aa9e18d2b421cdd7044fc37463a9edaaba1ca5740da578d30916645695d1ca43ada6aa72b389f89f9ca5dca7821a57464b16b3aa218b46c2bcc720e1a615e6390767c31c41d8115e08cb3eab8af2d2b68b32dc4188f2ce4fc3b4b595d0e5645570b495d34d0762c31c2ac5790a41c7b0c711b18eab846464a3631c83b3e4fb361ab17b46d4f0549a67688d82bcb1957294e33ed770b49f6374107605c115d5cc9f9921926a4382c0af25a43655d644544ae93f59d655346645acbb99757441cae977634574a89775cc9f8b18838ab9aa5dce50b498e55c55c9f2eea68354bb15e65c2ae6aa7e1ca2d4057942d097d34c5a9aa3885a8598b555c8b5759f524cd))))
(br 117
(br 134
(k 9 15 0x63116bc95104b9a2548d92bac88394bab66bc95153422c574609753b4294d14f49a80792c4c4a72d582644f8a112ebaaee60cb3a9e1b330666c8f18333665862cb98ce2a5770bb965087344a92ba5e55704c88b574316565892ee7696508b1dab083f8a91160b29ca4e4bb9da3cb2a5ba7e0bf1975d5570ec8a51431e431266d915d427cc155c312ae8625671a50c48b12a5915d46945babaca827cc4b321beaeab29f8acac69e82f4428b9564ca8cb8ac98e2fc304cb97917d4f55727c2dc0d6ca839559574bcaae12e2ba63a9e588ac8d2a7a31c2c6ab9672c42c4528639c513f6d5591c42ce254c88a55a459c6394f5d4a90ae8df56427e3d8b1654b7624286438bf1962dc2ea60ccb8bf21d951792b2ab8be975071564c18bf53d774e4b50c089f3045a8a505b9823654d26a2ca0b5344608a56253d0295892865dc668ce34e65d63396ba8a8ab259c16247b060b158c545ab1ec6698ea786085882a460962c89594e45d46ca6a30a16a36468ccd9522ca3cb2a0a53458b1892e6364cd94d5d46082a5990a92b24e4b158d3d1591815d4c49655455715d0ba9526682b589162285392a228662cc48c0aca66d672ee058cad594589773363182d48f1c43125953d2a5574fcfb058a722a46686885c8ca95a9f8b48688b11729c94ab397716e13f19c27e66da7196b3862c569952a43c83c8b115a728cd2dcbf02ba6690ac281e4b499a4e4a513f2ce2ce438ac8588bf654b7394a106553f2ba0a94fc8759c5a42bd392ba6382b22ce2c46691e0c622cbf6553f2dcb50bd0b10b694ab399119531aaca722ce565512ba2b259ce525d41)
(br 99
(k 8 18 0x11e5dccdaea544b28528162478d65088337c2b4142aeaea0c924cc1ac6a78635632ea66cb2823d4114a1752a44a8a51427d88337c0a1564fb0a5504bd0a1aae4e43464e5912baba8ae8d48a550c2725645daba294479430a5344b11910b9574c59435056315e2c60d497514ab19627783d96e6096a9e8a795d13d0a51722c454aea2bc27c25450b2eac8a51522e4c0aea2bcbd020c4787f2845c8a95d4172b2aa2669f625c07d9672545e4a11a2baa9a0ad654c08a58b3acaa7aa2648ac96a8a86046044f95a09e91eba9432e45296a06457d33a5e42e55d5d49503ed750b994358c60b024a82ea4a972ae96a0f62c40f6a195152cad324296304ba89f28264850d63162224b50648b9152ba8b1a961522e4b12825444f9f65ea6a0d623c1e4b2a72574a8857424c0df4e48f5d4272b293d58ca92e4b508f0baa72574a8b9660c11eb297716e1652ee43b9666d573eced)
(br 113
(k 8 14 0x7b0e532ca19161151caa195e23c3242ce15d2e4953245f8a48c4a7a29a649a28a80f2255512b412a9c94b0548a60ba96d1e56737d412e423cbf3b40f2254ad15e2861428784785b4ad625412c42841423191e5f9ca4b827a568b125c15a304692ca17a2b54124c32e9a8578bd1928a8ed19aa188f0bd1410bc92e28452aee729960b28b159ccd1da6f90e22a1caae93d0bd0971522c45f879395410c90973b4df2dc1723c8a89920c59923edc71de4587d91e0a910a768728a90c6478832fc1515e4ed0b19720955d45f9928a85e4509621da5f9ca4b84f591197594498712a25288f27a27a5499713d1ca3d834847aca49b4638e78c1a452c9eaca49b160b127a5d5c70cd26a64919045a9a11eae8a685d4a93169e9da5fb664383b410ea69822721e4e52fc3ec12e529815357505f97a3942fced56423cc5810a568a93b45e8a53ed3d2dd57)
(br 92
(k 9 15 0x17ed38cb5d459c7daca1262ca4ba960654952dad2aca3120a516aab97ec68594b6ace55d4b05b97e2865aaee9c82854b0b52fc19c658a9286bb8478c18ce19a498b28664a516aba95d2a24bace0bb8f2335752ca5ba8216a1632d4df0594b558c58d9750c08b574bf08f5046f96e1752fad997316ad28df2c6ca82dd0f0459da344bf1be2d58b16350d57032c8b0ce0fe2a49708f34e50c344b28ce2dd3f6943345b8b537d674f42d459d5103ec4bafa1f6c884b96ab1a862962fcac975052b221e4588bf142b685dcc48b12557d0bf0bf5d4c58bcb1a14217719c5b97ebe97a9c812ecc9632d455cb39a237d3d45417d254fb17e29643cb195a14b43c5f97a0478bd5f57505aafaa1837c3e48f6bc2c622d9f0b699731ab1a962c69ea8617e095574b68a097abaaf2d3832cd3af20a7afa6354b50d7725c5744f45f95a2f4b70c9064afa1f4ae8ad17a7d82fa4aaea4f4df0bf27a2ea58c9e94325cb555d35)
(k 9 16 0x688a8af229ea1815a2fd7b45417e8a9755a44f466aa227a9f96e0a78d15ed150a694339450d152eab485a54d2ea9faee0951e4a88ed0ad17e8a93d0cb17ee182d5151ca6887682b44a99a3954d0fb05eb4a16e50cb56553d4fd6704a9de16a5e47d95a27e2a27689faf213f2a2439f65f85a9151ca68aae0ed4fc778bf3060e546416252c9a9961da4d4df13d50cb565c4fc5b42fd5d5040bd32c4aaea316c18bf4d45245094345410e58cc5865d633161ed431425a8fb4f4b70950ef22c4f8bf0bf15d2ea5643ec568a132e9e8f65b828662dcb18c8755d6f0ad27a29a2b27693d4fc13d2d44f4ba8baaf262cbf4fc4f42d54b0bf4549769c464152768e514d1daa797e066d953169fa7a5aace15a3348c8568e502f654a7a7d99a15a334549da5f81a95d53d6449a87693d50cb555c37c56472d3d26a2b24d458cc5a7a318654c4a7a5649a8f65a8574e519a8c87283184f5971ecb50e54644f5953165646696a19a8c8fb13d19a15a3349eb2a58c7b75c1da5a8fb60c18c2d53d13d1752baac9813167697e5b89e89e95d5644f4a896d0e5043a7a564b51eda30b697e1ca334608b552ca18b772cc58cf81165b97e9e94b66d575bc3944f476aca1ca3b58909e8f92d416a2fd893942d4ed18c1752d53d1353042ca5a8a11627289a85aa2a3b4df0588574ac96aa59ca3b49765c3948c8bf06fa724f4b559c1355bcb11591627296e19a0d1395191151633165eccd3ec5eced0c12ba1af18d7b09e9356bc454729655e5b31912cac597e2ca1ca3354922a1912ba728c14d458c2a5750cab6658d430b73053d2d5575f48f)))))
(br 102
(br 182
(br 111
(k 8 15 0x2ba728594c0b8232e59d8b18e5bcb0ad2594a90cbb2253ce51970b496264465c8393ec59a705a4a1172cb9aaaea4a0ae95e2c4a107b23c57486972052ac65996e15d46cb486858d2d257563057454b426159119f27ca7aea638b48d906cb0a5a55d14f32269c2bad096962d4b59d410e318e1b10f96959158c32255cb28d96954b11915255c6145e4810a118a5498e19129e23cc746d75031eb39a353c6ac9f70d690638ab58c2aca916e0b2a0e5591b34c1a65496931434c2a4c738c31cdd6054d09f2ca53c33e8a8d52d22ae52c9f306594a794a04faae5759f306b58594e5b1a236575a708f14a2ac19534c57b1a5acb993e53d9f3062ba6644f94f565975242a48396b0b30c71aa7db2e332152ba8cb88f58c2a42845591ec888e0c705899734c5490e508b30878ab0a11666eb3234d8b15e4f8c882bcc5a9634eb18d996355d995953d)
(k 9 14 0xb586e8a694b14b494aeb22594e505289f19f18d3325758b2ad4b3b45042ee1ecb298e18e24c52c9eb321662e5752c66c9f60a09666a8ae8a1a4a5342ba508a918d362574ad505910a59632b5653942fe50cb296b0b595e12627d754945a4b59752baa098e177282d382ea52a9a574a0b225956738c575855649e9aa5347c8a11522954929abb858cb3505a716b0b924c528a094b29a2ceb5943285910605632cc62aca1992ea638cbaee0b9166a597541c9f3b50f0fb1691ca2f20d339569192365912b2928644cb9f63047295d1da19f0c15dce30bd152768e54954b038d9b684c58728f95e43b46e85897738c5d05a52508f17e459c63745e4ed27c6041f236454a36c8acaa68634ae8ae9167185dca13b438c142c683057d0f20d367c6294b285993b49f524664548d91f2069a4a6645255d38c3325d50f17e0548812fd8b0d5284599a67693e0b19f6ccaca9eaae16b236cf8508fb2445d5690d51c646c3eca595d36417665c71afeb4aee2d2574a58684bb8d952da70e1ad2664c095d50cb5ace14d2b4534cc9492ba564dd14930258cba8b491b1a758d4d08daeaa095d24a718cc981156574ed31d4f))
(br 172
(br 65
(k 9 15 0xd2578b50e316a434a51e4354294e33041672bca79be5c81aa38d9d1da9297d06fa7e50c4946fb222eea7a2a27e5050d05ad3f15718ea8837d0d5bc87063ade54413e354cc9beabb160b5354a0ac69eb960c71567d88b2820a798eb5977047962ab9c60a23542e8578a121c11e6a96708f2d65d54131c09f1424391eab90737c27ca08499435dcb385d4bd9aa31c55a0e768d604fd992a29e853c439625dd15151534fb069aae31ce3050aae0fab5850d692f6a78c6a8221e21a67569494e517532250455cc695716e5a8912ea0f92d44889f6353f29e8a8a0a1a18a16e31d9b0af3e4a7a9a6f90202055722c869253945a941031d813325d50f3b42ae31d3d29a504332604b19752825a8a516e1674f4b921cdf5cc434504c709face5586382dd8b66cbb8bb9750ceb1616e31c31d7710ed3b0aa0848b0aa0b1a52c6390e32e41cbdac616a284c285ab3a18569d412eabb94f354ed14f14d5ac2324788b0872ee5086993eab9c615762c5dc5bac61662845890e3162bc588a59aa5059107d282bd82858d2ae8694f3942d46386090e2bc2ce558a129618e4f8af66ca78b38614a13222d4a481221c4a16353f18b52c870b718e14283ac653cd51ab0c75ac66cd597b2bc65d630c72ce65c5eda7063b4ab5b16a09beae84585a96b29e8a855a9a14d53c295770ab31c66c6a8294d558c24c4a8a55dd573ec2d4528b705b9aa505630ab16a2e54f37cd9)
(br 234
(k 9 16 0xbb8b30598b9122295770b317223cc73ec24c4f8bdafe1aa5044fa8614359c16260c3d9f663a9e14b284a690d0292c294d34c8c8bf22cbbaba04797768c7b19f0698eebb92613d614c597766cfb0ae93e2c4609632ea92aae7183e58b11eab9630b54fd99050485654644bd89f16a6ab1a2ea1667c8c597566c6149114a598529420af3e4955ec1c6ab82aca131c9f534a785288f13f172255672ae2dc0a112a3ca7a5244fa1e29253c21c5ba7e254b504789face5088b13e69a2a2ea2eacf8d91693025d5852e21422ac5a92a928142cc89f4f45ecc69632d2a0a1a34631c8383a8a6a4a5889288f16a0ab5fc1c623cd327eab90727dbf16704fa9a52459d3f62c57b360a134e64585185524a594f2d207b3162cd572ce9f9aa0b32dcc88c1acea0aba6f8156a597718ea697d0509c631cbeb1a2c631cab8aba7ecc85f54d185505750179604951667d8d30528955dca15351b023c7197d34d5718e3222e428630a6058b322ab90727d9b0508b92fac2850aea2d577030a654ce97e508ce96a3c8c118533a163614b50c12c6c8a7a6a869d85322a0aba7684fd670b1142ab823c7f18a83850855ce353430a6354143455076aee1daab94f46ce5)
(k 9 15 0x62c5faae718839570d321c43c5faee768cb86b1662321666eaae21e839be18b41c665571692ba55d4d27e2ba3b42ba9e845a2a7d92550ca0b2218137c928838c727ca08354a0aba18e3e4a0aa24fc65c5faaec58282598d3176e58ab93f2ba5d4a09264382ccdf1ba22c55810ea193f156879aa1567c94158c0c517e2e4933b57769c3eca08b382c42825989531cab62c20e55cb358c15618c9514a579bebd85a5412ae5dc1beb49671b255cbba7e8684fcab21a2c617f2857531c1c45584a8b311e529b229a5d42ac2ac95364f917718532231a5a50d50453c169654be942868cab825e4c89423055d1f43226a96f1574352515d2d231a09134c5f8dd175070b12f25745090d55c8b394292615693025d4c2a9a4f4fb2824940d58c150d6921c2ee7d8dd28263a9e2d6086b5269c5d4be9696d5c90b31722eea693d6941723051521a5d59f3ec322694fb23227c3045c9a62ee6446097e92aae7182bc589c634c2044794115e53c23c38caf1dc11e588af21d670a114a524a69a63049f0e52ea4785449f1160f22846991ec581fd9111623d6309f09f11e5890eab8ae859a1e3740d52cca111e698a693d0508dd12aa693d62cab41c2c45287b18b1411bab196622a2942c63892a1631c43f9665598e6f8a099108f34c5f87d9410c8aae1fc4797e52862823c9134c2cd0f27c2ba5d4d2b3635413e2ba6aaaed18d2a961c15d4614e0ababb8ba86aabac6942768d21660f615e5583b8951565c8c51410fe22c1411e4698ab69c2944ab22b19666f85ec2ba879191e424a504bd9222c4d32cc10d55c8b2825f9ca0bf5746342bac690f2aed2b3612a7c85f859a1e34d77030a599222e55d50415721e4a8f22ba5cb220f923c5589318358c2362fd4d282bbaf605749311e3c97e314b53b4b7)))
(br 177
(k 9 14 0x3b43745245c883635a705c9da355430dd21a3543748d9ca0fe1415aca195e71a9e1c620c205692ba0812926996a0b93ec698698832d48f37c5bc32ed3a8217f38d4929a07d86a8b93b46769c494a6a869faee2ca09514aa189e9526c829238a9a4f450c3d9972d6a08b487107b2a4b5883494e3050c93106cb96b3021522acbea9a7682554d0644c1a9a429ba3541b33067daca1a753492a827181525594929a2d56514d504ed53c16ac29a12d2cb8a8b9e169495810a4b4e16662864952a6aca20cb496a16b1c4b31972ac3491e5accbaca5d5a12d2548a50a50a511e54a9aa084f53d24a3d94d16a478a113d13d29a494a12cc0fe494a12acb137cc70cb9774345a46caca10d16a6a865da75953f0548d91f20a938c6c91b5940df3648dacad0b22a6838cfb1be2d4a6a9254423c294b597538c5a8dd0d31b2544a49aa172374f91751cb1ba346374d9665654f5570dd1422d45d837ca102b4e534c768d95948f0b2823cb116a5953d37c544ed2e42cc16a5981c4b320d650a496a768dd31c27a8782ba3b5491b23896a296116a4854421d3d284df34cd541c574282569a60b294d2b5410d515692a1e1651aa2e455ae65045351b1490b2a825caba768d914d06a8ab5cd3d19715d24a5d4b494d2154106c991214644ae8ae879214fb0a515d0794f4a4b2e878d32cc65c0b131ab297565d4118d1b29f9722ca2d4c537cb7)
(k 9 15 0x1f6768489ba14b2842845a9da11b594dd24c434928dd1ec1431beb49923ec6e9c62ea05caca4943555d37ca1a9641815660d65214574316a6983594535413642c44645a91e27c34e292389aa504929512846b2ac2bad584959752c29ab29415d48337c14223c41a9a49453492b7e30629a60cfb1bab285ecb59975d4c194b2a2a09c60a95945d8831652ba5a8629512aced31c0d52ca6f83545f8935a4e549431c2ea574d52ca478ae9651653e4df5445d41ca558e311e5955d0e31ca37c2acf95a54d0c798b594928718e530a24a6f9435a4594c29751252ea69dab5454159c324181574ba98e18eb4a9a09f98a34c815242b4a18b314d296504488f609294d46495143294830354b094d55c15aa6a363b832292a7e13f494aea825346724cd908d88353463434c388b3504a685985d8b35351b3746a9f20ba8c1534a4b4e1752f25a54d2ba5257f06046097517518252a9a524fb024c4194a18b21d4b304a1a4aab83f9692f61751ab306c0a9a494c753ce311b02cd8d4fd4d1195748694f14b29e1692de5d4c6aca57416569d8d2ea5753f1692ed4115d5247d141087b2253c868b78e32fd6916917e13f434a12a41424fcd52ba8ca4a728b7846d9931a9f8e68548f92cc8d8b75d41fd5d046c7960438c8d97d634ae8b085fb0254834d1b3e54d0a104fd8d504b90c69810b0b025ca7ebca4a04fc816342cd9952ca682d45b92a1824f8718355570ce5fcd313f1662ec5a97d1c4a1575493b577))))
(br 92
(br 172
(k 9 15 0x9f89f8a1aee338928ae96d17a8a90d55c454c70a0939057ace55d3f34c5b8cc8d318b0aeaa2a08b509cb0a43a0eaeb162f64e56734cd54f46281f26087047c96ac0afa1a6ae9410c29a55745c4aeaa29ea4a0beb32588951996345b4be8da16a1a62dd5d4fc13921c57ace1972dc5a85ec5a9aa69b169ea2a15d5046c8a08a08b54e55b0850508af5746296a3653f434df069aee10a1a216eae9390df2ba505513553d05e8bbaba488c149427253c1e5972d62941f2be92a3e8698b72f4574528699be5ad3d454e319705a8d9505772ae0d3505071770b56942dd632f21822ee5a90e9f823c4f8871392f221ca791616a3557d0698b53555d1b452cab96f2ea6641aa3ec4b8a116accb1a3821f650d9912abe858c365912f653c4f9aa27e52cb55747d0bf1a629e9c97a8a89f8068b1ad396a6a94158d3d3bc34a27c951aa34a21ec2a4a63404389e4f8b72ee30a665412542dc508a19766aaba2c63321e4bb81bec59632ee41abaa096a1436045d42e23e5752baa5aa231631c6945a8c75753d3041e45d5412c6312354a08305a52fc21a5a85a8ef16e244d521d8d0df12e20ebaa9631c5b46282956d12a315a5031486b9a5a8bf5d5774e4ed)
(k 9 17 0x16d0d52ca6f93f1250b535416d3ec509522d4ed504434d08bd27e1915741a732e684a90d59a14e4ccabac897906d152e69daa08bd90d2724fc322ae8929753b418e6fa1aa0b064a83554114124acf86f8a0a6a5b486a7209caae6fa2a588cb96d20e5dca882ea5fd970a192ebb9de16d2bacb8c697d0d55b5a737d350719a725c5e4b295d2fabb90745438c1352fa5958d1f462c312cb9aaae883ada6fa4a018e33b2254865cb52daaea822ba5955117d189282638664beaf2045a0e5ab16b296d4e4ed52c50c63830ab58d1354b2aae1072ae69841cd52d416e4b8b520ea0817569c9750433235412ed3a826896a2726991e1a61395f4644ccaba3661a969ccc97d6c4dfaca5a8644332d3aca5b4c69b2a0a867781b24e46655d6bcc596a2c48682ea575af2d486a8208692e55d351d33160d96bd412dc55c83847897156cb9a66a9be15d2dc574b52725445f4baa960cc9665740fe2a4c74e4b559419116a35ecc952ba95d504ed05aca135405d3b43549298250aea0ab12ed78d397b62d510bd99137d153e53d07f15d11559c670568568f625535095434c70a5aa2272304bd83245097a63a6a2a25d52502fe645a72eeb695d50d4b17e4b85797514b2442a4aeb3e4386488d94352cc7454e31770488d92864b8b517d1b2bb8544bd18a2d4c74d404b98e2d53514b2ee2d45e8bf4e57d14b1624e45fada2ee11618e508ab52c5f8b5575153bc2d4ba8272c88c125c2ca6098e9a84b8c70b118e2d53945419f25d391b22966285d46ca9692831d394556d16531216520d350954540b525d352ce6aaba03d96a3421aa43a6aba8aeace869be0594d292231d5152c5a81a12dab196723c59cdf2a4614b28c29652ea54aa2a0811e2557550412aba92e2825a85f4ae862aea5aaee1672f65dc2d4a097731d7552d393b54f))
(br 167
(br 82
(k 9 13 0x22a2daa585357518152c35455a2a0c5354374ba858b025e4e34e59f0509ba1395d4ed21a5a85b46e9566c849471ada1da282508e35e56d2da374d521a21aa0ab23c85946c9ba2ca5d4ed21a4a87186a8e35b48696216d1da9c94309caea1da6a90d2d42daa08374bb13924cd521a2ea4543753938d9f06f8659c61415d4c4a36b687183ed75594a19ba1be50d0d5a48765c3b42fe50c92ad2b689c82da534cb2864bad2718bda1a2da3b42f6caa9a2da316a6ab20cb989332b4adaa5a36bb8b683b5512eab28272a69ca544595995041ca5a44e4911b2b685454b1754e4ed3541da3947f11528632caf16d29a29acf832c6f9895b4504bba9ab490e2720d54e51529a2d24e4a89ba16d2ee9c9da4b9c61891ab50d690c4ad22f22c4bba9a2d539435670b4ada434a6859ced1be3754b0ef04e4a89dab395a3c8067504a914d4e4ed1be4a86e82a4ab18a358b50508c55d4454a6ab27788f24c2541b223643aea2eaac9ba29a2b45e9de1392a26e8a88a68a94e4953b4bb0588c13eca08304b125c21a534a88ed37c3b4648a946c870c18a150429a9c8c1060a72869350549822f5153ec43460846d751828a9513246b1ba0a150412aa690d32452cb39750429751c5393749338cc7)
(k 9 12 0xd5236049aa24e47b3ed1b14343487018cb532c8d90d5dc2722ad431aa32d670a089f5ac2644f88a9352a21fc6244f8e2438f61435748d9566386e8374dd2ba2449520cd51564340b53ecdd04e4b55d50d1aa1423166e90632c8714d0b515d12e6e95627227252d6d0b6a96ae83d95d244508950f2419ba6a89c86246aa725746d1392d50d59cdf0ac863355432ac950dd2c56915d0aca866e92210d5047d865832d3967c4e48aad20df19650d5d244dd21c52c8688d8cb2866e8658374aea965d51b0569961972847d85ea72cb9813751b5a4875dc0bd50cb5a2a0c11aab497b4345d4a882ba4392265867cb490e2b210e488b118cdf1392ba62543375670b58a92f4688831421121811c49503890e62483374c738c18c18cab0e35fc52d431435dc344a695d3021262ad890f93123556b0830ae8ce559beb3810d25c6338cb38a08569aa1c620c5aaceb58b38244a103f89159cdd38c2b4b39aa6590e0b51bab582ac5aafe43438c86a864b841aee2865ad672c4e5))
(k 9 14 0x6913e2642d43c8cbad629abf8e21c732ec499b50cc70a68cb2ac438bf8cb15d2daa0943354e518e4caba344dd1823945e86e8e52c46a8535670a69392f422a5d53929a6e98eb585747932c1822f4930dd068aba4949765c2728aacea19c609c8b522a574ab5ac86849886ace5dd43065aba5842bab38b7196558284658b3574d514116a2ee65cb3a862cc3125854132d0d3953f17b0d31c6bf81626094a39422a9c852a9a3e82d4a51a29e84e5691ca3446289c9412d50d71c2d21564f46a96a3e85a98d4343948a8454a0820c31aba45491374e30e30c5ad224427a5096a419aa0284699caa08508a54e56907b1965aa1a4381f4e300f64f9ba1f59d05a8fabc8c53540439caa084389518a9cad22d50d25d9705a9150a692a728455890b15744b9ba558728c10d5858885574dd22a489c60ae9154fcb50ae8c116a9eaf62da16a5a55d0489a62d4ae99f4f5393542141429f9ca2725746d09fb122726a8ae93932e1e5412d50d59cdf))))))))
(br 154
(br 137
(br 131
(br 92
(k 8 13 0xc11092a263431a70cbdaba5457f0aeb1a604b797b2a2b59a61512a4ae85e55d14b4542b55134ce10b0aa207f192a89414241772fc5e5415d4a91090a09665e46288f5d4282604bcaea11e2850920cb505aaba34e64469cc593e1b35e57517b2fd5104189e21c24c55afe5d54b304ed0870bd8c11225090f27c544489661662965449f1512445a8c10c64f85a9510791ecb30c89a647b4e584142438354a11922825a8ad27c47aeaea857460a962ba5d50f0ae96634e5848f34da11750ba942d785d4a89da5f4aeaf217b2d6698a59412d48f0ae8a0aea5a915085544b320cdf)
(br 106
(k 8 12 0x2840a1524df05646b284ed52c142ac8df02f2a09f2b687d14a5aaea03c8b528452c9934c5642d5490bc847ab2698a4b32bd8564795d4df4541592f25257b4545ec2d5492ea9385ad5916a17e2da2ccb55256f16d33e2ee0df16ac697d67d9d0598b137d5905b59931ace8598a56d4664295752040792cc50b3acfaf2a59ca0bf047b4e6758d49c0d623cb519f31abeade0569c2c6a821562d4156628ad1241c25a8c11bebea96848698c11ca2d40df244384b5664728c126437c7281c2509a64882acd32642ac5f8b30e13525a87a8910b31822ac7d2842445a8698b5384608f52654b5e41be6445f982183284e50509be60cc59912cc5e9ca2ed0f0c89a61a62fc5b9823957b0df0df304142709a6070d9d6844194272922ac8558910911a637d414255d)
(k 9 14 0x6ea2a0b33b46f8e55d42a5510bb14a1767288a8e52bad08b50ba94a1ca57484922296306a4952b685ec23458ad6598bb20d6f0e517a2d4a88728c32fc1be3d82cc5d9ca30cbf0849492ca568f90f5284304284a89ea384c32d66983d96b16b5240e12ea2f268ce51ed4b1a35256d2d56f03c8bd99f20cdf052a125f818114a4f906608164618ad056a96c8a12574e12ea1092922d656d6f04c9be5d4bca964195d394b507a8c89ca2d5092921c2212bd8c116a618394ad17b1c22d417abd9864caca099394609f269afa478848910f92ba2de544c33040b352c5f4524a095a8496a047ada5a8489ea141186a88488b55741226194b2a250458a12569a67082448495a0a5b022f2aeb3218b52cb7a125a8ba86647d0468fa6197316e2455102854b2debb831a50b32a0a125488498d16a2f90f1225449f16f296245770b6a9656452d8103e8912b4b9aa25d4f90ba85f284448b530cc13b42a25d4cf9521a63aaa89222da504b537407ab46b7a92534346ce94d2faa582ca524e11227685dd492a25d5092b42a28494d1da2d57316f15a2ccae85e56f524ba8bc8569793b416ace97515a84865dad3162355d52ca6ada0a6af25655d056a1e2444682b4a6922a59da0ad5bcae97529684b4214b2ba5ccb096f2d648859a1e1512fa569790a15cc54433eb796215a7cad63f82d5732ec83394ab)))
(br 111
(k 8 15 0xb18589c64342b2d686355159438c9e94d296b682123645cac6b2b42bf8878eb0b916a7182fa434b91edad15130264487aca1da2b45e46bd7b38d415d42ca2e51505cb5a595515842c65bdb116f2a2c685c85a9aa1ba71871af21ad282c68c31aa1720fa464d52d4a10b5435751a12ba544544a59c606c8b51823dac686828230ced27a508a08b518a8782d46c9425443150f69c284574a59513157d058d656bc35a3d8c1a825083244fb5a594a08a08b934e76af27185a90f2a286aea4bb2e16b564b08b32921a6a682f62d4d39062f6599aa1af28265c830f67182cc6c9aa38c5aafe1822b26aa9ab1838d7f2825345ad9757407b5ac41b4e10634d0d05f4b0b8ebd8428d969c86ad6418b30364a1172868c51edad0718bd9a6bfaca10d6bd415443145a815932e508f22b2608d943c5a9aa1a9545650d79422cd415d4b7)
(k 9 17 0x504d097909916a1c6a0872986cb82d5415dc3acb702bc7f38c5a87c8758d92e4be8198430f616a50870ced5e4e30eb35e364629563ac0c92e4eb1ba3da965e41b23ac7b58da725c05c92e5f5b352cdbaeea78608b796a0a7ac65ed652ee0b51ec07b69cb558c1ed7b504e316f0bda9ed097739413e2d5ad14f594bb8d185a8a911e5ca8275a4e0488ce0728cee598b43d4b16e03057f3b4ae85aa82bb82d4ed2dc1a510edbaeea782fac68dd2f62d54f0b70b6b1e5ec07d17271b1a595a72d54149d7535408d35460ac65442e486858cd92ba6a96e0df93e30ced0e556c0d9544a78b52ac3b4be8b52e4f902eaa08b52dd8532c0634d92eac2a825b80b53b58d2eac28091504d9634ba9993e41a62d58d56d6d355275ac504a88bc94f30417553d152debb8504bcaea6045ac2e47c9daa896e1416640f67188f5d42de4797b1a1316d196b29e7285690d05a85a9d6a0aea6045ad512dc1792d416a5e9d6ba84c9b21ba3ad511a12f25dce532c06aa9eba95138c0bf4354f3ac23cc5979394c149d6117916353c1793555d0d532253da70b08729aa1da5e4c143d7f0c114b394b1996bb8544d29812c65d4990245593555d161175354ed2dd4d)))
(br 165
(br 131
(br 132
(k 9 16 0x7898b07f19f294ab02aca12e43947894a5f823c7681757d2da574f124c17e72b4a5b47a95602e8fa5591619f5f4936b416a728559deb28558b516d1ad4e59f0f16c54104895d16a17d23d9f2ac1ea698b50bf394930b922cd5015ad88fe2d46c56f0d3baa3323c53967cab0cc97d0614c897d3d5d369c664d3956cf8c5aae49aee1b855cd8ada0ab5ed5d05a95722c559de05097d5ec4895627c6c5412b416f34c5a8ef0c59915ece52ac5ec55cef0628831425a9da5c8204ae9561ec574933c57708b0394ad17a4185e4b55b4674d89a73227096a1912d4e50ad1826fafa4785a8e50ad5045f8a089f0a15bc3945a8ad5f4790609de3842c4be9ca47839577294ab05b4b54e4294478c537c304316d393e504ed2e45f4b69850b514a3025e8717445b45299278b3e2583d4bc9722ac2ba3d4a13c41dabc8ab0d89390ef1ea3957974c0e51823847a8d36fc8f6757d07287296a34c8f116b78cb98515d30a3026148f7043d4558bf192ce9e2cf82b47291e0e52344f95d1de13ecf86f2ac1da04f3c47093e5059f0e12b49315705f9561e22e49367c0f26044796a2943182d4768a567cab3bc8b62c5f0ab92603e9aa5a8f106330224ca165c1d35bdb12aebb828456aae16a2b47797216a6a81ac7f1972eeab9e2d98c18395790b69792fa498fa2fcd50ae9810df5f4a12f25c860cbf1722fa604645a1272509e23660912842da728b69e25a8f634c17d394d524c8f67c87)
(k 8 14 0xc12ba15d21cdf1793bc1325d4609da78820cc71162da5f4c5a72769792da2e45588b15a08b2d55d0ed2da2b42d4314ed15a5582d47931663a72cc818ec0b66152c5aa204395a6a8295771aa30218aae8f22c4ab3940548d35f47d18b5340fab681deb68facc8d32d406359d5b5976cc3bca6b1645af20ccaf22e46655967c332bc9975dc1ca1e4ab126332b2824c873558b575153843b41cacba4a0a12f2cb85b4c12723945b4f16cc8708f1822ac106608478933942ccd321d9f0c71e20f139463b060f11226382ca9c98ea882c5253943e4478b1304ab0871660ad2bab6863a72559a6091544608e5072a821ca46a7249b1604caba2ba2ba7898ecc8768c68638ab2fa3c5810f14e525159574c11a62ba504162558f1494e55dcf5))
(br 171
(br 132
(k 9 16 0x5f59118b0c3316b6ade18b15ab697d0e51c26bcc28568c10e32fa589d6c8a7a17d6a4b68ccb16b28ae97d17d37cc78d797d21da10c5ade0ba9d6d49b30d09b3644c2ba637ebf98b5f43c2e596f6dcccaee5eccf98b18b30d9d17d0c59b320c618eb18b2ca5d4e3172c8a7a528ba97d18b17715a33e5098b12ef18bb99f316499c60c14f42a462b42788be98516f1f62cac5b225c8ba8b291a32267d3d0c8af65fd5d010e58ba6cf8c306459f74db32fe62d7d23dd90bf98b5f45c4c5b3a2e2d785bcbe8d567cc58b2adac2830ccfb0a1d36156d316d0b860eb316ce875afa0c367cd38cfb96b6874d7d15d0df5b4b909338c304c78873c5a117d05752517d3058b30a5b4b917731671acac08c58eb067cd521c7598b24c1aa4985c96f1aa1aa49b3e30206323cb106a4972e4b7aca75b96070b7e1d65a93e0eb1be2b591316604df85d59118a5f40992d49295d182c099962d652e423c5f41d6478cb2eae893e11e11e21ccb2c4f10c88ad5d4be98b355b30b903b9723c46598a17d2de62cb903b90e24cf128425c614b6b8662c8f0ccb4662cfb30d97)
(k 9 14 0xf1316395190d9454182928df1725bcd194a047b9e6cd8b60468cbf89c8c088f394ccb16e18c58598fb31636687b324541663c8b110e728d08795a16cce5aeacb8304ba98b21c3462ea7db1a36616a4958b5b44555d74465cbf9156fc0b690e5a9be3b4f90a51da2bac0aee3321826643b58b31c664e1852b1a0b35fc5d4ccadacb8baa2a6a8608cbaea2fe1965d460b2e879e21812ea92ade61ab205a93e25c568628cecb86f8cb5b4438ad18e5a95d464302cb8314a91b22ee32ed38b6ade5aa3216d2b5155d408f68d6f15d346719ca0f11c6438628a531c8798275837d391e21866c84b887304574e50f11b215aae86c95d37c31623c588b9142438c30a1162479bec68568b114211e21c4b9c6ae98218672a322ba099574b68d90b92fa7c8b1604604aeab231a9c8316c6a721721b24e4c3139182365650c11727cb026985bd912b25f41f2b78b117738c2cc589e2c09ca929ea0eb31615261b2e186bf84e42d4d95b46e95d15a8c830c479815bc10e30da32ba6a9ca34ce1))
(br 99
(k 9 15 0x29e15a6c8c116acc8af0c11c20d657b1a2dabaafe5dcc68bbaf231a7a8284b6a9e6087a95e5d57f1812da304bab4e9c835460afea68438990bd1ec5586295d17ad48c10baaee0f5634ae95631a574932854315d061aba34e17f364c095d65d991e40c515acba9e16d3025659730c75aea0d5186508e3304df16302ea338c15dd3965c2b25b41ba254c35d59737c34eef85d4bc8fb0c097558cb915d1be3b4e16859750c56438469c708b52c43843845a8ed1f6ac979355633162f23842bc7087a8e11ecd50385993165d4ed4e5770358b30b515a5e42d4b69663ec7b3541da598fb0c59791666a8ad1ad39030accb860ce58d972ccdf30d7f43c5b4a782fa34c609512eaa7a72535a70bbaf2354186374598af3542bd3956430c354e15b41c41b249823ca12fa35af20b634c6e8bb893182388718e15e53953d7f01ecef2e42fe62cb6aba5dce11d61821753746a85c95a304664ba94abb8385b3060afa3d8e30af2ad9753d4345416258c619ea53cb68564c09912da2c662c62d774e4f504998b5dc3d9721b21822e4549da0ab126508a89667885b45a93923cef30c2a21c47a8d32c61425dc6b16d34258b821596ad8b53d7f0be9ea58c2ea15e1dabab42a7b2e08336452855878972ba8418ab58c3c47195ebba860b35fc0f6c0ac60b1966bf8bbb2e7a850ce311e3641ac3d9e21822c65444b8c90c124ce3294364564a091e604b18ac8acada2da9c982302a89eaa7b4e18d33e5fc9cac65640b69b24e56307b156609ea33e0b51923d88353c505632e5a714f053d512c6568438438c91752a24fb665c9060b5163314b91ec1f45085c8b5142479862ad9737d25)
(br 187
(k 9 14 0x5092524c7889c8bca4a424e31660b30b33b41ea558f10f16341ea5c9d6a7a721e2182c68e521e9294d078b060e1093464d50d51ab30c559814958d0608d39ca272709561914943b4304c34e4f10ab1860c3384608d62ccd543d7f19c7dc3bc6e872cab5f41b130c84a721392c66ad970c6b966ad81494f1070b623ec848b51b53645a98d166e59ab6b46d4df9cb2c62bcd5b2e0ce8b31f6ccb0672c385ab43cd55fc1f69281ca929663ed7f17f12e0f5314be87a9429c878a4aa7b4e3d8ba831450b329c86ad790ed35a5745eca118a365751992fa3325f49718a087664be95a9ca120f16343c4a118a928284972de2fa1564b82ac972de18a758d95d509061b2e6ac60cc09976c509186364d5ade3564ba4a77830c3ae61aea5743c472a4acb8c185c9ab30d7f0810795742cc629720e50b3364ab0ae9e2304504792bcf51dc07dcc35d5b335676d9715d356306bcafe4ba1e658384394cc8c12957904b9829286c5ad0609ea354788e51991ca5d5a963431a788d88a51b2608e50f15d52506a8912b2578e10c69aa5d46c9721c60e3634b91c209772ceb6b4394cc9752951553d43)
(br 75
(k 9 16 0x62ce30718cb58c7aafe24a1af49417f6bd252e56310e11e7585f4c2b3e1725f40c6568c53acb191e18158c75b5e162354684d95fd0937c2faad9a10d91d61d66f8768b294135a658d56bc5946f8d531575075aea5f4b6a720df3947a8f91750c537c2da6f9421752b4f92e42e2bf9752da6aa3218b684b68bf97d50c1ca528b917d3ad394543542c45f4d539416a21c7d38c2ac6a84e4b696a718d92942fa5b4d51c62da559ea30a5f415aa89396343b423cb197d37c7f0605a92da614b18ad2fa6f8a89da4885b44e4c08c12b4be96337cb515d15a3d45e9b25ca4aa78464848c553c2e43d8ab1c61d62e48f5d4c596d2faa7a7203548324438c1ea5b472b8658cab23c1ea6c8f6a7a4a1795f453ce30d6871871af2e8a9e1c6b1a721a758c6181ec4992202e48f22c3d8e34557953cd55fc30cb186ca3242414aa78af14f60c7585f475aca355b31860a5172a78af1861aa38c8746430c5785c9d687aea17d4245e4a0a1e0d5424874e458c2b258cd530c5783548f0b9314354be94221d4f494cb058ce32e42ba5c9d61f23acf50f51ca2725f4e33421ba2e4364c69aa8c81567194a0b538cb90b91c675a2aa7a861851a71965cac60f90f64181629caf250ce33ac284be9860c12a215d6bd752daa79631630a8a9e574b1afe2a2565852da0f52da61af26a81831f5af1ab396a1a9e58ce30c0a9e3027aafa9280f56658d0eb574b697231a0b52bc2eac6972a78f504e4c32847a99d172b69aa0b53ace34640ad33ebe9562ea2725d57d17d2da36475b4e5c830c0928da558ba5c8b123c629aa17d4e43f8eb38d0937d97)
(k 8 12 0x16a3ac5bc2b46ea9e8c9960719927585b58d0d50832b230cae9725a8eb464df0bc981304182bc8ceb02cc837c78a9eba82d471af25d51550c302a196d0c0a9e5b4cb0c095a5d4b685d4b533e5b4d51c66f85c8f115a355b330630ccb0b91aa19f354fb0b9284df42438c2bc60afa5d4d3a2a9c8b696f0f17545b43c4be9af53d8d0c0963212788af2ded883c5812eaa18635812fa5b45ab4e1b50c35bc424ae8e55f59f05ca9e0d52de578b13d47d8b78c31815f4a163418258cb91630c0972b6ade5f4b537d25))))))
(br 158
(br 147
(br 131
(k 9 13 0x2440c16655d0a08cc98d244609aa37551050972305093d41566a8ad1ba284664c1050ade087186b78b92fc142b796a848a086545cade182ccb1eba88487d2acad1aa2e42e45b9521722fc3d4ab30415a558b91ba63aa27685bc9102dd6b1662b4d30a095a374a954414917d644b528411e62cb52b50938416221cbf1a35acc1b2262c504b28ad34c424a496a2ca2c41167c8599624884194a5fade0a51625f8d69652c2524b55f45043d4832da24452858a12c896d07cb222d8644f92925995a0c59751e5412caae9560b514a5f8504ad1f4504694cfa823e45890e1562d4a52fc7a91e32262c564f92fa2fa58942408664a486991e2d4ad05ec910e20a555c488b521c8f2fd8d2ba674cc97b2fa294ba8d48b75aca11513325045a85d8b52b43065ed59574b3354e506093e1752f66a966664caade634bd9752d6588b909f172386508b330c2cc5046191e199212bd8699091cac6b861095edad68434662d6f2fa5d40d55d4bd91eec8424c30e52f64247b1712f6d9862d71306212bdb32e184257d08933239460b3e3d4991721722d4c35bc424acaf6d6baa18d2ea664588cc9ea2cdc10c8a126658b5b4f1)
(k 9 14 0x1a92645c8609f208f17629499076a1a5c8a902f65da82768479ca2da17a4345abb278a1265833a768f56445bc7885588f6143c59d32cc58544ed1e286ad614132a568b53162dc658a099516e598ba8d90548d932c609865ad0d584614ba8ac97e23cd7995614bd8bd93e5b430aa896d354ba86a8b93e4b29da2f6ae8c32d61a32f632258b7e30cb28608bf31617b2da5f4ba98278b4207a91ec8838cb12ca5b8394709621ec394c32b5af42557078aa22a2ca97d0354e8b3aa8b1a0b9544848564c58a9172a89da212234768d53c46cb0a071abaac8789720589ca29591425a10285592fa18b306b697d6c4e50e5172305750284548ad0ad1522d650b22b69ca1aa6c8b9634f901666cb5a15d31a558b370c634be9ca424a8b8617331a5f47d3225f4c69ca544b36b47b14ad38544848e51821b2544364e52cc5ab5a10938ca52dc1ca30aa8b86295570c18e52ea365a91713d48483547c9711745d4848d95942e46c8f90d9594bf282212212718d92d4b70d91914247c85a9091724587c8d92826442127296ad19062ba5d4395096848f6bd25))
(br 131
(k 9 16 0x7c9995d455cae9757043c47cb1615d3b42baa19be0c13b4f118b33a34c3546eaa2035a674d294276aa28798217b1966a8459ba0993545caa2304f10664c897b1226a8c137d1530d59149061b32788c599f394394524f155c34c3055903c9aa2ec264e5172245995741dace887043c6388f1563c59d304c32f6654304618f90509821e4428912f66a8929720c118e1e4d5176395592840c3235251da5c8f9754354a08f92f65bb16a89ea0c5ac25c85bc254c3079354d3564e11752fa1725bc8715b16f16f2fab6b4665c6fc61837e5d56f20c24ab79995b5a30e1adab5b3e0cbafaab9516cc68417d2ea41b465ad9f1750608f51c96457d17d2ea78aae545b36bc8f05acc196f3c416b55cf16cc8717d05d59931c1eac8afa1562c43dade41b3e2de04c97a788b52fc1566f95a2ea5f45f5a116a47986ce81da5f46f8f127cb787896f2c43965acd7adea08b797b35a16b3c47093e0f55bd4117d9f05aa8215767c30458ade4787a8ba9da5c8ba96f3c4870769721ea384c70c11da788ab8ae9511595ecba9e22a25d57d75411e70d570b131da130ca10504d316a568459651411624785f8b12ca559ca2e42845bcb50ab18655c2de574c12e4bf3b42d42f4ab8b527c588264bd30c0bd1cac8999574b7951284504a8972788a89990589b3332788619a64786196f2fa5440d3352368c730ccc8b73425055d284f562d09)
(br 171
(k 9 15 0x18d354316469825aab20b5182182b0ada0b19f62a26e8b535460ab26185a95138410e618569f637c5a9d61be0bfac6a18d98cbac65998b5643545c82e59762c0d5182c59a35856d17b15d1ca439633558b0665a15ccb7860adacb8574d51960e258d8b166bfab26187881825299737d8d0c10f2394769956646642c4e55741e259a9218b35413e21c4b8b3354c30b937d513d432a2e42e4bb14ae3820d8b2863ed973ad0f1af3162a2ac8c587cada1a52dea88b9aba2d55930c3645745fcc5aa2ac9ea928354c289937c7682a2454d537c78ab205b9b2699c217d0a50ed16a4fab2df8b12ca75a1a1961d61b32d6c8afa478be98b31c35e684a105a98b1eac8a4a366284cb3c41e21632d47891e608f506fb3e3d475b2215a05a91e5898218b3ed5117d1723c4cc8f51bec8986f18634eb17b6842d585175685b32e65ac2bad7b160f6342d98352c2b1a67d6b21c5ecba97331615a2ea868ba91ed99d6c89490df1963045682e59711eea82946b1f60b532c6085a8bf2b48f3ac2fc508d3182182638b90a124a17a234c13c5a130c62c568d7baa6140e12b4608df6bc21cc5b0a4185f4c10c12fc304b53ac1d66085e8c12fa698658f53c5a127dd10b696b2fa6859f16d19f5f4bfb665ec5f4d197b3ac2b43942b45c9a61913acb50b51727891e0d09822b46302f4f1684cb2847d9861160ad18ceb0a9182768ae8c319531aa88ccb42698fb0ed060afa564eb2d41af21cb19827891a08f16a3c4c11ea18d362664674eb6cc7657319f5ac38c5c87199934c684759e2ae8cb96b1f6b6b2211e644cc83d4a131c684bf98538c304f121aac962df838ccc8664edaead790d6cc30d8b59509)
(k 9 13 0xba8645750c1454b51f616f1e284a4a2b22a40b8b5eb196a544b90ac9aa2e5150fb4245d45aa1a6f8c58ae90e37c869aa09ea8877a861516bd252eab186594d0b51b22c4479be7586755131a2c45d8ab172aea860df58d7f0a097131a54563316929ea16367458d2516337d0901d66fab21a1664f550c425250d521a2ba5c4a09724546a8ac971434df50c2ba6a98b1e292ac60ed58c868869be17262d251d6a88342879a706f9860f1434b95c5630b199637c86a125b57565c970c695d3d45c82d45c8d92f6ac81aaacac634ce105bd432d45f9d68a8365514340ed62c5782fe5994337c574ba9dab19721ca3642c66a8b9316a896f2ba7a8a89752c20b950c8699675a1e1d61af2d42b216b5bc872d48f1f6b1858c8317217f58c578eb38c5d50d37cc5a125b8292b196230c151564c30871860568f6438c35acb1a129288484259134c664212b59435bcb5454159544ba85cac69285d4a898638475a2a0ad2843b452aea3ed0937c37ccb8a086a97f0685972ccdf30d630ae9aa4943c465d5d50c5b83557f1820b19515fcb337cc316124a2baa1972ac8a18788a1abad082958d18d2f636551534f543cc7))))
(br 172
(br 95
(br 131
(k 7 15 0x609aa768478508b1354e50ed16233e60d413c4394a5011ace9255bc504bcac21426a9ca19f504f124423c1ba488509a67898618a55c284bc85291e081284528b12ac234588a5354e503045f2ac13e2dcc11766a9da32216213e264589aa17a2c48f14a1a12725e8619da50b3a0915749f1566a8bd18d2725bc8b16229430c589421aa2955162c0911c4c3314f142434c3c409f1545b11f14214246823c9f1545e450aba36982768ae9793bcb9)
(k 9 14 0xa895d2f2604454b18da6a939634bd85c9b23ac4240d52854f1d6ae90d2c66583c4a50633ac5c91e1c611a558778d92e4282db9d65b84e4b92122c61726085c9093545d57f24a33858c972de2e48496e2c62de212c68d92f65090d09c96325d1f32d7717b31618b5747d8ed0295990b558d7711a86b960ed2c28f85aa1a0b51da788e3305b31611961ba3e4b52a22443164789f12e6ca3e1ca2d5153541b23956f1512ba3945a96f3552530c18d2d4c10ae9f6928b18c32ba16e7da2a1773c47c858ccb1827584b8ba9632d436ad2963304ed47c3642ee5a9513b42d6659e2869721960a132c4c9e21c616e5e87196f2de5ed9118a162c5b42ae8c88b111a2dd0d7440eb644b691e1621d6469c60b5b3a3149f0cb30cf108705ad9121c9f0eb2350d6fc08d24c1965096d316d99c6050b022959d2da314f102856316e2658d18b5bd0d5dc2bad0861b0a33a38c6150d29431630c43b42e18c58d9186b59aa84aae06d16a5ec8f0b52dc5ec868b1b1a21a759960eb1e42b6bb98172cb18645832c62b658da723c38c5c8c68bdb2260cd50c1b225cd0d2dc5cc3328f8c321a58d7b32d390bd18323c5eccb16e435610d51762e46097b1861aa434b796a0438d912258d1f6141822c51f56cf11ca0d52d4354911822e4f95ac0cf966b696f1a134a644ce9aa7282e4b538c172608e53b525021da35bc7883949298608f3945c90d0c13c4494849c658ba20b79861a138db32d6c8833ad1b1ab6838c758d9434304619e2c2b7e0bd9096446445db1ad082a2438c3212768b58ed21278b0a6a88685d9aa30c1aa7695d2121729298d69c212c69c60c3176d1adebb85c85a8ed3541724696f494f955d27))
(br 67
(br 171
(br 124
(k 7 11 0x1da5cac612ec587a876972b98d194d18d5b42e57568ce192e0c168d9f05d8fb32e6aae63d88f88f16d31a374df0baada9285c8a89753546e9f616a1825c8658b31726a9dae5832d950d518d2845a8b11726f849c5a8b33540c147cb52a25c9da1814e4ba8e532e2d5256cc1be32c16d304b523d6f16d08f96a544ed2e411561468d8b70c2323749f16a5d8304b51f637597354c3)
(br 187
(k 7 12 0x2724245d484b0a1a534d8b18b6348495d10931c869912c2495b304947190d71d9d58c1ea3b46e98e109674ae8fb0cc9323051f3c486ae6c085d4fb0788e32dece8c283c5b36747db1a30a86a120c112e71a4a528d1834c6097543c8ab8e0f1346ae9250d51752e4ed41c332305a30b9aba2d4ba8c169c5758b47cbb)
(br 232
(k 8 12 0xb73942d6529822f4e30fb2ba424f10bd43438c7889116a2ba434df2e41e2b998f31610d3245eb461d62d44245a9e20b53242ba65cc6972609bed982e4df17a182424f50c116a78ad64f823ce516a3c42ba60865d435d49c9155b4ae8614c8a2a869be5c85aa121e24e43c469aba182928534ae9826f8c2a127a9aa316316da9b70608e53226356f425a31a336a67d630b91f63d42e4df1973ad731ec172424f11ea10d32c848fb3ac2d4df72c2da534df304ba98111ec598116a5d51f22aae8c597532e9282e6c08b9b2ece90d0a15d4c6a12d98848e31152e437c11acea127aad658816d5bcce96a0b5322509aa6f8fb04b982424182509a67a85a9ca0b316a6a86a8b91752f50706a8bd16a5b4a1316608598c796f32e14223da3674cb3c4c3)
(k 9 14 0xe11ca22a394a89ba23c3743947691eb08608ed1ea1be6e98e0dd41c5a8d49511426583b45a942609e201ac913749f23e454b79ba23cb50788ed1ca5a9661755ccd1868cd9a3ecc8304a89da3c58b15d15d2726f8c796f0b547ced70ca104548388f62ccbaba7083c45a91e0bb182d1a3e16d63cb98b9b661e2305a341d2717331634c2ba30d993c4142b592554443c7886fa3229a3b4a1304f50788b523c868fb047858b0a698fb38d090729632a2c58c59970fb212528b1976c68685095c472d6f2a231a65d7568c1ca5447d909645730e5b1a5d4b9ac63d8d19632ea62c68cc5997212b692618d23e5d42d470ca15b5a31a93421975bcb0b22b98d096f31a5b58b30e0735421a424728f61e2435b304259d196b79860454c16d486b3e32ecc816b18650b4683ade0e56d4848b5b4e36667467c75b4ed282ec8b14a4356f36eb9b2236634e3b2cbac6392664da90d68c67486ade33a4546651f21ab580c33c507342d18608d306099d68ccbb32435b30c10599e283ad6b6b1a1860b5424b18c11ca1ba3945a96f30d9d1a72ba664d9b220618ee6742cc7db2e0dd6d51f31c23e8394d14d304f114d43573604182434619a5332788c68c33328495107cd8d34ae38c699968c665971b50c168c78986b581868f9da3743046e9151e2da8544788b568ccfa1ab18604a89a721247cc70d3aa2424d518134a5448f9e20f11d6a891543573615bf))))
(br 131
(k 8 13 0x1ca6985456f15122a6a9ba1093329c96f3c42ea9386e8f11820ed33a50a124556f0b305d9222ccd50912ea5c8c11e2ae8674a198b3c46ea72cf8374588bd1cab78ba8708a89eaae8bd1510469769c85448d13e30cc13b4b90e50df0d324472aba0a1394baade2f233ab58ed70ce3837459a4ed3ae6173614bc8c8985664bab66332384c8b060a15746e8598a10c31c2b7b3a69d8b544d504c97630427c508e1966938544ba96f5aca50b31223041913555118b4e4488c1284c30608c5aa25d4ed14331633246aba5c9e287842541060a1e22a1827a9a65c85bc848394a1166939a60b71662e460aa21be8a862cbc94272a1e6a82a23055d3b4ba8ae9ea18b172458c130c050a72cf8c1adecea120b5a826a85097a2c45c82f59d30d273c58d)
(br 147
(k 7 11 0x434a08b511f18323d3924a11eb0863c489955cc1853c58d10d3ad7524a16a374434eb584cb181072d8d1d6658c688f9cb5043e54f355750508b30b54347b10d53c6d4e59b30ed2babb8768a8999504aeae68f83ac7caea47a7218e2de16d2e6574b31426a9ca21e71a4ad3886961694ce9752da2dac18f39a52de67d913546582ea604b5181304ed06a8cb47cf16147283546eaa231a9c8c685a8c119f6fc9f0cb30c3745a9aa768e556d6b)
(br 187
(k 7 12 0x4956f0ce90d3169c94d82c434ae9632de2c22c68696f3ac5bc9cb1a6582c6658d529eba8604c5abaa683d55d1ca4252505d8d31ba358b311f43c6a8ef21a65dab2c60b343c69b965b8879631d618e374788d30d31665ab961976ac67c21a5ab566a98b2c6498a631a56ccf8c68eb3ac8790d5049290918d53dab2c63da72d38065d7533ad196a3b51f58d43)
(br 203
(k 8 14 0x31a5c90969ccf83c46151f232c690d1d66582e4162778c331c718f13041155d4b195d67c5d4b79632a2c69aab5831ca11e218e3c59d1f60458b72d67796a375151e70d3b1ab6975354788479d6d58788c75b4c09731d6d382e49732dc347c3b4718cf98d3c475a1a9c8c09632ba5bccfa4a1d6342304758708eb4555d05cde72d47582e46e8eb5d431c75ae6e183747caea6059f4e431cc68789d6b1a860a12323247da1231a31a37467cc68dd3ed7505b4d51ba7da7208b3545888d1bf1aaae8dd50d1516f09c95d6d4b7b3e928634b70508c95acba8d54245a8648b5175116a1a2a16a1f6284638508c32d4d505a9752bc2d43025d4b5284c337539434df)
(br 99
(k 9 16 0xa6b560f518257583151186c582ba674d28c147c86b16b182dabaa2a58c4346098b4e59f2deb58534f51ba29a4183746b30cb58529f61ba2940d661942ce810aa89392e4848b507730c52a1a6f807b1be5889f604ca8d59636cd7306b3865ac505630b11c3354a0abac582957531635ac088aad6cfa8614d1ec5346a94160c316e19b30d51752ba30ab1b060c115e9c86e94d1ea3c5510709aab1b168f99f03ed3967cef5ac0c119916ecaae65e41063c8c111e356d996b62d5d11519f2c6644caae69c8caaeaa1860d9130a2d65bd9d1f6084b22508a5434a18464b910d29a508a51bab988f37dd718318515b29a508dd0ef29ebc85bb3a0c343c5ba1ab585b4b594d16b67417230c990c328452a1ae389c9ab2a2a79bedb8c596331a5d4b78c68a896362c931091ec1bea782eaa7b3e4781829c95153c8fad627231ab59252f2574b798231a5cd393d4849aa2ea0d5182aea8637c1a6c88b51e29c83d4d506b29e2c67d91e37db31251be3ac5a9091ea3d85c8d32c6304574c68e34247aad658ba218b1813222c63dae618234cccada9c8b1a9a15d332316c6a725bcb1ad6067d3953c8fad64f85cd392de58c2a27a8f62c64e4930b195108aa9e699c20d33329c8c5aa27aad6424d56fc15d1bab99631ec272544e11ea2a258cba9264241f637c5a92a143574868dd2644b8c08dd53c7b0ae8da1f44e478909434b172c1723c46e8b50b5384950b1951384849320698dd4e4a8a9e3868f93e2725bcba9632a22c61ba62d51384849aa11557462c5a9911e29c96f2c658ad6d68bc8adade1d6b99850c69855d4575431514945d53972c034d0d6353918d322a8ab66156b505a7)
(k 8 13 0x1510c11769c838d251aa5c817a9c9ea23838ca116a434df0718b91cb6b55d2a21a967cc686f8ed21a3e471b0233e6356d4e54f0498c11961d63db5a1964e4928b95040aeb5a8a9722a2529aa7786a82725d4a1196574d521a5a850c505392e433a6f94d2865ace30970df284424b792216f15e508cb2d4d504e5c337cb7a1ac68e58ba9615bc434b09732de2ea5bdcb63c4e4b794362c17222dc31f6c1a1e1c65e43b42056f04187b1dd732d65bc3ba1e6a8e328414d544e102d47717238dc737c75a1a23c1aa5a8479d677b6e12e6ac4245c8ef5bc38c47ac611e7589c95d2c621e6a9260c16344e4b791a5748685a9aa15d50c10d6047598b5cd396fc2d4b190f0eb1ec434b116f272574b190906092a7591ad684e4b7ada0e31726f92516a468759da7cb9623234c2ba7096a1fc16a434b10e3234272424b5354a0b1a07a8b976d1f43d6b69cb7)))))))
(br 74
(br 131
(k 8 13 0x1ba6380ab57479272638d33c455c2ae5ecd5574928df304214928ed18215609f214c91823558b54419f574c69a61a6304f517aae9e23e47782ac46a721412ea5dc551392a25d55d3c4ed1be5c80dd1e53915d45420c768354ab166c5aa26385358b2721aaae91534ce10c508b1be6a8a68df34c0c72845c8b343c16670a3ea885ecf51be43cc10699c237d150ed10f1225586983c8d32ad8b0bd1bab08a88791821ea698a89750a51e4dd31d3930c0ab37476a720a11722cc638c9384176ce9daa88c119d0c68fa2451f0dd5042ac508b9192244ed3c527)
(br 147
(k 7 15 0x868e32de5a9512c22ba2f47198221a6b4282294f11c6598c09a51a55cc768f219c5785d8fa6059d1732d6d48e258c3b4758e32dc574c116b32258458cc0b3a14f3227595b4348f4e429e788a78ba8ed199322aeae69c8a094f16eb082e45d9daab82ea6e86eaa2364608544b195615e644b33c4aea3eb59aa1224e416a31c2985a95d23c7d14a10d2ba5a96e16aab9c636525)
(br 171
(k 9 16 0x12509293e1a15fcb98aeaf66a81a6364b31826a9f2d98be0ed24a7c82cc69ad66ab1616b3547891f24ab182fe62cc111f16e69aba1aa76aee3165d4b18d297522a18b08d364d558cfb1bec6867cd186999962c6fb42ae90d7443041f63b5a130a2f8c28bf9856347690d58dbf0df1da7c8ba90d31a1995cc3058b5742ec598931aa2dced5dcb90fb2ba5ac3545a869b3e16a3748682cc5c9b26aac6df84086aa9a374f905ab0263431d632ba34d773843e4df97b2ba04696a30a6048b176b19510b911e27c588ce31c1e45d8baa3e24d772640e59a33ec7b1265759710d2ba4648f2dc16f634ce91a57427d0d05c8b53ec2d50d232479be07a8c898b604baa32ae9827587a8b50ed1bab0847869b861a6929193544956f03ec8f2e42446c8b549416ab78b937c5749c822c29a3c93e879b26a8ae06fac22fe5d4bd9aa3b82851f16a4648f25c30432e6a86a8c154430434cd507a8c165d996fd1f23203d4a1684d32322d52531cc3)
(br 99
(k 9 14 0x50452a1e1e2504bb8d958c3ac788718eb454a0aba1d62d45e4c898b534b0aee14d384759628a9512dc5ac03d9c6d689f50c61aba0c3162b585897750cbd0579c630c54435a8caba7a8eb534c11750618fb2826c88f9e2b18cc8a1b422fedf8b70c316e2bd4d07a8e150cbf8618d3ac65d457a9a87aba1862bc3ec8694f2f22f25751f5fc0d68f95b5ac3ec2bc5fcc35e469c69d1f5740b75fd0f06959d31ad986eb1669d1f5ad4d544d518d1915346e86197515e0d4986ba8af5350d05d597342166c6b9a1e23bc34e23d413d59107d9aa504b715d18223cc09a62fe5acf11ba7a8186bf97334d4d0b5b162ba2d57f58dbf0dd16b1f65742bae1a9a4f8bf8644dd5ac34c8f182618ad8c6a9a6a85cd5b5055147c30c0d6578ed0fa294d516e1c22825dcaf16e304710d299917b2fed085fcb317f62d77354609ea16e5dcd396b0578c32843d4768f22ba6eafe36e2dcb597734eb9a9a87a720ed5d42d46cac61de18134c5e4c89827aaba03556329e7a8af20c5baa22c667c5d460857966173574bf9813d5a12b69ca4a0ce97932ed38b916a1062ace143c1b2558b916a2950d115050a1a1e43648a966e38771512c6cb865d7518221ab18ceaba455a11c732e1e403cb0635a1ece825c30aa258d0d4e4c31150b91251c32f64f8d55745ac5d57b5448315124a28230c52a1a3053953c3245a85aa1a0c1575193acdf)
(k 9 13 0x43cd53324357505a86eaea58cb9a1a9c8ae8aea1e37c9285a9be35421e6a8a6332479860b50b56b50d53c24a575e758d395fc4547583426f9723d475aba2ba302cc86e85a9d6ba83ac6faea2bad982d4eb07b2ea6054f72dab0388df5d59f4e42d47c8d521e4549286aa1ab1a860dd4e43246f81be8ab4221a2826fa72a78a182d4a0a1a9c92558cb90b18df18287862d511ab32e5e563494f502d4e31512f25c85aa1a6f9d6d3869d7b0b59c2878ae96a0b94546082e4df5ec5a869cdf14d182574f50d50d550ca69c287ac6042a1e6a8354b0a9a4345a9c238c35411ac695d2d48697b37caf13929a4344e4a690d2c41432c28a8b51ec11e9cb062c24991a3e4eb2dc2726a8c1060926172494bb0608d52e44e4929ea3ac970bd98258d5d21a494434972e4708eb1ecbb34d7b1b23ac34d0f0f13044e4b197b1b215d1da9ca1e6a83ecd94946769c0fb634ba9b23c4d524ab1834e8f9aa4955d1ab31624ace95d076a3e4358d12536431a65cd499d5745752543d395fc67c2642d476a3e4956316333e9ca8609116ac68ba95d5ec1827a8558ae90d2bc5a9613850f0b096f3bceb2dd77)))))
(br 60
(br 134
(k 8 12 0xbbaea2eaab8718b31773142d4ed0af14a6e829e7897249c18a5a85a9632e4eb23d390b19722945782d4eb12eab8598af1d6ba8d916ad683b5851753ac9f075a7258a4e1d62c63b4f11b21d6364b5212bb99615e2e42e45787098ea88b52ea2e4abaee25d1505792738c768b94e431416a938614bb96aab89738d091570cb0fb2cc55cb93845a909364d50a50a0a725c89c8af1d6cb8a08708b958c2e45293953c3025a8a53acc70528b30b51724fb7e16a30a5c9aaab9be15715131ce11b21b2425770534d55448a85a9be38caf0204b5354708a893916a76a4e0c53ec23423cc51b25a9413acb7)
(br 118
(k 8 14 0x30a508c50609420f12846eb3ad286e82ac61b3a78b1e5e41563e8c5172648ce8639272ae6083545c8eb2d5750b70b512e2dcd507711e354931965a8fb2e45ec638b9093aee5a9569c8284d5034a50aae2ee5a9aa31cc306189f304f50c12e55d0489562ee2f6694b1a7211a609720695392ea4f972759e28f837cb505baa20baa0e619823942a21f52717516a10733a53491574c33546742ba488971822ea5350730cf12842ac3acb538c37c5b850c8d2ee5d42eaab9866088385d8c112e7a8df4e424c5d4838df2ba5449f15d2345d4ae96e6a972878a09571861960ad9c647871b169c96a0ab16a659921562847885b91a0b55bc284f130cc5023cb538c16e488b532c2acc535509)
(br 110
(k 8 16 0x18e55c55d770aeb5a21e619770c72ae49cbb8b138c2cc589272ee0d49426755d30cf14e42ae14293ade24e25ce30575772bc2ae25d0f30c23eb58c349cf132c2cc55c1325989f09f284c730c30ca515e6f84897b027d975750f04e51f5ec33262caf1996a4baa722455d43c4e4b55dc09f126508df244ba847d6b11f574a79e20c35fc4197514f18b1a5644ba97b5ad1f5445fca182845a8a51ad6b0578c32855d05996a14d16637ce1942ae837c59986ba8a543d3931c2ec5acd2a720b56655d034ca1162ae8df3d4142a886857f32e9c8122cc942ae97516a2cc8c864551199322694aea725d4574b547cc355c57432d4f078a3e11f63cb184f9669c8ceaa25756b49c25c2d4ae9573840a137c5aaae5dcc3454d50a50bb1ca9387aaba37c264ba9611510ab97b37d152ea6a8b58244a1574f102ba2f85746fb320715746faa23593e18357493284c730d07)
(br 166
(k 8 13 0x575772a21ca5b872a0e0fb2c40af3855d464a88574c1060986a88508508a530462a727a98e5841eaae85dc599320d0932ae9963950f0e541cf117b18e0ceaba878df2bc142ae8e51912f26447d18aae9572c68a867457af2614d28c58af6455116d4e4e102ccdf58cc58af18b2ee64468415ee1b3a6450f5740fa6386455d43d393d4224598ae9391752ba1bc7d09a5085d57f196bb827c264bb1a30ae31ca56d42a2c298f1a35fdc30a8b6a2ba5fda162d570574a117b454ba9a63c50730cd5)
(br 182
(k 8 14 0x3150922a5842d4364578c31772d472a1e1ab1be305a72ee41c5ba2a1e220e43ce51d693aea09f196618fb08fad6879aa2142848f9772d413e5c88919632e5bc6196a469b21be7285ac5a9771be5c865cb796a314eb0c50d53c416b354d91ca598cb96f37cc35d470c16a285c3316cb850ade8481865ad9135416a5c9824241be5ac848c927ccaaea8aaae07d98a758639772d483837cb545410730cf516a07d2e45985b997285152ee87869ca196b3546f8c58d52ee848294e518a838bba2acf85ac7db3267421e8a90732ec7818e6a9e22d47296622a14a839beba8354cb9f241ccf9152eeaba720d518aba843d9935667cc188799f65d3907ab325bd570d518a0c11962dcc51ca3161c617287b860be18b1668798667d97355570f506658b15e6aa1ea1b421ca2441827a8c519f24e43cd52ac304304d527d070e3022cdf1b2469725d453c5b9972ee316838c88b555cd54555d)
(k 9 14 0x10f2a24e43acb70d5272604b7aee16f2d43c4544d530c272618df3d557062986838664f11ca2ae394648b52cc2d4c51c69382dc5a91e35416e9c95708f1e2c0875aa26285dd5738d090bfaea0c12ea5c8c59aa5bd570394f11c662d9d02ade72d47a8354f543c62b329c84e46086395e788c30df0e1a7278a120c73042e50f06198243c84aae042a1e5c8990c31e2628c14e4f50ef1a70c750c5ecbbaae7a86397b0c72ee2e65dd573d4f10cb9913169c99d2ae848cc85eccc8af3d53905c8f562c67c57af2a197543cd519d0b755c0d52cc50aae879cad086a86aaea0c92e5430bd9aa0629be468d55acba817f58cd5162708af50cb72ee1752e47086f986aba2a0639562e4618df1e2384c51510bf8fabc942698b318a166424f11de19d0fa5eca1166314df3543545d8b90629562cc1922e4ab1aa698bb62c2ec324264c5172354d35dc3840ccb862ea725c82844c9a66298618627cc13d4234384488504ab1f4a11820b738459927354e541d5d))))))
(br 53
(br 131
(k 9 12 0x14237452a724541562cd8b544c715d1ba2ccd305044cb167885dcab1e26982ac558a55046a98e2ed8b5440f127c24c24c558be6a9421aa27c5891e609ea0a562c5885e88d15629458b3e479de09c956698272498b162cf1314f518a384768708ed182c58df15d0ef1c2c598e11e2ac74c2f460b22778df1c2b78234c28ce97a31458b3e17a2ec558931572724f8b162cf1285090910c7091374598c53846085d8c5142304ed0bd0ce8d52845882ac93314598fa04fa125e8b1166488a0909294f149c2440d5544910bd424a10234df0c13b45ac6f8c68a89da6085acdf454d52850f08f0f52ac588c50f518a4e4609ea31470b160c13d4628bd5bc2f660870a2a6a942698639750d30c5a7231c47cbd9aa5bd51244244272509be8a9ba1b315162cf5046916244b30911621164c98b374634ba8c897b694d49ad18b635572ea5346543b41b675d50bb122535a10c597a12222cdd4e4a108b09f244c53c4c3)
(br 147
(k 8 13 0x788374718c51c4574a096658da70bbae638cb0aae1665ccb083c4b356d6b1ab2f660c1dac8b421e269450ab63e48f17506ea825753917516d4e48f0f10a51e2ba8a094f18d11ee589363c2f0bd863ae6a096658d3969c5b44e4b6b06166c882858d1992846ea3ed285a8d92cd5b0f10c69e24256d6142445a8284dd166315391b27cad610916ac285d96b17c2d46147cad65742e4ed47c1e2c28f923d5735411e4893903e96314a23cb50b555ce31b29281d63c58f5b415724cb1a3e5e4ed0b69e224a0911e2df97b1f2b58d08d2a3eab9da508674b69e23acc505a8bd1ec4785097b0be23d5738cc1)
(br 171
(k 9 20 0xb523c0f92d48f1827182d48c91e628478dd08a98a37459ac20c88ee11a6c8b6a72544ae91570c6348f96f5ac91284598a51191190ee509822ec5d4699630b32c63b96a6a8284c1166182879e218216329a5891e16a3c4b30498912a26a9ba06091e778f11ba24a574e18df96f5acd50d51ba6f942639861e243c11f5acf158c1b23c499018ed0a4a6c8f1284d31251912c60bb13e2cc63ad64958b0a5142619aaa882c45289f2326a8f10b18b123c3c49f1dc1da4956325c2c42324793e294c7304f50fb1be57462cba8c318b58da116b1a14942d64956d2ba1ea6198216323430d6d1a122a5fd5d21a6f820d8d16316b3bc718619be8a8878fb142465a1355d117332272c68cb68c68468f13b4ae98224a67c1427a8f130cd318d1dab1b421e20c143c86b1a1d635461aa2c2b7e0b55d43ec6fb1a11f2d4a89da7c8494a5069975182ae8ed24a5d83b4992ba1da60b02bb9720479eac58509513c437d6f04946fb42508478bd2941916743d55d68430a71b1a588342c2a4a18e191684c29e2608df27dd1068c8f3acb786456f1c604794227c12627d9d294c13c5a16fc4941dc3b45298e60aee16214a3c4c516a2ee22a5dc4b96a1632d446897304e335509)
(br 99
(k 9 16 0x18a788b52124f85a8a69e25887a90919f30658d0d5042e45285e8a52847a98616a112648bd0849e23ac314ed27c4241deb59396fc8785287d38cb105091e0528b523cef5fc43c778559da3c56b30cc10316ae8a529a6c9ea16a4242c4529827185c8c13b40c32f4628b123c5a8588a508f2d66198277a4a12217614247a3e1994e45743394227c489862ba3c4af212d68bb0849c21752c67d9093c4778dd2940b53bcc31c24248f5fc5349c8ae94115153ce115d2c60fa5047694f4e43649ca4a7ab4e0c11c224457aba15e2ee7aa722f22f27082d55d24a5797758d431512720b31ba8f95e0af2c69c9152ba2c615e50a1e03e9422cd8b2c62bca7941544e119909c95e3055d199386635512c65ec4e4aea4a09c95e50a1e7a8534b18b34e44e48a95d5b415e9c97517f0dd62d512c60dd58c609750d2b16a88a89752c6244a171d1f30c315095acd504b8a158c284c30c323c30a3542e48485a9096049717b30a162c096b2456313e2122d41ba2d4b30dd6749106e8d51512ea3e8812849f30dc706a9422d45c9090598d51724888f08a9ba0fa8683325447d27c22acc90223cd5284c35fc43418650aea2ea2d4609094e42e4648b5072dad6ada75745acd3855b6e3255153cdf)
(k 8 14 0xd51b2a8939092aa224a9c90f151272494879260e31f29c9512ea2c47c9ad37c64a9e8a82d4bc8df1f28a82baa18df5fd0f24ab197218b0a69822ac5cac68784e4a892658d253d472c58d4127216a16a479be7582725d5ad1766a8c105c97606e4980c1355393d458c608718f52c69c9723ac9707a8e33045d49c9630879827a8eb25c7b0d31ba454868c08ab14a878508b93043046c88a9762445286c8c11412950f3540d93d50f4946769c5845c8ae97549418d53515025cd9182508dd16ab19090365ad2845a8dd574d5059b1a2c65848685796638c1c4b192e5a85a9ba0b93b50f4e57f19f0434b547c9285e4b51328a869cd51c660ac633e4953950d77)))))
(br 147
(k 7 11 0x1ca9295d32c6a925166e08788b92c26285a9091e23850d08496b32c928c10c50f11ba3ad0d4e447139182494bc96b0c52f265a9e15d2d4385391820b33546089c9572ea604b599678a3e1d61427281d6ba9095b44e46ab1a1c68695d2d42ae4256d1a33226158d0b1a72869e2478199504b3142374e518211e2ac4585b4c6a82598c93c507)
(br 171
(k 8 14 0x1ca3d4bb21206390d424698e55cc19163486a12495b360439432d092944e49282f431d5d3bc788e34240833055d24a424f50b93e41a65c8e51820c537c38c3223e97a32211ec5aba435d14259f038c64a1218d424f56043ec38c86a1252aee25822a6a9ba4344547890d2e43c4f50d50788e36859d0a107d38c674d50a13c4c5b1a2ee86a12b18bd860b1633e0e51825d59708695d2de5a8f123da30c72de192459752e4b78c721acbae60aeb7e4c8c134623d7b1ec42431c4ba3e0fb212324831091be4bb2e2ea42462d5d0632348691ee58ae9090574e350c6290d0c51c64359f65c2e432cb547c424bd97508a916424ae8b091a434b506094d68cdf9e247b667586e8cb0913141be4248b28459837d6d23c37c488b305aada2f47291eb084e49122a5c858c848b5182659073c41a625c508f12f4598608f13d437cb531cc3)
(k 9 15 0x14a718eb172ba8628b94e457418658ce196a1c63e46fb1a43d395fc2e433e3ad4f4542d43ad0d58c374a553c578758e22e4b18df4e438c38d9f1723d438ceb5754319f0df1e25c8f508786fa2a494b90e34256308a8f5091172d6aba0f1284718dd0df2e423c388df4253953c2e4b182148f1729c84248f37ceb69c23c5c8e31151821ca1caa08c916aae8848e52722d48d29ab188a8e19aa58cb790d08695d2d43545c8e3634354b090d43dcb17b2de1225c85748a939284489aa38d6b0df17221e6a90d1c6c195e1392ba58cb79b73bc172a193965c2ba58cc192e5bc8f21a7596e1866343045c8f51d6d38868e31723043d4849aa2c6928f612558c58d3950c7a8b91222ecd518258d091c22723558d2f62ec708a51b448b3ed38ab1aa43471a722ba58c2126290d4e58d09caba1c63952543d7f18d1095ec1391f4b190d5747890d16a4e5832bd0f32c2c65a99f50c7715d27250c4e4a6af60cb3c4eb24a0cbaba2ea4e54135461872a4a3041869c8c115d3c4cb43c6716f0e510d2de579421d64245c92e17216a6a92218d58c9c96f2bae58848bb1823ac5ec2ba62ca10b532d0f2bc29a58cd51632e4b78b32442c22e4ef1c64bb065baee0c10c33c5752120c6a865e90d0879e2a6ac61be5346083bc61909284648eb5d45ad6f4540ef645150ef1be848929090b91660df664c89428aada1e238d0d0b90e230c186ce99558cbd0af0e1186508479e2a6a722da304ba9250c11be23c284b197a15e6a823c599e262a720f638c5b8758af1ea2dc879256843ad1550cb586287aad6192428284788e32bc9f0c334d4d574c70c098d2f6375392de2723c4708628bd4246eb3e0f11caa09250f52f2325095dc116ba85e8c5424608a68dd45418a2f4d31ba047a12c78b33c53930d07))))))))
(br 88
(br 200
(br 171
(br 97
(k 8 11 0xba9151ca15a3948716637d61109272454b905090e29a728a532e92821cb532c5090e3d4a68b341c57107182c588486e95d2da2d6beb32b79e204a9d6a68b31c237c14a608609e27a98e574a6b5e3e4f19bf1a937ebe96f42493ba61e22bacc8b296d07f0f225cf542472b161be3d4684a69e22125d45f8f12e43165b448b1a16d3bc6f96a2fd076cc316b683c472b169cad63320e5332b699d5840d0abae896d0b69eacc9e217e2d4b6ade8494d68c8f)
(k 9 15 0x7584248349dbf0e8a12534b7b1e37ca69d63d49382e470a1a5342ca848f50f549c8f76429a7592721252838d091d910d614eb65da30f50f50634b7b5eae8e2ada8494d23c424a5072a4a1a67d8d885756531ad79074258162c42430284aee0bf23e23e435c735e758aea4ebd8609990fb3ac6c50907795d4246d4aea4e05b9f6cc8c118d3626a5093ade362c631991ea3028480776fd814247ab3e1f6425770fb2125bc2ea8f90d69c435973ac69d27043a123d42d4424f13ac2d4aea4e1c23d443456a121e20ad3ad091ea49c8f7642d4304cc9ea2ba759272ec2ba7a847c86ada654eb65da310908f10921ad791f3ac57484a4ebd8f61ea0d0907744d79e76346643d464abab2a121ca31e15d68433263d7d4e5d14259f060a4a0728e320ca53020529deb29922da7aa12bb82ba5ab32394574634ae9821be729ea14a6045f42359f0bf2b42fc684f15748f08f0beb3e2b465cc0abad78fa332342ba96d0bab422b44e45288f634cbafa508719651c286a12438b69752ca65cc6995056aea2da604459823955d071b2e1acd788c91e6f8634e31e215ac58658ad1de1e2c083c4870cecb8fa181574b697d0bea2a634d1b3a0569c6c6845aba08712ef399f392beb5e62c8f0c131e2b43c4594bf21d0d424eb03ac6e8e547d5d0e31ca6849ca4a1923d49c85f423d5d7447ab4284a4ed98cc8e5048aba214332439820f141cb79ca7a83246f8e88df1928a90767c4346bc718fb21acb96f19f19f272be865d8522ab695d6fc0ad384719752ba418ae9db2dc9cba243a122ea394e68dd2ba0728f5705076342eab98e536a5751f49d6b))
(k 9 14 0xb70eb0869d6baa2a0c70f1182395a73ac6a443d790af1828c9eaae8cb98d08f68c32eb5b3e34e31dab06f98ebd8ba8665752fe14d62c5fca69256ada725c0c36acdf2f623e464d4a9a2ea2ea6bcc5b569297f31d5d047a121792d4568dd32c5ec6098d1aab58658be9aab0869da10e33e4648d38cb6bc1ea325a72d6c5a4a93a9e3325d42ea6f8458b70ad2ea50a0e8487186b4c6b325d42b5793942ea5ad6d1072d6c6a12938324728d542433ed7ad6aea82197356a784359743c0b763c6f96b45475ade0c765c718c688ab3e5c865d0f119454e105c8e31e269c970e311e5b878878aea2bc464c131ceb575430cb1be2b6cb86e8f141c434478ad10d2d5952825b85690d32e878bf2f472af22825745b0bd2b669c7899711ed599f50c870bd1ca3c54d0639822e4df3ac19d744871be33ab686a8284c71aad38bb9c6bc90d06a8e321c6f8ae99d664c590d505090528cfada574e51d621a37474469ccf966b686196b5843957956d271b30635752f26a8f11c6d58d997d0719f65e56b0f11ba38d4367c6cc2f2a195b67cc185b4bc9aa38c78b563c623d8b2b62fa5b4bca86cf822ab6a865e41c62e579425ab69cbd92e31a6ccbd9435dc634ba88fab60bab6662d7d1751828a9251b317d332b598b4259f0e30c1172284df5ecc70bd8dd32c2f2c58b68eb1bac7b4e0e51ba8f9795ad2753d39))
(br 186
(br 132
(k 8 13 0xa11792da8c8778e31aa5a90d10d3c42da2b4c12ee18d0eb65de31aa5942b57766421a324789825dc2fa3c4c35fd711971653425b5b32d608698233a69d5d745736055716d21a1922d478b562323c45a9825743ac2d57f0718da1fc759be10d6ac698ab37c788fe2d41e2d58df3ada725c36616a3adab2f6e88c95dc35416a285a7192102574569967185a97b31a34e5ad9f3c5270d38284c53bc2d4e306a48f74465cd0ac678a7208769cb588688f38c2da5dc7d2ba33e6850d3c5251aa06b3146a85595a332684d3997574df31d4f02b5af2eec68bd0759cd33a3e8fb0bd16a37c72942b983ac6f95ac28ce8bb8fb72441cc29777041e25e8e51aa37c5b8af0d538da15b541)
(k 9 15 0x3745a8cc96f60416a375992c28caae5041be374a0ac2107494f14e486831d7d1e21e2ab9410264b592550ca09e22829c972b181baa186a8e337c3fb3e1411e29cb1a21a17d32c6f9860814e4a52d438c86b2a38c869810e321ab696a0f14946f9861392326a8f11c652838d391e21af4e48ab1a5c89291513908a9be3f972d392e0569b3635390718f163421cd396ad597b5dc16a928438cb98158c50c6aaba788304ef30c6f8788df0c938ca506fa7238c0872f447a721633141acc08c3435253c4b931d4f16114a0e525cab9c62ae50cf11721723c46055765c2d42aebe91e16a304a098e2825c8b6855ccb6a4575390cb15d4e4c50b1a725e9e28f83c55d14a1be32c5b96f0bbb325bd575b4304ad1770f16a414a2e5391e22a4a6b2a62a322c2037cc716e5c9f623c2dcbf5f48c82e4df0df2b4c94540854e4abada2f460455d6d30453cd48ca8b69a953d393c40f29c84e48f19655cf12e50d3ac2841c6bc96a16b18d18e92966788dd0b907890d5cc494ae96b5b58107887d1729285f8e51e2374c3585570d52c25e46041ca3c4871ad1f475a722944e4604f11f211e604e54946ab4e1ca272789795ac2d42da3e8bd3c43c4eb1ba65a9e1ba3c438c7897206e9e2b986eac217a3957965432a67cc69794e56d50527))
(br 207
(br 156
(k 9 16 0x28630c0f6be98119918250d4f5f456d6d2f25756b0b91ba1ba1ecd506a9f6374e337c69d7721c0e372cd986f9790df58cb93025e54f28237c4348b0bc96d22aa78df58c729d617621a3c44b04b14f6cc5591e2f20e35e54f1ec5e4df425a70be8d5186172478848b938cdf0eb0e59b33c6be97953d4365c97056aba434878b585587b50caf038c7796a14a78a9e0c32d45b4bea32759820b52868697758c1791ec62cad8bc9811ed4f69c3025e4ae9b30c12ba3db4e478c696d0be9de3c4c12bab5831456a32284a082b541574df424c711505c986b687d8b1a2a15d305193ac2da5dd192c67085ccc583bc5fae6bb8478b58c35ccce98b2357d06f98d5ccb599757465cbbada84aae0b372c1665e5e535e3d85b4c6ab65e56b02fd096345998f55c15b2f2849ca30c758758d51f23847296a2da5e5411611af5f4b696b3c48f49c22c609991ba2fa5b46e88b1ca7082d4e10be916304f108f1c2294e549c31c628ad055847887156be96a778559ca37c0c367462ada047afaa496d21cf142507)
(k 9 13 0x3ad4d2122d6a78708424c15ac3847ab4e634ce9d369cc6afa3c50941c16ac08609ea3ac1ba5b5611d68aa861d6062db15b507425415bc5e4454304c75ac3c4a48728bba4abc91550c6354d58c1a9212cb8df0c0b4ed0a4a2fa324bc85dc7a9828ca9a3023ac4543c4728c13d4394eb0f51796841e2c09d6cb92e0c13d470865d0f5e47594123263a86ae853cc11415ac2f25ad8d084ae21e20f96ada72d6c095d53d2506e96d2d4c687297d5e43847a8b69e25f5091991ad3c45b450a1214218b5b4bc8ab39434e5acb331e524f16354141d270c90d331c788c9071ba23258b4241e262d0916a92aba0e56a45f4718b93e4cc8d98469be3d46148a9921823d46f98684ada18257458d63192304ccada3acf122a2fa19d634705a13c4648cb864a0e1928a858c7a9e2d09775b45f4868c697d11e3d8634cbb4671b0a84ae22da19d3041827596d2eeaeb321822b46ccc587a8d52eeccada2ee1a15f4c6ae661571425190c698224e788e51a71e215a0ceaee568d55f5d1023d8d4645cd7d37c6345bcc69e27aa1221231c6aa2aa48cc892b02292664e50cc9e2d091558557))
(k 9 14 0x8489c9d614d1d6b18758b198b23d3953c172848b09d65b83ac670bda725bccb1092dd770394a4ade5ed0941c17b316c0ac257441cc6909524424aea822c631ab5823d4f0c356d7b0bd96311ed38759412dc8396b62d3949c32eb185e57f5740e5605610c0ada6356b49c32eb585b56b1be16e1865dd071beb7a121d62d6b782d57f58d150728619e25850749d490664c6a4e839250584b6a0e495272c6788508c596d5bc634b69635accea1224eaea821c23ac524e50304c76056318b0d5aeebc8bba32aea9a0b558cdb8eb0d51c62e4df0aeafe302574b19be4b82b4508b94245b45c8e331658ce110a408b919638c5f88f3acb70bd9c23ac6bc19931a4bafed5a9e31665ca6a1ebb83edcf16e2822ba3c8ae94d2bc8496338453c849c614d53c304bb95d58c849e22ba1d6608a08a13325f5092c66f98e07908f394e10b68873c46fa12838434634c095d6bc664ae98147c504ae91ee783acbf0b0ada31abe90d2d4ae8574e12da3ac5b4e5504b710f1f2634ae95b5ac2fa374e117d2da788e541d274e583))))
(br 95
(br 147
(br 186
(k 8 13 0xed1862126a82b4eb1aa375611a7186354f11c61ca099354728718e57448716f324346718ccb4a325a334e768eb1c6d996b645710f10b927c619e2d090d1c60f95cd6f2cac085ecd18d1ade618b79651862e525585571630bc9822c2644d50729aa3e4d196369c8f0f11ba3e4c0830d5b2f272ad634e14247da305a897354bc8c35eccb53c42438c3547c9ca1aa78b1a0f968cb582e4d51863e57355c69c26461b4630659461a1a75aa23063741966e8e530c75832d6f1e235416f3948f0f9354788e321c75ada0d5394788e329433e634bd9da38c32cc19d65c8788ab1c605599638ced2845b4768b69e238c8f42541)
(br 200
(k 8 14 0x19d1ba3a266459ada5e47183958d2f63026085b58d3543165ac6590e5e5391812f6b0868cb59831836948f19292a9e02f25c9dacc8e34e42a5b12d65846a8f91525683691ec69aa5849114a83854a4a2f2294b6a727289c96b028454b1a142b7a0e4e4ed1c684a820ed2d69c827c6a9da122619e20b5a72438911721391326a8b93c4d30c09992bad98354ed5ac0b297276b325741732d65caba9c8f96941653b5812ba649821812d6548528c30c3684b5a720872ecb5862cb591ec09f27281ca5296b3546cc5f4b69e23665accc861ade594ed0b596523ce521c5b4ae9653250955c1ca325091ba084b5a0ad3e56b3949106a4a91aa30c2a5090569525c9da0548f92ac3e4d541c929ca1862126a9e2c685f4b9b662e66196b039456922b585c9867caae0ab9da5e50d3ad51)
(k 9 16 0x5b4bca72ad8f90684bcb165ac5e55b4e4b08634c0a9e2d6a0a4a4782dab894934c728bb8c2ba2848bb8f90438b3395cb0e50d55ccc32d6b785cc35460ba284b42ab81721aa604bc96f2d4524a09812ed090b9304ed0c3043893424698c155c31a5f5392daa48c696b504f116127256cbc87c88d0d3b1a5f4bd9aaa48ca98b2f22d669d8d2ba2f29ca8272a0e07cb02505250bc995282575391650cfab69c941495cf1812a21aa2ac5c88488496a7185a9413946c8f91d69c8365512829296e0b0b0a788e50c6a725455b09c9222e4a89f2b582a2558a89092ec608126c596f424b53b40d516a29509524a09513c424c2d4479512d6504505392942a2504ab0a0ad6156c0926488b28a89aa50423c6a95d2cc6345a976439ca83b0607c982bc8ad8f9544a080eb1c6394c153c5bb02172245515841af63458cd2b065ad81084979394634f1544394b19515052517b2b60eb31a2cd8b72c58cbd9561aa0e521d1f172434b7179282654ae9636bc16c7588b6dd83072a1222d8b0c099508d2945c89115b2f2574c360dcf18b1991ca4257b1812fa5ed6369c8f1d30b521230c86af6658c583c4ccb065e55b1f2b5a721792e45b4f10849da3c42125b4ad14a5e4e550418216f23cbca12768634d516a3242d4c13c5490424e52447882f2488893945c8f16355141dad)))
(br 132
(k 9 17 0x2c6a897d11675a720da244d51633225d49284b0c58c612d3923c2a29296305e46c93e3554f28258d7532c4e417569d392f63386dd392c65bc5d49c96f28486996bb96b060a725bca88ba8b196b4e5412dc3ac6a8e50c0ada126c29c630a524b99813165ad6f0c297d524b69391855c418525d71056ac6a494a1b35dc62cd9985744c7b025ad8d0b69736cc62c6cc56ae6e898f0f129262c4e57d2dab1b421e23940e3434c15942dcb292511e2b43ac7888f27cbd0595b31265296b3541322fa3b4b69e22e25f4a891e618a89a1354097182d99d6302c58c35958f1770659e2618d508f165186ecb461823c4568d50eb1d1332b896d16a2a4569ca3c475afa478d097728415a718f11512ca304eb435b3061b5eb590e08538c3acc58d198b5dd6f0f1544182c58fb17243565325910685916ccb5823d91047ade5682d4528e51da47996618745911921a15f4192569c63c4b794a2c6c0aee10e58c528a8b865acd517708f21ad98619635fd655d55706095616a2f42d4a12e421cb2833ea09792056f0b2b1667cbb85685085f23431a5694aa09560c8aae67c282558a562c8f19f2a2bc9aa72830cc597710e5088f19f0cfa82c58c32ac67c504a8b165e4618a895721cd51512f22a22aec5845b3e30c8f1750873045a9425c9da0674d527c4cb3e5bca48e797b544544315770b69222d4c30c32dae184789f5ec2fac18b6ab62ba5b54167d3918d3425b45dc3164f977342498c0986cf84997709f14a6a85a8bd0bd02e952768d521cc3645573c507)
(k 8 12 0x6090d5c421abb88f9656057555ca0824492b1a2ea494d90ed1aa3e48f12532c24ac68354609c6478cb2942f29c98111f5ec2f69c94abba9e272604ae963060db74e4bd829a4ba3eb196f32c4545bd2523e2b4b51e20a9494d30d515a1225348f39591023da13c4664d52de0ccb86d096f585750be9723547885c49ca2acfac6ab82ae67d392ba5bcb51221611aa5bcb51e2ba85a8a934d0730c0b9132a788b07c8c647a7232c2c6a68bd9634e41633c4b0a3e434cb5dc0b925c45a72534545612dc1ca568ae98213958d151631163050d0574b530423ce5030c8f3951502c2729516cccb15d3051f1a31825443045ab6686b220b0aca7d8c30c1644b196d2e42fabb9e20ed32ad985caf6b0a3e2ba29a0c32956d68c5357b4643925bd770d1b22605654357555ceb)))
(br 74
(br 193
(k 9 16 0x75871875a1a5cd39016a60a72cf963494362b186b4be9952f2a78e11ea5759f5ac2c617935a9ca9ebf83ad7505c8e31553914f2ea544b1a4a6f92e17b5449c8878598ab0b362cb19227a8c08b505fccbaa25050f58c2d487b167081f66faa210d11ad68f953443c654c595d465393acb71392820a6b42869390c5a721daa4a3e61808f2c6605396fdcf16e10d1ec6bc435c71acdf3ac58c545652820b7544ae82f287aa257563354544545812c66f857816e37d8143d512c69c9c211f2a2b584655d2a2a682d6c58df34215e3054d43c654578c130258d1f4e4f521a584c697567cd49953222c68f870d395fc6843329c8baa2a2822ad0d634df0df2d65fc3d4ae9631121aa504f14e59753cc716129a035670af2ae9632eaa68664f51612ba7090d1c63ad392dc292b195d29e1ea316a79634e57f5dc57434a9c95d13962cc0b320c331c5480c92acc743d8b54457466478a720ae9e29c9820494872ec49b1630c17631d8b2dc04f86f282638f143d8b4e5513d50702d4c15842f2654a08a08f116ad69812ba8f90d4e408f96a60ac228256c8695d4e40c6b16585414e52523c2a25056109116a9283847196a32238423ced1c6a0a725b85b82dd5b1f2a894f0ae9753541e260a9e8f8354e11912c24c9410c89a93c55b06e9aa16a4786d4c8a9e5cc5458b2acf94e56b04e55d1e227212218b2e67698eaeb326346641da5cb0a585755046081da789393323c8c15240f12ccc718218217631cb29da0ae8c91f47698e7096e0ae9ea63831e6959d316559da15d28230cc737431cf14e55141d27)
(k 9 15 0x7698d0b543d7910f141141684e398e1b2342bc981282cb97750c3b48696555c0d95fd0d0b998e9c9410b52faab9861cd0b28b565d7950cab8644b0aae0b73b53905c9da4647da86bb856cb51b255c534ab85dd432ae5a8f147c29a50cab95a07c92ecb8c337c5ba1e29a8cb2a1be2dc5e4ca95d69c43c6f8f165c1b28687c9771b27d8c95340f66382f2568d917d575650ed1c67cb2e5dd430ae8ed594868cb9a916532ab08d882d4f9654aeb22d98d498558c23e435d11953e57355d813ac1be2a4fb10d1ba3241bebea32cf8788a08f91869c8fe17224a4347ca721e28f96a0c68d91f29cafe3ac5f48f1aa45492b5e5e4139204b5192869be10d1e2758718dd1b23c46a94a1c63c47c88c90d18cdf11e75838dcb156cf8318e31e243972a189c8d510d1823648c837ca09b2d08e888c9aa505392e42ca3e51904f96a869d6d392e0bfb1a3ad39025d3924acb97f6aca197b5dc2323249f0c9594a09be22a718ed2e41b2c09252320d6972294b297750c294df455a1050d77282718f11aa0821da37c7d30c25c7d8f1232374a504f9412eed78d497750c30c5a8d32ee3c50d0a11be8a9192e5390614cb99171d6b2861ba2e5a747c19f24c535ab2c6d388c9be0b28e5b5acb8f65dd433acc753c3b43e47696a3744941a9635252ccb58d50b524ae89e21d61a9342928374b513e10e7ca72355a71812f2b5a9e04f9e23247f0c91f22dc3c50743c3546183d9c616b4e4649e26386084f9e22dc649d6a886a464b221923e5730788b291f6cce9b223a23e573604346ca878a4a0ad3acc35855702d4e31baca8374f129435a7195d1af23e1af4e5793b4b950527))
(br 132
(k 8 16 0x15a6a96d1d118e3548696a0ef2d4639a61a16cc2b4c705e8ed284f105a96d23c50ade07ccad37c788d088688f3adb36440cb11e5e9e2394c37443c42b5190d9838da36845b91e33e19f7458d5ac6159f38e76d6b2e668415ad0b661e2e8b2ec89aa0ed6440eb6cd91294c0aee2ee1996bc86b66b2aae1e21e2c686a9652ee5a8b297702b471ba24f83c50d142bba721c63c4bb9960ad2d4639aad383c4305ad27c33e38c56b2e31cd55ac20c6587f0cf9923b435ec6aca1f66ab2e041992568ed1aa639bea785e8b906f9726a8758c70ad17a18e615ad27c675653242f455cd53ec30a3acab93e21a614c31aa78aa215a38c0b532cf11c620e32cb582d4cb53cc8b5e3e8768d514a1962dcbd15a1071aa32dd51632dcb523c31c6a8bd3ec2dc6f96d0b51be4782a4ed16a5c86f8644b69963b58d38c37cc728541)
(br 147
(k 8 13 0xe3067c8f3946a85690d3b4b51ba325813b45a8e51e29282d46e9f29c84e4b53543746aad60b29793947896a1e23958d32d4f1a90f12e4332618718d09e2d996b6446bc1f2b99d30f16cda10618f95cd6f15d595810f11ba494ca9731950dd685a3585570eb1f21f261428472a0e878768b90d51f2719a616b4e441ca93743246e86e8c2b5a4f8d484c8a14e45c9860dd4e4d53c5510648b08e33947885d8e33b25e8839baca8324ad1e21c63c4bd0b518e6e94a1ba5ac1073c4b3324bc8838d5aee9c815a284e523c718479aa7cada0bd3c47c82d4788a96bced2e541)
(k 9 13 0x37d970b096a8385a8a11ba1826f98e16a354f91aa5c9f265cbbb323323e5812de34643cad152152598fb6848fac2ab8ab9390d0a322a4f121aa686f9972ee0b5584b78f10b943d075043547c81aa869be3c59719524a68d771971d16146142b4769f232eb2b02ab85485aa1ea085b56f21e5342fa3c58155cc358c1ac2a460d395ac37db708696a31c4648f060b6e17d3a29cb3eb5837cb50fe65b2e5dc3566588c8dd16a16b1965a9e20ad37c78a1a1ba32c1ba3c5431963f9c6cb83d82fa6e8f6cb97738c648c11e2354db86e8d565d6b31caf18d1e22d423ce188f9156341c69c91567d9709cb1abb850cf112637c3248a8c138cc7294434455792b611970cbc90d1e2c684e50d2d45746bd63744778c3282575c31191e29c9152323c56b07f0d5464df67cb51e25043ec78aa246430cb537c505af1e29c88ca2ac6b2e34e34edb86dda7634a1aee1411e29c8d68c330430ca0b6e24a305970d697728258d3903d9e234c71a4ad381ad1edcb2d6cf8324e31e2cb97750c504648569831868c9be63972a785a8a516e1432d48f05aac20972ae5a8bd3c45285b44796a8c84c89c9572d50d1926583b472952324394a5087aee21eb29412f4e3069cfb2de0aa2141976ccc19c64f9be6487d8b086098e5aa3e1435845285046fb4e55ce343c2c2b68a50e50f914a6091e07b2826498e8c86547917a3045a8548bd3ed0d2b4eb))))))))))
(br 124
(br 158
(br 147
(k 9 16 0xc597d27c8f17219a3945c97e0bf5ac688a088b06ca825e8e52dd610599ca0728f2599b2484608d102cd9936472a8214143c2cc2cc50a1ed38508b32825b8668c123c28417e2843491e76a42ba8c48478b334cd915e3958d18219a30575034c7d1862fccd0c1365691910bb15e2cc509ba59c2c6bd85d5c1316d38245c1644bf4856b354354d397d11e39408f364d565438c5f8b704a9952da5f91e76835455b4e6882fced0ba9aa694dd1eab5a722d60be91e284d53b41762cc619aa6e862cd105d9da2f8b343c11e618990618c5afa478ca8cd06690ec58a1354ed2fd570a89ba3042445442cc47883394e134c1661122445097e728394b195162cdd22c2a27a82cc558b73547285b9ea708fa16117a09f284378d303c86f2ccbf354d90d506d122558558d51b2509ba6183945d4a112a5582ecad1426a862d512ea284b905d4952a42e4c10568a121c559ca1992ea4f8a90712accd2fc2a4dd3b4354568b90b91ea354910ca9023b4709520429667a87a91e2b4b082cc6f0c1966ac96b07b2dcd5364284ba85d4a115a1225f91e1992b42da16656aded898d2ea558b68c89652dad88bb09104a96e70ad65d4d50e134a6642ac54b1a5d5613954141c5d42ac634d536438c478ab16d31a5d44394211e31a2446c8a92ac354c6975285913941425482a460afa9c85bc479523052108f16608723cc138c0de2acd50c69aa619b216628448850891304244718d51590c19756bda907196f2fae0ada4782ac9128591394bf09cace166284b720e2de36416d2a4244a1644e51690b49822d66cade1823957d3d48f05f55704f91e28459ad22d2908aa0b312a90813e2ac911661f56b16e6cb1a3222fa284c8b1a2ae9c9ca6a8c798d2fa304b909c9522ac062cd54e491152c682a48f5a4b71c30cfb6666c8f55ce334d25)
(br 131
(k 9 16 0xb18be9592c66f8ba9633b43349c86a9820d51ba509a6182a88878909753746c85f8878bf1ac912b44c8a11820c8916509a66aac60d543cb19751821565486e9a6b69860cd186284d306996e30c364699660b734c8f5bc0c32ec608dd27c244b704692a2424c843885132699660c31e4488b705b9a618d2ea4388f30cc10d32ea13e608b302ebaa619b2509aa0670e52045ad9f17c07696b1aca1304a88e519a0e5272544811821821ba334d31ac3762c0fa6086686a8b1484790c5aa234c6d30cab3d41ea908e52a21692c25f57b2de3e83042fa90942264d305997e2a4699b22a216f2acd30d31b2509ba6182a4ab0cc98b2da1422458d58cba9aaa08a596304798216623ccd5d416d5bcab2c6142a59ca19a0c35ec8f0f512215a87956a89da8981eacf9512c65bcd305495134cc3016eb49aa6c951504e1121076a26a8844ced3042b22a2304f519a2b4df1860c15d45481f58b2cea89da878bf0b19da1132b258c459751866a8ed30418258cba8c33d521284304ac96d19a2c616623c439be204a085f4b28aa30525021ca111e609867a8e134cb9)
(br 171
(k 8 15 0x1753b48f1720c58c334c11e6198b3ed65334097166618b93556317d16b0df16e5acbe9722fa5941bc644e1b46ba9aa69812e619aa6e9ea056ada618568b73ac0ad65cc30b73ad6f03458b3ac65cba8ca97d50cc5862cb72cd971a27a8ad37c2a41851ac5b8b362d513b4b90c5ac61be1667699a32e18b2ec2c654485176598973b42e45b8b3344f509f0d11765fc15922c6712ecb8e213e14262c5d90e699866aa1e0c30cb827d97564df16e5c85c8d11866aa1e0b695923c4c8d530cbf2d61aa30c2dc7185b91e759f68a8ac81da509a6394394284284d534d910769421427d9820d3355630bf0a11693545c9a6ac9862fa05bad2ac8a598d5f4718b29692425f42fab4b1a6a85f5212e4d33d525)
(k 9 16 0x1150df24a5d4a1ac614262c478354a1316b69861be75822a6f92518250cb918d286609510bb62cb18c32fe878cf85d8c362cb1a426a8609c618214b23cc303045c8d66fac6559ea3160ab3054d11e32d13034cb49ea9283b47594214215a7dafa22a2b2174d32e42b4608b92423b4d537c1427a9591d60a199623cf52265580b49752a2908ba7a8aca2a3b4df2e428432c5094358c4e4c6876a1e18b37c284ed484f50284df454284a1a1eac9aa4bb2e22624a5ac8f0354479ea92b2e2263acbf0d51631ca2d2608d93d45c9211d604895a668eb05c8cb966172384a1634bd85ed8b15ec485c8f525cd3454df07a9aa1aa578eb1731132acb78ee0d56757f07a9aa58c1631ca7a8cd2cc1567697544d7f69c58441818d611561512725ed6115641844cd56747d0659562e42147a91315e504d52843d45c8b4b165d4758d68cb1a2b1a860ad334759f6e387582caa1975334364608cd3d4899560ba96662cdf03348a96937c76ac63ad432e40ab116598cb0b91f633457aea1ea3354358c33ab197544cd565d0f2dc364b48699825d4624ba9690c69aa9c9ea0ab1aa2e5695642b46e8b919a3ac23c0ba5ac5b9721722bc598b7354d30af1666e8b681bc76b864b8b72acf548415e5ec5cab22f67a85588715e708eb454172ac85ace33d434ce10634d534d251d69f8196ca9722722865d430c658df354196618df1da55b622ea5a5410598ab37cbfb161751a26f86f865aea624b9069aea4fc2cc5589115ea89aaca9ea0489827a8cd0ed0cd22a6f9720c15d4c686354b27212eba9862825a4cd3556d0544df1825c8768a099612e334df2ac2a2768af06eaa2ca9413555943d67))))
(br 138
(br 171
(k 8 12 0x7d2d65f4b688d9631822c64fc8d2d55905896d5640c591a5a82d4875b5594fcdf0534c137c2ca4e4bf3943545cac60bf2c4166479b20b52cc508284d5534df564c304785b861af647a72c897e0479f62d4b70b517223cdf564a5830223c689c6a69435d4eb14b29254452ca88b53ac588c114230c5aade4785d56d1594fca59512e43242f425cc119212e58c17a2358d2da9f96aac8928b552ce33d416d31647a9a0d52845c837ca68bb4fd1901c95b59546d43047b165e42e467c4391e38d6d4fcb55642da16d2d45091e1792854d46d4b3840c88c15e51b0c105c9beb087d8b546c6aa7e04f97223cdf1f632a1666a96aa1ab22c2a885648f0815841662b45b9b28d8569aaa48618bf1f608f13e5dcad3542d6458c30ad3ed1b534cd)
(br 179
(k 8 13 0x17d2da5d43866f8bb9aa494b0ad2066aa26a9430be9ea2e52552c16a408c099f5ac0a12ac6a9be2fa2f4e35640d12fc5a8df23c0f660d4f38ceb0b691a11e2b223cdf16ec585b54f38cf506a81bedaab246b1a1be5ac16adaa9ebe8558a11522d59915e358b5b122fa1422c4df0b15acd35b4e14e41a6a78df025c8f53c08f3d49737c2645b8668ba97b3d4df06f8b734ce104c8df16e699893957d2ac09537ccd226344a795a37c5b9d60d3264549c20bf3ac898e11a647829e6f99a15a898689c255ac20ad16e7596d067cc5b1a5ecc115a7a86342bd750df5a487030575324304d315e4ba9e718b49391691a6a78578a888f2b4cd14f1a22dd130bb16e142728a595e5442ccd3384d55340c596e16e4b8d996b16e579c67a834464a9a2d51318d16b312b685b862cb095e6456b534e10b71912bc6c8b085b9436542dc354af5acb51f616d2d410621c4bb1609116b3125a95ee3b1a364df5653f)
(br 187
(k 8 15 0x38c2b46a8b91c643856416ad5a9e718d525c2924e4ab0d524a272618ab13924a1762e427c4b9866ab664081ca384ab1aaa6afa0fb0fa55825c55a9e29a4e4d9284488b918a619aa4955919c2fa9c8244508d62ea4e45f94b27c30c5d8ee0bf2966192e6a86a97235671afe1611c63554905d4952422fc898cd2ac6a8e353432e2fcd107095917e9c96a4953f2dc0b52b4d91aa0cc98b53cab1b109752c5b99f2b2719ea3ac296a685aab27085d4beaca58438c2c6be9aa2dc92975564b950c04a99a6c8e1534385390d12f216e898c919a0d95b47dab29f8192b4a960c30971566ab1a365a72eaa58ba8d55a4c097b5641c238830ca115a2d4874e42f2c68688ad64419ac697b316be81c6315b52f2c69811812f6c8ab23254d53d1b)
(k 9 14 0x2c6046ab2a595153c0468d65a98d564df02b2509b2a78354a6939284df30c2a2a78b5030c8f37c1bc6487717d1512ea408608b116aac91ea79560df564a897215a0852e4608b69392d5590a1a9ea59c67a85646498216353c2c6a79c68da2614b24256543016abe91e15a2d4e353d390588ad192a69be7580e135471a7229e92b4e2fa33e718cd09cafa334e11d6a1830469a9e3345a8b691319a2724945aafa2e89c94903f9423ec668548b9162334d316aa79023251b07595a33a5f44e5212da335b92b202bd8b56539292c6850c508fb172ac850cb932430c458d3204b137c494a8837c43a9e3ad390f51d61693d42fe92a960a59d638d4f4e57d1742962358d02d51b312a482962c4d3242d9a72b684954b0234af53c75a72be90208d95a5b5490a79721435a4f5494c9029ea5afe50cd508f0908f523c6aa9e9c86a8e314b302d385ca86928c6868c75a86be9beac92ecb83ad7517e0b16546a84a8eb18a3d48d0df1d61f57d17a0a11d63d4b518a10e2c42bcd31f4162578c517e3d48d5b5590b90eb172ba8cd075ac290837c37cf51a32c2708b09d6be82d4e10b1346b48eb2eab68b09632d25d4cd565430bf98d0951666f8d91aab1b4e6682fe6f96b58c38ceb1eac1846cb091a1aa5bc12abd8d1b1a65561334b6ab20d95851352443cbd8bf1be668f50cd5ec898e12ac2842fcbd99a079284b58cd384899aa0584cd37d590254df564e12268d8758578eb254e3071ac62c44386044790e5ec12a2ccdf17eb199a10f58c43c8738438c5f88f3ac89b4e064495242334af226558668ac9c211e2fceb226b08508b199a0b594231559384899aa19a38489a36dba9a11e1061dcaf17e58c344524b096a8985f8478bf21c2fd6314d1a2292594565612d51369c2b2b196d226175272ac8cd226c685d4f51c25648990a2924e4ac8b92c5974fcb7))))
(br 146
(br 147
(k 9 12 0x23c5b96ac09752c45f84a85bb025b48f05bace5b4bf21c3e9ca3640b716f60cb51912fcb3b0219d31a718ed5d5650d50594b523c16ab69620b7244bf38c2de354bf36569023c871772e4ed07a96d2b27196a0ac96a71ad202d5a7565a531a33e28412e568a16342b4b55d45d4bc9610c8b4a5d4ed05a8b360d8d2542045a8a90284478d2d885b8ed6348716b16d6c435a234b70d55ad8d244bf39417ab79691a50b1b4a5e98d2545e4b18bd04f9aa0d2b22b595a2365dcbd244bf365410d517a2846742dd8b2ce15a674244ed2ac634a12542364b90e18a5f41da908768d9254589560912d2ac8b146c17d2458d1692fa9085097d564d5023d9b564e334c2bc2bc142be8fa4a85f4aca3635460cb38be9592cd6121c2cc1ad584ac92a3e9b23d407d11e5b97d60c5b42fac5ac658811e2cc912f41832cd7d2c63eab27196a1632d446cbd0bd1575f45f4ad3947682fa5a9571da478b691e635a716e55cd50ac96a17d2cc564be942cfa36166182479c64382acb595a0b65dcb19aa2ae2b45b8c096d2fa30416abe8ad6448f38c912fd39)
(br 122
(k 9 14 0xc0aae29ab48ab96a0d55a4c09752de6c86a8b50bd38d3918d30217d2e46aad209134d39050cd317d29a608509cab493956417d2d45f56950c5bd3f0d34e57521c648b555c6c83957d5a429ebeace16a608d917d604baaae1ab5f56956415616734cd51c6b49575341b2ba8a6ad2a08594ceb2e5dc6046c86ca825a5750d559d3f16915e6342d234aac9a66a8c19751a62ea564b538d392540e35358d2ea043ad24b9922c62daba8234b29c69f96a08f156b496f27e729621892825b5b12fa16315e1572444c9a6be855c69afaacb022ea4fc186be8be82eada5c8ab34c2ee4b95738d6905f47188f5655731a1a6be8559da34d7d1daac94d20c2ae488558a13b56d6042ac5a8d31572de5d4ab16a34d7d1bc2aeb694d5641432ae4b9c664ad260825cb49672aec7841d810b509511a5582e95712e5a94f20c16a58ada47ad2be82faba86257d604b518119738cb7aae0c491ebe94d5a5593940d64b8568ab5bc2d229e58d8d63cac9aa6c81da3592e41c2ac3165791a2ca5b4ac9a66a82aced38d3952c2fa699812ea58c2fa608d505a89f5f4b69a6b480b691e2acb534d7d0c586a97ac7834cb50c16357d06095676aca1a62bc2fa698af16a5e8508ab3b430432e69cb917d23cd35b55952c304579631a52ca634564c696534cd54e521)
(k 9 15 0xb505a57d1f4604b3997235390b5316354354284975f54b18153462c50895242083196408e318b1928d90e1962ac2d4e35dc2ea3445583187b2b26a9beb3a9e16a0c15e5750b52aea185e575083afa3b58152c2faba8c796d0c941d4b05ab169fad20b55b41b95b4b29da1925acb55d5412421752ee2aeb696a16a2eeb49812ea3b4c10909aa08f0cb90e689be5a855cc119717555cb55b45e8ba9daa59415640cfafa3b4c6837d7d2b25aa96c0825cad17a3b42fac698217d28617d65c870ad2dab39be5aaea1625dc2eac681aa59d4b63cb6810e2557516234d435f59737d69056b2e59cc6a42a79722d239432216b644bf5e5571691ca55d590d30d91820d9644bf12e8d8ab58c2faac98b08f196b685f4c5ada0a12d55902e5593b4be83b4a119662d6d25d971750d51cad08698c11cabe8ed59c25c242d28e52ea7694d1973222d468afa1b2394698e523c3ed972fa1a6c5b225dc1cabe8728b55642847d9da60adaaba960b52b26f8356b696ab4831eb696a5dcac8bd364254e550420e3b44b9772fa8d8ab069897156354beb2e06991ebe8d559c0d32d45fb1e3b4be8ab41c0e55f48f1aaabada0478fa5a8ab9ca17d32e55cb50a135462ada050b2e585572f427c559daaca723025d452d6d14b2c61562e5811a227252c8f63cac872afa33e58cba82fd7d2c6c6850a427684e4b696a0fa2b4769421392543b5212b22c41da5b4a12fa3145f4628ed32cc583957d2da47a964bb2e18d304ba8ba9b20fa3145f9cabb818b6ad4d2fa29a5b4be9beb4836472b4e1ca6585697d1da15a604ba8ed2fad08d397d5b4df52c16252ce51be0df1cabe9752ac1ca37cb517e34c5d4ab58416d634d596934cd54e56753cc3)))
(br 144
(k 9 17 0x3142ae61b128d96116d1d66045b41be66aceb08b6aae29e18a2d56d22618a32e5dcb315666a36b285d561062ac266a8619756415216a4b8d565c30262aee59d4f2ca1a515ab2823c793142b45f4b091e2ee65d1b18908f6c4ab9025aada15a17e479d63165ac5684882d44c97e31456aea6a8ba9592ad274e4ed107157083956c48ab85e55735455c8386a8c116a6fb12beab20be91e2cd9716d59c0ad23cb517d3042fa479a6ab8b686986258b37d7d41d6505c98205b9773b4d55d4304354ba8ab37c3125a8ab0c1354ed5f54306eb5a6540dd2ed4f3b416e76848b1ab682d4ed59408f25c93860a0eb6b1605d8ad1563c9da1675ac6f860897322768254628f229e264bd34c3b43b49519729e2ceb59426eaea6aa727a8694c306f8b702fcc3255516541be544bd992b299a12a264568cd3b41ba668af0cb15a2dceb3142dc5645b8fb334334c09513b40df1d6669132557d23c11630c19155cad3ec12a2ccb737c6299a1522daab8c096b2da62cb315aab9f637ca791307d99257830ac7aea5ac654d28b18668fb32abbafa2aec78c8ad64a8c796b314c33743022ed7716555c12a7d80c622c871664a89f324cd17744ced46c2ee2dc2b4b690716e6f8c53341592ea6face17d46cb38a8a0e6691317515a17d5dc838839be2b495045a0e32cc530cdd0c0860ace18a23cb733423c544baace2363057730ced2ac13959cdf05ac6f06ad59374569beb3a9e0b58aa5089532a32a48834d91204768b38c6ad61422ceca8910baacec78c8ad6408ba8284d3182b39773b54f01dcdd17e4888108395718ae686eb2a3b49504d0b395e6e8628374d315e2a8e69b240860cc692e5dcb38c53b4a1564c302d669b1ab385788130c18d284599a63141422ac599a6b384896e76a261be3b4cd3554d)
(br 140
(k 9 15 0x2f631e5a8c0829e5699d46cab922a88b086358316144d492862ea2b459d8f05d4c6b1e568dd20417549c254e12ee5685f97a5ba821752d42ea3048719a6f8ab8d1b162ccbc8bc8b35d54b02fc335612dd6f087362362b78938c319a52cacac25ad8d11f0d55e415a2a5795bd755042dc182468d556437cb5b022265ac2d4b76c42ae5fd7d16eb4a92b69ca0c11beb48668cba9e2d57506a9822fe182abad2196334608c365c4bb5a0ab334d55d54b18d16a5ac33438c5bc71b2e5aaea9f8c6855c618c69693025acdf62d6d0a78cd157634c10ad31a624b49cabea9205b83796b16e6f95a199204ac96b3745bc2dcdf0ac9122b44a8b7354cd05dcad0ad1ba40ade1ba284e33957550415a16f6545644195716e6a99aba8c1afaa89ea2b244c6285ad5915952c2b26f96b1792d671a7e7a85b816e708df4fcab0bb95756415a9f96e6a8ac8beaee2dd1b3342266e812a264e33d42bc618a78378b72544c9ea6a9820abab215a5b9aa2ae37d1b3357508f0b3a9e6e82ceac95e30c628ad17a2ae2dc55821cdf29e12a23cc33540a155cb39be719ea60855d7d16e17d59c5b9561572eeac8b7354cd5a433437466a260df0cd12ed38a096b16e37d672aec5862c5b99aca9ea06444f95e6a8254478ab37c2acc33d4c117d16e46c2dcd5335595454d)
(br 156
(br 166
(k 8 13 0x18a0c32d65f9ca0b72bc37476afa43cab01f559634c69751b2b39772ae2dcf50b59ea564629860489762bd5929602b26eb1a579223946cace7084296b33eb3876aee2dc18d33eb5ace5786f8599da439ea18f2d6408ab13e3c8c112e7685d4d35b4655911a64a8cb1662855930c2dca582dc9515e34e2bca15642ec694c698f6c4a08c697d5ad673850f3547185d57d0bb9aaac8a781da5f5753165654f5dc2fa314489ba3b50730c1422aca09ca3141a6ac8e518a5b853d59061afa564e518a375773851b)
(k 9 16 0x62c558be97746c05ab4e59cbba9655d7d5b441cab83558f2fa379c205d60c355671a22eaa0a4e15747c352c1967008756dad2b4b56546b4d4a82938be9d614b37c0812ce2faa592a5a8b12b4e10b105aab25b82845996a6246990e12e5dcc30479592d65f85a8fa0aca82cf8c78b32fa166ac96a43a4e0d3a9ebe94116e04b9863acbf6251f0be856a82438ab0438b12d4559c283ada728c194b0b502d48758c37cb1b2a6040ab1e4951772d55946c35459a1eba8305570a59752c6408a92d45d42b41e5072ac6aa1e0b311e5a843ab20244ad16643b2e5dd4b46d6d0bf2ea2eaca8568bf5b455cb397515712e2ae5fafa478e33ac1a462c38c8d96a43c3166042d5a946cdd17ec18c097d02a5416646a8e32fad4ace0e563c16e5acb515625da50d51c64385a89f03159f60cc6956ac8695ab3065ac6a8e31565fada15a16a2ac5697e1563545a91b2541e4654b38b3b024ab1e1aa5ed63056a36236cf8e305aadac690f21c75aea939da1272ee3b4374092d29da6349559ca587695908fab220e5dd4b1e56d01249510a6e84c834cb525423e59c62a1e3c9daba83055910712e12e8f9271e423c33a634ad1ba2a276816a76a826356725441c41c4b9be23d4b5958b0598ab362505670598af62d4b19502bc55ace93ad650415ab38b318a76aea05b95e305672960af37450849c61ad650449c955aca095916e578c143c24e59c5b9762b22dca095ebd8d95d51f1411865d476863ca12861dab38b721c3044389702ea618ba508c11e5590598c115eac8609daa586e8ab0bb18225cc314b50476a3eb69aa38cf5))
(br 166
(k 8 13 0x5bb2215a2dc47ace5a4f554406e8fe83aa2335130c59ca19a15a72a7e05684a96eca99a14f1d6b38b72d672ad2b08428cd22619a44c7b0af2ee62cb191360c0d93d5512c68396d19a2ea544b4ace2da58cb743c2dd1363c0ab5d49f812ac695650d7718d2ea5b99a544ed1630365753d470a0e16d43cbdace44d6b3541da549c617e3b4898b185ed8b2ea0b321563334244b4a265b82a563163296708ba8654dd5451341c44c1526184fc95334ed11319a364c95dd1b)
(br 178
(k 8 15 0x5dd4b2ce0b711f24e2f58f2d449cb39a10bb92a23cb719266aea16363c5a8569b283846cd90438f55d45f893849cb541d1363c46c46c6f99a2a419a59d4f2da3d42d4668a92ce898664ba96941c5d411f6459931a5d4cd46d2763c810898baa4e5488d8df33449c49d1b364c937449c2fd070df1aa58449d0712746da11612862c250d1f24e2da25c25466a4e8d82ed2741c2b46e8bb9275845d45f85fa4e1ba2fccd46c49d076848102d595585272ee58c43c871ea3ad952eeba9671272fc2fd6d2b41ad24527127175354718baa364397a056a1eb08b197750c166558bf46ccd2dce503592e2fc58c950df19649c21cc88a946c5e4a1ac65dcb50cb09720eb19272ee7a853cbb81c4952ac6f88f16e6a8bb8b711e37d6128607db1a16eb084aaea5c8b346ccd1432c20d569cb08584bf634d8ada5d42365999a72833a6358b2445c844cb70ceb166456329e8d975544ed)
(k 9 14 0x2b46f86f823c971f62847f0df5ec95010e6f8ad58c23c65a263f85dd1b14f47ca90309aa46d272d4069aee1729393e2ee156368a192743c9516e6a8df01b5272ee558b3177049cab1925c8da24e5dc5b96a4aa366688d8ab1aa23623c50cb917723e618eb08f91e2dc6aa4e5a83548d93e087b3a6a8b717b16a8d92a668e55641cad68cd0a1a3e49cdd08388f1962dcb53b40ad1be32ced2d416e6f99a2f4b90ad16e2f2615ad19f2ee768bd0a10e516a4aa4eb7821ced29e11e2ac8f8106d38684c2b4ebd8ee85bb3a4492a16b3229394327d0f3340952accd364d50b738cf51611270b346cb09aa11b13e236a7850cad3aca908793e6a8448c9047972284334248c920472c896c41725844539211b2b4479020b92b4752a43544788170450bf237cb198649c898cd6c430c6686aa4e192bbb92308296568a146c226508ad09390e58cc319a52cd51c63c96aba869852cd558c2b42b4b5052d0762cb397750d69043c9f11e5a4d52de20e20e23d6f1c65a4b50b70a1354d95d4f516306f94210e334d50c315e3351f1c6ba8b397750c5aca185b8d52cc658ba9692968fac20ab3d4ba85f8ab0478d521c48b220875d43b4b597e5aa4e83850834d6b0b30b50b358c69ad6d897e5d40a1564d52c2342644c1b621522841ecb55d4870ad16111f2b4599da23d752b24385ad272fcc306aab2708558ad0b78ed6c4913351b3956d)))))))))
(br 118
(br 166
(br 137
(k 9 14 0x2845588f39466c62c32ca111ec4aa207184890f2ad89544b28d52dc18952ce50728a96242acc35450702dceb2eeb68bc8972da8d88d86a91b5d4cd0d323616e66aba070ace5b90716705682c96e54b4e718d48c6a0e1225ecb746d5150467cbb96716e3ac43c3acbd8bfa1ebb89f856abab39ca0a562416d28464b12ba8bbaba1832f232577604c117b0c08ad2a4bc828462982d495943c152758265a92b21812b45095218a60a1e5b830456a1e316312708c8ab2bdacea8a1a18221a46cdf19623c5585091b292564c31610d095b5d4b18d49635450d1562da53cc5a36c482b50f236b288691b1560609268691b07910aba8d495954412a5489734d0d236cd8d211b0795d4b195d564a49aa3025d4a891b2c6b296e056d752f658c669aa33836666d81434558559823121835d4b198d564d55fc314598305754346a96e049ab6db97b46d770d52963242faac94b025d9b2d630c5bb72192b2af66986486d56d352868d55d4192b08d49594355159d21)
(br 97
(br 131
(k 6 8 0x10f565511512a41511b4355570f25f99aaba7ab197517e5d4a9624bc949151564f10bb98b25446cdd0ba8e115263a1e2fc17e528c53c539)
(k 9 17 0x2543c8628d34842da1aaac8eea588708daea236ac837c60b3e142658cf91e11e32cb197e90a9e43c0794e49e95a354624ac9514945441ba9c8a92b460ad60598792a50f12e2426e9be09f29e5b43f9f625c4842943898307917abaa726ea3617a3343c4b31820cd1be3549101c46b1e48d8df2546095603c9ba6f8793341e5212a212e4789c8cd0dd4851b182388559de5280ba9ba908c1225892922da1915f4ae95121e488be98207f1a63a8baafa5445b50f1e5392b437c608569a625c54421cad43c78952d38236b6a823042ea5590f3345d4a59e22b252c434691a2a88b191b01e4bea3e43c8692aba81ba3894a182558bd5645fc58d1b52d390688b36e4789490c09912eaa78694a55b5391811752da2dabe9810f423e56858d4f46c6f9ba3c589025ca547c478b317aaca42db98e2da1e2a58788c15745d4b6a421212b4a882dabaa42544df2a40f143d7531a544aeaf20c16ac6986e8c702cda735460a1ea881aa304658c52ac1a66f8c1032c7918cd528521575590629755b4ac82d65ec4ab1a6986ab560a535463aeaa78ba8c10c71e26946a8b5aeab686a8c15650f0d50791a616b2feb6aea63a3e0548c16a54f0e52eab6831c4b94a2545eab286a72b385d4c0a421953126052124ad58528c09756ac1ab152358b32956743c4e41ba34cc748443c21c52a1a1427889730457443d391632726242944aab2909aa2983043057d43c3050d0c115958d255fc3c42946d1221fc0ab25c911e4cb1b32b218e668c69753562bac5be60ad2ea5d84e5ab6048718d01e4d31524ba428fa36bb85fcd501cab69aaa582ba4f8a53555947c8d8354cd0a5a363c45f9522240c13228d8e52fac08c28c89aa31c68aa2aca4a0c898e3c431c789521d5182c5a721e2a4ac62360a531c78a72524594ba8f16256d047cd50509a63ed1b18e3c5850dd1423c4beada13e08f236ae8c1684a88a162d5948557))
(br 122
(k 7 10 0x9118d30413e569a63c83026995a6e8ba95d504c70ab0b75d46085043c92a12232a644ab8f2ae9a66aa720ce9913125f5595442ba6695150467cad18aba8c1060aee18243b4e1571e4599a62dc8733e34c871562543caee6a843902568c117a056ace2cc91374a09c69ca1e159604648c893f177564558c933435464450ab20ab90a334e30a090a334b289f31cc954525)
(br 112
(k 7 9 0x34a62d410c760c9518959c62c13ec2ab242a1aa8815d32454a36a099a05497946d410b7282079574a8ace2c69e8529811815dd59434e50d30489563957d0dd09534cc70ab04398e6e82da55a0e24c599ba2f25598ea585dcab1a6aca3615131c2b4e343d39)
(k 9 16 0x18d2fcba8c681c35d5a72acc71410d5a82624bdace5dc63a1a9c831cbd9521ba14131cbb92a9c89c8f15651b08d8c1624b280be6e9aa01dd1b24c559ba050c6b58cab3c5892ca638bd8c4aeab3831c788c4b56ba9810daaea34e62dab5fca182849c8dd6345597b0bb1b9062b5662cbdb126e9268daee908565a52ea1422a25dcc9157069604302c886351b1aa508f1192bbaf229602edd52851b16e2ac2961572857746cb08d2024d4b28455a3631c9f604644236ab8c727c6aaa2aca4a1662fcbe8bb94204a8bb2dc60aee0b192a5b8c095211b1be4a956b28bb8c727cc90ab8b734c1aabb9820a10b33c4d558d490bd97f55c18e4a8bf01165ba364a9922da508f108d8c755c9f66c24a314b730a0f10a124d1b1822aca50c115b704c296d316214a11668d976bb8294be97e24423e5f55d1852fe62d572ee50834d850b36d4f13555948423667d750873169f88d90f05d56b2a45d88f29263ac602ad7546cc753c0a94fd2513f0c727e5ecc92f28daeea099a0bf6242946298e2eaa096101812fed395a4b83042b9161512b49759c5e450aae71827cc13c45ba1e1892fc0c95956716e5dd6109c95a13e2b45b8f20ba943604ad1a22dcc931c264659e290815a3c98913e9c82949311e27c60cc72ae2dcc10a914212e34a544a517a4c80f29c84387939595079152c095a2ee55c312604a121cc1079142304b743c2a421c1a24c8c129465860942c482eaab9822a49f06092610e65aee7882ead58c65944fc4b8cd97b1512bac1b122f6544aeacab38338cb5dc1523044294222c544ac9812ee3c96e191182bd98b0d19812f65484796331631bc61795dc0ad645812f2b2b661392dc544970b730432a6445b57518ca90a90951322a4b722d9b55cbf0a92a20bf2a432c5b815ab391e32c5b97e52a7257541434eb)))))
(br 146
(br 156
(k 8 15 0x31c2acad0df30c3543445e8a531cf50ad0a799f59c639be5c85c8bd14a17a6386890a06d2e42acd117a48ab22ea18e37c6b4d297558c544b186346fb5e59d7553cb91772ea58c1be355a505c8d5694ce9751b472ab2618b297908d98b634878a89632ac2dc9762c674d698d46c78922c181e2d79672e575055b3aaca4e2ca5e4cf9751a50ba9792e46d0ad215a70850d697224442b4a5958b3d495031ce310632c97163054ac6d483454b2eab6811e4897a3455930c244528a90b71526882949732c2ea59c972b5270ad0bb2a234cd50ba97925cda98b0bd34cc73d412e3ec46b4a0950b24bb1a0a7b1a4b837c971fc634b088f1be594a591a36812e3f88d1226588f3c423416e5d4e325ca92e48712718620e1e22e46456b69c53c5c92723d9f14f1791522e42942a4b923d27634bf)
(k 9 13 0x8f2849149c5b9770bf2f22052718e4796116e548a796316324e2eec1aca0bb96e1562852718412767c8f16e54b722da49d792e423638c4786398d724871850b31be5e4c730c12e2545fa4e17ea794a09717eea89f06bda763463a9e2c649c2c66148f1bea7b722dabc972043dc92255916f1be2dc8d84f8b30952acc73242ac46cb72eedc9591845b4939632eed89721ab2eedc8b196d5e4a9335750cd0e331a4885689517e2da5d4c297732253ccd011eb7b0a645b10bcb0ac6a4e548508558bd0c4a4e508b317758ca592211b28575564e50a905fac65d40d15b48915232d4b30c2ac5283448712a36214ac697e54a4e05dcb317e429926685489516624e4f8b1866b1a5d453c9523c17e52d8d1751752fc9e94b1fc27e4392265972788614c917217215219a5cb1a1522e4c70f50cb2e50758c63408f284cd24412ac68c712259427ccd2e40c29896a53d69c6a4b3aca644a90c7325270a5023d2760da919a0335b9352d798563411e4b98e5c8c2992a78674bc98549ccb89f19653c1aa2e49110a878648c28d11aa2945c922334c756551))
(br 186
(br 132
(k 9 15 0x38cad49d1b09737c3c4558d50d514a4595115a8386b59f31a156b182ad630cb236cfb9a0ab32c7551b0d51563884b8fe65866a36e0a9e29e5dc5bac24f42b43bcb70b71aa38c559962268db2219611b58c3546591b49daf1d624e3d42b46451b58c32c8d992d082ac649763c463a0e1c63342dc6697665d776747d0448a958d910a95b458d9714f665a10c71a11ea37d7b61430acf8634ab17e2d56d0c896d32e5aac68382d4cbb0a2f465d6d18d32e34e65da158c7586148b19acfb3a19a37c3344b9ea0b565c6f8569070e52d41862b45491b49cab11b1c64bb22b182d4528a921c2f667ccb2369385f92ea7b5e4782965ab4e2dc5585b832e5ddaf2d4870bb16a93ade16325c14a5bcb549ce30b90c69c62e5972de0eb38c5596e6f83f8a916a0df1723947f16acc82e6b19770b1a7a5ab622c621cbbb1a17639465cc299110e6f821d992d59f5bd070669ca0c1baae685589311664872b1a368c898532e10e3a86f88397732e72b1a0c6a4e5dcc8a261be5dccb90ecf8fe2ee173334c89851ca93af624e65c3746659d58c1e48996e5b4b546ca10b696a0c896d30a8d96a3aca118e17e31c2ee49cb521cb70b918e0ab172938b518e8d8ae96e6682c25b90e53c2acc28cd1652d43357b49c75b1e19a0c72dc508cd66414a2b4c7354f547c1a15ac5b8342b5a9e5b48f4e418ed39c30bb1e258463aee332192638f12c2cfa0e14a07f2d45d8e32840c378dab2e60b53c4cf9c32c2cd92e658171224408b924cc28cf96d63cb505ddab32e5a8c72b418ea799f17733ece94a6a8d597b18e0cd95a4b8a119929454b3e19b6846a82844b972186638eb69d6d37d67)
(br 137
(k 8 14 0xceab25e46485dc25d7b46c08f25d1b19f41c59c53ccf8529d64b9be5c820e5dd9f46d6d2a4ae8ce85b9d530a11e13d58cb72cecc9121c61666745ba36548284bcb4e46c284cb92e21c839be32c25c2c6cca0e418fe16710e6f8eb15a5497216e0b746d2719d6342dd970b711b49c2dd0f5e5590838838cb2e59903c91e16e59cdf38cf50a112e152204df15d15d142ac979354574ac97915232e5e450a9638d1b083966b0ada5a81c62dd6737c59c478b30c317e2d57716e2cebc814259c47b322dd272e4d5059b322e46485085097924c2f25093e0b9152c891e938b746ccd)
(br 147
(k 8 13 0x152cc81e51f31c7196e1996848f0e3b3a17b59cce9855ac5b83c8b933216e345a71a70892ac2ac2ad996856b47c5ec634bdb42479aa1d614a2e45aaf65e40d529478b5e438d39991e23c9962f21ca354788c916ab68788c721e2d4a508f18e3547882c65f95231c16c32c7f2d423c659e25c8a88a10c72de5a9ead785c8c92b23d422c5e4e52fc6c459c50a1e2ce5e59f1e58f1925e47a8e3be6272324bc8a967cb78bcb32c182f2c2be66343d4b397967c59c77cd3be6cd81e4ceb3e5e4b3b1e60d6b054b3e33e2d4f52da565732ad0705a8e3294284b905dd9f2ac6157b1e45e4618b50971ba284368bc8a931ca517905a8f1634324c76bc16ac797947cb92542d4508b515a38da72ee60cdbada18e2d4a5047ca911e638bc8b9634cf88643823c4596d2d42dc2da5a91e5c85c8428bcb1a368614c897924c2f2248a92ac684372d2b0a47af617b12a8f96d2d4a13351b)
(k 9 14 0x18e66841cc730c32cc29d60b725c69db719abb84b8cb9c730a63831c4b9aa41c6586396a619770c73ad590334ab31c0f24b99618ea1823c5698e25cbb831da12eeb3a72a7831c55912cc9be41c31d391a634218e685b52dea187a9970cb99a2e4d509c9ea334b70558b92de5aa0ebb830c668b92f21ea2e597354674cb9be02e4b31865a9be83ac605a9be2b47f16e19a6481ea3ac891725a8e562434e438142728f2d08f120ebc83ac5ba7e18d32ed3aee9cada050b2e4b8cb8a5286638c29632ee3acb705b97209530a3897732e2dc34eb68bbb0aae99a07930a344c712e23e65d7730cd5037cb918e9c8f11ca83ab2878cf8659be142634bd92e1521ba0ea5486e96a16a71b6a152254a888f09338c9731cbb85584a8b51a14e5912e60eab2ed79b720ebc883ada16a12663824cc71d56145ec64aee4a86389714232e18eb599f614bb90ea78b08bd9771e42ee3f97b3c45dcb5564b905c96d31cbb85a977142ac86f85a97753c2ee5a8b9142ac81bacb9072965dcb50548b9754c75b487054b221521525c97753c2d41c57720eac92a618b185b4b51591722a57b0712f65985ed591522e4672c6324172c686ad9d19d66cc896d23e5a90ebb814abb88f5ec5dcb688f2c65a96e2b212a6154f2da5dc614bc8c288f564bbb36332564648ab1f4c73351b))))
(br 174
(br 141
(k 9 13 0x4e58b09c98962d6349c0a12446bda5192c586bd9158cb91772c618e3940df27edaa723245c96ac59c218b2125b48518b67431658cb69aa2ee5dc93b32c29632dad88c318ebb9272c611f254509924259d60c6748486a48f972424d5644cd18910965c65cc3030d895b425d0962c306d782e4c4b166384242cc5cada83b4e1b11a16258365d631090cbb1242466ada18e2d466909186c5aeea589c97718e5ec2ecc48674c4ada9f96a2f60b3335a70c718d66c38693ae634218d62ccd96ebbb3a1222145a8598b909110a638b521c47c95625851850509222d4870bb96a2f5393940a123ed3b0a1275b45c8ab16ed0b8ec18284b71762e58b03353f176bb8b704894247d272d416a938b906f963244950bb16d3169f8938b95ac8705adc7614b69c904fd7767430acd96369dd53358d0950cd2cc156489a263830cbb819a8f94293b0abd9aaac830ace85c99a17a28456a12c697b0568b7172c58c59af2f6478699591725996504f8b91ac624a13549118917356408f142488cd2245dd592dc32e5ddb11775656d2d513)
(br 131
(k 8 15 0x2c612a0ab142489aaac80a1664950f2559c20244e52845a91e09510a488b51593946495616d2b243813e32c47976ac889244d50ad16a1922b5510ab0692b4648f263a4e1392442d4508568186b395a5585d859d391aa5592228460c4191f2d5991e40951265a8b7166638a11aa16a47ac615a2cc192c59632b25d833ac59634e46492ac194b0855641562b52759cc7544f505ab3212a3d45685f96a3c58914311e37c508b19992d4d50332559eab3822cb521c2c65b4b52fc49cbb8b28b99eacc9512c64aa725c8c28d50d51862726758b1e42b4788b91424382e4df10a1721722b4bb3d417e2aca13946a8788b906b2ac21c558b92849167c1ca2ecbf6341562b46b0ad1e4c7424424425990f51c25a82d589032c9116ac4b325c85a82ec508b52459902ac912ed0935513)
(k 9 15 0x7a8b92b231dc70e11723ad670c365c185394e10b53ac5ca1a0b930c6384785c8c58c5af660cad59c6b16e1721ca3d4428b928438c638d559dc33565bc23cb3b3e58cad21d091af091684425850509c63162ccd50439aa6150d65c0972b450a1215a1ea2345697216e6a9221124fcb559d1305b91f21c30cbd99f59c2d5272263161cf18ec599f59c1ca70a1a33e163284c596e1ea6385c8618872b5674240b532e7196e05cb165b8b52f667d6744cdf05aa1a47c21e54559071615592c66683351f3d48498e44c23e668f5212212b19130879ea58c8990921cb7043d993127a830dcf1ba31c1e7614cd16a31d1f5645ed090cc96a33484a26b38634a12de58c7a819a5582d4bf27c5c872942ac827cbf08f0cd47cc595684bce0b38b7142488c75cc0bf614cd18e8f80cb2455931a60d85675990244890cd2e58b19159c0ab614c899a3951f255273556b06bd8b1d61aa2e5632dc32e435631d6638c4acea1816e3951f11e93837d8b23e7a8e102dcb524c2da3d4cb0b51aa5c8688c71c62e4b725c2ee47c9110d2d42d4e50c71aa1ca3546392e8495a0d318b2ee879ea16e1ea47a4e4a804795a2e5a162cf50c599f2e462cad4240b96858b1a15ec342c5b069387245b8b5362c5ada10919d3827a95a1725b886996bb8f2b383544791211e5c8478b710a244b30369aa1be5a8224d521a38c5c96e4b85a85c86f8cb28623c913549f09f96a16a478bb9aa3584887a97217216ebb9912d4790b597b43c3545b834cc198e2d4bd9ea8f88f88f49c21a5baee4aab21632d4758619ab2f65b475a3e0b521cb68b9156938684ad172355092fd39)))
(br 158
(k 8 11 0x50d0f20e02a4c4b62b7a0e939ca0b1a4e2e5073c40b7a4eb59962ce5840eb285895bcb19be16562c33acc8d8b16c182dcbf0fa2b420c6196a438b28b28c32d4bf23c332c2942b78d38d88569613125ab1633ab1816a3d58b5b4284b3b0acfa9683a121721d6215590eb16f6a4c5a122f63065ec4296e65d130728c72f66f8d55ac20462cab0ad2e42ac49cac98b09398b615b15bc6a9221522e44f8312c58a95bc5cb2287862d090f50b96952719158cc741d51)
(br 134
(k 8 13 0x3946aa7e5bc3546382fc5b9ca16b16e3068db4a5aa7e5bd090c197e17e43816ec1ace75831dd536a2ee5e4b51522ad3f05a8ab32ce559c59cbb97ecf9634e439456421da50df3ac2ee8db3e848848e55ecb7850831db72b243842a262268daa2c288491b286b28708b72ee16d0ad62c7596e27ebb97e2360b94fc52a722125458504486f9729c863cb196a849aa0a516ac48bf2c22c24a9caac8ac8a901c4478ad2d51b05b9612d4cb0c494a6f84fcb53550944d8d)
(br 182
(k 9 15 0x4fcb094306142ca5a8a1204d52e416eb0ab28d81e5c50b535410752dc50bf584a916b05a8b72456156419ab785fac6d888d907050a365ac2841aa2c94ac496156450cb083555946ccd054a0e584bf634e510f24e32c58c05297ec69ca58d2741c16a0d117293b1aac82e4b50b919ac6a968d9e216a0b51228f99d354c58568a962c5c8d50712d4bf0d515289a0e19d2d46a83885c9aa6685a84098b3551346c46cd38c70355a75ac3351b68423cc586a8a944d0758c624614c68b52fc0b53351b28406196523d072fc2d4b099ac5ade2ce068d13634b72ee0bf18d44cb762d611830c69aa60cc5a4e15a67d675ac394284b519d2f416ad286a84784790e5ab1a89865c8f19d284cd46d3f050b2e59c5c9610ab1e22a42e4568394792265592217e2c23591f0f11aab396a8382858516530a6c4910cb0674a121d97183356113704a1316bb822d9d3168396a8da968483558316b62c4fc728d3a12cf85a8a915a0d2b169f95b2eecf8f219763cc585a8eb60c14a68816ab5b4a5e8528b50cb1a23c9cacf852818e8d907294439a2c6ab21be32c2ce5dccb1be8485c8f141c41ccb82e4bd0a52a5d50d51ca71a3613f43ca18df18b0d50ad1aa60ce35dd1b0b51a23d452a0e358d38d391b65c41c66c7159746d7905aa3631c6f8788c715683b060ad16a16a8da7e0b524c5688495683b163ca9608b6343acc68549ca2b46a86596b16b62c0ee47b4e2dc27e5bac25aa12054a122e4528fe127172294f10d688f425612d5072fd39)
(k 9 13 0x1523167094f0bbb322e45b859d1329e6f99a0b75ccbb837c65acea596f4246a4bb8e550c15693859cc73845c8e50a596f244b180e248a4e559632ec5fb1a31c69c23cc5ac65bc62d4b2d50941c18b2c6ceaa22a2634c68b52e42c6cb912424d52c20b9424a796324ed686c4ceaee30c9396360ccd19d36220e19abb9c20a9664a885a8c715666a9e1aa15a5499d19d664bcac63162d50952c1660ab2cc4796ecc84786e8cb2f6bb96305cb1a5ed8b4246c4c5884b1a5ed5144d1b043d991cf635070931862cc5baee087b32c59ea10731cbcac60ccb3ad4883887b3263410f2ec55a0ed4b1635ebca4e1095ec1995e43ad8b49c3742eeb08b71c6cea12c197e23669c2ac598f5212838c599d2f231666509063a0e87aee2f2b1a960658df3ad8305a9d6bd8658b71aa6d4172254b71aa17b694428e52ac54b32938478df16e0ab0df30d7b684664d2a0ec58c58c5af616a3b269c879071e441c9566462cb08558eb18e15660c69cc369432c5b9092d5996757759d39))))))))
(br 134
(k 9 15 0xa69892c20df196648b716129ac7ace0cb069b1e294df59c585770c4a1e5dcb744c9e817c439132dc564a695e31a0a521c771062555910f1a68996e05ba2653cc5af61563f855a1eb39be0df2d6b38b3a9e58c2c6c68c29be15658d1b564c705b88794a1a54f56b37c44d1b0cb16e1ab2f65b86956959d8b2c6a6952a886482b24390a10e44ca52842bab395a0852b4b78ac9674fd610d30872c663cb10bdb0a5a42bd7718eaca360c70b72f631cb494ac28698c73556b4242ba634bcb8a16e5b4a50ad16929459c638b72158516d15d27eb39690106acb3258c1f569284c70ad2dcd51092ee2d62125dcb75a42b415a499aa03b88f2ceca9772b4b74fd61035509084979714675595dc5bb1a1137146495916e23d7b025444885142cc88f06a8852858d5ec089284d5544ae98e8d85958b2ee2ca5dd6319917758d8d1651aaae8568a5031c5bab2c69672ee6a9655a5433345645b4c295d0d55a56b16946c37c8d9a623632c15d24ca199ae28c286acb346ca1ab2bb82942f2cfad6d28c48849895ac15e6fab2ae85ed6b29aa88614b6b1e0d695e50ab208f196c7a9a50c32d615a5670a912a12a23cad06687912a5dd692f6558eb0d112a31656a1e15d15d564b68b498d62c8715d13d2bab4a9a1691d6aea861622d2aca3614d332424759624f44fcb697713d2b2b48eb15943c87624a12dce5)
(br 158
(k 8 11 0x16a16ac682ccd51522d662cb55a40d515a5b92216b1724a96aae8354c70b72d45c8418b73642d6c5ad2b182dcd53161ea638c48528b7354569b22a5510458b71ec4188b2d469ade306564b58568b762cb09562d60ad284559221e4624c695d2d4d539441cc58a141d6b2c26dcb75a4bd94b02dccbad66a85c85b8568b72445a9aa83aba16934a06a96ab48b49b2daad60b52d2364d541d630ab1c6a8a261ca0ad02b4e56bd6f2d25bac20a52b4584559ca6f807f2c45b9420548f615ac896e5aade0ad2d467cb082c4a162ce52ac284b485a8a5374c741d09)
(br 166
(k 9 15 0x20ec595618e8d83164ab6a9c842841ca56241a2c5ad218e59c63d654e462d5d24432a615072ce44c38c63814aeaaee30663a36b48c19670a531eb2a725485b8698c6a7e1692325dcad0ae92a5bb16558ae8af2c6544c71c60956345295d1921f6324698648a48d919256895214b70449922ac5091e6b45583c99235a5ed91694aead62dc95055b1a544a50a50a518514a1dcab2846e90a63a366682dc55ac2162306306c796b0b30b32c58b2845582846694abb8c69632f60c692a5dcb698b2858304a88f34cb199a5ba367281512d28face44c6716e15d33e698e541c2dc62cae9b232a16ec5aa20d359c15162cb194aa5a7263857821c4aa722dcae922719ea0cd31c394578d959c2ee6691327c15e2ed1b18e2d2545670b341c0d92d28daee41c9f60c5dcb182b4cd44c0cd1768db1a2848991917722658d0f60c44c932dc5a475443da536a9c839e70d8b47d510d90635391ca3346cb8ec1862d5159c8996e2d22c672862d675450763c394a88c596336446cb195121e30a574cd15d19a5898e31658c3ae69483b161f62848390f58d8316918d2ba66a265b8cf97b2ba545675acd5)
(br 174
(k 9 13 0x16b2d53928638ac599133a5a52730a03d98e2b4cd3242d4578438c95dc9346c5ac16ab59565646485a86492a63a0e2862b283841c669431672ddc51073124e55918b24e19a5b84aa0eb595616916aa597b1830569566696e016ad6b164ab0630a66ad630a0c694259a0e0b33169f8c5ad2284c296e3165ccd498536abbab28d9ca2321722ac15683b064a8b110744c52c0d32acb51b208525410ace8f263a0e648b48c72860368953658933a838cb8ca99d332c197b2ee9cab2063863b16cf889ac627e0e5b32daac6c188385b8c724e588c4ab2b7b5ab59ea1072f6b3865d1b0cb90e83a960b56642d466a3689838ac597749d0759c2549cb0616a2442d51b44c59c0ee2d9225888f12ac185a88d989245132b42922551b334b710922665c5b8c19771973066d5670b762c375094e4b796d316478d109510ecb84887931c7a8df2ac1f4b316ece8254729562cc5c8b762507062d975a543066cb997b6152716930a5b8898d141c6ac352c68b72f6c28635ab2e660c3459b5b42d42dc59a7e44c5db16bba36ac82dc8790762ccf8da98549c424714da99767cc196210931c938c29832dccd31a614bd98e41cb720eb7b1665dc50cbb0ad38284478dd31c938558b91668393e11b21e63833adab226152706c97231a598488e519f30a60c790639224246b2ad0772d5908799d62cd797b32e2da61449ccfa0e4244559c0b32dc68a4e3225ccc28f396333ece86c89116ac5a0e0b6b4a6d50719a59c35e5a5a530a5bb060b762cb38cc8d32cecf8d7ac60b737d1b65d135acd5)
(k 9 15 0x34cb1a968396f05ca0e50ca4834cb1a0e37cb55a41be2ec56459cbb2d6578c598f4fc2e438cc595e197306b3a7ed69631b463c2bca511a68a7220e2dca186685aa0e2c56110716e59c1692b4b7286668b12ac161286bb9075645a49c94b13930d670c493931ecf96913910724d4b0c4a7e20ea5969272ac90e2125889f8b496e27eb5943334d5052a0e1962b42b49321c0a111a1425ab4a5a57716e1662d42dca121d5905988f15a838285595dc284b72c423c508a51221265ac5b8a5634cd46ce506c9aa1692d438d390d916a4e59d2b450c9c80b123dad306568cd2dce510705499d54466a360cb20e9c94308b2f6166e5863463a96334930c5b523324e4a8b3ac1a36529ba11b3345dcc5846d7718b41cad059a362b446c87055ada8394aa5841da559c19a19959c66926b088389c94a19a5b95619a20e334bd9262dd1b6b41992d4a5a72334334334b346c42452d3919a19a2125a4898cd21d1b24c44c18e8d99a11319a31d1b20e849926e82b4a596f3647285a472a96a19510c5977674b686e96d0b51b252a969c9eae281a558cb79993643655141c1a658cab095296ce96d4e42726c4cc849d83634b68cd5840c6a4eb093960ca596735412760ca5967584a186352741cab0cd08f12a335831a752d1b3942969c9091524e5b12d2214668848a92d2294b519b11324d8d46c52c9cace1674e45a4a78cc97b2d28fa36938c69690c1a72424b541cdd63d65))))))))))))
(vacT 175))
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
(vacF 103)
(brp 175
(brp 97
(up (br 142
(br 131
(br 160
(br 180
(k 9 15 0x2ea574a11922f4d516216f174498b72d422413d62cc71711ab574d52845a825d132ea136234790acb165bc6d2e4d90ac9423244483365d4791755acbf0c3b1e58cd78c79636753d2d42e42ea648d516f06a9251eacfb162eba6066c792d66a97e5a9a6778508b537417a17a948d932c3a813e63992364f50c918e5d416632cc91bab09292d4eb05a9671e461cc598f2042d44a9752ce6485a8b119226c5687a8d516a4a8d52a22c45a89e9594958b1641c3332bab1e27a2c56b0b9162ac91e0d563cac8ac95631e5acb52cc2ead98d9b161753252959d970d91ba324bc862c5485e51b5d4b0b1e1673544a854a4a64ba61ea2b42e4b096659ccb0b096b46c2c262c8db1e5ac750b6b82755252ce5ab0613d1a930acf98363c614565257a4584b58c938a1a93aac78ea18363d252d56f37c362c78c92d666c2a54d30a11e32a61431cf524c3d4c6ad60a930ac796b60c5b9620a90a92558505bc6d284f50524a117a6c9aa17a754624ce9ea18b2b4ce85aca116ec4b4a5aa7a1be1aa37c5bbce19260c5b8b0ab6e18c186c8b5152614b6a3634d9f022c549260952855b2dc04ab1ee996a60c31e5a98512aad91ec3a2625235466447d8b2b660d8905e8950b51ea3759931c31e6cd971b338ad585bb86664d50c91fa94b3a12a354366ca9c52d56159ce1)
(br 168
(k 9 14 0x2e49d0d53842a4ef1ba1aa1422e45684a9ba294c918b11e59cdf0ed1c24f44f4ba967254a909b09b12a648b909509526a9e9c22ea4945d5590b392e2acc592a76822459cb9254112cc8b94f42e5913065e4c49a5354baab27a93a6385286498e18e548332b39831e49e8469b51ea6549ab1617514a648688439925fade4e9d605f9d6528950a526a6e8b905694a254624bc8624d1694ce98d4946e9da29a1795accea6a7083aa142c899d254bcb0615d2f22e5c332ab38674c6b3231ac4a7a18e0a1694ae8ce8dd634ed1beac9aa4886a8ad1a22ce13a5fb5617e17e6f8eb0951134d4e12643d44e85f9aa1aa15631cf50bf4d46d0df294c93f414249c2849398e1a7322ba9252e5b30b933a4958b0eb0a109b33234cb911a7a81dc4e88d3d46f8d6ac82e4f505288d1aa6f8639991992e418c4d8c7274f525c2ea7586446a9952eae08ba9955c4f52846ea7a19546c1996242ed753d4b944c6549e84e8d511a6f8dd2fcd9)
(br 174
(k 8 14 0x1423244e9d63323247aa522e4cc8cb192768eb1be5a8325913f41be4e909189754648b507798e274614e12841921427784b8b5192284ed1bec88649090a10df27c5e98ec2aea4a83c96b04996f284d31351926f86d4c298d2744a4292939991726a8d498b37cb50970792d4fd3b44d42d45b8c94a45d42d4689da3249aade7597e1763846f85acb50b696a2eced1bec685b8b58c59ea5d47d1be2ea59862d8710e25c4f942cb8c385b4599daea8d90c39753b461ce11b250b068986f8eb17a0c73b4d502ccd53b46f98d0d512a4b8ab1663445c9da37cc71892ea7593a18562468823eea8a13b434cef354910ba93a11a6f82dec48c2aea4d8cb96f34cf536559070cccb4a6ad8303124e99973d830baa52d58de1aa37c384911b23ad09070cd39752d4ed1b212e75a3e0768e117a2845505c8c93849d0df4249505a8f53b46c84c89537c5aca69853847931d67)
(k 9 15 0xb719530ad483846e9160d51d65fb520b517e7696e8f8565a505f9aa294df0b51921d6364bf2dc694c684f4e138ac2b52c58d281c2d29b14f4cab0a56430a75aea5083848f14209b2fcd90649622fcfd05a8a909b364df08f0c71a23245095205096ec88549995e42a56d2d410e255ab3f4ed5d51b0c29222da5c4b396a16a32c2d4d56346382b26a9a547c50ade27a60c30a50ade0a116ee188fad623d8d3841e416ec493a061ca13553d384d91670bf2ce285832f21da3846cb1a2f20b7142649d60b52c4e11b2b79fa050992196548548439925a9d60648bf344a90a912514259cc93f4324549790bc8a12ec644bca3ed38bca362da324bcade5a9dabaa4e1de3b437d8d0ed09737c698a131c69ceb0d50a92f27245e4df3b46e9791426a8c91ea04d8d66487537c6e8b79d6ec86a8c93bc768eb1745bc7a8ee374382b699d2f21925bd2537dcb02e5733222ddb93321aa27a76a520c93ac6a8df5e5af2d45d4cc99d0c71ac5bc03ab065bc9d26c469be3746a97e16d1be9294d0c898e69cb7aea2ea2e4284d524a142294928d62fd8d08b0f52dd994f4d91950bf27a254b718b1aa35975065d9d19562c8b0769760d35d59775416a6a8d91c25b91e06cab2d286e81726596a3aced1b2ba9428484a45496a34c0a15bc5db4637cc906a942252645752542522858d1926645e5831b1332c8869837dab4a42f2928a1325752c4316316cab0632a49d6f0d2b165d40871166f8cb3b5290b311624e498ea94d1acd56acbf3f563))))
(br 164
(br 110
(k 8 13 0x135093ade5a91516116b454be98514a668454df13522a22ab08d51565f83256116b31a294c2ade5f4cd67c16a8a8df1222d4609563564d99524e3849531d81162c186c8cd0b79aa84ab20b51824385a8c122a2c5830b0b6632a6484fad634a14a2d4b59aa5857d4842d48a8a89150c116ac68609152c5832b2ce8fa06a8812d4908eb21c29a7098e0e296a4d48a8d523643824ce131c4f0d506a91b2d47590e0b5384c71bc18e4857d0b52426a93e50821c6095631c11626455ade354bf02ac63b3219abea4e58c16a3346090e31d6f60c19931d572c61a50cd182d1a4e2356f5651f)
(br 105
(k 9 14 0x2fc4d96a04844e8debd9a726c3544e97e07d11e5649b65c11e4e8bf08b0cd6acd1afa324ac9361ab2d63597ece819a8995926c5a4bf5e56f37c5641f4478bcaca564d11420c38c709363521284568ae84798e634a115a908bf69c2b6909595ec336b484996b081126b4a7a09323c24ca11875e5212d4d50a913635413a5f8ad09d26d790409aa5085a8508ad16a4091e669de1a374c09924cb52f618724c9b26a5d82fa2dcb54f42ca6549316e90b2e04f26c5b8608d50b526d3d1971762dd210b4ade16e9089305b9823642dcbe96a9e91ed7813aca85489d26c2d48f44c5684e85a96e0d115a26dc32b6bea42bc9ea095204194b719211e08123c6b136284b50a10204649424382b48123ccd67c192438b71a32f65cc31ace8a12345f4b5ad2b785bc8713515a16e4d4a123d5b44c32a65c9b16e2b41be355692de61cb186c8fa2b59d0b49092d43645a96e2125691e0b521c534c704989d2dc438be1092d2cd94d23ca14f4e1)
(br 100
(k 9 17 0xb196f24e4e9d60f224e4e84c89737cfd1b217d74c21ce10df364b48650e21b4d514a2d5c11aa614a115a29437c359be3bc792c65a89d08a8b320435865274534c28f22949b0ae951302768df254c709b13a294509b2d38d18b116f2cc614a15cc2de16b1acc76045a45a5635fc13e1dd1f1810b48d63cb3a1cd87224cd09391b6bcce8f91422fa2856922a0be8f27e85752711a4e88a9692a46c97e1812242545f4b093e2c25f8c72cc05d29a3549f20415a7589d21d7917d32a29ad19811620d52043bc8931ca13359f0758df3047c8a10df142b491509d09d3ac6c8a88469fa5a46c99606ac732364b9fa365652fc2d416a3051f1662855d0655af142224c70b097d6bcce9d6a885fc509d68a88fad24a88f8a89995fc58caea9a58449c5e55d2a2b98a899509f18e598ae995284584b48b5ade31d1f2241632d2a68ca1b126c2243897e2cdb515133234a595693625343856b2b4302b191b2a2ceb8266b060d93d426a274fd0cab32545573b42742d4548b715709e4fa360da2746caa2708cc82949d5442d4a881b2c193635b3a1695f45449b16f2fd7937d1302fa54595274d502faca93a6a9421852545288a98532a18e275890668c113a4aac2d784e8c494ae09d63642d43046ab522942955137d2111f0eb1b24e8c095705bcb7574b30ed1d68f8768d5284c104d9b217960cdf46c47c1aa638d91972de7597b2dc3b46c9423e434a21cc29422fc598ce9812f2694c297b26ccd58d59)
(br 95
(k 8 12 0x5ab1a0b72d4b2ade061cb526ab582d4cd1aad58d614a066a52b184d88f46cb51512d258d6560c0f21cc235a716a9e93a5a5af1691ab11ab68b593561d9d17d16d5a5795bcdf0b49632d42444a4a90b526cb0b0e5a4811872d24499a3444a44e8ae9632a22fa5ac61cb59632d569354a109489d334b48b51632ae54424c40ad26aaf27784f4b50a529a1e4508b50598d198d674ac96eb7830661db3204acac208113ab0847cb095120456479142ceafa668b79590a52cabe9a275817d2d55d2a2c18574b514a595ab0544b32344253d5bc09d2d48116225250849cae9572744b8b547ccb1952ca6885f45093a18325c4e8508a513a939fa2ba55c9e8b188b06b11e8483caba9396a6a85956f05aade16f31a9388faae58c4967416a595712527e8b78b2aa2b08938508b8a4e7e8b7aae0872c69393d2d4d5334ed)
(br 144
(k 7 9 0x16f15a2c48f0ad31cb081ac58c8f6bc356be9892d2508c4855cd3b66c38ca93abc9aa08f5bcf51892da4a4cbb3246cb79875ac2d68d99a2f22f2d79796643323e9aa61c791871621611c45746c26c4786bc711acc15f4df)
(k 9 17 0x870c096928461c3d5692c633a8491e7082accb12a169182cb91b0beb32304b4ade58c8f37c3d43e49d2c616f2c2c0a1218d2851b1a91f258c1e45f49a98246cb1b5e2c6ce9be011e60afab485a57d2d68d96337c1092d250ad61615a48f384b11b2c18b18204ad1361c57909b1168f85f4b5b0e4248d8b58a51dab191e07161c14a6aac646c604b1844ad2b78e62d25842b44d91f112254b730e7099d2de664c09695f449cb79613b452b5616e58d29056ac623c8f8b98c0b4ebe83f5a7362768b7ad6ae849cc38a56cc21261d61046d7b704c0b3abe86a8b1b3a31a31a6ab62584ed10923609e37c63ac60df22423dc161c18eb195d2de8fad6c18ad99d2ae11e4a42f2d2b0e1de52b660b495d60cadb2a332c085a4aeb2e56c5a4b0b3ac3ad633a7542ae34eb1b1ada86a961654ae9da31a34a352d38d5966e98d58ea98d46daf1875e4ceafacf99a2d249c30ed385a4d56c56306c9761b2498beb2eab8c6806f1e5695f4df1c236437c6c8335572d2cc86a4c69a55ec2c44bafa848c198d049b1a5bac647b5e1aa264304294be98735458cc726c454ad0b19aa3647081e57d37c7d0e110921c608d90e11b21b33bc769aab18be8b18ed14a669be47b3a1be3b4454b4b561352fa758b48cd37c76b320d56ccb58ed58cb31290d92d20b15f509384769429e86c8ae9aa26a1da295a92d22ba5a57d37c34a355572de2ded89a706c8e12741693857d1b216938460cdf3548f70416f23cdf67435425c5f4df26c354a11572ba5a4ce85d96f68cad89495d2845f4528d93d48f5e58705a45748f60c5a59702cda95f4529355bcdf1c116f2ccbc84f4cab5e1aace8caaf2ab9da11e674126ab8b32de4e824d5716f1262c56922ce16642de60c3e58d3640b08e2be89b14ac18be8be91a0b16a5695bcdf05a56f2b62c4b0ad606bc8f67c574c689b37d830b4b5222d6f16930eadafa2dc27c11eb4b0e11e5ad5724ce146d13))))))
(br 158
(br 110
(k 8 12 0x1561562c59705590e31d6f13e2d25440972ac71424571260c12ac638d52242d25458308b156b78932fc0da2446690e18d2448a83ca426a81b461c9137cab484a88cd2b4528b52fc544909562455116a454909aa0bfb32624891b263b6a14a14a6684a8d514a908d953416a5f82d48a97e21d6105acdf5a43e5212acb11ac12a909690848f25a44996b2d42d42f9761754842d4ba8f51822d57d61d69065cdf19a30587544ab169040922a8816a244df5a5213542429398eb385a4ba96a334564849753ac18233461c9127cab1211221895a44c9593045a4ba96a6a84d8a514d12e5f49f26a5640708f2b48a5714ac84b8e1132be93513c182938b194d3846f31ca1)
(br 105
(br 80
(k 8 11 0x5d412a43858c9313a13a58ca6936638b19b23358d05d16e12a6cd9b5a43344eafa5441b2499295348f115212d98951262dc2dc8718e0d93554d5a45355117ce10770c6a425bc8709b18b64426c6a9355ec971290fa5341d49731c484c597d0535871adbf04846c8bac59292ec10c31a4a8e618c0ba4d92e2ae61d9b65c2b2624b8b9e15916eb4b36b791e0b761ca88baad261cbeb720e6c684b8b72b263b2e19b5bca68908b54a59112924231c5a8a95f494b2ee097f15909b3642d2564c71692d423cd95bc3045485495931c5aafa4a59d17cf5)
(k 9 13 0x6f82f46fac24a4568569aa5f86a8c70b5162278d59632522c4a6b0e4d82a4c70a696331ce10489aa7782f637956354df2542dc4389309710e13c6f93616565c4992e7a8a89c217c05d74c708b565c1162b8875bcdf2e42de6f97e05598e378639362b45f85582d45490e5f8b78244908de4248b2b46b4ac86a8bdab23c8484d5afa5bd2926cdf1ad8b0548d55445a82a4f51c22d5691990d51c2b495a3643542045a85a9aa278354df17b1c2355510c797d3d46f85ab5258d6961c9b01562d4c11aa4d84b88b10e5c9be1aa2645bc49ac206f37c1b45a90e4d8b48b72b4e10c12a22ca908b503795613c5b8d55a416a2a4df09e4d9eac584d8ad04d9ea0b55a42b5513844f04e9362accb8b901bd51274b5ade6f82ad6917a0498f224569354274b93bdaf1f42d25d4b2ade1aa334608b59352b41742bb2e09d33ad19592d6191564b5b161592757b5bcdf04091513a13a499352f42125a58f06d0b2be9352d45a434ab4a125689a8b296a1325a4b0a2a364b938427422ac389d5ecb28848992d41e45c8730f22e448ad2274beaf612248591024c795a44c8b92d4d5015a2d59d61c812b2274cd3bc67c67453494b16c382d44d99f5a4a882d6908c12f45f4ab9692d46b6fc2e45a8990ab68c16a5bb1a0b51722e93606c9722fa5a8ba12155ca89022185acac98e0d92ea2e99561c252664acac60fa4956967c9365c3641e45c8992d461c5458b0b91b22d5a30ba9692e49b174364b71514d4bb04d8ab16e608d91692d431c322368c73048a85c56b2d41f24e89b3658b17d16e4d45d49d6bd6f3d48f))
(br 95
(k 8 14 0x494b28cd5bc0b520452816ab09025485b8b792a2d45eac240ad22c2ac8b29750a9585293340cd1422745aade5b959364eb1aa3322c22de9485289116a6a99a7782c6448792526a9092a22a42525857506ab321634a5752c25a9510cc9595bc949613ac6642c2ba8b0959664a8adeab99a768664a88b3b0e1873545aad62d616a595692a2c581e44e8993543557d1292a276b563586c862d911750c593666a52b185f4ac99a16a6c86c8b512a6aad21223641b24e9d6a8b0606d16a3649d1d60e608d14a2c47313ad5816a3649d6d45896d26cb59660a50d52ca2d46f63c3346c9915642ae6c4cd165424ed0b55ad8b0d51b22c45a8668b50b53546b0468e622c3549b2cc4d43649b23d9d5bcdf)
(k 9 16 0xb78c89614245acbe8b75a48f0b4912264624cd813cb90792d65d4278b75a47d6bc22458c1f43cb1eb4899674d504d9721a924a58cbab1eb78993d458411e21c9496e2942c431cb09524a57d334274d93ac584b18b8823d634a4224c792904a5af5c5633542522e4a12ce65aea0e091eba871196849da0c10e2b48ccaae09f6ccd1aea06696712c8f0f62c643ad60b4989152be9995d458cccb1e2e9350e08c7b5e2fa5ad874845d56312e6ac948cb30e35e494c5962be8b19875acb3ad2175484b1811eb18b15f5690c11522fa294ba96b152b1860975485290bd831212d258c58cef26a1aa26a47b3a0f631a389352cc2c661c5a58d1c58b1991215f45d4b1999252598b1b161692c6479de0b35a4b0859a525493560c570304d89895f58718955c33ab581c57d30569059d872ea908baac617d4a463cb1187332b3ad2c18b19692ce03a9aa378ed1323c89d04e93613a264b31da949356ac6b1352d63127356d16b65c11a4d59132e275d30948b91525a57d26a1295f4eb1352fa4eb5e0ccafa3b49abaa26a758638b49562c647b0ece84d84e8cd24ac796b62d6f37c02e5635c4d96346c419b35458b62584790569722c4638d51b11aa94ac617224c408bd0beac662d6517d0de6745b9893d5875a405bade45837d691e5ab0b79b258422d890b90d50f5674795a5870674b59aa6c86aad2b1a2a0b762c569670f4b4a31c59cc4afa4a4a11290c496155c5849a96d5bc312d29615a59b191252588b496159c8f424e1))))
(br 166
(br 110
(k 7 12 0x31256432a8d9f207c969245510952ea294509366495931c2445ad810873251b0caad21760953256518aa8ac26682eaac8cd31c5f9b21a630ea8983176035b164d98e36630e136cab1e5ac18b2ce588ad14ac19be8d8544c3b1659c3e464879314c2ac21925acac85ecc3975324acb0615a295ab35521)
(br 100
(br 176
(k 7 12 0x195604cd0356ca92a494cd06fa4a54ad20550da4a8254c70da1832ce629d64e86a8c53f41be3bcad8bb31c75b2a4a8d50c7494cd54460c13aa898a0c39ab62cb392a0aa0b71bc5f93a629d618a354136c59670fd3158337d21)
(k 9 17 0x3349085d89723e6986f8d10a919a2ed8723ea88c889f1c21673846cba62ec61c8a82fcb3b0ea8b7e2ba1b236236492b22385630eb1de38424a6c8fd37d5160c0bf61c1bc5892e7585b9c217e59c5883f5512bac19bed586c95702559125cab9d68f93a2a22a259d7b0bc9d61512f2ca89b1791dcef2ce5d8ac8bcaea077b826685fdc32f6ac8e1acea892156c0ac9671adc309b12a2b5875451f0b119d1752babc99a59c59c1677a5911955e4e099d33551167485ab1872c62a25e49319f0b2b0e2f632ae1aa235b7e097126758b39c28f8b18448e7b225955160c12627ca916e12a7083d2a8ace2d2589ea06b26cdf6ad8b08a85689d575791751751a68a869975575590c58529362b46b16647d912ea668c898b0bdb7e47d7f5641a22b4ca85492a758df09313a3864a9c2b3aa20a50df2545647d62c5986face90b6a6382ed751fa2ea302614c89fab186288d2ea15a09f224508ca1be9288d0ef1c24a99a18a2ae31cdf1753bc2b2629753ac9d5743143d5ad0c511330659cf512a494a906512a1be9299ab4860cb3052932c58284971872dcc50a5167314ba9be3225a4ba824c5098a699de90a520c5b2256d2108706b10e908ab831cc3b0690b2a30e2b2639575fc9d031d5910e4e8322639423224995b484d30c70bab3e26c6397b60cad99a17b1362d25749096761c5ec5ad8754417526cc795ad58d62c661c544891362d25d4a893e35661c0d6544c72425a4364b492162c9b6445e430e544ab1acb3af6c19be1671e4b48870b48bf9691e559364f53542742841cc9f17e6282a49f04fb061793028a8953349b09d15259c55c951bc2ce4a84d84d8f66698e70813631ca134c2ae8997516959ca91b90d31bc639fa364589ea05f86f73c59c629212c46384e98726d8337d1b))
(k 9 17 0x708d904a4fd18e70825430e949612ca62a425d42a4f51692ae70926365c50909875eca896930e4d86f96231c1366fb563580cd5a52916930eb09de5d91f0bb1752c68f96e2d22a42ea1fa5a5913bcb106ab16252584b298a90926d98485ad226356cf8a89211b2c88242549693bc5a4e15842267a823c5bab624ce11be8d86c8ad8bb16ebd8e13558f0b0b3e2522dd7b0d9644f38bd9693220bac68b115730e31c18a909912c431cbf855dc12fe4e96930ec68d61c249b7e0e1604584d18c7544644e0aeaadad60a10b12da628bd06291a6884d894942668c08a118a2ae6348d04d89331d7f274ef02d227863a3e18e359422dcd93d42c4629beac86541e4b1b56628c8827d8f16e26dab2d28d8ac8a91590d58d647da717f32a2359134410256447da7314c89b22d21693345a4c55456115914a2425d4d10ba83994ad98b709d2eaac99a949d63541872aebf8c191a4e8cf85ac5b99ac3855c8d1870c524c54ad269a522a267c18a6995b306c3ac20fd2aebf8c88cd5a4d53bc30e55ca883158d162b58a8ab20d509098a948355512d2b098f205ab1ac24426457491594548ac8949596940d648881112c8894961102b499a0c7b165acac991274d916915d2a25a5913558337cbf)))
(k 9 14 0x166b08b92de37c24eb096f3ac354584df332bf96111262cc708ab3a758768df063b3a0c15846396675aea4a83d4d51be1ea3bc6f98e0c7674eb56425c6f8b08529be0c894232c5693a709fa8982e4649de5ec7c8354c898b6342de7a98e2d65fc6f9755ed590479826743696f0c93f430ead8478915bce10bdade6fa2669837d832ea5642ea569d6159354558ba88f975564c70c73acc108f8eb564899226e81aa778c196f1726f92216f314658b79ba0815bc5bcb0975274c93ac13a11a6f9920cc9b526464b226a86984b9da37cb93f4bf0b51ba1735f4508dd5c4332b7ac237e5843025a8fd2121be2e41f25a9a6375995bcbf0698dd5bc65d7d1851bab88382be96f5cd5103745f9da37dd319b346b791f585750df0b916230a08f304f574c11e4e8df5ecd30d52ea494508cc975544c282849d09b166284c716d30a10e768df354c10c5b3a142cb96f4243ac6aa2a648638d505098e2a26a982454dd56557)))))
(br 147
(br 160
(k 8 13 0x2ccc49e2584664c6909059aa228575063aea31a425a914208f8af17e48b22a8ad66a82cd7530619a30629464aea578bf46c25cd385790911f5d4cb0c919a2cc334af17e8db5e11b42466458447d6b4241832ceb5b3246cb338413a46ccc8ccaea6686a91b42446cdd0ac9992745e51b196494973b45ac59b065bcc68cd0c75d45282ccb3b0633a2ccb3a665bd6b3542bc698698cd5d52515919a0c399b634932d65bc365832fd1b3c5850bc97e0c28a916a2cccd5d41673c454aea13a5a996b080b7324b1196b082fcb3b56161765872d40bf5e4b6b4e624a505fb5619a2fc06516664bb25bac205f8b32dcc908f3356f0464cd23cb398eba9fa7582ce70ac21c23acfd0a89752de34cf14940c90f62cc5aac270815a5aac27596e06b57b5853323e6586145a8c28e2a7a2dcd53843529e99d2ea1662944f19d61cf15ac2ea2c4dd16f162029464b3649ba63366156f3065f9e21952c4e146d69)
(br 158
(k 9 15 0xe10789666e8d30ab0b4ad6564ba8264bab0a68d6b2ea5fd5b4d4f114a6582d4ab8285693c4d31b211e1594d55b32c2d632cbf8b32ac5642d4fb166789ba608274c10608971f2698cb3b42a2789b29285fd992ea598c13c4708fb1751c22b208f5acbf9b278ab605a9823642e2c791278ad22ae32c1ac3bad65fc304b30489695acfb374d50156b4ad6608d505ac59890ace6e9961675acc10b524216aac824c8f19d5ad69354f109a9561692d42845a9ba6a9c25783acc29e22d4508d32fa615092d208742589132284bf85a479132599ba17d2b26e8f105a97f5642d58916235b7e0a1166bd8625af66d6f0874cd570bf85a9da698c48d10bab125656d3746cad66086982b4d315b344f11b29285a4b506096a294449da1827d80935f4996641b2b88bf96b5658515956c304b58508812cc6c8895a4f10ab9692eab185ad63284bf9672421022545289714913217f265351572feac8a513c579666e9aa638b082d4811e26e8ed1a616137429447847aae2ce435613ac3ac5440b523d7d172baab6769960972d21665c413ac68b317f365512d2ad9e292856436444827499564b31673742d45acd904c96b2fec6ab2ad85acb31b22c65ac895a4f10cd16a5d4525213b4d52fc157274bf16f2c21513e42deab9615a4fb06a9615a4b53842845c8c491e2ec694b18d316ab786686697e25c3346384257d34cc16141822fc52aa24855b03042ae3c99ab78bf0a134c8f3e4ed03045bcfb23c4ccbf55c0ca0c61e45bd752ca5f99a3041c2c69692d5613acb7)
(k 9 14 0x312196c29da0ad91e32ced5643c52506e84b9af354f10d51fa70ac20315a70c15f55b1f22fe25c6742844e996be97e76869c2fa5f8c932d7505b97e13e648324b71824a85b8bf315613ac16e4a9c20bf86693e16b2fece84595a5fad216b59cbe95956cd50c19915a42fc35632cbf59d5b494f10b0aea0b599a2949f15e2fccb06498e2ac8698217f2d66385fcb59162ccbf1672bc5d4c1354dd544028559354f10b09593c497182c283f4ed1b2067d75274bf2c2564f156c364f90304d5196ba83ec608cb3c5613742e20f11fab7ac25f8f930a3ac6eade5f4324f10b7b0ab885bcd19921826e8d51e2b0aea17f3023042de5b8c13adcb0c11b213e2744cccb18278b0a16e33a6c85c9827cab2ab8ad8f9065992758dd0ed1d63743ac6eaea4a86a82e48f17d32d7d2fe584ba991354f10912ae364dd0d18788c95d4479961a3585573ac55cf92fc0d533abf96b2ea2ae75b963065fc3750d2de1aa32cf11d6ad8ab9f2acaa29a82cce115b3b40b53b58d2b65f87084e8c918d13a3257d33258ced60c199386c6b0a31aadab209f18e608cb0b52ca23c2745a86296516a564cd2dc3143145fab647ccb3ac1963245bc3ac7c8b36acb7334c19c2b086a83b8c119623c9f1620eb5bc6a8cb2fc18e275090d5334274c1614ed06956f34c5bcc13e42fc658638bd9a35bcc13ad590be82fca5182c28be99530a6e9da90aae2420cd2940f2668a90d525cbf6143346485f4b7b0e5fab60a12cc3d82d464ad256ccd3846c83848f0ab9925bc3445aac25f8658594c95852102d49f5846742059914216161d8d182478d598e669d67e8ac84782645098a18323c4c96a5fb1a0cd10ec1812a21cfb60caf0ad2fcdd0b50c51ba24c6386e83e48f0af3ec6eafa3249560c2fa324b78b7b06578ad8b51924f82d4c69f22ccb7334e146d49)))
(br 143
(br 166
(br 171
(k 7 10 0x152614c5862c44982c48b2ad2638b48ad1820cb1c2e2afe948d51793125e4fb1a63741a6bcb665ada70615a732a2fe6545fb66bc98935419a34cef17f3ac5fc5fb66346b5a52ba83ac6889b04f9ea698778d92dcc71960c593e608c51de34c7aa522fe31a6081e4cd151324284d33bc3345d8d3122304fb35559)
(br 179
(k 7 13 0x3557f2d6578648baa32374544ae9aa5a40a53ad7f3044646c86c94a324b59fa638544ae9fa2ba1f2a8959032a63afea89925a45d4cb3ac07a8d53f5a91f2a89c208f175354791961eabfaa2694c69752965a4c716e2fcd97c434a5754b2d2316694d3870da731d51032a3f495385512d25b8ae8d287ab6e16e355c3545592ea04ba8217ee798754425d4b63d89)
(k 9 15 0x2f99a564d33465d45f8544e112e2b22b2192234cd27c1eda37cc5647a9750ac95e6a90e2fdc7010d3647086e34d512662fdb70325513847f69cb70cab0634cd18a597514b2a2d1b6623234cd19695642eaa88cd0c49a323d8373c69aea60ca58dd19a294252ba8ba9622a23ec6e99ad981aa66b222c6c1814a254c17a54b3243d43bcd55657f0ba8ac9a6bf8c88648f6d196e1c560c5887dab219a5a4ba87dab23163ec872dc0d6508c90d91ba608224c921a5d4ad0aeb0a3d4ca85d44f9fa1ba60b8a52cb19752ba3bcd5564530dd1b23bc708609752a2564709aa3d8ba8fb2dd7f1752d205b9de2b4cd0b19693bd593246e8fb5adc718106aaba4e8c582dcc95e43246ead6a88608d30d5aba0449925b8d51baa899ac883d47786996e1d660aba03c88f5fcf52d60ef3246996e17f6dc36e6357f2f27a8dd355515643bc8f2847d8b71a63646e8a88699021de5b8dd08c94a4a4588698dd2057f6cc3ec6ead61d614221cdd0d31f6374d50d32dd595d45d40f2ba8c11aa0f26c8dd294604c498b1810a134c284604cd0f6d58ae87ebd2a8afe64811e699ea14a284eb17515d5fc7d9aaaca96d398e366156354c91291aa778e290d1aa298b48fd182364133334ef0fd384354d96cc8f0708ef3345f8ba8bf1291aa304cd27d6b0409a62ea3127146aa96bf85f9611aa6592e06a91ec7830452cb4ac23558f32c3044a4649aa1de3d4524d51c217e1eab49333249f5ac870c0a961ba0eb52c1d6a598264b8a0b499a364a512e34c68c698508d32963ec11952cfb295a76cc8f07a8fd52c33434ec096121a1ea2243b9821ea7ea961924a4c58c11ba49825c479d63646e94ae28698ef1d637404b9fa69b225886e81acef1c26a84789f3f4cd6cd7f03545699a6486a9f60e13247d93e3756b31d87)))
(br 171
(k 9 16 0x375af2d2ea85fb821963647586c8dd45431cb9869ac2d786a9612dec2a6a1aa17d19b664d19633ac7c8dd0528ae9dac28d91f25b86c831d193ac8a8dd30418d2babf8ef1a50668c12945db1a664665a73ed8522a6aa920ba9f26c8cb0d90d33b431ceb0cb8ee5fcdd3041ba365850ef454d54d55902b46591e2de5f4324ba9fa1a31cccb21ceb04699610e13ac28b93f4ed1ba1ba6a8768dd061cc93ac2d4ed1b27e8d50bf9da37465db30eb1ba3545c85c8f93b59b32c970c39691e421c4e95a304cd0ad182648cb3ac698d51b30b55f432c5702b5691f22ccb522a16632c32d6913a6148a992439c20a1354b28a52ea3160ad62c15a5aac24697f3ac32cf906493a14225cc585097d386bf9aac29da0b5182564d53749f0ba8a53ac6e8d306c95d6148a9aa0ed584614c08d957425c2ba525c92c2758c48f51c23651561c614d33f41b2a483d4d2992ae87a8eb1a6ac8c096909b16927c5758116933234d595fcb281a6acb962b2b4adadf81627a8dd3243ac3d49b1ba34d596a4c131d4b)
(br 176
(k 8 12 0xbaa82524b73340892d58d335330a099ab49751755455b0d3159525151491822dc0c11673f45a92e1fa304c75fc17ec38635850fd2b62d47cb0e4b996a58c69812eac38ba98e2dd5b05a9822dcf91090609927e97514b2822fccd615333b422a3f45a4cb21c196b48f959c0b5334a8ab6454454b4822a5cb4e30a3257f52cfd31c0b350434c5aa926685a54159cb738431cb38b385fcc925c69c3257f31d4b052cc75fd490544c931c9a9820b51692fc2d49a9752d243b0e17f1c35a54b0b55056732ceb)
(k 9 15 0x758bf02850d13a758b90b93b459cbf25c3b4b70ca82faa5b2e61d693ac5044345592909730e5a8b952ced21c18e7a815b31d513745b8ed4d43b46ca9205f55b61c708c115b182768dd21c19a708708fe5b996b58614638b71592ce2e5332baa087d91505f96a31c6cac60b53048aabaa487d8324c730ec8831a63ab6375591a531ab38bf54422aac8668364b718eacac6056d9d2ba6398d1b2ac9675441512bab395e1494246155d0ae9b27a92e0cc9820c89a756585574294648dd19d3226955b2faa89ea066b0a3049b3b4544a48525515f4e131d4b5fc4d4848a8831c31d7f5454b26a608b7034e638d92fe18e7dab2a58639091b2212365c10d92123b8334c73ed4161406a49d464ef1b2a88ac8d3853cd1ab2d398e25cbeaa2364f552d5b0dd266365155d4d519734e0d556c758c917ea8833276aea0d31d636575545350234eb21c1d665ace0758c2996d387591561c8727c32e61d8917d1aa3ac2e4ed5fc17d6457f1d6a88608eb1aa34d2925c58c2a2529672fac4830a7a8eb6dcb3aea2ba2742ac274c0992a88528a89295f48f69c1913d23aca51920c93ad7d544b6812ebe9a61925d43257d3ac6c860864b0a76ababf98ea585a4870b718ec688a8c169c2d25ad8716e5f84b8ad8972d2c38709692d62d6634cd31d831871871870beb0e304cb3b4970ebb121c216a30a708aa0d514a6149d2c6c6afe1c23b5a731d4b524fd))))
(br 119
(br 171
(k 9 19 0x1593c4d50cd0cc90913a66ab217e2347da42a482b2669f69e8ba9590479be32c13ecb8bb2de668bf05daf20ad31c6e4d565c66c714895bd215241961aa4499a1960df5f46385c9aa5bc8f16e0d198f5b4d531268cd518e584c496f0239aa31cb08df61d9d0ba99a624eab5e2dc892d414a6a97e34c17531e3d8638528895bcb096e1262c4ad33470816e488cc96ac78dcac66a9f69ead20bfae6ba815c47b2e5bc5bcc39633345f87d95d2c60b531509565490b791e0b537c5716f31c5f82c265daf6547daea18a16a314df13332d594d411e6585a47d19634665c5bcac96131234658d696740795f4df16ed791e5a8bf05d91e24c16ab78b78bb0f624ccd2dcfb4f4eb06695903549318ec3a42a481be3d5872c6ce8b697d2d26745a4acac64248f4f43346a86f8cd99f2a2a493d5bc9997e0b71692c22de24cad2b26686696313a6aa7a0478b791a6696e15124cd5524fb45467c2b95916e1f64f43247d99a34c564909691a6c59aa1695e40ee2dc2f99ac38c39a6948928d309e93a6a8668a911c1cc698a91dcf10699aa2ba5e4f10588d562c34d6d30a90bce31c5649086689e95a18d3349ea4a788cf84f4cd192ba84786b1a767cd34a42f2d18b71212f234eba9920c6b4662cb1b4e67d5931cbb0615a75d4bf9870b497f5d52904d99a274639aa1873344e85a57513a5fd292fc674bc86553d544f14cd4d)
(br 99
(k 9 16 0x5047e85256327a484d51be16a2a2bc83349e9e216a3257508f2f20c92dc16e6493d69d7504e99234c7a9915ac5ed335d49e95930613d61c6886491927a2849d1ad7f544544a493d484d508c8c90cd302368a5544fd56c2927e858d3d2a21925b94f494698e11592ea60c484cda7a19a48549061cf15ec708b54ccd50284d511e2b45b99a53c1921accd524ac8224d516a34d3d5fc254544a4a32136254c90d51ea2b43345acacac62dc61cac8b71e4b523205aa92ce8a0b16649120ab1365a84d992529beb48668fd0baaa2524274b4a7a6a8bf8fd2d61612dc5ac5657f13a6a8df52438423c624a4959274d50be91e6fa7a5a82e5752920a11694854909d1329e9aa69a2a27a2de484cd0ba912254c90b119a25421c3341d53d0c19631acb7a924796a10e649be0c90a119216a2b464ac214214a284b191ebf99aa48b48a11631425a4b1058cb491e284b505088f2dec8849af2ba99aa09fa758ca8ba95129458cbab66382ac8b70565511e2df82c6b48acaa2df9752b6359330b4aca58ca8b06bf82a2c1a323064ccc937c5ec5d8ce8fb72c5d4a88d356c485331a91611951f64e8ca8fb3457b1c2c1ad619a3ce4ccadb8a266d983546b17662c14a668c89a6cead617960cdf61c5ece198b2c60c91ac32adb8ac97558d830c592612a3546b6fc14264a66bf85451906d5632a25d583266649be0d13160892f6508af1562f6224a53546f8d61522845a4ae96318b544c39750d515a509920a1354284ad3c42845687b1a22c65ecd53ed831910484d519a949421911a2a89e299ad6e380529aac6ab2b186f8d54844849e80c498d5fcd5295632f6acaa216b5742dc5296527ab180f6ca8bd9871dccd2424f5510648b76ccacaea5d819f70575484354ba8e296b6545e4bd8b75655156c0b7284c38284668a916e6257509d2fe32a669595457932419a565513c53369d4d)
(br 91
(k 8 14 0x7597e2c26485f4b099a0d5294bf06a8cd1ecc90cd2c214a5f83d992ad819a5f8c9584eb4cc63444ad22c25ad6f2ba5a8c90fd1ab584fb05a85a9424483f56f2942c2b79d65f8584eb2b616f2d4668488b096b2f6574b5355155642fc5a8b495b22a3556b0ad9871bc2347db1a5a4fd0648b5314192758b505a99a8a9f6b0a42a48998644fd2a2ad8584cd1610cd1be3d84ccd50cd4a4a55d41255accd0b51be334d5565690c90baaf26f8335754a40ad17ebc88f2d5613ad4105a45284496b454d5043ad229430eb09d61873841e4d54548f2d438eb480ce66a2a0b799a7585acd999a8ab0eb0831eb784496ab485acc492216b1e4b5454d53ed3d0c39d65ec334649762660fb4549987da7a1924ccada42c38628fb23219a64413a62a4264aa2b085a5b70af1be2b6dbaea0bb5a4ad8668e118a6253304e9693147da42c3a5218b5a4334fd0a14842a27e92156c0f25d4c38892fc2423347b325333554d)
(k 9 14 0x2b26f86a8df5ac2bc1aa3344f5ac5acac9be3d82d57505aaea34cd51faad832d750fb3f4eb03ec5aa7a16a9aad613d292b585a8d51622e4d337c4d4fd45417f334909aa5d46f8485492667e83348f0b5163334d50b5066992ce9be06753d292b582fa5aa7a4a57f354312c18c4ade6f94ab4816a47afa5847881f4478da2fe5ad690b5a92909aa0d5504a49350909aa18d504a499a529faad89a85fd634f433a9e9490264d51ac6297e17d4f49a9a66f85e46aa6a1353545ac559614845accd524fd4545fc658df1332425fc658bc9bed9823c952424546283357f0bf99a7e8c19be94830a484a5334659e2e28c69212b613367462ac233a94ad6a68534534a893d26a75b061922255b0be9492d43f4478648b53559d05049e96a334d50142c699a6aab64489086a8d609d3967db064cc25266ab6a68a686a93e149354b50a49fa1694f4a6949354fb4556b18f067196a494d1a63245aaf21722d48f56c4cc32c334325513555b22456c56ccb0b7a827e9d607da7a5f4998b795b266b59aa2667ea2ad38b585a490912a68274588b91352d5832d662d1504d5794556f18b04796a62c5f89a88916a254c91aceb0584cd324b585f8c5963346b79973067594d05cb5662c0f2bc98b2fc33a9e9492d51510cdf21d87))))
(br 111
(br 153
(br 171
(k 9 17 0x5a95d17216a5f9850b530aac8908b6b4a5742ba2bacd9615fc5a56d2d54b06c9ba18f2fa565692d53d2f22c2564382b696152c9e8cf8cb0acb525f54b27ac285a9f24e8ac93517d2fe22ab696a13d2d42749714b26c2c25f4b48bea7a5a91ed7827cc71aa2b22daa596916917d16ecca7a5a8585354659d15933209b31c4b863a9611e44c9487713d31c4309489a8ea5a47cb322396a18d5642daac98f52d192ccc11a719614a3044d4305a92525a9191d433eb08b48a94f57d0b515205a8c921c9d305250cd06cd972feb48f92d470cc2a321695846587557d332b48eb4f4ae935135584b50b0a6a8cb5e478b48eb0304994d4dd0771365a5190cd0cd1f25683047c95a18e4d96a1d317f2d65aa6a6e8d613226c9497e16974c6c85f46a959182585692da1696cc2fa4d53d72ceb1f25a8ac8c131e16a9aa3247b3a13d31e3c97d2d238227ae582c223a6a7c8be92917e5856915d0c4afa63cb59694f41f266cccac29ab5e5a8584609592642d46c84c8791b2398638d53047504a98e204cd039ac27c9ba0d3b2e66d591992fa336b0a6a8c96609b18e4a4c95e5751611732c2ba91307c9615d465d595e4628585691731af584cd9d65f8b49590c92d234e758be8cdac27caea8c8b989118231c3022eacd9663156137551)
(br 179
(k 9 14 0xd38c0ababf8d58434bf1b314a3b4dd5fd512b21616ac0b558575655410668d92fc31cba9ba31a16eba96a9e8cc83c94b27ab0818e669991b2baa820a51aabf9750d92c2eaaa21755845853d064ac20c95854b0c90991928caa216a9e93a6086385d4ed366b080a92fa5aaeac482a4ed5853d189152bf8ad2ea5f82b4529ba324c706497525462ac2a880f23745a8c9152ba98e1991c55d4b5585413adaf1612ea23c6342e45a88f5849d060a4a3226357552c4646486485689d2ad990d98b75d56154413a374ab4f4f906658325c2c25749718e0c75756d3246e8175332d3afe13a5c99218d274ed0c92fa31c5f897196648c497f34ebeb86064972bab66ae865cc95b54b15d0e19836246246a9b2cc82a4d98c931c6a82aca90b714a6c972baa823120a50769524baeaa08cc8668d90f2ba97e175664638d53753d61470cc69592f6386a58ea98316eb08cb8c7b66064b5ec89b332abd8b749462419d6cd6d4945b9820d50d5172bea7a4a438a5a84498d3545059558458425c5f46098ea594f495ab06a8c107a9827146ab1a1aa2dcb54f460c6fcd7af615970c6bd7b2bc5ecc162416e4f4b531ab0b320c11928696110d0d5991324beac238a6e464865c8911e2e5b34a54b16e3322dc6ad8f05bb565ed7d0971822a49717223c75afa2945bb669e863816ecabaed599705b4d570d8f08112a2dc3825b4b51525cb66a0aea1aa694c69890b706ab5a64ac20bf16e5d5d731e14a12e758b76cd0d54569)
(br 99
(k 9 15 0x648a51ba1922d4528dd12eea82d4dd6745b85a8c91691925682947f3750d0569922d44baf20a69152758309d15129eb49150a89753254d1645645b54b27a5348a8a69155e40f25a94d2a22942eaa894b0a55349e93ad78fa2a2192b08a893d13a608304529560cd53ca5992375850c124a14a495510545af29ebeaeab485285a4c09825d4c95350d26c5a4bf915182e394f14d22a305af26c30444844a8256826d911d629e5456904e936a6853cc10c12eaa6a1a0ba936a691517f30275af26485c8a91120c926a4e89a959674c117f3ad1916b0929362e4448f213d2b4eb22a27a53cc12d41125fcab16a136112568a89562a25357f674584a693d28217b3025584495a5ad516bcdd1ac5441755a47f0ba8a5182b491526cb51352a2182335850a7b32296ba9515a42a24d45a982334eb4648f1912d212519a69cbeb0a3aeb4afe2fa564304a8ad2cb84d87f1da4d5af0769355d45b8a6aa20d95d4a88322254cd34eba8b493d14aa8b5e2ea545972ad4102c2b4aea6682feba8c13ac2b2494d796115924ace8f2b4a961c35fc182265a96bc565a71892d60755a475aeacba7a5a85b85ed2532ea58565695451914b2b21b24840b54f47966416a3c8b7932079264d95d4564c11d41591e440aea6684886c89a8a5265d509512e294bf8993ad51374b3)
(k 9 16 0xbf852d7f0e6598ba93d0c51b22945a97d52c8f10d0b912a29a5451327a178898a696152c07526d894f4a08c08254d514b21c5caea2fa9e8bea26a8b5e2ea22a3653d162534574a88c90b36c418a4d8b31e4bea96bf82c4ac9ab2964d8c294d32d4f0a595127abe89eab22825288a85d14a5c82e54b12ac48ed23c9d0b329e5fc5fd9d059b8e53c9d05f4c2a9eac87ea820bea2abfa7acc84790d29a1ba9e98213d1aa2e5af29a0ed14ac294d05c93d2823b5af2747591e13d2824a4ed29a29aac97d2cc86aea21a159192a68768b9192294479f24e83144a93a434479d6a8baa10211e3e45d4ce9595a54b14f0b48c14943ad752d63e8a59691364d475a1a13d2b28a8eb1f24d4296c496b3040eb1693047ca96c496b6641365656926a27a758a79f2ba91e5a87c8eb0fa2e42965a8cd1353046644d4aca96544f91d647a322ea2d2a7875aa21f245475af201dd7552cc1434c90bcb325a4d582facc9ab2d2aea96086b866ad694f410d2faec8ce88f6946aa961ba9e913544484b68a893a282192a8b7227a504a8b1a0d512a4e87a8951aa5f47c9ea0eac28d512a4e9662ba5a4b689d1aa544c552d890aea9e544a09fa06a90d5a54b16927ad584f4274b6a964790d304305514944a44f45c8b493d5f46a9296bc27a564a0962282c68768d79729a8be8b91621a72e4948d56bccea9647853d991aa4a5791350993741da5f4948d51d426a4f49d3e54b1355041aa375a709d2d23ad7d544b30dd0995444d4b4a7a0dd2d2a892952d0d5d49765c1366a825c759692de5fa1a2cc2cc2cc2ccbf19218d65c735a4166ba8c93e5510b09892f25d4bf0af0d966417232e4b9662fd7561409b172bab2e19a2d50d0cd9ab2fcb35a54103550d08921ae182c2354796ac21a39aa2db97e0bfb4e4d8bf05451369cc50af1b217e4e8c1434c9534b7))))
(br 183
(br 160
(k 7 11 0xcd634dd16b5a4bc8649592d616d6248910d3745acc5832569122578b496a869ba1692eabc98b3ad8721c13a244b307e9751d46691e2d64956909e96632eb495604499a4945e5515a475992352544ba8cd0b35ac132598ee2b25aca88cd2eacb9ba63862cb305a8cd963316598d587316abc82a589434bf3ac1124d8b316b2fc16a86859b16ac85f8b0a1a2cd3d5a4b7)
(br 158
(k 8 14 0x3e49b65c5a426d9731c354528d945475890ae64a4b196b2cc1523344e8d9122758c496b5a50d0b49155845a4488d907690e75b3a1892d6b48548cd1b275a1ac38e99730668b71c7664a8bd25958b0b2b323ac544c5a2ada83e5212122748a9692c5572fc2d22458704e9361dd5716e30e2dc2dd8b0b76bcf902c456b3ac38b7454d31750ccaae5257d0b91b29a86657d26a09b5d48718e4e821c9b2dc17e8698b11e65c0b32a575312638b702fa358bf6bc59b32346baaae758ce89296b16b61c8707d0c1434b716b1822c4c70acb165f45f4b58b73042dcd355d690c3afa2dc31cce8b730eb585acc719a2dd6117d16eaba2a5a8b581cd572fccb84d4790992b26a81e45296b6bc5d4b595965cc72ccdd)
(k 9 15 0x1fa3640f95e49d1d6047ac27582e5153f58721c3046986c8eb0c5454bf2dc6bcbc86c959374c70b6b02332b08c08ce8d916674c730b6b325a97e195584654c291e22a374eb99567432a5f8b9173374b35d45b4664d28dd7943e59d5655716d0b531a8683146c8fd72cd1b0a3e4484c08b50c5a4272c7eb0a3e421a62c4791a758362c599d1f42d4495691ba3ad0d0f9135182558eb0469d66bcb496a47b2e4386150d3166bc614545691dc32eb49560d7a6a6083aa5b5252c2d58c15a4b51971595d43b464ac26e98e24a17d5c5351af1851662747598a1ba2d275b3ab08375cb185212b28e10eb2d21bf24ae58b4b3659bca332ceada0dd2ca5b411e608dd21cac91a2ca584ac9721af3466c5990d790e699095a58b55d4b18718b72c32426c629ba2cd8509d0899825a8dd1a931c5bb5e18526c3245a96e18b0fa4d90ecb86bc438d798e5a8ab23c30a6bcc122a3143145885b9661874d4ac8b745412a5945299a364f92fc55c5b8c38b1b0255d7930e2b260d9d634599f20cd3144d45b97e0991365b8b5b0e6c8a5454b51af0bf1168a8f90fa05b97e8a8a55e422c2dc2948b454c53246746285845298e18e2946aaaeea8c194b07331587045a2a18ae5ada6e8ee0bf454e58675c717e1ba35e3749b65c870b30eb2fc5f4648b54841e43acc91a62f262cce8eb2d5592dc26c2c2625af0cd14a2dd152d46bc6a561374c76ac13aab8b70528b31dc11e3590e2dd850c92d660c17ec590e1512fc64aae17e2cc31459ab25ba2a05ad2162c1b2484c51dd871591992125448155cdd23417e31c5b8de63419219b44cd5b0e2dd9d38a8d85a8c50bf16a31ad696eb08638bf30e0b72fc61c5b96afa8639870b32dc895ac3325a8d309b162162698909ba2fc2facc8d32d46f0848bf2945bb1a2d62dc544c9225575a549)))
(br 193
(br 179
(k 8 13 0x1ba1613126eb0e0d518e2d4d5b7e2b2c49611ab495690c3ad23ac6c8558d518e6eaa22324a4bc8314af09515ed58c7b0eb486e83f4810ab325610b362d510324c11fab48564c51b215962d195745ac166d5b16584eb1fa5a46347e9aa364bf1cf0eb58463992a8be20dfb9e6dc63aa2575890ad18e052b52c3969754d28d51e4568c7375215343ac5ac649895340e1654929921a536eca98b1b7565891ab1c330ec7a9ab48b48c71d62d2cc831ed5a9a5a58b54541)
(br 99
(k 9 15 0x1723747d0b515a3750d07d25c504a78b1b2e29a704ac8b48b50c95345a541165791510c124214a5fd6922aa484a84ab66151644db94f5654d27a3e84f49a8a52d4a68a69921323045a8a53750d26c3f4141574eb13d4542d6a095909b1629ead25a8b48ac8b95451923c1d46dd510752a24b8cd0b4b5219aa08b48b489496919ab1b2e9e96a1b22a23c84c8d91021e4ac84c8815049b3741591724aaa2335192cc21a454b91ba1691692d46e9b75fc534a097d2b24d42243ac951bc2ea1e4a889d75cc48f617d384c885d5692d46eafe1692d45444c8a53747771c594a093527a156374c487712ea58a594119ab18a5866a82ba825d412323755165cb315c5843165854b0a59692d6d48d95242c62d262494aea5a8dd4f41892d4649d65a46ea82d78b48b4a7a0cc90d2d53d292b180c96a4c12c6c286482d49b565691d604fab2224793754b5fc2cc4783254d1211ab212b484eaa258d49066ac6545416bdb729e17f17f2c45fcc12eac28166bfafa5656929a0ba966c282a56b5354103e94d27c454a68eb21c4481752a54d1ec09f1e44e92a4d4c10cd13a8a9362d25c9920a4afa4d89e8ad166758252be9592ea3c8fd52cb59491f42c2d59636056922a5a85a8c10c92b24a8a88d9302488a68a494d26ac081f44d051192534ac8811e44f1751025656d26cdd71c3ac5349a8b48dd26ae58eb0c922a26a53429a4d9bae58568dd3ad9d71c5354f61c6b)
(br 195
(k 9 15 0x71c674890dd7043753d016a9a91e8a9720bf17d23dc121ab4844824264b1e5ad4d14f05ca6a5f8c945411a5f8234bf674dd1ac2fc5e45a50d1610bf29a86b8e3588f3ac5ac8d8c11893e45d4c4a2a3acb51f25447e9151d665ca68454a69563582fd151fa5347591ece8524a69512425a4f91350b92fc64a2a17e65ceb5e42d490951064a42a685ad4129ab483b48f3ad0d10c5a41213e4b4b2ebe8594a096927a6a5d71dac48a0a36057236e591513d65ca68a49412966247694d23d9d1ab11e1bc46dc114129ab48b95e4236a588da92161524624b0a967594f0b0a928a96909b29e23c5fa9a6292e0d9242a68b097d2363744f4b545427a525eb0d9b82cb8a490d71d6913d2825242825e462ad226a8aac22c22d619244a1aa68a68be8bf2d6a48b4a828dbce1f22446c86c9ba11b374b50ed1f22d218286aea19d5049ead616b2faa494146dc108a8d92fc292b48f92d45049e8d90baac24a42d45fa36cfb3a0d92fc325691613750d22416ab688697d16922a2947c97d2d416a6697d46dc706b0c521a2b91b1690b52a27c8d917d26a8a88a8d64797ec6b960a6a422d414d295892c2c698a312154b494d5e416a8a8c497d2c2b494d0f948422a3665f5692d42f23c3e4a69791795043a66757d5251b25c77)
(k 9 13 0x324435752d62a25d4ce9f209a91e5aa2a33a2a25a50d374334488a58b191b5a49a9152d42d4548fd11ece8505695e42962a5694347b05d54b2d42964f57532ceb0dd0a62c61635a5250c11f2454564bead255821ae5a965051b26c2d4d796916d236bc8b48b48b52a2484dd4347705654b5a4758668c11fa558cf9b71d6162b58ac8eb22a2967c8ba14b3e48a8eb2041f2609151d69a96a478860425c152d7f3645a8fd1722d2be9295d42fa6e8aea965051b15d129614a0811ee08c5316a58c5a82b4a4a1632ba149705695fd4126a2e49497d5d4296c29812ba316b4a4a23cc58c55a45a55d17d14aa494146c46cdd2ba454b4a921211fac29252d2a59752a25757d282162768558d54d4b306dd511b2422966947e8c591b24aae9756145d4c09633e45649e98b2365f51512931646cbe86c53d495695b42ea9a94b212149312ae89aaea14b5d4f922a5a8382c29af316a59093647e93a1750ba93d2d48f5f416a32c59a964f5293ac97))))
(br 203
(br 63
(br 165
(k 9 13 0x59ab24d46485985a91b1560d91751e4c714946cb31513142644d57f0b5212baa1ae583b467463589544b293560459c21a31db35446a4a8a6a1669eaead79ba2b217d25cc51631d6ce86e8cd17d24a4ba1a2ea14a928cd0d9a4257418ebaa82ea8434dd192758ed1a6464314c957459c59a822fa364ba8cd04b8d926c65a4aac93ae083b4598cd0b3294ab1a6212312264c73753d07526a2ac189314c91751fa768275092423f57d0c595916463cac89526a478aca1a9292e08f1255049710913a3f4ba99252972c2809d2ea5a82c49d25dc123c1ea5d4b51ba05c8bac484a8b10dd16ad8aea4b96631249430a5b5b1090b0ac489e8b9494972aec588d8604ed5d427ae1b12b39f210d5d44956d1d625205a91e2ccc72ceba8cc8baa52ab94a1415d4c48d487eb0a6958b05a8a9059204870628cb1661a92e8d8374698b524ace9754358f09292e24a43824acea1a3125d49298e18e4b892ada4d863863b323b9920d9baace8668c916aba8e59ef386c48c49d63165d4868755892ea3adc10845d41c12d454aeaea8eb6346cc6290d31610d6156d4957d1751751bf674628ceafa24ac58ba8baa4a86ada3125d4eb56569)
(k 8 13 0x2f2baac6564ae8375713020dd6657506e8f96655955c0eb674ba9ba44d510ba8b3baa335510cd58c3646e855859ccfb125d4975758505c96224a4b8cd1750c4a1aac886996438c58b5a5243425c6ea36898ba86cd992e4372c5b12b3ad2a082944bad203e93623cf90ba8fa2b447a2a69814a346be96b2c62185f4928fa17d23cb12ce3c8b71a6b496a1752a2598c4ace07912e598b5ace639ba9e8b195d2d60b557430a4557f0dd55c9956458c375574f446c32459aae908a897f2d65748f18a3744d8dd30a2d5576744558956458c375574f41ba3245ab125ac3755706257d37464a3690be61695e48d89093d0c91a6375572364d90e06e98eb58b1b1218e8d81a663484b164e8b198e4a55767c2fa5ad1b44d49))
(br 43
(k 9 15 0x2a221cab89095732c9e86c95118a2822fe16abaa96868ee1754642ea9095125c355572cc18b5258917d242292e5852b324246eab24d42d5811924e90952d572eae082faaba92ca82ea4a5572c65aa7a7589e8a4af262c4d42ae494c49ea16a162362c3975594ac96a7a8465752a25cb82a591e1572a2a493d07a9752d46e8b685a93a4ba96599f20ba992bc83b8ac96a628b31ba0c51665a8d19351626484d4b3375490b908f16655cb50a89666ea7a8a8ba8ac97555c312b29590c4aca574ac8ee2b22b24a44a4ac966f299d06c92e0dd2ccc74357f06c921594374648698c9275590588d91924b81d4ab2cd5d70414a14ac591e0659161e49731424a4ba1a0f22acb32e54b0dd0c717525d5d06c863966baa96a0838a69d8b33aa58648b31ba3b871494a962c466871cb1a965659d5fc67c898314c91ba90b2aa48658b303647692ebaa8234c3321c4b33753d614674be8354beb3e668b5a420c9355130bab3608f2f22dd753122926756b6642cc6e95d46c17223cb122633459a520cd9aab598924a868ac83d4b31ba89b16a081aaba92e172698435750ba12503c962be91e11e4349499612e598e22fa708d316e5a8599ba9e84582c4dd172438a519d2ea3f4b692e25212925cc509292e869962364a4324698dd43422cc51dc1a6be85a8d320433ab68ba9d6ac81e4b51a6ab8364f51aa2e42fa5655d252628be8d998b19d18ae1ab2b682d5292fa7592e4785a8a51122541e4baaae075252408aeafa3125d55925cb352d69)
(br 165
(k 8 14 0x8f05f4ba9876cc8f2d46e86cc8f0b4b66558ce1af30a6a8d797216d6cc40ace1351f23c82ea529595a426ae09673e4b51a6478374c2b662420f961cb52951b1dc5d42ae4949ab0226a364abaea4e82d490a1a16a55890a360ab1b246d752ae625af3745f42e46ab162b25f48f10d21a3a9670b31e4ab1d72da564d9b4e09d62492b166c8c497f1293165c9fa172354868c48d521ac588f1652ba5b51b4858505a93a484294be89d1576cc59b820b5494c484e8b52cc624d39b323d8b175366b39f2316224be85d5a91575f5c124a3162c662c558d532446c3250d63cbe85a99d18b55c2ac8d8d521a4a5756cdd515905f4cc91eab91b362332435756cd6d5a49710d10d6145d56908d9ba2387c8dd2363b8908668d55a437424a7cb166bc7d16924a31a2fab4aea869361d616a3e469b1e17d19a7c8eb2045b44e8eb564172d785a9d63e53523c87)
(k 9 14 0x3e4b51b231d995d5630ccaea4555d02e4d1b32ba83e599565571130c71d6364dd5441753346cac619a5d4598669b2a886386e8c93645ad5d61436431e324acac61fa167152ea8d35d5b304f30eb5b320972c633219aceb66528ba8d9a4a648458cd5ad290b59252c4b38b6ab20fd25c3748744d8b5a54116922a1955ac4257d34634d5707718e8d88d8be8a51666384d88f21c1871dc2ccc75ad9f3346ac3347cac61d64546e875b525f462cf955d59014a2546ab5e3e80ee6a91b22cc53245a45a4cd058ad2be96a09b10e66c2cd8b2d68d9ba9082ae58b160ee5a4d5252192294458b33365ad1b44d4905286a8469b24bad205890e1724bad208f2eabe96b4841823e47d0ad13a47aae6980b9495712925ad630b5aea5249a8ccafaab8ba821d7d55ceb063ad659cac8b391eb392e55c6394a5659902c48f18e25ca52b2948ab8cd31259c63cd99594958b19d704ea989252ba8d50e0b0e68d6518724a08726c25cc76acb59a31d42ea484d191e32c30e478ab26cb15f56906aad2334ab81825a5572957d454b506c84b82944cb5658c9b31c12e3888b03c92e3a9aa599673753d))))
(br 213
(br 53
(k 9 15 0xb4915584a68b48c9161374a6b8629a29a5f4434dd72c192a69494545e48685954d62ceb2fc1aa2d45ca2a434c5a9e2a20a4975584c913d5f5690dd1651794a4628d514b2ea4850d3254d1491614d44f57d4547702c481534a5857454a9a4687c8a68f96bc274588992ca2c2629d60735a46a9665f8be83c9024342b44c9aa6e8654c3a9a1ba2d2ac8585695041622c24349495a648162949611e5595347302b4c931a5b54d69c770b0ad21d613a7c97e099354dd0569d617e3246e8c38eb31e56ad2a085d49d064b86b48c7b5ea5815ac79ba16904a591594d28d5484ad3254d21d6717d26a1af10eb19d618b52c0ea94894ace2c4102166378f23054b06f182a4afa0f226d595a48a813a44a9a13a1755a4953ac152608891514547581b4a95a48715119a24252c535756bc29a66844a96bf88a94d112a793e03caa2a5852c908f661ca5aca4946a9753054d024ab18792d47b30e12a3545a982b485a89d4549b14122a59cb932452cb3819aa8b5e59ceb1595a45d45883164e8deb3859cb35642a42ceae9512b4c9535190890534be97526c9a8f2d78448955fc22a4d4911810f24a9661692ea3049b0aca964f41d4b4ac207530e59d4b5d4792d4089544c917f1695349e85a57f35e59d4b70c35e224b4a964f4a68a693d59d75167504ad374c7)
(k 9 16 0x529ba258a6812ca53750d0a502e96a2647d0a55fcc92425d4ac8970a562c3246ea1aa682942944f1f486ad24d8588b90a61b22e45d15926a8c809e5c92152cb50529223645d45d4a6a423c9ba5987c8298e18565512c65a58b464b314d07c96952416ab48f94f46254d62c0591f225b168d97e5b82d2a494d2fc3b8a494f2a221cc76dc2a25d51b21a2fab685b45b54b27a3b8a5afe53cc70a888696e5f85d4bf504eb0d913a0b51b24d816abf93a59a960b32fd3d15927a5b9f20e64343647eada2c6544eb0aea4a2542965655131417ec59b24e85fcb098b464648d3031551584948484c546c2a2574c51b28697e5b86c8908a593664859866ab28c81dc6694a2a2334b3374c7535a716112931658425258575195494b95a46e8324849da1613743242c2e2a4229470cc585a8bf294be961063afe5f4c59925cbaa1c52fa5cadab48584ba8ee1664e82e5695b4f952c2c25d4c70bf1ba484eb04e8b08b9544bf3e416a398c71754845845f85d4792c25a972b4a7a0d298d2fcc511b18e6c85d52909531cfd0ac8a52cc314ba8d92fc9d0ad18b2ea2c214a8d8f231663cba95a5f8c70ad0398ee31ca53752153567))
(br 223
(br 53
(k 9 12 0x9eb160ed2242d6c59ba5f8c59d638e26a534604a49c75ac0d55f49aafe21aa6a96e58ee52c9ea4a182c4862cc9534b58324c49825349d05683e85d26cc909e9495a4b50b515a6e8ee135304758a5852cc16bc624ac93527a7596a4782d2b195d61c62d51644166b18648dd5455953458caca92079182b484a8a889b62cdd4f44d4544c90c14a50d305632a2b484d966558a899261d4d058c609665a9d616a4d42ccc0aa26ea96bf98e0bfabae19b31c3366d782a27697d624929f20bd9663ad7d192b48ae8a5886ad22d2324c1784c38c38c38dd18eb585fab218e62cc95454d0355692a20f92d2bea965f8312cc9875a4b504888d19c5445a9aa2d6639ba9eace1ba16313a5a9662c49a94b27a4e89a922264bf0890bf1a62d4f914b27a5f4eb23c116608c29591af52c6bd3d2e44f44f4d79ba2923743753d6145249e818d3d296bead231a61cd9959534d513d2921af1669ead20d34f4f915930e5ac58daf166a6a523b8b597d05f9aace8a6af21a34a4b99d60b5a9a3751326a0d5172b98c29895ad3d296d790e29a5a4bc8a5b5e3ac2fe598bf9d61a93acb184d982d796a0ceafe608eb1662fed7a321662b426c4a99d5fc52c9e96b6bcdd31d57)
(k 9 14 0xa694a14a3e94b172528ed26a5acb313c19814a27a9629a2d24f4b50910c49226c8a88f26e966bf82b4b309912a1515354b3242c60f2a5ad25a81515fd4b242528a8963136598a6a1a6e8ee1492d4a591e1f23ac598434770c72cc11a6555173d8b151434b18b596309098a365a746cbf53458c14a3b96a324574a89692c60454c2ab246b4e8d97ea485acb19692fc3e4d34f4b715117f3125f4639d61b3544f900b562cb35f464a364246cd515a45743245ecb59ba05b966bdb1614a3750d5442d25ecc4baa27434a5a4c697e5ba36a68312ccad20ed0eb16a275896643750952c1a5434c59691725f8599baa8a7ab385e57f16b3365f88f04e9f2534252cc9511a629a34d791f409d2d25f94a374c51990425292fa258a593509d29a9497d15cbf23234c8f72c4f44f5691f20bf4f5a712105291e9e8dd5f44f44f4f929a94858d3d2963744d98ed784a4bf19f2968c8dd01ba63a9a2e5590c71ba9eac60bf5f46381e57f375512cd57))
(k 8 13 0x21a2e4beb1a2c69eb3e10d11e2e53d2fc5245345c96224a5d53d14f21c2eaa697eb682cc5c9624f4438204544c50b0b1264a9a4f4bf2741512e46491b04a9f2434d31dc6242cd8b236a6b1a4d429ac586458b46d5118b4f40c546cb08908d94354d10d2c65d53d69c535b72fcb71752a22d2375410b19613343168da42a485a8dd16369d3d31c2f6ba8d986ea12b4831cdd2d2a882f6b0817e324976942dd7b62d510c91baba82a26358b31463cdd1512ba2d2c597b3251b5342eab4862d4d2d2a8a82b381bab0aea1a62fa23c768a5334898695511a690a9211aa685f411ebe8b958d690971f26986244c98e6e8b48f913a30a1f25458b2e45f45d58f2e668c1095f45ba2a5958b584bf4f557)))))))
(k 9 16 0x5645a57574c544ba94d56c8a9692c256d911d35d4ac84ccf552d7b1632ea1d334c5092614d24a305692c6dfb3e26a3b47d8fd058cf11a6c28acad256d2565c364c497d0a8b1a574ba9e23b4385850d507e9aa7a8e15a41e2609755356709b26a1ba2ce3ec909aab08fd06490d2549095919a5e47d96753426a3ecb08fd0c1b66a6b0e0f11c2a6ace47b9e182294334ad3c4558709424f85286995a3f8608d50a69e2929361591da4d84d9761fa3747f1dc2c6a68ed021d752c66a8c1374fb1ab0baab65646e8e15342b6534d3494544356a595158456c8aaea2f21763ed75534d514c2f26696704e89515a2946b3f429678a4a1c235656c52915182688b68ee3ec6f0dd1c21727e829a8686aaf27893609b3c43f4e11ac4f1ec4cc384ba8999753b55b0a593335434c768ae9e2928e10624a4b2ea59fac28296d997d3f4b0a2a159574ba963266a691ed3856c6e992169564588334f12b54d0adaa20fb305750266a69e23b49b0ab1427099a04da9a3455d18d356b486eaa2ac84f87b0a51acc595b0ac9da3850d52cd51752b60cd316c886495b52cf103646991ea598b3d52519122a5a4c18768187284cd5359114d5d4c1af229a3b4fb3f57f0d33325d4292608a094937460d4d58c2eaa6a422ea59c34c1da648f50c134c9d1e234a5f4ca9751a6434478f13455b22a3755109097565c634df95b16365c4f5a56b03244f05a93262465c294ba95a908fe0991fcd33743546e8a58a115b32ebc9a60a6942699670499a62acd5024daf34cdd1dc0d7aea4987f34c8f3d42e44783254d15b29a3249f3342ba5a4c959c2d2c48454625975f4454c29923f84547d16923c931690b0afe5a4b6b8a5f55b52ce10568c1374312cb9416145443725650d52d5b3b51b))))))
(br 148
(br 131
(br 158
(br 112
(k 9 18 0x16f1da09d255090c6838acf92a2a5693f4614b18b19aaae862495424a106a8bd942ae83355d15218337c5489d4e434a9c942b185585bd5d284b486245689d0ae969624952858526a84a6e135312ae9390d89890d53621b15f45b916b48be8ed1262dc2fad293a22d3962c0b3584c4ad209b3b4be88b13a9cadad589c811ed9ad257411e2dd69189575c144c55c275391ea2b46249c9692ae598b598917f5a45953959d6d0c6b2e34e34ed4aba0de59435a5947d4f3b4ebe93e1652facb86b1266c4ae98d2c25946b1d324df523c09d1eafa9265ba725bc5acd88be96b2c2598d896b3d437eb593e37c3d4d888b2dd6962d870be9d235430ab69651851525ad8d1656c4fd0bf9b130e634c29267a4768da9855ad5d1a930e6cc1f567da30c1b527d4f3b16be8e097d5b5390b5b721bc5b98d0d897f6b4b689c8d519718ed8b823e823c668b76cc36223c8b5f4b5b6a18b4e4b15a56309a8389624785a4b1b0a5685a4abb124e4a1424b505b95a1390873f4b911206d21c9b13959c5916710e0d55a4ae9390be95937d8b26c1bcb59352b46b02d48716eae9392b20fd5946a8498b72d5633a45a48493903892a5580e2b79572725a8c69353f4870408e621c4996e0d52724984a8b196f26a7e90e0f2274254b518b3f4b713c22c4385a8961393d46aab22129a9be5083549a85e82dca12826a9222ca668734d7ad64d4b557462cb6868cd098d26ac5aba0930de635b129ab19fa0b5284668ad42417a2845b9221022dccd1ea18d24c284b73f4102be862d872b6b58be95b24c6c4b59612dcb55a41225e96509304ab6a59d7d09d2dcb50a117a2745a8b70b517a274933d53923cd3)
(br 105
(k 9 16 0xb386aab20569822d42845a99abe866ab22582b45a9820bd96f58c9119115b5ad6d0ae93aac9aa378b78bd8b557457559212056aae6095d5b53508118733e2aed997a16f2ba5a59f5640ae24d9b05a44e9396cc4a97aac81b44e8c12f4304d519ab691e7784493912e1fa17a2c49319a5f833e5fab24242249c82b2c897b3543f5352fd8b1ac2da5646a97b2fd670cd0b68de24c5d8bd9566a84d46d356274b18d62ecbaaf64e4bd0cd092922b18448c89391bc40ada424ad23c1aa126488be99ab18bd9391691572de5ad9114d5ecd519aac82fc931392ea5e84099a849427880b55a46853965cd78cf95925432e2ec9715621c13c4392a24c25c9b62c5904e97a3345482accd13a2a415919c89102264bd05a9bec593618e334548b516f21c951ac16f204ab16e2745ac3f49c8f2187272358b79562c64e4932045ac164b72fa4c96a19a484b784e8fd12124cbb1212dcd505a89d1ac24c9a9591b42122749c859c498da5ab660da2d565224126908f105a8de4e8e20bda123c4908da2ea59c2a9392d4812f40e6848fd16912631a5d56313c4e8b705ba721574949c9694243549ca4216e4949a9fac59672e48f05598e139126309b319c4844857b13a2122748909d4e48f0fd1321325d45a4fd1cc1894244ea4a2424c8b49fabd8565694e4b900875658d2eaab8644935a4f109316e4d4fd0932d6909aa1022b25a4be975102478564b594d234439be6685d4be90208123cbd2d4a13d43540911725baca15a284cd16b031d7d31a5c89124c594488cd2dcb505a96524c244b297b066aea5acb52dcd558ce9)
(br 106
(br 177
(k 8 14 0x4792e908cd4dc18e7e8cd284334ae82ccbf2de2856b17521e2fc6a5752ba508508ad43cac8b50a15ad831595bc6f05258d136668b7aea0916144e88b2e22e227445aea0aecc9fa529be2ba11e31d6b0b49750ad615d316d1af5d5a704e96630e614ae96b2842845a8912fcfd03c84e8b51648f23416a5f936498ba9b12ba1916846142ea50b222e2d3987316e99261a96446a46bcc75ac614659912f6d095960c5ad6f1bcf116d1421420b914a4d8b72da5a8cd5d4282284c2922332614b50b531d5d1752b22ba5d56d19930a5748d0458591425a8910b331c9b3c42f66157508f0ae9855d4cc942d78294bf142c580c2d3942142788c10a1182378c72ccfd3b44842344844897e6682ba5c48924cf10a51753b45d56b0a51f535a6e5a961c1652eacc98d30a2c8ba96530a638ae98531ad68cc8d498b332614795c4b72d4e9)
(k 9 13 0x5bcc1aba093284342ab99d0d4942bf98533a26cbf13e48aba7882dc60cc596730a4eaba1de37c508b48912fccd1a12d2274614c59a1574f166413537d570ce97b3bd690b49becc8c297f16f66c2fe4896962d5d16903898eae85ac9f1a15ed573c4c10d6985332b7860975332ab8788b5332b4861c61cf113a789e237cc1166c6aae1821e2598b55a468c6f9a719b1a76acc1966aeb8216f3f45c4c496a245ab3323055d0ccaae5a416a378d58c133276aba6f8928bf30ec699955c166499595a42cc244d593e2d65a8d0873da1245a7574f162c6acc38ac8cb16a2dd69048b42564684acb1a5ac1bcac89331c6fcc19be0788c112e5998e76abab3ada05a8cd2ccabaea19a142608d496d059b9e4d58b2d55d15d2425a4ba86091a2baa081e4b317b13e5095d242c396918d3048d0c14d50f15d16b14a9084d99a5f86d56b04daba768664d4aba9a96a6f85a8b6aea11e5d4574ba969285a321e55c9d1222455d09161427c48ada768d48912da49838a684ccb16aeab2e78ac82449d0b78d6458b51bc11619c9f24d8d06f027c93634c11a919ac391a11656c3049089d1222d25b4b524c142ab95d5646642da5a891574ed26cf144c0b89427ead22745d5210ba98b1bc5d4509262da2ea5b4acb2e3325d56f18718723cbb55c0cd176b5897126c38cf96d5d5693c4f5))
(br 111
(k 9 16 0x5a4b13d4109285630ba95aae9da0f219aba89d0c156426c568bd91e1591dab7b168486082748f1352e4f513921256c5d49cb067692e015a35a1213aaca4a6082c6b495d13aac869492ade5299a09a9822e466aba26a848b18a52ba9c9da0479d6588a904244e91ec59727a91a14a1631095d4750b1aea30a8494a7685a4c10bab061dacbac60aeab266a129288483c9212ea2a4b90cc97514a9089d2c4564a6975334f50bdaba0f21ac58a129a9429b82da529fa2da13517d27452ada565253040ab13e60aca08d575590564ba9424783385091eb785d4a115ca533415d2b4b38b318514ab19fa0cf952565254e430430466866966b196d5d4ed43c2944e814ab3ada58cfd02ca614a5116b19fa564e908d13a2842f6c196f5ac928424b191aac85bcab11211a4248f15b0c64d94a668b18294ba95214a2a46d4e4ae8284479672942b5354240a12e4528a9116b1862cb39522ce5cada7e8424ba94a494cd3b4bf0b794a1827681e4b394a3b42fa3c89d62cf50b484eaea614615832de3a8c196f13a468b88f519a19a47a7261da92ea4d8d48f519a468c396b0e43d46f60c18278d8d171152ba9855bd7d0b58274749391ec3056b60c2f18515218332e5986158332e479fa2b94a2ba5d4575f50daae25f42244788712ebab5e2ea3f4468a5122c29dab185949ab6226415d23da904b7549a8a50ed26a2944f30433e6cdd31836bc5f46ccd49a73b5d55d43666a4598ee1ac1356a4d98861ac8f05a4f519a47b8211e25d8b61c55c4d55d275130d2b0669cb78c18d69992babf9356ac2c65d56b14a4d41d4449dacb817f30569272be8ae98d5ac5746e5393b56709c9da5f49a96b060a424e55b03b5393125ad83356598c395d332634b4acee0859c8d0ea17f2c262569272be82c6c18ae304b794a05288758cfd0b38f221c356448c11ad393b58b5b4b5)
(k 9 16 0x5e85c41e24d97a615752ca0cb8ea5b83a8bd0bd1da594556a41dad49221365c96ab1866c4f8970bd244f10f115d2eab3850ac67e85289117d2ea848b703a8b696321c4f2cc1755b4f52bab396a087306b68c196f58c5bcc197b058c84b0a5e88496a50b8214a1f459b3a759960bf1712fa5a81e4bf15d2d5a50a10fd2fc26cc716aba805726c6396e61cb50a516e61cbf595630f51823a43a4bf2c211e11e5f85a8338e92c65d4bf61ca50788b527c27cc7061cab96ad98a50a562cb6b32574316bd96161c3f4a68a558c8d23c164b089d1525f902161694aeab21751d25a8b18ad91616f5d4b093a5f85d4b343cb73ac332574c12120671acbf08109d16b1752048f4244956d2b278813a928a529ab699d43cef1612ea059982928be9616941665349b2dabaa1e04d9e2598e905a90f26c4596e24a2545d4b517514d2ea508c8b4624a5349b43c870cc97543c494f11752d48f04d8fd23c5d4670a6b4a494ba85d4b524a4db061752d56f2fd631912fa5d4316b697d1d52266647caea0cdb3e5b5755bc571591095f4b68d61e22ea3325d49f2845d4b69612d4bb55c16d694b51d23046945080b523d9b26c50a2616ab69635d55d3b4cd)))))
(br 166
(br 180
(k 9 14 0xbd162b68950953846ac32270ac6356c597734cc38c3ac6079356878bf1a65b81de37c8961cb18328ad12a69992b28322bcada5dc23c688ef1d65d85e56d60c8faea6684889311e0de4b8ac8669595ecb696737e5f56d2b29c9a61755b45b460d7533417b62d592da699de1872b20d317e3256d6ac6b0c5ac617eb68669755658337c60c19ac096d61c47cbcaea2ba2dc2fc23cf13343f4b29a519ac08ba8cb5b5ab3ac2441e45655d37c30e2a9ab116564cd384c502fcb3952628635630b6902d599a2b27785b4d3163334f149419ac18bb12e095335ad0398c712225d831765b835ab69e2384930498c8ac678858c5d99266860cdf8c917524cf11fab68669c2d0858ccd0cd3845dad60d32442eac19be2ec6fc669de17560cb18bb05d5d368cae92678ab26a849809524cac8d3384a115a3c8b7047c9510e23e378cf9ab2ea499a61a661c59c89987754c88754e11a627c6d2ea649521590d1152ba85e8a91426990e08d92e688d344c324b13c4192548588951a60a1254589265e834c950a124c588c916ed69fa0639e2c191f35618734cb704689f1b458c699752a41e4698a91e915434d25254c9334f5)
(br 191
(k 8 13 0x356bc9be3bdad1f26684b8b69776acc19e20bf3b4ac85f8c96047e8564d51a23342f6ac89f176df9e2322c3868ce5976baaae18356444cc08c2ab276861559306604f1634c58c933a69443cd2b06306499c21a93024e8bb97e3c5ab070b5a59d871770352648f13adab60460c8fab2baaba0e1284c88f134a2da3d5870529650e9314eb1c23d5ab047d590bf5b4ed0ae9d65ecc51eabaa721c25ec758759521d60f514ac0860d5d5d4c70c737ccd05099a03a98e498a53a4fd0e78768488fd37d8d60c7586f8ed1255ec2ba359d60d624cfd6acbf0cd2ea39a5758309298316e66b823062baba98a0cd3b470a3e87813666b5619ae0866b5e1aa7482ecc59835642ba6a98317a7492e24a3141aad69fa18d57492b062ea68c635256acbf3c563)
(br 224
(k 9 16 0x324c50cf8928c5605632fc1a63b50f2ae3ac6f8314e11be3b4791830469aa192629c2142324bd9da30a49462ac637e384628df34c6b05ed8337c1b4ed1d65fab23063066a86845ba1e3066845b8469266a869a6a7086a93530276a260d524a14a494768da3ac2dcb59a61252ca1362a4a56450f58c5f47245494aab8698c708914a594bf192368c737c76862c294b28da3acbf18e0c73d4b299232260d0f58c34c528b18d32ec3a51f55d8101426989d564b19920c91424489d3b417e43c509815f46c58b2f65dc3cb3a0921e4a16943d98a06481e49d2c6c1981564df49443c6983ad8b18b58cc95955d33419a37e5fb2244c2f67a87a8c96045cd6d0b6a6a5d89334c0c5605ab1a61776ac6999aae833e69b020cfa26604bbb0633e5dd5b5ec16213e66976aba3619131a6044589294a668e91912fa604bf0929a614a5b4ab97e3a49304d8ad142314478a5334614529d25d85296d1d62c4878c70c53a4136c896d31666b06b19e218a0d31e4f5034cc526a4e8870c514a3cab213a0ac8a52f66f8da1beab8b19d6628698eb4d4bf0629d658c699d29c83024d89f3243a8da8b1ada528c898d0cd1be2743245b9a6899591a130a5ac684ae8c2ad674ac66a8b69811853ac574c29812da0da234648bd95d60cdf46c34a2d6275815b4668cf89d2f62b66fab269813ac09730c9126c59d6302b6b561a6334234604b2992284eb1852ba624c08cd3c56331521)
(br 213
(k 9 17 0x2fa574bc9812ea18b352c38594c92faae9753a45d45d4bd9921aa0c51363c89d2fc6c575574879da16518ac08fd0950a113a0956a4cd3243f4b38bb99a69aba061cfd34cc092a5946281796053518a5896743d3938423ec382549a93aae8bca725d41e4788708bf0c93344d45f8cd67c3149ab06ae8648b28c394a66819a408c914a5f98a90b1618a0efaf2baa1e35262c5289519a10f584d498a908668bcaea59418a3349d3245d4f1575813ac10e6985ecd33340950f221ca134cfd17b3027881fab39a63c5393d42fc78862864b161c5594c891f2ce0f1714c561d210d317e3c41e2769fa10e0bd1e2bc99a8783246f8d31e262a42ba867c5f84baea7587582fcc53c4d10c50ba952314ed26a6f8e10484df3147e8f534d395b46845741ead89a91d20478df192d8b6a6686a452b6a5fafacf8334f11d63f4709390c9595831a12ca5f5210df12e282c18bf72c6c57b71c3543587eb065eddf0ed19a2ea5f5a33a43c47e8d897567c9083347aaead182fcf93d2684e8af6d787a868aea384c082ea5498d37c362bab3e6b423c2fc47b62bd8d635a4840cd1aa748b734c768928f53c48f2edd30b29251eaf487ab461e2494528bf5ed8b1b11751922fda347d910c9066902cf88790e35e6381e263b5e10e25d8b06999a314769d25d8d69212ea1756c4d18bf6451f5cc1aad09a905299a3847a9b30709aa334528f568436a528f53b58d302074921355a11eac4a921ad6445058317e17e484d69a331419a758d69fa4858b1750bf68d1f5b563)
(k 9 16 0x314df1aa334142ae9390e93f5410cf99155c0bb3552119aba8ba8668fd18a7086445d5a314a669853a46fac664867c2f66355d564b68898bcab25b575090b425656330e6a814a324d558c30aaeab274833ea4b0e2f65d4c09872da8d852ac6669e21d2284284f10b7095565211652f65cc484b3ada628648648a118a789393d40605212c4c55b4284314b158cfd030e4a96d18a408448a1324bb0ba902ad8ba8b747ccd34c3f4ab9390f10629853c434cdf48424cc88bb55c4d434da9575130cf987322ab8cf9673229cada047cd4b0a6aaba4942b66f8e115d3c51b17d322242bd93917317b3a4b391f574d35642fc614e90788e909d3858574c0d52fcfd2723c4908489be3d4708e91927e9210529aa3a4f16143347884d8499596345b9aa3d5490c55b5830fd27218a788eb0d30d319a788eb23cbb066b4660c14a748f5634614c182fcfd272c8b0e8fac618b5740875ccc8aae31a2b2684e7b16ae9a62da32259c9cb660f54e490b16c389c8c3aba0b3b0e67c5fa722b2ae92162c5ac67d8b0d36346b4b38bf1215b47ab0ef392618748426acf8d0b0e9cab60c598d565571772da1eab3818ab69d63552161d1f80c8d)))))
(br 160
(br 146
(k 7 9 0x33e2d57519d0d33f56907eb22635b31926f82f25f97563432468b5a7882945c97e14a2e5753b5630d6b562d4649be3556914a569da2e4df1a69c833a685ab5a4d08ed6ac37c76972192b4aea43810e324ef2ce698b48c937cb10f103459f71476a723820ed6ac5caf2b185a86a8b537d692fd6d)
(k 9 14 0x1a90e92e45d459cdf42409116ac18e9384848ef2dc67c59cbaada1872d416a5f9675b430e708b49e227513212498384b513a5bb8a0911e45d4b38c937c778e96841b562cbaac659c59c47cbf5b462c6a46fb2e30ec19a344c5d42fcdf196385095ac17a848b3a721636b45a420459cd36b4ad09718e2d431c24db32d62d4d32f5750b19674242c4c485baea0ad17ab38b13c45aad233e0da34c9314a1265a4ba90e9cada7a82125aac618b2eed59090b561c2c62ce6596a5fa7232265c2d4f50c74241eacf9770c6b662de2859f424772da199191794e6ac60a9354648cb2d4870bc91f2d4b397eb682d475a727a823c5096a1aa5f8ea92a59d096ac1d46b44a8f25b42cc508e92da32c610b518e1beb19521673d43456d2c69c816acf96316e0da2d4a16bc8f967424b95d416d21261d670e144c2745c9095d4750e92ce2264884d9721ab59cba85d51f32c59cc95b431230ec59633a40a12b46658924c185665b1312c1a267096a048b3a122c2b5258c59cba8b918e22659c5f8b92d459c915b42745c84b8ad08d1728992231d093542745a86946ab525d448ac635624463a120b9614638d49b50ccb6a59c2b4b9614b538495574ed0f5093384b7969074a725bd77038599362c88bf1a51a9322d89393a56302d4e91aa0ed1e21dc748df6aca52d2b185e96706f962b19eaba82d4b29d259c6943245bace34a594e95dc316749753ac3841be4897e3527497558d5d0f533e59c5741da5689d1522953904096a5742cc574b395a32d7521c4e4ba8295392c6d98c92c43b469859ca937c64869d632ea59cae9aa5fb5635a0b56b4b10b52fc3d46a97559d695b4fd))
(br 164
(k 9 15 0xb6867cab97b18558cc9177324cd16d1631bcdf1d2385a10b18df1c23a5a35ac6a4b7b1a5dda71997043c4669d2199634c29776748fab246803c9de64b42668668649be19a7882dcb508b334e958c6845b85aad68985a8f116e15732447d6b3356d050b1a3247883c8c90c13c46d0d30ef1be648f1334634b7b1a5dda719970422ce918d30a5dd9d23e46ab23b85a8bf0df1d26496b1835b4bb86086346d0c931c9d2f623e31cbdb0aacafe0b530e08fab26a8b5664bfaae1e218d354cd58c32c708950b33066b4c4ac616e61d136041c5705135b41c422cb19d213a61d133842ee58c79334b50468a144c5a84a864aee58c2343244aaee58db5334312e084489d11a5fccd08d2fd6d04497b304614b1999234bfab26aaba768899631652fa1925f58131a2da634d53342b45a82d65699abc8624568cd55d7d3c416abb85aac605a9be34c6056b2ae568344990d32b5c50d58b52740b12d4df1a646b12be837cb51623345983345a8df14a56af2b6a427a86156323619205aada5dd5d2c6bf86f91a1ab5b432c2d4b68f13542cc354a137d6360c2c62da5a8d56ac46b3e5f86051b05b8c9595631a71b134eeb8ad142bc96d2ee605ab0b1b4a5957f57469411ebc9ea0122bcbb25ab6a6955d1ab5b59f06356558c0d2afeb6b861da3244699d2d65fcbf575833341eabb82d56d0d33d41e2b191af685f579031ab29a961db12c255d7702cc478a1614f11d6b1bae1aa0b51a67aafa16658d650be9a738abcadad5a4230a15d2d4c29c22ae61cc095d17f61414a234cd0c92faaeacabb82d6da96a1812d470b0a1a60bf18e5b86f94a5a85f8a53256558ce93f40d896ac0a265643c423cbf1421c274867474b321e21661d234645b1a604ed3055955d35)
(br 156
(k 9 13 0x37d350274ef34c6fa4a0e12d42fa294df49437d3567c5ec49876a3e126cf97e0c51be3c56d062cbc9a62956d3d5210254b52ba29438458c12a5a9c2be8a5694332be8a5594fd024c23c43b165a9c29a9d238a0eb2d469aee1a60b937c7085a8c534dc55b42f29085aace0d31a2d68204d32b414259dc53425eaea0df09d16e69b8ab69ea1c519637c6ac5c9c521cb50d294a3f4694694cb2d4bf00a937c793acbf0bc85bace314cb0b39ea2ce3156d37cb50bf3c5753b40b48cbb02b39ea69817e5aada684df05fada76a4a0ceaf21daba99117967d090d696a0e961cd307096a34c694e959434a5a8bf584baaee16a17918a5a8f12c42d4e185ab0e5d42e59f2fd6d4d55b06286b17e528688bd33a34a5f45f8f13155d0ce8c567c5f46287925c13a688c51be5f8689cd0f28786889d3c5750285a32f4768156469a21562dc634b90c88c244b1a5d468d692f42ea9085eaae4e9a6b69ea0c109d384ed017b5fc7903cb322748d314df2fc0c53b4cb3c427413a5dcc0aae5ecc50e10c6975674b697b18a788358873d4bd34d3509d0d297a5b5572d25ec43cba8ab17e0d2922b4855cbdb4a4689d34cef0ab97518e08767cbd97543c5f9a27685fc4e9822f634c2849d31413a6088d2da5f4b497f2fcc51a532258c9a9dac185fcb49421a65c8c110e2c5971811a60469022f65a46d314bf56cdf49559)
(br 155
(k 9 14 0x6099f16a2de84862c62d2133e58cbaafa3623ac5f4568c9334316bea42b29ea16a2fc669610b48ed2fab18334c6ad284b222c63c47a8ed5d52519f17e3a4ba867462b3e08f644bf0284b965c68d6f5d5094d45bc2d423c499a67498109ab16758648c52fa13e5f84483c4d51be4f97b5d490a1208d6a468c70862cf11c2d092612e0e16d5a317f172c584e84e96a5d411a4a8b536a6ab5276a26ae8f11de37c5cb3e1be0ee274629e2908788df2446755733e31cf109b09d3146fa120b965c5daea4f8ce8d32ea16962c5bd9d37c324469d244846824563284b484696934ce1064982254694cc8cc9d2628da85dcc1212ce97f0848c7674634c59732feab93e10962cc28c299d6342fee18468b967c9169cd515b05caae4f8cf8cf99b34657477172e98b18eb69d753b419a2d284b3a08d17a759212641694244e8354588bd5a4bfb46ce83b44e8e62ae4849f315753d41d638413a2dcc70bf3adc167434cba97f33a1aa768c681c24e9423025d5d504697f6341ac7056f275bf6750904fb3a2f42245c8df93e284ed3055709d32e2ec66cc731a2fe604b9865da11c15bcc097f62d570c519219234c11ad28c92fe6a91209b3543245fcf11be8499927c16f70ca119270b3a13a6a45fd57197336638eb5d55d4d455cb482f48f1572d25d4c099a274d30c71222742448d1912ea675690c70c757434ac581aa608d362d9d5a4baade0628bd34d090bd1a5234c113a19d34a5d56f17666aae778669da0ce91a03989f284c557509021aba3b4528b10c5aba3b46b30462c704469695bcad9830d695d284469693223499a2ba16f172ae9225d4322b195d31c302644bf97d65cba8468b95bd57274df49559)
(k 8 14 0xb537d6d0b90b9605610f10e11ea7e82b4df11e28509644604be837dc15b442434de95bce9847cb797d3f43c56d0eb17b13a6f86a92635e17d23c509720d51be3256d2fae0ade84b225f85f82d57f17e23e31464972b68cb819134cdf19219237ca12e56f425750c50df34c2347797b354708df28411a284d51d637cbf0ef1c2698d499d34a5d4cc9924e83b4d508d1426f84f8df1d61b533a2855d2ea7699211e2ec6f9a6608598c51961733223b8509222cc5d84897b18a4eb322ba5b4ce8a13048d15d34665c332ceb7ebf9aa2f65b46759134cf10d50d518a6f810e2759d6fc509e20c52843d4bd34c12509f6fd9d1ac674b698a049baa2759d0ed1822755d284c9425590b50d33167e8648bb07eb22df8c3afa18718264b167583055d2ea0ba8d33558d0ba9aa3146857b574f1564e9)))))))
(br 143
(br 166
(br 172
(k 9 16 0x18e69cab9aa31432455c639aa2aced1d618a15e234509aa0b9b4a63825cab8b7284d33b42ae659d648aba1762ce5785fcc8ac63543d46a95e46cc70769c215d34c60cbf98e2ea5750f354790b18d3354354629c226a314eb08d98e0d52dc5e8c534ced2443544d42dda53b4628768c6850aea6a8c53bc9d4e414b2ba11a1a37257f16e31a3baae6a9693bc7482dd8d1d655c34c3b86990f1f632b4a18d2ea3b8b72ae2ae6a8cb2845d46155d09b16e2ae5d4a134c658f218e55c112639571794d55d324ed3042ba55cba9aa18a758688c28a5304628be8628b391e304d31928d8688a518a5b8529960ba94b614c68ee0a160cc6b566a9da9088797f23632c1daaeace1c23b41161e4a518a17f5d44710e6584f85d4773bc769820d32c6d29753a4484192bfb922442eabf9911dcd555c192748324770d6aea57464afe6a98e2d21da3a4484ae9632ae5a47695d634909572d26990f17e4ab4a17e43c698e95d425411aa48488bf2558d091574909aa31434cba981157324f52dccd)
(br 182
(k 7 12 0x3f4e1034d812d27e9396443f42ae659d65f835a60d6369434c639ab2fe7698758cabb0232231416ed69913d56933414243c639c20b70b734cf55a56705a4ab8b7334d3061cfb3540c716e87afe34c68569334ef0cd0d33f45f8c88508fb21c23c5b97f3350f2ae76855c4399675aea0c53f4568c38a119230e6999a30e352604d0aea17e3eca50cd19225cc53b40f6648cb3ad21)
(br 177
(k 9 15 0x68d910c89da30a70a363025a4322749f6b58324669d63844346a8fd19a0d53ec648cd142359893a43223a426c793ec4b8c89813243a4c895676afe0fb6a43ec142d18cd6443a41d23858532264ae6e7826a3f4e93ec6687596968c23c558c93b57f0fb46db703d8c297d25da30e91756847e8e53ed9131a2ea76afe14a394d6b160fb31c1cac283547292ec8b4619a3a58b21c0cb394748fe0728ed6458b25cbf04b90f394748d895d62432521017cc73ec5f90f3b5830ba921614485911750c73a4644d09dabf8485852d25f4c8b462e65f83b5813120fb3f57f30a0fd2d2e68668f51aa3b5b1645836dcb70e92963b49084b81fa508e51a3335b31dd913163026141fac28e5644c5ad61ca0ed644c298e32262cc297e8d87494b072a963acb492e0fd15a6689a85958119a3f4c93a40d1b52c2b423d4be8d19daa598ebfb0e13a192644af3460ed1ca6143ac3e4e51aac897e1a3142759d24b8354589a31d24b8cd5fc322708971da8d85fc3b9693241913b5a343c2d24b87f2fc1dac698918d312b985d4e51d23858507db6610f395a36448718d1a55fc21ed298d6146c448476bd2c8b065baee2e6604bf868d7f5d4c5874a422fa1ea395b306a8e56bd6b1a52ca3d419a7a8ee1eae096903be73de51f239e6c5a92445297e43ce568c68c3f46a9923947686a8ed1d2284698d60659ca3b4668394b71aab9b620e56a5a32fdb764557)
(k 9 13 0x4845fc972d2c3814a479ca30e3043f4294e93954b55c52cb483958d2d23f4354728c54e5670489f634c0fb395675a4b70cd1fa3942f2508c92d21aa698e552d573843340d33f472b1aa586356715715e2fe1a6ab92ea5a721ca0c92faa5aae1fac3808f46c5b9a64baceb49ea187324768ab0a916919155ccd0c70a955cd3a96698ba94b3945ac9c91b16907e9928d90e0fd60c668d306dc91254e38c543d834e46446ad831836dc69ad25b83b4ab1427e8c90c9156594cd2549a823655a967a98e066a1e19a3a44a9a6c88c587ab221cabca96ab9c20e51263b46489761c2845fc3d9926381732fce530ec884e8c101bc76b166446597e72a9617f3225e4e55d5573ad810e915d2ea3461ca399ab1425f9960e52ea6590e032cbf395910e52febaaae1ca01a6d896e72b22ab85b8c501ddab3957d5a435661d0f15734d393845a42d22dcab9a69c8648e109534cfd04a9a6729ea1962fc2ba5d5ab16932c61c578e546c8705d5a714c3b51b1dc5d426cd30d330e648c897521c242648c5afa4f83a4d32ea09b1d2c89ca5faae09534c34d1b2ea0629751fdab57434c385ab5a41a65d4d5ad25750f0e51a62ea8c8d497521c1a32e6c89ca34cbf55cb733577))))
(br 160
(k 7 11 0x615652ba2ea2c246c971d6d99690b48e11d2c28eb0e516e2d23ad39236b28b48eb5758b05a90f5d43ace90f51ca3b5390ae89c9751d24bb562ea2ea574ed192b79960ed21ec89693347aaea19a424b4ac231a434aea725b80cd634ae96e7282dccd05a99aba9da8daee2d23ac9c8b785b8baaba6585dcb51753351b032cc397e5a865aea9c9da16959c5b9ea19a5742fd39084b0a0ed5747aaee09d0b92d4ed3e5753556d)
(br 156
(k 9 15 0x9a85b4fd0729d69a97e2fa0f95f45dd6558c1652ba4b9ca2ca574594ae9ca072afac584b89f5dd352d4eb3a43b46a80b75dd6d34cf54841652ea4b9d60ed32d6d0baaee0b75d5810fd26a16e0893d462a422fced5b4d307685fc658b73b5811a309716e769875dd7502ddad5dcc08cc8c3b027eaca0b718e2426085d487047b0e25cbf35410e2fc9732ced1d60b72d23b5673856d2d55b1690ab897394eb15b2d2187342c09633b575072ac65a40c69964bb2e31ceb4343e4ad96914a1265a45287c9695f4e50c5ad256cfd5954b0c105ab4a748ab8c71823323326a8b718232cb514a355a55dc2d404b9aaf196a3157756c1961826982dcbf095734b51ab43d7707968434c758c70b70d525c6396aadaea0bf05b92e698c10d29aa12e2fccb2d5771d6ae9da0769a63a4c10d30634b52aeae9d213a2dc5a90f1665b8598b192e305573541665a996768e15dc2d41e73b47096accab608f38410e16a31497234cb3ad3501122e4b196a6a821cb532d770b69752d55b1632ea2ea6755b3a4b4826a5d46292e10ebb9960712d4c73ad0d1770d316aba8b482dd772d22d22dc9734d6d3d559)
(br 164
(k 8 12 0x55c0c93357704f8daaeeabab2608e906251b0b75fc16e61cc15ad631d62ba312b1816eae98d58cc3b0618734ec5a96b29ca17f58c3546285fcd5635570c2ac255d210305850acb0a6aafe18e16a484c15ac142ac982315a10304b56d436a4697f355771ca16a314eb55d5d3b45ac1827496b58c39431a60ab2aba6a0c28b531c5b831c72a9660cb360425c5fc5f83a4b539557030a63ababf85f4e555d813ac0b532c304cd57475c9a85a9caab869c182aeaae66a42bb8c28a59ca16e2fea58cd3842d4658e519a05a95e55c8b3a4c10e518d0b5614b29d252830a5957f31cab9d6b18324eb031d7f60ccd0c104b8a55dcc29da3ad215b4fd)
(k 9 16 0x604c93ac699fa5b41ca68c5f4fd3acbf0e50305a13b56d04e9632fc0b532c870cd9633466597e729d6ba810e7284b89f2d4304c90b297e1fa304c962ceb0c698b332b285a8cc9a95fd7558ce905d4699da32c749821821a32feba85a8ba9a632465982768304d50c119617f274608b5354ed06996a1925d4c13a55d5dc2d411a5a99619621c6398275ab205f4f9395651fa2ae0ab9ca4b9d218725c754b09690c10bf3955d55cfd3ac0972ae7e82d49746d7d0972ae1852d24ba36b29ea19630a2fa61472ad27e855c659ca2d256cfd5941caab8c7076aae6582fc4b9ca7482fa7292e1875946cc629cab2baa5c45945f4e52eaaeaae0b51926098e7e9d61853f434c72a362ae1fa2fa698e546d693d5810b52ae3ac1aa4b8c11d68680e546cf55f4baad2055d7d2fce51aa0b492e698cd15b2d218b5a4973951b182b287685d4ed30423632ce55a42ae324cb3ad5d4240811daba86155d5fc59430a684ed1caaea364b86151b075afeaeb0e0beb4a6147585f46a9d23ad5d5fc16a35476aba5a51b31d631572fe18e7481aa69d855fcab855c878c730431d850439967582d4c756d753b40ed21d750c712e5fc709aa16a05d4c0afe69d8517556cb50eb334c73a50d0b4b3a264ba82255b354f55654b)))))
(br 135
(br 166
(br 187
(k 8 16 0x3ecbb0ed1c231a36aba8baa72438976ada718932d670cd12e1422cc6297555c60c728c192e658b70f10c499158c6694b3b475982e0860573076a42b096d6acba852cbab567d8564c8b7e5d416e438b0b56498598628694c8ab25996e999ca196076b1ad590eb3b4e0ce1ca25ccb2ac166d386acb382dcb3335a73b47098ee38575830635b32ea695830c1962334102708d6df9ab19c68c58cba96204d975644ed3466686a869cb319626ce505d9362840fe4892a76ab20629c2394b112a0d18ae6599ac185d4ed44cb70254ed3546ac3525d4b360c4d9ca4b8ac9350649661e4122ae8b72724a858cba966669da0d516e509c263afe03054b5fcc70314b72aed997f072aae2ddd324c574ba868d6918a1755a57f2dc5ec4e97532d830708c104698a6696e0ae2dd572ecef)
(br 172
(k 9 14 0x17f2f237c758e50d59be1332ccd53b43b41ca644bc9d360c8f169302634ba8ed5fc5a4ba97b0a12ea5e5833bc2c65ec932661be3849516626ce51aa2ba226c69dabf85749c9c23e2728b59632f67691e2665d45d4ae97b394ef69c19a4a8d506a96630a4d9be12a181644b31367282ea305832f66a8cd1ca778d99ab2fe181674634c0b22c184d8288a119259b7e76b8e5b80f16acd51c25a5df05e46b2841aa3346b1666f81acd519a5d4ef1392d27081ac6696676afe08f1de5d4166bc9912da479e23bcd51c2ef8b18b19265d45d8c08d51795d5ab5fda70ce96e0b72cc5fc2ba6fd7f2ccf10c197b304ba9de6a82fe509aa70867459a661360cd26c6a96619a30410c599aa508d66fb8e638354ed06686acc196672a4a32d690b58ed355390df1c21666a86a95e34c2cc659caaeace0b497f1cacd8c897b17517521d9b74c9305b96632c3b4b18c88ed3946991e0b1afe1d6bd91e35b7e19a34c708d52ed57)
(k 9 18 0x34e37c61c728d304a8e5335910efb56314728449a961c3144ab8ec196e26a047af27e92a638126479ca61ca5aae1ca0a137d871bf17530e5d85d57f11ed584997321cd28c52ea394c89a92c2334bcbbe61c4346297333a645c760cb70e52965d5573ac24c5fd830e62fe0b319abf9da3840baafe59859859afe868d66f98e0694c68b352c9eafedf87088f0d2b425d57f17f24dab18d2425fc9e80cd644b30e518a47ba649823d916acb7072b562fe4992ed386384f41ca5996ee992603848f435cb0e571d8361c13d2ead18bd9a3644f397f24c1a3634bfa7adfaaeb186f8e508f1750509825d4df1c2bf82ed750c12ea99b4e2ea142608628b333413ac697b3025d42eabdb4e6f8e171cb717f2ea3365fc5dbce19f23cd3847976e980e53b5cf342ae96931ac1ace346644bc86fd7b05db1a644dfb464797f0bf8629c2e78479a65d45fc3149316672b5208f34cba85ecbf92672b02aba260758d31c21e21667696b3548f0ba93d24cef69c23cc18509d66f8b19392ea4b834d2106698234c16666b56b483bd831f66ac44d7f5d40ed485630779762fed5aead383e4d19aa37c34660d6913658cba8b33343ed3d0649da3342c6c29890cd1bec198a90b8e16933490824c999da598b48668c55d4335213ad872dc0d59e23ecd51be478ef1810c0b82b185fd795d4070b56dbafe1c737c9f1ab68d6933437c7d8d2975272d383b4d561d3d0c29da2f46686faca1be52a42638334898478768e158c10eea9c166c25da374c93037c75ac668c8f1631a63fb7e2e661cb58314eb68cbb55c1be638768bb2d619a1da37d7930ed5aea17935433a628d52ca37c3b46fb721c237cc761c0df3b5ab5d5390e11ab37c3566fb722fe3841acdf31d6959d6d)))
(br 158
(k 9 19 0x176c591e1993b46f942346ba8bf832e868fb68d7517d18d2ea5098b55d631830d633234aba9da1aa788479ca89862cbf97b18b37e358c6942ab85e8d512a9cab22ba55c1572ce358de2b29a8ab95922613eb69266a85288d13524a6095907e9572949299a14a4d412ecb96760c31cb38d66a9be27257466459cccaea1aa32ebaabab6829465d7537c2423c48b19a6aa261975d46f85b8bf98e7e86a97d37e5d55758ced03f89355c09765d751751752dcc3afe1751fc69cbd926abac619725c65cc58c58feaba267296609297f30e59cd39a1366499355d4b79e26a82ccba96f354ed07e9895bc1aa122768b52cd5d0cb8cb966e99675d4df063865d8b25c59b6232e1be3950d5fc10d1f6e398e16e25d975d563065aea16e12ecb825d5d5fcc38c39975d4df44c37e6a8674789aaae816a6a9a5575255658516119a242335750ba92e0feab9ca316354282598fb5d42cacbaaeb18584ba99a1423349c9aa2420a134e608cd5d41bed2a7276ada7c86685fc3549292ecb9871a33163162cd9755ce50ab8b919abe8b71c70c730ebf957294df0812fa3462cc2cc93354354ab9de0609aa37860cb32dc3f459cd517f2ae59ccd294df5b435414a2dccd0508b32dcd537c0a537d971971972dec5aae72a262c60cd1826a86a9ca6f81826f9aa2953906a96e31c3541365b96718e669be1822c4675970d359ce5494304354df1e20cb9bf2cd7f037c5bb4a928c162ce555d595a41426f832dab17614a37c2945a8df2ea9cb2e4b818b254ba8b5584cd03347f0cd2ea2c49ab2e599be0b7b16b09ca5b860961065b36b6865cdf982b186085e8b55b472824cc158dc10cc8e55cc2949a8e56cd9d0b70d1ade2ecc119737d8b55ceb)
(br 160
(k 8 14 0xc39972ceb48595612727585e57505baea7582f276aea7c83357516562d6958c5a419ab48b596116161ce1434ba8ba9da8989281aa294df5a4fd1392ba768c282b4df5a47c83e4fb1720ed2d47db0a17a355695d4870c2aba1beb497544c2c61beba96619d354ba8639671632ea6fa4ab48f93356d0728973547e85d4395a105998e1f24389f2ce2e45990e27c6712e769aa1ca1da394b312e7e8b39751672ea768ef1ca0439aa768ba9de394cd495a708114a1ca294c489f19c6483947925ccb07299a2ba6149296d0b3335830ce8b31f676aea1753b5131831621ca494cd226cb83347eade0b499a928669fac18668e55d4ef2dd77)
(br 164
(k 7 9 0x1590b75dc1325b9d6ab865d132b2614df11316e5dd6518233461521584314bfaae2b2334909be1d63945687298517f3acdf574ed0c10cb18ea58605855ac6acc385dd9d395610c09773946086fce531a08d2fe1667298276ab2aba6a14a0df58c728e152cfd)
(k 9 18 0x1f21ca7585bce519758c182d0adaba811a6a9e23221e4e50df39a13e5ec5fcc58d6769821a53227285998b18b3941426a9c21ca7785d9bf5fd5d0b318210e254598ef1bf1acd53b5770ae91e1da32eae9bf2cceb56448404e8f25d4df1e26a837c2ae359da9a8ce8df1ad0c58f29a8bd3b5253042ba6a81a56a4baaba6a81acd1494494c13bc0638ba90e929826883585b9de0872345b9666a9da3857708b1a504892a21cbd06ad6d354df49434d0d5a43846f82ea479a21666f9da1753450d3ad594e42ea869350c758c5e433a6f8e518e55d3515718e175674669be0bf98e358fb181284689da12e21ce5495590cb97518b55d5d1a70c75fd630354574df1cacb92e0d53b42e41253357f1aa359be63833a4695d354668499ca3c42fe9293509737c65cd53b557564b300c12eaac97f37d330575253125d45745d525274b1242ac8bf8434bc9723157544cdf0ae9be3125d5630274c890d26c65a4aac9cacb92e0ae8ed4cc2ba6fb2e89ace0254ed5fd5918d04eb06cc84eaea17f71ccbac66f8e131d850df0ba9be12665cbaace09765cb783124bb2eaeaae7282fe0fd5fdc732e6f98eb18928674aea4a434df10d0ba9631826fa4a638674d5062cef30432cc89ca92aaeac8668af0bc98b55c624ababa72831cd52c286816221ce518e58d813f4e15a432259cabb6618937cb09575f4768ba93917d55d353e40ed37c1be868ed4e5970c58c14d41264788719672aae758728b3a723f40c090e729754941aac2aba1914946ad7d2ea9c83ecd50ac95d2ea768e131c159395251fa3549765c3f49293959da706a8e50e5494670599aa1392ba6a84d99a778494c100e235ab255893354669da15d26a6a9c263815960ccb8930f632e4da4a728fd1d64bafe05d4e51fa3c92e17524a668928a262469c3325d5d765cd593e25c6732c3946081694958b71c77ade6fd575dd4b)))))
(br 155
(br 111
(br 137
(k 8 13 0x630d6524ed5749a833ebab060673b49aade9e82e4bfab239411a27d9d284d508d3955d26a4340d6ab97b2ea60d3d1591ca72afa5ed572ea9e90d26a072aaec69cf26aae966d081822d56f32e0dfb86ac97b5fc336cbaeaae8468ae8b54f460c65cb9060da93b53d5d4b0a422ea3d41da69cc1aeaaca66c285f44489716a17d1aa2b58b366b29ca052b2e62d7d2ea7a83547ab125d54117d0bf9aaae86a85c8b5142346c1aea86ab20e512e3057d04b8b5624ba94a32e32ebf9616cc6845a8b705b8a565cb7aae5fd8b06e4d1adeabab29ead209d17f24434c166e199f3947f17f17968d576fc342634629521aa60868d9f5d468c3464d8c525c46959395830bf9795743146a8468b7334315692bc0a1634a518d2d26a9820aeb525ed7f2d2ba82950d10d224bd8be98334263460d59234e54cd4d)
(br 132
(k 8 16 0x2c56f5749a8ba8d62422ba92859c86afa30650aea0d6285354f41aaae8baa7a1255649a860cbda6a5d53d1ada10ba867d2558c5fc18a5f45099f25d97575590ba95233e60ce50b3aea6947294a0d603a9da358a569458c6256f5f4c14f58517521a19d13e5f4316668294b16359149465d7509282b4ce91272b3eaeaae0d55746142857543434a3d8c10b11fc729972dece91a0c517e6aaba3165fc316ceb2265cb7983334142628c196f2fc5d4cd435255642344b8ad0569823d42c4e51bc1ca089234cd49460ab221a4947a8e52dc304494cd0bf15a55cba9ca52a7ab482fe8693d26a5f826a588868f5285591351ea9e8d618a0b914a1ea5892e1625091ecb83127a91a04f48f3d5572ea5086289a84698a7697eb79d61752c20929623957d0a1312674ed5bc3045d424ab4b4252859d752de7693567d3d0c097d13d33a5f569494394435695d55901cac0ab2ce8394ed21aba81dacfaea5653d4e55b)
(br 144
(k 6 10 0xc48305893b466a7ac58609392ea6141821422957918aba9da2fa172285a316acb98305c9aa0c92e4c516aadaea86ab22fa16a9e89ea722d227a26cbe9a6ab8346509674f4c09595d4f5)
(k 9 14 0x29a3ad5d3021692c45d45b99a7a8be9352ba2ba5f8ba95d3356305a59d16aba8675574d45a54d05d58518272862a9aaeab217e19ab48be9910c1302748bf19a5d465d6955cc28c68635351da5f5b10e52e2575a90be9ca29429476aeac28be831a1722c5b16a57d3940b36a57d4e4f90e516a1ca5c816ac6b065b875d9719f382c194ab4a7a1834e455c9996f3945bc5753333a9c9812ba748ae9812eac193330231c9d1acc1076aea2eab18274274c930431c5a88f27450962cb85c82e4b117ecda66aeb0a0e5182c0830a60b029983544e98234c729335754d0768b90bf39575076aea0e5675814e55b15b2de67c368a697d1a30d56855d7842e266aea06d4b53553d1a53065d4cd58cb916e3145a8dc96f2cc644c199f26c3465a8b909b3462d4c52fc62ccbb4a5d4ceb7268ccd0ceaba534c886d19a0cb95b674aea721025b91a589cab4ab21592d45653916916a548548b184f5635a44e8b495b2b2ba96a0f929a4d8a69752d24782e56959ce52c414a56cb513d1620b15f4b52b2b485f4a69361f4a69812d25d4b109d16aac91e05a91e2e56959ce505642d4ba94a9ead218159cceab69c8f21420696d4d299d0892dcbaad218134c9985bad2a699a7aa4a0b30cd5a58b0274508b56655d27265c5756f0baa9ac09d62d23ac748cd0be8a531c9a869569594342644b497213a305a919aba8322285751bf5f5a12d29ca7ab180da5f47298d2945a8c097556d390b51ca5355d0c2afe4946a96f0b31d656cb51753462d23adbf0d1aeaada722ea18529a495bf574ad862a724e8d61ca1cab4859859afe13a3954d0bf98a2d4eb5742c6395691d69c8535390b533224a5d4e5346b4b062d2b797e2ea5bc31465d750a52ea92ad256ccd5650d))))
(br 91
(br 171
(k 8 13 0x6694d065ce51d6335635d46347a8cd18d394395a115d5a45d54d564394534cd0e50b534d3d2ea0bb3a4728698b50d197665ce55a40d34f45f8fe7cac616f39446b025d43a55d27a2ea5fced30433468ccb8cb96a166c89ca1a3316608e53bd690b49a62ba5a4c1068c91644e5535594941aaae97d076a7a2ea7aac6605210cd0cd3b40bf494ef1aa12e72816ac5ade25c3f9eab483143955d18b18a9aab20e53b575047ade24c50a7a75a1206997533462a9a2d216934c5aa7a0a157411e669a6a69c20d30d32eab49761fcf506aaba5d42ea050b3aae93d354c16841a5182bfaba19a2a5755344f434ccd1822d4f93b513)
(k 9 18 0x1dabb835e76ac69e8ce8ad93316a242d1b0a2660b539476b8668d830fb2746698d18e3ecb493e1f65a8e534e12e3950d65d59016aba9695649eac60ce25c498709a72265daba4cd7f05d57757417f2eabb8489d63055d43416a9ea427480c918a2d521564ed26a16f2d2849594f561060cb7aee668335751ca1227c96958c2d426a574e918d39416a244e56140d38febe9ca7c83065a8bb0bf1663f9cab4ac617b2d27782c6c292e72a129e81da63812e7296a3b58558c1a12cc609ca0bb92e7296a0488c13a57730a63aba08d34cba8b50ae99d17533a32e3fa1ae18c8860b3ab79ca1bf18ece9deb48b49850bbaba74860d691832d259865cd3aba609ca0c11caba9da99ab29280fb564ed5d4b283b462b2eae87a8b49aa9e85747aaee4f411a4f4e53ad0905f4c08b53e4b4ac605aad23e4953d45ec6758156c4cc638729331da1753b44e98ebb8cb98156c0b51f45746291a728ef5a55949418d2eabb95b0cc922749690254cb9a314a3f9835a4e55640b91fc748c52f6729d686a7208691a729130d18c91a6708ed0bf395cf11312218e0e144d7b79c759261c35647597b0cd17b3b470a265d868cc59ca1131cac59761ea384434e518ec18898c10b39ea698e52eabdad23025a4ba8e50ad9ca75a720bf3061d23b4cd2eabb8bb9811915a5591890c6982334ba9da385134cd4d))
(br 119
(k 8 13 0x1a63954d67c2bac29754cd5949427a584c14241aaba9614842b29097b3024cc3043052529a395735dc890bb30475aba56c4e46a95b1753a5210d509c975564c10a127aad84ccc11a65d54d0c113d4e4a69d6478748d51ca2b62fac48ada4247856c6d0cd48453466a663b8f6cf89e9252ba1ea3552112529a604baa6633b4e27a19a5d49ea4a4d43b49a8e518b3025d472a4a4f55910913d0d34946a8928c131a3559f65c485650284ad24a8489298d2ea3225d4d5565a30304e55740a519a608729aaaca4ac5ad21ea095394669823a4eb0cf97634c162668c59793042ece55642ed1953557)
(br 99
(k 8 14 0x13d1ea09d6145655b3b4424708eb58456c2ea869d6748ac870b02a68294f119a3b44e8e90f50cd3c4d14945349086a9355e47d8e92ea5349e8e11ea3ecd51d6093192869d23583847d9aa2425d4e959c5d4c0859c588cd424b18e950434666c1d6ba98567d091851d20ed61525272b1a7a534272ad9630a6b7e2eaadb465bc4e4c0856dd367cb7b36ac91ee786a8aea9a1aa342748748ae9c2a6874817d65d753a46aa72aca1a07a8ed6bc74ac66041813429c9d2aca4a0634ceaba5d4d50e14e492ab284afe1973b47489e8ed42427a6a92504da1217926d59172125564b33b458ce91c23d5a108f10909eb2e2ed633544f44f4588cd14a9285d50913d58cd53c4354e15a42eaac869b02a68305093ad57)
(k 9 15 0x1250acb9ea68758395771f23ac7f4e5bf1591594e55b12526a3444f45ed4d1350aca26a68c26a84e467d754955956c575592c62ea849aac28ae8baab24e54d3b47c8998b48acaea0bda6689a9a6a85d5094e42faad9631332d218325cce9693144687f2cc955652539414a7690d0b12b64cce53ac2ba4e4baa9a58cad82de72a1a759d24789289c97b2c6768b19d22c61631225a4d51d6338394b18b53a4b485dce51d25a439474ac6928758ed0ad11e72a723fb7e2b21aa15919c24a355596dce55a424a3a49713d0d524ac689ead233ac6c182d2684e50768ce6aa2660475a66bf823427a4e9e26a8e90c097f2de928ae8b79aa899633941aa9e8635b32c6605250ac96349462c0feb294a2de598c52b42b2294b2ade6a9cab48604e91e2112729750999ca34c3c4729aa89a9a1a32de728729aa07f6fd633e475aae1aa4f4c48e90f5484384bd89c94d7047d84f4d51d2535af13d266d98d614d3945ec5bc7735439429abdb425bce944c1aa3a5752725345349c8e91ac4f444da11d2c4835474a7a90b3e0849ca9c8f524a316a6899b6613967d0d56c7a95d05a98256cc28eb4f41c2ae9335349309c9255044949ca7a1134cd4d2942c6928698e1534ada6a0ad8eb5bc5852166c272b19b314d74c3aca6a66266adb3e2ba4e49083022455d53490ba65bd8b5644d4212564a53947a9611591d674818229465c52ad2b183c4d1040b6672a129e95b03456909d614e5565250e9b3e5ec7583ad9f3161c2565835a40a544ce51ea3ad33535e323c424c58c59631d62c6acbae18b5a5130ae92529ac597b0e924ab19260645251c2ac8728e10899096cc708c9344acb86b486445a45a5af4f52558d830759251255a55901a2acad26a8e970c0e51d63a5d74341ca3a5594956365c3846682d239591306634668bf6cccdaee1a13a45f45a4ae98d6cce544d335fcaf)))))
(br 111
(br 171
(br 153
(k 6 10 0x3f4b69351132742fe6354d44cb69aa2da5fd350bc97d2d2aca4a608495592fe3d4b483b5a12d2898b68eb35e5fd3516d2d2644bfa9aba85651917517f57467c18ad9afe5e54d44ce5)
(k 9 16 0x16d2fca593d26a27a4d48c9ca58c34c42469a962cc1665f8599af2d53d5a42fc8c86288f1651ea449a60ac9665f85ecbf44ce553458c2d5211812da58d190e911e699f22964d4b18899094f45fc4645fb0e58c2da699190c91662964f4a12326a8bc93d17f564b6a4a60b422b2322595090c11ea2122d47a8de5ac2d46aab29e858cc396a34c5fa72b48b685f8449594656304957f5642fe6a8ac96d4949a99218d4946a935464c104494230e3b8899636bcd35344f46bcd31991a65fd6d0b5232b19f211e16abf89a93d1ea849d635b7e1aa26a8c83f466a324f4eb15931658c728b309734db33ce70cc59db092975284a505a9ca4948105c8c534cba8929752845aab224a64a9604b8b13949096a34d395a45f41a6c5a7a272b69750d317552d2514b09d4d5193e45648992103057d2d6d7844ca10f5226be959159495691591f21f2b59a69e8394528d9ac6b481eac39595a5210f90acad23e48734d390b521205085c91eba90e2c5194d472c35e68425c684be93523cd3b96c084f5a10be91e758f962df30eb33e5a45755968c4d4604575792fad0826a5d51923c439d61362ca4584d90e0c922c0fa3f4cb25c598a115c2baac892975212408a523d6912526a24abe93d2ea7cb66a588626a316332394a52c62eab595916e11e2b45b9a62cc5d42b27ab3211e314648a54254b025ce549469a72b483d4d30b916d2d525072a6a8c9f23fb2e1da294be8c58b68b730472ad23ac2b218b2b2899ca1ca84ad23acbf16b03b9622dcc117d3e4d30c9076aea394564494a12cda10c58c95941092845a98b2953d03959d2faac8ce97d1c52fa72a1292ad20ed3d4f90f53ad4b13d14a3940e5574b697e305a11f23ad490c09751756856d1915643ad094d56f))
(br 179
(br 166
(k 8 17 0x668fd15d324a59420672849d14b304d78bd8b482757b564bf070b16a588c98e5988c8b49752727a8c91751250de18a494810c50f664ad21a617e7697d4e56d062a3232462cbd97d4946a8c7574c69392425089297e2ba4848c966acb560b30d0af618a5f4c682c59d31a8c9a124463ab20c54647298d44d5d0bf4e444c31d6d2b20e544c18aae8589caac8608d518a3f56d7c4c4ad20c5564d4861cc75b52160c05f96e629255749c8d31392ba15d272628f52342b2628f55a51b07698d2fce50c51662dc2a45286991962cf50668698a53956927209d324bc9b53ca2c42fc668d31922fa4ea4a16931a12ebe97e72abaac83b4bf179282325750568b31ac908314b134d695b5ab1fc5d49c8548c70a11920ed19a315a90d594ac8b0e90848463b0e24231d754e56d0d8aea2fa5ecbaa428984e57b5655b)
(k 9 16 0x10d1da1663e58b0beb0e30ac58ba870cd9b2e6ac3e4598a562c2959f5f5693d42ea1b362ce1825cb53b55d0e1afa3256565c5d4366bd82d585342e1aba1ea6cd694cc614be869ce1afa3256556d1302bad08d6929752ca0a54947a8e1b4267cc898b4947a8d69297d2ea2fc6486497d4959d2ea508a510d1ea4bb562ea31692b2eb48ae8be8c95a5850ce9895f4ba83526c4e1b02beacaada121753d456434c5a8b7069b4217d34c6cd7567c5f45ab56b68698b5565255a40a116a16ab4a4aac8305a10c6b56b4adaae8ba8baab614ab48b4b161753d4b282b65d4ad3b4669652fc5d4031dc33c6b5b52baab65a4b55b52107aab625c3047a8de24a5d4c294a2ea76856d750a51752caad99a17d56c14a2c4c48b91fc5bad27297e1590e525d690be8a15d42b5252ca608608f50ba97b624ed2d65655b34d094f41428482ba4f4792fcb3027a5d54b2945b9ea0d69825a8b7054b5665c9094ab68868d50a51622e4e50ae9aa3d45752527a0e56e4c68c7434b50608ae92e469a6acad22da2fc1da7aa967c8d08ce9650a50cca426285b9aa372768314b71aa175644ed2b56d09e8ed494b6ab25f87689297560411225c6096e0ad2447e9dab695934c0644873b57527a594f52b232e69c2845f83f52121a52b8a1912245c98e21c2cdb93d49e8d517519f34ee2846b7286ad6564704604bab722ead381dc4bb9e2eadc8c727acc9dab696aada720c2aba1c51da6acc3ab69c8c4856ccb9a65d4c18d086687e8cd62c5ab8ad5a4ab4ada2da0e516a3340795b49e96a52ad20b694ab49a12b61f233aadb3e9ca4a7a8ae8d5016a5ca6676816a7692eaeb0a56c4347aad28985d4aeb2e60c61427a5b5ab08965d750528ad142d0b12b48c289cada5955b42541))
(br 99
(k 9 16 0x24a5347913a46c0d517f4d46b4345bc10d5f56935e6149a8d692ac624a1ea4957d0cd1823d4a517f16332e928e14d5810b4890a9a6a83355b2427a9350bf98557452846cbab422cc20452ab6669390c106b5fc4d4b9275251750d50cd5fcc2ac62750d56417f2d2c09ea0c19663583054d2ea19ab488685986b1a1305bf5fdc704946b304ba89d3bc1824349b166cbab201fd0d76c3db2e60cb7830a334b4b2e3f9361421424885fdc760c5fcb7a4a35ac6558598c1a9a29a9e8669255a416d02c93a5c9da354870f52c47492e29a1973550d1751aab68f51692721ab32eb496f5b45a5634940cd5b49e9ea84942a08162b786b16e9e94919716d70486849486ac609299a528b75b5410295252365d4f5052a4a43410d71d7f5f56317f21aaca962ea17165c5b97d06694a86ac61d3382beada1aa495594f5691210a51da2fe86a6ab7b8e61c24a9a8ed65d631c216171c2cd3312521a4eab2a59410cb8e3afe1352e5750508a571cac89a95965d2558c708b59255b53d6140e91c43a435a6a47826a3a9d2334b33ac24ad7979086afa3b449539292c08b482ccb59c14853d2664d410d21d751c50c11eab58e09da908b14e56d0a5aea3d49a93d0c093a4e41ad1b5394f52507599713a24a275395d50d5655b2d42da9081ac5fc2bacba4ac285fd0d5a5631d6185185574b4a4a05093a4855b2d286ab2a58b485a5255b41366697514284a821aa3344e8a50c8a1a3345296d2b41829a8d524a204448870929825d4ef0529822c67e8cd16d14a908ee508ba8568d514a608ba85fd2521aae93a2d246ccd16d30e90936a69920cd3d47e95d0f519a3f4aea8212526a26aae8d08c93f56319a19212527456a6a335810b519a61431a6749d4d42ea4ea4a5755952c2d27e8cd17f30a5a45fc2a5916ac0cd71dc10ba8fd19adbb5ec1ac60d55a4b1ada0bf9924e85d4b49826a85fd5d3355953519)
(br 91
(br 160
(k 8 12 0x16a335690ae96926c12250966708b79d60b4b8e928a686a8b52fc66a361b72fcc5b224f4749252ba59b16e385a4b365c570bf32e3f82ea929f23ad6f58c2845c8971d61ea5882cd694f40f2574b333425c7c96906ab162945903f45ab065bd252842d22447ea4a5990d2fd6d0970bf1423343342944b97e86ad217e75a122ea2d41aa25d851835355d2b621a2cc3347a90d1421aa29466b2e2b87f183175312cbada0a51ea3345ab2e60d8b5a42eac19b71992eacb9a74cd13)
(k 9 16 0x26ccba42434b517e18222426a3e4588868b1484a118a1624341eac399721a909365a8928ed0a51124d47c95a5fada15b224162508488a156c314c590d16d26a2ea6050d56c9b2d44cc4e8c58ea0b51d45282cd250e54348d5a43142950d16a7584959d0b53b44eab65fab21ca07eafe17ec4b06b18304b50b5355130608b30c2ab2304e557419a5a9ea8d830a2d56d3b45b4fd0c296d2d4f5485490ae96915b434a107b058a42adada0b7b5e508609d2b18b18295632d2b795b2422b65a50d26c62c34e9094289821a3a57b169316d584257b2c62c60890e2528653ac7cb56d38fe1362f61d6b18b196d61c5760c316848b30cd2122da564a5166b48f90549da13a868b29753345a9d6b78b48668a516a9082852144d5b2fc0a11d2448c11dc142b48b190961c61c9716d13a334f92fcd34f42d218a909de1122da565ab1823b9631810315a7605332d24849b0c1ada22475b0e0b49aa434c10d524a668fd0c28ea09b1e4c5485ad09098a19a56890936b281211623f55b284568ee6981667eac6033aac9895fc911fa61d830c50c51fa334b31fd5d05897519a634ac83356309146c494c116d5d5c716d61d830feb4a320ac8eb2747298708b1cab48aca7213622d1b04893625d8b16934a634c48b48971cae98b49635fcd18c5aba488434913947e8488fd1d64e84e8a91cac49a371c0e5645632da68d8715d83059ac618a8d83acb1af6db858d7b072ab28db4e2da31a5a5593160869ca3998b5ec0b362d5946c62cba862d5d272485590c5b02b696369c58c58c736ddab1fc18124419a315595ed1b03156d2b2ba871d7b6041da3343b4a518ab6b0e90ab62ba484234bf85755921ad593a15256421abf93a2fe3caea395332fd4d))
(br 195
(br 59
(k 9 15 0x4356f050a6a5d50915d21ab1a9614a354ba85d5092c669a7a2964844f4e51ea4d58d2ea485a910d16f2fca091958c1211faa597e465812cc2425982fcb34f41fa4854b16a3241fa484a10e924252cb52cc3f4908528c91751fa9aa962ba425411632125b53d10d9716d16352c9e868d3d292604b696329458c302e5a96504b35bd850cd1aa58cb6871ccead64489716321214ab697e38243458d6b0c4ada5ac8685d5832de89963294b50bab2e5842d65d5972c2848ba8baa123d4c2b3e18d4f5631c55b5415a41eac089aac617d19ab28594ba8ed2d4f552c2eab68f55049e82946996b5b45e54b484f90615632da2cc5b4b18b346490843474c59a424d56d1ead58d60b497b19a6359158c464f50868da2d217e9c9a52456d242c1a9a1ca296ba831258458ba69ea420d8afa9a9392820a51424885d4a14853d4247e80a11b54d46c4f52103a6ba9612d6908d08cd2d6b4a7a4d5131750ba8f51ca4d4b59a62fc5d4cd17526a614a14f50967c1925f50d0c9594a4814b3b4d317e8d9215341da7a94d2ca3f486a72c082943127e9752c276a4270414ab48fd5042440a13b4bf19231486a42a69350b517e21a3f56b03c9a50751f25aa423f4ed0b54d5395b55b)
(k 9 13 0x19a3d4384668d54341ea35466ad69e8698c90d54843b49a8b1a964f452c9ab2ec2866ad26083d4a11351eae38bf02fcb4a1a3d46d1fa2ca90b06a6812123ca69ea40847817e9eada909da4d4f90ba96a4f44f5211214247e8674a12f22ea26a2853d4259f064aca52435abaa721a63945f8c9535810435211faa693506fc891f2769354e44d4e0a7ab6ab605a95229a409420b52849a82d4f519a4d51923c175324cd26a17d26a589ea7784349eaea192335650bea1a5a8869094d4bf3ac24216a4253d0529623a54107e94a4d47587a9f2a58a093d2420ed58c2049a8ed3d54b2cc4849a848921614b4a262420872424d4b53e40e9226bf89e9355d4b516d27a7eb0a1ea4347e83125a94a9ead221b2e2da2da908a093d44c2d28d93617b534c52c47485b5211d2599130bc5a49e8142a0ad20e51da8d9f24d83d4b11494849e93522659b2e0a12c43ac7e94d5f49a9628c93d1d21692d52116944c8f18129a5b4534be95d2da8d8b4a2618a8497ec185ed4b09ea96ba8624baa7a9089a93d4244842c29e97526a898eb17509b1722fc50a7a84b3e0ed21a5f4382beaca5354b14d52414a7aa72c0890816abe85085a96676a429e9410d4b4a1212fc2d47e9dae2a724d56d56c97))
(br 203
(br 67
(k 8 14 0x10d56c0c16845d56952c5aa4a3ac2fa5d449486ad221a5b55b2d5391410e519a16a3da7a04e5992ea509ea2ea5f4b696aad82d53d3056b09299a19d52ce506254b17d4e4e525c26c5a886852d7524a508b696a448ba96d17524aac8a5afa4bab62c614b594b69a12fa7a8634b497513a5f54b0b695a27541494f90a496a1fa3d54b3ac8116313d30416a6589b52c2e45a8a14f45745d54b50499b0a0a916a4cc9b3e4970b53ac56421250a821d223c5b49e9252ea3f4a134c2b26049c96d1394349b1750acaea86a965aab6768574d51fa2ba2b65a42b2b4a1a3ad750604cb69cfd1690c113aac8284974252552c5d48487e97516d17292ad22da4955b504c90adad60b1884b0a684c11f22b2ada9692807d305af30ab196d0b905c8a1226564b51594ccc12b62f27c8eb52d750c11d656c56c23c5655b434b54e535)
(k 9 16 0x928768a51ca2d25745a4c2ac692a7a15d4d43147a8d55d47e8b48b48ed3d51b19f2d23424e4cf8aea662bab4ab22723947e872b0a14ab49ea928314911251fc604ba97d56c294648a118ab48eb4254b0fd1251351692b6b69fa508ae8b2a12be884abaa58fd2b25b4564ad8fd4e4c510914b2827a8a5a6a4f42fa5654b28216aa593a5b49c86154b27216a2fa9c8c95a58b1641b4a10575592b69c98a9293627a0aea964e9394942365a9331fa5a58b2b23ac84a96be8728b51ea3f48107a858caca964e5252d43f5412944e4a59632121fa5ca6a4781fa4095926a8c966588574ed1af1351dac2a4a1896145749ca4acf872b1a31a5745a8684910c14cc5a85d55b4e52556414a4d4ba81d53558cb53ace9076829476ada5aa7a564998ad8ad8162ba98b5b4ae97d564b54e466411e6985a9396648d9ea1da2ba4f4b2b128495952d2117505296526aba9892d42ca8d97f15d2ca2fa3245a8ed14ababaa1ca434768a506055b3b47a9423485d53527a02b9224cca13b44ccbaa1ad08998ae96a6348d8159302e19b156cb50be9724f47f0ed09a9425f4b94cd752754b07295d5f4768a516a05a98131abe9ca8da921692ea7a82d575212634ed50513))
(k 8 12 0x2823a45b4ac97e28227abe9d63165ecba83b45297e2da64bd65d4c51ea394528b19811391caac96d2fd7d06493a2b22feb19ca92a9a14d5d49e8b19ca24a3b5393e5ab0ac9755ec56414a2d46a97e5f53d0fd1595349eaf6908728baa12092af6d290d7357d2d460aea1d6848a6a42ac99f52c5d4bc8b29752f267d091750bf3b56d13d10d0d51ca5f8b55fcc8ab29cab615d2eaa58a69213d4534bc9190d0aea4e5255641daba8baa1a5040a95d4ed1ea3154d44d33)))))))
(br 144
(k 8 11 0x6156d159354b28305570a55b4584eb3f42d67e8cb2ae16b56cd33d432c1693d57d0acb2eaeaaea58314ed0c5aba6a856d750d35b4f54e42d26bcf11a61852ea2dc529f6b68304d31f684a7a16e18209355cd3704316abad20ba9da344668ea18b3346894a2d634e669771a67e87b15aab8cb0cd2dcc55b416e648cb3162ee61ccd0bb83256d5d4c085a4c91f6c396e629d60a13165282dcc1614a12ea5a42d2abb166a8704a13163eced1571962dcc55654d)
(k 9 16 0xba8e556409d564e53ac1cac89755dc0f52c45d8aeab2aba922ea2da7a8394fd575410c91c25d4ac8cd17716d2b231c294b28b75dcc10dbada31c60d775d45b4c597f2d6c3ad22ca4d419a3456d2b2ba8334b2b0e564345752ed575341753555906a8fd5dc135354608fd5dc0c113ac68cd17b5d4d5564c75fc3f43f45d49a9421812b233575312cb90e658b29750e51752ca7e8cd3ac2baac96530426a759694cca6aaea5832cc199f5a417e72aae1792047685786ac6b2ea63afe55d4b1792ea2bc5d5695046ac5dc5bad22d2ab83ecc12d255d3d033e2ecd3605570cd31667c3066693d30433e4999b34d695356d06acba89d1caa59395dc1ca2ee6488914aa58324af1975ac334b7504157394578b59a62959f4f56902dccd5a4998ab9a60bb55c5b9caa69ea0d32965d418ece95d2665bcbdaaea582ae698c75753d0fb15718e69a72d098218e069864b16ce97d5bc304ba8e565d570479a63ed3d0d51ca18b55cd30cbb4a60a72b483045fa6619a2d257499982638093604b49362c4cd0c90d32ecc10bb0bca665f9caaba9a1ca16930255cc10ab8cb16e5f9caa68d58c72ea1225a4cb18b55d4b07297e9caeeaca4a0b75bc608a50728629925b8c13ac050a663ad9721c28419a5f5690bc92265aee929610c10ee1962b89a97d0bbafa5d4ad03359d2fab4a4a13a5e4649351da5f4c15bc1752fa9293530432e66c64a4ab4a66aba960a12ee65a821421752f476850aee6082f476aea17a18eba9651772b267d9d4d43b56d56c3947a9d69c831cc1060aae9286082d65ea4a304ad9a62ae32c5e8ad2b610e2749a9823acf123c2d2438c118e1ca274528c12dcfb4f509)))))))
(br 124
(br 131
(br 158
(br 110
(k 8 13 0x2c44f8ab13a13a4c8d516b0b1156cb825c9cb0e2b862454466b6243ade13a25c0aa3893e5d92a1b15bc909ab2fcb68f532a2452119a0bb19a2c63195a2425a49c9628789c8655216ac2424e8d919acc8528e22645689e0a52750f5449f0a50d514ab197e0f51aa909be3581ab2fc5d8a525c1bc8727418d13a48aa212e909aa14a3062ecf506697e93956b386693905f4a5204294d50529aab18ab484e909b8a52de5d4d909d14a5d455a720a55d434cd504e9aaca8354b7aea09d154ca8a55f52709d2ea654528d558c16b6357113a09d18f2d6699aaba83c89d1760bb25cd35f4f5484a1)
(br 135
(k 9 15 0x5f4508ab09d0c4936c58a15bc284b921c2fa4e86d0b3aea264b909a8b75ec9c85f4d2b16b298216e6691e2ea0fa6c4ca9a35f42eaa09956440e699123d7573c6c53504f8955a41bd7568c07110c5d86b23c64487634c107906f16e608284870b7142479a632212a2cd7d1424ea4209509f194b7334d5159059afa07ab1258ca15d4c103043c91e254ab18b2ce1363c85bc8717b2c25d48f2ad993349c9da0ed14a60d752725a421c4d48f5bc544c692e26c5f48f65c2a2be8be83c89d355ab1ac545830ce9b163cc4adec589c9210a93359504d9822a4544ba93a3342b45c8a11666aac61da4d4528d51830b7b4660c8f7046acc1ace09b17214a4798215a2a4529da1da2945699a199334b49aac5ada05a4c13d46a8cd62c079295511954e46696960c0d5335690c693527551272cb83549d02c48f156284f512a2f64e8b48a1354c118d2c266adeac9be035b7e09b5b59716331ac19ea09b27432ac6ab23345eade2ca19561047a4e5d423c508bb2dc3460a12dd8d086cb8508a50a13165bb062edb30b3035a4e1bc9f0c19971763892e14222c5996ec7858450b325a46542854163559354d9)
(k 9 14 0xacad217b3d53924e1be3a59916f0e149c6faa21212c65a4f51365a4479ea494d91da3a4484a89aa24216626c2f4528f523cd91da3a42427a84e8d931ab19bec192e04bad22fa90982037982b481bc529829c8bea426f8e10c12c618258c4e9ea0acac67a8a5494d928437c15648aa207097a54ad20b6ac65a4baa4a2c65a4ba9ea16363426d272a25d4d50b1969494ba86ad8d2c61c2b4975354a1365410ba829454adeab99a015aba8a523c1e44888935414abe9752d240a4e12229559334e9036a720a53352137c5345acac9616542742c2c397544cb18c38b093ab58b1ab25e84f8459631225b8a68b096f5acac92a16b5bd7533409d2ea5b46b09d2a25d58316ed981e56305a48f116ad84dade89b1e0c1aea8986555149c0b36358358d6b0b1b1a1a31e449cabb2258d990478b364551564d5364bf0c11591635342c25b899654d91690478de11e274b58b7895564bf364bd0559653a4cd0cd0cd176ab8668c12a24882f44e91e2da28206f23d912743224e96e5f8939632b2346b4825c5d16ec6975284d91912d25d4b597d2ca0fa594caa260bf62ccb8bb58d213541f450865ca1172438bb04789b68cc68bd2840e6c692a608a919a31a1ac5daae1b8634c119a09b30454ad21722de47aa23683b826d971764b82725645d102508b796e479b231e2dc65c23da30976457d05b8ab5a4b5858c5d5f432eca85ac5d67cb691ee081bcb58d6d784e8d51ab3a6594bdafab3816d204be936cb80de559be1575f4b591e3584943696b23cbb62d213d4d3)))
(br 154
(k 9 14 0x113021ca156474aae1a615955cc19be22619d2c27085f8b098760cdd49c5bc5bd7732e30428447849c5cada5fb22ab96ac083a55706e83a4b932a5b421cdd5bd270b7ac21b95856d55cb506aada1da34c64ab260aea316354be84e8d350437449ce90d3195375750674ba9953749d565570f51720f534c1af33abf98b27c4b9ba4e8748d311e60af60709562e5131da06e8ab3858b070b3a9397503759d5bc3846eb1624e1665e57f3545cab20ca86557d49c9f10e6e86c4bf96162c3759d09933a5349f11ebe98a70a264e863444d7d3d4568ac82e559354ed3050f0c1b160ab384274dd0ce93a5f8698dd3a5270bc8535791dac8843d9d504d5027c5f93a43d9d1d209f10e4e8ab47cdd5641c256826e644bd96f17ece843b164e9ba89922a881572fc43ada17f665593742822d5830a0a1e375593841c25b460ced43c1be768e911f3749116a07911e2d4e10b53758b2ac61c5fcd193a0c18b1274dd5b474818b43c5093a2a45ab0609396a479d270afa1be2b22d4659da302302628e90bf162b683149d0bb1e5593740be93a5b4c3b063a4b509f374e158539)
(br 146
(k 8 11 0xb68a13642942d2b69be5a863d6d34c3b5610be9a62fd5705f46d2ae7682f51b2c66c8ab96d04793a2b68d9612f4be9a6ac87a84ab06b195709504da36acad22b2698306aca3655c5648dac65f9b21aa09d306ca9ab3652153416a2845f9b23b46f85a49711e6f8bea42cb87aadeab8c1a9a1a213a34c304df4e434c6fa420b791e698df5a42de58d2756cbb89b14ac08756044799714a9c84b85dda5047936c897e5e8b4957534d9565370df0528b7ac66f96a02c2c78c95b4b52b26fad205f9672d2c7ada6f96a34413a688a90c692e489da9c85b5691632ea1a6b68bd5645a437cb497558c13ac1a4e0b497525cbd564951272ee0d558d950368b19912eed297aac84b8b58da9c9632de634655a527423cac96b08f2365acb0b4a5e8b79692ce5acd55b4bf36541)
(k 9 14 0x8f31236255cc4b160b1b4e6a867c4eb46c4ab236212e5b95716ab29ea2c223cb48b48c9043992c28ea1be08f3a4d32545dc5a56105f8c946c30e1e56d2b2b09b2628be85ec594bb2b669a260254e918a5d9a632a1022ddab2fa5a4bf1a909514227595325630c18ab97518b58cc92faca850b82316b4ab26a847d6d2b61b12d6e096118323e28595614352be95908dad26ada51596142743a4d30e913a2ec9b654950cd18527447c1024589b12e5fa3604eb066ad6d2b2b098a1952745d813ac5991204274c92d6b1816369cbd93aca969564d53754d046c9b9426c86b4b39751672eac78de30634a384e92ce5d57d0ab06cb0e8d94a13a2da38447cad8de8d93704a86f694baafa17f2749bab2a69ba32a3142756317d19f3743757b01ba4ab9aaca1eba8b511b0ab0b53752759426c564b3a1e2fc0b746cb096a65856443a1e6883324895616a8d8664a50bf16ad2975274dd5b4ed0dd09d1bab6951013a295675b4baab610e16d56ca6ace14290831450ab6ac9a604b8b53b45292a4841bc7690e6ea360ab1b2b38b535a4840e10f24e8c69a617f274dd2d2acada1a62ad4d62c3166f86ca9a56490a6e7aa721635440bf60d632ea17eb69b20a8b1e5ac9109536430659c2ed8363cb39130d52955124430e5d56909b2945b4698e11132ce93b1e5a8529132ea59cd9594dd06e963226b285495915943c1dc3081e4d549c5b8a91630309aa938a92e427489354308c90610ee11e10e8f8f22e49b08719232cb7152b696aba809d2fcb505f96ad2ada0479612d56d10f565750b52da1672d468a4eb2a72768674b5ad20b19aa5a56d0952c6a69b2067c9d2a2534b4b16b39594e40ac9aa8793a1be3745b85c8a12de6996a11226ca68a113a2da3756f365753d541))))
(br 143
(br 154
(br 116
(k 8 11 0x28255cac87d87297e325610bf15924e5a96a2fcab8c129a1952d4ed58430e5a8ab8c6b2a758c3a9e0c396a2853935655cc68fac896a15a5f9ca93afa47832c2d4dd25c439562ae2ae6484b84f9753753915731a12e2445bb562aec8aa21a505697ec69334e48a95e0ad2fce50ab85ad636347d1632b42ae5f47d15a7287095909763c2aebe9652b2438ab9492b2b1a7214a1121426eab2ba96a6a82ae21cb196a304ed0abac217e2ac64aa2be8768ad0b70bf14293ad65fc58d57634b9)
(k 9 15 0xb196e49c5bca8977584196b1a9a0b69aac382d56d1a349d6b2ee16a364354b0aee6582d4e509d364b74e405a9c20b9584e52dc394c155c316aba9a1ca1966ea722d616b61c5b55723c09d55c275391815356d2dc5445845f53929a72996072ad64e58d016e5ad995b4bea725bcb50be9ca1cab6aae6a97ec882dea496e49c2de8a893893a9ec0ac25fc196c38b72c6a682d6568634b0b0e2fa9391e11e0792bc8793a5b9c213a6e85f49d18b2eed2860b1a6a82da5a82d4b717349cc3afa708ed04e96a728439ba5883552705f4b531a365275acbb8db85a98d1b2c39961632d4274d92dcbf4e5830b785f9725a85f85a8c121ceb05b8cb2fcd90275572dc1815f4c8aae5350f16a16a25c5c85845ca4e2deb696e1612b4478b693a12e194b955c870c38872ae5dcad16129a2e65b4b28b6b22ab96e12e16a2b48716155ccb2fce50bb96a3641969c82aec095a4eafa18127465ade6e812e7289385050f5b4b716d2c6ab90e2da0adada9c96308f2ee5ad4f2d42c65dcb516d395570508b513a55d6d2c66c97e6aaea1572c229a05093a534c516a5f96e15623ca689d304d915724e161272b68878b50b51b2b088785aac29c93a316a696e708dd0ba97216a21c6082d595172abade0b518276ac265832c346635395fc9709c9755b5392a2304b1975346346dba9a17516121cb53b40b343c488b517e3083b4795fc9d2dc0d95d4b18baa9a0b51422fd990af1dd392dc332b184e8b53469cafebb8a885aaea0d92756106e8d625c0bf2745a9da5b8b697523c2ec5a86eb4616a76afe9c8d297506cb32634ba8c6aa23049f04e9c25b83329c951374af0b196a2446c97eb5a4e16d31a9c9152ea29a6c8b68ed0875d425cc5ac65a868db32d60d1b0a5dd272fedf8d29753b49d0c917f322a68c696d1da2e4873055735559))
(br 160
(k 9 15 0x6a9612dc6591b3345c85486583f9ca2a4b90cb11e46ccd53c13a6a91b0e50952a4b905b96b11e6a91b33527023cd11aa4e82ee4b8b732c1e4c29aa5a846c8703c9aa46d270bf1772d4b73355909c859c8f2ee5ac5b99a1a721cbb8974cc2dcd9354f505ba3612708d9aa32d772d413a6a8cb23666aea0b096a65817ec388d98721cba8b313a5a9aa9c804790e2dccd43d7506c8972ea2dcd54e4f50b78970ad166878f236421ca515a878d9172d0977355750b519a5a40ed21d7525c31ab59690d6b426ccb5b623425a5752fd1b0c79021725b84b9da18335a568a95bc76a1e668b48c89690db96eba91e16e30aba9696b4b597e52d610408b706592e7690e05bad2c78c58b73b461d6b2fd393956d0668c1860d8d2dd270c3a9e5b54b39439453cbb9d231e039843aee5b8938b723ccd43c1ba3b54f0ed49cb53542debb83b4c792e187386728ed21d4f32d750cb02fd6d16d3b4e5584634488c78b70c3ada7696a6aa7219a49c324af0b52da2944892e1ad14ab685d5b349c644c597732e29463c5f8b3172294bd1b12ea6e8a5ada4b8b68cd2dce5012a5d58d25ce519a0d53349c92203baee668baa9e12a335272d4ed46d65016e72b1e5ad69296043ada728768b72ee66833472aee9984b84b9023b4b58ba96e9c8244ed30e3254b167544d505a4bf2ea3b5870335752dc63cb58ed61d6d0364cd1daba9695dd1b15115e5a41ab1ca9c95169cb48c3a364386c9391da61cb491b25c544b762d4d)
(br 138
(k 9 13 0x1590abac229e2c246c871ad2fa4baa212e0d08c5b4abca36305575654b0b196e0bf5b49f19aab858c6499a5ba363ac2fc674b696e584b5846ca552ce505b99a25c5b4b1b0655c0d96856d52c2dc5bcabada0b72d58d564d505a9aa0b72fc5a846caf1952d460992568528b52b2324324872d609f16a5faae1aa2ee5656f2dccd3a5490b69b23842c65b4d51c2578b196d2fc2b28d8bf5dc30ea59c23a42d4ac93a2d4e135472b4e15e08115e5a9c23951b21c2da478478e913a2963a4d55fc39468a364b861ce11ca0ac91e7093a3660bf394708990e13a57d2b2b083155917d142708be95912e6445fada6aaae05aab2708d917e17d43c31a57846cb1ab2708d92d47d05f9573947495a05097d2da32a5f50f564e11572667293a5ba720b08e11aa58d6b04797e3a47a8e15f43664097f2364b8be8be9b317e3781c2c784885d93ed991e408c90e11928d90ec383249f06a92ebf83555906aab2438c912e8daee0bf21ebe8e10b497e1c287ac231a0fe7d8285693846ca360adaeaac86cada21e485633545f44cd611752c66a8b487f1b28daee10f17e3849d16d3025dcc18bf5846457d2b2d18c8a421215d44856360c25cbf35406f1425f9b28db6e022cd90d9564bb97edb846c4e86056d394bf23205fb22729f63f8302c89ca1b254472ac22da6aa1ed396e0a1384748588c5b12728728e10644d2995564644e52dd7d2742da4f8970e52fc21c5b4bf2dc648b68e15f42dd6b1751822755935464462cbf12e06ab16ac817ecdb025dd917c4296be86cab2c482fc649b2191464e127d1b55d4d)
(br 144
(k 8 12 0x12723cd52c223658432c324b68c096d25d1b2aeb2a960ba95a4e829e56d750cc9ab18425c5bb2ab696a658348529952b25a8c112732ab29aa9c9da05d4b5afa6a8654d53755116512e1aa05f477172b29aa4ba36a583561c4ada366e85b8dd35413a4791b16e13a0a509d25c7146cdd5b4b2a727a8324cd0b70cd32a76ac20568e911ec299a13a17e2bc2b58546cdd1d415a4e91b3244785697e1b22d6748ad2accd05dccd30213ac595a1772bd1b3749504789759cab830e748ee1964b9770af13a5bac202e9423b96d30aab9671925f8274bf2dc5ac63c9704e90225cbf37476a36628ac94f14f0b58b724466ac62eaac82dd630c953cac8eee08ac9872ee2c6564b70768c953cbe8b72c616e59d591ddab05f5770c29965ad870bf0bb3465baaeb1846d872ce32411b61c9763c7696b53c30a584b7173316ab967565953554d)
(br 156
(k 9 17 0xb68a50b50b696ad892e0c098b2557d1222d4529772bc15a378579222d4ab0939752c663c5a8de2ea2bc6a43a4e12d57d0c50bf49ca53542ae5b858831659d7d6041e4b4b2a568ca8a52f4bf0b731e384c08bd14a2965dc2c639977362d4855c8f6057d2d42944b9ba16e0cb2045b8b12ce5a84b9ba02c4b52ae2f4975f54b0cc96934ad68438d505696eadb1e16946c624b49a723c5b8a5aaebe81aa665272ce61d5b3ce55d6b2fd6d39411b2dc5f96a05690e7d8ab12e2fd7d0bf0bf2dc4d8f24e81e44e9632fc32c1e4bf2dc32c6655907752c9b2d4d504b8bf35413a5691b0bf354b537411e21c59cb72d40478b75f49d047b0e2b45b97758426cb58b7354b51d655cbf3942ee43d81177564394394b6b2218712e5dccb2d5610d114f2b6564b546c19563cb1a9e0bf92ecb8b705b93abbab2be89984ea1e34a63cb18b1baa5a9aaba85b58705f9aab180ba90e939aa17549d1b2d46eab611b0e532d6d0b698b25d6352c52d57594ed0ed0ed1aa4396b2b61c216e6a815762c8f2367096a3755908f23669cab8abab231625ced52c3741ad65c970b705bbb2308ac9a12eebfa1e374d503458d25c27c7696a2d60ed53cc392e6ea36ba81baadaea2b6b380ed3749746c2bcd552d653d417e374c51670bf16e6c9573942ce61c970ed23cb5956021c9d374950bf156057ace55c8f1b454852ce11a24e98a26655c2ae2ae7597e479cabe85a56716e1426c8971ea1912ce3f8356b4afa0b75b4ca98163cb597e7284384892e1671fc48afa17eb59ba12e1ca7d8dd3b51b0772ae0e159d8f0c6ace182abab214b18d5dcb38972449984ba1e09d52cac99155d7d0970d93ec5782d6b395e3645d89743c2d6564d92fc8104b8bf26ced0d90e555c7d8ba85084e90e1e55943cb73554d)
(k 7 10 0xb48b546cb597e0ab94a2b5a152c1aa728634a59caa4aca0d50438970872aeac995355755442d20973546eaeaaca967a855cd508dac6354ac8b76147a8d555ccd0bf8952dd572d6608dd1d6ba811e2acad16e668c15a413eac84b97555c0cd645632b26e813a23cad0c5aae6549f334eb5454d))))))
(br 135
(br 91
(br 71
(k 9 17 0x3354108b34672c4ea7a0b14d4a4ad626a2b25d54108b13a9eac21613023022faaca722da5d49c8cd0ed2dab0a822fa242b08b097d142bfa9adb8e585854d3ad87066a8239ed189c83559d4f57f49d830728d919a4f5611390c59ca5356169c18b3469e93555d6f1592ea2fa9cb2e17d4e4ba8365350d94f4365510585594d4a68b6a7a7297555c5b425c69b1a1572729e94d2c4242769151212a2a693d585a713d06693d585ab49c4f0aca921ab2ded398b4f4674768b5564698d92ea9a9210cd0cd3640cc966b6aca728f54f557058ab25854d7cc5446c8ed1a6898fe14d27255cd3afa62c1ec226abb1668dd300cd1cac68728cd2c58b3469e84f58b4d557070afa9c862cb6a720a112ec69a34f44f4aca6a6ab2e0b10cbb3a584baab29a9211612eaa0869d5715762cd1a7ab784e84e833a4e96d3d5594e44d444cac98b1ea4e872ada33541065d7535461d610939aa9ca7a2c21137c4909a33543ad875358315c26a4f5570ac9c24f53902c53527aabade53429a6089e94d3345a84e40f2a6936e589c92e768a69d6062a2aa68aca7270afa16a15a3146685a4cd2b28a9c218a6c827a3299a2d4ed5841ea2547b1390ad1ea2753d2322ea5654d15924e3db9627a3d497354bb0c119a27a4d4d906ca6a0bd9cab08ce859afe4e42742889733ab09aa9ea4e1aa5344545aac213a5353504ea6a17d69cc1a7a2c25f4c4a9a7289e8cd29a2ea53465d35272584d50b3394ed56533)
(k 9 14 0x9e85d472a7a4d5570654eb61c4d43953d5bc9989e8e516639ac21c213d36eb09575bcc18394769669993a2da564c38ac8b08b6aeaa08aca7ab78255592ec999aa13555c26a3958b27ab089eaea0b35d411659aae0e527ac58b35849d1751594d42744388b4f4d50eb0a8b2a4e47d9c20873ecd52ec27aba8166c2ab24f431a142ba969535133543b41da395592cc62ac2998b094d0a6b2222676a6660d612cc29a6ab822722662ed61065a7a534d56740e56acb304598a5d8ba8615752e65dcd50769152cc334c527ab0a66d382ecc189eaa2b084e8d54e58b0a093d5d41364e8a086a89d2cc9eb16315615bc2f71c2824f5752d60698e56343d47296268d3d26aab82cd3d044d3522aa8ad60394972cd3d5d42c4ac8c127aab9720ba93d4cc1429e825466a822fa5bd3d5d4b337c2c48985981fc5096658a7a16f2ccaca6aab8708fb18a09b3d422a4d4e11b23b459ab260d8b4e49d0166bbab29c8226c681ccb31f6bbaeaa08272599751640e62542bc7b2847d8976353d0a11662724a8658b1aea9e8baa269a9aacb8364564e54d4668c193315a5b4668bb9132b2a6a2a0e562d3d05d4ac8c165c5f464aa29a8728608e511626d8b4f4b908aa9a1c29a93d1b20a8939384bb0c69135349ea664d84e4ba961534a485349c8ae1fc9505d57d534cd3ec2725343b49cafa1443c8fe2ee999664e8898aca7236658d3d1391c719a5dc0a112a3ec7b12edb8aea681964b8a1674c5a7ac189e8fb2ec1169e8312634b4b3a9ea265dd333557f))
(br 67
(k 9 15 0x9e84e89eb967684f44f559395610a89da52c3b4564d55845645d4ed2c21c23957d5356703d5194cc1665dccd05988f1725a87d8b3334ed159395411c72ce5f44cc5d8de16623c5d9021a323ced4f411e1674f5333941333953d3b41652da72a821ca4846695924e544b3a7a6aac20e51a64789d19a374c088f1c24a8f51ca56859839499afa324394ed2b5610c68c12eae396711ed59511ac17561c8f2ec5dc4794f4ccd55341da688e11ba1673b4709561ea3742b4ed2741a60a134c3d8c63445d8d62ccd506087a976274ed0b097d31659ced34c0554f4ac8ac8f55d4b68b32ce769aa1ea454e123d3969c1f6584ad0c115a3166a97627a2b41da9e9351ca6aade09d2b4304568d52ec27a524346ba8dd1c2395352b42ec599aab7bbe07695ac58b98609951aac5ade2ec07293a2e58b2b40b96dd730ad1aac597617963c27a524e513d1726086c4caa7a6ab16b7bbe2f8058ab24853927ac589a97529a26a75b465d81761a6cd9da9e816a6459b3167287a85a959394c116d2b26aa6ab791eab862c998a153c316b097561c604316319815bc3745343d4172ba9daa08a8a7a3063063184e8a16ad396b414d584a08375611aa9cb562e456475a7ae18a5855a72c0ace358c182eaa093d29a5842cacca9e5f5830c5a8252462d3d5bc4302d57529aa08274ed1aa5f5390769429e89e94d0f54e58307aaea139312ac9954f53359c1a34f4a58654c099166d355bd5723cdf)
(br 75
(br 106
(k 8 15 0x50a6a4f4ab89a8728f20e29e86ea426585d49c957316ac8baa7a26a2ea2e472ada13a6ccbe9353d4aca964789a8a093509c9574d4955645e49c84d54f0bd3d4455692fe2e45d5b48f0b69356c4564abaf2504b352c2d29ca421b12b22daa0850b46388b197f1b1346ab98b4d53d10d9701bc2749ca6a7a84d49c92a4f4909da4797627232a53cdd2c21594d42da6285e54b2422da9eaea658a589a94b5d49c8a589a94b5d49c9666f814f2faa8939255351591595e54b19d4f57f65c2d258d4d0c592a315392961352723947932d7709a83b5750ed4e5cf03b4954d46c4769a34f57f23d2760c56409d23c59aea5f4f51670df2cc1daba8274939da2e5351595348f2543745dd4d09c9692fa7a91514432c9f13913917524e9a91e768f232a5a459c658c68c68dd545a75640bf942388b323d274f533)
(k 9 12 0x1d5610b903b48f0b68fa5cac2c19ca2ae1ca2d43e89d584d90e504f59713d5d4e52e4a685a855d350b91a768d3d3946eafa075a9a628909ba4f42ce44c7f30672ac26581752ac7912a2c42c49d23c0b13b42cd153445a83b4d116ab09d60f54f423cc10bf88f4d41327aa7a4e86093527ab09b21321ea4e9ba9c89caeab489d1ca2e462cbe9752da9eace17f2cc2fe5994f0b311ec5a9611e2744f4be97213929a479dab3b563f89c94d17f4f433ab08b90ed17522a5c93d23d591390be9611725349b4554f13d0b913d5f4f559d3304e8e51e4c087299613d13d272c597d3d45a8e523d8304a9da5b42745a8ed12a598b69391f427a5b45b4ed4e40a54f48aaae27a5b5392758b16d27a27a4d5570544f50ac8ba72a7a455890953b4b6a82454908174b38fe9e85988f4d5752e41ca5d49b13912a3e84a9661155e44f58909e91562d392ea1152725889c92a22a5449c8f25993a1662fe6080fe59a7a4558909e94b26a59aea5c85a84f4e51743b47909a8e50f54f476aea4e4951151da3949a8ac8ed1ca0f23945d4c6999274f54f4b123d7d65cdf))
(br 147
(k 8 15 0x284568b582cd7f0994d49d3753906e8d62cc29e9aad601ad512541513746b5653503d88b2cc27470d671ad3d5fcd50668d64e419a359390ed3049d13d27227a998358b355c4d4b6ad66a81aa305753b44d56b53c9f0768b79b33953d0b79ca9a836415a2cd1316272a6a19b346b7806f0f2d59832cce50c19335f4cd5853d3042da0ac8cd694b6aea76a820d950434a635512ea4a9570614ed69431ab59572ea4e8b356535242142394585e717b17f60c684c497d2b211d330bfb066c9661b25649aac25f4c48a12aecc8c897d14aa889a8a55d49d0509da90a7a6a8564d51e71a65f42745f521354ed0674c69c2365830508b33555909d2c5354e48f)
(br 171
(k 9 14 0x3626553d22a4d435432d6f15c1965c8568cd13ab7832c433541b2334cb03e9131422f94b3545765c4f45a49e89e93532d6f19713d2b46093a0c58f2224dd18a0d89a35b4ca9592262ed3d5bc4844f49c92122c5994b226cb9aa23868c2b2e5a960d34f45f46aab252db365c68c17b5f4eb1aadf8d61390e52b4650b3272264394ad1e4698fe17d2b29e84f9a34d462cac9b3346a588a8394ed4f43842c49e94b395355bc27a728ed62cd1be644c4d4768ba921296beb2e1662c41cab68c89c256ade3f8ac9c334e14d355132ec470b117d65c3469e85aa6ab781975d472af2ac8204ac89d2ec76a9a2da16f2f6dfab29a85d89d14d13ab686c8cd17d26a2949d3d469c3d47289d62cd9ab29e9aa09eab25b438475afadf85f458ab22fa9082c475b169e94b65c22a3d40f24e8953555907a9a63552109d1422c53d2ed3915c8f13d2ea13d5b56109e9ca5d48f09a89eb1636662d7d23c5644f4c588f5f47f04d4d52fa478ba9793163fa96cb8cd85b53527a4789e9351ac23c9e823d6d3029aa96b7865ccb0a593d17f3545fd7d6fc18b2c45c8a14f45f53917d4d44d4b693d2ea62c604bc98b3954b65c1da5b4be9594f468d355bc8f15cdf)
(k 9 13 0x2723041423594b19a6a8b08cd32c2726a8b90cd1aa5d46c9562eab78b78a58342564d51adab08aab218a9ca66a78a09210d54e59769c9f16529a4f416a4c8ab142658508688a11ac2ca9e85d9334e57f1831212727a8e55ac2424f49932cd514d05c9ca3353d09e9b2908a69511ca0b926665d7529aa09210cfaea34c5a44e94b5b42d2a8ab29e9aa1aa3ce6942d4c53b42d45fcb49653545fcb296962cf50a10d91aa7a8eb0ab16276a7a9c91e1ca2725ac65afa1ca2744cac212127ac18a08ba93d1e533052b563844f57f1835ac6b3545d43853917253432cb49756ac909835343842ea688c53b5395f41da9989eb061961413b54f302565ab5845449c83c8b6942d588c9394cc27a999666a91e0fe2842e4e183d46a9422b4ab1ac1395f4651420ad1720ca284a53b4366cb8274a16ac3044eafa7a8e510c8f0a093d3027a8172d98fe17223dab306b68b493932e5449994102ac9d11e2e47f4f5592ccdf19d67))))))
(br 147
(br 79
(k 8 14 0xd52720478e923cd397716e5a9aaba8bbb3a5e4cd16a5b4354a12f20b961ce92d426ccd5d51b0ba9f63a42ea5a8e934d391511794dc0b55f4bb2b63741d2ba8c52fa6aa72909493b40dd2b5570558bf166669aa30417d12a769a61611d25f8ab3340a5204e93741a62fc1955ad8d0c112e65575285c116b05293a6e96617e25c14ac496b24414a3c8d35d41025f99a749aa90a7a1aa2d66085bc54aea09134c648dd544e94d41822fc4b89d4e43052105bd575d49c89e94f1372faada426981775f47d17ab493528218a2d431ab48c1afa6aa720479821395f4d534d3d3a42c25a8c92826042dece89e9663c8d2983052ade9e9813ec2f4b685a8bd13aac85085a4a53ec4ea7a6089e89eac212a05bb1a63cd513a2553d5bc18ab089e9aa34e9b89d56cd304e9795040bd31a5ad415bcad97e17a09d5bcb4a8217e3ed395651b36525)
(br 95
(k 9 17 0x2d56f46d412ae2fa295391492ae0b91a114ab78bc8a560d1b5041bad097d4e466c635ab2d61f65e58306a975684acade18346cb58d511b1aaa49574642b2d58c4b062fa60de70d289d166b595956d395b4e50b50bc96e354c88ad82745aaea04e8f2baab66aa72545212927681da47872adeab83949116b13a6c9750729222d66c97556c2ae729752d23656f3541b2ab86c8dd14a9c8334a50be99a478b93a430a6456b04589d18d570ed08f69dab074afa2f6b58ed5bc5f4768a50bdafa2947691e0cd1844e96e17569cc89675ad5b355214f406458309110c2445aab6479ca0b6b3ab097f364d54d42426a8634d54f42fa5a97a047a6e5055909bab2c0846d594e458430648a82c681aac695b2c6b58d5ab20b52de3249d2c69a847860cb79ab23c9d08f2d66aa82b6823d410b1a72b58b496f2c62c69c8275a51aa58d41564bd02dd6f06ad3960cb3ac24e8509690792c62a8645392741425049d16958d8d3553d36406d2ae6a8d34e42b24e89b89bab669a42768694bea720b097d1e46d0e931a6a88753c2c2b591b50431a5d4bd91e13967cc69a55ad3d05a96b4e43b43b5ad1a55ad410914f42f15930232208f69457ab29b86ac9116a2746cada3b4c691e17a2dc768ad6b46143b5915ad4107691e2dcc2975058afa5b58916b5840239225e8d923c5bab29eade17d6042c2d5a720c0ab2c88b08acade9a8bea72ab847991356a784dc4e8b92dc172c697946c1a31dac8b4a479770d38b75845d4b697946dab2d604a96ed683c8d599b346d291e34ab59775bd4105ed7d624a085ecc29752de478b7ad6398bf8b78b92dc2725657d16d2b26245cac25bc8f6ac1e75b4ad05ad6d2b4b30beb56162b791ec8a7a3f85d56105f5815653706749d17ad288dada15aba862ac29c8b68b90baafa0f2922be9616958927205e895172478b7695594f55b39525)
(k 9 16 0x48b5e7d88b16a34c6bc4e90e1781aa9ea420e955cac8728d94f5254dd6f06c9391a6929491371a69a8528d34f55b13d1f627a27ad782d5355fc9b0ad18a0e926c6287d9672b4d50ad1da8d8ee5d876844d9d2745457f27a0e55642853d4dc2849a8274d9494729661dd3309289d27a0b53544e57d3b4282768e546c244908d90b327a2849e9b216a728cd1ddc71392924f57f1510fb4f56715d8307d8b5504a48284fb0ca34d3d0fb0509223645aa8252434c3a4ac96a9a8eeb789a83147496a9c93d56c2824e49b09d16a9a85846aa729293d4cc4f0b507298a1da11b1024a8993147496a1b2648b91dc39423672a82324302294b58b69651e4e5464b30951372367692526a2ce4dcb785049a9512e42f1370952ce8d8ee13a1255bc791721652549e89293d274512cce53ec7f0ad0d35b4334ba8438cd5b5411671412925695705ca8255d6d46416a334335752da8d85d4b52f6176688d34e44e49ba42524ed0c09752d469a6a0b12c2564e51b21ca2d2749210ab9ca34c6049d1b23b5594dc24221cbb266072afa364698fa0b53946993a1a60911625d87f3eced564142274d307d13a2b4b556d390b682b92218d254749671fce52d23654149418d2d26a92e0728728aec18304d54cc974dc33631ad18bb3562d2b79220b7a4a509b2050ab62ecd513a3352134c1aa6089d09c8fe2f6489ca1a6909f69e91e066a36a08ad8bb2fa295390b09892da8c9393940baa722f612a398cab22b59aa05a4be8a1634baa726a9d290a7a1aa3741872d46e9ca2fa5bd7509b8c95f4568dd544e94d45bc2c6b49aa29e4e42d2ac9350c19ab2d469a723eafa050a726aa7a2f43064785f4b56042d45ec5ac60cad91e5aab29c8b582c44396a2ac6991ea7811e5e9d20b70d55ad8d2554118317634c0488a2c697b23c584bdad67d8ab4f4e5494af)))
(br 111
(br 138
(br 155
(k 9 16 0x9a89c856ccfafa4d54d2c4534e914d33419a3a54d0a11365b9a11915f58b0cd17960c3356906359f2f213ad99a1674be98d64467c5fb7e3f85a59f0ce95a748cd65d5719f30633e4e8588cab062d22845a9d2c682959f0e90e9142528bf2b5ad0698bf16a5b8d699266a921722fa60c1fcb4b7e5bc790b497d4e4bfb5a0589425bb2e31a5a4b889c8b960c12e3e8bf1d23f96f2953d58c09d545952c613a334a684d4bf1429e8324ad1722cc52822d6f18156cbf0fdf916f3026643349085f8b94f44f45bcbf62c1725fb02a88e62d25bc1332bd4d0b92fea8b0227a29ae785f8204bf27a5682b4e927a5285f8c914a66aa2ca963644eb0d0b3a2945689c94d070afa2dc52a7a5084b8d08fe09d4f4a10ad96e27ad08adafa16209d49425c50a729e94a3e93619d544a68a499d1424f5a10c093d7746055b5f46b0a6866aa20a14f4a56cc5240fe52a7ad081d65898353490825591242a881fc304971a6285dd4f40c62ac50a7a52afa479ea151272d689cb1a17b2f25a533306a68b28c18558a12b58d6840fe5f89d1393a4508cd0b50b526d8d29419abf92519517b34e62cc1b02a6992183634634c1a9a58535050b5e5e45fca6b162722f6c199f17b2f262d912fc16953423c5c8a12d292b5e2c64ccbd969704302b294d0e14e58b2c45845a4c0a9a668cb98313930267c5ed8315156d910a5304e95f54f)
(k 9 15 0x1622d41922754d272cf8b927a13a13aa68b6a7a5f84e8bea9e5349ea6631a29a4d93d6ac28431aac9352d45249a99234c272175590d513a9a85d427539564409a62d24d42fabaa66649360ac8bea6abaa66524a8814256c4313a4d81753d2722858d34c10256c5b46ad7d13aaca725245f5352d48f01423e89d16d13a5f4b5565390a113523c4d45a5396342a25d535272be850adaa78b69591352754915911e35423c5d4f49765c5d42ea3259716a218be85aa6aad8409351193ac5349a86f05c85ca7a3692134c2724d54f2d44317d14f1d69aab64782d45349eb223ac1729a886c1858cb693552458cc5a7ab7863c5c97d26aa78534b0afa3245d49ca6ab6ab65f85442d4b6a721d2a493d65c2fc13d2e4d197e9a8b088da92544654b4a9a8c8a494d17d29aa793d1892423464854d27ab68a493d29a7a936c192e29a2d446c136669aa4f4a894d58c1422e4d316a7a8355350b7a6a33ab5a921aa242be96b1793254d02857d34cb5a7ab6816a9c8bea36cb83553929a5858317d0d506caeabc86a97d2853556d4f1dd87095043ada524a693d2845c89087f2662b2584be8b146c6a9592c2a496a2e42843f8b934c7d0c916a7484b87d13a04e942ac96d302ad93304e98b56430656474ade2b2ada925a8274668e952456c4ea9a4ccc926c2b2a48b585649f2423ca9a598b08b094d27a4e8b90598a127413a668b55844f4b96542c25349a93a2e5810a49515bc1ccb78ae2de3fac60b79ab03cadec1a9218b1aac49215342944886a89d1e53d2cc2b44e86a8b513a2e4872856d0a6b222724f43544aa9a508e9073356122294448950fcb3564bf2dc2fac38c1292159304b1a6a0b117264426ab0aea0b15f45cac608f13abeb7e3f85b4395594f45642ccbaada9aade5f81aacbab22fa3554d0c89755f4b0a6a4cd1905bc9d1aaa48d18d55345b42eab69595bc302508e95f53532557))
(br 140
(k 9 15 0xa89812ea06eb2e296c0ac6181102568dd2faa7862d9718b55c60cab8b4957334a586a8c1565490b92ea59d415b4e511b1512c6648b3987159192a88c69211924ab0a5a42cebeaea1595446683e96d19ab48a8aae18760cc796b0ab96725460c634baab66aca15652135418324430a5d49d565511752d2254cd1672ae61cba8ac92a29e6aa426ea9a0275a7355511b93023861ad704adb4e55d5952c2e4668d55043045457f33a55c5d4b497f1516742962b69b8de2d58d2b42d4dd59415762cbaab20ab97f634362d0b025a58b52452d415b402cc9d5d4972aea8855cb49210c16055904d8fa1ac3045c8ad23d514dc302ab85acab99ab49515257d02dd8d2b61565f49b9571acc108918726e55c1fc75aa23c8ab16e66a9a7a8b484e92e2fa6345f46b4be9812b56159c302b382e58169d652c22ca584d095ac695913a18b65c3167297555c5a4d08c959d6d52c58c5f4c08b082fd8d5a4ad13aa785a4e503a96a394be93aaca6e2c62c6c685b4b55d54105f45b963634c102a98d355215352517d16117256855d611634dc5b45c9591972ae2dac89ab66455d615d4b50cfaae5b45ac9b99758c55c558d552c15aa78172cb95b664b0ada2c2acaea0b51f4ba89b8ab8d65684384394b2e410e5fd571ac9d604c1026647aea43830659ac656cbf18d2ae32e16d65d576654b39535)
(br 141
(br 146
(k 8 15 0xbf1723025341dc5fa72d58fe1521025a85aab61423025a57917d0a120464b16a58ba96916958c16a2e476aeab6a822da3b4c597d1753165b4768b526c3b96d3562e56517d17d5b56952c29e768a5adaa092ecb819d35a6dca160ccbada0ce8ee5a8bf5640e53025a5592c65fa9a2ea3225f816ad68a52fd6d0d92c61b2ba969565412dc3065f8e92d20b1534f519f09cb3e2d29089c9693021694e58d3a59717e169302cfab6a785f5812c65a42dc1b734a9c96919f6044326cb0b06072b3e5f5812d2ad87697d5bd594dc1ab2faa794d2962187a82d58b30203229c96abe8ed6ad6d52c5a4bd94d05297e19d5f4b5169535ab56409723dd303b89d10e5f8b51920bf2c4648a516a2da5c8ed25dab53c7f05b92a2d2534a116a32e69c18d60ccb942694b486e4bf1a6c78ed4e4a6ada09d6040d2b024eb3a5b4d68ce9ad2c5391a55355956d67)
(k 9 14 0x59c2fcb760c0bf5ad6d050ad62ea654795655b0d503fafa5ad751872fe65c6ac2ced5afa2956d594dd18119d58c2dc528588b495b2fc1665a95b2742cc5ad67375890cb95b2d42d458ad269ada2b218326c6d0acb06b4859d5b0b311e59dab1fd4d39453459c16a74823dab2f64b9811fd675d54f0c195605b96ad595b5d55906a9ba1a614b2ced585d5ab65cdd1fc043ab6c391e15b1dc65ace2ccb55b4ed137034c4e95ead8698dd17529a768feb3862d8d11e59c2ce5a8a1167375751830558a11bac1a6e2b263c7696b59d4d2545a42cead8ba96763c769ba0acaceb68a79672b6ba96a438c58ba98b31a5b4768b296d25d970b6b822ca5358b61c2b6c78ad86456d29a3f9dab3a967a819acbac63a41912b432e62cc89666eac615a15a3744bb1e2954f1970bf1970b72fd8b16416a4385296f61c8f16f2cd6d3942cccb823ccd2a2a78c8811e32e5c92e3fa9e565750ac9ca2724883c85999a25c5b85689b11e2e425ca121cb55b4ed023cbf39476828563076b0e5a56d60c61cca8b756c16e3342fc66b1e3b56d29ed5a9aa081d44a816756cbf16626d5935456cb585098b2ce5ad6d3754d0b3a9a4dc59461cb385956732ed5a960b560c10e5aab61673162ccb5167375ab32a9cada05d4dd16a3b88f6ad6726e3f83241922d54b69d652eacb8508bc9c132e4393756d4f3b4564b49650cb9675f42e459cab0a7b0e5b4b55954b18b2b60cb95b2ce5a9da2ce142c094f375750c39972cea59690adb9e3062d2c596752cb50a131659cdd5b5393d521))
(br 146
(br 177
(k 8 11 0xec93a29a4e49eba63f98d2ac5084d9592d462d6905a8ba1415bd3516d3247b0172baa824f56f6bc1426a8a594127231ab4b164bb2e2fa27417ec187f2d2a696f05bca116f0fed397e9e860cd51692e43642d42fd8d6bd6f504b718118d302be84f45fdbf5f45c8fe65d5705a9696345a474b2e33e2d4bd9812cac18598748bf169644605bf1fc2d2c6b2eab85e4c697e3a4b4a8230a3641836749d6042fac1a725a5590d915939431a5284b89b65d690d69d914a1fd7d0cfafa284c19975642b2cb8a55a5394f537)
(br 167
(k 8 13 0x2e435ac5a72d58fe0b95d4be8b0b56998a59331392d26a85954b2725a58b05a8ac98d2d250a660b4b96c098d316a587498b4e57d07696d52c9985954b2725a58b18d1692daa59aa07498b2d5391812729985a58b09d2d22665a57531ae0a96be92ecb85a5b338627470d972ad4b05489d1fd611aad59832fc142478ab0fe69865c5d4b4a66d98c097531a5cb4e0bf3b464ac2d59831ab076b56a5b164389984cdb3306be8d509516a0ca95aba9816acc1ac23b8c598317b18b65c29a3b561316d58fe2fa2ea7689d4cc9759c0b9302b09594cc1d262d7d17d5ec2f662d7d6045f58d4e42a45a8cf98d29a6081b57d29a698c68cf8bf5f4e55a537)
(br 122
(k 9 14 0x3061f45c8c593617d39455c295392d216927226d8b67d970c0959305333064785b5392ea172b4a8227217f4cc62c6a97d0c10f226a4798b1e46089d26c8765c23c6a98b09d2a5671a72fa2fa99847b2e10eb797555d4b05f53d2b2908a913a2421594e49d73c564be8a697d13a5a49513d2b2302a697d1e45f4ac94d0634bea7a3893523c534beb02359829b9422d25d4b78c0862c9b16d23c2b29987f2d243b2e2da62d6752c4845489d09d242e785bd3d169564c118b09b0fe479ca9b9562da2ca1595b44eb162ca55d6f1970e0b2e5d5691ab1cab684d862d8125cab93abea962da2b42da604c48ba4e8b74e455ca0817455d7d275594dcb50ad94212a224d517207f0c105d2e42747d0b513a5090ecb81fd692429b936052ca12ac604b913ab384849b1122741723f89c96f3023045a8ee4aa6e3585f4b91692422745a96717b55c2fa5c8fedf82845a8ac97216a5357d59dab05a89e96d24255ca59722e8ed65c4dc4f4a593555d6f23cd3)
(k 9 14 0x395a5072b4a1ca9aaae1971ab1745296a2cecf9570bf96a3042d4e54dd392ea04d8b75a4c10b748455c9b8ab9b24e84ccabb4a26eb49caa682754b0aba96ba8a58cb93319752da5197504e5137137304535ab2ea9085847d13a0c192e9b8d30b114a5fb2214a245410cfa6e26e65d8b1e5393b40b939557065cb91aa72ad21831422fd9f15b06a8f25faf636a355694e53d0ad99734c59dab2ea0ab53455937484c09da296534b49aa60807f5a4b9182349813945a81da90b4a5a42844d96a0bf16aab82fd7b16ab49ca5d4b70cba9655c4cc16ae08d392e55d4b604705752741424b8ce96a32e698698274b5162728e619734c5eccf9813959102759710c284c18b51ac274b3a6660826cb509d34c09b62d9725c1fcb716959dab4e57d017e9c8b92ead58fe13d5a41ab62c9b18b2853901ca34e60be66ac9b62d4b0356c5a82b486757d04e88f6ad8b4e43561826ac8f1f325d8b2eaa590ecb89e8ba8d5a9a35665d3d5a41aa5098b0bf2cd392dc62cc68c6ab60e55f40d316e25dc33545345a8dca72beb56b49812ea30a2eaad82cc9762c56ccb9aa182394cb95b0c0b4e3024e4b497f70c65c2d45f8c61a64391ed5afaa5ace09d284634c09972de17f1729a96a3242de5086054b08f4f4b934df30ac84d56f52cb50b78b797d605912fce5050b2e26a4f56f1d35857555d6d))))
(k 9 12 0x20447995136649691d5612fa16b2046485f91e2ac951611612b24a975374142c39671925ac2dcab85b8c6ab6b3ab26aa9a0bf535955845082c450a9a478a8a6e272284bc8c58478ab2542dcab85bace6aa9a4dd59664db9ab31a60461cca98158459c59c6acad584284d55d41876accaac23554d53c1ab58460cca9569c8baa9ab69da09b9da5f89708f1614dc584cd6542cc17ec396714a5585ac5297e34c2ae568cd1a67691e2e56d1aa9e814f25cdd5d4ab84b8b78d51dc2fa5b5975a43043056d065d7d1995bcb55955752c312ac82d4ed2fa16216a25da355d654dc2dab39951832cac5834d8b050967375753549ba720c15f426cd517230e30e59d892ac1992d2c5aca28423c1824792e2fa2dca16242f6478a155d3715714a4e44e4508b58a114a389560b3aea2947909709726ca1354dd0b58c395732ebe9372844e4ab96b62c1562e46b32e5ad671752721a16253730e55cb582e57d1da5ad9723cd34f4f5)))))
(br 95
(k 9 16 0x1812ee2721b292ac62424e449473066d3949489b224783356309d29a334d914d1634944f5213b468ca696123218158d25394b70be8b4981645251211794542d23945a4e96452558c0b3644e51ba27a3b4b744d5706b5635045049c96737429e604dd1caa68534e51393a5150e929e3225a5594951b0cd1aa13919cab8b1a7a9083646715934c1b20d94e44eafe33839aaeb1a4a1131813ac6c8ed73cb754432268d131a314d26aac8e52c65baae0316479ca365a1062c8f3957d455391570729513ac5fc47a9e19527abf98b58d153a41b234c55ce55645fc5b97758d250c6a4a2b2a68e914f2c66e8a694f1ad58cac9ca8d8fedf8534e51d2494bd8395693325445a42a2a6a264e5b70748ad1b73551524a0d94544f4ac9691a2928ceb1afe27213617827476ac64b96e22a504a68a08dd0ca9795251524ab18169604e50c89366ca4aaca36c182cd131d21ca9289e8654bbac28a8a08274d916a394b4ab29296e027ad29b24e8b51ca5f52509e8c539462cdd05a4e51a69e915355130c08ca85bb02a8b220748ad545954f4cf9d6ab816333a5e97d565250b1a925451546d6f06554d454564a7aa249453c495594e429a2f6545a74545358103557b24a729a72721155849294d0a6af69cb9ea7818173d3949490ab24785bc0a6af63f96f4559514d604eb1692de485592dc29a645812a26341d2c096929a3024e51567c39474cdb8cebd872834ab79812d26c8c09692de5f4e54955946d5b)
(br 91
(k 9 15 0x2b24848d93d1211b2b188da264b87492522a4f57f13d4e41ca9ea4ab1890a362d215927abf93958c4851b7cc3a5132bc4d44d49f04b9ea5648f0f583c25c4f49f44d5709d1b246c6687a92524a6c8e52743654d0729253d57b05648f3951b09b1d24d56325c2842d26a82d48f3943457b03e9ca3456325c2f14d2723949a85088a9c21f67292222a18d58c58cc0ab29296a27a54474a4257b061575942853d060d7727ab086449eb1613531a5f5916055745458ca885dccd316a08b2a425651b1211213169e9410355214f56305dd9d35a5a8d90728d927581058a7ab485a8d9485594956f09c97b12159dcf0b511527275831a5aaca5344857b5dc3068a91924a485811213865a43067aa36ac95e22a46c2d2485594956f56c272ac8e50fb2ee8a8aca362ae8c81caac92146c15962d1b5a4c8935454604aca9a5845651b544484a497d454e926a4f4394e516a2746cab219132e728d14f52558c3d45647a9621c29aaae1593ed6f7cc3944e8cd05c92a3443245a8d318c7d0b1a2a1522d5253a40b93949719a1353ac7699259818125466aaeac85985f58c22a4d492ac615966cd1aaedf8ac88a93524ab191b65cfb21c302928a8b36181494a886354d2a28db1617b3022f6b4a4a5444f52114d092b16aca36e98b294d0ceb025652527aadace0d925c454769352d427a2c91b29a2c24f48a9a22e41412a24a94d3345a8bd8b916a8a9d223cd344c7f0cd031a2bcd5285134f47289c8ca860b022264b83225dd690e1604af18250a9a2269ea2a2de2bc604c104d89d2d4e549533)
(k 9 13 0x8a93527a5645644d4b7959644d5159305611352320c7983316b499f2049aa2aa684cc5a559394484274e51a234cf54944f4ac89a83ad5127a8aac222656c325333021794cd1553433e65467d8145539074aa22b216abd9674e4226604acac2050a7a564f54956f0b294d26aa7890ab2ad87a8cd29a4f44e4a514d5653323dcf15913915a334c09d2a4a2a4f45a44f5634940d5565691d20e94549e8c693d2b29284f4d518d3a45652515d6375c4f4454c6aa289831a9aaa20e12eeb49390c695127a5a4e958d150ac9775a416a6a8ac96939468ac692b0618246431ad986a83062c569384a1192a693d45414d3a54f30292a66bf8d08a515a334a8860cad8fa2b5390b29412d2a782d54f2b229e4e46d5f45ea4a06f54431456440b062fa5655b534e105953959c5895912118d4944c86346694d2048f34c27456c31450b069c8cd04e92a2fa508c5484d53d436290814a5a85299aa08b38ad8de295395941bcad8cd3063254d3751b))))))))
(br 154
(br 118
(br 131
(br 168
(k 9 15 0xc589d15217262c649d632a0871745688f16ec59c21495bc2824e8a9142708c967599013ace8fa23cc731a9ba4e3160da648ce97b0976c5374241722850916f49cca84e454a4e2de1929b8a1424955d406493aab87896f0c9274eb1529386a98b2ea04a9aa3249d15236811ec0ade16f644bda6e15ac59d68497e32a3d47086bccc9722a5270bd9754dc2856f31684a7a063b52655372de12e26e638bf62c25c48864b321ba3245fade1822dd3749ce909d04e98e248878c75fcb58b72445fc31d6b18555c9d2f66a818e55c9d375391d218e33aab865cdfb3a8797b3041ac5f8df86ab1a3ac6e8c92545988f17263b9e07093ab586ea72166274605831564a8a117223cbb73c1a935aec976bda1e0c0976e9843b2eabb162fe18eba82fec892237c176b998b31c674ba9d6e78bf82eccbb4ab98d1aeaaba6e1d6142ae891025c792e45089d0c089d62c9543c0a13c4970cb1d2608192c599d25432c708b913949c87275830d98e9939694c10a11564883552732a1c224e31d416cc3746a8c96a49d0758c727c508674c59ba3849d6fc6b07489f32431adc9a335a25443c47af60b918aea84a87911a5b89d27cd501f49d1d64f862c9d5ec9c9ba5d8468c11b935a3c4ccaf61752744a8c118a2e4eb04e8c1354614cc9794dc910c131d5b70c31c0a168cc5b4aab82448797b2845986096e0cb1c2d2860b5a6549d5ac32ed298f32a68c65aea37218ef18638386c1bc621ed69bf30448baa21e5b8eb1270e99a360de308d068c8763d276b43ac62c871c217ec1b7e6549d6756f56430443c5fafe21e18261c3744b93ac18bb2ac0b943cc386545c97f43c9d3840970c143d59274dd62c16560d7b04e97b2846e89718d2f66f9229b8478bf0df1ba48833a6c49d3846042759537d0f18132a7eade0bb2e437417e7e97b3249d0b9304548878cb1c23749158513)
(br 156
(k 8 14 0x64460d4118323e6e8605831625b587027c4e9ba3a5591626083a4e103987947c6f8b52fc16a274cb1bea08cb8acb062822d4e143c176459411ba2d5832b21222d51f176d4860d592da2b270a1e5588f9750a0b522dc8796203c8652e460a1eac81bf1149d5640ab13a60ab28f9ba0ca1c448889424b512e2acac9d263b3201e45c956a082c54103c89d6655943ce117e159304c385896d05d8bd982162cca1eac8bf2742b2c09566eb160ac8aca1e2d5832b66f811a2e51f2fc5a9960e92d43065895943ce11833562b260d8b18a6eac20df982ac8b11591623e8c515962c21c5f8b332cf1)
(br 171
(k 9 13 0xfd64423c192c897ec08c688f2de1c3674c596f23eaeab218b0bf47d9127a31674b0e0e966cb58bb0ac9227885f9592745d942b784f8a113a13a7e82444e94278b7e3166742746fd9d065ca11666a9e2ac8575591ba2da564df4f50f0709fa16a2a4bf0b0b522844595d3a41bf2ee6a93aaca3ecc8b68c8b3252437e4e9a505bd27675812ba1aac6828427c509baae98d47d59031d59172939d21a5166ac8fd17f2f6aea7a6083529b83c4bb0f16355974c078b365c9955659708f0508e9644c28b9b02938ce8c918ab681425b5b9172608f15656f0c096d2b2b785a8a10b92ee182ac98132ad2b3216ab0a3eba82e69b9be0568c65f9aa3243a4628d50c89be5089b98b2d421c6288f3c42c426c9510e64b2e18f27a5a8c9142192564c0b160bf354509e219565c1751e5a10e965d714dc9305489d3165f8b69953165a81925dd7513a60591070b3ea483c5b913aac9420bf0e119237ca167467cc50b53a5bf5bd09)
(k 9 15 0x2544d8315c11e4788d298d23450b3a2262fcb511e28474b821812da5ab560a17b44e87597e3c470416e60cb690e3b88d2d59d1810b55e41e24e8c09792d59d30ab5a920bf23c18b705852841c16159f3167480c8ba6cf9be5085a8c73a5750c6ab25d4c2ad6a082d43c45ab7e2dc8f1652ea748ba9592853d0c11e25643042d5c144c2c4aca821fa9e816d6445096a5c9590ac9e2a68d48599729eaea87862d8d0748c1176488c770c1c32749119f0eb2fc3548b04bb2e2ec3856f70d090df99b0dd244d08eb22cc16743ad7500e144d7f274d5af206fd8d306bf8638f1316ca8c199547c37575275595342e4354244c1564748608608ba942332ce98b645094f40df33232450a125659f2ee192b687a8c91d2244878c71e2c18c5a3e2eecc97556437c37c4bb3e1be3066a92211e7582dcd517a3245698e84b3a0e1352488f51923a5b116f043c9d0dd2455918344d990d499167c6746a92219263a120f5212c596d352c3ad6a0aba09118e3c59d0bf89d35478b1a02ec6e9223ada304e8eb18eb7b36ceaba09d67c1d223c9f31c75aea0ba8b51423c4cc9722a43f45a9d2b88ce82fe9b982ae831d9d425594f46647e8b69853c4bc8284352c296d6c416e285c30449aa9bb3a84b1a1fa3226140c7614e92dad8a12b78c896d16f30661c183274a123eccad613a0b690960cc3b866a8352b993a69464b322e25cd376755d04e9830b96ac8f9796642a46389d1925e4ac85a8c719284847d8f2f23256d5bc5e4748748a142413a638eb565375d541043cc11813f5990c098d6bcf126e1991c27e82d450ade16e16aea8a13323c57b42431c5a85a8dd0ac98264ade0c1564649e2c08849990a918ebc8709412b24e9371e2c6b3a3563f4604c39e205a962c09820b72d40b52fc8f0b52f6749aa27a5e4cb425b152527))))
(br 111
(k 9 17 0xac95644c09b11e8798eda89ca1a5841792755d4dc4245a8b7b0e1752d48498e0a15653756c09d5447e90923c5fc43d7544c21e425991254dc2d444c9d212868fe12508f43d7503f49d66463848848a269baa24258307eb0255c21a638cc90d65cabaea15966444d0d545330ba95158453caca6e10e0a9172a8ac2898cc9374245645b90e5a951272424544545592da0bab86a5a120b5564b6a72cb85a91e1092a2baa2686ab62f2584a898109b1428789ba261595449ca1aa692e1611aa5f8a098e0a916f564b197eab8b1a6e05aade162ccac62eab685aab20bf975664b7ac6152b682e458a7239559684a6a1e0274b915256cb55d458c6144eab2a8811a5c8915645655b29a9ca1a28243cae951025d9950425dc32decb84b8ba9612ded08cc96f0a15445aab6c38a68bd8911835355116a9ba26598a585c9815442d65c93929a296c0ac616e2e42ea2d59718ea5ada1575bc31cab00eeacadeab9a62ea64832eabab21d2a78a89792b2b1a6e9285c4a897260410e5e4b897232ec0a9e0f27a85c855d8152ca493d5b41422e57536a1665acab85ac9d675992c2ac853d392ea1791975657510d604a116d08f0d22e5592342b29c9812ea13923c52cbaaf2cc8ba88f08f55d6f1e5a10a116613931db52c23025b50d5350f09bb06302614ab8c71572ea9b8d60c918eba8ac94b1a6325575bc31c9bab684899816a3bade3065bda116f16aadb0e26612e21a3557570c2d443adecb81acb78b55741591acbd96f245514dd1330431cab97f09d05657f1acc726c1822d44eab22c212a63a72598439590e9043b0260aea0bd8c727559544254b69751d216a438a796d61c2c62b2b58acb024898e9ca1a060aea5450d2de1823a5871592a29ba266e8ab823d575bc60cb78c391e53d610359922fc0a891eab97eb78b79972ea9ba12054aa2b08b505f95230412e5c9592d46eaea0a92fc21d970dd31d39434eb)
(br 91
(k 9 18 0xab93a1522c669a3e09d34c548c931c1923f95d2ae9b813a2d4c68d2aeaac96d4e49b9131392a207e97e9cb32151245371510874e50d49c24ab186a90d18e17e44d3749c5c8c9274488a91ca3f51f21e08f99217ec593a31c4e50d15d4dc752ea6a98b2c243463831d752c29b88f90f18b2fd3904e4b09ca8f9961610e562d1f55c875dc06121e49c9bab22a45caea21a122324548b921a44d3721ea88355273f43225059921a1752ae6aa6e84b0a0898f5544aea6e1aa1426989c8a909d564b197e3241cac590d2c2bba3ea692e15222c3ec5f93a16d2fce50395510e558d2507f12289a6e0b08b921c2345d541172d094d3950f2cc2aebb85dcad9a611f24e434639375641925649d5bc6a96155c565415dcad96a535750bf8c0aaebb843c509371b53164dc9d5654d5743222d4274598bf1a61aa58c4e8c721a5aab20ce96d62c792c2a0aee0458c713aac90d2d45f8ac8c71ea698cc869a1a93ab607d9aac581e4d543c86a9a9c85059921a4dc1aa7498b21a2fe28274a6ebba12448ad82eac2ab20ee30a3a871424b50468a121c24c79050aba5d513027cef11e3221669c90eac8684b92b29e8a6a268781612ae4d8ab95d0770baba94243ab25a9aa16a2cc5c8244468b0a9a478b943ce506503b88f10eac88690f1094dd3d2265084790d1590bb42537047ab28f9d26985981423b90eac8b110f0a126e93a263a4c930411eb78931374342725c90d2c213a59816aacaae0f2a693904996f316ab94d3948f43ceb)
(br 171
(k 9 13 0x2a2ac808f27551564bf0e5272604674748998bb5dc970649d23425dc684bb8c967418e4dd591727493e60a4e16f3943954d137159159272274bb34c09d5d5592da649827782b4a11d23bc3a470cbba6665c9705a91e37e18f23450a6e275a12ee4fa4e0e94cc28464ade7798215a75a121822841669c8b9192284fd1960cd88b584cb0b90f22a4648a13f42dad48b9354bf05f9963546083025a98eb18a90659d625c508c10659633ac2c2b8aee5a972ba8698bb9a109d2eab796132c3865dd8505993a2d4bbaba1732fe6e94d2ee9c9aa0604c713a648589a6ea85c8478b921ca1013e6e8c96d434c27cdd664c76fcc1564182524305712ea938488bb96a19931cb08b9305590698c912e374c715962cba85d4971ba3059958ce947c0e521cad12e304478c08c098235421c6a9721972b46a8c116f2ca43992ba8b797f3322dec58c59c332eb68568c10b789332e609e2c0a961720e55b5610c11faa4a7a1d6614a685bce51266e8b332e1424389711e78811e439a60ce98b21d6b32e6e93a1265c9820c1166614a697727c5345991e17647c9704a9763ec508b305c9765ac5f02eda1304a691e1772d43166456b3051f21cd55650f)
(br 181
(k 8 15 0xad8c082d4bf182b6a3e0c90b556cef1ba18503223746096a9cadaad8585831d25d54d47c3743ec729755350f61c870d50a8975172a791f05cac65249eb0a608ba8c12ea664c3a3e43459a725bc424c91c311e698f156c494272b19872ea30261cc947c2a230583151272ac9750b12eac3a1e3c54d0c11513a43069c8ae939354564c10baa722b2ae9d28f82d4871822ea56a1e6e98e03fa664e85649d2d4306564c8a3e638182a790e878ac8e91712b231c10e8f9791812f64f88f98ea7982c285489d047b865bcb50a8ade11e11e628933c4bc8da272544dd04f0b51ba8f85a8f123cc71511e22ea9c869464aa22a24e50d1512b278866d5130e67d6f1b42e27886e8f11a69c8c9224664b784eaa22e21e266559694bc8c93049f56d27)
(br 191
(k 9 14 0x535631792b2ae83a4479223f45a8748d49aa6ea724b8848a58a5b6ebb9de0c1058d992eaac94b0ba951565853541422d4599aa6e862c7e961394574ba8ae8aca724a94b3557725d0f05a9393a4568c106e982c082e22c55b2d47891e21a62c34c649d29286085a8ab3a415660a4a7783a460d4d2eab18acaba30202ad632ea6eab2d0819923cb51baacab616207931aac99130e698dd5353947c0b123c5d4ad5344b8b309c9c35649e84991f5d4c109c8f12cc166ac8224ab0ab2cc4ba96bb86484786089d16a59ab2c285646b0ad1e41563c8c92554d3544e4126c08aca7a0ba8b5565811ac3c982159272599aa6ea1e6384e8b503f8aca4ab18a68dd545bf0a8b1ac1856474aa22b25445dcd09d28482b24e8e95452531d3703a4b51924f89c9712b2544bf1912e2564f104791318d151695c327d0d05f86498eac8788c905c4ac9aae19992fc11e698f119263ab644831c5c9d2266658999591762a23866355960c8f9aa1d218d18e7490f24a24a284879aaacaee2ea564192748fd0bf3559906391e32c6a91343413aac9834e47e91e11e7489e8bf32c274d28c9355c356c970354355a123d0f05a9aa32cbd93d0458ad9426a8cb2a28985c9d24f816a1563c936ac93d0574650f2698b51927498e608ac8638558b13045f82fd0d32d3905fa72524664ba97b2a243c15d2ea5449f13a2ec3f31d593540b54349f17e1a54e4ae95131ce937527)
(k 9 13 0x4e54f56ca68c10a6aba11629ad4a724ba3ead94d1823c4a88304e961c34d250749a62b230ea78eb30a5a827458a9a2ccfb47c2cc2b24f4d524a3f58506a9391c24a959162a6a1e638494b312e172172729091b45a8eb1250d5424c74dc23e3f57524a18cb518e3a4928d289d4e41faba9250bc97e31d3925c1513547eaea1ca09d2fd511e2928bca7236ab6058d0f354b90ac9aa50831cd33a4c1043c5a9c29c9d6938175564d543c748304d316a29a4954f1852b65351f0ac9491722c4c129a8798e24a29a5f8eb04ea4a424c74dc3a45883a4159284a8b4a4dcd55d41ca5fa4aad8eb49de30ab030260b0e5dd6f5d40c15bcb0aee9287483f472b325847f2de2ea1ba2d53965c3a4b085a88b1d65f97561c5042c6ba8fd2c22da58c5c9774e4bf0cc86a587584b1a9e7485d59907918210e9cb2e5855925d1f074a721416657503c8e94e4545250508bd8eb0f26e8c966430475ade1fa56c759e2ba93e19921a2f66e8bc90d3ac13a5ecd5332ada7215113aada4a04e91ead89987e84b8dd1d64ea3ecc83f8a8a66868bb8a89ba159192459513ad6f5d4bf49ccb)))))))
(br 106
(br 131
(br 168
(k 9 16 0x5c8c917b1729e84e863830922748b90284c73a53d38434c708dd15d1ba6f9570b91de3745e4df176878c89a52ba142264dd27a638ab98d02acc72f6ae93d11f374f518d33a09e31a348d66f9822ba15d2d65ed8b30a4693d050b1632c24ccb966bf9e21c2322878316c894250478b1a18b306878c72f6ae828287b3a575c103d46fb3a3755731a2f6142079674c69eac598543c8d035ac5ade60cbd98e30632262d7b43d3d0708284e170cc70bcb6a1c2c58ae95637cdabb6cc9750a11c23c46eb8687847da324aab8cc8bb2b6bdafe4e84f4a11ba23e69818e3cafe4f49d0c68d20e7b22b797f05fd6b32e5088f664c68bc8dd5ec9d37c18b66460d6f43c33ab79a555cc69de14d64470cc197b574469d248ab20c76ccc588d18a25cba8b786446117d55cf12fc06d63448b466b4d283c58d19d5fcd29ad2746b4112c689167433ac697b23c634bd98a46ab20aeaf65d815a1b446b0e55c6334c61c698f12fa6385f46d1571224692e74a120fa1492453d05b9223460aeb863c90f5ccab82ba50b86bf8698a11833756b2755906d17631c2ba8f85099111a5b84f93231a15ac88d204496e284479a6709227485249d0c533aac8529d209d2d649868cb593ab7aae05fcc6932d4a7a0cb5ad5943c2d69e85089f3a4c73c527)
(br 171
(k 8 14 0xb6a922dab796a74c1e29385bd6b06b37d0923ec882de78a4e1be84aea0b096a8a817d5c51f5d4332df85097d5bcf149c1712ca698f116adf8ae86345a97a575916a422c5a8630a509b65c975f5093a45ec3a5a33160b95bc5dada0664c69425f4f149c708f55253d0509be2ec14270cb5ade24c8f8bb34c3747097f6fc3256f23e2ecd332e5d437e66d91196197284e16649d10f0dd1422f6e1aba16f574ef2ea16f274359be60831a674a15bc284d4ad6176664ba8cb98b5ad0f3c421eba85bc359be60a2a0e91e2cb892ade1ea2fc7888f0bf1e2628788d33a5bf42559)
(k 9 17 0x3d4acb3278819d5c4f5172cc9fa9e8b69591725345b53d5d434a6359d08b0ad34c788b51d21d2d589d0df1e22d47491aa497519f2b262c748b696ea0a120d31922d46e8ac9d21091d2d89592d6469ab5242928996d16b31a665594f40a69422f287ab22922e48485090933206b2cd0f5651337c24466559149424e90749595345653d3857b089a9a5dc43d59212baa2a14911e568c51410b5524504584be93d17ea49ba7e86ad710b75040bf2b42d48d52416e6a58d505093a41096758d0192ceab616ab782759d6344257b2fc2d427c5ab1a5ec1224f8a12f62d5873a5492ea0b5b1a5bcc19752fc31a60d9d5642d416ab098d6a4e95046c4c685eda90275612ea598a16a4b6a1e244896642ea2d4c6b52244e917d050b62bd86a4b333ac398d5240912759d2d63465ed995653d3c5271912ea2eaea8644bbb3a5e4ba93a04693aceb1a2fe2eacd85fd0962cc702ed731975dc1422fc4696e08d6fccd93a1c2d0adece837d8d5fc910142cf9be14234ce144c7a8bd82846eafe708ce9e22f62ee5edd30bd0f12845e4bf96b24c11ecf90f2edbf1c347cd317f1e2baab2a6862cc11ba0bd8f25fc9d34c789990f119133a3866646458b2f6bf93a878070b5ac89123a478b3a39e70c384ccb163a57f04e8df34d6b2445b41baac9823c4664316cc9593c45ca1e35212e62c608bb2e4fd16d2d5714f42e4b695904798e37d090e10c199744c3f44e9ea1874f465cc3a26d49322da6a4c906acc3b525a9d2060d73664912ea0478bf5b460d7373ccc975275590788e91bec685d9c333e60c911593063a4c74259d0e11ea07889d43cf51132ee645a92645b47a9920b7384e96c46445c8384e92dac39a90bb34c674d791f1b5089b3e5647ab826a4d791f6441e2ac8e118344d8b6646345b9a94256b5055d)))
(br 111
(br 137
(k 7 11 0x664a11ba2665bd6b09d0da1928a84e982375750ad8be9faad8ae5bd4b0284608dd5d5a15742e4a481fa3648b142baa9e8a8a58ae96f2b66089e94b2b65bcdd16b0fd21eba96f4548761c5745c9870bdab2ad8a6a660b34cc5d4c397b4545355d15cb70365752de8a86a59f2de32ebf94d57537)
(br 132
(k 7 9 0x564a597f26c5c90d60c21c4aade1562ae4684689546452daf1ac12a6489b96f2ae5fb22c8a965d48698325c26c5c895305850545832de55cbf1392ae2fc122234b718d55cc55651513924a5d4c1991634be85299752cbab5218a11ace90d17eac8ba825d4b10ecb8c75b55b)
(br 172
(k 8 14 0x5ed5d27208d1371ac6caba60867551614544bd93956c11e728c89832f25ed5d1bf3564dd5153416623c9d2a2635835fc9e98e55c2ea59b2ec2808d23c9d0d6608dd06456f27435966d085984a811c9d2cc508d61665b82846b16edb9575350f0b30b19332ae65d9d30433a639570275851ba5a8308638d660b862ae9baea8c85455713965c17e5b8b6aae09f53413325d0f65c5a8cb8204a113a5ac6b31c694cb86b16d5bd572cde506ea724f42725090e18332eba95d70ca110f17e5996f2dc5d4b785b4a11ba9c8ba9515fcc70aeb2e4cc4cdc32ea3225b4baadeabb8216f0ba94d2fe508d617f274b694d2ddb70b5ade5fd975e51518d14a6147554d1ba16e5a82b82d4dd0971425d45aab6cb82446b0c263a7202d5392a24397565c28452850aea11e332359971baa898e8a815b25c47915284c716a4dc45425ca11922d5973650d)
(k 9 16 0x6349ca9629a30a5354b27a8782e4bc95d3045744e93d3649ca4a13721a18d1ba8c8c2a4a17f684544bab0a86a9610f5d4b592534266470a2a61486b4630a454d097222a614574f59717510d2326e88cb422fa5d54d0a69572cc6e8911721a11ba5357f0e5afec3a960a117e43c5a9660b95f4b89493046ea7adf8d61154f45f82e53d282ba96b0bc84eaa2c2a4ab78d498d08f43c9285fd0f0e14559909e98ebe88a85aa4a9b82fc464b36142929e8bf45457061c9bb3aa89495bc5445049cb4217f2d6a8a2a199352a897924a5ad852e43746751529a2f23b85e57f1c743c4e4c69752fa8c98e18d454ba860a4a9b8d6c1ac627231c8793721a26e575250a51720ee2e5a90a123221e1b28cb523058d10f16a284648878dd4e4232608285ab4541828c91565c4b9720e5172ad8dd0dd43c3745ca1ad490eba8d48a513929a68d151720913321225d423c50972e8a2aad8bd8d19915441222e5152a2c195d4dcbf031c6caa25e43642e4d4b2e31d751974e50d05fd0d61418e4b8c11510b95d45045a8a14e50d56d8d05fcb2a1a574beb2e92a96a786844e9825344b8dd14d12e3750f0aba1e13a5b80648c263af2a78cc9974e4ab9428a8284c91721ba0c2508b94e50d1332c6574868a50ada7258cae9332de8a8b79660d914d435392ba5bc16168c5cb060b51b29c8c956cb7a2ac382cd992ba454465752d6645572fc5345359d015c7927c358b92cc2ea2fed0b2e1a165cb7aae8781973659d2f2c695d27255d251392ea2ea29a11ead8c74e4c6b0e0c3975332ada72cba1aa58598d929a4942e4b882d557525154f56d))))
(br 155
(k 9 15 0xb7a2a0d8982b1909494ae94d1510748bf1b42ba7886b31d7505f959614394a8ab65752511317b454565515346915111324eba8a885e5135754d13d21229a5bcaeab29293a04eaea2546b2de2de2ea5341e43f1ad5117515d2a2584ba8d61592c6baade2f85655d2a22a2b0868c3596f14231c6a4b78a1684e95d4af0e11092ba454a89d21e229a2ded09d24889296a1592cc54449cb7916ad82ea84ab624a2b65bc910b32b66cb4274824cb7b0a56ca69e25f8508672b6179574b18adaea1d24f57b058caea4a9eb1635835ade6391ee78a88748424ceb0665d595dcc295b2d40894248a9d26384e82d50d27a294e9365751092b215156ce908495d564b50aeab22ee56ce931c4f4ac8f51591595dc598a53a4d94941c25655d0d290d56551534b70d19c319c2b24f5632ba09d1baac8e9544c70938b50dc3c4ae9511512c64e8ce5f85655d05fb9e6dd5103a46b31c5fac617b2ba22aa89633a436ec6ab21595751379c930bb8acaea938bc8d09a50bf18ec68578d6a486fd8d2eaacac635231aac8385851ba938d886bdd96356304695e2fc1a53a48d2446c8c770d5160c70c0c51d26c8ce0d193ebb8971829396e183544544ac8212749122746f11eeb82944e8f608912a3d89b17c478d611570c9f31c5640dd62d5d2c6488aeaf61a9544ac85458d1e248b06579761633645a8898ac83a58d58c4546eaa244c911632d4af0e914f544ae8465651c24356331d975fc14a5f8e905fb0ab18f5017665d913055d15116ac287297f535590c6ab28c82dc524748bf68d634545643421976749d5642de4e97ec2867cbf17d18e09362cb73a51542557)
(br 147
(br 110
(k 8 13 0x3a51f0a8ac21d2ba860cc898f346358b99612ee5d4e94e4af11f13921e32260d511acb798e0fd584584ac8f11413f575063cbd93e3c8bf2ea15e2fc4f9d29c99612a3a5630f6ac93d2ac275492b24a9663589b09b34c1d28f9a31a64b82b25458327a44da30564e10913a55115b2b29c9491acaf06b2a25f82d47ea72122305511492b23a51f15d44c9f5fc27c43826434abea722d4ae9d2352ba8e186383593e25cbb5651f55c2b28f8c18509755042d4575332ea2ba5d50f564b783227492217f1ad0f544af0bfb7e4cc0ccafeac8d68f96f0c8a3e1592c6bf9c71acb7b06638c889cafa544b797e175504acb0a2ea0c147c5f89d5442b2585a52ea5b53956d6b)
(k 9 15 0xae8f2ac8bf04b879364e91c2272272c889c91a2e4292b78879723c8584ba996a09ca17e5d46a474a7a504132b09752ae5fd593c413d1e4469660b9585af0ceab24f4d79e2608634cc9613a4708f104e4e529442472aea2da1ca5dab20ccae25859d11f25c5985b89f19225cbb05b8a1634be94a74aae21e09f17e998b6ade2c28f99611f0c8aea528b3394708ce95d3a4b75042aeac8e92260e5212749135f455cbf94202cce52fd832b214a2cce92265ba92bb8ab88f8b59cf2a2c19662b24944f59929455c5085045a9b23f4b33840d215747c5d9a64b8b78a52d417d2d4a517d21a4ba1214a31a1c45a82858d16ab1855c8d2c2435a525c599b274810e5e832d9d27431a664a118a2cd6d5642842846592e0d9132d49492b259a7a2ae524a888d27a2f4e9034a58d7f60cab93325c5fcb589293a5b47e94a1510d2d496d2ccbf3c58513903d89714a5b91e0ac961182d196f21caf06716eb688714a2b2d28b30ac93a0da332448a5695a30beb4a5c96f23c13a2dd392fa524634be975322a8a3e5f834a2748f2fc1656944391e4485f8b70b747c9734c1b49c821c6d4240da25c8714a0a5225a517d2cce50b334a6c8ba8728beaea8f9090d8975584c8b0e2ea21ab0886ab29c96a21a2345681ac4f8c717ebf96b1b44b8b590e698c93a40e96957f1a513ab58bf8a889d5ac6d0848c6a723d85657f2d64e46d2d4e109f33a5b42a21250e22cc9f6348d0a516a2bc638b35f45e9d22a29e8424a88af494598644ac97535a4e8bd27a3f57f0ce8b31cc675915ac0ac8da4793a11e2848932cbf3c55b))
(br 135
(br 187
(k 8 13 0xa79392c2638635391fa5346096e332534c68cc9614e4b1afe04354f5fcc716e55c5b43328f9612de2ed5721d750b71ba55ca1166176ab8469964f85b9a62da55d6f06716e1ca5d4970b716625d5d2e4272bf97533258c2cd395fcc70bfaba5d43bc598e14e4b707d976ab92a1f65d44e460824d392665bdad1765b90e18e16327263afe21c3bc21cbb55c6b5642bc18a2446b0ab02e8f69989309c95e2cc5586e889089284e11acc70e52664bafe2de3bcc5aae0468b927c6707e9ea3943c92e65a9616e21d13)
(k 9 16 0x1a325c2c63165d55955c8706b0a7aea2b27dad64f434c58c2a2b5848abaac8d6bf98e1392ea658ac94b2ea035942788a59754e4c75fc4f4ba865ca123e4b82f91f16d2b27d90eab84f45d49c96e0ac9564bafecb8364b761c1ac1593c53d296bf98e05bc439e23954b5b4b193d0478ba8e565d5d565572cc1592ea9e98e1754f4b715913d2dc0911ad4b0a7aeaac8565994f4c75fc2964f56d2c656557305a1033aa59751632b29e99629e5b4acafe4b83d4435591c2a88564ba9633bd3d2dc2546643ae77aea2ccb0ab252c5d432eba963564a59f62b25d45654f0932663ec4cc6b52d7f0b197f364aca7a6385b45c90e1972deb6a960d29e8ce99717547c5452505b94a2ccfb565576141cab694f0e517509c9992f24e8c9166b68d6bf98e09cb2e1acb7adaaba960d95c4172365615b53d0bf9612d6142708fb16b2fe08713ab6a725849e9de5b81ace116b2fe2fe528a10a513227450aea77821cfb3745fcb331c62c0b313ac89ca5d55d0d916a2ecfb55d592268a8544ba92a161272564d0b062c60a795d60cab1c2acafe3589f04a8b3564b68574ba97b166ac91327cb18b191368cb705fc955642feac88734c296b694f1753561de5d4788dd5fd591ac10e11e69ab244cb76dc5ac5b843aea2c65b53d61c3529e8a593d5b42d6498bb047877ad64982ba47afe5ccb5a3e17f23cbb6d45fc5d91f70d5955d4d))
(br 143
(k 9 15 0x4e4b78ae8b75dc2ee9c93330ea7816e7ea925346c410e6e9fa3653958c3325c55706a56b04b9967290ea7855c970b52dc61ca69413bc6eadaba829e47b0e55c5acab9ba2dc05847321d5b2ee6596b0bba72534b59752aeb1825ccb2ae0cb2aec3afa5dc294b789c95d25cab96eb69ca5f8438aba9a17d3753903745098ea89574540dd29a3c86e94d2fa578ab8b734d395dc2fe5cd7d0b5332b897504b91a45455cdd54414ace98d1baa4831d7d0c75d4122638d92aea89495356305344b85e5392ea5088a95b5458732e4782c22a25f5392345745f5a33942c25f5772e49732c272544cb96331d6b53ce913908ab1a4cd6b17f0cb1515fce925c2bc3649715d15d4e42bc6c82d4c68a13a49758d7f5dc2ba698699c204b9d2698fb17ec684e8871750438fa434b1a72574e9139384b50af2de384122579d22e5330a69c217757446869a9a749b25b82d4b35d48a95d2725345095123c5d49c95d0d3534b70a11669c9752de574b196a2de58ca8992b585d4dd054599374aead618d5d5ab0c69994e4b1b0616a3742de5095123c4e4a696edb8b596f65c7711508f73c5b85346eaa25d56b14d58cfb0baac632227d5d09d1c3374b18b19f629aaea72332634a686454d21abc836a6e915664c6ad6272674674c89ab53464515575515fcc708c8f5304674cc83ed631a6c68779821f6ba86487d98b6355161418b58cbab1a2743056d17557515025da937e2ea634ae8872dcbb5dc1c237ea8b0a2d6c686e4c89196357f0489d21a67d8d196b1510bb34cfb6358b2ea15113a305852ea5fdc35345fc5fcc58d634cb782748d0bb18234c772ea4f82c69c89d16ad49751a32eaa892e2fcdd55d59)
(k 9 14 0x2d613624a30414d28456cb53a51523cb59262c65d429a645ab14d22a7daf612a3a42ea5658d0fb64435274b0e47b9e2b6544609250fb4556b14b30656462cac9e20b50f28c82baac8be509c22b65342846486ca9a5dd0d0b508f28464a2a74afe358544e932e0baa2a65cfb5ac1c23c46b06b1362ee7da961825d4284564694baa726e8c94349292a29a2722d44888f4342441424c9515645e4a69c28a9d2bf93e2964e45749c93a272b18ab9ca1d227aa894a08d5642846492a4f430aac93d0b721c4a97722414abc95909c9595fcb593d31c2baac93955c6b3045dca885fcb58d64ccc70728c1565575342ee5f8c10b68ccaeebfa9614a2ee2dcc158c13a5d46b2b6534f113a3042b25d4c11ad7f05a8a59593057f58c0c11acadafe2dabaa7263861c5b85b97f31d5b053d7f31c5b982998ba8ba8ac982998ba8a58c6ab260b2eaba322da2c2ac9ab29a68ce1963035a964f4baada14b17e2d57d142bb8ee1364f44d88f126508b51a6748a68bc9191d2be87e8a511e508d663afe0ac97d2de2c69e96a13a5d44367ca89633ec16a4e470ac65b58721c1d2a796d27a0b51f6df9751b75455931d6b09e96a16a1727eac61f613a15b4e4b52de5f87da7ab685bc15ec689d2c69c95d2d42d47d98e0b09d24e4b516f2fd33564b70a5b1608b2fc2d49c865d4b4649d29ab68634b68bf1193045ab1e5345acae8bf16a4eab23465ac2d59758d57454ef)))))))
(br 131
(br 168
(k 9 14 0x1bab09391fa4e8a915a585271616546e8fd05b88f2745486e98ec5b9e0dd0bf8b97d50f31ac586e8a949c7d29a29a18e584a69921d66e98d1fa16b62c61ccab3a87b020990649a562d4d2742841325349d324c50cc8490f25bd0f01e58b2845c8a095d275393d413a47cc72f614d19d49c9d19d0ba2640796655d4e4c7284dd5640ad2442dec197b31c3d44c8ad29a50a6e023d8b274c708f21262cad1ea3f4d30a13753d031cc962c2a4322ab89b922212369a6568c5011e508ad10e698c962cfd013e26d8b24e5098e6e9d20914dc16122c7e9722b448a1e3241725681725694d43cf52a430e478878910ab1427eade1c35fcb785c96f0a123d8756cd304fb221912844f8b94dc478d31ba0508b934c4f8dd5ec6d0698dd574332568dd64491061d5b191142b79a63745fc5c8c58b927cc93f41922e4d498a1953f4a69615e45f4ac9612de1920a1524548c92b46ea4e6559d1bf33a2d6674c2b2a5845c97f62d0f27513)
(k 9 17 0x2260275ab6758318744d2705088f644a4aae14d564282cc8e92b4284c507498e6e844c5c86998717274a821322e4b8a7a5a8316cca822f21b10b33064cb322e54144c9e855dc522623cc08c962c9b86eadece94d018e389bae28a08c9099374c1b3acc828449b7e33a5ad6f34d592755d1991720b15bca694943c27416a479992c289823cbfb0e7481525589d2f2cc85ad912e65e44eade1623a423c74b0eb0a8206389d284274b55bc5582f6d48b71165a8ab5853d49c31ad48bf927172cc99f0b518b2eec38d33a49eaae7e80a13a464af20df9a6c5ab2095324c385655b34c2c274b56bda9a31615d0c76acc3b1674816a34ca91d2b7ac202848f5ec639a6aca7a08f5640beac25a8a13a464b0eab99945417d1b4b51ba2ba604be94d1e42fa574dd2824e823c651423742d46e8ab22c2fa5a85c9fa3747917d24e2fa878bc99d2daa08dd2742d46e843c50a82374670284fd504a68dd1e4524be9410cf9276acdd14143c9d60cb10508508f2878639ba09d3d4a084e80f2ae942639bacc815b664bd9ea374791b52c262d81056ca15ec2756d23cd356417215d2fa508bc97d23c559162c230ebe95d1e4b5061c7931cdd0b5116244374790932c25f44398b1567e8568bc97b2fac595923cd33a53909d02755d362b78912842ba508274a15bcbd079056a4ec181b463b3ab783026c56f2ba2925757b1b46c4524564a4ade2de5e4e197b5759d24406b2ba5ecc0b3a5e98e3020bd56411ec89594f56f15d2b22de5f53d65d57285370aca7a1562dc2445bc9b97d3023691e568358564c72845685689513d0350daac9392848f2f4d300da4e98aac9573242747047045b4568b68923bb3a05f4a144c74b3a9384789d4e54904e98d062d856356b2dab7939504634bb85b44e91ec8811ec683888765c6656f5f4b29d2ab8073614b2b62b78be8cfade5acaba9218b18d5f44e9323165f4ad6453d2d509))
(br 111
(k 9 15 0x16f0b921a5456b272064972898b5139464b71512126382847e8d343418eb7a124e46d26e30e28418e649b24dc1424ea2610d14223cc71ca55d0f018aa89429b812a23c6b31caba1e02755d2c65b9573151904d9562dc9ba1a3da9a13a50407d0548fa37afea58a6a6e5082a2a6a6e2d5131612fa4dc55c60ca5a72d0832e4eaae585851ab1224e4ab8d9535192cc1572c216f55c8f08f10e568b92d455cc543c8684e9590b9266ab93716126e56823c9c98e2ba9b9612d5193ac1922de5aad602e5ab664b54e42f260423c869fa5085e4b08da5c82febe96153c9e96a272584a6a3229a6482b85c8c929ebe90f1b46b09e96a0a1172c1a1e6acb793d284634b93f4431191922d4eb1512dead90ec384645a93a3a48682ba89afa4e83ba1a3d9422c6584ac8b11d210d535133145842753927a5c870c5c93a16ab090d2de4d861cb1a9a564b32dc54428455a9e29e5882849d5645346042845c9625649d46453413aa6ab2151254e93245645653d1594e4b531c1d24f57d16105c91e878b51fc998648b55bd570be9135449e80a170d5d65c58d3d17b5457f014284aba5f59f1d24f5570b70c96fc5095b3060a1192899815454d4dd15)
(br 91
(k 8 15 0x2d5b760d994e4142acaa22327785bcb52c2285493f4729512729393708f93723244c9f074a3e6985689511f089aa2395372c655da31ed4d04ea9a0c9535512121b27a8b08142d2aa2a6a1a448648fb04647da72c189c8d95651f08c93a29aa88d91ca9b9662fa1912b24f4b5192ab82d41ca5758b5655746460472ac25340930b55bd0955cb0a6e2c29385755729a077ac25349560c2de4e85c84a96aab93929a4355943ceb0a696216155d590b1aae4e45649e89e84ea12ab8be5a85358314d16a2ee58cd33a416d31a5aa7255c1a6639615355947c04792a2cd8b2c6a88a8ac21d216a58d3d55c1fc5795d2ae2a24f85458b14269a9a9b8ab85c98b2fe58c27d4d60c2c2ab85090d5342544e8a14e5590b087b5451343d15)
(br 99
(k 8 12 0x13a2b636816a5c93a1511a6be854469afea692a8a823eb588fafeb9843ca116649c0eec098b2fe19d604c197f6651f564a59ba095534464ad97a0da574274b096d56cb50b51a630613abf8d343c6c86fc5896a464a885b4ce8ba50ab68a91e0c89426e86e87595b2d53909b9421d65aa1206d1426e861d7f2d65482257f4250d0ab9422a25757f2ae50a6e38656c4789c9515acd3062d511b4c916b27210e4dc7d0c3afeae95727a5a853cc3ad609b53c564a79922cc5eca8a6ebf8a8aae6ea2a74817223dcf0b10b93a4c8ad62965dc60d790c927c578770b516247b860a116a47ab674afe16b2fe7486eb062f256c6ea9686a9e1a614f5e4b0859a921815245f53937458b0616a5342542d48f73c30ead95129a2c6544dd5ac30e3254d22a24e4e4dd5fc3246e8b514235249d9155ce947c2745085fca15442854d03589f4e4dd14d2c4035a2a478ab5fd4b43cfd)
(k 9 13 0x56d6b61d391fa0dd55c55c8f196ac861c5ac874e41875ac8754423c5caae74826e849d24e43a41a6324e956c890950f24f419c7d93a0f25ac3f4b593a55cb52cc122748cb13d2ae524fd2726e89c89c9f61ba6585bcdd16aab9d6938a88284574d89635fc5aa2a748244478be96a4dd5b424ae9d21ba4f4fd2729389c8ad1fa0b0a72c1836a9a2d44491e5ace961c1ba9c96f2a23941d223cb7a2a1152b6c18cb14d1ba2a2c895b3a5875ac8702cc6ea72c186596116aac82d55b1ba74a4e8f95e29a55c5ac58450aaeac85355752c61ca68eb0b513a5342c25aab216a4554b55c8f09d1774e4464c884588f32ea593d55cad055ceb29a9c82fa7591e16a9b8ab4242845acbf83b8be93d2ba47aae4dcb5454e90a68eb61c3acb7aee14b2b28caae659de0ad196a582bac19965885c84ea264f816a479d602fa4a93a9cb06564564cb13e6ea4e2722a21fa8a985191162a6b0e4387e94d0be96f3940c591e27d972de758dd6654b16114d23c1bab796132d5955d0f)))))))
(br 160
(br 112
(br 178
(br 118
(k 7 10 0x31c9b9d656d390eb17742459c878c752c212ad8879d6375395842da5a8e506399a4244dc63966bb98716e5dd1f26e3526fab61d2544dd46c0f225455574cd0e9152a88fd0a5a3643d391392925e4e55340d1194910559223f42c43062558b2ad0f37c16218349c5c92a9c858a123f4c70b30b3b32524236748b96a55d04f4711a92ee74ade1d2b1a122ba16361dad18759c58c7e84d8f20ee584b760d392d507)
(k 9 17 0x778244ef32c6f91b05449ca9a56cdf13943d6704e51b2bd370dd27223c7e91b49c1392d44f9ba055b069c8d93d45a42d455a129e8332364d52c246d832b65bcfd41c17b59c9ba9a26e47c938334d51d23f4c705a9d23f44dc8f90f5348f73c3a443cfd1674e423e6393718e435632a252c23d67226878ae94b27a44c9f535a712726e32e1d2644545834dc9395e1d24347e8cd0fd374c746c1094f413e598c71272722da61d1b23cfd2d430e5a53d1ea3f4d30c393e31cdd0b11fa12a6aa1e8384dc6b0d513e4dc2a2a69393bda709c9de4782a24e4b4a6e5791f46c13e6c8dd05c8fd21cd3084b0e172b18d8ad21ea3f5392d50763c3f43f47295153426e31ca8a9a18e7e92716711f3a53973c49c7790f15153443cfd1672969cb4e24e4dc65c5ecb4a6e49caf0d699a1fa26e2ccdd3a4a598e8d8638d90ad34c332575670fd3a4574b48c5b0e5b5132d507714930b48b33f4b0844c5a8e92ce7e93d41c3f45a82baa69a62d4cd15d4f43a4244668b52558305dcd321e448b320e2d51327c2364e5691393ac1a62d4fd1ea8385a4e519a1fa33465087969334868e52554d6b42445a85999a1fa7485848391256c59a2610941d3d0674fd272b495b1d630e0ad34c3285696a7e8f541dad0eb1660f534c6a8ad15d27a5aa0e15b33434d1346c5ecb7ac2b8bae23627a838b48eb07496a838b33f43f40b35bc9399ac8869a7a16926e43c891662d449d0744c9f1690638ea7e8264fd2128687e9ea161272758c5a9a56cb49ca1a95a47587aa0e5ab5ae2823ea695b224354344fd41c1fc21ac18cd27ab48eb1fa7d859ce546444ca69071691d686a1e13724e47cb7ad23ac2125a53d1fa8396ac796e20e23615a2d246c6516923658495534cd16a0d941cf50c1a9a063af68d9693342dc65a1286843c838df2ac1328398e21e1872ce659be86827c31ce941d1b3f4c9))
(br 122
(k 8 12 0x1674e4a6813ac494d37d5d02845a8d35a4354cc95156ca69be8984e4728b58e5272ae8cc9fab489c8b70b12ce7e85b92a59c899261832dd8f0b3b06b59aa3954d43c2d22dd3905a5672962dd391caa6a3e14d0ce8f24f4b50d518e5bccc9fab4809536567226a684ea7aa8963063ace0ab13a3c9595b53909c96962cce862cca97760c1422d670c9531d9759c3323c8d30c196f12a1e4a10952e4d90c1b9e5bc1858332e5bcc2b2a0f25c98e0b965d772755904eaa22d43b4c48acb3a0dd664c5ad6cb815923cd91e41bab5873d596749d60d1357507)
(br 114
(k 7 10 0x16716a2dcdf16d2c25ad0f0b3ada8f8b09394dc3bc15e2dd6d47c4642ceb696a2b28696d34c5a8da6fab6043ada8f93715d07f30aae93d49c5a43fa3e7d96e26e2dc8682d6aeb0a8c9be5988792716f16921eb689b9274f4b7047a6e1deb6a723f4eb09b8b737c1a65b8b396b1da2dcdf4342ceb495129616e6998747c15a498b70993122a2bc85bad2868998c796b5a56143d4d)
(br 106
(br 91
(k 7 11 0xcd12a23eb591309d0a1364669661b25443e8cd5a4bb843d1318b5ad4d5749e86687da128691209d1e44a87e93d079364a115d0b4a4e9e96a8382665a5131a26154d07e92a3453d084843d6929a4492286b1e05a4a11e42ee449a6cb93344d5d2ce19a2e450a1a2d256c0ae8f26c8c72840f6508ad2d5074f571)
(k 9 15 0x41c6f832ece843ab62ccdf4342cec480a149cb191e6c8285713f412a47aa2838ef4f444c37cb393700f26fb06b49872c683a9a1374247ea1a0939b21832dec3963356b486caa283a7a378ae8ada7a1696147e844cb3b2e4cd5d0c39632d4a88fd13a9e8ba13d5a4b695d13d2ba8385a50d1514f5e510927a39e20e4e96d575850b6a1a2a29e8635391692927ea9a15b43462d8b2c65b5072ceae883987535a51692ba0d9575071b730e59c5a46ca0ea6b6a21221224e4249d2da59d5d2d2c28dec1860c44cc1ad259c644c296737471438259da536ac1874ade83aba15b37c8785a4c29562cc4f98e86859cdf24e1b1614b798d15d61cb195141d3d0e56b02c6c69b21832555141c26e8d8bb8c72cc4dcdd0d59092ce6f96b2721be4dd1b5a411e27450b4618d136ceb6a1562ee87b4e13e344b687209d284285912da625c11d208f624b5b16e5809d644b6b4e478d12d65eade3825ac704dab0a0a12446c8c48509276749d6958341d5d0c6ad62d65dd5d050ab65dcb499a17718e8f8df4250d56431c8388d8579272cc49cb58b326e30a4dd1b5a446c899ba13a344598cb8cb88f0f24e9421c165d8918516365da71973061af2cec18848b92d2cbb4a1591d2c6997306daad616a2d6544cbab21492d22e4b51b221e3659744c5dcc5acee2a0eae86684894211b2bd371330ad8a1166639855451f21e8681873f41665a8d35a52709d32e5acc19ab5741b263d713065ad6308f2d6a8a0e2bc77a7a21e2d263907087ace31c83ba21077449f0668e927a638ae95141dcb10f23e46cb39370d941d8f16711b4dc4dc6991f11923e5e98e11e2d669c8718e878ef13d1d25a459d5141c5dc0878ce5ac8d99a544891ba6393706c9135a50727db353493))
(br 90
(k 8 12 0xaf2b213218546cb3ad69385b44e9635ad0705bd074242a45ea720ac9be8d8dd1d611b6145245cb6a33230ec19ab59c23d6331c9b85098730ab7b56d4ade60cc28bb98b306c3a367482e49d0f2cc874a36c1846c9365d1341d5d3b420e2cd1b21e0e92da62ce2a0e1832da3b464a0e558524cc9690793a4b3a0e63860d691ba14235231660d873a42dacd98b30665d1341d1b574fd0b0b0e274172b8ac60ae9696d5632c231e2758760c1a7312ae98d31c61c61d8f16eb0b5612a284c796b1da1423a4598de2d2624b086c96963c58d6b1da47ade05c88761c9b9be2dc306b0861c8d5a430ec5aba83a261d61d618716eb0b2a614e916d065167585690b4a6e11eb0a4e31663c62c58ad61427682a4751da2c2256010f6378b096ec78748b7336b5b4a30a585955bd074253d)
(k 9 14 0x1be31cb32de60d1b2d619224432430665d895649d41c19a44d1b11341cdd57437c31c6f9371ba2741de2dd6f0dd31d6b424244d88792a216f15d2f4a10c73750913717ab4a0e9e854484863847a124e9be0448bd5a4cd0b49be84ac219a574b486695d0b7ad256d8726e6f861d6947c5a4b70a586e99acb88f31d1b15d0668a12ba6f90f18e21261cb75a56b4341a6ad846c7e97ab4818e9ba364e47e849c6f9fab48244b705e98e2ad6b05598e2e411e285271724e9da83aba11316e564df1fa16e1ad434df5a431c156284911091b24e97a2de584fd41d3d05b97743d6105b96947d8b26e26e3646f8c716e8d99a0c1a0e8d90f3f460c8996b2ba16918ec5aa216943c6f9fa8688d88f16e41c3b93d0b71de43cfb3b54d037d1b2cc0792e436ac196f49c9d41c0b59591c4c7127275071d26e824ccd15d1675446c9f6a6876861c4246caceae95115115217a3b45ba123656f2d2838a8a9a9eb0a0c7122838e909d11921e3a48d84dc8d9f634c8796e11b1e48999266a9a29a0b38a1424911b2375074f446c8782a58313a13ae2a0e09d2365854d10727cb716111b21ea6b1e7e85754d0cd2127483f8ad94d2d25791f15d11e63a362de4cc16e32561312b48aea9a6f859c5b9be1771ed0f3f50d65495))))))
(br 131
(br 174
(k 9 16 0x910c9424332488c90b917a848674c91d212244cd127a12e2fcbd6a45559427430832ece93a6483246393a0568f263a72b6825ceb0c931d090509925c85241d6658dd5649d0dd2443ac638e19228482e4b586327431d09325851d40acb0a25c9137411e5d89398d159172878479224e9a2306172b182e4915642eacf85c922849be0e92e4d593d3522c62e46489d1671d2d4a4e0ba9723745ea7224e4eab211e59c25ce90ad0e23a4b28ce91f2ceba9ba8498e4a83748d1133224e93d0b382859744c892441844e8b38b318e3f4c9292b68c18694ce912c686748f96749cc71971561c1614a10c29912852718b2da614164a12350f185185065c3c8c6c293a5085bdc123e59c59c95047b8259c8fb4eea865cc1aa23868d8508c22c646c60ccbaa24a8da9a560c65d7775c382c29c969c13ac29b572d99674910bf1222cc23cb38b333e1668791a78ab208f5946344d9be47cb905c96737c1ac479672741a9224c293a2e58d0274b389749c4d8b70ab0ee13646b4ace96511f05d8b959da70cb11e26c4ab3aea92207926c1762ac4d8d62b262d1f11e4a80791021dcbb25c5592a7496731d0935416e624892720648e97243c93949c36a354b29d2b185ac594c6b3a4f4d51ba898354c49124e4916a412a2fc9e8e9352b1861ce93123065dcb29368982ceb29aa2ce65861cc497559c74992939720ba9c5225890f21b538ae0889b3a47d490479be0dd1beba8b921c62cbf4e4056b923c98559cc95b4b50c70df1e45d8254ab12e08725ceb0bd15a1922dc558b9254c742426c0c2439d612a11f254971566385bcb91a232e5bcc18da9a7564d543c9d09507916eb38665832de9e81c45bb322e5132d4f5)
(br 156
(k 8 15 0x5d4ac8137424952c6ba8b1aca4b812ab29725a816aba8f105aaea565991e423e5a92514a588b68b914a2d4664b08ab59c594b0a3e5f9962ce2fc5a86b56d212b08ba85a8a970421eba96516a18c54972cb824a5d4b914a058ac6928b19a9595ad1b4b292562d7534a18eb29722945a85d5b31fa5941b47ea4ad6821ec5909595992041e4478fd0b51ac62cb0b563525d4b38ba96131a929724a81223f52529ab188dada2ea84952c185b44955925c5f8b556cdf0bd16d05ab52755830b196a74863aceb294d031ccbbaa4482d48b2b22eca89d233231d1f1092da67c93aceba9ba12218e4e8568f21d65f862d630bf5b47ab56067c5dd0f6949d564b098d0eb2c62456505dd6743d6d23417633258cc726eb28306b691e59d251591835b45cc2ed6d17430647cc72ad7549c0f27a859c25cbf3ac63aca1662fc634594b0b06479674942fc78836956585752e4d1)
(br 168
(k 8 13 0x1673d418d2e5251b15942e53d0fd2fc74ac61d2794c297960cb38bc98569db35d49e9651d25c86a8a933a5e4c2b064f4c8a4a167255651d2d4a4e14a5d4b28fd02e5753450f0a90dd6145c9652451302558969469cc584aadec2830a6a5671d2d396f0d533a3ad8b59431c1c359c358e931c75b66baa123123a46a8344a517219d31c9516f32e17969cc19972de878e99972de197615a731c9d5d434ac59a71365bc0f2938c917263843d9d2de61430a254d508d1662e4d16949149559)
(k 9 18 0x2fd6d0b34f45b49e82e4bf27a92ac62e26142ce5a8c396f694354b79ab306c6ada34a1792fd8d4952705991b5b4234b681423c464a4a2d4b117e3a5ab1491d29eac627a634b29671d21491523a4a579416ab896531a17932cc6a4ad482c65fa922a4648658d15e4b3ada939fa1852ca488b68c92ca5a83ce6ac8f23e6a8ce847da72d463aca2858d06a97e1836740952dc5e92e3625a9d2b28b682dcc75953d58c1620d52c25a97e8f82fcd523c0d52c25a8eb04796a3acd8b5a5f8d898b60c08d6346a5b12d4e95941656c46d0658e9614b296a0c737c65b4a9eade8486f8b184b9a25c81d2b192e3240d668a4e638939d611b152898749650c22a5270bc9996bc6fac60549be6bd6308f21e8988b2ac730eed89671910aa274612f221e2842a8f22a5272e417a30840af22e4548c29793256d0c482ceccb3e4496d37cb19ea5a9590cc8c71aa3c8a91d21ad324c48548bd1a21a293af2b69fa0b511e59d2717915207517a345271525cbca1d61723450f56413a6897914a38210f704b3b12564bc9aa03245ca1e59967624bc96ab69e20b79162363229b847ade50845b1a59cdf04791f16f30a5b48b18533a5b5d519130a1dcb72ce6a84484dcb79425b45bd1f1c421c4b96326e9396737449c2da4397217216e8d94259ccb2d426e58c5a9d247cea84dcb189b96a748c92dc192ccace63850822c4f4872856f2ce23ceb42575))))
(br 111
(br 173
(k 7 10 0x15113952c1ba2e465c52a969cada09d0d55ad510cbb1a39539564cb98d394638fd0c282749731d595441fa31d6d16d53cc489167cbd84e98eaca7292831a9c9d22f6668b2a9614b39423d9716631c754b552d395b44e59f31a9b8ce96d1e45a89c95131d5946c1871dc46b1a0599aaa59fa27a5341228691b6147aaa289832ea596761430a31ca55646947296b2961894dc3ad8718eb7a7a1834e56506a9a61424b8dd0b92de638eb5b509)
(br 166
(k 7 12 0x2263347a8a897510d2dcb382a2528cd1ea89a6ee08615512ea9e83357505996eb184b9672eab69ca0972ce18b25cc7494b082956329e5b50d1a71395b51b02ccc72c287859d4f2ba58cb6a1a35b561512ea5751329e24a58458da52ce2dd392ba8691b6ac46c5d49c9516dc5d4b191b21a5b8a8ace0cd46c12289aa29bb821375442a4a49fa9e8c39671872ceb69373958304e4c75b45d42e6a884eaea9ba2639533)
(k 9 17 0x19a0552e5390a93123325e5750cd04b8a12e466aea1723355d46c624ce96b0c74e50d58c334266589ca3f43f4ae9221ca3f4ba91b2ce54ada0b908d3549d167236494cd1611892ea2ea8d9252c41fc244972e4e507a8e5162ae9751ab18e92a72ac812a509725b417246c4693aae8354a111a46ccd1753f513063aa218e52c43c63aea0c7544a58fecb8624baaa25eca5863a36c185d49d11b21ab68c498b33e5d463a12b78b390d02d5375d5134cc2d45d465ce52a45bcaeb5206396a2a5750b517224472abac494915d3325acba8ba8baaba1b7624ba997545830cb9612dc5d4c74cd5905cb3216eba8a8a4a7a8a88b097543c1375d5332a25f859d750acaea46d372d5132cc1722268daea2ea434274a7b4e2cec5aa22264242e575236ae831a89b6621e31cc3b163165b444d1b5744247282e46aa1e31c6646aa12226424b6a36d9aea2360b346d131962a45289d544ac84eaea4242ac86a7a21246c59c87aea2ea62d252e47f52d9715d2ea5842ba2b2a8b125d50f14b0d2b166355149416a395591752ba89a361672c24887496731d0960c2daba95105caea585591510749722b22b25c93a2d57544d3325d850cca26185624615592ca48830a5d5592755116d31244c3a51b0a50cc95922474a26ba96a19758cb684889d16d2b22b25b4b1b525aa1a9c8529670151244a56350d2ce17b12e2448d0eeae848ada6a82ce568bd942ae8b38a15b4b29ea0da1fc4b8544e9142e589b8972ce2ce294c7063ace3fb5eba825c4db0633e6a463ade18e26e31d831512ea59caeb2e31a5d474adee081d44a94218e52831c50aea18e1fd5d2b4771370ad31d3d615093742ea5c8baac22ba4e4ba8b3ac2c185d48f5bc2da4b823cf562418e2a5995d4b086384e4bf62c5956160c2845d4438ba94247ade8482e4848a90bf294564b56242d539434eb)))
(br 141
(k 9 14 0x25c898bb95b0e51424b96a05293ebb95b1662ba2cc334a55bc58c575592264b922212072966b1aea17730ac68b5564898fe2ea5ec0b565cb95d4ae8cd5dc3a4ba9bab1856cbb98563423d751771baaea122ea0a560c5d95d6142ed7719f56d5931c1725d44792e3341763445ca723f43343c8d1224334a55dc14aa58e93742ea5d85b466aead5a9a16a0e952ccc9fa0d55b4a6852d7732e5eccfa4a9c8615592966455156d4f0fb1422d42844d8508fb3546593e31c11e5ecc70e9142498bb0e560c9718316e16e3f8334771834dc8993e03bb6666de735660c60cd5b5e4b8748cd0a113a12a28466a6ec28929655e45e56d295770a8aca09c93a3eaea1362d4ba9d26ea4e16653452844844b1a60c615592445b460cacaee5d42ea3c8cd294b5052ade0b32f2534cd1520da2d4d361c2b65a97721c2b23345aade1fcb705d5852952727c2ea848ba94b5b4284ac82ea4aa124e5d535208493a12a72baa6a47f634614a598d0d54e4ae8574a6b0652ce524461c5d4ae9830e9295771092b22125d45dc93ab24389517521274b0a16d1754247116d2ea939ba5a92e14d5d45b54b10924e5642722a43cada2b6ac8baa12388ac9392122d48f7540dd3a55d0b10dd3a5396a456ca696e0c28a916ab696656c1e4548c9534cd31d1f)
(br 181
(k 8 13 0x16d31a9c9511634945345bc558c716d272ada127785b97518759c5bb0a0b7615a92ea1663755905996e65c10e658d561c18561c5b8c7355755b5330dd02fd8756d6d2ea02f56d31d7530ea6a721ca1aac28c2ab20ee07f15a4393a1d22ea564b39aa639ba5355d47c0ef31c5c8e50e52dcd50d508f15a58cc716e2ea5ecb69633ec72a9a878b78564d524ac6847c99b4e3c4b78b7b96ba9990e906a8b5574baa3e19615d6747d8baa3e6a8848b53a49f06aa125b459cf11a62d4bf37527)
(br 101
(k 8 11 0x1855dc6e9e21aa2fc33212e6aaea4fa666ac14a375755bc1793356f06acf11fcb7aee928508bbade584728749650b52242eeba94a849de18723c52c7f3344e8b51ca5d47516a2ee728fe04e9a21e5775bc344a782e575272b685b55b1ba3ad0961c870e50a52d4488598fe5b84e4ba93a3945d5090b69774e50d0bbaca2b24257566456452d091752ca5b4bba7229672ac24b86645a91234452866479275771ba17e25c2f25fade75aea0eb6653949d1f)
(br 211
(br 71
(k 7 15 0x24a5d48991f18e1754947e9390ae8f12245c9393545bcb186aab272a1e0c5a1e728972122d4788cd18e2742125a91221e2b28f966079564528f52da424975d4d50cd2a22ea0c75d497424e90f102ece525d272de19a2b25989394f31618e5d8ac94f65c975452561453c8489298e1653a4b69de2de0d31cab69674e51f56c21e728b28f52ea24e47ce54e47e9d62262dc638ef06ad755e458d4902cd673553943c5742ce3954f1755b53947d4d)
(k 9 17 0x3752711f31c778bb9a114a8782bab3a3e3bc22643a1ea684f8b69663bc528e54945442ea9c8cd494424495772de6145a8b905daee374c749c18e668a90bb91261452a127783345a93e0f2374ae94d2ea63a3e74829477139434ba82b47714a53c2a24245d57713a528dd12e4fa4e1775bc4e4ba8a519a9385d4b5352294534cd09314ab398e8f8294a689316d13a58cac9666381e489aee2cc8712e87811f2d466aee4494d10f2a2529de6a85f8354639d249585133025aee16a4995b2fc544998b544d3707294d26d0f0a91ca2442c6928fe2665b56f2c65d48987e8baa26bb85d5332dec2889a9ae389c8e52261632de5d4fd272d083988b226c2b2e87833419a8793917e72ada13aaca3e59843ccd1755749c96302744b9aaba884ac2495851390748fe5d4d51756ac5ca1e2ea4949c90e59d97043d61334ae93934421eba93344d770b6a72ad81aabaada3d4899635348907e93943c6391f13905fa726a85a9d23f40ee1ccd51fa1632eac6a4a668e55dc0448e90f25a889a6622687aea6a8ba8335590c749d51495851251faad8a89132c61633942cccd22687a9a528598b7a1e2fc939d65b84245295a0bbb1a92ab61631fc868eb266099a9aa8a260bf5dc75a125b8a88e90d5a9630aa88b92c69298e16353456d093bc0bf5d4d518d2de5ed2513325c4948986ad2525c5d49c8fd0335756347ea4a52aee2722fcdd1d6938528758f514a9c889a9a0cd5849c9970a513919acb9135dc2cc2cd61614758ba913534b70e50668559ca59aee166a69fa15916e25c891fa4e4728b90ac93a3345c89c8d119a166cb91322431c728cd2ce528975dc1e44b85bccb99a3c4890972e5850b30b395a2cd39534d543c67))
(k 9 16 0x47c5bc8f93318e938938c743cd55d40fe244878c75452502e47912a87884a3e0aea3e849d2584306a88c18c749d2525c2da9c92502f6d1aa2a7909069a4a424c74dc5840bf61d6d4e51f56c16526e5b4bf24e0f2294568ba90f2c4d14e4eb059d3943430e5b4c5831d8735662d674e431d5d47c0d5aeabc93959c2f24e54f0cd5b4b198e878335131d631c9ca6ea6899811232eac93a5b50f2121592124b884979336b38c747d750c70acaea12e848cd47ce90728cd5d4274275590c753d5149421244cb68fd4cc12e63aa2ad8eb1752c6544545671134dd4d78c42418e9294a56ca684e5590bbaea1775d433448a9aae834cf514a4f49719a1a63fa9aa8a2658c5d45743a56326609f172ba96122452aee27275a120ad8598a531d595442ec394ba8fe1ca48ac692a6e1775d4b0818e25c5a9aaba85995b2eeb094d4cc0728b9354975d45dd4d166ae80d365c68b322942ba5b49762cb0aee31aad8b6a9a9ca3e1522de58c5bc64aea668b18ba97b564e51392ba58cba8d51ca2725d45d4fd0638d53f49cb2e44cb30668b50cd5857524a4e4890899aa24a668e52957702249d1ca598cc96f1f62e472aee0c197535a23ce52cc394975845d416629559545256142265dc729aa434b0a9a0479ca16abaac24e4eb43c0d55d433463a4ad7835e4dd752f6244d5011e489aaa884a9ca9292e09f3546388989b24a9b86a812aba9aa3f4275255bc9c89c8fd6641d227d7509127292a6e52821213a4f9aaba85d4cd4949c912bb8eb49cb7))))))))
(br 134
(br 143
(k 8 13 0x2966390f154528604d31aa18116ebe8a12a4acaea2ea564594629a614a16e62a36c082854f2da1aaacaea11b11e63ac6e098714243d751aa2ea3f8c91ba8d88f31c34c50827cd31ba8d8c39425b4ac9a6478ee2ddab0b996e3a43a44e8cb61c1923a5872eeb1831d591d2bab2a90830263afe32c34a2b49d16e2a4bf21e1756440c75d4975f425c6545b57f31c31c7716ed29a623632c196d292209718e3893a304dd4e40dd6245946289d324304e960418a9c86a91213a648488c7162304e916ed484a8c50b71544e45b93a08f3022dcd30d34e4916540d511e698b718e90831c5fc25dab59c6057734c911852ea4eab2ae81d69c8891522dcbf0baaf210e2dca943ce5)
(k 9 14 0x58aea0d54e454a425640c1375813a4574528242b1b7e12a1d4929756ad8114c3a415aba89d18258d21179302654ba854b061a6ada72b58c186a92a5645ac694ba8c9604e95fc4e4ae89c86ea4224dbf2ea07f3246eb562fa17513a3049b3246eab68d8d59593060c12725e834a489d2569a625c294ac8b13c48f17b032a568d54e4a8a66bf8ae860d4f4e4a88cf9515648f0998eb0eb575a50899954ccacaea07f3842742a44eaa2305135ecb70f12a216221cd105651b16e9c9512942f22ea60d3953c574ba8f15648f31d37187604b695914a0fe3857f31cb38c08b18e13a4315592841d2a78cf9755645d551152575131392a2ad8a89134cc970c115256426689959544a14dc6045e4ac9ca1d25652104e96309d5b4811a5225390eb2c62da58c529815f435690963099b02a89425497e272694ae872854981182ba8748a111230459dab5759f0972b22a25d49c98156d7b0891422b615956c97356d38625ab01ddab2854f61c1fc564b6b5633e5655b59d2134c2ba29e908c13a42742ce5fc3b9ab306ae922ac814a4e9120d28d2628d503bb4a274a52442d66a9829c9ba2c62c64b8ac96b06ad593064a8638b75d58157444cb69813042dc3b96732a1751d462ada30e25c5acc098ea7816eca9ab25459c5b942aca42649be175304375211ca0a5394f1060aea352a88c0870afaaeaf216631472825c639be2cc3941acd32b43d0873c42dc18960c21dab4842fec0967544df0b7384a12a4354304356ba9636a418e25cd51be58d954847885696b16eae8484c716e3044b818ea7897484594c137d813240c19423249d0c9484a8816626d5d2c4529ca5b829472b5616ec19be2a2122908e535559095059d4f2b4df0529be6e859c549be2dcc50c12da564d54e50f))
(br 144
(br 143
(k 9 15 0xa531da70294c769d1b30218246c2eadb9830baaae5ccb3b360dd31c698352508a561429589305a73555906493e16d302568fe1a6478ac86a9923751b0c90d52fab1ac22843c8489613545297518aac862ada5b82741e4c7236ba816e5dd636a458cbb99a18eac9aa438564c094f31c31cb706a8a12fa6991e1872ee59cd31ba8d8eed5825cd5ace5dc58c5657509d16323ca55f462413a34da72c627d8508f0d32ead3aca0b19ba5688f16e5298e152624648b382da9c98e6e94a0acace3249716e62a3615d0a5142baa9e2ce68cd39ab34a14a275755645ac614b70c797d2ddb711b5dd63355c1061cabb0a4e834c8f1392757d16516e315611870cd0952ee59cd32dd1b189192191604564648796940c946d810fd15d850c2ab2ba92a1870f223c4f84e8896a58504eb522faacaea3a85f4510f20891fcb687903c8be8fe9c95a6e94a639f61d219a25c8f0649fa4e825ccb0324cd2dc25ccb27403c9a29c8e92545649c8e912e5291ebe812e4e82dda734d810cb61d6109d1a61a65d4b196e0954e4648a53f4156b19d2638638cd0639872ce4784a96e6984b8644bb9612ce4a8c52dc659923751b013ac89920c8a726e4a48f237432cc96d43225ccc90bbb229cafa06389773d8762d6304393a34c638c38cb0c946c9753c14a27cc703c942374488b392e69855cd394234455c4b99230a3c8dd2755935595)
(br 135
(k 7 13 0x1a6a79632b2478b39be05acb191e7d8b36fc604438a513e1a6478936ac5db4e3225ecd386ace9b4e55c31cdf11e598b695911e655ab69cb58c19beb38b586495a14a5b8564d323cfb5f40c72946495a78860c9282dcc9594629f60b32dc60cdf65431c5b88f2ee3ec5dcc519535256447aced5ac21a90df16ed5825cc5142ca992097315390a12fa167306508b365416e5985d8b359dab564d5)
(k 9 15 0x62c3a5ab2b6c8862cad1e47d897052a722ea59cc3889624f116734662c604b18baace788fb78c2b6ba8ba9633c4b098b5ac30258dbf0df9a658c60b1a56cba82b4dd1560893c46b06694a7d8ce15b03f99234dab2b46e83a46093e0c092a1d45295a3f9f6298644ad1820b58d6df8cd1767d8971e247b4e1ab1263e95b0ad23c1f4b38ad3241f46ad673742c66ac7f1890dd294649767da3611e2926a8508a946c46cb08c753c58426d5b07f2fa56cc1aceac8d79870eb5442ac6991b0d32a246c5b8be8ab0c946d6774c7f0c716e3ac2fa5858711b156b384d98e4b81e4a535e294c731646c9b16123659cc5375830d514f69c585514cd9505ec9b3028d8ac85289b37429e5b49b3026498e2b209b3251b0dd11e63b6e11e062ab26a91b56c23d330b30acab66a96e0c095a648dd11e63b4e2fa31c5f4374548c946c638fe236544638628ab18e6eb061aa0d2a725d56d2b28d8c756d677042fc5086aa262ce61c4e4c4afa30eb097516709b374c75b53d11b1aa1ba7486ab160c55847551b0c51923548da9e3b8314c917e1666a91b2dc3ac2b234d7d23c2b21fcd307f1666e8c946c166ac9aab382eac095a14f2da3c98126c60459ca516d29e4d9ba63b566f86143ed57274bb86586594216d2ee649393ec1bec3956176334176ab9a647afa0564b19925bb821569e8bb85dcc927455cd309d295953543041beca862adac385b8c15dd6102ed633161632dc1f4ab044aea569d26483166bd6b13624dbf11e047b82d3ab66985ac1622ad6369c5ad831ac2ae4a8a52ecfb31cef)))
(br 146
(k 8 14 0x2a5790ab92e31c778638acac652cab9a60b331c479611792c2bfa1e0b734cfb604296236bbaf217943c3a4fb0d315631c7db16296b087da36c08c93341626f90f10f266c88c08dc86f90f6257d0f2548c08a5adabc8be85b8ab2ae6f8bea1e1a155c5b8ab26602ae4793a3c97e2acdf060ae69b826c911612250f6955939418e2fca5b0232430659d8d0c758cc08b698152d890c92965b5793c430641c7db220dcaaec89831be0cd3249ea0ec58649890bf98ea593d1d2d38136274c11a269833a59c9d254689920a5942878ce9a50c95fc9d254a13225ecd2b0a192688489cad39aa0bb192ab97b0c737c2ae4ea0ec58648c720e3ed1b0395572fc322c28e537c13ac898e0c117a3453d0c1394b3b4a9bab20a132218e3aac28d11e49bab232432437c838c762c37d1b1954dc409520791526985494202792a6387f324cd3d551)
(br 156
(br 135
(k 8 15 0xa51825d46986507a9593065d46b266182698e11e420e0f24d8d31c24a8c137416d3023cb3a5e4304ac94f4cc59cba8ba982698ac94b2ce7084e8df0b68f2244ad0bd304dd69c244544790790478f22cd6727a0ab3bc598c51b5c11752ce3d4bb84e87d92a2cd59574d50bbafe29e564fb27a2a4564a888b13ac18a90f2564e11a6ca85fce98acb3a59cdf2941e45e8ca9a957575060cae9672ea3c91e628ac8d484a8b35655d2da6aafa14a31418aa7959354f1)
(k 9 14 0x910c6ab23f8c19671830e09911e5673d42ee5d5c130633e5d59518305d92a295a52ea7dab26385ed790c6976c58b388f07f6fc5e55b34c6e8c69632f61b35d4b39767da9e0b112a2cc53cac92e9b82455b0ad03c98a4b8fe69853dab1ab306ae9ba6f818e2459560c2faac92e03847959cc7165244dd02c4c5244f141c1677051b1670c09751e46087e8a558cc709732d7f011e2dcfd2ae7293a32a13a1fa1fa4eb2a6884b9571a92da6043f595274e55f43941ca5256d2b22dc9d354bf0ba870ad646c52d572ce2dc9d0c89672dc10e2dcfd0b697e2dd57274e50b73043046445d57d1670b18fea5959194254ba8f26885f49b0953f45b96d0c1936a781b49b16e46c60975052983694ba8f2ac9aa639f60b392a3958b2361d22fc4a9aa0c0b1a638689223947e8384b6ace2daa586d495565a51942447e95715d1fa2b252d5735429648a360955d4588aeab2c09872f25fcbaa962eab38ae96d296604ac8b3aead298e3c84a84a9aa0f52dc304d569c16e4b8c71ea1fa55ce512226c44aba3945f8953558b07f0956342dc25468ace63a36c880d5152c393e3b87489d1525b9670d50604e92b2e1975254c70b38ae8bd1a2acafe0e21223c8b38bbab24aa361d22fe36ecaab2ab92ebe9a616714a4e814a659072757d0ab9a66a82449746c0e24a8a51aa1a661cb18a52362feb28d52443441eab58ba887344713042944e84f8ae8f51fcad1e4c73751f))
(k 7 12 0x292ab85d557354152ba8334ac9ca5d55706f94a2ccba859a665ecb096e5482dcc1565514dc0ba97b16e9b8ab1e254848ab2a8a0e11e35472841d5115131c59d611423c4a9013369cbd922479611e2728608d50dd1aa1ca78b4e0a530431c69cbf8c723c6a92212a3cafaa8ab216d18558db15250f)))))))))))
(vacT 97))
(vacT 175))))))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, true), (155, false), (125, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, true), (124, true), (103, false), (91, false), (97, true), (131, false), (143, false), (147, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, true), (175, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, false), (163, false), (103, false), (175, true), (97, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
