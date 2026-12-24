import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2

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
theorem closedS : ClosedP 4 [(129, true), (131, true), (162, false), (142, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(brp 162
(vacF 162)
(brp 142
(up (br 180
(br 157
(br 90
(br 170
(br 140
(k 7 13 0x18633230e678bd35e584b38b395e61c6f09f26cc33840de709772c26b8d507c9823341632f4cd1aa30455ad61aa17ad89615e42dc2bcbd1aa24c3549f19ec39c60f93043046f0c125c5581f2499825f8b58cf1f2378931ac408d589e8e2b06cc9ad2cea384997e3065fcb394730c790f91aa33ca38ddad62c2bf85faee2ee585672bc3e46a8cf1863661124d926136bbb0e6f89e84993d35435c24cd559cf3)
(br 179
(k 7 11 0x1666f8ca9610f3304c51952dc2146a86ec7990a62b0e1ee46cd0860daf0e11bee18af1bee199f0b7385bb5746bc16e2a5b92ee3cdbb6547143d4ddb5ec3b121aa14737c61daf624b08c3afebd8d08548c965446d9105bb761c92f5af0f70f7384ccb7e18a3d5950e4b76c3b1231261d7f0b73126b46fd991772f4d50c50c51956e4f905edbf6e4628cabcacc9ad17a1872f4b73056d)
(br 75
(k 7 12 0x6b425e708bf992428b185f96ed8839cc53041ee5b9aa26d871ad37cdb95d15735e4bc37cc3afe4983dcd71c637c384d563c30ebf96e35e1ab6b57f1831be67d5d31ea3b121c61aa6f8b08899ce31e648d73142543546b9161794bd630f361ce113d18744c5fd2f17e5bb660c11be898665135fc61d910d531e55cbf0c3b127b82f4d530e62d2f5b438e67d910e31be1da3ccc11aac7828db112a1c689afe18b35e3cdb10f36243cd7f61d7b)
(k 9 16 0xc795e2fe6f9570f30f3385870644af09b37d7717736e978d698f36ebf8c799955da51570bd07bae2d783dcf36656b0c5b5e3dd5d1ad2bcdbaee61c6b57f1d53326fb420388af575af1be5fccca8e1ee37c478b71ae798f76bce10e138c384df16e378708f72ae4181ee5e8b735c6a8df2fc35a6ed770bd2eec886bd913cd8763d891870d6b8e5e4d8b1e1bec585846b5891d76c58f0f71dd644585ad5ddaf0eb30ebfaf617f1be89860863c5b982719ee1ad6252f07cb1239cbf07b92f26c5f9aab68d885e8bf2ee6a84bdb32fe06f13e35c57b5e20d8f1ab5dcc39c235a31e62d612fe19ad298a1af6b463c61c6fd8f6bc28c5e8f762db10c39365857f05b936224d55ec1ee4d92f17eb6bd20df19217e7390a179584bf9871e6d98738cf0df24c559820d0aaecc8d0afe51cc78c7b0e0ddb1e61ca3936aeb121995e458db10a39aa6c55d0ccb42161575476242bac5837cf72c6c497963c19962d8f3125e4b1b660ccb76c4b0e708ca85fd996e4d68575571ad5fc6b58725e645c50f719946c6185f826dc57c55d0e128e5e9aa30e65435ea39a1575895b42fe67ced1b938a5fc3845185e4e1335b10af1eec486798206f3346797a3558f05e5b163c63d612fe648bc97f61c332bf86fa362fe31ec895e3040d537c9b1c67ba8ebdb3618738430ecab1e18f654dc8c1bcacc8b18cfafe61dad0c11ee16e3e4574c90e32f4851996e430444c17a6a9ee5baee0af0d53dcb726c1ae5b86490a548d6863d5d6ac28e42b322c66a8408bd0bd26c63cd53dce16941ce608609b944c16e608e297a7b8608e13063245e90a4bc6649785b837c9b63d5d066d4726c5b9b93dc26c9797a6aada2c235a3ca38ed6b62362d2a7a1c637c6c46c5990d52bd8f0b75fc5fce717f61d130d8af22f26a8bb98f62c2d617ad8b1ed786e58f584f75ec7d))))
(br 175
(k 9 19 0x2b61871a36651335a2c434e6f9572fc64cc4b2227e979615b45e41f5670bd58466463dd50d9ae2d683dc931a330e1ee61d8f6b46b4b72f53d18f0619920b362ced18b3cac79471d51e5624591473cafab3217924c38c5e4d19c93aa7bb1e35a5e4624f751cbd5b41ee59daf0d6aced198b574d5033ecda7e1ad16e574bda363322bad89ee89af21ee3aaadb160588c497e9fab6c8812eadb22bf85edb10f76243465e982182332c4afe2c6624cc8d76442f42dd893320e31ce5e982c5a7a1ae31a332c58a38ab9eed1c0218f5746e5990c9b5e5e5ad25e6a86084bcd5664d6afe182f6864d913f56d69446435a10acc8795b1346ae824c6355337c33ce10d538d1b0574e11c4604d53dd131a32fa6e45758d336634bfb5a63c46cbe98f2fed59a379463587366605675e468c735a556c5e4255672b6c88d58d5b1a31a8d8be9ab236548c69a318aea8d197a0c57543058117a46dad584bf98b30e356c0952624c68c68d1b12ae8bd061c6fb465f9616b41be8d86adad2fde5046d8f31a62cd1ace61dc918d0d50d699e59ced1470c6b36679c238d1b0e368c346ae9828983258732617e9fb2218b5e469d8735a3052f070b461ab316d78c498b7943cad79ab6340fac59792ced1aba15a15a6186f9925481a51f5a32f26a8389c25e8ae83555d26c4b86089f12e5e83885d2a4d73dd6d7142b4b1961059c9e9260d6df8b3a8e56c584254508e22b4f730c1e43dcc692a2dab184ab0e2c67c8b3b32679c23562cec38c69a327a14768d6d3165e45845f58959cf71674fcd70c93ac2fa6b5611c559c38a312eaace2ce6acbc86197ed691318938a64459cd7b5a7bada16323c6658b16659c2c4bf0c335d3d37cf51a32b66bc33289b1633e8c8d884fdc513f6c55b0bd6cd912fe3165f435e17eccafa2fa59b4607bb62304c4b4635cb74f565)
(br 140
(k 8 12 0x1a17158f27ac68e6afe5e4312e29cd66444dc51897558f342b68e68d198a3329e89e93f62c714664d55e4b6b4a0e11aed19790e2af2ccaca0d1986d29650bc99e1672dcc138c08f67c4b9c66a8618d530e79830c7098a5e4eb56c714c69ad0d5655610d50584c163c38d670e358cc393f6545e56554c33238abc93d035dcd5fc2f53d0d75b433261af233da53844f433c36e37982332cf8b3a7e58da30d882c64fcb12f4d5695790cf1aaca9c606aa7a18a589672f24b8ca97f2ce10e15e518d6962b6b362f2332b385b4d54fc5b4af06d304ab37d47)
(br 95
(k 8 15 0xad8d71aa2ae6cc076aae428ab982d28c897954d311c5182ad82f2caaaeb386f8caaaeb098a0c6aae282c78ababab09911575fc1a562d992fe2a53d18b09b2fa1ea2a58f35d5b1950d73d56716115759c3ac6f8b09ceae8618d715d2fa738cf56cc50b09ce59c6783049fab633c3f9ae354b7624574c386fd6755c56caba7e2ee1572c60d6798b326d8f0c7b167b9790892cc63d5d26c931ce0b20792ae4daba768bb8b70ababa768fe6a855cbe9ce3d438a2cebf8f2584609da16e7b99e2fa2ce4082fe4991a204c307f13611a624235610910f23f926126619f20af58410a57479714609da17f31eb0962183063c595758b2f24982c8d617724c7f19b2ee1ac3f9666a9be040ab6574c5061c9f8f7174717141527a9572feb083885f2f411a2dd5d3042dcd535d6d)
(k 9 15 0x131089aeeb68356bcb5a312c396d56c306ada7e30e9e8575890ed35656c7f7156d1795ecd997d17917956cb759c59cbf93f58c2ce6f9af33e56cb1ac217f2c20c5655670c52f289b660bc98a304ada26d28b38ae961684beb121c29e859c6657d1e459c9f90e28c89adaab8d2839ad5afeb684aac212aad8b6b22356664be8ca99113f5b589189585671a51a55e42cecf9af62415ec49575b46b46c466579045b32d1b4abfa26332182d28bf9a55ec1be68da56253d51c664a38ca8abbaa2f53107b8c555ca9ac238a32a1ae37ca93156715b0a92b60df3155d62cbf8ab95b17a18aae8abb32bcb4a08db2ab095b16157456d913f454c2caa9af234e2f26c53157454d910334b38c79eee2abab0af617a5fc6446abaa2fe34eb3b323327242ed871eee28548c7b92caace1aa5886a8c130e1527ba26ab8ca835cf732a548bd5842b45e5c31c51d566481163056af2654f71e51bf755992a45eaa632a0a36343c2d098f68dc502cee2b423cb0634a0d7174b0b8a7b87bbca025dc563cf734a65459cc7b0634ec3b92ae8d098f18f69c2bc6853f60c61d1316217ac8ab6b69921c532a7e87ab4a2c6c4832a7a9fa1c260c4a9ad09559c2f46b9eac4ac256c16719955de562462c33c70aaed2a7a2b63322a4694bd38579037cd58d5b5e89889b0e2bc588575af3127baee1d5372b08655d53542c46ab4a6242bcc38f77158f0624b0b1e6b863d636bdad03846ab1ec487b9ab18f61dc50c315e58cc49beb3859cc19ad1aad38b38f76253f5b541)))))
(br 102
(br 140
(k 8 13 0x34a674d29993bcd532a1b6aa8aa9d618a5544fcab38435c33ce11d63bc654ad020cb117e284ef355790d509b554cab0e1b6384b08a3b4a28e12ab0b2a0e128e2d651cbd38c5b8bf0cf96e75851cc499f2c6c7863c8561cbf9b62d610abc9deaa94e0793e42c25eaaa30e30eaa9b630e2aa7092a0b725451ca11b66a8354228a91e44a85542cdab2548b0bf2bcef1792fe2aed2995161554eb30c5c46d859cc575416430cc5714315a5033ca91ad3559b1991d53155f156a381bc55a8eca81bc911b10b32441bc851e4354578c32242343e46f3041bc7c8cf1b65481ac6f18f5dc67c8561c2ee5384296626cab02246f30cbf554df)
(k 9 15 0x850df3dc33c5ed77053a8e6f876b3e186979677dc5e44d82049b1526fb0e1895acbd8bcb0e0de14e67aee2c230caf2ce1c2cf853a5e2ee5ec4684d9c228e549bee18385670ed2f22cc6fafe61c8b0a71612ae2c23055516158ced1be1552ba3a84c55d0ed56c31eaa957674c505baba081314ed1be4287b9aad285b84a87998a2dc17aad9d659d5d1612aa538284408ce2dcc30574c530c6c4b1aaa6f8b58df3558903acb771437cc31c55742ba5b85b835936574ed09b37cd507b9aad282dd5b5955f0ca92a31430cad0632ce428d533e63d552be5fccd8cdb1ed5ab616e3542555d1ab555670b099e1da428c30ad3555705d15a19e428ab9553559922c2aa664850c31162345b98a15d0e4aa85b955694d51e42dc29d7905390a7685397a2b66aa7e2ca5843124aaaa2d616722cb7354f70b08d53cc5e8ad96730caf3bcbf0bcb3209fb3a7692a0bf54c62d5b1995e5650adb1618756d7909515a6aaba13167430d5b1992ba6ab4a2b65743bcbd99d59c5ec950951fa6cd6165430c5384a9da19531ebd8df2341876bcc78af2febd9360eb0eb63c6faf65485e42bac7af6b086f90a7083b49514212a5386f86f3364d85b8830bd26c254a91422c253b8610657857ab612a354574852fcef554c9))
(br 126
(k 9 15 0x3324bb3a28458450b1a30e59c1766d8cf2c418633cb1142be8d6ada0951624b9aa12e0d759c70870855897224db674bd3d456c6a8508ce8a13126a8a959dc50c184fca136d5b69425c509670cf1be354b16542bc183314eb2c42ba3782c4cf61c27e67d4125c619b60df6145741d658b0a5ed830c314ebd96b2822f4f51aa18aca9b6b092f0c3815e6298635d8517aad8a71bec881ac3e93629c6b8bf98f34e34ec398a18f2ba29d3f1822b657587725c328e589476bcc7b5634ab1b4e182bb862a7e30abf8ad95d61d8313f2be56d910a99da97ada18d5746645b55d65433c2b4518d737c584d3aba0c690e50986c285086f8ed21436c2dac29be1bec38b09da1ae31e6db2a4b98a2be19d665410c312ec39eab399203b5852b45c828d670ad9da37d85324324bd0bb17a6d90a1821573056715d0c130cb90c1172ad81a351cc338417ab38db57419e549da0ad986b197218613e57cbdaba60b0a4a8aeaba55c5f4b359cb08b398558c60d5b0b1ab6c8868c714ed18537c34e615c5575671e45845843fa8e0a912e61ab616d65476a7e57413f574abada5849f0204792b455ca39521524f9be6d92f31456c2f4608bb36c36d6106088b6ec648578c292f2cc2cc5d99258ced0c961c38ac496d0956554159c3245c9be6a8628a3594e7062b2a0c51870c56556739c6b84f97f36c13e6d9aa6182bc608c51863acb10ab2c230ead9b635d6b028c67ace2ae5884b9b630ab098a2d624c18a58811e58b0a5ca8e36cd537d19)
(br 96
(k 9 17 0x2d60b75ac2dd5d38c3acc504daf6314ed04daf66f8c38c31da2ba34a7b8d29da5b84295d5b4629aa10a614214538950a13b40d53dd6d574b704bcd530a05b37c852ba2f56d26c2aab69520574eb2f44d88555457459c979da2ba5eb0a2aa5fcaeaca2da51c26d552ba6a86d8eb2557b06f895167574d506b98609b214ed1d62ce6fb0a5955f32430aae93d2c2161332768c91be428bd6155f0519daaa8bd859d7b574950df1471beaf8e206f84297b3b5852aa46ada11325e7686492a1aa56d71064b3e59c9f95f574254ae94e0c91b6ae97a5b8aa82a8508ea76876859a8e5546f90a1a55545ec85654634ab8bd94e4a9521562be598df0b30793b411a599beb389f89faba37c37c9f15d584db1552c29782dc6f2be5ec950a395744c5552f29cc539c27cd712a39c3ac9119e628b396e30655c09156d3f36da509115a2142b4db5b4af85844995b1cc4d8911675b4db314314cf0c51ce6b84a9d64582ba5b8cf314a71aa2da10aaf96517d0a91832c4db12662824cb115e2442c46281749119255abe1b615f46c1610a48962457c35660c895b55d24c9b354df0b70730ead799904f4ad92e1b49b2ba6a9570c28a958454d312b6574c52aa0b756c67cc50c52ae9884baaa2aa44b4a0f211a34a3ab4e354062574988ad69c5490a1a52baaa8ae9aa44ada7697e0a99b6b286b9550cf5945542f69ead6718594c336cbd14704bb0e718b28a75ac4fca39b60b2afe634db30c95061d552c27385549f94736d6b314199224bdad62d6799aa09f28e6d89319e1472a4b105b5471c1554162a3b0a36822b326a8498b119d0ab6642ac4bb0a6a90a332468346abaca314ad37d19)
(br 84
(br 170
(k 8 14 0x5396110a648bf01f471324b098618936c7b8e118934a3897b0bf9b64db62618d28738d71de4daf207b85fb12d8b4ab5833ca75dc15330a6b57917b5adbd5841ce4582f66d9ce5384597e4297a0e71c22fc42b0e0ef085384c95ac0ef5ecc930c950db1ae1b637237a67d6114719e1561d65f8e736c855e48b1610bf08b15e7390a0bf36c58c979ce325950bf192b585f98b1ccbd8bd9b627ce719233c0ba6d9d6c394e0bf3cc5e45eccab7ab0986051ace13e21449a266481bc852c21861f44d9926d84285d08b2c6214db39c324738738db1746197e6f98a18a1ce1b45d362064af636ac2694ed)
(k 9 17 0x568215672b617eb08568bf5b4ed17b077ace56cb092a1dab6992ca830c24d411c23ac738738bf36cbd0ad17e15a6d9da06d9ce5e85e9c20650df2bea08378f256992035abe10e7783995a5f8598e70ef2fc2fcad1412b65099e11b66c3bcbf089a8e4d83c95a0b690e568b359c0f62362eace509927690a042abe634bd9da0ccace3dcef0ad87357ce71535ec759921926b8618b0876b1e56cc90c921459c2155b2be31a1872155b2be6483bdab0c963c3dd5f5854138495614204768c2af237ca3afe37c37d6730e2f251d3f15b58c1da10abcb7a5b5571ab2c6b09b607130c2c6429da4a876a5e19d147215792ce28eb68a3abe1bd5e4caab61a756d8744c59c2156d2ae2daaf8b6ab62aebe842ac21ce3ac4282b451ca990a57d7937c44c56cb0b7a76b0a04dada2b45b4850ef2bead9da2be2b4b089f1de6185b4791021362bc8537dd506f8214df2b53119d5b42b442ace1b3754a996d584adb2a2b61be306b695b0a3a267690a2d62da6f8e28df2dabc8e2d299205d5e43cc254e71bd36d610a713f33e51cdb21455c1b642a8e37a55d6137c5e4654bc9ce10a6f95a8c8648df1611be2e8ed0730db07339c8b2d61b66f818cb68e6768538459b60e72046d9da0db54cdf69c8505e48b39c9f0b083adb31debc8c39861b66faa61792620df59d61655571672c276833c6daf20e22b4c31daadb7a0855e45e5312da10ab183b48518632ac4ab6d297e6286187bad62dc2fead9871892daab82156d34abc89f84f98955cb0ad66d85894e2ae69469d6d3b41ac57cb090e2ae21c55cbfac26d855cb69b658854d8330c7b9be14e1311c25389216606f36ca717e5686d8afad6b083883896d55c3bc38a8e56c5b4b3abe0de57cb68db17e5681ae7babe27c59cbf2f6b0986061acee198f16156c5f9da06b2fc2ec5b8fa429922a61872ce6183e8ed51cc92acf5))
(k 7 12 0x4d8578bd51cd506fac2b385b8bd08933d771851c212e185625671131b6b69aa2ce36cbd50455436cbd18a354a10254c33845c8a38cf2f438a5844aace628176b695f2f6254ed16e6a85c8d50ad16d2bccf18a8985e84d9722dc584d298a2aa59c56b1230ebd9b673827e75859d611b66f869c3795a2ceb09ce628628ef0ba779be8d87918622c798af24c5b4629b62dcd50af1de0db314eb2f4bf))))))
(br 163
(br 90
(br 170
(br 77
(k 9 16 0x23617744d5d35a31e6b5951993dcc79aa698a3774d6a7a35a5dcf76c41bedd97f6246ed950f75d57b069ade4bcba834ccd3766faa660c30c2bc2bdaf1bec18334c98c99ee578c19be5586faa61560c337c3345195edf8ebafe63d7b32c6bc3547089117a5586f8709ee0f73846fb260de508f90baada71b0617563cc18ddade1c2c999754c314c19ce1c231e7184f87b0e11f2378c337c30cf70cb1c61926f8b78df2fe6a9560af5d4ca9b139d7b1f454c156c9b7607b8ded586f9932de55b061c20e137cab18f182718579aa36269af68c85ed1f2fe2fe7398f08f23e6fcd356c1c36b57f15363c46c61861ab654d930b69be3ac738164df19217a6abca1da2549087590ecb8578f73846ad2f60c1826f8c78952bc8f813d3d17528c90afe0e163c1aa385c76fc2ad7f3dc4844ab2ebd92e0e1b766842bceb1c35b57f0ca8bcb867b8b69975d4382625c71c747d990ef97f76c38abfaba35ecab56c1873b1e1ce2ea382deafe3828f98f56c5746f91f31eab8d98d29c21aa385191d5306b6ade18364cd581aaccb66b78c1b7a1be5bcd316f0df64cc10d5ada2da6faeaa982f2bab8e38e2ea6c59163c08337dc70f75e437d6d6fc3dcc8ade19a07b3ac30c5b4c917aba9461d62786fd6d1bf2acf75fc35abab2e0cd60d1f5ed9b)
(br 143
(k 7 10 0x15e708d71bee28e20af0eb22ce10af37c850c1b7a15e4645cc8b6ad610bd99637c314eb1ae608384b099a69833465cbd99e1866595217a6b86b8cb2dc56cb586f9562e6678cc9d618f22c6656b35c33475af67085089534d75)
(br 176
(k 7 11 0xc1acee1b068d9732d635e6e59b16b1d6db8e29ad3aa655ab17363c22ceab0664ca99967197333664ca99d60ed5cc54d956ac6f46f5ab5ac196768549ae19321c7c9d52ce6f8e346d970d5ae63846f8c56aca99562ea1be628c78df34c5b99627a55ceb16f1ad3b46b8e31d537d1b1732a6b5b662d635c5e4c79c632c60cdf1d516b1965e9ee18f35c708d56ad19)
(br 187
(k 8 13 0x64c5bb4a55cbf8dd9a164c5fcc9b5aae8c98bda4255d951ad3b417aee9bd5ac30457860860ae6558304ab1a6cd83dc1c67b97aaead61ee34c34cc132c3051b05e8d3644608f75edb11670cb60c38c6f8eb0bd32cc12d61be32c2ad6b3dc37c6596b34c334608658e13dc3dd671a6bd8558d719e386718df1a68db121664641ee5e9c21c25eca116b1ce35c15e5591b38cb70cd94224cd311902f4ab3dcb71a6659aa0cd2a4384549536fc2f6b39b10d6b62cd8df8b732ced17b32265d6b0df34d75)
(br 220
(k 8 16 0x33632c33c6f8e30bd35d1b0d70cb334758d7196548e122c44b322bc37cf71951be69b120de9cebc8698cb97b39c34cf76c475864cc197b6645ec953842f6d88e2b2659cdf1171730e12bd992363dc6988d9bec48e20df32c678e71ae2ce37c5ecb399a1be3b4cf05588937ccb1b11921d42e9ae548648659ae2f2758bc9ce2ce0b2659da5b8dd8a90cdb625b45ed1737ecc8bc8b3ab65ecf91790431c4bd3843368b8df99331e67c23d7b5e45ecbc9be69aea1da3624699515b31237e76cd885bb2a3ad7b1bc2dcca8df8b732a37ada0de0deca8cb9be698484df314c115b1a63d46cc5fd9f38c19e7199604598a7385ec71a42608f50af1827586ccbd92a70b2a1c219eba85e9d60e12bce30af1c66591b0438c7a26cd8cb34d790a92ea5b429ce112115246cc50c5304334d337c85)
(k 9 16 0x684c10cc95d30435c7197a0af37cf91eac4821cdf1aa35c7f1d50f7332b58624ab1aac18c49d60d52bd5b059c712bc284f75ec2feb58d598f56c8b07559b5ecb3875b1e2f2c185eab62f66656b5d4e117917b6545ed8f0e116b3dc6fb061ab60c3dc57af66bd8946412f0ccb12d7b56b596f15363c32cc78509c2366718579ce2de75af62ea5accc9ab17b32c70d5b5fcb706797b77c3125d4cd95edf8cd9836bc60cbdade0af56c65b1e6987083ace11c6d88d5063ce3354668334e316e70866ccd3ac6585cd6f33e6791616b0b9aded8a2607323c67b3e0e15bccf90e12219e258d890e55d8f1be69838cd546c1565b8cf19916e6a85b9f234c56c2dc7d32a0892ac7339c2aceb3043847756b2f23ba3666fd7b31ed28cf8bcb66cc8de9c51dd6cdb10e319737c69821cd31730cb2f6c796e1be3faf2d6aea13d19a654af19530415e658ccad6cfb5a6557b17b63c2bd791a52d6ba9c63d43246a9ce5b8648ae9823546fada3326b43d463caf44c5e82f4af0e31cc9506f17a6688734c3625e8cd1be1be6982f4e3355191db3aa3e41c63ac6f19b1d62aca31e46ccb598315619e38d5b1d6578668cf22c1bc4a88715b2d6899a611612a578d32f4e179485))))))
(br 115
(k 9 14 0x332d293f12f5b46e5750d560c4d8b980faccb4a98b262e6b3835435ca360cba8d89891835d53d1832da33260d7516f64d3107d27ab0898868d315cc598c5195226b38b38599aa1666f8b698a19559c628bec1956113314b38b316f26c30d6322dab19122637e695310d515a44c62af25843b444da34f458c3b56732ecaa622ce1bb6e5735e46c53d06bace4f5a31a15848b0d32e65d40e26a8bcaea2ead2a262ce17958c58d954bc5189eb4645ada12a28c6c458da34f4bc9610bc9954bc6acb1b06b684f5d50c55e4dd86997518a324754d55b51326d9b1c50af65419e50aea0e2acebf826c26db938ebc9bb1792cd755b45b438ebc86645e9776fd675d59106e5754bcb7862adab98d88cb97f2ea4d9670a1794664d89a5312d1a7abd86c46957960ccb8628bdaea2fac1ada2da2dabab2218a65c38a62af25b4644bc8eaada648b698289835c6298f2de89ae617535c60d5718a575610bd8c137c6ba7a7585e5750578c30af306bd95a35c654d28bcaea3e89f8af26c2f2c8860d795d45d5675b4a31b719b57c2ce705b92c2cf8cfaba1a5574bc9752cebf8d59631820fd8f65b95e06b23c459a61aeb0834c6296d2bc9b63d131c11c532ac18c1ac2644645671955d4951a514235c59d754f55b)
(br 105
(br 122
(k 8 15 0x9e9360b74f4caaf61795ec55aea2ea5b45d5791a34f51b07b10e10e6189356c5ac48464cb59575f5613221975853d2da32a5ad730f72da16e9eaf618663c9e92156de91310d19b17355b2f25b4b085e9892c29e8c893d1c55b4314654a9936b089eab6d586253d2e656c54d615ad8104a97963c584f916154c3e56d2b60d74fccf9167090e2ea3e4b688b13613f3e55b27a0da3dc47c9527a22cad9c24983d84884d8e228487175254bd0f710e24c2deb096d16f4f41851323c152b096d37c21c4995e2de45857a3e618cf8bc82555b3e42b6ba957312508f61863dccf8cf90e4599e3462ccbc93117d58464d5323e2eab682497a07f64d73067ae645956cd8468f91921ee0e23f93f2f4cb)
(k 9 15 0x1aa1aa5d56b0d71962beb5ac24c4584284b5b469e8658ab2d6b9818f23c9b1ae22d9b0d732d6d0b691ebd9ee162322ba8be8f911f10ad29951952b46a9755e41921065aca9af247c6518ab081d4f71832f61367bafa2f27c83e487162baada0b333c6182cc8f3553d37c15b050af2d1aba5cc18957495584c8b8a11e2ba6651308d95b19b2ad132f6e28e2962b68b0961254b988fab65b5831cd1895b42d659ac2152bc9ee179116b78cf15b236c7a2618f2545096d332588989892b6072b085689510a40b22ca860c89b4e226ab85586a2da988b6ae656c0d53dcc1af2162b697304d99aad87c99944c650d508556c69d6d312c8b4a071c4d97ad19910710389665eb62d29614f45cc26d3d1ab4c48f8bd8f971d6d23e3229e86556d6bc2b45ed3d0c8baab6b2e56c2cc9899119147d7366c1aeb695b2623224a93d2c463c66c8f16d47c5982f45891b63ca992ab08549992da17a284568f90f95b4162b6b72cdaf2ba9c20d70f724c8315b54c56c7b96e1562bc56ccf19f57d135e435c5d4cf0ab2bd731a52ea2f531194102ba8f7036a6289819e66af2ad95a5845f45859508dac2ba85b9c156c951750ba97a715791ee2cc31e156bd93647817a4d9626b856ccf15b67c56d5f15e89ada34a6242cc4784c42ac8f6c45b989694b5b462d6ba8cd97b5b46bd6108f0b135d5b4f4e3))
(br 140
(k 9 15 0x5b4cb1a53ca4f56b1365e85ccbd2d6619ae16627e6a8369821aa13d1e47b99a34a7c936162182619961a313661830cf93dc6949e99e1a5314b10af0b38f2cc9aa2ce5b49e982bd859dc50c52f2d28d2a7a2c2cab2632a2da5e5a51793e46645b49b3556311f18a5843e57927ab59be31215d186ad8d19792dabd85e4b096d3dc1ae3898f3dd5d17f6658326c19b2da61ab65ccb59162da2f4ab714604624cc97b0ad6456d7541c53d0458952da12abdbaa0f75855d16d6659519127a1cd1c41c5732b66442f56d71415d33c712ac2f227a2c4bd1c5b10bd35433485694e117b3ca17a68c3cb5a1997556d0b183897a3326a8142bc99a7e8c8b1232844d791995fc58c60ab617f304f71f42c42f4cc9aa3056d09b3461c42f4bf859b466082f45b98242a7ad28336e39815e4c89cd1cd5fc5e43e9cd56c0b14fcbd18217a7b97b5b44a8f29a317b17b3dd6d0b3adabf8658bd19abc85bac2aeb8a09f1ae584e119e0b2588d5654e3)
(br 160
(k 9 15 0x17d07e8d560da50e12be6b55f32e3327087097a17a7aaea17a6a8589fa30656af21635f41c2ca8c99961c665c7082dd971526595f5d454cb98bab261fadd95656d7959c2f2654fd1751992eab9b121e53aa38d7565c664755890f57057d0a93826645e5a3695311ad19515d2fa708fa0eab2a7092a35a3846ccbd0bd3f438cd69d565d751aa0e11fa306372c9abeba8d6afa7aac20e097969c1eb35ed2b76c187aace7e819e2c51b0899da65b1e11b56d7d2e6e287558331e1a163dc50385c135ed298f2f2d38b3b2a6a8d09c5058b061ae8986bca93dc6ab2a3aabeac21c11523ca5e9ee6b41ae708cf1c13547aa263361aa9f89fab61d566d630d19b966cf759d89075b2a2c61ee1c6588e16e435c518e305b89b224f76844fc7258f694bd06e4bd3aa708ea9be372768618c91ae7595219617a65cd70c937c5cc6f99e1be59c214cb19e7682f5b913617a35cb138dad5d56d1ad3322a4254d29c22f4718b191b2b6678625a532c34ac496135c0cd99eea8cb0b69c6384bd63c38567332ba8584ba87bb12b69993553d)
(br 100
(k 9 16 0x1bf2aeb6858c951ee3f43f56d36216e32e57cb69575f5613d459c165e535418ab096d5740fe2bc7eac21fabc85b8e316159cbcb2e0f75856d1eb11f15e2c2b3b2e23e2ced38e35b4530cb846d97584a916d1ae2da7596e31e2ba255610cd6c4e116739a2c2b69793f4870539fa1fab69b16fc24235e8d8c11eeb0835cf7226b68b0858adaad860a6219a6657955c3f4bd8d695d5b4d565417a1b460d5d5b44855b2623221e51c5311ad1ad1c5790c556c1c6c199b25e2b658a7e0e144d1b1310d75ccf7182d88c185bac609b2c43ad2f0850f26696d47c60c4bc15ebeb0639a66a3ebf8734cd5cc60c734cd242ad9fa1732dc32c718719362f2bdada16e12e6bab66ab4a06f870b7e8b870b2ab389b01659905b8df1647d06d2b437c37cad2a48507195adc8579e51ae1f4b397a16e59cf55e4684e10fa26c598d70215c75e46b96e3bab38eeb7e17b45c35eb3b2a1af376a9b7e38db966422e322df837c7f1c2ca8d7b72196654a959c102f29913726bbaa026ce3664795913426e5791662f23dcd72ce5e86fc76ace1c61c6b3b2a2ee1e4cb9ae2c66e5796b56d0718f0b2ad69b10fd1d51eacb8c1abe2f4654655d55b4d709b1c2362af9661b91af32ed6bb61c23f59517ab38e3865c63de52f5b132a684de9b90b73d5795845ecc887a9e565c654d2bfa04ab22bd97a17b2e632a5ed917556d4c575)
(k 9 14 0x7159f19f5d4be8ba99147c5ac5acb70b7236e28eb075b5ab18cd876dc5386cc9ad5d434ab18b1996196ba825d633ac6ba3e0dcb3ebaacebc8d68c1b825e4356645a527ec08e09790cd4fcd18c167c69471d9f1bf6457556c236d69b90e3b1e2d6cfb8a0cdb8ad89c90cd9f2dc8ed9ab33e3b660d790f56cdad1ad366b3aea0c1b5ae38c1b66356d1baab086f8719824fccc8c486bcf71894fda51675859f05e9826bcc88f56cc2fa65cc8b4ab185ecdf07175438cbd1a358c5b9aa0c7b2ed897f35e31edc8cb8c19aecc8e98b5b5ec89675d53d0625af67c2cc33c719563ac6bb860f70c170d9b27e196ba8d69a51d55845f42ad677143dd892ead589f9753ad830e30cdb4e6249b0d58df26d750ed17937c66d570d6af2ba99616e75ac60b359c6e5133845e4f7162618ae859af267866d131b959c1eecd8b1354cb059b3619ebc9c615d38410e7699638d8307baf2196354b10b170462860c871b930d6737d1b1a73123129f86a8e11c62f267a361da608cb9911915e57556d6d)))))))
(br 115
(br 96
(k 8 13 0x5dcab2cc15659af61d60d6346acaf66289e8db2b458c2aa4a8c55ec37c629563aca70b70b688a5497b0ad8df2345b86f9561612aa549a336c7527a674b396d156548758b3af62c2b687c96e1422cca961422636ca916eca90a1993f45858535427c4bc2a4eb1bc2cc548db15b3e4852ee07368c214a92ac36d61314ed0b09da2aa1cc1cda3112346bd84497b1d656c6f0db2b65d5611d4654399a30ca912b092a618c98cdaee35666d6134618a18a27cdb1d6c182dcde90a10a4f84fb4609f63d6156c6c4554654851ab614628428c5695e50578df59d771672da56da35ed5d)
(br 84
(k 8 14 0xd70ba986569c204daea0a126cc29726d9da25e17b5e4db2f42b4679366795e2ac2ac33d7b2cc15a3d96e19e6f9da0fa6d86d9721b66980fa59d75504bd214073504c92f6346156a09c21fa504a705599e5ec214c93b42e456c5599e3245ccb3af62e6324614e119d5edb10dd9562c26da82ba8ad8779863566149b1563acc316756ce117319236ca7064986bd87e97232e0a122ccf1b62cebd9daca92a32a18618636d753b4146bc8db2f41864a8255753b442992aa8cd8eb1732f2bd82e6b38db07358c2142149f44c0eb56cdb0eb44dbd5e48b0979b62b659c2ac458cfab6d18d195ade89b1671734bc3f49512f36d7b0c199b1d656dbd584c317b047af64fc4fc9f36c1361364789f27e6d8ba13e2ce27e59d5b6f4bdb061361b6d58b19d62c6bd88b4bc22c39859c852c6bd92a2c635622c73042af20baadb7a0ba2149f05513e56a26768698bd8ab8bab186d8f260c5ed2137cc5)
(k 9 13 0xe10d32f57b15a17b59cd51bd0a6ab2bd8db3146645ecaf1a6c9862836d792c259c36d556f430c2bc5197a314e10c5142758bc8c4aaabdb060bc95a7084a9722ce10aaa97a1792bcd51132ce36c5ecd33155b0678519851671b6569920a314ec297214e22cbd2140c7aceae9c23b419e30ce165430cb92542f2504bd05cd412c25e8ed254648b95d425e57856c458ada82578d325425e1564a95e5083c8b39be5743b4952e42544586da825e9aa09f5ccbd876ab632a27c574d19935642857b60c1560c325447af6578254af22c2acb995b25d6709f92e0e60ca9426196d5ecaf116978bd83cb322b69f816e7690a29ceb09b12e5cc4f9161362de619a615a27cdf36cc53f41864a84a95d1be648cd8428fd5cd672c2322b997b1bd1fabc8b9b466187597b29c2bc2bc584b3b56c197b5742bcc18bdace6f98a1675ec5edab1a60a15e45ccb195e4582cebd98a2cc2eabd9726f9aa2f62ea3362aa3557b2bc458bd9a62f6b1af217934da32f521)))
(br 105
(br 102
(k 9 16 0x2f256b320e11be8f9020df6b453ac20e17955d17956c30c63ca716b11f36d730ce8d75848f9165ec29c47cb096b22d91023cef30c23ce12baad92aca84789b1861a5204c88548579862a6588cf5e436cabac26f86d95d07f29c619f218616b30d6105691e2bd5b3bcc50aeaf22f26185ad7922c0bd26c56af22844aa32186186ce8d6995226bcb2e1862422d66959917abc895644654b582cd2137c4a84a98635e5e55d5840a12f490af212117a508951365e4c3056af2aeab60bd0bd23c1be48a4231e4ab3a22e3cab596633a0bd3851709b30ca14f4d50f90bc90acc8bd0ccaf256cb0826d792b6584bd02a4df32ab088522cb90df2c49b11e1f25384d9520b16b48f8bd285797f4650c998f23ea9815e50a2e19636ca7186b9898ad60bc9be6951f5ec152bc8c356d9d0850d686599b2f6ccaf28f9910589ad65cc89790409c242a621ad5e55b2b4664588a904d9975ec32cbdb068b823d9914226cc307c90a2c56b4f46749897b2c647ca68b997b042b3698a2e23e1c2ad866ca75859515b2e6b592aba83788b87baf25e837ad61426b95b17b1ee1562a48b18629c6d82545798629c2a45399277b623065ac32433a37ba60de32c4db8ebd9be15363c37d770aeb5e5ad832b62d6b983dd9b042b32b595b5e409b1bcdf186574136e3857b1e67d795ec29c6c4c322e0c55ecdf0c5085695796447911719f38c2bca70cf1162f4ef09b30c26c36c6494e2f6548bd96632cdf65c32c2049b0ab2541164a86fad65ecb30651732f666cb592a2346c4b0aba2d62ac8529c2f62ac9513656caf04292a574a1059a3e082538194a75dc5dca114d25429c65ac20df15eed86f26ca9026c7f45c3788f2d62de67d5d1172bc23c4d8af30cbd38555)
(br 126
(k 8 13 0x2f6628d508532c2f4e106f9aa7187192a56c1965ecad9c209711abd9bec2837cd505098637cc516117b654584e1262186655732542c48b8629be1de11f30c5892abe847cad9861625394238d8560c6a8b1182b0858a62102b687186a962bc9974c4b096d1790b69c23a962262384952f65e84ab3212e142bc91715b5ac5acdf06f9aa5e4b1615750c116223e68da738a6291b0d3aba09b5eda366c2c4cb5b42f62f6d1986989732b6ac8e08694c368cae87a8d706faa66286baeab08ca97b0ef2c2b58df67425456c6b972304674ad1a328426cc5162c2825cd51562dc26cad0778df35437cc52c45e861942bc8c78af5cd210ab14e2c62c6384850df1cc1c21cc8523c37cc32b437c1be4595a0e64a8c314e58856865cbcac6116ad9834fc1026282e8b68ea2f20ea629aa588c937c306b69852f25ed6f26c17acf82ded191e1622f24da7e9885b88b0fe346478c356c4fd73284db)
(k 9 22 0x36c31e5546d97a2da5e4ad3845c8aa8578bc8a1385131b66a86f98a30aac8899310f722636c8f88561465cc296d14d47c215310a0b1e37d9d0dc9b613642af2ba826cdb1ee6480c35845d55b3bc07baa6619de2ea53b0a1eeaa9922822622ee56b2a554a68c2ac2262dc9c53625ad850b1a62b995b1172d6aa8af8ad99b2f6dc97718f47d9d195362b0847d412c4a6aea15a0de45c614612d6ba8c31b4161654cea2e19e4585b94e429c24a83a85888505c8a121c194b15d4e11de0ea16e47c22c8f5d4db0c30499ae3a9ee0b59c23bd3d08f17b26cf71b6aa97a0cf04b88526c24c4b9866f8a736c2fa0e20eaa6b4a214df2c436d130b13bcc519b2b61561bc7789ea7eb584285e91e19f68d6b23e6d87084399236c5d48d8429b65b8cb0db5eca703a8b936c4386d9561b69e849870956ba9be2be26c5bd830c544c9e9750b592626c1425e90e15a4688b3bc44c4a95e1852b64aa3e06526c628ad37cc33d4a9063d75254aa8cf88f27e0cf2b44a8b58cb4fd1715b2aa44cacaba2622f64a94e718db0cf09b1965ecb58de7b86d85888506d4f5850b327a33a2cd6d3543543556d13d26247c2e4d5615750ab554df05889319f33cac9be6298235617919e61823d6b2e6459aa1172b65e8629861552f55d117254f916131e18a679b62f612a2f46a91e14e15b33c8b67c0f26a95e7186799f2b65ac2acbd96105b9722f250abe0f23465099e142578579520af56cbc95a6182f6679722b45794e7a82e45889b22c5aca70951ea15a12a2bd5b06f5a356ca13546942ae45b7a2bcae95508b584c50ad94222c56ae6342bd9867786a8b91522c42baea81b59718a7a85c838c4d99d66cb5af22d65983a98a6a8ea8f52356106d8bd986628c90af355550d1975354ad37d21)))
(br 140
(br 102
(k 9 15 0x5cca11732de5383c98614e5581b6b59f215e5799f22ccc842b4aae8cc97906f574574ab29c534950cc8f2234ae837922254c3384284379ae09b2be618db11a33207930d5d1622a4678de6f98a0449425e858d4d25438a6944abd22feccad605593f197284b197a718224e3664284cc9a538438ca692a8b822c7097a35a50822cb110accaf209e8afb3a588af1661cd2c489664568165992acdf35415a428bc8b211629c8f8b5ac21c23bc7b9860559c23bcc308b36d671ad56c951832f61de36c708c556cd78b3b2e0db0f73bc7092a10e558c55855d0df0a125430cef2a5950ae995196718db3622e62bab58624ca99d70d7b17b2e6c784297956c6c4ae995041af6306559be60bc218f1aa5790633a32ed8b36bd88b18f336a98bfab62ba65583037caf70c45956de8cd8dd92a6bc658ab16e2bce10af0bd29ce31de1662ac579be2fe5cc8b21410a2f45584292a708cd97b1566f86f8bd35d1f1533261c36ecbcaf62f6bf85e4bfb36c18bd86f9c255936cc8378b58ef22c2ccc31b617a186578c7966166336c797322ce10cc8354b3146bd9061463064d86a96619e41b366f85e84d9be55b5618f2f62fe458ab5742fe4d85089b3bcc309108b2a450af20ab60c1124d9775ecdf3dd55)
(k 9 14 0x38456830ab39c215e718aa89536c0f72d66baaa36ca92f41167c859cc19be2b4c319e2ce1862bc59c5eca337c59c6f99eae9221be0796946f837c9b25cb18ab2a4db3141b62a4bd06f9526290a35412ac284a97214e4d98325cdf09b22cb19b62bc136458549be6582f2548a112e6d9ae13e2be26c162c19671bc4b9be1522ce6f9ae6183c8df33cc504497a1421c636cb15e422d6b18613e26c6182c4c52bc08f2c5850ab116b39726f9aa7e8b58c283eaaa22c4d9f20753dcc305e8ea314589961f2678418d710e23c558cf91658c12e1f4c510a1ee4a842956ae8614509aa255170970fd1aa2b49f09547cc336c25c6789f1832da1365b42c442b06c2859c45664d50ca90a569be01c4bd91e2c63aa2e1ae2bccfaba29c2b65acbd91e2ee6783dd5d2bd552f436c678bd0b3073614bda2e29c30a598b75ac2ba7b97b17733d5525426c5585588f12a56c4d856cb1a7e6da2e1770df26cab5ec37c4ab2a0da60c2bcbd0af2542f4ab1556642bd7b5acd538cc1))
(br 160
(k 9 15 0x1b65e8569422ce1424a9c217a5cb0a1be1d615a708569da1c215627a508ef0af3ac6f8509b6768778eb1b65e90ac28508b38b337c28466c674c2942678509b64284d83a986428eb162658cf1b1614e12da1c2429b6142b39612da4f4588ca6b825c708ca2c2648a13dc10a658cf1927797a06532cbb89b32450847ca130ce10a13bc65d312da648b91da33c619be0bd25c6488536cad5d41de7b86198519f01159f2ad7533ced0b0baa192428b719d30a1de362b08db325750afb3e1922ccab1b91921922ccab5d4cf0ad30c174ba86790aca9c204b8c90c91422eaea3aaca9c26b92a548d685892a1733064b97a1861c255961674b9ac2cb9ae5cc97624d099d0976b56d02a4db25d790db59cbd0f50c325c36c952c42f46742f5ad4c46e5732857513f0b12bc5b42ce54ac2ba8d690a6480bd60d75192b685e8bc962adb4a2ba1990a30ad36c50b5a429922541d44a8a11612da59cc92a40a1214c912a2a4b1654fd01dec2ace5b4af026cdb22459c2ce5b8c325c95167167224c90b697a324254972c42b64a8b38b12f4a13f4d5)
(br 100
(br 102
(k 8 14 0xe117919d5ecc8a3e1c637c778db59c6748f86757b59c9503059725477ac20ed2546195d56d950b715d584448ad142254bf85bae61da2bc284c316e2ad6717b2be3bc27e7796e2bd5b3542f4538a916e0ab2ceeb860b3623eb98ce89b17b38d171be4287797b35425454982e186c57b0df3ac54daf0eb5cc1be60b36c7b321de12a4d85acef1d629a5484d8eb2dc26cab1e43b46f982182adb5631e1aa1c20d520cdf63d7b2b60f626cef15657863c6f0618debd8549be7baaa1ad33237c5e90a2f2584988585fd2a45e4bd19418698898a2e56c56d9519d3b430d6125438c33a3d9993b445d95077b2a12a769861526f8428a11522f57959c2f454979095136142bc98606d97a2a466c953851708915229cdf0e1152694ed55575)
(br 144
(k 7 14 0x19718522e1aa618614850ba90a568d537d6706f86fb2a57567314574614df5fc37c2dcb39af31e5bceb16737cc5197254314ef6541be428ef0579d62366f95d16b3bcc50c557d8506289b37c59caf16e2be609aa1de1fa8b87e9bebaac222e2ea2dce32d630c5741f46198a758b595d3bd5b0578c12ea30c2dd5d3ac6a8629b619e0bd982b59952ba5b85757b26ce30a912e1831bc4b95e0ab214d537c142b582556b2ba758ca8c32a42acdf3bd55)
(br 126
(k 8 16 0x3266d821c9715e2a4574768df28d670df07d2a4b10cf1671675b4df0df2bc2dd1f5644b90e15e51ace1be5886f96336ccb06f95e778768ac9be2b25b9362ce0af2c6659791672acdf1de5cb0a010ec2ace659da306654ae9d62ba6d9420ac9da658509d6193614df0cb19e3bc75864d59142768b756c1995ecb9b7eb6b4a17b5b43c97307694237c37c8528c2d65e4eb1832da6f9621da5b458d792e6978564eb0af0d88f24b9860a913e428979360f24b860ca3284ed1ae2c619325c42b0656425d6737d850b99860fa4b8a718509fada59c9737cdb04b9be16d674b087d36c56ca10c99be4286f8a159c5cc50946ca98a0db45cb582ce6d8eb6e5791462c22ce569be0db1468b97aba80a1614c30ac9ae8b95e0ba9ae3ac3ac6b9864381563fa2e30cdb0db18658952152538758cb07935c30c9f9b629c973d40f22c24b9721b6428b1059097574a109b18635cc105597b5b45b4b107912e2c56737cd5)
(k 9 16 0x2da7185b58516d1c64d9da15a2ea4d9be0bd23408a76adaaa81bce31be6a8b68cc95d35419e1da65827ced3ac6f90ac2abe1172d62d67babe1852baaf9d64a857c4d8aeab61aa5585e95f5ace30aaaba76830c952ba0fa5e9d65b8705131b6ce8ceb9a2f6a69ea085664bd8bdb4aaa84f98a34abe8778708ef68c9f97b332ca8bd9991995557504a84d9615d425c8988713658cf536c6781ad6b3bca701bcd717b2dab78af05b0d72da3693e2b65d55f3d47784a8469751248f91a1f4368ca95b2546e5752b45d55501e5a31a359cf512aa6828c9511ab09c216230a5999d262ba8c12f62eaaa877b2a4a825c7915e62875495234eb30c5b4c181466795a0cf2b4cb16d195751610baac2ca855d75674950db1752555525c9b35c4f8b194e2bc598b69562dc67c6d98627e35c2da6db4e27d7513f0fa36ccb1610db5d4254b719610e44c47cdb2b4429c27aa2e13e2dc254ab17526c5e46285baaa2ce1ed7b07b15546c5ec955d42e666c7b2aead8428a112a5b4ab33c2ce2b4f52ea2c22dc9530c2541ea3eaea2aa2342dc952cc12aba94215e14259856ca12dc2ac9b1751564a90a0852bcc53aced026ca31b60872eecc832c32aceb685ac854c5752b436c5b42c2b1b3e4b8585d51b6c1817cdb2140971edd510ab385eda527e5198a07912e59cc50c560c26c851ee5d55537ca9))))
(k 9 13 0xcb0ae9226d97a3b4574618ef1c20b25b85e9364889092a136574a12bc6f9aa1c63b42f43b4d55747696b0915ec1f48b97a7187194e5b85e87691ab682ea6f9da17a6d84497b17a7187190a0af2de7685b55d3dc64c71857489126488cc95d5b4df0ae9ee45cbd3549b3043bc34a658d50cf57426cdb30429c3056b2ba4298a046d171165e8c536c5aceb019c8d30c5d4bc8535755acbd12a708328cb10a6f82cc70aea3045b4db0304a1114254b333c36cd298a7695205e9aacc8508e1314768549be17330c60c6c5733b45cd170cfa3e6dd6b0c33dc38460ca937c70c7088b5758916e5baba488811421365e85b91a196164329521d61da458ae9826282e6cc90a2a414e4297a70b4a14e25e47db733e0cb2bc47cb99b96645cdab2ea768e31ab0ed59c10a40b322e65ac5d5792f46ad5d38438426c329526fb2e3623545dc1e4609775bc578bca3e18229c4d9befb81e430dbf079355990ed08d37caf0a92ba6645e982e186f9ee186152768204c306e4c36c4951da708194a937d755eccd)))))))
(br 159
(br 90
(br 173
(k 9 16 0x464bf18a3846b83168c8ad3344a88c96271b62604bc99106aa32ca86b9a61a535c7597e1d63846b8ad3347f46948f98b3e4b8aea31634a62c6b9a69e96eb587a989189093312c883024f99a34e7147056b2c59f0719d527d830755b162c62ced4f5a51911c50932dd9f1aeb2859cc89890932fdc516713ed3ada1b13226e59f0cdb5abc849b8ebaabe0af9dac58c1860cb127a5d58b19258ce30668a90509fa658b72da7697e1c2175384b71833242dcd295f2da7a9ae8b8655790768d39ea5f8698ddadacab5a1953846b8ca9c61a6c585b9a705bb2ad88bd3ac1c63ada75b5911a70d715d3ac71b620d369d6d1b1655831791c731616e75a3257c654d39910d3b22c5adabaaa616d65435cb397e4f416e05b922c798a5f8c498b4f4ba8e2ace4982dd67068d7557cc799234c628c79a335c7b05d95a57c5f89509535c09124cbf31435d3d06ba7a69b361762ce57cc915f2fc57cd705797e57cc506b8af254439a6c1864818ac0995316c18629952eac892a2da5186a98f4f43126a82155d3126297e15d2fc5193d2dc9b39c16e76832cb7312668e70bcada6a8e10e11532825b96d0c488f2dccab1e5acd702bc5749b39c6c4b59ae5f849b2e16d09366cc097e28c668ca96d59d8931415a102c48d53340d6468872fc9e84685699a2549e8bcaead086297904399a4f5c15ac63c18ad293d2ea5b4812c46845759b3120eab82d898963c3825e4f95ac930ad3122c662460465b3e35cbf16b4f432d750cb2c4b734cf3)
(br 169
(k 8 11 0x66c7097317931a6543b5753f42e67eb2218d34c1bec895d32a7eb16196654b998b65c1c63adc50e10ad3e46cc63d8b5cd7508515a35435416e34c8538435d1f5cd954646647b9831b312f62d8d2ca1b362d952f22ca3dc6f5830ab306ca83256532a38d2f65c6ec6495a6c4d30b731430e5adc11876cce10b71922e2d9b2a0e13d4e2b1a1ea654fd645310644c79ab714c1a361a664432cf70bd1f23b45b97edd8c5a36c19963ac7158b2fc71421c5b97edd8b1845b167b87e83c8ad71417ac59aac8b4e0b7354192c59c6026ce37158b1aa658314c91962fceb4bc31e14e0d6df8f5b06d79733ac60d1b065b1e5cc6e4d7b0635dbb0ed9f22f23e4edb721f53badfb3234e31aca864864b22df8ed7558b5d56d)
(k 9 18 0x1751837141eac5ace0f763c695a71671c697859b66ea8b71c6d29a30c1b8232cc4b3e69d8b07bb12d5b8a0d72f23aad79d6ba8c88754bf624c18d3a5e1d6baac62ea7140df714b1312c5a36b6818f366c58c79a367da56c4354d8b4e18f62d890eb5d4312c5b3636265c32eba98d68c36276b16b1862c6bcd18e3b165e8cfb82d2ad69e831a6953108ba622eac5b2e31ab98b3af2b18c5867cc497e1796b4eaaea16e7bac6312386d69bf2c670432c32ebaabeeab060e758c382afb16b3adaa08b182dd6368d6508bb1659c3163dd6d189236b3abe5cc798b99671c557c79b3637632a1a567cbf5cc1d42fd9f5fc1c51aebfa327bad616d1aa4d87598a3845b4d3079870a32b9862d195fd6b1190d34c447d7f0798f91da5f8354bf704dfada8b81d6bfa321c2989792ce5b4ab16d1a50e2afeb693659c59c4db1234ce706adc52fc316c4ace5e55f60d5d0708df4f41da37d3d62c758758f7306bc85d8931ee46c4f58311917e0e135c7f2be2f29888f9830d53dc3b46a97e3ad730bd1aa31a7086958b57d3d5ac9f1b31a65b460c60d3d3ac57cb38ed96760c624e09755ccbfb3616d5d479c2ec4db1e176afa7a176b38d293d1a5754b3b06c59ce0df46465860d8b1833853116b1962fc73ae617562d6d1a32360d339c6a8f51a137c32caf9dac582cce11da1526fad69ea2e2e660ccd8b9ad61c15acc19892da9e9673cd57)))
(br 102
(br 105
(k 8 14 0x14e29a8b9530d72dc5ac534b194e6d8caaba14d33a7c8709530a91426d8a99562a65baea2ae116a99aa1be3e436cb1315790ab22e070b16539b61b63cd5d063ddb54c14e2b4db5cc594ca8e0b3ecd96306d9531562dd7562d7947c624ac88bb0630e6755365cd188bac65ccbcaca10a38217a479795956b16b16b184ae92a2cad2862c62d5d2f229cdb2d60b59167995662a6216e18362cdf053aea2ca316bab068b83126ab16af9630e117a7944c45c59d19d312c58b8b22ba9a519134a1f2ce8ce847b46e0acab5a7a0af2b436c9b0ad056aca31669ccfaba2f2c3863d79654db15d2ea655530b708736d6b22d5b)
(k 9 16 0x14e37c5746fa6233a33a428cc95d2b5795942f259cae90a32e4ab2a16e6a8b3aea09536c4f87696e15a0fe6d8bb1ae2dd1756c5d41e68b8eb1be3b58904a93617956ceb1a52eab59d62547b91629c3124a9da5b88b8ae95b2dc6f9aa2f4558c95e4ae84a9da09510a76b2a2bab28d7042992594df0d1ab66a9fa16e2b65e456c8b14e75856c574ab3cca992f055b2e17c9f0852dced1be6280d62ec234cb3b4f30548f72f25b87997956d6b16b4bc21462876ab6a99de5f85d95b1675d46946a97515b33a769172ba37c45c3dcd50dc9a35d4ed0ed37d3d05b8ad56c26c5598a0ef56cd55e4bf57c1c254d8f0f90c8ae65e4e15ac23e1c2b99795ac3bd532dc57415a3789b1422ba5ac8556c67cccaf211f5ac5e48515d053a3e4aa9a6757336c6b47c8d69c235a5586db3216b33261cce9b632210acc9c222e5586d9be3084a96711f54c2c68bab6ca8708329621991567086f86d19936cb12145082c43acb71943e56b0df2ac0d2329b654af2ba8f29791e50ce9e55ad795d5a50ab02855b26cbc8518ab13ec59b62fc36ceb0e109136cb702d6b99d61aeaf96e2ac5ac5b9c219b53456c655731735e56b06f3365cd5d05cd6b194ab36c8b07596332a6d860d5d0db5ad7f1632ba3ad7902dd5d156b58a68bfaba6d9c2538316a681bd8b574b19b657cdf3140afb1658d8915a8b84a8e12fe2b45bcef0ab37d6b0ab59c18f62d6b15a3bcd69a556c45cceae60d692a8b8df6542a6794b11422b57935519))
(br 126
(br 179
(k 7 13 0x65865b3e35c67cab3066cc50455862864b0a76b160d562cdf57c1fcdf92e282478df62c504d717e5eb16548ad1962ba648c12b643837cbf58c1562ba438a33243d4caa821be1be3b48718210e4b97ec186f8c6aba0ad37c51992d39b64bc1fc66c16e6a98532a4286b8b768d5b15d12e12e5b85b8bf18a548654872b42f4649466d83545f8bd18a429562ea574c28c50c965412e6a8c91a3314559da1951aa315830ab5bcdf62ce7)
(br 173
(k 9 14 0x58845858942698508e31ae0a097a658d50c117a17a459ae34c504649c243aa60bc97e458caa823167685d5191a6232ac85897532422c548d31ae5fad61d662cac82c579070a82498d19da2f23156b67c2fcd757cb70284972fc22c2fc5c8c10bf2bc14264946659da0a3324d70b10519926b9c28b832c5f95a17925cbd0ca97e5485699208b2fc648973143b46155d18518ad29952843165e8c115d3142b4ca85eaba22e509920c52ba458792844a8a9192305172fc31462c8b2f2698255950973554126c1aa504830a10a90a128c6f3241466284d9821426488c8c92a410a26ca12b59b0d50694f5504bd1820d56fc429922ba6292e0c108557410a4592e508b58c4a2e548378379425684b8a91820de5696e5f812edf8de2825e8628bd22c10aa094215a284b734de50bd18a2f208b2f54125c62c5b4b70bc97a2f2ab96d32a4586a8b7504bf06b54125cb58c28c55e45059528425cc90285411cc5049b34cb136c2b45c8df98a38c3246285c9952fca10c79b65b8214c916530a5e8a90b29b6568950a12fc5c84b8b715e6a8c7869d8317eae98a4d85084b9aa142ba9bf2825946fcc1941654614548bd5e45955d0db19f574c579428c28ca10c1152182519ae2b25b86a8458b735cbf0458932fcc568ce7)
(k 9 18 0xcb2dc1bd35a724a15d4bd05ac8b35c76818a539521792c42c4c50711125e85e8c50c554ca922c3b431a4a89b574c136c079314db08b2c4df2fc1d60de29cc50c53b46f97e558ac87a8e154c1165684597a12a608458c52c45ac538708b1504ae9426d8b18b5aba1632547aaa65b9a617357425462b060db12a508c58cab06628b9b7eab85e9a530ab19ce18a2f4588354ab50437c2a4c395d36c61c32ef4a2e1d6a09621527697e17a1da3542f4564b11da1be35c930df2ad9714e65ca9b162a6d99630c55ccdb2fc354608c539c2c66d8cbaa60e13224988b89365c29c3859736d8b34c22e57cbf1b61b639d630cb8f5b4e6d86db22a9b5645845cc91a6062d5925d5f13617527ceb60c18b2c55f25e55826d5918b1d61d6c8b0613660cab39c2bac19b625e36caeae61752ac5887584d9be1366d81f47f0d62c4cb06d95225c519ae1be6299218b2c4136589b62e4568629752acd354dbf0588d718a704d1a9a57c534624d38b7a9a6d8dfa5e2deac8ac8ac9262b25888bb224bc55abec58758589a614e738a08a736d631170cb3b45d5410eb1ab19762c7f0ae24c35d6f2fc192429751aa314ab0569b669aa65b85e8429ce16218217a589566a86a8b116e699c6b68738b112a0509832fcac97339c588b98b99a532a58985045b7e57450af26d98a1736b438c9515d2e6629820950a136d85095058d7926cae9b66297a0b91626f82a64b96212e50af21de0bd3bd795ac15338cb109736d73355190ac821d5309b2ca558c28c562cdf1423842c4eb32454cac8bd1c26b86b8e12dc25c2a4214cb18a768c91d6054a2e5e9ae2dcbf070a2e1c2558b734d1f)))
(br 96
(k 9 15 0x15b2cec492aae85cda50e626c6f0ab16e75aba628508b745cdb08511f1e62156d16d10a23e614d28b690a5485086947347c4298a6d9da0f90b59f2629166b855836ca92b42be2a6b69da4681cc5c4b11526d98a6f836cdf0428e6768b38ab1da3dd5f0f722e37c9b076ada2baad96e6a8a984a8f71aa2ba758429da2bab696e1c65b4354df26c2da428df2a416e718d3ada17e5b46a9753b41366a9be1be16e6a97559d5f324122ad95d1832ae5486cda3185316c18214aeb16b386556758c55d730b2aba0db575a556cc518333659c0d54f437d9d34a4286f86fa7ac6b161da6942dc6290aadabe2be15f7a44f90a15a3b57515d13e6a8c286d9525742146a854ab60d53b46fabec5854b060df32abaac6d38574ad95f7a458cd18f369cc55b4e703dcb712604f922ae91736c284ae9ce29c9502e6614db2555d0e70508e31ce2dc913064aab6ca81f4538db2dc758e709f0f957c738db2b5750b70b390a564d19ce2b604fab6f2b322443e8758de8f89b574b19b629c2ba6d8739262c44f9be6281368b8a71963dc10e26d5d22e6d8d7614bd15b0db25c56ce30c2b1609b225891b66f86fad60b138d9f16b5ccd546438c35cf3039d830951ceac8f70ad09b3dcdb6143cc738c90db1ee4ab2a0ad08b255310db56d650ac9c63cc7b9aaae8c19630952ea1b6b2ae60db2d64a8558db39c71a622b20bd57ccb16b5945d4b2aae9ea2e1622542625cc9539ca70574ba8e66d8588648e632c8513127ab282acb3354df023e3a9b66f86f9aa1b67c87c9621b6558f3314d3)
(br 84
(k 9 19 0x15b0da4f4a08e719d2d629c3ac73a821a639c6d95a5e815a6d86db125f9da1de34c4c4e11da464324674ed5b40db2d65f9d639c39ce10b708b1b65e9a62a657cc91be17e2b6b38779c237c1972fcad36ced6145ac57ced1410c93b436d6b56c56d9569485027ce7324658d311917e136648738c9214db00cadc9b62142dca10b72f25acf734c25c6999639c2da4c48513130a508a0ace649c219217e17e16eb5996282649d612f2ce649c219225c29c5e472464adaa09c2179534ab0a11927584597e6d8459a61c23ac7387b86596b3acbf0e735e6d8b11b62dc49887142708f716d3e4459a61ce558ea1d615a7082fca09d6282779962da09b2ad410eb2da5f8b39926d8708db16e22c738f934c852f415a0a159c56c6f95a15ab69924282b4871852da33a5b4c2a3e6d8458569b62b65b8ad99219758cad95f59c852fced5d414e59cef0c936c324d31ae3b434c57c699ce32e3b4db1aec284285686d90a1672147699263585384324758cb9411927686155f26236ce70c934c6b82e45ba6214e3b4a0b0a2b6649c2ba92a13e35c648978b114d31e5f8ef1e65ac2fc739ae17e6986954d15a09f5e48502e68fad6d28b990a5f82157934c55c2154d39cdb22c32aa68cb08527c978b98b6a9a32a5358b19558ce70429b6a994e16739c2a6ca842b0a5b4d28bf98b534b185f9b3316b39b66f86d82c6399b6428c915615f21460c214bf56c17c5796359ce73b4c516b14e22e6b8a98b6b2a116116b69a55e4116d2ad615a2dccba2e6d82b4214c50752c421d6736c36cf937c21c69425c56b2e10ab685693e6d9da142196ba86b9c219556c2b6429426d8284659c23bcafad62a62a617c5d4a136ca715b2be11b35c65a2e5b8758bf2be2be5b9da59cc90930ad0569c2538569be15b22c1d4df314db17a3244c4a995b5acaf8439e60659312c6a994e56caf85395b5acb734cf5)
(k 8 11 0x768bd2f4568ab1723cc6a92a0bd6141763cc5bada176af9aab3862c25476b06738a331438c38c799a637c2145fc4a94d314e71da2e41a730673ada6aab205092a70b0a594bd09b2325685d8b73543841c21c22149b614bd08f354d307308539c7583991f18929a1968f84a90ac588f85b90a75a321a75b4ad9890732ca6986fa32232a6936629b604088b39c136c19be19f5944d8508e66d87393e1a736caf8a6aa65acb731460c2a65ac9f16e6582849536c6997a1be1e64784f8f3314694c5ab61422dd790af9be3cd67354bf))))))
(br 158
(br 151
(k 8 11 0xd9af638cb716361c61cf70c59667585eda55ac304166ccaea59ced0b196e2c6166ba9da31a7056b3545ac17ab5952186708d51970e15accd11759c63c62d6716f0e10b763d6b6943847696b16b5bd9719b1611c131ce10b732c332c5acec496aaa83b55f1832be618708664ed57c5e9aa1612dcbd87698d1862cc2cd610c32dd5f3041975bcc19635542d46085a986af9527386acd596e2a4ed159186b798762c354778ed60c1de63ccd0c73b46d9590ef3556b16d2d6b18618ef1873acb58678b5163354694ba9633346146a8c7304ed57cbf)
(br 141
(k 7 12 0xb58f52d419b2a4b696a7686196b0b917a152b69b6354bf1de09516b2d5a30cf0db6ccc5867b2eba9523558f3842f4284b531e31e34633c3166789363cb5384779a61872d45bcbfa2e1a52d58f0e1306698708718e12d418f15e5bcb52dcd31deb5845c2a56b0b596e5a9ea5fab615245c3b4b50c30b560d5b59c02558f384cf0cd99e34a70952a086f97e2dd63)
(k 9 16 0x16a2822d58b19960c37c768e11d64986a835ca91f24840c7384f7182355c102d9ee2fc3ad5f68c9f5ac61c60c0f757cd096a2fc8c8d362da30af86aa322b269b16cc834c6a9a34856b30c0a960c1ea2b4a963cb697e1835bc2c4664d1b066f8b285d4ad3858f34cdb0624bf15a17562cc32a41752a4db2e468c4295512a608909aa1b35bc7583549363cb50b556ce70458e70d0b323327a9520e119e32ca95d433d870e10cb2f4d32de33c384a734c508aa9656f43cccc8ed2fc595871195d4cd0ad362664c483b56d30e6a870870b66684685896f42ec4647099eba8d095f0a71ce3cd8f1a137c384930e15f4d32d45d45a8c782f589684595c134c37c39cc799e354354f34642f45a8e71b63b5a50d51daaf982c58af838eaa996262d1aea0df16a658e7176608334608d09aa3aa7686f9ce4d81826fa3257ccb1c2c598719b09337cd30e70549825f85f8c59be698669c26db061bd63c684d78bf1af63d9d18718f30eaab820bb4646985497e17e34c5a9bd0d35d58f0d51a134c34dbd30ee0b162be464284d30d368460c62cbb5d5a35ac1b6668e31aa19a1aac3b1e17a2ea668d50d50d5624f506248b3d4db18919a2bc569da5f8798254d518f0750cf68c63b1271a320971aaaf9893b4c12821892ea548c386aade152afbce187464af8a905e982d59bd63c18610236ca92f5a539c65cc19211973d415e4b8c115ac7835d7569435c595c118f59c35cf56241aa2ca60b82165624d705e982d296760432e695c11ae17a608624f561c6fcc78618d6b12bfaaa17b5557571c3566a9613122cebaada0d52c23c8c49bd1aa3d45858722c2f42dd65304624624c169433cbf85f9ea6957562cb556d17)))
(br 160
(br 143
(k 8 16 0x32cbd15306db2e1b6b697a2f254ced0bd2d62da7b8eb0bf3b55f0cc9c2624a987099d57c951530850d336cba8c582eb3ee3b3ac59b110a2b4baaa6624953842c47b8eb15b36c56d6b2f41a6c18cdaea2ea758f757c2543248516d37a10accaa630eaf8af8955d4ed61435e5e85e88556c3dcba8ed57da52a45d45858318b34c32cc5b2e0d36942fc584c9b5a2c2c1adaad8634cb97555cb6ae617d2ea17530da53845bad6061b1656ce116e37c0af385c55b5670d58ab19619b5d4790d722c2fcd31932c25d4f717562d6d0c906ad616b4f565d530eb0d360c34c32ced0c318f66cb59c22da75aea1c55b4f70e12eab398b57cb5)
(br 141
(k 9 17 0x16d2b657c142c29c218960caf97a1ae2a65842555b3bc4c4df04295b15f6151317528c214ab9b61d51995d433a42aa698aa667cc196b31e5bc2a6eab2a31e54c63c698c957d755842155b254e118f17e3dc6d83856118f5b433ab6abeba8c2b4a5e867433aafac20c757d6d5d457c2156d02557557d612b6c29da54862d5b0db5b4d518f0db18633ce132a1b6a980e157dad2a42aec79ad18f54cb197a3240a9254e165561054838d8f2f42a45eaa6baada1c2ad85b57571431eb68856942be5e8508bf56c4a9aa7e8186b08b099e2de18f5d4cf62ce109f0e133d730c198631e67af212a7682ddc71c56b42dd8f07b9ad2cc75435424ce109b3b5930f72c65b827c5b9ee2c4e36bc3b4ba9c55e56d0aeb8a63c6657962c62cba85b9931c72ccbcb5ab0abe06cce15d4ca93144c5d42f270b2ab986a85b8ca9751aec79c21af5d435cd537c714ba9dab68d799505bb1e6b8ed1beb0aa630e60caf863cbe8c7b4a18733d5d2a68985b5a560c1526b979654e10b6abe63c54caf99e60ced56cb5)
(k 9 15 0x5a8ba8754b3aea6495216a18b2d463d5b39c2b42a49536c13e31ebc96a5cd6b38456c23c6f9860ad2a4db34c3326941b366579634ae96aaf8186769522d47a8ae9aa16a1522d42b56737c61430a548ca96acb99e152161574c2b2e10623db363ce10708648c31ab2c65f9da548f5063cf771435c0c72dd8f18f755af2ce62d7532e5a85a9aab682a45a99962c5d438438c9b61c192559ee16ab1b3616a324eb18556d5f54c5d40df3f470ace196b9b3602ed633f5672e62f22542ce5e4e15d4d29526d86d87e8de9ea08b3f4b39aa5d8c79c219e1367096a332574df2be1132d4284d50b55d4d3063cbd30eba8ccb2a694a962c2bc1ceb383256733c08b36cd50b165417a6d8d73d4bf3f470444d9716d16d2bd670bf2cedf96a0fd6f43f5671892d459d8b5bc2f41362265b9c65a8355673f435a2d4c913609759cc19aa7382f58b22c3d4cab0e1a52ed633f432d6d05e8b19aa7e96e6d8ce9c104a96a3c84a8971132d48b06796ab1879458ace24459cb52bce163c59c2d42d5ad61d5f07e8956543246b96a2da6942d45bc12e45b1e2ce57b5aca9c254ab619236615aba85492a614e11ea3542ea1ea649953843245b9aa1aa1aa59cc937cfd1af2e632a17abab164c45d465ace32aad8699631af316ba8d09752ce6b5935b4b554d17)))
(br 166
(k 8 13 0x1672f4b985545d4db2f41fab9836cbf54cc52a40b73acbf33418b1b6c397e187155334ef0bc99a17561ca938430e669c664826cdb1c212a6487e82157b17b3f587314e70bf18f1735ec709ce0b72fccd654a705f9e638c59c5b459ccd38cc90489b62be6483125d4db2f4a909b192bd86495a1fa57cb69aa73a2e04a99a708d52b215254b0e58ceb3143849505b4eb2ce629fa35461c14eaa8ca5e4224d50aa94e4a99a16d4841c24a96d15a548d8854af266aea648324548bd3ac61c60c5bd5318358ceb3346a8a9861d6d3f4b19b65f8554a911a0752a4484550b3952284fd1a5244c515a0378fd255a10a92dce10db1752a4bd39cc3)
(k 9 16 0x36c2f45acc52a41c238831458cc70a933ce107938c852d418e58ced1b637c37c6d8a90c79c636cb70ab25d970cf1c637c6d98f5ec3265599933ab69820b71c24284d84d8bba3ebd85b96b33a708c52accd0628ddaf6608e10873340ed305951c25a9422aa30ce2985254628856c430a61af21d615a618b79ae33c77b0e186ca836270aaa1673859545c12a3d4db0ad384a7026c6d9676f4c5167214df18d0b1b22b2837d1b36231a6c47165c46c215c5362d98b29555ec322408e312a17b32e8d9670813dc4ab2a1eeae95a0a915a6546ad5d3dcb1ada5a8705b112a17937c8505eb0ece826db105edaf17a29d871eeceaaa0569c2b28e2aaa5a99a2f62a4136768df21430a76ada2ba2a59508d0eb2f42f4b759425e7592a17a5b4254b72d4c132419ac891b2b236c1fa314b12b236c594cd37c2f4ef05ab220fd6e43058d1626d8c8ab245c36d7315922e4d88b5bc2ca668668b51ea7b866b8a16a2ca6682accd37c7a85598b2f67b9921551ea186629beac8554df18a0c098a2f4915740cd314458bc94e4d86fb165483d4a90a92542a4c506295a6698618a12a37d5d186609b68f9a605d15a304db1da1622b42e8499673045a9be1da42837d553343047b8b50db16a2c4df1ea1862de6f9176ccd30ed04a9827587690a1da2ca2ca429d66687596a0b52b42d4850eb1be6682ba669da0a131e58ced36c63c2d52f3ac36cdf304c50c317a16a6282d4df30437ccd34c19a29c619d637c2147986185d19569cdf3141925686f8569b6ce9ea2aa5a952cb8162629be185214aa8c516a7685a8c10da2f47686f8609da42b8a0d39be6288508d3b43b4b52b45559d5b418637ca909b19d1e4cd3bc1da5a82b4ed2143bc6d8c69853b49506d92a16a768df65416b0a15e5852ba18f22c61b2a6d8ef0793b42c4df31422cc38b50a96542d56b0a937cf53f4bf)))))))
(br 144
(br 115
(br 161
(br 90
(k 9 14 0x57afa61cc78258baaeebe857a8e2eec796f5542bc8518f2fab0b962da28eaa8b08d88af1b1655555dc2bddb05e58f32aaa8648b09a2bea2608f050b2a57b1e31ed792f58c7b5ec30e2fa24c608b72eab6abe2be2eebd98752431457c6457524c1be7149361c34c60860ae6be86ad2f2ee57cb719b51d6106a8fa5ec6985f56f2be2dea38b7aee6085dcb72de5782f47d177244204af17710a3cc930d15f5871ab15f44cd998b0cf5dc17a3eb0e30e3444a8892bd75554ab17d0b79872fa9eac65c427ac389d16eaf85f4c39fa2aeba836ad5aeaaf85e8c56256d16d3561ab069926dab1ec38b798762c5b437c97b0e51d9b0c4b0e1aabd96e2ea5b4c384e98706b5b5ab16eaf83e4c395f34c518d75f56106495e19566cba8aa15e66c1923eaeaa38e78649be32a5d5570df64c34d7b0b6af6578af98f15eb1838d9b0e36ac358f315619249b0eda85ecba85790a648649ae1925e82dca1354975549b15704eaaac7835d7d0d6624cf0cf58c2f2655630caac616e354bcae6b08655735552f1733123663259b05f1421a363cbaafab18ba9a364c62cd5b0209321c68d9b0d6ab8b757c35c315630bc8f225e4e8b9ac6f09895bcbb)
(br 111
(k 7 11 0x30e15f6042cc554af5bc2e4399d65387595e15249b0e3226d82a9ab18f36c9f1551572da59ddb1935643ac4d8539b666cb3b0ebd98a15e2cc5c8608b92b22ccab04b9472e45bc215552bc2e49126cd5028e559aa36cb918234426c5388532575)
(br 104
(k 8 17 0xc92ce5f45f4750653220f63acc92543242f6dc84e96109d5b591194bd16d17318b5f430eb09565ecc88b9a92192645752559505ed6d194c8b4a11a30e1b6d3ae630e399bd654bdac257c55da50552da245910b9b2a1d6468c8ada69589032abdace4e82dd8715ed2a9a2dabc84e8d291aac98a1591911ec584585912b2558c92bc0ab15ea6b224e9aa0af19b61c5f58b1871872bd770b095e13ac89775d4ab1630b793abe9930beb62ba8b997d61ceb0c12de2fa4e8b795217a5185bc9d05528d8f36c2ee518c10ab2745645b8bbb1e4885b86099e5bc730db58c64c5bd7d3ac1ec1ec6119e12c5586547515938c63d7d1ac6fc4e89528caf5ed55)
(k 9 16 0x32417a2a4579923545c8c526c6646a8d319e17d2c2699721a6244c12ac5545085598a3326b85bd552f4eb0d59a628e6789d10a0b919eac8d5850b2a33d553142842bc699572bed29910b31a510a61caf55432a628b3274694aa8932ecd55e426c51858d5504b90aba9761362ec9d09309d1ac5d95e2b2bd95f1630af26d8f17b66433d5719b156c3aaa3421362ed8f2b217b28c26cafb5613e28cbb3241ec5799eba85189e955146c79b65e8584584ab92aca97212615515e15e4292e5d8ba9552acc10508bb12e2da1764dac617626c9115f12225d876440b958c3f95f2ec598ab18f12f58c6ad5f26c5d1810ab61caf173055ab2c38c3abe55c9f0c7b225cc32a58d911bf5cd6d2f25c4715610d2ae633d590af31e33d555ecc50c10972e410e2be3f89f2ec2ec3595e6483d89b19e3784b8bb36cd545c2f63ac950ea2144e8182ca97509b1756557b09f2f6c392a30e31e62d550b797607b63c63c4aadebd83f89f36d95274c90fd10a5c81a5224db322172648bd99eba85ecc918736c1eccf0cf5e5552f42dabd95716d58cbc8ab94d694316605612da5ec5856f1632da30231eb7ac255d7365433c33d7b0cc93a468b783ad635dc58d8f16f664ab829ac7ae6bdb2aaa8bb82e45d36c4f8559361561824f8db62c23c579d61d613e4d8ab5ed87314a7))))
(br 151
(k 8 14 0x18a4e9910e28c557d8716f0564c5192c597b61d6d0c91952dc32230cca98a2f468ada2dac3ac617f19e6accdb0e2be342b6ade17a1425b45b99235416ec895909d10ab698ab1aaa0c95ec5784e862b225bcc318b0a934461aea0c917a186628bd9a2c8ac6062ab268464b1660c2ac324c35ed8759c29c508c30ca98629cdb1862ed630db16ed586195917b2dcaf0b70a736c2ac4598615657b0e6285387b0c314e6d8bb32411636c9d0c516e578bb3542dc62830c9528c22c629521852345ecc92aa18559d91274d15cc2bec38648c316a3456f0a70b3b0e6484a9a219257c5f4d130e26cb50afb0e2d4d55ec2d4346bd9873246d85559b1b60c12d4694af13abd9a211615e6557b1b632a5d9aab9a9229a5e46045f57b30c655751670ca98534a688d55ed4917b58c30a60cc5191604302d5ae6062b12b9ade32aba8b55842d4c18694c88b53156f55547)
(br 163
(k 9 16 0x751851723249d0eb0eb3040d6324c31671676155d5ec2f6619724a859cb19572ba5ec952ea688bd967055b363822eab3af626d5d27a584b51b11aa2ce09d34437a6198abd86ab022cebaa9a0eb37a604c5063d633149d10a2c66a8c2b26312b78b19950ef3457519b1753364d96ab0b220bc9812ac664c8ade1612ad7517915d15d5e4b51864db3602f96a6459b075ac2ba86986996a6642d4bc8eb5d49b60c52475861a7ab18ba8b1a7ad586a8beb4614d68d672fe1a268d851a34f42d4d29755e57b57c574326ae8d8ade628cd9a60baaf216aaeb36af834434cb518abc86f4db6542facaade1a531426d971bd3bc5845d4685ab26c6d9a6aeb06069b222bc6ad8534431e68b32332645750c8a9a5d4c30d33724e8b5344628d5182774c799965418a4e83e89b2d42f42c8ba89d09d12a5782bd912f5770b52ea274a318503db76bb8de688344b50699aa598bb98a1aa3149b37c0de6e49d16a26c2545aaea3265e986d883559519b19737639ebf8e7b0a16ebabb60429924e8b51825184d97ad88d88cabbae48ca86f595177305b11cf615c15742741a63889b10a5e8698c284cb7a4e8af31426464cbd18a0bd265bd6c4186408518b528433ca913a345750b70b7664ba83595e0de6986983e93a2bc9b355795ed5517d15f15f584584b517b5541995ecd9aaa322b0ade2ded18648b098a7798605ab4a0ab2c25aaaa6156f3221b6555571b534a19939ed8aaabd8aa8bd8de322b08aa9bf2d57534458cb786daae2c63123f430cef5bcab8d55845844f86ab22ba830d675ec584524ab2d41163bc665a55bc10a2d5b109d18263db9332bdaaaca84f82d4578c30b53445e8c5322cd9161a230c5c8bd1612aa5a8aa961314ab0c89a2758524d516a3621a2ba8d50c315e3adcf5557b5e573)
(k 7 11 0xdb0d313a2d4624d515f2f58b18b2aa6d8d516a4d8b9186182beaf62be58c2ed9b0d516a4d8db5245ecc386db165cd4d0c7af62f624d5f0b526c5ed7d17d0bd983554b297a354db09d18219532457c61cdf1a630cb50b335437caf96f3057b52513))))
(br 170
(br 161
(br 105
(k 9 16 0x3cc16a79b3e2fa2b6bb99e2d616e578654b591e7988b99ec784c8b557c36c5b822ca1354354c91820c96443ccc89a24a88b8d12f428e7a85e4e36d463cf30499362ee559be5ac438f915323c7187195e5e8559be1c66a84d9920a13d46f99e19e2bcf366cb55d419a354649de3448b8b50b319e1325a8bc97a7a82ecef17933cf304db366f85e48f0c533c6f9b6ab86687786f8ef2acc9022cef1c62ee6f9561be8b9aa2f42bc314669561563bc324e31426a8578ab2f5910549be6d8344f515e36c2bce32dc2646686696e15e6a8c13cc159354910c53d422c314508950de5582457729ccd15e2a6156bb8f31cc1aa5084a9921222bcc564438c6d97a6782ad770ab33c37d530931f21567aabe126c786fad60c91f238db519e2ac24c67a3618e19e31c931562d62ad772c2cfb3608b33c4d85595e7996ac38c785dcb70b751caf02dd8f23c2ac6a8b596e579ea0bd26425451c8f1565a85595e12216a509873d42aca733c16ec788b8264f52d45399e31eb59f21a26d816a26c5db1e4782d4d50d5136668a72bc264cf3cc264a38c92d60ca9aabb8cf09d1a2a395619a799de0ab2d41365a8c532422e1c62ac6f26cd50cd91a166234479566785585493629cdb37d7b)
(br 85
(k 9 17 0x6446dccfb16322bb8cf8689915dc67d73067a5e5dd8b6c41becd8324df0cf1c65ab260ef57c79b3e0d14bd8b0649be1911466f96a2f46a8d796d17a68aeedf8cf8ccb565cc4bd9319f62d790d7b7a18e51c3bd5f644bb81ab2f5cb6459f36eb58718ac9be3cc29c68837ccf45ccf8578c15ac37c46c579de382cfb2a09d1be1be8d8af6443bd93064bae2bcbeb2a67dbf5dc2ee16ecf9c60c51aa579de33e6d829d9f3ac1a2e38eb0334c929d771b92ee1c642b3e6fa8ebd826416d26cb537c3566f8c73541be4d9b61a2798d60c137c628b69921223145b4c93bc3bc37d991e66a86f89b36c9319f17b0916bc31d993bc3156d1f236c1ac22d9f0f523cdf33c2c231cf51d65e86484d96a3341162bcd519a304910489aa10a22ccd09b2d599051aee27c2dc5dc8d08126d2f0b70b72bd9f2f41365e8850b53245dcc15b4e304d9c616a648c50b99c6668d118e1c66785a89b16b3343446085a992bb9be1be758688cf3bc31c609e653b0e116324cf829ccd5cc67c5ed7310e2bc608a32f4b98be8af324eb19f2dc3ccc7344678d501a2a3992b98cf15f35433ca33bc5e44483cc893441a238ebc96b665910b5b321d662cd15ecdb03457316e2bc6086898e334f32d40a519ac8868af61a25a8b31bc3346494629c31c6485847d2d48937d6f)
(k 9 17 0x950c718f254608bb13e25d17062ca726c5b86385398f3349f0cd12a214cf61c61d6b06382d976978cf053b0e6689758c19ec397564c30e0c794ec399a67830e63ca73345d89727d7b0a313615235646ca5182bd846d6f29c2364d8d7ade182b6b260c9a8e63d7b2da57cb5b323161b6608a399b5ed570a304daeeea827c9b64c27cd50b796b326cc8ea885644be94a1b627c5189b15e14e26ca909b294cd61c2945f4a71462145486c4a526d7537c5cc2b64f96f5dc27d5f17d4bc5d42dd6f14d0fa1c64fb3e1995bc2be4faeaa385849f5cd6b0be8b5aea978baade2faaf98709d2bcd104d93e5bc54c6d84fb3e25d872ea6f9d618f3342ec5d4a90c72fa5289d0b72bcd117b37c37ec89a13622f6d59991ab2f6b7ad60e31265b84f95e2d65381cca933d873bc18763ca98bca8e14267851cbd27c1166794a30e33c990a309b2c23e96e6b845c598a993e175324930a73e51b0c903a9aa258be86b14735493157192192ba90e12619aa993e2ea304f926c30424cc90b33556b02bc48b362941bc9346ccf37c51cc78a9b1619ebb8b595e13e2dccdaee356cb99f19f25c2eebdb1e25e63d7345c2a66489b17a33e5dcb76c451c62c5782f4a126d8f5e45cccdad6ba82dc6b89b5d4bbb2616e0bb5cc1fc4d8ba88b2cc26cc70d52bd9b4bc46c2447b18f1bccf0cfb36b5ac617a54c978609262ea11e378931323aab099e0b66485e92f0c124c29cc908f33c8d17717109f5dd1b2f65b86383581ac991bcbd12f35424c9789f32454c8d96e25c9b08f16eb5b0e7184bc5cd6f2cc25e598b78bb1fc47824cbb25c5383e8c792e22cb73442844d95e1661666a98236a36ac382959f0aacd99e1aa1262dc6aab61a25d98e1aa66855cc399e0cf61d9f0adb0e55d8f15b5bcd73ccb5)))
(br 163
(br 105
(k 9 12 0x32237c30654cdf2d46fc3d46fb5654cd11770af5cc3455b2a6d885a9530b53545e8326ad96a67af23561822745a8bd7956b08f19e2f2af857b1e1921cf30cd13bc37d752e611ead98633a2b6d885a8955d4af1c75cdb112a648b55d46559d6e4590b98f71be6195b1bc1c6654b595e1c62d4cf05399e2acdf5dc354558df06f9aa8b813ca99be3bcc91792f437c4e9861be6d936bd85a86599b2d65ed5f1ee2d62eebd9be2b65ed8f0bd8ad97b334c30a93445e4ca98a2ee284d53bc2eead841af667aae1975d4c299315b33654d790c31aa2bc356d0aeac18d89c15ec5e4c18c18e3b36ba8c2ad638ebd8de14e1aa598d71cf16b37ccf8d8af61aa5d4af38c5ecf70cd18a14e0e6559921aa579debb8cd97517564c1ded0b06382deb0656ccd9535e471c37d930ef1b6cb98f5ec3bc578a99be15e37cab1f22f5771833263823057b6549b1532d62eed58d5b0605a9be3bdcf64cc786acdf1deca99f5855d)
(br 85
(k 9 18 0x15e14e324b71912f2af9d62d657cf70b71ee6d8e39be0bc9aab982bc164b093ab99a25acef07f0c116a6f8649d60c90f73056b0c99c65a95f0e3344b715f1be4d83ac67abe54830c14665979345730852ee3256b3bd751772de356bf8648b08c99a5382bb87049d1c1684245a560cd53bc0f2c1875b4a628306cf9be3bc75abeae8344669d63dc344539b616e7185486493a354ef0e30c33ac6f86a8c53bc1707b8af09d0792bcef3542ccdf8ef1aa6f8579c619a344654ba9927583d464aea3346282eb8a17515e5289d16a1d6628e26743226886893a1d66282bcdf3354d6e43ac674345913bc14ed899e34a3246a9bebb8b213a778a116e1a2618bd1823145bcaf99a7583f9aa32c6785b86a9de7b8658694a93446a8ef37c1465b8eb09516a57877aee718de0bd2bc7781327795e0af3bd7715d07d2dc5a9ee16e5dce33546d81de648f51aa418cd2a66f818ad28e31423bcc906f3346f9d6428608af0b706f17f2bce31ea0f75bcc33542f26a8c33bc6682f4c915d334eb0a736c264488be8d50a52d4ba99236c658648d530c1ac4489114e60869559334df26d7b)
(k 9 13 0x64457d7509534abd8628ccaf6ca857cb309f166bd8cc95f2dc578af9532f62a5755ac694ba85798a362bd8baabeae814eae8cdade628971824d85288531426c25cc52bc26c668d118a5485285489b334a75ec18a8d85291b26ccc82949b3042a57557cdf0284d55ec20cdf0d51aeaf9ee0975d46086786794e0f720cb989727c6faf671830d730af07b76c274c33062e65382146194accaf61ee16e334664eb186bd8af5ac5ac7b86199517b29c9d55c35e32a618a72742dcf719b2bd5d0bb89d12a37e32ca93440bdb56d8aeeb586a8852d66f8578b093aaeaea77830c5d44d95b57c55cc51932be5ccb73d446c5cd6b17b32c32c5b93619e2dd5f0cb35cf708f30c5189366c4b8c115705dd9b5d4b5952cb864cc526c26c4c86087b07b5d4c90c918a19a4189727c5dcb311e2bc6f1066785e4753261acd50a9b3625cc9986bd88d8c999633e3457b08326cbaabe6f8d887306f8f6264648bd0a98debf93617f1bc4693e2bc1cc5799e3262f2ad96b17f32e64cb5aea067aeee18af057b864daf60af5d4ca9935ccb738cb5)))
(k 9 17 0x5b4c93621de6aaea1a5362b9877b1613ad098315f644b19a218aca8b999105b4ab38c7596e1633acc505eb621d6c8abe0c30d52ac2accf14ec59dec38684f30ca9872ca618b29a2758d55bc0c337c13ea98db19e2dcad992bd8528c390a2ae5a837d573056d0bd9866986b8b597b2a633cdf1792a6614d557c2f667861b0656c27c5b87795b2ce5fde51571de2dcc75ac16a6986a9860ab354d10c3294b58c9afa5a86189b2ac2dac999e0a519a64c9b1a22fcc937c3045fc61cb589b2ac5b8b5354649ee10a13e09b5fccc9566a8b70b733461c6499e18e33cd13bd5f02fd970b196e5a85baf66a8cb8d32f62f65a8d5060adab79be2fe6d85a8af8af97e34cd53d55346c61c2c6688c395b2ae5a9e63542fcad9b60b52aeb69be0cb2fc2d4a999b0c95acdf0df34461c6f9aeaf866d5715f2d654cdf34c30ead9c68b8bc96b0c18d52d6d287babe5582beb59d636cc90e30eb1562bc3249d3443ac7198214e668af85596e6a83bcc926c1c636cc90b71de6a8cd2843546d831d6b13666cef1d65fb0e026d6d38d872d52f5241c63bc17aba865cafaea38cb52de16e3557b45c69ab60bf36c5ac5ecbe96b57cc30cf1b68d8b5823cd33d4186bd8d0ad66f8cf1e65a817e799a61963165985ecb526c5f9be1a61ea6aabe8baae0a52d636cbf0b55bc35c35c2c66a8d746cbf2dc61c6785489b32e6f8558559be36c1c65a96ebf86ccab0b51aacaade16ec7af622e30c0a130cf53542ea7a96a3ac6cc62cbf1566fabe0cf11726ce7836c9b37d872be63cd354d3d)))
(br 175
(br 100
(k 8 14 0xd118b61c61d7b16130e2f62dac38b6986c59d63dc34ad291b5f4df16e2cc0fabf94236a354b2ace17d46c34c992ba302b59aa50821cb589b46cb31993025746d58759cef17b09d344304c2ad661ceb15735d4906296d3ac61c14a6b96737cb28284a53ad4954c294c295d2ea3142cec2ac20614a1524b09ee2cc302c29752bab39aa0ba96737cae99656cd70694cd0c534cc32ea3325d4584d334459cba9be30a186b3aba77858d4d0bfb4a35ec2a9230ab08bf8df5d4ae9d6a38558c096d3142cec68da85296b2b461cabac25657d03045c9565a8609362156d0b796b172c69813545b4c537c53468862b0e16a2fab796b06a936c08c6981534df19913e60475ab22d610a29416a4d982314df5b5a511b11b0d9b56b6ace02e56d2ad675ac4d8b58559a21a2a99d6ba83026282e58d3541a65258769499052b4a354d10255d33220ab2956d345750ab05c9566a89f09f31416d2ad675d4df3bd43)
(br 105
(k 9 16 0x1be8d815a8d96a17b2f28d9ea618b58598a146c499aa0b523c5996e1aa8b85ec8b89306197632cbdafa2ea5f4c4ad6aba7a05aaf27a8df0d74f5530ba89530c162d28bcb2215d26ca10c1aba5cc66c5b8cd942bc85e4ae942bd8a493d2f2b59ee6a8584bd986628f907b9361623145b89e96a6585d57956cd717d16a1892d42c65aafad18be9492c21f2132584ba96e5aaf211e5aa925ecc898130a5645ec2dd495e4ba8be9571855d56130c2aca48a496e16eb09a27a835d831831ab5f4c985ab02b08ba8c1a36bc8a49795ac35461af61b32f6598d74f4df51c0458e66f8b6b2262826c933225acd50bd05c8b1354df5d40a99624d8ba9aa30e678b68c3afa604a3956302b59be5a85e4be8e619e6f86fad617d097234b713224cba8ab3440b58be2849328e5e818ec09261263d8284931a35f4bb33c07b67c5d863ad6c09630daa36c396e12651c61d7d1812dc5f4164b72d6ba9565a9ea30e0d2932c398a1be31a156d2af25acd51870c7b0e678568b95d5913bd43)
(k 9 17 0x61cd118b05ea2e3dc17a5b55b61cd709909d2ea8b9ea3bc75862cc3052aa68b85b58b5acdf4f408d2d67a8852c419a6194a31a1e4245a51be6a813e33d1b050af2a99aa7b8668cf1732b65acd511b344ef0668d14bceb09b2b655cd752430e1365d46941b57556d472a63120b726d8716f51c2a68b8c197d1b151d5b5d53d05b8678b761c73c6389733e3dab617a3565b9361ab2dcbb50cd708d8658bc9261362fe5096ed28b5a7a27aa99aa2d635c142c49791ae3025e4b70bc989354cb5245f40b9355795d5610c485baf26a86a8c359d5d1671061425b8d733d473dc19eb7961312594bc8d4aba2ca382be96b17d59d871671875f4b5ada2d618762cbd8baad69e86089e865b162dab598629227ab59aa89aae2ce0d734661b8259c5eccf524c897f5f46a57515d5e45d4356ea8ba9a2c196b5845acb786b9675d459d7b4f54713d17118152459d75294c7aa61661f210e6a9362a646c9f19e039b0e6789b17527a6a9260a51264d96d62c30218ad58c12ea4fad60448ca3c8baa362fac385f53d664126294cf5b45b4c12ad4337cb5)))
(br 105
(k 9 16 0x798db2fc778b09751f258cbd8658ab16a16aba97b38c30c177524b0ad62b65857915904598ab0986c0861aae2f2585753bc58c2bd7b63d470bc8d72fd531471875dc798302b58b1aee61daf2bc1deca877ad60ab3bd877bc15ebb82acbd9dea3b9e0f50bd95677ab2df8ac96b061cef2ac6fc718ef5ad7767c1767987995e1c63cc77aea58d8f50c63c1869e861b020df17b3bd495ac2b6bdab20b51eae0a7ad199130a5ccbcac62e6ba865cb50d73d430c6f9970c7b2ecaaea19ac48ca861aea778c4ac6b0828430c5b9ae5a87192a3bc5d43bc33c956145aab615e2ea2548f0df2d4598599deb083e47b8c19be5aaf2aea8e16b18b4f45f9ea33c6d8b58db16b0a10df63cdb4f5130f92920e0b165f9e633d1708f08f1867a85ecf50f556ccf16b2925e466c6dac25ecdf0cd1732e44d8b12ee324ef51d570c79170f333a1e628e77ac26896b1be1927e8ad5d41e631e19eb1868aea634c3ac22f6ab8b58f35249565419e22e4d83259719e2ee498bb956302a3ac23022c4b0ad66f8b6837d1716d27a34e66d8b33c2bcb758433d5b08f15eb59c618719f58c8f18f2925b42e56133c584af3ccb50ad96a2ee58d9f0d163c37cf90df0af2dd6b08f09d2642ec63cb70971613bcb9344568df8b0b3e15ec79572d4f30152b085d23c6f9722b4db0990bb95b2e258c66c255812f6106ab847b0eb093231e18b61d612b655c56c55a8e3c8ad8cd9a728eb09723125096a06f55c18f1e4b55b4ad33cf550d7d)
(k 8 15 0x2ea18a6d87e9aa30e7b8b69c62fe4bc29c302634fd30a509b61b654cd70549ae1b63552f3dc5bceb059cd11855ad2f2ae77a921675ec665591592c6c283147ba9a3bd810fd34abe8468bd8e31ae3acb70d2985346214db3f46c46156b32a77a920f72dc758fd1953bd750eb16f31430c7585a9ae7e8274d51675d4274c53bd6151c18a5d52f2de654a736c16d2d5750a72de6d95632a5d42366556130e5a866ad60a929cdb27c0e65a96b1825b8af0ca9c62eab597635c54c2bccf9750e361cc7ad61475d4c78a394d1915d4a997d5bcd13ac19965431a4faea61d6b0ca99a30eb594e14e4bc2c2a382bd61654c39771755acab0a92dcd13bd43)))))
(br 174
(br 160
(br 126
(k 9 17 0x32c2e6e096d36c5195a1c21566d8b383eac2f2836c490e156c3095a112b69921921c262c98876ace324ad1612ce79458427e988b3ac2da8ca0c2568224c4bc268432c648e17256d2f5751470c594227e989c233258470825c51a7e9897a0db4c4509612ceca92a2b60d71e56d15316d51c9f89fb160cca9262ce12542557318f13b28c59ac2da858498b1e51c508c965446c35d471af2a628c5ac408c911211b28c7935d6d14262c8c84aae60e74fd315d42b6708df0cf1991cf6a57d31619e73cd1b0e6253b17d2d6a3858d475d439c3245b9ae624ba8bd0c59da28ccb4fc73caf19e63dab33261c664d58ccb065d5470cda8eb185d59957c37c33d9955c5dd170df1ae9fb6a0a10a1116a39c21ce9f856a76caace16e39c142659da5f96a342342da89db2a62cba97319556c1aea393b1ab524ad81f4b51e122464ada438b68a495b2559f0c1aae46c5b4ad82cd6d6ac5b5954fc62c5096154c54cb08bd12a285752fc51c9d85096f2e6356c1a920a12fc32a5092a2f42844a96ead862c6b9920cb62c47922b69b61c175467cb18a3aeed08e4b5228eda8785b518b725750c39b512ae489165451c9f9751a16d424589382392d48f09c96556d03c96a244e28da9322145e8952ea6559959cd5)
(br 72
(br 106
(k 8 12 0x1773bc5b8778f34fc5ad1f1612da39c5b469b4213b63cef13b0ef2e56b0ed1d334c62caa9613bc3b55f1471895542ad6b3849560c196e482ac4ecbf60ca98b926c2146387d18d18e67c8f1492aa5084ea3e5b88f96d0a123e3995534cdb18916a0cf664c49da28e4ece70c4aaa6d46658557c1a162c7558930a3f8c599536a614725892dd6d02e5472ac67d3b2b6d38cb2bc6395707995e9f9de19e276c282ac9db0a7f4a49b56644fc2d455a8eca9c2b385dc4d96a2bca98cf136b68a13b4b39552d4478a12acc795623d8714228e59caf38cb70ed1490e3312aa8ccace316624d2ada5aabe13b6243565b9895b45549b2be73855d5505babe2aaa39c66982da5f89b5542d58b2ce34cdf0df24c6899e34c6585a98e30c17751ccf2a6558ad1d73562be2ac2b4d333c2d5532dc624a138513)
(k 9 15 0x39c11a5f8b395f39c44cab0e333c27e66489ace39c3ccb697e5b96a1ce1ce5aaaa19e09f9de22432a2e96ab396e2aa69c0ba5b8aa9a65a9ce23e3bcb586145d16a5b9e64a82545b8ba232569b613620459d470ab94744cd30951a628cb713f0d3254584b50b5065aee67b125855507512ac2a2616a089196c485bac2aa8c759ce3060d1b0509a631d852fc1d45554710a51809f1bd8313b59d8528e4a9de16d0cb19957d1355432d850ef11f57c5856d1852aa5b56b16e5f9d60cbac26255512a6d97a01c4d125434434e6892ac487395a28444c6d895215850af05528c6d82dc89255550d295f1c519e5856d0468895558944c2dad0842b32625672d4ed0ad0db16d2b58b19559c724a10bd32a6c428c899b16247518b1676d471460d8952451c6dac235e62c18656db118b0d32cd611cd362c499960c57c478b344c276cc8c72c2b3b0a4a84e9d105092a1365dc6393ac488509d35a625610ab0c292a898a36c436c3624a9ad624428c4ac25eaaa0855b4b98b695a0ad10accace31ad88c69675845558904ab2a32a569a5155625832d4e1))
(br 90
(br 60
(k 9 15 0x15f17517526c5b9ce2ea3dcd31752be2da5c8a496d2b42daba9a626cdf0f71c52da585671a63aaba8bab4a2da5255f38c34217733da5554524ad11318f714b38baa264fc62d6728e54dc517526da116b27e51c4d81124db1e51cb3baa30e60d496d426c2fcdf1c63dc5cb4ab684f8c7ada59cd28b3aea0718fa47cb38a16ac678b6aa67b863d6739cb716b2262da7186c4b99c6ba85d56d29273866555155332da83eb5223e13e6b89b5b4f70aab32332da97559d5f3542ee678d50d518eb381166a8c3136cb97e153555751b513f684568c7067a26e282b51313660cd50baa3e1aa9f93b2fc38ad09a917515e5f8b959d6d1b133e2aa5b5133060c316e36a4daaa5cd751c92ea15a30d9959d5f3b40b9b8a795992d658db12622ae54d8b098b62b985ad5759d7506aaced48316e2b922a6baada36a714c786d5975f4b69ad5843106b57538a6a56d02ccd7a364edb52fab08b092a2fa988d49611a94ed6709dac2aabaa0f718e28d550c91f42a6aa85593b33c6394e262167262f2b326b4b09a9254794b096d2e4850ba8d29974c5c9284e1)
(br 48
(k 9 17 0x3ac2b4e11615b4c48709890c73b4950950769b125428d8905592a70aaa15714670a623126d56d0bd584b69313845c8a1026d47384c319232c6782cce13545ccaa9612da2f4d70658a1554c59732c27689f9ce43aea0ba8b72da659da1da2bccf0f315633ce11ae27e57ce70388ad2322dc3855f30c7182b4e12ea1c2c48c3abe678ba9ae3125d4bd2543b44ecc486195a5d4e11c50e1624baada51ace3aa2be2dca115531a584b69891475d4bd06a96e28e56cd32be7384ed7717557cc48f28afb6a2beba8aa97567d6b1671675d4b68cf88d99ebb98951c5d4c4afa2622eaaa9893526d42eaca9b5352b6b1e708c48e13ac31267857ccf2daba8c48b6aea708b6826d7557c5b9962be5b46a45b9426a9da89857cb68aa9365e85d46255557cb08ca97519957cc92da6b8b695504c9ae649a60449ae28555038b32b39a90b95b42845d4892dc5b4aa9a66a8aa8d51877143556d0e290a6c5952fa1475545ad672625b57503692a5b589384f7)
(br 204
(k 8 13 0x2ce226c5b8a27ebabfa3125d4345191c2f28f29754c42ea708b989d9831c2c48f2963316ba8de1c20955d4c926c3844d8688fa136449aa0e14ecab9e6aa8ba87692a0ba9dab3bca15f26c1466f8eb0e75d4354f732412a649a6aa82d6f2a621462ea53aaa2b4b39c24281673857579417557c70ace17562c710aface4c827eb3b5e18f5d463c9944c8fae6da82dceb075abeba8758f2a7651d891aa2c659c4c8624b71369d94738c34c4d8af96e738c49751e51c4e1554bd1ad0890b9b1ae2abe12651c448569a62dcd515f16e8d83ea7e3623554715f4ecf715a16738c0e26b9ee4a82b51928cc911314716b714891aac48af82dd892046488d07123257c5d05b8925681c51317e6a9a20fa2b438885059c715f459cafae6e298938549)
(k 9 16 0x3422e8b392a2fcd69a51ee32eba95f2dc342ba8ba8bd1aa4489b0d0aea28c7b992b686a8224d708959c35c655670953ccd108b8d58f751c9d912aa96ec4857c953124685689506b561089624e32f42b4d10ea9a2baa323125d4e10aa835cb7065325752c219242832c7f2be769023845842ce6a8c5aea3f8d3344624a11891aa19e2f42dc6549b355550bd254624d286ab2a12a5857505ada535435442b8a62470ca9aeab69c23120df5b5752c21d62bcbf16116d1c22dd7528cd10ba9ee254c91642342c24d834250936aab1218920428eba992b68584950956243b4ad634d55acb08254d16244ca2623e3566554715f54d7515b2a65bc1a2c4ace518274e713b3ac4c97e192153284d519e7b96e1ee59c62435c992f4624a10ad34432575464051b4a31eca8b2b68d105eaea214b08fa36a5085d4f2942214ad3844972436a408c492a35c6513234c3e87692a1a62cabe4645b81ae5b97a15335c768cf1c6af8aa8e334c6a8e21ee132164d316e12a8c9922ea26411a2c25549b2645ccb0838c811eeaa96e1ae38c712f413a3dd19131232ba8aaabe648922b6464af9720ba82adcf5d4caa62b9898b1656c75561164951751316d46d5611c43ca5e8850e2aa82c8538bd1f45d4988e22b449384584988ba86792aaa8c78da234428b09311f411a5e8758d72dc0d4d32041ee4284a842859555753242542558d0c97940e31da4a8e16d44c4adb4ac185e97e18d254f2a260fa2542f4708c9555ad1190e32fa2dc8cac22d62dc64a621c23b5555d4710c5b1))))
(br 106
(k 8 15 0x16f0b75dc1eeaf84a9a63857306987babe8fb0a5847256d1b103c97e2ccd30c2b1a7089b1b42ee57d1308f9eecc816464adae480b21f4c93dc898a98aa992ba8c291326457c7b84f8f72dc708f2d896708faaa2aab38688e2b122d664ada312b78f72ceb591327617eadaee2d62dad5b16316624aa8c493b6146ac6ad555d5990ad2aa382625991895b59502c96e2b43e8990f757c44ce16c44ec6d8ab069d6d2fc69d8b142d58f2cf8fe30644c8f86981e56d26c5b8899c2a985f8f717509b3dd5518347d5f15f59cc717517e39c2fcf704ab125849b15507918b12e4a9662b45243c9427081843c9422aa5d8655552fc44c0de7092a598ad34d57)
(k 9 17 0xb91921da15331c5358d1467092a0f73843b46986d97a3162d6989c2382465730c957c850e09921892e4ed0c93dc05b34c691a625c7f1462b66383210a5c81b58d11928c2acad98e308c9384956c414607f34c71254568768e13441891ee36c712544c97a0592ce17456895214c9664136254c916d2b431c2767bb6214e2848508529a316b08d498e1473dcc586bb3e1ae518c195b31c2cd5f6c421599254e11e5850eb1a2332b38192d88eb1b167c3629fb168c8ccace0bd3451f61451c698d88d892a362cb854db131659d8538425464a32b0864830a62d3f6c47f59915765ce10c9172d2a62153312f08c58a998e1c2356192a9b5a758d5b4ae481465ea8e35ea98b913132451d676856d5d434c17517518b3adc91ee39273ada36c850e7254254214f734cc90612e42daba9613620b71a431c1918d16731c39ca31845092a1562cea38b714234c184b905b8a154cab98e0c20c461449142254c92147042554930acc9c2ca8332449b61ce698469531c155c54cc71891ce4489935c6b4625991535d42dc993ac5d453851c5d56d28c5b56737c55c55ce70b39beaf93b16e5f88c93b0bf57cf70df34c0cb2f4f713b07f11a7b8b72fc7385b96d28c4a9ae10a34cdb16d14636c5f9d6648ba9da0e49d634c7399219269430aea1ee36c75b121e4769421963128c8c48bf37a5d45843cd8915f17aba996e485f85e946cc8664d336c2bee992a68822455c638a31858910a3264ecab8ab9831ad59ca3b12cc8a3867d472ae2f5995d4356c297d5841eea38cf97731e56c654beaae10a5dd5f44c0855ad472c657c51ca319b31e57d535d428c6d8c94edb138555)))))
(br 159
(br 140
(br 90
(k 8 15 0x2fe27ca9862c930cb51cb58c593e066ad6c59672be559be2f21ae17210e27cd732ab59ee16b37d7514718b2ad670891ae2b4cd3242ce09357ca98cd63cbd0ad97f2ce5e8ab51c17316d3dcbfb3e356c197a5d42fe5eaceb585984fb161660fa5b58b1ae7b9ae6bb525fc2558b19556cb6aea28e5182149533454d7905598b57ca3ace649c60ba9c615f26cf71675acc118a0852ea604b38d8aea3047d254519c664858ce332c66857cba9c6688d32dc2a610e316b1ad6669750ab15f27c12a4f84a9562dccd04db0666ca304a96e1365e4f28d7adaa995f5d4c93ac664324b5885034c952da428429461c5c560c334142604bc99a6995a18a2b456cc5946255891c505e59b26c55a8e10aa9857d8b2dc36ad18664851f2e299518b794c6ad67b8ca82cc578d716eb58c596b57dc559c2dc26c2f2d89a9332428b754c3255f1530b762c334eb63c6d437ecc9a9302b695b1bf59d6b5d4e1)
(br 98
(k 8 21 0x1463792227d8b136146648ac85185586f1cc1bc4b9021e450afe0f2bc83c8a16145fcc126c5e4508b18de0de4d9226d8378c59be2cc578ab59c06f1cc12e28460afe614bc9366d84293e5f8122142b18de1362a65b8f21421e4ab36ccd026d5336c23c5e8f61b6408990db24c648ab34c04bafe6d9361b66589f35cfd17918328cb38cc98336c55c36ca3334f90c592231655c7eace28e3365f8ab67c7141bd24c912fd830adb4e59c951670ab5fc59cbcb36ac81cc12ebf9367e84f8730852e49136ce704d86f28c4a85183123785cc6f1cccf89b28cdb2441366d8518de312468b70a70db28cab334e10234cd2be2fcb705f93656449aa6183324ab09d0ab334e10bf1595fc66d5b2e614e1925f8bcab2c19ce2f21562fe508a314e304850609428f823c5385196e3785fcd38e11bca12441023357f0ab30460d5b0cd5e429a378a32449b36ceb)
(k 9 15 0x1ce32418f39c1bce315a2ac28c38e142b19fa3ac6f36cc10873445c8ea0b927c558d118239c5ac6096e664c98b70493cad88cc8b75e4b38a11571d66c5813246c4b91949d0db171224f283f4518eb2dc2dcb90b717226cdb08f9723acab1673ca3ca4499218132426c718eb2aca11942d66f83a84d84d9791d4fd08f146cf9b62d67087e96e5699a028cb76c4cf8a98b71c9284eb3245c8384d11752dc244245890bf1b6d88658709b65197a1c22f4b91d40de738f71be2ac28c8f97a608fd614244764f2b321925b4fd132392508e11b12e4292e48334fd0e1192cfb32392d895a056b326c49130436c7381bc778d4999362738d89be648b58b71723326c4c9384324738df3049d0ea9460c1b32564a31995e5c30bc9c2ab8f29d666aea1ce0599ce759822b20bf60c57d593ac6f9670a117e26cdb1993620fe6982fc993ac62c759be4e8564509d6609921832b259ce71c61c67b86089136cbd0a316e0db28c4d8a72f426cc91c92845c9c2c290a0c917f62ce70bf8c094262cc93ac718649a61925c8db0ab1662e45b8b998b34ce11530a338c324eb17f2ae2a65fceb14670859c558a13f454ceb0ab28cdb3342b65fcb70b58eb2dce31890bf8ded791f13634cdb1af2b6312b39ce60859c2e96e14d34ce11721221de5b87b9920de34cc082dcd3166488a6956708384db16e1c66494616b1665b8ab0ab36c649d6668cc8378ab36c5ccd33f4142306b398d3f41665b8c69927186bcb996e54c284518b713e6d9d617f3164f96718b69ce7305950a10bb1a73ac4d8c193254c9f57ceb14e3dcc93042447b89f2f438c7b9a60e31825b84e871b62304bd1d6688698326c1b4e648c59a27382acc90c92dc344b90b393a5e8b98cf89160cba9a6708382c6942438a30508de7587593e26cc11a235e34cb91c21820b7142608ba3841425197a2e43849f244db61495)))
(br 175
(k 9 15 0xc931a2acc9864b460b939c304c903c8c92e4d562c5aca985e4b50b51e4b90eb16b35c599812f264aea05a8bc972ba90e0cb382ac9813258318905cb4e6a8850d39aa10a2d67e972d28b58a99aa648d38d391a628d39890ed0ed625ad0b7b4e5b8a98c0b56e28e2b0612660cd5ad65a8c187e972ba97e1752741825f83045daae1aec69926a8625a3356126126708c117ae285e4d51c562c5e8469ae09b62c35d3b3858f0d2b1668c598cc8bd1c26b8c59e56356b19f3325d45d5790c6b8ac09920b2062cbd304e30d69aa658e11f4b72d4f70c50659da2f22e4d5284156c08bb16b2ad3b16b0de0d52cc9362ce30ab16d30262ced32c1266a97e04997e9d8870438e22762e4e111a559be0e15acd716b0cf996768b585e5a72d66253b38c302e29c162c38ce10e135cb72d468cd58d18d196a9d8624a11892d58b07094216e24cb5634e70d516d332314bc8cf9a92f25b4c696ae286a4cfaf2b281ae5ab522d6cfaea16538ac697560470437cfd614c959c06996725460cfd0ad156669922f23dc6ad672dd650e11da0b59ee3ac8512a64b0a09516b334284f70bb39c33eb38e98cb60c284608ad1767b85699a13b3dcc1b0a648ee6a81d65b8ca3543f43f4c09936b4c1b6a28e3245b95a0d7ac63ad830cd192cf85acc935c950b70eb67c67ced2d60cb3b5832fc1ab70c3258d7157930e9d9891ae2e661cc4b5213b6358116b67d670b3064843963354cb51c33e6495624c58c6589b2dc38428e3b9aa2f26486a8c935d3b1830b3624b38b68e11926b9815acf72d549)
(k 9 17 0x159276316d2a6234e32a9dada37616a719ab1763824ed8b59c1b6c59592cec98628b505d8519d6c78629da302649591af36d6d16d04d96a355790db6bd490685894ec6bacec18488bc8bcaca352b69897ec5f9a31a367c0d7625fb0d768d750b559c5e4d18695793825b42545fb464db062ca624624fb9c10a35e4b3b8a0b559c3542bcb55e5a131e79ab616e3cc31a7b87bb823f4604e136c32c7bad60799824a8cd2ea2ea7e8a49c135436cc198af08314b285b9eef091a1221c24a8c11fa18f3342dcf706f60c38250ad623e3dcdb3541cc6598a182245657343842e453853b2a32a2e4a136c32a2845c9b6558ba8db0c133436c913cc1b63cccab7e5b83cc8d1b66558f1c11c72cc68c274f335c3dcc6b161b662ad6d281ee4398f54c2dc12ac69c28b8a98b72ac63434a66975384316559eeb58c78b196e0812848708115b2dcd70439565784384a9a535cb68c55acf32d4028c950ad1464298f1bc3358d384b6827c6f03e92e428a314e7e8758fd314db0d312a59cb6aea2fcb3b461fa6687ea3e1c20872d56d3dc2da7b96719a2558d0950eb5b45f8cd03f9c635463462c85384f71753f46293e0d4b26cf8cd2ce10e334b50d519a0fa5b4438e12d4f70cd1ee2dacfb1a1955d4eb2dc5b414e7096d634db5ac19a76832c519c238c38ccd17e10e25cdb2141aa5f87e9b633438495635170d31de76c5d56d0cb0fd36c60cbf19533439e63cd31c265cb69ee1c132ed8b5a332bab161c231ab68fd35c5b4eb54cc919b2ca19b3257516d33e34a342b68759fabab1e0c6acacd8851750c693eb68fd63cdb19b19b5956705aab60c52d4ed1b163c2bc6b99234a314b69761c2c58324e10bf314302baada758b298d36d8339d73)))
(br 157
(br 170
(br 90
(br 179
(k 7 12 0x19739ec38f68799aab68cbb06cc86fd992f6ca82aeccb2e5ec6655f5f430e65c1be6ac855b5c50ee8c55b45b982d08d09af1c53b2685991be63dc31a16ec31e67b5a6bcca8e18ca98f6eccd8cc867b86d7bca37831ed6b8667c33ce499f684caaee33268411a6b83799e28cc50af3846bc3044c99e5b9e6c48d68718df70c39c6b8c48d68d762c38cbd2dd971bd0bd02adcf62c79684e11ad32e6245f59f03cdc95f5af5ed61)
(k 9 14 0xca873b124687698a054dcf356d0ac2664c49c218f55cc386b8c527c56caf0d0857a8ec48624e166426c4c8f20f2428bdac26f94630e1cf65c73d9f5dc171695572ee2eeb586bac26298a62aee1fc798c3314a31c5654678d0851b3e468738971d65bb120685776b5895b426d8b31e5f4cbb62136c499f0e72146c4c4aeeaf97e1970b1b1e51d891895ecaf82bcbc97b214afb62cd8af8a39c64d8c50af2c6708468e13cc3ccb76241b41c23c8af16e42b62248c483b5ad57c284e116e6a8bb837b1e316be8bb8b18af63c2bd9f5ec0bf73cb1b3e35ac7b2e15e17acdb12b099a0bdb621b15dc99182584ed0cc9125844d9aa0d526c61cccabe2da30ebd8c3abe4685e96e2c224c558559362dcc138c2dc57d792fa31435460ada35661d8909d30e2dd7b39c362584d0860b12468ab9770bb9da61d7b18919b3b58f26c5e4c489d0679c66084db32af8c48e70c133c4298a6f8625792ee33e0dec791616d684d88850a15e438c598d7354685611e430cd88d897735c6a8ab98b5849d385130c314e186234bf06f1e6060aae79936186af862cb5abe5dcb08305771572c2c785b58f2bea39365e8bb8234c15b4c935c31e0de6097a15f02491212a60b1e5e91a10a10ac79927182f47d0cf9bb63cc92dc1f43f85b97e2842245097717e35d5f063c892bea389316e2f49b354312d097906b98b33e55c5eb12cc8c48c497a6a8bc8d51c5664851bd35e6d4d68e7afab085788f12a1776bc26c4ab1e186ab8de28c324a705189f12ad09892fa5e4b59ae0956bccf85784687191e2bdaf12ec797a57db1384f7))
(br 72
(k 8 13 0x7086892a17b59c2bce12f4898db0e108b2f4cd0af17a37c61cc32546ad67384608db15f15f6246ace11be6686699e378768d10609c66a86a9c215e33c950e11366d9121a219e214e10cf0cf384b728c2f4668bb96e08508d5842dd893342744c8af0af136459aa0de17abb8c5ac22bcd13bc19a618136559126a8629466f8b09b65f8709572f62ee584ab85eb62182c48c4af6898b384ab125b42357b1362dca31bd2f61862f4628d51a1254e11dac186c473d8968465c68589584bf0a30c52145ed6136ce7)
(k 9 18 0x5ed890d15842f6688b098a16e6a8e11242f46a8be9c23080f73bcb399f336c2af6b08b0b8a1b6428d5724c901bebdac228d8515716128da11a169418a42af23c83242ce36d8f1ce628bd2142ce649320bd55cd50f3625990c90c95e4254518db6243c9420ef17b2c24a9a20fe0bd2557b3545ece10c4af60af2844d9aa7b86a853992344df0b09be6d86d9d61a215e629465583246f8d70c9354f717b1566d8708d51b673b620f310a2656b03cb8a0c5714314856655706f557314324689deb08d08890c50c52844cb920d7225990e9b3268b120caaaecc8abaf2392665892c26a83bd7716e2ae0d53dd773243555f06a9de3ac6d8649ee5e8cf8af8e668b625f81671eeab91a3ad6d0db12a2ac5198a18f28c3dcb3b3e5b82f44f8eb67c3dd5757c1a217a718951c9324d891a1b61ee558af8cf2c2b387b9925b844c6d9ce628718559be4daf60de2aebb8eb0379770733cd5715758470451b3e0e67598a11a3156d0951d63dcb70df18f1da6a8ca9b64d97e608c5870b3e10a0deaf8cf93e1fc29ccf1bebd87095f1872be13629cdf15e18267af609d1fd9f70c2dc1fd5f1c24586f8428c157c22c60b3e7584f8af0e133c6f94608d1c265c3423cb1eb082557b18f57cc105b912254509aa1be3bc5ec6f9612f20b31bdb163c8506a9b13bd5b32416e3cd8908d6c4314af98232eb083243c8a13bc4d8da16108516ed88d55dc6c55f0896247f0ef0492fa174429611824685f4c491aaf830c4f91a628324509de1ded298965457c3243c9de67aae16e314a32fccd)))
(br 175
(k 9 14 0x18d3163e8c59c526c5c8c5b5a18b664c4bca3022b46a9895e43846ac6f19e346a384fad6182649ae5a86784e85b96a6a8d386f8b70df63c664ed2d42d4e29893adad2fc3042757905e4f735413eab98a17ab297e38a6a46a4c51896bc6bda51896646bd810cf302c58385c513238a665c57d4805a53541eef0b121c57644c8635c534a6a848b128d8c08bd695e52f4428e29aa3e85baca18b694b299b7343026ab6ad88c49c5315792d5131b11a5192b6b0a0ed2d446835e768d72d4428c133c0ed2d4d50b56942d57d0b50d50ccbca5aaf219e234bf67ccd06a97e1aa4e85b8bf30450833c6bcdf64c5e4e2b3665c3549d0cf1af2446bd6d1ae6086b9790d1af267870b5ecc9872d5130b299a18d324d50a130433c35470b8a1aa07735420ccf2841c56a4ad37c5fb5e1aa1aa7186486a916d58cf17ebc85e4c39925b43057d2d66b96a7ba9216a3826157d0beb1a1aa30a4e8c10c33f4c918d2da31e122c69995e4192718d51c21c2214df6a4b5068cbd9c36bc38667bb25a833cb52fc0cf2d4ad0b525462985285897143dc3547158d32471462c3dd8d30e524beb6a356c08d7b1231a6bda92d431a64b0ab585e4791da18237c4eafa12a234be97e17e35412e6a9fa2da1662ec5b8bf5944a982314304cc89d614c9065d8d2eed586045bb1a392bea92091302e28e2b5a11b634cfb6a36a354e29eebc85b8bf13a46c2cad7bc21727bb522cac48b28c09a91ab5e5c5664b569d67)
(k 8 13 0xb09921c2332cb8325615ec3bc70b12c29a506fb82bd9570d4b7ae28bdb0ab395b19f06facebd8deaaeb098a2ae2cab3812a62ac233e33c594df59d7b19f0a31af5ed672dcc10950ad98a6d86f8cf14212a5c8d48ad32467c67856875594c105992e0f2578598af37c55cc1315673f428cab8b08609a55dc315572b65ed130b098a5f8cb8df05995e2fc6fb9e1ab3066bcfd08b15e67c5f9ab65d610af1be35ed49a12c2bd8568de8cb8bf306e799931433d7b0c13f55759c1be0c17146bd6573c315bd2c638accace1c359c4595b2f289b125a8bd86297e1632fd6d1a51b6ad99317744c5247e97b32e5b4adb0659c18a37d6731626213eadb4a05397e17e4789f3144db2e1b659d6d042b8a6946497d0df60ce104784a99eb39833f5571132ce2f259d6516715b5f4b6979714226382122bc97e628e085ab8ab3b4218a2b659d7d15b694db62587)))
(br 163
(br 140
(br 90
(k 9 13 0xbc9532fe64ccb30611e2bc2f49910e30caf8618d1abe4fad618657c4f93619233c70cbd98658c0c90de4e8ab28c38619626d9b28cc360c19e598b909f0b930c57cb35ac3244c84b8993e4679961a93e44f9361552ce649567b84d8624f907b33c46af609f3e56b0ad181224c90c92acb199a6f8524c0b6a35eb687bb2a5e40851e5a932a3065ad990bd90a306deaf215a1563061c49b18356dcf605c51b51c55e46d47157960466d5b0716946f5951991ee2263dc85555b11991222e861091302508817145b5d50356940d456cbb9d53ca0d31749b2b5bd0dac481b583116113306cd9361c560436ad618aadac2708cf95f12e27c22ccf8b757cab2ee679822d64797967cd312e0ab66cb595e35e57d6344c5ec15ecdab6332b583c8af19b44cab59c2f2c995b0e1956b3833c33cc144d9b3065182f2478df19927c2f4af21427c56ccf1567e82f46512a555892c2668498d306babe35e478af2f47085847b3244f8af96e30666c37d9317f6942f4af19b15e2ce5556b67c2bc2f49b5ecab3dce3)
(br 170
(k 9 14 0x738c50af38c59cdf19936c356315131b669834cc49b13324a8cc8af314e10a3057b12b38db34410ecf912146659c62b67384d9b633e7b86d8913141ee39cbd55c19f38c8913636c4f86d9ee4a8718f704aace739b111f09b254429b6bd9821892ce688cc9b133e19660cd890a332c48c4ace37a2ced58c4b06b09c219319f6ac67d9b44c518624a35ec6ac26ca32ae156cfb06738c4999066cc519239ca3182c19be0519be648ab9b11926b8cd86ad7714666db10b355ccf830db10c36257b3842ae26cd7156186658d3304f72740e31be36c5fcbd8a3385b116b06496b7657f17f18f54cb5b62cc867db115b17f63cc1b7a38ad2af2428ca870d7f2ae2aeb5b320c938cbe8db17b37db13042f460cbb94635eab8305a51c76b57b0bdb860c15eca365418234c55aee2eee49990d71b68fb3e07baae28c750db25436860922d8b120db156c98a9b361461b6609ab0e1b36bc8cd84fb56c4848b2ac18458ca870b3ee186ad7d6c56b584cd)
(k 9 15 0x1793121a6b08a33621ce1ee6b8df03ddb158428c3dd7b362c49c22b244cd89a24e84e8c185e8e12447bb620e113a55861ab636d9f0e734430ce127439d6319b2bc7b8cd91f34d7b2542f622634ce11b10a367c6c57b3249d0649ce1de1a67192211e244b39c236cbd214564b384a8bdace12a58d591b65e8cc8d3324fd09f2f61b6518688cb1c64886f8f71ce4e8244e31be36c851fa19b2f635e4b867abe7185ece334c1b6bd9ce1467b92a60b0a14d0ef1ee36c7f0e312470c2ccb3b36518438b39deb08678ad8c1af6738699b6608778d31b63862ccb38c7b5e7088f967344284b90b39ce1ce6d98248811e6d8b09ce60866cbdace6786d9a618636c36ca11c6669fa4a85c82dc950b91426d8bf828ce1254ab3340a136c6f86bd67384cd0e132c6c4b92b436c15a7e9613345181be8f99ad899212239c2b427c9536cc1215950cd8ab09b34c27c973f42de1a658c8f13e7e90a2f62fe584fd304172669570c113a518609fa6b82cebd8f213a244cd192182334b399e14e2b44b89f36c2742bc1923793abd86d92e519be039a265646d822d9f1225649d1822b6abb7a0bc97f275132b23066d93e1595fc1e41ac9116336d7905095e2742cc91182b3af673851837ab3ac2664790a32bc2bc950ab2f219b5351311356c0696c448a26c28c494d2543aa37ace12a59d6127414e22c9d0a760c658df0cb156518cc9b64282d632c4dafed784e8c314622cbc8af66c60cbcabe18615e3797956c57c5186f59c60c2bcc0af259cab19b584cd384c5)))
(br 170
(br 90
(br 123
(k 8 13 0x1891e76ac694f3b062aeb59670d76ad8918960daf0698b732d8f0c35ec5b4284d515f2da718718cd15ebd8718cf9567086685090e6990a11b2be34c234af996c18ccb262fe3124686b97934c1d56bd6d57c1661bcab14270b3632a15ec499f0cdb7ad8af633e2bc284d50af38c334d30ab15e284e1215cf093156312156658d0b36b68cdaf61565b8b58599561be659a6bb85586bcd30d79a6d5b122dd6105b57f2be1c25b469adecd86185599b35469b562be8d8cc8e0b560e25fd891560de704c4b5e312d28d58c4baab68304df34c6255f60c37a618624af96e6a8cb1bb2fe7186a8708c12ac619be1be63cd35ec9b)
(br 102
(k 8 13 0x19f34c5dc8d15e31e6f8eb0af17934c66c8b16b6657f2f660cbc9a1714e12142f65e4d30c79a637855c6fa3663d7706f2ee578ad99522c12444869b364db1217b0df6249b0892dc38c488a134c27c66466c6f26c1d4b30bc9162bc6994210a2843a97a709aa35663c6ac459c231422cc79a61aa1a6438c1b1e55d975843ac37c89076b121127596e1361361fd7903c936d8af63321fc6649b3126c55f01bce317a679a60d11d46c4718559663c8332e7b8a744c49a12546c56116b1566840c2579c64284a8750558df12acd90a4d8d0833c6f1e4a138575)
(k 9 16 0x851326283c9993845b46298258432c6b8e3199384314709bec483ad9b07915e708e30c93362c23c9be2fe47c6f92e4d8c485798926c664e139c57c2bc4d9c6312314d71a63b434cc49ce17762434c85079584e12543045b8d8af61ce10acfabe15b39cd308566ddd3aa78471dc536a584e8856ca9b9ed08665a1624e10bd06f9923d8e71862da1ce35d9b3263f84db121da2b6718eb15613656ce72dc0c326cc4b3616e75867d791bd6c57b16d0e3694ab0cf96d684785790bd2aed8ab6709461362d61825b49b37c19633ced1beaf87c8cf2dc37c648b70b7326af9d61a235cd308531266456da11a15dc0f2d0953183664ad936584d89c243aea08d382be867dcf35a64c64c6b59f1c333ee4aeec482346f4b75243145b98231270b2a1c22d6b68b5b8632ede99f66465cca8e19ab5b4cf838cb73121ce6285599338577684624cb8cbad6b0ace0c78d317767d5b0f3936362adb5618a2ea4d8ba9a618a136ba956cd86995b0d33123149b64ce70b58c9af22fe67d5b31e5b8608579aa4d86bcaf0af63c66cad96b67cd338c354618d299e177624cb0d517f32c9b0609c630663cbf9962b667ada332304c511b05588732c738d89862da67b365acc9abe768578b70b717557cd715f32c2de4d977314eb1991cf6845fdbd02ac64dcf6844d8f266432abf9166a9890c4b3631255867ab65acd308b19934c34d792146646242eecd95b73da110a0f2215bd6c415b73c4db4231e695e11cf1365b434c8566419e2f59962463c1f45eb426f442b62ba80ab6adc7684c49b537a6c56138513)))
(br 105
(k 8 11 0x5386d8f70cb2f44aaae23e30cbb86d9361867baf61b63dc67c624a11a23245ecc11b421cc954ce10db5ed7536c65857af656d9f0bd3dc67c7b8ad993385131fc28439cb309511a1167b97a1be3dcc155c9d0ab12a29c508182cab620dabab1e66cc18ba8e3b62d699f5e4c4af62ee312362cbad6362c98cbaa63625e467d975ec5e457ab63f838464b2a30c624bd05ecc3284cf0db19e3067094eab99a15b5dcb58adaf23859b2d6336c799315b1c267870870b1ed5a2617967d7b0cb8cab4ade8c49795ec2f4cb0df06f2ac5e8ca9ab2bce160c32eb097b23e26c384bd36c91)
(k 9 15 0x2f63bc61828ced32c6f826c8f97a6d81423dccb1fc12a5b84d98636d7b0b337c0a13dd7b2ce779aa0eb2ce778db3141242f5b119914e2f47f17505097a4a9133ac1c16656d06f90a538d88852f4b0b3e0c51bc6c46590a12a5e96128ce10354f7071b625e85bc9b36d7b0af8b721c1be4d9b6758719461d636cc530457c5b8c508d14e67ce10214e11fcbd0385751aa695b10bd2fec4871cbd5e57b042842b4a7081fd752842dc62982758304508eb31417aa98285cf0856958338411b15ee1b1210ad88d2aea3057b28ccd09b12a1c23065799f2f66a8254ef08b3acbd17b04a9c25e9a21c65ecc117b0619d65e84784a9aa21430cbd3842f48b3343bc355130af06193a899c25ec6645ec70b12b38658304eb1be4d8b709d1167099a3781c6899821c65e8429c21c21e438c70a266a8708d52541895fcb79363842feb596f2dc6257b36c891890bd9c65b96d0c19a27783bc95384a324469432ed099521474455c795e43bc6957532e2eaafb321de2dcbd9aa0eb3bd610ef6adc76646659f19955c5b46959928c67c758a9b1e55d795d45b462957354664990cbb92b082ea3caf2bd93a34a384384db3260eb1b6bd9462eabe87797b12a7b8758951ee5b84685989b2144a99ad88cc8b5b62071936d08b3b32b684682f48d14ed882f5751b64daf60852be758951c6362bd8f72dcc13242ea7087092a2ce2ea2f45d4c91892ea68946bd8f09991612ea2f4384d119251b061461322dcb09ae081664d88993141c2d8957355130a119217a23c6f936584db11315b2dc08536dbd3142dca31770a318ac48db362bd98233e59c0d53851366c56cdb15b362625ab05fda52f257cc4a2618abb8cf97759d930628c127c2bc2b6c493a354e160c254146dd9ab6246d86daf26c57b244e7)))
(k 9 17 0x18215a3dc384a138236a6b87bb5e5a86d8c485995a3f4e10c132495067d492d4668c51fabc86684e9b68f87c85d4af38444cba99e36c8f8314cd2ea77ab60e119f2ae3bd750658db67c77b0a4e8ab82cce15d4cd05b98f1824a8b93f40d711ed887909560456d5738471835c8737c6acc49ee5a8cf9830fd2ae6d98ab0867c758a32ce4e84c82755715e36d5b2c259cc50b713aba82ae70ac2704385891893049515b3822ea18a60acebd8b095b2f22c61a95d460af6b38ad8bdace629fa2b665c332a4afe1fabc8c997934a292c48df8d4b1e5e55b17936266460afe8987595b58466cad97f5d438a38aadb121a95ed752c2b396a738284688ad18233d850b335e12239e33d810cf614a13541fac191b0d5048972d2889942cd83dc66b4abd8c55e46141fa5c87e9821fa5eb4a23444cc55b48f85647b8da9826a8bf8851d63064a8cf97b3dd85069af61d6c1a3e0f7304c2ada1be67c67cc106a98530d7b59c0daaf25fd490ab2f6b39aa668166b19835b45b47590aba99212a13618275a26156b39ab0cface614baaf67386658304e97f26c6884e8bd06f344ab66c66d1b1632ea75a26226d197b0cd8b19d646c2757505597a68a2623e6686a9eec1af2306306d18b1af22f2664c09896bc1cf6bc8f9cb58c2148fad609b23ec0b06ba835eba9c166c3026959b3961cd3827959b70d7f0d7b36c496319b68c214d1ad689ada16f302b1860438475b5ee28cd9973461636bd936d4d2b0610a1b5335a367c5fc2fec99360b6986599631cb5e5a30708b30619aa34c9b1963886ab52d78274b6b465fc68c5ad6d32c4d9ae7b835ec48c0b62cd8cdb3e65c382d89af58c189695af5ac215931af1a53863ad832c61af64cc4b364d8c98d8b361995f464d895ada344d490dab3211f64cd597b1a967d750bd9a36a58919f5e45fcbc88990a2eab598916b68c625835b46acbd96b605672d55f)))
(br 164
(br 143
(k 8 13 0x5a879ab605f9c164cd30cb1a6c48c4af6b19675dc1b6ab83ad636245f4648649b6bdb062ee60c0916ad7730e67cc1b1216a69ab618232e32e5a9a52dc0cd1825b97ec486a88d16ebdad6aa81d664b061925a87b8e2b3261c19ac49b536209d16a618cf992ccaaa16ad2ad62d60eb60cac8c3865ceb2fd6b30c2b2689e62dd630cd0db18734a609e619230e2fc5ac6499a618608c199a6d9d60f360cd356d1916b05f9960439966486597ec182b26599219231c324cd30c5544697eb58334c95ec5ac2ac30ccd1962fd832d4ed06b9823060d531d6b2f6648bd86a4b18e2b026aad61962d627cd7324b50d717f2dccd0b7186699ee1553345f8554ab3b460c1c44e8c1afe4a8aa965334c90be992334b53ad5f)
(k 9 13 0x2de67d551b62fc36c6f9a61c25ece717b1aa56c5f837d7b1d660aee17d30c0c137cc30664b527ce14642d4d727c6585a96631c6188c97e18e17e619a6aaad61553b41ae5a9c238a554e70c10937145eced2d6554c3068d6b2f66f8f91ce385a517b1a60d1b825aad66aabebf97d1c2362c48638669c619a6da321462ce5a8fd39c3f4c907e9ce5f82745fcc136c37a73ade3361822d4caafa555670d70c11c3362aaafe16e3f5672fdc50e10e16242ce678cd0c1189284569b68c8bf0bf18759c26cdb39c911191cf2fe6085fd5558c3f4e7b0e0ed192df95ec18be8c939cafad6afb066f8c72742b5993843268998334d6b2be2beb98b5b361a62ce6f95f60db50d33125b438573654b5034d7d1920d33856b0e72fc3f4c499a5ab4a1fa1b660ce71730cf284d30cb1da5ad5f35466c6d85dd736ec3b41be34abf936cd8d28ddb326843859f32c384db60c624d09950d096a70ab619a3246a8798d5192698af8d33042cc32d990d329ce15ad5555d1706796a56c60cb588b96b0d336d575cc36c1c6ada2e66c55c42834cd519a638c916ab5aaa0c15543dc33cbf35416e3bcbf2841c23057d17d60c44d6b0e12dc1661c6509aaac9a616716b3dcd517d18371c5f44d98658c30c63ad66f871858cc996b38d132ce5b8c4913113714c18d48b759c714d29e55ac15ad481c5a915accafa7096a30a2aa2d4cd0a10ef554acb060e360c5ed5925460c6a97e0c30956058d0c32d4664c183558d6bd630e131cf706f8d52cad498159cc957d1b))
(k 7 12 0x3842f66998a18a39c70b4a1a632a70992b9aae1a61b616d60cc965417b47cd3594362649cd6143cc6d85a99262879864b2e1a662864ada3f45a97e0cd244c565c69b8a1325a877bb2cc85ac6d9991d6cb86b4ed1b6bd83b57f2d664cccada6085a8518c71d61ee60cb5215a1065cc12ac9d1de758d33047697e17f2ac5b9c222636cbd0bd982648cc98f2f632a7b8cbb425a865c62da131e32485335b155553))))))
(br 126
(br 159
(br 160
(k 9 15 0x79409959cd567417a7246d58959c645735345cd950a48db6bcc584a836cd5524caae6292b796b6340bf694c696a0f54c4bd0a49b66a8ca86d85497a9896204c9aa1ea5a85197a17a6db4a0d5674b10b716a0a12fc6c4b13559556c3542f46a854962ceaceb88354a506a94af2817e5a8b10bd36db509117e2c4d563454cf502d491132324b1832c6d90ab3859cf52c5990850ad664a96542f46d4cc9aa36a5a86ab8a33a664d69ea1ea332b88ccace6b41d4a9655bd02c5c167c2c5ad16b1ab2d66d95f6441b6d5b061b6152adb2a3323220a136c5b96b58cd48d4abed58b18a9654bf0c91ea2d42a4bd28da55e42fc35636c911626a8244bf1832c4b51e5644ca8af83bc7715b65451b3e1ad1c2d5995065ab6519b6528b12c4659aa324316af96a3aa196d4873b4e5f99515208132454b8215b2f45a8c928d83006b36cbd07797a5f8cebaa48b56704ca8488bd28d916940d29966d8d72f4162b38bf0c2149294790b39532f4913542a46a992035d5b2a66494612e61d6718b34c1ab2f4912a60f26497e1aa2a62a62c9712fc1b6d6992589ea0c5967214c90409ea196b896235454b2ae4ada2c62a43326aae61b65cc32c5e8508d336d634c436666cdb06db66b5ace12a0309aa3845a92ab38b3b5a2ceb88bc9730ad2ceabb3212a54b2a1922f451d6728c35cce85e8ea864b5ace8ce9520a968412e2fdaf372c7854b2a64c3258d35d6d033a1026b97ae4adac8858838c645bf2f417a5885eb72d6adac58548d685a8e897a549e50bd7856d0c96657954d75)
(br 140
(k 9 16 0x5eb922ce61dd518d18d5ac634df2f26a8bc864d5b3164b8c69de0e1b7abc91767c59c5fd872d6e4b0a30638212217a62946bc8675c130ab585cade162314518c2972b8b4a0cd45c2e26a98537cb58c2af2ba82dc73857cdf2d6c2b9219537d99324851531461be5c86495a2c575029d991de648e30ad8a736ccb08b9926b94a16b294c10d68a98df14759d991a11d6342ba952648e32d42fe39d170db29c35c71af22be54cb396a5e86d97107905c9de28e27c15ecc9de58ad61de5f81e4b12d66d91617e56c6d8b91628b85896a028ec2ab23c97230a4e8b50792c46357105aca3ace5a97517e36d9937cd55b45cc4a8a71de0508ca5485392a6d86d8116549b6066916489c6528952f42a436cbd2c4644c281cd6f179162b58b59bd59c694d8ac66d8204db1792a45e9ae2f25cc5bc5bd790a75ccdb3ac6542aebc97e2f26d95908b156b39ce6283caca854ada4283086c49916737c850b38db214a961407d6b4d88ca14ec2aea32272467d850b1b0a1b6b9b622a459cd89855e4c532430a3c8bc991179614ca93230a2545f8cd0db5d4c8a2e12a1b6c28d897a382116c29deb58598368892fc6c4b11ab0b136c3bd6b07962d8537cd55340ac9926d94a1ce2b210a5f9920a1214609b6c2811f14ec4b4a0f267571294cd0eb167324b696a16a19a6f8609b6254634c396b2e21be59c3358312a3065f8509b6d58664cd2da2fcb512c2d46f87910e25430ab5ab23b816e305a517e635173326c4334df2d62d57f35549)
(br 115
(k 9 15 0x14e2fcbc8ba9b6ab858cc1b1aa48ba97159c55d6d06a8c532ae98539c2a68d197556c175654b515b45c3245a8b719963d7959416a16a1b66556f50c654adae60b556cccaf2b282d55b1beb38ca8caae60a32ea8b8b556cb3ada06f9922cc5e8ad96a28662aca32a1b68b85a9161c6538df5b41922dd655e56317f1722da18aada2e2da5e8614df0bfa2e6299217abc84c8c19be6aab231658c36c6556d5cc6ac6facea6b2230a36259c56d79594644286ad95769455d995b459c6445b4bd50cb9a9a1571575d5791ab316306ac8caaaeb68a69495bc60ca4aca191594bc85fada5d45d45f8b91aa17262ab2ad9362e660c2fd571a762d6d2ea136b79835642ad6709b1491162dceb5941aea49674ec6946445aada34aa49851595d428c5f8d71a60c928c9b5955b68c36cba8b3a920db0b53254913b59d650a18c2b1629cc916d2865ea9a30a15626cc19aa59461495565b909d9b65d4c598328659c2d4b3864aca2554916716e3254d17528632436c559aa11659d9b1492cec1ab2c6b0e1892e21c6c3a7613b524192b2ace6148d1592ea2fd5b0695592eaad85baca05aada6958b2ac59d3b2e4187192b3aca2f21665a8870ed035b125a89316756c3b4ab2fd6d6ad5f)
(k 9 16 0xa68589de1622bc1bca73856b0bf0265912fd530a7334116a9aea29ac796e0b298d335490b55b5170ab19a0b132c254e116abaa8e0c522c2b4b704b95322c5b94222e5f87094e1b1122c88539425959536c16e5f8a994732c5b9a32d6d0aea60c978539b664c6fc2c54718356da915b06ba2ea9b220ab2ce132adad64bc2d4bcaa62c65acdb5943ac5e46bb0a0db1deb2b326b4594c18d1ad635ac2b4a306346b5ada3064bd8d5246c460ceb0c8b625d4c6ad60cfacad89755e435c6d86db2228e65a2e19505f28c669b63bca7534c90cc8d72ce708b7071ace5e86bab617a14a6baf21721be1da658d71ab2dd670d54bc354758e32c435ca98b30a990e6597ab6859cb70df0b132c6b838cb11ae18ad58b96944bcb39916356d5c40a534a31a5baf20b369583044b1a2ddad2ca6681d627ccd1aa2ac5b9c69785b4e31be13b3b58d16e16e16ec69aeb3a9216e2da2d654cad8a996b5cc6696e75856cb732c1724b9aa19a1726a8993bc3566a8b92922acb39be0df093171355ab0c11726585a8cb54d6d16d2eaad8c2832c3346596ada8d56ad493b4bf16508ba36ba98b1652acb582e2c896b3545eab21621960b72fd8b54c2c56b0615915ac8b85586a8c52c4df16a5cada0b15b5730b715614716e5accd385490d51c20b96957919117a2c4991751625a8b5835d752d43345c9b12eabc96ead9a61d61996fd6b0bd0b96b55b18d59c1dab38df6141c23ac56d872d450cdf5940eb6646faca3f2595855e42cad498d0bd2cec898b2e60a9634baaf230ec2a9a3323bc25cd71961da5b83e97916a5881eaccad637c2c5ab1674ec770df1755e432c5a9172c5530664b7356768a99be5f8d68ba8ed72416737dc91dac28b52e56d0d5b32356b68b38cd3623066faca16a1de9785b8df565a513b0ab166778a10eb35c564cb6342cc978d71be60d850d71be1be3d44682acdf595ab2fd493255f))))
(br 141
(k 9 17 0x2da619c216d18733ce150c17521d6d3b428661d611792eab69c60cc97133d4355c31e708ed54c5b53b071ace1862de598e318733c38cd53354907a9aa5f833ca39c22c29d8618cf5342ccb395917ea482fc52559264ef1672c250cba9da1ae14eac8ac8a32ea678539b60a31b68b86d8cf29d4d0b514eb281525bd1735c6788b9533542d4669c212e2ca539b634a6056b5257332454c2a645d6f2ae36d4918f06498f33d7722e54c62cdb50c05accd384b555c5ac61559159162b68ca95731eb08d695b5d5471570ef0a71c62d4cf0cf385770b50b52558f0b096a5e54718b10e6d8584b29c28ba86be8a1850aea0c0a865e55926430e5e5752ca1475d56d2d4132bc96b5341aaac85a8ab16e6686797ea485d55b2f6524c5847866a9270986af9a60a533c708d30d50be9c24a8b98ef655830a48cf8d55e4c186aae2584b993e32a478294c92e6679b60b8973294db0a997936cad9aa2d4325952fc17eca8ed0b117e6a8d70a10d512ac886982fa5a986478af1472a66bb06708a38beaae1b363435d6d54c3246ab2a6dade0b138419e2542d46ab06589c6192354d28d28a52fcca9b6b18678679ad57c2a42fdaf1de35e4797904ba8e33c2fd6f35d530c31b61c267a6215638c2c65a99e31e2f46d4ceae21562be71953664d50ab02bc951ad2e24399e2ecb50b531ced0ed1aa35cc902be4a90e2a6478af34c28ec78e31465e8c90b7aa66b86ad5f2a66385a96aaf9662bc951462c4558c915a0fa254558652a4cf3841aec789f0d754c192ab99e2a6b785e850aa6a696336d430cf0b704392a6d84a9c62a66b86d9525e8b88a395f38cb51b106d06206216e3c93a4a8328951465e8af8c9b1e12a559520623163c9d517a2a4b53841c236cbd325615d541)
(br 177
(br 160
(k 9 17 0x17d0c79c65a8c90dab1a33ed286499e1ea33dad57c2ec2c42ec3b45cc79362b099563c3b4a922cb5192678698e35ad750294be8ed17338c8b66c648768c92ed670bb0870d52545e8cf5d4e719706991e10e508a767c1c2568c933c6556f06a8bd19230834ce106f3246ab2a0a714a648ad0a734cdf0ad0a7324cf63c5bd6b36c2b6be834c4d8eb196c782f4b51421a64ab5a1be14a648cf196548cb85a8bd50cb9b32ba8578caab630c32acc85aaea65ace1c131e306bcb4a14216a658659be3543ac658df324142d595334c3327185499667aea2ea6c4cc9790df2a5951a50f2286d887095216accafa5882f458847ac219ea1850aceba8b78df0d333d791755b43d434c9514a66433ca95f4324b68f505b9c24a8d5654db51c3545a8648d559c62c21cbb5d431e6a92a1793164d9670b12cc5f4c937c5c45a8508ca95319556cbf354679ea06fb3633c19ea1b165b4bcaea08b17563d9b0b762cb101665a99e45ace2cead9c20c717639d8f05d18f6ac3246a8a9654bf069962324548a51612fcdf1670a15cc61c738c8b4a6c55b5bc34c528950bd2fccf36d1706a95e0549712d437cf50f514264afa3541ce648d5655670b3826c50afa5b4e12be618b38eb32420c5c55f3542e26346d4254f55f4b52da679620df39c39c6fb5e1be1bebe96d32ac382845e91ec78cf36d3b)
(br 115
(k 9 15 0x2b660c354b29b631a16adaace32214e6c5731670db18ab9a2e2e6ca859d9105db22384b3b0a32231ec0adac3a5e29a5f4b086a8b912a1d633ead97b3155919f15e2faad863d9b22d671592e619e2e44d97b1a568d6d0eb2e6bca5e08f2de6182ea9796f30d7d0bd17d4bcb7af218a6f83b94e6d8be8b09732da2c2be9b62dab386daea16a1b6b9a5ecaa8e15e16f2d436a65561254bb2b61a6322654769795bc45cbc8438d5654af0bb57c26c5c9be12a56c2c25a8ed10e2b4bb33d750b918f5945ccd512a1a563c2bccf314354629beac85f4cf1661925385b4b50a10af5f4c50b798ac38bd1873549b05958d10a6483e8871952ca5d4b915a6784c8b535410264936316c79652f62f84dae229a5096718f2e2be98a5d8176d585db2a628b796675a5e01dc911da5d85d9269796f17517d14225e3b98a1925bcbb1752f4a70a70a7136628325652b4df36d430b8862b32be8bf8b29862fe538314a70c398a4d9be6d82dacaace4386f8db2be2fe59d5b64461c26c6548f0a75fcdb60c1da654654d096ab68d1aca978c18d8b3e31ab39910c198561d492553b)
(k 9 18 0xaf14e3d8c31d616265a8e0a751c8ba9a2b20cd33d4736c5b43854d14d36d2f0768768a71ed7b1d62ec4bc2958718f45cca85399e6da8618f06db1e67867b365dc31e6d8af45d430db16f45c5fa9211718f22c4a84a97b30d750c30c99853d4baaf2ac85b86794e6da8e1be5bc18a5dcb10c51eaac8bbaea32a2b2c392a30e6d99e1c214e1662e46d99e1b6d89be32236cbab2a0c6ac2cf95961d8f1751b611636c4a99e2ea19ab28db3851716f5ac2d6cf8629b614337cbcab23aa1c211e6d92a362c2ac218f1b16b5615d5471612b2254654cf18f70434aac9755c412ab096d51c5e465436d435b59955d7d34c5e447d750df0b10df56437d650df5d58f2b2cd872d7536ab59162ed432a60719622d659a86a68598b75240639c20a55e4cf6643d47197a0d51729782facca5e678638d317619e71962b68c8871a5e5d57150ca982954335a08747d8352432c5e4c1ada0cf2c57551cb50c8a860cd3840a56943b4295a530ccd2d5492ea508758b6a8e4ec5b4cc86fb22a18a3af20cd4ec5e52f5941761d659a86ac85b8cd142a482ec75a860bc96eb6a8eba9922920c29da2354947c525532fd5f018429d9563c0ad34cc39736556f36c3240a55ada5334a98b70b78c1afe8b95336d4906199a2c26285398f07f5fcdb4ec18f36d430db2fea485aaa657ce317916b2f2578cf96e57c34c20c30c539a64786acb732ab9830c8f6bc45d8f36d470b119b614b38cc9675b459c30aa39863553b065b0aac8315671676154d066cb151c568655472a4db1590bf59c1366a99a36d4909b0b10af0b12cc8b0669624d86a9328b8564d52ea498438c8936564b38b2a762b24997514e64834c1dca73140de6293618a548ad36d4337d19)))
(br 157
(k 7 10 0xdaac22da6f832a6d97139d870eb0649626f8b68c38db59ce75942ceb585c5cd39c2559519906d9ceb6b0ebe8ad8648664e799e5a8cc8c90c338437cb52c56705e8de9aa2d430c6ab2ab38bb17a478df19e27cdb5c46345f417a7ab3e60c5c454b2adeac2a0868d650c15855f)
(br 161
(k 9 15 0x1ae2ec35c5d97567d9b3163ac66460857d590a52cabe8c13345243ad5961c3ac6f9592c4b38db0bb09f3ac6d95f15f6657532422e18a5ecdf12a67862a2ebeab21be5e437d172e666837d7d17d1be8b8be8ca92a67aea3165dca989322ec380e15b4ba96567cacb3662d5f0708162cd91726dc70e12cacf837cbcb1ec5afa6d9a62ea1aa2b2588588c9334b3826cc91aa2e575062916679be8c8664d28ccb2abc8ccafa033ecd96a4599e2ed6704999e1762a66b835c4396a678a386faa64db362a6758a9b16ba82ecd509f1aa2eca10c70bb25cb11792e2142ba97a31a15268459d995d4ca86949f30e5d5790f518f2957d3242c4508bd05e9ea31a4a84aaea709a66da822f668cb885db1e0d31aa4a97165416a4a97d2e45ec1da4384a8b52a4bb0b890ebe99e0584952ecd759c14e5e86997d5944a8c597b0b926cd50d52ca6085c895315590ba9653241925f4c529c1ae6295213e5d8b797a1da654c136ce7)
(k 9 14 0xdf2eac58458bb05e8cf5d43d4bf32c306ca9b619e2a6548d52fa2ea7a99562d6118b0529166786f860cdf2fccb18b0cf39cbb18331614abe82b599199274548956542ec67aea6dace0bf39c678b39c21876945f4e08ca9525c5bd36d5b0a12f22be0d32d4e11be668302d2b8217e34a669662febc82fcd50e72559d0df0b53b4254e10e13d57d60c695590598bb0bb67c658c3354324f5043afa31acf8c69862d6da96d2d5670c90cf5cc28414a4e992304bf97e1aa738d336d491730d32fa28234caf97d2c59f0618ce9a61a66d4cd34aa48ca8ad9a6a685f5990d3335791d532a5f56160c32434d6d2c20bd70467b4a14accaf22b6be9951792fab0a821993064f8cf5ccdb032cbd992af8cd95f2f66986957b39c19d304c90758d75b5990d1b32738bd9a6b986089518a6657d56433c6542d4a917aa997b0ef19e698b0abe2c2be8b0812ab0b3aea860d612e65ea822da654a0864afe282bcb32baa8e0cd30c2d4c917b354b983857353434c67cc1a320d5465592eaa3830c6f85a9aaa4b0e1992f6ac8648334b519e69a92be8c197b0c91aa564634b534aa497557d1f))))))
(br 102
(br 186
(br 159
(k 8 16 0xb294d31a51ca98654b5a9a51c2b43c8c8879254ccaca54c7f1a5372ab863d650ad5acab95b15751ca996a2c654c6656507195a2624a96a3321525aad60a30fe71a2e3b4c909eb1a22e27a558c8b1a6987b8b587caf2156718e134c768fe1c637c769923463aa2cda968cb88d79436653d1d57545d8e350c1c29eb1a336c0b220e11be3b53d65c6a57319b2d6b39790e10c938c76ab65a83f8bb05e8b56a46a4bf3329e84fb2e5ccbcaae0a396a2ac5b81525a97a5c4cead633276a7a2b6649d6af8b58db192294bc9b91170b71566884a885644bc82dc254db14a688c68a33e4617843225fc952cee487c8f218d14667c2dcbf8c93ac7f5951943ac36db56841b6bc8b72b4a90b70caaa658cdb0a69b66f87c8538fe2e27587caaeb583e56b2a633e1fd5f2b62d637d5745d3d0a1b5265cc58d119f67461cb88d15fc6b4b88d16d47f5795641c2d08a996e1be3858f1711712dd6b2d519)
(br 171
(k 9 16 0x53aa61b645d55067aaa76876abe1b633caf9be11b3363ad5f0c709f3cc1be8bb1e17666d5f0f2cd952284ed33235c6f8da83db367099eaa96a2a633263cdf36c6782b4df1e68b8c7b2abe83846db3654c33cf361c1c28d8bb57c36c37c5a8cd8db29c5099e19e79aaa6982f647d1708b33cdf11f2b614e2845683d88b254cf2be709531533ad1950c3bc6946855534c45cbc992a68618811432f437c76b321d65485ead61da5f8384a196a8b85e9892845ac3ccaf96b1431523cd8f3325a85495f04a9c22f4cc87695237cb545c16ac485e8a9684a15545ac5ad1705496a3cc664db19937cb586d862cb3152284e145c284c699930d7d1b10f319b18f62ce12f60fe5ea2e31ec38508a717a6d86d870a2e3cd6b554d30ad1be2c46246f8a197b1b362ccf0e160c63d5f1bc45ca52a61be45c664254385175ed7d30c11727cf9186b5a329e832d552d62aabd8dcac20d89995ecad96b555c30d71d62aa6f8cf20c1995acc7aaa3adaf0eb0870df3e43acbd0bd3542cc759c21be38409e23d7b26cc30548e16c4cf5545556166c6645ec32c758d7664678cc97b37c6c46799963d550c1abeb0afa03f9da35c3b4a91993ac30c30ceb385555cc2f663d552c22f6af8768bd8bdb3665c6c58f5545ed5f17b655d515f22e5acbd016aa19792364d9831b31d6bd96b5540c33ad552f65ad73664c909eb1e32ab095b2d62a62a667ae628632a32cb5ae6cc8b98be986bd88b91b18f66cb597b57c5ec4d8df17b1be6186853d5ac1660d253b62678619a219e136bd98f5e55534d47)
(br 177
(k 9 15 0x45c29c768c316a3ad470e30e12d438d1705499e768eb50c2621894c42625aae6d8898b3e26219ebcaf6a395314714766c67c71a2e2f66d83458f2de7985844ab621b651cdf0c799e51c7996a19f33c67d912ee35633d8f45c31e5ab2a18d5bccfad6bea8618d16ac786457b332a3a7a69845c26cdf0eb1c619e6f96a0e31bed58cf8b519ecd8c8ad669a865fc51c16e5297d16e9796ad18a19be05ba865aad6095152d7844b325c4ed061ad63b4a1076a5e5fa7a06d5992d5435e55f1310b51a15ac31e54ca90b52f42d5996c53d09e96a508a69922a66987696b2f209b17a638df19933d170b719e5ec5e4db0cf3846f94e0ea9dad89791995ac1ec63ce319f664b984d9be8b84d98f1796b55f0bb13611e1fcb7966136579e61363ac7996e08db36379732f26641ecb98b9b328b99e5a86f86acb532e63c2d4cf0bb0a133d9f45c67c5aaf2356356cfad632e0cf15e8b8df63cb59775ecd350d550b70b519503aca718ec79be67c5cd6f0c8adeb59b61d6bb8664df33e0c937c38cb116e3846d9a68b831d9916e3ad5f50d19)
(k 8 14 0x28e4e98f3442a4df0cf15e37cc396a0cf5dd6518f5bd43098af6585590b556c1da5ac1bebd8bf96a34d530ef59d3d0d9aa6a68cb8c49461da35c678bb9362ee26c67b2e12a3e4cb8f72dcb50ab0768449bedc9520b537cbf85e9564daf619e0851365a85ab2e2b2bd9be69a8e15361c0955eca93b429c33ce345c2a42a4a70c726cdf0bd9be146769561c62ee779420cf1de1526faf669831c6bc33c7b5dced04a8873b57730e67b3608f45c34cc399e7188b9472ee6f8768539bea996aa1aaa0aca2e34c63c565172c41da64aa631e54d61117117324a9864b622caccb1a0da89530eb099e54cb516f2c2aaa86b98565790f70b537cd88698a967c5ec5485a936ccaaa0c90b72d59f59c08f10e5ab6216abcac2064495344d30c937c27cc688b94218d37cab67c0df1c64d8ed3245098e1c21d527cc38c399e718aa98e153336aa9be06537c36a6c4df2f2568e3594b550d5f))))
(br 192
(br 140
(k 8 14 0x4ec4ed7d2b2062b3ab09a551c39a6a8608224df3559d12a15a5a8384224569be6a8950ef295b552416b524e10c12941c26356b6d451c778cc94737cc38d1ad66aa7a1d528eb084a81aaafa921b637d436d58d0df0719aa31e28e6a96a13b28e5a9bedaa7a0a950c5fc6f86f2d645d8747cb984ecbf6bd490951af524bda8e35eb88708c104a9c237cd54f59505aa922920a39363854947c525570df50c5fd3b1435c4d50eb4f5a558c61c4a8d50708df35455d892d468c2d5a51a36556b0ab9aa2d655c6ab3a1bec6857d8918d354b50f91c2294608385170e30e35acb50b537cd56946bc6bccdac62ceb98324a396aad871c6b96a33e3551f0b53ad6b6554919d34a1de2ae6f9aa254674c55653f)
(k 9 16 0x14914d1ded285696a22e386a18c30aba9a4fcd88b5182a4829d472862d5616545643b45b8769dea488ba9a6a8a983bc6da865396b2b623e5646c54708b867a8ea4b2a11f28eca8c322ea6ac60a134a19ea698a28645c28e509866a8a185aca3942325496545246496b28e28eb096aab8708c90ab98d29a8b9aa3141c22ac284d50f32b5492d53f0284db19930c3843ccb52d6a489e89545d570679be45c2c61b6b092aca85691759461cbb91716163c1be4f4b099eab85696e2ac4f4b28ab98f584f32d45bc79ad6a1858d3d16b38ab09a50c12c233abd8b515752595161315475f4d3038c50cdf324a505fcc9063992089325a51172859d064b4a2858d52469464a9a6a86998a0df192a1aca2861aa14ad2837ca50f7354bf5246954d0df192b28635430c6b82a69790c683ddb1694bd9aaa49a6b181161b45acc6912294d5524525891652b4b5161064ab2a183bc2b4bf29463433da505889d19ed28ac96b284d304d9862f66f8bd9da649aaa48a1826ce69aa0e15ada5354b09896d4568da9615f5492d42d419ecf9a6b282a65fac29d80a5325a55254d55c26c564b131a2caad837d6559c0b51b47caca35a6aaf20b550cb99675c4192528d798d2d41965a98d0d314233a648cd85b96a1c68b8cf9575ac6485a9bed28ee6aa921a52ca698d29653254d4fd5f))
(br 204
(br 159
(k 7 12 0xcfaf2a18bc9470ca96ac485a9a55ac5ac6d979595491655c463428c2b4b5594c9069b662b42b5a92f2624cf96ab28c68c9038cad2d42dd791beb2ace16a31218252b4a34a2ae648bc98d032b1a5e431a718df294772d4d50d19872f2648bc8eb0ad2d46496e30ed9acaa48b28b2a2e61c1712d4d537c564c18b52e276a7aaf86a95f32a05a9aab89954f414a75859c6515a254e10ad14a6d86f85acdf2d4224e1354b8b125e519)
(br 171
(br 140
(k 8 15 0x13e17d45d4317d27a678c316f06f8c371c306ce9bb6cd7b0ddb62b9a8e18637cbe860cdf58c136b1b0e18619263cdf1a2bd8708ef1bf37d674ec0de30db30eb1de2fc35c778e11bd3b19f1be8fad6aa81c28b8bda8e18221470ad651c6091a136648a530c6246099e04faf66f8e13555515f28e10ab58aa94a14a39a449aace8679471c15ac14ac485a9aac1b4a1121aa64b1a0e16246089514abea9217a0d0b3e9d9830bd5ac3e46a87797aa390abc8678362c48de1de4289b4ed71)
(k 9 16 0x2d46d5790b50b53b58d524ac86953d5f44ec1ae1366fa8615a9e96ab28768f308991b1eec493d30c29c7699e1aa1daaf93d45c17a378f30ba0de608354df26c13a7983794a33c6189f3143dc618df1aa3b55f07689217933c5d10a2f4244d53bd3b07b9430bd14722451ca48bd194e089d947294276524891e49b05e936709aa13b1d619e4589b38427c528cf28e6f8709e61e61fc709aa42826d3b0cf3cc45c37c5fa761674ecf358c9e879879ac6a1850c9d9c235444ced0a73ac799162d6a391b0f328e147224d514738435c1366b84d9aa4485e8a73853b3dd892d555035c5ed9d6d54934a0df565432fa15ab2850d655e436a10a1de6ab2a6943057d525730ed1be2be17b60cd530c46d9b04fa3e2156b19e1366d83849b17e8b82e6ceb9e3041b65eca70c12cd1f1aa1de428bd95f26d470eb14e2be51c14e28d8f36cdf062cdf1b64da2ea184d8528ba12a26cc1077b1e1365284d97e6a8854ed553245942ca0b15945689536c3145689533c79a86be93117d08bafa19d5f5875953d0bcb4a3247097d0384ad19e3cd7d18d354b552450c21415a625952d4215a5179355491495f57306f102618d50a73258317b57c44d6b27a16b3845acd51923cc13a79a7a8b89e83854929cdb0a4a2e2f68f99e1861c28b842ad62d6798cf4c41366f8a702e95229ccf08f1362ec1bca736c2ec4d9e6a186d91b05e986bd99b053b06b98215e55ad47554d3))
(br 177
(k 9 16 0x1a55243553d13b27ab28294d50b715a54c314d9833cc56c49e85b93d12ae09b51b5624384ad50d6507089127a6a9a504296eb28ad0a396634aa1b12a496a0d896e758468a71be428d29aa1ee1be3b51f0df4ec1e69d89d9862f4eb18ec486f86794a2dc798439c24293d6c45ec7095f15f15f1e6da87999761c63d9b18759d894ec1d64584d84098e17433c62c439c242b1e33613619e63b125286259b18961c384853cd43057d3b09b2767090a18f0df26cb3a7627679b121160b25285b82c94a428678b5842b0e7185e85396e758429bec782244090a624f350dd90891220ca0de2c8c494924438cbd0f24d80de2c9362cce1354b555405fd5f2866a83555f6d58d15f695492fa1491beaf838c6fabea1aca0a517e18f45c6fa864287594330417e28652a926a814a5a9c63ad2f0c113609b2d4850b53553b554c90694b2abea48d88d88bdb12a4aaa292a393d17d2aa0bd162af83d85a89122cc399e718ca8428ad5943368f88b95f26d5538445c26d5f19e0be936116aaa2e33d9b0b328eb58aa9b66f82aa4d8b747c4582bc9b2d42aa5a91e2ca5688f8c48ad1fc5548f344f350cd311719f5ac38c6db1e2d663c5aceb2dc31d5f17f09b31ec395f0619d6354bf4ec794624bf8cf9af50c354c4a3eca8c4b6a2fed28304c48ba3122d65ccb7384618608bf3242d65b8c322e36ca50c716a5ec2dce1355555242aa2fe6d8b89be9d85b8539b6a1850cc15f53d0ca8ca96aa497d51d19)
(k 8 13 0x699771b62920ef28c2a4698a318a3667794316ad8aaaa982866c5552d5470b519f594564286b29552d4324bc8b5635491590c8aaa5a8aaaf2a3abe2920529be1be6a8695892ca5f4b55245f4aca8eaf83c86084d9aa4485990203794e6092a146224df1863bc9b0d531ca50ef0afa2e4d90a0cf1dac48e304d8df166449aa1aa4296a052b125a8ef0c11892d4ed05a8de0922d49b10a6f91a0df624608851432761a2548d298a6d8d514714a3547693655aaa0c7afab2867d17554bb81beaaa62a9829d1731e54d3d0db15554d4901bcdf1c6aa83555556547037cc15255f34d7b))))
(k 9 15 0x1612ca0caac6b09652de3049550c304a19652f216a12a3cc6da86b08584b517b3054955c54c2546a96514d32a6d96b2f25c53f1ad5858f14d2dc2a56b16b5e4b88c98b5b3e16ec8aca2f65bcb09575f4284688a736d431771650ca9426da7e1834fd6f0db1aa19ebe8b555c1b6ab96f54d490a1b622dea483b42fcc316a3548ba92ab854cb52aeb0845d4914932a0a529d4d50d630549175353f13f02492aa68b5a86362a48c11b12c25a8a6986b2992b98b08c796550c354594df16a1821be679b16941a66f8d10df3623cabc96abda921b132433a64895286b7a9a1821366a8528956c4ac8a4a8614337c61a9a1be3b4a55249d93d1423dd4929a2926f93d354bf0df17eb288f84d8cf067aca6f8e150c37d3d34c6246c4950528890b7244d50950b722c5290a16ec4a921713553d2d56308b8659da60a92186a694a2920ef30ca13549d8ac8a1b4a6983046d46f94a18208560db16944aa924ecc914359467c2c2be8b19da325492e233eb283dd612f29d8be9891aa9e96aab8b58698b58c92554d2e20df06f91a5f94a1a6324d55242dc64943594172324d50c95956709508903096e3b5890b72442dca90bcbca42a9236a355712d4354385170d537c5c4b54f53f57c2e22de3846492aca85e9491b66a8538428d5384b715f2d645cb50e11d60b530c6a8af96ea4a3e13d18f584b50df28604faf66fa923bcd555c0b55846c5710c30a736c324b50db35416a7596ea4ac69d8184d51a212ab59435ac48ad6c598316b5fc62563095152b985b8d4ad6b3b2a16725455cd5524624224d52d4bc971036cdf355594fd19))))
(br 186
(br 90
(br 159
(br 160
(k 8 14 0xb71c2312b588c8d6ada0cb4c4cb8caae659dd70e12f25cc6b454ada1ceb38ee069976738f32e5631671991962f579058ce30ccad6708df46467d791dcb683442a5ad5b4b3972af85ccc48b58d71922f4e14c445d190b965c0c25e83846f93e36aa38e71e62b4a90f31195acafb32bc8798799c2b3aae0649d6332caa320cc9c2085324eb4657906d4d746438eccaf2c88d98698e31d65e51962c3ac448d1152d09b90f09d635dad3aac78f08a9654c986b8bd1cb6bceab1a372c59915b553)
(k 9 16 0x3162a53d55cb68759930bb31636675aaea182ed4330eb38d098f19b654c685d99b6c4a38689d6b180ea992cdacac882dd912f22e22a53d62417a9e8b2b2251da5183322b6ab60caace5ad472c61ce1a219f5e4c91ae2f25ac6cce73ad435941cec18438cdac6a396b08d96b1161c239ca709519f21cab50d650d756cd3147035da95ac8b85ad4734c79aae11f2d66985b9d60eb3243256b35c1c631e5acd36646359162d5308714719554cc91e647d5b0eb0eb55cc5879ab673adab98cd91b0ab6cc46c46c771b354c35c738df66c34c738499c21a264972a183d59f0b76a433e68b8a33ebc8bc8b90bd6047f5a932475ab630230434a6495219f6fcd99b50d714732c6bcbc8d731ab5b963668db3228630e8d86bab6ea86e5890f21c23e43e4c7b723b4a907c90e1b36b4796a41e59109b304b918332634e35ec9b8a6cc664ed1af63d535b4634b59873460c21ae448b17f5a9061645e10c7b3616ead96b1022c5b11af30433edf9af2dc7d4e8b52f08c8b723ea31e51d913723c8c10d708168c66c66d836bc3365ea8656db175431e68cd29d936afe9520e31663ada328637c6bced2cecc8b199b2b6322b5ae29eabe1f237ecc91731e1965e432cb90df1c23447cad63ad5f0cb0ccb7e5e58b05e5af08735cc9316372689d61c36640e16bc85684215a93226056b54c1a27585885bace71ab60c5aa657cc79c25c438cc09b135454838cd50d554d994f519))
(br 141
(br 160
(k 9 17 0xd68a9554a98cbac61a251d6d0bb8b1a8e6a86899e3265c468aa628e33c10ebcaa658454d5516264a86143199645932c21a2aa97957c095754688b7b5a67863c24c7557d09328445b366786796eb186d6cdc732e177585911d52c62dd6d024d6333daf2f2c78bcb32a396b0c6b1e17219f50cd9b5a31e59ac20ad095754664d117aa1b2219e31ed78b35b428435a5b99e19ec7ae6152344215995e55f0c706991e27d8f1796645bcaf89f2cc51cd71870950c792acb8d7ac2336b9baa2625e5990951466899e33261aae16d16d5bc6cd8f35c35d731b32da1be17ab6a7a5cdaf0dc98f5b42a466cc68cf725610c92e62e6c78c696ed89991d517a12e31c6f96f6659150c10acc8b71bd2a46f4cc9a215250af2a99c22da19e625572d631ea9826d89067c895555f1970b72a6aa8aaae65e8aaada5c4d515f37c0cf28e142af9522ae57cbd63c2da6b97954c2beb0979059abeb6b5a0855e4c8931664e13dc0df45d8702c4cf63d632ee30e0e123c5e89f18733c5dcaf63d6102dd9909b63c19e6acc7baac885b84db2258a8616e5dc6adb35541936cdad09b63d611995e46b4eaadaaf8b996d5ac35eb19991b31af5b4584b6ac65e415e25d6350d8f2aa5ac25c5885c9eeafa8e71833667a8654c6d55f2c2063db5095584cf2aaa18585b52aa196b997957c2845849554cb6b5a1730c750cb0b6a19eb6850aaa27a2aa2869e99eb895204f44a8a90decd99ea19731730cf4f44f59755c51cb8aaa1470b963d635b4322678e12e60cb7256d54c1ad0b192a67cd9b1e5c5436d421c4aaaa10eb6abeea855d9706795228e5b826ccb57d550afaaac898b1555cc21579664ed)
(k 9 16 0x19b03847b1c62f56163cb286796f54c45c095584cf63c63c21c1c2b092a6795b18f067b1ed1870a2eb2afa2dea99a61360e161ccf0b112a33cc7038b624a95733c6f9a20b775c6a5c52fa30e12acf91363cd31573b412a3d861c9534c0fad89871365e9c61be2f237cc702adb51626f8ccaf26985c4df33d651ad068b562ec698e331e8b8d69c50cf6ccc7af21ab59cc7b0eb6abe0b70bd332af9c61c669845d9f1775bc719ae30e0f2166284a918710eb88a99ad2be66c953b45dc7d1172f261ccd9f22ee6b99e1992e2af9771131b55dd5308733cdf55543187067a2e30d572de5acad856ca1a2e60cb58b58ab9432a66b8cb2f4678a98e334c5c4d502a5b354cdf1b134266c29cc1ae219633d992a676aaa9e8ad8a1ac23123128b859d17664b58b5b221b355cdc87759f6b467d8f5e450cc7837dad76c2fed6a2e1b16e4c78d69a2bc86f8c30df64d675855f05aca91366b8c90518971776bcb72be0af33cd313671823cc31921922042ce649522dcd716b0d76c4bd196344f50d119e1ea699f209b16e33664c43abe658cc9aa19b1bc66ca3142224cf3b41127c8d106598627a4d8d72a41123dd93664684b39771e41ae32435c71102d68b6aa62dab38c9b321a61f4538d70d7224a921cdf55547))
(br 177
(br 161
(k 9 19 0x12a5d8e112f38c2ecb71d619519e1cb654f363c23ecf9572de31666c55c2558f152ca99e1613467985d99533d7711f1cb336cf862cd59c2c78579e61366fa2ebe8ad85cc8b13637d9b058ae6bda8e0b15bc5bd992e2b59a6038c34dab63c34dad26d470384648b137c9b3162ed17073c28e70b3e24c37ac21c2a38d563c65c2bd8f38c6c4e494715276b3645863c930548ad66c66d733b4bb33c0f6688a396e758578459671765dccf2de798b7869b1e2deb885bb32b5a8207c9a6b58eb18f1810a53425dcc7b325acd506544ab1eea99938423c2d6438c892a5e565344f319f11f38415e6986a8d33cd8f09b37c2542c4df38d1746447c6dd2f0b598e0b76c4e363c6f8b58bc871ad69784bce31a68b8ee23e3b6664c786bd995ad2f0ed1a638c34cdf45c67cb786bdb12d6c786aa5e79b5625e31e2a56b4f46d42f5af063c9545cd317b18b45d7318f50456c154768bd2ec152504bb5cc67c505992ae18b0bd1f4768af2545cc8763c8b66cbc99eaa863cd30e31713b467c719df51ccf07aa8e25e638df045cc7384384588be90e6f866c873b4384b76ac45cbc8638d698f28e27b362dce326c34635a4999e5c466c66cd33d42dc322d5a2e719760f63622825e5ab095324b70b768ceb0e39d968c71db10dab8eb88708df1d6cc87d5a31b163c664b89d6635c906ad9967c758cf9a61d618f1ece306b1c64998e1623acdf72d6b57c126ab85e9af36e3252f05c99212667b1e0fe21d6f06d1993541aa43ae22de7c8c902f992548b784bcc915ec78b72542544397a4d84d84db1e13672d2f5ec5dc5bc4d8b78c913697b5635e05733d8f1a30cf2ed2f66c0a744d8f068b9e176db9af4bc4bc23daf3965dc4bd4711363c29caf33d7b1ec33ccaab612f32416e2ccc95bc5d8bd0a907b2bc2cc8f12e29cd11be758764d989308726c26d8d6ac63c37c9b1ad2e2768d6af2176d1b3627a2eceb57ce7)
(k 8 13 0xc79550ed57cb58708aa8b8b5e6bcb70eb24c166ccb66332beb463222aa336d7b325eced17b0b8b5ed1ad6afa5e0d89dad7857db12f6aa9952d634c8caa61d617e37c758e757c15246411e639c2c7865abe2dc2dcb697ea98cf1550a9aaa644cb96d26c5d8c78ab99ec58c58bb59d175044f40e1504cf1a622e7397355d310658eb65cbd8e11af5b45840f547d615cc4f4b996b6445eccc88bae69886796f5e4d30d79316c42cd911612ce6bcb68bd967645950adae65ed7939c1b16bd910b30cf5e412ed5a3e63c3adad5b55f0af8a933c2de33d670cf332989c2186384d30b39c271865d8f33231e6bd611af5b43326fa625e49b17927a17a4d8eaada0d51dacc87197a344b70c917a2dcd30c32a4cb098b32b5830c689c226c2a4ea8d7b5ab686bc4095e2f4b713d57ceb50547))
(br 161
(k 8 14 0xc7b3263d5510e57c1da5498f18f57d9f33c21cc795f0f25546f2aa7091e10eaf99e18f19933ce151cd70cf1ea24c798d715f21cd308f8d345c1bea3b1e1a6a98c7854d1f35cf319912a5c45e9ce28e1c9354df18e35c73abe4d88b8cc93617d39cb78cf63c68c4d845b321ae26d8f3cc34d5362c0f667863ccf13619e699c219e768a389f19e6f84d8df0f6136cd85557733ce70e399e26cf35ec10e2be6b99e3b463c5e43362b4a921ccf2de17733d5f1ae738b78336439262946aa3e27c1ce5499e799761e622e5dc3cd9b4645ecb8aaa0f333626dbf39d5b06fa8e0c73849f0c795327cc91470664df51dcb04f9465f43447b63c37c0d11bc3aade5188f6cce718f1795044a84fa7a54cf31a357ceb)
(k 9 16 0x17632d5560cd1869b161a698865ae6232b385bd8b18b1835549b3846cc1ce3859562c3842a4e7172c186598b22e618d1865972af830c5cabe1724fad631e31e5cce111962c6bcc7abea9a261836ec2aa5f59932e32ed1870acecd86195f3ac32d5315f05f59930c771195c4385670d12e25c9535ac0cf2a5fd15311959cd10769165ad9962d1f5041ae738af9861ce1a15ec4db1e54c366d49532f6afbaa0548e15ad4117b39c54c73b1e070ad63ac65b462d632d8f57cbd11917b39ca9868d7b57c15f5ecc35f5990cf342042125c91676047a85545ad5f38456c63d7b0d3204e72f417a698aaaf646460c33d7b16f0c317a4db167086599b2f6af86f8769ea2f62f65084ab162be569c254baa0beaf66f8cb11933c698aa8d33cc5ec5e9ce18357c57d7b09b62ced665174f45ac658b98cf3761c22aa5f58317f57ceb0186739c234d3134cc495f17d26ccf9b355457d3d1955b59b1310a09c257d79070abeb688f8850d7385550853ae699955ad990555830e7654bf9d615f60c698cf32d8f19b1a63660a9332ca91f5b57354cad89897d17931263c624bf8ddb1ed88758c30eb396e3b3219ecbaaa3664f55f5ed47)))))
(br 84
(br 159
(k 9 16 0x2f2ab8b695762c62cb682f4eb18f2ecb8aaea182ed5759c142c1ab60b90ca2849f0d717a708162caaae0f9172b6b721723c85acb9131654a10a11955b55334c5ac3ac7aaa6262b1822e5aca14c5572b60c29a2a6ace1da68cc69b90b596ec0862d53664c9ada64ae61ae2da3626e53d34c3846895639c12a6b8bf058aae698f216e59c664c695315355d6d32416e64865a7a758649670d322e3ac76a7a50abe1be15a0e737c758db1d4c103789339c5b8519b66886c54d15a28c15737cad0fa4299219635c3acc90ab0ab3acd12943ac0eb192d0a9a1a2d39ce29a2ce3acd136c954644c434c64ada16755cad0c925413ab696734417ab195f0b997aab9670a532412a70b2a3b4610db0d72f216b57d670d11ce1ce708d3196b1b3e0ed16eb6816e5eada4c56363412a1a6569c236c3ccb38db344142708f72ce39cbd55cb90ad2d632d9f15a2dac69c215a2c5570989c24a8a51da1ce2c6634abaf24c467d6d3240a1214c91da344eb0cb1c255d671dc5bc5b58b16d1a22f573073a326543845ea6237ebcaae1e63366cc66d8b36d670c497955d4728c156708d71d631a1c2d983acc9465850648eb4657907794a1de5e835da161435cc686bb0ae185e8bf0cb0cb2dcc93ad6d54d41)
(br 141
(k 9 15 0xef1b6045ce1254254ed584cf1611da37c2a67686899e37d4357c9899204e9a23d54317b4f44f55b14308f3846397b57c50cb6845d4332a0c319e70a7abeaae28629abd95b0cf55ca9ae66981167b9ae0c34f4db0618578c35ec50cc73b42f4db2ac28636c5dca3946559a20c32f65e9a60beb366781dabd99ebb8b097f19e19e1963dc7f15f5fdb12ae0de2f57b51c664d884f852af6a1aa637254c6c4cf342a6876821ccf1b6a194619e98992aa8b695519b31eb08688a1156679de34c3242c26499e30ce10ab17e6fabe5ac0af284619da3446f8e158c33c558649a20db186768e12842c2709a6a3854caf9c22fc2aced16318557c6155317d294c90ccaee142a38768679c2af8cb867abe50cc917ecf8fe37e2ee0ab33cef17767d4316d05849538543064a8676b1e0c91b6a18a19613856f0f70a12c2678b0b3e0e11a255adea394617e19e3dd5516d61460c31e708df192c9ac2142bc86bcef31e35e63d6d04db3a5e4aa8d7adaaf861cef1b319b5555f74d5318f15557d6318f17708563c63cbb92ab0876aaa07537c778c3b5e13633d930cf35ebbaa6097179284e158c05f254254cf14270abea198e2be15528430cbf2f4192fe8d718e30c5f18f5f4950af92a25c7518f346c499d19e6e4952840caa19310c494234d3d075584bd0d3142428508648be9a6a19730cf4c42857919d2f25f5992b4e109f0324932542fa6494a678bd3bc30c12aa983849533cc91b61123846d8c3284ed55d41)
(br 171
(br 161
(k 8 16 0x344db05e9b65085c87598e2f4153194bd36c36c428c70652f42b4cf284e11951170e11426d86d99ea086d8d79d65ed53036d8f5056717b036d7333ce166c45c6d8cf61c14a1b6b3a8214acc97b5f41c227ca319e0df51ccd8db19ecc85183d99e36d7b5541c2cd8eb57cc90b115326d4721c22caf9262a63db3656ce104988f9c24a8873cc3d41724791f3845f4df36c0ba45c21cdb384a08ad33c12645c770df654a984a99e6486d8df11f45c798cf5ec28254c504db11f45ce12f65e9a612a33c1b6538df2e406533ce12b433c36cdf3041b62144a97b654282b78df10a5182ec9533cc919b14144c384a30a0912142bd9b65e824cdb10e09732463ca31612e46792a12a36c751412b4d10bd99e0f25d8508be9722ecdb0bdaaa64864851aaa689da73822e698d714a6083162e97b3ccd10d13ac3ac6799216227c738cf37d19)
(k 9 15 0x22e32a33cd306c4df45cc90624bd34a8b9ce0bd62c62cd106d97e798306aa936116c582848f173316b79b632c36c5699e708b09550c91c2568a537cfe8ad12a7095f3246493eb58709863b83b8ad14a688618709b639cb90e72f417e2ce4a972324ed0759ce518c78569be2fc6746657957d5344c2c45e8798db28c2f4cf0f317aa985289517a5c854d9b1d60a13065c85099e1b52855336c1b64a8ad5f42e56b3843acc586f9532fc638db08b33c254a13b51f50430c698ed1870c3194e71892be3b4a10c30a51c26f8cc98f3b463d6b55414a60a3215f31e54ce10eb39c254384bd36c186cc8bb3b5410db0e734c2742b4852aa6f8a50449b65e86d8c593a2b430ce704d8b35bc508cf15a69836d41056ade6997a708f51550c117e312679ce76a2e9e898835dbf0cf57c988be17b5cca10cb1b63b433ccc98f17f19e1c237ca35ec5f0c7af250aaa2f666c7796b16b57ccb97f17b5ccadafa2f623e3bc67ae60e15ccbd8f23241deb994219e37c688adb625e4b5aaa32e554b09732b65ad7d34c1da57c60d7d17d5cceb1af3326fcca8caae6cd95b15519d095555b132a5e57b39c3841a6c18bd0f597d60cdd9b63ad8f03acbeaaa65d832f2cc86d59931ecd83a665c8b0ef11665cd78cf32cbeb32b996b17319531eb08d9af23bd5350547))
(k 9 13 0x11915f15f1da73a5e9e8d896b068870aaa17b30cbd4bce711734c1a32f6b982dd5530ad8a5e6484f5b12d62aa64abe4654d18b1d335e59cc70bf2be758b096d635410b71672f2bd99f0b9af27597d19f0e13ac6c57b16d6541d65ed735e4e70dc9a511f284beaf6698cb9af05e9962ce4c4255610e1196b69b6cf8bc9311952a6b685eac24f4eb505470eb0e73446f8b98eb3b43ac688df32abe85ca825ccdb1413b58d0e625e12e6d8d32be63819e3ad410eb344e72be554305192242747a83acd11daa0868aaa17a36c68856afa1d6aa9ce1a21ce568a5465bd07a9615f4af8ca284d35bc428b91a233c5ea822d636c679920b936c2fab585c9b66985099e0f636cc967c31eb093d04a9b619736d9b18f5ad410c912f1dc284cf0a09a69eaaa16b34c64abe638a38a10af39c12a37cb58ee6493d1412f4eb3843ac12a7099e37c33c768df5f431eaa96b1b61e665447d172d6be86549533c2fa6d8cf37cd317d15e2f25f4694be9a22da64a5e1731ec11e3dafa6782e4db37ce70f30c939c63cdb0ad37d195ed43))))
(k 9 18 0x3b46fabe1b157ce71a64653d0eb0eb39c5ec75abe3622625f57b34d470f31be12a2e6cc8bd32434c19e69864b3e8b8bdad6aa85e96d1a63ad5f17d0b2afa5d845c7697625e6d8df5ec344539d6738cc88b8e729c15a7c9be0d79d65ed995ac0eb3724a8528fa2b5652aa1b6bd9a28ca860df3243ac2fc554f90bf6646a4a14f43acbd86f93664abe18f584b684a8bd917332be83097a9e83e4cc8d50f72f53d5545cd5334c39c35cb59f209539c6a8659991366fa2e8c8554d34c436c678950a71a24a87d0952745689f5f42b4c38d51da3c833d170f93b4a139c2ecb78bd9a622e4f873942b9822cdf0cc9d673abe1be1172f445c9518f19e688518cf5c437d9939d550e709f1ce8b822cf937c2b43aca51ce15a678ac97b354d14642f48b8df0df36c758ed3254355c1aad28a12ca2863acb68ed32428c7596e2b631a2ca75829d5961c3163ad872b6aba861432aec3ada0e65ccad96534ce70e70851626981f23b4ccb4a9e9731a55b55716b1be648b58b59922d6b6b1a0a14f4eb57c0cb57caba2e0659f2ab9be12aca86fada09f55cc68cab32254635855ac1ce53838c6d92a8b8c29beac81b639c9513aac83794a32cd14653f)))
(br 192
(br 90
(br 159
(k 9 16 0x59418f4f5575b4a483466542f46ab629e851cd55b5636446442aec3a7662d671951430d7694caa7a30e37e5b826d911a338d8f1913256506256563cc8861cbf09b32251b8a6956d56c34c34da50c1856ad6f6834c798bf67d575acc1b8a0d30d35ac76b8a1a660aa62d60bf6ed531536b4b898335460c755ad6256d2f20e71c650c0e32c56b2dcc90b5895714e10f71572da5ad832ce6b835cf70b71c2b38719626a8bf0648b716d51c799622fc1622ad6b3dc5acad84ab5a2fc1944a962ca9a6a4ae60e12547b8d288f92ab586b8d52fc54c0ab47cabad6306a38b5aa67b8758f73065f8a9b5a6456d05e4c3b8a6553b18d5ad6715315b0389c232cbd1aea383855b2c61c2a996e13635c558a998738c28470b2a37cd5058da518234a2b4e11d637c6546f8e3355a35ad3d4646d42c4bf07096297858cb13dc2c460b061c63dc38c3e81aeb593b38db50d53846d4df0d73d4b11dc60c6a8b5835d7360c38c6d4eb4bcb11cf6b5ab13b35633e6a418ac886b92a3221d662962d89670b392ac4ab60eb5e43ad911be1c69796750d6519125e0e332465a5e67dc50f712f6d5ad1af1eec182e8651ea5f87d4e29b36d435cf52c42dc7681ddc50b9b8a389a93249552450cb9ae22f2b3b1a33e1521523cace2f25acf705299254d2f09b6b43143146f8ee14938c5b86face648e11971c25e9532c432c698df2ae19238c3b4cb1a61a65f8de1924d95a35a0e30ee588cf9676ad871da0cb1a611e34a5b9c635c6296205ba92588bd7156b12f3064d9821ee4bc2c45c416e6b962b589b1670c6ad664cf71da6593b070962ad8ee31a6b45cd831a72ce64c162b3858b3eb5b6a19360c7b82f4e0b1ab38588f717ecfb8ad58e28bf3062f2978715793dc2fced54cd51c52d616b4bc7b8dcacee08dab5a2d66b435cf76ad895b55f)
(br 177
(k 9 15 0xd796f0d55b5470e34bc1d6a3ac2226ad95706b5614bcb3a8600f656d1319b18f3853d33c31e6fa2e08b2dd6b06558f2ae9e9e6bea8618f44c1327a9611c63853d2e62fa584f713d2e60f73556d6454734c1ea898f718935a2f27bb6a362c18754384f91c6c18a38c6b966bc8f9ee16e3362c5471c75ac67a26d2897833c38c75a5ea19821b90cf4bc33dc9356a18c5b5ac4866d891823dd471911826253b1491493dc8992f13b54c2e29785c52f72463c97b5a2c47559150c724c898335aa39aab68a186c46fa86c89795955f1d5044da535460cc6b6aa4850c9504a9af60c3ccf72260ba254bf5241c24a88fa9237d472e2ca8899671472ced585fa765fc2bedaaa6b683aad886197a708eb0c114714328ec797f2f4e31a11c60b761d8f0f35aca38ea9c21433cd953542765c4d50b3a8e5c4b58bf30cdf4f4312a185e8c14f5654643123552f0eb1aab08b395b52444caf889a8eab81bebe879b5eb38c38b6ace5fcbf0cf57c979914ec31418a6444eccf68d651915e46a85bca39aa3bbda126354cf0cf2cac48c15b45f4d58cf1ad3556102a4bb584608d56545cc5857d13b2fa30e5d8c7b22b68d789dac2caace2fa1ec4985ece599b1ed8f12f0e228eaf98f2de24c9b16f19eada26a1850ced16e143346654d50e16c417aa1ac2c78ad83853b55c2dcca84d8eb5c456d8f50c336a1ac2c38b09b11aa2f5470df17b286678ad8f316e34cc1033c6d152569c25857d4f4e7)
(k 9 15 0x28eb68758f70f71ae708cf2cea49431490f754ca38cf08ba925f8b691f6551f60cdf51cc382c5475ac8b8f319ea48a39131e6a18a49991952d61866f8b151c31ea198b33c142678709be30d170bf28679a7abe9a6306b7adec18d735e67c5fa922da9d8a491732ab38b785bd131a66f8ed99e29259d9550c34c264951da117624b09b1384654a93329e8cc8beace5c42f43125e95211724c56d8f38456cd34f44f4b6a6222656d4905da7612689866c5db1e11e67a7aa1b0e22e50cb3869b062c25b5475cce70d7859d991c5226c3837d672fd6d34a5c53b0d32ce06facec38c4b321be60a762864a8f75942a660db50cd96d45ca9b8a6943dcb395334ab5a9216b3dcd287b8d719e28cd29c21ee6fa8e1be33c5e86f9aa2d630ee08c397a70851cd51676843558f7543dc798df0d1ad62de5adb1385a50e084a95a70aca9ea321b55aceb8b997b51ca980cf182b699950cb09620a39d6588e297d34ab5a923dd9f18b35e1beb099f4ec18f4ed8d1cb2e61923826d57d64c50da50e0afabd861cbeb82b58cbaa6a48b58d99733165adc11c119f5ad47276316bf8c798b32ea9ada1be50c2766f8eb19635d531a6b2a260e59ae5e48f8d2bae23e3a6ebafa1a9664c99970f51cd51da51a545c8f87bb6a635c1524a996560d5f)))
(k 9 16 0x17b524a1b2a13f38c2fa759525289f9431435b4ab9aa29206d8bdb0a50871992a4959254524a393f1c66a852433cb796550ca392abe85ac36c679bea193f31418a35543079a86ab8ab89d1952fa4aa921652544ea7a2d654d3f61cd30ed1be1ee6a8354df2ca3146783dd4958d3b0ed19e1ee6a93b55c22e6b8eb07937c6aa7e15a0c72da718979593ac27eb693b2866f98337c9785f4df56437cd72ce2ce5b4e35242ce50cdf594a50c315938c3ad850c35946b92a33a50d171da1366f836b3a17f3dc6fb4a31c5ecb58bb136aba9217f2a6a48c6a7ec2826d495845ac26c9f94337c76ada6a99205249545cb588b843ad65ecd538c51c354c327e7b82864d8ab97b2ccd537c22ea1aca0df2caa1947314d357c52451c2c26293d32abe95f5ec12ac281dccaa8632aa398a7582bea19aa2be9db1a06fafaa1aca16d2862daa398a4f434c3256117d5ec62850a7aca861d43195314af9472761dab693d3543149e8be8c550d6555c2dc56c59d8d50cb686a8acb4ac289516d2ae2feac98a1593555f15f15b2bed28c95953f39c564615b10bd8c71d6634951596946bc4a86fa3ec2837d7b0da31cd55242fe6d8df0df2fcb3a761aa5846d837da5564585950bd1592556518d59d430e99675fc61d5316b1bea18354df51d3d079a922b27586bada05ea86ac93b06fb4a27c5ad9d0599bebda922ceb69aa14963495143276628254e71ae37ca1835cf912a50cc50b38cf4eca51432f5650bd06f94717a3ccd57545949506a92a2b45eb6a2ca52875839cbd595a54f5570bd12a1573556d15919f2e675b0a1ae346718eb12a1b612a4e87594ac2837d57355491632ce5ac56b2a17f6142ce36cdf12a655490df5b58d06f16b32a4a87594a35458c2556b6353d4fd19))
(br 159
(k 9 14 0x2ae5b45b42d5831a6b282d4c9316625670db2b25bcb3a8612f2cea1855c594caaa63b56d143254c29922ca05596a7b98307bb66b2aa66987385b4d32d5710c90c92dc6d866d671b6192b29cea4ae609337c3588b9ae59c39c1a6c28b99ce4690a1da294a10a10b5942ac92a16b0bf3b4a10ed5b4d50a512a59d650664b5ada6a8b69736142ce6faca0e345c5644ecd537c5b4ed071a2e4a88db0a1beb2a92648b397305ad8b17a9e86bd3d59cb9ae21f21262d6b39dab59c62d66aa5e6b8df2ce354f76641b4cc8c38c79be7c86d5995acb10f916e718e74bc1ae5fb3e1ae7b8b5acec48664bd3129e858816e71ad6978b59ee39a9e8b5ace3b5715b41ae60db50c917338c65a5e1ae5f8cface4ed2f16635c50c6bb3e11a60cbf0d5a76b3ada19616e9d9ee16e3ac38c7b9832ce6492a1a358d3d524b557c16b3e408f2ac5b9c65e96a09eb32af9aa1d62d6344614688da6a8718738e3214bd0bb1d6306718db2d64aab2173069ac65cd951b61ce3ac6d9a24a82da64abe3061beb395f4ecb50b1a2e15630671abe0b39926fa7617616e9d8ab39c59cdb0db5ccd552519)
(k 9 16 0x50c0e297d37c5b96a2f61bec18e332549286af816e7184aafa5cd4927a16537d4334c16e1c64599e35438d3b5c4b518537c30c9d8d539d5f1a64653d05b4b538c2d4df14217e3b4244a108d0a11672d4b739c17e59ce73242dc3553d1870c92fcbfb061c63446a8df59c354db4653b0f70d51ee59caca321aa57cbf15f1593ccd347d4909e8b55c4b2832476b5e34c0c937c76b5e5a876a3e1853b4a1525530be99e37c2ca4a8d513d2d4f316d1d612abe9653241aa698b69d61a66f85c53d1be2262266785c4e34bc6653d5b4b512f5955f09e93b2d45245b4b990a5f45f45b8eb2e65ab2a0af3243b4a116a6a897868d7d2be4a8db594e709509536cb38bd08996a3542dc950d516eb386a9b6a4833e4a962b2868d651aaac82d65eab29ea32a1ac614214ad28b68c796b22eaf8d32d445d1906d8bd9ce89869a2e2957d0758ed064a266fabe17b6545ecd32be2f67392a1a657c8c90a0b6992658cd9a60cf32c44ced57c464192e097f27aaf9d609f39c8f873b6a898f712a4f55f5ec8d96a07b8ed1cebd99b0c946d5f064abe285730f322e136bd8bb464d5524196768db1d611311337cb51921aa7babe0f757cd30c78eb2d53d54c1a6a486996a0eb44cb99ce98827a5a8df1daaf84f4b50cf2e6799a627cb688d27a28ceb2ce1d64a82c2bea260bb59c9508f1529eb2a1766a86a89f12a6d8acaca7383acb51670cf5649e9aa5f41d63cd9f0bd5656546543076ada27a27a5957d50c254a90898f72d49e85a86f85f9ee39c649aab686f8b09eeb2abe0eb16d37cb507592a5ac2d6b39a237c14e64b3eb28b08b68df24cb593d355194ed57))))))))))
(vacT 142)))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hl hr h0 e129 e131 e162 e142 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e162, e142]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
